#!/usr/bin/env python3
"""Generate PFT 0.1.0 ("hol4" ruleset) traces for testing and benchmarking.

The replayers do the checking; this writer just encodes commands.

  pftgen.py basic OUT.pft          every rule once (plus bool definitions)
  pftgen.py bad   OUTDIR           traces that a sound kernel must reject
  pftgen.py synth OUT.pft N [K]    synthetic workload of size N, K rounds
"""

import os
import sys

OP = {
    "TYVAR": 0x01, "TYOP": 0x02, "VAR": 0x03, "CONST": 0x04, "COMB": 0x05,
    "ABS": 0x06, "NEW_CONST": 0x07, "NEW_TYPE": 0x08, "AXIOM": 0x09,
    "SAVE": 0x50, "LOAD": 0x51, "DEL_TY": 0xE0, "DEL_TM": 0xE1, "DEL_TH": 0xE2,
    "DEL_TY_RANGE": 0xF0, "DEL_TM_RANGE": 0xF1, "DEL_TH_RANGE": 0xF2,
    "REFL": 0x10, "ALPHA": 0x11, "ASSUME": 0x12, "BETA_CONV": 0x13,
    "EQ_MP": 0x14, "MP": 0x15, "SYM": 0x16, "TRANS": 0x17, "CONJ": 0x18,
    "CONJUNCT1": 0x19, "CONJUNCT2": 0x1A, "DISCH": 0x1B, "DISJ1": 0x1C,
    "DISJ2": 0x1D, "DISJ_CASES": 0x1E, "NOT_ELIM": 0x1F, "NOT_INTRO": 0x20,
    "CCONTR": 0x21, "EXISTS": 0x22, "CHOOSE": 0x23, "GEN": 0x24, "SPEC": 0x25,
    "Specialize": 0x26, "GENL": 0x27, "ABSL": 0x28, "GEN_ABS": 0x29,
    "ABS_THM": 0x30, "AP_TERM": 0x31, "AP_THM": 0x32, "MK_COMB": 0x33,
    "Beta": 0x34, "Mk_abs": 0x35, "Mk_comb": 0x36, "EQ_IMP_RULE1": 0x37,
    "EQ_IMP_RULE2": 0x38, "INST": 0x39, "INST_TYPE": 0x3A, "SUBST": 0x3B,
    "DEF_TYOP": 0x40, "DEF_SPEC": 0x41, "DEF_SPEC_GEN": 0x42,
}


def varint(n):
    out = bytearray()
    while True:
        b = n & 0x7F
        n >>= 7
        if n:
            out.append(b | 0x80)
        else:
            out.append(b)
            return bytes(out)


def string(s):
    b = s.encode("utf-8")
    return varint(len(b)) + b


class Writer:
    def __init__(self):
        self.body = bytearray(b"PFT\0" + string("0.1.0") + string("hol4"))
        self.n = {"ty": 0, "tm": 0, "th": 0}
        self.tycache = {}
        self.tmcache = {}

    def _fresh(self, ns):
        i = self.n[ns]
        self.n[ns] += 1
        return i

    def emit(self, op, *parts):
        self.body.append(OP[op])
        for p in parts:
            self.body += p

    # ---- types / terms (hash-consed so shared structure stays shared) ----
    def tyvar(self, name):
        key = ("v", name)
        if key not in self.tycache:
            i = self._fresh("ty")
            self.emit("TYVAR", varint(i), string(name))
            self.tycache[key] = i
        return self.tycache[key]

    def tyop(self, name, args):
        key = ("o", name, tuple(args))
        if key not in self.tycache:
            i = self._fresh("ty")
            self.emit("TYOP", varint(i), string(name), varint(len(args)),
                      *[varint(a) for a in args])
            self.tycache[key] = i
        return self.tycache[key]

    def fun(self, a, b):
        return self.tyop("min$fun", [a, b])

    def _tm(self, op, key, *parts):
        if key not in self.tmcache:
            i = self._fresh("tm")
            self.emit(op, varint(i), *parts)
            self.tmcache[key] = i
        return self.tmcache[key]

    def var(self, name, ty):
        return self._tm("VAR", ("var", name, ty), string(name), varint(ty))

    def const(self, name, ty):
        return self._tm("CONST", ("const", name, ty), string(name), varint(ty))

    def comb(self, f, x):
        return self._tm("COMB", ("comb", f, x), varint(f), varint(x))

    def abs(self, v, b):
        return self._tm("ABS", ("abs", v, b), varint(v), varint(b))

    def new_type(self, name, arity):
        self.emit("NEW_TYPE", string(name), varint(arity))

    def new_const(self, name, ty):
        self.emit("NEW_CONST", string(name), varint(ty))

    # ---- theorem commands ----
    def rule(self, op, *args):
        """args: ('tm'|'th'|'id', int) | ('list', [ints]) | ('pairs', [(a,b)])
        | ('str', s) | ('strs', [s])."""
        i = self._fresh("th")
        parts = [varint(i)]
        for kind, v in args:
            if kind in ("tm", "th", "ty"):
                parts.append(varint(v))
            elif kind == "list":
                parts.append(varint(len(v)))
                parts += [varint(x) for x in v]
            elif kind == "pairs":
                parts.append(varint(len(v)))
                for a, b in v:
                    parts += [varint(a), varint(b)]
            elif kind == "str":
                parts.append(string(v))
            elif kind == "strs":
                parts.append(varint(len(v)))
                parts += [string(s) for s in v]
            else:
                raise ValueError(kind)
        self.emit(op, *parts)
        return i

    def axiom(self, tm, name):
        i = self._fresh("th")
        self.emit("AXIOM", varint(i), varint(tm), string(name))
        return i

    def save(self, name, th):
        self.emit("SAVE", string(name), varint(th))

    def load(self, name):
        i = self._fresh("th")
        self.emit("LOAD", varint(i), string(name))
        return i

    def delete(self, ns, i):
        self.emit({"ty": "DEL_TY", "tm": "DEL_TM", "th": "DEL_TH"}[ns], varint(i))

    def finish(self, path):
        footer = bytes([0xFF]) + varint(self.n["ty"]) + varint(self.n["tm"]) + \
            varint(self.n["th"])
        data = bytes(self.body) + footer + len(footer).to_bytes(2, "little")
        with open(path, "wb") as f:
            f.write(data)


class Logic:
    """Term-building helpers on top of a Writer, plus the bool definitions."""

    def __init__(self, w):
        self.w = w
        self.bool = w.tyop("min$bool", [])
        self.a = w.tyvar("'a")
        self.b = w.tyvar("'b")
        self.consts = {}

    def eq(self, ty, l, r):
        w = self.w
        e = w.const("min$=", w.fun(ty, w.fun(ty, self.bool)))
        return w.comb(w.comb(e, l), r)

    def imp(self, p, q):
        w = self.w
        i = w.const("min$==>", w.fun(self.bool, w.fun(self.bool, self.bool)))
        return w.comb(w.comb(i, p), q)

    def c(self, name, ty):
        return self.w.const(name, ty)

    def forall_c(self, ty):
        w = self.w
        return w.const("bool$!", w.fun(w.fun(ty, self.bool), self.bool))

    def exists_c(self, ty):
        w = self.w
        return w.const("bool$?", w.fun(w.fun(ty, self.bool), self.bool))

    def forall(self, v, ty, body):
        return self.w.comb(self.forall_c(ty), self.w.abs(v, body))

    def exists(self, v, ty, body):
        return self.w.comb(self.exists_c(ty), self.w.abs(v, body))

    def conj(self, p, q):
        w = self.w
        bb = w.fun(self.bool, w.fun(self.bool, self.bool))
        return w.comb(w.comb(w.const("bool$/\\", bb), p), q)

    def disj(self, p, q):
        w = self.w
        bb = w.fun(self.bool, w.fun(self.bool, self.bool))
        return w.comb(w.comb(w.const("bool$\\/", bb), p), q)

    def neg(self, p):
        w = self.w
        return w.comb(w.const("bool$~", w.fun(self.bool, self.bool)), p)

    def F(self):
        return self.w.const("bool$F", self.bool)

    def T(self):
        return self.w.const("bool$T", self.bool)

    def define(self, short, ty, rhs):
        """Mimic HOL4's bool definitions: ASSUME (v = rhs), DEF_SPEC_GEN."""
        w = self.w
        v = w.var(short, ty)
        h = w.rule("ASSUME", ("tm", self.eq(ty, v, rhs)))
        th = w.rule("DEF_SPEC_GEN", ("th", h), ("strs", ["bool$" + short]))
        w.save("bool$" + short + "_DEF", th)
        return th

    def bool_theory(self):
        w, B, A = self.w, self.bool, self.a
        x = w.var("x", B)
        lam = w.abs(x, x)
        self.define("T", B, self.eq(w.fun(B, B), lam, lam))
        P = w.var("P", w.fun(A, B))
        xa = w.var("x", A)
        self.define("!", w.fun(w.fun(A, B), B),
                    w.abs(P, self.eq(w.fun(A, B), P, w.abs(xa, self.T()))))
        sel = w.const("min$@", w.fun(w.fun(A, B), A))
        self.define("?", w.fun(w.fun(A, B), B), w.abs(P, w.comb(P, w.comb(sel, P))))
        t = w.var("t", B)
        self.define("F", B, w.comb(self.forall_c(B), w.abs(t, t)))
        self.define("~", w.fun(B, B), w.abs(t, self.imp(t, self.F())))
        t1, t2 = w.var("t1", B), w.var("t2", B)
        bbb = w.fun(B, w.fun(B, B))
        self.define("/\\", bbb, w.abs(t1, w.abs(t2, w.comb(
            self.forall_c(B), w.abs(t, self.imp(self.imp(t1, self.imp(t2, t)), t))))))
        self.define("\\/", bbb, w.abs(t1, w.abs(t2, w.comb(
            self.forall_c(B), w.abs(t, self.imp(self.imp(t1, t),
                                              self.imp(self.imp(t2, t), t)))))))
        Bt = self.b
        rep = w.var("rep", w.fun(Bt, A))
        x1, x2 = w.var("x'", Bt), w.var("x''", Bt)
        inj = self.forall(x1, Bt, self.forall(x2, Bt, self.imp(
            self.eq(A, w.comb(rep, x1), w.comb(rep, x2)), self.eq(Bt, x1, x2))))
        surj = self.forall(xa, A, self.eq(B, w.comb(P, xa), self.exists(
            x1, Bt, self.eq(A, xa, w.comb(rep, x1)))))
        self.define("TYPE_DEFINITION", w.fun(w.fun(A, B), w.fun(w.fun(Bt, A), B)),
                    w.abs(P, w.abs(rep, self.conj(inj, surj))))


def gen_basic(path):
    w = Writer()
    L = Logic(w)
    L.bool_theory()
    B, A = L.bool, L.a
    p, q = w.var("p", B), w.var("q", B)
    x, y = w.var("x", A), w.var("y", A)
    f, g = w.var("f", w.fun(A, A)), w.var("g", w.fun(A, A))
    R = lambda op, *a: w.rule(op, *a)

    refl_x = R("REFL", ("tm", x))
    w.save("t$refl", refl_x)
    ap = R("ASSUME", ("tm", p))
    pp = R("DISCH", ("tm", p), ("th", ap))
    w.save("t$p_imp_p", pp)
    w.save("t$mp", R("MP", ("th", pp), ("th", ap)))
    allp = R("GEN", ("tm", p), ("th", pp))
    w.save("t$forall", allp)
    w.save("t$spec", R("SPEC", ("tm", q), ("th", allp)))
    w.save("t$specialize", R("Specialize", ("tm", L.F()), ("th", allp)))
    aq = R("ASSUME", ("tm", q))
    cj = R("CONJ", ("th", ap), ("th", aq))
    w.save("t$conj", cj)
    w.save("t$c1", R("CONJUNCT1", ("th", cj)))
    w.save("t$c2", R("CONJUNCT2", ("th", cj)))
    w.save("t$disj1", R("DISJ1", ("th", ap), ("tm", q)))
    adisj = R("ASSUME", ("tm", L.disj(p, q)))
    left = R("DISJ2", ("tm", q), ("th", ap))
    right = R("DISJ1", ("th", aq), ("tm", p))
    w.save("t$disj_cases", R("DISJ_CASES", ("th", adisj), ("th", left), ("th", right)))
    lamx = w.abs(x, x)
    redex = w.comb(lamx, y)
    w.save("t$beta_conv", R("BETA_CONV", ("tm", redex)))
    w.save("t$beta", R("Beta", ("th", R("REFL", ("tm", redex)))))
    absx = R("ABS_THM", ("tm", x), ("th", refl_x))
    w.save("t$abs", absx)
    afg = R("ASSUME", ("tm", L.eq(w.fun(A, A), f, g)))
    w.save("t$ap_term", R("AP_TERM", ("tm", f), ("th", R("REFL", ("tm", y)))))
    w.save("t$ap_thm", R("AP_THM", ("th", afg), ("tm", y)))
    w.save("t$mk_comb", R("MK_COMB", ("th", afg), ("th", refl_x)))
    w.save("t$inst", R("INST", ("th", pp), ("pairs", [(p, q)])))
    w.save("t$inst_type", R("INST_TYPE", ("th", refl_x), ("pairs", [(A, B)])))
    w.save("t$alpha", R("ALPHA", ("tm", lamx), ("tm", w.abs(y, y))))
    refl_p = R("REFL", ("tm", p))
    w.save("t$eq_mp", R("EQ_MP", ("th", refl_p), ("th", ap)))
    w.save("t$eir1", R("EQ_IMP_RULE1", ("th", refl_p)))
    w.save("t$eir2", R("EQ_IMP_RULE2", ("th", refl_p)))
    w.save("t$sym", R("SYM", ("th", afg)))
    w.save("t$trans", R("TRANS", ("th", afg), ("th", R("REFL", ("tm", g)))))
    pf = R("ASSUME", ("tm", L.imp(p, L.F())))
    np = R("NOT_INTRO", ("th", pf))
    w.save("t$not_intro", np)
    w.save("t$not_elim", R("NOT_ELIM", ("th", np)))
    aF = R("ASSUME", ("tm", L.F()))
    w.save("t$ccontr", R("CCONTR", ("tm", p), ("th", aF)))
    ex = L.exists(x, A, L.eq(A, x, x))
    exth = R("EXISTS", ("tm", ex), ("tm", y), ("th", R("REFL", ("tm", y))))
    w.save("t$exists", exth)
    z = w.var("z", A)
    cB = w.var("c", B)
    zz = L.eq(A, z, z)
    bth = R("MP", ("th", R("DISCH", ("tm", zz), ("th", R("REFL", ("tm", cB))))),
            ("th", R("ASSUME", ("tm", zz))))
    w.save("t$choose", R("CHOOSE", ("tm", z), ("th", exth), ("th", bth)))
    v = w.var("v", A)
    aab = R("ASSUME", ("tm", L.eq(A, x, y)))
    w.save("t$subst", R("SUBST", ("tm", L.eq(A, v, x)), ("th", refl_x),
                        ("pairs", [(v, aab)])))
    fx = w.comb(f, x)
    w.save("t$Mk_comb", R("Mk_comb", ("th", R("REFL", ("tm", fx))), ("th", afg),
                          ("th", refl_x)))
    w.save("t$Mk_abs", R("Mk_abs", ("th", R("REFL", ("tm", lamx))), ("th", refl_x)))
    w.save("t$genl", R("GENL", ("th", pp), ("list", [p, q])))
    w.save("t$absl", R("ABSL", ("th", refl_x), ("list", [x, y])))
    w.save("t$gen_abs", R("GEN_ABS", ("th", refl_p), ("tm", L.forall_c(B)),
                          ("list", [p, q])))
    w.save("t$c_DEF", R("DEF_SPEC", ("th", exth), ("strs", ["t$c"])))
    # Type definition: |- ?b. (\b. b = b) b  ==>  new type t$one
    b = w.var("b", B)
    Pb = w.abs(b, L.eq(B, b, b))
    PT = w.comb(Pb, L.T())
    bc = R("BETA_CONV", ("tm", PT))
    pT = R("EQ_MP", ("th", R("SYM", ("th", bc))), ("th", R("REFL", ("tm", L.T()))))
    exP = R("EXISTS", ("tm", L.exists(b, B, w.comb(Pb, b))), ("tm", L.T()), ("th", pT))
    w.save("t$one_TY_DEF", R("DEF_TYOP", ("th", exP), ("str", "t$one")))
    # Declarations, axioms, LOAD, DEL.
    w.new_type("t$pair", 2)
    w.new_const("t$k", w.fun(A, w.fun(B, A)))
    k = w.const("t$k", w.fun(B, w.fun(B, B)))
    one = w.tyop("t$one", [])
    w.tyop("t$pair", [one, B])
    ax = w.axiom(L.eq(B, w.comb(w.comb(k, p), q), p), "t$k_AX")
    w.save("t$k_AX", ax)
    again = w.load("t$k_AX")
    w.save("t$k_again", R("SYM", ("th", again)))
    w.delete("th", again)
    w.finish(path)


def gen_bad(outdir):
    """Each trace ends with one unsound step; both kernels must reject it."""
    os.makedirs(outdir, exist_ok=True)

    def case(name, build):
        w = Writer()
        L = Logic(w)
        L.bool_theory()
        build(w, L)
        w.finish(os.path.join(outdir, name + ".pft"))

    def trans_mismatch(w, L):
        x, y = w.var("x", L.a), w.var("y", L.a)
        w.rule("TRANS", ("th", w.rule("REFL", ("tm", x))),
               ("th", w.rule("REFL", ("tm", y))))

    def gen_free_in_hyp(w, L):
        p = w.var("p", L.bool)
        w.rule("GEN", ("tm", p), ("th", w.rule("ASSUME", ("tm", p))))

    def mp_mismatch(w, L):
        p, q = w.var("p", L.bool), w.var("q", L.bool)
        pp = w.rule("DISCH", ("tm", p), ("th", w.rule("ASSUME", ("tm", p))))
        w.rule("MP", ("th", pp), ("th", w.rule("ASSUME", ("tm", q))))

    def assume_non_bool(w, L):
        w.rule("ASSUME", ("tm", w.var("x", L.a)))

    def ill_typed_comb(w, L):
        f = w.var("f", w.fun(L.bool, L.bool))
        w.comb(f, w.var("x", L.a))

    def undeclared_const(w, L):
        w.const("t$nope", L.bool)

    def bad_const_instance(w, L):
        w.const("min$==>", w.fun(L.a, w.fun(L.bool, L.bool)))

    def abs_free_in_hyp(w, L):
        x = w.var("x", L.a)
        h = w.rule("ASSUME", ("tm", L.eq(L.a, x, x)))
        w.rule("ABS_THM", ("tm", x), ("th", h))

    def redefine_const(w, L):
        x = w.var("x", L.a)
        ex = L.exists(x, L.a, L.eq(L.a, x, x))
        y = w.var("y", L.a)
        th = w.rule("EXISTS", ("tm", ex), ("tm", y), ("th", w.rule("REFL", ("tm", y))))
        w.rule("DEF_SPEC", ("th", th), ("strs", ["bool$T"]))

    def def_spec_free_vars(w, L):
        x, y = w.var("x", L.a), w.var("y", L.a)
        ex = L.exists(x, L.a, L.eq(L.a, x, y))
        th = w.rule("EXISTS", ("tm", ex), ("tm", y), ("th", w.rule("REFL", ("tm", y))))
        w.rule("DEF_SPEC", ("th", th), ("strs", ["t$c"]))

    def choose_var_in_concl(w, L):
        x, z = w.var("x", L.a), w.var("z", L.a)
        ex = L.exists(x, L.a, L.eq(L.a, x, x))
        y = w.var("y", L.a)
        exth = w.rule("EXISTS", ("tm", ex), ("tm", y), ("th", w.rule("REFL", ("tm", y))))
        w.rule("CHOOSE", ("tm", z), ("th", exth),
               ("th", w.rule("ASSUME", ("tm", L.eq(L.a, z, z)))))

    def load_missing(w, L):
        w.load("t$missing")

    for name, fn in list(locals().items()):
        if callable(fn) and name not in ("case",):
            case(name, fn)


def gen_synth(path, n, rounds):
    """A kernel-heavy synthetic workload.

    Builds a conjunction of n atoms with n hypotheses, then each round:
    INST every atom (big hyp-set rebuild), DISCH/GEN/SPEC the whole chain,
    beta-reduce a large redex, and INST_TYPE a large polymorphic equation.
    """
    w = Writer()
    L = Logic(w)
    L.bool_theory()
    B, A = L.bool, L.a
    atoms = [w.var("p%d" % i, B) for i in range(n)]
    ths = [w.rule("ASSUME", ("tm", p)) for p in atoms]
    acc = ths[0]
    for t in ths[1:]:
        acc = w.rule("CONJ", ("th", acc), ("th", t))
    w.save("s$big_conj", acc)
    xs = [w.var("x%d" % i, A) for i in range(n)]
    eq_chain = xs[0]
    f = w.var("f", w.fun(A, w.fun(A, A)))
    for xv in xs[1:]:
        eq_chain = w.comb(w.comb(f, eq_chain), xv)
    big_refl = w.rule("REFL", ("tm", eq_chain))
    u = w.var("u", A)
    lam = w.abs(u, w.comb(w.comb(f, eq_chain), u))
    k = max(1, n // 4)

    def chain(start, op, items):
        """Apply op along items, DEL-ing each intermediate (as real traces do)."""
        cur = start
        for it in items:
            nxt = w.rule(op, ("tm", it), ("th", cur))
            if cur != start:
                w.delete("th", cur)
            cur = nxt
        return cur

    for r in range(rounds):
        qs = [w.var("q%d_%d" % (r, i), B) for i in range(n)]
        inst = w.rule("INST", ("th", acc), ("pairs", list(zip(atoms, qs))))
        d = chain(inst, "DISCH", list(reversed(qs[:k])))
        g = w.rule("GENL", ("th", d), ("list", qs[:k]))
        s = chain(g, "SPEC", qs[:k])
        w.save("s$round%d" % r, s)
        w.save("s$beta%d" % r, w.rule("BETA_CONV", ("tm", w.comb(lam, xs[r % n]))))
        it = w.rule("INST_TYPE", ("th", big_refl), ("pairs", [(A, w.fun(B, B))]))
        w.save("s$inst_type%d" % r, w.rule("TRANS", ("th", it), ("th", it)))
        for t in (inst, d, g, it):
            w.delete("th", t)
    w.finish(path)


def main(argv):
    if len(argv) >= 3 and argv[1] == "basic":
        gen_basic(argv[2])
    elif len(argv) >= 3 and argv[1] == "bad":
        gen_bad(argv[2])
    elif len(argv) >= 4 and argv[1] == "synth":
        gen_synth(argv[2], int(argv[3]), int(argv[4]) if len(argv) > 4 else 20)
    else:
        sys.stderr.write(__doc__)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
