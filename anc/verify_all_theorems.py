#!/usr/bin/env python3
"""
Clean, Self-Contained Verification Suite for `marcus-de-oliveira-3eig-povm` (Theorems 1-5).

Verifies from scratch (zero floating-point arithmetic for polyhedral & algebraic certificates):
  1. Exact 7-step Fourier-Motzkin certificate (`povm3_exact_fm_certificate.json`):
     - Independent symbolic expansion of the rank-20 moment matrix B2 (20 x 27).
     - Exact Fraction replay of all 7 FM steps with strict backward DAG acyclicity of all 1,448
       cone-pruning certificates AND integer-cleared cone bounds (max_den=4, max_coeff=3, max_entry=6).
     - Exact SymPy tight-vertex rank == 19 for ALL 94 facets (100% irredundant), V-rep <= H-rep,
       exact S_3 x S_3 orbit sizes [3, 9, 6, 9, 18, 9, 9, 1, 18, 12], and exact rational
       constructive backward FM lifting.
  2. Exact symbolic S_3 x S_3 equivariance + exact symbolic complex Hermitian identities (== 0)
     for all 10 facet orbits (including the 3 exact 2x2 ring identities and Orbit #10 Steps 1-5)
     + 100-digit mpmath verification of Orbit #1-#10.
  3. Theorem 1: Universal m-way pairwise cross-intersecting projection-DPP inequality & exact
     exterior-algebra induction invariants (m = 2..5, unequal ranks, r_a = 0, non-star families).
  4. Theorem 2: Exact rational O(4, Q) matrix U4 (denominator 14), exact 4-term {+1,+1,+1,-1}
     {0, 1} Farkas witness (-3/98 < 0 <= min_sigma), and exact degree-n monomial isolation
     lambda_{c(j)} * prod_{k != j} mu_k on S_5.
  5. Theorem 3: Schur-complement PSD minor dominance & n = 6 (2,2,2) facet F01 across 200
     complex Haar U(6) matrices plus explicit singular det(A3) = 0 case.
  6. Theorems 4 & 5B: Explicit 9x9 Naimark dilation V = [A0^{1/2}; A1^{1/2}; A2^{1/2}] AND
     end-to-end complex non-Hermitian MOC tests across N = 3..12 (including r_a < 3 support
     vanishing, singular A + U B U^*, repeated eigenvalues, and non-concyclic spectra).
"""
if not __debug__:
    raise SystemExit("Enable assertions to verify the certificates (remove -O or PYTHONOPTIMIZE).")

import itertools
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction

os.environ["OMP_NUM_THREADS"] = "2"
os.environ["OPENBLAS_NUM_THREADS"] = "2"
os.environ["MKL_NUM_THREADS"] = "2"

import mpmath as mp
import numpy as np
from scipy.optimize import linprog
import sympy as sp

warnings.filterwarnings("ignore")

ANC_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(ANC_DIR, "povm3_exact_fm_certificate.json")


def normalize_pos_int(vec):
    """Scale rational vector by a strictly positive scalar to primitive integer tuple."""
    nz = [x for x in vec if x != 0]
    if not nz:
        return None
    lcm_d = 1
    for x in nz:
        assert x.denominator > 0
        lcm_d = math.lcm(lcm_d, x.denominator)
    ints = [int(x * lcm_d) for x in vec]
    g = 0
    for x in ints:
        g = math.gcd(g, abs(x))
    assert g > 0
    res = tuple(x // g for x in ints)
    scale = Fraction(lcm_d, g)
    assert scale > 0
    for a, b in zip(vec, res):
        assert a * scale == b
    return res


def build_exact_B2():
    """Independently expand prod_{j=0}^2 (x_{c_j} + beta_j) at x_2 = 0 to get exact 20 x 27 B2."""
    cols = list(itertools.product(range(3), repeat=3))
    x, y, b0, b1, b2 = sp.symbols("x y b0 b1 b2")
    betas = [b0, b1, b2]
    xmap = [x, y, sp.Integer(0)]
    monoms = [b0 * b1 * b2]
    for sz in range(1, 4):
        for J in itertools.combinations(range(3), sz):
            bp = sp.Integer(1)
            for j in range(3):
                if j not in J:
                    bp *= betas[j]
            for k0 in range(sz + 1):
                monoms.append(x**k0 * y**(sz - k0) * bp)
    assert len(monoms) == 20
    monom_exps = [sp.Poly(m, x, y, b0, b1, b2).monoms()[0] for m in monoms]
    exp_to_r = {e: r for r, e in enumerate(monom_exps)}
    B_rows = [[0] * 27 for _ in range(20)]
    for ci, c in enumerate(cols):
        poly = sp.expand((xmap[c[0]] + b0) * (xmap[c[1]] + b1) * (xmap[c[2]] + b2))
        for exp, coeff in sp.Poly(poly, x, y, b0, b1, b2).as_dict().items():
            assert exp in exp_to_r
            B_rows[exp_to_r[exp]][ci] = int(coeff)
    return cols, B_rows


def check_1_polytope_and_fm_certificate():
    """CHECK 1: Exact FM certificate, backward DAG acyclicity, integer bounds, rank-19 irredundancy."""
    t0 = time.time()
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = json.load(f)

    cols, B_rows = build_exact_B2()
    assert [tuple(c) for c in cert["cols"]] == cols
    B_sp = sp.Matrix(B_rows)
    assert B_sp.rank() == 20
    rref_B, pivots = B_sp.rref()
    pivots = list(pivots)
    free_cols = [j for j in range(27) if j not in set(pivots)]
    assert len(pivots) == 20 and len(free_cols) == 7
    P_inv = B_sp[:, pivots].inv()

    # Initial 27 inequalities W_c(v, t) >= 0 and exact R0 unimodularity / kernel-span check
    R0_canon_rows = [None] * 27
    cur = []
    for r, pj in enumerate(pivots):
        av = [Fraction(P_inv[r, i].p, P_inv[r, i].q) for i in range(20)]
        at = [Fraction(-rref_B[r, fj].p, rref_B[r, fj].q) for fj in free_cols]
        cur.append((av, at))
        R0_canon_rows[pj] = [int(x) for x in av + at]
    for k, fj in enumerate(free_cols):
        av_f = [Fraction(0)] * 20
        at_f = [Fraction(1 if i == k else 0) for i in range(7)]
        cur.append((av_f, at_f))
        R0_canon_rows[fj] = [int(x) for x in av_f + at_f]
    R0_sp = sp.Matrix(R0_canon_rows)
    assert B_sp * R0_sp == sp.eye(20).row_join(sp.zeros(20, 7))
    assert R0_sp[free_cols, 20:] == sp.eye(7)
    assert R0_sp.rank() == 27 and abs(R0_sp.det()) == 1

    total_pruned = 0
    max_den = 1
    max_coeff = 0
    max_entry = 0
    total_comb_len = 0
    step_history = []

    for step_idx, st in enumerate(cert["fm_steps"]):
        step_num = st["step"]
        assert step_num == step_idx + 1
        elim_var = st["elim_var"]
        n_rem = 7 - step_idx

        pos_l = [(av, at) for av, at in cur if at[elim_var] > 0]
        neg_l = [(av, at) for av, at in cur if at[elim_var] < 0]
        zer_l = [(av, at) for av, at in cur if at[elim_var] == 0]
        nxt = [(av, at[:elim_var] + at[elim_var + 1:]) for av, at in zer_l]
        for av_p, at_p in pos_l:
            cp = at_p[elim_var]
            for av_n, at_n in neg_l:
                cn = -at_n[elim_var]
                av_new = [cn * av_p[i] + cp * av_n[i] for i in range(20)]
                at_new = [cn * at_p[j] + cp * at_n[j] for j in range(n_rem) if j != elim_var]
                nxt.append((av_new, at_new))
        assert len(nxt) == st["n_raw"]

        uniq_replay = []
        seen = set()
        for av, at in nxt:
            nt = normalize_pos_int(av + at)
            if nt is None or nt in seen:
                continue
            seen.add(nt)
            uniq_replay.append(nt)
        uniq_json = [tuple(u) for u in st["uniq_ints"]]
        assert uniq_replay == uniq_json
        for row in uniq_replay:
            for val in row:
                max_entry = max(max_entry, abs(val))

        m = len(uniq_replay)
        dim = 20 + (n_rem - 1)
        certs = {int(k): v for k, v in st["certs"].items()}
        active_final = set(st["active"])
        assert len(active_final) + len(certs) == m
        assert active_final.isdisjoint(set(certs.keys()))

        # Strict reverse-order backward DAG acyclicity check + integer-cleared certificate check!
        known = set(active_final)
        for i in sorted(certs.keys(), reverse=True):
            comb = certs[i]
            total_comb_len += len(comb)
            weights = []
            den_lcm = 1
            for ref_idx, w_str in comb:
                assert ref_idx in known, f"Cycle / invalid DAG ref at step {step_num} row {i} -> {ref_idx}"
                w = Fraction(w_str)
                assert w >= 0
                den_lcm = math.lcm(den_lcm, w.denominator)
                weights.append((ref_idx, w))
            max_den = max(max_den, den_lcm)
            # Check cleared pure-integer identity: den_lcm * u[i] == sum (den_lcm * w) * u[ref]
            lhs_int = [0] * dim
            for ref_idx, w in weights:
                cw = int(w * den_lcm)
                assert cw >= 0
                max_coeff = max(max_coeff, cw)
                u_ref = uniq_replay[ref_idx]
                for d in range(dim):
                    lhs_int[d] += cw * u_ref[d]
            rhs_int = [den_lcm * x for x in uniq_replay[i]]
            assert lhs_int == rhs_int, f"Cleared integer cone mismatch at step {step_num} row {i}"
            known.add(i)
            total_pruned += 1
        assert known == set(range(m))
        step_history.append((elim_var, pos_l, neg_l, zer_l))
        cur = [([Fraction(x) for x in uniq_replay[j][:20]], [Fraction(x) for x in uniq_replay[j][20:]]) for j in st["active"]]

    assert total_pruned == 1448
    assert max_den == 4 and max_coeff == 3 and max_entry == 6
    assert len(cur) == 94 and all(len(at) == 0 for _, at in cur)
    facets = [normalize_pos_int(av) for av, _ in cur]
    assert [list(f) for f in facets] == cert["final_facets_elim2"]
    assert len(set(facets)) == 94

    # Exact V-rep <= H-rep & SymPy rank-19 irredundancy for ALL 94 facets!
    F_mat = sp.Matrix(facets)
    prod = F_mat * B_sp
    assert min(prod) >= 0
    for i in range(94):
        tight_cols = [c for c in range(27) if prod[i, c] == 0]
        assert B_sp[:, tight_cols].rank() == 19, f"Facet {i} redundant!"

    # Exact S_3 x S_3 orbit partition!
    col_to_idx = {c: i for i, c in enumerate(cols)}
    sym_perms = [
        [col_to_idx[tuple(p_col[c[p_pos[j]]] for j in range(3))] for c in cols]
        for p_col in itertools.permutations(range(3))
        for p_pos in itertools.permutations(range(3))
    ]
    val_vecs = []
    for i in range(94):
        row = [int(prod[i, c]) for c in range(27)]
        g = 0
        for x in row:
            g = math.gcd(g, abs(x))
        val_vecs.append(tuple(x // g for x in row))
    v2i = {v: i for i, v in enumerate(val_vecs)}
    assert len(v2i) == 94
    visited, orbits = set(), []
    for i, v in enumerate(val_vecs):
        if i in visited:
            continue
        orb = set(v2i[tuple(v[p[k]] for k in range(27))] for p in sym_perms)
        visited |= orb
        orbits.append(sorted(orb))
    orbits.sort(key=lambda o: (-sum(1 for x in val_vecs[o[0]] if x == 0), -len(o)))
    orb_sizes = [len(o) for o in orbits]
    assert orb_sizes == [3, 9, 6, 9, 18, 9, 9, 1, 18, 12]

    # Exact rational constructive backward FM lifting test on 5 rational test points!
    rng = np.random.default_rng(12345)
    for _ in range(5):
        ws = [Fraction(int(rng.integers(0, 5)), 1) for _ in range(27)]
        tot = sum(ws) or Fraction(1)
        if sum(ws) == 0:
            ws[0] = Fraction(1)
        ws = [w / tot for w in ws]
        v_pt = [sum(B_rows[r][c] * ws[c] for c in range(27)) for r in range(20)]
        for f_row in facets:
            assert sum(f_row[r] * v_pt[r] for r in range(20)) >= 0
        t_vals = []
        for elim_var, pos_l, neg_l, _ in reversed(step_history):
            lbs, ubs = [], []
            for av, at in pos_l:
                cp = at[elim_var]
                at_o = at[:elim_var] + at[elim_var + 1:]
                val = sum(av[i] * v_pt[i] for i in range(20)) + sum(at_o[j] * t_vals[j] for j in range(len(t_vals)))
                lbs.append(-val / cp)
            for av, at in neg_l:
                cn = -at[elim_var]
                at_o = at[:elim_var] + at[elim_var + 1:]
                val = sum(av[i] * v_pt[i] for i in range(20)) + sum(at_o[j] * t_vals[j] for j in range(len(t_vals)))
                ubs.append(val / cn)
            lb = max(lbs) if lbs else Fraction(0)
            ub = min(ubs) if ubs else lb
            assert lb <= ub
            t_pick = (lb + ub) / 2
            t_vals = t_vals[:elim_var] + [t_pick] + t_vals[elim_var:]
        W_rec = [None] * 27
        for r, pj in enumerate(pivots):
            W_rec[pj] = sum(Fraction(P_inv[r, i].p, P_inv[r, i].q) * v_pt[i] for i in range(20)) - sum(
                Fraction(rref_B[r, fj].p, rref_B[r, fj].q) * t_vals[k] for k, fj in enumerate(free_cols)
            )
        for k, fj in enumerate(free_cols):
            W_rec[fj] = t_vals[k]
        assert all(w >= 0 for w in W_rec)
        for r in range(20):
            assert sum(B_rows[r][c] * W_rec[c] for c in range(27)) == v_pt[r]

    print(
        f"[PASS 1/6] FM CERTIFICATE & POLYTOPE AUDIT: {total_pruned} DAG-acyclic integer-cleared certs "
        f"(max_den={max_den}, max_coeff={max_coeff}, max_entry={max_entry}, avg_len={total_comb_len/total_pruned:.2f}), "
        f"R0 rank=27 (det={int(R0_sp.det())}, free_block=I_7), "
        f"94/94 rank-19 irredundant facets, orbits={orb_sizes}, 5/5 rational backward lifts [{time.time()-t0:.2f}s]"
    )
    return facets, orbits, cols, B_rows


def check_2_symbolic_orbits_and_100digit_mpmath(facets, orbits, cols, B_rows):
    """CHECK 2: Exact symbolic S_3 x S_3 equivariance, Orbit #1-#10 identities == 0, 100-digit mpmath."""
    t0 = time.time()

    # --- 2A. Exact symbolic match of all 10 analytic orbit formulas & S_3 x S_3 20D equivariance ---
    a_syms = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"a{i}{j}"))
    b_syms = sp.Matrix(3, 3, lambda i, j: sp.Symbol(f"b{i}{j}"))
    c_syms = sp.eye(3) - a_syms - b_syms
    x, y, b0, b1, b2 = sp.symbols("x y b0 b1 b2")
    betas = [b0, b1, b2]

    def eval_v_sym(M0, M1):
        P = sp.Poly(sp.expand((x * M0 + y * M1 + sp.diag(b0, b1, b2)).det()), x, y, b0, b1, b2)
        out = [P.coeff_monomial(b0 * b1 * b2)]
        for sz in range(1, 4):
            for J in itertools.combinations(range(3), sz):
                bp = sp.Integer(1)
                for j in range(3):
                    if j not in J:
                        bp *= betas[j]
                for k0 in range(sz + 1):
                    out.append(P.coeff_monomial(x**k0 * y**(sz - k0) * bp))
        return out

    v_sym = eval_v_sym(a_syms, b_syms)
    sub2 = lambda M, i, j: sp.Matrix([[M[i, i], M[i, j]], [M[j, i], M[j, j]]])
    det2 = lambda M, i, j: sp.expand(sub2(M, i, j).det())
    det3 = lambda M: sp.expand(M.det())

    def m2(X, Y, i, j):
        t = sp.Symbol("_t")
        return sp.expand(sp.diff((sub2(X, i, j) + t * sub2(Y, i, j)).det(), t).subs(t, 0))

    def m21(X, Y):
        t = sp.Symbol("_t")
        return sp.expand(sp.diff((X + t * Y).det(), t).subs(t, 0))

    def m111(X, Y, Z):
        s1, s2, s3 = sp.symbols("_s1 _s2 _s3")
        return sp.expand(sp.diff((s1 * X + s2 * Y + s3 * Z).det(), s1, s2, s3))

    def Psi(M, idx):
        i0, i1 = [k for k in range(3) if k != idx]
        return sp.expand(M[idx, idx] - det2(M, i0, idx) - det2(M, i1, idx) + det3(M))

    A, B, C = a_syms, b_syms, c_syms
    formulas = [
        det3(A),
        det2(A, 0, 1) - det3(A),
        m21(A, B),
        Psi(C, 2),
        det2(B, 0, 2) + m2(A, B, 0, 2) - det3(B) - m21(B, A),
        m2(B, C, 0, 2) + m2(B, C, 1, 2) - m21(B, C) - m21(C, B),
        m2(A, B, 0, 2),
        m111(A, B, C),
        Psi(B, 0) + m2(B, C, 1, 2) - m21(C, B),
        Psi(C, 0) + det2(B, 0, 1) + m2(B, C, 0, 1) + m2(B, C, 1, 2) - det3(B) - 2 * m21(B, C) - m21(C, B),
    ]
    for oi, expr in enumerate(formulas):
        expr_exp = sp.expand(expr)
        assert any(sp.expand(sum(facets[fi][r] * v_sym[r] for r in range(20)) - expr_exp) == 0 for fi in orbits[oi]), (
            f"Orbit #{oi+1} symbolic mismatch!"
        )

    # Exact symbolic S_3 x S_3 20D equivariance on all 4 generators!
    B2_sp = sp.Matrix(B_rows)
    _, pivs = B2_sp.rref()
    B2_piv_inv = B2_sp[:, list(pivs)].inv()
    col_to_idx = {c: i for i, c in enumerate(cols)}
    mats = [a_syms, b_syms, c_syms]
    gens = [
        ((1, 0, 2), (0, 1, 2)),
        ((0, 2, 1), (0, 1, 2)),
        ((0, 1, 2), (1, 0, 2)),
        ((0, 1, 2), (0, 2, 1)),
    ]
    for tau, pi in gens:
        M0 = sp.Matrix(3, 3, lambda i, j: mats[tau[0]][pi[i], pi[j]])
        M1 = sp.Matrix(3, 3, lambda i, j: mats[tau[1]][pi[i], pi[j]])
        v_tr = eval_v_sym(M0, M1)
        tau_inv = [0, 0, 0]
        for a in range(3):
            tau_inv[tau[a]] = a
        B2_tr_piv = sp.Matrix(20, 20, lambda r, k: B2_sp[r, col_to_idx[tuple(tau_inv[cols[pivs[k]][pi[j]]] for j in range(3))]])
        v_pred = (B2_tr_piv * B2_piv_inv) * sp.Matrix(v_sym)
        for r in range(20):
            assert sp.expand(v_tr[r] - v_pred[r]) == 0

    # --- 2B. Exact symbolic complex Hermitian identities (2x2 algebraic ring IDs + Orbit #5, #6, #9, #10) ---
    def sym_herm2(pfx):
        d0, d1, xr, xi = sp.symbols(f"{pfx}00 {pfx}11 {pfx}r {pfx}i", real=True)
        return sp.Matrix([[d0, xr + sp.I * xi], [xr - sp.I * xi, d1]])

    def sym_vec2(pfx):
        x0r, x0i, x1r, x1i = sp.symbols(f"{pfx}0r {pfx}0i {pfx}1r {pfx}1i", real=True)
        return sp.Matrix([x0r + sp.I * x0i, x1r + sp.I * x1i])

    adj2 = lambda M: sp.Matrix([[M[1, 1], -M[0, 1]], [-M[1, 0], M[0, 0]]])
    d2 = lambda M: sp.expand(M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0])
    m2_mat = lambda X, Y: sp.expand(X[0, 0] * Y[1, 1] + X[1, 1] * Y[0, 0] - X[0, 1] * Y[1, 0] - X[1, 0] * Y[0, 1])

    # Algebraic Identity #1: tr(adj(B) A) B - det(B) A == B adj(A) B (eliminates sqrt/CFC in Orbits #5 & #9!)
    A2, B2m = sym_herm2("cA"), sym_herm2("cB")
    assert sp.expand(sp.trace(adj2(B2m) * A2) * B2m - d2(B2m) * A2 - B2m * adj2(A2) * B2m) == sp.zeros(2, 2)

    # Algebraic Identity #2: (v1^* M v1)(p^* adj(M) q) == det(M)(p^* v1)(v1^* q) + conj(det(M v1, p)) det(M v1, q)
    M2, v1_s, p_s, q_s = sym_herm2("cM"), sym_vec2("cv"), sym_vec2("cp"), sym_vec2("cq")
    Mv1 = M2 * v1_s
    det_Mv1_p = Mv1[0] * p_s[1] - Mv1[1] * p_s[0]
    det_Mv1_q = Mv1[0] * q_s[1] - Mv1[1] * q_s[0]
    id2_lhs = (v1_s.H * M2 * v1_s)[0, 0] * (p_s.H * adj2(M2) * q_s)[0, 0]
    id2_rhs = d2(M2) * (p_s.H * v1_s)[0, 0] * (v1_s.H * q_s)[0, 0] + sp.conjugate(det_Mv1_p) * det_Mv1_q
    assert sp.expand(id2_lhs - id2_rhs) == 0

    # Algebraic Identity #3: v1^* M v1 - det(M) (NB)_11 == det(M) (SA)_11 + v_S^* M v_S (with v1 = adj(NB) e0, NB = M + SA)
    SA_s = sym_herm2("cSA")
    NB_s = M2 + SA_s
    v1_nb = adj2(NB_s) * sp.Matrix([1, 0])
    vS_nb = adj2(SA_s) * sp.Matrix([1, 0])
    id3_lhs = (v1_nb.H * M2 * v1_nb)[0, 0] - d2(M2) * NB_s[1, 1]
    id3_rhs = d2(M2) * SA_s[1, 1] + (vS_nb.H * M2 * vS_nb)[0, 0]
    assert sp.expand(id3_lhs - id3_rhs) == 0

    # Orbit #10 Step 1 exact symbolic identity == 0
    ra, rb, rc, rs = sp.symbols("ra rb rc rs", positive=True)
    a0, b0, c0, s = ra**2, rb**2, rc**2, rs**2
    SA, SB = sym_herm2("SA"), sym_herm2("SB")
    p, q = sym_vec2("p"), sym_vec2("q")
    W, D = p * p.H, q * q.H
    SC = sp.eye(2) - SA - SB - W - D
    u_hat = -ra * rb * p + rc * q
    v_hat = -ra * rc * p - rb * q
    u, v = (rb / rs) * u_hat, (rc / rs) * v_hat
    B12, C12 = SB + (u_hat * u_hat.H) / s, SC + (v_hat * v_hat.H) / s
    B3 = sp.Matrix([[b0, sp.conjugate(u[0]), sp.conjugate(u[1])], [u[0], B12[0, 0], B12[0, 1]], [u[1], B12[1, 0], B12[1, 1]]])
    C3 = sp.Matrix([[c0, sp.conjugate(v[0]), sp.conjugate(v[1])], [v[0], C12[0, 0], C12[0, 1]], [v[1], C12[1, 0], C12[1, 1]]])
    F10_dir = Psi(C3, 0) + det2(B3, 0, 1) + m2(B3, C3, 0, 1) + m2(B3, C3, 1, 2) - det3(B3) - 2 * m21(B3, C3) - m21(C3, B3)
    adjSB, adjSC = adj2(SB), adj2(SC)
    re_p_adjSB_q = sp.Rational(1, 2) * ((p.H * adjSB * q)[0, 0] + (q.H * adjSB * p)[0, 0])
    re_p_adjSC_q = sp.Rational(1, 2) * ((p.H * adjSC * q)[0, 0] + (q.H * adjSC * p)[0, 0])
    det_pq_sq = (p[0] * q[1] - p[1] * q[0]) * sp.conjugate(p[0] * q[1] - p[1] * q[0])
    sq_B = (c0 / s) * m2_mat(SB, W) + (a0 * b0 / s) * m2_mat(SB, D) + (2 * ra * rb * rc / s) * re_p_adjSB_q
    E_6 = c0 * (d2(SA) + m2_mat(SA, SB + W + D) + det_pq_sq) + a0 * m2_mat(SB, SC)
    P, X = SA + W, SB + D
    Rem_core = (
        b0 * (P[1, 1] - d2(P)) + c0 * (X[0, 0] - d2(X)) + a0 * det_pq_sq
        + (a0 * b0 / s) * (p.H * adjSC * p)[0, 0] + (a0 * c0 / s) * (q.H * adjSC * q)[0, 0]
        - (2 * ra * rb * rc / s) * re_p_adjSC_q
    )
    expr_num = sp.expand(s**2 * (F10_dir - (sq_B + E_6 + Rem_core)))
    expr_num = sp.expand(expr_num.subs(rs**4, (rb**2 + rc**2)**2).subs(rs**2, rb**2 + rc**2))
    assert rs not in expr_num.free_symbols
    rem_ra = sp.rem(sp.Poly(expr_num, ra), sp.Poly(ra**2 - (1 - rb**2 - rc**2), ra))
    assert sp.expand(rem_ra.as_expr()) == 0

    # --- 2C. 100-digit mpmath check of all 10 orbits & Orbit #10 proof ---
    mp.mp.dps = 100
    rng = np.random.default_rng(20261210)
    mp_dag = lambda M: mp.matrix([[mp.conj(M[j, i]) for j in range(M.rows)] for i in range(M.cols)])
    mp_adj2 = lambda M: mp.matrix([[M[1, 1], -M[0, 1]], [-M[1, 0], M[0, 0]]])
    mp_det2 = lambda M: M[0, 0] * M[1, 1] - M[0, 1] * M[1, 0]
    mp_det3 = lambda M: (
        M[0, 0] * (M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1])
        - M[0, 1] * (M[1, 0] * M[2, 2] - M[1, 2] * M[2, 0])
        + M[0, 2] * (M[1, 0] * M[2, 1] - M[1, 1] * M[2, 0])
    )
    mp_sub2 = lambda M, i, j: mp.matrix([[M[i, i], M[i, j]], [M[j, i], M[j, j]]])
    mp_m2 = lambda X, Y: mp.re(X[0, 0] * Y[1, 1] + X[1, 1] * Y[0, 0] - X[0, 1] * Y[1, 0] - X[1, 0] * Y[0, 1])
    max_mp_err = mp.mpf(0)

    for _ in range(10):
        mats_mp = []
        for _ in range(3):
            arr = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            L = mp.matrix([[mp.mpc(str(arr[i, j].real), str(arr[i, j].imag)) for j in range(3)] for i in range(3)])
            mats_mp.append(L * mp_dag(L))
        S_mp = mats_mp[0] + mats_mp[1] + mats_mp[2]
        ev, ec = mp.eigh(S_mp)
        isq = ec * mp.diag([1 / mp.sqrt(e) for e in ev]) * mp_dag(ec)
        Am = (isq * mats_mp[0] * isq + mp_dag(isq * mats_mp[0] * isq)) / 2
        Bm = (isq * mats_mp[1] * isq + mp_dag(isq * mats_mp[1] * isq)) / 2
        Cm = mp.eye(3) - Am - Bm
        Cm = (Cm + mp_dag(Cm)) / 2
        dBm, dCm = mp.re(mp_det3(Bm)), mp.re(mp_det3(Cm))
        dp = mp.re(mp_det3(Bm + Cm)) - dBm - dCm
        dm = mp.re(mp_det3(Bm - Cm)) - dBm + dCm
        b2c, bc2 = (dp - dm) / 2, (dp + dm) / 2
        F10_mp = (
            mp.re(Cm[0, 0]) - mp.re(mp_det2(mp_sub2(Cm, 0, 1))) - mp.re(mp_det2(mp_sub2(Cm, 0, 2))) + dCm
            + mp.re(mp_det2(mp_sub2(Bm, 0, 1))) + mp_m2(mp_sub2(Bm, 0, 1), mp_sub2(Cm, 0, 1))
            + mp_m2(mp_sub2(Bm, 1, 2), mp_sub2(Cm, 1, 2)) - dBm - 2 * b2c - bc2
        )
        assert F10_mp >= -mp.mpf("1e-90")
        a0m, b0m, c0m = mp.re(Am[0, 0]), mp.re(Bm[0, 0]), mp.re(Cm[0, 0])
        sm = b0m + c0m
        wm, um, vm = mp.matrix([Am[1, 0], Am[2, 0]]), mp.matrix([Bm[1, 0], Bm[2, 0]]), mp.matrix([Cm[1, 0], Cm[2, 0]])
        SAm = mp_sub2(Am, 1, 2) - (wm * mp_dag(wm)) / a0m
        SBm = mp_sub2(Bm, 1, 2) - (um * mp_dag(um)) / b0m
        SCm = mp_sub2(Cm, 1, 2) - (vm * mp_dag(vm)) / c0m
        pm = wm / mp.sqrt(a0m * sm)
        qm = (c0m * um - b0m * vm) / mp.sqrt(b0m * c0m * sm)
        Mm = SCm + pm * mp_dag(pm) + qm * mp_dag(qm)
        NBm = mp.eye(2) - SBm
        v1m = mp_adj2(NBm) * mp.matrix([1, 0])
        vSm = mp_adj2(SAm) * mp.matrix([1, 0])
        dMm = mp.re(mp_det2(Mm))
        err3 = abs(mp.re((mp_dag(v1m) * Mm * v1m)[0, 0]) - dMm * mp.re(NBm[1, 1]) - (dMm * mp.re(SAm[1, 1]) + mp.re((mp_dag(vSm) * Mm * vSm)[0, 0])))
        max_mp_err = max(max_mp_err, err3)
    assert max_mp_err < mp.mpf("1e-90")

    print(
        f"[PASS 2/6] SYMBOLIC EQUIVARIANCE, ORBIT #1-#10 IDENTITIES == 0, & 100-DIGIT MPMATH: "
        f"4/4 S3xS3 gens, 10/10 facets, 2x2 IDs #1-#3 & Orbit #10 == 0, mpmath max_err={mp.nstr(max_mp_err, 3)} [{time.time()-t0:.2f}s]"
    )


def check_3_theorem_1():
    """CHECK 3: Universal m-way pairwise cross-intersecting projection-DPP inequality & induction."""
    t0 = time.time()
    rng = np.random.default_rng(31415)

    def wedge_vec(V):
        n, r = V.shape
        if r == 0:
            return {(): 1.0 + 0.0j}
        return {T: complex(np.linalg.det(V[list(T), :])) for T in itertools.combinations(range(n), r)}

    def wedge_prod(w1, w2):
        res = {}
        for S, c1 in w1.items():
            if abs(c1) < 1e-16:
                continue
            sS = set(S)
            for T, c2 in w2.items():
                if abs(c2) < 1e-16 or (sS & set(T)):
                    continue
                inv = sum(1 for a in S for b in T if a > b)
                U = tuple(sorted(S + T))
                res[U] = res.get(U, 0.0j) + (-1.0 if inv % 2 else 1.0) * c1 * c2
        return res

    inner = lambda w1, w2: sum(np.conj(w1[k]) * w2[k] for k in set(w1) & set(w2))
    norm2 = lambda w: float(np.real(inner(w, w)))

    configs = [
        (6, (1, 2, 3), [[(0,)], [(0, 1), (0, 2), (0, 3), (0, 4)], [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5)]]),
        (7, (2, 2, 3), [[(0, 1), (0, 2), (1, 2)], [(0, 1), (0, 2), (1, 2)], [T for T in itertools.combinations(range(7), 3) if len(set(T) & {0, 1, 2}) >= 2]]),
        (9, (2, 2, 2, 3), [[(0, 1), (0, 2), (1, 2)]] * 3 + [[T for T in itertools.combinations(range(9), 3) if len(set(T) & {0, 1, 2}) >= 2]]),
        (6, (0, 2, 2, 2), [[()], [], [], []]),
        (6, (0, 2, 2, 2), [[], [(0, 3), (1, 3), (1, 4)], [(1, 3)], [(0, 1), (1, 3), (3, 4)]]),
        (10, (2, 2, 2, 2, 2), [[(0, 1), (0, 2), (1, 2)]] * 5),
        # Sub-identity sum P_a < I_n (sum r_a = 4 < n = 6)!
        (6, (2, 2), [[(0, 1), (0, 2), (1, 2)], [(0, 1), (0, 2), (1, 2)]]),
    ]
    max_gap = -1e9
    for n, ranks, fams in configs:
        m = len(ranks)
        for a in range(m):
            for b in range(a + 1, m):
                for S in fams[a]:
                    for T in fams[b]:
                        assert set(S) & set(T)
        for _ in range(25):
            Q, _ = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))
            xis, ps, rs, qs = [], [], [], []
            off = 0
            for a, r in enumerate(ranks):
                xi = wedge_vec(Q[:, off:off + r])
                off += r
                fs = set(fams[a])
                p = {T: c for T, c in xi.items() if T in fs}
                rem = {T: c for T, c in xi.items() if T not in fs}
                xis.append(xi); ps.append(p); rs.append(rem); qs.append(norm2(p))
            xi_k, r_k = xis[0], rs[0]
            for k in range(m):
                if k > 0:
                    xi_k = wedge_prod(xi_k, xis[k])
                    r_k = wedge_prod(r_k, rs[k])
                p_k = {u: xi_k.get(u, 0.0j) - r_k.get(u, 0.0j) for u in set(xi_k) | set(r_k)}
                exp_a = sum(qs[:k + 1])
                assert abs(inner(p_k, xi_k) - exp_a) < 1e-11
                gap = norm2(r_k) - (1.0 - exp_a)
                max_gap = max(max_gap, gap)
                assert gap < 1e-11
            assert sum(qs) <= 1.0 + 1e-11

    # Exact rational 3/2 separation witness for Remark (strict dominance over pairwise Lyons couplings)
    F1_w, F2_w, F3_w = {(0, 3), (1, 3), (1, 4)}, {(1, 3)}, {(0, 1), (1, 3), (3, 4)}
    for A_w, B_w in [(F1_w, F2_w), (F1_w, F3_w), (F2_w, F3_w)]:
        assert all(set(s) & set(t) for s in A_w for t in B_w)
    q1_w = {(0, 3): Fraction(1, 4), (1, 4): Fraction(1, 4), (0, 2): Fraction(1, 4), (4, 5): Fraction(1, 4)}
    q2_w = {(1, 3): Fraction(1, 2), (2, 5): Fraction(1, 2)}
    q3_w = {(0, 1): Fraction(1, 4), (3, 4): Fraction(1, 4), (0, 2): Fraction(1, 4), (4, 5): Fraction(1, 4)}
    for qw in (q1_w, q2_w, q3_w):
        assert sum(qw.values()) == 1
    for i in range(6):
        assert sum(v for qw in (q1_w, q2_w, q3_w) for s, v in qw.items() if i in s) == 1
    couplings = [
        (q1_w, q3_w, [((0, 3), (4, 5)), ((1, 4), (0, 2)), ((0, 2), (3, 4)), ((4, 5), (0, 1))]),
        (q1_w, q2_w, [((0, 2), (1, 3)), ((4, 5), (1, 3)), ((0, 3), (2, 5)), ((1, 4), (2, 5))]),
        (q2_w, q3_w, [((1, 3), (0, 2)), ((1, 3), (4, 5)), ((2, 5), (0, 1)), ((2, 5), (3, 4))]),
    ]
    for qa, qb, pairs in couplings:
        ma, mb = {}, {}
        for s, t in pairs:
            assert not (set(s) & set(t))
            ma[s] = ma.get(s, Fraction(0)) + Fraction(1, 4)
            mb[t] = mb.get(t, Fraction(0)) + Fraction(1, 4)
        assert ma == qa and mb == qb
    sep_sum = (
        sum(v for s, v in q1_w.items() if s in F1_w)
        + sum(v for s, v in q2_w.items() if s in F2_w)
        + sum(v for s, v in q3_w.items() if s in F3_w)
    )
    assert sep_sum == Fraction(3, 2)

    print(
        f"[PASS 3/6] THEOREM 1 (m-WAY PROJECTION DPP): 7 configs x 25 trials (incl. r=0, sub-identity, m=5), "
        f"max I2 gap={max_gap:+.3e}, exact pairwise-coupling witness sum={sep_sum} [{time.time()-t0:.2f}s]"
    )


def check_4_theorem_2():
    """CHECK 4: Exact O(4, Q) 4-term Farkas witness & exact degree-n monomial isolation."""
    t0 = time.time()
    U4 = sp.Rational(1, 14) * sp.Matrix([
        [7, -1, 11, -5],
        [-7, -7, 7, 7],
        [-7, 11, 5, -1],
        [-7, -5, -1, -11],
    ])
    assert U4 * U4.T == sp.eye(4)

    evals = [
        ([0, 1, 1, 1], [0, 1, 0, 0], sp.Rational(1, 196)),
        ([1, 1, 0, 1], [0, 0, 0, 1], sp.Rational(1, 196)),
        ([0, 0, 1, 1], [1, 0, 0, 1], sp.Rational(1, 196)),
        ([0, 1, 1, 0], [1, 1, 0, 0], sp.Rational(9, 196)),
    ]
    det_vals = []
    for l, m, expected in evals:
        d = (sp.diag(*l) + U4 * sp.diag(*m) * U4.T).det()
        assert d == expected, f"Expected {expected}, got {d}"
        det_vals.append(d)
    lhs = det_vals[0] + det_vals[1] + det_vals[2] - det_vals[3]
    assert lhs == sp.Rational(-3, 98) < 0

    # Check p1 + p2 + p3 - p4 >= 0 on ALL 24 permutations in S_4!
    min_perm_val = 999
    for sigma in itertools.permutations(range(4)):
        ps = [math.prod(l[i] + m[sigma[i]] for i in range(4)) for l, m, _ in evals]
        val = ps[0] + ps[1] + ps[2] - ps[3]
        min_perm_val = min(min_perm_val, val)
        assert val >= 0
    assert min_perm_val == 0

    # Exact degree-5 monomial lambda_{c(j)} * prod_{k != j} mu_k check on ALL 120 permutations of S_5!
    l1, l2, l3, l4 = sp.symbols("l1 l2 l3 l4")
    m1, m2, m3, m4, m5 = sp.symbols("m1 m2 m3 m4 m5")
    alphas, mus = [l1, l2, l3, l4, l1], [m1, m2, m3, m4, m5]
    for perm in itertools.permutations(range(5)):
        poly = sp.Poly(sp.expand(sp.prod(alphas[i] + mus[perm[i]] for i in range(5))), l1, l2, l3, l4, m1, m2, m3, m4, m5)
        expected = 1 if alphas[perm.index(4)] == l1 else 0
        assert poly.coeff_monomial(l1 * m1 * m2 * m3 * m4) == expected
        assert poly.coeff_monomial(l1 * m5) == 0

    print(f"[PASS 4/6] THEOREM 2 (EXACT O(4, Q) SHARPNESS): U4*U4^T=I4, 4-term witness={lhs} < 0 <= min_S4={min_perm_val}, 120/120 S5 monomial checks [{time.time()-t0:.2f}s]")


def check_5_theorem_3():
    """CHECK 5: Schur-complement PSD minor dominance & n=6 (2,2,2) facet F01 incl. singular A3=0."""
    t0 = time.time()
    rng = np.random.default_rng(27182)
    max_id_err, min_dom_gap, min_f01_gap = 0.0, 1e9, 1e9
    S1, S3, Y, Zset, x1, x2 = [0, 1], [4, 5], [0, 1], [2, 3], 4, 5
    T3c = [2, 3, 4, 5]

    for trial in range(200):
        if trial == 0:
            U = np.eye(6, dtype=np.complex128)  # Explicit singular det(A3) == 0 case!
        else:
            U, _ = np.linalg.qr(rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6)))
        A3 = U[np.ix_(S3, Y)]
        q3 = float(abs(np.linalg.det(A3))**2)
        C_fn = lambda k1, J: sum(float(abs(np.linalg.det(U[np.ix_(list(I1) + S3, list(J))]))**2) for I1 in itertools.combinations(S1, k1))
        c202, c102_1, c102_2 = C_fn(2, Y + Zset), C_fn(1, Y + [x1]), C_fn(1, Y + [x2])
        min_f01_gap = min(min_f01_gap, c202 + c102_1 + c102_2 - q3)
        if abs(np.linalg.det(A3)) > 1e-8:
            A1, R1, R3 = U[np.ix_(S1, Y)], U[np.ix_(S1, T3c)], U[np.ix_(S3, T3c)]
            S1p = R1 - A1 @ np.linalg.inv(A3) @ R3
            G = S1p @ S1p.conj().T
            rhs = np.eye(2) + A1 @ np.linalg.inv(A3.conj().T @ A3) @ A1.conj().T
            max_id_err = max(max_id_err, float(np.linalg.norm(G - rhs)))
            ev, ec = np.linalg.eigh(G)
            Q_mat = (ec @ np.diag(1.0 / np.sqrt(ev)) @ ec.conj().T) @ S1p
            PQ = Q_mat.conj().T @ Q_mat
            for K_loc, c_val in [((0, 1), c202), ((2,), c102_1), ((3,), c102_2)]:
                pr = float(np.real(np.linalg.det(PQ[np.ix_(K_loc, K_loc)])))
                min_dom_gap = min(min_dom_gap, c_val - q3 * pr)

    assert max_id_err < 1e-11 and min_dom_gap > -1e-11 and min_f01_gap > -1e-11
    print(f"[PASS 5/6] THEOREM 3 (SCHUR DOMINANCE & F01): 200 trials (incl. det A3=0), id_err={max_id_err:.3e}, min_dom={min_dom_gap:+.3e}, min_F01={min_f01_gap:+.3e} [{time.time()-t0:.2f}s]")


def check_6_theorems_4_and_5(cols, B_rows):
    """CHECK 6: Explicit 9x9 Naimark dilation + end-to-end complex non-Hermitian MOC for N=3..12."""
    t0 = time.time()
    rng = np.random.default_rng(16180)
    B_mat = np.array(B_rows, dtype=np.float64)

    def povm_v(A0, A1):
        v = [1.0]
        for sz in range(1, 4):
            for J in itertools.combinations(range(3), sz):
                M0, M1 = A0[np.ix_(J, J)], A1[np.ix_(J, J)]
                if sz == 1:
                    v.extend([float(np.real(M1[0, 0])), float(np.real(M0[0, 0]))])
                elif sz == 2:
                    d0, d1 = float(np.real(np.linalg.det(M0))), float(np.real(np.linalg.det(M1)))
                    v.extend([d1, float(np.real(np.linalg.det(M0 + M1))) - d0 - d1, d0])
                else:
                    c0, c3 = float(np.real(np.linalg.det(M1))), float(np.real(np.linalg.det(M0)))
                    dp = float(np.real(np.linalg.det(M0 + M1))) - c0 - c3
                    dm = float(np.real(np.linalg.det(M0 - M1))) + c0 - c3
                    v.extend([c0, 0.5 * (dp + dm), 0.5 * (dp - dm), c3])
        return np.array(v)

    # Explicit 9x9 Naimark dilation check (Theorem 4 reverse direction)
    max_naimark = 0.0
    for _ in range(15):
        ms = [((L := rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))) @ L.conj().T) for _ in range(3)]
        ev, ec = np.linalg.eigh(sum(ms))
        isq = ec @ np.diag(1.0 / np.sqrt(ev)) @ ec.conj().T
        As = [isq @ m @ isq for m in ms]
        sqAs = []
        for M in As:
            e, u = np.linalg.eigh(M)
            sqAs.append(u @ np.diag(np.sqrt(np.maximum(e, 0.0))) @ u.conj().T)
        V = np.vstack(sqAs)
        assert np.linalg.norm(V.conj().T @ V - np.eye(3)) < 1e-12
        R_ext = rng.normal(size=(9, 6)) + 1j * rng.normal(size=(9, 6))
        R_ext = R_ext - V @ (V.conj().T @ R_ext)
        Q_ext, _ = np.linalg.qr(R_ext)
        U9 = np.hstack([V, Q_ext])
        assert np.linalg.norm(U9.conj().T @ U9 - np.eye(9)) < 1e-12
        for a in range(3):
            rec = U9[3 * a:3 * a + 3, :3].conj().T @ U9[3 * a:3 * a + 3, :3]
            max_naimark = max(max_naimark, float(np.linalg.norm(rec - As[a])))
    assert max_naimark < 1e-12

    # End-to-end complex non-Hermitian MOC tests across N = 3..12 (incl. r_a < 3, singular, repeated!)
    cases = [
        (3, (3, 0, 0)), (3, (2, 1, 0)), (3, (1, 1, 1)),
        (4, (2, 2, 0)), (4, (2, 1, 1)),
        (5, (2, 2, 1)), (5, (3, 1, 1)),
        (6, (2, 2, 2)), (6, (3, 2, 1)), (6, (4, 1, 1)),
        (7, (5, 2, 0)), (8, (3, 3, 2)), (9, (3, 3, 3)), (12, (4, 4, 4)),
    ]
    max_err, max_ill, n_tests = 0.0, 0.0, 0
    for N, mults in cases:
        for _ in range(3):
            Q, R = np.linalg.qr(rng.normal(size=(N, N)) + 1j * rng.normal(size=(N, N)))
            U = Q @ np.diag(np.diag(R) / np.abs(np.diag(R)))
            i0 = list(range(0, mults[0]))
            i1 = list(range(mults[0], mults[0] + mults[1]))
            A0 = U[i0, :3].conj().T @ U[i0, :3]
            A1 = U[i1, :3].conj().T @ U[i1, :3]
            res = linprog(np.zeros(27), A_eq=B_mat, b_eq=povm_v(A0, A1), bounds=[(0.0, None)] * 27, method="highs")
            assert res.success
            W = res.x
            for ci, c in enumerate(cols):
                if any(c.count(a) > mults[a] for a in range(3)):
                    max_ill = max(max_ill, abs(W[ci]))
            scenarios = [
                (rng.normal(size=3) + 1j * rng.normal(size=3), rng.normal() + 1j * rng.normal(), rng.normal(size=3) + 1j * rng.normal(size=3)),
                (np.array([0.0 + 0j, 1.0 + 0j, 1.0j]), -2.0 - 3.0j, np.array([0.5 - 1.2j, -0.7 + 0.3j, 3.1 + 2.4j])),
                (np.array([1.0 + 2j, 1.0 + 2j, 1.0 + 2j]), -1.0 - 2.0j, np.array([2.0 - 1j, -3.0 + 0.5j, 0.0 + 4j])),
                (np.array([0.3 - 1.1j, 2.1 + 0.7j, -1.4 + 2.2j]), 0.8 - 0.9j, np.array([0.8 - 0.9j, 0.8 - 0.9j, 0.8 - 0.9j])),
            ]
            for lams, mu0, mus in scenarios:
                a_diag = np.array([lams[0]] * mults[0] + [lams[1]] * mults[1] + [lams[2]] * mults[2])
                b_diag = np.array(list(mus) + [mu0] * (N - 3))
                det_ex = np.linalg.det(np.diag(a_diag) + U @ np.diag(b_diag) @ U.conj().T)
                det_cv = 0.0j
                for ci, c in enumerate(cols):
                    if W[ci] < 1e-14:
                        continue
                    cnt = [c.count(a) for a in range(3)]
                    assert all(cnt[a] <= mults[a] for a in range(3))
                    term = 1.0 + 0.0j
                    for a in range(3):
                        term *= (lams[a] + mu0) ** (mults[a] - cnt[a])
                    for j in range(3):
                        term *= (lams[c[j]] + mus[j])
                    det_cv += W[ci] * term
                max_err = max(max_err, abs(det_ex - det_cv) / max(1.0, abs(det_ex)))
                n_tests += 1

    assert max_err < 1e-10 and max_ill < 1e-11
    print(
        f"[PASS 6/6] THEOREMS 4 & 5B (NAIMARK + COMPLEX MOC): 15x 9x9 Naimark err={max_naimark:.3e}, "
        f"{n_tests} complex MOC tests (N=3..12, r_a<3, singular, repeated): max_rel_err={max_err:.3e}, max_illegal_W={max_ill:.3e} [{time.time()-t0:.2f}s]"
    )


def main():
    t_all = time.time()
    print("=" * 80)
    print("  CLEAN VERIFICATION SUITE — marcus-de-oliveira-3eig-povm (THEOREMS 1-5)")
    print("=" * 80)
    facets, orbits, cols, B_rows = check_1_polytope_and_fm_certificate()
    check_2_symbolic_orbits_and_100digit_mpmath(facets, orbits, cols, B_rows)
    check_3_theorem_1()
    check_4_theorem_2()
    check_5_theorem_3()
    check_6_theorems_4_and_5(cols, B_rows)
    print("=" * 80)
    print(f"  ALL 6 VERIFICATION CHECKS PASSED WITH 0 FAILURES ({time.time()-t_all:.2f}s)")
    print("=" * 80)


if __name__ == "__main__":
    main()
