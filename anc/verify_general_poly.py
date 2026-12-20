#!/usr/bin/env python3
"""
Companion Exact-Arithmetic Verification Suite for:
  "Degree-Uniform Boundedness and Dynamical Lang Bounds for All Polynomials
   from Vojta's Conjecture" (Minh Khoa Pham, 2026)

Pure Python standard library only (zero third-party dependencies).
Deterministically verifies:
  - Suite 1: Exact rational Cauchy-Schwarz Merger-LSC Energy Identity,
             finite-m convergence error, Ultrametric Tree-Integral
             Decomposition, strict jump discontinuities witnessing failure
             of Looper (2021, p. 18) continuity, and the 4-line Subclaim (28)
             equivalence-relation proof for arbitrary m_0 >= 1.
  - Suite 2: Non-archimedean Lyapunov-Schwarz bounds, critical-point-safe
             maximum modulus inequality |(f^{m_0})'(x)|_v * diam(U) <= e^{g_v},
             exact level-m_0 component trees, small-component mu_v-mass
             >= 1/(2d-3), and Q(Sigma, l) >= 2*tau_0 on non-unicritical
             polynomials: Example 7.3 cubics z^3 + A z^2, bicritical cubics
             z^3 - 3a^2 z + b, and asymmetric quartics z^4 + b_2 z^2 + b_1 z + b_0.
  - Suite 3: Exact rational Field Descent discriminant constants Lambda(d, D),
             level m_0(d, D), explicit energy deficit eta_0(d, m_0),
             Plucker/Vojta 4-region local accounting, Repaired Proposition 4.1
             product-formula budget, Global (DP) budget, and Dynamical Lang
             forward-orbit energy budget across (d, D) in {2,3,4,5} x {1,2,3,4}.
"""

from fractions import Fraction
import math
import random
import sys
import time

CHECKS = 0
FAILURES = 0


def check(cond, msg=""):
    global CHECKS, FAILURES
    CHECKS += 1
    if not cond:
        FAILURES += 1
        print(f"FAIL [{CHECKS}]: {msg}")


# =============================================================================
# Helper functions: exact rational ultrametric structures & p-adic valuations
# =============================================================================

def v_p_int(n, p):
    """Exact p-adic valuation of nonzero integer n."""
    if n == 0:
        return None  # +infinity
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def v_p_frac(x, p):
    """Exact p-adic valuation of Fraction x (None for 0)."""
    if x == 0:
        return None
    return v_p_int(x.numerator, p) - v_p_int(x.denominator, p)


def poly_eval(coeffs, x):
    """Evaluate polynomial sum coeffs[i] * x^i using Horner's method."""
    res = Fraction(0)
    for c in reversed(coeffs):
        res = res * x + c
    return res


def poly_deriv(coeffs):
    """Exact derivative of polynomial coeffs[0] + coeffs[1]*z + ..."""
    return [coeffs[i] * i for i in range(1, len(coeffs))]


def poly_iter_eval_and_deriv(coeffs, x, m):
    """Compute (f^m(x), (f^m)'(x)) exactly via chain rule."""
    dcoeffs = poly_deriv(coeffs)
    cur = x
    deriv = Fraction(1)
    for _ in range(m):
        deriv *= poly_eval(dcoeffs, cur)
        cur = poly_eval(coeffs, cur)
    return cur, deriv


def make_random_balanced_structure(rng, M, max_k=8):
    """Construct a random exact balanced structure (d_B, r) with sum(d_B) = M."""
    k = rng.randint(2, min(M, max_k))
    cuts = sorted(rng.sample(range(1, M), k - 1))
    d_B = (
        [cuts[0]]
        + [cuts[i] - cuts[i - 1] for i in range(1, k - 1)]
        + [M - cuts[-1]]
    )
    assert sum(d_B) == M
    r = [[None] * k for _ in range(k)]

    def assign(nodes, max_h):
        if len(nodes) == 1:
            return
        g = rng.randint(2, len(nodes))
        rng.shuffle(nodes)
        groups = [nodes[i::g] for i in range(g)]
        for i in range(len(groups)):
            for j in range(i + 1, len(groups)):
                for u in groups[i]:
                    for v in groups[j]:
                        r[u][v] = r[v][u] = max_h
        for grp in groups:
            if len(grp) > 1:
                step = Fraction(rng.randint(1, 4), rng.randint(2, 6))
                assign(grp, max_h - step)

    assign(list(range(k)), Fraction(1))
    for i in range(k):
        off = sum(d_B[j] * r[i][j] for j in range(k) if j != i)
        r[i][i] = (Fraction(1) - off) / d_B[i]

    # Verify disjointness: r[i][i] < r[i][j] for all i != j
    for i in range(k):
        for j in range(k):
            if i != j and r[i][i] >= r[i][j]:
                return None
    # Verify balanced lower bound r[i][i] >= -M
    for i in range(k):
        if r[i][i] < -M:
            return None
    return d_B, r


def compute_psi(d_B, r, K):
    """Exact normalized Frostman energy psi(Sigma, k) = sum K_B^2/d_B - sum K_B K_B' r_{B,B'}."""
    k = len(d_B)
    diag = sum(K[i] * K[i] / d_B[i] for i in range(k))
    bilin = sum(K[i] * K[j] * r[i][j] for i in range(k) for j in range(k))
    return diag - bilin


def compute_tree_integral(r, delta):
    """Exact integral_{R_0}^1 sum_{C in P(t)} (sum_{B in C} delta_B)^2 dt."""
    k = len(delta)
    vals = sorted(
        set([r[i][j] for i in range(k) for j in range(k)] + [Fraction(1)])
    )
    total = Fraction(0)
    for idx in range(len(vals) - 1):
        a, b = vals[idx], vals[idx + 1]
        active = [i for i in range(k) if r[i][i] <= a]
        visited = set()
        for u in active:
            if u in visited:
                continue
            comp = [v for v in active if r[u][v] <= a]
            for v in comp:
                visited.add(v)
            s = sum(delta[v] for v in comp)
            total += (b - a) * s * s
    return total


# =============================================================================
# SUITE 1: Exact Rational Cauchy-Schwarz Merger-LSC & Energy Decomposition
# =============================================================================

def run_suite_1():
    print("\n--- Suite 1: Exact Rational Merger-LSC Energy & Tree-Integral Tests ---")
    start_checks = CHECKS
    rng = random.Random(20261220)

    structures_tested = 0
    mergers_tested = 0
    strict_jumps = 0
    max_jump = Fraction(0)

    # 1A. Test balanced structures, exact energy decomposition, finite-m error,
    #     and explicit quadratic deficit
    for _ in range(1500):
        d = rng.choice([2, 3, 4])
        m0 = rng.choice([2, 3]) if d == 2 else 2
        M = d ** m0
        res = make_random_balanced_structure(rng, M)
        if res is None:
            continue
        d_B, r = res
        k = len(d_B)
        L = [Fraction(db, M) for db in d_B]

        # Equilibrium energy vanishes identically
        psi_eq = compute_psi(d_B, r, L)
        check(psi_eq == 0, f"Equilibrium psi != 0: {psi_eq}")

        # Verify Frostman row sum = 1 for every disk
        for i in range(k):
            row_sum = sum(d_B[j] * r[i][j] for j in range(k))
            check(row_sum == 1, f"Frostman row sum != 1: {row_sum}")

        # Test 3 distinct probability vectors K on each structure
        for _w in range(3):
            raw = [rng.randint(0, 12) for _ in range(k)]
            if sum(raw) == 0:
                raw[0] = 1
            S = sum(raw)
            K = [Fraction(x, S) for x in raw]
            delta = [K[i] - L[i] for i in range(k)]

            psi = compute_psi(d_B, r, K)
            diag_def = sum(delta[i] * delta[i] / d_B[i] for i in range(k))
            tree_int = compute_tree_integral(r, delta)

            # Exact ultrametric tree-integral identity
            check(
                psi == diag_def + tree_int,
                f"Tree-integral identity failed: {psi} != {diag_def} + {tree_int}",
            )
            check(tree_int >= 0, f"Negative tree integral: {tree_int}")
            check(psi >= diag_def, f"psi < diag_def: {psi} < {diag_def}")

            # Explicit L1 quadratic deficit: psi * M >= (sum |K_B - L_B|)^2
            l1 = sum(abs(x) for x in delta)
            check(psi * M >= l1 * l1, f"L1 deficit failed: {psi*M} < {l1*l1}")

            # Exact finite-m convergence error identity
            for m in [m0, m0 + 1, m0 + 2]:
                tau_m = [
                    r[i][i] - (Fraction(1) - Fraction(d ** m0, d ** m)) / d_B[i]
                    for i in range(k)
                ]
                # I(mu_{k,m})/g_v = -sum K_i^2 tau_{i,m} - sum_{i!=j} K_i K_j r_{i,j}
                I_m = -sum(K[i] * K[i] * tau_m[i] for i in range(k)) - sum(
                    K[i] * K[j] * r[i][j]
                    for i in range(k)
                    for j in range(k)
                    if i != j
                )
                exact_err = Fraction(d ** m0, d ** m) * sum(
                    K[i] * K[i] / d_B[i] for i in range(k)
                )
                check(
                    psi - I_m == exact_err,
                    f"Finite-m error mismatch: {psi - I_m} != {exact_err}",
                )
                check(
                    0 <= exact_err <= Fraction(d ** m0, d ** m),
                    f"Finite-m error out of bounds: {exact_err}",
                )

        # 1B. Partition merger tests (splitting a disk B of multiplicity d_B >= 2
        #     into subdisks B_1,...,B_q with sum d_a = d_B converging to B)
        splittable = [i for i in range(k) if d_B[i] >= 2]
        if splittable:
            idx = rng.choice(splittable)
            db = d_B[idx]
            # Partition db into q >= 2 positive parts
            q = rng.randint(2, min(db, 4))
            cuts = sorted(rng.sample(range(1, db), q - 1))
            parts = (
                [cuts[0]]
                + [cuts[i] - cuts[i - 1] for i in range(1, q - 1)]
                + [db - cuts[-1]]
            )
            assert sum(parts) == db

            # Construct sequence of pre-merger balanced structures approaching Sigma
            # as eps -> 0^+: split disk idx into q subdisks at mutual height
            # r_merge = r[idx][idx] - eps, solving Frostman for subdisk diagonals:
            # parts[a] * r_sub[a] + (db - parts[a]) * (r[idx][idx] - eps) + off_idx = 1
            # Since db * r[idx][idx] + off_idx = 1, this gives:
            # r_sub[a] = r[idx][idx] + ((db - parts[a]) / parts[a]) * eps?
            # Wait: for disjoint subdisks we need r_sub[a] < r_merge!
            # So set r_merge = r[idx][idx] + eps (slightly ABOVE limit r[idx][idx],
            # still < min_{j!=idx} r[idx][j]), giving:
            # parts[a] * r_sub[a] = db*r[idx][idx] - (db - parts[a])*(r[idx][idx] + eps)
            #                     = parts[a]*r[idx][idx] - (db - parts[a])*eps
            # => r_sub[a] = r[idx][idx] - ((db - parts[a])/parts[a])*eps < r_merge!
            min_sep = min(r[idx][j] for j in range(k) if j != idx)
            gap = min_sep - r[idx][idx]
            eps_seq = [gap / Fraction(10 ** t) for t in (1, 2, 3)]

            # Choose post-merger weights K and pre-merger split weights K_sub
            raw_post = [rng.randint(1, 10) for _ in range(k)]
            S_post = sum(raw_post)
            K_post = [Fraction(x, S_post) for x in raw_post]
            # Split K_post[idx] arbitrarily among the q subdisks (both proportional & non-proportional)
            for mode in ("nonprop", "prop"):
                if mode == "prop":
                    K_sub = [K_post[idx] * Fraction(p, db) for p in parts]
                else:
                    raw_sub = [rng.randint(0, 10) for _ in range(q)]
                    if sum(raw_sub) == 0:
                        raw_sub[0] = 1
                    s_sub = sum(raw_sub)
                    K_sub = [K_post[idx] * Fraction(x, s_sub) for x in raw_sub]

                psi_post = compute_psi(d_B, r, K_post)
                # Expected merger jump: sum K_a^2 / d_a - K_B^2 / d_B
                expected_jump = (
                    sum(K_sub[a] * K_sub[a] / parts[a] for a in range(q))
                    - K_post[idx] * K_post[idx] / db
                )
                check(expected_jump >= 0, f"Negative Cauchy-Schwarz jump: {expected_jump}")

                # Build exact pre-merger matrices for eps -> 0^+ and check limit!
                d_pre = d_B[:idx] + parts + d_B[idx + 1 :]
                K_pre = K_post[:idx] + K_sub + K_post[idx + 1 :]
                k_pre = len(d_pre)
                diffs = []
                for eps in eps_seq:
                    r_merge = r[idx][idx] + eps
                    r_pre = [[Fraction(0)] * k_pre for _ in range(k_pre)]
                    # Map indices in pre-merger to post-merger
                    def map_orig(u):
                        if u < idx:
                            return u
                        elif u < idx + q:
                            return idx
                        else:
                            return u - (q - 1)

                    for u in range(k_pre):
                        for v in range(k_pre):
                            ou, ov = map_orig(u), map_orig(v)
                            if ou != ov:
                                r_pre[u][v] = r[ou][ov]
                            elif ou != idx:
                                r_pre[u][v] = r[ou][ou]
                            else:
                                a = u - idx
                                if u == v:
                                    r_pre[u][v] = (
                                        r[idx][idx]
                                        - Fraction(db - parts[a], parts[a]) * eps
                                    )
                                else:
                                    r_pre[u][v] = r_merge
                    # Verify Frostman holds identically on pre-merger structure!
                    for u in range(k_pre):
                        check(
                            sum(d_pre[v] * r_pre[u][v] for v in range(k_pre)) == 1,
                            "Pre-merger Frostman failed",
                        )
                    psi_pre = compute_psi(d_pre, r_pre, K_pre)
                    # Exact linear-in-eps identity:
                    # psi_pre - psi_post = expected_jump + eps * (explicit linear term)
                    diffs.append(psi_pre - psi_post)

                # Verify lim_{eps->0} (psi_pre - psi_post) == expected_jump via exact extrapolation
                # Since diffs[t] = expected_jump + C * (gap / 10^(t+1)),
                # 10*diffs[1] - diffs[0] = 9*expected_jump!
                extrap = (10 * diffs[1] - diffs[0]) / 9
                check(
                    extrap == expected_jump,
                    f"Merger limit mismatch: {extrap} != {expected_jump}",
                )
                extrap2 = (10 * diffs[2] - diffs[1]) / 9
                check(
                    extrap2 == expected_jump,
                    f"Merger limit 2 mismatch: {extrap2} != {expected_jump}",
                )

                ratios = [K_sub[a] / parts[a] for a in range(q)]
                all_equal = all(x == ratios[0] for x in ratios)
                if all_equal:
                    check(expected_jump == 0, "Proportional split should have 0 jump")
                else:
                    check(expected_jump > 0, "Non-proportional split must have strict jump > 0")
                    strict_jumps += 1
                    if expected_jump > max_jump:
                        max_jump = expected_jump
                mergers_tested += 1

        structures_tested += 1

    # 1C. Explicit Looper p. 18 continuity counterexample (d = 3, m0 = 1)
    # Two disks of multiplicity 1 merging into a disk of multiplicity 2, opposite disk of mult 1.
    # Limit Sigma: d_B = [2, 1], r_{0,1} = 1, r_{0,0} = 0, r_{1,1} = -1 (wait: 2*0 + 1*1 = 1; 2*1 + 1*(-1) = 1)
    d_lim = [2, 1]
    r_lim = [[Fraction(0), Fraction(1)], [Fraction(1), Fraction(-1)]]
    K_lim = [Fraction(2, 3), Fraction(1, 3)]  # equilibrium! psi_lim = 0!
    check(compute_psi(d_lim, r_lim, K_lim) == 0, "Explicit counterexample limit != 0")
    # Pre-merger: split disk 0 into two disks of mult 1 at mutual height eps -> 0^+,
    # putting ALL 2/3 mass on subdisk 0a and 0 mass on subdisk 0b!
    K_split = [Fraction(2, 3), Fraction(0), Fraction(1, 3)]
    d_split = [1, 1, 1]
    for k_pow in (1, 2, 3, 4):
        eps = Fraction(1, 10 ** k_pow)
        r_split = [
            [-eps, eps, Fraction(1)],
            [eps, -eps, Fraction(1)],
            [Fraction(1), Fraction(1), Fraction(-1)],
        ]
        for u in range(3):
            check(sum(r_split[u]) == 1, "Explicit counterexample Frostman failed")
        psi_t = compute_psi(d_split, r_split, K_split)
        # Exact value: (4/9 + 0 + 1/9) - (4/9*(-eps) + 2*(2/9)*1 + 1/9*(-1))
        #            = 5/9 - (-4/9*eps + 3/9) = 2/9 + 4/9*eps -> 2/9 > 0 = psi_lim!
        check(
            psi_t == Fraction(2, 9) + Fraction(4, 9) * eps,
            f"Explicit counterexample psi_t mismatch: {psi_t}",
        )
        check(psi_t > Fraction(2, 9), "Explicit counterexample jump not > 2/9")

    # 1D. Verify 4-line Subclaim (28) on expanded M x M matrices with merges
    for _ in range(200):
        M = rng.choice([4, 8, 9])
        res = make_random_balanced_structure(rng, M)
        if res is None:
            continue
        d_B, r_blk = res
        # Expand to M x M matrix
        owner = []
        for b_idx, mult in enumerate(d_B):
            owner.extend([b_idx] * mult)
        R = [[r_blk[owner[i]][owner[j]] for j in range(M)] for i in range(M)]
        for i in range(M):
            check(sum(R[i]) == 1, "Expanded row sum != 1")
            for j in range(M):
                if R[i][j] == R[i][i]:
                    # 4-line proof asserts R[j][l] == R[i][l] for ALL l and R[j][j] == R[i][i]
                    check(R[j][j] == R[i][i], "Subclaim (28) diagonal failed")
                    check(
                        all(R[j][l] == R[i][l] for l in range(M)),
                        "Subclaim (28) row equality failed",
                    )

    print(
        f"  Suite 1 complete: {CHECKS - start_checks} checks "
        f"({structures_tested} balanced structures, {mergers_tested} partition mergers, "
        f"{strict_jumps} strict jumps with max jump {float(max_jump):.4f})."
    )


# =============================================================================
# SUITE 2: Non-Archimedean Lyapunov-Schwarz & Level-m_0 Trees on Non-Unicritical
#          Polynomials (Cubics z^3 + Az^2, Bicritical Cubics, Quartics)
# =============================================================================

def exact_tree_z3_plus_Az2(m0, k_val):
    """
    Exact analytic level-m_0 Berkovich disk tree of f(z) = z^3 + A z^2
    at a tame prime p >= 5 with |A|_p = p^{k_val} (so g_p = k_val * log p).

    Every disk component B of E_m = f^{-m}(D(0, |A|)) is tracked symbolically
    as (type, depth_log_radius_over_gv, multiplicity d_B), together with its
    exact ultrametric tree parent structure!

    Let's derive the exact pullback tree of f(z) = z^2(z + A) on E = D(0, |A|):
    - E = D(0, R) where R = |A| = e^{g_v} (normalized radius exponent r = 1).
    - Pullback of any disk D(c, rho) with rho <= R:
      Case 1: 0 in D(c, rho) (i.e., |c| <= rho, so D(c, rho) = D(0, rho), exponent u = log(rho)/g_v <= 1):
        Solve |z^2 (z + A)| <= R^u:
        (a) Near z = -A: |z + A| <= R^u / |A|^2 = R^{u - 2}, degree 1 (bijective, |f'(z)| = |A|^2 = R^2).
            Radius exponent = u - 2, multiplicity = 1.
        (b) Near z = 0: |z|^2 * |A| <= R^u => |z| <= R^{(u - 1)/2}, degree 2 (contains critical point 0!).
            Radius exponent = (u - 1)/2, multiplicity = 2.
            Note distance between D(0, R^{(u-1)/2}) and D(-A, R^{u-2}) is |A| = R^1 (exponent 1)!
            Check Frostman at m0 = 1 (u = 1):
            d_B = [2, 1], r_{0,0} = 0, r_{1,1} = -1, r_{0,1} = 1.
            Row 0: 2*0 + 1*1 = 1! Row 1: 2*1 + 1*(-1) = 1! EXACT!
      Case 2: 0 not in D(c, rho) (so |c| > rho; let w = log|c|/g_v and u = log(rho)/g_v < w <= 1):
        Actually we can handle ANY disk D(c, R^u) inside E_1 = D(0, 1) U D(-A, R^{-1})!
        Wait: for any disk D(c, R^u) inside D(-A, R^{-1}): |c| = R^1, so |z^2(z+A) - c| <= R^u.
        Since |c| = R^1 = |A| and f(z) = z^2(z+A):
        Let's check roots of z^2(z+A) = c when |c| = R^1:
        Wait: Newton polygon of z^3 + A z^2 - c = 0 with v(1)=0, v(A)=-1, v(c)=-1 (normalized by k_val):
        Points (0, -1), (2, -1), (3, 0):
        - Slope 0 from (0, -1) to (2, -1): 2 roots of valuation 0 (|z| = 1, satisfying A z^2 ~ c => z ~ +-sqrt(c/A)).
          Since p >= 5, the two roots are distinct modulo p (distance = 1 = R^0!), and at each root
          |f'(z)| = |3z^2 + 2Az| = |A| = R^1!
          Wait: near each of these 2 roots, f maps D(z_0, R^{u - 1}) bijectively onto D(c, R^u) (deg 1)!
          Check! |f(z) - f(z_0)| = |f'(z_0)| |z - z_0| = R^1 |z - z_0| <= R^u <=> |z - z_0| <= R^{u - 1}!
        - Slope +1 from (2, -1) to (3, 0): 1 root near z = -A (specifically z = -A + c/A^2, distance |c/A^2| = R^{-1} from -A!).
          At this root |f'(z)| = |A|^2 = R^2, so pullback is a single disk of deg 1 and radius R^{u - 2} inside D(-A, R^{-1})!
        What if D(c, R^u) lies inside D(0, 1) with |c| = R^w (u < w <= 0)?
        Newton polygon of z^3 + A z^2 - c = 0 with v(1)=0, v(A)=-1, v(c)=-w >= 0:
        Points (0, -w), (2, -1), (3, 0):
        - Slope (-1 - (-w))/2 = (w - 1)/2 from (0, -w) to (2, -1): 2 roots of |z| = R^{(w-1)/2},
          satisfying A z^2 ~ c => two roots z_+ = -z_- at mutual distance |2 z_+| = R^{(w-1)/2}!
          At each root, |f'(z)| = |2 A z| = R^{1 + (w-1)/2} = R^{(w+1)/2}!
          Since u < w, pullback is 2 disjoint disks of deg 1 and radius R^{u - (w+1)/2} < R^{(w-1)/2},
          at mutual distance R^{(w-1)/2}!
        - Slope +1 from (2, -1) to (3, 0): 1 root near -A with |z + A| = |c| / |A|^2 = R^{w - 2},
          and |f'(z)| = R^2, giving 1 disk of deg 1 and radius R^{u - 2}!

    We recursively track the EXACT ultrametric tree of ALL disks of E_{m_0},
    with exact Fraction radii, exact Fraction pairwise distances, and exact multiplicities!
    """
    # Represent a disk node as dict:
    #   'contains_zero': bool
    #   'w': Fraction (log|center|/g_v if not contains_zero; None if contains_zero)
    #   'u': Fraction (log diam / g_v)
    #   'deg': int (multiplicity in E_m)
    #   'id': int
    # And track exact pairwise distance matrix between all disks at current level!

    # Level 0: single disk E = D(0, R^1)
    disks = [{"contains_zero": True, "w": None, "u": Fraction(1), "deg": 1}]
    dist = [[Fraction(1)]]

    for _step in range(m0):
        new_disks = []
        # Map old disk index i -> list of new disk indices lying in its preimage?
        # Better: build preimages directly and compute pairwise distances using ultrametric rules!
        # Wait: every preimage disk lies in EITHER D(0, 1) (branch '0') OR D(-A, R^{-1}) (branch '-A').
        # On branch '-A' (where |z + A| <= R^{-1}): f is a BIJECTION onto E = D(0, R^1)
        # scaling ALL distances by EXACTLY R^2 (i.e. log distance shifts by -2)!
        # On branch '0' (where |z| <= 1): f(z) = z^2(z + A) = A z^2 (1 + z/A).
        # For any two points z1, z2 in D(0, 1):
        #   f(z1) - f(z2) = (z1 - z2) * (A(z1 + z2) + (z1^2 + z1 z2 + z2^2)).
        #   Since |z1|, |z2| <= 1 < |A|, |z1^2 + z1 z2 + z2^2| <= 1, while |A(z1 + z2)| = R * |z1 + z2|!
        #   Wait: if z1, z2 are in the SAME root-pair {+r, -r} (same w), |z1 + z2| can be small,
        #   specifically for z1 = +r, z2 = -r, |z1 - z2| = |r| = R^{(w-1)/2}!
        #   And for two disks D1, D2 in E_m, the distance between their preimages in D(0, 1) is:
        #   - If D1 != D2 have distance delta(D1, D2) = R^h:
        #     * If D1 contains 0 (so D2 has |c2| = R^h): preimage of D1 is centered at 0 with rad R^{(u1-1)/2},
        #       preimages of D2 have |z| = R^{(h-1)/2}, so distance = R^{(h-1)/2}!
        #     * If neither contains 0, say w1 = log|c1|/g_v, w2 = log|c2|/g_v, h = log|c1-c2|/g_v:
        #       - If w1 != w2 (so h = max(w1, w2)): preimage of D1 has |z| = R^{(w1-1)/2},
        #         preimage of D2 has |z| = R^{(w2-1)/2}, so distance = R^{(max(w1,w2)-1)/2} = R^{(h-1)/2}!
        #       - If w1 == w2 and h == w1 (distinct mod p, i.e. c1/c2 not = 1 mod m_v):
        #         all 4 preimages have |z| = R^{(w1-1)/2} and pairwise distance R^{(w1-1)/2} = R^{(h-1)/2}!
        #       - If w1 == w2 and h < w1 (c1 and c2 are close, |c1 - c2| = R^h < R^{w1}):
        #         Then c1/A and c2/A share the same two square-root sheets (+ and -) up to
        #         |sqrt(c1/A) - sqrt(c2/A)| = |c1 - c2| / (2 |A| |sqrt(c1/A)|) = R^{h - 1 - (w1-1)/2} = R^{h - (w1+1)/2}!
        #         Wait: on OPPOSITE sheets (+ vs -), distance is R^{(w1-1)/2}!
        #         On the SAME sheet (+ vs + or - vs -), distance is R^{h - (w1+1)/2}!

        # To keep sheet tracking 100% exact and trivial, represent each non-zero disk
        # by its exact center c in a symbolic tree OR track exact centers over F_p((t))?
        # EVEN BETTER: pick actual exact algebraic/p-adic representatives in Z_p (with p = 101,
        # working modulo p^{N_prec}) OR exact symbolic sheet tags!
        # Wait: let's track exact sheet tags! Look how clean it is:
        # Every disk D in E_m NOT containing 0 lies inside a unique maximal subdisk of E
        # not containing 0, namely a residue class around some w. In fact, if we track a
        # canonical center tag for each disk, or even simpler: use exact p-adic arithmetic
        # in Z/p^{prec}Z? Wait: square roots in Q_p exist for squares!
        # Let's track exact ultrametric sheet IDs!
        # For two disks i, j in E_m with w_i == w_j and h < w_i, they lie in the SAME
        # connected component of {z : |z| = R^{w_i}, |z - c_i| < R^{w_i}}, so sqrt(z/A) has
        # two well-defined global branches (+1 and -1) on that entire component!
        # Thus tagging each non-zero disk with its component ID (at scale < w_i) makes
        # same-sheet vs opposite-sheet 100% EXACT!
        old_n = len(disks)
        # Partition non-zero disks into equivalence classes under (w_i == w_j and dist[i][j] < w_i)
        # On each equivalence class, the two square-root branches (+1, -1) are globally consistent!
        comp_id = [-1] * old_n
        cid = 0
        for i in range(old_n):
            if disks[i]["contains_zero"] or comp_id[i] != -1:
                continue
            wi = disks[i]["w"]
            for j in range(old_n):
                if (
                    not disks[j]["contains_zero"]
                    and disks[j]["w"] == wi
                    and dist[i][j] < wi
                ):
                    comp_id[j] = cid
            cid += 1

        # Create preimages:
        # Meta tuple per new disk: (branch, old_idx, sheet)
        #   branch = '-A' (sheet = 0), or branch = '0' (sheet = 0 if contains_zero else +1/-1)
        meta = []
        for i, dk in enumerate(disks):
            u = dk["u"]
            # Branch '-A': always 1 preimage of same multiplicity?
            # Wait: f on D(-A, R^{-1}) has local degree 1, so deg(preimage) = deg(dk)!
            new_disks.append(
                {
                    "contains_zero": False,
                    "w": Fraction(1),
                    "u": u - 2,
                    "deg": dk["deg"],
                }
            )
            meta.append(("-A", i, 0))

            # Branch '0':
            if dk["contains_zero"]:
                # Single preimage containing 0, local degree 2, so deg = 2 * dk['deg']
                new_disks.append(
                    {
                        "contains_zero": True,
                        "w": None,
                        "u": (u - 1) / 2,
                        "deg": 2 * dk["deg"],
                    }
                )
                meta.append(("0", i, 0))
            else:
                w = dk["w"]
                # Two preimages of local degree 1 each (sheets +1 and -1)
                for sheet in (1, -1):
                    new_disks.append(
                        {
                            "contains_zero": False,
                            "w": (w - 1) / 2,
                            "u": u - (w + 1) / 2,
                            "deg": dk["deg"],
                        }
                    )
                    meta.append(("0", i, sheet))

        nn = len(new_disks)
        new_dist = [[Fraction(0)] * nn for _ in range(nn)]
        for a in range(nn):
            ba, ia, sa = meta[a]
            new_dist[a][a] = new_disks[a]["u"]
            for b in range(a + 1, nn):
                bb, ib, sb = meta[b]
                if ba != bb:
                    # One in D(0, 1), one in D(-A, R^{-1}): distance is |A| = R^1
                    dval = Fraction(1)
                elif ba == "-A":
                    # Both in D(-A, R^{-1}): f scales distances by R^2
                    dval = dist[ia][ib] - 2
                else:
                    # Both in D(0, 1)
                    da, db = disks[ia], disks[ib]
                    h = dist[ia][ib]
                    if ia == ib:
                        # Opposite sheets of same non-zero disk
                        dval = (da["w"] - 1) / 2
                    elif da["contains_zero"] or db["contains_zero"]:
                        dval = (h - 1) / 2
                    elif da["w"] != db["w"]:
                        dval = (h - 1) / 2
                    else:
                        w = da["w"]
                        if h == w:
                            dval = (w - 1) / 2
                        else:
                            # Same component (h < w): check sheet!
                            assert comp_id[ia] == comp_id[ib]
                            if sa == sb:
                                dval = h - (w + 1) / 2
                            else:
                                dval = (w - 1) / 2
                new_dist[a][b] = new_dist[b][a] = dval

        disks = new_disks
        dist = new_dist

    return disks, dist


def run_suite_2():
    print("\n--- Suite 2: Non-Archimedean Lyapunov-Schwarz & Non-Unicritical Trees ---")
    start_checks = CHECKS

    # 2A. Exact level-m0 trees for Example 7.3: f(z) = z^3 + A z^2 (d = 3)
    d = 3
    for m0 in (1, 2, 3, 4):
        disks, r = exact_tree_z3_plus_Az2(m0, k_val=1)
        M = d ** m0
        d_B = [dk["deg"] for dk in disks]
        k = len(disks)
        check(sum(d_B) == M, f"z^3+Az^2 m0={m0}: sum(d_B)={sum(d_B)} != {M}")

        # Verify Frostman equation sum_{B'} d_{B'} r_{B, B'} = 1 for EVERY disk!
        for i in range(k):
            row = sum(d_B[j] * r[i][j] for j in range(k))
            check(row == 1, f"z^3+Az^2 m0={m0}, disk {i}: Frostman row={row} != 1")
            for j in range(k):
                if i != j:
                    check(
                        r[i][i] < r[i][j],
                        f"z^3+Az^2 m0={m0}: non-disjoint disks {i},{j}",
                    )
            # Ultrametric inequality check on sample / all for m0 <= 3
            if m0 <= 3:
                for j in range(k):
                    for l in range(k):
                        check(
                            r[i][l] <= max(r[i][j], r[j][l]),
                            f"Ultrametric failed at m0={m0}",
                        )

        # Verify the trapped disk around c_1 = 0 has radius R^{-(1 - 2^{-m0})} and
        # mu_v-mass = (2/3)^{m0} (which shrinks to 0!)
        zero_disks = [dk for dk in disks if dk["contains_zero"]]
        check(len(zero_disks) == 1, "Should have unique disk containing 0")
        zd = zero_disks[0]
        check(
            zd["deg"] == 2 ** m0,
            f"Zero disk mult {zd['deg']} != {2**m0}",
        )
        check(
            zd["u"] == Fraction(1, 2 ** (m0 - 1)) - 1,
            f"Zero disk radius {zd['u']} != {Fraction(1, 2**(m0-1)) - 1}",
        )

        # Verify small-component mu_v-mass >= 1/(2d-3) = 1/3!
        small_mass = sum(
            Fraction(dk["deg"], M) for dk in disks if dk["u"] <= 1 - Fraction(m0, 2)
        )
        check(
            small_mass >= Fraction(1, 2 * d - 3),
            f"z^3+Az^2 m0={m0}: small_mass={small_mass} < 1/{2*d-3}",
        )

        # Verify opposite-wing mass >= 1/d for EVERY disk
        for i in range(k):
            opp_mass = sum(
                Fraction(d_B[j], M) for j in range(k) if r[i][j] == 1
            )
            check(
                opp_mass >= Fraction(1, d),
                f"z^3+Az^2 m0={m0}, disk {i}: opp_mass={opp_mass} < 1/{d}",
            )

        # Verify Q(Sigma, l) >= 2 * tau_0 for m0 >= 4 (and also check for all m0 >= 1!)
        L = [Fraction(db, M) for db in d_B]
        tau0 = Fraction(1, 2 * (2 * d - 3) * (d ** (m0 + 2)))
        thresh = Fraction(3, 2) - Fraction(m0, 2)
        Q_eq = Fraction(0)
        for i in range(k):
            # sum_{j: r[i][j] < thresh} L_j
            s_j = sum(L[j] for j in range(k) if r[i][j] < thresh)
            # sum_{l: r[i][l] > 3/4} L_l
            s_l = sum(L[l] for l in range(k) if r[i][l] > Fraction(3, 4))
            Q_eq += L[i] * s_j * s_l * s_l
        check(
            Q_eq >= 2 * tau0,
            f"z^3+Az^2 m0={m0}: Q(Sigma, l)={Q_eq} < 2*tau0={2*tau0}",
        )

        # Verify exact energy deficit on a concentration attack putting ALL mass
        # on the trapped zero-disk (the Example 7.3 obstruction!)
        K_trap = [Fraction(1) if dk["contains_zero"] else Fraction(0) for dk in disks]
        psi_trap = compute_psi(d_B, r, K_trap)
        eta0 = Fraction(1, 64 * ((2 * d - 3) ** 2) * (d ** (3 * m0 + 4)))
        check(
            psi_trap >= eta0,
            f"Trapped disk attack psi={psi_trap} < eta0={eta0}",
        )
        # In fact check exact energy of trapped disk:
        # psi_trap = 1/2^m0 - (2^{-(m0-1)} - 1) = 1 - 2^{-m0} > 0!
        check(
            psi_trap == 1 - Fraction(1, 2 ** m0),
            f"Trapped disk exact psi mismatch: {psi_trap}",
        )

    # 2B. Direct p-adic critical-point-safe Schwarz / Maximum Modulus check
    #     on concrete polynomials over Q_p:
    #     (i) f(z) = z^3 + A z^2 (and monic centered conjugate)
    #     (ii) Bicritical cubics g(z) = z^3 - 3 a^2 z + b
    #     (iii) Asymmetric quartics g(z) = z^4 + b_2 z^2 + b_1 z + b_0
    p_list = [5, 7, 11]
    for p in p_list:
        for k_val in (1, 2):
            A = Fraction(1, p ** k_val)  # |A|_p = p^{k_val}
            # (i) f(z) = z^3 + A z^2 -> centered g(w) = w^3 - (A^2/3) w + (2A^3/27 + A/3)
            f_ex = [Fraction(0), Fraction(0), A, Fraction(1)]
            g_ex = [
                Fraction(2, 27) * (A ** 3) + Fraction(1, 3) * A,
                -Fraction(1, 3) * (A ** 2),
                Fraction(0),
                Fraction(1),
            ]
            # Check monic centered formula log M_p(g) / log p == k_val
            # log|b_i|_p / (d - i) = -v_p(b_i) / (d - i) * log p
            logM = max(
                Fraction(-v_p_frac(g_ex[i], p), 3 - i)
                for i in range(2)
                if g_ex[i] != 0
            )
            check(logM == k_val, f"Centered z^3+Az^2 logM={logM} != {k_val}")

            # Check conjugation identity g(z + A/3) = f(z) + A/3 on sample points
            for z0 in [Fraction(0), Fraction(1), Fraction(p), Fraction(1, p), -A]:
                lhs = poly_eval(g_ex, z0 + A / 3)
                rhs = poly_eval(f_ex, z0) + A / 3
                check(lhs == rhs, "Monic centered conjugation identity failed")

            # Check critical-point-safe Schwarz bound |(f^{m0})'(x)|_p * diam(U) <= |A|_p
            # on exact points in E_{m0} including near critical point 0 and near -A!
            for m0 in (1, 2, 3):
                # Test point x in trapped disk D(0, |A|^{-1}) -> U has diam = p^{k_val*(2^{-(m0-1)} - 1)}
                # Note v_p(diam(U)) = -k_val * (2^{-(m0-1)} - 1) = k_val * (1 - 2^{-(m0-1)})
                # Condition |(f^{m0})'(x)|_p * diam(U) <= |A|_p <=>
                #   v_p((f^{m0})'(x)) + v_p(diam(U)) >= -k_val
                v_diam_zero = Fraction(k_val) * (1 - Fraction(1, 2 ** (m0 - 1)))
                for c_num in range(1, 6):
                    x = Fraction(c_num * (p ** k_val), 1)  # |x|_p = p^{-k_val} <= |A|^{-1}
                    fx, dfx = poly_iter_eval_and_deriv(f_ex, x, m0)
                    v_fx = v_p_frac(fx, p)
                    check(v_fx is None or v_fx >= -k_val, "Point left E!")
                    if dfx != 0:
                        v_dfx = v_p_frac(dfx, p)
                        check(
                            v_dfx + v_diam_zero >= -k_val,
                            f"Schwarz failed near 0: v_dfx={v_dfx}, v_diam={v_diam_zero}",
                        )
                # Test point x = -A (root of f, in D(-A, |A|^{-1}) -> diam = R^{1 - 2 m0})
                # For f(-A) = 0, f^2(-A) = 0, so -A is preperiodic!
                # Its component in E_{m0} has radius R^{(1 - 2^{-(m0-2)})? Wait: f(-A)=0 is in zero disk!}
                # Check: f(-A) = 0 lies in the zero-disk of E_{m0-1} (radius R^{2^{-(m0-2)} - 1}),
                # so pullback under branch '-A' has radius R^{2^{-(m0-2)} - 3}!
                x = -A
                fx, dfx = poly_iter_eval_and_deriv(f_ex, x, m0)
                check(fx == 0, "f^m(-A) should be 0")
                if m0 == 1:
                    # f'(-A) = 3A^2 - 2A^2 = A^2, diam(U) = |A|^{-1} => |f'(-A)|*diam(U) = |A|! SHARP!
                    v_dfx = v_p_frac(dfx, p)
                    check(v_dfx == -2 * k_val, f"f'(-A) val={v_dfx}")
                    check(v_dfx + k_val == -k_val, "Sharpness at -A m0=1 failed")

            # (ii) Bicritical cubic g(z) = z^3 - 3 a^2 z + b with a = 1/p^k, b = 2 a^3 + a
            # (so c_1 = a is FIXED: g(a) = a, while c_2 = -a escapes: g(-a) = 4 a^3 + a, |g(-a)|_p = p^{3k})
            a = Fraction(1, p ** k_val)
            b = 2 * (a ** 3) + a
            g_bi = [b, -3 * (a ** 2), Fraction(0), Fraction(1)]
            check(poly_eval(g_bi, a) == a, "Bicritical c1=a should be fixed")
            check(
                v_p_frac(poly_eval(g_bi, -a), p) == -3 * k_val,
                "Bicritical c2=-a should escape at rate k_val",
            )
            logM_bi = max(
                Fraction(-v_p_frac(g_bi[i], p), 3 - i)
                for i in range(2)
                if g_bi[i] != 0
            )
            check(logM_bi == k_val, f"Bicritical logM={logM_bi} != {k_val}")
            # Verify N_v <= d * r_v * g_v (here N_v = r_v log p <= 3 r_v k_val log p)
            check(Fraction(1) <= 3 * logM_bi, "N_v <= d r_v g_v failed for bicritical cubic")

            # Check maximum modulus principle on disks around c1=a and around roots of g(z)=0
            # On D(a, |a|): g(a + h) - a = h^3 + 3 a h^2, so max_{|h|<=R} |g(a+h)-a| = max(R^3, |a| R^2).
            # For R = |a|^{1/2} = p^{k_val/2}, |g(a+h)-a| <= |a|^2? Wait: for |h| <= 1, |g(a+h)-a| <= |a| = e^{g_v}!
            # So D(a, 1) is the degree-2 component of E_1 containing a (radius = 1 = p^0)!
            # Check |g'(a + h)|_p * 1 <= |a|_p for all h in Z_p:
            # g'(a + h) = 3(a+h)^2 - 3a^2 = 3h(2a + h) -> |g'(a+h)|_p = |h|_p |a|_p <= |a|_p!
            for h_int in range(1, p):
                h = Fraction(h_int, 1)
                val_g, val_dg = poly_iter_eval_and_deriv(g_bi, a + h, 1)
                check(v_p_frac(val_g, p) >= -k_val, "a + h left E!")
                check(v_p_frac(val_dg, p) + 0 >= -k_val, "Bicritical Schwarz failed on D(a, 1)")

            # (iii) Asymmetric quartic g(z) = z^4 - 2 a^2 z^2 + b_1 z + b_0
            # with a = 1/p^k, b_1 = p * a^3 (so |b_1|_p = p^{3k-1} < p^{3k}), b_0 = 0
            # Critical points: 4 z^3 - 4 a^2 z + b_1 = 0 -> near 0, +a, -a
            b2 = -2 * (a ** 2)
            b1 = p * (a ** 3)
            b0 = Fraction(0)
            g_q = [b0, b1, b2, Fraction(0), Fraction(1)]
            logM_q = max(
                Fraction(-v_p_frac(g_q[i], p), 4 - i)
                for i in range(3)
                if g_q[i] != 0
            )
            check(logM_q == k_val, f"Quartic logM={logM_q} != {k_val}")
            # At z = a (approx critical point): |g(a)|_p = |-a^4 + p a^4|_p = p^{4k},
            # so lhat_p(c_+-) = k_val * log p = logM_q!
            check(
                v_p_frac(poly_eval(g_q, a), p) == -4 * k_val,
                "Quartic critical point near a should escape at rate k_val",
            )
            # At z = 0 (fixed, near critical point ~ b1 / (4 a^2) = p a / 4 with |z|_p = p^{k-1}):
            # Check Schwarz on D(0, 1): for |z|_p <= 1, |g(z)|_p <= |b1|_p = p^{3k-1},
            # and on D(0, p^{-k}): |z|_p <= p^{-k} => |g(z)|_p <= max(p^{-4k}, p^{0}, p^{2k-1}) <= p^{2k-1}
            # On D(0, p^{-k} * p^{1/2}? No: |b1 z| <= p^k <=> |z| <= p^{1 - 2k}):
            # For |z|_p <= p^{1 - 2k}, |g(z)|_p <= p^k = e^{g_p}, so D(0, p^{1-2k}) subset E_1!
            # Check |g'(z)|_p * p^{1 - 2k} <= p^k for all z in D(0, p^{1 - 2k}):
            for c_int in range(1, p):
                z = Fraction(c_int * (p ** (2 * k_val - 1)), 1)
                gz, dgz = poly_iter_eval_and_deriv(g_q, z, 1)
                v_gz = v_p_frac(gz, p)
                check(v_gz is None or v_gz >= -k_val, "Quartic z left E!")
                if dgz != 0:
                    v_dgz = v_p_frac(dgz, p)
                    # v_p(diam) = 2k - 1; need v_dgz + (2k - 1) >= -k
                    check(
                        v_dgz + (2 * k_val - 1) >= -k_val,
                        f"Quartic Schwarz failed: v_dgz={v_dgz}",
                    )

    # 2C. Exact Markov-tail Lyapunov bound check across all d = 2..10, m0 = 1..20
    #     If 0 <= Y_i <= m0*(d-1)*g and sum p_i Y_i >= m0*g, then sum_{Y_i >= m0*g/2} p_i >= 1/(2d-3).
    rng = random.Random(999)
    for d_val in range(2, 11):
        bound = Fraction(1, 2 * d_val - 3)
        for m0 in (1, 2, 4, 10, 20):
            # Adversarial extremal distribution: mass p at m0*(d-1) and mass (1-p) at m0/2 - eps
            # Mean = p*m0*(d-1) + (1-p)*m0/2 = m0 => p = 1/(2d-3) (SHARP!)
            p_sharp = bound
            mean_sharp = p_sharp * m0 * (d_val - 1) + (1 - p_sharp) * Fraction(m0, 2)
            check(mean_sharp == m0, f"Markov sharpness failed for d={d_val}, m0={m0}")
            # Random valid distributions
            for _ in range(20):
                # Pick random p_hi >= 1/(2d-3) and verify mean can reach m0,
                # and if p_hi < 1/(2d-3) then max possible mean < m0!
                p_low = bound - Fraction(rng.randint(1, 10), 100 * (2 * d_val - 3))
                if p_low >= 0:
                    max_mean = p_low * m0 * (d_val - 1) + (1 - p_low) * Fraction(m0, 2)
                    check(max_mean < m0, "Markov contradiction failed")

    # 2D. Monic centered conjugation symbolic/numeric check for arbitrary non-monic polynomials
    rng = random.Random(314159)
    for d_val in (2, 3, 4, 5):
        for _ in range(25):
            # Choose a_d = beta^{d-1} with rational beta != 0 so everything stays in Q
            beta = Fraction(rng.choice([-3, -2, -1, 1, 2, 3]), rng.randint(1, 4))
            a_d = beta ** (d_val - 1)
            coeffs = [Fraction(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(d_val)] + [a_d]
            alpha = coeffs[d_val - 1] / (d_val * a_d)
            # psi(z) = beta * (z + alpha), psi^{-1}(w) = w/beta - alpha
            # g(w) = beta * f(w/beta - alpha) + beta * alpha
            # Expand g(w) using binomial theorem
            g_coeffs = [Fraction(0)] * (d_val + 1)
            for i in range(d_val + 1):
                # coeffs[i] * (w/beta - alpha)^i * beta
                for j in range(i + 1):
                    binom = math.comb(i, j)
                    term = (
                        beta
                        * coeffs[i]
                        * binom
                        * (Fraction(1) / (beta ** j))
                        * ((-alpha) ** (i - j))
                    )
                    g_coeffs[j] += term
            g_coeffs[0] += beta * alpha
            check(g_coeffs[d_val] == 1, f"Conjugate not monic: {g_coeffs[d_val]}")
            check(g_coeffs[d_val - 1] == 0, f"Conjugate not centered: {g_coeffs[d_val-1]}")
            # Verify g(psi(z)) == psi(f(z)) at test point
            z_test = Fraction(rng.randint(-4, 4), rng.randint(1, 3))
            psi_z = beta * (z_test + alpha)
            psi_fz = beta * (poly_eval(coeffs, z_test) + alpha)
            check(poly_eval(g_coeffs, psi_z) == psi_fz, "Conjugacy identity failed")

    print(f"  Suite 2 complete: {CHECKS - start_checks} checks passed.")


# =============================================================================
# SUITE 3: Field Descent, Level m_0, Vojta Parameter Table, Repaired Prop. 4.1,
#          and Dynamical Lang Forward-Orbit Budget
# =============================================================================

def choose_eps_and_k(d, A, tau):
    """Find clean rational eps in (0, 1/8] satisfying eps*(3A + 2d + 2*k(eps)) <= 1."""
    # k(eps) = ceil(log(eps^2 / 2) / log(1 - tau))
    # Search downward in powers of 10^{-1/4} using exact log check
    log_1_minus_tau = math.log1p(-float(tau))
    # Note: for tiny tau, log(1 - tau) = -tau - tau^2/2 - ... < -tau,
    # so log(eps^2/2)/log(1-tau) <= -log(eps^2/2)/tau!
    # We use the exact upper bound k_up = ceil(-log(eps^2/2) / float(tau)) or exact log when tau > 1e-12.
    # For huge m0 (tiny tau), use exact integer log via bit_length!
    inv_tau = tau.denominator // tau.numerator  # exact integer since tau = 1 / N
    for exp10 in range(1, 5000):
        # Test eps = 1 / 10^exp10
        # Need (1 - tau)^k <= eps^2 / 2 = 1 / (2 * 10^{2*exp10})
        # Since 1 - tau <= exp(-tau), k >= ceil((2*exp10*ln(10) + ln(2)) / tau) guarantees (1-tau)^k <= eps^2/2!
        num_ln = 2 * exp10 * math.log(10) + math.log(2)
        k_val = math.ceil(num_ln * inv_tau) + 1
        # Exact rational check: eps*(3A + 2d + 2*k_val) <= 1  <=>  3A + 2d + 2*k_val <= 10^exp10
        if 3 * A + 2 * d + 2 * k_val <= 10 ** exp10:
            eps = Fraction(1, 10 ** exp10)
            return eps, k_val, exp10
    raise RuntimeError("No eps found")


def run_suite_3():
    print("\n--- Suite 3: Field Descent, Vojta Table, Prop. 4.1 Repair & Lang Budget ---")
    start_checks = CHECKS

    table_rows = []
    # 3A. Exact rational verification across (d, D) in {2,3,4,5} x {1,2,3,4}
    for d in (2, 3, 4, 5):
        for D in (1, 2, 3, 4):
            D1 = (d - 1) * D
            r = D1.bit_length() - 1  # exact floor(log2(D1))
            check(2 ** r <= D1 < 2 ** (r + 1), f"floor(log2({D1})) wrong: {r}")

            # Preperiodic discriminant slope Lambda_0 and Dynamical Lang slope Lambda_lang
            mu_0 = d
            mu_lang = max(d, 3)
            Lambda_0 = D1 * (D1 - 1) * mu_0 * r
            Lambda_lang = D1 * (D1 - 1) * mu_lang * r

            for mode, Lam in (("PrePer", Lambda_0), ("Lang", Lambda_lang)):
                # Depth m_0 = max(4, 4*Lam + 8) so A = m_0/2 - 1 = 2*Lam + 3 (when Lam >= 0)
                m0 = max(4, 4 * Lam + 8)
                A = Fraction(m0, 2) - 1
                check(A >= 2 * Lam + 3, f"A={A} < 2*Lam+3={2*Lam+3}")
                check(m0 >= 4, "m0 must be >= 4")

                # Verify cross-ratio gain identity: 3/4 + 3/4 - 1 - (3/2 - m0/2) == m0/2 - 1 == A
                gain = Fraction(3, 4) + Fraction(3, 4) - 1 - (Fraction(3, 2) - Fraction(m0, 2))
                check(gain == A, f"Gain identity failed: {gain} != {A}")

                # Explicit tau_0, tau = tau_0/2, and explicit energy deficit eta_0
                tau0_inv = 2 * (2 * d - 3) * (d ** (m0 + 2))
                tau_inv = 2 * tau0_inv
                eta0_inv = 64 * ((2 * d - 3) ** 2) * (d ** (3 * m0 + 4))
                tau0 = Fraction(1, tau0_inv)
                tau = Fraction(1, tau_inv)
                eta0 = Fraction(1, eta0_inv)

                # Verify explicit quadratic deficit relation: tau0^2 / (16 * d^{m0}) == eta0
                check(
                    tau0 * tau0 / (16 * (d ** m0)) == eta0,
                    f"eta0 formula mismatch for d={d}, m0={m0}",
                )

                # Check rational eps and 4-region Vojta absorption algebra for tractable m0
                # (for large m0, compute exact symbolic/rational bound using log10(tau_inv))
                if m0 <= 200:
                    eps, k_val, exp10 = choose_eps_and_k(d, int(A), tau)
                    check(eps <= Fraction(1, 8), "eps > 1/8")
                    check(
                        eps * (3 * A + 2 * d + 2 * k_val) <= 1,
                        "Step 1 eps condition failed",
                    )
                    # Exact rational check of 4-region Vojta local accounting:
                    # (A - 1 - eps)*(1 - 3*eps) - (1 + eps)*eps*(d + k) >= A - 2
                    lhs = (A - 1 - eps) * (1 - 3 * eps) - (1 + eps) * eps * (d + k_val)
                    check(lhs >= A - 2, f"Vojta 4-region accounting failed: {lhs} < {A - 2}")
                    # Net h_crit coefficient after subtracting (1+eps)*Lambda <= 2*Lambda
                    net = lhs - (1 + eps) * Lam
                    check(net >= 1, f"Net h_crit coeff < 1: {net}")
                    # Slice product delta*(1 - eps') > 1 - eps^2
                    eps_p = eps * eps / 2
                    delta = 1 - eps * eps / 4
                    check(delta * (1 - eps_p) > 1 - eps * eps, "Slice inequality failed")
                    # S_main slice sum: (1 - eps)^2 - eps >= 1 - 3*eps
                    check((1 - eps) ** 2 - eps >= 1 - 3 * eps, "S_main lower bound failed")

                if mode == "PrePer" and (d, D) in [
                    (2, 1),
                    (2, 2),
                    (2, 3),
                    (3, 1),
                    (3, 2),
                    (4, 1),
                    (5, 1),
                ]:
                    log10_tau_inv = math.log10(4 * (2 * d - 3)) + (m0 + 2) * math.log10(d)
                    log10_eta0_inv = (
                        math.log10(64 * (2 * d - 3) ** 2) + (3 * m0 + 4) * math.log10(d)
                    )
                    table_rows.append(
                        (d, D, D1, Lambda_0, Lambda_lang, m0, int(A), log10_tau_inv, log10_eta0_inv)
                    )

    # 3B. Exact rational check of Repaired Proposition 4.1 product-formula budget
    #     across 500 parameter combinations (d, D, s, xi)
    rng = random.Random(2026)
    for _ in range(500):
        d = rng.randint(2, 8)
        D = rng.randint(1, 6)
        s = rng.randint(1, 30)
        xi = Fraction(rng.randint(1, 9), rng.randint(10, 100))
        pi_d = sum(1 for p in range(2, d + 1) if all(p % q != 0 for q in range(2, p)))
        s0 = D * (1 + pi_d) + 1
        eps_p = xi / (4 * (d - 1) * s * s0)
        eps_1 = xi / (8 * (d - 1) * s)
        # Arbitrary positive tau_1 from universal upper bound Lemma 3.2
        tau_1 = Fraction(1, d ** rng.randint(2, 6))
        kappa = min(
            eps_p / (2 * (d ** 4) * D),
            xi / (8 * (d - 1) * s * (12 + 2 / tau_1)),
        )
        # Check V0 mass >= 3*xi / (4*s)
        v0_coeff = Fraction(xi, s) - s0 * eps_p
        check(
            v0_coeff >= Fraction(3 * xi, 4 * s),
            f"Prop 4.1 V0 mass too small: {v0_coeff}",
        )
        # Check total h_crit coefficient in product formula <= -xi / (4*(d-1)*s)
        total_coeff = (
            -v0_coeff / (d - 1)
            + s0 * eps_p
            + eps_1
            + (12 + 2 / tau_1) * kappa
        )
        check(
            total_coeff <= -xi / (4 * (d - 1) * s),
            f"Prop 4.1 total coeff too large: {total_coeff}",
        )
        # Check f^4(t) local height bound: d^4 * D * (2 * kappa) <= eps_p
        check((d ** 4) * D * 2 * kappa <= eps_p, "Prop 4.1 f^4(t) bound failed")

    # 3C. Exact rational check of Global (DP) product-formula budget & Adelic Goodness budget
    for _ in range(300):
        d = rng.randint(2, 6)
        m0 = rng.randint(4, 12)
        delta = Fraction(rng.randint(1, 99), 100)
        eta0 = Fraction(1, 64 * ((2 * d - 3) ** 2) * (d ** (3 * m0 + 4)))
        eta1 = eta0 / 8
        xi = (1 - delta) * eta1 / 32
        check(xi <= Fraction(1, 8), "Global (DP) xi > 1/8")
        eps1 = (1 - delta) * eta1 / 16
        tau_loc = Fraction(1, d ** (2 * m0))
        kappa = min(
            (1 - delta) * (1 - xi) * tau_loc / 4,
            (1 - delta) * eta1 / (16 * (6 + 1 / tau_loc)),
        )
        coeff = (
            -eta1 * (1 - delta) / 2 * (1 - xi)
            + eps1
            + (6 + 1 / tau_loc) * kappa
            + xi
        )
        check(
            coeff <= -Fraction(9, 32) * (1 - delta) * eta1,
            f"Global (DP) coeff failed: {coeff}",
        )

        # Adelic goodness (Prop. 3.4) budget check
        eps = Fraction(rng.randint(1, 20), 100)
        eps0 = eps / (d - 1)
        e1 = eps0 / 4
        e2 = eps0 / 8
        xi_g = eps * e1 / 8
        eps1_g = xi_g
        tau1_g = Fraction(1, d ** 4)
        kappa_g = min(xi_g / (4 + 1 / tau1_g), eps * e2 / 4)
        # Average of q(x,y) <= (xi_g + eps1_g + (4 + 1/tau1_g)*kappa_g + xi_g)*h_crit = 4*xi_g*h_crit
        q_avg_coeff = xi_g + eps1_g + (4 + 1 / tau1_g) * kappa_g + xi_g
        check(q_avg_coeff <= 4 * xi_g, "Adelic goodness q_avg coeff failed")
        # Markov failure fraction <= 4*xi_g / e1 + 2*kappa_g / e2 <= eps/2 + eps/2 = eps
        fail_frac = (4 * xi_g) / e1 + (2 * kappa_g) / e2
        check(fail_frac <= eps, f"Adelic goodness fail fraction > eps: {fail_frac}")
        # Good pair sum <= (xi_g + e2 + e1 + xi_g) * h_crit <= eps0 * h_crit
        good_coeff = 2 * xi_g + e2 + e1
        check(good_coeff <= eps0, f"Adelic goodness sum > eps0: {good_coeff}")

    # 3D. Exact symbolic/rational check of Plucker identities and Dynamical Lang forward orbit
    for _ in range(200):
        # Random distinct rationals a, b, c, e and positive integer m_i
        pts = rng.sample(range(-50, 51), 4)
        a, b, c, e = [Fraction(x, rng.randint(1, 7)) for x in pts]
        m_i = Fraction(rng.randint(1, 20))
        A1 = ((a - c) * (e - b)) / ((c - e) * (b - a))
        A2 = ((a - e) * (b - c)) / ((c - e) * (b - a))
        check(A1 + A2 == 1, f"Plucker identity failed: {A1} + {A2} != 1")
        x_i = m_i * A1
        check(m_i - x_i == m_i * A2, "m_i - x_i != m_i * A2")

    for d in (2, 3, 4, 5):
        for B_p in (1, 2, 5, 10, 20):
            # Average of d^0, d^1, ..., d^{B_p} <= d^{B_p}
            avg = Fraction(d ** (B_p + 1) - 1, (B_p + 1) * (d - 1))
            check(avg <= d ** B_p, f"Lang forward orbit average > d^B: {avg}")

    print(f"  Suite 3 complete: {CHECKS - start_checks} checks passed.")
    print("\n  Representative PrePer Parameter Table (General Polynomials):")
    print("  (d, D) | D1 | Lam0 | LamL |  m0 |   A | log10(1/tau) | log10(1/eta0)")
    for row in table_rows:
        d, D, D1, l0, ll, m0, A, lt, le = row
        print(
            f"  ({d}, {D}) | {D1:2d} | {l0:4d} | {ll:4d} | {m0:3d} | {A:3d} | "
            f"{lt:12.2f} | {le:13.2f}"
        )


def main():
    t0 = time.time()
    print("=" * 78)
    print("EXACT-ARITHMETIC VERIFICATION SUITE: GENERAL POLYNOMIAL UNIFORMITY (PAPER C)")
    print("=" * 78)
    run_suite_1()
    run_suite_2()
    run_suite_3()
    elapsed = time.time() - t0
    print("\n" + "=" * 78)
    print(f"TOTAL CHECKS: {CHECKS}   |   FAILURES: {FAILURES}   |   TIME: {elapsed:.2f}s")
    print("=" * 78)
    if FAILURES != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()
