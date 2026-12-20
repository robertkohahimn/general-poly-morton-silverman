# Degree-Uniform Boundedness and Dynamical Lang Bounds for All Polynomials from Vojta's Conjecture

**Author:** Minh Khoa Pham (`Independent researcher`) · **License:** CC BY 4.0  
**Preprint:** [`hexagon:2612.04932v1`](https://hexagonmath.org/abs/2612.04932)  
**Prequel (Unicritical Polynomials):** [`hexagon:2612.04762v1`](https://hexagonmath.org/abs/2612.04762) ([`unicritical-morton-silverman`](https://github.com/robertkohahimn/unicritical-morton-silverman))

## Headline Results (Assuming Vojta's Bounded-Degree Truncated Height Conjecture)
1. **Full Degree-Uniform Morton–Silverman & Dynamical Lang for All Polynomials:** Resolves Hypothesis `(DP)` of `hexagon:2612.04762v1` unconditionally for all degree-$d$ polynomials $f \in K[z]$ ($d \ge 2$) over number fields $K$ of bounded degree $[K:\mathbb{Q}] \le D$: $\#\operatorname{PrePer}(f, K) \le B(d, D)$ and $\hat{h}_f(P) \ge \kappa_1(d, D)\max\{1, h_{\mathrm{crit}}(f)\}$ for every non-preperiodic $P \in K$.
2. **Depth-Equidistribution & Exact Frostman Merger-LSC Energy Theorem:** Combines a critical-point-safe Berkovich Lyapunov–Schwarz bound ($\mu_v\{Y_{m_0} \ge \frac{1}{2}m_0 g_v\} \ge \frac{1}{2d-3}$), a four-line merger-equivalence proof for arbitrary balanced $m_0$-structures, an open quadruple-mass functional $Q(\Sigma, \vec{k})$, and the exact closed-form Frostman energy identity $\psi(\Sigma, \vec{k}) = \sum_B K_B^2/d_B - \sum_{B,B'} K_B K_{B'} r_{B,B'}$—simultaneously repairing a continuity imprecision in Looper (2021, p. 18; explicit jump $\Delta\psi = 2/9$ at $d = 3$) and proving the explicit quadratic deficit $\psi(\Sigma, \vec{k}) \ge \sum_B (K_B - L_B)^2/d_B$.
3. **Degree-Uniform Critical-Height Concentration & Adelic Goodness:** Complete, gap-free proof repairing three upstream gaps in Looper (2021, Proposition 4.1) using exclusively $K$-rational subsets.

## Repository Layout & Verification
- `main.tex` — Complete single-pass `amsart` manuscript.
- `anc/verify_general_poly.py` — Pure standard-library exact-rational Python verification suite (**126,599 checks, 0 failures**). Run: `python3 anc/verify_general_poly.py`
- `lean/GeneralPolyUniformity.lean` & `lean/lean-toolchain` — Standalone core Lean 4.33.1 formalization (**23 audited theorems** / 15 main theorems + helpers, zero `sorry`, zero external imports, standard axioms only). Run: `cd lean && lean GeneralPolyUniformity.lean`
