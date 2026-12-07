# A Trust Region Method for the Optimization of Noisy Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Shigeng Sun and Jorge Nocedal**, *A Trust Region Method for the Optimization of Noisy Functions* (`arXiv:2201.00973v1`, manuscript dated 2022-01-02, submitted 2022-01-03).

## Formalization Notes

All items below refer strictly to the compiled text of `main.tex` (lines 1–750, before `\end{document}`, manuscript dated 2022-01-02).

### Statement and Proof Discrepancies

#### 1. Strict inequality in Lipschitz gradient condition (Assumption 3.1, lines 236–241)

- **Source statement**: Assumption 3.1 defines Lipschitz continuous differentiability of $f$ with constant $L$ by the strict inequality
  $$\| g(x) - g(y) \| < L \| x - y \|.$$
- **Note**: For $x = y$, both sides vanish, giving $0 < 0$; hence no function on a nonempty space satisfies the literal strict inequality for all $x, y$. Even restricted to $x \neq y$, an $L$-smooth function with tight Lipschitz constant $L$ (such as $f(x) = \frac{1}{2}\|x\|^2$ with $L = 1$) satisfies equality rather than strict inequality.
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2201_00973.not_exists_strict_lipschitzGrad` (`Papers/arxiv_2201_00973/Witnesses.lean`): proves that no map $g : E \to E$ on any normed additive group $E$ can satisfy $\forall x\, y,\, \|g(x) - g(y)\| < L \|x - y\|$.
  - `Papers.arxiv_2201_00973.exists_hasLipschitzGrad_not_strict` (`Papers/arxiv_2201_00973/Witnesses.lean`): shows on `EuclideanSpace ℝ (Fin 2)` that `diagQuadObj ![1, 1]` has $1$-Lipschitz gradient yet fails the off-diagonal strict bound.
- **Amended formalization**: All results use the standard non-strict bound $0 \le L$ and $\|g(x) - g(y)\| \le L \|x - y\|$ via `TauCeti.HasLipschitzGrad L f g`.

#### 2. Strict parameter gap `c₀ < c₁` for rejection contraction (Algorithm 1 line 177 and Theorem 3.6, line 462)

- **Source statement**: Algorithm 1 specifies parameter bounds $0 < c_0 \le c_1 < c_2 < 1$, shrinks $\Delta_k$ when $\rho_k < c_1$, keeps $\Delta_{k+1} = \Delta_k$ when $c_1 \le \rho_k \le c_2$, and accepts a step only when $\rho_k > c_0$. In the proof of Theorem 3.6 (line 462), the paper writes: *"When a step is not accepted, $\rho_k < c_0 < c_1$, and Algorithm 1 will reduce the trust region radius."*
- **Note**: Because rejection occurs whenever $\rho_k \le c_0$ and Algorithm 1 allows $c_0 = c_1$, an iterate with $\rho_k = c_0 = c_1$ is rejected ($x_{k+1} = x_k$) while the trust-region radius remains unchanged ($\Delta_{k+1} = \Delta_k$). Consequently, the iterates can stall permanently outside $C_1$ even when all standing assumptions hold with positive noise ($\varepsilon_g > 0$).
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2201_00973.counterexample_c₀_eq_c₁` (`Papers/arxiv_2201_00973/GlobalConvergence.lean`) on $\mathbb{R}$.
  - `Papers.arxiv_2201_00973.exists_euclidean_fin2_c₀_eq_c₁_stall` (`Papers/arxiv_2201_00973/Witnesses.lean`) on `EuclideanSpace ℝ (Fin 2)` with `f = diagQuadObj ![1, 1]`, `c₀ = c₁ = 1 / 4`, `ε_g = 1 > 0`, `B k = 0`, `x₀ = (100, 0)`, and `Δ₀ = 150`, where every standing assumption holds and $\rho_k = 1/4$ at every step, stalling permanently at $x_k = (100, 0) \notin C_1$.
- **Amended formalization**: `Papers.arxiv_2201_00973.frequently_accepted_of_radius_lower_bound`, `Papers.arxiv_2201_00973.frequently_mem_criticalRegion₁`, `Papers.arxiv_2201_00973.frequently_norm_grad_le_add_of_pos`, `Papers.arxiv_2201_00973.liminf_norm_grad_le`, `Papers.arxiv_2201_00973.tendsto_norm_grad_zero_of_zero_noise`, and `Papers.arxiv_2201_00973.eventually_mem_levelSetC₂` include the sharp hypothesis `hc₀₁ : cfg.c₀ < cfg.c₁`.

#### 3. Zero-noise boundary `ε_f = ε_g = 0` and the `ε_g = 0, ε_f > 0` proof step in Theorem 3.6 (lines 438–468)

- **Source statement**: Theorem 3.6 states that under Assumptions 3.1–3.5, $\{x_k\}$ visits $C_1 = \{x : \|g(x)\| \le (r + 1)\varepsilon_g + \beta / 2\}$ infinitely often, using $\mu = \varepsilon_g / 2$ in Lemma 3.
- **Discrepancy (two parts)**:
  1. When $\varepsilon_f = \varepsilon_g = 0$ (explicitly considered in lines 427 and 738), $C_1 = \{x : g(x) = 0\}$. Even with $c_0 < c_1$ and all Assumptions 3.1–3.5 satisfied, a Cauchy-step trajectory need not hit an exact stationary point in finite time.
  2. When $\varepsilon_g = 0$ and $\varepsilon_f > 0$, choosing $\mu = \varepsilon_g / 2 = 0$ violates Lemma 3's hypothesis $\mu > 0$: both the strict inequality on line 455 ($\eta + r\varepsilon_g + \frac{1}{2}r\varepsilon_g > r\varepsilon_g + \eta + \mu$) and the positive lower bound on line 465 ($\frac{c_0}{2\nu r M}(\frac{\varepsilon_g}{2}\beta + \frac{\varepsilon_g^2}{4}) > 0$) collapse to equalities ($\eta = \eta$ and $0 = 0$). However, the theorem conclusion itself remains true when $\varepsilon_g = 0, \varepsilon_f > 0$ because $\Delta_k \in \{\Delta_0 \nu^m : m \in \mathbb{Z}\}$ is discrete and bounded away from $\bar\Delta / \nu$ from above (`Papers.arxiv_2201_00973.IsNoisyTrustRegionRun.exists_min_radius_gt_of_pos`).
- **Compiling Lean counterexamples**:
  - `Papers.arxiv_2201_00973.counterexample_zero_noise_never_visits_C₁` (`GlobalConvergence.lean`) and `Papers.arxiv_2201_00973.exists_euclidean_fin2_zero_noise_never_visits_C₁` (`Witnesses.lean`): on `EuclideanSpace ℝ (Fin 2)` with `defaultNoisyTRParams` (`c₀ < c₁`), $\varepsilon_f = \varepsilon_g = 0$, $f(x) = \frac{1}{2}\|x\|^2$, $B_k = 2I$, $x_0 = (1, 0)$, and exact Cauchy steps, all iterates satisfy $x_k = 2^{-k} x_0 \notin C_1$.
  - `Papers.arxiv_2201_00973.exists_zero_gradNoise_pos_funcNoise_mu_zero` (`Witnesses.lean`): verifies that at $\varepsilon_g = 0, \varepsilon_f = 1$, $\mu = \varepsilon_g / 2 = 0$ collapses both lines 455 and 465 to equalities.
- **Amended formalization**: `Papers.arxiv_2201_00973.frequently_mem_criticalRegion₁` proves infinitely-often visitation of $C_1$ under `0 < εf ∨ 0 < εg` (handling $\varepsilon_g = 0, \varepsilon_f > 0$ via lattice discreteness `Papers.arxiv_2201_00973.noisyFunRed_of_accepted_of_radius_ge`). For general $\varepsilon_f, \varepsilon_g \ge 0$ (including $\varepsilon_f = \varepsilon_g = 0$), `Papers.arxiv_2201_00973.frequently_norm_grad_le_add_of_pos` proves infinitely-often visitation for every $\mu > 0$ slack, `Papers.arxiv_2201_00973.liminf_norm_grad_le` establishes $\liminf_{k \to \infty} \|g(x_k)\| \le (r+1)\varepsilon_g + \beta/2$, and `Papers.arxiv_2201_00973.tendsto_norm_grad_zero_of_zero_noise` proves $\lim_{k \to \infty} \|g(x_k)\| = 0$ when $\varepsilon_f = \varepsilon_g = 0$.

#### 4. Intermediate gradient bound in Theorem 3.7 proof (Case 2, line 599)

- **Source statement**: In Case 2 of Theorem 3.7, line 599 substitutes $\|g(x_K)\| \le (r + 1)\varepsilon_g + \gamma$ *"since $x_K \in C_1$"* (where $\gamma = \eta + \varepsilon_g / 2$).
- **Note**: Membership $x_K \in C_1$ yields $\|g(x_K)\| \le (r + 1)\varepsilon_g + \beta / 2$. Whenever $\varepsilon_g > 0$, we have $\gamma = \beta / 2 - \frac{r - 1}{2}\varepsilon_g < \beta / 2$ (since $r > 2$), so $x_K \in C_1$ does not imply $\|g(x_K)\| \le (r + 1)\varepsilon_g + \gamma$.
- **Compiling Lean counterexample**: `Papers.arxiv_2201_00973.exists_mem_criticalRegion₁_grad_gt_add_trGamma` (`Papers/arxiv_2201_00973/Witnesses.lean`) exhibits $x = (6, 0) \in C_1$ on `EuclideanSpace ℝ (Fin 2)` for `defaultNoisyTRParams` ($r = 4$), $\varepsilon_f = 0, \varepsilon_g = 1, L = L_B = 1$, where $(r+1)\varepsilon_g + \gamma = 11/2 < 6 = \|g(x)\| \le 7$.
- **Amended proof**: Theorem 3.7 itself remains true without invoking line 599. On the sub-threshold segment $K + 1 \le j \le K + l$, accepted steps strictly decrease the true objective $f$ (`Papers.arxiv_2201_00973.f_sub_f_succ_pos_of_lt_barDelta`), keeping $f(x_j) \le f(x_{K+1}) \le f(x_K) + (2 + r(1 - c_0))\varepsilon_f$; for the remaining tail $j > K + l$ (Case 2b), noisy-objective monotonicity from $\tilde f(x_{K+l})$ together with `Papers.arxiv_2201_00973.two_mul_add_max_le_levelSetG` ($4\varepsilon_f + r(1 - c_0)\varepsilon_f \le 2\varepsilon_f + G$ for all admissible parameters) yields the desired bound.

### Formalization Notes

- **Initial radius positivity (Algorithm 1)**: Algorithm 1 initializes a trust-region radius $\Delta_0$; our trajectory predicate `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun` records the standard positivity assumption `0 < Δ 0`.
- **Zero Hessian norm (Lemma 1)**: Because Assumption 3.3 (`‖B_k‖ < L_B`) permits `B_k = 0`, the formalization models $\min(\Delta, \|\tilde g\| / \|\tilde B\|)$ via `Papers.arxiv_2201_00973.cauchyMinStep` (returning $\Delta$ when `‖B‖ = 0`) and guards ratio division in Lemma 1 (`Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_le`) with denominator positivity.
- **Unbounded `f` on `C₁` (Theorem 3.7)**: In `Papers.arxiv_2201_00973.levelSetC₂`, the real-valued `sSup (f '' C₁)` requires `BddAbove (f '' C₁)`; `Papers.arxiv_2201_00973.levelSetC₂EReal` formalizes the unconditional extended-real supremum without requiring boundedness above.
- **Strictness of minor inequalities**: Line 332 (Lemma 2) and line 483 (Proposition 1) write strict `<` / `>` where equality can hold at $\Delta_k = \bar\Delta$ or $m_k(0) = m_k(p_k)$, respectively; in both places the preceding inequality is strict, so the conclusions of Lemma 2 and Proposition 1 hold as stated. Similarly, Corollary 1, Lemma 3, and Corollary 2 hold for all `K, k : ℕ` without needing `K > 0` or `k > 0`.

## Source & Attribution

- **Title**: *A Trust Region Method for the Optimization of Noisy Functions*
- **Authors**: Shigeng Sun, Jorge Nocedal
- **Source**: [arXiv:2201.00973v1](https://arxiv.org/abs/2201.00973v1) (`arXiv math.OC`, manuscript dated 2022-01-02, submitted 2022-01-03)
- **Copyright**: Copyright © 2022 Shigeng Sun and Jorge Nocedal (retained by the authors under the source license).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: Provided without warranties under Section 5 of CC BY 4.0 (see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules, and `README.md` are an AI-generated formalization adapted from the source preprint `main.tex` (with the Lean 4 formalization licensed under Apache-2.0).
- **Non-Endorsement**: No endorsement by the original authors is implied.

## Scope

This formalization is verified in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) using `Papers.arxiv_2201_00973`.

- **Covered**: All mathematical definitions, assumptions, algorithmic transitions, and global convergence theorems in Sections 2, 3, and 5 of `main.tex`, generalized from $\mathbb{R}^n$ to arbitrary real inner product spaces (`NormedAddCommGroup E`, `InnerProductSpace ℝ E`) and instantiated on finite-dimensional `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 8)` objectives.
- **Section 4 & Supplementary Material**: Section 4's numerical MATLAB benchmarks and plots (and the separate un-`\input`ed `supp.tex` numerical experiment file) are empirical evaluations rather than formal theorems and are outside the formal proof scope; however, an integer-exponent ($\frac{1}{2}$-scaled) 8-dimensional diagonal quadratic variant inspired by Section 4.1 (where the paper uses $x^T \mathrm{diag}(10^{-5}, 10^{-4.75}, \dots, 10^{-3.25}) x$) and the small-radius classical ratio instability phenomenon are formally instantiated and verified in `Witnesses.lean`.
- **Statement Discrepancies**: Four discrepancies in the source (the strict `<` in Assumption 3.1, the boundary `c₀ = c₁` in Algorithm 1 / Theorem 3.6, the zero-noise boundary `ε_f = ε_g = 0` in Theorem 3.6 along with its `ε_g = 0, ε_f > 0` proof step, and the intermediate bound in Theorem 3.7 Case 2) are repaired sharply and documented with compiling counterexamples in `## Formalization Notes`.

## Modules

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2201_00973`](Papers/arxiv_2201_00973/) | Umbrella module re-exporting all four formalization modules. |
| [`Algorithm.lean`](Papers/arxiv_2201_00973/Algorithm.lean) | Nocedal–Wright Cauchy decrease lower bound (`cauchyMinStep`), parameter record (`NoisyTrustRegionParams`), bounded noise (`IsNoisyOraclePair`), classical & relaxed ratios, Algorithm 1 updates, trajectory predicate (`IsNoisyTrustRegionRun`), discrete radius grid property, and constructive `noisyTRIter` rollout. |
| [`ModelRatioBounds.lean`](Papers/arxiv_2201_00973/ModelRatioBounds.lean) | Combined Lipschitz/Hessian constant `modelErrorConst`, model-to-noisy-evaluation error bound, Lemma 1 (`noisyTrustRegionRatio_sub_one_abs_le`), Lemma 2 (`trustRegionRadius_succ_of_le`), Corollary 1 (`exists_forall_trustRegionRadius_gt`), Lemma 3 (`trBeta`, `trEta`, `trGamma`, `noisyFunRed_of_accepted`, `noisyFunRed_pos_of_accepted_zero_mu`, `noisyFunRed_of_accepted_of_radius_ge`), and true-objective descent for small radii (`f_sub_f_succ_pos_of_lt_barDelta`). |
| [`GlobalConvergence.lean`](Papers/arxiv_2201_00973/GlobalConvergence.lean) | Critical region (`criticalRegion₁`), Theorem 3.6 (`frequently_mem_criticalRegion₁`), slack and `liminf` stationarity bounds (`frequently_norm_grad_le_add_of_pos`, `liminf_norm_grad_le`), Section 5 noiseless convergence (`tendsto_norm_grad_zero_of_zero_noise`), Proposition 1 (`noisyEval_sub_lt_of_accepted`), Corollary 2 (`trustRegionRadius_ge_on_Ico`), level sets `C₂` (`levelSetC₂`, `levelSetC₂EReal`), and Theorem 3.7 (`mem_levelSetC₂_of_mem_criticalRegion₁`, `mem_levelSetC₂EReal_of_mem_criticalRegion₁`, `eventually_mem_levelSetC₂`). |
| [`Witnesses.lean`](Papers/arxiv_2201_00973/Witnesses.lean) | Multidimensional diagonal quadratic family (`diagQuadObj`, `diagQuadGrad`), Section 4.1-inspired `Fin 8` and `Fin 2` indefinite-Hessian joint non-vacuity witnesses (`sec4_quad_fin8_joint_witness`, `fin2_indefinite_noisy_joint_witness`), classical-vs-relaxed ratio contrast (`classical_vs_noisy_ratio_small_radius_witness`), and compiling counterexamples for `## Formalization Notes`. |

## Source Correspondence

Anchored to `main.tex` (before `\end{document}` at line 750):

| Source Item | Location | Lean Declaration(s) |
|:--- |:--- |:--- |
| Noisy oracle model (Assumption 3.2) | Sec. 2–3, lines 140–149, 242–244 | `Papers.arxiv_2201_00973.IsNoisyOraclePair` |
| Classical & relaxed ratios | Sec. 2, lines 160–169 | `Papers.arxiv_2201_00973.classicalTrustRegionRatio`, `Papers.arxiv_2201_00973.noisyTrustRegionRatio` |
| Algorithm 1 & relaxation constant `r` | Sec. 2, lines 175–205 | `Papers.arxiv_2201_00973.NoisyTrustRegionParams`, `Papers.arxiv_2201_00973.NoisyTrustRegionParams.relaxConst`, `Papers.arxiv_2201_00973.noisyTRRadiusNext`, `Papers.arxiv_2201_00973.noisyTRPointNext`, `Papers.arxiv_2201_00973.IsNoisyTrustRegionRun`, `Papers.arxiv_2201_00973.noisyTRIter` |
| Cauchy step & reduction (Assumption 3.4) | Sec. 3, lines 216–233, 256–258 | `Optimization.cauchyPoint`, `Optimization.IsCauchyDecrease`, `Papers.arxiv_2201_00973.cauchyMinStep`, `Papers.arxiv_2201_00973.quadraticModel_cauchyPoint_decrease_ge`, `Papers.arxiv_2201_00973.quadraticModel_decrease_ge_of_isCauchyDecrease` |
| Assumptions 3.1, 3.3, 3.5 | Sec. 3, lines 236–263 | `TauCeti.HasLipschitzGrad`, `∀ k, ‖B k‖ < L_B`, `BddBelow (Set.range fun k ↦ fTilde (x k))` |
| Model error constant & Taylor bound | Sec. 3.1, lines 281–288 | `Papers.arxiv_2201_00973.modelErrorConst`, `Papers.arxiv_2201_00973.abs_quadraticModel_sub_noisyEval_le` |
| Lemma 1 | Sec. 3.1, lines 291–296 | `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_le`, `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_le_of_opNorm_ne_zero` |
| Lemma 2 | Sec. 3.2, lines 304–313 | `Papers.arxiv_2201_00973.noisyTrustRegionRatio_sub_one_abs_lt_of_le`, `Papers.arxiv_2201_00973.trustRegionRadius_succ_of_le` |
| Corollary 1 | Sec. 3.2, lines 341–346 | `Papers.arxiv_2201_00973.exists_forall_trustRegionRadius_gt` |
| Constants `β, η, γ` & Lemma 3 | Sec. 3.3, lines 356–374 | `Papers.arxiv_2201_00973.trBeta`, `Papers.arxiv_2201_00973.trEta`, `Papers.arxiv_2201_00973.trGamma`, `Papers.arxiv_2201_00973.noisyFunRed_of_accepted`, `Papers.arxiv_2201_00973.noisyFunRed_pos_of_accepted_zero_mu`, `Papers.arxiv_2201_00973.noisyFunRed_of_accepted_of_radius_ge` |
| Critical region `C₁` & Theorem 3.6 | Sec. 3.4, lines 438–445 | `Papers.arxiv_2201_00973.criticalRegion₁`, `Papers.arxiv_2201_00973.frequently_mem_criticalRegion₁`, `Papers.arxiv_2201_00973.frequently_norm_grad_le_add_of_pos`, `Papers.arxiv_2201_00973.liminf_norm_grad_le` |
| Proposition 1 | Sec. 3.4, lines 474–477 | `Papers.arxiv_2201_00973.noisyEval_sub_lt_of_accepted` |
| Corollary 2 | Sec. 3.4, lines 488–496 | `Papers.arxiv_2201_00973.trustRegionRadius_ge_on_Ico` |
| Level set `C₂` & Theorem 3.7 | Sec. 3.4, lines 512–518 | `Papers.arxiv_2201_00973.levelSetG`, `Papers.arxiv_2201_00973.levelSetC₂`, `Papers.arxiv_2201_00973.levelSetC₂EReal`, `Papers.arxiv_2201_00973.mem_levelSetC₂_of_mem_criticalRegion₁`, `Papers.arxiv_2201_00973.mem_levelSetC₂EReal_of_mem_criticalRegion₁`, `Papers.arxiv_2201_00973.eventually_mem_levelSetC₂` |
| Section 4.1-inspired quadratic model & ratio contrast | Sec. 4.1, lines 661–678 | `Papers.arxiv_2201_00973.diagQuadObj`, `Papers.arxiv_2201_00973.sec4QuadDiag8`, `Papers.arxiv_2201_00973.sec4_quad_fin8_joint_witness` (integer-exponent $\frac{1}{2}$-scaled variant), `Papers.arxiv_2201_00973.classical_vs_noisy_ratio_small_radius_witness` |
| Section 5 zero-noise limit | Sec. 5, line 738 | `Papers.arxiv_2201_00973.tendsto_norm_grad_zero_of_zero_noise` |
