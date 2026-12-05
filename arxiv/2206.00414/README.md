# Formalization of *An analytical and computational study of the incompressible Toner-Tu Equations* (`arXiv:2206.00414v2`)

Lean 4 formalization of John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, and Rahul Pandit, *An analytical and computational study of the incompressible Toner-Tu Equations*, `arXiv:2206.00414v2` (`arxiv-2.tex`, *Physica D*, DOI `10.1016/j.physd.2022.133594`).

**Axiom profile**: All modules in `Papers.arxiv_2206_00414` and their supporting `PaperLib` modules verify solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem`s, zero open-conjecture hypotheses, and zero `sorry`s.

**Formalization notes and repairs (`arXiv:2206.00414v2`)**: Five literal inequalities, signs, or derivation steps in `arXiv:2206.00414v2` fail mathematically under the paper's standing assumptions (see [Formalization Notes](#formalization-notes)). Each is shown not to hold as stated by a public zero-`sorry` counterexample theorem on genuine periodic solutions/fields (`Papers.arxiv_2206_00414.not_limsup_timeAvg_sobolevH_one_div_zero_le`, `Papers.arxiv_2206_00414.not_spectralBudget_of_neg_activity_sign`, `Papers.arxiv_2206_00414.not_exists_unitSupNorm_grad_le_h2_planar`, `Papers.arxiv_2206_00414.not_planar_interp_exponent_literal`, and `Papers.arxiv_2206_00414.not_limsup_timeAvg_threeDim_bounds_without_activityParam`), broken literal forms are omitted rather than proved conditionally, and all five are accompanied by sharp repaired PDE theorems (Eq. (4.9), Eq. (6.22), 2D Agmon `H^3`–`H^1` bounds for Eqs. (6.6) and (B.12), Eqs. (B.24), (B.26)–(B.29), and (6.10), and `\mathcal{A}_0`-restored Eqs. (7.1), (7.4), and (7.5)).

## Formalization Notes

The source paper (`arxiv-2.tex`, `arXiv:2206.00414v2`) states its analytical claims as numbered display equations rather than numbered Theorem, Lemma, Proposition, or Corollary environments; full derivations, witnesses, and line-level details are recorded below.

- **Eq. (4.9) (`arxiv-2.tex:258`, `arXiv:2206.00414v2`) — Unregularized `\langle H_1 / H_0 \rangle_T` ratio bound**: Refuted by `Papers.arxiv_2206_00414.not_limsup_timeAvg_sobolevH_one_div_zero_le` (see §1 below) using `decayingHelicalVelocity` (`(2\pi k)^2 / \mathrm{Re}_\nu > \alpha_0`). Omitted literal form: unregularized `\langle H_1/H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu`; repaired via explicit logarithmic boundary terms (`Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_le`, `.limsup_timeAvg_sobolevH_one_div_zero_le_of_ge`) and unconditional `\mathcal{A}_0`-regularized bounds (`Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_add_activityParam_le`, `.limsup_timeAvg_sobolevH_one_div_zero_add_activityParam_le`).
- **Eq. (6.22) (`arxiv-2.tex:454`, `arXiv:2206.00414v2`) — Sign of `T_\alpha(k)` vs Eq. (6.19) (`arxiv-2.tex:447`)**: Literal `-2\alpha \mathcal{E}(k)` sign refuted by `Papers.arxiv_2206_00414.not_spectralBudget_of_neg_activity_sign` on `uniformFrozenVelocity` (see §2 below). Omitted literal form: minus-signed Eq. (6.22) identity; repaired with `shellActivitySource` (`+2\alpha_0 \mathcal{E}(k)`) in `Papers.arxiv_2206_00414.IsPeriodicITTSolutionOn.hasDerivAt_shellEnergy` and `.timeAvg_shell_budget`.
- **Section 6.1(iii), Eqs. (6.6) and (B.12) (`arxiv-2.tex:373`, `arxiv-2.tex:799`, `arXiv:2206.00414v2`) — Critical 2D `m \to \infty` `H^2`-based derivation of `\langle \|\nabla u\|_\infty \rangle_T`**: The paper's `m \to \infty` step from Eq. (B.11) is shown not to hold as stated by `Papers.arxiv_2206_00414.not_exists_unitSupNorm_grad_le_h2_planar` (`H^2(\mathbb{T}^2) \not\hookrightarrow W^{1,\infty}(\mathbb{T}^2)` for solenoidal fields; see §3 below), leaving the literal `(\alpha_0 \mathrm{Re}_\nu)^{3/2} \mathcal{A}_0^{1/2}` exponents unproved by the paper's method (and omitted). All finite-`m` (`1 \le m`) estimates (`Papers.arxiv_2206_00414.exists_timeAvg_planarNormP_one_le`, `Papers.arxiv_2206_00414.exists_limsup_timeAvg_planarNormP_one_le_sharp`, `Papers.arxiv_2206_00414.exists_limsup_timeAvg_planarNormP_one_le`) hold rigorously, and repaired 2D Agmon (`H^3`–`H^1`) PDE bounds on `\langle \|\nabla u\|_\infty \rangle_T` are proved in `PlanarHierarchy.lean` (`Papers.arxiv_2206_00414.exists_planarNormPInfty_one_le`, `Papers.arxiv_2206_00414.exists_timeAvg_planarNormPInfty_one_le_of_dominant`, `Papers.arxiv_2206_00414.exists_limsup_timeAvg_planarNormPInfty_one_eq_zero_of_lt`, `Papers.arxiv_2206_00414.exists_limsup_timeAvg_planarNormPInfty_one_le_of_reBeta_le`, `Papers.arxiv_2206_00414.exists_timeAvg_planarNormPInfty_one_le`, and `Papers.arxiv_2206_00414.exists_limsup_timeAvg_planarNormPInfty_one_le`, giving `\limsup \langle \|\nabla u\|_\infty \rangle_T \le C \alpha_0^{5/4} \mathcal{A}_0^{3/4} \mathrm{Re}_\nu^{7/4}` under `\mathrm{Re}_\beta \le \mathrm{Re}_\nu` and unconditional `M(P) > 0` for all `P`).
- **Eqs. (B.24) and (B.26)–(B.28) (`arxiv-2.tex:869`, `arxiv-2.tex:878`, `arXiv:2206.00414v2`) — Gagliardo–Nirenberg interpolation exponent**: Literal formula `a = \frac{m(n-1)-1}{m(n+1)-1}` and the unit-exponent claim in Eqs. (B.26)–(B.28) refuted by `Papers.arxiv_2206_00414.not_planar_interp_exponent_literal` (`16/19 \ne 1` at `n = 2, m = 2, N = 3`; see §4 below). Omitted literal form: `N`-independent exponent formula; repaired by `Papers.arxiv_2206_00414.planar_interp_exponent_exact` (`a = (m(n - 1) - 1) / (m(N - 2))`), recovering Eqs. (B.29) and (6.10) (`Papers.arxiv_2206_00414.exists_timeAvg_planarNormP_higher_le_of_dominant`, `.exists_limsup_timeAvg_planarNormP_higher_le_of_dominant`, `.exists_timeAvg_planarNormP_higher_le`, `.exists_limsup_timeAvg_planarNormP_higher_le`).
- **Eqs. (7.1), (7.4), (7.5), and Appendix C (Eqs. (C.10)–(C.16), (C.19)–(C.20), and Step 3; `arxiv-2.tex:600–621`, `arxiv-2.tex:936–1037`, `arXiv:2206.00414v2`) — Omitted `\mathcal{A}_0`, dropped `\mathrm{Re}_\nu` factor, and dropped negative-power terms in 3D**: Literal `\mathcal{A}_0`-omitted inequalities refuted by `Papers.arxiv_2206_00414.not_limsup_timeAvg_threeDim_bounds_without_activityParam` on `stationaryHelicalVelocity P 1` (see §5 below). Omitted literal forms: unregularized `\mathcal{A}_0`-free forms of Eqs. (C.11)–(C.16), (C.20), Appendix C (Step 3), and Eqs. (7.1), (7.4), and (7.5); repaired across `ThreeDimLadder.lean`, `ThreeDimHigherLadder.lean`, and `ThreeDimMomentHierarchy.lean` with restored `\mathcal{A}_0` dependence, corrected `\mathrm{Re}_\nu^{7/3}` scaling in `Q_{2,1}`, and platform regularization `(H_n + \eta)`.

Source: John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and computational study of the incompressible Toner-Tu Equations*, `arXiv:2206.00414v2` (`arxiv-2.tex`, *Physica D*, DOI `10.1016/j.physd.2022.133594`).

All counterexamples, disproofs, and adjusted formulations below are formally verified in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unregularized Enstrophy-to-Energy Ratio Bound (Eq. (4.9))

- **Compiled location**: Eq. (4.9) (`arxiv-2.tex:258–261`).
- **Issue**: The paper states `\langle H_1 / H_0 \rangle_T \le \alpha_0 \mathrm{Re}_\nu` (up to omitted `O(T^{-1})` terms) across every spatial dimension without imposing a positive lower bound on `H_0(t)`. Because `H_1(t) / H_0(t)` has `H_0(t)` in the denominator while `\frac{1}{2}\dot{H}_0 \le \alpha_0 H_0 - \mathrm{Re}_\nu^{-1} H_1` integrates to `(\mathrm{Re}_\nu/(2T)) \log(H_0(0)/H_0(T))`, decaying solutions (`H_0(T) \to 0`) can violate any multiple of `\alpha_0 \mathrm{Re}_\nu`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2206_00414.not_limsup_timeAvg_sobolevH_one_div_zero_le` (`Papers/arxiv_2206_00414/EnergyTimeAverages.lean:558`) constructs a smooth zero-mean 3D helical Beltrami solution `decayingHelicalVelocity P k 1` with `(2\pi k)^2 / \mathrm{Re}_\nu > \alpha_0`, satisfying `H_0(t) > 0` for all `t \ge 0` and `\langle H_1 / H_0 \rangle_T = (2\pi k)^2 > C \alpha_0 \mathrm{Re}_\nu` for every `T > 0` and in the `\limsup_{T \to \infty}` limit.
- **Repairs**:
  - `IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_le` (`EnergyTimeAverages.lean:661`): exact finite-horizon bound with explicit boundary term `(\mathrm{Re}_\nu / (2T)) \log(H_0(0)/H_0(T))` whenever `0 < H_0(t)` on `[0, T]`.
  - `IsPeriodicITTSolutionOn.limsup_timeAvg_sobolevH_one_div_zero_le_of_ge` (`EnergyTimeAverages.lean:736`): asymptotic bound `\le \alpha_0 \mathrm{Re}_\nu` under a uniform lower floor `H_0(t) \ge c > 0`.
  - `IsPeriodicITTSolutionOn.timeAvg_sobolevH_one_div_zero_add_activityParam_le` and `.limsup_timeAvg_sobolevH_one_div_zero_add_activityParam_le` (`EnergyTimeAverages.lean:776,873`): unconditional bounds on the platform-regularized ratio `H_1 / (H_0 + \mathcal{A}_0)`.

---

### 2. Sign of `T_\alpha(k)` in the Spectral Energy Budget (Eq. (6.22) vs Eq. (6.19))

- **Compiled location**: Eqs. (6.20)–(6.22) (specifically Eq. (6.22), `arxiv-2.tex:450–455`, line `454`) vs Eq. (6.19) (`arxiv-2.tex:446–448`).
- **Issue**: Line `454` prints `T_\alpha = -2\alpha \mathcal{E}(k)` with a minus sign. This contradicts `+\alpha \mathbf{u}` in Eq. (2.4) (`arxiv-2.tex:132`), `+T_\alpha(k)` in Eq. (6.19) (`arxiv-2.tex:447`), the prose statement that the `\alpha` term acts as an energy source (`arxiv-2.tex:465`), and Fig. 3(a).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2206_00414.shellEnergy_uniformFrozenVelocity_zero` and `Papers.arxiv_2206_00414.not_spectralBudget_of_neg_activity_sign` (`Papers/arxiv_2206_00414/SpectralBudget.lean:717,743`) show on the global stationary solution `uniformFrozenVelocity d P e₀` that at shell `k = 0`, `\mathcal{E}(0) = \mathcal{A}_0 / 2 > 0`, `\partial_t \mathcal{E}(0) = 0`, `T(0) = 0`, `D_\nu(0) = 0`, and `T_\beta(0) = 2 \alpha_0 \mathcal{E}(0)`, so inserting `-2 \alpha_0 \mathcal{E}(0)` into Eq. (6.19) produces `-4 \alpha_0 \mathcal{E}(0) < 0 \ne 0`.
- **Repairs**: `shellActivitySource` (`SpectralProjector.lean:429`) uses `+2\alpha_0 \mathcal{E}(k)`, proved identically in `IsPeriodicITTSolutionOn.hasDerivAt_modeEnergy`, `.hasDerivAt_shellEnergy`, and `.timeAvg_shell_budget` (`SpectralBudget.lean:111,182,537`).

---

### 3. Critical 2D `m \to \infty` Derivation of `\langle \|\nabla u\|_\infty \rangle_T` (Eqs. (6.6) and (B.12))

- **Compiled location**: Section 6.1(iii), Eq. (6.6) (`arxiv-2.tex:372–375`) and Eq. (B.12) (`arxiv-2.tex:798–801`).
- **Issue**: From Eq. (B.11) (`\langle P_{1,m} \rangle_T \le c_m \mathcal{A}_0^{m/(2m-1)} (\alpha_0 \mathrm{Re}_\nu)^{(3m-2)/(2m-1)}`), the paper passes to `m \to \infty` to deduce `\langle \|\nabla u\|_\infty \rangle_T \le c (\alpha_0 \mathrm{Re}_\nu)^{3/2} \mathcal{A}_0^{1/2}`. This derivation step fails because the 2D Ladyzhenskaya/Gagliardo–Nirenberg constants `c_m` grow like `\sqrt{m}` as `m \to \infty`, reflecting the failure of the critical Sobolev embedding `H^2(\mathbb{T}^2) \not\hookrightarrow W^{1,\infty}(\mathbb{T}^2)` (`\|\nabla u\|_\infty` cannot be bounded uniformly by `\|u\|_{H^2}`). Consequently, the paper's `H^2`-based `m \to \infty` argument leaves the literal `(\alpha_0 \mathrm{Re}_\nu)^{3/2} \mathcal{A}_0^{1/2}` exponents unproved.
- **Lean disproof of the `H^2`-based `m \to \infty` derivation step**: `Papers.arxiv_2206_00414.not_exists_unitSupNorm_grad_le_h2_planar` (`Papers/arxiv_2206_00414/PlanarGradHierarchy.lean:557`, from `PaperLib/Analysis/Sobolev/PeriodicCriticalSobolev.lean`) exhibits smooth zero-mean divergence-free periodic fields on `[0, 1]^2` with arbitrarily large ratio `\|\nabla u\|_\infty / \sqrt{H_2(u)}`.
- **Repairs and valid scope**:
  - **Finite-`m` (`1 \le m`) bounds**: All finite-`m` bounds hold with explicit `m`-dependent constants `C(m)` in `exists_timeAvg_planarNormP_one_le`, `exists_timeAvg_planarNormP_one_le_of_one_le`, `exists_limsup_timeAvg_planarNormP_one_le_sharp`, and `exists_limsup_timeAvg_planarNormP_one_le` (`PlanarGradHierarchy.lean:446,461,482,534`).
  - **Amended 2D Agmon (`H^3`–`H^1`) PDE bounds for `\langle \|\nabla u\|_\infty \rangle_T`**: Replacing the failed critical `H^2` step by the 2D Agmon inequality (`PeriodicBox.exists_unitSupNorm_le_h2_l2_of_zeroMean`) applied to each zero-mean partial derivative `\partial_j u` yields the pointwise bound `P_{1,\infty}(u) = \|\nabla u\|_\infty \le C P_{3,1}(u)^{3/4} P_{1,1}(u)^{1/4}` (`exists_planarNormPInfty_one_le`, `PlanarHierarchy.lean:1256`), time-averaged Hölder interpolation (`exists_timeAvg_planarNormPInfty_one_le_mul`, `PlanarHierarchy.lean:1297`), finite-horizon and asymptotic dominant-regime bounds `\limsup_{T \to \infty} \langle \|\nabla u\|_\infty \rangle_T \le C \alpha_0^{5/4} \mathcal{A}_0^{3/4} \mathrm{Re}_\nu^{7/4}` under `\mathrm{Re}_\beta \le \mathrm{Re}_\nu` (`exists_timeAvg_planarNormPInfty_one_le_of_dominant`, `exists_limsup_timeAvg_planarNormPInfty_one_le_of_reBeta_le`, `PlanarHierarchy.lean:1365,1435`), subcritical decay to `0` when `\alpha_0 \mathrm{Re}_\nu < (2\pi)^2` (`exists_limsup_timeAvg_planarNormPInfty_one_eq_zero_of_lt`, `PlanarHierarchy.lean:1403`), and unconditional parameter-only bounds `M(P) > 0` for all `P` (`exists_timeAvg_planarNormPInfty_one_le`, `exists_limsup_timeAvg_planarNormPInfty_one_le`, `PlanarHierarchy.lean:1453,1470`).

---

### 4. Gagliardo–Nirenberg Exponent in Eq. (B.24) (`d = 2` Higher `P_{n,m}`)

- **Compiled location**: Eq. (B.24) (`arxiv-2.tex:868–871`) and Eqs. (B.26)–(B.28) (`arxiv-2.tex:878–886`).
- **Issue**: For `B = \nabla^2 u` and `\|\nabla^{n-2} B\|_{2m} \le c \|\nabla^{N-2} B\|_2^a \|B\|_2^{1-a}` (`N > n + 1 - 1/m`), Eq. (B.24) prints `a = \frac{m(n - 1) - 1}{m(n + 1) - 1}` (missing the dependence on `N` in the denominator). With this literal `a`, the exponent of `P_{2,1}` inside the second time-average factor of Eqs. (B.26)–(B.28) is not unity as claimed on line `886`.
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2206_00414.not_planar_interp_exponent_literal` (`Papers/arxiv_2206_00414/PlanarHierarchy.lean:297`) verifies that at `n = 2, m = 2, N = 3`, the resulting exponent equals `16 / 19 \ne 1`.
- **Formalization**: Setting `a = \frac{m(n - 1) - 1}{m(N - 2)}` matches the scaling relation of `\nabla^{n-2} B` between `\nabla^{N-2} B` and `B` and restores exact unit exponent on `P_{2,1}` (`planar_interp_exponent_exact`, `PlanarHierarchy.lean:307`). At the lowest integer choice `N = n + 1`, this yields `a = \frac{m(n - 1) - 1}{m(n - 1)}` and proves Eqs. (B.29) and (6.10) (`exists_timeAvg_planarNormP_higher_le_of_dominant`, `exists_limsup_timeAvg_planarNormP_higher_le_of_dominant`, `exists_timeAvg_planarNormP_higher_le`, and `exists_limsup_timeAvg_planarNormP_higher_le`, `PlanarHierarchy.lean:705,879,900,928`).

---

### 5. Three-Dimensional `\mathcal{A}_0`, `\mathrm{Re}_\nu`, and Negative-Power Omissions (Appendix C, Section 7.1)

- **Compiled location**: Eqs. (7.1), (7.4), and (7.5) (`arxiv-2.tex:600–621`); Eqs. (C.10)–(C.16) (`arxiv-2.tex:936–955`); Eqs. (C.19)–(C.20) (`arxiv-2.tex:966–983`); and Appendix C, Step 3 (`arxiv-2.tex:1022–1037`).
- **Issues**:
  1. **Omitted `\mathcal{A}_0`**: In Eq. (C.11) (`arxiv-2.tex:943`), substituting `\langle Q_{1,1} \rangle_T = \langle H_1 \rangle_T \le \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu` from Eq. (4.8) drops `\mathcal{A}_0` (producing `\alpha_0 \mathrm{Re}_\nu^2` instead of `\alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu^3`), propagating into Eqs. (C.12)–(C.16), (7.1), Appendix C (Step 3), and Eqs. (7.4)–(7.5) (and similarly `\langle Q_{1,1} \rangle_T` in Eq. (C.20)).
  2. **Dropped `\mathrm{Re}_\nu` factor in Eqs. (C.11)–(C.16)**: Passing from `\frac{1}{2}\mathrm{Re}_\nu^{-1} \langle H_2 / H_1^2 \rangle_T` (Eq. (C.10)) to `\langle H_2 / H_1^2 \rangle_T` (Eq. (C.11)) drops one factor of `\mathrm{Re}_\nu` (`\mathrm{Re}_\nu (\mathrm{Re}_\beta^2 + \mathrm{Re}_\nu^2)` multiplied by `\mathrm{Re}_\nu` gives `\mathrm{Re}_\nu^2`, and multiplying by `\langle Q_{1,1} \rangle_T \le \alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu` gives `\alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu^3 (\mathrm{Re}_\beta^2 + \mathrm{Re}_\nu^2)` rather than `\alpha_0 \mathrm{Re}_\nu^2 (\mathrm{Re}_\beta^2 + \mathrm{Re}_\nu^2)`). Consequently, the leading `d = 3` scaling in Eqs. (C.16) and (7.1) is `\alpha_0 \mathcal{A}_0 \mathrm{Re}_\nu^{7/3}`, not `\alpha_0 \mathrm{Re}_\nu^2`, shifting the `\mathrm{Re}_\nu` exponents in Appendix C (Step 3) and Eqs. (7.4)–(7.5).
  3. **Dropped negative-power terms**: Passing from Eq. (C.10) to Eq. (C.11) drops `\alpha_0 \langle H_1^{-1} \rangle_T`, and passing from Eq. (C.19) to Eq. (C.20) drops `\alpha_0 \langle H_n^{-1/(2n-1)} \rangle_T` (as acknowledged in footnote 3 at `arxiv-2.tex:979`).
- **Lean 4 counterexample and formalization**: `Papers.arxiv_2206_00414.not_limsup_timeAvg_threeDim_bounds_without_activityParam` (`Papers/arxiv_2206_00414/ThreeDimHierarchy.lean:717`) constructs stationary zero-mean 3D helical Beltrami solutions `stationaryHelicalVelocity P 1` satisfying `P.Re_β < P.Re_ν`, `1 ≤ P.α₀ * P.Re_ν`, and `0 < sobolevH 1`, violating all three literal `\mathcal{A}_0`-omitted inequalities (Eqs. (7.1), (7.4), and (7.5)) simultaneously for arbitrarily large constants `C` and any `m > 2`.
- **Repairs**:
  - **Step 1 (`ThreeDimLadder.lean`)**: `exists_timeAvg_sobolevH_two_div_one_add_sq_le` and `exists_timeAvg_sobolevH_two_div_one_sq_le_of_zeroMean` (`ThreeDimLadder.lean:743,811`) incorporate platform regularization `(H_1 + \eta)^2` (`\eta > 0`), yielding the `\mathcal{A}_0`-restored `\mathrm{Re}_\nu^{7/3}` bounds `exists_timeAvg_threeDimNormQ_two_one_le`, `exists_limsup_timeAvg_threeDimNormQ_two_one_le`, and `exists_limsup_timeAvg_threeDimNormQ_two_one_le_of_one_le` (`ThreeDimLadder.lean:914,991,1021`).
  - **Step 2 (`ThreeDimHigherLadder.lean`)**: `exists_timeAvg_sobolevH_succ_div_pow_add_le_three` and `exists_timeAvg_sobolevH_succ_div_pow_le_three_of_zeroMean` (`ThreeDimHigherLadder.lean:666,790`) establish the regularized higher-order ratio bounds (`n \ge 2`), proving `exists_timeAvg_threeDimNormQ_one_succ_le`, `exists_limsup_timeAvg_threeDimNormQ_one_succ_le`, `exists_threeDimNormQ_higher_le`, `exists_timeAvg_threeDimNormQ_higher_le`, and `exists_limsup_timeAvg_threeDimNormQ_higher_le` (`ThreeDimHigherLadder.lean:1056,1069,1094,1159,1223`).
  - **Step 3 (`ThreeDimMomentHierarchy.lean`)**: Restores `\mathcal{A}_0` and the corrected `\mathrm{Re}_\nu^{7/3}` powers across all `Q_{0,m}` (`m > 2`), `\|u\|_\infty`, and 3D inverse length-scale bounds `\ell_{n,m,3}^{-1}`.

---

### 6. Formalization & Notation Notes

- **Subscript transposition in Eq. (3.3) (`arxiv-2.tex:156`)**: Eq. (3.3) prints `\alpha_{m,n,d}`, whereas Eq. (3.4) (`arxiv-2.tex:160`) and Eq. (3.5) (`arxiv-2.tex:164`) define `\alpha_{n,m,d} = \frac{2m}{2m(n+1) - d}`. The formalization uses `\alpha_{n,m,d}` (`scalingExponent n m d`, `Scaling.lean`).
- **Periodic `L^2` / constant-mode terms (Appendix A, `arxiv-2.tex:725`)**: Unlike Navier–Stokes solutions with normalized zero mean, incompressible Toner–Tu solutions can carry non-zero spatial mean `\overline{u}(t)`. As noted in Appendix A (`arxiv-2.tex:725`), periodic Gagliardo–Nirenberg inequalities include additional lower-order `L^2`/`L^4` terms whenever `\overline{u} \ne 0`:
  - `uniformFrozenVelocity_l6_witness` (`PlanarRegularity.lean:406`) exhibits `H_1 = 0` with `\int_{V_2} |u|^6 = \mathcal{A}_0^3 > 0`, giving a counterexample to a literal zero-mean-free Eq. (6.14);
  - All periodic interpolation inequalities (Eqs. (6.13)–(6.14), (B.13)–(B.16), (C.4), (C.18), and Appendix C, Step 3) are formalized in both sharp zero-mean (`IsPeriodicZeroMean`) and unconditional arbitrary-mean forms (`PlanarRegularity.lean`, `PlanarGradHierarchy.lean`, `ThreeDimLadder.lean`, `ThreeDimHigherLadder.lean`, `ThreeDimMomentHierarchy.lean`).
- **2D `P_{2,1}` `(\alpha_0 \mathrm{Re}_\nu)` vs `(\alpha_0 \mathrm{Re}_\nu)^{3/2}` and viscous scale (Eqs. (6.2), (B.7), (B.8), and (B.9))**: As noted at `arxiv-2.tex:338` and `770`, the sharp unconditional `H_2` bound yields `\langle P_{2,1} \rangle_T \le \alpha_0 \mathrm{Re}_\nu \sqrt{\mathcal{A}_0}` (`timeAvg_planarNormP_two_one_le_sharp`, `limsup_timeAvg_planarNormP_two_one_le_sharp`), while Eq. (B.8) (`(\alpha_0 \mathrm{Re}_\nu)^{3/2} \sqrt{\mathcal{A}_0}`) holds whenever `1 \le \alpha_0 \mathrm{Re}_\nu` (and unconditionally in the `T \to \infty` limit, since subcritical parameters `\alpha_0 \mathrm{Re}_\nu < (2\pi)^2` decay to `0`). Both forms and the viscous velocity scale `\mathrm{Re}_\nu = 1` bound (Eq. (B.9), `timeAvg_planarNormP_two_one_le_viscousScale`, `limsup_timeAvg_planarNormP_two_one_le_viscousScale`) are proved in `PlanarSecondOrder.lean`.
- **Higher-order ratio regularization in Eqs. (B.19)–(B.20) (`arxiv-2.tex:841–848`)**: Dividing `\dot{H}_n` by `H_n` requires either positivity `0 < H_n(u(t))` with boundary term `(\mathrm{Re}_\nu / T) \log(H_n(0)/H_n(T))` (`exists_timeAvg_sobolevH_succ_div_le`) or platform regularization `H_n + \eta` (`exists_timeAvg_sobolevH_succ_div_add_le`, `PlanarHigherLadder.lean:695,717`).
- **Supplemental Material vorticity norm `D_m(t)` (`arxiv-2.tex:701,1210`)**: Both Section 7.2 (`arxiv-2.tex:701`) and line `1210` print `D_m(t) = \|\omega\|_{2m}^{\alpha_{n,m,d=3}}` with a dummy subscript `n`; as the surrounding text makes clear (`Q_{1,m}` comparison), `n = 1` is intended. `MomentOrdering.lean` (`vorticityNormD`, `vorticityNormD_one_eq_threeDimNormQ_one_one`, `vorticityNormD_two_ne_threeDimNormQ_one_two`) proves `D_1(u) = Q_{1,1}(u)` for all smooth periodic solenoidal fields and `D_2(u) \ne Q_{1,2}(u)` on `cellularShear3D`.

## Source & Attribution

- **Title**: *An analytical and computational study of the incompressible Toner-Tu Equations*
- **Author(s)**: John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, and Rahul Pandit
- **Copyright**: Copyright © 2022 John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.00414 (`arXiv:2206.00414v2`); DOI: https://doi.org/10.1016/j.physd.2022.133594; Elsevier Mathematics Journals
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modeling Choices

- **Classical smooth periodic solutions**: Equations (2.1) and (2.4) and all energy, vorticity, spectral, and Sobolev moment-hierarchy theorems are formalized for classical smooth spatially periodic solutions (`IsDimensionalITTSolutionOn` on `[0, L]^d` and `IsPeriodicITTSolutionOn` on `[0, 1]^d`). In Section 4 and Appendix A, the paper invokes standard weak Leray–Hopf solution theory by analogy with the Navier–Stokes equations; in `d = 3`, unconditional smoothness for arbitrary Leray–Hopf weak solutions is open, whereas smooth classical periodic solutions give complete pointwise-in-time rigor for all iterated derivatives `H_n(t)`, Fourier series, and vorticity equations without unproven regularity hypotheses.
- **Numerical simulations and figures**: Section 5 (Table 1), Sections 6.4 and 7.2, and the numerical plots (Figs. 1–7 and Supplemental Material Figs. SM1–SM5) report pseudo-spectral DNS experiments and parameter tables outside formal scope, **except** for the analytical claims contained in those sections—bidirectional `m`-ordering of `P_{n,m}` and `Q_{n,m}` and the 3D vorticity moments `D_m` (`D_1 = Q_{1,1}` and `D_2 \ne Q_{1,2}`)—which are formalized in `Papers/arxiv_2206_00414/MomentOrdering.lean`.
- **Formalization notes handling**: Literal equations or derivation steps in `arXiv:2206.00414v2` that fail mathematically under the paper's standing assumptions are accompanied by public standard-axiom counterexample theorems on genuine periodic solutions/fields together with sharp amended bounds used across downstream hierarchies (no conditional wrappers on false assumptions are used).

## Module Map

### Entrypoint

- `Papers/arxiv_2206_00414.lean` — Re-exports all 19 modules of `Papers.arxiv_2206_00414`.

### Paper Formalization Modules (`Papers/arxiv_2206_00414/`)

| Module | Sections / Equations | Summary |
|:--- |:--- |:--- |
| `Defs.lean` | Section 2, Eqs. (2.1)–(2.5), (4.1)–(4.6) | Dimensional/dimensionless ITT PDEs, scaling invariance, energy `H_n` derivatives |
| `Scaling.lean` | Section 3, Eqs. (3.1)–(3.17) | Exponents `\alpha_{n,m,d}`, parabolic scaling, time averages, `P_{n,m}`, `Q_{n,m}`, `\ell_{n,m,d}^{-1}` |
| `ExactSolutions.lean` | Eqs. (2.4), (4.5)–(4.9) | Frozen, Bernoulli, stationary and decaying 3D helical Beltrami solutions |
| `EnergyEstimates.lean` | Section 4, Eqs. (4.1)–(4.6) | Kinetic energy balance, Leray inequality, logistic bound, basin dynamics |
| `EnergyTimeAverages.lean` | Eqs. (4.7)–(4.11) | Time-averaged `H_0`, `H_1`, `\|u\|_4^4`, `P_{1,1}`, `Q_{1,1}`; Eq. (4.9) disproof & repairs |
| `MomentOrdering.lean` | Sections 6.4, 7.2, Supp. | Bidirectional `m`-ordering of `P_{n,m}`, `Q_{n,m}` and 3D vorticity norms `D_m` |
| `SpectralFourier.lean` | Section 6.3, Eqs. (6.17)–(6.18) | Total kinetic energy and multivariate torus Fourier coefficients & Parseval |
| `SpectralProjector.lean` | Section 6.3, Eqs. (6.20)–(6.23) | Wavenumber shells, Leray transverse projector, shell transfers and dissipation |
| `SpectralBudget.lean` | Eqs. (6.19)–(6.25) | Spectral budget ODEs, fluxes, time-averaged budget, Eq. (6.22) sign disproof |
| `PlanarVorticity.lean` | Section 6.2, Eqs. (6.11)–(6.13) | 2D vorticity transport equation and favorable cubic-curl sign identity |
| `PlanarRegularity.lean` | Eqs. (6.11)–(6.16), (4.9) | 2D enstrophy balance, `L^6`–`H^1`–`L^4` interpolation, exponential and uniform bounds |
| `PlanarSecondOrder.lean` | Eq. (6.2), Appendix B.1 (Eqs. (B.1)–(B.9)) | 2D `H_2` and `P_{2,1}` bounds (sharp, supercritical, subcritical, `\mathrm{Re}_\nu=1`) |
| `PlanarGradHierarchy.lean` | Eqs. (6.4)–(6.9), (B.10)–(B.16) | 2D `P_{1,m}`, `P_{0,m}`, `\|u\|_\infty^2` bounds and `H^2 \not\hookrightarrow W^{1,\infty}` refutation |
| `PlanarHigherLadder.lean` | Eqs. (6.1), (6.3), (B.17)–(B.22) | Moser–Sobolev higher ladder (`n \ge 1`) and 2D `\langle P_{n,1} \rangle_T` bounds |
| `PlanarHierarchy.lean` | Eqs. (6.6), (6.10), (3.14), (B.12), (B.23)–(B.29) | Full 2D `P_{n,m}` hierarchy, Eq. (B.24) exponent disproof/repair, repaired 2D Agmon `\langle \|\nabla u\|_\infty \rangle_T` bounds, 2D `\ell_{n,m,2}^{-1}` |
| `ThreeDimHierarchy.lean` | Section 7.1, Eqs. (C.1)–(C.2) | 3D `Q_{n,1}` / `Q_{0,m}`, 3D vorticity PDE, helical counterexample for `Q_{2,1}, Q_{0,m}, \|u\|_\infty` |
| `ThreeDimLadder.lean` | Eqs. (C.3)–(C.16), (7.1) | 3D enstrophy ladder, platform regularization, `\mathcal{A}_0`-restored `Q_{2,1}` (`\mathrm{Re}_\nu^{7/3}`) |
| `ThreeDimHigherLadder.lean` | Eqs. (C.17)–(C.24), (7.2) | Higher-order 3D Sobolev ladder (`n \ge 2`), `\langle Q_{n,1} \rangle_T`, and `\langle Q_{n,m} \rangle_T` |
| `ThreeDimMomentHierarchy.lean` | Appendix C (Step 3), Eqs. (7.3)–(7.5), (3.17) | 3D `m`-uniform `Q_{0,m}`, `\|u\|_\infty`, and dynamic inverse length scales `\ell_{n,m,3}^{-1}` |

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/Analysis/PDE/PeriodicSolenoidal.lean` — Periodic divergence-free vector field identities and elliptic regularity (`\|\nabla^2 u\|_2 = \|\Delta u\|_2`).
- `PaperLib/Analysis/Sobolev/PeriodicEuclideanBox.lean` — Unit periodic box `[0, 1]^d` integration and scaling infrastructure.
- `PaperLib/Analysis/Sobolev/PeriodicIteratedDerivative.lean` — Multi-index partial derivatives, Hilbert–Schmidt norms `|\nabla^n u|`, and periodic integration by parts (`H_n`).
- `PaperLib/Analysis/Sobolev/PeriodicLogConvexity.lean` — Log-convexity interpolation and Poincaré inequalities on `[0, 1]^d`.
- `PaperLib/Analysis/Sobolev/PeriodicLadyzhenskaya.lean` — Periodic 2D/3D Ladyzhenskaya and `L^4`/`L^6` Sobolev interpolation inequalities.
- `PaperLib/Analysis/Sobolev/PeriodicPlanarAgmon.lean` — Periodic 2D Agmon `L^\infty` interpolation inequalities.
- `PaperLib/Analysis/Sobolev/PeriodicCriticalSobolev.lean` — 2D `H^2(\mathbb{T}^2) \not\hookrightarrow W^{1,\infty}(\mathbb{T}^2)` solenoidal counterexample family.
- `PaperLib/Analysis/Sobolev/PeriodicSpatialMorrey.lean` — Periodic 3D `W^{2,2} \hookrightarrow L^{2m}` (`m > 2`, `m`-uniform) and Morrey `L^\infty` embeddings.
- `PaperLib/Analysis/Sobolev/PeriodicSpatialAgmon.lean` — Periodic 3D Agmon inequalities `\|u\|_\infty^2 \le c_n H_n^{1/(2(n-1))} H_1^{1 - 1/(2(n-1))}`.
- `PaperLib/Analysis/Sobolev/PeriodicDerivativeInterp.lean` — Higher-order periodic Gagliardo–Nirenberg derivative interpolation `\|\nabla^n u\|_{2m}`.
- `PaperLib/Analysis/Sobolev/PeriodicAgmonMoser.lean` — Commutator/product Moser-type derivative bounds for `|\nabla^n(u \cdot \nabla u)|` and `|\nabla^n(|u|^2 u)|`.
