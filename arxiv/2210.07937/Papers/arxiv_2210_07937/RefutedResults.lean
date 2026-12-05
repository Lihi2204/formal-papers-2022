module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Louis Omenyi, Aloysius Ezaka, Henry O.
   Adagba, Friday Oyakhire, Kafayat Elebute, Akachukwu Offia, Monday Ekhator, "Perturbation and
   bifurcation analysis of a gonorrhoea dynamics model with control", arXiv:2210.07937 (v1),
   https://arxiv.org/abs/2210.07937. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_07937.Defs
public import Papers.arxiv_2210_07937.ModelProperties
public import PaperLib.Analysis.Bifurcation.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Disproofs of Refuted Claims in arXiv:2210.07937v1

This module provides standard-Lean-axioms formal counterexamples and disproofs for the claims
in Section 3 (`Results`, lines 385–818) of `Bifurcation_paper_4.tex` (`arXiv:2210.07937v1`) that
do not hold under the standing positivity assumptions in `Params`:

1. **Disease-Free Equilibrium formula (`L389-392`)**: `claimedDFE p` fails `IsEquilibrium p`
   for every `p : Params`, and for `p.k₂ ≠ 1` (in particular on `table1Params`) no disease-free
   equilibrium exists at all because `dI/dt = θ S (1 - k₂) ≠ 0` at `L = I = 0`.
2. **Endemic Equilibrium formula (`L397-414`)**: the claimed endemic formula fails the equilibrium
   equations of `(3.9b)` (verified explicitly on `table1Params`).
3. **Lemma (`L416-454`)**: the steady-state equation `0 = θ I S - μ₁ L` is linear in `L` and has
   a unique solution `L = θ I S / μ₁`, refuting the deduction `L = (0, θ I S / μ₁)` whenever
   `θ I S ≠ 0`, and similarly for `I` in `(4.4.17)`.
4. **Proposition 1 (`L459-510`)**:
   - The asymptotic claim `|L(t)| → 0 as |t| → ∞` for `L(t) = B e^{-μ₁ ε t}` (`star`) does not
     hold whenever `B ≠ 0`.
   - Disease controllability/extinction (`x(t) → x_star` with `IsDiseaseFree x_star`) fails for
     every forward solution of `(3.9b)` whenever `p.k₂ < 1` (including `table1Params`).
5. **Proposition 2 (`L527-625`)**:
   - `claimedVInv p` is NOT the inverse of `nextGenV p` for any `p : Params`.
   - Entry `(0, 1)` of `F V⁻¹` is `θ S / A₂` rather than `θ S (1 - k₂) / A₂`.
   - For arbitrary positive controls `k₁, k₂ > 0` and `S > 0`, `reproductionNumber p S` can exceed
     `1`, and at `table1Params` with `S = 2000`,
     `reproductionNumber table1Params 2000 = 25000 / 513`.
6. **Theorem 1 (`thm1`, `L660-818`)**:
   - `paperClaimedPsi p = A₂ / β` fails to make `paperJacobian p ψ` singular whenever
     `latentExitRate p ≠ 1` (in particular at `table1Params`).
   - Whenever `p.k₂ ≠ 1` (e.g. `table1Params`), no disease-free equilibrium exists at `R_e = 1` or
     anywhere else; and even when `p.k₂ = 1`, for every non-negative equilibrium `x` of `(3.9b)`
     with `reproductionNumber p (trueDFEWhenK2One p 1) ≤ 1`, `x` MUST be disease-free, so backward
     bifurcation (coexisting sub-threshold positive endemic equilibria for `R_e ≤ 1`) NEVER occurs.

## Main declarations

* `Papers.arxiv_2210_07937.claimedDFE_never_equilibrium`
* `Papers.arxiv_2210_07937.no_diseaseFreeEquilibrium_table1`
* `Papers.arxiv_2210_07937.claimedEndemic_table1_not_equilibrium`
* `Papers.arxiv_2210_07937.refute_lemma_two_branches_L`
* `Papers.arxiv_2210_07937.refute_lemma_two_branches_I`
* `Papers.arxiv_2210_07937.refute_proposition1_abs_t_to_infty`
* `Papers.arxiv_2210_07937.refute_proposition1_no_dfe_convergence`
* `Papers.arxiv_2210_07937.refute_proposition2_claimedVInv`
* `Papers.arxiv_2210_07937.refute_proposition2_FVInv_entry01`
* `Papers.arxiv_2210_07937.refute_proposition2_reproductionNumber_unbounded`
* `Papers.arxiv_2210_07937.refute_thm1_paperClaimedPsi_not_singular`
* `Papers.arxiv_2210_07937.no_subthreshold_endemic_equilibrium_when_k2_one`
* `Papers.arxiv_2210_07937.refute_thm1_no_backward_bifurcation`
-/

namespace Papers.arxiv_2210_07937

public section

/-! ### 1. Disproof of the Claimed Disease-Free and Endemic Equilibria (`L385-414`) -/

/-- Whenever `p.k₂ ≠ 1`, `claimedDFE p` is not an equilibrium of `(3.9b)` because the infectious
component `vectorField p (claimedDFE p) 3 = θ S⁰ (1 - k₂)` is nonzero. Even when `p.k₂ = 1`,
`claimedDFE p 1` has denominator `(μ + υ)(θ + μ)` instead of `(μ + υ) μ`, so
`vectorField p (claimedDFE p) 1 ≠ 0` since `p.θ > 0`. Thus `claimedDFE p` is never an
equilibrium for any `p : Params`. -/
theorem claimedDFE_never_equilibrium (p : Params) : ¬ IsEquilibrium p (claimedDFE p) := by
  intro heq
  rw [isEquilibrium_iff] at heq
  have h1 : vectorField p (claimedDFE p) 1 = 0 := congrFun heq 1
  have h3 : vectorField p (claimedDFE p) 3 = 0 := congrFun heq 3
  rw [vectorField_I, claimedDFE_2, claimedDFE_3] at h3
  simp only [mul_zero, zero_add, sub_zero] at h3
  rw [vectorField_S, claimedDFE_0, claimedDFE_3, claimedDFE_4] at h1
  simp only [mul_zero, add_zero, sub_zero] at h1
  have hS_pos : 0 < claimedDFE p 1 := by
    rw [claimedDFE_1]
    have h1f : 0 < 1 - p.f := by linarith [p.hf₁]
    have hμυ : 0 < p.μ + p.υ := by linarith [p.hμ, p.hυ]
    have hθμ : 0 < p.θ + p.μ := by linarith [p.hθ, p.hμ]
    positivity [p.hυ, p.hf₀, p.hσ]
  have hk2 : p.k₂ = 1 := by
    rcases mul_eq_zero.mp h3 with hθS | h1k2
    · exfalso
      have h0 : p.θ * claimedDFE p 1 ≠ 0 := (mul_pos p.hθ hS_pos).ne'
      exact h0 hθS
    · linarith
  rw [hk2, sub_self, mul_zero, sub_zero, claimedDFE_1] at h1
  have hμυ : p.μ + p.υ ≠ 0 := by linarith [p.hμ, p.hυ]
  have hθμ : p.θ + p.μ ≠ 0 := by linarith [p.hθ, p.hμ]
  field_simp [hμυ, hθμ] at h1
  have hnum_pos : 0 < p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ := by
    have h1f : 0 < 1 - p.f := by linarith [p.hf₁]
    have hμυ' : 0 < p.μ + p.υ := by linarith [p.hμ, p.hυ]
    positivity [p.hυ, p.hf₀, p.hσ]
  have hprod : p.θ * (p.υ * p.f * p.σ + (p.μ + p.υ) * (1 - p.f) * p.σ) = 0 := by linarith
  exact (mul_pos p.hθ hnum_pos).ne' hprod

/-- For `table1Params` (`k₂ = 4 / 5 ≠ 1`), no disease-free equilibrium exists for `(3.9b)`. -/
theorem no_diseaseFreeEquilibrium_table1 :
    ¬ ∃ x : State, IsDiseaseFree x ∧ IsEquilibrium table1Params x := by
  rintro ⟨x, hdf, heq⟩
  have hk2 : table1Params.k₂ = 1 := ((isEquilibrium_isDiseaseFree_iff table1Params x hdf).mp heq).1
  norm_num [table1Params_k₂] at hk2

/-- The candidate endemic coordinates `(Q*, S*, L*, I*, R*, T*)` evaluated at `table1Params` fail
`IsEquilibrium table1Params` for every choice of `L_star, I_star : ℝ`. -/
theorem claimedEndemic_table1_not_equilibrium :
    let p := table1Params
    let T_star := (p.α + p.η) / (p.μ + p.ω)
    let R_star := p.ω * T_star / (p.μ + p.δ)
    let S_star := ((p.μ + p.δ) * (p.μ + p.ω) * p.f * p.σ +
        (p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω) * p.σ * (1 - p.f) +
        (p.μ + p.υ) * p.δ * p.ω * (p.α + p.η)) /
      ((p.μ + p.υ) * (p.μ + p.δ) * (p.μ + p.ω))
    let Q_star := p.f * p.σ / (p.μ + p.υ)
    ∀ L_star I_star : ℝ,
      ¬ IsEquilibrium p (mkState Q_star S_star L_star I_star R_star T_star) := by
  intro p T_star R_star S_star Q_star L_star I_star heq
  rw [isEquilibrium_iff] at heq
  have h1 : vectorField p (mkState Q_star S_star L_star I_star R_star T_star) 1 = 0 :=
    congrFun heq 1
  have h2 : vectorField p (mkState Q_star S_star L_star I_star R_star T_star) 2 = 0 :=
    congrFun heq 2
  have h3 : vectorField p (mkState Q_star S_star L_star I_star R_star T_star) 3 = 0 :=
    congrFun heq 3
  have h5 : vectorField p (mkState Q_star S_star L_star I_star R_star T_star) 5 = 0 :=
    congrFun heq 5
  rw [vectorField_S, mkState_0, mkState_1, mkState_3, mkState_4] at h1
  rw [vectorField_L, mkState_1, mkState_2, mkState_3] at h2
  rw [vectorField_I, mkState_1, mkState_2, mkState_3] at h3
  rw [vectorField_T, mkState_2, mkState_3, mkState_5] at h5
  have hSval : S_star = 311 / 375 := by
    dsimp [S_star, p]
    rw [table1Params_μ, table1Params_δ, table1Params_ω, table1Params_f, table1Params_σ,
      table1Params_υ, table1Params_α, table1Params_η]
    norm_num
  have hQval : Q_star = 91 / 150 := by
    dsimp [Q_star, p]
    rw [table1Params_f, table1Params_σ, table1Params_μ, table1Params_υ]
    norm_num
  have hRval : R_star = 7 / 30 := by
    dsimp [R_star, T_star, p]
    rw [table1Params_ω, table1Params_α, table1Params_η, table1Params_μ, table1Params_δ]
    norm_num
  have hTval : T_star = 1 / 3 := by
    dsimp [T_star, p]
    rw [table1Params_α, table1Params_η, table1Params_μ, table1Params_ω]
    norm_num
  rw [hSval, hQval, hRval, table1Params_υ, table1Params_f, table1Params_σ, table1Params_θ,
    table1Params_k₂, table1Params_δ, table1Params_μ] at h1
  rw [hSval, table1Params_θ, table1Params_β, table1Params_μ, table1Params_η, table1Params_k₁] at h2
  rw [hSval, table1Params_β, table1Params_θ, table1Params_k₂, table1Params_μ, table1Params_γ,
    table1Params_α] at h3
  rw [hTval, table1Params_η, table1Params_k₁, table1Params_α, table1Params_k₂, table1Params_μ,
    table1Params_ω] at h5
  linarith

/-! ### 2. Disproof of Lemma (`Bifurcation_paper_4.tex`, lines 416–454) -/

/-- The linear steady-state equation `0 = θ I S - μ₁ L` with `μ₁ > 0` has the unique root
`L = θ I S / μ₁`, which is nonzero whenever `S, I > 0`. In particular, `L = 0` is not a root
alongside `θ I S / μ₁`. -/
theorem refute_lemma_two_branches_L (p : Params) (S I : ℝ) (hS : 0 < S) (hI : 0 < I) :
    (∀ L : ℝ, 0 = p.θ * I * S - paperMu1 p * L ↔ L = p.θ * I * S / paperMu1 p) ∧
      (0 : ℝ) ≠ p.θ * I * S / paperMu1 p := by
  have hμ₁ : paperMu1 p ≠ 0 := (paperMu1_pos p).ne'
  refine ⟨fun L => ?_, ?_⟩
  · constructor
    · intro h
      field_simp [hμ₁]
      linarith
    · intro h
      rw [h]
      field_simp [hμ₁]
      ring
  · have hpos : 0 < p.θ * I * S / paperMu1 p :=
      div_pos (mul_pos (mul_pos p.hθ hI) hS) (paperMu1_pos p)
    exact hpos.ne

/-- When `S > 0`, `k₂ < 1`, and `L ≥ 0`, the steady-state equation
`0 = β L + θ S (1 - k₂) - μ₀ I` has a unique strictly positive root `I`, and `(L, I) = (0, 0)`
makes the right-hand side strictly positive rather than zero. -/
theorem refute_lemma_two_branches_I (p : Params) (S L : ℝ) (hS : 0 < S) (hk2 : p.k₂ < 1)
    (hL : 0 ≤ L) :
    (∀ I : ℝ, 0 = p.β * L + p.θ * S * (1 - p.k₂) - paperMu0 p * I ↔
        I = (p.β * L + p.θ * S * (1 - p.k₂)) / paperMu0 p) ∧
      (0 : ℝ) < (p.β * L + p.θ * S * (1 - p.k₂)) / paperMu0 p ∧
      0 < p.β * 0 + p.θ * S * (1 - p.k₂) - paperMu0 p * 0 := by
  have hμ₀ : paperMu0 p ≠ 0 := (paperMu0_pos p).ne'
  have h1k2 : 0 < 1 - p.k₂ := by linarith
  have hterm : 0 < p.θ * S * (1 - p.k₂) := mul_pos (mul_pos p.hθ hS) h1k2
  refine ⟨fun I => ?_, ?_, ?_⟩
  · constructor
    · intro h
      field_simp [hμ₀]
      linarith
    · intro h
      rw [h]
      field_simp [hμ₀]
      ring
  · exact div_pos (by linarith [mul_nonneg p.hβ.le hL]) (paperMu0_pos p)
  · linarith

/-! ### 3. Disproof of Proposition 1 (`Bifurcation_paper_4.tex`, lines 459–510) -/

/-- For any `B ≠ 0` and any `μ_rate, ε : ℝ`, `|B * exp(-μ_rate * ε * t)|` cannot tend to `0`
simultaneously as `t → +∞` and as `t → -∞` (`|t| → ∞`). -/
theorem refute_proposition1_abs_t_to_infty (μ_rate B ε : ℝ) (hB : B ≠ 0) :
    ¬ (Filter.Tendsto (fun t : ℝ => |B * Real.exp (-μ_rate * ε * t)|) Filter.atTop (nhds 0) ∧
       Filter.Tendsto (fun t : ℝ => |B * Real.exp (-μ_rate * ε * t)|) Filter.atBot (nhds 0)) := by
  rintro ⟨htop, hbot⟩
  have hBpos : 0 < |B| := abs_pos.mpr hB
  rcases le_total 0 (μ_rate * ε) with hpos | hneg
  · have hle : ∀ᶠ t in Filter.atBot, |B| ≤ |B * Real.exp (-μ_rate * ε * t)| := by
      filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with t ht
      have harg : 0 ≤ -μ_rate * ε * t := by nlinarith
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp harg)
    have h0 : |B| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hbot hle
    linarith
  · have hle : ∀ᶠ t in Filter.atTop, |B| ≤ |B * Real.exp (-μ_rate * ε * t)| := by
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have harg : 0 ≤ -μ_rate * ε * t := by nlinarith
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact le_mul_of_one_le_right (abs_nonneg B) (Real.one_le_exp harg)
    have h0 : |B| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds htop hle
    linarith

/-- If `L(t) = B e^{-μ₁ ε t}` with `B ≠ 0` satisfies the latent ODE `dL/dt = -A₁ L(t)`, then
`paperMu1 p * ε = latentExitRate p`, which forces `1 < ε` (ruling out small `ε < 1`). -/
theorem refute_proposition1_exponential_ode (p : Params) (B ε : ℝ) (hB : B ≠ 0)
    (hode : ∀ t : ℝ, HasDerivAt (fun s => B * Real.exp (-paperMu1 p * ε * s))
      (-latentExitRate p * (B * Real.exp (-paperMu1 p * ε * t))) t) :
    1 < ε := by
  have hderiv : HasDerivAt (fun s => B * Real.exp (-paperMu1 p * ε * s))
      (B * (-paperMu1 p * ε * Real.exp (-paperMu1 p * ε * 0))) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => -paperMu1 p * ε * s) (-paperMu1 p * ε * 1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_mul (-paperMu1 p * ε)
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-paperMu1 p * ε * s))
        (Real.exp (-paperMu1 p * ε * 0) * (-paperMu1 p * ε * 1)) 0 :=
      (Real.hasDerivAt_exp _).comp 0 hlin
    convert hexp.const_mul B using 1
    ring
  have heq_val := (hode 0).unique hderiv
  simp only [mul_zero, Real.exp_zero, mul_one] at heq_val
  have heq_rate : paperMu1 p * ε = latentExitRate p := by
    have : (-latentExitRate p + paperMu1 p * ε) * B = 0 := by linarith
    have hzero := (mul_eq_zero.mp this).resolve_right hB
    linarith
  have hlt : paperMu1 p < latentExitRate p := by
    rw [paperMu1_def, latentExitRate_def]
    have hηk₁ : 0 < p.η * p.k₁ := mul_pos p.hη p.hk₁
    linarith
  nlinarith [paperMu1_pos p]

/-- For any parameters `p : Params` with `p.k₂ < 1` (including `table1Params`), no forward
solution `x` of `(3.9b)` can converge as `t → ∞` to a disease-free state
(`L* = I* = R* = T* = 0`). -/
theorem refute_proposition1_no_dfe_convergence (p : Params) (hk2 : p.k₂ < 1) :
    ∀ x : ℝ → State, IsForwardSolution p x →
      ∀ x_star : State,
        Filter.Tendsto x Filter.atTop (nhds x_star) →
        IsDiseaseFree x_star → False := by
  intro x hx x_star hlim hdf
  rw [isForwardSolution_iff] at hx
  have hcont : Continuous (vectorField p) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · change Continuous fun y : State => vectorField p y 0
      simp only [vectorField_Q]; fun_prop
    · change Continuous fun y : State => vectorField p y 1
      simp only [vectorField_S]; fun_prop
    · change Continuous fun y : State => vectorField p y 2
      simp only [vectorField_L]; fun_prop
    · change Continuous fun y : State => vectorField p y 3
      simp only [vectorField_I]; fun_prop
    · change Continuous fun y : State => vectorField p y 4
      simp only [vectorField_R]; fun_prop
    · change Continuous fun y : State => vectorField p y 5
      simp only [vectorField_T]; fun_prop
  have hvf_lim : Filter.Tendsto (fun t => vectorField p (x t)) Filter.atTop
      (nhds (vectorField p x_star)) :=
    (hcont.tendsto x_star).comp hlim
  have heq : IsEquilibrium p x_star := by
    rw [isEquilibrium_iff]
    ext i
    have hi_lim : Filter.Tendsto (fun t => x t i) Filter.atTop (nhds (x_star i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hlim
    have hi_shift : Filter.Tendsto (fun t => x (t + 1) i) Filter.atTop (nhds (x_star i)) :=
      hi_lim.comp (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
    have hdiff_lim : Filter.Tendsto (fun t => x (t + 1) i - x t i) Filter.atTop (nhds 0) := by
      simpa using hi_shift.sub hi_lim
    have hvf_i : Filter.Tendsto (fun t => vectorField p (x t) i) Filter.atTop
        (nhds (vectorField p x_star i)) :=
      (continuous_apply i).continuousAt.tendsto.comp hvf_lim
    have hderiv_i : ∀ s ≥ 0, HasDerivAt (fun u => x u i) (vectorField p (x s) i) s :=
      fun s hs => (hasDerivAt_pi.mp (hx s hs)) i
    refine eq_of_forall_dist_le fun ε hε => ?_
    have hv_ev := Metric.tendsto_atTop.mp hvf_i (ε / 2) (by linarith)
    have hd_ev := Metric.tendsto_atTop.mp hdiff_lim (ε / 2) (by linarith)
    rcases hv_ev with ⟨N₁, hN₁⟩
    rcases hd_ev with ⟨N₂, hN₂⟩
    let T := max (max N₁ N₂) 0
    have hmvt : ∃ c ∈ Set.Ioo T (T + 1),
        vectorField p (x c) i = (x (T + 1) i - x T i) / ((T + 1) - T) := by
      refine exists_hasDerivAt_eq_slope (fun u => x u i) (fun u => vectorField p (x u) i)
        (by linarith) ?_ ?_
      · exact fun u hu => (hderiv_i u (by
          linarith [hu.1, le_max_right (max N₁ N₂) 0])).continuousAt.continuousWithinAt
      · exact fun u hu => hderiv_i u (by linarith [hu.1, le_max_right (max N₁ N₂) 0])
    rcases hmvt with ⟨c, hc, hslope⟩
    have hsub1 : (T + 1) - T = 1 := by ring
    rw [hsub1, div_one] at hslope
    have hcN₁ : N₁ ≤ c := by linarith [hc.1, le_max_left N₁ N₂, le_max_left (max N₁ N₂) 0]
    have hTN₂ : N₂ ≤ T := by linarith [le_max_right N₁ N₂, le_max_left (max N₁ N₂) 0]
    have hd1 : dist (vectorField p (x c) i) (vectorField p x_star i) < ε / 2 := hN₁ c hcN₁
    have hd2 : dist (x (T + 1) i - x T i) 0 < ε / 2 := hN₂ T hTN₂
    rw [Real.dist_eq, sub_zero] at hd2
    have h0i : (0 : State) i = 0 := rfl
    rw [Real.dist_eq, h0i, sub_zero]
    calc |vectorField p x_star i|
        = |(vectorField p x_star i - vectorField p (x c) i) + (x (T + 1) i - x T i)| := by
          rw [hslope]; ring_nf
      _ ≤ |vectorField p x_star i - vectorField p (x c) i| + |x (T + 1) i - x T i| :=
          abs_add_le _ _
      _ = dist (vectorField p (x c) i) (vectorField p x_star i) + |x (T + 1) i - x T i| := by
          rw [Real.dist_eq, abs_sub_comm]
      _ ≤ ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hk2_eq : p.k₂ = 1 := ((isEquilibrium_isDiseaseFree_iff p x_star hdf).mp heq).1
  linarith

/-! ### 4. Disproof of Proposition 2 (`Bifurcation_paper_4.tex`, lines 527–625) -/

/-- For every `p : Params`, `nextGenV p * claimedVInv p ≠ 1` (entry `(2, 1)` equals
`-2 α (1 + k₂) / A₂ ≠ 0` due to the wrong sign in `claimedVInv`). -/
theorem refute_proposition2_claimedVInv (p : Params) :
    nextGenV p * claimedVInv p ≠ 1 := by
  intro heq
  have h21 : (nextGenV p * claimedVInv p) 2 1 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1 :=
    congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) heq
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] at h21
  simp only [nextGenV_apply, claimedVInv_apply, mat3_apply] at h21
  have h1 : (2 : Fin 3) ≠ 1 := by decide
  rw [ite_eq_right_iff.mpr fun h => absurd h h1] at h21
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  have hμω : p.μ + p.ω ≠ 0 := by linarith [p.hμ, p.hω]
  have hzero : 2 * (p.α * (1 + p.k₂)) / infectiousExitRate p = 0 := by
    field_simp [ha₂, hμω] at h21 ⊢
    linarith
  have hpos : 0 < 2 * (p.α * (1 + p.k₂)) / infectiousExitRate p := by
    have hk : 0 < 1 + p.k₂ := by linarith [p.hk₂]
    have hnum : 0 < 2 * (p.α * (1 + p.k₂)) := by positivity [p.hα]
    exact div_pos hnum (infectiousExitRate_pos p)
  linarith

/-- Entry `(0, 1)` of `nextGenF p S * nextGenVInv p` is `θ S / A₂`, not `θ S (1 - k₂) / A₂`,
for every `p : Params` and `S ≠ 0`. -/
theorem refute_proposition2_FVInv_entry01 (p : Params) (S : ℝ) (hS : S ≠ 0) :
    (nextGenF p S * nextGenVInv p) 0 1 ≠ p.θ * S * (1 - p.k₂) / infectiousExitRate p := by
  rw [nextGenF_mul_nextGenVInv]
  simp only [mat3_apply]
  intro heq
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  field_simp [ha₂, hS] at heq
  have hdiff : p.θ * p.k₂ = 0 := by linarith
  have hnz : p.θ * p.k₂ ≠ 0 := mul_ne_zero p.hθ.ne' p.hk₂.ne'
  exact hnz hdiff

/-- Positive controls `(k₁, k₂)` in system `(3.9b)` do not force `R_e < 1`: for any positive
`k₁, k₂ > 0` and `S > 0`, there exist standing parameters `p : Params` with those controls and
`1 < reproductionNumber p S`. -/
theorem refute_proposition2_reproductionNumber_unbounded (k₁ k₂ S : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hS : 0 < S) :
    ∃ p : Params, p.k₁ = k₁ ∧ p.k₂ = k₂ ∧ 1 < reproductionNumber p S := by
  let a₁ := 1 + 1 + 1 * (1 + k₁)
  let a₂ := 1 + 1 + 1 * (1 + k₂)
  let θ_big := 2 * (a₁ * a₂) / S
  have ha₁ : 0 < a₁ := by dsimp [a₁]; linarith
  have ha₂ : 0 < a₂ := by dsimp [a₂]; linarith
  have hθ : 0 < θ_big := by dsimp [θ_big]; positivity
  refine ⟨{
    σ := 1, υ := 1, μ := 1, η := 1, γ := 1, α := 1, β := 1, ω := 1, δ := 1,
    θ := θ_big, k₁ := k₁, k₂ := k₂, f := 1 / 2,
    hσ := one_pos, hυ := one_pos, hμ := one_pos, hη := one_pos, hγ := one_pos,
    hα := one_pos, hβ := one_pos, hω := one_pos, hδ := one_pos, hθ := hθ,
    hk₁ := hk₁, hk₂ := hk₂, hf₀ := by norm_num, hf₁ := by norm_num
  }, rfl, rfl, ?_⟩
  rw [reproductionNumber_def, latentExitRate_def, infectiousExitRate_def]
  change 1 < 1 * θ_big * S / (a₁ * a₂)
  have hval : 1 * θ_big * S / (a₁ * a₂) = 2 := by
    dsimp [θ_big]
    field_simp [hS.ne', ha₁.ne', ha₂.ne']
  linarith

/-! ### 5. Disproof of Theorem 1 (`thm1`, `Bifurcation_paper_4.tex`, lines 660–818) -/

/-- `paperClaimedPsi p = (μ + γ + α(1+k₂)) / β` omits the factor
`latentExitRate p = μ + β + η(1+k₁)` and fails to make `paperJacobian p (paperClaimedPsi p)`
singular whenever `latentExitRate p ≠ 1`. -/
theorem refute_thm1_paperClaimedPsi_not_singular (p : Params) (hA₁ : latentExitRate p ≠ 1) :
    Matrix.det (paperJacobian p (paperClaimedPsi p)) ≠ 0 := by
  intro hdet
  have heq : paperClaimedPsi p = criticalPsi p := (paperJacobian_det_eq_zero_iff p _).mp hdet
  rw [paperClaimedPsi_def, criticalPsi_def] at heq
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  field_simp [hβ, ha₂] at heq
  exact hA₁ heq.symm

/-- Concrete witness using `table1Params` showing
`det (paperJacobian table1Params (paperClaimedPsi table1Params)) ≠ 0`. -/
theorem refute_thm1_paperClaimedPsi_table1 :
    Matrix.det (paperJacobian table1Params (paperClaimedPsi table1Params)) ≠ 0 := by
  refine refute_thm1_paperClaimedPsi_not_singular table1Params ?_
  rw [latentExitRate_def, table1Params_β, table1Params_μ, table1Params_η, table1Params_k₁]
  norm_num

/-- For every `p : Params` with `p.k₂ = 1`, any non-negative equilibrium `x` of `(3.9b)` with
`reproductionNumber p (trueDFEWhenK2One p 1) ≤ 1` must be disease-free (`L = I = R = T = 0`).
Thus no non-negative sub-threshold endemic equilibrium exists when `k₂ = 1`. -/
theorem no_subthreshold_endemic_equilibrium_when_k2_one (p : Params) (hk2 : p.k₂ = 1)
    (x : State) (hx_nonneg : IsNonnegState x) (heq : IsEquilibrium p x)
    (hR_le : reproductionNumber p (trueDFEWhenK2One p 1) ≤ 1) :
    IsDiseaseFree x := by
  have hQ : x 0 = trueDFEWhenK2One p 0 := by
    rw [trueDFEWhenK2One_0]
    exact equilibrium_Q_eq p heq
  have hT : x 5 = (p.η * (1 + p.k₁) * x 2 + p.α * (1 + p.k₂) * x 3) / (p.μ + p.ω) :=
    equilibrium_T_eq p heq
  have hR : x 4 = p.ω * x 5 / (p.μ + p.δ) := equilibrium_R_eq p heq
  rw [isEquilibrium_iff] at heq
  have h1 : vectorField p x 1 = 0 := congrFun heq 1
  have h2 : vectorField p x 2 = 0 := congrFun heq 2
  have h3 : vectorField p x 3 = 0 := congrFun heq 3
  rw [vectorField_I, hk2, sub_self, mul_zero, add_zero] at h3
  have ha₁ : latentExitRate p ≠ 0 := (latentExitRate_pos p).ne'
  have ha₂ : infectiousExitRate p ≠ 0 := (infectiousExitRate_pos p).ne'
  have hβ : p.β ≠ 0 := p.hβ.ne'
  have hL_of_I : x 2 = infectiousExitRate p / p.β * x 3 := by
    rw [infectiousExitRate_def, hk2]
    field_simp [hβ]
    linarith
  by_cases hI0 : x 3 = 0
  · have hL0 : x 2 = 0 := by rw [hL_of_I, hI0, mul_zero]
    have hT0 : x 5 = 0 := by rw [hT, hL0, hI0]; ring
    have hR0 : x 4 = 0 := by rw [hR, hT0]; ring
    exact (isDiseaseFree_iff x).mpr ⟨hL0, hI0, hR0, hT0⟩
  · exfalso
    have hI_pos : 0 < x 3 := lt_of_le_of_ne ((isNonnegState_iff x).mp hx_nonneg 3) (Ne.symm hI0)
    rw [vectorField_L] at h2
    have hL_eq : p.θ * x 1 * x 3 = latentExitRate p * x 2 := by
      rw [latentExitRate_def]
      linarith
    rw [hL_of_I] at hL_eq
    have hθS : p.θ * x 1 = latentExitRate p * infectiousExitRate p / p.β := by
      have hmul : (p.θ * x 1 - latentExitRate p * infectiousExitRate p / p.β) * x 3 = 0 := by
        calc (p.θ * x 1 - latentExitRate p * infectiousExitRate p / p.β) * x 3
            = p.θ * x 1 * x 3 - latentExitRate p * (infectiousExitRate p / p.β * x 3) := by ring
          _ = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hI0)
    rw [vectorField_S, hk2, sub_self, mul_zero, sub_zero, hQ] at h1
    have hQ_S0 : p.υ * trueDFEWhenK2One p 0 + (1 - p.f) * p.σ = p.μ * trueDFEWhenK2One p 1 := by
      have hμυ : p.μ + p.υ ≠ 0 := by linarith [p.hμ, p.hυ]
      have hμ : p.μ ≠ 0 := p.hμ.ne'
      rw [trueDFEWhenK2One_0, trueDFEWhenK2One_1]
      field_simp [hμυ, hμ]
    rw [hQ_S0] at h1
    have hT_eq : x 5 = (p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) +
        p.α * (1 + p.k₂)) / (p.μ + p.ω) * x 3 := by
      rw [hT, hL_of_I]
      ring
    have hR_eq : x 4 = (p.ω / (p.μ + p.δ)) * ((p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) +
        p.α * (1 + p.k₂)) / (p.μ + p.ω)) * x 3 := by
      rw [hR, hT_eq]
      ring
    have hμδ_pos : 0 < p.μ + p.δ := by linarith [p.hμ, p.hδ]
    have hμω_pos : 0 < p.μ + p.ω := by linarith [p.hμ, p.hω]
    have hω_lt : p.ω / (p.μ + p.ω) < 1 := (div_lt_one hμω_pos).mpr (by linarith [p.hμ])
    have hδ_lt : p.δ / (p.μ + p.δ) < 1 := (div_lt_one hμδ_pos).mpr (by linarith [p.hμ])
    have hC_pos : 0 < p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) + p.α * (1 + p.k₂) := by
      have ha₂p : 0 < infectiousExitRate p := infectiousExitRate_pos p
      have hk1 : 0 < 1 + p.k₁ := by linarith [p.hk₁]
      have hk2p : 0 < 1 + p.k₂ := by linarith [p.hk₂]
      positivity [p.hη, p.hβ, p.hα]
    have hδR_lt_C : p.δ * x 4 <
        (p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) + p.α * (1 + p.k₂)) * x 3 := by
      have h1_prod : p.δ * x 4 = (p.δ / (p.μ + p.δ)) * (p.ω / (p.μ + p.ω)) *
          ((p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) + p.α * (1 + p.k₂)) * x 3) := by
        rw [hR_eq]
        field_simp [hμδ_pos.ne', hμω_pos.ne']
      have hprod_lt : (p.δ / (p.μ + p.δ)) * (p.ω / (p.μ + p.ω)) < 1 := by
        have hw0 : 0 ≤ p.ω / (p.μ + p.ω) := (div_pos p.hω hμω_pos).le
        calc (p.δ / (p.μ + p.δ)) * (p.ω / (p.μ + p.ω))
            ≤ 1 * (p.ω / (p.μ + p.ω)) := mul_le_mul_of_nonneg_right hδ_lt.le hw0
          _ = p.ω / (p.μ + p.ω) := one_mul _
          _ < 1 := hω_lt
      rw [h1_prod]
      nlinarith [mul_pos hC_pos hI_pos]
    have hC_lt_θS : p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) + p.α * (1 + p.k₂) <
        p.θ * x 1 := by
      rw [hθS, latentExitRate_def, infectiousExitRate_def]
      have hA₂p : 0 < p.μ + p.γ + p.α * (1 + p.k₂) := by
        have := infectiousExitRate_pos p
        rwa [infectiousExitRate_def] at this
      have h_id : (p.β + p.μ + p.η * (1 + p.k₁)) * (p.μ + p.γ + p.α * (1 + p.k₂)) / p.β -
          (p.η * (1 + p.k₁) * ((p.μ + p.γ + p.α * (1 + p.k₂)) / p.β) + p.α * (1 + p.k₂)) =
          p.μ + p.γ + p.μ * (p.μ + p.γ + p.α * (1 + p.k₂)) / p.β := by
        field_simp [hβ]
        ring
      have hdiff_pos : 0 < p.μ + p.γ + p.μ * (p.μ + p.γ + p.α * (1 + p.k₂)) / p.β := by
        positivity [p.hμ, p.hγ, p.hβ]
      linarith
    have hδR_lt_θSI : p.δ * x 4 < p.θ * x 1 * x 3 := by
      have h1' : (p.η * (1 + p.k₁) * (infectiousExitRate p / p.β) + p.α * (1 + p.k₂)) * x 3 <
          p.θ * x 1 * x 3 := mul_lt_mul_of_pos_right hC_lt_θS hI_pos
      linarith
    have hS_lt_S0 : x 1 < trueDFEWhenK2One p 1 := by
      have hμS : p.μ * x 1 < p.μ * trueDFEWhenK2One p 1 := by linarith
      exact (mul_lt_mul_iff_right₀ p.hμ).mp hμS
    have hRe_x1 : reproductionNumber p (x 1) = 1 := by
      rw [reproductionNumber_def]
      rw [show p.β * p.θ * x 1 = p.β * (p.θ * x 1) by ring, hθS]
      field_simp [hβ, ha₁, ha₂]
    have hRe_lt : reproductionNumber p (x 1) < reproductionNumber p (trueDFEWhenK2One p 1) := by
      rw [reproductionNumber_def, reproductionNumber_def]
      have ha₁a₂ : 0 < latentExitRate p * infectiousExitRate p :=
        mul_pos (latentExitRate_pos p) (infectiousExitRate_pos p)
      have hnum : p.β * p.θ * x 1 < p.β * p.θ * trueDFEWhenK2One p 1 :=
        mul_lt_mul_of_pos_left hS_lt_S0 (mul_pos p.hβ p.hθ)
      exact div_lt_div_of_pos_right hnum ha₁a₂
    linarith

/-- Global refutation of backward bifurcation for system `(3.9b)`: for every `p : Params`, there
never exist a disease-free equilibrium `x_dfe` and a non-negative non-disease-free endemic
equilibrium `x_end` satisfying `reproductionNumber p (x_dfe 1) ≤ 1`. Specifically, if `p.k₂ ≠ 1`
then no disease-free equilibrium exists, while if `p.k₂ = 1` and `reproductionNumber p S⁰ ≤ 1`
then every non-negative equilibrium is disease-free. -/
theorem refute_thm1_no_backward_bifurcation (p : Params) :
    ¬ ∃ (x_dfe x_end : State),
        IsDiseaseFree x_dfe ∧ IsEquilibrium p x_dfe ∧
        IsNonnegState x_end ∧ IsEquilibrium p x_end ∧ ¬ IsDiseaseFree x_end ∧
        reproductionNumber p (x_dfe 1) ≤ 1 := by
  rintro ⟨x_dfe, x_end, hdf_dfe, heq_dfe, hnn_end, heq_end, hnotdf_end, hR_le⟩
  rcases (isEquilibrium_isDiseaseFree_iff p x_dfe hdf_dfe).mp heq_dfe with ⟨hk2, rfl⟩
  exact hnotdf_end
    (no_subthreshold_endemic_equilibrium_when_k2_one p hk2 x_end hnn_end heq_end hR_le)

/-- Framing the absence of a sub-threshold bifurcation branch in the canonical
`Bifurcation.IsBifurcationPointAlong` framework of `PaperLib.Analysis.Bifurcation.Basic`:
for any `p : Params` with `p.k₂ = 1` and `reproductionNumber p (trueDFEWhenK2One p 1) < 1`,
consider the parametric equilibrium map on the non-negative orthant
`F (θ', x) = vectorField (withTheta θ') x.1` along the constant disease-free curve
`γ _ := ⟨trueDFEWhenK2One p, ...⟩`. Because `reproductionNumber < 1` is an open condition in `θ'`,
every non-negative zero of `F (μ, ·)` in an open neighborhood of `p.θ` equals `trueDFEWhenK2One p`,
so `nontrivialSolutionSetAlong` is empty in that neighborhood of `(p.θ, trueDFEWhenK2One p)` and
`¬ Bifurcation.IsBifurcationPointAlong F γ p.θ`. -/
theorem not_isBifurcationPointAlong_subthreshold_nonneg (p : Params) (hk2 : p.k₂ = 1)
    (hR_lt : reproductionNumber p (trueDFEWhenK2One p 1) < 1) :
    let withTheta : ℝ → Params := fun θ' =>
      if hθ' : 0 < θ' then { p with θ := θ', hθ := hθ' } else p
    let F : ℝ × { x : State // IsNonnegState x } → State := fun q =>
      vectorField (withTheta q.1) q.2.1
    let γ : ℝ → { x : State // IsNonnegState x } := fun _ =>
      ⟨trueDFEWhenK2One p, (trueDFEWhenK2One_nonneg_and_eq p hk2).1⟩
    ¬ Bifurcation.IsBifurcationPointAlong F γ p.θ := by
  intro withTheta F γ hbif
  have hθ_open : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hR_cont : Continuous (fun θ' : ℝ =>
      p.β * θ' * trueDFEWhenK2One p 1 / (latentExitRate p * infectiousExitRate p)) := by
    fun_prop
  let U_R : Set ℝ := { θ' : ℝ |
    p.β * θ' * trueDFEWhenK2One p 1 / (latentExitRate p * infectiousExitRate p) < 1 }
  have hU_R_open : IsOpen U_R := isOpen_lt hR_cont continuous_const
  let U : Set ℝ := Set.Ioi (0 : ℝ) ∩ U_R
  have hpθ_mem : p.θ ∈ U_R := by
    change p.β * p.θ * trueDFEWhenK2One p 1 / (latentExitRate p * infectiousExitRate p) < 1
    rwa [← reproductionNumber_def]
  have hU_mem : U ∈ nhds p.θ := IsOpen.mem_nhds (hθ_open.inter hU_R_open) ⟨p.hθ, hpθ_mem⟩
  rcases Bifurcation.isBifurcationPointAlong_iff_forall_prod_nhds.mp hbif with ⟨_, hnhds⟩
  obtain ⟨μ, hμU, x, _, hFx, hne⟩ := hnhds U hU_mem Set.univ Filter.univ_mem
  have hμ_pos : 0 < μ := hμU.1
  have hμ_R : p.β * μ * trueDFEWhenK2One p 1 / (latentExitRate p * infectiousExitRate p) < 1 :=
    hμU.2
  have hwith : withTheta μ = { p with θ := μ, hθ := hμ_pos } := by
    dsimp [withTheta]
    simp only [hμ_pos, dite_true]
  have heq_pμ : IsEquilibrium { p with θ := μ, hθ := hμ_pos } x.1 := by
    simpa [F, hwith, isEquilibrium_iff] using hFx
  have hR_pμ : reproductionNumber { p with θ := μ, hθ := hμ_pos }
      (trueDFEWhenK2One { p with θ := μ, hθ := hμ_pos } 1) ≤ 1 := by
    simpa [reproductionNumber_def, trueDFEWhenK2One_1, latentExitRate_def,
      infectiousExitRate_def] using hμ_R.le
  have hdf : IsDiseaseFree x.1 :=
    no_subthreshold_endemic_equilibrium_when_k2_one { p with θ := μ, hθ := hμ_pos } hk2
      x.1 x.2 heq_pμ hR_pμ
  have hx_eq : x.1 = trueDFEWhenK2One { p with θ := μ, hθ := hμ_pos } :=
    ((isEquilibrium_isDiseaseFree_iff { p with θ := μ, hθ := hμ_pos } x.1 hdf).mp heq_pμ).2
  have hdfe_eq : trueDFEWhenK2One { p with θ := μ, hθ := hμ_pos } = trueDFEWhenK2One p := by
    ext i
    fin_cases i <;>
      simp [trueDFEWhenK2One_0, trueDFEWhenK2One_1, trueDFEWhenK2One_2,
        trueDFEWhenK2One_3, trueDFEWhenK2One_4, trueDFEWhenK2One_5]
  exact hne (Subtype.ext (hx_eq.trans hdfe_eq))

/-- Concrete witness at `k₂ = 1` (modifying only `k₂ := 1` in `table1Params`):
`trueDFEWhenK2One` is a genuine non-negative equilibrium with `R_e = 209 / 6588 < 1`,
where every non-negative equilibrium is disease-free and no sub-threshold bifurcation occurs. -/
theorem table1_k2_one_subthreshold_witness :
    let p₁ : Params := { table1Params with k₂ := 1, hk₂ := one_pos }
    p₁.k₂ = 1 ∧
      IsNonnegState (trueDFEWhenK2One p₁) ∧
      IsEquilibrium p₁ (trueDFEWhenK2One p₁) ∧
      reproductionNumber p₁ (trueDFEWhenK2One p₁ 1) = 209 / 6588 ∧
      reproductionNumber p₁ (trueDFEWhenK2One p₁ 1) < 1 := by
  intro p₁
  have hne := trueDFEWhenK2One_nonneg_and_eq p₁ rfl
  have hRe : reproductionNumber p₁ (trueDFEWhenK2One p₁ 1) = 209 / 6588 := by
    rw [reproductionNumber_def, trueDFEWhenK2One_1, latentExitRate_def, infectiousExitRate_def]
    simp only [p₁, table1Params_β, table1Params_θ, table1Params_υ, table1Params_f, table1Params_σ,
      table1Params_μ, table1Params_η, table1Params_k₁, table1Params_γ, table1Params_α]
    norm_num
  exact ⟨rfl, hne.1, hne.2, hRe, by linarith⟩

/-- Joint non-vacuity and concrete refutation witness on `table1Params`:
1. `0 < table1Params.k₂ < 1` (standing hypotheses inhabited with `k₂ ≠ 1`);
2. `claimedDFE table1Params` fails `IsEquilibrium table1Params`;
3. no disease-free equilibrium exists at all for `table1Params`;
4. `reproductionNumber table1Params 2000 > 1` (despite `(4.5.4)` giving `< 1`);
5. `det (paperJacobian table1Params (paperClaimedPsi table1Params)) ≠ 0`. -/
theorem table1_joint_refutation_witness :
    0 < table1Params.k₂ ∧ table1Params.k₂ < 1 ∧
      ¬ IsEquilibrium table1Params (claimedDFE table1Params) ∧
      ¬ (∃ x : State, IsDiseaseFree x ∧ IsEquilibrium table1Params x) ∧
      1 < reproductionNumber table1Params 2000 ∧
      Matrix.det (paperJacobian table1Params (paperClaimedPsi table1Params)) ≠ 0 := by
  refine ⟨by norm_num [table1Params_k₂], by norm_num [table1Params_k₂],
    claimedDFE_never_equilibrium table1Params, no_diseaseFreeEquilibrium_table1,
    table1_controlled_reproductionNumber_gt_one.2, refute_thm1_paperClaimedPsi_table1⟩

end

end Papers.arxiv_2210_07937
