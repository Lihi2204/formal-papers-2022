module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.ForcingConvergence
public import Papers.arxiv_2203_02460.DiscreteApproximation
public import Papers.arxiv_2203_02460.FirstTermLimit
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Process.Filtration.Natural
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Main Disproofs and Standing-Hypothesis Non-Vacuity Witness for `arXiv:2203.02460`

Collects the boundary and formula counterexamples together with the joint non-vacuity witness
for `arXiv:2203.02460v2`:

1. **Boundary degeneracy and counterexamples at $t = 0$ and ungridded $t = 1/2$**
   (`main.tex:162–167, 194–204, 512–520`):
   - `termA_etaGrid_zero_ae`, `errorRemY1_zero_ae`, `normalizedError_zero_ae`: almost-sure
     vanishing at $t = 0$.
   - `not_mainthm_part1_at_zero`: counterexample to literal Theorem 2.1 (i) at $t = 0$.
   - `not_thmjoint_at_zero`: counterexample to literal Theorem 2.2 at $t = 0$ by first
     coordinate projection.
   - `not_cor_at_zero`: counterexample to literal Corollary 2.1 at $t = 0$.
   - `not_cor_ungridded_at_half`: counterexample to literal Corollary 2.1 for the ungridded
     normalized error $Y^n_{1/2}$ at $\alpha = 1/4$ via `not_tendstoInDistribution_N_n_1_half`.
2. **Counterexample to literal Proposition 4.4 with `kappa2Paper`** (`main.tex:175, 555–561`):
   - `not_prop1_literal_kappa2Paper`: refutes both `TendstoInDistribution` and `TendstoStablyKernel`
     toward the mixture with Eq. (2.2) variance factor `kappa2PaperSq (1/4)` for
     $\sigma = \mathrm{id}$, $X_0 = 1$, $\alpha = 1/4$, $t = 1$ by comparing real parts of
     characteristic functions at $u = 1$.
3. **Joint non-vacuity witness on `MultiWienerSpace (Fin 2)`**:
   - `indep_natural_multiWienerCoord_zero_one`: independence of the full natural filtrations of the
     two coordinate Brownian motions $W$ and $B$.
   - `standing_hypotheses_nonvacuity_witness`: unconditional zero-hypothesis witness simultaneously
     inhabiting all standing Brownian, regularity, equation-solution, and strict positivity
     properties on `MultiWienerSpace (Fin 2)`.
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 0. Private measurability and zero-grid helpers -/

private lemma brownianIntegrable_zero_md {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} :
    BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) := by
  refine ⟨stronglyMeasurable_const, fun T ↦ ?_⟩
  have h0 : Function.uncurry (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext p; rfl
  rw [h0]
  exact MemLp.zero

private lemma measurable_itoIntegral_always_md {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :
    Measurable (hW.itoIntegral H t) := by
  classical
  by_cases h : (∀ᵐ ω ∂P, Continuous fun s ↦ W s ω) ∧ BrownianIntegrable ℱ P H
  · exact (((hW.isStronglyPredictable_itoIntegral h.1 h.2).stronglyAdapted t).mono
      (ℱ.le t)).measurable
  · have h0 : hW.itoIntegral H t = 0 := by
      have hd := IsFilteredPreBrownianReal.itoIntegral_def hW H
      rw [hd, dite_eq_right_iff.mpr fun h' ↦ absurd h' h]
      rfl
    rw [h0]
    exact measurable_const

/-! ### 1. Boundary degeneracy at `t = 0` (`mainthm` (i), `thmjoint`, `cor`) -/

/-- Almost-sure vanishing of $A^n_{\eta_n(0)}$ at $t = 0$. -/
theorem termA_etaGrid_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n : ℝ≥0 → Ω → ℝ) :
    termA hW n α σ X_n (etaGridNN n 0) =ᵐ[P] 0 := by
  have hker :
      (fun (s : ℝ≥0) ω' ↦ psi1Kernel n α ((0 : ℝ≥0) : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) =
        0 := by
    ext s ω'
    rw [NNReal.coe_zero, psi1Kernel_eq_zero_of_le s.coe_nonneg, zero_mul]
    rfl
  filter_upwards [hW.itoIntegral_zero_ae_eq hc brownianIntegrable_zero_md] with ω hω
  rw [termA_def, etaGridNN_zero, hker]
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, mul_zero]

/-- Almost-sure vanishing of the remainder error $Y^{n,1}_0$ at $t = 0$. -/
theorem errorRemY1_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (n : ℕ) (α : ℝ) (σ : ℝ → ℝ) (X_n X : ℝ≥0 → Ω → ℝ) :
    errorRemY1 hW n α σ X_n X 0 =ᵐ[P] 0 := by
  have hker :
      (fun (s : ℝ≥0) ω' ↦
        volterraKernel α ((0 : ℝ≥0) : ℝ) (s : ℝ) * (σ (X_n (etaLeft n s) ω') - σ (X s ω'))) =
        0 := by
    ext s ω'
    simp [volterraKernel_def, not_lt.mpr s.coe_nonneg]
  filter_upwards [hW.itoIntegral_zero_ae_eq hc brownianIntegrable_zero_md] with ω hω
  rw [errorRemY1_def, hker]
  simp only [Pi.zero_apply] at hω ⊢
  rw [hω, mul_zero]

/-- Almost-sure vanishing of the normalized Euler error $Y^n_0 = n^{\alpha+1/2}(X^n_0 - X_0)$
at $t = 0$. -/
theorem normalizedError_zero_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (n : ℕ) (α : ℝ) (T : ℝ≥0) (X₀ : ℝ) (σ : ℝ → ℝ)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    normalizedError n α X_n X 0 =ᵐ[P] 0 := by
  have hker_e :
      (fun (s : ℝ≥0) ω' ↦
        eulerVolterraKernel n α ((0 : ℝ≥0) : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) = 0 := by
    ext s ω'
    simp [eulerVolterraKernel_def, not_lt.mpr s.coe_nonneg]
  have hker_v :
      (fun (s : ℝ≥0) ω' ↦ volterraKernel α ((0 : ℝ≥0) : ℝ) (s : ℝ) * σ (X s ω')) = 0 := by
    ext s ω'
    simp [volterraKernel_def, not_lt.mpr s.coe_nonneg]
  have hz := hW.itoIntegral_zero_ae_eq hc brownianIntegrable_zero_md
  filter_upwards [hX_n.eq_ae 0 bot_le, hX.eq_ae 0 bot_le, hz] with ω hE hV h0
  rw [hker_e] at hE
  rw [hker_v] at hV
  simp only [Pi.zero_apply] at h0 ⊢
  rw [normalizedError_apply, hE, hV, h0, add_zero, sub_self, mul_zero]

private lemma not_tendstoInDistribution_ae_zero_to_kappa1_mul_gaussian
    {U : ℕ → SingleWienerSpace → ℝ}
    (hU : ∀ n : ℕ, U n =ᵐ[stdWienerInfinitePi] 0)
    (X : ℝ≥0 → SingleWienerSpace → ℝ)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (Z₀ : Ω₀ → ℝ) (hZ₀ : HasLaw Z₀ (gaussianReal 0 1) P₀) :
    ¬ TendstoInDistribution U atTop
        (fun p : SingleWienerSpace × Ω₀ ↦
          kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2)
        (fun _ ↦ stdWienerInfinitePi) (stdWienerInfinitePi.prod P₀) := by
  intro htd
  have hmap_lhs (n : ℕ) : stdWienerInfinitePi.map (U n) = Measure.dirac 0 := by
    rw [Measure.map_congr (hU n)]
    exact (Measure.map_const stdWienerInfinitePi 0).trans (by simp)
  let v₀ : ℝ≥0 := ⟨(kappa1 (1 / 4)) ^ 2, sq_nonneg _⟩
  have hmap_rhs :
      (stdWienerInfinitePi.prod P₀).map
          (fun p : SingleWienerSpace × Ω₀ ↦
            kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2) =
        gaussianReal 0 v₀ := by
    let Z₀' : Ω₀ → ℝ := hZ₀.aemeasurable.mk Z₀
    have hZ₀_meas : Measurable Z₀' := hZ₀.aemeasurable.measurable_mk
    have hZ₀_ae : Z₀ =ᵐ[P₀] Z₀' := hZ₀.aemeasurable.ae_eq_mk
    have hfn :
        (fun p : SingleWienerSpace × Ω₀ ↦
          kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2) =ᵐ[
            stdWienerInfinitePi.prod P₀]
        (fun z : ℝ ↦ kappa1 (1 / 4) * z) ∘ (Z₀' ∘ Prod.snd) := by
      filter_upwards [MeasureTheory.measurePreserving_snd.quasiMeasurePreserving.ae hZ₀_ae]
        with p hp
      simp only [Function.comp_apply, mul_one]
      rw [hp]
    have hZ₀'_eq : P₀.map Z₀' = gaussianReal 0 1 :=
      (Measure.map_congr hZ₀_ae.symm).trans hZ₀.map_eq
    rw [Measure.map_congr hfn,
      ← Measure.map_map (continuous_const_mul (kappa1 (1 / 4))).measurable
        (hZ₀_meas.comp measurable_snd),
      ← Measure.map_map hZ₀_meas measurable_snd,
      Measure.map_snd_prod, measure_univ, one_smul, hZ₀'_eq, gaussianReal_map_const_mul]
    simp only [mul_zero, mul_one]
    congr 1
  have ht_const :
      Tendsto (fun _ : ℕ ↦ (Measure.dirac (0 : ℝ)).toProbabilityMeasure)
        atTop (𝓝 (gaussianReal 0 v₀).toProbabilityMeasure) := by
    refine (htd.tendsto.congr' (.of_forall fun n ↦ ?_)).trans_eq ?_
    · exact ProbabilityMeasure.toMeasure_injective (hmap_lhs n)
    · exact congrArg 𝓝 (ProbabilityMeasure.toMeasure_injective hmap_rhs)
  have heq_meas : Measure.dirac (0 : ℝ) = gaussianReal 0 v₀ :=
    congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique tendsto_const_nhds ht_const)
  have hk_pos : 0 < kappa1 (1 / 4) := kappa1_pos (by norm_num) (by norm_num) (by norm_num)
  have hv_ne : v₀ ≠ 0 := by
    intro h
    have hv_sq : (kappa1 (1 / 4)) ^ 2 = 0 := congrArg (Subtype.val : ℝ≥0 → ℝ) h
    nlinarith [sq_pos_of_pos hk_pos]
  have h0 := congrArg (fun μ : Measure ℝ ↦ μ {0}) heq_meas
  have _ : NullSingletonClass (gaussianReal 0 v₀) := nullSingletonClass_gaussianReal hv_ne
  rw [Measure.dirac_apply_of_mem (Set.mem_singleton 0), measure_singleton] at h0
  exact one_ne_zero h0

private lemma exists_const_one_solutions_singleWiener :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) (X_n n)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X_n n t ω)) := by
  classical
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, hX_sol, hX_cont⟩ := exists_isVolterraSolution
    isFilteredPreBrownianReal_singleGluedWiener hc (α := 1 / 4) (by norm_num) (by norm_num) 1 1
    (LipschitzWith.const (1 : ℝ))
  have hex : ∀ n : ℕ, 0 < n → ∃ Y : ℝ≥0 → SingleWienerSpace → ℝ,
      IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) Y ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ Y t ω)) := fun n hn ↦ by
    obtain ⟨Y, hY_sol, hY_cont, _⟩ := exists_isEulerVolterraSolution
      isFilteredPreBrownianReal_singleGluedWiener hc hn (α := 1 / 4) (by norm_num) (by norm_num) 1 1
      (LipschitzWith.const (1 : ℝ))
    exact ⟨Y, hY_sol, hY_cont⟩
  let X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ := fun n ↦
    if hn : 0 < n then (hex n hn).choose else 0
  have hXn_eq : ∀ {n : ℕ} (hn : 0 < n), X_n n = (hex n hn).choose := fun {n} hn ↦ by
    simp only [X_n, hn, ↓reduceDIte]
  refine ⟨X, X_n, hX_sol, fun {n} hn ↦ ?_, hX_cont, fun {n} hn ↦ ?_⟩
  · rw [hXn_eq hn]; exact (hex n hn).choose_spec.1
  · rw [hXn_eq hn]; exact (hex n hn).choose_spec.2

/-- **Counterexample to literal Theorem 2.1 (i) at $t = 0$**: for $\alpha = 1/4$,
$T = 1$, $X_0 = 1$, and $\sigma \equiv 1$, $A^n_{\eta_n(0)} = 0$ a.s. does not converge in
distribution to $\kappa_1(1/4)\sigma(X_0) Z_0$. -/
theorem not_mainthm_part1_at_zero :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) (X_n n)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X_n n t ω)) ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (Z₀ : Ω₀ → ℝ), HasLaw Z₀ (gaussianReal 0 1) P₀ →
        ¬ TendstoInDistribution
            (fun n ↦ termA isFilteredPreBrownianReal_singleGluedWiener n (1 / 4)
              (fun _ ↦ 1) (X_n n) (etaGridNN n 0))
            atTop
            (fun p : SingleWienerSpace × Ω₀ ↦
              kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2)
            (fun _ ↦ stdWienerInfinitePi) (stdWienerInfinitePi.prod P₀) := by
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, X_n, hX, hX_n, hXc, hXnc⟩ := exists_const_one_solutions_singleWiener
  refine ⟨X, X_n, hX, hX_n, hXc, hXnc, fun {Ω₀} _ P₀ _ Z₀ hZ₀ ↦
    not_tendstoInDistribution_ae_zero_to_kappa1_mul_gaussian
      (fun n ↦ termA_etaGrid_zero_ae isFilteredPreBrownianReal_singleGluedWiener hc n (1 / 4)
        (fun _ ↦ 1) (X_n n)) X P₀ Z₀ hZ₀⟩

/-- **Counterexample to literal Theorem 2.2 at $t = 0$**: projecting the joint vector
$(A^n_{\eta_n(0)}, Y^{n,1}_0)$ to its first coordinate contradicts `not_mainthm_part1_at_zero`. -/
theorem not_thmjoint_at_zero :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) (X_n n)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X_n n t ω)) ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (Z₀ : Ω₀ → ℝ) (Y₀ : SingleWienerSpace × Ω₀ → ℝ),
        HasLaw Z₀ (gaussianReal 0 1) P₀ →
        Y₀ =ᵐ[stdWienerInfinitePi.prod P₀] 0 →
        ¬ TendstoInDistribution
            (fun n ω ↦
              (termA isFilteredPreBrownianReal_singleGluedWiener n (1 / 4)
                (fun _ ↦ 1) (X_n n) (etaGridNN n 0) ω,
               errorRemY1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4)
                (fun _ ↦ 1) (X_n n) X 0 ω))
            atTop
            (fun p : SingleWienerSpace × Ω₀ ↦
              (kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2, Y₀ p))
            (fun _ ↦ stdWienerInfinitePi) (stdWienerInfinitePi.prod P₀) := by
  obtain ⟨X, X_n, hX, hX_n, hXc, hXnc, hnot⟩ := not_mainthm_part1_at_zero
  refine ⟨X, X_n, hX, hX_n, hXc, hXnc, fun {Ω₀} _ P₀ _ Z₀ Y₀ hZ₀ _ htd ↦ ?_⟩
  exact hnot P₀ Z₀ hZ₀ (htd.continuous_comp continuous_fst)

/-- **Counterexample to literal Corollary 2.1 at $t = 0$**: for $\alpha = 1/4$, $T = 1$,
$X_0 = 1$, and $\sigma \equiv 1$, the normalized Euler error $Y^n_0 = 0$ a.s. does not converge in
distribution to $\kappa_1(1/4)\sigma(X_0) Z_0$. -/
theorem not_cor_at_zero :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) (X_n n)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X_n n t ω)) ∧
      (∀ n : ℕ, normalizedError n (1 / 4) (X_n n) X 0 =ᵐ[stdWienerInfinitePi] 0) ∧
      ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
        (Z₀ : Ω₀ → ℝ), HasLaw Z₀ (gaussianReal 0 1) P₀ →
        ¬ TendstoInDistribution
            (fun n ↦ normalizedError n (1 / 4) (X_n n) X 0)
            atTop
            (fun p : SingleWienerSpace × Ω₀ ↦
              kappa1 (1 / 4) * (fun _ : ℝ ↦ (1 : ℝ)) (X 0 p.1) * Z₀ p.2)
            (fun _ ↦ stdWienerInfinitePi) (stdWienerInfinitePi.prod P₀) := by
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, X_n, hX, hX_n, hXc, hXnc⟩ := exists_const_one_solutions_singleWiener
  have hzero : ∀ n : ℕ, normalizedError n (1 / 4) (X_n n) X 0 =ᵐ[stdWienerInfinitePi] 0 := by
    intro n
    by_cases hn : 0 < n
    · exact normalizedError_zero_ae isFilteredPreBrownianReal_singleGluedWiener hc n (1 / 4) 1 1
        (fun _ ↦ 1) (hX_n hn) hX
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      refine .of_forall fun ω ↦ ?_
      rw [normalizedError_apply, Nat.cast_zero, Real.zero_rpow (by norm_num), zero_mul,
        Pi.zero_apply]
  refine ⟨X, X_n, hX, hX_n, hXc, hXnc, hzero, fun {Ω₀} _ P₀ _ Z₀ hZ₀ ↦
    not_tendstoInDistribution_ae_zero_to_kappa1_mul_gaussian hzero X P₀ Z₀ hZ₀⟩

/-- **Counterexample to literal Corollary 2.1 for ungridded $Y^n_{1/2}$ at
$\alpha = 1/4$**: with $\sigma \equiv 1$, $Y^{n,1}_{1/2} = 0$ a.s. and
$Y^n_{1/2} = A^n_{1/2} = N^{n,1}_{1/2}$ a.s., so `Y^n_{1/2}` fails to converge in distribution to
any probability law whatsoever. -/
theorem not_cor_ungridded_at_half :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 (fun _ ↦ 1) X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 (fun _ ↦ 1) (X_n n)) ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X t ω)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ X_n n t ω)) ∧
      (∀ {n : ℕ}, 0 < n →
        errorRemY1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (fun _ ↦ 1)
          (X_n n) X (1 / 2) =ᵐ[stdWienerInfinitePi] 0) ∧
      (∀ {n : ℕ}, 0 < n →
        normalizedError n (1 / 4) (X_n n) X (1 / 2) =ᵐ[stdWienerInfinitePi]
          N_n_1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (1 / 2)) ∧
      ¬ ∃ (Ω' : Type*) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
          (L : Ω' → ℝ),
        TendstoInDistribution (fun n ↦ normalizedError n (1 / 4) (X_n n) X (1 / 2))
          atTop L (fun _ ↦ stdWienerInfinitePi) P' := by
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, X_n, hX, hX_n, hXc, hXnc⟩ := exists_const_one_solutions_singleWiener
  have hY1_zero : ∀ {n : ℕ}, 0 < n →
      errorRemY1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (fun _ ↦ 1)
        (X_n n) X (1 / 2) =ᵐ[stdWienerInfinitePi] 0 := by
    intro n _
    have hker :
        (fun (s : ℝ≥0) (_ : SingleWienerSpace) ↦
          volterraKernel (1 / 4) ((1 / 2 : ℝ≥0) : ℝ) (s : ℝ) * ((1 : ℝ) - 1)) =
          (0 : ℝ≥0 → SingleWienerSpace → ℝ) := by
      ext s ω'; simp
    filter_upwards [(isFilteredPreBrownianReal_singleGluedWiener.itoIntegral_zero_indist
      hc).ae_eq_eval (1 / 2)] with ω hω
    rw [errorRemY1_def, hker]
    have hω' : isFilteredPreBrownianReal_singleGluedWiener.itoIntegral 0 (1 / 2) ω = 0 := hω
    simp only [Pi.zero_apply]
    rw [hω', mul_zero]
  have hN_eq : ∀ {n : ℕ}, 0 < n →
      normalizedError n (1 / 4) (X_n n) X (1 / 2) =ᵐ[stdWienerInfinitePi]
        N_n_1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (1 / 2) := by
    intro n hn
    have hdec := normalizedError_eq_termA_add_errorRemY1_ae
      isFilteredPreBrownianReal_singleGluedWiener hc hn (α := 1 / 4) (by norm_num) (by norm_num)
      (LipschitzWith.const (1 : ℝ)) (hX_n hn) hX (by norm_num : (1 / 2 : ℝ≥0) ≤ 1)
    filter_upwards [hdec, hY1_zero hn] with ω h1 h2
    rw [h1, h2, Pi.zero_apply, add_zero, termA_def, N_n_1_apply]
    have hfn :
        (fun (s : ℝ≥0) (_ : SingleWienerSpace) ↦
          psi1Kernel n (1 / 4) ((1 / 2 : ℝ≥0) : ℝ) (s : ℝ) * (1 : ℝ)) =
        fun (s : ℝ≥0) (_ : SingleWienerSpace) ↦
          if (s : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) then
            psi1 n (1 / 4) (s : ℝ) ((1 / 2 : ℝ≥0) : ℝ)
          else 0 := by
      ext s _; rw [mul_one, psi1Kernel_def]
    rw [hfn]
  refine ⟨X, X_n, hX, hX_n, hXc, hXnc, hY1_zero, hN_eq, ?_⟩
  rintro ⟨Ω', mΩ', P', hP', L, htd⟩
  have hN_aem : ∀ n : ℕ,
      AEMeasurable (N_n_1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (1 / 2))
        stdWienerInfinitePi := fun n ↦ by
    have hN_fn : N_n_1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (1 / 2) = fun ω ↦
        (n : ℝ) ^ (1 / 4 + 1 / 2 : ℝ) * isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
          (fun s _ ↦ if (s : ℝ) < ((1 / 2 : ℝ≥0) : ℝ) then
            psi1 n (1 / 4) (s : ℝ) ((1 / 2 : ℝ≥0) : ℝ) else 0) (1 / 2) ω :=
      funext fun ω ↦ N_n_1_apply _ _ _ _ ω
    rw [hN_fn]
    exact (measurable_const.mul (measurable_itoIntegral_always_md
      isFilteredPreBrownianReal_singleGluedWiener _ (1 / 2))).aemeasurable
  have htd_N :
      TendstoInDistribution (fun n ↦
          N_n_1 isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (1 / 2))
        atTop L (fun _ ↦ stdWienerInfinitePi) P' :=
    htd.congr' hN_aem (eventually_atTop.mpr ⟨1, fun n hn ↦ hN_eq hn⟩) .rfl
  exact not_tendstoInDistribution_N_n_1_half isFilteredPreBrownianReal_singleGluedWiener hc
    ⟨Ω', mΩ', P', hP', L, htd_N⟩

/-! ### 2. Counterexample to literal Proposition 4.4 with `kappa2Paper` -/

private noncomputable def unitIntervalWeightedSqIntegral
    (Z : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace) : ℝ :=
  ∫ s in (0 : ℝ)..1, (1 - s) ^ (1 / 2 : ℝ) * (Z s.toNNReal ω) ^ 2

private lemma unitIntervalWeightedSqIntegral_nonneg
    (Z : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace) :
    0 ≤ unitIntervalWeightedSqIntegral Z ω := by
  rw [unitIntervalWeightedSqIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
  exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (sq_nonneg _)

private lemma measurable_unitIntervalWeightedSqIntegral
    {Z : ℝ≥0 → SingleWienerSpace → ℝ} (hZ : IsStronglyPredictable singleWienerFiltration Z) :
    Measurable (unitIntervalWeightedSqIntegral Z) := by
  have hmZ : Measurable (Function.uncurry Z) :=
    hZ.measurable.mono singleWienerFiltration.predictable_le_prod le_rfl
  have hm_prod : Measurable (fun p : ℝ × SingleWienerSpace ↦
      (1 - p.1) ^ (1 / 2 : ℝ) * (Z p.1.toNNReal p.2) ^ 2) :=
    ((measurable_const.sub measurable_fst).pow_const _).mul
      ((hmZ.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        measurable_snd)).pow_const 2)
  rw [show unitIntervalWeightedSqIntegral Z = fun ω ↦
      ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) ^ (1 / 2 : ℝ) * (Z s.toNNReal ω) ^ 2 from
    funext fun ω ↦ intervalIntegral.integral_of_le zero_le_one]
  exact (hm_prod.stronglyMeasurable.integral_prod_left'
    (μ := volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable

private lemma unitIntervalWeightedSqIntegral_ae_eq
    {Z₁ Z₂ : ℝ≥0 → SingleWienerSpace → ℝ}
    (hZ₁ : IsStronglyPredictable singleWienerFiltration Z₁)
    (hZ₂ : IsStronglyPredictable singleWienerFiltration Z₂)
    (hae : ∀ s ≤ 1, Z₁ s =ᵐ[stdWienerInfinitePi] Z₂ s) :
    unitIntervalWeightedSqIntegral Z₁ =ᵐ[stdWienerInfinitePi]
      unitIntervalWeightedSqIntegral Z₂ := by
  have hm₁ : Measurable (Function.uncurry Z₁) :=
    hZ₁.measurable.mono singleWienerFiltration.predictable_le_prod le_rfl
  have hm₂ : Measurable (Function.uncurry Z₂) :=
    hZ₂.measurable.mono singleWienerFiltration.predictable_le_prod le_rfl
  have hm_map : Measurable (fun q : ℝ × SingleWienerSpace ↦ (q.1.toNNReal, q.2)) :=
    (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
  have hm_eq : MeasurableSet
      {q : ℝ × SingleWienerSpace | Z₁ q.1.toNNReal q.2 = Z₂ q.1.toNNReal q.2} :=
    measurableSet_eq_fun (hm₁.comp hm_map) (hm₂.comp hm_map)
  let ind : ℝ → SingleWienerSpace → ℝ≥0∞ := fun s ω ↦
    if s ∈ Set.Icc (0 : ℝ) 1 ∧ Z₁ s.toNNReal ω ≠ Z₂ s.toNNReal ω then 1 else 0
  have hind_m : Measurable (Function.uncurry ind) :=
    Measurable.ite ((measurableSet_Icc.preimage measurable_fst).inter hm_eq.compl)
      measurable_const measurable_const
  have hzero : ∫⁻ ω, (∫⁻ s in Set.Icc (0 : ℝ) 1, ind s ω ∂volume) ∂stdWienerInfinitePi = 0 := by
    rw [lintegral_lintegral_swap (f := fun ω s ↦ ind s ω)
      (hind_m.comp measurable_swap).aemeasurable]
    refine setLIntegral_eq_zero measurableSet_Icc fun s hs ↦ ?_
    have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
    refine (lintegral_eq_zero_iff (hind_m.comp measurable_prodMk_left)).mpr ?_
    filter_upwards [hae s.toNNReal hs1] with ω hω
    simp [ind, hω]
  have hae_ω : ∀ᵐ ω ∂stdWienerInfinitePi,
      ∫⁻ s in Set.Icc (0 : ℝ) 1, ind s ω ∂volume = 0 :=
    (lintegral_eq_zero_iff hind_m.lintegral_prod_left').mp hzero
  filter_upwards [hae_ω] with ω hω_int
  have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ind s ω = 0 :=
    (lintegral_eq_zero_iff (hind_m.comp measurable_prodMk_right)).mp hω_int
  have hsub : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ind s ω = 0 :=
    ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl) hae_s
  rw [unitIntervalWeightedSqIntegral, unitIntervalWeightedSqIntegral,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_ae₀ measurableSet_Ioc.nullMeasurableSet ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hsub] with s hs_eq hs_mem
  have hIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_mem.1.le, hs_mem.2⟩
  have h0 := hs_eq hs_mem
  simp only [ind, hIcc, true_and, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h0
  rw [h0]

private lemma integrable_and_pos_integral_weightedSqIntegral_of_id
    {X : ℝ≥0 → SingleWienerSpace → ℝ}
    (hX : IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
      isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 id X) :
    Integrable (unitIntervalWeightedSqIntegral X) stdWienerInfinitePi ∧
      0 < ∫ ω, unitIntervalWeightedSqIntegral X ω ∂stdWienerInfinitePi := by
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨M_raw, hM_raw⟩ := hX.eLpNorm_two_bdd
  let M : ℝ := max M_raw 0
  have hX_le : ∀ s ≤ (1 : ℝ≥0), (eLpNorm (X s) 2 stdWienerInfinitePi).toReal ≤ M := fun s hs ↦
    (hM_raw s hs).trans (le_max_left _ _)
  have h2 : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hbi_X : ∀ t ≤ (1 : ℝ≥0),
      BrownianIntegrable singleWienerFiltration stdWienerInfinitePi
        (fun s ω' ↦ volterraKernel (1 / 4) (t : ℝ) (s : ℝ) * X s ω') := fun t ht ↦
    brownianIntegrable_kernel_mul_const (measurable_volterraKernel (1 / 4) (t : ℝ))
      (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hX.stronglyPredictable (k := 1)
      le_rfl (fun s hs ↦ h2 ▸ hX.memLp_two s (hs.2.trans ht))
      (fun s hs ↦ h2 ▸ hX_le s (hs.2.trans ht))
      (intervalIntegrable_volterraKernel_sq (by norm_num) t.coe_nonneg)
  have hX_sq_ge : ∀ s ≤ (1 : ℝ≥0), 1 ≤ ∫ ω, X s ω ^ 2 ∂stdWienerInfinitePi := fun s hs ↦ by
    have hX_int : Integrable (X s) stdWienerInfinitePi := (hX.memLp_two s hs).integrable one_le_two
    have hX_sq_int : Integrable (fun ω ↦ X s ω ^ 2) stdWienerInfinitePi :=
      (hX.memLp_two s hs).integrable_sq
    have hito_zero := isFilteredPreBrownianReal_singleGluedWiener.integral_itoIntegral_eq_zero hc
      (hbi_X s hs) s
    have hmean : ∫ ω, X s ω ∂stdWienerInfinitePi = 1 := by
      have hae : X s =ᵐ[stdWienerInfinitePi] fun ω ↦ 1 +
          isFilteredPreBrownianReal_singleGluedWiener.itoIntegral
            (fun r ω' ↦ volterraKernel (1 / 4) (s : ℝ) (r : ℝ) * X r ω') s ω :=
        hX.eq_ae s hs
      rw [integral_congr_ae hae, integral_add (integrable_const 1)
        ((isFilteredPreBrownianReal_singleGluedWiener.memLp_itoIntegral hc
          (hbi_X s hs) s).integrable one_le_two),
        hito_zero, integral_const, probReal_univ, one_smul, add_zero]
    have hnn : 0 ≤ ∫ ω, (X s ω - 1) ^ 2 ∂stdWienerInfinitePi :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (X s ω - 1) ^ 2 ∂stdWienerInfinitePi =
        (∫ ω, X s ω ^ 2 ∂stdWienerInfinitePi) - 2 * ∫ ω, X s ω ∂stdWienerInfinitePi + 1 := by
      have hfn : (fun ω ↦ (X s ω - 1) ^ 2) = fun ω ↦ (X s ω ^ 2 - 2 * X s ω) + 1 := by
        ext ω; ring
      rw [hfn, integral_add (f := fun ω ↦ X s ω ^ 2 - 2 * X s ω) (g := fun _ ↦ (1 : ℝ))
        (hX_sq_int.sub (hX_int.const_mul 2)) (integrable_const 1),
        integral_sub (f := fun ω ↦ X s ω ^ 2) (g := fun ω ↦ 2 * X s ω)
          hX_sq_int (hX_int.const_mul 2),
        integral_const_mul, integral_const, probReal_univ, one_smul]
    linarith [hnn, hexp, hmean]
  let μs : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let g : ℝ × SingleWienerSpace → ℝ := fun p ↦ (1 - p.1) ^ (1 / 2 : ℝ) * (X p.1.toNNReal p.2) ^ 2
  have hmX : Measurable (Function.uncurry X) :=
    hX.stronglyPredictable.measurable.mono singleWienerFiltration.predictable_le_prod le_rfl
  have hm_g : Measurable g :=
    ((measurable_const.sub measurable_fst).pow_const _).mul
      ((hmX.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        measurable_snd)).pow_const 2)
  have hX_sq_le : ∀ s ≤ (1 : ℝ≥0), ∫ ω, X s ω ^ 2 ∂stdWienerInfinitePi ≤ M ^ 2 := fun s hs ↦ by
    have hmem := hX.memLp_two s hs
    have hL2 : eLpNorm (X s) 2 stdWienerInfinitePi ^ (2 : ℝ) =
        ENNReal.ofReal (∫ ω, X s ω ^ 2 ∂stdWienerInfinitePi) := by
      have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
        ENNReal.ofNat_ne_top hmem.aestronglyMeasurable
      rw [ENNReal.toReal_ofNat, one_div] at he
      rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
      have hcongr : (fun ω ↦ ‖X s ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (X s ω ^ 2) := by
        ext ω
        rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      rw [hcongr, ofReal_integral_eq_lintegral_ofReal hmem.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
    rw [ENNReal.rpow_two] at hL2
    have htr := congrArg ENNReal.toReal hL2
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr
    rw [← htr]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hX_le s hs) 2
  have hg_prod : Integrable g (μs.prod stdWienerInfinitePi) := by
    refine (integrable_prod_iff hm_g.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
      simpa only [g] using
        ((hX.memLp_two s.toNNReal hs1).integrable_sq).const_mul ((1 - s) ^ (1 / 2 : ℝ))
    · have hsm_s : StronglyMeasurable fun s : ℝ ↦ ∫ ω, ‖g (s, ω)‖ ∂stdWienerInfinitePi :=
        hm_g.norm.stronglyMeasurable.integral_prod_right'
      refine (integrable_const (M ^ 2)).mono' hsm_s.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hker0 : 0 ≤ (1 - s) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (sub_nonneg.mpr hs.2) _
      have hker1 : (1 - s) ^ (1 / 2 : ℝ) ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr hs.2) (by linarith [hs.1]) (by norm_num)
      have hnorm_eq : (fun ω ↦ ‖g (s, ω)‖) = fun ω ↦
          (1 - s) ^ (1 / 2 : ℝ) * (X s.toNNReal ω) ^ 2 := by
        ext ω
        exact Real.norm_of_nonneg (mul_nonneg hker0 (sq_nonneg _))
      have hint_nn : 0 ≤ ∫ ω, ‖g (s, ω)‖ ∂stdWienerInfinitePi :=
        integral_nonneg fun _ ↦ norm_nonneg _
      rw [Real.norm_of_nonneg hint_nn, hnorm_eq, integral_const_mul]
      calc (1 - s) ^ (1 / 2 : ℝ) * ∫ ω, (X s.toNNReal ω) ^ 2 ∂stdWienerInfinitePi
          ≤ 1 * M ^ 2 :=
            mul_le_mul hker1 (hX_sq_le s.toNNReal hs1) (integral_nonneg fun _ ↦ sq_nonneg _)
              zero_le_one
        _ = M ^ 2 := one_mul _
  have hI_int : Integrable (unitIntervalWeightedSqIntegral X) stdWienerInfinitePi := by
    have hr := hg_prod.integral_prod_right
    refine hr.congr (.of_forall fun ω ↦ ?_)
    rw [unitIntervalWeightedSqIntegral, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨hI_int, ?_⟩
  have hswap : ∫ ω, unitIntervalWeightedSqIntegral X ω ∂stdWienerInfinitePi =
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (1 - s) ^ (1 / 2 : ℝ) * ∫ ω, X s.toNNReal ω ^ 2 ∂stdWienerInfinitePi := by
    have h1 : ∫ ω, unitIntervalWeightedSqIntegral X ω ∂stdWienerInfinitePi =
        ∫ ω, (∫ s, g (s, ω) ∂μs) ∂stdWienerInfinitePi := by
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      rw [unitIntervalWeightedSqIntegral, intervalIntegral.integral_of_le zero_le_one]
    rw [h1, ← integral_prod_symm g hg_prod, integral_prod g hg_prod]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact integral_const_mul ((1 - s) ^ (1 / 2 : ℝ)) (fun ω ↦ X s.toNNReal ω ^ 2)
  have hker_int : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (1 / 2 : ℝ)) (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (TauCeti.intervalIntegrable_sub_rpow (by norm_num) 0 1)
  have hrhs_int : IntegrableOn
      (fun s : ℝ ↦ (1 - s) ^ (1 / 2 : ℝ) * ∫ ω, X s.toNNReal ω ^ 2 ∂stdWienerInfinitePi)
      (Set.Ioc 0 1) volume := by
    refine hg_prod.integral_prod_left.congr (.of_forall fun s ↦ ?_)
    exact integral_const_mul ((1 - s) ^ (1 / 2 : ℝ)) (fun ω ↦ X s.toNNReal ω ^ 2)
  have hmono : ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) ^ (1 / 2 : ℝ) ≤
      ∫ s in Set.Ioc (0 : ℝ) 1,
        (1 - s) ^ (1 / 2 : ℝ) * ∫ ω, X s.toNNReal ω ^ 2 ∂stdWienerInfinitePi := by
    refine setIntegral_mono_on hker_int hrhs_int measurableSet_Ioc fun s hs ↦ ?_
    have hs1 : s.toNNReal ≤ 1 := Real.toNNReal_le_iff_le_coe.mpr hs.2
    exact le_mul_of_one_le_right (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _)
      (hX_sq_ge s.toNNReal hs1)
  have heval : ∫ s in Set.Ioc (0 : ℝ) 1, (1 - s) ^ (1 / 2 : ℝ) = (2 / 3 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_sub_rpow (by norm_num) 0 1]
    norm_num
  linarith [hswap, hmono, heval]

private lemma charFun_bind_oneByOneGaussian_re
    (c : ℝ) (hc_nn : 0 ≤ c)
    (I : SingleWienerSpace → ℝ) (hI_nn : ∀ ω, 0 ≤ I ω) (hI_m : Measurable I) :
    let S : SingleWienerSpace → Matrix (Fin 1) (Fin 1) ℝ :=
      fun ω ↦ Matrix.of fun _ _ ↦ c * I ω
    ∃ _ : IsProbabilityMeasure
        (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S ω)),
      (charFun (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S ω))
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).re =
      ∫ ω, Real.exp (-(1 / 2 : ℝ) * c * I ω) ∂stdWienerInfinitePi := by
  intro S
  have hS_psd : ∀ ω, (S ω).PosSemidef := fun ω ↦ by
    have hmat : S ω = Matrix.vecMulVec (fun _ : Fin 1 ↦ √(c * I ω))
        (star fun _ : Fin 1 ↦ √(c * I ω)) := by
      ext i j
      simp [S, Matrix.vecMulVec_apply, star_trivial,
        Real.mul_self_sqrt (mul_nonneg hc_nn (hI_nn ω))]
    rw [hmat]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hS_m : Measurable S := by
    refine Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_const.mul hI_m
  have hκ_m : Measurable (fun ω ↦ multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (S ω)) :=
    measurable_multivariateGaussian.comp (measurable_const.prodMk hS_m)
  have hprob : IsProbabilityMeasure
      (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S ω)) :=
    isProbabilityMeasure_bind hκ_m.aemeasurable (ae_of_all _ fun _ ↦ inferInstance)
  refine ⟨hprob, ?_⟩
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 1) → ℂ := fun x ↦ Complex.exp ((inner ℝ x u : ℂ) * Complex.I)
  have hf_int : Integrable f
      (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S ω)) := by
    refine Integrable.of_bound ?_ 1 (.of_forall fun x ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const))).mul
          continuous_const)).aestronglyMeasurable
    · exact (Complex.norm_exp_ofReal_mul_I _).le
  rw [charFun_apply, Measure.integral_bind hκ_m.aemeasurable hf_int]
  have hinner_cf : ∀ ω : SingleWienerSpace,
      (∫ x, f x ∂multivariateGaussian 0 (S ω)) =
        Complex.exp (-((c * I ω : ℝ) : ℂ) / 2) := fun ω ↦ by
    have hcf := charFun_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 1)))
      (hS_psd ω) u
    rw [charFun_apply] at hcf
    have hdot : u.ofLp ⬝ᵥ Matrix.mulVec (S ω) u.ofLp = c * I ω := by
      simp [u, S, dotProduct, Matrix.mulVec]
    rw [hdot] at hcf
    simpa only [f, inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div] using hcf
  simp_rw [hinner_cf]
  let g_c : SingleWienerSpace → ℂ := fun ω ↦ Complex.exp (-((c * I ω : ℝ) : ℂ) / 2)
  have hg_m : Measurable g_c :=
    Complex.continuous_exp.measurable.comp
      (((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hI_m)).neg).div_const 2)
  have hg_eq_re : ∀ ω, g_c ω = ((-(1 / 2 : ℝ) * c * I ω : ℝ) : ℂ).exp := fun ω ↦ by
    dsimp only [g_c]
    congr 1
    push_cast
    ring
  have hg_int : Integrable g_c stdWienerInfinitePi := by
    refine Integrable.of_bound hg_m.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [hg_eq_re ω, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by
      have hnn := mul_nonneg hc_nn (hI_nn ω)
      linarith)
  have hre := integral_re hg_int
  simp only [RCLike.re_to_complex] at hre
  have hg_re_fn : (fun ω ↦ (g_c ω).re) = fun ω ↦ Real.exp (-(1 / 2 : ℝ) * c * I ω) := by
    ext ω
    rw [hg_eq_re ω, Complex.exp_ofReal_re]
  rw [← hre, hg_re_fn]

/-- **Counterexample to literal Proposition 4.4 with Eq. (2.2) (`kappa2Paper`)**:
for $\alpha = 1/4$, $T = 1$, $X_0 = 1$, $\sigma = \mathrm{id}$, $\sigma' \equiv 1$, and $t = 1$, the
forcing-plus-remainder term $\widetilde{A}^{n,1}_1 + \widetilde{C}^n_1$ fails to converge either in
distribution or stably to the Gaussian mixture scaled by `kappa2PaperSq (1 / 4)`. -/
theorem not_prop1_literal_kappa2Paper :
    ∃ (X : ℝ≥0 → SingleWienerSpace → ℝ) (X_n A_mod : ℕ → ℝ≥0 → SingleWienerSpace → ℝ),
      IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 id X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 id (X_n n)) ∧
      (∀ {n : ℕ}, 0 < n → IsStronglyPredictable singleWienerFiltration (A_mod n)) ∧
      (∀ {n : ℕ}, 0 < n → ∀ s ≤ 1,
        A_mod n s =ᵐ[stdWienerInfinitePi]
          tildeA isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) id X s) ∧
      let ts : Fin 1 → ℝ≥0 := fun _ ↦ 1
      let S_paper : SingleWienerSpace → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦
        Matrix.of fun i j ↦ kappa2PaperSq (1 / 4) *
          ∫ s in (0 : ℝ)..(min (ts i : ℝ) (ts j : ℝ)),
            ((ts i : ℝ) - s) ^ (1 / 4 : ℝ) * ((ts j : ℝ) - s) ^ (1 / 4 : ℝ) *
              ((fun _ : ℝ ↦ (1 : ℝ)) (X s.toNNReal ω) * id (X s.toNNReal ω)) ^ 2
      ∃ _ : IsProbabilityMeasure
          (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω)),
        (¬ TendstoInDistribution
            (fun n ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦
              tildeA1 isFilteredPreBrownianReal_singleGluedWiener (1 / 4) (fun _ ↦ 1) X
                (A_mod n) (ts i) ω +
              tildeC isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (fun _ ↦ 1)
                (X_n n) X (ts i) ω)
            atTop id (fun _ ↦ stdWienerInfinitePi)
            (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω))) ∧
        ¬ TendstoStablyKernel
            (fun n ω ↦ WithLp.toLp 2 fun i : Fin 1 ↦
              tildeA1 isFilteredPreBrownianReal_singleGluedWiener (1 / 4) (fun _ ↦ 1) X
                (A_mod n) (ts i) ω +
              tildeC isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) (fun _ ↦ 1)
                (X_n n) X (ts i) ω)
            atTop (fun ω ↦ multivariateGaussian 0 (S_paper ω))
            (singleWienerFiltration 1) stdWienerInfinitePi := by
  classical
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  obtain ⟨X, hX, _⟩ := exists_isVolterraSolution
    isFilteredPreBrownianReal_singleGluedWiener hc (α := 1 / 4) (by norm_num) (by norm_num) 1 1
    LipschitzWith.id
  have hex_Xn : ∀ n : ℕ, 0 < n → ∃ Y : ℝ≥0 → SingleWienerSpace → ℝ,
      IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 id Y := fun n hn ↦ by
    obtain ⟨Y, hY, _⟩ := exists_isEulerVolterraSolution
      isFilteredPreBrownianReal_singleGluedWiener hc hn (α := 1 / 4) (by norm_num) (by norm_num)
      1 1 LipschitzWith.id
    exact ⟨Y, hY⟩
  have hex_A : ∀ n : ℕ, 0 < n → ∃ A : ℝ≥0 → SingleWienerSpace → ℝ,
      IsStronglyPredictable singleWienerFiltration A ∧
      (∀ s ≤ 1, A s =ᵐ[stdWienerInfinitePi]
        tildeA isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) id X s) := fun n hn ↦ by
    obtain ⟨A, hAp, hAae, _⟩ := exists_stronglyPredictable_mod_tildeA
      isFilteredPreBrownianReal_singleGluedWiener hc hn (α := 1 / 4) (by norm_num) (by norm_num)
      LipschitzWith.id hX
    exact ⟨A, hAp, hAae⟩
  let X_n : ℕ → ℝ≥0 → SingleWienerSpace → ℝ := fun n ↦
    if hn : 0 < n then (hex_Xn n hn).choose else 0
  let A_mod : ℕ → ℝ≥0 → SingleWienerSpace → ℝ := fun n ↦
    if hn : 0 < n then (hex_A n hn).choose else 0
  have hXn_eq : ∀ {n : ℕ} (hn : 0 < n), X_n n = (hex_Xn n hn).choose := fun {n} hn ↦ by
    simp only [X_n, hn, ↓reduceDIte]
  have hA_eq : ∀ {n : ℕ} (hn : 0 < n), A_mod n = (hex_A n hn).choose := fun {n} hn ↦ by
    simp only [A_mod, hn, ↓reduceDIte]
  have hX_n : ∀ {n : ℕ}, 0 < n →
      IsEulerVolterraSolution singleWienerFiltration stdWienerInfinitePi
        isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) 1 1 id (X_n n) := fun {n} hn ↦ by
    rw [hXn_eq hn]; exact (hex_Xn n hn).choose_spec
  have hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable singleWienerFiltration (A_mod n) :=
    fun {n} hn ↦ by rw [hA_eq hn]; exact (hex_A n hn).choose_spec.1
  have hA_ae : ∀ {n : ℕ}, 0 < n → ∀ s ≤ 1,
      A_mod n s =ᵐ[stdWienerInfinitePi]
        tildeA isFilteredPreBrownianReal_singleGluedWiener n (1 / 4) id X s :=
    fun {n} hn ↦ by rw [hA_eq hn]; exact (hex_A n hn).choose_spec.2
  let ts : Fin 1 → ℝ≥0 := fun _ ↦ 1
  have h_stably := tendstoStablyKernel_vec_tildeA1_add_tildeC
    isFilteredPreBrownianReal_singleGluedWiener hc (α := 1 / 4) (by norm_num) (by norm_num) 1 1
    LipschitzWith.id hasDerivAt_id (H := 0) (β := 1) zero_lt_one le_rfl (fun _ _ ↦ by simp)
    hX_n hX hA_pred hA_ae (ts := ts) (fun _ ↦ le_rfl)
  obtain ⟨X_nat, hX_nat_raw, hX_ae, h_stably_true⟩ := h_stably
  have hX_nat : IsVolterraSolution singleWienerFiltration stdWienerInfinitePi
      isFilteredPreBrownianReal_singleGluedWiener (1 / 4) 1 1 id X_nat := hX_nat_raw
  have hker_simpl : ∀ (Z : ℝ≥0 → SingleWienerSpace → ℝ) (ω : SingleWienerSpace),
      (∫ s in (0 : ℝ)..(min (1 : ℝ) 1),
        ((1 : ℝ) - s) ^ (1 / 4 : ℝ) * ((1 : ℝ) - s) ^ (1 / 4 : ℝ) *
          ((fun _ : ℝ ↦ (1 : ℝ)) (Z s.toNNReal ω) * id (Z s.toNNReal ω)) ^ 2) =
        unitIntervalWeightedSqIntegral Z ω := fun Z ω ↦ by
    rw [min_self, unitIntervalWeightedSqIntegral, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hrp : (1 - s) ^ (1 / 4 : ℝ) * (1 - s) ^ (1 / 4 : ℝ) = (1 - s) ^ (1 / 2 : ℝ) := by
      rcases eq_or_lt_of_le hs1 with h0 | hpos
      · rw [← h0]; norm_num
      · rw [← Real.rpow_add hpos]; norm_num
    simp only [one_mul, id_eq, hrp]
  have hS_true_eq :
      (fun ω ↦ multivariateGaussian 0 (Matrix.of fun i j : Fin 1 ↦
        kappa2TrueSq (1 / 4) *
          ∫ s in (0 : ℝ)..(min (ts i : ℝ) (ts j : ℝ)),
            ((ts i : ℝ) - s) ^ (1 / 4 : ℝ) * ((ts j : ℝ) - s) ^ (1 / 4 : ℝ) *
              ((fun _ : ℝ ↦ (1 : ℝ)) (X_nat s.toNNReal ω) * id (X_nat s.toNNReal ω)) ^ 2)) =
      fun ω ↦ multivariateGaussian 0
        (Matrix.of fun _ _ : Fin 1 ↦ kappa2TrueSq (1 / 4) * unitIntervalWeightedSqIntegral X_nat ω)
          := by
    ext ω
    congr 2
    ext i j
    simp only [Matrix.of_apply, ts, NNReal.coe_one, hker_simpl X_nat ω]
  let S_paper : SingleWienerSpace → Matrix (Fin 1) (Fin 1) ℝ := fun ω ↦
    Matrix.of fun i j ↦ kappa2PaperSq (1 / 4) *
      ∫ s in (0 : ℝ)..(min (ts i : ℝ) (ts j : ℝ)),
        ((ts i : ℝ) - s) ^ (1 / 4 : ℝ) * ((ts j : ℝ) - s) ^ (1 / 4 : ℝ) *
          ((fun _ : ℝ ↦ (1 : ℝ)) (X s.toNNReal ω) * id (X s.toNNReal ω)) ^ 2
  have hS_paper_pt : ∀ ω, S_paper ω = Matrix.of fun _ _ : Fin 1 ↦
      kappa2PaperSq (1 / 4) * unitIntervalWeightedSqIntegral X ω := fun ω ↦ by
    ext i j
    simp only [S_paper, Matrix.of_apply, ts, NNReal.coe_one, hker_simpl X ω]
  have hbind_paper :
      (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω)) =
      stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0
        (Matrix.of fun _ _ : Fin 1 ↦
          kappa2PaperSq (1 / 4) * unitIntervalWeightedSqIntegral X ω) := by
    congr 1; ext ω; rw [hS_paper_pt ω]
  have hk_true_pos : 0 < kappa2TrueSq (1 / 4) := kappa2TrueSq_pos (by norm_num)
  have hk_lt : kappa2TrueSq (1 / 4) < kappa2PaperSq (1 / 4) :=
    kappa2TrueSq_lt_kappa2PaperSq (by norm_num) (by norm_num)
  have hk_paper_nn : 0 ≤ kappa2PaperSq (1 / 4) := (hk_true_pos.trans hk_lt).le
  obtain ⟨hprob_true, hcf_true⟩ := charFun_bind_oneByOneGaussian_re (kappa2TrueSq (1 / 4))
    hk_true_pos.le (unitIntervalWeightedSqIntegral X_nat)
    (unitIntervalWeightedSqIntegral_nonneg X_nat)
    (measurable_unitIntervalWeightedSqIntegral hX_nat.stronglyPredictable)
  obtain ⟨hprob_paper, hcf_paper⟩ := charFun_bind_oneByOneGaussian_re (kappa2PaperSq (1 / 4))
    hk_paper_nn (unitIntervalWeightedSqIntegral X)
    (unitIntervalWeightedSqIntegral_nonneg X)
    (measurable_unitIntervalWeightedSqIntegral hX.stronglyPredictable)
  have hprob_paper' : IsProbabilityMeasure
      (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω)) := by
    rw [hbind_paper]; exact hprob_paper
  have hbind_ne :
      (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0
        (Matrix.of fun _ _ : Fin 1 ↦
          kappa2TrueSq (1 / 4) * unitIntervalWeightedSqIntegral X_nat ω)) ≠
      (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω)) := by
    intro h_eq
    have hcf_eq :
        (charFun (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0
          (Matrix.of fun _ _ : Fin 1 ↦
            kappa2TrueSq (1 / 4) * unitIntervalWeightedSqIntegral X_nat ω))
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).re =
        (charFun (stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω))
          (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))).re := by
      rw [h_eq]
    rw [hbind_paper, hcf_true, hcf_paper] at hcf_eq
    have hI_ae := unitIntervalWeightedSqIntegral_ae_eq hX.stronglyPredictable
      hX_nat.stronglyPredictable hX_ae
    have hcongr_rhs :
        ∫ ω, Real.exp (-(1 / 2 : ℝ) * kappa2PaperSq (1 / 4) *
            unitIntervalWeightedSqIntegral X ω) ∂stdWienerInfinitePi =
          ∫ ω, Real.exp (-(1 / 2 : ℝ) * kappa2PaperSq (1 / 4) *
            unitIntervalWeightedSqIntegral X_nat ω) ∂stdWienerInfinitePi := by
      refine integral_congr_ae ?_
      filter_upwards [hI_ae] with ω hω
      rw [hω]
    rw [hcongr_rhs] at hcf_eq
    let f : SingleWienerSpace → ℝ := fun ω ↦
      Real.exp (-(1 / 2 : ℝ) * kappa2PaperSq (1 / 4) * unitIntervalWeightedSqIntegral X_nat ω)
    let g : SingleWienerSpace → ℝ := fun ω ↦
      Real.exp (-(1 / 2 : ℝ) * kappa2TrueSq (1 / 4) * unitIntervalWeightedSqIntegral X_nat ω)
    have hf_le_g : ∀ ω, f ω ≤ g ω := fun ω ↦ by
      dsimp only [f, g]
      refine Real.exp_le_exp.mpr ?_
      have hI_nn := unitIntervalWeightedSqIntegral_nonneg X_nat ω
      nlinarith [hk_lt, hI_nn]
    have hm_I := measurable_unitIntervalWeightedSqIntegral hX_nat.stronglyPredictable
    have hf_int : Integrable f stdWienerInfinitePi := by
      refine Integrable.of_bound
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul hm_I)).aestronglyMeasurable) 1 (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [hk_paper_nn, unitIntervalWeightedSqIntegral_nonneg X_nat ω])
    have hg_int : Integrable g stdWienerInfinitePi := by
      refine Integrable.of_bound
        ((Real.continuous_exp.measurable.comp
          (measurable_const.mul hm_I)).aestronglyMeasurable) 1 (.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr
        (by nlinarith [hk_true_pos, unitIntervalWeightedSqIntegral_nonneg X_nat ω])
    have hfg_ae : f =ᵐ[stdWienerInfinitePi] g :=
      (integral_eq_iff_of_ae_le hf_int hg_int (.of_forall hf_le_g)).mp hcf_eq.symm
    have hI_zero : unitIntervalWeightedSqIntegral X_nat =ᵐ[stdWienerInfinitePi] 0 := by
      filter_upwards [hfg_ae] with ω hω
      dsimp only [f, g] at hω
      have hexp := Real.exp_eq_exp.mp hω
      have hdiff : (kappa2PaperSq (1 / 4) - kappa2TrueSq (1 / 4)) *
          unitIntervalWeightedSqIntegral X_nat ω = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hk_lt.ne')
    have hint_zero : ∫ ω, unitIntervalWeightedSqIntegral X_nat ω ∂stdWienerInfinitePi = 0 :=
      (integral_congr_ae hI_zero).trans (integral_zero _ _)
    obtain ⟨_, hint_pos⟩ := integrable_and_pos_integral_weightedSqIntegral_of_id hX_nat
    linarith
  rw [hS_true_eq] at h_stably_true
  obtain ⟨hprob_true', ht_true⟩ := h_stably_true.tendsto_probabilityMeasure
  refine ⟨X, X_n, A_mod, hX, hX_n, hA_pred, hA_ae, hprob_paper', ?_, ?_⟩
  · intro htd
    have hlim : (⟨(stdWienerInfinitePi.bind fun ω ↦ multivariateGaussian 0 (S_paper ω)).map id,
          inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) =
        (stdWienerInfinitePi.bind
          fun ω ↦ multivariateGaussian 0 (S_paper ω)).toProbabilityMeasure :=
      ProbabilityMeasure.toMeasure_injective (by simp)
    have hpm_eq := tendsto_nhds_unique ht_true (hlim ▸ htd.tendsto)
    exact hbind_ne (congrArg ProbabilityMeasure.toMeasure hpm_eq)
  · intro hst
    obtain ⟨_, ht_paper⟩ := hst.tendsto_probabilityMeasure
    exact hbind_ne (congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique ht_true ht_paper))

/-! ### 3. Joint standing-hypothesis non-vacuity witness on `MultiWienerSpace (Fin 2)` -/

/-- Full-filtration independence of the two coordinate Brownian motions `multiWienerCoord 0` and
`multiWienerCoord 1` on `MultiWienerSpace (Fin 2)`. -/
theorem indep_natural_multiWienerCoord_zero_one
    {hW_sm : ∀ t, StronglyMeasurable (multiWienerCoord (0 : Fin 2) t)}
    {hB_sm : ∀ t, StronglyMeasurable (multiWienerCoord (1 : Fin 2) t)} :
    Indep (⨆ s, Filtration.natural (multiWienerCoord (0 : Fin 2)) hW_sm s)
      (⨆ s, Filtration.natural (multiWienerCoord (1 : Fin 2)) hB_sm s)
      (multiWienerMeasure (Fin 2)) := by
  classical
  let m₁ : Fin 2 → MeasurableSpace SingleWienerSpace := fun k ↦ if k = 0 then inferInstance else ⊥
  let m₂ : Fin 2 → MeasurableSpace SingleWienerSpace := fun k ↦ if k = 1 then inferInstance else ⊥
  have hmaster := indep_iSup_comap_multiWienerMeasure (κ := Fin 2) m₁ m₂
    (fun k ↦ by dsimp only [m₁]; split_ifs <;> [exact le_rfl; exact bot_le])
    (fun k ↦ by dsimp only [m₂]; split_ifs <;> [exact le_rfl; exact bot_le])
    (fun k ↦ by
      fin_cases k
      · simp only [m₁, m₂, ↓reduceIte, Fin.zero_eta, zero_ne_one]
        exact indep_bot_right _
      · simp only [m₁, m₂, ↓reduceIte, Fin.mk_one, one_ne_zero]
        exact indep_bot_left _)
  have hle₁ : (⨆ s, Filtration.natural (multiWienerCoord (0 : Fin 2)) hW_sm s) ≤
      ⨆ k : Fin 2, (m₁ k).comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω k) := by
    refine iSup_le fun s ↦ ?_
    refine iSup₂_le fun t _ ↦ ?_
    have hcomp : multiWienerCoord (0 : Fin 2) t =
        (gluedWienerProcess t) ∘ (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0) := rfl
    have hle0 : MeasurableSpace.comap (multiWienerCoord (0 : Fin 2) t) inferInstance ≤
        (m₁ 0).comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0) := by
      rw [hcomp, ← MeasurableSpace.comap_comp]
      simpa only [m₁, ↓reduceIte] using
        MeasurableSpace.comap_mono (measurable_gluedWienerProcess t).comap_le
    exact hle0.trans
      (le_iSup (fun k : Fin 2 ↦ (m₁ k).comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω k)) 0)
  have hle₂ : (⨆ s, Filtration.natural (multiWienerCoord (1 : Fin 2)) hB_sm s) ≤
      ⨆ k : Fin 2, (m₂ k).comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω k) := by
    refine iSup_le fun s ↦ ?_
    refine iSup₂_le fun t _ ↦ ?_
    have hcomp : multiWienerCoord (1 : Fin 2) t =
        (gluedWienerProcess t) ∘ (fun ω : MultiWienerSpace (Fin 2) ↦ ω 1) := rfl
    have hle1 : MeasurableSpace.comap (multiWienerCoord (1 : Fin 2) t) inferInstance ≤
        (m₂ 1).comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω 1) := by
      rw [hcomp, ← MeasurableSpace.comap_comp]
      simpa only [m₂, ↓reduceIte] using
        MeasurableSpace.comap_mono (measurable_gluedWienerProcess t).comap_le
    exact hle1.trans
      (le_iSup (fun k : Fin 2 ↦ (m₂ k).comap (fun ω : MultiWienerSpace (Fin 2) ↦ ω k)) 1)
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hmaster hle₂) hle₁

/-- Unconditional standing-hypothesis non-vacuity witness on canonical product Wiener space
`MultiWienerSpace (Fin 2)` with $\alpha = 1/4$, $T = 1$, $X_0 = 1$, $\sigma = \mathrm{id}$,
$\sigma' \equiv 1$, and limiting parameter $\kappa_{2,\mathrm{true}}(1/4) > 0$, simultaneously
verifying continuous independent Brownian drivers, Lipschitz and Hölder regularity, existence of
all finite-$n$ and limiting Volterra solutions, and strict non-degeneracy
`0 < ∫ ω, Y_inf t₀ ω ^ 2 ∂P` at some $t_0 \in (0, 1]$. -/
theorem standing_hypotheses_nonvacuity_witness :
    let 𝒢 := multiWienerFiltration (Fin 2)
    let P := multiWienerMeasure (Fin 2)
    let W := multiWienerCoord (0 : Fin 2)
    let B := multiWienerCoord (1 : Fin 2)
    IsFilteredPreBrownianReal 𝒢 W P ∧
    IsFilteredPreBrownianReal 𝒢 B P ∧
    (∀ ω, Continuous (fun t ↦ W t ω)) ∧
    (∀ ω, Continuous (fun t ↦ B t ω)) ∧
    (∀ (hW_sm : ∀ t, StronglyMeasurable (W t)) (hB_sm : ∀ t, StronglyMeasurable (B t)),
      Indep (⨆ s, Filtration.natural W hW_sm s) (⨆ s, Filtration.natural B hB_sm s) P) ∧
    LipschitzWith (1 : ℝ≥0) (id : ℝ → ℝ) ∧
    (∀ x : ℝ, HasDerivAt (id : ℝ → ℝ) ((fun _ : ℝ ↦ (1 : ℝ)) x) x) ∧
    (∀ x y : ℝ, |(fun _ : ℝ ↦ (1 : ℝ)) x - (fun _ : ℝ ↦ (1 : ℝ)) y| ≤
      (0 : ℝ) * |x - y| ^ (1 : ℝ)) ∧
    ∃ (X : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
      (X_n tildeY A_mod : ℕ → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ)
      (Y_inf : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ),
      IsVolterraSolution 𝒢 P (isFilteredPreBrownianReal_multiWienerCoord 0) (1 / 4) 1 1 id X ∧
      (∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P
        (isFilteredPreBrownianReal_multiWienerCoord 0) n (1 / 4) 1 1 id (X_n n)) ∧
      (∀ {n : ℕ}, 0 < n → IsReformedErrorSolution 𝒢 P
        (isFilteredPreBrownianReal_multiWienerCoord 0) n (1 / 4) 1 id (fun _ ↦ 1) (X_n n) X
          (tildeY n)) ∧
      (∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n) ∧
        ∀ t ≤ 1, A_mod n t =ᵐ[P]
          tildeA (isFilteredPreBrownianReal_multiWienerCoord 0) n (1 / 4) id X t) ∧
      IsLimitErrorSolution 𝒢 P (isFilteredPreBrownianReal_multiWienerCoord 0)
        (isFilteredPreBrownianReal_multiWienerCoord 1) (kappa2True (1 / 4)) (1 / 4) 1 id
        (fun _ ↦ 1) X Y_inf ∧
      Nontrivial (MultiWienerSpace (Fin 2)) ∧
      (∃ t₀ : ℝ≥0, 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < ∫ ω, Y_inf t₀ ω ^ 2 ∂P) := by
  classical
  let 𝒢 := multiWienerFiltration (Fin 2)
  let P := multiWienerMeasure (Fin 2)
  let W := multiWienerCoord (0 : Fin 2)
  let B := multiWienerCoord (1 : Fin 2)
  have hW : IsFilteredPreBrownianReal 𝒢 W P := isFilteredPreBrownianReal_multiWienerCoord 0
  have hB : IsFilteredPreBrownianReal 𝒢 B P := isFilteredPreBrownianReal_multiWienerCoord 1
  have hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) := .of_forall (continuous_multiWienerCoord 0)
  have hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := .of_forall (continuous_multiWienerCoord 1)
  obtain ⟨X, hX, _⟩ := exists_isVolterraSolution hW hcW (α := 1 / 4) (by norm_num) (by norm_num)
    1 1 LipschitzWith.id
  have hex_Xn : ∀ n : ℕ, 0 < n → ∃ Y : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ,
      IsEulerVolterraSolution 𝒢 P hW n (1 / 4) 1 1 id Y := fun n hn ↦ by
    obtain ⟨Y, hY, _⟩ := exists_isEulerVolterraSolution hW hcW hn (α := 1 / 4) (by norm_num)
      (by norm_num) 1 1 LipschitzWith.id
    exact ⟨Y, hY⟩
  let X_n : ℕ → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun n ↦
    if hn : 0 < n then (hex_Xn n hn).choose else 0
  have hXn_eq : ∀ {n : ℕ} (hn : 0 < n), X_n n = (hex_Xn n hn).choose := fun {n} hn ↦ by
    simp only [X_n, hn, ↓reduceDIte]
  have hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution 𝒢 P hW n (1 / 4) 1 1 id (X_n n) :=
    fun {n} hn ↦ by rw [hXn_eq hn]; exact (hex_Xn n hn).choose_spec
  have hex_tY : ∀ n : ℕ, 0 < n → ∃ Y : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ,
      IsReformedErrorSolution 𝒢 P hW n (1 / 4) 1 id (fun _ ↦ 1) (X_n n) X Y := fun n hn ↦ by
    obtain ⟨Y, hY, _⟩ := exists_isReformedErrorSolution hW hcW hn (α := 1 / 4) (by norm_num)
      (by norm_num) LipschitzWith.id hasDerivAt_id (hX_n hn) hX
    exact ⟨Y, hY⟩
  let tildeY : ℕ → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun n ↦
    if hn : 0 < n then (hex_tY n hn).choose else 0
  have htY_eq : ∀ {n : ℕ} (hn : 0 < n), tildeY n = (hex_tY n hn).choose := fun {n} hn ↦ by
    simp only [tildeY, hn, ↓reduceDIte]
  have htildeY : ∀ {n : ℕ}, 0 < n →
      IsReformedErrorSolution 𝒢 P hW n (1 / 4) 1 id (fun _ ↦ 1) (X_n n) X (tildeY n) :=
    fun {n} hn ↦ by rw [htY_eq hn]; exact (hex_tY n hn).choose_spec
  have hex_A : ∀ n : ℕ, 0 < n → ∃ A : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ,
      IsStronglyPredictable 𝒢 A ∧ ∀ t ≤ 1, A t =ᵐ[P] tildeA hW n (1 / 4) id X t :=
    fun n hn ↦ by
      obtain ⟨A, hAp, hAae, _⟩ := exists_stronglyPredictable_mod_tildeA hW hcW hn (α := 1 / 4)
        (by norm_num) (by norm_num) LipschitzWith.id hX
      exact ⟨A, hAp, hAae⟩
  let A_mod : ℕ → ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun n ↦
    if hn : 0 < n then (hex_A n hn).choose else 0
  have hA_eq : ∀ {n : ℕ} (hn : 0 < n), A_mod n = (hex_A n hn).choose := fun {n} hn ↦ by
    simp only [A_mod, hn, ↓reduceDIte]
  have hA_mod : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable 𝒢 (A_mod n) ∧
      ∀ t ≤ 1, A_mod n t =ᵐ[P] tildeA hW n (1 / 4) id X t := fun {n} hn ↦ by
    rw [hA_eq hn]; exact (hex_A n hn).choose_spec
  obtain ⟨Y_one, hY_one, _⟩ := exists_isLimitErrorSolution hW hcW hB hcB 1 (α := 1 / 4)
    (by norm_num) (by norm_num) LipschitzWith.id hasDerivAt_id hX
  let Y_inf : ℝ≥0 → MultiWienerSpace (Fin 2) → ℝ := fun t ω ↦ kappa2True (1 / 4) * Y_one t ω
  have hY_inf : IsLimitErrorSolution 𝒢 P hW hB (kappa2True (1 / 4)) (1 / 4) 1 id (fun _ ↦ 1)
      X Y_inf :=
    isLimitErrorSolution_const_mul hW hcW hB (kappa2True (1 / 4)) (by norm_num) LipschitzWith.id
      hasDerivAt_id hX.stronglyPredictable hY_one
  obtain ⟨t₀, ht₀_pos, ht₀_le, ht₀_int⟩ := exists_pos_time_integral_sq_limitErrorSolution_pos_of_id
    hW hcW hB hcB (α := 1 / 4) (by norm_num) (by norm_num) zero_lt_one hX hY_one
  have hk₂_pos : 0 < kappa2True (1 / 4) := kappa2True_pos (by norm_num)
  have ht₀_inf_pos : 0 < ∫ ω, Y_inf t₀ ω ^ 2 ∂P := by
    have hfn : (fun ω ↦ Y_inf t₀ ω ^ 2) = fun ω ↦ (kappa2True (1 / 4)) ^ 2 * Y_one t₀ ω ^ 2 := by
      ext ω
      dsimp only [Y_inf]
      ring
    rw [hfn, integral_const_mul]
    exact mul_pos (sq_pos_of_pos hk₂_pos) ht₀_int
  refine ⟨hW, hB, continuous_multiWienerCoord 0, continuous_multiWienerCoord 1,
    fun hW_sm hB_sm ↦ indep_natural_multiWienerCoord_zero_one (hW_sm := hW_sm) (hB_sm := hB_sm),
    LipschitzWith.id, hasDerivAt_id, fun _ _ ↦ by simp,
    X, X_n, tildeY, A_mod, Y_inf, hX, hX_n, htildeY, hA_mod, hY_inf,
    inferInstance, ⟨t₀, ht₀_pos, ht₀_le, ht₀_inf_pos⟩⟩

end

end

end Papers.arxiv_2203_02460
