module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2203_14515.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Counterexamples and Non-Vacuity Witnesses for Coupled ODE-MDE Systems

Counterexamples to literal Section 3 claims of Gong–Piccoli (`arXiv:2203.14515`) and non-vacuity
witnesses for `ODEMDEAssumptions`, `DiracGerm`, and `IsCompatibleWithDiracGerm`.

## Source correspondence

Addresses Theorem 3.4 (`th:ODE-MDE`), Lemmas 3.6–3.7, Definition 3.9
(`def: Compatinility_semigroup`), and Lemma 3.10 (`lem: uniqueness`) in
`7_MDECOV_final_version.tex`. All proofs use standard Lean axioms.
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

public section
noncomputable section

/-! ### 0. Shared one-dimensional models and helpers -/

private abbrev e0 : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
private lemma e0_apply : e0 (0 : Fin 1) = 1 := by simp [e0]
private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0]
private lemma norm_euc1 (x : Euc 1) : ‖x‖ = |x 0| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
private lemma ac_const {E : Type*} [PseudoMetricSpace E] (c : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzOnWith.of_dist_le_mul (K := 0) fun _ _ _ _ ↦ by simp).absolutelyContinuousOnInterval
private lemma ac_line (x₀ v : Euc 1) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ x₀ + t • v) a b :=
  (LipschitzOnWith.of_dist_le_mul (K := ‖v‖₊) fun t₁ _ t₂ _ ↦ by
    simp [dist_eq_norm, ← sub_smul, norm_smul, mul_comm]).absolutelyContinuousOnInterval

private def constVelPVF (v : Euc 1) (μ : Measure (Euc 1)) : Measure (TangentEuc 1) :=
  μ.map (fun y ↦ (y, v))
/-- Zero-velocity probability vector field `V₀[μ] = (y ↦ (y, 0))_# μ` on `ℝ^1`. -/
def zeroVelPVF (μ : Measure (Euc 1)) : Measure (TangentEuc 1) := constVelPVF 0 μ
theorem zeroVelPVF_def (μ : Measure (Euc 1)) :
    zeroVelPVF μ = μ.map (fun y ↦ (y, (0 : Euc 1))) := by rfl
/-- Zero ODE vector field on `ℝ^1`. -/
def zeroField (_ : Euc 1) (_ : Measure (Euc 1)) : Euc 1 := 0
@[simp] theorem zeroField_apply (x : Euc 1) (μ : Measure (Euc 1)) : zeroField x μ = 0 := by rfl
/-- Constant unit ODE vector field `g(x, μ) = e₀` on `ℝ^1`. -/
def unitField (_ : Euc 1) (_ : Measure (Euc 1)) : Euc 1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
@[simp] theorem unitField_apply (x : Euc 1) (μ : Measure (Euc 1)) :
    unitField x μ = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl
/-- Zero measure source term `s[μ, x] = 0` on `ℝ^1`. -/
def zeroSource (_ : Measure (Euc 1)) (_ : Euc 1) : Measure (Euc 1) := 0
@[simp] theorem zeroSource_apply (μ : Measure (Euc 1)) (x : Euc 1) : zeroSource μ x = 0 := by rfl

private lemma constVelPVF_fst (v : Euc 1) (μ : Measure (Euc 1)) : (constVelPVF v μ).fst = μ := by
  rw [constVelPVF, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]
  exact Measure.map_id
private lemma constVelPVF_support_subset (v : Euc 1) (μ : Measure (Euc 1)) :
    (constVelPVF v μ).support ⊆ (fun y ↦ (y, v)) '' μ.support := fun p hp ↦ by
  have hp2 : p.2 = v := by_contra fun hne ↦ ((Measure.mem_support_iff_forall p).mp hp _
    ((isOpen_ne.preimage continuous_snd).mem_nhds hne)).ne' (by
      rw [constVelPVF, Measure.map_apply (by fun_prop)
        (isOpen_ne.preimage continuous_snd).measurableSet]; simp)
  refine ⟨p.1, (Measure.mem_support_iff_forall _).mpr fun U hU ↦ ?_, Prod.ext rfl hp2.symm⟩
  obtain ⟨V, hVU, hVopen, hp1V⟩ := mem_nhds_iff.mp hU
  have hpos := (Measure.mem_support_iff_forall p).mp hp _
    ((hVopen.preimage continuous_fst).mem_nhds hp1V)
  rw [constVelPVF, Measure.map_apply (by fun_prop)
    (hVopen.measurableSet.preimage measurable_fst)] at hpos
  exact lt_of_lt_of_le hpos (measure_mono hVU)
private lemma constVelPVF_isPVF (v : Euc 1) : IsPVF (constVelPVF v) :=
  isPVF_iff.mpr fun μ hμ ↦ have := hμ.isFiniteMeasure
    ⟨isCompactFiniteMeasure_iff.mpr
      ⟨by rw [constVelPVF]; exact Measure.isFiniteMeasure_map μ _,
        (hμ.isCompact_support.image (by fun_prop)).of_isClosed_subset
          Measure.isClosed_support (constVelPVF_support_subset v μ)⟩, constVelPVF_fst v μ⟩
private lemma constVelPVF_isSupportSublinear (v : Euc 1) : IsSupportSublinear (constVelPVF v) :=
  isSupportSublinear_iff.mpr ⟨‖v‖ + 1, by positivity, fun μ _ R hR _ p hp ↦ by
    obtain ⟨_, _, rfl⟩ := constVelPVF_support_subset v μ hp; nlinarith [norm_nonneg v]⟩
private lemma velocityGWassOp_constVelPVF (v : Euc 1) {μ ν : Measure (Euc 1)}
    (hμ : IsCompactFiniteMeasure μ) (hν : IsCompactFiniteMeasure ν) :
    velocityGWassOp (constVelPVF v μ) (constVelPVF v ν) = 0 := by
  have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
  obtain ⟨μ', ν', hmin⟩ := exists_isGWassMinimizer μ ν
  obtain ⟨hμ'le, hν'le, hmass, _⟩ := isGWassMinimizer_iff.mp hmin
  have : IsFiniteMeasure μ' := isFiniteMeasure_of_le μ hμ'le
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    one_ne_zero ENNReal.one_ne_top μ' ν' (TauCeti.exists_isCoupling_iff.mpr hmass)
  have hopt : TauCeti.IsOptimalCoupling (fun z : Euc 1 × Euc 1 ↦ edist z.1 z.2) π μ' ν' := by
    have hiff := TauCeti.isOptimalCoupling_edist_rpow_iff (X := Euc 1)
      continuous_edist.measurable one_ne_zero ENNReal.one_ne_top (π := π) (μ := μ') (ν := ν')
    simp only [ENNReal.toReal_one, ENNReal.rpow_one] at hiff; exact hiff.mpr ⟨hπ, hπ_opt⟩
  let φ : Euc 1 → TangentEuc 1 := fun y ↦ (y, v)
  have hφ : Measurable φ := by fun_prop
  have hproj : (π.map (Prod.map φ φ)).map projBasePair = π := by
    rw [Measure.map_map measurable_projBasePair (hφ.prodMap hφ),
      show projBasePair ∘ Prod.map φ φ = id by ext ⟨x, y⟩ <;> simp [φ, projBasePair_apply],
      Measure.map_id]
  exact le_antisymm ((velocityGWassOp_le (V₁' := constVelPVF v μ') (V₂' := constVelPVF v ν')
    (show constVelPVF v μ' ≤ constVelPVF v μ from Measure.map_mono hμ'le hφ)
    (show constVelPVF v ν' ≤ constVelPVF v ν from Measure.map_mono hν'le hφ)
    (by simpa [constVelPVF, φ] using hπ.map hφ hφ)
    (by simp only [constVelPVF_fst]; exact hmin)
    (by simp only [constVelPVF_fst]; rw [hproj]; exact hopt)).trans
    (by rw [lintegral_map (by fun_prop) (hφ.prodMap hφ)]; simp [φ])) bot_le
private lemma integrable_and_integral_fderiv_zeroVelPVF (f : Euc 1 → ℝ) (μ : Measure (Euc 1)) :
    Integrable (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) (zeroVelPVF μ) ∧
      ∫ p, fderiv ℝ f p.1 p.2 ∂(zeroVelPVF μ) = 0 := by
  have hae : (fun p : TangentEuc 1 ↦ fderiv ℝ f p.1 p.2) =ᵐ[zeroVelPVF μ] fun _ ↦ (0 : ℝ) := by
    have h0 : ∀ᵐ p ∂(zeroVelPVF μ), p.2 = 0 := by
      have ho : IsOpen {p : TangentEuc 1 | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
      rw [ae_iff, zeroVelPVF_def, Measure.map_apply (by fun_prop) ho.measurableSet]; simp
    filter_upwards [h0] with p hp; simp [hp]
  exact ⟨(integrable_zero _ _ _).congr hae.symm, by simpa using integral_congr_ae hae⟩
private lemma support_smul_dirac_subset (c : ℝ≥0∞) (x₀ : Euc 1) :
    (c • Measure.dirac x₀).support ⊆ {x₀} := fun y hy ↦ by_contra fun hne ↦
  ((Measure.mem_support_iff_forall y).mp hy _
    (isClosed_singleton.isOpen_compl.mem_nhds hne)).ne'
    (by simp [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet])
private lemma isFinite_ofReal_smul_dirac (r : ℝ) (x : Euc 1) :
    IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac x) :=
  (isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac x)
    ENNReal.ofReal_ne_top).isFiniteMeasure
private lemma gWassDist_ofReal_smul_dirac (x : Euc 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gWassDist (ENNReal.ofReal a • Measure.dirac x) (ENNReal.ofReal b • Measure.dirac x) =
      |a - b| := by
  let δ : ℝ → Measure (Euc 1) := fun r ↦ ENNReal.ofReal r • Measure.dirac x
  have : ∀ r, IsFiniteMeasure (δ r) := fun r ↦ isFinite_ofReal_smul_dirac r x
  have hge : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → gWassDist (δ u) (δ v) ≤ v - u := fun {u v} hu huv ↦ by
    have hsplit : δ v = δ u + δ (v - u) := by
      dsimp only [δ]; rw [← add_smul, ← ENNReal.ofReal_add hu (sub_nonneg.mpr huv), add_sub_cancel]
    calc gWassDist (δ u) (δ v) = gWassDist (δ u + 0) (δ u + δ (v - u)) := by rw [add_zero, hsplit]
      _ ≤ gWassDist (δ u) (δ u) + gWassDist 0 (δ (v - u)) := gWassDist_add_le _ _ _ _
      _ = v - u := by rw [gWassDist_self, zero_add, gWassDist_zero_left]
                      simp [δ, Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  refine le_antisymm ?_ (by
    simpa [δ, Measure.real, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] using
      abs_measureReal_sub_le_gWassDist (δ a) (δ b))
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]; exact hge ha hab
  · rw [gWassDist_comm continuous_edist.measurable, abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hge hb hba
private lemma gWassDist_add_ofReal_smul_dirac_le (μ ν : Measure (Euc 1))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (x : Euc 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    gWassDist (μ + ENNReal.ofReal a • Measure.dirac x)
        (ν + ENNReal.ofReal b • Measure.dirac x) ≤ gWassDist μ ν + |a - b| := by
  have := isFinite_ofReal_smul_dirac a x; have := isFinite_ofReal_smul_dirac b x
  exact (gWassDist_add_le _ _ _ _).trans_eq (by rw [gWassDist_ofReal_smul_dirac x ha hb])
private lemma isRationalDiscreteMeasure_isCompactFinite {n : ℕ} {μ : Measure (Euc n)}
    (hμ : IsRationalDiscreteMeasure μ) : IsCompactFiniteMeasure μ := by
  obtain ⟨_, _, _, _, rfl⟩ := isRationalDiscreteMeasure_iff.mp hμ
  exact isCompactFiniteMeasure_finset_sum Finset.univ fun _ _ ↦
    isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac _) ENNReal.ofReal_ne_top
private lemma constDrift_isLipschitzSemigroupLiteral (v : Euc 1) (T : ℝ) :
    IsLipschitzSemigroupLiteral (fun _ _ ↦ v) zeroVelPVF zeroSource T
      (fun t x μ ↦ (x + t • v, μ)) := by
  rw [isLipschitzSemigroupLiteral_iff, isLipschitzSemigroupWith_iff]
  refine ⟨fun _ _ _ ↦ by simp, fun _ _ _ t₁ _ t₂ _ _ ↦ by
      simp [add_assoc, ← add_smul, add_comm t₂ t₁],
    fun x₀ μ₀ hμ₀ ↦ isODEMDESolution_iff.mpr ⟨ac_line x₀ v 0 T, fun _ _ ↦ by simp, rfl,
      ⟨μ₀.real univ + 1, by linarith [measureReal_nonneg (μ := μ₀) (s := univ)],
        fun _ _ ↦ ⟨hμ₀, by simp⟩⟩,
      fun f _ _ ↦ ⟨Eventually.of_forall fun _ ↦ (integrable_and_integral_fderiv_zeroVelPVF f μ₀).1,
        by simp, ac_const (∫ y, f y ∂μ₀) 0 T, Eventually.of_forall fun t ↦ by
          simpa [(integrable_and_integral_fderiv_zeroVelPVF f μ₀).2] using
            hasDerivAt_const t (∫ y, f y ∂μ₀)⟩⟩,
    fun R hR M hM ↦ ⟨M + (max T 0 + 1) * ‖v‖ + 1, by positivity,
      fun x y μ ν hμ hν hx _ hμR _ _ t₁ ht₁ t₂ _ ↦ by
        have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
        set C := M + (max T 0 + 1) * ‖v‖ + 1
        have hexp : 1 ≤ Real.exp (C * t₁) :=
          Real.one_le_exp (by nlinarith [ht₁.1, show 0 < C by positivity])
        refine ⟨(norm_add_le x (t₁ • v)).trans (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₁.1]
            nlinarith [ht₁.2, le_max_left T 0, norm_nonneg v]),
          hμR.trans (Metric.ball_subset_ball (by nlinarith)),
          by simp only [add_sub_add_right_eq_sub]
             nlinarith [norm_nonneg (x - y), gWassDist_nonneg μ ν],
          by simp only [add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
               gWassDist_self, add_zero]
             nlinarith [show ‖v‖ ≤ C by nlinarith [le_max_right T 0, norm_nonneg v],
               abs_nonneg (t₁ - t₂)]⟩⟩⟩

/-! ### 1. Counterexample 1: Finite-time blow-up under local `(OM:Lip-g)` -/

/-- Superlinear quadratic ODE vector field `g(x, μ) = x₀² e₀` on `ℝ^1`. -/
def gBlowup (x : Euc 1) (_ : Measure (Euc 1)) : Euc 1 :=
  (x 0) ^ 2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
theorem gBlowup_def (x : Euc 1) (μ : Measure (Euc 1)) :
    gBlowup x μ = (x 0) ^ 2 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by rfl

/-- `(gBlowup, zeroVelPVF, zeroSource)` satisfies `ODEMDEAssumptionsLiteral`. -/
theorem blowup_satisfies_literal_assumptions :
    ODEMDEAssumptionsLiteral gBlowup zeroVelPVF zeroSource where
  isPVF := constVelPVF_isPVF 0
  sublinear_V := constVelPVF_isSupportSublinear 0
  lip_g := fun R hR ↦ ⟨2 * R, by positivity, fun x y μ ν _ _ hx hy _ _ ↦ by
    rw [norm_euc1] at hx hy
    rw [gBlowup_def, gBlowup_def, ← sub_smul, norm_smul, norm_e0, mul_one, Real.norm_eq_abs,
      sq_sub_sq, abs_mul, show |x 0 - y 0| = ‖x - y‖ by rw [norm_euc1]; rfl]
    exact (mul_le_mul_of_nonneg_right (by linarith [abs_add_le (x 0) (y 0)])
      (norm_nonneg (x - y))).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (gWassDist_nonneg μ ν)) (by positivity))⟩
  lip_V := fun _ _ ↦ ⟨1, zero_lt_one, fun μ ν hμ hν _ _ ↦ by
    rw [zeroVelPVF, zeroVelPVF, velocityGWassOp_constVelPVF 0 hμ hν]; exact bot_le⟩
  bound_s := ⟨1, zero_lt_one, fun _ _ _ ↦ by
    simp only [zeroSource_apply]; exact ⟨isCompactFiniteMeasure_zero, by simp, by simp⟩⟩
  lip_s := ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by
    simp only [zeroSource_apply, gWassDist_self, one_mul]
    exact add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _)⟩

/-- Counterexample refuting uniform boundedness of Euler-LAS iterates under local Lip `g`. -/
theorem lemma_3_6_literal_counterexample {T : ℝ} (hT : 0 < T) :
    let x₀ : Euc 1 := (2 / T) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ¬ ∃ B : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ ℓ : ℕ, (ℓ : ℝ) * timeStep N ≤ T →
      ‖(eulerLASStep N gBlowup zeroVelPVF zeroSource x₀ 0 ℓ).1‖ ≤ B := by
  intro x₀ ⟨B, hB⟩
  let a : ℕ → ℕ → ℝ := fun N ℓ ↦ (eulerLASStep N gBlowup zeroVelPVF zeroSource x₀ 0 ℓ).1 0
  have ha0 : ∀ N, a N 0 = 2 / T := fun _ ↦ by simp [a, x₀]
  have hasucc : ∀ N ℓ, a N (ℓ + 1) = a N ℓ + timeStep N * (a N ℓ) ^ 2 := fun _ _ ↦ by
    simp [a, eulerLASStep_succ, gBlowup_def]
  have ha_pos : ∀ N ℓ, 0 < a N ℓ := fun N ℓ ↦ by
    induction ℓ with
    | zero => rw [ha0]; positivity
    | succ ℓ ih => rw [hasucc]; nlinarith [show 0 ≤ timeStep N by rw [timeStep_def]; positivity]
  have hB_pos : 0 < B := by
    have h0 := hB 1 le_rfl 0 (by simp [timeStep_def]; linarith)
    rw [norm_euc1] at h0; change |a 1 0| ≤ B at h0
    rw [ha0 1, abs_of_pos (by positivity)] at h0; linarith [show (0 : ℝ) < 2 / T by positivity]
  let N : ℕ := max 1 (Nat.ceil (2 / T + B) + 1)
  have hN1 : 1 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hN1)
  have hN_gt : 2 / T + B < (N : ℝ) := by linarith [Nat.le_ceil (2 / T + B),
    show (Nat.ceil (2 / T + B) : ℝ) + 1 ≤ N by exact_mod_cast le_max_right 1 _]
  let k : ℕ := Nat.floor (T * (N : ℝ))
  have hdt_pos : 0 < timeStep N := by rw [timeStep_def]; positivity
  have hk_le : (k : ℝ) * timeStep N ≤ T := by
    rw [timeStep_def, mul_one_div, div_le_iff₀ hN_pos]; exact Nat.floor_le (by positivity)
  have hsum := Finset.sum_le_sum (s := Finset.range k)
    (f := fun _ ↦ timeStep N / (1 + timeStep N * B))
    (g := fun ℓ ↦ (a N ℓ)⁻¹ - (a N (ℓ + 1))⁻¹) fun ℓ hℓ ↦ by
    have ha_le : a N ℓ ≤ B := by
      have hnorm := hB N hN1 ℓ ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Finset.mem_range.mp hℓ).le) hdt_pos.le).trans hk_le)
      rw [norm_euc1] at hnorm; exact (le_abs_self _).trans hnorm
    have hpos := ha_pos N ℓ; have hd1 : 0 < 1 + timeStep N * a N ℓ := by nlinarith
    rw [show (a N ℓ)⁻¹ - (a N (ℓ + 1))⁻¹ = timeStep N / (1 + timeStep N * a N ℓ) by
      rw [show a N (ℓ + 1) = a N ℓ * (1 + timeStep N * a N ℓ) by rw [hasucc]; ring]
      field_simp [hpos.ne', hd1.ne']; ring]
    exact div_le_div_of_nonneg_left hdt_pos.le hd1 (by nlinarith)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub' (fun j ↦ (a N j)⁻¹) k] at hsum
  have hlt : (k : ℝ) * (timeStep N / (1 + timeStep N * B)) < T / 2 := by
    linarith [inv_pos.mpr (ha_pos N k), show (a N 0)⁻¹ = T / 2 by rw [ha0]; field_simp]
  have hge : T / 2 ≤ (k : ℝ) * (timeStep N / (1 + timeStep N * B)) := by
    rw [mul_div_assoc', le_div_iff₀ (by nlinarith : 0 < 1 + timeStep N * B), timeStep_def]
    have h1 : (T * (N : ℝ) - 1) * (1 / (N : ℝ)) < (k : ℝ) * (1 / (N : ℝ)) :=
      mul_lt_mul_of_pos_right (by linarith [Nat.lt_floor_add_one (T * (N : ℝ))]) (by positivity)
    have hkey : 2 + B * T < T * (N : ℝ) := by
      have := mul_lt_mul_of_pos_right hN_gt hT
      rw [show (2 / T + B) * T = 2 + B * T by field_simp] at this; linarith
    have hid : (T * (N : ℝ) - 1) * (1 / (N : ℝ)) - T / 2 * (1 + 1 / (N : ℝ) * B) =
        (T * (N : ℝ) - (2 + B * T)) / (2 * (N : ℝ)) := by field_simp [hN_pos.ne']; ring
    linarith [show 0 ≤ (T * (N : ℝ) - 1) * (1 / (N : ℝ)) - T / 2 * (1 + 1 / (N : ℝ) * B) by
      rw [hid]; exact div_nonneg (by linarith) (by positivity)]
  linarith

/-- Counterexample refuting ODE-MDE solution existence on `[0, T]` under local Lip `g`. -/
theorem lemma_3_7_literal_counterexample {T : ℝ} (hT : 0 < T) :
    let x₀ : Euc 1 := (2 / T) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    ¬ ∃ (x : ℝ → Euc 1) (μ : ℝ → Measure (Euc 1)),
      IsODEMDESolution gBlowup zeroVelPVF zeroSource T x₀ 0 x μ := by
  intro x₀ ⟨x, μ, hsol⟩
  obtain ⟨hx_ac, hx_eq, _, _, _⟩ := isODEMDESolution_iff.mp hsol
  let u : ℝ → ℝ := fun t ↦ x t 0
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (EuclideanSpace.proj (0 : Fin 1)).continuous.comp_continuousOn
      (by simpa [uIcc_of_le hT.le] using hx_ac.continuousOn)
  have hu_eq : ∀ t ∈ Icc 0 T, u t = 2 / T + ∫ τ in (0 : ℝ)..t, (u τ) ^ 2 := fun t ht ↦ by
    have hx_t := congr_arg (fun z : Euc 1 ↦ z 0) (hx_eq t ht)
    simp only [PiLp.add_apply, x₀, PiLp.smul_apply, e0_apply, smul_eq_mul, mul_one] at hx_t
    simpa [u, show (∫ τ in (0 : ℝ)..t, gBlowup (x τ) (μ τ)) 0 =
      ∫ τ in (0 : ℝ)..t, (u τ) ^ 2 by simp [gBlowup_def, u]] using hx_t
  have hu_pos : ∀ t ∈ Icc 0 T, 0 < u t := fun t ht ↦ by
    linarith [hu_eq t ht, show (0 : ℝ) < 2 / T by positivity,
      intervalIntegral.integral_nonneg (μ := volume) ht.1 (fun τ _ ↦ sq_nonneg (u τ))]
  let v : ℝ → ℝ := fun t ↦ -(u t)⁻¹
  have hv_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt v 1 t := fun t ht ↦ by
    have hu_sq : ContinuousOn (fun τ ↦ (u τ) ^ 2) (Icc 0 T) := hu_cont.pow 2
    have hu_d : HasDerivAt u ((u t) ^ 2) t := ((intervalIntegral.integral_hasDerivAt_right
      ((hu_sq.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2.le)
        ).intervalIntegrable (μ := volume))
      ((hu_sq.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hu_sq.continuousAt (Icc_mem_nhds ht.1 ht.2))).const_add (2 / T)).congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 T, isOpen_Ioo.mem_nhds ht, fun s hs ↦ hu_eq s (Ioo_subset_Icc_self hs)⟩)
    have hne := (hu_pos t (Ioo_subset_Icc_self ht)).ne'
    simpa [v, show -(-(u t) ^ 2 / (u t) ^ 2) = (1 : ℝ) by field_simp [hne]] using
      (hu_d.fun_inv hne).fun_neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (hu_cont.inv₀ fun t ht ↦ (hu_pos t ht).ne').neg hv_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    Pi.neg_apply, Pi.inv_apply] at hftc
  linarith [inv_pos.mpr (hu_pos T ⟨hT.le, le_rfl⟩),
    show -(u 0)⁻¹ = -(T / 2) by
      rw [show u 0 = 2 / T by simpa using hu_eq 0 ⟨le_rfl, hT.le⟩]; field_simp]

/-- No Lipschitz semigroup exists on `[0, T]` for any `Rbar` under only local Lipschitz `g`. -/
theorem theorem_3_4_blowup_counterexample {T : ℝ} (hT : 0 < T) (Rbar : ℝ) :
    ¬ ∃ S, IsLipschitzSemigroupWith gBlowup zeroVelPVF zeroSource T Rbar S := by
  rintro ⟨S, hS⟩
  exact lemma_3_7_literal_counterexample hT
    ⟨_, _, (isLipschitzSemigroupWith_iff.mp hS).2.2.1 ((2 / T) • e0) 0 isCompactFiniteMeasure_zero⟩

/-- Corollary: no literal Lipschitz semigroup exists for the blow-up system on any `[0, T]`. -/
theorem theorem_3_4_blowup_literal_counterexample {T : ℝ} (hT : 0 < T) :
    ¬ ∃ S, IsLipschitzSemigroupLiteral gBlowup zeroVelPVF zeroSource T S := by
  rintro ⟨S, hS⟩
  exact theorem_3_4_blowup_counterexample hT 0 ⟨S, isLipschitzSemigroupLiteral_iff.mp hS⟩

/-! ### 2. Counterexample 2: Omitted source radius `R̄` in literal support bound -/

/-- Constant far-away point source `s[μ, x] = δ_{100 e₀}` on `ℝ^1`. -/
def farSource (_ : Measure (Euc 1)) (_ : Euc 1) : Measure (Euc 1) :=
  Measure.dirac ((100 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
theorem farSource_def (μ : Measure (Euc 1)) (x : Euc 1) :
    farSource μ x = Measure.dirac ((100 : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by rfl

/-- `(zeroField, zeroVelPVF, farSource)` satisfies all repaired hypotheses `ODEMDEAssumptions`. -/
theorem farSource_satisfies_repaired_assumptions :
    ODEMDEAssumptions zeroField zeroVelPVF farSource where
  isPVF := constVelPVF_isPVF 0
  sublinear_V := constVelPVF_isSupportSublinear 0
  lip_g := fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [zeroField_apply, sub_self, norm_zero, one_mul]
    exact add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _)⟩
  lip_V := blowup_satisfies_literal_assumptions.lip_V
  bound_s := ⟨101, by norm_num, fun _ _ _ ↦ ⟨isCompactFiniteMeasure_dirac _, fun y hy ↦ by
    have hsub := support_smul_dirac_subset 1 ((100 : ℝ) • e0); rw [one_smul] at hsub
    rw [hsub hy, Metric.mem_ball, dist_zero_right, norm_smul, norm_e0]; norm_num,
    by simp [farSource_def, Measure.real]⟩⟩
  lip_s := ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦ by
    simp only [farSource_def, gWassDist_self, one_mul]
    exact add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _)⟩
  growth_g := ⟨1, zero_lt_one, fun x μ _ ↦ by
    simp only [zeroField_apply, norm_zero, one_mul]
    linarith [norm_nonneg x, measureReal_nonneg (μ := μ) (s := univ)]⟩

private lemma integral_constDirac_solution {y₀ : Euc 1} {T : ℝ} (hT : 0 < T)
    {x : ℝ → Euc 1} {μ : ℝ → Measure (Euc 1)}
    (hsol : IsODEMDESolution zeroField zeroVelPVF (fun _ _ ↦ Measure.dirac y₀) T 0 0 x μ)
    (f : Euc 1 → ℝ) (hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f) (hf_supp : HasCompactSupport f)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ∫ y, f y ∂(μ t) = t * f y₀ := by
  obtain ⟨_, _, hμ0, _, hweak⟩ := isODEMDESolution_iff.mp hsol
  obtain ⟨_, _, hAC, hderiv⟩ := hweak f hf_smooth hf_supp
  have hftc := (hAC.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
                             exact Icc_subset_Icc_right ht.2)).integral_eq_sub_of_ae_hasDerivAt
    (by rw [ae_restrict_iff' measurableSet_Icc] at hderiv
        filter_upwards [hderiv] with s hs hsI; rw [uIoc_of_le ht.1] at hsI
        simpa [(integrable_and_integral_fderiv_zeroVelPVF f (μ s)).2, integral_dirac] using
          hs ⟨hsI.1.le, hsI.2.trans ht.2⟩)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, hμ0,
    integral_zero_measure] at hftc
  linarith

/-- Counterexample refuting the literal support bound `B(0, e^{Ct}(R + M + 1))`. -/
theorem theorem_3_4_support_bound_counterexample {T : ℝ} (hT : 0 < T) :
    ¬ ∃ S, IsLipschitzSemigroupLiteral zeroField zeroVelPVF farSource T S := by
  rintro ⟨S, hS⟩
  obtain ⟨_, _, hsol, hlip⟩ :=
    isLipschitzSemigroupWith_iff.mp (isLipschitzSemigroupLiteral_iff.mp hS)
  obtain ⟨C, hC, hbound⟩ := hlip 1 zero_lt_one 1 zero_lt_one
  let t : ℝ := min T (1 / C)
  have ht_pos : 0 < t := lt_min hT (by positivity)
  have ht_mem : t ∈ Icc 0 T := ⟨ht_pos.le, min_le_left _ _⟩
  have hsupp := (hbound 0 0 0 0 isCompactFiniteMeasure_zero isCompactFiniteMeasure_zero
    (by simp) (by simp) (by simp) (by simp) (by simp) t ht_mem t ht_mem).2.1
  have hrad : Real.exp (C * t) * (1 + 1 + 0 + 1) < 9 := by
    have hCt : C * t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans (by field_simp [hC.ne']; rfl)
    linarith [(Real.exp_le_exp.mpr hCt).trans_lt
      (Real.exp_one_lt_d9.trans (by norm_num : _ < (3 : ℝ)))]
  let y₀ : Euc 1 := (100 : ℝ) • e0
  let φ : ContDiffBump y₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hint_pos : ∫ y, φ y ∂(S t 0 0).2 = t := by
    rw [integral_constDirac_solution (y₀ := y₀) hT (hsol 0 0 isCompactFiniteMeasure_zero)
      φ φ.contDiff φ.hasCompactSupport ht_mem,
      φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), mul_one]
  have hint_zero : ∫ y, φ y ∂(S t 0 0).2 = 0 := by
    have hae : (fun y ↦ φ y) =ᵐ[(S t 0 0).2] fun _ ↦ (0 : ℝ) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := ((S t 0 0).2.support)ᶜ) (fun y hy hy_supp ↦ hy ?_)
        Measure.measure_compl_support
      by_contra hne
      have hy_ball : ‖y‖ < 9 :=
        mem_ball_zero_iff.mp (Metric.ball_subset_ball hrad.le (hsupp hy_supp))
      have htri : ‖y₀‖ ≤ ‖y‖ + ‖y - y₀‖ := by simpa [sub_sub_cancel] using norm_sub_le y (y - y₀)
      have hball : y ∈ Metric.ball y₀ φ.rOut := by rw [← φ.support_eq]; exact hne
      rw [Metric.mem_ball, dist_eq_norm] at hball
      linarith [show ‖y₀‖ = 100 by simp [y₀, norm_smul], show φ.rOut = 1 from rfl]
    simpa using integral_congr_ae hae
  linarith

/-! ### 3. Counterexample 3: Missing `1/h` factor in literal uniqueness estimate -/

/-- Trivial identity semigroup `S(t, x, μ) = (x, μ)` for the zero coupled system. -/
def idSemigroup (_ : ℝ) (x : Euc 1) (μ : Measure (Euc 1)) : Euc 1 × Measure (Euc 1) := (x, μ)
@[simp] theorem idSemigroup_apply (t : ℝ) (x : Euc 1) (μ : Measure (Euc 1)) :
    idSemigroup t x μ = (x, μ) := by rfl
/-- The identity semigroup is a literal Lipschitz semigroup for the zero system on `[0, T]`. -/
theorem idSemigroup_isLipschitzSemigroupLiteral {T : ℝ} :
    IsLipschitzSemigroupLiteral zeroField zeroVelPVF zeroSource T idSemigroup := by
  convert constDrift_isLipschitzSemigroupLiteral 0 T using 1 <;> [ext x μ; ext t x μ] <;> simp

/-- Counterexample refuting the literal uniqueness estimate without the `1/h` factor. -/
theorem lemma_3_10_missing_inv_h_counterexample :
    let μ : ℝ → Measure (Euc 1) := fun t ↦ ENNReal.ofReal (max t 0) • Measure.dirac 0
    IsLipschitzSemigroupLiteral zeroField zeroVelPVF zeroSource 1 idSemigroup ∧
    (∀ t ∈ Icc (0 : ℝ) 1, IsCompactFiniteMeasure (μ t)) ∧
    (∀ t₁ ∈ Icc (0 : ℝ) 1, ∀ t₂ ∈ Icc (0 : ℝ) 1, gWassDist (μ t₁) (μ t₂) ≤ |t₁ - t₂|) ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      liminf (fun h : ℝ ↦ gWassDist (idSemigroup h 0 (μ s)).2 (μ (s + h))) (𝓝[>] 0) = 0) ∧
    (∫ s in (0 : ℝ)..1,
      liminf (fun h : ℝ ↦ gWassDist (idSemigroup h 0 (μ s)).2 (μ (s + h))) (𝓝[>] 0)) = 0 ∧
    gWassDist (idSemigroup 1 0 (μ 0)).2 (μ 1) = 1 ∧
    ∀ C : ℝ, ¬ (gWassDist (idSemigroup 1 0 (μ 0)).2 (μ 1) ≤
      Real.exp C * ∫ s in (0 : ℝ)..1,
        liminf (fun h : ℝ ↦ gWassDist (idSemigroup h 0 (μ s)).2 (μ (s + h))) (𝓝[>] 0)) := by
  intro μ
  have hlim : ∀ s ∈ Icc (0 : ℝ) 1,
      liminf (fun h : ℝ ↦ gWassDist (idSemigroup h 0 (μ s)).2 (μ (s + h))) (𝓝[>] 0) = 0 :=
    fun s hs ↦ ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (Filter.EventuallyEq.symm (by
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp only [idSemigroup_apply, id_eq]
      rw [gWassDist_ofReal_smul_dirac (0 : Euc 1) (le_max_right _ _) (le_max_right _ _),
        max_eq_left hs.1, max_eq_left (by linarith [hs.1]),
        show s - (s + h) = -h by ring, abs_neg, abs_of_pos hh]))).liminf_eq
  have hint : (∫ s in (0 : ℝ)..1,
      liminf (fun h : ℝ ↦ gWassDist (idSemigroup h 0 (μ s)).2 (μ (s + h))) (𝓝[>] 0)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
      hlim s (by rwa [uIcc_of_le zero_le_one] at hs)]; simp
  have hdist1 : gWassDist (idSemigroup 1 0 (μ 0)).2 (μ 1) = 1 := by
    simp only [idSemigroup_apply]
    rw [gWassDist_ofReal_smul_dirac (0 : Euc 1) (le_max_right _ _) (le_max_right _ _)]; norm_num
  exact ⟨idSemigroup_isLipschitzSemigroupLiteral,
    fun _ _ ↦ isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac 0) ENNReal.ofReal_ne_top,
    fun t₁ ht₁ t₂ ht₂ ↦ by rw [gWassDist_ofReal_smul_dirac (0 : Euc 1) (le_max_right _ _)
      (le_max_right _ _), max_eq_left ht₁.1, max_eq_left ht₂.1],
    hlim, hint, hdist1, fun C ↦ by rw [hdist1, hint, mul_zero]; norm_num⟩

/-! ### 4. Counterexample 4: Fixed `x₀` fails in coupled ODE-MDE even with `1/h` restored -/

private def clamp01 (r : ℝ) : ℝ := max 0 (min r 1)
private def clampMass (x₀ t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, clamp01 (x₀ + τ)
/-- State-dependent bounded Lipschitz source `s[μ, x] = clamp01(x₀) δ₀` on `ℝ^1`. -/
def clampSource (_ : Measure (Euc 1)) (x : Euc 1) : Measure (Euc 1) :=
  ENNReal.ofReal (clamp01 (x 0)) • Measure.dirac 0
theorem clampSource_def (μ : Measure (Euc 1)) (x : Euc 1) :
    clampSource μ x = ENNReal.ofReal (max 0 (min (x 0) 1)) • Measure.dirac 0 := by rfl
/-- Exact coupled Lipschitz semigroup for `(unitField, zeroVelPVF, clampSource)`. -/
def coupledSemigroup (t : ℝ) (x : Euc 1) (μ : Measure (Euc 1)) : Euc 1 × Measure (Euc 1) :=
  (x + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
    μ + ENNReal.ofReal (clampMass (x 0) t) • Measure.dirac 0)
theorem coupledSemigroup_def (t : ℝ) (x : Euc 1) (μ : Measure (Euc 1)) :
    coupledSemigroup t x μ = (x + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      μ + ENNReal.ofReal (∫ τ in (0 : ℝ)..t, max 0 (min (x 0 + τ) 1)) • Measure.dirac 0) := by rfl

private lemma clamp01_nonneg (r : ℝ) : 0 ≤ clamp01 r := le_max_left _ _
private lemma clamp01_le_one (r : ℝ) : clamp01 r ≤ 1 := max_le zero_le_one (min_le_right _ _)
private lemma continuous_clamp01_shift (x₀ : ℝ) : Continuous (fun τ ↦ clamp01 (x₀ + τ)) :=
  (continuous_const.max (continuous_id.min continuous_const)).comp
    (continuous_const.add continuous_id)
private lemma clamp01_int (x₀ a b : ℝ) : IntervalIntegrable (fun τ ↦ clamp01 (x₀ + τ)) volume a b :=
  (continuous_clamp01_shift x₀).intervalIntegrable a b
private lemma clamp01_abs_sub_le (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  have hsub : ∀ u v : ℝ, clamp01 u - clamp01 v ≤ |u - v| := fun u v ↦ by
    rw [clamp01, clamp01, sub_le_iff_le_add]
    refine max_le (by linarith [le_max_left (0 : ℝ) (min v 1), abs_nonneg (u - v)]) ?_
    rcases le_total v 1 with hv1 | hv1 <;> linarith [min_le_left u 1, min_le_right u 1,
      min_eq_left hv1, min_eq_right hv1, le_max_right (0 : ℝ) (min v 1), le_abs_self (u - v),
      abs_nonneg (u - v)]
  exact abs_le.mpr ⟨by linarith [hsub b a, abs_sub_comm a b], hsub a b⟩
private lemma clampMass_nonneg (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ clampMass x₀ t :=
  intervalIntegral.integral_nonneg ht (fun _ _ ↦ clamp01_nonneg _)
private lemma clampMass_le (x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) : clampMass x₀ t ≤ t := by
  simpa [clampMass] using intervalIntegral.integral_mono_on ht (clamp01_int x₀ 0 t)
    intervalIntegrable_const (fun _ _ ↦ clamp01_le_one _)
private lemma clampMass_add (x₀ t₁ t₂ : ℝ) :
    clampMass x₀ t₂ + clampMass (x₀ + t₂) t₁ = clampMass x₀ (t₁ + t₂) := by
  rw [clampMass, clampMass, clampMass,
    show ∫ τ in (0 : ℝ)..t₁, clamp01 (x₀ + t₂ + τ) = ∫ u in t₂..(t₂ + t₁), clamp01 (x₀ + u) by
      simpa [add_assoc] using intervalIntegral.integral_comp_add_left (fun u ↦ clamp01 (x₀ + u))
        t₂ (a := (0 : ℝ)) (b := t₁),
    intervalIntegral.integral_add_adjacent_intervals (clamp01_int x₀ _ _) (clamp01_int x₀ _ _),
    add_comm t₂ t₁]
private lemma clampMass_abs_sub_x (x₀ y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    |clampMass x₀ t - clampMass y₀ t| ≤ t * |x₀ - y₀| := by
  rw [clampMass, clampMass, ← intervalIntegral.integral_sub (clamp01_int _ _ _) (clamp01_int _ _ _)]
  simpa [Real.norm_eq_abs, abs_of_nonneg ht, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (C := |x₀ - y₀|) (a := (0 : ℝ)) (b := t)
      (f := fun τ ↦ clamp01 (x₀ + τ) - clamp01 (y₀ + τ)) fun τ _ ↦ by
        simpa [Real.norm_eq_abs, add_sub_add_right_eq_sub] using
          clamp01_abs_sub_le (x₀ + τ) (y₀ + τ)
private lemma clampMass_abs_sub_t (x₀ t₁ t₂ : ℝ) :
    |clampMass x₀ t₁ - clampMass x₀ t₂| ≤ |t₁ - t₂| := by
  rw [show clampMass x₀ t₁ - clampMass x₀ t₂ = ∫ τ in t₂..t₁, clamp01 (x₀ + τ) by
    rw [clampMass, clampMass]
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (clamp01_int x₀ 0 t₂) (clamp01_int x₀ t₂ t₁)]]
  simpa [Real.norm_eq_abs, one_mul] using intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1) (a := t₂) (b := t₁) (f := fun τ ↦ clamp01 (x₀ + τ)) fun τ _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (clamp01_nonneg _)]; exact clamp01_le_one _
private lemma clampMass_zero_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    clampMass 0 t = t ^ 2 / 2 := by
  rw [clampMass, intervalIntegral.integral_congr (g := fun τ ↦ τ) fun τ hτ ↦ by
    rw [uIcc_of_le ht0] at hτ
    simp only [zero_add, clamp01, min_eq_left (hτ.2.trans ht1), max_eq_right hτ.1],
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ s ^ 2 / 2)
      (f' := fun s : ℝ ↦ s) (fun s _ ↦ by simpa using ((hasDerivAt_pow 2 s).div_const 2))
      (continuous_id.intervalIntegrable (μ := volume) 0 t)]; ring

/-- `(unitField, zeroVelPVF, clampSource)` satisfies all repaired hypotheses `ODEMDEAssumptions`. -/
theorem coupled_satisfies_repaired_assumptions :
    ODEMDEAssumptions unitField zeroVelPVF clampSource where
  isPVF := constVelPVF_isPVF 0
  sublinear_V := constVelPVF_isSupportSublinear 0
  lip_g := fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ _ _ _ _ _ _ ↦ by
    simp only [unitField_apply, sub_self, norm_zero, one_mul]
    exact add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _)⟩
  lip_V := blowup_satisfies_literal_assumptions.lip_V
  bound_s := ⟨2, by norm_num, fun _ x _ ↦
    ⟨isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac 0) ENNReal.ofReal_ne_top,
      fun y hy ↦ by rw [support_smul_dirac_subset _ (0 : Euc 1) hy, Metric.mem_ball, dist_self]
                    norm_num,
      by simp [clampSource, Measure.real, ENNReal.toReal_ofReal (clamp01_nonneg _)]
         linarith [clamp01_le_one (x 0)]⟩⟩
  lip_s := ⟨1, zero_lt_one, fun x y μ ν _ _ ↦ by
    rw [clampSource, clampSource,
      gWassDist_ofReal_smul_dirac (0 : Euc 1) (clamp01_nonneg _) (clamp01_nonneg _), one_mul]
    exact (clamp01_abs_sub_le _ _).trans
      (by rw [show |x 0 - y 0| = ‖x - y‖ by rw [norm_euc1]; rfl]
          exact le_add_of_nonneg_right (gWassDist_nonneg _ _))⟩
  growth_g := ⟨1, zero_lt_one, fun x μ _ ↦ by
    simp only [unitField_apply, norm_e0, one_mul]
    linarith [norm_nonneg x, measureReal_nonneg (μ := μ) (s := univ)]⟩

/-- `coupledSemigroup` is a Lipschitz semigroup on `[0, 1]` for every `Rbar ≥ 0`. -/
theorem coupledSemigroup_isLipschitzSemigroupWith {Rbar : ℝ} (hRbar : 0 ≤ Rbar) :
    IsLipschitzSemigroupWith unitField zeroVelPVF clampSource 1 Rbar coupledSemigroup := by
  rw [isLipschitzSemigroupWith_iff]
  refine ⟨fun _ _ _ ↦ by simp [coupledSemigroup_def], fun x μ _ t₁ ht₁ t₂ ht₂ _ ↦ by
      simp only [coupledSemigroup]; ext1
      · simp only [add_assoc, ← add_smul, add_comm t₂ t₁]
      · simp only [PiLp.add_apply, PiLp.smul_apply, e0_apply, smul_eq_mul, mul_one, add_assoc,
          ← add_smul, ← ENNReal.ofReal_add (clampMass_nonneg _ ht₂.1) (clampMass_nonneg _ ht₁.1),
          clampMass_add], ?_, ?_⟩
  · intro x₀ μ₀ hμ₀; have := hμ₀.isFiniteMeasure; rw [isODEMDESolution_iff]
    refine ⟨ac_line x₀ e0 0 1, fun _ _ ↦ by simp [coupledSemigroup_def, unitField_apply],
      by simp [coupledSemigroup_def],
      ⟨μ₀.real univ + 2, by linarith [measureReal_nonneg (μ := μ₀) (s := univ)], fun t ht ↦ by
        have hcm := isCompactFiniteMeasure_smul (isCompactFiniteMeasure_dirac (0 : Euc 1))
          (ENNReal.ofReal_ne_top (r := clampMass (x₀ 0) t))
        have := hcm.isFiniteMeasure; refine ⟨isCompactFiniteMeasure_add hμ₀ hcm, ?_⟩
        have hm : (coupledSemigroup t x₀ μ₀).2.real univ = μ₀.real univ + clampMass (x₀ 0) t := by
          rw [coupledSemigroup, Measure.real, FunLike.coe_add, Pi.add_apply,
            ENNReal.toReal_add (measure_ne_top μ₀ _) (measure_ne_top _ _)]
          simp [Measure.real, ENNReal.toReal_ofReal (clampMass_nonneg _ ht.1)]
        linarith [clampMass_le (x₀ 0) ht.1, ht.2]⟩, fun f hf_smooth hf_supp ↦ ?_⟩
    have hval : ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ y, f y ∂(coupledSemigroup t x₀ μ₀).2 = (∫ y, f y ∂μ₀) + clampMass (x₀ 0) t * f 0 :=
      fun t ht ↦ by
        have := isFinite_ofReal_smul_dirac (clampMass (x₀ 0) t) (0 : Euc 1)
        rw [coupledSemigroup, integral_add_measure
          (hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp)
          (hf_smooth.continuous.integrable_of_hasCompactSupport hf_supp),
          integral_smul_measure, integral_dirac, smul_eq_mul,
          ENNReal.toReal_ofReal (clampMass_nonneg _ ht.1)]
    have hsrc : ∀ t, ∫ y, f y ∂(clampSource (coupledSemigroup t x₀ μ₀).2
        (coupledSemigroup t x₀ μ₀).1) = clamp01 (x₀ 0 + t) * f 0 := fun t ↦ by
      simp [clampSource, coupledSemigroup, integral_smul_measure, integral_dirac,
        smul_eq_mul, ENNReal.toReal_ofReal (clamp01_nonneg _)]
    have hcs : Continuous (fun t ↦ clamp01 (x₀ 0 + t) * f 0) :=
      (continuous_clamp01_shift (x₀ 0)).mul continuous_const
    refine ⟨Eventually.of_forall fun _ ↦ (integrable_and_integral_fderiv_zeroVelPVF f _).1,
      by simpa [hsrc] using hcs.integrableOn_Icc,
      ((ac_const (∫ y, f y ∂μ₀) 0 1).add (((clamp01_int (x₀ 0) 0
        1).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul (f 0))).congr
        fun t ht ↦ by rw [uIcc_of_le zero_le_one] at ht; rw [hval t ht, mul_comm]; rfl, ?_⟩
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [(integrable_and_integral_fderiv_zeroVelPVF f _).2, zero_add, hsrc t]
    exact (((intervalIntegral.integral_hasDerivAt_right (clamp01_int (x₀ 0) 0 t)
      ((continuous_clamp01_shift (x₀ 0)).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_clamp01_shift (x₀ 0)).continuousAt).mul_const (f 0)).const_add
      (∫ y, f y ∂μ₀)).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 1, isOpen_Ioo.mem_nhds ht, fun τ hτ ↦ hval τ (Ioo_subset_Icc_self hτ)⟩)
  · intro R hR M hM
    refine ⟨max (M + 2) 2, by positivity, fun x y μ ν hμ hν hx _ hμR _ _ t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have := hμ.isFiniteMeasure; have := hν.isFiniteMeasure
    set C : ℝ := max (M + 2) 2
    have hCM : M + 2 ≤ C := le_max_left _ _; have hC2 : 2 ≤ C := le_max_right _ _
    have hexp1 : 1 ≤ Real.exp (C * t₁) := Real.one_le_exp (by nlinarith [ht₁.1])
    have hexp_t1 : 1 + t₁ ≤ Real.exp (C * t₁) := by
      linarith [Real.add_one_le_exp (C * t₁), show t₁ ≤ C * t₁ by nlinarith [ht₁.1]]
    refine ⟨(norm_add_le x (t₁ • e0)).trans (by
        rw [norm_smul, norm_e0, mul_one, Real.norm_eq_abs, abs_of_nonneg ht₁.1]; linarith [ht₁.2]),
      fun z hz ↦ Metric.ball_subset_ball (ε₁ := R) (by nlinarith) (by
        simp only [coupledSemigroup, Measure.support_add] at hz
        rcases hz with hzμ | hzδ; · exact hμR hzμ
        rw [support_smul_dirac_subset _ (0 : Euc 1) hzδ, Metric.mem_ball, dist_self]; exact hR),
      by simp only [coupledSemigroup, add_sub_add_right_eq_sub]
         have h2 := gWassDist_add_ofReal_smul_dirac_le μ ν (0 : Euc 1)
           (clampMass_nonneg (x 0) ht₁.1) (clampMass_nonneg (y 0) ht₁.1)
         have h3 : |clampMass (x 0) t₁ - clampMass (y 0) t₁| ≤ t₁ * ‖x - y‖ := by
           simpa [norm_euc1] using clampMass_abs_sub_x (x 0) (y 0) ht₁.1
         exact (by nlinarith [ht₁.1, gWassDist_nonneg μ ν] : _ ≤ (1 + t₁) * (‖x - y‖ + _)).trans
           (mul_le_mul_of_nonneg_right hexp_t1 (add_nonneg (norm_nonneg _) (gWassDist_nonneg _ _))),
      by simp only [coupledSemigroup, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
           norm_e0, mul_one, Real.norm_eq_abs]
         have h2 := gWassDist_add_ofReal_smul_dirac_le μ μ (0 : Euc 1)
           (clampMass_nonneg (x 0) ht₁.1) (clampMass_nonneg (x 0) ht₂.1)
         rw [gWassDist_self, zero_add] at h2
         nlinarith [clampMass_abs_sub_t (x 0) t₁ t₂, abs_nonneg (t₁ - t₂)]⟩

/-- Corollary: `coupledSemigroup` is also a literal Lipschitz semigroup on `[0, 1]`. -/
theorem coupledSemigroup_isLipschitzSemigroupLiteral :
    IsLipschitzSemigroupLiteral unitField zeroVelPVF clampSource 1 coupledSemigroup :=
  isLipschitzSemigroupLiteral_iff.mpr (coupledSemigroup_isLipschitzSemigroupWith le_rfl)

/-- Fixing `x₀` in the uniqueness inequality fails for coupled ODE-MDE even with `1/h`. -/
theorem lemma_3_10_fixed_x0_counterexample :
    let μ : ℝ → Measure (Euc 1) := fun _ ↦ 0
    ODEMDEAssumptions unitField zeroVelPVF clampSource ∧
    IsLipschitzSemigroupLiteral unitField zeroVelPVF clampSource 1 coupledSemigroup ∧
    (∀ s ∈ Icc (0 : ℝ) 1,
      liminf (fun h : ℝ ↦ (1 / h) * gWassDist (coupledSemigroup h 0 (μ s)).2 (μ (s + h)))
        (𝓝[>] 0) = 0) ∧
    (∫ s in (0 : ℝ)..1,
      liminf (fun h : ℝ ↦ (1 / h) * gWassDist (coupledSemigroup h 0 (μ s)).2 (μ (s + h)))
        (𝓝[>] 0)) = 0 ∧
    gWassDist (coupledSemigroup 1 0 (μ 0)).2 (μ 1) = 1 / 2 ∧
    ∀ C : ℝ, ¬ (gWassDist (coupledSemigroup 1 0 (μ 0)).2 (μ 1) ≤
      Real.exp C * ∫ s in (0 : ℝ)..1,
        liminf (fun h : ℝ ↦ (1 / h) * gWassDist (coupledSemigroup h 0 (μ s)).2 (μ (s + h)))
          (𝓝[>] 0)) := by
  intro μ
  have hdist_h : ∀ h ∈ Icc (0 : ℝ) 1,
      gWassDist (coupledSemigroup h 0 (0 : Measure (Euc 1))).2 0 = h ^ 2 / 2 := fun h hh ↦ by
    simp only [coupledSemigroup, zero_add, gWassDist_zero_right, PiLp.zero_apply]
    rw [clampMass_zero_eq hh.1 hh.2]
    simp [Measure.real, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ h ^ 2 / 2)]
  have hlim : ∀ s ∈ Icc (0 : ℝ) 1,
      liminf (fun h : ℝ ↦ (1 / h) * gWassDist (coupledSemigroup h 0 (μ s)).2 (μ (s + h)))
        (𝓝[>] 0) = 0 := fun _ _ ↦ ((show Tendsto (fun h : ℝ ↦ h / 2) (𝓝[>] 0) (𝓝 0) by
      simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).div_const 2).congr'
    (Filter.EventuallyEq.symm (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with h hh
      rw [hdist_h h (Ioo_subset_Icc_self hh)]; field_simp [hh.1.ne']))).liminf_eq
  have hint : (∫ s in (0 : ℝ)..1,
      liminf (fun h : ℝ ↦ (1 / h) * gWassDist (coupledSemigroup h 0 (μ s)).2 (μ (s + h)))
        (𝓝[>] 0)) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦
      hlim s (by rwa [uIcc_of_le zero_le_one] at hs)]; simp
  have hdist1 : gWassDist (coupledSemigroup 1 0 (μ 0)).2 (μ 1) = 1 / 2 := by
    simpa [μ] using hdist_h 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨coupled_satisfies_repaired_assumptions, coupledSemigroup_isLipschitzSemigroupLiteral,
    hlim, hint, hdist1, fun C ↦ by rw [hdist1, hint, mul_zero]; norm_num⟩

/-! ### 5. Non-vacuity witnesses -/

/-- Non-vacuity: `ODEMDEAssumptions` holds with `g ≠ 0`, `V ≠ 0, zeroVelPVF`, and `s ≠ 0`. -/
theorem exists_ODEMDEAssumptions_nontrivial :
    ∃ (g : Euc 1 → Measure (Euc 1) → Euc 1)
      (V : Measure (Euc 1) → Measure (TangentEuc 1))
      (s : Measure (Euc 1) → Euc 1 → Measure (Euc 1)),
      ODEMDEAssumptions g V s ∧ (∃ x μ, IsCompactFiniteMeasure μ ∧ g x μ ≠ 0) ∧
      (∃ μ, IsCompactFiniteMeasure μ ∧ V μ ≠ 0 ∧ V μ ≠ zeroVelPVF μ) ∧
      (∃ μ x, IsCompactFiniteMeasure μ ∧ s μ x ≠ 0) := by
  have he0_ne : e0 ≠ (0 : Euc 1) := fun h ↦ by simpa using congr_arg (fun z : Euc 1 ↦ z 0) h
  refine ⟨unitField, constVelPVF e0, clampSource,
    { isPVF := constVelPVF_isPVF e0, sublinear_V := constVelPVF_isSupportSublinear e0,
      lip_g := coupled_satisfies_repaired_assumptions.lip_g,
      lip_V := fun _ _ ↦ ⟨1, zero_lt_one, fun μ ν hμ hν _ _ ↦ by
        rw [velocityGWassOp_constVelPVF e0 hμ hν]; exact bot_le⟩,
      bound_s := coupled_satisfies_repaired_assumptions.bound_s,
      lip_s := coupled_satisfies_repaired_assumptions.lip_s,
      growth_g := coupled_satisfies_repaired_assumptions.growth_g },
    ⟨0, 0, isCompactFiniteMeasure_zero, by simp [unitField_apply]⟩,
    ⟨Measure.dirac 0, isCompactFiniteMeasure_dirac 0, fun h ↦ by
        have h1 : constVelPVF e0 (Measure.dirac 0) univ = 1 := by
          rw [constVelPVF, Measure.map_apply (by fun_prop) MeasurableSet.univ]; simp
        rw [h] at h1; simp at h1, fun h ↦ by
        have hev := congr_arg (fun ρ : Measure (TangentEuc 1) ↦ ρ {(0, e0)}) h
        rw [constVelPVF, zeroVelPVF_def, Measure.map_apply (by fun_prop)
          (measurableSet_singleton _), Measure.map_apply (by fun_prop) (measurableSet_singleton _),
          show (fun y : Euc 1 ↦ (y, e0)) ⁻¹' {((0 : Euc 1), e0)} = {0} by ext y; simp,
          show (fun y : Euc 1 ↦ (y, (0 : Euc 1))) ⁻¹' {((0 : Euc 1), e0)} = ∅ by
            ext y; simp [he0_ne.symm]] at hev; simp at hev⟩,
    ⟨0, e0, isCompactFiniteMeasure_zero, fun h ↦ by
      have h1 : clampSource 0 e0 univ = 1 := by simp [clampSource_def]
      rw [h] at h1; simp at h1⟩⟩

/-- Non-vacuity witness: `DiracGerm` and `IsCompatibleWithDiracGerm` are jointly inhabited. -/
theorem exists_DiracGerm_and_compatible_semigroup :
    ∃ (g : Euc 1 → Measure (Euc 1) → Euc 1) (V : Measure (Euc 1) → Measure (TangentEuc 1))
      (s : Measure (Euc 1) → Euc 1 → Measure (Euc 1))
      (S : ℝ → Euc 1 → Measure (Euc 1) → Euc 1 × Measure (Euc 1)) (γ : DiracGerm V),
      ODEMDEAssumptions g V s ∧ IsLipschitzSemigroupLiteral g V s 1 S ∧
      IsCompatibleWithDiracGerm γ 1 S := by
  let S : ℝ → Euc 1 → Measure (Euc 1) → Euc 1 × Measure (Euc 1) := fun t x μ ↦ (x + t • e0, μ)
  let γ : DiracGerm zeroVelPVF :=
    { horizon := fun _ ↦ 1, curve := fun μ _ ↦ μ,
      horizon_uniform_pos := fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ le_rfl⟩,
      lipschitz := fun μ hμ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by
        have := (isRationalDiscreteMeasure_isCompactFinite hμ).isFiniteMeasure; simp⟩,
      isSolution := fun μ hμ ↦ isMDESolution_iff.mpr
        ⟨rfl, fun _ _ ↦ ⟨isRationalDiscreteMeasure_isCompactFinite hμ, rfl⟩, fun f _ _ ↦
          ⟨Eventually.of_forall fun _ ↦ (integrable_and_integral_fderiv_zeroVelPVF f μ).1,
            by simp [(integrable_and_integral_fderiv_zeroVelPVF f μ).2],
            ac_const (∫ y, f y ∂μ) 0 1, Eventually.of_forall fun t ↦ by
              simpa [(integrable_and_integral_fderiv_zeroVelPVF f μ).2] using
                hasDerivAt_const t (∫ y, f y ∂μ)⟩⟩ }
  refine ⟨unitField, zeroVelPVF, zeroSource, S, γ,
    { isPVF := constVelPVF_isPVF 0, sublinear_V := constVelPVF_isSupportSublinear 0,
      lip_g := coupled_satisfies_repaired_assumptions.lip_g,
      lip_V := blowup_satisfies_literal_assumptions.lip_V,
      bound_s := blowup_satisfies_literal_assumptions.bound_s,
      lip_s := blowup_satisfies_literal_assumptions.lip_s,
      growth_g := coupled_satisfies_repaired_assumptions.growth_g },
    by convert constDrift_isLipschitzSemigroupLiteral e0 1 using 1; ext x μ; simp [unitField_apply],
    isCompatibleWithDiracGerm_iff.mpr fun _ _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ μ hμ _ _ _ _ _ ↦ by
      have := (isRationalDiscreteMeasure_isCompactFinite hμ).isFiniteMeasure
      dsimp only [S, γ]; rw [gWassDist_self]; positivity⟩⟩

/-- Constant unit Dirac source `s[μ, x] = δ₀` on `ℝ^1`. -/
def unitDiracSource (_ : Measure (Euc 1)) (_ : Euc 1) : Measure (Euc 1) := Measure.dirac (0 : Euc 1)
theorem unitDiracSource_def (μ : Measure (Euc 1)) (x : Euc 1) :
    unitDiracSource μ x = Measure.dirac (0 : Euc 1) := by rfl
/-- Any semigroup for `unitDiracSource` is incompatible with every zero-source `DiracGerm`. -/
theorem not_compatible_with_zero_source_germ_of_pos_source {T : ℝ} (hT : 0 < T) (Rbar : ℝ)
    (γ : DiracGerm zeroVelPVF) {S : ℝ → Euc 1 → Measure (Euc 1) → Euc 1 × Measure (Euc 1)}
    (hS : IsLipschitzSemigroupWith zeroField zeroVelPVF unitDiracSource T Rbar S) :
    ¬ IsCompatibleWithDiracGerm γ T S := by
  intro hcompat
  have h0_rat : IsRationalDiscreteMeasure (0 : Measure (Euc 1)) :=
    isRationalDiscreteMeasure_iff.mpr ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
  obtain ⟨δ, hδ, hhor⟩ := γ.horizon_uniform_pos 1 zero_lt_one
  obtain ⟨C, hC, hCbound⟩ := (isCompatibleWithDiracGerm_iff.mp hcompat) 1 zero_lt_one 1 zero_lt_one
  let t : ℝ := min (min T δ) (1 / (2 * C))
  have ht_pos : 0 < t := lt_min (lt_min hT hδ) (by positivity)
  have ht_T : t ∈ Icc 0 T := ⟨ht_pos.le, (min_le_left _ _).trans (min_le_left _ _)⟩
  have ht_δ : t ≤ γ.horizon 0 :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans (hhor 0 h0_rat (by simp))
  have hupper : gWassDist (S t 0 0).2 (γ.curve 0 t) ≤ C * t ^ 2 :=
    hCbound 0 (by simp) 0 h0_rat (by simp) (by simp) t ht_T ht_δ
  have hγ0 : γ.curve 0 t = 0 := by simpa [Measure.measure_univ_eq_zero] using
    ((isMDESolution_iff.mp (γ.isSolution 0 h0_rat)).2.1 t ⟨ht_pos.le, ht_δ⟩).2
  have hsol0 := (isLipschitzSemigroupWith_iff.mp hS).2.2.1 0 0 isCompactFiniteMeasure_zero
  have : IsFiniteMeasure (S t 0 0).2 :=
    ((isODEMDESolution_iff.mp hsol0).2.2.2.1.choose_spec.2 t ht_T).1.isFiniteMeasure
  let φ : ContDiffBump (0 : Euc 1) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hmass_ge : t ≤ (S t 0 0).2.real univ := by
    have hint_eq : ∫ y, φ y ∂(S t 0 0).2 = t := by
      rw [integral_constDirac_solution hT hsol0 φ φ.contDiff φ.hasCompactSupport ht_T,
        φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num)), mul_one]
    simpa [hint_eq] using integral_mono
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (integrable_const (μ := (S t 0 0).2) (1 : ℝ)) (fun _ ↦ φ.le_one)
  rw [hγ0, gWassDist_zero_right] at hupper
  have h3 : C * t ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans (by field_simp [hC.ne']; rfl)
  nlinarith [hmass_ge.trans hupper]

end
end
end Papers.arxiv_2203_14515
