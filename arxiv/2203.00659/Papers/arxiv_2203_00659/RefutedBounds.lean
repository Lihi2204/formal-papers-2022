module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih Yu Chang, "Generalized Hanson-Wright
   Inequality for Random Tensors", arXiv:2203.00659, https://arxiv.org/abs/2203.00659. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00659.TensorNorms
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Def
public import Mathlib.Probability.Independence.Basic
import PaperLib.Analysis.Matrix.SchattenNorm
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Disproofs and Non-Vacuity Witnesses for the Refuted Tail Bounds

This module formalizes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
non-vacuity witnesses and complete counterexample disproofs for the four irreparably false tail
inequalities in *Generalized Hanson-Wright Inequality for Random Tensors* (`arXiv:2203.00659v2`,
`Gen_HW_E_Prod_v2.tex`), using a nontrivial two-point probability space (`Fin 2` with
`counterexampleMeasure`) and deterministic `1 × 1` positive-definite tensors
`constScalarTensor c`.

## Main declarations

* Counterexample primitives: `counterexampleMeasure`, `counterexampleMeasure_def`,
  `isProbabilityMeasure_counterexampleMeasure`, `constScalarTensor`, `constScalarTensor_def`,
  `constScalarTensor_apply`.
* Theorem `\ref{thm:Generalized Tensor Chernoff Bound intro}`:
  `nonvacuity_generalizedTensorChernoffBound`, `not_generalizedTensorChernoffBound`.
* Lemma `\ref{lma:diag part tail bound}`:
  `nonvacuity_diagPartTailBound`, `not_diagPartTailBound`.
* Lemma `\ref{lma:coup part tail bound}`:
  `nonvacuity_coupPartTailBound`, `not_coupPartTailBound`.
* Theorem `\ref{thm:GHW Inequality}` (second inequality and end-to-end bound):
  `nonvacuity_generalizedHansonWrightBound`, `not_generalizedHansonWrightBound`,
  `not_generalizedHansonWrightBound_second_ineq`.

## Source correspondence

`Gen_HW_E_Prod_v2.tex` (`arXiv:2203.00659v2`):
* Theorem `\ref{thm:Generalized Tensor Chernoff Bound intro}` (lines 443–474):
  `nonvacuity_generalizedTensorChernoffBound`, `not_generalizedTensorChernoffBound`.
* Lemma `\ref{lma:diag part tail bound}` (lines 587–612):
  `nonvacuity_diagPartTailBound`, `not_diagPartTailBound`.
* Lemma `\ref{lma:coup part tail bound}` (lines 834–876):
  `nonvacuity_coupPartTailBound`, `not_coupPartTailBound`.
* Second inequality and end-to-end bound of Theorem `\ref{thm:GHW Inequality}`
  (lines 142–224, 913–921): `nonvacuity_generalizedHansonWrightBound`,
  `not_generalizedHansonWrightBound`, `not_generalizedHansonWrightBound_second_ineq`.

## Formalization notes

See `Papers/arxiv-2203.00659/README.md` (`## Refuted Key Results` and `## Formalization Notes`).
All four refuted claims fail unconditionally even on deterministic `1 × 1` positive-definite
scalar tensors over a nontrivial probability space, where the centering parameter `tensorXi`
vanishes identically and `C_Cher` cancels out.
-/

public section

namespace Papers.arxiv_2203_00659

open scoped Matrix ComplexOrder MatrixOrder ENNReal NNReal Topology

section CounterexamplePrimitives

/-- Fair two-point probability measure `(1 / 2) δ₀ + (1 / 2) δ₁` on `Fin 2`. -/
noncomputable def counterexampleMeasure : MeasureTheory.Measure (Fin 2) :=
  (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 0 +
    (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac 1

/-- Definitional expansion of `counterexampleMeasure`. -/
theorem counterexampleMeasure_def :
    counterexampleMeasure =
      (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (0 : Fin 2) +
        (1 / 2 : ℝ≥0∞) • MeasureTheory.Measure.dirac (1 : Fin 2) := by rfl

/-- `counterexampleMeasure` is a probability measure on the nontrivial space `Fin 2`. -/
theorem isProbabilityMeasure_counterexampleMeasure :
    MeasureTheory.IsProbabilityMeasure counterexampleMeasure := by
  refine ⟨?_⟩
  rw [counterexampleMeasure_def, add_apply, smul_apply, smul_apply,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ,
    MeasureTheory.Measure.dirac_apply' _ MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private noncomputable def counterexampleULiftMeasure.{u} :
    MeasureTheory.Measure (ULift.{u} (Fin 2)) :=
  counterexampleMeasure.map ULift.up

private lemma isProbabilityMeasure_counterexampleULiftMeasure.{u} :
    MeasureTheory.IsProbabilityMeasure counterexampleULiftMeasure.{u} := by
  have _hprob := isProbabilityMeasure_counterexampleMeasure
  refine ⟨?_⟩
  rw [counterexampleULiftMeasure,
    MeasureTheory.Measure.map_apply measurable_from_top MeasurableSet.univ, Set.preimage_univ,
    MeasureTheory.measure_univ]

private lemma nontrivial_ulift_fin2.{u} : Nontrivial (ULift.{u} (Fin 2)) :=
  ⟨⟨ULift.up 0, ULift.up 1, by simp⟩⟩

/-- Deterministic `1 × 1` scalar tensor with unique entry `(c : ℂ)`. -/
noncomputable def constScalarTensor (c : ℝ) :
    EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
  Matrix.diagonal (fun _ ↦ (c : ℂ))

/-- Definitional expansion of `constScalarTensor`. -/
theorem constScalarTensor_def (c : ℝ) :
    constScalarTensor c = Matrix.diagonal (fun _ ↦ (c : ℂ)) := by rfl

/-- Entrywise evaluation of `constScalarTensor`. -/
@[simp, grind =]
theorem constScalarTensor_apply (c : ℝ) (i j : ModeIdx (fun _ : Fin 1 ↦ 1)) :
    constScalarTensor c i j = (c : ℂ) := by
  rw [constScalarTensor_def, Subsingleton.elim i j, Matrix.diagonal_apply_eq]

private lemma constScalarTensor_eq_smul_one (c : ℝ) :
    constScalarTensor c =
      (c : ℂ) • (1 : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := by
  ext i j
  rw [constScalarTensor_apply, Subsingleton.elim i j, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one]

private lemma constScalarTensor_add (a b : ℝ) :
    constScalarTensor a + constScalarTensor b = constScalarTensor (a + b) := by
  ext i j; simp [Complex.ofReal_add]

private lemma constScalarTensor_mul (a b : ℝ) :
    constScalarTensor a * constScalarTensor b = constScalarTensor (a * b) := by
  rw [constScalarTensor_def, constScalarTensor_def, constScalarTensor_def,
    Matrix.diagonal_mul_diagonal]
  ext i j; simp [Complex.ofReal_mul]

private lemma constScalarTensor_comm (a : ℝ)
    (B : EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) :
    constScalarTensor a * B = B * constScalarTensor a := by
  rw [constScalarTensor_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]

private lemma constScalarTensor_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ x ∈ s, constScalarTensor (f x) = constScalarTensor (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ih, constScalarTensor_add]

private lemma constScalarTensor_isHermitian (c : ℝ) : (constScalarTensor c).IsHermitian := by
  rw [constScalarTensor_def, Matrix.isHermitian_diagonal_iff]
  intro i; exact Complex.conj_ofReal c

private lemma constScalarTensor_posSemidef {c : ℝ} (hc : 0 ≤ c) :
    (constScalarTensor c).PosSemidef := by
  rw [constScalarTensor_def, Matrix.posSemidef_diagonal_iff]
  intro i; exact Complex.zero_le_real.mpr hc

private lemma constScalarTensor_posDef {c : ℝ} (hc : 0 < c) : (constScalarTensor c).PosDef := by
  rw [constScalarTensor_def, Matrix.posDef_diagonal_iff]
  intro i; exact Complex.zero_lt_real.mpr hc

private lemma constScalarTensor_eigenvalues (c : ℝ) (i : ModeIdx (fun _ : Fin 1 ↦ 1)) :
    (constScalarTensor_isHermitian c).eigenvalues i = c := by
  have hH := constScalarTensor_isHermitian c
  have hv := hH.mulVec_eigenvectorBasis i
  have hmul : constScalarTensor c *ᵥ (hH.eigenvectorBasis i).ofLp =
      (c : ℂ) • (hH.eigenvectorBasis i).ofLp := by
    let v := (hH.eigenvectorBasis i).ofLp
    change constScalarTensor c *ᵥ v = (c : ℂ) • v
    rw [constScalarTensor_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
    intro h0
    have hnorm := hH.eigenvectorBasis.norm_eq_one i
    rw [show hH.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact (Complex.ofReal_injective (smul_left_injective ℂ hne (hmul.symm.trans hv))).symm

private lemma constScalarTensor_tensorLambdaMax (c : ℝ) :
    tensorLambdaMax (constScalarTensor c) = c := by
  rw [tensorLambdaMax_of_isHermitian (constScalarTensor_isHermitian c),
    Matrix.IsHermitian.maxEigenvalue_eq_sSup_range]
  have hrng : Set.range (constScalarTensor_isHermitian c).eigenvalues = {c} := by
    ext x; simp [constScalarTensor_eigenvalues, eq_comm]
  rw [hrng, csSup_singleton]

private lemma constScalarTensor_singularValue_zero {c : ℝ} (hc : 0 ≤ c) :
    tensorSingularValues (constScalarTensor c) 0 = c := by
  have hpsd := constScalarTensor_posSemidef hc
  have hcard : 0 < Fintype.card (ModeIdx (fun _ : Fin 1 ↦ 1)) := Fintype.card_pos
  have hsing := Matrix.singularValues_toEuclideanLin_of_posSemidef hpsd ⟨0, hcard⟩
  rw [tensorSingularValues_apply]
  change (constScalarTensor c).toEuclideanLin.singularValues
    (↑(⟨0, hcard⟩ : Fin (Fintype.card (ModeIdx (fun _ : Fin 1 ↦ 1)))) : ℕ) = c
  rw [hsing, ← Matrix.IsHermitian.maxEigenvalue_def,
    ← tensorLambdaMax_of_isHermitian hpsd.isHermitian, constScalarTensor_tensorLambdaMax]

private lemma constScalarTensor_kyFanNorm_one {c : ℝ} (hc : 0 ≤ c) :
    kyFanNorm 1 (constScalarTensor c) = c := by
  rw [kyFanNorm_eq_sum, Finset.sum_range_one, constScalarTensor_singularValue_zero hc]

private lemma integral_constScalarTensor_sv0 {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] {c : ℝ} (hc : 0 ≤ c) :
    ∫ _ω, tensorSingularValues (constScalarTensor c) 0 ∂P = c := by
  rw [constScalarTensor_singularValue_zero hc, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, smul_eq_mul, one_mul]

private lemma constScalarTensor_tensorXi {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (c : ℝ) :
    tensorXi P (fun _ ↦ constScalarTensor c) = 0 := by
  rw [tensorXi_def]; simp [MeasureTheory.probReal_univ]

private lemma iIndepFun_const {ι Ω : Type*} {β : ι → Type*}
    [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] (f : ∀ i, β i) :
    ProbabilityTheory.iIndepFun (fun i (_ : Ω) ↦ f i) P := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hmem : ∀ i ∈ S, f i ∈ sets i
  · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ f i) ⁻¹' sets i) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]; exact hmem
    have hprod : ∏ i ∈ S, P ((fun _ : Ω ↦ f i) ⁻¹' sets i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        have hpre : (fun _ : Ω ↦ f i) ⁻¹' sets i = Set.univ := by ext ω; simp [hmem i hi]
        rw [hpre, MeasureTheory.measure_univ]
    rw [hinter, hprod, MeasureTheory.measure_univ]
  · push Not at hmem
    rcases hmem with ⟨i₀, hi₀, hnot⟩
    have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ f i) ⁻¹' sets i) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_empty_iff_false, iff_false,
        not_forall]; exact ⟨i₀, hi₀, hnot⟩
    have hpre₀ : (fun _ : Ω ↦ f i₀) ⁻¹' sets i₀ = ∅ := by ext ω; simp [hnot]
    rw [hinter, Finset.prod_eq_zero hi₀ (by rw [hpre₀, MeasureTheory.measure_empty]),
      MeasureTheory.measure_empty]

private lemma not_one_le_sInf_Ioi {f : ℝ → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hnn : ∀ t, 0 < t → 0 ≤ f t) (hlt : f t₀ < 1) (hle : 1 ≤ sInf (f '' Set.Ioi 0)) : False :=
  have hbdd : BddBelow (f '' Set.Ioi (0 : ℝ)) := ⟨0, fun _ ⟨t, ht, hy⟩ ↦ hy ▸ hnn t ht⟩
  (hle.trans (csInf_le hbdd ⟨t₀, ht₀, rfl⟩)).not_gt hlt

private lemma sInf_Ioi_eq_zero_of_eq_two_exp (f : ℝ → ℝ) (a₁ a₂ r₁ r₂ : ℝ)
    (hf : ∀ t : ℝ, f t = a₁ * Real.exp (r₁ * t) + a₂ * Real.exp (r₂ * t))
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hr₁ : r₁ < 0) (hr₂ : r₂ < 0) :
    sInf (f '' Set.Ioi 0) = 0 := by
  have hnonneg : ∀ t : ℝ, 0 < t → 0 ≤ f t := fun t _ ↦ by rw [hf]; positivity
  have htend : Filter.Tendsto f Filter.atTop (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg hr₁)).const_mul a₁
    have h2 := (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_id.const_mul_atTop_of_neg hr₂)).const_mul a₂
    simpa [Function.comp_def] using (h1.add h2).congr fun t ↦ (hf t).symm
  have hne : (f '' Set.Ioi (0 : ℝ)).Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
  refine le_antisymm ?_ (le_csInf hne fun y ⟨t, ht, hy⟩ ↦ hy ▸ hnonneg t ht)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  rcases ((Filter.eventually_gt_atTop (0 : ℝ)).and
    (htend.eventually_lt_const hε)).exists with ⟨t, ht, hft⟩
  have hbdd : BddBelow (f '' Set.Ioi (0 : ℝ)) := ⟨0, fun y ⟨s, hs, hy⟩ ↦ hy ▸ hnonneg s hs⟩
  exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans_lt (by linarith)

private lemma tensorPolyEval_zero_one {M : ℕ} {I : Fin M → ℕ} (H : EinsteinTensor I I ℂ) :
    tensorPolyEval ![0, 1] H = H := by
  rw [tensorPolyEval_def, Fin.sum_univ_two]; simp

private lemma card_filter_ne_fin {n : ℕ} (i : Fin n) :
    (Finset.univ.filter (fun l : Fin n ↦ l ≠ i)).card = n - 1 := by
  have hfilt : Finset.univ.filter (fun l : Fin n ↦ l ≠ i) = Finset.univ.erase i := by
    ext l; simp [Finset.mem_erase]
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

private lemma sum_coupling_constScalarTensor {n : ℕ} (c : ℝ) :
    ∑ _p : { p : Fin n × Fin n // p.1 ≠ p.2 }, constScalarTensor c =
      constScalarTensor (((n * (n - 1) : ℕ) : ℝ) * c) := by
  rw [constScalarTensor_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 2
  let e : { p : Fin n × Fin n // p.1 ≠ p.2 } ≃ Σ i : Fin n, { l : Fin n // l ≠ i } :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.1), q.2.2.symm⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_subtype, card_filter_ne_fin, Finset.sum_const, Finset.card_fin,
    smul_eq_mul]

private lemma sInf_diag_const_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ} (hn3 : 3 ≤ n) (C_Cher : ℝ) :
    sInf ((fun t : ℝ ↦ Real.exp (- ((n : ℝ) * t) / 2) *
      ∑ _i : Fin n, ((1 : ℝ) / (n : ℝ)) *
        (1 + (Real.exp ((n : ℝ) * (1 / (n : ℝ)) * t) - 1) *
            (∫ _ω, tensorSingularValues (constScalarTensor (1 / (n : ℝ))) 0 ∂P) +
          C_Cher * (Real.exp ((n : ℝ) * (1 / (n : ℝ)) * t) - 1) *
            tensorXi P (fun _ ↦ constScalarTensor (1 / (n : ℝ))))) '' Set.Ioi 0) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have h1_sub_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith [div_le_one_of_le₀ this hn_pos.le]
  refine sInf_Ioi_eq_zero_of_eq_two_exp _ (1 - 1 / (n : ℝ)) (1 / (n : ℝ))
    (-((n : ℝ) / 2)) (1 - (n : ℝ) / 2) (fun t ↦ ?_) h1_sub_nn (by positivity)
    (by linarith) (by linarith)
  rw [integral_constScalarTensor_sv0 P (by positivity), constScalarTensor_tensorXi P (1 / (n : ℝ))]
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hsimp1 : (n : ℝ) * (1 / (n : ℝ) *
      (1 + (Real.exp ((n : ℝ) * (1 / (n : ℝ)) * t) - 1) * (1 / (n : ℝ)))) =
      (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.exp t := by field_simp [hn_pos.ne']; ring
  have hexp : Real.exp (-((n : ℝ) / 2) * t) * Real.exp t = Real.exp ((1 - (n : ℝ) / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsimp1, show -((n : ℝ) * t) / 2 = -((n : ℝ) / 2) * t by ring]
  calc Real.exp (-((n : ℝ) / 2) * t) * ((1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.exp t)
      = (1 - 1 / (n : ℝ)) * Real.exp (-((n : ℝ) / 2) * t) +
          (1 / (n : ℝ)) * (Real.exp (-((n : ℝ) / 2) * t) * Real.exp t) := by ring
    _ = _ := by rw [hexp]

private lemma sInf_coup_const_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {n : ℕ} (hn2 : 2 ≤ n) (i : Fin n)
    {C_Cher D_2 θ_num : ℝ} (hD2 : 0 < D_2) (hθpos : 0 < θ_num)
    (hgap : ((n : ℝ) - 1) / (n : ℝ) < θ_num / (2 * D_2)) :
    sInf ((fun t : ℝ ↦ Real.exp (- (θ_num * t) / (2 * D_2)) *
      ∑ _l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i),
        ((1 : ℝ) / ((n : ℝ) - 1)) *
          (1 + (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) *
              (∫ _ω, tensorSingularValues (constScalarTensor (1 / (n : ℝ))) 0 ∂P) +
            C_Cher * (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) *
              tensorXi P (fun _ ↦ constScalarTensor (1 / (n : ℝ))))) '' Set.Ioi 0) = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have h1_sub_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith [div_le_one_of_le₀ this hn_pos.le]
  refine sInf_Ioi_eq_zero_of_eq_two_exp _ (1 - 1 / (n : ℝ)) (1 / (n : ℝ))
    (- (θ_num / (2 * D_2))) ((((n : ℝ) - 1) / (n : ℝ) - θ_num / (2 * D_2)))
    (fun t ↦ ?_) h1_sub_nn (by positivity)
    (neg_lt_zero.mpr (div_pos hθpos (by positivity))) (sub_lt_zero.mpr hgap)
  rw [integral_constScalarTensor_sv0 P (by positivity), constScalarTensor_tensorXi P (1 / (n : ℝ))]
  simp only [mul_zero, add_zero, Finset.sum_const, card_filter_ne_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsimp1 : ((n : ℝ) - 1) * (1 / ((n : ℝ) - 1) *
      (1 + (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) * (1 / (n : ℝ)))) =
      (1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * t) := by
    field_simp [hn1_pos.ne', hn_pos.ne']; ring
  have hexp :
      Real.exp (-(θ_num / (2 * D_2)) * t) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * t) =
        Real.exp ((((n : ℝ) - 1) / (n : ℝ) - θ_num / (2 * D_2)) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsimp1, show -(θ_num * t) / (2 * D_2) = -(θ_num / (2 * D_2)) * t by field_simp [hD2.ne']]
  calc Real.exp (-(θ_num / (2 * D_2)) * t) *
        ((1 - 1 / (n : ℝ)) + (1 / (n : ℝ)) * Real.exp (((n : ℝ) - 1) / (n : ℝ) * t))
      = (1 - 1 / (n : ℝ)) * Real.exp (-(θ_num / (2 * D_2)) * t) +
          (1 / (n : ℝ)) * (Real.exp (-(θ_num / (2 * D_2)) * t) *
            Real.exp (((n : ℝ) - 1) / (n : ℝ) * t)) := by ring
    _ = _ := by rw [hexp]

end CounterexamplePrimitives

section Claim1Chernoff

/-- Non-vacuity witness for Theorem `\ref{thm:Generalized Tensor Chernoff Bound intro}` on a
nontrivial probability space with deterministic `1 × 1` positive-definite tensors. -/
theorem nonvacuity_generalizedTensorChernoffBound.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (_ : Nontrivial Ω) (M : ℕ) (I : Fin M → ℕ)
      (_ : Nonempty (ModeIdx I)) (_ : MeasurableSpace (EinsteinTensor I I ℂ))
      (_ : BorelSpace (EinsteinTensor I I ℂ)) (m n s k : ℕ),
      1 ≤ M ∧ 1 ≤ m ∧ 1 ≤ n ∧ 1 ≤ s ∧ 1 ≤ k ∧ k ≤ Fintype.card (ModeIdx I) ∧
        ∃ (a : Fin (n + 1) → ℝ) (X : Fin m → Ω → EinsteinTensor I I ℂ) (R θ : ℝ),
          (∀ l : Fin (n + 1), 0 ≤ a l) ∧ a ⟨n, Nat.lt_succ_self n⟩ ≠ 0 ∧
          (∀ j, Measurable (X j)) ∧ ProbabilityTheory.iIndepFun X P ∧
          (∀ j ω, (X j ω).PosSemidef) ∧ 0 < R ∧ 0 < θ ∧
          (∀ j, ∀ᵐ ω ∂P, tensorLambdaMax (X j ω) ≤ R) ∧
          (∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P,
            NormedSpace.exp (t • (tensorPolyEval a (∑ j : Fin m, X j ω)) ^ s) ≤
              (tensorPolyEval a (NormedSpace.exp (t • ∑ j : Fin m, X j ω))) ^ s) := by
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  refine ⟨ULift.{u} (Fin 2), inferInstance, counterexampleULiftMeasure.{u}, inferInstance,
    nontrivial_ulift_fin2.{u}, 1, (fun _ : Fin 1 ↦ 1), inferInstance, inferInstance, hB, 1, 1, 1, 1,
    le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by simp,
    ![0, 1], (fun _ _ ↦ constScalarTensor (1 / 2)), (1 / 2), (1 / 2),
    fun l ↦ by fin_cases l <;> norm_num, by norm_num,
    fun _ ↦ measurable_const, iIndepFun_const counterexampleULiftMeasure.{u} _,
    fun _ _ ↦ constScalarTensor_posSemidef (by norm_num), by norm_num, by norm_num,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [constScalarTensor_tensorLambdaMax],
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [tensorPolyEval_zero_one]⟩

/-- Disproof of Theorem `\ref{thm:Generalized Tensor Chernoff Bound intro}`: even on deterministic
`1 × 1` positive-definite tensors where `tensorXi = 0` and `C_Cher` cancels out, no constant
`C_Cher` can make the claimed tail inequality hold. -/
theorem not_generalizedTensorChernoffBound.{u} :
    ¬ ∃ C_Cher : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] [Nontrivial Ω] (M : ℕ) (I : Fin M → ℕ)
        [Nonempty (ModeIdx I)] [MeasurableSpace (EinsteinTensor I I ℂ)]
        [BorelSpace (EinsteinTensor I I ℂ)] (m n s k : ℕ),
        1 ≤ M → 1 ≤ m → 1 ≤ n → 1 ≤ s → 1 ≤ k → k ≤ Fintype.card (ModeIdx I) →
        ∀ (a : Fin (n + 1) → ℝ), (∀ l : Fin (n + 1), 0 ≤ a l) → a ⟨n, Nat.lt_succ_self n⟩ ≠ 0 →
        ∀ (X : Fin m → Ω → EinsteinTensor I I ℂ), (∀ j, Measurable (X j)) →
        ProbabilityTheory.iIndepFun X P → (∀ j ω, (X j ω).PosSemidef) →
        ∀ (R θ : ℝ), 0 < R → 0 < θ → (∀ j, ∀ᵐ ω ∂P, tensorLambdaMax (X j ω) ≤ R) →
        (∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P,
          NormedSpace.exp (t • (tensorPolyEval a (∑ j : Fin m, X j ω)) ^ s) ≤
            (tensorPolyEval a (NormedSpace.exp (t • ∑ j : Fin m, X j ω))) ^ s) →
        (P {ω | θ ≤ kyFanNorm k ((tensorPolyEval a (∑ j : Fin m, X j ω)) ^ s)}).toReal ≤
          ((n : ℝ) + 1) ^ (s - 1) *
            sInf ((fun t : ℝ ↦ Real.exp (-θ * t) *
              ((k : ℝ) * a 0 ^ s +
                ∑ l : Fin n, ∑ j : Fin m,
                  ((k : ℝ) * a l.succ ^ ((l.succ : ℕ) * s) / (m : ℝ)) *
                    (1 + (Real.exp ((m : ℝ) * (l.succ : ℕ) * (s : ℝ) * R * t) - 1) *
                        (∫ ω, tensorSingularValues (X j ω) 0 ∂P) +
                      C_Cher * (Real.exp ((m : ℝ) * (l.succ : ℕ) * (s : ℝ) * R * t) - 1) *
                        tensorXi P (X j)))) '' Set.Ioi 0) := by
  rintro ⟨C_Cher, hbound⟩
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have _hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  have _hnt := nontrivial_ulift_fin2.{u}
  let X : Fin 1 → ULift.{u} (Fin 2) →
      EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    fun _ _ ↦ constScalarTensor (1 / 2)
  have hle := hbound (ULift.{u} (Fin 2)) counterexampleULiftMeasure.{u} 1 (fun _ : Fin 1 ↦ 1)
    1 1 1 1 le_rfl le_rfl le_rfl le_rfl le_rfl (by simp) ![0, 1]
    (fun l ↦ by fin_cases l <;> norm_num) (by norm_num) X
    (fun _ ↦ measurable_const) (iIndepFun_const counterexampleULiftMeasure.{u} _)
    (fun _ _ ↦ constScalarTensor_posSemidef (by norm_num)) (1 / 2) (1 / 2) (by norm_num)
    (by norm_num)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [X, constScalarTensor_tensorLambdaMax])
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [X, tensorPolyEval_zero_one])
  have hset : {ω | (1 / 2 : ℝ) ≤
      kyFanNorm 1 ((tensorPolyEval ![0, 1] (∑ j : Fin 1, X j ω)) ^ 1)} = Set.univ := by
    ext ω; simp [X, tensorPolyEval_zero_one, constScalarTensor_kyFanNorm_one]
  rw [hset, MeasureTheory.measure_univ, ENNReal.toReal_one] at hle
  have hsing : ∫ ω, tensorSingularValues (X 0 ω) 0 ∂counterexampleULiftMeasure.{u} = 1 / 2 :=
    integral_constScalarTensor_sv0 counterexampleULiftMeasure.{u} (by norm_num)
  have hxi : tensorXi counterexampleULiftMeasure.{u} (X 0) = 0 :=
    constScalarTensor_tensorXi counterexampleULiftMeasure.{u} (1 / 2)
  simp_rw [Fin.sum_univ_one, hsing, hxi] at hle
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, one_mul, div_one,
    Fin.succ_zero_eq_one, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, mul_zero, add_zero, zero_add] at hle
  refine not_one_le_sInf_Ioi (t₀ := (2 : ℝ)) (by norm_num) (fun t ht ↦ by
    have : 0 ≤ Real.exp ((1 / 2 : ℝ) * t) - 1 := sub_nonneg.mpr (Real.one_le_exp (by linarith))
    positivity) ?_ hle
  have hexp : Real.exp (-(1 / 2 : ℝ) * 2) * (1 + (Real.exp ((1 / 2 : ℝ) * 2) - 1) * (1 / 2)) =
      (1 / 2 : ℝ) * Real.exp (-1) + 1 / 2 := by
    have h1 : Real.exp (-(1 / 2 : ℝ) * 2) * Real.exp ((1 / 2 : ℝ) * 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (-(1 / 2 : ℝ) * 2) * (1 + (Real.exp ((1 / 2 : ℝ) * 2) - 1) * (1 / 2))
        = (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * 2) +
            (1 / 2 : ℝ) * (Real.exp (-(1 / 2 : ℝ) * 2) * Real.exp ((1 / 2 : ℝ) * 2)) := by ring
      _ = (1 / 2 : ℝ) * Real.exp (-1) + 1 / 2 := by rw [h1]; ring_nf
  rw [hexp]; have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith

end Claim1Chernoff

section Claim2Diag

/-- Non-vacuity witness for Lemma `\ref{lma:diag part tail bound}` on a nontrivial probability
space with independent deterministic `1 × 1` positive-definite tensors. -/
theorem nonvacuity_diagPartTailBound.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (_ : Nontrivial Ω) (M : ℕ) (I : Fin M → ℕ)
      (_ : Nonempty (ModeIdx I)) (_ : MeasurableSpace (EinsteinTensor I I ℂ))
      (_ : BorelSpace (EinsteinTensor I I ℂ)) (n j k : ℕ),
      1 ≤ M ∧ 1 ≤ n ∧ 1 ≤ j ∧ 1 ≤ k ∧ k ≤ Fintype.card (ModeIdx I) ∧
        ∃ (D : Fin n → Ω → EinsteinTensor I I ℂ) (aj θj R_d : ℝ),
          (∀ i, Measurable (D i)) ∧ ProbabilityTheory.iIndepFun D P ∧
          (∀ i ω, (D i ω).PosDef) ∧ aj ≠ 0 ∧ 0 < θj ∧ 0 < R_d ∧
          (∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P,
            NormedSpace.exp (t • (∑ i : Fin n, D i ω) ^ j) ≤
              (NormedSpace.exp (t • ∑ i : Fin n, D i ω)) ^ j) ∧
          (∀ i, ∀ᵐ ω ∂P, tensorLambdaMax (D i ω) ≤ R_d) := by
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  refine ⟨ULift.{u} (Fin 2), inferInstance, counterexampleULiftMeasure.{u}, inferInstance,
    nontrivial_ulift_fin2.{u}, 1, (fun _ : Fin 1 ↦ 1), inferInstance, inferInstance, hB, 2, 1, 1,
    le_rfl, by norm_num, le_rfl, le_rfl, by simp,
    (fun _ _ ↦ constScalarTensor (1 / 2)), 1, 2, (1 / 2),
    fun _ ↦ measurable_const, iIndepFun_const counterexampleULiftMeasure.{u} _,
    fun _ _ ↦ constScalarTensor_posDef (by norm_num), one_ne_zero, by norm_num, by norm_num,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [constScalarTensor_tensorLambdaMax]⟩

/-- Disproof of Lemma `\ref{lma:diag part tail bound}`: even on independent deterministic `1 × 1`
positive-definite tensors where `tensorXi = 0` and `C_Cher` cancels out, no constant `C_Cher`
can satisfy the stated diagonal tail bound. -/
theorem not_diagPartTailBound.{u} :
    ¬ ∃ C_Cher : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] [Nontrivial Ω] (M : ℕ) (I : Fin M → ℕ)
        [Nonempty (ModeIdx I)] [MeasurableSpace (EinsteinTensor I I ℂ)]
        [BorelSpace (EinsteinTensor I I ℂ)] (n j k : ℕ),
        1 ≤ M → 1 ≤ n → 1 ≤ j → 1 ≤ k → k ≤ Fintype.card (ModeIdx I) →
        ∀ (D : Fin n → Ω → EinsteinTensor I I ℂ), (∀ i, Measurable (D i)) →
        ProbabilityTheory.iIndepFun D P → (∀ i ω, (D i ω).PosDef) →
        ∀ (aj θj R_d : ℝ), aj ≠ 0 → 0 < θj → 0 < R_d →
        (∀ t : ℝ, 0 < t → ∀ᵐ ω ∂P,
          NormedSpace.exp (t • (∑ i : Fin n, D i ω) ^ j) ≤
            (NormedSpace.exp (t • ∑ i : Fin n, D i ω)) ^ j) →
        (∀ i, ∀ᵐ ω ∂P, tensorLambdaMax (D i ω) ≤ R_d) →
        (P {ω | θj / ((2 : ℝ) ^ j * |aj|) ≤ kyFanNorm k ((∑ i : Fin n, D i ω) ^ j)}).toReal ≤
          sInf ((fun t : ℝ ↦ Real.exp (- (θj * t) / ((2 : ℝ) ^ j * |aj|)) *
            ∑ i : Fin n, ((k : ℝ) / (n : ℝ)) *
              (1 + (Real.exp ((n : ℝ) * R_d * t) - 1) *
                  (∫ ω, tensorSingularValues (D i ω) 0 ∂P) +
                C_Cher * (Real.exp ((n : ℝ) * R_d * t) - 1) *
                  tensorXi P (D i))) '' Set.Ioi 0) := by
  rintro ⟨C_Cher, hbound⟩
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have _hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  have _hnt := nontrivial_ulift_fin2.{u}
  let D : Fin 2 → ULift.{u} (Fin 2) →
      EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    fun _ _ ↦ constScalarTensor (1 / 2)
  have hle := hbound (ULift.{u} (Fin 2)) counterexampleULiftMeasure.{u} 1 (fun _ : Fin 1 ↦ 1)
    2 1 1 le_rfl (by norm_num) le_rfl le_rfl (by simp) D
    (fun _ ↦ measurable_const) (iIndepFun_const counterexampleULiftMeasure.{u} _)
    (fun _ _ ↦ constScalarTensor_posDef (by norm_num)) 1 2 (1 / 2)
    one_ne_zero (by norm_num) (by norm_num)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [D, constScalarTensor_tensorLambdaMax])
  have hset : {ω | (2 : ℝ) / ((2 : ℝ) ^ 1 * |(1 : ℝ)|) ≤
      kyFanNorm 1 ((∑ i : Fin 2, D i ω) ^ 1)} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hsum : ∑ i : Fin 2, D i ω = constScalarTensor 1 := by
      rw [Fin.sum_univ_two]; simp only [D, constScalarTensor_add]; norm_num
    rw [hsum]; simp only [pow_one, abs_one, mul_one, constScalarTensor_kyFanNorm_one zero_le_one]
    norm_num
  rw [hset, MeasureTheory.measure_univ, ENNReal.toReal_one] at hle
  have hsing : ∀ i : Fin 2,
      ∫ ω, tensorSingularValues (D i ω) 0 ∂counterexampleULiftMeasure.{u} = 1 / 2 := fun _ ↦
    integral_constScalarTensor_sv0 counterexampleULiftMeasure.{u} (by norm_num)
  have hxi : ∀ i : Fin 2, tensorXi counterexampleULiftMeasure.{u} (D i) = 0 := fun _ ↦
    constScalarTensor_tensorXi counterexampleULiftMeasure.{u} (1 / 2)
  simp_rw [hsing, hxi, Fin.sum_univ_two] at hle
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_one, abs_one, mul_one, mul_zero, add_zero] at hle
  refine not_one_le_sInf_Ioi (t₀ := (1 : ℝ)) zero_lt_one (fun t ht ↦ by
    have : 0 ≤ Real.exp ((2 : ℝ) * (1 / 2 : ℝ) * t) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by linarith))
    positivity) ?_ hle
  have hexp : Real.exp (-(2 * (1 : ℝ)) / 2) *
      ((1 / 2 : ℝ) * (1 + (Real.exp ((2 : ℝ) * (1 / 2 : ℝ) * 1) - 1) * (1 / 2)) +
        (1 / 2 : ℝ) * (1 + (Real.exp ((2 : ℝ) * (1 / 2 : ℝ) * 1) - 1) * (1 / 2))) =
      (1 / 2 : ℝ) * Real.exp (-1) + 1 / 2 := by
    have h1 : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have harg1 : -(2 * (1 : ℝ)) / 2 = -1 := by ring
    have harg2 : (2 : ℝ) * (1 / 2 : ℝ) * 1 = 1 := by ring
    rw [harg1, harg2]
    calc Real.exp (-1 : ℝ) * ((1 / 2 : ℝ) * (1 + (Real.exp 1 - 1) * (1 / 2)) +
          (1 / 2 : ℝ) * (1 + (Real.exp 1 - 1) * (1 / 2)))
        = (1 / 2 : ℝ) * Real.exp (-1 : ℝ) +
            (1 / 2 : ℝ) * (Real.exp (-1 : ℝ) * Real.exp 1) := by ring
      _ = (1 / 2 : ℝ) * Real.exp (-1) + 1 / 2 := by rw [h1, mul_one]
  rw [hexp]; have : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num); linarith

end Claim2Diag

section Claim3Coupling

/-- Non-vacuity witness for Lemma `\ref{lma:coup part tail bound}` on a nontrivial probability
space with independent deterministic `1 × 1` positive-definite tensors. -/
theorem nonvacuity_coupPartTailBound.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (_ : Nontrivial Ω) (M : ℕ) (I : Fin M → ℕ)
      (_ : Nonempty (ModeIdx I)) (_ : MeasurableSpace (EinsteinTensor I I ℂ))
      (_ : BorelSpace (EinsteinTensor I I ℂ)) (n j k : ℕ),
      1 ≤ M ∧ 2 ≤ n ∧ 1 ≤ j ∧ 1 ≤ k ∧ k ≤ Fintype.card (ModeIdx I) ∧
        ∃ (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ)
          (R_c : ℝ) (K : Fin n → ℝ) (aj θj : ℝ),
          (∀ i, Measurable (X i)) ∧ ProbabilityTheory.iIndepFun X P ∧
          (∀ i ω, (X i ω).PosDef) ∧ (∀ i l, (A i l).IsHermitian) ∧
          (∀ (ω : Ω) (p : { p : Fin n × Fin n // p.1 ≠ p.2 }),
            (couplingTensorTerm (fun r ↦ X r ω) A p).PosDef) ∧
          (∀ i ω,
            X i ω * (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) =
              (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) * X i ω) ∧
          (∀ (i : Fin n) (t : ℝ), 0 < t → ∀ᵐ ω ∂P,
            NormedSpace.exp (t •
              (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) ^ j) ≤
              (NormedSpace.exp (t •
                ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω)) ^ j) ∧
          0 < R_c ∧ (∀ i l : Fin n, ∀ᵐ ω ∂P, tensorLambdaMax (A i l * X l ω) ≤ R_c) ∧
          (∀ i, 0 < K i) ∧ (∀ i ω, kyFanNorm k ((X i ω) ^ j) ≤ K i) ∧ aj ≠ 0 ∧ 0 < θj := by
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  refine ⟨ULift.{u} (Fin 2), inferInstance, counterexampleULiftMeasure.{u}, inferInstance,
    nontrivial_ulift_fin2.{u}, 1, (fun _ : Fin 1 ↦ 1), inferInstance, inferInstance, hB, 2, 1, 1,
    le_rfl, le_rfl, le_rfl, le_rfl, by simp,
    (fun _ _ ↦ constScalarTensor 1), (fun _ _ ↦ constScalarTensor (1 / 2)), (1 / 2),
    (fun _ ↦ 1), 1, 2,
    fun _ ↦ measurable_const, iIndepFun_const counterexampleULiftMeasure.{u} _,
    fun _ _ ↦ constScalarTensor_posDef zero_lt_one,
    fun _ _ ↦ constScalarTensor_isHermitian (1 / 2),
    fun _ _ ↦ by
      rw [couplingTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul]
      exact constScalarTensor_posDef (by norm_num),
    fun _ _ ↦ constScalarTensor_comm 1 _,
    fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp,
    by norm_num,
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [constScalarTensor_mul, mul_one, constScalarTensor_tensorLambdaMax],
    fun _ ↦ zero_lt_one,
    fun _ _ ↦ by rw [pow_one, constScalarTensor_kyFanNorm_one zero_le_one],
    one_ne_zero, by norm_num⟩

/-- Disproof of Lemma `\ref{lma:coup part tail bound}`: for any candidate constants `C_Cher`
and `D_2 > 0`, taking `n = ⌈D_2⌉₊ + 2` gives deterministic `1 × 1` positive-definite tensors
for which the coupling tail probability is `1` while the claimed bound evaluates to `0`. -/
theorem not_coupPartTailBound.{u} :
    ¬ ∃ C_Cher D_2 : ℝ, 0 < D_2 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] [Nontrivial Ω] (M : ℕ) (I : Fin M → ℕ)
        [Nonempty (ModeIdx I)] [MeasurableSpace (EinsteinTensor I I ℂ)]
        [BorelSpace (EinsteinTensor I I ℂ)] (n j k : ℕ),
        1 ≤ M → 2 ≤ n → 1 ≤ j → 1 ≤ k → k ≤ Fintype.card (ModeIdx I) →
        ∀ (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ),
        (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P →
        (∀ i ω, (X i ω).PosDef) → (∀ i l, (A i l).IsHermitian) →
        (∀ (ω : Ω) (p : { p : Fin n × Fin n // p.1 ≠ p.2 }),
          (couplingTensorTerm (fun r ↦ X r ω) A p).PosDef) →
        (∀ i ω,
          X i ω * (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) =
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) * X i ω) →
        (∀ (i : Fin n) (t : ℝ), 0 < t → ∀ᵐ ω ∂P,
          NormedSpace.exp (t •
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) ^ j) ≤
            (NormedSpace.exp (t •
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω)) ^ j) →
        ∀ (R_c : ℝ), 0 < R_c → (∀ i l : Fin n, ∀ᵐ ω ∂P, tensorLambdaMax (A i l * X l ω) ≤ R_c) →
        ∀ (K : Fin n → ℝ), (∀ i, 0 < K i) → (∀ i ω, kyFanNorm k ((X i ω) ^ j) ≤ K i) →
        ∀ (aj θj : ℝ), aj ≠ 0 → 0 < θj →
        (P {ω | (1 / (2 : ℝ) ^ j) * (θj / |aj|) ≤
          kyFanNorm k ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
            couplingTensorTerm (fun r ↦ X r ω) A p) ^ j)}).toReal ≤
          D_2 * ∑ i : Fin n, sInf ((fun t : ℝ ↦
            Real.exp (- (θj * t) / ((2 : ℝ) ^ j * (n : ℝ) ^ (j - 1) * |aj| * D_2 * K i)) *
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i),
                ((k : ℝ) / ((n : ℝ) - 1)) *
                  (1 + (Real.exp (((n : ℝ) - 1) * R_c * t) - 1) *
                      (∫ ω, tensorSingularValues (A i l * X l ω) 0 ∂P) +
                    C_Cher * (Real.exp (((n : ℝ) - 1) * R_c * t) - 1) *
                      tensorXi P (fun ω ↦ A i l * X l ω))) '' Set.Ioi 0) := by
  rintro ⟨C_Cher, D_2, hD2, hbound⟩
  let n : ℕ := Nat.ceil D_2 + 2
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt_D2 : D_2 < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil D_2) (by exact_mod_cast (by omega : Nat.ceil D_2 < n))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have _hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  have _hnt := nontrivial_ulift_fin2.{u}
  let X : Fin n → ULift.{u} (Fin 2) →
      EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    fun _ _ ↦ constScalarTensor 1
  let A : Fin n → Fin n → EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    fun _ _ ↦ constScalarTensor (1 / (n : ℝ))
  have hle := hbound (ULift.{u} (Fin 2)) counterexampleULiftMeasure.{u} 1 (fun _ : Fin 1 ↦ 1)
    n 1 1 le_rfl hn2 le_rfl le_rfl (by simp) X A
    (fun _ ↦ measurable_const) (iIndepFun_const counterexampleULiftMeasure.{u} _)
    (fun _ _ ↦ constScalarTensor_posDef zero_lt_one)
    (fun _ _ ↦ constScalarTensor_isHermitian (1 / (n : ℝ)))
    (fun _ _ ↦ by
      rw [couplingTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul]
      exact constScalarTensor_posDef (by positivity))
    (fun _ _ ↦ constScalarTensor_comm 1 _)
    (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp)
    (1 / (n : ℝ)) (by positivity)
    (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      simp [X, A, constScalarTensor_mul, constScalarTensor_tensorLambdaMax])
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    (fun _ _ ↦ by simp [X, constScalarTensor_kyFanNorm_one zero_le_one])
    1 (2 * ((n : ℝ) - 1)) one_ne_zero (by positivity)
  have hset : {ω | (1 / (2 : ℝ) ^ 1) * ((2 * ((n : ℝ) - 1)) / |(1 : ℝ)|) ≤
      kyFanNorm 1 ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        couplingTensorTerm (fun r ↦ X r ω) A p) ^ 1)} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, pow_one, abs_one, div_one]
    have hterm : ∀ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
        couplingTensorTerm (fun r ↦ X r ω) A p = constScalarTensor (1 / (n : ℝ)) := fun _ ↦ by
      simp [X, A, couplingTensorTerm_def, constScalarTensor_mul]
    simp_rw [hterm, sum_coupling_constScalarTensor]
    have hval : (((n * (n - 1) : ℕ) : ℝ) * (1 / (n : ℝ))) = (n : ℝ) - 1 := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hn_pos.ne']
    rw [hval, constScalarTensor_kyFanNorm_one hn1_pos.le]; linarith
  rw [hset, MeasureTheory.measure_univ, ENNReal.toReal_one] at hle
  have hmul : ∀ i l : Fin n,
      (fun ω ↦ A i l * X l ω) = fun _ ↦ constScalarTensor (1 / (n : ℝ)) := fun _ _ ↦ by
    ext ω a b; simp [X, A, constScalarTensor_mul]
  have hmul_pt : ∀ i l ω, A i l * X l ω = constScalarTensor (1 / (n : ℝ)) :=
    fun i l ω ↦ congr_fun (hmul i l) ω
  simp_rw [hmul, hmul_pt] at hle
  simp only [Nat.cast_one, Nat.sub_self, pow_zero, pow_one, abs_one, mul_one] at hle
  have hgap : ((n : ℝ) - 1) / (n : ℝ) < (2 * ((n : ℝ) - 1)) / (2 * D_2) := by
    rw [show (2 * ((n : ℝ) - 1)) / (2 * D_2) = ((n : ℝ) - 1) / D_2 by field_simp [hD2.ne']]
    exact div_lt_div_of_pos_left hn1_pos hD2 hn_gt_D2
  have hinf : ∀ i : Fin n,
      sInf ((fun t : ℝ ↦ Real.exp (-(2 * ((n : ℝ) - 1) * t) / (2 * D_2)) *
        ∑ _l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), (1 / ((n : ℝ) - 1)) *
          (1 + (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) *
              (∫ _ω, tensorSingularValues (constScalarTensor (1 / (n : ℝ))) 0
                ∂counterexampleULiftMeasure.{u}) +
            C_Cher * (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) *
              tensorXi counterexampleULiftMeasure.{u}
                (fun _ ↦ constScalarTensor (1 / (n : ℝ))))) '' Set.Ioi 0) = 0 := fun i ↦
    sInf_coup_const_eq_zero counterexampleULiftMeasure.{u} hn2 i (C_Cher := C_Cher) hD2
      (by positivity) hgap
  simp_rw [hinf] at hle
  simp only [Finset.sum_const_zero, mul_zero] at hle
  linarith

end Claim3Coupling

section Claim4GHW

/-- Non-vacuity witness for Theorem `\ref{thm:GHW Inequality}` on a nontrivial probability space
with independent deterministic `1 × 1` positive-definite tensors. -/
theorem nonvacuity_generalizedHansonWrightBound.{u} :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : MeasureTheory.Measure Ω)
      (_ : MeasureTheory.IsProbabilityMeasure P) (_ : Nontrivial Ω) (M : ℕ) (I : Fin M → ℕ)
      (_ : Nonempty (ModeIdx I)) (_ : MeasurableSpace (EinsteinTensor I I ℂ))
      (_ : BorelSpace (EinsteinTensor I I ℂ)) (n m k : ℕ),
      1 ≤ M ∧ 2 ≤ n ∧ 1 ≤ m ∧ 1 ≤ k ∧ k ≤ Fintype.card (ModeIdx I) ∧
        ∃ (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ)
          (R_d R_c : ℝ) (K : Fin n → Fin m → ℝ) (a : Fin (m + 1) → ℝ) (Θ : ℝ)
          (θ : Fin m → ℝ),
          (∀ i, Measurable (X i)) ∧ ProbabilityTheory.iIndepFun X P ∧
          (∀ i ω, (X i ω).PosDef) ∧ (∀ i l, (A i l).IsHermitian) ∧
          (∀ ω i, (diagTensorTerm (fun r ↦ X r ω) A i).PosDef) ∧
          (∀ (ω : Ω) (p : { p : Fin n × Fin n // p.1 ≠ p.2 }),
            (couplingTensorTerm (fun r ↦ X r ω) A p).PosDef) ∧
          (∀ i ω,
            X i ω * (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) =
              (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) * X i ω) ∧
          (∀ (i : Fin n) (j : Fin m) (t : ℝ), 0 < t → ∀ᵐ ω ∂P,
            NormedSpace.exp (t •
              (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) ^ (j.succ : ℕ)) ≤
              (NormedSpace.exp (t •
                ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω)) ^
                (j.succ : ℕ)) ∧
          0 < R_d ∧ 0 < R_c ∧
          (∀ i, ∀ᵐ ω ∂P, tensorLambdaMax (diagTensorTerm (fun r ↦ X r ω) A i) ≤ R_d) ∧
          (∀ i l : Fin n, i ≠ l → ∀ᵐ ω ∂P, tensorLambdaMax (A i l * X l ω) ≤ R_c) ∧
          (∀ i j, 0 < K i j) ∧ (∀ i j ω, kyFanNorm k ((X i ω) ^ (j.succ : ℕ)) ≤ K i j) ∧
          (∀ j : Fin m, a j.succ ≠ 0) ∧ (∀ j : Fin m, 0 < θ j) ∧
          Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j := by
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  refine ⟨ULift.{u} (Fin 2), inferInstance, counterexampleULiftMeasure.{u}, inferInstance,
    nontrivial_ulift_fin2.{u}, 1, (fun _ : Fin 1 ↦ 1), inferInstance, inferInstance, hB, 3, 1, 1,
    le_rfl, by norm_num, le_rfl, le_rfl, by simp,
    (fun _ _ ↦ constScalarTensor 1), (fun _ _ ↦ constScalarTensor (1 / 3)),
    (1 / 3), (1 / 3), (fun _ _ ↦ 1), ![0, 1], 3, (fun _ ↦ 3),
    fun _ ↦ measurable_const, iIndepFun_const counterexampleULiftMeasure.{u} _,
    fun _ _ ↦ constScalarTensor_posDef zero_lt_one,
    fun _ _ ↦ constScalarTensor_isHermitian (1 / 3),
    fun _ _ ↦ by
      rw [diagTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul]
      exact constScalarTensor_posDef (by norm_num),
    fun _ _ ↦ by
      rw [couplingTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul]
      exact constScalarTensor_posDef (by norm_num),
    fun _ _ ↦ constScalarTensor_comm 1 _,
    fun _ j _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by fin_cases j; simp,
    by norm_num, by norm_num,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [diagTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul, one_mul, mul_one,
        constScalarTensor_tensorLambdaMax],
    fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [constScalarTensor_mul, mul_one, constScalarTensor_tensorLambdaMax],
    fun _ _ ↦ zero_lt_one,
    fun _ j _ ↦ by fin_cases j; simp [constScalarTensor_kyFanNorm_one zero_le_one],
    fun j ↦ by fin_cases j; norm_num, fun _ ↦ by norm_num, by simp⟩

/-- Disproof of Theorem `\ref{thm:GHW Inequality}`: for any candidate constants `C_Cher` and
`D_2 > 0`, taking `n = ⌈2 D_2⌉₊ + 3` yields independent deterministic `1 × 1` positive-definite
tensors (also satisfying the diagonal exponential-power condition from Lemma
`\ref{lma:diag part tail bound}`) for which the tail probability is `1` while the claimed upper
bound evaluates to `0`. -/
theorem not_generalizedHansonWrightBound.{u} :
    ¬ ∃ C_Cher D_2 : ℝ, 0 < D_2 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] [Nontrivial Ω] (M : ℕ) (I : Fin M → ℕ)
        [Nonempty (ModeIdx I)] [MeasurableSpace (EinsteinTensor I I ℂ)]
        [BorelSpace (EinsteinTensor I I ℂ)] (n m k : ℕ),
        1 ≤ M → 2 ≤ n → 1 ≤ m → 1 ≤ k → k ≤ Fintype.card (ModeIdx I) →
        ∀ (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ),
        (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P →
        (∀ i ω, (X i ω).PosDef) → (∀ i l, (A i l).IsHermitian) →
        (∀ ω i, (diagTensorTerm (fun r ↦ X r ω) A i).PosDef) →
        (∀ (ω : Ω) (p : { p : Fin n × Fin n // p.1 ≠ p.2 }),
          (couplingTensorTerm (fun r ↦ X r ω) A p).PosDef) →
        (∀ i ω,
          X i ω * (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) =
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) * X i ω) →
        (∀ (i : Fin n) (j : Fin m) (t : ℝ), 0 < t → ∀ᵐ ω ∂P,
          NormedSpace.exp (t •
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) ^ (j.succ : ℕ)) ≤
            (NormedSpace.exp (t •
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω)) ^
              (j.succ : ℕ)) →
        ∀ (R_d R_c : ℝ), 0 < R_d → 0 < R_c →
        (∀ i, ∀ᵐ ω ∂P, tensorLambdaMax (diagTensorTerm (fun r ↦ X r ω) A i) ≤ R_d) →
        (∀ i l : Fin n, i ≠ l → ∀ᵐ ω ∂P, tensorLambdaMax (A i l * X l ω) ≤ R_c) →
        ∀ (K : Fin n → Fin m → ℝ), (∀ i j, 0 < K i j) →
        (∀ i j ω, kyFanNorm k ((X i ω) ^ (j.succ : ℕ)) ≤ K i j) →
        ∀ (a : Fin (m + 1) → ℝ), (∀ j : Fin m, a j.succ ≠ 0) →
        ∀ (Θ : ℝ) (θ : Fin m → ℝ), (∀ j : Fin m, 0 < θ j) →
        Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j →
        (P {ω | Θ ≤ kyFanNorm k (tensorPolyEval a (tensorQuadForm (fun r ↦ X r ω) A))}).toReal ≤
          (∑ j : Fin m, sInf ((fun t : ℝ ↦
            Real.exp (- (θ j * t) / ((2 : ℝ) ^ (j.succ : ℕ) * |a j.succ|)) *
              ∑ i : Fin n, ((k : ℝ) / (n : ℝ)) *
                (1 + (Real.exp ((n : ℝ) * R_d * t) - 1) *
                    (∫ ω, tensorSingularValues (diagTensorTerm (fun r ↦ X r ω) A i) 0 ∂P) +
                  C_Cher * (Real.exp ((n : ℝ) * R_d * t) - 1) *
                    tensorXi P (fun ω ↦ diagTensorTerm (fun r ↦ X r ω) A i))) '' Set.Ioi 0)) +
          ∑ j : Fin m, D_2 * ∑ i : Fin n, sInf ((fun t : ℝ ↦
            Real.exp (- (θ j * t) /
                ((2 : ℝ) ^ (j.succ : ℕ) * (n : ℝ) ^ (j : ℕ) * |a j.succ| * D_2 * K i j)) *
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i),
                ((k : ℝ) / ((n : ℝ) - 1)) *
                  (1 + (Real.exp (((n : ℝ) - 1) * R_c * t) - 1) *
                      (∫ ω, tensorSingularValues (A i l * X l ω) 0 ∂P) +
                    C_Cher * (Real.exp (((n : ℝ) - 1) * R_c * t) - 1) *
                      tensorXi P (fun ω ↦ A i l * X l ω))) '' Set.Ioi 0) := by
  rintro ⟨C_Cher, D_2, hD2, hbound⟩
  let n : ℕ := Nat.ceil (2 * D_2) + 3
  have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_gt_2D2 : 2 * D_2 < (n : ℝ) :=
    lt_of_le_of_lt (Nat.le_ceil (2 * D_2)) (by exact_mod_cast (by omega : Nat.ceil (2 * D_2) < n))
  let _mE := borel (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ)
  have _hB : BorelSpace (EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ) := ⟨rfl⟩
  have _hP := isProbabilityMeasure_counterexampleULiftMeasure.{u}
  have _hnt := nontrivial_ulift_fin2.{u}
  let X : Fin n → ULift.{u} (Fin 2) →
      EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    fun _ _ ↦ constScalarTensor 1
  let A : Fin n → Fin n → EinsteinTensor (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) ℂ :=
    fun _ _ ↦ constScalarTensor (1 / (n : ℝ))
  have hle := hbound (ULift.{u} (Fin 2)) counterexampleULiftMeasure.{u} 1 (fun _ : Fin 1 ↦ 1)
    n 1 1 le_rfl hn2 le_rfl le_rfl (by simp) X A
    (fun _ ↦ measurable_const) (iIndepFun_const counterexampleULiftMeasure.{u} _)
    (fun _ _ ↦ constScalarTensor_posDef zero_lt_one)
    (fun _ _ ↦ constScalarTensor_isHermitian (1 / (n : ℝ)))
    (fun _ _ ↦ by
      rw [diagTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul]
      exact constScalarTensor_posDef (by positivity))
    (fun _ _ ↦ by
      rw [couplingTensorTerm_def, constScalarTensor_mul, constScalarTensor_mul]
      exact constScalarTensor_posDef (by positivity))
    (fun _ _ ↦ constScalarTensor_comm 1 _)
    (fun _ j _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by fin_cases j; simp)
    (1 / (n : ℝ)) (1 / (n : ℝ)) (by positivity) (by positivity)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      simp [X, A, diagTensorTerm_def, constScalarTensor_mul, constScalarTensor_tensorLambdaMax])
    (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      simp [X, A, constScalarTensor_mul, constScalarTensor_tensorLambdaMax])
    (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (fun _ j _ ↦ by fin_cases j; simp [X, constScalarTensor_kyFanNorm_one zero_le_one])
    ![0, 1] (fun j ↦ by fin_cases j; exact one_ne_zero)
    (n : ℝ) (fun _ ↦ (n : ℝ)) (fun _ ↦ hn_pos) (by simp)
  have hset : {ω | (n : ℝ) ≤ kyFanNorm 1
      (tensorPolyEval ![0, 1] (tensorQuadForm (fun r ↦ X r ω) A))} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hquad : tensorQuadForm (fun r ↦ X r ω) A = constScalarTensor (n : ℝ) := by
      rw [tensorQuadForm_def]
      have hterm : ∀ i l : Fin n, X i ω * A i l * X l ω = constScalarTensor (1 / (n : ℝ)) :=
        fun _ _ ↦ by simp [X, A, constScalarTensor_mul]
      simp_rw [hterm, constScalarTensor_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1; rw [Fintype.card_fin]; field_simp [hn_pos.ne']
    rw [hquad, tensorPolyEval_zero_one, constScalarTensor_kyFanNorm_one hn_pos.le]
  rw [hset, MeasureTheory.measure_univ, ENNReal.toReal_one] at hle
  have hdiag : ∀ i : Fin n,
      (fun ω ↦ diagTensorTerm (fun r ↦ X r ω) A i) = fun _ ↦ constScalarTensor (1 / (n : ℝ)) :=
    fun _ ↦ by ext ω a b; simp [X, A, diagTensorTerm_def, constScalarTensor_mul]
  have hdiag_pt : ∀ i ω, diagTensorTerm (fun r ↦ X r ω) A i = constScalarTensor (1 / (n : ℝ)) :=
    fun i ω ↦ congr_fun (hdiag i) ω
  have hmul : ∀ i l : Fin n,
      (fun ω ↦ A i l * X l ω) = fun _ ↦ constScalarTensor (1 / (n : ℝ)) := fun _ _ ↦ by
    ext ω a b; simp [X, A, constScalarTensor_mul]
  have hmul_pt : ∀ i l ω, A i l * X l ω = constScalarTensor (1 / (n : ℝ)) :=
    fun i l ω ↦ congr_fun (hmul i l) ω
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at hle
  simp_rw [hdiag, hdiag_pt, hmul, hmul_pt] at hle
  simp only [Nat.cast_one, Fin.succ_zero_eq_one, Fin.val_one, Fin.val_zero, pow_one, pow_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, abs_one, mul_one] at hle
  have hgap : ((n : ℝ) - 1) / (n : ℝ) < (n : ℝ) / (2 * D_2) := by
    have hlt1 : ((n : ℝ) - 1) / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; linarith
    have hgt1 : 1 < (n : ℝ) / (2 * D_2) := by rw [one_lt_div (by positivity)]; exact hn_gt_2D2
    linarith
  have hcoup : ∀ i : Fin n,
      sInf ((fun t : ℝ ↦ Real.exp (-((n : ℝ) * t) / (2 * D_2)) *
        ∑ _l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), (1 / ((n : ℝ) - 1)) *
          (1 + (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) *
              (∫ _ω, tensorSingularValues (constScalarTensor (1 / (n : ℝ))) 0
                ∂counterexampleULiftMeasure.{u}) +
            C_Cher * (Real.exp (((n : ℝ) - 1) * (1 / (n : ℝ)) * t) - 1) *
              tensorXi counterexampleULiftMeasure.{u}
                (fun _ ↦ constScalarTensor (1 / (n : ℝ))))) '' Set.Ioi 0) = 0 := fun i ↦
    sInf_coup_const_eq_zero counterexampleULiftMeasure.{u} hn2 i (C_Cher := C_Cher) hD2 hn_pos hgap
  rw [sInf_diag_const_eq_zero counterexampleULiftMeasure.{u} hn3 C_Cher] at hle
  simp_rw [hcoup] at hle
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at hle
  linarith

/-- Disproof of the second inequality of Theorem `\ref{thm:GHW Inequality}` (bounding the
split diagonal-plus-coupling tail sum by the Chernoff-and-decoupling right-hand side). -/
theorem not_generalizedHansonWrightBound_second_ineq.{u} :
    ¬ ∃ C_Cher D_2 : ℝ, 0 < D_2 ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
        [MeasureTheory.IsProbabilityMeasure P] [Nontrivial Ω] (M : ℕ) (I : Fin M → ℕ)
        [Nonempty (ModeIdx I)] [MeasurableSpace (EinsteinTensor I I ℂ)]
        [BorelSpace (EinsteinTensor I I ℂ)] (n m k : ℕ),
        1 ≤ M → 2 ≤ n → 1 ≤ m → 1 ≤ k → k ≤ Fintype.card (ModeIdx I) →
        ∀ (X : Fin n → Ω → EinsteinTensor I I ℂ) (A : Fin n → Fin n → EinsteinTensor I I ℂ),
        (∀ i, Measurable (X i)) → ProbabilityTheory.iIndepFun X P →
        (∀ i ω, (X i ω).PosDef) → (∀ i l, (A i l).IsHermitian) →
        (∀ ω i, (diagTensorTerm (fun r ↦ X r ω) A i).PosDef) →
        (∀ (ω : Ω) (p : { p : Fin n × Fin n // p.1 ≠ p.2 }),
          (couplingTensorTerm (fun r ↦ X r ω) A p).PosDef) →
        (∀ i ω,
          X i ω * (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) =
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) * X i ω) →
        (∀ (i : Fin n) (j : Fin m) (t : ℝ), 0 < t → ∀ᵐ ω ∂P,
          NormedSpace.exp (t •
            (∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω) ^ (j.succ : ℕ)) ≤
            (NormedSpace.exp (t •
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i), A i l * X l ω)) ^
              (j.succ : ℕ)) →
        ∀ (R_d R_c : ℝ), 0 < R_d → 0 < R_c →
        (∀ i, ∀ᵐ ω ∂P, tensorLambdaMax (diagTensorTerm (fun r ↦ X r ω) A i) ≤ R_d) →
        (∀ i l : Fin n, i ≠ l → ∀ᵐ ω ∂P, tensorLambdaMax (A i l * X l ω) ≤ R_c) →
        ∀ (K : Fin n → Fin m → ℝ), (∀ i j, 0 < K i j) →
        (∀ i j ω, kyFanNorm k ((X i ω) ^ (j.succ : ℕ)) ≤ K i j) →
        ∀ (a : Fin (m + 1) → ℝ), (∀ j : Fin m, a j.succ ≠ 0) →
        ∀ (Θ : ℝ) (θ : Fin m → ℝ), (∀ j : Fin m, 0 < θ j) →
        Θ - |a 0| * (k : ℝ) = ∑ j : Fin m, θ j →
        (∑ j : Fin m,
          ((P {ω | (1 / (2 : ℝ) ^ (j.succ : ℕ)) * (θ j / |a j.succ|) ≤
              kyFanNorm k ((∑ i : Fin n, diagTensorTerm (fun r ↦ X r ω) A i) ^
                (j.succ : ℕ))}).toReal +
            (P {ω | (1 / (2 : ℝ) ^ (j.succ : ℕ)) * (θ j / |a j.succ|) ≤
              kyFanNorm k ((∑ p : { p : Fin n × Fin n // p.1 ≠ p.2 },
                couplingTensorTerm (fun r ↦ X r ω) A p) ^ (j.succ : ℕ))}).toReal)) ≤
          (∑ j : Fin m, sInf ((fun t : ℝ ↦
            Real.exp (- (θ j * t) / ((2 : ℝ) ^ (j.succ : ℕ) * |a j.succ|)) *
              ∑ i : Fin n, ((k : ℝ) / (n : ℝ)) *
                (1 + (Real.exp ((n : ℝ) * R_d * t) - 1) *
                    (∫ ω, tensorSingularValues (diagTensorTerm (fun r ↦ X r ω) A i) 0 ∂P) +
                  C_Cher * (Real.exp ((n : ℝ) * R_d * t) - 1) *
                    tensorXi P (fun ω ↦ diagTensorTerm (fun r ↦ X r ω) A i))) '' Set.Ioi 0)) +
          ∑ j : Fin m, D_2 * ∑ i : Fin n, sInf ((fun t : ℝ ↦
            Real.exp (- (θ j * t) /
                ((2 : ℝ) ^ (j.succ : ℕ) * (n : ℝ) ^ (j : ℕ) * |a j.succ| * D_2 * K i j)) *
              ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ l ≠ i),
                ((k : ℝ) / ((n : ℝ) - 1)) *
                  (1 + (Real.exp (((n : ℝ) - 1) * R_c * t) - 1) *
                      (∫ ω, tensorSingularValues (A i l * X l ω) 0 ∂P) +
                    C_Cher * (Real.exp (((n : ℝ) - 1) * R_c * t) - 1) *
                      tensorXi P (fun ω ↦ A i l * X l ω))) '' Set.Ioi 0) := by
  rintro ⟨C_Cher, D_2, hD2, hbound⟩
  refine not_generalizedHansonWrightBound.{u}
    ⟨C_Cher, D_2, hD2, fun Ω _ P _ _ M I _ _ _ n m k hM hn hm hk hkcard X A hXm hXi hXpd
      hAh hDpd hCpd hcomm hcoupExp R_d R_c hRd hRc hRdb hRcb K hKpos hKb a ha Θ θ hθ hΘ ↦ ?_⟩
  exact (prob_kyFanNorm_tensorPolyEval_ge_split_le (P := P) hm k a ha X A hθ hΘ hDpd hCpd).trans
    (hbound Ω P M I n m k hM hn hm hk hkcard X A hXm hXi hXpd hAh hDpd hCpd hcomm hcoupExp
      R_d R_c hRd hRc hRdb hRcb K hKpos hKb a ha Θ θ hθ hΘ)

end Claim4GHW

end Papers.arxiv_2203_00659
