module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "Finite Free Point
   Processes", arXiv:2205.00495 (v1), https://arxiv.org/abs/2205.00495. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00495.MultivariateCLT

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Gaussian Perturbation Formula and Reversal Conjugation

This module formalizes Corollary 4.3, and Lemma 4.4 of Section 4.2 in Adam W. Marcus, *Finite
Free Point Processes*
(`arXiv:2205.00495v1`), under standard Lean axioms:

1. **Quadratic-in-entries universality and additive perturbation formula for $q_{A, B}$**
   (`expect_transGenCharPoly_smul_of_indep_entries`, `expect_transGenCharPoly_smul_noise`,
   `expect_transGenCharPoly_perturbation_random`, `expect_transGenCharPoly_perturbation`).
2. **Reversal conjugation and master evolution of $p_{A, B}$**
   (`uOper_expBivarSeries_uOper_monomial_y`, `uOper_expBivarSeries_uOper_monomial_z`,
   `uOperY_uOperZ_expBivarSeries_eq_qThetaOper`, `integrable_coeff_transGenCharPoly_memLp`,
   `expect_genCharPoly_perturbation_smul`, `expect_genCharPoly_perturbation`,
   `isSymmetricUnitVarMatrix_zero_fin0`).

## Source correspondence

Corresponds to `main.super.tex` (`arXiv:2205.00495v1`):
- `\label{cor:formula}`, `\label{eq:qs}`: `expect_transGenCharPoly_smul_of_indep_entries`,
  `expect_transGenCharPoly_smul_noise`, `expect_transGenCharPoly_perturbation_random`,
  `expect_transGenCharPoly_perturbation`.
- `\label{lem:trans}`: `uOper_expBivarSeries_uOper_monomial_y`,
  `uOper_expBivarSeries_uOper_monomial_z`, `uOperY_uOperZ_expBivarSeries_eq_qThetaOper`,
  `expect_genCharPoly_perturbation_smul`, `expect_genCharPoly_perturbation`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2205_00495

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix NNReal Nat Polynomial Topology

/-! ### 1. Gaussian Stability, Quadratic Universality, and Perturbation Formula -/

section GaussianNoiseAndPerturbation

private theorem measurable_smul_pair {n₁ n₂ k : ℕ} (c₁ c₂ : ℝ) :
    Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      (c₁ • p.1, c₂ • p.2) :=
  (Measurable.of_eval_matrix _ fun _ _ ↦
    measurable_const.mul (Matrix.measurable_apply.comp measurable_fst)).prodMk
    (Measurable.of_eval_matrix _ fun _ _ ↦
      measurable_const.mul (Matrix.measurable_apply.comp measurable_snd))

private theorem measurable_matrix_mul_transpose_trace {m n : ℕ} :
    Measurable fun M : Matrix (Fin m) (Fin n) ℝ ↦ (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun _ _ ↦ Finset.measurable_sum _ fun _ _ ↦
    Matrix.measurable_apply.mul Matrix.measurable_apply

private noncomputable def gauss1DSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

private instance instIsProbGauss1DSeq : IsProbabilityMeasure gauss1DSeqMeasure := by
  dsimp [gauss1DSeqMeasure]; infer_instance

private theorem hasLaw_sum_range_gauss1D (j : ℕ) :
    HasLaw (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range j, v i) (gaussianReal 0 j) gauss1DSeqMeasure := by
  induction j with
  | zero => exact ⟨measurable_const.aemeasurable, by simp [gaussianReal_zero_var]⟩
  | succ j ih =>
    have hY : HasLaw (fun v : ℕ → ℝ ↦ v j) (gaussianReal 0 1) gauss1DSeqMeasure :=
      ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
    have hind0 := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      fun _ ↦ measurable_id).indepFun_finset₀ (Finset.range j) ({j} : Finset ℕ) (by simp)
      fun i ↦ (measurable_pi_apply i).aemeasurable
    dsimp only [id_eq] at hind0
    have hXY : IndepFun (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range j, v i) (fun v ↦ v j)
        gauss1DSeqMeasure := by
      have hc := hind0.comp
        (Finset.measurable_sum (Finset.univ : Finset (Finset.range j)) fun x _ ↦
          measurable_pi_apply x) (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩)
      have hL : ((fun u : Finset.range j → ℝ ↦ ∑ x : Finset.range j, u x) ∘
          fun (v : ℕ → ℝ) (x : Finset.range j) ↦ v x.1) =
          fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range j, v i := by
        ext v; dsimp only [Function.comp_apply]
        rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.range j) v]
      rwa [hL] at hc
    refine ⟨(Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable, ?_⟩
    have heq : (fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range (j + 1), v i) =
        ((fun v : ℕ → ℝ ↦ ∑ i ∈ Finset.range j, v i) + fun v ↦ v j) :=
      funext fun v ↦ Finset.sum_range_succ v j
    rw [heq, gaussianReal_add_gaussianReal_of_indepFun hXY ih hY, add_zero, Nat.cast_add,
      Nat.cast_one]

private theorem map_clt_gauss1D {m : ℕ} (hm : 1 ≤ m) :
    gauss1DSeqMeasure.map (fun v : ℕ → ℝ ↦ (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, v i) =
      gaussianReal 0 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlaw := (gaussianReal_const_mul (hasLaw_sum_range_gauss1D m) (Real.sqrt (m : ℝ))⁻¹).map_eq
  have hvar : NNReal.mk (((Real.sqrt (m : ℝ))⁻¹) ^ 2) (sq_nonneg _) * (m : ℝ≥0) = 1 := by
    ext; simp [inv_pow, Real.sq_sqrt hm_pos.le, hm_pos.ne']
  rw [mul_zero, hvar] at hlaw
  exact hlaw

private abbrev gaussIdx (n₁ n₂ k : ℕ) := (Fin n₁ × Fin k) ⊕ (Fin n₂ × Fin k)

private noncomputable def singleGaussPairMeasure (n₁ n₂ k : ℕ) : Measure (gaussIdx n₁ n₂ k → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

private instance instIsProbSingleGaussPair (n₁ n₂ k : ℕ) :
    IsProbabilityMeasure (singleGaussPairMeasure n₁ n₂ k) := by
  dsimp [singleGaussPairMeasure]; infer_instance

private noncomputable def gaussPairSeqMeasure (n₁ n₂ k : ℕ) :
    Measure (ℕ → gaussIdx n₁ n₂ k → ℝ) :=
  Measure.infinitePi fun _ ↦ singleGaussPairMeasure n₁ n₂ k

private instance instIsProbGaussPairSeq (n₁ n₂ k : ℕ) :
    IsProbabilityMeasure (gaussPairSeqMeasure n₁ n₂ k) := by
  dsimp [gaussPairSeqMeasure]; infer_instance

private def decodeFst {n₁ n₂ k : ℕ} (u : gaussIdx n₁ n₂ k → ℝ) : Matrix (Fin n₁) (Fin k) ℝ :=
  Matrix.of fun a b ↦ u (Sum.inl (a, b))

private def decodeSnd {n₁ n₂ k : ℕ} (u : gaussIdx n₁ n₂ k → ℝ) : Matrix (Fin n₂) (Fin k) ℝ :=
  Matrix.of fun a b ↦ u (Sum.inr (a, b))

private theorem measurable_decodePair (n₁ n₂ k : ℕ) :
    Measurable fun u : gaussIdx n₁ n₂ k → ℝ ↦ (decodeFst u, decodeSnd u) :=
  Measurable.prodMk
    (Measurable.of_eval_matrix _ fun a b ↦ measurable_pi_apply (Sum.inl (a, b)))
    (Measurable.of_eval_matrix _ fun a b ↦ measurable_pi_apply (Sum.inr (a, b)))

private theorem isSymmetricUnitVarMatrix_gauss_of_inj {m n : ℕ} {ι : Type*}
    (g : Fin m × Fin n → ι) (hg : Function.Injective g) :
    IsSymmetricUnitVarMatrix (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1)
      (fun u : ι → ℝ ↦ Matrix.of fun a b ↦ u (g (a, b))) := by
  have hid_coord : ∀ p : Fin m × Fin n,
      IdentDistrib (fun u : ι → ℝ ↦ u (g p)) id
        (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) (gaussianReal 0 1) := fun p ↦
    ⟨(measurable_pi_apply (g p)).aemeasurable, aemeasurable_id,
      (Measure.infinitePi_map_eval (fun _ : ι ↦ gaussianReal 0 1) (g p)).trans Measure.map_id.symm⟩
  have hneg : IdentDistrib id (fun x : ℝ ↦ -x) (gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨aemeasurable_id, measurable_neg.aemeasurable, Measure.map_id.trans ?_⟩
    have hm := (gaussianReal_map_neg (μ := 0) (v := 1)).symm
    rwa [neg_zero] at hm
  rw [isSymmetricUnitVarMatrix_def]
  refine ⟨(iIndepFun_infinitePi (P := fun _ : ι ↦ gaussianReal 0 1)
      fun _ : ι ↦ (measurable_id : Measurable (id : ℝ → ℝ))).precomp hg,
    fun p q ↦ (hid_coord p).trans (hid_coord q).symm,
    fun a b ↦ (hid_coord (a, b)).trans (hneg.trans ((hid_coord (a, b)).symm.comp measurable_neg)),
    fun a b ↦ (hid_coord (a, b)).variance_eq.trans (by simp [variance_id_gaussianReal]),
    fun a b q ↦ (hid_coord (a, b)).symm.memLp_snd
      (memLp_id_gaussianReal' (q : ℝ≥0∞) (ENNReal.natCast_ne_top q))⟩

private theorem indepFun_decodeFst_decodeSnd (n₁ n₂ k : ℕ) :
    IndepFun decodeFst decodeSnd (singleGaussPairMeasure n₁ n₂ k) := by
  let S₁ : Finset (gaussIdx n₁ n₂ k) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let S₂ : Finset (gaussIdx n₁ n₂ k) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hind0 := (iIndepFun_infinitePi (P := fun _ : gaussIdx n₁ n₂ k ↦ gaussianReal 0 1)
    fun _ ↦ measurable_id).indepFun_finset₀ S₁ S₂ (by simp [S₁, S₂, Finset.disjoint_left])
    fun i ↦ (measurable_pi_apply i).aemeasurable
  dsimp only [id_eq] at hind0
  exact hind0.comp
    (Measurable.of_eval_matrix (fun v : S₁ → ℝ ↦ Matrix.of fun a b ↦
      v ⟨Sum.inl (a, b), Finset.mem_map_of_mem _ (Finset.mem_univ (a, b))⟩)
      fun a b ↦ measurable_pi_apply _)
    (Measurable.of_eval_matrix (fun w : S₂ → ℝ ↦ Matrix.of fun a b ↦
      w ⟨Sum.inr (a, b), Finset.mem_map_of_mem _ (Finset.mem_univ (a, b))⟩)
      fun a b ↦ measurable_pi_apply _)

private theorem map_avgCoord_gaussPairSeq (n₁ n₂ k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (gaussPairSeqMeasure n₁ n₂ k).map
      (fun (ω : ℕ → gaussIdx n₁ n₂ k → ℝ) p ↦
        (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, ω i p) =
      singleGaussPairMeasure n₁ n₂ k := by
  let μ₀ : ℕ × gaussIdx n₁ n₂ k → Measure ℝ := fun _ ↦ gaussianReal 0 1
  let e₁ := MeasurableEquiv.curry ℕ (gaussIdx n₁ n₂ k) ℝ
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : gaussIdx n₁ n₂ k × ℕ ↦ ℝ)
    (Equiv.prodComm ℕ (gaussIdx n₁ n₂ k))
  let e₃ := MeasurableEquiv.curry (gaussIdx n₁ n₂ k) ℕ ℝ
  let g : (gaussIdx n₁ n₂ k → ℕ → ℝ) → (gaussIdx n₁ n₂ k → ℝ) :=
    fun f p ↦ (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, f p i
  have hg_meas : Measurable g := Measurable.of_eval fun p ↦
    measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      (measurable_pi_apply i).comp (measurable_pi_apply p))
  have hcur₁ : (Measure.infinitePi μ₀).map e₁ = gaussPairSeqMeasure n₁ n₂ k :=
    Measure.infinitePi_map_curry fun _ _ ↦ gaussianReal 0 1
  have h1 : (gaussPairSeqMeasure n₁ n₂ k).map e₁.symm = Measure.infinitePi μ₀ := by
    rw [← hcur₁, Measure.map_map e₁.symm.measurable e₁.measurable, e₁.symm_comp_self,
      Measure.map_id]
  have h2 : (Measure.infinitePi μ₀).map e₂ =
      Measure.infinitePi (fun _ : gaussIdx n₁ n₂ k × ℕ ↦ gaussianReal 0 1) :=
    Measure.infinitePi_map_piCongrLeft (fun _ : gaussIdx n₁ n₂ k × ℕ ↦ gaussianReal 0 1)
      (Equiv.prodComm ℕ (gaussIdx n₁ n₂ k))
  have h3 : (Measure.infinitePi (fun _ : gaussIdx n₁ n₂ k × ℕ ↦ gaussianReal 0 1)).map e₃ =
      Measure.infinitePi (fun _ : gaussIdx n₁ n₂ k ↦ gauss1DSeqMeasure) :=
    Measure.infinitePi_map_curry fun _ _ ↦ gaussianReal 0 1
  have h4 : (Measure.infinitePi (fun _ : gaussIdx n₁ n₂ k ↦ gauss1DSeqMeasure)).map g =
      singleGaussPairMeasure n₁ n₂ k := by
    dsimp only [g]
    rw [Measure.infinitePi_map_pi _
      (f := fun _ (v : ℕ → ℝ) ↦ (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, v i)
      fun _ ↦ measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)]
    simp_rw [map_clt_gauss1D hm]; rfl
  have hcomp : (fun (ω : ℕ → gaussIdx n₁ n₂ k → ℝ) p ↦
      (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, ω i p) = g ∘ e₃ ∘ e₂ ∘ e₁.symm := rfl
  rw [hcomp, ← Measure.map_map hg_meas (e₃.measurable.comp (e₂.measurable.comp e₁.symm.measurable)),
    ← Measure.map_map e₃.measurable (e₂.measurable.comp e₁.symm.measurable),
    ← Measure.map_map e₂.measurable e₁.symm.measurable, h1, h2, h3, h4]

private theorem measurable_coeff_transGenCharPoly (n₁ n₂ k : ℕ) (e : Fin 3 →₀ ℕ) :
    Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      (transGenCharPoly p.1 p.2).coeff e := by
  classical
  by_cases he : ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      e = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := he
    simp_rw [fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
      coeff_transGenCharPoly_minor p.1 p.2 hr hs hrs, minorSumCoeff_def]
    refine Finset.measurable_sum _ fun I₁ hI₁ ↦ Finset.measurable_sum _ fun I₂ hI₂ ↦
      Finset.measurable_sum _ fun K hK ↦ ?_
    have hr' : I₁.card = r := (Finset.mem_powersetCard.mp hI₁).2
    have hs' : I₂.card = s := (Finset.mem_powersetCard.mp hI₂).2
    have hk' : K.card = r + s := (Finset.mem_powersetCard.mp hK).2
    have hcard : I₁.card + I₂.card = K.card := by omega
    simp_rw [stackedMinor_def, dite_eq_left hcard, Matrix.det_apply']
    refine (Finset.measurable_sum _ fun π _ ↦ measurable_const.mul
      (Finset.measurable_prod _ fun j _ ↦ ?_)).pow_const 2
    cases π j using Fin.addCases with
    | left a =>
      simp only [stackedMatrix_apply, Fin.append_left]
      exact Matrix.measurable_apply.comp measurable_fst
    | right b =>
      simp only [stackedMatrix_apply, Fin.append_right]
      exact Matrix.measurable_apply.comp measurable_snd
  · rw [show (fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
        (transGenCharPoly p.1 p.2).coeff e) = fun _ ↦ 0 from funext fun p ↦
      MvPolynomial.notMem_support_iff.mp fun hm ↦ he (mem_support_transGenCharPoly hm)]
    exact measurable_const

private theorem expect_transGenCharPoly_smul_singleGaussPair (n₁ n₂ k : ℕ) (a b : ℝ) :
    expectMvPoly (singleGaussPairMeasure n₁ n₂ k)
      (fun u ↦ transGenCharPoly (a • decodeFst u) (b • decodeSnd u)) =
      bivarSeriesDiffApply (expBivarSeries (a ^ 2) (b ^ 2)) (monomialXYZ k n₁ n₂) := by
  let P := gaussPairSeqMeasure n₁ n₂ k
  let S := singleGaussPairMeasure n₁ n₂ k
  let A : ℕ → (ℕ → gaussIdx n₁ n₂ k → ℝ) → Matrix (Fin n₁) (Fin k) ℝ :=
    fun i ω ↦ a • decodeFst (ω i)
  let B : ℕ → (ℕ → gaussIdx n₁ n₂ k → ℝ) → Matrix (Fin n₂) (Fin k) ℝ :=
    fun i ω ↦ b • decodeSnd (ω i)
  have hpair_meas : Measurable fun u : gaussIdx n₁ n₂ k → ℝ ↦ (a • decodeFst u, b • decodeSnd u) :=
    (measurable_smul_pair a b).comp (measurable_decodePair n₁ n₂ k)
  have h_indep : iIndepFun (fun i ω ↦ (A i ω, B i ω)) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ S) fun _ ↦ hpair_meas
  have h_eval : ∀ i : ℕ, P.map (fun ω ↦ ω i) = S := fun i ↦ Measure.infinitePi_map_eval _ i
  have h_iid : ∀ i, IdentDistrib (fun ω ↦ (A i ω, B i ω)) (fun ω ↦ (A 0 ω, B 0 ω)) P P := fun i ↦
    (IdentDistrib.mk (measurable_pi_apply i).aemeasurable (measurable_pi_apply 0).aemeasurable
      ((h_eval i).trans (h_eval 0).symm)).comp hpair_meas
  have hid0 : IdentDistrib (fun ω : ℕ → gaussIdx n₁ n₂ k → ℝ ↦ ω 0) id P S :=
    ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id, (h_eval 0).trans Measure.map_id.symm⟩
  have hFst_sym : IsSymmetricUnitVarMatrix S decodeFst :=
    isSymmetricUnitVarMatrix_gauss_of_inj Sum.inl Sum.inl_injective
  have hSnd_sym : IsSymmetricUnitVarMatrix S decodeSnd :=
    isSymmetricUnitVarMatrix_gauss_of_inj Sum.inr Sum.inr_injective
  have h_inv_S : IsJointSPMBiInvariant S (fun u ↦ a • decodeFst u) (fun u ↦ b • decodeSnd u) :=
    isJointSPMBiInvariant_smul
      (IsSPMBiInvariant.isJointSPMBiInvariant_of_indepFun
        (indepFun_decodeFst_decodeSnd n₁ n₂ k) hFst_sym.isSPMBiInvariant hSnd_sym.isSPMBiInvariant)
      a b
  have h_inv0 : IsJointSPMBiInvariant P (A 0) (B 0) := fun Q₁ hQ₁ Q₂ hQ₂ R hR ↦ by
    have hact : Measurable fun p : Matrix (Fin n₁) (Fin k) ℝ × Matrix (Fin n₂) (Fin k) ℝ ↦
        (Q₁ * p.1 * R, Q₂ * p.2 * R) := by
      refine Measurable.prodMk (Measurable.of_eval_matrix _ fun x y ↦ ?_)
        (Measurable.of_eval_matrix _ fun x y ↦ ?_) <;> simp only [Matrix.mul_apply]
      · exact Finset.measurable_sum _ fun u _ ↦ (Finset.measurable_sum _ fun v _ ↦
          measurable_const.mul (Matrix.measurable_apply.comp measurable_fst)).mul measurable_const
      · exact Finset.measurable_sum _ fun u _ ↦ (Finset.measurable_sum _ fun v _ ↦
          measurable_const.mul (Matrix.measurable_apply.comp measurable_snd)).mul measurable_const
    exact (hid0.comp hpair_meas).trans
      ((h_inv_S Q₁ hQ₁ Q₂ hQ₂ R hR).trans ((hid0.symm.comp hpair_meas).comp hact))
  have htr_S : ∀ {m : ℕ} (c : ℝ) (M : (gaussIdx n₁ n₂ k → ℝ) → Matrix (Fin m) (Fin k) ℝ),
      IsSymmetricUnitVarMatrix S M →
      ∫ u, ((c • M u) * (c • M u)ᵀ).trace ∂S = c ^ 2 * (m : ℝ) * (k : ℝ) := by
    intro m c M hM
    have hpt : (fun u ↦ ((c • M u) * (c • M u)ᵀ).trace) =
        fun u ↦ ∑ x : Fin m, ∑ y : Fin k, c ^ 2 * (M u x y) ^ 2 := by
      ext u; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hpt, integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
      (hM.memLp_entry x y 2).integrable_sq.const_mul _]
    have hrow : ∀ x : Fin m,
        ∫ u, (∑ y : Fin k, c ^ 2 * (M u x y) ^ 2) ∂S = (k : ℝ) * c ^ 2 := fun x ↦ by
      rw [integral_finsetSum _ fun y _ ↦ (hM.memLp_entry x y 2).integrable_sq.const_mul _]
      simp_rw [integral_const_mul, hM.integral_entry_sq_eq_one, mul_one]; simp
    simp_rw [hrow]; simp; ring
  have hA0_tr : ∫ ω, (A 0 ω * (A 0 ω)ᵀ).trace ∂P = a ^ 2 * (n₁ : ℝ) * (k : ℝ) :=
    (hid0.comp (measurable_matrix_mul_transpose_trace.comp
      ((Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply).comp
        (Measurable.of_eval_matrix _ fun x y ↦
          measurable_pi_apply (Sum.inl (x, y)))))).integral_eq.trans (htr_S a decodeFst hFst_sym)
  have hB0_tr : ∫ ω, (B 0 ω * (B 0 ω)ᵀ).trace ∂P = b ^ 2 * (n₂ : ℝ) * (k : ℝ) :=
    (hid0.comp (measurable_matrix_mul_transpose_trace.comp
      ((Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply).comp
        (Measurable.of_eval_matrix _ fun x y ↦
          measurable_pi_apply (Sum.inr (x, y)))))).integral_eq.trans (htr_S b decodeSnd hSnd_sym)
  ext e
  have hlim := tendsto_expect_transGenCharPoly_clt_iid h_indep h_iid h_inv0
    (fun x y ↦ ((hid0.symm.comp (measurable_pi_apply (Sum.inl (x, y)))).memLp_snd
      (hFst_sym.memLp_entry x y (2 * k))).const_mul a)
    (fun x y ↦ ((hid0.symm.comp (measurable_pi_apply (Sum.inr (x, y)))).memLp_snd
      (hSnd_sym.memLp_entry x y (2 * k))).const_mul b)
    hA0_tr hB0_tr e
  have hconst_ev :
      (fun m : ℕ ↦ (expectMvPoly P (fun ω ↦ transGenCharPoly (cltPartialSum A m ω)
        (cltPartialSum B m ω))).coeff e) =ᶠ[atTop]
      fun _ ↦ (expectMvPoly S (fun u ↦ transGenCharPoly (a • decodeFst u)
        (b • decodeSnd u))).coeff e := by
    filter_upwards [eventually_ge_atTop 1] with m hm
    let avg : (ℕ → gaussIdx n₁ n₂ k → ℝ) → (gaussIdx n₁ n₂ k → ℝ) :=
      fun ω p ↦ (Real.sqrt (m : ℝ))⁻¹ * ∑ i ∈ Finset.range m, ω i p
    have havg_meas : Measurable avg := Measurable.of_eval fun p ↦
      measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_pi_apply p).comp (measurable_pi_apply i))
    have hid_m : IdentDistrib (fun ω ↦ (cltPartialSum A m ω, cltPartialSum B m ω))
        (fun u ↦ (a • decodeFst u, b • decodeSnd u)) P S := by
      have hid_base : IdentDistrib avg id P S :=
        ⟨havg_meas.aemeasurable, aemeasurable_id,
          (map_avgCoord_gaussPairSeq n₁ n₂ k hm).trans Measure.map_id.symm⟩
      have hcomp := hid_base.comp hpair_meas
      have hL : ((fun u ↦ (a • decodeFst u, b • decodeSnd u)) ∘ avg) =
          fun ω ↦ (cltPartialSum A m ω, cltPartialSum B m ω) := by
        ext ω : 1; refine Prod.ext ?_ ?_
        · ext x y
          simp only [Function.comp_apply, avg, A, decodeFst, cltPartialSum_apply,
            Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · ext x y
          simp only [Function.comp_apply, avg, B, decodeSnd, cltPartialSum_apply,
            Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rwa [hL] at hcomp
    rw [expectMvPoly_congr_identDistrib hid_m (measurable_coeff_transGenCharPoly n₁ n₂ k)]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst_ev.symm) hlim

private theorem iIndepFun_sumElim_entries {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (h12 : IndepFun X₁ X₂ μ)
    (h1 : iIndepFun (fun (p : Fin n₁ × Fin k) ω ↦ X₁ ω p.1 p.2) μ)
    (h2 : iIndepFun (fun (q : Fin n₂ × Fin k) ω ↦ X₂ ω q.1 q.2) μ) :
    iIndepFun (Sum.elim (fun (p : Fin n₁ × Fin k) ω ↦ X₁ ω p.1 p.2)
      (fun (q : Fin n₂ × Fin k) ω ↦ X₂ ω q.1 q.2)) μ := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S₁ : Finset (Fin n₁ × Fin k) := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset (Fin n₂ × Fin k) := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_eq : S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x <;> simp [S₁, S₂]
  have hdisj : Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩)
      (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by simp [Finset.disjoint_left]
  let A₁ : Set (Matrix (Fin n₁) (Fin k) ℝ) :=
    ⋂ p ∈ S₁, (fun M : Matrix (Fin n₁) (Fin k) ℝ ↦ M p.1 p.2) ⁻¹' sets (Sum.inl p)
  let A₂ : Set (Matrix (Fin n₂) (Fin k) ℝ) :=
    ⋂ q ∈ S₂, (fun M : Matrix (Fin n₂) (Fin k) ℝ ↦ M q.1 q.2) ⁻¹' sets (Sum.inr q)
  have hA₁ : MeasurableSet A₁ := Finset.measurableSet_biInter S₁ fun p hp ↦
    Matrix.measurable_apply (hsets (Sum.inl p) (Finset.mem_preimage.mp hp))
  have hA₂ : MeasurableSet A₂ := Finset.measurableSet_biInter S₂ fun q hq ↦
    Matrix.measurable_apply (hsets (Sum.inr q) (Finset.mem_preimage.mp hq))
  have hinter : (⋂ x ∈ S, Sum.elim (fun (p : Fin n₁ × Fin k) ω ↦ X₁ ω p.1 p.2)
      (fun (q : Fin n₂ × Fin k) ω ↦ X₂ ω q.1 q.2) x ⁻¹' sets x) = X₁ ⁻¹' A₁ ∩ X₂ ⁻¹' A₂ := by
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, A₁, A₂, S₁, S₂,
      Finset.mem_preimage]
    exact ⟨fun h ↦ ⟨fun p hp ↦ h (Sum.inl p) hp, fun q hq ↦ h (Sum.inr q) hq⟩,
      fun ⟨ha, hb⟩ x hx ↦ by cases x with | inl p => exact ha p hx | inr q => exact hb q hx⟩
  rw [hinter, indepFun_iff_measure_inter_preimage_eq_mul.mp h12 A₁ A₂ hA₁ hA₂,
    show X₁ ⁻¹' A₁ = ⋂ p ∈ S₁, (fun ω ↦ X₁ ω p.1 p.2) ⁻¹' sets (Sum.inl p) by ext ω; simp [A₁],
    show X₂ ⁻¹' A₂ = ⋂ q ∈ S₂, (fun ω ↦ X₂ ω q.1 q.2) ⁻¹' sets (Sum.inr q) by ext ω; simp [A₂],
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp h1 S₁
      (fun p hp ↦ hsets (Sum.inl p) (Finset.mem_preimage.mp hp)),
    iIndepFun_iff_measure_inter_preimage_eq_mul.mp h2 S₂
      (fun q hq ↦ hsets (Sum.inr q) (Finset.mem_preimage.mp hq)),
    hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  rfl

private theorem integrable_and_integral_minorSumCoeff_indep_entries {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (h12 : IndepFun X₁ X₂ μ)
    (h1_indep : iIndepFun (fun (p : Fin n₁ × Fin k) ω ↦ X₁ ω p.1 p.2) μ)
    (h2_indep : iIndepFun (fun (q : Fin n₂ × Fin k) ω ↦ X₂ ω q.1 q.2) μ)
    (h1_lp : ∀ x y, MemLp (fun ω ↦ X₁ ω x y) 2 μ) (h2_lp : ∀ x y, MemLp (fun ω ↦ X₂ ω x y) 2 μ)
    (h1_mean : ∀ x y, ∫ ω, X₁ ω x y ∂μ = 0) (h2_mean : ∀ x y, ∫ ω, X₂ ω x y ∂μ = 0)
    (h1_sq : ∀ x y, ∫ ω, (X₁ ω x y) ^ 2 ∂μ = 1) (h2_sq : ∀ x y, ∫ ω, (X₂ ω x y) ^ 2 ∂μ = 1)
    (a b : ℝ) {r s : ℕ} (_hrs : r + s ≤ k) :
    Integrable (fun ω ↦ minorSumCoeff (a • X₁ ω) (b • X₂ ω) r s) μ ∧
      ∫ ω, minorSumCoeff (a • X₁ ω) (b • X₂ ω) r s ∂μ =
        (a ^ 2) ^ r * (b ^ 2) ^ s * (n₁.choose r : ℝ) * (n₂.choose s : ℝ) *
          (k.choose (r + s) : ℝ) * ((r + s) ! : ℝ) := by
  classical
  let allE : gaussIdx n₁ n₂ k → Ω → ℝ :=
    Sum.elim (fun p ω ↦ X₁ ω p.1 p.2) (fun q ω ↦ X₂ ω q.1 q.2)
  have hall_indep : iIndepFun allE μ := iIndepFun_sumElim_entries h12 h1_indep h2_indep
  have hall_lp : ∀ u, MemLp (allE u) 2 μ := fun u ↦ by
    cases u with | inl p => exact h1_lp p.1 p.2 | inr q => exact h2_lp q.1 q.2
  have hall_ae : ∀ u, AEMeasurable (allE u) μ := fun u ↦
    (hall_lp u).aestronglyMeasurable.aemeasurable
  have hall_mean : ∀ u, ∫ ω, allE u ω ∂μ = 0 := fun u ↦ by
    cases u with | inl p => exact h1_mean p.1 p.2 | inr q => exact h2_mean q.1 q.2
  have hall_sq : ∀ u, ∫ ω, (allE u ω) ^ 2 ∂μ = 1 := fun u ↦ by
    cases u with | inl p => exact h1_sq p.1 p.2 | inr q => exact h2_sq q.1 q.2
  simp_rw [minorSumCoeff_smul]
  have hminor_unit : ∀ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
      ∀ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
      ∀ K ∈ (Finset.univ : Finset (Fin k)).powersetCard (r + s),
        Integrable (fun ω ↦ (stackedMinor (X₁ ω) (X₂ ω) I₁ I₂ K) ^ 2) μ ∧
          ∫ ω, (stackedMinor (X₁ ω) (X₂ ω) I₁ I₂ K) ^ 2 ∂μ = ((r + s) ! : ℝ) := by
    intro I₁ hI₁ I₂ hI₂ K hK
    have h1 : I₁.card = r := (Finset.mem_powersetCard.mp hI₁).2
    have h2 : I₂.card = s := (Finset.mem_powersetCard.mp hI₂).2
    have h3 : K.card = r + s := (Finset.mem_powersetCard.mp hK).2
    have hK' : K.card = I₁.card + I₂.card := by omega
    let m := I₁.card + I₂.card
    have hm_rs : m = r + s := by omega
    let idx : Fin m → Fin m → gaussIdx n₁ n₂ k := fun i j ↦
      Fin.addCases (fun x ↦ Sum.inl (I₁.orderEmbOfFin rfl x, K.orderEmbOfFin hK' j))
        (fun y ↦ Sum.inr (I₂.orderEmbOfFin rfl y, K.orderEmbOfFin hK' j)) i
    have hidx_col : ∀ i j : Fin m,
        Sum.elim Prod.snd Prod.snd (idx i j) = K.orderEmbOfFin hK' j := fun i j ↦ by
      cases i using Fin.addCases <;> simp [idx]
    have hidx_inj : ∀ j : Fin m, Function.Injective fun i ↦ idx i j := fun j i₁ i₂ h ↦ by
      cases i₁ using Fin.addCases with
      | left x₁ =>
        cases i₂ using Fin.addCases with
        | left x₂ =>
          simp only [idx, Fin.addCases_left, Sum.inl.injEq, Prod.mk.injEq] at h
          exact congrArg (Fin.castAdd I₂.card) ((I₁.orderEmbOfFin rfl).injective h.1)
        | right y₂ => simp [idx] at h
      | right y₁ =>
        cases i₂ using Fin.addCases with
        | left x₂ => simp [idx] at h
        | right y₂ =>
          simp only [idx, Fin.addCases_right, Sum.inr.injEq, Prod.mk.injEq] at h
          exact congrArg (Fin.natAdd I₁.card) ((I₂.orderEmbOfFin rfl).injective h.1)
    have hmat_eq : ∀ (ω : Ω) (i j : Fin m),
        stackedMatrix (X₁ ω) (X₂ ω) I₁ I₂ K rfl rfl hK' i j = allE (idx i j) ω := fun ω i j ↦ by
      cases i using Fin.addCases <;> simp [stackedMatrix_apply, Fin.append_left, Fin.append_right,
        idx, allE]
    have hexp : ∀ ω, (stackedMinor (X₁ ω) (X₂ ω) I₁ I₂ K) ^ 2 =
        ∑ π₁ : Equiv.Perm (Fin m), ∑ π₂ : Equiv.Perm (Fin m),
          (((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤ) : ℝ)) *
            ∏ j : Fin m, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω) := fun ω ↦ by
      rw [stackedMinor_def, dite_eq_left hK'.symm, Matrix.det_apply', sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun π₁ _ ↦ Finset.sum_congr rfl fun π₂ _ ↦ ?_
      simp_rw [hmat_eq, Finset.prod_mul_distrib]; ring
    have hcol_one : ∀ (π₁ π₂ : Equiv.Perm (Fin m)) (j : Fin m),
        Integrable (fun ω ↦ allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω) μ ∧
          ∫ ω, allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω ∂μ =
            if π₁ j = π₂ j then 1 else 0 := fun π₁ π₂ j ↦ by
      refine ⟨(hall_lp (idx (π₁ j) j)).integrable_mul (hall_lp (idx (π₂ j) j)), ?_⟩
      split_ifs with heq
      · simp_rw [heq, ← sq]; exact hall_sq _
      · have hind := hall_indep.indepFun fun h ↦ heq (hidx_inj j h)
        change ∫ ω, (allE (idx (π₁ j) j) * allE (idx (π₂ j) j)) ω ∂μ = 0
        rw [hind.integral_mul_eq_mul_integral (hall_lp _).aestronglyMeasurable
          (hall_lp _).aestronglyMeasurable, hall_mean, hall_mean, mul_zero]
    have hprod : ∀ (π₁ π₂ : Equiv.Perm (Fin m)) (T : Finset (Fin m)),
        Integrable (fun ω ↦ ∏ j ∈ T, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω)) μ ∧
          ∫ ω, (∏ j ∈ T, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω)) ∂μ =
            ∏ j ∈ T, if π₁ j = π₂ j then (1 : ℝ) else 0 := by
      intro π₁ π₂ T; induction T using Finset.induction_on with
      | empty => simp
      | insert j₀ T hj₀ ih =>
        let S₀ : Finset (gaussIdx n₁ n₂ k) := {idx (π₁ j₀) j₀, idx (π₂ j₀) j₀}
        let ST : Finset (gaussIdx n₁ n₂ k) := T.biUnion fun j ↦ {idx (π₁ j) j, idx (π₂ j) j}
        have hdisj : Disjoint S₀ ST := by
          rw [Finset.disjoint_left]; intro u hu₀ huT
          obtain ⟨j, hjT, huj⟩ := Finset.mem_biUnion.mp huT
          have hc₀ : Sum.elim Prod.snd Prod.snd u = K.orderEmbOfFin hK' j₀ := by
            rcases Finset.mem_insert.mp hu₀ with rfl | h' <;>
              [exact hidx_col _ _; (rw [Finset.mem_singleton.mp h']; exact hidx_col _ _)]
          have hcT : Sum.elim Prod.snd Prod.snd u = K.orderEmbOfFin hK' j := by
            rcases Finset.mem_insert.mp huj with rfl | h' <;>
              [exact hidx_col _ _; (rw [Finset.mem_singleton.mp h']; exact hidx_col _ _)]
          exact hj₀ (((K.orderEmbOfFin hK').injective (hc₀.symm.trans hcT)) ▸ hjT)
        have hind0 := hall_indep.indepFun_finset₀ S₀ ST hdisj hall_ae
        let fT : (ST → ℝ) → ℝ := fun w ↦ ∏ j : T,
          w ⟨idx (π₁ j.1) j.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp⟩⟩ *
            w ⟨idx (π₂ j.1) j.1, Finset.mem_biUnion.mpr ⟨j.1, j.2, by simp⟩⟩
        let f₀ : (S₀ → ℝ) → ℝ := fun v ↦
          v ⟨idx (π₁ j₀) j₀, by simp [S₀]⟩ * v ⟨idx (π₂ j₀) j₀, by simp [S₀]⟩
        have hf₀ : Measurable f₀ := (measurable_pi_apply _).mul (measurable_pi_apply _)
        have hfT : Measurable fT := Finset.measurable_prod (Finset.univ : Finset T) fun _ _ ↦
          (measurable_pi_apply _).mul (measurable_pi_apply _)
        have hind_j : IndepFun (fun ω ↦ allE (idx (π₁ j₀) j₀) ω * allE (idx (π₂ j₀) j₀) ω)
            (fun ω ↦ ∏ j ∈ T, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω)) μ := by
          have hc := hind0.comp hf₀ hfT
          have hR : (fT ∘ fun ω (u : ST) ↦ allE u.1 ω) =
              fun ω ↦ ∏ j ∈ T, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω) := by
            ext ω; dsimp only [Function.comp_apply, fT]
            rw [Finset.univ_eq_attach,
              Finset.prod_attach T fun j ↦ allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω]
          rwa [hR] at hc
        have heq_ins :
            (fun ω ↦ ∏ j ∈ insert j₀ T, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω)) =
              ((fun ω ↦ allE (idx (π₁ j₀) j₀) ω * allE (idx (π₂ j₀) j₀) ω) *
                fun ω ↦ ∏ j ∈ T, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω)) :=
          funext fun ω ↦ Finset.prod_insert hj₀
        rw [heq_ins, Finset.prod_insert hj₀]
        exact ⟨hind_j.integrable_mul (hcol_one π₁ π₂ j₀).1 ih.1,
          (hind_j.integral_mul_eq_mul_integral (hcol_one π₁ π₂ j₀).1.aestronglyMeasurable
            ih.1.aestronglyMeasurable).trans (by rw [(hcol_one π₁ π₂ j₀).2, ih.2])⟩
    simp_rw [hexp]
    refine ⟨integrable_finsetSum _ fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦
      (hprod π₁ π₂ Finset.univ).1.const_mul _, ?_⟩
    rw [integral_finsetSum _ fun π₁ _ ↦ integrable_finsetSum _ fun π₂ _ ↦
      (hprod π₁ π₂ Finset.univ).1.const_mul _]
    have hsum_π₂ : ∀ π₁ : Equiv.Perm (Fin m),
        ∫ ω, (∑ π₂ : Equiv.Perm (Fin m),
          (((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₂ : ℤ) : ℝ)) *
            ∏ j : Fin m, (allE (idx (π₁ j) j) ω * allE (idx (π₂ j) j) ω)) ∂μ = 1 := fun π₁ ↦ by
      rw [integral_finsetSum _ fun π₂ _ ↦ (hprod π₁ π₂ Finset.univ).1.const_mul _,
        Finset.sum_eq_single π₁]
      · rw [integral_const_mul, (hprod π₁ π₁ Finset.univ).2]
        have hs : (((Equiv.Perm.sign π₁ : ℤ) : ℝ) * ((Equiv.Perm.sign π₁ : ℤ) : ℝ)) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h | h <;> simp [h]
        simp [hs]
      · intro π₂ _ hne
        rw [integral_const_mul, (hprod π₁ π₂ Finset.univ).2]
        have hex : ∃ j : Fin m, π₁ j ≠ π₂ j := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext fun j ↦ (hall j).symm)
        obtain ⟨j, hj⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), mul_zero]
      · simp
    simp_rw [hsum_π₂]; simp [Fintype.card_perm, Fintype.card_fin, hm_rs]
  have hint_unscaled : Integrable (fun ω ↦ minorSumCoeff (X₁ ω) (X₂ ω) r s) μ := by
    simp only [minorSumCoeff_def]
    exact integrable_finsetSum _ fun I₁ hI₁ ↦ integrable_finsetSum _ fun I₂ hI₂ ↦
      integrable_finsetSum _ fun K hK ↦ (hminor_unit I₁ hI₁ I₂ hI₂ K hK).1
  refine ⟨hint_unscaled.const_mul _, ?_⟩
  rw [integral_const_mul]; simp only [minorSumCoeff_def]
  rw [integral_finsetSum _ fun I₁ hI₁ ↦ integrable_finsetSum _ fun I₂ hI₂ ↦
    integrable_finsetSum _ fun K hK ↦ (hminor_unit I₁ hI₁ I₂ hI₂ K hK).1]
  have h1_sum : ∀ I₁ ∈ (Finset.univ : Finset (Fin n₁)).powersetCard r,
      ∫ ω, (∑ I₂ ∈ Finset.univ.powersetCard s,
        ∑ K ∈ Finset.univ.powersetCard (r + s), (stackedMinor (X₁ ω) (X₂ ω) I₁ I₂ K) ^ 2) ∂μ =
        (n₂.choose s : ℝ) * (k.choose (r + s) : ℝ) * ((r + s) ! : ℝ) := fun I₁ hI₁ ↦ by
    rw [integral_finsetSum _ fun I₂ hI₂ ↦ integrable_finsetSum _ fun K hK ↦
      (hminor_unit I₁ hI₁ I₂ hI₂ K hK).1]
    have h2_sum : ∀ I₂ ∈ (Finset.univ : Finset (Fin n₂)).powersetCard s,
        ∫ ω, (∑ K ∈ Finset.univ.powersetCard (r + s),
          (stackedMinor (X₁ ω) (X₂ ω) I₁ I₂ K) ^ 2) ∂μ =
          (k.choose (r + s) : ℝ) * ((r + s) ! : ℝ) := fun I₂ hI₂ ↦ by
      rw [integral_finsetSum _ fun K hK ↦ (hminor_unit I₁ hI₁ I₂ hI₂ K hK).1,
        Finset.sum_congr rfl fun K hK ↦ (hminor_unit I₁ hI₁ I₂ hI₂ K hK).2]
      simp [Finset.card_powersetCard]
    rw [Finset.sum_congr rfl h2_sum]; simp [Finset.card_powersetCard]; ring
  rw [Finset.sum_congr rfl h1_sum]; simp [Finset.card_powersetCard]; ring

/-- Quadratic-in-entries universality for the expected transformed generalized characteristic
polynomial: for any independent random matrices $X_1 \in \mathcal{M}_{n_1, k}(\mathbb{R})$ and
$X_2 \in \mathcal{M}_{n_2, k}(\mathbb{R})$ whose entries are mutually independent in $L^2(\mu)$
with mean $0$ and second moment $1$,
$\mathbb{E}[q_{a X_1, b X_2}] = e^{a^2 \partial_x \partial_y + b^2 \partial_x \partial_z}
\{x^k y^{n_1} z^{n_2}\}$. -/
theorem expect_transGenCharPoly_smul_of_indep_entries {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (h12 : IndepFun X₁ X₂ μ)
    (h1_indep : iIndepFun (fun (p : Fin n₁ × Fin k) ω ↦ X₁ ω p.1 p.2) μ)
    (h2_indep : iIndepFun (fun (q : Fin n₂ × Fin k) ω ↦ X₂ ω q.1 q.2) μ)
    (h1_lp : ∀ x y, MemLp (fun ω ↦ X₁ ω x y) 2 μ)
    (h2_lp : ∀ x y, MemLp (fun ω ↦ X₂ ω x y) 2 μ)
    (h1_mean : ∀ x y, ∫ ω, X₁ ω x y ∂μ = 0)
    (h2_mean : ∀ x y, ∫ ω, X₂ ω x y ∂μ = 0)
    (h1_sq : ∀ x y, ∫ ω, (X₁ ω x y) ^ 2 ∂μ = 1)
    (h2_sq : ∀ x y, ∫ ω, (X₂ ω x y) ^ 2 ∂μ = 1)
    (a b : ℝ) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (a • X₁ ω) (b • X₂ ω)) =
      bivarSeriesDiffApply (expBivarSeries (a ^ 2) (b ^ 2)) (monomialXYZ k n₁ n₂) := by
  rw [← expect_transGenCharPoly_smul_singleGaussPair n₁ n₂ k a b]
  let S := singleGaussPairMeasure n₁ n₂ k
  have hFst := isSymmetricUnitVarMatrix_gauss_of_inj (m := n₁) (n := k)
    (ι := gaussIdx n₁ n₂ k) Sum.inl Sum.inl_injective
  have hSnd := isSymmetricUnitVarMatrix_gauss_of_inj (m := n₂) (n := k)
    (ι := gaussIdx n₁ n₂ k) Sum.inr Sum.inr_injective
  ext e
  rw [coeff_expectMvPoly_of_support_subset μ (S := suppBound k n₁ n₂)
      (fun ω u hu ↦ MvPolynomial.notMem_support_iff.mp
        fun hm ↦ hu (support_transGenCharPoly_subset _ _ hm)),
    coeff_expectMvPoly_of_support_subset S (S := suppBound k n₁ n₂)
      (fun u v hv ↦ MvPolynomial.notMem_support_iff.mp
        fun hm ↦ hv (support_transGenCharPoly_subset _ _ hm))]
  by_cases he : ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      e = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := he
    simp_rw [coeff_transGenCharPoly_minor _ _ hr hs hrs]
    rw [(integrable_and_integral_minorSumCoeff_indep_entries h12 h1_indep h2_indep
        h1_lp h2_lp h1_mean h2_mean h1_sq h2_sq a b hrs).2,
      (integrable_and_integral_minorSumCoeff_indep_entries
        (indepFun_decodeFst_decodeSnd n₁ n₂ k) hFst.iIndepFun_entries hSnd.iIndepFun_entries
        (fun x y ↦ hFst.memLp_entry x y 2) (fun x y ↦ hSnd.memLp_entry x y 2)
        hFst.integral_entry_eq_zero hSnd.integral_entry_eq_zero
        hFst.integral_entry_sq_eq_one hSnd.integral_entry_sq_eq_one a b hrs).2]
  · have hz₁ : (fun ω ↦ (transGenCharPoly (a • X₁ ω) (b • X₂ ω)).coeff e) = fun _ ↦ 0 :=
      funext fun ω ↦ MvPolynomial.notMem_support_iff.mp fun hm ↦
        he (mem_support_transGenCharPoly hm)
    have hz₂ : (fun u ↦ (transGenCharPoly (a • decodeFst u) (b • decodeSnd u)).coeff e) =
        fun _ ↦ 0 := funext fun u ↦ MvPolynomial.notMem_support_iff.mp fun hm ↦
      he (mem_support_transGenCharPoly hm)
    simp [hz₁, hz₂]

/-- Expected transformed generalized characteristic polynomial of scaled symmetric unit-variance
noise: for independent random matrices $X_1 \in \mathcal{M}_{n_1, k}(\mathbb{R})$ and
$X_2 \in \mathcal{M}_{n_2, k}(\mathbb{R})$ satisfying `IsSymmetricUnitVarMatrix`,
$\mathbb{E}[q_{a X_1, b X_2}] = e^{a^2 \partial_x \partial_y + b^2 \partial_x \partial_z}
\{x^k y^{n_1} z^{n_2}\}$. -/
theorem expect_transGenCharPoly_smul_noise {n₁ n₂ k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) (a b : ℝ) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (a • X₁ ω) (b • X₂ ω)) =
      bivarSeriesDiffApply (expBivarSeries (a ^ 2) (b ^ 2)) (monomialXYZ k n₁ n₂) :=
  expect_transGenCharPoly_smul_of_indep_entries h12 hX₁.iIndepFun_entries hX₂.iIndepFun_entries
    (fun x y ↦ hX₁.memLp_entry x y 2) (fun x y ↦ hX₂.memLp_entry x y 2)
    hX₁.integral_entry_eq_zero hX₂.integral_entry_eq_zero
    hX₁.integral_entry_sq_eq_one hX₂.integral_entry_sq_eq_one a b

/-- Additive perturbation formula for random matrix pairs $(A, B)$ with $L^{2k}$ entries
independent of $(X_1, X_2)$:
$\mathbb{E}[q_{A + a X_1, B + b X_2}] =
e^{a^2 \partial_x \partial_y + b^2 \partial_x \partial_z}\{\mathbb{E}[q_{A, B}]\}$. -/
theorem expect_transGenCharPoly_perturbation_random {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {B X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hAB_X : IndepFun (fun ω ↦ (A ω, B ω)) (fun ω ↦ (X₁ ω, X₂ ω)) μ)
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ)
    (hA_lp : ∀ i j, MemLp (fun ω ↦ A ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hB_lp : ∀ i j, MemLp (fun ω ↦ B ω i j) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (a b : ℝ) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω + a • X₁ ω) (B ω + b • X₂ ω)) =
      bivarSeriesDiffApply (expBivarSeries (a ^ 2) (b ^ 2))
        (expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω) (B ω))) := by
  let P := expectMvPoly μ (fun ω ↦ transGenCharPoly (A ω) (B ω))
  let F := mvPolyToBivarPoly k n₁ n₂ P
  let G := mvPolyToBivarPoly k n₁ n₂
    (expectMvPoly μ (fun ω ↦ transGenCharPoly (a • X₁ ω) (b • X₂ ω)))
  have hAF : P = bivarPolyDiffApply F (monomialXYZ k n₁ n₂) :=
    (expect_transGenCharPoly_eq_bivarPolyDiffApply μ A B).symm
  have hCG : expectMvPoly μ (fun ω ↦ transGenCharPoly (a • X₁ ω) (b • X₂ ω)) =
      bivarPolyDiffApply G (monomialXYZ k n₁ n₂) :=
    (expect_transGenCharPoly_eq_bivarPolyDiffApply μ (fun ω ↦ a • X₁ ω) (fun ω ↦ b • X₂ ω)).symm
  have hconv := expect_transGenCharPoly_add_of_isSPMBiInvariant
    (hAB_X.comp measurable_id (measurable_smul_pair a b))
    (h12.comp (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply)
      (Measurable.of_eval_matrix _ fun _ _ ↦ measurable_const.mul Matrix.measurable_apply))
    (hX₁.isSPMBiInvariant.smul a) (hX₂.isSPMBiInvariant.smul b)
    hA_lp hB_lp
    (fun i j ↦ (hX₁.memLp_entry i j (2 * k)).const_mul a)
    (fun i j ↦ (hX₂.memLp_entry i j (2 * k)).const_mul b) hAF hCG
  rw [hconv, mul_comm F G, bivarPolyDiffApply_mul, ← hAF]
  have hP_supp : P.support ⊆ suppBound k n₁ n₂ := by
    intro e he
    rw [MvPolynomial.mem_support_iff, coeff_expectMvPoly_of_support_subset μ
      (S := suppBound k n₁ n₂) (fun ω u hu ↦ MvPolynomial.notMem_support_iff.mp
        fun hm ↦ hu (support_transGenCharPoly_subset _ _ hm))] at he
    by_contra hnot
    exact he (by
      rw [show (fun ω ↦ (transGenCharPoly (A ω) (B ω)).coeff e) = fun _ ↦ 0 from
        funext fun ω ↦ MvPolynomial.notMem_support_iff.mp
          fun hm ↦ hnot (support_transGenCharPoly_subset _ _ hm), integral_zero])
  have hd0 : P.degreeOf 0 ≤ k := MvPolynomial.degreeOf_le_iff.mpr fun e he ↦
    (mem_suppBound_iff.mp (hP_supp he)).1
  have hd1 : P.degreeOf 1 ≤ n₁ := MvPolynomial.degreeOf_le_iff.mpr fun e he ↦
    (mem_suppBound_iff.mp (hP_supp he)).2.1
  have hd2 : P.degreeOf 2 ≤ n₂ := MvPolynomial.degreeOf_le_iff.mpr fun e he ↦
    (mem_suppBound_iff.mp (hP_supp he)).2.2
  rw [bivarPolyDiffApply_eq_sum_of_le G hd1 hd2,
    bivarSeriesDiffApply_eq_sum_of_le (expBivarSeries (a ^ 2) (b ^ 2)) hd1 hd2]
  refine Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun s hs ↦ ?_
  have hr' : r ≤ n₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hs' : s ≤ n₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  by_cases hrs : r + s ≤ k
  · have hG_eq : bivarPolyDiffApply G (monomialXYZ k n₁ n₂) =
        bivarSeriesDiffApply (expBivarSeries (a ^ 2) (b ^ 2)) (monomialXYZ k n₁ n₂) :=
      hCG.symm.trans (expect_transGenCharPoly_smul_noise hX₁ hX₂ h12 a b)
    have hce := congrArg (fun Q ↦ Q.coeff (fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s))) hG_eq
    rw [coeff_bivarPolyDiffApply_monomialXYZ G hr' hs' hrs,
      coeff_bivarSeriesDiffApply_monomialXYZ _ hr' hs' hrs] at hce
    have hnz : (k.descFactorial (r + s) : ℝ) * (n₁.descFactorial r : ℝ) *
        (n₂.descFactorial s : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (Nat.descFactorial_pos.mpr hrs)
        (Nat.descFactorial_pos.mpr hr')) (Nat.descFactorial_pos.mpr hs')).ne'
    have hcoeff : G.coeff (fin2Exp r s) =
        MvPowerSeries.coeff (fin2Exp r s) (expBivarSeries (a ^ 2) (b ^ 2)) :=
      mul_right_cancel₀ hnz (by linear_combination hce)
    rw [hcoeff]
  · rw [dxdy_pow_dxdz_pow_eq_zero_of_lt (.inl (by omega)), smul_zero, smul_zero]

/-- Deterministic additive perturbation formula: for fixed matrices
$A \in \mathcal{M}_{n_1, k}(\mathbb{R})$ and $B \in \mathcal{M}_{n_2, k}(\mathbb{R})$ and
independent `IsSymmetricUnitVarMatrix` noise $(X_1, X_2)$,
$\mathbb{E}[q_{A + a X_1, B + b X_2}] =
e^{a^2 \partial_x \partial_y + b^2 \partial_x \partial_z}\{q_{A, B}\}$. -/
theorem expect_transGenCharPoly_perturbation {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) (a b : ℝ) :
    expectMvPoly μ (fun ω ↦ transGenCharPoly (A + a • X₁ ω) (B + b • X₂ ω)) =
      bivarSeriesDiffApply (expBivarSeries (a ^ 2) (b ^ 2)) (transGenCharPoly A B) := by
  have h := expect_transGenCharPoly_perturbation_random
    (indepFun_const_left (A, B) fun ω ↦ (X₁ ω, X₂ ω)) hX₁ hX₂ h12
    (fun i j ↦ memLp_const (A i j)) (fun i j ↦ memLp_const (B i j)) a b
  have hconst : expectMvPoly μ (fun _ : Ω ↦ transGenCharPoly A B) = transGenCharPoly A B := by
    ext e
    rw [coeff_expectMvPoly_of_support_subset μ (S := suppBound k n₁ n₂)
      (fun _ u hu ↦ MvPolynomial.notMem_support_iff.mp
        fun hm ↦ hu (support_transGenCharPoly_subset _ _ hm)), integral_const]
    simp
  rwa [hconst] at h

end GaussianNoiseAndPerturbation

/-! ### 2. Reversal Conjugation and Master Evolution of $p_{A, B}$ -/

section ReversalAndMasterEvolution

private theorem update_fin3Exp_one (i j m v : ℕ) : (fin3Exp i j m).update 1 v = fin3Exp i v m := by
  ext x; fin_cases x <;> simp

private theorem update_fin3Exp_two (i j m v : ℕ) : (fin3Exp i j m).update 2 v = fin3Exp i j v := by
  ext x; fin_cases x <;> simp

private theorem degreeOf_monomial_le (v : Fin 3) (e : Fin 3 →₀ ℕ) (c : ℝ) :
    (MvPolynomial.monomial e c).degreeOf v ≤ e v :=
  MvPolynomial.degreeOf_le_iff.mpr fun u hu ↦ by
    rw [MvPolynomial.support_monomial] at hu; split_ifs at hu <;> simp_all

private theorem uOper_one_fin3Exp {i j m s : ℕ} (hj : j ≤ s) (c : ℝ) :
    uOper 1 s (MvPolynomial.monomial (fin3Exp i j m) c) =
      MvPolynomial.monomial (fin3Exp i (s - j) m) c := by
  rw [uOper_monomial, fin3Exp_apply_one, ite_eq_left_iff.mpr (absurd hj), update_fin3Exp_one]

private theorem uOper_two_fin3Exp {i j m t : ℕ} (hm : m ≤ t) (c : ℝ) :
    uOper 2 t (MvPolynomial.monomial (fin3Exp i j m) c) =
      MvPolynomial.monomial (fin3Exp i j (t - m)) c := by
  rw [uOper_monomial, fin3Exp_apply_two, ite_eq_left_iff.mpr (absurd hm), update_fin3Exp_two]

/-- Monomial reversal conjugation in $y$: for $j \le s$,
$U^y_s\bigl(e^{\theta \partial_x \partial_y}\{U^y_s(c\, x^i y^j z^m)\}\bigr) =
(1 + \theta y \partial_x)^{s - j}\{c\, x^i y^j z^m\}$. -/
theorem uOper_expBivarSeries_uOper_monomial_y {i j m s : ℕ} (hj : j ≤ s) (θ c : ℝ) :
    uOper 1 s (bivarSeriesDiffApply (expBivarSeries θ 0)
      (uOper 1 s (MvPolynomial.monomial (fin3Exp i j m) c))) =
      ((1 + θ • yMulDx) ^ (s - j)) (MvPolynomial.monomial (fin3Exp i j m) c) := by
  have hd1 : (MvPolynomial.monomial (fin3Exp i (s - j) m) c).degreeOf 1 ≤ s - j := by
    simpa using degreeOf_monomial_le 1 (fin3Exp i (s - j) m) c
  have hd2 : (MvPolynomial.monomial (fin3Exp i (s - j) m) c).degreeOf 2 ≤ m := by
    simpa using degreeOf_monomial_le 2 (fin3Exp i (s - j) m) c
  rw [uOper_one_fin3Exp hj, bivarSeriesDiffApply_eq_sum_of_le (expBivarSeries θ 0) hd1 hd2,
    map_sum, one_add_smul_yMulDx_pow_monomial]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ s - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [Finset.sum_eq_single 0]
  · rw [coeff_expBivarSeries, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
      pow_zero, one_apply_eq_self, dxdy_pow_monomial, MvPolynomial.smul_monomial, smul_eq_mul,
      uOper_one_fin3Exp (by omega : s - j - r ≤ s), show s - (s - j - r) = j + r by omega]
    congr 1
    have hdf : ((s - j).descFactorial r : ℝ) = (r ! : ℝ) * ((s - j).choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (s - j) r
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hdf]; field_simp [hrf]
  · intro t _ ht0; rw [coeff_expBivarSeries, zero_pow ht0, zero_div, mul_zero, zero_smul]
  · simp

/-- Monomial reversal conjugation in $z$: for $m \le t$,
$U^z_t\bigl(e^{\theta \partial_x \partial_z}\{U^z_t(c\, x^i y^j z^m)\}\bigr) =
(1 + \theta z \partial_x)^{t - m}\{c\, x^i y^j z^m\}$. -/
theorem uOper_expBivarSeries_uOper_monomial_z {i j m t : ℕ} (hm : m ≤ t) (θ c : ℝ) :
    uOper 2 t (bivarSeriesDiffApply (expBivarSeries 0 θ)
      (uOper 2 t (MvPolynomial.monomial (fin3Exp i j m) c))) =
      ((1 + θ • zMulDx) ^ (t - m)) (MvPolynomial.monomial (fin3Exp i j m) c) := by
  have hd1 : (MvPolynomial.monomial (fin3Exp i j (t - m)) c).degreeOf 1 ≤ j := by
    simpa using degreeOf_monomial_le 1 (fin3Exp i j (t - m)) c
  have hd2 : (MvPolynomial.monomial (fin3Exp i j (t - m)) c).degreeOf 2 ≤ t - m := by
    simpa using degreeOf_monomial_le 2 (fin3Exp i j (t - m)) c
  rw [uOper_two_fin3Exp hm, bivarSeriesDiffApply_eq_sum_of_le (expBivarSeries 0 θ) hd1 hd2,
    Finset.sum_eq_single 0]
  · rw [map_sum, one_add_smul_zMulDx_pow_monomial]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ t - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [coeff_expBivarSeries, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      dxdz_pow_monomial, pow_zero, one_apply_eq_self, MvPolynomial.smul_monomial, smul_eq_mul,
      uOper_two_fin3Exp (by omega : t - m - r ≤ t), show t - (t - m - r) = m + r by omega]
    congr 1
    have hdf : ((t - m).descFactorial r : ℝ) = (r ! : ℝ) * ((t - m).choose r : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (t - m) r
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hdf]; field_simp [hrf]
  · intro r _ hr0
    exact Finset.sum_eq_zero fun s _ ↦ by
      rw [coeff_expBivarSeries, zero_pow hr0, zero_div, zero_mul, zero_smul]
  · simp

private theorem uOperZ_comm_expBivarSeries_y (t : ℕ) (θ : ℝ) (p : MvPolynomial (Fin 3) ℝ) :
    uOper 2 t (bivarSeriesDiffApply (expBivarSeries θ 0) p) =
      bivarSeriesDiffApply (expBivarSeries θ 0) (uOper 2 t p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial e c =>
    rw [eq_fin3Exp e]
    set i := e 0; set j := e 1; set m := e 2
    have hd1 : (MvPolynomial.monomial (fin3Exp i j m) c).degreeOf 1 ≤ j := by
      simpa using degreeOf_monomial_le 1 (fin3Exp i j m) c
    have hd2 : (MvPolynomial.monomial (fin3Exp i j m) c).degreeOf 2 ≤ m := by
      simpa using degreeOf_monomial_le 2 (fin3Exp i j m) c
    rw [bivarSeriesDiffApply_eq_sum_of_le (expBivarSeries θ 0) hd1 hd2, map_sum, uOper_monomial,
      fin3Exp_apply_two]
    split_ifs with hm
    · rw [update_fin3Exp_two]
      have hd1' : (MvPolynomial.monomial (fin3Exp i j (t - m)) c).degreeOf 1 ≤ j := by
        simpa using degreeOf_monomial_le 1 (fin3Exp i j (t - m)) c
      have hd2' : (MvPolynomial.monomial (fin3Exp i j (t - m)) c).degreeOf 2 ≤ t - m := by
        simpa using degreeOf_monomial_le 2 (fin3Exp i j (t - m)) c
      rw [bivarSeriesDiffApply_eq_sum_of_le (expBivarSeries θ 0) hd1' hd2']
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
      · simp [dxdy_pow_monomial, MvPolynomial.smul_monomial, uOper_monomial, hm,
          update_fin3Exp_two]
      · intro s _ hs0; rw [coeff_expBivarSeries, zero_pow hs0, zero_div, mul_zero, zero_smul]
      · simp
      · intro s _ hs0; rw [coeff_expBivarSeries, zero_pow hs0, zero_div, mul_zero, zero_smul]
      · simp
    · rw [map_zero]; refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Finset.sum_eq_single 0]
      · simp [dxdy_pow_monomial, MvPolynomial.smul_monomial, uOper_monomial, hm]
      · intro s _ hs0; rw [coeff_expBivarSeries, zero_pow hs0, zero_div, mul_zero, zero_smul]
      · simp

/-- Reversal conjugation of the bivariate heat operator: for any polynomial
$p \in \mathbb{R}[x, y, z]$ of $y$-degree at most $n_1$ and $z$-degree at most $n_2$,
$U^y_{n_1} U^z_{n_2}\bigl(e^{\theta \partial_x \partial_y + \theta \partial_x \partial_z}
\{U^y_{n_1} U^z_{n_2} p\}\bigr) = Q^\theta_{n_1, n_2}\{p\}$. -/
theorem uOperY_uOperZ_expBivarSeries_eq_qThetaOper {n₁ n₂ : ℕ} (θ : ℝ)
    {p : MvPolynomial (Fin 3) ℝ} (h1 : p.degreeOf 1 ≤ n₁) (h2 : p.degreeOf 2 ≤ n₂) :
    uOperY n₁ (uOperZ n₂ (bivarSeriesDiffApply (expBivarSeries θ θ) (uOperY n₁ (uOperZ n₂ p)))) =
      qThetaOper n₁ n₂ θ p := by
  classical
  have hexp : expBivarSeries θ θ = expBivarSeries θ 0 * expBivarSeries 0 θ := by
    simpa using (expBivarSeries_add θ 0 0 θ).symm
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he1 : e 1 ≤ n₁ := (MvPolynomial.degreeOf_le_iff.mp h1) e he
  have he2 : e 2 ≤ n₂ := (MvPolynomial.degreeOf_le_iff.mp h2) e he
  set c := p.coeff e; rw [eq_fin3Exp e]; set i := e 0; set j := e 1; set m := e 2
  rw [hexp, bivarSeriesDiffApply_mul, uOperZ_comm_expBivarSeries_y, uOperY_uOperZ_comm n₁ n₂
    (MvPolynomial.monomial (fin3Exp i j m) c), uOper_one_fin3Exp he1,
    uOper_expBivarSeries_uOper_monomial_z he2, one_add_smul_zMulDx_pow_monomial,
    qThetaOper_monomial, fin3Exp_apply_one, fin3Exp_apply_two,
    one_add_smul_zMulDx_pow_monomial, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← uOper_one_fin3Exp he1, uOper_expBivarSeries_uOper_monomial_y he1]

/-- Integrability of every coefficient of `transGenCharPoly (C ω) (D ω)` when all entries of $C$
and $D$ belong to $L^{2k}(\mu)$. -/
theorem integrable_coeff_transGenCharPoly_memLp {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {C : Ω → Matrix (Fin n₁) (Fin k) ℝ} {D : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hC : ∀ a b, MemLp (fun ω ↦ C ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ)
    (hD : ∀ a b, MemLp (fun ω ↦ D ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ) (e : Fin 3 →₀ ℕ) :
    Integrable (fun ω ↦ (transGenCharPoly (C ω) (D ω)).coeff e) μ := by
  let MA : ℝ≥0 := (Finset.univ : Finset (Fin n₁ × Fin k)).sup fun p ↦
    (eLpNorm (fun ω ↦ C ω p.1 p.2) ((2 * k : ℕ) : ℝ≥0∞) μ).toNNReal
  let MB : ℝ≥0 := (Finset.univ : Finset (Fin n₂ × Fin k)).sup fun p ↦
    (eLpNorm (fun ω ↦ D ω p.1 p.2) ((2 * k : ℕ) : ℝ≥0∞) μ).toNNReal
  let M : ℝ≥0 := max MA MB
  have hCM : ∀ a b, MemLp (fun ω ↦ C ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ C ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M := fun a b ↦
    ⟨hC a b, by
      rw [← ENNReal.coe_toNNReal (hC a b).eLpNorm_ne_top, ENNReal.coe_le_coe]
      exact (Finset.le_sup (f := fun p : Fin n₁ × Fin k ↦
        (eLpNorm (fun ω ↦ C ω p.1 p.2) ((2 * k : ℕ) : ℝ≥0∞) μ).toNNReal)
        (Finset.mem_univ (a, b))).trans (le_max_left MA MB)⟩
  have hDM : ∀ a b, MemLp (fun ω ↦ D ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ∧
      eLpNorm (fun ω ↦ D ω a b) ((2 * k : ℕ) : ℝ≥0∞) μ ≤ M := fun a b ↦
    ⟨hD a b, by
      rw [← ENNReal.coe_toNNReal (hD a b).eLpNorm_ne_top, ENNReal.coe_le_coe]
      exact (Finset.le_sup (f := fun p : Fin n₂ × Fin k ↦
        (eLpNorm (fun ω ↦ D ω p.1 p.2) ((2 * k : ℕ) : ℝ≥0∞) μ).toNNReal)
        (Finset.mem_univ (a, b))).trans (le_max_right MA MB)⟩
  by_cases he : ∃ r s : ℕ, r ≤ n₁ ∧ s ≤ n₂ ∧ r + s ≤ k ∧
      e = fin3Exp (k - (r + s)) (n₁ - r) (n₂ - s)
  · obtain ⟨r, s, hr, hs, hrs, rfl⟩ := he
    simp_rw [coeff_transGenCharPoly_minor _ _ hr hs hrs]
    exact (integrable_and_abs_integral_minorSumCoeff_le hCM hDM hrs).1
  · rw [show (fun ω ↦ (transGenCharPoly (C ω) (D ω)).coeff e) = fun _ ↦ 0 from funext fun ω ↦
      MvPolynomial.notMem_support_iff.mp fun hm ↦ he (mem_support_transGenCharPoly hm)]
    exact integrable_zero _ _ _

/-- Master evolution formula for $p_{A, B}$ under equal-scale noise: for deterministic
$A \in \mathcal{M}_{n_1, k}(\mathbb{R})$, $B \in \mathcal{M}_{n_2, k}(\mathbb{R})$, and
$a \in \mathbb{R}$,
$\mathbb{E}[p_{A + a X_1, B + a X_2}] = Q^{a^2}_{n_1, n_2}\{p_{A, B}\}$. -/
theorem expect_genCharPoly_perturbation_smul {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) (a : ℝ) :
    expectMvPoly μ (fun ω ↦ genCharPoly (A + a • X₁ ω) (B + a • X₂ ω)) =
      qThetaOper n₁ n₂ (a ^ 2) (genCharPoly A B) := by
  rw [show (fun ω ↦ genCharPoly (A + a • X₁ ω) (B + a • X₂ ω)) =
    fun ω ↦ uOperY n₁ (uOperZ n₂ (transGenCharPoly (A + a • X₁ ω) (B + a • X₂ ω))) from
    funext fun _ ↦ (uOperY_uOperZ_transGenCharPoly _ _).symm]
  have hlin := map_linearMap_expectMvPoly_of_support_subset μ ((uOperY n₁).comp (uOperZ n₂))
    (F := fun ω ↦ transGenCharPoly (A + a • X₁ ω) (B + a • X₂ ω)) (S := suppBound k n₁ n₂)
    (fun ω u hu ↦ MvPolynomial.notMem_support_iff.mp
      fun hm ↦ hu (support_transGenCharPoly_subset _ _ hm))
    (fun m _ ↦ integrable_coeff_transGenCharPoly_memLp
      (fun x y ↦ (memLp_const (A x y)).add ((hX₁.memLp_entry x y (2 * k)).const_mul a))
      (fun x y ↦ (memLp_const (B x y)).add ((hX₂.memLp_entry x y (2 * k)).const_mul a)) m)
  dsimp only [LinearMap.comp_apply] at hlin
  rw [← hlin, expect_transGenCharPoly_perturbation A B hX₁ hX₂ h12 a a]
  have hq_eq : transGenCharPoly A B = uOperY n₁ (uOperZ n₂ (genCharPoly A B)) := by
    conv_rhs => rw [← uOperY_uOperZ_transGenCharPoly A B]
    rw [← uOperY_uOperZ_comm n₁ n₂ (uOperZ n₂ (transGenCharPoly A B))]
    have hd2_q : MvPolynomial.degreeOf 2 (transGenCharPoly A B) ≤ n₂ :=
      MvPolynomial.degreeOf_le_iff.mpr fun e he ↦
        (mem_suppBound_iff.mp (support_transGenCharPoly_subset A B he)).2.2
    have hd1_q : MvPolynomial.degreeOf 1 (transGenCharPoly A B) ≤ n₁ :=
      MvPolynomial.degreeOf_le_iff.mpr fun e he ↦
        (mem_suppBound_iff.mp (support_transGenCharPoly_subset A B he)).2.1
    rw [uOper_involutive_of_degreeOf_le hd2_q, uOper_involutive_of_degreeOf_le hd1_q]
  rw [hq_eq, uOperY_uOperZ_expBivarSeries_eq_qThetaOper (a ^ 2)
    (degreeOf_one_genCharPoly_le A B) (degreeOf_two_genCharPoly_le A B)]

/-- Master evolution formula for $p_{A, B}$: for $\theta \ge 0$,
$\mathbb{E}[p_{A + \sqrt{\theta} X_1, B + \sqrt{\theta} X_2}] = Q^\theta_{n_1, n_2}\{p_{A, B}\}$. -/
theorem expect_genCharPoly_perturbation {n₁ n₂ k : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin n₁) (Fin k) ℝ) (B : Matrix (Fin n₂) (Fin k) ℝ)
    {X₁ : Ω → Matrix (Fin n₁) (Fin k) ℝ} {X₂ : Ω → Matrix (Fin n₂) (Fin k) ℝ}
    (hX₁ : IsSymmetricUnitVarMatrix μ X₁) (hX₂ : IsSymmetricUnitVarMatrix μ X₂)
    (h12 : IndepFun X₁ X₂ μ) {θ : ℝ} (hθ : 0 ≤ θ) :
    expectMvPoly μ (fun ω ↦ genCharPoly (A + Real.sqrt θ • X₁ ω) (B + Real.sqrt θ • X₂ ω)) =
      qThetaOper n₁ n₂ θ (genCharPoly A B) := by
  simpa [Real.sq_sqrt hθ] using expect_genCharPoly_perturbation_smul A B hX₁ hX₂ h12 (Real.sqrt θ)

/-- The vacuous $0 \times k$ zero matrix satisfies `IsSymmetricUnitVarMatrix` on any probability
space, enabling specialization of bivariate identities at $n_2 = 0$. -/
theorem isSymmetricUnitVarMatrix_zero_fin0 {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsSymmetricUnitVarMatrix μ (fun _ : Ω ↦ (0 : Matrix (Fin 0) (Fin k) ℝ)) := by
  rw [isSymmetricUnitVarMatrix_def]
  refine ⟨?_, fun p ↦ Fin.elim0 p.1, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S _ _
  obtain rfl : S = ∅ := Finset.eq_empty_of_isEmpty S
  simp

end ReversalAndMasterEvolution

end Papers.arxiv_2205_00495
