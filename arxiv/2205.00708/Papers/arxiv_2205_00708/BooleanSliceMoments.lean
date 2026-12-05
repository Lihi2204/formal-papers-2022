module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2205_00708.Defs

import Papers.arxiv_2205_00708.TensorSigmaApprox
import Papers.arxiv_2205_00708.VarianceFormula

/-!
# Boolean Slice Moments and Tensor Parameter Estimates

Foundational definitions, exact slice moments, tensor representation, seminorm and variance
identities (`\label{e12.52}`, `\label{e12.54}`), and quantitative correlation/oscillation bounds
(`\label{e12.46}`–`\label{e12.49}`) for homogeneous multilinear polynomials evaluated on a uniform
boolean slice `\binom{[n]}{k}` (`arXiv:2205.00708v3`).

## Main declarations

- `boolPolyEval`, `boolToZeroOne`, `boolPolySeminorm`: homogeneous multilinear polynomial on
  `Fin n → ℝ`, `{0, 1}` embedding of `Fin n → Bool`, and subset seminorms (`\label{e3.13}`,
  `\label{e3.14}`).
- `sliceBoolFinset`, `sliceBoolMeasure`: uniform measure on the `k`-slice of `Fin n → Bool`,
  with `card_sliceBoolFinset`, `isProbabilityMeasure_sliceBoolMeasure`, and
  `integral_sliceBoolMeasure_prod_of_inj`.
- `sliceTensor`, `sliceCoeffTensor`: exchangeable tensor realization (`\label{e12.45}`),
  satisfying `isTensorA1_sliceTensor`, `isTensorA2_sliceTensor`, `isTensorA3_sliceCoeffTensor`,
  `boolPoly_tensorSeminorm_eq` (`\label{e12.52}`), and `boolPoly_variance_eq` (`\label{e12.54}`).
- `boolPoly_tensorDelta_sub_le` (`\label{e12.46}`),
  `boolPoly_tensorSigma_sub_le` (`\label{e12.47}`), `boolPoly_tensorOsc_le` (`\label{e12.48}`), and
  `boolPoly_tensorB_eq_zero` (`\label{e12.49}`).

## Source correspondence

- `Tensors-v3.tex`:
  `\label{subsec3.4.1}` (`\label{e3.13}`, `\label{e3.14}`),
  `\label{subsec12.3}` (`\label{e12.45}`–`\label{e12.49}`, `\label{e12.52}`, `\label{e12.54}`).
-/

public section

open MeasureTheory Finset
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_00708

open ProbabilityTheory

/-! ## Homogeneous Multilinear Polynomials and Subset Seminorms -/

section PolynomialsAndSeminorms

/-- Homogeneous multilinear polynomial `f(x) = ∑_{F ∈ C([n], d)} a_F ∏_{i ∈ F} x_i` (`e3.13`). -/
def boolPolyEval {n : ℕ} (d : ℕ) (a : Finset (Fin n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F * ∏ i ∈ F, x i

theorem boolPolyEval_def {n : ℕ} (d : ℕ) (a : Finset (Fin n) → ℝ) (x : Fin n → ℝ) :
    boolPolyEval d a x =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F * ∏ i ∈ F, x i := by rfl

@[simp, grind =] lemma boolPolyEval_apply {n : ℕ} (d : ℕ) (a : Finset (Fin n) → ℝ)
    (x : Fin n → ℝ) :
    boolPolyEval d a x =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F * ∏ i ∈ F, x i := by rfl

/-- Standard `{0, 1}`-valued embedding of a boolean vector `ξ : Fin n → Bool`. -/
def boolToZeroOne {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) : ℝ :=
  if ξ i then 1 else 0

theorem boolToZeroOne_def {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) :
    boolToZeroOne ξ i = if ξ i then 1 else 0 := by rfl

@[simp, grind =] lemma boolToZeroOne_apply {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) :
    boolToZeroOne ξ i = if ξ i then 1 else 0 := by rfl

lemma boolToZeroOne_nonneg {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) :
    0 ≤ boolToZeroOne ξ i := by
  cases h : ξ i <;> simp [boolToZeroOne, h]

lemma boolToZeroOne_le_one {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) :
    boolToZeroOne ξ i ≤ 1 := by
  cases h : ξ i <;> simp [boolToZeroOne, h]

lemma boolToZeroOne_sq {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) :
    boolToZeroOne ξ i ^ 2 = boolToZeroOne ξ i := by
  cases h : ξ i <;> simp [boolToZeroOne, h]

lemma boolToZeroOne_mul_self {n : ℕ} (ξ : Fin n → Bool) (i : Fin n) :
    boolToZeroOne ξ i * boolToZeroOne ξ i = boolToZeroOne ξ i := by
  cases h : ξ i <;> simp [boolToZeroOne, h]

/-- Subset seminorm `|||a|||_s = (∑_{G ∈ C([n], s)} (∑_{G ⊆ F ∈ C([n], d)} a_F)^2)^{1/2}`
(`e3.14`). -/
noncomputable def boolPolySeminorm (n d s : ℕ) (a : Finset (Fin n) → ℝ) : ℝ :=
  Real.sqrt (∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
    (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun F ↦ G ⊆ F), a F) ^ 2)

theorem boolPolySeminorm_def (n d s : ℕ) (a : Finset (Fin n) → ℝ) :
    boolPolySeminorm n d s a =
      Real.sqrt (∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun F ↦ G ⊆ F),
          a F) ^ 2) := by rfl

theorem boolPolySeminorm_nonneg (n d s : ℕ) (a : Finset (Fin n) → ℝ) :
    0 ≤ boolPolySeminorm n d s a := Real.sqrt_nonneg _

theorem boolPolySeminorm_sq (n d s : ℕ) (a : Finset (Fin n) → ℝ) :
    boolPolySeminorm n d s a ^ 2 =
      ∑ G ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun F ↦ G ⊆ F),
          a F) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] theorem boolPolySeminorm_zero (n d : ℕ) (a : Finset (Fin n) → ℝ) :
    boolPolySeminorm n d 0 a =
      |∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F| := by
  rw [boolPolySeminorm_def, Finset.powersetCard_zero, Finset.sum_singleton]
  have hfilt : ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun F ↦ ∅ ⊆ F) =
      (Finset.univ : Finset (Fin n)).powersetCard d := by
    ext F; simp
  rw [hfilt, Real.sqrt_sq_eq_abs]

end PolynomialsAndSeminorms

/-! ## Uniform Measure on the Boolean Slice and Exact Product Moments -/

section SliceMeasure

/-- The finite slice `\binom{[n]}{k}` of boolean vectors `ξ : Fin n → Bool` having exactly `k`
`true` coordinates. -/
def sliceBoolFinset (n k : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun ξ ↦ (Finset.univ.filter fun i ↦ ξ i).card = k

theorem sliceBoolFinset_def (n k : ℕ) :
    sliceBoolFinset n k =
      Finset.univ.filter fun ξ ↦ (Finset.univ.filter fun i ↦ ξ i).card = k := by rfl

@[simp, grind =] lemma mem_sliceBoolFinset_iff {n k : ℕ} {ξ : Fin n → Bool} :
    ξ ∈ sliceBoolFinset n k ↔ (Finset.univ.filter fun i ↦ ξ i).card = k := by
  simp [sliceBoolFinset]

private def boolVecToFinsetEquiv (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun ξ := Finset.univ.filter fun i ↦ ξ i
  invFun S i := decide (i ∈ S)
  left_inv ξ := funext fun i ↦ by simp
  right_inv S := by ext i; simp

theorem card_sliceBoolFinset (n k : ℕ) : (sliceBoolFinset n k).card = n.choose k := by
  let e := boolVecToFinsetEquiv n
  have himg : sliceBoolFinset n k =
      ((Finset.univ : Finset (Fin n)).powersetCard k).map e.symm.toEmbedding := by
    ext ξ
    simp only [mem_sliceBoolFinset_iff, Finset.mem_map, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Equiv.coe_toEmbedding]
    refine ⟨fun h ↦ ⟨e ξ, h, e.symm_apply_apply ξ⟩, fun ⟨S, hS, hEq⟩ ↦ ?_⟩
    subst hEq
    change (e (e.symm S)).card = k
    rw [e.apply_symm_apply]; exact hS
  rw [himg, Finset.card_map, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem sliceBoolFinset_nonempty {n k : ℕ} (hk : k ≤ n) :
    (sliceBoolFinset n k : Set (Fin n → Bool)).Nonempty := by
  rw [Finset.coe_nonempty, ← Finset.card_pos, card_sliceBoolFinset]
  exact Nat.choose_pos hk

/-- Uniform probability measure on the `k`-slice `sliceBoolFinset n k`. -/
noncomputable def sliceBoolMeasure (n k : ℕ) : Measure (Fin n → Bool) :=
  uniformOn (sliceBoolFinset n k : Set (Fin n → Bool))

theorem sliceBoolMeasure_def (n k : ℕ) :
    sliceBoolMeasure n k = uniformOn (sliceBoolFinset n k : Set (Fin n → Bool)) := by rfl

theorem isProbabilityMeasure_sliceBoolMeasure {n k : ℕ} (hk : k ≤ n) :
    IsProbabilityMeasure (sliceBoolMeasure n k) :=
  isProbabilityMeasure_uniformOn (Set.toFinite _) (sliceBoolFinset_nonempty hk)

private lemma measurePreserving_uniformOn_equiv {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (S : Finset α) (e : α ≃ α) (hS : ∀ x, e x ∈ S ↔ x ∈ S) :
    MeasurePreserving e (uniformOn (S : Set α)) (uniformOn (S : Set α)) := by
  classical
  refine ⟨Measurable.of_discrete, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete hs,
    ← uniformOn_inter_self (Set.toFinite (S : Set α)) (t := e ⁻¹' s),
    ← uniformOn_inter_self (Set.toFinite (S : Set α)) (t := s),
    show (S : Set α) ∩ e ⁻¹' s = (S.filter fun x ↦ e x ∈ s : Finset α) by ext x; simp,
    show (S : Set α) ∩ s = (S.filter (· ∈ s) : Finset α) by ext x; simp,
    uniformOn_apply_finset, uniformOn_apply_finset]
  congr 2
  refine Finset.card_bij (fun x _ ↦ e x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩)
  · simp only [Finset.mem_inter, Finset.mem_filter] at hx ⊢
    exact ⟨(hS x).mpr hx.1, (hS x).mpr hx.2.1, hx.2.2⟩
  · simp only [Finset.mem_inter, Finset.mem_filter] at hy ⊢; rw [e.apply_symm_apply]
    have h1 := (hS (e.symm y)).mp (by simpa using hy.1); exact ⟨h1, h1, hy.2.2⟩

theorem measurePreserving_perm_sliceBoolMeasure (n k : ℕ) (π : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun ξ : Fin n → Bool ↦ ξ ∘ π)
      (sliceBoolMeasure n k) (sliceBoolMeasure n k) := by
  refine measurePreserving_uniformOn_equiv (sliceBoolFinset n k)
    (Equiv.arrowCongr π.symm (Equiv.refl Bool)) fun ξ ↦ ?_
  simp only [mem_sliceBoolFinset_iff, Equiv.arrowCongr_apply, Equiv.symm_symm,
    Function.comp_apply, Equiv.refl_apply]
  have hbij : (Finset.univ.filter fun i : Fin n ↦ ξ (π i)).card =
      (Finset.univ.filter fun i : Fin n ↦ ξ i).card := by
    refine Finset.card_bij (fun i _ ↦ π i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ π.injective h)
      (fun j hj ↦ ⟨π.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  rw [hbij]

theorem integral_sliceBoolMeasure_eq {n k : ℕ} (hk : k ≤ n) (f : (Fin n → Bool) → ℝ) :
    ∫ ξ, f ξ ∂(sliceBoolMeasure n k) =
      (∑ ξ ∈ sliceBoolFinset n k, f ξ) / (n.choose k : ℝ) := by
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ ξ : Fin n → Bool,
      (sliceBoolMeasure n k).real {ξ} =
        if ξ ∈ sliceBoolFinset n k then ((n.choose k : ℝ))⁻¹ else 0 := fun ξ ↦ by
    rw [measureReal_def, sliceBoolMeasure_def, ← Finset.coe_singleton,
      ProbabilityTheory.uniformOn_apply_finset, card_sliceBoolFinset]
    by_cases hξ : ξ ∈ sliceBoolFinset n k
    · have hinter : sliceBoolFinset n k ∩ {ξ} = {ξ} := by ext y; simp [hξ]
      simp [hξ]
    · simp [hξ]
  simp_rw [hreal, smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter,
    ← Finset.mul_sum, div_eq_inv_mul]

private lemma prod_boolToZeroOne_eq_ite {n : ℕ} (ξ : Fin n → Bool) (A : Finset (Fin n)) :
    (∏ i ∈ A, boolToZeroOne ξ i) =
      if A ⊆ Finset.univ.filter (fun i ↦ ξ i) then (1 : ℝ) else 0 := by
  by_cases hA : A ⊆ Finset.univ.filter (fun i ↦ ξ i)
  · simp only [hA, ↓reduceIte]
    exact Finset.prod_eq_one fun i hi ↦ by
      have hξ := (Finset.mem_filter.mp (hA hi)).2
      simp [boolToZeroOne, hξ]
  · simp only [hA, ↓reduceIte]
    rw [Finset.not_subset] at hA
    obtain ⟨i, hiA, hiF⟩ := hA
    have hξ : ξ i = false := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiF
      exact Bool.eq_false_iff.mpr hiF
    exact Finset.prod_eq_zero hiA (by simp [boolToZeroOne, hξ])

private lemma card_sliceBoolFinset_filter_subset {n k : ℕ} (A : Finset (Fin n)) :
    ((sliceBoolFinset n k).filter (fun ξ ↦ A ⊆ Finset.univ.filter (fun i ↦ ξ i))).card =
      if A.card ≤ k then (n - A.card).choose (k - A.card) else 0 := by
  let e := boolVecToFinsetEquiv n
  by_cases hAk : A.card ≤ k
  · simp only [hAk, ↓reduceIte]
    have hcard : ((sliceBoolFinset n k).filter
        (fun ξ ↦ A ⊆ Finset.univ.filter (fun i ↦ ξ i))).card =
        (Aᶜ.powersetCard (k - A.card)).card := by
      refine Finset.card_bij (fun ξ _ ↦ e ξ \ A) (fun ξ hξ ↦ ?_) (fun ξ₁ hξ₁ ξ₂ hξ₂ hEq ↦ ?_)
        (fun T hT ↦ ?_)
      · rw [Finset.mem_filter, mem_sliceBoolFinset_iff] at hξ
        rw [Finset.mem_powersetCard]
        refine ⟨fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
        have hsub : A ⊆ e ξ := hξ.2
        rw [Finset.card_sdiff_of_subset hsub]; exact congrArg (· - A.card) hξ.1
      · rw [Finset.mem_filter] at hξ₁ hξ₂
        apply e.injective
        calc e ξ₁ = A ∪ (e ξ₁ \ A) := (Finset.union_sdiff_of_subset hξ₁.2).symm
          _ = A ∪ (e ξ₂ \ A) := by rw [hEq]
          _ = e ξ₂ := Finset.union_sdiff_of_subset hξ₂.2
      · rw [Finset.mem_powersetCard] at hT
        have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
          (Finset.mem_compl.mp (hT.1 hxT)) hxA
        refine ⟨e.symm (A ∪ T), Finset.mem_filter.mpr ?_, ?_⟩
        · rw [mem_sliceBoolFinset_iff]
          change (e (e.symm (A ∪ T))).card = k ∧ A ⊆ e (e.symm (A ∪ T))
          rw [e.apply_symm_apply, Finset.card_union_of_disjoint hdisj, hT.2]
          exact ⟨by omega, Finset.subset_union_left⟩
        · rw [e.apply_symm_apply, Finset.union_sdiff_cancel_left hdisj]
    rw [hcard, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
  · simp only [hAk, ↓reduceIte, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ξ hξ
    rw [Finset.mem_filter, mem_sliceBoolFinset_iff] at hξ
    have hle := Finset.card_le_card hξ.2
    omega

/-- Exact expectation of a subset product `\prod_{i ∈ A} ξ_i` under the uniform `k`-slice
measure `sliceBoolMeasure n k`. -/
theorem integral_sliceBoolMeasure_prod_finset {n k : ℕ} (hk : k ≤ n) (A : Finset (Fin n)) :
    ∫ ξ, (∏ i ∈ A, boolToZeroOne ξ i) ∂(sliceBoolMeasure n k) =
      (k.descFactorial A.card : ℝ) / (n.descFactorial A.card : ℝ) := by
  rw [integral_sliceBoolMeasure_eq hk]
  simp_rw [prod_boolToZeroOne_eq_ite]
  rw [Finset.sum_boole, card_sliceBoolFinset_filter_subset]
  have hAn : A.card ≤ n := by simpa using Finset.card_le_univ A
  by_cases hAk : A.card ≤ k
  · simp only [hAk, ↓reduceIte]
    have hchoose : n.choose k * k.descFactorial A.card =
        n.descFactorial A.card * (n - A.card).choose (k - A.card) := by
      have h1 := Nat.choose_mul hAk (n := n)
      calc n.choose k * k.descFactorial A.card
          = n.choose k * (A.card.factorial * k.choose A.card) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
        _ = A.card.factorial * (n.choose k * k.choose A.card) := by ring
        _ = A.card.factorial * (n.choose A.card * (n - A.card).choose (k - A.card)) := by
            rw [h1]
        _ = (A.card.factorial * n.choose A.card) * (n - A.card).choose (k - A.card) := by ring
        _ = n.descFactorial A.card * (n - A.card).choose (k - A.card) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hchooseR : (n.choose k : ℝ) * (k.descFactorial A.card : ℝ) =
        (n.descFactorial A.card : ℝ) * ((n - A.card).choose (k - A.card) : ℝ) := by
      exact_mod_cast hchoose
    have hcn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne'
    have hdn : (n.descFactorial A.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hAn).ne'
    rw [div_eq_div_iff hcn hdn]; linarith
  · have hkA : k < A.card := Nat.lt_of_not_ge hAk
    simp only [hAk, ↓reduceIte, zero_div, Nat.descFactorial_of_lt hkA, Nat.cast_zero]

/-- Exact expectation of an injective tuple product `\prod_{r : Fin m} ξ_{f(r)}` under the
uniform `k`-slice measure `sliceBoolMeasure n k`. -/
theorem integral_sliceBoolMeasure_prod_of_inj {n k m : ℕ} (hk : k ≤ n)
    {f : Fin m → Fin n} (hf : Function.Injective f) :
    ∫ ξ, (∏ r : Fin m, boolToZeroOne ξ (f r)) ∂(sliceBoolMeasure n k) =
      (k.descFactorial m : ℝ) / (n.descFactorial m : ℝ) := by
  have hprod : ∀ ξ : Fin n → Bool,
      (∏ r : Fin m, boolToZeroOne ξ (f r)) =
        ∏ i ∈ Finset.univ.image f, boolToZeroOne ξ i := fun ξ ↦ by
    rw [Finset.prod_image (fun a _ b _ hab ↦ hf hab)]
  have hcard : (Finset.univ.image f).card = m := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  simp_rw [hprod]
  rw [integral_sliceBoolMeasure_prod_finset hk, hcard]

end SliceMeasure

/-! ## Slice Random Tensor, Coefficient Tensor, Seminorms, and Variance (`e12.45`, `e12.52`,
`e12.54`) -/

section SliceTensorSetup

/-- Mean of a degree-`d` injective monomial `\prod_{r=1}^d ξ_{i_r}` on the `k`-slice of `[n]`. -/
noncomputable def sliceProdMean (n k d : ℕ) : ℝ :=
  (k.descFactorial d : ℝ) / (n.descFactorial d : ℝ)

theorem sliceProdMean_def (n k d : ℕ) :
    sliceProdMean n k d = (k.descFactorial d : ℝ) / (n.descFactorial d : ℝ) := by rfl

theorem sliceProdMean_nonneg (n k d : ℕ) : 0 ≤ sliceProdMean n k d := by
  rw [sliceProdMean_def]; positivity

theorem sliceProdMean_le_one {n k d : ℕ} (hk : k ≤ n) : sliceProdMean n k d ≤ 1 := by
  rw [sliceProdMean_def]
  by_cases hdn : d ≤ n
  · have hpos : (0 : ℝ) < (n.descFactorial d : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hdn)
    rw [div_le_one hpos]
    exact_mod_cast Nat.descFactorial_le d hk
  · have hnlt : n < d := Nat.lt_of_not_ge hdn
    rw [Nat.descFactorial_of_lt hnlt, Nat.cast_zero, div_zero]
    exact zero_le_one

/-- Centered random tensor `X_i(ξ) = \prod_{r=1}^d ξ_{i_r} - E[\prod_{r=1}^d ξ_{i_r}]` for
injective `i` and `0` on diagonal indices (`e12.45`). -/
noncomputable def sliceTensor (n k d : ℕ) : (Fin d → Fin n) → (Fin n → Bool) → ℝ :=
  fun i ξ ↦ if Function.Injective i then
    (∏ r : Fin d, boolToZeroOne ξ (i r)) - sliceProdMean n k d else 0

theorem sliceTensor_def (n k d : ℕ) :
    sliceTensor n k d = fun i ξ ↦ if Function.Injective i then
      (∏ r : Fin d, boolToZeroOne ξ (i r)) - sliceProdMean n k d else 0 := by rfl

@[simp, grind =] lemma sliceTensor_apply (n k d : ℕ) (i : Fin d → Fin n) (ξ : Fin n → Bool) :
    sliceTensor n k d i ξ = if Function.Injective i then
      (∏ r : Fin d, boolToZeroOne ξ (i r)) - sliceProdMean n k d else 0 := by rfl

theorem abs_sliceTensor_le_one {n k d : ℕ} (hk : k ≤ n) (i : Fin d → Fin n) (ξ : Fin n → Bool) :
    |sliceTensor n k d i ξ| ≤ 1 := by
  by_cases hi : Function.Injective i
  · simp only [sliceTensor_apply, hi, ↓reduceIte]
    have hp0 : 0 ≤ ∏ r : Fin d, boolToZeroOne ξ (i r) :=
      Finset.prod_nonneg fun r _ ↦ boolToZeroOne_nonneg ξ (i r)
    have hp1 : (∏ r : Fin d, boolToZeroOne ξ (i r)) ≤ 1 :=
      Finset.prod_le_one₀ (fun r _ ↦ boolToZeroOne_nonneg ξ (i r))
        (fun r _ ↦ boolToZeroOne_le_one ξ (i r))
    have hm0 := sliceProdMean_nonneg n k d
    have hm1 := sliceProdMean_le_one (d := d) hk
    rw [abs_le]; constructor <;> linarith
  · simp [sliceTensor_apply, hi]

/-- Deterministic symmetric vanishing-diagonal coefficient tensor `θ_i = a_{Im(i)} / d!` for
injective `i` (`e12.45`). -/
noncomputable def sliceCoeffTensor (n d : ℕ) (a : Finset (Fin n) → ℝ) : (Fin d → Fin n) → ℝ :=
  fun i ↦ if Function.Injective i then a (Finset.univ.image i) / (d.factorial : ℝ) else 0

theorem sliceCoeffTensor_def (n d : ℕ) (a : Finset (Fin n) → ℝ) :
    sliceCoeffTensor n d a = fun i ↦ if Function.Injective i then
      a (Finset.univ.image i) / (d.factorial : ℝ) else 0 := by rfl

@[simp, grind =] lemma sliceCoeffTensor_apply (n d : ℕ) (a : Finset (Fin n) → ℝ)
    (i : Fin d → Fin n) :
    sliceCoeffTensor n d a i = if Function.Injective i then
      a (Finset.univ.image i) / (d.factorial : ℝ) else 0 := by rfl

private lemma card_filter_inj_image_eq {n d : ℕ} (F : Finset (Fin n)) (hF : F.card = d) :
    (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧ Finset.univ.image i = F)).card = d.factorial := by
  let e0 : Fin d → Fin n := fun k ↦ F.orderEmbOfFin hF k
  have he0_inj : Function.Injective e0 := (F.orderEmbOfFin hF).injective
  have he0_img : Finset.univ.image e0 = F := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem F hF j, fun hx ↦ ?_⟩
    let j := (F.orderIsoOfFin hF).symm ⟨x, hx⟩
    exact ⟨j, congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨x, hx⟩)⟩
  have hbij : (Finset.univ.filter (fun i : Fin d → Fin n ↦
      Function.Injective i ∧ Finset.univ.image i = F)).card =
      (Finset.univ : Finset (Equiv.Perm (Fin d))).card := by
    symm
    refine Finset.card_bij (fun τ _ ↦ e0 ∘ τ) (fun τ _ ↦ ?_) (fun τ₁ _ τ₂ _ hEq ↦ ?_)
      (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, he0_inj.comp τ.injective, ?_⟩
      ext x; rw [← he0_img]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨τ k, hk⟩, fun ⟨k, hk⟩ ↦ ⟨τ.symm k, by simpa using hk⟩⟩
    · ext k; exact congrArg Fin.val (he0_inj (congrFun hEq k))
    · rw [Finset.mem_filter] at hi; rcases hi with ⟨_, hi_inj, hi_img⟩
      let f1 : Fin d ≃ F := Equiv.ofBijective
        (fun j ↦ ⟨e0 j, he0_img ▸ Finset.mem_image_of_mem e0 (Finset.mem_univ j)⟩)
        ⟨fun _ _ hab ↦ he0_inj (Subtype.ext_iff.mp hab), fun ⟨y, hy⟩ ↦ by
          rw [← he0_img] at hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
      let f2 : Fin d ≃ F := Equiv.ofBijective
        (fun j ↦ ⟨i j, hi_img ▸ Finset.mem_image_of_mem i (Finset.mem_univ j)⟩)
        ⟨fun _ _ hab ↦ hi_inj (Subtype.ext_iff.mp hab), fun ⟨y, hy⟩ ↦ by
          rw [← hi_img] at hy; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨j, rfl⟩⟩
      exact ⟨f2.trans f1.symm, Finset.mem_univ _,
        funext fun k ↦ congrArg Subtype.val (f1.apply_symm_apply (f2 k))⟩
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem tensorInner_sliceCoeffTensor_sliceTensor {n k d : ℕ} (hk : k ≤ n)
    (a : Finset (Fin n) → ℝ) (ξ : Fin n → Bool) :
    tensorInner (sliceCoeffTensor n d a) (fun i ↦ sliceTensor n k d i ξ) =
      boolPolyEval d a (boolToZeroOne ξ) -
        ∫ ζ, boolPolyEval d a (boolToZeroOne ζ) ∂(sliceBoolMeasure n k) := by
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  rw [tensorInner_apply]
  have hdrop :
      (∑ i : Fin d → Fin n, sliceCoeffTensor n d a i * sliceTensor n k d i ξ) =
        ∑ i ∈ injTupleSet n d,
          (a (Finset.univ.image i) / (d.factorial : ℝ)) *
            ((∏ x ∈ Finset.univ.image i, boolToZeroOne ξ x) - sliceProdMean n k d) := by
    symm
    rw [← Finset.sum_subset (Finset.subset_univ (injTupleSet n d))]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hinj : Function.Injective i := mem_injTupleSet.mp hi
      simp only [sliceCoeffTensor_apply, sliceTensor_apply, hinj, ↓reduceIte]
      rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)]
    · intro i _ hni
      have hnot : ¬Function.Injective i := fun hinj ↦ hni (mem_injTupleSet.mpr hinj)
      simp [sliceCoeffTensor_apply, hnot]
  have hmaps : ∀ i ∈ injTupleSet n d,
      Finset.univ.image i ∈ (Finset.univ : Finset (Fin n)).powersetCard d := fun i hi ↦ by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (mem_injTupleSet.mp hi), Finset.card_univ,
        Fintype.card_fin]⟩
  rw [hdrop, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib :
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ i ∈ (injTupleSet n d).filter (fun i ↦ Finset.univ.image i = F),
          (a (Finset.univ.image i) / (d.factorial : ℝ)) *
            ((∏ x ∈ Finset.univ.image i, boolToZeroOne ξ x) - sliceProdMean n k d) =
      ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        a F * ((∏ x ∈ F, boolToZeroOne ξ x) - sliceProdMean n k d) := by
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [Finset.mem_powersetCard] at hF
    have hconst : ∀ i ∈ (injTupleSet n d).filter (fun i ↦ Finset.univ.image i = F),
        (a (Finset.univ.image i) / (d.factorial : ℝ)) *
          ((∏ x ∈ Finset.univ.image i, boolToZeroOne ξ x) - sliceProdMean n k d) =
          (a F / (d.factorial : ℝ)) *
            ((∏ x ∈ F, boolToZeroOne ξ x) - sliceProdMean n k d) := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
    have hfilt : (injTupleSet n d).filter (fun i ↦ Finset.univ.image i = F) =
        Finset.univ.filter (fun i : Fin d → Fin n ↦
          Function.Injective i ∧ Finset.univ.image i = F) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_injTupleSet]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hfilt,
      card_filter_inj_image_eq F hF.2]
    have hfac : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hfac]
  rw [hfib]
  have hint :
      ∫ ζ, boolPolyEval d a (boolToZeroOne ζ) ∂(sliceBoolMeasure n k) =
        ∑ F ∈ (Finset.univ : Finset (Fin n)).powersetCard d, a F * sliceProdMean n k d := by
    simp_rw [boolPolyEval_apply]
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [Finset.mem_powersetCard] at hF
    rw [integral_const_mul, integral_sliceBoolMeasure_prod_finset hk, hF.2, sliceProdMean_def]
  rw [hint, boolPolyEval_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun F _ ↦ by ring

theorem isTensorA1_sliceTensor {n k d : ℕ} (hk : k ≤ n) :
    IsTensorA1 (sliceBoolMeasure n k) (sliceTensor n k d) := by
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  rw [isTensorA1_iff]; intro i
  refine ⟨Measurable.of_discrete.aemeasurable, ?_, ?_, ?_⟩
  · by_cases hi : Function.Injective i
    · have hint : ∫ ξ, (∏ r : Fin d, boolToZeroOne ξ (i r)) ∂(sliceBoolMeasure n k) =
          sliceProdMean n k d := by
        simpa [sliceProdMean_def] using integral_sliceBoolMeasure_prod_of_inj hk hi
      simp only [sliceTensor_apply, hi, ↓reduceIte]
      rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
        one_smul, hint, sub_self]
    · simp [sliceTensor_apply, hi]
  · calc ∫ ξ, sliceTensor n k d i ξ ^ 2 ∂(sliceBoolMeasure n k)
        ≤ ∫ _ξ, (1 : ℝ) ∂(sliceBoolMeasure n k) := by
          refine integral_mono Integrable.of_finite (integrable_const 1) fun ξ ↦ ?_
          have habs := abs_sliceTensor_le_one hk i ξ
          simpa using sq_le_sq.mpr (habs.trans_eq abs_one.symm)
      _ = 1 := by simp
  · have hbound : ∀ ξ : Fin n → Bool, ‖sliceTensor n k d i ξ‖ₑ ^ (3 : ℝ) ≤ (1 : ℝ≥0∞) :=
      fun ξ ↦ by
        have h1 : ‖sliceTensor n k d i ξ‖ₑ ≤ (1 : ℝ≥0∞) := by
          rw [Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_one.mpr (abs_sliceTensor_le_one hk i ξ)
        simpa using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 3)
    calc ∫⁻ ξ, ‖sliceTensor n k d i ξ‖ₑ ^ (3 : ℝ) ∂(sliceBoolMeasure n k)
        ≤ ∫⁻ _ξ, (1 : ℝ≥0∞) ∂(sliceBoolMeasure n k) := lintegral_mono hbound
      _ = 1 := by simp
      _ < ∞ := ENNReal.one_lt_top

theorem isTensorA2_sliceTensor {n k d : ℕ} :
    IsTensorA2 (sliceBoolMeasure n k) (sliceTensor n k d) := by
  rw [isTensorA2_iff]
  refine ⟨fun ξ i τ ↦ ?_, ?_, fun ξ i hi ↦ by simp [sliceTensor_apply, hi]⟩
  · by_cases hi : Function.Injective i
    · have hτ : Function.Injective (i ∘ τ) := hi.comp τ.injective
      simp only [sliceTensor_apply, hi, hτ, ↓reduceIte, Function.comp_apply]
      rw [Equiv.prod_comp τ fun r ↦ boolToZeroOne ξ (i r)]
    · have hτ : ¬Function.Injective (i ∘ τ) := fun h ↦
        hi (fun a b hab ↦ τ.symm.injective (h (by simp [hab])))
      simp [sliceTensor_apply, hi, hτ]
  · rw [isExchangeableFinTensor_iff]; intro π
    have hcomp : (fun ξ (i : Fin d → Fin n) ↦ sliceTensor n k d (π ∘ i) ξ) =
        (fun ξ (i : Fin d → Fin n) ↦ sliceTensor n k d i ξ) ∘
          (fun ξ : Fin n → Bool ↦ ξ ∘ π) := by
      funext ξ i
      have hinj : Function.Injective (π ∘ i) ↔ Function.Injective i :=
        ⟨fun h a b hab ↦ h (congrArg π hab), fun h ↦ π.injective.comp h⟩
      by_cases hi : Function.Injective i
      · simp [sliceTensor_apply, hi, hinj.mpr hi]
      · simp [sliceTensor_apply, hi, hinj.not.mpr hi]
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      (measurePreserving_perm_sliceBoolMeasure n k π).map_eq]

theorem isTensorA3_sliceCoeffTensor (n d : ℕ) (a : Finset (Fin n) → ℝ) :
    IsTensorA3 (sliceCoeffTensor n d a) := by
  rw [isTensorA3_iff]
  refine ⟨fun i τ ↦ ?_, fun i hi ↦ by simp [sliceCoeffTensor_apply, hi]⟩
  by_cases hi : Function.Injective i
  · have hτ : Function.Injective (i ∘ τ) := hi.comp τ.injective
    have himg : Finset.univ.image (i ∘ τ) = Finset.univ.image i := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨τ r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨τ.symm r, by simpa using hr⟩⟩
    simp [sliceCoeffTensor_apply, hi, hτ, himg]
  · have hτ : ¬Function.Injective (i ∘ τ) := fun h ↦
      hi (fun a b hab ↦ τ.symm.injective (h (by simp [hab])))
    simp [sliceCoeffTensor_apply, hi, hτ]

/-- Exact seminorm relation (`e12.52`):
`|||θ|||_s = ((d - s)! / d!) * √(s!) * |||a|||_s`. -/
theorem boolPoly_tensorSeminorm_eq {n d s : ℕ} (hs : s ≤ d) (a : Finset (Fin n) → ℝ) :
    tensorSeminorm s hs (sliceCoeffTensor n d a) =
      ((d - s).factorial : ℝ) / (d.factorial : ℝ) * Real.sqrt (s.factorial : ℝ) *
        boolPolySeminorm n d s a := by
  have hA3 := isTensorA3_sliceCoeffTensor n d a
  have hsem := seminormSq_eq_mul_lambdaCoeff (isTensorA3_iff.mp hA3).1
    (isTensorA3_iff.mp hA3).2 hs
  have hval : ∀ F : Finset (Fin n),
      tensorFinsetVal (sliceCoeffTensor n d a) F =
        if F.card = d then a F / (d.factorial : ℝ) else 0 := fun F ↦ by
    rw [tensorFinsetVal_def]
    split_ifs with hF
    · have he0_inj : Function.Injective (fun k : Fin d ↦ F.orderEmbOfFin hF k) :=
        (F.orderEmbOfFin hF).injective
      have he0_img : Finset.univ.image (fun k : Fin d ↦ F.orderEmbOfFin hF k) = F := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun ⟨j, hj⟩ ↦ hj ▸ Finset.orderEmbOfFin_mem F hF j, fun hx ↦ ?_⟩
        let j := (F.orderIsoOfFin hF).symm ⟨x, hx⟩
        exact ⟨j, congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨x, hx⟩)⟩
      simp [sliceCoeffTensor_apply, he0_inj, he0_img]
    · rfl
  have hlam : lambdaCoeff (tensorFinsetVal (sliceCoeffTensor n d a)) d s =
      boolPolySeminorm n d s a ^ 2 / (d.factorial : ℝ) ^ 2 := by
    rw [lambdaCoeff_def, boolPolySeminorm_sq, Finset.sum_div]
    refine Finset.sum_congr rfl fun G hG ↦ ?_
    rw [Finset.mem_powersetCard] at hG
    have hinner :
        (∑ K ∈ Gᶜ.powersetCard (d - s), tensorFinsetVal (sliceCoeffTensor n d a) (G ∪ K)) =
          (∑ F ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).filter (fun F ↦ G ⊆ F),
            a F) / (d.factorial : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_nbij (fun K ↦ G ∪ K) (fun K hK ↦ ?_) (fun K₁ hK₁ K₂ hK₂ hEq ↦ ?_)
        (fun F hF ↦ ?_) (fun K hK ↦ ?_)
      · rw [Finset.mem_powersetCard] at hK
        have hdisj : Disjoint G K :=
          Finset.disjoint_left.mpr fun _ hxG hxK ↦ (Finset.mem_compl.mp (hK.1 hxK)) hxG
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hG.2, hK.2]; omega
      · rw [Finset.mem_coe, Finset.mem_powersetCard] at hK₁ hK₂
        have hd₁ : Disjoint G K₁ :=
          Finset.disjoint_left.mpr fun _ hxG hxK ↦ (Finset.mem_compl.mp (hK₁.1 hxK)) hxG
        have hd₂ : Disjoint G K₂ :=
          Finset.disjoint_left.mpr fun _ hxG hxK ↦ (Finset.mem_compl.mp (hK₂.1 hxK)) hxG
        dsimp only at hEq
        calc K₁ = (G ∪ K₁) \ G := (Finset.union_sdiff_cancel_left hd₁).symm
          _ = (G ∪ K₂) \ G := by rw [hEq]
          _ = K₂ := Finset.union_sdiff_cancel_left hd₂
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hF
        refine ⟨F \ G, Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨?_, ?_⟩),
          Finset.union_sdiff_of_subset hF.2⟩
        · intro x hx; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
        · rw [Finset.card_sdiff_of_subset hF.2, hF.1.2, hG.2]
      · rw [Finset.mem_powersetCard] at hK
        have hdisj : Disjoint G K :=
          Finset.disjoint_left.mpr fun _ hxG hxK ↦ (Finset.mem_compl.mp (hK.1 hxK)) hxG
        have hcard : (G ∪ K).card = d := by
          rw [Finset.card_union_of_disjoint hdisj, hG.2, hK.2]; omega
        rw [hval, ite_eq_left_iff.mpr fun hn ↦ absurd hcard hn]
    rw [hinner, div_pow]
  have hsq : tensorSeminorm s hs (sliceCoeffTensor n d a) ^ 2 =
      (((d - s).factorial : ℝ) / (d.factorial : ℝ) * Real.sqrt (s.factorial : ℝ) *
        boolPolySeminorm n d s a) ^ 2 := by
    rw [tensorSeminorm_sq, show (∑ j : Fin s → Fin n,
        (∑ i ∈ Finset.univ.filter (ExtendsPrefix hs j), sliceCoeffTensor n d a i) ^ 2) =
        ∑ p : Fin s → Fin n, (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦
          ∀ k : Fin s, i (Fin.castLE hs k) = p k), sliceCoeffTensor n d a i) ^ 2 from rfl,
      hsem, hlam, mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
    field_simp [hfac0]
  have hrhs_nn : 0 ≤ ((d - s).factorial : ℝ) / (d.factorial : ℝ) *
      Real.sqrt (s.factorial : ℝ) * boolPolySeminorm n d s a := by
    have := boolPolySeminorm_nonneg n d s a
    positivity
  exact (Real.sqrt_sq (tensorSeminorm_nonneg s hs _)).symm.trans
    (by rw [hsq, Real.sqrt_sq hrhs_nn])

/-- Exact variance expansion on the boolean slice (`e12.54`):
`Var(f(ξ)) = ∑_{s=0}^d Σ_s(X) |||a|||_s^2`. -/
theorem boolPoly_variance_eq {n k d : ℕ} (hk : k ≤ n) (h2d : 2 * d ≤ n)
    (a : Finset (Fin n) → ℝ) :
    variance (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) (sliceBoolMeasure n k) =
      ∑ s : Fin (d + 1),
        tensorSigma h2d s.1 (Nat.lt_succ_iff.mp s.2) (sliceBoolMeasure n k)
          (sliceTensor n k d) * boolPolySeminorm n d s.1 a ^ 2 := by
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  have hinner : (fun ξ ↦ boolPolyEval d a (boolToZeroOne ξ)) =
      fun ξ ↦ tensorInner (sliceCoeffTensor n d a) (fun i ↦ sliceTensor n k d i ξ) +
        ∫ ζ, boolPolyEval d a (boolToZeroOne ζ) ∂(sliceBoolMeasure n k) := by
    funext ξ; rw [tensorInner_sliceCoeffTensor_sliceTensor hk]; ring
  rw [hinner, variance_add_const Measurable.of_discrete.aestronglyMeasurable _,
    variance_tensorInner_eq h2d (isTensorA1_sliceTensor hk) isTensorA2_sliceTensor
      (isTensorA3_sliceCoeffTensor n d a),
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsd : s.1 ≤ d := Nat.lt_succ_iff.mp s.2
  simp only [hsd, ↓reduceDIte, boolPoly_tensorSeminorm_eq hsd a, mul_pow, div_pow]
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hbin : (Nat.choose d s.1 : ℝ) * (s.1.factorial : ℝ) * ((d - s.1).factorial : ℝ) =
      (d.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsd
  have hfac0 : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  calc (Nat.choose d s.1 : ℝ) ^ 2 * (s.1.factorial : ℝ) *
        tensorSigma h2d s.1 hsd (sliceBoolMeasure n k) (sliceTensor n k d) *
        (((d - s.1).factorial : ℝ) ^ 2 / (d.factorial : ℝ) ^ 2 * (s.1.factorial : ℝ) *
          boolPolySeminorm n d s.1 a ^ 2)
      = ((Nat.choose d s.1 : ℝ) * (s.1.factorial : ℝ) * ((d - s.1).factorial : ℝ) /
          (d.factorial : ℝ)) ^ 2 *
          (tensorSigma h2d s.1 hsd (sliceBoolMeasure n k) (sliceTensor n k d) *
            boolPolySeminorm n d s.1 a ^ 2) := by ring
    _ = tensorSigma h2d s.1 hsd (sliceBoolMeasure n k) (sliceTensor n k d) *
          boolPolySeminorm n d s.1 a ^ 2 := by rw [hbin, div_self hfac0, one_pow, one_mul]

end SliceTensorSetup

/-! ## Exact Slice Correlations, Moment Approximations, and Oscillation (`e12.46`–`e12.49`) -/

section MomentEstimates

private lemma prod_boolToZeroOne_mul_prod {n : ℕ} (ξ : Fin n → Bool) (A B : Finset (Fin n)) :
    (∏ x ∈ A, boolToZeroOne ξ x) * (∏ x ∈ B, boolToZeroOne ξ x) =
      ∏ x ∈ A ∪ B, boolToZeroOne ξ x := by
  rw [prod_boolToZeroOne_eq_ite, prod_boolToZeroOne_eq_ite, prod_boolToZeroOne_eq_ite]
  by_cases h1 : A ⊆ Finset.univ.filter (fun i ↦ ξ i) <;>
    by_cases h2 : B ⊆ Finset.univ.filter (fun i ↦ ξ i) <;>
    simp [h1, h2, Finset.union_subset_iff]

theorem slice_tensorDelta_eq {n k d s : ℕ} (hk : k ≤ n) (h2d : 2 * d ≤ n) (hs : s ≤ d) :
    tensorDelta h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) =
      sliceProdMean n k (2 * d - s) - sliceProdMean n k d ^ 2 := by
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  rw [tensorDelta_def]
  have hi0 := injective_canonIdx₀ h2d
  have hi1 := injective_canonOverlapIdx h2d s hs
  have hpw : ∀ ξ : Fin n → Bool,
      sliceTensor n k d (canonIdx₀ h2d) ξ * sliceTensor n k d (canonOverlapIdx h2d s hs) ξ =
        (∏ x ∈ Finset.univ.image (canonIdx₀ h2d) ∪
            Finset.univ.image (canonOverlapIdx h2d s hs), boolToZeroOne ξ x) -
          sliceProdMean n k d * (∏ r : Fin d, boolToZeroOne ξ (canonIdx₀ h2d r)) -
          sliceProdMean n k d * (∏ r : Fin d, boolToZeroOne ξ (canonOverlapIdx h2d s hs r)) +
          sliceProdMean n k d ^ 2 := fun ξ ↦ by
    simp only [sliceTensor_apply, hi0, hi1, ↓reduceIte]
    have hA : (∏ r : Fin d, boolToZeroOne ξ (canonIdx₀ h2d r)) =
        ∏ x ∈ Finset.univ.image (canonIdx₀ h2d), boolToZeroOne ξ x :=
      (Finset.prod_image (fun _ _ _ _ h ↦ hi0 h)).symm
    have hB : (∏ r : Fin d, boolToZeroOne ξ (canonOverlapIdx h2d s hs r)) =
        ∏ x ∈ Finset.univ.image (canonOverlapIdx h2d s hs), boolToZeroOne ξ x :=
      (Finset.prod_image (fun _ _ _ _ h ↦ hi1 h)).symm
    rw [← prod_boolToZeroOne_mul_prod, ← hA, ← hB]
    ring
  simp_rw [hpw]
  rw [integral_add (Integrable.of_finite) (integrable_const _),
    integral_sub (Integrable.of_finite) (Integrable.of_finite),
    integral_sub (Integrable.of_finite) (Integrable.of_finite),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sliceBoolMeasure_prod_finset hk, integral_sliceBoolMeasure_prod_of_inj hk hi0,
    integral_sliceBoolMeasure_prod_of_inj hk hi1]
  have hcardU : (Finset.univ.image (canonIdx₀ h2d) ∪
      Finset.univ.image (canonOverlapIdx h2d s hs)).card = 2 * d - s := by
    have h1 := Finset.card_union_add_card_inter (Finset.univ.image (canonIdx₀ h2d))
      (Finset.univ.image (canonOverlapIdx h2d s hs))
    rw [Finset.card_image_of_injective _ hi0, Finset.card_image_of_injective _ hi1,
      Finset.card_univ, Fintype.card_fin, card_image_canonIdx₀_inter_canonOverlapIdx h2d s hs]
      at h1
    omega
  rw [hcardU]
  change sliceProdMean n k (2 * d - s) - sliceProdMean n k d * sliceProdMean n k d -
      sliceProdMean n k d * sliceProdMean n k d + sliceProdMean n k d ^ 2 = _
  ring

private lemma descFactorial_div_pow_le_one (m ℓ : ℕ) :
    (m.descFactorial ℓ : ℝ) ≤ (m : ℝ) ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    by_cases hlm : ℓ < m
    · rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
      have hle : ((m - ℓ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m ℓ
      exact mul_le_mul hle ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rw [Nat.descFactorial_of_lt (by omega : m < ℓ + 1), Nat.cast_zero]
      positivity

private lemma prod_one_sub_ge_one_sub_sum {m : ℕ} {f : ℕ → ℝ}
    (hf : ∀ u < m, 0 ≤ f u ∧ f u ≤ 1) :
    1 - ∑ u ∈ Finset.range m, f u ≤ ∏ u ∈ Finset.range m, (1 - f u) ∧
      0 ≤ ∏ u ∈ Finset.range m, (1 - f u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun u hu ↦ hf u (Nat.lt_succ_of_lt hu))
    obtain ⟨hm0, hm1⟩ := hf m (Nat.lt_succ_self m)
    have hs0 : 0 ≤ ∑ u ∈ Finset.range m, f u :=
      Finset.sum_nonneg fun u hu ↦ (hf u (Nat.lt_succ_of_lt (Finset.mem_range.mp hu))).1
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    refine ⟨by nlinarith, mul_nonneg h2 (by linarith)⟩

private lemma descFactorial_div_pow_ge {k m : ℕ} (hk : 1 ≤ k) :
    1 - (m : ℝ) ^ 2 / (k : ℝ) ≤ (k.descFactorial m : ℝ) / (k : ℝ) ^ m := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  by_cases hmk : m ≤ k
  · have heq : (k.descFactorial m : ℝ) / (k : ℝ) ^ m =
        ∏ u ∈ Finset.range m, (1 - (u : ℝ) / (k : ℝ)) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Finset.prod_range_succ,
          mul_comm ((k - m : ℕ) : ℝ) _, ← div_mul_div_comm, ih (by omega)]
        congr 1
        have hcast : ((k - m : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
        rw [hcast, sub_div, div_self hk_pos.ne']
    rw [heq]
    obtain ⟨hlow, _⟩ := prod_one_sub_ge_one_sub_sum (m := m) (f := fun u ↦ (u : ℝ) / (k : ℝ))
      fun u hu ↦ ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : u ≤ k))⟩
    have hsum : ∑ u ∈ Finset.range m, (u : ℝ) / (k : ℝ) ≤ (m : ℝ) ^ 2 / (k : ℝ) := by
      calc ∑ u ∈ Finset.range m, (u : ℝ) / (k : ℝ)
          ≤ ∑ _u ∈ Finset.range m, (m : ℝ) / (k : ℝ) := Finset.sum_le_sum fun u hu ↦
            div_le_div_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hu).le) hk_pos.le
        _ = (m : ℝ) ^ 2 / (k : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    linarith
  · have hkm : k < m := Nat.lt_of_not_ge hmk
    rw [Nat.descFactorial_of_lt hkm, Nat.cast_zero, zero_div, sub_nonpos]
    rw [one_le_div hk_pos]
    have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith

theorem sliceProdMean_le_pow {n k m : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    sliceProdMean n k m ≤ ((k : ℝ) / (n : ℝ)) ^ m := by
  rw [sliceProdMean_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hmk : m ≤ k
  · have hprod : ∀ ℓ : ℕ, ℓ ≤ k →
        (k.descFactorial ℓ : ℝ) / (n.descFactorial ℓ : ℝ) ≤ ((k : ℝ) / (n : ℝ)) ^ ℓ := by
      intro ℓ hℓ
      induction ℓ with
      | zero => simp
      | succ ℓ ih =>
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
          pow_succ, mul_comm ((k - ℓ : ℕ) : ℝ) _, mul_comm ((n - ℓ : ℕ) : ℝ) _,
          ← div_mul_div_comm]
        have hfac : ((k - ℓ : ℕ) : ℝ) / ((n - ℓ : ℕ) : ℝ) ≤ (k : ℝ) / (n : ℝ) := by
          have hnℓ : (0 : ℝ) < ((n - ℓ : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hnℓ hn_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hk_r : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
          nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]
        exact mul_le_mul (ih (by omega)) hfac (by positivity) (by positivity)
    exact hprod m hmk
  · rw [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hmk), Nat.cast_zero, zero_div]
    positivity

private lemma pow_sub_sliceProdMean_le {n k m : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ((k : ℝ) / (n : ℝ)) ^ m - sliceProdMean n k m ≤
      ((k : ℝ) / (n : ℝ)) ^ m * ((m : ℝ) ^ 2 / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hk1.trans hk)
  have hp_nn : 0 ≤ (k : ℝ) / (n : ℝ) := by positivity
  by_cases hmn : m ≤ n
  · have hden_pos : (0 : ℝ) < (n.descFactorial m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hmn)
    have hden_le : (n.descFactorial m : ℝ) ≤ (n : ℝ) ^ m := descFactorial_div_pow_le_one n m
    have hlow : (k.descFactorial m : ℝ) / (n : ℝ) ^ m ≤ sliceProdMean n k m := by
      rw [sliceProdMean_def]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hden_pos hden_le
    have hfrac : (k.descFactorial m : ℝ) / (n : ℝ) ^ m =
        ((k.descFactorial m : ℝ) / (k : ℝ) ^ m) * ((k : ℝ) / (n : ℝ)) ^ m := by
      rw [div_pow]; field_simp [hk_pos.ne', hn_pos.ne']
    have hge := descFactorial_div_pow_ge (m := m) hk1
    have h1 : (1 - (m : ℝ) ^ 2 / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ m ≤ sliceProdMean n k m := by
      calc (1 - (m : ℝ) ^ 2 / (k : ℝ)) * ((k : ℝ) / (n : ℝ)) ^ m
          ≤ ((k.descFactorial m : ℝ) / (k : ℝ) ^ m) * ((k : ℝ) / (n : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_right hge (pow_nonneg hp_nn m)
        _ = (k.descFactorial m : ℝ) / (n : ℝ) ^ m := hfrac.symm
        _ ≤ sliceProdMean n k m := hlow
    linarith
  · have hnm : n < m := Nat.lt_of_not_ge hmn
    have hkm : k < m := hk.trans_lt hnm
    rw [sliceProdMean_def, Nat.descFactorial_of_lt hkm, Nat.cast_zero, zero_div, sub_zero]
    have h1le : (1 : ℝ) ≤ (m : ℝ) ^ 2 / (k : ℝ) := by
      rw [one_le_div hk_pos]
      have hkm_r : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm.le
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith
    exact le_mul_of_one_le_right (pow_nonneg hp_nn m) h1le

/-- Quantitative correlation approximation (`e12.46`):
`|δ_s - p^{2d-s}(1 - p^s)| ≤ p^{2d-s} (12 d^2 / k)` for `1 ≤ d`, `2d ≤ n`, `1 ≤ k ≤ n`,
`s ≤ d`. -/
theorem boolPoly_tensorDelta_sub_le {n k d s : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (h2d : 2 * d ≤ n) (hs : s ≤ d) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    |tensorDelta h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) -
        p ^ (2 * d - s) * (1 - p ^ s)| ≤
      p ^ (2 * d - s) * (12 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  intro p
  have hn1 : 1 ≤ n := hk1.trans hk
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn1)).mpr (by exact_mod_cast hk)
  rw [slice_tensorDelta_eq hk h2d hs]
  have h1 := pow_sub_sliceProdMean_le (n := n) (m := 2 * d - s) hk1 hk
  have h1le := sliceProdMean_le_pow (n := n) (m := 2 * d - s) hk hn1
  have h2 := pow_sub_sliceProdMean_le (n := n) (m := d) hk1 hk
  have h2le := sliceProdMean_le_pow (n := n) (m := d) hk hn1
  have h2nn := sliceProdMean_nonneg n k d
  have hdif1 : |sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)| ≤
      p ^ (2 * d - s) * (4 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1le)]
    have hm_le : ((2 * d - s : ℕ) : ℝ) ^ 2 ≤ 4 * (d : ℝ) ^ 2 := by
      have hcast : ((2 * d - s : ℕ) : ℝ) ≤ 2 * (d : ℝ) := by
        exact_mod_cast (by omega : 2 * d - s ≤ 2 * d)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hm_le (Nat.cast_nonneg k)) (pow_nonneg hp0 (2 * d - s))
    exact h1.trans (hmul.trans_eq (by ring))
  have hdif2 : |p ^ (2 * d) - sliceProdMean n k d ^ 2| ≤
      p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    have hsq : p ^ (2 * d) - sliceProdMean n k d ^ 2 =
        (p ^ d + sliceProdMean n k d) * (p ^ d - sliceProdMean n k d) := by
      rw [show 2 * d = d + d by omega, pow_add]; ring
    have hnn : 0 ≤ p ^ (2 * d) - sliceProdMean n k d ^ 2 := by
      rw [hsq]; exact mul_nonneg (by positivity) (sub_nonneg.mpr h2le)
    rw [abs_of_nonneg hnn, hsq]
    have hsum_le : p ^ d + sliceProdMean n k d ≤ 2 * p ^ d := by linarith
    have hp_pow : p ^ (2 * d) ≤ p ^ (2 * d - s) := by
      conv_lhs => rw [show 2 * d = (2 * d - s) + s by omega, pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hp0 _) (pow_le_one₀ hp0 hp1)
    calc (p ^ d + sliceProdMean n k d) * (p ^ d - sliceProdMean n k d)
        ≤ (2 * p ^ d) * (p ^ d * ((d : ℝ) ^ 2 / (k : ℝ))) :=
          mul_le_mul hsum_le h2 (sub_nonneg.mpr h2le) (by positivity)
      _ = p ^ (2 * d) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
          rw [show 2 * d = d + d by omega, pow_add]; ring
      _ ≤ p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hp_pow (by positivity)
  have hid : sliceProdMean n k (2 * d - s) - sliceProdMean n k d ^ 2 -
      p ^ (2 * d - s) * (1 - p ^ s) =
      (sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)) +
        (p ^ (2 * d) - sliceProdMean n k d ^ 2) := by
    have hp2d : p ^ (2 * d - s) * p ^ s = p ^ (2 * d) := by
      rw [← pow_add, show 2 * d - s + s = 2 * d by omega]
    rw [mul_sub, mul_one, hp2d]; ring
  rw [hid]
  calc |(sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)) +
          (p ^ (2 * d) - sliceProdMean n k d ^ 2)|
      ≤ |sliceProdMean n k (2 * d - s) - p ^ (2 * d - s)| +
          |p ^ (2 * d) - sliceProdMean n k d ^ 2| := abs_add_le _ _
    _ ≤ p ^ (2 * d - s) * (4 * (d : ℝ) ^ 2 / (k : ℝ)) +
          p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := add_le_add hdif1 hdif2
    _ ≤ p ^ (2 * d - s) * (12 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        have h3 : 0 ≤ p ^ (2 * d - s) * ((d : ℝ) ^ 2 / (k : ℝ)) := by positivity
        linarith [show p ^ (2 * d - s) * (4 * (d : ℝ) ^ 2 / (k : ℝ)) =
            4 * (p ^ (2 * d - s) * ((d : ℝ) ^ 2 / (k : ℝ))) by ring,
          show p ^ (2 * d - s) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) =
            2 * (p ^ (2 * d - s) * ((d : ℝ) ^ 2 / (k : ℝ))) by ring,
          show p ^ (2 * d - s) * (12 * (d : ℝ) ^ 2 / (k : ℝ)) =
            12 * (p ^ (2 * d - s) * ((d : ℝ) ^ 2 / (k : ℝ))) by ring]

/-- Quantitative variance-coefficient approximation (`e12.47`):
`|Σ_s - p^{2d-s}(1 - p)^s| ≤ p^{2d-s} (1 + p)^s (12 d^2 / k)` for `1 ≤ s ≤ d`, `1 ≤ k ≤ n`,
`2d ≤ n`. -/
theorem boolPoly_tensorSigma_sub_le {n k d s : ℕ} (hd : 1 ≤ d) (hs1 : 1 ≤ s) (hs : s ≤ d)
    (hk1 : 1 ≤ k) (hk : k ≤ n) (h2d : 2 * d ≤ n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    |tensorSigma h2d s hs (sliceBoolMeasure n k) (sliceTensor n k d) -
        p ^ (2 * d - s) * (1 - p) ^ s| ≤
      p ^ (2 * d - s) * (1 + p) ^ s * (12 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  intro p
  have hp0 : 0 ≤ p := by positivity
  have hid1 :
      (∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
        (p ^ (2 * d - t.1) * (1 - p ^ t.1))) = p ^ (2 * d - s) * (1 - p) ^ s := by
    have hsplit :
        (∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
          (p ^ (2 * d - t.1) * (1 - p ^ t.1))) =
        p ^ (2 * d - s) *
          (∑ t ∈ Finset.range (s + 1), (1 : ℝ) ^ t * (-p) ^ (s - t) * (Nat.choose s t : ℝ)) -
        p ^ (2 * d) *
          (∑ t ∈ Finset.range (s +
            1), (1 : ℝ) ^ t * (-1 : ℝ) ^ (s - t) * (Nat.choose s t : ℝ)) := by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hts : t.1 ≤ s := Nat.lt_succ_iff.mp t.2
      have hp_t : p ^ (2 * d - t.1) = p ^ (2 * d - s) * p ^ (s - t.1) := by
        rw [← pow_add, show (2 * d - s) + (s - t.1) = 2 * d - t.1 by omega]
      have hp_2d : p ^ (2 * d - t.1) * p ^ t.1 = p ^ (2 * d) := by
        rw [← pow_add, show (2 * d - t.1) + t.1 = 2 * d by omega]
      rw [mul_sub, mul_one, hp_2d, hp_t, neg_pow]
      ring
    rw [hsplit, ← add_pow (1 : ℝ) (-p) s, ← add_pow (1 : ℝ) (-1 : ℝ) s, add_neg_cancel,
      zero_pow (by omega : s ≠ 0), mul_zero, sub_zero, ← sub_eq_add_neg]
  rw [tensorSigma_def, ← hid1, ← Finset.sum_sub_distrib]
  calc |∑ t : Fin (s + 1), ((Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
          tensorDelta h2d t.1 (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
        (Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) * (p ^ (2 * d - t.1) * (1 - p ^ t.1)))|
      ≤ ∑ t : Fin (s + 1), |(Nat.choose s t.1 : ℝ) * (-1 : ℝ) ^ (s - t.1) *
          (tensorDelta h2d t.1 (by omega) (sliceBoolMeasure n k) (sliceTensor n k d) -
            p ^ (2 * d - t.1) * (1 - p ^ t.1))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_)
        rw [← mul_sub]
    _ ≤ ∑ t : Fin (s + 1), (Nat.choose s t.1 : ℝ) *
          (p ^ (2 * d - t.1) * (12 * (d : ℝ) ^ 2 / (k : ℝ))) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
          show |(-1 : ℝ) ^ (s - t.1)| = 1 by rw [abs_pow, abs_neg, abs_one, one_pow], mul_one]
        exact mul_le_mul_of_nonneg_left
          (boolPoly_tensorDelta_sub_le hd hk1 hk h2d (by omega)) (Nat.cast_nonneg _)
    _ = p ^ (2 * d - s) *
          (∑ t ∈ Finset.range (s + 1), (1 : ℝ) ^ t * p ^ (s - t) * (Nat.choose s t : ℝ)) *
          (12 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hts : t.1 ≤ s := Nat.lt_succ_iff.mp t.2
        have hp_t : p ^ (2 * d - t.1) = p ^ (2 * d - s) * p ^ (s - t.1) := by
          rw [← pow_add, show (2 * d - s) + (s - t.1) = 2 * d - t.1 by omega]
        rw [hp_t, one_pow, one_mul]; ring
    _ = p ^ (2 * d - s) * (1 + p) ^ s * (12 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        rw [← add_pow (1 : ℝ) p s]

private lemma card_inj_into_finset {n ℓ : ℕ} (S : Finset (Fin n)) :
    (Finset.univ.filter (fun g : Fin ℓ → Fin n ↦
      Function.Injective g ∧ ∀ r : Fin ℓ, g r ∈ S)).card = S.card.descFactorial ℓ := by
  induction ℓ with
  | zero =>
    have hEq : Finset.univ.filter (fun g : Fin 0 → Fin n ↦
        Function.Injective g ∧ ∀ r : Fin 0, g r ∈ S) = {Fin.elim0} := by
      ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim g Fin.elim0, fun h ↦ h ▸ ⟨fun a _ _ ↦ Fin.elim0 a,
        fun r ↦ Fin.elim0 r⟩⟩
    rw [hEq, Finset.card_singleton, Nat.descFactorial_zero]
  | succ ℓ ih =>
    let T₁ := Finset.univ.filter (fun g : Fin (ℓ + 1) → Fin n ↦
      Function.Injective g ∧ ∀ r : Fin (ℓ + 1), g r ∈ S)
    let T₀ := Finset.univ.filter (fun g : Fin ℓ → Fin n ↦
      Function.Injective g ∧ ∀ r : Fin ℓ, g r ∈ S)
    let res : (Fin (ℓ + 1) → Fin n) → (Fin ℓ → Fin n) := fun g r ↦ g (Fin.castSucc r)
    have hmaps : ∀ g ∈ T₁, res g ∈ T₀ := fun g hg ↦ by
      simp only [T₁, Finset.mem_filter, Finset.mem_univ, true_and] at hg
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun a b hab ↦ Fin.castSucc_injective ℓ (hg.1 hab), fun r ↦ hg.2 (Fin.castSucc r)⟩
    change T₁.card = S.card.descFactorial (ℓ + 1)
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    have hfib : ∀ g' ∈ T₀, (∑ _g ∈ T₁.filter (fun g ↦ res g = g'), 1) = S.card - ℓ := by
      intro g' hg'
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hg'
      rw [← Finset.card_eq_sum_ones]
      have hcard : (T₁.filter (fun g ↦ res g = g')).card = (S \ Finset.univ.image g').card := by
        refine Finset.card_bij (fun g _ ↦ g (Fin.last ℓ)) (fun g hg ↦ ?_)
          (fun g₁ hg₁ g₂ hg₂ hEq ↦ ?_) (fun x hx ↦ ?_)
        · rw [Finset.mem_filter, Finset.mem_filter] at hg
          refine Finset.mem_sdiff.mpr ⟨hg.1.2.2 (Fin.last ℓ), fun himg ↦ ?_⟩
          rcases Finset.mem_image.mp himg with ⟨r, _, hr⟩
          have hlast := hg.1.2.1
            (show g (Fin.castSucc r) = g (Fin.last ℓ) from (congrFun hg.2 r).trans hr)
          exact (Fin.castSucc_lt_last r).ne hlast
        · rw [Finset.mem_filter] at hg₁ hg₂
          funext r; refine Fin.lastCases hEq (fun r₀ ↦ ?_) r
          exact (congrFun hg₁.2 r₀).trans (congrFun hg₂.2 r₀).symm
        · rw [Finset.mem_sdiff] at hx
          let g : Fin (ℓ + 1) → Fin n := Fin.snoc g' x
          refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, ⟨?_, ?_⟩⟩, ?_⟩, ?_⟩
          · intro a b
            refine Fin.lastCases ?_ (fun a₀ ↦ ?_) a <;> refine Fin.lastCases ?_ (fun b₀ ↦ ?_) b
            · intro _; rfl
            · intro hb
              simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at hb
              exact absurd (hb ▸ Finset.mem_image_of_mem g' (Finset.mem_univ b₀)) hx.2
            · intro ha
              simp only [g, Fin.snoc_last, Fin.snoc_castSucc] at ha
              exact absurd (ha.symm ▸ Finset.mem_image_of_mem g' (Finset.mem_univ a₀)) hx.2
            · intro hab'
              simp only [g, Fin.snoc_castSucc] at hab'
              exact congrArg Fin.castSucc (hg'.1 hab')
          · intro r; refine Fin.lastCases (by simp [g, hx.1]) (fun r₀ ↦ by simp [g, hg'.2 r₀]) r
          · funext r; simp [res, g]
          · simp [g]
      rw [hcard, Finset.card_sdiff_of_subset (fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩; exact hg'.2 r),
        Finset.card_image_of_injective _ hg'.1, Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, ih, Nat.descFactorial_succ]
    ring

private lemma descFactorial_succ_eq_mul (m ℓ : ℕ) :
    m.descFactorial (ℓ + 1) = m * (m - 1).descFactorial ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub, Nat.add_comm 1 ℓ]
    ring

private lemma sum_sliceTensor_first_coord_eq {n k d : ℕ} (hd : 1 ≤ d) (hk : k ≤ n) (h2d : 2 * d ≤ n)
    {ξ : Fin n → Bool} (hξ : ξ ∈ sliceBoolFinset n k) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
        sliceTensor n k d i ξ) =
      (((k - 1).descFactorial (d - 1) : ℝ)) * (boolToZeroOne ξ j - (k : ℝ) / (n : ℝ)) := by
  let Ij := (injTupleSet n d).filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j)
  have hdrop :
      (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
          sliceTensor n k d i ξ) =
        (∑ i ∈ Ij, ∏ r : Fin d, boolToZeroOne ξ (i r)) -
          (Ij.card : ℝ) * sliceProdMean n k d := by
    have hsub : (∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
          sliceTensor n k d i ξ) = ∑ i ∈ Ij, sliceTensor n k d i ξ := by
      symm; refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
      · rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hi.2⟩
      · rw [Finset.mem_filter] at hi; simp only [Ij, Finset.mem_filter, mem_injTupleSet] at hni
        have hnot : ¬Function.Injective i := fun hinj ↦ hni ⟨hinj, hi.2⟩
        simp [sliceTensor_apply, hnot]
    rw [hsub]
    have hrew : ∑ i ∈ Ij, sliceTensor n k d i ξ =
        ∑ i ∈ Ij, ((∏ r : Fin d, boolToZeroOne ξ (i r)) - sliceProdMean n k d) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hinj := mem_injTupleSet.mp (Finset.mem_filter.mp hi).1
        simp [sliceTensor_apply, hinj]
    rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  let tailEquiv : {i : Fin d → Fin n // i ∈ Ij} ≃
      {g : Fin (d - 1) → Fin n // Function.Injective g ∧ ∀ r, g r ∈ ({j} : Finset (Fin n))ᶜ} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨fun r ↦ i ⟨r.1 + 1, by omega⟩, by
        have hi' := Finset.mem_filter.mp hi
        have hinj := mem_injTupleSet.mp hi'.1
        refine ⟨fun a b hab ↦ Fin.ext (by
          have hv := congrArg Fin.val (hinj hab); dsimp only at hv; omega), fun r ↦ ?_⟩
        rw [Finset.mem_compl, Finset.mem_singleton]
        intro hEq
        have hv := congrArg Fin.val (hinj (hEq.trans hi'.2.symm))
        simp at hv⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨fun r ↦ if hr : r.1 = 0 then j else g ⟨r.1 - 1, by omega⟩, by
        rw [Finset.mem_filter, mem_injTupleSet]
        refine ⟨fun a b hab ↦ ?_, by simp⟩
        by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
        · exact Fin.ext (by omega)
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd (Finset.mem_singleton.mpr hab.symm) (Finset.mem_compl.mp (hg.2 _))
        · simp only [ha, hb, ↓reduceDIte] at hab
          exact absurd (Finset.mem_singleton.mpr hab) (Finset.mem_compl.mp (hg.2 _))
        · simp only [ha, hb, ↓reduceDIte] at hab
          have hv := congrArg Fin.val (hg.1 hab); dsimp only at hv; exact Fin.ext (by omega)⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun r ↦ by
        by_cases hr : r.1 = 0
        · have h0 : r = ⟨0, hd⟩ := Fin.ext hr
          simp [h0, (Finset.mem_filter.mp hi).2]
        · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega))
      right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun r ↦ by simp) }
  have hIj_card : Ij.card = (n - 1).descFactorial (d - 1) := by
    have h1 := Fintype.card_congr tailEquiv
    simp only [Fintype.card_coe] at h1
    rw [h1, Fintype.card_subtype (fun g : Fin (d - 1) → Fin n ↦
        Function.Injective g ∧ ∀ r, g r ∈ ({j} : Finset (Fin n))ᶜ),
      card_inj_into_finset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hprod_sum : (∑ i ∈ Ij, ∏ r : Fin d, boolToZeroOne ξ (i r)) =
      (((k - 1).descFactorial (d - 1) : ℝ)) * boolToZeroOne ξ j := by
    have hprod_ite : ∀ i ∈ Ij,
        (∏ r : Fin d, boolToZeroOne ξ (i r)) = if ∀ r : Fin d, ξ (i r) then (1 : ℝ) else 0 :=
      fun i _ ↦ by
        by_cases h : ∀ r : Fin d, ξ (i r)
        · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
          exact Finset.prod_eq_one fun r _ ↦ by simp [boolToZeroOne, h r]
        · push Not at h; obtain ⟨r, hr⟩ := h
          have hfalse : ξ (i r) = false := Bool.eq_false_iff.mpr hr
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h' r) hr]
          exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [boolToZeroOne, hfalse])
    rw [Finset.sum_congr rfl hprod_ite, Finset.sum_boole]
    by_cases hξj : ξ j = true
    · simp only [boolToZeroOne, hξj, ↓reduceIte, mul_one]
      let Sξ := (Finset.univ.filter fun x : Fin n ↦ ξ x).erase j
      have hj_mem : j ∈ Finset.univ.filter fun x : Fin n ↦ ξ x :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hξj⟩
      have hSξ_card : Sξ.card = k - 1 := by
        rw [Finset.card_erase_of_mem hj_mem, mem_sliceBoolFinset_iff.mp hξ]
      let filtEquiv : {i : Fin d → Fin n // i ∈ Ij.filter (fun i ↦ ∀ r : Fin d, ξ (i r))} ≃
          {g : Fin (d - 1) → Fin n // Function.Injective g ∧ ∀ r, g r ∈ Sξ} :=
        { toFun := fun ⟨i, hi⟩ ↦ ⟨fun r ↦ i ⟨r.1 + 1, by omega⟩, by
            rw [Finset.mem_filter, Finset.mem_filter, mem_injTupleSet] at hi
            refine ⟨fun a b hab ↦ Fin.ext (by
              have hv := congrArg Fin.val (hi.1.1 hab); dsimp only at hv; omega),
              fun r ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ ?_,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2 _⟩⟩⟩
            have hv := congrArg Fin.val (hi.1.1 (hEq.trans hi.1.2.symm)); simp at hv⟩
          invFun := fun ⟨g, hg⟩ ↦ ⟨fun r ↦ if hr : r.1 = 0 then j else g ⟨r.1 - 1, by omega⟩, by
            rw [Finset.mem_filter, Finset.mem_filter, mem_injTupleSet]
            refine ⟨⟨fun a b hab ↦ ?_, by simp⟩, fun r ↦ ?_⟩
            · by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
              · exact Fin.ext (by omega)
              · simp only [ha, hb, ↓reduceDIte] at hab
                exact absurd hab.symm (Finset.mem_erase.mp (hg.2 _)).1
              · simp only [ha, hb, ↓reduceDIte] at hab
                exact absurd hab (Finset.mem_erase.mp (hg.2 _)).1
              · simp only [ha, hb, ↓reduceDIte] at hab
                have hv := congrArg Fin.val (hg.1 hab); dsimp only at hv; exact Fin.ext (by omega)
            · by_cases hr : r.1 = 0
              · simp [hr, hξj]
              · simp only [hr, ↓reduceDIte]
                exact (Finset.mem_filter.mp (Finset.mem_erase.mp (hg.2 _)).2).2⟩
          left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun r ↦ by
            by_cases hr : r.1 = 0
            · have h0 : r = ⟨0, hd⟩ := Fin.ext hr
              simp [h0, (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2]
            · simp only [hr, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp only; omega))
          right_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun r ↦ by simp) }
      have hcard := Fintype.card_congr filtEquiv
      simp only [Fintype.card_coe] at hcard
      rw [hcard, Fintype.card_subtype (fun g : Fin (d - 1) → Fin n ↦
          Function.Injective g ∧ ∀ r, g r ∈ Sξ),
        card_inj_into_finset, hSξ_card]
    · have hξj' : ξ j = false := Bool.eq_false_iff.mpr hξj
      simp only [boolToZeroOne, hξj', Bool.false_eq_true, ↓reduceIte, mul_zero]
      have hemp : Ij.filter (fun i ↦ ∀ r : Fin d, ξ (i r)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        rw [Finset.mem_filter, Finset.mem_filter] at hi
        have h0 := hi.2 ⟨0, hd⟩
        rw [hi.1.2, hξj'] at h0; exact Bool.false_ne_true h0
      rw [hemp, Finset.card_empty, Nat.cast_zero]
  have hmean_mul : (Ij.card : ℝ) * sliceProdMean n k d =
      (((k - 1).descFactorial (d - 1) : ℝ)) * ((k : ℝ) / (n : ℝ)) := by
    rw [hIj_card, sliceProdMean_def]
    by_cases hk1 : 1 ≤ k
    · have hn1 : 1 ≤ n := hk1.trans hk
      have hd_eq : (d - 1) + 1 = d := by omega
      have hden_pos : (0 : ℝ) < ((n - 1).descFactorial (d - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hnd : n.descFactorial d = n * (n - 1).descFactorial (d - 1) := by
        rw [← hd_eq]; exact descFactorial_succ_eq_mul n (d - 1)
      have hkd : k.descFactorial d = k * (k - 1).descFactorial (d - 1) := by
        rw [← hd_eq]; exact descFactorial_succ_eq_mul k (d - 1)
      rw [hkd, hnd, Nat.cast_mul, Nat.cast_mul]
      field_simp [hden_pos.ne', hn_pos.ne']
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [Nat.descFactorial_of_lt hd]
  rw [hdrop, hprod_sum, hmean_mul]; ring

/-- Quantitative oscillation bound (`e12.48`):
`osc(X) ≤ p^{2d-1} (15 d^2 / k)` for `1 ≤ d`, `1 ≤ k ≤ n`, `2d ≤ n`. -/
theorem boolPoly_tensorOsc_le {n k d : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hk : k ≤ n)
    (h2d : 2 * d ≤ n) :
    let p : ℝ := (k : ℝ) / (n : ℝ)
    tensorOsc hd h2d (sliceBoolMeasure n k) (sliceTensor n k d) ≤
      p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2 / (k : ℝ)) := by
  intro p
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hk)
  let c : ℝ := (((k - 1).descFactorial (d - 1) : ℝ) / (n : ℝ) ^ (d - 1))
  let Cosc : ℝ := p * (1 - p) * c ^ 2
  have hpw : ∀ ξ ∈ (sliceBoolFinset n k : Set (Fin n → Bool)),
      |(1 / (n : ℝ)) * ∑ j : Fin n, ((1 / (n : ℝ) ^ (d - 1)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
            sliceTensor n k d i ξ) ^ 2 -
        tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d)| =
      |Cosc - tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d)| := by
    intro ξ hξ
    rw [Finset.mem_coe] at hξ
    have hsum_j : ∑ j : Fin n, ((1 / (n : ℝ) ^ (d - 1)) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
          sliceTensor n k d i ξ) ^ 2 = c ^ 2 * ∑ j : Fin n, (boolToZeroOne ξ j - p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_sliceTensor_first_coord_eq hd hk h2d hξ j]
      dsimp only [c, p]; ring
    have hsum_bool : (1 / (n : ℝ)) * ∑ j : Fin n, (boolToZeroOne ξ j - p) ^ 2 = p * (1 - p) := by
      have hcard_k : ∑ j : Fin n, boolToZeroOne ξ j = (k : ℝ) := by
        have h1 : ∀ j : Fin n, boolToZeroOne ξ j = if ξ j = true then (1 : ℝ) else 0 := fun _ ↦ rfl
        simp_rw [h1, Finset.sum_boole, mem_sliceBoolFinset_iff.mp hξ]
      have hsq_sum : ∑ j : Fin n, (boolToZeroOne ξ j - p) ^ 2 =
          ∑ j : Fin n, (boolToZeroOne ξ j - 2 * p * boolToZeroOne ξ j + p ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sub_sq, boolToZeroOne_sq]; ring
      rw [hsq_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcard_k,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [p]; field_simp [hn_pos.ne']; ring
    rw [hsum_j, mul_left_comm, hsum_bool]
    dsimp only [Cosc]; ring_nf
  have hae : (fun ξ : Fin n → Bool ↦
      |(1 / (n : ℝ)) * ∑ j : Fin n, ((1 / (n : ℝ) ^ (d - 1)) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin d → Fin n ↦ i ⟨0, hd⟩ = j),
            sliceTensor n k d i ξ) ^ 2 -
        tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d)|) =ᵐ[sliceBoolMeasure n k]
      fun _ ↦ |Cosc - tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d)| := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := (sliceBoolFinset n k : Set (Fin n → Bool))ᶜ)
      (fun ξ hne hm ↦ hne (hpw ξ hm)) ?_
    rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete, sliceBoolMeasure_def]
    exact uniformOn_self (Set.toFinite _) (sliceBoolFinset_nonempty hk)
  rw [tensorOsc_def, integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  let ratio : ℝ := ((k - 1).descFactorial (d - 1) : ℝ) / (k : ℝ) ^ (d - 1)
  have hc_eq : c = p ^ (d - 1) * ratio := by
    dsimp only [c, ratio, p]; rw [div_pow]; field_simp [hk_pos.ne', hn_pos.ne']
  have hratio0 : 0 ≤ ratio := by dsimp only [ratio]; positivity
  have hratio1 : ratio ≤ 1 := by
    dsimp only [ratio]
    rw [div_le_one (pow_pos hk_pos _)]
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    exact (descFactorial_div_pow_le_one (k - 1) (d - 1)).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le _)
  have hratio_low : 1 - (d : ℝ) ^ 2 / (k : ℝ) ≤ ratio := by
    dsimp only [ratio]
    by_cases hk_ge_d : d ≤ k
    · have hprod_eq : ((k - 1).descFactorial (d - 1) : ℝ) / (k : ℝ) ^ (d - 1) =
          ∏ u ∈ Finset.range (d - 1), (1 - ((u + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        have hgen : ∀ m : ℕ, m ≤ k - 1 →
            ((k - 1).descFactorial m : ℝ) / (k : ℝ) ^ m =
              ∏ u ∈ Finset.range m, (1 - ((u + 1 : ℕ) : ℝ) / (k : ℝ)) := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Finset.prod_range_succ,
              mul_comm ((k - 1 - m : ℕ) : ℝ) _, ← div_mul_div_comm, ih (by omega)]
            congr 1
            have hcast : ((k - 1 - m : ℕ) : ℝ) = (k : ℝ) - ((m + 1 : ℕ) : ℝ) := by
              rw [Nat.cast_sub (by omega), Nat.cast_sub hk1, Nat.cast_add, Nat.cast_one]; ring
            rw [hcast, sub_div, div_self hk_pos.ne']
        exact hgen (d - 1) (by omega)
      rw [hprod_eq]
      obtain ⟨hlow, _⟩ := prod_one_sub_ge_one_sub_sum (m := d - 1)
        (f := fun u ↦ ((u + 1 : ℕ) : ℝ) / (k : ℝ)) fun u hu ↦
        ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : u + 1 ≤ k))⟩
      have hsum : ∑ u ∈ Finset.range (d - 1), ((u + 1 : ℕ) : ℝ) / (k : ℝ) ≤
          (d : ℝ) ^ 2 / (k : ℝ) := by
        calc ∑ u ∈ Finset.range (d - 1), ((u + 1 : ℕ) : ℝ) / (k : ℝ)
            ≤ ∑ _u ∈ Finset.range (d - 1), (d : ℝ) / (k : ℝ) :=
              Finset.sum_le_sum fun u hu ↦ div_le_div_of_nonneg_right
                (by have := Finset.mem_range.mp hu; exact_mod_cast (by omega : u + 1 ≤ d)) hk_pos.le
          _ = ((d - 1 : ℕ) : ℝ) * ((d : ℝ) / (k : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (d : ℝ) * ((d : ℝ) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d 1) (by positivity)
          _ = (d : ℝ) ^ 2 / (k : ℝ) := by ring
      linarith
    · have hklt : k < d := Nat.lt_of_not_ge hk_ge_d
      have hkm1 : k - 1 < d - 1 := by omega
      rw [Nat.descFactorial_of_lt hkm1, Nat.cast_zero, zero_div, sub_nonpos, one_le_div hk_pos]
      have hk_r : (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hklt.le
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
  have hCosc_bnd : |Cosc - p ^ (2 * d - 1) * (1 - p)| ≤
      p ^ (2 * d - 1) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by
    have hp_pow : p * (p ^ (d - 1)) ^ 2 = p ^ (2 * d - 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    have hCeq : Cosc = p ^ (2 * d - 1) * (1 - p) * ratio ^ 2 := by
      dsimp only [Cosc]; rw [hc_eq, mul_pow, ← hp_pow]; ring
    have hdif : Cosc - p ^ (2 * d - 1) * (1 - p) =
        -(p ^ (2 * d - 1) * (1 - p) * (1 - ratio ^ 2)) := by rw [hCeq]; ring
    have h1r0 : 0 ≤ 1 - ratio := sub_nonneg.mpr hratio1
    have hr2_0 : 0 ≤ 1 - ratio ^ 2 := sub_nonneg.mpr (pow_le_one₀ hratio0 hratio1)
    rw [hdif, abs_neg, abs_of_nonneg (by have : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity)]
    have hr2 : 1 - ratio ^ 2 ≤ 2 * (d : ℝ) ^ 2 / (k : ℝ) := by
      have h1r : 1 - ratio ≤ (d : ℝ) ^ 2 / (k : ℝ) := by linarith
      calc 1 - ratio ^ 2 = (1 + ratio) * (1 - ratio) := by ring
        _ ≤ 2 * ((d : ℝ) ^ 2 / (k : ℝ)) := mul_le_mul (by linarith) h1r h1r0 (by norm_num)
        _ = 2 * (d : ℝ) ^ 2 / (k : ℝ) := by ring
    have h1p1 : 1 - p ≤ 1 := by linarith
    calc p ^ (2 * d - 1) * (1 - p) * (1 - ratio ^ 2)
        ≤ p ^ (2 * d - 1) * 1 * (2 * (d : ℝ) ^ 2 / (k : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1p1 (pow_nonneg hp0 _)) hr2 hr2_0 (by positivity)
      _ = p ^ (2 * d - 1) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) := by ring
  have hdel := boolPoly_tensorDelta_sub_le hd hk1 hk h2d (s := 1) hd
  dsimp only at hdel
  rw [pow_one] at hdel
  have htri : |Cosc - tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d)| ≤
      |Cosc - p ^ (2 * d - 1) * (1 - p)| +
        |tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d) -
          p ^ (2 * d - 1) * (1 - p)| := by
    rw [abs_sub_comm (tensorDelta _ _ _ _ _)]
    exact abs_sub_le Cosc (p ^ (2 * d - 1) * (1 - p)) _
  have hterm_nn : 0 ≤ p ^ (2 * d - 1) * ((d : ℝ) ^ 2 / (k : ℝ)) := by positivity
  calc |Cosc - tensorDelta h2d 1 hd (sliceBoolMeasure n k) (sliceTensor n k d)|
      ≤ p ^ (2 * d - 1) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) +
          p ^ (2 * d - 1) * (12 * (d : ℝ) ^ 2 / (k : ℝ)) := htri.trans (add_le_add hCosc_bnd hdel)
    _ ≤ p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        linarith [show p ^ (2 * d - 1) * (2 * (d : ℝ) ^ 2 / (k : ℝ)) =
            2 * (p ^ (2 * d - 1) * ((d : ℝ) ^ 2 / (k : ℝ))) by ring,
          show p ^ (2 * d - 1) * (12 * (d : ℝ) ^ 2 / (k : ℝ)) =
            12 * (p ^ (2 * d - 1) * ((d : ℝ) ^ 2 / (k : ℝ))) by ring,
          show p ^ (2 * d - 1) * (15 * (d : ℝ) ^ 2 / (k : ℝ)) =
            15 * (p ^ (2 * d - 1) * ((d : ℝ) ^ 2 / (k : ℝ))) by ring]

/-- Vanishing global average (`e12.49`): `B(X) = 0` for the slice tensor `sliceTensor n k d`. -/
theorem boolPoly_tensorB_eq_zero {n k d : ℕ} (hk : k ≤ n) :
    tensorB (sliceBoolMeasure n k) (sliceTensor n k d) = 0 := by
  have hprob : IsProbabilityMeasure (sliceBoolMeasure n k) :=
    isProbabilityMeasure_sliceBoolMeasure hk
  have hpw : ∀ ξ ∈ (sliceBoolFinset n k : Set (Fin n → Bool)),
      ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, sliceTensor n k d i ξ) ^ 2 = 0 := by
    intro ξ hξ
    rw [Finset.mem_coe] at hξ
    have hsum0 : ∑ i : Fin d → Fin n, sliceTensor n k d i ξ = 0 := by
      have hdrop0 : ∑ i : Fin d → Fin n, sliceTensor n k d i ξ =
          ∑ i ∈ injTupleSet n d, sliceTensor n k d i ξ :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ by
          have hnot : ¬Function.Injective i := fun hinj ↦ hni (mem_injTupleSet.mpr hinj)
          simp [sliceTensor_apply, hnot]).symm
      have hdrop' : ∑ i ∈ injTupleSet n d, sliceTensor n k d i ξ =
          ∑ i ∈ injTupleSet n d, ((∏ r : Fin d, boolToZeroOne ξ (i r)) - sliceProdMean n k d) :=
        Finset.sum_congr rfl fun i hi ↦ by simp [sliceTensor_apply, mem_injTupleSet.mp hi]
      rw [hdrop0, hdrop', Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hprod_ite : ∀ i ∈ injTupleSet n d,
          (∏ r : Fin d, boolToZeroOne ξ (i r)) = if ∀ r : Fin d, ξ (i r) then (1 : ℝ) else 0 :=
        fun i _ ↦ by
          by_cases h : ∀ r : Fin d, ξ (i r)
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
            exact Finset.prod_eq_one fun r _ ↦ by simp [boolToZeroOne, h r]
          · push Not at h; obtain ⟨r, hr⟩ := h
            have hfalse : ξ (i r) = false := Bool.eq_false_iff.mpr hr
            rw [ite_eq_right_iff.mpr fun h' ↦ absurd (h' r) hr]
            exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [boolToZeroOne, hfalse])
      rw [Finset.sum_congr rfl hprod_ite, Finset.sum_boole]
      have hnum : ((injTupleSet n d).filter (fun i ↦ ∀ r : Fin d, ξ (i r))).card =
          k.descFactorial d := by
        have hfilt : (injTupleSet n d).filter (fun i ↦ ∀ r : Fin d, ξ (i r)) =
            Finset.univ.filter (fun i : Fin d → Fin n ↦
              Function.Injective i ∧ ∀ r : Fin d, i r ∈ Finset.univ.filter (fun x ↦ ξ x)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_injTupleSet]
        rw [hfilt, card_inj_into_finset, mem_sliceBoolFinset_iff.mp hξ]
      have hden : (injTupleSet n d).card = n.descFactorial d := by
        have hfilt : injTupleSet n d = Finset.univ.filter (fun i : Fin d → Fin n ↦
            Function.Injective i ∧ ∀ r : Fin d, i r ∈ (Finset.univ : Finset (Fin n))) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_injTupleSet,
            implies_true, and_true]
        rw [hfilt, card_inj_into_finset, Finset.card_univ, Fintype.card_fin]
      rw [hnum, hden, sliceProdMean_def]
      by_cases hdn : d ≤ n
      · have hpos : (n.descFactorial d : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hdn).ne'
        field_simp [hpos]; ring
      · have hklt : k < d := hk.trans_lt (Nat.lt_of_not_ge hdn)
        simp [Nat.descFactorial_of_lt (Nat.lt_of_not_ge hdn), Nat.descFactorial_of_lt hklt]
    rw [hsum0, mul_zero, zero_pow two_ne_zero]
  have hae : (fun ξ : Fin n → Bool ↦
      ((1 / (n : ℝ) ^ d) * ∑ i : Fin d → Fin n, sliceTensor n k d i ξ) ^ 2) =ᵐ[sliceBoolMeasure n k]
      fun _ ↦ (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := (sliceBoolFinset n k : Set (Fin n → Bool))ᶜ)
      (fun ξ hne hm ↦ hne (hpw ξ hm)) ?_
    rw [prob_compl_eq_zero_iff MeasurableSet.of_discrete, sliceBoolMeasure_def]
    exact uniformOn_self (Set.toFinite _) (sliceBoolFinset_nonempty hk)
  rw [tensorB_def, integral_congr_ae hae, integral_zero]

end MomentEstimates

end Papers.arxiv_2205_00708


