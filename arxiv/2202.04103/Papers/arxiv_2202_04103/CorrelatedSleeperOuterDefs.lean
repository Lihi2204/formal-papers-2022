module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2202_04103.TensorNorms
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs
public import Papers.arxiv_2202_04103.PostselectedInflationMain
public import Papers.arxiv_2202_04103.CorrelatedSleeperDefs

import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Correlated Sleeper Problem: Specialized Inflation Outer Approximation $\mathcal{I}^{(s)}$

Formalizes the specialized postselected inflation outer approximation $\mathcal{I}^{(s)}$ from
`arXiv:2202.04103v1` (Sections 7.2–7.3, Appendix C.2): $4 \times 4$ strategies `BinaryMatrix4`,
$S_4 \times S_4$ symmetry `permuteMatrix`, inflation operators `scInfPMF1`–`scInfPMF4`, targets
`targetInf1`–`targetInf4`, `sleeperInfOuterSet` and its LP equivalence `sleeperInfOuterSet_eq_LP`,
`paramSleeperPMF`, and certification `sleeperDetFeasible_subset_sleeperInfOuterSet`
($\mathcal{L} \subseteq \mathcal{I}^{(s)}$) under standard Lean axioms.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
-  (–):
  `scInfPMF1`–`scInfPMF4`, `targetInf1`–`targetInf4`, `sleeperInfOuterSet`,
  `sleeperInfOuterParamSet`.
- :
  `sleeperDetFeasible_subset_sleeperInfOuterSet`,
  `sleeperFeasibleParamSet_subset_sleeperInfOuterParamSet`.
- Section 7.3 and Appendix C.2:
  `BinaryMatrix4`, `card_binaryMatrix4`, `permuteMatrix`, `scInfPMF1_permuteMatrix`–
  `scInfPMF4_permuteMatrix`, `sleeperInfOuterLPSet`, `sleeperInfOuterSet_eq_LP`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

section BinaryMatrices

/-- Deterministic $4 \times 4$ binary strategy matrices $M \in \{0, 1\}^{4 \times 4}$. -/
abbrev BinaryMatrix4 : Type := Fin 4 → Fin 4 → Fin 2

/-- Cardinality of `BinaryMatrix4`: $2^{16}$. -/
theorem card_binaryMatrix4 : Fintype.card BinaryMatrix4 = 2 ^ 16 := by simp [BinaryMatrix4]

/-- Row and column permutation action of $S_4 \times S_4$ on `BinaryMatrix4`. -/
def permuteMatrix (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) : BinaryMatrix4 :=
  fun i j ↦ M (σ i) (π j)

theorem permuteMatrix_def (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    permuteMatrix σ π M = fun i j ↦ M (σ i) (π j) := by rfl

@[simp, grind =] theorem permuteMatrix_apply (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4)
    (i j : Fin 4) : permuteMatrix σ π M i j = M (σ i) (π j) := by rfl

@[simp] theorem permuteMatrix_id (M : BinaryMatrix4) : permuteMatrix 1 1 M = M := by ext i j; rfl

theorem permuteMatrix_mul (σ₁ σ₂ π₁ π₂ : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    permuteMatrix σ₁ π₁ (permuteMatrix σ₂ π₂ M) = permuteMatrix (σ₂ * σ₁) (π₂ * π₁) M := by
  ext i j; rfl

@[simp] theorem permuteMatrix_inv_cancel (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    permuteMatrix σ⁻¹ π⁻¹ (permuteMatrix σ π M) = M := by
  rw [permuteMatrix_mul, mul_inv_cancel, mul_inv_cancel, permuteMatrix_id]

end BinaryMatrices

section InflationOperators

/-- Witness that `Fin 2 ↪ Fin 4` is nonempty. -/
scoped instance instNonemptyFinEmb24 : Nonempty (Fin 2 ↪ Fin 4) := ⟨Fin.castLEEmb (by decide)⟩

/-- Witness that `Fin 4 ↪ Fin 4` is nonempty. -/
scoped instance instNonemptyFinEmb44 : Nonempty (Fin 4 ↪ Fin 4) := ⟨Function.Embedding.refl _⟩

private lemma card_emb24 : Fintype.card (Fin 2 ↪ Fin 4) * Fintype.card (Fin 4 ↪ Fin 4) = 288 := by
  simp [Fintype.card_embedding_eq]

private lemma card_emb44 : Fintype.card (Fin 4 ↪ Fin 4) * Fintype.card (Fin 4 ↪ Fin 4) = 576 := by
  simp [Fintype.card_embedding_eq]

private def uniformProdPMF {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (f : I → J → A) : PMF A :=
  (PMF.uniformFintype I).bind fun α ↦ (PMF.uniformFintype J).map fun β ↦ f α β

private lemma uniformProdPMF_apply {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [DecidableEq A] (f : I → J → A) (a : A) :
    uniformProdPMF f a = ((Fintype.card I * Fintype.card J : ℕ) : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : I × J ↦ f p.1 p.2 = a).card : ℝ≥0∞) := by
  rw [uniformProdPMF, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype]
  have hinner : ∀ α : I,
      (∑ β : J, @ite ℝ≥0∞ (a = f α β) (Classical.propDecidable _)
          (Fintype.card J : ℝ≥0∞)⁻¹ 0) =
        (Fintype.card J : ℝ≥0∞)⁻¹ * ∑ β : J, if f α β = a then (1 : ℝ≥0∞) else 0 := fun α ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h : f α β = a <;> simp [h, mt Eq.symm]
  simp_rw [hinner, ← mul_assoc, ← Finset.mul_sum]
  have hI0 : (Fintype.card I : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [Nat.cast_mul, ENNReal.mul_inv (Or.inl hI0) (Or.inl (ENNReal.natCast_ne_top _)),
    ← Fintype.sum_prod_type', Finset.sum_boole]

private lemma toReal_uniformProdPMF_apply {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] [DecidableEq A] (f : I → J → A) (a : A) :
    (uniformProdPMF f a).toReal = ((Fintype.card I * Fintype.card J : ℕ) : ℝ)⁻¹ *
      ∑ α : I, ∑ β : J, if f α β = a then (1 : ℝ) else 0 := by
  rw [uniformProdPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, Finset.card_filter, Nat.cast_sum, ← Fintype.sum_prod_type']
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

private lemma uniformProdPMF_comp_equiv {I J A : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [Nonempty J] (e₁ : I ≃ I) (e₂ : J ≃ J) (f : I → J → A) :
    uniformProdPMF (fun α β ↦ f (e₁ α) (e₂ β)) = uniformProdPMF f := by
  classical
  ext a; rw [uniformProdPMF_apply, uniformProdPMF_apply]
  congr 2; exact Finset.card_equiv (e₁.prodCongr e₂) fun ⟨α, β⟩ ↦ by simp

private def embPerm (σ : Equiv.Perm (Fin 4)) (k : ℕ) : (Fin k ↪ Fin 4) ≃ (Fin k ↪ Fin 4) :=
  ⟨fun α ↦ α.trans σ.toEmbedding, fun α ↦ α.trans σ.symm.toEmbedding,
    fun α ↦ by ext i; simp, fun α ↦ by ext i; simp⟩

/-- First postselected inflation operator (, $m_1 = 2$ on
$\scnetone$). -/
def scInfPMF1 (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 2 ↪ Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 4 ↪ Fin 4)).map fun β ↦
      (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 1) (β 3))

theorem scInfPMF1_def (M : BinaryMatrix4) :
    scInfPMF1 M = (PMF.uniformFintype (Fin 2 ↪ Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 4 ↪ Fin 4)).map fun β ↦
        (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 1) (β 3)) := by rfl

@[simp, grind =] theorem scInfPMF1_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    scInfPMF1 M a = (288 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : (Fin 2 ↪ Fin 4) × (Fin 4 ↪ Fin 4) ↦
        (M (p.1 0) (p.2 0), M (p.1 0) (p.2 1), M (p.1 1) (p.2 2),
          M (p.1 1) (p.2 3)) = a).card : ℝ≥0∞) := by
  rw [show scInfPMF1 M = uniformProdPMF _ from rfl, uniformProdPMF_apply, card_emb24]; rfl

theorem toReal_scInfPMF1_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (scInfPMF1 M a).toReal = (288 : ℝ)⁻¹ * ∑ α : Fin 2 ↪ Fin 4, ∑ β : Fin 4 ↪ Fin 4,
      if (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 1) (β 3)) = a
      then (1 : ℝ) else 0 := by
  rw [show scInfPMF1 M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply, card_emb24]
  norm_num

/-- Second postselected inflation operator ($m_2 = 2$ on $\scnettwo$). -/
def scInfPMF2 (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 4 ↪ Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 2 ↪ Fin 4)).map fun β ↦
      (M (α 0) (β 0), M (α 1) (β 0), M (α 2) (β 1), M (α 3) (β 1))

theorem scInfPMF2_def (M : BinaryMatrix4) :
    scInfPMF2 M = (PMF.uniformFintype (Fin 4 ↪ Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 2 ↪ Fin 4)).map fun β ↦
        (M (α 0) (β 0), M (α 1) (β 0), M (α 2) (β 1), M (α 3) (β 1)) := by rfl

@[simp, grind =] theorem scInfPMF2_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    scInfPMF2 M a = (288 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : (Fin 4 ↪ Fin 4) × (Fin 2 ↪ Fin 4) ↦
        (M (p.1 0) (p.2 0), M (p.1 1) (p.2 0), M (p.1 2) (p.2 1),
          M (p.1 3) (p.2 1)) = a).card : ℝ≥0∞) := by
  rw [show scInfPMF2 M = uniformProdPMF _ from rfl, uniformProdPMF_apply, Nat.mul_comm,
    card_emb24]; rfl

theorem toReal_scInfPMF2_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (scInfPMF2 M a).toReal = (288 : ℝ)⁻¹ * ∑ α : Fin 4 ↪ Fin 4, ∑ β : Fin 2 ↪ Fin 4,
      if (M (α 0) (β 0), M (α 1) (β 0), M (α 2) (β 1), M (α 3) (β 1)) = a
      then (1 : ℝ) else 0 := by
  rw [show scInfPMF2 M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply, Nat.mul_comm,
    card_emb24]; norm_num

/-- Third postselected inflation operator ($m_3 = 4$ on $\scnetthree$). -/
def scInfPMF3 (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 4 ↪ Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 4 ↪ Fin 4)).map fun β ↦
      (M (α 0) (β 0), M (α 1) (β 1), M (α 2) (β 2), M (α 3) (β 3))

theorem scInfPMF3_def (M : BinaryMatrix4) :
    scInfPMF3 M = (PMF.uniformFintype (Fin 4 ↪ Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 4 ↪ Fin 4)).map fun β ↦
        (M (α 0) (β 0), M (α 1) (β 1), M (α 2) (β 2), M (α 3) (β 3)) := by rfl

@[simp, grind =] theorem scInfPMF3_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    scInfPMF3 M a = (576 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : (Fin 4 ↪ Fin 4) × (Fin 4 ↪ Fin 4) ↦
        (M (p.1 0) (p.2 0), M (p.1 1) (p.2 1), M (p.1 2) (p.2 2),
          M (p.1 3) (p.2 3)) = a).card : ℝ≥0∞) := by
  rw [show scInfPMF3 M = uniformProdPMF _ from rfl, uniformProdPMF_apply, card_emb44]; rfl

theorem toReal_scInfPMF3_apply (M : BinaryMatrix4) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (scInfPMF3 M a).toReal = (576 : ℝ)⁻¹ * ∑ α : Fin 4 ↪ Fin 4, ∑ β : Fin 4 ↪ Fin 4,
      if (M (α 0) (β 0), M (α 1) (β 1), M (α 2) (β 2), M (α 3) (β 3)) = a
      then (1 : ℝ) else 0 := by
  rw [show scInfPMF3 M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply, card_emb44]
  norm_num

/-- Fourth postselected inflation operator (, $m_4 = 1$ on
$\scnetfour$). -/
def scInfPMF4 (M : BinaryMatrix4) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (PMF.uniformFintype (Fin 4 ↪ Fin 4)).bind fun α ↦
    (PMF.uniformFintype (Fin 4 ↪ Fin 4)).map fun β ↦
      (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 2) (β 2), M (α 3) (β 3))

theorem scInfPMF4_def (M : BinaryMatrix4) :
    scInfPMF4 M = (PMF.uniformFintype (Fin 4 ↪ Fin 4)).bind fun α ↦
      (PMF.uniformFintype (Fin 4 ↪ Fin 4)).map fun β ↦
        (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 2) (β 2), M (α 3) (β 3)) := by rfl

@[simp, grind =] theorem scInfPMF4_apply (M : BinaryMatrix4)
    (a : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    scInfPMF4 M a = (576 : ℝ≥0∞)⁻¹ *
      ((Finset.univ.filter fun p : (Fin 4 ↪ Fin 4) × (Fin 4 ↪ Fin 4) ↦
        (M (p.1 0) (p.2 0), M (p.1 0) (p.2 1), M (p.1 1) (p.2 2), M (p.1 2) (p.2 2),
          M (p.1 3) (p.2 3)) = a).card : ℝ≥0∞) := by
  rw [show scInfPMF4 M = uniformProdPMF _ from rfl, uniformProdPMF_apply, card_emb44]; rfl

theorem toReal_scInfPMF4_apply (M : BinaryMatrix4)
    (a : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (scInfPMF4 M a).toReal = (576 : ℝ)⁻¹ * ∑ α : Fin 4 ↪ Fin 4, ∑ β : Fin 4 ↪ Fin 4,
      if (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 2) (β 2), M (α 3) (β 3)) = a
      then (1 : ℝ) else 0 := by
  rw [show scInfPMF4 M = uniformProdPMF _ from rfl, toReal_uniformProdPMF_apply, card_emb44]
  norm_num

/-- $S_4 \times S_4$ invariance of `scInfPMF1`. -/
theorem scInfPMF1_permuteMatrix (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    scInfPMF1 (permuteMatrix σ π M) = scInfPMF1 M :=
  uniformProdPMF_comp_equiv (embPerm σ 2) (embPerm π 4)
    fun α β ↦ (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 1) (β 3))

/-- $S_4 \times S_4$ invariance of `scInfPMF2`. -/
theorem scInfPMF2_permuteMatrix (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    scInfPMF2 (permuteMatrix σ π M) = scInfPMF2 M :=
  uniformProdPMF_comp_equiv (embPerm σ 4) (embPerm π 2)
    fun α β ↦ (M (α 0) (β 0), M (α 1) (β 0), M (α 2) (β 1), M (α 3) (β 1))

/-- $S_4 \times S_4$ invariance of `scInfPMF3`. -/
theorem scInfPMF3_permuteMatrix (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    scInfPMF3 (permuteMatrix σ π M) = scInfPMF3 M :=
  uniformProdPMF_comp_equiv (embPerm σ 4) (embPerm π 4)
    fun α β ↦ (M (α 0) (β 0), M (α 1) (β 1), M (α 2) (β 2), M (α 3) (β 3))

/-- $S_4 \times S_4$ invariance of `scInfPMF4`. -/
theorem scInfPMF4_permuteMatrix (σ π : Equiv.Perm (Fin 4)) (M : BinaryMatrix4) :
    scInfPMF4 (permuteMatrix σ π M) = scInfPMF4 M :=
  uniformProdPMF_comp_equiv (embPerm σ 4) (embPerm π 4)
    fun α β ↦ (M (α 0) (β 0), M (α 0) (β 1), M (α 1) (β 2), M (α 2) (β 2), M (α 3) (β 3))

private lemma pmf_map_equiv_apply_local {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    (q.map e) b = q (e.symm b) := by
  classical
  rw [PMF.map_apply]
  exact (tsum_eq_single (e.symm b) fun a ha ↦ by
    have hne : b ≠ e a := fun h ↦ ha (e.injective (by simp [h])); simp [hne]).trans (by simp)

private def prodPairEquiv : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
  ⟨fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2), fun x ↦ ((x.1, x.2.1), (x.2.2.1, x.2.2.2)),
    fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩

/-- Target distribution $p_1 \otimes p_1$ for the first inflation constraint. -/
def targetInf1 (p₁ : PMF (Fin 2 × Fin 2)) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (p₁.prod p₁).map fun ((a, b), (c, d)) ↦ (a, b, c, d)

theorem targetInf1_def (p₁ : PMF (Fin 2 × Fin 2)) :
    targetInf1 p₁ = (p₁.prod p₁).map fun ((a, b), (c, d)) ↦ (a, b, c, d) := by rfl

@[simp, grind =] theorem targetInf1_apply (p₁ : PMF (Fin 2 × Fin 2))
    (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    targetInf1 p₁ a = p₁ (a.1, a.2.1) * p₁ (a.2.2.1, a.2.2.2) := by
  change ((p₁.prod p₁).map prodPairEquiv) a = _
  rw [pmf_map_equiv_apply_local _ prodPairEquiv a, PMF.prod_apply]; rfl

theorem toReal_targetInf1_apply (p₁ : PMF (Fin 2 × Fin 2)) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (targetInf1 p₁ a).toReal = (p₁ (a.1, a.2.1)).toReal * (p₁ (a.2.2.1, a.2.2.2)).toReal := by
  rw [targetInf1_apply, ENNReal.toReal_mul]

/-- Target distribution $p_2 \otimes p_2$ for the second inflation constraint. -/
def targetInf2 (p₂ : PMF (Fin 2 × Fin 2)) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (p₂.prod p₂).map fun ((a, b), (c, d)) ↦ (a, b, c, d)

theorem targetInf2_def (p₂ : PMF (Fin 2 × Fin 2)) :
    targetInf2 p₂ = (p₂.prod p₂).map fun ((a, b), (c, d)) ↦ (a, b, c, d) := by rfl

@[simp, grind =] theorem targetInf2_apply (p₂ : PMF (Fin 2 × Fin 2))
    (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    targetInf2 p₂ a = p₂ (a.1, a.2.1) * p₂ (a.2.2.1, a.2.2.2) := by
  change ((p₂.prod p₂).map prodPairEquiv) a = _
  rw [pmf_map_equiv_apply_local _ prodPairEquiv a, PMF.prod_apply]; rfl

theorem toReal_targetInf2_apply (p₂ : PMF (Fin 2 × Fin 2)) (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (targetInf2 p₂ a).toReal = (p₂ (a.1, a.2.1)).toReal * (p₂ (a.2.2.1, a.2.2.2)).toReal := by
  rw [targetInf2_apply, ENNReal.toReal_mul]

/-- Target uniform distribution $U_2^{\otimes 4}$ for the third inflation constraint. -/
def targetInf3 : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (powPMF 4 (PMF.uniformFintype (Fin 2))).map fun x ↦ (x 0, x 1, x 2, x 3)

theorem targetInf3_def :
    targetInf3 = (powPMF 4 (PMF.uniformFintype (Fin 2))).map fun x ↦ (x 0, x 1, x 2, x 3) := by
  rfl

@[simp, grind =] theorem targetInf3_apply (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    targetInf3 a = (16 : ℝ≥0∞)⁻¹ := by
  let e : (Fin 4 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun x ↦ (x 0, x 1, x 2, x 3), fun x ↦ ![x.1, x.2.1, x.2.2.1, x.2.2.2],
      fun x ↦ by funext i; fin_cases i <;> rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  change ((powPMF 4 (PMF.uniformFintype (Fin 2))).map e) a = _
  rw [pmf_map_equiv_apply_local _ e a, powPMF_apply, Fin.prod_univ_four]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, Nat.cast_ofNat]
  rw [show (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * 2⁻¹ * 2⁻¹ = ((2 : ℝ≥0∞) ^ 4)⁻¹ from by rw [ENNReal.inv_pow]; ring]
  norm_num

theorem toReal_targetInf3_apply (a : Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (targetInf3 a).toReal = 1 / 16 := by
  rw [targetInf3_apply, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- Target distribution $p_1 \otimes p_2 \otimes U_2$. -/
def targetInf4 (p₁ p₂ : PMF (Fin 2 × Fin 2)) : PMF (Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
  (p₁.prod (p₂.prod (PMF.uniformFintype (Fin 2)))).map
    fun ((a, b), ((c, d), e)) ↦ (a, b, c, d, e)

theorem targetInf4_def (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    targetInf4 p₁ p₂ = (p₁.prod (p₂.prod (PMF.uniformFintype (Fin 2)))).map
      fun ((a, b), ((c, d), e)) ↦ (a, b, c, d, e) := by rfl

@[simp, grind =] theorem targetInf4_apply (p₁ p₂ : PMF (Fin 2 × Fin 2))
    (a : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    targetInf4 p₁ p₂ a = p₁ (a.1, a.2.1) * p₂ (a.2.2.1, a.2.2.2.1) * (2 : ℝ≥0∞)⁻¹ := by
  let e : (Fin 2 × Fin 2) × ((Fin 2 × Fin 2) × Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 :=
    ⟨fun p ↦ (p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2),
      fun x ↦ ((x.1, x.2.1), ((x.2.2.1, x.2.2.2.1), x.2.2.2.2)),
      fun ⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩
  change ((p₁.prod (p₂.prod (PMF.uniformFintype (Fin 2)))).map e) a = _
  rw [pmf_map_equiv_apply_local _ e a, PMF.prod_apply, PMF.prod_apply, PMF.uniformFintype_apply,
    Fintype.card_fin, Nat.cast_ofNat, mul_assoc]; rfl

theorem toReal_targetInf4_apply (p₁ p₂ : PMF (Fin 2 × Fin 2))
    (a : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2) :
    (targetInf4 p₁ p₂ a).toReal =
      (p₁ (a.1, a.2.1)).toReal * (p₂ (a.2.2.1, a.2.2.2.1)).toReal / 2 := by
  rw [targetInf4_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, div_eq_mul_inv]

end InflationOperators

section OuterApproximationSet

/-- Specialized postselected inflation outer approximation $\mathcal{I}^{(s)}$. -/
def sleeperInfOuterSet : Set (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
      (A : Fin 4 → Fin 4 → Ω → Fin 2) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
      (∀ a, (∫⁻ ω, scInfPMF1 (fun i j ↦ A i j ω) a ∂Λ) = targetInf1 p.1 a) ∧
      (∀ a, (∫⁻ ω, scInfPMF2 (fun i j ↦ A i j ω) a ∂Λ) = targetInf2 p.2 a) ∧
      (∀ a, (∫⁻ ω, scInfPMF3 (fun i j ↦ A i j ω) a ∂Λ) = targetInf3 a) ∧
      (∀ a, (∫⁻ ω, scInfPMF4 (fun i j ↦ A i j ω) a ∂Λ) = targetInf4 p.1 p.2 a)}

theorem sleeperInfOuterSet_def :
    sleeperInfOuterSet =
      {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
          (A : Fin 4 → Fin 4 → Ω → Fin 2) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
          (∀ a, (∫⁻ ω, scInfPMF1 (fun i j ↦ A i j ω) a ∂Λ) = targetInf1 p.1 a) ∧
          (∀ a, (∫⁻ ω, scInfPMF2 (fun i j ↦ A i j ω) a ∂Λ) = targetInf2 p.2 a) ∧
          (∀ a, (∫⁻ ω, scInfPMF3 (fun i j ↦ A i j ω) a ∂Λ) = targetInf3 a) ∧
          (∀ a, (∫⁻ ω, scInfPMF4 (fun i j ↦ A i j ω) a ∂Λ) = targetInf4 p.1 p.2 a)} := by rfl

theorem mem_sleeperInfOuterSet_iff (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    p ∈ sleeperInfOuterSet ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (Λ : Measure Ω) (_ : IsProbabilityMeasure Λ)
        (A : Fin 4 → Fin 4 → Ω → Fin 2) (_ : ∀ i j a, MeasurableSet {ω : Ω | A i j ω = a}),
        (∀ a, (∫⁻ ω, scInfPMF1 (fun i j ↦ A i j ω) a ∂Λ) = targetInf1 p.1 a) ∧
        (∀ a, (∫⁻ ω, scInfPMF2 (fun i j ↦ A i j ω) a ∂Λ) = targetInf2 p.2 a) ∧
        (∀ a, (∫⁻ ω, scInfPMF3 (fun i j ↦ A i j ω) a ∂Λ) = targetInf3 a) ∧
        (∀ a, (∫⁻ ω, scInfPMF4 (fun i j ↦ A i j ω) a ∂Λ) = targetInf4 p.1 p.2 a) := Iff.rfl

/-- Finite linear-program characterization of $\mathcal{I}^{(s)}$ over `PMF BinaryMatrix4`. -/
def sleeperInfOuterLPSet : Set (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :=
  {p | ∃ Λ : PMF BinaryMatrix4,
    Λ.bind scInfPMF1 = targetInf1 p.1 ∧ Λ.bind scInfPMF2 = targetInf2 p.2 ∧
    Λ.bind scInfPMF3 = targetInf3 ∧ Λ.bind scInfPMF4 = targetInf4 p.1 p.2}

theorem sleeperInfOuterLPSet_def :
    sleeperInfOuterLPSet =
      {p | ∃ Λ : PMF BinaryMatrix4,
        Λ.bind scInfPMF1 = targetInf1 p.1 ∧ Λ.bind scInfPMF2 = targetInf2 p.2 ∧
        Λ.bind scInfPMF3 = targetInf3 ∧ Λ.bind scInfPMF4 = targetInf4 p.1 p.2} := by rfl

@[simp, grind =] theorem mem_sleeperInfOuterLPSet_iff
    (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    p ∈ sleeperInfOuterLPSet ↔
      ∃ Λ : PMF BinaryMatrix4,
        Λ.bind scInfPMF1 = targetInf1 p.1 ∧ Λ.bind scInfPMF2 = targetInf2 p.2 ∧
        Λ.bind scInfPMF3 = targetInf3 ∧ Λ.bind scInfPMF4 = targetInf4 p.1 p.2 := Iff.rfl

private lemma lintegral_comp_matrix_eq_bind {Ω β : Type} [MeasurableSpace Ω] (Λ : Measure Ω)
    (Φ : Ω → BinaryMatrix4) (hΦ : ∀ M : BinaryMatrix4, MeasurableSet {ω | Φ ω = M})
    (Λ_fin : PMF BinaryMatrix4) (hΛ_fin : ∀ M, Λ_fin M = Λ {ω | Φ ω = M})
    (K : BinaryMatrix4 → PMF β) (a : β) : (∫⁻ ω, K (Φ ω) a ∂Λ) = (Λ_fin.bind K) a := by
  classical
  have hlin : (fun ω ↦ K (Φ ω) a) =
      fun ω ↦ ∑ M : BinaryMatrix4, ({ω' | Φ ω' = M}).indicator (fun _ ↦ K M a) ω := by
    ext ω; symm; rw [Finset.sum_eq_single (Φ ω)]
    · rw [Set.indicator_of_mem rfl]
    · intro M _ hne; rw [Set.indicator_of_notMem (fun (h : Φ ω = M) ↦ hne h.symm)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hlin, lintegral_finsetSum' Finset.univ
    fun M _ ↦ (Measurable.indicator measurable_const (hΦ M)).aemeasurable,
    PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [lintegral_indicator (hΦ M), lintegral_const, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, hΛ_fin M, mul_comm]

/-- Equivalence between `sleeperInfOuterSet` and `sleeperInfOuterLPSet`. -/
theorem sleeperInfOuterSet_eq_LP : sleeperInfOuterSet = sleeperInfOuterLPSet := by
  classical
  ext p; rw [mem_sleeperInfOuterSet_iff, mem_sleeperInfOuterLPSet_iff]; constructor
  · rintro ⟨Ω, hΩ, Λ, hΛ, A, hA, h1, h2, h3, h4⟩
    let Φ : Ω → BinaryMatrix4 := fun ω i j ↦ A i j ω
    have hΦ : ∀ M : BinaryMatrix4, MeasurableSet {ω | Φ ω = M} := fun M ↦ by
      rw [show {ω : Ω | Φ ω = M} = ⋂ i : Fin 4, ⋂ j : Fin 4, {ω | A i j ω = M i j} from by
        ext; simp [Φ, funext_iff]]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ hA i j (M i j)
    have hsum1 : ∑ M : BinaryMatrix4, Λ {ω | Φ ω = M} = 1 := by
      have hdisj : (↑(Finset.univ : Finset BinaryMatrix4) : Set BinaryMatrix4).PairwiseDisjoint
          (fun M ↦ {ω | Φ ω = M}) := fun _ _ _ _ hne ↦ by
        rw [Function.onFun, Set.disjoint_left]; intro _ m₁ m₂; exact hne (m₁.symm.trans m₂)
      rw [← measure_biUnion_finset hdisj (fun M _ ↦ hΦ M),
        show (⋃ M ∈ Finset.univ, {ω | Φ ω = M}) = Set.univ from by ext; simp, measure_univ]
    let Λ_fin : PMF BinaryMatrix4 := PMF.ofFintype (fun M ↦ Λ {ω | Φ ω = M}) hsum1
    have hbind := fun {β : Type} (K : BinaryMatrix4 → PMF β) (t : PMF β)
        (h : ∀ a, (∫⁻ ω, K (Φ ω) a ∂Λ) = t a) ↦ PMF.ext fun a ↦
      (lintegral_comp_matrix_eq_bind Λ Φ hΦ Λ_fin (fun _ ↦ rfl) K a).symm.trans (h a)
    exact ⟨Λ_fin, hbind scInfPMF1 _ h1, hbind scInfPMF2 _ h2, hbind scInfPMF3 _ h3,
      hbind scInfPMF4 _ h4⟩
  · rintro ⟨Λ, h1, h2, h3, h4⟩
    have htop : ∀ {β : Type} (K : BinaryMatrix4 → PMF β) (t : PMF β), Λ.bind K = t →
        ∀ a, (∫⁻ M : BinaryMatrix4, K M a ∂Λ.toMeasure) = t a := fun K t h a ↦ by
      rw [← h, PMF.bind_apply, tsum_fintype, MeasureTheory.lintegral_fintype]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton Λ M (MeasurableSet.singleton M), mul_comm]
    exact ⟨BinaryMatrix4, inferInstance, Λ.toMeasure, inferInstance, (fun i j M ↦ M i j),
      (fun i j a ↦ show MeasurableSet ((fun M : BinaryMatrix4 ↦ M i j) ⁻¹' {a}) from
        ((measurable_pi_apply j).comp (measurable_pi_apply i)) (MeasurableSet.singleton a)),
      htop scInfPMF1 _ h1, htop scInfPMF2 _ h2, htop scInfPMF3 _ h3, htop scInfPMF4 _ h4⟩

/-- Characterization of membership in `sleeperInfOuterSet` via the finite LP. -/
theorem mem_sleeperInfOuterSet_iff_LP (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    p ∈ sleeperInfOuterSet ↔
      ∃ Λ : PMF BinaryMatrix4,
        Λ.bind scInfPMF1 = targetInf1 p.1 ∧ Λ.bind scInfPMF2 = targetInf2 p.2 ∧
        Λ.bind scInfPMF3 = targetInf3 ∧ Λ.bind scInfPMF4 = targetInf4 p.1 p.2 := by
  rw [sleeperInfOuterSet_eq_LP, mem_sleeperInfOuterLPSet_iff]

private lemma paramSleeperPMF_sum_eq_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∑ a : Fin 2 × Fin 2, ENNReal.ofReal (if a.1 = a.2 then t else 1 / 2 - t) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ by split_ifs <;> linarith]
  have hsum : (∑ a : Fin 2 × Fin 2, if a.1 = a.2 then t else 1 / 2 - t) = 1 := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide]; ring
  rw [hsum, ENNReal.ofReal_one]

/-- Parametrized `PMF (Fin 2 × Fin 2)` sending `(0, 0), (1, 1) ↦ t` and `(0, 1), (1, 0) ↦ 1/2 - t`
for `t ∈ [0, 1/2]`. -/
def paramSleeperPMF (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (if a.1 = a.2 then t else 1 / 2 - t))
    (paramSleeperPMF_sum_eq_one ht0 ht1)

@[simp, grind =] theorem paramSleeperPMF_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (a : Fin 2 × Fin 2) :
    paramSleeperPMF t ht0 ht1 a = ENNReal.ofReal (if a.1 = a.2 then t else 1 / 2 - t) := by rfl

theorem paramSleeperPMF_def (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    paramSleeperPMF t ht0 ht1 =
      PMF.ofFintype (fun a ↦ ENNReal.ofReal (if a.1 = a.2 then t else 1 / 2 - t))
        (by simpa [paramSleeperPMF_apply, tsum_fintype] using
          (paramSleeperPMF t ht0 ht1).tsum_coe) := by ext a; rfl

theorem toReal_paramSleeperPMF_apply (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (a : Fin 2 × Fin 2) :
    (paramSleeperPMF t ht0 ht1 a).toReal = if a.1 = a.2 then t else 1 / 2 - t := by
  rw [paramSleeperPMF_apply, ENNReal.toReal_ofReal (by split_ifs <;> linarith)]

/-- Every `(p₁, p₂) ∈ sleeperStochasticFeasible` is given by `paramSleeperPMF`. -/
theorem eq_paramSleeperPMF_of_mem_sleeperStochasticFeasible {p₁ p₂ : PMF (Fin 2 × Fin 2)}
    (hp : (p₁, p₂) ∈ sleeperStochasticFeasible) :
    ∃ (h1 : 0 ≤ (p₁ (0, 0)).toReal ∧ (p₁ (0, 0)).toReal ≤ 1 / 2)
      (h2 : 0 ≤ (p₂ (0, 0)).toReal ∧ (p₂ (0, 0)).toReal ≤ 1 / 2),
      p₁ = paramSleeperPMF (p₁ (0, 0)).toReal h1.1 h1.2 ∧
      p₂ = paramSleeperPMF (p₂ (0, 0)).toReal h2.1 h2.2 := by
  obtain ⟨⟨h1_11, h1_01, h1_10, h1_0, h1_half⟩, ⟨h2_11, h2_01, h2_10, h2_0, h2_half⟩⟩ :=
    sleeper_param_eq hp
  refine ⟨⟨h1_0, h1_half⟩, ⟨h2_0, h2_half⟩, ?_, ?_⟩
  · ext ⟨a, b⟩; rw [← ENNReal.ofReal_toReal (p₁.apply_ne_top (a, b)), paramSleeperPMF_apply]
    fin_cases a <;> fin_cases b <;> simp [h1_11, h1_01, h1_10]
  · ext ⟨a, b⟩; rw [← ENNReal.ofReal_toReal (p₂.apply_ne_top (a, b)), paramSleeperPMF_apply]
    fin_cases a <;> fin_cases b <;> simp [h2_11, h2_01, h2_10]

/-- Two-parameter feasible region $\mathcal{L}_{\lambda}$ in $\mathbb{R}^2$. -/
def sleeperFeasibleParamSet : Set (ℝ × ℝ) :=
  {x | ∃ p ∈ sleeperDetFeasible, x = ((p.1 (0, 0)).toReal, (p.2 (0, 0)).toReal)}

theorem sleeperFeasibleParamSet_def :
    sleeperFeasibleParamSet =
      {x | ∃ p ∈ sleeperDetFeasible, x = ((p.1 (0, 0)).toReal, (p.2 (0, 0)).toReal)} := by rfl

theorem mem_sleeperFeasibleParamSet_iff (x : ℝ × ℝ) :
    x ∈ sleeperFeasibleParamSet ↔
      ∃ p ∈ sleeperDetFeasible, x = ((p.1 (0, 0)).toReal, (p.2 (0, 0)).toReal) := Iff.rfl

/-- Two-parameter outer approximation $\mathcal{I}^{(s)}_{\lambda} \subseteq [0, 1/2]^2$. -/
def sleeperInfOuterParamSet : Set (ℝ × ℝ) :=
  {x | ∃ (h1 : 0 ≤ x.1 ∧ x.1 ≤ 1 / 2) (h2 : 0 ≤ x.2 ∧ x.2 ≤ 1 / 2),
    (paramSleeperPMF x.1 h1.1 h1.2, paramSleeperPMF x.2 h2.1 h2.2) ∈ sleeperInfOuterSet}

theorem sleeperInfOuterParamSet_def :
    sleeperInfOuterParamSet =
      {x | ∃ (h1 : 0 ≤ x.1 ∧ x.1 ≤ 1 / 2) (h2 : 0 ≤ x.2 ∧ x.2 ≤ 1 / 2),
        (paramSleeperPMF x.1 h1.1 h1.2, paramSleeperPMF x.2 h2.1 h2.2) ∈ sleeperInfOuterSet} := by
  rfl

theorem mem_sleeperInfOuterParamSet_iff (x : ℝ × ℝ) :
    x ∈ sleeperInfOuterParamSet ↔
      ∃ (h1 : 0 ≤ x.1 ∧ x.1 ≤ 1 / 2) (h2 : 0 ≤ x.2 ∧ x.2 ≤ 1 / 2),
        (paramSleeperPMF x.1 h1.1 h1.2, paramSleeperPMF x.2 h2.1 h2.2) ∈ sleeperInfOuterSet :=
  Iff.rfl

/-- $\mathcal{L}_{\lambda} \subseteq [1/4, 1/2]^2$ (`lem:sc lambdas`, `lem:bound lambdas`). -/
theorem sleeperFeasibleParamSet_subset_Icc :
    sleeperFeasibleParamSet ⊆ Set.Icc (1 / 4 : ℝ) (1 / 2) ×ˢ Set.Icc (1 / 4 : ℝ) (1 / 2) := by
  rintro x ⟨p, hp, rfl⟩
  have hst := sleeperDetFeasible_subset_stochastic hp
  have hq := sleeper_lambda_ge_quarter hst; have hb := sleeper_param_eq hst
  exact ⟨⟨hq.1, hb.1.2.2.2.2⟩, ⟨hq.2, hb.2.2.2.2.2⟩⟩

/-- $\mathcal{I}^{(s)}_{\lambda} \subseteq [0, 1/2]^2$. -/
theorem sleeperInfOuterParamSet_subset_Icc :
    sleeperInfOuterParamSet ⊆ Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2) := by
  rintro x ⟨h1, h2, _⟩; exact ⟨⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩⟩

end OuterApproximationSet

section FeasibilityInclusion

private def rowIdx (i : Fin 4) : Fin 8 := ⟨i.1, by omega⟩
private def colIdx (j : Fin 4) : Fin 8 := ⟨4 + j.1, by omega⟩

private def embedRowCol {k₁ k₂ : ℕ} (α : Fin k₁ ↪ Fin 4) (β : Fin k₂ ↪ Fin 4) :
    Fin k₁ ⊕ Fin k₂ ↪ Fin 8 where
  toFun := Sum.elim (fun i ↦ rowIdx (α i)) (fun j ↦ colIdx (β j))
  inj' := by
    rintro (i₁ | j₁) (i₂ | j₂) h <;> have hv := congrArg Fin.val h <;>
      dsimp only [Sum.elim_inl, Sum.elim_inr, rowIdx, colIdx] at hv
    · exact congrArg Sum.inl (α.injective (Fin.ext (by omega)))
    · omega
    · omega
    · exact congrArg Sum.inr (β.injective (Fin.ext (by omega)))

private lemma measure_sigma_embedding {ι : Type} [Fintype ι] {d : ι → ℕ}
    (e : (k : ι) × Fin (d k) ↪ Fin 8)
    (B : ∀ k : ι, Set (SourceSpace (d k))) (hB : ∀ k, MeasurableSet (B k)) :
    sourceMeasure 8 {x : SourceSpace 8 | ∀ k : ι, (fun i ↦ x (e ⟨k, i⟩)) ∈ B k} =
      ∏ k : ι, sourceMeasure (d k) (B k) := by
  let ψ : SourceSpace 8 → ((p : (k : ι) × Fin (d k)) → unitInterval) := fun x p ↦ x (e p)
  have hmp1 : MeasurePreserving ψ (sourceMeasure 8)
      (Measure.pi fun _ : (k : ι) × Fin (d k) ↦ (volume : Measure unitInterval)) := by
    rw [sourceMeasure_def 8]
    exact TauCeti.measurePreserving_pi_comp_embedding (fun _ : Fin 8 ↦ volume) e
  have hmp2 : MeasurePreserving (MeasurableEquiv.piCurry fun _ _ ↦ unitInterval)
      (Measure.pi fun _ : (k : ι) × Fin (d k) ↦ (volume : Measure unitInterval))
      (Measure.pi fun k : ι ↦ sourceMeasure (d k)) := by
    simp_rw [sourceMeasure_def]
    exact TauCeti.measurePreserving_piCurry (fun _ _ ↦ (volume : Measure unitInterval))
  have hpre : {x : SourceSpace 8 | ∀ k : ι, (fun i ↦ x (e ⟨k, i⟩)) ∈ B k} =
      (MeasurableEquiv.piCurry (fun _ _ ↦ unitInterval) ∘ ψ) ⁻¹' Set.univ.pi B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, Function.comp_apply]; rfl
  rw [hpre, (hmp2.comp hmp1).measure_preimage (MeasurableSet.univ_pi hB).nullMeasurableSet,
    Measure.pi_pi]

private lemma lintegral_filter_sigma {I J ι : Type} [Fintype I] [Fintype J] [Fintype ι]
    {d : ι → ℕ} {Aout : Type*} (c : ℝ≥0∞)
    (hc : c * ((Fintype.card I * Fintype.card J : ℕ) : ℝ≥0∞) = 1)
    (out : I → J → SourceSpace 8 → Aout) (a : Aout)
    [∀ α β x, Decidable (out α β x = a)] (hout : ∀ α β, MeasurableSet {x | out α β x = a})
    (e : I → J → (k : ι) × Fin (d k) ↪ Fin 8)
    (B : ∀ k : ι, Set (SourceSpace (d k))) (hB : ∀ k, MeasurableSet (B k))
    (hS : ∀ α β x, out α β x = a ↔ ∀ k : ι, (fun i ↦ x (e α β ⟨k, i⟩)) ∈ B k)
    {val : ℝ≥0∞} (hval : ∏ k : ι, sourceMeasure (d k) (B k) = val) :
    (∫⁻ x, c * ((Finset.univ.filter fun p : I × J ↦ out p.1 p.2 x = a).card : ℝ≥0∞)
      ∂sourceMeasure 8) = val := by
  classical
  have hrew : ∀ x, ((Finset.univ.filter fun p : I × J ↦ out p.1 p.2 x = a).card : ℝ≥0∞) =
      ∑ p : I × J, ({x' | out p.1 p.2 x' = a}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
    rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h : out p.1 p.2 x = a <;> simp [h]
  simp_rw [hrew]
  rw [lintegral_const_mul _ (Finset.measurable_sum Finset.univ fun p _ ↦
      Measurable.indicator measurable_const (hout p.1 p.2)),
    lintegral_finsetSum' Finset.univ fun p _ ↦
      (Measurable.indicator measurable_const (hout p.1 p.2)).aemeasurable]
  have hterm : ∀ p : I × J, (∫⁻ x, ({x' | out p.1 p.2 x' = a}).indicator (fun _ ↦ (1 : ℝ≥0∞)) x
      ∂sourceMeasure 8) = val := fun p ↦ by
    rw [lintegral_indicator (hout p.1 p.2), lintegral_one,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      show {x | out p.1 p.2 x = a} =
        {x | ∀ k, (fun i ↦ x (e p.1 p.2 ⟨k, i⟩)) ∈ B k} from Set.ext (hS p.1 p.2),
      measure_sigma_embedding (e p.1 p.2) B hB, hval]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
    ← mul_assoc, hc, one_mul]

private lemma measurableSet_f₀_pair {n : ℕ} (f₀ : SourceSpace 2 → Fin 2)
    (hf₀ : ∀ a, MeasurableSet {w | f₀ w = a}) (i j : Fin n) (a : Fin 2) :
    MeasurableSet {x : SourceSpace n | f₀ ![x i, x j] = a} :=
  (measurable_pi_iff.mpr fun k ↦ by fin_cases k <;> exact measurable_pi_apply _) (hf₀ a)

private lemma measurableSet_quad {Ω α₁ α₂ α₃ α₄ : Type*} [MeasurableSpace Ω]
    {f₁ : Ω → α₁} {f₂ : Ω → α₂} {f₃ : Ω → α₃} {f₄ : Ω → α₄} {a : α₁ × α₂ × α₃ × α₄}
    (h1 : MeasurableSet {x | f₁ x = a.1}) (h2 : MeasurableSet {x | f₂ x = a.2.1})
    (h3 : MeasurableSet {x | f₃ x = a.2.2.1}) (h4 : MeasurableSet {x | f₄ x = a.2.2.2}) :
    MeasurableSet {x | (f₁ x, f₂ x, f₃ x, f₄ x) = a} := by
  rw [show {x | (f₁ x, f₂ x, f₃ x, f₄ x) = a} = {x | f₁ x = a.1} ∩ {x | f₂ x = a.2.1} ∩
      ({x | f₃ x = a.2.2.1} ∩ {x | f₄ x = a.2.2.2}) from by ext x; simp [Prod.ext_iff, and_assoc]]
  exact (h1.inter h2).inter (h3.inter h4)

/-- **Lemma `lem:app inf feasible`**: every deterministic feasible pair `(p₁, p₂) ∈
sleeperDetFeasible` lies in `sleeperInfOuterSet` ($\mathcal{L} \subseteq \mathcal{I}^{(s)}$). -/
theorem sleeperDetFeasible_subset_sleeperInfOuterSet :
    sleeperDetFeasible ⊆ sleeperInfOuterSet := by
  intro p hp; rw [mem_sleeperDetFeasible_iff] at hp; rcases hp with ⟨f₀, hf₀, h1, h2, hm⟩
  have hf₀m := (isMeasurableFiber_iff f₀).mp hf₀
  let A : Fin 4 → Fin 4 → SourceSpace 8 → Fin 2 := fun i j x ↦ f₀ ![x (rowIdx i), x (colIdx j)]
  have hA : ∀ i j a, MeasurableSet {x : SourceSpace 8 | A i j x = a} :=
    fun i j a ↦ measurableSet_f₀_pair f₀ hf₀m (rowIdx i) (colIdx j) a
  have hdist1 : ∀ b₁ b₂ : Fin 2,
      sourceMeasure 3 {u | f₀ ![u 0, u 1] = b₁ ∧ f₀ ![u 0, u 2] = b₂} = p.1 (b₁, b₂) :=
    fun b₁ b₂ ↦ by rw [← sleeperDist1_pure hf₀ (b₁, b₂), h1]
  have hdist2 : ∀ b₁ b₂ : Fin 2,
      sourceMeasure 3 {v | f₀ ![v 0, v 2] = b₁ ∧ f₀ ![v 1, v 2] = b₂} = p.2 (b₁, b₂) :=
    fun b₁ b₂ ↦ by rw [← sleeperDist2_pure hf₀ (b₁, b₂), h2]
  have hmarg : ∀ b : Fin 2, sourceMeasure 2 {w | f₀ w = b} = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [← sleeperMarginal_pure hf₀ b, hm, PMF.uniformFintype_apply, Fintype.card_fin]; norm_num
  have hpair3_1 : ∀ b₁ b₂ : Fin 2,
      MeasurableSet {u : SourceSpace 3 | f₀ ![u 0, u 1] = b₁ ∧ f₀ ![u 0, u 2] = b₂} :=
    fun b₁ b₂ ↦ (measurableSet_f₀_pair f₀ hf₀m 0 1 b₁).inter
      (measurableSet_f₀_pair f₀ hf₀m 0 2 b₂)
  have hpair3_2 : ∀ b₁ b₂ : Fin 2,
      MeasurableSet {v : SourceSpace 3 | f₀ ![v 0, v 2] = b₁ ∧ f₀ ![v 1, v 2] = b₂} :=
    fun b₁ b₂ ↦ (measurableSet_f₀_pair f₀ hf₀m 0 2 b₁).inter
      (measurableSet_f₀_pair f₀ hf₀m 1 2 b₂)
  have hc288 : (288 : ℝ≥0∞)⁻¹ * ((Fintype.card (Fin 2 ↪ Fin 4) *
      Fintype.card (Fin 4 ↪ Fin 4) : ℕ) : ℝ≥0∞) = 1 := by
    rw [card_emb24]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hc288' : (288 : ℝ≥0∞)⁻¹ * ((Fintype.card (Fin 4 ↪ Fin 4) *
      Fintype.card (Fin 2 ↪ Fin 4) : ℕ) : ℝ≥0∞) = 1 := by rw [Nat.mul_comm]; exact hc288
  have hc576 : (576 : ℝ≥0∞)⁻¹ * ((Fintype.card (Fin 4 ↪ Fin 4) *
      Fintype.card (Fin 4 ↪ Fin 4) : ℕ) : ℝ≥0∞) = 1 := by
    rw [card_emb44]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  rw [mem_sleeperInfOuterSet_iff]
  refine ⟨SourceSpace 8, inferInstance, sourceMeasure 8, inferInstance, A, hA, ?_, ?_, ?_, ?_⟩
  · intro a; simp_rw [scInfPMF1_apply, targetInf1_apply]
    let idx : (k : Fin 2) × Fin 3 ↪ Fin 2 ⊕ Fin 4 :=
      ⟨fun | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Sum.inl 0 | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => Sum.inr 0
           | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => Sum.inr 1 | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Sum.inl 1
           | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => Sum.inr 2 | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => Sum.inr 3, by decide⟩
    let B : Fin 2 → Set (SourceSpace 3) :=
      ![{u | f₀ ![u 0, u 1] = a.1 ∧ f₀ ![u 0, u 2] = a.2.1},
        {v | f₀ ![v 0, v 1] = a.2.2.1 ∧ f₀ ![v 0, v 2] = a.2.2.2}]
    exact lintegral_filter_sigma (288 : ℝ≥0∞)⁻¹ hc288
      (fun α β x ↦ (A (α 0) (β 0) x, A (α 0) (β 1) x, A (α 1) (β 2) x, A (α 1) (β 3) x)) a
      (fun _ _ ↦ measurableSet_quad (hA _ _ _) (hA _ _ _) (hA _ _ _) (hA _ _ _))
      (fun α β ↦ idx.trans (embedRowCol α β)) B (fun k ↦ by fin_cases k <;> exact hpair3_1 _ _)
      (fun α β x ↦ by
        simp only [B, A, idx, embedRowCol, Function.Embedding.trans_apply, Prod.ext_iff]
        exact ⟨fun ⟨_, _, _, _⟩ k ↦ by fin_cases k <;> exact ⟨‹_›, ‹_›⟩,
          fun h ↦ ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩⟩)
      (by simp [B, Fin.prod_univ_two, hdist1])
  · intro a; simp_rw [scInfPMF2_apply, targetInf2_apply]
    let idx : (k : Fin 2) × Fin 3 ↪ Fin 4 ⊕ Fin 2 :=
      ⟨fun | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Sum.inl 0 | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => Sum.inl 1
           | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => Sum.inr 0 | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Sum.inl 2
           | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => Sum.inl 3 | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => Sum.inr 1, by decide⟩
    let B : Fin 2 → Set (SourceSpace 3) :=
      ![{u | f₀ ![u 0, u 2] = a.1 ∧ f₀ ![u 1, u 2] = a.2.1},
        {v | f₀ ![v 0, v 2] = a.2.2.1 ∧ f₀ ![v 1, v 2] = a.2.2.2}]
    exact lintegral_filter_sigma (288 : ℝ≥0∞)⁻¹ hc288'
      (fun α β x ↦ (A (α 0) (β 0) x, A (α 1) (β 0) x, A (α 2) (β 1) x, A (α 3) (β 1) x)) a
      (fun _ _ ↦ measurableSet_quad (hA _ _ _) (hA _ _ _) (hA _ _ _) (hA _ _ _))
      (fun α β ↦ idx.trans (embedRowCol α β)) B (fun k ↦ by fin_cases k <;> exact hpair3_2 _ _)
      (fun α β x ↦ by
        simp only [B, A, idx, embedRowCol, Function.Embedding.trans_apply, Prod.ext_iff]
        exact ⟨fun ⟨_, _, _, _⟩ k ↦ by fin_cases k <;> exact ⟨‹_›, ‹_›⟩,
          fun h ↦ ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2⟩⟩)
      (by simp [B, Fin.prod_univ_two, hdist2])
  · intro a; simp_rw [scInfPMF3_apply, targetInf3_apply]
    let idx : (k : Fin 4) × Fin 2 ↪ Fin 4 ⊕ Fin 4 :=
      ⟨fun q ↦ if q.2 = 0 then Sum.inl q.1 else Sum.inr q.1, fun ⟨r₁, k₁⟩ ⟨r₂, k₂⟩ h ↦ by
        fin_cases k₁ <;> fin_cases k₂ <;> simp_all⟩
    let tgt : Fin 4 → Fin 2 := ![a.1, a.2.1, a.2.2.1, a.2.2.2]
    let B : Fin 4 → Set (SourceSpace 2) := fun r ↦ {w | f₀ w = tgt r}
    refine lintegral_filter_sigma (576 : ℝ≥0∞)⁻¹ hc576
      (fun α β x ↦ (A (α 0) (β 0) x, A (α 1) (β 1) x, A (α 2) (β 2) x, A (α 3) (β 3) x)) a
      (fun _ _ ↦ measurableSet_quad (hA _ _ _) (hA _ _ _) (hA _ _ _) (hA _ _ _))
      (fun α β ↦ idx.trans (embedRowCol α β)) B (fun r ↦ hf₀m (tgt r)) (fun α β x ↦ by
        have hfk : ∀ r : Fin 4,
            (fun i : Fin 2 ↦ x ((idx.trans (embedRowCol α β)) ⟨r, i⟩)) =
              ![x (rowIdx (α r)), x (colIdx (β r))] := fun r ↦ by ext i; fin_cases i <;> rfl
        simp only [Set.mem_ofPred_eq, B, A, hfk, Prod.ext_iff]
        exact ⟨fun ⟨_, _, _, _⟩ r ↦ by fin_cases r <;> assumption, fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩)
      (by simp only [Fin.prod_univ_four, B, hmarg]
          rw [show (2 : ℝ≥0∞)⁻¹ * 2⁻¹ * 2⁻¹ * 2⁻¹ = ((2 : ℝ≥0∞) ^ 4)⁻¹ from by
            rw [ENNReal.inv_pow]; ring]; norm_num)
  · intro a; simp_rw [scInfPMF4_apply, targetInf4_apply]
    let d : Fin 3 → ℕ := ![3, 3, 2]
    let idx : (k : Fin 3) × Fin (d k) ↪ Fin 4 ⊕ Fin 4 :=
      ⟨fun | ⟨⟨0, _⟩, ⟨0, _⟩⟩ => Sum.inl 0 | ⟨⟨0, _⟩, ⟨1, _⟩⟩ => Sum.inr 0
           | ⟨⟨0, _⟩, ⟨2, _⟩⟩ => Sum.inr 1 | ⟨⟨1, _⟩, ⟨0, _⟩⟩ => Sum.inl 1
           | ⟨⟨1, _⟩, ⟨1, _⟩⟩ => Sum.inl 2 | ⟨⟨1, _⟩, ⟨2, _⟩⟩ => Sum.inr 2
           | ⟨⟨2, _⟩, ⟨0, _⟩⟩ => Sum.inl 3 | ⟨⟨2, _⟩, ⟨1, _⟩⟩ => Sum.inr 3, by decide⟩
    let E₁ : Set (SourceSpace 3) := {u | f₀ ![u 0, u 1] = a.1 ∧ f₀ ![u 0, u 2] = a.2.1}
    let E₂ : Set (SourceSpace 3) := {v | f₀ ![v 0, v 2] = a.2.2.1 ∧ f₀ ![v 1, v 2] = a.2.2.2.1}
    let E₃ : Set (SourceSpace 2) := {w | f₀ ![w 0, w 1] = a.2.2.2.2}
    let B : ∀ k : Fin 3, Set (SourceSpace (d k)) | ⟨0, _⟩ => E₁ | ⟨1, _⟩ => E₂ | ⟨2, _⟩ => E₃
    have hE₃ : E₃ = {w | f₀ w = a.2.2.2.2} := by
      ext w; have hw : ![w 0, w 1] = w := by ext i; fin_cases i <;> rfl
      simp [E₃, hw]
    refine lintegral_filter_sigma (576 : ℝ≥0∞)⁻¹ hc576
      (fun α β x ↦
        (A (α 0) (β 0) x, A (α 0) (β 1) x, A (α 1) (β 2) x, A (α 2) (β 2) x, A (α 3) (β 3) x))
      a (fun α β ↦ by
        rw [show {x | (A (α 0) (β 0) x, A (α 0) (β 1) x, A (α 1) (β 2) x,
              A (α 2) (β 2) x, A (α 3) (β 3) x) = a} =
            {x | A (α 0) (β 0) x = a.1} ∩ {x | (A (α 0) (β 1) x, A (α 1) (β 2) x,
              A (α 2) (β 2) x, A (α 3) (β 3) x) = a.2} from by ext x; simp [Prod.ext_iff]]
        exact (hA _ _ _).inter (measurableSet_quad (hA _ _ _) (hA _ _ _) (hA _ _ _) (hA _ _ _)))
      (fun α β ↦ idx.trans (embedRowCol α β)) B
      (fun k ↦ by
        fin_cases k <;> [exact hpair3_1 _ _; exact hpair3_2 _ _;
          (dsimp [B]; rw [hE₃]; exact hf₀m _)])
      (fun α β x ↦ by
        simp only [B, E₁, E₂, E₃, A, idx, embedRowCol, Function.Embedding.trans_apply,
          Prod.ext_iff]
        refine ⟨fun ⟨_, _, _, _, h4⟩ k ↦ ?_, fun h ↦ ⟨(h 0).1, (h 0).2, (h 1).1, (h 1).2, h 2⟩⟩
        fin_cases k <;> first | exact ⟨‹_›, ‹_›⟩ | exact h4)
      (by simp only [Fin.prod_univ_three]; change sourceMeasure 3 E₁ * sourceMeasure 3 E₂ *
            sourceMeasure 2 E₃ = _; rw [hE₃, hdist1, hdist2, hmarg])

/-- Parametric form of `lem:app inf feasible`:
`sleeperFeasibleParamSet ⊆ sleeperInfOuterParamSet`. -/
theorem sleeperFeasibleParamSet_subset_sleeperInfOuterParamSet :
    sleeperFeasibleParamSet ⊆ sleeperInfOuterParamSet := by
  rintro x ⟨p, hp, rfl⟩
  obtain ⟨h1, h2, hp1, hp2⟩ :=
    eq_paramSleeperPMF_of_mem_sleeperStochasticFeasible (sleeperDetFeasible_subset_stochastic hp)
  exact ⟨h1, h2, by rw [← hp1, ← hp2]; exact sleeperDetFeasible_subset_sleeperInfOuterSet hp⟩

/-- Non-vacuity check: the example deterministic strategy pair lies in `sleeperInfOuterSet`. -/
theorem exampleSleeperPair_mem_sleeperInfOuterSet :
    (sleeperDist1 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy,
      sleeperDist2 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy) ∈
      sleeperInfOuterSet :=
  sleeperDetFeasible_subset_sleeperInfOuterSet exampleSleeperPair_mem_detFeasible

/-- Non-vacuity check: `(1/2, 1/4) ∈ sleeperInfOuterParamSet`. -/
theorem example_mem_sleeperInfOuterParamSet : (1 / 2, 1 / 4) ∈ sleeperInfOuterParamSet :=
  sleeperFeasibleParamSet_subset_sleeperInfOuterParamSet ⟨_, exampleSleeperPair_mem_detFeasible,
    by rw [sleeperDist1_example, sleeperDist2_example]⟩

end FeasibilityInclusion

end Papers.arxiv_2202_04103
