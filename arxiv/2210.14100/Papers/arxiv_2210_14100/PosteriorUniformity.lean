module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon R. Blackburn, Jessica Claridge, "The
   Capacity of a Finite Field Matrix Channel", arXiv:2210.14100,
   https://arxiv.org/abs/2210.14100, DOI: https://doi.org/10.1109/tit.2025.3536077. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_14100.MatrixChannel

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Posterior Uniformity and Conditional-Entropy Sandwich (`arXiv:2210.14100`)

This module establishes the uniform posterior symmetry theorem for the rank-$k$
Additive-Multiplicative Matrix Channel ($k$-AMMC) under uniform rank-$k$ input, together with exact
posterior fiber enumeration, two-sided base-$|F|$ logarithmic bounds on the fiber count, and the
posterior conditional-entropy sandwich lemmas used in both the large-field and fixed-field capacity
proofs. All results in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_14100.ammcWitnessCount`, `Papers.arxiv_2210_14100.ammcWitnessCount_def`,
  `Papers.arxiv_2210_14100.ammcChannel_apply_eq_div`: exact witness count $|\Omega(E, M)|$ and
  transition probability formula for `Papers.arxiv_2210_14100.ammcChannel`.
- `Papers.arxiv_2210_14100.ammcWitnessCount_eq_of_finrank_eq`,
  `Papers.arxiv_2210_14100.channelJoint_uniform_kAmmcChannel_eq`,
  `Papers.arxiv_2210_14100.bind_uniform_kAmmcChannel_eq`,
  `Papers.arxiv_2210_14100.cond_uniform_kAmmcChannel_eq`,
  `Papers.arxiv_2210_14100.lem_prob_uniform`: invariance of witness counts, joint probability,
  output marginal, conditional measure `ProbabilityTheory.cond`, and posterior ratio depending only
  on $\mathrm{rk}(Y)$ and $\dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$.
- `Papers.arxiv_2210_14100.kAmmcFiberCount`, `Papers.arxiv_2210_14100.kAmmcFiberCount_def`,
  `Papers.arxiv_2210_14100.natCard_kAmmcFiber_eq`: exact posterior fiber count for a fixed output
  matrix $Y$ and intersection dimension $s'$.
- `Papers.arxiv_2210_14100.sub_logb_four_le_logb_kAmmcFiberCount`,
  `Papers.arxiv_2210_14100.logb_kAmmcFiberCount_le_add_two_logb_four`: two-sided base-$|F|$
  logarithmic bounds on `Papers.arxiv_2210_14100.kAmmcFiberCount`.
- `Papers.arxiv_2210_14100.le_condEntropyBase_uniform_kAmmcChannel`,
  `Papers.arxiv_2210_14100.condEntropyBase_uniform_kAmmcChannel_le`: event-conditioned lower and
  upper bounds on $H(\mathbf{X} \mid \mathbf{Y}) / \log |F|$ under uniform rank-$k$ input.

## Source correspondence

- `main.tex`:
  - Section 5:
    - Lemma 6: `Papers.arxiv_2210_14100.ammcWitnessCount`,
      `Papers.arxiv_2210_14100.ammcWitnessCount_eq_of_finrank_eq`,
      `Papers.arxiv_2210_14100.channelJoint_uniform_kAmmcChannel_eq`,
      `Papers.arxiv_2210_14100.bind_uniform_kAmmcChannel_eq`,
      `Papers.arxiv_2210_14100.cond_uniform_kAmmcChannel_eq`,
      `Papers.arxiv_2210_14100.lem_prob_uniform`.
    - Posterior entropy counting ( and
       helper infrastructure):
      `Papers.arxiv_2210_14100.kAmmcFiberCount`,
      `Papers.arxiv_2210_14100.natCard_kAmmcFiber_eq`,
      `Papers.arxiv_2210_14100.sub_logb_four_le_logb_kAmmcFiberCount`,
      `Papers.arxiv_2210_14100.logb_kAmmcFiberCount_le_add_two_logb_four`,
      `Papers.arxiv_2210_14100.le_condEntropyBase_uniform_kAmmcChannel`,
      `Papers.arxiv_2210_14100.condEntropyBase_uniform_kAmmcChannel_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_14100

open InformationTheory SubspaceCode MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Posterior Uniformity and Conditional-Entropy Sandwich -/

section PosteriorUniformity

/-- Witness count $|\Omega(E, M)|$ for the AMMC: the number of pairs
$(W, A) \in \{W \in M_{n \times m}(F) \mid \mathrm{rank}(W) = t\} \times \mathrm{GL}_n(F)$
satisfying $A(E + W) = M$. -/
noncomputable def ammcWitnessCount (F : Type*) [Field F] {n m : ℕ}
    (t : ℕ) (E M : Matrix (Fin n) (Fin m) F) : ℕ :=
  Nat.card
    {p : {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F //
      (p.2 : Matrix (Fin n) (Fin n) F) * (E + p.1.1) = M}

/-- Definitional unfolding of `ammcWitnessCount`. -/
theorem ammcWitnessCount_def (F : Type*) [Field F] {n m : ℕ}
    (t : ℕ) (E M : Matrix (Fin n) (Fin m) F) :
    ammcWitnessCount F t E M =
      Nat.card
        {p : {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
            Matrix.GeneralLinearGroup (Fin n) F //
          (p.2 : Matrix (Fin n) (Fin n) F) * (E + p.1.1) = M} := by
  rfl

/-- Exact rational expression for the AMMC transition probability:
$\mathrm{ammcChannel}(E)(M) = |\Omega(E, M)| / (\rho(n, m, t) \, |\mathrm{GL}_n(F)|)$. -/
theorem ammcChannel_apply_eq_div (F : Type*) [Field F] [Fintype F] {n m t : ℕ}
    (ht : t ≤ min n m) (E M : Matrix (Fin n) (Fin m) F) :
    ammcChannel F n m t ht E M =
      (ammcWitnessCount F t E M : ℝ≥0∞) /
        ((rankMatrixCount F n m t : ℝ≥0∞) *
          (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ≥0∞)) := by
  classical
  let _ : Nonempty {W : Matrix (Fin n) (Fin m) F // W.rank = t} := nonempty_matrix_rank_eq ht
  rw [ammcChannel_def, PMF.bind_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, PMF.map_apply, tsum_fintype,
    card_subtype_matrix_rank_eq,
    ← Nat.card_eq_fintype_card (α := Matrix.GeneralLinearGroup (Fin n) F)]
  have hsum :
      (∑ A : Matrix.GeneralLinearGroup (Fin n) F,
          (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ≥0∞)⁻¹ *
            ∑ W : {W : Matrix (Fin n) (Fin m) F // W.rank = t},
              if M = (A : Matrix (Fin n) (Fin n) F) * (E + W.1)
                then (rankMatrixCount F n m t : ℝ≥0∞)⁻¹ else 0) =
        (∑ p : {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
            Matrix.GeneralLinearGroup (Fin n) F,
          if (p.2 : Matrix (Fin n) (Fin n) F) * (E + p.1.1) = M then (1 : ℝ≥0∞) else 0) *
          ((rankMatrixCount F n m t : ℝ≥0∞) *
            (Nat.card (Matrix.GeneralLinearGroup (Fin n) F) : ℝ≥0∞))⁻¹ := by
    simp_rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm
      (s := (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin n) F))), Finset.sum_mul]
    refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun A _ ↦ ?_
    rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))]
    by_cases hEq : (A : Matrix (Fin n) (Fin n) F) * (E + W.1) = M
    · simp [hEq, mul_comm]
    · simp [hEq, Ne.symm hEq]
  have hcnt :
      (∑ p : {W : Matrix (Fin n) (Fin m) F // W.rank = t} × Matrix.GeneralLinearGroup (Fin n) F,
          if (p.2 : Matrix (Fin n) (Fin n) F) * (E + p.1.1) = M then (1 : ℝ≥0∞) else 0) =
        (ammcWitnessCount F t E M : ℝ≥0∞) := by
    rw [ammcWitnessCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
  convert hsum.trans (by rw [hcnt, ← div_eq_mul_inv])

private lemma exists_compl_within {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {A B : Submodule F V} (hAB : A ≤ B) :
    ∃ C : Submodule F V, C ≤ B ∧ Disjoint A C ∧ A ⊔ C = B := by
  obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  let C := C₀.map B.subtype
  have hmap_inf : (A.comap B.subtype).map B.subtype = A := by
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hAB]
  refine ⟨C, Submodule.map_subtype_le B C₀, ?_, ?_⟩
  · rw [disjoint_iff, ← hmap_inf, ← Submodule.map_inf _ B.subtype_injective,
      hC₀.disjoint.eq_bot, Submodule.map_bot]
  · rw [← hmap_inf, ← Submodule.map_sup, hC₀.sup_eq_top, Submodule.map_top,
      Submodule.range_subtype]

private noncomputable def prodEquivOfDisjoint {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {A B : Submodule F V} (hdisj : Disjoint A B) :
    (A × B) ≃ₗ[F] ↥(A ⊔ B) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x ↦
         ⟨(x.1 : V) + (x.2 : V), Submodule.mem_sup.mpr ⟨x.1, x.1.2, x.2, x.2.2, rfl⟩⟩
       map_add' := fun x y ↦ Subtype.ext (by
         change ((x.1 + y.1 : A) : V) + ((x.2 + y.2 : B) : V) =
           ((x.1 : V) + x.2) + ((y.1 : V) + y.2)
         simp only [Submodule.coe_add]
         abel)
       map_smul' := fun r x ↦ Subtype.ext (by
         change ((r • x.1 : A) : V) + ((r • x.2 : B) : V) = r • ((x.1 : V) + x.2)
         simp only [SetLike.val_smul, smul_add]) } : (A × B) →ₗ[F] ↥(A ⊔ B))
    ⟨fun x y hxy ↦ by
      have heq : (x.1 : V) + x.2 = y.1 + y.2 := congrArg Subtype.val hxy
      have hsub : (x.1 : V) - y.1 = y.2 - x.2 := sub_eq_of_eq_add (by
        calc (x.1 : V) = (x.1 : V) + x.2 - x.2 := (add_sub_cancel_right _ _).symm
          _ = (y.1 : V) + y.2 - x.2 := by rw [heq]
          _ = y.2 - x.2 + y.1 := by abel)
      have h0 : (x.1 : V) - y.1 = 0 :=
        (Submodule.mem_bot F).mp ((disjoint_iff.mp hdisj).le ⟨A.sub_mem x.1.2 y.1.2,
          hsub ▸ B.sub_mem y.2.2 x.2.2⟩)
      exact Prod.ext (Subtype.ext (sub_eq_zero.mp h0))
        (Subtype.ext (sub_eq_zero.mp (by rw [← hsub, h0])).symm),
    fun z ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp z.2
      exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩⟩

private lemma gl_pair_rowSpace_eq {F : Type*} [Field F] {m : ℕ}
    {U₁ U₂ V₁ V₂ : Submodule F (Fin m → F)}
    (hU : Module.finrank F U₁ = Module.finrank F U₂)
    (hV : Module.finrank F V₁ = Module.finrank F V₂)
    (hinf : Module.finrank F ↥(U₁ ⊓ V₁) = Module.finrank F ↥(U₂ ⊓ V₂)) :
    ∃ M : Matrix.GeneralLinearGroup (Fin m) F,
      U₁.map (Matrix.vecMulLinear (M : Matrix (Fin m) (Fin m) F)) = U₂ ∧
      V₁.map (Matrix.vecMulLinear (M : Matrix (Fin m) (Fin m) F)) = V₂ := by
  let I₁ := U₁ ⊓ V₁; let I₂ := U₂ ⊓ V₂
  obtain ⟨C₁, hC₁_le, hC₁_disj, hC₁_sup⟩ := exists_compl_within (inf_le_left : I₁ ≤ U₁)
  obtain ⟨C₂, hC₂_le, hC₂_disj, hC₂_sup⟩ := exists_compl_within (inf_le_left : I₂ ≤ U₂)
  obtain ⟨D₁, hD₁_le, hD₁_disj, hD₁_sup⟩ := exists_compl_within (inf_le_right : I₁ ≤ V₁)
  obtain ⟨D₂, hD₂_le, hD₂_disj, hD₂_sup⟩ := exists_compl_within (inf_le_right : I₂ ≤ V₂)
  have hCD₁_disj : Disjoint (I₁ ⊔ C₁) D₁ := by
    rw [hC₁_sup, disjoint_iff]
    refine le_antisymm (fun x ⟨hxU, hxD⟩ ↦ ?_) bot_le
    exact (disjoint_iff.mp hD₁_disj).le ⟨⟨hxU, hD₁_le hxD⟩, hxD⟩
  have hCD₂_disj : Disjoint (I₂ ⊔ C₂) D₂ := by
    rw [hC₂_sup, disjoint_iff]
    refine le_antisymm (fun x ⟨hxU, hxD⟩ ↦ ?_) bot_le
    exact (disjoint_iff.mp hD₂_disj).le ⟨⟨hxU, hD₂_le hxD⟩, hxD⟩
  have hsup_eq₁ : (I₁ ⊔ C₁) ⊔ D₁ = U₁ ⊔ V₁ := by
    rw [hC₁_sup]
    refine le_antisymm (sup_le le_sup_left (hD₁_le.trans le_sup_right)) (sup_le le_sup_left ?_)
    rw [← hD₁_sup]; exact sup_le ((inf_le_left : I₁ ≤ U₁).trans le_sup_left) le_sup_right
  have hsup_eq₂ : (I₂ ⊔ C₂) ⊔ D₂ = U₂ ⊔ V₂ := by
    rw [hC₂_sup]
    refine le_antisymm (sup_le le_sup_left (hD₂_le.trans le_sup_right)) (sup_le le_sup_left ?_)
    rw [← hD₂_sup]; exact sup_le ((inf_le_left : I₂ ≤ U₂).trans le_sup_left) le_sup_right
  obtain ⟨E₁, hE₁⟩ := Submodule.exists_isCompl (U₁ ⊔ V₁)
  obtain ⟨E₂, hE₂⟩ := Submodule.exists_isCompl (U₂ ⊔ V₂)
  have hC₁_dim : Module.finrank F C₁ = Module.finrank F C₂ := by
    have hs1 := Submodule.finrank_sup_add_finrank_inf_eq I₁ C₁
    have hs2 := Submodule.finrank_sup_add_finrank_inf_eq I₂ C₂
    change Module.finrank F ↥(I₁ ⊔ C₁) + Module.finrank F ↥(I₁ ⊓ C₁) =
      Module.finrank F I₁ + Module.finrank F C₁ at hs1
    change Module.finrank F ↥(I₂ ⊔ C₂) + Module.finrank F ↥(I₂ ⊓ C₂) =
      Module.finrank F I₂ + Module.finrank F C₂ at hs2
    rw [hC₁_disj.eq_bot, finrank_bot, add_zero, hC₁_sup] at hs1
    rw [hC₂_disj.eq_bot, finrank_bot, add_zero, hC₂_sup] at hs2
    change Module.finrank F I₁ = Module.finrank F I₂ at hinf
    omega
  have hD₁_dim : Module.finrank F D₁ = Module.finrank F D₂ := by
    have hs1 := Submodule.finrank_sup_add_finrank_inf_eq I₁ D₁
    have hs2 := Submodule.finrank_sup_add_finrank_inf_eq I₂ D₂
    change Module.finrank F ↥(I₁ ⊔ D₁) + Module.finrank F ↥(I₁ ⊓ D₁) =
      Module.finrank F I₁ + Module.finrank F D₁ at hs1
    change Module.finrank F ↥(I₂ ⊔ D₂) + Module.finrank F ↥(I₂ ⊓ D₂) =
      Module.finrank F I₂ + Module.finrank F D₂ at hs2
    rw [hD₁_disj.eq_bot, finrank_bot, add_zero, hD₁_sup] at hs1
    rw [hD₂_disj.eq_bot, finrank_bot, add_zero, hD₂_sup] at hs2
    change Module.finrank F I₁ = Module.finrank F I₂ at hinf
    omega
  have hE₁_dim : Module.finrank F E₁ = Module.finrank F E₂ := by
    have hUV1 := Submodule.finrank_sup_add_finrank_inf_eq U₁ V₁
    have hUV2 := Submodule.finrank_sup_add_finrank_inf_eq U₂ V₂
    have hs1 := Submodule.finrank_add_eq_of_isCompl hE₁
    have hs2 := Submodule.finrank_add_eq_of_isCompl hE₂
    change Module.finrank F ↥(U₁ ⊔ V₁) + Module.finrank F I₁ =
      Module.finrank F U₁ + Module.finrank F V₁ at hUV1
    change Module.finrank F ↥(U₂ ⊔ V₂) + Module.finrank F I₂ =
      Module.finrank F U₂ + Module.finrank F V₂ at hUV2
    change Module.finrank F I₁ = Module.finrank F I₂ at hinf
    omega
  let eI := LinearEquiv.ofFinrankEq I₁ I₂ hinf
  let eC := LinearEquiv.ofFinrankEq C₁ C₂ hC₁_dim
  let eD := LinearEquiv.ofFinrankEq D₁ D₂ hD₁_dim
  let eE := LinearEquiv.ofFinrankEq E₁ E₂ hE₁_dim
  let φ₁ := (((prodEquivOfDisjoint hC₁_disj).prodCongr (LinearEquiv.refl F D₁)).trans
    (prodEquivOfDisjoint hCD₁_disj)).trans (LinearEquiv.ofEq (I₁ ⊔ C₁ ⊔ D₁) (U₁ ⊔ V₁) hsup_eq₁)
  let φ₂ := (((prodEquivOfDisjoint hC₂_disj).prodCongr (LinearEquiv.refl F D₂)).trans
    (prodEquivOfDisjoint hCD₂_disj)).trans (LinearEquiv.ofEq (I₂ ⊔ C₂ ⊔ D₂) (U₂ ⊔ V₂) hsup_eq₂)
  let p₁ := Submodule.prodEquivOfIsCompl (U₁ ⊔ V₁) E₁ hE₁
  let p₂ := Submodule.prodEquivOfIsCompl (U₂ ⊔ V₂) E₂ hE₂
  let eBlock : (((I₁ × C₁) × D₁) × E₁) ≃ₗ[F] (((I₂ × C₂) × D₂) × E₂) :=
    ((eI.prodCongr eC).prodCongr eD).prodCongr eE
  let e : (Fin m → F) ≃ₗ[F] (Fin m → F) :=
    ((p₁.symm.trans (φ₁.symm.prodCongr (LinearEquiv.refl F E₁))).trans eBlock).trans
      ((φ₂.prodCongr (LinearEquiv.refl F E₂)).trans p₂)
  have he_formula : ∀ (i : I₁) (c : C₁) (d : D₁) (x : E₁),
      e (i.1 + c.1 + d.1 + x.1) = (eI i).1 + (eC c).1 + (eD d).1 + (eE x).1 := fun i c d x ↦ by
    have hmem_IC : (i : Fin m → F) + (c : Fin m → F) ∈ I₁ ⊔ C₁ :=
      Submodule.mem_sup.mpr ⟨i.1, i.2, c.1, c.2, rfl⟩
    have hmem_ICD : (i : Fin m → F) + (c : Fin m → F) + (d : Fin m → F) ∈ I₁ ⊔ C₁ ⊔ D₁ :=
      Submodule.mem_sup.mpr ⟨i.1 + c.1, hmem_IC, d.1, d.2, rfl⟩
    have hφ_eq : φ₁ ((i, c), d) = ⟨i.1 + c.1 + d.1, hsup_eq₁ ▸ hmem_ICD⟩ := rfl
    have hφ1 : φ₁.symm ⟨i.1 + c.1 + d.1, hsup_eq₁ ▸ hmem_ICD⟩ = ((i, c), d) := by
      rw [← hφ_eq, φ₁.symm_apply_apply]
    have hp1 : p₁.symm (i.1 + c.1 + d.1 + x.1) = (⟨i.1 + c.1 + d.1, hsup_eq₁ ▸ hmem_ICD⟩, x) :=
      p₁.injective (by rw [p₁.apply_symm_apply]; rfl)
    change p₂ ((φ₂.prodCongr (LinearEquiv.refl F E₂))
      (eBlock ((φ₁.symm.prodCongr (LinearEquiv.refl F E₁))
        (p₁.symm (i.1 + c.1 + d.1 + x.1))))) = _
    rw [hp1]; simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply]; rw [hφ1]; rfl
  have he_I : ∀ (i : I₁), e i.1 = (eI i).1 := fun i ↦ by
    have h := he_formula i 0 0 0; simpa using h
  have he_C : ∀ (c : C₁), e c.1 = (eC c).1 := fun c ↦ by
    have h := he_formula 0 c 0 0; simpa using h
  have he_D : ∀ (d : D₁), e d.1 = (eD d).1 := fun d ↦ by
    have h := he_formula 0 0 d 0; simpa using h
  refine ⟨glOfRowLinearEquiv e, ?_, ?_⟩ <;>
    rw [vecMulLinear_glOfRowLinearEquiv] <;> ext w <;>
    rw [Submodule.mem_map] <;> constructor
  · rintro ⟨v, hvU, rfl⟩
    rw [← hC₁_sup, Submodule.mem_sup] at hvU; obtain ⟨a, ha, b, hb, rfl⟩ := hvU
    change e (a + b) ∈ U₂
    rw [map_add, he_I ⟨a, ha⟩, he_C ⟨b, hb⟩]
    exact U₂.add_mem (Submodule.mem_inf.mp (eI ⟨a, ha⟩).2).1 (hC₂_le (eC ⟨b, hb⟩).2)
  · intro hwU; rw [← hC₂_sup, Submodule.mem_sup] at hwU; obtain ⟨a, ha, b, hb, rfl⟩ := hwU
    have hmem : (eI.symm ⟨a, ha⟩).1 + (eC.symm ⟨b, hb⟩).1 ∈ U₁ :=
      U₁.add_mem (Submodule.mem_inf.mp (eI.symm ⟨a, ha⟩).2).1 (hC₁_le (eC.symm ⟨b, hb⟩).2)
    refine ⟨_, hmem, ?_⟩
    change e ((eI.symm ⟨a, ha⟩).1 + (eC.symm ⟨b, hb⟩).1) = a + b
    rw [map_add, he_I, he_C, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · rintro ⟨v, hvV, rfl⟩
    rw [← hD₁_sup, Submodule.mem_sup] at hvV; obtain ⟨a, ha, b, hb, rfl⟩ := hvV
    change e (a + b) ∈ V₂
    rw [map_add, he_I ⟨a, ha⟩, he_D ⟨b, hb⟩]
    exact V₂.add_mem (Submodule.mem_inf.mp (eI ⟨a, ha⟩).2).2 (hD₂_le (eD ⟨b, hb⟩).2)
  · intro hwV; rw [← hD₂_sup, Submodule.mem_sup] at hwV; obtain ⟨a, ha, b, hb, rfl⟩ := hwV
    have hmem : (eI.symm ⟨a, ha⟩).1 + (eD.symm ⟨b, hb⟩).1 ∈ V₁ :=
      V₁.add_mem (Submodule.mem_inf.mp (eI.symm ⟨a, ha⟩).2).2 (hD₁_le (eD.symm ⟨b, hb⟩).2)
    refine ⟨_, hmem, ?_⟩
    change e ((eI.symm ⟨a, ha⟩).1 + (eD.symm ⟨b, hb⟩).1) = a + b
    rw [map_add, he_I, he_D, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Simultaneous GL-orbit witness count invariance**: for any matrices $X, X'$ of rank $k$ and
$Y, Y'$ with $\mathrm{rank}(Y) = \mathrm{rank}(Y')$ and
$\dim(\mathrm{row}(X) \cap \mathrm{row}(Y)) = \dim(\mathrm{row}(X') \cap \mathrm{row}(Y'))$,
the witness counts $|\Omega(X, Y)|$ and $|\Omega(X', Y')|$ coincide. -/
theorem ammcWitnessCount_eq_of_finrank_eq (F : Type*) [Field F] {n m k t : ℕ}
    (X X' : {M : Matrix (Fin n) (Fin m) F // M.rank = k})
    (Y Y' : Matrix (Fin n) (Fin m) F)
    (hY : Y.rank = Y'.rank)
    (hinf : Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) =
      Module.finrank F ↥(rowSpace X'.1 ⊓ rowSpace Y')) :
    ammcWitnessCount F t X.1 Y = ammcWitnessCount F t X'.1 Y' := by
  have hX_dim : Module.finrank F (rowSpace X.1) = Module.finrank F (rowSpace X'.1) := by
    rw [finrank_rowSpace, finrank_rowSpace, X.2, X'.2]
  have hY_dim : Module.finrank F (rowSpace Y) = Module.finrank F (rowSpace Y') := by
    rw [finrank_rowSpace, finrank_rowSpace, hY]
  obtain ⟨M, hMX, hMY⟩ := gl_pair_rowSpace_eq hX_dim hY_dim hinf
  have hrowX : rowSpace (X.1 * (M : Matrix (Fin m) (Fin m) F)) = rowSpace X'.1 := by
    rw [rowSpace_mul_gl, hMX]
  have hrowY : rowSpace (Y * (M : Matrix (Fin m) (Fin m) F)) = rowSpace Y' := by
    rw [rowSpace_mul_gl, hMY]
  obtain ⟨N, hN⟩ := rowSpace_eq_iff_exists_gl_mul.mp hrowX
  have hrowNY :
      rowSpace ((N : Matrix (Fin n) (Fin n) F) * (Y * (M : Matrix (Fin m) (Fin m) F))) =
        rowSpace Y' := by
    rw [rowSpace_gl_mul, hrowY]
  obtain ⟨K, hK⟩ := rowSpace_eq_iff_exists_gl_mul.mp hrowNY
  let eqv :
      {p : {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) F //
        (p.2 : Matrix (Fin n) (Fin n) F) * (X.1 + p.1.1) = Y} ≃
      {p : {W : Matrix (Fin n) (Fin m) F // W.rank = t} ×
          Matrix.GeneralLinearGroup (Fin n) F //
        (p.2 : Matrix (Fin n) (Fin n) F) * (X'.1 + p.1.1) = Y'} :=
    { toFun := fun ⟨⟨W, A⟩, hWA⟩ ↦
        ⟨(⟨(N : Matrix (Fin n) (Fin n) F) * W.1 * (M : Matrix (Fin m) (Fin m) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp M.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp N.isUnit), W.2]⟩, K * N * A * N⁻¹), by
          change (K : Matrix (Fin n) (Fin n) F) * (N : Matrix (Fin n) (Fin n) F) *
              (A : Matrix (Fin n) (Fin n) F) * (↑N⁻¹ : Matrix (Fin n) (Fin n) F) *
              (X'.1 + (N : Matrix (Fin n) (Fin n) F) * W.1 * (M : Matrix (Fin m) (Fin m) F)) = Y'
          rw [← hN]
          calc (K : Matrix (Fin n) (Fin n) F) * (N : Matrix (Fin n) (Fin n) F) *
                (A : Matrix (Fin n) (Fin n) F) * (↑N⁻¹ : Matrix (Fin n) (Fin n) F) *
                ((N : Matrix (Fin n) (Fin n) F) * (X.1 * (M : Matrix (Fin m) (Fin m) F)) +
                  (N : Matrix (Fin n) (Fin n) F) * W.1 * (M : Matrix (Fin m) (Fin m) F))
              = (K : Matrix (Fin n) (Fin n) F) * (N : Matrix (Fin n) (Fin n) F) *
                  (A : Matrix (Fin n) (Fin n) F) *
                  ((↑N⁻¹ : Matrix (Fin n) (Fin n) F) * (N : Matrix (Fin n) (Fin n) F)) *
                  ((X.1 + W.1) * (M : Matrix (Fin m) (Fin m) F)) := by
                rw [Matrix.mul_assoc (N : Matrix (Fin n) (Fin n) F) W.1,
                  ← Matrix.mul_add (N : Matrix (Fin n) (Fin n) F), ← Matrix.add_mul]
                simp only [Matrix.mul_assoc]
            _ = (K : Matrix (Fin n) (Fin n) F) * ((N : Matrix (Fin n) (Fin n) F) *
                  ((A : Matrix (Fin n) (Fin n) F) * (X.1 + W.1) *
                    (M : Matrix (Fin m) (Fin m) F))) := by
                rw [Units.inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Y' := by rw [hWA, hK]⟩
      invFun := fun ⟨⟨W', A'⟩, hWA'⟩ ↦
        ⟨(⟨(↑N⁻¹ : Matrix (Fin n) (Fin n) F) * W'.1 * (↑M⁻¹ : Matrix (Fin m) (Fin m) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp M⁻¹.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp N⁻¹.isUnit), W'.2]⟩,
          N⁻¹ * K⁻¹ * A' * N), by
          change (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * (↑K⁻¹ : Matrix (Fin n) (Fin n) F) *
              (A' : Matrix (Fin n) (Fin n) F) * (N : Matrix (Fin n) (Fin n) F) *
              (X.1 + (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * W'.1 *
                (↑M⁻¹ : Matrix (Fin m) (Fin m) F)) = Y
          have hX_eq : X.1 = (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * X'.1 *
              (↑M⁻¹ : Matrix (Fin m) (Fin m) F) := by rw [← hN]; simp [Matrix.mul_assoc]
          have hY_eq : Y = (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * (↑K⁻¹ : Matrix (Fin n) (Fin n) F) *
              Y' * (↑M⁻¹ : Matrix (Fin m) (Fin m) F) := by rw [← hK]; simp [Matrix.mul_assoc]
          calc (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * (↑K⁻¹ : Matrix (Fin n) (Fin n) F) *
                (A' : Matrix (Fin n) (Fin n) F) * (N : Matrix (Fin n) (Fin n) F) *
                (X.1 + (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * W'.1 *
                  (↑M⁻¹ : Matrix (Fin m) (Fin m) F))
              = (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * (↑K⁻¹ : Matrix (Fin n) (Fin n) F) *
                  (A' : Matrix (Fin n) (Fin n) F) *
                  ((N : Matrix (Fin n) (Fin n) F) * (↑N⁻¹ : Matrix (Fin n) (Fin n) F)) *
                  ((X'.1 + W'.1) * (↑M⁻¹ : Matrix (Fin m) (Fin m) F)) := by
                rw [hX_eq, Matrix.mul_assoc (↑N⁻¹ : Matrix (Fin n) (Fin n) F) X'.1,
                  Matrix.mul_assoc (↑N⁻¹ : Matrix (Fin n) (Fin n) F) W'.1,
                  ← Matrix.mul_add (↑N⁻¹ : Matrix (Fin n) (Fin n) F), ← Matrix.add_mul]
                simp only [Matrix.mul_assoc]
            _ = (↑N⁻¹ : Matrix (Fin n) (Fin n) F) * (↑K⁻¹ : Matrix (Fin n) (Fin n) F) *
                  ((A' : Matrix (Fin n) (Fin n) F) * (X'.1 + W'.1)) *
                  (↑M⁻¹ : Matrix (Fin m) (Fin m) F) := by
                rw [Units.mul_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = Y := by rw [hWA', ← hY_eq]⟩
      left_inv := fun ⟨⟨W, A⟩, _⟩ ↦ by
        ext1
        refine Prod.ext (Subtype.ext (by simp [Matrix.mul_assoc])) ?_
        group
      right_inv := fun ⟨⟨W', A'⟩, _⟩ ↦ by
        ext1
        refine Prod.ext (Subtype.ext (by simp [Matrix.mul_assoc])) ?_
        group }
  rw [ammcWitnessCount_def, ammcWitnessCount_def]
  exact Nat.card_congr eqv

/-- Joint probability mass function equality under uniform rank-$k$ input: the joint probability of
$(X, Y)$ equals that of $(X', Y')$ whenever $\mathrm{rank}(Y) = \mathrm{rank}(Y')$ and
$\dim(\mathrm{row}(X) \cap \mathrm{row}(Y)) = \dim(\mathrm{row}(X') \cap \mathrm{row}(Y'))$. -/
theorem channelJoint_uniform_kAmmcChannel_eq (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (X X' : {M : Matrix (Fin n) (Fin m) F // M.rank = k})
    (Y Y' : Matrix (Fin n) (Fin m) F)
    (hY : Y.rank = Y'.rank)
    (hinf : Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) =
      Module.finrank F ↥(rowSpace X'.1 ⊓ rowSpace Y')) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    channelJointPMF
      (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
      (kAmmcChannel F n m k t ht) (X, Y) =
      channelJointPMF
        (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
        (kAmmcChannel F n m k t ht) (X', Y') := by
  intro _
  rw [channelJointPMF_apply, channelJointPMF_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, kAmmcChannel_apply, kAmmcChannel_apply,
    ammcChannel_apply_eq_div, ammcChannel_apply_eq_div,
    ammcWitnessCount_eq_of_finrank_eq F X X' Y Y' hY hinf]

/-- Output marginal equality under uniform rank-$k$ input: the output marginal probability at $Y$
equals that at $Y'$ whenever $\mathrm{rank}(Y) = \mathrm{rank}(Y')$. -/
theorem bind_uniform_kAmmcChannel_eq (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (Y Y' : Matrix (Fin n) (Fin m) F) (hY : Y.rank = Y'.rank) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    ((PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}).bind
      (kAmmcChannel F n m k t ht)) Y =
      ((PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}).bind
        (kAmmcChannel F n m k t ht)) Y' := by
  intro _
  obtain ⟨P, Q, hPQ⟩ := rank_eq_iff_exists_gl_mul_gl.mp hY
  let eX : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ≃
      {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
    { toFun := fun X ↦
        ⟨(↑P⁻¹ : Matrix (Fin n) (Fin n) F) * X.1 * (↑Q⁻¹ : Matrix (Fin m) (Fin m) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp Q⁻¹.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp P⁻¹.isUnit), X.2]⟩
      invFun := fun X ↦
        ⟨(P : Matrix (Fin n) (Fin n) F) * X.1 * (Q : Matrix (Fin m) (Fin m) F), by
          rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit),
            Matrix.rank_mul_eq_right_of_isUnit_det _ _
              ((Matrix.isUnit_iff_isUnit_det _).mp P.isUnit), X.2]⟩
      left_inv := fun X ↦ Subtype.ext (by simp [Matrix.mul_assoc])
      right_inv := fun X ↦ Subtype.ext (by simp [Matrix.mul_assoc]) }
  rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype, ← eX.sum_comp]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp only [PMF.uniformFintype_apply, kAmmcChannel_apply]
  congr 1
  change ammcChannel F n m t ht ((↑P⁻¹ : Matrix (Fin n) (Fin n) F) * X.1 *
      (↑Q⁻¹ : Matrix (Fin m) (Fin m) F)) Y = ammcChannel F n m t ht X.1 Y'
  have hY_eq : Y = (↑P⁻¹ : Matrix (Fin n) (Fin n) F) * Y' * (↑Q⁻¹ : Matrix (Fin m) (Fin m) F) := by
    rw [← hPQ]; simp [Matrix.mul_assoc]
  rw [hY_eq]
  exact ammcChannel_gl_mul_gl ht P⁻¹ Q⁻¹ X.1 Y'

/-- **Posterior conditional probability invariance**, measure-theoretic conditional probability
form: for uniform rank-$k$ input, the posterior probability
$\mathbb{P}(\mathbf{X} = X \mid \mathbf{Y} = Y)$ depends only on $\mathrm{rk}(Y)$ and
$\dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$. -/
theorem cond_uniform_kAmmcChannel_eq (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (X X' : {M : Matrix (Fin n) (Fin m) F // M.rank = k})
    (Y Y' : Matrix (Fin n) (Fin m) F)
    (hY : Y.rank = Y'.rank)
    (hinf : Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) =
      Module.finrank F ↥(rowSpace X'.1 ⊓ rowSpace Y')) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) F // M.rank = k} := ⊤
    let _ : MeasurableSpace (Matrix (Fin n) (Fin m) F) := ⊤
    let μ := (channelJointPMF
      (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
      (kAmmcChannel F n m k t ht)).toMeasure
    ProbabilityTheory.cond μ (Prod.snd ⁻¹' {Y}) (Prod.fst ⁻¹' {X}) =
      ProbabilityTheory.cond μ (Prod.snd ⁻¹' {Y'}) (Prod.fst ⁻¹' {X'}) := by
  intro _ mX mY μ
  let _ := mX
  let _ := mY
  let mProd : MeasurableSpace ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
      Matrix (Fin n) (Fin m) F) := @Prod.instMeasurableSpace _ _ mX mY
  have hmY : @MeasurableSet ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
      Matrix (Fin n) (Fin m) F) mProd (Prod.snd ⁻¹' ({Y} : Set (Matrix (Fin n) (Fin m) F))) :=
    (@measurable_snd _ _ mX mY) (by change True; trivial)
  have hmY' : @MeasurableSet ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
      Matrix (Fin n) (Fin m) F) mProd (Prod.snd ⁻¹' ({Y'} : Set (Matrix (Fin n) (Fin m) F))) :=
    (@measurable_snd _ _ mX mY) (by change True; trivial)
  rw [@ProbabilityTheory.cond_apply _ mProd _ hmY, @ProbabilityTheory.cond_apply _ mProd _ hmY']
  have hsnd_eq : μ (Prod.snd ⁻¹' {Y}) = μ (Prod.snd ⁻¹' {Y'}) := by
    have h1 := @snd_toMeasure_channelJointPMF _ _ mX mY
      (PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k})
      (kAmmcChannel F n m k t ht)
    have h2 : μ (Prod.snd ⁻¹' {Y}) = (@Measure.snd _ _ mX mY μ) {Y} :=
      (@Measure.snd_apply _ _ mX mY μ {Y} (by change True; trivial)).symm
    have h3 : μ (Prod.snd ⁻¹' {Y'}) = (@Measure.snd _ _ mX mY μ) {Y'} :=
      (@Measure.snd_apply _ _ mX mY μ {Y'} (by change True; trivial)).symm
    rw [h2, h3, h1, @PMF.toMeasure_apply_singleton _ mY _ Y (by change True; trivial),
      @PMF.toMeasure_apply_singleton _ mY _ Y' (by change True; trivial)]
    simpa only [channelOutputPMF_def] using bind_uniform_kAmmcChannel_eq F hk ht Y Y' hY
  have hinter_eq : μ (Prod.snd ⁻¹' {Y} ∩ Prod.fst ⁻¹' {X}) =
      μ (Prod.snd ⁻¹' {Y'} ∩ Prod.fst ⁻¹' {X'}) := by
    have hs1 : Prod.snd ⁻¹' ({Y} : Set (Matrix (Fin n) (Fin m) F)) ∩
        Prod.fst ⁻¹' ({X} : Set {M : Matrix (Fin n) (Fin m) F // M.rank = k}) = {(X, Y)} := by
      ext ⟨a, b⟩; simp [and_comm]
    have hs2 : Prod.snd ⁻¹' ({Y'} : Set (Matrix (Fin n) (Fin m) F)) ∩
        Prod.fst ⁻¹' ({X'} : Set {M : Matrix (Fin n) (Fin m) F // M.rank = k}) = {(X', Y')} := by
      ext ⟨a, b⟩; simp [and_comm]
    have hm1 : @MeasurableSet ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
        Matrix (Fin n) (Fin m) F) mProd {(X, Y)} := by
      rw [← hs1]; exact hmY.inter (measurable_fst (by change True; trivial))
    have hm2 : @MeasurableSet ({M : Matrix (Fin n) (Fin m) F // M.rank = k} ×
        Matrix (Fin n) (Fin m) F) mProd {(X', Y')} := by
      rw [← hs2]; exact hmY'.inter (measurable_fst (by change True; trivial))
    rw [hs1, hs2, @PMF.toMeasure_apply_singleton _ mProd _ (X, Y) hm1,
      @PMF.toMeasure_apply_singleton _ mProd _ (X', Y') hm2]
    exact channelJoint_uniform_kAmmcChannel_eq F hk ht X X' Y Y' hY hinf
  rw [hsnd_eq, hinter_eq]

/-- **Posterior probability ratio invariance**: for uniform rank-$k$ input, the posterior ratio
$P(\mathbf{X} = X, \mathbf{Y} = Y) / P(\mathbf{Y} = Y)$ depends only on $\mathrm{rk}(Y)$ and
$\dim(\mathrm{row}(X) \cap \mathrm{row}(Y))$. -/
theorem lem_prob_uniform (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m)
    (X X' : {M : Matrix (Fin n) (Fin m) F // M.rank = k})
    (Y Y' : Matrix (Fin n) (Fin m) F)
    (hY : Y.rank = Y'.rank)
    (hinf : Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) =
      Module.finrank F ↥(rowSpace X'.1 ⊓ rowSpace Y')) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    (channelJointPMF uX W (X, Y)) / ((uX.bind W) Y) =
      (channelJointPMF uX W (X', Y')) / ((uX.bind W) Y') := by
  intro _ uX W
  rw [channelJoint_uniform_kAmmcChannel_eq F hk ht X X' Y Y' hY hinf,
    bind_uniform_kAmmcChannel_eq F hk ht Y Y' hY]

/-! #### Posterior fiber count and conditional-entropy sandwich bounds -/

/-- Exact number of rank-$k$ matrices $X \in M_{n \times m}(F)$ satisfying
$\dim(\mathrm{row}(X) \cap \mathrm{row}(Y)) = s'$ when $\mathrm{rank}(Y) = r'$:
$\binom{r'}{s'}_{|F|} \binom{m - r'}{k - s'}_{|F|} |F|^{(r' - s')(k - s')}
\prod_{i=0}^{k-1} (|F|^n - |F|^i)$. -/
noncomputable def kAmmcFiberCount (F : Type*) [Fintype F]
    (n m k r' s' : ℕ) : ℕ :=
  qBinom (Fintype.card F) r' s' * qBinom (Fintype.card F) (m - r') (k - s') *
    Fintype.card F ^ ((r' - s') * (k - s')) *
    ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i)

/-- Definitional unfolding of `kAmmcFiberCount`. -/
theorem kAmmcFiberCount_def (F : Type*) [Fintype F] (n m k r' s' : ℕ) :
    kAmmcFiberCount F n m k r' s' =
      qBinom (Fintype.card F) r' s' * qBinom (Fintype.card F) (m - r') (k - s') *
        Fintype.card F ^ ((r' - s') * (k - s')) *
        ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) := by
  rfl

/-- Exact posterior fiber cardinality: for any $Y \in M_{n \times m}(F)$ and $s' \le k \le
\min\{n, m\}$, the number of rank-$k$ matrices $X$ with
$\dim(\mathrm{row}(X) \cap \mathrm{row}(Y)) = s'$ equals
`kAmmcFiberCount F n m k Y.rank s'`. -/
theorem natCard_kAmmcFiber_eq (F : Type*) [Field F] [Fintype F]
    {n m k : ℕ} (hk : k ≤ min n m) (Y : Matrix (Fin n) (Fin m) F) {s' : ℕ} (hs' : s' ≤ k) :
    Nat.card {X : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
      Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) = s'} =
      kAmmcFiberCount F n m k Y.rank s' := by
  classical
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  let eqv :
      {X : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
        Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) = s'} ≃
      Σ U : {U : Submodule F (Fin m → F) //
        Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ rowSpace Y) = s'},
        {M : Matrix (Fin n) (Fin m) F // rowSpace M = U.1} :=
    { toFun := fun ⟨X, hX⟩ ↦
        ⟨⟨rowSpace X.1, by rw [finrank_rowSpace, X.2], hX⟩, ⟨X.1, rfl⟩⟩
      invFun := fun ⟨U, ⟨M, hM⟩⟩ ↦
        ⟨⟨M, by rw [← finrank_rowSpace, hM, U.2.1]⟩,
          by have h2 := U.2.2; rw [hM]; exact h2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨U, hU⟩, ⟨M, hM⟩⟩ ↦ by dsimp only at hM ⊢; subst hM; rfl }
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ U : {U : Submodule F (Fin m → F) //
      Module.finrank F U = k ∧ Module.finrank F ↥(U ⊓ rowSpace Y) = s'},
      Fintype.card {M : Matrix (Fin n) (Fin m) F // rowSpace M = U.1} =
        ∏ i ∈ Finset.range k, (Fintype.card F ^ n - Fintype.card F ^ i) :=
    fun U ↦ card_matrix_rowSpace_eq U.2.1 hkn
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Submodule.natCard_finrank_eq_and_finrank_inf_eq (rowSpace Y) hs',
    finrank_rowSpace, Module.finrank_fin_fun, Nat.card_eq_fintype_card,
    kAmmcFiberCount_def]

private lemma kAmmcFiberCount_bounds_aux (F : Type*) [Field F] [Fintype F]
    {n m k r' s' : ℕ} (hk : k ≤ min n m)
    (hY_le : r' ≤ m) (hs'_le_r : s' ≤ r') (hs'_le_k : s' ≤ k) (hks : k - s' ≤ m - r') :
    ((Fintype.card F : ℝ) ^ ((r' - s') * s' + (m - k) * (k - s') + k * n) / 4 : ℝ) ≤
      (kAmmcFiberCount F n m k r' s' : ℝ) ∧
    (kAmmcFiberCount F n m k r' s' : ℝ) ≤
      (16 : ℝ) * (Fintype.card F : ℝ) ^ ((r' - s') * s' + (m - k) * (k - s') + k * n) := by
  set q : ℕ := Fintype.card F
  have hq1_nat : 1 < q := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hq1_nat)
  have hq1 : (1 : ℝ) < (q : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hkn : k ≤ n := hk.trans (Nat.min_le_left n m)
  have hkm : k ≤ m := hk.trans (Nat.min_le_right n m)
  have hcast_prod :
      ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ) =
        (q : ℝ) ^ (k * n) * ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i)) := by
    rw [Nat.cast_prod, mul_comm k n, pow_mul]
    have hfac : ∀ i ∈ Finset.range k,
        ((q ^ n - q ^ i : ℕ) : ℝ) = (q : ℝ) ^ n * (1 - (q : ℝ)⁻¹ ^ (n - i)) := fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      have hpow_n : (q : ℝ) ^ n = (q : ℝ) ^ i * (q : ℝ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [Nat.cast_sub (Nat.pow_le_pow_right hq1_nat.le (by omega)), Nat.cast_pow, Nat.cast_pow,
        mul_sub, mul_one]
      congr 1
      rw [hpow_n, mul_assoc, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, mul_one]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have heuler_pos : (0 : ℝ) < eulerQProd k (q : ℝ) := eulerQProd_pos k hq1
  have heuler_le : eulerQProd k (q : ℝ) ≤ ∏ i ∈ Finset.range k, (1 - (q : ℝ)⁻¹ ^ (n - i)) := by
    rw [eulerQProd_eq_prod_sub]
    refine Finset.prod_le_prod₀ (fun i hi ↦ ?_) fun i hi ↦ ?_
    · exact sub_nonneg.mpr (pow_le_one₀ (inv_pos.mpr hq_pos).le
        (inv_le_one_of_one_le₀ hq1.le) (n := k - i))
    · have hik : i < k := Finset.mem_range.mp hi
      linarith [pow_le_pow_of_le_one (inv_pos.mpr hq_pos).le (inv_le_one_of_one_le₀ hq1.le)
        (by omega : k - i ≤ n - i)]
  have hprod_ge : (q : ℝ) ^ (k * n) / 4 ≤ ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ) := by
    rw [hcast_prod, div_eq_mul_inv, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
    exact mul_le_mul_of_nonneg_left ((one_fourth_lt_eulerQProd hq2).le.trans heuler_le)
      (pow_nonneg hq_pos.le _)
  have hprod_le : ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ) ≤ (q : ℝ) ^ (k * n) := by
    have hnat : ∏ i ∈ Finset.range k, (q ^ n - q ^ i) ≤ q ^ (n * k) :=
      (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ Nat.sub_le (q ^ n) _).trans_eq
        (by rw [Finset.prod_const, Finset.card_range, pow_mul])
    rw [mul_comm k n]
    exact_mod_cast hnat
  have hqb1_ge : (q : ℝ) ^ ((r' - s') * s') ≤ ((qBinom q r' s' : ℕ) : ℝ) := by
    rw [qBinom_natCast]; exact pow_le_qBinom hs'_le_r hq1
  have hqb2_ge : (q : ℝ) ^ ((m - r' - (k - s')) * (k - s')) ≤
      ((qBinom q (m - r') (k - s') : ℕ) : ℝ) := by
    rw [qBinom_natCast]; exact pow_le_qBinom hks hq1
  have hqb1_le : ((qBinom q r' s' : ℕ) : ℝ) ≤ 4 * (q : ℝ) ^ ((r' - s') * s') := by
    rw [qBinom_natCast]; exact (qBinom_lt_four_mul_pow hs'_le_r hq2).le
  have hqb2_le : ((qBinom q (m - r') (k - s') : ℕ) : ℝ) ≤
      4 * (q : ℝ) ^ ((m - r' - (k - s')) * (k - s')) := by
    rw [qBinom_natCast]; exact (qBinom_lt_four_mul_pow hks hq2).le
  have hexp :
      (r' - s') * s' + (m - r' - (k - s')) * (k - s') + (r' - s') * (k - s') + k * n =
        (r' - s') * s' + (m - k) * (k - s') + k * n := by
    have h1 : m - r' - (k - s') + (r' - s') = m - k := by omega
    calc (r' - s') * s' + (m - r' - (k - s')) * (k - s') + (r' - s') * (k - s') + k * n
        = (r' - s') * s' + (m - r' - (k - s') + (r' - s')) * (k - s') + k * n := by ring
      _ = (r' - s') * s' + (m - k) * (k - s') + k * n := by rw [h1]
  rw [kAmmcFiberCount_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
  constructor
  · calc (q : ℝ) ^ ((r' - s') * s' + (m - k) * (k - s') + k * n) / 4
        = (q : ℝ) ^ ((r' - s') * s') * (q : ℝ) ^ ((m - r' - (k - s')) * (k - s')) *
            (q : ℝ) ^ ((r' - s') * (k - s')) * ((q : ℝ) ^ (k * n) / 4) := by
          rw [← hexp, pow_add, pow_add, pow_add]; ring
      _ ≤ ((qBinom q r' s' : ℕ) : ℝ) * ((qBinom q (m - r') (k - s') : ℕ) : ℝ) *
            (q : ℝ) ^ ((r' - s') * (k - s')) *
          ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ) := by
          gcongr
  · calc ((qBinom q r' s' : ℕ) : ℝ) * ((qBinom q (m - r') (k - s') : ℕ) : ℝ) *
            (q : ℝ) ^ ((r' - s') * (k - s')) *
            ((∏ i ∈ Finset.range k, (q ^ n - q ^ i) : ℕ) : ℝ)
        ≤ (4 * (q : ℝ) ^ ((r' - s') * s')) * (4 * (q : ℝ) ^ ((m - r' - (k - s')) * (k - s'))) *
            (q : ℝ) ^ ((r' - s') * (k - s')) * (q : ℝ) ^ (k * n) := by
          gcongr
      _ = 16 * (q : ℝ) ^ ((r' - s') * s' + (m - k) * (k - s') + k * n) := by
          rw [← hexp, pow_add, pow_add, pow_add]; ring

private lemma kAmmcFiber_le_conditions {F : Type*} [Field F] {n m k s' : ℕ}
    {Y : Matrix (Fin n) (Fin m) F}
    (hne : Nonempty {X : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
      Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) = s'}) :
    Y.rank ≤ m ∧ s' ≤ Y.rank ∧ s' ≤ k ∧ k - s' ≤ m - Y.rank := by
  obtain ⟨⟨X, hX⟩, hinf⟩ := hne
  have hY_le : Y.rank ≤ m := Y.rank_le_width
  have hs'_le_r : s' ≤ Y.rank := by
    rw [← hinf, ← finrank_rowSpace Y]
    exact Submodule.finrank_mono inf_le_right
  have hs'_le_k : s' ≤ k := by
    have h1 := Submodule.finrank_mono (inf_le_left : rowSpace X ⊓ rowSpace Y ≤ rowSpace X)
    rw [finrank_rowSpace, hX] at h1
    exact hinf ▸ h1
  have hks : k - s' ≤ m - Y.rank := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (rowSpace X) (rowSpace Y)
    have hle : Module.finrank F ↥(rowSpace X ⊔ rowSpace Y) ≤ m := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (rowSpace X ⊔ rowSpace Y)
    rw [finrank_rowSpace, finrank_rowSpace, hX, hinf] at hsup
    omega
  exact ⟨hY_le, hs'_le_r, hs'_le_k, hks⟩

/-- Logarithmic lower bound on the posterior fiber count when the fiber subtype is nonempty:
$(r' - s')s' + (m - k)(k - s') + k n - \log_{|F|} 4 \le
\log_{|F|} \mathrm{kAmmcFiberCount}(F, n, m, k, r', s')$. -/
theorem sub_logb_four_le_logb_kAmmcFiberCount (F : Type*) [Field F] [Fintype F]
    {n m k : ℕ} (hk : k ≤ min n m) {Y : Matrix (Fin n) (Fin m) F} {s' : ℕ}
    (hne : Nonempty {X : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
      Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) = s'}) :
    (((Y.rank - s') * s' + (m - k) * (k - s') + k * n : ℕ) : ℝ) -
        Real.logb (Fintype.card F) 4 ≤
      Real.logb (Fintype.card F) (kAmmcFiberCount F n m k Y.rank s' : ℝ) := by
  obtain ⟨hY_le, hs'_le_r, hs'_le_k, hks⟩ := kAmmcFiber_le_conditions hne
  set q : ℕ := Fintype.card F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set E : ℕ := (Y.rank - s') * s' + (m - k) * (k - s') + k * n
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ E := pow_pos hq_pos E
  have hbd := (kAmmcFiberCount_bounds_aux F hk hY_le hs'_le_r hs'_le_k hks).1
  have hlog := Real.logb_le_logb_of_le hq1 (by positivity : (0 : ℝ) < (q : ℝ) ^ E / 4) hbd
  rw [Real.logb_div hpow_pos.ne' (by norm_num), Real.logb_pow,
    Real.logb_self_eq_one hq1, mul_one] at hlog
  exact hlog

/-- Logarithmic upper bound on the posterior fiber count when the fiber subtype is nonempty:
$\log_{|F|} \mathrm{kAmmcFiberCount}(F, n, m, k, r', s') \le
(r' - s')s' + (m - k)(k - s') + k n + 2 \log_{|F|} 4$. -/
theorem logb_kAmmcFiberCount_le_add_two_logb_four (F : Type*) [Field F] [Fintype F]
    {n m k : ℕ} (hk : k ≤ min n m) {Y : Matrix (Fin n) (Fin m) F} {s' : ℕ}
    (hne : Nonempty {X : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
      Module.finrank F ↥(rowSpace X.1 ⊓ rowSpace Y) = s'}) :
    Real.logb (Fintype.card F) (kAmmcFiberCount F n m k Y.rank s' : ℝ) ≤
      (((Y.rank - s') * s' + (m - k) * (k - s') + k * n : ℕ) : ℝ) +
        2 * Real.logb (Fintype.card F) 4 := by
  obtain ⟨hY_le, hs'_le_r, hs'_le_k, hks⟩ := kAmmcFiber_le_conditions hne
  set q : ℕ := Fintype.card F
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set E : ℕ := (Y.rank - s') * s' + (m - k) * (k - s') + k * n
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ E := pow_pos hq_pos E
  have hbd := kAmmcFiberCount_bounds_aux F hk hY_le hs'_le_r hs'_le_k hks
  have hcnt_pos : (0 : ℝ) < (kAmmcFiberCount F n m k Y.rank s' : ℝ) :=
    lt_of_lt_of_le (by positivity) hbd.1
  have hlog := Real.logb_le_logb_of_le hq1 hcnt_pos hbd.2
  rw [Real.logb_mul (by norm_num) hpow_pos.ne', Real.logb_pow, Real.logb_self_eq_one hq1,
    mul_one, show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.logb_pow,
    show ((2 : ℕ) : ℝ) = 2 by norm_num] at hlog
  linarith

/-- **Posterior conditional-entropy lower bound**: for any event $G \subseteq \mathbb{N} \times
\mathbb{N}$ on $(\mathrm{rk}(Y), \dim(\mathrm{row}(X) \cap \mathrm{row}(Y)))$ with joint
probability $p$, if every $(X, Y)$ in the support of the joint law satisfying $G$ has
$\log_{|F|} \mathrm{kAmmcFiberCount}(F, n, m, k, \mathrm{rk}(Y), s') \ge L$, then
$p \cdot L \le H(\mathbf{X} \mid \mathbf{Y}) / \log |F|$. -/
theorem le_condEntropyBase_uniform_kAmmcChannel (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) (G : Set (ℕ × ℕ)) (L : ℝ) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) F // M.rank = k} := ⊤
    let _ : MeasurableSpace (Matrix (Fin n) (Fin m) F) := ⊤
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    let J := channelJointPMF uX W
    let Ev : Set ({M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F) :=
      {z | (z.2.rank, Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) ∈ G}
    (∀ z ∈ J.support ∩ Ev,
      L ≤ Real.logb (Fintype.card F) (kAmmcFiberCount F n m k z.2.rank
        (Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) : ℝ)) →
    ((J.toOuterMeasure Ev).toReal) * L ≤
      condEntropyReal J.toMeasure / Real.log (Fintype.card F) := by
  classical
  intro _ mX mY uX W J Ev hL
  let _ := mX; let _ := mY
  have hlog_pos : 0 < Real.log (Fintype.card F : ℝ) :=
    Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  rw [le_div_iff₀ hlog_pos]
  have hmeas₁ : MeasurableSingletonClass {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
    ⟨fun _ ↦ trivial⟩
  have hmeas₂ : MeasurableSingletonClass (Matrix (Fin n) (Fin m) F) := ⟨fun _ ↦ trivial⟩
  rw [condEntropyReal_channelJointPMF uX W]
  simp_rw [channelOutputPMF_def]
  have hterm_nn : ∀ (y : Matrix (Fin n) (Fin m) F)
      (x : {M : Matrix (Fin n) (Fin m) F // M.rank = k}),
      0 ≤ ((uX x).toReal * (W x y).toReal) *
        Real.log (((uX.bind W) y).toReal / ((uX x).toReal * (W x y).toReal)) := fun y x ↦ by
    have hxy_nn : 0 ≤ (uX x).toReal * (W x y).toReal :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    by_cases h0 : (uX x).toReal * (W x y).toReal = 0
    · simp [h0]
    · have hpos : 0 < (uX x).toReal * (W x y).toReal := lt_of_le_of_ne hxy_nn (Ne.symm h0)
      have hle : (uX x).toReal * (W x y).toReal ≤ ((uX.bind W) y).toReal := by
        have h1 : J (x, y) ≤ (uX.bind W) y := by
          rw [channelJointPMF_apply, PMF.bind_apply, tsum_fintype]
          exact Finset.single_le_sum (f := fun x' ↦ uX x' * W x' y)
            (fun _ _ ↦ zero_le) (Finset.mem_univ x)
        have h2 := ENNReal.toReal_mono ((uX.bind W).apply_ne_top y) h1
        simpa [J, channelJointPMF_apply, ENNReal.toReal_mul] using h2
      exact mul_nonneg hxy_nn (Real.log_nonneg ((one_le_div hpos).mpr hle))
  have hsum_ge :
      ∑ z ∈ Finset.univ.filter (· ∈ Ev),
        ((uX z.1).toReal * (W z.1 z.2).toReal) *
          Real.log (((uX.bind W) z.2).toReal / ((uX z.1).toReal * (W z.1 z.2).toReal)) ≤
      ∑ y : Matrix (Fin n) (Fin m) F,
        ∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
          ((uX x).toReal * (W x y).toReal) *
            Real.log (((uX.bind W) y).toReal / ((uX x).toReal * (W x y).toReal)) := by
    have hcomm :
        (∑ z ∈ Finset.univ.filter (· ∈ Ev), ((uX z.1).toReal * (W z.1 z.2).toReal) *
          Real.log (((uX.bind W) z.2).toReal / ((uX z.1).toReal * (W z.1 z.2).toReal))) ≤
        ∑ z : {M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F,
          ((uX z.1).toReal * (W z.1 z.2).toReal) *
            Real.log (((uX.bind W) z.2).toReal / ((uX z.1).toReal * (W z.1 z.2).toReal)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun ⟨x, y⟩ _ _ ↦ hterm_nn y x)
    exact hcomm.trans_eq (Fintype.sum_prod_type_right _)
  have hp_sum :
      (J.toOuterMeasure Ev).toReal =
        ∑ z ∈ Finset.univ.filter (· ∈ Ev), (uX z.1).toReal * (W z.1 z.2).toReal := by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ ↦ by by_cases hz : z ∈ Ev <;> simp [hz, J.apply_ne_top]),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : z ∈ Ev
    · rw [Set.indicator_of_mem hz]
      simp only [hz, ↓reduceIte]
      rw [show J z = uX z.1 * W z.1 z.2 from channelJointPMF_apply uX W z.1 z.2,
        ENNReal.toReal_mul]
    · simp [hz]
  have hpointwise : ∀ z ∈ Finset.univ.filter (· ∈ Ev),
      ((uX z.1).toReal * (W z.1 z.2).toReal) * (L * Real.log (Fintype.card F : ℝ)) ≤
        ((uX z.1).toReal * (W z.1 z.2).toReal) *
          Real.log (((uX.bind W) z.2).toReal / ((uX z.1).toReal * (W z.1 z.2).toReal)) := by
    intro ⟨x, y⟩ hz
    have hzy : (x, y) ∈ Ev := (Finset.mem_filter.mp hz).2
    by_cases hJ0 : J (x, y) = 0
    · have hreal0 : (uX x).toReal * (W x y).toReal = 0 := by
        simpa [J, channelJointPMF_apply, ENNReal.toReal_mul] using congrArg ENNReal.toReal hJ0
      simp [hreal0]
    · have hsupp : (x, y) ∈ J.support := (J.mem_support_iff (x, y)).mpr hJ0
      have hJ_pos : 0 < (J (x, y)).toReal := ENNReal.toReal_pos hJ0 (J.apply_ne_top _)
      have hxy_pos : 0 < (uX x).toReal * (W x y).toReal := by
        simpa [J, channelJointPMF_apply, ENNReal.toReal_mul] using hJ_pos
      set s' := Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y)
      have hs' : s' ≤ k := by
        rw [← x.2, ← finrank_rowSpace x.1]
        exact Submodule.finrank_mono inf_le_left
      let fib := Finset.univ.filter fun x' : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
        Module.finrank F ↥(rowSpace x'.1 ⊓ rowSpace y) = s'
      have hfib_card : fib.card = kAmmcFiberCount F n m k y.rank s' := by
        rw [← Fintype.card_coe]
        let eqv : {x' : {M : Matrix (Fin n) (Fin m) F // M.rank = k} // x' ∈ fib} ≃
            {x' : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
              Module.finrank F ↥(rowSpace x'.1 ⊓ rowSpace y) = s'} :=
          Equiv.subtypeEquivRight fun x' ↦ by simp [fib]
        rw [← Nat.card_eq_fintype_card, Nat.card_congr eqv, natCard_kAmmcFiber_eq F hk y hs']
      have huY_ge : (kAmmcFiberCount F n m k y.rank s' : ℝ) * (J (x, y)).toReal ≤
          ((uX.bind W) y).toReal := by
        have h1 : ∑ x' ∈ fib, J (x', y) ≤ (uX.bind W) y := by
          rw [PMF.bind_apply, tsum_fintype]
          simp_rw [← channelJointPMF_apply uX W]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ fib)
        have hconst : ∑ x' ∈ fib, J (x', y) = (fib.card : ℝ≥0∞) * J (x, y) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun x' hx' ↦
            channelJoint_uniform_kAmmcChannel_eq F hk ht x' x y y rfl (Finset.mem_filter.mp hx').2
        rw [hconst] at h1
        have h2 := ENNReal.toReal_mono ((uX.bind W).apply_ne_top y) h1
        rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, hfib_card] at h2
      have hN_pos : (0 : ℝ) < (kAmmcFiberCount F n m k y.rank s' : ℝ) := by
        rw [← hfib_card]
        exact Nat.cast_pos.mpr
          (Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      have hL_z := hL (x, y) ⟨hsupp, hzy⟩
      rw [Real.logb, le_div_iff₀ hlog_pos] at hL_z
      have hlog_le : Real.log (kAmmcFiberCount F n m k y.rank s' : ℝ) ≤
          Real.log (((uX.bind W) y).toReal / (J (x, y)).toReal) :=
        Real.log_le_log hN_pos ((le_div_iff₀ hJ_pos).mpr huY_ge)
      have hJ_eq : (J (x, y)).toReal = (uX x).toReal * (W x y).toReal := by
        simp [J, channelJointPMF_apply, ENNReal.toReal_mul]
      rw [hJ_eq] at hlog_le
      exact mul_le_mul_of_nonneg_left (hL_z.trans hlog_le) hxy_pos.le
  calc (J.toOuterMeasure Ev).toReal * L * Real.log (Fintype.card F : ℝ)
      = (∑ z ∈ Finset.univ.filter (· ∈ Ev), (uX z.1).toReal * (W z.1 z.2).toReal) *
          (L * Real.log (Fintype.card F : ℝ)) := by rw [hp_sum]; ring
    _ = ∑ z ∈ Finset.univ.filter (· ∈ Ev),
          ((uX z.1).toReal * (W z.1 z.2).toReal) * (L * Real.log (Fintype.card F : ℝ)) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ z ∈ Finset.univ.filter (· ∈ Ev),
          ((uX z.1).toReal * (W z.1 z.2).toReal) *
            Real.log (((uX.bind W) z.2).toReal / ((uX z.1).toReal * (W z.1 z.2).toReal)) :=
        Finset.sum_le_sum hpointwise
    _ ≤ ∑ y : Matrix (Fin n) (Fin m) F,
          ∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
            ((uX x).toReal * (W x y).toReal) *
              Real.log (((uX.bind W) y).toReal / ((uX x).toReal * (W x y).toReal)) := hsum_ge

private lemma sum_negMulLog_le_mul_log_card {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw_nn : ∀ a ∈ S, 0 ≤ w a) (hS : S.Nonempty) :
    ∑ a ∈ S, Real.negMulLog (w a) ≤
      (∑ a ∈ S, w a) * Real.log (S.card : ℝ) -
        Real.log (∑ a ∈ S, w a) * (∑ a ∈ S, w a) := by
  set T : ℝ := ∑ a ∈ S, w a
  have hT_nn : 0 ≤ T := Finset.sum_nonneg hw_nn
  rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
  · have hw0 : ∀ a ∈ S, w a = 0 := fun a ha ↦
      le_antisymm ((Finset.single_le_sum hw_nn ha).trans_eq hT0.symm) (hw_nn a ha)
    have hsum0 : ∑ a ∈ S, Real.negMulLog (w a) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by simp [hw0 a ha]
    rw [hsum0, ← hT0]
    simp
  · have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
    have hconc := Real.concaveOn_negMulLog.le_map_sum (t := S)
      (w := fun _ ↦ (S.card : ℝ)⁻¹) (p := w)
      (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun a ha ↦ hw_nn a ha)
    have havg : (∑ a ∈ S, (S.card : ℝ)⁻¹ • w a) = T / (S.card : ℝ) := by
      rw [← Finset.smul_sum, smul_eq_mul, div_eq_inv_mul]
    rw [havg] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc hcard_pos.le
    have hlhs : (S.card : ℝ) * ∑ a ∈ S, (S.card : ℝ)⁻¹ • Real.negMulLog (w a) =
        ∑ a ∈ S, Real.negMulLog (w a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
    rw [hlhs] at hmul
    have hrhs : (S.card : ℝ) * Real.negMulLog (T / (S.card : ℝ)) =
        T * Real.log (S.card : ℝ) - Real.log T * T := by
      rw [Real.negMulLog, Real.log_div hT_pos.ne' hcard_pos.ne']
      field_simp [hcard_pos.ne']
      ring
    rw [← hrhs]
    exact hmul

/-- **Posterior conditional-entropy upper bound**: for any event $G \subseteq \mathbb{N} \times
\mathbb{N}$ on $(\mathrm{rk}(Y), \dim(\mathrm{row}(X) \cap \mathrm{row}(Y)))$ with joint
probability $p$, if every $(X, Y)$ in the support of the joint law satisfying $G$ has intersection
dimension in $S_{\mathrm{set}}$ and
$\log_{|F|} \mathrm{kAmmcFiberCount}(F, n, m, k, \mathrm{rk}(Y), s') \le U$, then
$H(\mathbf{X} \mid \mathbf{Y}) / \log |F| \le \log_{|F|} 2 +
p (\log_{|F|} |S_{\mathrm{set}}| + U) + (1 - p) m n$. -/
theorem condEntropyBase_uniform_kAmmcChannel_le (F : Type*) [Field F] [Fintype F]
    {n m k t : ℕ} (hk : k ≤ min n m) (ht : t ≤ min n m) (G : Set (ℕ × ℕ))
    (S_set : Finset ℕ) (hS_ne : S_set.Nonempty) (U : ℝ) :
    let _ : Nonempty {M : Matrix (Fin n) (Fin m) F // M.rank = k} := nonempty_matrix_rank_eq hk
    let _ : MeasurableSpace {M : Matrix (Fin n) (Fin m) F // M.rank = k} := ⊤
    let _ : MeasurableSpace (Matrix (Fin n) (Fin m) F) := ⊤
    let uX := PMF.uniformFintype {M : Matrix (Fin n) (Fin m) F // M.rank = k}
    let W := kAmmcChannel F n m k t ht
    let J := channelJointPMF uX W
    let Ev : Set ({M : Matrix (Fin n) (Fin m) F // M.rank = k} × Matrix (Fin n) (Fin m) F) :=
      {z | (z.2.rank, Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) ∈ G}
    let p := (J.toOuterMeasure Ev).toReal
    (∀ z ∈ J.support ∩ Ev,
      Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2) ∈ S_set ∧
      Real.logb (Fintype.card F)
        (kAmmcFiberCount F n m k z.2.rank
          (Module.finrank F ↥(rowSpace z.1.1 ⊓ rowSpace z.2)) : ℝ) ≤ U) →
    condEntropyReal J.toMeasure / Real.log (Fintype.card F) ≤
      Real.logb (Fintype.card F) 2 +
        p * (Real.logb (Fintype.card F) S_set.card + U) +
        (1 - p) * (m * n : ℝ) := by
  classical
  intro _ mX mY uX W J Ev p hEv
  let _ := mX; let _ := mY
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hlog_pos : 0 < Real.log (Fintype.card F : ℝ) := Real.log_pos hq1
  have _ : MeasurableSingletonClass {M : Matrix (Fin n) (Fin m) F // M.rank = k} :=
    ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (Matrix (Fin n) (Fin m) F) := ⟨fun _ ↦ trivial⟩
  rw [div_le_iff₀ hlog_pos, condEntropyReal_channelJointPMF uX W]
  simp_rw [channelOutputPMF_def]
  have hsum_y : ∀ y : Matrix (Fin n) (Fin m) F,
      (∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
        ((uX x).toReal * (W x y).toReal) *
          Real.log (((uX.bind W) y).toReal / ((uX x).toReal * (W x y).toReal))) ≤
      ((uX.bind W) y).toReal * Real.log 2 +
        (∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal) *
          (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) +
        (((uX.bind W) y).toReal -
          ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal) *
          ((m * n : ℝ) * Real.log (Fintype.card F : ℝ)) := by
    intro y
    set uYy : ℝ := ((uX.bind W) y).toReal
    have huYy_eq :
        uYy = ∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k}, (J (x, y)).toReal := by
      simp only [uYy, PMF.bind_apply, tsum_fintype]
      rw [ENNReal.toReal_sum (fun x _ ↦
        ENNReal.mul_ne_top (uX.apply_ne_top x) ((W x).apply_ne_top y))]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [J, channelJointPMF_apply]
    rcases le_or_gt uYy 0 with huY0 | huY_pos
    · have huY_eq0 : uYy = 0 := le_antisymm huY0 ENNReal.toReal_nonneg
      have hJ0 : ∀ x, (J (x, y)).toReal = 0 := fun x ↦ by
        have hle : (J (x, y)).toReal ≤ uYy := by
          rw [huYy_eq]
          exact Finset.single_le_sum (f := fun x' ↦ (J (x', y)).toReal)
            (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x)
        linarith [ENNReal.toReal_nonneg (a := J (x, y))]
      have hsumL :
          (∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
            ((uX x).toReal * (W x y).toReal) *
              Real.log (uYy / ((uX x).toReal * (W x y).toReal))) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ by
          have h0 : (uX x).toReal * (W x y).toReal = 0 := by
            simpa [J, channelJointPMF_apply, ENNReal.toReal_mul] using hJ0 x
          simp [h0]
      have hsumE0 :
          ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal = 0 :=
        Finset.sum_eq_zero fun x _ ↦ hJ0 x
      rw [hsumL, huY_eq0, hsumE0]; simp
    · let A_y := Finset.univ.filter fun x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
        (x, y) ∈ J.support ∩ Ev
      let B_y := Finset.univ.filter fun x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
        ¬ ((x, y) ∈ Ev)
      have hrewrite :
          (∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
            ((uX x).toReal * (W x y).toReal) *
              Real.log (uYy / ((uX x).toReal * (W x y).toReal))) =
            uYy * ∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
              Real.negMulLog ((J (x, y)).toReal / uYy) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [show (uX x).toReal * (W x y).toReal = (J (x, y)).toReal by
          simp [J, channelJointPMF_apply, ENNReal.toReal_mul]]
        by_cases h0 : (J (x, y)).toReal = 0
        · simp [h0]
        · rw [Real.negMulLog, Real.log_div h0 huY_pos.ne', Real.log_div huY_pos.ne' h0]
          field_simp [huY_pos.ne']; ring
      have hA_sub : ∀ x, x ∈ A_y → x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev) := fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨Finset.mem_univ _, hx.2.2⟩
      have hA_zero : ∀ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), x ∉ A_y → J (x, y) = 0 :=
        fun x hx hxnot ↦ by
          rw [Finset.mem_filter] at hx
          have hnot_supp : (x, y) ∉ J.support := fun hs ↦
            hxnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hx.2⟩)
          exact (J.apply_eq_zero_iff (x, y)).mpr hnot_supp
      have hsplit_sum :
          (∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
            Real.negMulLog ((J (x, y)).toReal / uYy)) =
            (∑ x ∈ A_y, Real.negMulLog ((J (x, y)).toReal / uYy)) +
            (∑ x ∈ B_y, Real.negMulLog ((J (x, y)).toReal / uYy)) := by
        have hpart := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset {M : Matrix (Fin n) (Fin m) F // M.rank = k})
          (fun x ↦ (x, y) ∈ Ev) (fun x ↦ Real.negMulLog ((J (x, y)).toReal / uYy))
        rw [← hpart]
        congr 1
        exact (Finset.sum_subset hA_sub fun x hx hxnot ↦ by
          simp [hA_zero x hx hxnot]).symm
      set pA : ℝ := ∑ x ∈ A_y, (J (x, y)).toReal / uYy
      set pB : ℝ := ∑ x ∈ B_y, (J (x, y)).toReal / uYy
      have hp_ev :
          ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal / uYy = pA :=
        (Finset.sum_subset hA_sub fun x hx hxnot ↦ by simp [hA_zero x hx hxnot]).symm
      have hpAB_eq : pA + pB = 1 := by
        rw [← hp_ev]; dsimp only [pB, B_y]
        rw [Finset.sum_filter_add_sum_filter_not, ← Finset.sum_div, ← huYy_eq,
          div_self huY_pos.ne']
      have hpA_nn :
          0 ≤ pA := Finset.sum_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg huY_pos.le
      have hpB_nn :
          0 ≤ pB := Finset.sum_nonneg fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg huY_pos.le
      have hA_bound : ∑ x ∈ A_y, Real.negMulLog ((J (x, y)).toReal / uYy) ≤
          pA * (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) -
            Real.log pA * pA := by
        rcases A_y.eq_empty_or_nonempty with hAe | hAne
        · simp [pA, hAe]
        · let S_realized := S_set.filter fun s' ↦
            ∃ x ∈ A_y, Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y) = s'
          have hsub_union : A_y ⊆ S_realized.biUnion fun s' ↦
              Finset.univ.filter fun x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
                Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y) = s' := fun x hx ↦
            Finset.mem_biUnion.mpr ⟨_, Finset.mem_filter.mpr
              ⟨(hEv (x, y) (Finset.mem_filter.mp hx).2).1, x, hx, rfl⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          have hcard_le : (A_y.card : ℝ) ≤ (S_set.card : ℝ) * (Fintype.card F : ℝ) ^ U := by
            have h1 := (Finset.card_le_card hsub_union).trans Finset.card_biUnion_le
            have h2 : ((∑ s' ∈ S_realized,
                (Finset.univ.filter fun x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
                  Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y) = s').card : ℕ) : ℝ) ≤
                ∑ _s' ∈ S_realized, (Fintype.card F : ℝ) ^ U := by
              rw [Nat.cast_sum]
              refine Finset.sum_le_sum fun s' hs' ↦ ?_
              obtain ⟨_, x₁, hx₁A, hx₁s'⟩ := Finset.mem_filter.mp hs'
              have hs'_le_k : s' ≤ k := by
                have h1 := Submodule.finrank_mono
                  (inf_le_left : rowSpace x₁.1 ⊓ rowSpace y ≤ rowSpace x₁.1)
                rw [finrank_rowSpace, x₁.2] at h1
                exact hx₁s' ▸ h1
              have hcard_fib :
                  (Finset.univ.filter
                    fun x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
                      Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y) = s').card =
                    kAmmcFiberCount F n m k y.rank s' := by
                rw [← Fintype.card_coe]
                let eqv :
                    {x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
                      x ∈ Finset.univ.filter
                        fun x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} ↦
                          Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y) = s'} ≃
                    {x : {M : Matrix (Fin n) (Fin m) F // M.rank = k} //
                      Module.finrank F ↥(rowSpace x.1 ⊓ rowSpace y) = s'} :=
                  Equiv.subtypeEquivRight fun x ↦ by simp
                rw [← Nat.card_eq_fintype_card, Nat.card_congr eqv,
                  natCard_kAmmcFiber_eq F hk y hs'_le_k]
              rw [hcard_fib]
              have hU_bd := (hEv (x₁, y) (Finset.mem_filter.mp hx₁A).2).2
              have hcnt_pos : (0 : ℝ) < (kAmmcFiberCount F n m k y.rank s' : ℝ) := by
                rw [← hcard_fib]
                exact Nat.cast_pos.mpr
                  (Finset.card_pos.mpr ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₁s'⟩⟩)
              rwa [hx₁s', Real.logb_le_iff_le_rpow hq1 hcnt_pos] at hU_bd
            have h3 : (∑ _s' ∈ S_realized, (Fintype.card F : ℝ) ^ U) ≤
                (S_set.card : ℝ) * (Fintype.card F : ℝ) ^ U := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _)))
                (Real.rpow_nonneg (zero_lt_one.trans hq1).le U)
            exact (Nat.cast_le.mpr h1).trans (h2.trans h3)
          have hconcA := sum_negMulLog_le_mul_log_card A_y (fun x ↦ (J (x, y)).toReal / uYy)
            (fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg huY_pos.le) hAne
          have hlogA : Real.log (A_y.card : ℝ) ≤
              Real.log S_set.card + U * Real.log (Fintype.card F : ℝ) := by
            have h1 := Real.log_le_log (Nat.cast_pos.mpr hAne.card_pos) hcard_le
            rwa [Real.log_mul (Nat.cast_pos.mpr hS_ne.card_pos).ne'
                (Real.rpow_pos_of_pos (zero_lt_one.trans hq1) U).ne',
              Real.log_rpow (zero_lt_one.trans hq1)] at h1
          have hpA_log : Real.log (A_y.card : ℝ) * pA ≤
              pA * (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlogA hpA_nn
          nlinarith [hconcA]
      have hB_bound : ∑ x ∈ B_y, Real.negMulLog ((J (x, y)).toReal / uYy) ≤
          pB * ((m * n : ℝ) * Real.log (Fintype.card F : ℝ)) - Real.log pB * pB := by
        rcases B_y.eq_empty_or_nonempty with hBe | hBne
        · simp [pB, hBe]
        · have hB_card_le : (B_y.card : ℝ) ≤ (Fintype.card F : ℝ) ^ (m * n) := by
            have h1 : B_y.card ≤ Fintype.card (Matrix (Fin n) (Fin m) F) :=
              (Finset.card_le_card_of_injOn Subtype.val (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Subtype.ext h)).trans_eq (by simp)
            have h2 : Fintype.card (Matrix (Fin n) (Fin m) F) = Fintype.card F ^ (m * n) := by
              rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_eq_fintype_card,
                Nat.card_fin, Nat.card_fin]
            exact_mod_cast h1.trans_eq h2
          have hconcB := sum_negMulLog_le_mul_log_card B_y (fun x ↦ (J (x, y)).toReal / uYy)
            (fun _ _ ↦ div_nonneg ENNReal.toReal_nonneg huY_pos.le) hBne
          have hlogB : Real.log (B_y.card : ℝ) ≤ (m * n : ℝ) * Real.log (Fintype.card F : ℝ) := by
            have h1 := Real.log_le_log (Nat.cast_pos.mpr hBne.card_pos) hB_card_le
            rwa [Real.log_pow, Nat.cast_mul] at h1
          have hpB_log : Real.log (B_y.card : ℝ) * pB ≤
              pB * ((m * n : ℝ) * Real.log (Fintype.card F : ℝ)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left hlogB hpB_nn
          nlinarith [hconcB]
      have hbin : -Real.log pA * pA - Real.log pB * pB ≤ Real.log 2 := by
        have hsum_bin : -Real.log pA * pA - Real.log pB * pB =
            Real.negMulLog pA + Real.negMulLog pB := by simp only [Real.negMulLog]; ring
        rw [hsum_bin, show pB = 1 - pA by linarith,
          ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        exact Real.binEntropy_le_log_two
      have hpA_mul : uYy * pA =
          ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal := by
        rw [← hp_ev, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ by field_simp [huY_pos.ne']
      have hpB_mul : uYy * pB =
          uYy - ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal := by
        linarith [show uYy * pA + uYy * pB = uYy by rw [← mul_add, hpAB_eq, mul_one]]
      rw [hrewrite, hsplit_sum]
      calc uYy * (∑ x ∈ A_y, Real.negMulLog ((J (x, y)).toReal / uYy) +
              ∑ x ∈ B_y, Real.negMulLog ((J (x, y)).toReal / uYy))
          ≤ uYy * (Real.log 2 + pA * (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) +
              pB * ((m * n : ℝ) * Real.log (Fintype.card F : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) huY_pos.le
        _ = uYy * Real.log 2 +
              (uYy * pA) * (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) +
              (uYy * pB) * ((m * n : ℝ) * Real.log (Fintype.card F : ℝ)) := by ring
        _ = _ := by rw [hpA_mul, hpB_mul]
  have htot_y : ∑ y : Matrix (Fin n) (Fin m) F, ((uX.bind W) y).toReal = 1 :=
    PMF.sum_toReal_eq_one (uX.bind W)
  have hp_eq : p =
      ∑ y : Matrix (Fin n) (Fin m) F,
        ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal := by
    dsimp only [p]
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun z _ ↦ by by_cases hz : z ∈ Ev <;> simp [hz, J.apply_ne_top]),
      Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by by_cases hx : (x, y) ∈ Ev <;> simp [hx]
  have hsum_all :
      (∑ y : Matrix (Fin n) (Fin m) F,
        ∑ x : {M : Matrix (Fin n) (Fin m) F // M.rank = k},
          ((uX x).toReal * (W x y).toReal) *
            Real.log (((uX.bind W) y).toReal / ((uX x).toReal * (W x y).toReal))) ≤
      ∑ y : Matrix (Fin n) (Fin m) F,
        (((uX.bind W) y).toReal * Real.log 2 +
          (∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal) *
            (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) +
          (((uX.bind W) y).toReal -
            ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal) *
            ((m * n : ℝ) * Real.log (Fintype.card F : ℝ))) :=
    Finset.sum_le_sum fun y _ ↦ hsum_y y
  have hsum_lhs :
      (∑ y : Matrix (Fin n) (Fin m) F,
        (((uX.bind W) y).toReal * Real.log 2 +
          (∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal) *
            (Real.log S_set.card + U * Real.log (Fintype.card F : ℝ)) +
          (((uX.bind W) y).toReal -
            ∑ x ∈ Finset.univ.filter (fun x ↦ (x, y) ∈ Ev), (J (x, y)).toReal) *
            ((m * n : ℝ) * Real.log (Fintype.card F : ℝ)))) =
      (Real.logb (Fintype.card F) 2 + p * (Real.logb (Fintype.card F) S_set.card + U) +
          (1 - p) * (m * n : ℝ)) * Real.log (Fintype.card F : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, htot_y, one_mul,
      ← Finset.sum_mul, ← hp_eq, ← Finset.sum_mul, Finset.sum_sub_distrib, htot_y, ← hp_eq,
      Real.logb, Real.logb]
    field_simp [hlog_pos.ne']
  have hfinal := hsum_all.trans_eq hsum_lhs
  simpa only [mul_assoc] using hfinal

end PosteriorUniformity

end Papers.arxiv_2210_14100

end
