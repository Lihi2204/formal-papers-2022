module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Morozov, Nikolai Zamarashkin,
   Eugene Tyrtyshnikov, "On the algorithm of best approximation by low rank matrices in the
   Chebyshev norm", arXiv:2201.12301, https://arxiv.org/abs/2201.12301. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12301.CharacteristicSets
public import Papers.arxiv_2201_12301.ChebyshevHaar
public import Papers.arxiv_2201_12301.Defs
public import Papers.arxiv_2201_12301.Equidistant
public import Papers.arxiv_2201_12301.Optimality

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Combinatorial Solution Formula, Residual Sign Alternation, and Generalized Remez Algorithm

Formalizes Section 4 of `arXiv:2201.12301` (`main.tex`, lines 739–950) under standard Lean axioms:
- Sec. 4.1: `submatrixAugDet`, `submatrixDeletedDetSum`,
  `submatrixRatio`, `exists_submatrixRatio_eq_chebApproxError`,
  `chebApproxError_eq_sSup_submatrixRatio_ne_zero`, `chebApproxError_eq_sSup_submatrixRatio`,
  `solution_formula`.
- Sec. 4.2: `residual_alternating_signs`.
- Sec. 4.3: `remezNextSubset`, `remezNextSubset_strict_mono`,
  `generalizedRemez`, `generalized_remez`.
- Erratum & non-vacuity: `errata_remez_proof_eps_gt_delta1`,
  `remezMatrix_intended_domain_nonvacuous`.

## Formalization Notes
* Theorem 11 (`main.tex:752–776`) omits `LinearIndependent ℝ V.col` (used implicitly in its proof
  via Theorem 5 / Lemma 1) and `r + 1 ≤ Fintype.card m`, made explicit in `solution_formula` and
  `chebApproxError_eq_sSup_submatrixRatio`.
* Lemma 3 (`main.tex:787–905`) writes `n + 1` instead of `r + 1`,
  on `(r + 1) × r` matrices with `deletedRowDet V j ≠ 0` and `a ∉ approxSubspace V`.
* Theorem 12 (`main.tex:941`) falsely claims `ε ≤ δ₁`
  (`errata_remez_proof_eps_gt_delta1`: `δ = 1 < δ₁ = 5`, `ε = 9`) via Haar uniqueness on `I_t`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2201_12301

section SolutionFormula

variable {m n : Type*}

private lemma chebApproxError_eq_subsetChebError_of_surj [Fintype n] {ι p : Type*} [Fintype ι]
    [Fintype p] (V : Matrix m n ℝ) (a : m → ℝ) (V' : Matrix ι p ℝ) (a' : ι → ℝ) (J : Finset m)
    (f : ι → m) (e : p ≃ n) (hf : ∀ i, f i ∈ J) (hsurj : ∀ j ∈ J, ∃ i, f i = j)
    (hV' : ∀ i j, V' i j = V (f i) (e j)) (ha' : ∀ i, a' i = a (f i)) :
    chebApproxError V' a' = subsetChebError V a J := by
  rw [subsetChebError_def, chebApproxError_eq_sInf, chebApproxError_eq_sInf]
  have hnorm (u : n → ℝ) : ‖a' - V' *ᵥ (u ∘ e)‖ = ‖subVec a J - subMatrix V J *ᵥ u‖ := by
    have hpt (i : ι) :
        (a' - V' *ᵥ (u ∘ e)) i = (subVec a J - subMatrix V J *ᵥ u) ⟨f i, hf i⟩ := by
      rw [Pi.sub_apply, Pi.sub_apply, subVec_apply, subMatrix_mulVec, ha' i]
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
      simp_rw [hV' i]; rw [Equiv.sum_comp e fun l ↦ V (f i) l * u l]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦
        hpt i ▸ norm_le_pi_norm (subVec a J - subMatrix V J *ᵥ u) _)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun ⟨j, hj⟩ ↦ ?_)
    obtain ⟨i, rfl⟩ := hsurj j hj; exact hpt i ▸ norm_le_pi_norm (a' - V' *ᵥ (u ∘ e)) i
  congr 1; ext x; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨w, rfl⟩; exact ⟨w ∘ e.symm, by
      have hw : (w ∘ e.symm) ∘ e = w := by ext i; simp
      simpa only [hw] using (hnorm (w ∘ e.symm)).symm⟩
  · rintro ⟨u, rfl⟩; exact ⟨u ∘ e, hnorm u⟩

private lemma subsetChebError_image_val [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (J' : Finset m) (K₀ : Finset J') [DecidableEq m] :
    subsetChebError V a (K₀.image Subtype.val) =
      subsetChebError (subMatrix V J') (subVec a J') K₀ := by
  rw [subsetChebError_def (subMatrix V J') (subVec a J') K₀]
  exact (chebApproxError_eq_subsetChebError_of_surj V a (subMatrix (subMatrix V J') K₀)
    (subVec (subVec a J') K₀) (K₀.image Subtype.val) (fun k : K₀ ↦ k.1.1) (Equiv.refl n)
    (fun k ↦ Finset.mem_image_of_mem _ k.2)
    (fun _ hj ↦ let ⟨y, hy, hyj⟩ := Finset.mem_image.mp hj; ⟨⟨y, hy⟩, hyj⟩)
    (fun _ _ ↦ by simp [subMatrix_apply]) (fun _ ↦ by simp [subVec_apply])).symm

private lemma chebApproxError_submatrix_eq_subsetChebError [Fintype n] [DecidableEq m]
    {k r : ℕ} (V : Matrix m n ℝ) (a : m → ℝ) (row : Fin k ↪ m) (e : Fin r ≃ n) :
    chebApproxError (V.submatrix row e) (a ∘ row) = subsetChebError V a (Finset.univ.image row) :=
  chebApproxError_eq_subsetChebError_of_surj V a (V.submatrix row e) (a ∘ row)
    (Finset.univ.image row) row e (fun i ↦ Finset.mem_image_of_mem row (Finset.mem_univ i))
    (fun _ hj ↦ let ⟨i, _, hij⟩ := Finset.mem_image.mp hj; ⟨i, hij⟩) (fun _ _ ↦ rfl) (fun _ ↦ rfl)

/-- Absolute value `|\det [V(row)  a(row)]|` of the `(r + 1) × (r + 1)` augmented submatrix. -/
@[nolint defsWithUnderscore]
noncomputable def submatrixAugDet [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : ℝ :=
  |(augMatrix (V.submatrix row (Fintype.equivFin n).symm) (a ∘ row)).det|

/-- Definitional expansion of `submatrixAugDet`. -/
theorem submatrixAugDet_def [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : submatrixAugDet V a row =
      |(augMatrix (V.submatrix row (Fintype.equivFin n).symm) (a ∘ row)).det| := by rfl

/-- Sum `∑ k, |\det (V(row)_{\setminus k})|` of absolute values of `r × r` minors. -/
@[nolint defsWithUnderscore]
noncomputable def submatrixDeletedDetSum [Fintype n] (V : Matrix m n ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : ℝ :=
  ∑ k : Fin (Fintype.card n + 1), |deletedRowDet (V.submatrix row (Fintype.equivFin n).symm) k|

/-- Definitional expansion of `submatrixDeletedDetSum`. -/
theorem submatrixDeletedDetSum_def [Fintype n] (V : Matrix m n ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : submatrixDeletedDetSum V row =
      ∑ k : Fin (Fintype.card n + 1),
        |deletedRowDet (V.submatrix row (Fintype.equivFin n).symm) k| := by rfl

/-- Ratio `submatrixAugDet / submatrixDeletedDetSum`. -/
@[nolint defsWithUnderscore]
noncomputable def submatrixRatio [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : ℝ :=
  submatrixAugDet V a row / submatrixDeletedDetSum V row

/-- Definitional expansion of `submatrixRatio`. -/
theorem submatrixRatio_def [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) :
    submatrixRatio V a row = submatrixAugDet V a row / submatrixDeletedDetSum V row := by rfl

theorem submatrixRatio_nonneg [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : 0 ≤ submatrixRatio V a row := by
  rw [submatrixRatio_def, submatrixAugDet_def, submatrixDeletedDetSum_def]
  exact div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem submatrixAugDet_eq_zero_of_submatrixDeletedDetSum_eq_zero [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) {row : Fin (Fintype.card n + 1) ↪ m}
    (hsum : submatrixDeletedDetSum V row = 0) : submatrixAugDet V a row = 0 := by
  rw [submatrixDeletedDetSum_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum
  rw [submatrixAugDet_def, det_augMatrix_eq_zero_of_forall_deletedRowDet_eq_zero _ _
    fun k ↦ abs_eq_zero.mp (hsum k (Finset.mem_univ k)), abs_zero]

private lemma ratio_le_chebApproxError_equiv [Fintype m] [Fintype n] {r : ℕ}
    (V : Matrix m n ℝ) (a : m → ℝ) (row : Fin (r + 1) ↪ m) (e : Fin r ≃ n) :
    |(augMatrix (V.submatrix row e) (a ∘ row)).det| /
        ∑ k : Fin (r + 1), |deletedRowDet (V.submatrix row e) k| ≤ chebApproxError V a := by
  classical
  by_cases hD : ∃ k : Fin (r + 1), deletedRowDet (V.submatrix row e) k ≠ 0
  · rw [← chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero _ _ hD,
      chebApproxError_submatrix_eq_subsetChebError]
    exact subsetChebError_le_chebApproxError V a _
  · push Not at hD; rw [det_augMatrix_eq_zero_of_forall_deletedRowDet_eq_zero _ _ hD, abs_zero,
      zero_div]; exact chebApproxError_nonneg V a

theorem submatrixRatio_le_chebApproxError [Fintype m] [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    (row : Fin (Fintype.card n + 1) ↪ m) : submatrixRatio V a row ≤ chebApproxError V a := by
  rw [submatrixRatio_def, submatrixAugDet_def, submatrixDeletedDetSum_def]
  exact ratio_le_chebApproxError_equiv V a row (Fintype.equivFin n).symm

private lemma deletedRowDet_submatrix_insert_ne_zero [DecidableEq m] (V : Matrix m n ℝ)
    {r : ℕ} (colE : Fin r ≃ n) {B : Finset m} (hB_card : B.card = r)
    (hB_ind : LinearIndepOn ℝ V.row (B : Set m)) {jStar : m} (hjStar : jStar ∉ B) :
    ∃ row : Fin (r + 1) ↪ m, Finset.univ.image row = insert jStar B ∧
        deletedRowDet (V.submatrix row colE) (Fin.last r) ≠ 0 := by
  let e : Fin r ≃ B := Fintype.equivOfCardEq (by simp [hB_card])
  let f : Fin (r + 1) → m := Fin.lastCases jStar fun k ↦ (e k).1
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · rfl
    · exact absurd ((by simpa [f] using hxy : jStar = (e _).1) ▸ (e _).2) hjStar
    · exact absurd ((by simpa [f] using hxy : (e _).1 = jStar) ▸ (e _).2) hjStar
    · exact congrArg Fin.castSucc (e.injective (Subtype.ext (by simpa [f] using hxy)))
  let row : Fin (r + 1) ↪ m := ⟨f, hf_inj⟩
  have himg : Finset.univ.image row = insert jStar B := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]; constructor
    · rintro ⟨i, rfl⟩; induction i using Fin.lastCases with
      | last => exact Or.inl (by simp [row, f]) | cast k => exact Or.inr (by simp [row, f])
    · rintro (rfl | hxB)
      exacts [⟨Fin.last r, by simp [row, f]⟩, ⟨(e.symm ⟨x, hxB⟩).castSucc, by simp [row, f]⟩]
  let M : Matrix (Fin r) (Fin r) ℝ := deletedRowMatrix (V.submatrix row colE) (Fin.last r)
  have hM_row_ind : LinearIndependent ℝ M.row := by
    rw [show M.row = fun k ↦ (LinearEquiv.piCongrLeft' ℝ (fun _ ↦ ℝ) colE.symm) (V.row (e k).1)
      from by ext k j; simp [M, row, f, deletedRowMatrix_apply, Matrix.submatrix_apply,
        Fin.succAbove_last]]
    exact (hB_ind.linearIndependent.comp e e.injective).map' _ (LinearEquiv.ker _)
  exact ⟨row, himg, by simpa [M, deletedRowDet_def, ← isUnit_iff_ne_zero,
    ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit] using hM_row_ind⟩

private lemma exists_finset_row_basis [Finite m] (V : Matrix m n ℝ) {S T : Finset m}
    (hST : S ⊆ T) (hS : LinearIndepOn ℝ V.row (S : Set m)) :
    ∃ B : Finset m, S ⊆ B ∧ B ⊆ T ∧ LinearIndepOn ℝ V.row (B : Set m) ∧
      Submodule.span ℝ (Set.range fun k : B ↦ V.row k.1) =
        Submodule.span ℝ (Set.range fun k : T ↦ V.row k.1) ∧
      B.card = Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : T ↦ V.row k.1)) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  obtain ⟨b, hbT, hSb, hspan_sub, hb_ind⟩ :=
    exists_linearIndepOn_extension hS (Finset.coe_subset.mpr hST)
  let B : Finset m := b.toFinset
  have hB_eq : (B : Set m) = b := Set.coe_toFinset b
  have hB_ind : LinearIndepOn ℝ V.row (B : Set m) := hB_eq ▸ hb_ind
  have hB_span : Submodule.span ℝ (Set.range fun k : B ↦ V.row k.1) =
      Submodule.span ℝ (Set.range fun k : T ↦ V.row k.1) :=
    le_antisymm (Submodule.span_mono fun _ ⟨k, hk⟩ ↦ hk ▸ ⟨⟨k.1, hbT (hB_eq ▸ k.2)⟩, rfl⟩)
      (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ by
        have hk' := hspan_sub ⟨k.1, k.2, rfl⟩; rwa [← hB_eq, Set.image_eq_range] at hk')
  have hB_card := finrank_span_eq_card hB_ind.linearIndependent
  have hspan_coe : Submodule.span ℝ (Set.range fun k : (B : Set m) ↦ V.row k.1) =
      Submodule.span ℝ (Set.range fun k : T ↦ V.row k.1) := hB_span
  rw [hspan_coe, show Fintype.card (B : Set m) = B.card from Fintype.card_coe B] at hB_card
  exact ⟨B, fun x hx ↦ Set.mem_toFinset.mpr (hSb hx), fun x hx ↦ hbT (hB_eq ▸ hx),
    hB_ind, hB_span, hB_card.symm⟩

private lemma caratheodory_row_span_support [Fintype m] [Fintype n] (V : Matrix m n ℝ)
    (a : m → ℝ) {J' : Finset m} (hJ' : IsCharacteristicSet V a J')
    (hpos : 0 < chebApproxError V a) :
    J'.card ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range fun k : J' ↦ V.row k.1)) + 1 ∧
      ¬ LinearIndependent ℝ fun k : J' ↦ V.row k.1 := by
  classical
  have hJ'_eq : subsetChebError V a J' = chebApproxError V a := (isCharacteristicSet_iff.mp hJ').1
  have : Nonempty J' := Finset.Nonempty.to_subtype (Finset.nonempty_iff_ne_empty.mpr fun h ↦ by
    rw [h, subsetChebError_empty] at hJ'_eq; linarith)
  let uJ' := bestCoeff (subMatrix V J') (subVec a J')
  let E' := extremalResidualSet (subMatrix V J') (subVec a J') uJ'
  let E_row : Submodule ℝ (n → ℝ) := Submodule.span ℝ (Set.range fun k : J' ↦ V.row k.1)
  let zVecE (k : J') : E_row :=
    (subVec a J' k - (subMatrix V J' *ᵥ uJ') k) • ⟨V.row k.1, Submodule.subset_span ⟨k, rfl⟩⟩
  obtain ⟨δ₀, hδ₀_nonneg, ⟨k₀, hk₀E, hk₀_pos⟩, hδ₀_sum⟩ :=
    (remez_criterion (subMatrix V J') (subVec a J') uJ').mp
      (bestCoeff_isBestCoeff (subMatrix V J') (subVec a J'))
  let S : ℝ := ∑ k ∈ E', δ₀ k
  have hS_pos : 0 < S := Finset.sum_pos' hδ₀_nonneg ⟨k₀, hk₀E, hk₀_pos⟩
  have hsum0 : ∑ k ∈ E', (δ₀ k / S) • zVecE k = (0 : E_row) := by
    ext j; have h0 := hδ₀_sum j
    simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial, subMatrix_apply] at h0
    simp only [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply,
      zVecE, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
    rw [show (∑ k ∈ E', (δ₀ k / S) * ((subVec a J' k - (subMatrix V J' *ᵥ uJ') k) * V k.1 j)) =
      S⁻¹ * ∑ k ∈ E', δ₀ k * (subVec a J' k - (subMatrix V J' *ᵥ uJ') k) * V k.1 j from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring, h0, mul_zero]
  have h0_mem : (0 : E_row) ∈ convexHull ℝ (zVecE '' (E' : Set J')) :=
    hsum0 ▸ (convex_convexHull ℝ (zVecE '' (E' : Set J'))).sum_mem
      (fun k hk ↦ div_nonneg (hδ₀_nonneg k hk) hS_pos.le)
      (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
      fun k hk ↦ subset_convexHull ℝ _ ⟨k, hk, rfl⟩
  obtain ⟨ι, (_ : Fintype ι), z, w, hz_range, haff, hw_pos, hw_sum, hsum_z⟩ :=
    eq_pos_convex_span_of_mem_convexHull h0_mem
  choose idx hidx using fun i ↦ hz_range ⟨i, rfl⟩
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦
    haff.injective (by rw [← (hidx i₁).2, ← (hidx i₂).2, h])
  let T₀ : Finset J' := Finset.univ.image idx
  have hT₀_sub : T₀ ⊆ E' := Finset.image_subset_iff.mpr fun i _ ↦ (hidx i).1
  have hι_ne : Nonempty ι := by_contra fun h ↦ by
    have : IsEmpty ι := not_nonempty_iff.mp h; simp [Finset.sum_empty] at hw_sum
  have hT₀_card_le : T₀.card ≤ Module.finrank ℝ E_row + 1 := by
    rw [Finset.card_image_of_injective Finset.univ hidx_inj, Finset.card_univ]
    exact haff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  let δ : J' → ℝ := fun k ↦ ∑ i : ι, if idx i = k then w i else 0
  have hδ_eq (i : ι) : δ (idx i) = w i := by simp [δ, hidx_inj.eq_iff]
  have hδ_pos : ∀ k ∈ T₀, 0 < δ k := fun k hk ↦ by
    obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hk; exact (hδ_eq i₀).symm ▸ hw_pos i₀
  have hδ_sum (j : n) : ∑ k ∈ T₀, (δ k : ℝ) *
      star (subVec a J' k - (subMatrix V J' *ᵥ uJ') k) * subMatrix V J' k j = 0 := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ hidx_inj h, Finset.sum_congr rfl fun i _ ↦ show
      (δ (idx i) : ℝ) * star (subVec a J' (idx i) - (subMatrix V J' *ᵥ uJ') (idx i)) *
        subMatrix V J' (idx i) j = w i * (z i).1 j from by
      rw [hδ_eq i, ← (hidx i).2]; simp [zVecE, subMatrix_apply, mul_assoc]]
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrFun (congrArg Subtype.val hsum_z) j
  have hT₀_err := (subsetChebError_eq_of_remez_on_subset hT₀_sub (fun k hk ↦ (hδ_pos k hk).le)
    ⟨idx hι_ne.some, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hδ_pos _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩ hδ_sum).2
  have hT_eq : T₀.image Subtype.val = J' := by_contra fun hne ↦
    ((isCharacteristicSet_iff.mp hJ').2 _ (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.image_subset_iff.mpr fun k _ ↦ k.2, hne⟩)).ne
      (by rw [subsetChebError_image_val, hT₀_err, ← subsetChebError_def, hJ'_eq])
  have hT₀_univ : T₀ = Finset.univ := Finset.eq_univ_iff_forall.mpr fun k ↦
    let ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (hT_eq.symm ▸ k.2 : k.1 ∈ T₀.image Subtype.val)
    Subtype.ext hy_eq ▸ hy
  refine ⟨show J'.card ≤ Module.finrank ℝ E_row + 1 from
      hT_eq ▸ Finset.card_image_le.trans hT₀_card_le,
    Fintype.not_linearIndependent_iff.mpr
      ⟨fun k ↦ δ k * (a k.1 - (V *ᵥ uJ') k.1), ?_, ‹Nonempty J'›.some, ?_⟩⟩
  · ext j; have heq := hT₀_univ ▸ hδ_sum j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, subVec_apply,
      subMatrix_mulVec, subMatrix_apply, mul_assoc] using heq
  · have hk_ext := mem_extremalResidualSet_iff.mp
      (hT₀_sub (hT₀_univ ▸ Finset.mem_univ ‹Nonempty J'›.some))
    rw [subVec_apply, subMatrix_mulVec, (bestCoeff_isBestCoeff (subMatrix V J')
      (subVec a J')).norm_sub_mulVec_eq, ← subsetChebError_def, hJ'_eq] at hk_ext
    exact mul_ne_zero (hδ_pos _ (hT₀_univ ▸ Finset.mem_univ ‹Nonempty J'›.some)).ne'
      (norm_ne_zero_iff.mp (hk_ext ▸ hpos.ne'))

private lemma exists_submatrix_eq_chebApproxError_gen [Fintype m] [Fintype n]
    {V : Matrix m n ℝ} (hV : LinearIndependent ℝ V.col) {r : ℕ} (hr : Fintype.card n = r)
    (colE : Fin r ≃ n) (hle : r + 1 ≤ Fintype.card m) (a : m → ℝ) :
    ∃ row : Fin (r + 1) ↪ m,
      (∃ k : Fin (r + 1), deletedRowDet (V.submatrix row colE) k ≠ 0) ∧
        chebApproxError V a = |(augMatrix (V.submatrix row colE) (a ∘ row)).det| /
          ∑ k : Fin (r + 1), |deletedRowDet (V.submatrix row colE) k| := by
  classical
  have huniv_span : Submodule.span ℝ (Set.range fun k : (Finset.univ : Finset m) ↦ V.row k.1) =
      Submodule.span ℝ (Set.range V.row) := by congr 1; ext v; simp
  have hfin_row : Module.finrank ℝ (Submodule.span ℝ (Set.range V.row)) = r := by
    rw [← Matrix.rank_eq_finrank_span_row V]
    exact ((Matrix.rank_eq_card_iff_mulVec_injective V).mpr
      (Matrix.mulVec_injective_iff.mpr hV)).trans hr
  have hempty_ind : LinearIndepOn ℝ V.row ((∅ : Finset m) : Set m) := by simp
  by_cases ha : a ∈ approxSubspace V
  · obtain ⟨B, _, _, hB_ind, _, hB_card⟩ :=
      exists_finset_row_basis V (Finset.empty_subset Finset.univ) hempty_ind
    rw [huniv_span, hfin_row] at hB_card
    obtain ⟨jStar, hjStar⟩ := Finset.card_pos.mp (show 0 < (Finset.univ \ B).card by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hB_card]; omega)
    obtain ⟨row, _, hD⟩ :=
      deletedRowDet_submatrix_insert_ne_zero V colE hB_card hB_ind (Finset.mem_sdiff.mp hjStar).2
    exact ⟨row, ⟨Fin.last r, hD⟩, le_antisymm ((chebApproxError_eq_zero_iff V a).mpr ha ▸
      div_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (ratio_le_chebApproxError_equiv V a row colE)⟩
  · have hpos : 0 < chebApproxError V a := lt_of_le_of_ne (chebApproxError_nonneg V a)
      fun h ↦ ha ((chebApproxError_eq_zero_iff V a).mp h.symm)
    obtain ⟨J', hJ', _⟩ := exists_characteristicSet_real hV a
    obtain ⟨hJ'_card_le, hnot_ind⟩ := caratheodory_row_span_support V a hJ' hpos
    obtain ⟨B₀, _, hB₀_sub, hB₀_ind, hB₀_span, hB₀_card⟩ :=
      exists_finset_row_basis V (Finset.empty_subset J') hempty_ind
    obtain ⟨jStar, hjStar_eq⟩ := Finset.card_eq_one.mp (by
      have : B₀.card < J'.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hB₀_sub, fun h ↦ hnot_ind (h ▸ hB₀_ind).linearIndependent⟩)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB₀_sub]; omega : (J' \ B₀).card = 1)
    obtain ⟨hjStar_J', hjStar_nB₀⟩ :=
      Finset.mem_sdiff.mp (hjStar_eq ▸ Finset.mem_singleton_self jStar)
    obtain ⟨B, hB₀B, _, hB_ind, _, hB_card⟩ :=
      exists_finset_row_basis V (Finset.subset_univ B₀) hB₀_ind
    rw [huniv_span, hfin_row] at hB_card
    have hsub_set : Set.range (fun k : B₀ ↦ V.row k.1) ⊆ V.row '' ((B : Set m) \ {jStar}) :=
      Set.range_subset_iff.mpr fun k ↦ ⟨k.1, ⟨hB₀B k.2, fun heq ↦ hjStar_nB₀ (heq ▸ k.2)⟩, rfl⟩
    have hjStar_nB : jStar ∉ B := fun hjB ↦
      ((linearIndepOn_insert (fun h : jStar ∈ (B : Set m) \ {jStar} ↦ h.2 rfl)).mp
        ((Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hjB)).symm ▸ hB_ind)).2
        (Submodule.span_mono hsub_set
          (hB₀_span.symm ▸ Submodule.subset_span ⟨⟨jStar, hjStar_J'⟩, rfl⟩))
    obtain ⟨row, himg, hD⟩ :=
      deletedRowDet_submatrix_insert_ne_zero V colE hB_card hB_ind hjStar_nB
    have hK_err : subsetChebError V a (Finset.univ.image row) = chebApproxError V a :=
      le_antisymm (subsetChebError_le_chebApproxError V a _)
        ((isCharacteristicSet_iff.mp hJ').1.symm.trans_le (subsetChebError_mono V a (by
          rw [himg]; refine Finset.Subset.trans ?_ (Finset.insert_subset_insert _ hB₀B)
          rw [← Finset.singleton_union, ← hjStar_eq, Finset.sdiff_union_of_subset hB₀_sub])))
    exact ⟨row, ⟨Fin.last r, hD⟩, by
      rw [← chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero _ _ ⟨_, hD⟩,
        chebApproxError_submatrix_eq_subsetChebError, hK_err]⟩

private lemma eq_sSup_of_mem_le (S : Set ℝ) {v : ℝ} (hv : v ∈ S) (hle : ∀ x ∈ S, x ≤ v) :
    v = sSup S :=
  le_antisymm (le_csSup ⟨v, hle⟩ hv) (csSup_le ⟨v, hv⟩ hle)

/-- Existence of an `(r + 1) × (r + 1)` submatrix attaining `chebApproxError V a`, under ONLY
linear independence of columns `V.col` and `Fintype.card n + 1 ≤ Fintype.card m`. -/
theorem exists_submatrixRatio_eq_chebApproxError [Fintype m] [Fintype n]
    {V : Matrix m n ℝ} (hV : LinearIndependent ℝ V.col)
    (hle : Fintype.card n + 1 ≤ Fintype.card m) (a : m → ℝ) :
    ∃ row : Fin (Fintype.card n + 1) ↪ m,
      submatrixDeletedDetSum V row ≠ 0 ∧ chebApproxError V a = submatrixRatio V a row := by
  obtain ⟨row, ⟨k₀, hk₀⟩, hratio⟩ :=
    exists_submatrix_eq_chebApproxError_gen hV rfl (Fintype.equivFin n).symm hle a
  exact ⟨row, by rw [submatrixDeletedDetSum_def]; exact (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _)
    ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr hk₀⟩).ne',
    by rw [submatrixRatio_def, submatrixAugDet_def, submatrixDeletedDetSum_def]; exact hratio⟩

theorem chebApproxError_eq_sSup_submatrixRatio_ne_zero [Fintype m] [Fintype n]
    {V : Matrix m n ℝ} (hV : LinearIndependent ℝ V.col)
    (hle : Fintype.card n + 1 ≤ Fintype.card m) (a : m → ℝ) :
    chebApproxError V a =
      sSup {submatrixRatio V a row |
        (row : Fin (Fintype.card n + 1) ↪ m) (_ : submatrixDeletedDetSum V row ≠ 0)} := by
  obtain ⟨row₀, hsum₀, hratio₀⟩ := exists_submatrixRatio_eq_chebApproxError hV hle a
  exact eq_sSup_of_mem_le _ ⟨row₀, hsum₀, hratio₀.symm⟩
    (by rintro _ ⟨row, _, rfl⟩; exact submatrixRatio_le_chebApproxError V a row)

/-- Combinatorial solution formula (Theorem 11, `arXiv:2201.12301`, Sec. 4.1). -/
theorem chebApproxError_eq_sSup_submatrixRatio [Fintype m] [Fintype n]
    {V : Matrix m n ℝ} (hV : LinearIndependent ℝ V.col)
    (hle : Fintype.card n + 1 ≤ Fintype.card m) (a : m → ℝ) :
    chebApproxError V a = sSup {submatrixRatio V a row | row : Fin (Fintype.card n + 1) ↪ m} := by
  obtain ⟨row₀, _, hratio₀⟩ := exists_submatrixRatio_eq_chebApproxError hV hle a
  exact eq_sSup_of_mem_le _ ⟨row₀, hratio₀.symm⟩
    (by rintro _ ⟨row, rfl⟩; exact submatrixRatio_le_chebApproxError V a row)

/-- Specialization of Theorem 11 to `Fin r`-indexed matrices. -/
theorem solution_formula [Fintype m] {r : ℕ} {V : Matrix m (Fin r) ℝ}
    (hV : LinearIndependent ℝ V.col) (hle : r + 1 ≤ Fintype.card m) (a : m → ℝ) :
    chebApproxError V a =
      sSup {|(augMatrix (V.submatrix row id) (a ∘ row)).det| /
          ∑ k : Fin (r + 1), |deletedRowDet (V.submatrix row id) k| |
        row : Fin (r + 1) ↪ m} := by
  obtain ⟨row₀, _, hratio₀⟩ :=
    exists_submatrix_eq_chebApproxError_gen hV (Fintype.card_fin r) (Equiv.refl (Fin r)) hle a
  exact eq_sSup_of_mem_le _ ⟨row₀, hratio₀.symm⟩
    (by rintro _ ⟨row, rfl⟩; exact ratio_le_chebApproxError_equiv V a row (Equiv.refl (Fin r)))

end SolutionFormula

section ResidualAlternatingSigns

/-- Analogue of Chebyshev alternance (Lemma 3, `arXiv:2201.12301`,
Sec. 4.2, lines 787–905). -/
theorem residual_alternating_signs {r : ℕ} (V : Matrix (Fin (r + 1)) (Fin r) ℝ)
    (a : Fin (r + 1) → ℝ) (hD : ∀ j : Fin (r + 1), deletedRowDet V j ≠ 0) :
    let z : Fin r → ℝ := bestEquidistantSol V a
    let w : Fin (r + 1) → ℝ := a - V *ᵥ z
    let C : ℝ := (∑ ν : Fin (r + 1), (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν) /
      ∑ ν : Fin (r + 1), |deletedRowDet V ν|
    (∀ j : Fin (r + 1), w j * deletedRowDet V j = C * (-1 : ℝ) ^ (j : ℕ) * |deletedRowDet V j|) ∧
      (a ∉ approxSubspace V → C ≠ 0 ∧ ∀ j : Fin r,
        (w j.castSucc * deletedRowDet V j.castSucc) *
          (w j.succ * deletedRowDet V j.succ) < 0) := by
  intro z w C
  have hw_eq (j : Fin (r + 1)) :
      w j * deletedRowDet V j = C * (-1 : ℝ) ^ (j : ℕ) * |deletedRowDet V j| := by
    change (a j - (V *ᵥ bestEquidistantSol V a) j) * deletedRowDet V j = _
    rw [mul_deletedRowDet_sub_mulVec_bestEquidistantSol V a ⟨0, hD 0⟩ j]; dsimp [C]; ring
  refine ⟨hw_eq, fun ha ↦ ?_⟩
  have hC_ne : C ≠ 0 := div_ne_zero
    (sum_negOnePow_mul_deletedRowDet_ne_zero_of_not_mem ha ⟨0, hD 0⟩)
    (Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨0, Finset.mem_univ 0, abs_pos.mpr (hD 0)⟩).ne'
  refine ⟨hC_ne, fun j ↦ ?_⟩
  rw [hw_eq j.castSucc, hw_eq j.succ, Fin.val_castSucc, Fin.val_succ]
  have hpow : (-1 : ℝ) ^ (j : ℕ) * (-1 : ℝ) ^ ((j : ℕ) + 1) = -1 := by
    rw [pow_succ, ← mul_assoc, ← pow_two, ← pow_mul, mul_comm (j : ℕ) 2, pow_mul]; norm_num
  rw [show (C * (-1 : ℝ) ^ (j : ℕ) * |deletedRowDet V j.castSucc|) *
        (C * (-1 : ℝ) ^ ((j : ℕ) + 1) * |deletedRowDet V j.succ|) =
      -(C ^ 2 * |deletedRowDet V j.castSucc| * |deletedRowDet V j.succ|) by
    linear_combination (C ^ 2 * |deletedRowDet V j.castSucc| * |deletedRowDet V j.succ|) * hpow,
    neg_lt_zero]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hC_ne) (abs_pos.mpr (hD j.castSucc)))
    (abs_pos.mpr (hD j.succ))

end ResidualAlternatingSigns

section GeneralizedRemez

variable {m n : Type*}

/-- One exchange step of the generalized Remez algorithm (`arXiv:2201.12301`, Sec. 4.3). -/
@[nolint defsWithUnderscore]
noncomputable def remezNextSubset [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) (I : Finset m) : Finset m :=
  let _ : DecidableEq m := Classical.decEq m
  let u := bestCoeff (subMatrix V I) (subVec a I)
  have : Decidable (‖a - V *ᵥ u‖ ≤ subsetChebError V a I) := Classical.propDecidable _
  if ‖a - V *ᵥ u‖ ≤ subsetChebError V a I then I else if hI : I.Nonempty then
    let hm : (Finset.univ : Finset m).Nonempty := ⟨hI.choose, Finset.mem_univ _⟩
    let jStar := (Finset.univ.exists_max_image (fun j : m ↦ ‖a j - (V *ᵥ u) j‖) hm).choose
    ((I.image fun k ↦ insert jStar (I.erase k)).exists_max_image
      (subsetChebError V a) (hI.image _)).choose else I

/-- Definitional expansion of `remezNextSubset`. -/
theorem remezNextSubset_def [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) (I : Finset m) :
    remezNextSubset V a I =
      let _ : DecidableEq m := Classical.decEq m
      let u := bestCoeff (subMatrix V I) (subVec a I)
      have : Decidable (‖a - V *ᵥ u‖ ≤ subsetChebError V a I) := Classical.propDecidable _
      if ‖a - V *ᵥ u‖ ≤ subsetChebError V a I then I else if hI : I.Nonempty then
        let hm : (Finset.univ : Finset m).Nonempty := ⟨hI.choose, Finset.mem_univ _⟩
        let jStar := (Finset.univ.exists_max_image (fun j : m ↦ ‖a j - (V *ᵥ u) j‖) hm).choose
        ((I.image fun k ↦ insert jStar (I.erase k)).exists_max_image
          (subsetChebError V a) (hI.image _)).choose else I := by rfl

private lemma isChebyshevSystem_subMatrix {V : Matrix m n ℝ} (hV : IsChebyshevSystem V)
    (J : Finset m) : IsChebyshevSystem (subMatrix V J) :=
  isChebyshevSystem_iff.mpr fun row ↦ by
    rw [show (subMatrix V J).submatrix row id = V.submatrix
      (row.trans (Function.Embedding.subtype _)) id by ext i j; simp [subMatrix_apply]]
    exact isChebyshevSystem_iff.mp hV _

private lemma remezNextSubset_eq_self_of_le [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) (I : Finset m)
    (hle : ‖a - V *ᵥ bestCoeff (subMatrix V I) (subVec a I)‖ ≤ subsetChebError V a I) :
    remezNextSubset V a I = I := by
  rw [remezNextSubset_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hle h

private lemma jStar_notMem_and_gt [Fintype m] [Fintype n] (V : Matrix m n ℝ) (a : m → ℝ)
    {I : Finset m} (hIne : I.Nonempty)
    (hnot : ¬ (‖a - V *ᵥ bestCoeff (subMatrix V I) (subVec a I)‖ ≤ subsetChebError V a I)) :
    let u := bestCoeff (subMatrix V I) (subVec a I)
    let hm : (Finset.univ : Finset m).Nonempty := ⟨hIne.choose, Finset.mem_univ _⟩
    let jStar := (Finset.univ.exists_max_image (fun j : m ↦ ‖a j - (V *ᵥ u) j‖) hm).choose
    subsetChebError V a I < ‖a jStar - (V *ᵥ u) jStar‖ ∧ jStar ∉ I := by
  intro u hm jStar
  have hjStar_norm : ‖a jStar - (V *ᵥ u) jStar‖ = ‖a - V *ᵥ u‖ := le_antisymm
    (norm_le_pi_norm (a - V *ᵥ u) jStar) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      fun j ↦ (Finset.univ.exists_max_image (fun j : m ↦ ‖a j - (V *ᵥ u) j‖) hm).choose_spec.2
        j (Finset.mem_univ j))
  have hgt : subsetChebError V a I < ‖a jStar - (V *ᵥ u) jStar‖ := hjStar_norm ▸ lt_of_not_ge hnot
  refine ⟨hgt, fun hjI ↦ hgt.not_ge ?_⟩
  rw [show ‖a jStar - (V *ᵥ u) jStar‖ = ‖(subVec a I - subMatrix V I *ᵥ u) ⟨jStar, hjI⟩‖ by
    simp [subVec_apply, subMatrix_mulVec], subsetChebError_def, ← norm_sub_mulVec_bestCoeff]
  exact norm_le_pi_norm _ _

theorem remezNextSubset_card [Fintype m] [Fintype n] (V : Matrix m n ℝ)
    (a : m → ℝ) {I : Finset m} (hI : I.card = Fintype.card n + 1) :
    (remezNextSubset V a I).card = Fintype.card n + 1 := by
  let _ : DecidableEq m := Classical.decEq m
  rw [remezNextSubset_def]; simp only []
  split_ifs with hstop hIne
  · exact hI
  · obtain ⟨_, hjStar_notMem⟩ := jStar_notMem_and_gt V a hIne hstop
    set u := bestCoeff (subMatrix V I) (subVec a I)
    let hm : (Finset.univ : Finset m).Nonempty := ⟨hIne.choose, Finset.mem_univ _⟩
    let jStar := (Finset.univ.exists_max_image (fun j : m ↦ ‖a j - (V *ᵥ u) j‖) hm).choose
    obtain ⟨k, hkI, hI'_eq⟩ := Finset.mem_image.mp
      (((I.image fun k ↦ insert jStar (I.erase k)).exists_max_image
        (subsetChebError V a) (hIne.image _)).choose_spec.1)
    rw [← hI'_eq, Finset.card_insert_of_notMem fun h ↦ hjStar_notMem (Finset.mem_of_mem_erase h),
      Finset.card_erase_of_mem hkI, hI, Nat.sub_add_cancel (Nat.succ_pos _)]
  · exact hI

/-- Strict monotonicity of `subsetChebError` under one exchange step (`arXiv:2201.12301`,
Sec. 4.3), proved without the invalid `ε ≤ δ₁` step of `main.tex:941` via Haar uniqueness. -/
theorem remezNextSubset_strict_mono [Fintype m] [Fintype n]
    {V : Matrix m n ℝ} (hV : IsChebyshevSystem V) (a : m → ℝ) {I : Finset m}
    (hI : I.card = Fintype.card n + 1)
    (hnot : ¬ (‖a - V *ᵥ bestCoeff (subMatrix V I) (subVec a I)‖ ≤ subsetChebError V a I)) :
    subsetChebError V a I < subsetChebError V a (remezNextSubset V a I) ∧
      (remezNextSubset V a I).card = Fintype.card n + 1 := by
  let _ : DecidableEq m := Classical.decEq m
  refine ⟨?_, remezNextSubset_card V a hI⟩
  have hIne : I.Nonempty := Finset.card_pos.mp (hI ▸ Nat.succ_pos _)
  rw [remezNextSubset_def]; simp only []
  split_ifs
  set u := bestCoeff (subMatrix V I) (subVec a I)
  let hm : (Finset.univ : Finset m).Nonempty := ⟨hIne.choose, Finset.mem_univ _⟩
  let jStar := (Finset.univ.exists_max_image (fun j : m ↦ ‖a j - (V *ᵥ u) j‖) hm).choose
  obtain ⟨hjStar_gt, hjStar_notMem⟩ := jStar_notMem_and_gt V a hIne hnot
  let J : Finset m := insert jStar I
  have hIJ : I ⊆ J := Finset.subset_insert jStar I
  have hJ_strict : subsetChebError V a I < subsetChebError V a J := by
    refine lt_of_le_of_ne (subsetChebError_mono V a hIJ) fun heq ↦ ?_
    let uJ := bestCoeff (subMatrix V J) (subVec a J)
    have hleJ : ‖subVec a I - subMatrix V I *ᵥ uJ‖ ≤ subsetChebError V a I :=
      le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg (subVec a J - subMatrix V J *ᵥ uJ))).mpr
        fun ⟨i, hi⟩ ↦ by
          rw [show (subVec a I - subMatrix V I *ᵥ uJ) ⟨i, hi⟩ =
              (subVec a J - subMatrix V J *ᵥ uJ) ⟨i, hIJ hi⟩ by simp [subVec_apply]]
          exact norm_le_pi_norm (subVec a J - subMatrix V J *ᵥ uJ) ⟨i, hIJ hi⟩)
        (by rw [heq, subsetChebError_def, ← norm_sub_mulVec_bestCoeff])
    have huJ_eq : uJ = u := (isChebyshevSystem_subMatrix hV I).unique_isBestCoeff
      (by rw [Fintype.card_coe, hI]; exact Nat.le_succ _) (subVec a I)
      (isBestCoeff_iff_norm_eq.mpr (le_antisymm (hleJ.trans (by rw [subsetChebError_def]))
        (chebApproxError_le_norm_sub _ _ _))) (bestCoeff_isBestCoeff (subMatrix V I) (subVec a I))
    have hjStar_le : ‖a jStar - (V *ᵥ u) jStar‖ ≤ subsetChebError V a I := by
      rw [← huJ_eq, show a jStar - (V *ᵥ uJ) jStar =
          (subVec a J - subMatrix V J *ᵥ uJ) ⟨jStar, Finset.mem_insert_self jStar I⟩ by
        simp [subVec_apply, subMatrix_mulVec]]
      exact (norm_le_pi_norm (subVec a J - subMatrix V J *ᵥ uJ) _).trans
        (by rw [norm_sub_mulVec_bestCoeff, ← subsetChebError_def, heq])
    exact hjStar_gt.not_ge hjStar_le
  obtain ⟨I₀, hI₀_char, hI₀_card⟩ := exists_characteristicSet_chebyshev_real
    (isChebyshevSystem_subMatrix hV J)
    (by rw [Fintype.card_coe, Finset.card_insert_of_notMem hjStar_notMem, hI]; omega)
    fun hmem ↦ by
      have : subsetChebError V a J = 0 := by
        rwa [subsetChebError_def, chebApproxError_eq_zero_iff]
      linarith [subsetChebError_nonneg V a I]
  let Ihat : Finset m := I₀.image Subtype.val
  have hIhat_sub : Ihat ⊆ J := Finset.image_subset_iff.mpr fun y _ ↦ y.2
  have hIhat_card : Ihat.card = Fintype.card n + 1 :=
    (Finset.card_image_of_injective _ Subtype.val_injective).trans hI₀_card
  have hIhat_err : subsetChebError V a Ihat = subsetChebError V a J := by
    rw [subsetChebError_image_val, (isCharacteristicSet_iff.mp hI₀_char).1, ← subsetChebError_def]
  have hjStar_Ihat : jStar ∈ Ihat := by_contra fun hj_not ↦ hJ_strict.ne (by
    have hsubI : Ihat ⊆ I := fun x hx ↦
      (Finset.mem_insert.mp (hIhat_sub hx)).elim (fun h ↦ absurd (h ▸ hx) hj_not) id
    rwa [Finset.eq_of_subset_of_card_le hsubI (by rw [hIhat_card, hI])] at hIhat_err)
  have hBI : Ihat.erase jStar ⊆ I := fun x hx ↦ (Finset.mem_insert.mp (hIhat_sub
    (Finset.mem_of_mem_erase hx))).elim (fun h ↦ absurd h (Finset.ne_of_mem_erase hx)) id
  obtain ⟨k, hk_sdiff⟩ := Finset.card_pos.mp (show 0 < (I \ Ihat.erase jStar).card by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBI, Finset.card_erase_of_mem hjStar_Ihat,
      hIhat_card, hI]; simp)
  have hB_erase : Ihat.erase jStar = I.erase k := Finset.eq_of_subset_of_card_le
    (fun x hx ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ (Finset.mem_sdiff.mp hk_sdiff).2 (heq ▸ hx), hBI hx⟩)
    (by rw [Finset.card_erase_of_mem (Finset.mem_sdiff.mp hk_sdiff).1,
      Finset.card_erase_of_mem hjStar_Ihat, hIhat_card, hI])
  exact (hJ_strict.trans_eq hIhat_err.symm).trans_le
    (((I.image fun k ↦ insert jStar (I.erase k)).exists_max_image (subsetChebError V a)
      (hIne.image _)).choose_spec.2 Ihat (Finset.mem_image.mpr ⟨k,
        (Finset.mem_sdiff.mp hk_sdiff).1, by rw [← hB_erase, Finset.insert_erase hjStar_Ihat]⟩))

/-- Generalized Remez algorithm (`arXiv:2201.12301`, Sec. 4.3): iterates `remezNextSubset` for at
most `Nat.choose (Fintype.card m) (Fintype.card n + 1)` steps. -/
@[nolint defsWithUnderscore]
noncomputable def generalizedRemez [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) (I₀ : Finset m) : Finset m × (n → ℝ) :=
  let Istar := (remezNextSubset V a)^[Nat.choose (Fintype.card m) (Fintype.card n + 1)] I₀
  (Istar, bestCoeff (subMatrix V Istar) (subVec a Istar))

/-- Definitional expansion of `generalizedRemez`. -/
theorem generalizedRemez_def [Fintype m] [Fintype n]
    (V : Matrix m n ℝ) (a : m → ℝ) (I₀ : Finset m) :
    generalizedRemez V a I₀ =
      let Istar := (remezNextSubset V a)^[Nat.choose (Fintype.card m) (Fintype.card n + 1)] I₀
      (Istar, bestCoeff (subMatrix V Istar) (subVec a Istar)) := by rfl

private lemma subsetChebError_eq_zero_of_card_le [Fintype m] [Fintype n] {V : Matrix m n ℝ}
    (hV : IsChebyshevSystem V) (hle : Fintype.card n ≤ Fintype.card m) (a : m → ℝ)
    {J'' : Finset m} (hJ''_le : J''.card ≤ Fintype.card n) : subsetChebError V a J'' = 0 := by
  classical
  obtain ⟨K, hJ''K, _, hK_card⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ J'')
    hJ''_le (by simpa only [Finset.card_univ] using hle)
  let e : n ≃ K := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hK_card.symm)
  let row : n ↪ m := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hM_mul : (V.submatrix row id) *ᵥ ((V.submatrix row id)⁻¹ *ᵥ (a ∘ row)) = a ∘ row := by
    simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr ((isChebyshevSystem_iff_det_ne_zero V).mp hV row))]
  rw [subsetChebError_def, chebApproxError_eq_zero_iff]
  refine mem_approxSubspace_iff.mpr ⟨(V.submatrix row id)⁻¹ *ᵥ (a ∘ row), funext fun ⟨j, hj⟩ ↦ ?_⟩
  rw [subMatrix_mulVec, subVec_apply]
  simpa [row, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using
    congrFun hM_mul (e.symm ⟨j, hJ''K hj⟩)

/-- Theorem 12 (`arXiv:2201.12301`, Sec. 4.3, lines 930–950). -/
theorem generalized_remez [Fintype m] [Fintype n]
    {V : Matrix m n ℝ} (hV : IsChebyshevSystem V) (a : m → ℝ) {I₀ : Finset m}
    (hI₀ : I₀.card = Fintype.card n + 1) :
    let res := generalizedRemez V a I₀
    res.1.card = Fintype.card n + 1 ∧
    res.2 = bestCoeff (subMatrix V res.1) (subVec a res.1) ∧
    IsBestCoeff V a res.2 ∧
    (a ∉ approxSubspace V → IsCharacteristicSet V a res.1) ∧
    ∃ t ≤ Nat.choose (Fintype.card m) (Fintype.card n + 1),
      (remezNextSubset V a)^[t] I₀ = res.1 ∧
        ‖a - V *ᵥ res.2‖ ≤ subsetChebError V a res.1 := by
  classical
  let C := Nat.choose (Fintype.card m) (Fintype.card n + 1)
  let seq : ℕ → Finset m := fun k ↦ (remezNextSubset V a)^[k] I₀
  have hseq_card (k : ℕ) : (seq k).card = Fintype.card n + 1 := Nat.rec hI₀ (fun _ ih ↦ by
    simpa only [seq, Function.iterate_succ_apply'] using remezNextSubset_card V a ih) k
  have hex_stop : ∃ t < C,
      ‖a - V *ᵥ bestCoeff (subMatrix V (seq t)) (subVec a (seq t))‖ ≤
        subsetChebError V a (seq t) := by
    by_contra hnone; push Not at hnone
    have hmono : ∀ ⦃i j : ℕ⦄, i < j → j ≤ C →
        subsetChebError V a (seq i) < subsetChebError V a (seq j) := fun i j hij hjC ↦ by
      have hstep (k : ℕ) (hk : k < C) :
          subsetChebError V a (seq k) < subsetChebError V a (seq (k + 1)) := by
        simpa only [seq, Function.iterate_succ_apply'] using
          (remezNextSubset_strict_mono hV a (hseq_card k) (not_le.mpr (hnone k hk))).1
      induction j with | zero => omega | succ j ih =>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hij'
        · exact hstep i hjC
        · exact (ih hij' (Nat.le_of_succ_le hjC)).trans (hstep j hjC)
    have hinj : Set.InjOn seq (Finset.range (C + 1)) := fun i hi j hj heq ↦ by
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with hij | rfl | hji
      exacts [absurd (congrArg (subsetChebError V a) heq) (hmono hij (Nat.lt_succ_iff.mp hj)).ne,
        rfl, absurd (congrArg (subsetChebError V a) heq) (hmono hji (Nat.lt_succ_iff.mp hi)).ne']
    have hcard_le := (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card (Finset.image_subset_iff.mpr fun k _ ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hseq_card k⟩)).trans
        (by rw [Finset.card_powersetCard, Finset.card_univ]))
    rw [Finset.card_range] at hcard_le; omega
  obtain ⟨t, htC, ht_stop⟩ := hex_stop
  have hconst (d : ℕ) : seq (t + d) = seq t := by
    induction d with | zero => rfl | succ d ih =>
      rw [← Nat.add_assoc, show seq (t + d + 1) = remezNextSubset V a (seq (t + d))
        from Function.iterate_succ_apply' _ _ _, ih, remezNextSubset_eq_self_of_le V a _ ht_stop]
  have hres1 : (generalizedRemez V a I₀).1 = seq t := by
    rw [generalizedRemez_def]; simpa [Nat.add_sub_cancel' htC.le] using hconst (C - t)
  have hres2 : (generalizedRemez V a I₀).2 = bestCoeff (subMatrix V (generalizedRemez V a I₀).1)
      (subVec a (generalizedRemez V a I₀).1) := by rw [generalizedRemez_def]
  have hstop_res : ‖a - V *ᵥ (generalizedRemez V a I₀).2‖ ≤
      subsetChebError V a (generalizedRemez V a I₀).1 := by rw [hres2, hres1]; exact ht_stop
  refine ⟨hres1 ▸ hseq_card t, hres2, isBestCoeff_iff_norm_eq.mpr
    (le_antisymm (hstop_res.trans (subsetChebError_le_chebApproxError V a _))
      (chebApproxError_le_norm_sub V a _)), fun ha ↦ isCharacteristicSet_iff.mpr
    ⟨le_antisymm (subsetChebError_le_chebApproxError V a _)
      ((chebApproxError_le_norm_sub V a _).trans hstop_res), fun J'' hJ'' ↦ by
      rw [subsetChebError_eq_zero_of_card_le hV
        (by have := I₀.card_le_univ; rw [hI₀] at this; omega) a
        (Nat.lt_succ_iff.mp ((Finset.card_lt_card hJ'').trans_eq (hres1 ▸ hseq_card t)))]
      exact lt_of_le_of_ne (chebApproxError_nonneg V a)
        fun h ↦ ha ((chebApproxError_eq_zero_iff V a).mp h.symm)⟩,
    t, htC.le, hres1.symm, hstop_res⟩

end GeneralizedRemez

section ErrataAndNonvacuity

private lemma chebApproxError_pair_const {i₀ i₁ : Fin 3} (hne : i₀ ≠ i₁) (a : Fin 3 → ℝ)
    (hle : a i₀ ≤ a i₁) :
    let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![1]]
    let I : Finset (Fin 3) := {i₀, i₁}
    subsetChebError V a I = (a i₁ - a i₀) / 2 ∧
      bestCoeff (subMatrix V I) (subVec a I) = ![((a i₀ + a i₁) / 2)] := by
  intro V I; let u₀ : Fin 1 → ℝ := ![((a i₀ + a i₁) / 2)]
  have hV1 (i : Fin 3) : V i 0 = 1 := by fin_cases i <;> rfl
  have hres (w : Fin 1 → ℝ) (k : Fin 3) (hk : k ∈ I) :
      (subVec a I - subMatrix V I *ᵥ w) ⟨k, hk⟩ = a k - w 0 := by
    rw [Pi.sub_apply, subVec_apply, subMatrix_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      hV1 k, one_mul]
  have hnorm : ‖subVec a I - subMatrix V I *ᵥ u₀‖ = (a i₁ - a i₀) / 2 := le_antisymm
    ((pi_norm_le_iff_of_nonneg (by linarith)).mpr fun ⟨i, hi⟩ ↦ by
      rw [hres u₀ i hi, Real.norm_eq_abs]; change |a i - (a i₀ + a i₁) / 2| ≤ (a i₁ - a i₀) / 2
      rcases Finset.mem_insert.mp hi with rfl | h <;>
        [rw [abs_le]; (rw [Finset.mem_singleton.mp h, abs_le])] <;> constructor <;> linarith)
    ((show ‖(subVec a I - subMatrix V I *ᵥ u₀) ⟨i₁, by simp [I]⟩‖ = (a i₁ - a i₀) / 2 by
      rw [hres u₀ i₁ (by simp [I]), Real.norm_eq_abs]; change |a i₁ - (a i₀ + a i₁) / 2| = _
      rw [abs_of_nonneg (by linarith)]; ring) ▸ norm_le_pi_norm _ _)
  have hbest : IsBestCoeff (subMatrix V I) (subVec a I) u₀ := isBestCoeff_iff.mpr fun w ↦ by
    let r := subVec a I - subMatrix V I *ᵥ w; rw [hnorm]
    linarith [neg_le_abs (a i₀ - w 0), le_abs_self (a i₁ - w 0),
      show |a i₀ - w 0| ≤ ‖r‖ from hres w i₀ (by simp [I]) ▸ norm_le_pi_norm r _,
      show |a i₁ - w 0| ≤ ‖r‖ from hres w i₁ (by simp [I]) ▸ norm_le_pi_norm r _]
  exact ⟨by rw [subsetChebError_def, ← hbest.norm_sub_mulVec_eq, hnorm],
    (bestCoeff_unique ((isChebyshevSystem_iff_det_ne_zero _).mpr fun row ↦ by
        rw [Matrix.det_unique]; simp [subMatrix_apply, hV1 (row 0).1])
      (by rw [Fintype.card_fin, Fintype.card_coe, Finset.card_pair hne]; omega)
      (subVec a I) hbest).symm⟩

/-- Counterexample to `ε ≤ δ₁` in the proof of Theorem 12
(`main.tex:941`). -/
theorem errata_remez_proof_eps_gt_delta1 :
    let V : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![1], ![1]]
    let a : Fin 3 → ℝ := ![0, 2, 10]
    let I : Finset (Fin 3) := {0, 1}
    let I' : Finset (Fin 3) := {0, 2}
    let u : Fin 1 → ℝ := bestCoeff (subMatrix V I) (subVec a I)
    IsChebyshevSystem V ∧ subsetChebError V a I = 1 ∧ u = ![1] ∧ ‖a 2 - (V *ᵥ u) 2‖ = 9 ∧
    (∀ j : Fin 3, ‖a j - (V *ᵥ u) j‖ ≤ ‖a 2 - (V *ᵥ u) 2‖) ∧ IsCharacteristicSet V a I' ∧
    subsetChebError V a I' = 5 ∧ subsetChebError V a I < subsetChebError V a I' ∧
    ¬ (‖a 2 - (V *ᵥ u) 2‖ ≤ subsetChebError V a I') := by
  intro V a I I' u
  have hV_one (i : Fin 3) : V i 0 = 1 := by fin_cases i <;> rfl
  have hV : IsChebyshevSystem V := (isChebyshevSystem_iff_det_ne_zero V).mpr fun row ↦ by
    rw [Matrix.det_unique]; simp [Matrix.submatrix_apply, hV_one (row 0)]
  have hI_pair := chebApproxError_pair_const (by decide : (0 : Fin 3) ≠ 1) a (by norm_num [a])
  have hI'_pair := chebApproxError_pair_const (by decide : (0 : Fin 3) ≠ 2) a (by norm_num [a])
  norm_num [a] at hI_pair hI'_pair
  have hu : u = ![1] := hI_pair.2.trans (by ext i; fin_cases i; norm_num)
  have hres (j : Fin 3) : a j - (V *ᵥ u) j = a j - 1 := by
    rw [hu, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hV_one j, one_mul]; rfl
  have hε : ‖a 2 - (V *ᵥ u) 2‖ = 9 := by rw [hres 2]; simp [a]; norm_num
  have hmax (j : Fin 3) : ‖a j - (V *ᵥ u) j‖ ≤ ‖a 2 - (V *ᵥ u) 2‖ := by
    rw [hε, hres j]; fin_cases j <;> simp [a] <;> norm_num
  have hcheb_eq : chebApproxError V a = 5 := le_antisymm
    ((chebApproxError_le_norm_sub V a ![5]).trans ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      fun j ↦ by rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hV_one j,
        one_mul]; fin_cases j <;> simp [a] <;> norm_num))
    (hI'_pair.1.symm.trans_le (subsetChebError_le_chebApproxError V a I'))
  have hchar : IsCharacteristicSet V a I' := isCharacteristicSet_iff.mpr
    ⟨hI'_pair.1.trans hcheb_eq.symm, fun J'' hJ'' ↦ by
      rw [subsetChebError_eq_zero_of_card_le hV (by decide) a (by
        have h1 := Finset.card_lt_card hJ''; have h2 : I'.card = 2 := by decide
        rw [Fintype.card_fin]; omega), hcheb_eq]; norm_num⟩
  exact ⟨hV, hI_pair.1, hu, hε, hmax, hchar, hI'_pair.1, by linarith, by linarith⟩

/-- Counterexample showing `LinearIndependent ℝ V.col` is necessary in Theorem 11
(`main.tex:752–763`): for `V = !![1, 0; 1, 0; 1, 0]` and `a = ![0, 1, 2]`, every submatrix ratio
vanishes while `chebApproxError V a = 1`. -/
theorem solution_formula_dependent_cols_counterexample :
    let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 0], ![1, 0]]
    let a : Fin 3 → ℝ := ![0, 1, 2]
    ¬ LinearIndependent ℝ V.col ∧
      Fintype.card (Fin 2) + 1 ≤ Fintype.card (Fin 3) ∧
      (∀ row : Fin (Fintype.card (Fin 2) + 1) ↪ Fin 3, submatrixRatio V a row = 0) ∧
      chebApproxError V a = 1 ∧
      chebApproxError V a ≠
        sSup {submatrixRatio V a row | row : Fin (Fintype.card (Fin 2) + 1) ↪ Fin 3} := by
  intro V a
  have hcol1 : V.col 1 = 0 := by ext i; fin_cases i <;> rfl
  have hnot_ind : ¬ LinearIndependent ℝ V.col := fun h ↦ h.ne_zero 1 hcol1
  have hV_col1 : ∀ i : Fin 3, V i 1 = 0 := fun i ↦ by fin_cases i <;> rfl
  have hV_col0 : ∀ i : Fin 3, V i 0 = 1 := fun i ↦ by fin_cases i <;> rfl
  have hratio : ∀ row : Fin (Fintype.card (Fin 2) + 1) ↪ Fin 3, submatrixRatio V a row = 0 :=
    fun row ↦ by
      rw [submatrixRatio_def, submatrixDeletedDetSum_def]
      have hsum0 : ∑ k : Fin (Fintype.card (Fin 2) + 1),
          |deletedRowDet (V.submatrix row (Fintype.equivFin (Fin 2)).symm) k| = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [deletedRowDet_def, deletedRowMatrix_def, Matrix.det_eq_zero_of_column_eq_zero
            (Fintype.equivFin (Fin 2) 1) fun i ↦ by
              rw [Matrix.submatrix_apply, Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
              exact hV_col1 _, abs_zero]
      rw [hsum0, div_zero]
  have hcheb : chebApproxError V a = 1 := by
    refine le_antisymm ((chebApproxError_le_norm_sub V a ![1, 0]).trans
      ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_)) ?_
    · rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV_col0 i, hV_col1 i]
      fin_cases i <;> norm_num [a]
    · rw [chebApproxError_eq_sInf]; refine le_csInf ⟨‖a - V *ᵥ 0‖, 0, rfl⟩ ?_; rintro _ ⟨w, rfl⟩
      have h0 := norm_le_pi_norm (a - V *ᵥ w) 0; have h2 := norm_le_pi_norm (a - V *ᵥ w) 2
      rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV_col0 0, hV_col1 0,
        Real.norm_eq_abs] at h0
      rw [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hV_col0 2, hV_col1 2,
        Real.norm_eq_abs] at h2
      have ha0 : a 0 = 0 := rfl; have ha2 : a 2 = 2 := rfl
      rw [ha0] at h0; rw [ha2] at h2
      linarith [neg_le_abs (0 - (1 * w 0 + 0 * w 1)), le_abs_self (2 - (1 * w 0 + 0 * w 1))]
  have hsup0 :
      sSup {submatrixRatio V a row | row : Fin (Fintype.card (Fin 2) + 1) ↪ Fin 3} = 0 := by
    have heq :
        {submatrixRatio V a row | row : Fin (Fintype.card (Fin 2) + 1) ↪ Fin 3} = {(0 : ℝ)} := by
      ext x; refine ⟨by rintro ⟨row, rfl⟩; exact hratio row, fun hx ↦ ?_⟩
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨Function.Embedding.refl _, hratio _⟩
    rw [heq, csSup_singleton]
  exact ⟨hnot_ind, by decide, hratio, hcheb, by rw [hcheb, hsup0]; norm_num⟩

/-- Joint non-vacuity of `solution_formula`, `residual_alternating_signs`, and `generalized_remez`
on a concrete nontrivial `3 × 2` Vandermonde Chebyshev system and non-range vector `a`. -/
theorem remezMatrix_intended_domain_nonvacuous :
    ∃ (V : Matrix (Fin 3) (Fin 2) ℝ) (a : Fin 3 → ℝ) (I₀ : Finset (Fin 3)),
      IsChebyshevSystem V ∧ LinearIndependent ℝ V.col ∧ a ∉ approxSubspace V ∧
      (∀ j : Fin 3, deletedRowDet V j ≠ 0) ∧ I₀.card = Fintype.card (Fin 2) + 1 ∧
      0 < chebApproxError V a ∧ chebApproxError V a = 2 ∧
      chebApproxError V a =
        sSup {|(augMatrix (V.submatrix row id) (a ∘ row)).det| /
            ∑ k : Fin 3, |deletedRowDet (V.submatrix row id) k| |
          row : Fin 3 ↪ Fin 3} ∧
      (∀ j : Fin 2,
        ((a - V *ᵥ bestEquidistantSol V a) j.castSucc * deletedRowDet V j.castSucc) *
          ((a - V *ᵥ bestEquidistantSol V a) j.succ * deletedRowDet V j.succ) < 0) ∧
      IsBestCoeff V a (generalizedRemez V a I₀).2 ∧
      IsCharacteristicSet V a (generalizedRemez V a I₀).1 := by
  let V : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1], ![1, 2]]
  let a : Fin 3 → ℝ := ![0, 4, 0]; let I₀ : Finset (Fin 3) := Finset.univ
  have hV : IsChebyshevSystem V := (isChebyshevSystem_iff_det_ne_zero V).mpr fun row ↦ by
    have h01 : ∀ x y : Fin 3, x ≠ y → (V.submatrix ![x, y] id).det ≠ 0 := fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;>
        first | exact absurd rfl hxy | (rw [Matrix.det_fin_two]; dsimp [V]; norm_num)
    rw [show V.submatrix row id = V.submatrix ![row 0, row 1] id by ext i j; fin_cases i <;> rfl]
    exact h01 (row 0) (row 1) (row.injective.ne (by decide))
  have hV_col : LinearIndependent ℝ V.col := hV.linearIndependent_col (by simp)
  have hDval (j : Fin 3) : deletedRowDet V j = ![1, 2, 1] j := by
    fin_cases j
    all_goals rw [deletedRowDet_def, deletedRowMatrix_def, Matrix.det_fin_two]
    all_goals dsimp [V, Fin.succAbove]; norm_num
  have hD (j : Fin 3) : deletedRowDet V j ≠ 0 := by rw [hDval j]; fin_cases j <;> norm_num
  have hX : ∑ ν : Fin 3, (-1 : ℝ) ^ (ν : ℕ) * a ν * deletedRowDet V ν = -8 := by
    rw [Fin.sum_univ_three]; simp [a, hDval 0, hDval 1, hDval 2]; norm_num
  have ha : a ∉ approxSubspace V := fun hmem ↦ by
    obtain ⟨u, hu⟩ := mem_approxSubspace_iff.mp hmem
    have hsum := sum_negOnePow_mulVec_deletedRowDet_eq_zero V u
    rw [hu, hX] at hsum; norm_num at hsum
  have hcheb : chebApproxError V a = 2 := by
    rw [chebApproxError_eq_abs_det_div_sum_of_exists_det_ne_zero V a ⟨0, hD 0⟩,
      det_augMatrix_eq, hX, Fin.sum_univ_three, hDval 0, hDval 1, hDval 2]; norm_num
  have hI₀ : I₀.card = Fintype.card (Fin 2) + 1 := by decide
  exact ⟨V, a, I₀, hV, hV_col, ha, hD, hI₀, by linarith, hcheb, solution_formula hV_col
    (by simp) a, ((residual_alternating_signs V a hD).2 ha).2,
    (generalized_remez hV a hI₀).2.2.1, (generalized_remez hV a hI₀).2.2.2.1 ha⟩

end ErrataAndNonvacuity

end Papers.arxiv_2201_12301
