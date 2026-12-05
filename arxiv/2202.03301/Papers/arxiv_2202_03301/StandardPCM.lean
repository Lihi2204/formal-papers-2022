module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Chen, Weijun Fang, Yueqi Chen, Shu-Tao
   Xia, Fang-Wei Fu, Xiangyu Chen, "Some Results on the Improved Bound and Construction of
   Optimal $(r,\delta)$ LRCs", arXiv:2202.03301 (v1), https://arxiv.org/abs/2202.03301. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_03301.Defs
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Standard-Form Parity-Check Matrix for Disjoint `(r, δ)` MDS Repair Groups

This module formalizes the standard-form parity-check matrix `\eqref{pcm}` from Section II
(lines 174–189) of `arXiv:2202.03301v1` for an `(r, δ)` LRC with disjoint local repair groups.

## Main declarations

* `Papers.arxiv_2202_03301.standardPCM`, `Papers.arxiv_2202_03301.localCheckBlock`:
  block parity-check matrix with `ℓ` upper systematic locality blocks `(I_{δ-1} | Q_i)` and
  `u` lower rows `(0_{u × (δ-1)} | V_i)`.
* `Papers.arxiv_2202_03301.exists_standardPCM_of_hasDisjointMdsRepairGroups`: every linear code
  with disjoint `[r + δ - 1, r, δ]` MDS repair groups (`1 ≤ r`, `2 ≤ δ`) is permutation-equivalent
  to a code checked by a full-row-rank `standardPCM Q V` with all entries of each `Q i` nonzero.
* `Papers.arxiv_2202_03301.standardPCM_upper_mem_localParitySubcode`: each upper block of
  `standardPCM Q V` lies in the local parity subcode of its repair group.

## Source correspondence

* `main.tex`:
  * Section II, `\eqref{pcm}` (lines 174–189): `standardPCM`,
    `exists_standardPCM_of_hasDisjointMdsRepairGroups`.

## Formalization Notes

In line 188 prose, `main.tex` accidentally writes $\mathbf{V}_i \in \mathbb{F}_q^{u \times
(\delta-1)}$ instead of $\mathbb{F}_q^{u \times r}$, whereas `\eqref{pcm}` and line 356 have size
$u \times r$; `standardPCM` uses the exact `u × r` shape from `\eqref{pcm}`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2202_03301

/-! ### 1. Definition and Entry API for `standardPCM` -/

section StandardPCMDef

variable {F : Type*} [Field F]

/-- Standard-form parity-check matrix `\eqref{pcm}` with `ℓ` upper blocks `(I_{δ-1} | Q_i)` and
`u` lower rows `(0_{u × (δ-1)} | V_i)`. -/
def standardPCM {ℓ δ r u : ℕ} (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F) :
    Matrix ((Fin ℓ × Fin (δ - 1)) ⊕ Fin u) (Fin ℓ × (Fin (δ - 1) ⊕ Fin r)) F :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl (i, a), (i', Sum.inl a') => if i = i' ∧ a = a' then 1 else 0
    | Sum.inl (i, a), (i', Sum.inr b) => if i = i' then Q i a b else 0
    | Sum.inr _, (_, Sum.inl _) => 0
    | Sum.inr m, (i', Sum.inr b) => V i' m b

/-- Defining equation for `standardPCM`. -/
theorem standardPCM_def {ℓ δ r u : ℕ} (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F) :
    standardPCM Q V = Matrix.of fun row col ↦ match row, col with
      | Sum.inl (i, a), (i', Sum.inl a') => if i = i' ∧ a = a' then 1 else 0
      | Sum.inl (i, a), (i', Sum.inr b) => if i = i' then Q i a b else 0
      | Sum.inr _, (_, Sum.inl _) => 0
      | Sum.inr m, (i', Sum.inr b) => V i' m b := by
  unfold standardPCM
  rfl

@[simp, grind =]
theorem standardPCM_apply_inl_inl {ℓ δ r u : ℕ} (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F) (i i' : Fin ℓ) (a a' : Fin (δ - 1)) :
    standardPCM Q V (Sum.inl (i, a)) (i', Sum.inl a') = if i = i' ∧ a = a' then 1 else 0 := by
  unfold standardPCM
  rfl

@[simp, grind =]
theorem standardPCM_apply_inl_inr {ℓ δ r u : ℕ} (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F) (i i' : Fin ℓ) (a : Fin (δ - 1)) (b : Fin r) :
    standardPCM Q V (Sum.inl (i, a)) (i', Sum.inr b) = if i = i' then Q i a b else 0 := by
  unfold standardPCM
  rfl

@[simp, grind =]
theorem standardPCM_apply_inr_inl {ℓ δ r u : ℕ} (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F) (m : Fin u) (i' : Fin ℓ) (a' : Fin (δ - 1)) :
    standardPCM Q V (Sum.inr m) (i', Sum.inl a') = 0 := by
  unfold standardPCM
  rfl

@[simp, grind =]
theorem standardPCM_apply_inr_inr {ℓ δ r u : ℕ} (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
    (V : Fin ℓ → Matrix (Fin u) (Fin r) F) (m : Fin u) (i' : Fin ℓ) (b : Fin r) :
    standardPCM Q V (Sum.inr m) (i', Sum.inr b) = V i' m b := by
  unfold standardPCM
  rfl

/-- Local parity-check matrix `H_i = (I_{δ-1} | Q_i)` for the `i`-th repair block. -/
def localCheckBlock {δ r : ℕ} (Q : Matrix (Fin (δ - 1)) (Fin r) F) :
    Matrix (Fin (δ - 1)) (Fin (δ - 1) ⊕ Fin r) F :=
  Matrix.fromCols (1 : Matrix (Fin (δ - 1)) (Fin (δ - 1)) F) Q

/-- Defining equation for `localCheckBlock`. -/
theorem localCheckBlock_def {δ r : ℕ} (Q : Matrix (Fin (δ - 1)) (Fin r) F) :
    localCheckBlock Q = Matrix.fromCols (1 : Matrix (Fin (δ - 1)) (Fin (δ - 1)) F) Q := by
  unfold localCheckBlock
  rfl

@[simp, grind =]
theorem localCheckBlock_apply_inl {δ r : ℕ} (Q : Matrix (Fin (δ - 1)) (Fin r) F)
    (a a' : Fin (δ - 1)) :
    localCheckBlock Q a (Sum.inl a') = if a = a' then 1 else 0 := by
  unfold localCheckBlock
  simp [Matrix.fromCols_apply_inl, Matrix.one_apply]

@[simp, grind =]
theorem localCheckBlock_apply_inr {δ r : ℕ} (Q : Matrix (Fin (δ - 1)) (Fin r) F)
    (a : Fin (δ - 1)) (b : Fin r) :
    localCheckBlock Q a (Sum.inr b) = Q a b := by
  unfold localCheckBlock
  simp [Matrix.fromCols_apply_inr]

/-- The rows of `localCheckBlock Q` are linearly independent (`I_{δ-1}` appears on the left). -/
theorem linearIndependent_row_localCheckBlock {δ r : ℕ}
    (Q : Matrix (Fin (δ - 1)) (Fin r) F) :
    LinearIndependent F (localCheckBlock Q).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc a
  have h1 := congrFun hc (Sum.inl a)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
    localCheckBlock_apply_inl, mul_ite, mul_one, mul_zero, Pi.zero_apply] at h1
  simpa using h1

/-- Product check equation `standardPCM Q V *ᵥ x = 0` splits into local block checks
`localCheckBlock (Q i) *ᵥ (fun s ↦ x (i, s)) = 0` and global lower check
`∑ i, V i *ᵥ (fun b ↦ x (i, Sum.inr b)) = 0`. -/
theorem mulVec_standardPCM_eq_zero_iff {ℓ δ r u : ℕ}
    (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F) (V : Fin ℓ → Matrix (Fin u) (Fin r) F)
    (x : (Fin ℓ × (Fin (δ - 1) ⊕ Fin r)) → F) :
    standardPCM Q V *ᵥ x = 0 ↔
      (∀ i : Fin ℓ, localCheckBlock (Q i) *ᵥ (fun s ↦ x (i, s)) = 0) ∧
      (∑ i : Fin ℓ, V i *ᵥ (fun b ↦ x (i, Sum.inr b))) = 0 := by
  classical
  constructor
  · intro h
    refine ⟨fun i ↦ funext fun a ↦ ?_, funext fun m ↦ ?_⟩
    · have ha := congrFun h (Sum.inl (i, a))
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
        standardPCM_apply_inl_inl, standardPCM_apply_inl_inr, Pi.zero_apply] at ha ⊢
      have h1 : ∑ i' : Fin ℓ, (∑ a' : Fin (δ - 1),
          (if i = i' ∧ a = a' then 1 else 0) * x (i', Sum.inl a') +
          ∑ b : Fin r, (if i = i' then Q i a b else 0) * x (i', Sum.inr b)) =
          (∑ a' : Fin (δ - 1), (if a = a' then 1 else 0) * x (i, Sum.inl a')) +
          ∑ b : Fin r, Q i a b * x (i, Sum.inr b) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Ne.symm hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simpa [localCheckBlock_apply_inl, localCheckBlock_apply_inr] using h1.symm.trans ha
    · have hm := congrFun h (Sum.inr m)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
        standardPCM_apply_inr_inl, standardPCM_apply_inr_inr, zero_mul, Finset.sum_const_zero,
        zero_add, Pi.zero_apply, Finset.sum_apply] at hm ⊢
      exact hm
  · rintro ⟨hloc, hglob⟩
    ext row
    cases row with
    | inl ia =>
      rcases ia with ⟨i, a⟩
      have ha := congrFun (hloc i) a
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, localCheckBlock_apply_inl,
        localCheckBlock_apply_inr, Pi.zero_apply] at ha
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
        standardPCM_apply_inl_inl, standardPCM_apply_inl_inr, Pi.zero_apply]
      rw [Finset.sum_eq_single i]
      · simpa using ha
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    | inr m =>
      have hm := congrFun hglob m
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hm
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
        standardPCM_apply_inr_inl, standardPCM_apply_inr_inr, zero_mul, Finset.sum_const_zero,
        zero_add, Pi.zero_apply]
      exact hm

/-- On `localCheckBlock Q`, a vector `y : Fin (δ - 1) ⊕ Fin r → F` lies in `(localCheckBlock
Q).checkedBy` iff `y (Sum.inl a) = - ∑ b, Q a b * y (Sum.inr b)` for every `a`. -/
theorem mem_checkedBy_localCheckBlock_iff {δ r : ℕ} (Q : Matrix (Fin (δ - 1)) (Fin r) F)
    (y : Fin (δ - 1) ⊕ Fin r → F) :
    y ∈ (localCheckBlock Q).checkedBy ↔
      ∀ a : Fin (δ - 1), y (Sum.inl a) = -∑ b : Fin r, Q a b * y (Sum.inr b) := by
  rw [Matrix.mem_checkedBy_iff]
  constructor
  · intro h a
    have ha := congrFun h a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, localCheckBlock_apply_inl,
      localCheckBlock_apply_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at ha
    exact eq_neg_of_add_eq_zero_left ha
  · intro h
    ext a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, localCheckBlock_apply_inl,
      localCheckBlock_apply_inr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply, h a, neg_add_cancel]

/-- Every upper row `Sum.inl (i, a)` of `standardPCM Q V` belongs to `localParitySubcode` of the
`i`-th repair block. -/
theorem standardPCM_upper_mem_localParitySubcode {ℓ δ r u : ℕ}
    (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F) (V : Fin ℓ → Matrix (Fin u) (Fin r) F)
    (i : Fin ℓ) (a : Fin (δ - 1)) :
    (standardPCM Q V).row (Sum.inl (i, a)) ∈
      TauCeti.localParitySubcode (standardPCM Q V).checkedBy
        ({p : Fin ℓ × (Fin (δ - 1) ⊕ Fin r) | p.1 = i} : Set _) := by
  rw [TauCeti.mem_localParitySubcode]
  refine ⟨?_, ?_⟩
  · rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]
    exact Matrix.row_mem_generatedBy _ _
  · intro j hj
    rcases j with ⟨i', x⟩
    have hne : i ≠ i' := fun h ↦ hj (h.symm)
    cases x with
    | inl a' => simp [Matrix.row_apply, hne]
    | inr b => simp [Matrix.row_apply, hne]

end StandardPCMDef

/-! ### 2. Constructing `standardPCM` from Disjoint MDS Repair Groups -/

section ExistenceOfStandardPCM

/-- When `(localCheckBlock Q).checkedBy` is an MDS code (`2 ≤ δ`), every entry of `Q` is nonzero.
-/
theorem all_entries_ne_zero_of_isMDS_localCheckBlock {F : Type*} [Field F] [DecidableEq F]
    {δ r : ℕ} (hδ : 2 ≤ δ) (Q : Matrix (Fin (δ - 1)) (Fin r) F)
    (hmds : TauCeti.IsMDS (localCheckBlock Q).checkedBy) :
    ∀ (a : Fin (δ - 1)) (b : Fin r), Q a b ≠ 0 := by
  intro a b hzero
  let y : Fin (δ - 1) ⊕ Fin r → F := fun s ↦ match s with
    | Sum.inl a' => -Q a' b
    | Sum.inr b' => if b' = b then 1 else 0
  have hy_mem : y ∈ (localCheckBlock Q).checkedBy := by
    rw [mem_checkedBy_localCheckBlock_iff]
    intro a'
    simp [y, Finset.sum_ite_eq']
  have hy_ne : y ≠ 0 := by
    intro h0
    have := congrFun h0 (Sum.inr b)
    simp [y] at this
  have hnorm_le : hammingNorm y ≤ δ - 1 := by
    let S_sup : Finset (Fin (δ - 1) ⊕ Fin r) :=
      insert (Sum.inr b) ((Finset.univ.erase a).image Sum.inl)
    have hsub : Finset.univ.filter (fun s ↦ y s ≠ 0) ⊆ S_sup := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      cases s with
      | inl a' =>
        have ha' : a' ≠ a := fun h ↦ hs (by subst h; simp [y, hzero])
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨a', Finset.mem_erase.mpr ⟨ha', Finset.mem_univ _⟩, rfl⟩)
      | inr b' =>
        have hb' : b' = b := by
          by_contra hne
          exact hs (by simp [y, hne])
        subst hb'
        exact Finset.mem_insert_self _ _
    have hcard : S_sup.card ≤ δ - 1 := by
      have hnot : Sum.inr b ∉ (Finset.univ.erase a).image Sum.inl := by simp
      rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
      omega
    exact (Finset.card_le_card hsub).trans hcard
  have hd_eq : ((localCheckBlock Q).checkedBy : Set (Fin (δ - 1) ⊕ Fin r → F)).hammingMinDist =
      δ := by
    have heq := hmds.hammingMinDist_eq
    have hdim : Module.finrank F (localCheckBlock Q).checkedBy = r := by
      rw [Matrix.finrank_checkedBy, (linearIndependent_row_localCheckBlock Q).rank_matrix,
        Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hdim] at heq
    omega
  have hle := Set.hammingMinDist_le_hammingNorm (localCheckBlock Q).checkedBy.zero_mem hy_mem hy_ne
  omega

/-- **Existence of Standard-Form Parity-Check Matrix `\eqref{pcm}`**: every linear code `C` with
disjoint `(r, δ)` MDS repair groups (`1 ≤ r`, `2 ≤ δ`) is permutation-equivalent to a code checked
by a full-row-rank `standardPCM Q V` (`ℓ = n / (r + δ - 1)`, `u = n - k - ℓ * (δ - 1)`) in which
each `localCheckBlock (Q i)` checks an `[r + δ - 1, r, δ]` MDS code and every entry of `Q i` is
nonzero. -/
theorem exists_standardPCM_of_hasDisjointMdsRepairGroups {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] {C : TauCeti.LinearCode F ι} {r δ : ℕ} (hr : 1 ≤ r) (hδ : 2 ≤ δ)
    (hdisj : HasDisjointMdsRepairGroups C r δ) :
    let ℓ := Fintype.card ι / (r + δ - 1)
    let u := Fintype.card ι - Module.finrank F C - ℓ * (δ - 1)
    ℓ * (δ - 1) ≤ Fintype.card ι - Module.finrank F C ∧
    ∃ (e : (Fin ℓ × (Fin (δ - 1) ⊕ Fin r)) ≃ ι)
      (Q : Fin ℓ → Matrix (Fin (δ - 1)) (Fin r) F)
      (V : Fin ℓ → Matrix (Fin u) (Fin r) F),
      (∀ i a b, Q i a b ≠ 0) ∧
      (∀ i, TauCeti.IsMDS (localCheckBlock (Q i)).checkedBy ∧
        Module.finrank F (localCheckBlock (Q i)).checkedBy = r) ∧
      (TauCeti.reindex C e).IsParityCheckMatrix (standardPCM Q V) ∧
      LinearIndependent F (standardPCM Q V).row := by
  classical
  rw [hasDisjointMdsRepairGroups_iff] at hdisj
  rcases hdisj with ⟨ℓ₀, S, hcard, hpair, hcov, hmds⟩
  have hn_eq : Fintype.card ι = ℓ₀ * (r + δ - 1) := card_eq_mul_of_partition hcard hpair hcov
  have hℓ_eq : Fintype.card ι / (r + δ - 1) = ℓ₀ := by
    rw [hn_eq, Nat.mul_div_cancel _ (by omega)]
  dsimp only
  rw [hℓ_eq]
  have hblock_eqv : ∀ i : Fin ℓ₀, Nonempty ((Fin (δ - 1) ⊕ Fin r) ≃ ↥(S i : Set ι)) := by
    intro i
    exact ⟨Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_eq_nat_card,
        Nat.card_coe_set_eq, Set.ncard_coe_finset, hcard i]
      omega)⟩
  let eBlock : ∀ i : Fin ℓ₀, (Fin (δ - 1) ⊕ Fin r) ≃ ↥(S i : Set ι) :=
    fun i ↦ Classical.choice (hblock_eqv i)
  let blk : ι → Fin ℓ₀ := fun x ↦ Classical.choose (hcov x)
  have hblk_mem : ∀ x : ι, x ∈ S (blk x) := fun x ↦ Classical.choose_spec (hcov x)
  have hmem_eq_blk : ∀ {x : ι} {i : Fin ℓ₀}, x ∈ S i → i = blk x := by
    intro x i hxi
    by_contra hne
    exact Finset.disjoint_left.mp (hpair i (blk x) hne) hxi (hblk_mem x)
  let e : (Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r)) ≃ ι :=
    { toFun := fun p ↦ (eBlock p.1 p.2).1
      invFun := fun x ↦ (blk x, (eBlock (blk x)).symm ⟨x, hblk_mem x⟩)
      left_inv := fun ⟨i, s⟩ ↦ by
        have hmem : (eBlock i s).1 ∈ S i := (eBlock i s).2
        have hbi : blk (eBlock i s).1 = i := (hmem_eq_blk hmem).symm
        have hgen : ∀ (j : Fin ℓ₀) (hj : j = i) (hm : (eBlock i s).1 ∈ S j),
            (j, (eBlock j).symm ⟨(eBlock i s).1, hm⟩) = (i, s) := by
          intro j hj hm
          subst hj
          simp
        exact hgen _ hbi _
      right_inv := fun x ↦ by
        simp }
  let C' : TauCeti.LinearCode F (Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r)) := TauCeti.reindex C e
  let D : Fin ℓ₀ → TauCeti.LinearCode F (Fin (δ - 1) ⊕ Fin r) :=
    fun i ↦ TauCeti.reindex (TauCeti.puncture C (S i : Set ι)) (eBlock i)
  have hD_mds : ∀ i, TauCeti.IsMDS (D i) ∧ Module.finrank F (D i) = r := fun i ↦ by
    refine ⟨(TauCeti.isMDS_reindex_iff _ _).mpr (hmds i).1, ?_⟩
    have hpe := TauCeti.isPermutationEquivalent_reindex (TauCeti.puncture C (S i : Set ι))
      (eBlock i)
    rw [hpe.isMonomialEquivalent.finrank_eq]
    exact (hmds i).2
  have hD_dual_mds : ∀ i, TauCeti.IsMDS (D i).euclideanDual ∧
      Module.finrank F (D i).euclideanDual = δ - 1 := fun i ↦ by
    have hne_bot : D i ≠ ⊥ := (hD_mds i).1.ne_bot
    have hne_top : D i ≠ ⊤ := by
      intro htop
      have hdim := (hD_mds i).2
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin] at hdim
      omega
    have hdual_mds : TauCeti.IsMDS (D i).euclideanDual :=
      (TauCeti.isMDS_iff_isMDS_euclideanDual hne_bot hne_top).mp (hD_mds i).1
    have hsum := Submodule.finrank_add_finrank_euclideanDual (D i)
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, (hD_mds i).2] at hsum
    exact ⟨hdual_mds, by omega⟩
  let I₀ : Set (Fin (δ - 1) ⊕ Fin r) := Set.range Sum.inl
  have hI₀_card : I₀.ncard = δ - 1 := by
    rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hI₀_info : ∀ i, TauCeti.IsInformationSet (D i).euclideanDual I₀ := fun i ↦
    (TauCeti.isMDS_iff_forall_isInformationSet (hD_dual_mds i).1.ne_bot).mp
      (hD_dual_mds i).1 I₀ (hI₀_card.trans (hD_dual_mds i).2.symm)
  let g : Fin ℓ₀ → Fin (δ - 1) → (Fin (δ - 1) ⊕ Fin r → F) := fun i a ↦
    ((hI₀_info i).equiv.symm (Pi.single ⟨Sum.inl a, Set.mem_range_self a⟩ 1) :
      Fin (δ - 1) ⊕ Fin r → F)
  have hg_mem : ∀ i a, g i a ∈ (D i).euclideanDual :=
    fun i a ↦ ((hI₀_info i).equiv.symm _).2
  have hg_inl : ∀ i a a', g i a (Sum.inl a') = if a = a' then 1 else 0 := fun i a a' ↦ by
    have hev := (hI₀_info i).equiv_symm_apply
      (Pi.single ⟨Sum.inl a, Set.mem_range_self a⟩ (1 : F)) ⟨Sum.inl a', Set.mem_range_self a'⟩
    change g i a (Sum.inl a') =
      (Pi.single (⟨Sum.inl a, Set.mem_range_self a⟩ : I₀) (1 : F) : I₀ → F)
        ⟨Sum.inl a', Set.mem_range_self a'⟩ at hev
    rw [hev, Pi.single_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · have hne : (⟨Sum.inl a', Set.mem_range_self a'⟩ : I₀) ≠ ⟨Sum.inl a, Set.mem_range_self a⟩ :=
        fun h ↦ ha (Sum.inl_injective (congrArg Subtype.val h)).symm
      simp [ha, hne]
  let Q : Fin ℓ₀ → Matrix (Fin (δ - 1)) (Fin r) F := fun i a b ↦ g i a (Sum.inr b)
  have hlocal_row : ∀ i a, (localCheckBlock (Q i)).row a = g i a := fun i a ↦ by
    ext s
    cases s with
    | inl a' => simp [Matrix.row_apply, hg_inl i a a']
    | inr b =>
      rw [Matrix.row_apply, localCheckBlock_apply_inr]
  have hlocal_gen : ∀ i, (localCheckBlock (Q i)).generatedBy = (D i).euclideanDual := fun i ↦ by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.generatedBy_le_iff]
      intro a
      rw [hlocal_row i a]
      exact hg_mem i a
    · rw [Matrix.finrank_generatedBy, (linearIndependent_row_localCheckBlock (Q i)).rank_matrix,
        Fintype.card_fin, (hD_dual_mds i).2]
  have hlocal_checkedBy : ∀ i, (localCheckBlock (Q i)).checkedBy = D i := fun i ↦ by
    rw [Matrix.checkedBy_eq_euclideanDual_generatedBy, hlocal_gen i,
      Submodule.euclideanDual_euclideanDual]
  have hQ_nz : ∀ i a b, Q i a b ≠ 0 := fun i a b ↦ by
    apply all_entries_ne_zero_of_isMDS_localCheckBlock hδ (Q i)
    rw [hlocal_checkedBy i]
    exact (hD_mds i).1
  let hUpper : Fin ℓ₀ → Fin (δ - 1) → ((Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r)) → F) :=
    fun i a p ↦ if p.1 = i then g i a p.2 else 0
  have hhUpper_mem : ∀ i a, hUpper i a ∈ C'.euclideanDual := fun i a ↦ by
    rw [Submodule.mem_euclideanDual]
    intro c' hc'
    have hc_mem : (fun s ↦ c' (i, s)) ∈ D i := by
      rw [TauCeti.mem_reindex] at hc' ⊢
      rcases hc' with ⟨x, hxC, hxc'⟩
      refine ⟨(S i : Set ι).domRestrict x, TauCeti.mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩,
        fun s ↦ hxc' (i, s)⟩
    have hdot := (Submodule.mem_euclideanDual.mp (hg_mem i a)) (fun s ↦ c' (i, s)) hc_mem
    rw [dotProduct, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simpa [hUpper, dotProduct] using hdot
    · intro i' _ hi'
      simp [hUpper, hi']
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let W : TauCeti.LinearCode F (Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r)) :=
    Submodule.span F (Set.range (fun p : Fin ℓ₀ × Fin (δ - 1) ↦ hUpper p.1 p.2))
  have hW_le : W ≤ C'.euclideanDual := Submodule.span_le.mpr (by
    rintro _ ⟨⟨i, a⟩, rfl⟩
    exact hhUpper_mem i a)
  have hhUpper_li : LinearIndependent F (fun p : Fin ℓ₀ × Fin (δ - 1) ↦ hUpper p.1 p.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h1 := congrFun hc (p.1, Sum.inl p.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hUpper, Pi.zero_apply] at h1
    have h2 : ∑ q : Fin ℓ₀ × Fin (δ - 1),
        c q * (if p.1 = q.1 then g q.1 q.2 (Sum.inl p.2) else 0) = c p := by
      rw [Finset.sum_eq_single p]
      · simp [hg_inl]
      · intro q _ hqp
        by_cases hq1 : p.1 = q.1
        · have hq2 : q.2 ≠ p.2 := fun h ↦ hqp (Prod.ext hq1.symm h)
          simp [hq1, hg_inl, hq2]
        · simp [hq1]
      · intro hp
        exact absurd (Finset.mem_univ p) hp
    exact h2.symm.trans h1
  have hW_dim : Module.finrank F W = ℓ₀ * (δ - 1) := by
    change Module.finrank F (Submodule.span F _) = ℓ₀ * (δ - 1)
    rw [finrank_span_eq_card hhUpper_li, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hC'_dim : Module.finrank F C' = Module.finrank F C := by
    have hpe := TauCeti.isPermutationEquivalent_reindex C e
    exact hpe.isMonomialEquivalent.finrank_eq
  have hdual_dim : Module.finrank F C'.euclideanDual = Fintype.card ι - Module.finrank F C := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual C'
    rw [Fintype.card_congr e, hC'_dim] at hsum
    omega
  have hle_dual : ℓ₀ * (δ - 1) ≤ Fintype.card ι - Module.finrank F C := by
    rw [← hW_dim, ← hdual_dim]
    exact Submodule.finrank_mono hW_le
  refine ⟨hle_dual, ?_⟩
  let W' : Submodule F C'.euclideanDual := W.comap C'.euclideanDual.subtype
  have hW'_dim : Module.finrank F W' = ℓ₀ * (δ - 1) := by
    have heq : W'.map C'.euclideanDual.subtype = W := by
      rw [Submodule.map_comap_subtype, inf_of_le_right hW_le]
    rw [← heq, Submodule.finrank_map_subtype_eq] at hW_dim
    exact hW_dim
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl W'
  have hU_dim : Module.finrank F U = Fintype.card ι - Module.finrank F C - ℓ₀ * (δ - 1) := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq W' U
    rw [hWU.sup_eq_top, hWU.inf_eq_bot, finrank_top, finrank_bot, add_zero, hW'_dim,
      hdual_dim] at hsum
    omega
  let bU := (Module.finBasis F U).reindex (finCongr hU_dim)
  let w : Fin (Fintype.card ι - Module.finrank F C - ℓ₀ * (δ - 1)) →
      ((Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r)) → F) := fun m ↦ ((bU m : U) : C'.euclideanDual)
  let w' : Fin (Fintype.card ι - Module.finrank F C - ℓ₀ * (δ - 1)) →
      ((Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r)) → F) :=
    fun m ↦ w m - ∑ i : Fin ℓ₀, ∑ a : Fin (δ - 1), w m (i, Sum.inl a) • hUpper i a
  have hw'_mem : ∀ m, w' m ∈ C'.euclideanDual := fun m ↦ by
    apply Submodule.sub_mem _ (bU m : U).1.2
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (hhUpper_mem i a)
  have hw'_inl : ∀ m i a, w' m (i, Sum.inl a) = 0 := fun m i a ↦ by
    simp only [w', Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hUpper]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · simp [hg_inl]
      · intro a' _ ha'
        simp [hg_inl, ha']
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    · intro i' _ hi'
      simp [hi'.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  let V : Fin ℓ₀ → Matrix (Fin (Fintype.card ι - Module.finrank F C - ℓ₀ * (δ - 1))) (Fin r) F :=
    fun i m b ↦ w' m (i, Sum.inr b)
  have hPCM_row_inl : ∀ i a, (standardPCM Q V).row (Sum.inl (i, a)) = hUpper i a := fun i a ↦ by
    ext p
    rcases p with ⟨i', s⟩
    cases s with
    | inl a' =>
      by_cases hi : i' = i
      · subst hi; simp [Matrix.row_apply, hUpper, hg_inl]
      · have hi' : i ≠ i' := fun h ↦ hi h.symm
        simp [Matrix.row_apply, hUpper, hi, hi']
    | inr b =>
      by_cases hi : i' = i
      · subst hi
        simp only [Matrix.row_apply, standardPCM_apply_inl_inr, ↓reduceIte, hUpper]
        rfl
      · have hi' : i ≠ i' := fun h ↦ hi h.symm
        simp [Matrix.row_apply, hUpper, hi, hi']
  have hPCM_row_inr : ∀ m, (standardPCM Q V).row (Sum.inr m) = w' m := fun m ↦ by
    ext p
    rcases p with ⟨i', s⟩
    cases s with
    | inl a' => simp [Matrix.row_apply, hw'_inl m i' a']
    | inr b =>
      rw [Matrix.row_apply, standardPCM_apply_inr_inr]
  have hPCM_li : LinearIndependent F (standardPCM Q V).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc₁ : ∀ i a, c (Sum.inl (i, a)) = 0 := fun i a ↦ by
      have h1 := congrFun hc (i, Sum.inl a)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        Fintype.sum_prod_type, hPCM_row_inl, hPCM_row_inr, hw'_inl, mul_zero,
        Finset.sum_const_zero, add_zero, Pi.zero_apply] at h1
      have h2 : ∑ i' : Fin ℓ₀, ∑ a' : Fin (δ - 1),
          c (Sum.inl (i', a')) * hUpper i' a' (i, Sum.inl a) = c (Sum.inl (i, a)) := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single a]
          · simp [hUpper, hg_inl]
          · intro a' _ ha'
            simp [hUpper, hg_inl, ha']
          · intro ha
            exact absurd (Finset.mem_univ a) ha
        · intro i' _ hi'
          simp [hUpper, hi'.symm]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      exact h2.symm.trans h1
    have hsum_w' : ∑ m, c (Sum.inr m) • w' m = 0 := by
      ext p
      have h1 := congrFun hc p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        hPCM_row_inl, hPCM_row_inr, hc₁, zero_mul,
        Finset.sum_const_zero, zero_add, Pi.zero_apply] at h1 ⊢
      exact h1
    let zU : C'.euclideanDual := ∑ m, c (Sum.inr m) • (bU m : U).1
    have hzU_mem_U : zU ∈ U := Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (bU m).2
    have hzU_mem_W : zU ∈ W' := by
      change (zU : Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r) → F) ∈ W
      have hdiff : (zU : Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r) → F) =
          ∑ m, c (Sum.inr m) • (∑ i : Fin ℓ₀, ∑ a : Fin (δ - 1),
            w m (i, Sum.inl a) • hUpper i a) := by
        have hsub : (zU : Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r) → F) - ∑ m, c (Sum.inr m) • w' m =
            ∑ m, c (Sum.inr m) • (∑ i : Fin ℓ₀, ∑ a : Fin (δ - 1),
              w m (i, Sum.inl a) • hUpper i a) := by
          have h1 : (zU : Fin ℓ₀ × (Fin (δ - 1) ⊕ Fin r) → F) = ∑ m, c (Sum.inr m) • w m := by
            simp [zU, w, SetLike.val_smul]
          rw [h1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← smul_sub]
          congr 1
          simp [w']
        rwa [hsum_w', sub_zero] at hsub
      rw [hdiff]
      exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun a _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, a), rfl⟩))
    have hzU0 : zU = 0 := hWU.disjoint.le_bot ⟨hzU_mem_W, hzU_mem_U⟩
    have hc₂ : ∀ m, c (Sum.inr m) = 0 := by
      have hlin := bU.linearIndependent
      rw [Fintype.linearIndependent_iff] at hlin
      apply hlin (fun m ↦ c (Sum.inr m))
      exact Subtype.ext (by simpa [zU, SetLike.val_smul] using hzU0)
    intro r_idx
    rcases r_idx with ⟨i, a⟩ | m
    · exact hc₁ i a
    · exact hc₂ m
  have hPCM_gen : (standardPCM Q V).generatedBy = C'.euclideanDual := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Matrix.generatedBy_le_iff]
      rintro (⟨i, a⟩ | m)
      · rw [hPCM_row_inl]; exact hhUpper_mem i a
      · rw [hPCM_row_inr]; exact hw'_mem m
    · rw [Matrix.finrank_generatedBy, hPCM_li.rank_matrix, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hdual_dim]
      omega
  have hPCM_pc : C'.IsParityCheckMatrix (standardPCM Q V) := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      TauCeti.LinearCode.isGeneratorMatrix_def]
    exact hPCM_gen
  refine ⟨e, Q, V, hQ_nz, fun i ↦ ?_, hPCM_pc, hPCM_li⟩
  rw [hlocal_checkedBy i]
  exact hD_mds i

end ExistenceOfStandardPCM

end Papers.arxiv_2202_03301
