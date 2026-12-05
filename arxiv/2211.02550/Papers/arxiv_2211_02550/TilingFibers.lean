module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Counting
   Permutations Where The Difference Between Entries Located $r$ Places Apart Can never be $s$
   (For any given positive integers $r$ and $s$)", arXiv:2211.02550,
   https://arxiv.org/abs/2211.02550. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02550.Defs
public import Papers.arxiv_2211_02550.TilingArcs

import Mathlib.Data.Fintype.Lattice

/-!
# Permutation-to-Tiling Fiber Machinery

This module provides the 1-based permutation bridge (`iccEquivFin`, `permNat`), size-preserving
partition matchings (`SizeMatching`, `card_sizeMatching`), arithmetic-progression orientation
classification (`abs_step_prog`), partition pushforwards (`imagePartition`), and the
reconstruction equivalence `permFromDataEquiv` from partition matchings and tile orientations.

All results in this module use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_02550

/-! ### 1-based permutation bridge and size-matching combinatorics -/

/-- Equivalence between 1-based indices `{1, ..., n}` and 0-based `Fin n`. -/
def iccEquivFin (n : ℕ) : Finset.Icc 1 n ≃ Fin n where
  toFun x := ⟨x.1 - 1, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  invFun i := ⟨i.1 + 1, Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩⟩
  left_inv x := Subtype.ext (by have hx := Finset.mem_Icc.mp x.2; dsimp; omega)
  right_inv i := Fin.ext (Nat.add_sub_cancel i.1 1)

@[simp]
theorem iccEquivFin_apply (n : ℕ) (x : Finset.Icc 1 n) :
    (iccEquivFin n x).1 = x.1 - 1 := by
  rfl

@[simp]
theorem iccEquivFin_symm_apply (n : ℕ) (i : Fin n) :
    ((iccEquivFin n).symm i).1 = i.1 + 1 := by
  rfl

/-- Extension of a permutation on `{1, ..., n}` to `ℕ` by fixing elements outside `{1, ..., n}`.
-/
def permNat (n : ℕ) (σ : Equiv.Perm (Finset.Icc 1 n)) (x : ℕ) : ℕ :=
  if hx : x ∈ Finset.Icc 1 n then (σ ⟨x, hx⟩).1 else x

theorem permNat_def (n : ℕ) (σ : Equiv.Perm (Finset.Icc 1 n)) (x : ℕ) :
    permNat n σ x = if hx : x ∈ Finset.Icc 1 n then (σ ⟨x, hx⟩).1 else x := by
  rfl

/-- Evaluation of `permNat n σ` on an element `x ∈ {1, ..., n}`. -/
theorem permNat_of_mem {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) : permNat n σ x = (σ ⟨x, hx⟩).1 := by
  simp only [permNat, hx, ↓reduceDIte]

/-- Evaluation of `permNat n σ` outside `{1, ..., n}`. -/
theorem permNat_of_notMem {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) {x : ℕ}
    (hx : x ∉ Finset.Icc 1 n) : permNat n σ x = x := by
  simp only [permNat, hx, ↓reduceDIte]

/-- `permNat n σ` maps `{1, ..., n}` into `{1, ..., n}`. -/
theorem permNat_mem {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) : permNat n σ x ∈ Finset.Icc 1 n := by
  simp only [permNat, hx, ↓reduceDIte]
  exact (σ ⟨x, hx⟩).2

/-- `permNat n σ` is injective on `{1, ..., n}`. -/
theorem permNat_injOn {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) :
    Set.InjOn (permNat n σ) (Finset.Icc 1 n : Set ℕ) := by
  intro x hx y hy heq
  rw [Finset.mem_coe] at hx hy
  simp only [permNat, hx, hy, ↓reduceDIte] at heq
  exact congrArg Subtype.val (σ.injective (Subtype.ext heq))

/-- Left-inverse property of `permNat n σ` on `{1, ..., n}`. -/
theorem permNat_symm_self {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) {x : ℕ}
    (hx : x ∈ Finset.Icc 1 n) : permNat n σ.symm (permNat n σ x) = x := by
  have hy : (σ ⟨x, hx⟩).1 ∈ Finset.Icc 1 n := (σ ⟨x, hx⟩).2
  simp only [permNat, hx, hy, ↓reduceDIte]
  exact congrArg Subtype.val (σ.symm_apply_apply ⟨x, hx⟩)

/-- Right-inverse property of `permNat n σ` on `{1, ..., n}`. -/
theorem permNat_self_symm {n : ℕ} (σ : Equiv.Perm (Finset.Icc 1 n)) {y : ℕ}
    (hy : y ∈ Finset.Icc 1 n) : permNat n σ (permNat n σ.symm y) = y := by
  have hx : (σ.symm ⟨y, hy⟩).1 ∈ Finset.Icc 1 n := (σ.symm ⟨y, hy⟩).2
  simp only [permNat, hx, hy, ↓reduceDIte]
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨y, hy⟩)

/-- Value of `permNat` on the conjugation of `π : Equiv.Perm (Fin n)` to `{1, ..., n}`. -/
theorem permNat_permCongr {n : ℕ} (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    permNat n (Equiv.permCongr (iccEquivFin n).symm π) (i + 1) = (π ⟨i, hi⟩).1 + 1 := by
  have hmem : i + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hi⟩
  simp only [permNat, hmem, ↓reduceDIte, Equiv.permCongr_apply]
  rfl

/-- A family of size-preserving bijections between the parts of two partitions `T` and `U` of
`{1, ..., n}`. -/
abbrev SizeMatching {n : ℕ} (T U : Finpartition (Finset.Icc 1 n)) : Type :=
  ∀ k : Finset.Icc 1 n,
    {I ∈ T.parts | I.card = k.1} ≃ {J ∈ U.parts | J.card = k.1}

private lemma card_equiv_of_card_eq {α β : Type*} [Fintype α] [Fintype β] [Fintype (α ≃ β)]
    {m : ℕ} (ha : Fintype.card α = m) (hb : Fintype.card β = m) :
    Fintype.card (α ≃ β) = m.factorial := by
  classical
  let e : (α ≃ β) ≃ Equiv.Perm α :=
    Equiv.equivCongr (Equiv.refl α) (Fintype.equivOfCardEq (ha.trans hb.symm)).symm
  rw [Fintype.card_congr e, Fintype.card_perm, ha]

private theorem card_filter_parts_eq_count {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) (k : ℕ) :
    (T.parts.filter (·.card = k)).card = (tilingPartition T).parts.count k := by
  rw [tilingPartition_parts, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map]
  simp only [Finset.card_def]
  congr 1
  exact Multiset.filter_congr fun x _ ↦ by simp [eq_comm]

/-- Number of size-preserving matchings between two partitions `T` and `U` sharing part-size
multiset `α`. -/
theorem card_sizeMatching {n : ℕ} {T U : Finpartition (Finset.Icc 1 n)} {α : Nat.Partition n}
    (hT : tilingPartition T = α) (hU : tilingPartition U = α) :
    Fintype.card (SizeMatching T U) = ∏ k ∈ Finset.Icc 1 n, (α.parts.count k).factorial := by
  classical
  rw [Fintype.card_pi]
  have hfac : ∀ k : Finset.Icc 1 n,
      Fintype.card ({I ∈ T.parts | I.card = k.1} ≃ {J ∈ U.parts | J.card = k.1}) =
        (α.parts.count k.1).factorial := fun k ↦ by
    refine card_equiv_of_card_eq ?_ ?_
    · rw [Fintype.card_coe, card_filter_parts_eq_count, hT]
    · rw [Fintype.card_coe, card_filter_parts_eq_count, hU]
  simp_rw [hfac]
  exact Finset.prod_coe_sort (Finset.Icc 1 n) (fun m ↦ (α.parts.count m).factorial)

private theorem matching_symm_apply {n : ℕ} {T U : Finpartition (Finset.Icc 1 n)}
    (m : SizeMatching T U) {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ Finset.Icc 1 n) (hc₂ : c₂ ∈ Finset.Icc 1 n)
    (hc : c₁ = c₂) {I : Finset ℕ} (hI : I ∈ T.parts) (hIc : I.card = c₂)
    {J : Finset ℕ} (hJ : J ∈ U.parts) (hJc : J.card = c₁)
    (heq : (m ⟨c₂, hc₂⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, hIc⟩⟩).1 = J) :
    ((m ⟨c₁, hc₁⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, hJc⟩⟩).1 = I := by
  subst hc
  have hJ_sub : (⟨J, Finset.mem_filter.mpr ⟨hJ, hJc⟩⟩ : {A ∈ U.parts | A.card = c₁}) =
      m ⟨c₁, hc₁⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, hIc⟩⟩ := Subtype.ext heq.symm
  rw [hJ_sub, Equiv.symm_apply_apply]

private theorem matching_apply_symm {n : ℕ} {T U : Finpartition (Finset.Icc 1 n)}
    (m : SizeMatching T U) {c₁ c₂ : ℕ} (hc₁ : c₁ ∈ Finset.Icc 1 n) (hc₂ : c₂ ∈ Finset.Icc 1 n)
    (hc : c₁ = c₂) {I : Finset ℕ} (hI : I ∈ T.parts) (hIc : I.card = c₁)
    {J : Finset ℕ} (hJ : J ∈ U.parts) (hJc : J.card = c₂)
    (heq : ((m ⟨c₂, hc₂⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, hJc⟩⟩).1 = I) :
    (m ⟨c₁, hc₁⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, hIc⟩⟩).1 = J := by
  subst hc
  have hI_sub : (⟨I, Finset.mem_filter.mpr ⟨hI, hIc⟩⟩ : {A ∈ T.parts | A.card = c₁}) =
      (m ⟨c₁, hc₁⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, hJc⟩⟩ := Subtype.ext heq.symm
  rw [hI_sub, Equiv.apply_symm_apply]

/-! ### Arithmetic progressions along connected-component tiles -/

private theorem directed_step_prog {k s : ℕ} {f : ℕ → ℕ}
    (hstep : ∀ j, j + 1 < k → f (j + 1) = f j + s) :
    ∀ j < k, f j = f 0 + j * s := by
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    rw [hstep j hj, ih (by omega)]
    ring

private theorem abs_step_const {k s : ℕ} (hs : 1 ≤ s) {f : ℕ → ℕ}
    (hinj : Set.InjOn f {j | j < k})
    (hstep : ∀ j, j + 1 < k → |(f (j + 1) : ℤ) - (f j : ℤ)| = (s : ℤ)) :
    ∀ j, j + 1 < k → (f (j + 1) : ℤ) - (f j : ℤ) = (f 1 : ℤ) - (f 0 : ℤ) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    have hprev := ih (by omega)
    have hcur := hstep (j + 1) hj
    rw [show j + 1 + 1 = j + 2 from rfl] at hcur
    have hbase := hstep 0 (by omega)
    simp only [Nat.zero_add] at hbase
    rcases abs_eq (by positivity : (0 : ℤ) ≤ s) |>.mp hbase with hb | hb <;>
      rcases abs_eq (by positivity : (0 : ℤ) ≤ s) |>.mp hcur with hc | hc
    · change (f (j + 2) : ℤ) - (f (j + 1) : ℤ) = (f 1 : ℤ) - (f 0 : ℤ)
      omega
    · exfalso
      have heq : f (j + 2) = f j := by omega
      exact absurd (hinj (by simp; omega) (by simp; omega) heq) (by omega)
    · exfalso
      have heq : f (j + 2) = f j := by omega
      exact absurd (hinj (by simp; omega) (by simp; omega) heq) (by omega)
    · change (f (j + 2) : ℤ) - (f (j + 1) : ℤ) = (f 1 : ℤ) - (f 0 : ℤ)
      omega

/-- An injective sequence of length `k ≥ 1` with constant consecutive absolute difference `s ≥ 1`
is either strictly increasing or strictly decreasing with step `s`. -/
theorem abs_step_prog {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) {f : ℕ → ℕ}
    (hinj : Set.InjOn f {j | j < k})
    (hstep : ∀ j, j + 1 < k → |(f (j + 1) : ℤ) - (f j : ℤ)| = (s : ℤ)) :
    (k = 1 ∨ (f 1 : ℤ) - (f 0 : ℤ) = (s : ℤ) → ∀ j < k, f j = f 0 + j * s) ∧
      (2 ≤ k → (f 1 : ℤ) - (f 0 : ℤ) = -(s : ℤ) →
        ∀ j < k, f j = f (k - 1) + (k - 1 - j) * s) := by
  constructor
  · intro hcase j hj
    rcases hcase with rfl | hup
    · have hj0 : j = 0 := by omega
      subst hj0; simp
    · have hconst := abs_step_const hs hinj hstep
      refine directed_step_prog (fun m hm ↦ ?_) j hj
      have := hconst m hm
      omega
  · intro hk2 hdn
    have hconst := abs_step_const hs hinj hstep
    have hsum : ∀ j < k, f j + j * s = f 0 := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstepj := hconst j hj
        have ihj := ih (by omega)
        have h1 : f (j + 1) + s = f j := by omega
        calc f (j + 1) + (j + 1) * s = (f (j + 1) + s) + j * s := by ring
        _ = f j + j * s := by rw [h1]
        _ = f 0 := ihj
    intro j hj
    have hk1 := hsum (k - 1) (by omega)
    have hj0 := hsum j hj
    have hsplit : (k - 1) * s = (k - 1 - j) * s + j * s := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    omega

/-! ### Pushing partitions forward and building permutations from matchings -/

/-- Image of a partition `T` of `{1, ..., n}` under a permutation `σ` of `{1, ..., n}`. -/
noncomputable def imagePartition {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Finset.Icc 1 n)) : Finpartition (Finset.Icc 1 n) :=
  Finpartition.ofExistsUnique (T.parts.image (Finset.image (permNat n σ)))
    (by
      intro J hJ
      rw [Finset.mem_image] at hJ
      rcases hJ with ⟨I, hI, rfl⟩
      intro y hy
      rw [Finset.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact permNat_mem σ (T.subset hI hx))
    (by
      intro y hy
      set x := permNat n σ.symm y
      have hx : x ∈ Finset.Icc 1 n := permNat_mem σ.symm hy
      obtain ⟨I, ⟨hI, hxI⟩, huniq⟩ := T.existsUnique_mem hx
      refine ⟨I.image (permNat n σ), ⟨Finset.mem_image_of_mem _ hI, ?_⟩, ?_⟩
      · exact Finset.mem_image.mpr ⟨x, hxI, permNat_self_symm σ hy⟩
      · intro J' ⟨hJ', hyJ'⟩
        rw [Finset.mem_image] at hJ'
        rcases hJ' with ⟨I', hI', rfl⟩
        rw [Finset.mem_image] at hyJ'
        rcases hyJ' with ⟨x', hx', hpx'⟩
        have hx'1 : x' ∈ Finset.Icc 1 n := T.subset hI' hx'
        have hx'_eq : x' = x := by
          dsimp [x]
          rw [← hpx', permNat_symm_self σ hx'1]
        rw [hx'_eq] at hx'
        rw [huniq I' ⟨hI', hx'⟩])
    (by
      intro hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨I, hI, hbot⟩
      rw [Finset.image_eq_empty] at hbot
      rw [hbot] at hI
      exact T.empty_notMem_parts hI)

/-- Parts of `imagePartition T σ` are the `permNat n σ`-images of the parts of `T`. -/
theorem imagePartition_parts {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Finset.Icc 1 n)) :
    (imagePartition T σ).parts = T.parts.image (Finset.image (permNat n σ)) :=
  Finpartition.ofExistsUnique_parts _ _ _ _

private theorem image_permNat_injOn {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Finset.Icc 1 n)) :
    Set.InjOn (Finset.image (permNat n σ)) (T.parts : Set (Finset ℕ)) := by
  intro I₁ hI₁ I₂ hI₂ heq
  rw [Finset.mem_coe] at hI₁ hI₂
  refine Finset.ext fun x ↦ ?_
  constructor
  · intro hx
    have hmem : permNat n σ x ∈ I₂.image (permNat n σ) := by
      rw [← heq]; exact Finset.mem_image_of_mem _ hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, heqy⟩
    rwa [permNat_injOn σ (T.subset hI₂ hy) (T.subset hI₁ hx) heqy] at hy
  · intro hx
    have hmem : permNat n σ x ∈ I₁.image (permNat n σ) := by
      rw [heq]; exact Finset.mem_image_of_mem _ hx
    rcases Finset.mem_image.mp hmem with ⟨y, hy, heqy⟩
    rwa [permNat_injOn σ (T.subset hI₁ hy) (T.subset hI₂ hx) heqy] at hy

/-- Pushing a partition forward by `σ` preserves its part-size multiset `tilingPartition`. -/
theorem imagePartition_tilingPartition {n : ℕ} (T : Finpartition (Finset.Icc 1 n))
    (σ : Equiv.Perm (Finset.Icc 1 n)) :
    tilingPartition (imagePartition T σ) = tilingPartition T := by
  ext1
  rw [tilingPartition_parts, tilingPartition_parts, imagePartition_parts,
    Finset.image_val_of_injOn (image_permNat_injOn T σ), Multiset.map_map]
  refine Multiset.map_congr rfl fun I hI ↦ ?_
  dsimp only [Function.comp_apply]
  exact Finset.card_image_of_injOn ((permNat_injOn σ).mono (T.subset hI))

/-- Step-index coordinates of an element `x` inside a step-`r` tile `I`. -/
theorem tile_index_of_mem {r : ℕ} (hr : 1 ≤ r) {I : Finset ℕ} (hI : IsStepRTile r I)
    {x : ℕ} (hx : x ∈ I) :
    (x - Finset.min' I (isStepRTile_nonempty hI)) / r < I.card ∧
      x = Finset.min' I (isStepRTile_nonempty hI) +
        ((x - Finset.min' I (isStepRTile_nonempty hI)) / r) * r := by
  rcases (mem_isStepRTile_iff hr hI).mp hx with ⟨j, hj, rfl⟩
  have hdiv : (Finset.min' I (isStepRTile_nonempty hI) + j * r -
      Finset.min' I (isStepRTile_nonempty hI)) / r = j := by
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr]
  rw [hdiv]
  exact ⟨hj, rfl⟩

/-- Every part of a partition of `{1, ..., n}` has cardinality in `{1, ..., n}`. -/
theorem partCardMem {n : ℕ} (T : Finpartition (Finset.Icc 1 n)) {I : Finset ℕ}
    (hI : I ∈ T.parts) : I.card ∈ Finset.Icc 1 n := by
  refine Finset.mem_Icc.mpr ⟨(T.nonempty_of_mem_parts hI).card_pos, ?_⟩
  have := Finset.card_le_card (T.subset hI)
  simpa [Nat.card_Icc] using this

private noncomputable def permFromDataFun {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)
    (x : Finset.Icc 1 n) : Finset.Icc 1 n :=
  let I := T.1.part x.1
  have hI : I ∈ T.1.parts := T.1.part_mem.mpr x.2
  have hI_tile : IsStepRTile r I := isStepRTiling_mem T.2 hI
  have hI_ne : I.Nonempty := isStepRTile_nonempty hI_tile
  let Jp := m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
  have hJ : Jp.1 ∈ U.1.parts := (Finset.mem_filter.mp Jp.2).1
  have hJ_card : Jp.1.card = I.card := (Finset.mem_filter.mp Jp.2).2
  have hJ_tile : IsStepRTile s Jp.1 := isStepRTiling_mem U.2.1 hJ
  have hJ_ne : Jp.1.Nonempty := isStepRTile_nonempty hJ_tile
  let j := (x.1 - Finset.min' I hI_ne) / r
  have hj : j < I.card := (tile_index_of_mem hr hI_tile (T.1.mem_part x.2)).1
  let up : Bool := if hgt : 1 < I.card then orient ⟨I, hI, hgt⟩ else true
  let j' := if up then j else Jp.1.card - 1 - j
  have hj' : j' < Jp.1.card := by
    dsimp [j']
    split_ifs
    · exact hj.trans_eq hJ_card.symm
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hJ_ne.card_pos Nat.one_pos)
  ⟨Finset.min' Jp.1 hJ_ne + j' * s,
    U.1.subset hJ ((mem_isStepRTile_iff hs hJ_tile).mpr ⟨j', hj', rfl⟩)⟩

private noncomputable def permFromDataInv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)
    (y : Finset.Icc 1 n) : Finset.Icc 1 n :=
  let J := U.1.part y.1
  have hJ : J ∈ U.1.parts := U.1.part_mem.mpr y.2
  have hJ_tile : IsStepRTile s J := isStepRTiling_mem U.2.1 hJ
  have hJ_ne : J.Nonempty := isStepRTile_nonempty hJ_tile
  let Ip := (m ⟨J.card, partCardMem U.1 hJ⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, rfl⟩⟩
  have hI : Ip.1 ∈ T.1.parts := (Finset.mem_filter.mp Ip.2).1
  have hI_card : Ip.1.card = J.card := (Finset.mem_filter.mp Ip.2).2
  have hI_tile : IsStepRTile r Ip.1 := isStepRTiling_mem T.2 hI
  have hI_ne : Ip.1.Nonempty := isStepRTile_nonempty hI_tile
  let j' := (y.1 - Finset.min' J hJ_ne) / s
  have hj' : j' < J.card := (tile_index_of_mem hs hJ_tile (U.1.mem_part y.2)).1
  let up : Bool := if hgt : 1 < Ip.1.card then orient ⟨Ip.1, hI, hgt⟩ else true
  let j := if up then j' else Ip.1.card - 1 - j'
  have hj : j < Ip.1.card := by
    dsimp [j]
    split_ifs
    · exact hj'.trans_eq hI_card.symm
    · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hI_ne.card_pos Nat.one_pos)
  ⟨Finset.min' Ip.1 hI_ne + j * r,
    T.1.subset hI ((mem_isStepRTile_iff hr hI_tile).mpr ⟨j, hj, rfl⟩)⟩

private theorem permFromDataFun_spec {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)
    {I : Finset ℕ} (hI : I ∈ T.1.parts) {j : ℕ} (hj : j < I.card)
    {x : Finset.Icc 1 n}
    (hx : x.1 = Finset.min' I (isStepRTile_nonempty (isStepRTiling_mem T.2 hI)) + j * r) :
    let Jp := m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
    let hJ_ne := isStepRTile_nonempty (isStepRTiling_mem U.2.1 (Finset.mem_filter.mp Jp.2).1)
    let up : Bool := if hgt : 1 < I.card then orient ⟨I, hI, hgt⟩ else true
    let j' := if up then j else Jp.1.card - 1 - j
    (permFromDataFun hr hs T U m orient x).1 = Finset.min' Jp.1 hJ_ne + j' * s := by
  intro Jp hJ_ne up j'
  dsimp only [permFromDataFun]
  have hI_tile := isStepRTiling_mem T.2 hI
  have hxI : x.1 ∈ I := by
    rw [hx]; exact (mem_isStepRTile_iff hr hI_tile).mpr ⟨j, hj, rfl⟩
  have hpart : T.1.part x.1 = I := T.1.part_eq_of_mem hI hxI
  have h_eq : ∀ (I' : Finset ℕ) (hI'I : I' = I) (hI' : I' ∈ T.1.parts)
      (hI'_ne : I'.Nonempty),
      let Jp' := m ⟨I'.card, partCardMem T.1 hI'⟩ ⟨I', Finset.mem_filter.mpr ⟨hI', rfl⟩⟩
      let hJ'_ne :=
        isStepRTile_nonempty (isStepRTiling_mem U.2.1 (Finset.mem_filter.mp Jp'.2).1)
      let j₀ := (x.1 - Finset.min' I' hI'_ne) / r
      let up' : Bool := if hgt : 1 < I'.card then orient ⟨I', hI', hgt⟩ else true
      Finset.min' Jp'.1 hJ'_ne + (if up' then j₀ else Jp'.1.card - 1 - j₀) * s =
        Finset.min' Jp.1 hJ_ne + j' * s := by
    intro I' hI'I
    subst I'
    intro hI' hI'_ne
    have hj₀ : (x.1 - Finset.min' I hI'_ne) / r = j := by
      rw [hx, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hr]
    rw [hj₀]
  exact h_eq (T.1.part x.1) hpart (T.1.part_mem.mpr x.2) _

private theorem permFromDataInv_spec {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)
    {J : Finset ℕ} (hJ : J ∈ U.1.parts) {j' : ℕ} (hj' : j' < J.card)
    {y : Finset.Icc 1 n}
    (hy : y.1 = Finset.min' J (isStepRTile_nonempty (isStepRTiling_mem U.2.1 hJ)) + j' * s) :
    let Ip := (m ⟨J.card, partCardMem U.1 hJ⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, rfl⟩⟩
    let hI := (Finset.mem_filter.mp Ip.2).1
    let hI_ne := isStepRTile_nonempty (isStepRTiling_mem T.2 hI)
    let up : Bool := if hgt : 1 < Ip.1.card then orient ⟨Ip.1, hI, hgt⟩ else true
    let j := if up then j' else Ip.1.card - 1 - j'
    (permFromDataInv hr hs T U m orient y).1 = Finset.min' Ip.1 hI_ne + j * r := by
  intro Ip hI hI_ne up j
  dsimp only [permFromDataInv]
  have hJ_tile := isStepRTiling_mem U.2.1 hJ
  have hyJ : y.1 ∈ J := by
    rw [hy]; exact (mem_isStepRTile_iff hs hJ_tile).mpr ⟨j', hj', rfl⟩
  have hpart : U.1.part y.1 = J := U.1.part_eq_of_mem hJ hyJ
  have h_eq : ∀ (J' : Finset ℕ) (hJ'J : J' = J) (hJ' : J' ∈ U.1.parts)
      (hJ'_ne : J'.Nonempty),
      let Ip' :=
        (m ⟨J'.card, partCardMem U.1 hJ'⟩).symm ⟨J', Finset.mem_filter.mpr ⟨hJ', rfl⟩⟩
      let hI' := (Finset.mem_filter.mp Ip'.2).1
      let hI'_ne := isStepRTile_nonempty (isStepRTiling_mem T.2 hI')
      let j'₀ := (y.1 - Finset.min' J' hJ'_ne) / s
      let up' : Bool := if hgt : 1 < Ip'.1.card then orient ⟨Ip'.1, hI', hgt⟩ else true
      Finset.min' Ip'.1 hI'_ne + (if up' then j'₀ else Ip'.1.card - 1 - j'₀) * r =
        Finset.min' Ip.1 hI_ne + j * r := by
    intro J' hJ'J
    subst J'
    intro hJ' hJ'_ne
    have hj'₀ : (y.1 - Finset.min' J hJ'_ne) / s = j' := by
      rw [hy, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hs]
    rw [hj'₀]
  exact h_eq (U.1.part y.1) hpart (U.1.part_mem.mpr y.2) _

/-- Permutation on `{1, ..., n}` reconstructed from a step-`r` tiling `T`, a step-`s` tiling `U`
of matching partition type, a size matching `m`, and tile orientations `orient`. -/
noncomputable def permFromDataEquiv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool) :
    Equiv.Perm (Finset.Icc 1 n) where
  toFun := permFromDataFun hr hs T U m orient
  invFun := permFromDataInv hr hs T U m orient
  left_inv x := by
    apply Subtype.ext
    set I := T.1.part x.1
    have hI : I ∈ T.1.parts := T.1.part_mem.mpr x.2
    have hI_tile := isStepRTiling_mem T.2 hI
    have hI_ne := isStepRTile_nonempty hI_tile
    obtain ⟨hj, hx_eq⟩ := tile_index_of_mem hr hI_tile (T.1.mem_part x.2)
    set j := (x.1 - Finset.min' I hI_ne) / r
    set Jp := m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
    have hJ : Jp.1 ∈ U.1.parts := (Finset.mem_filter.mp Jp.2).1
    have hJ_card : Jp.1.card = I.card := (Finset.mem_filter.mp Jp.2).2
    set up : Bool := if hgt : 1 < I.card then orient ⟨I, hI, hgt⟩ else true
    set j' := if up then j else Jp.1.card - 1 - j
    have hj' : j' < Jp.1.card := by
      dsimp [j']
      split_ifs
      · exact hj.trans_eq hJ_card.symm
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (U.1.nonempty_of_mem_parts hJ).card_pos Nat.one_pos)
    have hfwd := permFromDataFun_spec hr hs T U m orient hI hj hx_eq
    have hinv := permFromDataInv_spec hr hs T U m orient hJ hj' hfwd
    set Ip' := (m ⟨Jp.1.card, partCardMem U.1 hJ⟩).symm
      ⟨Jp.1, Finset.mem_filter.mpr ⟨hJ, rfl⟩⟩
    have hIp : Ip'.1 = I := matching_symm_apply m _ _ hJ_card hI rfl hJ rfl rfl
    have h_eq : ∀ (I' : Finset ℕ) (hI'I : I' = I) (hI' : I' ∈ T.1.parts)
        (hI'_ne : I'.Nonempty),
        Finset.min' I' hI'_ne +
          (if (if hgt : 1 < I'.card then orient ⟨I', hI', hgt⟩ else true) then j'
            else I'.card - 1 - j') * r = x.1 := by
      intro I' hI'I
      subst I'
      intro hI' hI'_ne
      have hidx : (if up then j' else I.card - 1 - j') = j := by
        dsimp [j']
        rw [hJ_card]
        cases up
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.sub_sub_self (Nat.le_pred_of_lt hj)
        · simp only [↓reduceIte]
      rw [hidx, ← hx_eq]
    rw [hinv]
    exact h_eq Ip'.1 hIp (Finset.mem_filter.mp Ip'.2).1 _
  right_inv y := by
    apply Subtype.ext
    set J := U.1.part y.1
    have hJ : J ∈ U.1.parts := U.1.part_mem.mpr y.2
    have hJ_tile := isStepRTiling_mem U.2.1 hJ
    have hJ_ne := isStepRTile_nonempty hJ_tile
    obtain ⟨hj', hy_eq⟩ := tile_index_of_mem hs hJ_tile (U.1.mem_part y.2)
    set j' := (y.1 - Finset.min' J hJ_ne) / s
    set Ip := (m ⟨J.card, partCardMem U.1 hJ⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, rfl⟩⟩
    have hI : Ip.1 ∈ T.1.parts := (Finset.mem_filter.mp Ip.2).1
    have hI_card : Ip.1.card = J.card := (Finset.mem_filter.mp Ip.2).2
    set up : Bool := if hgt : 1 < Ip.1.card then orient ⟨Ip.1, hI, hgt⟩ else true
    set j := if up then j' else Ip.1.card - 1 - j'
    have hj : j < Ip.1.card := by
      dsimp [j]
      split_ifs
      · exact hj'.trans_eq hI_card.symm
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt (T.1.nonempty_of_mem_parts hI).card_pos Nat.one_pos)
    have hinv := permFromDataInv_spec hr hs T U m orient hJ hj' hy_eq
    have hfwd := permFromDataFun_spec hr hs T U m orient hI hj hinv
    set Jp' := m ⟨Ip.1.card, partCardMem T.1 hI⟩ ⟨Ip.1, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
    have hJp : Jp'.1 = J := matching_apply_symm m _ _ hI_card hI rfl hJ rfl rfl
    have h_eq : ∀ (J' : Finset ℕ) (hJ'J : J' = J) (hJ'_ne : J'.Nonempty),
        Finset.min' J' hJ'_ne + (if up then j else J'.card - 1 - j) * s = y.1 := by
      intro J' hJ'J
      subst J'
      intro hJ'_ne
      have hidx : (if up then j else J.card - 1 - j) = j' := by
        dsimp [j]
        rw [hI_card]
        cases up
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.sub_sub_self (Nat.le_pred_of_lt hj')
        · simp only [↓reduceIte]
      rw [hidx, ← hy_eq]
    rw [hfwd]
    exact h_eq Jp'.1 hJp _

/-- Evaluation of `permNat` on `permFromDataEquiv` along the elements of a tile `I ∈ T`. -/
theorem permNat_permFromDataEquiv {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)
    {I : Finset ℕ} (hI : I ∈ T.1.parts) {j : ℕ} (hj : j < I.card) :
    let hI_tile := isStepRTiling_mem T.2 hI
    let hI_ne := isStepRTile_nonempty hI_tile
    let Jp := m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
    let hJ_ne := isStepRTile_nonempty (isStepRTiling_mem U.2.1 (Finset.mem_filter.mp Jp.2).1)
    let up : Bool := if hgt : 1 < I.card then orient ⟨I, hI, hgt⟩ else true
    let j' := if up then j else Jp.1.card - 1 - j
    permNat n (permFromDataEquiv hr hs T U m orient) (Finset.min' I hI_ne + j * r) =
      Finset.min' Jp.1 hJ_ne + j' * s := by
  intro hI_tile hI_ne Jp hJ_ne up j'
  have hxI : Finset.min' I hI_ne + j * r ∈ I :=
    (mem_isStepRTile_iff hr hI_tile).mpr ⟨j, hj, rfl⟩
  have hx_mem : Finset.min' I hI_ne + j * r ∈ Finset.Icc 1 n := T.1.subset hI hxI
  simp only [permNat, hx_mem, ↓reduceDIte]
  exact permFromDataFun_spec hr hs T U m orient hI hj rfl

/-- The image of a part `I ∈ T` under `permFromDataEquiv` is its matched part in `U`. -/
theorem permFromDataEquiv_image_part {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool)
    {I : Finset ℕ} (hI : I ∈ T.1.parts) :
    I.image (permNat n (permFromDataEquiv hr hs T U m orient)) =
      (m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩).1 := by
  set Jp := m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩
  have hI_tile := isStepRTiling_mem T.2 hI
  have hI_ne := isStepRTile_nonempty hI_tile
  have hJ := (Finset.mem_filter.mp Jp.2).1
  have hJ_card : Jp.1.card = I.card := (Finset.mem_filter.mp Jp.2).2
  have hJ_tile := isStepRTiling_mem U.2.1 hJ
  have hJ_ne := isStepRTile_nonempty hJ_tile
  let up : Bool := if hgt : 1 < I.card then orient ⟨I, hI, hgt⟩ else true
  refine Finset.ext fun y ↦ ?_
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨hj, hxeq⟩ := tile_index_of_mem hr hI_tile hx
    set j := (x - Finset.min' I hI_ne) / r
    rw [hxeq, permNat_permFromDataEquiv hr hs T U m orient hI hj]
    let j' := if up then j else Jp.1.card - 1 - j
    have hj' : j' < Jp.1.card := by
      dsimp [j']
      split_ifs
      · exact hj.trans_eq hJ_card.symm
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hJ_ne.card_pos Nat.one_pos)
    exact (mem_isStepRTile_iff hs hJ_tile).mpr ⟨j', hj', rfl⟩
  · intro hy
    obtain ⟨hj', hy_eq⟩ := tile_index_of_mem hs hJ_tile hy
    set j' := (y - Finset.min' Jp.1 hJ_ne) / s
    let j := if up then j' else I.card - 1 - j'
    have hj : j < I.card := by
      dsimp [j]
      split_ifs
      · exact hj'.trans_eq hJ_card
      · exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hI_ne.card_pos Nat.one_pos)
    refine ⟨Finset.min' I hI_ne + j * r, (mem_isStepRTile_iff hr hI_tile).mpr ⟨j, hj, rfl⟩, ?_⟩
    rw [permNat_permFromDataEquiv hr hs T U m orient hI hj]
    have hidx : (if up then j else Jp.1.card - 1 - j) = j' := by
      dsimp [j]
      rw [hJ_card]
      cases up
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.sub_sub_self (Nat.le_pred_of_lt (hj'.trans_eq hJ_card))
      · simp only [↓reduceIte]
    rw [hidx, ← hy_eq]

/-- Pushing `T` forward under `permFromDataEquiv` recovers the target partition `U`. -/
theorem permFromDataEquiv_imagePartition {r s n : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s)
    (T : {T : Finpartition (Finset.Icc 1 n) // IsStepRTiling r n T})
    (U : {U : Finpartition (Finset.Icc 1 n) //
      IsStepRTiling s n U ∧ tilingPartition U = tilingPartition T.1})
    (m : SizeMatching T.1 U.1)
    (orient : {I : Finset ℕ // I ∈ T.1.parts ∧ 1 < I.card} → Bool) :
    imagePartition T.1 (permFromDataEquiv hr hs T U m orient) = U.1 := by
  refine Finpartition.ext (Finset.ext fun J ↦ ?_)
  rw [imagePartition_parts, Finset.mem_image]
  constructor
  · rintro ⟨I, hI, rfl⟩
    rw [permFromDataEquiv_image_part hr hs T U m orient hI]
    exact (Finset.mem_filter.mp
      (m ⟨I.card, partCardMem T.1 hI⟩ ⟨I, Finset.mem_filter.mpr ⟨hI, rfl⟩⟩).2).1
  · intro hJ
    let Ip := (m ⟨J.card, partCardMem U.1 hJ⟩).symm ⟨J, Finset.mem_filter.mpr ⟨hJ, rfl⟩⟩
    have hI : Ip.1 ∈ T.1.parts := (Finset.mem_filter.mp Ip.2).1
    have hI_card : Ip.1.card = J.card := (Finset.mem_filter.mp Ip.2).2
    refine ⟨Ip.1, hI, ?_⟩
    rw [permFromDataEquiv_image_part hr hs T U m orient hI]
    exact matching_apply_symm m _ _ hI_card hI rfl hJ rfl rfl

end Papers.arxiv_2211_02550
