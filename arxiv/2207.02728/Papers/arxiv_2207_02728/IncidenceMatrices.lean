module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chelsea Edmonds and Lawrence C. Paulson, "Formalising Fisher's Inequality: Formal Linear Algebraic
Proof Techniques in Combinatorics", arXiv:2207.02728 (v1, ITP 2022, DOI 10.4230/LIPIcs.ITP.2022.11),
https://arxiv.org/abs/2207.02728. Original paper copyright (c) 2022 Chelsea Edmonds and
Lawrence C. Paulson, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_02728.Defs

/-!
# Incidence Systems, `0`-`1` Incidence Matrices, and Matrix Counts (`arXiv:2207.02728v1`)

Basic lemmas, instances, and matrix-count identities for ordered incidence systems, design
predicates, `0`-`1` incidence matrices, lifting, and reverse column-block constructions from
Sections 2.1, 3.1–3.4, 6.1, and 6.3 of Edmonds and Paulson (2022).
-/

public section

namespace Papers.arxiv_2207_02728

open Matrix
open scoped Matrix

/-! ### Ordered incidence systems and design predicates -/

section IncidenceSystems

variable {α : Type*}

/-- Every element of a block in an ordered incidence system belongs to `Vs`. -/
lemma IsOrderedIncidence.mem_points_of_mem {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] {B : Finset α} (hB : B ∈ Bs) {x : α} (hx : x ∈ B) : x ∈ Vs :=
  ‹IsOrderedIncidence Vs Bs›.subset_points B hB x hx

/-- Sublocale bridge (`ordered_inc_sys_sublocale.tex`): an ordered incidence system determines a
finite incidence system `(Vs.toFinset, (Bs : Multiset (Finset α)))`. -/
theorem IsOrderedIncidence.sublocale_finite_incidence [DecidableEq α]
    {Vs : List α} {Bs : List (Finset α)} [IsOrderedIncidence Vs Bs] :
    (∀ B ∈ (Bs : Multiset (Finset α)), B ⊆ Vs.toFinset) ∧
      Vs.toFinset.card = Vs.length ∧ Multiset.card (Bs : Multiset (Finset α)) = Bs.length :=
  ⟨fun B hB x hx ↦ List.mem_toFinset.mpr
      (‹IsOrderedIncidence Vs Bs›.subset_points B (Multiset.mem_coe.mp hB) x hx),
    List.toFinset_card_of_nodup ‹IsOrderedIncidence Vs Bs›.nodup_points, Multiset.coe_card Bs⟩

/-- Every finite incidence system `(V, B)` admits an ordered representation `(Vs, Bs)`. -/
theorem exists_isOrderedIncidence_of_finset_multiset [DecidableEq α] (V : Finset α)
    (B : Multiset (Finset α)) (hsub : ∀ b ∈ B, b ⊆ V) :
    ∃ (Vs : List α) (Bs : List (Finset α)),
      Vs.toFinset = V ∧ (Bs : Multiset (Finset α)) = B ∧ IsOrderedIncidence Vs Bs := by
  obtain ⟨Bs, rfl⟩ := Quot.exists_rep B
  refine ⟨V.toList, Bs, V.toList_toFinset, rfl, ⟨V.nodup_toList, fun b hb x hx ↦ ?_⟩⟩
  exact Finset.mem_toList.mpr (hsub b (Multiset.mem_coe.mpr hb) hx)

/-- Decidable `Finset.filter` formula for `repNumber`. -/
lemma repNumber_eq_card_filter [DecidableEq α] (Bs : List (Finset α)) (x : α) :
    repNumber Bs x = (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j]).card := by
  rw [repNumber_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

/-- Decidable `Finset.filter` formula for `pairIndex`. -/
lemma pairIndex_eq_card_filter [DecidableEq α] (Bs : List (Finset α)) (x y : α) :
    pairIndex Bs x y =
      (Finset.univ.filter fun j : Fin Bs.length ↦ x ∈ Bs[j] ∧ y ∈ Bs[j]).card := by
  rw [pairIndex_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

@[simp, grind =] lemma interSize_eq [DecidableEq α] (B₁ B₂ : Finset α) :
    interSize B₁ B₂ = (B₁ ∩ B₂).card := by
  rw [interSize_def]; exact congrArg Finset.card (Finset.ext fun x ↦ by simp)

@[simp, grind =] lemma interSize_self (B : Finset α) : interSize B B = B.card := by
  classical rw [interSize_eq, Finset.inter_self]

/-- Symmetry of `interSize`. -/
lemma interSize_comm (B₁ B₂ : Finset α) : interSize B₁ B₂ = interSize B₂ B₁ := by
  classical rw [interSize_eq, interSize_eq, Finset.inter_comm]

@[simp, grind =] lemma pairIndex_self (Bs : List (Finset α)) (x : α) :
    pairIndex Bs x x = repNumber Bs x := by
  rw [pairIndex_def, repNumber_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

/-- Symmetry of `pairIndex`. -/
lemma pairIndex_comm (Bs : List (Finset α)) (x y : α) : pairIndex Bs x y = pairIndex Bs y x := by
  rw [pairIndex_def, pairIndex_def]
  exact congrArg Finset.card (Finset.ext fun j ↦ by simp [and_comm])

@[simp, grind =] lemma pointsIndex_singleton (Bs : List (Finset α)) (x : α) :
    pointsIndex Bs {x} = repNumber Bs x := by
  rw [pointsIndex_def, repNumber_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

@[simp, grind =] lemma pointsIndex_pair [DecidableEq α] (Bs : List (Finset α)) (x y : α) :
    pointsIndex Bs {x, y} = pairIndex Bs x y := by
  rw [pointsIndex_def, pairIndex_def]
  exact congrArg Finset.card (Finset.ext fun j ↦ by simp [Finset.insert_subset_iff])

private lemma exists_ne_indices_of_mem_erase [DecidableEq α] :
    ∀ {Bs : List (Finset α)} {B₁ B₂ : Finset α},
      B₁ ∈ (Bs : Multiset (Finset α)) → B₂ ∈ (Bs : Multiset (Finset α)).erase B₁ →
      ∃ i j : Fin Bs.length, i ≠ j ∧ Bs[i] = B₁ ∧ Bs[j] = B₂
  | [], _, _, h₁, _ => by simp at h₁
  | B :: Bs', B₁, B₂, h₁, h₂ => by
    by_cases heq : B₁ = B
    · subst heq
      obtain ⟨j', hj', rfl⟩ := List.mem_iff_getElem.mp (by simpa using h₂ : B₂ ∈ Bs')
      exact ⟨0, Fin.succ ⟨j', hj'⟩, (Fin.succ_ne_zero _).symm, rfl, rfl⟩
    · have h₁' : B₁ ∈ (Bs' : Multiset (Finset α)) := by simpa [heq] using h₁
      have h₂' : B₂ ∈ B ::ₘ ((Bs' : Multiset (Finset α)).erase B₁) := by
        change B₂ ∈ (B ::ₘ (Bs' : Multiset (Finset α))).erase B₁ at h₂
        rwa [Multiset.erase_cons_tail _ (Ne.symm heq)] at h₂
      rcases Multiset.mem_cons.mp h₂' with rfl | h₂''
      · obtain ⟨i', hi', rfl⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp h₁')
        exact ⟨Fin.succ ⟨i', hi'⟩, 0, Fin.succ_ne_zero _, rfl, rfl⟩
      · obtain ⟨i', j', hne, hi', hj'⟩ := exists_ne_indices_of_mem_erase h₁' h₂''
        exact ⟨i'.succ, j'.succ, (Fin.succ_injective _).ne hne, hi', hj'⟩

private lemma getElem_mem_erase_of_ne [DecidableEq α] :
    ∀ {Bs : List (Finset α)} {i j : Fin Bs.length}, i ≠ j →
      Bs[j] ∈ (Bs : Multiset (Finset α)).erase Bs[i]
  | [], i, _, _ => Fin.elim0 i
  | B :: Bs', i, j, hne => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact absurd rfl hne
    · simp
    · change B ∈ (B ::ₘ (Bs' : Multiset (Finset α))).erase Bs'[i']
      by_cases hEq : Bs'[i'] = B
      · rw [hEq, Multiset.erase_cons_head]
        exact Multiset.mem_coe.mpr (hEq ▸ List.getElem_mem i'.isLt)
      · rw [Multiset.erase_cons_tail _ (Ne.symm hEq)]; exact Multiset.mem_cons_self _ _
    · have hij' : i' ≠ j' := fun h ↦ hne (congrArg Fin.succ h)
      have ih := getElem_mem_erase_of_ne hij'
      change Bs'[j'] ∈ (B ::ₘ (Bs' : Multiset (Finset α))).erase Bs'[i']
      by_cases hEq : Bs'[i'] = B
      · rw [hEq, Multiset.erase_cons_head]; exact Multiset.mem_coe.mpr (List.getElem_mem j'.isLt)
      · rw [Multiset.erase_cons_tail _ (Ne.symm hEq)]; exact Multiset.mem_cons_of_mem ih

/-- Equivalence (`const_intersect_locale.tex`) between `IsConstIntersect Bs m` and the multiset
erase condition on `(Bs : Multiset (Finset α))`. -/
theorem isConstIntersect_iff_multiset_erase [DecidableEq α] {Bs : List (Finset α)} {m : ℕ} :
    IsConstIntersect Bs m ↔
      ∀ B₁ ∈ (Bs : Multiset (Finset α)),
        ∀ B₂ ∈ (Bs : Multiset (Finset α)).erase B₁, interSize B₁ B₂ = m := by
  rw [isConstIntersect_iff]
  refine ⟨fun h B₁ h₁ B₂ h₂ ↦ ?_, fun h i j hne ↦ ?_⟩
  · obtain ⟨i, j, hne, rfl, rfl⟩ := exists_ne_indices_of_mem_erase h₁ h₂; exact h hne
  · exact h Bs[i] (Multiset.mem_coe.mpr (List.getElem_mem i.isLt))
      Bs[j] (getElem_mem_erase_of_ne hne)

/-- Multiset-erase characterization (`odd_town_locale.tex`) of `IsOddTown`. -/
theorem isOddTown_iff_multiset_erase [DecidableEq α] {Bs : List (Finset α)} :
    IsOddTown Bs ↔
      (∀ B ∈ (Bs : Multiset (Finset α)), Odd B.card) ∧
        ∀ B₁ ∈ (Bs : Multiset (Finset α)),
          ∀ B₂ ∈ (Bs : Multiset (Finset α)).erase B₁, Even (interSize B₁ B₂) := by
  rw [isOddTown_iff]
  refine and_congr (by simp) ⟨fun h B₁ h₁ B₂ h₂ ↦ ?_, fun h i j hne ↦ ?_⟩
  · obtain ⟨i, j, hne, rfl, rfl⟩ := exists_ne_indices_of_mem_erase h₁ h₂; exact h hne
  · exact h Bs[i] (Multiset.mem_coe.mpr (List.getElem_mem i.isLt))
      Bs[j] (getElem_mem_erase_of_ne hne)

/-- Every block in an Odd Town family is nonempty (since an odd cardinality is positive). -/
theorem IsOddTown.nonempty_blocks {Bs : List (Finset α)} [IsOddTown Bs] :
    ∀ B ∈ Bs, B.Nonempty := fun B hB ↦ by
  obtain ⟨k, hk⟩ := ‹IsOddTown Bs›.odd_card B hB
  exact Finset.card_pos.mp (by omega)

/-- Sublocale bridge (`odd_town_locale.tex`): an ordered incidence system satisfying `IsOddTown`
is an `IsOrderedDesign`. -/
theorem IsOddTown.toIsOrderedDesign {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] [IsOddTown Bs] : IsOrderedDesign Vs Bs where
  nodup_points := ‹IsOrderedIncidence Vs Bs›.nodup_points
  subset_points := ‹IsOrderedIncidence Vs Bs›.subset_points
  nonempty_blocks := IsOddTown.nonempty_blocks

/-- Every Odd Town family has simple (pairwise distinct) blocks. -/
theorem IsOddTown.isSimpleBlocks {Bs : List (Finset α)} [IsOddTown Bs] : IsSimpleBlocks Bs where
  nodup_blocks := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    by_contra hne
    have hodd : Odd Bs[i].card := ‹IsOddTown Bs›.odd_card Bs[i] (List.getElem_mem i.isLt)
    have heven : Even (interSize Bs[i] Bs[j]) := ‹IsOddTown Bs›.even_inter hne
    have heq : interSize Bs[i] Bs[j] = Bs[i].card := by
      rw [show Bs[j] = Bs[i] from hij.symm, interSize_self]
    rw [heq] at heven
    exact (Nat.not_even_iff_odd.mpr hodd) heven

/-- Every BIBD has incomplete blocks. -/
theorem IsBIBD.isIncompleteBlocks {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ}
    [IsBIBD Vs Bs k lam] : IsIncompleteBlocks Vs Bs :=
  ⟨fun _ hB ↦ (‹IsBIBD Vs Bs k lam›.card_eq hB).trans_lt ‹IsBIBD Vs Bs k lam›.incomplete⟩

end IncidenceSystems

/-! ### Incidence matrices, `0`-`1` matrices, lifting, and matrix counts -/

section Matrices

variable {α : Type*}

@[simp, grind =] lemma incMatOf_apply_of_mem {R : Type*} [Zero R] [One R]
    {Vs : List α} {Bs : List (Finset α)} {i : Fin Vs.length} {j : Fin Bs.length}
    (h : Vs[i.1] ∈ Bs[j.1]) : incMatOf R Vs Bs i j = 1 := by simp [incMatOf_def, h]

@[simp, grind =] lemma incMatOf_apply_of_notMem {R : Type*} [Zero R] [One R]
    {Vs : List α} {Bs : List (Finset α)} {i : Fin Vs.length} {j : Fin Bs.length}
    (h : Vs[i.1] ∉ Bs[j.1]) : incMatOf R Vs Bs i j = 0 := by simp [incMatOf_def, h]

/-- Entrywise `if`-expression for `incMatOf` under a decidable membership instance. -/
lemma incMatOf_apply (R : Type*) [Zero R] [One R] (Vs : List α) (Bs : List (Finset α))
    (i : Fin Vs.length) (j : Fin Bs.length) [Decidable (Vs[i] ∈ Bs[j])] :
    incMatOf R Vs Bs i j = if Vs[i] ∈ Bs[j] then 1 else 0 := by
  by_cases h : Vs[i] ∈ Bs[j]
  · rw [incMatOf_apply_of_mem h]; simp only [h, ↓reduceIte]
  · rw [incMatOf_apply_of_notMem h]; simp only [h, ↓reduceIte]

@[simp, grind =] lemma incMatOf_apply_eq_one_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} {i : Fin Vs.length} {j : Fin Bs.length} :
    incMatOf R Vs Bs i j = 1 ↔ Vs[i] ∈ Bs[j] := by
  by_cases h : Vs[i] ∈ Bs[j]
  · exact iff_of_true (incMatOf_apply_of_mem h) h
  · exact iff_of_false ((incMatOf_apply_of_notMem h).trans_ne zero_ne_one) h

@[simp, grind =] lemma incMatOf_apply_eq_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} {i : Fin Vs.length} {j : Fin Bs.length} :
    incMatOf R Vs Bs i j = 0 ↔ Vs[i] ∉ Bs[j] := by
  by_cases h : Vs[i] ∈ Bs[j]
  · exact iff_of_false ((incMatOf_apply_of_mem h).trans_ne one_ne_zero) (· h)
  · exact iff_of_true (incMatOf_apply_of_notMem h) h

@[simp, grind =] lemma incVecOf_apply_of_mem {R : Type*} [Zero R] [One R]
    {Vs : List α} {B : Finset α} {i : Fin Vs.length} (h : Vs[i.1] ∈ B) :
    incVecOf R Vs B i = 1 := by simp [incVecOf_def, h]

@[simp, grind =] lemma incVecOf_apply_of_notMem {R : Type*} [Zero R] [One R]
    {Vs : List α} {B : Finset α} {i : Fin Vs.length} (h : Vs[i.1] ∉ B) :
    incVecOf R Vs B i = 0 := by simp [incVecOf_def, h]

@[simp, grind =] lemma incVecOf_apply_eq_one_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {B : Finset α} {i : Fin Vs.length} : incVecOf R Vs B i = 1 ↔ Vs[i] ∈ B := by
  by_cases h : Vs[i] ∈ B
  · exact iff_of_true (incVecOf_apply_of_mem h) h
  · exact iff_of_false ((incVecOf_apply_of_notMem h).trans_ne zero_ne_one) h

@[simp, grind =] lemma incVecOf_apply_eq_zero_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {B : Finset α} {i : Fin Vs.length} : incVecOf R Vs B i = 0 ↔ Vs[i] ∉ B := by
  by_cases h : Vs[i] ∈ B
  · exact iff_of_false ((incVecOf_apply_of_mem h).trans_ne one_ne_zero) (· h)
  · exact iff_of_true (incVecOf_apply_of_notMem h) h

@[simp, grind =] lemma incMatOf_col (R : Type*) [Zero R] [One R]
    (Vs : List α) (Bs : List (Finset α)) (j : Fin Bs.length) :
    (incMatOf R Vs Bs).col j = incVecOf R Vs Bs[j] := by
  ext i; simp [incMatOf_def, incVecOf_def]

/-- Every `incMatOf R Vs Bs` is a `0`-`1` matrix. -/
instance instIsZeroOneMatrixIncMatOf (R : Type*) [Zero R] [One R]
    (Vs : List α) (Bs : List (Finset α)) : IsZeroOneMatrix (incMatOf R Vs Bs) where
  zero_or_one i j := by
    by_cases h : Vs[i] ∈ Bs[j]
    · exact Or.inr (incMatOf_apply_of_mem h)
    · exact Or.inl (incMatOf_apply_of_notMem h)

/-- The transpose of a `0`-`1` matrix is a `0`-`1` matrix. -/
instance instIsZeroOneMatrixTranspose {m n R : Type*} [Zero R] [One R]
    (M : Matrix m n R) [IsZeroOneMatrix M] : IsZeroOneMatrix Mᵀ where
  zero_or_one i j := ‹IsZeroOneMatrix M›.zero_or_one j i

/-- Entries of a `0`-`1` matrix not equal to `0` are `1`. -/
lemma IsZeroOneMatrix.eq_one_of_ne_zero {m n R : Type*} [Zero R] [One R]
    {M : Matrix m n R} [IsZeroOneMatrix M] {i : m} {j : n} (h : M i j ≠ 0) : M i j = 1 :=
  (‹IsZeroOneMatrix M›.zero_or_one i j).resolve_left h

@[simp, grind =] lemma ofZeroNeqOne_zero {R S : Type*} [Zero R] [Zero S] [One S] :
    ofZeroNeqOne (R := R) (S := S) 0 = 0 := by rw [ofZeroNeqOne_def]; simp only [↓reduceIte]

@[simp, grind =] lemma ofZeroNeqOne_one {R S : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] : ofZeroNeqOne (R := R) (S := S) 1 = 1 := by
  rw [ofZeroNeqOne_def]; simp only [one_ne_zero, ↓reduceIte]

@[simp, grind =] lemma ofZeroNeqOne_eq_zero_iff {R S : Type*} [Zero R] [Zero S] [One S]
    [NeZero (1 : S)] {x : R} : ofZeroNeqOne (S := S) x = 0 ↔ x = 0 := by
  by_cases h : x = 0
  · simp [h]
  · rw [ofZeroNeqOne_def]; simp [h, one_ne_zero]

@[simp, grind =] lemma ofZeroNeqOne_eq_one_iff {R S : Type*} [Zero R] [Zero S] [One S]
    [NeZero (1 : S)] {x : R} : ofZeroNeqOne (S := S) x = 1 ↔ x ≠ 0 := by
  by_cases h : x = 0
  · simp [h, zero_ne_one]
  · rw [ofZeroNeqOne_def]; simp [h]

/-- On `{0, 1} ⊆ R`, `ofZeroNeqOne` is injective whenever `1 ≠ 0` in both `R` and `S`. -/
lemma ofZeroNeqOne_injOn {R S : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] :
    Set.InjOn (ofZeroNeqOne (R := R) (S := S)) {0, 1} := by
  intro x hx y hy hxy; rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

/-- `lift01Mat M` is always a `0`-`1` matrix. -/
theorem isZeroOneMatrix_lift01Mat {m n R S : Type*} [Zero R] [Zero S] [One S]
    (M : Matrix m n R) : IsZeroOneMatrix (lift01Mat (S := S) M) where
  zero_or_one i j := by
    by_cases h : M i j = 0
    · exact Or.inl (by simp [h])
    · exact Or.inr (by rw [lift01Mat_apply, ofZeroNeqOne_def]; simp [h])

@[simp, grind =] theorem lift01Mat_incMatOf {R S : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] (Vs : List α) (Bs : List (Finset α)) :
    lift01Mat (S := S) (incMatOf R Vs Bs) = incMatOf S Vs Bs := by
  ext i j; by_cases h : Vs[i] ∈ Bs[j]
  · rw [lift01Mat_apply, incMatOf_apply_of_mem h, ofZeroNeqOne_one, incMatOf_apply_of_mem h]
  · rw [lift01Mat_apply, incMatOf_apply_of_notMem h, ofZeroNeqOne_zero, incMatOf_apply_of_notMem h]

@[simp, grind =] theorem lift01Mat_transpose {m n R S : Type*} [Zero R] [Zero S] [One S]
    (M : Matrix m n R) : lift01Mat (S := S) Mᵀ = (lift01Mat (S := S) M)ᵀ := by
  ext i j; simp

/-- Lifting a `0`-`1` matrix preserves column injectivity whenever `1 ≠ 0` in both scalars. -/
theorem lift01Mat_col_injective_iff {m n R S : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] (M : Matrix m n R) [IsZeroOneMatrix M] :
    Function.Injective (lift01Mat (S := S) M).col ↔ Function.Injective M.col := by
  have hcol : ∀ j₁ j₂ : n,
      (lift01Mat (S := S) M).col j₁ = (lift01Mat (S := S) M).col j₂ ↔ M.col j₁ = M.col j₂ := by
    intro j₁ j₂; simp only [funext_iff, Matrix.col_apply, lift01Mat_apply]
    refine forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ congrArg ofZeroNeqOne h⟩
    rcases ‹IsZeroOneMatrix M›.zero_or_one i j₁ with h₁ | h₁ <;>
      rcases ‹IsZeroOneMatrix M›.zero_or_one i j₂ with h₂ | h₂
    · exact h₁.trans h₂.symm
    · rw [h₁, h₂, ofZeroNeqOne_zero, ofZeroNeqOne_one] at h; exact absurd h zero_ne_one
    · rw [h₁, h₂, ofZeroNeqOne_one, ofZeroNeqOne_zero] at h; exact absurd h one_ne_zero
    · exact h₁.trans h₂.symm
  exact ⟨fun hinj j₁ j₂ h ↦ hinj ((hcol j₁ j₂).mpr h),
    fun hinj j₁ j₂ h ↦ hinj ((hcol j₁ j₂).mp h)⟩

@[simp, grind =] lemma mem_vecToBlock_iff {v : ℕ} {R : Type*} [One R] {u : Fin v → R}
    {i : Fin v} : i ∈ vecToBlock u ↔ u i = 1 := by rw [vecToBlock_def]; simp

@[simp, grind =] lemma matToBlocks_length {v b : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin v) (Fin b) R) : (matToBlocks M).length = b := by simp [matToBlocks_def]

@[simp, grind =] lemma matToBlocks_getElem {v b : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin v) (Fin b) R) (j : ℕ) (hj : j < (matToBlocks M).length) :
    (matToBlocks M)[j] = vecToBlock (M.col ⟨j, by simpa using hj⟩) := by simp [matToBlocks_def]

/-- `(List.finRange v, matToBlocks M)` is an ordered incidence system for every matrix `M`. -/
instance isOrderedIncidence_matToBlocks {v b : ℕ} {R : Type*} [One R]
    (M : Matrix (Fin v) (Fin b) R) : IsOrderedIncidence (List.finRange v) (matToBlocks M) where
  nodup_points := List.nodup_finRange v
  subset_points _ _ x _ := List.mem_finRange x

/-- Entrywise version of `incMatOf_matToBlocks`. -/
lemma incMatOf_matToBlocks_apply {v b : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (M : Matrix (Fin v) (Fin b) R) [IsZeroOneMatrix M] (i : Fin v) (j : Fin b) :
    incMatOf R (List.finRange v) (matToBlocks M)
        (i.cast (List.length_finRange).symm) (j.cast (matToBlocks_length M).symm) = M i j := by
  have hmem :
      (List.finRange v)[(i.cast (List.length_finRange).symm : Fin (List.finRange v).length)] ∈
        (matToBlocks M)[(j.cast (matToBlocks_length M).symm : Fin (matToBlocks M).length)] ↔
      M i j = 1 := by simp [List.getElem_finRange]
  rcases ‹IsZeroOneMatrix M›.zero_or_one i j with h0 | h1
  · rw [incMatOf_apply_of_notMem (mt hmem.mp (by simp [h0, zero_ne_one])), h0]
  · rw [incMatOf_apply_of_mem (hmem.mpr h1), h1]

/-- Taking the incidence matrix of `(List.finRange v, matToBlocks M)` recovers `M` for any `0`-`1`
matrix over a type with `1 ≠ 0`. -/
theorem incMatOf_matToBlocks {v b : ℕ} {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (M : Matrix (Fin v) (Fin b) R) [IsZeroOneMatrix M] :
    (incMatOf R (List.finRange v) (matToBlocks M)).submatrix
        (Fin.cast (List.length_finRange).symm) (Fin.cast (matToBlocks_length M).symm) = M := by
  ext i j; exact incMatOf_matToBlocks_apply M i j

@[simp, grind =] lemma matRepNum_transpose {m n R : Type*} [Fintype m] [One R]
    (M : Matrix m n R) (j : n) : matRepNum Mᵀ j = matBlockSize M j := by
  rw [matRepNum_def, matBlockSize_def]; rfl

@[simp, grind =] lemma matBlockSize_transpose {m n R : Type*} [Fintype n] [One R]
    (M : Matrix m n R) (i : m) : matBlockSize Mᵀ i = matRepNum M i := by
  rw [matBlockSize_def, matRepNum_def]; rfl

@[simp, grind =] lemma matPairIndex_transpose {m n R : Type*} [Fintype m] [One R]
    (M : Matrix m n R) (j₁ j₂ : n) : matPairIndex Mᵀ j₁ j₂ = matInterNum M j₁ j₂ := by
  rw [matPairIndex_def, matInterNum_def]; rfl

@[simp, grind =] lemma matInterNum_transpose {m n R : Type*} [Fintype n] [One R]
    (M : Matrix m n R) (i₁ i₂ : m) : matInterNum Mᵀ i₁ i₂ = matPairIndex M i₁ i₂ := by
  rw [matInterNum_def, matPairIndex_def]; rfl

private lemma lift01Mat_eq_one_iff {m n R S : Type*} [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] (M : Matrix m n R) [IsZeroOneMatrix M] (i : m) (j : n) :
    lift01Mat (S := S) M i j = 1 ↔ M i j = 1 := by
  rw [lift01Mat_apply, ofZeroNeqOne_eq_one_iff]
  exact ⟨IsZeroOneMatrix.eq_one_of_ne_zero, fun h ↦ h ▸ one_ne_zero⟩

/-- `lift01Mat` preserves `matRepNum` on `0`-`1` matrices. -/
theorem matRepNum_lift01Mat {m n R S : Type*} [Fintype n] [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] (M : Matrix m n R) [IsZeroOneMatrix M] (i : m) :
    matRepNum (lift01Mat (S := S) M) i = matRepNum M i := by
  rw [matRepNum_def, matRepNum_def]
  exact congrArg Finset.card (Finset.ext fun j ↦ by simp_rw [Finset.mem_filter,
    lift01Mat_eq_one_iff])

/-- `lift01Mat` preserves `matBlockSize` on `0`-`1` matrices. -/
theorem matBlockSize_lift01Mat {m n R S : Type*} [Fintype m] [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] (M : Matrix m n R) [IsZeroOneMatrix M] (j : n) :
    matBlockSize (lift01Mat (S := S) M) j = matBlockSize M j := by
  rw [matBlockSize_def, matBlockSize_def]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp_rw [Finset.mem_filter,
    lift01Mat_eq_one_iff])

/-- `lift01Mat` preserves `matPairIndex` on `0`-`1` matrices. -/
theorem matPairIndex_lift01Mat {m n R S : Type*} [Fintype n] [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] (M : Matrix m n R) [IsZeroOneMatrix M] (i₁ i₂ : m) :
    matPairIndex (lift01Mat (S := S) M) i₁ i₂ = matPairIndex M i₁ i₂ := by
  rw [matPairIndex_def, matPairIndex_def]
  exact congrArg Finset.card (Finset.ext fun j ↦ by simp_rw [Finset.mem_filter,
    lift01Mat_eq_one_iff])

/-- `lift01Mat` preserves `matInterNum` on `0`-`1` matrices. -/
theorem matInterNum_lift01Mat {m n R S : Type*} [Fintype m] [Zero R] [One R] [NeZero (1 : R)]
    [Zero S] [One S] [NeZero (1 : S)] (M : Matrix m n R) [IsZeroOneMatrix M] (j₁ j₂ : n) :
    matInterNum (lift01Mat (S := S) M) j₁ j₂ = matInterNum M j₁ j₂ := by
  rw [matInterNum_def, matInterNum_def]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp_rw [Finset.mem_filter,
    lift01Mat_eq_one_iff])

/-- `matRepNum` of `incMatOf R Vs Bs` at row `i` equals `repNumber Bs Vs[i]`. -/
theorem matRepNum_incMatOf {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (Vs : List α) (Bs : List (Finset α)) (i : Fin Vs.length) :
    matRepNum (incMatOf R Vs Bs) i = repNumber Bs Vs[i] := by
  rw [matRepNum_def, repNumber_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

/-- Number of indices in a duplicate-free point list `Vs` falling in a subset `S`. -/
theorem card_filter_mem_eq_card {Vs : List α} (hnodup : Vs.Nodup)
    {S : Finset α} (hS : ∀ x ∈ S, x ∈ Vs) :
    (by classical exact (Finset.univ.filter fun i : Fin Vs.length ↦ Vs[i] ∈ S).card) =
      S.card := by
  classical
  have hinj : Function.Injective (fun i : Fin Vs.length ↦ Vs[i]) :=
    List.nodup_iff_injective_getElem.mp hnodup
  rw [← Fintype.card_coe S, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun i ↦ ⟨Vs[i.1], i.2⟩
      invFun := fun x ↦
        let hx := hS x.1 x.2
        ⟨⟨(List.mem_iff_getElem.mp hx).choose, (List.mem_iff_getElem.mp hx).choose_spec.choose⟩,
          by simp [(List.mem_iff_getElem.mp hx).choose_spec.choose_spec, x.2]⟩
      left_inv := fun i ↦ Subtype.ext <| hinj <| by
        simpa using (List.mem_iff_getElem.mp (hS Vs[i.1] i.2)).choose_spec.choose_spec
      right_inv := fun x ↦ Subtype.ext <| by
        simpa using (List.mem_iff_getElem.mp (hS x.1 x.2)).choose_spec.choose_spec }

/-- Number of point indices in `Vs` belonging to `B₁ ∩ B₂` equals `interSize B₁ B₂`. -/
theorem card_filter_mem_inter_eq_interSize {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] {B₁ B₂ : Finset α} (hB₁ : B₁ ∈ Bs) :
    (by classical
      exact (Finset.univ.filter fun i : Fin Vs.length ↦ Vs[i] ∈ B₁ ∧ Vs[i] ∈ B₂).card) =
      interSize B₁ B₂ := by
  classical
  rw [interSize_eq, ← card_filter_mem_eq_card ‹IsOrderedIncidence Vs Bs›.nodup_points
    fun x hx ↦ IsOrderedIncidence.mem_points_of_mem hB₁ (Finset.mem_inter.mp hx).1]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp)

/-- In an ordered incidence system, `matBlockSize` of `incMatOf R Vs Bs` equals `Bs[j].card`. -/
theorem matBlockSize_incMatOf {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} [IsOrderedIncidence Vs Bs] (j : Fin Bs.length) :
    matBlockSize (incMatOf R Vs Bs) j = Bs[j].card := by
  have hmem : Bs[j] ∈ Bs := List.getElem_mem j.isLt
  rw [matBlockSize_def, ← card_filter_mem_eq_card ‹IsOrderedIncidence Vs Bs›.nodup_points
    fun x hx ↦ IsOrderedIncidence.mem_points_of_mem hmem hx]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp)

/-- In a `(k, lam)`-BIBD, every column of `incMatOf R Vs Bs` has matrix block size `k`. -/
theorem IsBIBD.matBlockSize_incMatOf {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} {k lam : ℕ} [IsBIBD Vs Bs k lam]
    (j : Fin Bs.length) :
    matBlockSize (incMatOf R Vs Bs) j = k := by
  rw [Papers.arxiv_2207_02728.matBlockSize_incMatOf]
  exact ‹IsBIBD Vs Bs k lam›.card_eq (List.getElem_mem j.isLt)

/-- `matPairIndex` of `incMatOf R Vs Bs` equals `pairIndex Bs Vs[i₁] Vs[i₂]`. -/
theorem matPairIndex_incMatOf {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (Vs : List α) (Bs : List (Finset α)) (i₁ i₂ : Fin Vs.length) :
    matPairIndex (incMatOf R Vs Bs) i₁ i₂ = pairIndex Bs Vs[i₁] Vs[i₂] := by
  rw [matPairIndex_def, pairIndex_def]; exact congrArg Finset.card (Finset.ext fun j ↦ by simp)

/-- In an ordered incidence system, `matInterNum` of `incMatOf R Vs Bs` equals
`interSize Bs[j₁] Bs[j₂]`. -/
theorem matInterNum_incMatOf {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} [IsOrderedIncidence Vs Bs] (j₁ j₂ : Fin Bs.length) :
    matInterNum (incMatOf R Vs Bs) j₁ j₂ = interSize Bs[j₁] Bs[j₂] := by
  have hmem : Bs[j₁] ∈ Bs := List.getElem_mem j₁.isLt
  rw [matInterNum_def, ← card_filter_mem_inter_eq_interSize (Vs := Vs) (Bs := Bs)
    (B₂ := Bs[j₂]) hmem]
  exact congrArg Finset.card (Finset.ext fun i ↦ by simp)

private lemma incMatOf_mul_entry (S : Type*) [Semiring S] (Vs : List α) (Bs : List (Finset α))
    (i₁ i₂ : Fin Vs.length) (j₁ j₂ : Fin Bs.length)
    [Decidable (Vs[i₁] ∈ Bs[j₁] ∧ Vs[i₂] ∈ Bs[j₂])] :
    incMatOf S Vs Bs i₁ j₁ * incMatOf S Vs Bs i₂ j₂ =
      if Vs[i₁] ∈ Bs[j₁] ∧ Vs[i₂] ∈ Bs[j₂] then 1 else 0 := by
  split_ifs with h
  · rw [incMatOf_apply_of_mem h.1, incMatOf_apply_of_mem h.2, mul_one]
  · by_cases h₁ : Vs[i₁] ∈ Bs[j₁]
    · rw [incMatOf_apply_of_mem h₁, incMatOf_apply_of_notMem (fun h₂ ↦ h ⟨h₁, h₂⟩), mul_zero]
    · rw [incMatOf_apply_of_notMem h₁, zero_mul]

/-- Dot product of two columns of `incMatOf S Vs Bs` over a semiring equals
`interSize Bs[j₁] Bs[j₂]` cast to `S`. -/
theorem dotProduct_incMatOf_col (S : Type*) [Semiring S] {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] (j₁ j₂ : Fin Bs.length) :
    (incMatOf S Vs Bs).col j₁ ⬝ᵥ (incMatOf S Vs Bs).col j₂ = (interSize Bs[j₁] Bs[j₂] : S) := by
  classical
  rw [dotProduct]
  have hterm : ∀ i : Fin Vs.length,
      (incMatOf S Vs Bs).col j₁ i * (incMatOf S Vs Bs).col j₂ i =
        if Vs[i] ∈ Bs[j₁] ∧ Vs[i] ∈ Bs[j₂] then (1 : S) else 0 := fun i ↦ by
    simpa [Matrix.col_apply] using incMatOf_mul_entry S Vs Bs i i j₁ j₂
  simp_rw [hterm, Finset.sum_boole]
  have hmem : Bs[j₁] ∈ Bs := List.getElem_mem j₁.isLt
  rw [← card_filter_mem_inter_eq_interSize (Vs := Vs) (Bs := Bs) (B₂ := Bs[j₂]) hmem]

/-- Self dot product of column `j` of `incMatOf S Vs Bs` equals `Bs[j].card` in `S`. -/
@[grind =] theorem dotProduct_incMatOf_col_self (S : Type*) [Semiring S]
    {Vs : List α} {Bs : List (Finset α)} [IsOrderedIncidence Vs Bs] (j : Fin Bs.length) :
    (incMatOf S Vs Bs).col j ⬝ᵥ (incMatOf S Vs Bs).col j = (Bs[j].card : S) := by
  rw [dotProduct_incMatOf_col, interSize_self]

/-- Entry `(i₁, i₂)` of `incMatOf S Vs Bs * (incMatOf S Vs Bs)ᵀ` equals `pairIndex Bs Vs[i₁] Vs[i₂]`
cast to `S`. -/
theorem incMatOf_mul_transpose_apply (S : Type*) [Semiring S] (Vs : List α) (Bs : List (Finset α))
    (i₁ i₂ : Fin Vs.length) :
    (incMatOf S Vs Bs * (incMatOf S Vs Bs)ᵀ) i₁ i₂ = (pairIndex Bs Vs[i₁] Vs[i₂] : S) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin Bs.length,
      incMatOf S Vs Bs i₁ j * (incMatOf S Vs Bs)ᵀ j i₂ =
        if Vs[i₁] ∈ Bs[j] ∧ Vs[i₂] ∈ Bs[j] then (1 : S) else 0 := fun j ↦ by
    simpa [Matrix.transpose_apply] using incMatOf_mul_entry S Vs Bs i₁ i₂ j j
  simp_rw [hterm, Finset.sum_boole, pairIndex_def]

@[simp, grind =] theorem incMatOf_mul_transpose_diag (S : Type*) [Semiring S]
    (Vs : List α) (Bs : List (Finset α)) (i : Fin Vs.length) :
    (incMatOf S Vs Bs * (incMatOf S Vs Bs)ᵀ) i i = (repNumber Bs Vs[i] : S) := by
  rw [incMatOf_mul_transpose_apply, pairIndex_self]

/-- Entry `(j₁, j₂)` of `(incMatOf S Vs Bs)ᵀ * incMatOf S Vs Bs` equals `interSize Bs[j₁] Bs[j₂]`
cast to `S`. -/
theorem incMatOf_transpose_mul_apply (S : Type*) [Semiring S] {Vs : List α} {Bs : List (Finset α)}
    [IsOrderedIncidence Vs Bs] (j₁ j₂ : Fin Bs.length) :
    ((incMatOf S Vs Bs)ᵀ * incMatOf S Vs Bs) j₁ j₂ = (interSize Bs[j₁] Bs[j₂] : S) := by
  rw [Matrix.mul_apply]; exact dotProduct_incMatOf_col S j₁ j₂

private lemma mem_of_incMatOf_col_eq {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} [IsOrderedIncidence Vs Bs] {j₁ j₂ : Fin Bs.length}
    (hcol : (incMatOf R Vs Bs).col j₁ = (incMatOf R Vs Bs).col j₂) {x : α} (hx : x ∈ Bs[j₁]) :
    x ∈ Bs[j₂] := by
  obtain ⟨i, hi, hxi⟩ := List.mem_iff_getElem.mp
    (IsOrderedIncidence.mem_points_of_mem (Vs := Vs) (List.getElem_mem j₁.isLt) hx)
  have h1 : (incMatOf R Vs Bs).col j₁ ⟨i, hi⟩ = 1 := incMatOf_apply_of_mem (by simpa [hxi] using hx)
  rw [hcol, Matrix.col_apply, incMatOf_apply_eq_one_iff] at h1; simpa [hxi] using h1

/-- In an ordered incidence system over a scalar with `1 ≠ 0`, column injectivity of
`incMatOf R Vs Bs` is equivalent to `Bs.Nodup`. -/
theorem col_injective_incMatOf_iff {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    {Vs : List α} {Bs : List (Finset α)} [IsOrderedIncidence Vs Bs] :
    Function.Injective (incMatOf R Vs Bs).col ↔ Bs.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj j₁ j₂ hBs; apply hinj; ext i; simp only [Matrix.col_apply]
    by_cases h : Vs[i] ∈ Bs[j₁]
    · rw [incMatOf_apply_of_mem h, incMatOf_apply_of_mem (by simpa [hBs] using h)]
    · rw [incMatOf_apply_of_notMem h, incMatOf_apply_of_notMem (by simpa [hBs] using h)]
  · intro hget j₁ j₂ hcol; apply hget; ext x
    exact ⟨mem_of_incMatOf_col_eq hcol, mem_of_incMatOf_col_eq hcol.symm⟩

end Matrices

end Papers.arxiv_2207_02728

end
