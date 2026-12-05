module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sviatlana Kniahnitskaya, Michele Ortiz,
   Olivia Ramirez, Katharine Shultis, Hays Whitlatch, "Counting Power Domination Sets in
   Complete m-ary Trees", arXiv:2201.09111, https://arxiv.org/abs/2201.09111. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PowerDomination.Basic
public import PaperLib.Combinatorics.PowerDomination.CompleteMaryTree

/-!
# Type I / Type II / Type 0 Classification and Base-Height Evaluations

Foundational definitions, stem-transfer lemmas, and base-height evaluations ($h = 0$ and $h = 1$)
for counting power dominating sets in complete $m$-ary trees $T_{m,h}$ and extended complete
$m$-ary trees $T^+_{m,h}$, formalized from Kniahnitskaya, Ortiz, Ramirez, Shultis, and Whitlatch,
"Counting Power Domination Sets in Complete $m$-ary Trees" (`arXiv:2201.09111`).

## Main declarations

- **Integer binomial**: `Papers.arxiv_2201_09111.chooseInt` with `chooseInt_def`,
  `chooseInt_ofNat`, `chooseInt_of_neg`, and `chooseInt_eq_zero_of_lt`.
- **Subset classification on $T^+_{m,h}$**: `Papers.arxiv_2201_09111.IsTypeI`,
  `Papers.arxiv_2201_09111.IsTypeII`, `Papers.arxiv_2201_09111.IsTypeZero`, trichotomy and
  disjointness lemmas, and finite subset counts `Papers.arxiv_2201_09111.typeIFinsets`,
  `Papers.arxiv_2201_09111.typeIIFinsets`, `Papers.arxiv_2201_09111.exitCount` ($E_{m,h}^k$),
  and `Papers.arxiv_2201_09111.helpCount` ($H_{m,h}^k$).
- **Stem absorption and downward subtree transfer**:
  `Papers.arxiv_2201_09111.powerDomClosure_insert_none_insert_root`,
  `Papers.arxiv_2201_09111.isPowerDominatingSet_extSubtree_of_ext`, and
  `Papers.arxiv_2201_09111.isPowerDominatingSet_subtree_of_complete`, together with `Finset`
  branch non-Type-0 corollaries.
- **Base-height evaluations**: height-$0$ classifications and `helpCount_zero` / `exitCount_zero`,
  height-$1$ characterizations `isTypeI_one_iff` / `isTypeII_one_iff`, exact counts
  `helpCount_one` / `exitCount_one`, and the height-$1$ Type II closure and root-neighborhood
  remainder formulas.

## Source correspondence

Corresponds to `main.tex` (, ,
lines 137–271):
- Definition 3 (lines 140–148): `IsTypeI`, `IsTypeII`, `IsTypeZero`, `typeIFinsets`,
  `typeIIFinsets`, `exitCount`, `helpCount`.
- Proposition 1 (, lines 158–170):
  `powerDomClosure_insert_none_insert_root`, `isPowerDominatingSet_extSubtree_of_ext`,
  `isPowerDominatingSet_subtree_of_complete`, `isTypeI_or_isTypeII_branch_of_ext`,
  `isTypeI_or_isTypeII_branch_of_complete`.
- Observation 1 (lines 202–219): `isTypeI_zero_iff`, `isTypeII_zero_iff`, `helpCount_zero`,
  `exitCount_zero`.
- Lemma 2 (, lines 220–236): `isTypeI_one_iff`, `isTypeII_one_iff`,
  `helpCount_one`, `exitCount_one`.
- Corollary 1 (first part, lines 237–241): `powerDomClosure_one_of_isTypeII`,
  `powerDomClosure_one_of_isTypeII_mem`, `closedNeighborSet_root_sdiff_powerDomClosure_one`,
  `closedNeighborSet_root_sdiff_powerDomClosure_one_mem`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_09111

open SimpleGraph

/-! ### 1. Guarded Integer Binomial -/

section ChooseInt

/-- Guarded integer binomial coefficient $\binom{n}{k}$, returning `n.choose k.toNat` when
`0 ≤ k` and `0` when `k < 0`. -/
def chooseInt (n : ℕ) (k : ℤ) : ℕ :=
  if _ : 0 ≤ k then n.choose k.toNat else 0

lemma chooseInt_def (n : ℕ) (k : ℤ) :
    chooseInt n k = if _ : 0 ≤ k then n.choose k.toNat else 0 := rfl

@[simp]
lemma chooseInt_ofNat (n k : ℕ) : chooseInt n (k : ℤ) = n.choose k := by
  rw [chooseInt_def]; split_ifs with h
  · rw [Int.toNat_natCast]
  · exact absurd (Int.natCast_nonneg k) h

@[simp]
lemma chooseInt_zero_right (n : ℕ) : chooseInt n 0 = 1 := by simpa using chooseInt_ofNat n 0

@[simp]
lemma chooseInt_of_neg (n : ℕ) {k : ℤ} (hk : k < 0) : chooseInt n k = 0 := by
  rw [chooseInt_def]; split_ifs with h
  · exact absurd hk (not_lt_of_ge h)
  · rfl

lemma chooseInt_eq_zero_of_lt {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : chooseInt n k = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (Int.natCast_nonneg n) hk.le)
  rw [chooseInt_ofNat]; exact Nat.choose_eq_zero_of_lt (Int.ofNat_lt.mp hk)

end ChooseInt

/-! ### 2. Type I / Type II / Type 0 Classification on $T^+_{m,h}$ -/

section Classification

/-- A stem-avoiding subset `S` of the extended complete `m`-ary tree `extCompleteMaryTree m h`
is **Type I** if `S` itself is a power dominating set. -/
def IsTypeI (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) : Prop :=
  none ∉ S ∧ (extCompleteMaryTree m h).IsPowerDominatingSet S

lemma isTypeI_def (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeI m h S = (none ∉ S ∧ (extCompleteMaryTree m h).IsPowerDominatingSet S) := rfl

@[simp, grind =]
lemma isTypeI_iff (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeI m h S ↔ none ∉ S ∧ (extCompleteMaryTree m h).IsPowerDominatingSet S := Iff.rfl

/-- A stem-avoiding subset `S` of the extended complete `m`-ary tree `extCompleteMaryTree m h`
is **Type II** if `S` is not a power dominating set, while `insert none S` is a power dominating
set. -/
def IsTypeII (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) : Prop :=
  none ∉ S ∧ ¬ (extCompleteMaryTree m h).IsPowerDominatingSet S ∧
    (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S)

lemma isTypeII_def (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeII m h S =
      (none ∉ S ∧ ¬ (extCompleteMaryTree m h).IsPowerDominatingSet S ∧
        (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S)) := rfl

@[simp, grind =]
lemma isTypeII_iff (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeII m h S ↔
      none ∉ S ∧ ¬ (extCompleteMaryTree m h).IsPowerDominatingSet S ∧
        (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S) := Iff.rfl

/-- A stem-avoiding subset `S` of the extended complete `m`-ary tree `extCompleteMaryTree m h`
is **Type 0** if it is neither Type I nor Type II. -/
def IsTypeZero (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) : Prop :=
  none ∉ S ∧ ¬ IsTypeI m h S ∧ ¬ IsTypeII m h S

lemma isTypeZero_def (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeZero m h S = (none ∉ S ∧ ¬ IsTypeI m h S ∧ ¬ IsTypeII m h S) := rfl

@[simp, grind =]
lemma isTypeZero_iff (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeZero m h S ↔ none ∉ S ∧ ¬ IsTypeI m h S ∧ ¬ IsTypeII m h S := Iff.rfl

lemma IsTypeI.notMem_none {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeI m h S) : none ∉ S := hS.1
lemma IsTypeI.isPowerDominatingSet {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeI m h S) : (extCompleteMaryTree m h).IsPowerDominatingSet S := hS.2
lemma IsTypeI.isPowerDominatingSet_insert {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeI m h S) : (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S) :=
  hS.2.mono (Set.subset_insert none S)
lemma IsTypeII.notMem_none {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) : none ∉ S := hS.1
lemma IsTypeII.not_isPowerDominatingSet {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) : ¬ (extCompleteMaryTree m h).IsPowerDominatingSet S := hS.2.1
lemma IsTypeII.isPowerDominatingSet_insert {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) : (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S) := hS.2.2
lemma IsTypeZero.notMem_none {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeZero m h S) : none ∉ S := hS.1
lemma IsTypeZero.not_isTypeI {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeZero m h S) : ¬ IsTypeI m h S := hS.2.1
lemma IsTypeZero.not_isTypeII {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeZero m h S) : ¬ IsTypeII m h S := hS.2.2
lemma IsTypeI.not_isTypeII {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeI m h S) : ¬ IsTypeII m h S := fun hII ↦ hII.2.1 hS.2
lemma IsTypeI.not_isTypeZero {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeI m h S) : ¬ IsTypeZero m h S := fun h0 ↦ h0.2.1 hS
lemma IsTypeII.not_isTypeI {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) : ¬ IsTypeI m h S := fun hI ↦ hS.2.1 hI.2
lemma IsTypeII.not_isTypeZero {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeII m h S) : ¬ IsTypeZero m h S := fun h0 ↦ h0.2.2 hS

/-- A stem-avoiding subset is Type 0 iff adding the stem `none` still fails to power-dominate
`extCompleteMaryTree m h`. -/
theorem isTypeZero_iff_not_pds_insert (m h : ℕ) (S : Set (Option (CompleteMaryVert m h))) :
    IsTypeZero m h S ↔
      none ∉ S ∧ ¬ (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S) := by
  refine ⟨fun ⟨hnone, hnI, hnII⟩ ↦ ⟨hnone, fun hins ↦ ?_⟩, fun ⟨hnone, hnins⟩ ↦
    ⟨hnone, fun hI ↦ hnins hI.isPowerDominatingSet_insert,
      fun hII ↦ hnins hII.isPowerDominatingSet_insert⟩⟩
  exact (em ((extCompleteMaryTree m h).IsPowerDominatingSet S)).elim
    (fun hS ↦ hnI ⟨hnone, hS⟩) (fun hS ↦ hnII ⟨hnone, hS, hins⟩)

lemma IsTypeZero.not_isPowerDominatingSet {m h : ℕ} {S : Set (Option (CompleteMaryVert m h))}
    (hS : IsTypeZero m h S) : ¬ (extCompleteMaryTree m h).IsPowerDominatingSet S :=
  fun hpds ↦ hS.2.1 ⟨hS.1, hpds⟩

lemma IsTypeZero.not_isPowerDominatingSet_insert {m h : ℕ}
    {S : Set (Option (CompleteMaryVert m h))} (hS : IsTypeZero m h S) :
    ¬ (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S) :=
  ((isTypeZero_iff_not_pds_insert m h S).mp hS).2

/-- Trichotomy for stem-avoiding subsets of `extCompleteMaryTree m h`. -/
theorem isTypeI_or_isTypeII_or_isTypeZero (m h : ℕ) {S : Set (Option (CompleteMaryVert m h))}
    (hS : none ∉ S) : IsTypeI m h S ∨ IsTypeII m h S ∨ IsTypeZero m h S :=
  (em (IsTypeI m h S)).elim Or.inl fun hI ↦
    (em (IsTypeII m h S)).elim (fun hII ↦ Or.inr (Or.inl hII))
      (fun hII ↦ Or.inr (Or.inr ⟨hS, hI, hII⟩))

/-- A stem-avoiding subset is Type I or Type II iff inserting the stem `none` yields a power
dominating set of `extCompleteMaryTree m h`. -/
theorem isTypeI_or_isTypeII_iff_pds_insert (m h : ℕ) {S : Set (Option (CompleteMaryVert m h))}
    (hS : none ∉ S) :
    IsTypeI m h S ∨ IsTypeII m h S ↔
      (extCompleteMaryTree m h).IsPowerDominatingSet (insert none S) :=
  ⟨fun h ↦ h.elim IsTypeI.isPowerDominatingSet_insert IsTypeII.isPowerDominatingSet_insert,
    fun hins ↦ (em ((extCompleteMaryTree m h).IsPowerDominatingSet S)).elim
      (fun hpds ↦ Or.inl ⟨hS, hpds⟩) (fun hpds ↦ Or.inr ⟨hS, hpds, hins⟩)⟩

end Classification

/-! ### 3. Counts $E_{m,h}^k$ and $H_{m,h}^k$ -/

section Counts

/-- The finset of all Type I subsets of `extCompleteMaryTree m h` of integer size `k`. -/
noncomputable def typeIFinsets (m h : ℕ) (k : ℤ) :
    Finset (Finset (Option (CompleteMaryVert m h))) := by
  classical
  exact Finset.univ.filter fun S : Finset (Option (CompleteMaryVert m h)) ↦
    IsTypeI m h (S : Set (Option (CompleteMaryVert m h))) ∧ (S.card : ℤ) = k

@[simp, grind =]
lemma mem_typeIFinsets (m h : ℕ) (k : ℤ) (S : Finset (Option (CompleteMaryVert m h))) :
    S ∈ typeIFinsets m h k ↔
      IsTypeI m h (S : Set (Option (CompleteMaryVert m h))) ∧ (S.card : ℤ) = k := by
  classical simp [typeIFinsets]

/-- The finset of all Type II subsets of `extCompleteMaryTree m h` of integer size `k`. -/
noncomputable def typeIIFinsets (m h : ℕ) (k : ℤ) :
    Finset (Finset (Option (CompleteMaryVert m h))) := by
  classical
  exact Finset.univ.filter fun S : Finset (Option (CompleteMaryVert m h)) ↦
    IsTypeII m h (S : Set (Option (CompleteMaryVert m h))) ∧ (S.card : ℤ) = k

@[simp, grind =]
lemma mem_typeIIFinsets (m h : ℕ) (k : ℤ) (S : Finset (Option (CompleteMaryVert m h))) :
    S ∈ typeIIFinsets m h k ↔
      IsTypeII m h (S : Set (Option (CompleteMaryVert m h))) ∧ (S.card : ℤ) = k := by
  classical simp [typeIIFinsets]

/-- The count $E_{m,h}^k$ of Type I subsets of `extCompleteMaryTree m h` of size `k`. -/
noncomputable def exitCount (m h : ℕ) (k : ℤ) : ℕ :=
  (typeIFinsets m h k).card

lemma exitCount_def (m h : ℕ) (k : ℤ) : exitCount m h k = (typeIFinsets m h k).card := rfl

/-- The count $H_{m,h}^k$ of Type II subsets of `extCompleteMaryTree m h` of size `k`. -/
noncomputable def helpCount (m h : ℕ) (k : ℤ) : ℕ :=
  (typeIIFinsets m h k).card

lemma helpCount_def (m h : ℕ) (k : ℤ) : helpCount m h k = (typeIIFinsets m h k).card := rfl

lemma typeIFinsets_of_neg {m h : ℕ} {k : ℤ} (hk : k < 0) : typeIFinsets m h k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have hc := ((mem_typeIFinsets m h k S).mp hS).2
  omega

lemma typeIIFinsets_of_neg {m h : ℕ} {k : ℤ} (hk : k < 0) : typeIIFinsets m h k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  have hc := ((mem_typeIIFinsets m h k S).mp hS).2
  omega

@[simp]
lemma exitCount_of_neg (m h : ℕ) {k : ℤ} (hk : k < 0) : exitCount m h k = 0 := by
  rw [exitCount_def, typeIFinsets_of_neg hk, Finset.card_empty]

@[simp]
lemma helpCount_of_neg (m h : ℕ) {k : ℤ} (hk : k < 0) : helpCount m h k = 0 := by
  rw [helpCount_def, typeIIFinsets_of_neg hk, Finset.card_empty]

private lemma card_eq_natCard_of_mem_iff {α : Type*} (s : Finset α)
    (q : α → Prop) (hsq : ∀ a, a ∈ s ↔ q a) :
    s.card = Nat.card {a : α // q a} := by
  rw [← Fintype.card_coe s, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ⟨a, ha⟩ ↦ ⟨a, (hsq a).mp ha⟩
      invFun := fun ⟨a, ha⟩ ↦ ⟨a, (hsq a).mpr ha⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

lemma exitCount_ofNat (m h k : ℕ) :
    exitCount m h (k : ℤ) =
      Nat.card {S : Finset (Option (CompleteMaryVert m h)) //
        IsTypeI m h (S : Set (Option (CompleteMaryVert m h))) ∧ S.card = k} :=
  card_eq_natCard_of_mem_iff (typeIFinsets m h (k : ℤ)) _ fun S ↦ by simp

lemma helpCount_ofNat (m h k : ℕ) :
    helpCount m h (k : ℤ) =
      Nat.card {S : Finset (Option (CompleteMaryVert m h)) //
        IsTypeII m h (S : Set (Option (CompleteMaryVert m h))) ∧ S.card = k} :=
  card_eq_natCard_of_mem_iff (typeIIFinsets m h (k : ℤ)) _ fun S ↦ by simp

lemma exitCount_eq_card_filter_powerDominatingSetsOfCard (m h k : ℕ) :
    exitCount m h (k : ℤ) =
      (((extCompleteMaryTree m h).powerDominatingSetsOfCard k).filter fun S ↦ none ∉ S).card := by
  rw [exitCount_def]
  congr 1; ext S
  simp only [mem_typeIFinsets, isTypeI_iff, Finset.mem_filter,
    SimpleGraph.mem_powerDominatingSetsOfCard, Nat.cast_inj]
  tauto

end Counts

/-! ### 4. Stem Neighborhood Absorption and Downward Subtree Transfer -/

section SubtreeTransfer

/-- Adding the stem `none` to a set already containing `some (completeMaryRoot m h)` does not
change its closed neighborhood in `extCompleteMaryTree m h`. -/
lemma setClosedNeighborSet_insert_none_insert_root (m h : ℕ)
    (S : Set (Option (CompleteMaryVert m h))) :
    (extCompleteMaryTree m h).setClosedNeighborSet
        (insert none (insert (some (completeMaryRoot m h)) S)) =
      (extCompleteMaryTree m h).setClosedNeighborSet
        (insert (some (completeMaryRoot m h)) S) := by
  ext x
  simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_insert_iff]
  refine ⟨?_, fun hmem ↦ hmem.imp Or.inr fun ⟨v, hv, hadj⟩ ↦ ⟨v, Or.inr hv, hadj⟩⟩
  rintro ((rfl | hmem) | ⟨v, (rfl | hv), hadj⟩)
  · exact Or.inr ⟨_, Or.inl rfl, (extCompleteMaryTree_adj_some_none m h _).mpr rfl⟩
  · exact Or.inl hmem
  · obtain rfl := (extCompleteMaryTree_stem_unique_adj m h x).mp hadj
    exact Or.inl (Or.inl rfl)
  · exact Or.inr ⟨v, hv, hadj⟩

/-- Adding the stem `none` to a set already containing `some (completeMaryRoot m h)` does not
change its power domination closure in `extCompleteMaryTree m h`. -/
theorem powerDomClosure_insert_none_insert_root (m h : ℕ)
    (S : Set (Option (CompleteMaryVert m h))) :
    (extCompleteMaryTree m h).powerDomClosure
        (insert none (insert (some (completeMaryRoot m h)) S)) =
      (extCompleteMaryTree m h).powerDomClosure
        (insert (some (completeMaryRoot m h)) S) := by
  rw [powerDomClosure_def, setClosedNeighborSet_insert_none_insert_root, ← powerDomClosure_def]

/-- Downward subtree transfer for `extCompleteMaryTree m (h + 1)`: if `insert none S`
power-dominates `extCompleteMaryTree m (h + 1)`, then for each branch `i : Fin m`, the pullback
of `S` with the stem `none` inserted power-dominates `extCompleteMaryTree m h`. -/
theorem isPowerDominatingSet_extSubtree_of_ext (m h : ℕ)
    {S : Set (Option (CompleteMaryVert m (h + 1)))}
    (hS : (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet (insert none S)) (i : Fin m) :
    (extCompleteMaryTree m h).IsPowerDominatingSet
      (insert none ((extMarySubtreeEmbed m h i) ⁻¹' S)) := by
  have hpre : (extMarySubtreeEmbed m h i) ⁻¹' insert none S =
      (extMarySubtreeEmbed m h i) ⁻¹' S := Set.ext fun x ↦ by cases x <;> simp
  simpa [hpre] using
    hS.preimage_insert (extMarySubtreeEmbed m h i) none (extMarySubtreeEmbed_isolated_stem m h i)

private lemma insert_none_preimage_extMarySubtreeEmbed_eq (m h : ℕ)
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S) (i : Fin m) :
    insert none ((extMarySubtreeEmbed m h i) ⁻¹'
        (S : Set (Option (CompleteMaryVert m (h + 1))))) =
      insert none (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) := by
  ext x
  cases x with
  | none => simp
  | some v =>
    simp only [Set.mem_insert_iff, Set.mem_preimage, Finset.mem_coe, reduceCtorEq, false_or]
    exact (mem_finsetExtCompleteMaryNoStemSuccEquiv_snd m h ⟨S, hnone⟩ i v).symm

/-- If `insert none S` power-dominates `extCompleteMaryTree m (h + 1)` with `none ∉ S`, then
every branch trace in `finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩` is Type I or Type II
(never Type 0). -/
theorem isTypeI_or_isTypeII_branch_of_ext (m h : ℕ)
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S)
    (hS : (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet
      (insert none (S : Set (Option (CompleteMaryVert m (h + 1)))))) (i : Fin m) :
    IsTypeI m h (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) ∨
      IsTypeII m h (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) := by
  have hpds := isPowerDominatingSet_extSubtree_of_ext m h hS i
  rw [insert_none_preimage_extMarySubtreeEmbed_eq m h hnone i] at hpds
  exact (isTypeI_or_isTypeII_iff_pds_insert m h
    ((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).2).mpr hpds

theorem not_isTypeZero_branch_of_ext (m h : ℕ)
    {S : Finset (Option (CompleteMaryVert m (h + 1)))} (hnone : none ∉ S)
    (hS : (extCompleteMaryTree m (h + 1)).IsPowerDominatingSet
      (insert none (S : Set (Option (CompleteMaryVert m (h + 1)))))) (i : Fin m) :
    ¬ IsTypeZero m h (((finsetExtCompleteMaryNoStemSuccEquiv m h ⟨S, hnone⟩).2 i).1 :
        Set (Option (CompleteMaryVert m h))) :=
  (isTypeI_or_isTypeII_branch_of_ext m h hnone hS i).elim
    IsTypeI.not_isTypeZero IsTypeII.not_isTypeZero

/-- Downward subtree transfer for `completeMaryTree m (h + 1)`: if `S` power-dominates
`completeMaryTree m (h + 1)`, then for each branch `i : Fin m`, the pullback of `S` with the
stem `none` inserted power-dominates `extCompleteMaryTree m h`. -/
theorem isPowerDominatingSet_subtree_of_complete (m h : ℕ)
    {S : Set (CompleteMaryVert m (h + 1))}
    (hS : (completeMaryTree m (h + 1)).IsPowerDominatingSet S) (i : Fin m) :
    (extCompleteMaryTree m h).IsPowerDominatingSet
      (insert none ((marySubtreeEmbed m h i) ⁻¹' S)) :=
  hS.preimage_insert (marySubtreeEmbed m h i) none (marySubtreeEmbed_isolated_stem m h i)

private lemma insert_none_preimage_marySubtreeEmbed_eq (m h : ℕ)
    (S : Finset (CompleteMaryVert m (h + 1))) (i : Fin m) :
    insert none ((marySubtreeEmbed m h i) ⁻¹' (S : Set (CompleteMaryVert m (h + 1)))) =
      insert none ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) := by
  ext x
  cases x with
  | none => simp
  | some v =>
    simp only [Set.mem_insert_iff, Set.mem_preimage, Finset.mem_coe, reduceCtorEq, false_or,
      marySubtreeEmbed_some, mem_finsetOptionSomeEquiv, mem_finsetCompleteMarySuccEquiv_snd]

/-- If `S` power-dominates `completeMaryTree m (h + 1)`, then every branch trace obtained via
`finsetCompleteMarySuccEquiv` and `finsetOptionSomeEquiv` is Type I or Type II (never Type 0). -/
theorem isTypeI_or_isTypeII_branch_of_complete (m h : ℕ)
    {S : Finset (CompleteMaryVert m (h + 1))}
    (hS : (completeMaryTree m (h + 1)).IsPowerDominatingSet (S : Set (CompleteMaryVert m (h + 1))))
    (i : Fin m) :
    IsTypeI m h ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) ∨
      IsTypeII m h ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) := by
  have hpds := isPowerDominatingSet_subtree_of_complete m h hS i
  rw [insert_none_preimage_marySubtreeEmbed_eq m h S i] at hpds
  exact (isTypeI_or_isTypeII_iff_pds_insert m h
    (none_notMem_finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i))).mpr hpds

theorem not_isTypeZero_branch_of_complete (m h : ℕ)
    {S : Finset (CompleteMaryVert m (h + 1))}
    (hS : (completeMaryTree m (h + 1)).IsPowerDominatingSet (S : Set (CompleteMaryVert m (h + 1))))
    (i : Fin m) :
    ¬ IsTypeZero m h ((finsetOptionSomeEquiv m h ((finsetCompleteMarySuccEquiv m h S).2 i)).1 :
        Set (Option (CompleteMaryVert m h))) :=
  (isTypeI_or_isTypeII_branch_of_complete m h hS i).elim
    IsTypeI.not_isTypeZero IsTypeII.not_isTypeZero

end SubtreeTransfer

/-! ### 5. Height-0 Base Evaluations -/

section HeightZero

private lemma eq_completeMaryRoot_zero (m : ℕ) (v : CompleteMaryVert m 0) :
    v = completeMaryRoot m 0 :=
  (completeMaryZeroEquiv m).injective (Subsingleton.elim _ _)

private lemma eq_singleton_or_empty_zero (m : ℕ)
    {S : Set (Option (CompleteMaryVert m 0))} (hnone : none ∉ S) :
    S = {some (completeMaryRoot m 0)} ∨ S = ∅ := by
  by_cases hmem : some (completeMaryRoot m 0) ∈ S
  · refine Or.inl (Set.ext fun x ↦ ?_)
    cases x with | none => simp [hnone] | some v => simp [eq_completeMaryRoot_zero m v, hmem]
  · refine Or.inr (Set.ext fun x ↦ ?_)
    cases x with | none => simp [hnone] | some v => simp [eq_completeMaryRoot_zero m v, hmem]

private lemma isPowerDominatingSet_extZero_singleton_root (m : ℕ) :
    (extCompleteMaryTree m 0).IsPowerDominatingSet {some (completeMaryRoot m 0)} := by
  refine IsDominatingSet.isPowerDominatingSet fun u hu ↦ ⟨some (completeMaryRoot m 0), rfl, ?_⟩
  cases u with
  | none => exact (extCompleteMaryTree_adj_none_some m 0 _).mpr rfl
  | some v => exact absurd (by rw [eq_completeMaryRoot_zero m v]; rfl) hu

private lemma isPowerDominatingSet_extZero_singleton_none (m : ℕ) :
    (extCompleteMaryTree m 0).IsPowerDominatingSet {none} := by
  refine IsDominatingSet.isPowerDominatingSet fun u hu ↦ ⟨none, rfl, ?_⟩
  cases u with
  | none => exact absurd rfl hu
  | some v =>
    rw [eq_completeMaryRoot_zero m v]
    exact (extCompleteMaryTree_adj_some_none m 0 _).mpr rfl

/-- Characterization of Type I sets on `extCompleteMaryTree m 0`. -/
theorem isTypeI_zero_iff (m : ℕ) (S : Set (Option (CompleteMaryVert m 0))) :
    IsTypeI m 0 S ↔ S = {some (completeMaryRoot m 0)} := by
  refine ⟨fun ⟨hnone, hpds⟩ ↦ ?_,
    fun hS ↦ hS ▸ ⟨by simp, isPowerDominatingSet_extZero_singleton_root m⟩⟩
  rcases eq_singleton_or_empty_zero m hnone with h | h
  · exact h
  · rw [h, SimpleGraph.isPowerDominatingSet_empty_iff] at hpds
    exact absurd hpds (not_isEmpty_of_nonempty _)

/-- Characterization of Type II sets on `extCompleteMaryTree m 0`. -/
theorem isTypeII_zero_iff (m : ℕ) (S : Set (Option (CompleteMaryVert m 0))) :
    IsTypeII m 0 S ↔ S = ∅ := by
  refine ⟨fun ⟨hnone, hnpds, _⟩ ↦ ?_, fun hS ↦ ?_⟩
  · rcases eq_singleton_or_empty_zero m hnone with h | h
    · exact absurd (h ▸ isPowerDominatingSet_extZero_singleton_root m) hnpds
    · exact h
  · subst hS
    refine ⟨by simp, ?_, by simpa using isPowerDominatingSet_extZero_singleton_none m⟩
    rw [SimpleGraph.isPowerDominatingSet_empty_iff]
    exact not_isEmpty_of_nonempty _

/-- No subset of `extCompleteMaryTree m 0` is Type 0. -/
theorem not_isTypeZero_zero (m : ℕ) (S : Set (Option (CompleteMaryVert m 0))) :
    ¬ IsTypeZero m 0 S := fun ⟨hnone, hnI, hnII⟩ ↦
  (eq_singleton_or_empty_zero m hnone).elim
    (fun h ↦ hnI ((isTypeI_zero_iff m S).mpr h))
    (fun h ↦ hnII ((isTypeII_zero_iff m S).mpr h))

/-- Finset characterization of Type I sets on `extCompleteMaryTree m 0`. -/
theorem isTypeI_zero_finset_iff (m : ℕ) (S : Finset (Option (CompleteMaryVert m 0))) :
    IsTypeI m 0 (S : Set (Option (CompleteMaryVert m 0))) ↔
      S = {some (completeMaryRoot m 0)} := by
  rw [isTypeI_zero_iff, ← Finset.coe_singleton, Finset.coe_inj]

/-- Finset characterization of Type II sets on `extCompleteMaryTree m 0`. -/
theorem isTypeII_zero_finset_iff (m : ℕ) (S : Finset (Option (CompleteMaryVert m 0))) :
    IsTypeII m 0 (S : Set (Option (CompleteMaryVert m 0))) ↔ S = ∅ := by
  rw [isTypeII_zero_iff, ← Finset.coe_empty, Finset.coe_inj]

/-- Exact formula for $H_{m,0}^k$ at height `0`. -/
theorem helpCount_zero (m : ℕ) (k : ℤ) : helpCount m 0 k = if k = 0 then 1 else 0 := by
  rw [helpCount_def]
  split_ifs with hk
  · have hset : typeIIFinsets m 0 k = {∅} := by
      ext S; simp only [mem_typeIIFinsets, isTypeII_zero_finset_iff, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp [h, hk]⟩⟩
    rw [hset, Finset.card_singleton]
  · have hset : typeIIFinsets m 0 k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS; obtain ⟨hII, hc⟩ := (mem_typeIIFinsets m 0 k S).mp hS
      rw [isTypeII_zero_finset_iff] at hII; exact hk (by simpa [hII] using hc.symm)
    rw [hset, Finset.card_empty]

/-- Exact formula for $E_{m,0}^k$ at height `0`. -/
theorem exitCount_zero (m : ℕ) (k : ℤ) : exitCount m 0 k = if k = 1 then 1 else 0 := by
  rw [exitCount_def]
  split_ifs with hk
  · have hset : typeIFinsets m 0 k = {{some (completeMaryRoot m 0)}} := by
      ext S; simp only [mem_typeIFinsets, isTypeI_zero_finset_iff, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp [h, hk]⟩⟩
    rw [hset, Finset.card_singleton]
  · have hset : typeIFinsets m 0 k = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS; obtain ⟨hI, hc⟩ := (mem_typeIFinsets m 0 k S).mp hS
      rw [isTypeI_zero_finset_iff] at hI; exact hk (by simpa [hI] using hc.symm)
    rw [hset, Finset.card_empty]

end HeightZero

/-! ### 6. Height-1 Classifications, Counts, and Type II Neighborhood Remainder -/

section HeightOne

private lemma eq_root_or_exists_child_one (m : ℕ) (v : CompleteMaryVert m 1) :
    v = completeMaryRoot m 1 ∨
      ∃ i : Fin m, v = completeMaryChild i (completeMaryRoot m 0) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (completeMaryDepth_le m v) with h0 | h1
  · exact Or.inl ((completeMaryDepth_eq_zero_iff m).mp h0)
  · have hdist : (completeMaryTree m 1).dist (completeMaryRoot m 1) v = 1 := by
      rw [← vertexLength_def, vertexLength_completeMaryRoot, h1]
    obtain ⟨p, hp⟩ := (isTree_completeMaryTree m 1).connected.exists_walk_length_eq_dist
      (completeMaryRoot m 1) v
    rw [hdist] at hp
    cases p with
    | nil => simp at hp
    | @cons _ w _ hadj q =>
      cases q with
      | nil =>
        have hmem := (mem_neighborSet _ _ _).mpr hadj
        rw [neighborSet_completeMaryRoot_succ] at hmem
        exact Or.inr (by simpa [Set.mem_range, eq_comm] using hmem)
      | cons _ _ => simp at hp

private lemma extCompleteMaryTree_one_adj_child_iff (m : ℕ) (i : Fin m)
    (x : Option (CompleteMaryVert m 1)) :
    (extCompleteMaryTree m 1).Adj (some (completeMaryChild i (completeMaryRoot m 0))) x ↔
      x = some (completeMaryRoot m 1) := by
  cases x with
  | none => rw [extCompleteMaryTree_adj_some_none]; simp
  | some v =>
    rw [extCompleteMaryTree_adj_some_some]
    rcases eq_root_or_exists_child_one m v with rfl | ⟨j, rfl⟩ <;> simp

private lemma closedNeighborSet_extOne_root (m : ℕ) :
    (extCompleteMaryTree m 1).closedNeighborSet (some (completeMaryRoot m 1)) = Set.univ := by
  ext x
  simp only [Set.mem_univ, iff_true, SimpleGraph.mem_closedNeighborSet]
  cases x with
  | none => exact Or.inr ((extCompleteMaryTree_adj_some_none m 1 _).mpr rfl)
  | some v =>
    rcases eq_root_or_exists_child_one m v with rfl | ⟨i, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ((extCompleteMaryTree_adj_some_some m 1 _ _).mpr
        ((completeMaryTree_adj_root_child m 0 i _).mpr rfl))

private lemma adj_extOne_root_of_ne {m : ℕ} {c : Option (CompleteMaryVert m 1)}
    (hc : c ≠ some (completeMaryRoot m 1)) :
    (extCompleteMaryTree m 1).Adj (some (completeMaryRoot m 1)) c := by
  have hmem : c ∈ (extCompleteMaryTree m 1).closedNeighborSet (some (completeMaryRoot m 1)) := by
    rw [closedNeighborSet_extOne_root]; trivial
  exact ((SimpleGraph.mem_closedNeighborSet _ _ _).mp hmem).resolve_left hc

private lemma zeroForcingStep_sdiff_pair_eq_self (m : ℕ) {a b : Option (CompleteMaryVert m 1)}
    (hab : a ≠ b) (ha : a ≠ some (completeMaryRoot m 1)) (hb : b ≠ some (completeMaryRoot m 1)) :
    (extCompleteMaryTree m 1).zeroForcingStep (Set.univ \ {a, b}) = Set.univ \ {a, b} := by
  refine Set.Subset.antisymm ?_ ((extCompleteMaryTree m 1).subset_zeroForcingStep _)
  rintro x (hx | ⟨u, _, hxA, hadj, huniq⟩)
  · exact hx
  · exfalso
    have hxab : x = a ∨ x = b := by by_contra h; exact hxA ⟨trivial, h⟩
    cases u with
    | none =>
      have hxr := (extCompleteMaryTree_stem_unique_adj m 1 x).mp hadj
      rcases hxab with rfl | rfl <;> exact absurd hxr (by assumption)
    | some v =>
      rcases eq_root_or_exists_child_one m v with rfl | ⟨i, rfl⟩
      · exact hab ((huniq a (adj_extOne_root_of_ne ha) (by simp)).trans
          (huniq b (adj_extOne_root_of_ne hb) (by simp)).symm)
      · have hxr := (extCompleteMaryTree_one_adj_child_iff m i x).mp hadj
        rcases hxab with rfl | rfl <;> exact absurd hxr (by assumption)

private lemma not_isPowerDominatingSet_insert_none_of_two_children (m : ℕ)
    {S : Set (Option (CompleteMaryVert m 1))} (hroot : some (completeMaryRoot m 1) ∉ S)
    {i j : Fin m} (hij : i ≠ j)
    (hi : some (completeMaryChild i (completeMaryRoot m 0)) ∉ S)
    (hj : some (completeMaryChild j (completeMaryRoot m 0)) ∉ S) :
    ¬ (extCompleteMaryTree m 1).IsPowerDominatingSet (insert none S) := by
  let A : Set (Option (CompleteMaryVert m 1)) :=
    Set.univ \ {some (completeMaryChild i (completeMaryRoot m 0)),
      some (completeMaryChild j (completeMaryRoot m 0))}
  have hsub : (extCompleteMaryTree m 1).setClosedNeighborSet (insert none S) ⊆ A := by
    intro x hx
    simp only [A, Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
      true_and]
    push Not
    rcases (SimpleGraph.mem_setClosedNeighborSet _ _ _).mp hx with (rfl | hmem) | ⟨w, hw, hadj⟩
    · exact ⟨by simp, by simp⟩
    · exact ⟨fun hxi ↦ hi (hxi ▸ hmem), fun hxj ↦ hj (hxj ▸ hmem)⟩
    · constructor <;> intro hx' <;>
        have hwr := (extCompleteMaryTree_one_adj_child_iff m _ w).mp (hx' ▸ hadj.symm) <;>
        exact (hwr ▸ hw).elim (fun h ↦ by simp at h) hroot
  have hne : A ≠ Set.univ := fun hEq ↦ by
    have hmem := hEq ▸ Set.mem_univ (some (completeMaryChild i (completeMaryRoot m 0)))
    simp [A] at hmem
  exact SimpleGraph.not_isPowerDominatingSet_of_zeroForcingStep_eq hsub
    (zeroForcingStep_sdiff_pair_eq_self m (by simp [hij]) (by simp) (by simp)) hne

private lemma isPowerDominatingSet_of_univ_sdiff_singleton {V : Type*} (G : SimpleGraph V)
    {S : Set V} {x y : V} (hadj : G.Adj x y) (hxy : x ≠ y)
    (hstep0 : ∀ z : V, z ≠ y → z ∈ G.powerDomStep S 0) :
    G.IsPowerDominatingSet S := by
  refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
  by_cases hzy : z = y
  · subst hzy
    by_cases hy0 : z ∈ G.powerDomStep S 0
    · exact G.powerDomStep_subset_powerDomClosure S 0 hy0
    · refine G.powerDomStep_subset_powerDomClosure S 1 ?_
      rw [SimpleGraph.powerDomStep_succ, SimpleGraph.mem_zeroForcingStep]
      exact Or.inr ⟨x, hstep0 x hxy, hy0, hadj, fun w _ hwnot ↦
        by_contra fun hwy ↦ hwnot (hstep0 w hwy)⟩
  · exact G.powerDomStep_subset_powerDomClosure S 0 (hstep0 z hzy)

private lemma setClosedNeighborSet_extOne_of_unique (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hnone : none ∉ S)
    (hroot : some (completeMaryRoot m 1) ∉ S) {i : Fin m}
    (hi : some (completeMaryChild i (completeMaryRoot m 0)) ∉ S)
    (huniq : ∀ j : Fin m, some (completeMaryChild j (completeMaryRoot m 0)) ∉ S → j = i) :
    (extCompleteMaryTree m 1).setClosedNeighborSet S =
      Set.univ \ {none, some (completeMaryChild i (completeMaryRoot m 0))} := by
  obtain ⟨j, hji⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h0 : (⟨0, by omega⟩ : Fin m) = i
    · exact ⟨⟨1, by omega⟩, fun h1 ↦ by simp [Fin.ext_iff] at h0 h1; omega⟩
    · exact ⟨⟨0, by omega⟩, h0⟩
  have hjS := by_contra fun hjnot ↦ hji (huniq j hjnot)
  ext x
  simp only [SimpleGraph.mem_setClosedNeighborSet, Set.mem_sdiff, Set.mem_univ,
    Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
  push Not
  cases x with
  | none =>
    exact ⟨fun h ↦ h.elim (fun hm ↦ absurd hm hnone)
      fun ⟨v, hvS, hadj⟩ ↦ absurd ((extCompleteMaryTree_stem_unique_adj m 1 v).mp hadj.symm ▸ hvS)
        hroot, fun h ↦ absurd rfl h.1⟩
  | some v =>
    rcases eq_root_or_exists_child_one m v with rfl | ⟨k, rfl⟩
    · exact ⟨fun _ ↦ ⟨by simp, by simp⟩, fun _ ↦ Or.inr ⟨_, hjS,
        (extCompleteMaryTree_adj_some_some m 1 _ _).mpr
          ((completeMaryTree_adj_child_root m 0 j _).mpr rfl)⟩⟩
    · by_cases hki : k = i
      · subst hki
        exact ⟨fun h ↦ h.elim (fun hm ↦ absurd hm hi)
          fun ⟨w, hwS, hadj⟩ ↦ absurd ((extCompleteMaryTree_one_adj_child_iff m k w).mp hadj.symm
            ▸ hwS) hroot, fun ⟨_, hne⟩ ↦ absurd rfl hne⟩
      · exact ⟨fun _ ↦ ⟨by simp, by simp [hki]⟩,
          fun _ ↦ Or.inl (by_contra fun hknot ↦ hki (huniq k hknot))⟩

/-- Exact power domination closure on `extCompleteMaryTree m 1` when `none` and the root are
outside `S` and a unique root child is omitted from `S`. -/
lemma powerDomClosure_one_eq_sdiff_of_unique (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hnone : none ∉ S)
    (hroot : some (completeMaryRoot m 1) ∉ S) {i : Fin m}
    (hi : some (completeMaryChild i (completeMaryRoot m 0)) ∉ S)
    (huniq : ∀ j : Fin m, some (completeMaryChild j (completeMaryRoot m 0)) ∉ S → j = i) :
    (extCompleteMaryTree m 1).powerDomClosure S =
      Set.univ \ {none, some (completeMaryChild i (completeMaryRoot m 0))} := by
  have hnb := setClosedNeighborSet_extOne_of_unique m hm hnone hroot hi huniq
  exact Set.Subset.antisymm
    ((extCompleteMaryTree m 1).powerDomClosure_subset_of_zeroForcingStep_eq hnb.subset
      (zeroForcingStep_sdiff_pair_eq_self m (by simp) (by simp) (by simp)))
    (hnb ▸ (extCompleteMaryTree m 1).setClosedNeighborSet_subset_powerDomClosure S)

private lemma not_isPowerDominatingSet_of_unique_one (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hnone : none ∉ S)
    (hroot : some (completeMaryRoot m 1) ∉ S) {i : Fin m}
    (hi : some (completeMaryChild i (completeMaryRoot m 0)) ∉ S)
    (huniq : ∀ j : Fin m, some (completeMaryChild j (completeMaryRoot m 0)) ∉ S → j = i) :
    ¬ (extCompleteMaryTree m 1).IsPowerDominatingSet S := fun hpds ↦ by
  have hmem : none ∈ (extCompleteMaryTree m 1).powerDomClosure S :=
    ((SimpleGraph.isPowerDominatingSet_iff _ _).mp hpds) ▸ Set.mem_univ _
  rw [powerDomClosure_one_eq_sdiff_of_unique m hm hnone hroot hi huniq] at hmem
  simp at hmem

/-- Exact characterization of Type I sets on `extCompleteMaryTree m 1` for `2 ≤ m`. -/
theorem isTypeI_one_iff (m : ℕ) (hm : 2 ≤ m) {S : Set (Option (CompleteMaryVert m 1))}
    (hS : none ∉ S) :
    IsTypeI m 1 S ↔
      some (completeMaryRoot m 1) ∈ S ∨
        ∀ i : Fin m, some (completeMaryChild i (completeMaryRoot m 0)) ∈ S := by
  refine ⟨fun hI ↦ ?_, fun hcond ↦ ⟨hS, ?_⟩⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hroot, i, hi⟩
    by_cases huniq : ∀ j : Fin m, some (completeMaryChild j (completeMaryRoot m 0)) ∉ S → j = i
    · exact not_isPowerDominatingSet_of_unique_one m hm hS hroot hi huniq hI.isPowerDominatingSet
    · push Not at huniq
      obtain ⟨j, hj, hji⟩ := huniq
      exact not_isPowerDominatingSet_insert_none_of_two_children m hroot (Ne.symm hji) hi hj
        hI.isPowerDominatingSet_insert
  · rcases hcond with hroot | hall
    · exact IsDominatingSet.isPowerDominatingSet fun u hu ↦ ⟨some (completeMaryRoot m 1), hroot,
        (adj_extOne_root_of_ne (fun h ↦ hu (by simp [h, hroot]))).symm⟩
    · refine isPowerDominatingSet_of_univ_sdiff_singleton (extCompleteMaryTree m 1)
        ((extCompleteMaryTree_adj_some_none m 1 _).mpr rfl) (by simp) fun x hx ↦ ?_
      rw [SimpleGraph.powerDomStep_zero, SimpleGraph.mem_setClosedNeighborSet]
      cases x with
      | none => exact absurd rfl hx
      | some v =>
        rcases eq_root_or_exists_child_one m v with rfl | ⟨i, rfl⟩
        · exact Or.inr ⟨_, hall ⟨0, by omega⟩, (extCompleteMaryTree_adj_some_some m 1 _ _).mpr
            ((completeMaryTree_adj_child_root m 0 ⟨0, by omega⟩ _).mpr rfl)⟩
        · exact Or.inl (hall i)

/-- Exact characterization of Type II sets on `extCompleteMaryTree m 1` for `2 ≤ m`. -/
theorem isTypeII_one_iff (m : ℕ) (hm : 2 ≤ m) {S : Set (Option (CompleteMaryVert m 1))}
    (hS : none ∉ S) :
    IsTypeII m 1 S ↔
      some (completeMaryRoot m 1) ∉ S ∧
        ∃! i : Fin m, some (completeMaryChild i (completeMaryRoot m 0)) ∉ S := by
  refine ⟨fun hII ↦ ?_, fun ⟨hroot, i, hi, huniq⟩ ↦
    ⟨hS, not_isPowerDominatingSet_of_unique_one m hm hS hroot hi huniq, ?_⟩⟩
  · have hnotI := hII.not_isTypeI
    rw [isTypeI_one_iff m hm hS] at hnotI
    push Not at hnotI
    rcases hnotI with ⟨hroot, i, hi⟩
    refine ⟨hroot, i, hi, fun j hj ↦ by_contra fun hji ↦ ?_⟩
    exact not_isPowerDominatingSet_insert_none_of_two_children m hroot (Ne.symm hji) hi hj
      hII.isPowerDominatingSet_insert
  · refine isPowerDominatingSet_of_univ_sdiff_singleton (extCompleteMaryTree m 1)
      ((extCompleteMaryTree_adj_some_some m 1 _ _).mpr
        ((completeMaryTree_adj_root_child m 0 i _).mpr rfl))
      (by simp) fun x hx ↦ ?_
    rw [SimpleGraph.powerDomStep_zero, SimpleGraph.mem_setClosedNeighborSet]
    cases x with
    | none => exact Or.inl (Set.mem_insert none S)
    | some v =>
      rcases eq_root_or_exists_child_one m v with rfl | ⟨j, rfl⟩
      · exact Or.inr ⟨none, Set.mem_insert none S,
          (extCompleteMaryTree_adj_none_some m 1 _).mpr rfl⟩
      · exact Or.inl (Or.inr (by_contra fun hjnot ↦ hx (by rw [huniq j hjnot])))

private def leafChildEmbed (m : ℕ) : Fin m ↪ Option (CompleteMaryVert m 1) where
  toFun i := some (completeMaryChild i (completeMaryRoot m 0))
  inj' _ _ h := by simp only [Option.some.injEq, completeMaryChild_inj] at h; exact h.1

@[simp]
private lemma leafChildEmbed_apply (m : ℕ) (i : Fin m) :
    leafChildEmbed m i = some (completeMaryChild i (completeMaryRoot m 0)) := rfl

private def helpSetOne (m : ℕ) (i : Fin m) : Finset (Option (CompleteMaryVert m 1)) :=
  (Finset.univ.erase i).map (leafChildEmbed m)

private lemma isTypeII_helpSetOne (m : ℕ) (hm : 2 ≤ m) (i : Fin m) :
    IsTypeII m 1 (helpSetOne m i : Set (Option (CompleteMaryVert m 1))) := by
  rw [isTypeII_one_iff m hm (by simp [helpSetOne])]
  refine ⟨by simp [helpSetOne], i, by simp [helpSetOne], fun j hj ↦ ?_⟩
  simpa [helpSetOne] using hj

private lemma eq_helpSetOne_of_isTypeII (m : ℕ) (hm : 2 ≤ m)
    {S : Finset (Option (CompleteMaryVert m 1))}
    (hS : IsTypeII m 1 (S : Set (Option (CompleteMaryVert m 1)))) :
    ∃ i : Fin m, S = helpSetOne m i := by
  have hnone : none ∉ S := hS.notMem_none
  obtain ⟨hroot, i, hi, huniq⟩ := (isTypeII_one_iff m hm hnone).mp hS
  refine ⟨i, Finset.ext fun x ↦ ?_⟩
  cases x with
  | none => simp [helpSetOne, hnone]
  | some v =>
    rcases eq_root_or_exists_child_one m v with rfl | ⟨j, rfl⟩
    · simpa [Finset.mem_coe, helpSetOne] using hroot
    · simp only [helpSetOne, Finset.mem_map, Finset.mem_erase, Finset.mem_univ,
        and_true, leafChildEmbed_apply, Option.some.injEq, completeMaryChild_inj,
        exists_eq_right]
      exact ⟨fun hjS hji ↦ hi (hji ▸ hjS), fun hji ↦ by_contra fun hjS ↦ hji (huniq j hjS)⟩

/-- Exact formula for $H_{m,1}^k$ at height `1` for `2 ≤ m`. -/
theorem helpCount_one (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    helpCount m 1 k = if k = (m : ℤ) - 1 then m else 0 := by
  rw [helpCount_def]
  have hcardOne : ∀ i : Fin m, (helpSetOne m i).card = m - 1 := fun i ↦ by
    rw [helpSetOne, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  split_ifs with hk
  · have hset : typeIIFinsets m 1 k = Finset.univ.image (helpSetOne m) := by
      ext S; simp only [mem_typeIIFinsets, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hS, _⟩ ↦ (eq_helpSetOne_of_isTypeII m hm hS).imp fun _ h ↦ h.symm, ?_⟩
      rintro ⟨i, rfl⟩; exact ⟨isTypeII_helpSetOne m hm i, by rw [hcardOne i, hk]; omega⟩
    rw [hset, Finset.card_image_of_injective _ fun i j hij ↦ ?_, Finset.card_fin]
    have hmem : some (completeMaryChild i (completeMaryRoot m 0)) ∉ helpSetOne m j :=
      hij ▸ by simp [helpSetOne]
    simpa [helpSetOne] using hmem
  · have hset : typeIIFinsets m 1 k = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      obtain ⟨hII, hc⟩ := (mem_typeIIFinsets m 1 k S).mp hS
      obtain ⟨i, rfl⟩ := eq_helpSetOne_of_isTypeII m hm hII
      rw [hcardOne i] at hc; exact hk (by omega)
    rw [hset, Finset.card_empty]

private lemma card_typeIFinsets_one_root_mem (m n : ℕ) :
    ((typeIFinsets m 1 (n : ℤ)).filter fun S ↦ some (completeMaryRoot m 1) ∈ S).card =
      chooseInt m ((n : ℤ) - 1) := by
  cases n with
  | zero =>
    have hz : ((typeIFinsets m 1 ((0 : ℕ) : ℤ)).filter fun S ↦
        some (completeMaryRoot m 1) ∈ S) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ by
      obtain ⟨hm, hr⟩ := Finset.mem_filter.mp hS
      have hc : S.card = 0 := by simpa using ((mem_typeIFinsets m 1 ((0 : ℕ) : ℤ) S).mp hm).2
      rw [Finset.card_eq_zero.mp hc] at hr; simp at hr
    rw [hz, Finset.card_empty]; exact (chooseInt_of_neg m (by omega)).symm
  | succ d =>
    have hpow : (Finset.powersetCard d (Finset.univ : Finset (Fin m))).card = m.choose d := by
      rw [Finset.card_powersetCard, Finset.card_fin]
    rw [show ((d + 1 : ℕ) : ℤ) - 1 = (d : ℤ) by omega, chooseInt_ofNat, ← hpow]
    refine (Finset.card_bij (fun T _ ↦
        insert (some (completeMaryRoot m 1)) (T.map (leafChildEmbed m))) ?_ ?_ ?_).symm
    · intro T hT
      have hI : IsTypeI m 1 ((insert (some (completeMaryRoot m 1))
          (T.map (leafChildEmbed m)) : Finset (Option (CompleteMaryVert m 1))) :
          Set (Option (CompleteMaryVert m 1))) :=
        ⟨by simp, IsDominatingSet.isPowerDominatingSet fun u hu ↦
          ⟨some (completeMaryRoot m 1), by simp,
            (adj_extOne_root_of_ne (fun h ↦ hu (by simp [h]))).symm⟩⟩
      have hc : (insert (some (completeMaryRoot m 1)) (T.map (leafChildEmbed m))).card = d + 1 := by
        rw [Finset.card_insert_of_notMem (by simp), Finset.card_map,
          (Finset.mem_powersetCard.mp hT).2]
      exact Finset.mem_filter.mpr ⟨(mem_typeIFinsets m 1 ((d + 1 : ℕ) : ℤ) _).mpr
        ⟨hI, congrArg Nat.cast hc⟩, Finset.mem_insert_self _ _⟩
    · intro T₁ _ T₂ _ heq; ext i
      simpa using congrArg (fun S : Finset (Option (CompleteMaryVert m 1)) ↦
        leafChildEmbed m i ∈ S) heq
    · intro S hS
      obtain ⟨hmem, hroot⟩ := Finset.mem_filter.mp hS
      obtain ⟨hI, hcard⟩ := (mem_typeIFinsets m 1 ((d + 1 : ℕ) : ℤ) S).mp hmem
      have hcardNat : S.card = d + 1 := by exact_mod_cast hcard
      let T : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ leafChildEmbed m i ∈ S
      have hSeq : S = insert (some (completeMaryRoot m 1)) (T.map (leafChildEmbed m)) := by
        ext x
        cases x with
        | none => simpa [Finset.mem_coe] using hI.notMem_none
        | some v =>
          rcases eq_root_or_exists_child_one m v with rfl | ⟨j, rfl⟩
          · simp [hroot]
          · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and, T]
            simp only [leafChildEmbed_apply, Option.some.injEq, completeMaryChild_inj,
              completeMaryChild_ne_root, false_or, and_true]
            exact ⟨fun h ↦ ⟨j, h, rfl⟩, fun ⟨_, ha, hae⟩ ↦ hae ▸ ha⟩
      have h1 : S.card = 1 + T.card := by
        rw [hSeq, Finset.card_insert_of_notMem (by simp), Finset.card_map]; ring
      exact ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, by omega⟩, hSeq.symm⟩

private lemma card_typeIFinsets_one_root_notMem (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    ((typeIFinsets m 1 (n : ℤ)).filter fun S ↦ some (completeMaryRoot m 1) ∉ S).card =
      if n = m then 1 else 0 := by
  let allLeaves : Finset (Option (CompleteMaryVert m 1)) := Finset.univ.map (leafChildEmbed m)
  have hmem_iff : ∀ S : Finset (Option (CompleteMaryVert m 1)),
      S ∈ (typeIFinsets m 1 (n : ℤ)).filter (fun S ↦ some (completeMaryRoot m 1) ∉ S) ↔
        S = allLeaves ∧ m = n := fun S ↦ by
    simp only [Finset.mem_filter, mem_typeIFinsets, Nat.cast_inj]
    refine ⟨fun ⟨⟨hI, hcard⟩, hroot⟩ ↦ ?_, fun ⟨hS, hmn⟩ ↦ ?_⟩
    · have hnone : none ∉ S := hI.notMem_none
      have hall := ((isTypeI_one_iff m hm hnone).mp hI).resolve_left hroot
      have hSeq : S = allLeaves := Finset.ext fun x ↦ by
        cases x with
        | none => simp [allLeaves, hnone]
        | some v =>
          rcases eq_root_or_exists_child_one m v with rfl | ⟨i, rfl⟩
          · simp [allLeaves, hroot]
          · simpa [allLeaves] using hall i
      exact ⟨hSeq, by rw [← hcard, hSeq, Finset.card_map, Finset.card_fin]⟩
    · subst hS hmn
      have hI : IsTypeI m 1 (allLeaves : Set (Option (CompleteMaryVert m 1))) := by
        rw [isTypeI_one_iff m hm (by simp [allLeaves])]; exact Or.inr fun _ ↦ by simp [allLeaves]
      exact ⟨⟨hI, by simp [allLeaves]⟩, by simp [allLeaves]⟩
  split_ifs with hnm
  · have hs : ((typeIFinsets m 1 (n : ℤ)).filter fun S ↦
        some (completeMaryRoot m 1) ∉ S) = {allLeaves} := by
      ext S; rw [hmem_iff, Finset.mem_singleton]; exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hnm.symm⟩⟩
    rw [hs, Finset.card_singleton]
  · have hs : ((typeIFinsets m 1 (n : ℤ)).filter fun S ↦ some (completeMaryRoot m 1) ∉ S) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun S hS ↦ hnm ((hmem_iff S).mp hS).2.symm
    rw [hs, Finset.card_empty]

/-- Exact formula for $E_{m,1}^k$ at height `1` for `2 ≤ m`. -/
theorem exitCount_one (m : ℕ) (hm : 2 ≤ m) (k : ℤ) :
    exitCount m 1 k = if k = m then m + 1 else chooseInt m (k - 1) := by
  by_cases hk : k < 0
  · rw [exitCount_of_neg m 1 hk, chooseInt_of_neg m (by omega)]
    split_ifs with h
    · omega
    · rfl
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hk)
    rw [exitCount_def, ← Finset.card_filter_add_card_filter_not
        (s := typeIFinsets m 1 (n : ℤ)) (p := fun S ↦ some (completeMaryRoot m 1) ∈ S),
      card_typeIFinsets_one_root_mem, card_typeIFinsets_one_root_notMem m hm]
    by_cases hnm : n = m
    · simp only [hnm, ↓reduceIte]
      rw [show ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) by omega, chooseInt_ofNat,
        Nat.choose_symm (by omega), Nat.choose_one_right]
    · have hnmZ : (n : ℤ) ≠ (m : ℤ) := fun h ↦ hnm (Nat.cast_injective h)
      simp only [hnm, hnmZ, ↓reduceIte, add_zero]

/-- For `2 ≤ m`, if `S` is a Type II set on `extCompleteMaryTree m 1` omitting child `i`, then
its power domination closure equals
`Set.univ \ {none, some (completeMaryChild i (completeMaryRoot m 0))}`. -/
theorem powerDomClosure_one_of_isTypeII_mem (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hS : IsTypeII m 1 S) {i : Fin m}
    (hi : some (completeMaryChild i (completeMaryRoot m 0)) ∉ S) :
    (extCompleteMaryTree m 1).powerDomClosure S =
      Set.univ \ {none, some (completeMaryChild i (completeMaryRoot m 0))} := by
  obtain ⟨hroot, j, _, huniq⟩ := (isTypeII_one_iff m hm hS.notMem_none).mp hS
  have hij : i = j := huniq i hi; subst hij
  exact powerDomClosure_one_eq_sdiff_of_unique m hm hS.notMem_none hroot hi huniq

/-- For `2 ≤ m`, if `S` is a Type II set on `extCompleteMaryTree m 1` omitting child `i`, then
the unobserved portion of the closed neighborhood of the root equals
`{none, some (completeMaryChild i (completeMaryRoot m 0))}`. -/
theorem closedNeighborSet_root_sdiff_powerDomClosure_one_mem (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hS : IsTypeII m 1 S) {i : Fin m}
    (hi : some (completeMaryChild i (completeMaryRoot m 0)) ∉ S) :
    (extCompleteMaryTree m 1).closedNeighborSet (some (completeMaryRoot m 1)) \
        (extCompleteMaryTree m 1).powerDomClosure S =
      {none, some (completeMaryChild i (completeMaryRoot m 0))} := by
  rw [closedNeighborSet_extOne_root, powerDomClosure_one_of_isTypeII_mem m hm hS hi,
    Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]

/-- For `2 ≤ m`, every Type II set `S` on `extCompleteMaryTree m 1` leaves out of its power
domination closure precisely `{none, some (completeMaryChild i (completeMaryRoot m 0))}` for a
unique `i : Fin m`. -/
theorem powerDomClosure_one_of_isTypeII (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hS : IsTypeII m 1 S) :
    ∃! i : Fin m, (extCompleteMaryTree m 1).powerDomClosure S =
      Set.univ \ {none, some (completeMaryChild i (completeMaryRoot m 0))} := by
  obtain ⟨hroot, i, hi, huniq⟩ := (isTypeII_one_iff m hm hS.notMem_none).mp hS
  refine ⟨i, powerDomClosure_one_eq_sdiff_of_unique m hm hS.notMem_none hroot hi huniq,
    fun j hj ↦ ?_⟩
  have hmem : some (completeMaryChild i (completeMaryRoot m 0)) ∉
      Set.univ \ {none, some (completeMaryChild j (completeMaryRoot m 0))} := by
    rw [← hj, powerDomClosure_one_eq_sdiff_of_unique m hm hS.notMem_none hroot hi huniq]; simp
  simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff,
    true_and, not_not, reduceCtorEq, Option.some.injEq, completeMaryChild_inj, false_or] at hmem
  exact hmem.1.symm

/-- For `2 ≤ m`, if `S` is a Type II set on `extCompleteMaryTree m 1`, then the vertices in the
closed neighborhood of the root `some (completeMaryRoot m 1)` not observed from `S` form the
two-element set `{none, some (completeMaryChild i (completeMaryRoot m 0))}` for a unique
`i : Fin m`. -/
theorem closedNeighborSet_root_sdiff_powerDomClosure_one (m : ℕ) (hm : 2 ≤ m)
    {S : Set (Option (CompleteMaryVert m 1))} (hS : IsTypeII m 1 S) :
    ∃! i : Fin m, (extCompleteMaryTree m 1).closedNeighborSet (some (completeMaryRoot m 1)) \
        (extCompleteMaryTree m 1).powerDomClosure S =
      {none, some (completeMaryChild i (completeMaryRoot m 0))} := by
  obtain ⟨i, hi, huniq⟩ := powerDomClosure_one_of_isTypeII m hm hS
  refine ⟨i, ?_, fun j hj ↦ huniq j ?_⟩
  · rw [closedNeighborSet_extOne_root, hi, Set.sdiff_sdiff_cancel_left (Set.subset_univ _)]
  · rw [closedNeighborSet_extOne_root] at hj
    have := congrArg (Set.univ \ ·) hj
    simpa [Set.sdiff_sdiff_cancel_left (Set.subset_univ _)] using this

end HeightOne

end Papers.arxiv_2201_09111
