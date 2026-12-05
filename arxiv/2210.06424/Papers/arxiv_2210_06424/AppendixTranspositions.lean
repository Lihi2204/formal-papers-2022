module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Computing Persistence
   Diagram Bundles", arXiv:2210.06424 (arXiv:2210.06424v2), https://arxiv.org/abs/2210.06424.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.RUDecomposition
public import PaperLib.AlgebraicTopology.PersistentHomology.BoundaryPairing
public import PaperLib.AlgebraicTopology.PersistentHomology.VineyardUpdate
public import PaperLib.AlgebraicTopology.PersistentHomology.VineyardTransposition
public import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Multi-Transposition Indexing Sequences and Step 2 Rotation-Queue Vineyard Updates

This module formalizes the inversion-set adjacent-transposition decomposition and the modified
Step 2 rotation-queue vineyard $RU$-update algorithm under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_06424.IsInvertedPair`, `AreAdjacentIndices`, `transposeIndexing`,
  `applyTranspositionList`, `IsAdjacentTranspositionSeq`, `RepresentsInversionSet`: inversion
  sets, adjacent simplex transpositions, and unordered-pair inversion-set representations.
* `Papers.arxiv_2210_06424.exists_adjacent_invertedPair`: every pair of distinct simplex
  indexings admits an adjacent inverted pair.
* `Papers.arxiv_2210_06424.applyTranspositionList_eq_of_adjacent`,
  `exists_adjacent_ordering_of_inversionSet`: any adjacent transposition ordering of the exact
  inversion set transforms `idx₀` into `idx₁`, and every list representing the inversion set can
  be permuted into an adjacent transposition sequence.
* `Papers.arxiv_2210_06424.isFaceCompatibleIndexing_transposeIndexing_of_inverted`,
  `orderedBoundaryMatrix_adj_eq_zero_of_inverted`: an adjacent inverted pair between two
  face-compatible indexings has no face containment, yields a vanishing superdiagonal boundary
  entry, and preserves face compatibility under transposition.
* `Papers.arxiv_2210_06424.Step2QueueState`, `step2QueueStep`, `runStep2QueueFuel`,
  `runStep2Queue`, `runStep2Queue_correct`: the Step 2 rotation-queue algorithm terminates within
  `q₀.length * (q₀.length + 1) / 2` steps with empty queue, target indexing `idx₁`, a valid
  $RU$ decomposition of `K.orderedBoundaryMatrix idx₁`, and exact persistence pairing
  `K.persistencePairing idx₁`.

## Source correspondence

* `arXiv:2210.06424v2`, `appendix.tex` L127–145: inversion-set
  decomposition into adjacent transpositions (`exists_adjacent_invertedPair`,
  `applyTranspositionList_eq_of_adjacent`, `exists_adjacent_ordering_of_inversionSet`).
* `arXiv:2210.06424v2`, `appendix.tex` L184–192: Step 2 rotation-queue
  algorithm for multi-transposition vineyard $RU$ updates (`Step2QueueState`, `step2QueueStep`,
  `runStep2Queue`, `runStep2Queue_correct`).
-/

public section

namespace Papers.arxiv_2210_06424

open TauCeti

/-! ### Inversion pairs, adjacent indices, and single transpositions -/

section InversionAndTransposition

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- Two simplices `σ` and `τ` form an inverted pair between simplex indexings `idx₀` and `idx₁`
when the signed product `(idx₀ σ - idx₀ τ) * (idx₁ σ - idx₁ τ)` is strictly negative. -/
def IsInvertedPair (idx₀ idx₁ : K.faces ≃ Fin n) (σ τ : K.faces) : Prop :=
  (((idx₀ σ : ℕ) : ℤ) - ((idx₀ τ : ℕ) : ℤ)) *
    (((idx₁ σ : ℕ) : ℤ) - ((idx₁ τ : ℕ) : ℤ)) < 0

/-- Unapplied definitional equation for `IsInvertedPair`. -/
theorem isInvertedPair_def (idx₀ idx₁ : K.faces ≃ Fin n) :
    IsInvertedPair idx₀ idx₁ = fun σ τ ↦
      (((idx₀ σ : ℕ) : ℤ) - ((idx₀ τ : ℕ) : ℤ)) *
        (((idx₁ σ : ℕ) : ℤ) - ((idx₁ τ : ℕ) : ℤ)) < 0 := by rfl

/-- Characterization of `IsInvertedPair` as opposite strict relative orders in `idx₀` and
`idx₁`. -/
theorem isInvertedPair_iff {idx₀ idx₁ : K.faces ≃ Fin n} {σ τ : K.faces} :
    IsInvertedPair idx₀ idx₁ σ τ ↔
      (idx₀ σ < idx₀ τ ∧ idx₁ τ < idx₁ σ) ∨ (idx₀ τ < idx₀ σ ∧ idx₁ σ < idx₁ τ) := by
  change (((idx₀ σ : ℕ) : ℤ) - ((idx₀ τ : ℕ) : ℤ)) *
      (((idx₁ σ : ℕ) : ℤ) - ((idx₁ τ : ℕ) : ℤ)) < 0 ↔ _
  rw [mul_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    · exact Or.inl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; exact Or.inr ⟨by omega, by omega⟩
    · have := Fin.lt_def.mp h1; have := Fin.lt_def.mp h2; exact Or.inl ⟨by omega, by omega⟩

/-- Inversion is symmetric in the two simplices. -/
theorem isInvertedPair_comm {idx₀ idx₁ : K.faces ≃ Fin n} {σ τ : K.faces} :
    IsInvertedPair idx₀ idx₁ σ τ ↔ IsInvertedPair idx₀ idx₁ τ σ := by
  simp only [isInvertedPair_iff, or_comm]

/-- Symmetry of `IsInvertedPair`. -/
theorem IsInvertedPair.symm {idx₀ idx₁ : K.faces ≃ Fin n} {σ τ : K.faces}
    (h : IsInvertedPair idx₀ idx₁ σ τ) : IsInvertedPair idx₀ idx₁ τ σ :=
  isInvertedPair_comm.mp h

/-- Inverted simplices are distinct. -/
theorem IsInvertedPair.ne {idx₀ idx₁ : K.faces ≃ Fin n} {σ τ : K.faces}
    (h : IsInvertedPair idx₀ idx₁ σ τ) : σ ≠ τ := by
  rintro rfl
  rcases isInvertedPair_iff.mp h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt

/-- No simplex pair is inverted between an indexing and itself. -/
@[simp]
theorem not_isInvertedPair_self (idx : K.faces ≃ Fin n) (σ τ : K.faces) :
    ¬ IsInvertedPair idx idx σ τ := by
  rw [isInvertedPair_iff]
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact lt_asymm h1 h2

/-- Two simplices have adjacent indices in `idx` when their positions in `Fin n` are consecutive
integers. -/
def AreAdjacentIndices (idx : K.faces ≃ Fin n) (σ τ : K.faces) : Prop :=
  (idx σ : ℕ) + 1 = (idx τ : ℕ) ∨ (idx τ : ℕ) + 1 = (idx σ : ℕ)

/-- Unapplied definitional equation for `AreAdjacentIndices`. -/
theorem areAdjacentIndices_def (idx : K.faces ≃ Fin n) :
    AreAdjacentIndices idx = fun σ τ ↦
      (idx σ : ℕ) + 1 = (idx τ : ℕ) ∨ (idx τ : ℕ) + 1 = (idx σ : ℕ) := by rfl

/-- Characterization of `AreAdjacentIndices`. -/
@[simp]
theorem areAdjacentIndices_iff {idx : K.faces ≃ Fin n} {σ τ : K.faces} :
    AreAdjacentIndices idx σ τ ↔
      (idx σ : ℕ) + 1 = (idx τ : ℕ) ∨ (idx τ : ℕ) + 1 = (idx σ : ℕ) := by rfl

/-- Adjacency of indices is symmetric. -/
theorem areAdjacentIndices_comm {idx : K.faces ≃ Fin n} {σ τ : K.faces} :
    AreAdjacentIndices idx σ τ ↔ AreAdjacentIndices idx τ σ := by
  simp only [areAdjacentIndices_iff, or_comm]

/-- Symmetry of `AreAdjacentIndices`. -/
theorem AreAdjacentIndices.symm {idx : K.faces ≃ Fin n} {σ τ : K.faces}
    (h : AreAdjacentIndices idx σ τ) : AreAdjacentIndices idx τ σ :=
  areAdjacentIndices_comm.mp h

/-- If `σ` and `τ` have adjacent indices, then `min (idx σ) (idx τ) + 1 < n`. -/
theorem AreAdjacentIndices.min_add_one_lt {idx : K.faces ≃ Fin n} {σ τ : K.faces}
    (h : AreAdjacentIndices idx σ τ) : (min (idx σ) (idx τ) : ℕ) + 1 < n := by
  have hσ := (idx σ).2
  have hτ := (idx τ).2
  rcases areAdjacentIndices_iff.mp h with h1 | h2 <;> omega

/-- For adjacent indices, swapping `idx σ` and `idx τ` equals swapping `min (idx σ) (idx τ)` with
its successor. -/
theorem AreAdjacentIndices.swap_eq_swap_min {idx : K.faces ≃ Fin n} {σ τ : K.faces}
    (h : AreAdjacentIndices idx σ τ) :
    Equiv.swap (idx σ) (idx τ) =
      Equiv.swap (min (idx σ) (idx τ)) ⟨(min (idx σ) (idx τ) : ℕ) + 1, h.min_add_one_lt⟩ := by
  rcases areAdjacentIndices_iff.mp h with h1 | h2
  · have hmin : min (idx σ) (idx τ) = idx σ := min_eq_left (Fin.le_def.mpr (by omega))
    have hsucc : (⟨(min (idx σ) (idx τ) : ℕ) + 1, h.min_add_one_lt⟩ : Fin n) = idx τ :=
      Fin.ext (by dsimp only; omega)
    rw [hmin, hsucc]
  · have hmin : min (idx σ) (idx τ) = idx τ := min_eq_right (Fin.le_def.mpr (by omega))
    have hsucc : (⟨(min (idx σ) (idx τ) : ℕ) + 1, h.min_add_one_lt⟩ : Fin n) = idx σ :=
      Fin.ext (by dsimp only; omega)
    rw [hmin, hsucc, Equiv.swap_comm]

/-- The simplex indexing obtained from `idx` by transposing the positions of `σ` and `τ`. -/
def transposeIndexing (idx : K.faces ≃ Fin n) (σ τ : K.faces) : K.faces ≃ Fin n :=
  idx.trans (Equiv.swap (idx σ) (idx τ))

/-- Unapplied definitional equation for `transposeIndexing`. -/
theorem transposeIndexing_def (idx : K.faces ≃ Fin n) :
    transposeIndexing idx = fun σ τ ↦ idx.trans (Equiv.swap (idx σ) (idx τ)) := by rfl

/-- Evaluation of `transposeIndexing` on a simplex. -/
@[simp]
theorem transposeIndexing_apply (idx : K.faces ≃ Fin n) (σ τ ρ : K.faces) :
    transposeIndexing idx σ τ ρ = Equiv.swap (idx σ) (idx τ) (idx ρ) := by rfl

/-- Evaluation of `(transposeIndexing idx σ τ).symm` on an index. -/
@[simp]
theorem transposeIndexing_symm_apply (idx : K.faces ≃ Fin n) (σ τ : K.faces) (i : Fin n) :
    (transposeIndexing idx σ τ).symm i = idx.symm (Equiv.swap (idx σ) (idx τ) i) := by rfl

/-- Transposing `(σ, τ)` is symmetric in `σ` and `τ`. -/
theorem transposeIndexing_comm (idx : K.faces ≃ Fin n) (σ τ : K.faces) :
    transposeIndexing idx σ τ = transposeIndexing idx τ σ := by
  ext ρ; simp [Equiv.swap_comm]

/-- Evaluation of `transposeIndexing` at the first transposed simplex. -/
theorem transposeIndexing_left (idx : K.faces ≃ Fin n) (σ τ : K.faces) :
    transposeIndexing idx σ τ σ = idx τ := by simp

/-- Evaluation of `transposeIndexing` at the second transposed simplex. -/
theorem transposeIndexing_right (idx : K.faces ≃ Fin n) (σ τ : K.faces) :
    transposeIndexing idx σ τ τ = idx σ := by simp

/-- An adjacent transposition preserves the relative order of every unordered pair distinct from
`s(σ, τ)`. -/
theorem transposeIndexing_lt_iff_of_sym2_ne {idx : K.faces ≃ Fin n} {σ τ u v : K.faces}
    (hadj : AreAdjacentIndices idx σ τ) (hne : s(u, v) ≠ s(σ, τ)) :
    transposeIndexing idx σ τ u < transposeIndexing idx σ τ v ↔ idx u < idx v := by
  suffices h : ∀ {a b : K.faces}, (idx a : ℕ) + 1 = (idx b : ℕ) → s(u, v) ≠ s(a, b) →
      (transposeIndexing idx a b u < transposeIndexing idx a b v ↔ idx u < idx v) by
    rcases areAdjacentIndices_iff.mp hadj with hab | hba
    · exact h hab hne
    · rw [transposeIndexing_comm]
      exact h hba (by simpa [Sym2.eq_swap] using hne)
  intro a b hab hne'
  have h1 : ¬ (idx u = idx a ∧ idx v = idx b) := by
    rintro ⟨hu, hv⟩
    exact hne' (by rw [idx.injective hu, idx.injective hv])
  have h2 : ¬ (idx u = idx b ∧ idx v = idx a) := by
    rintro ⟨hu, hv⟩
    exact hne' (by rw [idx.injective hu, idx.injective hv, Sym2.eq_swap])
  simp only [transposeIndexing_apply, Fin.lt_def, Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff] at * <;> omega

/-- Transposing an adjacent inverted pair removes precisely that unordered pair from the
inversion set. -/
theorem isInvertedPair_transposeIndexing_iff {idx₀ idx₁ : K.faces ≃ Fin n} {σ τ u v : K.faces}
    (hadj : AreAdjacentIndices idx₀ σ τ) (hinv : IsInvertedPair idx₀ idx₁ σ τ) :
    IsInvertedPair (transposeIndexing idx₀ σ τ) idx₁ u v ↔
      IsInvertedPair idx₀ idx₁ u v ∧ s(u, v) ≠ s(σ, τ) := by
  by_cases hsame : s(u, v) = s(σ, τ)
  · simp only [hsame, ne_eq, not_true_eq_false, and_false, iff_false]
    rw [Sym2.eq_iff] at hsame
    rcases hsame with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · rw [isInvertedPair_iff] at hinv ⊢
        simp only [transposeIndexing_left, transposeIndexing_right]
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rcases hinv with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
          first | exact lt_asymm h1 h3 | exact lt_asymm h2 h4
  · simp only [hsame, ne_eq, not_false_eq_true, and_true, isInvertedPair_iff]
    rw [transposeIndexing_lt_iff_of_sym2_ne hadj hsame,
      transposeIndexing_lt_iff_of_sym2_ne hadj (by simpa [Sym2.eq_swap] using hsame)]

/-- Every strictly monotone bijection of `Fin m` is the identity. -/
private theorem strictMono_equiv_fin_eq_refl {m : ℕ} (e : Fin m ≃ Fin m)
    (he : StrictMono e) : e = Equiv.refl (Fin m) := by
  have hle : ∀ (f : Fin m → Fin m), StrictMono f → ∀ i : Fin m, i ≤ f i := by
    intro f hf ⟨k, hk⟩
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_lt hk
      have h1 : k ≤ (f ⟨k, hk'⟩ : ℕ) := ih hk'
      have h2 : (f ⟨k, hk'⟩ : ℕ) < (f ⟨k + 1, hk⟩ : ℕ) :=
        Fin.lt_def.mp (hf (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      change k + 1 ≤ (f ⟨k + 1, hk⟩ : ℕ); omega
  have he_symm : StrictMono e.symm := by
    intro a b hab
    by_contra hnot
    exact not_le_of_gt hab (by simpa using he.monotone (le_of_not_gt hnot))
  ext i
  exact congrArg Fin.val (le_antisymm (by simpa using hle e.symm he_symm (e i)) (hle e he i))

/-- If two simplex indexings are distinct, then there exists a pair of simplices that is both
inverted between `idx₀` and `idx₁` and adjacent in `idx₀`. -/
theorem exists_adjacent_invertedPair {idx₀ idx₁ : K.faces ≃ Fin n} (hne : idx₀ ≠ idx₁) :
    ∃ σ τ : K.faces, IsInvertedPair idx₀ idx₁ σ τ ∧ AreAdjacentIndices idx₀ σ τ := by
  by_contra hno
  push Not at hno
  let e : Fin n ≃ Fin n := idx₀.symm.trans idx₁
  have hstep : ∀ (k : ℕ) (hk : k + 1 < n),
      e ⟨k, Nat.lt_of_succ_lt hk⟩ < e ⟨k + 1, hk⟩ := by
    intro k hk
    let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
    let j : Fin n := ⟨k + 1, hk⟩
    have hadj : AreAdjacentIndices idx₀ (idx₀.symm i) (idx₀.symm j) := by
      rw [areAdjacentIndices_iff]; left; simp [i, j]
    have hnotinv : ¬ IsInvertedPair idx₀ idx₁ (idx₀.symm i) (idx₀.symm j) :=
      fun hinv ↦ hno (idx₀.symm i) (idx₀.symm j) hinv hadj
    have hne_ij : e i ≠ e j := fun heq ↦ by
      have : k = k + 1 := congrArg Fin.val (e.injective heq); omega
    rcases lt_or_gt_of_ne hne_ij with hlt | hgt
    · exact hlt
    · exact (hnotinv (isInvertedPair_iff.mpr (Or.inl ⟨by simp [i, j, Fin.lt_def], hgt⟩))).elim
  have hmono : StrictMono e := by
    intro a b hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp hab)
    induction d generalizing b with
    | zero =>
      have hb : b = ⟨a.1 + 1, by omega⟩ := Fin.ext (by omega)
      rw [hb]; exact hstep a.1 (by omega)
    | succ d ih =>
      let mid : Fin n := ⟨a.1 + d + 1, by omega⟩
      have h1 : e a < e mid :=
        ih (b := mid) (Fin.lt_def.mpr (by simp [mid])) (by simp [mid])
      have hb : b = ⟨mid.1 + 1, by simp [mid]; omega⟩ := Fin.ext (by simp [mid]; omega)
      rw [hb]; exact lt_trans h1 (hstep mid.1 (by simp [mid]; omega))
  have hrefl : e = Equiv.refl (Fin n) := strictMono_equiv_fin_eq_refl e hmono
  apply hne
  apply Equiv.ext
  intro σ
  have h1 : e (idx₀ σ) = idx₀ σ := by rw [hrefl]; rfl
  simpa [e] using h1.symm

/-- If no pair of simplices is inverted between `idx₀` and `idx₁`, then `idx₀ = idx₁`. -/
theorem eq_of_not_isInvertedPair {idx₀ idx₁ : K.faces ≃ Fin n}
    (h : ∀ σ τ : K.faces, ¬ IsInvertedPair idx₀ idx₁ σ τ) : idx₀ = idx₁ := by
  by_contra hne
  rcases exists_adjacent_invertedPair hne with ⟨σ, τ, hinv, _⟩
  exact h σ τ hinv

end InversionAndTransposition

/-! ### Transposition sequences and inversion-set decomposition -/

section MultipleTranspositions

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- Apply a list of simplex transpositions sequentially from left to right to an initial
indexing. -/
def applyTranspositionList (idx₀ : K.faces ≃ Fin n) :
    List (K.faces × K.faces) → K.faces ≃ Fin n
  | [] => idx₀
  | p :: L => applyTranspositionList (transposeIndexing idx₀ p.1 p.2) L

/-- Applying the empty transposition list leaves the indexing unchanged. -/
@[simp]
theorem applyTranspositionList_nil (idx₀ : K.faces ≃ Fin n) :
    applyTranspositionList idx₀ [] = idx₀ := by rfl

/-- Applying a cons transposition list transposes the head pair first and continues on the
tail. -/
@[simp]
theorem applyTranspositionList_cons (idx₀ : K.faces ≃ Fin n)
    (p : K.faces × K.faces) (L : List (K.faces × K.faces)) :
    applyTranspositionList idx₀ (p :: L) =
      applyTranspositionList (transposeIndexing idx₀ p.1 p.2) L := by rfl

/-- Applying a concatenated transposition list equals sequential application. -/
theorem applyTranspositionList_append (idx₀ : K.faces ≃ Fin n)
    (L₁ L₂ : List (K.faces × K.faces)) :
    applyTranspositionList idx₀ (L₁ ++ L₂) =
      applyTranspositionList (applyTranspositionList idx₀ L₁) L₂ := by
  induction L₁ generalizing idx₀ with
  | nil => simp
  | cons p L₁ ih => simpa using ih (transposeIndexing idx₀ p.1 p.2)

/-- Predicate stating that every step in the transposition list `L` swaps a pair of simplices
whose current indices are consecutive integers. -/
def IsAdjacentTranspositionSeq (idx₀ : K.faces ≃ Fin n) :
    List (K.faces × K.faces) → Prop
  | [] => True
  | p :: L => AreAdjacentIndices idx₀ p.1 p.2 ∧
      IsAdjacentTranspositionSeq (transposeIndexing idx₀ p.1 p.2) L

/-- The empty list is trivially an adjacent transposition sequence. -/
@[simp]
theorem isAdjacentTranspositionSeq_nil (idx₀ : K.faces ≃ Fin n) :
    IsAdjacentTranspositionSeq idx₀ [] ↔ True := by rfl

/-- Cons characterization of `IsAdjacentTranspositionSeq`. -/
@[simp]
theorem isAdjacentTranspositionSeq_cons (idx₀ : K.faces ≃ Fin n)
    (p : K.faces × K.faces) (L : List (K.faces × K.faces)) :
    IsAdjacentTranspositionSeq idx₀ (p :: L) ↔
      AreAdjacentIndices idx₀ p.1 p.2 ∧
        IsAdjacentTranspositionSeq (transposeIndexing idx₀ p.1 p.2) L := by rfl

/-- Predicate stating that a list `L` represents the exact unordered inversion set of
`(idx₀, idx₁)` without duplicate unordered pairs. -/
def RepresentsInversionSet (idx₀ idx₁ : K.faces ≃ Fin n)
    (L : List (K.faces × K.faces)) : Prop :=
  L.Pairwise (fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2)) ∧
    (∀ p ∈ L, IsInvertedPair idx₀ idx₁ p.1 p.2) ∧
    (∀ σ τ : K.faces, IsInvertedPair idx₀ idx₁ σ τ → ∃ p ∈ L, s(p.1, p.2) = s(σ, τ))

/-- Unapplied definitional equation for `RepresentsInversionSet`. -/
theorem representsInversionSet_def (idx₀ idx₁ : K.faces ≃ Fin n) :
    RepresentsInversionSet idx₀ idx₁ = fun L ↦
      L.Pairwise (fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2)) ∧
        (∀ p ∈ L, IsInvertedPair idx₀ idx₁ p.1 p.2) ∧
        (∀ σ τ : K.faces, IsInvertedPair idx₀ idx₁ σ τ → ∃ p ∈ L, s(p.1, p.2) = s(σ, τ)) := by rfl

/-- Characterization of `RepresentsInversionSet`. -/
theorem representsInversionSet_iff {idx₀ idx₁ : K.faces ≃ Fin n}
    {L : List (K.faces × K.faces)} :
    RepresentsInversionSet idx₀ idx₁ L ↔
      L.Pairwise (fun p q ↦ s(p.1, p.2) ≠ s(q.1, q.2)) ∧
        (∀ p ∈ L, IsInvertedPair idx₀ idx₁ p.1 p.2) ∧
        (∀ σ τ : K.faces, IsInvertedPair idx₀ idx₁ σ τ → ∃ p ∈ L, s(p.1, p.2) = s(σ, τ)) := by
  rfl

/-- Permuting a list preserves `RepresentsInversionSet`. -/
theorem RepresentsInversionSet.perm {idx₀ idx₁ : K.faces ≃ Fin n}
    {L₁ L₂ : List (K.faces × K.faces)} (hperm : L₁.Perm L₂)
    (h : RepresentsInversionSet idx₀ idx₁ L₁) :
    RepresentsInversionSet idx₀ idx₁ L₂ := by
  rcases h with ⟨hpw, hsound, hcomp⟩
  refine ⟨(hperm.pairwise_iff (fun {_ _} hne ↦ hne.symm)).mp hpw,
    fun p hp ↦ hsound p (hperm.mem_iff.mpr hp), ?_⟩
  intro σ τ hinv
  rcases hcomp σ τ hinv with ⟨p, hp, hsym⟩
  exact ⟨p, hperm.mem_iff.mp hp, hsym⟩

/-- If the empty list represents the inversion set of `(idx₀, idx₁)`, then `idx₀ = idx₁`. -/
theorem RepresentsInversionSet.eq_of_nil {idx₀ idx₁ : K.faces ≃ Fin n}
    (h : RepresentsInversionSet idx₀ idx₁ []) : idx₀ = idx₁ := by
  apply eq_of_not_isInvertedPair
  intro σ τ hinv
  rcases h.2.2 σ τ hinv with ⟨_, hp, _⟩
  cases hp

/-- If a nonempty list represents the inversion set of `(idx₀, idx₁)`, then `idx₀ ≠ idx₁`. -/
theorem RepresentsInversionSet.ne_of_ne_nil {idx₀ idx₁ : K.faces ≃ Fin n}
    {L : List (K.faces × K.faces)} (h : RepresentsInversionSet idx₀ idx₁ L)
    (hne : L ≠ []) : idx₀ ≠ idx₁ := by
  rintro rfl
  cases L with
  | nil => exact hne rfl
  | cons p _ => exact not_isInvertedPair_self idx₀ p.1 p.2 (h.2.1 p (by simp))

/-- Popping an adjacent head pair from a list representing the inversion set yields a list
representing the inversion set after transposing that pair. -/
theorem RepresentsInversionSet.tail_transposeIndexing {idx₀ idx₁ : K.faces ≃ Fin n}
    {p : K.faces × K.faces} {L : List (K.faces × K.faces)}
    (h : RepresentsInversionSet idx₀ idx₁ (p :: L))
    (hadj : AreAdjacentIndices idx₀ p.1 p.2) :
    RepresentsInversionSet (transposeIndexing idx₀ p.1 p.2) idx₁ L := by
  rcases h with ⟨hpw, hsound, hcomp⟩
  rw [List.pairwise_cons] at hpw
  have hinv_p : IsInvertedPair idx₀ idx₁ p.1 p.2 := hsound p (by simp)
  refine ⟨hpw.2, ?_, ?_⟩
  · intro q hq
    rw [isInvertedPair_transposeIndexing_iff hadj hinv_p]
    exact ⟨hsound q (by simp [hq]), (hpw.1 q hq).symm⟩
  · intro σ τ hinv'
    rw [isInvertedPair_transposeIndexing_iff hadj hinv_p] at hinv'
    rcases hcomp σ τ hinv'.1 with ⟨q, hq, hsym⟩
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact (hinv'.2 hsym.symm).elim
    · exact ⟨q, hq', hsym⟩

/-- Any adjacent transposition sequence representing the exact inversion set transforms `idx₀`
into `idx₁`. -/
theorem applyTranspositionList_eq_of_adjacent {idx₀ idx₁ : K.faces ≃ Fin n}
    {L : List (K.faces × K.faces)}
    (hrep : RepresentsInversionSet idx₀ idx₁ L)
    (hadj : IsAdjacentTranspositionSeq idx₀ L) :
    applyTranspositionList idx₀ L = idx₁ := by
  induction L generalizing idx₀ with
  | nil => exact hrep.eq_of_nil
  | cons p L ih =>
    rcases hadj with ⟨hp_adj, hL_adj⟩
    exact ih (hrep.tail_transposeIndexing hp_adj) hL_adj

/-- Every list representing the inversion set of `(idx₀, idx₁)` admits a permutation that is an
adjacent transposition sequence and transforms `idx₀` into `idx₁`. -/
theorem exists_adjacent_ordering_of_inversionSet {idx₀ idx₁ : K.faces ≃ Fin n}
    {L₀ : List (K.faces × K.faces)} (hL₀ : RepresentsInversionSet idx₀ idx₁ L₀) :
    ∃ L : List (K.faces × K.faces),
      L.Perm L₀ ∧ IsAdjacentTranspositionSeq idx₀ L ∧ applyTranspositionList idx₀ L = idx₁ := by
  suffices h : ∀ m (idx : K.faces ≃ Fin n) (L₀ : List (K.faces × K.faces)),
      L₀.length = m → RepresentsInversionSet idx idx₁ L₀ →
      ∃ L : List (K.faces × K.faces),
        L.Perm L₀ ∧ IsAdjacentTranspositionSeq idx L ∧ applyTranspositionList idx L = idx₁ from
    h L₀.length idx₀ L₀ rfl hL₀
  intro m
  induction m with
  | zero =>
    intro idx L₀ hlen hrep
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], List.Perm.refl [], trivial, hrep.eq_of_nil⟩
  | succ m ih =>
    intro idx L₀ hlen hrep
    have hne : idx ≠ idx₁ := hrep.ne_of_ne_nil (by rintro rfl; simp at hlen)
    rcases exists_adjacent_invertedPair hne with ⟨σ, τ, hinv, hadj⟩
    rcases hrep.2.2 σ τ hinv with ⟨p, hp_mem, hp_sym⟩
    have hp_adj : AreAdjacentIndices idx p.1 p.2 := by
      rw [Sym2.eq_iff] at hp_sym
      rcases hp_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hadj
      · rw [h1, h2]; exact hadj.symm
    rcases List.append_of_mem hp_mem with ⟨L₁, L₂, rfl⟩
    have hperm_head : (p :: (L₁ ++ L₂)).Perm (L₁ ++ p :: L₂) := List.perm_middle.symm
    have hrep_tail : RepresentsInversionSet (transposeIndexing idx p.1 p.2) idx₁ (L₁ ++ L₂) :=
      (hrep.perm hperm_head.symm).tail_transposeIndexing hp_adj
    have hlen_tail : (L₁ ++ L₂).length = m := by
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    rcases ih (transposeIndexing idx p.1 p.2) (L₁ ++ L₂) hlen_tail hrep_tail with
      ⟨L', hperm', hadj', happly'⟩
    exact ⟨p :: L', (hperm'.cons p).trans hperm_head, ⟨hp_adj, hadj'⟩, by simpa using happly'⟩

/-- Every pair of simplex indexings admits a list representing its exact inversion set. -/
theorem exists_representsInversionSet (idx₀ idx₁ : K.faces ≃ Fin n) :
    ∃ L : List (K.faces × K.faces), RepresentsInversionSet idx₀ idx₁ L := by
  classical
  let S : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ idx₁ (idx₀.symm p.2) < idx₁ (idx₀.symm p.1)
  let f : Fin n × Fin n → K.faces × K.faces := fun p ↦ (idx₀.symm p.1, idx₀.symm p.2)
  have hf_inj : Function.Injective f := fun p q hpq ↦
    Prod.ext (idx₀.symm.injective (congrArg Prod.fst hpq))
      (idx₀.symm.injective (congrArg Prod.snd hpq))
  refine ⟨S.toList.map f, ?_, ?_, ?_⟩
  · have hnodup : (S.toList.map f).Nodup := (Finset.nodup_toList S).map hf_inj
    have hord : ∀ p ∈ S.toList.map f, idx₀ p.1 < idx₀ p.2 := by
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      simpa [f] using (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2.1
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij hsym
    have hne_get : (S.toList.map f)[i] ≠ (S.toList.map f)[j] := by
      rw [List.nodup_iff_injective_getElem] at hnodup
      intro heq
      have hfin : (⟨i, hi⟩ : Fin (S.toList.map f).length) = ⟨j, hj⟩ := hnodup heq
      exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne_get (Prod.ext h1 h2)
    · have hi_lt := hord _ (List.getElem_mem hi)
      have hj_lt := hord _ (List.getElem_mem hj)
      rw [h1, h2] at hi_lt; exact lt_asymm hi_lt hj_lt
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact isInvertedPair_iff.mpr
      (Or.inl (by simpa [f] using (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2))
  · intro σ τ hinv
    rcases isInvertedPair_iff.mp hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(σ, τ), List.mem_map.mpr ⟨(idx₀ σ, idx₀ τ), ?_, by simp [f]⟩, rfl⟩
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using h1, by simpa using h2⟩
    · refine ⟨(τ, σ), List.mem_map.mpr ⟨(idx₀ τ, idx₀ σ), ?_, by simp [f]⟩, Sym2.eq_swap⟩
      rw [Finset.mem_toList, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simpa using h1, by simpa using h2⟩

end MultipleTranspositions

/-! ### Face-compatibility invariance and boundary matrix conjugation -/

section FaceCompatibilityAndBoundary

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- If two face-compatible indexings invert a pair `(σ, τ)`, then neither simplex is a face of
the other. -/
theorem not_subset_of_isInvertedPair {idx₀ idx₁ : K.faces ≃ Fin n} {σ τ : K.faces}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (h₁ : K.IsFaceCompatibleIndexing idx₁)
    (hinv : IsInvertedPair idx₀ idx₁ σ τ) :
    ¬ σ.1 ⊆ τ.1 ∧ ¬ τ.1 ⊆ σ.1 := by
  have hne : σ.1 ≠ τ.1 := fun h ↦ hinv.ne (Subtype.ext h)
  constructor
  · intro hsub
    have hssub : σ.1 ⊂ τ.1 := lt_of_le_of_ne hsub hne
    rcases isInvertedPair_iff.mp hinv with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact lt_asymm (h₁.lt_of_ssubset hssub) h2
    · exact lt_asymm (h₀.lt_of_ssubset hssub) h1
  · intro hsub
    have hssub : τ.1 ⊂ σ.1 := lt_of_le_of_ne hsub hne.symm
    rcases isInvertedPair_iff.mp hinv with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact lt_asymm (h₀.lt_of_ssubset hssub) h1
    · exact lt_asymm (h₁.lt_of_ssubset hssub) h2

/-- For an adjacent inverted pair between two face-compatible indexings, the corresponding
superdiagonal entry of the ordered boundary matrix vanishes. -/
theorem orderedBoundaryMatrix_adj_eq_zero_of_inverted {idx₀ idx₁ : K.faces ≃ Fin n}
    {σ τ : K.faces} (h₀ : K.IsFaceCompatibleIndexing idx₀) (h₁ : K.IsFaceCompatibleIndexing idx₁)
    (hinv : IsInvertedPair idx₀ idx₁ σ τ) (hadj : AreAdjacentIndices idx₀ σ τ) :
    K.orderedBoundaryMatrix idx₀ (min (idx₀ σ) (idx₀ τ))
      ⟨(min (idx₀ σ) (idx₀ τ) : ℕ) + 1, hadj.min_add_one_lt⟩ = 0 := by
  by_contra hnz
  have hsub := (K.orderedBoundaryMatrix_ne_zero_iff.mp hnz).1
  have hnot := not_subset_of_isInvertedPair h₀ h₁ hinv
  rcases areAdjacentIndices_iff.mp hadj with h1 | h2
  · have hmin : min (idx₀ σ) (idx₀ τ) = idx₀ σ := min_eq_left (Fin.le_def.mpr (by omega))
    have hsucc : (⟨(min (idx₀ σ) (idx₀ τ) : ℕ) + 1, hadj.min_add_one_lt⟩ : Fin n) = idx₀ τ :=
      Fin.ext (by dsimp only; omega)
    rw [hmin, hsucc] at hsub
    simp only [Equiv.symm_apply_apply] at hsub
    exact hnot.1 hsub
  · have hmin : min (idx₀ σ) (idx₀ τ) = idx₀ τ := min_eq_right (Fin.le_def.mpr (by omega))
    have hsucc : (⟨(min (idx₀ σ) (idx₀ τ) : ℕ) + 1, hadj.min_add_one_lt⟩ : Fin n) = idx₀ σ :=
      Fin.ext (by dsimp only; omega)
    rw [hmin, hsucc] at hsub
    simp only [Equiv.symm_apply_apply] at hsub
    exact hnot.2 hsub

/-- Transposing an adjacent inverted pair between two face-compatible indexings preserves face
compatibility. -/
theorem isFaceCompatibleIndexing_transposeIndexing_of_inverted {idx₀ idx₁ : K.faces ≃ Fin n}
    {σ τ : K.faces} (h₀ : K.IsFaceCompatibleIndexing idx₀) (h₁ : K.IsFaceCompatibleIndexing idx₁)
    (hinv : IsInvertedPair idx₀ idx₁ σ τ) (hadj : AreAdjacentIndices idx₀ σ τ) :
    K.IsFaceCompatibleIndexing (transposeIndexing idx₀ σ τ) := by
  rw [K.isFaceCompatibleIndexing_iff]
  intro u v huv
  have hnot := not_subset_of_isInvertedPair h₀ h₁ hinv
  have hne : s(u, v) ≠ s(σ, τ) := by
    intro hsym
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnot.1 huv.le
    · exact hnot.2 huv.le
  rw [transposeIndexing_lt_iff_of_sym2_ne hadj hne]
  exact h₀.lt_of_ssubset huv

/-- Transposing two simplices conjugates the ordered boundary matrix by the corresponding swap
permutation matrix. -/
theorem orderedBoundaryMatrix_transposeIndexing (idx : K.faces ≃ Fin n) (σ τ : K.faces) :
    K.orderedBoundaryMatrix (transposeIndexing idx σ τ) =
      Matrix.swapPermMatrix (ZMod 2) (idx σ) (idx τ) * K.orderedBoundaryMatrix idx *
        Matrix.swapPermMatrix (ZMod 2) (idx σ) (idx τ) := by
  classical
  ext i j
  rw [Matrix.conj_swapPermMatrix_apply, K.orderedBoundaryMatrix_apply,
    K.orderedBoundaryMatrix_apply, transposeIndexing_symm_apply, transposeIndexing_symm_apply]

/-- For an adjacent transposition, the conjugated ordered boundary matrix uses the adjacent swap
permutation matrix at `min (idx σ) (idx τ)`. -/
theorem orderedBoundaryMatrix_transposeIndexing_adj {idx : K.faces ≃ Fin n} {σ τ : K.faces}
    (hadj : AreAdjacentIndices idx σ τ) :
    K.orderedBoundaryMatrix (transposeIndexing idx σ τ) =
      Matrix.swapPermMatrix (ZMod 2) (min (idx σ) (idx τ))
        ⟨(min (idx σ) (idx τ) : ℕ) + 1, hadj.min_add_one_lt⟩ *
      K.orderedBoundaryMatrix idx *
      Matrix.swapPermMatrix (ZMod 2) (min (idx σ) (idx τ))
        ⟨(min (idx σ) (idx τ) : ℕ) + 1, hadj.min_add_one_lt⟩ := by
  rw [orderedBoundaryMatrix_transposeIndexing]
  have hmat : Matrix.swapPermMatrix (ZMod 2) (idx σ) (idx τ) =
      Matrix.swapPermMatrix (ZMod 2) (min (idx σ) (idx τ))
        ⟨(min (idx σ) (idx τ) : ℕ) + 1, hadj.min_add_one_lt⟩ := by
    ext i j; simp [Matrix.swapPermMatrix_apply, hadj.swap_eq_swap_min]
  rw [hmat]

end FaceCompatibilityAndBoundary

/-! ### Step 2 rotation-queue algorithm and vineyard $RU$ update correctness -/

section Step2Queue

variable {V : Type*} {K : PreAbstractSimplicialComplex V} {n : ℕ}

/-- State of the Step 2 rotation-queue algorithm: current simplex indexing `idx`, current
$RU$-decomposition factors `(matR, matU)`, and remaining queue of simplex pairs `queue`. -/
@[ext]
structure Step2QueueState (K : PreAbstractSimplicialComplex V) (n : ℕ) where
  /-- Current simplex indexing `idx̄`. -/
  idx : K.faces ≃ Fin n
  /-- Current reduced matrix `R`. -/
  matR : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Current upper-triangular change-of-basis matrix `U`. -/
  matU : Matrix (Fin n) (Fin n) (ZMod 2)
  /-- Remaining queue of simplex pairs waiting to be transposed. -/
  queue : List (K.faces × K.faces)

/-- One step of the Step 2 rotation-queue algorithm: inspect the front pair `(σ, τ)`; if
`st.idx σ` and `st.idx τ` are consecutive, transpose them, apply the vineyard $RU$ update, and
drop `(σ, τ)`; otherwise rotate `(σ, τ)` to the back of the queue. -/
noncomputable def step2QueueStep (st : Step2QueueState K n) : Step2QueueState K n :=
  match st.queue with
  | [] => st
  | (σ, τ) :: rest =>
    if h : (st.idx σ : ℕ) + 1 = (st.idx τ : ℕ) ∨ (st.idx τ : ℕ) + 1 = (st.idx σ : ℕ) then
      let hadj : AreAdjacentIndices st.idx σ τ := areAdjacentIndices_iff.mpr h
      let k := min (st.idx σ) (st.idx τ)
      let hk : k.1 + 1 < n := hadj.min_add_one_lt
      { idx := transposeIndexing st.idx σ τ
        matR := Matrix.vineyardUpdateR st.matR st.matU k hk
        matU := Matrix.vineyardUpdateU st.matR st.matU k hk
        queue := rest }
    else
      { st with queue := rest ++ [(σ, τ)] }

/-- An empty queue is a fixed point of `step2QueueStep`. -/
@[simp]
theorem step2QueueStep_nil (idx : K.faces ≃ Fin n)
    (R U : Matrix (Fin n) (Fin n) (ZMod 2)) :
    step2QueueStep (K := K) ⟨idx, R, U, []⟩ = ⟨idx, R, U, []⟩ := by rfl

/-- Evaluation of `step2QueueStep` when the front pair is adjacent in the current indexing. -/
theorem step2QueueStep_cons_of_adj (idx : K.faces ≃ Fin n)
    (R U : Matrix (Fin n) (Fin n) (ZMod 2)) (σ τ : K.faces)
    (rest : List (K.faces × K.faces)) (hadj : AreAdjacentIndices idx σ τ) :
    step2QueueStep (K := K) ⟨idx, R, U, (σ, τ) :: rest⟩ =
      ⟨transposeIndexing idx σ τ,
        Matrix.vineyardUpdateR R U (min (idx σ) (idx τ)) hadj.min_add_one_lt,
        Matrix.vineyardUpdateU R U (min (idx σ) (idx τ)) hadj.min_add_one_lt,
        rest⟩ := by
  change (if h : (idx σ : ℕ) + 1 = (idx τ : ℕ) ∨ (idx τ : ℕ) + 1 = (idx σ : ℕ) then _ else _) = _
  split_ifs with h
  · rfl
  · exact (h (areAdjacentIndices_iff.mp hadj)).elim

/-- Evaluation of `step2QueueStep` when the front pair is not adjacent in the current indexing. -/
theorem step2QueueStep_cons_of_not_adj (idx : K.faces ≃ Fin n)
    (R U : Matrix (Fin n) (Fin n) (ZMod 2)) (σ τ : K.faces)
    (rest : List (K.faces × K.faces)) (hnadj : ¬ AreAdjacentIndices idx σ τ) :
    step2QueueStep (K := K) ⟨idx, R, U, (σ, τ) :: rest⟩ =
      ⟨idx, R, U, rest ++ [(σ, τ)]⟩ := by
  change (if h : (idx σ : ℕ) + 1 = (idx τ : ℕ) ∨ (idx τ : ℕ) + 1 = (idx σ : ℕ) then _ else _) = _
  split_ifs with h
  · exact (hnadj (areAdjacentIndices_iff.mpr h)).elim
  · rfl

/-- Iterate `step2QueueStep` for `fuel` steps. -/
noncomputable def runStep2QueueFuel (fuel : ℕ) (st : Step2QueueState K n) :
    Step2QueueState K n :=
  step2QueueStep^[fuel] st

/-- Unapplied definitional equation for `runStep2QueueFuel`. -/
theorem runStep2QueueFuel_def (fuel : ℕ) :
    (runStep2QueueFuel (K := K) (n := n) fuel) = step2QueueStep^[fuel] := by rfl

/-- Zero fuel returns the initial state unchanged. -/
@[simp]
theorem runStep2QueueFuel_zero (st : Step2QueueState K n) :
    runStep2QueueFuel 0 st = st := by rfl

/-- Unfolding one step of `runStep2QueueFuel`. -/
theorem runStep2QueueFuel_succ (fuel : ℕ) (st : Step2QueueState K n) :
    runStep2QueueFuel (fuel + 1) st = runStep2QueueFuel fuel (step2QueueStep st) :=
  Function.iterate_succ_apply step2QueueStep fuel st

/-- Additivity of fuel in `runStep2QueueFuel`. -/
theorem runStep2QueueFuel_add (a b : ℕ) (st : Step2QueueState K n) :
    runStep2QueueFuel (a + b) st = runStep2QueueFuel b (runStep2QueueFuel a st) := by
  simpa [runStep2QueueFuel, Nat.add_comm] using
    Function.iterate_add_apply step2QueueStep b a st

/-- Any state with an empty queue is preserved by `runStep2QueueFuel`. -/
theorem runStep2QueueFuel_of_queue_nil (fuel : ℕ) {st : Step2QueueState K n}
    (h : st.queue = []) : runStep2QueueFuel fuel st = st := by
  have hfix : step2QueueStep st = st := by
    cases st with
    | mk idx R U q => simp only at h; subst h; rfl
  exact Function.iterate_fixed hfix fuel

/-- The Step 2 rotation-queue runner with the exact triangular fuel bound
`q₀.length * (q₀.length + 1) / 2`. -/
noncomputable def runStep2Queue (idx₀ : K.faces ≃ Fin n)
    (R₀ U₀ : Matrix (Fin n) (Fin n) (ZMod 2))
    (q₀ : List (K.faces × K.faces)) : Step2QueueState K n :=
  runStep2QueueFuel (q₀.length * (q₀.length + 1) / 2) ⟨idx₀, R₀, U₀, q₀⟩

/-- Unapplied definitional equation for `runStep2Queue`. -/
theorem runStep2Queue_def (idx₀ : K.faces ≃ Fin n)
    (R₀ U₀ : Matrix (Fin n) (Fin n) (ZMod 2)) :
    runStep2Queue (K := K) idx₀ R₀ U₀ = fun q₀ ↦
      runStep2QueueFuel (q₀.length * (q₀.length + 1) / 2) ⟨idx₀, R₀, U₀, q₀⟩ := by rfl

/-- Loop invariant for the Step 2 rotation-queue algorithm toward target indexing `idx₁`. -/
private def Step2Invariant (idx₁ : K.faces ≃ Fin n) (st : Step2QueueState K n) : Prop :=
  K.IsFaceCompatibleIndexing st.idx ∧
    (K.orderedBoundaryMatrix st.idx).IsRUDecomposition st.matR st.matU ∧
    RepresentsInversionSet st.idx idx₁ st.queue

/-- One step of `step2QueueStep` preserves `Step2Invariant`. -/
private theorem step2Invariant_step {idx₁ : K.faces ≃ Fin n}
    (h₁ : K.IsFaceCompatibleIndexing idx₁) {st : Step2QueueState K n}
    (hinv : Step2Invariant idx₁ st) :
    Step2Invariant idx₁ (step2QueueStep st) := by
  rcases st with ⟨idx, R, U, q⟩
  rcases hinv with ⟨hidx, hRU, hrep⟩
  cases q with
  | nil => rw [step2QueueStep_nil]; exact ⟨hidx, hRU, hrep⟩
  | cons p rest =>
    rcases p with ⟨σ, τ⟩
    by_cases hadj : AreAdjacentIndices idx σ τ
    · rw [step2QueueStep_cons_of_adj idx R U σ τ rest hadj]
      have hpair : IsInvertedPair idx idx₁ σ τ := hrep.2.1 (σ, τ) (by simp)
      refine ⟨isFaceCompatibleIndexing_transposeIndexing_of_inverted hidx h₁ hpair hadj, ?_,
        hrep.tail_transposeIndexing hadj⟩
      rw [orderedBoundaryMatrix_transposeIndexing_adj hadj]
      exact (Matrix.isRUDecomposition_vineyardUpdate
        (K.isStrictlyUpperTriangular_orderedBoundaryMatrix hidx)
        (K.orderedBoundaryMatrix_mul_self idx) hRU
        (orderedBoundaryMatrix_adj_eq_zero_of_inverted hidx h₁ hpair hadj)).2
    · rw [step2QueueStep_cons_of_not_adj idx R U σ τ rest hadj]
      exact ⟨hidx, hRU, hrep.perm (List.perm_append_singleton (σ, τ) rest).symm⟩

/-- Iterated steps preserve `Step2Invariant`. -/
private theorem step2Invariant_fuel {idx₁ : K.faces ≃ Fin n}
    (h₁ : K.IsFaceCompatibleIndexing idx₁) (fuel : ℕ) {st : Step2QueueState K n}
    (hinv : Step2Invariant idx₁ st) :
    Step2Invariant idx₁ (runStep2QueueFuel fuel st) := by
  induction fuel generalizing st with
  | zero => exact hinv
  | succ fuel ih => rw [runStep2QueueFuel_succ]; exact ih (step2Invariant_step h₁ hinv)

/-- Extract the first element of a list satisfying a predicate `P`. -/
private theorem list_exists_first_of_exists {α : Type*} {P : α → Prop}
    {L : List α} (h : ∃ x ∈ L, P x) :
    ∃ L₁ x L₂, L = L₁ ++ x :: L₂ ∧ (∀ y ∈ L₁, ¬ P y) ∧ P x := by
  classical
  induction L with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons a t ih =>
    by_cases ha : P a
    · exact ⟨[], a, t, rfl, by simp, ha⟩
    · have ht : ∃ x ∈ t, P x := by
        rcases h with ⟨x, hmem, hx⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact (ha hx).elim
        · exact ⟨x, hmem', hx⟩
      rcases ih ht with ⟨L₁, x, L₂, rfl, hL₁, hx⟩
      refine ⟨a :: L₁, x, L₂, rfl, fun y hy ↦ ?_, hx⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ha
      · exact hL₁ y hy'

/-- Rotating a prefix of non-adjacent pairs moves that prefix verbatim to the back of the queue
while leaving `(idx, R, U)` unchanged. -/
private theorem runStep2QueueFuel_rotate_prefix (idx : K.faces ≃ Fin n)
    (R U : Matrix (Fin n) (Fin n) (ZMod 2))
    (L₁ T : List (K.faces × K.faces))
    (hL₁ : ∀ p ∈ L₁, ¬ AreAdjacentIndices idx p.1 p.2) :
    runStep2QueueFuel L₁.length ⟨idx, R, U, L₁ ++ T⟩ = ⟨idx, R, U, T ++ L₁⟩ := by
  induction L₁ generalizing T with
  | nil => simp
  | cons p L₁ ih =>
    rcases p with ⟨σ, τ⟩
    rw [List.length_cons, runStep2QueueFuel_succ, List.cons_append,
      step2QueueStep_cons_of_not_adj idx R U σ τ (L₁ ++ T) (hL₁ (σ, τ) (by simp)),
      List.append_assoc]
    simpa [List.append_assoc] using ih (T ++ [(σ, τ)]) (fun q hq ↦ hL₁ q (by simp [hq]))

/-- Triangular-number recursion `m + 1 + m * (m + 1) / 2 = (m + 1) * (m + 2) / 2`. -/
private theorem triangular_step (m : ℕ) :
    (m + 1) + m * (m + 1) / 2 = (m + 1) * (m + 2) / 2 := by
  have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
  rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2), Nat.add_comm]

/-- For any state satisfying `Step2Invariant`, running for `m * (m + 1) / 2` steps (where
`m = st.queue.length`) empties the queue and preserves the invariant. -/
private theorem runStep2QueueFuel_terminates {idx₁ : K.faces ≃ Fin n}
    (h₁ : K.IsFaceCompatibleIndexing idx₁) :
    ∀ m (st : Step2QueueState K n), st.queue.length = m → Step2Invariant idx₁ st →
      (runStep2QueueFuel (m * (m + 1) / 2) st).queue = [] ∧
        Step2Invariant idx₁ (runStep2QueueFuel (m * (m + 1) / 2) st) := by
  intro m
  induction m with
  | zero =>
    intro st hlen hinv
    simpa [List.eq_nil_of_length_eq_zero hlen] using hinv
  | succ m ih =>
    intro st hlen hinv
    have hne : st.idx ≠ idx₁ :=
      hinv.2.2.ne_of_ne_nil (by intro hnil; rw [hnil] at hlen; simp at hlen)
    rcases exists_adjacent_invertedPair hne with ⟨σ, τ, hpair, hadj⟩
    rcases hinv.2.2.2.2 σ τ hpair with ⟨p₀, hp₀_mem, hp₀_sym⟩
    have hex_adj : ∃ p ∈ st.queue, AreAdjacentIndices st.idx p.1 p.2 := by
      refine ⟨p₀, hp₀_mem, ?_⟩
      rw [Sym2.eq_iff] at hp₀_sym
      rcases hp₀_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hadj
      · rw [h1, h2]; exact hadj.symm
    rcases list_exists_first_of_exists hex_adj with ⟨L₁, p, L₂, hq_eq, hL₁, hp_adj⟩
    let st_rot := runStep2QueueFuel L₁.length st
    have hst_rot : st_rot = ⟨st.idx, st.matR, st.matU, p :: (L₂ ++ L₁)⟩ := by
      cases st with
      | mk idx R U q =>
        simp only at hq_eq hL₁ ⊢; subst hq_eq
        simpa [st_rot, List.cons_append] using
          runStep2QueueFuel_rotate_prefix idx R U L₁ (p :: L₂) hL₁
    let st_pop := step2QueueStep st_rot
    have hst_pop_eq : st_pop = runStep2QueueFuel (L₁.length + 1) st := by
      rw [runStep2QueueFuel_add, runStep2QueueFuel_succ, runStep2QueueFuel_zero]
    have hst_pop_queue : st_pop.queue = L₂ ++ L₁ := by
      rcases p with ⟨a, b⟩
      rw [show st_pop = step2QueueStep st_rot from rfl, hst_rot,
        step2QueueStep_cons_of_adj st.idx st.matR st.matU a b (L₂ ++ L₁) hp_adj]
    have hst_pop_len : st_pop.queue.length = m := by
      rw [hst_pop_queue]; rw [hq_eq] at hlen
      simp only [List.length_append, List.length_cons] at hlen ⊢; omega
    have hst_pop_inv : Step2Invariant idx₁ st_pop := by
      rw [hst_pop_eq]; exact step2Invariant_fuel h₁ (L₁.length + 1) hinv
    rcases ih st_pop hst_pop_len hst_pop_inv with ⟨hempty, hinv_done⟩
    have hbound : L₁.length + 1 + m * (m + 1) / 2 ≤ (m + 1) * (m + 2) / 2 := by
      rw [hq_eq] at hlen; simp only [List.length_append, List.length_cons] at hlen
      have htri := triangular_step m; omega
    obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hbound
    have hfinal : runStep2QueueFuel ((m + 1) * (m + 2) / 2) st =
        runStep2QueueFuel (m * (m + 1) / 2) st_pop := by
      rw [hrem, runStep2QueueFuel_add, runStep2QueueFuel_add, ← hst_pop_eq,
        runStep2QueueFuel_of_queue_nil rem hempty]
    rw [hfinal]
    exact ⟨hempty, hinv_done⟩

/-- **Step 2 Rotation-Queue Correctness Theorem.** Given two face-compatible simplex indexings
`idx₀` and `idx₁`, an initial $RU$ decomposition of `K.orderedBoundaryMatrix idx₀`, and any
initial queue `q₀` representing the inversion set of `(idx₀, idx₁)`, the Step 2 rotation-queue
algorithm terminates within `q₀.length * (q₀.length + 1) / 2` steps with empty queue, target
simplex indexing `idx₁`, a valid $RU$ decomposition of `K.orderedBoundaryMatrix idx₁`, and exact
persistence pairing `K.persistencePairing idx₁`. -/
theorem runStep2Queue_correct {idx₀ idx₁ : K.faces ≃ Fin n}
    {R₀ U₀ : Matrix (Fin n) (Fin n) (ZMod 2)} {q₀ : List (K.faces × K.faces)}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (h₁ : K.IsFaceCompatibleIndexing idx₁)
    (hRU₀ : (K.orderedBoundaryMatrix idx₀).IsRUDecomposition R₀ U₀)
    (hq₀ : RepresentsInversionSet idx₀ idx₁ q₀) :
    let st₁ := runStep2Queue idx₀ R₀ U₀ q₀
    st₁.queue = [] ∧
      st₁.idx = idx₁ ∧
      (K.orderedBoundaryMatrix idx₁).IsRUDecomposition st₁.matR st₁.matU ∧
      st₁.matR.colLow = K.persistencePairing idx₁ := by
  have hterm := runStep2QueueFuel_terminates h₁ q₀.length ⟨idx₀, R₀, U₀, q₀⟩ rfl ⟨h₀, hRU₀, hq₀⟩
  rcases hterm with ⟨hempty, _, hRU₁, hrep₁⟩
  have hidx₁ : (runStep2Queue idx₀ R₀ U₀ q₀).idx = idx₁ :=
    RepresentsInversionSet.eq_of_nil (by simpa [runStep2Queue, hempty] using hrep₁)
  have hRU_target : (K.orderedBoundaryMatrix idx₁).IsRUDecomposition
      (runStep2Queue idx₀ R₀ U₀ q₀).matR (runStep2Queue idx₀ R₀ U₀ q₀).matU :=
    hidx₁ ▸ hRU₁
  exact ⟨hempty, hidx₁, hRU_target, hRU_target.colLow_eq_persistencePairing⟩

/-- Any fuel value at least `q₀.length * (q₀.length + 1) / 2` yields the same terminal state
from `runStep2Queue`. -/
theorem runStep2QueueFuel_eq_runStep2Queue_of_le {idx₀ idx₁ : K.faces ≃ Fin n}
    {R₀ U₀ : Matrix (Fin n) (Fin n) (ZMod 2)} {q₀ : List (K.faces × K.faces)}
    {fuel : ℕ} (h₀ : K.IsFaceCompatibleIndexing idx₀) (h₁ : K.IsFaceCompatibleIndexing idx₁)
    (hRU₀ : (K.orderedBoundaryMatrix idx₀).IsRUDecomposition R₀ U₀)
    (hq₀ : RepresentsInversionSet idx₀ idx₁ q₀)
    (hfuel : q₀.length * (q₀.length + 1) / 2 ≤ fuel) :
    runStep2QueueFuel fuel ⟨idx₀, R₀, U₀, q₀⟩ = runStep2Queue idx₀ R₀ U₀ q₀ := by
  obtain ⟨rem, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [runStep2QueueFuel_add]
  exact runStep2QueueFuel_of_queue_nil rem (runStep2Queue_correct h₀ h₁ hRU₀ hq₀).1

end Step2Queue

end Papers.arxiv_2210_06424
