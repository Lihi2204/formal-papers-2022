module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.Model
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Young Diagram Partition Shapes and Frustration-Free Slater Ground State

Formalization of the Young diagram partition shapes of Figure 2(a)–(d) and the completely
antisymmetrized frustration-free Slater-determinant ground state for $N \ge L$ together with its
variational lower bound across the entire Hilbert space under standard Lean axioms.

## Main declarations

- **Young diagram partition shapes (Figure 2(a)–(d))**: `genericRowPartition`,
  `rowLen_ofPartition_genericRowPartition`, `rectangularPartition`,
  `rowLen_ofPartition_rectangularPartition`, `twoRowPartition`,
  `rowLen_ofPartition_twoRowPartition_zero`, `rowLen_ofPartition_twoRowPartition_one`,
  `scarredHookPartition`, `rowLen_ofPartition_scarredHookPartition`.
- **Frustration-free ground state ($N \ge L$)**: `slaterGroundState`, `slaterGroundState_def`,
  `normSq_slaterGroundState`, `slaterGroundState_ne_zero`, `transpositionOp_slaterGroundState`,
  `anisotropyOp_slaterGroundState`, `hamiltonian_slaterGroundState`, `re_inner_hamiltonian_ge`,
  `re_inner_hamiltonian_slaterGroundState`.

## Source correspondence

- Source: `AFMXXZPRB2nd.tex` (`arXiv:2205.03425v1`).
- Figure 2 (`\label{fig:Youngtab}`, lines 416–420): `genericRowPartition` (Fig. 2(a)),
  `rectangularPartition` (Fig. 2(b)), `twoRowPartition` (Fig. 2(c)),
  `scarredHookPartition` (Fig. 2(d)).
- Section III.A (`\label{sec:sing}`, lines 133–138, 369) and Section V.A (`\label{sec:entropy}`,
  lines 475–478): `slaterGroundState`, `normSq_slaterGroundState`,
  `transpositionOp_slaterGroundState`, `anisotropyOp_slaterGroundState`,
  `hamiltonian_slaterGroundState`, `re_inner_hamiltonian_ge`,
  `re_inner_hamiltonian_slaterGroundState`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_03425

/-! ### 1. Young diagram partition shapes (Figure 2(a)–(d)) -/

private lemma rowLen_ofPartition_eq_of_sort_parts {n : ℕ} (p : Nat.Partition n)
    {w : List ℕ} (hw : p.parts.sort (· ≥ ·) = w) :
    (∀ (i : ℕ) (hi : i < w.length), (YoungDiagram.ofPartition p).rowLen i = w[i]) ∧
      (∀ i : ℕ, w.length ≤ i → (YoungDiagram.ofPartition p).rowLen i = 0) := by
  have hrl : (YoungDiagram.ofPartition p).rowLens = w :=
    (YoungDiagram.rowLens_ofPartition_eq_sort_parts p).trans hw
  have hcol : (YoungDiagram.ofPartition p).colLen 0 = w.length := by
    rw [← YoungDiagram.length_rowLens, hrl]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hi' : i < (YoungDiagram.ofPartition p).rowLens.length := by rwa [hrl]
    rw [← YoungDiagram.get_rowLens (h := hi')]
    simp [hrl]
  · by_contra hne
    have hpos : 0 < (YoungDiagram.ofPartition p).rowLen i := Nat.pos_of_ne_zero hne
    have hmem : (i, 0) ∈ YoungDiagram.ofPartition p :=
      YoungDiagram.mem_iff_lt_rowLen.mpr hpos
    have hlt : i < (YoungDiagram.ofPartition p).colLen 0 :=
      YoungDiagram.mem_iff_lt_colLen.mp hmem
    omega

/-- Generic sector Young partition $[n_1, \dots, n_m]$ (Figure 2(a)) built from positive
row lengths summing to $L$. -/
def genericRowPartition (L m : ℕ) (n : Fin m → ℕ) (hpos : ∀ i, 0 < n i)
    (hsum : ∑ i, n i = L) : Nat.Partition L where
  parts := (List.ofFn n : Multiset ℕ)
  parts_pos := by
    intro x hx
    rw [Multiset.mem_coe, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hpos i
  parts_sum := by
    rw [Multiset.sum_coe, List.sum_ofFn, hsum]

@[simp]
theorem genericRowPartition_parts_card (L m : ℕ) (n : Fin m → ℕ)
    (hpos : ∀ i, 0 < n i) (hsum : ∑ i, n i = L) :
    (genericRowPartition L m n hpos hsum).parts.card = m := by
  simp [genericRowPartition]

/-- Row lengths of `genericRowPartition` when the row lengths are weakly decreasing
($n_0 \ge n_1 \ge \dots \ge n_{m-1}$). -/
theorem rowLen_ofPartition_genericRowPartition (L m : ℕ) (n : Fin m → ℕ)
    (hpos : ∀ i, 0 < n i) (hsum : ∑ i, n i = L) (hant : Antitone n) (i : ℕ) :
    (YoungDiagram.ofPartition (genericRowPartition L m n hpos hsum)).rowLen i =
      if h : i < m then n ⟨i, h⟩ else 0 := by
  have hpair : (List.ofFn n).Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp only [List.length_ofFn] at ha hb
    simp only [List.getElem_ofFn]
    exact hant hab.le
  have hw_sort : (genericRowPartition L m n hpos hsum).parts.sort (· ≥ ·) = List.ofFn n := by
    simp only [genericRowPartition]
    rw [Multiset.coe_sort, List.mergeSort_eq_self _ hpair]
  obtain ⟨hlt, hge⟩ := rowLen_ofPartition_eq_of_sort_parts _ hw_sort
  have hlen : (List.ofFn n).length = m := List.length_ofFn
  split_ifs with hi
  · have hi' : i < (List.ofFn n).length := by omega
    have hget := hlt i hi'
    simpa [List.getElem_ofFn] using hget
  · have hge' : (List.ofFn n).length ≤ i := by omega
    exact hge i hge'

/-- Rectangular Young diagram partition $[l^s]$ (Figure 2(b)) with $s$ rows of length $l$. -/
def rectangularPartition (s l : ℕ) (hl : 0 < l) : Nat.Partition (s * l) where
  parts := Multiset.replicate s l
  parts_pos hi := (Multiset.mem_replicate.mp hi).2 ▸ hl
  parts_sum := by simp

@[simp]
theorem rectangularPartition_parts (s l : ℕ) (hl : 0 < l) :
    (rectangularPartition s l hl).parts = Multiset.replicate s l := by
  rfl

/-- Part count of `rectangularPartition s l hl` is $s$. -/
theorem rectangularPartition_parts_card (s l : ℕ) (hl : 0 < l) :
    (rectangularPartition s l hl).parts.card = s := by
  simp

/-- Decreasingly sorted parts of `rectangularPartition s l hl`. -/
theorem rectangularPartition_sort_parts (s l : ℕ) (hl : 0 < l) :
    (rectangularPartition s l hl).parts.sort (· ≥ ·) = List.replicate s l := by
  rw [rectangularPartition_parts, ← Multiset.coe_replicate, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (List.pairwise_replicate.mpr (Or.inr le_rfl))

@[simp]
theorem rowLen_ofPartition_rectangularPartition (s l : ℕ) (hl : 0 < l) (i : ℕ) :
    (YoungDiagram.ofPartition (rectangularPartition s l hl)).rowLen i =
      if i < s then l else 0 := by
  obtain ⟨hlt, hge⟩ := rowLen_ofPartition_eq_of_sort_parts
    (rectangularPartition s l hl) (rectangularPartition_sort_parts s l hl)
  have hlen : (List.replicate s l).length = s := List.length_replicate
  split_ifs with hi
  · have hi' : i < (List.replicate s l).length := by omega
    simpa using hlt i hi'
  · have hge' : (List.replicate s l).length ≤ i := by omega
    exact hge i hge'

/-- Two-row Young diagram partition $[n_1, L - n_1]$ (Figure 2(c)) for $L - n_1 \le n_1 \le L$. -/
def twoRowPartition (L n₁ : ℕ) (hn₁ : n₁ ≤ L) (h₂ : L - n₁ ≤ n₁) : Nat.Partition L :=
  let w : List ℕ := if n₁ = 0 then [] else if n₁ = L then [n₁] else [n₁, L - n₁]
  have hw : w.SortedGE := by
    dsimp [w]
    split_ifs
    · exact List.sortedGE_nil
    · exact (List.pairwise_singleton _ _).sortedGE
    · exact (List.pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_singleton] at hy
        exact hy ▸ h₂, List.pairwise_singleton _ _⟩).sortedGE
  have hpos : ∀ x ∈ w, 0 < x := by
    intro x hx
    dsimp [w] at hx
    split_ifs at hx with h0 hL
    · simp at hx
    · simp only [List.mem_singleton] at hx
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  have hcard : (YoungDiagram.ofRowLens w hw).card = L := by
    rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos]
    dsimp [w]
    split_ifs <;> simp <;> omega
  (YoungDiagram.ofRowLens w hw).toPartition hcard

private lemma twoRowPartition_sort_parts {L n₁ : ℕ} (hn₁ : n₁ ≤ L) (h₂ : L - n₁ ≤ n₁) :
    (twoRowPartition L n₁ hn₁ h₂).parts.sort (· ≥ ·) =
      if n₁ = 0 then [] else if n₁ = L then [n₁] else [n₁, L - n₁] := by
  let w : List ℕ := if n₁ = 0 then [] else if n₁ = L then [n₁] else [n₁, L - n₁]
  have hw : w.SortedGE := by
    dsimp [w]
    split_ifs
    · exact List.sortedGE_nil
    · exact (List.pairwise_singleton _ _).sortedGE
    · exact (List.pairwise_cons.mpr ⟨fun y hy ↦ by
        simp only [List.mem_singleton] at hy
        exact hy ▸ h₂, List.pairwise_singleton _ _⟩).sortedGE
  have hpos : ∀ x ∈ w, 0 < x := by
    intro x hx
    dsimp [w] at hx
    split_ifs at hx with h0 hL
    · simp at hx
    · simp only [List.mem_singleton] at hx
      omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  have hparts : (twoRowPartition L n₁ hn₁ h₂).parts = (w : Multiset ℕ) := by
    dsimp only [twoRowPartition, YoungDiagram.toPartition]
    rw [YoungDiagram.rowLens_ofRowLens_eq_self hpos]
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hw.pairwise

@[simp]
theorem twoRowPartition_parts_card_of_lt (L n₁ : ℕ) (hn₁ : n₁ < L)
    (h₂ : L - n₁ ≤ n₁) :
    (twoRowPartition L n₁ hn₁.le h₂).parts.card = 2 := by
  have hcard : (twoRowPartition L n₁ hn₁.le h₂).parts.card =
      ((twoRowPartition L n₁ hn₁.le h₂).parts.sort (· ≥ ·)).length :=
    (Multiset.length_sort (· ≥ ·)).symm
  rw [hcard, twoRowPartition_sort_parts hn₁.le h₂]
  have h0 : n₁ ≠ 0 := by omega
  simp [h0, hn₁.ne]

/-- Part count of `twoRowPartition L n₁ hn₁ h₂` is at most $2$. -/
theorem twoRowPartition_parts_card_le (L n₁ : ℕ) (hn₁ : n₁ ≤ L)
    (h₂ : L - n₁ ≤ n₁) :
    (twoRowPartition L n₁ hn₁ h₂).parts.card ≤ 2 := by
  have hcard : (twoRowPartition L n₁ hn₁ h₂).parts.card =
      ((twoRowPartition L n₁ hn₁ h₂).parts.sort (· ≥ ·)).length :=
    (Multiset.length_sort (· ≥ ·)).symm
  rw [hcard, twoRowPartition_sort_parts hn₁ h₂]
  split_ifs <;> simp

@[simp]
theorem rowLen_ofPartition_twoRowPartition_zero (L n₁ : ℕ) (hn₁ : n₁ ≤ L)
    (h₂ : L - n₁ ≤ n₁) :
    (YoungDiagram.ofPartition (twoRowPartition L n₁ hn₁ h₂)).rowLen 0 = n₁ := by
  obtain ⟨hlt, hge⟩ := rowLen_ofPartition_eq_of_sort_parts
    (twoRowPartition L n₁ hn₁ h₂) (twoRowPartition_sort_parts hn₁ h₂)
  split_ifs at hlt hge with h0 hL
  · subst h0
    simpa using hge 0 (by simp)
  · subst hL
    simpa using hlt 0 (by simp)
  · simpa using hlt 0 (by simp)

@[simp]
theorem rowLen_ofPartition_twoRowPartition_one (L n₁ : ℕ) (hn₁ : n₁ ≤ L)
    (h₂ : L - n₁ ≤ n₁) :
    (YoungDiagram.ofPartition (twoRowPartition L n₁ hn₁ h₂)).rowLen 1 = L - n₁ := by
  obtain ⟨hlt, hge⟩ := rowLen_ofPartition_eq_of_sort_parts
    (twoRowPartition L n₁ hn₁ h₂) (twoRowPartition_sort_parts hn₁ h₂)
  split_ifs at hlt hge with h0 hL
  · subst h0
    have hL0 : L = 0 := by omega
    subst hL0
    simpa using hge 1 (by simp)
  · subst hL
    simpa [Nat.sub_self] using hge 1 (by simp)
  · simpa using hlt 1 (by simp)

@[simp]
theorem rowLen_ofPartition_twoRowPartition_of_two_le (L n₁ : ℕ) (hn₁ : n₁ ≤ L)
    (h₂ : L - n₁ ≤ n₁) {i : ℕ} (hi : 2 ≤ i) :
    (YoungDiagram.ofPartition (twoRowPartition L n₁ hn₁ h₂)).rowLen i = 0 := by
  obtain ⟨_, hge⟩ := rowLen_ofPartition_eq_of_sort_parts
    (twoRowPartition L n₁ hn₁ h₂) (twoRowPartition_sort_parts hn₁ h₂)
  refine hge i ?_
  split_ifs <;> simp <;> omega

/-- Scarred hook Young diagram partition $[L - s + 1, 1^{s-1}]$ (Figure 2(d)) with $s$ rows,
first row $L - s + 1$, and $s - 1$ tail rows of length $1$. -/
def scarredHookPartition (L s : ℕ) (hs : 1 ≤ s) (hL : s ≤ L) : Nat.Partition L where
  parts := (L - s + 1) ::ₘ Multiset.replicate (s - 1) 1
  parts_pos := by
    intro x hx
    rw [Multiset.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · rw [(Multiset.mem_replicate.mp hx).2]
      exact Nat.one_pos
  parts_sum := by
    simp only [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

@[simp]
theorem scarredHookPartition_parts_card (L s : ℕ) (hs : 1 ≤ s) (hL : s ≤ L) :
    (scarredHookPartition L s hs hL).parts.card = s := by
  simp only [scarredHookPartition, Multiset.card_cons, Multiset.card_replicate]
  omega

@[simp]
theorem scarredHookPartition_sort_parts (L s : ℕ) (hs : 1 ≤ s) (hL : s ≤ L) :
    (scarredHookPartition L s hs hL).parts.sort (· ≥ ·) =
      (L - s + 1) :: List.replicate (s - 1) 1 := by
  have hpair : ((L - s + 1) :: List.replicate (s - 1) 1).Pairwise (· ≥ ·) := by
    rw [List.pairwise_cons]
    refine ⟨fun y hy ↦ ?_, List.pairwise_replicate.mpr (Or.inr le_rfl)⟩
    rw [List.eq_of_mem_replicate hy]
    omega
  have hcoe : (((L - s + 1) :: List.replicate (s - 1) 1 : List ℕ) : Multiset ℕ) =
      (scarredHookPartition L s hs hL).parts := by
    change (L - s + 1) ::ₘ ((List.replicate (s - 1) 1 : List ℕ) : Multiset ℕ) =
      (L - s + 1) ::ₘ Multiset.replicate (s - 1) 1
    rw [Multiset.coe_replicate]
  rw [← hcoe, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hpair

/-- Row lengths of the Young diagram of `scarredHookPartition L s hs hL`. -/
theorem rowLen_ofPartition_scarredHookPartition (L s : ℕ) (hs : 1 ≤ s) (hL : s ≤ L)
    (i : ℕ) :
    (YoungDiagram.ofPartition (scarredHookPartition L s hs hL)).rowLen i =
      if i = 0 then L - s + 1 else if i < s then 1 else 0 := by
  obtain ⟨hlt, hge⟩ := rowLen_ofPartition_eq_of_sort_parts
    (scarredHookPartition L s hs hL) (scarredHookPartition_sort_parts L s hs hL)
  have hlen : ((L - s + 1) :: List.replicate (s - 1) 1).length = s := by
    simp only [List.length_cons, List.length_replicate]
    omega
  rcases eq_or_ne i 0 with rfl | hi0
  · have h0 : 0 < ((L - s + 1) :: List.replicate (s - 1) 1).length := by omega
    simpa using hlt 0 h0
  · by_cases his : i < s
    · have hi' : i < ((L - s + 1) :: List.replicate (s - 1) 1).length := by omega
      have hget := hlt i hi'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      simp only [List.getElem_cons_succ, List.getElem_replicate] at hget
      simp [his, hget]
    · have hge' : ((L - s + 1) :: List.replicate (s - 1) 1).length ≤ i := by omega
      simp [hi0, his, hge i hge']

@[simp]
theorem rowLen_ofPartition_scarredHookPartition_zero (L s : ℕ) (hs : 1 ≤ s)
    (hL : s ≤ L) :
    (YoungDiagram.ofPartition (scarredHookPartition L s hs hL)).rowLen 0 = L - s + 1 := by
  simp [rowLen_ofPartition_scarredHookPartition]

/-- Each tail row $1 \le i < s$ of `scarredHookPartition L s hs hL` has length $1$. -/
theorem rowLen_ofPartition_scarredHookPartition_pos (L s : ℕ) (hs : 1 ≤ s)
    (hL : s ≤ L) {i : ℕ} (hi0 : 0 < i) (his : i < s) :
    (YoungDiagram.ofPartition (scarredHookPartition L s hs hL)).rowLen i = 1 := by
  simp [rowLen_ofPartition_scarredHookPartition, hi0.ne', his]

/-- Every row of `scarredHookPartition L s hs hL` with index $i \ge s$ has length $0$. -/
theorem rowLen_ofPartition_scarredHookPartition_of_le (L s : ℕ) (hs : 1 ≤ s)
    (hL : s ≤ L) {i : ℕ} (hsi : s ≤ i) :
    (YoungDiagram.ofPartition (scarredHookPartition L s hs hL)).rowLen i = 0 := by
  have hi0 : i ≠ 0 := by omega
  have his : ¬ i < s := by omega
  simp [rowLen_ofPartition_scarredHookPartition, hi0, his]

/-! ### 2. Frustration-free ground state for $N \ge L$ -/

/-- Completely antisymmetrized Slater-determinant ground state
$|\mathrm{GS}\rangle = \sum_{\sigma \in \mathfrak{S}_L} \mathrm{sgn}(\sigma) |c \circ \sigma\rangle$
for an injective color assignment $c : \mathrm{Fin}\, L \hookrightarrow \mathrm{Fin}\, N$
(which exists whenever $N \ge L$). -/
noncomputable def slaterGroundState (L N : ℕ) (c : Fin L ↪ Fin N) : SpinChainSpace L N :=
  ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℂ) • basisKet (c ∘ σ)

/-- Defining permutation-sum formula for `slaterGroundState`. -/
theorem slaterGroundState_def (L N : ℕ) (c : Fin L ↪ Fin N) :
    slaterGroundState L N c =
      ∑ σ : Equiv.Perm (Fin L), (Equiv.Perm.sign σ : ℂ) • basisKet (c ∘ σ) := by
  rfl

/-- Squared norm of the unnormalized Slater ground state is $\|\psi_{\mathrm{GS}}\|^2 = L!$. -/
theorem normSq_slaterGroundState (L N : ℕ) (c : Fin L ↪ Fin N) :
    ‖slaterGroundState L N c‖ ^ 2 = (Nat.factorial L : ℝ) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp only [slaterGroundState, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    inner_basisKet]
  have hinj : ∀ σ τ : Equiv.Perm (Fin L), (c ∘ τ = c ∘ σ) ↔ τ = σ :=
    fun σ τ ↦ ⟨fun h ↦ Equiv.ext fun i ↦ c.injective (congrFun h i), fun h ↦ h ▸ rfl⟩
  simp_rw [hinj]
  have hdiag : ∀ σ : Equiv.Perm (Fin L),
      (∑ τ : Equiv.Perm (Fin L),
        starRingEnd ℂ (Equiv.Perm.sign τ : ℂ) * (if τ = σ then (1 : ℂ) else 0)) =
        starRingEnd ℂ (Equiv.Perm.sign σ : ℂ) := by
    intro σ
    rw [Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; simp [hne]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ σ))
  have hterm : ∀ σ : Equiv.Perm (Fin L),
      (Equiv.Perm.sign σ : ℂ) *
        (∑ τ : Equiv.Perm (Fin L),
          starRingEnd ℂ (Equiv.Perm.sign τ : ℂ) * (if τ = σ then (1 : ℂ) else 0)) = 1 := by
    intro σ
    rw [hdiag σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ]
  simp [Fintype.card_perm]

/-- The unnormalized Slater ground state is nonzero for every $L, N$ and embedding $c$. -/
theorem slaterGroundState_ne_zero (L N : ℕ) (c : Fin L ↪ Fin N) :
    slaterGroundState L N c ≠ 0 := by
  intro h0
  have hsq := normSq_slaterGroundState L N c
  rw [h0, norm_zero] at hsq
  norm_num at hsq
  have hpos : (0 : ℝ) < (Nat.factorial L : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos L)
  linarith

/-- Every nearest-neighbor transposition $P_{i,i+1}$ acts by $-1$ on `slaterGroundState`
when $L \ge 2$. -/
theorem transpositionOp_slaterGroundState (L N : ℕ) [NeZero L] (hL : 2 ≤ L)
    (c : Fin L ↪ Fin N) (i : Fin L) :
    transpositionOp L N i (slaterGroundState L N c) = -slaterGroundState L N c := by
  have hne : i ≠ i + 1 := fin_ne_add_one_of_two_le hL i
  simp only [slaterGroundState, map_sum, map_smul, transpositionOp_basisKet,
    ← Finset.sum_neg_distrib]
  refine (Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i (i + 1))) _ _ fun σ ↦ ?_).symm
  have hcomp : (c ∘ (σ * Equiv.swap i (i + 1))) ∘ Equiv.swap i (i + 1) = c ∘ σ := by
    ext k; simp
  have hsgn : (Equiv.Perm.sign (σ * Equiv.swap i (i + 1)) : ℂ) =
      -(Equiv.Perm.sign σ : ℂ) := by
    rw [map_mul, Equiv.Perm.sign_swap hne]
    simp
  simp only [Equiv.coe_mulRight, hsgn, neg_smul]
  rw [hcomp]

/-- Every nearest-neighbor anisotropy projector $C_{i,i+1}$ annihilates `slaterGroundState`
when $L \ge 2$. -/
theorem anisotropyOp_slaterGroundState (L N : ℕ) [NeZero L] (hL : 2 ≤ L)
    (c : Fin L ↪ Fin N) (i : Fin L) :
    anisotropyOp L N i (slaterGroundState L N c) = 0 := by
  have hne : i ≠ i + 1 := fin_ne_add_one_of_two_le hL i
  simp only [slaterGroundState, map_sum, map_smul]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hneq : (c ∘ σ) i ≠ (c ∘ σ) (i + 1) :=
    fun heq ↦ hne (σ.injective (c.injective heq))
  simp only [anisotropyOp_basisKet, hneq, ↓reduceIte, smul_zero]

/-- For $L \ge 2$, `slaterGroundState` is an exact eigenstate of $H(\Delta)$ with eigenvalue
$-L$ independent of $\Delta$. -/
theorem hamiltonian_slaterGroundState (L N : ℕ) [NeZero L] (hL : 2 ≤ L)
    (Δ : ℝ) (c : Fin L ↪ Fin N) :
    hamiltonian L N Δ (slaterGroundState L N c) =
      (-L : ℂ) • slaterGroundState L N c := by
  rw [hamiltonian_apply]
  have hterm : ∀ i : Fin L,
      transpositionOp L N i (slaterGroundState L N c) +
        (2 * (Δ : ℂ)) • anisotropyOp L N i (slaterGroundState L N c) =
        -slaterGroundState L N c := by
    intro i
    rw [transpositionOp_slaterGroundState L N hL c i,
      anisotropyOp_slaterGroundState L N hL c i, smul_zero, add_zero]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp [neg_smul, ← Nat.cast_smul_eq_nsmul ℂ]

private lemma re_inner_transpositionOp_ge {L N : ℕ} [NeZero L] (i : Fin L)
    (ψ : SpinChainSpace L N) :
    -(‖ψ‖ ^ 2) ≤ (inner ℂ ψ (transpositionOp L N i ψ)).re := by
  have habs : |(inner ℂ ψ (transpositionOp L N i ψ)).re| ≤ ‖ψ‖ ^ 2 := by
    calc |(inner ℂ ψ (transpositionOp L N i ψ)).re|
      _ ≤ ‖inner ℂ ψ (transpositionOp L N i ψ)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ψ‖ * ‖transpositionOp L N i ψ‖ := norm_inner_le_norm _ _
      _ = ‖ψ‖ ^ 2 := by rw [transpositionOp_def, norm_swapOp, sq]
  exact neg_le_of_abs_le habs

private lemma inner_anisotropyOp_eq_ofReal {L N : ℕ} [NeZero L] (i : Fin L)
    (ψ : SpinChainSpace L N) :
    inner ℂ ψ (anisotropyOp L N i ψ) =
      ((∑ c : Fin L → Fin N, if c i = c (i + 1) then ‖ψ c‖ ^ 2 else 0 : ℝ) : ℂ) := by
  rw [PiLp.inner_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [anisotropyOp_apply]
  split_ifs <;> simp

/-- Variational frustration-free ground-state lower bound: for any $\Delta \ge 0$ and any
state $\psi \in (\mathbb{C}^N)^{\otimes L}$,
$\mathrm{Re}\langle \psi, H(\Delta)\psi\rangle \ge -L\|\psi\|^2$. -/
theorem re_inner_hamiltonian_ge (L N : ℕ) [NeZero L] (Δ : ℝ) (hΔ : 0 ≤ Δ)
    (ψ : SpinChainSpace L N) :
    -(L : ℝ) * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (hamiltonian L N Δ ψ)).re := by
  rw [hamiltonian_apply, inner_sum, Complex.re_sum]
  have hbond : ∀ i : Fin L,
      -(‖ψ‖ ^ 2) ≤
        (inner ℂ ψ (transpositionOp L N i ψ +
          (2 * (Δ : ℂ)) • anisotropyOp L N i ψ)).re := by
    intro i
    rw [inner_add_right, inner_smul_right, Complex.add_re, inner_anisotropyOp_eq_ofReal]
    have h1 : -(‖ψ‖ ^ 2) ≤ (inner ℂ ψ (transpositionOp L N i ψ)).re :=
      re_inner_transpositionOp_ge i ψ
    have h2 : 0 ≤ ((2 * (Δ : ℂ)) *
        ((∑ c : Fin L → Fin N, if c i = c (i + 1) then ‖ψ c‖ ^ 2 else 0 : ℝ) : ℂ)).re := by
      have hcast : (2 * (Δ : ℂ)) *
          ((∑ c : Fin L → Fin N, if c i = c (i + 1) then ‖ψ c‖ ^ 2 else 0 : ℝ) : ℂ) =
          (((2 * Δ) * ∑ c : Fin L → Fin N,
            if c i = c (i + 1) then ‖ψ c‖ ^ 2 else 0 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.ofReal_re]
      refine mul_nonneg (by linarith) (Finset.sum_nonneg fun c _ ↦ ?_)
      split_ifs <;> positivity
    linarith
  have hsum : (∑ _ : Fin L, -(‖ψ‖ ^ 2)) ≤
      ∑ i : Fin L,
        (inner ℂ ψ (transpositionOp L N i ψ +
          (2 * (Δ : ℂ)) • anisotropyOp L N i ψ)).re :=
    Finset.sum_le_sum fun i _ ↦ hbond i
  simpa [Finset.sum_const, nsmul_eq_mul, neg_mul] using hsum

/-- For $L \ge 2$, `slaterGroundState` achieves the exact variational ground-state energy
$-L \|\psi_{\mathrm{GS}}\|^2 = -L \cdot L!$. -/
theorem re_inner_hamiltonian_slaterGroundState (L N : ℕ) [NeZero L] (hL : 2 ≤ L)
    (Δ : ℝ) (c : Fin L ↪ Fin N) :
    (inner ℂ (slaterGroundState L N c)
        (hamiltonian L N Δ (slaterGroundState L N c))).re =
      -(L : ℝ) * ‖slaterGroundState L N c‖ ^ 2 := by
  rw [hamiltonian_slaterGroundState L N hL Δ c, inner_smul_right,
    inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap]
  rw [← Complex.ofReal_pow (‖slaterGroundState L N c‖) 2, ← Complex.ofReal_natCast L,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

end Papers.arxiv_2205_03425

end
