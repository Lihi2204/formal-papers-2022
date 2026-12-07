module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.Basic
public import PaperLib.Dynamics.Surface.KeaneMinimality

/-!
# Irreducible Leaf Matrices of Complete Non-Ambiguous Trees

This module characterizes the permutation matrices arising as leaf matrices of complete
non-ambiguous matrices (CNMs) via `Dynamics.IsIrreduciblePerm`
(`PaperLib.Dynamics.Surface.KeaneMinimality`).

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.isIrreduciblePerm_iff_forall_prefix` and
  `decidableIsIrreduciblePerm`: pointwise prefix characterization and decidability for
  `Dynamics.IsIrreduciblePerm`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.exists_perm_strict_prefix_not_leafMatrix`:
  counterexample showing that strict `1 < j < n` prefix non-invariance fails for
  `σ = Equiv.swap 1 2 : Equiv.Perm (Fin 3)`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.enclosedRows`, `stepPerm`, `mkStepCNM`,
  `mkStepCNM_perm`, `mkStepCNM_ne_of_choice_ne`, `exists_two_cnm_of_enclosedRows_nonempty`, and
  `mkStepCNM_injective`: the inductive step constructor and two-choice property for enclosed
  leaves.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.exists_cnm_perm_eq_iff_isIrreduciblePerm` and
  `exists_cnm_leafMatrix_eq_iff_isIrreduciblePerm`: a permutation (or permutation matrix) arises
  from a CNM of size `0 < n` if and only if it is irreducible.

## Source correspondence

Corresponds to Section 3 (Definition 3.1, Theorem 3.3, and Remark 3.6) of Daniel Chen and
Sebastian Ohlig, *Associated Permutations of Complete Non-Ambiguous Trees*, `arXiv:2210.11117v6`
(`0 < n` makes the nonempty matrix domain explicit, as `CNM 0` is empty while
`Dynamics.IsIrreduciblePerm (1 : Equiv.Perm (Fin 0))` holds vacuously).

## Formalization Notes

- Definition 3.1 (`main.tex`, line 269) states irreducibility with strict bounds `1 < j < n` rather
  than `1 ≤ j < n`, omitting the `j = 1` fixed-point prefix `{1}` (`0` in `0`-indexed `Fin n`).
  `exists_perm_strict_prefix_not_leafMatrix` proves that `Equiv.swap 1 2 : Equiv.Perm (Fin 3)`
  satisfies the strict `1 < j < 3` condition yet is realized by no `CNM 3`.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Upstream Irreducible-Permutation Bridge -/

private theorem finset_image_eq_self_iff {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : Equiv.Perm α) : S.image σ = S ↔ ∀ x ∈ S, σ x ∈ S :=
  ⟨fun h x hx ↦ h ▸ Finset.mem_image_of_mem σ hx, fun h ↦
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr h)
      (by rw [Finset.card_image_of_injective S σ.injective])⟩

/-- A permutation `σ` on `Fin n` is irreducible in the sense of `Dynamics.IsIrreduciblePerm` if
and only if no proper nonempty prefix `{i : Fin n | i.val < j}` (`0 < j < n`) is mapped into
itself by `σ`. -/
theorem isIrreduciblePerm_iff_forall_prefix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Dynamics.IsIrreduciblePerm σ ↔
      ∀ j : ℕ, 0 < j → j < n → ¬ ∀ i : Fin n, i.val < j → (σ i).val < j := by
  rw [Dynamics.isIrreduciblePerm_iff]
  refine forall₃_congr fun j _ _ ↦ not_congr ?_
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val < j
  have hcoe : (S : Set (Fin n)) = {i : Fin n | i.val < j} := by
    ext i; simp [S]
  rw [← hcoe, ← Finset.coe_image, Finset.coe_inj, finset_image_eq_self_iff]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `Finset`-image characterization of `Dynamics.IsIrreduciblePerm`. -/
theorem isIrreduciblePerm_iff_image_ne {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Dynamics.IsIrreduciblePerm σ ↔
      ∀ j : ℕ, 0 < j → j < n →
        (Finset.univ.filter fun i : Fin n ↦ i.val < j).image σ ≠
          Finset.univ.filter fun i : Fin n ↦ i.val < j := by
  rw [isIrreduciblePerm_iff_forall_prefix]
  refine forall₃_congr fun j _ _ ↦ not_congr ?_
  have hiff := finset_image_eq_self_iff (Finset.univ.filter fun i : Fin n ↦ i.val < j) σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiff
  exact hiff.symm

/-- Decidability of `Dynamics.IsIrreduciblePerm` on `Fin n`. -/
def decidableIsIrreduciblePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Decidable (Dynamics.IsIrreduciblePerm σ) :=
  decidable_of_iff
    (∀ j : Fin n, 0 < j.val → ¬ ∀ i : Fin n, i.val < j.val → (σ i).val < j.val)
    ((isIrreduciblePerm_iff_forall_prefix σ).trans
      ⟨fun h (j : Fin n) hj ↦ h j.val hj j.isLt, fun h j hj hjn ↦ h ⟨j, hjn⟩ hj⟩).symm

/-- Boundary witness at `n = 0`: `CNM 0` is empty while the unique permutation on `Fin 0` is
vacuously irreducible. -/
theorem not_exists_cnm_zero_and_isIrreduciblePerm_one :
    (¬ ∃ M : CNM 0, M.perm = 1) ∧ Dynamics.IsIrreduciblePerm (1 : Equiv.Perm (Fin 0)) := by
  refine ⟨fun ⟨M, _⟩ ↦ IsEmpty.false M, ?_⟩
  rw [Dynamics.isIrreduciblePerm_iff]
  intro k _ hk0
  omega

private theorem prefix_closed_symm {n : ℕ} {σ : Equiv.Perm (Fin n)} {j : ℕ}
    (h : ∀ i : Fin n, i.val < j → (σ i).val < j) :
    ∀ k : Fin n, k.val < j → (σ.symm k).val < j := by
  let S := Finset.univ.filter fun i : Fin n ↦ i.val < j
  have himg : S.image σ = S := (finset_image_eq_self_iff S σ).mpr fun x hx ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  intro k hk
  have hkS : k ∈ S.image σ := himg.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  rcases Finset.mem_image.mp hkS with ⟨i, hiS, hik⟩
  exact (hik ▸ σ.symm_apply_apply i : σ.symm k = i) ▸ (Finset.mem_filter.mp hiS).2

/-! ### Necessity of Irreducibility and Strict-Prefix Counterexample -/

/-- The associated permutation of any complete non-ambiguous matrix is irreducible. -/
theorem isIrreduciblePerm_of_cnm_perm {n : ℕ} {M : CNM n} {σ : Equiv.Perm (Fin n)}
    (hM : M.perm = σ) : Dynamics.IsIrreduciblePerm σ := by
  rw [isIrreduciblePerm_iff_forall_prefix]
  intro j hj0 hjn hclosed
  have hsymm := prefix_closed_symm hclosed
  have hquad : ∀ p ∈ M.vertices, j ≤ p.1.val ↔ j ≤ p.2.val := fun ⟨r, c⟩ hp ↦
    ⟨fun hr ↦ by
      by_contra hlt
      push Not at hlt
      have hle := M.le_perm_symm_of_mem hp
      rw [hM] at hle
      exact Nat.not_lt_of_ge hr (lt_of_le_of_lt hle (hsymm c hlt)),
     fun hc ↦ by
      by_contra hlt
      push Not at hlt
      have hle := M.le_perm_of_mem hp
      rw [hM] at hle
      exact Nat.not_lt_of_ge hc (lt_of_le_of_lt hle (hclosed r hlt))⟩
  let T := M.vertices.filter fun p : Fin n × Fin n ↦ j ≤ p.1.val
  obtain ⟨c₀, hc₀⟩ := M.row_nonempty ⟨j, hjn⟩
  obtain ⟨p, hpT, hmin⟩ := T.exists_min_image (fun p : Fin n × Fin n ↦ p.1.val + p.2.val)
    ⟨(⟨j, hjn⟩, c₀), Finset.mem_filter.mpr ⟨hc₀, le_rfl⟩⟩
  rcases Finset.mem_filter.mp hpT with ⟨hp, hp1⟩
  have hne : p ≠ M.root := fun heq ↦ by
    have : p.1.val = 0 := by rw [heq, M.root_fst_val]
    omega
  rcases M.nonAmbiguous p hp hne with ⟨⟨q, hq, hq1, hq2⟩, _⟩ | ⟨⟨q, hq, hq2, hq1⟩, _⟩
  · have hsum := hmin q (Finset.mem_filter.mpr ⟨hq, hq1 ▸ hp1⟩)
    have : q.1.val = p.1.val := congrArg Fin.val hq1
    have : q.2.val < p.2.val := hq2
    omega
  · have hsum := hmin q (Finset.mem_filter.mpr
      ⟨hq, (hquad q hq).mpr ((congrArg Fin.val hq2) ▸ (hquad p hp).mp hp1)⟩)
    have : q.2.val = p.2.val := congrArg Fin.val hq2
    have : q.1.val < p.1.val := hq1
    omega

/-- Counterexample showing that replacing `1 ≤ j < n` (`0 < j < n` in `0`-indexed `Fin n`) by
strict `1 < j < n` in the irreducibility condition fails for `n = 3`: `Equiv.swap 1 2` fixes `0`, so
every `j` with `1 < j < 3` moves `{0, 1}` outside itself, yet no `CNM 3` has associated
permutation `Equiv.swap 1 2`. -/
theorem exists_perm_strict_prefix_not_leafMatrix :
    ∃ σ : Equiv.Perm (Fin 3),
      (∀ j : ℕ, 1 < j → j < 3 → ¬ ∀ i : Fin 3, i.val < j → (σ i).val < j) ∧
      ¬ ∃ M : CNM 3, M.perm = σ := by
  refine ⟨Equiv.swap (1 : Fin 3) 2, fun j hj1 hj3 hclosed ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · have hj2 : j = 2 := by omega
    subst hj2
    have hlt := hclosed 1 (by decide)
    revert hlt
    decide
  · have hirr := isIrreduciblePerm_of_cnm_perm hM
    rw [isIrreduciblePerm_iff_forall_prefix] at hirr
    refine hirr 1 (by decide) (by decide) fun i hi ↦ ?_
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    decide

/-! ### Inductive Step Construction and Enclosed-Leaf Two-Choice Property -/

private lemma orderEmbOfFin_val_eq_of_lt_mem {n k : ℕ} {s : Finset (Fin n)} (h : s.card = k)
    {y : Fin k} (hdown : ∀ a : Fin n, a < s.orderEmbOfFin h y → a ∈ s) :
    (s.orderEmbOfFin h y).val = y.val := by
  let f := s.orderEmbOfFin h
  symm
  rw [← Finset.card_range y.val, ← Finset.card_range (f y).val]
  refine Finset.card_bij (fun m hm ↦ (f ⟨m, lt_trans (Finset.mem_range.mp hm) y.isLt⟩).val)
    (fun m hm ↦ Finset.mem_range.mpr (f.strictMono (Finset.mem_range.mp hm)))
    (fun _ _ _ _ heq ↦ congrArg Fin.val (f.injective (Fin.ext heq))) (fun a ha ↦ ?_)
  have ha_lt : ⟨a, lt_trans (Finset.mem_range.mp ha) (f y).isLt⟩ < f y := Finset.mem_range.mp ha
  have ha_rng : (⟨a, lt_trans (Finset.mem_range.mp ha) (f y).isLt⟩ : Fin n) ∈ Set.range f := by
    rw [Finset.range_orderEmbOfFin]
    exact hdown _ ha_lt
  rcases ha_rng with ⟨z, hz⟩
  exact ⟨z.val, Finset.mem_range.mpr (f.strictMono.lt_iff_lt.mp (hz.symm ▸ ha_lt)),
    congrArg Fin.val hz⟩

/-- The last index `n - 1` of `Fin n` for `2 ≤ n`. -/
def stepLast {n : ℕ} (hn : 2 ≤ n) : Fin n :=
  ⟨n - 1, by omega⟩

@[simp]
theorem stepLast_val {n : ℕ} (hn : 2 ≤ n) : (stepLast hn).val = n - 1 := by
  rw [stepLast]

private lemma lt_stepLast_of_ne {n : ℕ} (hn : 2 ≤ n) {i : Fin n} (hi : i ≠ stepLast hn) :
    i < stepLast hn := by
  have := i.isLt
  have : i.val ≠ n - 1 := fun h ↦ hi (Fin.ext h)
  rw [Fin.lt_def, stepLast_val]
  omega

private lemma le_stepLast {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : i ≤ stepLast hn := by
  rw [Fin.le_def, stepLast_val]
  have := i.isLt
  omega

/-- Row index `σ.symm (n - 1)` of the rightmost leaf in `Fin n`. -/
def stepRow₀ {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Fin n :=
  σ.symm (stepLast hn)

/-- Column index `σ (n - 1)` of the bottommost leaf in `Fin n`. -/
def stepCol₀ {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Fin n :=
  σ (stepLast hn)

theorem stepRow₀_def {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    stepRow₀ hn σ = σ.symm (stepLast hn) := by
  rw [stepRow₀]

theorem stepCol₀_def {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    stepCol₀ hn σ = σ (stepLast hn) := by
  rw [stepCol₀]

/-- For an irreducible permutation `σ` on `Fin n` (`2 ≤ n`), the rightmost leaf and bottommost leaf
are distinct, so both `stepRow₀ hn σ` and `stepCol₀ hn σ` are strictly less than `n - 1`. -/
theorem stepRow₀_lt_and_stepCol₀_lt {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) :
    stepRow₀ hn σ < stepLast hn ∧ stepCol₀ hn σ < stepLast hn := by
  rw [isIrreduciblePerm_iff_forall_prefix] at hirr
  have hne : stepCol₀ hn σ ≠ stepLast hn := fun heq ↦
    hirr (n - 1) (by omega) (by omega) fun i hi ↦
      lt_stepLast_of_ne hn fun hsi ↦
        (by omega : i.val ≠ n - 1) (congrArg Fin.val (σ.injective (hsi.trans heq.symm)))
  have hr_ne : stepRow₀ hn σ ≠ stepLast hn := fun heq ↦ hne <| by
    calc stepCol₀ hn σ = σ (stepLast hn) := stepCol₀_def hn σ
      _ = σ (stepRow₀ hn σ) := by rw [heq]
      _ = stepLast hn := by rw [stepRow₀_def, σ.apply_symm_apply]
  exact ⟨lt_stepLast_of_ne hn hr_ne, lt_stepLast_of_ne hn hne⟩

/-- The set of row indices `i` whose leaves `(i, σ i)` lie strictly below row `stepRow₀ hn σ` and
strictly to the right of column `stepCol₀ hn σ` (the enclosed vertices `v_i`). -/
def enclosedRows {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ stepRow₀ hn σ < i ∧ i < stepLast hn ∧ stepCol₀ hn σ < σ i

@[simp]
theorem mem_enclosedRows {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ enclosedRows hn σ ↔ stepRow₀ hn σ < i ∧ i < stepLast hn ∧ stepCol₀ hn σ < σ i := by
  simp [enclosedRows]

private lemma apply_lt_stepLast_of_mem_enclosedRows {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    {i : Fin n} (hi : i ∈ enclosedRows hn σ) : σ i < stepLast hn := by
  rw [mem_enclosedRows] at hi
  refine lt_stepLast_of_ne hn fun h ↦ ?_
  have h' : i = stepRow₀ hn σ := by rw [stepRow₀_def, ← h, σ.symm_apply_apply]
  exact lt_irrefl _ (h' ▸ hi.1)

/-- The unmarked rows remaining after deleting row `n - 1` and all enclosed leaf rows. -/
def unmarkedRows {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i ≠ stepLast hn ∧ i ∉ enclosedRows hn σ

/-- The unmarked columns remaining after deleting column `n - 1` and all enclosed leaf columns. -/
def unmarkedCols {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j ≠ stepLast hn ∧ j ∉ (enclosedRows hn σ).image σ

@[simp]
theorem mem_unmarkedRows {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ unmarkedRows hn σ ↔ i ≠ stepLast hn ∧ i ∉ enclosedRows hn σ := by
  simp [unmarkedRows]

@[simp]
theorem mem_unmarkedCols {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ unmarkedCols hn σ ↔ j ≠ stepLast hn ∧ j ∉ (enclosedRows hn σ).image σ := by
  simp [unmarkedCols]

/-- The size of the reduced permutation submatrix after one inductive connection step. -/
def stepSize {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : ℕ :=
  (unmarkedRows hn σ).card

theorem stepSize_def {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    stepSize hn σ = (unmarkedRows hn σ).card := by
  rw [stepSize]

private lemma stepRow₀_mem_unmarkedRows {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : stepRow₀ hn σ ∈ unmarkedRows hn σ :=
  (mem_unmarkedRows hn σ _).mpr ⟨ne_of_lt (stepRow₀_lt_and_stepCol₀_lt hn hirr).1,
    fun h ↦ lt_irrefl _ ((mem_enclosedRows hn σ _).mp h).1⟩

private lemma stepCol₀_mem_unmarkedCols {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : stepCol₀ hn σ ∈ unmarkedCols hn σ := by
  refine (mem_unmarkedCols hn σ _).mpr
    ⟨ne_of_lt (stepRow₀_lt_and_stepCol₀_lt hn hirr).2, fun h ↦ ?_⟩
  rcases Finset.mem_image.mp h with ⟨i, hi, his⟩
  exact lt_irrefl _ (his ▸ ((mem_enclosedRows hn σ i).mp hi).2.2)

/-- The reduced step size is positive whenever `σ` is irreducible. -/
theorem stepSize_pos {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : 0 < stepSize hn σ :=
  Finset.card_pos.mpr ⟨stepRow₀ hn σ, stepRow₀_mem_unmarkedRows hn hirr⟩

/-- The reduced step size is strictly smaller than `n`. -/
theorem stepSize_lt {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) : stepSize hn σ < n := by
  have hle := Finset.card_le_card (s := unmarkedRows hn σ) (t := Finset.univ.erase (stepLast hn))
    fun i hi ↦ Finset.mem_erase.mpr ⟨((mem_unmarkedRows hn σ i).mp hi).1, Finset.mem_univ i⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hle
  rw [stepSize_def]
  omega

/-- The number of unmarked columns equals `stepSize hn σ`. -/
theorem unmarkedCols_card {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (unmarkedCols hn σ).card = stepSize hn σ := by
  have hR : unmarkedRows hn σ = Finset.univ \ insert (stepLast hn) (enclosedRows hn σ) := by
    ext i; simp [mem_unmarkedRows]
  have hC : unmarkedCols hn σ =
      Finset.univ \ insert (stepLast hn) ((enclosedRows hn σ).image σ) := by
    ext j; simp [mem_unmarkedCols]
  have hnotR : stepLast hn ∉ enclosedRows hn σ := fun h ↦
    lt_irrefl _ ((mem_enclosedRows hn σ _).mp h).2.1
  have hnotC : stepLast hn ∉ (enclosedRows hn σ).image σ := fun h ↦ by
    rcases Finset.mem_image.mp h with ⟨i, hi, his⟩
    exact lt_irrefl _ (his ▸ apply_lt_stepLast_of_mem_enclosedRows hn σ hi)
  rw [hC, Finset.card_sdiff, Finset.inter_univ, stepSize_def, hR, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_insert_of_notMem hnotR, Finset.card_insert_of_notMem hnotC,
    Finset.card_image_of_injective _ σ.injective]

/-- Order-preserving embedding of reduced row indices into `Fin n`. -/
noncomputable def rowEmb {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin (stepSize hn σ) ↪o Fin n :=
  (unmarkedRows hn σ).orderEmbOfFin rfl

/-- Order-preserving embedding of reduced column indices into `Fin n`. -/
noncomputable def colEmb {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin (stepSize hn σ) ↪o Fin n :=
  (unmarkedCols hn σ).orderEmbOfFin (unmarkedCols_card hn σ)

private noncomputable def rowIso {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin (stepSize hn σ) ≃o unmarkedRows hn σ :=
  (unmarkedRows hn σ).orderIsoOfFin rfl

private noncomputable def colIso {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Fin (stepSize hn σ) ≃o unmarkedCols hn σ :=
  (unmarkedCols hn σ).orderIsoOfFin (unmarkedCols_card hn σ)

private lemma mem_range_rowEmb {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ Set.range (rowEmb hn σ) ↔ i ∈ unmarkedRows hn σ := by
  have h := Finset.range_orderEmbOfFin (unmarkedRows hn σ)
    (rfl : (unmarkedRows hn σ).card = stepSize hn σ)
  change i ∈ Set.range ((unmarkedRows hn σ).orderEmbOfFin rfl) ↔ _
  rw [h]
  rfl

private lemma mem_range_colEmb {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    j ∈ Set.range (colEmb hn σ) ↔ j ∈ unmarkedCols hn σ := by
  have h := Finset.range_orderEmbOfFin (unmarkedCols hn σ) (unmarkedCols_card hn σ)
  change j ∈ Set.range ((unmarkedCols hn σ).orderEmbOfFin (unmarkedCols_card hn σ)) ↔ _
  rw [h]
  rfl

private lemma rowEmb_zero {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) :
    rowEmb hn σ ⟨0, stepSize_pos hn hirr⟩ = ⟨0, by omega⟩ := by
  have h0 := Finset.orderEmbOfFin_zero (rfl : (unmarkedRows hn σ).card = stepSize hn σ)
    (stepSize_pos hn hirr)
  change (unmarkedRows hn σ).orderEmbOfFin rfl ⟨0, stepSize_pos hn hirr⟩ = _
  rw [h0]
  exact le_antisymm (Finset.min'_le _ _ ((mem_unmarkedRows hn σ _).mpr
    ⟨Fin.ext_iff.not.mpr (by dsimp only; rw [stepLast_val]; omega),
      fun h ↦ Nat.not_lt_zero _ ((mem_enclosedRows hn σ _).mp h).1⟩))
    (Fin.le_def.mpr (Nat.zero_le _))

private lemma colEmb_zero {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) :
    colEmb hn σ ⟨0, stepSize_pos hn hirr⟩ = ⟨0, by omega⟩ := by
  have h0 := Finset.orderEmbOfFin_zero (unmarkedCols_card hn σ) (stepSize_pos hn hirr)
  change (unmarkedCols hn σ).orderEmbOfFin (unmarkedCols_card hn σ) ⟨0, stepSize_pos hn hirr⟩ = _
  rw [h0]
  have hmem : (⟨0, by omega⟩ : Fin n) ∈ unmarkedCols hn σ := by
    refine (mem_unmarkedCols hn σ _).mpr
      ⟨Fin.ext_iff.not.mpr (by dsimp only; rw [stepLast_val]; omega), fun h ↦ ?_⟩
    rcases Finset.mem_image.mp h with ⟨i, hi, his⟩
    have : (σ i).val = 0 := congrArg Fin.val his
    have : (stepCol₀ hn σ).val < (σ i).val := ((mem_enclosedRows hn σ i).mp hi).2.2
    omega
  exact le_antisymm (Finset.min'_le _ _ hmem) (Fin.le_def.mpr (Nat.zero_le _))

private noncomputable def stepRow₀' {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : Fin (stepSize hn σ) :=
  (rowIso hn σ).symm ⟨stepRow₀ hn σ, stepRow₀_mem_unmarkedRows hn hirr⟩

private noncomputable def stepCol₀' {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : Fin (stepSize hn σ) :=
  (colIso hn σ).symm ⟨stepCol₀ hn σ, stepCol₀_mem_unmarkedCols hn hirr⟩

@[simp]
private lemma rowEmb_stepRow₀' {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : rowEmb hn σ (stepRow₀' hn hirr) = stepRow₀ hn σ :=
  congrArg Subtype.val ((rowIso hn σ).apply_symm_apply _)

@[simp]
private lemma colEmb_stepCol₀' {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) : colEmb hn σ (stepCol₀' hn hirr) = stepCol₀ hn σ :=
  congrArg Subtype.val ((colIso hn σ).apply_symm_apply _)

/-- The induced permutation on `Fin (stepSize hn σ)` obtained by connecting `(stepRow₀, n - 1)` and
`(n - 1, stepCol₀)` at `(stepRow₀, stepCol₀)` and deleting all marked rows and columns. -/
noncomputable def stepPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hirr : Dynamics.IsIrreduciblePerm σ) : Equiv.Perm (Fin (stepSize hn σ)) :=
  let toF : Fin (stepSize hn σ) → Fin (stepSize hn σ) := fun x ↦
    if h : x = stepRow₀' hn hirr then stepCol₀' hn hirr
    else (colIso hn σ).symm ⟨σ (rowEmb hn σ x), by
      have hiU := (mem_unmarkedRows hn σ _).mp (rowIso hn σ x).2
      refine (mem_unmarkedCols hn σ _).mpr ⟨fun heq ↦ h ((rowEmb hn σ).injective ?_), fun heq ↦ ?_⟩
      · rw [rowEmb_stepRow₀', stepRow₀_def, ← heq, σ.symm_apply_apply]
      · rcases Finset.mem_image.mp heq with ⟨e, he, hes⟩
        have h_eq : e = (rowIso hn σ x).1 := σ.injective hes
        exact hiU.2 (h_eq ▸ he)⟩
  Equiv.ofBijective toF ((Finite.injective_iff_bijective).mp fun x₁ x₂ heq ↦ by
    dsimp only [toF] at heq
    split_ifs at heq with h1 h2 h2
    · exact h1.trans h2.symm
    · exfalso
      have hcol : stepCol₀ hn σ = σ (rowEmb hn σ x₂) := by
        have := congrArg (colEmb hn σ) heq
        rwa [colEmb_stepCol₀', show colEmb hn σ ((colIso hn σ).symm _) = _ from
          congrArg Subtype.val ((colIso hn σ).apply_symm_apply _)] at this
      exact ((mem_unmarkedRows hn σ _).mp (rowIso hn σ x₂).2).1 (σ.injective hcol.symm)
    · exfalso
      have hcol : σ (rowEmb hn σ x₁) = stepCol₀ hn σ := by
        have := congrArg (colEmb hn σ) heq
        rwa [colEmb_stepCol₀', show colEmb hn σ ((colIso hn σ).symm _) = _ from
          congrArg Subtype.val ((colIso hn σ).apply_symm_apply _)] at this
      exact ((mem_unmarkedRows hn σ _).mp (rowIso hn σ x₁).2).1 (σ.injective hcol)
    · exact (rowEmb hn σ).injective
        (σ.injective (congrArg Subtype.val ((colIso hn σ).symm.injective heq))))

private lemma stepPerm_stepRow₀' {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) :
    stepPerm hn σ hirr (stepRow₀' hn hirr) = stepCol₀' hn hirr := by
  simp [stepPerm]

private lemma colEmb_stepPerm_of_ne {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) {x : Fin (stepSize hn σ)} (hx : x ≠ stepRow₀' hn hirr) :
    colEmb hn σ (stepPerm hn σ hirr x) = σ (rowEmb hn σ x) := by
  rw [stepPerm, Equiv.ofBijective_apply]
  split_ifs with h
  · exact absurd h hx
  · exact congrArg Subtype.val ((colIso hn σ).apply_symm_apply _)

/-- Every image of `rowEmb hn σ` belongs to `unmarkedRows hn σ`. -/
theorem rowEmb_mem {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (x : Fin (stepSize hn σ)) :
    rowEmb hn σ x ∈ unmarkedRows hn σ :=
  (rowIso hn σ x).2

/-- Every image of `colEmb hn σ` belongs to `unmarkedCols hn σ`. -/
theorem colEmb_mem {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) (y : Fin (stepSize hn σ)) :
    colEmb hn σ y ∈ unmarkedCols hn σ :=
  (colIso hn σ y).2

/-- On the preimage of `stepRow₀ hn σ`, `stepPerm` maps to the preimage of `stepCol₀ hn σ`. -/
theorem colEmb_stepPerm_of_rowEmb_eq {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) {x : Fin (stepSize hn σ)}
    (hx : rowEmb hn σ x = stepRow₀ hn σ) :
    colEmb hn σ (stepPerm hn σ hirr x) = stepCol₀ hn σ := by
  have hx' : x = stepRow₀' hn hirr :=
    (rowEmb hn σ).injective (hx.trans (rowEmb_stepRow₀' hn hirr).symm)
  rw [hx', stepPerm_stepRow₀', colEmb_stepCol₀']

/-- Away from the preimage of `stepRow₀ hn σ`, `stepPerm` intertwines `rowEmb` and `colEmb` with
`σ`. -/
theorem colEmb_stepPerm_of_rowEmb_ne {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) {x : Fin (stepSize hn σ)}
    (hx : rowEmb hn σ x ≠ stepRow₀ hn σ) :
    colEmb hn σ (stepPerm hn σ hirr x) = σ (rowEmb hn σ x) :=
  colEmb_stepPerm_of_ne hn hirr fun h ↦ hx (h ▸ rowEmb_stepRow₀' hn hirr)

/-- The reduced permutation `stepPerm hn σ hirr` remains irreducible. -/
theorem isIrreduciblePerm_stepPerm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hirr : Dynamics.IsIrreduciblePerm σ) :
    Dynamics.IsIrreduciblePerm (stepPerm hn σ hirr) := by
  have hirr_pre := (isIrreduciblePerm_iff_forall_prefix σ).mp hirr
  rw [isIrreduciblePerm_iff_forall_prefix]
  intro j' hj'0 hj'n hclosed'
  have hsymm' := prefix_closed_symm hclosed'
  let σ' := stepPerm hn σ hirr
  by_cases hinside : (stepRow₀' hn hirr).val < j'
  · have hcol_lt : (stepCol₀' hn hirr).val < j' := by
      have h := hclosed' (stepRow₀' hn hirr) hinside
      rwa [stepPerm_stepRow₀'] at h
    let x₁ : Fin (stepSize hn σ) := ⟨j', hj'n⟩
    have hinside' : stepRow₀' hn hirr < x₁ := Fin.lt_def.mpr hinside
    have hσ'x₁_ge : j' ≤ (σ' x₁).val := by
      by_contra hlt
      push Not at hlt
      have hx₁_lt := hsymm' (σ' x₁) hlt
      rw [σ'.symm_apply_apply] at hx₁_lt
      exact Nat.lt_irrefl j' hx₁_lt
    refine ((mem_unmarkedRows hn σ _).mp (rowIso hn σ x₁).2).2 ((mem_enclosedRows hn σ _).mpr ?_)
    refine ⟨?_, lt_stepLast_of_ne hn ((mem_unmarkedRows hn σ _).mp (rowIso hn σ x₁).2).1, ?_⟩
    · rw [← rowEmb_stepRow₀' hn hirr]
      exact (rowEmb hn σ).strictMono hinside'
    · change stepCol₀ hn σ < σ (rowEmb hn σ x₁)
      rw [← colEmb_stepPerm_of_ne hn hirr (ne_of_gt hinside'), ← colEmb_stepCol₀' hn hirr]
      exact (colEmb hn σ).strictMono (Fin.lt_def.mpr (lt_of_lt_of_le hcol_lt hσ'x₁_ge))
  · have hj'_le_r : j' ≤ (stepRow₀' hn hirr).val := Nat.le_of_not_lt hinside
    have hj'_le_c : j' ≤ (stepCol₀' hn hirr).val := by
      by_contra hlt
      push Not at hlt
      have h := hsymm' (stepCol₀' hn hirr) hlt
      have hs : σ'.symm (stepCol₀' hn hirr) = stepRow₀' hn hirr := by
        rw [← stepPerm_stepRow₀' hn hirr]
        exact σ'.symm_apply_apply _
      rw [hs] at h
      omega
    have hr_down : ∀ a : Fin n, a < stepRow₀ hn σ → a ∈ unmarkedRows hn σ := fun a ha ↦
      (mem_unmarkedRows hn σ a).mpr ⟨ne_of_lt (lt_trans ha (stepRow₀_lt_and_stepCol₀_lt hn hirr).1),
        fun h ↦ lt_asymm ha ((mem_enclosedRows hn σ a).mp h).1⟩
    have hc_down : ∀ b : Fin n, b < stepCol₀ hn σ → b ∈ unmarkedCols hn σ := fun b hb ↦
      (mem_unmarkedCols hn σ b).mpr ⟨ne_of_lt (lt_trans hb (stepRow₀_lt_and_stepCol₀_lt hn hirr).2),
        fun h ↦ by
          rcases Finset.mem_image.mp h with ⟨e, he, hes⟩
          exact lt_asymm hb (hes ▸ (mem_enclosedRows hn σ e).mp he).2.2⟩
    have hr₀_val : (stepRow₀ hn σ).val = (stepRow₀' hn hirr).val := by
      have h : (rowEmb hn σ (stepRow₀' hn hirr)).val = (stepRow₀' hn hirr).val :=
        orderEmbOfFin_val_eq_of_lt_mem rfl fun a ha ↦ by
          have ha' : a < rowEmb hn σ (stepRow₀' hn hirr) := ha
          rw [rowEmb_stepRow₀'] at ha'
          exact hr_down a ha'
      rwa [rowEmb_stepRow₀'] at h
    have hj'_lt_n : j' < n := by
      have : (stepRow₀ hn σ).val < n - 1 := (stepRow₀_lt_and_stepCol₀_lt hn hirr).1
      omega
    refine hirr_pre j' hj'0 hj'_lt_n fun i hi ↦ ?_
    have hi_lt_r : i < stepRow₀ hn σ := by rw [Fin.lt_def]; omega
    rcases (mem_range_rowEmb hn σ i).mpr (hr_down i hi_lt_r) with ⟨x, hxi⟩
    have hx_ne : x ≠ stepRow₀' hn hirr := fun heq ↦
      ne_of_lt hi_lt_r (hxi.symm.trans (heq ▸ rowEmb_stepRow₀' hn hirr))
    have hx_val : x.val = i.val := by
      rw [← hxi]
      exact (orderEmbOfFin_val_eq_of_lt_mem rfl fun a ha ↦
        hr_down a (lt_trans ha (hxi ▸ hi_lt_r))).symm
    have hσ'x_lt_j' : (σ' x).val < j' := hclosed' x (hx_val ▸ hi)
    have hcol_lt_c : colEmb hn σ (σ' x) < stepCol₀ hn σ := by
      rw [← colEmb_stepCol₀' hn hirr]
      exact (colEmb hn σ).strictMono (by rw [Fin.lt_def]; omega)
    have hcol_val : (colEmb hn σ (σ' x)).val = (σ' x).val :=
      orderEmbOfFin_val_eq_of_lt_mem (unmarkedCols_card hn σ) fun b hb ↦
        hc_down b (lt_trans hb hcol_lt_c)
    have hσi_eq : σ i = colEmb hn σ (σ' x) := by
      rw [← hxi]
      exact (colEmb_stepPerm_of_ne hn hirr hx_ne).symm
    rw [hσi_eq, hcol_val]
    exact hσ'x_lt_j'

/-- Embeds a reduced coordinate pair in `Fin (stepSize hn σ) × Fin (stepSize hn σ)` into
`Fin n × Fin n` via `rowEmb` and `colEmb`. -/
noncomputable def stepLift {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (p : Fin (stepSize hn σ) × Fin (stepSize hn σ)) : Fin n × Fin n :=
  (rowEmb hn σ p.1, colEmb hn σ p.2)

private lemma stepLift_injective {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Function.Injective (stepLift hn σ) := fun _ _ h ↦
  Prod.ext ((rowEmb hn σ).injective (Prod.mk.inj h).1) ((colEmb hn σ).injective (Prod.mk.inj h).2)

private lemma stepLift_mem_unmarked {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (p : Fin (stepSize hn σ) × Fin (stepSize hn σ)) :
    (stepLift hn σ p).1 ∈ unmarkedRows hn σ ∧ (stepLift hn σ p).2 ∈ unmarkedCols hn σ :=
  ⟨(rowIso hn σ p.1).2, (colIso hn σ p.2).2⟩

/-- Occupied vertex set produced by one inductive connection step from `M'` and `choice`. -/
noncomputable def mkStepVerts {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (stepSize hn σ)) (choice : enclosedRows hn σ → Bool) : Finset (Fin n × Fin n) :=
  M'.vertices.image (stepLift hn σ) ∪ {(stepRow₀ hn σ, stepLast hn), (stepLast hn, stepCol₀ hn σ)} ∪
    (enclosedRows hn σ).attach.image (fun i ↦ (i.1, σ i.1)) ∪
    ((enclosedRows hn σ).attach.filter fun i ↦ choice i = true).image
      (fun i ↦ (stepRow₀ hn σ, σ i.1)) ∪
    ((enclosedRows hn σ).attach.filter fun i ↦ choice i = false).image
      (fun i ↦ (i.1, stepCol₀ hn σ))

private lemma mem_mkStepVerts {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (M' : CNM (stepSize hn σ)) (choice : enclosedRows hn σ → Bool) (p : Fin n × Fin n) :
    p ∈ mkStepVerts hn σ M' choice ↔
      (∃ p' ∈ M'.vertices, stepLift hn σ p' = p) ∨ p = (stepRow₀ hn σ, stepLast hn) ∨
      p = (stepLast hn, stepCol₀ hn σ) ∨ (∃ i ∈ enclosedRows hn σ, (i, σ i) = p) ∨
      (∃ (i : Fin n) (hi : i ∈ enclosedRows hn σ),
        choice ⟨i, hi⟩ = true ∧ (stepRow₀ hn σ, σ i) = p) ∨
      (∃ (i : Fin n) (hi : i ∈ enclosedRows hn σ),
        choice ⟨i, hi⟩ = false ∧ (i, stepCol₀ hn σ) = p) := by
  simp only [mkStepVerts, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_attach, true_and, Subtype.exists, exists_prop, or_assoc]

private lemma mkStepVerts_mem_of_lift {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (M' : CNM (stepSize hn σ)) (choice : enclosedRows hn σ → Bool)
    {p' : Fin (stepSize hn σ) × Fin (stepSize hn σ)} (hp' : p' ∈ M'.vertices) :
    stepLift hn σ p' ∈ mkStepVerts hn σ M' choice :=
  (mem_mkStepVerts hn σ M' choice _).mpr (Or.inl ⟨p', hp', rfl⟩)

private lemma mkStepVerts_spec {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) (M' : CNM (stepSize hn σ))
    (choice : enclosedRows hn σ → Bool) :
    (∀ {r c : Fin n}, r ∈ unmarkedRows hn σ → c ∈ unmarkedCols hn σ →
      ((r, c) ∈ mkStepVerts hn σ M' choice ↔ ∃ p' ∈ M'.vertices, stepLift hn σ p' = (r, c))) ∧
    (∀ c : Fin n, (stepLast hn, c) ∈ mkStepVerts hn σ M' choice ↔ c = stepCol₀ hn σ) ∧
    (∀ r : Fin n, (r, stepLast hn) ∈ mkStepVerts hn σ M' choice ↔ r = stepRow₀ hn σ) ∧
    (∀ {i : Fin n} (hi : i ∈ enclosedRows hn σ) (c : Fin n),
      (i, c) ∈ mkStepVerts hn σ M' choice ↔
        c = σ i ∨ (c = stepCol₀ hn σ ∧ choice ⟨i, hi⟩ = false)) ∧
    (∀ {i : Fin n} (hi : i ∈ enclosedRows hn σ) (r : Fin n),
      (r, σ i) ∈ mkStepVerts hn σ M' choice ↔
        r = i ∨ (r = stepRow₀ hn σ ∧ choice ⟨i, hi⟩ = true)) ∧
    (∀ {r : Fin n}, r ∈ unmarkedRows hn σ → r ≠ stepRow₀ hn σ → ∀ c : Fin n,
      (r, c) ∈ mkStepVerts hn σ M' choice ↔ ∃ p' ∈ M'.vertices, stepLift hn σ p' = (r, c)) ∧
    (∀ {c : Fin n}, c ∈ unmarkedCols hn σ → c ≠ stepCol₀ hn σ → ∀ r : Fin n,
      (r, c) ∈ mkStepVerts hn σ M' choice ↔ ∃ p' ∈ M'.vertices, stepLift hn σ p' = (r, c)) := by
  have hlt₀ := stepRow₀_lt_and_stepCol₀_lt hn hirr
  refine ⟨fun {r c} hr hc ↦ ?_, fun c ↦ ?_, fun r ↦ ?_, fun {i} hi c ↦ ?_, fun {i} hi r ↦ ?_,
    fun {r} hrU hr_ne c ↦ ?_, fun {c} hcV hc_ne r ↦ ?_⟩
  · rw [mem_mkStepVerts]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | h | h | ⟨i, hi, heq⟩ | ⟨i, hi, _, heq⟩ | ⟨i, hi, _, heq⟩
    · exact h
    · exact absurd (Prod.mk.inj h).2 ((mem_unmarkedCols hn σ c).mp hc).1
    · exact absurd (Prod.mk.inj h).1 ((mem_unmarkedRows hn σ r).mp hr).1
    · exact absurd ((Prod.mk.inj heq).1 ▸ hi) ((mem_unmarkedRows hn σ r).mp hr).2
    · exact absurd (Finset.mem_image.mpr ⟨i, hi, (Prod.mk.inj heq).2⟩)
        ((mem_unmarkedCols hn σ c).mp hc).2
    · exact absurd ((Prod.mk.inj heq).1 ▸ hi) ((mem_unmarkedRows hn σ r).mp hr).2
  · rw [mem_mkStepVerts]
    refine ⟨?_, fun h ↦ Or.inr (Or.inr (Or.inl (Prod.ext rfl h)))⟩
    rintro (⟨p', _, heq⟩ | heq | heq | ⟨i, hi, heq⟩ | ⟨i, _, _, heq⟩ | ⟨i, hi, _, heq⟩)
    · exact absurd (Prod.mk.inj heq).1
        ((mem_unmarkedRows hn σ _).mp (stepLift_mem_unmarked hn σ p').1).1
    · exact absurd (Prod.mk.inj heq).1 (ne_of_gt hlt₀.1)
    · exact (Prod.mk.inj heq).2
    · exact absurd (Prod.mk.inj heq).1 (ne_of_lt ((mem_enclosedRows hn σ i).mp hi).2.1)
    · exact absurd (Prod.mk.inj heq).1 (ne_of_lt hlt₀.1)
    · exact absurd (Prod.mk.inj heq).1 (ne_of_lt ((mem_enclosedRows hn σ i).mp hi).2.1)
  · rw [mem_mkStepVerts]
    refine ⟨?_, fun h ↦ Or.inr (Or.inl (Prod.ext h rfl))⟩
    rintro (⟨p', _, heq⟩ | heq | heq | ⟨i, hi, heq⟩ | ⟨i, hi, _, heq⟩ | ⟨i, _, _, heq⟩)
    · exact absurd (Prod.mk.inj heq).2
        ((mem_unmarkedCols hn σ _).mp (stepLift_mem_unmarked hn σ p').2).1
    · exact (Prod.mk.inj heq).1
    · exact absurd (Prod.mk.inj heq).2 (ne_of_gt hlt₀.2)
    · exact absurd (Prod.mk.inj heq).2 (ne_of_lt (apply_lt_stepLast_of_mem_enclosedRows hn σ hi))
    · exact absurd (Prod.mk.inj heq).2 (ne_of_lt (apply_lt_stepLast_of_mem_enclosedRows hn σ hi))
    · exact absurd (Prod.mk.inj heq).2 (ne_of_lt hlt₀.2)
  · rw [mem_mkStepVerts]
    have hi_m := hi
    rw [mem_enclosedRows] at hi
    refine ⟨?_, ?_⟩
    · rintro (⟨p', _, heq⟩ | heq | heq | ⟨j, _, heq⟩ | ⟨j, _, _, heq⟩ | ⟨j, _, hch, heq⟩)
      · have h1 : (stepLift hn σ p').1 = i := (Prod.mk.inj heq).1
        exact absurd (h1 ▸ hi_m) ((mem_unmarkedRows hn σ _).mp (stepLift_mem_unmarked hn σ p').1).2
      · exact absurd (Prod.mk.inj heq).1 (ne_of_gt hi.1)
      · exact absurd (Prod.mk.inj heq).1 (ne_of_lt hi.2.1)
      · have hj : j = i := (Prod.mk.inj heq).1
        subst hj
        exact Or.inl (Prod.mk.inj heq).2.symm
      · exact absurd (Prod.mk.inj heq).1 (ne_of_lt hi.1)
      · have hj : j = i := (Prod.mk.inj heq).1
        subst hj
        exact Or.inr ⟨(Prod.mk.inj heq).2.symm, hch⟩
    · rintro (rfl | ⟨rfl, hch⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi_m, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi_m, hch, rfl⟩))))
  · rw [mem_mkStepVerts]
    have hi_m := hi
    rw [mem_enclosedRows] at hi
    refine ⟨?_, ?_⟩
    · rintro (⟨p', _, heq⟩ | heq | heq | ⟨j, _, heq⟩ | ⟨j, _, hch, heq⟩ | ⟨j, _, _, heq⟩)
      · exact absurd (Finset.mem_image.mpr ⟨i, hi_m, (Prod.mk.inj heq).2.symm⟩)
          ((mem_unmarkedCols hn σ _).mp (stepLift_mem_unmarked hn σ p').2).2
      · exact absurd (Prod.mk.inj heq).2
          (ne_of_lt (apply_lt_stepLast_of_mem_enclosedRows hn σ hi_m))
      · exact absurd (Prod.mk.inj heq).2 (ne_of_gt hi.2.2)
      · have hj : j = i := σ.injective (Prod.mk.inj heq).2
        subst hj
        exact Or.inl (Prod.mk.inj heq).1.symm
      · have hj : j = i := σ.injective (Prod.mk.inj heq).2
        subst hj
        exact Or.inr ⟨(Prod.mk.inj heq).1.symm, hch⟩
      · exact absurd (Prod.mk.inj heq).2 (ne_of_lt hi.2.2)
    · rintro (hri | ⟨rfl, hch⟩)
      · subst hri
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, hi_m, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi_m, hch, rfl⟩))))
  · rw [mem_mkStepVerts]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | heq | heq | ⟨i, hi, heq⟩ | ⟨i, _, _, heq⟩ | ⟨i, hi, _, heq⟩
    · exact h
    · exact absurd (Prod.mk.inj heq).1 hr_ne
    · exact absurd (Prod.mk.inj heq).1 ((mem_unmarkedRows hn σ r).mp hrU).1
    · exact absurd ((Prod.mk.inj heq).1 ▸ hi) ((mem_unmarkedRows hn σ r).mp hrU).2
    · exact absurd (Prod.mk.inj heq).1.symm hr_ne
    · exact absurd ((Prod.mk.inj heq).1 ▸ hi) ((mem_unmarkedRows hn σ r).mp hrU).2
  · rw [mem_mkStepVerts]
    refine ⟨fun h ↦ ?_, Or.inl⟩
    rcases h with h | heq | heq | ⟨i, hi, heq⟩ | ⟨i, hi, _, heq⟩ | ⟨i, _, _, heq⟩
    · exact h
    · exact absurd (Prod.mk.inj heq).2 ((mem_unmarkedCols hn σ c).mp hcV).1
    · exact absurd (Prod.mk.inj heq).2 hc_ne
    · exact absurd (Finset.mem_image.mpr ⟨i, hi, (Prod.mk.inj heq).2⟩)
        ((mem_unmarkedCols hn σ c).mp hcV).2
    · exact absurd (Finset.mem_image.mpr ⟨i, hi, (Prod.mk.inj heq).2⟩)
        ((mem_unmarkedCols hn σ c).mp hcV).2
    · exact absurd (Prod.mk.inj heq).2.symm hc_ne

private lemma mkStepVerts_precursor_of_lift {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) (M' : CNM (stepSize hn σ))
    (hM' : M'.perm = stepPerm hn σ hirr) (choice : enclosedRows hn σ → Bool)
    {p' : Fin (stepSize hn σ) × Fin (stepSize hn σ)} (hp' : p' ∈ M'.vertices) :
    ((∃ q ∈ mkStepVerts hn σ M' choice,
        q.1 = (stepLift hn σ p').1 ∧ q.2 < (stepLift hn σ p').2) ↔
      (∃ q' ∈ M'.vertices, q'.1 = p'.1 ∧ q'.2 < p'.2)) ∧
    ((∃ q ∈ mkStepVerts hn σ M' choice,
        q.2 = (stepLift hn σ p').2 ∧ q.1 < (stepLift hn σ p').1) ↔
      (∃ q' ∈ M'.vertices, q'.2 = p'.2 ∧ q'.1 < p'.1)) := by
  have hp_unm := stepLift_mem_unmarked hn σ p'
  have hS := mkStepVerts_spec hn hirr M' choice
  have hp_le_c₀ : (stepLift hn σ p').1 = stepRow₀ hn σ →
      (stepLift hn σ p').2 ≤ stepCol₀ hn σ := by
    intro hr
    have hp'1 := (rowEmb hn σ).injective (hr.trans (rowEmb_stepRow₀' hn hirr).symm)
    have hle := M'.le_perm_of_mem hp'
    rw [hM', hp'1, stepPerm_stepRow₀'] at hle
    exact le_trans ((colEmb hn σ).monotone hle) (le_of_eq (colEmb_stepCol₀' hn hirr))
  have hp_le_r₀ : (stepLift hn σ p').2 = stepCol₀ hn σ →
      (stepLift hn σ p').1 ≤ stepRow₀ hn σ := by
    intro hc
    have hp'2 := (colEmb hn σ).injective (hc.trans (colEmb_stepCol₀' hn hirr).symm)
    have hle := M'.le_perm_symm_of_mem hp'
    have hs : (stepPerm hn σ hirr).symm (stepCol₀' hn hirr) = stepRow₀' hn hirr := by
      rw [← stepPerm_stepRow₀' hn hirr]
      exact (stepPerm hn σ hirr).symm_apply_apply _
    rw [hM', hp'2, hs] at hle
    exact le_trans ((rowEmb hn σ).monotone hle) (le_of_eq (rowEmb_stepRow₀' hn hirr))
  refine ⟨⟨?_, fun ⟨q', hq', h1, h2⟩ ↦ ⟨stepLift hn σ q', mkStepVerts_mem_of_lift hn M' choice hq',
      congrArg (rowEmb hn σ) h1, (colEmb hn σ).strictMono h2⟩⟩,
    ⟨?_, fun ⟨q', hq', h2, h1⟩ ↦ ⟨stepLift hn σ q', mkStepVerts_mem_of_lift hn M' choice hq',
      congrArg (colEmb hn σ) h2, (rowEmb hn σ).strictMono h1⟩⟩⟩
  · rintro ⟨⟨qr, qc⟩, hq, hq1, hq2⟩
    dsimp only at hq1 hq2
    have hq_col : qc ∈ unmarkedCols hn σ := by
      rw [mem_mkStepVerts] at hq
      rcases hq with ⟨q', _, hqe⟩ | hqe | hqe | ⟨i, hi, hqe⟩ | ⟨i, hi, _, hqe⟩ | ⟨i, hi, _, hqe⟩
      · exact (Prod.mk.inj hqe).2 ▸ (stepLift_mem_unmarked hn σ q').2
      · exact absurd ((Prod.mk.inj hqe).2 ▸ hq2) (not_lt_of_ge (le_stepLast hn _))
      · exact absurd (hq1.symm.trans (Prod.mk.inj hqe).1) ((mem_unmarkedRows hn σ _).mp hp_unm.1).1
      · exact absurd (hq1 ▸ (Prod.mk.inj hqe).1 ▸ hi) ((mem_unmarkedRows hn σ _).mp hp_unm.1).2
      · exact absurd (lt_of_lt_of_le (lt_trans ((mem_enclosedRows hn σ i).mp hi).2.2
          ((Prod.mk.inj hqe).2 ▸ hq2)) (hp_le_c₀ (hq1.symm.trans (Prod.mk.inj hqe).1.symm)))
          (lt_irrefl _)
      · exact absurd (hq1 ▸ (Prod.mk.inj hqe).1 ▸ hi) ((mem_unmarkedRows hn σ _).mp hp_unm.1).2
    rcases (hS.1 (hq1 ▸ hp_unm.1) hq_col).mp hq with ⟨q', hq', hq'eq⟩
    exact ⟨q', hq', (rowEmb hn σ).injective (by
      change (stepLift hn σ q').1 = (stepLift hn σ p').1; rw [hq'eq, hq1]),
      (colEmb hn σ).lt_iff_lt.mp (by change (stepLift hn σ q').2 < _; rw [hq'eq]; exact hq2)⟩
  · rintro ⟨⟨qr, qc⟩, hq, hq2, hq1⟩
    dsimp only at hq1 hq2
    have hq_row : qr ∈ unmarkedRows hn σ := by
      rw [mem_mkStepVerts] at hq
      rcases hq with ⟨q', _, hqe⟩ | hqe | hqe | ⟨i, hi, hqe⟩ | ⟨i, hi, _, hqe⟩ | ⟨i, hi, _, hqe⟩
      · exact (Prod.mk.inj hqe).1 ▸ (stepLift_mem_unmarked hn σ q').1
      · exact absurd (hq2.symm.trans (Prod.mk.inj hqe).2) ((mem_unmarkedCols hn σ _).mp hp_unm.2).1
      · exact absurd ((Prod.mk.inj hqe).1 ▸ hq1) (not_lt_of_ge (le_stepLast hn _))
      · exact absurd (Finset.mem_image.mpr ⟨i, hi, hq2 ▸ (Prod.mk.inj hqe).2⟩)
          ((mem_unmarkedCols hn σ _).mp hp_unm.2).2
      · exact absurd (Finset.mem_image.mpr ⟨i, hi, hq2 ▸ (Prod.mk.inj hqe).2⟩)
          ((mem_unmarkedCols hn σ _).mp hp_unm.2).2
      · exact absurd (lt_of_lt_of_le (lt_trans ((mem_enclosedRows hn σ i).mp hi).1
          ((Prod.mk.inj hqe).1 ▸ hq1)) (hp_le_r₀ (hq2.symm.trans (Prod.mk.inj hqe).2.symm)))
          (lt_irrefl _)
    rcases (hS.1 hq_row (hq2 ▸ hp_unm.2)).mp hq with ⟨q', hq', hq'eq⟩
    exact ⟨q', hq', (colEmb hn σ).injective (by
      change (stepLift hn σ q').2 = (stepLift hn σ p').2; rw [hq'eq, hq2]),
      (rowEmb hn σ).lt_iff_lt.mp (by change (stepLift hn σ q').1 < _; rw [hq'eq]; exact hq1)⟩

/-- Inductive step constructor lifting a reduced `CNM (stepSize hn σ)` with permutation
`stepPerm hn σ hirr` to a `CNM n` with permutation `σ`, given a Boolean connection choice
(`true` = upward to row `stepRow₀`, `false` = leftward to column `stepCol₀`) for each enclosed
leaf row in `enclosedRows hn σ`. -/
noncomputable def mkStepCNM {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hirr : Dynamics.IsIrreduciblePerm σ) (M' : CNM (stepSize hn σ))
    (hM' : M'.perm = stepPerm hn σ hirr) (choice : enclosedRows hn σ → Bool) : CNM n :=
  have hS := mkStepVerts_spec hn hirr M' choice
  have hrc_mem : (stepRow₀ hn σ, stepCol₀ hn σ) ∈ mkStepVerts hn σ M' choice := by
    have hleaf : (stepRow₀' hn hirr, stepCol₀' hn hirr) ∈ M'.vertices := by
      rw [← stepPerm_stepRow₀' hn hirr, ← hM']
      exact M'.perm_mem_vertices _
    have hlift : stepLift hn σ (stepRow₀' hn hirr, stepCol₀' hn hirr) =
        (stepRow₀ hn σ, stepCol₀ hn σ) :=
      Prod.ext (rowEmb_stepRow₀' hn hirr) (colEmb_stepCol₀' hn hirr)
    exact hlift ▸ mkStepVerts_mem_of_lift hn M' choice hleaf
  have hroot_lift : stepLift hn σ M'.root = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
    have h1 : M'.root.1 = ⟨0, stepSize_pos hn hirr⟩ := Fin.ext M'.root_fst_val
    have h2 : M'.root.2 = ⟨0, stepSize_pos hn hirr⟩ := Fin.ext M'.root_snd_val
    exact Prod.ext (by rw [stepLift, h1, rowEmb_zero hn hirr])
      (by rw [stepLift, h2, colEmb_zero hn hirr])
  { pos := by omega
    vertices := mkStepVerts hn σ M' choice
    root_mem := hroot_lift ▸ mkStepVerts_mem_of_lift hn M' choice M'.root_mem
    nonAmbiguous := fun p hp hne ↦ by
      rw [mem_mkStepVerts] at hp
      rcases hp with ⟨p', hp', rfl⟩ | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, _, rfl⟩ | ⟨i, hi, _, rfl⟩
      · have hprec := mkStepVerts_precursor_of_lift hn hirr M' hM' choice hp'
        rcases M'.nonAmbiguous p' hp' (fun heq ↦ hne (heq ▸ hroot_lift)) with
          ⟨hL, hU⟩ | ⟨hU, hL⟩
        · exact Or.inl ⟨hprec.1.mpr hL, fun h ↦ hU (hprec.2.mp h)⟩
        · exact Or.inr ⟨hprec.2.mpr hU, fun h ↦ hL (hprec.1.mp h)⟩
      · refine Or.inl ⟨⟨(stepRow₀ hn σ, stepCol₀ hn σ), hrc_mem, rfl,
          (stepRow₀_lt_and_stepCol₀_lt hn hirr).2⟩, fun ⟨⟨qr, _⟩, hq, hq2, hq1⟩ ↦ ?_⟩
        dsimp only at hq1 hq2
        rw [hq2] at hq
        exact lt_irrefl _ (((hS.2.2.1 qr).mp hq) ▸ hq1)
      · refine Or.inr ⟨⟨(stepRow₀ hn σ, stepCol₀ hn σ), hrc_mem, rfl,
          (stepRow₀_lt_and_stepCol₀_lt hn hirr).1⟩, fun ⟨⟨_, qc⟩, hq, hq1, hq2⟩ ↦ ?_⟩
        dsimp only at hq1 hq2
        rw [hq1] at hq
        exact lt_irrefl _ (((hS.2.1 qc).mp hq) ▸ hq2)
      · have hi_m := hi
        rw [mem_enclosedRows] at hi
        by_cases hch : choice ⟨i, hi_m⟩ = true
        · refine Or.inr ⟨⟨(stepRow₀ hn σ, σ i), (hS.2.2.2.2.1 hi_m _).mpr (Or.inr ⟨rfl, hch⟩),
            rfl, hi.1⟩, fun ⟨⟨_, qc⟩, hq, hq1, hq2⟩ ↦ ?_⟩
          dsimp only at hq1 hq2
          rw [hq1] at hq
          rcases (hS.2.2.2.1 hi_m qc).mp hq with hcol | ⟨_, hf⟩
          · exact lt_irrefl _ (hcol ▸ hq2)
          · exact Bool.noConfusion (hch.symm.trans hf)
        · have hf : choice ⟨i, hi_m⟩ = false := Bool.eq_false_iff.mpr hch
          refine Or.inl ⟨⟨(i, stepCol₀ hn σ), (hS.2.2.2.1 hi_m _).mpr (Or.inr ⟨rfl, hf⟩),
            rfl, hi.2.2⟩, fun ⟨⟨qr, _⟩, hq, hq2, hq1⟩ ↦ ?_⟩
          dsimp only at hq1 hq2
          rw [hq2] at hq
          rcases (hS.2.2.2.2.1 hi_m qr).mp hq with hrow | ⟨_, ht⟩
          · exact lt_irrefl _ (hrow ▸ hq1)
          · exact Bool.noConfusion (hf.symm.trans ht)
      · have hi_m := hi
        rw [mem_enclosedRows] at hi
        refine Or.inl ⟨⟨(stepRow₀ hn σ, stepCol₀ hn σ), hrc_mem, rfl, hi.2.2⟩,
          fun ⟨⟨qr, _⟩, hq, hq2, hq1⟩ ↦ ?_⟩
        dsimp only at hq1 hq2
        rw [hq2] at hq
        rcases (hS.2.2.2.2.1 hi_m qr).mp hq with rfl | ⟨rfl, _⟩
        · exact lt_asymm hi.1 hq1
        · exact lt_irrefl _ hq1
      · have hi_m := hi
        rw [mem_enclosedRows] at hi
        refine Or.inr ⟨⟨(stepRow₀ hn σ, stepCol₀ hn σ), hrc_mem, rfl, hi.1⟩,
          fun ⟨⟨_, qc⟩, hq, hq1, hq2⟩ ↦ ?_⟩
        dsimp only at hq1 hq2
        rw [hq1] at hq
        rcases (hS.2.2.2.1 hi_m qc).mp hq with rfl | ⟨rfl, _⟩
        · exact lt_asymm hi.2.2 hq2
        · exact lt_irrefl _ hq2
    complete := fun p hp ↦ by
      rw [mem_mkStepVerts] at hp
      let r₀' := stepRow₀' hn hirr
      let c₀' := stepCol₀' hn hirr
      let r₀ := stepRow₀ hn σ
      let c₀ := stepCol₀ hn σ
      let V := mkStepVerts hn σ M' choice
      have hrc' : (r₀', c₀') ∈ M'.vertices := by
        dsimp only [r₀', c₀']
        rw [← stepPerm_stepRow₀' hn hirr, ← hM']
        exact M'.perm_mem_vertices _
      rcases hp with ⟨p', hp', rfl⟩ | rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, _, rfl⟩ | ⟨i, hi, _, rfl⟩
      · have hp_unm := stepLift_mem_unmarked hn σ p'
        by_cases hr0 : p'.1 = r₀' <;> by_cases hc0 : p'.2 = c₀'
        · rw [show stepLift hn σ p' = (r₀, c₀) by
            rw [stepLift, hr0, hc0, rowEmb_stepRow₀', colEmb_stepCol₀']]
          exact ⟨fun _ ↦ ⟨(stepLast hn, c₀), (hS.2.1 _).mpr rfl, rfl,
              (stepRow₀_lt_and_stepCol₀_lt hn hirr).1⟩,
            fun _ ↦ ⟨(r₀, stepLast hn), (hS.2.2.1 _).mpr rfl, rfl,
              (stepRow₀_lt_and_stepCol₀_lt hn hirr).2⟩⟩
        · have hc_lt : p'.2 < c₀' := lt_of_le_of_ne
            (by have hle := M'.le_perm_of_mem hp'; rwa [hM', hr0, stepPerm_stepRow₀'] at hle) hc0
          obtain ⟨q', hq', h2, h1⟩ := (M'.complete p' hp').mp ⟨(r₀', c₀'), hrc', hr0.symm, hc_lt⟩
          exact ⟨fun _ ↦ ⟨stepLift hn σ q', mkStepVerts_mem_of_lift hn M' choice hq',
              congrArg (colEmb hn σ) h2, (rowEmb hn σ).strictMono h1⟩,
            fun _ ↦ ⟨(r₀, c₀), hrc_mem, by rw [stepLift, hr0, rowEmb_stepRow₀'],
              by change colEmb hn σ p'.2 < stepCol₀ hn σ; rw [← colEmb_stepCol₀' hn hirr]
                 exact (colEmb hn σ).strictMono hc_lt⟩⟩
        · have hr_lt : p'.1 < r₀' := lt_of_le_of_ne (by
            have hle := M'.le_perm_symm_of_mem hp'
            have hs : (stepPerm hn σ hirr).symm c₀' = r₀' := by
              dsimp only [r₀', c₀']
              rw [← stepPerm_stepRow₀' hn hirr]
              exact (stepPerm hn σ hirr).symm_apply_apply _
            rwa [hM', hc0, hs] at hle) hr0
          obtain ⟨q', hq', h1, h2⟩ := (M'.complete p' hp').mpr ⟨(r₀', c₀'), hrc', hc0.symm, hr_lt⟩
          exact ⟨fun _ ↦ ⟨(r₀, c₀), hrc_mem, by rw [stepLift, hc0, colEmb_stepCol₀'],
              by change rowEmb hn σ p'.1 < stepRow₀ hn σ; rw [← rowEmb_stepRow₀' hn hirr]
                 exact (rowEmb hn σ).strictMono hr_lt⟩,
            fun _ ↦ ⟨stepLift hn σ q', mkStepVerts_mem_of_lift hn M' choice hq',
              congrArg (rowEmb hn σ) h1, (colEmb hn σ).strictMono h2⟩⟩
        · have hr_ne : (stepLift hn σ p').1 ≠ r₀ := fun heq ↦
            hr0 ((rowEmb hn σ).injective (heq.trans (rowEmb_stepRow₀' hn hirr).symm))
          have hc_ne : (stepLift hn σ p').2 ≠ c₀ := fun heq ↦
            hc0 ((colEmb hn σ).injective (heq.trans (colEmb_stepCol₀' hn hirr).symm))
          have hR : (∃ q ∈ V, q.1 = (stepLift hn σ p').1 ∧ (stepLift hn σ p').2 < q.2) ↔
              (∃ q' ∈ M'.vertices, q'.1 = p'.1 ∧ p'.2 < q'.2) :=
            ⟨fun ⟨⟨_, qc⟩, hq, h1, h2⟩ ↦ by
              dsimp only at h1 h2
              rw [h1] at hq
              rcases (hS.2.2.2.2.2.1 hp_unm.1 hr_ne qc).mp hq with ⟨q', hq', hq'eq⟩
              exact ⟨q', hq', (rowEmb hn σ).injective (by
                change (stepLift hn σ q').1 = (stepLift hn σ p').1; rw [hq'eq]),
                (colEmb hn σ).lt_iff_lt.mp (by
                  change _ < (stepLift hn σ q').2; rw [hq'eq]; exact h2)⟩,
            fun ⟨q', hq', h1, h2⟩ ↦ ⟨stepLift hn σ q', mkStepVerts_mem_of_lift hn M' choice hq',
              congrArg (rowEmb hn σ) h1, (colEmb hn σ).strictMono h2⟩⟩
          have hD : (∃ q ∈ V, q.2 = (stepLift hn σ p').2 ∧ (stepLift hn σ p').1 < q.1) ↔
              (∃ q' ∈ M'.vertices, q'.2 = p'.2 ∧ p'.1 < q'.1) :=
            ⟨fun ⟨⟨qr, _⟩, hq, h2, h1⟩ ↦ by
              dsimp only at h1 h2
              rw [h2] at hq
              rcases (hS.2.2.2.2.2.2 hp_unm.2 hc_ne qr).mp hq with ⟨q', hq', hq'eq⟩
              exact ⟨q', hq', (colEmb hn σ).injective (by
                change (stepLift hn σ q').2 = (stepLift hn σ p').2; rw [hq'eq]),
                (rowEmb hn σ).lt_iff_lt.mp (by
                  change _ < (stepLift hn σ q').1; rw [hq'eq]; exact h1)⟩,
            fun ⟨q', hq', h2, h1⟩ ↦ ⟨stepLift hn σ q', mkStepVerts_mem_of_lift hn M' choice hq',
              congrArg (colEmb hn σ) h2, (rowEmb hn σ).strictMono h1⟩⟩
          exact hR.trans ((M'.complete p' hp').trans hD.symm)
      · refine ⟨fun ⟨_, _, _, hq2⟩ ↦ absurd hq2 (not_lt_of_ge (le_stepLast hn _)),
          fun ⟨⟨qr, _⟩, hq, hq2, hq1⟩ ↦ ?_⟩
        dsimp only at hq1 hq2
        rw [hq2] at hq
        exact absurd ((hS.2.2.1 qr).mp hq ▸ hq1) (lt_irrefl _)
      · refine ⟨fun ⟨⟨_, qc⟩, hq, hq1, hq2⟩ ↦ ?_,
          fun ⟨_, _, _, hq1⟩ ↦ absurd hq1 (not_lt_of_ge (le_stepLast hn _))⟩
        dsimp only at hq1 hq2
        rw [hq1] at hq
        exact absurd ((hS.2.1 qc).mp hq ▸ hq2) (lt_irrefl _)
      · have hi_m := hi
        rw [mem_enclosedRows] at hi
        refine ⟨fun ⟨⟨_, qc⟩, hq, hq1, hq2⟩ ↦ ?_, fun ⟨⟨qr, _⟩, hq, hq2, hq1⟩ ↦ ?_⟩
        · dsimp only at hq1 hq2
          rw [hq1] at hq
          rcases (hS.2.2.2.1 hi_m qc).mp hq with rfl | ⟨rfl, _⟩
          · exact absurd hq2 (lt_irrefl _)
          · exact absurd hq2 (lt_asymm hi.2.2)
        · dsimp only at hq1 hq2
          rw [hq2] at hq
          rcases (hS.2.2.2.2.1 hi_m qr).mp hq with rfl | ⟨rfl, _⟩
          · exact absurd hq1 (lt_irrefl _)
          · exact absurd hq1 (lt_asymm hi.1)
      · have hi_m := hi
        rw [mem_enclosedRows] at hi
        exact ⟨fun _ ↦ ⟨(i, σ i), (hS.2.2.2.2.1 hi_m _).mpr (Or.inl rfl), rfl, hi.1⟩,
          fun _ ↦ ⟨(r₀, stepLast hn), (hS.2.2.1 _).mpr rfl, rfl,
            apply_lt_stepLast_of_mem_enclosedRows hn σ hi_m⟩⟩
      · have hi_m := hi
        rw [mem_enclosedRows] at hi
        exact ⟨fun _ ↦ ⟨(stepLast hn, c₀), (hS.2.1 _).mpr rfl, rfl, hi.2.1⟩,
          fun _ ↦ ⟨(i, σ i), (hS.2.2.2.1 hi_m _).mpr (Or.inl rfl), rfl, hi.2.2⟩⟩
    row_nonempty := fun i ↦ by
      by_cases hlast : i = stepLast hn
      · exact ⟨stepCol₀ hn σ, hlast ▸ (hS.2.1 _).mpr rfl⟩
      · by_cases hiE : i ∈ enclosedRows hn σ
        · exact ⟨σ i, (hS.2.2.2.1 hiE _).mpr (Or.inl rfl)⟩
        · rcases (mem_range_rowEmb hn σ i).mpr ((mem_unmarkedRows hn σ i).mpr ⟨hlast, hiE⟩) with
            ⟨x, rfl⟩
          obtain ⟨y, hy⟩ := M'.row_nonempty x
          exact ⟨colEmb hn σ y, mkStepVerts_mem_of_lift hn M' choice hy⟩
    col_nonempty := fun j ↦ by
      by_cases hlast : j = stepLast hn
      · exact ⟨stepRow₀ hn σ, hlast ▸ (hS.2.2.1 _).mpr rfl⟩
      · by_cases hjE : j ∈ (enclosedRows hn σ).image σ
        · rcases Finset.mem_image.mp hjE with ⟨i, hi, rfl⟩
          exact ⟨i, (hS.2.2.2.2.1 hi _).mpr (Or.inl rfl)⟩
        · rcases (mem_range_colEmb hn σ j).mpr ((mem_unmarkedCols hn σ j).mpr ⟨hlast, hjE⟩) with
            ⟨y, rfl⟩
          obtain ⟨x, hx⟩ := M'.col_nonempty y
          exact ⟨rowEmb hn σ x, mkStepVerts_mem_of_lift hn M' choice hx⟩ }

/-- Membership characterization for vertices of `mkStepCNM`. -/
theorem mem_mkStepCNM_vertices {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hirr : Dynamics.IsIrreduciblePerm σ) (M' : CNM (stepSize hn σ))
    (hM' : M'.perm = stepPerm hn σ hirr) (choice : enclosedRows hn σ → Bool) (p : Fin n × Fin n) :
    p ∈ (mkStepCNM hn σ hirr M' hM' choice).vertices ↔ p ∈ mkStepVerts hn σ M' choice := by
  let _ := M'.vertices
  rw [mkStepCNM]

/-- The inductive step construction `mkStepCNM` produces a CNM whose associated permutation is
`σ`. -/
theorem mkStepCNM_perm {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n))
    (hirr : Dynamics.IsIrreduciblePerm σ) (M' : CNM (stepSize hn σ))
    (hM' : M'.perm = stepPerm hn σ hirr) (choice : enclosedRows hn σ → Bool) :
    (mkStepCNM hn σ hirr M' hM' choice).perm = σ := by
  have hS := mkStepVerts_spec hn hirr M' choice
  refine Equiv.ext fun i ↦ ?_
  rw [← (mkStepCNM hn σ hirr M' hM' choice).isLeaf_iff_perm_eq]
  have hmem : (i, σ i) ∈ (mkStepCNM hn σ hirr M' hM' choice).vertices := by
    rw [mem_mkStepCNM_vertices]
    by_cases hlast : i = stepLast hn
    · exact hlast ▸ (hS.2.1 _).mpr rfl
    · by_cases hiE : i ∈ enclosedRows hn σ
      · exact (hS.2.2.2.1 hiE _).mpr (Or.inl rfl)
      · rcases (mem_range_rowEmb hn σ i).mpr ((mem_unmarkedRows hn σ i).mpr ⟨hlast, hiE⟩) with
          ⟨x, rfl⟩
        by_cases hx0 : x = stepRow₀' hn hirr
        · rw [hx0, rowEmb_stepRow₀']
          exact (σ.apply_symm_apply _ : σ (stepRow₀ hn σ) = stepLast hn) ▸ (hS.2.2.1 _).mpr rfl
        · have hleaf' : (x, stepPerm hn σ hirr x) ∈ M'.vertices := hM' ▸ M'.perm_mem_vertices x
          have hlift : stepLift hn σ (x, stepPerm hn σ hirr x) =
              (rowEmb hn σ x, σ (rowEmb hn σ x)) :=
            Prod.ext rfl (colEmb_stepPerm_of_ne hn hirr hx0)
          exact hlift ▸ mkStepVerts_mem_of_lift hn M' choice hleaf'
  rw [CNM.isLeaf_iff_rightmost hmem]
  intro ⟨qr, qc⟩ hq hq1
  dsimp only at hq1 ⊢
  rw [mem_mkStepCNM_vertices, hq1] at hq
  by_cases hlast : i = stepLast hn
  · rw [hlast] at hq ⊢
    rw [(hS.2.1 qc).mp hq, stepCol₀_def]
  · by_cases hiE : i ∈ enclosedRows hn σ
    · rcases (hS.2.2.2.1 hiE qc).mp hq with rfl | ⟨rfl, _⟩
      · exact le_rfl
      · exact le_of_lt ((mem_enclosedRows hn σ i).mp hiE).2.2
    · by_cases hr₀ : i = stepRow₀ hn σ
      · rw [hr₀, show σ (stepRow₀ hn σ) = stepLast hn from σ.apply_symm_apply _]
        exact le_stepLast hn qc
      · have hiU := (mem_unmarkedRows hn σ i).mpr ⟨hlast, hiE⟩
        rcases (hS.2.2.2.2.2.1 hiU hr₀ qc).mp hq with ⟨q', hq', hq'eq⟩
        rcases (mem_range_rowEmb hn σ i).mpr hiU with ⟨x, hxi⟩
        have hx_ne : x ≠ stepRow₀' hn hirr := fun heq ↦
          hr₀ (hxi.symm.trans (heq ▸ rowEmb_stepRow₀' hn hirr))
        have hq'1 : q'.1 = x := (rowEmb hn σ).injective (by
          change (stepLift hn σ q').1 = rowEmb hn σ x; rw [hq'eq, hxi])
        have hle' : q'.2 ≤ M'.perm x := M'.le_perm_of_mem (hq'1 ▸ (by rwa [Prod.mk.eta]))
        rw [hM'] at hle'
        have hq2 : qc = colEmb hn σ q'.2 := by
          change qc = (stepLift hn σ q').2
          rw [hq'eq]
        rw [hq2, ← hxi, ← colEmb_stepPerm_of_ne hn hirr hx_ne]
        exact (colEmb hn σ).monotone hle'

/-- Distinct upward/leftward connection choices for enclosed leaves yield distinct CNMs. -/
theorem mkStepCNM_ne_of_choice_ne {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) (M' : CNM (stepSize hn σ))
    (hM' : M'.perm = stepPerm hn σ hirr) {choice₁ choice₂ : enclosedRows hn σ → Bool}
    (hne : choice₁ ≠ choice₂) :
    mkStepCNM hn σ hirr M' hM' choice₁ ≠ mkStepCNM hn σ hirr M' hM' choice₂ := by
  have hex : ∃ i : enclosedRows hn σ, choice₁ i ≠ choice₂ i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hex with ⟨⟨i, hi⟩, hdiff⟩
  intro heq
  have hne_row : stepRow₀ hn σ ≠ i := ne_of_lt ((mem_enclosedRows hn σ i).mp hi).1
  have hmem_iff : ∀ ch : enclosedRows hn σ → Bool,
      (stepRow₀ hn σ, σ i) ∈ (mkStepCNM hn σ hirr M' hM' ch).vertices ↔ ch ⟨i, hi⟩ = true := by
    intro ch
    rw [mem_mkStepCNM_vertices, (mkStepVerts_spec hn hirr M' ch).2.2.2.2.1 hi]
    simp [hne_row]
  have h1 := hmem_iff choice₁
  have h2 := hmem_iff choice₂
  rw [heq] at h1
  have heq_b := h1.symm.trans h2
  cases hb₁ : choice₁ ⟨i, hi⟩ <;> cases hb₂ : choice₂ ⟨i, hi⟩ <;> simp_all

/-- Recovering the reduced matrix `M'` from `mkStepCNM`: distinct reduced CNMs produce distinct
lifted CNMs regardless of the connection choices. -/
theorem mkStepCNM_injective {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) {M₁' M₂' : CNM (stepSize hn σ)}
    (hM₁' : M₁'.perm = stepPerm hn σ hirr) (hM₂' : M₂'.perm = stepPerm hn σ hirr)
    (choice₁ choice₂ : enclosedRows hn σ → Bool)
    (heq : mkStepCNM hn σ hirr M₁' hM₁' choice₁ = mkStepCNM hn σ hirr M₂' hM₂' choice₂) :
    M₁' = M₂' := by
  ext p'
  have hmem : ∀ (M' : CNM (stepSize hn σ)) (hM' : M'.perm = stepPerm hn σ hirr)
      (ch : enclosedRows hn σ → Bool),
      stepLift hn σ p' ∈ (mkStepCNM hn σ hirr M' hM' ch).vertices ↔ p' ∈ M'.vertices := by
    intro M' hM' ch
    rw [mem_mkStepCNM_vertices]
    have hp_unm := stepLift_mem_unmarked hn σ p'
    have hη : stepLift hn σ p' = ((stepLift hn σ p').1, (stepLift hn σ p').2) := rfl
    rw [hη, (mkStepVerts_spec hn hirr M' ch).1 hp_unm.1 hp_unm.2]
    exact ⟨fun ⟨q', hq', hq'eq⟩ ↦ (stepLift_injective hn σ hq'eq) ▸ hq', fun hp' ↦ ⟨p', hp', rfl⟩⟩
  rw [← hmem M₁' hM₁' choice₁, ← hmem M₂' hM₂' choice₂, heq]

/-! ### Characterization of Irreducible Leaf Matrices -/

/-- A permutation `σ` on `Fin n` (for `0 < n`) is the associated permutation of at least one `CNM n`
if and only if `σ` is irreducible. -/
theorem exists_cnm_perm_eq_iff_isIrreduciblePerm {n : ℕ} (hn : 0 < n)
    (σ : Equiv.Perm (Fin n)) :
    (∃ M : CNM n, M.perm = σ) ↔ Dynamics.IsIrreduciblePerm σ := by
  refine ⟨fun ⟨M, hM⟩ ↦ isIrreduciblePerm_of_cnm_perm hM, fun hirr ↦ ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · omega
    · exact ⟨CNM.one, by rw [CNM.one_perm]; exact Equiv.ext fun i ↦ Subsingleton.elim _ _⟩
    · have hn' : 2 ≤ n := hn2
      obtain ⟨M', hM'⟩ := ih (stepSize hn' σ) (stepSize_lt hn' σ) (stepSize_pos hn' hirr)
        (stepPerm hn' σ hirr) (isIrreduciblePerm_stepPerm hn' σ hirr)
      exact ⟨mkStepCNM hn' σ hirr M' hM' (fun _ ↦ false),
        mkStepCNM_perm hn' σ hirr M' hM' (fun _ ↦ false)⟩

/-- Whenever `enclosedRows hn σ` is nonempty for an irreducible permutation `σ`, choosing upward
versus leftward connections yields at least two distinct `CNM n` realizations of `σ`. -/
theorem exists_two_cnm_of_enclosedRows_nonempty {n : ℕ} (hn : 2 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hirr : Dynamics.IsIrreduciblePerm σ) (henc : (enclosedRows hn σ).Nonempty) :
    ∃ M₁ M₂ : CNM n, M₁ ≠ M₂ ∧ M₁.perm = σ ∧ M₂.perm = σ := by
  obtain ⟨M', hM'⟩ := (exists_cnm_perm_eq_iff_isIrreduciblePerm (stepSize_pos hn hirr)
    (stepPerm hn σ hirr)).mpr (isIrreduciblePerm_stepPerm hn σ hirr)
  obtain ⟨i, hi⟩ := henc
  refine ⟨mkStepCNM hn σ hirr M' hM' (fun _ ↦ true),
    mkStepCNM hn σ hirr M' hM' (fun _ ↦ false), ?_,
    mkStepCNM_perm hn σ hirr M' hM' _, mkStepCNM_perm hn σ hirr M' hM' _⟩
  refine mkStepCNM_ne_of_choice_ne hn hirr M' hM' fun heq ↦ ?_
  exact Bool.noConfusion (congrFun heq ⟨i, hi⟩)

/-- A permutation matrix `σ.permMatrix R` over any nontrivial ring or semiring `R` is the leaf
matrix of at least one `CNM n` (`0 < n`) if and only if `σ` is irreducible. -/
theorem exists_cnm_leafMatrix_eq_iff_isIrreduciblePerm {n : ℕ} (hn : 0 < n)
    (R : Type*) [Zero R] [One R] [NeZero (1 : R)] (σ : Equiv.Perm (Fin n)) :
    (∃ M : CNM n, M.leafMatrix R = σ.permMatrix R) ↔ Dynamics.IsIrreduciblePerm σ := by
  rw [← exists_cnm_perm_eq_iff_isIrreduciblePerm hn σ]
  refine exists_congr fun M ↦ ?_
  rw [M.leafMatrix_eq_permMatrix R]
  refine ⟨fun h ↦ Equiv.ext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  have hij := congrFun (congrFun h i) (M.perm i)
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, ite_true] at hij
  split_ifs at hij with heq
  · exact heq.symm
  · exact absurd hij one_ne_zero

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117
