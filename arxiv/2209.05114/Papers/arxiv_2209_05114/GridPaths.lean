module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anina Gruica, Alberto Ravagnani, "Rook
   Theory of the Etzion-Silberstein Conjecture", arXiv:2209.05114,
   https://arxiv.org/abs/2209.05114, DOI: https://doi.org/10.5802/alco.337. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QRook
public import Mathlib.Data.Finset.Sort

/-!
# Grid Paths and Bijection with Proper Ferrers Boards

This module develops the lattice-path representation and enumeration of proper Ferrers boards
underlying Gruica and Ravagnani's study on the rook theory of the Etzion–Silberstein conjecture.
All results are proved under standard Lean axioms:

1. **Grid paths (`gridPaths`)**: down-and-right paths in an `(n - 1) × (m - 1)` grid, encoded as
   Boolean words `Fin (m + n - 2) → Bool` (`true` for right step `R`, `false` for down step `D`)
   containing `m - 1` `true`s, with cardinality `(m + n - 2).choose (n - 1)` for `1 ≤ n` and
   `1 ≤ m`.
2. **Proper Ferrers boards and the grid-path bijection (`properFerrersBoards`, `boardToGridPath`,
   `gridPathToBoard`, `properFerrersBoardsEquivGridPaths`)**: top-right-aligned `n × m` Ferrers
   boards containing both `(0, 0)` and `(n - 1, m - 1)` (equivalently `1 ≤ c_1 ≤ ⋯ ≤ c_m = n`),
   explicit mutually inverse maps to `gridPaths n m`, anti-diagonal transposition symmetry, and
   binomial count `(m + n - 2).choose (n - 1)`.

## Main declarations

- `Papers.«arxiv-2209.05114».gridPaths`, `Papers.«arxiv-2209.05114».gridPaths_def`,
  `Papers.«arxiv-2209.05114».mem_gridPaths`,
  `Papers.«arxiv-2209.05114».card_false_of_mem_gridPaths`,
  `Papers.«arxiv-2209.05114».card_gridPaths`.
- `Papers.«arxiv-2209.05114».properFerrersBoards`,
  `Papers.«arxiv-2209.05114».properFerrersBoards_def`,
  `Papers.«arxiv-2209.05114».mem_properFerrersBoards`,
  `Papers.«arxiv-2209.05114».mem_properFerrersBoards_iff_corners`,
  `Papers.«arxiv-2209.05114».transpose_mem_properFerrersBoards`.
- `Papers.«arxiv-2209.05114».boardToGridPath`, `Papers.«arxiv-2209.05114».gridPathToBoard`,
  `Papers.«arxiv-2209.05114».colHeight_gridPathToBoard_of_lt`,
  `Papers.«arxiv-2209.05114».colHeight_gridPathToBoard_last`,
  `Papers.«arxiv-2209.05114».gridPathToBoard_boardToGridPath`,
  `Papers.«arxiv-2209.05114».boardToGridPath_gridPathToBoard`,
  `Papers.«arxiv-2209.05114».properFerrersBoardsEquivGridPaths`,
  `Papers.«arxiv-2209.05114».card_properFerrersBoards`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:5}`):

- `\label{prop:countfs}` (`main.tex:1449–1464`): `gridPaths`, `card_gridPaths`,
  `properFerrersBoards`, `boardToGridPath`, `gridPathToBoard`,
  `properFerrersBoardsEquivGridPaths`, `card_properFerrersBoards`.
- `\label{rem:wlog}` (`main.tex:1516–1529`): `transpose_mem_properFerrersBoards`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics

/-! ### Grid paths $\mathcal{P}(n, m)$ -/

section GridPaths

/-- The finite set $\mathcal{P}(n, m)$ of down-and-right paths in an `(n - 1) × (m - 1)` grid,
encoded as Boolean step words `s : Fin (m + n - 2) → Bool` (`true` for a right step `R`, `false`
for a down step `D`) containing exactly `m - 1` right steps. -/
def gridPaths (n m : ℕ) : Finset (Fin (m + n - 2) → Bool) :=
  Finset.univ.filter fun s ↦
    (Finset.univ.filter fun i : Fin (m + n - 2) ↦ s i = true).card = m - 1

/-- Definitional unfolding of `gridPaths`. -/
theorem gridPaths_def (n m : ℕ) :
    gridPaths n m =
      Finset.univ.filter fun s ↦
        (Finset.univ.filter fun i : Fin (m + n - 2) ↦ s i = true).card = m - 1 := by rfl

@[simp, grind =]
theorem mem_gridPaths {n m : ℕ} {s : Fin (m + n - 2) → Bool} :
    s ∈ gridPaths n m ↔
      (Finset.univ.filter fun i : Fin (m + n - 2) ↦ s i = true).card = m - 1 := by
  simp [gridPaths_def]

private theorem card_words_true_eq (L r : ℕ) :
    (Finset.univ.filter fun s : Fin L → Bool ↦
      (Finset.univ.filter fun i : Fin L ↦ s i = true).card = r).card = L.choose r := by
  have hbij :
      (Finset.univ.filter fun s : Fin L → Bool ↦
        (Finset.univ.filter fun i : Fin L ↦ s i = true).card = r).card =
      (Finset.powersetCard r (Finset.univ : Finset (Fin L))).card := by
    refine Finset.card_bij (fun s _ ↦ Finset.univ.filter fun i : Fin L ↦ s i = true) ?_ ?_ ?_
    · intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
    · intro s₁ _ s₂ _ h
      ext i
      have hi := Finset.ext_iff.mp h i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : s₁ i <;> cases h2 : s₂ i <;> simp_all
    · intro A hA
      refine ⟨fun i ↦ decide (i ∈ A), ?_, ?_⟩
      · simp [(Finset.mem_powersetCard.mp hA).2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- For `1 ≤ n` and `1 ≤ m`, every path in `gridPaths n m` has exactly `n - 1` `false` (`D`) steps.
-/
theorem card_false_of_mem_gridPaths {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {s : Fin (m + n - 2) → Bool} (hs : s ∈ gridPaths n m) :
    (Finset.univ.filter fun i : Fin (m + n - 2) ↦ s i = false).card = n - 1 := by
  have htrue := mem_gridPaths.mp hs
  have hnot : (Finset.univ.filter fun i : Fin (m + n - 2) ↦ s i = false) =
      Finset.univ.filter fun i : Fin (m + n - 2) ↦ ¬ s i = true := by
    ext i; cases s i <;> simp
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (m + n - 2))))
    (p := fun i : Fin (m + n - 2) ↦ s i = true)
  rw [Finset.card_fin, htrue, ← hnot] at hsum
  omega

/-- For `1 ≤ n` and `1 ≤ m`, the number of grid paths in $\mathcal{P}(n, m)$ is
`(m + n - 2).choose (n - 1)`. -/
theorem card_gridPaths {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (gridPaths n m).card = (m + n - 2).choose (n - 1) := by
  rw [gridPaths_def, card_words_true_eq]
  have hle : m - 1 ≤ m + n - 2 := by omega
  have hsub : m + n - 2 - (m - 1) = n - 1 := by omega
  rw [← Nat.choose_symm hle, hsub]

end GridPaths

/-! ### Proper Ferrers boards and explicit bijection with grid paths -/

section Bijection

/-- The finite set of proper `n × m` top-right-aligned Ferrers boards, i.e., boards with `0 < n`,
`0 < m`, positive column height in every column (`1 ≤ c_1 ≤ ⋯ ≤ c_m`), and full rightmost column
`c_m = n`. -/
noncomputable def properFerrersBoards (n m : ℕ) : Finset (FerrersBoard n m) :=
  Finset.univ.filter fun B : FerrersBoard n m ↦
    0 < n ∧ 0 < m ∧ (∀ j : Fin m, 1 ≤ B.colHeight j) ∧
      ∀ hm : 0 < m, B.colHeight ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = n

/-- Definitional unfolding of `properFerrersBoards`. -/
theorem properFerrersBoards_def (n m : ℕ) :
    properFerrersBoards n m =
      Finset.univ.filter fun B : FerrersBoard n m ↦
        0 < n ∧ 0 < m ∧ (∀ j : Fin m, 1 ≤ B.colHeight j) ∧
          ∀ hm : 0 < m, B.colHeight ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = n := by rfl

@[simp, grind =]
theorem mem_properFerrersBoards {n m : ℕ} {B : FerrersBoard n m} :
    B ∈ properFerrersBoards n m ↔
      0 < n ∧ 0 < m ∧ (∀ j : Fin m, 1 ≤ B.colHeight j) ∧
        ∀ hm : 0 < m, B.colHeight ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = n := by
  simp [properFerrersBoards_def]

/-- Corner-membership characterization of `properFerrersBoards n m`: a top-right-aligned Ferrers
board is proper iff `0 < n`, `0 < m`, and both the top-left corner `(0, 0)` and the bottom-right
corner `(n - 1, m - 1)` belong to `B`. -/
theorem mem_properFerrersBoards_iff_corners {n m : ℕ} {B : FerrersBoard n m} :
    B ∈ properFerrersBoards n m ↔
      ∃ (hn : 0 < n) (hm : 0 < m),
        (⟨0, hn⟩, ⟨0, hm⟩) ∈ B ∧
          (⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩,
            ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ∈ B := by
  rw [mem_properFerrersBoards]
  constructor
  · rintro ⟨hn, hm, hpos, hlast⟩
    refine ⟨hn, hm, ?_, ?_⟩
    · rw [FerrersBoard.mem_iff_lt_colHeight]
      exact hpos ⟨0, hm⟩
    · rw [FerrersBoard.mem_iff_lt_colHeight, hlast hm]
      exact Nat.sub_lt hn Nat.zero_lt_one
  · rintro ⟨hn, hm, h00, hlast⟩
    refine ⟨hn, hm, fun j ↦ ?_, fun hm' ↦ ?_⟩
    · have hj : (⟨0, hn⟩, j) ∈ B := B.right_mem (Fin.le_def.mpr (Nat.zero_le j.1)) h00
      exact FerrersBoard.mem_iff_lt_colHeight.mp hj
    · have hlt : n - 1 < B.colHeight ⟨m - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩ :=
        FerrersBoard.mem_iff_lt_colHeight.mp hlast
      have hle : B.colHeight ⟨m - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩ ≤ n :=
        B.colHeight_le ⟨m - 1, Nat.sub_lt hm' Nat.zero_lt_one⟩
      omega

private theorem transpose_mem_properFerrersBoards_of_mem {n m : ℕ} {B : FerrersBoard n m}
    (h : B ∈ properFerrersBoards n m) : B.transpose ∈ properFerrersBoards m n := by
  obtain ⟨hn, hm, h00, hlast⟩ := mem_properFerrersBoards_iff_corners.mp h
  refine mem_properFerrersBoards_iff_corners.mpr ⟨hm, hn, ?_, ?_⟩
  · rw [FerrersBoard.mem_transpose]
    convert hlast using 1; ext <;> simp [Fin.val_rev]
  · rw [FerrersBoard.mem_transpose]
    convert h00 using 1; ext <;> simp [Fin.val_rev] <;> omega

/-- Anti-diagonal transposition maps `properFerrersBoards n m` onto `properFerrersBoards m n`. -/
theorem transpose_mem_properFerrersBoards {n m : ℕ} {B : FerrersBoard n m} :
    B.transpose ∈ properFerrersBoards m n ↔ B ∈ properFerrersBoards n m :=
  ⟨fun h ↦ B.transpose_transpose ▸ transpose_mem_properFerrersBoards_of_mem h,
   transpose_mem_properFerrersBoards_of_mem⟩

/-- Map sending a Ferrers board `B : FerrersBoard n m` to its boundary lattice path in
`Fin (m + n - 2) → Bool`: step `t` is `true` (`R`) iff `t.1 = j.1 + (B.colHeight j - 1)` for some
column `j : Fin (m - 1)`. -/
def boardToGridPath {n m : ℕ} (B : FerrersBoard n m) : Fin (m + n - 2) → Bool :=
  fun t ↦ decide (∃ j : Fin (m - 1), j.1 + (B.colHeight ⟨j.1, by omega⟩ - 1) = t.1)

/-- Definitional unfolding of `boardToGridPath`. -/
theorem boardToGridPath_def {n m : ℕ} (B : FerrersBoard n m) :
    boardToGridPath B =
      fun t ↦ decide (∃ j : Fin (m - 1), j.1 + (B.colHeight ⟨j.1, by omega⟩ - 1) = t.1) := by rfl

@[simp, grind =]
theorem boardToGridPath_apply {n m : ℕ} (B : FerrersBoard n m) (t : Fin (m + n - 2)) :
    boardToGridPath B t =
      decide (∃ j : Fin (m - 1), j.1 + (B.colHeight ⟨j.1, by omega⟩ - 1) = t.1) := by rfl

/-- Characterization of `boardToGridPath B t = true`. -/
theorem boardToGridPath_eq_true_iff {n m : ℕ} (B : FerrersBoard n m) (t : Fin (m + n - 2)) :
    boardToGridPath B t = true ↔
      ∃ j : Fin (m - 1), j.1 + (B.colHeight ⟨j.1, by omega⟩ - 1) = t.1 := by
  simp [boardToGridPath_apply]

private theorem card_filter_interval_le (L a d : ℕ) :
    (Finset.univ.filter fun t : Fin L ↦ a ≤ t.1 ∧ t.1 < a + d).card ≤ d := by
  set S := Finset.univ.filter fun t : Fin L ↦ a ≤ t.1 ∧ t.1 < a + d
  have hinj : Set.InjOn (fun t : Fin L ↦ t.1 - a) S := by
    intro t₁ ht₁ t₂ ht₂ h
    dsimp only at h
    have h₁ : a ≤ t₁.1 := (Finset.mem_filter.mp ht₁).2.1
    have h₂ : a ≤ t₂.1 := (Finset.mem_filter.mp ht₂).2.1
    exact Fin.ext (by omega)
  have hsub : S.image (fun t : Fin L ↦ t.1 - a) ⊆ Finset.range d := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have ht' := (Finset.mem_filter.mp ht).2
    exact Finset.mem_range.mpr (by omega)
  calc S.card = (S.image (fun t : Fin L ↦ t.1 - a)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range d).card := Finset.card_le_card hsub
    _ = d := Finset.card_range d

/-- Map reconstructing an `n × m` top-right-aligned Ferrers board from a Boolean step word
`s : Fin (m + n - 2) → Bool`: cell `(i, j)` lies in the board iff at most `j` right (`true`) steps
occur among the first `i + j` steps of `s`. -/
def gridPathToBoard {n m : ℕ} (s : Fin (m + n - 2) → Bool) : FerrersBoard n m where
  cells := Finset.univ.filter fun p : Fin n × Fin m ↦
    (Finset.univ.filter fun t : Fin (m + n - 2) ↦ t.1 < p.1.1 + p.2.1 ∧ s t = true).card ≤ p.2.1
  up_mem {i i' j} hi hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine le_trans (Finset.card_le_card fun t ht ↦ ?_) hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨lt_of_lt_of_le ht.1 (Nat.add_le_add_right hi j.1), ht.2⟩
  right_mem {i j j'} hj hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    let A := Finset.univ.filter fun t : Fin (m + n - 2) ↦ t.1 < i.1 + j.1 ∧ s t = true
    let C := Finset.univ.filter fun t : Fin (m + n - 2) ↦
      i.1 + j.1 ≤ t.1 ∧ t.1 < i.1 + j.1 + (j'.1 - j.1)
    have hsub : (Finset.univ.filter fun t : Fin (m + n - 2) ↦ t.1 < i.1 + j'.1 ∧ s t = true) ⊆
        A ∪ C := by
      intro t ht
      simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at ht ⊢
      by_cases hlt : t.1 < i.1 + j.1
      · exact Or.inl ⟨hlt, ht.2⟩
      · have hjle : j.1 ≤ j'.1 := hj
        exact Or.inr ⟨Nat.le_of_not_lt hlt, by omega⟩
    have hA : A.card ≤ j.1 := hp
    have hC : C.card ≤ j'.1 - j.1 := card_filter_interval_le (m + n - 2) (i.1 + j.1) (j'.1 - j.1)
    have hu : (A ∪ C).card ≤ A.card + C.card := Finset.card_union_le A C
    have hcard := (Finset.card_le_card hsub).trans hu
    have hjle : j.1 ≤ j'.1 := hj
    omega

/-- Definitional unfolding of `gridPathToBoard`. -/
theorem gridPathToBoard_def {n m : ℕ} (s : Fin (m + n - 2) → Bool) :
    (gridPathToBoard s).cells =
      Finset.univ.filter fun p : Fin n × Fin m ↦
        (Finset.univ.filter fun t : Fin (m + n - 2) ↦ t.1 < p.1.1 + p.2.1 ∧ s t = true).card ≤
          p.2.1 := by rfl

@[simp, grind =]
theorem mem_gridPathToBoard {n m : ℕ} {s : Fin (m + n - 2) → Bool} {p : Fin n × Fin m} :
    p ∈ gridPathToBoard s ↔
      (Finset.univ.filter fun t : Fin (m + n - 2) ↦ t.1 < p.1.1 + p.2.1 ∧ s t = true).card ≤
        p.2.1 := by
  simp [← FerrersBoard.mem_cells, gridPathToBoard_def]

private theorem card_filter_lt_fin_eq {k a : ℕ} (ha : a ≤ k) :
    (Finset.univ.filter fun r : Fin k ↦ r.1 < a).card = a := by
  have hmap : (Finset.univ.filter fun r : Fin k ↦ r.1 < a) =
      Finset.univ.map (Fin.castLEEmb ha) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.2⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

private theorem card_filter_lt_le_iff_of_strictMono {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f)
    (j : Fin k) (a : ℕ) :
    (Finset.univ.filter fun r : Fin k ↦ f r < a).card ≤ j.1 ↔ a ≤ f j := by
  constructor
  · intro hle
    by_contra hgt
    have hlt : f j < a := Nat.lt_of_not_ge hgt
    have hsub : (Finset.univ.filter fun r : Fin k ↦ r.1 < j.1 + 1) ⊆
        Finset.univ.filter fun r : Fin k ↦ f r < a := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact (hf.monotone (Fin.le_def.mpr (Nat.lt_succ_iff.mp hr))).trans_lt hlt
    have hc := Finset.card_le_card hsub
    rw [card_filter_lt_fin_eq (Nat.succ_le_of_lt j.2)] at hc
    omega
  · intro hle
    have hsub : (Finset.univ.filter fun r : Fin k ↦ f r < a) ⊆
        Finset.univ.filter fun r : Fin k ↦ r.1 < j.1 := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact Fin.lt_def.mp (hf.lt_iff_lt.mp (hr.trans_le hle))
    exact (Finset.card_le_card hsub).trans_eq (card_filter_lt_fin_eq j.2.le)

private theorem eq_of_forall_fin_lt_iff {n a b : ℕ} (ha : a ≤ n) (hb : b ≤ n)
    (h : ∀ i : Fin n, i.1 < a ↔ i.1 < b) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hba
  · exact (lt_irrefl a) ((h ⟨a, hab.trans_le hb⟩).mpr hab)
  · exact (lt_irrefl b) ((h ⟨b, hba.trans_le ha⟩).mp hba)

private theorem strictMono_fin_val_le {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) (j : Fin k) :
    j.1 ≤ f j := by
  obtain ⟨a, ha⟩ := j
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    have ha' : a < k := Nat.lt_of_succ_lt ha
    have hlt : f ⟨a, ha'⟩ < f ⟨a + 1, ha⟩ := hf (Fin.lt_def.mpr (Nat.lt_succ_self a))
    have hle := ih ha'
    simp only at hle ⊢
    omega

private theorem strictMono_fin_add_le {k : ℕ} {f : Fin k → ℕ} (hf : StrictMono f) (j : Fin k) :
    ∀ d : ℕ, ∀ (hd : j.1 + d < k), f j + d ≤ f ⟨j.1 + d, hd⟩ := by
  intro d
  induction d with
  | zero => intro hd; simp
  | succ d ih =>
    intro hd
    have hd' : j.1 + d < k := by omega
    have hlt : f ⟨j.1 + d, hd'⟩ < f ⟨j.1 + (d + 1), hd⟩ :=
      hf (Fin.lt_def.mpr (by simp))
    have hle := ih hd'
    omega

private def boardStepEmb {n m : ℕ} (hn : 1 ≤ n) (B : FerrersBoard n m) :
    Fin (m - 1) ↪o Fin (m + n - 2) :=
  OrderEmbedding.ofStrictMono
    (fun j ↦ ⟨j.1 + (B.colHeight ⟨j.1, by omega⟩ - 1), by
      have hc : B.colHeight ⟨j.1, by omega⟩ ≤ n := B.colHeight_le _
      have hj := j.2
      omega⟩)
    (fun j₁ j₂ hlt ↦ by
      rw [Fin.lt_def] at hlt ⊢
      have hmono : B.colHeight ⟨j₁.1, by omega⟩ ≤ B.colHeight ⟨j₂.1, by omega⟩ :=
        B.colHeight_mono (Fin.le_def.mpr hlt.le)
      dsimp only
      omega)

private theorem filter_boardToGridPath_eq_map {n m : ℕ} (hn : 1 ≤ n) (B : FerrersBoard n m) :
    (Finset.univ.filter fun t : Fin (m + n - 2) ↦ boardToGridPath B t = true) =
      Finset.univ.map (boardStepEmb hn B).toEmbedding := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, boardToGridPath_eq_true_iff,
    Finset.mem_map, RelEmbedding.coe_toEmbedding]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Fin.ext hj⟩, fun ⟨j, hj⟩ ↦ ⟨j, congrArg Fin.val hj⟩⟩

private theorem card_true_lt_boardToGridPath {n m : ℕ} (hn : 1 ≤ n) (B : FerrersBoard n m)
    (k : ℕ) :
    (Finset.univ.filter fun t : Fin (m + n - 2) ↦ t.1 < k ∧ boardToGridPath B t = true).card =
      (Finset.univ.filter fun j : Fin (m - 1) ↦ (boardStepEmb hn B j).1 < k).card := by
  symm
  refine Finset.card_bij (fun j _ ↦ boardStepEmb hn B j) ?_ ?_ ?_
  · intro j hj
    have hlt : (boardStepEmb hn B j).1 < k := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt,
      (boardToGridPath_eq_true_iff B _).mpr ⟨j, rfl⟩⟩
  · intro j₁ _ j₂ _ h
    exact (boardStepEmb hn B).injective h
  · intro t ht
    obtain ⟨hlt, htrue⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨j, hj⟩ := (boardToGridPath_eq_true_iff B t).mp htrue
    have heq : boardStepEmb hn B j = t := Fin.ext hj
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hlt⟩, heq⟩

/-- Whenever `1 ≤ n`, `boardToGridPath B` belongs to `gridPaths n m`. -/
theorem boardToGridPath_mem_gridPaths_of_one_le {n m : ℕ} (hn : 1 ≤ n) (B : FerrersBoard n m) :
    boardToGridPath B ∈ gridPaths n m := by
  rw [mem_gridPaths, filter_boardToGridPath_eq_map hn B, Finset.card_map, Finset.card_fin]

/-- For every proper `n × m` Ferrers board `B`, `boardToGridPath B` belongs to `gridPaths n m`. -/
theorem boardToGridPath_mem_gridPaths {n m : ℕ} {B : FerrersBoard n m}
    (hB : B ∈ properFerrersBoards n m) :
    boardToGridPath B ∈ gridPaths n m :=
  boardToGridPath_mem_gridPaths_of_one_le (mem_properFerrersBoards.mp hB).1 B

/-- For `1 ≤ n`, `1 ≤ m`, and `s ∈ gridPaths n m`, `gridPathToBoard s` belongs to
`properFerrersBoards n m`. -/
theorem gridPathToBoard_mem_properFerrersBoards {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {s : Fin (m + n - 2) → Bool} (hs : s ∈ gridPaths n m) :
    gridPathToBoard s ∈ properFerrersBoards n m := by
  rw [mem_properFerrersBoards_iff_corners]
  refine ⟨hn, hm, ?_, ?_⟩
  · rw [mem_gridPathToBoard]
    simp only [Nat.add_zero]
    exact (Finset.card_le_card fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact ⟨Nat.zero_le _, by simpa using ht.1⟩).trans
      (card_filter_interval_le (m + n - 2) 0 0)
  · rw [mem_gridPathToBoard]
    have hcard := mem_gridPaths.mp hs
    calc (Finset.univ.filter fun t : Fin (m + n - 2) ↦
          t.1 < (n - 1) + (m - 1) ∧ s t = true).card
        ≤ (Finset.univ.filter fun t : Fin (m + n - 2) ↦ s t = true).card :=
          Finset.card_le_card fun t ht ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ht.2
      _ = m - 1 := hcard

/-- Explicit column-height formula for `gridPathToBoard s` in column `j < m - 1`: if `p` is the
strictly increasing enumeration of the `m - 1` `true`-positions of `s ∈ gridPaths n m`, then
column `j` has height `1 + ((p j).1 - j.1)`. -/
theorem colHeight_gridPathToBoard_of_lt {n m : ℕ}
    {s : Fin (m + n - 2) → Bool} (hs : s ∈ gridPaths n m) (j : Fin (m - 1)) :
    (gridPathToBoard s).colHeight ⟨j.1, by omega⟩ =
      1 + ((((Finset.univ.filter fun t : Fin (m + n - 2) ↦ s t = true).orderEmbOfFin
        (mem_gridPaths.mp hs)) j).1 - j.1) := by
  set T := Finset.univ.filter fun t : Fin (m + n - 2) ↦ s t = true
  set p := T.orderEmbOfFin (mem_gridPaths.mp hs)
  have hp_mono : StrictMono (fun r : Fin (m - 1) ↦ (p r).1) :=
    fun r₁ r₂ hlt ↦ Fin.lt_def.mp (p.strictMono hlt)
  have hj_le : j.1 ≤ (p j).1 := strictMono_fin_val_le hp_mono j
  have hp_bound : 1 + ((p j).1 - j.1) ≤ n := by
    have htop := strictMono_fin_add_le hp_mono j (m - 2 - j.1) (by omega)
    have hlt : (p ⟨j.1 + (m - 2 - j.1), by omega⟩).1 < m + n - 2 := (p _).2
    have hj2 := j.2
    omega
  refine eq_of_forall_fin_lt_iff ((gridPathToBoard s).colHeight_le _) hp_bound fun i ↦ ?_
  rw [← FerrersBoard.mem_iff_lt_colHeight, mem_gridPathToBoard]
  have hcard : (Finset.univ.filter fun t : Fin (m + n - 2) ↦
      t.1 < i.1 + j.1 ∧ s t = true).card =
      (Finset.univ.filter fun r : Fin (m - 1) ↦ (p r).1 < i.1 + j.1).card := by
    symm
    refine Finset.card_bij (fun r _ ↦ p r) ?_ (fun _ _ _ _ h ↦ p.injective h) ?_
    · intro r hr
      have hmem : p r ∈ T := Finset.orderEmbOfFin_mem T (mem_gridPaths.mp hs) r
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2,
        (Finset.mem_filter.mp hmem).2⟩
    · intro t ht
      obtain ⟨hlt, hst⟩ := (Finset.mem_filter.mp ht).2
      have htT : t ∈ Finset.map p.toEmbedding Finset.univ := by
        rw [Finset.map_orderEmbOfFin_univ]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩
      obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp htT
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  rw [hcard, card_filter_lt_le_iff_of_strictMono hp_mono j (i.1 + j.1)]
  omega

/-- For `1 ≤ n`, `1 ≤ m`, and `s ∈ gridPaths n m`, the rightmost column of `gridPathToBoard s`
has full height `n`. -/
theorem colHeight_gridPathToBoard_last {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {s : Fin (m + n - 2) → Bool} (hs : s ∈ gridPaths n m) :
    (gridPathToBoard s).colHeight ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = n :=
  (mem_properFerrersBoards.mp (gridPathToBoard_mem_properFerrersBoards hn hm hs)).2.2.2 hm

/-- Left inverse: reconstructing a Ferrers board from `boardToGridPath B` recovers `B` for every
`B ∈ properFerrersBoards n m`. -/
theorem gridPathToBoard_boardToGridPath {n m : ℕ} {B : FerrersBoard n m}
    (hB : B ∈ properFerrersBoards n m) :
    gridPathToBoard (boardToGridPath B) = B := by
  obtain ⟨hn, hm, hpos, hlast⟩ := mem_properFerrersBoards.mp hB
  ext ⟨i, j⟩
  rw [FerrersBoard.mem_cells, FerrersBoard.mem_cells, mem_gridPathToBoard,
    FerrersBoard.mem_iff_lt_colHeight, card_true_lt_boardToGridPath hn B (i.1 + j.1)]
  by_cases hj : j.1 < m - 1
  · let j₀ : Fin (m - 1) := ⟨j.1, hj⟩
    have hmono : StrictMono (fun r : Fin (m - 1) ↦ (boardStepEmb hn B r).1) :=
      fun r₁ r₂ hlt ↦ Fin.lt_def.mp ((boardStepEmb hn B).strictMono hlt)
    rw [card_filter_lt_le_iff_of_strictMono hmono j₀ (i.1 + j.1)]
    have hval : (boardStepEmb hn B j₀).1 = j.1 + (B.colHeight j - 1) := rfl
    have hcj : 1 ≤ B.colHeight j := hpos j
    rw [hval]
    omega
  · have hjeq : j = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := Fin.ext (by simp; omega)
    subst hjeq
    rw [hlast hm]
    refine ⟨fun _ ↦ i.2, fun _ ↦ ?_⟩
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin (m - 1))

/-- Right inverse: taking the boundary path of `gridPathToBoard s` recovers `s` for every
`s ∈ gridPaths n m`. -/
theorem boardToGridPath_gridPathToBoard {n m : ℕ} {s : Fin (m + n - 2) → Bool}
    (hs : s ∈ gridPaths n m) :
    boardToGridPath (gridPathToBoard s) = s := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · by_cases hm2 : m ≤ 2
    · ext t
      exact Fin.elim0 (Fin.cast (by omega) t)
    · exfalso
      have hcard := mem_gridPaths.mp hs
      have hle : (Finset.univ.filter fun i : Fin (m + 0 - 2) ↦ s i = true).card ≤ m - 2 :=
        (Finset.card_filter_le _ _).trans_eq (Finset.card_fin _)
      omega
  · by_cases hm1 : m ≤ 1
    · have hm0 : m - 1 = 0 := by omega
      have hcard : (Finset.univ.filter fun i : Fin (m + n - 2) ↦ s i = true).card = 0 := by
        rw [mem_gridPaths.mp hs, hm0]
      ext t
      have hsf : s t = false := by
        by_contra hst
        have hmem : t ∈ Finset.univ.filter (fun i : Fin (m + n - 2) ↦ s i = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ t, Bool.eq_true_of_not_eq_false hst⟩
        exact absurd (Finset.card_eq_zero.mp hcard) (Finset.Nonempty.ne_empty ⟨t, hmem⟩)
      have hbf : boardToGridPath (gridPathToBoard s) t = false := by
        rw [Bool.eq_false_iff, ne_eq, boardToGridPath_eq_true_iff]
        rintro ⟨j, _⟩
        omega
      rw [hbf, hsf]
    · set T := Finset.univ.filter fun t : Fin (m + n - 2) ↦ s t = true
      set p := T.orderEmbOfFin (mem_gridPaths.mp hs)
      ext t
      cases hst : s t
      · rw [Bool.eq_false_iff, ne_eq, boardToGridPath_eq_true_iff]
        rintro ⟨j, hj⟩
        have hc : (gridPathToBoard s).colHeight ⟨j.1, by omega⟩ = 1 + ((p j).1 - j.1) :=
          colHeight_gridPathToBoard_of_lt hs j
        have hj_le : j.1 ≤ (p j).1 :=
          strictMono_fin_val_le (fun r₁ r₂ hlt ↦ Fin.lt_def.mp (p.strictMono hlt)) j
        have hpj : (p j).1 = t.1 := by omega
        have hp_eq : p j = t := Fin.ext hpj
        have hmem : t ∈ T := hp_eq ▸ Finset.orderEmbOfFin_mem T (mem_gridPaths.mp hs) j
        have htrue : s t = true := (Finset.mem_filter.mp hmem).2
        rw [hst] at htrue
        cases htrue
      · rw [boardToGridPath_eq_true_iff]
        have htT : t ∈ Finset.map p.toEmbedding Finset.univ := by
          rw [Finset.map_orderEmbOfFin_univ]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ t, hst⟩
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp htT
        refine ⟨j, ?_⟩
        have hc : (gridPathToBoard s).colHeight ⟨j.1, by omega⟩ = 1 + ((p j).1 - j.1) :=
          colHeight_gridPathToBoard_of_lt hs j
        have hj_le : j.1 ≤ (p j).1 :=
          strictMono_fin_val_le (fun r₁ r₂ hlt ↦ Fin.lt_def.mp (p.strictMono hlt)) j
        change j.1 + ((gridPathToBoard s).colHeight ⟨j.1, by omega⟩ - 1) = (p j).1
        omega

/-- Explicit equivalence between proper `n × m` Ferrers boards and grid paths in
`gridPaths n m` for `1 ≤ n` and `1 ≤ m`. -/
noncomputable def properFerrersBoardsEquivGridPaths {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    properFerrersBoards n m ≃ gridPaths n m where
  toFun B := ⟨boardToGridPath B.1, boardToGridPath_mem_gridPaths B.2⟩
  invFun s := ⟨gridPathToBoard s.1, gridPathToBoard_mem_properFerrersBoards hn hm s.2⟩
  left_inv B := Subtype.ext (gridPathToBoard_boardToGridPath B.2)
  right_inv s := Subtype.ext (boardToGridPath_gridPathToBoard s.2)

@[simp]
theorem properFerrersBoardsEquivGridPaths_apply_coe {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (B : properFerrersBoards n m) :
    (properFerrersBoardsEquivGridPaths hn hm B).1 = boardToGridPath B.1 := by rfl

@[simp]
theorem properFerrersBoardsEquivGridPaths_symm_apply_coe {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : gridPaths n m) :
    ((properFerrersBoardsEquivGridPaths hn hm).symm s).1 = gridPathToBoard s.1 := by rfl

/-- For `1 ≤ n` and `1 ≤ m`, the number of proper `n × m` Ferrers boards is
`(m + n - 2).choose (n - 1)`. -/
theorem card_properFerrersBoards {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (properFerrersBoards n m).card = (m + n - 2).choose (n - 1) := by
  rw [← Fintype.card_coe, Fintype.card_congr (properFerrersBoardsEquivGridPaths hn hm),
    Fintype.card_coe, card_gridPaths hn hm]

end Bijection

end Papers.arxiv_2209_05114
