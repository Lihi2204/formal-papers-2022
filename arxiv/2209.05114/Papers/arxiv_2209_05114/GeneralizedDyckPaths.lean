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

public import PaperLib.Probability.RandomWalk.ReflectionPrinciple.Ballot
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2209_05114.GridPaths

/-!
# Generalized Dyck Paths and Ballot/Catalan Enumeration

This module formalizes generalized Dyck paths, their subdiagonal column-height characterization for
Ferrers boards, their bijection with strict ballot words, and their closed ballot and Catalan counts
from Gruica and Ravagnani's study on the rook theory of the Etzion–Silberstein conjecture. All
results are proved under standard Lean axioms:

1. **Generalized Dyck paths and subdiagonal column-height bound (`IsGeneralizedDyckPath`,
   `generalizedDyckPaths`, `boardToGridPath_mem_generalizedDyckPaths_iff`)**:
   - Prefix dominance `#D ≤ #R` on every nonempty prefix of a Boolean step word, and equivalence
     under `boardToGridPath` with the subdiagonal column-height bound
     `∀ j : Fin m, B.colHeight j ≤ j.1 + 1` for `1 ≤ n ≤ m`.
2. **Ballot bijection and Catalan specialization
   (`generalizedDyckPathsEquivStrictBallotWords`, `card_generalizedDyckPaths`,
   `card_generalizedDyckPaths_diag_eq_catalan`)**:
   - Explicit bijection with `TauCeti.Probability.strictBallotWords m (n - 1)` via prepending an
     initial `true` step, closed count `(m + 1 - n) * (m + n - 2).choose (n - 1) / m`, diagonal
     Catalan count `catalan (n - 1)` when `m = n`, and verification on the concrete `4 × 6`
     benchmark `RRDRDRRD` (`[1, 1, 2, 3, 3, 4]`).

## Main declarations

- `Papers.«arxiv-2209.05114».IsGeneralizedDyckPath`,
  `Papers.«arxiv-2209.05114».generalizedDyckPaths`,
  `Papers.«arxiv-2209.05114».boardToGridPath_mem_generalizedDyckPaths_iff`,
  `Papers.«arxiv-2209.05114».generalizedDyckPathsEquivStrictBallotWords`.
- `Papers.«arxiv-2209.05114».mul_card_generalizedDyckPaths`,
  `Papers.«arxiv-2209.05114».dvd_mul_choose_generalizedDyckPaths`,
  `Papers.«arxiv-2209.05114».card_generalizedDyckPaths`,
  `Papers.«arxiv-2209.05114».card_generalizedDyckPaths_diag_eq_catalan`,
  `Papers.«arxiv-2209.05114».card_properFerrersBoards_filter_colHeight_le`,
  `Papers.«arxiv-2209.05114».card_properFerrersBoards_filter_colHeight_le_diag`.
- `Papers.«arxiv-2209.05114».exampleDyckPath`, `Papers.«arxiv-2209.05114».exampleDyckBoard`,
  `Papers.«arxiv-2209.05114».exampleDyckPath_mem_generalizedDyckPaths`,
  `Papers.«arxiv-2209.05114».exampleDyckBoard_mem_properFerrersBoards`,
  `Papers.«arxiv-2209.05114».boardToGridPath_exampleDyckBoard`,
  `Papers.«arxiv-2209.05114».gridPathToBoard_exampleDyckPath`.

## Source correspondence

Corresponds to `main.tex` (`\label{sec:5}`):

- `\label{ex:dyck}` (`main.tex:1469–1513`): `exampleDyckPath`, `exampleDyckBoard`,
  `exampleDyckPath_mem_generalizedDyckPaths`, `exampleDyckBoard_mem_properFerrersBoards`,
  `boardToGridPath_exampleDyckBoard`, `gridPathToBoard_exampleDyckPath`.
- Generalized Dyck path definition (`main.tex:1535–1541`) and column-height bridge
  (`main.tex:1553`): `IsGeneralizedDyckPath`, `generalizedDyckPaths`,
  `boardToGridPath_mem_generalizedDyckPaths_iff`.
- `\label{thm:countmds2}` (`main.tex:1555–1563`): `generalizedDyckPathsEquivStrictBallotWords`,
  `mul_card_generalizedDyckPaths`, `dvd_mul_choose_generalizedDyckPaths`,
  `card_generalizedDyckPaths`, `card_generalizedDyckPaths_diag_eq_catalan`,
  `card_properFerrersBoards_filter_colHeight_le`,
  `card_properFerrersBoards_filter_colHeight_le_diag`.
-/

public section

namespace Papers.arxiv_2209_05114

open Combinatorics

/-! ### Generalized Dyck paths, column-height bound, and ballot/Catalan enumeration -/

section GeneralizedDyckPaths

/-- A Boolean step word `s : Fin L → Bool` is a **generalized Dyck path** if in every nonempty
prefix of length `1 ≤ ℓ ≤ L`, the number of down (`false`) steps does not exceed the number of
right (`true`) steps. -/
def IsGeneralizedDyckPath {L : ℕ} (s : Fin L → Bool) : Prop :=
  ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L →
    (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false).card ≤
      (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true).card

/-- Definitional unfolding of `IsGeneralizedDyckPath`. -/
theorem isGeneralizedDyckPath_def {L : ℕ} (s : Fin L → Bool) :
    IsGeneralizedDyckPath s ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L →
        (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false).card ≤
          (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true).card := by rfl

@[simp, grind =]
theorem isGeneralizedDyckPath_iff {L : ℕ} {s : Fin L → Bool} :
    IsGeneralizedDyckPath s ↔
      ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ L →
        (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false).card ≤
          (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true).card := by rfl

/-- Computable decidability of `IsGeneralizedDyckPath` via bounded `Fin L` prefixes. -/
instance instDecidableIsGeneralizedDyckPath {L : ℕ} (s : Fin L → Bool) :
    Decidable (IsGeneralizedDyckPath s) :=
  decidable_of_iff
    (∀ k : Fin L,
      (Finset.univ.filter fun i : Fin L ↦ i.1 < k.1 + 1 ∧ s i = false).card ≤
        (Finset.univ.filter fun i : Fin L ↦ i.1 < k.1 + 1 ∧ s i = true).card)
    (by
      rw [isGeneralizedDyckPath_iff]
      exact ⟨fun h ℓ h1 hL ↦ by simpa [Nat.sub_add_cancel h1] using h ⟨ℓ - 1, by omega⟩,
        fun h k ↦ h (k.1 + 1) (Nat.succ_pos k.1) (Nat.succ_le_of_lt k.2)⟩)

/-- The finite set of generalized Dyck paths in `gridPaths n m`. -/
def generalizedDyckPaths (n m : ℕ) : Finset (Fin (m + n - 2) → Bool) :=
  (gridPaths n m).filter IsGeneralizedDyckPath

/-- Definitional unfolding of `generalizedDyckPaths`. -/
theorem generalizedDyckPaths_def (n m : ℕ) :
    generalizedDyckPaths n m = (gridPaths n m).filter IsGeneralizedDyckPath := by rfl

@[simp, grind =]
theorem mem_generalizedDyckPaths {n m : ℕ} {s : Fin (m + n - 2) → Bool} :
    s ∈ generalizedDyckPaths n m ↔ s ∈ gridPaths n m ∧ IsGeneralizedDyckPath s := by
  simp [generalizedDyckPaths_def]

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

private theorem card_prefix_true_add_false {L ℓ : ℕ} (hℓ : ℓ ≤ L) (s : Fin L → Bool) :
    (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true).card +
      (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false).card = ℓ := by
  let P : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ
  have htrue : (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true) =
      P.filter fun i ↦ s i = true := by
    ext i; simp [P]
  have hfalse : (Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false) =
      P.filter fun i ↦ ¬ s i = true := by
    ext i; cases s i <;> simp [P]
  rw [htrue, hfalse, Finset.card_filter_add_card_filter_not]
  exact card_filter_lt_fin_eq hℓ

/-- Column-height characterization of generalized Dyck paths: for `1 ≤ n` and `n ≤ m`, the
boundary path `boardToGridPath B` of `B : FerrersBoard n m` is a generalized Dyck path if and only
if `B.colHeight j ≤ j.1 + 1` for every column `j : Fin m`. -/
theorem boardToGridPath_mem_generalizedDyckPaths_iff {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    {B : FerrersBoard n m} :
    boardToGridPath B ∈ generalizedDyckPaths n m ↔ ∀ j : Fin m, B.colHeight j ≤ j.1 + 1 := by
  rw [mem_generalizedDyckPaths]
  have hgrid : boardToGridPath B ∈ gridPaths n m := boardToGridPath_mem_gridPaths_of_one_le hn B
  rw [and_iff_right hgrid, isGeneralizedDyckPath_iff]
  have hmono : StrictMono (fun r : Fin (m - 1) ↦ (boardStepEmb hn B r).1) :=
    fun r₁ r₂ hlt ↦ Fin.lt_def.mp ((boardStepEmb hn B).strictMono hlt)
  constructor
  · intro hdyck j
    by_cases hj : j.1 < m - 1
    · by_contra hgt
      let j₀ : Fin (m - 1) := ⟨j.1, hj⟩
      set ℓ := (boardStepEmb hn B j₀).1
      have hℓ_def : ℓ = j.1 + (B.colHeight j - 1) := rfl
      have h1 : 1 ≤ ℓ := by omega
      have hL : ℓ ≤ m + n - 2 := (boardStepEmb hn B j₀).2.le
      have hle := hdyck ℓ h1 hL
      have hsum := card_prefix_true_add_false hL (boardToGridPath B)
      have hR : (Finset.univ.filter fun i : Fin (m + n - 2) ↦
          i.1 < ℓ ∧ boardToGridPath B i = true).card = j.1 := by
        rw [card_true_lt_boardToGridPath hn B ℓ]
        have heq : (Finset.univ.filter fun r : Fin (m - 1) ↦ (boardStepEmb hn B r).1 < ℓ) =
            Finset.univ.filter fun r : Fin (m - 1) ↦ r.1 < j₀.1 := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ Fin.lt_def.mp (hmono.lt_iff_lt.mp h),
            fun h ↦ hmono (Fin.lt_def.mpr h)⟩
        rw [heq, card_filter_lt_fin_eq j₀.2.le]
      rw [hR] at hle hsum
      omega
    · have hc : B.colHeight j ≤ n := B.colHeight_le j
      have hj_lt := j.2
      omega
  · intro hcol ℓ h1 hL
    have hsum := card_prefix_true_add_false hL (boardToGridPath B)
    set R := (Finset.univ.filter fun i : Fin (m + n - 2) ↦
      i.1 < ℓ ∧ boardToGridPath B i = true).card
    have hR_eq : R = (Finset.univ.filter fun r : Fin (m - 1) ↦
        (boardStepEmb hn B r).1 < ℓ).card :=
      card_true_lt_boardToGridPath hn B ℓ
    suffices h2R : ℓ ≤ 2 * R by omega
    by_cases hRlt : R < m - 1
    · let j₀ : Fin (m - 1) := ⟨R, hRlt⟩
      have hle_f : ℓ ≤ (boardStepEmb hn B j₀).1 := by
        apply (card_filter_lt_le_iff_of_strictMono hmono j₀ ℓ).mp
        rw [← hR_eq]
      have hval : (boardStepEmb hn B j₀).1 = R + (B.colHeight ⟨R, by omega⟩ - 1) := rfl
      have hcj : B.colHeight ⟨R, by omega⟩ ≤ R + 1 := hcol ⟨R, by omega⟩
      omega
    · have hRge : m - 1 ≤ R := Nat.le_of_not_lt hRlt
      omega

private theorem binaryWalkPos_finCons_true_succ {L : ℕ} (s : Fin L → Bool) (ℓ : ℕ) :
    TauCeti.Probability.binaryWalkPos 0 (Fin.cons (α := fun _ ↦ Bool) true s) (ℓ + 1) =
      1 + ((Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true).card : ℤ) -
        ((Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false).card : ℤ) := by
  rw [TauCeti.Probability.binaryWalkPos_def, zero_add]
  have hsplit : (Finset.univ.filter fun j : Fin (L + 1) ↦ j.1 < ℓ + 1) =
      insert 0 ((Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ).map
        ⟨Fin.succ, Fin.succ_injective L⟩) := by
    ext j; exact Fin.cases (by simp) (fun _ ↦ by simp) j
  rw [hsplit, Finset.sum_insert (by simp), Fin.cons_zero, TauCeti.Probability.binaryStep_true,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, Fin.cons_succ]
  let P : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ
  rw [← Finset.sum_filter_add_sum_filter_not P (fun i : Fin L ↦ s i = true)]
  have ht : ∑ i ∈ P.filter (fun i ↦ s i = true), TauCeti.Probability.binaryStep (s i) =
      ((Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true).card : ℤ) := by
    have heq : P.filter (fun i ↦ s i = true) =
        Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = true := by ext i; simp [P]
    rw [heq, Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2.2, TauCeti.Probability.binaryStep_true]]
    simp
  have hf : ∑ i ∈ P.filter (fun i ↦ ¬ s i = true), TauCeti.Probability.binaryStep (s i) =
      -((Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false).card : ℤ) := by
    have heq : P.filter (fun i ↦ ¬ s i = true) =
        Finset.univ.filter fun i : Fin L ↦ i.1 < ℓ ∧ s i = false := by
      ext i; cases s i <;> simp [P]
    rw [heq, Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2.2, TauCeti.Probability.binaryStep_false]]
    simp
  rw [ht, hf]; ring

private theorem card_true_finCons_true {L : ℕ} (s : Fin L → Bool) :
    (Finset.univ.filter fun j : Fin (L + 1) ↦
      Fin.cons (α := fun _ ↦ Bool) true s j = true).card =
      1 + (Finset.univ.filter fun i : Fin L ↦ s i = true).card := by
  have hsplit : (Finset.univ.filter fun j : Fin (L + 1) ↦
      Fin.cons (α := fun _ ↦ Bool) true s j = true) =
      insert 0 ((Finset.univ.filter fun i : Fin L ↦ s i = true).map
        ⟨Fin.succ, Fin.succ_injective L⟩) := by
    ext j; exact Fin.cases (by simp) (fun _ ↦ by simp) j
  rw [hsplit, Finset.card_insert_of_notMem (by simp), Finset.card_map, add_comm]

private theorem card_true_arrowCongr_finCongr {a b : ℕ} (h : a = b) (w : Fin a → Bool) :
    (Finset.univ.filter fun j : Fin b ↦
      Equiv.arrowCongr (finCongr h) (Equiv.refl Bool) w j = true).card =
      (Finset.univ.filter fun j : Fin a ↦ w j = true).card := by subst h; rfl

private theorem cons_true_tail_of_mem_strictBallotWords {n m : ℕ}
    (hL : (m + n - 2) + 1 = m + (n - 1))
    {ε : Fin (m + (n - 1)) → Bool} (hε : ε ∈ TauCeti.Probability.strictBallotWords m (n - 1)) :
    Fin.cons (α := fun _ ↦ Bool) true
      (Fin.tail ((Equiv.arrowCongr (finCongr hL) (Equiv.refl Bool)).symm ε)) =
      (Equiv.arrowCongr (finCongr hL) (Equiv.refl Bool)).symm ε := by
  let e := Equiv.arrowCongr (finCongr hL) (Equiv.refl Bool)
  obtain ⟨_, hpos⟩ := TauCeti.Probability.mem_strictBallotWords.mp hε
  have hb0 : e.symm ε 0 = true := by
    have hc := TauCeti.Probability.binaryWalkPos_congr_fin hL 0 (e.symm ε) 1
    rw [e.apply_symm_apply] at hc
    have h1 : 0 < TauCeti.Probability.binaryWalkPos 0 (e.symm ε) 1 :=
      hc ▸ hpos 1 le_rfl (by omega)
    rw [TauCeti.Probability.binaryWalkPos_succ_of_lt 0 (e.symm ε) (Nat.zero_lt_succ _),
      TauCeti.Probability.binaryWalkPos_zero, zero_add] at h1
    cases h : e.symm ε 0 <;> simp_all
  have h := Fin.cons_self_tail (e.symm ε)
  rwa [hb0] at h

/-- Explicit equivalence between `generalizedDyckPaths n m` and
`TauCeti.Probability.strictBallotWords m (n - 1)` for `1 ≤ n` and `1 ≤ m`, obtained by prepending
an initial `true` step. -/
def generalizedDyckPathsEquivStrictBallotWords {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    generalizedDyckPaths n m ≃ TauCeti.Probability.strictBallotWords m (n - 1) where
  toFun s :=
    ⟨Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
        (Fin.cons (α := fun _ ↦ Bool) true s.1), by
      have hL : (m + n - 2) + 1 = m + (n - 1) := by omega
      obtain ⟨hgrid, hdyck⟩ := mem_generalizedDyckPaths.mp s.2
      rw [TauCeti.Probability.mem_strictBallotWords, card_true_arrowCongr_finCongr hL,
        card_true_finCons_true, mem_gridPaths.mp hgrid]
      refine ⟨by omega, fun k hk1 hku ↦ ?_⟩
      rw [TauCeti.Probability.binaryWalkPos_congr_fin hL]
      obtain ⟨ℓ, rfl⟩ : ∃ ℓ, k = ℓ + 1 := ⟨k - 1, by omega⟩
      have hℓL : ℓ ≤ m + n - 2 := by omega
      rw [binaryWalkPos_finCons_true_succ s.1 ℓ]
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
      · simp
      · have hd := isGeneralizedDyckPath_iff.mp hdyck ℓ hℓpos hℓL
        omega⟩
  invFun ε :=
    ⟨Fin.tail ((Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)).symm ε.1), by
      have hL : (m + n - 2) + 1 = m + (n - 1) := by omega
      let w := (Equiv.arrowCongr (finCongr hL) (Equiv.refl Bool)).symm ε.1
      obtain ⟨hcnt, hpos⟩ := TauCeti.Probability.mem_strictBallotWords.mp ε.2
      have hcons : Fin.cons (α := fun _ ↦ Bool) true (Fin.tail w) = w :=
        cons_true_tail_of_mem_strictBallotWords hL ε.2
      change Fin.tail w ∈ generalizedDyckPaths n m
      rw [mem_generalizedDyckPaths, mem_gridPaths, isGeneralizedDyckPath_iff]
      refine ⟨?_, fun ℓ _ hℓL ↦ ?_⟩
      · have hc := card_true_finCons_true (Fin.tail w)
        have he := card_true_arrowCongr_finCongr hL w
        rw [Equiv.apply_symm_apply] at he
        rw [hcons, ← he, hcnt] at hc
        omega
      · have hstep := binaryWalkPos_finCons_true_succ (Fin.tail w) ℓ
        have hc := TauCeti.Probability.binaryWalkPos_congr_fin hL 0 w (ℓ + 1)
        rw [Equiv.apply_symm_apply] at hc
        have hp : 0 < TauCeti.Probability.binaryWalkPos 0
            (Fin.cons (α := fun _ ↦ Bool) true (Fin.tail w)) (ℓ + 1) := by
          rw [hcons, ← hc]
          exact hpos (ℓ + 1) (by omega) (by omega)
        rw [hstep] at hp
        omega⟩
  left_inv s := Subtype.ext <| by
    dsimp only
    rw [Equiv.symm_apply_apply, Fin.tail_cons]
  right_inv ε := Subtype.ext <| by
    dsimp only
    have hL : (m + n - 2) + 1 = m + (n - 1) := by omega
    rw [cons_true_tail_of_mem_strictBallotWords hL ε.2, Equiv.apply_symm_apply]

@[simp]
theorem generalizedDyckPathsEquivStrictBallotWords_apply_coe {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (s : generalizedDyckPaths n m) :
    (generalizedDyckPathsEquivStrictBallotWords hn hm s).1 =
      Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)
        (Fin.cons (α := fun _ ↦ Bool) true s.1) := by rfl

@[simp]
theorem generalizedDyckPathsEquivStrictBallotWords_symm_apply_coe {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (ε : TauCeti.Probability.strictBallotWords m (n - 1)) :
    ((generalizedDyckPathsEquivStrictBallotWords hn hm).symm ε).1 =
      Fin.tail ((Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool)).symm ε.1) := by rfl

/-- Multiplicative ballot enumeration of `generalizedDyckPaths n m`: for `1 ≤ n` and `n ≤ m`,
`m * (generalizedDyckPaths n m).card = (m + 1 - n) * (m + n - 2).choose (n - 1)`. -/
theorem mul_card_generalizedDyckPaths {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    m * (generalizedDyckPaths n m).card = (m + 1 - n) * (m + n - 2).choose (n - 1) := by
  have hm : 1 ≤ m := hn.trans hnm
  have hcard : (generalizedDyckPaths n m).card =
      (TauCeti.Probability.strictBallotWords m (n - 1)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (generalizedDyckPathsEquivStrictBallotWords hn hm)
  rw [hcard]
  have hdu : n - 1 < m := by omega
  have hballot := TauCeti.Probability.mul_card_strictBallotWords hdu
  have habs := Nat.add_one_mul_choose_eq (m + n - 2) (m - 1)
  have h1 : m + n - 2 + 1 = m + (n - 1) := by omega
  have h2 : m - 1 + 1 = m := by omega
  rw [h1, h2] at habs
  have hsym : (m + n - 2).choose (m - 1) = (m + n - 2).choose (n - 1) := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ m + n - 2)]
    congr 1
    omega
  have hsub : m - (n - 1) = m + 1 - n := by omega
  have hpos : 0 < m + (n - 1) := by omega
  apply Nat.mul_left_cancel hpos
  calc (m + (n - 1)) * (m * (TauCeti.Probability.strictBallotWords m (n - 1)).card)
      = m * ((m + (n - 1)) * (TauCeti.Probability.strictBallotWords m (n - 1)).card) := by ring
    _ = m * ((m - (n - 1)) * (m + (n - 1)).choose m) := by rw [hballot]
    _ = (m + 1 - n) * ((m + (n - 1)).choose m * m) := by rw [hsub]; ring
    _ = (m + 1 - n) * ((m + (n - 1)) * (m + n - 2).choose (m - 1)) := by rw [← habs]
    _ = (m + (n - 1)) * ((m + 1 - n) * (m + n - 2).choose (n - 1)) := by rw [hsym]; ring

/-- Divisibility of `(m + 1 - n) * (m + n - 2).choose (n - 1)` by `m` for `1 ≤ n` and `n ≤ m`. -/
theorem dvd_mul_choose_generalizedDyckPaths {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    m ∣ (m + 1 - n) * (m + n - 2).choose (n - 1) :=
  ⟨(generalizedDyckPaths n m).card, (mul_card_generalizedDyckPaths hn hnm).symm⟩

/-- Exact cardinality of `generalizedDyckPaths n m` for `1 ≤ n` and `n ≤ m`:
`(m + 1 - n) * (m + n - 2).choose (n - 1) / m`. -/
theorem card_generalizedDyckPaths {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    (generalizedDyckPaths n m).card = (m + 1 - n) * (m + n - 2).choose (n - 1) / m := by
  have hm : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (hn.trans hnm)
  rw [← mul_card_generalizedDyckPaths hn hnm, Nat.mul_div_right _ hm]

/-- On the square diagonal `m = n` with `1 ≤ n`, the number of generalized Dyck paths in
`gridPaths n n` equals the `(n - 1)`-th Catalan number `catalan (n - 1)`. -/
theorem card_generalizedDyckPaths_diag_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    (generalizedDyckPaths n n).card = catalan (n - 1) := by
  rw [card_generalizedDyckPaths hn le_rfl]
  have h1 : n + 1 - n = 1 := by omega
  have h2 : n + n - 2 = 2 * (n - 1) := by omega
  have h3 : n = (n - 1) + 1 := by omega
  rw [h1, one_mul, h2, ← Nat.centralBinom_eq_two_mul_choose]
  conv_lhs => rhs; rw [h3]
  exact (catalan_eq_centralBinom_div (n - 1)).symm

/-- For `1 ≤ n` and `n ≤ m`, the number of proper `n × m` Ferrers boards `B` satisfying
`∀ j : Fin m, B.colHeight j ≤ j.1 + 1` is `(m + 1 - n) * (m + n - 2).choose (n - 1) / m`. -/
theorem card_properFerrersBoards_filter_colHeight_le {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ((properFerrersBoards n m).filter fun B ↦ ∀ j : Fin m, B.colHeight j ≤ j.1 + 1).card =
      (m + 1 - n) * (m + n - 2).choose (n - 1) / m := by
  have hm : 1 ≤ m := hn.trans hnm
  rw [← card_generalizedDyckPaths hn hnm]
  refine Finset.card_nbij' boardToGridPath gridPathToBoard ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨_, hcol⟩ := Finset.mem_filter.mp hB
    exact (boardToGridPath_mem_generalizedDyckPaths_iff hn hnm).mpr hcol
  · intro s hs
    obtain ⟨hgrid, _⟩ := mem_generalizedDyckPaths.mp hs
    have hB : gridPathToBoard s ∈ properFerrersBoards n m :=
      gridPathToBoard_mem_properFerrersBoards hn hm hgrid
    have hpath : boardToGridPath (gridPathToBoard s) = s :=
      boardToGridPath_gridPathToBoard hgrid
    refine Finset.mem_filter.mpr ⟨hB, ?_⟩
    exact (boardToGridPath_mem_generalizedDyckPaths_iff hn hnm).mp (hpath.symm ▸ hs)
  · intro B hB
    exact gridPathToBoard_boardToGridPath (Finset.mem_filter.mp hB).1
  · intro s hs
    exact boardToGridPath_gridPathToBoard (mem_generalizedDyckPaths.mp hs).1

/-- For `1 ≤ n`, the number of proper `n × n` Ferrers boards `B` satisfying
`∀ j : Fin n, B.colHeight j ≤ j.1 + 1` equals `catalan (n - 1)`. -/
theorem card_properFerrersBoards_filter_colHeight_le_diag {n : ℕ} (hn : 1 ≤ n) :
    ((properFerrersBoards n n).filter fun B ↦ ∀ j : Fin n, B.colHeight j ≤ j.1 + 1).card =
      catalan (n - 1) := by
  rw [card_properFerrersBoards_filter_colHeight_le hn le_rfl,
    ← card_generalizedDyckPaths hn le_rfl, card_generalizedDyckPaths_diag_eq_catalan hn]

end GeneralizedDyckPaths

/-! ### Concrete `4 × 6` benchmark (`RRDRDRRD` and `[1, 1, 2, 3, 3, 4]`) -/

section ConcreteExample

/-- The benchmark path `RRDRDRRD` in `gridPaths 4 6` (`true` = `R`, `false` = `D`). -/
def exampleDyckPath : Fin 8 → Bool :=
  ![true, true, false, true, false, true, true, false]

/-- Definitional unfolding of `exampleDyckPath`. -/
theorem exampleDyckPath_def :
    exampleDyckPath = ![true, true, false, true, false, true, true, false] := by rfl

/-- The corresponding `4 × 6` top-right-aligned Ferrers board with column heights
`[1, 1, 2, 3, 3, 4]`. -/
def exampleDyckBoard : FerrersBoard 4 6 :=
  FerrersBoard.ofColHeights ![1, 1, 2, 3, 3, 4] (by decide) (by decide)

/-- Definitional unfolding of `exampleDyckBoard`. -/
theorem exampleDyckBoard_def :
    exampleDyckBoard = FerrersBoard.ofColHeights ![1, 1, 2, 3, 3, 4] (by decide) (by decide) := by
  rfl

/-- The path `RRDRDRRD` belongs to `generalizedDyckPaths 4 6`. -/
theorem exampleDyckPath_mem_generalizedDyckPaths :
    exampleDyckPath ∈ generalizedDyckPaths 4 6 := by
  rw [mem_generalizedDyckPaths, mem_gridPaths, exampleDyckPath_def]
  decide

/-- The `4 × 6` Ferrers board `[1, 1, 2, 3, 3, 4]` belongs to `properFerrersBoards 4 6`. -/
theorem exampleDyckBoard_mem_properFerrersBoards :
    exampleDyckBoard ∈ properFerrersBoards 4 6 := by
  rw [mem_properFerrersBoards]
  refine ⟨by omega, by omega, fun j ↦ ?_, fun _ ↦ ?_⟩
  · rw [exampleDyckBoard_def, FerrersBoard.colHeight_ofColHeights]
    fin_cases j <;> decide
  · rw [exampleDyckBoard_def, FerrersBoard.colHeight_ofColHeights]
    rfl

/-- Under `boardToGridPath`, the `4 × 6` Ferrers board `[1, 1, 2, 3, 3, 4]` maps to `RRDRDRRD`. -/
theorem boardToGridPath_exampleDyckBoard :
    boardToGridPath exampleDyckBoard = exampleDyckPath := by
  ext t
  simp only [boardToGridPath_apply, exampleDyckBoard_def, exampleDyckPath_def,
    FerrersBoard.colHeight_ofColHeights]
  fin_cases t <;> decide

/-- Under `gridPathToBoard`, the path `RRDRDRRD` maps to the `4 × 6` Ferrers board
`[1, 1, 2, 3, 3, 4]`. -/
theorem gridPathToBoard_exampleDyckPath :
    gridPathToBoard exampleDyckPath = exampleDyckBoard := by
  rw [← boardToGridPath_exampleDyckBoard,
    gridPathToBoard_boardToGridPath exampleDyckBoard_mem_properFerrersBoards]

end ConcreteExample

end Papers.arxiv_2209_05114
