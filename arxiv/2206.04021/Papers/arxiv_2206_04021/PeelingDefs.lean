module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Arithmetic functions
   and fixed points of powers of permutations", arXiv:2206.04021,
   https://arxiv.org/abs/2206.04021, DOI: https://doi.org/10.1007/s00013-023-01855-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.Perm.CycleCount.FixedPoint

/-!
# Fixed-Point Peeling Algorithm Definitions

This module extracts and formalizes the inductive peeling algorithm from Section 3 of Melvyn B.
Nathanson, *Arithmetic functions and fixed points of powers of permutations*
(`arXiv:2206.04021`, `main.tex`), proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2206_04021.algoActive`, `Papers.arxiv_2206_04021.algoActive_def`,
  `Papers.arxiv_2206_04021.algoActive_iff`, `Papers.arxiv_2206_04021.algoActive.nonneg`,
  `Papers.arxiv_2206_04021.algoActive.exists_pos`: predicate characterizing active steps of the
  peeling algorithm.
- `Papers.arxiv_2206_04021.algoEll`, `Papers.arxiv_2206_04021.algoEll_spec`,
  `Papers.arxiv_2206_04021.algoEll_minimal`, `Papers.arxiv_2206_04021.algoEll_le_of_pos`,
  `Papers.arxiv_2206_04021.algoEll_eq_iff`: least positive index `ℓ` with `0 < g ℓ`.
- `Papers.arxiv_2206_04021.algoPeelReady`, `Papers.arxiv_2206_04021.algoPeelReady_def`,
  `Papers.arxiv_2206_04021.algoPeelReady_iff`, `Papers.arxiv_2206_04021.algoPeelReady.active`,
  `Papers.arxiv_2206_04021.algoPeelReady.dvd`,
  `Papers.arxiv_2206_04021.algoPeelReady.sub_nonneg`: predicate characterizing branch (3bii) of
  the peeling step.
- `Papers.arxiv_2206_04021.algoMult`, `Papers.arxiv_2206_04021.algoMult_mul_algoEll_eq`:
  cycle multiplicity peeled at an active peel-ready step.
- `Papers.arxiv_2206_04021.algoStep`, `Papers.arxiv_2206_04021.algoStep_def`,
  `Papers.arxiv_2206_04021.algoStep_of_exists_neg`,
  `Papers.arxiv_2206_04021.algoStep_of_eq_zero`, `Papers.arxiv_2206_04021.algoStep_zero`,
  `Papers.arxiv_2206_04021.algoStep_neg_one`, `Papers.arxiv_2206_04021.algoStep_of_not_dvd`,
  `Papers.arxiv_2206_04021.algoStep_of_exists_sub_neg`,
  `Papers.arxiv_2206_04021.algoStep_of_algoPeelReady`,
  `Papers.arxiv_2206_04021.algoStep_of_algoPeelReady_eq_sub_algoMult`,
  `Papers.arxiv_2206_04021.algoStep_peel_le_eq_zero`,
  `Papers.arxiv_2206_04021.algoStep_peel_nonneg`: one step of the peeling algorithm and its
  branch characterizations.
- `Papers.arxiv_2206_04021.algoSeq`, `Papers.arxiv_2206_04021.algoSeq_def`,
  `Papers.arxiv_2206_04021.algoSeq_one`, `Papers.arxiv_2206_04021.algoSeq_add_one`,
  `Papers.arxiv_2206_04021.algoSeq_neg_one_absorb`,
  `Papers.arxiv_2206_04021.algoSeq_zero_absorb`,
  `Papers.arxiv_2206_04021.algoSeq_eq_neg_one_of_exists_neg`: iterated peeling sequence.

## Source correspondence

- `main.tex` (Section 3, lines 706–756):
  `Papers.arxiv_2206_04021.algoActive`, `Papers.arxiv_2206_04021.algoEll`,
  `Papers.arxiv_2206_04021.algoPeelReady`, `Papers.arxiv_2206_04021.algoMult`,
  `Papers.arxiv_2206_04021.algoStep`, `Papers.arxiv_2206_04021.algoSeq`.

## Formalization Notes

- In `main.tex` (Section 3, line 729), the divisibility branch
  $f_j(\ell_j) \equiv 0 \pmod{\ell_j}$ writes $f(\ell_j) = q_j \ell_j$ as a typographical slip for
  $f_j(\ell_j) = q_j \ell_j$; `Papers.arxiv_2206_04021.algoMult` uses the current-step function
  `g`.
- Elsewhere in the formalization scope of this module: None.
-/

public section

namespace Papers.arxiv_2206_04021

open Equiv Equiv.Perm

section PeelingAlgorithm

/-- Predicate characterizing active steps in the peeling algorithm: `g` is everywhere nonnegative
and strictly positive at some `k : ℕ+`. -/
def algoActive (g : ℕ+ → ℤ) : Prop := (∀ k : ℕ+, 0 ≤ g k) ∧ ∃ k : ℕ+, 0 < g k

/-- Characterization of `Papers.arxiv_2206_04021.algoActive`. -/
@[simp, grind =] lemma algoActive_iff {g : ℕ+ → ℤ} :
    algoActive g ↔ (∀ k : ℕ+, 0 ≤ g k) ∧ ∃ k : ℕ+, 0 < g k := Iff.rfl

/-- Definitional unfolding of `Papers.arxiv_2206_04021.algoActive`. -/
lemma algoActive_def (g : ℕ+ → ℤ) :
    algoActive g = ((∀ k : ℕ+, 0 ≤ g k) ∧ ∃ k : ℕ+, 0 < g k) := propext algoActive_iff

/-- An active function is everywhere nonnegative. -/
lemma algoActive.nonneg {g : ℕ+ → ℤ} (hg : algoActive g) (k : ℕ+) : 0 ≤ g k := hg.1 k

/-- An active function is strictly positive at some `k : ℕ+`. -/
lemma algoActive.exists_pos {g : ℕ+ → ℤ} (hg : algoActive g) : ∃ k : ℕ+, 0 < g k := hg.2

/-- Smallest positive integer `ℓ : ℕ+` such that `0 < g ℓ`, for an active function `g`. -/
def algoEll (g : ℕ+ → ℤ) (hg : algoActive g) : ℕ+ :=
  ⟨Nat.find (p := fun n : ℕ ↦ ∃ hn : 0 < n, 0 < g ⟨n, hn⟩)
    (let ⟨k, hk⟩ := hg.2; ⟨k.1, k.pos, hk⟩),
   (Nat.find_spec (p := fun n : ℕ ↦ ∃ hn : 0 < n, 0 < g ⟨n, hn⟩)
    (let ⟨k, hk⟩ := hg.2; ⟨k.1, k.pos, hk⟩)).1⟩

/-- `0 < g (Papers.arxiv_2206_04021.algoEll g hg)` for every active function `g`. -/
theorem algoEll_spec (g : ℕ+ → ℤ) (hg : algoActive g) : 0 < g (algoEll g hg) :=
  (Nat.find_spec (p := fun n : ℕ ↦ ∃ hn : 0 < n, 0 < g ⟨n, hn⟩)
    (let ⟨k, hk⟩ := hg.2; ⟨k.1, k.pos, hk⟩)).2

/-- `g k = 0` for all `k < Papers.arxiv_2206_04021.algoEll g hg`. -/
theorem algoEll_minimal (g : ℕ+ → ℤ) (hg : algoActive g) {k : ℕ+} (hk : k < algoEll g hg) :
    g k = 0 := by
  have hnot := Nat.find_min (p := fun n : ℕ ↦ ∃ hn : 0 < n, 0 < g ⟨n, hn⟩)
    (let ⟨k₀, hk₀⟩ := hg.2; ⟨k₀.1, k₀.pos, hk₀⟩) hk
  exact le_antisymm (not_lt.mp fun hgt ↦ hnot ⟨k.pos, hgt⟩) (hg.1 k)

/-- `Papers.arxiv_2206_04021.algoEll g hg ≤ k` whenever `0 < g k`. -/
theorem algoEll_le_of_pos (g : ℕ+ → ℤ) (hg : algoActive g) {k : ℕ+} (hk : 0 < g k) :
    algoEll g hg ≤ k := by
  by_contra hlt; push Not at hlt; have := algoEll_minimal g hg hlt; omega

/-- Characterization of `Papers.arxiv_2206_04021.algoEll g hg = ℓ`. -/
theorem algoEll_eq_iff (g : ℕ+ → ℤ) (hg : algoActive g) (ℓ : ℕ+) :
    algoEll g hg = ℓ ↔ 0 < g ℓ ∧ ∀ k : ℕ+, k < ℓ → g k = 0 :=
  ⟨by rintro rfl; exact ⟨algoEll_spec g hg, fun _ hk ↦ algoEll_minimal g hg hk⟩,
   fun ⟨hp, hm⟩ ↦ le_antisymm (algoEll_le_of_pos g hg hp) (by
     by_contra hlt; push Not at hlt; have := hm _ hlt; have := algoEll_spec g hg; omega)⟩

/-- Predicate indicating that `g : ℕ+ → ℤ` satisfies branch (3bii) of the peeling step. -/
def algoPeelReady (g : ℕ+ → ℤ) : Prop :=
  ∃ hg : algoActive g,
    ((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg) ∧
      ∀ d : ℕ+, 0 ≤ g (d * algoEll g hg) - g (algoEll g hg)

/-- Characterization of `Papers.arxiv_2206_04021.algoPeelReady`. -/
@[simp, grind =] lemma algoPeelReady_iff {g : ℕ+ → ℤ} :
    algoPeelReady g ↔ ∃ hg : algoActive g, ((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg) ∧
      ∀ d : ℕ+, 0 ≤ g (d * algoEll g hg) - g (algoEll g hg) := Iff.rfl

/-- Definitional unfolding of `Papers.arxiv_2206_04021.algoPeelReady`. -/
lemma algoPeelReady_def (g : ℕ+ → ℤ) :
    algoPeelReady g = (∃ hg : algoActive g, ((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg) ∧
      ∀ d : ℕ+, 0 ≤ g (d * algoEll g hg) - g (algoEll g hg)) := propext algoPeelReady_iff

/-- Every peel-ready function satisfies `Papers.arxiv_2206_04021.algoActive`. -/
lemma algoPeelReady.active {g : ℕ+ → ℤ} (h : algoPeelReady g) : algoActive g := h.1

/-- Divisibility condition at `Papers.arxiv_2206_04021.algoEll` for a peel-ready function. -/
lemma algoPeelReady.dvd {g : ℕ+ → ℤ} (h : algoPeelReady g) (hg : algoActive g) :
    ((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg) := h.2.1

/-- Nonnegativity of `g (d * ℓ) - g ℓ` for a peel-ready function. -/
lemma algoPeelReady.sub_nonneg {g : ℕ+ → ℤ} (h : algoPeelReady g) (hg : algoActive g) (d : ℕ+) :
    0 ≤ g (d * algoEll g hg) - g (algoEll g hg) := h.2.2 d

/-- Cycle multiplicity `q : ℕ+` peeled at an active peel-ready step: `q * ℓ = g ℓ`. -/
def algoMult (g : ℕ+ → ℤ) (h : algoPeelReady g) : ℕ+ :=
  ⟨(g (algoEll g h.active) / ((algoEll g h.active : ℕ) : ℤ)).toNat, by
    have hpos_val := algoEll_spec g h.active
    have hdvd : ((algoEll g h.active : ℕ) : ℤ) ∣ g (algoEll g h.active) := by
      obtain ⟨_, hd, _⟩ := h; exact hd
    have hpos_ell : (0 : ℤ) < (algoEll g h.active : ℕ) :=
      Int.natCast_pos.mpr (algoEll g h.active).pos
    have hmul := Int.mul_ediv_cancel' hdvd
    have hdiv_pos : 0 < g (algoEll g h.active) / ((algoEll g h.active : ℕ) : ℤ) := by nlinarith
    omega⟩

/-- Exact identity relating `Papers.arxiv_2206_04021.algoMult` and
`Papers.arxiv_2206_04021.algoEll`: `algoMult g h * algoEll g hg = g (algoEll g hg)`. -/
theorem algoMult_mul_algoEll_eq (g : ℕ+ → ℤ) (h : algoPeelReady g) (hg : algoActive g) :
    ((algoMult g h : ℕ) : ℤ) * ((algoEll g hg : ℕ) : ℤ) = g (algoEll g hg) := by
  have hdvd : ((algoEll g h.active : ℕ) : ℤ) ∣ g (algoEll g h.active) := by
    obtain ⟨_, hd, _⟩ := h; exact hd
  have hdiv_nonneg : 0 ≤ g (algoEll g h.active) / ((algoEll g h.active : ℕ) : ℤ) :=
    Int.ediv_nonneg (algoEll_spec g h.active).le (Int.natCast_pos.mpr (algoEll g h.active).pos).le
  change ((Int.toNat (g (algoEll g h.active) / ((algoEll g h.active : ℕ) : ℤ)) : ℕ) : ℤ) *
      ((algoEll g hg : ℕ) : ℤ) = g (algoEll g hg)
  rw [Int.toNat_of_nonneg hdiv_nonneg, Int.ediv_mul_cancel hdvd]

/-- One step of the peeling algorithm on `g : ℕ+ → ℤ`, implementing branches (1), (2), (3a),
(3bi), and (3bii). -/
noncomputable def algoStep (g : ℕ+ → ℤ) : ℕ+ → ℤ := by
  classical
  exact if hneg : ∃ k : ℕ+, g k < 0 then fun _ ↦ -1
  else if hzero : ∀ k : ℕ+, g k = 0 then fun _ ↦ 0
  else
  let ℓ := algoEll g ⟨fun k ↦ not_lt.mp fun hk ↦ hneg ⟨k, hk⟩, by
    by_contra hno; push Not at hno
    exact hzero fun k ↦ le_antisymm (hno k) (not_lt.mp fun hk ↦ hneg ⟨k, hk⟩)⟩
  if ¬ (((ℓ : ℕ) : ℤ) ∣ g ℓ) then fun _ ↦ -1
  else if ¬ ∀ d : ℕ+, 0 ≤ g (d * ℓ) - g ℓ then fun _ ↦ -1
  else fun k ↦ if (ℓ : ℕ) ∣ (k : ℕ) then g k - g ℓ else g k

/-- Definitional unfolding of `Papers.arxiv_2206_04021.algoStep`. -/
lemma algoStep_def (g : ℕ+ → ℤ) :
    algoStep g = by
      classical
      exact if hneg : ∃ k : ℕ+, g k < 0 then fun _ ↦ -1
      else if hzero : ∀ k : ℕ+, g k = 0 then fun _ ↦ 0 else
        let ℓ := algoEll g (algoActive_iff.mpr ⟨fun k ↦ not_lt.mp fun hk ↦ hneg ⟨k, hk⟩, by
          by_contra hno; push Not at hno
          exact hzero fun k ↦ le_antisymm (hno k) (not_lt.mp fun hk ↦ hneg ⟨k, hk⟩)⟩)
        if ¬ (((ℓ : ℕ) : ℤ) ∣ g ℓ) then fun _ ↦ -1
        else if ¬ ∀ d : ℕ+, 0 ≤ g (d * ℓ) - g ℓ then fun _ ↦ -1
        else fun k ↦ if (ℓ : ℕ) ∣ (k : ℕ) then g k - g ℓ else g k := by
  funext k; rfl

/-- Branch (1): if `g k < 0` for some `k : ℕ+`, then `Papers.arxiv_2206_04021.algoStep g` is
constantly `-1`. -/
theorem algoStep_of_exists_neg {g : ℕ+ → ℤ} (hneg : ∃ k : ℕ+, g k < 0) :
    algoStep g = fun _ ↦ -1 := by classical rw [algoStep_def, dite_eq_left hneg]

/-- Branch (2): if `g` is identically zero, then `Papers.arxiv_2206_04021.algoStep g` is
identically zero. -/
theorem algoStep_of_eq_zero {g : ℕ+ → ℤ} (hzero : ∀ k : ℕ+, g k = 0) :
    algoStep g = fun _ ↦ 0 := by
  classical
  have hneg : ¬ ∃ k : ℕ+, g k < 0 := fun ⟨k, hk⟩ ↦ (hzero k ▸ hk).false
  rw [algoStep_def, dite_eq_right hneg, dite_eq_left hzero]

/-- `Papers.arxiv_2206_04021.algoStep` fixes the identically zero function. -/
@[simp] theorem algoStep_zero : algoStep (fun _ ↦ 0) = fun _ ↦ 0 :=
  algoStep_of_eq_zero fun _ ↦ rfl

/-- `Papers.arxiv_2206_04021.algoStep` fixes the constant `-1` function. -/
@[simp] theorem algoStep_neg_one : algoStep (fun _ ↦ -1) = fun _ ↦ -1 :=
  algoStep_of_exists_neg ⟨1, by omega⟩

private lemma algoStep_of_active {g : ℕ+ → ℤ} (hg : algoActive g) :
    algoStep g = by
      classical
      exact if ¬ (((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg)) then fun _ ↦ -1
      else if ¬ ∀ d : ℕ+, 0 ≤ g (d * algoEll g hg) - g (algoEll g hg) then fun _ ↦ -1
      else fun k : ℕ+ ↦
        if (algoEll g hg : ℕ) ∣ (k : ℕ) then g k - g (algoEll g hg) else g k := by
  classical
  have hneg : ¬ ∃ k : ℕ+, g k < 0 := fun ⟨k, hk⟩ ↦ not_lt.mpr (hg.1 k) hk
  have hzero : ¬ ∀ k : ℕ+, g k = 0 := let ⟨k, hk⟩ := hg.2; fun h ↦ hk.ne' (h k)
  rw [algoStep_def, dite_eq_right hneg, dite_eq_right hzero]

/-- Branch (3a): if `Papers.arxiv_2206_04021.algoEll g hg` fails to divide
`g (Papers.arxiv_2206_04021.algoEll g hg)`, then `Papers.arxiv_2206_04021.algoStep g` is
constantly `-1`. -/
theorem algoStep_of_not_dvd {g : ℕ+ → ℤ} (hg : algoActive g)
    (hdvd : ¬ (((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg))) : algoStep g = fun _ ↦ -1 := by
  classical rw [algoStep_of_active hg, ite_eq_left hdvd]

/-- Branch (3bi): if `g (d * ℓ) < g ℓ` for some `d : ℕ+`, then
`Papers.arxiv_2206_04021.algoStep g` is constantly `-1`. -/
theorem algoStep_of_exists_sub_neg {g : ℕ+ → ℤ} (hg : algoActive g)
    (hsub : ∃ d : ℕ+, g (d * algoEll g hg) - g (algoEll g hg) < 0) :
    algoStep g = fun _ ↦ -1 := by
  classical
  have hnot : ¬ ∀ d : ℕ+, 0 ≤ g (d * algoEll g hg) - g (algoEll g hg) :=
    let ⟨d, hd⟩ := hsub; fun h ↦ not_le.mpr hd (h d)
  rw [algoStep_of_active hg]
  by_cases hdvd : ¬ (((algoEll g hg : ℕ) : ℤ) ∣ g (algoEll g hg))
  · rw [ite_eq_left hdvd]
  · rw [ite_eq_right hdvd, ite_eq_left hnot]

/-- Branch (3bii): peel-ready `Papers.arxiv_2206_04021.algoStep g k` subtracts `g ℓ` on
multiples of `ℓ = Papers.arxiv_2206_04021.algoEll g hg`. -/
theorem algoStep_of_algoPeelReady {g : ℕ+ → ℤ} (h : algoPeelReady g) (hg : algoActive g)
    (k : ℕ+) :
    algoStep g k = if (algoEll g hg : ℕ) ∣ (k : ℕ) then g k - g (algoEll g hg) else g k := by
  classical
  rw [algoStep_of_active hg, ite_eq_right (not_not.mpr h.2.1), ite_eq_right (not_not.mpr h.2.2)]

/-- Branch (3bii) in multiplicity form: subtracts
`Papers.arxiv_2206_04021.algoMult g h * Papers.arxiv_2206_04021.algoEll g hg` when
`ℓ ∣ k`. -/
theorem algoStep_of_algoPeelReady_eq_sub_algoMult {g : ℕ+ → ℤ} (h : algoPeelReady g)
    (hg : algoActive g) (k : ℕ+) :
    algoStep g k =
      if (algoEll g hg : ℕ) ∣ (k : ℕ) then
        g k - ((algoMult g h : ℕ) : ℤ) * ((algoEll g hg : ℕ) : ℤ)
      else g k := by
  rw [algoStep_of_algoPeelReady h hg k, algoMult_mul_algoEll_eq g h hg]

/-- After a peel-ready step, `Papers.arxiv_2206_04021.algoStep g k = 0` for all
`k ≤ Papers.arxiv_2206_04021.algoEll g hg`. -/
theorem algoStep_peel_le_eq_zero {g : ℕ+ → ℤ} (h : algoPeelReady g) {hg : algoActive g}
    {k : ℕ+} (hk : k ≤ algoEll g hg) : algoStep g k = 0 := by
  rw [algoStep_of_algoPeelReady h hg k]
  rcases lt_or_eq_of_le hk with hlt | rfl
  · rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt k.pos ((PNat.coe_lt_coe k (algoEll g hg)).mpr hlt))]
    exact algoEll_minimal g hg hlt
  · rw [ite_eq_left dvd_rfl, sub_self]

/-- After a peel-ready step, `Papers.arxiv_2206_04021.algoStep g` remains everywhere
nonnegative. -/
theorem algoStep_peel_nonneg {g : ℕ+ → ℤ} (h : algoPeelReady g) (k : ℕ+) : 0 ≤ algoStep g k := by
  have hg := h.active; rw [algoStep_of_algoPeelReady h hg k]
  by_cases hdvd : (algoEll g hg : ℕ) ∣ (k : ℕ)
  · rw [ite_eq_left hdvd]; rcases hdvd with ⟨d, hd⟩
    have hdpos : 0 < d := by
      have hk := k.pos; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hd; omega
    let dP : ℕ+ := ⟨d, hdpos⟩
    have hk_eq : k = dP * algoEll g hg :=
      PNat.coe_inj.mp (by rw [PNat.mul_coe]; change (k : ℕ) = d * (algoEll g hg : ℕ); linarith)
    rw [hk_eq]; obtain ⟨_, _, hmono⟩ := h; exact hmono dP
  · rw [ite_eq_right hdvd]; exact hg.1 k

/-- Inductive sequence `(f_j)_{j=1}^\infty` of the peeling algorithm starting from `f_1 = f`. -/
noncomputable def algoSeq (f : ℕ+ → ℤ) (j : ℕ+) : ℕ+ → ℤ := Nat.iterate algoStep ((j : ℕ) - 1) f

/-- Definitional unfolding of `Papers.arxiv_2206_04021.algoSeq`. -/
lemma algoSeq_def (f : ℕ+ → ℤ) (j : ℕ+) :
    algoSeq f j = Nat.iterate algoStep ((j : ℕ) - 1) f := by funext k; rfl

/-- Initial term `Papers.arxiv_2206_04021.algoSeq f 1 = f`. -/
@[simp] theorem algoSeq_one (f : ℕ+ → ℤ) : algoSeq f 1 = f := by simp [algoSeq_def]

/-- Recurrence `Papers.arxiv_2206_04021.algoSeq f (j + 1) = algoStep (algoSeq f j)`. -/
@[simp] theorem algoSeq_add_one (f : ℕ+ → ℤ) (j : ℕ+) :
    algoSeq f (j + 1) = algoStep (algoSeq f j) := by
  rw [algoSeq_def, algoSeq_def, PNat.add_coe, PNat.one_coe, Nat.add_sub_cancel]
  have hj : (j : ℕ) = ((j : ℕ) - 1) + 1 := by have := j.pos; omega
  conv_lhs => rw [hj, Function.iterate_succ_apply']

private lemma algoSeq_absorb_const {f : ℕ+ → ℤ} {c : ℕ+ → ℤ} (hc : algoStep c = c)
    {i j : ℕ+} (hij : j ≤ i) (h : algoSeq f j = c) : algoSeq f i = c := by
  have hi_eq : ((i : ℕ) - 1) = ((j : ℕ) - 1) + ((i : ℕ) - (j : ℕ)) := by
    have := j.pos; have hle : (j : ℕ) ≤ (i : ℕ) := hij; omega
  rw [algoSeq_def, hi_eq, add_comm, Function.iterate_add_apply, ← algoSeq_def, h]
  induction (i : ℕ) - (j : ℕ) with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, hc]

/-- Once `Papers.arxiv_2206_04021.algoSeq f j` is constantly `-1`, it stays `-1` for all
`i ≥ j`. -/
theorem algoSeq_neg_one_absorb {f : ℕ+ → ℤ} {i j : ℕ+} (hij : j ≤ i)
    (h : algoSeq f j = fun _ ↦ -1) : algoSeq f i = fun _ ↦ -1 :=
  algoSeq_absorb_const algoStep_neg_one hij h

/-- Once `Papers.arxiv_2206_04021.algoSeq f j` is constantly `0`, it stays `0` for all
`i ≥ j`. -/
theorem algoSeq_zero_absorb {f : ℕ+ → ℤ} {i j : ℕ+} (hij : j ≤ i)
    (h : algoSeq f j = fun _ ↦ 0) : algoSeq f i = fun _ ↦ 0 :=
  algoSeq_absorb_const algoStep_zero hij h

/-- If `Papers.arxiv_2206_04021.algoSeq f j k < 0` for some `k : ℕ+`, then
`Papers.arxiv_2206_04021.algoSeq f i` is constantly `-1` for all `i ≥ j + 1`. -/
theorem algoSeq_eq_neg_one_of_exists_neg {f : ℕ+ → ℤ} {i j : ℕ+} (hij : j + 1 ≤ i)
    (hneg : ∃ k : ℕ+, algoSeq f j k < 0) : algoSeq f i = fun _ ↦ -1 :=
  algoSeq_neg_one_absorb hij (by rw [algoSeq_add_one, algoStep_of_exists_neg hneg])

end PeelingAlgorithm

end Papers.arxiv_2206_04021
