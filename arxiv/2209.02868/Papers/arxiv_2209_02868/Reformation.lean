module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fumio Hazama, "Construction of smooth rhythms
through a monotone invariant measure", arXiv:2209.02868 (v1), https://arxiv.org/abs/2209.02868v1.
Original paper copyright (c) 2022 Fumio Hazama, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md.
-/

public import Papers.arxiv_2209_02868.Defs
public import Papers.arxiv_2209_02868.RhythmQuotient

import Mathlib.Tactic.FinCases

/-!
# Reformation Map for Marked Rhythms

This module formalizes Sections 1.2–1.4 ("Reformation map for marked rhythms") of Fumio Hazama,
*Construction of smooth rhythms through a monotone invariant measure* (`arXiv:2209.02868v1`),
building on `Papers.arxiv_2209_02868.Defs` and `Papers.arxiv_2209_02868.RhythmQuotient`.

We establish properties of the discrete average $rav_N$ (`Papers.arxiv_2209_02868.discreteAvg`),
define the three-onset reformation map $ref : \mathbf{R}_N^3 \to \mathbf{R}_N^3$
(`Papers.arxiv_2209_02868.tripleRef`), the reformation map $Ref : m\mathbf{R}_N^n \to
m\mathbf{R}_N^n$ (`Papers.arxiv_2209_02868.reformationMap`), the worked trajectory on
$m\mathbf{R}_8^3$ (`Papers.arxiv_2209_02868.exampleMarkedRhythm83`), the deformation map
$Def : m\mathbf{D}_N^n \to m\mathbf{D}_N^n$ (`Papers.arxiv_2209_02868.deformationMap`) with the
semiconjugacy $\Delta \circ Ref = Def \circ \Delta$
(`Papers.arxiv_2209_02868.markedDiff_reformationMap`), and quasi-smoothness
(`Papers.arxiv_2209_02868.IsQuasiSmoothMarked`, `Papers.arxiv_2209_02868.IsQuasiSmooth`).

## Main declarations

- `Papers.arxiv_2209_02868.discreteAvg_eq_addInt_ediv`,
  `Papers.arxiv_2209_02868.discreteAvg_addInt_one`: Euclidean-division formula and translation
  equivariance for the discrete average $rav_N$.
- `Papers.arxiv_2209_02868.tripleRef`, `Papers.arxiv_2209_02868.tripleRef_rhythmTranslate`,
  `Papers.arxiv_2209_02868.tripleRef_comp_rhythmTranslate`: three-onset reformation map $ref$ and
  its commutation with $tr$.
- `Papers.arxiv_2209_02868.subtripleRhythm`, `Papers.arxiv_2209_02868.reformedOnset`,
  `Papers.arxiv_2209_02868.reformationMap`,
  `Papers.arxiv_2209_02868.reformationMap_markedTranslate`,
  `Papers.arxiv_2209_02868.reformationMap_comp_markedTranslate`: local subtriples, the
  reformation map $Ref$, and its commutation with $mtr$.
- `Papers.arxiv_2209_02868.exampleMarkedRhythm83`,
  `Papers.arxiv_2209_02868.reformationMap_exampleMarkedRhythm83`,
  `Papers.arxiv_2209_02868.reformationMap_iterate_two_exampleMarkedRhythm83`: worked trajectory
  on $m\mathbf{R}_8^3$.
- `Papers.arxiv_2209_02868.deformedEntry`, `Papers.arxiv_2209_02868.deformationMap`,
  `Papers.arxiv_2209_02868.markedDiff_reformationMap`,
  `Papers.arxiv_2209_02868.markedDiff_comp_reformationMap`: deformation map $Def$ and the
  semiconjugacy $\Delta \circ Ref = Def \circ \Delta$.
- `Papers.arxiv_2209_02868.IsQuasiSmoothMarked`, `Papers.arxiv_2209_02868.IsQuasiSmooth`:
  quasi-smooth marked rhythms and rhythms.

## Source correspondence

- §1.2 Definitions 1.1–1.3, Example 1, equations (1.4)–(1.7) (lines 135–214):
  `Papers.arxiv_2209_02868.discreteAvg_eq_addInt_ediv`,
  `Papers.arxiv_2209_02868.discreteAvg_addInt_one`, `Papers.arxiv_2209_02868.tripleRef`,
  `Papers.arxiv_2209_02868.tripleRef_comp_rhythmTranslate`,
  `Papers.arxiv_2209_02868.subtripleRhythm`, `Papers.arxiv_2209_02868.reformationMap`,
  `Papers.arxiv_2209_02868.exampleMarkedRhythm83`,
  `Papers.arxiv_2209_02868.reformationMap_exampleMarkedRhythm83`,
  `Papers.arxiv_2209_02868.reformationMap_iterate_two_exampleMarkedRhythm83`,
  `Papers.arxiv_2209_02868.reformationMap_comp_markedTranslate`.
- §1.3 Definition 1.4 and Proposition 1.1 / diagram (1.8) (lines 218–274):
  `Papers.arxiv_2209_02868.deformationMap`,
  `Papers.arxiv_2209_02868.markedDiff_reformationMap`,
  `Papers.arxiv_2209_02868.markedDiff_comp_reformationMap`.
- §1.4 Definitions 1.5–1.6 (lines 278–308):
  `Papers.arxiv_2209_02868.IsQuasiSmoothMarked`, `Papers.arxiv_2209_02868.IsQuasiSmooth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2209_02868

/-! ### §1.2 Discrete average $rav_N$, triple reformation $ref$, and reformation map $Ref$ -/

section ReformationMap

private lemma fin_three_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> decide

private lemma sum_fin_three (g : Fin 3 → ℤ) : (∑ k : Fin 3, g k) = g 0 + g 1 + g 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc]

private lemma fin_sub_swap_val {N : ℕ} {x y : Fin N} (h : 0 < (x - y).val) :
    (y - x).val = N - (x - y).val := by
  have : NeZero N := ⟨x.pos.ne'⟩
  have hadd : ((x - y) + (y - x)).val = 0 := by simp
  rw [Fin.val_add] at hadd
  have h1 : (x - y).val < N := (x - y).isLt
  have h2 : (y - x).val < N := (y - x).isLt
  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hadd
  have hq1 : q = 1 := by nlinarith
  rw [hq1, mul_one] at hq
  omega

private lemma sum_eq_of_eq_off_pair {n : ℕ} {f g : Fin n → ℤ} {a b : Fin n} (hab : a ≠ b)
    (hoff : ∀ i : Fin n, i ≠ a → i ≠ b → f i = g i) (hpair : f a + f b = g a + g b) :
    (∑ i : Fin n, f i) = ∑ i : Fin n, g i := by
  have hs : ∀ h : Fin n → ℤ, (∑ i : Fin n, h i) =
      (∑ i ∈ (Finset.univ : Finset (Fin n)) \ {a, b}, h i) + (h a + h b) := fun h ↦ by
    rw [← Finset.sum_pair hab, ← Finset.sum_sdiff (Finset.subset_univ ({a, b} : Finset (Fin n)))]
  rw [hs f, hs g, hpair]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and,
    not_or] at hi
  exact hoff i hi.1 hi.2

/-- Equivalent integer Euclidean-division formula for `Papers.arxiv_2209_02868.discreteAvg`. -/
lemma discreteAvg_eq_addInt_ediv {N : ℕ} (a b : Fin N) :
    discreteAvg a b = addInt a (((b - a).val : ℤ) / 2) := by
  rw [discreteAvg_def, ← Int.cast_natCast (b - a).val, rat_floor_intCast_div_two]

private lemma coe_discreteAvg_sub_left {N : ℕ} (a b : Fin N) :
    ((discreteAvg a b - a).val : ℤ) = ⌊((b - a).val : ℚ) / 2⌋ := by
  have hx_lt : ((b - a).val : ℤ) < (N : ℤ) := Nat.cast_lt.mpr (b - a).isLt
  have hfl_eq : ⌊((b - a).val : ℚ) / 2⌋ = ((b - a).val : ℤ) / 2 := by
    rw [← Int.cast_natCast (b - a).val, rat_floor_intCast_div_two]
  rw [coe_fin_sub_eq_emod, discreteAvg_def, val_addInt_coe, Int.emod_sub_emod]
  have hrew : ((a.val : ℤ) + ⌊((b - a).val : ℚ) / 2⌋) - (a.val : ℤ) =
      ⌊((b - a).val : ℚ) / 2⌋ := by ring
  rw [hrew]; exact Int.emod_eq_of_lt (by omega) (by omega)

private lemma coe_sub_discreteAvg_right {N : ℕ} (a b : Fin N) :
    ((b - discreteAvg a b).val : ℤ) = ⌈((b - a).val : ℚ) / 2⌉ := by
  have hx_lt : ((b - a).val : ℤ) < (N : ℤ) := Nat.cast_lt.mpr (b - a).isLt
  have hfl_eq : ⌊((b - a).val : ℚ) / 2⌋ = ((b - a).val : ℤ) / 2 := by
    rw [← Int.cast_natCast (b - a).val, rat_floor_intCast_div_two]
  have hcl_eq : ⌈((b - a).val : ℚ) / 2⌉ = (((b - a).val : ℤ) + 1) / 2 := by
    rw [← Int.cast_natCast (b - a).val, rat_ceil_intCast_div_two]
  rw [coe_fin_sub_eq_emod, discreteAvg_def, val_addInt_coe]
  have hmod :
      ((b.val : ℤ) - (((a.val : ℤ) + ⌊((b - a).val : ℚ) / 2⌋) % (N : ℤ))) % (N : ℤ) =
        (((b - a).val : ℤ) - ⌊((b - a).val : ℚ) / 2⌋) % (N : ℤ) := by
    rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, coe_fin_sub_eq_emod, Int.emod_sub_emod]
    congr 1; ring
  have hsum : ((b - a).val : ℤ) - ⌊((b - a).val : ℚ) / 2⌋ = ⌈((b - a).val : ℚ) / 2⌉ := by omega
  rw [hmod, hsum]; exact Int.emod_eq_of_lt (by omega) (by omega)

/-- Compatibility of the discrete average with simultaneous unit shift modulo $N$:
$rav_N(a +_N 1, b +_N 1) = rav_N(a, b) +_N 1$. -/
theorem discreteAvg_addInt_one {N : ℕ} (a b : Fin N) :
    discreteAvg (addInt a 1) (addInt b 1) = addInt (discreteAvg a b) 1 := by
  rw [discreteAvg_def, discreteAvg_def, addInt_one_sub_addInt_one, addInt_add, addInt_add,
    add_comm 1]

private lemma rhythm3_span_eq {N : ℕ} (a : Rhythm N 3) :
    (a.onset 2 - a.onset 0).val =
      (a.onset 1 - a.onset 0).val + (a.onset 2 - a.onset 1).val := by
  have : NeZero N := ⟨(a.onset 0).pos.ne'⟩
  have hsub : a.onset 2 - a.onset 0 = (a.onset 1 - a.onset 0) + (a.onset 2 - a.onset 1) := by abel
  have hprev2 : addInt (1 : Fin 3) 1 = 2 := by decide
  have h12 := (rhythmDiff a).val_add_adjacent (le_refl 3) 1
  have he1 : (rhythmDiff a).entry 1 = a.onset 1 - a.onset 0 := rfl
  have he2 : (rhythmDiff a).entry 2 = a.onset 2 - a.onset 1 := rfl
  rw [hprev2, he1, he2] at h12; rw [hsub, h12]

/-- Updating the middle onset of $a \in \mathbf{R}_N^3$ to $rav_N(a_0, a_2)$ preserves positive
cyclic differences. -/
lemma tripleRef_pos_diff {N : ℕ} (a : Rhythm N 3) :
    ∀ k : Fin 3,
      0 < (Function.update a.onset 1 (discreteAvg (a.onset 0) (a.onset 2)) k -
        Function.update a.onset 1 (discreteAvg (a.onset 0) (a.onset 2)) (addInt k (-1))).val := by
  have hspan := rhythm3_span_eq a
  have hd1 := a.sub_prev_pos 1
  have hd2 := a.sub_prev_pos 2
  have hp1 : addInt (1 : Fin 3) (-1) = 0 := by decide
  have hp2 : addInt (2 : Fin 3) (-1) = 1 := by decide
  rw [hp1] at hd1; rw [hp2] at hd2
  intro k
  rcases fin_three_cases k with rfl | rfl | rfl
  · exact a.sub_prev_pos 0
  · rw [hp1]
    change 0 < (discreteAvg (a.onset 0) (a.onset 2) - a.onset 0).val
    have hfl := coe_discreteAvg_sub_left (a.onset 0) (a.onset 2)
    rw [← Int.cast_natCast (a.onset 2 - a.onset 0).val, rat_floor_intCast_div_two] at hfl
    omega
  · rw [hp2]
    change 0 < (a.onset 2 - discreteAvg (a.onset 0) (a.onset 2)).val
    have hcl := coe_sub_discreteAvg_right (a.onset 0) (a.onset 2)
    rw [← Int.cast_natCast (a.onset 2 - a.onset 0).val, rat_ceil_intCast_div_two] at hcl
    omega

/-- Updating the middle onset of $a \in \mathbf{R}_N^3$ to $rav_N(a_0, a_2)$ preserves the cyclic
difference sum $N$. -/
lemma tripleRef_sum_sub_eq {N : ℕ} (a : Rhythm N 3) :
    (∑ k : Fin 3,
      ((Function.update a.onset 1 (discreteAvg (a.onset 0) (a.onset 2)) k -
        Function.update a.onset 1 (discreteAvg (a.onset 0) (a.onset 2))
          (addInt k (-1))).val : ℤ)) = (N : ℤ) := by
  have hp0 : addInt (0 : Fin 3) (-1) = 2 := by decide
  have hp1 : addInt (1 : Fin 3) (-1) = 0 := by decide
  have hp2 : addInt (2 : Fin 3) (-1) = 1 := by decide
  rw [sum_fin_three, hp0, hp1, hp2]
  change ((a.onset 0 - a.onset 2).val : ℤ) +
      ((discreteAvg (a.onset 0) (a.onset 2) - a.onset 0).val : ℤ) +
      ((a.onset 2 - discreteAvg (a.onset 0) (a.onset 2)).val : ℤ) = (N : ℤ)
  rw [coe_discreteAvg_sub_left, coe_sub_discreteAvg_right, add_assoc,
    ← Int.cast_natCast (a.onset 2 - a.onset 0).val, floor_add_ceil_intCast_div_two]
  have hspan := rhythm3_span_eq a
  have ha_sum := a.sum_sub_eq
  rw [sum_fin_three, hp0, hp1, hp2] at ha_sum
  omega

/-- Three-onset reformation map $ref : \mathbf{R}_N^3 \to \mathbf{R}_N^3$ sending $(a_0, a_1, a_2)$
to $(a_0, rav_N(a_0, a_2), a_2)$. -/
def tripleRef {N : ℕ} (a : Rhythm N 3) : Rhythm N 3 :=
  Rhythm.mkOfPosDiff (Function.update a.onset 1 (discreteAvg (a.onset 0) (a.onset 2)))
    (tripleRef_pos_diff a) (tripleRef_sum_sub_eq a)

/-- Definitional unfolding of the onset tuple of `Papers.arxiv_2209_02868.tripleRef`. -/
lemma tripleRef_def {N : ℕ} (a : Rhythm N 3) :
    (tripleRef a).onset = Function.update a.onset 1 (discreteAvg (a.onset 0) (a.onset 2)) := rfl

@[simp, grind =]
lemma tripleRef_onset_zero {N : ℕ} (a : Rhythm N 3) : (tripleRef a).onset 0 = a.onset 0 := rfl

@[simp, grind =]
lemma tripleRef_onset_one {N : ℕ} (a : Rhythm N 3) :
    (tripleRef a).onset 1 = discreteAvg (a.onset 0) (a.onset 2) := rfl

@[simp, grind =]
lemma tripleRef_onset_two {N : ℕ} (a : Rhythm N 3) : (tripleRef a).onset 2 = a.onset 2 := rfl

/-- Equivariance of `Papers.arxiv_2209_02868.tripleRef` with respect to
`Papers.arxiv_2209_02868.rhythmTranslate`. -/
@[simp, grind =]
theorem tripleRef_rhythmTranslate {N : ℕ} (a : Rhythm N 3) :
    tripleRef (rhythmTranslate a) = rhythmTranslate (tripleRef a) := by
  apply Rhythm.ext; funext i
  rcases fin_three_cases i with rfl | rfl | rfl
  · rfl
  · simp [discreteAvg_addInt_one]
  · rfl

/-- Functional commutation relation $ref \circ tr = tr \circ ref$. -/
theorem tripleRef_comp_rhythmTranslate {N : ℕ} :
    tripleRef (N := N) ∘ rhythmTranslate = rhythmTranslate ∘ tripleRef :=
  funext tripleRef_rhythmTranslate

private lemma adjacent_span_val {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (a.onset (addInt k 1) - a.onset (addInt k (-1))).val =
      ((rhythmDiff a).entry k).val + ((rhythmDiff a).entry (addInt k 1)).val := by
  have : NeZero N := ⟨(a.onset k).pos.ne'⟩
  have hsub : a.onset (addInt k 1) - a.onset (addInt k (-1)) =
      (rhythmDiff a).entry k + (rhythmDiff a).entry (addInt k 1) := by
    rw [rhythmDiff_entry, rhythmDiff_entry, addInt_succ_prev]; abel
  rw [hsub, (rhythmDiff a).val_add_adjacent hn k]

/-- Positive cyclic differences for the local subtriple $(a_{k-_n 1}, a_k, a_{k+_n 1})$. -/
lemma subtripleRhythm_pos_diff {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    ∀ j : Fin 3,
      0 < ((if j = 0 then a.onset (addInt k (-1))
            else if j = 1 then a.onset k else a.onset (addInt k 1)) -
          (if addInt j (-1) = 0 then a.onset (addInt k (-1))
            else if addInt j (-1) = 1 then a.onset k else a.onset (addInt k 1))).val := by
  have hp0 : addInt (0 : Fin 3) (-1) = 2 := by decide
  have hp1 : addInt (1 : Fin 3) (-1) = 0 := by decide
  have hp2 : addInt (2 : Fin 3) (-1) = 1 := by decide
  have hspan := adjacent_span_val hn a k
  have hd0 := (rhythmDiff a).entry_pos k
  have h20_pos : 0 < (a.onset (addInt k 1) - a.onset (addInt k (-1))).val := by omega
  have h02_val := fin_sub_swap_val h20_pos
  have hadj_lt := (rhythmDiff a).adjacent_sum_lt hn k
  intro j
  rcases fin_three_cases j with rfl | rfl | rfl
  · rw [hp0]; change 0 < (a.onset (addInt k (-1)) - a.onset (addInt k 1)).val; omega
  · rw [hp1]; exact a.sub_prev_pos k
  · rw [hp2]; simpa [addInt_succ_prev] using a.sub_prev_pos (addInt k 1)

/-- Cyclic difference sum $N$ for the local subtriple $(a_{k-_n 1}, a_k, a_{k+_n 1})$. -/
lemma subtripleRhythm_sum_sub_eq {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (∑ j : Fin 3,
      (((if j = 0 then a.onset (addInt k (-1))
          else if j = 1 then a.onset k else a.onset (addInt k 1)) -
        (if addInt j (-1) = 0 then a.onset (addInt k (-1))
          else if addInt j (-1) = 1 then a.onset k else a.onset (addInt k 1))).val : ℤ)) =
      (N : ℤ) := by
  have hp0 : addInt (0 : Fin 3) (-1) = 2 := by decide
  have hp1 : addInt (1 : Fin 3) (-1) = 0 := by decide
  have hp2 : addInt (2 : Fin 3) (-1) = 1 := by decide
  have hspan := adjacent_span_val hn a k
  have hd0 := (rhythmDiff a).entry_pos k
  have h20_pos : 0 < (a.onset (addInt k 1) - a.onset (addInt k (-1))).val := by omega
  have h02_val := fin_sub_swap_val h20_pos
  have hadj_lt := (rhythmDiff a).adjacent_sum_lt hn k
  rw [sum_fin_three, hp0, hp1, hp2]
  change ((a.onset (addInt k (-1)) - a.onset (addInt k 1)).val : ℤ) +
      ((a.onset k - a.onset (addInt k (-1))).val : ℤ) +
      ((a.onset (addInt k 1) - a.onset k).val : ℤ) = (N : ℤ)
  have he_k : (a.onset k - a.onset (addInt k (-1))).val = ((rhythmDiff a).entry k).val := rfl
  have he_k1 : (a.onset (addInt k 1) - a.onset k).val =
      ((rhythmDiff a).entry (addInt k 1)).val := by rw [rhythmDiff_entry, addInt_succ_prev]
  omega

/-- The local three-onset rhythm $(a_{k-_n 1}, a_k, a_{k+_n 1}) \in \mathbf{R}_N^3$ extracted
around marker $k \in \mathrm{Fin}\; n$ from $\boldsymbol{a} \in \mathbf{R}_N^n$ ($3 \le n$). -/
def subtripleRhythm {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) : Rhythm N 3 :=
  Rhythm.mkOfPosDiff
    (fun j ↦ if j = 0 then a.onset (addInt k (-1))
      else if j = 1 then a.onset k else a.onset (addInt k 1))
    (subtripleRhythm_pos_diff hn a k) (subtripleRhythm_sum_sub_eq hn a k)

/-- Definitional unfolding of the onset tuple of `Papers.arxiv_2209_02868.subtripleRhythm`. -/
lemma subtripleRhythm_def {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (subtripleRhythm hn a k).onset = fun j ↦ if j = 0 then a.onset (addInt k (-1))
      else if j = 1 then a.onset k else a.onset (addInt k 1) := rfl

@[simp, grind =]
lemma subtripleRhythm_onset_zero {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (subtripleRhythm hn a k).onset 0 = a.onset (addInt k (-1)) := rfl

@[simp, grind =]
lemma subtripleRhythm_onset_one {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (subtripleRhythm hn a k).onset 1 = a.onset k := rfl

@[simp, grind =]
lemma subtripleRhythm_onset_two {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) (k : Fin n) :
    (subtripleRhythm hn a k).onset 2 = a.onset (addInt k 1) := rfl

/-- Reformed onset tuple obtained by splicing $ref(a_{k-_n 1}, a_k, a_{k+_n 1})$ into
$\boldsymbol{a} \in \mathbf{R}_N^n$ around marker $k$. -/
def reformedOnset {N n : ℕ} (hn : 3 ≤ n) (k : Fin n) (a : Rhythm N n) (i : Fin n) : Fin N :=
  let c := tripleRef (subtripleRhythm hn a k)
  if i = addInt k (-1) then c.onset 0
  else if i = k then c.onset 1
  else if i = addInt k 1 then c.onset 2
  else a.onset i

private lemma reformedOnset_self {N n : ℕ} (hn : 3 ≤ n) (k : Fin n) (a : Rhythm N n) :
    reformedOnset hn k a k =
      discreteAvg (a.onset (addInt k (-1))) (a.onset (addInt k 1)) := by
  have hk_prev : k ≠ addInt k (-1) := (addInt_neg_one_ne_self (by omega) k).symm
  simp [reformedOnset, hk_prev]

private lemma reformedOnset_of_ne {N n : ℕ} (hn : 3 ≤ n) (k : Fin n) (a : Rhythm N n)
    {i : Fin n} (hi : i ≠ k) : reformedOnset hn k a i = a.onset i := by
  dsimp only [reformedOnset]; simp only [hi, ↓reduceIte]
  split_ifs with h1 h2 <;> [subst h1; subst h2; skip] <;> rfl

/-- Splicing $ref(a_{k-_n 1}, a_k, a_{k+_n 1})$ into $\boldsymbol{a} \in \mathbf{R}_N^n$ preserves
positive cyclic differences. -/
lemma reformationMap_pos_diff {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    ∀ j : Fin n,
      0 < (reformedOnset hn A.1 A.2 j - reformedOnset hn A.1 A.2 (addInt j (-1))).val := by
  let k := A.1; let a := A.2; let c := tripleRef (subtripleRhythm hn a k)
  have hk_prev_ne : addInt k (-1) ≠ k := addInt_neg_one_ne_self (by omega) k
  have hk_succ_ne : addInt k 1 ≠ k := addInt_one_ne_self (by omega) k
  intro j
  by_cases hj_k : j = k
  · subst hj_k
    rw [reformedOnset_self hn k a, reformedOnset_of_ne hn k a hk_prev_ne]
    have hp1 : addInt (1 : Fin 3) (-1) = 0 := by decide
    simpa [c, hp1] using c.sub_prev_pos 1
  · by_cases hj_succ : j = addInt k 1
    · subst hj_succ
      rw [addInt_succ_prev, reformedOnset_of_ne hn k a hk_succ_ne, reformedOnset_self hn k a]
      have hp2 : addInt (2 : Fin 3) (-1) = 1 := by decide
      simpa [c, hp2] using c.sub_prev_pos 2
    · have hj_prev_ne : addInt j (-1) ≠ k := fun h ↦
        hj_succ (by simpa [addInt_add] using congrArg (fun x ↦ addInt x 1) h)
      rw [reformedOnset_of_ne hn k a hj_k, reformedOnset_of_ne hn k a hj_prev_ne]
      exact a.sub_prev_pos j

/-- Splicing $ref(a_{k-_n 1}, a_k, a_{k+_n 1})$ into $\boldsymbol{a} \in \mathbf{R}_N^n$ preserves
the cyclic difference sum $N$. -/
lemma reformationMap_sum_sub_eq {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    (∑ j : Fin n,
      ((reformedOnset hn A.1 A.2 j -
        reformedOnset hn A.1 A.2 (addInt j (-1))).val : ℤ)) = (N : ℤ) := by
  let k := A.1; let a := A.2; let sub := subtripleRhythm hn a k; let c := tripleRef sub
  have hk_prev_ne : addInt k (-1) ≠ k := addInt_neg_one_ne_self (by omega) k
  have hk_succ_ne : addInt k 1 ≠ k := addInt_one_ne_self (by omega) k
  rw [sum_eq_of_eq_off_pair (g := fun j ↦ ((a.onset j - a.onset (addInt j (-1))).val : ℤ))
    hk_succ_ne.symm]
  · exact a.sum_sub_eq
  · intro j hj1 hj2
    have hj_prev_ne : addInt j (-1) ≠ k := fun h ↦
      hj2 (by simpa [addInt_add] using congrArg (fun x ↦ addInt x 1) h)
    rw [reformedOnset_of_ne hn k a hj1, reformedOnset_of_ne hn k a hj_prev_ne]
  · have hc_sum := c.sum_sub_eq; have hsub_sum := sub.sum_sub_eq
    have hp0 : addInt (0 : Fin 3) (-1) = 2 := by decide
    have hp1 : addInt (1 : Fin 3) (-1) = 0 := by decide
    have hp2 : addInt (2 : Fin 3) (-1) = 1 := by decide
    rw [sum_fin_three, hp0, hp1, hp2] at hc_sum hsub_sum
    have hc0 : c.onset 0 = sub.onset 0 := rfl
    have hc2 : c.onset 2 = sub.onset 2 := rfl
    rw [hc0, hc2] at hc_sum
    rw [addInt_succ_prev, reformedOnset_self hn k a, reformedOnset_of_ne hn k a hk_prev_ne,
      reformedOnset_of_ne hn k a hk_succ_ne]
    have hg0k : a.onset k - a.onset (addInt k (-1)) = sub.onset 1 - sub.onset 0 := rfl
    have hg0k1 : a.onset (addInt k 1) - a.onset k = sub.onset 2 - sub.onset 1 := rfl
    have hck : discreteAvg (a.onset (addInt k (-1))) (a.onset (addInt k 1)) = c.onset 1 := rfl
    have hs0 : a.onset (addInt k (-1)) = sub.onset 0 := rfl
    have hs2 : a.onset (addInt k 1) = sub.onset 2 := rfl
    rw [hg0k, hg0k1, hck, hs0, hs2]; linarith

/-- The reformation map $Ref : m\mathbf{R}_N^n \to m\mathbf{R}_N^n$ for $3 \le n$, advancing the
marker $k \mapsto k +_n 1$ and replacing $(a_{k-_n 1}, a_k, a_{k+_n 1})$ by
$ref(a_{k-_n 1}, a_k, a_{k+_n 1})$ while leaving all other onsets unchanged. -/
def reformationMap {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) : MarkedRhythm N n :=
  (addInt A.1 1,
    Rhythm.mkOfPosDiff (reformedOnset hn A.1 A.2)
      (reformationMap_pos_diff hn A) (reformationMap_sum_sub_eq hn A))

/-- Definitional unfolding of `Papers.arxiv_2209_02868.reformationMap` in terms of its marker
and onsets. -/
lemma reformationMap_def {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    (reformationMap hn A).1 = addInt A.1 1 ∧
      ∀ i : Fin n, (reformationMap hn A).2.onset i = reformedOnset hn A.1 A.2 i :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma reformationMap_fst {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    (reformationMap hn A).1 = addInt A.1 1 := rfl

@[simp, grind =]
lemma reformationMap_snd_onset_self {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    (reformationMap hn A).2.onset A.1 =
      discreteAvg (A.2.onset (addInt A.1 (-1))) (A.2.onset (addInt A.1 1)) :=
  reformedOnset_self hn A.1 A.2

/-- The reformation map leaves every non-marked onset $i \neq k$ unchanged. -/
lemma reformationMap_snd_onset_of_ne {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n)
    {i : Fin n} (hi : i ≠ A.1) : (reformationMap hn A).2.onset i = A.2.onset i :=
  reformedOnset_of_ne hn A.1 A.2 hi

/-- Initial marked rhythm $\boldsymbol{A} = (0, (0, 1, 2)) \in m\mathbf{R}_8^3$. -/
def exampleMarkedRhythm83 : MarkedRhythm 8 3 :=
  (0, Rhythm.mkOfPosDiff (fun i ↦ if i = 0 then 0 else if i = 1 then 1 else 2)
    (by decide) (by decide))

/-- First iterate $\boldsymbol{A}^{(1)} = (1, (5, 1, 2)) \in m\mathbf{R}_8^3$ under $Ref$. -/
def exampleMarkedRhythm83One : MarkedRhythm 8 3 :=
  (1, Rhythm.mkOfPosDiff (fun i ↦ if i = 0 then 5 else if i = 1 then 1 else 2)
    (by decide) (by decide))

/-- Second iterate $\boldsymbol{A}^{(2)} = (2, (5, 7, 2)) \in m\mathbf{R}_8^3$ under $Ref$. -/
def exampleMarkedRhythm83Two : MarkedRhythm 8 3 :=
  (2, Rhythm.mkOfPosDiff (fun i ↦ if i = 0 then 5 else if i = 1 then 7 else 2)
    (by decide) (by decide))

/-- Applying `Papers.arxiv_2209_02868.reformationMap` once to $\boldsymbol{A} = (0, (0, 1, 2))
\in m\mathbf{R}_8^3$ yields $\boldsymbol{A}^{(1)} = (1, (5, 1, 2))$. -/
theorem reformationMap_exampleMarkedRhythm83 :
    reformationMap (by decide) exampleMarkedRhythm83 = exampleMarkedRhythm83One := by
  apply Prod.ext
  · decide
  · apply Rhythm.ext; funext i
    rcases fin_three_cases i with rfl | rfl | rfl
    · have h := reformationMap_snd_onset_self (by decide) exampleMarkedRhythm83
      change (reformationMap (by decide) exampleMarkedRhythm83).2.onset 0 = _ at h
      rw [h, discreteAvg_eq_addInt_ediv]; decide
    · rw [reformationMap_snd_onset_of_ne (by decide) exampleMarkedRhythm83 (by decide)]; rfl
    · rw [reformationMap_snd_onset_of_ne (by decide) exampleMarkedRhythm83 (by decide)]; rfl

/-- Applying `Papers.arxiv_2209_02868.reformationMap` twice to $\boldsymbol{A} = (0, (0, 1, 2))
\in m\mathbf{R}_8^3$ yields $\boldsymbol{A}^{(2)} = (2, (5, 7, 2))$. -/
theorem reformationMap_iterate_two_exampleMarkedRhythm83 :
    (reformationMap (by decide))^[2] exampleMarkedRhythm83 = exampleMarkedRhythm83Two := by
  rw [Function.iterate_succ_apply', Function.iterate_one, reformationMap_exampleMarkedRhythm83]
  apply Prod.ext
  · decide
  · apply Rhythm.ext; funext i
    rcases fin_three_cases i with rfl | rfl | rfl
    · rw [reformationMap_snd_onset_of_ne (by decide) exampleMarkedRhythm83One (by decide)]; rfl
    · have h := reformationMap_snd_onset_self (by decide) exampleMarkedRhythm83One
      change (reformationMap (by decide) exampleMarkedRhythm83One).2.onset 1 = _ at h
      rw [h, discreteAvg_eq_addInt_ediv]; decide
    · rw [reformationMap_snd_onset_of_ne (by decide) exampleMarkedRhythm83One (by decide)]; rfl

/-- Equivariance of `Papers.arxiv_2209_02868.reformationMap` with respect to
`Papers.arxiv_2209_02868.markedTranslate`. -/
@[simp, grind =]
theorem reformationMap_markedTranslate {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    reformationMap hn (markedTranslate A) = markedTranslate (reformationMap hn A) := by
  apply Prod.ext
  · simp
  · apply Rhythm.ext; funext i
    by_cases hi : i = A.1
    · subst hi
      have h1 := reformationMap_snd_onset_self hn (markedTranslate A)
      simp only [markedTranslate_fst, markedTranslate_snd, rhythmTranslate_onset,
        discreteAvg_addInt_one] at h1
      rw [h1]; simp
    · rw [reformationMap_snd_onset_of_ne hn (markedTranslate A) hi, markedTranslate_snd,
        rhythmTranslate_onset, markedTranslate_snd, rhythmTranslate_onset,
        reformationMap_snd_onset_of_ne hn A hi]

/-- Functional commutation relation $Ref \circ mtr = mtr \circ Ref$. -/
theorem reformationMap_comp_markedTranslate {N n : ℕ} (hn : 3 ≤ n) :
    reformationMap (N := N) hn ∘ markedTranslate = markedTranslate ∘ reformationMap hn :=
  funext (reformationMap_markedTranslate hn)

end ReformationMap

/-! ### §1.3 Descent of $Ref$ to $m\mathbf{D}_N^n$: deformation map $Def$ and semiconjugacy -/

section DeformationMap

/-- Bound $\lfloor (d_k +_N d_{k+_n 1}) / 2 \rfloor < N$ for $d \in \mathbf{D}_N^n$ ($3 \le n$). -/
lemma floor_adjacent_div_two_toNat_lt {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    ⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋.toNat < N := by
  have hadj_lt := d.adjacent_sum_lt hn k
  have hadj_val := d.val_add_adjacent hn k
  have hfl : ⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋ =
      (((d.entry k + d.entry (addInt k 1)).val : ℤ)) / 2 := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
  omega

/-- Bound $\lceil (d_k +_N d_{k+_n 1}) / 2 \rceil < N$ for $d \in \mathbf{D}_N^n$ ($3 \le n$). -/
lemma ceil_adjacent_div_two_toNat_lt {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    ⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉.toNat < N := by
  have hadj_lt := d.adjacent_sum_lt hn k
  have hadj_val := d.val_add_adjacent hn k
  have hcl : ⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉ =
      ((((d.entry k + d.entry (addInt k 1)).val : ℤ)) + 1) / 2 := by
    rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
  omega

private lemma coe_floor_adjacent_toNat {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    (⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋.toNat : ℤ) =
      ⌊((((d.entry k).val : ℤ) + ((d.entry (addInt k 1)).val : ℤ) : ℚ) / 2)⌋ := by
  have hadj_val := d.val_add_adjacent hn k
  have hfl : ⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋ =
      (((d.entry k + d.entry (addInt k 1)).val : ℤ)) / 2 := by
    rw [← Int.cast_natCast, rat_floor_intCast_div_two]
  rw [Int.toNat_of_nonneg (by omega), hadj_val]; push_cast; rfl

private lemma coe_ceil_adjacent_toNat {N n : ℕ} (hn : 3 ≤ n) (d : RhythmDiff N n) (k : Fin n) :
    (⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉.toNat : ℤ) =
      ⌈((((d.entry k).val : ℤ) + ((d.entry (addInt k 1)).val : ℤ) : ℚ) / 2)⌉ := by
  have hadj_val := d.val_add_adjacent hn k
  have hcl : ⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉ =
      ((((d.entry k + d.entry (addInt k 1)).val : ℤ)) + 1) / 2 := by
    rw [← Int.cast_natCast, rat_ceil_intCast_div_two]
  rw [Int.toNat_of_nonneg (by omega), hadj_val]; push_cast; rfl

/-- Deformed difference entry tuple replacing $(d_k, d_{k+_n 1})$ by
$(\lfloor (d_k +_N d_{k+_n 1}) / 2 \rfloor, \lceil (d_k +_N d_{k+_n 1}) / 2 \rceil)$. -/
def deformedEntry {N n : ℕ} (hn : 3 ≤ n) (k : Fin n) (d : RhythmDiff N n) (i : Fin n) : Fin N :=
  if i = k then ⟨⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋.toNat,
    floor_adjacent_div_two_toNat_lt hn d k⟩
  else if i = addInt k 1 then ⟨⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉.toNat,
    ceil_adjacent_div_two_toNat_lt hn d k⟩
  else d.entry i

/-- Positivity of entries after applying the adjacent floor and ceiling split on
$\mathbf{D}_N^n$. -/
lemma deformationMap_entry_pos {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    ∀ i : Fin n, 0 < (deformedEntry hn D.1 D.2 i).val := by
  rcases D with ⟨k, d⟩
  have hd_k := d.entry_pos k
  have hd_k1 := d.entry_pos (addInt k 1)
  have hadj_val := d.val_add_adjacent hn k
  intro i
  dsimp only [deformedEntry]
  split_ifs with h1 h2
  · have hfl : ⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋ =
        (((d.entry k).val : ℤ) + ((d.entry (addInt k 1)).val : ℤ)) / 2 := by
      rw [hadj_val, ← Int.cast_natCast, rat_floor_intCast_div_two]; push_cast; rfl
    change 0 < ⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋.toNat
    rw [hfl]
    omega
  · have hcl : ⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉ =
        (((d.entry k).val : ℤ) + ((d.entry (addInt k 1)).val : ℤ) + 1) / 2 := by
      rw [hadj_val, ← Int.cast_natCast, rat_ceil_intCast_div_two]; push_cast; rfl
    change 0 < ⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉.toNat
    rw [hcl]
    omega
  · exact d.entry_pos i

/-- Preservation of entry sum $N$ under the adjacent floor and ceiling split on
$\mathbf{D}_N^n$. -/
lemma deformationMap_sum_entry_eq {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    (∑ i : Fin n, ((deformedEntry hn D.1 D.2 i).val : ℤ)) = (N : ℤ) := by
  rcases D with ⟨k, d⟩
  have hk_ne_succ : k ≠ addInt k 1 := (addInt_one_ne_self (by omega) k).symm
  rw [sum_eq_of_eq_off_pair (g := fun i ↦ ((d.entry i).val : ℤ)) hk_ne_succ]
  · exact d.sum_entry_eq
  · intro i hi1 hi2
    simp only [deformedEntry, hi1, hi2, ↓reduceIte]
  · have he_k := coe_floor_adjacent_toNat hn d k
    have he_k1 := coe_ceil_adjacent_toNat hn d k
    simp only [deformedEntry, hk_ne_succ.symm, ↓reduceIte]
    change (⌊((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌋.toNat : ℤ) +
      (⌈((d.entry k + d.entry (addInt k 1)).val : ℚ) / 2⌉.toNat : ℤ) = _
    rw [he_k, he_k1, ← Int.cast_add, floor_add_ceil_intCast_div_two]

/-- The deformation map $Def : m\mathbf{D}_N^n \to m\mathbf{D}_N^n$ for $3 \le n$, advancing the
marker $k \mapsto k +_n 1$ and replacing $(d_k, d_{k+_n 1})$ by
$(\lfloor (d_k +_N d_{k+_n 1}) / 2 \rfloor, \lceil (d_k +_N d_{k+_n 1}) / 2 \rceil)$ while fixing
all other entries. -/
def deformationMap {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) : MarkedDiff N n :=
  (addInt D.1 1,
    { entry := deformedEntry hn D.1 D.2
      entry_pos := deformationMap_entry_pos hn D
      sum_entry_eq := deformationMap_sum_entry_eq hn D })

/-- Definitional unfolding of `Papers.arxiv_2209_02868.deformationMap` in terms of its marker
and entries. -/
lemma deformationMap_def {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    (deformationMap hn D).1 = addInt D.1 1 ∧
      ∀ i : Fin n, (deformationMap hn D).2.entry i = deformedEntry hn D.1 D.2 i :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
lemma deformationMap_fst {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    (deformationMap hn D).1 = addInt D.1 1 := rfl

/-- Integer value of the marked coordinate $k$ after applying
`Papers.arxiv_2209_02868.deformationMap`. -/
lemma coe_deformationMap_snd_entry_self {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    (((deformationMap hn D).2.entry D.1).val : ℤ) =
      ⌊((((D.2.entry D.1).val : ℤ) + ((D.2.entry (addInt D.1 1)).val : ℤ) : ℚ) / 2)⌋ := by
  simpa [deformationMap, deformedEntry] using coe_floor_adjacent_toNat hn D.2 D.1

/-- Integer value of the successor coordinate $k +_n 1$ after applying
`Papers.arxiv_2209_02868.deformationMap`. -/
lemma coe_deformationMap_snd_entry_succ {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n) :
    (((deformationMap hn D).2.entry (addInt D.1 1)).val : ℤ) =
      ⌈((((D.2.entry D.1).val : ℤ) + ((D.2.entry (addInt D.1 1)).val : ℤ) : ℚ) / 2)⌉ := by
  have hk_succ_ne : addInt D.1 1 ≠ D.1 := addInt_one_ne_self (by omega) D.1
  simpa [deformationMap, deformedEntry, hk_succ_ne] using coe_ceil_adjacent_toNat hn D.2 D.1

/-- Coordinates outside $\{k, k +_n 1\}$ are fixed by
`Papers.arxiv_2209_02868.deformationMap`. -/
lemma deformationMap_snd_entry_of_ne {N n : ℕ} (hn : 3 ≤ n) (D : MarkedDiff N n)
    {i : Fin n} (hi1 : i ≠ D.1) (hi2 : i ≠ addInt D.1 1) :
    (deformationMap hn D).2.entry i = D.2.entry i := by
  simp only [deformationMap, deformedEntry, hi1, hi2, ↓reduceIte]

/-- Semiconjugacy $\Delta(Ref(\boldsymbol{A})) = Def(\Delta(\boldsymbol{A}))$ between the
reformation map on marked rhythms and the deformation map on marked differences. -/
@[simp, grind =]
theorem markedDiff_reformationMap {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    markedDiff (reformationMap hn A) = deformationMap hn (markedDiff A) := by
  let k := A.1; let a := A.2
  have hk_prev_ne : addInt k (-1) ≠ k := addInt_neg_one_ne_self (by omega) k
  have hk_succ_ne : addInt k 1 ≠ k := addInt_one_ne_self (by omega) k
  have hspan := adjacent_span_val hn a k
  apply Prod.ext
  · simp
  · apply RhythmDiff.ext; funext i
    by_cases hi1 : i = k
    · subst hi1; apply Fin.ext
      have hdef := coe_deformationMap_snd_entry_self hn (markedDiff A)
      simp only [markedDiff_fst, markedDiff_snd] at hdef
      rw [← Nat.cast_inj (R := ℤ), markedDiff_snd, rhythmDiff_entry,
        reformationMap_snd_onset_self hn A, reformationMap_snd_onset_of_ne hn A hk_prev_ne,
        coe_discreteAvg_sub_left, hspan, hdef]
      push_cast; rfl
    · by_cases hi2 : i = addInt k 1
      · subst hi2; apply Fin.ext
        have hdef := coe_deformationMap_snd_entry_succ hn (markedDiff A)
        simp only [markedDiff_fst, markedDiff_snd] at hdef
        rw [← Nat.cast_inj (R := ℤ), markedDiff_snd, rhythmDiff_entry, addInt_succ_prev,
          reformationMap_snd_onset_of_ne hn A hk_succ_ne, reformationMap_snd_onset_self hn A,
          coe_sub_discreteAvg_right, hspan, hdef]
        push_cast; rfl
      · have hi_prev_ne : addInt i (-1) ≠ k := fun h ↦
          hi2 (by simpa [addInt_add] using congrArg (fun x ↦ addInt x 1) h)
        rw [markedDiff_snd, rhythmDiff_entry, reformationMap_snd_onset_of_ne hn A hi1,
          reformationMap_snd_onset_of_ne hn A hi_prev_ne,
          deformationMap_snd_entry_of_ne hn (markedDiff A) hi1 hi2]
        rfl

/-- Functional semiconjugacy $\Delta \circ Ref = Def \circ \Delta$. -/
theorem markedDiff_comp_reformationMap {N n : ℕ} (hn : 3 ≤ n) :
    markedDiff ∘ reformationMap (N := N) hn = deformationMap hn ∘ markedDiff :=
  funext (markedDiff_reformationMap hn)

end DeformationMap

/-! ### §1.4 Finite dynamical systems and quasi-smoothness -/

section QuasiSmoothness

/-- A marked rhythm $\boldsymbol{A} \in m\mathbf{R}_N^n$ is quasi-smooth if it is a periodic point
of `Papers.arxiv_2209_02868.reformationMap`. -/
def IsQuasiSmoothMarked {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) : Prop :=
  A ∈ Function.periodicPts (reformationMap hn)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.IsQuasiSmoothMarked`. -/
lemma isQuasiSmoothMarked_def {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    IsQuasiSmoothMarked hn A = (A ∈ Function.periodicPts (reformationMap hn)) := rfl

@[simp, grind =]
lemma isQuasiSmoothMarked_iff_mem_periodicPts {N n : ℕ} (hn : 3 ≤ n) (A : MarkedRhythm N n) :
    IsQuasiSmoothMarked hn A ↔ A ∈ Function.periodicPts (reformationMap hn) := Iff.rfl

/-- A rhythm $\boldsymbol{a} \in \mathbf{R}_N^n$ is quasi-smooth if there exists a marker
$k \in \mathrm{Fin}\; n$ such that $\iota_k(\boldsymbol{a})$ is quasi-smooth as a marked rhythm. -/
def IsQuasiSmooth {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) : Prop :=
  ∃ k : Fin n, IsQuasiSmoothMarked hn (markInclusion k a)

/-- Definitional unfolding of `Papers.arxiv_2209_02868.IsQuasiSmooth`. -/
lemma isQuasiSmooth_def {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    IsQuasiSmooth hn a = (∃ k : Fin n, IsQuasiSmoothMarked hn (markInclusion k a)) := rfl

@[simp, grind =]
lemma isQuasiSmooth_iff_exists {N n : ℕ} (hn : 3 ≤ n) (a : Rhythm N n) :
    IsQuasiSmooth hn a ↔ ∃ k : Fin n, IsQuasiSmoothMarked hn (markInclusion k a) := Iff.rfl

end QuasiSmoothness

end Papers.arxiv_2209_02868
