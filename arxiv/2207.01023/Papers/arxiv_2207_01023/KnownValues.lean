module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirko Horňák, "On the achromatic number of
   the Cartesian product of two complete graphs", arXiv:2207.01023,
   https://arxiv.org/abs/2207.01023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_01023.KnownValuesSmall
public import Papers.arxiv_2207_01023.KnownValuesFive
public import Papers.arxiv_2207_01023.KnownValuesSix
public import Papers.arxiv_2207_01023.MainTheorem

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summary of Known Values, Small-`p` Limits, and Witnesses for `arXiv:2207.01023`

Combines all six parts of Theorem 1, records the trivial $p = 1$ identity
$\mathrm{achr}(K_1 \square K_q) = q$, verifies the explicit asymptotic limits
$l_p = \lim_{q \to \infty} \mathrm{achr}(K_p \square K_q) / q$ for $1 \le p \le 6$ discussed in
Section 4, and provides unconditional non-vacuity witnesses for the auxiliary lemmas from Mirko
Horňák, *"On the achromatic number of the Cartesian product of two complete graphs"*
(`arXiv:2207.01023`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_01023.completeGraphBoxProdOneLeftIso`: graph isomorphism
  $K_1 \square K_q \simeq_g K_q$.
- `Papers.arxiv_2207_01023.achrCompleteProd_one_left`: $\mathrm{achr}(K_1 \square K_q) = q$.
- `Papers.arxiv_2207_01023.theorem_known_part5_mod`: congruence form of Part 5
  ($q \equiv 1 \pmod 2$).
- `Papers.arxiv_2207_01023.theorem_known_part6_mod`: congruence form of Part 6
  ($q \equiv 0 \pmod 2$).
- `Papers.arxiv_2207_01023.theorem_known`: combined statement of Theorem 1.
- `Papers.arxiv_2207_01023.limit_p1` .. `Papers.arxiv_2207_01023.limit_p6`,
  `Papers.arxiv_2207_01023.theorem_known_limits`: exact limits $l_1 = l_2 = 1$,
  $l_3 = 3/2$, $l_4 = 5/3$, $l_5 = 9/5$, and $l_6 = 2$ for $1 \le p \le 6$ (supporting Conjecture
  1).
- `Papers.arxiv_2207_01023.lemma_opt_nonvacuity`,
  `Papers.arxiv_2207_01023.lemma_plus_one_nonvacuity`,
  `Papers.arxiv_2207_01023.lemma_fppl_nonvacuity`: unconditional non-vacuity witnesses.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (`main.tex:59`): `completeGraphBoxProdOneLeftIso`, `achrCompleteProd_one_left`.
- Theorem 1 (`\label{known}`, `main.tex:61-73`): `theorem_known_part5_mod`,
  `theorem_known_part6_mod`, `theorem_known`.
- Section 4 (`main.tex:314-315`): `limit_p1` .. `limit_p6`, `theorem_known_limits`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_01023

/-! ### 1. The $p = 1$ Identity and Combined Theorem 1 -/

/-- The Cartesian product $K_1 \square K_q$ is isomorphic to $K_q$. -/
def completeGraphBoxProdOneLeftIso (q : ℕ) :
    completeGraphBoxProd 1 q ≃g SimpleGraph.completeGraph (Fin q) where
  toFun p := p.2
  invFun j := (0, j)
  left_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases i
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁
    fin_cases i₂
    change (SimpleGraph.completeGraph (Fin q)).Adj j₁ j₂ ↔
      (SimpleGraph.completeGraph (Fin 1) □ SimpleGraph.completeGraph (Fin q)).Adj
        (0, j₁) (0, j₂)
    simp [SimpleGraph.boxProd_adj]

/-- Exact formula $\mathrm{achr}(K_1 \square K_q) = q$ for all `q : ℕ`. -/
theorem achrCompleteProd_one_left (q : ℕ) : achrCompleteProd 1 q = q := by
  rw [achrCompleteProd_def, (completeGraphBoxProdOneLeftIso q).achromaticNumber_eq,
    SimpleGraph.completeGraph_eq_top, SimpleGraph.achromaticNumber_top, Fintype.card_fin]
  simp

/-- If `41 ≤ q` and `q ≡ 1 [MOD 2]`, then `achrCompleteProd 6 q = 2 * q + 3`. -/
theorem theorem_known_part5_mod {q : ℕ} (hq : 41 ≤ q) (hmod : q ≡ 1 [MOD 2]) :
    achrCompleteProd 6 q = 2 * q + 3 := by
  have hodd : Odd q := Nat.odd_iff.mpr (by simpa [Nat.ModEq] using hmod)
  exact theorem_known_part5 hq hodd

/-- If `42 ≤ q` and `q ≡ 0 [MOD 2]`, then `achrCompleteProd 6 q = 2 * q + 4`. -/
theorem theorem_known_part6_mod {q : ℕ} (hq : 42 ≤ q) (hmod : q ≡ 0 [MOD 2]) :
    achrCompleteProd 6 q = 2 * q + 4 := by
  have heven : Even q := Nat.even_iff.mpr (by simpa [Nat.ModEq] using hmod)
  exact theorem_known_part6 hq heven

/-- Exact values of `achrCompleteProd p q` for `p ∈ {2, 3, 4, 5, 6}` above the corresponding
thresholds. -/
theorem theorem_known :
    (∀ q : ℕ, 3 ≤ q → achrCompleteProd 2 q = q + 1) ∧
    (∀ q : ℕ, 4 ≤ q → achrCompleteProd 3 q = (3 * q) / 2) ∧
    (∀ q : ℕ, 25 ≤ q → achrCompleteProd 4 q = (5 * q) / 3) ∧
    (∀ q : ℕ, 43 ≤ q → achrCompleteProd 5 q = (9 * q) / 5) ∧
    (∀ q : ℕ, 41 ≤ q → q ≡ 1 [MOD 2] → achrCompleteProd 6 q = 2 * q + 3) ∧
    (∀ q : ℕ, 42 ≤ q → q ≡ 0 [MOD 2] → achrCompleteProd 6 q = 2 * q + 4) :=
  ⟨fun _ hq ↦ theorem_known_part1 hq,
   fun _ hq ↦ theorem_known_part2 hq,
   fun _ hq ↦ theorem_known_part3 hq,
   fun _ hq ↦ theorem_known_part4 hq,
   fun _ hq hm ↦ theorem_known_part5_mod hq hm,
   fun _ hq hm ↦ theorem_known_part6_mod hq hm⟩

/-! ### 2. Asymptotic Limits $l_1, \dots, l_6$ (Section 4) -/

/-- Exact asymptotic limit $l_1 = \lim_{q \to \infty} \mathrm{achr}(K_1 \square K_q) / q = 1$. -/
theorem limit_p1 :
    Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 1 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with q hq
  have hq_pos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [achrCompleteProd_one_left q, div_self hq_pos]

/-- Exact asymptotic limit $l_2 = \lim_{q \to \infty} \mathrm{achr}(K_2 \square K_q) / q = 1$. -/
theorem limit_p2 :
    Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 2 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hlim : Filter.Tendsto (fun q : ℕ ↦ (1 : ℝ) + (1 : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((1 : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with q hq
  have hq_pos : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [theorem_known_part1 hq]
  push_cast
  field_simp

/-- Exact asymptotic limit $l_3 = \lim_{q \to \infty} \mathrm{achr}(K_3 \square K_q) / q = 3/2$. -/
theorem limit_p3 :
    Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 3 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((3 : ℝ) / 2)) := by
  have hlo : Filter.Tendsto (fun q : ℕ ↦ (3 : ℝ) / 2 - ((1 : ℝ) / 2) / (q : ℝ))
      Filter.atTop (nhds ((3 : ℝ) / 2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ((1 : ℝ) / 2))
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 4] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 3 * q - 1 ≤ 2 * ((3 * q) / 2) := by omega
    have hreal : (3 : ℝ) * (q : ℝ) - 1 ≤ 2 * (achrCompleteProd 3 q : ℝ) := by
      rw [theorem_known_part2 hq]
      have : ((3 * q - 1 : ℕ) : ℝ) ≤ ((2 * ((3 * q) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hrew : (3 : ℝ) / 2 - ((1 : ℝ) / 2) / (q : ℝ) =
        ((3 : ℝ) * (q : ℝ) - 1) / (2 * (q : ℝ)) := by
      field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 4] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 2 * ((3 * q) / 2) ≤ 3 * q := by omega
    have hreal : 2 * (achrCompleteProd 3 q : ℝ) ≤ 3 * (q : ℝ) := by
      rw [theorem_known_part2 hq]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hq_pos (by positivity)]
    nlinarith

/-- Exact asymptotic limit $l_4 = \lim_{q \to \infty} \mathrm{achr}(K_4 \square K_q) / q = 5/3$. -/
theorem limit_p4 :
    Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 4 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((5 : ℝ) / 3)) := by
  have hlo : Filter.Tendsto (fun q : ℕ ↦ (5 : ℝ) / 3 - ((2 : ℝ) / 3) / (q : ℝ))
      Filter.atTop (nhds ((5 : ℝ) / 3 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ((2 : ℝ) / 3))
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 25] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 5 * q - 2 ≤ 3 * ((5 * q) / 3) := by omega
    have hreal : (5 : ℝ) * (q : ℝ) - 2 ≤ 3 * (achrCompleteProd 4 q : ℝ) := by
      rw [theorem_known_part3 hq]
      have : ((5 * q - 2 : ℕ) : ℝ) ≤ ((3 * ((5 * q) / 3) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hrew : (5 : ℝ) / 3 - ((2 : ℝ) / 3) / (q : ℝ) =
        ((5 : ℝ) * (q : ℝ) - 2) / (3 * (q : ℝ)) := by
      field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 25] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 3 * ((5 * q) / 3) ≤ 5 * q := by omega
    have hreal : 3 * (achrCompleteProd 4 q : ℝ) ≤ 5 * (q : ℝ) := by
      rw [theorem_known_part3 hq]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hq_pos (by positivity)]
    nlinarith

/-- Exact asymptotic limit $l_5 = \lim_{q \to \infty} \mathrm{achr}(K_5 \square K_q) / q = 9/5$. -/
theorem limit_p5 :
    Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 5 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((9 : ℝ) / 5)) := by
  have hlo : Filter.Tendsto (fun q : ℕ ↦ (9 : ℝ) / 5 - ((4 : ℝ) / 5) / (q : ℝ))
      Filter.atTop (nhds ((9 : ℝ) / 5 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat ((4 : ℝ) / 5))
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 43] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 9 * q - 4 ≤ 5 * ((9 * q) / 5) := by omega
    have hreal : (9 : ℝ) * (q : ℝ) - 4 ≤ 5 * (achrCompleteProd 5 q : ℝ) := by
      rw [theorem_known_part4 hq]
      have : ((9 * q - 4 : ℕ) : ℝ) ≤ ((5 * ((9 * q) / 5) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      exact this
    have hrew : (9 : ℝ) / 5 - ((4 : ℝ) / 5) / (q : ℝ) =
        ((9 : ℝ) * (q : ℝ) - 4) / (5 * (q : ℝ)) := by
      field_simp
    rw [hrew, div_le_div_iff₀ (by positivity) hq_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 43] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 5 * ((9 * q) / 5) ≤ 9 * q := by omega
    have hreal : 5 * (achrCompleteProd 5 q : ℝ) ≤ 9 * (q : ℝ) := by
      rw [theorem_known_part4 hq]
      exact_mod_cast hnat
    rw [div_le_div_iff₀ hq_pos (by positivity)]
    nlinarith

/-- Exact asymptotic limit $l_6 = \lim_{q \to \infty} \mathrm{achr}(K_6 \square K_q) / q = 2$. -/
theorem limit_p6 :
    Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 6 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds (2 : ℝ)) := by
  have hlo : Filter.Tendsto (fun q : ℕ ↦ (2 : ℝ) + (3 : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((2 : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (3 : ℝ))
  have hhi : Filter.Tendsto (fun q : ℕ ↦ (2 : ℝ) + (4 : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((2 : ℝ) + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  rw [add_zero] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 42] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : 2 * q + 3 ≤ achrCompleteProd 6 q := by
      rcases Nat.even_or_odd q with hev | hodd
      · rw [theorem_known_part6 hq hev]
        omega
      · rw [theorem_known_part5 (by omega) hodd]
    have hreal : 2 * (q : ℝ) + 3 ≤ (achrCompleteProd 6 q : ℝ) := by exact_mod_cast hnat
    rw [add_div' _ _ _ hq_pos.ne', div_le_div_iff₀ hq_pos hq_pos]
    nlinarith
  · filter_upwards [Filter.eventually_ge_atTop 42] with q hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hnat : achrCompleteProd 6 q ≤ 2 * q + 4 := by
      rcases Nat.even_or_odd q with hev | hodd
      · rw [theorem_known_part6 hq hev]
      · rw [theorem_known_part5 (by omega) hodd]
        omega
    have hreal : (achrCompleteProd 6 q : ℝ) ≤ 2 * (q : ℝ) + 4 := by exact_mod_cast hnat
    rw [add_div' _ _ _ hq_pos.ne', div_le_div_iff₀ hq_pos hq_pos]
    nlinarith

/-- Combined summary of the exact rational limits $l_1 = l_2 = 1$, $l_3 = 3/2$, $l_4 = 5/3$,
$l_5 = 9/5$, and $l_6 = 2$ for $1 \le p \le 6$. -/
theorem theorem_known_limits :
    (Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 1 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds (1 : ℝ))) ∧
    (Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 2 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds (1 : ℝ))) ∧
    (Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 3 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((3 : ℝ) / 2))) ∧
    (Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 4 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((5 : ℝ) / 3))) ∧
    (Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 5 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds ((9 : ℝ) / 5))) ∧
    (Filter.Tendsto (fun q : ℕ ↦ (achrCompleteProd 6 q : ℝ) / (q : ℝ))
      Filter.atTop (nhds (2 : ℝ))) :=
  ⟨limit_p1, limit_p2, limit_p3, limit_p4, limit_p5, limit_p6⟩

/-! ### 3. Non-Vacuity Witnesses for Auxiliary Lemmas -/

private def optWitnessMatrix : Fin 2 → Fin 3 → Fin 4
  | 0, 0 => 0
  | 0, 1 => 1
  | 0, 2 => 2
  | 1, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 0

/-- Unconditional non-vacuity witness for `lemma_opt` at `p = 2`, `q = 3`, `a = 4`, `l = 1`. -/
theorem lemma_opt_nonvacuity :
    ∃ (p q a l : ℕ) (C : Finset (Fin a)) (M : Fin p → Fin q → Fin a),
      1 ≤ p ∧ p ≤ q ∧ a = achrCompleteProd p q ∧ C.card = a ∧
        M ∈ MatClass p q C ∧ IsMinColorFreq C M l := by
  refine ⟨2, 3, 4, 1, Finset.univ, optWitnessMatrix, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · exact (theorem_known_part1 (q := 3) (by omega)).symm
  · simp
  · rw [mem_matClass_iff]
    refine ⟨fun _ _ ↦ Finset.mem_univ _, ⟨?_, ?_⟩, ?_⟩
    · decide
    · decide
    · intro c₁ _ c₂ _ hne
      have hcov : ∀ x y : Fin 4, x ≠ y →
          (∃ i : Fin 2, ∃ j₁ j₂ : Fin 3,
            optWitnessMatrix i j₁ = x ∧ optWitnessMatrix i j₂ = y) ∨
          (∃ j : Fin 3, ∃ i₁ i₂ : Fin 2,
            optWitnessMatrix i₁ j = x ∧ optWitnessMatrix i₂ j = y) := by
        decide
      exact hcov c₁ c₂ hne
  · rw [isMinColorFreq_iff]
    constructor
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      rw [SimpleGraph.boxMatrixFreq_eq_card]
      decide
    · intro c _
      rw [SimpleGraph.boxMatrixFreq_eq_card]
      revert c
      decide

/-- Unconditional non-vacuity witness for `lemma_fppl` at Fano plane order `r = 2`, `s = 3`. -/
theorem lemma_fppl_nonvacuity :
    ∃ r s : ℕ, IsProjectivePlaneOrder r ∧ r + 1 ≤ s ∧
      (∃ C : Finset ℕ, C.card = (r ^ 2 + r + 1) * s ∧
        (MatStarClass (r ^ 2 + r + 1) ((r + 1) * s) C).Nonempty) ∧
      (r ^ 2 + r + 1) * s ≤ achrCompleteProd (r ^ 2 + r + 1) ((r + 1) * s) :=
  ⟨2, 3, fano_isProjectivePlaneOrder, by omega, lemma_fppl fano_isProjectivePlaneOrder (by omega)⟩

/-- Unconditional non-vacuity witness for `lemma_plus_one` at `p = 7`, `q = 27` (`r = 2`, `s = 9`),
built from `lemma_fppl_part1` and `corollary_even_block`. -/
theorem lemma_plus_one_nonvacuity :
    ∃ (p q a : ℕ) (C : Finset ℕ) (d : ℕ),
      3 ≤ p ∧ 2 * p - 1 ≤ q ∧ a = achrCompleteProd p q ∧ C.card = a ∧
        (MatStarClass p q C).Nonempty ∧ d ∉ C := by
  have hr : IsProjectivePlaneOrder 2 := fano_isProjectivePlaneOrder
  obtain ⟨C, hC, hM⟩ := lemma_fppl_part1 (r := 2) (s := 9) hr (by omega)
  have ha : 63 = achrCompleteProd 7 27 := by
    simpa using (corollary_even_block (r := 2) (s := 9) hr (by omega)).symm
  obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset C
  exact ⟨7, 27, 63, C, d, by omega, by omega, ha, by simpa using hC, hM, hd⟩

end Papers.arxiv_2207_01023
