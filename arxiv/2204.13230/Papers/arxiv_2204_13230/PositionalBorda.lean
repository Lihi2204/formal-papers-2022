module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Connecting Arrow's Theorem,
   voting theory, and the traveling salesperson problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.Arrow

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Positional Voting Methods and Uniqueness of the Borda Count on $\mathbb{ST}_A^n$

This module formalizes positional voting methods `positionalScore` and `positionalWeakOrder`
associated with rank weight vectors `w : Fin n → ℝ`, characterizes Borda-affine weight vectors via
vanishing discrete second differences, and proves Theorem 8 sentence 2 of Saari (2022): for
`3 ≤ n` candidates, the Borda Count is the unique positional voting method (among monotone
non-constant positional rules, or generally satisfying IIA and Weak Pareto) that satisfies Arrow's
conditions on the strongly transitive profile domain $\mathbb{ST}_A^n$, equivalently agreeing with
pairwise majority on $\mathbb{ST}_A^n$.

## Main declarations

* `Papers.arxiv_2204_13230.positionalScore`,
  `Papers.arxiv_2204_13230.positionalWeakOrder`:
  positional voting scores and weak social preference relation induced by rank weights `w`.
* `Papers.arxiv_2204_13230.IsBordaAffineWeights`,
  `Papers.arxiv_2204_13230.IsPosBordaAffineWeights`:
  affine and positive-affine Borda weight predicates `w r = b + a * (n - 1 - r)`.
* `Papers.arxiv_2204_13230.positionalWeakOrder_eq_bordaWeakOrder_of_isPosBordaAffineWeights`,
  `Papers.arxiv_2204_13230.positionalWeakOrder_satisfies_arrow_positive_on_st`:
  positive-affine Borda weights coincide with `bordaWeakOrder` and satisfy Arrow's theorem on
  $\mathbb{ST}_A^n$.
* `Papers.arxiv_2204_13230.isBordaAffineWeights_iff_second_diff_zero`:
  discrete second-difference characterization of Borda-affine weights.
* `Papers.arxiv_2204_13230.positionalWeakOrder_iiaOn_st_iff_isBordaAffineWeights`,
  `Papers.arxiv_2204_13230.positionalWeakOrder_arrow_iff_isPosBordaAffineWeights`,
  `Papers.arxiv_2204_13230.positionalWeakOrder_iia_and_wp_iff_isPosBordaAffineWeights`:
  characterization of the Borda Count as the unique positional method satisfying Arrow's
  conditions (and agreeing with `pairWeakOrder`) on $\mathbb{ST}_A^n$.

## Source correspondence

* Uniqueness of the Borda Count among positional voting methods satisfying Arrow's conditions on
  $\mathbb{ST}_A^n$ (Section 2.1, Theorem 8 sentence 2): `positionalScore`,
  `positionalWeakOrder`, `IsBordaAffineWeights`, `IsPosBordaAffineWeights`,
  `positionalWeakOrder_arrow_iff_isPosBordaAffineWeights`,
  `positionalWeakOrder_iia_and_wp_iff_isPosBordaAffineWeights`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2204_13230

/-! ### 1. Positional Voting Rules and Borda-Affine Weights -/

/-- Positional score of candidate `j` in profile `P` under rank-weight vector `w : Fin n → ℝ`. -/
def positionalScore {N n : ℕ} (w : Fin n → ℝ) (P : Profile N n) (j : Fin n) : ℝ :=
  ∑ v : Fin N, w (ballotRank (P v) j)

theorem positionalScore_def {N n : ℕ} (w : Fin n → ℝ) (P : Profile N n) (j : Fin n) :
    positionalScore w P j = ∑ v : Fin N, w (ballotRank (P v) j) := by rfl

/-- Weak social preference induced by positional voting with weight vector `w`: candidate `i` is
weakly preferred to `j` iff `positionalScore w P j ≤ positionalScore w P i`. -/
def positionalWeakOrder {N n : ℕ} (w : Fin n → ℝ) (P : Profile N n) (i j : Fin n) : Prop :=
  positionalScore w P j ≤ positionalScore w P i

theorem positionalWeakOrder_def {N n : ℕ} (w : Fin n → ℝ) (P : Profile N n) (i j : Fin n) :
    positionalWeakOrder w P i j ↔ positionalScore w P j ≤ positionalScore w P i := Iff.rfl

/-- Strict social preference under positional voting holds iff `score j < score i`. -/
theorem strictOfWeak_positionalWeakOrder_iff {N n : ℕ} (w : Fin n → ℝ) (P : Profile N n)
    (i j : Fin n) :
    strictOfWeak (positionalWeakOrder w P) i j ↔
      positionalScore w P j < positionalScore w P i := by
  rw [strictOfWeak_def, positionalWeakOrder_def, positionalWeakOrder_def]
  exact ⟨fun ⟨_, hnot⟩ => lt_of_not_ge hnot, fun hlt => ⟨le_of_lt hlt, not_le_of_gt hlt⟩⟩

/-- Every positional voting rule produces a weak order on every profile. -/
theorem isWeakOrder_positionalWeakOrder {N n : ℕ} (w : Fin n → ℝ) (P : Profile N n) :
    IsWeakOrder (positionalWeakOrder w P) :=
  ⟨fun i j => le_total (positionalScore w P j) (positionalScore w P i),
    fun _ _ _ hij hjk => le_trans hjk hij⟩

/-- Strictly decreasing positional weights satisfy Weak Pareto unconditionally for `1 ≤ N`. -/
theorem positionalWeakOrder_satisfiesWeakPareto_of_strictAnti {N n : ℕ} {w : Fin n → ℝ}
    (hw : StrictAnti w) (hN : 1 ≤ N) :
    SatisfiesWeakPareto (positionalWeakOrder (N := N) w) := by
  rw [satisfiesWeakPareto_def]
  intro P i j huniv
  have hpt : ∀ v : Fin N, w (ballotRank (P v) j) < w (ballotRank (P v) i) := fun v =>
    hw ((ballotPrefers_iff_rank_lt (P v) i j).mp (huniv v))
  rw [strictOfWeak_positionalWeakOrder_iff, positionalScore_def, positionalScore_def]
  exact Finset.sum_lt_sum (fun v _ => le_of_lt (hpt v))
    ⟨⟨0, hN⟩, Finset.mem_univ _, hpt ⟨0, hN⟩⟩

/-- A weight vector `w : Fin n → ℝ` is Borda-affine if `w r = b + a * (n - 1 - r)` for some
`a b : ℝ`. -/
def IsBordaAffineWeights {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ a b : ℝ, ∀ r : Fin n, w r = b + a * ((n - 1 - (r : ℕ) : ℕ) : ℝ)

theorem isBordaAffineWeights_def {n : ℕ} (w : Fin n → ℝ) :
    IsBordaAffineWeights w ↔
      ∃ a b : ℝ, ∀ r : Fin n, w r = b + a * ((n - 1 - (r : ℕ) : ℕ) : ℝ) := Iff.rfl

/-- A weight vector `w : Fin n → ℝ` is positive Borda-affine if `w r = b + a * (n - 1 - r)` with
`0 < a`. -/
def IsPosBordaAffineWeights {n : ℕ} (w : Fin n → ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ ∀ r : Fin n, w r = b + a * ((n - 1 - (r : ℕ) : ℕ) : ℝ)

theorem isPosBordaAffineWeights_def {n : ℕ} (w : Fin n → ℝ) :
    IsPosBordaAffineWeights w ↔
      ∃ a b : ℝ, 0 < a ∧ ∀ r : Fin n, w r = b + a * ((n - 1 - (r : ℕ) : ℕ) : ℝ) := Iff.rfl

theorem IsPosBordaAffineWeights.isBordaAffineWeights {n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosBordaAffineWeights w) : IsBordaAffineWeights w :=
  let ⟨a, b, _, h⟩ := hw; ⟨a, b, h⟩

/-- For affine weights `w r = b + a * (n - 1 - r)`, the positional score satisfies
`positionalScore w P j = N * b + a * bordaScore P j`. -/
theorem positionalScore_eq_add_mul_bordaScore {N n : ℕ} {w : Fin n → ℝ} {a b : ℝ}
    (hw : ∀ r : Fin n, w r = b + a * ((n - 1 - (r : ℕ) : ℕ) : ℝ))
    (P : Profile N n) (j : Fin n) :
    positionalScore w P j = (N : ℝ) * b + a * bordaScore P j := by
  rw [positionalScore_def, bordaScore_def]
  simp_rw [hw, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

/-- Any positive Borda-affine positional rule induces the exact same weak order as the Borda
Count on all profiles. -/
theorem positionalWeakOrder_eq_bordaWeakOrder_of_isPosBordaAffineWeights {N n : ℕ}
    {w : Fin n → ℝ} (hw : IsPosBordaAffineWeights w) :
    positionalWeakOrder (N := N) w = bordaWeakOrder := by
  obtain ⟨a, b, ha, h⟩ := hw
  funext P i j
  rw [positionalWeakOrder_def, bordaWeakOrder_def,
    positionalScore_eq_add_mul_bordaScore h P i,
    positionalScore_eq_add_mul_bordaScore h P j]
  exact propext ⟨fun hle => le_of_mul_le_mul_left (by linarith) ha,
    fun hle => by have := mul_le_mul_of_nonneg_left hle (le_of_lt ha); linarith⟩

/-- Any positive Borda-affine positional rule agrees with pairwise majority on $\mathbb{ST}_A^n$. -/
theorem positionalWeakOrder_eq_pairWeakOrder_of_mem {N n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosBordaAffineWeights w) {P : Profile N n}
    (hP : profilePairVec P ∈ stronglyTransitiveSubspace n) :
    positionalWeakOrder w P = pairWeakOrder P := by
  rw [positionalWeakOrder_eq_bordaWeakOrder_of_isPosBordaAffineWeights hw,
    bordaWeakOrder_eq_pairWeakOrder_of_mem hP]

/-- Positive Arrow theorem on $\mathbb{ST}_A^n$ for any positive Borda-affine positional rule. -/
theorem positionalWeakOrder_satisfies_arrow_positive_on_st {N n : ℕ} {w : Fin n → ℝ}
    (hw : IsPosBordaAffineWeights w) (hN : 1 ≤ N) :
    let D : Profile N n → Prop := fun P => profilePairVec P ∈ stronglyTransitiveSubspace n
    (∀ P, D P → IsWeakOrder (positionalWeakOrder w P)) ∧
      SatisfiesWeakParetoOn D (positionalWeakOrder w) ∧
      SatisfiesIIAOn D (positionalWeakOrder w) ∧
      (2 ≤ N → Even N ∨ n = 2 → 2 ≤ n →
        ∀ d : Fin N, ¬ IsDictatorOn D (positionalWeakOrder w) d) := by
  rw [positionalWeakOrder_eq_bordaWeakOrder_of_isPosBordaAffineWeights hw]
  exact bordaWeakOrder_satisfies_arrow_positive_on_st hN

/-- Any Borda-affine weight vector (of any slope `a : ℝ`) satisfies IIA on $\mathbb{ST}_A^n$. -/
theorem positionalWeakOrder_satisfiesIIAOn_st_of_isBordaAffineWeights {N n : ℕ} {w : Fin n → ℝ}
    (hw : IsBordaAffineWeights w) :
    SatisfiesIIAOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      (positionalWeakOrder w) := by
  obtain ⟨a, b, h⟩ := hw
  rw [satisfiesIIAOn_def]
  intro P P' hP hP' i j hagree
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hrev : ∀ (Q : Profile N n), profilePairVec Q ∈ stronglyTransitiveSubspace n →
        ∀ x y : Fin n, positionalWeakOrder w Q x y ↔ pairWeakOrder Q y x := by
      intro Q hQ x y
      rw [positionalWeakOrder_def, positionalScore_eq_add_mul_bordaScore h Q x,
        positionalScore_eq_add_mul_bordaScore h Q y, ← bordaWeakOrder_eq_pairWeakOrder_of_mem hQ,
        bordaWeakOrder_def]
      constructor
      · intro hle
        have hmul : (-a) * bordaScore Q x ≤ (-a) * bordaScore Q y := by linarith
        exact le_of_mul_le_mul_left hmul (by linarith)
      · intro hle
        have hmul := mul_le_mul_of_nonneg_left hle (by linarith : 0 ≤ -a)
        linarith
    rw [hrev P hP i j, hrev P' hP' i j, hrev P hP j i, hrev P' hP' j i]
    have hiia := pairWeakOrder_satisfiesIIAOn_st (N := N) (n := n)
    rw [satisfiesIIAOn_def] at hiia
    exact (hiia P P' hP hP' i j hagree).symm
  · simp [positionalWeakOrder_def, positionalScore_eq_add_mul_bordaScore h]
  · rw [positionalWeakOrder_eq_bordaWeakOrder_of_isPosBordaAffineWeights ⟨a, b, ha_pos, h⟩]
    have hiia := bordaWeakOrder_satisfiesIIAOn_st (N := N) (n := n)
    rw [satisfiesIIAOn_def] at hiia
    exact hiia P P' hP hP' i j hagree

/-! ### 2. Discrete Second-Difference Characterization -/

/-- A weight vector `w : Fin n → ℝ` is Borda-affine iff all discrete second differences
`w r - 2 * w (r + 1) + w (r + 2)` vanish. -/
theorem isBordaAffineWeights_iff_second_diff_zero {n : ℕ} (w : Fin n → ℝ) :
    IsBordaAffineWeights w ↔
      ∀ (r : ℕ) (hr : r + 2 < n),
        w ⟨r, by omega⟩ - 2 * w ⟨r + 1, by omega⟩ + w ⟨r + 2, by omega⟩ = 0 := by
  constructor
  · rintro ⟨a, b, h⟩ r hr
    rw [h ⟨r, by omega⟩, h ⟨r + 1, by omega⟩, h ⟨r + 2, by omega⟩]
    dsimp only
    rw [Nat.cast_sub (by omega : r ≤ n - 1), Nat.cast_sub (by omega : r + 1 ≤ n - 1),
      Nat.cast_sub (by omega : r + 2 ≤ n - 1)]
    push_cast; ring
  · intro hdiff
    rcases le_or_gt n 1 with hn1 | hn2
    · refine ⟨0, if h0 : 0 < n then w ⟨0, h0⟩ else 0, fun r => ?_⟩
      have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
      have hr0 : r = ⟨0, hn0⟩ := Fin.ext (by have := r.2; omega)
      subst hr0; simp [hn0]
    · let a : ℝ := w ⟨0, by omega⟩ - w ⟨1, by omega⟩
      let b : ℝ := w ⟨0, by omega⟩ - ((n - 1 : ℕ) : ℝ) * a
      have hlin : ∀ (k : ℕ) (hk : k < n), w ⟨k, hk⟩ = w ⟨0, by omega⟩ - (k : ℝ) * a := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro hk
          rcases k with _ | _ | m
          · simp
          · simp [a]
          · have hm0 := ih m (by omega) (by omega)
            have hm1 := ih (m + 1) (by omega) (by omega)
            have hd := hdiff m hk
            push_cast [hm0, hm1] at hd ⊢; linarith
      refine ⟨a, b, fun r => ?_⟩
      rw [hlin r.1 r.2, Nat.cast_sub (by have := r.2; omega)]
      dsimp only [b]; ring

private theorem isPosBordaAffineWeights_of_isBordaAffineWeights {n : ℕ} {w : Fin n → ℝ}
    (hn : 2 ≤ n) (hw_aff : IsBordaAffineWeights w) (hlt : w ⟨n - 1, by omega⟩ < w ⟨0, by omega⟩) :
    IsPosBordaAffineWeights w := by
  obtain ⟨a, b, h⟩ := hw_aff
  refine ⟨a, b, ?_, h⟩
  have h0 := h ⟨0, by omega⟩
  have hn1 := h ⟨n - 1, by omega⟩
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at h0 hn1
  have hn_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul : 0 < a * ((n - 1 : ℕ) : ℝ) := by linarith
  exact (mul_pos_iff_of_pos_right hn_pos).mp hmul

/-! ### 3. Zero-Margin Kernel Blocks and IIA Failure for Non-Borda Weights -/

private theorem dite_true_eq {P : Prop} [Decidable P] {α : Sort*} {t : P → α}
    {e : ¬ P → α} (h : P) : (if hp : P then t hp else e hp) = t h := by
  split_ifs; rfl

private theorem dite_false_eq {P : Prop} [Decidable P] {α : Sort*} {t : P → α}
    {e : ¬ P → α} (h : ¬ P) : (if hp : P then t hp else e hp) = e h := by
  split_ifs; rfl

private theorem ballotRank_eq_of_apply {n : ℕ} {σ : Ballot n} {r c : Fin n} (h : σ r = c) :
    ballotRank σ c = r := by
  rw [← h, ballotRank_apply]

private theorem val_ballotRank_revPerm {n : ℕ} (i : Fin n) :
    (ballotRank (Fin.revPerm : Ballot n) i : ℕ) = n - 1 - (i : ℕ) := by
  rw [ballotRank_def, Fin.revPerm_symm]
  change (Fin.rev i : ℕ) = n - 1 - (i : ℕ)
  rw [Fin.val_rev]; have := i.2; omega

private theorem ballotRank_mul_revPerm {n : ℕ} (q : Ballot n) (c : Fin n) :
    ballotRank (q * Fin.revPerm) c = Fin.rev (ballotRank q c) := by
  rw [ballotRank_def, ballotRank_def]; rfl

private theorem ballotPrefers_mul_revPerm {n : ℕ} (q : Ballot n) (i j : Fin n) :
    ballotPrefers (q * Fin.revPerm) i j ↔ ballotPrefers q j i := by
  rw [ballotPrefers_def, ballotPrefers_def, ballotRank_mul_revPerm, ballotRank_mul_revPerm]
  rw [Fin.val_rev, Fin.val_rev]
  have := (ballotRank q i).2; have := (ballotRank q j).2; omega

private theorem not_iiaOn_st_fin3 {w : Fin 3 → ℝ}
    (hΔ : w 0 - 2 * w 1 + w 2 ≠ 0) :
    ¬ SatisfiesIIAOn (fun P : Profile 2 3 => profilePairVec P ∈ stronglyTransitiveSubspace 3)
      (positionalWeakOrder w) ∧
      ¬ (∀ P : Profile 2 3, profilePairVec P ∈ stronglyTransitiveSubspace 3 →
          positionalWeakOrder w P = pairWeakOrder P) := by
  let K : Profile 2 3 := ![Equiv.refl (Fin 3), Fin.revPerm]
  let P₀ : Profile 2 3 := ![Equiv.refl (Fin 3), Equiv.swap 0 1]
  have rrev : ∀ x : Fin 3, (ballotRank Fin.revPerm x : ℕ) = 2 - x.1 := fun x =>
    val_ballotRank_revPerm x
  have rsw : ∀ x : Fin 3, ballotRank (Equiv.swap (0 : Fin 3) 1) x = Equiv.swap 0 1 x := fun x => by
    rw [ballotRank_def, Equiv.symm_swap]
  have hK0 : profilePairVec K = 0 := by
    rw [ext_asymEntry]; intro i j; rw [asymEntry_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have ht : pairTally K i j = 1 := by
        rw [pairTally_eq_sum_ite, Fin.sum_univ_two]
        simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, ballotPrefers_def, ballotRank_refl,
          rrev]
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
      rw [asymEntry_profilePairVec_of_ne K hij, ht]; norm_num
  have hKmem : profilePairVec K ∈ stronglyTransitiveSubspace 3 :=
    hK0 ▸ (stronglyTransitiveSubspace 3).zero_mem
  have hP0mem : profilePairVec P₀ ∈ stronglyTransitiveSubspace 3 := by
    rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential]
    have h01 : asymEntry (profilePairVec P₀) 0 1 = 0 := by
      have ht : pairTally P₀ 0 1 = 1 := by
        rw [pairTally_eq_sum_ite, Fin.sum_univ_two]
        simp only [P₀, Matrix.cons_val_zero, Matrix.cons_val_one, ballotPrefers_def,
          ballotRank_refl, rsw]
        decide
      rw [asymEntry_profilePairVec_of_ne P₀ (by decide), ht]; norm_num
    have h02 : asymEntry (profilePairVec P₀) 0 2 = 1 := by
      have ht : pairTally P₀ 0 2 = 2 := by
        rw [pairTally_eq_sum_ite, Fin.sum_univ_two]
        simp only [P₀, Matrix.cons_val_zero, Matrix.cons_val_one, ballotPrefers_def,
          ballotRank_refl, rsw]
        decide
      rw [asymEntry_profilePairVec_of_ne P₀ (by decide), ht]; norm_num
    have h12 : asymEntry (profilePairVec P₀) 1 2 = 1 := by
      have ht : pairTally P₀ 1 2 = 2 := by
        rw [pairTally_eq_sum_ite, Fin.sum_univ_two]
        simp only [P₀, Matrix.cons_val_zero, Matrix.cons_val_one, ballotPrefers_def,
          ballotRank_refl, rsw]
        decide
      rw [asymEntry_profilePairVec_of_ne P₀ (by decide), ht]; norm_num
    have h10 : asymEntry (profilePairVec P₀) 1 0 = 0 := by
      rw [asymEntry_swap, h01]; norm_num
    have h20 : asymEntry (profilePairVec P₀) 2 0 = -1 := by
      rw [asymEntry_swap, h02]
    have h21 : asymEntry (profilePairVec P₀) 2 1 = -1 := by
      rw [asymEntry_swap, h12]
    refine ⟨![0, 0, -1], fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | exact (by rw [asymEntry_self]; norm_num)
      | exact (by
          change asymEntry (profilePairVec P₀) 0 1 = ![0, 0, -1] 0 - ![0, 0, -1] 1
          rw [h01]; norm_num)
      | exact (by
          change asymEntry (profilePairVec P₀) 0 2 = ![0, 0, -1] 0 - ![0, 0, -1] 2
          rw [h02]; simp)
      | exact (by
          change asymEntry (profilePairVec P₀) 1 2 = ![0, 0, -1] 1 - ![0, 0, -1] 2
          rw [h12]; simp)
      | exact (by
          change asymEntry (profilePairVec P₀) 1 0 = ![0, 0, -1] 1 - ![0, 0, -1] 0
          rw [h10]; norm_num)
      | exact (by
          change asymEntry (profilePairVec P₀) 2 0 = ![0, 0, -1] 2 - ![0, 0, -1] 0
          rw [h20]; simp)
      | exact (by
          change asymEntry (profilePairVec P₀) 2 1 = ![0, 0, -1] 2 - ![0, 0, -1] 1
          rw [h21]; simp)
  have hagree : ∀ v : Fin 2, ballotPrefers (K v) 0 1 ↔ ballotPrefers (P₀ v) 0 1 := by
    intro v; fin_cases v
    · simp [K, P₀]
    · have hk : ¬ ballotPrefers (K 1) 0 1 := by
        change ¬ ballotPrefers Fin.revPerm 0 1
        rw [ballotPrefers_def, rrev, rrev]; decide
      have hp : ¬ ballotPrefers (P₀ 1) 0 1 := by
        change ¬ ballotPrefers (Equiv.swap (0 : Fin 3) 1) 0 1
        rw [ballotPrefers_def, rsw, rsw]; decide
      exact iff_of_false hk hp
  have hsK0 : positionalScore w K 0 = w 0 + w 2 := by
    rw [positionalScore_def, Fin.sum_univ_two]
    simp [K, ballotRank_refl, show ballotRank Fin.revPerm 0 = 2 from Fin.ext (rrev 0)]
  have hsK1 : positionalScore w K 1 = w 1 + w 1 := by
    rw [positionalScore_def, Fin.sum_univ_two]
    simp [K, ballotRank_refl, show ballotRank Fin.revPerm 1 = 1 from Fin.ext (rrev 1)]
  have hsP0 : positionalScore w P₀ 0 = w 0 + w 1 := by
    rw [positionalScore_def, Fin.sum_univ_two]; simp [P₀, ballotRank_refl, rsw]
  have hsP1 : positionalScore w P₀ 1 = w 1 + w 0 := by
    rw [positionalScore_def, Fin.sum_univ_two]; simp [P₀, ballotRank_refl, rsw]
  have hP01 : positionalWeakOrder w P₀ 0 1 := by rw [positionalWeakOrder_def, hsP0, hsP1]; linarith
  have hP10 : positionalWeakOrder w P₀ 1 0 := by rw [positionalWeakOrder_def, hsP0, hsP1]; linarith
  have hpair01 : pairWeakOrder K 0 1 := by rw [pairWeakOrder_def, hK0, asymEntry_zero]
  have hpair10 : pairWeakOrder K 1 0 := by rw [pairWeakOrder_def, hK0, asymEntry_zero]
  constructor
  · intro hiia
    rw [satisfiesIIAOn_def] at hiia
    have hK01 := (hiia K P₀ hKmem hP0mem 0 1 hagree).1.mpr hP01
    have hK10 := (hiia K P₀ hKmem hP0mem 0 1 hagree).2.mpr hP10
    rw [positionalWeakOrder_def, hsK0, hsK1] at hK01 hK10
    exact hΔ (by linarith)
  · intro heq
    have heqK := heq K hKmem
    have hK01 : positionalWeakOrder w K 0 1 := heqK ▸ hpair01
    have hK10 : positionalWeakOrder w K 1 0 := heqK ▸ hpair10
    rw [positionalWeakOrder_def, hsK0, hsK1] at hK01 hK10
    exact hΔ (by linarith)

private def core4 : Fin 4 → Ballot 4
  | 0 => Equiv.refl (Fin 4)
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 0 1 * Equiv.swap 0 3
  | 3 => Equiv.swap 0 3

private theorem profilePairVec_core4 : profilePairVec core4 = 0 := by
  rw [ext_asymEntry]; intro i j; rw [asymEntry_zero]
  by_cases hij : i = j
  · subst hij; simp
  · have ht : pairTally core4 i j = 2 := by
      rw [pairTally_eq_sum_ite, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij |
          (simp only [ballotPrefers_def, ballotRank_def, core4]; decide)
    rw [asymEntry_profilePairVec_of_ne core4 hij, ht]; norm_num

private def p0Ballot4 {n : ℕ} (hn : 4 ≤ n) (candB : Fin n) (p : Fin 4) : Ballot n :=
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let q0 : Ballot n := Equiv.swap o candB
  let q3 : Ballot n := q0 * Equiv.swap z o
  match p with
  | 0 => q0
  | 1 => q0 * Fin.revPerm
  | 2 => q3 * Fin.revPerm
  | 3 => q3

private theorem ballotRank_p0Ballot4_zero {n : ℕ} (hn : 4 ≤ n) {candB : Fin n}
    (h0b : (⟨0, by omega⟩ : Fin n) ≠ candB) (p : Fin 4) :
    ballotRank (p0Ballot4 hn candB p) ⟨0, by omega⟩ =
      match p with
      | 0 => ⟨0, by omega⟩
      | 1 => ⟨n - 1, by omega⟩
      | 2 => ⟨n - 2, by omega⟩
      | 3 => ⟨1, by omega⟩ := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let q0 : Ballot n := Equiv.swap o candB
  let q3 : Ballot n := q0 * Equiv.swap z o
  have h01 : z ≠ o := by simp [z, o, Fin.ext_iff]
  have hq0_0 : q0 z = z := Equiv.swap_apply_of_ne_of_ne h01 h0b
  have hq3_1 : q3 o = z := by
    change q0 (Equiv.swap z o o) = z
    rw [Equiv.swap_apply_right, hq0_0]
  have rq0 : ballotRank q0 z = z := ballotRank_eq_of_apply hq0_0
  have rq3 : ballotRank q3 z = o := ballotRank_eq_of_apply hq3_1
  fin_cases p
  · exact rq0
  · change ballotRank (q0 * Fin.revPerm) z = ⟨n - 1, by omega⟩
    rw [ballotRank_mul_revPerm, rq0]; ext; rw [Fin.val_rev]
  · change ballotRank (q3 * Fin.revPerm) z = ⟨n - 2, by omega⟩
    rw [ballotRank_mul_revPerm, rq3]; ext; rw [Fin.val_rev]
  · exact rq3

private theorem ballotRank_p0Ballot4_candB {n : ℕ} (hn : 4 ≤ n) {candB : Fin n}
    (_h0b : (⟨0, by omega⟩ : Fin n) ≠ candB) (p : Fin 4) :
    ballotRank (p0Ballot4 hn candB p) candB =
      match p with
      | 0 => ⟨1, by omega⟩
      | 1 => ⟨n - 2, by omega⟩
      | 2 => ⟨n - 1, by omega⟩
      | 3 => ⟨0, by omega⟩ := by
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  let q0 : Ballot n := Equiv.swap o candB
  let q3 : Ballot n := q0 * Equiv.swap z o
  have hq0_1 : q0 o = candB := Equiv.swap_apply_left _ _
  have hq3_0 : q3 z = candB := by
    change q0 (Equiv.swap z o z) = candB
    rw [Equiv.swap_apply_left, hq0_1]
  have rq0 : ballotRank q0 candB = o := ballotRank_eq_of_apply hq0_1
  have rq3 : ballotRank q3 candB = z := ballotRank_eq_of_apply hq3_0
  fin_cases p
  · exact rq0
  · change ballotRank (q0 * Fin.revPerm) candB = ⟨n - 2, by omega⟩
    rw [ballotRank_mul_revPerm, rq0]; ext; rw [Fin.val_rev]
  · change ballotRank (q3 * Fin.revPerm) candB = ⟨n - 1, by omega⟩
    rw [ballotRank_mul_revPerm, rq3]; ext; rw [Fin.val_rev]
  · exact rq3

private theorem sum_p0Ballot4_score_eq {n : ℕ} (hn : 4 ≤ n) {candB : Fin n}
    (h0b : (⟨0, by omega⟩ : Fin n) ≠ candB) (w : Fin n → ℝ) :
    (∑ p : Fin 4, w (ballotRank (p0Ballot4 hn candB p) ⟨0, by omega⟩)) =
      ∑ p : Fin 4, w (ballotRank (p0Ballot4 hn candB p) candB) := by
  simp only [Fin.sum_univ_four, ballotRank_p0Ballot4_zero hn h0b,
    ballotRank_p0Ballot4_candB hn h0b]
  ring

private theorem sum_p0Ballot4_pairTally {n : ℕ} (hn : 4 ≤ n) (candB : Fin n)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ p : Fin 4, if ballotPrefers (p0Ballot4 hn candB p) i j then (1 : ℝ) else 0) = 2 := by
  let q0 : Ballot n := Equiv.swap ⟨1, by omega⟩ candB
  let q3 : Ballot n := q0 * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [Fin.sum_univ_four]
  have h1 : (if ballotPrefers (q0 * Fin.revPerm) i j then (1 : ℝ) else 0) =
      1 - if ballotPrefers q0 i j then (1 : ℝ) else 0 := by
    by_cases h : ballotPrefers q0 i j
    · have hnot : ¬ ballotPrefers (q0 * Fin.revPerm) i j := fun hr =>
        ballotPrefers_asymm h ((ballotPrefers_mul_revPerm q0 i j).mp hr)
      rw [ite_eq_left_iff.mpr (fun hh => absurd h hh),
        ite_eq_right_iff.mpr (fun hh => absurd hh hnot)]; ring
    · have hrev : ballotPrefers (q0 * Fin.revPerm) i j :=
        (ballotPrefers_mul_revPerm q0 i j).mpr ((not_ballotPrefers_iff_of_ne q0 hij).mp h)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh h),
        ite_eq_left_iff.mpr (fun hh => absurd hrev hh)]; ring
  have h2 : (if ballotPrefers (q3 * Fin.revPerm) i j then (1 : ℝ) else 0) =
      1 - if ballotPrefers q3 i j then (1 : ℝ) else 0 := by
    by_cases h : ballotPrefers q3 i j
    · have hnot : ¬ ballotPrefers (q3 * Fin.revPerm) i j := fun hr =>
        ballotPrefers_asymm h ((ballotPrefers_mul_revPerm q3 i j).mp hr)
      rw [ite_eq_left_iff.mpr (fun hh => absurd h hh),
        ite_eq_right_iff.mpr (fun hh => absurd hh hnot)]; ring
    · have hrev : ballotPrefers (q3 * Fin.revPerm) i j :=
        (ballotPrefers_mul_revPerm q3 i j).mpr ((not_ballotPrefers_iff_of_ne q3 hij).mp h)
      rw [ite_eq_right_iff.mpr (fun hh => absurd hh h),
        ite_eq_left_iff.mpr (fun hh => absurd hrev hh)]; ring
  dsimp only [p0Ballot4]
  change (if ballotPrefers q0 i j then (1 : ℝ) else 0) +
      (if ballotPrefers (q0 * Fin.revPerm) i j then (1 : ℝ) else 0) +
      (if ballotPrefers (q3 * Fin.revPerm) i j then (1 : ℝ) else 0) +
      (if ballotPrefers q3 i j then (1 : ℝ) else 0) = 2
  rw [h1, h2]; ring

private theorem not_iiaOn_st_fin4 {w : Fin 4 → ℝ} (r : ℕ) (hr : r + 2 < 4)
    (hΔ : w ⟨r, by omega⟩ - 2 * w ⟨r + 1, by omega⟩ + w ⟨r + 2, by omega⟩ ≠ 0) :
    ¬ SatisfiesIIAOn (fun P : Profile 4 4 => profilePairVec P ∈ stronglyTransitiveSubspace 4)
      (positionalWeakOrder w) ∧
      ¬ (∀ P : Profile 4 4, profilePairVec P ∈ stronglyTransitiveSubspace 4 →
          positionalWeakOrder w P = pairWeakOrder P) := by
  let candB : Fin 4 := if r = 0 then 1 else 2
  have h0b : (0 : Fin 4) ≠ candB := by dsimp only [candB]; split_ifs <;> decide
  let K : Profile 4 4 := core4
  let P₀ : Profile 4 4 := p0Ballot4 (le_refl 4) candB
  have hKmem : profilePairVec K ∈ stronglyTransitiveSubspace 4 :=
    profilePairVec_core4 ▸ (stronglyTransitiveSubspace 4).zero_mem
  have hP0_zero : profilePairVec P₀ = 0 := by
    rw [ext_asymEntry]; intro i j; rw [asymEntry_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [asymEntry_profilePairVec_of_ne P₀ hij, pairTally_eq_sum_ite]
      simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      rw [sum_p0Ballot4_pairTally (le_refl 4) candB hij]; norm_num
  have hP0mem : profilePairVec P₀ ∈ stronglyTransitiveSubspace 4 :=
    hP0_zero ▸ (stronglyTransitiveSubspace 4).zero_mem
  have hagree : ∀ v : Fin 4, ballotPrefers (K v) 0 candB ↔ ballotPrefers (P₀ v) 0 candB := by
    intro v
    have hc : ballotPrefers (K v) 0 candB ↔ (v = 0 ∨ v = 2) := by
      dsimp only [K, candB]
      split_ifs <;> fin_cases v <;>
        (rw [ballotPrefers_def, ballotRank_def, ballotRank_def]; dsimp only [core4]; decide)
    have hp : ballotPrefers (P₀ v) 0 candB ↔ (v = 0 ∨ v = 2) := by
      change ballotPrefers (p0Ballot4 (le_refl 4) candB v) ⟨0, by omega⟩ candB ↔ _
      rw [ballotPrefers_def, ballotRank_p0Ballot4_zero (le_refl 4) h0b v,
        ballotRank_p0Ballot4_candB (le_refl 4) h0b v]
      fin_cases v <;> simp
    exact hc.trans hp.symm
  have hsP_eq : positionalScore w P₀ 0 = positionalScore w P₀ candB :=
    sum_p0Ballot4_score_eq (le_refl 4) h0b w
  have hdiff_ne : positionalScore w K 0 ≠ positionalScore w K candB := by
    rw [positionalScore_def, positionalScore_def, Fin.sum_univ_four, Fin.sum_univ_four]
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with rfl | rfl
    · have hcB : candB = 1 := rfl
      rw [hcB]; simp only [K, ballotRank_def, core4]
      intro heq; apply hΔ; change w 0 - 2 * w 1 + w 2 = 0
      have e0 : (Equiv.refl (Fin 4)).symm 0 = 0 := rfl
      have e1 : (Equiv.refl (Fin 4)).symm 1 = 1 := rfl
      have s02_0 : (Equiv.swap (0 : Fin 4) 2).symm 0 = 2 := rfl
      have s02_1 : (Equiv.swap (0 : Fin 4) 2).symm 1 = 1 := rfl
      have s2_0 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3).symm 0 = 1 := by decide
      have s2_1 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3).symm 1 = 3 := by decide
      have s3_0 : (Equiv.swap (0 : Fin 4) 3).symm 0 = 3 := rfl
      have s3_1 : (Equiv.swap (0 : Fin 4) 3).symm 1 = 1 := rfl
      rw [e0, e1, s02_0, s02_1, s2_0, s2_1, s3_0, s3_1] at heq; linarith
    · have hcB : candB = 2 := rfl
      rw [hcB]; simp only [K, ballotRank_def, core4]
      intro heq; apply hΔ; change w 1 - 2 * w 2 + w 3 = 0
      have e0 : (Equiv.refl (Fin 4)).symm 0 = 0 := rfl
      have e2 : (Equiv.refl (Fin 4)).symm 2 = 2 := rfl
      have s02_0 : (Equiv.swap (0 : Fin 4) 2).symm 0 = 2 := rfl
      have s02_2 : (Equiv.swap (0 : Fin 4) 2).symm 2 = 0 := rfl
      have s2_0 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3).symm 0 = 1 := by decide
      have s2_2 : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 3).symm 2 = 2 := by decide
      have s3_0 : (Equiv.swap (0 : Fin 4) 3).symm 0 = 3 := rfl
      have s3_2 : (Equiv.swap (0 : Fin 4) 3).symm 2 = 2 := rfl
      rw [e0, e2, s02_0, s02_2, s2_0, s2_2, s3_0, s3_2] at heq; linarith
  have hP01 : positionalWeakOrder w P₀ 0 candB := by rw [positionalWeakOrder_def, hsP_eq]
  have hP10 : positionalWeakOrder w P₀ candB 0 := by rw [positionalWeakOrder_def, hsP_eq]
  have hpair01 : pairWeakOrder K 0 candB := by
    rw [pairWeakOrder_def, profilePairVec_core4, asymEntry_zero]
  have hpair10 : pairWeakOrder K candB 0 := by
    rw [pairWeakOrder_def, profilePairVec_core4, asymEntry_zero]
  constructor
  · intro hiia
    rw [satisfiesIIAOn_def] at hiia
    have hK01 := (hiia K P₀ hKmem hP0mem 0 candB hagree).1.mpr hP01
    have hK10 := (hiia K P₀ hKmem hP0mem 0 candB hagree).2.mpr hP10
    rw [positionalWeakOrder_def] at hK01 hK10
    exact hdiff_ne (le_antisymm hK10 hK01)
  · intro heq
    have heqK := heq K hKmem
    have hK01 : positionalWeakOrder w K 0 candB := heqK ▸ hpair01
    have hK10 : positionalWeakOrder w K candB 0 := heqK ▸ hpair10
    rw [positionalWeakOrder_def] at hK01 hK10
    exact hdiff_ne (le_antisymm hK10 hK01)

private def outerRank {n : ℕ} (base : ℕ) (hb : base + 3 < n) (k : Fin (n - 4)) : Fin n :=
  ⟨if (k : ℕ) < base then (k : ℕ) else (k : ℕ) + 4, by have := k.2; split_ifs <;> omega⟩

private theorem outerRank_strictMono {n : ℕ} (base : ℕ) (hb : base + 3 < n) :
    StrictMono (outerRank base hb) := by
  intro a b hab
  simp only [Fin.lt_def, outerRank] at hab ⊢
  split_ifs <;> omega

private theorem outerRank_not_mem_block {n : ℕ} (base : ℕ) (hb : base + 3 < n)
    (k : Fin (n - 4)) :
    ¬ (base ≤ (outerRank base hb k : ℕ) ∧ (outerRank base hb k : ℕ) < base + 4) := by
  dsimp only [outerRank]; split_ifs <;> omega

private def kernelBallot5 {n : ℕ} [NeZero (n - 4)] (hn : 5 ≤ n) {base : ℕ} (hb : base + 3 < n)
    (p : Fin 4) (s : Fin (n - 4)) (b : Bool) : Ballot n :=
  let f : Fin n → Fin n := fun rk =>
    if h : base ≤ (rk : ℕ) ∧ (rk : ℕ) < base + 4 then
      ⟨(core4 p ⟨(rk : ℕ) - base, by omega⟩ : ℕ), by
        have := (core4 p ⟨(rk : ℕ) - base, by omega⟩).2; omega⟩
    else
      let idx : Fin (n - 4) :=
        ⟨if (rk : ℕ) < base then (rk : ℕ) else (rk : ℕ) - 4,
          by have hrk := rk.2; split_ifs <;> omega⟩
      let k : Fin (n - 4) := (if b then Fin.rev idx else idx) - s
      ⟨4 + (k : ℕ), by have := k.2; omega⟩
  let g : Fin n → Fin n := fun c =>
    if hc : (c : ℕ) < 4 then
      ⟨base + ((core4 p).symm ⟨(c : ℕ), hc⟩ : ℕ), by
        have := ((core4 p).symm ⟨(c : ℕ), hc⟩).2; omega⟩
    else
      let k : Fin (n - 4) := ⟨(c : ℕ) - 4, by have hc2 := c.2; omega⟩
      let idx : Fin (n - 4) := if b then Fin.rev (k + s) else k + s
      outerRank base hb idx
  Equiv.mk f g
    (fun rk => by
      dsimp only [f, g]
      by_cases h : base ≤ (rk : ℕ) ∧ (rk : ℕ) < base + 4
      · rw [dite_true_eq h]
        have hlt : (core4 p ⟨(rk : ℕ) - base, by omega⟩ : ℕ) < 4 := Fin.isLt _
        rw [dite_true_eq hlt]
        ext; dsimp only
        have heta : (⟨(core4 p ⟨(rk : ℕ) - base, by omega⟩ : ℕ), hlt⟩ : Fin 4) =
            core4 p ⟨(rk : ℕ) - base, by omega⟩ := by ext; rfl
        rw [heta, Equiv.symm_apply_apply]; dsimp only; omega
      · rw [dite_false_eq h]
        have hrk := rk.2
        let idx : Fin (n - 4) :=
          ⟨if (rk : ℕ) < base then (rk : ℕ) else (rk : ℕ) - 4, by split_ifs <;> omega⟩
        let k : Fin (n - 4) := (if b then Fin.rev idx else idx) - s
        have hge : ¬ 4 + (k : ℕ) < 4 := by omega
        rw [dite_false_eq hge]
        have hk : (⟨4 + (k : ℕ) - 4, by omega⟩ : Fin (n - 4)) = k := by ext; simp
        change outerRank base hb (if b then Fin.rev (_ + s) else _ + s) = rk
        rw [hk]; dsimp only [k]; rw [sub_add_cancel]
        have hidx : (if b then Fin.rev (if b then Fin.rev idx else idx) else
            (if b then Fin.rev idx else idx)) = idx := by
          cases b <;> simp
        rw [hidx]; ext; dsimp only [outerRank, idx]; split_ifs <;> omega)
    (fun c => by
      dsimp only [f, g]
      by_cases hc : (c : ℕ) < 4
      · rw [dite_true_eq hc]
        have hr : base ≤ base + ((core4 p).symm ⟨(c : ℕ), hc⟩ : ℕ) ∧
            base + ((core4 p).symm ⟨(c : ℕ), hc⟩ : ℕ) < base + 4 := by
          have := ((core4 p).symm ⟨(c : ℕ), hc⟩).2; omega
        rw [dite_true_eq hr]
        ext; dsimp only
        have heta : (⟨base + ((core4 p).symm ⟨(c : ℕ), hc⟩ : ℕ) - base, by omega⟩ : Fin 4) =
            (core4 p).symm ⟨(c : ℕ), hc⟩ := by ext; simp
        rw [heta, Equiv.apply_symm_apply]
      · rw [dite_false_eq hc]
        have hc2 := c.2
        let k : Fin (n - 4) := ⟨(c : ℕ) - 4, by omega⟩
        let idx : Fin (n - 4) := if b then Fin.rev (k + s) else k + s
        have hnot := outerRank_not_mem_block base hb idx
        rw [dite_false_eq hnot]
        have hidx_eq : (⟨if (outerRank base hb idx : ℕ) < base then (outerRank base hb idx : ℕ)
            else (outerRank base hb idx : ℕ) - 4,
            by have := (outerRank base hb idx).2; split_ifs <;> omega⟩ : Fin (n - 4)) = idx := by
          ext; dsimp only [outerRank]; split_ifs <;> omega
        ext; dsimp only
        rw [hidx_eq]
        have hks : (if b then Fin.rev idx else idx) = k + s := by
          dsimp only [idx]; cases b <;> simp
        rw [hks, add_sub_cancel_right]; dsimp only [k]; omega)

private theorem ballotRank_kernelBallot5_lt {n : ℕ} [NeZero (n - 4)] (hn : 5 ≤ n) {base : ℕ}
    (hb : base + 3 < n) (p : Fin 4) (s : Fin (n - 4)) (b : Bool) {c : Fin n}
    (hc : (c : ℕ) < 4) :
    ballotRank (kernelBallot5 hn hb p s b) c =
      ⟨base + ((core4 p).symm ⟨(c : ℕ), hc⟩ : ℕ), by
        have := ((core4 p).symm ⟨(c : ℕ), hc⟩).2; omega⟩ := by
  rw [ballotRank_def]; dsimp only [kernelBallot5, Equiv.symm_mk]
  exact dite_true_eq hc

private theorem ballotRank_kernelBallot5_ge {n : ℕ} [NeZero (n - 4)] (hn : 5 ≤ n) {base : ℕ}
    (hb : base + 3 < n) (p : Fin 4) (s : Fin (n - 4)) (b : Bool) {c : Fin n}
    (hc : 4 ≤ (c : ℕ)) :
    ballotRank (kernelBallot5 hn hb p s b) c =
      let k : Fin (n - 4) := ⟨(c : ℕ) - 4, by have := c.2; omega⟩
      outerRank base hb (if b then Fin.rev (k + s) else k + s) := by
  rw [ballotRank_def]; dsimp only [kernelBallot5, Equiv.symm_mk]
  exact dite_false_eq (by omega : ¬ (c : ℕ) < 4)

private theorem ballotPrefers_kernelBallot5_lt_lt {n : ℕ} [NeZero (n - 4)] (hn : 5 ≤ n)
    {base : ℕ} (hb : base + 3 < n) (p : Fin 4) (s : Fin (n - 4)) (b : Bool) {i j : Fin n}
    (hi : (i : ℕ) < 4) (hj : (j : ℕ) < 4) :
    ballotPrefers (kernelBallot5 hn hb p s b) i j ↔
      ballotPrefers (core4 p) ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ := by
  rw [ballotPrefers_def, ballotRank_kernelBallot5_lt hn hb p s b hi,
    ballotRank_kernelBallot5_lt hn hb p s b hj, ballotPrefers_def, ballotRank_def, ballotRank_def]
  simp only [add_lt_add_iff_left]

private theorem ballotPrefers_kernelBallot5_ge_lt {n : ℕ} [NeZero (n - 4)] (hn : 5 ≤ n)
    {base : ℕ} (hb : base + 3 < n) (p : Fin 4) (s : Fin (n - 4)) (b : Bool) {i j : Fin n}
    (hi : 4 ≤ (i : ℕ)) (hj : (j : ℕ) < 4) :
    ballotPrefers (kernelBallot5 hn hb p s b) i j ↔
      ((if b then Fin.rev (⟨(i : ℕ) - 4, by have := i.2; omega⟩ + s)
        else ⟨(i : ℕ) - 4, by have := i.2; omega⟩ + s : Fin (n - 4)) : ℕ) < base := by
  rw [ballotPrefers_def, ballotRank_kernelBallot5_ge hn hb p s b hi,
    ballotRank_kernelBallot5_lt hn hb p s b hj]
  have hsub := ((core4 p).symm ⟨(j : ℕ), hj⟩).2
  dsimp only [outerRank]; split_ifs <;> omega

private theorem sum_prod4BoolFin {m : ℕ} (f : Fin 4 → Bool → Fin m → ℝ) :
    (∑ x : Fin 4 × Bool × Fin m, f x.1 x.2.1 x.2.2) =
      ∑ p : Fin 4, ∑ s : Fin m, (f p false s + f p true s) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, Finset.sum_add_distrib]

private theorem not_iiaOn_st_five_le {n : ℕ} (hn : 5 ≤ n) (w : Fin n → ℝ)
    (r : ℕ) (hr : r + 2 < n)
    (hΔ : w ⟨r, by omega⟩ - 2 * w ⟨r + 1, by omega⟩ + w ⟨r + 2, by omega⟩ ≠ 0) :
    ∃ N : ℕ,
      ¬ SatisfiesIIAOn (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
          (positionalWeakOrder w) ∧
        ¬ (∀ P : Profile N n, profilePairVec P ∈ stronglyTransitiveSubspace n →
            positionalWeakOrder w P = pairWeakOrder P) := by
  have : NeZero (n - 4) := ⟨by omega⟩
  let z : Fin n := ⟨0, by omega⟩
  let base : ℕ := if r + 3 < n then r else r - 1
  have hb : base + 3 < n := by dsimp only [base]; split_ifs <;> omega
  let candB : Fin n := if r + 3 < n then ⟨1, by omega⟩ else ⟨2, by omega⟩
  have h0b : z ≠ candB := by dsimp only [z, candB]; split_ifs <;> simp [Fin.ext_iff]
  let V := Fin 4 × Bool × Fin (n - 4)
  let N := Fintype.card V
  let e : V ≃ Fin N := Fintype.equivFin V
  let K : Profile N n := fun v =>
    let x := e.symm v; kernelBallot5 hn hb x.1 x.2.2 x.2.1
  let P₀ : Profile N n := fun v => p0Ballot4 (by omega) candB (e.symm v).1
  let cnt : ℕ := (Finset.univ.filter fun u : Fin (n - 4) => (u : ℕ) < base).card
  let C : ℝ := 4 * (2 * (cnt : ℝ) - ((n - 4 : ℕ) : ℝ))
  have hsum_ind : ∀ (k : Fin (n - 4)) (b : Bool),
      (∑ s : Fin (n - 4),
        if ((if b then Fin.rev (k + s) else k + s : Fin (n - 4)) : ℕ) < base
        then (1 : ℝ) else 0) = (cnt : ℝ) := by
    intro k b
    let perm : Fin (n - 4) ≃ Fin (n - 4) :=
      if b then (Equiv.addLeft k).trans Fin.revPerm else Equiv.addLeft k
    have hperm : ∀ s : Fin (n - 4),
        (if b then Fin.rev (k + s) else k + s) = perm s := by
      intro s; cases b <;> simp [perm]
    simp_rw [hperm]
    rw [Fintype.sum_equiv perm _ (fun u => if (u : ℕ) < base then (1 : ℝ) else 0) (fun _ => rfl)]
    simp only [Finset.sum_boole, cnt]
  have hcardN : (N : ℝ) = 8 * ((n - 4 : ℕ) : ℝ) := by
    dsimp only [N, V]; rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_fin]; push_cast; ring
  have hasym_K : ∀ i j : Fin n, asymEntry (profilePairVec K) i j =
      (if (i : ℕ) < 4 then 0 else C) - (if (j : ℕ) < 4 then 0 else C) := by
    have hge_lt : ∀ i j : Fin n, 4 ≤ (i : ℕ) → (j : ℕ) < 4 →
        asymEntry (profilePairVec K) i j = C := by
      intro i j hi hj
      have hij : i ≠ j := fun h => by subst h; omega
      rw [asymEntry_profilePairVec_of_ne K hij, pairTally_eq_sum_ite]
      have htally : (∑ v : Fin N, if ballotPrefers (K v) i j then (1 : ℝ) else 0) =
          8 * (cnt : ℝ) := by
        rw [Fintype.sum_equiv e.symm _ (fun x : V =>
          if ballotPrefers (kernelBallot5 hn hb x.1 x.2.2 x.2.1) i j then (1 : ℝ) else 0)
          (fun _ => rfl)]
        rw [sum_prod4BoolFin (fun p b s =>
          if ballotPrefers (kernelBallot5 hn hb p s b) i j then (1 : ℝ) else 0)]
        have hterm : ∀ (p : Fin 4) (b : Bool),
            (∑ s : Fin (n - 4), if ballotPrefers (kernelBallot5 hn hb p s b) i j
              then (1 : ℝ) else 0) = (cnt : ℝ) := fun p b => by
          have hb_eq : ∀ s : Fin (n - 4),
              ballotPrefers (kernelBallot5 hn hb p s b) i j ↔
                ((if b then Fin.rev (⟨(i : ℕ) - 4, by have := i.2; omega⟩ + s)
                  else ⟨(i : ℕ) - 4, by have := i.2; omega⟩ + s : Fin (n - 4)) : ℕ) < base :=
            fun s => ballotPrefers_kernelBallot5_ge_lt hn hb p s b hi hj
          simp_rw [hb_eq]; exact hsum_ind ⟨(i : ℕ) - 4, by have := i.2; omega⟩ b
        simp_rw [Finset.sum_add_distrib, hterm, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin]
        norm_num; ring
      simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      rw [htally]; dsimp only [C]; linarith
    intro i j
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hi : (i : ℕ) < 4 <;> by_cases hj : (j : ℕ) < 4
      · rw [ite_eq_left_iff.mpr (fun hh => absurd hi hh),
          ite_eq_left_iff.mpr (fun hh => absurd hj hh), sub_self,
          asymEntry_profilePairVec_of_ne K hij, pairTally_eq_sum_ite]
        have htally : (∑ v : Fin N, if ballotPrefers (K v) i j then (1 : ℝ) else 0) =
            ((n - 4 : ℕ) : ℝ) * 4 := by
          rw [Fintype.sum_equiv e.symm _ (fun x : V =>
            if ballotPrefers (kernelBallot5 hn hb x.1 x.2.2 x.2.1) i j then (1 : ℝ) else 0)
            (fun _ => rfl)]
          rw [sum_prod4BoolFin (fun p b s =>
            if ballotPrefers (kernelBallot5 hn hb p s b) i j then (1 : ℝ) else 0)]
          simp_rw [ballotPrefers_kernelBallot5_lt_lt hn hb _ _ _ hi hj, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul, ← mul_assoc,
            ← Finset.mul_sum]
          have hcore : (∑ p : Fin 4,
              if ballotPrefers (core4 p) ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩ then (1 : ℝ) else 0) = 2 := by
            have hne4 : (⟨(i : ℕ), hi⟩ : Fin 4) ≠ ⟨(j : ℕ), hj⟩ := fun h =>
              hij (Fin.ext (by simpa using congrArg Fin.val h))
            have hc0 := ext_asymEntry.mp profilePairVec_core4 ⟨(i : ℕ), hi⟩ ⟨(j : ℕ), hj⟩
            rw [asymEntry_profilePairVec_of_ne core4 hne4, asymEntry_zero,
              pairTally_eq_sum_ite] at hc0
            simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero] at hc0
            linarith
          rw [hcore]; ring
        simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
        rw [htally]; linarith
      · rw [ite_eq_left_iff.mpr (fun hh => absurd hi hh),
          ite_eq_right_iff.mpr (fun hh => absurd hh hj), zero_sub]
        rw [asymEntry_swap, hge_lt j i (by omega) hi]
      · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hi),
          ite_eq_left_iff.mpr (fun hh => absurd hj hh), sub_zero]
        exact hge_lt i j (by omega) hj
      · rw [ite_eq_right_iff.mpr (fun hh => absurd hh hi),
          ite_eq_right_iff.mpr (fun hh => absurd hh hj), sub_self]
        rw [asymEntry_profilePairVec, pairTally_eq_sum_ite, pairTally_eq_sum_ite]
        simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
        rw [Fintype.sum_equiv e.symm _ (fun x : V =>
            if ballotPrefers (kernelBallot5 hn hb x.1 x.2.2 x.2.1) i j then (1 : ℝ) else 0)
            (fun _ => rfl),
          Fintype.sum_equiv e.symm _ (fun x : V =>
            if ballotPrefers (kernelBallot5 hn hb x.1 x.2.2 x.2.1) j i then (1 : ℝ) else 0)
            (fun _ => rfl)]
        have hpair : ∀ (p : Fin 4) (s : Fin (n - 4)),
            (if ballotPrefers (kernelBallot5 hn hb p s false) i j then (1 : ℝ) else 0) +
              (if ballotPrefers (kernelBallot5 hn hb p s true) i j then (1 : ℝ) else 0) =
            (if ballotPrefers (kernelBallot5 hn hb p s false) j i then (1 : ℝ) else 0) +
              (if ballotPrefers (kernelBallot5 hn hb p s true) j i then (1 : ℝ) else 0) := by
          intro p s
          let ki : Fin (n - 4) := ⟨(i : ℕ) - 4, by have := i.2; omega⟩
          let kj : Fin (n - 4) := ⟨(j : ℕ) - 4, by have := j.2; omega⟩
          have hfalse_ij : ballotPrefers (kernelBallot5 hn hb p s false) i j ↔
              ki + s < kj + s := by
            rw [ballotPrefers_def, ballotRank_kernelBallot5_ge hn hb p s false (by omega),
              ballotRank_kernelBallot5_ge hn hb p s false (by omega)]
            dsimp only
            rw [← Fin.lt_def, (outerRank_strictMono base hb).lt_iff_lt]; rfl
          have htrue_ij : ballotPrefers (kernelBallot5 hn hb p s true) i j ↔
              kj + s < ki + s := by
            rw [ballotPrefers_def, ballotRank_kernelBallot5_ge hn hb p s true (by omega),
              ballotRank_kernelBallot5_ge hn hb p s true (by omega)]
            dsimp only
            rw [← Fin.lt_def, (outerRank_strictMono base hb).lt_iff_lt]
            change Fin.rev (ki + s) < Fin.rev (kj + s) ↔ _
            simp [Fin.rev_lt_rev]
          have hfalse_ji : ballotPrefers (kernelBallot5 hn hb p s false) j i ↔
              kj + s < ki + s := by
            rw [ballotPrefers_def, ballotRank_kernelBallot5_ge hn hb p s false (by omega),
              ballotRank_kernelBallot5_ge hn hb p s false (by omega)]
            dsimp only
            rw [← Fin.lt_def, (outerRank_strictMono base hb).lt_iff_lt]; rfl
          have htrue_ji : ballotPrefers (kernelBallot5 hn hb p s true) j i ↔
              ki + s < kj + s := by
            rw [ballotPrefers_def, ballotRank_kernelBallot5_ge hn hb p s true (by omega),
              ballotRank_kernelBallot5_ge hn hb p s true (by omega)]
            dsimp only
            rw [← Fin.lt_def, (outerRank_strictMono base hb).lt_iff_lt]
            change Fin.rev (kj + s) < Fin.rev (ki + s) ↔ _
            simp [Fin.rev_lt_rev]
          simp_rw [hfalse_ij, htrue_ij, hfalse_ji, htrue_ji]; ring
        have hsum_eq : (∑ x : V, if ballotPrefers (kernelBallot5 hn hb x.1 x.2.2 x.2.1) i j
            then (1 : ℝ) else 0) =
            ∑ x : V, if ballotPrefers (kernelBallot5 hn hb x.1 x.2.2 x.2.1) j i
              then (1 : ℝ) else 0 := by
          rw [sum_prod4BoolFin (fun p b s =>
              if ballotPrefers (kernelBallot5 hn hb p s b) i j then (1 : ℝ) else 0),
            sum_prod4BoolFin (fun p b s =>
              if ballotPrefers (kernelBallot5 hn hb p s b) j i then (1 : ℝ) else 0)]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun s _ => hpair p s
        rw [hsum_eq]; ring
  have hKmem : profilePairVec K ∈ stronglyTransitiveSubspace n := by
    rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential]
    exact ⟨fun c => if (c : ℕ) < 4 then 0 else C, hasym_K⟩
  have hP0_zero : profilePairVec P₀ = 0 := by
    rw [ext_asymEntry]; intro i j; rw [asymEntry_zero]
    by_cases hij : i = j
    · subst hij; simp
    · rw [asymEntry_profilePairVec_of_ne P₀ hij, pairTally_eq_sum_ite]
      have htally : (∑ v : Fin N, if ballotPrefers (P₀ v) i j then (1 : ℝ) else 0) =
          4 * ((n - 4 : ℕ) : ℝ) := by
        rw [Fintype.sum_equiv e.symm _ (fun x : V =>
          if ballotPrefers (p0Ballot4 (by omega) candB x.1) i j then (1 : ℝ) else 0)
          (fun _ => rfl)]
        rw [sum_prod4BoolFin (fun p _ _ =>
          if ballotPrefers (p0Ballot4 (by omega) candB p) i j then (1 : ℝ) else 0)]
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul,
          ← mul_assoc, ← Finset.mul_sum, sum_p0Ballot4_pairTally (by omega) candB hij]; ring
      simp only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      rw [htally]; linarith
  have hP0mem : profilePairVec P₀ ∈ stronglyTransitiveSubspace n :=
    hP0_zero ▸ (stronglyTransitiveSubspace n).zero_mem
  have hagree : ∀ v : Fin N, ballotPrefers (K v) z candB ↔ ballotPrefers (P₀ v) z candB := by
    intro v; dsimp only [K, P₀]
    obtain ⟨⟨p, b, s⟩, hx⟩ := show ∃ t : V, e.symm v = t from ⟨_, rfl⟩
    rw [hx]
    have hcand : (candB : ℕ) < 4 := by dsimp only [candB]; split_ifs <;> simp
    rw [ballotPrefers_kernelBallot5_lt_lt hn hb p s b (by dsimp [z]; omega) hcand]
    have hc : ballotPrefers (core4 p) ⟨(z : ℕ), by dsimp [z]; omega⟩ ⟨(candB : ℕ), hcand⟩ ↔
        (p = 0 ∨ p = 2) := by
      have hz0 : (⟨(z : ℕ), by dsimp [z]; omega⟩ : Fin 4) = 0 := rfl
      have hcb_eq : (⟨(candB : ℕ), hcand⟩ : Fin 4) = if r + 3 < n then 1 else 2 := by
        dsimp only [candB]; split_ifs <;> rfl
      rw [hz0, hcb_eq]
      split_ifs <;> fin_cases p <;>
        (rw [ballotPrefers_def, ballotRank_def, ballotRank_def]; dsimp only [core4]; decide)
    have hp : ballotPrefers (p0Ballot4 (by omega) candB p) z candB ↔
        (p = 0 ∨ p = 2) := by
      rw [ballotPrefers_def, ballotRank_p0Ballot4_zero (by omega) h0b p,
        ballotRank_p0Ballot4_candB (by omega) h0b p]
      fin_cases p <;> simp <;> omega
    exact hc.trans hp.symm
  have hsP_eq : positionalScore w P₀ z = positionalScore w P₀ candB := by
    rw [positionalScore_def, positionalScore_def]
    rw [Fintype.sum_equiv e.symm _ (fun x : V =>
        w (ballotRank (p0Ballot4 (by omega) candB x.1) z)) (fun _ => rfl),
      Fintype.sum_equiv e.symm _ (fun x : V =>
        w (ballotRank (p0Ballot4 (by omega) candB x.1) candB)) (fun _ => rfl)]
    rw [sum_prod4BoolFin (fun p _ _ => w (ballotRank (p0Ballot4 (by omega) candB p) z)),
      sum_prod4BoolFin (fun p _ _ => w (ballotRank (p0Ballot4 (by omega) candB p) candB))]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← two_mul,
      ← mul_assoc, ← Finset.mul_sum]
    dsimp only [z]
    rw [sum_p0Ballot4_score_eq (by omega) h0b w]
  have hsK_eval : ∀ c : Fin 4,
      positionalScore w K ⟨c.1, by have := c.2; omega⟩ =
        ((2 * (n - 4) : ℕ) : ℝ) *
          ∑ p : Fin 4, w ⟨base + ((core4 p).symm c : ℕ), by
            have := ((core4 p).symm c).2; omega⟩ := by
    intro c; rw [positionalScore_def]
    rw [Fintype.sum_equiv e.symm _ (fun x : V =>
      w (ballotRank (kernelBallot5 hn hb x.1 x.2.2 x.2.1) ⟨c.1, by have := c.2; omega⟩))
      (fun _ => rfl)]
    rw [sum_prod4BoolFin (fun p b s =>
      w (ballotRank (kernelBallot5 hn hb p s b) ⟨c.1, by have := c.2; omega⟩))]
    have hrank : ∀ (p : Fin 4) (s : Fin (n - 4)) (b : Bool),
        ballotRank (kernelBallot5 hn hb p s b) ⟨c.1, by have := c.2; omega⟩ =
          ⟨base + ((core4 p).symm c : ℕ), by
            have := ((core4 p).symm c).2; omega⟩ := by
      intro p s b
      rw [ballotRank_kernelBallot5_lt hn hb p s b (c := ⟨c.1, by have := c.2; omega⟩) c.2]
    simp_rw [hrank]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← two_mul, ← mul_assoc, ← Finset.mul_sum]
    push_cast; ring
  have hdiff_ne : positionalScore w K z ≠ positionalScore w K candB := by
    have hmult : ((2 * (n - 4) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hr3 : r + 3 < n
    · have hbase : base = r := ite_eq_left_iff.mpr (fun hh => absurd hr3 hh)
      have hcB : candB = ⟨(1 : Fin 4).1, by omega⟩ := by simp [candB, hr3]
      have hz' : z = ⟨(0 : Fin 4).1, by omega⟩ := rfl
      rw [hz', hcB, hsK_eval 0, hsK_eval 1]
      intro heq
      have hsum_eq := mul_left_cancel₀ hmult heq
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum_eq
      have e0 : ((core4 0).symm 0 : ℕ) = 0 := rfl
      have e1 : ((core4 0).symm 1 : ℕ) = 1 := rfl
      have s10 : ((core4 1).symm 0 : ℕ) = 2 := rfl
      have s11 : ((core4 1).symm 1 : ℕ) = 1 := rfl
      have s20 : ((core4 2).symm 0 : ℕ) = 1 := by decide
      have s21 : ((core4 2).symm 1 : ℕ) = 3 := by decide
      have s30 : ((core4 3).symm 0 : ℕ) = 3 := rfl
      have s31 : ((core4 3).symm 1 : ℕ) = 1 := rfl
      simp only [e0, e1, s10, s11, s20, s21, s30, s31, hbase] at hsum_eq
      have hr0 : (⟨r + 0, by omega⟩ : Fin n) = ⟨r, by omega⟩ := Fin.ext (Nat.add_zero r)
      rw [hr0] at hsum_eq
      apply hΔ; linarith
    · have hbase : base = r - 1 := ite_eq_right_iff.mpr (fun hh => absurd hh hr3)
      have hcB : candB = ⟨(2 : Fin 4).1, by omega⟩ := by simp [candB, hr3]
      have hz' : z = ⟨(0 : Fin 4).1, by omega⟩ := rfl
      rw [hz', hcB, hsK_eval 0, hsK_eval 2]
      intro heq
      have hsum_eq := mul_left_cancel₀ hmult heq
      rw [Fin.sum_univ_four, Fin.sum_univ_four] at hsum_eq
      have e0 : ((core4 0).symm 0 : ℕ) = 0 := rfl
      have e2 : ((core4 0).symm 2 : ℕ) = 2 := rfl
      have s10 : ((core4 1).symm 0 : ℕ) = 2 := rfl
      have s12 : ((core4 1).symm 2 : ℕ) = 0 := rfl
      have s20 : ((core4 2).symm 0 : ℕ) = 1 := by decide
      have s22 : ((core4 2).symm 2 : ℕ) = 2 := by decide
      have s30 : ((core4 3).symm 0 : ℕ) = 3 := rfl
      have s32 : ((core4 3).symm 2 : ℕ) = 2 := rfl
      simp only [e0, e2, s10, s12, s20, s22, s30, s32, hbase] at hsum_eq
      have hsub0 : (⟨r - 1 + 0, by omega⟩ : Fin n) = ⟨r - 1, by omega⟩ :=
        Fin.ext (Nat.add_zero _)
      have hsub1 : (⟨r - 1 + 1, by omega⟩ : Fin n) = ⟨r, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hsub2 : (⟨r - 1 + 2, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hsub3 : (⟨r - 1 + 3, by omega⟩ : Fin n) = ⟨r + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hsub0, hsub1, hsub2, hsub3] at hsum_eq
      apply hΔ; linarith
  have hP01 : positionalWeakOrder w P₀ z candB := by rw [positionalWeakOrder_def, hsP_eq]
  have hP10 : positionalWeakOrder w P₀ candB z := by rw [positionalWeakOrder_def, hsP_eq]
  have hasym0B : asymEntry (profilePairVec K) z candB = 0 := by
    rw [hasym_K]
    have hz : (z : ℕ) < 4 := by dsimp [z]; omega
    have hcb : (candB : ℕ) < 4 := by dsimp only [candB]; split_ifs <;> simp
    rw [ite_eq_left_iff.mpr (fun hh => absurd hz hh),
      ite_eq_left_iff.mpr (fun hh => absurd hcb hh), sub_self]
  have hpair01 : pairWeakOrder K z candB := by rw [pairWeakOrder_def, hasym0B]
  have hpair10 : pairWeakOrder K candB z := by
    rw [pairWeakOrder_def, asymEntry_swap, hasym0B]; norm_num
  refine ⟨N, ?_, ?_⟩
  · intro hiia
    rw [satisfiesIIAOn_def] at hiia
    have hK01 := (hiia K P₀ hKmem hP0mem z candB hagree).1.mpr hP01
    have hK10 := (hiia K P₀ hKmem hP0mem z candB hagree).2.mpr hP10
    rw [positionalWeakOrder_def] at hK01 hK10
    exact hdiff_ne (le_antisymm hK10 hK01)
  · intro heq
    have heqK := heq K hKmem
    have hK01 : positionalWeakOrder w K z candB := heqK ▸ hpair01
    have hK10 : positionalWeakOrder w K candB z := heqK ▸ hpair10
    rw [positionalWeakOrder_def] at hK01 hK10
    exact hdiff_ne (le_antisymm hK10 hK01)

/-! ### 4. Theorem 8 (Sentence 2): Uniqueness of the Borda Count on $\mathbb{ST}_A^n$ -/

/-- Pure IIA characterization on $\mathbb{ST}_A^n$: for `3 ≤ n` candidates, a positional voting rule
`positionalWeakOrder w` satisfies IIA on `{P | profilePairVec P ∈ stronglyTransitiveSubspace n}`
for all `N` iff `IsBordaAffineWeights w`. -/
theorem positionalWeakOrder_iiaOn_st_iff_isBordaAffineWeights {n : ℕ} (hn : 3 ≤ n)
    (w : Fin n → ℝ) :
    (∀ N : ℕ, SatisfiesIIAOn
      (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      (positionalWeakOrder w)) ↔ IsBordaAffineWeights w := by
  refine ⟨fun hiia => ?_,
    fun hw N => positionalWeakOrder_satisfiesIIAOn_st_of_isBordaAffineWeights hw⟩
  rw [isBordaAffineWeights_iff_second_diff_zero]
  intro r hr
  by_contra hΔ
  rcases lt_trichotomy n 4 with hn3 | rfl | hn5
  · have hn_eq : n = 3 := by omega
    subst hn_eq
    have hr0 : r = 0 := by omega
    subst hr0
    exact (not_iiaOn_st_fin3 hΔ).1 (hiia 2)
  · exact (not_iiaOn_st_fin4 r hr hΔ).1 (hiia 4)
  · obtain ⟨N, hnot, _⟩ := not_iiaOn_st_five_le hn5 w r hr hΔ
    exact hnot (hiia N)

/-- Theorem 8 sentence 2 (endpoint-strict weights): for `3 ≤ n` and `w ⟨n - 1, _⟩ < w ⟨0, _⟩`,
`positionalWeakOrder w` satisfies IIA on $\mathbb{ST}_A^n$ (equivalently agrees with `pairWeakOrder`
on $\mathbb{ST}_A^n$) iff `IsPosBordaAffineWeights w`. -/
theorem positionalWeakOrder_arrow_iff_isPosBordaAffineWeights_of_lt {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hlt : w ⟨n - 1, by omega⟩ < w ⟨0, by omega⟩) :
    ((∀ N : ℕ, SatisfiesIIAOn
        (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
        (positionalWeakOrder w)) ↔ IsPosBordaAffineWeights w) ∧
      ((∀ (N : ℕ) (P : Profile N n), profilePairVec P ∈ stronglyTransitiveSubspace n →
        positionalWeakOrder w P = pairWeakOrder P) ↔ IsPosBordaAffineWeights w) := by
  have hiia_iff : (∀ N : ℕ, SatisfiesIIAOn
      (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
      (positionalWeakOrder w)) ↔ IsPosBordaAffineWeights w := by
    rw [positionalWeakOrder_iiaOn_st_iff_isBordaAffineWeights hn w]
    exact ⟨fun hw => isPosBordaAffineWeights_of_isBordaAffineWeights (by omega) hw hlt,
      fun hw => hw.isBordaAffineWeights⟩
  have hpair_iff : (∀ (N : ℕ) (P : Profile N n),
      profilePairVec P ∈ stronglyTransitiveSubspace n →
      positionalWeakOrder w P = pairWeakOrder P) ↔ IsPosBordaAffineWeights w := by
    refine ⟨fun heq => hiia_iff.mp fun N => ?_,
      fun hw N P hP => positionalWeakOrder_eq_pairWeakOrder_of_mem hw hP⟩
    rw [satisfiesIIAOn_def]
    intro P P' hP hP' i j hagree
    rw [heq N P hP, heq N P' hP']
    have hiia := pairWeakOrder_satisfiesIIAOn_st (N := N) (n := n)
    rw [satisfiesIIAOn_def] at hiia
    exact hiia P P' hP hP' i j hagree
  exact ⟨hiia_iff, hpair_iff⟩

/-- Theorem 8 sentence 2 (monotone non-constant weights): for `3 ≤ n` candidates and any
monotone (`Antitone w`) non-constant (`∃ i j, w i ≠ w j`) rank-weight vector `w : Fin n → ℝ`,
`positionalWeakOrder w` satisfies IIA on $\mathbb{ST}_A^n$ (equivalently agrees with
`pairWeakOrder` on $\mathbb{ST}_A^n$) iff `IsPosBordaAffineWeights w`. -/
theorem positionalWeakOrder_arrow_iff_isPosBordaAffineWeights {n : ℕ} (hn : 3 ≤ n)
    {w : Fin n → ℝ} (hmono : Antitone w) (hnc : ∃ i j : Fin n, w i ≠ w j) :
    ((∀ N : ℕ, SatisfiesIIAOn
        (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
        (positionalWeakOrder w)) ↔ IsPosBordaAffineWeights w) ∧
      ((∀ (N : ℕ) (P : Profile N n), profilePairVec P ∈ stronglyTransitiveSubspace n →
        positionalWeakOrder w P = pairWeakOrder P) ↔ IsPosBordaAffineWeights w) := by
  have hle : w ⟨n - 1, by omega⟩ ≤ w ⟨0, by omega⟩ :=
    hmono (show (⟨0, by omega⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ by simp [Fin.le_def])
  have hlt : w ⟨n - 1, by omega⟩ < w ⟨0, by omega⟩ := by
    refine lt_of_le_of_ne hle fun heq => ?_
    obtain ⟨i, j, hij⟩ := hnc
    have hbot : ∀ k : Fin n, w ⟨n - 1, by omega⟩ ≤ w k := fun k =>
      hmono (show k ≤ ⟨n - 1, by omega⟩ by simp [Fin.le_def]; have := k.2; omega)
    have htop : ∀ k : Fin n, w k ≤ w ⟨0, by omega⟩ := fun k =>
      hmono (show (⟨0, by omega⟩ : Fin n) ≤ k by simp [Fin.le_def])
    have hi : w i = w ⟨0, by omega⟩ := le_antisymm (htop i) (heq ▸ hbot i)
    have hj : w j = w ⟨0, by omega⟩ := le_antisymm (htop j) (heq ▸ hbot j)
    exact hij (hi.trans hj.symm)
  exact positionalWeakOrder_arrow_iff_isPosBordaAffineWeights_of_lt hn hlt

private def wpFun0 (n k : ℕ) : ℕ :=
  if k = 0 then 0 else if k = n - 1 then 1 else k + 1

private def wpInv0 (n c : ℕ) : ℕ :=
  if c = 0 then 0 else if c = 1 then n - 1 else c - 1

private theorem wpFun0_lt {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) : wpFun0 n k < n := by
  dsimp only [wpFun0]; split_ifs <;> omega

private theorem wpInv0_lt {n c : ℕ} (hn : 3 ≤ n) (hc : c < n) : wpInv0 n c < n := by
  dsimp only [wpInv0]; split_ifs <;> omega

private theorem wpInv0_fun0 {n k : ℕ} (hn : 3 ≤ n) : wpInv0 n (wpFun0 n k) = k := by
  dsimp only [wpFun0, wpInv0]
  by_cases h0 : k = 0
  · simp [h0]
  · by_cases h1 : k = n - 1
    · simp [h1, show n - 1 ≠ 0 by omega]
    · simp [h0, h1]

private theorem wpFun0_inv0 {n c : ℕ} (hn : 3 ≤ n) (hc : c < n) : wpFun0 n (wpInv0 n c) = c := by
  dsimp only [wpFun0, wpInv0]; split_ifs <;> omega

private def wpFun1 (n k : ℕ) : ℕ :=
  if k = n - 2 then 0 else if k = n - 1 then 1 else n - 1 - k

private def wpInv1 (n c : ℕ) : ℕ :=
  if c = 0 then n - 2 else if c = 1 then n - 1 else n - 1 - c

private theorem wpFun1_lt {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) : wpFun1 n k < n := by
  dsimp only [wpFun1]; split_ifs <;> omega

private theorem wpInv1_lt {n c : ℕ} (hn : 3 ≤ n) (hc : c < n) : wpInv1 n c < n := by
  dsimp only [wpInv1]; split_ifs <;> omega

private theorem wpInv1_fun1 {n k : ℕ} (hn : 3 ≤ n) (hk : k < n) : wpInv1 n (wpFun1 n k) = k := by
  dsimp only [wpFun1, wpInv1]
  by_cases h2 : k = n - 2
  · simp [h2]
  · by_cases h1 : k = n - 1
    · simp [h1, show n - 1 ≠ n - 2 by omega]
    · have hne0 : n - 1 - k ≠ 0 := by omega
      have hne1 : n - 1 - k ≠ 1 := by omega
      simp [h2, h1, hne0, hne1]; omega

private theorem wpFun1_inv1 {n c : ℕ} (hn : 3 ≤ n) (hc : c < n) : wpFun1 n (wpInv1 n c) = c := by
  dsimp only [wpFun1, wpInv1]; split_ifs <;> omega

private def wpTestBallot0 {n : ℕ} (hn : 3 ≤ n) : Ballot n :=
  Equiv.mk (fun rk => ⟨wpFun0 n rk.1, wpFun0_lt hn rk.2⟩)
    (fun c => ⟨wpInv0 n c.1, wpInv0_lt hn c.2⟩)
    (fun _ => Fin.ext (wpInv0_fun0 hn))
    (fun c => Fin.ext (wpFun0_inv0 hn c.2))

private def wpTestBallot1 {n : ℕ} (hn : 3 ≤ n) : Ballot n :=
  Equiv.mk (fun rk => ⟨wpFun1 n rk.1, wpFun1_lt hn rk.2⟩)
    (fun c => ⟨wpInv1 n c.1, wpInv1_lt hn c.2⟩)
    (fun rk => Fin.ext (wpInv1_fun1 hn rk.2))
    (fun c => Fin.ext (wpFun1_inv1 hn c.2))

/-- Theorem 8 sentence 2 (Weak Pareto + IIA formulation): for `3 ≤ n`, a positional method
`positionalWeakOrder w` satisfies Weak Pareto and IIA on $\mathbb{ST}_A^n$ for all `N ≥ 1` iff
`IsPosBordaAffineWeights w`. -/
theorem positionalWeakOrder_iia_and_wp_iff_isPosBordaAffineWeights {n : ℕ} (hn : 3 ≤ n)
    (w : Fin n → ℝ) :
    ((∀ N : ℕ, 1 ≤ N → SatisfiesWeakParetoOn
        (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
        (positionalWeakOrder w)) ∧
      (∀ N : ℕ, SatisfiesIIAOn
        (fun P : Profile N n => profilePairVec P ∈ stronglyTransitiveSubspace n)
        (positionalWeakOrder w))) ↔ IsPosBordaAffineWeights w := by
  refine ⟨fun ⟨hwp, hiia⟩ => ?_, fun hw => ⟨fun N hN =>
    (positionalWeakOrder_satisfies_arrow_positive_on_st hw hN).2.1, fun N =>
      positionalWeakOrder_satisfiesIIAOn_st_of_isBordaAffineWeights hw.isBordaAffineWeights⟩⟩
  have hw_aff := (positionalWeakOrder_iiaOn_st_iff_isBordaAffineWeights hn w).mp hiia
  obtain ⟨a, b, h⟩ := hw_aff
  let P₂ : Profile 2 n := ![wpTestBallot0 hn, wpTestBallot1 hn]
  have r0 : ∀ c : Fin n, (ballotRank (wpTestBallot0 hn) c : ℕ) =
      if (c : ℕ) = 0 then 0 else if (c : ℕ) = 1 then n - 1 else (c : ℕ) - 1 := fun c => by
    rw [ballotRank_def]; rfl
  have r1 : ∀ c : Fin n, (ballotRank (wpTestBallot1 hn) c : ℕ) =
      if (c : ℕ) = 0 then n - 2 else if (c : ℕ) = 1 then n - 1 else n - 1 - (c : ℕ) := fun c => by
    rw [ballotRank_def]; rfl
  have hP2_mem : profilePairVec P₂ ∈ stronglyTransitiveSubspace n := by
    rw [mem_stronglyTransitiveSubspace_iff, isStronglyTransitive_iff_exists_potential]
    refine ⟨fun c => if (c : ℕ) = 1 then (-1 : ℝ) else 0, fun i j => ?_⟩
    by_cases hij : i = j
    · subst hij; simp
    · rw [asymEntry_profilePairVec_of_ne P₂ hij, pairTally_eq_sum_ite, Fin.sum_univ_two]
      have ht : ((if ballotPrefers (P₂ 0) i j then (1 : ℝ) else 0) +
          if ballotPrefers (P₂ 1) i j then 1 else 0) =
          1 + (if (i : ℕ) = 1 then (-1 : ℝ) else 0) - (if (j : ℕ) = 1 then (-1 : ℝ) else 0) := by
        simp only [P₂, Matrix.cons_val_zero, Matrix.cons_val_one, ballotPrefers_def, r0, r1]
        have hi := i.2; have hj := j.2
        have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        split_ifs <;> norm_num <;> omega
      simp only [Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero]
      rw [ht]; ring
  have hpref0 : ballotPrefers (P₂ 0) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    change ballotPrefers (wpTestBallot0 hn) ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [ballotPrefers_def, r0, r0]; simp; omega
  have hpref1 : ballotPrefers (P₂ 1) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    change ballotPrefers (wpTestBallot1 hn) ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [ballotPrefers_def, r1, r1]; simp; omega
  have hpref : ∀ v : Fin 2, ballotPrefers (P₂ v) ⟨0, by omega⟩ ⟨1, by omega⟩ := fun v => by
    fin_cases v
    · exact hpref0
    · exact hpref1
  have hwp2 := hwp 2 (by omega)
  rw [satisfiesWeakParetoOn_def] at hwp2
  have hsoc := hwp2 P₂ hP2_mem ⟨0, by omega⟩ ⟨1, by omega⟩ hpref
  rw [strictOfWeak_positionalWeakOrder_iff, positionalScore_eq_add_mul_bordaScore h,
    positionalScore_eq_add_mul_bordaScore h] at hsoc
  have hsub := bordaScore_sub_eq_mul_stProj P₂ ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [stProj_eq_self_iff.mpr hP2_mem] at hsub
  have hd01 : asymEntry (profilePairVec P₂) ⟨0, by omega⟩ ⟨1, by omega⟩ = 1 := by
    rw [asymEntry_profilePairVec_of_ne P₂ (by simp [Fin.ext_iff]), pairTally_eq_sum_ite,
      Fin.sum_univ_two]
    have h0' : (if ballotPrefers (P₂ 0) ⟨0, by omega⟩ ⟨1, by omega⟩ then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun hh => absurd hpref0 hh)
    have h1' : (if ballotPrefers (P₂ 1) ⟨0, by omega⟩ ⟨1, by omega⟩ then 1 else 0) = 1 :=
      ite_eq_left_iff.mpr (fun hh => absurd hpref1 hh)
    rw [h0', h1']; norm_num
  rw [hd01, mul_one] at hsub
  have ha : 0 < a := by
    have hb_eq : bordaScore P₂ ⟨0, by omega⟩ = bordaScore P₂ ⟨1, by omega⟩ + (n : ℝ) := by linarith
    rw [hb_eq] at hsoc
    have hmul : 0 < a * (n : ℝ) := by linarith
    exact (mul_pos_iff_of_pos_right (Nat.cast_pos.mpr (by omega))).mp hmul
  exact ⟨a, b, ha, h⟩

end Papers.arxiv_2204_13230
