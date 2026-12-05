module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald Saari, "Connecting Arrow's
   Theorem, Voting Theory, and the Traveling Salesperson Problem", arXiv:2204.13230,
   https://arxiv.org/abs/2204.13230. Original paper copyright (c) 2022 Donald Saari, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2204_13230.VotingBorda

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Kemeny's Rule, Borda Count Comparisons, and $n = 3, 4$ Converses

This module formalizes Kemeny sign vectors and the Euclidean closest-point characterization of
Kemeny's rule, unconditional Kemeny–Borda–Condorcet ranking comparisons, and sharp $n \in \{3, 4\}$
converses of Theorem , under standard Lean axioms. Concrete and general
$n \ge 5$ counterexamples (and the $n = 4$ Kemeny-tie sharpness witness) live in
`KemenyCounterexamples.lean`, while Intensity of IIA (IIIA) is formalized in `Arrow.lean`.

## Main declarations

* `Papers.arxiv_2204_13230.permSignVec`, `Papers.arxiv_2204_13230.kemenyScore`,
  `Papers.arxiv_2204_13230.IsKemenyOptimal`, `Papers.arxiv_2204_13230.IsUniqueKemenyOptimal`:
  Kemeny $\pm 1$ sign vectors on ordered pairs, Kemeny score inner-product and Euclidean
  closest-point equivalence, and uniqueness criteria.
* `Papers.arxiv_2204_13230.IsBordaWinner`, `Papers.arxiv_2204_13230.IsBordaLoser`,
  `Papers.arxiv_2204_13230.IsUniqueBordaWinner`,
  `Papers.arxiv_2204_13230.IsUniqueBordaLoser`,
  `Papers.arxiv_2204_13230.bordaScore_kemenyBot_le_kemenyTop`,
  `Papers.arxiv_2204_13230.bordaScore_condorcetLoser_lt_condorcetWinner`:
  unconditional Kemeny-top over Kemeny-bottom and Condorcet-winner over Condorcet-loser Borda
  inequalities.
* `Papers.arxiv_2204_13230.asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin3`,
  `Papers.arxiv_2204_13230.asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin4`,
  `Papers.arxiv_2204_13230.ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin3`,
  `Papers.arxiv_2204_13230.ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4`:
  sharp $n = 3, 4$ converses of Theorem .

## Source correspondence

* Kemeny's projection and Kemeny–Borda comparisons (Section 2, ,
  Section 5 ): `permSignVec`, `kemenyScore`, `IsKemenyOptimal`,
  `IsUniqueKemenyOptimal`, `bordaScore_kemenyBot_le_kemenyTop`,
  `bordaScore_condorcetLoser_lt_condorcetWinner`,
  `asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin3`,
  `asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin4`,
  `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin3`,
  `ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4`.

## Formalization Notes

See `Papers/arxiv_2204_13230/KemenyCounterexamples.lean` and `README.md#formalization-notes`
for  ($n \ge 5$ converse failure and $n = 4$ non-unique Kemeny tie
nuance).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2204_13230

/-! ### 1. Kemeny Sign Vectors, Kemeny Score, and Euclidean Closest-Point Characterization -/

private def permSignFun {n : ℕ} (σ : Ballot n) (i j : Fin n) : ℝ :=
  if i = j then 0 else if ballotPrefers σ i j then 1 else -1

private theorem permSignFun_swap {n : ℕ} (σ : Ballot n) (i j : Fin n) :
    permSignFun σ j i = -permSignFun σ i j := by
  dsimp only [permSignFun]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    have hiff : ballotPrefers σ j i ↔ ¬ ballotPrefers σ i j :=
      (not_ballotPrefers_iff_of_ne σ hij).symm
    simp only [hij, hji, ↓reduceIte, hiff]
    split_ifs <;> ring

/-- Skew-symmetric $\pm 1$ Kemeny sign vector in $\mathbb{R}_A^{\binom{n}{2}}$ representing a strict
linear ballot `σ`. -/
def permSignVec {n : ℕ} (σ : Ballot n) : AsymPairSpace n :=
  ofSkewFun (permSignFun σ) (permSignFun_swap σ)

theorem permSignVec_def {n : ℕ} (σ : Ballot n) :
    permSignVec σ =
      ofSkewFun (fun i j => if i = j then 0 else if ballotPrefers σ i j then (1 : ℝ) else -1)
        (fun i j => by
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            have hiff : ballotPrefers σ j i ↔ ¬ ballotPrefers σ i j :=
              (not_ballotPrefers_iff_of_ne σ hij).symm
            simp only [hij, hji, ↓reduceIte, hiff]
            split_ifs <;> ring) := by
  rfl

@[simp, grind =]
theorem asymEntry_permSignVec {n : ℕ} (σ : Ballot n) (i j : Fin n) :
    asymEntry (permSignVec σ) i j =
      if i = j then 0 else if ballotPrefers σ i j then 1 else -1 :=
  asymEntry_ofSkewFun (permSignFun σ) (permSignFun_swap σ) i j

theorem asymEntry_permSignVec_of_prefers {n : ℕ} {σ : Ballot n} {i j : Fin n}
    (h : ballotPrefers σ i j) : asymEntry (permSignVec σ) i j = 1 := by
  rw [asymEntry_permSignVec]
  simp only [ballotPrefers_ne h, h, ↓reduceIte]

theorem asymEntry_permSignVec_of_prefers_swap {n : ℕ} {σ : Ballot n} {i j : Fin n}
    (h : ballotPrefers σ j i) : asymEntry (permSignVec σ) i j = -1 := by
  rw [asymEntry_permSignVec]
  simp only [(ballotPrefers_ne h).symm, ballotPrefers_asymm h, ↓reduceIte]

/-- Every Kemeny sign vector has squared Euclidean norm $\binom{n}{2}$. -/
theorem norm_sq_permSignVec {n : ℕ} (σ : Ballot n) :
    ‖permSignVec σ‖ ^ 2 = (n.choose 2 : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  have hterm : ∀ p : OrderedPair n,
      ⟪permSignVec σ p, permSignVec σ p⟫_ℝ = (1 : ℝ) := fun p => by
    have hlt : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    have he : permSignVec σ p = asymEntry (permSignVec σ) p.1.1 p.1.2 :=
      (asymEntry_of_lt (permSignVec σ) p.2).symm
    rw [he, asymEntry_permSignVec]
    simp only [hlt, ↓reduceIte, RCLike.inner_apply, conj_trivial]
    split_ifs <;> norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, card_orderedPair, nsmul_eq_mul, mul_one]

/-- Kemeny agreement score of ballot `σ` with skew-symmetric pairwise vector `d`. -/
def kemenyScore {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if ballotPrefers σ i j then asymEntry d i j else 0

theorem kemenyScore_def {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    kemenyScore d σ =
      ∑ i : Fin n, ∑ j : Fin n, if ballotPrefers σ i j then asymEntry d i j else 0 := by
  rfl

/-- Kemeny score equals the Euclidean inner product $\langle d, \text{permSignVec}(\sigma)\rangle$.
-/
theorem kemenyScore_eq_inner_permSignVec {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    kemenyScore d σ = ⟪d, permSignVec σ⟫_ℝ := by
  rw [inner_asymPairSpace_eq_half_sum, kemenyScore_def]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, if ballotPrefers σ i j then asymEntry d i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if ballotPrefers σ j i then -asymEntry d i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [asymEntry_swap d j i]
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n, asymEntry d i j * asymEntry (permSignVec σ) i j) =
        (∑ i : Fin n, ∑ j : Fin n, if ballotPrefers σ i j then asymEntry d i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n, if ballotPrefers σ j i then -asymEntry d i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [asymEntry_permSignVec]
    by_cases hij : i = j
    · subst hij; simp
    · have hiff := not_ballotPrefers_iff_of_ne σ hij
      split_ifs <;> first | exfalso; tauto | ring
  linarith

/-- Squared Euclidean distance from `d` to `permSignVec σ` in terms of `kemenyScore d σ`. -/
theorem norm_sub_permSignVec_sq {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    ‖d - permSignVec σ‖ ^ 2 = ‖d‖ ^ 2 + (n.choose 2 : ℝ) - 2 * kemenyScore d σ := by
  rw [norm_sub_sq_real, norm_sq_permSignVec, ← kemenyScore_eq_inner_permSignVec]
  ring

/-- Difference of Kemeny scores equals twice the sum of `d_{i, j}` over reversed pairs. -/
theorem kemenyScore_sub_kemenyScore {n : ℕ} (d : AsymPairSpace n) (σ τ : Ballot n) :
    kemenyScore d σ - kemenyScore d τ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
        if ballotPrefers σ i j ∧ ballotPrefers τ j i then asymEntry d i j else 0 := by
  have h1 :
      kemenyScore d σ - kemenyScore d τ =
        ∑ i : Fin n, ∑ j : Fin n,
          ((if ballotPrefers σ i j then asymEntry d i j else 0) -
            (if ballotPrefers τ i j then asymEntry d i j else 0)) := by
    simp only [kemenyScore_def, ← Finset.sum_sub_distrib]
  have h2 :
      (∑ i : Fin n, ∑ j : Fin n,
          if ballotPrefers σ i j ∧ ballotPrefers τ j i then asymEntry d i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          if ballotPrefers σ j i ∧ ballotPrefers τ i j then -asymEntry d i j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [asymEntry_swap d j i]
  have h3 :
      (∑ i : Fin n, ∑ j : Fin n,
          ((if ballotPrefers σ i j then asymEntry d i j else 0) -
            (if ballotPrefers τ i j then asymEntry d i j else 0))) =
        (∑ i : Fin n, ∑ j : Fin n,
            if ballotPrefers σ i j ∧ ballotPrefers τ j i then asymEntry d i j else 0) +
          ∑ i : Fin n, ∑ j : Fin n,
            if ballotPrefers σ j i ∧ ballotPrefers τ i j then -asymEntry d i j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · have hiff₁ := not_ballotPrefers_iff_of_ne σ hij
      have hiff₂ := not_ballotPrefers_iff_of_ne τ hij
      split_ifs <;> first | exfalso; tauto | ring
  linarith

/-- Ballot `σ` is Kemeny-optimal for `d` if it maximizes `kemenyScore d`. -/
def IsKemenyOptimal {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) : Prop :=
  ∀ τ : Ballot n, kemenyScore d τ ≤ kemenyScore d σ

theorem isKemenyOptimal_def {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    IsKemenyOptimal d σ ↔ ∀ τ : Ballot n, kemenyScore d τ ≤ kemenyScore d σ := Iff.rfl

/-- Kemeny optimality is equivalent to minimizing Euclidean distance to `permSignVec τ`. -/
theorem isKemenyOptimal_iff_norm_sub_le {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    IsKemenyOptimal d σ ↔ ∀ τ : Ballot n, ‖d - permSignVec σ‖ ≤ ‖d - permSignVec τ‖ := by
  refine forall_congr' fun τ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_permSignVec_sq,
    norm_sub_permSignVec_sq]
  constructor <;> intro h <;> linarith

/-- Ballot `σ` is the unique Kemeny-optimal ranking for `d`. -/
def IsUniqueKemenyOptimal {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) : Prop :=
  ∀ τ : Ballot n, τ ≠ σ → kemenyScore d τ < kemenyScore d σ

theorem isUniqueKemenyOptimal_def {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    IsUniqueKemenyOptimal d σ ↔ ∀ τ : Ballot n, τ ≠ σ → kemenyScore d τ < kemenyScore d σ :=
  Iff.rfl

theorem IsUniqueKemenyOptimal.isKemenyOptimal {n : ℕ} {d : AsymPairSpace n} {σ : Ballot n}
    (h : IsUniqueKemenyOptimal d σ) : IsKemenyOptimal d σ := fun τ => by
  by_cases hτ : τ = σ
  · subst hτ; exact le_rfl
  · exact le_of_lt (h τ hτ)

/-- Unique Kemeny optimality is equivalent to strictly minimizing Euclidean distance to
`permSignVec`. -/
theorem isUniqueKemenyOptimal_iff_norm_sub_lt {n : ℕ} (d : AsymPairSpace n) (σ : Ballot n) :
    IsUniqueKemenyOptimal d σ ↔
      ∀ τ : Ballot n, τ ≠ σ → ‖d - permSignVec σ‖ < ‖d - permSignVec τ‖ := by
  refine forall₂_congr fun τ _ => ?_
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_permSignVec_sq,
    norm_sub_permSignVec_sq]
  constructor <;> intro h <;> linarith

/-- Every `d ∈ AsymPairSpace n` admits at least one Kemeny-optimal ranking. -/
theorem exists_isKemenyOptimal (n : ℕ) (d : AsymPairSpace n) :
    ∃ σ : Ballot n, IsKemenyOptimal d σ :=
  Finite.exists_max (kemenyScore d)

private theorem exists_reversed_pair_of_ne {n : ℕ} {σ τ : Ballot n} (hne : τ ≠ σ) :
    ∃ i j : Fin n, ballotPrefers σ i j ∧ ballotPrefers τ j i := by
  have hne' : ∃ r : Fin n, τ r ≠ σ r := by
    by_contra h
    push Not at h
    exact hne (Equiv.ext h)
  let s : Finset (Fin n) := Finset.univ.filter fun r : Fin n => τ r ≠ σ r
  have hs : s.Nonempty := by
    obtain ⟨r, hr⟩ := hne'
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let r : Fin n := s.min' hs
  have hr_mem : r ∈ s := Finset.min'_mem s hs
  have hr_ne : τ r ≠ σ r := (Finset.mem_filter.mp hr_mem).2
  have hmin : ∀ r' : Fin n, r' < r → τ r' = σ r' := fun r' hr' => by
    by_contra hneq
    have hr'_mem : r' ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ r', hneq⟩
    exact not_le_of_gt hr' (Finset.min'_le s r' hr'_mem)
  refine ⟨σ r, τ r, ?_, ?_⟩
  · rw [ballotPrefers_iff_rank_lt, ballotRank_apply]
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 := hmin (ballotRank σ (τ r)) hlt
      rw [apply_ballotRank] at h1
      exact ne_of_lt hlt (τ.injective h1)
    · have h1 := congrArg σ heq
      rw [apply_ballotRank] at h1
      exact hr_ne h1
  · rw [ballotPrefers_iff_rank_lt, ballotRank_apply]
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 := hmin (ballotRank τ (σ r)) hlt
      rw [apply_ballotRank] at h1
      exact ne_of_lt hlt (σ.injective h1).symm
    · have h1 := congrArg τ heq
      rw [apply_ballotRank] at h1
      exact hr_ne h1.symm

/-- If `d_{i, j} > 0` whenever `σ` prefers `i` over `j`, then `σ` is the unique Kemeny-optimal
ranking for `d`. -/
theorem isUniqueKemenyOptimal_of_strict_pos {n : ℕ} {d : AsymPairSpace n} {σ : Ballot n}
    (hpos : ∀ i j : Fin n, ballotPrefers σ i j → 0 < asymEntry d i j) :
    IsUniqueKemenyOptimal d σ := by
  intro τ hne
  obtain ⟨i₀, j₀, hσ₀, hτ₀⟩ := exists_reversed_pair_of_ne hne
  have hdiff := kemenyScore_sub_kemenyScore d σ τ
  have hnonneg : ∀ i : Fin n, ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (0 : ℝ) ≤ if ballotPrefers σ i j ∧ ballotPrefers τ j i then asymEntry d i j else 0 :=
    fun i j _ => by
      split_ifs with h
      · exact le_of_lt (hpos i j h.1)
      · exact le_rfl
  have hterm_pos :
      0 < if ballotPrefers σ i₀ j₀ ∧ ballotPrefers τ j₀ i₀ then asymEntry d i₀ j₀ else 0 := by
    simp only [hσ₀, hτ₀, and_self, ↓reduceIte]
    exact hpos i₀ j₀ hσ₀
  have hinner_pos :
      0 < ∑ j : Fin n,
        if ballotPrefers σ i₀ j ∧ ballotPrefers τ j i₀ then asymEntry d i₀ j else 0 :=
    Finset.sum_pos' (fun j hj => hnonneg i₀ j hj) ⟨j₀, Finset.mem_univ j₀, hterm_pos⟩
  have hsum_pos :
      0 < ∑ i : Fin n, ∑ j : Fin n,
        if ballotPrefers σ i j ∧ ballotPrefers τ j i then asymEntry d i j else 0 :=
    Finset.sum_pos'
      (fun i _ => Finset.sum_nonneg fun j hj => hnonneg i j hj)
      ⟨i₀, Finset.mem_univ i₀, hinner_pos⟩
  linarith

private def shiftLeftPerm {n : ℕ} (hn : 1 ≤ n) : Equiv.Perm (Fin n) where
  toFun r := ⟨(r.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun r := ⟨(r.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv r := by
    ext; dsimp only; have hr := r.2
    rcases Nat.lt_or_ge (r.1 + 1) n with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt, show r.1 + 1 + (n - 1) = r.1 + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    · rw [show r.1 + 1 = n by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
  right_inv r := by
    ext; dsimp only; have hr := r.2
    by_cases hr0 : r.1 = 0
    · rw [hr0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · rw [show r.1 + (n - 1) = (r.1 - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : r.1 - 1 < n),
        show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt hr]

private def moveTopToBot {n : ℕ} (hn : 1 ≤ n) (σ : Ballot n) : Ballot n :=
  (shiftLeftPerm hn).trans σ

private def moveBotToTop {n : ℕ} (hn : 1 ≤ n) (σ : Ballot n) : Ballot n :=
  (shiftLeftPerm hn).symm.trans σ

private theorem moveTopToBot_ne {n : ℕ} (hn : 2 ≤ n) (σ : Ballot n) :
    moveTopToBot (by omega) σ ≠ σ := by
  intro h
  have h0 := congrArg (fun τ : Ballot n => τ ⟨0, by omega⟩) h
  have hs0 : shiftLeftPerm (by omega : 1 ≤ n) ⟨0, by omega⟩ = ⟨1, hn⟩ := by
    ext; dsimp [shiftLeftPerm]; rw [Nat.mod_eq_of_lt hn]
  change σ (shiftLeftPerm (by omega) ⟨0, by omega⟩) = σ ⟨0, by omega⟩ at h0
  rw [hs0] at h0
  have h01 := congrArg Fin.val (σ.injective h0)
  dsimp at h01; omega

private theorem moveBotToTop_ne {n : ℕ} (hn : 2 ≤ n) (σ : Ballot n) :
    moveBotToTop (by omega) σ ≠ σ := by
  intro h
  have h0 := congrArg (fun τ : Ballot n => τ ⟨0, by omega⟩) h
  have hs0 : (shiftLeftPerm (by omega : 1 ≤ n)).symm ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by
    ext; dsimp [shiftLeftPerm]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  change σ ((shiftLeftPerm (by omega)).symm ⟨0, by omega⟩) = σ ⟨0, by omega⟩ at h0
  rw [hs0] at h0
  have h0n := congrArg Fin.val (σ.injective h0)
  dsimp at h0n; omega

private theorem ballotRank_val_eq_iff {n : ℕ} (σ : Ballot n) (c r : Fin n) :
    (ballotRank σ c : ℕ) = (r : ℕ) ↔ c = σ r := by
  rw [ballotRank_def, ← Fin.ext_iff, Equiv.symm_apply_eq]

private theorem ballotRank_moveTopToBot {n : ℕ} (hn : 1 ≤ n) (σ : Ballot n) (c : Fin n) :
    (ballotRank (moveTopToBot hn σ) c : ℕ) =
      if c = σ ⟨0, hn⟩ then n - 1 else (ballotRank σ c : ℕ) - 1 := by
  rw [ballotRank_def, ballotRank_def]
  change ((σ.symm c : ℕ) + (n - 1)) % n = _
  have hr := (σ.symm c).2
  by_cases hc : c = σ ⟨0, hn⟩
  · subst hc
    simp only [Equiv.symm_apply_apply, zero_add,
      Nat.mod_eq_of_lt (by omega : n - 1 < n), ↓reduceIte]
  · have hne : (σ.symm c : ℕ) ≠ 0 := mt (fun h => hc (σ.symm.injective (Fin.ext (by simp [h])))) id
    simp only [hc, ↓reduceIte]
    rw [show (σ.symm c : ℕ) + (n - 1) = ((σ.symm c : ℕ) - 1) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem ballotRank_moveBotToTop {n : ℕ} (hn : 1 ≤ n) (σ : Ballot n) (c : Fin n) :
    (ballotRank (moveBotToTop hn σ) c : ℕ) =
      if c = σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then 0 else (ballotRank σ c : ℕ) + 1 := by
  rw [ballotRank_def, ballotRank_def]
  change ((σ.symm c : ℕ) + 1) % n = _
  have hr := (σ.symm c).2
  by_cases hc : c = σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hc
    simp only [Equiv.symm_apply_apply, show n - 1 + 1 = n by omega, Nat.mod_self, ↓reduceIte]
  · have hne : (σ.symm c : ℕ) ≠ n - 1 :=
      mt (fun h => hc (σ.symm.injective (Fin.ext (by simp [h])))) id
    simp only [hc, ↓reduceIte]; rw [Nat.mod_eq_of_lt (by omega)]

private theorem kemenyScore_sub_moveTopToBot {n : ℕ} (hn : 1 ≤ n) (d : AsymPairSpace n)
    (σ : Ballot n) :
    kemenyScore d σ - kemenyScore d (moveTopToBot hn σ) =
      2 * asymVertexSum d (σ ⟨0, hn⟩) := by
  rw [kemenyScore_sub_kemenyScore, asymVertexSum_def]
  have hterm : ∀ i j : Fin n,
      (if ballotPrefers σ i j ∧ ballotPrefers (moveTopToBot hn σ) j i
        then asymEntry d i j else 0) =
        if i = σ ⟨0, hn⟩ then asymEntry d (σ ⟨0, hn⟩) j else 0 := fun i j => by
    simp only [ballotPrefers_def, ballotRank_moveTopToBot]
    have hri := (ballotRank σ i).2; have hrj := (ballotRank σ j).2
    have hi0 := ballotRank_val_eq_iff σ i ⟨0, hn⟩
    have hj0 := ballotRank_val_eq_iff σ j ⟨0, hn⟩
    by_cases hi : i = σ ⟨0, hn⟩ <;> by_cases hj : j = σ ⟨0, hn⟩
    · subst hi hj; simp
    · subst hi; simp only [hj, hi0.mpr rfl, ↓reduceIte]
      have hne : (ballotRank σ j : ℕ) ≠ 0 := mt hj0.mp hj
      split_ifs with h <;> [rfl; (exfalso; exact h ⟨by omega, by omega⟩)]
    · subst hj; simp only [hi, hj0.mpr rfl, ↓reduceIte]
      have hne : (ballotRank σ i : ℕ) ≠ 0 := mt hi0.mp hi
      split_ifs with h <;> [(exfalso; omega); rfl]
    · simp only [hi, hj, ↓reduceIte]
      have h1 : (ballotRank σ i : ℕ) ≠ 0 := mt hi0.mp hi
      have h2 : (ballotRank σ j : ℕ) ≠ 0 := mt hj0.mp hj
      split_ifs with h <;> [(exfalso; omega); rfl]
  simp_rw [hterm]; rw [Finset.sum_comm]; simp

private theorem kemenyScore_sub_moveBotToTop {n : ℕ} (hn : 1 ≤ n) (d : AsymPairSpace n)
    (σ : Ballot n) :
    kemenyScore d σ - kemenyScore d (moveBotToTop hn σ) =
      -2 * asymVertexSum d (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) := by
  rw [kemenyScore_sub_kemenyScore, asymVertexSum_def]
  have hterm : ∀ i j : Fin n,
      (if ballotPrefers σ i j ∧ ballotPrefers (moveBotToTop hn σ) j i
        then asymEntry d i j else 0) =
        if j = σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ then
          asymEntry d i (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)
        else 0 := fun i j => by
    simp only [ballotPrefers_def, ballotRank_moveBotToTop]
    have hri := (ballotRank σ i).2; have hrj := (ballotRank σ j).2
    have hi0 := ballotRank_val_eq_iff σ i ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hj0 := ballotRank_val_eq_iff σ j ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    by_cases hj : j = σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ <;>
      by_cases hi : i = σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    · subst hi hj; simp
    · subst hj; simp only [hi, hj0.mpr rfl, ↓reduceIte]
      have hne : (ballotRank σ i : ℕ) ≠ n - 1 := mt hi0.mp hi
      split_ifs with h <;> [rfl; (exfalso; exact h ⟨by omega, by omega⟩)]
    · subst hi; simp only [hj, hi0.mpr rfl, ↓reduceIte]
      have hne : (ballotRank σ j : ℕ) ≠ n - 1 := mt hj0.mp hj
      split_ifs with h <;> [(exfalso; omega); rfl]
    · simp only [hi, hj, ↓reduceIte]
      have h1 : (ballotRank σ i : ℕ) ≠ n - 1 := mt hi0.mp hi
      have h2 : (ballotRank σ j : ℕ) ≠ n - 1 := mt hj0.mp hj
      split_ifs with h <;> [(exfalso; omega); rfl]
  simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hneg :
      (∑ i : Fin n, asymEntry d i (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) =
        -∑ k : Fin n, asymEntry d (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) k := by
    have h1 : ∀ i : Fin n,
        asymEntry d i (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) =
          -asymEntry d (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) i := fun i => asymEntry_swap d _ i
    simp_rw [h1, Finset.sum_neg_distrib]
  rw [hneg]; ring

/-! ### 2. Borda Winners/Losers and Kemeny–Borda–Condorcet Comparisons -/

/-- Candidate `j` is a (weak) Borda winner in profile `P`. -/
def IsBordaWinner {N n : ℕ} (P : Profile N n) (j : Fin n) : Prop :=
  ∀ k : Fin n, bordaScore P k ≤ bordaScore P j

theorem isBordaWinner_def {N n : ℕ} (P : Profile N n) (j : Fin n) :
    IsBordaWinner P j ↔ ∀ k : Fin n, bordaScore P k ≤ bordaScore P j := Iff.rfl

/-- Candidate `j` is a (weak) Borda loser in profile `P`. -/
def IsBordaLoser {N n : ℕ} (P : Profile N n) (j : Fin n) : Prop :=
  ∀ k : Fin n, bordaScore P j ≤ bordaScore P k

theorem isBordaLoser_def {N n : ℕ} (P : Profile N n) (j : Fin n) :
    IsBordaLoser P j ↔ ∀ k : Fin n, bordaScore P j ≤ bordaScore P k := Iff.rfl

/-- Candidate `j` is the unique Borda winner in profile `P`. -/
def IsUniqueBordaWinner {N n : ℕ} (P : Profile N n) (j : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ j → bordaScore P k < bordaScore P j

theorem isUniqueBordaWinner_def {N n : ℕ} (P : Profile N n) (j : Fin n) :
    IsUniqueBordaWinner P j ↔ ∀ k : Fin n, k ≠ j → bordaScore P k < bordaScore P j := Iff.rfl

/-- Candidate `j` is the unique Borda loser in profile `P`. -/
def IsUniqueBordaLoser {N n : ℕ} (P : Profile N n) (j : Fin n) : Prop :=
  ∀ k : Fin n, k ≠ j → bordaScore P j < bordaScore P k

theorem isUniqueBordaLoser_def {N n : ℕ} (P : Profile N n) (j : Fin n) :
    IsUniqueBordaLoser P j ↔ ∀ k : Fin n, k ≠ j → bordaScore P j < bordaScore P k := Iff.rfl

theorem IsUniqueBordaWinner.isBordaWinner {N n : ℕ} {P : Profile N n} {j : Fin n}
    (h : IsUniqueBordaWinner P j) : IsBordaWinner P j := fun k => by
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact le_of_lt (h k hkj)

theorem IsUniqueBordaLoser.isBordaLoser {N n : ℕ} {P : Profile N n} {j : Fin n}
    (h : IsUniqueBordaLoser P j) : IsBordaLoser P j := fun k => by
  by_cases hkj : k = j
  · subst hkj; exact le_rfl
  · exact le_of_lt (h k hkj)

private theorem asymVertexSum_pos_of_max {n : ℕ} {d : AsymPairSpace n} {w l : Fin n}
    (hmax : ∀ k : Fin n, asymVertexSum d k ≤ asymVertexSum d w)
    (hlt : asymVertexSum d l < asymVertexSum d w) :
    0 < asymVertexSum d w := by
  have hsum : ∑ k : Fin n, asymVertexSum d k < ∑ _ : Fin n, asymVertexSum d w :=
    Finset.sum_lt_sum (fun k _ => hmax k) ⟨l, Finset.mem_univ l, hlt⟩
  rw [sum_asymVertexSum_eq_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  exact pos_of_mul_pos_right hsum (Nat.cast_nonneg n)

private theorem asymVertexSum_neg_of_min {n : ℕ} {d : AsymPairSpace n} {w l : Fin n}
    (hmin : ∀ k : Fin n, asymVertexSum d l ≤ asymVertexSum d k)
    (hlt : asymVertexSum d l < asymVertexSum d w) :
    asymVertexSum d l < 0 := by
  have hsum : ∑ _ : Fin n, asymVertexSum d l < ∑ k : Fin n, asymVertexSum d k :=
    Finset.sum_lt_sum (fun k _ => hmin k) ⟨w, Finset.mem_univ w, hlt⟩
  rw [sum_asymVertexSum_eq_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hpos : 0 < (n : ℝ) * (-asymVertexSum d l) := by linarith
  linarith [pos_of_mul_pos_right hpos (Nat.cast_nonneg n)]

theorem asymVertexSum_kemenyTop_nonneg {n : ℕ} (hn : 1 ≤ n) {d : AsymPairSpace n} {σ : Ballot n}
    (hopt : IsKemenyOptimal d σ) : 0 ≤ asymVertexSum d (σ ⟨0, hn⟩) := by
  have h := kemenyScore_sub_moveTopToBot hn d σ
  linarith [hopt (moveTopToBot hn σ)]

theorem asymVertexSum_kemenyBot_nonpos {n : ℕ} (hn : 1 ≤ n) {d : AsymPairSpace n} {σ : Ballot n}
    (hopt : IsKemenyOptimal d σ) :
    asymVertexSum d (σ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ≤ 0 := by
  have h := kemenyScore_sub_moveBotToTop hn d σ
  linarith [hopt (moveBotToTop hn σ)]

theorem asymVertexSum_kemenyTop_pos_of_unique {n : ℕ} (hn : 2 ≤ n) {d : AsymPairSpace n}
    {σ : Ballot n} (hopt : IsUniqueKemenyOptimal d σ) :
    0 < asymVertexSum d (σ ⟨0, by omega⟩) := by
  have h := kemenyScore_sub_moveTopToBot (by omega : 1 ≤ n) d σ
  linarith [hopt (moveTopToBot (by omega) σ) (moveTopToBot_ne hn σ)]

theorem asymVertexSum_kemenyBot_neg_of_unique {n : ℕ} (hn : 2 ≤ n) {d : AsymPairSpace n}
    {σ : Ballot n} (hopt : IsUniqueKemenyOptimal d σ) :
    asymVertexSum d (σ ⟨n - 1, by omega⟩) < 0 := by
  have h := kemenyScore_sub_moveBotToTop (by omega : 1 ≤ n) d σ
  linarith [hopt (moveBotToTop (by omega) σ) (moveBotToTop_ne hn σ)]

/-- Unconditional Kemeny–Borda inequality for all $n \ge 2$: the Borda score of the Kemeny
bottom-ranked candidate never exceeds that of the Kemeny top-ranked candidate. -/
theorem bordaScore_kemenyBot_le_kemenyTop {N n : ℕ} (hn : 2 ≤ n) {P : Profile N n} {σ : Ballot n}
    (hopt : IsKemenyOptimal (profilePairVec P) σ) :
    bordaScore P (σ ⟨n - 1, by omega⟩) ≤ bordaScore P (σ ⟨0, by omega⟩) := by
  have htop := asymVertexSum_kemenyTop_nonneg (by omega : 1 ≤ n) hopt
  have hbot := asymVertexSum_kemenyBot_nonpos (by omega : 1 ≤ n) hopt
  linarith [bordaScore_sub_bordaScore P (σ ⟨0, by omega⟩) (σ ⟨n - 1, by omega⟩)]

/-- Strict Kemeny–Borda inequality for all $n \ge 2$ when the Kemeny ranking is unique. -/
theorem bordaScore_kemenyBot_lt_kemenyTop_of_unique {N n : ℕ} (hn : 2 ≤ n) {P : Profile N n}
    {σ : Ballot n} (hopt : IsUniqueKemenyOptimal (profilePairVec P) σ) :
    bordaScore P (σ ⟨n - 1, by omega⟩) < bordaScore P (σ ⟨0, by omega⟩) := by
  have htop := asymVertexSum_kemenyTop_pos_of_unique hn hopt
  have hbot := asymVertexSum_kemenyBot_neg_of_unique hn hopt
  linarith [bordaScore_sub_bordaScore P (σ ⟨0, by omega⟩) (σ ⟨n - 1, by omega⟩)]

/-- Whenever Borda scores are non-constant, a Kemeny top candidate cannot be a Borda loser. -/
theorem not_isBordaLoser_kemenyTop {N n : ℕ} (hn : 2 ≤ n) {P : Profile N n} {σ : Ballot n}
    {j k : Fin n} (hjk : bordaScore P j < bordaScore P k)
    (hopt : IsKemenyOptimal (profilePairVec P) σ) :
    ¬ IsBordaLoser P (σ ⟨0, by omega⟩) := by
  intro hloser
  have hmin : ∀ m : Fin n,
      asymVertexSum (profilePairVec P) (σ ⟨0, by omega⟩) ≤ asymVertexSum (profilePairVec P) m :=
    fun m => by linarith [hloser m, bordaScore_sub_bordaScore P m (σ ⟨0, by omega⟩)]
  have hlt :
      asymVertexSum (profilePairVec P) (σ ⟨0, by omega⟩) < asymVertexSum (profilePairVec P) k := by
    linarith [hloser j, bordaScore_sub_bordaScore P k (σ ⟨0, by omega⟩)]
  have hneg := asymVertexSum_neg_of_min hmin hlt
  have hnonneg := asymVertexSum_kemenyTop_nonneg (by omega : 1 ≤ n) hopt
  linarith

/-- Whenever Borda scores are non-constant, a Kemeny bottom candidate cannot be a Borda winner. -/
theorem not_isBordaWinner_kemenyBot {N n : ℕ} (hn : 2 ≤ n) {P : Profile N n} {σ : Ballot n}
    {j k : Fin n} (hjk : bordaScore P j < bordaScore P k)
    (hopt : IsKemenyOptimal (profilePairVec P) σ) :
    ¬ IsBordaWinner P (σ ⟨n - 1, by omega⟩) := by
  intro hwin
  have hmax : ∀ m : Fin n,
      asymVertexSum (profilePairVec P) m ≤ asymVertexSum (profilePairVec P) (σ ⟨n - 1, by omega⟩) :=
    fun m => by linarith [hwin m, bordaScore_sub_bordaScore P (σ ⟨n - 1, by omega⟩) m]
  have hlt : asymVertexSum (profilePairVec P) j <
      asymVertexSum (profilePairVec P) (σ ⟨n - 1, by omega⟩) := by
    linarith [hwin k, bordaScore_sub_bordaScore P (σ ⟨n - 1, by omega⟩) j]
  have hpos := asymVertexSum_pos_of_max hmax hlt
  have hnonpos := asymVertexSum_kemenyBot_nonpos (by omega : 1 ≤ n) hopt
  linarith

/-- Unconditional Condorcet–Borda ranking ($n \ge 2$): the Borda score of a Condorcet winner
strictly exceeds that of a Condorcet loser. -/
theorem bordaScore_condorcetLoser_lt_condorcetWinner {N n : ℕ} (hn : 2 ≤ n) {P : Profile N n}
    {w l : Fin n} (hw : IsCondorcetWinner (profilePairVec P) w)
    (hl : IsCondorcetLoser (profilePairVec P) l) :
    bordaScore P l < bordaScore P w :=
  (bordaScore_lt_iff_asymEntry_stProj_pos P w l).mpr
    (asymEntry_stProj_pos_of_condorcet hn hw hl)

private def permPairVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : AsymPairSpace n) :
    AsymPairSpace n :=
  ofSkewFun (fun i j => asymEntry d (σ i) (σ j)) (fun i j => asymEntry_swap d (σ i) (σ j))

@[simp]
private theorem asymEntry_permPairVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : AsymPairSpace n)
    (i j : Fin n) : asymEntry (permPairVec σ d) i j = asymEntry d (σ i) (σ j) :=
  asymEntry_ofSkewFun _ _ i j

@[simp]
private theorem asymVertexSum_permPairVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : AsymPairSpace n)
    (i : Fin n) : asymVertexSum (permPairVec σ d) i = asymVertexSum d (σ i) := by
  simp only [asymVertexSum_def, asymEntry_permPairVec]
  exact Equiv.sum_comp σ (fun k => asymEntry d (σ i) k)

private theorem asymEntry_stProj_permPairVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : AsymPairSpace n)
    (i j : Fin n) :
    asymEntry (stProj n (permPairVec σ d)) i j = asymEntry (stProj n d) (σ i) (σ j) := by
  simp [asymEntry_stProj, asymVertexSum_permPairVec]

private theorem isTransitivePairVec_permPairVec {n : ℕ} (σ : Equiv.Perm (Fin n))
    {d : AsymPairSpace n} (hd : IsTransitivePairVec d) :
    IsTransitivePairVec (permPairVec σ d) := by
  rw [isTransitivePairVec_def] at hd ⊢
  intro i j k hij hjk
  rw [asymEntry_permPairVec] at hij hjk ⊢
  exact hd (σ i) (σ j) (σ k) hij hjk

/-- Sharp $n = 3$ transitive converse of Theorem : if $P$ has
non-constant Borda scores and transitive pairwise majority `profilePairVec P`, then every Borda
winner strictly beats every Borda loser in pairwise majority. -/
theorem asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin3 {N : ℕ} {P : Profile N 3}
    {w l : Fin 3} (hw : IsBordaWinner P w) (hl : IsBordaLoser P l)
    (hstrict : bordaScore P l < bordaScore P w)
    (htrans : IsTransitivePairVec (profilePairVec P)) :
    0 < asymEntry (profilePairVec P) w l := by
  have hwl : w ≠ l := by rintro rfl; exact lt_irrefl _ hstrict
  have hcard : ((Finset.univ.erase w).erase l).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwl.symm, Finset.mem_univ l⟩),
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
  obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hcard
  have hm_mem : m ∈ (Finset.univ.erase w).erase l := by rw [hm_eq]; simp
  have hml : m ≠ l := (Finset.mem_erase.mp hm_mem).1
  have hmw : m ≠ w := (Finset.mem_erase.mp (Finset.mem_erase.mp hm_mem).2).1
  let f : Fin 3 → Fin 3 := ![w, m, l]
  have hf : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      simp [f, hwl, hwl.symm, hmw, hmw.symm, hml, hml.symm] at hab ⊢
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hσ0 : σ 0 = w := rfl; have hσ1 : σ 1 = m := rfl; have hσ2 : σ 2 = l := rfl
  let d' := permPairVec σ (profilePairVec P)
  have htrans' := isTransitivePairVec_permPairVec σ htrans
  obtain ⟨h01, h02, h12⟩ := asymEntry_eq_stProj_add_threeCycleCoord_fin3 d'
  have hst01 : 0 ≤ asymEntry (stProj 3 d') 0 1 := by
    rw [asymEntry_stProj_permPairVec, hσ0, hσ1, asymEntry_stProj]
    linarith [hw m, bordaScore_sub_bordaScore P w m]
  have hst12 : 0 ≤ asymEntry (stProj 3 d') 1 2 := by
    rw [asymEntry_stProj_permPairVec, hσ1, hσ2, asymEntry_stProj]
    linarith [hl m, bordaScore_sub_bordaScore P m l]
  have hst02 : 0 < asymEntry (stProj 3 d') 0 2 := by
    rw [asymEntry_stProj_permPairVec, hσ0, hσ2]
    exact (bordaScore_lt_iff_asymEntry_stProj_pos P w l).mp hstrict
  suffices 0 < asymEntry d' 0 2 by
    have heq : asymEntry d' 0 2 = asymEntry (profilePairVec P) w l := by
      rw [asymEntry_permPairVec, hσ0, hσ2]
    rwa [heq] at this
  by_cases hα : 0 < asymEntry (cyclicProj 3 d') 1 2
  · exact htrans'.pos_trans (i := 0) (j := 1) (k := 2) (by linarith) (by linarith)
  · linarith

/-- Sharp $n = 4$ transitive converse of Theorem : if $P$ has
non-constant Borda scores and transitive pairwise majority `profilePairVec P`, then every Borda
winner strictly beats every Borda loser in pairwise majority. -/
theorem asymEntry_pos_bordaWinner_bordaLoser_of_transitive_fin4 {N : ℕ} {P : Profile N 4}
    {w l : Fin 4} (hw : IsBordaWinner P w) (hl : IsBordaLoser P l)
    (hstrict : bordaScore P l < bordaScore P w)
    (htrans : IsTransitivePairVec (profilePairVec P)) :
    0 < asymEntry (profilePairVec P) w l := by
  have hwl : w ≠ l := by rintro rfl; exact lt_irrefl _ hstrict
  have hcard : ((Finset.univ.erase w).erase l).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hwl.symm, Finset.mem_univ l⟩),
      Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard
  have hu_mem : u ∈ (Finset.univ.erase w).erase l := by rw [huv_eq]; simp
  have hv_mem : v ∈ (Finset.univ.erase w).erase l := by rw [huv_eq]; simp
  have hul := (Finset.mem_erase.mp hu_mem).1
  have huw := (Finset.mem_erase.mp (Finset.mem_erase.mp hu_mem).2).1
  have hvl := (Finset.mem_erase.mp hv_mem).1
  have hvw := (Finset.mem_erase.mp (Finset.mem_erase.mp hv_mem).2).1
  obtain ⟨m1, m2, hm12, hm1w, hm1l, hm2w, hm2l, hm_ord⟩ :
      ∃ m1 m2 : Fin 4, m1 ≠ m2 ∧ m1 ≠ w ∧ m1 ≠ l ∧ m2 ≠ w ∧ m2 ≠ l ∧
        bordaScore P m2 ≤ bordaScore P m1 := by
    by_cases h : bordaScore P v ≤ bordaScore P u
    · exact ⟨u, v, huv, huw, hul, hvw, hvl, h⟩
    · exact ⟨v, u, huv.symm, hvw, hvl, huw, hul, le_of_not_ge h⟩
  let f : Fin 4 → Fin 4 := ![w, m1, m2, l]
  have hf : Function.Injective f := fun a b hab => by
    fin_cases a <;> fin_cases b <;>
      simp [f, hwl, hwl.symm, hm1w, hm1w.symm, hm1l, hm1l.symm,
        hm2w, hm2w.symm, hm2l, hm2l.symm, hm12, hm12.symm] at hab ⊢
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hσ0 : σ 0 = w := rfl; have hσ1 : σ 1 = m1 := rfl
  have hσ2 : σ 2 = m2 := rfl; have hσ3 : σ 3 = l := rfl
  let d' := permPairVec σ (profilePairVec P)
  have htrans' := isTransitivePairVec_permPairVec σ htrans
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := asymEntry_eq_stProj_add_threeCycleCoords_fin4 d'
  let c : cyclicSubspace 4 := ⟨cyclicProj 4 d', cyclicProj_mem_cyclicSubspace d'⟩
  set α23 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_23
  set α24 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_24
  set α34 : ℝ := (threeCycleBasis 4).repr c cycleIdx4_34
  have hst01 : 0 ≤ asymEntry (stProj 4 d') 0 1 := by
    rw [asymEntry_stProj_permPairVec, hσ0, hσ1, asymEntry_stProj]
    linarith [hw m1, bordaScore_sub_bordaScore P w m1]
  have hst12 : 0 ≤ asymEntry (stProj 4 d') 1 2 := by
    rw [asymEntry_stProj_permPairVec, hσ1, hσ2, asymEntry_stProj]
    linarith [hm_ord, bordaScore_sub_bordaScore P m1 m2]
  have hst23 : 0 ≤ asymEntry (stProj 4 d') 2 3 := by
    rw [asymEntry_stProj_permPairVec, hσ2, hσ3, asymEntry_stProj]
    linarith [hl m2, bordaScore_sub_bordaScore P m2 l]
  have hst03 : 0 < asymEntry (stProj 4 d') 0 3 := by
    rw [asymEntry_stProj_permPairVec, hσ0, hσ3]
    exact (bordaScore_lt_iff_asymEntry_stProj_pos P w l).mp hstrict
  have hco := isStronglyTransitive_stProj d'
  rw [isStronglyTransitive_def] at hco
  have hst02 : 0 ≤ asymEntry (stProj 4 d') 0 2 := by linarith [hco 0 1 2]
  have hst13 : 0 ≤ asymEntry (stProj 4 d') 1 3 := by linarith [hco 1 2 3]
  have hb12 : asymEntry (stProj 4 d') 1 2 ≤ asymEntry (stProj 4 d') 0 3 := by
    linarith [hco 0 1 2, hco 0 2 3]
  have hb13 : asymEntry (stProj 4 d') 1 3 ≤ asymEntry (stProj 4 d') 0 3 := by
    linarith [hco 0 1 3]
  have hb23 : asymEntry (stProj 4 d') 2 3 ≤ asymEntry (stProj 4 d') 0 3 := by
    linarith [hco 0 2 3]
  suffices 0 < asymEntry d' 0 3 by
    have heq : asymEntry d' 0 3 = asymEntry (profilePairVec P) w l := by
      rw [asymEntry_permPairVec, hσ0, hσ3]
    rwa [heq] at this
  by_contra hd03_le; push Not at hd03_le
  have hd30 : 0 ≤ asymEntry d' 3 0 := by rw [asymEntry_swap]; linarith
  by_cases hα34 : 0 < α34
  · have hd23 : 0 < asymEntry d' 2 3 := by linarith
    have hd20 : 0 < asymEntry d' 2 0 := htrans'.pos_of_pos_of_nonneg hd23 hd30
    have hd02 : asymEntry d' 0 2 < 0 := by rw [asymEntry_swap] at hd20; linarith
    have hd12 : 0 < asymEntry d' 1 2 := by linarith
    have hd13 : 0 < asymEntry d' 1 3 := htrans'.pos_trans hd12 hd23
    have hd10 : 0 < asymEntry d' 1 0 := htrans'.pos_trans hd12 hd20
    have hd01 : asymEntry d' 0 1 < 0 := by rw [asymEntry_swap] at hd10; linarith
    linarith
  · push Not at hα34
    have hd13 : 0 < asymEntry d' 1 3 := by linarith
    have hd10 : 0 < asymEntry d' 1 0 := htrans'.pos_of_pos_of_nonneg hd13 hd30
    have hd01 : asymEntry d' 0 1 < 0 := by rw [asymEntry_swap] at hd10; linarith
    have hd12 : asymEntry d' 1 2 < 0 := by linarith
    have hd21 : 0 < asymEntry d' 2 1 := by rw [asymEntry_swap]; linarith
    have hd23 : 0 < asymEntry d' 2 3 := htrans'.pos_trans hd21 hd13
    have hd20 : 0 < asymEntry d' 2 0 := htrans'.pos_trans hd21 hd10
    have hd02 : asymEntry d' 0 2 < 0 := by rw [asymEntry_swap] at hd20; linarith
    linarith

/-- Sharp $n = 3$ Kemeny converse of Theorem : for any 3-candidate profile
with non-constant Borda scores, every Kemeny-optimal ranking places every Borda winner strictly
above every Borda loser. -/
theorem ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin3 {N : ℕ} {P : Profile N 3}
    {w l : Fin 3} {σ : Ballot 3} (hw : IsBordaWinner P w) (hl : IsBordaLoser P l)
    (hstrict : bordaScore P l < bordaScore P w)
    (hopt : IsKemenyOptimal (profilePairVec P) σ) :
    ballotPrefers σ w l := by
  have hwl : w ≠ l := by rintro rfl; exact lt_irrefl _ hstrict
  by_contra hnot
  have hlw : ballotPrefers σ l w := (not_ballotPrefers_iff_of_ne σ hwl).mp hnot
  rw [ballotPrefers_def] at hlw
  have hmax : ∀ k : Fin 3,
      asymVertexSum (profilePairVec P) k ≤ asymVertexSum (profilePairVec P) w :=
    fun k => by linarith [hw k, bordaScore_sub_bordaScore P w k]
  have hmin : ∀ k : Fin 3,
      asymVertexSum (profilePairVec P) l ≤ asymVertexSum (profilePairVec P) k :=
    fun k => by linarith [hl k, bordaScore_sub_bordaScore P k l]
  have hltS :
      asymVertexSum (profilePairVec P) l < asymVertexSum (profilePairVec P) w := by
    linarith [bordaScore_sub_bordaScore P w l]
  have hw_pos := asymVertexSum_pos_of_max hmax hltS
  have hl_neg := asymVertexSum_neg_of_min hmin hltS
  have htop_nn := asymVertexSum_kemenyTop_nonneg (by omega : 1 ≤ 3) hopt
  have hbot_np := asymVertexSum_kemenyBot_nonpos (by omega : 1 ≤ 3) hopt
  have hrl : (ballotRank σ l : ℕ) ≠ 0 := fun h0 => by
    have hl_eq : σ ⟨0, by omega⟩ = l :=
      ((congrArg σ (Fin.ext h0)).symm).trans (apply_ballotRank σ l)
    rw [hl_eq] at htop_nn; linarith
  have hrw : (ballotRank σ w : ℕ) ≠ 2 := fun h2 => by
    have hw_eq : σ ⟨2, by omega⟩ = w :=
      ((congrArg σ (Fin.ext h2)).symm).trans (apply_ballotRank σ w)
    rw [hw_eq] at hbot_np; linarith
  have hrl3 := (ballotRank σ l).2; have hrw3 := (ballotRank σ w).2; omega

private def blockSwap4Perm : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private theorem kemenyScore_fin4 (d : AsymPairSpace 4) (σ : Ballot 4) :
    kemenyScore d σ =
      asymEntry d (σ 0) (σ 1) + asymEntry d (σ 0) (σ 2) + asymEntry d (σ 0) (σ 3) +
        asymEntry d (σ 1) (σ 2) + asymEntry d (σ 1) (σ 3) + asymEntry d (σ 2) (σ 3) := by
  rw [kemenyScore_def]
  have h1 : ∀ i : Fin 4,
      (∑ j : Fin 4, if ballotPrefers σ i j then asymEntry d i j else 0) =
        ∑ s : Fin 4, if ballotPrefers σ i (σ s) then asymEntry d i (σ s) else 0 :=
    fun i => (Equiv.sum_comp σ fun j => if ballotPrefers σ i j then asymEntry d i j else 0).symm
  simp_rw [h1]
  rw [← Equiv.sum_comp σ fun i =>
    ∑ s : Fin 4, if ballotPrefers σ i (σ s) then asymEntry d i (σ s) else 0]
  simp only [ballotPrefers_apply_iff, Fin.sum_univ_four]
  norm_num; ring

private theorem kemenyScore_blockSwap4 (d : AsymPairSpace 4) (σ : Ballot 4) :
    kemenyScore d (blockSwap4Perm.trans σ) - kemenyScore d σ =
      (asymVertexSum d (σ 2) - asymVertexSum d (σ 0)) +
        (asymVertexSum d (σ 3) - asymVertexSum d (σ 1)) := by
  rw [kemenyScore_fin4, kemenyScore_fin4]
  have h0 : (blockSwap4Perm.trans σ) 0 = σ 2 := rfl
  have h1 : (blockSwap4Perm.trans σ) 1 = σ 3 := rfl
  have h2 : (blockSwap4Perm.trans σ) 2 = σ 0 := rfl
  have h3 : (blockSwap4Perm.trans σ) 3 = σ 1 := rfl
  rw [h0, h1, h2, h3]
  have hs0 : ∀ x : Fin 4,
      asymVertexSum d (σ x) =
        asymEntry d (σ x) (σ 0) + asymEntry d (σ x) (σ 1) +
          asymEntry d (σ x) (σ 2) + asymEntry d (σ x) (σ 3) := fun x => by
    rw [asymVertexSum_def, ← Equiv.sum_comp σ fun k => asymEntry d (σ x) k, Fin.sum_univ_four]
  rw [hs0 2, hs0 0, hs0 3, hs0 1]
  simp only [asymEntry_self, add_zero, zero_add]
  linarith [asymEntry_swap d (σ 0) (σ 1), asymEntry_swap d (σ 2) (σ 3),
    asymEntry_swap d (σ 0) (σ 2), asymEntry_swap d (σ 1) (σ 2),
    asymEntry_swap d (σ 0) (σ 3), asymEntry_swap d (σ 1) (σ 3)]

/-- Sharp $n = 4$ Kemeny converse of Theorem : for any 4-candidate profile
with non-constant Borda scores, if either the Kemeny-optimal ranking `σ` is unique or the Borda
winner and loser are both unique, then `σ` ranks `w` strictly above `l`. -/
theorem ballotPrefers_bordaWinner_bordaLoser_of_kemeny_fin4 {N : ℕ} {P : Profile N 4}
    {w l : Fin 4} {σ : Ballot 4} (hw : IsBordaWinner P w) (hl : IsBordaLoser P l)
    (hstrict : bordaScore P l < bordaScore P w)
    (hopt : IsKemenyOptimal (profilePairVec P) σ)
    (huniq : IsUniqueKemenyOptimal (profilePairVec P) σ ∨
      (IsUniqueBordaWinner P w ∧ IsUniqueBordaLoser P l)) :
    ballotPrefers σ w l := by
  have hwl : w ≠ l := by rintro rfl; exact lt_irrefl _ hstrict
  by_contra hnot
  have hlw : ballotPrefers σ l w := (not_ballotPrefers_iff_of_ne σ hwl).mp hnot
  rw [ballotPrefers_def] at hlw
  have hmax : ∀ k : Fin 4,
      asymVertexSum (profilePairVec P) k ≤ asymVertexSum (profilePairVec P) w :=
    fun k => by linarith [hw k, bordaScore_sub_bordaScore P w k]
  have hmin : ∀ k : Fin 4,
      asymVertexSum (profilePairVec P) l ≤ asymVertexSum (profilePairVec P) k :=
    fun k => by linarith [hl k, bordaScore_sub_bordaScore P k l]
  have hltS :
      asymVertexSum (profilePairVec P) l < asymVertexSum (profilePairVec P) w := by
    linarith [bordaScore_sub_bordaScore P w l]
  have hw_pos := asymVertexSum_pos_of_max hmax hltS
  have hl_neg := asymVertexSum_neg_of_min hmin hltS
  have htop_nn := asymVertexSum_kemenyTop_nonneg (by omega : 1 ≤ 4) hopt
  have hbot_np := asymVertexSum_kemenyBot_nonpos (by omega : 1 ≤ 4) hopt
  have hrl0 : (ballotRank σ l : ℕ) ≠ 0 := fun h0 => by
    have hl_eq : σ ⟨0, by omega⟩ = l :=
      ((congrArg σ (Fin.ext h0)).symm).trans (apply_ballotRank σ l)
    rw [hl_eq] at htop_nn; linarith
  have hrw3 : (ballotRank σ w : ℕ) ≠ 3 := fun h3 => by
    have hw_eq : σ ⟨3, by omega⟩ = w :=
      ((congrArg σ (Fin.ext h3)).symm).trans (apply_ballotRank σ w)
    rw [hw_eq] at hbot_np; linarith
  have hrl4 := (ballotRank σ l).2; have hrw4 := (ballotRank σ w).2
  have hrl1 : (ballotRank σ l : ℕ) = 1 := by omega
  have hrw2 : (ballotRank σ w : ℕ) = 2 := by omega
  have hσ1 : σ 1 = l := ((congrArg σ (Fin.ext hrl1)).symm).trans (apply_ballotRank σ l)
  have hσ2 : σ 2 = w := ((congrArg σ (Fin.ext hrw2)).symm).trans (apply_ballotRank σ w)
  let τ : Ballot 4 := blockSwap4Perm.trans σ
  have hτ_ne : τ ≠ σ := fun h => by
    have h0 := congrArg (fun f : Ballot 4 => f 0) h
    change σ 2 = σ 0 at h0
    exact absurd (σ.injective h0) (by decide)
  have hdiff := kemenyScore_blockSwap4 (profilePairVec P) σ
  rw [hσ1, hσ2] at hdiff
  rcases huniq with hku | ⟨hwu, hlu⟩
  · have hlt := hku τ hτ_ne; linarith [hmax (σ 0), hmin (σ 3)]
  · have h0w : σ 0 ≠ w := fun h => absurd (σ.injective (h.trans hσ2.symm)) (by decide)
    have h3l : σ 3 ≠ l := fun h => absurd (σ.injective (h.trans hσ1.symm)) (by decide)
    have hs0 : asymVertexSum (profilePairVec P) (σ 0) < asymVertexSum (profilePairVec P) w := by
      linarith [hwu (σ 0) h0w, bordaScore_sub_bordaScore P w (σ 0)]
    have hs3 : asymVertexSum (profilePairVec P) l < asymVertexSum (profilePairVec P) (σ 3) := by
      linarith [hlu (σ 3) h3l, bordaScore_sub_bordaScore P (σ 3) l]
    linarith [hopt τ]

end Papers.arxiv_2204_13230
