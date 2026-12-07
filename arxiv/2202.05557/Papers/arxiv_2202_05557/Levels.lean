/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v2, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05557.Defs
public import Papers.arxiv_2202_05557.RamseyBound

/-!
# The Levels Theorems ( and )

This module formalizes the inductive levels theorem and its symmetric
specialization from Alex Scott and Paul Seymour, *Polynomial bounds for
chromatic number. V. Excluding a tree of radius two and a complete multipartite graph*
(`arXiv:2202.05557v2`, `main.tex`).

Given a finite simple graph `G` with `completeEquipartiteNum G (d + 1) < t` and a sufficiently
large family of pairwise disjoint vertex finsets `L i` of large cardinality, the levels theorem
extracts `c` indices `I` and subsets `X i ⊆ L i` whose union is an independent set in `G`, with
`(X i).card ≥ a` for `i ∈ I` (`i.1 ≠ 0`) and `(X i).card ≥ b` if `i.1 = 0`. Setting
`a = b = c = s` yields  directly.

## Main declarations

- `levelsK`, `levelsK_def`, `levelsK_eq_self`, `levelsK_lt_pos`, `levelsK_lt_zero`, `levelsK_pos`:
  the level-count function $k_{b, c, d}$ (with parameter `a`) and its evaluation API.
- `levelsP`, `levelsP_def`, `levelsP_eq`: the level-size threshold
  $p_{b, c, d} = 2^{k_{b, c, d}} t^{a(c + d) + b}$.
- `levelsK_sub_one_add_levelsK_le`, `two_mul_sq_mul_sq_le_levelsP`,
  `two_mul_succ_mul_t_mul_levelsP_le`, `two_pow_levelsK_mul_le_levelsP`,
  `mul_levelsP_add_levelsP_le`: the five arithmetic inequalities of Claim (1) in .
- `levels`: the inductive levels theorem.
- `levels2`: the symmetric levels theorem.

## Source correspondence

Corresponds to `main.tex`:
- : `levels2`.
- : `levelsK`, `levelsP`, Claim (1) inequalities, and `levels`.

## Formalization notes

In the proof of the fifth inequality of Claim (1) in , the source text writes
`p_{b, c, d - 1}` in place of `p_{a, c, d - 1}`, whereas the statement of Claim (1) and its
application later in the proof both correctly use `p_{a, c, d - 1}`. The stated inequality
`t * levelsP a t (b - 1) c d + levelsP a t a c (d - 1) ≤ levelsP a t b c d` holds as proved in
`mul_levelsP_add_levelsP_le`.
-/

public section

namespace Papers.arxiv_2202_05557

/-! ### 1. Level Parameters $k_{b, c, d}$ and $p_{b, c, d}$ -/

section LevelParams

/-- The level-count parameter $k_{b, c, d}$ (with fixed `a`) from . -/
def levelsK (a b c d : ℕ) : ℕ :=
  if b = a then (a * c) ^ (d + 1)
  else if 0 < d then b * (a * c) ^ d + (a * (c - 1)) ^ (d + 1) + 1
  else 1

/-- Definitional expansion of `levelsK`. -/
lemma levelsK_def (a b c d : ℕ) :
    levelsK a b c d =
      if b = a then (a * c) ^ (d + 1)
      else if 0 < d then b * (a * c) ^ d + (a * (c - 1)) ^ (d + 1) + 1
      else 1 := by rfl

/-- Evaluation of `levelsK` when `b = a`. -/
@[simp]
lemma levelsK_eq_self (a c d : ℕ) :
    levelsK a a c d = (a * c) ^ (d + 1) := by
  simp [levelsK_def]

/-- Evaluation of `levelsK` when `b < a` and `0 < d`. -/
@[simp]
lemma levelsK_lt_pos {a b c d : ℕ} (hba : b < a) (hd : 0 < d) :
    levelsK a b c d = b * (a * c) ^ d + (a * (c - 1)) ^ (d + 1) + 1 := by
  have hne : b ≠ a := Nat.ne_of_lt hba
  simp [levelsK_def, hne, hd]

/-- Evaluation of `levelsK` when `b < a` and `d = 0`. -/
@[simp]
lemma levelsK_lt_zero {a b c : ℕ} (hba : b < a) :
    levelsK a b c 0 = 1 := by
  have hne : b ≠ a := Nat.ne_of_lt hba
  simp [levelsK_def, hne]

/-- Positivity of `levelsK a b c d` whenever `1 ≤ a` and `1 ≤ c`. -/
theorem levelsK_pos {a b c d : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    0 < levelsK a b c d := by
  rw [levelsK_def]
  split_ifs
  · exact Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  · exact Nat.succ_pos _
  · exact Nat.one_pos

/-- The level-size threshold $p_{b, c, d} = 2^{k_{b, c, d}} t^{a(c + d) + b}$ from
. -/
def levelsP (a t b c d : ℕ) : ℕ :=
  2 ^ levelsK a b c d * t ^ (a * (c + d) + b)

/-- Definitional expansion of `levelsP`. -/
lemma levelsP_def (a t b c d : ℕ) :
    levelsP a t b c d = 2 ^ levelsK a b c d * t ^ (a * (c + d) + b) := by rfl

/-- Evaluation of `levelsP`. -/
@[simp]
lemma levelsP_eq (a t b c d : ℕ) :
    levelsP a t b c d = 2 ^ levelsK a b c d * t ^ (a * (c + d) + b) := by rfl

end LevelParams

/-! ### 2. Claim (1) Arithmetic Inequalities -/

section ClaimOne

private lemma sq_succ_le_two_pow_two_pow {d : ℕ} (hd : 1 ≤ d) :
    (d + 1) ^ 2 ≤ 2 ^ (2 ^ d) := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have hstep : d + 2 ≤ (d + 1) ^ 2 := by nlinarith
    calc (d + 1 + 1) ^ 2 = (d + 2) ^ 2 := by ring
      _ ≤ ((d + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hstep 2
      _ ≤ (2 ^ (2 ^ d)) ^ 2 := Nat.pow_le_pow_left ih 2
      _ = 2 ^ (2 ^ d * 2) := (pow_mul 2 (2 ^ d) 2).symm
      _ = 2 ^ (2 ^ (d + 1)) := by rw [pow_succ]

/-- Subadditivity inequality for `levelsK` in :
`levelsK a (b - 1) c d + levelsK a a c (d - 1) ≤ levelsK a b c d`. -/
theorem levelsK_sub_one_add_levelsK_le {a b c d : ℕ}
    (ha : 2 ≤ a) (hb1 : 1 ≤ b) (hba : b ≤ a) (hc : 2 ≤ c) (hd : 1 ≤ d) :
    levelsK a (b - 1) c d + levelsK a a c (d - 1) ≤ levelsK a b c d := by
  have hlt : b - 1 < a := by omega
  have hd0 : 0 < d := by omega
  have hd_sub : d - 1 + 1 = d := Nat.sub_add_cancel hd
  rw [levelsK_lt_pos hlt hd0, levelsK_eq_self, hd_sub]
  have hsum :
      (b - 1) * (a * c) ^ d + (a * (c - 1)) ^ (d + 1) + 1 + (a * c) ^ d =
        b * (a * c) ^ d + (a * (c - 1)) ^ (d + 1) + 1 := by
    have hbmul : (b - 1) * (a * c) ^ d + (a * c) ^ d = b * (a * c) ^ d := by
      calc (b - 1) * (a * c) ^ d + (a * c) ^ d
          = (b - 1 + 1) * (a * c) ^ d := (Nat.succ_mul (b - 1) _).symm
        _ = b * (a * c) ^ d := by rw [Nat.sub_add_cancel hb1]
    omega
  rw [hsum]
  rcases eq_or_lt_of_le hba with hba_eq | hba_lt
  · rw [hba_eq, levelsK_eq_self]
    have hlt_base : a * (c - 1) < a * c := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hpow_lt : (a * (c - 1)) ^ d < (a * c) ^ d := Nat.pow_lt_pow_left hlt_base (by omega)
    have hac1_pos : 0 < a * (c - 1) := Nat.mul_pos (by omega) (by omega)
    have hstrict : (a * (c - 1)) ^ (d + 1) < a * (c - 1) * (a * c) ^ d := by
      rw [pow_succ']
      exact Nat.mul_lt_mul_of_pos_left hpow_lt hac1_pos
    have hsplit : (a * c) ^ (d + 1) = a * (a * c) ^ d + a * (c - 1) * (a * c) ^ d := by
      have hc_eq : a * c = a + a * (c - 1) := by
        calc a * c = a * (1 + (c - 1)) := by congr 1; omega
          _ = a + a * (c - 1) := by rw [Nat.mul_add, mul_one]
      rw [pow_succ', hc_eq, Nat.add_mul]
    omega
  · rw [levelsK_lt_pos hba_lt hd0]

/-- Quadratic lower bound on `levelsP` in :
`2 * (d + 1) ^ 2 * t ^ 2 ≤ levelsP a t b c d`. -/
theorem two_mul_sq_mul_sq_le_levelsP {a t b c d : ℕ}
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hb1 : 1 ≤ b) (hba : b ≤ a) (hc : 2 ≤ c) (hd : 1 ≤ d) :
    2 * (d + 1) ^ 2 * t ^ 2 ≤ levelsP a t b c d := by
  rw [levelsP_eq]
  have hk_step := levelsK_sub_one_add_levelsK_le ha hb1 hba hc hd
  have hk1_pos : 1 ≤ levelsK a (b - 1) c d := levelsK_pos (by omega) (by omega)
  have hk2_eq : levelsK a a c (d - 1) = (a * c) ^ d := by
    rw [levelsK_eq_self, Nat.sub_add_cancel hd]
  have h2_le_ac : 2 ≤ a * c := by nlinarith
  have hpow_le : 2 ^ d + 1 ≤ levelsK a b c d := by
    have h2d : 2 ^ d ≤ (a * c) ^ d := Nat.pow_le_pow_left h2_le_ac d
    omega
  have hcoeff : 2 * (d + 1) ^ 2 ≤ 2 ^ levelsK a b c d := by
    calc 2 * (d + 1) ^ 2
        ≤ 2 * 2 ^ (2 ^ d) := Nat.mul_le_mul_left 2 (sq_succ_le_two_pow_two_pow hd)
      _ = 2 ^ (2 ^ d + 1) := by rw [pow_succ']
      _ ≤ 2 ^ levelsK a b c d := Nat.pow_le_pow_right (by omega) hpow_le
  have ht_le : t ^ 2 ≤ t ^ (a * (c + d) + b) :=
    Nat.pow_le_pow_right ht (by nlinarith)
  exact Nat.mul_le_mul hcoeff ht_le

/-- Multiplicative step bound for `levelsP` in :
`2 * (d + 1) * t * levelsP a t (b - 1) c d ≤ levelsP a t b c d`. -/
theorem two_mul_succ_mul_t_mul_levelsP_le {a t b c d : ℕ}
    (ha : 2 ≤ a) (hb1 : 1 ≤ b) (hba : b ≤ a) (hc : 2 ≤ c) (hd : 1 ≤ d) :
    2 * (d + 1) * t * levelsP a t (b - 1) c d ≤ levelsP a t b c d := by
  rw [levelsP_eq, levelsP_eq]
  have hk_step := levelsK_sub_one_add_levelsK_le ha hb1 hba hc hd
  have hk2_eq : levelsK a a c (d - 1) = (a * c) ^ d := by
    rw [levelsK_eq_self, Nat.sub_add_cancel hd]
  rw [hk2_eq] at hk_step
  have h2_le_ac : 2 ≤ a * c := by nlinarith
  have hfac : 2 * (d + 1) ≤ 2 ^ ((a * c) ^ d) := by
    calc 2 * (d + 1)
        ≤ (d + 1) ^ 2 := by nlinarith
      _ ≤ 2 ^ (2 ^ d) := sq_succ_le_two_pow_two_pow hd
      _ ≤ 2 ^ ((a * c) ^ d) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left h2_le_ac d)
  have h2pow : 2 * (d + 1) * 2 ^ levelsK a (b - 1) c d ≤ 2 ^ levelsK a b c d := by
    calc 2 * (d + 1) * 2 ^ levelsK a (b - 1) c d
        ≤ 2 ^ ((a * c) ^ d) * 2 ^ levelsK a (b - 1) c d := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (levelsK a (b - 1) c d + (a * c) ^ d) := by rw [← pow_add, Nat.add_comm]
      _ ≤ 2 ^ levelsK a b c d := Nat.pow_le_pow_right (by omega) hk_step
  have ht_eq : t * t ^ (a * (c + d) + (b - 1)) = t ^ (a * (c + d) + b) := by
    have hexp : a * (c + d) + (b - 1) + 1 = a * (c + d) + b := by omega
    rw [← pow_succ', hexp]
  calc 2 * (d + 1) * t * (2 ^ levelsK a (b - 1) c d * t ^ (a * (c + d) + (b - 1)))
      = (2 * (d + 1) * 2 ^ levelsK a (b - 1) c d) * (t * t ^ (a * (c + d) + (b - 1))) := by ring
    _ = (2 * (d + 1) * 2 ^ levelsK a (b - 1) c d) * t ^ (a * (c + d) + b) := by rw [ht_eq]
    _ ≤ 2 ^ levelsK a b c d * t ^ (a * (c + d) + b) := Nat.mul_le_mul_right _ h2pow

/-- Exponential-times-`t` lower bound on `levelsP` in :
`2 ^ levelsK a b c d * t ≤ levelsP a t b c d`. -/
theorem two_pow_levelsK_mul_le_levelsP {a t b c d : ℕ}
    (ha : 1 ≤ a) (ht : 1 ≤ t) (hc : 1 ≤ c) :
    2 ^ levelsK a b c d * t ≤ levelsP a t b c d := by
  rw [levelsP_eq]
  have hexp : 1 ≤ a * (c + d) + b := by nlinarith
  have ht_le : t ≤ t ^ (a * (c + d) + b) := by
    simpa [pow_one] using Nat.pow_le_pow_right ht hexp
  exact Nat.mul_le_mul_left _ ht_le

/-- Combined inductive-step bound on `levelsP` in :
`t * levelsP a t (b - 1) c d + levelsP a t a c (d - 1) ≤ levelsP a t b c d`. -/
theorem mul_levelsP_add_levelsP_le {a t b c d : ℕ}
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hb1 : 1 ≤ b) (hba : b ≤ a) (hc : 2 ≤ c) (hd : 1 ≤ d) :
    t * levelsP a t (b - 1) c d + levelsP a t a c (d - 1) ≤ levelsP a t b c d := by
  have hk_step := levelsK_sub_one_add_levelsK_le ha hb1 hba hc hd
  have hk1_pos : 1 ≤ levelsK a (b - 1) c d := levelsK_pos (by omega) (by omega)
  have hk2_pos : 1 ≤ levelsK a a c (d - 1) := levelsK_pos (by omega) (by omega)
  have hfirst : 2 * (t * levelsP a t (b - 1) c d) ≤ levelsP a t b c d := by
    rw [levelsP_eq, levelsP_eq]
    have ht_eq : t * t ^ (a * (c + d) + (b - 1)) = t ^ (a * (c + d) + b) := by
      have hexp : a * (c + d) + (b - 1) + 1 = a * (c + d) + b := by omega
      rw [← pow_succ', hexp]
    have h2 : 2 * 2 ^ levelsK a (b - 1) c d ≤ 2 ^ levelsK a b c d := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    calc 2 * (t * (2 ^ levelsK a (b - 1) c d * t ^ (a * (c + d) + (b - 1))))
        = (2 * 2 ^ levelsK a (b - 1) c d) * (t * t ^ (a * (c + d) + (b - 1))) := by ring
      _ = (2 * 2 ^ levelsK a (b - 1) c d) * t ^ (a * (c + d) + b) := by rw [ht_eq]
      _ ≤ 2 ^ levelsK a b c d * t ^ (a * (c + d) + b) := Nat.mul_le_mul_right _ h2
  have hsecond : 2 * levelsP a t a c (d - 1) ≤ levelsP a t b c d := by
    rw [levelsP_eq, levelsP_eq]
    have h2 : 2 * 2 ^ levelsK a a c (d - 1) ≤ 2 ^ levelsK a b c d := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hexp : a * (c + (d - 1)) + a ≤ a * (c + d) + b := by
      have hcd : c + (d - 1) + 1 = c + d := by omega
      calc a * (c + (d - 1)) + a = a * (c + (d - 1) + 1) := by ring
        _ = a * (c + d) := by rw [hcd]
        _ ≤ a * (c + d) + b := Nat.le_add_right _ _
    have ht_le : t ^ (a * (c + (d - 1)) + a) ≤ t ^ (a * (c + d) + b) :=
      Nat.pow_le_pow_right ht hexp
    calc 2 * (2 ^ levelsK a a c (d - 1) * t ^ (a * (c + (d - 1)) + a))
        = (2 * 2 ^ levelsK a a c (d - 1)) * t ^ (a * (c + (d - 1)) + a) := by ring
      _ ≤ 2 ^ levelsK a b c d * t ^ (a * (c + d) + b) := Nat.mul_le_mul h2 ht_le
  omega

end ClaimOne

/-! ### 3. The Inductive Levels Theorem and  -/

section LevelsTheorem

private lemma levels_base_c_one {V : Type*} [Finite V] {G : SimpleGraph V}
    {a t b d : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (hb : b ≤ a) (hd : 1 ≤ d)
    (hG : completeEquipartiteNum G (d + 1) < t)
    {L : Fin (levelsK a b 1 d) → Finset V}
    (hcard : ∀ i, levelsP a t b 1 d ≤ (L i).card) :
    ∃ (I : Finset (Fin (levelsK a b 1 d))) (X : Fin (levelsK a b 1 d) → Finset V),
      I.card = 1 ∧
      (∀ i ∈ I, X i ⊆ L i) ∧
      G.IsIndepSet (⋃ i ∈ I, (X i : Set V)) ∧
      (∀ i ∈ I, i.1 ≠ 0 → a ≤ (X i).card) ∧
      (∀ i ∈ I, i.1 = 0 → b ≤ (X i).card) := by
  let i₀ : Fin (levelsK a b 1 d) := ⟨0, levelsK_pos (by omega) le_rfl⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · refine ⟨{i₀}, fun _ ↦ ∅, by simp, ?_, ?_, ?_, ?_⟩
    · intro i _
      exact Finset.empty_subset _
    · simp
    · intro i hi hne
      simp only [Finset.mem_singleton] at hi
      exact (hne (congrArg Fin.val hi)).elim
    · intro _ _ _
      exact Nat.zero_le _
  · have hcf : G.CliqueFree ((d + 1) * t + 1) :=
      (cliqueFree_of_completeEquipartiteNum_lt (by omega : 1 ≤ d + 1) hG).mono (Nat.le_succ _)
    have hdt2 : 2 ≤ (d + 1) * t := by nlinarith
    have hk_ge : b * a ^ d ≤ levelsK a b 1 d := by
      rcases eq_or_lt_of_le hb with rfl | hba
      · rw [levelsK_eq_self, mul_one, pow_succ']
      · rw [levelsK_lt_pos hba hd, mul_one]
        omega
    have hpow_le : ((d + 1) * t) ^ b ≤ levelsP a t b 1 d := by
      rw [levelsP_eq, mul_pow]
      have hd1 : d + 1 ≤ 2 ^ (a ^ d) := by
        calc d + 1 ≤ (d + 1) ^ 2 := by nlinarith
          _ ≤ 2 ^ (2 ^ d) := sq_succ_le_two_pow_two_pow hd
          _ ≤ 2 ^ (a ^ d) := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left ha d)
      have hleft : (d + 1) ^ b ≤ 2 ^ levelsK a b 1 d := by
        calc (d + 1) ^ b ≤ (2 ^ (a ^ d)) ^ b := Nat.pow_le_pow_left hd1 b
          _ = 2 ^ (b * a ^ d) := by rw [← pow_mul, Nat.mul_comm]
          _ ≤ 2 ^ levelsK a b 1 d := Nat.pow_le_pow_right (by omega) hk_ge
      have hright : t ^ b ≤ t ^ (a * (1 + d) + b) :=
        Nat.pow_le_pow_right ht (Nat.le_add_left b _)
      exact Nat.mul_le_mul hleft hright
    obtain ⟨S, hSL, hS⟩ := exists_indepSet_subset_of_cliqueFree_of_pow G (L i₀) hdt2 hb_pos hcf
      (hpow_le.trans (hcard i₀))
    refine ⟨{i₀}, fun _ ↦ S, by simp, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_singleton] at hi
      exact hi ▸ hSL
    · simpa using hS.isIndepSet
    · intro i hi hne
      simp only [Finset.mem_singleton] at hi
      exact (hne (congrArg Fin.val hi)).elim
    · intro _ _ _
      exact le_of_eq hS.card_eq.symm

private lemma levels_aux.{u} {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) :
    ∀ m : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {b c d : ℕ},
      (a + 1) * (c + d) + b = m →
      b ≤ a → 1 ≤ c →
      completeEquipartiteNum G (d + 1) < t →
      ∀ {L : Fin (levelsK a b c d) → Finset V},
        Pairwise (fun i j ↦ Disjoint (L i) (L j)) →
        (∀ i, levelsP a t b c d ≤ (L i).card) →
        ∃ (I : Finset (Fin (levelsK a b c d))) (X : Fin (levelsK a b c d) → Finset V),
          I.card = c ∧
          (∀ i ∈ I, X i ⊆ L i) ∧
          G.IsIndepSet (⋃ i ∈ I, (X i : Set V)) ∧
          (∀ i ∈ I, i.1 ≠ 0 → a ≤ (X i).card) ∧
          (∀ i ∈ I, i.1 = 0 → b ≤ (X i).card) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ G b c d hm hb hc hG L hdisj hcard
    let k := levelsK a b c d
    let p := levelsP a t b c d
    have hk_pos : 0 < k := levelsK_pos (by omega) hc
    let i₀ : Fin k := ⟨0, hk_pos⟩
    -- Base case `d = 0`: impossible since `Nat.card V = τ_1(G) < t ≤ p ≤ (L i₀).card`.
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exfalso
      have hcardV : Nat.card V < t := by
        simpa [completeEquipartiteNum_one] using hG
      have htp : t ≤ p := by
        have h1 : 1 * t ≤ 2 ^ k * t :=
          Nat.mul_le_mul_right t (Nat.one_le_pow k 2 (by omega))
        have h2 : 2 ^ k * t ≤ p := two_pow_levelsK_mul_le_levelsP (by omega) ht hc
        omega
      have : Fintype V := Fintype.ofFinite V
      have hLV : (L i₀).card ≤ Nat.card V := by
        rw [Nat.card_eq_fintype_card]
        exact Finset.card_le_univ (L i₀)
      have hpi : p ≤ (L i₀).card := hcard i₀
      omega
    -- Base case `c = 1`: apply the power-type Ramsey bound to `L i₀`.
    rcases eq_or_lt_of_le hc with rfl | hc_gt
    · exact levels_base_c_one ha ht hb hd hG hcard
    have hc2 : 2 ≤ c := hc_gt
    -- Case `b = 0`: apply IH to `L ∘ Fin.succ` with parameters `(a, c - 1, d)`.
    rcases Nat.eq_zero_or_pos b with rfl | hb1
    · let k' := levelsK a a (c - 1) d
      have hk_eq : k = k' + 1 := by
        change levelsK a 0 c d = levelsK a a (c - 1) d + 1
        rw [levelsK_lt_pos (by omega) hd, levelsK_eq_self]
        omega
      have hp_le : levelsP a t a (c - 1) d ≤ p := by
        change levelsP a t a (c - 1) d ≤ levelsP a t 0 c d
        rw [levelsP_eq, levelsP_eq]
        have h2 : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        have hexp : a * ((c - 1) + d) + a = a * (c + d) + 0 := by
          have hcd : (c - 1) + d + 1 = c + d := by omega
          calc a * ((c - 1) + d) + a = a * ((c - 1) + d + 1) := by ring
            _ = a * (c + d) + 0 := by rw [hcd, add_zero]
        rw [hexp]
        exact Nat.mul_le_mul_right _ h2
      let e : Fin k' ↪ Fin k :=
        ⟨fun j ↦ Fin.cast hk_eq.symm j.succ,
          (Fin.cast_injective hk_eq.symm).comp (Fin.succ_injective k')⟩
      have he_ne_zero : ∀ j : Fin k', (e j).1 ≠ 0 := fun j ↦ by
        simp [e]
      have hmeas : (a + 1) * ((c - 1) + d) + a < m := by
        have hcd : (c - 1) + d + 1 = c + d := by omega
        have hmul : (a + 1) * (c + d) = (a + 1) * ((c - 1) + d) + (a + 1) := by
          rw [← hcd, Nat.mul_add, mul_one]
        omega
      obtain ⟨I', X', hI'card, hX'sub, hX'indep, hX'ne0, hX'eq0⟩ :=
        ih _ hmeas rfl le_rfl (by omega) hG (L := fun j ↦ L (e j))
          (fun j₁ j₂ hne ↦ hdisj (e.injective.ne hne))
          (fun j ↦ hp_le.trans (hcard (e j)))
      have hi₀_notMem : i₀ ∉ I'.map e := by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hmem
        exact he_ne_zero j (congrArg Fin.val hj)
      let I : Finset (Fin k) := insert i₀ (I'.map e)
      let X : Fin k → Finset V := fun i ↦
        if h : i.1 = 0 then ∅ else X' ⟨i.1 - 1, by omega⟩
      have hXe : ∀ j : Fin k', X (e j) = X' j := fun j ↦ by
        have hne : (e j).1 ≠ 0 := he_ne_zero j
        have hfin : (⟨(e j).1 - 1, by omega⟩ : Fin k') = j := Fin.ext (by simp [e])
        simp [X, hne, hfin]
      refine ⟨I, X, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hi₀_notMem, Finset.card_map, hI'card]
        omega
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hmem
        · simp [X, i₀]
        · obtain ⟨j, hjI', rfl⟩ := Finset.mem_map.mp hmem
          rw [hXe j]
          exact hX'sub j hjI'
      · refine hX'indep.mono ?_
        intro v hv
        simp only [Set.mem_iUnion, Finset.mem_coe] at hv ⊢
        obtain ⟨i, hiI, hvi⟩ := hv
        rcases Finset.mem_insert.mp hiI with rfl | hmem
        · simp [X, i₀] at hvi
        · obtain ⟨j, hjI', rfl⟩ := Finset.mem_map.mp hmem
          rw [hXe j] at hvi
          exact ⟨j, hjI', hvi⟩
      · intro i hi hne
        rcases Finset.mem_insert.mp hi with rfl | hmem
        · exact (hne rfl).elim
        · obtain ⟨j, hjI', rfl⟩ := Finset.mem_map.mp hmem
          rw [hXe j]
          by_cases hj0 : j.1 = 0
          · exact hX'eq0 j hjI' hj0
          · exact hX'ne0 j hjI' hj0
      · intro _ _ _
        exact Nat.zero_le _
    -- Main inductive case: `1 ≤ b`, `2 ≤ c`, `1 ≤ d`.
    classical
    -- Claim (2): extract `N ⊆ L i₀` via clique trimming.
    have hcf : G.CliqueFree ((d + 1) * t) :=
      cliqueFree_of_completeEquipartiteNum_lt (by omega : 1 ≤ d + 1) hG
    have hmp : 2 * ((d + 1) * t) ^ 2 ≤ p := by
      have h2 := two_mul_sq_mul_sq_le_levelsP ha ht hb1 hb hc2 hd
      simpa [p, mul_pow, mul_assoc] using h2
    obtain ⟨N, hNL, hN_card, hN_nonadj⟩ :=
      exists_subset_many_nonneighbors_of_cliqueFree G (L i₀) (by nlinarith : 1 ≤ (d + 1) * t)
        hcf (hcard i₀) hmp
    let k₁ := levelsK a (b - 1) c d
    let p₁ := levelsP a t (b - 1) c d
    let k₂ := levelsK a a c (d - 1)
    let p₂ := levelsP a t a c (d - 1)
    have hk₁_pos : 0 < k₁ := levelsK_pos (by omega) hc
    have hN_nonadj_p₁ :
        ∀ v ∈ N, p₁ ≤ (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card := by
      intro v hv
      have h3 : 2 * ((d + 1) * t) * p₁ ≤ p := by
        have h := two_mul_succ_mul_t_mul_levelsP_le (t := t) ha hb1 hb hc2 hd
        simpa [p, p₁, mul_assoc] using h
      have hnc : ({u : V | u ∈ N ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard =
          (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext u
        simp
      have hlt := lt_of_le_of_lt h3 (hnc ▸ hN_nonadj v hv)
      exact le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
    let rest : Finset (Fin k) := Finset.univ.erase i₀
    have hrest_card : rest.card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    let badIdx (v : V) : Finset (Fin k) :=
      rest.filter (fun i ↦ p₁ ≤ ((L i).filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card)
    -- Case split on Claim (3): whether some `v ∈ N` has at least `k₁` bad indices in `rest`.
    by_cases hcase3 : ∃ v ∈ N, k₁ ≤ (badIdx v).card
    · obtain ⟨v, hvN, hvbad⟩ := hcase3
      have hsub_le : k₁ - 1 ≤ (badIdx v).card := by omega
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hsub_le
      let eJ : Fin (k₁ - 1) ≃ J :=
        (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
      let f : Fin k₁ → Fin k := fun j ↦
        if h : j.1 = 0 then i₀ else (eJ ⟨j.1 - 1, by omega⟩).1
      have hf_zero : ∀ j : Fin k₁, j.1 = 0 → f j = i₀ := fun j hj ↦ by
        simp [f, hj]
      have hf_mem_J : ∀ j : Fin k₁, j.1 ≠ 0 → f j ∈ J := fun j hj ↦ by
        simp only [f, hj, ↓reduceDIte]
        exact (eJ ⟨j.1 - 1, by omega⟩).2
      have hf_ne_i₀ : ∀ j : Fin k₁, j.1 ≠ 0 → f j ≠ i₀ := fun j hj ↦ by
        have hmem : f j ∈ rest := Finset.filter_subset _ _ (hJsub (hf_mem_J j hj))
        exact (Finset.mem_erase.mp hmem).1
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        by_cases h₁ : j₁.1 = 0 <;> by_cases h₂ : j₂.1 = 0
        · exact Fin.ext (by omega)
        · exfalso
          rw [hf_zero j₁ h₁] at heq
          exact hf_ne_i₀ j₂ h₂ heq.symm
        · exfalso
          rw [hf_zero j₂ h₂] at heq
          exact hf_ne_i₀ j₁ h₁ heq
        · simp only [f, h₁, h₂, ↓reduceDIte] at heq
          have heq' := eJ.injective (Subtype.ext heq)
          exact Fin.ext (by
            have hval := congrArg Fin.val heq'
            dsimp at hval
            omega)
      let fEmb : Fin k₁ ↪ Fin k := ⟨f, hf_inj⟩
      let L' : Fin k₁ → Finset V := fun j ↦
        if j.1 = 0 then N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)
        else (L (f j)).filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)
      have hL'_sub : ∀ j : Fin k₁, L' j ⊆ L (f j) := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp only [L', hj, ↓reduceIte, hf_zero j hj]
          exact (Finset.filter_subset _ N).trans hNL
        · simp only [L', hj, ↓reduceIte]
          exact Finset.filter_subset _ _
      have hL'_nonadj : ∀ j : Fin k₁, ∀ u ∈ L' j, u ≠ v ∧ ¬ G.Adj v u := fun j u hu ↦ by
        by_cases hj : j.1 = 0
        · simp only [L', hj, ↓reduceIte, Finset.mem_filter] at hu
          exact hu.2
        · simp only [L', hj, ↓reduceIte, Finset.mem_filter] at hu
          exact hu.2
      have hL'_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (L' j₁) (L' j₂)) := fun j₁ j₂ hne ↦
        (hdisj (hf_inj.ne hne)).mono (hL'_sub j₁) (hL'_sub j₂)
      have hL'_card : ∀ j : Fin k₁, p₁ ≤ (L' j).card := fun j ↦ by
        by_cases hj : j.1 = 0
        · simp only [L', hj, ↓reduceIte]
          exact hN_nonadj_p₁ v hvN
        · simp only [L', hj, ↓reduceIte]
          exact (Finset.mem_filter.mp (hJsub (hf_mem_J j hj))).2
      have hmeas : (a + 1) * (c + d) + (b - 1) < m := by omega
      obtain ⟨I₁, X₁, hI₁card, hX₁sub, hX₁indep, hX₁ne0, hX₁eq0⟩ :=
        ih _ hmeas rfl (by omega) hc hG hL'_disj hL'_card
      let I : Finset (Fin k) := I₁.map fEmb
      let X : Fin k → Finset V := fun i ↦
        if h : ∃ j : Fin k₁, f j = i then
          if i.1 = 0 then insert v (X₁ h.choose) else X₁ h.choose
        else ∅
      have hXf : ∀ j : Fin k₁, X (f j) = if j.1 = 0 then insert v (X₁ j) else X₁ j := by
        intro j
        have hex : ∃ j' : Fin k₁, f j' = f j := ⟨j, rfl⟩
        have hch : hex.choose = j := hf_inj hex.choose_spec
        by_cases hj : j.1 = 0
        · have hf0 : (f j).1 = 0 := by rw [hf_zero j hj]
          simp [X, hex, hch, hj, hf0]
        · have hfne : (f j).1 ≠ 0 := fun h0 ↦ hf_ne_i₀ j hj (Fin.ext h0)
          simp [X, hex, hch, hj, hfne]
      refine ⟨I, X, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_map, hI₁card]
      · intro i hi
        obtain ⟨j, hjI₁, rfl⟩ := Finset.mem_map.mp hi
        change X (f j) ⊆ L (f j)
        rw [hXf j]
        by_cases hj : j.1 = 0
        · simp only [hj, ↓reduceIte]
          refine Finset.insert_subset_iff.mpr ⟨?_, (hX₁sub j hjI₁).trans (hL'_sub j)⟩
          rw [hf_zero j hj]
          exact hNL hvN
        · simp only [hj, ↓reduceIte]
          exact (hX₁sub j hjI₁).trans (hL'_sub j)
      · have hmem_or : ∀ u ∈ ⋃ i ∈ I, (X i : Set V),
            u = v ∨ u ∈ ⋃ j ∈ I₁, (X₁ j : Set V) := by
          intro u hu
          simp only [Set.mem_iUnion, Finset.mem_coe] at hu ⊢
          obtain ⟨i, hiI, hui⟩ := hu
          obtain ⟨j, hjI₁, rfl⟩ := Finset.mem_map.mp hiI
          change u ∈ X (f j) at hui
          rw [hXf j] at hui
          by_cases hj : j.1 = 0
          · simp only [hj, ↓reduceIte, Finset.mem_insert] at hui
            rcases hui with rfl | huX₁
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hjI₁, huX₁⟩
          · simp only [hj, ↓reduceIte] at hui
            exact Or.inr ⟨j, hjI₁, hui⟩
        intro u₁ hu₁ u₂ hu₂ hne hadj
        rcases hmem_or u₁ hu₁ with rfl | hu₁' <;> rcases hmem_or u₂ hu₂ with rfl | hu₂'
        · exact hne rfl
        · simp only [Set.mem_iUnion, Finset.mem_coe] at hu₂'
          obtain ⟨j, hjI₁, hu₂X⟩ := hu₂'
          exact (hL'_nonadj j u₂ (hX₁sub j hjI₁ hu₂X)).2 hadj
        · simp only [Set.mem_iUnion, Finset.mem_coe] at hu₁'
          obtain ⟨j, hjI₁, hu₁X⟩ := hu₁'
          exact (hL'_nonadj j u₁ (hX₁sub j hjI₁ hu₁X)).2 hadj.symm
        · exact hX₁indep hu₁' hu₂' hne hadj
      · intro i hi hne
        obtain ⟨j, hjI₁, rfl⟩ := Finset.mem_map.mp hi
        change a ≤ (X (f j)).card
        have hj : j.1 ≠ 0 := fun h0 ↦ hne (by change (f j).1 = 0; rw [hf_zero j h0])
        rw [hXf j]
        simp only [hj, ↓reduceIte]
        exact hX₁ne0 j hjI₁ hj
      · intro i hi h0
        obtain ⟨j, hjI₁, rfl⟩ := Finset.mem_map.mp hi
        change b ≤ (X (f j)).card
        have hj : j.1 = 0 := by
          by_contra hjne
          exact hf_ne_i₀ j hjne (Fin.ext h0)
        rw [hXf j]
        simp only [hj, ↓reduceIte]
        have hv_notMem : v ∉ X₁ j := fun hvX ↦ (hL'_nonadj j v (hX₁sub j hjI₁ hvX)).1 rfl
        rw [Finset.card_insert_of_notMem hv_notMem]
        have hge := hX₁eq0 j hjI₁ hj
        omega
    -- Case 3 holds: every `v ∈ N` has `< k₁` bad indices in `rest`.
    · push Not at hcase3
      let goodIdx (v : V) : Finset (Fin k) := rest \ badIdx v
      have hgood_pow : ∀ v ∈ N, goodIdx v ∈ rest.powerset := fun v _ ↦
        Finset.mem_powerset.mpr Finset.sdiff_subset
      have hgood_card : ∀ v ∈ N, k₂ ≤ (goodIdx v).card := by
        intro v hv
        have hk_sum : k₁ + k₂ ≤ k := levelsK_sub_one_add_levelsK_le ha hb1 hb hc2 hd
        have hbad_sub : badIdx v ⊆ rest := Finset.filter_subset _ rest
        have hsdiff := Finset.card_sdiff_add_card_eq_card hbad_sub
        have hlt := hcase3 v hv
        dsimp only [goodIdx]
        omega
      -- Pigeonhole over `rest.powerset` (cardinality `2 ^ (k - 1)`).
      let fiber (S : Finset (Fin k)) : Finset V := N.filter (fun v ↦ goodIdx v = S)
      have hpow_ne : rest.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset rest⟩
      obtain ⟨I', hI'pow, hI'max⟩ :=
        Finset.exists_max_image rest.powerset (fun S ↦ (fiber S).card) hpow_ne
      have hN_ge : 2 ^ (k - 1) * t ≤ N.card := by
        have h4 : 2 ^ k * t ≤ p := two_pow_levelsK_mul_le_levelsP (by omega) ht hc
        have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk_pos]
        rw [hpow, mul_assoc] at h4
        omega
      have hcov : N ⊆ rest.powerset.biUnion fiber := by
        intro v hv
        exact Finset.mem_biUnion.mpr ⟨goodIdx v, hgood_pow v hv,
          Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
      have hfiber_ge : t ≤ (fiber I').card := by
        have hmul : 2 ^ (k - 1) * t ≤ 2 ^ (k - 1) * (fiber I').card := by
          calc 2 ^ (k - 1) * t ≤ N.card := hN_ge
            _ ≤ (rest.powerset.biUnion fiber).card := Finset.card_le_card hcov
            _ ≤ ∑ S ∈ rest.powerset, (fiber S).card := Finset.card_biUnion_le
            _ ≤ ∑ _S ∈ rest.powerset, (fiber I').card :=
              Finset.sum_le_sum fun S hS ↦ hI'max S hS
            _ = rest.powerset.card * (fiber I').card := by simp
            _ = 2 ^ (k - 1) * (fiber I').card := by rw [Finset.card_powerset, hrest_card]
        exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by omega))
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hfiber_ge
      have hT_N : ∀ v ∈ T, v ∈ N := fun v hv ↦ (Finset.mem_filter.mp (hTsub hv)).1
      have hT_good : ∀ v ∈ T, goodIdx v = I' := fun v hv ↦ (Finset.mem_filter.mp (hTsub hv)).2
      have hI'_rest : I' ⊆ rest := Finset.mem_powerset.mp hI'pow
      have hI'_card : k₂ ≤ I'.card := by
        obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        rw [← hT_good v₀ hv₀]
        exact hgood_card v₀ (hT_N v₀ hv₀)
      -- Common neighbors of `T` in `L i` for each `i ∈ I'`.
      let L_comm (i : Fin k) : Finset V := (L i).filter (fun u ↦ ∀ v ∈ T, G.Adj v u)
      have hL_comm_card : ∀ i ∈ I', p₂ ≤ (L_comm i).card := by
        intro i hi
        have hi_ne : i₀ ≠ i := (Finset.mem_erase.mp (hI'_rest hi)).1.symm
        have hdisj_i : Disjoint (L i₀) (L i) := hdisj hi_ne
        have hsdiff_sub :
            L i \ L_comm i ⊆ T.biUnion (fun v ↦ (L i).filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)) := by
          intro u hu
          rw [Finset.mem_sdiff] at hu
          have huL : u ∈ L i := hu.1
          have hnot : ¬ ∀ v ∈ T, G.Adj v u := fun hall ↦
            hu.2 (Finset.mem_filter.mpr ⟨huL, hall⟩)
          push Not at hnot
          obtain ⟨v, hvT, hnotAdj⟩ := hnot
          have hvL₀ : v ∈ L i₀ := hNL (hT_N v hvT)
          have huv : u ≠ v := fun heq ↦
            Finset.disjoint_left.mp hdisj_i hvL₀ (heq ▸ huL)
          exact Finset.mem_biUnion.mpr ⟨v, hvT, Finset.mem_filter.mpr ⟨huL, huv, hnotAdj⟩⟩
        have hsdiff_le : (L i \ L_comm i).card ≤ t * p₁ := by
          calc (L i \ L_comm i).card
              ≤ (T.biUnion (fun v ↦ (L i).filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u))).card :=
                Finset.card_le_card hsdiff_sub
            _ ≤ ∑ v ∈ T, ((L i).filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _v ∈ T, p₁ := by
                refine Finset.sum_le_sum fun v hvT ↦ ?_
                have hi_good : i ∈ goodIdx v := (hT_good v hvT).symm ▸ hi
                have hi_notBad : i ∉ badIdx v := (Finset.mem_sdiff.mp hi_good).2
                have hi_rest : i ∈ rest := hI'_rest hi
                have hnotge : ¬ p₁ ≤ ((L i).filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card :=
                  fun hge ↦ hi_notBad (Finset.mem_filter.mpr ⟨hi_rest, hge⟩)
                omega
            _ = t * p₁ := by simp [hTcard]
        have hpart : (L i \ L_comm i).card + (L_comm i).card = (L i).card :=
          Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (L i))
        have h5 : t * p₁ + p₂ ≤ p := mul_levelsP_add_levelsP_le ha ht hb1 hb hc2 hd
        have hLi : p ≤ (L i).card := hcard i
        omega
      -- Induced subgraph on `U = ⋃ i ∈ I', L_comm i`.
      let U : Set V := ⋃ i ∈ I', (L_comm i : Set V)
      have hU_comp : ∀ u ∈ U, ∀ v ∈ T, G.Adj v u := by
        intro u hu v hv
        simp only [U, Set.mem_iUnion, Finset.mem_coe] at hu
        obtain ⟨i, _, hui⟩ := hu
        exact (Finset.mem_filter.mp hui).2 v hv
      have hGU : completeEquipartiteNum (G.induce U) ((d - 1) + 1) < t := by
        rw [Nat.sub_add_cancel hd]
        exact completeEquipartiteNum_induce_lt_of_complete_to hTcard hU_comp hG
      obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hI'_card
      let eJ : Fin k₂ ≃ J := (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
      let g : Fin k₂ ↪ Fin k := ⟨fun j ↦ (eJ j).1, Subtype.val_injective.comp eJ.injective⟩
      have hg_mem : ∀ j : Fin k₂, g j ∈ I' := fun j ↦ hJsub (eJ j).2
      let L' : Fin k₂ → Finset U := fun j ↦
        (L_comm (g j)).attach.map
          ⟨fun u ↦ ⟨u.1, Set.mem_biUnion (hg_mem j) u.2⟩,
            fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hL'_mem : ∀ j : Fin k₂, ∀ u ∈ L' j, u.1 ∈ L_comm (g j) := by
        intro j u hu
        obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hu
        exact w.2
      have hL'_disj : Pairwise (fun j₁ j₂ ↦ Disjoint (L' j₁) (L' j₂)) := by
        intro j₁ j₂ hne
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        have h1 : u.1 ∈ L (g j₁) := Finset.filter_subset _ _ (hL'_mem j₁ u hu₁)
        have h2 : u.1 ∈ L (g j₂) := Finset.filter_subset _ _ (hL'_mem j₂ u hu₂)
        exact Finset.disjoint_left.mp (hdisj (g.injective.ne hne)) h1 h2
      have hL'_card : ∀ j : Fin k₂, p₂ ≤ (L' j).card := fun j ↦ by
        simp only [L', Finset.card_map, Finset.card_attach]
        exact hL_comm_card (g j) (hg_mem j)
      have hmeas : (a + 1) * (c + (d - 1)) + a < m := by
        have hcd : c + (d - 1) + 1 = c + d := by omega
        have hmul : (a + 1) * (c + d) = (a + 1) * (c + (d - 1)) + (a + 1) := by
          rw [← hcd, Nat.mul_add, mul_one]
        omega
      obtain ⟨I₂, X₂, hI₂card, hX₂sub, hX₂indep, hX₂ne0, hX₂eq0⟩ :=
        ih _ hmeas rfl le_rfl hc hGU hL'_disj hL'_card
      let I : Finset (Fin k) := I₂.map g
      let X : Fin k → Finset V := fun i ↦
        if h : ∃ j : Fin k₂, g j = i then (X₂ h.choose).map (.subtype _) else ∅
      have hXg : ∀ j : Fin k₂, X (g j) = (X₂ j).map (.subtype _) := fun j ↦ by
        simp [X]
      refine ⟨I, X, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_map, hI₂card]
      · intro i hi
        obtain ⟨j, hjI₂, rfl⟩ := Finset.mem_map.mp hi
        rw [hXg j]
        intro v hv
        obtain ⟨u, huX₂, rfl⟩ := Finset.mem_map.mp hv
        exact Finset.filter_subset _ _ (hL'_mem j u (hX₂sub j hjI₂ huX₂))
      · intro v₁ hv₁ v₂ hv₂ hne hadj
        simp only [Set.mem_iUnion, Finset.mem_coe] at hv₁ hv₂
        obtain ⟨i₁, hi₁, hv₁X⟩ := hv₁
        obtain ⟨i₂, hi₂, hv₂X⟩ := hv₂
        obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_map.mp hi₁
        obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_map.mp hi₂
        rw [hXg j₁] at hv₁X
        rw [hXg j₂] at hv₂X
        obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hv₁X
        obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hv₂X
        have hu_ne : u₁ ≠ u₂ := fun heq ↦ hne (congrArg Subtype.val heq)
        exact hX₂indep (Set.mem_biUnion hj₁ hu₁) (Set.mem_biUnion hj₂ hu₂) hu_ne hadj
      · intro i hi _
        obtain ⟨j, hjI₂, rfl⟩ := Finset.mem_map.mp hi
        rw [hXg j, Finset.card_map]
        by_cases hj : j.1 = 0
        · exact hX₂eq0 j hjI₂ hj
        · exact hX₂ne0 j hjI₂ hj
      · intro i hi h0
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
        have hne : g j ≠ i₀ := (Finset.mem_erase.mp (hI'_rest (hg_mem j))).1
        exact (hne (Fin.ext h0)).elim

/-- **Inductive levels theorem.** Let `a ≥ 2`, `t ≥ 1`, `b ≤ a`, `c ≥ 1`, and
`d : ℕ`. If `G` is a finite simple graph with `completeEquipartiteNum G (d + 1) < t`, and
`L : Fin (levelsK a b c d) → Finset V` is a family of pairwise disjoint vertex finsets each of
cardinality at least `levelsP a t b c d`, then there exist `I` of cardinality `c` and subsets
`X i ⊆ L i` (`i ∈ I`) whose union is an independent set in `G`, with `a ≤ (X i).card` for
`i ∈ I` (`i.1 ≠ 0`) and `b ≤ (X i).card` for `i ∈ I` (`i.1 = 0`). -/
theorem levels {V : Type*} [Finite V] {G : SimpleGraph V}
    {a t b c d : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (hb : b ≤ a) (hc : 1 ≤ c)
    (hG : completeEquipartiteNum G (d + 1) < t)
    {L : Fin (levelsK a b c d) → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (hcard : ∀ i, levelsP a t b c d ≤ (L i).card) :
    ∃ (I : Finset (Fin (levelsK a b c d))) (X : Fin (levelsK a b c d) → Finset V),
      I.card = c ∧
      (∀ i ∈ I, X i ⊆ L i) ∧
      G.IsIndepSet (⋃ i ∈ I, (X i : Set V)) ∧
      (∀ i ∈ I, i.1 ≠ 0 → a ≤ (X i).card) ∧
      (∀ i ∈ I, i.1 = 0 → b ≤ (X i).card) :=
  levels_aux ha ht ((a + 1) * (c + d) + b) rfl hb hc hG hdisj hcard

/-- **Symmetric levels theorem.** Let `s ≥ 2`, `t ≥ 1`, and `d : ℕ`. If `G` is
a finite simple graph with `completeEquipartiteNum G (d + 1) < t`, and
`L : Fin (s ^ (2 * d + 2)) → Finset V` is a family of pairwise disjoint vertex finsets each of
cardinality at least `2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s)`, then there exist `I` of
cardinality `s` and subsets `X i ⊆ L i` (`i ∈ I`) whose union is an independent set in `G`, with
`s ≤ (X i).card` for every `i ∈ I`. -/
theorem levels2 {V : Type*} [Finite V] {G : SimpleGraph V}
    {s t d : ℕ} (hs : 2 ≤ s) (ht : 1 ≤ t)
    (hG : completeEquipartiteNum G (d + 1) < t)
    {L : Fin (s ^ (2 * d + 2)) → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (L i) (L j)))
    (hcard : ∀ i, 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s) ≤ (L i).card) :
    ∃ (I : Finset (Fin (s ^ (2 * d + 2)))) (X : Fin (s ^ (2 * d + 2)) → Finset V),
      I.card = s ∧
      (∀ i ∈ I, X i ⊆ L i) ∧
      G.IsIndepSet (⋃ i ∈ I, (X i : Set V)) ∧
      (∀ i ∈ I, s ≤ (X i).card) := by
  have hk : levelsK s s s d = s ^ (2 * d + 2) := by
    rw [levelsK_eq_self, ← sq, ← pow_mul, Nat.mul_add]
  have hp : levelsP s t s s d = 2 ^ (s ^ (2 * d + 2)) * t ^ (d * s + s ^ 2 + s) := by
    rw [levelsP_eq, hk]
    congr 2
    ring
  let e : Fin (levelsK s s s d) ≃ Fin (s ^ (2 * d + 2)) := finCongr hk
  obtain ⟨I', X', hI'card, hX'sub, hX'indep, hX'ne0, hX'eq0⟩ :=
    levels hs ht le_rfl (by omega) hG (L := fun i ↦ L (e i))
      (fun i j hij ↦ hdisj (e.injective.ne hij))
      (fun i ↦ hp.symm ▸ hcard (e i))
  refine ⟨I'.map e.toEmbedding, fun j ↦ X' (e.symm j), ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_map, hI'card]
  · intro j hj
    obtain ⟨i, hiI', rfl⟩ := Finset.mem_map.mp hj
    simpa using hX'sub i hiI'
  · have hunion : (⋃ j ∈ I'.map e.toEmbedding, (X' (e.symm j) : Set V)) =
        ⋃ i ∈ I', (X' i : Set V) := by
      ext v
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨i, hiI', rfl⟩, hv⟩
        exact ⟨i, hiI', by simpa using hv⟩
      · rintro ⟨i, hiI', hv⟩
        exact ⟨e i, ⟨i, hiI', rfl⟩, by simpa using hv⟩
    rw [hunion]
    exact hX'indep
  · intro j hj
    obtain ⟨i, hiI', rfl⟩ := Finset.mem_map.mp hj
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    by_cases hi : i.1 = 0
    · exact hX'eq0 i hiI' hi
    · exact hX'ne0 i hiI' hi

end LevelsTheorem

end Papers.arxiv_2202_05557
