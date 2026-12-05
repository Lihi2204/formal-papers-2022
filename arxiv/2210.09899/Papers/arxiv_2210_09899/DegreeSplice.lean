module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.IdenticalRings
import Mathlib.Tactic.Ring

/-!
# Elementary Degree-Reduction Recurrence and Irrelevant-Ring Contraction

This module formalizes Section 4.4 of Michael Lampis, *First Order Logic on Pathwidth Revisited
Again* (`arXiv:2210.09899`, `fopathwidth.tex:1419–1610`):

* The double-exponential rank-threshold recurrence `pathwidthDelta` (,
  `fopathwidth.tex:1475–1482`) and its elementary growth bound `isElementary_pathwidthDelta`
  (Observation, `fopathwidth.tex:1484–1486`).
* Exact arithmetic margin inequalities showing that `pathwidthDelta p q (i + 1)` strictly dominates
  the two-stage block-isomorphism Ramsey threshold `hatRStar` for all `p ≥ 1`, `q ≥ 1`.
* Spliced path-decomposition contraction `spliceGraph` / `spliceBags` on `(p₀, q₀)`, preserving all
  normalized ranked path-decomposition invariants while strictly decreasing `|V|`.
* **Lemma (, `fopathwidth.tex:1490–1501`)** (`exists_smaller_normalized_equiv`):
  whenever some vertex `v` in a normalized ranked path decomposition appears in strictly more than
  `3 * p * pathwidthDelta p q ((ρ v).val + 1)` bags, there is a strictly smaller graph with a
  normalized ranked path decomposition agreeing on all FO sentences of quantifier rank (and hence
  quantifier count) at most `q`.
* Iterated bounded-degree kernelization (`exists_bounded_degree_equiv`), producing an equivalent
  graph of maximum degree at most `3 * p ^ 2 * pathwidthDelta p q p`.
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib FirstOrder Language Cslib.Logic.FO

/-! ### Definition of `Δ_{p,q}(i)` and elementary bound (`fopathwidth.tex:1475–1486`) -/

/-- **Definition (, `fopathwidth.tex:1475–1482`)**: The rank-threshold function
`Δ_{p,q}(i)` (1-indexed on `i ∈ {1, ..., p}`, extended by `Δ_{p,q}(0) = 3 * p`), defined by
`Δ_{p,q}(1) = 3 * p` and `Δ_{p,q}(i + 1) = 2 ^ (2 ^ (Δ_{p,q}(i) * 2 ^ (20 * q * p ^ 2)))`. -/
@[expose] def pathwidthDelta (p q : ℕ) : ℕ → ℕ
  | 0 => 3 * p
  | 1 => 3 * p
  | i + 2 => 2 ^ (2 ^ (pathwidthDelta p q (i + 1) * 2 ^ (20 * q * p ^ 2)))

@[simp]
theorem pathwidthDelta_zero (p q : ℕ) : pathwidthDelta p q 0 = 3 * p := rfl

@[simp]
theorem pathwidthDelta_one (p q : ℕ) : pathwidthDelta p q 1 = 3 * p := rfl

/-- Step equation of `pathwidthDelta` for every `i ≥ 1`. -/
theorem pathwidthDelta_succ_of_pos {p q i : ℕ} (hi : 1 ≤ i) :
    pathwidthDelta p q (i + 1) = 2 ^ (2 ^ (pathwidthDelta p q i * 2 ^ (20 * q * p ^ 2))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [show 1 + k + 1 = k + 2 by omega, pathwidthDelta, show 1 + k = k + 1 by omega]

/-- Lower bound `3 * p ≤ pathwidthDelta p q i` for all `i`. -/
theorem three_mul_le_pathwidthDelta (p q : ℕ) : ∀ i : ℕ, 3 * p ≤ pathwidthDelta p q i
  | 0 => le_rfl
  | 1 => le_rfl
  | i + 2 => by
    have ih := three_mul_le_pathwidthDelta p q (i + 1)
    have hpow_pos : 1 ≤ 2 ^ (20 * q * p ^ 2) := Nat.one_le_two_pow
    have h1 : pathwidthDelta p q (i + 1) ≤
        pathwidthDelta p q (i + 1) * 2 ^ (20 * q * p ^ 2) :=
      Nat.le_mul_of_pos_right _ hpow_pos
    have h2 : pathwidthDelta p q (i + 1) <
        2 ^ (pathwidthDelta p q (i + 1) * 2 ^ (20 * q * p ^ 2)) :=
      lt_of_le_of_lt h1 Nat.lt_two_pow_self
    exact ih.trans (h2.le.trans Nat.lt_two_pow_self.le)

/-- `pathwidthDelta p q` is strictly increasing on `i ≥ 1`. -/
theorem pathwidthDelta_strictMono (p q : ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    pathwidthDelta p q i < pathwidthDelta p q j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
  induction d with
  | zero =>
    rw [Nat.add_zero, pathwidthDelta_succ_of_pos hi]
    have h1 : pathwidthDelta p q i ≤ pathwidthDelta p q i * 2 ^ (20 * q * p ^ 2) :=
      Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    exact lt_of_le_of_lt h1 (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)
  | succ d ih =>
    refine lt_trans (ih (by omega)) ?_
    rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega, pathwidthDelta_succ_of_pos (by omega)]
    have h1 : pathwidthDelta p q (i + 1 + d) ≤
        pathwidthDelta p q (i + 1 + d) * 2 ^ (20 * q * p ^ 2) :=
      Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
    exact lt_of_le_of_lt h1 (Nat.lt_two_pow_self.trans Nat.lt_two_pow_self)

/-- Monotonicity of `pathwidthDelta p q` on all indices. -/
theorem pathwidthDelta_mono (p q : ℕ) {i j : ℕ} (hij : i ≤ j) :
    pathwidthDelta p q i ≤ pathwidthDelta p q j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · rcases i with _ | i
    · exact three_mul_le_pathwidthDelta p q j
    · exact (pathwidthDelta_strictMono p q (by omega) hlt).le

/-- Monotonicity of `pathwidthDelta p q i` in `q`. -/
theorem pathwidthDelta_mono_q (p : ℕ) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) :
    ∀ i : ℕ, pathwidthDelta p q₁ i ≤ pathwidthDelta p q₂ i
  | 0 => le_rfl
  | 1 => le_rfl
  | i + 2 => by
    apply Nat.pow_le_pow_right (by omega)
    apply Nat.pow_le_pow_right (by omega)
    refine Nat.mul_le_mul (pathwidthDelta_mono_q p hq (i + 1))
      (Nat.pow_le_pow_right (by omega) ?_)
    exact Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 20 hq)

/-- For every fixed `p` and `i`, `q ↦ pathwidthDelta p q i` is elementary (`IsElementary`). -/
theorem isElementary_pathwidthDelta_at (p : ℕ) :
    ∀ i : ℕ, IsElementary fun q ↦ pathwidthDelta p q i
  | 0 => PaperLib.Complexity.IsElementaryBounded.const (3 * p)
  | 1 => PaperLib.Complexity.IsElementaryBounded.const (3 * p)
  | i + 2 => by
    have hlin : IsElementary fun q ↦ 20 * q * p ^ 2 :=
      ((PaperLib.Complexity.IsElementaryBounded.const 20).mul
        PaperLib.Complexity.IsElementaryBounded.id).mul
        (PaperLib.Complexity.IsElementaryBounded.const (p ^ 2))
    exact (((isElementary_pathwidthDelta_at p (i + 1)).mul hlin.two_pow).two_pow).two_pow

/-- **Observation (`fopathwidth.tex:1484–1486`)**: For every fixed positive integer `p` (in fact
for every `p : ℕ`), `q ↦ Δ_{p,q}(p)` is elementary (bounded by an exponential tower of height
depending only on `p`). -/
theorem isElementary_pathwidthDelta (p : ℕ) :
    IsElementary fun q ↦ pathwidthDelta p q p :=
  isElementary_pathwidthDelta_at p p

/-! ### Double-exponential Ramsey threshold margin (`fopathwidth.tex:1539–1555`) -/

/-- Block-radius parameter `L̂ = (3 * p * d) * (2 ^ q - 1)` in . -/
@[expose] def hatL (p q d : ℕ) : ℕ := (3 * p * d) * (2 ^ q - 1)

/-- Inner block-class exponent `E₁ = (2 * L̂ + 1) * (p ^ 2 + 2 * p + k * p)`. -/
@[expose] def hatExp1 (p q k d : ℕ) : ℕ := (2 * hatL p q d + 1) * (p ^ 2 + 2 * p + k * p)

/-- Inner pigeonhole block length `R̂ = 25 * L̂ * (2 ^ E₁ + 1)` (`fopathwidth.tex:1543–1545`). -/
@[expose] def hatR (p q k d : ℕ) : ℕ := 25 * hatL p q d * (2 ^ hatExp1 p q k d + 1)

/-- Outer block-class exponent `E₂ = (R̂ + 1) * (p ^ 2 + 2 * p + k * p)`. -/
@[expose] def hatExp2 (p q k d : ℕ) : ℕ := (hatR p q k d + 1) * (p ^ 2 + 2 * p + k * p)

/-- Outer pigeonhole span `R̂* = 10 * R̂ * ((2 ^ q + 1) * 2 ^ E₂)` (`fopathwidth.tex:1548–1550`). -/
@[expose] def hatRStar (p q k d : ℕ) : ℕ := 10 * hatR p q k d * ((2 ^ q + 1) * 2 ^ hatExp2 p q k d)

/-- Exact arithmetic margin of  (`fopathwidth.tex:1551–1555`): for all `p ≥ 1`,
`q ≥ 1`, `k ≤ p`, and `d ≥ 3 * p`, the entire buffered Ramsey window `R̂* + 8 * L̂ + 8 * Δ̂ + 2` is
strictly smaller than `(3 / 5) * 2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2)))`. -/
theorem hatRStar_margin_lt {p q k d : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hk : k ≤ p)
    (hd : 3 * p ≤ d) :
    5 * (hatRStar p q k d + 8 * hatL p q d + 8 * (3 * p * d) + 2) <
      3 * 2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2))) := by
  have hd3 : 3 ≤ d := by omega
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have hqp2 : 1 ≤ q * p ^ 2 := Nat.mul_pos hq hp2
  have hp_pow : p ≤ 2 ^ (p ^ 2) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  have hfactor : p ^ 2 + 2 * p + k * p ≤ 4 * p ^ 2 := by nlinarith
  have hr_pos : 1 ≤ 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := Nat.le_self_pow (by omega) 2; omega
  have hL_ge : 3 * p * d ≤ hatL p q d := Nat.le_mul_of_pos_right _ hr_pos
  have hL_ge9 : 9 ≤ hatL p q d := le_trans (by nlinarith) hL_ge
  have hL_le : hatL p q d ≤ 3 * p * d * 2 ^ q := by
    dsimp [hatL]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2L1 : 2 * hatL p q d + 1 ≤ 6 * p * d * 2 ^ q := by
    have hsub : 2 ^ q - 1 + 1 = 2 ^ q := Nat.sub_add_cancel Nat.one_le_two_pow
    have : 2 * ((3 * p * d) * (2 ^ q - 1)) + 2 * (3 * p * d) = 6 * p * d * 2 ^ q := by
      calc 2 * ((3 * p * d) * (2 ^ q - 1)) + 2 * (3 * p * d)
          = 6 * p * d * (2 ^ q - 1 + 1) := by ring
        _ = 6 * p * d * 2 ^ q := by rw [hsub]
    dsimp [hatL]; nlinarith
  -- Helper: `6 * m ≤ 2 ^ (9 * m)` for every `m ≥ 1`.
  have h6m : ∀ m : ℕ, 1 ≤ m → 6 * m ≤ 2 ^ (9 * m) := by
    intro m hm
    have : 9 * m ≤ 2 ^ (9 * m) := Nat.lt_two_pow_self.le
    omega
  -- Bound `E₁ ≤ d * 2 ^ (9 * q * p ^ 2)`.
  have hE1 : hatExp1 p q k d ≤ d * 2 ^ (9 * q * p ^ 2) := by
    have hp3 : p ^ 3 ≤ 2 ^ (3 * p ^ 2) := by
      calc p ^ 3 ≤ (2 ^ (p ^ 2)) ^ 3 := Nat.pow_le_pow_left hp_pow 3
        _ = 2 ^ (3 * p ^ 2) := by rw [← pow_mul]; ring_nf
    calc hatExp1 p q k d
        ≤ (6 * p * d * 2 ^ q) * (4 * p ^ 2) := Nat.mul_le_mul h2L1 hfactor
      _ = d * (24 * p ^ 3 * 2 ^ q) := by ring
      _ ≤ d * (2 ^ 5 * 2 ^ (3 * p ^ 2) * 2 ^ q) := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hp3)
      _ = d * 2 ^ (5 + 3 * p ^ 2 + q) := by rw [← pow_add, ← pow_add]
      _ ≤ d * 2 ^ (9 * q * p ^ 2) := by
          apply Nat.mul_le_mul_left
          apply Nat.pow_le_pow_right (by omega)
          have h1 : p ^ 2 ≤ q * p ^ 2 := Nat.le_mul_of_pos_left _ hq
          have h2 : q ≤ q * p ^ 2 := Nat.le_mul_of_pos_right _ hp2
          nlinarith
  -- Bound `R̂ + 1 ≤ 2 ^ (d * 2 ^ (10 * q * p ^ 2))`.
  have hR1 : hatR p q k d + 1 ≤ 2 ^ (d * 2 ^ (10 * q * p ^ 2)) := by
    have hpowE1 : 1 ≤ 2 ^ hatExp1 p q k d := Nat.one_le_two_pow
    have hstep1 : hatR p q k d + 1 ≤ 51 * hatL p q d * 2 ^ hatExp1 p q k d := by
      dsimp [hatR]; nlinarith
    have hstep2 : 51 * hatL p q d ≤ 153 * p * d * 2 ^ q := by
      calc 51 * hatL p q d ≤ 51 * (3 * p * d * 2 ^ q) := Nat.mul_le_mul_left 51 hL_le
        _ = 153 * p * d * 2 ^ q := by ring
    calc hatR p q k d + 1
        ≤ (153 * p * d * 2 ^ q) * 2 ^ hatExp1 p q k d := Nat.mul_le_mul_right _ hstep2 |>
            le_trans hstep1
      _ ≤ (2 ^ 8 * 2 ^ (p ^ 2) * 2 ^ d * 2 ^ q) * 2 ^ (d * 2 ^ (9 * q * p ^ 2)) := by
          refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) hE1)
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul ?_ Nat.lt_two_pow_self.le)
          exact Nat.mul_le_mul (by omega) hp_pow
      _ = 2 ^ (8 + p ^ 2 + d + q + d * 2 ^ (9 * q * p ^ 2)) := by
          simp only [← pow_add]
      _ ≤ 2 ^ (d * 2 ^ (10 * q * p ^ 2)) := by
          apply Nat.pow_le_pow_right (by omega)
          have hextra : 8 + p ^ 2 + d + q ≤ d * (6 * (q * p ^ 2)) := by
            have h1 : p ^ 2 ≤ q * p ^ 2 := Nat.le_mul_of_pos_left _ hq
            have h2 : q ≤ q * p ^ 2 := Nat.le_mul_of_pos_right _ hp2
            nlinarith
          have h6 := h6m (q * p ^ 2) hqp2
          have h9 : d * (6 * (q * p ^ 2)) ≤ d * 2 ^ (9 * q * p ^ 2) :=
            Nat.mul_le_mul_left d (by rwa [show 9 * q * p ^ 2 = 9 * (q * p ^ 2) by ring])
          have hdouble : 2 * 2 ^ (9 * q * p ^ 2) ≤ 2 ^ (10 * q * p ^ 2) := by
            calc 2 * 2 ^ (9 * q * p ^ 2) = 2 ^ (1 + 9 * q * p ^ 2) := by rw [pow_add, pow_one]
              _ ≤ 2 ^ (10 * q * p ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)
          nlinarith
  set M := d * 2 ^ (10 * q * p ^ 2)
  have hpow10_ge16 : 16 ≤ 2 ^ (10 * q * p ^ 2) :=
    (show 16 = 2 ^ 4 by decide) ▸ Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hM_big : 48 ≤ M := by dsimp [M]; nlinarith
  -- Bound `E₂ ≤ 2 ^ (2 * M)`.
  have hE2 : hatExp2 p q k d ≤ 2 ^ (2 * M) := by
    have h4p2 : 4 * p ^ 2 ≤ 2 ^ M := by
      have hp2_M : 2 + 2 * p ^ 2 ≤ M := by
        have h1 : 6 * (q * p ^ 2) ≤ 2 ^ (9 * (q * p ^ 2)) := h6m (q * p ^ 2) hqp2
        have h2 : 2 ^ (9 * (q * p ^ 2)) ≤ 2 ^ (10 * q * p ^ 2) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
        have h3 : p ^ 2 ≤ q * p ^ 2 := Nat.le_mul_of_pos_left _ hq
        dsimp [M]; nlinarith
      calc 4 * p ^ 2 = 2 ^ 2 * (p * p) := by ring
        _ ≤ 2 ^ 2 * (2 ^ (p ^ 2) * 2 ^ (p ^ 2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hp_pow hp_pow)
        _ = 2 ^ (2 + 2 * p ^ 2) := by rw [← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hp2_M
    calc hatExp2 p q k d
        ≤ 2 ^ M * (4 * p ^ 2) := Nat.mul_le_mul hR1 hfactor
      _ ≤ 2 ^ M * 2 ^ M := Nat.mul_le_mul_left _ h4p2
      _ = 2 ^ (2 * M) := by rw [two_mul, pow_add]
  -- Bound the entire LHS by `2 ^ (2 ^ (2 * M + 1))`, with `2 * M + 1 < d * 2 ^ (20 * q * p ^ 2)`.
  have hR_pos : 25 * hatL p q d ≤ hatR p q k d := by
    dsimp [hatR]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hRS_ge : 10 * hatR p q k d ≤ hatRStar p q k d := by
    dsimp [hatRStar]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) Nat.one_le_two_pow)
  have hlhs_le : 5 * (hatRStar p q k d + 8 * hatL p q d + 8 * (3 * p * d) + 2) ≤
      16 * hatRStar p q k d := by omega
  have hRS_pow : 16 * hatRStar p q k d ≤ 2 ^ (2 ^ (2 * M + 1)) := by
    have h2q1 : 2 ^ q + 1 ≤ 2 * 2 ^ q := by have : 1 ≤ 2 ^ q := Nat.one_le_two_pow; omega
    have h2q_le_M : 2 * q ≤ M := by
      have h1 : 10 * q ≤ 10 * q * p ^ 2 := Nat.le_mul_of_pos_right _ hp2
      have h2 : 10 * q * p ^ 2 ≤ 2 ^ (10 * q * p ^ 2) := Nat.lt_two_pow_self.le
      have h3 : 2 * q ≤ 2 ^ (10 * q * p ^ 2) := by omega
      exact h3.trans (Nat.le_mul_of_pos_left _ (by omega))
    calc 16 * hatRStar p q k d
        ≤ 16 * (10 * (hatR p q k d + 1) * ((2 * 2 ^ q) * 2 ^ hatExp2 p q k d)) := by
          apply Nat.mul_le_mul_left
          dsimp [hatRStar]
          exact Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.le_succ _))
            (Nat.mul_le_mul_right _ h2q1)
      _ = 320 * (hatR p q k d + 1) * 2 ^ q * 2 ^ hatExp2 p q k d := by ring
      _ ≤ 2 ^ 9 * 2 ^ M * 2 ^ q * 2 ^ (2 ^ (2 * M)) := by
          have h320 : 320 ≤ 2 ^ 9 := by norm_num
          refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (by omega) hE2)
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h320 hR1)
      _ = 2 ^ (9 + M + q + 2 ^ (2 * M)) := by rw [← pow_add, ← pow_add, ← pow_add]
      _ ≤ 2 ^ (2 ^ (2 * M + 1)) := by
          apply Nat.pow_le_pow_right (by omega)
          have h2M_pow : 2 * M ≤ 2 ^ (2 * M) := Nat.lt_two_pow_self.le
          have hsum_le : 9 + M + q ≤ 2 * M := by omega
          rw [pow_succ, mul_two]
          exact Nat.add_le_add (hsum_le.trans h2M_pow) le_rfl
  have h2M_lt : 2 * M + 1 < d * 2 ^ (20 * q * p ^ 2) := by
    have hmul : 2 ^ (20 * q * p ^ 2) = 2 ^ (10 * q * p ^ 2) * 2 ^ (10 * q * p ^ 2) := by
      rw [← pow_add, show 10 * q * p ^ 2 + 10 * q * p ^ 2 = 20 * q * p ^ 2 by ring]
    have hgap : 2 * 2 ^ (10 * q * p ^ 2) + 2 ≤
        2 ^ (10 * q * p ^ 2) * 2 ^ (10 * q * p ^ 2) :=
      calc 2 * 2 ^ (10 * q * p ^ 2) + 2
          ≤ 4 * 2 ^ (10 * q * p ^ 2) := by omega
        _ ≤ 2 ^ (10 * q * p ^ 2) * 2 ^ (10 * q * p ^ 2) :=
            Nat.mul_le_mul_right _ (by omega)
    calc 2 * M + 1
        = 2 * d * 2 ^ (10 * q * p ^ 2) + 1 := by dsimp [M]; ring
      _ < 2 * d * 2 ^ (10 * q * p ^ 2) + 2 * d := by omega
      _ = d * (2 * 2 ^ (10 * q * p ^ 2) + 2) := by ring
      _ ≤ d * (2 ^ (10 * q * p ^ 2) * 2 ^ (10 * q * p ^ 2)) := Nat.mul_le_mul_left d hgap
      _ = d * 2 ^ (20 * q * p ^ 2) := by rw [← hmul]
  have hstrict : 2 ^ (2 ^ (2 * M + 1)) < 2 ^ (2 ^ (d * 2 ^ (20 * q * p ^ 2))) :=
    Nat.pow_lt_pow_right (by omega) (Nat.pow_lt_pow_right (by omega) h2M_lt)
  exact lt_of_le_of_lt (hlhs_le.trans hRS_pow)
    (lt_of_lt_of_le hstrict (Nat.le_mul_of_pos_left _ (by omega)))

/-! ### Bag deduplication -/

/-- Greedily removing consecutive duplicate/subset bags turns any ranked path decomposition of a
finite graph satisfying the higher-rank co-occurrence bound into a normalized ranked path
decomposition with at most as many bags. -/
theorem exists_dedup_normalizedPathDecomp {W : Type*} [Finite W] {G : _root_.SimpleGraph W}
    {ℓ p : ℕ} {Y : Fin ℓ → Set W} {ρ : W → Fin p} (hR : IsRankedPathDecomp G Y ρ)
    (hhi : ∀ (v : W) (j : Fin p), ρ v < j →
      {u : W | ρ u = j ∧ ∃ b : Fin ℓ, v ∈ Y b ∧ u ∈ Y b}.ncard ≤ 2) :
    ∃ (ℓ' : ℕ) (X' : Fin ℓ' → Set W), ℓ' ≤ ℓ ∧ IsNormalizedPathDecomp G X' ρ := by
  classical
  induction ℓ with
  | zero => exact absurd hR.isPathDecomp.one_le (by omega)
  | succ m ih =>
    by_cases hbad : ∃ (b : Fin (m + 1)) (hb : 0 < b.val), Y b ⊆ Y ⟨b.val - 1, by omega⟩
    · have ⟨b, hb, hsub⟩ := hbad
      let idx (c : Fin m) : Fin (m + 1) :=
        if c.val < b.val then ⟨c.val, by omega⟩ else ⟨c.val + 1, by omega⟩
      have hidx_mono : Monotone idx := fun c₁ c₂ hc ↦ by
        have : c₁.val ≤ c₂.val := hc
        simp only [idx, Fin.le_def]; split_ifs <;> (dsimp; omega)
      have hcov : ∀ a : Fin (m + 1), ∃ c : Fin m, Y a ⊆ Y (idx c) := fun a ↦ by
        by_cases h1 : a.val < b.val
        · refine ⟨⟨a.val, by omega⟩, ?_⟩
          have heq : idx ⟨a.val, by omega⟩ = a := by ext; simp [idx, h1]
          rw [heq]
        by_cases h2 : a.val = b.val
        · refine ⟨⟨b.val - 1, by omega⟩, ?_⟩
          have hlt : b.val - 1 < b.val := by omega
          have heq : idx ⟨b.val - 1, by omega⟩ = ⟨b.val - 1, by omega⟩ := by ext; simp [idx, hlt]
          have hab : a = b := Fin.ext h2
          subst hab; rw [heq]; exact hsub
        · refine ⟨⟨a.val - 1, by omega⟩, ?_⟩
          have hge : ¬ (a.val - 1 < b.val) := by omega
          have heq : idx ⟨a.val - 1, by omega⟩ = a := by ext; simp [idx, hge]; omega
          rw [heq]
      have hR' : IsRankedPathDecomp G (fun c ↦ Y (idx c)) ρ := by
        refine ⟨⟨by omega, ?_, ?_, ?_⟩, fun c ↦ hR.bag_injOn (idx c)⟩
        · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
          have ⟨a, hva⟩ := hR.isPathDecomp.exists_mem_of_vertex v
          have ⟨c, hc⟩ := hcov a
          exact ⟨c, hc hva⟩
        · intro u v hadj
          have ⟨a, hua, hva⟩ := hR.isPathDecomp.exists_bag_of_adj hadj
          have ⟨c, hc⟩ := hcov a
          exact ⟨c, hc hua, hc hva⟩
        · intro c₁ c₂ c₃ h12 h23 v hv
          exact hR.isPathDecomp.inter_subset_of_le (hidx_mono h12) (hidx_mono h23) hv
      have hhi' : ∀ (v : W) (j : Fin p), ρ v < j →
          {u : W | ρ u = j ∧ ∃ c : Fin m, v ∈ Y (idx c) ∧ u ∈ Y (idx c)}.ncard ≤ 2 := by
        intro v j hvj
        have hsub_s : {u : W | ρ u = j ∧ ∃ c : Fin m, v ∈ Y (idx c) ∧ u ∈ Y (idx c)} ⊆
            {u : W | ρ u = j ∧ ∃ a : Fin (m + 1), v ∈ Y a ∧ u ∈ Y a} :=
          fun u ⟨hρ, c, hv, hu⟩ ↦ ⟨hρ, idx c, hv, hu⟩
        exact (Set.ncard_le_ncard hsub_s (Set.toFinite _)).trans (hhi v j hvj)
      obtain ⟨ℓ', X', hle, hN'⟩ := ih hR' hhi'
      exact ⟨ℓ', X', hle.trans (Nat.le_succ m), hN'⟩
    · exact ⟨m + 1, Y, le_rfl, ⟨hR, hhi, fun b hb hsub ↦ hbad ⟨b, hb, hsub⟩⟩⟩

/-! ### Rank-zero bag bound and constant-higher-rank section extraction -/

/-- Exact bag-interval lemma: every vertex `v` in a path decomposition `X` of a graph occupies an
exact contiguous interval `[a₁, a₂]` of length `bagCount X v`. -/
theorem exists_bag_interval {V : Type*} {G : _root_.SimpleGraph V} {ℓ : ℕ} {X : Fin ℓ → Set V}
    (hPD : G.IsPathDecomposition X) (v : V) :
    ∃ a₁ a₂ : ℕ, a₁ ≤ a₂ ∧ a₂ < ℓ ∧ bagCount X v = a₂ - a₁ + 1 ∧
      ∀ j : Fin ℓ, v ∈ X j ↔ a₁ ≤ j.val ∧ j.val ≤ a₂ := by
  classical
  let S : Finset (Fin ℓ) := Finset.univ.filter fun j ↦ v ∈ X j
  have ⟨j₀, hj₀⟩ := hPD.exists_mem_of_vertex v
  have hne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  let a := S.min' hne
  let b := S.max' hne
  have ha : v ∈ X a := (Finset.mem_filter.mp (S.min'_mem hne)).2
  have hb : v ∈ X b := (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hab : a ≤ b := S.min'_le b (S.max'_mem hne)
  have hiff : ∀ j : Fin ℓ, v ∈ X j ↔ a.val ≤ j.val ∧ j.val ≤ b.val := fun j ↦ by
    refine ⟨fun hj ↦ ⟨S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩),
      S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩,
      fun ⟨h1, h2⟩ ↦ hPD.inter_subset_of_le (Fin.le_def.mpr h1) (Fin.le_def.mpr h2) ⟨ha, hb⟩⟩
  have hS_eq : (S : Set (Fin ℓ)) = {j : Fin ℓ | v ∈ X j} := by
    ext j; simp [S]
  have himg : S.image Fin.val = Finset.Icc a.val b.val := by
    ext x
    simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc,
      hiff]
    exact ⟨fun ⟨j, hj, hje⟩ ↦ hje ▸ hj, fun hx ↦ ⟨⟨x, lt_of_le_of_lt hx.2 b.isLt⟩, hx, rfl⟩⟩
  have hcard : bagCount X v = b.val - a.val + 1 := by
    rw [bagCount_eq_ncard, ← hS_eq, Set.ncard_coe_finset,
      ← Finset.card_image_of_injective S Fin.val_injective, himg, Nat.card_Icc]
    have : a.val ≤ b.val := hab; omega
  exact ⟨a.val, b.val, hab, b.isLt, hcard, hiff⟩

/-- Bound on higher-rank bag-mates: in a normalized ranked path decomposition with `p` ranks, every
vertex `v` shares a bag with at most `2 * (p - 1)` vertices of strictly higher rank. -/
theorem ncard_all_higher_le {V : Type*} [Finite V] {G : _root_.SimpleGraph V} {ℓ p : ℕ}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ) (v : V) :
    {u : V | ρ v < ρ u ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b}.ncard ≤ 2 * (p - 1) := by
  classical
  let H : Finset V := (Set.toFinite
    {u : V | ρ v < ρ u ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b}).toFinset
  let R : Finset (Fin p) := Finset.univ.filter fun j ↦ ρ v < j
  have hmaps : ∀ u ∈ H, ρ u ∈ R := fun u hu ↦ by
    simp only [H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, R, Finset.mem_filter,
      Finset.mem_univ, true_and] at hu ⊢
    exact hu.1
  have hfiber : ∀ j ∈ R, (H.filter fun u ↦ ρ u = j).card ≤ 2 := fun j hj ↦ by
    have hjlt : ρ v < j := (Finset.mem_filter.mp hj).2
    have hset : ((H.filter fun u ↦ ρ u = j) : Set V) =
        {u : V | ρ u = j ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b} := by
      ext u
      simp only [Finset.mem_coe, Finset.mem_filter, H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨fun ⟨⟨_, hb⟩, hρ⟩ ↦ ⟨hρ, hb⟩, fun ⟨hρ, hb⟩ ↦ ⟨⟨hρ ▸ hjlt, hb⟩, hρ⟩⟩
    rw [← Set.ncard_coe_finset, hset]
    exact hN.ncard_higher_le v j hjlt
  have hsum : H.card ≤ R.card * 2 := by
    rw [Finset.card_eq_sum_card_image ρ H]
    calc ∑ j ∈ H.image ρ, (H.filter fun u ↦ ρ u = j).card
        ≤ ∑ j ∈ R, (H.filter fun u ↦ ρ u = j).card :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr hmaps)
      _ ≤ ∑ _j ∈ R, 2 := Finset.sum_le_sum hfiber
      _ = R.card * 2 := by simp
  have hRcard : R.card ≤ p - 1 := by
    have hnot : ρ v ∉ R := by simp [R]
    have hsub : R ⊆ Finset.univ.erase (ρ v) := fun j hj ↦
      Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hj), Finset.mem_univ j⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at this
    exact this
  have hH_ncard : {u : V | ρ v < ρ u ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b}.ncard = H.card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [H]
  rw [hH_ncard]; nlinarith

/-- Base-case rank bound (`fopathwidth.tex:1512–1518`): in any normalized ranked path decomposition
with `p` ranks, every vertex of lowest rank `(ρ v).val = 0` appears in at most `2 * p - 1 ≤ 3 * p`
bags. -/
theorem bagCount_rank_zero_le_three_mul {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ)
    {v : V} (hv : (ρ v).val = 0) : bagCount X v ≤ 3 * p := by
  classical
  have hp_pos : 1 ≤ p := by have := (ρ v).isLt; omega
  obtain ⟨a₁, a₂, ha12, ha2lt, hbc, hiff⟩ := exists_bag_interval hN.isRanked.isPathDecomp v
  let B : Finset ℕ := Finset.Ioc a₁ a₂
  have hchoose : ∀ (b : ℕ) (hb : b ∈ B), ∃ u : V,
      u ∈ X ⟨b, lt_of_le_of_lt (Finset.mem_Ioc.mp hb).2 ha2lt⟩ ∧
      u ∉ X ⟨b - 1, lt_of_le_of_lt ((Nat.sub_le b 1).trans (Finset.mem_Ioc.mp hb).2) ha2lt⟩ :=
    fun b hb ↦ by
      have hb1 := Finset.mem_Ioc.mp hb
      have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le a₁) hb1.1
      exact Set.not_subset.mp (hN.not_subset_prev ⟨b, lt_of_le_of_lt hb1.2 ha2lt⟩ hb_pos)
  let pick (b : ℕ) : V :=
    if hb : b ∈ B then (hchoose b hb).choose else v
  let H : Set V := {u : V | ρ v < ρ u ∧ ∃ c : Fin ℓ, v ∈ X c ∧ u ∈ X c}
  have hpick_mem : ∀ b ∈ B, pick b ∈ H := fun b hb ↦ by
    have hspec := (hchoose b hb).choose_spec
    have ⟨h1, h2⟩ := Finset.mem_Ioc.mp hb
    have hvb : v ∈ X ⟨b, by omega⟩ := (hiff ⟨b, by omega⟩).mpr ⟨h1.le, h2⟩
    have hvb1 : v ∈ X ⟨b - 1, by omega⟩ :=
      (hiff ⟨b - 1, by omega⟩).mpr ⟨by dsimp; omega, by dsimp; omega⟩
    have hne : (hchoose b hb).choose ≠ v := fun heq ↦ hspec.2 (heq ▸ hvb1)
    have hρne : ρ (hchoose b hb).choose ≠ ρ v := fun heq ↦
      hne (hN.isRanked.bag_injOn ⟨b, by omega⟩ hspec.1 hvb heq)
    have hρgt : ρ v < ρ (hchoose b hb).choose := Fin.lt_def.mpr (by
      have : (ρ (hchoose b hb).choose).val ≠ (ρ v).val := fun h ↦ hρne (Fin.ext h)
      omega)
    simp only [pick, hb, ↓reduceDIte]
    exact ⟨hρgt, ⟨b, by omega⟩, hvb, hspec.1⟩
  have hpick_inj : Set.InjOn pick (B : Set ℕ) := by
    have hlt_ne : ∀ b₁ b₂, (hb₁ : b₁ ∈ B) → (hb₂ : b₂ ∈ B) → b₁ < b₂ → pick b₁ ≠ pick b₂ := by
      intro b₁ b₂ hb₁ hb₂ hlt heq
      have hs₁ := (hchoose b₁ hb₁).choose_spec
      have hs₂ := (hchoose b₂ hb₂).choose_spec
      simp only [pick, hb₁, hb₂, ↓reduceDIte] at heq
      have h2 := (Finset.mem_Ioc.mp hb₂).2
      have hmem : (hchoose b₂ hb₂).choose ∈ X ⟨b₂ - 1, by omega⟩ :=
        hN.isRanked.isPathDecomp.inter_subset_of_le
          (i := ⟨b₁, by omega⟩) (j := ⟨b₂ - 1, by omega⟩) (l := ⟨b₂, by omega⟩)
          (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega))
          ⟨heq ▸ hs₁.1, hs₂.1⟩
      exact hs₂.2 hmem
    intro b₁ hb₁ b₂ hb₂ heq
    rcases lt_trichotomy b₁ b₂ with h | rfl | h
    · exact absurd heq (hlt_ne b₁ b₂ hb₁ hb₂ h)
    · rfl
    · exact absurd heq.symm (hlt_ne b₂ b₁ hb₂ hb₁ h)
  have hB_le : B.card ≤ H.ncard := by
    rw [← Finset.card_image_of_injOn hpick_inj, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard
      (fun _ hx ↦ by
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact hpick_mem b hb) (Set.toFinite H)
  have hH_le : H.ncard ≤ 2 * (p - 1) := ncard_all_higher_le hN v
  have hB_card : B.card = a₂ - a₁ := Nat.card_Ioc a₁ a₂
  omega

/-- Finite interval-splitting pigeonhole lemma: removing `S ⊆ Ico a₁ a₂` cuts `[a₁, a₂]` (`a₁ ≤ a₂`)
into `S.card + 1` contiguous subintervals, at least one of which `[a₃, a₄] ⊆ [a₁, a₂]` has no cut
in `Ico a₃ a₄` and satisfies `(S.card + 1) * (a₄ - a₃ + 1) ≥ a₂ - a₁ + 1`. -/
theorem exists_uncut_subinterval {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (S : Finset ℕ)
    (hS : S ⊆ Finset.Ico a₁ a₂) :
    ∃ a₃ a₄ : ℕ, a₁ ≤ a₃ ∧ a₃ ≤ a₄ ∧ a₄ ≤ a₂ ∧
      a₂ - a₁ + 1 ≤ (S.card + 1) * (a₄ - a₃ + 1) ∧
      ∀ b, a₃ ≤ b → b < a₄ → b ∉ S := by
  induction hn : S.card generalizing S a₂ with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp hn
    exact ⟨a₁, a₂, le_rfl, ha, le_rfl, by simp, fun _ _ _ ↦ by simp⟩
  | succ c ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hne
    have hm_mem : m ∈ S := S.max'_mem hne
    have ⟨hm1, hm2⟩ := Finset.mem_Ico.mp (hS hm_mem)
    let S' := S.erase m
    have hS'_card : S'.card = c := by rw [Finset.card_erase_of_mem hm_mem, hn]; simp
    have hS'_sub : S' ⊆ Finset.Ico a₁ m := fun b hb ↦ by
      have ⟨hne', hbS⟩ := Finset.mem_erase.mp hb
      have hle : b ≤ m := S.le_max' b hbS
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hS hbS)).1, lt_of_le_of_ne hle hne'⟩
    obtain ⟨a₃', a₄', h1, h2, h3, hlen', huncut'⟩ := ih hm1 S' hS'_sub hS'_card
    by_cases hcmp : a₂ - m ≤ a₄' - a₃' + 1
    · refine ⟨a₃', a₄', h1, h2, by omega, ?_, fun b hb1 hb2 hbS ↦ ?_⟩
      · have hmul : (c + 1 + 1) * (a₄' - a₃' + 1) =
            (c + 1) * (a₄' - a₃' + 1) + (a₄' - a₃' + 1) := by ring
        omega
      · exact huncut' b hb1 hb2 (Finset.mem_erase.mpr ⟨by omega, hbS⟩)
    · refine ⟨m + 1, a₂, by omega, by omega, le_rfl, ?_, fun b hb1 _ hbS ↦ ?_⟩
      · have hstep : (c + 1) * (a₄' - a₃' + 1) ≤ (c + 1) * (a₂ - (m + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul : (c + 1 + 1) * (a₂ - (m + 1) + 1) =
            (c + 1) * (a₂ - (m + 1) + 1) + (a₂ - (m + 1) + 1) := by ring
        omega
      · have := S.le_max' b hbS; omega

/-- Constant-higher-rank section extraction (`fopathwidth.tex:1520–1530`): if `v` appears in all
bags of `[a₁, a₂]` (`a₁ ≤ a₂ < ℓ`), there exists `[a₃, a₄] ⊆ [a₁, a₂]` with
`a₂ - a₁ + 1 ≤ (4 * (p - 1) + 1) * (a₄ - a₃ + 1)` on which every vertex of rank `≥ ρ v` has
constant membership (present in every bag of `[a₃, a₄]` or in none of them). -/
theorem exists_constant_higher_rank_section {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {ℓ p : ℕ} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hN : IsNormalizedPathDecomp G X ρ)
    (v : V) {a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) (ha₂ : a₂ < ℓ)
    (hv_mem : ∀ j : Fin ℓ, a₁ ≤ j.val → j.val ≤ a₂ → v ∈ X j) :
    ∃ (a₃ a₄ : ℕ) (ha₃_lt : a₃ < ℓ), a₁ ≤ a₃ ∧ a₃ ≤ a₄ ∧ a₄ ≤ a₂ ∧
      a₂ - a₁ + 1 ≤ (4 * (p - 1) + 1) * (a₄ - a₃ + 1) ∧
      ∀ (j : Fin ℓ), a₃ ≤ j.val → j.val ≤ a₄ →
        ∀ u : V, ρ v ≤ ρ u → (u ∈ X j ↔ u ∈ X ⟨a₃, ha₃_lt⟩) := by
  classical
  have hPD := hN.isRanked.isPathDecomp
  let H : Finset V := (Set.toFinite
    {u : V | ρ v < ρ u ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b}).toFinset
  let leaveSet (u : V) : Finset ℕ :=
    (Finset.Ico a₁ a₂).filter fun b ↦
      ∃ hb : b + 1 < ℓ, u ∈ X ⟨b, Nat.lt_of_succ_lt hb⟩ ∧ u ∉ X ⟨b + 1, hb⟩
  let enterSet (u : V) : Finset ℕ :=
    (Finset.Ico a₁ a₂).filter fun b ↦
      ∃ hb : b + 1 < ℓ, u ∉ X ⟨b, Nat.lt_of_succ_lt hb⟩ ∧ u ∈ X ⟨b + 1, hb⟩
  have hleave_le (u : V) : (leaveSet u).card ≤ 1 := Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ by
    have hlt_f : ∀ x y, x ∈ leaveSet u → y ∈ leaveSet u → ¬ x < y := fun x y hx hy hxy ↦ by
      obtain ⟨_, hbx, h1, hn1⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hby, h2, _⟩ := Finset.mem_filter.mp hy
      exact hn1 (hPD.inter_subset_of_le
        (i := ⟨x, Nat.lt_of_succ_lt hbx⟩) (j := ⟨x + 1, hbx⟩) (l := ⟨y, Nat.lt_of_succ_lt hby⟩)
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega)) ⟨h1, h2⟩)
    rcases lt_trichotomy b₁ b₂ with h | rfl | h
    · exact absurd h (hlt_f b₁ b₂ hb₁ hb₂)
    · rfl
    · exact absurd h (hlt_f b₂ b₁ hb₂ hb₁)
  have henter_le (u : V) : (enterSet u).card ≤ 1 := Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ by
    have hlt_f : ∀ x y, x ∈ enterSet u → y ∈ enterSet u → ¬ x < y := fun x y hx hy hxy ↦ by
      obtain ⟨_, hbx, _, h1⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, hby, hn2, h2⟩ := Finset.mem_filter.mp hy
      exact hn2 (hPD.inter_subset_of_le
        (i := ⟨x + 1, hbx⟩) (j := ⟨y, Nat.lt_of_succ_lt hby⟩) (l := ⟨y + 1, hby⟩)
        (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega)) ⟨h1, h2⟩)
    rcases lt_trichotomy b₁ b₂ with h | rfl | h
    · exact absurd h (hlt_f b₁ b₂ hb₁ hb₂)
    · rfl
    · exact absurd h (hlt_f b₂ b₁ hb₂ hb₁)
  let S : Finset ℕ := H.biUnion fun u ↦ leaveSet u ∪ enterSet u
  have hS_sub : S ⊆ Finset.Ico a₁ a₂ := fun b hb ↦ by
    obtain ⟨u, _, hbu⟩ := Finset.mem_biUnion.mp hb
    rcases Finset.mem_union.mp hbu with h | h <;> exact (Finset.mem_filter.mp h).1
  have hS_card : S.card ≤ 4 * (p - 1) := by
    have hH_card : H.card ≤ 2 * (p - 1) := by
      have heq : {u : V | ρ v < ρ u ∧ ∃ b : Fin ℓ, v ∈ X b ∧ u ∈ X b}.ncard = H.card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [H]
      rw [← heq]; exact ncard_all_higher_le hN v
    calc S.card
        ≤ ∑ u ∈ H, (leaveSet u ∪ enterSet u).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ H, 2 := Finset.sum_le_sum fun u _ ↦
          (Finset.card_union_le _ _).trans (Nat.add_le_add (hleave_le u) (henter_le u))
      _ = H.card * 2 := by simp
      _ ≤ 4 * (p - 1) := by omega
  obtain ⟨a₃, a₄, h1, h2, h3, hlen, huncut⟩ := exists_uncut_subinterval ha S hS_sub
  have ha₃_lt : a₃ < ℓ := by omega
  refine ⟨a₃, a₄, ha₃_lt, h1, h2, h3, hlen.trans (Nat.mul_le_mul_right _ (by omega)),
    fun j hj1 hj2 u hρu ↦ ?_⟩
  rcases eq_or_lt_of_le hρu with hρeq | hρlt
  · have hvj : v ∈ X j := hv_mem j (by omega) (by omega)
    have hva3 : v ∈ X ⟨a₃, ha₃_lt⟩ := hv_mem ⟨a₃, ha₃_lt⟩ h1 (by dsimp; omega)
    exact ⟨fun huj ↦ (hN.isRanked.bag_injOn j huj hvj hρeq.symm).symm ▸ hva3,
      fun hua ↦ (hN.isRanked.bag_injOn ⟨a₃, ha₃_lt⟩ hua hva3 hρeq.symm).symm ▸ hvj⟩
  · have hstep : ∀ (d : ℕ) (hd : a₃ + d ≤ a₄),
        u ∈ X ⟨a₃ + d, lt_of_le_of_lt (hd.trans h3) ha₂⟩ ↔ u ∈ X ⟨a₃, ha₃_lt⟩ := by
      intro d; induction d with
      | zero => intro _; simp
      | succ d ihd =>
        intro hd
        refine ⟨fun hsucc ↦ (ihd (by omega)).mp ?_, fun ha3 ↦ ?_⟩
        · by_contra hnot
          have huH : u ∈ H := by
            simp only [H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨hρlt, ⟨a₃ + (d + 1), by omega⟩,
              hv_mem ⟨a₃ + (d + 1), by omega⟩ (by dsimp; omega) (by dsimp; omega), hsucc⟩
          exact huncut (a₃ + d) (by omega) (by omega)
            (Finset.mem_biUnion.mpr ⟨u, huH, Finset.mem_union_right _ <|
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                by omega, hnot, hsucc⟩⟩)
        · have hcur := (ihd (by omega)).mpr ha3
          by_contra hnot
          have huH : u ∈ H := by
            simp only [H, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
            exact ⟨hρlt, ⟨a₃ + d, by omega⟩,
              hv_mem ⟨a₃ + d, by omega⟩ (by dsimp; omega) (by dsimp; omega), hcur⟩
          exact huncut (a₃ + d) (by omega) (by omega)
            (Finset.mem_biUnion.mpr ⟨u, huH, Finset.mem_union_left _ <|
              Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
                by omega, hcur, hnot⟩⟩)
    have hd : a₃ + (j.val - a₃) ≤ a₄ := by omega
    have hjeq : j = ⟨a₃ + (j.val - a₃), lt_of_le_of_lt (hd.trans h3) ha₂⟩ := by ext; dsimp; omega
    rw [hjeq]
    exact hstep (j.val - a₃) hd

/-! ### Spliced path-decomposition contraction (`fopathwidth.tex:1572–1606`) -/

/-- Splicing a normalized ranked path decomposition across a block-isomorphic pair `(p₀, q₀)`
inside a constant-higher-rank section `[a₃, a₄]` deletes the nonempty ring
`C₀ = rewireRingSet T X p₀ q₀`, shifts bags `q₀ + 1, ..., ℓ - 1` onto `p₀ + 1, ..., ℓ - 1 - δ`
(identifying `X q₀ \ T` with `X p₀ \ T` via the canonical inverse block map), and preserves every
invariant of `IsNormalizedPathDecomp` while keeping the suffix `[q₀ + L + Δ, ℓ - 1]` verbatim. -/
theorem isNormalizedPathDecomp_splice {V : Type*} [Finite V] {G : _root_.SimpleGraph V}
    {k ℓ p : ℕ} {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p}
    (hN : IsNormalizedPathDecomp G X ρ)
    {i₀ : Fin p} {a₃ a₄ Δ L p₀ q₀ : ℕ} (ha₄ : a₄ < ℓ)
    (hT_sec : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ →
      ∀ u : V, u ∈ terminalSet T ↔ u ∈ X j ∧ i₀ ≤ ρ u)
    (hΔ : ∀ w ∈ nonterminalSet T, (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) →
      bagCount X w ≤ Δ)
    (hΔ_pos : 1 ≤ Δ) (hΔL : Δ ≤ L)
    (hp₀_lo : a₃ + L ≤ p₀) (hgap : p₀ + 6 * L < q₀) (hq₀_hi : q₀ + L ≤ a₄)
    (hiso : IsBlockIsomorphic G T X ρ (p₀ - L) (p₀ + L) (q₀ - L) (q₀ + L)) :
    let fp₀ : Fin ℓ := ⟨p₀, by omega⟩
    let fq₀ : Fin ℓ := ⟨q₀, by omega⟩
    let U : Set V := (rewireRingSet T X fp₀ fq₀)ᶜ
    let G₂ : _root_.SimpleGraph U := (rewireGraph G T X ρ fp₀ fq₀).induce U
    let ρ₂ : U → Fin p := fun x ↦ ρ x.val
    let ℓ₂ : ℕ := ℓ - (q₀ - p₀)
    let X₂ : Fin ℓ₂ → Set U := fun b ↦
      if hb : b.val ≤ p₀ then {x : U | x.val ∈ X ⟨b.val, by omega⟩}
      else {x : U | ∃ w ∈ X ⟨b.val + (q₀ - p₀), by omega⟩,
        w ∈ X fq₀ \ terminalSet T ∧ canonicalBlockMap X ρ hiso.choose.symm w = x.val ∨
        w ∉ X fq₀ \ terminalSet T ∧ w = x.val}
    U.ncard < (Set.univ : Set V).ncard ∧
    IsNormalizedPathDecomp G₂ X₂ ρ₂ ∧
    (∀ (b : Fin ℓ₂), p₀ < b.val → q₀ + L ≤ b.val + (q₀ - p₀) →
      ∀ x : U, x ∈ X₂ b ↔ x.val ∈ X ⟨b.val + (q₀ - p₀), by omega⟩) ∧
    (∀ w : V, ∀ j : Fin ℓ, q₀ + L ≤ j.val → w ∈ X j → w ∈ U) := by
  intro fp₀_s fq₀_s U_s G₂_s ρ₂_s ℓ₂_s X₂_s
  classical
  have hR := hN.isRanked
  have hPD := hR.isPathDecomp
  have hp₀_lt : p₀ < ℓ := by omega
  have hq₀_lt : q₀ < ℓ := by omega
  have ha₃_lt : a₃ < ℓ := by omega
  let fp₀ : Fin ℓ := ⟨p₀, hp₀_lt⟩
  let fq₀ : Fin ℓ := ⟨q₀, hq₀_lt⟩
  let fa₃ : Fin ℓ := ⟨a₃, ha₃_lt⟩
  have hfp₀ : fp₀.val = p₀ := rfl
  have hfq₀ : fq₀.val = q₀ := rfl
  have hfa₃ : fa₃.val = a₃ := rfl
  have hpq_lt : fp₀ < fq₀ := Fin.lt_def.mpr (by omega)
  let C₀ : Set V := rewireRingSet T X fp₀ fq₀
  let U : Set V := C₀ᶜ
  let G₁ := rewireGraph G T X ρ fp₀ fq₀
  let G₂ : _root_.SimpleGraph U := G₁.induce U
  let ρ₂ : U → Fin p := fun x ↦ ρ x.val
  let δ : ℕ := q₀ - p₀
  have hδ : δ = q₀ - p₀ := rfl
  let ℓ₂ : ℕ := ℓ - δ
  have hℓ₂ : ℓ₂ = ℓ - δ := rfl
  have hsub_ℓ (b : Fin ℓ₂) : b.val + δ < ℓ := by have := b.isLt; omega
  have hlo_ℓ {n : ℕ} (hn : n ≤ p₀) : n < ℓ := by omega
  have hring_iff (w : V) :
      w ∈ C₀ ↔ w ∈ rewireMidSet T X fp₀ fq₀ ∨ w ∈ X fq₀ \ terminalSet T :=
    ⟨fun h ↦ (rewireRingSet_eq T X fp₀ fq₀).subset h,
     fun h ↦ (rewireRingSet_eq T X fp₀ fq₀).symm.subset h⟩
  have hT_sub : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ → terminalSet T ⊆ X j :=
    fun j h1 h2 u hu ↦ ((hT_sec j h1 h2 u).mp hu).1
  have hnt_rank : ∀ j : Fin ℓ, a₃ ≤ j.val → j.val ≤ a₄ →
      ∀ u ∈ X j, u ∉ terminalSet T → ρ u < i₀ := fun j h1 h2 u huj huT ↦
    lt_of_not_ge fun hge ↦ huT ((hT_sec j h1 h2 u).mpr ⟨huj, hge⟩)
  have hspan {u : V} (huT : u ∉ terminalSet T) {j j' : Fin ℓ}
      (hj : a₃ ≤ j.val ∧ j.val ≤ a₄) (huj : u ∈ X j) (huj' : u ∈ X j') :
      j.val < j'.val + Δ ∧ j'.val < j.val + Δ := by
    have hbc := hΔ u huT ⟨j, hj.1, hj.2, huj⟩
    refine ⟨?_, ?_⟩
    · rcases le_or_gt j' j with h | h
      · have := span_le_bagCount hPD h huj' huj; omega
      · have : j.val < j'.val := h; omega
    · rcases le_or_gt j j' with h | h
      · have := span_le_bagCount hPD h huj huj'; omega
      · have : j'.val < j.val := h; omega
  have hp := hiso.choose
  obtain ⟨fIso, hfIso, hfT⟩ := hiso.choose_spec
  let fStar : V → V := canonicalBlockMap X ρ hp
  let gStar : V → V := canonicalBlockMap X ρ hp.symm
  have hTfix (i : Fin k) : fStar (T i) = T i :=
    (hfIso (blockTerminals T X (p₀ - L) (p₀ + L) i)).symm.trans (congrArg Subtype.val (hfT i))
  have hf_T_iff {u : V} (hu : u ∈ blockVertexSet X (p₀ - L) (p₀ + L)) :
      fStar u ∈ terminalSet T ↔ u ∈ terminalSet T := by
    refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ (hTfix i).symm⟩⟩
    have heq : fIso ⟨u, Or.inr hu⟩ = fIso (blockTerminals T X (p₀ - L) (p₀ + L) i) :=
      Subtype.ext ((hfIso ⟨u, Or.inr hu⟩).trans (hi.symm.trans
        (congrArg Subtype.val (hfT i)).symm))
    exact ⟨i, (congrArg Subtype.val (fIso.injective heq)).symm⟩
  have hf_p₀ {u : V} (hu : u ∈ X fp₀ \ terminalSet T) :
      fStar u ∈ X fq₀ \ terminalSet T ∧ ρ (fStar u) = ρ u ∧ gStar (fStar u) = u := by
    have hu_blk : u ∈ blockVertexSet X (p₀ - L) (p₀ + L) := ⟨fp₀, by omega, by omega, hu.1⟩
    obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp (d := L) (by omega)
      (by convert hu.1 using 2; ext; simp; omega)
    have hfq : fStar u ∈ X fq₀ := by convert hm using 2; ext; simp; omega
    exact ⟨⟨hfq, fun h ↦ hu.2 ((hf_T_iff hu_blk).mp h)⟩, hρ,
      (canonicalBlockMap_symm_apply hR hp hu_blk).2⟩
  have hg_q₀ {w : V} (hw : w ∈ X fq₀ \ terminalSet T) :
      gStar w ∈ X fp₀ \ terminalSet T ∧ ρ (gStar w) = ρ w ∧ fStar (gStar w) = w := by
    have hw_blk : w ∈ blockVertexSet X (q₀ - L) (q₀ + L) := ⟨fq₀, by omega, by omega, hw.1⟩
    obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp.symm (d := L) (by omega)
      (by convert hw.1 using 2; ext; simp; omega)
    have hfp : gStar w ∈ X fp₀ := by convert hm using 2; ext; simp; omega
    obtain ⟨hg_blk, hback⟩ := canonicalBlockMap_symm_apply hR hp.symm hw_blk
    exact ⟨⟨hfp, fun h ↦ hw.2 (hback ▸ (hf_T_iff hg_blk).mpr h)⟩, hρ, hback⟩
  have hp₀_mem_U {u : V} (hu : u ∈ X fp₀ \ terminalSet T) : u ∈ U := by
    intro hC
    rcases (hring_iff u).mp hC with hM | h2
    · exact hM.2.1 (Or.inl hu.1)
    · have := (hspan hu.2 ⟨by omega, by omega⟩ hu.1 h2.1).2; omega
  have hgt_mem_U {w : V} {j : Fin ℓ} (hj : q₀ < j.val) (hwj : w ∈ X j)
      (hnot : w ∉ X fq₀ \ terminalSet T) : w ∈ U := by
    intro hC
    rcases (hring_iff w).mp hC with hM | h2
    · have := (rewireMidSet_bounds hPD hM hwj).2; omega
    · exact hnot h2
  let π (w : V) : V := if w ∈ X fq₀ \ terminalSet T then gStar w else w
  have hπ_rank (w : V) : ρ (π w) = ρ w := by
    by_cases hw : w ∈ X fq₀ \ terminalSet T
    · have h1 : π w = gStar w := ite_eq_left hw
      rw [h1, (hg_q₀ hw).2.1]
    · have h1 : π w = w := ite_eq_right hw
      rw [h1]
  let X₂ (b : Fin ℓ₂) : Set U :=
    if hb : b.val ≤ p₀ then {x : U | x.val ∈ X ⟨b.val, hlo_ℓ hb⟩}
    else {x : U | ∃ w ∈ X ⟨b.val + δ, hsub_ℓ b⟩, π w = x.val}
  -- Exact characterization of membership in `X₂ b` for `b.val > p₀`.
  have hX₂_gt {b : Fin ℓ₂} (hb : ¬ b.val ≤ p₀) (x : U) :
      x ∈ X₂ b ↔
        (x.val ∈ X fp₀ \ terminalSet T ∧ fStar x.val ∈ X ⟨b.val + δ, hsub_ℓ b⟩) ∨
        (x.val ∉ X fp₀ \ terminalSet T ∧ x.val ∈ X ⟨b.val + δ, hsub_ℓ b⟩) := by
    simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w, hwb, hπ⟩
      by_cases hw : w ∈ X fq₀ \ terminalSet T
      · rw [show π w = gStar w from ite_eq_left hw] at hπ
        obtain ⟨hgp, _, hfg⟩ := hg_q₀ hw
        exact Or.inl ⟨hπ ▸ hgp, by rw [← hπ, hfg]; exact hwb⟩
      · rw [show π w = w from ite_eq_right hw] at hπ
        subst hπ
        refine Or.inr ⟨fun hxp ↦ ?_, hwb⟩
        have := (hspan hxp.2 ⟨by omega, by omega⟩ hxp.1 hwb).2; dsimp at this; omega
    · rintro (⟨hxp, hfb⟩ | ⟨_, hxb⟩)
      · obtain ⟨hfq, _, hgf⟩ := hf_p₀ hxp
        exact ⟨fStar x.val, hfb, (ite_eq_left hfq).trans hgf⟩
      · have hnotq : x.val ∉ X fq₀ \ terminalSet T := fun hq ↦
          x.2 ((hring_iff x.val).mpr (Or.inr hq))
        exact ⟨x.val, hxb, ite_eq_right hnotq⟩
  -- 1. Strict vertex decrease: `X (p₀ + 1) \ X p₀` yields a witness in `C₀`.
  have hcard_lt : U.ncard < (Set.univ : Set V).ncard := by
    let fp₁ : Fin ℓ := ⟨p₀ + 1, by omega⟩
    have hfp₁ : fp₁.val = p₀ + 1 := rfl
    obtain ⟨w₀, hw1, hwn0⟩ := Set.not_subset.mp (hN.not_subset_prev fp₁ (by omega))
    have hwT : w₀ ∉ terminalSet T := fun hT ↦ hwn0 (hT_sub fp₀ (by omega) (by omega) hT)
    have hwC : w₀ ∈ C₀ := (hring_iff w₀).mpr <| by
      by_cases hwq : w₀ ∈ X fq₀
      · exact Or.inr ⟨hwq, hwT⟩
      · exact Or.inl ⟨hwT, fun h ↦ h.elim hwn0 hwq, fp₁,
          Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), hw1⟩
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun hall ↦
      (Set.eq_univ_iff_forall.mp hall w₀) hwC) (Set.toFinite _)
  -- 2. Path decomposition properties of `X₂` for `G₂`.
  have hPD₂ : G₂.IsPathDecomposition X₂ := by
    have hp₀_lt2 : p₀ < ℓ₂ := by omega
    let bp₀ : Fin ℓ₂ := ⟨p₀, hp₀_lt2⟩
    have hbp₀ : bp₀.val = p₀ := rfl
    refine ⟨by omega, ?_, ?_, ?_⟩
    · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have ⟨j, hxj⟩ := hPD.exists_mem_of_vertex x.val
      by_cases hj1 : j.val ≤ p₀
      · exact ⟨⟨j.val, by omega⟩, by simp [X₂, hj1, hxj]⟩
      by_cases hj2 : j.val ≤ q₀
      · refine ⟨bp₀, ?_⟩
        simp only [X₂, hbp₀, le_rfl, ↓reduceDIte, Set.mem_ofPred_eq]
        by_cases hxT : x.val ∈ terminalSet T
        · exact hT_sub fp₀ (by omega) (by omega) hxT
        by_cases hxp : x.val ∈ X fp₀
        · exact hxp
        by_cases hxq : x.val ∈ X fq₀
        · exact absurd ((hring_iff x.val).mpr (Or.inr ⟨hxq, hxT⟩)) x.2
        · exact absurd ((hring_iff x.val).mpr (Or.inl ⟨hxT, fun h ↦ h.elim hxp hxq, j,
            Fin.lt_def.mpr (by omega),
            Fin.lt_def.mpr (lt_of_le_of_ne hj2 fun he ↦ hxq ((Fin.ext he : j = fq₀) ▸ hxj)),
            hxj⟩)) x.2
      · let bj : Fin ℓ₂ := ⟨j.val - δ, by omega⟩
        have hbj : bj.val = j.val - δ := rfl
        have hnotq : ¬ bj.val ≤ p₀ := by omega
        refine ⟨bj, (hX₂_gt hnotq x).mpr (Or.inr ⟨fun hxp ↦ ?_, ?_⟩)⟩
        · have := (hspan hxp.2 ⟨by omega, by omega⟩ hxp.1 hxj).2; omega
        · convert hxj using 2; ext; dsimp; omega
    · intro x y hadj
      change G₁.Adj x.val y.val at hadj
      have hnotMid (z : U) : z.val ∉ rewireMidSet T X fp₀ fq₀ := fun hm ↦
        z.2 ((hring_iff z.val).mpr (Or.inl hm))
      have hnotQ (z : U) : z.val ∉ X fq₀ \ terminalSet T := fun hq ↦
        z.2 ((hring_iff z.val).mpr (Or.inr hq))
      rcases hadj.2 with ⟨hGxy, _⟩ | ha1 | ha2
      · have ⟨c, hxc, hyc⟩ := hPD.exists_bag_of_adj hGxy
        by_cases hc1 : c.val ≤ p₀
        · exact ⟨⟨c.val, by omega⟩, by simp [X₂, hc1, hxc], by simp [X₂, hc1, hyc]⟩
        by_cases hc2 : c.val ≤ q₀
        · have hin_p₀ (z : U) (hzc : z.val ∈ X c) : z.val ∈ X fp₀ := by
            by_cases hzT : z.val ∈ terminalSet T
            · exact hT_sub fp₀ (by omega) (by omega) hzT
            by_cases hzp : z.val ∈ X fp₀
            · exact hzp
            by_cases hzq : z.val ∈ X fq₀
            · exact absurd ⟨hzq, hzT⟩ (hnotQ z)
            · exact absurd ⟨hzT, fun h ↦ h.elim hzp hzq, c, Fin.lt_def.mpr (by omega),
                Fin.lt_def.mpr (lt_of_le_of_ne hc2 fun he ↦ hzq ((Fin.ext he : c = fq₀) ▸ hzc)),
                hzc⟩ (hnotMid z)
          exact ⟨bp₀, by simpa [X₂, hbp₀] using hin_p₀ x hxc,
            by simpa [X₂, hbp₀] using hin_p₀ y hyc⟩
        · let bc : Fin ℓ₂ := ⟨c.val - δ, by omega⟩
          have hbc : bc.val = c.val - δ := rfl
          have hgt : ¬ bc.val ≤ p₀ := by omega
          have hmem (z : U) (hzc : z.val ∈ X c) : z ∈ X₂ bc :=
            (hX₂_gt hgt z).mpr (Or.inr ⟨fun hzp ↦ by
              have := (hspan hzp.2 ⟨by omega, by omega⟩ hzp.1 hzc).2; omega,
              by convert hzc using 2; ext; dsimp; omega⟩)
          exact ⟨bc, hmem x hxc, hmem y hyc⟩
      · rcases ha1 with ⟨hm, _⟩ | ⟨hxR, hyp, w, hwq, hρw, hxw⟩
        · exact absurd hm (hnotMid x)
        · have ⟨c, hxc, hwc⟩ := hPD.exists_bag_of_adj hxw
          have hc_gt : q₀ < c.val := lt_of_not_ge fun hle ↦
            rewireRightSet_notMem_le hPD (Fin.le_def.mpr hle) hxR hxc
          obtain ⟨hgp, hgρ, hfg⟩ := hg_q₀ hwq
          have hyeq : y.val = gStar w := hR.bag_injOn fp₀ hyp hgp.1 (hρw.symm.trans hgρ.symm)
          let bc : Fin ℓ₂ := ⟨c.val - δ, by omega⟩
          have hbc : bc.val = c.val - δ := rfl
          have hgt : ¬ bc.val ≤ p₀ := by omega
          refine ⟨bc, (hX₂_gt hgt x).mpr (Or.inr ⟨fun hxp ↦ ?_, ?_⟩),
            (hX₂_gt hgt y).mpr (Or.inl ⟨hyeq ▸ hgp, ?_⟩)⟩
          · exact rewireRightSet_notMem_le hPD hpq_lt.le hxR hxp.1
          · convert hxc using 2; ext; dsimp; omega
          · rw [hyeq, hfg]; convert hwc using 2; ext; dsimp; omega
      · rcases ha2 with ⟨hm, _⟩ | ⟨hyR, hxp, w, hwq, hρw, hyw⟩
        · exact absurd hm (hnotMid y)
        · have ⟨c, hyc, hwc⟩ := hPD.exists_bag_of_adj hyw
          have hc_gt : q₀ < c.val := lt_of_not_ge fun hle ↦
            rewireRightSet_notMem_le hPD (Fin.le_def.mpr hle) hyR hyc
          obtain ⟨hgp, hgρ, hfg⟩ := hg_q₀ hwq
          have hxeq : x.val = gStar w := hR.bag_injOn fp₀ hxp hgp.1 (hρw.symm.trans hgρ.symm)
          let bc : Fin ℓ₂ := ⟨c.val - δ, by omega⟩
          have hbc : bc.val = c.val - δ := rfl
          have hgt : ¬ bc.val ≤ p₀ := by omega
          refine ⟨bc, (hX₂_gt hgt x).mpr (Or.inl ⟨hxeq ▸ hgp, ?_⟩),
            (hX₂_gt hgt y).mpr (Or.inr ⟨fun hyp ↦ ?_, ?_⟩)⟩
          · rw [hxeq, hfg]; convert hwc using 2; ext; dsimp; omega
          · exact rewireRightSet_notMem_le hPD hpq_lt.le hyR hyp.1
          · convert hyc using 2; ext; dsimp; omega
    · intro b₁ b₂ b₃ h12 h23 x ⟨hx1, hx3⟩
      have hb12 : b₁.val ≤ b₂.val := h12
      have hb23 : b₂.val ≤ b₃.val := h23
      have hb3_lt := b₃.isLt
      by_cases hxp : x.val ∈ X fp₀ \ terminalSet T
      · have hfq := (hf_p₀ hxp).1
        by_cases hc2 : b₂.val ≤ p₀
        · have hc1 : b₁.val ≤ p₀ := by omega
          simp only [X₂, hc1, hc2, ↓reduceDIte, Set.mem_ofPred_eq] at hx1 ⊢
          by_cases hc3 : b₃.val ≤ p₀
          · simp only [X₂, hc3, ↓reduceDIte, Set.mem_ofPred_eq] at hx3
            exact hPD.inter_subset_of_le (Fin.le_def.mpr hb12) (Fin.le_def.mpr hb23) ⟨hx1, hx3⟩
          · exact hPD.inter_subset_of_le (Fin.le_def.mpr hb12) (Fin.le_def.mpr hc2) ⟨hx1, hxp.1⟩
        · have hc3 : ¬ b₃.val ≤ p₀ := by omega
          have hfb3 : fStar x.val ∈ X ⟨b₃.val + δ, hsub_ℓ b₃⟩ :=
            (((hX₂_gt hc3 x).mp hx3).resolve_right fun h ↦ h.1 hxp).2
          refine (hX₂_gt hc2 x).mpr (Or.inl ⟨hxp, ?_⟩)
          by_cases hc1 : b₁.val ≤ p₀
          · exact hPD.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
              (Fin.le_def.mpr (by dsimp; omega)) ⟨hfq.1, hfb3⟩
          · have hfb1 := (((hX₂_gt hc1 x).mp hx1).resolve_right fun h ↦ h.1 hxp).2
            exact hPD.inter_subset_of_le (Fin.le_def.mpr (by dsimp; omega))
              (Fin.le_def.mpr (by dsimp; omega)) ⟨hfb1, hfb3⟩
      · let orig (b : Fin ℓ₂) : Fin ℓ :=
          if hb : b.val ≤ p₀ then ⟨b.val, hlo_ℓ hb⟩ else ⟨b.val + δ, hsub_ℓ b⟩
        have hmem_orig (b : Fin ℓ₂) : x ∈ X₂ b ↔ x.val ∈ X (orig b) := by
          by_cases hc : b.val ≤ p₀
          · simp [X₂, orig, hc]
          · simp only [hX₂_gt hc x, orig, hc, ↓reduceDIte, hxp, false_and, not_false_eq_true,
              true_and, false_or]
        have horig_mono {a c : Fin ℓ₂} (hac : a.val ≤ c.val) : orig a ≤ orig c := by
          simp only [orig, Fin.le_def]; split_ifs <;> (dsimp; omega)
        rw [hmem_orig] at hx1 hx3 ⊢
        exact hPD.inter_subset_of_le (horig_mono hb12) (horig_mono hb23) ⟨hx1, hx3⟩
  -- 3. Rank injectivity on every spliced bag.
  have hR₂ : IsRankedPathDecomp G₂ X₂ ρ₂ := by
    refine ⟨hPD₂, fun b x hx y hy hρeq ↦ Subtype.ext ?_⟩
    by_cases hb : b.val ≤ p₀
    · simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hx hy
      exact hR.bag_injOn ⟨b.val, hlo_ℓ hb⟩ hx hy hρeq
    · simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hx hy
      have ⟨wx, hwx, hπx⟩ := hx
      have ⟨wy, hwy, hπy⟩ := hy
      have : ρ wx = ρ wy := by rw [← hπ_rank wx, ← hπ_rank wy, hπx, hπy]; exact hρeq
      rw [← hπx, ← hπy, hR.bag_injOn ⟨b.val + δ, hsub_ℓ b⟩ hwx hwy this]
  -- 4. Higher-rank co-occurrence bound `≤ 2` (`fopathwidth.tex:1596–1604`).
  have hhi₂ : ∀ (x : U) (j : Fin p), ρ₂ x < j →
      {y : U | ρ₂ y = j ∧ ∃ b : Fin ℓ₂, x ∈ X₂ b ∧ y ∈ X₂ b}.ncard ≤ 2 := by
    intro x j hxj
    let S₂ : Set U := {y : U | ρ₂ y = j ∧ ∃ b : Fin ℓ₂, x ∈ X₂ b ∧ y ∈ X₂ b}
    let S₀ (z : V) : Set V := {w : V | ρ w = j ∧ ∃ c : Fin ℓ, z ∈ X c ∧ w ∈ X c}
    by_cases hxp : x.val ∈ X fp₀ \ terminalSet T
    · by_cases hji : i₀ ≤ j
      · have hsub1 : S₂.ncard ≤ 1 := by
          refine (Set.ncard_le_one_iff (Set.toFinite S₂)).mpr fun {y₁ y₂} hy₁ hy₂ ↦ Subtype.ext ?_
          have hin_a3 {y : U} (hy : y ∈ S₂) : y.val ∈ X fa₃ := by
            have ⟨hρy, b, hxb, hyb⟩ := hy
            by_cases hb : b.val ≤ p₀
            · simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hxb hyb
              have hb_lo := (hspan hxp.2 ⟨by omega, by omega⟩ hxp.1 hxb).1
              dsimp at hb_lo
              have hyT : y.val ∈ terminalSet T :=
                (hT_sec ⟨b.val, hlo_ℓ hb⟩ (by dsimp; omega) (by dsimp; omega) y.val).mpr
                  ⟨hyb, show i₀ ≤ ρ y.val by change ρ y.val = j at hρy; rwa [hρy]⟩
              exact hT_sub fa₃ (by omega) (by omega) hyT
            · have hfb := (((hX₂_gt hb x).mp hxb).resolve_right fun h ↦ h.1 hxp).2
              have hfq := (hf_p₀ hxp).1
              have hb_hi := (hspan hfq.2 ⟨by omega, by omega⟩ hfq.1 hfb).2
              dsimp at hb_hi
              rcases (hX₂_gt hb y).mp hyb with ⟨hyp, _⟩ | ⟨_, hyb'⟩
              · have := hnt_rank fp₀ (by omega) (by omega) y.val hyp.1 hyp.2
                exact absurd (hρy ▸ this) (not_lt.mpr hji)
              · have hyT : y.val ∈ terminalSet T :=
                  (hT_sec ⟨b.val + δ, hsub_ℓ b⟩ (by dsimp; omega) (by dsimp; omega) y.val).mpr
                    ⟨hyb', show i₀ ≤ ρ y.val by change ρ y.val = j at hρy; rwa [hρy]⟩
                exact hT_sub fa₃ (by omega) (by omega) hyT
          exact hR.bag_injOn fa₃ (hin_a3 hy₁) (hin_a3 hy₂) (hy₁.1.trans hy₂.1.symm)
        exact hsub1.trans (by omega)
      · have hji_lt : j < i₀ := lt_of_not_ge hji
        let back (y : U) : V :=
          if y.val ∈ blockVertexSet X (p₀ - L) (p₀ + L) then y.val else gStar y.val
        have hback_spec {y : U} (hy : y ∈ S₂) :
            back y ∈ S₀ x.val ∧
            (y.val ∈ blockVertexSet X (p₀ - L) (p₀ + L) →
              ∃ b : Fin ℓ, p₀ - L ≤ b.val ∧ b.val ≤ p₀ ∧ y.val ∈ X b) ∧
            (y.val ∉ blockVertexSet X (p₀ - L) (p₀ + L) →
              gStar y.val ∉ X fp₀ ∧ fStar (gStar y.val) = y.val ∧
              ∃ b : Fin ℓ, p₀ < b.val ∧ b.val ≤ p₀ + L ∧ gStar y.val ∈ X b) := by
          have ⟨hρy, b, hxb, hyb⟩ := hy
          by_cases hb : b.val ≤ p₀
          · simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hxb hyb
            have hb_lo := (hspan hxp.2 ⟨by omega, by omega⟩ hxp.1 hxb).1
            dsimp at hb_lo
            have hy_blk : y.val ∈ blockVertexSet X (p₀ - L) (p₀ + L) :=
              ⟨⟨b.val, hlo_ℓ hb⟩, by dsimp; omega, by dsimp; omega, hyb⟩
            exact ⟨by simp only [back, hy_blk, ↓reduceIte]
                      exact ⟨hρy, ⟨b.val, hlo_ℓ hb⟩, hxb, hyb⟩,
              fun _ ↦ ⟨⟨b.val, hlo_ℓ hb⟩, by dsimp; omega, hb, hyb⟩,
              fun h ↦ absurd hy_blk h⟩
          · have hfb := (((hX₂_gt hb x).mp hxb).resolve_right fun h ↦ h.1 hxp).2
            have hfq := (hf_p₀ hxp).1
            have hb_hi := (hspan hfq.2 ⟨by omega, by omega⟩ hfq.1 hfb).2
            dsimp at hb_hi
            rcases (hX₂_gt hb y).mp hyb with ⟨hyp, _⟩ | ⟨_, hyb'⟩
            · have hy_blk : y.val ∈ blockVertexSet X (p₀ - L) (p₀ + L) :=
                ⟨fp₀, by omega, by omega, hyp.1⟩
              exact ⟨by simp only [back, hy_blk, ↓reduceIte]; exact ⟨hρy, fp₀, hxp.1, hyp.1⟩,
                fun _ ↦ ⟨fp₀, by omega, le_rfl, hyp.1⟩,
                fun h ↦ absurd hy_blk h⟩
            · have hyT : y.val ∉ terminalSet T := fun hT ↦
                not_le.mpr (show ρ y.val < i₀ by change ρ y.val = j at hρy; rwa [hρy])
                  ((hT_sec ⟨b.val + δ, hsub_ℓ b⟩ (by dsimp; omega) (by dsimp; omega)
                    y.val).mp hT).2
              have hnot_blk : y.val ∉ blockVertexSet X (p₀ - L) (p₀ + L) :=
                fun ⟨c, _, hc2, hyc⟩ ↦ by
                  have := (hspan hyT ⟨by dsimp; omega, by dsimp; omega⟩ hyb' hyc).1
                  dsimp at this; omega
              have hy_blk2 : y.val ∈ blockVertexSet X (q₀ - L) (q₀ + L) :=
                ⟨⟨b.val + δ, hsub_ℓ b⟩, by dsimp; omega, by dsimp; omega, hyb'⟩
              let d := b.val + δ - (q₀ - L)
              have hd_eq : d = b.val + δ - (q₀ - L) := rfl
              obtain ⟨hgm, hgρ⟩ := canonicalBlockMap_mem_and_rank hR hp.symm (d := d)
                (by omega) (by convert hyb' using 2; ext; dsimp; omega)
              obtain ⟨hg_blk, hfg⟩ := canonicalBlockMap_symm_apply hR hp.symm hy_blk2
              have hbv_lt : b.val < ℓ := by omega
              have hgb : gStar y.val ∈ X ⟨b.val, hbv_lt⟩ := by
                convert hgm using 2; ext; dsimp; omega
              have hx_blk : x.val ∈ blockVertexSet X (p₀ - L) (p₀ + L) :=
                ⟨fp₀, by omega, by omega, hxp.1⟩
              have hxb' : x.val ∈ X ⟨b.val, hbv_lt⟩ := by
                have h0 := (canonicalBlockMap_mem_bag_iff hR hp hx_blk (d := d) (by omega)).mp
                  (by convert hfb using 2; ext; dsimp; omega)
                convert h0 using 2; ext; dsimp; omega
              have hgnp : gStar y.val ∉ X fp₀ := fun hgp ↦ by
                have hfq' := (canonicalBlockMap_mem_bag_iff hR hp hg_blk (d := L)
                  (by omega)).mpr (by convert hgp using 2; ext; dsimp; omega)
                have hyq : y.val ∈ X fq₀ := by
                  rw [hfg] at hfq'; convert hfq' using 2; ext; dsimp; omega
                exact y.2 ((hring_iff y.val).mpr (Or.inr ⟨hyq, hyT⟩))
              exact ⟨by simp only [back, hnot_blk, ↓reduceIte]
                        exact ⟨hgρ.trans hρy, ⟨b.val, hbv_lt⟩, hxb', hgb⟩,
                fun h ↦ absurd h hnot_blk,
                fun _ ↦ ⟨hgnp, hfg, ⟨b.val, hbv_lt⟩, by dsimp; omega, by dsimp; omega, hgb⟩⟩
        have hback_inj : Set.InjOn back S₂ := fun y₁ hy₁ y₂ hy₂ heq ↦ Subtype.ext <| by
          have hs₁ := hback_spec hy₁; have hs₂ := hback_spec hy₂
          by_cases h1 : y₁.val ∈ blockVertexSet X (p₀ - L) (p₀ + L) <;>
            by_cases h2 : y₂.val ∈ blockVertexSet X (p₀ - L) (p₀ + L)
          · simpa [back, h1, h2] using heq
          · simp only [back, h1, h2, ↓reduceIte] at heq
            have ⟨b₁, _, hb₁p, hy₁b⟩ := hs₁.2.1 h1
            have ⟨hgnp, _, b₂, hb₂p, _, hgb₂⟩ := hs₂.2.2 h2
            exact absurd (hPD.inter_subset_of_le (i := b₁) (j := fp₀) (l := b₂)
              (Fin.le_def.mpr hb₁p) (Fin.le_def.mpr hb₂p.le) ⟨heq ▸ hy₁b, hgb₂⟩) hgnp
          · simp only [back, h1, h2, ↓reduceIte] at heq
            have ⟨b₂, _, hb₂p, hy₂b⟩ := hs₂.2.1 h2
            have ⟨hgnp, _, b₁, hb₁p, _, hgb₁⟩ := hs₁.2.2 h1
            exact absurd (hPD.inter_subset_of_le (i := b₂) (j := fp₀) (l := b₁)
              (Fin.le_def.mpr hb₂p) (Fin.le_def.mpr hb₁p.le) ⟨heq.symm ▸ hy₂b, hgb₁⟩) hgnp
          · simp only [back, h1, h2, ↓reduceIte] at heq
            rw [← (hs₁.2.2 h1).2.1, ← (hs₂.2.2 h2).2.1, heq]
        have hS₂_fin := Set.toFinite S₂
        calc S₂.ncard = hS₂_fin.toFinset.card := Set.ncard_eq_toFinset_card S₂ hS₂_fin
          _ = (hS₂_fin.toFinset.image back).card :=
              (Finset.card_image_of_injOn fun a ha b hb ↦
                hback_inj (hS₂_fin.mem_toFinset.mp (Finset.mem_coe.mp ha))
                  (hS₂_fin.mem_toFinset.mp (Finset.mem_coe.mp hb))).symm
          _ = ((hS₂_fin.toFinset.image back) : Set V).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ (S₀ x.val).ncard := Set.ncard_le_ncard (fun _ hw ↦ by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
              exact (hback_spec (hS₂_fin.mem_toFinset.mp hy)).1) (Set.toFinite _)
          _ ≤ 2 := hN.ncard_higher_le x.val j hxj
    · by_cases hmeet : x.val ∉ terminalSet T ∧
          ∃ (b : Fin ℓ₂), ¬ b.val ≤ p₀ ∧ x.val ∈ X ⟨b.val + δ, hsub_ℓ b⟩ ∧
            ∃ w ∈ X ⟨b.val + δ, hsub_ℓ b⟩, w ∈ X fq₀ \ terminalSet T
      · have ⟨hxT, b₀, hb₀, hxb₀, w₀, hwb₀, hw₀q⟩ := hmeet
        have hb₀_hi := (hspan hw₀q.2 ⟨by omega, by omega⟩ hw₀q.1 hwb₀).2
        dsimp at hb₀_hi
        have hx_all_gt : ∀ c : Fin ℓ, x.val ∈ X c → q₀ < c.val := fun c hxc ↦ by
          by_contra hle
          have hxq : x.val ∈ X fq₀ := hPD.inter_subset_of_le
            (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by dsimp; omega)) ⟨hxc, hxb₀⟩
          exact x.2 ((hring_iff x.val).mpr (Or.inr ⟨hxq, hxT⟩))
        have hsub : Subtype.val '' S₂ ⊆ π '' S₀ x.val := by
          rintro _ ⟨y, ⟨hρy, b, hxb, hyb⟩, rfl⟩
          have hb : ¬ b.val ≤ p₀ := fun hle ↦ by
            simp only [X₂, hle, ↓reduceDIte, Set.mem_ofPred_eq] at hxb
            have := hx_all_gt ⟨b.val, hlo_ℓ hle⟩ hxb; dsimp at this; omega
          have hxb' := (((hX₂_gt hb x).mp hxb).resolve_left fun h ↦ hxp h.1).2
          simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hyb
          have ⟨w, hwb, hπw⟩ := hyb
          exact ⟨w, ⟨(hπ_rank w).symm.trans (hπw.symm ▸ hρy), ⟨b.val + δ, hsub_ℓ b⟩, hxb', hwb⟩,
            hπw⟩
        rw [← Set.ncard_image_of_injective S₂ Subtype.val_injective]
        exact ((Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          (Set.ncard_image_le (Set.toFinite _))).trans (hN.ncard_higher_le x.val j hxj)
      · have hsub : Subtype.val '' S₂ ⊆ S₀ x.val := by
          rintro _ ⟨y, ⟨hρy, b, hxb, hyb⟩, rfl⟩
          by_cases hb : b.val ≤ p₀
          · simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hxb hyb
            exact ⟨hρy, ⟨b.val, hlo_ℓ hb⟩, hxb, hyb⟩
          · have hxb' := (((hX₂_gt hb x).mp hxb).resolve_left fun h ↦ hxp h.1).2
            simp only [X₂, hb, ↓reduceDIte, Set.mem_ofPred_eq] at hyb
            have ⟨w, hwb, hπw⟩ := hyb
            have hwnot : w ∉ X fq₀ \ terminalSet T := fun hwq ↦ by
              by_cases hxT : x.val ∈ terminalSet T
              · have hxi : i₀ ≤ ρ x.val :=
                  ((hT_sec fp₀ (by omega) (by omega) x.val).mp hxT).2
                have hwi : ρ w < i₀ := hnt_rank fq₀ (by omega) (by omega) w hwq.1 hwq.2
                have hρw : ρ w = j := (hπ_rank w).symm.trans (hπw.symm ▸ hρy)
                exact not_lt.mpr (hxi.trans hxj.le) (hρw ▸ hwi)
              · exact hmeet ⟨hxT, b, hb, hxb', w, hwb, hwq⟩
            rw [show π w = w from ite_eq_right hwnot] at hπw
            subst hπw
            exact ⟨hρy, ⟨b.val + δ, hsub_ℓ b⟩, hxb', hwb⟩
        rw [← Set.ncard_image_of_injective S₂ Subtype.val_injective]
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hN.ncard_higher_le x.val j hxj)
  -- 5. Non-redundancy `¬ (X₂ b ⊆ X₂ (b - 1))` for all `b > 0`.
  have hnonred₂ : ∀ (b : Fin ℓ₂) (hb : 0 < b.val), ¬ (X₂ b ⊆ X₂ ⟨b.val - 1, by omega⟩) := by
    intro b hb hsub
    by_cases h1 : b.val ≤ p₀
    · let fb : Fin ℓ := ⟨b.val, hlo_ℓ h1⟩
      have hfb_v : fb.val = b.val := rfl
      obtain ⟨w, hwb, hwn⟩ := Set.not_subset.mp (hN.not_subset_prev fb hb)
      have hwU : w ∈ U := by
        intro hC
        rcases (hring_iff w).mp hC with hM | h2
        · have := (rewireMidSet_bounds hPD hM hwb).1; omega
        · have := (hspan h2.2 ⟨by omega, by omega⟩ h2.1 hwb).1; omega
      have hmem : (⟨w, hwU⟩ : U) ∈ X₂ b := by simpa [X₂, h1] using hwb
      have hmem' := hsub hmem
      have h1' : b.val - 1 ≤ p₀ := by omega
      simp only [X₂, h1', ↓reduceDIte, Set.mem_ofPred_eq] at hmem'
      exact hwn hmem'
    · let fbδ : Fin ℓ := ⟨b.val + δ, hsub_ℓ b⟩
      have hfbδ : fbδ.val = b.val + δ := rfl
      obtain ⟨w, hwb, hwn⟩ := Set.not_subset.mp (hN.not_subset_prev fbδ (by omega))
      have hwnq : w ∉ X fq₀ := fun hq ↦ by
        by_cases heq : b.val = p₀ + 1
        · exact hwn (by convert hq using 2; ext; dsimp; omega)
        · exact hwn (hPD.inter_subset_of_le (i := fq₀) (j := ⟨fbδ.val - 1, by omega⟩) (l := fbδ)
            (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr (by dsimp; omega)) ⟨hq, hwb⟩)
      have hwU : w ∈ U := hgt_mem_U (by omega) hwb (fun h ↦ hwnq h.1)
      have hwnp : w ∉ X fp₀ := fun hp' ↦ hwnq
        (hPD.inter_subset_of_le (i := fp₀) (j := fq₀) (l := fbδ)
          (Fin.le_def.mpr (by omega)) (Fin.le_def.mpr (by omega)) ⟨hp', hwb⟩)
      have hmem : (⟨w, hwU⟩ : U) ∈ X₂ b :=
        (hX₂_gt h1 ⟨w, hwU⟩).mpr (Or.inr ⟨fun h ↦ hwnp h.1, hwb⟩)
      have hmem' := hsub hmem
      let bm1 : Fin ℓ₂ := ⟨b.val - 1, by omega⟩
      have hbm1 : bm1.val = b.val - 1 := rfl
      change (⟨w, hwU⟩ : U) ∈ X₂ bm1 at hmem'
      by_cases heq : b.val = p₀ + 1
      · have hle : bm1.val ≤ p₀ := by omega
        simp only [X₂, hle, ↓reduceDIte, Set.mem_ofPred_eq] at hmem'
        exact hwnp (by convert hmem' using 2; ext; dsimp; omega)
      · have hgt' : ¬ bm1.val ≤ p₀ := by omega
        rcases (hX₂_gt hgt' ⟨w, hwU⟩).mp hmem' with ⟨hwp, _⟩ | ⟨_, hwb'⟩
        · exact hwnp hwp.1
        · exact hwn (by convert hwb' using 2; ext; dsimp; omega)
  -- 6. Far-right suffix agreement for `b + δ ≥ q₀ + L`.
  have hX₂_s_eq : (X₂_s : Fin ℓ₂ → Set U) = X₂ := by
    funext b; ext x
    by_cases hb : b.val ≤ p₀
    · dsimp only [X₂_s, X₂]; rw [dite_eq_left hb, dite_eq_left hb]
    · dsimp only [X₂_s, X₂]; rw [dite_eq_right hb, dite_eq_right hb]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
      by_cases hw : w ∈ X fq₀ \ terminalSet T
      · rw [show π w = gStar w from ite_eq_left hw]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd hw h2.1), fun h ↦ Or.inl ⟨hw, h⟩⟩
      · rw [show π w = w from ite_eq_right hw]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hw) (fun h2 ↦ h2.2), fun h ↦ Or.inr ⟨hw, h⟩⟩
  refine ⟨hcard_lt,
    Eq.ndrec (motive := fun Y ↦ IsNormalizedPathDecomp G₂ Y ρ₂) ⟨hR₂, hhi₂, hnonred₂⟩ hX₂_s_eq.symm,
    fun b hbp hbfar x ↦ (Iff.of_eq (congrArg (x ∈ ·) (congrFun hX₂_s_eq b))).trans ?_,
    fun w j hj hwj ↦ hgt_mem_U (by omega) hwj fun hq ↦ by
      have := (hspan hq.2 ⟨by omega, by omega⟩ hq.1 hwj).2; omega⟩
  have hnb : ¬ b.val ≤ p₀ := by omega
  rw [hX₂_gt hnb x]
  refine ⟨fun h ↦ ?_, fun hxb ↦ Or.inr ⟨fun hxp ↦ ?_, hxb⟩⟩
  · rcases h with ⟨hxp, hfb⟩ | ⟨_, hxb⟩
    · have hfq := (hf_p₀ hxp).1
      have hsp := (hspan hfq.2 ⟨by omega, by omega⟩ hfq.1 hfb).2
      dsimp at hsp; omega
    · exact hxb
  · have hsp := (hspan hxp.2 ⟨by omega, by omega⟩ hxp.1 hxb).2
    dsimp at hsp; omega

end Papers.arxiv_2210_09899
