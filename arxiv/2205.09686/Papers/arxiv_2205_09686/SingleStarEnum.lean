module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinBallot
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.SingleStarHit1
public import Papers.arxiv_2205_09686.SingleStarHit2
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Total Enumeration and Generating Series of Single-Star Dyck Paths

Verifies the 8 semilength-24 paths of the one-return worked example, combines the one-return and
two-return counts into the full enumeration formula for $|\mathcal{D}_n^{r,s}|$, and derives its
formal power series generating function.

## Main declarations

- `figure_RSEx2`: verification of all 8 one-return paths in $\mathcal{D}_{24}^{3,4}$ from the
  worked example.
- `oneterm`, `oneterm_of_add_two_le`, `oneterm_lt`, `card_dyckSingleStar_eq_of_add_eq`:
  enumeration of $\mathcal{D}_n^{r,s}$ and invariance under fixed $r + s$.
- `oneterm_series`: formal power series generating function for $|\mathcal{D}_n^{r,s}|$.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:512–543` (Example 3.10, `Figure \ref{RSEx2}`): `figure_RSEx2`.
- `main.tex:548–562` (`Proposition \ref{oneterm}`, Corollary 3.12): `oneterm`,
  `oneterm_of_add_two_le`, `card_dyckSingleStar_eq_of_add_eq`, `oneterm_series`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

/-! ### Worked Example and Figure for One-Return Paths (`n = 24, r = 3, s = 4`) -/

/-- Verification of the 8 one-return Dyck paths in $\mathcal{D}_{24}^{3,4}$ constructed from
$M = u u d h u d d \in \mathcal{M}_7$ and $P = u h u h h d h h d u d u d \in \mathcal{T}_{13,6}$
for $1 \le j \le 8$. -/
theorem figure_RSEx2 :
    ∃ (M : MotzkinListWord 7) (P : MotzkinBallotPath 13 6),
      M.1 = [.up, .up, .down, .level, .up, .down, .down] ∧
      List.ofFn P.1.step =
        [.up, .level, .up, .level, .level, .down, .level, .level, .down,
         .up, .down, .up, .down] ∧
      let prRev : List StarMotzkinStep := [.up, .down, .up, .down, .up, .level, .down]
      let ps : List StarMotzkinStep := [.up, .level, .level, .down, .level, .level]
      let expected : List (List StarMotzkinStep) :=
        [prRev ++ [.up, .star, .up, .up, .down] ++ ps ++ [.down, .level, .up, .down, .down],
         prRev ++ [.up, .up, .star, .up, .down, .level, .up, .down] ++ ps ++ [.down, .down],
         prRev ++ [.up, .up, .up, .star, .down, .level, .up, .down, .down] ++ ps ++ [.down],
         [.up] ++ prRev ++ [.up, .up, .down, .star, .level, .up, .down, .down] ++ ps ++ [.down],
         [.up] ++ prRev ++ [.up, .up, .down, .level, .star, .up, .down, .down] ++ ps ++ [.down],
         [.up] ++ prRev ++ [.up, .up, .down, .level, .up, .star, .down, .down, .down] ++ ps,
         [.up, .up] ++ prRev ++ [.up, .down, .level, .up, .down, .star, .down, .down] ++ ps,
         [.up, .up, .down, .level, .up] ++ prRev ++ [.up, .down, .down, .star, .down] ++ ps]
      (List.finRange 8).map (fun j : Fin 8 ↦
          (starMotzkinOfDyck (by decide)
            ((rSHit1Equiv 24 3 4 (by decide) (by decide) (by decide)).symm
              ⟨⟨7, by decide⟩, j, M, P⟩).1.1).1) = expected := by
  let M : MotzkinListWord 7 :=
    ⟨[.up, .up, .down, .level, .up, .down, .down], rfl, by decide⟩
  let Pr : MotzkinBallotPath 7 3 :=
    ofBallotList [.up, .level, .down, .up, .down, .up, .down] (by decide) (by decide) (by decide)
  let Ps : MotzkinBallotPath 6 4 :=
    ofBallotList [.up, .level, .level, .down, .level, .level] (by decide) (by decide) (by decide)
  let P : MotzkinBallotPath 13 6 :=
    (prPsEquiv 13 3 4 (by decide) (by decide) (by decide)).symm ⟨⟨7, by decide⟩, Pr, Ps⟩
  have hPr : List.ofFn Pr.1.step = [.up, .level, .down, .up, .down, .up, .down] :=
    list_ofFn_ofBallotList _ _ _ _
  have hPs : List.ofFn Ps.1.step = [.up, .level, .level, .down, .level, .level] :=
    list_ofFn_ofBallotList _ _ _ _
  have hP : List.ofFn P.1.step =
      [.up, .level, .up, .level, .level, .down, .level, .level, .down,
       .up, .down, .up, .down] := by
    rw [prPsEquiv_symm_apply_steps, hPr, hPs]; decide
  have hsplit : prPsEquiv 13 3 4 (by decide) (by decide) (by decide) P = ⟨⟨7, by decide⟩, Pr, Ps⟩ :=
    (prPsEquiv 13 3 4 (by decide) (by decide) (by decide)).apply_symm_apply _
  have heval : ∀ j : Fin 8,
      (starMotzkinOfDyck (by decide)
        ((rSHit1Equiv 24 3 4 (by decide) (by decide) (by decide)).symm
          ⟨⟨7, by decide⟩, j, M, P⟩).1.1).1 =
        (buildRSHit1Sides j.1 M.1 [.up, .level, .down, .up, .down, .up, .down]
          [.up, .level, .level, .down, .level, .level]).1.map motzkinStepToStar ++ [.star] ++
          (buildRSHit1Sides j.1 M.1 [.up, .level, .down, .up, .down, .up, .down]
            [.up, .level, .level, .down, .level, .level]).2.map motzkinStepToStar := fun j ↦ by
    rw [rSHit1Equiv_symm_starList (by decide) (by decide) (by decide)]
    dsimp only
    rw [hsplit]; dsimp only; rw [hPr, hPs]
  refine ⟨M, P, rfl, hP, ?_⟩
  have hfin8 : List.finRange 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  rw [hfin8]
  simp only [List.map_cons, List.map_nil, heval]
  simp [M, buildRSHit1Sides_def, nthIndex_cons, nthIndex_nil, reverseMotzkinList_def]

/-! ### Full Enumeration and Generating Function for $\mathcal{D}_n^{r,s}$ -/

private def dyckSingleStarReturnSplit (n r s : ℕ) :
    dyckSingleStar n r s ≃
      { D : dyckSingleStar n r s // returnsCount D.1 = 2 } ⊕
        { D : dyckSingleStar n r s // returnsCount D.1 = 1 } where
  toFun D :=
    have hn1 := D.2.one_le_n
    have hss := (isDyckSingleStar_iff n r s D.1).mp D.2
    if h2 : returnsCount D.1 = 2 then Sum.inl ⟨D, h2⟩
    else Sum.inr ⟨D, (returnsCount_eq_one_or_two_of_starCount_one hn1 D.1 hss.2.1).resolve_right h2⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv D := by dsimp only; split_ifs <;> rfl
  right_inv
    | Sum.inl ⟨D, h2⟩ => by dsimp only; simp [h2]
    | Sum.inr ⟨D, h1⟩ => by dsimp only; simp [show returnsCount D.1 ≠ 2 by omega]

/-- Enumeration of $\mathcal{D}_n^{r,s}$ for $r, s \ge 1$ and $n \ge r + s$:
$|\mathcal{D}_n^{r,s}| = T_{n-2, r+s-1} + \sum_{i < n-1-r-s} (i + 1) M_i T_{n-4-i, r+s-1}$. -/
theorem oneterm {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s ≤ n) :
    Fintype.card (dyckSingleStar n r s) =
      motzkinBallot (n - 2) (r + s - 1) +
        ∑ i ∈ Finset.range (n - 1 - r - s),
          (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) (r + s - 1) := by
  rw [Fintype.card_congr (dyckSingleStarReturnSplit n r s), Fintype.card_sum,
    rSHit2 hr hs hn, rSHit1_range hr hs]

/-- Closed-interval form of `oneterm` when $n \ge r + s + 2$. -/
theorem oneterm_of_add_two_le {n r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hn : r + s + 2 ≤ n) :
    Fintype.card (dyckSingleStar n r s) =
      motzkinBallot (n - 2) (r + s - 1) +
        ∑ i ∈ Finset.Icc 0 (n - 2 - s - r),
          (i + 1) * Nat.motzkin i * motzkinBallot (n - 4 - i) (r + s - 1) := by
  rw [Fintype.card_congr (dyckSingleStarReturnSplit n r s), Fintype.card_sum,
    rSHit2 hr hs (by omega), rSHit1 hr hs hn]

/-- When $n < r + s$, $\mathcal{D}_n^{r,s}$ is empty. -/
theorem oneterm_lt {n r s : ℕ} (hn : n < r + s) :
    Fintype.card (dyckSingleStar n r s) = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by have := (obsRS_bounds_of_singleStar D).1; omega⟩

/-- The cardinality $|\mathcal{D}_n^{r,s}|$ depends on $(r, s)$ for $r, s \ge 1$ solely through
$r + s$. -/
theorem card_dyckSingleStar_eq_of_add_eq (n : ℕ) {r₁ s₁ r₂ s₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hs₁ : 1 ≤ s₁) (hr₂ : 1 ≤ r₂) (hs₂ : 1 ≤ s₂)
    (hsum : r₁ + s₁ = r₂ + s₂) :
    Fintype.card (dyckSingleStar n r₁ s₁) = Fintype.card (dyckSingleStar n r₂ s₂) := by
  by_cases hn : r₁ + s₁ ≤ n
  · rw [oneterm hr₁ hs₁ hn, oneterm hr₂ hs₂ (hsum ▸ hn)]
    have hsub : n - 1 - r₁ - s₁ = n - 1 - r₂ - s₂ := by omega
    rw [hsub, hsum]
  · rw [oneterm_lt (by omega), oneterm_lt (by omega)]

private lemma coeff_derivative_X_mul_motzkinSeries {R : Type*} [CommRing R] (i : ℕ) :
    PowerSeries.coeff i
        (PowerSeries.derivative (R := R) (PowerSeries.X * PowerSeries.motzkinSeries R)) =
      ((i + 1) * Nat.motzkin i : R) := by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_motzkinSeries]
  simp [mul_comm]

private lemma coeff_X_pow_mul_eq {R : Type*} [CommRing R] (f : PowerSeries R) (k n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) =
      if k ≤ n then PowerSeries.coeff (n - k) f else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    rcases n with _ | n
    · simp
    · rw [PowerSeries.coeff_succ_X_mul, ih]
      simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-- Formal power series generating function for $|\mathcal{D}_n^{r,s}|$ (`r, s ≥ 1`):
$\sum_{n=0}^{\infty} |\mathcal{D}_n^{r,s}| X^n =
X^{r+s} (1 + X M(X))^{r+s-2} (1 + X^2 (X M(X))')$. -/
theorem oneterm_series {R : Type*} [CommRing R] {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    PowerSeries.mk (fun n ↦ (Fintype.card (dyckSingleStar n r s) : R)) =
      PowerSeries.X ^ (r + s) *
        (1 + PowerSeries.X * PowerSeries.motzkinSeries R) ^ (r + s - 2) *
        (1 + PowerSeries.X ^ 2 *
          PowerSeries.derivative (R := R) (PowerSeries.X * PowerSeries.motzkinSeries R)) := by
  let B : PowerSeries R := PowerSeries.mk fun m ↦ (motzkinBallot m (r + s - 1) : R)
  let Dser : PowerSeries R :=
    PowerSeries.derivative (R := R) (PowerSeries.X * PowerSeries.motzkinSeries R)
  have hB : B = (1 + PowerSeries.X * PowerSeries.motzkinSeries R) ^ (r + s - 2) *
      PowerSeries.X ^ (r + s - 2) := by
    simpa [B, show (r + s - 1) - 1 = r + s - 2 by omega] using
      motzkinBallotSeries_eq (R := R) (r + s - 1) (by omega)
  have hrhs : PowerSeries.X ^ (r + s) *
        (1 + PowerSeries.X * PowerSeries.motzkinSeries R) ^ (r + s - 2) *
        (1 + PowerSeries.X ^ 2 * Dser) =
      PowerSeries.X ^ 2 * B + PowerSeries.X ^ 4 * (Dser * B) := by
    have hpow : PowerSeries.X ^ (r + s) = (PowerSeries.X : PowerSeries R) ^ 2 *
        PowerSeries.X ^ (r + s - 2) := by
      rw [← pow_add, show 2 + (r + s - 2) = r + s by omega]
    rw [hB, hpow]; ring
  rw [hrhs]
  ext n
  rw [PowerSeries.coeff_mk, map_add, coeff_X_pow_mul_eq, coeff_X_pow_mul_eq]
  by_cases hn : r + s ≤ n
  · rw [oneterm hr hs hn, Nat.cast_add]
    simp only [show 2 ≤ n by omega, ↓reduceIte]
    congr 1
    · simp [B]
    · by_cases hn4 : r + s + 2 ≤ n
      · simp only [show 4 ≤ n by omega, ↓reduceIte]
        rw [PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ PowerSeries.coeff i Dser * PowerSeries.coeff j B)]
        have hsplit : n - 4 + 1 = (n - 1 - r - s) + ((n - 4 + 1) - (n - 1 - r - s)) := by omega
        rw [Nat.succ_eq_add_one, hsplit, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range ((n - 4 + 1) - (n - 1 - r - s)),
            PowerSeries.coeff (n - 1 - r - s + x) Dser *
              PowerSeries.coeff (n - 4 - (n - 1 - r - s + x)) B = 0 := by
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hxr := Finset.mem_range.mp hx
          have h0 : motzkinBallot (n - 4 - (n - 1 - r - s + x)) (r + s - 1) = 0 :=
            motzkinBallot_zero_of_lt (by omega) (by omega)
          simp [B, h0]
        rw [htail, add_zero, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [coeff_derivative_X_mul_motzkinSeries]
        simp [B, Nat.cast_mul, mul_assoc]
      · have h0range : n - 1 - r - s = 0 := by omega
        rw [h0range, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
        split_ifs with h4
        · symm
          rw [PowerSeries.coeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          rw [Finset.mem_antidiagonal] at hp
          have h0 : motzkinBallot p.2 (r + s - 1) = 0 :=
            motzkinBallot_zero_of_lt (by omega) (by omega)
          simp [B, h0]
        · rfl
  · rw [oneterm_lt (by omega), Nat.cast_zero]
    have h1 : (if 2 ≤ n then PowerSeries.coeff (n - 2) B else 0) = 0 := by
      split_ifs with h2
      · have h0 : motzkinBallot (n - 2) (r + s - 1) = 0 :=
          motzkinBallot_zero_of_lt (by omega) (by omega)
        simp [B, h0]
      · rfl
    have h2 : (if 4 ≤ n then PowerSeries.coeff (n - 4) (Dser * B) else 0) = 0 := by
      split_ifs with h4
      · rw [PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        rw [Finset.mem_antidiagonal] at hp
        have h0 : motzkinBallot p.2 (r + s - 1) = 0 :=
          motzkinBallot_zero_of_lt (by omega) (by omega)
        simp [B, h0]
      · rfl
    rw [h1, h2, add_zero]

end Papers.arxiv_2205_09686
