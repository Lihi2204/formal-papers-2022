module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shyam Murthy, Srinivas Vivek, "Driver
   Locations Harvesting Attack on pRide", arXiv:2210.13263, https://arxiv.org/abs/2210.13263,
   DOI: https://doi.org/10.1007/978-3-031-23020-2_36. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_13263.Defs
public import Mathlib.Data.Int.GCD
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Attack Part 1: Retrieving Blinding Parameters and Corner Distances

Formalizes Section 3.1 (`tvt:retr_dist`, `main.tex:502-589`) of Shyam Murthy and Srinivas Vivek,
*Driver Locations Harvesting Attack on pRide* (`arXiv:2210.13263`).

## Main definitions

* `Papers.arxiv_2210_13263.diffP` .. `Papers.arxiv_2210_13263.diffU`: the six pairwise
  differences of the four decrypted blinded corner distances (Eq. (3), `main.tex:535-545`).
* `Papers.arxiv_2210_13263.commonFactor`: the offline grid-coordinate common factor
  `gcd(x₁ - x₂, y₁ - y₂) * gcd(2, x₁ + x₂, y₁ + y₂)` (Eq. (7), `main.tex:573`).
* `Papers.arxiv_2210_13263.reducedDiff`, `Papers.arxiv_2210_13263.recoverE`,
  `Papers.arxiv_2210_13263.recoverR`, `Papers.arxiv_2210_13263.recoverCornerDist`:
  elimination of offline grid factors and recovery of `e`, `r`, and `(D_ll, D_lu, D_rl, D_ru)`
  (`main.tex:571-588`).
* `Papers.arxiv_2210_13263.reducedOffsetX`, `Papers.arxiv_2210_13263.reducedOffsetY`: the
  reduced integer offsets of a driver from the grid midlines governing exact recovery.
* `Papers.arxiv_2210_13263.sortedBlindedCorners`, `Papers.arxiv_2210_13263.recoverEFromSorted`:
  permutation-invariant recovery via the British Flag sorted-difference decomposition
  (`main.tex:529, 592-594`).

## Main results

* `Papers.arxiv_2210_13263.commonFactor_dvd_sqDist_sub`: exact divisibility of
  `sqDist p c₁ - sqDist p c₂` by `commonFactor c₁ c₂` for arbitrary integer points.
* `Papers.arxiv_2210_13263.recoverE_eq_mul_gcd`: exact closed form
  `recoverE g (blindComparison e r d' g p) = e.natAbs * Int.gcd (reducedOffsetX g p)
  (reducedOffsetY g p)`.
* `Papers.arxiv_2210_13263.recoverE_eq_iff`: exact necessary and sufficient condition for
  recovering `e` (`Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) = 1`).
* `Papers.arxiv_2210_13263.recoverR_eq` and `Papers.arxiv_2210_13263.recoverCornerDist_eq`:
  exact recovery of `r` and all four corner squared distances when `e` is recovered.
* `Papers.arxiv_2210_13263.recoverE_ne_of_recoverR_le_zero`: negative-`r` error detection
  (`main.tex:587-588`).
* `Papers.arxiv_2210_13263.literal_eq7_extra_e_counterexample` and
  `Papers.arxiv_2210_13263.gcd_prime_strict_multiple_counterexample`: standard-Lean-axioms
  counterexamples documenting the extra `e` factor in literal Eq. (7) (`main.tex:573`) and the
  coprimality requirement in `main.tex:576` (matching §4.2, `main.tex:744-747`).
-/

public section

namespace Papers.arxiv_2210_13263

/-! ### Pairwise differences and two-difference GCD (Eq. (3), `main.tex:535-551`) -/

/-- Pairwise blinded difference `P = V_ll - V_lu` (Eq. (3), `main.tex:538`). -/
@[expose] def diffP (bc : BlindedComparison) : ℤ := bc.vCorner .ll - bc.vCorner .lu

/-- Pairwise blinded difference `Q = V_ll - V_rl` (Eq. (3), `main.tex:539`). -/
@[expose] def diffQ (bc : BlindedComparison) : ℤ := bc.vCorner .ll - bc.vCorner .rl

/-- Pairwise blinded difference `R = V_ll - V_ru` (Eq. (3), `main.tex:540`). -/
@[expose] def diffR (bc : BlindedComparison) : ℤ := bc.vCorner .ll - bc.vCorner .ru

/-- Pairwise blinded difference `S = V_lu - V_rl` (Eq. (3), `main.tex:541`). -/
@[expose] def diffS (bc : BlindedComparison) : ℤ := bc.vCorner .lu - bc.vCorner .rl

/-- Pairwise blinded difference `T = V_lu - V_ru` (Eq. (3), `main.tex:542`). -/
@[expose] def diffT (bc : BlindedComparison) : ℤ := bc.vCorner .lu - bc.vCorner .ru

/-- Pairwise blinded difference `U = V_rl - V_ru` (Eq. (3), `main.tex:543`). -/
@[expose] def diffU (bc : BlindedComparison) : ℤ := bc.vCorner .rl - bc.vCorner .ru

/-- Subtracting two affine-blinded values cancels `r` and factors out `e`. -/
theorem blind_sub_blind (e r d₁ d₂ : ℤ) :
    blind e r d₁ - blind e r d₂ = e * (d₁ - d₂) := by
  rw [blind_eq_mul_add, blind_eq_mul_add]
  ring

/-- Eq. (3) (`main.tex:538`): `P = e * (D_ll - D_lu)`. -/
theorem diffP_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffP (blindComparison e r d' g p) = e * (g.cornerSqDist p .ll - g.cornerSqDist p .lu) :=
  blind_sub_blind e r (g.cornerSqDist p .ll) (g.cornerSqDist p .lu)

/-- Eq. (3) (`main.tex:539`): `Q = e * (D_ll - D_rl)`. -/
theorem diffQ_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffQ (blindComparison e r d' g p) = e * (g.cornerSqDist p .ll - g.cornerSqDist p .rl) :=
  blind_sub_blind e r (g.cornerSqDist p .ll) (g.cornerSqDist p .rl)

/-- Eq. (3) (`main.tex:540`): `R = e * (D_ll - D_ru)`. -/
theorem diffR_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffR (blindComparison e r d' g p) = e * (g.cornerSqDist p .ll - g.cornerSqDist p .ru) :=
  blind_sub_blind e r (g.cornerSqDist p .ll) (g.cornerSqDist p .ru)

/-- Eq. (3) (`main.tex:541`): `S = e * (D_lu - D_rl)`. -/
theorem diffS_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffS (blindComparison e r d' g p) = e * (g.cornerSqDist p .lu - g.cornerSqDist p .rl) :=
  blind_sub_blind e r (g.cornerSqDist p .lu) (g.cornerSqDist p .rl)

/-- Eq. (3) (`main.tex:542`): `T = e * (D_lu - D_ru)`. -/
theorem diffT_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffT (blindComparison e r d' g p) = e * (g.cornerSqDist p .lu - g.cornerSqDist p .ru) :=
  blind_sub_blind e r (g.cornerSqDist p .lu) (g.cornerSqDist p .ru)

/-- Eq. (3) (`main.tex:543`): `U = e * (D_rl - D_ru)`. -/
theorem diffU_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffU (blindComparison e r d' g p) = e * (g.cornerSqDist p .rl - g.cornerSqDist p .ru) :=
  blind_sub_blind e r (g.cornerSqDist p .rl) (g.cornerSqDist p .ru)

private lemma int_gcd_mul_left (e a b : ℤ) :
    Int.gcd (e * a) (e * b) = e.natAbs * Int.gcd a b := by
  simp only [Int.gcd, Int.natAbs_mul, Nat.gcd_mul_left]

/-- Claim in `main.tex:548-551`: `gcd(P, Q)` is always a multiple of `e`, and equals `e` if and
only if `(D_ll - D_lu)` and `(D_ll - D_rl)` are coprime. -/
theorem gcd_diffP_diffQ_eq (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    Int.gcd (diffP (blindComparison e r d' g p)) (diffQ (blindComparison e r d' g p)) =
      e.natAbs * Int.gcd (g.cornerSqDist p .ll - g.cornerSqDist p .lu)
                         (g.cornerSqDist p .ll - g.cornerSqDist p .rl) := by
  rw [diffP_blindComparison e r d' g p, diffQ_blindComparison e r d' g p, int_gcd_mul_left]

/-- Exact characterization for when `gcd(P, Q)` directly recovers `e` (`main.tex:548-551`). -/
theorem gcd_diffP_diffQ_eq_self_iff {e : ℤ} (he : 0 < e) (r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    Int.gcd (diffP (blindComparison e r d' g p)) (diffQ (blindComparison e r d' g p)) = e.natAbs ↔
      Int.gcd (g.cornerSqDist p .ll - g.cornerSqDist p .lu)
              (g.cornerSqDist p .ll - g.cornerSqDist p .rl) = 1 := by
  rw [gcd_diffP_diffQ_eq]
  have he0 : e.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt he)
  constructor
  · intro h
    have h' : e.natAbs * Int.gcd (g.cornerSqDist p .ll - g.cornerSqDist p .lu)
        (g.cornerSqDist p .ll - g.cornerSqDist p .rl) = e.natAbs * 1 := by
      simpa using h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero he0) h'
  · intro h
    rw [h, mul_one]

/-! ### Offline grid-coordinate common factor elimination (Eq. (6)–(7), `main.tex:556-579`) -/

/-- The offline grid-coordinate common factor
`gcd(x₁ - x₂, y₁ - y₂) * gcd(2, x₁ + x₂, y₁ + y₂)` for any two grid corners `c₁, c₂`
(Eq. (7), `main.tex:573`). -/
@[expose] def commonFactor (c₁ c₂ : ℤ × ℤ) : ℕ :=
  Int.gcd (c₁.1 - c₂.1) (c₁.2 - c₂.2) * Nat.gcd 2 (Int.gcd (c₁.1 + c₂.1) (c₁.2 + c₂.2))

/-- For any two distinct integer points `c₁ ≠ c₂`, their offline common factor is positive. -/
theorem commonFactor_pos {c₁ c₂ : ℤ × ℤ} (hne : c₁ ≠ c₂) : 0 < commonFactor c₁ c₂ := by
  unfold commonFactor
  apply Nat.mul_pos
  · rw [Nat.pos_iff_ne_zero]
    intro h0
    have h1 : c₁.1 - c₂.1 = 0 := by
      have := Int.gcd_eq_zero_iff.mp h0
      exact this.1
    have h2 : c₁.2 - c₂.2 = 0 := by
      have := Int.gcd_eq_zero_iff.mp h0
      exact this.2
    exact hne (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))
  · exact Nat.gcd_pos_of_pos_left _ (by decide)

/-- Universal divisibility theorem (Eq. (6)–(7), `main.tex:569-573`): for ANY two integer corners
`c₁, c₂` and ANY integer driver location `p`, `commonFactor c₁ c₂` divides
`sqDist p c₁ - sqDist p c₂`. -/
theorem commonFactor_dvd_sqDist_sub (p c₁ c₂ : ℤ × ℤ) :
    (commonFactor c₁ c₂ : ℤ) ∣ sqDist p c₁ - sqDist p c₂ := by
  rw [sqDist_sub_eq]
  unfold commonFactor
  push_cast
  set g₁ : ℕ := Int.gcd (c₁.1 - c₂.1) (c₁.2 - c₂.2)
  set g₂ : ℕ := Nat.gcd 2 (Int.gcd (c₁.1 + c₂.1) (c₁.2 + c₂.2))
  have hg₁x : (g₁ : ℤ) ∣ (c₁.1 - c₂.1) := Int.gcd_dvd_left _ _
  have hg₁y : (g₁ : ℤ) ∣ (c₁.2 - c₂.2) := Int.gcd_dvd_right _ _
  have hg₂_2 : (g₂ : ℤ) ∣ 2 := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have hg₂_sum : (g₂ : ℤ) ∣ (Int.gcd (c₁.1 + c₂.1) (c₁.2 + c₂.2) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hg₂x : (g₂ : ℤ) ∣ (c₁.1 + c₂.1 - 2 * p.1) :=
    dvd_sub (hg₂_sum.trans (Int.gcd_dvd_left _ _)) (hg₂_2.mul_right p.1)
  have hg₂y : (g₂ : ℤ) ∣ (c₁.2 + c₂.2 - 2 * p.2) :=
    dvd_sub (hg₂_sum.trans (Int.gcd_dvd_right _ _)) (hg₂_2.mul_right p.2)
  exact dvd_add (mul_dvd_mul hg₁x hg₂x) (mul_dvd_mul hg₁y hg₂y)

/-- Divisibility of blinded corner-distance differences by `commonFactor c₁ c₂`. -/
theorem commonFactor_dvd_blind_sub (e r : ℤ) (p c₁ c₂ : ℤ × ℤ) :
    (commonFactor c₁ c₂ : ℤ) ∣ blind e r (sqDist p c₁) - blind e r (sqDist p c₂) := by
  rw [blind_sub_blind]
  exact dvd_mul_of_dvd_right (commonFactor_dvd_sqDist_sub p c₁ c₂) e

/-- Reduced blinded difference after dividing out the offline grid factor (corrected Eq. (7),
`main.tex:573`, using numerator `P` in place of the typographical `e · P`). -/
@[expose] def reducedDiff (c₁ c₂ : ℤ × ℤ) (v₁ v₂ : ℤ) : ℤ :=
  (v₁ - v₂) / (commonFactor c₁ c₂ : ℤ)

/-- Reduced difference `P'` for corners `(ll, lu)`. -/
@[expose] def diffP' (g : RectGrid) (bc : BlindedComparison) : ℤ :=
  reducedDiff (g.corner .ll) (g.corner .lu) (bc.vCorner .ll) (bc.vCorner .lu)

/-- Reduced difference `Q'` for corners `(ll, rl)`. -/
@[expose] def diffQ' (g : RectGrid) (bc : BlindedComparison) : ℤ :=
  reducedDiff (g.corner .ll) (g.corner .rl) (bc.vCorner .ll) (bc.vCorner .rl)

/-- Reduced difference `R'` for corners `(ll, ru)`. -/
@[expose] def diffR' (g : RectGrid) (bc : BlindedComparison) : ℤ :=
  reducedDiff (g.corner .ll) (g.corner .ru) (bc.vCorner .ll) (bc.vCorner .ru)

/-- Reduced difference `S'` for corners `(lu, rl)`. -/
@[expose] def diffS' (g : RectGrid) (bc : BlindedComparison) : ℤ :=
  reducedDiff (g.corner .lu) (g.corner .rl) (bc.vCorner .lu) (bc.vCorner .rl)

/-- Reduced difference `T'` for corners `(lu, ru)`. -/
@[expose] def diffT' (g : RectGrid) (bc : BlindedComparison) : ℤ :=
  reducedDiff (g.corner .lu) (g.corner .ru) (bc.vCorner .lu) (bc.vCorner .ru)

/-- Reduced difference `U'` for corners `(rl, ru)`. -/
@[expose] def diffU' (g : RectGrid) (bc : BlindedComparison) : ℤ :=
  reducedDiff (g.corner .rl) (g.corner .ru) (bc.vCorner .rl) (bc.vCorner .ru)

/-- Adversary's GCD estimate `GCD(P', Q', R', S', T', U')` for the multiplicative blinding
parameter `e` (`main.tex:576`). -/
@[expose] def recoverE (g : RectGrid) (bc : BlindedComparison) : ℕ :=
  Nat.gcd
    (Nat.gcd (Int.gcd (diffP' g bc) (diffQ' g bc)) (Int.gcd (diffR' g bc) (diffS' g bc)))
    (Int.gcd (diffT' g bc) (diffU' g bc))

/-- Adversary's recovery of the additive blinding integer `r = V' - eHat * D'`
(`main.tex:581-583`). -/
@[expose] def recoverR (eHat : ℕ) (dThreshold vThreshold : ℤ) : ℤ :=
  vThreshold - (eHat : ℤ) * dThreshold

/-- Adversary's unblinding of a single corner distance `D_c = (V_c - rHat) / eHat`
(`main.tex:584-586`). -/
@[expose] def recoverCornerDist (eHat : ℕ) (rHat vCorner : ℤ) : ℤ :=
  (vCorner - rHat) / (eHat : ℤ)

/-! ### Exact closed-form analysis of `recoverE` on a rectangular grid -/

/-- Reduced horizontal offset `(xMin + xMax - 2 x) / gcd(2, width)` of driver `p` from the
vertical midline of `g`. -/
@[expose] def reducedOffsetX (g : RectGrid) (p : ℤ × ℤ) : ℤ :=
  (g.xMin + g.xMax - 2 * p.1) / (Nat.gcd 2 g.width.natAbs : ℤ)

/-- Reduced vertical offset `(yMin + yMax - 2 y) / gcd(2, height)` of driver `p` from the
horizontal midline of `g`. -/
@[expose] def reducedOffsetY (g : RectGrid) (p : ℤ × ℤ) : ℤ :=
  (g.yMin + g.yMax - 2 * p.2) / (Nat.gcd 2 g.height.natAbs : ℤ)

private lemma gcd_two_intGcd_two_mul_left (x s : ℤ) :
    Nat.gcd 2 (Int.gcd (2 * x) s) = Nat.gcd 2 s.natAbs := by
  have h2 : (2 : ℕ) ∣ (2 * x).natAbs := by
    rw [Int.natAbs_mul]
    exact dvd_mul_right 2 x.natAbs
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h2) (Nat.gcd_dvd_right _ _))

private lemma gcd_two_intGcd_two_mul_right (s y : ℤ) :
    Nat.gcd 2 (Int.gcd s (2 * y)) = Nat.gcd 2 s.natAbs := by
  rw [Int.gcd_comm]
  exact gcd_two_intGcd_two_mul_left y s

private lemma gcd_two_add_two_mul (y w : ℤ) :
    Nat.gcd 2 (2 * y + w).natAbs = Nat.gcd 2 w.natAbs := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have h1 : (Nat.gcd 2 (2 * y + w).natAbs : ℤ) ∣ 2 :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (Nat.gcd 2 (2 * y + w).natAbs : ℤ) ∣ (2 * y + w) :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (Int.natAbs_dvd.mpr dvd_rfl)
    have h3 : (Nat.gcd 2 (2 * y + w).natAbs : ℤ) ∣ w := by
      have hw : w = (2 * y + w) - 2 * y := by ring
      conv_rhs => rw [hw]
      exact dvd_sub h2 (h1.mul_right y)
    exact Int.natCast_dvd.mp h3
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have h1 : (Nat.gcd 2 w.natAbs : ℤ) ∣ 2 :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (Nat.gcd 2 w.natAbs : ℤ) ∣ w :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (Int.natAbs_dvd.mpr dvd_rfl)
    exact Int.natCast_dvd.mp (dvd_add (h1.mul_right y) h2)

private lemma gcd_two_width_dvd_offsetX (g : RectGrid) (p : ℤ × ℤ) :
    (Nat.gcd 2 g.width.natAbs : ℤ) ∣ (g.xMin + g.xMax - 2 * p.1) := by
  have h1 : (Nat.gcd 2 g.width.natAbs : ℤ) ∣ 2 :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (Nat.gcd 2 g.width.natAbs : ℤ) ∣ g.width :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (Int.natAbs_dvd.mpr dvd_rfl)
  have heq : g.xMin + g.xMax - 2 * p.1 = g.width + 2 * (g.xMin - p.1) := by
    rw [g.width_eq_sub]
    ring
  rw [heq]
  exact dvd_add h2 (h1.mul_right _)

private lemma gcd_two_height_dvd_offsetY (g : RectGrid) (p : ℤ × ℤ) :
    (Nat.gcd 2 g.height.natAbs : ℤ) ∣ (g.yMin + g.yMax - 2 * p.2) := by
  have h1 : (Nat.gcd 2 g.height.natAbs : ℤ) ∣ 2 :=
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have h2 : (Nat.gcd 2 g.height.natAbs : ℤ) ∣ g.height :=
    (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (Int.natAbs_dvd.mpr dvd_rfl)
  have heq : g.yMin + g.yMax - 2 * p.2 = g.height + 2 * (g.yMin - p.2) := by
    rw [g.height_eq_sub]
    ring
  rw [heq]
  exact dvd_add h2 (h1.mul_right _)

/-- Exact identity relating `reducedOffsetX` back to `xMin + xMax - 2 x`. -/
theorem mul_reducedOffsetX (g : RectGrid) (p : ℤ × ℤ) :
    (Nat.gcd 2 g.width.natAbs : ℤ) * reducedOffsetX g p = g.xMin + g.xMax - 2 * p.1 :=
  Int.mul_ediv_cancel' (gcd_two_width_dvd_offsetX g p)

/-- Exact identity relating `reducedOffsetY` back to `yMin + yMax - 2 y`. -/
theorem mul_reducedOffsetY (g : RectGrid) (p : ℤ × ℤ) :
    (Nat.gcd 2 g.height.natAbs : ℤ) * reducedOffsetY g p = g.yMin + g.yMax - 2 * p.2 :=
  Int.mul_ediv_cancel' (gcd_two_height_dvd_offsetY g p)

/-- Reduced horizontal offset is invariant under uniform cell translation. -/
theorem reducedOffsetX_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) :
    reducedOffsetX (sys.cell dst) (sys.translatePoint src dst p) =
      reducedOffsetX (sys.cell src) p := by
  unfold reducedOffsetX
  rw [sys.cell_width, sys.cell_width]
  have hnum := sys.centerX2_sub_two_mul_translatePoint src dst p
  rw [RectGrid.centerX2_eq_add, RectGrid.centerX2_eq_add] at hnum
  rw [hnum]

/-- Reduced vertical offset is invariant under uniform cell translation. -/
theorem reducedOffsetY_translatePoint (sys : GridSystem) (src dst p : ℤ × ℤ) :
    reducedOffsetY (sys.cell dst) (sys.translatePoint src dst p) =
      reducedOffsetY (sys.cell src) p := by
  unfold reducedOffsetY
  rw [sys.cell_height, sys.cell_height]
  have hnum := sys.centerY2_sub_two_mul_translatePoint src dst p
  rw [RectGrid.centerY2_eq_add, RectGrid.centerY2_eq_add] at hnum
  rw [hnum]

private lemma commonFactor_ll_lu (g : RectGrid) :
    commonFactor (g.corner .ll) (g.corner .lu) = g.height.natAbs * Nat.gcd 2 g.height.natAbs := by
  unfold commonFactor
  simp only [RectGrid.corner_ll, RectGrid.corner_lu, sub_self, Int.gcd_zero_left]
  have h1 : (g.yMin - g.yMax).natAbs = g.height.natAbs := by
    rw [g.yMin_sub_yMax, Int.natAbs_neg]
  have h2 : g.xMin + g.xMin = 2 * g.xMin := by ring
  rw [h1, h2, g.yMin_add_yMax_eq, gcd_two_intGcd_two_mul_left, gcd_two_add_two_mul]

private lemma commonFactor_ll_rl (g : RectGrid) :
    commonFactor (g.corner .ll) (g.corner .rl) = g.width.natAbs * Nat.gcd 2 g.width.natAbs := by
  unfold commonFactor
  simp only [RectGrid.corner_ll, RectGrid.corner_rl, sub_self, Int.gcd_zero_right]
  have h1 : (g.xMin - g.xMax).natAbs = g.width.natAbs := by
    rw [g.xMin_sub_xMax, Int.natAbs_neg]
  have h2 : g.yMin + g.yMin = 2 * g.yMin := by ring
  rw [h1, h2, g.xMin_add_xMax_eq, gcd_two_intGcd_two_mul_right, gcd_two_add_two_mul]

private lemma commonFactor_lu_ru (g : RectGrid) :
    commonFactor (g.corner .lu) (g.corner .ru) = g.width.natAbs * Nat.gcd 2 g.width.natAbs := by
  unfold commonFactor
  simp only [RectGrid.corner_lu, RectGrid.corner_ru, sub_self, Int.gcd_zero_right]
  have h1 : (g.xMin - g.xMax).natAbs = g.width.natAbs := by
    rw [g.xMin_sub_xMax, Int.natAbs_neg]
  have h2 : g.yMax + g.yMax = 2 * g.yMax := by ring
  rw [h1, h2, g.xMin_add_xMax_eq, gcd_two_intGcd_two_mul_right, gcd_two_add_two_mul]

private lemma commonFactor_rl_ru (g : RectGrid) :
    commonFactor (g.corner .rl) (g.corner .ru) = g.height.natAbs * Nat.gcd 2 g.height.natAbs := by
  unfold commonFactor
  simp only [RectGrid.corner_rl, RectGrid.corner_ru, sub_self, Int.gcd_zero_left]
  have h1 : (g.yMin - g.yMax).natAbs = g.height.natAbs := by
    rw [g.yMin_sub_yMax, Int.natAbs_neg]
  have h2 : g.xMax + g.xMax = 2 * g.xMax := by ring
  rw [h1, h2, g.yMin_add_yMax_eq, gcd_two_intGcd_two_mul_left, gcd_two_add_two_mul]

private lemma gcd_two_gcd_add_two_mul (x w y h : ℤ) :
    Nat.gcd 2 (Int.gcd (2 * x + w) (2 * y + h)) = Nat.gcd 2 (Nat.gcd w.natAbs h.natAbs) := by
  have step1 : Nat.gcd 2 (Nat.gcd (2 * x + w).natAbs (2 * y + h).natAbs) =
      Nat.gcd (Nat.gcd 2 (2 * x + w).natAbs) (Nat.gcd 2 (2 * y + h).natAbs) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  have step2 : Nat.gcd 2 (Nat.gcd w.natAbs h.natAbs) =
      Nat.gcd (Nat.gcd 2 w.natAbs) (Nat.gcd 2 h.natAbs) := by
    apply Nat.dvd_antisymm
    · exact Nat.dvd_gcd
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)))
        (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
    · exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
          ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)))
  rw [Int.gcd, step1, gcd_two_add_two_mul, gcd_two_add_two_mul, ← step2]

private lemma commonFactor_ll_ru (g : RectGrid) :
    commonFactor (g.corner .ll) (g.corner .ru) =
      Nat.gcd g.width.natAbs g.height.natAbs *
        Nat.gcd 2 (Nat.gcd g.width.natAbs g.height.natAbs) := by
  unfold commonFactor
  simp only [RectGrid.corner_ll, RectGrid.corner_ru]
  have h1 : Int.gcd (g.xMin - g.xMax) (g.yMin - g.yMax) =
      Nat.gcd g.width.natAbs g.height.natAbs := by
    rw [g.xMin_sub_xMax, g.yMin_sub_yMax]
    simp [Int.gcd]
  rw [h1, g.xMin_add_xMax_eq, g.yMin_add_yMax_eq, gcd_two_gcd_add_two_mul]

private lemma commonFactor_lu_rl (g : RectGrid) :
    commonFactor (g.corner .lu) (g.corner .rl) =
      Nat.gcd g.width.natAbs g.height.natAbs *
        Nat.gcd 2 (Nat.gcd g.width.natAbs g.height.natAbs) := by
  unfold commonFactor
  simp only [RectGrid.corner_lu, RectGrid.corner_rl]
  have h1 : Int.gcd (g.xMin - g.xMax) (g.yMax - g.yMin) =
      Nat.gcd g.width.natAbs g.height.natAbs := by
    rw [g.xMin_sub_xMax, ← g.height_eq_sub]
    simp [Int.gcd]
  have h2 : g.yMax + g.yMin = g.yMin + g.yMax := add_comm _ _
  rw [h1, h2, g.xMin_add_xMax_eq, g.yMin_add_yMax_eq, gcd_two_gcd_add_two_mul]

/-- Exact formula for `P'`: `P' = -e * reducedOffsetY g p`. -/
theorem diffP'_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffP' g (blindComparison e r d' g p) = -e * reducedOffsetY g p := by
  unfold diffP' reducedDiff
  rw [blindComparison_vCorner, blindComparison_vCorner, blind_sub_blind,
      RectGrid.cornerSqDist_eq_sqDist, RectGrid.cornerSqDist_eq_sqDist, sqDist_sub_eq,
      commonFactor_ll_lu]
  have hden_ne : ((g.height.natAbs * Nat.gcd 2 g.height.natAbs : ℕ) : ℤ) ≠ 0 := by
    have hp1 : 0 < g.height.natAbs := Int.natAbs_pos.mpr (ne_of_gt g.height_pos)
    have hp2 : 0 < Nat.gcd 2 g.height.natAbs := Nat.gcd_pos_of_pos_left _ (by decide)
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hp1) (ne_of_gt hp2))
  have hnum :
      e * (((g.corner .ll).1 - (g.corner .lu).1) *
            ((g.corner .ll).1 + (g.corner .lu).1 - 2 * p.1) +
           ((g.corner .ll).2 - (g.corner .lu).2) *
            ((g.corner .ll).2 + (g.corner .lu).2 - 2 * p.2)) =
      ((g.height.natAbs * Nat.gcd 2 g.height.natAbs : ℕ) : ℤ) * (-e * reducedOffsetY g p) := by
    simp only [RectGrid.corner_ll, RectGrid.corner_lu, sub_self, zero_mul, zero_add]
    push_cast
    rw [abs_of_pos g.height_pos, g.yMin_sub_yMax, ← mul_reducedOffsetY g p]
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hden_ne]

/-- Exact formula for `Q'`: `Q' = -e * reducedOffsetX g p`. -/
theorem diffQ'_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffQ' g (blindComparison e r d' g p) = -e * reducedOffsetX g p := by
  unfold diffQ' reducedDiff
  rw [blindComparison_vCorner, blindComparison_vCorner, blind_sub_blind,
      RectGrid.cornerSqDist_eq_sqDist, RectGrid.cornerSqDist_eq_sqDist, sqDist_sub_eq,
      commonFactor_ll_rl]
  have hden_ne : ((g.width.natAbs * Nat.gcd 2 g.width.natAbs : ℕ) : ℤ) ≠ 0 := by
    have hp1 : 0 < g.width.natAbs := Int.natAbs_pos.mpr (ne_of_gt g.width_pos)
    have hp2 : 0 < Nat.gcd 2 g.width.natAbs := Nat.gcd_pos_of_pos_left _ (by decide)
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hp1) (ne_of_gt hp2))
  have hnum :
      e * (((g.corner .ll).1 - (g.corner .rl).1) *
            ((g.corner .ll).1 + (g.corner .rl).1 - 2 * p.1) +
           ((g.corner .ll).2 - (g.corner .rl).2) *
            ((g.corner .ll).2 + (g.corner .rl).2 - 2 * p.2)) =
      ((g.width.natAbs * Nat.gcd 2 g.width.natAbs : ℕ) : ℤ) * (-e * reducedOffsetX g p) := by
    simp only [RectGrid.corner_ll, RectGrid.corner_rl, sub_self, zero_mul, add_zero]
    push_cast
    rw [abs_of_pos g.width_pos, g.xMin_sub_xMax, ← mul_reducedOffsetX g p]
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hden_ne]

/-- `T'` agrees identically with `Q' = -e * reducedOffsetX g p`. -/
theorem diffT'_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffT' g (blindComparison e r d' g p) = -e * reducedOffsetX g p := by
  unfold diffT' reducedDiff
  rw [blindComparison_vCorner, blindComparison_vCorner, blind_sub_blind,
      ← g.cornerSqDist_ll_sub_rl_eq_lu_sub_ru p, commonFactor_lu_ru, ← commonFactor_ll_rl]
  simpa [diffQ', reducedDiff, blind_sub_blind] using diffQ'_blindComparison e r d' g p

/-- `U'` agrees identically with `P' = -e * reducedOffsetY g p`. -/
theorem diffU'_blindComparison (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    diffU' g (blindComparison e r d' g p) = -e * reducedOffsetY g p := by
  unfold diffU' reducedDiff
  rw [blindComparison_vCorner, blindComparison_vCorner, blind_sub_blind,
      ← g.cornerSqDist_ll_sub_lu_eq_rl_sub_ru p, commonFactor_rl_ru, ← commonFactor_ll_lu]
  simpa [diffP', reducedDiff, blind_sub_blind] using diffP'_blindComparison e r d' g p

private lemma dvd_diffR'_of_dvd_offsets (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) {k : ℕ}
    (hkx : (k : ℤ) ∣ e * reducedOffsetX g p) (hky : (k : ℤ) ∣ e * reducedOffsetY g p) :
    (k : ℤ) ∣ diffR' g (blindComparison e r d' g p) := by
  unfold diffR' reducedDiff
  rw [blindComparison_vCorner, blindComparison_vCorner, blind_sub_blind,
      RectGrid.cornerSqDist_eq_sqDist, RectGrid.cornerSqDist_eq_sqDist, sqDist_sub_eq,
      commonFactor_ll_ru]
  set gWH : ℕ := Nat.gcd g.width.natAbs g.height.natAbs
  set g2WH : ℕ := Nat.gcd 2 gWH
  have hdw : gWH ∣ g.width.natAbs := Nat.gcd_dvd_left _ _
  have hdh : gWH ∣ g.height.natAbs := Nat.gcd_dvd_right _ _
  have hd2w : g2WH ∣ Nat.gcd 2 g.width.natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdw)
  have hd2h : g2WH ∣ Nat.gcd 2 g.height.natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdh)
  rcases hdw with ⟨kw, hkw⟩
  rcases hdh with ⟨kh, hkh⟩
  rcases hd2w with ⟨kw2, hkw2⟩
  rcases hd2h with ⟨kh2, hkh2⟩
  have hw_coe : g.width = (gWH : ℤ) * (kw : ℤ) := by
    have := Int.natAbs_of_nonneg (le_of_lt g.width_pos)
    rw [← this, hkw]; push_cast; rfl
  have hh_coe : g.height = (gWH : ℤ) * (kh : ℤ) := by
    have := Int.natAbs_of_nonneg (le_of_lt g.height_pos)
    rw [← this, hkh]; push_cast; rfl
  have hden_ne : ((gWH * g2WH : ℕ) : ℤ) ≠ 0 := by
    have hp1 : 0 < gWH := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt g.width_pos))
    have hp2 : 0 < g2WH := Nat.gcd_pos_of_pos_left _ (by decide)
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hp1) (ne_of_gt hp2))
  have hnum :
      e * (((g.corner .ll).1 - (g.corner .ru).1) *
            ((g.corner .ll).1 + (g.corner .ru).1 - 2 * p.1) +
           ((g.corner .ll).2 - (g.corner .ru).2) *
            ((g.corner .ll).2 + (g.corner .ru).2 - 2 * p.2)) =
      ((gWH * g2WH : ℕ) : ℤ) *
        (-(kw : ℤ) * (kw2 : ℤ) * (e * reducedOffsetX g p) -
          (kh : ℤ) * (kh2 : ℤ) * (e * reducedOffsetY g p)) := by
    simp only [RectGrid.corner_ll, RectGrid.corner_ru]
    rw [g.xMin_sub_xMax, g.yMin_sub_yMax, ← mul_reducedOffsetX g p, ← mul_reducedOffsetY g p,
        hkw2, hkh2, hw_coe, hh_coe]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hden_ne]
  exact dvd_sub (dvd_mul_of_dvd_right hkx _) (dvd_mul_of_dvd_right hky _)

private lemma dvd_diffS'_of_dvd_offsets (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) {k : ℕ}
    (hkx : (k : ℤ) ∣ e * reducedOffsetX g p) (hky : (k : ℤ) ∣ e * reducedOffsetY g p) :
    (k : ℤ) ∣ diffS' g (blindComparison e r d' g p) := by
  unfold diffS' reducedDiff
  rw [blindComparison_vCorner, blindComparison_vCorner, blind_sub_blind,
      RectGrid.cornerSqDist_eq_sqDist, RectGrid.cornerSqDist_eq_sqDist, sqDist_sub_eq,
      commonFactor_lu_rl]
  set gWH : ℕ := Nat.gcd g.width.natAbs g.height.natAbs
  set g2WH : ℕ := Nat.gcd 2 gWH
  have hdw : gWH ∣ g.width.natAbs := Nat.gcd_dvd_left _ _
  have hdh : gWH ∣ g.height.natAbs := Nat.gcd_dvd_right _ _
  have hd2w : g2WH ∣ Nat.gcd 2 g.width.natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdw)
  have hd2h : g2WH ∣ Nat.gcd 2 g.height.natAbs :=
    Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hdh)
  rcases hdw with ⟨kw, hkw⟩
  rcases hdh with ⟨kh, hkh⟩
  rcases hd2w with ⟨kw2, hkw2⟩
  rcases hd2h with ⟨kh2, hkh2⟩
  have hw_coe : g.width = (gWH : ℤ) * (kw : ℤ) := by
    have := Int.natAbs_of_nonneg (le_of_lt g.width_pos)
    rw [← this, hkw]; push_cast; rfl
  have hh_coe : g.height = (gWH : ℤ) * (kh : ℤ) := by
    have := Int.natAbs_of_nonneg (le_of_lt g.height_pos)
    rw [← this, hkh]; push_cast; rfl
  have hden_ne : ((gWH * g2WH : ℕ) : ℤ) ≠ 0 := by
    have hp1 : 0 < gWH := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr (ne_of_gt g.width_pos))
    have hp2 : 0 < g2WH := Nat.gcd_pos_of_pos_left _ (by decide)
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (ne_of_gt hp1) (ne_of_gt hp2))
  have hnum :
      e * (((g.corner .lu).1 - (g.corner .rl).1) *
            ((g.corner .lu).1 + (g.corner .rl).1 - 2 * p.1) +
           ((g.corner .lu).2 - (g.corner .rl).2) *
            ((g.corner .lu).2 + (g.corner .rl).2 - 2 * p.2)) =
      ((gWH * g2WH : ℕ) : ℤ) *
        ((kh : ℤ) * (kh2 : ℤ) * (e * reducedOffsetY g p) -
          (kw : ℤ) * (kw2 : ℤ) * (e * reducedOffsetX g p)) := by
    simp only [RectGrid.corner_lu, RectGrid.corner_rl]
    have haddy : g.yMax + g.yMin - 2 * p.2 = g.yMin + g.yMax - 2 * p.2 := by ring
    rw [g.xMin_sub_xMax, ← g.height_eq_sub, haddy, ← mul_reducedOffsetX g p,
        ← mul_reducedOffsetY g p, hkw2, hkh2, hw_coe, hh_coe]
    push_cast
    ring
  rw [hnum, Int.mul_ediv_cancel_left _ hden_ne]
  exact dvd_sub (dvd_mul_of_dvd_right hky _) (dvd_mul_of_dvd_right hkx _)

/-- **Exact Closed Form for Blinding-Factor Recovery** (`main.tex:571-576`):
for EVERY rectangular grid `g`, driver location `p`, and blinding parameters `(e, r)`,
`GCD(P', Q', R', S', T', U') = e.natAbs * gcd(reducedOffsetX g p, reducedOffsetY g p)`. -/
theorem recoverE_eq_mul_gcd (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    recoverE g (blindComparison e r d' g p) =
      e.natAbs * Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) := by
  unfold recoverE
  set bc := blindComparison e r d' g p
  have hP' : diffP' g bc = -e * reducedOffsetY g p := diffP'_blindComparison e r d' g p
  have hQ' : diffQ' g bc = -e * reducedOffsetX g p := diffQ'_blindComparison e r d' g p
  have hT' : diffT' g bc = -e * reducedOffsetX g p := diffT'_blindComparison e r d' g p
  have hU' : diffU' g bc = -e * reducedOffsetY g p := diffU'_blindComparison e r d' g p
  set target : ℕ := e.natAbs * Int.gcd (reducedOffsetX g p) (reducedOffsetY g p)
  have hPQ : Int.gcd (diffP' g bc) (diffQ' g bc) = target := by
    rw [hP', hQ', int_gcd_mul_left, Int.natAbs_neg, Int.gcd_comm]
  have hTU : Int.gcd (diffT' g bc) (diffU' g bc) = target := by
    rw [hT', hU', int_gcd_mul_left, Int.natAbs_neg]
  have htarget_x : (target : ℤ) ∣ e * reducedOffsetX g p := by
    rw [← hPQ, hQ']
    have hd : (Int.gcd (diffP' g bc) (-e * reducedOffsetX g p) : ℤ) ∣ -e * reducedOffsetX g p :=
      Int.gcd_dvd_right _ _
    have : e * reducedOffsetX g p = -(-e * reducedOffsetX g p) := by ring
    rw [this]
    exact dvd_neg.mpr hd
  have htarget_y : (target : ℤ) ∣ e * reducedOffsetY g p := by
    rw [← hPQ, hP']
    have hd : (Int.gcd (-e * reducedOffsetY g p) (diffQ' g bc) : ℤ) ∣ -e * reducedOffsetY g p :=
      Int.gcd_dvd_left _ _
    have : e * reducedOffsetY g p = -(-e * reducedOffsetY g p) := by ring
    rw [this]
    exact dvd_neg.mpr hd
  have hR' : target ∣ (diffR' g bc).natAbs :=
    Int.natCast_dvd.mp (dvd_diffR'_of_dvd_offsets e r d' g p htarget_x htarget_y)
  have hS' : target ∣ (diffS' g bc).natAbs :=
    Int.natCast_dvd.mp (dvd_diffS'_of_dvd_offsets e r d' g p htarget_x htarget_y)
  have hRS : target ∣ Int.gcd (diffR' g bc) (diffS' g bc) :=
    Nat.dvd_gcd hR' hS'
  rw [hPQ, hTU, Nat.gcd_eq_left hRS, Nat.gcd_self]

/-- `recoverE` always returns a multiple of `e` (explaining the experimental failure mode in
Section 4.2, `main.tex:744-747`). -/
theorem e_dvd_recoverE (e r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    e.natAbs ∣ recoverE g (blindComparison e r d' g p) := by
  rw [recoverE_eq_mul_gcd e r d' g p]
  exact dvd_mul_right _ _

/-- **Exact Necessary and Sufficient Condition for Blinding Recovery**:
for `e > 0`, `recoverE` recovers `e` exactly if and only if the driver's reduced grid offsets
`reducedOffsetX g p` and `reducedOffsetY g p` are coprime. -/
theorem recoverE_eq_iff {e : ℤ} (he : 0 < e) (r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ) :
    recoverE g (blindComparison e r d' g p) = e.natAbs ↔
      Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) = 1 := by
  rw [recoverE_eq_mul_gcd]
  have he0 : 0 < e.natAbs := Int.natAbs_pos.mpr (ne_of_gt he)
  constructor
  · intro h
    have h' :
        e.natAbs * Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) = e.natAbs * 1 := by
      simpa using h
    exact Nat.eq_of_mul_eq_mul_left he0 h'
  · intro h
    rw [h, mul_one]

/-! ### Recovery of `r`, unblinding of distances, and negative-`r` error check -/

/-- Exact residual formula for `recoverR`: `rHat = r - (eHat - e) * D'`. -/
theorem recoverR_blind (eHat : ℕ) (e r d' : ℤ) :
    recoverR eHat d' (blind e r d') = r - ((eHat : ℤ) - e) * d' := by
  unfold recoverR
  rw [blind_eq_mul_add]
  ring

/-- Once `e` is recovered exactly (`eHat = e.natAbs` with `0 < e`), `recoverR` recovers `r`
exactly (`main.tex:581-583`). -/
theorem recoverR_eq {e : ℤ} (he : 0 < e) (r d' : ℤ) :
    recoverR e.natAbs d' (blind e r d') = r := by
  rw [recoverR_blind, Int.natAbs_of_nonneg (le_of_lt he), sub_self, zero_mul, sub_zero]

/-- Once `e` and `r` are recovered exactly, unblinding recovers every corner squared distance
`D_c` exactly (`main.tex:584-586`). -/
theorem recoverCornerDist_eq {e : ℤ} (he : 0 < e) (r d : ℤ) :
    recoverCornerDist e.natAbs r (blind e r d) = d := by
  unfold recoverCornerDist
  rw [blind_eq_mul_add, Int.natAbs_of_nonneg (le_of_lt he), add_sub_cancel_right]
  exact Int.mul_ediv_cancel_left d (ne_of_gt he)

/-- Complete Section 3.1 unblinding theorem: whenever the driver's reduced offsets are coprime,
the adversary deterministically recovers `e`, `r`, and all four corner squared distances
`(D_ll, D_lu, D_rl, D_ru)` from `blindComparison e r d' g p`. -/
theorem recover_all_distances {e : ℤ} (he : 0 < e) (r d' : ℤ) (g : RectGrid) (p : ℤ × ℤ)
    (hcop : Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) = 1) :
    let bc := blindComparison e r d' g p
    let eHat := recoverE g bc
    let rHat := recoverR eHat d' bc.vThreshold
    (eHat : ℤ) = e ∧ rHat = r ∧ ∀ c : Corner, recoverCornerDist eHat rHat (bc.vCorner c) =
      g.cornerSqDist p c := by
  intro bc eHat rHat
  have heHat : eHat = e.natAbs := (recoverE_eq_iff he r d' g p).mpr hcop
  have heCast : (eHat : ℤ) = e := by
    rw [heHat, Int.natAbs_of_nonneg (le_of_lt he)]
  have hrHat : rHat = r := by
    change recoverR eHat d' (blind e r d') = r
    rw [heHat]
    exact recoverR_eq he r d'
  refine ⟨heCast, hrHat, fun c => ?_⟩
  change recoverCornerDist eHat rHat (blind e r (g.cornerSqDist p c)) = g.cornerSqDist p c
  rw [heHat, hrHat]
  exact recoverCornerDist_eq he r _

/-- Remark in `main.tex:587-588`: because the SP selects a positive additive blinding integer
`r > 0`, obtaining a nonpositive (in particular negative) recovered value `rHat ≤ 0` certifies
that the recovered `eHat` is incorrect (`eHat ≠ e`). -/
theorem recoverE_ne_of_recoverR_le_zero {e r : ℤ} (hr : 0 < r) (eHat : ℕ) (d' : ℤ)
    (hbad : recoverR eHat d' (blind e r d') ≤ 0) :
    (eHat : ℤ) ≠ e := by
  intro heq
  rw [recoverR_blind, heq, sub_self, zero_mul, sub_zero] at hbad
  linarith

/-- Whenever `eHat` is a strict multiple `k * e` (`k ≥ 2`) and `(k - 1) * e * D' > r`, the
negative-`r` error check detects the failure (`recoverR < 0`). -/
theorem recoverR_lt_zero_of_strict_multiple {e r d' : ℤ} {eHat : ℕ}
    (hgt : r < ((eHat : ℤ) - e) * d') :
    recoverR eHat d' (blind e r d') < 0 := by
  rw [recoverR_blind]
  linarith

/-! ### Permutation-invariant British Flag sorted recovery (`main.tex:529, 592-594`) -/

/-- Sorted list of the four blinded corner values received in arbitrary order `v : Corner → ℤ`. -/
@[expose] def sortedBlindedCorners (v : Corner → ℤ) : List ℤ :=
  ([v .ll, v .lu, v .rl, v .ru]).mergeSort (· ≤ ·)

private lemma perm_sorted_four {m a b : ℤ} :
    List.Perm [m, m + a, m + b, m + a + b] [m, m + min a b, m + max a b, m + a + b] := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba]
    exact List.Perm.cons m (List.Perm.swap (m + b) (m + a) [m + a + b])

private lemma sorted_four_canonical {m a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    [m, m + min a b, m + max a b, m + a + b].Pairwise (· ≤ ·) := by
  have h1 : m ≤ m + min a b := by linarith [le_min ha hb]
  have h2 : m + min a b ≤ m + max a b := by linarith [min_le_max (a := a) (b := b)]
  have h3 : m + max a b ≤ m + a + b := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith
    · rw [max_eq_left hba]; linarith
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  exact ⟨⟨h1, le_trans h1 h2, le_trans (le_trans h1 h2) h3⟩,
    ⟨h2, le_trans h2 h3⟩, h3, fun _ h => False.elim h⟩

private lemma perm_cornerSqDist_canonical (g : RectGrid) (p : ℤ × ℤ) :
    let a := |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
    let b := |g.cornerSqDist p .ll - g.cornerSqDist p .lu|
    let m := min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
             min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)
    List.Perm [g.cornerSqDist p .ll, g.cornerSqDist p .lu,
               g.cornerSqDist p .rl, g.cornerSqDist p .ru]
              [m, m + a, m + b, m + a + b] := by
  dsimp only
  set x1 := (p.1 - g.xMin) ^ 2
  set x2 := (g.xMax - p.1) ^ 2
  set y1 := (p.2 - g.yMin) ^ 2
  set y2 := (g.yMax - p.2) ^ 2
  have hll : g.cornerSqDist p .ll = x1 + y1 := by
    rw [RectGrid.cornerSqDist_ll]; ring
  have hlu : g.cornerSqDist p .lu = x1 + y2 := by
    rw [RectGrid.cornerSqDist_lu]; ring
  have hrl : g.cornerSqDist p .rl = x2 + y1 := by
    rw [RectGrid.cornerSqDist_rl]; ring
  have hru : g.cornerSqDist p .ru = x2 + y2 := RectGrid.cornerSqDist_ru g p
  have ha : |x1 + y1 - (x2 + y1)| = |x1 - x2| := by congr 1; ring
  have hb : |x1 + y1 - (x1 + y2)| = |y1 - y2| := by congr 1; ring
  rw [hll, hlu, hrl, hru, ha, hb]
  rcases le_total x1 x2 with hx | hx <;> rcases le_total y1 y2 with hy | hy
  · rw [min_eq_left hx, min_eq_left hy, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr hy)]
    have e3 : x1 + y1 + -(x1 - x2) + -(y1 - y2) = x2 + y2 := by ring
    have e1 : x1 + y1 + -(x1 - x2) = x2 + y1 := by ring
    have e2 : x1 + y1 + -(y1 - y2) = x1 + y2 := by ring
    rw [e3, e1, e2]
    exact List.Perm.cons (x1 + y1) (List.Perm.swap (x2 + y1) (x1 + y2) [x2 + y2])
  · rw [min_eq_left hx, min_eq_right hy, abs_of_nonpos (sub_nonpos.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr hy)]
    have e3 : x1 + y2 + -(x1 - x2) + (y1 - y2) = x2 + y1 := by ring
    have e1 : x1 + y2 + -(x1 - x2) = x2 + y2 := by ring
    have e2 : x1 + y2 + (y1 - y2) = x1 + y1 := by ring
    rw [e3, e1, e2]
    have p1 : List.Perm [x1 + y1, x1 + y2, x2 + y1, x2 + y2]
        [x1 + y2, x1 + y1, x2 + y2, x2 + y1] :=
      (List.Perm.swap (x1 + y2) (x1 + y1) [x2 + y1, x2 + y2]).trans
        (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap (x2 + y2) (x2 + y1) [])))
    exact p1.trans (List.Perm.cons _ (List.Perm.swap (x2 + y2) (x1 + y1) [x2 + y1]))
  · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonpos (sub_nonpos.mpr hy)]
    have e3 : x2 + y1 + (x1 - x2) + -(y1 - y2) = x1 + y2 := by ring
    have e1 : x2 + y1 + (x1 - x2) = x1 + y1 := by ring
    have e2 : x2 + y1 + -(y1 - y2) = x2 + y2 := by ring
    rw [e3, e1, e2]
    have p1 : List.Perm [x1 + y1, x1 + y2, x2 + y1, x2 + y2]
        [x2 + y1, x1 + y1, x1 + y2, x2 + y2] :=
      (List.Perm.cons _ (List.Perm.swap (x2 + y1) (x1 + y2) [x2 + y2])).trans
        (List.Perm.swap (x2 + y1) (x1 + y1) [x1 + y2, x2 + y2])
    exact p1.trans (List.Perm.cons _ (List.Perm.cons _ (List.Perm.swap (x2 + y2) (x1 + y2) [])))
  · rw [min_eq_right hx, min_eq_right hy, abs_of_nonneg (sub_nonneg.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr hy)]
    have e3 : x2 + y2 + (x1 - x2) + (y1 - y2) = x1 + y1 := by ring
    have e1 : x2 + y2 + (x1 - x2) = x1 + y2 := by ring
    have e2 : x2 + y2 + (y1 - y2) = x2 + y1 := by ring
    rw [e3, e1, e2]
    have h1 : List.Perm [x1 + y1, x1 + y2, x2 + y1, x2 + y2]
        [x1 + y1, x2 + y1, x1 + y2, x2 + y2] :=
      List.Perm.cons _ (List.Perm.swap (x2 + y1) (x1 + y2) [x2 + y2])
    exact h1.trans (List.reverse_perm [x2 + y2, x1 + y2, x2 + y1, x1 + y1])

/-- Permuting the four corners via any `σ : Equiv.Perm Corner` permutes the corner-indexed list. -/
theorem list_perm_corner_equiv (σ : Equiv.Perm Corner) (f : Corner → ℤ) :
    List.Perm [f (σ .ll), f (σ .lu), f (σ .rl), f (σ .ru)] [f .ll, f .lu, f .rl, f .ru] := by
  have h1 : List.Perm (([Corner.ll, Corner.lu, Corner.rl, Corner.ru] : List Corner).map σ)
      [Corner.ll, Corner.lu, Corner.rl, Corner.ru] := by
    rw [List.perm_ext_iff_of_nodup]
    · intro c
      simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨x, _, rfl⟩
        cases σ x <;> simp
      · intro _
        refine ⟨σ.symm c, ?_, σ.apply_symm_apply c⟩
        cases σ.symm c <;> simp
    · exact List.Nodup.map σ.injective (by decide)
    · decide
  simpa only [List.map_cons, List.map_nil] using h1.map f

/-- Exact closed form for sorting the four blinded corner distances under ANY unknown permutation
`σ : Equiv.Perm Corner` (`main.tex:529, 592-594`). -/
theorem sortedBlindedCorners_perm {e : ℤ} (he : 0 < e) (r : ℤ) (g : RectGrid) (p : ℤ × ℤ)
    (σ : Equiv.Perm Corner) :
    let a := |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
    let b := |g.cornerSqDist p .ll - g.cornerSqDist p .lu|
    let m := min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
             min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)
    sortedBlindedCorners (fun c => blind e r (g.cornerSqDist p (σ c))) =
      [e * m + r, e * (m + min a b) + r, e * (m + max a b) + r, e * (m + a + b) + r] := by
  intro a b m
  unfold sortedBlindedCorners
  have hperm1 : List.Perm
      [blind e r (g.cornerSqDist p (σ .ll)), blind e r (g.cornerSqDist p (σ .lu)),
       blind e r (g.cornerSqDist p (σ .rl)), blind e r (g.cornerSqDist p (σ .ru))]
      [blind e r (g.cornerSqDist p .ll), blind e r (g.cornerSqDist p .lu),
       blind e r (g.cornerSqDist p .rl), blind e r (g.cornerSqDist p .ru)] :=
    list_perm_corner_equiv σ (fun c => blind e r (g.cornerSqDist p c))
  have hperm2 : List.Perm
      [blind e r (g.cornerSqDist p .ll), blind e r (g.cornerSqDist p .lu),
       blind e r (g.cornerSqDist p .rl), blind e r (g.cornerSqDist p .ru)]
      [e * m + r, e * (m + min a b) + r, e * (m + max a b) + r, e * (m + a + b) + r] := by
    have hmap := ((perm_cornerSqDist_canonical g p).trans perm_sorted_four).map (blind e r)
    simpa only [List.map_cons, List.map_nil, blind_eq_mul_add] using hmap
  have hperm := (List.mergeSort_perm _ (· ≤ ·)).trans (hperm1.trans hperm2)
  have hsorted1 : (([blind e r (g.cornerSqDist p (σ .ll)),
      blind e r (g.cornerSqDist p (σ .lu)),
      blind e r (g.cornerSqDist p (σ .rl)),
      blind e r (g.cornerSqDist p (σ .ru))]).mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
    simpa [decide_eq_true_iff] using
      List.pairwise_mergeSort (le := fun x y : ℤ => decide (x ≤ y))
        (fun _ _ _ h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
        (fun x y => by simp [le_total x y])
        _
  have hsorted2 :
      [e * m + r, e * (m + min a b) + r, e * (m + max a b) + r, e * (m + a + b) + r].Pairwise
        (· ≤ ·) := by
    have hbase := sorted_four_canonical (m := m) (a := a) (b := b) (abs_nonneg _) (abs_nonneg _)
    have hmono : ∀ x y : ℤ, x ≤ y → blind e r x ≤ blind e r y := by
      intro x y hxy; rw [blind_eq_mul_add, blind_eq_mul_add]; nlinarith
    simpa only [List.map_cons, List.map_nil, blind_eq_mul_add] using hbase.map (blind e r) hmono
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1 hsorted2

/-- Sorting the four unblinded corner squared distances of `p` in `g`. -/
theorem sorted_cornerSqDist_list (g : RectGrid) (p : ℤ × ℤ) :
    let a := |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
    let b := |g.cornerSqDist p .ll - g.cornerSqDist p .lu|
    let m := min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
             min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)
    ([g.cornerSqDist p .ll, g.cornerSqDist p .lu,
      g.cornerSqDist p .rl, g.cornerSqDist p .ru]).mergeSort (· ≤ ·) =
      [m, m + min a b, m + max a b, m + a + b] := by
  have h := sortedBlindedCorners_perm (e := 1) (by omega) 0 g p (Equiv.refl Corner)
  simpa only [sortedBlindedCorners, blind_eq_mul_add, one_mul, add_zero, Equiv.refl_apply] using h

/-- Blinded British Flag identity on the sorted tuple `[s₀, s₁, s₂, s₃]`: `s₀ + s₃ = s₁ + s₂`
regardless of the unknown corner permutation `σ`. -/
theorem sortedBlindedCorners_britishFlag {e : ℤ} (he : 0 < e) (r : ℤ) (g : RectGrid) (p : ℤ × ℤ)
    (σ : Equiv.Perm Corner) :
    let s := sortedBlindedCorners (fun c => blind e r (g.cornerSqDist p (σ c)))
    s.getD 0 0 + s.getD 3 0 = s.getD 1 0 + s.getD 2 0 := by
  dsimp only
  rw [sortedBlindedCorners_perm he r g p σ]
  simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have h : min |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
               |g.cornerSqDist p .ll - g.cornerSqDist p .lu| +
           max |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
               |g.cornerSqDist p .ll - g.cornerSqDist p .lu| =
           |g.cornerSqDist p .ll - g.cornerSqDist p .rl| +
           |g.cornerSqDist p .ll - g.cornerSqDist p .lu| :=
    min_add_max _ _
  nlinarith

/-- Permutation-invariant GCD blinding-factor recovery for a pair of edge factors `(f₁, f₂)` from
the sorted blinded tuple `[s₀, s₁, s₂, s₃]`. -/
@[expose] def recoverEFromSorted (f₁ f₂ : ℕ) (v : Corner → ℤ) : ℕ :=
  let s := sortedBlindedCorners v
  let d₁ := s.getD 1 0 - s.getD 0 0
  let d₂ := s.getD 2 0 - s.getD 0 0
  Int.gcd (d₁ / (f₁ : ℤ)) (d₂ / (f₂ : ℤ))

/-- Evaluation of `recoverEFromSorted` when the sorted corner values are known explicitly. -/
theorem recoverEFromSorted_of_sorted {f₁ f₂ : ℕ} {v : Corner → ℤ} {s₀ s₁ s₂ s₃ : ℤ}
    (hs : sortedBlindedCorners v = [s₀, s₁, s₂, s₃]) :
    recoverEFromSorted f₁ f₂ v =
      Int.gcd ((s₁ - s₀) / (f₁ : ℤ)) ((s₂ - s₀) / (f₂ : ℤ)) := by
  unfold recoverEFromSorted
  rw [hs]
  rfl

/-- Permutation-invariant recovery of `e` on ANY rectangular grid (two-axis trial):
for any unknown corner permutation `σ`, at least one of the two axis assignments
`(fW, fH)` or `(fH, fW)` recovers `e.natAbs * gcd(reducedOffsetX g p, reducedOffsetY g p)`. -/
theorem recoverEFromSorted_eq_mul_gcd {e : ℤ} (he : 0 < e) (r : ℤ) (g : RectGrid) (p : ℤ × ℤ)
    (σ : Equiv.Perm Corner) :
    let fW := g.width.natAbs * Nat.gcd 2 g.width.natAbs
    let fH := g.height.natAbs * Nat.gcd 2 g.height.natAbs
    let v := fun c => blind e r (g.cornerSqDist p (σ c))
    recoverEFromSorted fW fH v = e.natAbs * Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) ∨
    recoverEFromSorted fH fW v = e.natAbs * Int.gcd (reducedOffsetX g p) (reducedOffsetY g p) := by
  intro fW fH v
  set a := |g.cornerSqDist p .ll - g.cornerSqDist p .rl|
  set b := |g.cornerSqDist p .ll - g.cornerSqDist p .lu|
  have ha_eq : a = (fW : ℤ) * |reducedOffsetX g p| := by
    have hdiff : g.cornerSqDist p .ll - g.cornerSqDist p .rl =
        -(fW : ℤ) * reducedOffsetX g p := by
      rw [RectGrid.cornerSqDist_eq_sqDist, RectGrid.cornerSqDist_eq_sqDist, sqDist_sub_eq]
      simp only [RectGrid.corner_ll, RectGrid.corner_rl, sub_self, zero_mul, add_zero]
      rw [g.xMin_sub_xMax, ← mul_reducedOffsetX g p]
      dsimp only [fW]
      push_cast
      rw [abs_of_pos g.width_pos]
      ring
    have hfW : (0 : ℤ) ≤ (fW : ℤ) := Nat.cast_nonneg _
    rw [show a = |-(fW : ℤ) * reducedOffsetX g p| from congrArg abs hdiff,
        abs_mul, abs_neg, abs_of_nonneg hfW]
  have hb_eq : b = (fH : ℤ) * |reducedOffsetY g p| := by
    have hdiff : g.cornerSqDist p .ll - g.cornerSqDist p .lu =
        -(fH : ℤ) * reducedOffsetY g p := by
      rw [RectGrid.cornerSqDist_eq_sqDist, RectGrid.cornerSqDist_eq_sqDist, sqDist_sub_eq]
      simp only [RectGrid.corner_ll, RectGrid.corner_lu, sub_self, zero_mul, zero_add]
      rw [g.yMin_sub_yMax, ← mul_reducedOffsetY g p]
      dsimp only [fH]
      push_cast
      rw [abs_of_pos g.height_pos]
      ring
    have hfH : (0 : ℤ) ≤ (fH : ℤ) := Nat.cast_nonneg _
    rw [show b = |-(fH : ℤ) * reducedOffsetY g p| from congrArg abs hdiff,
        abs_mul, abs_neg, abs_of_nonneg hfH]
  have hfW_ne : (fW : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
    (Int.natAbs_ne_zero.mpr (ne_of_gt g.width_pos))
    (ne_of_gt (Nat.gcd_pos_of_pos_left _ (by decide))))
  have hfH_ne : (fH : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero
    (Int.natAbs_ne_zero.mpr (ne_of_gt g.height_pos))
    (ne_of_gt (Nat.gcd_pos_of_pos_left _ (by decide))))
  rcases le_total a b with hab | hba
  · left
    unfold recoverEFromSorted
    rw [sortedBlindedCorners_perm he r g p σ]
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [min_eq_left hab, max_eq_right hab]
    have hd1 : e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
        min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2) + a) + r -
        (e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
          min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)) + r) =
        (fW : ℤ) * (e * |reducedOffsetX g p|) := by
      rw [ha_eq]; ring
    have hd2 : e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
        min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2) + b) + r -
        (e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
          min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)) + r) =
        (fH : ℤ) * (e * |reducedOffsetY g p|) := by
      rw [hb_eq]; ring
    rw [hd1, hd2, Int.mul_ediv_cancel_left _ hfW_ne, Int.mul_ediv_cancel_left _ hfH_ne,
        int_gcd_mul_left]
    simp [Int.gcd, Int.natAbs_abs]
  · right
    unfold recoverEFromSorted
    rw [sortedBlindedCorners_perm he r g p σ]
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    rw [min_eq_right hba, max_eq_left hba]
    have hd1 : e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
        min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2) + b) + r -
        (e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
          min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)) + r) =
        (fH : ℤ) * (e * |reducedOffsetY g p|) := by
      rw [hb_eq]; ring
    have hd2 : e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
        min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2) + a) + r -
        (e * (min ((p.1 - g.xMin) ^ 2) ((g.xMax - p.1) ^ 2) +
          min ((p.2 - g.yMin) ^ 2) ((g.yMax - p.2) ^ 2)) + r) =
        (fW : ℤ) * (e * |reducedOffsetX g p|) := by
      rw [ha_eq]; ring
    rw [hd1, hd2, Int.mul_ediv_cancel_left _ hfH_ne, Int.mul_ediv_cancel_left _ hfW_ne,
        int_gcd_mul_left, Int.gcd_comm]
    simp [Int.gcd, Int.natAbs_abs]

/-! ### Formalization Notes counterexamples (`main.tex:573` and `main.tex:576`) -/

/-- Literal Eq. (7) (`main.tex:573`) writes `P' = (e * P) / commonFactor`, multiplying `P` by a
second factor of `e`. Under that literal formula, `GCD(P', Q', R', S', T', U')` produces `e^2`
rather than `e` whenever `e > 1` and the reduced offsets are coprime. -/
theorem literal_eq7_extra_e_counterexample :
    let g : RectGrid := ⟨0, 2, 0, 3, by omega, by omega⟩
    let p : ℤ × ℤ := (0, 0)
    let e : ℤ := 2
    let r : ℤ := 5
    let bc := blindComparison e r 10 g p
    let litP' := (e * diffP bc) / (commonFactor (g.corner .ll) (g.corner .lu) : ℤ)
    let litQ' := (e * diffQ bc) / (commonFactor (g.corner .ll) (g.corner .rl) : ℤ)
    let litR' := (e * diffR bc) / (commonFactor (g.corner .ll) (g.corner .ru) : ℤ)
    let litS' := (e * diffS bc) / (commonFactor (g.corner .lu) (g.corner .rl) : ℤ)
    let litT' := (e * diffT bc) / (commonFactor (g.corner .lu) (g.corner .ru) : ℤ)
    let litU' := (e * diffU bc) / (commonFactor (g.corner .rl) (g.corner .ru) : ℤ)
    g.Contains p ∧ 0 < e ∧ 0 < r ∧
    Nat.gcd (Nat.gcd (Int.gcd litP' litQ') (Int.gcd litR' litS')) (Int.gcd litT' litU') = 4 ∧
    Nat.gcd (Nat.gcd (Int.gcd litP' litQ') (Int.gcd litR' litS')) (Int.gcd litT' litU') ≠
      e.natAbs := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩ <;> decide

/-- Counterexample to the unqualified statement at `main.tex:576` ("Finally, `GCD(P', Q', R', S',
T', U')` gives the value of `e`"): even after correcting the numerator of Eq. (7) from `e · P` to
`P`, a driver with non-coprime reduced offsets yields a strict multiple of `e` (matching the
failure cases reported in Section 4.2, `main.tex:744-747`). -/
theorem gcd_prime_strict_multiple_counterexample :
    let g : RectGrid := ⟨0, 4, 0, 6, by omega, by omega⟩
    let p : ℤ × ℤ := (0, 1)
    let e : ℤ := 7
    let r : ℤ := 13
    g.Contains p ∧ 0 < e ∧ 0 < r ∧
    recoverE g (blindComparison e r 100 g p) = 14 ∧
    recoverE g (blindComparison e r 100 g p) ≠ e.natAbs := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩ <;> decide

end Papers.arxiv_2210_13263
