module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eve Vidalis, "A Combinatorial Proof of
   Buryak-Feigin-Nakajima", arXiv:2208.09310v2, https://arxiv.org/abs/2208.09310, DOI:
   https://doi.org/10.37236/11489. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Inv
public import Papers.arxiv_2208_09310.GlaisherSeries

import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Arm–Leg Ratio Statistics $h^+_{x, c}$, $h^-_{x, c}$, and Rational-Equidistribution Reductions

Formalizes §3.1 and Proposition 3.4 of §3.2 of Eve Vidalis, *A Combinatorial Proof of
Buryak-Feigin-Nakajima* (`arXiv:2208.09310v2`): the extended-real arm–leg ratio statistics
$h^+_{x, c}(\lambda)$ and $h^-_{x, c}(\lambda)$ on $[0, \infty]$ (`ℝ≥0∞`), boundary evaluations at
$0$ and $\infty$ via $\lambda^{c*}_\square$ and partition conjugation, finite sets of critical
rationals $C(n)$ and open-interval constancy, and the reduction of the generating-series theorem to
positive-rational equidistribution on each graded piece $\mathrm{Par}^c_\mu \cap \mathrm{Par}(n)$.

## Main declarations

- `hPlusCells`, `hPlus`, `hPlus_eq_card_filter`, `hMinusCells`, `hMinus`, `hMinus_eq_card_filter`,
  `mem_hPlusCells_ofReal_iff`, `mem_hMinusCells_ofReal_iff`, `hPlus_ofReal_eq_card_filter`,
  `hMinus_ofReal_eq_card_filter`, `mem_hPlusCells_div_iff`, `mem_hMinusCells_div_iff`,
  `ennreal_ofReal_ratCast_eq_div`: arm–leg ratio statistics on `ℝ≥0∞` and rational/real bridges.
- `hPlus_zero_eq_divCParts`, `hMinus_eq_hPlus_transpose_inv`, `hPlus_eq_hMinus_transpose_inv`,
  `hMinus_top_eq_divCParts_transpose`, `hPlus_top`, `hMinus_zero`: boundary evaluations and
  conjugation duality.
- `criticalRationals`, `hPlus_eq_hMinus_of_disjoint_criticalRationals`,
  `hPlus_eq_of_mem_Ioo_of_disjoint_criticalRationals`,
  `hMinus_eq_of_mem_Ioo_of_disjoint_criticalRationals`,
  `hPlus_and_hMinus_eq_of_disjoint_criticalRationals`: critical rationals $C(n)$ and interval
  constancy.
- `rat_equidist_parCoreFinset_iff_coprime`, `forall_nat_rat_equidist_parCoreFinset_iff_coprime`,
  `sum_parCoreFinset_pow_hPlus_eq_divCParts`, `sum_parCoreFinset_pow_hMinus_eq_divCParts`,
  `tsum_parCore_hPlus_of_rat_equidist`, `tsum_parCore_hMinus_of_rat_equidist`,
  `tsum_parCore_hPlus_and_hMinus_of_rat_equidist`: Proposition 3.4 reductions to rational
  equidistribution.

## Source correspondence (`A_Combinatorial_Proof_of_Buryak-Feigin-Nakajima.tex`, §§3.1–3.2)

- Unlabelled Def & boundary remarks (1065–1075): `hPlusCells`, `hPlus`, `hMinusCells`, `hMinus`,
  `hPlus_zero_eq_divCParts`, `hMinus_top_eq_divCParts_transpose`, `hPlus_top`, `hMinus_zero`.
- Prop `4to3` & critical-rational interval decomposition (1089–1106): `criticalRationals`,
  `hPlus_eq_hMinus_of_disjoint_criticalRationals`,
  `hPlus_eq_of_mem_Ioo_of_disjoint_criticalRationals`,
  `hMinus_eq_of_mem_Ioo_of_disjoint_criticalRationals`,
  `hPlus_and_hMinus_eq_of_disjoint_criticalRationals`, `rat_equidist_parCoreFinset_iff_coprime`,
  `forall_nat_rat_equidist_parCoreFinset_iff_coprime`, `sum_parCoreFinset_pow_hPlus_eq_divCParts`,
  `sum_parCoreFinset_pow_hMinus_eq_divCParts`, `tsum_parCore_hPlus_of_rat_equidist`,
  `tsum_parCore_hMinus_of_rat_equidist`, `tsum_parCore_hPlus_and_hMinus_of_rat_equidist`.

-/

public section
open PowerSeries
open scoped BigOperators ENNReal Finset PowerSeries.WithPiTopology

namespace Papers.arxiv_2208_09310
open YoungDiagram

/-! ### Extended-real arm–leg ratio statistics $h^+_{x, c}(\lambda)$ and $h^-_{x, c}(\lambda)$ -/

/-- Finite set of boxes `b ∈ lam.cells` contributing to $h^+_{x, c}(\lambda)$, i.e., boxes with
`c ∣ lam.hookLength b` and $\frac{a(\square)}{l(\square) + 1} \le x <
\frac{a(\square) + 1}{l(\square)}$ in `ℝ≥0∞` (where zero leg length gives upper bound `⊤`). -/
noncomputable def hPlusCells (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  let _ := Classical.propDecidable
  {b ∈ lam.cells | c ∣ lam.hookLength b ∧
    ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) ≤ x ∧
    x < ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)}

/-- Finite set of boxes `b ∈ lam.cells` contributing to $h^-_{x, c}(\lambda)$, i.e., boxes with
`c ∣ lam.hookLength b` and $\frac{a(\square)}{l(\square) + 1} < x \le
\frac{a(\square) + 1}{l(\square)}$ in `ℝ≥0∞` (where zero leg length gives upper bound `⊤`). -/
noncomputable def hMinusCells (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) : Finset (ℕ × ℕ) :=
  let _ := Classical.propDecidable
  {b ∈ lam.cells | c ∣ lam.hookLength b ∧
    ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) < x ∧
    x ≤ ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)}

@[simp, grind =] theorem mem_hPlusCells_iff {x : ℝ≥0∞} {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} :
    b ∈ hPlusCells x c lam ↔ b ∈ lam.cells ∧ c ∣ lam.hookLength b ∧
      ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) ≤ x ∧
      x < ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞) := by
  classical simp [hPlusCells]

@[simp, grind =] theorem mem_hMinusCells_iff {x : ℝ≥0∞} {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} :
    b ∈ hMinusCells x c lam ↔ b ∈ lam.cells ∧ c ∣ lam.hookLength b ∧
      ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) < x ∧
      x ≤ ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞) := by
  classical simp [hMinusCells]

/-- Arm–leg ratio partition statistic $h^+_{x, c}(\lambda)$ on `ℝ≥0∞` counting boxes `b ∈ lam.cells`
with `c ∣ lam.hookLength b` and $\frac{a(\square)}{l(\square) + 1} \le x <
\frac{a(\square) + 1}{l(\square)}$. -/
noncomputable def hPlus (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) : ℕ := (hPlusCells x c lam).card

theorem hPlus_def (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) :
    hPlus x c lam = (hPlusCells x c lam).card := by rfl

/-- Direct `Finset.filter` formula for $h^+_{x, c}(\lambda)$ over `lam.cells`. -/
theorem hPlus_eq_card_filter (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) :
    hPlus x c lam =
      let _ := Classical.propDecidable
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) ≤ x ∧
        x < ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)} := by rfl

/-- Arm–leg ratio partition statistic $h^-_{x, c}(\lambda)$ on `ℝ≥0∞` counting boxes `b ∈ lam.cells`
with `c ∣ lam.hookLength b` and $\frac{a(\square)}{l(\square) + 1} < x \le
\frac{a(\square) + 1}{l(\square)}$. -/
noncomputable def hMinus (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) : ℕ := (hMinusCells x c lam).card

theorem hMinus_def (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) :
    hMinus x c lam = (hMinusCells x c lam).card := by rfl

/-- Direct `Finset.filter` formula for $h^-_{x, c}(\lambda)$ over `lam.cells`. -/
theorem hMinus_eq_card_filter (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) :
    hMinus x c lam =
      let _ := Classical.propDecidable
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) < x ∧
        x ≤ ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)} := by rfl

@[simp, grind =] theorem hPlusCells_bot (x : ℝ≥0∞) (c : ℕ) :
    hPlusCells x c (⊥ : YoungDiagram) = ∅ := by ext b; simp
@[simp, grind =] theorem hMinusCells_bot (x : ℝ≥0∞) (c : ℕ) :
    hMinusCells x c (⊥ : YoungDiagram) = ∅ := by ext b; simp
@[simp, grind =] theorem hPlus_bot (x : ℝ≥0∞) (c : ℕ) : hPlus x c (⊥ : YoungDiagram) = 0 := by
  simp [hPlus_def]
@[simp, grind =] theorem hMinus_bot (x : ℝ≥0∞) (c : ℕ) : hMinus x c (⊥ : YoungDiagram) = 0 := by
  simp [hMinus_def]
@[simp, grind =] theorem hPlusCells_top (c : ℕ) (lam : YoungDiagram) :
    hPlusCells ⊤ c lam = ∅ := by ext b; simp

/-- At $x = \infty$ (`⊤`), $h^+_{\infty, c}(\lambda) = 0$ since no value in `ℝ≥0∞` exceeds `⊤`. -/
@[simp, grind =] theorem hPlus_top (c : ℕ) (lam : YoungDiagram) : hPlus ⊤ c lam = 0 := by
  simp [hPlus_def]

@[simp, grind =] theorem hMinusCells_zero (c : ℕ) (lam : YoungDiagram) :
    hMinusCells 0 c lam = ∅ := by ext b; simp

/-- At $x = 0$, $h^-_{0, c}(\lambda) = 0$ since no value in `ℝ≥0∞` is strictly less than `0`. -/
@[simp, grind =] theorem hMinus_zero (c : ℕ) (lam : YoungDiagram) : hMinus 0 c lam = 0 := by
  simp [hMinus_def]

private theorem ennreal_natCast_div_le_div_iff {a b r s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) ≤ ((r : ℝ≥0∞) / (s : ℝ≥0∞)) ↔ s * a ≤ r * b := by
  have hb0 : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hs0 : (s : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  rw [ENNReal.div_le_iff hb0 (ENNReal.natCast_ne_top b), div_eq_mul_inv, mul_right_comm,
    ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl (ENNReal.natCast_ne_top s))]
  norm_cast; rw [mul_comm]

private theorem ennreal_natCast_div_lt_div_iff {a b r s : ℕ} (hb : 0 < b) (hs : 0 < s) :
    ((a : ℝ≥0∞) / (b : ℝ≥0∞)) < ((r : ℝ≥0∞) / (s : ℝ≥0∞)) ↔ s * a < r * b := by
  rw [← not_le, ennreal_natCast_div_le_div_iff hs hb, not_le]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem ennreal_natCast_div_lt_succ_div_iff {r s a l : ℕ} (hs : 0 < s) :
    ((r : ℝ≥0∞) / (s : ℝ≥0∞)) < (((a + 1 : ℕ) : ℝ≥0∞) / (l : ℝ≥0∞)) ↔ r * l < s * (a + 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)), mul_zero]
    exact ⟨fun _ ↦ Nat.mul_pos hs (Nat.succ_pos a),
      fun _ ↦ ENNReal.div_lt_top (ENNReal.natCast_ne_top r) (Nat.cast_ne_zero.mpr hs.ne')⟩
  · rw [ennreal_natCast_div_lt_div_iff hs hl, mul_comm l r, mul_comm (a + 1) s]

private theorem ennreal_natCast_div_le_succ_div_iff {r s a l : ℕ} (hs : 0 < s) :
    ((r : ℝ≥0∞) / (s : ℝ≥0∞)) ≤ (((a + 1 : ℕ) : ℝ≥0∞) / (l : ℝ≥0∞)) ↔ r * l ≤ s * (a + 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)), mul_zero]
    exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ le_top⟩
  · rw [ennreal_natCast_div_le_div_iff hs hl, mul_comm l r, mul_comm (a + 1) s]

/-- Characterization of `hPlusCells` at `(r : ℝ≥0∞) / (s : ℝ≥0∞)` (`0 < s`) via `ℕ` inequalities. -/
theorem mem_hPlusCells_div_iff {r s : ℕ} (hs : 0 < s) {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} :
    b ∈ hPlusCells ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam ↔
      b ∈ lam.cells ∧ c ∣ lam.hookLength b ∧
        s * lam.armLength b ≤ r * (lam.legLength b + 1) ∧
        r * lam.legLength b < s * (lam.armLength b + 1) := by
  rw [mem_hPlusCells_iff, ennreal_natCast_div_le_div_iff (Nat.succ_pos _) hs,
    ennreal_natCast_div_lt_succ_div_iff hs]

/-- Characterization of `hMinusCells` at `(r : ℝ≥0∞) / (s : ℝ≥0∞)` (`0 < s`) via `ℕ`
inequalities. -/
theorem mem_hMinusCells_div_iff {r s : ℕ} (hs : 0 < s) {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} :
    b ∈ hMinusCells ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam ↔
      b ∈ lam.cells ∧ c ∣ lam.hookLength b ∧
        s * lam.armLength b < r * (lam.legLength b + 1) ∧
        r * lam.legLength b ≤ s * (lam.armLength b + 1) := by
  rw [mem_hMinusCells_iff, ennreal_natCast_div_lt_div_iff (Nat.succ_pos _) hs,
    ennreal_natCast_div_le_succ_div_iff hs]

/-- Computable `Finset.filter` formula for `lam.hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c` when `0 < s`. -/
theorem hPlus_div_eq_card_filter {r s : ℕ} (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) :
    hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        s * lam.armLength b ≤ r * (lam.legLength b + 1) ∧
        r * lam.legLength b < s * (lam.armLength b + 1)} := by
  rw [hPlus_def]; congr 1; ext b; simp [mem_hPlusCells_div_iff hs]

/-- Computable `Finset.filter` formula for `lam.hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c` when `0 < s`. -/
theorem hMinus_div_eq_card_filter {r s : ℕ} (hs : 0 < s) (c : ℕ) (lam : YoungDiagram) :
    hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam =
      #{b ∈ lam.cells | c ∣ lam.hookLength b ∧
        s * lam.armLength b < r * (lam.legLength b + 1) ∧
        r * lam.legLength b ≤ s * (lam.armLength b + 1)} := by
  rw [hMinus_def]; congr 1; ext b; simp [mem_hMinusCells_div_iff hs]

/-- Characterization of `hPlusCells` at `ENNReal.ofReal x` for `x : ℝ` (`0 ≤ x`), guarding zero leg
length in real division. -/
theorem mem_hPlusCells_ofReal_iff {x : ℝ} (hx : 0 ≤ x) {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} :
    b ∈ hPlusCells (ENNReal.ofReal x) c lam ↔
      b ∈ lam.cells ∧ c ∣ lam.hookLength b ∧
        (lam.armLength b : ℝ) / (lam.legLength b + 1 : ℝ) ≤ x ∧
        (lam.legLength b = 0 ∨ x < (lam.armLength b + 1 : ℝ) / (lam.legLength b : ℝ)) := by
  rw [mem_hPlusCells_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← ENNReal.ofReal_natCast (lam.armLength b), ← ENNReal.ofReal_natCast (lam.legLength b + 1),
      ← ENNReal.ofReal_div_of_pos (by positivity), Nat.cast_add, Nat.cast_one,
      ENNReal.ofReal_le_ofReal_iff hx]
  · rcases Nat.eq_zero_or_pos (lam.legLength b) with hl0 | hlpos
    · rw [hl0, Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ENNReal.ofReal_lt_top⟩
    · have hlR : (0 : ℝ) < (lam.legLength b : ℝ) := Nat.cast_pos.mpr hlpos
      rw [← ENNReal.ofReal_natCast (lam.armLength b + 1),
        ← ENNReal.ofReal_natCast (lam.legLength b), ← ENNReal.ofReal_div_of_pos hlR,
        ENNReal.ofReal_lt_ofReal_iff (div_pos (by positivity) hlR), Nat.cast_add, Nat.cast_one]
      exact ⟨Or.inr, fun h ↦ h.resolve_left hlpos.ne'⟩

/-- Characterization of `hMinusCells` at `ENNReal.ofReal x` for `x : ℝ`, guarding zero leg length
in real division. -/
theorem mem_hMinusCells_ofReal_iff {x : ℝ} {c : ℕ} {lam : YoungDiagram} {b : ℕ × ℕ} :
    b ∈ hMinusCells (ENNReal.ofReal x) c lam ↔
      b ∈ lam.cells ∧ c ∣ lam.hookLength b ∧
        (lam.armLength b : ℝ) / (lam.legLength b + 1 : ℝ) < x ∧
        (lam.legLength b = 0 ∨ x ≤ (lam.armLength b + 1 : ℝ) / (lam.legLength b : ℝ)) := by
  rw [mem_hMinusCells_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr ?_ ?_
  · rw [← ENNReal.ofReal_natCast (lam.armLength b), ← ENNReal.ofReal_natCast (lam.legLength b + 1),
      ← ENNReal.ofReal_div_of_pos (by positivity), Nat.cast_add, Nat.cast_one,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)]
  · rcases Nat.eq_zero_or_pos (lam.legLength b) with hl0 | hlpos
    · rw [hl0, Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ le_top⟩
    · have hlR : (0 : ℝ) < (lam.legLength b : ℝ) := Nat.cast_pos.mpr hlpos
      rw [← ENNReal.ofReal_natCast (lam.armLength b + 1),
        ← ENNReal.ofReal_natCast (lam.legLength b), ← ENNReal.ofReal_div_of_pos hlR,
        ENNReal.ofReal_le_ofReal_iff (by positivity), Nat.cast_add, Nat.cast_one]
      exact ⟨Or.inr, fun h ↦ h.resolve_left hlpos.ne'⟩

/-- Division-free real characterization of `lam.hPlus (ENNReal.ofReal x) c` for `0 ≤ x`. -/
theorem hPlus_ofReal_eq_card_filter {x : ℝ} (hx : 0 ≤ x) (c : ℕ) (lam : YoungDiagram) :
    hPlus (ENNReal.ofReal x) c lam =
      (@Finset.filter _ (fun b ↦ c ∣ lam.hookLength b ∧
        (lam.armLength b : ℝ) ≤ x * (lam.legLength b + 1 : ℝ) ∧
        x * (lam.legLength b : ℝ) < (lam.armLength b + 1 : ℝ))
        (fun _ ↦ Classical.propDecidable _) lam.cells).card := by
  rw [hPlus_def]
  refine Finset.card_bij (fun b _ ↦ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ h) (fun b hb ↦ ⟨b, ?_, rfl⟩)
  · rw [mem_hPlusCells_ofReal_iff hx] at hb
    rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
    refine ⟨hb.1, hb.2.1, (div_le_iff₀ (by positivity)).mp hb.2.2.1, ?_⟩
    rcases Nat.eq_zero_or_pos (lam.legLength b) with hl0 | hlpos
    · rw [hl0, Nat.cast_zero, mul_zero]; positivity
    · exact (lt_div_iff₀ (Nat.cast_pos.mpr hlpos)).mp (hb.2.2.2.resolve_left hlpos.ne')
  · rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)] at hb
    rw [mem_hPlusCells_ofReal_iff hx]
    refine ⟨hb.1, hb.2.1, (div_le_iff₀ (by positivity)).mpr hb.2.2.1, ?_⟩
    rcases Nat.eq_zero_or_pos (lam.legLength b) with hl0 | hlpos
    · exact Or.inl hl0
    · exact Or.inr ((lt_div_iff₀ (Nat.cast_pos.mpr hlpos)).mpr hb.2.2.2)

/-- Division-free real characterization of `lam.hMinus (ENNReal.ofReal x) c` for `x : ℝ`. -/
theorem hMinus_ofReal_eq_card_filter (x : ℝ) (c : ℕ) (lam : YoungDiagram) :
    hMinus (ENNReal.ofReal x) c lam =
      (@Finset.filter _ (fun b ↦ c ∣ lam.hookLength b ∧
        (lam.armLength b : ℝ) < x * (lam.legLength b + 1 : ℝ) ∧
        x * (lam.legLength b : ℝ) ≤ (lam.armLength b + 1 : ℝ))
        (fun _ ↦ Classical.propDecidable _) lam.cells).card := by
  rw [hMinus_def]
  refine Finset.card_bij (fun b _ ↦ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ h) (fun b hb ↦ ⟨b, ?_, rfl⟩)
  · rw [mem_hMinusCells_ofReal_iff] at hb
    rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)]
    refine ⟨hb.1, hb.2.1, (div_lt_iff₀ (by positivity)).mp hb.2.2.1, ?_⟩
    rcases Nat.eq_zero_or_pos (lam.legLength b) with hl0 | hlpos
    · rw [hl0, Nat.cast_zero, mul_zero]; linarith
    · exact (le_div_iff₀ (Nat.cast_pos.mpr hlpos)).mp (hb.2.2.2.resolve_left hlpos.ne')
  · rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.propDecidable _)] at hb
    rw [mem_hMinusCells_ofReal_iff]
    refine ⟨hb.1, hb.2.1, (div_lt_iff₀ (by positivity)).mpr hb.2.2.1, ?_⟩
    rcases Nat.eq_zero_or_pos (lam.legLength b) with hl0 | hlpos
    · exact Or.inl hl0
    · exact Or.inr ((le_div_iff₀ (Nat.cast_pos.mpr hlpos)).mpr hb.2.2.2)

/-- Every non-negative rational `q : ℚ` embeds into `ℝ≥0∞` via `ENNReal.ofReal (q : ℝ)` as the
lowest-terms ratio `(q.num.natAbs : ℝ≥0∞) / (q.den : ℝ≥0∞)`. -/
theorem ennreal_ofReal_ratCast_eq_div {q : ℚ} (hq : 0 ≤ q) :
    ENNReal.ofReal (q : ℝ) = (q.num.natAbs : ℝ≥0∞) / (q.den : ℝ≥0∞) := by
  have hnum : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)).symm
  have hcast : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    conv_lhs => rw [Rat.cast_def, hnum, Int.cast_natCast]
  rw [hcast, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr q.den_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast]

/-- At $x = 0$, $h^+_{0, c}(\lambda)$ coincides with $\lambda^{c*}_\square$
(`divCParts`). -/
theorem hPlus_zero_eq_divCParts (c : ℕ) (lam : YoungDiagram) :
    hPlus 0 c lam = divCParts c lam := by
  have h0 : (0 : ℝ≥0∞) = (0 : ℕ) / (1 : ℕ) := by simp
  rw [h0, hPlus_div_eq_card_filter Nat.zero_lt_one,
    divCParts_eq_card_cells_armLength_zero_dvd_legLength_succ]
  refine congrArg Finset.card (Finset.filter_congr fun b _ ↦ ?_)
  rw [hookLength_def]
  exact ⟨fun ⟨hdvd, ha, _⟩ ↦ by have ha0 : lam.armLength b = 0 := by omega
                                rw [ha0, zero_add] at hdvd; exact ⟨ha0, hdvd⟩,
    fun ⟨ha, hdvd⟩ ↦ by rw [ha, zero_add]; exact ⟨hdvd, by omega, by omega⟩⟩

private theorem inv_natCast_div_eq {a b : ℕ} (hab : b ≠ 0 ∨ a ≠ 0) :
    (((a : ℝ≥0∞) / (b : ℝ≥0∞))⁻¹) = (b : ℝ≥0∞) / (a : ℝ≥0∞) :=
  ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top b))
    (hab.imp (fun hb ↦ Nat.cast_ne_zero.mpr hb) (fun ha ↦ Nat.cast_ne_zero.mpr ha))

/-- Conjugate-inversion duality: $h^-_{x, c}(\lambda) = h^+_{x^{-1}, c}(\lambda^t)$. -/
theorem hMinus_eq_hPlus_transpose_inv (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) :
    hMinus x c lam = hPlus x⁻¹ c lam.transpose := by
  rw [hMinus_def, hPlus_def, ← Finset.card_map (Equiv.prodComm ℕ ℕ).toEmbedding]
  congr 1; ext b
  simp only [Finset.mem_map_equiv, Equiv.prodComm_symm, Equiv.prodComm_apply, mem_hMinusCells_iff,
    mem_hPlusCells_iff, mem_cells, mem_transpose, hookLength_transpose, armLength_transpose,
    legLength_transpose]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← ENNReal.inv_lt_inv, inv_natCast_div_eq (Or.inl (Nat.succ_ne_zero _)),
    ← ENNReal.inv_le_inv, inv_natCast_div_eq (Or.inr (Nat.succ_ne_zero _)), and_comm]

/-- Conjugate-inversion duality: $h^+_{x, c}(\lambda) = h^-_{x^{-1}, c}(\lambda^t)$. -/
theorem hPlus_eq_hMinus_transpose_inv (x : ℝ≥0∞) (c : ℕ) (lam : YoungDiagram) :
    hPlus x c lam = hMinus x⁻¹ c lam.transpose := by
  rw [hMinus_eq_hPlus_transpose_inv, transpose_transpose, inv_inv]

/-- At $x = \infty$ (`⊤`), $h^-_{\infty, c}(\lambda) = \bar{\lambda}^{c*}_\square$, where
$\bar{\lambda} = \lambda^t$ is the conjugate Young diagram. -/
theorem hMinus_top_eq_divCParts_transpose (c : ℕ) (lam : YoungDiagram) :
    hMinus ⊤ c lam = divCParts c lam.transpose := by
  rw [hMinus_eq_hPlus_transpose_inv, ENNReal.inv_top, hPlus_zero_eq_divCParts]

/-! ### Critical rationals $C(n)$, open-interval constancy, and reduction to rational ratios -/

/-- The finite set $C(n) \subseteq [0, \infty]$ (`ℝ≥0∞`) of critical rationals for partitions of
size `n` with respect to hook divisor `c`, containing `0`, `⊤`, and all arm–leg boundary ratios
$\frac{a(\square)}{l(\square) + 1}$ and $\frac{a(\square) + 1}{l(\square)}$ over all
`p : n.Partition` and `b ∈ (ofPartition p).cells` with `c ∣ (ofPartition p).hookLength b`. -/
noncomputable def criticalRationals (c n : ℕ) : Finset ℝ≥0∞ :=
  let _ := Classical.propDecidable
  insert 0 <| insert ⊤ <|
    (Finset.univ : Finset n.Partition).biUnion fun p ↦
      let lam := ofPartition p
      ({b ∈ lam.cells | c ∣ lam.hookLength b}).biUnion fun b ↦
        {((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞),
         ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)}

theorem criticalRationals_def (c n : ℕ) :
    criticalRationals c n =
      let _ := Classical.propDecidable
      insert 0 (insert ⊤ ((Finset.univ : Finset n.Partition).biUnion fun p ↦
        let lam := ofPartition p
        ({b ∈ lam.cells | c ∣ lam.hookLength b}).biUnion fun b ↦
          {((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞),
           ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞)})) := by rfl

@[simp] theorem zero_mem_criticalRationals (c n : ℕ) : (0 : ℝ≥0∞) ∈ criticalRationals c n := by
  classical simp [criticalRationals]
@[simp] theorem top_mem_criticalRationals (c n : ℕ) : (⊤ : ℝ≥0∞) ∈ criticalRationals c n := by
  classical simp [criticalRationals]

/-- Membership characterization for `criticalRationals c n`. -/
theorem mem_criticalRationals_iff {c n : ℕ} {z : ℝ≥0∞} :
    z ∈ criticalRationals c n ↔
      z = 0 ∨ z = ⊤ ∨ ∃ p : n.Partition, ∃ b ∈ (ofPartition p).cells,
        c ∣ (ofPartition p).hookLength b ∧
        (z = (((ofPartition p).armLength b : ℕ) : ℝ≥0∞) /
              (((ofPartition p).legLength b + 1 : ℕ) : ℝ≥0∞) ∨
         z = (((ofPartition p).armLength b + 1 : ℕ) : ℝ≥0∞) /
              (((ofPartition p).legLength b : ℕ) : ℝ≥0∞)) := by
  classical
  simp only [criticalRationals, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_filter, Finset.mem_singleton]
  exact or_congr_right (or_congr_right (exists_congr fun _ ↦
    exists_congr fun _ ↦ ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, h3⟩⟩))

/-- Lower arm–leg ratio of any `c`-divisible hook in a diagram of size `n` lies in
`criticalRationals c n`. -/
theorem lowerRatio_mem_criticalRationals {c n : ℕ} {lam : YoungDiagram} (hlam : lam.card = n)
    {b : ℕ × ℕ} (hb : b ∈ lam.cells) (hdvd : c ∣ lam.hookLength b) :
    ((lam.armLength b : ℕ) : ℝ≥0∞) / ((lam.legLength b + 1 : ℕ) : ℝ≥0∞) ∈
      criticalRationals c n := by
  rw [mem_criticalRationals_iff]; refine Or.inr (Or.inr ⟨lam.toPartition hlam, b, ?_⟩)
  rw [ofPartition_toPartition hlam]; exact ⟨hb, hdvd, Or.inl rfl⟩

/-- Upper arm–leg ratio of any `c`-divisible hook in a diagram of size `n` lies in
`criticalRationals c n`. -/
theorem upperRatio_mem_criticalRationals {c n : ℕ} {lam : YoungDiagram} (hlam : lam.card = n)
    {b : ℕ × ℕ} (hb : b ∈ lam.cells) (hdvd : c ∣ lam.hookLength b) :
    ((lam.armLength b + 1 : ℕ) : ℝ≥0∞) / ((lam.legLength b : ℕ) : ℝ≥0∞) ∈
      criticalRationals c n := by
  rw [mem_criticalRationals_iff]; refine Or.inr (Or.inr ⟨lam.toPartition hlam, b, ?_⟩)
  rw [ofPartition_toPartition hlam]; exact ⟨hb, hdvd, Or.inr rfl⟩

private theorem exists_coprime_of_pos_div {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧
      ((u : ℝ≥0∞) / (v : ℝ≥0∞)) = (r : ℝ≥0∞) / (s : ℝ≥0∞) := by
  let g := Nat.gcd u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have hgu : g ∣ u := Nat.gcd_dvd_left u v
  have hgv : g ∣ v := Nat.gcd_dvd_right u v
  have hsv : 0 < v / g := Nat.div_pos (Nat.le_of_dvd hv hgv) hg
  have h1 : u / g * g = u := Nat.div_mul_cancel hgu
  have h2 : v / g * g = v := Nat.div_mul_cancel hgv
  refine ⟨u / g, v / g, Nat.div_pos (Nat.le_of_dvd hu hgu) hg, hsv,
    Nat.coprime_div_gcd_div_gcd hg, le_antisymm ?_ ?_⟩
  · rw [ennreal_natCast_div_le_div_iff hv hsv]; nlinarith
  · rw [ennreal_natCast_div_le_div_iff hsv hv]; nlinarith

/-- Every critical rational strictly between `0` and `⊤` can be written in lowest terms as
`(r : ℝ≥0∞) / (s : ℝ≥0∞)` with `0 < r`, `0 < s`, and `Nat.Coprime r s`. -/
theorem exists_coprime_div_of_mem_criticalRationals {c n : ℕ} {z : ℝ≥0∞}
    (hz : z ∈ criticalRationals c n) (hz0 : z ≠ 0) (hzt : z ≠ ⊤) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ z = (r : ℝ≥0∞) / (s : ℝ≥0∞) := by
  rw [mem_criticalRationals_iff] at hz
  rcases hz with rfl | rfl | ⟨p, b, _, _, rfl | rfl⟩
  · exact absurd rfl hz0
  · exact absurd rfl hzt
  · exact exists_coprime_of_pos_div (Nat.pos_of_ne_zero fun h0 ↦ hz0 (by simp [h0]))
      (Nat.succ_pos _)
  · refine exists_coprime_of_pos_div (Nat.succ_pos _) (Nat.pos_of_ne_zero fun h0 ↦ hzt ?_)
    rw [h0, Nat.cast_zero, ENNReal.div_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]

/-- Endpoint transition across an open interval `(r₁, r₂)` free of critical rationals: if
`r₁ < r₂` and no element of `criticalRationals c n` lies in `Set.Ioo r₁ r₂`, then
`lam.hPlus r₁ c = lam.hMinus r₂ c` for every `lam : YoungDiagram` of size `n`. -/
theorem hPlus_eq_hMinus_of_disjoint_criticalRationals {c n : ℕ} {r₁ r₂ : ℝ≥0∞} (hlt : r₁ < r₂)
    (hgap : ∀ z ∈ criticalRationals c n, z ∉ Set.Ioo r₁ r₂) {lam : YoungDiagram}
    (hlam : lam.card = n) :
    hPlus r₁ c lam = hMinus r₂ c lam := by
  rw [hPlus_def, hMinus_def]; congr 1; ext b; rw [mem_hPlusCells_iff, mem_hMinusCells_iff]
  refine and_congr_right fun hb ↦ and_congr_right fun hdvd ↦ ?_
  have hL := hgap _ (lowerRatio_mem_criticalRationals hlam hb hdvd)
  have hU := hgap _ (upperRatio_mem_criticalRationals hlam hb hdvd)
  rw [Set.mem_Ioo] at hL hU
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.trans_lt hlt, le_of_not_gt fun hgt ↦ hU ⟨h2, hgt⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt fun hgt ↦ hL ⟨hgt, h1⟩, hlt.trans_le h2⟩⟩

/-- Interior constancy of `hPlus` on an open interval `(r₁, r₂)` free of critical rationals: for
every `x ∈ Set.Ioo r₁ r₂` and `lam : YoungDiagram` of size `n`, `lam.hPlus x c = lam.hPlus r₁ c`. -/
theorem hPlus_eq_of_mem_Ioo_of_disjoint_criticalRationals {c n : ℕ} {r₁ r₂ x : ℝ≥0∞}
    (hx : x ∈ Set.Ioo r₁ r₂) (hgap : ∀ z ∈ criticalRationals c n, z ∉ Set.Ioo r₁ r₂)
    {lam : YoungDiagram} (hlam : lam.card = n) :
    hPlus x c lam = hPlus r₁ c lam := by
  rw [hPlus_def, hPlus_def]; congr 1; ext b; rw [mem_hPlusCells_iff, mem_hPlusCells_iff]
  refine and_congr_right fun hb ↦ and_congr_right fun hdvd ↦ ?_
  have hL := hgap _ (lowerRatio_mem_criticalRationals hlam hb hdvd)
  have hU := hgap _ (upperRatio_mem_criticalRationals hlam hb hdvd)
  rw [Set.mem_Ioo] at hx hL hU
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt fun hgt ↦ hL ⟨hgt, h1.trans_lt hx.2⟩, hx.1.trans h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.trans hx.1.le, hx.2.trans_le (le_of_not_gt fun hgt ↦ hU ⟨h2, hgt⟩)⟩⟩

/-- Interior constancy of `hMinus` on an open interval `(r₁, r₂)` free of critical rationals: for
every `x ∈ Set.Ioo r₁ r₂` and `lam : YoungDiagram` of size `n`,
`lam.hMinus x c = lam.hPlus r₁ c`. -/
theorem hMinus_eq_of_mem_Ioo_of_disjoint_criticalRationals {c n : ℕ} {r₁ r₂ x : ℝ≥0∞}
    (hx : x ∈ Set.Ioo r₁ r₂) (hgap : ∀ z ∈ criticalRationals c n, z ∉ Set.Ioo r₁ r₂)
    {lam : YoungDiagram} (hlam : lam.card = n) :
    hMinus x c lam = hPlus r₁ c lam := by
  rw [hMinus_def, hPlus_def]; congr 1; ext b; rw [mem_hMinusCells_iff, mem_hPlusCells_iff]
  refine and_congr_right fun hb ↦ and_congr_right fun hdvd ↦ ?_
  have hL := hgap _ (lowerRatio_mem_criticalRationals hlam hb hdvd)
  have hU := hgap _ (upperRatio_mem_criticalRationals hlam hb hdvd)
  rw [Set.mem_Ioo] at hx hL hU
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨le_of_not_gt fun hgt ↦ hL ⟨hgt, h1.trans hx.2⟩, hx.1.trans_le h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.trans_lt hx.1, (hx.2.trans_le (le_of_not_gt fun hgt ↦ hU ⟨h2, hgt⟩)).le⟩⟩

/-- Bundled open-interval constancy for `hPlus` and `hMinus` on `(r₁, r₂)` when disjoint from
`criticalRationals c n`. -/
theorem hPlus_and_hMinus_eq_of_disjoint_criticalRationals {c n : ℕ} {r₁ r₂ : ℝ≥0∞} (hlt : r₁ < r₂)
    (hgap : ∀ z ∈ criticalRationals c n, z ∉ Set.Ioo r₁ r₂) {lam : YoungDiagram}
    (hlam : lam.card = n) :
    hPlus r₁ c lam = hMinus r₂ c lam ∧
      ∀ x ∈ Set.Ioo r₁ r₂, hPlus x c lam = hPlus r₁ c lam ∧ hMinus x c lam = hPlus r₁ c lam :=
  ⟨hPlus_eq_hMinus_of_disjoint_criticalRationals hlt hgap hlam, fun _ hx ↦
    ⟨hPlus_eq_of_mem_Ioo_of_disjoint_criticalRationals hx hgap hlam,
     hMinus_eq_of_mem_Ioo_of_disjoint_criticalRationals hx hgap hlam⟩⟩

private theorem sum_pow_eq_of_sum_X_pow_int_eq {α : Type*} (A : Finset α) (f g : α → ℕ)
    (hpoly : ∑ a ∈ A, (Polynomial.X : Polynomial ℤ) ^ f a =
      ∑ a ∈ A, (Polynomial.X : Polynomial ℤ) ^ g a)
    {S : Type*} [CommSemiring S] (t : S) : ∑ a ∈ A, t ^ f a = ∑ a ∈ A, t ^ g a := by
  classical
  let B : Finset ℕ := A.image f ∪ A.image g
  have hfB : ∀ a ∈ A, f a ∈ B := fun a ha ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem f ha)
  have hgB : ∀ a ∈ A, g a ∈ B := fun a ha ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem g ha)
  set N : ℕ := A.card + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hsum_nat : ∑ a ∈ A, N ^ f a = ∑ a ∈ A, N ^ g a := by
    have hev := congrArg (Polynomial.eval (N : ℤ)) hpoly
    have heval_sum : ∀ (s : Finset α) (h : α → ℕ),
        Polynomial.eval (N : ℤ) (∑ a ∈ s, (Polynomial.X : Polynomial ℤ) ^ h a) =
          ∑ a ∈ s, (N : ℤ) ^ h a := fun s h ↦ by
      induction s using Finset.induction_on with
      | empty => simp [Polynomial.eval_zero]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih,
          Polynomial.eval_pow, Polynomial.eval_X]
    rw [heval_sum A f, heval_sum A g] at hev
    exact_mod_cast hev
  let M : ℕ := B.sup id + 1
  have hB_sub : B ⊆ Finset.range M := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  have hfib_sum : ∀ (h : α → ℕ), (∀ a ∈ A, h a ∈ B) →
      ∑ a ∈ A, N ^ h a = ∑ k ∈ Finset.range M, #{a ∈ A | h a = k} * N ^ k := fun h hhB ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (fun a ha ↦ hB_sub (hhB a ha))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∑ a ∈ A with h a = k, N ^ h a = #{a ∈ A | h a = k} • N ^ k :=
      (Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]).trans
        (Finset.sum_const _)
    rw [hconst, smul_eq_mul]
  rw [hfib_sum f hfB, hfib_sum g hgB] at hsum_nat
  have huniq : ∀ (m : ℕ) (u v : ℕ → ℕ), (∀ k, u k < N) → (∀ k, v k < N) →
      ∑ k ∈ Finset.range m, u k * N ^ k = ∑ k ∈ Finset.range m, v k * N ^ k →
      ∀ k < m, u k = v k := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ k hk; omega
    | succ m ih =>
      intro u v hu hv heq k hk
      have hsplit : ∀ (w : ℕ → ℕ),
          ∑ j ∈ Finset.range (m + 1), w j * N ^ j =
            w 0 + N * ∑ j ∈ Finset.range m, w (j + 1) * N ^ j := fun w ↦ by
        rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
        refine congrArg (w 0 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [pow_succ']; ring
      rw [hsplit u, hsplit v] at heq
      have h0 : u 0 = v 0 := by
        have hmod := congrArg (· % N) heq
        rw [add_comm (u 0), Nat.mul_add_mod, add_comm (v 0), Nat.mul_add_mod,
          Nat.mod_eq_of_lt (hu 0), Nat.mod_eq_of_lt (hv 0)] at hmod
        exact hmod
      rcases k with _ | k
      · exact h0
      · have htail : ∑ j ∈ Finset.range m, u (j + 1) * N ^ j =
            ∑ j ∈ Finset.range m, v (j + 1) * N ^ j :=
          Nat.eq_of_mul_eq_mul_left hN_pos (by omega)
        exact ih (fun j ↦ u (j + 1)) (fun j ↦ v (j + 1)) (fun j ↦ hu (j + 1))
          (fun j ↦ hv (j + 1)) htail k (Nat.succ_lt_succ_iff.mp hk)
  have hfib : ∀ k : ℕ, #{a ∈ A | f a = k} = #{a ∈ A | g a = k} := fun k ↦ by
    by_cases hk : k < M
    · exact huniq M (fun j ↦ #{a ∈ A | f a = j}) (fun j ↦ #{a ∈ A | g a = j})
        (fun j ↦ Nat.lt_succ_of_le (Finset.card_filter_le _ _))
        (fun j ↦ Nat.lt_succ_of_le (Finset.card_filter_le _ _)) hsum_nat k hk
    · have hnot : k ∉ B := fun hkB ↦ hk (Finset.mem_range.mp (hB_sub hkB))
      have hempty : ∀ h : α → ℕ, (∀ a ∈ A, h a ∈ B) → #{a ∈ A | h a = k} = 0 := fun h hhB ↦
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun a ha heq ↦
          hnot (heq ▸ hhB a ha))
      rw [hempty f hfB, hempty g hgB]
  rw [← Finset.sum_fiberwise_of_maps_to hfB, ← Finset.sum_fiberwise_of_maps_to hgB]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : ∀ h : α → ℕ, (∑ a ∈ A with h a = k, t ^ h a) = #{a ∈ A | h a = k} • t ^ k :=
    fun h ↦ (Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]).trans
      (Finset.sum_const _)
  rw [hsmul f, hsmul g, hfib k]

/-- Equivalence at fixed `(c, μ, n)` between equidistribution of $h^+_{q, c}$ and $h^-_{q, c}$ over
all positive rationals `q : ℚ` (`0 < q`) and equidistribution over all coprime positive integer
pairs `(r, s)` at `(r : ℝ≥0∞) / (s : ℝ≥0∞)`. -/
theorem rat_equidist_parCoreFinset_iff_coprime (c : ℕ) (μ : YoungDiagram) (n : ℕ) :
    (∀ q : ℚ, 0 < q →
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam)) ↔
      (∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s →
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) =
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam)) := by
  refine ⟨fun hrat r s hr hs _ ↦ ?_, fun hcop q hq ↦ ?_⟩
  · have hq : (0 : ℚ) < (r : ℚ) / (s : ℚ) := div_pos (Nat.cast_pos.mpr hr) (Nat.cast_pos.mpr hs)
    have hof : ENNReal.ofReal (((r : ℚ) / (s : ℚ) : ℚ) : ℝ) = (r : ℝ≥0∞) / (s : ℝ≥0∞) := by
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hs), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    have h := hrat ((r : ℚ) / (s : ℚ)) hq; rwa [hof] at h
  · rw [ennreal_ofReal_ratCast_eq_div hq.le]
    exact hcop q.num.natAbs q.den (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne') q.den_pos q.reduced

/-- Equivalence across all partition sizes `n : ℕ` between positive-rational equidistribution and
coprime-pair equidistribution of $h^+_{x, c}$ and $h^-_{x, c}$ on `parCoreFinset c μ n`. -/
theorem forall_nat_rat_equidist_parCoreFinset_iff_coprime (c : ℕ) (μ : YoungDiagram) :
    (∀ q : ℚ, 0 < q → ∀ n : ℕ,
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam)) ↔
      (∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s → ∀ n : ℕ,
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) =
        ∑ lam ∈ parCoreFinset c μ n,
          (Polynomial.X : Polynomial ℤ) ^ (hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam)) :=
  ⟨fun h r s hr hs hcop n ↦
    (rat_equidist_parCoreFinset_iff_coprime c μ n).mp (fun q hq ↦ h q hq n) r s hr hs hcop,
   fun h q hq n ↦
    (rat_equidist_parCoreFinset_iff_coprime c μ n).mpr (fun r s hr hs hcop ↦ h r s hr hs hcop n)
      q hq⟩

private theorem exists_max_lt_criticalRational {c n : ℕ} {y : ℝ≥0∞} (hy : 0 < y) :
    ∃ r₁ ∈ criticalRationals c n, r₁ < y ∧ ∀ u ∈ criticalRationals c n, u ∉ Set.Ioo r₁ y := by
  classical
  let Slt := {w ∈ criticalRationals c n | w < y}
  have h0_mem : (0 : ℝ≥0∞) ∈ Slt := Finset.mem_filter.mpr ⟨zero_mem_criticalRationals c n, hy⟩
  let r₁ := Slt.max' ⟨0, h0_mem⟩
  obtain ⟨hr₁C, hr₁_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem Slt ⟨0, h0_mem⟩)
  exact ⟨r₁, hr₁C, hr₁_lt, fun u hu ⟨h1, h2⟩ ↦
    h1.not_ge (Finset.le_max' Slt u (Finset.mem_filter.mpr ⟨hu, h2⟩))⟩

private theorem exists_enclosing_criticalRationals {c n : ℕ} {x : ℝ≥0∞}
    (hxC : x ∉ criticalRationals c n) (hxt : x ≠ ⊤) :
    ∃ r₁ r₂ : ℝ≥0∞, r₁ ∈ criticalRationals c n ∧ r₁ ≠ ⊤ ∧ x ∈ Set.Ioo r₁ r₂ ∧
      ∀ u ∈ criticalRationals c n, u ∉ Set.Ioo r₁ r₂ := by
  classical
  set C := criticalRationals c n
  have hx0 : 0 < x := pos_iff_ne_zero.mpr fun h0 ↦ hxC (h0 ▸ zero_mem_criticalRationals c n)
  have hxt' : x < ⊤ := lt_top_iff_ne_top.mpr hxt
  let Slt := {w ∈ C | w < x}
  let Sgt := {w ∈ C | x < w}
  have h0_mem : (0 : ℝ≥0∞) ∈ Slt := Finset.mem_filter.mpr ⟨zero_mem_criticalRationals c n, hx0⟩
  have htop_mem : (⊤ : ℝ≥0∞) ∈ Sgt := Finset.mem_filter.mpr ⟨top_mem_criticalRationals c n, hxt'⟩
  obtain ⟨hr₁C, hr₁_lt⟩ := Finset.mem_filter.mp (Finset.max'_mem Slt ⟨0, h0_mem⟩)
  obtain ⟨_, hr₂_gt⟩ := Finset.mem_filter.mp (Finset.min'_mem Sgt ⟨⊤, htop_mem⟩)
  refine ⟨Slt.max' ⟨0, h0_mem⟩, Sgt.min' ⟨⊤, htop_mem⟩, hr₁C, (hr₁_lt.trans hxt').ne_top,
    ⟨hr₁_lt, hr₂_gt⟩, fun u hu ⟨h1, h2⟩ ↦ ?_⟩
  rcases lt_trichotomy u x with hux | rfl | hxu
  · exact h1.not_ge (Finset.le_max' Slt u (Finset.mem_filter.mpr ⟨hu, hux⟩))
  · exact hxC hu
  · exact h2.not_ge (Finset.min'_le Sgt u (Finset.mem_filter.mpr ⟨hu, hxu⟩))

private theorem sum_parCoreFinset_hPlus_eq_zero_of_mem_criticalRationals {c n : ℕ}
    {μ : YoungDiagram}
    (hcop : ∀ r s : ℕ, 0 < r → 0 < s → Nat.Coprime r s →
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hPlus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hMinus ((r : ℝ≥0∞) / (s : ℝ≥0∞)) c lam))
    {S : Type*} [CommSemiring S] (t : S) {z : ℝ≥0∞}
    (hz : z ∈ criticalRationals c n) (hzt : z ≠ ⊤) :
    ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus z c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus 0 c lam) := by
  classical
  set C := criticalRationals c n
  suffices ∀ k : ℕ, ∀ (y : ℝ≥0∞), y ∈ C → #{w ∈ C | w < y} = k → y ≠ ⊤ →
      ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus y c lam) =
        ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus 0 c lam) from
    this #{w ∈ C | w < z} z hz rfl hzt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro y hy hk hyt
    rcases eq_or_ne y 0 with rfl | hy0
    · rfl
    · obtain ⟨r₁, hr₁C, hr₁_lt, hgap⟩ := exists_max_lt_criticalRational (pos_iff_ne_zero.mpr hy0)
      have hcard_lt : #{w ∈ C | w < r₁} < k := by
        rw [← hk]; refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦
          lt_irrefl r₁ (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hr₁C, hr₁_lt⟩))).2⟩
        obtain ⟨hwC, hw_lt⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨hwC, hw_lt.trans hr₁_lt⟩
      obtain ⟨r, s, hr, hs, hcop_rs, hyeq⟩ := exists_coprime_div_of_mem_criticalRationals hy hy0 hyt
      have hstep_rat : ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus y c lam) =
          ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus y c lam) := by
        rw [hyeq]
        exact sum_pow_eq_of_sum_X_pow_int_eq (parCoreFinset c μ n) _ _ (hcop r s hr hs hcop_rs) t
      have hstep_gap : ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus y c lam) =
          ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus r₁ c lam) :=
        Finset.sum_congr rfl fun _ hlam ↦ by
          rw [hPlus_eq_hMinus_of_disjoint_criticalRationals hr₁_lt hgap
            (mem_parCoreFinset_iff.mp hlam).1]
      rw [hstep_rat, hstep_gap, ih _ hcard_lt r₁ hr₁C rfl (hr₁_lt.trans_le le_top).ne_top]

/-- Finite-size constancy for $h^+_{x, c}$: if $h^+_{q, c}$ and $h^-_{q, c}$ are equidistributed
over `parCoreFinset c μ n` for all positive rationals `q : ℚ`, then for any `CommSemiring S`,
`t : S`, and `x : ℝ≥0∞` (`x ≠ ⊤`), $\sum_{\lambda \in \mathrm{Par}^c_\mu(n)} t^{h^+_{x, c}(\lambda)}
= \sum_{\lambda \in \mathrm{Par}^c_\mu(n)} t^{\lambda^{c*}_\square}$. -/
theorem sum_parCoreFinset_pow_hPlus_eq_divCParts {c n : ℕ} {μ : YoungDiagram}
    (heq : ∀ q : ℚ, 0 < q →
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam))
    {S : Type*} [CommSemiring S] (t : S) {x : ℝ≥0∞} (hx : x ≠ ⊤) :
    ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus x c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (divCParts c lam) := by
  have hcop := (rat_equidist_parCoreFinset_iff_coprime c μ n).mp heq
  have hbase : ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus 0 c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (divCParts c lam) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [hPlus_zero_eq_divCParts]
  by_cases hxC : x ∈ criticalRationals c n
  · exact (sum_parCoreFinset_hPlus_eq_zero_of_mem_criticalRationals hcop t hxC hx).trans hbase
  · obtain ⟨r₁, _, hr₁C, hr₁t, hxIoo, hgap⟩ := exists_enclosing_criticalRationals hxC hx
    have hstep : ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus x c lam) =
        ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus r₁ c lam) :=
      Finset.sum_congr rfl fun _ hlam ↦ by
        rw [hPlus_eq_of_mem_Ioo_of_disjoint_criticalRationals hxIoo hgap
          (mem_parCoreFinset_iff.mp hlam).1]
    rw [hstep, sum_parCoreFinset_hPlus_eq_zero_of_mem_criticalRationals hcop t hr₁C hr₁t, hbase]

/-- Finite-size constancy for $h^-_{x, c}$: if $h^+_{q, c}$ and $h^-_{q, c}$ are equidistributed
over `parCoreFinset c μ n` for all positive rationals `q : ℚ`, then for any `CommSemiring S`,
`t : S`, and `x : ℝ≥0∞` (`0 < x`), $\sum_{\lambda \in \mathrm{Par}^c_\mu(n)} t^{h^-_{x, c}(\lambda)}
= \sum_{\lambda \in \mathrm{Par}^c_\mu(n)} t^{\lambda^{c*}_\square}$. -/
theorem sum_parCoreFinset_pow_hMinus_eq_divCParts {c n : ℕ} {μ : YoungDiagram}
    (heq : ∀ q : ℚ, 0 < q →
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam))
    {S : Type*} [CommSemiring S] (t : S) {x : ℝ≥0∞} (hx : 0 < x) :
    ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus x c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (divCParts c lam) := by
  have hcop := (rat_equidist_parCoreFinset_iff_coprime c μ n).mp heq
  have hbase : ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus 0 c lam) =
      ∑ lam ∈ parCoreFinset c μ n, t ^ (divCParts c lam) :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [hPlus_zero_eq_divCParts]
  rcases eq_or_ne x ⊤ with rfl | hxt_ne
  · obtain ⟨r₁, hr₁C, hr₁_lt, hgap⟩ := exists_max_lt_criticalRational ENNReal.zero_lt_top
    have hstep : ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus ⊤ c lam) =
        ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus r₁ c lam) :=
      Finset.sum_congr rfl fun _ hlam ↦ by
        rw [hPlus_eq_hMinus_of_disjoint_criticalRationals hr₁_lt hgap
          (mem_parCoreFinset_iff.mp hlam).1]
    rw [hstep, sum_parCoreFinset_hPlus_eq_zero_of_mem_criticalRationals hcop t hr₁C
      hr₁_lt.ne_top, hbase]
  · by_cases hxC : x ∈ criticalRationals c n
    · obtain ⟨r, s, hr, hs, hcop_rs, hzeq⟩ :=
        exists_coprime_div_of_mem_criticalRationals hxC hx.ne' hxt_ne
      have hstep : ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus x c lam) =
          ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus x c lam) := by
        rw [hzeq]
        exact (sum_pow_eq_of_sum_X_pow_int_eq (parCoreFinset c μ n) _ _
          (hcop r s hr hs hcop_rs) t).symm
      rw [hstep, sum_parCoreFinset_pow_hPlus_eq_divCParts heq t hxt_ne]
    · obtain ⟨r₁, _, hr₁C, hr₁t, hxIoo, hgap⟩ := exists_enclosing_criticalRationals hxC hxt_ne
      have hstep : ∑ lam ∈ parCoreFinset c μ n, t ^ (hMinus x c lam) =
          ∑ lam ∈ parCoreFinset c μ n, t ^ (hPlus r₁ c lam) :=
        Finset.sum_congr rfl fun _ hlam ↦ by
          rw [hMinus_eq_of_mem_Ioo_of_disjoint_criticalRationals hxIoo hgap
            (mem_parCoreFinset_iff.mp hlam).1]
      rw [hstep, sum_parCoreFinset_hPlus_eq_zero_of_mem_criticalRationals hcop t hr₁C hr₁t, hbase]

section ReductionToRationals
variable {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R] [IsTopologicalRing R]

/-- Generating-series formula for $h^+_{x, c}$ ($x \in [0, \infty)$) over $\mathrm{Par}^c_\mu$
derived from positive-rational equidistribution of $h^+_{q, c}$ and $h^-_{q, c}$. -/
theorem tsum_parCore_hPlus_of_rat_equidist {c : ℕ} (hc : 0 < c) {μ : YoungDiagram}
    (hμ : μ.IsCore c)
    (heq : ∀ q : ℚ, 0 < q → ∀ n : ℕ,
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam))
    {x : ℝ≥0∞} (hx : x ≠ ⊤) (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hPlus x c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) := by
  rw [tsum_parCore_card_mul_C c μ (fun y ↦ t ^ hPlus x c y), ← tsum_parCore_card_divCParts hc hμ t,
    tsum_parCore_card_mul_C c μ (fun y ↦ t ^ divCParts c y)]
  congr 1; ext n; exact sum_parCoreFinset_pow_hPlus_eq_divCParts (fun q hq ↦ heq q hq n) t hx

/-- Generating-series formula for $h^-_{x, c}$ ($x \in (0, \infty]$) over $\mathrm{Par}^c_\mu$
derived from positive-rational equidistribution of $h^+_{q, c}$ and $h^-_{q, c}$. -/
theorem tsum_parCore_hMinus_of_rat_equidist {c : ℕ} (hc : 0 < c) {μ : YoungDiagram}
    (hμ : μ.IsCore c)
    (heq : ∀ q : ℚ, 0 < q → ∀ n : ℕ,
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam))
    {x : ℝ≥0∞} (hx : 0 < x) (t : R) :
    (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
        (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hMinus x c lam.1))) =
      (X : R⟦X⟧) ^ μ.card *
        (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
        (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t)) := by
  rw [tsum_parCore_card_mul_C c μ (fun y ↦ t ^ hMinus x c y),
    ← tsum_parCore_card_divCParts hc hμ t,
    tsum_parCore_card_mul_C c μ (fun y ↦ t ^ divCParts c y)]
  congr 1; ext n; exact sum_parCoreFinset_pow_hMinus_eq_divCParts (fun q hq ↦ heq q hq n) t hx

/-- **Reduction of the bivariate generating-series product formulas to positive-rational
equidistribution**: over any Hausdorff topological commutative ring `R`, for `0 < c` and a $c$-core
`μ`, if $h^+_{q, c}$ and $h^-_{q, c}$ have equal distributions over $\mathrm{Par}^c_\mu(n)$ for all
positive rationals `q : ℚ` and all `n : ℕ`, then both product formulas hold for all `t : R`:
`hPlus x c` for all `x ≠ ⊤` ($x \in [0, \infty)$) and `hMinus x c` for all `0 < x`
($x \in (0, \infty]$). -/
theorem tsum_parCore_hPlus_and_hMinus_of_rat_equidist {c : ℕ} (hc : 0 < c) {μ : YoungDiagram}
    (hμ : μ.IsCore c)
    (heq : ∀ q : ℚ, 0 < q → ∀ n : ℕ,
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hPlus (ENNReal.ofReal (q : ℝ)) c lam) =
      ∑ lam ∈ parCoreFinset c μ n,
        (Polynomial.X : Polynomial ℤ) ^ (hMinus (ENNReal.ofReal (q : ℝ)) c lam)) :
    (∀ x : ℝ≥0∞, x ≠ ⊤ → ∀ t : R,
        (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
            (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hPlus x c lam.1))) =
          (X : R⟦X⟧) ^ μ.card *
            (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
            (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t))) ∧
      (∀ x : ℝ≥0∞, 0 < x → ∀ t : R,
        (∑' lam : {lam : YoungDiagram // IsCCoreOf c lam μ},
            (X : R⟦X⟧) ^ lam.1.card * C (t ^ (hMinus x c lam.1))) =
          (X : R⟦X⟧) ^ μ.card *
            (∏' i : ℕ, Ring.inverse ((1 - (X : R⟦X⟧) ^ ((i + 1) * c)) ^ (c - 1))) *
            (∏' j : ℕ, Ring.inverse (1 - (X : R⟦X⟧) ^ ((j + 1) * c) * C t))) :=
  ⟨fun _ hx t ↦ tsum_parCore_hPlus_of_rat_equidist hc hμ heq hx t,
   fun _ hx t ↦ tsum_parCore_hMinus_of_rat_equidist hc hμ heq hx t⟩

end ReductionToRationals

end Papers.arxiv_2208_09310
end
