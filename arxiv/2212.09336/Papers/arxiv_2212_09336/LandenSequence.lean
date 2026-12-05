module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Kargar, Oona Rainio, Matti Vuorinen,
   "Landen transformations applied to approximation", arXiv:2212.09336,
   https://arxiv.org/abs/2212.09336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homeomorph.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Real.Sqrt

/-!
# Ascending and Descending Landen Sequences

This module formalizes Section 2 (through Remark 2.4) of Rahim Kargar, Oona Rainio, and Matti
Vuorinen, *Landen transformations applied to approximation* (`arXiv:2212.09336`).

## Main declarations

* `Papers.arxiv_2212_09336.landenStepUp`, `Papers.arxiv_2212_09336.landenStepDown`: the
  ascending Landen transformation $r \mapsto 2\sqrt{r} / (1 + r)$ and its descending inverse
  $r \mapsto (r / (1 + \sqrt{1 - r^2}))^2$.
* `Papers.arxiv_2212_09336.landenSeq`: the two-sided Landen sequence $L(r, p)$ for
  $r \in \mathbb{R}$ and $p \in \mathbb{Z}$.
* `Papers.arxiv_2212_09336.landenSeq_mem_Ioo`, `Papers.arxiv_2212_09336.strictMonoOn_landenSeq`,
  `Papers.arxiv_2212_09336.landenSeq_lt_succ`, `Papers.arxiv_2212_09336.landenSeq_add`,
  `Papers.arxiv_2212_09336.landenSeq_eq_iff`, `Papers.arxiv_2212_09336.landenHomeomorph`:
  invariance of $(0, 1)$, strict monotonicity, additive semigroup law $L(r, p + q) = L(L(r, p), q)$,
  inverse characterization $y = L(r, p) \Leftrightarrow r = L(y, -p)$, and the homeomorphism
  $L(\cdot, p) : (0, 1) \simeq_t (0, 1)$.
* `Papers.arxiv_2212_09336.landenSeq_neg_two`, `Papers.arxiv_2212_09336.landenSeq_neg_one`,
  `Papers.arxiv_2212_09336.landenSeq_one`, `Papers.arxiv_2212_09336.landenSeq_two`: closed-form
  formulas for $p \in \{-2, -1, 0, 1, 2\}$ (Table 1).
* `Papers.arxiv_2212_09336.landenSeq_neg_succ_lt_rpow`,
  `Papers.arxiv_2212_09336.rpow_lt_landenSeq_succ`: power bounds $L(r, -p - 1) < r^{2^p} \le r$
  and $L(r, p + 1) > r^{2^{-p}} \ge r$ for $p \in \mathbb{N}$ (Proposition 2.2).
* `Papers.arxiv_2212_09336.landenSeq_sq_add_landenSeq_compl_sq_eq_one`,
  `Papers.arxiv_2212_09336.landenSeq_sub_one_eq`,
  `Papers.arxiv_2212_09336.sqrt_one_sub_rpow_lt_landenSeq_succ`: complementary Pythagorean
  identity $L(r, p)^2 + L(r', -p)^2 = 1$, Cayley-type identity
  $L(r, p - 1) = (1 - L(r', -p)) / (1 + L(r', -p))$, and improved lower bound
  $L(r, p + 1) > \sqrt{1 - (r')^{2^{p + 1}}}$ (Proposition 2.3 and Remark 2.4).

## Source correspondence

* `pafa-KRV20240520.tex`:
  * `\label{Landen sec}` (Eq. `\eqref{Landen}`): `landenStepUp`, `landenStepDown`, `landenSeq`,
    `landenSeq_mem_Ioo`, `strictMonoOn_landenSeq`, `landenSeq_lt_succ`, `landenSeq_add`,
    `landenSeq_eq_iff`, `landenHomeomorph`.
  * Table `\label{LanFunc}`: `landenAuxiliaryW_eq`, `landenSeq_neg_two`, `landenSeq_neg_one`,
    `landenSeq_zero`, `landenSeq_one`, `landenSeq_two`.
  * Proposition 2.2 (Eqs. `\eqref{two ineq for Landen}`, `\eqref{lower bound for Landen}`):
    `landenSeq_neg_succ_lt_rpow`, `rpow_lt_landenSeq_succ`.
  * Proposition 2.3 (Eqs. `\eqref{1st Iden}`, `\eqref{2nd Iden}`):
    `landenSeq_sq_add_landenSeq_compl_sq_eq_one`, `landenSeq_sub_one_eq`.
  * Remark 2.4: `sqrt_one_sub_rpow_lt_landenSeq_succ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_09336

open _root_.Real Filter Set
open scoped Topology

/-! ### Ascending and descending Landen steps -/

/-- The ascending Landen step $r \mapsto \frac{2\sqrt{r}}{1 + r}$. -/
noncomputable def landenStepUp (r : ℝ) : ℝ :=
  2 * √r / (1 + r)

/-- The descending Landen step $r \mapsto \left(\frac{r}{1 + \sqrt{1 - r^2}}\right)^2$. -/
noncomputable def landenStepDown (r : ℝ) : ℝ :=
  (r / (1 + √(1 - r ^ 2))) ^ 2

theorem landenStepUp_def (r : ℝ) : landenStepUp r = 2 * √r / (1 + r) := rfl

theorem landenStepDown_def (r : ℝ) :
    landenStepDown r = (r / (1 + √(1 - r ^ 2))) ^ 2 := rfl

/-- On `(0, 1)`, the descending Landen step equals `(1 - √(1 - r²)) / (1 + √(1 - r²))`. -/
theorem landenStepDown_eq_one_sub_div_one_add {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    landenStepDown r = (1 - √(1 - r ^ 2)) / (1 + √(1 - r ^ 2)) := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hcsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := sq_sqrt h1r2.le
  rw [landenStepDown_def, div_pow]
  field_simp [hr0.ne', (by positivity : 1 + √(1 - r ^ 2) ≠ 0)]
  linear_combination hcsq

/-- On `(0, 1)`, `landenStepUp` maps `(0, 1)` into `(0, 1)`. -/
theorem landenStepUp_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    landenStepUp r ∈ Ioo (0 : ℝ) 1 := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  refine ⟨by rw [landenStepUp_def]; positivity, ?_⟩
  rw [landenStepUp_def, div_lt_one (by linarith)]
  have hne : 1 - √r ≠ 0 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    simp only [sub_sq, one_pow, mul_one, sq_sqrt hr0.le, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hsq
    linarith
  nlinarith [sq_pos_of_ne_zero hne, sq_sqrt hr0.le]

/-- On `(0, 1)`, `landenStepDown` maps `(0, 1)` into `(0, 1)`. -/
theorem landenStepDown_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    landenStepDown r ∈ Ioo (0 : ℝ) 1 := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hc : 0 < √(1 - r ^ 2) := sqrt_pos.2 h1r2
  refine ⟨by rw [landenStepDown_def]; positivity, ?_⟩
  rw [landenStepDown_eq_one_sub_div_one_add hr0 hr1, div_lt_one (by linarith)]
  linarith

/-- On `(0, 1)`, `r < landenStepUp r`. -/
theorem lt_landenStepUp {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : r < landenStepUp r := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  rw [landenStepUp_def, lt_div_iff₀ (by linarith)]
  have hsr : √r < 1 := by
    calc √r < √1 := sqrt_lt_sqrt hr0.le hr1
      _ = 1 := sqrt_one
  have hsq : √r ^ 2 = r := sq_sqrt hr0.le
  nlinarith [sqrt_pos.2 hr0]

/-- On `(0, 1)`, `landenStepDown r < r`. -/
theorem landenStepDown_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : landenStepDown r < r := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  have hc : 0 < √(1 - r ^ 2) := sqrt_pos.2 h1r2
  rw [landenStepDown_def, div_pow]
  have hden : 1 < (1 + √(1 - r ^ 2)) ^ 2 := by nlinarith
  calc r ^ 2 / (1 + √(1 - r ^ 2)) ^ 2 < r ^ 2 / 1 :=
      div_lt_div_of_pos_left (sq_pos_of_pos hr0) zero_lt_one hden
    _ = r ^ 2 := div_one _
    _ < r := by nlinarith

/-- `landenStepUp` is left inverse to `landenStepDown` on `(0, 1)`. -/
theorem landenStepUp_landenStepDown {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    landenStepUp (landenStepDown r) = r := by
  rw [landenStepUp_def, landenStepDown_eq_one_sub_div_one_add hr.1 hr.2,
    two_mul_sqrt_div_one_add_eq_abs (by nlinarith [hr.1, hr.2]), abs_of_pos hr.1]

/-- `landenStepDown` is left inverse to `landenStepUp` on `(0, 1)`. -/
theorem landenStepDown_landenStepUp {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    landenStepDown (landenStepUp r) = r := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hu := landenStepUp_mem_Ioo hr
  rw [landenStepDown_eq_one_sub_div_one_add hu.1 hu.2, landenStepUp_def,
    one_sub_sq_two_mul_sqrt_div_one_add hr0.le,
    sqrt_sq (div_nonneg (by linarith) (by linarith))]
  field_simp [(by linarith : 1 + r ≠ 0)]
  ring

/-- `landenStepUp` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_landenStepUp : StrictMonoOn landenStepUp (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx.1
  have hy0 : 0 < y := hy.1
  have hxy1 : x * y < 1 := by nlinarith [hx.2, hy.2]
  have hsxy : √x * √y < 1 := by
    rw [← sqrt_mul hx0.le]
    calc √(x * y) < √1 := sqrt_lt_sqrt (by positivity) hxy1
      _ = 1 := sqrt_one
  have hsx_lt : √x < √y := sqrt_lt_sqrt hx0.le hxy
  rw [landenStepUp_def, landenStepUp_def, div_lt_div_iff₀ (by linarith) (by linarith)]
  have hxsq : √x ^ 2 = x := sq_sqrt hx0.le
  have hysq : √y ^ 2 = y := sq_sqrt hy0.le
  have hdiff : √y * (1 + x) - √x * (1 + y) = (√y - √x) * (1 - √x * √y) := by
    calc √y * (1 + x) - √x * (1 + y)
        = √y * (1 + √x ^ 2) - √x * (1 + √y ^ 2) := by rw [hxsq, hysq]
      _ = (√y - √x) * (1 - √x * √y) := by ring
  have hpos : 0 < (√y - √x) * (1 - √x * √y) :=
    mul_pos (sub_pos.2 hsx_lt) (sub_pos.2 hsxy)
  linarith

/-- `landenStepDown` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_landenStepDown : StrictMonoOn landenStepDown (Ioo (0 : ℝ) 1) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  rcases hle.eq_or_lt with heq | hlt
  · have hxy' : x = y := by
      rw [← landenStepUp_landenStepDown hx, ← landenStepUp_landenStepDown hy, heq]
    exact hxy.ne hxy'
  · have hlt' := strictMonoOn_landenStepUp (landenStepDown_mem_Ioo hy)
      (landenStepDown_mem_Ioo hx) hlt
    rw [landenStepUp_landenStepDown hy, landenStepUp_landenStepDown hx] at hlt'
    linarith

/-! ### Two-sided Landen sequences -/

/-- The Landen sequence $L(r, p)$ for $r \in \mathbb{R}$ and $p \in \mathbb{Z}$, defined by
iterating `landenStepUp` for $p \ge 0$ and `landenStepDown` for $p < 0$. -/
noncomputable def landenSeq (r : ℝ) : ℤ → ℝ
  | Int.ofNat n => landenStepUp^[n] r
  | Int.negSucc n => landenStepDown^[n + 1] r

@[simp]
theorem landenSeq_zero (r : ℝ) : landenSeq r 0 = r := rfl

theorem landenSeq_ofNat (r : ℝ) (n : ℕ) : landenSeq r (Int.ofNat n) = landenStepUp^[n] r := rfl

theorem landenSeq_natCast (r : ℝ) (n : ℕ) : landenSeq r n = landenStepUp^[n] r := rfl

theorem landenSeq_negSucc (r : ℝ) (n : ℕ) :
    landenSeq r (Int.negSucc n) = landenStepDown^[n + 1] r := rfl

theorem landenSeq_ofNat_succ (r : ℝ) (n : ℕ) :
    landenSeq r (Int.ofNat (n + 1)) = landenStepUp (landenSeq r (Int.ofNat n)) := by
  simp only [landenSeq_ofNat, Function.iterate_succ_apply']

theorem landenSeq_natCast_succ (r : ℝ) (n : ℕ) :
    landenSeq r ((n + 1 : ℕ) : ℤ) = landenStepUp (landenSeq r n) := by
  simp only [landenSeq_natCast, Function.iterate_succ_apply']

/-- Every Landen iterate maps `(0, 1)` into `(0, 1)`. -/
theorem landenSeq_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    landenSeq r p ∈ Ioo (0 : ℝ) 1 := by
  cases p with
  | ofNat n =>
    induction n with
    | zero => exact hr
    | succ k ih =>
      rw [landenSeq_ofNat_succ]
      exact landenStepUp_mem_Ioo ih
  | negSucc n =>
    induction n with
    | zero => exact landenStepDown_mem_Ioo hr
    | succ k ih =>
      change landenStepDown^[k + 2] r ∈ Ioo (0 : ℝ) 1
      rw [Function.iterate_succ_apply']
      exact landenStepDown_mem_Ioo ih

/-- Advancing the Landen index by `1` applies `landenStepUp` on `(0, 1)`. -/
theorem landenSeq_add_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    landenSeq r (p + 1) = landenStepUp (landenSeq r p) := by
  cases p with
  | ofNat n => exact landenSeq_ofNat_succ r n
  | negSucc n =>
    cases n with
    | zero =>
      change landenSeq r 0 = landenStepUp (landenStepDown r)
      rw [landenSeq_zero, landenStepUp_landenStepDown hr]
    | succ m =>
      have hidx : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      have hmem : landenStepDown^[m + 1] r ∈ Ioo (0 : ℝ) 1 :=
        landenSeq_mem_Ioo hr (Int.negSucc m)
      rw [hidx]
      change landenStepDown^[m + 1] r = landenStepUp (landenStepDown^[m + 2] r)
      have hiter : landenStepDown^[m + 2] r = landenStepDown (landenStepDown^[m + 1] r) :=
        Function.iterate_succ_apply' landenStepDown (m + 1) r
      rw [hiter, landenStepUp_landenStepDown hmem]

/-- Decrementing the Landen index by `1` applies `landenStepDown` on `(0, 1)`. -/
theorem landenSeq_sub_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    landenSeq r (p - 1) = landenStepDown (landenSeq r p) := by
  have h := landenSeq_add_one hr (p - 1)
  rw [sub_add_cancel] at h
  rw [h, landenStepDown_landenStepUp (landenSeq_mem_Ioo hr (p - 1))]

/-- Additive semigroup law $L(r, p + q) = L(L(r, p), q)$ for $r \in (0, 1)$ and
$p, q \in \mathbb{Z}$. -/
theorem landenSeq_add {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p q : ℤ) :
    landenSeq r (p + q) = landenSeq (landenSeq r p) q := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, landenSeq_add_one hr (p + k), ih,
      landenSeq_add_one (landenSeq_mem_Ioo hr p) k]
  | pred k ih =>
    have h1 : p + (-(k : ℤ) - 1) = p + -(k : ℤ) - 1 := by omega
    rw [h1, landenSeq_sub_one hr (p + -(k : ℤ)), ih,
      landenSeq_sub_one (landenSeq_mem_Ioo hr p) (-(k : ℤ))]

/-- Inverse relation $y = L(r, p) \Leftrightarrow r = L(y, -p)$ for $r, y \in (0, 1)$ and
$p \in \mathbb{Z}$. -/
theorem landenSeq_eq_iff {r y : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    y = landenSeq r p ↔ r = landenSeq y (-p) := by
  constructor
  · rintro rfl
    rw [← landenSeq_add hr p (-p), add_neg_cancel, landenSeq_zero]
  · rintro rfl
    rw [← landenSeq_add hy (-p) p, neg_add_cancel, landenSeq_zero]

/-- Strict monotonicity in the index: $L(r, p) < L(r, p + 1)$ for $r \in (0, 1)$ and
$p \in \mathbb{Z}$. -/
theorem landenSeq_lt_succ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℤ) :
    landenSeq r p < landenSeq r (p + 1) := by
  rw [landenSeq_add_one hr p]
  exact lt_landenStepUp (landenSeq_mem_Ioo hr p)

/-- Strict monotonicity in the index for arbitrary $p < q$: $L(r, p) < L(r, q)$. -/
theorem landenSeq_lt_of_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {p q : ℤ} (hpq : p < q) :
    landenSeq r p < landenSeq r q := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le (Int.add_one_le_iff.mpr hpq)
  induction k with
  | zero => simpa using landenSeq_lt_succ hr p
  | succ m ih =>
    have h1 : p + 1 + (m : ℤ) < p + 1 + ((m + 1 : ℕ) : ℤ) := by omega
    calc landenSeq r p < landenSeq r (p + 1 + (m : ℤ)) := ih (by omega)
      _ < landenSeq r (p + 1 + ((m + 1 : ℕ) : ℤ)) := by
        simpa [add_assoc] using landenSeq_lt_succ hr (p + 1 + (m : ℤ))

/-- Strict monotonicity in the argument: $L(\cdot, p)$ is strictly increasing on $(0, 1)$
for every $p \in \mathbb{Z}$. -/
theorem strictMonoOn_landenSeq (p : ℤ) : StrictMonoOn (landenSeq · p) (Ioo (0 : ℝ) 1) := by
  cases p with
  | ofNat n =>
    induction n with
    | zero => exact fun _ _ _ _ hxy ↦ hxy
    | succ k ih =>
      intro x hx y hy hxy
      dsimp only
      rw [landenSeq_ofNat_succ, landenSeq_ofNat_succ]
      exact strictMonoOn_landenStepUp (landenSeq_mem_Ioo hx (Int.ofNat k))
        (landenSeq_mem_Ioo hy (Int.ofNat k)) (ih hx hy hxy)
  | negSucc n =>
    induction n with
    | zero => exact strictMonoOn_landenStepDown
    | succ k ih =>
      intro x hx y hy hxy
      dsimp only
      have step_eq : ∀ z, landenSeq z (Int.negSucc (k + 1)) =
          landenStepDown (landenSeq z (Int.negSucc k)) := fun z ↦ by
        change landenStepDown^[k + 2] z = landenStepDown (landenStepDown^[k + 1] z)
        rw [Function.iterate_succ_apply']
      rw [step_eq x, step_eq y]
      exact strictMonoOn_landenStepDown (landenSeq_mem_Ioo hx (Int.negSucc k))
        (landenSeq_mem_Ioo hy (Int.negSucc k)) (ih hx hy hxy)

/-- Continuity of $L(\cdot, p)$ on $(0, 1)$ for every $p \in \mathbb{Z}$. -/
theorem continuousOn_landenSeq (p : ℤ) : ContinuousOn (landenSeq · p) (Ioo (0 : ℝ) 1) := by
  have hup : ContinuousOn landenStepUp (Ioo (0 : ℝ) 1) := by
    unfold landenStepUp
    exact (continuous_const.mul continuous_sqrt).continuousOn.div
      (continuous_const.add continuous_id).continuousOn fun x hx ↦ by linarith [hx.1]
  have hdown : ContinuousOn landenStepDown (Ioo (0 : ℝ) 1) := by
    unfold landenStepDown
    have hden_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 1 + √(1 - x ^ 2) ≠ 0 := fun x _ ↦ by
      have : 0 ≤ √(1 - x ^ 2) := sqrt_nonneg _
      linarith
    exact (continuous_id.continuousOn.div
      (continuous_const.add ((continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousOn
      hden_pos).pow 2
  cases p with
  | ofNat n =>
    induction n with
    | zero => exact continuousOn_id
    | succ k ih =>
      have heq : (fun r ↦ landenSeq r (Int.ofNat (k + 1))) =
          landenStepUp ∘ (fun r ↦ landenSeq r (Int.ofNat k)) :=
        funext fun r ↦ landenSeq_ofNat_succ r k
      rw [heq]
      exact hup.comp ih fun r hr ↦ landenSeq_mem_Ioo hr (Int.ofNat k)
  | negSucc n =>
    induction n with
    | zero => exact hdown
    | succ k ih =>
      have heq : (fun r ↦ landenSeq r (Int.negSucc (k + 1))) =
          landenStepDown ∘ (fun r ↦ landenSeq r (Int.negSucc k)) :=
        funext fun r ↦ by
          change landenStepDown^[k + 2] r = landenStepDown (landenStepDown^[k + 1] r)
          rw [Function.iterate_succ_apply']
      rw [heq]
      exact hdown.comp ih fun r hr ↦ landenSeq_mem_Ioo hr (Int.negSucc k)

/-- Each Landen function $L(\cdot, p) : (0, 1) \simeq_t (0, 1)$ is an order-preserving
homeomorphism of `(0, 1)` onto itself with inverse $L(\cdot, -p)$. -/
noncomputable def landenHomeomorph (p : ℤ) : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 where
  toFun r := ⟨landenSeq r.1 p, landenSeq_mem_Ioo r.2 p⟩
  invFun r := ⟨landenSeq r.1 (-p), landenSeq_mem_Ioo r.2 (-p)⟩
  left_inv r := by
    ext
    dsimp only
    rw [← landenSeq_add r.2 p (-p), add_neg_cancel, landenSeq_zero]
  right_inv r := by
    ext
    dsimp only
    rw [← landenSeq_add r.2 (-p) p, neg_add_cancel, landenSeq_zero]
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_landenSeq p)).subtype_mk _
  continuous_invFun :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_landenSeq (-p))).subtype_mk _

@[simp]
theorem landenHomeomorph_apply (p : ℤ) (r : Ioo (0 : ℝ) 1) :
    ((landenHomeomorph p r : Ioo (0 : ℝ) 1) : ℝ) = landenSeq r.1 p := rfl

@[simp]
theorem landenHomeomorph_symm (p : ℤ) :
    (landenHomeomorph p).symm = landenHomeomorph (-p) := by
  ext r; rfl

/-! ### Table 1: Explicit formulas for $p \in \{-2, -1, 0, 1, 2\}$ -/

/-- Algebraic identity for the auxiliary parameter $w$ in Table 1:
$1 - \frac{r^4}{(1 + r')^4} = \frac{4(2 - r^2)r' - 8(1 - r^2)}{r^4}$ for $r \in (0, 1)$,
where $r' = \sqrt{1 - r^2}$. -/
theorem landenAuxiliaryW_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let r' := √(1 - r ^ 2)
    1 - r ^ 4 / (1 + r') ^ 4 = (4 * (2 - r ^ 2) * r' - 8 * (1 - r ^ 2)) / r ^ 4 := by
  dsimp only
  set r' := √(1 - r ^ 2)
  have hr0 : r ≠ 0 := hr.1.ne'
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hsq : r' ^ 2 = 1 - r ^ 2 := sq_sqrt h1r2.le
  have hden : 1 + r' ≠ 0 := by positivity
  field_simp [hr0, hden]
  have h1 : (1 + r') ^ 4 = (1 + r' ^ 2) ^ 2 + 4 * r' * (1 + r' ^ 2) + 4 * r' ^ 2 := by ring
  rw [h1, hsq]
  ring_nf
  rw [hsq]
  ring

/-- Closed-form formula for $L(r, 1)$ (Table 1). -/
theorem landenSeq_one (r : ℝ) : landenSeq r 1 = 2 * √r / (1 + r) := rfl

/-- Closed-form formula for $L(r, -1)$ (Table 1). -/
theorem landenSeq_neg_one (r : ℝ) :
    landenSeq r (-1) = r ^ 2 / (1 + √(1 - r ^ 2)) ^ 2 := by
  change (r / (1 + √(1 - r ^ 2))) ^ 2 = _
  rw [div_pow]

/-- Closed-form formula for $L(r, 2)$ for $r \in (0, 1)$ (Table 1). -/
theorem landenSeq_two {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    landenSeq r 2 = 2 * √2 * r ^ ((1 : ℝ) / 4) * √(1 + r) / (1 + √r) ^ 2 := by
  have hr0 : 0 < r := hr.1
  have h1r : 0 < 1 + r := by linarith
  change 2 * √(2 * √r / (1 + r)) / (1 + 2 * √r / (1 + r)) = _
  have hsr4 : r ^ ((1 : ℝ) / 4) = √(√r) := by
    rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul hr0.le]
    norm_num
  have hden1 : 1 + 2 * √r / (1 + r) = (1 + √r) ^ 2 / (1 + r) := by
    field_simp [h1r.ne']
    nlinarith [sq_sqrt hr0.le]
  rw [hsr4, sqrt_div (by positivity), sqrt_mul zero_le_two, hden1]
  have hsr1 : 1 + √r ≠ 0 := by positivity
  have hs1r : √(1 + r) ≠ 0 := (sqrt_pos.2 h1r).ne'
  field_simp [hsr1, hs1r]
  rw [sq_sqrt h1r.le]

/-- Closed-form formula for $L(r, -2)$ for $r \in (0, 1)$ (Table 1). -/
theorem landenSeq_neg_two (r : ℝ) :
    let r' := √(1 - r ^ 2)
    let w := 1 - r ^ 4 / (1 + r') ^ 4
    landenSeq r (-2) = r ^ 4 / ((1 + √w) ^ 2 * (1 + r') ^ 4) := by
  dsimp only
  set r' := √(1 - r ^ 2)
  set w := 1 - r ^ 4 / (1 + r') ^ 4
  have h1r' : 0 < 1 + r' := by positivity
  have hpow4 : ((r / (1 + r')) ^ 2) ^ 2 = r ^ 4 / (1 + r') ^ 4 := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  change ((r / (1 + r')) ^ 2 / (1 + √(1 - ((r / (1 + r')) ^ 2) ^ 2))) ^ 2 = _
  rw [div_pow, hpow4]
  change (r ^ 4 / (1 + r') ^ 4) / (1 + √w) ^ 2 = _
  have hden : 1 + √w ≠ 0 := by positivity
  field_simp [h1r'.ne', hden]

/-! ### Proposition 2.2: Power bounds for ascending and descending Landen sequences -/

/-- Proposition 2.2(i) (`\eqref{two ineq for Landen}`): for $r \in (0, 1)$ and $p \in \mathbb{N}$,
$L(r, -p - 1) < r^{2^p} \le r$. -/
theorem landenSeq_neg_succ_lt_rpow {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℕ) :
    landenSeq r (-(p + 1 : ℤ)) < r ^ (2 ^ p) ∧ r ^ (2 ^ p) ≤ r := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  refine ⟨?_, pow_le_of_le_one hr0.le hr1.le (by omega)⟩
  induction p with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one]
    rw [landenSeq_neg_one]
    have hc : 0 < √(1 - r ^ 2) := sqrt_pos.2 (by nlinarith)
    have hden : 1 < (1 + √(1 - r ^ 2)) ^ 2 := by nlinarith
    have h1 : r ^ 2 / (1 + √(1 - r ^ 2)) ^ 2 < r ^ 2 :=
      div_lt_self (sq_pos_of_pos hr0) hden
    nlinarith
  | succ k ih =>
    have ih' : landenSeq r (-(k + 1 : ℤ)) < r ^ (2 ^ k) := ih (Nat.one_le_two_pow)
    have hidx : -(((k + 1 : ℕ) : ℤ) + 1) = -(k + 1 : ℤ) - 1 := by omega
    rw [hidx, landenSeq_sub_one hr (-(k + 1 : ℤ)), landenStepDown_def]
    set x := landenSeq r (-(k + 1 : ℤ))
    have hx : x ∈ Ioo (0 : ℝ) 1 := landenSeq_mem_Ioo hr (-(k + 1 : ℤ))
    have hc : 0 < √(1 - x ^ 2) := sqrt_pos.2 (by nlinarith [hx.1, hx.2])
    have hden : 1 < (1 + √(1 - x ^ 2)) ^ 2 := by nlinarith
    have h1 : (x / (1 + √(1 - x ^ 2))) ^ 2 < x ^ 2 := by
      rw [div_pow]
      exact div_lt_self (sq_pos_of_pos hx.1) hden
    have h2 : x ^ 2 < (r ^ (2 ^ k)) ^ 2 := sq_lt_sq.mpr (by
      rw [abs_of_pos hx.1, abs_of_pos (pow_pos hr0 _)]
      exact ih')
    have hpow : (r ^ (2 ^ k)) ^ 2 = r ^ (2 ^ (k + 1)) := by
      rw [← pow_mul, pow_succ]
    linarith

/-- Proposition 2.2(ii) (`\eqref{lower bound for Landen}`): for $r \in (0, 1)$ and
$p \in \mathbb{N}$, $L(r, p + 1) > r^{2^{-p}} \ge r$. -/
theorem rpow_lt_landenSeq_succ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℕ) :
    r ≤ r ^ ((2 : ℝ) ^ (-(p : ℤ))) ∧
      r ^ ((2 : ℝ) ^ (-(p : ℤ))) < landenSeq r ((p + 1 : ℕ) : ℤ) := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hexp_le : ∀ n : ℕ, (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := fun n ↦ by
    rw [zpow_neg, zpow_natCast]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  refine ⟨by simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hr0 hr1.le (hexp_le p), ?_⟩
  induction p with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, zpow_zero, rpow_one, zero_add, Nat.cast_one]
    exact lt_landenStepUp hr
  | succ k ih =>
    rw [landenSeq_natCast_succ, landenStepUp_def]
    set x := landenSeq r ((k + 1 : ℕ) : ℤ)
    have hx : x ∈ Ioo (0 : ℝ) 1 := landenSeq_mem_Ioo hr ((k + 1 : ℕ) : ℤ)
    have hstep1 : r ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) < √x := by
      have heq : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2) := by
        push_cast
        rw [neg_add, zpow_add₀ two_ne_zero, zpow_neg_one]
        ring
      rw [heq, rpow_mul hr0.le, ← sqrt_eq_rpow]
      exact sqrt_lt_sqrt (rpow_nonneg hr0.le _) ih
    have hstep2 : √x < 2 * √x / (1 + x) := by
      rw [lt_div_iff₀ (by linarith [hx.1])]
      nlinarith [sqrt_pos.2 hx.1, hx.2]
    exact hstep1.trans hstep2

/-! ### Proposition 2.3 and Remark 2.4: Complementary identities and lower bound -/

private lemma sqrt_one_sub_sq_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  refine ⟨sqrt_pos.2 h1r2, ?_⟩
  calc √(1 - r ^ 2) < √1 := sqrt_lt_sqrt h1r2.le (by nlinarith [hr.1])
    _ = 1 := sqrt_one

/-- Proposition 2.3(1) (`\eqref{1st Iden}`): for $r \in (0, 1)$ and $p \in \mathbb{N}$,
$L(r, p)^2 + L(r', -p)^2 = 1$, where $r' = \sqrt{1 - r^2}$. -/
theorem landenSeq_sq_add_landenSeq_compl_sq_eq_one {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℕ) :
    landenSeq r p ^ 2 + landenSeq √(1 - r ^ 2) (-p : ℤ) ^ 2 = 1 := by
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr' : √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hr
  induction p with
  | zero =>
    simp only [Nat.cast_zero, landenSeq_zero, neg_zero]
    rw [sq_sqrt h1r2.le]
    ring
  | succ k ih =>
    have hidx : -((k + 1 : ℕ) : ℤ) = -(k : ℤ) - 1 := by omega
    rw [landenSeq_natCast_succ, hidx, landenSeq_sub_one hr' (-(k : ℤ))]
    set a := landenSeq r k
    set b := landenSeq √(1 - r ^ 2) (-(k : ℤ))
    have ha : a ∈ Ioo (0 : ℝ) 1 := landenSeq_mem_Ioo hr k
    have hb : b ∈ Ioo (0 : ℝ) 1 := landenSeq_mem_Ioo hr' (-(k : ℤ))
    have h1b2 : 1 - b ^ 2 = a ^ 2 := by linarith
    have hsb : √(1 - b ^ 2) = a := by rw [h1b2, sqrt_sq ha.1.le]
    rw [landenStepUp_def, landenStepDown_def, hsb, div_pow, mul_pow, sq_sqrt ha.1.le, div_pow]
    have ha1 : 1 + a ≠ 0 := by linarith [ha.1]
    field_simp [ha1]
    have hb4 : (b ^ 2) ^ 2 = (1 - a ^ 2) ^ 2 := by
      linear_combination (b ^ 2 + 1 - a ^ 2) * ih
    linear_combination hb4

/-- Proposition 2.3(2) (`\eqref{2nd Iden}`): for $r \in (0, 1)$ and $p \in \mathbb{N}$,
$L(r, p - 1) = \frac{1 - L(r', -p)}{1 + L(r', -p)}$, where $r' = \sqrt{1 - r^2}$. -/
theorem landenSeq_sub_one_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℕ) :
    landenSeq r ((p : ℤ) - 1) =
      (1 - landenSeq √(1 - r ^ 2) (-p : ℤ)) / (1 + landenSeq √(1 - r ^ 2) (-p : ℤ)) := by
  have hr' : √(1 - r ^ 2) ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hr
  have ha := landenSeq_mem_Ioo hr p
  have hb := landenSeq_mem_Ioo hr' (-p : ℤ)
  have hpyth := landenSeq_sq_add_landenSeq_compl_sq_eq_one hr p
  set a := landenSeq r p
  set b := landenSeq √(1 - r ^ 2) (-p : ℤ)
  have h1a2 : 1 - a ^ 2 = b ^ 2 := by linarith
  have hsa : √(1 - a ^ 2) = b := by rw [h1a2, sqrt_sq hb.1.le]
  rw [landenSeq_sub_one hr p, landenStepDown_def, hsa, div_pow]
  have ha1 : 1 + b ≠ 0 := by linarith [hb.1]
  field_simp [ha1]
  linear_combination hpyth

/-- Remark 2.4: for $r \in (0, 1)$ and $p \in \mathbb{N}$,
$L(r, p + 1) = \sqrt{1 - L(r', -p - 1)^2} > \sqrt{1 - (r')^{2^{p + 1}}}$,
where $r' = \sqrt{1 - r^2}$. -/
theorem sqrt_one_sub_rpow_lt_landenSeq_succ {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (p : ℕ) :
    let r' := √(1 - r ^ 2)
    √(1 - r' ^ (2 ^ (p + 1))) < landenSeq r ((p + 1 : ℕ) : ℤ) ∧
      landenSeq r ((p + 1 : ℕ) : ℤ) = √(1 - landenSeq r' (-((p + 1 : ℕ) : ℤ)) ^ 2) := by
  dsimp only
  set r' := √(1 - r ^ 2)
  have hr' : r' ∈ Ioo (0 : ℝ) 1 := sqrt_one_sub_sq_mem_Ioo hr
  have hpyth := landenSeq_sq_add_landenSeq_compl_sq_eq_one hr (p + 1)
  have ha := landenSeq_mem_Ioo hr ((p + 1 : ℕ) : ℤ)
  have hb := landenSeq_mem_Ioo hr' (-((p + 1 : ℕ) : ℤ))
  have heq : landenSeq r ((p + 1 : ℕ) : ℤ) =
      √(1 - landenSeq r' (-((p + 1 : ℕ) : ℤ)) ^ 2) := by
    have h1 : 1 - landenSeq r' (-((p + 1 : ℕ) : ℤ)) ^ 2 =
        landenSeq r ((p + 1 : ℕ) : ℤ) ^ 2 := by
      linarith
    rw [h1, sqrt_sq ha.1.le]
  refine ⟨?_, heq⟩
  rw [heq]
  have hlt := (landenSeq_neg_succ_lt_rpow hr' p).1
  have hsq_lt : landenSeq r' (-((p + 1 : ℕ) : ℤ)) ^ 2 < (r' ^ (2 ^ p)) ^ 2 :=
    sq_lt_sq.mpr (by
      rw [abs_of_pos hb.1, abs_of_pos (pow_pos hr'.1 _)]
      exact hlt)
  rw [← pow_mul, ← pow_succ] at hsq_lt
  have hpos_rhs : 0 < 1 - r' ^ (2 ^ (p + 1)) :=
    sub_pos.2 (pow_lt_one₀ hr'.1.le hr'.2 (by positivity))
  exact sqrt_lt_sqrt hpos_rhs.le (by linarith)

end Papers.arxiv_2212_09336
