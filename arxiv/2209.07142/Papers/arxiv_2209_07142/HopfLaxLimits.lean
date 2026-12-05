module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ErfcLimit
public import Papers.arxiv_2209_07142.CurvesBasic
public import Papers.arxiv_2209_07142.RegionRepresentations

/-!
# Hopf–Lax Tie Finiteness, Exponent Comparisons, and Universal 3-Mode Limits

This module formalizes three core ingredients for the vanishing-viscosity limit analysis of the
two-point-source adhesion system in Abhishek Das's paper `arXiv:2209.07142v1`:

1. Finiteness of the set of Hopf–Lax tie points (`finite_hopfLax_ties`).
2. The 18 interval-specific equivalence characterizations comparing `expLeft`, `expMid`, and
   `expRight` on `(-∞, a)`, `(a, b)`, and `(b, ∞)`.
3. The universal 3-mode Hopf–Lax vanishing-viscosity convergence theorem for
   `(viscousVelocity, viscousPotentialR)` across all five spatial regions `(-∞, a)`, `(a, c)`,
   `(c, b)`, `(b, d)`, and `(d, ∞)`.

## Main declarations

* `Papers.arxiv_2209_07142.finite_hopfLax_ties`: finiteness of all Hopf–Lax tie points at
  `t > 0`.
* `Papers.arxiv_2209_07142.expLeft_lt_expMid_of_lt`, ...,
  `Papers.arxiv_2209_07142.expRight_lt_expLeft_of_gt`: 18 exponent comparison equivalences on
  `(-∞, a)`, `(a, b)`, and `(b, ∞)`.
* `Papers.arxiv_2209_07142.tendsto_viscous_of_expLeft_lt`,
  `Papers.arxiv_2209_07142.tendsto_viscous_of_expMid_lt`,
  `Papers.arxiv_2209_07142.tendsto_viscous_of_expRight_lt`: universal 3-mode vanishing-viscosity
  convergence of `viscousVelocity` and `viscousPotentialR` as `ε → 0⁺`.

## Source correspondence

* `Interaction_between_two_delta_waves.tex` (`arXiv:2209.07142v1`):
  Section 2 and Cases 1–5 vanishing-viscosity limit analysis (lines 961–1124 and Section 3).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Finiteness of Hopf–Lax Tie Sets -/

section FiniteTies

private lemma eq_of_sq_div_eq {c t x y : ℝ} (ht : 0 < t)
    (heq : (x - c) ^ 2 / (2 * t) = (y - c) ^ 2 / (2 * t)) (hne : x + y - 2 * c ≠ 0) :
    x = y := by
  have h2t : (2 * t) ≠ 0 := by positivity
  have hsq : (x - c) ^ 2 = (y - c) ^ 2 := by
    calc
      (x - c) ^ 2 = (x - c) ^ 2 / (2 * t) * (2 * t) := (div_mul_cancel₀ _ h2t).symm
      _ = (y - c) ^ 2 / (2 * t) * (2 * t) := by rw [heq]
      _ = (y - c) ^ 2 := div_mul_cancel₀ _ h2t
  have hfac : (x - y) * (x + y - 2 * c) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

private lemma eq_of_diff_sq_div_eq {a b t x y : ℝ} (hab : a < b) (ht : 0 < t)
    (heq : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) = ((y - a) ^ 2 - (y - b) ^ 2) / (2 * t)) :
    x = y := by
  have h2t : (2 * t) ≠ 0 := by positivity
  have hdiff : (x - a) ^ 2 - (x - b) ^ 2 = (y - a) ^ 2 - (y - b) ^ 2 := by
    calc
      (x - a) ^ 2 - (x - b) ^ 2
        = ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) * (2 * t) := (div_mul_cancel₀ _ h2t).symm
      _ = ((y - a) ^ 2 - (y - b) ^ 2) / (2 * t) * (2 * t) := by rw [heq]
      _ = (y - a) ^ 2 - (y - b) ^ 2 := div_mul_cancel₀ _ h2t
  have hfac : 2 * (b - a) * (x - y) = 0 := by linarith
  have hba : 2 * (b - a) ≠ 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hba)

private lemma finite_of_regions {a b : ℝ} {S : Set ℝ}
    (h1 : (S ∩ Set.Iio a).Subsingleton) (h2 : (S ∩ Set.Ioo a b).Subsingleton)
    (h3 : (S ∩ Set.Ioi b).Subsingleton) : S.Finite := by
  have hcov : S ⊆ (S ∩ Set.Iio a) ∪ {a} ∪ (S ∩ Set.Ioo a b) ∪ {b} ∪ (S ∩ Set.Ioi b) := by
    intro x hx
    rcases lt_trichotomy x a with hxa | rfl | hax
    · left; left; left; left; exact ⟨hx, hxa⟩
    · left; left; left; right; rfl
    · rcases lt_trichotomy x b with hxb | rfl | hbx
      · left; left; right; exact ⟨hx, hax, hxb⟩
      · left; right; rfl
      · right; exact ⟨hx, hbx⟩
  exact ((((h1.finite.union (Set.finite_singleton a)).union h2.finite).union
    (Set.finite_singleton b)).union h3.finite).subset hcov

/-- The set of Hopf–Lax tie points where any two of `expLeft`, `expMid`, `expRight` agree is
finite whenever `a < b` and `0 < t`. -/
theorem finite_hopfLax_ties {a b u_a u_b t : ℝ} (hab : a < b) (ht : 0 < t) :
    {x : ℝ | expLeft a x t = expMid a b u_a x t ∨
      expMid a b u_a x t = expRight b u_a u_b x t ∨
      expLeft a x t = expRight b u_a u_b x t}.Finite := by
  have hLM : {x : ℝ | expLeft a x t = expMid a b u_a x t}.Finite := by
    refine finite_of_regions (a := a) (b := b) ?_ ?_ ?_
    · intro x hx y hy
      have hx' : expLeft a x t = expMid a b u_a x t := hx.1
      have hy' : expLeft a y t = expMid a b u_a y t := hy.1
      have hxa : x < a := hx.2
      have hya : y < a := hy.2
      rw [expLeft_of_le hxa.le, expMid_of_lt hxa,
        show (a - x) ^ 2 = (x - a) ^ 2 by ring] at hx'
      rw [expLeft_of_le hya.le, expMid_of_lt hya,
        show (a - y) ^ 2 = (y - a) ^ 2 by ring] at hy'
      exact eq_of_sq_div_eq (c := a) ht (by linarith) (by linarith)
    · intro x hx y hy
      have hx' : expLeft a x t = expMid a b u_a x t := hx.1
      have hy' : expLeft a y t = expMid a b u_a y t := hy.1
      have hax : a < x := hx.2.1
      have hxb : x < b := hx.2.2
      have hay : a < y := hy.2.1
      have hyb : y < b := hy.2.2
      rw [expLeft_of_lt hax, expMid_of_mem_Icc hax.le hxb.le] at hx'
      rw [expLeft_of_lt hay, expMid_of_mem_Icc hay.le hyb.le] at hy'
      exact eq_of_sq_div_eq (c := a) ht (by linarith) (by linarith)
    · intro x hx y hy
      have hx' : expLeft a x t = expMid a b u_a x t := hx.1
      have hy' : expLeft a y t = expMid a b u_a y t := hy.1
      have hbx : b < x := hx.2
      have hby : b < y := hy.2
      rw [expLeft_of_lt (hab.trans hbx), expMid_of_gt hab.le hbx] at hx'
      rw [expLeft_of_lt (hab.trans hby), expMid_of_gt hab.le hby] at hy'
      exact eq_of_diff_sq_div_eq hab ht (by
        linarith [sub_div ((x - a) ^ 2) ((x - b) ^ 2) (2 * t),
          sub_div ((y - a) ^ 2) ((y - b) ^ 2) (2 * t)])
  have hMR : {x : ℝ | expMid a b u_a x t = expRight b u_a u_b x t}.Finite := by
    refine finite_of_regions (a := a) (b := b) ?_ ?_ ?_
    · intro x hx y hy
      have hx' : expMid a b u_a x t = expRight b u_a u_b x t := hx.1
      have hy' : expMid a b u_a y t = expRight b u_a u_b y t := hy.1
      have hxa : x < a := hx.2
      have hya : y < a := hy.2
      rw [expMid_of_lt hxa, expRight_of_lt (hxa.trans hab),
        show (a - x) ^ 2 = (x - a) ^ 2 by ring,
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at hx'
      rw [expMid_of_lt hya, expRight_of_lt (hya.trans hab),
        show (a - y) ^ 2 = (y - a) ^ 2 by ring,
        show (b - y) ^ 2 = (y - b) ^ 2 by ring] at hy'
      exact eq_of_diff_sq_div_eq hab ht (by
        linarith [sub_div ((x - a) ^ 2) ((x - b) ^ 2) (2 * t),
          sub_div ((y - a) ^ 2) ((y - b) ^ 2) (2 * t)])
    · intro x hx y hy
      have hx' : expMid a b u_a x t = expRight b u_a u_b x t := hx.1
      have hy' : expMid a b u_a y t = expRight b u_a u_b y t := hy.1
      have hax : a < x := hx.2.1
      have hxb : x < b := hx.2.2
      have hay : a < y := hy.2.1
      have hyb : y < b := hy.2.2
      rw [expMid_of_mem_Icc hax.le hxb.le, expRight_of_lt hxb,
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at hx'
      rw [expMid_of_mem_Icc hay.le hyb.le, expRight_of_lt hyb,
        show (b - y) ^ 2 = (y - b) ^ 2 by ring] at hy'
      exact eq_of_sq_div_eq (c := b) ht (by linarith) (by linarith)
    · intro x hx y hy
      have hx' : expMid a b u_a x t = expRight b u_a u_b x t := hx.1
      have hy' : expMid a b u_a y t = expRight b u_a u_b y t := hy.1
      have hbx : b < x := hx.2
      have hby : b < y := hy.2
      rw [expMid_of_gt hab.le hbx, expRight_of_le hbx.le] at hx'
      rw [expMid_of_gt hab.le hby, expRight_of_le hby.le] at hy'
      exact eq_of_sq_div_eq (c := b) ht (by linarith) (by linarith)
  have hLR : {x : ℝ | expLeft a x t = expRight b u_a u_b x t}.Finite := by
    refine finite_of_regions (a := a) (b := b) ?_ ?_ ?_
    · intro x hx y hy
      have hx' : expLeft a x t = expRight b u_a u_b x t := hx.1
      have hy' : expLeft a y t = expRight b u_a u_b y t := hy.1
      have hxa : x < a := hx.2
      have hya : y < a := hy.2
      rw [expLeft_of_le hxa.le, expRight_of_lt (hxa.trans hab),
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at hx'
      rw [expLeft_of_le hya.le, expRight_of_lt (hya.trans hab),
        show (b - y) ^ 2 = (y - b) ^ 2 by ring] at hy'
      exact eq_of_sq_div_eq (c := b) ht (by linarith)
        (by linarith [hxa.trans hab, hya.trans hab])
    · intro x hx y hy
      have hx' : expLeft a x t = expRight b u_a u_b x t := hx.1
      have hy' : expLeft a y t = expRight b u_a u_b y t := hy.1
      have hax : a < x := hx.2.1
      have hxb : x < b := hx.2.2
      have hay : a < y := hy.2.1
      have hyb : y < b := hy.2.2
      rw [expLeft_of_lt hax, expRight_of_lt hxb,
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at hx'
      rw [expLeft_of_lt hay, expRight_of_lt hyb,
        show (b - y) ^ 2 = (y - b) ^ 2 by ring] at hy'
      exact eq_of_diff_sq_div_eq hab ht (by
        linarith [sub_div ((x - a) ^ 2) ((x - b) ^ 2) (2 * t),
          sub_div ((y - a) ^ 2) ((y - b) ^ 2) (2 * t)])
    · intro x hx y hy
      have hx' : expLeft a x t = expRight b u_a u_b x t := hx.1
      have hy' : expLeft a y t = expRight b u_a u_b y t := hy.1
      have hbx : b < x := hx.2
      have hby : b < y := hy.2
      rw [expLeft_of_lt (hab.trans hbx), expRight_of_le hbx.le] at hx'
      rw [expLeft_of_lt (hab.trans hby), expRight_of_le hby.le] at hy'
      exact eq_of_sq_div_eq (c := a) ht (by linarith)
        (by linarith [hab.trans hbx, hab.trans hby])
  simpa only [Set.ofPred_or] using hLM.union (hMR.union hLR)

end FiniteTies

/-! ### 2. Region Exponent Comparison Equivalences -/

section ExponentComparisons

private lemma sq_div_lt_iff {d c t : ℝ} (ht : 0 < t) :
    d ^ 2 / (2 * t) < c ↔ d ^ 2 < 2 * c * t := by
  rw [div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private lemma lt_sq_div_iff {d c t : ℝ} (ht : 0 < t) :
    c < d ^ 2 / (2 * t) ↔ 2 * c * t < d ^ 2 := by
  rw [lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

private lemma linear_cmp_iff {a b c x t : ℝ} (hab : a < b) (ht : 0 < t) :
    ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) < c ↔ x < (a + b) / 2 + (c / (b - a)) * t := by
  have ht2 : 0 < 2 * t := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hid : (x - a) ^ 2 - (x - b) ^ 2 = 2 * (b - a) * (x - (a + b) / 2) := by ring
  rw [hid, div_lt_iff₀ ht2]
  constructor <;> intro h
  · have h1 : (b - a) * (x - (a + b) / 2) < c * t := by linarith
    have h2 : x - (a + b) / 2 < (c * t) / (b - a) := (lt_div_iff₀' hba).mpr h1
    linarith [show (c * t) / (b - a) = (c / (b - a)) * t by ring]
  · have h1 : x - (a + b) / 2 < (c * t) / (b - a) := by
      linarith [show (c * t) / (b - a) = (c / (b - a)) * t by ring]
    have h2 := (lt_div_iff₀' hba).mp h1
    linarith

private lemma linear_cmp_iff_gt {a b c x t : ℝ} (hab : a < b) (ht : 0 < t) :
    c < ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) ↔ (a + b) / 2 + (c / (b - a)) * t < x := by
  have ht2 : 0 < 2 * t := by positivity
  have hba : 0 < b - a := sub_pos.mpr hab
  have hid : (x - a) ^ 2 - (x - b) ^ 2 = 2 * (b - a) * (x - (a + b) / 2) := by ring
  rw [hid, lt_div_iff₀ ht2]
  constructor <;> intro h
  · have h1 : c * t < (b - a) * (x - (a + b) / 2) := by linarith
    have h2 : (c * t) / (b - a) < x - (a + b) / 2 := (div_lt_iff₀' hba).mpr h1
    linarith [show (c * t) / (b - a) = (c / (b - a)) * t by ring]
  · have h1 : (c * t) / (b - a) < x - (a + b) / 2 := by
      linarith [show (c * t) / (b - a) = (c / (b - a)) * t by ring]
    have h2 := (div_lt_iff₀' hba).mp h1
    linarith

/-- Comparison `expLeft < expMid` on `x < a`. -/
theorem expLeft_lt_expMid_of_lt {a b u_a x t : ℝ} (hxa : x < a) (ht : 0 < t) :
    expLeft a x t < expMid a b u_a x t ↔ -2 * u_a * t < (a - x) ^ 2 := by
  rw [expLeft_of_le hxa.le, expMid_of_lt hxa, ← sub_lt_iff_lt_add', zero_sub, lt_sq_div_iff ht]
  constructor <;> intro h <;> linarith

/-- Comparison `expMid < expLeft` on `x < a`. -/
theorem expMid_lt_expLeft_of_lt {a b u_a x t : ℝ} (hxa : x < a) (ht : 0 < t) :
    expMid a b u_a x t < expLeft a x t ↔ (a - x) ^ 2 < -2 * u_a * t := by
  rw [expLeft_of_le hxa.le, expMid_of_lt hxa, ← lt_sub_iff_add_lt', zero_sub, sq_div_lt_iff ht]
  constructor <;> intro h <;> linarith

/-- Comparison `expLeft < expRight` on `x < a` (with `a < b`). -/
theorem expLeft_lt_expRight_of_lt {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a) (ht : 0 < t) :
    expLeft a x t < expRight b u_a u_b x t ↔ -2 * (u_a + u_b) * t < (b - x) ^ 2 := by
  rw [expLeft_of_le hxa.le, expRight_of_lt (hxa.trans hab), ← sub_lt_iff_lt_add', zero_sub,
    lt_sq_div_iff ht]
  constructor <;> intro h <;> linarith

/-- Comparison `expRight < expLeft` on `x < a` (with `a < b`). -/
theorem expRight_lt_expLeft_of_lt {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a) (ht : 0 < t) :
    expRight b u_a u_b x t < expLeft a x t ↔ (b - x) ^ 2 < -2 * (u_a + u_b) * t := by
  rw [expLeft_of_le hxa.le, expRight_of_lt (hxa.trans hab), ← lt_sub_iff_add_lt', zero_sub,
    sq_div_lt_iff ht]
  constructor <;> intro h <;> linarith

/-- Comparison `expMid < expRight` on `x < a` (with `a < b`). -/
theorem expMid_lt_expRight_of_lt {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a) (ht : 0 < t) :
    expMid a b u_a x t < expRight b u_a u_b x t ↔ x < (a + b) / 2 + (u_b / (b - a)) * t := by
  rw [expMid_of_lt hxa, expRight_of_lt (hxa.trans hab), ← linear_cmp_iff hab ht]
  have hid : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) =
      (a - x) ^ 2 / (2 * t) - (b - x) ^ 2 / (2 * t) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Comparison `expRight < expMid` on `x < a` (with `a < b`). -/
theorem expRight_lt_expMid_of_lt {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a) (ht : 0 < t) :
    expRight b u_a u_b x t < expMid a b u_a x t ↔ (a + b) / 2 + (u_b / (b - a)) * t < x := by
  rw [expMid_of_lt hxa, expRight_of_lt (hxa.trans hab), ← linear_cmp_iff_gt hab ht]
  have hid : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) =
      (a - x) ^ 2 / (2 * t) - (b - x) ^ 2 / (2 * t) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Comparison `expLeft < expMid` on `a < x < b`. -/
theorem expLeft_lt_expMid_of_Ioo {a b u_a x t : ℝ} (hax : a < x) (hxb : x < b) (ht : 0 < t) :
    expLeft a x t < expMid a b u_a x t ↔ (x - a) ^ 2 < 2 * u_a * t := by
  rw [expLeft_of_lt hax, expMid_of_mem_Icc hax.le hxb.le, sq_div_lt_iff ht]

/-- Comparison `expMid < expLeft` on `a < x < b`. -/
theorem expMid_lt_expLeft_of_Ioo {a b u_a x t : ℝ} (hax : a < x) (hxb : x < b) (ht : 0 < t) :
    expMid a b u_a x t < expLeft a x t ↔ 2 * u_a * t < (x - a) ^ 2 := by
  rw [expLeft_of_lt hax, expMid_of_mem_Icc hax.le hxb.le, lt_sq_div_iff ht]

/-- Comparison `expMid < expRight` on `a < x < b`. -/
theorem expMid_lt_expRight_of_Ioo {a b u_a u_b x t : ℝ}
    (hax : a < x) (hxb : x < b) (ht : 0 < t) :
    expMid a b u_a x t < expRight b u_a u_b x t ↔ -2 * u_b * t < (b - x) ^ 2 := by
  rw [expMid_of_mem_Icc hax.le hxb.le, expRight_of_lt hxb]
  have hiff := lt_sq_div_iff (d := b - x) (c := -u_b) ht
  constructor <;> intro h
  · linarith [hiff.mp (by linarith)]
  · linarith [hiff.mpr (by linarith)]

/-- Comparison `expRight < expMid` on `a < x < b`. -/
theorem expRight_lt_expMid_of_Ioo {a b u_a u_b x t : ℝ}
    (hax : a < x) (hxb : x < b) (ht : 0 < t) :
    expRight b u_a u_b x t < expMid a b u_a x t ↔ (b - x) ^ 2 < -2 * u_b * t := by
  rw [expMid_of_mem_Icc hax.le hxb.le, expRight_of_lt hxb]
  have hiff := sq_div_lt_iff (d := b - x) (c := -u_b) ht
  constructor <;> intro h
  · linarith [hiff.mp (by linarith)]
  · linarith [hiff.mpr (by linarith)]

/-- Comparison `expLeft < expRight` on `a < x < b`. -/
theorem expLeft_lt_expRight_of_Ioo {a b u_a u_b x t : ℝ}
    (hax : a < x) (hxb : x < b) (ht : 0 < t) :
    expLeft a x t < expRight b u_a u_b x t ↔
      x < (a + b) / 2 + ((u_a + u_b) / (b - a)) * t := by
  rw [expLeft_of_lt hax, expRight_of_lt hxb, ← linear_cmp_iff (hax.trans hxb) ht]
  have hid : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) =
      (x - a) ^ 2 / (2 * t) - (b - x) ^ 2 / (2 * t) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Comparison `expRight < expLeft` on `a < x < b`. -/
theorem expRight_lt_expLeft_of_Ioo {a b u_a u_b x t : ℝ}
    (hax : a < x) (hxb : x < b) (ht : 0 < t) :
    expRight b u_a u_b x t < expLeft a x t ↔
      (a + b) / 2 + ((u_a + u_b) / (b - a)) * t < x := by
  rw [expLeft_of_lt hax, expRight_of_lt hxb, ← linear_cmp_iff_gt (hax.trans hxb) ht]
  have hid : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) =
      (x - a) ^ 2 / (2 * t) - (b - x) ^ 2 / (2 * t) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Comparison `expLeft < expMid` on `b < x` (with `a < b`). -/
theorem expLeft_lt_expMid_of_gt {a b u_a x t : ℝ} (hab : a < b) (hbx : b < x) (ht : 0 < t) :
    expLeft a x t < expMid a b u_a x t ↔ x < (a + b) / 2 + (u_a / (b - a)) * t := by
  rw [expLeft_of_lt (hab.trans hbx), expMid_of_gt hab.le hbx, ← linear_cmp_iff hab ht]
  have hid : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) =
      (x - a) ^ 2 / (2 * t) - (x - b) ^ 2 / (2 * t) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Comparison `expMid < expLeft` on `b < x` (with `a < b`). -/
theorem expMid_lt_expLeft_of_gt {a b u_a x t : ℝ} (hab : a < b) (hbx : b < x) (ht : 0 < t) :
    expMid a b u_a x t < expLeft a x t ↔ (a + b) / 2 + (u_a / (b - a)) * t < x := by
  rw [expLeft_of_lt (hab.trans hbx), expMid_of_gt hab.le hbx, ← linear_cmp_iff_gt hab ht]
  have hid : ((x - a) ^ 2 - (x - b) ^ 2) / (2 * t) =
      (x - a) ^ 2 / (2 * t) - (x - b) ^ 2 / (2 * t) := by ring
  rw [hid]
  constructor <;> intro h <;> linarith

/-- Comparison `expMid < expRight` on `b < x` (with `a < b`). -/
theorem expMid_lt_expRight_of_gt {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x) (ht : 0 < t) :
    expMid a b u_a x t < expRight b u_a u_b x t ↔ (x - b) ^ 2 < 2 * u_b * t := by
  rw [expMid_of_gt hab.le hbx, expRight_of_le hbx.le]
  have hiff := sq_div_lt_iff (d := x - b) (c := u_b) ht
  constructor <;> intro h
  · linarith [hiff.mp (by linarith)]
  · linarith [hiff.mpr (by linarith)]

/-- Comparison `expRight < expMid` on `b < x` (with `a < b`). -/
theorem expRight_lt_expMid_of_gt {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x) (ht : 0 < t) :
    expRight b u_a u_b x t < expMid a b u_a x t ↔ 2 * u_b * t < (x - b) ^ 2 := by
  rw [expMid_of_gt hab.le hbx, expRight_of_le hbx.le]
  have hiff := lt_sq_div_iff (d := x - b) (c := u_b) ht
  constructor <;> intro h
  · linarith [hiff.mp (by linarith)]
  · linarith [hiff.mpr (by linarith)]

/-- Comparison `expLeft < expRight` on `b < x` (with `a < b`). -/
theorem expLeft_lt_expRight_of_gt {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x) (ht : 0 < t) :
    expLeft a x t < expRight b u_a u_b x t ↔ (x - a) ^ 2 < 2 * (u_a + u_b) * t := by
  rw [expLeft_of_lt (hab.trans hbx), expRight_of_le hbx.le, sq_div_lt_iff ht]

/-- Comparison `expRight < expLeft` on `b < x` (with `a < b`). -/
theorem expRight_lt_expLeft_of_gt {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x) (ht : 0 < t) :
    expRight b u_a u_b x t < expLeft a x t ↔ 2 * (u_a + u_b) * t < (x - a) ^ 2 := by
  rw [expLeft_of_lt (hab.trans hbx), expRight_of_le hbx.le, lt_sq_div_iff ht]

end ExponentComparisons

/-! ### 3. Universal 3-Mode Hopf–Lax Vanishing-Viscosity Limits -/

section UniversalLimits

/-! #### Elementary Quadratic Ordering and Pivot Quotient Building Blocks -/

private lemma sq_div_pos_of_ne {x p t : ℝ} (ht : 0 < t) (hxp : x ≠ p) :
    0 < (x - p) ^ 2 / (2 * t) :=
  div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxp)) (by positivity)

private lemma sq_div_lt_of_lt_lt {x p q t : ℝ} (ht : 0 < t) (hxp : x < p) (hpq : p < q) :
    (x - p) ^ 2 / (2 * t) < (x - q) ^ 2 / (2 * t) := by
  have h1 : 0 < p - x := sub_pos.mpr hxp
  have h2 : p - x < q - x := by linarith
  have hsq : (x - p) ^ 2 < (x - q) ^ 2 := by
    nlinarith [show (x - p) ^ 2 = (p - x) ^ 2 by ring,
      show (x - q) ^ 2 = (q - x) ^ 2 by ring]
  exact div_lt_div_of_pos_right hsq (by positivity)

private lemma sq_div_lt_of_gt_gt {x p q t : ℝ} (ht : 0 < t) (hqp : q < p) (hpx : p < x) :
    (x - p) ^ 2 / (2 * t) < (x - q) ^ 2 / (2 * t) := by
  have h1 : 0 < x - p := sub_pos.mpr hpx
  have h2 : x - p < x - q := by linarith
  have hsq : (x - p) ^ 2 < (x - q) ^ 2 := by nlinarith
  exact div_lt_div_of_pos_right hsq (by positivity)

private lemma tendsto_div_of_pivot_pos {f g p : ℝ → ℝ} {L₁ L₂ : ℝ} (hL₂ : L₂ ≠ 0)
    (hp : ∀ᶠ ε in 𝓝[>] 0, 0 < p ε)
    (hf : Tendsto (fun ε ↦ f ε / p ε) (𝓝[>] 0) (𝓝 L₁))
    (hg : Tendsto (fun ε ↦ g ε / p ε) (𝓝[>] 0) (𝓝 L₂)) :
    Tendsto (fun ε ↦ f ε / g ε) (𝓝[>] 0) (𝓝 (L₁ / L₂)) := by
  refine (hf.div hg hL₂).congr' ?_
  filter_upwards [hp] with ε hε
  simp only [Pi.div_apply]
  field_simp [hε.ne']

private lemma tendsto_weighted_paperErfc_div_exp_zero {t x p α β : ℝ} (ht : 0 < t)
    (h : α < (x - p) ^ 2 / (2 * t) + β) :
    Tendsto (fun ε ↦
        (Real.exp (-β / ε) * paperErfc (|x - p| / Real.sqrt (2 * t * ε))) /
          Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_exp_mul_paperErfc_zero ht (α := β) (β := α) h).congr fun ε ↦ ?_
  rw [mul_div_right_comm, ← Real.exp_sub]
  congr 2; ring

private lemma tendsto_exp_div_weighted_paperErfc_zero {t x p α β : ℝ} (ht : 0 < t)
    (h : (x - p) ^ 2 / (2 * t) + β < α) :
    Tendsto (fun ε ↦
        Real.exp (-α / ε) /
          (Real.exp (-β / ε) * paperErfc (|x - p| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_exp_mul_paperErfc_atTop ht h)).congr fun ε ↦ ?_
  have hexp : Real.exp (-((α - β) / ε)) = Real.exp (-α / ε) / Real.exp (-β / ε) := by
    rw [← Real.exp_sub]; congr 1; ring
  simp only [Function.comp_apply]
  rw [mul_inv, ← Real.exp_neg, hexp, ← div_eq_mul_inv, div_div]

private lemma tendsto_gauss_div_exp_zero {t x p α β : ℝ} (ht : 0 < t)
    (h : α < (x - p) ^ 2 / (2 * t) + β) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          Real.exp (-(|x - p| / Real.sqrt (2 * t * ε)) ^ 2) * Real.exp (-β / ε)) /
          Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_weighted_gauss_div_exp_zero ht (α := β) (β := α) h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hexp : Real.exp (-((x - p) ^ 2 / (2 * t * ε)) + (α - β) / ε) =
      Real.exp (-((x - p) ^ 2 / (2 * t * ε))) * Real.exp (-β / ε) / Real.exp (-α / ε) := by
    rw [mul_div_assoc, ← Real.exp_sub, ← Real.exp_add]; congr 1; ring
  rw [← exp_neg_sq_div_two_mul_eq ht hε, hexp]; ring

private lemma tendsto_gauss_div_weighted_paperErfc_self {t x p α : ℝ}
    (ht : 0 < t) (hxp : x ≠ p) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          Real.exp (-(|x - p| / Real.sqrt (2 * t * ε)) ^ 2) * Real.exp (-α / ε)) /
          (Real.exp (-α / ε) * paperErfc (|x - p| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 (|x - p| / t)) := by
  refine (tendsto_gauss_div_paperErfc_self ht hxp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [← exp_neg_sq_div_two_mul_eq ht hε]
  have he : Real.exp (-α / ε) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [he]

private lemma tendsto_gauss_div_weighted_paperErfc_zero {t x p q α β : ℝ}
    (ht : 0 < t) (hxq : x ≠ q) (h : (x - q) ^ 2 / (2 * t) + β < (x - p) ^ 2 / (2 * t) + α) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          Real.exp (-(|x - p| / Real.sqrt (2 * t * ε)) ^ 2) * Real.exp (-α / ε)) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_weighted_gauss_div_paperErfc_zero ht hxq h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hexp : Real.exp (-((x - p) ^ 2 / (2 * t * ε)) - α / ε) =
      Real.exp (-((x - p) ^ 2 / (2 * t * ε))) * Real.exp (-α / ε) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← exp_neg_sq_div_two_mul_eq ht hε, hexp]; ring

/-! #### Velocity Numerator Limits Across Exponential and Weighted-Erfc Pivots -/

private lemma tendsto_velNum_div_exp_zero {a b u_a u_b x t α : ℝ} (ht : 0 < t)
    (h1 : α < (x - a) ^ 2 / (2 * t))
    (h2 : α < (x - a) ^ 2 / (2 * t) + u_a)
    (h3 : α < (x - b) ^ 2 / (2 * t) + u_a)
    (h4 : α < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
            Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
              (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)))) /
          Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 0) := by
  have t1 := tendsto_gauss_div_exp_zero (p := a) (α := α) (β := 0) ht (by simpa using h1)
  have t2 := tendsto_gauss_div_exp_zero (p := a) (α := α) (β := u_a) ht h2
  have t3 := tendsto_gauss_div_exp_zero (p := b) (α := α) (β := u_a) ht h3
  have t4 := tendsto_gauss_div_exp_zero (p := b) (α := α) (β := u_a + u_b) ht h4
  have hlim := ((t1.sub t2).add t3).sub t4
  simp only [add_zero, sub_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring

private lemma tendsto_velNum_div_P_a_zero {a b u_a u_b x t : ℝ} (ht : 0 < t) (hxa : x ≠ a)
    (h12 : (x - a) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) + u_a)
    (h13 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + u_a)
    (h14 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
            Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
              (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)))) /
          (Real.exp (-0 / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 (|x - a| / t)) := by
  have t1 := tendsto_gauss_div_weighted_paperErfc_self (p := a) (α := 0) ht hxa
  have t2 := tendsto_gauss_div_weighted_paperErfc_zero (p := a) (q := a) (α := u_a) (β := 0)
    ht hxa (by linarith)
  have t3 := tendsto_gauss_div_weighted_paperErfc_zero (p := b) (q := a) (α := u_a) (β := 0)
    ht hxa (by linarith)
  have t4 := tendsto_gauss_div_weighted_paperErfc_zero (p := b) (q := a) (α := u_a + u_b)
    (β := 0) ht hxa (by linarith)
  have hlim := ((t1.sub t2).add t3).sub t4
  simp only [add_zero, sub_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, one_mul]; ring

private lemma tendsto_velNum_div_P_a_ua {a b u_a u_b x t : ℝ} (ht : 0 < t) (hxa : x ≠ a)
    (h21 : (x - a) ^ 2 / (2 * t) + u_a < (x - a) ^ 2 / (2 * t))
    (h23 : (x - a) ^ 2 / (2 * t) + u_a < (x - b) ^ 2 / (2 * t) + u_a)
    (h24 : (x - a) ^ 2 / (2 * t) + u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
            Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
              (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)))) /
          (Real.exp (-u_a / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 (-(|x - a| / t))) := by
  have t1 := tendsto_gauss_div_weighted_paperErfc_zero (p := a) (q := a) (α := 0) (β := u_a)
    ht hxa (by linarith)
  have t2 := tendsto_gauss_div_weighted_paperErfc_self (p := a) (α := u_a) ht hxa
  have t3 := tendsto_gauss_div_weighted_paperErfc_zero (p := b) (q := a) (α := u_a) (β := u_a)
    ht hxa h23
  have t4 := tendsto_gauss_div_weighted_paperErfc_zero (p := b) (q := a) (α := u_a + u_b)
    (β := u_a) ht hxa h24
  have hlim := ((t1.sub t2).add t3).sub t4
  simp only [zero_sub, add_zero, sub_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring

private lemma tendsto_velNum_div_P_b_ua {a b u_a u_b x t : ℝ} (ht : 0 < t) (hxb : x ≠ b)
    (h31 : (x - b) ^ 2 / (2 * t) + u_a < (x - a) ^ 2 / (2 * t))
    (h32 : (x - b) ^ 2 / (2 * t) + u_a < (x - a) ^ 2 / (2 * t) + u_a)
    (h34 : (x - b) ^ 2 / (2 * t) + u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
            Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
              (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)))) /
          (Real.exp (-u_a / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 (|x - b| / t)) := by
  have t1 := tendsto_gauss_div_weighted_paperErfc_zero (p := a) (q := b) (α := 0) (β := u_a)
    ht hxb (by linarith)
  have t2 := tendsto_gauss_div_weighted_paperErfc_zero (p := a) (q := b) (α := u_a) (β := u_a)
    ht hxb h32
  have t3 := tendsto_gauss_div_weighted_paperErfc_self (p := b) (α := u_a) ht hxb
  have t4 := tendsto_gauss_div_weighted_paperErfc_zero (p := b) (q := b) (α := u_a + u_b)
    (β := u_a) ht hxb h34
  have hlim := ((t1.sub t2).add t3).sub t4
  simp only [sub_zero, zero_add] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring

private lemma tendsto_velNum_div_P_b_uab {a b u_a u_b x t : ℝ} (ht : 0 < t) (hxb : x ≠ b)
    (h41 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - a) ^ 2 / (2 * t))
    (h42 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - a) ^ 2 / (2 * t) + u_a)
    (h43 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - b) ^ 2 / (2 * t) + u_a) :
    Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
            Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
              (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)))) /
          (Real.exp (-(u_a + u_b) / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 (-(|x - b| / t))) := by
  have t1 := tendsto_gauss_div_weighted_paperErfc_zero (p := a) (q := b) (α := 0)
    (β := u_a + u_b) ht hxb (by linarith)
  have t2 := tendsto_gauss_div_weighted_paperErfc_zero (p := a) (q := b) (α := u_a)
    (β := u_a + u_b) ht hxb h42
  have t3 := tendsto_gauss_div_weighted_paperErfc_zero (p := b) (q := b) (α := u_a)
    (β := u_a + u_b) ht hxb h43
  have t4 := tendsto_gauss_div_weighted_paperErfc_self (p := b) (α := u_a + u_b) ht hxb
  have hlim := ((t1.sub t2).add t3).sub t4
  simp only [sub_zero, add_zero, zero_sub] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one]; ring

/-! #### Generic Pivot-Division Combinators -/

private lemma tendsto_const_mul_exp_div_self (c α : ℝ) :
    Tendsto (fun ε ↦ c * Real.exp (-α / ε) / Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 c) :=
  (tendsto_const_nhds (x := c)).congr fun ε ↦ by
    rw [mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

private lemma tendsto_zero_mul_exp_div (α₀ α : ℝ) :
    Tendsto (fun ε ↦ (0 : ℝ) * Real.exp (-α₀ / ε) / Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_mul, zero_div] using tendsto_const_nhds (x := (0 : ℝ))

private lemma tendsto_const_mul_exp_div_weighted_paperErfc_zero {t x q c α₀ β : ℝ}
    (ht : 0 < t) (h : (x - q) ^ 2 / (2 * t) + β < α₀) :
    Tendsto (fun ε ↦
        c * Real.exp (-α₀ / ε) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim := (tendsto_exp_div_weighted_paperErfc_zero ht h).const_mul c
  rw [mul_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  rw [mul_div_assoc]

private lemma tendsto_zero_mul_exp_div_weighted_paperErfc (x q t α₀ β : ℝ) :
    Tendsto (fun ε ↦
        (0 : ℝ) * Real.exp (-α₀ / ε) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_mul, zero_div] using tendsto_const_nhds (x := (0 : ℝ))

private lemma tendsto_comb4_div_exp {x t α₀ α L₀ c₀ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ β₁ β₂ β₃ β₄ : ℝ}
    (ht : 0 < t)
    (h0 : Tendsto (fun ε ↦ c₀ * Real.exp (-α₀ / ε) / Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 L₀))
    (h1 : α < (x - p₁) ^ 2 / (2 * t) + β₁) (h2 : α < (x - p₂) ^ 2 / (2 * t) + β₂)
    (h3 : α < (x - p₃) ^ 2 / (2 * t) + β₃) (h4 : α < (x - p₄) ^ 2 / (2 * t) + β₄) :
    Tendsto (fun ε ↦
        (c₀ * Real.exp (-α₀ / ε) +
          c₁ * (Real.exp (-β₁ / ε) * paperErfc (|x - p₁| / Real.sqrt (2 * t * ε))) +
          c₂ * (Real.exp (-β₂ / ε) * paperErfc (|x - p₂| / Real.sqrt (2 * t * ε))) +
          c₃ * (Real.exp (-β₃ / ε) * paperErfc (|x - p₃| / Real.sqrt (2 * t * ε))) +
          c₄ * (Real.exp (-β₄ / ε) * paperErfc (|x - p₄| / Real.sqrt (2 * t * ε)))) /
          Real.exp (-α / ε)) (𝓝[>] 0) (𝓝 L₀) := by
  have t1 := (tendsto_weighted_paperErfc_div_exp_zero ht h1).const_mul c₁
  have t2 := (tendsto_weighted_paperErfc_div_exp_zero ht h2).const_mul c₂
  have t3 := (tendsto_weighted_paperErfc_div_exp_zero ht h3).const_mul c₃
  have t4 := (tendsto_weighted_paperErfc_div_exp_zero ht h4).const_mul c₄
  have hlim := (((h0.add t1).add t2).add t3).add t4
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [add_div, mul_div_assoc]

private lemma tendsto_comb3_div_P {x t q β α₀ c₀ c_m c₁ c₂ c₃ p₁ p₂ p₃ β₁ β₂ β₃ : ℝ}
    (ht : 0 < t) (hxq : x ≠ q)
    (h0 : Tendsto (fun ε ↦
        c₀ * Real.exp (-α₀ / ε) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε)))) (𝓝[>] 0) (𝓝 0))
    (h1 : (x - q) ^ 2 / (2 * t) + β < (x - p₁) ^ 2 / (2 * t) + β₁)
    (h2 : (x - q) ^ 2 / (2 * t) + β < (x - p₂) ^ 2 / (2 * t) + β₂)
    (h3 : (x - q) ^ 2 / (2 * t) + β < (x - p₃) ^ 2 / (2 * t) + β₃) :
    Tendsto (fun ε ↦
        (c₀ * Real.exp (-α₀ / ε) +
          c_m * (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))) +
          c₁ * (Real.exp (-β₁ / ε) * paperErfc (|x - p₁| / Real.sqrt (2 * t * ε))) +
          c₂ * (Real.exp (-β₂ / ε) * paperErfc (|x - p₂| / Real.sqrt (2 * t * ε))) +
          c₃ * (Real.exp (-β₃ / ε) * paperErfc (|x - p₃| / Real.sqrt (2 * t * ε)))) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 c_m) := by
  have t1 := (tendsto_weighted_paperErfc_div_zero ht hxq h1).const_mul c₁
  have t2 := (tendsto_weighted_paperErfc_div_zero ht hxq h2).const_mul c₂
  have t3 := (tendsto_weighted_paperErfc_div_zero ht hxq h3).const_mul c₃
  have hlim := (((h0.add (tendsto_const_nhds (x := c_m))).add t1).add t2).add t3
  simp only [mul_zero, zero_add, add_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  have hD : Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε)) ≠ 0 :=
    (mul_pos (Real.exp_pos _) (paperErfc_pos _)).ne'
  simp only [add_div, mul_div_assoc, div_self hD, mul_one]

private lemma tendsto_comb4_div_P {x t q β α₀ c₀ c₁ c₂ c₃ c₄ p₁ p₂ p₃ p₄ β₁ β₂ β₃ β₄ : ℝ}
    (ht : 0 < t) (hxq : x ≠ q)
    (h0 : Tendsto (fun ε ↦
        c₀ * Real.exp (-α₀ / ε) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε)))) (𝓝[>] 0) (𝓝 0))
    (h1 : (x - q) ^ 2 / (2 * t) + β < (x - p₁) ^ 2 / (2 * t) + β₁)
    (h2 : (x - q) ^ 2 / (2 * t) + β < (x - p₂) ^ 2 / (2 * t) + β₂)
    (h3 : (x - q) ^ 2 / (2 * t) + β < (x - p₃) ^ 2 / (2 * t) + β₃)
    (h4 : (x - q) ^ 2 / (2 * t) + β < (x - p₄) ^ 2 / (2 * t) + β₄) :
    Tendsto (fun ε ↦
        (c₀ * Real.exp (-α₀ / ε) +
          c₁ * (Real.exp (-β₁ / ε) * paperErfc (|x - p₁| / Real.sqrt (2 * t * ε))) +
          c₂ * (Real.exp (-β₂ / ε) * paperErfc (|x - p₂| / Real.sqrt (2 * t * ε))) +
          c₃ * (Real.exp (-β₃ / ε) * paperErfc (|x - p₃| / Real.sqrt (2 * t * ε))) +
          c₄ * (Real.exp (-β₄ / ε) * paperErfc (|x - p₄| / Real.sqrt (2 * t * ε)))) /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have t1 := (tendsto_weighted_paperErfc_div_zero ht hxq h1).const_mul c₁
  have t2 := (tendsto_weighted_paperErfc_div_zero ht hxq h2).const_mul c₂
  have t3 := (tendsto_weighted_paperErfc_div_zero ht hxq h3).const_mul c₃
  have t4 := (tendsto_weighted_paperErfc_div_zero ht hxq h4).const_mul c₄
  have hlim := (((h0.add t1).add t2).add t3).add t4
  simp only [mul_zero, add_zero] at hlim
  refine hlim.congr fun ε ↦ ?_
  simp only [add_div, mul_div_assoc]

/-! #### Denominator Pivot Limits Across the 3 Regions -/

private lemma tendsto_denom1_div_E0 {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a)
    (ht : 0 < t) (h01 : 0 < (x - a) ^ 2 / (2 * t) + u_a)
    (h02 : 0 < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦ viscousDenom a b u_a u_b ε x t / Real.exp (-0 / ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa.ne
  have hqab : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa hab
  refine (tendsto_comb4_div_exp (α₀ := 0) (α := 0) (c₀ := Real.sqrt Real.pi)
    (c₁ := 1) (p₁ := a) (β₁ := u_a) (c₂ := -1) (p₂ := a) (β₂ := 0)
    (c₃ := 1) (p₃ := b) (β₃ := u_a + u_b) (c₄ := -1) (p₄ := b) (β₄ := u_a)
    ht (tendsto_const_mul_exp_div_self _ 0) h01 (by simpa using hqa) h02
    (h01.trans (add_lt_add_left hqab u_a))).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region1 hxa hab]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom1_div_P_a_ua {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a)
    (ht : 0 < t) (h10 : (x - a) ^ 2 / (2 * t) + u_a < 0)
    (h12 : (x - a) ^ 2 / (2 * t) + u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        viscousDenom a b u_a u_b ε x t /
          (Real.exp (-u_a / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 1) := by
  have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa.ne
  have hqab : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa hab
  refine (tendsto_comb3_div_P (q := a) (β := u_a) (α₀ := 0) (c₀ := Real.sqrt Real.pi) (c_m := 1)
    (c₁ := -1) (p₁ := a) (β₁ := 0) (c₂ := 1) (p₂ := b) (β₂ := u_a + u_b)
    (c₃ := -1) (p₃ := b) (β₃ := u_a)
    ht hxa.ne (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h10)
    (h10.trans (by simpa using hqa)) h12 (add_lt_add_left hqab u_a)).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region1 hxa hab]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom1_div_P_b_uab {a b u_a u_b x t : ℝ} (hab : a < b) (hxa : x < a)
    (ht : 0 < t) (h20 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < 0)
    (h21 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - a) ^ 2 / (2 * t) + u_a) :
    Tendsto (fun ε ↦
        viscousDenom a b u_a u_b ε x t /
          (Real.exp (-(u_a + u_b) / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 1) := by
  have hxb : x ≠ b := (hxa.trans hab).ne
  have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa.ne
  have hqab : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa hab
  refine (tendsto_comb3_div_P (q := b) (β := u_a + u_b) (α₀ := 0) (c₀ := Real.sqrt Real.pi)
    (c_m := 1) (c₁ := 1) (p₁ := a) (β₁ := u_a) (c₂ := -1) (p₂ := a) (β₂ := 0)
    (c₃ := -1) (p₃ := b) (β₃ := u_a)
    ht hxb (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h20)
    h21 (h20.trans (by simpa using hqa)) (h21.trans (add_lt_add_left hqab u_a))).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region1 hxa hab]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom23_div_P_a_zero {a b u_a u_b x t : ℝ} (hax : a < x) (hxb : x < b)
    (ht : 0 < t) (h01 : (x - a) ^ 2 / (2 * t) < u_a)
    (h02 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        viscousDenom a b u_a u_b ε x t /
          (Real.exp (-0 / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 1) := by
  have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hax.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb.ne
  refine (tendsto_comb3_div_P (q := a) (β := 0) (α₀ := u_a) (c₀ := Real.sqrt Real.pi) (c_m := 1)
    (c₁ := -1) (p₁ := a) (β₁ := u_a) (c₂ := 1) (p₂ := b) (β₂ := u_a + u_b)
    (c₃ := -1) (p₃ := b) (β₃ := u_a)
    ht hax.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht (by simpa using h01))
    (by simpa using h01.trans (lt_add_of_pos_left u_a hqa)) (by simpa using h02)
    (by simpa using h01.trans (lt_add_of_pos_left u_a hqb))).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region23 hax hxb]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom23_div_E_ua {a b u_a u_b x t : ℝ} (hax : a < x) (hxb : x < b)
    (ht : 0 < t) (h10 : u_a < (x - a) ^ 2 / (2 * t))
    (h12 : u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦ viscousDenom a b u_a u_b ε x t / Real.exp (-u_a / ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hax.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb.ne
  refine (tendsto_comb4_div_exp (α₀ := u_a) (α := u_a) (c₀ := Real.sqrt Real.pi)
    (c₁ := 1) (p₁ := a) (β₁ := 0) (c₂ := -1) (p₂ := a) (β₂ := u_a)
    (c₃ := 1) (p₃ := b) (β₃ := u_a + u_b) (c₄ := -1) (p₄ := b) (β₄ := u_a)
    ht (tendsto_const_mul_exp_div_self _ u_a) (by simpa using h10) (lt_add_of_pos_left u_a hqa)
    h12 (lt_add_of_pos_left u_a hqb)).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region23 hax hxb]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom23_div_P_b_uab {a b u_a u_b x t : ℝ} (hax : a < x) (hxb : x < b)
    (ht : 0 < t) (h20 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - a) ^ 2 / (2 * t))
    (h21 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < u_a) :
    Tendsto (fun ε ↦
        viscousDenom a b u_a u_b ε x t /
          (Real.exp (-(u_a + u_b) / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 1) := by
  have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hax.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb.ne
  refine (tendsto_comb3_div_P (q := b) (β := u_a + u_b) (α₀ := u_a) (c₀ := Real.sqrt Real.pi)
    (c_m := 1) (c₁ := 1) (p₁ := a) (β₁ := 0) (c₂ := -1) (p₂ := a) (β₂ := u_a)
    (c₃ := -1) (p₃ := b) (β₃ := u_a)
    ht hxb.ne (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h21) (by simpa using h20)
    (h21.trans (lt_add_of_pos_left u_a hqa)) (h21.trans (lt_add_of_pos_left u_a hqb))).congr
    fun ε ↦ ?_
  congr 1; rw [viscousDenom_region23 hax hxb]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom45_div_P_a_zero {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x)
    (ht : 0 < t) (h01 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + u_a)
    (h02 : (x - a) ^ 2 / (2 * t) < u_a + u_b) :
    Tendsto (fun ε ↦
        viscousDenom a b u_a u_b ε x t /
          (Real.exp (-0 / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 1) := by
  have hax : x ≠ a := (hab.trans hbx).ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqba : (x - b) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hab hbx
  refine (tendsto_comb3_div_P (q := a) (β := 0) (α₀ := u_a + u_b) (c₀ := Real.sqrt Real.pi)
    (c_m := 1) (c₁ := -1) (p₁ := a) (β₁ := u_a) (c₂ := 1) (p₂ := b) (β₂ := u_a)
    (c₃ := -1) (p₃ := b) (β₃ := u_a + u_b)
    ht hax (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht (by simpa using h02))
    (by simpa using h01.trans (add_lt_add_left hqba u_a)) (by simpa using h01)
    (by simpa using h02.trans (lt_add_of_pos_left _ hqb))).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region45 hab hbx]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom45_div_P_b_ua {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x)
    (ht : 0 < t) (h10 : (x - b) ^ 2 / (2 * t) + u_a < (x - a) ^ 2 / (2 * t))
    (h12 : (x - b) ^ 2 / (2 * t) + u_a < u_a + u_b) :
    Tendsto (fun ε ↦
        viscousDenom a b u_a u_b ε x t /
          (Real.exp (-u_a / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 1) := by
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqba : (x - b) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hab hbx
  refine (tendsto_comb3_div_P (q := b) (β := u_a) (α₀ := u_a + u_b) (c₀ := Real.sqrt Real.pi)
    (c_m := 1) (c₁ := 1) (p₁ := a) (β₁ := 0) (c₂ := -1) (p₂ := a) (β₂ := u_a)
    (c₃ := -1) (p₃ := b) (β₃ := u_a + u_b)
    ht hbx.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h12) (by simpa using h10)
    (add_lt_add_left hqba u_a) (h12.trans (lt_add_of_pos_left _ hqb))).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region45 hab hbx]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

private lemma tendsto_denom45_div_E_uab {a b u_a u_b x t : ℝ} (hab : a < b) (hbx : b < x)
    (ht : 0 < t) (h20 : u_a + u_b < (x - a) ^ 2 / (2 * t))
    (h21 : u_a + u_b < (x - b) ^ 2 / (2 * t) + u_a) :
    Tendsto (fun ε ↦ viscousDenom a b u_a u_b ε x t / Real.exp (-(u_a + u_b) / ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqba : (x - b) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hab hbx
  refine (tendsto_comb4_div_exp (α₀ := u_a + u_b) (α := u_a + u_b) (c₀ := Real.sqrt Real.pi)
    (c₁ := 1) (p₁ := a) (β₁ := 0) (c₂ := -1) (p₂ := a) (β₂ := u_a)
    (c₃ := 1) (p₃ := b) (β₃ := u_a) (c₄ := -1) (p₄ := b) (β₄ := u_a + u_b)
    ht (tendsto_const_mul_exp_div_self _ (u_a + u_b)) (by simpa using h20)
    (h21.trans (add_lt_add_left hqba u_a)) h21 (lt_add_of_pos_left _ hqb)).congr fun ε ↦ ?_
  congr 1; rw [viscousDenom_region45 hab hbx]; simp only [neg_zero, zero_div, Real.exp_zero]; ring

/-! #### Numerator `viscousNumS` Pivot Limits Across the 4 Numerator Regions -/

private lemma tendsto_numS12_div_E_zero {c b d u_a u_b ρ_c ρ_d x t α : ℝ}
    (hxc : x < c) (hcb : c < b) (hbd : b < d) (ht : 0 < t)
    (h1 : α < (x - b) ^ 2 / (2 * t) + (u_a + u_b))
    (h2 : α < (x - b) ^ 2 / (2 * t) + u_a)
    (h3 : α < (x - c) ^ 2 / (2 * t) + u_a)
    (h4 : α < (x - d) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦ viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / Real.exp (-α / ε))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_comb4_div_exp (α₀ := 0) (α := α) (c₀ := 0)
    (c₁ := ρ_c) (p₁ := b) (β₁ := u_a + u_b) (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a)
    (c₃ := ρ_c) (p₃ := c) (β₃ := u_a) (c₄ := ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht (tendsto_zero_mul_exp_div 0 α) h1 h2 h3 h4).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region12 hxc hcb hbd]; ring

private lemma tendsto_numS12_div_P_zero {c b d u_a u_b ρ_c ρ_d x t q β : ℝ}
    (hxc : x < c) (hcb : c < b) (hbd : b < d) (ht : 0 < t) (hxq : x ≠ q)
    (h1 : (x - q) ^ 2 / (2 * t) + β < (x - b) ^ 2 / (2 * t) + (u_a + u_b))
    (h2 : (x - q) ^ 2 / (2 * t) + β < (x - b) ^ 2 / (2 * t) + u_a)
    (h3 : (x - q) ^ 2 / (2 * t) + β < (x - c) ^ 2 / (2 * t) + u_a)
    (h4 : (x - q) ^ 2 / (2 * t) + β < (x - d) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_comb4_div_P (q := q) (β := β) (α₀ := 0) (c₀ := 0)
    (c₁ := ρ_c) (p₁ := b) (β₁ := u_a + u_b) (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a)
    (c₃ := ρ_c) (p₃ := c) (β₃ := u_a) (c₄ := ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht hxq (tendsto_zero_mul_exp_div_weighted_paperErfc x q t 0 β) h1 h2 h3 h4).congr
    fun ε ↦ ?_
  congr 1; rw [viscousNumS_region12 hxc hcb hbd]; ring

private lemma tendsto_numS12_div_P_b_uab {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hxc : x < c) (hcb : c < b) (hbd : b < d) (ht : 0 < t)
    (h2 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - b) ^ 2 / (2 * t) + u_a)
    (h3 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - c) ^ 2 / (2 * t) + u_a) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-(u_a + u_b) / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 ρ_c) := by
  have hxb : x < b := hxc.trans hcb
  have hqbd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxb hbd
  refine (tendsto_comb3_div_P (q := b) (β := u_a + u_b) (α₀ := 0) (c₀ := 0) (c_m := ρ_c)
    (c₁ := -ρ_c) (p₁ := b) (β₁ := u_a) (c₂ := ρ_c) (p₂ := c) (β₂ := u_a)
    (c₃ := ρ_d) (p₃ := d) (β₃ := u_a + u_b)
    ht hxb.ne (tendsto_zero_mul_exp_div_weighted_paperErfc x b t 0 (u_a + u_b))
    h2 h3 (add_lt_add_left hqbd (u_a + u_b))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region12 hxc hcb hbd]; ring

private lemma tendsto_numS3_div_P_a_zero {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcx : c < x) (hxb : x < b) (hbd : b < d) (ht : 0 < t)
    (h01 : (x - a) ^ 2 / (2 * t) < u_a)
    (h02 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-0 / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have hax : a < x := hac.trans hcx
  have hqc : 0 < (x - c) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hcx.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb.ne
  have hqbd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxb hbd
  refine (tendsto_comb4_div_P (q := a) (β := 0) (α₀ := u_a) (c₀ := Real.sqrt Real.pi * ρ_c)
    (c₁ := ρ_c) (p₁ := b) (β₁ := u_a + u_b) (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a)
    (c₃ := -ρ_c) (p₃ := c) (β₃ := u_a) (c₄ := ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht hax.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht (by simpa using h01))
    (by simpa using h02) (by simpa using h01.trans (lt_add_of_pos_left u_a hqb))
    (by simpa using h01.trans (lt_add_of_pos_left u_a hqc))
    (by simpa using h02.trans (add_lt_add_left hqbd (u_a + u_b)))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region3 hcx hxb hbd]; ring

private lemma tendsto_numS3_div_E_ua {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hcx : c < x) (hxb : x < b) (hbd : b < d) (ht : 0 < t)
    (h12 : u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b)) :
    Tendsto (fun ε ↦ viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / Real.exp (-u_a / ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi * ρ_c)) := by
  have hqc : 0 < (x - c) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hcx.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb.ne
  have hqbd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxb hbd
  refine (tendsto_comb4_div_exp (α₀ := u_a) (α := u_a) (c₀ := Real.sqrt Real.pi * ρ_c)
    (c₁ := ρ_c) (p₁ := b) (β₁ := u_a + u_b) (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a)
    (c₃ := -ρ_c) (p₃ := c) (β₃ := u_a) (c₄ := ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht (tendsto_const_mul_exp_div_self _ u_a) h12 (lt_add_of_pos_left u_a hqb)
    (lt_add_of_pos_left u_a hqc) (h12.trans (add_lt_add_left hqbd (u_a + u_b)))).congr
    fun ε ↦ ?_
  congr 1; rw [viscousNumS_region3 hcx hxb hbd]; ring

private lemma tendsto_numS3_div_P_b_uab {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hcx : c < x) (hxb : x < b) (hbd : b < d) (ht : 0 < t)
    (h21 : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < u_a) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-(u_a + u_b) / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 ρ_c) := by
  have hqc : 0 < (x - c) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hcx.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb.ne
  have hqbd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxb hbd
  refine (tendsto_comb3_div_P (q := b) (β := u_a + u_b) (α₀ := u_a)
    (c₀ := Real.sqrt Real.pi * ρ_c) (c_m := ρ_c) (c₁ := -ρ_c) (p₁ := b) (β₁ := u_a)
    (c₂ := -ρ_c) (p₂ := c) (β₂ := u_a) (c₃ := ρ_d) (p₃ := d) (β₃ := u_a + u_b)
    ht hxb.ne (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h21)
    (h21.trans (lt_add_of_pos_left u_a hqb)) (h21.trans (lt_add_of_pos_left u_a hqc))
    (add_lt_add_left hqbd (u_a + u_b))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region3 hcx hxb hbd]; ring

private lemma tendsto_numS4_div_P_a_zero {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbx : b < x) (hxd : x < d) (ht : 0 < t)
    (h01 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + u_a)
    (h02 : (x - a) ^ 2 / (2 * t) < u_a + u_b) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-0 / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have hax : a < x := (hac.trans hcb).trans hbx
  have hqd : 0 < (x - d) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxd.ne
  have hqbc : (x - b) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hcb hbx
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  refine (tendsto_comb4_div_P (q := a) (β := 0) (α₀ := u_a + u_b) (c₀ := Real.sqrt Real.pi * ρ_c)
    (c₁ := ρ_c) (p₁ := b) (β₁ := u_a) (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a + u_b)
    (c₃ := -ρ_c) (p₃ := c) (β₃ := u_a) (c₄ := ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht hax.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht (by simpa using h02))
    (by simpa using h01) (by simpa using h02.trans (lt_add_of_pos_left _ hqb))
    (by simpa using h01.trans (add_lt_add_left hqbc u_a))
    (by simpa using h02.trans (lt_add_of_pos_left _ hqd))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region4 hcb hbx hxd]; ring

private lemma tendsto_numS4_div_P_b_ua {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hcb : c < b) (hbx : b < x) (hxd : x < d) (ht : 0 < t)
    (h12 : (x - b) ^ 2 / (2 * t) + u_a < u_a + u_b) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-u_a / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 ρ_c) := by
  have hqd : 0 < (x - d) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxd.ne
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqbc : (x - b) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hcb hbx
  refine (tendsto_comb3_div_P (q := b) (β := u_a) (α₀ := u_a + u_b)
    (c₀ := Real.sqrt Real.pi * ρ_c) (c_m := ρ_c) (c₁ := -ρ_c) (p₁ := b) (β₁ := u_a + u_b)
    (c₂ := -ρ_c) (p₂ := c) (β₂ := u_a) (c₃ := ρ_d) (p₃ := d) (β₃ := u_a + u_b)
    ht hbx.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h12)
    (h12.trans (lt_add_of_pos_left _ hqb)) (add_lt_add_left hqbc u_a)
    (h12.trans (lt_add_of_pos_left _ hqd))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region4 hcb hbx hxd]; ring

private lemma tendsto_numS4_div_E_uab {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hcb : c < b) (hbx : b < x) (hxd : x < d) (ht : 0 < t)
    (h21 : u_a + u_b < (x - b) ^ 2 / (2 * t) + u_a) :
    Tendsto (fun ε ↦ viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / Real.exp (-(u_a + u_b) / ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi * ρ_c)) := by
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqd : 0 < (x - d) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxd.ne
  have hqbc : (x - b) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hcb hbx
  refine (tendsto_comb4_div_exp (α₀ := u_a + u_b) (α := u_a + u_b)
    (c₀ := Real.sqrt Real.pi * ρ_c) (c₁ := ρ_c) (p₁ := b) (β₁ := u_a)
    (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a + u_b) (c₃ := -ρ_c) (p₃ := c) (β₃ := u_a)
    (c₄ := ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht (tendsto_const_mul_exp_div_self _ (u_a + u_b)) h21 (lt_add_of_pos_left _ hqb)
    (h21.trans (add_lt_add_left hqbc u_a)) (lt_add_of_pos_left _ hqd)).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region4 hcb hbx hxd]; ring

private lemma tendsto_numS5_div_P_a_zero {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hdx : d < x) (ht : 0 < t)
    (h01 : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + u_a)
    (h02 : (x - a) ^ 2 / (2 * t) < u_a + u_b) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-0 / ε) * paperErfc (|x - a| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 0) := by
  have hbx : b < x := hbd.trans hdx
  have hax : a < x := (hac.trans hcb).trans hbx
  have hqd : 0 < (x - d) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hdx.ne'
  have hqbc : (x - b) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hcb hbx
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  refine (tendsto_comb4_div_P (q := a) (β := 0) (α₀ := u_a + u_b)
    (c₀ := Real.sqrt Real.pi * (ρ_c + ρ_d)) (c₁ := ρ_c) (p₁ := b) (β₁ := u_a)
    (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a + u_b) (c₃ := -ρ_c) (p₃ := c) (β₃ := u_a)
    (c₄ := -ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht hax.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht (by simpa using h02))
    (by simpa using h01) (by simpa using h02.trans (lt_add_of_pos_left _ hqb))
    (by simpa using h01.trans (add_lt_add_left hqbc u_a))
    (by simpa using h02.trans (lt_add_of_pos_left _ hqd))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region5 hcb hbd hdx]; ring

private lemma tendsto_numS5_div_P_b_ua {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hcb : c < b) (hbd : b < d) (hdx : d < x) (ht : 0 < t)
    (h12 : (x - b) ^ 2 / (2 * t) + u_a < u_a + u_b) :
    Tendsto (fun ε ↦
        viscousNumS c b d u_a u_b ρ_c ρ_d ε x t /
          (Real.exp (-u_a / ε) * paperErfc (|x - b| / Real.sqrt (2 * t * ε))))
      (𝓝[>] 0) (𝓝 ρ_c) := by
  have hbx : b < x := hbd.trans hdx
  have hqd : 0 < (x - d) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hdx.ne'
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqbc : (x - b) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hcb hbx
  refine (tendsto_comb3_div_P (q := b) (β := u_a) (α₀ := u_a + u_b)
    (c₀ := Real.sqrt Real.pi * (ρ_c + ρ_d)) (c_m := ρ_c) (c₁ := -ρ_c) (p₁ := b)
    (β₁ := u_a + u_b) (c₂ := -ρ_c) (p₂ := c) (β₂ := u_a) (c₃ := -ρ_d) (p₃ := d)
    (β₃ := u_a + u_b) ht hbx.ne' (tendsto_const_mul_exp_div_weighted_paperErfc_zero ht h12)
    (h12.trans (lt_add_of_pos_left _ hqb)) (add_lt_add_left hqbc u_a)
    (h12.trans (lt_add_of_pos_left _ hqd))).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region5 hcb hbd hdx]; ring

private lemma tendsto_numS5_div_E_uab {c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hcb : c < b) (hbd : b < d) (hdx : d < x) (ht : 0 < t)
    (h21 : u_a + u_b < (x - b) ^ 2 / (2 * t) + u_a) :
    Tendsto (fun ε ↦ viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / Real.exp (-(u_a + u_b) / ε))
      (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi * (ρ_c + ρ_d))) := by
  have hbx : b < x := hbd.trans hdx
  have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hbx.ne'
  have hqd : 0 < (x - d) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hdx.ne'
  have hqbc : (x - b) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hcb hbx
  refine (tendsto_comb4_div_exp (α₀ := u_a + u_b) (α := u_a + u_b)
    (c₀ := Real.sqrt Real.pi * (ρ_c + ρ_d)) (c₁ := ρ_c) (p₁ := b) (β₁ := u_a)
    (c₂ := -ρ_c) (p₂ := b) (β₂ := u_a + u_b) (c₃ := -ρ_c) (p₃ := c) (β₃ := u_a)
    (c₄ := -ρ_d) (p₄ := d) (β₄ := u_a + u_b)
    ht (tendsto_const_mul_exp_div_self _ (u_a + u_b)) h21 (lt_add_of_pos_left _ hqb)
    (h21.trans (add_lt_add_left hqbc u_a)) (lt_add_of_pos_left _ hqd)).congr fun ε ↦ ?_
  congr 1; rw [viscousNumS_region5 hcb hbd hdx]; ring

/-! #### Velocity and Potential Limit Helpers Using Pivot Division -/

private lemma tendsto_viscousVelocity_of_pivot {a b u_a u_b x t L_num L_den : ℝ}
    {p : ℝ → ℝ} (ht : 0 < t) (hL_den : L_den ≠ 0)
    (hp : ∀ᶠ ε in 𝓝[>] 0, 0 < p ε)
    (hnum : Tendsto (fun ε ↦
        ((ε / Real.sqrt (2 * t * ε)) *
          (Real.exp (-(|x - a| / Real.sqrt (2 * t * ε)) ^ 2) * (1 - Real.exp (-u_a / ε)) +
            Real.exp (-(|x - b| / Real.sqrt (2 * t * ε)) ^ 2) *
              (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε)))) / p ε)
      (𝓝[>] 0) (𝓝 L_num))
    (hden : Tendsto (fun ε ↦ viscousDenom a b u_a u_b ε x t / p ε) (𝓝[>] 0) (𝓝 L_den)) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 (L_num / L_den)) := by
  refine (tendsto_div_of_pivot_pos hL_den hp hnum hden).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [viscousVelocity_def, exp_neg_sq_div_two_mul_eq (p := a) ht hε,
    exp_neg_sq_div_two_mul_eq (p := b) ht hε]

private lemma tendsto_viscousPotentialR_of_pivot {a c b d u_a u_b ρ_c ρ_d x t L_num L_den : ℝ}
    {p : ℝ → ℝ} (hL_den : L_den ≠ 0)
    (hp : ∀ᶠ ε in 𝓝[>] 0, 0 < p ε)
    (hnum : Tendsto (fun ε ↦ viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / p ε)
      (𝓝[>] 0) (𝓝 L_num))
    (hden : Tendsto (fun ε ↦ viscousDenom a b u_a u_b ε x t / p ε) (𝓝[>] 0) (𝓝 L_den)) :
    Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t)
      (𝓝[>] 0) (𝓝 (L_num / L_den)) := by
  refine (tendsto_div_of_pivot_pos hL_den hp hnum hden).congr' ?_
  filter_upwards with ε
  rw [viscousPotentialR_def]

private lemma sqrt_pi_ne_zero : Real.sqrt Real.pi ≠ 0 :=
  (Real.sqrt_pos.mpr Real.pi_pos).ne'

private lemma eventually_pos_exp (α : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < Real.exp (-α / ε) :=
  Eventually.of_forall fun _ ↦ Real.exp_pos _

private lemma eventually_pos_weighted_paperErfc (β x q t : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, 0 < Real.exp (-β / ε) * paperErfc (|x - q| / Real.sqrt (2 * t * ε)) :=
  Eventually.of_forall fun _ ↦ mul_pos (Real.exp_pos _) (paperErfc_pos _)

/-! #### Main Universal 3-Mode Vanishing-Viscosity Convergence Theorems -/

/-- Universal Hopf–Lax vanishing-viscosity limit when `expLeft` strictly minimizes the three
exponents (`expLeft < expMid` and `expLeft < expRight`). -/
theorem tendsto_viscous_of_expLeft_lt {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (ht : 0 < t)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxb : x ≠ b) (hxd : x ≠ d)
    (h01 : expLeft a x t < expMid a b u_a x t)
    (h02 : expLeft a x t < expRight b u_a u_b x t) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if x < a then 0 else (x - a) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 0) := by
  have hab : a < b := hac.trans hcb
  rcases lt_or_gt_of_ne hxa with hxa' | hax'
  · have hxc' : x < c := hxa'.trans hac
    have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa
    have hqb : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa' hab
    have hqc : (x - a) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa' hac
    have hqd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) :=
      sq_div_lt_of_lt_lt ht (hxa'.trans hab) hbd
    rw [expLeft_of_le hxa'.le, expMid_of_lt hxa',
      show (a - x) ^ 2 = (x - a) ^ 2 by ring] at h01
    rw [expLeft_of_le hxa'.le, expRight_of_lt (hxa'.trans hab),
      show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h02
    have h01' : 0 < (x - a) ^ 2 / (2 * t) + u_a := by linarith
    have h02' : 0 < (x - b) ^ 2 / (2 * t) + (u_a + u_b) := by linarith
    have hden := tendsto_denom1_div_E0 hab hxa' ht h01' h02'
    have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
      ht sqrt_pi_ne_zero (eventually_pos_exp 0)
      (tendsto_velNum_div_exp_zero ht hqa h01' (by linarith) h02') hden
    have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
      (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) sqrt_pi_ne_zero (eventually_pos_exp 0)
      (tendsto_numS12_div_E_zero hxc' hcb hbd ht h02' (by linarith) (by linarith) (by linarith))
      hden
    simp only [hxa', ↓reduceIte, zero_div] at hv hr ⊢
    exact ⟨hv, hr⟩
  · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · rw [expLeft_of_lt hax', expMid_of_mem_Icc hax'.le hxb'.le] at h01
      rw [expLeft_of_lt hax', expRight_of_lt hxb',
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h02
      have h02' : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + (u_a + u_b) := by linarith
      have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa
      have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb
      have hden := tendsto_denom23_div_P_a_zero hax' hxb' ht h01 h02'
      have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
        ht one_ne_zero (eventually_pos_weighted_paperErfc 0 x a t)
        (tendsto_velNum_div_P_a_zero ht hxa (by linarith) (by linarith) h02') hden
      have hnot : ¬ x < a := not_lt.mpr hax'.le
      have habs : |x - a| = x - a := abs_of_pos (sub_pos.mpr hax')
      rw [div_one, habs] at hv
      simp only [hnot, ↓reduceIte]
      refine ⟨hv, ?_⟩
      rcases lt_or_gt_of_ne hxc with hxc' | hcx'
      · have hqc : 0 < (x - c) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxc
        have hqbd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) :=
          sq_div_lt_of_lt_lt ht hxb' hbd
        have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc 0 x a t)
          (tendsto_numS12_div_P_zero hxc' hcb hbd ht hxa (by linarith) (by linarith)
            (by linarith) (by linarith)) hden
        simpa only [zero_div] using hr
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc 0 x a t)
          (tendsto_numS3_div_P_a_zero hac hcx' hxb' hbd ht h01 h02') hden
        simpa only [zero_div] using hr
    · rw [expLeft_of_lt hax', expMid_of_gt hab.le hbx'] at h01
      rw [expLeft_of_lt hax', expRight_of_le hbx'.le] at h02
      have h01' : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) + u_a := by linarith
      have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb
      have hqba : (x - b) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hab hbx'
      have hden := tendsto_denom45_div_P_a_zero hab hbx' ht h01' h02
      have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
        ht one_ne_zero (eventually_pos_weighted_paperErfc 0 x a t)
        (tendsto_velNum_div_P_a_zero ht hxa (by linarith) h01' (by linarith)) hden
      have hnot : ¬ x < a := not_lt.mpr hax'.le
      have habs : |x - a| = x - a := abs_of_pos (sub_pos.mpr hax')
      rw [div_one, habs] at hv
      simp only [hnot, ↓reduceIte]
      refine ⟨hv, ?_⟩
      rcases lt_or_gt_of_ne hxd with hxd' | hdx'
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc 0 x a t)
          (tendsto_numS4_div_P_a_zero hac hcb hbx' hxd' ht h01' h02) hden
        simpa only [zero_div] using hr
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc 0 x a t)
          (tendsto_numS5_div_P_a_zero hac hcb hbd hdx' ht h01' h02) hden
        simpa only [zero_div] using hr

/-- Universal Hopf–Lax vanishing-viscosity limit when `expMid` strictly minimizes the three
exponents (`expMid < expLeft` and `expMid < expRight`). -/
theorem tendsto_viscous_of_expMid_lt {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (ht : 0 < t)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxb : x ≠ b) (hxd : x ≠ d)
    (h10 : expMid a b u_a x t < expLeft a x t)
    (h12 : expMid a b u_a x t < expRight b u_a u_b x t) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if x < a then (x - a) / t else if x < b then 0 else (x - b) / t)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if x < c then 0 else ρ_c)) := by
  have hab : a < b := hac.trans hcb
  rcases lt_or_gt_of_ne hxa with hxa' | hax'
  · have hxc' : x < c := hxa'.trans hac
    have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa
    have hqb : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa' hab
    have hqc : (x - a) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa' hac
    have hqd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) :=
      sq_div_lt_of_lt_lt ht (hxa'.trans hab) hbd
    rw [expMid_of_lt hxa', expLeft_of_le hxa'.le,
      show (a - x) ^ 2 = (x - a) ^ 2 by ring] at h10
    rw [expMid_of_lt hxa', expRight_of_lt (hxa'.trans hab),
      show (a - x) ^ 2 = (x - a) ^ 2 by ring,
      show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h12
    have h10' : (x - a) ^ 2 / (2 * t) + u_a < 0 := by linarith
    have h12' : (x - a) ^ 2 / (2 * t) + u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b) := by linarith
    have hden := tendsto_denom1_div_P_a_ua hab hxa' ht h10' h12'
    have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
      ht one_ne_zero (eventually_pos_weighted_paperErfc u_a x a t)
      (tendsto_velNum_div_P_a_ua ht hxa (by linarith) (by linarith) h12') hden
    have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
      (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
      (eventually_pos_weighted_paperErfc u_a x a t)
      (tendsto_numS12_div_P_zero hxc' hcb hbd ht hxa h12' (by linarith) (by linarith)
        (by linarith)) hden
    have habs : -(|x - a| / t) = (x - a) / t := by
      rw [abs_of_neg (sub_neg.mpr hxa')]; ring
    rw [div_one, habs] at hv
    simp only [hxa', hxc', ↓reduceIte, zero_div] at hv hr ⊢
    exact ⟨hv, hr⟩
  · have hnot_a : ¬ x < a := not_lt.mpr hax'.le
    rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · rw [expMid_of_mem_Icc hax'.le hxb'.le, expLeft_of_lt hax'] at h10
      rw [expMid_of_mem_Icc hax'.le hxb'.le, expRight_of_lt hxb',
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h12
      have h12' : u_a < (x - b) ^ 2 / (2 * t) + (u_a + u_b) := by linarith
      have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa
      have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb
      have hden := tendsto_denom23_div_E_ua hax' hxb' ht h10 h12'
      have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
        ht sqrt_pi_ne_zero (eventually_pos_exp u_a)
        (tendsto_velNum_div_exp_zero ht h10 (by linarith) (by linarith) h12') hden
      rw [zero_div] at hv
      simp only [hnot_a, hxb', ↓reduceIte]
      refine ⟨hv, ?_⟩
      rcases lt_or_gt_of_ne hxc with hxc' | hcx'
      · have hqc : 0 < (x - c) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxc
        have hqbd : (x - b) ^ 2 / (2 * t) < (x - d) ^ 2 / (2 * t) :=
          sq_div_lt_of_lt_lt ht hxb' hbd
        have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) sqrt_pi_ne_zero
          (eventually_pos_exp u_a)
          (tendsto_numS12_div_E_zero hxc' hcb hbd ht h12' (by linarith) (by linarith)
            (by linarith)) hden
        simpa only [hxc', ↓reduceIte, zero_div] using hr
      · have hnot_c : ¬ x < c := not_lt.mpr hcx'.le
        have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) sqrt_pi_ne_zero
          (eventually_pos_exp u_a) (tendsto_numS3_div_E_ua hcx' hxb' hbd ht h12') hden
        have hval : Real.sqrt Real.pi * ρ_c / Real.sqrt Real.pi = ρ_c := by
          field_simp [sqrt_pi_ne_zero]
        simpa only [hnot_c, ↓reduceIte, hval] using hr
    · rw [expMid_of_gt hab.le hbx', expLeft_of_lt hax'] at h10
      rw [expMid_of_gt hab.le hbx', expRight_of_le hbx'.le] at h12
      have h10' : (x - b) ^ 2 / (2 * t) + u_a < (x - a) ^ 2 / (2 * t) := by linarith
      have h12' : (x - b) ^ 2 / (2 * t) + u_a < u_a + u_b := by linarith
      have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb
      have hqba : (x - b) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hab hbx'
      have hden := tendsto_denom45_div_P_b_ua hab hbx' ht h10' h12'
      have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
        ht one_ne_zero (eventually_pos_weighted_paperErfc u_a x b t)
        (tendsto_velNum_div_P_b_ua ht hxb h10' (by linarith) (by linarith)) hden
      have hnot_b : ¬ x < b := not_lt.mpr hbx'.le
      have hnot_c : ¬ x < c := not_lt.mpr (hcb.le.trans hbx'.le)
      have habs : |x - b| = x - b := abs_of_pos (sub_pos.mpr hbx')
      rw [div_one, habs] at hv
      simp only [hnot_a, hnot_b, hnot_c, ↓reduceIte]
      refine ⟨hv, ?_⟩
      rcases lt_or_gt_of_ne hxd with hxd' | hdx'
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc u_a x b t)
          (tendsto_numS4_div_P_b_ua hcb hbx' hxd' ht h12') hden
        simpa only [div_one] using hr
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc u_a x b t)
          (tendsto_numS5_div_P_b_ua hcb hbd hdx' ht h12') hden
        simpa only [div_one] using hr

/-- Universal Hopf–Lax vanishing-viscosity limit when `expRight` strictly minimizes the three
exponents (`expRight < expLeft` and `expRight < expMid`). -/
theorem tendsto_viscous_of_expRight_lt {a c b d u_a u_b ρ_c ρ_d x t : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (ht : 0 < t)
    (hxa : x ≠ a) (hxc : x ≠ c) (hxb : x ≠ b) (hxd : x ≠ d)
    (h20 : expRight b u_a u_b x t < expLeft a x t)
    (h21 : expRight b u_a u_b x t < expMid a b u_a x t) :
    Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (if x < b then (x - b) / t else 0)) ∧
      Tendsto (fun ε ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (if x < d then ρ_c else ρ_c + ρ_d)) := by
  have hab : a < b := hac.trans hcb
  rcases lt_or_gt_of_ne hxa with hxa' | hax'
  · have hxc' : x < c := hxa'.trans hac
    have hxb' : x < b := hxa'.trans hab
    have hxd' : x < d := hxb'.trans hbd
    have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa
    have hqac : (x - a) ^ 2 / (2 * t) < (x - c) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa' hac
    have hqab : (x - a) ^ 2 / (2 * t) < (x - b) ^ 2 / (2 * t) := sq_div_lt_of_lt_lt ht hxa' hab
    rw [expRight_of_lt hxb', expLeft_of_le hxa'.le,
      show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h20
    rw [expRight_of_lt hxb', expMid_of_lt hxa',
      show (a - x) ^ 2 = (x - a) ^ 2 by ring,
      show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h21
    have h20' : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < 0 := by linarith
    have h21' : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - a) ^ 2 / (2 * t) + u_a := by linarith
    have hden := tendsto_denom1_div_P_b_uab hab hxa' ht h20' h21'
    have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
      ht one_ne_zero (eventually_pos_weighted_paperErfc (u_a + u_b) x b t)
      (tendsto_velNum_div_P_b_uab ht hxb (by linarith) h21' (by linarith)) hden
    have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
      (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
      (eventually_pos_weighted_paperErfc (u_a + u_b) x b t)
      (tendsto_numS12_div_P_b_uab hxc' hcb hbd ht (by linarith) (by linarith)) hden
    have habs : -(|x - b| / t) = (x - b) / t := by
      rw [abs_of_neg (sub_neg.mpr hxb')]; ring
    rw [div_one, habs] at hv
    simp only [hxb', hxd', ↓reduceIte, div_one] at hv hr ⊢
    exact ⟨hv, hr⟩
  · rcases lt_or_gt_of_ne hxb with hxb' | hbx'
    · have hxd' : x < d := hxb'.trans hbd
      rw [expRight_of_lt hxb', expLeft_of_lt hax',
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h20
      rw [expRight_of_lt hxb', expMid_of_mem_Icc hax'.le hxb'.le,
        show (b - x) ^ 2 = (x - b) ^ 2 by ring] at h21
      have h20' : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < (x - a) ^ 2 / (2 * t) := by linarith
      have h21' : (x - b) ^ 2 / (2 * t) + (u_a + u_b) < u_a := by linarith
      have hqa : 0 < (x - a) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxa
      have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb
      have hden := tendsto_denom23_div_P_b_uab hax' hxb' ht h20' h21'
      have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
        ht one_ne_zero (eventually_pos_weighted_paperErfc (u_a + u_b) x b t)
        (tendsto_velNum_div_P_b_uab ht hxb h20' (by linarith) (by linarith)) hden
      have habs : -(|x - b| / t) = (x - b) / t := by
        rw [abs_of_neg (sub_neg.mpr hxb')]; ring
      rw [div_one, habs] at hv
      simp only [hxb', hxd', ↓reduceIte]
      refine ⟨hv, ?_⟩
      rcases lt_or_gt_of_ne hxc with hxc' | hcx'
      · have hqc : 0 < (x - c) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxc
        have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc (u_a + u_b) x b t)
          (tendsto_numS12_div_P_b_uab hxc' hcb hbd ht (by linarith) (by linarith)) hden
        simpa only [div_one] using hr
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) one_ne_zero
          (eventually_pos_weighted_paperErfc (u_a + u_b) x b t)
          (tendsto_numS3_div_P_b_uab hcx' hxb' hbd ht h21') hden
        simpa only [div_one] using hr
    · rw [expRight_of_le hbx'.le, expLeft_of_lt hax'] at h20
      rw [expRight_of_le hbx'.le, expMid_of_gt hab.le hbx'] at h21
      have h21' : u_a + u_b < (x - b) ^ 2 / (2 * t) + u_a := by linarith
      have hqb : 0 < (x - b) ^ 2 / (2 * t) := sq_div_pos_of_ne ht hxb
      have hqba : (x - b) ^ 2 / (2 * t) < (x - a) ^ 2 / (2 * t) := sq_div_lt_of_gt_gt ht hab hbx'
      have hden := tendsto_denom45_div_E_uab hab hbx' ht h20 h21'
      have hv := tendsto_viscousVelocity_of_pivot (a := a) (b := b) (u_a := u_a) (u_b := u_b)
        ht sqrt_pi_ne_zero (eventually_pos_exp (u_a + u_b))
        (tendsto_velNum_div_exp_zero ht h20 (by linarith) h21' (by linarith)) hden
      have hnot_b : ¬ x < b := not_lt.mpr hbx'.le
      rw [zero_div] at hv
      simp only [hnot_b, ↓reduceIte]
      refine ⟨hv, ?_⟩
      rcases lt_or_gt_of_ne hxd with hxd' | hdx'
      · have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) sqrt_pi_ne_zero
          (eventually_pos_exp (u_a + u_b)) (tendsto_numS4_div_E_uab hcb hbx' hxd' ht h21') hden
        have hval : Real.sqrt Real.pi * ρ_c / Real.sqrt Real.pi = ρ_c := by
          field_simp [sqrt_pi_ne_zero]
        simpa only [hxd', ↓reduceIte, hval] using hr
      · have hnot_d : ¬ x < d := not_lt.mpr hdx'.le
        have hr := tendsto_viscousPotentialR_of_pivot (a := a) (c := c) (b := b) (d := d)
          (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d) sqrt_pi_ne_zero
          (eventually_pos_exp (u_a + u_b)) (tendsto_numS5_div_E_uab hcb hbd hdx' ht h21') hden
        have hval : Real.sqrt Real.pi * (ρ_c + ρ_d) / Real.sqrt Real.pi = ρ_c + ρ_d := by
          field_simp [sqrt_pi_ne_zero]
        simpa only [hnot_d, ↓reduceIte, hval] using hr

end UniversalLimits

end Papers.arxiv_2209_07142
