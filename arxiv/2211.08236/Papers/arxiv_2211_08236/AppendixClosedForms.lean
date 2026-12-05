module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T Curtright, H Alshal, "Newtonian Gravity
   on an N-Sphere", arXiv:2211.08236 (v1), https://arxiv.org/abs/2211.08236. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08236.GreenFunction

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Closed-Form Radial Green Functions for $2 \le N \le 10$

Formalizes the closed-form radial Green functions $G(\widehat{r}, \widehat{s} = \widehat{z}, N)$
on $(0, \pi)$ for every integer $2 \le N \le 10$ from Curtright and Alshal,
*Newtonian Gravity on an N-Sphere* (`arXiv:2211.08236v1`, Appendix, lines 575–614).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `nsphereGreenRadial_two_appendix`, `nsphereGreenRadial_three_appendix`,
  `nsphereGreenRadial_four`, `nsphereGreenRadial_five`, `nsphereGreenRadial_six`,
  `nsphereGreenRadial_seven`, `nsphereGreenRadial_eight`, `nsphereGreenRadial_nine`,
  `nsphereGreenRadial_ten`: closed-form radial Green functions on $(0, \pi)$ for every integer
  $2 \le N \le 10$, verified via uniqueness of primitives vanishing at $\theta = \pi / 2$.

## Source correspondence

* `NewtonianGravityNSphere.tex` (`arXiv:2211.08236v1`):
  - Section "Appendix", closed-form table for $2 \le N \le 10$ (lines 575–614):
    `nsphereGreenRadial_two_appendix` through `nsphereGreenRadial_ten`.

## Formalization Notes

None for this section.
-/

public section

noncomputable section

open Real Set
open scoped Topology

namespace Papers.arxiv_2211_08236

/-! ### Closed-Form Radial Green Functions for `2 ≤ N ≤ 10` -/

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) : Real.cos θ < 1 := by
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθ.2.le hθ.1
  rwa [Real.cos_zero] at hlt

private lemma one_sub_cos_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    0 < 1 - Real.cos θ :=
  sub_pos.mpr (cos_lt_one_of_mem_Ioo hθ)

private lemma unitSphereArea_two : Metric.unitSphereArea 2 = 2 * Real.pi := by
  simp [Metric.unitSphereArea_def, Metric.unitBallVolume_two]

private lemma unitSphereArea_three : Metric.unitSphereArea 3 = 4 * Real.pi := by
  rw [unitSphereArea_add_two 0, Metric.unitSphereArea_def, Metric.unitBallVolume_one]
  norm_num; ring

private lemma unitSphereArea_four : Metric.unitSphereArea 4 = 2 * Real.pi ^ 2 := by
  rw [unitSphereArea_add_two 1, unitSphereArea_two]
  norm_num; ring

private lemma unitSphereArea_five : Metric.unitSphereArea 5 = (8 / 3 : ℝ) * Real.pi ^ 2 := by
  rw [unitSphereArea_add_two 2, unitSphereArea_three]
  norm_num; ring

private lemma unitSphereArea_six : Metric.unitSphereArea 6 = Real.pi ^ 3 := by
  rw [unitSphereArea_add_two 3, unitSphereArea_four]
  norm_num; ring

private lemma unitSphereArea_seven : Metric.unitSphereArea 7 = (16 / 15 : ℝ) * Real.pi ^ 3 := by
  rw [unitSphereArea_add_two 4, unitSphereArea_five]
  norm_num; ring

private lemma unitSphereArea_eight : Metric.unitSphereArea 8 = (1 / 3 : ℝ) * Real.pi ^ 4 := by
  rw [unitSphereArea_add_two 5, unitSphereArea_six]
  norm_num; ring

private lemma unitSphereArea_nine : Metric.unitSphereArea 9 = (32 / 105 : ℝ) * Real.pi ^ 4 := by
  rw [unitSphereArea_add_two 6, unitSphereArea_seven]
  norm_num; ring

private lemma unitSphereArea_ten : Metric.unitSphereArea 10 = (1 / 12 : ℝ) * Real.pi ^ 5 := by
  rw [unitSphereArea_add_two 7, unitSphereArea_eight]
  norm_num; ring

private lemma unitSphereArea_eleven :
    Metric.unitSphereArea 11 = (64 / 945 : ℝ) * Real.pi ^ 5 := by
  rw [unitSphereArea_add_two 8, unitSphereArea_nine]
  norm_num; ring

private lemma sinPowIntegral_eq_of_hasDerivAt {N : ℕ} {k : ℝ → ℝ}
    (hpi2 : k (Real.pi / 2) = 0)
    (hd : ∀ t : ℝ, HasDerivAt k ((Real.sin t) ^ (N - 1)) t) (θ : ℝ) :
    sinPowIntegral θ N = k θ := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ sinPowIntegral t N - k t) :=
    fun t ↦ ((hasDerivAt_sinPowIntegral t N).fun_sub (hd t)).differentiableAt
  have hc := is_const_of_deriv_eq_zero hdiff
    (fun t ↦ by
      rw [((hasDerivAt_sinPowIntegral t N).fun_sub (hd t)).deriv]
      simp) θ (Real.pi / 2)
  rw [sinPowIntegral_pi_div_two, hpi2, sub_self, sub_eq_zero] at hc
  exact hc

private lemma sinPowIntegral_add_two (k : ℕ) (θ : ℝ) :
    sinPowIntegral θ (k + 3) =
      (((k : ℝ) + 1) / ((k : ℝ) + 2)) * sinPowIntegral θ (k + 1) -
        (1 / ((k : ℝ) + 2)) * (Real.sin θ) ^ (k + 1) * Real.cos θ := by
  apply sinPowIntegral_eq_of_hasDerivAt ?_ (fun t ↦ ?_) θ
  · simp [sinPowIntegral_pi_div_two, Real.cos_pi_div_two]
  have h1 : HasDerivAt (fun s : ℝ ↦ (((k : ℝ) + 1) / ((k : ℝ) + 2)) * sinPowIntegral s (k + 1))
      ((((k : ℝ) + 1) / ((k : ℝ) + 2)) * (Real.sin t) ^ k) t := by
    simpa using (hasDerivAt_sinPowIntegral t (k + 1)).const_mul (((k : ℝ) + 1) / ((k : ℝ) + 2))
  have hp : HasDerivAt (fun s : ℝ ↦ (1 / ((k : ℝ) + 2)) * (Real.sin s) ^ (k + 1))
      ((1 / ((k : ℝ) + 2)) * (((k + 1 : ℕ) : ℝ) * (Real.sin t) ^ k * Real.cos t)) t := by
    simpa using ((Real.hasDerivAt_sin t).fun_pow (k + 1)).const_mul (1 / ((k : ℝ) + 2))
  convert h1.sub (hp.mul (Real.hasDerivAt_cos t)) using 1
  have hk2 : ((k : ℝ) + 2) ≠ 0 := by positivity
  have hcs : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := Real.cos_sq' t
  rw [show k + 3 - 1 = k + 2 by omega]
  push_cast
  field_simp [hk2]
  calc
    Real.sin t ^ (k + 2) * (k + 2)
        = (k + 1) * Real.sin t ^ k * (1 - (1 - Real.sin t ^ 2)) +
            Real.sin t ^ (k + 1) * Real.sin t := by ring
    _ = (k + 1) * Real.sin t ^ k * (1 - Real.cos t ^ 2) +
          Real.sin t ^ (k + 1) * Real.sin t := by rw [← hcs]
    _ = (k + 1) * Real.sin t ^ k - ((k + 1) * Real.sin t ^ k * Real.cos t ^ 2 +
          -(Real.sin t ^ (k + 1) * Real.sin t)) := by ring

private lemma sinPowIntegral_two (θ : ℝ) : sinPowIntegral θ 2 = -Real.cos θ := by
  apply sinPowIntegral_eq_of_hasDerivAt ?_ (fun t ↦ ?_) θ
  · simp [Real.cos_pi_div_two]
  simpa using (Real.hasDerivAt_cos t).fun_neg

private lemma sinPowIntegral_three (θ : ℝ) :
    sinPowIntegral θ 3 = (θ - Real.pi / 2 - Real.sin θ * Real.cos θ) / 2 := by
  apply sinPowIntegral_eq_of_hasDerivAt ?_ (fun t ↦ ?_) θ
  · simp [Real.cos_pi_div_two]
  have hu : HasDerivAt (fun s : ℝ ↦ s - Real.pi / 2 - Real.sin s * Real.cos s)
      (1 - (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))) t :=
    ((hasDerivAt_id t).sub_const (Real.pi / 2)).sub
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))
  convert hu.div_const 2 using 1
  nlinarith [Real.sin_sq_add_cos_sq t]

private lemma sinPowIntegral_four (θ : ℝ) :
    sinPowIntegral θ 4 = -Real.cos θ + (1 / 3 : ℝ) * (Real.cos θ) ^ 3 := by
  rw [sinPowIntegral_add_two 1 θ, sinPowIntegral_two θ]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  push_cast
  calc
    (1 + 1) / (1 + 2) * -Real.cos θ - 1 / (1 + 2) * Real.sin θ ^ (1 + 1) * Real.cos θ
        = -(2 / 3) * Real.cos θ - (1 / 3) * (Real.sin θ ^ 2) * Real.cos θ := by ring
    _ = -(2 / 3) * Real.cos θ - (1 / 3) * (1 - Real.cos θ ^ 2) * Real.cos θ := by rw [hsc]
    _ = -Real.cos θ + 1 / 3 * Real.cos θ ^ 3 := by ring

private lemma sinPowIntegral_five (θ : ℝ) :
    sinPowIntegral θ 5 =
      (3 / 8 : ℝ) * (θ - Real.pi / 2) - (3 / 8 : ℝ) * Real.sin θ * Real.cos θ -
        (1 / 4 : ℝ) * (Real.sin θ) ^ 3 * Real.cos θ := by
  rw [sinPowIntegral_add_two 2 θ, sinPowIntegral_three θ]
  push_cast
  ring

private lemma sinPowIntegral_six (θ : ℝ) :
    sinPowIntegral θ 6 =
      -Real.cos θ + (2 / 3 : ℝ) * (Real.cos θ) ^ 3 - (1 / 5 : ℝ) * (Real.cos θ) ^ 5 := by
  rw [sinPowIntegral_add_two 3 θ, sinPowIntegral_four θ]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  push_cast
  calc
    (3 + 1) / (3 + 2) * (-Real.cos θ + 1 / 3 * Real.cos θ ^ 3) -
        1 / (3 + 2) * Real.sin θ ^ (3 + 1) * Real.cos θ
        = (4 / 5) * (-Real.cos θ + 1 / 3 * Real.cos θ ^ 3) -
            (1 / 5) * (Real.sin θ ^ 2) ^ 2 * Real.cos θ := by ring
    _ = (4 / 5) * (-Real.cos θ + 1 / 3 * Real.cos θ ^ 3) -
          (1 / 5) * (1 - Real.cos θ ^ 2) ^ 2 * Real.cos θ := by rw [hsc]
    _ = -Real.cos θ + 2 / 3 * Real.cos θ ^ 3 - 1 / 5 * Real.cos θ ^ 5 := by ring

private lemma sinPowIntegral_seven (θ : ℝ) :
    sinPowIntegral θ 7 =
      (5 / 16 : ℝ) * (θ - Real.pi / 2) - (5 / 16 : ℝ) * Real.sin θ * Real.cos θ -
        (5 / 24 : ℝ) * (Real.sin θ) ^ 3 * Real.cos θ -
        (1 / 6 : ℝ) * (Real.sin θ) ^ 5 * Real.cos θ := by
  rw [sinPowIntegral_add_two 4 θ, sinPowIntegral_five θ]
  push_cast
  ring

private lemma sinPowIntegral_eight (θ : ℝ) :
    sinPowIntegral θ 8 =
      -Real.cos θ + (Real.cos θ) ^ 3 - (3 / 5 : ℝ) * (Real.cos θ) ^ 5 +
        (1 / 7 : ℝ) * (Real.cos θ) ^ 7 := by
  rw [sinPowIntegral_add_two 5 θ, sinPowIntegral_six θ]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  push_cast
  calc
    (5 + 1) / (5 + 2) * (-Real.cos θ + 2 / 3 * Real.cos θ ^ 3 - 1 / 5 * Real.cos θ ^ 5) -
        1 / (5 + 2) * Real.sin θ ^ (5 + 1) * Real.cos θ
        = (6 / 7) * (-Real.cos θ + 2 / 3 * Real.cos θ ^ 3 - 1 / 5 * Real.cos θ ^ 5) -
            (1 / 7) * (Real.sin θ ^ 2) ^ 3 * Real.cos θ := by ring
    _ = (6 / 7) * (-Real.cos θ + 2 / 3 * Real.cos θ ^ 3 - 1 / 5 * Real.cos θ ^ 5) -
          (1 / 7) * (1 - Real.cos θ ^ 2) ^ 3 * Real.cos θ := by rw [hsc]
    _ = -Real.cos θ + Real.cos θ ^ 3 - 3 / 5 * Real.cos θ ^ 5 + 1 / 7 * Real.cos θ ^ 7 := by ring

private lemma sinPowIntegral_nine (θ : ℝ) :
    sinPowIntegral θ 9 =
      (35 / 128 : ℝ) * (θ - Real.pi / 2) - (35 / 128 : ℝ) * Real.sin θ * Real.cos θ -
        (35 / 192 : ℝ) * (Real.sin θ) ^ 3 * Real.cos θ -
        (7 / 48 : ℝ) * (Real.sin θ) ^ 5 * Real.cos θ -
        (1 / 8 : ℝ) * (Real.sin θ) ^ 7 * Real.cos θ := by
  rw [sinPowIntegral_add_two 6 θ, sinPowIntegral_seven θ]
  push_cast
  ring

private lemma sinPowIntegral_ten (θ : ℝ) :
    sinPowIntegral θ 10 =
      -Real.cos θ + (4 / 3 : ℝ) * (Real.cos θ) ^ 3 - (6 / 5 : ℝ) * (Real.cos θ) ^ 5 +
        (4 / 7 : ℝ) * (Real.cos θ) ^ 7 - (1 / 9 : ℝ) * (Real.cos θ) ^ 9 := by
  rw [sinPowIntegral_add_two 7 θ, sinPowIntegral_eight θ]
  have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
  push_cast
  calc
    (7 + 1) / (7 + 2) *
          (-Real.cos θ + Real.cos θ ^ 3 - 3 / 5 * Real.cos θ ^ 5 + 1 / 7 * Real.cos θ ^ 7) -
        1 / (7 + 2) * Real.sin θ ^ (7 + 1) * Real.cos θ
        = (8 / 9) * (-Real.cos θ + Real.cos θ ^ 3 - 3 / 5 * Real.cos θ ^ 5 +
            1 / 7 * Real.cos θ ^ 7) - (1 / 9) * (Real.sin θ ^ 2) ^ 4 * Real.cos θ := by ring
    _ = (8 / 9) * (-Real.cos θ + Real.cos θ ^ 3 - 3 / 5 * Real.cos θ ^ 5 +
          1 / 7 * Real.cos θ ^ 7) - (1 / 9) * (1 - Real.cos θ ^ 2) ^ 4 * Real.cos θ := by
          rw [hsc]
    _ = -Real.cos θ + 4 / 3 * Real.cos θ ^ 3 - 6 / 5 * Real.cos θ ^ 5 +
          4 / 7 * Real.cos θ ^ 7 - 1 / 9 * Real.cos θ ^ 9 := by ring

private lemma eq_nsphereGreenRadial_of_hasDerivAt {N : ℕ} {g : ℝ → ℝ}
    (hpi2 : g (Real.pi / 2) = 0)
    (hd : ∀ t ∈ Ioo (0 : ℝ) Real.pi, HasDerivAt g (nsphereRepulsiveForce t N) t)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ N = g θ := by
  have hdiff : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      HasDerivAt (fun s : ℝ ↦ nsphereGreenRadial s N - g s) 0 t := by
    intro t ht
    simpa using (hasDerivAt_nsphereGreenRadial ht N).fun_sub (hd t ht)
  have hpi2_mem : Real.pi / 2 ∈ Ioo (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hc := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo (0 : ℝ) Real.pi).isPreconnected
    (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hdiff t ht).deriv) hθ hpi2_mem
  rw [nsphereGreenRadial_pi_div_two, hpi2, sub_self, sub_eq_zero] at hc
  exact hc

private lemma hasDerivAt_even_green_form (c m : ℝ) (d : ℕ)
    (P P' : ℝ → ℝ) (hP : ∀ x : ℝ, HasDerivAt P (P' x) x) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt
      (fun s : ℝ ↦ c * (m * Real.log (1 - Real.cos s) + P (Real.cos s) / (1 - Real.cos s) ^ d))
      (c * (m * (Real.sin t / (1 - Real.cos t)) +
        (P' (Real.cos t) * (-Real.sin t) * (1 - Real.cos t) ^ d -
          P (Real.cos t) * ((d : ℝ) * (1 - Real.cos t) ^ (d - 1) * Real.sin t)) /
          ((1 - Real.cos t) ^ d) ^ 2)) t := by
  have h1mc : (1 - Real.cos t) ≠ 0 := (one_sub_cos_pos_of_mem_Ioo ht).ne'
  have hi : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin s) s := fun s ↦ by
    simpa using (Real.hasDerivAt_cos s).const_sub 1
  have hlog : HasDerivAt (fun s : ℝ ↦ m * Real.log (1 - Real.cos s))
      (m * (Real.sin t / (1 - Real.cos t))) t := by
    simpa [div_eq_mul_inv] using ((hi t).log h1mc).const_mul m
  have hnum : HasDerivAt (fun s : ℝ ↦ P (Real.cos s)) (P' (Real.cos t) * (-Real.sin t)) t :=
    (hP (Real.cos t)).comp t (Real.hasDerivAt_cos t)
  have hden : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos s) ^ d)
      ((d : ℝ) * (1 - Real.cos t) ^ (d - 1) * Real.sin t) t := by
    simpa using (hi t).fun_pow d
  exact (hlog.add (hnum.div hden (pow_ne_zero d h1mc))).const_mul c

private lemma hasDerivAt_odd_green_form (c : ℝ) (hc : c ≠ 0) (k : ℕ)
    (A A' B B' : ℝ → ℝ)
    (hA : ∀ x : ℝ, HasDerivAt A (A' x) x) (hB : ∀ x : ℝ, HasDerivAt B (B' x) x)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) Real.pi) :
    HasDerivAt
      (fun s : ℝ ↦
        (Real.cos s / (c * (Real.sin s) ^ k)) *
          ((s - Real.pi) * A (Real.sin s) - Real.sin s * Real.cos s * B (Real.sin s)))
      (((-Real.sin t * (c * (Real.sin t) ^ k) -
          Real.cos t * (c * ((k : ℝ) * (Real.sin t) ^ (k - 1) * Real.cos t))) /
          (c * (Real.sin t) ^ k) ^ 2) *
          ((t - Real.pi) * A (Real.sin t) - Real.sin t * Real.cos t * B (Real.sin t)) +
        (Real.cos t / (c * (Real.sin t) ^ k)) *
          (A (Real.sin t) + (t - Real.pi) * (A' (Real.sin t) * Real.cos t) -
            ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) * B (Real.sin t) +
              Real.sin t * Real.cos t * (B' (Real.sin t) * Real.cos t)))) t := by
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hc_ne : c * (Real.sin t) ^ k ≠ 0 := mul_ne_zero hc (pow_ne_zero k hsin)
  have hden : HasDerivAt (fun s : ℝ ↦ c * (Real.sin s) ^ k)
      (c * ((k : ℝ) * (Real.sin t) ^ (k - 1) * Real.cos t)) t := by
    simpa using ((Real.hasDerivAt_sin t).fun_pow k).const_mul c
  have hq : HasDerivAt (fun s : ℝ ↦ Real.cos s / (c * (Real.sin s) ^ k))
      ((-Real.sin t * (c * (Real.sin t) ^ k) -
        Real.cos t * (c * ((k : ℝ) * (Real.sin t) ^ (k - 1) * Real.cos t))) /
        (c * (Real.sin t) ^ k) ^ 2) t :=
    (Real.hasDerivAt_cos t).div hden hc_ne
  have hA_comp : HasDerivAt (fun s : ℝ ↦ (s - Real.pi) * A (Real.sin s))
      (1 * A (Real.sin t) + (t - Real.pi) * (A' (Real.sin t) * Real.cos t)) t :=
    ((hasDerivAt_id t).sub_const Real.pi).mul ((hA _).comp t (Real.hasDerivAt_sin t))
  have hB_comp : HasDerivAt (fun s : ℝ ↦ Real.sin s * Real.cos s * B (Real.sin s))
      ((Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) * B (Real.sin t) +
        Real.sin t * Real.cos t * (B' (Real.sin t) * Real.cos t)) t :=
    ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).mul
      ((hB _).comp t (Real.hasDerivAt_sin t))
  convert hq.mul (hA_comp.sub hB_comp) using 2
  ring

/-- Closed-form Green function on `S_2` (`θ ∈ (0, π)`):
`G(θ, 2) = (1 / (4π)) ln(1 - cos θ)`. -/
theorem nsphereGreenRadial_two_appendix {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 2 = (1 / (4 * Real.pi)) * Real.log (1 - Real.cos θ) :=
  nsphereGreenRadial_two hθ

/-- Closed-form Green function on `S_3` (`θ ∈ (0, π)`):
`G(θ, 3) = (cos θ / (4π² sin θ)) (θ - π)`. -/
theorem nsphereGreenRadial_three_appendix {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 3 =
      (Real.cos θ / (4 * Real.pi ^ 2 * Real.sin θ)) * (θ - Real.pi) := by
  rw [nsphereGreenRadial_three hθ]
  ring

private lemma hasDerivAt_monom (c : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ c * u ^ n) (c * (n : ℝ) * x ^ (n - 1)) x := by
  simpa [mul_assoc] using ((hasDerivAt_id x).fun_pow n).const_mul c

/-- Closed-form Green function on `S_4` (`θ ∈ (0, π)`):
`G(θ, 4) = (1 / (8π²)) (ln(1 - cos θ) - cos θ / (1 - cos θ))`. -/
theorem nsphereGreenRadial_four {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 4 =
      (1 / (8 * Real.pi ^ 2)) *
        (Real.log (1 - Real.cos θ) - Real.cos θ / (1 - Real.cos θ)) := by
  have heq_fn : (fun s : ℝ ↦ (1 / (8 * Real.pi ^ 2)) *
      (Real.log (1 - Real.cos s) - Real.cos s / (1 - Real.cos s))) =
      fun s : ℝ ↦ (1 / (8 * Real.pi ^ 2)) *
        (1 * Real.log (1 - Real.cos s) + (-Real.cos s) / (1 - Real.cos s) ^ 1) := by
    ext s; ring
  rw [congr_fun heq_fn θ]
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have h1mc : (1 - Real.cos t) ≠ 0 := (one_sub_cos_pos_of_mem_Ioo ht).ne'
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  convert hasDerivAt_even_green_form (1 / (8 * Real.pi ^ 2)) 1 1 (fun x ↦ -x) (fun _ ↦ -1)
    (fun x ↦ by simpa using (hasDerivAt_id x).fun_neg) ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_four, unitSphereArea_four, unitSphereArea_five]
  field_simp [Real.pi_ne_zero, hsin, h1mc]
  rw [show 4 - 1 = 3 by omega,
    show Real.sin t ^ 3 = Real.sin t * Real.sin t ^ 2 by ring, Real.sin_sq t]
  ring_nf
  rw [Real.sin_sq t]
  ring

/-- Closed-form Green function on `S_5` (`θ ∈ (0, π)`):
`G(θ, 5) = (cos θ / (8π³ sin³ θ)) (3(θ - π) + 2(π - θ) cos² θ - sin θ cos θ)`. -/
theorem nsphereGreenRadial_five {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 5 =
      (Real.cos θ / (8 * Real.pi ^ 3 * (Real.sin θ) ^ 3)) *
        (3 * (θ - Real.pi) + 2 * (Real.pi - θ) * (Real.cos θ) ^ 2 -
          Real.sin θ * Real.cos θ) := by
  have heq_fn : (fun s : ℝ ↦ (Real.cos s / (8 * Real.pi ^ 3 * (Real.sin s) ^ 3)) *
      (3 * (s - Real.pi) + 2 * (Real.pi - s) * (Real.cos s) ^ 2 - Real.sin s * Real.cos s)) =
      fun s : ℝ ↦ (Real.cos s / (8 * Real.pi ^ 3 * (Real.sin s) ^ 3)) *
        ((s - Real.pi) * (1 + 2 * (Real.sin s) ^ 2) - Real.sin s * Real.cos s * 1) := by
    ext s
    have hcs : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := Real.cos_sq' s
    rw [hcs]; ring
  rw [congr_fun heq_fn θ]
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hA : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ 1 + 2 * u ^ 2) (4 * x) x := fun x ↦
    ((hasDerivAt_monom 2 2 x).const_add 1).congr_deriv (by norm_num)
  convert hasDerivAt_odd_green_form (8 * Real.pi ^ 3) (by positivity) 3
    (fun u ↦ 1 + 2 * u ^ 2) (fun u ↦ 4 * u) (fun _ ↦ 1) (fun _ ↦ 0)
    hA (fun x ↦ hasDerivAt_const x (1 : ℝ)) ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_five, unitSphereArea_five, unitSphereArea_six]
  field_simp [Real.pi_ne_zero, hsin]
  ring_nf
  rw [Real.cos_sq' t, show Real.cos t ^ 3 = Real.cos t * Real.cos t ^ 2 by ring, Real.cos_sq' t]
  ring

/-- Closed-form Green function on `S_6` (`θ ∈ (0, π)`):
`G(θ, 6) = (1 / (16π³)) (3 ln(1 - cos θ) + ((4 cos θ - 5) cos θ) / (1 - cos θ)²)`. -/
theorem nsphereGreenRadial_six {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 6 =
      (1 / (16 * Real.pi ^ 3)) *
        (3 * Real.log (1 - Real.cos θ) +
          ((4 * Real.cos θ - 5) * Real.cos θ) / (1 - Real.cos θ) ^ 2) := by
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have h1mc : (1 - Real.cos t) ≠ 0 := (one_sub_cos_pos_of_mem_Ioo ht).ne'
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hP : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ (4 * u - 5) * u) (8 * x - 5) x := fun x ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ 4 * u - 5) 4 x := by
      simpa using ((hasDerivAt_id x).const_mul 4).sub_const 5
    exact (ha.mul (hasDerivAt_id x)).congr_deriv (by dsimp only [id_eq]; ring)
  convert hasDerivAt_even_green_form (1 / (16 * Real.pi ^ 3)) 3 2
    (fun u ↦ (4 * u - 5) * u) (fun u ↦ 8 * u - 5) hP ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_six, unitSphereArea_six, unitSphereArea_seven]
  field_simp [Real.pi_ne_zero, hsin, h1mc]
  rw [show 6 - 1 = 5 by omega,
    show Real.sin t ^ 5 = Real.sin t * (Real.sin t ^ 2) ^ 2 by ring, Real.sin_sq t]
  ring_nf
  rw [Real.sin_sq t]
  ring

/-- Closed-form Green function on `S_7` (`θ ∈ (0, π)`):
`G(θ, 7) = (cos θ / (16π⁴ sin⁵ θ))`
`  × ((θ - π)(3 + 4 sin² θ + 8 sin⁴ θ) - 3 sin θ cos θ (1 + 2 sin² θ))`. -/
theorem nsphereGreenRadial_seven {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 7 =
      (Real.cos θ / (16 * Real.pi ^ 4 * (Real.sin θ) ^ 5)) *
        ((θ - Real.pi) * (3 + 4 * (Real.sin θ) ^ 2 + 8 * (Real.sin θ) ^ 4) -
          3 * (Real.sin θ * Real.cos θ) * (1 + 2 * (Real.sin θ) ^ 2)) := by
  have heq_fn : (fun s : ℝ ↦ (Real.cos s / (16 * Real.pi ^ 4 * (Real.sin s) ^ 5)) *
      ((s - Real.pi) * (3 + 4 * (Real.sin s) ^ 2 + 8 * (Real.sin s) ^ 4) -
        3 * (Real.sin s * Real.cos s) * (1 + 2 * (Real.sin s) ^ 2))) =
      fun s : ℝ ↦ (Real.cos s / (16 * Real.pi ^ 4 * (Real.sin s) ^ 5)) *
        ((s - Real.pi) * (3 + 4 * (Real.sin s) ^ 2 + 8 * (Real.sin s) ^ 4) -
          Real.sin s * Real.cos s * (3 + 6 * (Real.sin s) ^ 2)) := by
    ext s; ring
  rw [congr_fun heq_fn θ]
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hA : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ 3 + 4 * u ^ 2 + 8 * u ^ 4) (8 * x + 32 * x ^ 3) x := fun x ↦
    (((hasDerivAt_monom 4 2 x).const_add 3).add (hasDerivAt_monom 8 4 x)).congr_deriv
      (by norm_num)
  have hB : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ 3 + 6 * u ^ 2) (12 * x) x := fun x ↦
    ((hasDerivAt_monom 6 2 x).const_add 3).congr_deriv (by norm_num)
  convert hasDerivAt_odd_green_form (16 * Real.pi ^ 4) (by positivity) 5
    (fun u ↦ 3 + 4 * u ^ 2 + 8 * u ^ 4) (fun u ↦ 8 * u + 32 * u ^ 3)
    (fun u ↦ 3 + 6 * u ^ 2) (fun u ↦ 12 * u) hA hB ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_seven, unitSphereArea_seven, unitSphereArea_eight]
  field_simp [Real.pi_ne_zero, hsin]
  ring_nf
  rw [Real.cos_sq' t, show Real.cos t ^ 3 = Real.cos t * Real.cos t ^ 2 by ring, Real.cos_sq' t]
  ring

/-- Closed-form Green function on `S_8` (`θ ∈ (0, π)`):
`G(θ, 8) = (1 / (32π⁴)) (15 ln(1 - cos θ) - (cos θ / (1 - cos θ)³) (33 - 54 cos θ + 23 cos² θ))`. -/
theorem nsphereGreenRadial_eight {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 8 =
      (1 / (32 * Real.pi ^ 4)) *
        (15 * Real.log (1 - Real.cos θ) -
          (Real.cos θ / (1 - Real.cos θ) ^ 3) *
            (33 - 54 * Real.cos θ + 23 * (Real.cos θ) ^ 2)) := by
  have heq_fn : (fun s : ℝ ↦ (1 / (32 * Real.pi ^ 4)) *
      (15 * Real.log (1 - Real.cos s) -
        (Real.cos s / (1 - Real.cos s) ^ 3) * (33 - 54 * Real.cos s + 23 * (Real.cos s) ^ 2))) =
      fun s : ℝ ↦ (1 / (32 * Real.pi ^ 4)) *
        (15 * Real.log (1 - Real.cos s) +
          (-Real.cos s * (33 - 54 * Real.cos s + 23 * (Real.cos s) ^ 2)) /
            (1 - Real.cos s) ^ 3) := by
    ext s; ring
  rw [congr_fun heq_fn θ]
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have h1mc : (1 - Real.cos t) ≠ 0 := (one_sub_cos_pos_of_mem_Ioo ht).ne'
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hP : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ -u * (33 - 54 * u + 23 * u ^ 2))
        (-33 + 108 * x - 69 * x ^ 2) x := fun x ↦ by
    have ha : HasDerivAt (fun u : ℝ ↦ -u) (-1) x := by simpa using (hasDerivAt_id x).fun_neg
    have hb1 : HasDerivAt (fun u : ℝ ↦ 33 - 54 * u) (-54) x := by
      simpa using ((hasDerivAt_id x).const_mul 54).const_sub 33
    have hb : HasDerivAt (fun u : ℝ ↦ 33 - 54 * u + 23 * u ^ 2) (-54 + 46 * x) x :=
      (hb1.add (hasDerivAt_monom 23 2 x)).congr_deriv (by norm_num)
    exact (ha.mul hb).congr_deriv (by norm_num; ring)
  convert hasDerivAt_even_green_form (1 / (32 * Real.pi ^ 4)) 15 3
    (fun u ↦ -u * (33 - 54 * u + 23 * u ^ 2)) (fun u ↦ -33 + 108 * u - 69 * u ^ 2) hP ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_eight, unitSphereArea_eight, unitSphereArea_nine]
  field_simp [Real.pi_ne_zero, hsin, h1mc]
  rw [show 8 - 1 = 7 by omega,
    show Real.sin t ^ 7 = Real.sin t * (Real.sin t ^ 2) ^ 3 by ring, Real.sin_sq t]
  ring_nf
  rw [Real.sin_sq t]
  ring

/-- Closed-form Green function on `S_9` (`θ ∈ (0, π)`):
`G(θ, 9) = (cos θ / (32π⁵ sin⁷ θ))`
`  × (3(θ - π)(5 + 6 sin² θ + 8 sin⁴ θ + 16 sin⁶ θ) - sin θ cos θ (15 + 28 sin² θ + 44 sin⁴ θ))`. -/
theorem nsphereGreenRadial_nine {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 9 =
      (Real.cos θ / (32 * Real.pi ^ 5 * (Real.sin θ) ^ 7)) *
        (3 * (θ - Real.pi) *
            (5 + 6 * (Real.sin θ) ^ 2 + 8 * (Real.sin θ) ^ 4 + 16 * (Real.sin θ) ^ 6) -
          (Real.sin θ * Real.cos θ) *
            (15 + 28 * (Real.sin θ) ^ 2 + 44 * (Real.sin θ) ^ 4)) := by
  have heq_fn : (fun s : ℝ ↦ (Real.cos s / (32 * Real.pi ^ 5 * (Real.sin s) ^ 7)) *
      (3 * (s - Real.pi) *
          (5 + 6 * (Real.sin s) ^ 2 + 8 * (Real.sin s) ^ 4 + 16 * (Real.sin s) ^ 6) -
        (Real.sin s * Real.cos s) * (15 + 28 * (Real.sin s) ^ 2 + 44 * (Real.sin s) ^ 4))) =
      fun s : ℝ ↦ (Real.cos s / (32 * Real.pi ^ 5 * (Real.sin s) ^ 7)) *
        ((s - Real.pi) *
            (15 + 18 * (Real.sin s) ^ 2 + 24 * (Real.sin s) ^ 4 + 48 * (Real.sin s) ^ 6) -
          Real.sin s * Real.cos s * (15 + 28 * (Real.sin s) ^ 2 + 44 * (Real.sin s) ^ 4)) := by
    ext s; ring
  rw [congr_fun heq_fn θ]
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hA : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ 15 + 18 * u ^ 2 + 24 * u ^ 4 + 48 * u ^ 6)
        (36 * x + 96 * x ^ 3 + 288 * x ^ 5) x := fun x ↦
    ((((hasDerivAt_monom 18 2 x).const_add 15).add (hasDerivAt_monom 24 4 x)).add
      (hasDerivAt_monom 48 6 x)).congr_deriv (by norm_num)
  have hB : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ 15 + 28 * u ^ 2 + 44 * u ^ 4) (56 * x + 176 * x ^ 3) x := fun x ↦
    (((hasDerivAt_monom 28 2 x).const_add 15).add (hasDerivAt_monom 44 4 x)).congr_deriv
      (by norm_num)
  convert hasDerivAt_odd_green_form (32 * Real.pi ^ 5) (by positivity) 7
    (fun u ↦ 15 + 18 * u ^ 2 + 24 * u ^ 4 + 48 * u ^ 6)
    (fun u ↦ 36 * u + 96 * u ^ 3 + 288 * u ^ 5)
    (fun u ↦ 15 + 28 * u ^ 2 + 44 * u ^ 4) (fun u ↦ 56 * u + 176 * u ^ 3) hA hB ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_nine, unitSphereArea_nine, unitSphereArea_ten]
  field_simp [Real.pi_ne_zero, hsin]
  ring_nf
  rw [Real.cos_sq' t, show Real.cos t ^ 3 = Real.cos t * Real.cos t ^ 2 by ring, Real.cos_sq' t]
  ring

/-- Closed-form Green function on `S_{10}` (`θ ∈ (0, π)`):
`G(θ, 10) = (1 / (64π⁵))`
`  × (105 ln(1 - cos θ) + (cos θ / (1 - cos θ)⁴) (176 cos³ θ - 599 cos² θ + 696 cos θ - 279))`. -/
theorem nsphereGreenRadial_ten {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) Real.pi) :
    nsphereGreenRadial θ 10 =
      (1 / (64 * Real.pi ^ 5)) *
        (105 * Real.log (1 - Real.cos θ) +
          (Real.cos θ / (1 - Real.cos θ) ^ 4) *
            (176 * (Real.cos θ) ^ 3 - 599 * (Real.cos θ) ^ 2 + 696 * Real.cos θ - 279)) := by
  have heq_fn : (fun s : ℝ ↦ (1 / (64 * Real.pi ^ 5)) *
      (105 * Real.log (1 - Real.cos s) +
        (Real.cos s / (1 - Real.cos s) ^ 4) *
          (176 * (Real.cos s) ^ 3 - 599 * (Real.cos s) ^ 2 + 696 * Real.cos s - 279))) =
      fun s : ℝ ↦ (1 / (64 * Real.pi ^ 5)) *
        (105 * Real.log (1 - Real.cos s) +
          (Real.cos s *
            (176 * (Real.cos s) ^ 3 - 599 * (Real.cos s) ^ 2 + 696 * Real.cos s - 279)) /
            (1 - Real.cos s) ^ 4) := by
    ext s; ring
  rw [congr_fun heq_fn θ]
  apply eq_nsphereGreenRadial_of_hasDerivAt ?_ (fun t ht ↦ ?_) hθ
  · simp [Real.cos_pi_div_two]
  have h1mc : (1 - Real.cos t) ≠ 0 := (one_sub_cos_pos_of_mem_Ioo ht).ne'
  have hsin : Real.sin t ≠ 0 := (Real.sin_pos_of_mem_Ioo ht).ne'
  have hP : ∀ x : ℝ,
      HasDerivAt (fun u : ℝ ↦ u * (176 * u ^ 3 - 599 * u ^ 2 + 696 * u - 279))
        (704 * x ^ 3 - 1797 * x ^ 2 + 1392 * x - 279) x := fun x ↦ by
    have hb1 : HasDerivAt (fun u : ℝ ↦ 176 * u ^ 3 - 599 * u ^ 2)
        (528 * x ^ 2 - 1198 * x) x :=
      ((hasDerivAt_monom 176 3 x).sub (hasDerivAt_monom 599 2 x)).congr_deriv (by norm_num)
    have hb2 : HasDerivAt (fun u : ℝ ↦ 696 * u - 279) 696 x := by
      simpa using ((hasDerivAt_id x).const_mul 696).sub_const 279
    have hb : HasDerivAt (fun u : ℝ ↦ 176 * u ^ 3 - 599 * u ^ 2 + 696 * u - 279)
        (528 * x ^ 2 - 1198 * x + 696) x := by
      convert hb1.add hb2 using 1
      ext u; dsimp; ring
    exact ((hasDerivAt_id x).mul hb).congr_deriv (by dsimp only [id_eq]; ring)
  convert hasDerivAt_even_green_form (1 / (64 * Real.pi ^ 5)) 105 4
    (fun u ↦ u * (176 * u ^ 3 - 599 * u ^ 2 + 696 * u - 279))
    (fun u ↦ 704 * u ^ 3 - 1797 * u ^ 2 + 1392 * u - 279) hP ht using 1
  rw [nsphereRepulsiveForce_def, sinPowIntegral_ten, unitSphereArea_ten, unitSphereArea_eleven]
  field_simp [Real.pi_ne_zero, hsin, h1mc]
  rw [show 10 - 1 = 9 by omega,
    show Real.sin t ^ 9 = Real.sin t * (Real.sin t ^ 2) ^ 4 by ring, Real.sin_sq t]
  ring_nf
  rw [Real.sin_sq t]
  ring

end Papers.arxiv_2211_08236
