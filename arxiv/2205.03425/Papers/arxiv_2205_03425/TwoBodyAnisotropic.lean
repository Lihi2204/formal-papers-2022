module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Zhang, Giuseppe Mussardo, "Hidden
   Bethe states in a partially integrable model", arXiv:2205.03425 (v1),
   https://arxiv.org/abs/2205.03425v1, DOI: https://doi.org/10.1103/PhysRevB.106.134420. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03425.TwoBody
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Anisotropic Two-Body Scar Solutions, Log BAE, Exact Normalization, and $L = 4$ Witnesses

Continuation of Section III.B (`\label{sec:2bdy}`, lines 270–291) of Zhang and Mussardo
(`arXiv:2205.03425v1`): general anisotropic ($\Delta \in \mathbb{R}$) two-body Bethe Ansatz
eigenstates, equivalence with the distance-coordinate recurrence, logarithmic Bethe Ansatz
equations, exact finite-chain squared normalization, and concrete $L = 4$ non-vacuity checks under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03425

open scoped Real

private lemma siteConfig_two_lt {L : ℕ} (I : SiteConfig L 2) : (I 0 : ℕ) < (I 1 : ℕ) :=
  I.strictMono (by decide : (0 : Fin 2) < 1)

private lemma exp_I_sub_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * x) - Complex.exp (-Complex.I * x) = 2 * Complex.I * Real.sin x := by
  rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_I_add_exp_neg_I (x : ℝ) :
    Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) = 2 * Real.cos x := by
  rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
    show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma exp_add_inv_eq_two_cos (x : ℝ) :
    Complex.exp (Complex.I * x) + (Complex.exp (Complex.I * x))⁻¹ = 2 * Real.cos x := by
  rw [← Complex.exp_neg, show -(Complex.I * x) = -Complex.I * x by ring, exp_I_add_exp_neg_I]

private lemma two_cos_sub_add_two_cos_add (θ α : ℝ) :
    2 * Real.cos (θ - α) + 2 * Real.cos (θ + α) = 4 * Real.cos θ * Real.cos α := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Anisotropic ($\Delta \in \mathbb{R}$) distance-coordinate recurrence sequence (line 274):
$a_r^{(s)}(\Delta) = e^{i\theta(2r + s - 1)} (\sin(s\alpha)/\sin\alpha +
(\Delta/\cos\theta) \sin((s-1)\alpha)/\sin\alpha)$. -/
noncomputable def twoBodyAnisoSeq (Δ θ α : ℝ) (r : ℤ) (s : ℕ) : ℂ :=
  Complex.exp (Complex.I * θ * (2 * (r : ℂ) + (s : ℂ) - 1)) *
    (Real.sin (s * α) / Real.sin α +
      (Δ / Real.cos θ) * (Real.sin (((s : ℝ) - 1) * α) / Real.sin α))

/-- Unfolded formula for `twoBodyAnisoSeq`. -/
theorem twoBodyAnisoSeq_def (Δ θ α : ℝ) (r : ℤ) (s : ℕ) :
    twoBodyAnisoSeq Δ θ α r s =
      Complex.exp (Complex.I * θ * (2 * (r : ℂ) + (s : ℂ) - 1)) *
        (Real.sin (s * α) / Real.sin α +
          (Δ / Real.cos θ) * (Real.sin (((s : ℝ) - 1) * α) / Real.sin α)) := by rfl

@[simp] theorem twoBodyAnisoSeq_apply (Δ θ α : ℝ) (r : ℤ) (s : ℕ) :
    twoBodyAnisoSeq Δ θ α r s =
      Complex.exp (Complex.I * θ * (2 * (r : ℂ) + (s : ℂ) - 1)) *
        (Real.sin (s * α) / Real.sin α +
          (Δ / Real.cos θ) * (Real.sin (((s : ℝ) - 1) * α) / Real.sin α)) := by rfl

/-- At $\Delta = 0$, `twoBodyAnisoSeq` coincides with the isotropic sequence `twoBodyIsoSeq`. -/
theorem twoBodyAnisoSeq_zero_eq (θ α : ℝ) (r : ℤ) (s : ℕ) :
    twoBodyAnisoSeq 0 θ α r s = twoBodyIsoSeq θ α r s := by simp [twoBodyAnisoSeq]

/-- Equivalence between the anisotropic Bethe weight (line 288) and `twoBodyAnisoSeq` (line 274). -/
theorem twoBodyBetheWeight_eq_smul_twoBodyAnisoSeq {L : ℕ} (Δ θ α : ℝ)
    (hcos : Real.cos θ ≠ 0)
    (hden : (Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α) ≠ 0)
    (hsin : Real.sin α ≠ 0) (I : SiteConfig L 2) :
    twoBodyBetheWeight L
        (((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
          ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)))
        (Complex.exp (Complex.I * (θ - α))) (Complex.exp (Complex.I * (θ + α))) I =
      (2 * Complex.I * Complex.exp (Complex.I * θ) * Real.cos θ * Real.sin α /
        ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))) *
        twoBodyAnisoSeq Δ θ α (I 0 : ℕ) ((I 1 : ℕ) - (I 0 : ℕ)) := by
  have hlt := siteConfig_two_lt I
  obtain ⟨i, hi⟩ : ∃ i, (I 0 : ℕ) = i := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, (I 1 : ℕ) = j := ⟨_, rfl⟩
  rw [hi] at hlt; rw [hj] at hlt; set s := j - i
  have hj_c : (j : ℂ) = (i : ℂ) + (s : ℂ) := by exact_mod_cast (by omega : j = i + s)
  have hcos_c : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  simp only [twoBodyBetheWeight_apply, twoBodyAnisoSeq_apply, hi, hj, ← Complex.exp_nat_mul,
    Int.cast_natCast]
  rw [hj_c, mul_assoc (_ / _), ← Complex.exp_add, ← Complex.exp_add]
  have h1 : (i : ℂ) * (Complex.I * ((θ : ℂ) - α)) + ((i : ℂ) + s) * (Complex.I * (θ + α)) =
      Complex.I * θ * (2 * i + s) + Complex.I * ((s : ℝ) * α : ℝ) := by push_cast; ring
  have h2 : ((i : ℂ) + s) * (Complex.I * ((θ : ℂ) - α)) + i * (Complex.I * (θ + α)) =
      Complex.I * θ * (2 * i + s) + (-Complex.I * ((s : ℝ) * α : ℝ)) := by push_cast; ring
  rw [h1, h2, Complex.exp_add, Complex.exp_add]
  have hdiff : ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
      Complex.exp (Complex.I * ((s : ℝ) * α : ℝ)) -
      ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) *
        Complex.exp (-Complex.I * ((s : ℝ) * α : ℝ)) =
      2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin (s * α) +
        Δ * Real.sin (((s : ℝ) - 1) * α)) := by
    have ha : Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * ((s : ℝ) * α : ℝ)) =
        Complex.exp (Complex.I * ((((s : ℝ) - 1) * α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hb : Complex.exp (Complex.I * α) * Complex.exp (-Complex.I * ((s : ℝ) * α : ℝ)) =
        Complex.exp (-Complex.I * ((((s : ℝ) - 1) * α : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hc : Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * ((s : ℝ) * α : ℝ)) -
        Complex.exp (Complex.I * α) * Complex.exp (-Complex.I * ((s : ℝ) * α : ℝ)) =
        2 * Complex.I * Real.sin (((s : ℝ) - 1) * α) := by
      rw [ha, hb, exp_I_sub_exp_neg_I]
    linear_combination (Real.cos θ : ℂ) * exp_I_sub_exp_neg_I (s * α) + (Δ : ℂ) * hc
  rw [show j - i = s from rfl]
  have hexp_c : Complex.exp (Complex.I * θ) *
      Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s - 1)) =
      Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hinner : ((Real.sin (s * α) : ℂ) / Real.sin α +
      (Δ : ℂ) / Real.cos θ * ((Real.sin (((s : ℝ) - 1) * α) : ℂ) / Real.sin α)) *
      ((Real.cos θ : ℂ) * Real.sin α) =
      (Real.cos θ : ℂ) * Real.sin (s * α) + Δ * Real.sin (((s : ℝ) - 1) * α) := by
    calc _ = (Real.cos θ : ℂ) * ((Real.sin (s * α) : ℂ) / Real.sin α * Real.sin α) +
          Δ * ((Real.cos θ : ℂ) / Real.cos θ) *
            ((Real.sin (((s : ℝ) - 1) * α) : ℂ) / Real.sin α * Real.sin α) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hsin_c, div_mul_cancel₀ _ hsin_c, div_self hcos_c, mul_one]
  apply mul_right_cancel₀ hden
  calc (Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s)) *
          Complex.exp (Complex.I * ((s : ℝ) * α : ℝ)) -
        ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
          ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
          (Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s)) *
            Complex.exp (-Complex.I * ((s : ℝ) * α : ℝ)))) *
        ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))
      = Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s)) *
          (((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
            Complex.exp (Complex.I * ((s : ℝ) * α : ℝ)) -
          (((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
            ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
              ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))) *
            Complex.exp (-Complex.I * ((s : ℝ) * α : ℝ))) := by ring
    _ = Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s)) *
          (2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin (s * α) +
            Δ * Real.sin (((s : ℝ) - 1) * α))) := by
          rw [div_mul_cancel₀ _ hden, hdiff]
    _ = 2 * Complex.I * (Complex.exp (Complex.I * θ) *
          Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s - 1))) *
          ((Real.cos θ : ℂ) * Real.sin (s * α) + Δ * Real.sin (((s : ℝ) - 1) * α)) := by
          rw [hexp_c]; ring
    _ = 2 * Complex.I * (Complex.exp (Complex.I * θ) *
          Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s - 1))) *
          (((Real.sin (s * α) : ℂ) / Real.sin α +
            (Δ : ℂ) / Real.cos θ * ((Real.sin (((s : ℝ) - 1) * α) : ℂ) / Real.sin α)) *
            ((Real.cos θ : ℂ) * Real.sin α)) := by rw [hinner]
    _ = ((2 * Complex.I * Complex.exp (Complex.I * θ) * Real.cos θ * Real.sin α /
            ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))) *
            ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))) *
          (Complex.exp (Complex.I * θ * (2 * (i : ℂ) + s - 1)) *
            ((Real.sin (s * α) : ℂ) / Real.sin α +
              (Δ : ℂ) / Real.cos θ *
                ((Real.sin (((s : ℝ) - 1) * α) : ℂ) / Real.sin α))) := by
          rw [div_mul_cancel₀ _ hden]; ring
    _ = _ := by ring

/-- When $e^{2iL\theta} = 1$ and $e^{iL(\alpha - \theta)} = S_{12}$, `twoBodyAnisoSeq Δ θ α`
satisfies `IsTwoBodyAPBC L`. -/
theorem twoBodyAnisoSeq_isTwoBodyAPBC {L : ℕ} (_hL : 1 ≤ L) (Δ θ α : ℝ)
    (hcos : Real.cos θ ≠ 0)
    (hden : (Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α) ≠ 0)
    (ht : Complex.exp (2 * Complex.I * L * θ) = 1)
    (hq : Complex.exp (Complex.I * L * (α - θ)) =
      ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
        ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))) :
    IsTwoBodyAPBC L (twoBodyAnisoSeq Δ θ α) := by
  rw [isTwoBodyAPBC_def]
  refine ⟨Complex.exp (2 * Complex.I * θ), ?_, fun r s ↦ ?_, fun r hr1 hrL ↦ ?_⟩
  · rw [← Complex.exp_nat_mul, show (L : ℂ) * (2 * Complex.I * θ) = 2 * Complex.I * L * θ by ring,
      ht]
  · simp only [twoBodyAnisoSeq_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  · by_cases hsin : Real.sin α = 0
    · simp [hsin]
    · set S₁₂ : ℂ := ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
        ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))
      have hS0 : S₁₂ ≠ 0 := by rw [← hq]; exact Complex.exp_ne_zero _
      have hLα_p : Complex.exp (Complex.I * L * θ) * Complex.exp (Complex.I * L * α) = S₁₂ := by
        rw [← Complex.exp_add, show Complex.I * L * θ + Complex.I * L * α =
          2 * Complex.I * L * θ + Complex.I * L * (α - θ) by ring, Complex.exp_add, ht, one_mul,
          hq]
      have hLα_m : Complex.exp (Complex.I * L * θ) * Complex.exp (-Complex.I * L * α) = S₁₂⁻¹ := by
        rw [← Complex.exp_add, show Complex.I * L * θ + -Complex.I * L * α =
          -(Complex.I * L * (α - θ)) by ring, Complex.exp_neg, hq]
      have hmain : Complex.exp (Complex.I * L * θ) *
          (2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin (((L - r : ℕ) : ℝ) * α) +
            Δ * Real.sin ((((L - r : ℕ) : ℝ) - 1) * α))) =
          -(2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin ((r : ℝ) * α) +
            Δ * Real.sin (((r : ℝ) - 1) * α))) := by
        rw [show 2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin (((L - r : ℕ) : ℝ) * α) +
              Δ * Real.sin ((((L - r : ℕ) : ℝ) - 1) * α)) =
            (Real.cos θ : ℂ) * (2 * Complex.I * Real.sin (((L - r : ℕ) : ℝ) * α)) +
              Δ * (2 * Complex.I * Real.sin ((((L - r : ℕ) : ℝ) - 1) * α)) by ring,
          show 2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin ((r : ℝ) * α) +
              Δ * Real.sin (((r : ℝ) - 1) * α)) =
            (Real.cos θ : ℂ) * (2 * Complex.I * Real.sin ((r : ℝ) * α)) +
              Δ * (2 * Complex.I * Real.sin (((r : ℝ) - 1) * α)) by ring,
          ← exp_I_sub_exp_neg_I (((L - r : ℕ) : ℝ) * α),
          ← exp_I_sub_exp_neg_I ((((L - r : ℕ) : ℝ) - 1) * α),
          ← exp_I_sub_exp_neg_I ((r : ℝ) * α),
          ← exp_I_sub_exp_neg_I (((r : ℝ) - 1) * α)]
        have hp1 : Complex.exp (Complex.I * (((L - r : ℕ) : ℝ) * α : ℝ)) =
            Complex.exp (Complex.I * L * α) * Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) := by
          rw [← Complex.exp_add, Nat.cast_sub (le_of_lt hrL)]; congr 1; push_cast; ring
        have hm1 : Complex.exp (-Complex.I * (((L - r : ℕ) : ℝ) * α : ℝ)) =
            Complex.exp (-Complex.I * L * α) * Complex.exp (Complex.I * ((r : ℝ) * α : ℝ)) := by
          rw [← Complex.exp_add, Nat.cast_sub (le_of_lt hrL)]; congr 1; push_cast; ring
        have hp2 : Complex.exp (Complex.I * ((((L - r : ℕ) : ℝ) - 1) * α : ℝ)) =
            Complex.exp (Complex.I * L * α) * Complex.exp (-Complex.I * α) *
              Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub (le_of_lt hrL)]
          congr 1; push_cast; ring
        have hm2 : Complex.exp (-Complex.I * ((((L - r : ℕ) : ℝ) - 1) * α : ℝ)) =
            Complex.exp (-Complex.I * L * α) * Complex.exp (Complex.I * α) *
              Complex.exp (Complex.I * ((r : ℝ) * α : ℝ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, Nat.cast_sub (le_of_lt hrL)]
          congr 1; push_cast; ring
        have hr1p : Complex.exp (Complex.I * (((r : ℝ) - 1) * α : ℝ)) =
            Complex.exp (-Complex.I * α) * Complex.exp (Complex.I * ((r : ℝ) * α : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hr1m : Complex.exp (-Complex.I * (((r : ℝ) - 1) * α : ℝ)) =
            Complex.exp (Complex.I * α) * Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hp1, hm1, hp2, hm2, hr1p, hr1m]
        calc Complex.exp (Complex.I * L * θ) *
              ((Real.cos θ : ℂ) * (Complex.exp (Complex.I * L * α) *
                Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) -
                Complex.exp (-Complex.I * L * α) * Complex.exp (Complex.I * ((r : ℝ) * α : ℝ))) +
              Δ * (Complex.exp (Complex.I * L * α) * Complex.exp (-Complex.I * α) *
                Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) -
                Complex.exp (-Complex.I * L * α) * Complex.exp (Complex.I * α) *
                  Complex.exp (Complex.I * ((r : ℝ) * α : ℝ))))
            = S₁₂ * ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
                Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) -
              S₁₂⁻¹ * ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) *
                Complex.exp (Complex.I * ((r : ℝ) * α : ℝ)) := by
                linear_combination
                  ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
                    Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) * hLα_p -
                  ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) *
                    Complex.exp (Complex.I * ((r : ℝ) * α : ℝ)) * hLα_m
          _ = ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) *
                Complex.exp (-Complex.I * ((r : ℝ) * α : ℝ)) -
              ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) *
                Complex.exp (Complex.I * ((r : ℝ) * α : ℝ)) := by
                dsimp only [S₁₂]
                have hnum : (Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α) ≠ 0 := by
                  intro hz; apply hS0; dsimp only [S₁₂]; rw [hz, zero_div]
                rw [div_mul_cancel₀ _ hden, inv_div, div_mul_cancel₀ _ hnum]
          _ = _ := by ring
      have hexp_split : Complex.exp (Complex.I * θ * (2 * (r : ℂ) + ((L - r : ℕ) : ℂ) - 1)) =
          Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) * Complex.exp (Complex.I * L * θ) := by
        rw [← Complex.exp_add, Nat.cast_sub (le_of_lt hrL)]; congr 1; ring
      have hcos_c : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
      have hsin_c : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
      simp only [twoBodyAnisoSeq_apply, Int.cast_natCast, Int.cast_zero, mul_zero, zero_add,
        hexp_split]
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (mul_ne_zero hcos_c hsin_c))
      have hL1 : Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) * Complex.exp (Complex.I * L * θ) *
          (Real.sin (((L - r : ℕ) : ℝ) * α) / Real.sin α +
            (Δ / Real.cos θ) * (Real.sin ((((L - r : ℕ) : ℝ) - 1) * α) / Real.sin α)) *
          (2 * Complex.I * Real.cos θ * Real.sin α) =
          Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) *
            (Complex.exp (Complex.I * L * θ) *
              (2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin (((L - r : ℕ) : ℝ) * α) +
                Δ * Real.sin ((((L - r : ℕ) : ℝ) - 1) * α)))) := by
        field_simp [hcos_c, hsin_c]
      have hR1 : -(Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) *
          (Real.sin ((r : ℝ) * α) / Real.sin α +
            (Δ / Real.cos θ) * (Real.sin (((r : ℝ) - 1) * α) / Real.sin α))) *
          (2 * Complex.I * Real.cos θ * Real.sin α) =
          Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) *
            (-(2 * Complex.I * ((Real.cos θ : ℂ) * Real.sin ((r : ℝ) * α) +
              Δ * Real.sin (((r : ℝ) - 1) * α)))) := by
        field_simp [hcos_c, hsin_c]
      rw [show (2 * Complex.I) * ((Real.cos θ : ℂ) * Real.sin α) *
          (Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) * Complex.exp (Complex.I * L * θ) *
            (Real.sin (((L - r : ℕ) : ℝ) * α) / Real.sin α +
              (Δ / Real.cos θ) * (Real.sin ((((L - r : ℕ) : ℝ) - 1) * α) / Real.sin α))) =
          (Complex.exp (Complex.I * θ * ((r : ℂ) - 1)) * Complex.exp (Complex.I * L * θ) *
            (Real.sin (((L - r : ℕ) : ℝ) * α) / Real.sin α +
              (Δ / Real.cos θ) * (Real.sin ((((L - r : ℕ) : ℝ) - 1) * α) / Real.sin α))) *
            (2 * Complex.I * Real.cos θ * Real.sin α) by ring,
        hL1, hmain, ← hR1]
      ring

/-- Energy identity $-L + 4 - 4\cos\theta\cos\alpha = -L + 4 - 2\cos(\theta-\alpha) -
2\cos(\theta+\alpha)$ (lines 281 and 287). -/
theorem twoBody_energy_eq (L : ℕ) (θ α : ℝ) :
    -(L : ℝ) + 4 - 4 * Real.cos θ * Real.cos α =
      -(L : ℝ) + 4 - 2 * Real.cos (θ - α) - 2 * Real.cos (θ + α) := by
  have := two_cos_sub_add_two_cos_add θ α; linarith

/-- Exact anisotropic ($\Delta \in \mathbb{R}$) two-body Bethe eigenstate theorem (lines 279–290):
under quantization $e^{iL(\alpha - \theta)} = S_{12}$ and $e^{2iL\theta} = 1$,
`scarState colors (twoBodyBetheWeight L S₁₂ μ₁ μ₂)` is an exact eigenstate of `hamiltonian L N Δ`
with eigenvalue $-L + 4 - 4\cos\theta\cos\alpha$. -/
theorem hamiltonian_scarState_twoBodyAniso {L N : ℕ} [NeZero L] (hL : 2 ≤ L) (Δ : ℝ)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (θ α : ℝ)
    (hden : (Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α) ≠ 0)
    (ht : Complex.exp (2 * Complex.I * L * θ) = 1)
    (hq : Complex.exp (Complex.I * L * (α - θ)) =
      ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
        ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))) :
    let S₁₂ : ℂ := ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
      ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α))
    let μ₁ : ℂ := Complex.exp (Complex.I * (θ - α))
    let μ₂ : ℂ := Complex.exp (Complex.I * (θ + α))
    hamiltonian L N Δ (scarState colors (twoBodyBetheWeight L S₁₂ μ₁ μ₂)) =
      (-(L : ℂ) + 4 - 4 * Real.cos θ * Real.cos α) •
        scarState colors (twoBodyBetheWeight L S₁₂ μ₁ μ₂) := by
  intro S₁₂ μ₁ μ₂
  have hS0 : S₁₂ ≠ 0 := by dsimp only [S₁₂]; rw [← hq]; exact Complex.exp_ne_zero _
  have hbc₁ : μ₁ ^ L * S₁₂ = 1 := by
    dsimp only [μ₁]
    rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * ((θ : ℂ) - α)) =
      -(Complex.I * L * (α - θ)) by ring, Complex.exp_neg, hq, inv_mul_cancel₀ hS0]
  have hbc₂ : μ₂ ^ L = S₁₂ := by
    dsimp only [μ₂]
    rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * ((θ : ℂ) + α)) =
      2 * Complex.I * L * θ + Complex.I * L * (α - θ) by ring, Complex.exp_add, ht, one_mul, hq]
  have hsc : (1 - S₁₂) * (μ₁ * μ₂ + 1) + 2 * (Δ : ℂ) * (μ₂ - S₁₂ * μ₁) = 0 := by
    have hprod : μ₁ * μ₂ = Complex.exp (2 * Complex.I * θ) := by
      dsimp only [μ₁, μ₂]; rw [← Complex.exp_add]; congr 1; ring
    have h1 : Complex.exp (2 * Complex.I * θ) + 1 =
        2 * Complex.exp (Complex.I * θ) * Real.cos θ := by
      rw [show Complex.exp (2 * Complex.I * θ) + 1 = Complex.exp (Complex.I * θ) *
          (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) by
          rw [mul_add, ← Complex.exp_add, ← Complex.exp_add,
            show Complex.I * θ + Complex.I * θ = 2 * Complex.I * θ by ring,
            show Complex.I * θ + -Complex.I * θ = 0 by ring, Complex.exp_zero],
        exp_I_add_exp_neg_I]; ring
    have h2 : μ₂ - S₁₂ * μ₁ = Complex.exp (Complex.I * θ) *
        (Complex.exp (Complex.I * α) - S₁₂ * Complex.exp (-Complex.I * α)) := by
      dsimp only [μ₁, μ₂]
      rw [show Complex.I * ((θ : ℂ) + α) = Complex.I * θ + Complex.I * α by ring,
        show Complex.I * ((θ : ℂ) - α) = Complex.I * θ + -Complex.I * α by ring,
        Complex.exp_add, Complex.exp_add]; ring
    rw [hprod, h1, h2]
    apply mul_left_cancel₀ hden
    rw [mul_zero, mul_add]
    have hS_mul : ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) * S₁₂ =
        (Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α) := by
      dsimp only [S₁₂]; exact mul_div_cancel₀ _ hden
    linear_combination (-(2 * Complex.exp (Complex.I * θ) * Real.cos θ +
      2 * (Δ : ℂ) * Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * α))) * hS_mul
  rw [hamiltonian_scarState_eq_smul_iff hL]
  intro I
  rw [scarLaplacian_twoBodyBetheWeight hL Δ S₁₂ μ₁ μ₂ (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _) hbc₁ hbc₂ hsc I]
  have e1 := exp_add_inv_eq_two_cos (θ - α)
  have e2 := exp_add_inv_eq_two_cos (θ + α)
  have hc := congrArg Complex.ofReal (two_cos_sub_add_two_cos_add θ α)
  rw [Complex.ofReal_sub] at e1
  rw [Complex.ofReal_add] at e2
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] at hc
  dsimp only [μ₁, μ₂]
  linear_combination twoBodyBetheWeight L S₁₂ μ₁ μ₂ I * (e1 + e2 + hc)

/-- Equivalence between the exponential two-body quantization condition (line 279) and the
logarithmic Bethe Ansatz equation (line 283) when $\cos\theta + \Delta\cos\alpha \neq 0$. -/
theorem exp_quantization_iff_logBAE (L : ℕ) (Δ θ α : ℝ)
    (hden : Real.cos θ + Δ * Real.cos α ≠ 0) :
    Complex.exp (Complex.I * L * (α - θ)) =
      ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
        ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) ↔
      ∃ J : ℤ, (L : ℝ) * (α - θ) + 2 * Real.pi * J =
        2 * Real.arctan (Δ * Real.sin α / (Real.cos θ + Δ * Real.cos α)) := by
  set x : ℝ := Real.cos θ + Δ * Real.cos α
  set y : ℝ := Δ * Real.sin α
  set φ : ℝ := Real.arctan (y / x)
  have hcos_pos : 0 < Real.cos φ := Real.cos_arctan_pos _
  have hcos_ne : (Real.cos φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hcos_pos)
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hsin_eq : x * Real.sin φ = y * Real.cos φ := by
    have htan : Real.sin φ / Real.cos φ = y / x := by
      simpa only [Real.tan_eq_sin_div_cos, φ] using Real.tan_arctan (y / x)
    field_simp [ne_of_gt hcos_pos, hden] at htan
    linarith [htan]
  have hsin_c : (x : ℂ) * Real.sin φ = (y : ℂ) * Real.cos φ := by exact_mod_cast hsin_eq
  have hnum_eq : ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) =
      (x + Complex.I * y) := by
    rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    dsimp only [x, y]; push_cast; ring
  have hden_eq : ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) =
      (x - Complex.I * y) := by
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    dsimp only [x, y]; push_cast; ring
  have hm1 : (Real.cos φ : ℂ) * (x + Complex.I * y) = x * Complex.exp (Complex.I * φ) := by
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    linear_combination Complex.I * hsin_c.symm
  have hm2 : (Real.cos φ : ℂ) * (x - Complex.I * y) = x * Complex.exp (-Complex.I * φ) := by
    rw [show -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_neg]
    linear_combination -Complex.I * hsin_c.symm
  have hden_ne : (x : ℂ) - Complex.I * y ≠ 0 := by
    intro h0
    have hmul := congrArg (fun z : ℂ ↦ (Real.cos φ : ℂ) * z) h0
    rw [mul_zero, hm2] at hmul
    exact mul_ne_zero hx_c (Complex.exp_ne_zero _) hmul
  have hS : ((Real.cos θ : ℂ) + Δ * Complex.exp (Complex.I * α)) /
      ((Real.cos θ : ℂ) + Δ * Complex.exp (-Complex.I * α)) =
      Complex.exp (Complex.I * (2 * φ)) := by
    rw [hnum_eq, hden_eq, div_eq_iff hden_ne]
    apply mul_left_cancel₀ hcos_ne
    calc (Real.cos φ : ℂ) * ((x : ℂ) + Complex.I * y) = x * Complex.exp (Complex.I * φ) := hm1
      _ = Complex.exp (Complex.I * (2 * φ)) * (x * Complex.exp (-Complex.I * φ)) := by
          rw [mul_left_comm, ← Complex.exp_add]; congr 2; ring
      _ = Complex.exp (Complex.I * (2 * φ)) * ((Real.cos φ : ℂ) * ((x : ℂ) - Complex.I * y)) := by
          rw [hm2]
      _ = _ := by ring
  rw [hS, show Complex.I * (L : ℂ) * ((α : ℂ) - θ) = Complex.I * ((L : ℝ) * (α - θ) : ℝ) by
      push_cast; ring,
    show Complex.I * (2 * (φ : ℂ)) = Complex.I * ((2 * φ : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have heq : Complex.I * (((L : ℝ) * (α - θ) : ℝ) : ℂ) =
        Complex.I * (((2 * φ + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) := by
      rw [hn]; push_cast; ring
    have hre := Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero heq)
    push_cast; linarith
  · rintro ⟨J, hJ⟩
    refine ⟨-J, ?_⟩
    have hJ' : (L : ℂ) * ((α : ℂ) - θ) + 2 * Real.pi * (J : ℂ) = 2 * (φ : ℂ) := by
      exact_mod_cast hJ
    push_cast; linear_combination Complex.I * hJ'

/-- Exact squared norm sum for two-body Bethe states (line 290):
$\sum_I |w_I|^2 = L^2 - L - L e^{iL\theta} \sin((L-1)\alpha) / \sin\alpha$. -/
theorem sum_normSq_twoBodyBetheWeight {L : ℕ} (hL : 2 ≤ L) (θ α : ℝ)
    (ht : Complex.exp (2 * Complex.I * L * θ) = 1) (hsin : Real.sin α ≠ 0) :
    ∑ I : SiteConfig L 2,
      ‖twoBodyBetheWeight L (Complex.exp (Complex.I * (θ + α)) ^ L)
        (Complex.exp (Complex.I * (θ - α))) (Complex.exp (Complex.I * (θ + α))) I‖ ^ 2 =
      (L : ℝ) ^ 2 - (L : ℝ) -
        (L : ℝ) * (Complex.exp (Complex.I * L * θ)).re *
          Real.sin (((L : ℝ) - 1) * α) / Real.sin α := by
  set ε := Complex.exp (Complex.I * L * θ)
  have hε : ε ^ 2 = 1 := by
    dsimp only [ε]; rw [← Complex.exp_nat_mul]; convert ht using 2; push_cast; ring
  have hε_pm : ε = 1 ∨ ε = -1 := (mul_eq_zero.mp (by
    linear_combination hε : (ε - 1) * (ε + 1) = 0)).elim
    (fun h ↦ Or.inl (sub_eq_zero.mp h)) fun h ↦ Or.inr (by linear_combination h)
  have hterm : ∀ I : SiteConfig L 2,
      ‖twoBodyBetheWeight L (Complex.exp (Complex.I * (θ + α)) ^ L)
        (Complex.exp (Complex.I * (θ - α))) (Complex.exp (Complex.I * (θ + α))) I‖ ^ 2 =
      2 - 2 * ε.re * Real.cos (((2 * ((I 1 : ℕ) - (I 0 : ℕ) : ℕ) : ℝ) - L) * α) := fun I ↦ by
    have hlt := siteConfig_two_lt I; have hI1b := (I 1).2
    set i := (I 0 : ℕ); set j := (I 1 : ℕ); set s := j - i
    have hj : (j : ℂ) = (i : ℂ) + s := by exact_mod_cast (by omega : j = i + s)
    have hLsR : ((L - s : ℕ) : ℝ) = (L : ℝ) - s := Nat.cast_sub (by omega)
    set u := Complex.exp (Complex.I * ((s : ℝ) * α : ℝ))
    set v := Complex.exp (Complex.I * (((L - s : ℕ) : ℝ) * α : ℝ))
    have hfact : twoBodyBetheWeight L (Complex.exp (Complex.I * (θ + α)) ^ L)
        (Complex.exp (Complex.I * (θ - α))) (Complex.exp (Complex.I * (θ + α))) I =
        Complex.exp (Complex.I * ((θ * (i + j) : ℝ) : ℂ)) * (u - ε * v) := by
      have hi0 : (I 0 : ℕ) = i := rfl
      have hj0 : (I 1 : ℕ) = j := rfl
      have hjR : (j : ℝ) = (i : ℝ) + s := by exact_mod_cast (by omega : j = i + s)
      simp only [twoBodyBetheWeight_apply, ← Complex.exp_nat_mul]
      have hLHS : Complex.exp ((I 0 : ℕ) * (Complex.I * (θ - α))) *
            Complex.exp ((I 1 : ℕ) * (Complex.I * (θ + α))) -
          Complex.exp (L * (Complex.I * (θ + α))) *
            Complex.exp ((I 1 : ℕ) * (Complex.I * (θ - α))) *
            Complex.exp ((I 0 : ℕ) * (Complex.I * (θ + α))) =
          Complex.exp (Complex.I * ((θ * (i + j) : ℝ) : ℂ) + Complex.I * ((s : ℝ) * α : ℝ)) -
          Complex.exp (Complex.I * ((θ * (i + j) : ℝ) : ℂ) + Complex.I * L * θ +
            Complex.I * (((L - s : ℕ) : ℝ) * α : ℝ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, hi0, hj0]
        congr 1
        · congr 1; rw [hj, hjR]; push_cast; ring
        · congr 1; rw [hj, hjR, hLsR]; push_cast; ring
      dsimp only [u, v, ε]
      rw [hLHS, mul_sub, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have hnorm1 : ‖Complex.exp (Complex.I * ((θ * (i + j) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm Complex.I _]; exact Complex.norm_exp_ofReal_mul_I _
    rw [hfact, norm_mul, hnorm1, one_mul, ← Complex.normSq_eq_norm_sq]
    have hconj_u : starRingEnd ℂ u = Complex.exp (-Complex.I * ((s : ℝ) * α : ℝ)) := by
      dsimp only [u]; rw [← Complex.exp_conj]; simp [Complex.conj_I]
    have hconj_v : starRingEnd ℂ v = Complex.exp (-Complex.I * (((L - s : ℕ) : ℝ) * α : ℝ)) := by
      dsimp only [v]; rw [← Complex.exp_conj]; simp [Complex.conj_I]
    have hconj_ε : starRingEnd ℂ ε = ε := by rcases hε_pm with h1 | h1 <;> simp [h1]
    have hε_sq : ε * ε = 1 := by linear_combination hε
    have huv : u * starRingEnd ℂ v + v * starRingEnd ℂ u =
        2 * Real.cos (((2 * (s : ℝ) - L) * α : ℝ)) := by
      dsimp only [u, v]; rw [hconj_u, hconj_v, ← Complex.exp_add, ← Complex.exp_add, hLsR]
      have ha : Complex.I * ((s : ℝ) * α : ℝ) + -Complex.I * (((L : ℝ) - s) * α : ℝ) =
          Complex.I * (((2 * (s : ℝ) - L) * α : ℝ) : ℂ) := by push_cast; ring
      have hb : Complex.I * (((L : ℝ) - s) * α : ℝ) + -Complex.I * ((s : ℝ) * α : ℝ) =
          -Complex.I * (((2 * (s : ℝ) - L) * α : ℝ) : ℂ) := by push_cast; ring
      rw [ha, hb, exp_I_add_exp_neg_I]
    have hsq : (u - ε * v) * starRingEnd ℂ (u - ε * v) =
        2 - 2 * ε * Real.cos (((2 * (s : ℝ) - L) * α : ℝ)) := by
      rw [map_sub, map_mul, hconj_ε]
      have hu1 : u * starRingEnd ℂ u = 1 := by
        dsimp only [u]; rw [hconj_u, ← Complex.exp_add]; simp
      have hv1 : v * starRingEnd ℂ v = 1 := by
        dsimp only [v]; rw [hconj_v, ← Complex.exp_add]; simp
      have h2 : ε * ε * (v * starRingEnd ℂ v) = 1 := by rw [hε_sq, hv1, mul_one]
      linear_combination hu1 + h2 + (-ε) * huv
    have hre := congrArg Complex.re (Complex.mul_conj (u - ε * v))
    rw [Complex.ofReal_re] at hre
    rw [← hre, hsq]
    have hre2 : ((2 : ℂ) * (Real.cos (((2 * (s : ℝ) - L) * α : ℝ)) : ℂ)).re =
        2 * Real.cos (((2 * (s : ℝ) - L) * α : ℝ)) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]
    rcases hε_pm with h1 | h1 <;>
      simp only [h1, mul_one, mul_neg, neg_mul, sub_neg_eq_add, Complex.one_re, Complex.neg_re,
        Complex.sub_re, Complex.add_re, Complex.re_ofNat, hre2]
  simp_rw [hterm]
  have hbij : (∑ I : SiteConfig L 2,
      (2 - 2 * ε.re * Real.cos (((2 * ((I 1 : ℕ) - (I 0 : ℕ) : ℕ) : ℝ) - L) * α))) =
      ∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) *
        (2 - 2 * ε.re * Real.cos (((2 * (s : ℝ) - L) * α))) := by
    have hsig : (∑ I : SiteConfig L 2,
        (2 - 2 * ε.re * Real.cos (((2 * ((I 1 : ℕ) - (I 0 : ℕ) : ℕ) : ℝ) - L) * α))) =
        ∑ p ∈ (Finset.Ico 1 L).sigma (fun s ↦ Finset.range (L - s)),
          (2 - 2 * ε.re * Real.cos (((2 * (p.1 : ℝ) - L) * α))) := by
      refine Finset.sum_bij
        (fun I _ ↦ (⟨(I 1 : ℕ) - (I 0 : ℕ), (I 0 : ℕ)⟩ : Σ s : ℕ, ℕ))
        (fun I _ ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_) (fun p hp ↦ ?_) (fun I _ ↦ rfl)
      · have hlt := siteConfig_two_lt I; have hI1b := (I 1).2
        simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]; omega
      · have hs : (I₁ 1 : ℕ) - (I₁ 0 : ℕ) = (I₂ 1 : ℕ) - (I₂ 0 : ℕ) := congrArg Sigma.fst h
        have hr : (I₁ 0 : ℕ) = (I₂ 0 : ℕ) := by
          have := Sigma.ext_iff.mp h
          exact eq_of_heq (by simpa [hs] using this.2)
        have hlt1 := siteConfig_two_lt I₁; have hlt2 := siteConfig_two_lt I₂
        ext k; fin_cases k
        · exact hr
        · exact (by change (I₁ 1 : ℕ) = (I₂ 1 : ℕ); omega)
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
        refine ⟨twoSiteConfig L p.2 p.1 (by omega) hp.1.1, Finset.mem_univ _, ?_⟩
        ext <;> simp [twoSiteConfig_zero, twoSiteConfig_one]
    rw [hsig, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun s _ ↦ by
      dsimp only; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hbij]
  have hsum_lin : ∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) = ((L : ℝ) ^ 2 - L) / 2 := by
    have href : ∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) = ∑ s ∈ Finset.Ico 1 L, (s : ℝ) := by
      simpa using Finset.sum_Ico_reflect (fun k ↦ (k : ℝ)) 1 (by omega : L ≤ L + 1)
    have hadd : (∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ)) +
        ∑ s ∈ Finset.Ico 1 L, (s : ℝ) = (L : ℝ) ^ 2 - L := by
      rw [← Finset.sum_add_distrib]
      have hconst : ∀ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) + (s : ℝ) = (L : ℝ) := fun s hs ↦ by
        rw [Finset.mem_Ico] at hs; exact_mod_cast Nat.sub_add_cancel (le_of_lt hs.2)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      ring
    linarith
  have hcos_sum : ∑ s ∈ Finset.Ico 1 L, Real.cos (((2 * (s : ℝ) - L) * α)) =
      Real.sin (((L : ℝ) - 1) * α) / Real.sin α := by
    have htele : 2 * Real.sin α * ∑ s ∈ Finset.Ico 1 L, Real.cos (((2 * (s : ℝ) - L) * α)) =
        2 * Real.sin (((L : ℝ) - 1) * α) := by
      rw [Finset.mul_sum]
      have hdiff : ∀ s : ℕ, 2 * Real.sin α * Real.cos (((2 * (s : ℝ) - L) * α)) =
          Real.sin (((2 * ((s + 1 : ℕ) : ℝ) - L - 1) * α)) -
            Real.sin (((2 * (s : ℝ) - L - 1) * α)) := fun s ↦ by
        rw [show (2 * ((s + 1 : ℕ) : ℝ) - L - 1) * α = (2 * (s : ℝ) - L) * α + α by
            push_cast; ring,
          show (2 * (s : ℝ) - L - 1) * α = (2 * (s : ℝ) - L) * α - α by ring,
          Real.sin_add, Real.sin_sub]; ring
      simp_rw [hdiff, Finset.sum_Ico_eq_sum_range]
      have hrng := Finset.sum_range_sub (fun k ↦ Real.sin ((2 * ((1 + k : ℕ) : ℝ) - L - 1) * α))
        (L - 1)
      have hs1 : ∑ x ∈ Finset.range (L - 1),
          (Real.sin ((2 * (((1 + x) + 1 : ℕ) : ℝ) - L - 1) * α) -
            Real.sin ((2 * ((1 + x : ℕ) : ℝ) - L - 1) * α)) =
          Real.sin (((L : ℝ) - 1) * α) - Real.sin (-(((L : ℝ) - 1) * α)) := by
        have hleft : (∑ x ∈ Finset.range (L - 1),
            (Real.sin ((2 * (((1 + x) + 1 : ℕ) : ℝ) - L - 1) * α) -
              Real.sin ((2 * ((1 + x : ℕ) : ℝ) - L - 1) * α))) =
            ∑ x ∈ Finset.range (L - 1),
              (Real.sin ((2 * ((1 + (x + 1) : ℕ) : ℝ) - L - 1) * α) -
                Real.sin ((2 * ((1 + x : ℕ) : ℝ) - L - 1) * α)) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [Nat.add_assoc]
        rw [hleft, hrng]
        congr 1
        · congr 1; rw [show 1 + (L - 1) = L by omega]; ring
        · congr 1; simp; ring
      rw [hs1, Real.sin_neg]; ring
    rw [eq_div_iff hsin]; linarith
  have hsum_cos : ∑ s ∈ Finset.Ico 1 L,
      ((L - s : ℕ) : ℝ) * Real.cos (((2 * (s : ℝ) - L) * α)) =
      (L : ℝ) / 2 * (Real.sin (((L : ℝ) - 1) * α) / Real.sin α) := by
    have href : ∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) * Real.cos (((2 * (s : ℝ) - L) * α)) =
        ∑ s ∈ Finset.Ico 1 L, (s : ℝ) * Real.cos (((2 * (s : ℝ) - L) * α)) := by
      have href0 := Finset.sum_Ico_reflect (fun k ↦ ((L - k : ℕ) : ℝ) *
        Real.cos (((2 * (k : ℝ) - L) * α))) 1 (by omega : L ≤ L + 1)
      simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel] at href0
      refine href0.symm.trans (Finset.sum_congr rfl fun k hk ↦ ?_)
      rw [Finset.mem_Ico] at hk
      rw [Nat.sub_sub_self (le_of_lt hk.2), Nat.cast_sub (le_of_lt hk.2),
        show (2 * ((L : ℝ) - k) - L) * α = -((2 * (k : ℝ) - L) * α) by ring, Real.cos_neg]
    have hadd : (∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) * Real.cos (((2 * (s : ℝ) - L) * α))) +
        ∑ s ∈ Finset.Ico 1 L, (s : ℝ) * Real.cos (((2 * (s : ℝ) - L) * α)) =
        (L : ℝ) * ∑ s ∈ Finset.Ico 1 L, Real.cos (((2 * (s : ℝ) - L) * α)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_Ico] at hs
      rw [Nat.cast_sub (le_of_lt hs.2)]; ring
    rw [hcos_sum] at hadd; linarith
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show ∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) * (2 * ε.re * Real.cos ((2 * (s : ℝ) - L) * α)) =
      2 * ε.re * ∑ s ∈ Finset.Ico 1 L, ((L - s : ℕ) : ℝ) * Real.cos ((2 * (s : ℝ) - L) * α) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [hsum_lin, hsum_cos]; ring

/-- Squared norm of the full Bethe scar state `scarState colors (twoBodyBetheWeight ...)`
(`(L - 2)! * \mathcal{N}^2`, via `normSq_scarState`). -/
theorem normSq_scarState_twoBodyBetheWeight {L N : ℕ} (hL : 2 ≤ L)
    (colors : Fin ((L - 2) + 1) ↪ Fin N) (θ α : ℝ)
    (ht : Complex.exp (2 * Complex.I * L * θ) = 1) (hsin : Real.sin α ≠ 0) :
    ‖scarState colors (twoBodyBetheWeight L (Complex.exp (Complex.I * (θ + α)) ^ L)
        (Complex.exp (Complex.I * (θ - α))) (Complex.exp (Complex.I * (θ + α))))‖ ^ 2 =
      ((L - 2).factorial : ℝ) *
        ((L : ℝ) ^ 2 - (L : ℝ) -
          (L : ℝ) * (Complex.exp (Complex.I * L * θ)).re *
            Real.sin (((L : ℝ) - 1) * α) / Real.sin α) := by
  rw [normSq_scarState, sum_normSq_twoBodyBetheWeight hL θ α ht hsin]

/-- Concrete $L = 4$ isotropic ($\Delta = 0$) non-vacuity witness at $\theta_1 = 0$,
$\theta_2 = \pi / 2$ ($E = -2$, $\|\psi\|^2 = 32$). -/
theorem concrete_twoBodyIso_L4_eigenstate :
    let colors : Fin ((4 - 2) + 1) ↪ Fin 3 := Function.Embedding.refl _
    let ψ := scarState colors (twoBodyBetheWeight 4 1 (Complex.exp (Complex.I * 0))
      (Complex.exp (Complex.I * (Real.pi / 2))))
    ψ ≠ 0 ∧ hamiltonian 4 3 0 ψ = (-2 : ℂ) • ψ ∧ ‖ψ‖ ^ 2 = 32 := by
  have hgs := hamiltonian_scarState_twoBodyIso_groundState (N := 3) (L := 4) (by norm_num)
    (Function.Embedding.refl _)
  have h2pi : 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 := by norm_num; ring
  have h2pi_c : 2 * (Real.pi : ℂ) / ((4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hi0 : Complex.I * (0 : ℂ) = 0 := mul_zero _
  rw [h2pi, h2pi_c] at hgs
  have hnorm := normSq_scarState_twoBodyBetheWeight (N := 3) (L := 4) (by norm_num)
    (Function.Embedding.refl _) (Real.pi / 4) (Real.pi / 4)
    (by rw [show 2 * Complex.I * ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I])
    (ne_of_gt (by simp [Real.sin_pi_div_four]))
  have hS : Complex.exp (Complex.I * (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ))) ^ 4 =
      1 := by
    rw [← Complex.exp_nat_mul,
      show ((4 : ℕ) : ℂ) * (Complex.I * (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ))) =
        2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
  have h0 : Complex.exp (Complex.I * (((Real.pi / 4 : ℝ) : ℂ) - ((Real.pi / 4 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * 0) := by congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * (((Real.pi / 4 : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ))) =
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have hre : (Complex.exp (Complex.I * ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ))).re = -1 := by
    rw [show Complex.I * ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_pi]
  have hsin3 : Real.sin (((4 : ℝ) - 1) * (Real.pi / 4)) = Real.sin (Real.pi / 4) := by
    rw [show ((4 : ℝ) - 1) * (Real.pi / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub]
  rw [hS, h0, h2, hre] at hnorm
  simp only [Nat.cast_ofNat, Real.cos_pi_div_two, mul_zero] at hgs hnorm
  rw [hsin3, mul_div_assoc, div_self (ne_of_gt (by simp [Real.sin_pi_div_four])), mul_one] at hnorm
  norm_num at hnorm
  refine ⟨by simpa [hi0] using hgs.1, ?_, ?_⟩
  · simpa [hi0, show (-(4 : ℂ) + 2 : ℂ) = -2 by norm_num, neg_smul] using hgs.2
  · simpa [hi0] using hnorm

/-- Concrete $L = 4$ anisotropic ($\Delta = 1$) non-vacuity witness at $\theta = \pi / 4$:
there exists a $J = 0$ logarithmic BAE root $\alpha \in (0, \pi / 2)$ yielding a nonvanishing
eigenstate of `hamiltonian 4 3 1`. -/
theorem exists_concrete_twoBodyAniso_L4_eigenstate :
    let colors : Fin ((4 - 2) + 1) ↪ Fin 3 := Function.Embedding.refl _
    ∃ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      let S₁₂ : ℂ := ((Real.cos (Real.pi / 4) : ℂ) + Complex.exp (Complex.I * α)) /
        ((Real.cos (Real.pi / 4) : ℂ) + Complex.exp (-Complex.I * α))
      let ψ := scarState colors (twoBodyBetheWeight 4 S₁₂
        (Complex.exp (Complex.I * (Real.pi / 4 - α)))
        (Complex.exp (Complex.I * (Real.pi / 4 + α))))
      ψ ≠ 0 ∧ hamiltonian 4 3 1 ψ = (-4 * Real.cos (Real.pi / 4) * Real.cos α : ℂ) • ψ := by
  let f : ℝ → ℝ := fun α ↦
    4 * (α - Real.pi / 4) - 2 * Real.arctan (Real.sin α / (Real.cos (Real.pi / 4) + Real.cos α))
  have hden : ∀ α ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      Real.cos (Real.pi / 4) + Real.cos α ≠ 0 := fun α hα ↦ by
    have h1 : 0 < Real.cos (Real.pi / 4) := by simp [Real.cos_pi_div_four]
    have h2 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    linarith
  have hf_cont : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)
      (ContinuousOn.mul continuousOn_const
        (Real.continuous_arctan.comp_continuousOn ?_))
    exact ContinuousOn.div Real.continuous_sin.continuousOn
      (continuous_const.add Real.continuous_cos).continuousOn hden
  have hf0 : f 0 < 0 := by
    simp only [f, Real.sin_zero, Real.cos_zero, zero_div, Real.arctan_zero, mul_zero, sub_zero]
    linarith [Real.pi_pos]
  have hfpi : 0 < f (Real.pi / 2) := by
    dsimp only [f]
    have harctan := Real.arctan_lt_pi_div_two
      (Real.sin (Real.pi / 2) / (Real.cos (Real.pi / 4) + Real.cos (Real.pi / 2)))
    linarith
  obtain ⟨α, hαIcc, hα0⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hf_cont ⟨le_of_lt hf0, le_of_lt hfpi⟩
  have hα_ne0 : α ≠ 0 := fun h ↦ by rw [h] at hα0; linarith [hf0]
  have hα_nepi : α ≠ Real.pi / 2 := fun h ↦ by rw [h] at hα0; linarith [hfpi]
  have hαIoo : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
    ⟨lt_of_le_of_ne hαIcc.1 hα_ne0.symm, lt_of_le_of_ne hαIcc.2 hα_nepi⟩
  have hlog : (4 : ℝ) * (α - Real.pi / 4) + 2 * Real.pi * ((0 : ℤ) : ℝ) =
      2 * Real.arctan (1 * Real.sin α / (Real.cos (Real.pi / 4) + 1 * Real.cos α)) := by
    dsimp only [f] at hα0
    simp only [Int.cast_zero, mul_zero, add_zero, one_mul]; linarith [hα0]
  have hden_r : Real.cos (Real.pi / 4) + 1 * Real.cos α ≠ 0 := by simpa using hden α hαIcc
  have hq : Complex.exp (Complex.I * ((4 : ℕ) : ℂ) * ((α : ℂ) - ((Real.pi / 4 : ℝ) : ℂ))) =
      ((Real.cos (Real.pi / 4) : ℂ) + (1 : ℝ) * Complex.exp (Complex.I * α)) /
        ((Real.cos (Real.pi / 4) : ℂ) + (1 : ℝ) * Complex.exp (-Complex.I * α)) :=
    (exp_quantization_iff_logBAE 4 1 (Real.pi / 4) α hden_r).mpr ⟨0, hlog⟩
  have hden_c : (Real.cos (Real.pi / 4) : ℂ) + (1 : ℝ) * Complex.exp (-Complex.I * α) ≠ 0 := by
    intro hz
    have hre := congrArg Complex.re hz
    rw [show -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.ofReal_one, one_mul, Complex.add_re, Complex.ofReal_re,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.zero_re] at hre
    exact hden_r (by simpa using hre)
  have ht : Complex.exp (2 * Complex.I * ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ)) = 1 := by
    rw [show 2 * Complex.I * ((4 : ℕ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) = 2 * Real.pi * Complex.I by
      push_cast; ring, Complex.exp_two_pi_mul_I]
  have heig := hamiltonian_scarState_twoBodyAniso (N := 3) (L := 4) (by norm_num) 1
    (Function.Embedding.refl _) (Real.pi / 4) α hden_c ht hq
  have hne : scarState (Function.Embedding.refl _ : Fin ((4 - 2) + 1) ↪ Fin 3)
      (twoBodyBetheWeight 4
        (((Real.cos (Real.pi / 4) : ℂ) + Complex.exp (Complex.I * α)) /
          ((Real.cos (Real.pi / 4) : ℂ) + Complex.exp (-Complex.I * α)))
        (Complex.exp (Complex.I * (Real.pi / 4 - α)))
        (Complex.exp (Complex.I * (Real.pi / 4 + α)))) ≠ 0 := by
    intro h0
    have hlin := Fintype.linearIndependent_iff.mp
      (linearIndependent_scarBasisKet
        (Function.Embedding.refl _ : Fin ((4 - 2) + 1) ↪ Fin 3))
    rw [scarState_def] at h0
    have hI := hlin _ h0 (twoSiteConfig 4 0 1 (by norm_num) one_pos)
    simp only [twoBodyBetheWeight_apply, twoSiteConfig_zero, twoSiteConfig_one, pow_zero,
      zero_add, pow_one, one_mul, mul_one] at hI
    have hS : (((Real.cos (Real.pi / 4) : ℂ) + Complex.exp (Complex.I * α)) /
        ((Real.cos (Real.pi / 4) : ℂ) + Complex.exp (-Complex.I * α))) =
        -Complex.exp (Complex.I * (4 * α)) := by
      have hq' := hq
      simp only [one_mul, Complex.ofReal_one] at hq'
      rw [← hq', show Complex.I * ((4 : ℕ) : ℂ) * ((α : ℂ) - ((Real.pi / 4 : ℝ) : ℂ)) =
        Complex.I * (4 * α) - Real.pi * Complex.I by push_cast; ring,
        Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [hS] at hI
    have h2 : Complex.exp (Complex.I * (Real.pi / 4 + α)) =
        -Complex.exp (Complex.I * (4 * α)) * Complex.exp (Complex.I * (Real.pi / 4 - α)) :=
      sub_eq_zero.mp hI
    have h2' : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) =
        -Complex.exp (Complex.I * (4 * α)) := by
      apply mul_right_cancel₀ (Complex.exp_ne_zero (Complex.I * (Real.pi / 4 - α)))
      calc Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) * Complex.exp (Complex.I * (Real.pi / 4 - α))
          = Complex.exp (Complex.I * (Real.pi / 4 + α)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = -Complex.exp (Complex.I * (4 * α)) * Complex.exp (Complex.I * (Real.pi / 4 - α)) := h2
    have h2'' : Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) = -1 := by
      apply mul_right_cancel₀ (Complex.exp_ne_zero (Complex.I * ((2 * α : ℝ) : ℂ)))
      calc Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ))
          = Complex.exp (Complex.I * (4 * α)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
        _ = -(-Complex.exp (Complex.I * (4 * α))) := by ring
        _ = -Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by rw [← h2']
        _ = -1 * Complex.exp (Complex.I * ((2 * α : ℝ) : ℂ)) := by ring
    have him := congrArg Complex.im h2''
    rw [show Complex.I * ((2 * α : ℝ) : ℂ) = ((2 * α : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im, neg_zero] at him
    have hpos : 0 < Real.sin (2 * α) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hαIoo.1]) (by linarith [hαIoo.2])
    linarith
  refine ⟨α, hαIoo, hne, ?_⟩
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_div, Complex.ofReal_ofNat] at heig
  rw [heig]; congr 1; push_cast; ring

end Papers.arxiv_2205_03425

end
