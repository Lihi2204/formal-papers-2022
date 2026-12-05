/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lian Hu, Songxiao Li, Rong Yang,
   "Generalized weighted composition operators on weighted Hardy spaces", arXiv:2204.10489,
   https://arxiv.org/abs/2204.10489. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import Papers.arxiv_2204_10489.Characterization

import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Classification

/-!
# Automorphism Classification for $J_w$-Symmetric Operators

Formalizes the biholomorphic unit-disc automorphism classification in Theorem 2 of Lian Hu,
Songxiao Li, and Rong Yang, *Generalized weighted composition operators on weighted Hardy spaces*
(`arXiv:2204.10489`), under standard Lean axioms:

1. **Möbius representation (`exists_mobius_of_isBiholomorphicOn`)**: converts the canonical
   biholomorphic automorphism predicate
   `Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)` into the form
   `φ(z) = u * (a - z) / (1 - star a * z)` via
   `TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv`.
2. **Theorem 2 (`theorem2_of_symbol_phi`, `theorem2_automorphism_classification`,
   `theorem2_nonvacuity_witness`)**: combines the Möbius representation with the symbol identity
   Eq. (1) from Theorem 1 (`theorem1_symbol_phi_mul_seriesP`) by matching first- and
   second-order derivatives at `0`, concluding that either `φ(z) = -u * z` (`a = 0`) or `u` is
   uniquely determined by `a`, `w`, and the weights `β(m), β(m+1), β(m+2)` (`a ≠ 0`), together
   with a joint non-vacuity witness on $H^2(1)$.

## Main declarations

* `Papers.arxiv_2204_10489.theorem2_of_symbol_phi`.
* `Papers.arxiv_2204_10489.theorem2_automorphism_classification`.
* `Papers.arxiv_2204_10489.theorem2_nonvacuity_witness`.

## Source correspondence

In `main.tex` (`arXiv:2204.10489`):
- Theorem 2 (lines 317–324): `theorem2_automorphism_classification`, `theorem2_of_symbol_phi`.
- Proof of Theorem 2, Eqs. (15), (16), and (17) (lines 326–362):
  `theorem2_of_symbol_phi`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_10489

open Complex Filter Metric Set Topology PaperLib
open scoped ComplexConjugate

/-! ### Möbius Representation for Biholomorphic Disc Automorphisms -/

section DiscAutomorphism

private lemma exists_mobius_of_isBiholomorphicOn {φ : ℂ → ℂ}
    (hφ : Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    ∃ a ∈ Metric.ball (0 : ℂ) 1, ∃ u : Circle,
      ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = (u : ℂ) * ((a - z) / (1 - star a * z)) := by
  obtain ⟨g, hg, hleft, hright⟩ := hφ.exists_symm
  have hφ_iff := Complex.isBiholomorphicOn_iff.mp hφ
  have hg_iff := Complex.isBiholomorphicOn_iff.mp hg
  obtain ⟨u, a, _, hmob⟩ := TauCeti.exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv
    hφ_iff.1 hg_iff.1 hφ_iff.2.1.mapsTo hg_iff.2.1.mapsTo hleft hright
  refine ⟨(a : ℂ), by simpa [mem_ball_zero_iff] using a.norm_lt_one, -u, fun z hz ↦ ?_⟩
  let zD : Complex.UnitDisc := Complex.UnitDisc.mk z (mem_ball_zero_iff.mp hz)
  have hzu := hmob zD
  rw [TauCeti.coe_unitDiscStandardAutomorphismEquiv_apply] at hzu
  have hzD : (zD : ℂ) = z := rfl
  change φ z = _ at hzu
  have hneg : ((-u : Circle) : ℂ) = -(u : ℂ) := by simp
  rw [hzu, hzD, hneg, ← Complex.star_def]
  ring

end DiscAutomorphism

/-! ### Auxiliary Derivative Helpers and Theorem 2 -/

section Theorem2

private lemma one_sub_star_mul_ne_zero {a z : ℂ}
    (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - star a * z ≠ 0 := by
  intro h0
  have h1 : ‖star a * z‖ = 1 := by
    rw [← sub_eq_zero.mp h0]
    simp
  rw [norm_mul, norm_star] at h1
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  nlinarith [norm_nonneg a, norm_nonneg z]

private lemma deriv_mobius_zero {φ : ℂ → ℂ} {a : ℂ} (u : Circle)
    (hφ : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = (u : ℂ) * ((a - z) / (1 - star a * z))) :
    deriv φ 0 = (u : ℂ) * (a * star a - 1) := by
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hev : φ =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ (u : ℂ) * ((a - z) / (1 - star a * z)) :=
    Filter.eventuallyEq_of_mem hnhds hφ
  have hnum : HasDerivAt (fun z : ℂ ↦ a - z) (-1) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_sub a
  have hden : HasDerivAt (fun z : ℂ ↦ 1 - star a * z) (-star a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (star a)).const_sub (1 : ℂ)
  have hdiv : HasDerivAt (fun z : ℂ ↦ (a - z) / (1 - star a * z))
      (((-1) * (1 - star a * 0) - (a - 0) * (-star a)) / (1 - star a * 0) ^ 2) 0 :=
    hnum.div hden (by simp)
  have hmul : HasDerivAt (fun z : ℂ ↦ (u : ℂ) * ((a - z) / (1 - star a * z)))
      ((u : ℂ) * (((-1) * (1 - star a * 0) - (a - 0) * (-star a)) / (1 - star a * 0) ^ 2)) 0 :=
    hdiv.const_mul (u : ℂ)
  rw [hev.deriv_eq, hmul.deriv]
  ring

private lemma deriv2_add_on_ball {F G : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1))
    (hG : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1)) :
    deriv (deriv (fun z : ℂ ↦ F z + G z)) 0 = deriv (deriv F) 0 + deriv (deriv G) 0 := by
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hev : deriv (fun z : ℂ ↦ F z + G z) =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ deriv F z + deriv G z :=
    Filter.eventuallyEq_of_mem hnhds fun z hz ↦
      deriv_add (hF.differentiableAt (isOpen_ball.mem_nhds hz))
        (hG.differentiableAt (isOpen_ball.mem_nhds hz))
  have hdF : DifferentiableAt ℂ (deriv F) 0 :=
    ((hF.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).deriv).differentiableAt
  have hdG : DifferentiableAt ℂ (deriv G) 0 :=
    ((hG.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).deriv).differentiableAt
  rw [hev.deriv_eq]
  exact (hdF.hasDerivAt.fun_add hdG.hasDerivAt).deriv

private lemma deriv_affine_mul_on_ball (c₀ c₁ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun w : ℂ ↦ (c₀ + c₁ * w) * f w) z = c₁ * f z + (c₀ + c₁ * z) * deriv f z := by
  have ha : HasDerivAt (fun w : ℂ ↦ c₀ + c₁ * w) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
  have hfz : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  exact (ha.fun_mul hfz).deriv

private lemma deriv2_affine_mul_zero (c₀ c₁ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    deriv (deriv (fun w : ℂ ↦ (c₀ + c₁ * w) * f w)) 0 =
      c₀ * deriv (deriv f) 0 + 2 * c₁ * deriv f 0 := by
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hev : deriv (fun w : ℂ ↦ (c₀ + c₁ * w) * f w) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ c₁ * f z + (c₀ + c₁ * z) * deriv f z :=
    Filter.eventuallyEq_of_mem hnhds fun z hz ↦ deriv_affine_mul_on_ball c₀ c₁ hf hz
  have hfan : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  have hf0 : DifferentiableAt ℂ f 0 :=
    (hfan 0 (mem_ball_self zero_lt_one)).differentiableAt
  have hdf0 : DifferentiableAt ℂ (deriv f) 0 :=
    ((hfan 0 (mem_ball_self zero_lt_one)).deriv).differentiableAt
  have h1 : HasDerivAt (fun z : ℂ ↦ c₁ * f z) (c₁ * deriv f 0) 0 :=
    hf0.hasDerivAt.const_mul c₁
  have h2a : HasDerivAt (fun z : ℂ ↦ c₀ + c₁ * z) c₁ 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul c₁).const_add c₀
  have h2 : HasDerivAt (fun z : ℂ ↦ (c₀ + c₁ * z) * deriv f z)
      (c₁ * deriv f 0 + (c₀ + c₁ * 0) * deriv (deriv f) 0) 0 :=
    h2a.fun_mul hdf0.hasDerivAt
  rw [hev.deriv_eq, (h1.fun_add h2).deriv]
  ring

private lemma deriv_quad_mul_on_ball (c₀ c₁ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (fun w : ℂ ↦ (c₀ * w + c₁ * w ^ 2) * f w) z =
      (c₀ + 2 * c₁ * z) * f z + (c₀ * z + c₁ * z ^ 2) * deriv f z := by
  have hq : HasDerivAt (fun w : ℂ ↦ c₀ * w + c₁ * w ^ 2) (c₀ + 2 * c₁ * z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ c₀ * w) c₀ z := by
      simpa using (hasDerivAt_id z).const_mul c₀
    have h2 : HasDerivAt (fun w : ℂ ↦ c₁ * w ^ 2) (c₁ * (2 * z ^ 1)) z :=
      (hasDerivAt_pow 2 z).const_mul c₁
    convert h1.fun_add h2 using 1
    ring
  have hfz : HasDerivAt f (deriv f z) z :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  exact (hq.fun_mul hfz).deriv

private lemma deriv2_quad_mul_zero (c₀ c₁ : ℂ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    deriv (deriv (fun w : ℂ ↦ (c₀ * w + c₁ * w ^ 2) * f w)) 0 =
      2 * c₀ * deriv f 0 + 2 * c₁ * f 0 := by
  have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
    isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
  have hev : deriv (fun w : ℂ ↦ (c₀ * w + c₁ * w ^ 2) * f w) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ (c₀ + 2 * c₁ * z) * f z + (c₀ * z + c₁ * z ^ 2) * deriv f z :=
    Filter.eventuallyEq_of_mem hnhds fun z hz ↦ deriv_quad_mul_on_ball c₀ c₁ hf hz
  have hfan : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) 1) := hf.analyticOnNhd isOpen_ball
  have hf0 : DifferentiableAt ℂ f 0 :=
    (hfan 0 (mem_ball_self zero_lt_one)).differentiableAt
  have hdf0 : DifferentiableAt ℂ (deriv f) 0 :=
    ((hfan 0 (mem_ball_self zero_lt_one)).deriv).differentiableAt
  have h1a : HasDerivAt (fun z : ℂ ↦ c₀ + 2 * c₁ * z) (2 * c₁) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (2 * c₁)).const_add c₀
  have h1 : HasDerivAt (fun z : ℂ ↦ (c₀ + 2 * c₁ * z) * f z)
      (2 * c₁ * f 0 + (c₀ + 2 * c₁ * 0) * deriv f 0) 0 :=
    h1a.fun_mul hf0.hasDerivAt
  have h2a : HasDerivAt (fun z : ℂ ↦ c₀ * z + c₁ * z ^ 2) c₀ 0 := by
    have ha : HasDerivAt (fun z : ℂ ↦ c₀ * z) c₀ 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul c₀
    have hb : HasDerivAt (fun z : ℂ ↦ c₁ * z ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℂ)).const_mul c₁
    simpa using ha.fun_add hb
  have h2 : HasDerivAt (fun z : ℂ ↦ (c₀ * z + c₁ * z ^ 2) * deriv f z)
      (c₀ * deriv f 0 + (c₀ * 0 + c₁ * 0 ^ 2) * deriv (deriv f) 0) 0 :=
    h2a.fun_mul hdf0.hasDerivAt
  rw [hev.deriv_eq, (h1.fun_add h2).deriv]
  ring

/-- **Theorem 2 (symbol-equation step)**: if `φ` is a biholomorphic automorphism of
`Metric.ball (0 : ℂ) 1` satisfying the symbol relation Eq. (1) for a $J_w$-symmetric
generalized weighted composition operator $D_{m,\psi,\varphi}$ on $H^2(\beta)$, then either:
- (i) `φ(z) = -u * z` for some `u : Circle`, or
- (ii) `φ(z) = C * ((a - z) / (1 - star a * z))` for some nonzero `a ∈ Metric.ball (0 : ℂ) 1`
  with the explicit unimodular constant `C` determined by `a`, `w`, and `β`. -/
theorem theorem2_of_symbol_phi (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) (w : Circle)
    {φ : ℂ → ℂ}
    (hφ : Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hsym : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      seriesP β m (w : ℂ) (φ 0) z * φ z =
        φ 0 * seriesP β m (w : ℂ) (φ 0) z +
          (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
            seriesQ β m (w : ℂ) (φ 0) z) :
    (∃ u : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = -((u : ℂ) * z)) ∨
      (∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        φ z = ((star a * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)) /
          (a * star (w : ℂ) *
            (((m + 2 : ℂ) * ((β (m + 1) ^ 2 : ℝ) : ℂ) ^ 2) -
              ((m + 1 : ℂ) * ((β m ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ))))) *
          ((a - z) / (1 - star a * z))) := by
  obtain ⟨a, ha, u, hmob⟩ := exists_mobius_of_isBiholomorphicOn hφ
  by_cases ha0 : a = 0
  · subst ha0
    refine Or.inl ⟨u, fun z hz ↦ ?_⟩
    rw [hmob z hz]
    simp
  · refine Or.inr ⟨a, ha, ha0, fun z hz ↦ ?_⟩
    have hw_norm : ‖(w : ℂ)‖ ≤ 1 := (Circle.norm_coe w).le
    have hw_ne : (w : ℂ) ≠ 0 := by
      intro h0
      have h1 := Circle.norm_coe w
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hw_star_ne : star (w : ℂ) ≠ 0 := star_ne_zero.mpr hw_ne
    have hu_ne : (u : ℂ) ≠ 0 := by
      intro h0
      have h1 := Circle.norm_coe u
      rw [h0, norm_zero] at h1
      norm_num at h1
    have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
    have hβm1_ne : ((β (m + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 1))
    have hβm2_ne : ((β (m + 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 2))
    have hm1_ne : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    have hm1fact_ne : ((m + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have ha₀_mem : φ 0 ∈ Metric.ball (0 : ℂ) 1 :=
      (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo (mem_ball_self zero_lt_one)
    have ha₀_eq : φ 0 = (u : ℂ) * a := by
      simpa using hmob 0 (mem_ball_self zero_lt_one)
    have ha₁_eq : deriv φ 0 = (u : ℂ) * (a * star a - 1) :=
      deriv_mobius_zero u hmob
    -- Clear denominators on `Metric.ball (0 : ℂ) 1` to obtain Eq. (15).
    set K : ℂ := (m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)
    have hK_ne : K ≠ 0 := mul_ne_zero (mul_ne_zero hm1_ne (pow_ne_zero _ hw_star_ne)) hβm_ne
    set P₀ := seriesP β m (w : ℂ) (φ 0)
    set P₁ := seriesP β (m + 1) (w : ℂ) (φ 0)
    have hequ14 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        (K * ((u : ℂ) * a) + (-K * (u : ℂ)) * ζ) * P₀ ζ =
          (K * φ 0 + (-K * φ 0 * star a) * ζ) * P₀ ζ +
            ((((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1)) * ζ +
              (-(((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1) * star a)) *
                ζ ^ 2) * P₁ ζ := by
      intro ζ hζ
      have hden : 1 - star a * ζ ≠ 0 := one_sub_star_mul_ne_zero ha hζ
      have hsymζ := hsym ζ hζ
      have hφζ : (1 - star a * ζ) * φ ζ = (u : ℂ) * a - (u : ℂ) * ζ := by
        rw [hmob ζ hζ]
        field_simp [hden]
      have hmul := congrArg (fun x : ℂ ↦ K * (1 - star a * ζ) * x) hsymζ
      have hqζ : seriesQ β m (w : ℂ) (φ 0) ζ = (star (w : ℂ)) ^ (m + 1) * ζ * P₁ ζ :=
        seriesQ_eq_mul_seriesP β m (w : ℂ) (φ 0) ζ
      rw [hqζ] at hmul
      calc
        (K * ((u : ℂ) * a) + (-K * (u : ℂ)) * ζ) * P₀ ζ =
            K * (1 - star a * ζ) * (P₀ ζ * φ ζ) := by
          calc
            (K * ((u : ℂ) * a) + (-K * (u : ℂ)) * ζ) * P₀ ζ =
                K * ((u : ℂ) * a - (u : ℂ) * ζ) * P₀ ζ := by ring
            _ = K * ((1 - star a * ζ) * φ ζ) * P₀ ζ := by rw [← hφζ]
            _ = K * (1 - star a * ζ) * (P₀ ζ * φ ζ) := by ring
        _ = K * (1 - star a * ζ) *
              (φ 0 * P₀ ζ + (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 / K) *
                ((star (w : ℂ)) ^ (m + 1) * ζ * P₁ ζ)) := hmul
        _ = (K * φ 0 + (-K * φ 0 * star a) * ζ) * P₀ ζ +
              ((((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1)) * ζ +
                (-(((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1) * star a)) *
                  ζ ^ 2) * P₁ ζ := by
          field_simp [hK_ne]
          ring
    -- Match second derivatives at `0` (Eq. (17)).
    have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)
    have hdiffP₀ : DifferentiableOn ℂ P₀ (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_seriesP (β := β) m hw_norm ha₀_mem
    have hdiffP₁ : DifferentiableOn ℂ P₁ (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_seriesP (β := β) (m + 1) hw_norm ha₀_mem
    have hev_deriv : deriv (fun ζ : ℂ ↦ (K * ((u : ℂ) * a) + (-K * (u : ℂ)) * ζ) * P₀ ζ) =ᶠ[𝓝 0]
        deriv (fun ζ : ℂ ↦ (K * φ 0 + (-K * φ 0 * star a) * ζ) * P₀ ζ +
          ((((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1)) * ζ +
            (-(((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1) * star a)) *
              ζ ^ 2) * P₁ ζ) :=
      (Filter.eventuallyEq_of_mem hnhds hequ14).deriv
    have hderiv2_eq := hev_deriv.deriv.self_of_nhds
    have hdiff_rhs1 : DifferentiableOn ℂ
        (fun ζ : ℂ ↦ (K * φ 0 + (-K * φ 0 * star a) * ζ) * P₀ ζ) (Metric.ball (0 : ℂ) 1) :=
      ((differentiableOn_const _).add ((differentiableOn_const _).mul differentiableOn_id)).mul
        hdiffP₀
    have hdiff_rhs2 : DifferentiableOn ℂ
        (fun ζ : ℂ ↦
          ((((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1)) * ζ +
            (-(((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1) * star a)) *
              ζ ^ 2) * P₁ ζ)
        (Metric.ball (0 : ℂ) 1) :=
      (((differentiableOn_const _).mul differentiableOn_id).add
        ((differentiableOn_const _).mul (differentiableOn_id.pow 2))).mul hdiffP₁
    rw [deriv2_add_on_ball hdiff_rhs1 hdiff_rhs2, deriv2_affine_mul_zero _ _ hdiffP₀,
      deriv2_affine_mul_zero _ _ hdiffP₀, deriv2_quad_mul_zero _ _ hdiffP₁] at hderiv2_eq
    -- Evaluate `P₀`, `P₁` derivatives at `0`.
    have hP₀_deriv : deriv P₀ 0 =
        ((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ) * φ 0) := by
      have h := iteratedDeriv_seriesP_zero (β := β) m 1 hw_norm ha₀_mem
      rw [iteratedDeriv_one] at h
      simpa using h
    have hP₁_zero : P₁ 0 = ((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) :=
      seriesP_zero β (m + 1) (w : ℂ) (φ 0)
    have hP₁_deriv : deriv P₁ 0 =
        ((m + 2).factorial : ℂ) / ((β (m + 2) ^ 2 : ℝ) : ℂ) * (star (w : ℂ) * φ 0) := by
      have h := iteratedDeriv_seriesP_zero (β := β) (m + 1) 1 hw_norm ha₀_mem
      rw [iteratedDeriv_one] at h
      simpa [Nat.add_assoc] using h
    -- Cancel `deriv φ 0 ≠ 0` and solve for `(u : ℂ)`.
    have ha_star_sub_ne : a * star a - 1 ≠ 0 := by
      intro h0
      have h1 : ‖a * star a‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
      rw [norm_mul, norm_star] at h1
      have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
      nlinarith [norm_nonneg a]
    have ha₁_ne : deriv φ 0 ≠ 0 := by
      rw [ha₁_eq]
      exact mul_ne_zero hu_ne ha_star_sub_ne
    have hfact_rel : ((m + 2).factorial : ℂ) = (m + 2 : ℂ) * ((m + 1).factorial : ℂ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hlin : (u : ℂ) * (a * star (w : ℂ) *
        (((m + 2 : ℂ) * ((β (m + 1) ^ 2 : ℝ) : ℂ) ^ 2) -
          ((m + 1 : ℂ) * ((β m ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)))) =
        star a * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ) := by
      have hscaled : 4 * (star (w : ℂ)) ^ (m + 1) * deriv φ 0 * ((m + 1).factorial : ℂ) *
          ((u : ℂ) * (a * star (w : ℂ) *
            (((m + 2 : ℂ) * ((β (m + 1) ^ 2 : ℝ) : ℂ) ^ 2) -
              ((m + 1 : ℂ) * ((β m ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)))) -
            star a * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)) = 0 := by
        have hstep : 2 * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ) *
            (2 * (-K * (u : ℂ)) * deriv P₀ 0 -
              (2 * (-K * φ 0 * star a) * deriv P₀ 0 +
                (2 * (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1)) *
                    deriv P₁ 0 +
                  2 * (-(((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * (star (w : ℂ)) ^ (m + 1) *
                    star a)) * P₁ 0))) = 0 := by
          rw [ha₀_eq] at hderiv2_eq ⊢
          linear_combination 2 * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ) *
            hderiv2_eq
        rw [hP₀_deriv, hP₁_zero, hP₁_deriv, ha₀_eq, ha₁_eq, hfact_rel] at hstep
        dsimp only [K] at hstep
        field_simp [hβm1_ne, hβm2_ne] at hstep
        rw [ha₁_eq]
        linear_combination -hstep
      rcases mul_eq_zero.mp hscaled with hpre | hzero
      · exfalso
        exact mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hw_star_ne)) ha₁_ne)
          hm1fact_ne hpre
      · exact sub_eq_zero.mp hzero
    have hden_ne : a * star (w : ℂ) *
        (((m + 2 : ℂ) * ((β (m + 1) ^ 2 : ℝ) : ℂ) ^ 2) -
          ((m + 1 : ℂ) * ((β m ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ))) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hlin
      have hrhs_ne : star a * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (star_ne_zero.mpr ha0) hβm1_ne) hβm2_ne
      exact hrhs_ne hlin.symm
    have hu_formula : (u : ℂ) =
        (star a * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)) /
          (a * star (w : ℂ) *
            (((m + 2 : ℂ) * ((β (m + 1) ^ 2 : ℝ) : ℂ) ^ 2) -
              ((m + 1 : ℂ) * ((β m ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)))) :=
      eq_div_of_mul_eq hden_ne hlin
    rw [hmob z hz, hu_formula]

/-- **Theorem 2 (Automorphism classification)**: if `φ` is a biholomorphic automorphism of
`Metric.ball (0 : ℂ) 1` and `ψ` is holomorphic and not identically zero on `Metric.ball (0 : ℂ) 1`
such that $D_{m,\psi,\varphi}$ is bounded and $J_w$-symmetric on $H^2(\beta)$, then either
`φ(z) = -u * z` for some `u : Circle`, or `φ(z) = C * ((a - z) / (1 - star a * z))` for some
nonzero `a ∈ Metric.ball (0 : ℂ) 1` with the explicit unimodular constant `C` determined by `a`,
`w`, and `β(m), β(m+1), β(m+2)`. -/
theorem theorem2_automorphism_classification (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (w : Circle) {φ ψ : ℂ → ℂ}
    (hφ : Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsym : (genWeightedCompOp β m ψ φ
      (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo hb).IsCSymmetric (genSchwarzConj β w)) :
    (∃ u : Circle, ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = -((u : ℂ) * z)) ∨
      (∃ a ∈ Metric.ball (0 : ℂ) 1, a ≠ 0 ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1,
        φ z = ((star a * ((β (m + 1) ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ)) /
          (a * star (w : ℂ) *
            (((m + 2 : ℂ) * ((β (m + 1) ^ 2 : ℝ) : ℂ) ^ 2) -
              ((m + 1 : ℂ) * ((β m ^ 2 : ℝ) : ℂ) * ((β (m + 2) ^ 2 : ℝ) : ℂ))))) *
          ((a - z) / (1 - star a * z))) :=
  theorem2_of_symbol_phi β m w hφ
    (theorem1_symbol_phi_mul_seriesP β w m
      ⟨(isBiholomorphicOn_iff.mp hφ).1, (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo⟩
      hψ hne hb hsym)

/-- Non-vacuity witness on $H^2(1)$: the negation automorphism `φ(z) = -z`, constant weight
`ψ(z) = 1`, `m = 0`, and `w = 1` jointly inhabit all hypotheses of
`theorem2_automorphism_classification`. -/
theorem theorem2_nonvacuity_witness :
    let β : ℕ → ℝ := fun _ ↦ (1 : ℝ)
    let m : ℕ := 0
    let w : Circle := 1
    let φ : ℂ → ℂ := fun z ↦ -z
    let ψ : ℂ → ℂ := fun _ ↦ 1
    ∃ (hφ : Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
      (hb : @IsBoundedGenWeightedComp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ),
      IsPaperWeight β ∧
        IsDiscWeight (fun n ↦ β n ^ 2) ∧
        DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        (∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0) ∧
        @ContinuousLinearMap.IsCSymmetric (WeightedHardySpace (fun n ↦ β n ^ 2))
          (@WeightedHardySpace.instNormedAddCommGroup _ isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instInnerProductSpace _ isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instCompleteSpace _ isPaperWeight_const_one.isDiscWeight_sq)
          (@genSchwarzConj β isPaperWeight_const_one.isDiscWeight_sq w)
          (@genWeightedCompOp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ
            (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo hb) := by
  intro β m w φ ψ
  have : IsDiscWeight (fun n ↦ β n ^ 2) := isPaperWeight_const_one.isDiscWeight_sq
  have hφ : Complex.IsBiholomorphicOn φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) :=
    Complex.IsBiholomorphicOn.of_inv differentiableOn_id.neg differentiableOn_id.neg
      (fun z hz ↦ by simpa [φ] using hz) (fun z hz ↦ by simpa [φ] using hz)
      (fun z _ ↦ neg_neg z) (fun z _ ↦ neg_neg z)
  have hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := differentiableOn_const 1
  have hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0 :=
    ⟨0, mem_ball_self zero_lt_one, one_ne_zero⟩
  have hb : @IsBoundedGenWeightedComp β isPaperWeight_const_one.isDiscWeight_sq m ψ φ := by
    rw [isBoundedGenWeightedComp_iff]
    intro f
    have ha : Summable (fun n : ℕ ↦ ‖(-1 : ℂ) ^ n * f.coeff n‖ ^ 2 * β n ^ 2) :=
      f.summable_norm_sq_mul.congr fun n ↦ by simp
    refine ⟨WeightedHardySpace.ofCoeff (fun n ↦ (-1 : ℂ) ^ n * f.coeff n) ha, fun z hz ↦ ?_⟩
    have hneg : φ z ∈ Metric.ball (0 : ℂ) 1 := by simpa [φ] using hz
    change WeightedHardySpace.ofCoeff (fun n ↦ (-1 : ℂ) ^ n * f.coeff n) ha z =
      ψ z * iteratedDeriv 0 (DFunLike.coe f) (φ z)
    rw [WeightedHardySpace.ofCoeff_apply_of_mem _ ha hz, iteratedDeriv_zero, f.apply_of_mem hneg]
    dsimp only [ψ, φ]
    rw [one_mul]
    refine tsum_congr fun n ↦ ?_
    rw [neg_eq_neg_one_mul, mul_pow]
    ring
  have hsym : (genWeightedCompOp β m ψ φ
      (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo hb).IsCSymmetric (genSchwarzConj β w) := by
    refine theorem1_converse_of_eq_zero β w m (a₀ := 0) (a₁ := -1) (a₂ := 1)
      (mem_ball_self zero_lt_one) (Or.inl rfl)
      ⟨(isBiholomorphicOn_iff.mp hφ).1, (isBiholomorphicOn_iff.mp hφ).2.1.mapsTo⟩ ?_ ?_ hb
    · intro z _
      simp [φ, seriesP_a0_zero, seriesQ_a0_zero, β, m, w]
    · intro z hz
      dsimp only [m, w, ψ]
      rw [WeightedHardySpace.derivReproducingKernel_zero,
        WeightedHardySpace.reproducingKernel_apply_of_mem _ _ hz]
      have htsum : (∑' n : ℕ,
          (starRingEnd ℂ (((1 : Circle) : ℂ) * star (0 : ℂ)) * z) ^ n /
            ((β n ^ 2 : ℝ) : ℂ)) = 1 := by
        refine (tsum_eq_single 0 fun n hn ↦ ?_).trans ?_
        · simp [zero_pow hn]
        · simp [β]
      rw [htsum]
      simp [β]
  exact ⟨hφ, hb, isPaperWeight_const_one, this, hψ, hne, hsym⟩

end Theorem2

end Papers.arxiv_2204_10489
