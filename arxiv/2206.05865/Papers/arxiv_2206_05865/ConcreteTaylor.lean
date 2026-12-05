module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Randles, Laurent Saloff-Coste,
   "On-diagonal asymptotics for heat kernels of a class of inhomogeneous partial differential
   operators", arXiv:2206.05865, https://arxiv.org/abs/2206.05865, DOI:
   https://doi.org/10.1016/j.jde.2023.03.011. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05865.ConcreteSymbols
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Degree-8 Taylor Expansions and Little-o Decay for `φ` (`arxiv-2206.05865`)

Formalization of degree-8 Taylor/Big-O approximation lemmas for trigonometric symbols and
logarithms, together with the little-o remainder decay for the introductory example `φ`
(Example 5.5) from Randles–Saloff-Coste (`arXiv:2206.05865`), *On-diagonal asymptotics for heat
kernels of a class of inhomogeneous partial differential operators*, proved under standard Lean
axioms.

## Main declarations

- `isBigO_norm_pow_of_le`, `isBigO_monom`, `isBigO_monom_mul_cont`: Big-O bounds for 2D monomials
  and continuous multiples near the origin.
- `psiQ8`, `psiQ6`, `sharedQ4` (with `_def` and `_apply` lemmas), `isBigO_psiQ_sub_psiQ8`,
  `isBigO_log_one_sub_div100`: reusable degree-8 polynomial approximations for the shared
  trigonometric part of `φ̂` and `ψ̂` and for `log(1 - Q / 100)`.
- `introPhiRem`, `introPhi_gamma_isLittleO`: the remainder `log(φ̂(ξ)) + P(ξ)/100` and proof that
  it is `o(P(ξ)/100)` as `ξ → 0`.

## Source correspondence

- `InHomOnDiagEst_ArXiv.tex`: Example 5.5 (L1545–1559) and shared Taylor expansion for Example 5.6.

## Formalization Notes

- In Example 5.5 (L1549), `R(ξ)` prints `ζ⁴ζ⁴` for `η⁴ζ⁴` and inverted signs on the `η⁴ζ⁴` and
  `η⁸` coefficients; all six degree `≤ 8` monomials remain `o(P)`.
-/

namespace Papers.arxiv_2206_05865

open Filter Topology

public section

/-! ### 1. Taylor and Big-O Helpers for Degree `≤ 8` Expansions -/

section TaylorHelpers

private abbrev E2 := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)

private lemma nonneg_of_hasDerivAt_Ici {f f' : ℝ → ℝ}
    (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x) (hf' : ∀ x ≥ 0, 0 ≤ f' x)
    (h0 : 0 ≤ f 0) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
  exact h0.trans (hmono Set.self_mem_Ici hx hx)

private lemma nonneg_of_hasDerivAt_Icc {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ f' x)
    (h0 : 0 ≤ f 0) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hf y (interior_subset hy)).deriv]; exact hf' y (interior_subset hy))
  exact h0.trans (hmono ⟨le_rfl, by norm_num⟩ hx hx.1)

private lemma sin_cos_taylor_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (0 ≤ Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) ∧
     Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) ≤ x ^ 9 / 362880) ∧
    (0 ≤ (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x ∧
     (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) - Real.cos x ≤
       x ^ 10 / 3628800) := by
  have h1 : ∀ y ≥ 0, 0 ≤ y - Real.sin y := fun y hy =>
    nonneg_of_hasDerivAt_Ici (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
      (fun t _ => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
      (fun t _ => by linarith [Real.cos_le_one t]) (by norm_num) hy
  have h2 : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2) := fun y hy =>
    nonneg_of_hasDerivAt_Ici (f := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (f' := fun t => t - Real.sin t)
      (fun t _ =>
        ((Real.hasDerivAt_cos t).sub
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
          (by ring))
      h1 (by norm_num) hy
  have h3 : ∀ y ≥ 0, 0 ≤ Real.sin y - (y - y ^ 3 / 6) := fun y hy =>
    nonneg_of_hasDerivAt_Ici (f := fun t => Real.sin t - (t - t ^ 3 / 6))
      (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (fun t _ =>
        ((Real.hasDerivAt_sin t).sub
          ((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring))
      h2 (by norm_num) hy
  have h4 : ∀ y ≥ 0, 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y := fun y hy =>
    nonneg_of_hasDerivAt_Ici (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
      (fun t _ =>
        ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring))
      h3 (by norm_num) hy
  have h5 : ∀ y ≥ 0, 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) - Real.sin y := fun y hy =>
    nonneg_of_hasDerivAt_Ici (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t _ =>
        ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring))
      h4 (by norm_num) hy
  have h6 : ∀ y ≥ 0, 0 ≤ Real.cos y - (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720) := fun y hy =>
    nonneg_of_hasDerivAt_Ici
      (f := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (fun t _ =>
        ((Real.hasDerivAt_cos t).sub
          ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub
            ((hasDerivAt_pow 6 t).div_const 720))).congr_deriv (by ring))
      h5 (by norm_num) hy
  have h7 : ∀ y ≥ 0, 0 ≤ Real.sin y - (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040) := fun y hy =>
    nonneg_of_hasDerivAt_Ici
      (f := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (f' := fun t => Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720))
      (fun t _ =>
        ((Real.hasDerivAt_sin t).sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub
            ((hasDerivAt_pow 7 t).div_const 5040))).congr_deriv (by ring))
      h6 (by norm_num) hy
  have h8 : ∀ y ≥ 0, 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320) -
      Real.cos y := fun y hy =>
    nonneg_of_hasDerivAt_Ici
      (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040))
      (fun t _ =>
        ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
          ((hasDerivAt_pow 8 t).div_const 40320)).sub (Real.hasDerivAt_cos t)).congr_deriv
          (by ring))
      h7 (by norm_num) hy
  have h9 : ∀ y ≥ 0, 0 ≤ (y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880) -
      Real.sin y := fun y hy =>
    nonneg_of_hasDerivAt_Ici
      (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
      (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320) - Real.cos t)
      (fun t _ =>
        ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
          ((hasDerivAt_pow 9 t).div_const 362880)).sub (Real.hasDerivAt_sin t)).congr_deriv
          (by ring))
      h8 (by norm_num) hy
  have h10 : ∀ y ≥ 0, 0 ≤ Real.cos y -
      (1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800) := fun y hy =>
    nonneg_of_hasDerivAt_Ici
      (f := fun t => Real.cos t -
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800))
      (f' := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880) - Real.sin t)
      (fun t _ =>
        ((Real.hasDerivAt_cos t).sub
          ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
            ((hasDerivAt_pow 8 t).div_const 40320)).sub
            ((hasDerivAt_pow 10 t).div_const 3628800))).congr_deriv (by ring))
      h9 (by norm_num) hy
  refine ⟨⟨h7 x hx, by linarith [h9 x hx]⟩, ⟨h8 x hx, by linarith [h10 x hx]⟩⟩

private lemma abs_sin_sub_poly7 (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040)| ≤ |x| ^ 9 := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨⟨hlo, hhi⟩, _⟩ := sin_cos_taylor_nonneg hx
    rw [abs_of_nonneg hlo, abs_of_nonneg hx]
    have : 0 ≤ x ^ 9 := by positivity
    linarith
  · have hnx : 0 ≤ -x := neg_nonneg.mpr hx
    obtain ⟨⟨hlo, hhi⟩, _⟩ := sin_cos_taylor_nonneg hnx
    have heq : Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040) =
        -(Real.sin (-x) - ((-x) - (-x) ^ 3 / 6 + (-x) ^ 5 / 120 - (-x) ^ 7 / 5040)) := by
      rw [Real.sin_neg]; ring
    rw [heq, abs_neg, abs_of_nonneg hlo, abs_of_nonpos hx]
    have : 0 ≤ (-x) ^ 9 := by positivity
    linarith

private lemma abs_four_sin_sq_half_sub_poly8 (x : ℝ) :
    |4 * Real.sin (x / 2) ^ 2 - (x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 - x ^ 8 / 20160)| ≤
      2 * |x| ^ 10 := by
  rw [four_sin_sq_half]
  have hcos : |1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x| ≤
      |x| ^ 10 := by
    rcases le_total 0 x with hx | hx
    · obtain ⟨_, hlo, hhi⟩ := sin_cos_taylor_nonneg hx
      rw [abs_of_nonneg hlo, abs_of_nonneg hx]
      have : 0 ≤ x ^ 10 := by positivity
      linarith
    · obtain ⟨_, hlo, hhi⟩ := sin_cos_taylor_nonneg (neg_nonneg.mpr hx)
      have heq : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x =
          1 - (-x) ^ 2 / 2 + (-x) ^ 4 / 24 - (-x) ^ 6 / 720 + (-x) ^ 8 / 40320 -
            Real.cos (-x) := by
        rw [Real.cos_neg]; ring
      rw [heq, abs_of_nonneg hlo, abs_of_nonpos hx]
      have : 0 ≤ (-x) ^ 10 := by positivity
      linarith
  have heq : 2 * (1 - Real.cos x) - (x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 - x ^ 8 / 20160) =
      2 * (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x) := by ring
  rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
  linarith

private lemma abs_log_one_sub_taylor {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 - y) + y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4| ≤ 2 * |y| ^ 5 := by
  have hderiv_pos : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u => Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4)
        (-(t ^ 4 / (1 - t))) t := fun t ht => by
    have hne : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog : HasDerivAt (fun u => Real.log (1 - u)) (-1 / (1 - t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).log hne
      simpa using this
    exact ((((hlog.add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 3 t).div_const 3)).add ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv
      (by field_simp [hne]; ring)
  have hderiv_neg : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt (fun u => Real.log (1 + u) - u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4)
        (t ^ 4 / (1 + t)) t := fun t ht => by
    have hne : 1 + t ≠ 0 := by linarith [ht.1]
    have hlog : HasDerivAt (fun u => Real.log (1 + u)) (1 / (1 + t)) t := by
      have := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).log hne
      simpa using this
    exact ((((hlog.sub (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).sub
      ((hasDerivAt_pow 3 t).div_const 3)).add ((hasDerivAt_pow 4 t).div_const 4)).congr_deriv
      (by field_simp [hne]; ring)
  rcases le_total 0 y with hy0 | hy0
  · have hymem : y ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hy0, (abs_le.mp hy).2⟩
    have hle0 : 0 ≤ -(Real.log (1 - y) + y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4) :=
      nonneg_of_hasDerivAt_Icc
        (f := fun u => -(Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4))
        (fun t ht => (hderiv_pos t ht).neg)
        (fun t ht => by
          have : 0 < 1 - t := by linarith [ht.2]
          rw [neg_neg]; positivity) (by norm_num) hymem
    have hge : 0 ≤ Real.log (1 - y) + y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + 2 * y ^ 5 :=
      nonneg_of_hasDerivAt_Icc
        (f := fun u => Real.log (1 - u) + u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 4 + 2 * u ^ 5)
        (fun t ht => (hderiv_pos t ht).add ((hasDerivAt_pow 5 t).const_mul 2))
        (fun t ht => by
          have h1 : 1 / 2 ≤ 1 - t := by linarith [ht.2]
          have h2 : t ^ 4 / (1 - t) ≤ 2 * t ^ 4 := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith [pow_nonneg ht.1 4]
          have h3 : 0 ≤ t ^ 4 := pow_nonneg ht.1 4
          linarith) (by norm_num) hymem
    rw [abs_of_nonpos (by linarith), abs_of_nonneg hy0]; linarith
  · set t : ℝ := -y
    have ht0 : 0 ≤ t := neg_nonneg.mpr hy0
    have htmem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht0, by linarith [(abs_le.mp hy).1]⟩
    have heq : Real.log (1 - y) + y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 =
        Real.log (1 + t) - t + t ^ 2 / 2 - t ^ 3 / 3 + t ^ 4 / 4 := by
      have : y = -t := by dsimp only [t]; ring
      rw [this, sub_neg_eq_add]; ring
    have hlo : 0 ≤ Real.log (1 + t) - t + t ^ 2 / 2 - t ^ 3 / 3 + t ^ 4 / 4 :=
      nonneg_of_hasDerivAt_Icc
        (f := fun u => Real.log (1 + u) - u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4)
        hderiv_neg
        (fun u hu => by
          have : 0 < 1 + u := by linarith [hu.1]
          positivity) (by norm_num) htmem
    have hhi : 0 ≤ 2 * t ^ 5 - (Real.log (1 + t) - t + t ^ 2 / 2 - t ^ 3 / 3 + t ^ 4 / 4) :=
      nonneg_of_hasDerivAt_Icc
        (f := fun u => 2 * u ^ 5 - (Real.log (1 + u) - u + u ^ 2 / 2 - u ^ 3 / 3 + u ^ 4 / 4))
        (fun u hu => ((hasDerivAt_pow 5 u).const_mul 2).sub (hderiv_neg u hu))
        (fun u hu => by
          have h1 : u ^ 4 / (1 + u) ≤ u ^ 4 := div_le_self (pow_nonneg hu.1 4) (by linarith [hu.1])
          have h2 : 0 ≤ u ^ 4 := pow_nonneg hu.1 4
          linarith) (by norm_num) htmem
    rw [heq, abs_of_nonneg hlo, abs_of_nonpos hy0]; linarith

/-- Monotonicity of `O(‖ξ‖ᵐ)` in the exponent near the origin on `ℝ¹ × ℝ¹`. -/
theorem isBigO_norm_pow_of_le
    {f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ} {m n : ℕ} (h : n ≤ m)
    (hf : f =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))]
      (fun ξ => ‖ξ‖ ^ m)) :
    f =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ n) := by
  refine hf.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Metric.ball_mem_nhds (0 : E2) zero_lt_one] with ξ hξ
  rw [Metric.mem_ball, dist_zero_right] at hξ
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _), abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact pow_le_pow_of_le_one (norm_nonneg _) hξ.le h

/-- Every monomial `η^a ζ^b` with `k ≤ a + b` is `O(‖ξ‖ᵏ)` near the origin on `ℝ¹ × ℝ¹`. -/
theorem isBigO_monom {a b k : ℕ} (h : k ≤ a + b) :
    (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) => (ξ.1 0) ^ a * (ξ.2 0) ^ b)
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ k) := by
  refine isBigO_norm_pow_of_le h (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_))
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_norm ξ) a)
    (pow_le_pow_left₀ (abs_nonneg _) (abs_snd_le_norm ξ) b) (by positivity) (by positivity)

/-- Every continuous multiple of a monomial `η^a ζ^b` with `k ≤ a + b` is `O(‖ξ‖ᵏ)` near `0`. -/
theorem isBigO_monom_mul_cont {a b k : ℕ} (h : k ≤ a + b)
    {q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ} (hq : Continuous q) :
    (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (ξ.1 0) ^ a * (ξ.2 0) ^ b * q ξ)
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ k) := by
  have hqO : q =O[𝓝 (0 : E2)] (fun _ : E2 => (1 : ℝ)) :=
    (hq.continuousAt (x := 0)).isBigO_one ℝ
  simpa only [mul_one] using (isBigO_monom h).mul hqO

private lemma isBigO_sub_pow {f g : E2 → ℝ} {m k : ℕ} (r : ℕ)
    (hf : f =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ m))
    (hg : g =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ m))
    (hd : (fun ξ => f ξ - g ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ k)) :
    (fun ξ => f ξ ^ r - g ξ ^ r) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ (k + (r - 1) * m)) := by
  have hsum : (fun ξ => ∑ i ∈ Finset.range r, f ξ ^ i * g ξ ^ (r - 1 - i)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ ((r - 1) * m)) := by
    have hsum' : (∑ i ∈ Finset.range r, fun ξ : E2 => f ξ ^ i * g ξ ^ (r - 1 - i)) =O[𝓝 (0 : E2)]
        (fun ξ : E2 => ‖ξ‖ ^ ((r - 1) * m)) := by
      refine Asymptotics.IsBigO.sum fun i hi => ?_
      have hi_le : i ≤ r - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)
      have hpow := (hf.pow i).mul (hg.pow (r - 1 - i))
      refine hpow.congr_right fun ξ => ?_
      rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.add_sub_of_le hi_le, mul_comm]
    exact hsum'.congr_left fun ξ => by simp only [Finset.sum_apply]
  have hprod := hd.mul hsum
  refine hprod.congr (fun ξ => ?_) (fun ξ => by rw [pow_add])
  have hgeom := geom_sum₂_mul (f ξ) (g ξ) r
  linarith [hgeom]

private lemma isBigO_sub_mul {f₁ g₁ f₂ g₂ : E2 → ℝ} {m₁ m₂ k₁ k₂ k : ℕ}
    (hk₁ : k ≤ k₁ + m₂) (hk₂ : k ≤ m₁ + k₂)
    (hg₁ : g₁ =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ m₁))
    (hf₂ : f₂ =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ m₂))
    (hd₁ : (fun ξ => f₁ ξ - g₁ ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ k₁))
    (hd₂ : (fun ξ => f₂ ξ - g₂ ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ k₂)) :
    (fun ξ => f₁ ξ * f₂ ξ - g₁ ξ * g₂ ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ k) := by
  have h1 : (fun ξ => (f₁ ξ - g₁ ξ) * f₂ ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ k) :=
    isBigO_norm_pow_of_le hk₁ ((hd₁.mul hf₂).congr_right fun ξ => by rw [pow_add])
  have h2 : (fun ξ => g₁ ξ * (f₂ ξ - g₂ ξ)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ k) :=
    isBigO_norm_pow_of_le hk₂ ((hg₁.mul hd₂).congr_right fun ξ => by rw [pow_add])
  exact (h1.add h2).congr_left fun ξ => by ring

private lemma isBigO_sin_fst_poly7 :
    (fun ξ : E2 => Real.sin (ξ.1 0) -
      (ξ.1 0 - (ξ.1 0) ^ 3 / 6 + (ξ.1 0) ^ 5 / 120 - (ξ.1 0) ^ 7 / 5040)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (abs_sin_sub_poly7 (ξ.1 0)).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_fst_le_norm ξ) 9)

private lemma isBigO_sin_snd_poly7 :
    (fun ξ : E2 => Real.sin (ξ.2 0) -
      (ξ.2 0 - (ξ.2 0) ^ 3 / 6 + (ξ.2 0) ^ 5 / 120 - (ξ.2 0) ^ 7 / 5040)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact (abs_sin_sub_poly7 (ξ.2 0)).trans (pow_le_pow_left₀ (abs_nonneg _) (abs_snd_le_norm ξ) 9)

private lemma isBigO_sin_half_fst_poly3 :
    (fun ξ : E2 => Real.sin (ξ.1 0 / 2) - (ξ.1 0 / 2 - (ξ.1 0) ^ 3 / 48)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) := by
  have h7 : (fun ξ : E2 => Real.sin (ξ.1 0 / 2) -
      ((ξ.1 0 / 2) - (ξ.1 0 / 2) ^ 3 / 6 + (ξ.1 0 / 2) ^ 5 / 120 -
        (ξ.1 0 / 2) ^ 7 / 5040)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have hle : |ξ.1 0 / 2| ≤ ‖ξ‖ := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [abs_fst_le_norm ξ, abs_nonneg (ξ.1 0)]
    exact (abs_sin_sub_poly7 _).trans (pow_le_pow_left₀ (abs_nonneg _) hle 9)
  have h5 : (fun ξ : E2 => (1 / 3840 : ℝ) * ((ξ.1 0) ^ 5 * (ξ.2 0) ^ 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) := (isBigO_monom (a := 5) (b := 0) (by norm_num)).const_mul_left _
  have h7' : (fun ξ : E2 => (-1 / 645120 : ℝ) * ((ξ.1 0) ^ 7 * (ξ.2 0) ^ 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) := (isBigO_monom (a := 7) (b := 0) (by norm_num)).const_mul_left _
  exact ((isBigO_norm_pow_of_le (by norm_num) h7).add (h5.add h7')).congr_left fun ξ => by ring

private lemma isBigO_four_sin_sq_half_snd_poly6 :
    (fun ξ : E2 => 4 * Real.sin (ξ.2 0 / 2) ^ 2 -
      ((ξ.2 0) ^ 2 - (ξ.2 0) ^ 4 / 12 + (ξ.2 0) ^ 6 / 360)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 8) := by
  have h10 : (fun ξ : E2 => 4 * Real.sin (ξ.2 0 / 2) ^ 2 -
      ((ξ.2 0) ^ 2 - (ξ.2 0) ^ 4 / 12 + (ξ.2 0) ^ 6 / 360 -
        (ξ.2 0) ^ 8 / 20160)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 10) := by
    refine Asymptotics.IsBigO.of_bound 2 (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact (abs_four_sin_sq_half_sub_poly8 _).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (abs_snd_le_norm ξ) 10)
        zero_le_two)
  have h8 : (fun ξ : E2 => (-1 / 20160 : ℝ) * ((ξ.1 0) ^ 0 * (ξ.2 0) ^ 8)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 8) := (isBigO_monom (a := 0) (b := 8) (by norm_num)).const_mul_left _
  exact ((isBigO_norm_pow_of_le (by norm_num) h10).add h8).congr_left fun ξ => by ring

/-- Degree-8 Taylor polynomial of the shared trigonometric part
`(sin η + 4 sin²(ζ/2))² + (797/600) sin⁴ η + 10 sin⁶(η/2) + (1/6) sin⁶ ζ`. -/
noncomputable def psiQ8 (η ζ : ℝ) : ℝ :=
  η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (1 / 6) * η * ζ ^ 4 -
    (1 / 3) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6 + (1 / 180) * η * ζ ^ 6 +
    (1 / 36) * η ^ 3 * ζ ^ 4 + (1 / 60) * η ^ 5 * ζ ^ 2 - (37 / 240) * ζ ^ 8 +
    (225217 / 1008000) * η ^ 8

theorem psiQ8_def :
    psiQ8 = fun η ζ =>
      η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (1 / 6) * η * ζ ^ 4 -
        (1 / 3) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6 + (1 / 180) * η * ζ ^ 6 +
        (1 / 36) * η ^ 3 * ζ ^ 4 + (1 / 60) * η ^ 5 * ζ ^ 2 - (37 / 240) * ζ ^ 8 +
        (225217 / 1008000) * η ^ 8 := by rfl

theorem psiQ8_apply (η ζ : ℝ) :
    psiQ8 η ζ =
      η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (1 / 6) * η * ζ ^ 4 -
        (1 / 3) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6 + (1 / 180) * η * ζ ^ 6 +
        (1 / 36) * η ^ 3 * ζ ^ 4 + (1 / 60) * η ^ 5 * ζ ^ 2 - (37 / 240) * ζ ^ 8 +
        (225217 / 1008000) * η ^ 8 := by rfl

/-- Degree-6 truncation of `psiQ8`. -/
noncomputable def psiQ6 (η ζ : ℝ) : ℝ :=
  η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (1 / 6) * η * ζ ^ 4 -
    (1 / 3) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6

theorem psiQ6_def :
    psiQ6 = fun η ζ =>
      η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (1 / 6) * η * ζ ^ 4 -
        (1 / 3) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6 := by rfl

theorem psiQ6_apply (η ζ : ℝ) :
    psiQ6 η ζ =
      η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (1 / 6) * η * ζ ^ 4 -
        (1 / 3) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6 := by rfl

private noncomputable def phiDelta8 (η ζ : ℝ) : ℝ :=
  (179 / 1200) * ζ ^ 8 + (1 / 6) * η * ζ ^ 4 - (23 / 900) * η * ζ ^ 6 -
    (3 / 100) * η ^ 2 * ζ ^ 4 + (1 / 50) * η ^ 2 * ζ ^ 6 + (47 / 150) * η ^ 3 * ζ ^ 2 -
    (119 / 900) * η ^ 3 * ζ ^ 4 + (1 / 100) * η ^ 4 * ζ ^ 4 - (47 / 300) * η ^ 5 * ζ ^ 2

private noncomputable def phiQ8 (η ζ : ℝ) : ℝ := psiQ8 η ζ + phiDelta8 η ζ

private noncomputable def phiQ6 (η ζ : ℝ) : ℝ :=
  η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 - (3 / 100) * η ^ 2 * ζ ^ 4 -
    (1 / 50) * η ^ 3 * ζ ^ 2 - (4931 / 7200) * η ^ 6

/-- Shared degree-4 Taylor polynomial of `100 * (1 - φ̂)` and `100 * (1 - ψ̂)`. -/
noncomputable def sharedQ4 (η ζ : ℝ) : ℝ :=
  η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4

theorem sharedQ4_def :
    sharedQ4 = fun η ζ => η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 := by rfl

theorem sharedQ4_apply (η ζ : ℝ) :
    sharedQ4 η ζ = η ^ 2 + 2 * η * ζ ^ 2 + ζ ^ 4 + (199 / 200) * η ^ 4 := by rfl

private lemma isBigO_sin_fst_one :
    (fun ξ : E2 => Real.sin (ξ.1 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
  rw [one_mul, pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (Real.abs_sin_le_abs).trans (abs_fst_le_norm ξ)

private lemma isBigO_sin_snd_one :
    (fun ξ : E2 => Real.sin (ξ.2 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
  rw [one_mul, pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (Real.abs_sin_le_abs).trans (abs_snd_le_norm ξ)

private lemma isBigO_sin_half_fst_one :
    (fun ξ : E2 => Real.sin (ξ.1 0 / 2)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
  rw [one_mul, pow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (Real.abs_sin_le_abs).trans (by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    linarith [abs_fst_le_norm ξ, abs_nonneg (ξ.1 0)])

private lemma isBigO_four_sin_sq_half_snd_two :
    (fun ξ : E2 => 4 * Real.sin (ξ.2 0 / 2) ^ 2) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 2) := by
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun ξ => ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (sq_nonneg _)]
  have h1 : |Real.sin (ξ.2 0 / 2)| ≤ |ξ.2 0 / 2| := Real.abs_sin_le_abs
  have h2 : Real.sin (ξ.2 0 / 2) ^ 2 ≤ (ξ.2 0 / 2) ^ 2 := by
    have := sq_le_sq.mpr h1; simpa [sq_abs] using this
  have h3 : (ξ.2 0) ^ 2 ≤ ‖ξ‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_snd_le_norm ξ) 2
  linarith

/-- Degree-8 Taylor error bound for the shared trigonometric symbol part against `psiQ8`. -/
theorem isBigO_psiQ_sub_psiQ8 :
    (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      ((Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2) ^ 2 +
        (797 / 600) * Real.sin (ξ.1 0) ^ 4 + 10 * Real.sin (ξ.1 0 / 2) ^ 6 +
        (1 / 6) * Real.sin (ξ.2 0) ^ 6) - psiQ8 (ξ.1 0) (ξ.2 0))
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ 9) := by
  let p_u : E2 → ℝ := fun ξ =>
    ξ.1 0 - (ξ.1 0) ^ 3 / 6 + (ξ.1 0) ^ 5 / 120 - (ξ.1 0) ^ 7 / 5040 +
    (ξ.2 0) ^ 2 - (ξ.2 0) ^ 4 / 12 + (ξ.2 0) ^ 6 / 360
  let p_s5 : E2 → ℝ := fun ξ => ξ.1 0 - (ξ.1 0) ^ 3 / 6 + (ξ.1 0) ^ 5 / 120
  let p_h3 : E2 → ℝ := fun ξ => ξ.1 0 / 2 - (ξ.1 0) ^ 3 / 48
  let p_z3 : E2 → ℝ := fun ξ => ξ.2 0 - (ξ.2 0) ^ 3 / 6
  have hpu1 : p_u =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) := by
    refine (((((((isBigO_monom (a := 1) (b := 0) (by norm_num)).add
      ((isBigO_monom (a := 3) (b := 0) (by norm_num)).const_mul_left (-1 / 6))).add
      ((isBigO_monom (a := 5) (b := 0) (by norm_num)).const_mul_left (1 / 120))).add
      ((isBigO_monom (a := 7) (b := 0) (by norm_num)).const_mul_left (-1 / 5040))).add
      (isBigO_monom (a := 0) (b := 2) (by norm_num))).add
      ((isBigO_monom (a := 0) (b := 4) (by norm_num)).const_mul_left (-1 / 12))).add
      ((isBigO_monom (a := 0) (b := 6) (by norm_num)).const_mul_left (1 / 360))).congr_left
      fun ξ => by dsimp only [p_u]; ring
  have hu_diff : (fun ξ : E2 => (Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2) - p_u ξ)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 8) :=
    ((isBigO_norm_pow_of_le (by norm_num) isBigO_sin_fst_poly7).add
      isBigO_four_sin_sq_half_snd_poly6).congr_left fun ξ => by dsimp only [p_u]; ring
  have h1 : (fun ξ : E2 => (Real.sin (ξ.1 0) + 4 * Real.sin (ξ.2 0 / 2) ^ 2) ^ 2 - p_u ξ ^ 2)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_sub_pow 2
      (isBigO_sin_fst_one.add (isBigO_norm_pow_of_le (by norm_num) isBigO_four_sin_sq_half_snd_two))
      hpu1 hu_diff
  have hs5_diff : (fun ξ : E2 => Real.sin (ξ.1 0) - p_s5 ξ) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 7) :=
    ((isBigO_norm_pow_of_le (by norm_num) isBigO_sin_fst_poly7).add
      ((isBigO_monom (a := 7) (b := 0) (by norm_num)).const_mul_left (-1 / 5040))).congr_left
      fun ξ => by dsimp only [p_s5]; ring
  have hps5_1 : p_s5 =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) :=
    (((isBigO_monom (a := 1) (b := 0) (by norm_num)).add
      ((isBigO_monom (a := 3) (b := 0) (by norm_num)).const_mul_left (-1 / 6))).add
      ((isBigO_monom (a := 5) (b := 0) (by norm_num)).const_mul_left (1 / 120))).congr_left
      fun ξ => by dsimp only [p_s5]; ring
  have h2 : (fun ξ : E2 => Real.sin (ξ.1 0) ^ 4 - p_s5 ξ ^ 4) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_norm_pow_of_le (by norm_num)
      (isBigO_sub_pow 4 isBigO_sin_fst_one hps5_1 hs5_diff)
  have hph3_1 : p_h3 =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) :=
    (((isBigO_monom (a := 1) (b := 0) (by norm_num)).const_mul_left (1 / 2)).add
      ((isBigO_monom (a := 3) (b := 0) (by norm_num)).const_mul_left (-1 / 48))).congr_left
      fun ξ => by dsimp only [p_h3]; ring
  have h3 : (fun ξ : E2 => Real.sin (ξ.1 0 / 2) ^ 6 - p_h3 ξ ^ 6) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_norm_pow_of_le (by norm_num)
      (isBigO_sub_pow 6 isBigO_sin_half_fst_one hph3_1 isBigO_sin_half_fst_poly3)
  have hz3_diff : (fun ξ : E2 => Real.sin (ξ.2 0) - p_z3 ξ) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) :=
    (((isBigO_norm_pow_of_le (by norm_num) isBigO_sin_snd_poly7).add
      ((isBigO_monom (a := 0) (b := 5) (by norm_num)).const_mul_left (1 / 120))).add
      ((isBigO_monom (a := 0) (b := 7) (by norm_num)).const_mul_left (-1 / 5040))).congr_left
      fun ξ => by dsimp only [p_z3]; ring
  have hpz3_1 : p_z3 =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) :=
    ((isBigO_monom (a := 0) (b := 1) (by norm_num)).add
      ((isBigO_monom (a := 0) (b := 3) (by norm_num)).const_mul_left (-1 / 6))).congr_left
      fun ξ => by dsimp only [p_z3]; ring
  have h4 : (fun ξ : E2 => Real.sin (ξ.2 0) ^ 6 - p_z3 ξ ^ 6) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_norm_pow_of_le (by norm_num)
      (isBigO_sub_pow 6 isBigO_sin_snd_one hpz3_1 hz3_diff)
  have hpoly : (fun ξ : E2 =>
      (p_u ξ ^ 2 + (797 / 600) * p_s5 ξ ^ 4 + 10 * p_h3 ξ ^ 6 + (1 / 6) * p_z3 ξ ^ 6) -
        psiQ8 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) := by
    have h1c : Continuous (fun ξ : E2 => ξ.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have h2c : Continuous (fun ξ : E2 => ξ.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hb1 := isBigO_monom_mul_cont (a := 0) (b := 9) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 2160 : ℝ) * ξ.2 0 + (1 / 129600) * (ξ.2 0) ^ 3 +
        (1 / 6) * ((15 / 36 : ℝ) * ξ.2 0 - (20 / 216) * (ξ.2 0) ^ 3 +
          (15 / 1296) * (ξ.2 0) ^ 5 - (6 / 7776) * (ξ.2 0) ^ 7 +
          (1 / 46656) * (ξ.2 0) ^ 9)) (by fun_prop)
    have hb2 := isBigO_monom_mul_cont (a := 3) (b := 6) (k := 9) (by norm_num)
      (q := fun _ : E2 => (-1 / 1080 : ℝ)) continuous_const
    have hb3 := isBigO_monom_mul_cont (a := 5) (b := 4) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 720 : ℝ) + (1 / 21600) * (ξ.2 0) ^ 2) (by fun_prop)
    have hb4 := isBigO_monom_mul_cont (a := 7) (b := 2) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 2520 : ℝ) + (1 / 30240) * (ξ.2 0) ^ 2 -
        (1 / 907200) * (ξ.2 0) ^ 4) (by fun_prop)
    have hb5 := isBigO_monom_mul_cont (a := 9) (b := 0) (k := 9) (by norm_num)
      (q := fun ξ : E2 =>
        (-6173759 / 145152000 : ℝ) * ξ.1 0 + (21942073 / 4354560000) * (ξ.1 0) ^ 3 -
        (372978559 / 975421440000) * (ξ.1 0) ^ 5 + (2432759 / 132710400000) * (ξ.1 0) ^ 7 -
        (9777911 / 19110297600000) * (ξ.1 0) ^ 9 + (797 / 124416000000) * (ξ.1 0) ^ 11)
      (by fun_prop)
    exact ((((hb1.add hb2).add hb3).add hb4).add hb5).congr_left fun ξ => by
      dsimp only [p_u, p_s5, p_h3, p_z3, psiQ8]; ring
  exact (((h1.add (h2.const_mul_left (797 / 600))).add (h3.const_mul_left 10)).add
    (h4.const_mul_left (1 / 6))).add hpoly |>.congr_left fun ξ => by ring

private lemma isBigO_phiDelta_sub_phiDelta8 :
    (fun ξ : E2 =>
      ((179 / 1200) * Real.sin (ξ.2 0) ^ 8 +
        (1 / 6) * Real.sin (ξ.1 0) * Real.sin (ξ.2 0) ^ 4 +
        (77 / 900) * Real.sin (ξ.1 0) * Real.sin (ξ.2 0) ^ 6 +
        (47 / 150) * Real.sin (ξ.2 0) ^ 2 * Real.sin (ξ.1 0) ^ 3 -
        (3 / 100) * Real.sin (ξ.1 0) ^ 2 * Real.sin (ξ.2 0) ^ 4) -
        phiDelta8 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) := by
  let pe3 : E2 → ℝ := fun ξ => ξ.1 0 - (ξ.1 0) ^ 3 / 6
  let pz3 : E2 → ℝ := fun ξ => ξ.2 0 - (ξ.2 0) ^ 3 / 6
  have hpe3_1 : pe3 =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) :=
    ((isBigO_monom (a := 1) (b := 0) (by norm_num)).add
      ((isBigO_monom (a := 3) (b := 0) (by norm_num)).const_mul_left (-1 / 6))).congr_left
      fun ξ => by dsimp only [pe3]; ring
  have hpz3_1 : pz3 =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 1) :=
    ((isBigO_monom (a := 0) (b := 1) (by norm_num)).add
      ((isBigO_monom (a := 0) (b := 3) (by norm_num)).const_mul_left (-1 / 6))).congr_left
      fun ξ => by dsimp only [pz3]; ring
  have he3_d : (fun ξ : E2 => Real.sin (ξ.1 0) - pe3 ξ) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) :=
    (((isBigO_norm_pow_of_le (by norm_num) isBigO_sin_fst_poly7).add
      ((isBigO_monom (a := 5) (b := 0) (by norm_num)).const_mul_left (1 / 120))).add
      ((isBigO_monom (a := 7) (b := 0) (by norm_num)).const_mul_left (-1 / 5040))).congr_left
      fun ξ => by dsimp only [pe3]; ring
  have hz3_d : (fun ξ : E2 => Real.sin (ξ.2 0) - pz3 ξ) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) :=
    (((isBigO_norm_pow_of_le (by norm_num) isBigO_sin_snd_poly7).add
      ((isBigO_monom (a := 0) (b := 5) (by norm_num)).const_mul_left (1 / 120))).add
      ((isBigO_monom (a := 0) (b := 7) (by norm_num)).const_mul_left (-1 / 5040))).congr_left
      fun ξ => by dsimp only [pz3]; ring
  have he1_d : (fun ξ : E2 => Real.sin (ξ.1 0) - ξ.1 0) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 3) :=
    ((isBigO_norm_pow_of_le (by norm_num) he3_d).add
      ((isBigO_monom (a := 3) (b := 0) (by norm_num)).const_mul_left (-1 / 6))).congr_left
      fun ξ => by dsimp only [pe3]; ring
  have hz1_d : (fun ξ : E2 => Real.sin (ξ.2 0) - ξ.2 0) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 3) :=
    ((isBigO_norm_pow_of_le (by norm_num) hz3_d).add
      ((isBigO_monom (a := 0) (b := 3) (by norm_num)).const_mul_left (-1 / 6))).congr_left
      fun ξ => by dsimp only [pz3]; ring
  have ht1 : (fun ξ : E2 => Real.sin (ξ.2 0) ^ 8 - (ξ.2 0) ^ 8) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_norm_pow_of_le (by norm_num)
      (isBigO_sub_pow 8 isBigO_sin_snd_one
        ((isBigO_monom (a := 0) (b := 1) (by norm_num)).congr_left fun _ => by ring) hz1_d)
  have ht2 : (fun ξ : E2 => Real.sin (ξ.1 0) * Real.sin (ξ.2 0) ^ 4 - pe3 ξ * pz3 ξ ^ 4)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_sub_mul (m₁ := 1) (m₂ := 4) (k₁ := 5) (k₂ := 8) (by norm_num) (by norm_num) hpe3_1
      ((isBigO_sin_snd_one.pow 4).congr_right fun _ => by ring) he3_d
      (isBigO_sub_pow 4 isBigO_sin_snd_one hpz3_1 hz3_d)
  have ht3 : (fun ξ : E2 => Real.sin (ξ.1 0) * Real.sin (ξ.2 0) ^ 6 - ξ.1 0 * (ξ.2 0) ^ 6)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_sub_mul (m₁ := 1) (m₂ := 6) (k₁ := 3) (k₂ := 8) (by norm_num) (by norm_num)
      ((isBigO_monom (a := 1) (b := 0) (by norm_num)).congr_left fun _ => by ring)
      ((isBigO_sin_snd_one.pow 6).congr_right fun _ => by ring) he1_d
      (isBigO_sub_pow 6 isBigO_sin_snd_one
        ((isBigO_monom (a := 0) (b := 1) (by norm_num)).congr_left fun _ => by ring) hz1_d)
  have ht4 : (fun ξ : E2 => Real.sin (ξ.2 0) ^ 2 * Real.sin (ξ.1 0) ^ 3 - pz3 ξ ^ 2 * pe3 ξ ^ 3)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_sub_mul (m₁ := 2) (m₂ := 3) (k₁ := 6) (k₂ := 7) (by norm_num) (by norm_num)
      ((hpz3_1.pow 2).congr_right fun _ => by ring)
      ((isBigO_sin_fst_one.pow 3).congr_right fun _ => by ring)
      (isBigO_sub_pow 2 isBigO_sin_snd_one hpz3_1 hz3_d)
      (isBigO_sub_pow 3 isBigO_sin_fst_one hpe3_1 he3_d)
  have ht5 : (fun ξ : E2 => Real.sin (ξ.1 0) ^ 2 * Real.sin (ξ.2 0) ^ 4 - pe3 ξ ^ 2 * pz3 ξ ^ 4)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    isBigO_sub_mul (m₁ := 2) (m₂ := 4) (k₁ := 6) (k₂ := 8) (by norm_num) (by norm_num)
      ((hpe3_1.pow 2).congr_right fun _ => by ring)
      ((isBigO_sin_snd_one.pow 4).congr_right fun _ => by ring)
      (isBigO_sub_pow 2 isBigO_sin_fst_one hpe3_1 he3_d)
      (isBigO_sub_pow 4 isBigO_sin_snd_one hpz3_1 hz3_d)
  have hpoly : (fun ξ : E2 =>
      ((179 / 1200) * (ξ.2 0) ^ 8 + (1 / 6) * pe3 ξ * pz3 ξ ^ 4 +
        (77 / 900) * ξ.1 0 * (ξ.2 0) ^ 6 + (47 / 150) * pz3 ξ ^ 2 * pe3 ξ ^ 3 -
        (3 / 100) * pe3 ξ ^ 2 * pz3 ξ ^ 4) - phiDelta8 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) := by
    have h1c : Continuous (fun ξ : E2 => ξ.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have h2c : Continuous (fun ξ : E2 => ξ.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hb1 := isBigO_monom_mul_cont (a := 1) (b := 8) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (1 / 36 : ℝ) - (1 / 324) * (ξ.2 0) ^ 2 + (1 / 7776) * (ξ.2 0) ^ 4)
      (by fun_prop)
    have hb2 := isBigO_monom_mul_cont (a := 2) (b := 7) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 200 : ℝ) * ξ.2 0 + (1 / 1800) * (ξ.2 0) ^ 3 -
        (1 / 43200) * (ξ.2 0) ^ 5) (by fun_prop)
    have hb3 := isBigO_monom_mul_cont (a := 3) (b := 6) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (49 / 1800 : ℝ) - (1 / 216) * (ξ.2 0) ^ 2 +
        (1 / 1944) * (ξ.2 0) ^ 4 - (1 / 46656) * (ξ.2 0) ^ 6) (by fun_prop)
    have hb4 := isBigO_monom_mul_cont (a := 4) (b := 5) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 150 : ℝ) * ξ.2 0 + (1 / 600) * (ξ.2 0) ^ 3 -
        (1 / 5400) * (ξ.2 0) ^ 5 + (1 / 129600) * (ξ.2 0) ^ 7) (by fun_prop)
    have hb5 := isBigO_monom_mul_cont (a := 5) (b := 4) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (47 / 900 : ℝ) - (47 / 10800) * (ξ.2 0) ^ 2) (by fun_prop)
    have hb6 := isBigO_monom_mul_cont (a := 6) (b := 3) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 1200 : ℝ) * ξ.2 0 + (1 / 1800) * (ξ.2 0) ^ 3 -
        (1 / 7200) * (ξ.2 0) ^ 5 + (1 / 64800) * (ξ.2 0) ^ 7 -
        (1 / 1555200) * (ξ.2 0) ^ 9) (by fun_prop)
    have hb7 := isBigO_monom_mul_cont (a := 7) (b := 2) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (47 / 1800 : ℝ) - (47 / 5400) * (ξ.2 0) ^ 2 +
        (47 / 64800) * (ξ.2 0) ^ 4) (by fun_prop)
    have hb8 := isBigO_monom_mul_cont (a := 9) (b := 0) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-47 / 32400 : ℝ) * (ξ.2 0) ^ 2 + (47 / 97200) * (ξ.2 0) ^ 4 -
        (47 / 1166400) * (ξ.2 0) ^ 6) (by fun_prop)
    exact (((((((hb1.add hb2).add hb3).add hb4).add hb5).add hb6).add hb7).add hb8).congr_left
      fun ξ => by dsimp only [pe3, pz3, phiDelta8]; ring
  exact (((((ht1.const_mul_left (179 / 1200)).add (ht2.const_mul_left (1 / 6))).add
    (ht3.const_mul_left (77 / 900))).add (ht4.const_mul_left (47 / 150))).add
    (ht5.const_mul_left (-3 / 100))).add hpoly |>.congr_left fun ξ => by ring

/-- Degree-8 Taylor approximation of `log(1 - Q(ξ)/100)` via successive polynomial truncations
`q8`, `q6`, and `sharedQ4`. -/
theorem isBigO_log_one_sub_div100
    {Q q8 q6 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hQ_cont : Continuous Q) (hQ0 : Q 0 = 0)
    (hQ8 : (fun ξ => Q ξ - q8 ξ)
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ 9))
    (hq86 : (fun ξ => q8 ξ - q6 ξ)
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ 7))
    (hq64 : (fun ξ => q6 ξ - sharedQ4 (ξ.1 0) (ξ.2 0))
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ 5)) :
    (fun ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      Real.log (1 - Q ξ / 100) +
        (q8 ξ / 100 + q6 ξ ^ 2 / 20000 + sharedQ4 (ξ.1 0) (ξ.2 0) ^ 3 / 3000000 +
          (ξ.1 0) ^ 8 / 400000000))
      =O[𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))] (fun ξ => ‖ξ‖ ^ 9) := by
  have hq2_2 : (fun ξ : E2 => (ξ.1 0) ^ 2) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 2) :=
    (isBigO_monom (a := 2) (b := 0) (by norm_num)).congr_left fun _ => by ring
  have hq42 : (fun ξ : E2 => sharedQ4 (ξ.1 0) (ξ.2 0) - (ξ.1 0) ^ 2) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 3) :=
    ((((isBigO_monom (a := 1) (b := 2) (by norm_num)).const_mul_left 2).add
      (isBigO_monom (a := 0) (b := 4) (by norm_num))).add
      ((isBigO_monom (a := 4) (b := 0) (by norm_num)).const_mul_left (199 / 200))).congr_left
      fun ξ => by dsimp only [sharedQ4]; ring
  have hq4_2 : (fun ξ : E2 => sharedQ4 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 2) :=
    (hq2_2.add (isBigO_norm_pow_of_le (by norm_num) hq42)).congr_left fun _ => by ring
  have hq6_2 : q6 =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 2) :=
    (hq4_2.add (isBigO_norm_pow_of_le (by norm_num) hq64)).congr_left fun _ => by ring
  have hQ_2 : Q =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 2) :=
    ((hq6_2.add (isBigO_norm_pow_of_le (by norm_num) hq86)).add
      (isBigO_norm_pow_of_le (by norm_num) hQ8)).congr_left fun _ => by ring
  have hQ6 : (fun ξ => Q ξ - q6 ξ) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 7) :=
    ((isBigO_norm_pow_of_le (by norm_num) hQ8).add hq86).congr_left fun _ => by ring
  have hQ4 : (fun ξ => Q ξ - sharedQ4 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 5) :=
    ((isBigO_norm_pow_of_le (by norm_num) hQ6).add hq64).congr_left fun _ => by ring
  have hQ2 : (fun ξ => Q ξ - (ξ.1 0) ^ 2) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 3) :=
    ((isBigO_norm_pow_of_le (by norm_num) hQ4).add hq42).congr_left fun _ => by ring
  have hlog : (fun ξ : E2 => Real.log (1 - Q ξ / 100) + Q ξ / 100 + (Q ξ / 100) ^ 2 / 2 +
      (Q ξ / 100) ^ 3 / 3 + (Q ξ / 100) ^ 4 / 4) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) := by
    have hQ5 : (fun ξ : E2 => (Q ξ / 100) ^ 5) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
      isBigO_norm_pow_of_le (m := 10) (by norm_num)
        (((hQ_2.const_mul_left (1 / 100)).congr_left fun ξ => by ring).pow 5 |>.congr_right
          fun ξ => by ring)
    refine Asymptotics.IsBigO.trans ?_ hQ5
    refine Asymptotics.IsBigO.of_bound 2 ?_
    have hcont : ContinuousAt (fun ξ : E2 => |Q ξ / 100|) 0 :=
      (hQ_cont.div_const 100).abs.continuousAt
    have h0 : |Q 0 / 100| < 1 / 2 := by rw [hQ0]; norm_num
    filter_upwards [hcont.eventually (gt_mem_nhds h0)] with ξ hξ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    exact abs_log_one_sub_taylor hξ.le
  have hd1 : (fun ξ : E2 => (q8 ξ - Q ξ) / 100) =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    (hQ8.neg_left.const_mul_left (1 / 100)).congr_left fun _ => by ring
  have hd2 : (fun ξ : E2 => (q6 ξ ^ 2 - Q ξ ^ 2) / 20000) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    ((isBigO_sub_pow 2 hQ_2 hq6_2 hQ6).neg_left.const_mul_left
      (1 / 20000)).congr_left fun _ => by ring
  have hd3 : (fun ξ : E2 => (sharedQ4 (ξ.1 0) (ξ.2 0) ^ 3 - Q ξ ^ 3) / 3000000) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    ((isBigO_sub_pow 3 hQ_2 hq4_2 hQ4).neg_left.const_mul_left
      (1 / 3000000)).congr_left fun _ => by ring
  have hd4 : (fun ξ : E2 => ((ξ.1 0) ^ 8 - Q ξ ^ 4) / 400000000) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    ((isBigO_sub_pow 4 hQ_2 hq2_2 hQ2).neg_left.const_mul_left
      (1 / 400000000)).congr_left fun _ => by ring
  exact (((hlog.add hd1).add hd2).add hd3).add hd4 |>.congr_left fun _ => by ring

end TaylorHelpers

/-! ### 2. Little-o Decay for the Introductory Example `φ` -/

section IntroPhiLittleO

/-- Remainder `R_φ(ξ) = log(φ̂(ξ)) + P(ξ)/100` for the introductory example `φ`. -/
noncomputable def introPhiRem
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℂ :=
  Complex.log (fourierTransform introPhi ξ) + ((motivatingSym ξ / 100 : ℝ) : ℂ)

theorem introPhiRem_def :
    introPhiRem = fun ξ =>
      Complex.log (fourierTransform introPhi ξ) + ((motivatingSym ξ / 100 : ℝ) : ℂ) := by rfl

theorem introPhiRem_apply
    (ξ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    introPhiRem ξ =
      Complex.log (fourierTransform introPhi ξ) + ((motivatingSym ξ / 100 : ℝ) : ℂ) := by rfl

/-- Little-o decay `log(φ̂(ξ)) + P(ξ)/100 = o(P(ξ)/100)` as `ξ → 0` for the introductory
example `φ`. -/
theorem introPhi_gamma_isLittleO :
    Asymptotics.IsLittleO
      (𝓝 (0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      introPhiRem (fun ξ => motivatingSym ξ / 100) := by
  let Q : E2 → ℝ := fun ξ => 100 * (1 - phiHatReal (ξ.1 0) (ξ.2 0))
  have hQ_cont : Continuous Q := by
    have h1 : Continuous (fun ξ : E2 => ξ.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have h2 : Continuous (fun ξ : E2 => ξ.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    dsimp only [Q]; simp_rw [phiHatReal_apply]; fun_prop
  have hQ0 : Q 0 = 0 := by dsimp only [Q]; simp [phiHatReal_zero]
  have hQ8 : (fun ξ : E2 => Q ξ - phiQ8 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 9) :=
    (isBigO_psiQ_sub_psiQ8.add isBigO_phiDelta_sub_phiDelta8).congr_left fun ξ => by
      dsimp only [Q, phiQ8]; rw [phiHatReal_apply]; ring
  have hq86 : (fun ξ : E2 => phiQ8 (ξ.1 0) (ξ.2 0) - phiQ6 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 7) :=
    ((((((isBigO_monom (a := 0) (b := 8) (by norm_num)).const_mul_left (-1 / 200)).add
      ((isBigO_monom (a := 1) (b := 6) (by norm_num)).const_mul_left (-1 / 50))).add
      ((isBigO_monom (a := 2) (b := 6) (by norm_num)).const_mul_left (1 / 50))).add
      ((isBigO_monom (a := 3) (b := 4) (by norm_num)).const_mul_left (-47 / 450))).add
      ((isBigO_monom (a := 4) (b := 4) (by norm_num)).const_mul_left (1 / 100))).add
      (((isBigO_monom (a := 5) (b := 2) (by norm_num)).const_mul_left (-7 / 50)).add
      ((isBigO_monom (a := 8) (b := 0) (by norm_num)).const_mul_left (225217 / 1008000)))
      |>.congr_left fun ξ => by dsimp only [phiQ8, psiQ8, phiDelta8, phiQ6]; ring
  have hq64 : (fun ξ : E2 => phiQ6 (ξ.1 0) (ξ.2 0) - sharedQ4 (ξ.1 0) (ξ.2 0)) =O[𝓝 (0 : E2)]
      (fun ξ : E2 => ‖ξ‖ ^ 5) :=
    ((((isBigO_monom (a := 2) (b := 4) (by norm_num)).const_mul_left (-3 / 100)).add
      ((isBigO_monom (a := 3) (b := 2) (by norm_num)).const_mul_left (-1 / 50))).add
      ((isBigO_monom (a := 6) (b := 0) (by norm_num)).const_mul_left (-4931 / 7200))).congr_left
      fun ξ => by dsimp only [phiQ6, sharedQ4]; ring
  have hlog := isBigO_log_one_sub_div100 hQ_cont hQ0 hQ8 hq86 hq64
  let rPoly : E2 → ℝ := fun ξ =>
    -(1 / 5000) * (ξ.1 0) ^ 2 * (ξ.2 0) ^ 6 + (47 / 45000) * (ξ.1 0) ^ 3 * (ξ.2 0) ^ 4 -
    (79 / 400000) * (ξ.1 0) ^ 4 * (ξ.2 0) ^ 4 + (1201 / 1000000) * (ξ.1 0) ^ 5 * (ξ.2 0) ^ 2 +
    (60739 / 9000000) * (ξ.1 0) ^ 6 - (37233979 / 16800000000) * (ξ.1 0) ^ 8
  have htail : (fun ξ : E2 =>
      (motivatingSym ξ / 100 -
        (phiQ8 (ξ.1 0) (ξ.2 0) / 100 + phiQ6 (ξ.1 0) (ξ.2 0) ^ 2 / 20000 +
          sharedQ4 (ξ.1 0) (ξ.2 0) ^ 3 / 3000000 + (ξ.1 0) ^ 8 / 400000000)) - rPoly ξ)
      =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) := by
    have h1c : Continuous (fun ξ : E2 => ξ.1 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst
    have h2c : Continuous (fun ξ : E2 => ξ.2 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_snd
    have hb0 := isBigO_monom_mul_cont (a := 0) (b := 9) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 3000000 : ℝ) * (ξ.2 0) ^ 3) (by fun_prop)
    have hb1 := isBigO_monom_mul_cont (a := 1) (b := 8) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 500000 : ℝ) * (ξ.2 0) ^ 2) (by fun_prop)
    have hb2 := isBigO_monom_mul_cont (a := 2) (b := 7) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-1 / 500000 : ℝ) * ξ.2 0) (by fun_prop)
    have hb3 := isBigO_monom_mul_cont (a := 3) (b := 6) (k := 9) (by norm_num)
      (q := fun _ : E2 => (1 / 750000 : ℝ)) continuous_const
    have hb4 := isBigO_monom_mul_cont (a := 4) (b := 5) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-13 / 12500000 : ℝ) * (ξ.2 0) ^ 3) (by fun_prop)
    have hb5 := isBigO_monom_mul_cont (a := 5) (b := 4) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-101 / 25000000 : ℝ) * (ξ.2 0) ^ 2) (by fun_prop)
    have hb6 := isBigO_monom_mul_cont (a := 6) (b := 3) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (58933 / 900000000 : ℝ) * ξ.2 0) (by fun_prop)
    have hb7 := isBigO_monom_mul_cont (a := 7) (b := 2) (k := 9) (by norm_num)
      (q := fun _ : E2 => (30371 / 225000000 : ℝ)) continuous_const
    have hb8 := isBigO_monom_mul_cont (a := 8) (b := 1) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-365353 / 120000000000 : ℝ) * (ξ.2 0) ^ 3) (by fun_prop)
    have hb9 := isBigO_monom_mul_cont (a := 9) (b := 0) (k := 9) (by norm_num)
      (q := fun ξ : E2 => (-602959 / 180000000000 : ℝ) * (ξ.2 0) ^ 2 +
        (6043829 / 90000000000) * ξ.1 0 -
        (7704750899 / 324000000000000) * (ξ.1 0) ^ 3) (by fun_prop)
    exact (((((((((hb0.add hb1).add hb2).add hb3).add hb4).add hb5).add hb6).add hb7).add
      hb8).add hb9).congr_left fun ξ => by
      dsimp only [phiQ8, psiQ8, phiDelta8, phiQ6, sharedQ4, rPoly]
      rw [motivatingSym_apply]; ring
  have hdiff_O : (fun ξ : E2 =>
      ((Real.log (phiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100 - rPoly ξ : ℝ) : ℂ))
      =O[𝓝 (0 : E2)] (fun ξ : E2 => (‖ξ‖ ^ 9 : ℂ)) := by
    have hreal : (fun ξ : E2 =>
        Real.log (phiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100 - rPoly ξ)
        =O[𝓝 (0 : E2)] (fun ξ : E2 => ‖ξ‖ ^ 9) :=
      (hlog.add htail).congr_left fun ξ => by
        have h1 : 1 - Q ξ / 100 = phiHatReal (ξ.1 0) (ξ.2 0) := by dsimp only [Q]; ring
        rw [h1]; ring
    rw [Asymptotics.isBigO_iff] at hreal ⊢
    obtain ⟨C, hC⟩ := hreal
    refine ⟨C, hC.mono fun ξ hξ => ?_⟩
    simpa only [Complex.norm_real, Complex.norm_pow, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hξ
  have hdiff_o : (fun ξ : E2 =>
      ((Real.log (phiHatReal (ξ.1 0) (ξ.2 0)) + motivatingSym ξ / 100 - rPoly ξ : ℝ) : ℂ))
      =o[𝓝 (0 : E2)] motivatingSym :=
    hdiff_O.trans_isLittleO isLittleO_norm_pow_nine_motivatingSym
  have hrPoly_o : (fun ξ : E2 => (rPoly ξ : ℂ)) =o[𝓝 (0 : E2)] motivatingSym := by
    have hm1 := (isLittleO_monomial_motivatingSym (a := 2) (b := 6) (by norm_num)).const_mul_left
      (-(1 / 5000 : ℂ))
    have hm2 := (isLittleO_monomial_motivatingSym (a := 3) (b := 4) (by norm_num)).const_mul_left
      (47 / 45000 : ℂ)
    have hm3 := (isLittleO_monomial_motivatingSym (a := 4) (b := 4) (by norm_num)).const_mul_left
      (-(79 / 400000 : ℂ))
    have hm4 := (isLittleO_monomial_motivatingSym (a := 5) (b := 2) (by norm_num)).const_mul_left
      (1201 / 1000000 : ℂ)
    have hm5 := (isLittleO_monomial_motivatingSym (a := 6) (b := 0) (by norm_num)).const_mul_left
      (60739 / 9000000 : ℂ)
    have hm6 := (isLittleO_monomial_motivatingSym (a := 8) (b := 0) (by norm_num)).const_mul_left
      (-(37233979 / 16800000000 : ℂ))
    exact (((((hm1.add hm2).add hm3).add hm4).add hm5).add hm6).congr_left fun ξ => by
      dsimp only [rPoly]; push_cast; ring
  have htot : introPhiRem =o[𝓝 (0 : E2)] motivatingSym :=
    (hdiff_o.add hrPoly_o).congr_left fun ξ => by
      rw [introPhiRem_apply, fourierTransform_introPhi,
        ← Complex.ofReal_log (phiHatReal_pos _ _).le]
      push_cast; ring
  exact (htot.const_mul_right (show (1 / 100 : ℝ) ≠ 0 by norm_num)).congr_right fun _ => by ring

end IntroPhiLittleO

end

end Papers.arxiv_2206_05865
