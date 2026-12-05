module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Planar Geometry and Continuous Trajectory Primitives for the Bomb Squad Problem

This module provides Euclidean plane (`EuclideanSpace ℝ (Fin 2)`) geometry, polar coordinates,
orthogonal frame actions `O(2)`, piecewise Lipschitz gluing, and exact velocity-bounded
straight-line, circular, and cone-tracking logarithmic-spiral trajectory primitives used across
the formalization of `arXiv:2210.04080`.

## Main definitions

- `Plane`, `PlaneIsometry`: `ℝ²` with Euclidean `L²` norm and its orthogonal group `O(2)`.
- `eastVec`, `northVec`, `polarVec`, `unitVec`: orthonormal basis and polar coordinates.
- `segTraj`, `circleTraj`, `spiralAngle`, `spiralTraj`, `spiralEndTime`: continuous trajectory
  primitives.

## Main results

- `planeIsometry_polarVec`: action of any `O : O(2)` on polar coordinates (`θ ↦ θ₀ ± θ`).
- `dist_le_of_split`: gluing Lipschitz bounds across split points.
- `segTraj_lip`, `circleTraj_lip`, `spiralTraj_lip`: exact speed bounds.
- `exists_circle_collision`, `exists_spiral_collision`: guaranteed `O(2)`-invariant collisions via
  the Intermediate Value Theorem on `2π` angular sweeps.
-/

public section

namespace Papers.arxiv_2210_04080

/-- The Euclidean plane `ℝ²` equipped with the standard Euclidean `L²` norm. -/
public abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- An orthogonal frame transformation of `ℝ²` (`O(2)`), modeling a disoriented robot's local
coordinate axes around the source in the `NoAxis` model. -/
public abbrev PlaneIsometry : Type := Plane ≃ₗᵢ[ℝ] Plane

/-- The standard East unit vector `(1, 0)` in `Plane`. -/
public noncomputable def eastVec : Plane := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- The standard North unit vector `(0, 1)` in `Plane`. -/
public noncomputable def northVec : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- The vector `(r cos θ, r sin θ)` in `Plane`. -/
public noncomputable def polarVec (r θ : ℝ) : Plane :=
  (r * Real.cos θ) • eastVec + (r * Real.sin θ) • northVec

/-- Unit direction vector `(cos θ, sin θ)` in `Plane`. -/
public noncomputable def unitVec (θ : ℝ) : Plane := polarVec 1 θ

/-- Coordinate evaluation of `eastVec`. -/
@[simp]
public lemma eastVec_apply (i : Fin 2) : eastVec i = if i = 0 then 1 else 0 := by
  simp [eastVec, PiLp.single_apply]

/-- Coordinate evaluation of `northVec`. -/
@[simp]
public lemma northVec_apply (i : Fin 2) : northVec i = if i = 1 then 1 else 0 := by
  simp [northVec, PiLp.single_apply]

/-- Norm of `eastVec` is `1`. -/
@[simp]
public lemma norm_eastVec : ‖eastVec‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0

/-- Norm of `northVec` is `1`. -/
@[simp]
public lemma norm_northVec : ‖northVec‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1

/-- `eastVec` and `northVec` are orthogonal. -/
@[simp]
public lemma inner_eastVec_northVec : inner ℝ eastVec northVec = 0 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).2 (by decide)

/-- `northVec` and `eastVec` are orthogonal. -/
@[simp]
public lemma inner_northVec_eastVec : inner ℝ northVec eastVec = 0 := by
  rw [real_inner_comm]
  exact inner_eastVec_northVec

/-- Decomposition of any vector in `Plane` into `eastVec` and `northVec`. -/
public lemma plane_decomp (v : Plane) : v = (v 0) • eastVec + (v 1) • northVec := by
  ext i
  fin_cases i <;> simp

/-- Norm squared of an orthogonal linear combination of `eastVec` and `northVec`. -/
public lemma norm_sq_linComb (a b : ℝ) :
    ‖a • eastVec + b • northVec‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_eastVec, norm_northVec,
    inner_smul_left, inner_smul_right, inner_eastVec_northVec]
  simp [sq_abs]

/-- Norm of a linear combination of `eastVec` and `northVec`. -/
public lemma norm_linComb (a b : ℝ) :
    ‖a • eastVec + b • northVec‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_linComb]

/-- Norm of `polarVec r θ` is `|r|`. -/
@[simp]
public lemma norm_polarVec (r θ : ℝ) : ‖polarVec r θ‖ = |r| := by
  unfold polarVec
  rw [norm_linComb]
  have h : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    calc (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
        = r ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = r ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = r ^ 2 := mul_one _
  rw [h, Real.sqrt_sq_eq_abs]

/-- Norm of `polarVec r θ` is `r` when `0 ≤ r`. -/
public lemma norm_polarVec_of_nonneg {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ‖polarVec r θ‖ = r := by
  rw [norm_polarVec, abs_of_nonneg hr]

/-- Norm of `unitVec θ` is `1`. -/
@[simp]
public lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  simp [unitVec]

/-- Periodicity of `polarVec` in angle by `2π`. -/
public lemma polarVec_add_two_pi (r θ : ℝ) :
    polarVec r (θ + 2 * Real.pi) = polarVec r θ := by
  simp [polarVec, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity of `polarVec` by integer multiples of `2π`. -/
public lemma polarVec_add_int_mul_two_pi (r θ : ℝ) (k : ℤ) :
    polarVec r (θ + k * (2 * Real.pi)) = polarVec r θ := by
  simp [polarVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Scaling `polarVec` scales the radius. -/
public lemma smul_polarVec (c r θ : ℝ) : c • polarVec r θ = polarVec (c * r) θ := by
  simp [polarVec, smul_add, smul_smul, mul_assoc]

/-- Inner product of two polar vectors. -/
public lemma inner_polarVec (r₁ θ₁ r₂ θ₂ : ℝ) :
    inner ℝ (polarVec r₁ θ₁) (polarVec r₂ θ₂) = r₁ * r₂ * Real.cos (θ₁ - θ₂) := by
  unfold polarVec
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_eastVec_northVec, inner_northVec_eastVec, real_inner_self_eq_norm_sq,
    norm_eastVec, norm_northVec, RCLike.conj_to_real]
  rw [Real.cos_sub]
  ring

/-- Polar decomposition of any vector in `Plane`. -/
public lemma exists_polarVec_eq (v : Plane) :
    ∃ θ : ℝ, v = polarVec ‖v‖ θ := by
  by_cases hv : v = 0
  · refine ⟨0, ?_⟩
    simp [hv, polarVec]
  · let z : ℂ := ⟨v 0, v 1⟩
    have hz_norm : ‖z‖ = ‖v‖ := by
      have h1 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        conv_lhs => rw [plane_decomp v]
        exact norm_sq_linComb (v 0) (v 1)
      have h2 : ‖z‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [z, sq]
      nlinarith [norm_nonneg z, norm_nonneg v]
    refine ⟨Complex.arg z, ?_⟩
    have hre : ‖v‖ * Real.cos (Complex.arg z) = v 0 := by
      rw [← hz_norm, Complex.norm_mul_cos_arg]
    have him : ‖v‖ * Real.sin (Complex.arg z) = v 1 := by
      rw [← hz_norm, Complex.norm_mul_sin_arg]
    ext i
    fin_cases i
    · simp [polarVec, hre]
    · simp [polarVec, him]

/-- Given a unit vector `u` in `Plane`, there exists a unit vector `w` orthogonal to `u`. -/
public lemma exists_unit_orth (u : Plane) (hu : ‖u‖ = 1) :
    ∃ w : Plane, ‖w‖ = 1 ∧ inner ℝ u w = 0 := by
  obtain ⟨θ, hθ⟩ := exists_polarVec_eq u
  rw [hu] at hθ
  refine ⟨polarVec 1 (θ + Real.pi / 2), by simp, ?_⟩
  rw [hθ, inner_polarVec]
  have : θ - (θ + Real.pi / 2) = -(Real.pi / 2) := by ring
  rw [this, Real.cos_neg, Real.cos_pi_div_two]
  ring

/-- Pythagorean expansion in any orthonormal basis `{u, w}` of `Plane`. -/
public lemma norm_sq_eq_inner_sq_add {u w : Plane} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : inner ℝ u w = 0) (v : Plane) :
    ‖v‖ ^ 2 = (inner ℝ u v) ^ 2 + (inner ℝ w v) ^ 2 := by
  obtain ⟨θ, hθ⟩ := exists_polarVec_eq u
  rw [hu] at hθ
  obtain ⟨φ, hφ⟩ := exists_polarVec_eq w
  rw [hw] at hφ
  have hcos_sub : Real.cos (θ - φ) = 0 := by
    have h0 := huw
    rw [hθ, hφ, inner_polarVec] at h0
    linarith
  have hsin_sq : Real.sin (θ - φ) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (θ - φ); nlinarith
  obtain ⟨ψ, hψ⟩ := exists_polarVec_eq v
  rw [hψ, hθ, hφ, inner_polarVec, inner_polarVec, norm_polarVec_of_nonneg (norm_nonneg v)]
  have h1 : Real.cos (φ - ψ) ^ 2 = Real.sin (θ - ψ) ^ 2 := by
    have hangle : φ - ψ = (θ - ψ) - (θ - φ) := by ring
    rw [hangle, Real.cos_sub, hcos_sub]
    ring_nf
    nlinarith [hsin_sq, sq_nonneg (Real.sin (θ - ψ))]
  have h2 := Real.cos_sq_add_sin_sq (θ - ψ)
  nlinarith [sq_nonneg ‖v‖, h1, h2]

/-- Action of an orthogonal map `O : PlaneIsometry` on `polarVec r φ`: there exist an angle offset
`θ₀` and sign `s ∈ {1, -1}` such that `O (polarVec r φ) = polarVec r (θ₀ + s * φ)` for all
`r, φ : ℝ`. -/
public lemma planeIsometry_polarVec (O : PlaneIsometry) :
    ∃ (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ r φ : ℝ, O (polarVec r φ) = polarVec r (θ₀ + s * φ) := by
  have he : ‖O eastVec‖ = 1 := by rw [O.norm_map, norm_eastVec]
  have hn : ‖O northVec‖ = 1 := by rw [O.norm_map, norm_northVec]
  have hperp : inner ℝ (O eastVec) (O northVec) = 0 := by
    rw [O.inner_map_map, inner_eastVec_northVec]
  obtain ⟨θ₀, hθ₀⟩ := exists_polarVec_eq (O eastVec)
  rw [he] at hθ₀
  obtain ⟨φ₀, hφ₀⟩ := exists_polarVec_eq (O northVec)
  rw [hn] at hφ₀
  have hcos_sub : Real.cos (φ₀ - θ₀) = 0 := by
    have h0 := hperp
    rw [hθ₀, hφ₀, inner_polarVec] at h0
    have hneg : Real.cos (φ₀ - θ₀) = Real.cos (θ₀ - φ₀) := by
      rw [← Real.cos_neg]; ring_nf
    linarith
  have hsin_sq : Real.sin (φ₀ - θ₀) ^ 2 = 1 := by
    have := Real.sin_sq_add_cos_sq (φ₀ - θ₀); nlinarith
  rcases sq_eq_one_iff.mp hsin_sq with hpos | hneg
  · refine ⟨θ₀, 1, Or.inl rfl, fun r φ ↦ ?_⟩
    have hc : Real.cos φ₀ = -Real.sin θ₀ := by
      have h1 : Real.cos φ₀ = Real.cos ((φ₀ - θ₀) + θ₀) := by ring_nf
      rw [h1, Real.cos_add, hcos_sub, hpos]; ring
    have hs : Real.sin φ₀ = Real.cos θ₀ := by
      have h1 : Real.sin φ₀ = Real.sin ((φ₀ - θ₀) + θ₀) := by ring_nf
      rw [h1, Real.sin_add, hcos_sub, hpos]; ring
    have hOn : O northVec = (-Real.sin θ₀) • eastVec + (Real.cos θ₀) • northVec := by
      rw [hφ₀]; simp [polarVec, hc, hs]
    have hOe : O eastVec = (Real.cos θ₀) • eastVec + (Real.sin θ₀) • northVec := by
      rw [hθ₀]; simp [polarVec]
    unfold polarVec
    rw [map_add, map_smul, map_smul, hOe, hOn]
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eastVec_apply, northVec_apply,
        ↓reduceIte, Fin.zero_eta, Fin.isValue, zero_ne_one, one_mul, Real.cos_add]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eastVec_apply, northVec_apply,
        ↓reduceIte, Fin.mk_one, Fin.isValue, one_ne_zero, one_mul, Real.sin_add]
      ring
  · refine ⟨θ₀, -1, Or.inr rfl, fun r φ ↦ ?_⟩
    have hc : Real.cos φ₀ = Real.sin θ₀ := by
      have h1 : Real.cos φ₀ = Real.cos ((φ₀ - θ₀) + θ₀) := by ring_nf
      rw [h1, Real.cos_add, hcos_sub, hneg]; ring
    have hs : Real.sin φ₀ = -Real.cos θ₀ := by
      have h1 : Real.sin φ₀ = Real.sin ((φ₀ - θ₀) + θ₀) := by ring_nf
      rw [h1, Real.sin_add, hcos_sub, hneg]; ring
    have hOn : O northVec = (Real.sin θ₀) • eastVec + (-Real.cos θ₀) • northVec := by
      rw [hφ₀]; simp [polarVec, hc, hs]
    have hOe : O eastVec = (Real.cos θ₀) • eastVec + (Real.sin θ₀) • northVec := by
      rw [hθ₀]; simp [polarVec]
    unfold polarVec
    rw [map_add, map_smul, map_smul, hOe, hOn]
    ext i
    fin_cases i
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eastVec_apply, northVec_apply,
        ↓reduceIte, Fin.zero_eta, Fin.isValue, zero_ne_one, neg_mul, one_mul, ← sub_eq_add_neg,
        Real.cos_sub]
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eastVec_apply, northVec_apply,
        ↓reduceIte, Fin.mk_one, Fin.isValue, one_ne_zero, neg_mul, one_mul, ← sub_eq_add_neg,
        Real.sin_sub]
      ring

/-- Any continuous angle sweep `φ : ℝ → ℝ` on `[a, b]` covering length at least `2π` hits any
target angle `ψ` modulo `2π` at some point `t ∈ [a, b]`. -/
public lemma exists_angle_hit_of_sweep {φ : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn φ (Set.Icc a b))
    (hsweep : 2 * Real.pi ≤ |φ b - φ a|) (ψ : ℝ) :
    ∃ t ∈ Set.Icc a b, ∃ k : ℤ, φ t = ψ + k * (2 * Real.pi) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  rcases le_total (φ a) (φ b) with hle | hge
  · have hlen : 2 * Real.pi ≤ φ b - φ a := by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hsweep
    let k : ℤ := ⌈(φ a - ψ) / (2 * Real.pi)⌉
    have hk_ge : (φ a - ψ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
    have hk_lt : (k : ℝ) < (φ a - ψ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have htarget_ge : φ a ≤ ψ + (k : ℝ) * (2 * Real.pi) := by
      have := (div_le_iff₀ h2pi_pos).mp hk_ge
      linarith
    have htarget_le : ψ + (k : ℝ) * (2 * Real.pi) ≤ φ b := by
      have h1 : (k : ℝ) * (2 * Real.pi) < ((φ a - ψ) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right hk_lt h2pi_pos
      have h2 : ((φ a - ψ) / (2 * Real.pi) + 1) * (2 * Real.pi) = φ a - ψ + 2 * Real.pi := by
        field_simp
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hcont ⟨htarget_ge, htarget_le⟩
    exact ⟨t, ht, k, hft⟩
  · have hlen : 2 * Real.pi ≤ φ a - φ b := by
      rw [abs_of_nonpos (sub_nonpos.mpr hge)] at hsweep; linarith
    let k : ℤ := ⌈(φ b - ψ) / (2 * Real.pi)⌉
    have hk_ge : (φ b - ψ) / (2 * Real.pi) ≤ (k : ℝ) := Int.le_ceil _
    have hk_lt : (k : ℝ) < (φ b - ψ) / (2 * Real.pi) + 1 := Int.ceil_lt_add_one _
    have htarget_ge : φ b ≤ ψ + (k : ℝ) * (2 * Real.pi) := by
      have := (div_le_iff₀ h2pi_pos).mp hk_ge
      linarith
    have htarget_le : ψ + (k : ℝ) * (2 * Real.pi) ≤ φ a := by
      have h1 : (k : ℝ) * (2 * Real.pi) < ((φ b - ψ) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right hk_lt h2pi_pos
      have h2 : ((φ b - ψ) / (2 * Real.pi) + 1) * (2 * Real.pi) = φ b - ψ + 2 * Real.pi := by
        field_simp
      linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' hab hcont ⟨htarget_ge, htarget_le⟩
    exact ⟨t, ht, k, hft⟩

/-- Continuity of any real-Lipschitz map on a set. -/
public lemma continuousOn_of_dist_le {f : ℝ → Plane} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ t ∈ s, ∀ t' ∈ s, dist (f t) (f t') ≤ L * |t - t'|) :
    ContinuousOn f s := by
  have hlw : LipschitzOnWith (Real.toNNReal L) f s := by
    intro t ht t' ht'
    rw [edist_dist, edist_dist]
    have h1 : ENNReal.ofReal (dist (f t) (f t')) ≤ ENNReal.ofReal (L * |t - t'|) :=
      ENNReal.ofReal_le_ofReal (hlip t ht t' ht')
    rw [ENNReal.ofReal_mul hL] at h1
    simpa [Real.dist_eq, ENNReal.ofReal] using h1
  exact hlw.continuousOn

/-- Glue a Lipschitz bound across a split point `c ∈ [a, b]`. -/
public lemma dist_le_of_split {f : ℝ → Plane} {a c b L : ℝ}
    (hl : ∀ t ∈ Set.Icc a c, ∀ t' ∈ Set.Icc a c, dist (f t) (f t') ≤ L * |t - t'|)
    (hr : ∀ t ∈ Set.Icc c b, ∀ t' ∈ Set.Icc c b, dist (f t) (f t') ≤ L * |t - t'|) :
    ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, dist (f t) (f t') ≤ L * |t - t'| := by
  intro t ht t' ht'
  rcases le_total t c with htc | hct
  · rcases le_total t' c with ht'c | hct'
    · exact hl t ⟨ht.1, htc⟩ t' ⟨ht'.1, ht'c⟩
    · calc dist (f t) (f t')
          ≤ dist (f t) (f c) + dist (f c) (f t') := dist_triangle _ _ _
        _ ≤ L * |t - c| + L * |c - t'| :=
            add_le_add (hl t ⟨ht.1, htc⟩ c ⟨ht.1.trans htc, le_rfl⟩)
              (hr c ⟨le_rfl, hct'.trans ht'.2⟩ t' ⟨hct', ht'.2⟩)
        _ = L * (c - t) + L * (t' - c) := by
            rw [abs_of_nonpos (sub_nonpos.mpr htc), abs_of_nonpos (sub_nonpos.mpr hct')]
            ring
        _ = L * (t' - t) := by ring
        _ = L * |t - t'| := by
            rw [abs_of_nonpos (sub_nonpos.mpr (htc.trans hct'))]; ring
  · rcases le_total t' c with ht'c | hct'
    · calc dist (f t) (f t')
          ≤ dist (f t) (f c) + dist (f c) (f t') := dist_triangle _ _ _
        _ ≤ L * |t - c| + L * |c - t'| :=
            add_le_add (hr t ⟨hct, ht.2⟩ c ⟨le_rfl, hct.trans ht.2⟩)
              (hl c ⟨ht'.1.trans ht'c, le_rfl⟩ t' ⟨ht'.1, ht'c⟩)
        _ = L * (t - c) + L * (c - t') := by
            rw [abs_of_nonneg (sub_nonneg.mpr hct), abs_of_nonneg (sub_nonneg.mpr ht'c)]
        _ = L * (t - t') := by ring
        _ = L * |t - t'| := by
            rw [abs_of_nonneg (sub_nonneg.mpr (ht'c.trans hct))]
    · exact hr t ⟨hct, ht.2⟩ t' ⟨hct', ht'.2⟩

/-- Straight-line motion from `p` to `q` over `[t₀, t₁]` (constant `p` before `t₀`, constant `q`
after `t₁`). -/
public noncomputable def segTraj (p q : Plane) (t₀ t₁ t : ℝ) : Plane :=
  if t ≤ t₀ then p
  else if t₁ ≤ t then q
  else p + ((t - t₀) / (t₁ - t₀)) • (q - p)

/-- Value of `segTraj` at or before `t₀`. -/
public lemma segTraj_of_le {p q : Plane} {t₀ t₁ t : ℝ} (ht : t ≤ t₀) :
    segTraj p q t₀ t₁ t = p := by
  simp [segTraj, ht]

/-- Value of `segTraj` at or after `t₁` when `t₀ < t₁`. -/
public lemma segTraj_of_ge {p q : Plane} {t₀ t₁ t : ℝ} (h01 : t₀ < t₁) (ht : t₁ ≤ t) :
    segTraj p q t₀ t₁ t = q := by
  have hnot : ¬ t ≤ t₀ := not_le.mpr (lt_of_lt_of_le h01 ht)
  simp [segTraj, hnot, ht]

/-- Value of `segTraj` at `t₁` when `t₀ ≤ t₁` and `t₀ = t₁ → p = q`. -/
public lemma segTraj_right {p q : Plane} {t₀ t₁ : ℝ} (h01 : t₀ ≤ t₁) (heq : t₀ = t₁ → p = q) :
    segTraj p q t₀ t₁ t₁ = q := by
  rcases eq_or_lt_of_le h01 with rfl | hlt
  · simp [segTraj, heq rfl]
  · exact segTraj_of_ge hlt le_rfl

/-- Lipschitz bound for `segTraj`: if `dist p q ≤ v * (t₁ - t₀)` and `0 ≤ v`, then `segTraj`
is globally `v`-Lipschitz on all of `ℝ`. -/
public lemma segTraj_lip {p q : Plane} {t₀ t₁ v : ℝ} (hv : 0 ≤ v) (h01 : t₀ ≤ t₁)
    (hd : dist p q ≤ v * (t₁ - t₀)) :
    ∀ t t' : ℝ, dist (segTraj p q t₀ t₁ t) (segTraj p q t₀ t₁ t') ≤ v * |t - t'| := by
  rcases eq_or_lt_of_le h01 with rfl | hlt
  · have hpq : p = q := dist_le_zero.mp (by simpa using hd)
    intro t t'
    have hconst : ∀ s, segTraj p q t₀ t₀ s = p := fun s ↦ by
      unfold segTraj; split_ifs <;> simp [hpq]
    rw [hconst t, hconst t', dist_self]
    exact mul_nonneg hv (abs_nonneg _)
  · have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
    let clamp : ℝ → ℝ := fun s ↦ max 0 (min 1 ((s - t₀) / (t₁ - t₀)))
    have hseg_eq : ∀ s, segTraj p q t₀ t₁ s = p + clamp s • (q - p) := by
      intro s
      unfold segTraj
      split_ifs with h1 h2
      · have hc : clamp s = 0 := by
          have : (s - t₀) / (t₁ - t₀) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
          simp [clamp, min_eq_right (this.trans zero_le_one), max_eq_left this]
        simp [hc]
      · have hc : clamp s = 1 := by
          have : 1 ≤ (s - t₀) / (t₁ - t₀) := (one_le_div hpos).mpr (by linarith)
          simp [clamp, min_eq_left this]
        simp [hc]
      · have h0 : 0 ≤ (s - t₀) / (t₁ - t₀) := div_nonneg (by linarith) hpos.le
        have h1' : (s - t₀) / (t₁ - t₀) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hc : clamp s = (s - t₀) / (t₁ - t₀) := by
          simp [clamp, min_eq_right h1', max_eq_right h0]
        rw [hc]
    intro t t'
    rw [hseg_eq t, hseg_eq t', dist_eq_norm]
    have hsub : p + clamp t • (q - p) - (p + clamp t' • (q - p)) =
        (clamp t - clamp t') • (q - p) := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm, dist_comm]
    have hclamp_lip : |clamp t - clamp t'| ≤ |t - t'| / (t₁ - t₀) := by
      have h1 : |clamp t - clamp t'| ≤
          |(t - t₀) / (t₁ - t₀) - (t' - t₀) / (t₁ - t₀)| := by
        dsimp only [clamp]
        have hm1 : |max 0 (min 1 ((t - t₀) / (t₁ - t₀))) -
            max 0 (min 1 ((t' - t₀) / (t₁ - t₀)))| ≤
            |min 1 ((t - t₀) / (t₁ - t₀)) - min 1 ((t' - t₀) / (t₁ - t₀))| := by
          simpa using abs_max_sub_max_le_max (0 : ℝ) (min 1 ((t - t₀) / (t₁ - t₀)))
            0 (min 1 ((t' - t₀) / (t₁ - t₀)))
        have hm2 : |min 1 ((t - t₀) / (t₁ - t₀)) - min 1 ((t' - t₀) / (t₁ - t₀))| ≤
            |(t - t₀) / (t₁ - t₀) - (t' - t₀) / (t₁ - t₀)| := by
          simpa using abs_min_sub_min_le_max (1 : ℝ) ((t - t₀) / (t₁ - t₀))
            1 ((t' - t₀) / (t₁ - t₀))
        exact hm1.trans hm2
      have h2 : (t - t₀) / (t₁ - t₀) - (t' - t₀) / (t₁ - t₀) = (t - t') / (t₁ - t₀) := by ring
      rw [h2, abs_div, abs_of_pos hpos] at h1
      exact h1
    calc |clamp t - clamp t'| * dist p q
        ≤ (|t - t'| / (t₁ - t₀)) * (v * (t₁ - t₀)) :=
          mul_le_mul hclamp_lip hd dist_nonneg (div_nonneg (abs_nonneg _) hpos.le)
      _ = v * |t - t'| := by field_simp

/-- Distance from `S` along `segTraj p S 0 (dist p S / v) t` equals `dist p S - v * t`
on `[0, dist p S / v]`. -/
public lemma dist_segTraj_to_source {p S : Plane} {v t : ℝ} (hv : 0 < v)
    (ht0 : 0 ≤ t) (ht1 : t ≤ dist p S / v) :
    dist (segTraj p S 0 (dist p S / v) t) S = dist p S - v * t := by
  by_cases hp : p = S
  · have ht : t = 0 := by
      have : dist p S / v = 0 := by simp [hp]
      linarith
    simp [hp, ht, segTraj]
  · have hd : 0 < dist p S := dist_pos.mpr hp
    have hT : 0 < dist p S / v := div_pos hd hv
    by_cases h0 : t = 0
    · simp [h0, segTraj]
    · by_cases h1 : t = dist p S / v
      · rw [h1, segTraj_of_ge hT le_rfl, dist_self]
        field_simp; ring
      · have ht0' : ¬ t ≤ 0 := not_le.mpr (lt_of_le_of_ne ht0 (Ne.symm h0))
        have ht1' : ¬ dist p S / v ≤ t := not_le.mpr (lt_of_le_of_ne ht1 h1)
        simp only [segTraj, ht0', ht1', ↓reduceIte, sub_zero]
        have hcoef : t / (dist p S / v) = v * t / dist p S := by field_simp
        rw [hcoef, dist_eq_norm]
        have hvec : p + (v * t / dist p S) • (S - p) - S =
            (1 - v * t / dist p S) • (p - S) := by
          rw [sub_smul, one_smul, ← neg_sub p S, smul_neg]
          abel
        rw [hvec, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have hnn : 0 ≤ 1 - v * t / dist p S := by
          rw [sub_nonneg, div_le_one hd]
          have := (le_div_iff₀ hv).mp ht1
          linarith
        rw [abs_of_nonneg hnn]
        field_simp

/-- A differentiable curve `f : ℝ → Plane` whose derivative norm is at most `v` on `[a, b]`
satisfies `dist (f t) (f t') ≤ v * |t - t'|` for all `t, t' ∈ [a, b]`. -/
public lemma dist_le_of_hasDerivAt_norm_le {f f' : ℝ → Plane} {a b v : ℝ} (hv : 0 ≤ v)
    (hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, ‖f' t‖ ≤ v) :
    ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b, dist (f t) (f t') ≤ v * |t - t'| := by
  have hlip : LipschitzOnWith ⟨v, hv⟩ f (Set.Icc a b) := by
    apply Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ)
    · intro x hx
      exact (hderiv x hx).differentiableAt
    · intro x hx
      rw [(hderiv x hx).deriv]
      exact hbound x hx
    · exact convex_Icc a b
  intro t ht t' ht'
  have h1 : dist (f t) (f t') ≤ (⟨v, hv⟩ : NNReal) * dist t t' := hlip.dist_le_mul t ht t' ht'
  simpa [Real.dist_eq] using h1

/-- Derivative of `polarVec (r t) (θ t)`. -/
public lemma hasDerivAt_polarVec {r θ : ℝ → ℝ} {r' θ' t : ℝ}
    (hr : HasDerivAt r r' t) (hθ : HasDerivAt θ θ' t) :
    HasDerivAt (fun s ↦ polarVec (r s) (θ s))
      ((r' * Real.cos (θ t) - r t * Real.sin (θ t) * θ') • eastVec +
       (r' * Real.sin (θ t) + r t * Real.cos (θ t) * θ') • northVec) t := by
  unfold polarVec
  have h1 : HasDerivAt (fun s ↦ r s * Real.cos (θ s))
      (r' * Real.cos (θ t) - r t * Real.sin (θ t) * θ') t := by
    have := hr.mul (hθ.cos)
    convert this using 1
    ring
  have h2 : HasDerivAt (fun s ↦ r s * Real.sin (θ s))
      (r' * Real.sin (θ t) + r t * Real.cos (θ t) * θ') t := by
    have := hr.mul (hθ.sin)
    convert this using 1
    ring
  exact (h1.smul_const eastVec).add (h2.smul_const northVec)

/-- Norm squared of the velocity vector of `polarVec (r t) (θ t)` equals `r'^2 + (r * θ')^2`. -/
public lemma norm_sq_polarVec_deriv (r θ r' θ' : ℝ) :
    ‖(r' * Real.cos θ - r * Real.sin θ * θ') • eastVec +
     (r' * Real.sin θ + r * Real.cos θ * θ') • northVec‖ ^ 2 =
      r' ^ 2 + (r * θ') ^ 2 := by
  rw [norm_sq_linComb]
  have hcs := Real.cos_sq_add_sin_sq θ
  nlinarith [sq_nonneg r', sq_nonneg (r * θ')]

/-- Constant-speed circular motion of radius `R > 0` at speed `v > 0` starting at angle `φ₀`
at time `t₀`. -/
public noncomputable def circleTraj (R v t₀ φ₀ t : ℝ) : Plane :=
  polarVec R (φ₀ + (v / R) * (t - t₀))

/-- Exact `v`-Lipschitz property of `circleTraj R v t₀ φ₀` on `[a, b]`. -/
public lemma circleTraj_lip {R v t₀ φ₀ a b : ℝ} (hR : 0 < R) (hv : 0 < v) :
    ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b,
      dist (circleTraj R v t₀ φ₀ t) (circleTraj R v t₀ φ₀ t') ≤ v * |t - t'| := by
  refine dist_le_of_hasDerivAt_norm_le hv.le (f' := fun t ↦
    (0 * Real.cos (φ₀ + v / R * (t - t₀)) - R * Real.sin (φ₀ + v / R * (t - t₀)) * (v / R)) •
      eastVec +
    (0 * Real.sin (φ₀ + v / R * (t - t₀)) + R * Real.cos (φ₀ + v / R * (t - t₀)) * (v / R)) •
      northVec) ?_ ?_
  · intro t _
    apply hasDerivAt_polarVec (hasDerivAt_const t R)
    have h1 : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    have h2 : HasDerivAt (fun s ↦ v / R * (s - t₀)) (v / R) t := by
      simpa using h1.const_mul (v / R)
    exact h2.const_add φ₀
  · intro t _
    have hsq := norm_sq_polarVec_deriv R (φ₀ + v / R * (t - t₀)) 0 (v / R)
    have hR' : R ≠ 0 := hR.ne'
    have hval : 0 ^ 2 + (R * (v / R)) ^ 2 = v ^ 2 := by field_simp; ring
    rw [hval] at hsq
    nlinarith [norm_nonneg ((0 * Real.cos (φ₀ + v / R * (t - t₀)) -
      R * Real.sin (φ₀ + v / R * (t - t₀)) * (v / R)) • eastVec +
      (0 * Real.sin (φ₀ + v / R * (t - t₀)) +
      R * Real.cos (φ₀ + v / R * (t - t₀)) * (v / R)) • northVec)]

/-- Logarithmic spiral angle on the expanding cone `r(t) = u * (t - t_base)` with exact speed
`v > u`, starting at time `t_hit > t_base` and angle `φ₀`. -/
public noncomputable def spiralAngle (u v t_base t_hit φ₀ t : ℝ) : ℝ :=
  φ₀ + (Real.sqrt (v ^ 2 - u ^ 2) / u) * Real.log ((t - t_base) / (t_hit - t_base))

/-- Position along the cone-tracking logarithmic spiral at time `t`. -/
public noncomputable def spiralTraj (u v t_base t_hit φ₀ t : ℝ) : Plane :=
  polarVec (u * (t - t_base)) (spiralAngle u v t_base t_hit φ₀ t)

/-- At `t = t_hit`, `spiralAngle` equals `φ₀`. -/
public lemma spiralAngle_start {u v t_base t_hit φ₀ : ℝ} (ht : t_base < t_hit) :
    spiralAngle u v t_base t_hit φ₀ t_hit = φ₀ := by
  have hpos : t_hit - t_base ≠ 0 := (sub_pos.mpr ht).ne'
  simp [spiralAngle, div_self hpos]

/-- Exact time `t_end` at which `spiralAngle` has swept `2π` radians from `φ₀`. -/
public noncomputable def spiralEndTime (u v t_base t_hit : ℝ) : ℝ :=
  t_base + (t_hit - t_base) * Real.exp (2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2))

/-- `spiralEndTime` strictly exceeds `t_hit` when `0 < u < v` and `t_base < t_hit`. -/
public lemma spiralEndTime_gt {u v t_base t_hit : ℝ} (hu : 0 < u) (huv : u < v)
    (ht : t_base < t_hit) :
    t_hit < spiralEndTime u v t_base t_hit := by
  unfold spiralEndTime
  have hsq : 0 < v ^ 2 - u ^ 2 := by nlinarith
  have hexp : 1 < Real.exp (2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2)) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  nlinarith

/-- At `t = spiralEndTime`, `spiralAngle` equals `φ₀ + 2π`. -/
public lemma spiralAngle_end {u v t_base t_hit φ₀ : ℝ} (hu : 0 < u) (huv : u < v)
    (ht : t_base < t_hit) :
    spiralAngle u v t_base t_hit φ₀ (spiralEndTime u v t_base t_hit) = φ₀ + 2 * Real.pi := by
  have hsq : 0 < Real.sqrt (v ^ 2 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hdt : t_hit - t_base ≠ 0 := (sub_pos.mpr ht).ne'
  unfold spiralAngle spiralEndTime
  have hdiv : (t_base + (t_hit - t_base) *
      Real.exp (2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2)) - t_base) /
      (t_hit - t_base) = Real.exp (2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2)) := by
    field_simp
    ring
  rw [hdiv, Real.log_exp]
  have hu' : u ≠ 0 := hu.ne'
  have hsq' : Real.sqrt (v ^ 2 - u ^ 2) ≠ 0 := hsq.ne'
  field_simp

/-- Exact `v`-Lipschitz property of `spiralTraj` on any `[a, b]` with `t_base < a` and
`t_base < t_hit`. -/
public lemma spiralTraj_lip {u v t_base t_hit φ₀ a b : ℝ} (hu : 0 < u) (huv : u < v)
    (ht : t_base < t_hit) (ha : t_base < a) :
    ∀ t ∈ Set.Icc a b, ∀ t' ∈ Set.Icc a b,
      dist (spiralTraj u v t_base t_hit φ₀ t) (spiralTraj u v t_base t_hit φ₀ t') ≤
        v * |t - t'| := by
  have hv : 0 < v := lt_trans hu huv
  have hdt_pos : 0 < t_hit - t_base := sub_pos.mpr ht
  let c : ℝ := Real.sqrt (v ^ 2 - u ^ 2) / u
  refine dist_le_of_hasDerivAt_norm_le hv.le (f' := fun t ↦
    (u * Real.cos (spiralAngle u v t_base t_hit φ₀ t) -
      u * (t - t_base) * Real.sin (spiralAngle u v t_base t_hit φ₀ t) * (c / (t - t_base))) •
      eastVec +
    (u * Real.sin (spiralAngle u v t_base t_hit φ₀ t) +
      u * (t - t_base) * Real.cos (spiralAngle u v t_base t_hit φ₀ t) * (c / (t - t_base))) •
      northVec) ?_ ?_
  · intro t htb
    have ht_pos : 0 < t - t_base := sub_pos.mpr (lt_of_lt_of_le ha htb.1)
    have hr : HasDerivAt (fun s ↦ u * (s - t_base)) u t := by
      simpa using ((hasDerivAt_id t).sub_const t_base).const_mul u
    have hθ : HasDerivAt (spiralAngle u v t_base t_hit φ₀) (c / (t - t_base)) t := by
      unfold spiralAngle
      have hdiv : HasDerivAt (fun s ↦ (s - t_base) / (t_hit - t_base))
          (1 / (t_hit - t_base)) t := by
        simpa using ((hasDerivAt_id t).sub_const t_base).div_const (t_hit - t_base)
      have hne : (t - t_base) / (t_hit - t_base) ≠ 0 := (div_pos ht_pos hdt_pos).ne'
      have hlog : HasDerivAt (fun s ↦ Real.log ((s - t_base) / (t_hit - t_base)))
          ((1 / (t_hit - t_base)) / ((t - t_base) / (t_hit - t_base))) t :=
        hdiv.log hne
      have hmul : HasDerivAt (fun s ↦ φ₀ + c * Real.log ((s - t_base) / (t_hit - t_base)))
          (c * ((1 / (t_hit - t_base)) / ((t - t_base) / (t_hit - t_base)))) t :=
        (hlog.const_mul c).const_add φ₀
      have hderiv_eq : c * ((1 / (t_hit - t_base)) / ((t - t_base) / (t_hit - t_base))) =
          c / (t - t_base) := by
        have hdt' : t_hit - t_base ≠ 0 := hdt_pos.ne'
        have ht' : t - t_base ≠ 0 := ht_pos.ne'
        field_simp
      rw [hderiv_eq] at hmul
      exact hmul
    exact hasDerivAt_polarVec hr hθ
  · intro t htb
    have ht_pos : 0 < t - t_base := sub_pos.mpr (lt_of_lt_of_le ha htb.1)
    have hsq := norm_sq_polarVec_deriv (u * (t - t_base)) (spiralAngle u v t_base t_hit φ₀ t)
      u (c / (t - t_base))
    have hprod : u * (t - t_base) * (c / (t - t_base)) = Real.sqrt (v ^ 2 - u ^ 2) := by
      dsimp only [c]
      have hu' : u ≠ 0 := hu.ne'
      have ht' : t - t_base ≠ 0 := ht_pos.ne'
      field_simp
    have hval : u ^ 2 + (u * (t - t_base) * (c / (t - t_base))) ^ 2 = v ^ 2 := by
      rw [hprod, Real.sq_sqrt (by nlinarith)]
      ring
    rw [hval] at hsq
    nlinarith [norm_nonneg ((u * Real.cos (spiralAngle u v t_base t_hit φ₀ t) -
      u * (t - t_base) * Real.sin (spiralAngle u v t_base t_hit φ₀ t) * (c / (t - t_base))) •
      eastVec +
      (u * Real.sin (spiralAngle u v t_base t_hit φ₀ t) +
      u * (t - t_base) * Real.cos (spiralAngle u v t_base t_hit φ₀ t) * (c / (t - t_base))) •
      northVec)]

/-- Collision theorem for `spiralTraj` under arbitrary orthogonal frames `O₁, O₂ : O(2)`:
if robot 1 moves radially outward along `O₁ ((u * (t - t_base)) • eastVec)` and robot 2 executes
`O₂ (spiralTraj u v t_base t_hit φ₀ t)` on `[t_hit, spiralEndTime u v t_base t_hit]`, then
they collide at some `t* ∈ [t_hit, spiralEndTime u v t_base t_hit]`. -/
public lemma exists_spiral_collision {u v t_base t_hit φ₀ : ℝ} (hu : 0 < u) (huv : u < v)
    (ht : t_base < t_hit) (O₁ O₂ : PlaneIsometry) :
    ∃ t ∈ Set.Icc t_hit (spiralEndTime u v t_base t_hit),
      O₂ (spiralTraj u v t_base t_hit φ₀ t) = O₁ ((u * (t - t_base)) • eastVec) := by
  obtain ⟨θ₁, _, _, hO₁⟩ := planeIsometry_polarVec O₁
  obtain ⟨θ₂, s₂, hs₂, hO₂⟩ := planeIsometry_polarVec O₂
  have hle : t_hit ≤ spiralEndTime u v t_base t_hit := (spiralEndTime_gt hu huv ht).le
  let φ : ℝ → ℝ := fun t ↦ θ₂ + s₂ * spiralAngle u v t_base t_hit φ₀ t
  have hcont : ContinuousOn φ (Set.Icc t_hit (spiralEndTime u v t_base t_hit)) := by
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    unfold spiralAngle
    apply ContinuousOn.add continuousOn_const
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.log
    · exact ((continuousOn_id.sub continuousOn_const).div_const _)
    · intro t htb
      have : 0 < t - t_base := sub_pos.mpr (lt_of_lt_of_le ht htb.1)
      exact (div_pos this (sub_pos.mpr ht)).ne'
  have hsweep : 2 * Real.pi ≤ |φ (spiralEndTime u v t_base t_hit) - φ t_hit| := by
    dsimp only [φ]
    rw [spiralAngle_start ht, spiralAngle_end hu huv ht]
    have hdiff : θ₂ + s₂ * (φ₀ + 2 * Real.pi) - (θ₂ + s₂ * φ₀) = s₂ * (2 * Real.pi) := by ring
    rw [hdiff, abs_mul]
    rcases hs₂ with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]
  obtain ⟨t, ht_mem, k, hk⟩ := exists_angle_hit_of_sweep hle hcont hsweep θ₁
  refine ⟨t, ht_mem, ?_⟩
  unfold spiralTraj
  rw [hO₂]
  have h1 : (u * (t - t_base)) • eastVec = polarVec (u * (t - t_base)) 0 := by
    simp [polarVec]
  rw [h1, hO₁, mul_zero, add_zero]
  change polarVec (u * (t - t_base)) (φ t) = polarVec (u * (t - t_base)) θ₁
  rw [hk, polarVec_add_int_mul_two_pi]

/-- Collision theorem for `circleTraj` against any stationary point on the circle of radius `R`
under arbitrary orthogonal frames `O₁, O₂ : O(2)`. -/
public lemma exists_circle_collision {R v t₀ φ₀ : ℝ} (hR : 0 < R) (hv : 0 < v)
    (O₁ O₂ : PlaneIsometry) :
    ∃ t ∈ Set.Icc t₀ (t₀ + 2 * Real.pi * R / v),
      O₂ (circleTraj R v t₀ φ₀ t) = O₁ (R • eastVec) := by
  obtain ⟨θ₁, _, _, hO₁⟩ := planeIsometry_polarVec O₁
  obtain ⟨θ₂, s₂, hs₂, hO₂⟩ := planeIsometry_polarVec O₂
  have hle : t₀ ≤ t₀ + 2 * Real.pi * R / v := by
    have : 0 ≤ 2 * Real.pi * R / v := by positivity
    linarith
  let φ : ℝ → ℝ := fun t ↦ θ₂ + s₂ * (φ₀ + (v / R) * (t - t₀))
  have hcont : ContinuousOn φ (Set.Icc t₀ (t₀ + 2 * Real.pi * R / v)) := by
    fun_prop
  have hsweep : 2 * Real.pi ≤ |φ (t₀ + 2 * Real.pi * R / v) - φ t₀| := by
    dsimp only [φ]
    have hR' : R ≠ 0 := hR.ne'
    have hv' : v ≠ 0 := hv.ne'
    have hdiff : θ₂ + s₂ * (φ₀ + v / R * (t₀ + 2 * Real.pi * R / v - t₀)) -
        (θ₂ + s₂ * (φ₀ + v / R * (t₀ - t₀))) = s₂ * (2 * Real.pi) := by
      field_simp; ring
    rw [hdiff, abs_mul]
    rcases hs₂ with rfl | rfl <;> simp [abs_of_pos Real.pi_pos]
  obtain ⟨t, ht_mem, k, hk⟩ := exists_angle_hit_of_sweep hle hcont hsweep θ₁
  refine ⟨t, ht_mem, ?_⟩
  unfold circleTraj
  rw [hO₂]
  have h1 : R • eastVec = polarVec R 0 := by simp [polarVec]
  rw [h1, hO₁, mul_zero, add_zero]
  change polarVec R (φ t) = polarVec R θ₁
  rw [hk, polarVec_add_int_mul_two_pi]

/-- Rigid-motion equivariance of `segTraj`. -/
public lemma segTraj_transform (Q : PlaneIsometry) (p q S S' : Plane) (t₀ t₁ t : ℝ) :
    segTraj (S' + Q (p - S)) (S' + Q (q - S)) t₀ t₁ t = S' + Q (segTraj p q t₀ t₁ t - S) := by
  unfold segTraj
  split_ifs
  · rfl
  · rfl
  · have hsub : S' + Q (q - S) - (S' + Q (p - S)) = Q (q - p) := by
      rw [add_sub_add_left_eq_sub, ← map_sub]
      congr 1; abel
    rw [hsub, ← map_smul, add_assoc, ← map_add]
    congr 2; abel

/-- Local-frame evaluation of `segTraj p S 0 t₁ t`. -/
public lemma symm_segTraj_to_source (O : PlaneIsometry) (p S : Plane) (t₁ t : ℝ) :
    O.symm (segTraj p S 0 t₁ t - S) = segTraj (O.symm (p - S)) 0 0 t₁ t := by
  unfold segTraj
  split_ifs
  · rfl
  · simp
  · rw [add_sub_right_comm, map_add, map_smul, map_sub, map_sub, zero_sub, neg_sub]

/-- Value of `circleTraj R v t₀ 0` at `t = t₀`. -/
public lemma circleTraj_start (R v t₀ : ℝ) :
    circleTraj R v t₀ 0 t₀ = R • eastVec := by
  simp [circleTraj, polarVec]

/-- Value of `circleTraj R v t₀ 0` after one full revolution `t₀ + 2π R / v`. -/
public lemma circleTraj_end {R v t₀ : ℝ} (hR : 0 < R) (hv : 0 < v) :
    circleTraj R v t₀ 0 (t₀ + 2 * Real.pi * R / v) = R • eastVec := by
  unfold circleTraj
  have hR' : R ≠ 0 := hR.ne'
  have hv' : v ≠ 0 := hv.ne'
  have hang : 0 + v / R * (t₀ + 2 * Real.pi * R / v - t₀) = 0 + 2 * Real.pi := by
    field_simp; ring
  rw [hang, polarVec_add_two_pi]
  simp [polarVec]

/-- Norm of `circleTraj R v t₀ φ₀ t` is `|R|`. -/
public lemma norm_circleTraj (R v t₀ φ₀ t : ℝ) :
    ‖circleTraj R v t₀ φ₀ t‖ = |R| :=
  norm_polarVec R _

/-- Value of `spiralTraj u v t_base t_hit 0` at `t = t_hit`. -/
public lemma spiralTraj_start {u v t_base t_hit : ℝ} (ht : t_base < t_hit) :
    spiralTraj u v t_base t_hit 0 t_hit = (u * (t_hit - t_base)) • eastVec := by
  unfold spiralTraj
  rw [spiralAngle_start ht]
  simp [polarVec]

/-- Value of `spiralTraj u v t_base t_hit 0` at `t = spiralEndTime u v t_base t_hit`. -/
public lemma spiralTraj_end {u v t_base t_hit : ℝ} (hu : 0 < u) (huv : u < v)
    (ht : t_base < t_hit) :
    spiralTraj u v t_base t_hit 0 (spiralEndTime u v t_base t_hit) =
      (u * (spiralEndTime u v t_base t_hit - t_base)) • eastVec := by
  unfold spiralTraj
  rw [spiralAngle_end hu huv ht, polarVec_add_two_pi]
  simp [polarVec]

/-- Norm of `spiralTraj u v t_base t_hit φ₀ t` is `|u * (t - t_base)|`. -/
public lemma norm_spiralTraj (u v t_base t_hit φ₀ t : ℝ) :
    ‖spiralTraj u v t_base t_hit φ₀ t‖ = |u * (t - t_base)| :=
  norm_polarVec _ _

/-- A constant segment `segTraj p p` stays identically at `p`. -/
public lemma segTraj_self (p : Plane) (t₀ t₁ t : ℝ) : segTraj p p t₀ t₁ t = p := by
  unfold segTraj
  split_ifs <;> simp

/-- Explicit formula for `spiralEndTime`. -/
public lemma spiralEndTime_eq (u v t_base t_hit : ℝ) :
    spiralEndTime u v t_base t_hit =
      t_base + (t_hit - t_base) * Real.exp (2 * Real.pi * u / Real.sqrt (v ^ 2 - u ^ 2)) := by
  rfl

end Papers.arxiv_2210_04080
end
