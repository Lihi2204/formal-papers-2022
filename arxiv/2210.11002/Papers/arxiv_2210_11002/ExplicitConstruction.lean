module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Cant, "Contactomorphisms of the
   sphere without translated points", arXiv:2210.11002, https://arxiv.org/abs/2210.11002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11002.FocalProperty
public import Papers.arxiv_2210_11002.UnitaryAction

/-!
# Explicit Möbius Contactomorphisms in `U(n, 1)`

This module formalizes the explicit `U(n, 1)` Möbius contactomorphisms `φ_a` and their smooth
contact isotopy to the identity from Section 4 of Dylan Cant,
*Contactomorphisms of the sphere without translated points*, `arXiv:2210.11002`.

## Main declarations

* `Papers.arxiv_2210_11002.mobiusMatrix`: the explicit `U(n, 1)` hyperbolic/Möbius matrix
  `M_a` for `a > 0` acting on `ℂ × ℂ^n`.
* `Papers.arxiv_2210_11002.mobiusContactomorphism`,
  `Papers.arxiv_2210_11002.mobiusContactomorphism_apply_zero`, and
  `Papers.arxiv_2210_11002.mobiusContactomorphism_apply_ne`: the induced contactomorphism `φ_a`
  on `S^{2n-1}` and its explicit coordinate formulas.
* `Papers.arxiv_2210_11002.mobiusDiffeotopy`: the smooth isotopy from the identity to `φ_a`
  through coorientation-preserving contactomorphisms.
* `Papers.arxiv_2210_11002.mobiusContactomorphism_fix_iff`,
  `Papers.arxiv_2210_11002.scalingFactor_mobiusContactomorphism_poleP`, and
  `Papers.arxiv_2210_11002.scalingFactor_mobiusContactomorphism_poleQ`: fixed-point
  classification `{P, Q}` and scaling factors at `P = (-1, 0, …, 0)` and `Q = (1, 0, …, 0)`.

## Source correspondence

* Section 4, Proposition 5: `mobiusMatrix`,
  `mobiusContactomorphism`, `mobiusContactomorphism_apply_zero`,
  `mobiusContactomorphism_apply_ne`, `mobiusDiffeotopy`,
  `mobiusContactomorphism_fix_iff`, `scalingFactor_mobiusContactomorphism_poleP`,
  `scalingFactor_mobiusContactomorphism_poleQ`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold Papers.arxiv_2210_11002 unitInterval

namespace Papers.arxiv_2210_11002

section MobiusGroup

/-- Forward `ℂ`-linear map of the `(n + 1) × (n + 1)` Möbius matrix `M_a` on `ℂ × ℂ^n`. -/
private def mobiusFwd (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) : IndefSpace n →ₗ[ℂ] IndefSpace n :=
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  let c₁ : ℂ := (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ)
  let c₂ : ℂ := (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ)
  let c₃ : ℂ := (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)
  { toFun := fun u ↦
      (c₁ * u.1 + c₂ * u.2 i₀, u.2 + (c₂ * u.1 + c₃ * u.2 i₀) • e₀)
    map_add' := fun u w ↦ by
      ext
      · change c₁ * (u.1 + w.1) + c₂ * (u.2 i₀ + w.2 i₀) =
          (c₁ * u.1 + c₂ * u.2 i₀) + (c₁ * w.1 + c₂ * w.2 i₀)
        ring
      · change (u.2 _ + w.2 _) + (c₂ * (u.1 + w.1) + c₃ * (u.2 i₀ + w.2 i₀)) * e₀ _ =
          (u.2 _ + (c₂ * u.1 + c₃ * u.2 i₀) * e₀ _) +
          (w.2 _ + (c₂ * w.1 + c₃ * w.2 i₀) * e₀ _)
        ring
    map_smul' := fun r u ↦ by
      ext
      · change c₁ * (r * u.1) + c₂ * (r * u.2 i₀) = r * (c₁ * u.1 + c₂ * u.2 i₀)
        ring
      · change r * u.2 _ + (c₂ * (r * u.1) + c₃ * (r * u.2 i₀)) * e₀ _ =
          r * (u.2 _ + (c₂ * u.1 + c₃ * u.2 i₀) * e₀ _)
        ring }

private theorem mobiusFwd_comp (n : ℕ) [Fact (1 ≤ n)] {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (u : IndefSpace n) :
    mobiusFwd n a (mobiusFwd n b u) = mobiusFwd n (a * b) u := by
  have h1_r : ((1 + a ^ 2) / (2 * a)) * ((1 + b ^ 2) / (2 * b)) +
      ((1 - a ^ 2) / (2 * a)) * ((1 - b ^ 2) / (2 * b)) =
      (1 + (a * b) ^ 2) / (2 * (a * b)) := by
    field_simp [ha, hb]
    ring
  have h2_r : ((1 + a ^ 2) / (2 * a)) * ((1 - b ^ 2) / (2 * b)) +
      ((1 - a ^ 2) / (2 * a)) * (1 + (1 - b) ^ 2 / (2 * b)) =
      (1 - (a * b) ^ 2) / (2 * (a * b)) := by
    field_simp [ha, hb]
    ring
  have h3_r : ((1 - a ^ 2) / (2 * a)) * ((1 + b ^ 2) / (2 * b)) +
      (1 + (1 - a) ^ 2 / (2 * a)) * ((1 - b ^ 2) / (2 * b)) =
      (1 - (a * b) ^ 2) / (2 * (a * b)) := by
    field_simp [ha, hb]
    ring
  have h4_r : ((1 - a ^ 2) / (2 * a)) * ((1 - b ^ 2) / (2 * b)) +
      (1 + (1 - a) ^ 2 / (2 * a)) * (1 + (1 - b) ^ 2 / (2 * b)) =
      1 + (1 - a * b) ^ 2 / (2 * (a * b)) := by
    field_simp [ha, hb]
    ring
  have h1_c : (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) =
      (((1 + (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) := by
    exact_mod_cast h1_r
  have h2_c : (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (1 + (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ)) =
      (((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) := by
    exact_mod_cast h2_r
  have h3_c : (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) +
      (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) =
      (((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) := by
    exact_mod_cast h3_r
  have h4_c : (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) +
      (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) * (1 + (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ)) =
      1 + (((1 - a * b) ^ 2 / (2 * (a * b)) : ℝ) : ℂ) := by
    exact_mod_cast h4_r
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  ext
  · change (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) *
        ((((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
          (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.2 i₀) +
        (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
          (u.2 i₀ + ((((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
            (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ) * u.2 i₀) *
            EuclideanSpace.single i₀ (1 : ℂ) i₀) =
      (((1 + (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.1 +
        (((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.2 i₀
    simp only [PiLp.single_apply, ↓reduceIte, mul_one]
    calc
      (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) *
          ((((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
            (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.2 i₀) +
        (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
          (u.2 i₀ + ((((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
            (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ) * u.2 i₀))
        = ((((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) +
            (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ)) * u.1 +
          ((((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) +
            (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (1 + (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ))) *
            u.2 i₀ := by ring
      _ = (((1 + (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.1 +
            (((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.2 i₀ := by rw [h1_c, h2_c]
  · rename_i j
    by_cases hj : j = i₀
    · subst hj
      change (u.2 i₀ + ((((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
          (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ) * u.2 i₀) *
          EuclideanSpace.single i₀ (1 : ℂ) i₀) +
        ((((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
          ((((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
            (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.2 i₀) +
          (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ) *
            (u.2 i₀ + ((((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
              (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ) * u.2 i₀) *
              EuclideanSpace.single i₀ (1 : ℂ) i₀)) *
          EuclideanSpace.single i₀ (1 : ℂ) i₀ =
        u.2 i₀ + ((((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.1 +
          (((1 - a * b) ^ 2 / (2 * (a * b)) : ℝ) : ℂ) * u.2 i₀) *
          EuclideanSpace.single i₀ (1 : ℂ) i₀
      simp only [PiLp.single_apply, ↓reduceIte, mul_one]
      calc
        u.2 i₀ + ((((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
            (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ) * u.2 i₀) +
          ((((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
            ((((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
              (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.2 i₀) +
            (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ) *
              (u.2 i₀ + ((((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) * u.1 +
                (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ) * u.2 i₀)))
          = ((((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 + b ^ 2) / (2 * b) : ℝ) : ℂ) +
              (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ)) *
              u.1 +
            ((((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * (((1 - b ^ 2) / (2 * b) : ℝ) : ℂ) +
              (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) *
                (1 + (((1 - b) ^ 2 / (2 * b) : ℝ) : ℂ))) * u.2 i₀ := by ring
        _ = (((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.1 +
              (1 + (((1 - a * b) ^ 2 / (2 * (a * b)) : ℝ) : ℂ)) * u.2 i₀ := by rw [h3_c, h4_c]
        _ = u.2 i₀ + ((((1 - (a * b) ^ 2) / (2 * (a * b)) : ℝ) : ℂ) * u.1 +
              (((1 - a * b) ^ 2 / (2 * (a * b)) : ℝ) : ℂ) * u.2 i₀) := by ring
    · change (u.2 j + _ * EuclideanSpace.single i₀ (1 : ℂ) j) +
        _ * EuclideanSpace.single i₀ (1 : ℂ) j =
        u.2 j + _ * EuclideanSpace.single i₀ (1 : ℂ) j
      simp [hj]

private theorem mobiusFwd_one (n : ℕ) [Fact (1 ≤ n)] (u : IndefSpace n) :
    mobiusFwd n 1 u = u := by
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  ext
  · change (((1 + (1 : ℝ) ^ 2) / (2 * 1) : ℝ) : ℂ) * u.1 +
      (((1 - (1 : ℝ) ^ 2) / (2 * 1) : ℝ) : ℂ) * u.2 i₀ = u.1
    norm_num
  · rename_i j
    change u.2 j + ((((1 - (1 : ℝ) ^ 2) / (2 * 1) : ℝ) : ℂ) * u.1 +
      (((1 - (1 : ℝ)) ^ 2 / (2 * 1) : ℝ) : ℂ) * u.2 i₀) *
      EuclideanSpace.single i₀ (1 : ℂ) j = u.2 j
    norm_num

private def mobiusEquiv (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : a ≠ 0) :
    IndefSpace n ≃ₗ[ℂ] IndefSpace n where
  toLinearMap := mobiusFwd n a
  invFun := mobiusFwd n a⁻¹
  left_inv u := by
    change mobiusFwd n a⁻¹ (mobiusFwd n a u) = u
    rw [mobiusFwd_comp n (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, mobiusFwd_one]
  right_inv u := by
    change mobiusFwd n a (mobiusFwd n a⁻¹ u) = u
    rw [mobiusFwd_comp n ha (inv_ne_zero ha), mul_inv_cancel₀ ha, mobiusFwd_one]

/-- The explicit `U(n, 1)` Möbius element `M_a` for `a > 0`. -/
def mobiusMatrix (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) : UnitaryIndef n :=
  UnitaryIndef.ofQuad (mobiusEquiv n a ha.ne') fun u ↦ by
    have ha_ne : a ≠ 0 := ha.ne'
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
    let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
    let c₁ : ℂ := (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ)
    let c₂ : ℂ := (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ)
    let c₃ : ℂ := (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)
    have hc₁_conj : starRingEnd ℂ c₁ = c₁ := Complex.conj_ofReal _
    have hc₂_conj : starRingEnd ℂ c₂ = c₂ := Complex.conj_ofReal _
    have hc₃_conj : starRingEnd ℂ c₃ = c₃ := Complex.conj_ofReal _
    have hcoeff_1_r : -(((1 + a ^ 2) / (2 * a)) * ((1 + a ^ 2) / (2 * a))) +
        ((1 - a ^ 2) / (2 * a)) * ((1 - a ^ 2) / (2 * a)) = -1 := by
      field_simp [ha_ne]
      ring
    have hcoeff_2_r : -(((1 + a ^ 2) / (2 * a)) * ((1 - a ^ 2) / (2 * a))) +
        ((1 - a ^ 2) / (2 * a)) * (1 + (1 - a) ^ 2 / (2 * a)) = 0 := by
      field_simp [ha_ne]
      ring
    have hcoeff_3_r : -(((1 - a ^ 2) / (2 * a)) * ((1 - a ^ 2) / (2 * a))) +
        (1 + (1 - a) ^ 2 / (2 * a)) * (1 + (1 - a) ^ 2 / (2 * a)) = 1 := by
      field_simp [ha_ne]
      ring
    have hcoeff_1 : -(c₁ * c₁) + c₂ * c₂ = -1 := by
      dsimp only [c₁, c₂]
      exact_mod_cast hcoeff_1_r
    have hcoeff_2 : -(c₁ * c₂) + c₂ * (1 + c₃) = 0 := by
      dsimp only [c₁, c₂, c₃]
      exact_mod_cast hcoeff_2_r
    have hcoeff_3 : -(c₂ * c₂) + (1 + c₃) * (1 + c₃) = 1 := by
      dsimp only [c₂, c₃]
      exact_mod_cast hcoeff_3_r
    have he₀_norm : inner ℂ e₀ e₀ = 1 := by
      simp [e₀]
    have he₀_u : inner ℂ e₀ u.2 = u.2 i₀ := by
      simp [e₀, EuclideanSpace.inner_single_left]
    have hu_e₀ : inner ℂ u.2 e₀ = starRingEnd ℂ (u.2 i₀) := by
      rw [← inner_conj_symm, he₀_u]
    let d : ℂ := c₂ * u.1 + c₃ * u.2 i₀
    have hsnd_inner : inner ℂ (u.2 + d • e₀) (u.2 + d • e₀) =
        inner ℂ u.2 u.2 + starRingEnd ℂ d * u.2 i₀ + d * starRingEnd ℂ (u.2 i₀) +
          starRingEnd ℂ d * d := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, he₀_u, hu_e₀, he₀_norm]
      ring
    have heq_quad : indefQuad n ((mobiusEquiv n a ha.ne') u) =
        (-(starRingEnd ℂ (c₁ * u.1 + c₂ * u.2 i₀) * (c₁ * u.1 + c₂ * u.2 i₀)) +
          inner ℂ (u.2 + d • e₀) (u.2 + d • e₀)).re := by
      simp only [indefQuad_def, mobiusEquiv, mobiusFwd, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, c₁, c₂, c₃, d, e₀, i₀, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq, inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.neg_re]
      norm_cast
    have hquad_u : indefQuad n u =
        (-(starRingEnd ℂ u.1 * u.1) + inner ℂ u.2 u.2).re := by
      simp only [indefQuad_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        inner_self_eq_norm_sq_to_K, Complex.add_re, Complex.neg_re]
      norm_cast
    have hcoeff_3' : -(c₂ * c₂) + (2 * c₃ + c₃ * c₃) = 0 := by linear_combination hcoeff_3
    rw [heq_quad, hquad_u]
    congr 1
    rw [hsnd_inner]
    simp only [d, map_add, map_mul, hc₁_conj, hc₂_conj, hc₃_conj]
    calc
      -((c₁ * starRingEnd ℂ u.1 + c₂ * starRingEnd ℂ (u.2 i₀)) * (c₁ * u.1 + c₂ * u.2 i₀)) +
          (inner ℂ u.2 u.2 + (c₂ * starRingEnd ℂ u.1 + c₃ * starRingEnd ℂ (u.2 i₀)) * u.2 i₀ +
            (c₂ * u.1 + c₃ * u.2 i₀) * starRingEnd ℂ (u.2 i₀) +
            (c₂ * starRingEnd ℂ u.1 + c₃ * starRingEnd ℂ (u.2 i₀)) *
              (c₂ * u.1 + c₃ * u.2 i₀))
        = (-(c₁ * c₁) + c₂ * c₂) * (starRingEnd ℂ u.1 * u.1) +
            (-(c₁ * c₂) + c₂ * (1 + c₃)) * (starRingEnd ℂ u.1 * u.2 i₀ +
              u.1 * starRingEnd ℂ (u.2 i₀)) +
            (-(c₂ * c₂) + (2 * c₃ + c₃ * c₃)) * (starRingEnd ℂ (u.2 i₀) * u.2 i₀) +
            inner ℂ u.2 u.2 := by ring
      _ = -(starRingEnd ℂ u.1 * u.1) + inner ℂ u.2 u.2 := by
          rw [hcoeff_1, hcoeff_2, hcoeff_3']
          ring

/-- First coordinate of `M_a(u)`. -/
theorem mobiusMatrix_apply_fst (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) (u : IndefSpace n) :
    ((mobiusMatrix n a ha).toLinearEquiv u).1 =
      (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * u.1 +
        (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
          u.2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ := by
  simp only [mobiusMatrix, UnitaryIndef.toLinearEquiv_ofQuad, mobiusEquiv, mobiusFwd,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]

/-- Leading spatial coordinate of `M_a(u)`. -/
theorem mobiusMatrix_apply_snd_zero (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a)
    (u : IndefSpace n) :
    ((mobiusMatrix n a ha).toLinearEquiv u).2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ =
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * u.1 +
        (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) *
          u.2 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ := by
  have hr : 1 + (1 - a) ^ 2 / (2 * a) = (1 + a ^ 2) / (2 * a) := by
    field_simp [ha.ne']
    ring
  have hc : 1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ) = (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) := by
    exact_mod_cast hr
  simp only [mobiusMatrix, UnitaryIndef.toLinearEquiv_ofQuad, mobiusEquiv, mobiusFwd,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one]
  calc
    u.2 ⟨0, _⟩ + ((((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * u.1 +
        (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ) * u.2 ⟨0, _⟩)
      = (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * u.1 +
          (1 + (((1 - a) ^ 2 / (2 * a) : ℝ) : ℂ)) * u.2 ⟨0, _⟩ := by ring
    _ = (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * u.1 +
          (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * u.2 ⟨0, _⟩ := by rw [hc]

/-- Transverse spatial coordinates (`j ≠ 0`) of `M_a(u)` are unchanged. -/
theorem mobiusMatrix_apply_snd_ne (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a)
    (u : IndefSpace n) {j : Fin n}
    (hj : j ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩) :
    ((mobiusMatrix n a ha).toLinearEquiv u).2 j = u.2 j := by
  simp only [mobiusMatrix, UnitaryIndef.toLinearEquiv_ofQuad, mobiusEquiv, mobiusFwd,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.smul_apply,
    PiLp.single_apply, hj, ↓reduceIte, smul_zero, add_zero]

/-- `M_1 = I`. -/
theorem mobiusMatrix_one (n : ℕ) [Fact (1 ≤ n)] :
    mobiusMatrix n 1 zero_lt_one = UnitaryIndef.refl n := by
  apply UnitaryIndef.ext
  exact LinearEquiv.ext fun u ↦ mobiusFwd_one n u

/-- Group law `M_a ∘ M_b = M_{ab}` for `a, b > 0`. -/
theorem mobiusMatrix_comp (n : ℕ) [Fact (1 ≤ n)] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (mobiusMatrix n a ha).comp (mobiusMatrix n b hb) =
      mobiusMatrix n (a * b) (mul_pos ha hb) := by
  apply UnitaryIndef.ext
  exact LinearEquiv.ext fun u ↦ mobiusFwd_comp n ha.ne' hb.ne' u

/-- Inverse law `M_a⁻¹ = M_{a⁻¹}` for `a > 0`. -/
theorem mobiusMatrix_symm (n : ℕ) [Fact (1 ≤ n)] {a : ℝ} (ha : 0 < a) :
    (mobiusMatrix n a ha).symm = mobiusMatrix n a⁻¹ (inv_pos.mpr ha) := by
  apply UnitaryIndef.ext
  exact LinearEquiv.ext fun _ ↦ rfl

end MobiusGroup

section ExplicitContactomorphism

/-- The explicit Möbius contactomorphism `φ_a : S^{2n-1} ≃ₘ S^{2n-1}` induced by `M_a` for
`a > 0`. -/
def mobiusContactomorphism (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) :
    StdSphere n ≃ₘ⟮𝓡 (2 * n - 1), 𝓡 (2 * n - 1)⟯ StdSphere n :=
  (mobiusMatrix n a ha).toSphereDiffeomorph n

/-- `φ_a` is a coorientation-preserving contactomorphism of `(S^{2n-1}, α_{\mathrm{std}})`. -/
theorem preservesCoorientation_mobiusContactomorphism (n : ℕ) [Fact (1 ≤ n)]
    (a : ℝ) (ha : 0 < a) :
    (mobiusContactomorphism n a ha).PreservesCoorientation
      (stdSphereContactForm n) (stdSphereContactForm n) :=
  (mobiusMatrix n a ha).preservesCoorientation n

/-- Nonvanishing of the Möbius denominator `(1 - a²) z₁ + (1 + a²)` on `S^{2n-1}` for `a > 0`. -/
theorem mobiusDenom_ne_zero (n : ℕ) [Fact (1 ≤ n)] {a : ℝ} (ha : 0 < a) (z : StdSphere n) :
    (((1 - a ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n))
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ +
      ((1 + a ^ 2 : ℝ) : ℂ)) ≠ 0 := by
  have ha2_c : (((2 * a : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos ha).ne'
  have hfst := (mobiusMatrix n a ha).apply_liftVec_fst_ne_zero (norm_eq_of_mem_sphere z)
  rw [mobiusMatrix_apply_fst] at hfst
  intro hzero
  apply hfst
  have h1 : (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
        (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ =
      (((1 - a ^ 2 : ℝ) : ℂ) *
        (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ +
        ((1 + a ^ 2 : ℝ) : ℂ)) / ((2 * a : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, mul_one]
    field_simp [ha2_c]
    ring
  change (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
        (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ = 0
  rw [h1, hzero, zero_div]

/-- First coordinate formula of `φ_a(z)`:
`φ_a(z)_1 = ((1 + a²) z_1 + (1 - a²)) / ((1 - a²) z_1 + (1 + a²))`. -/
theorem mobiusContactomorphism_apply_zero (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a)
    (z : StdSphere n) :
    (mobiusContactomorphism n a ha z : EuclideanSpace ℂ (Fin n))
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ =
      (((1 + a ^ 2 : ℝ) : ℂ) *
          (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ +
        ((1 - a ^ 2 : ℝ) : ℂ)) /
      (((1 - a ^ 2 : ℝ) : ℂ) *
          (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ +
        ((1 + a ^ 2 : ℝ) : ℂ)) := by
  have ha2_c : (2 : ℂ) * (a : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos ha).ne'
  change (((mobiusMatrix n a ha).toLinearEquiv
        (UnitaryIndef.liftVec (z : EuclideanSpace ℂ (Fin n)))).1)⁻¹ *
      ((mobiusMatrix n a ha).toLinearEquiv
        (UnitaryIndef.liftVec (z : EuclideanSpace ℂ (Fin n)))).2
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ = _
  rw [mobiusMatrix_apply_fst, mobiusMatrix_apply_snd_zero]
  set z₀ : ℂ := (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  have hden_fac : (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * z₀ =
      (2 * (a : ℂ))⁻¹ *
        ((((1 - a ^ 2 : ℝ) : ℂ) * z₀ + ((1 + a ^ 2 : ℝ) : ℂ))) := by
    push_cast
    field_simp [ha2_c]
    ring
  have hnum_fac : (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * z₀ =
      (2 * (a : ℂ))⁻¹ *
        ((((1 + a ^ 2 : ℝ) : ℂ) * z₀ + ((1 - a ^ 2 : ℝ) : ℂ))) := by
    push_cast
    field_simp [ha2_c]
    ring
  change ((((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * z₀)⁻¹ *
    ((((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * z₀) = _
  rw [hden_fac, hnum_fac, mul_inv, inv_inv, div_eq_inv_mul]
  field_simp [ha2_c]
  exact mul_div_mul_left _ _ (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0)

/-- Transverse coordinate formula of `φ_a(z)`:
`φ_a(z)_j = 2a z_j / ((1 - a²) z_1 + (1 + a²))` for `j ≠ 0`. -/
theorem mobiusContactomorphism_apply_ne (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a)
    (z : StdSphere n) {j : Fin n}
    (hj : j ≠ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩) :
    (mobiusContactomorphism n a ha z : EuclideanSpace ℂ (Fin n)) j =
      ((2 * a : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) j /
      (((1 - a ^ 2 : ℝ) : ℂ) *
          (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩ +
        ((1 + a ^ 2 : ℝ) : ℂ)) := by
  have ha2_c : (2 : ℂ) * (a : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos ha).ne'
  change (((mobiusMatrix n a ha).toLinearEquiv
        (UnitaryIndef.liftVec (z : EuclideanSpace ℂ (Fin n)))).1)⁻¹ *
      ((mobiusMatrix n a ha).toLinearEquiv
        (UnitaryIndef.liftVec (z : EuclideanSpace ℂ (Fin n)))).2 j = _
  rw [mobiusMatrix_apply_fst, mobiusMatrix_apply_snd_ne _ _ _ _ hj]
  set z₀ : ℂ := (z : EuclideanSpace ℂ (Fin n)) ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  have hden_fac : (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * z₀ =
      (2 * (a : ℂ))⁻¹ *
        ((((1 - a ^ 2 : ℝ) : ℂ) * z₀ + ((1 + a ^ 2 : ℝ) : ℂ))) := by
    push_cast
    field_simp [ha2_c]
    ring
  change ((((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) * z₀)⁻¹ *
    (z : EuclideanSpace ℂ (Fin n)) j = _
  rw [hden_fac, mul_inv, inv_inv, div_eq_inv_mul]
  push_cast
  ring

/-- `φ_1 = id`. -/
theorem mobiusContactomorphism_one (n : ℕ) [Fact (1 ≤ n)] :
    mobiusContactomorphism n 1 zero_lt_one = Diffeomorph.refl (𝓡 (2 * n - 1)) (StdSphere n) ∞ := by
  rw [mobiusContactomorphism, mobiusMatrix_one, UnitaryIndef.toSphereDiffeomorph_refl]

/-- Composition law `φ_a ∘ φ_b = φ_{ab}`. -/
theorem mobiusContactomorphism_trans (n : ℕ) [Fact (1 ≤ n)] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (mobiusContactomorphism n b hb).trans (mobiusContactomorphism n a ha) =
      mobiusContactomorphism n (a * b) (mul_pos ha hb) := by
  rw [mobiusContactomorphism, mobiusContactomorphism, ← UnitaryIndef.toSphereDiffeomorph_comp,
    mobiusMatrix_comp, mobiusContactomorphism]

/-- Iterate formula `φ_a^[k] = φ_{a^k}` for every `k : ℕ`. -/
theorem mobiusContactomorphism_iterate (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) (k : ℕ) :
    (mobiusContactomorphism n a ha)^[k] = mobiusContactomorphism n (a ^ k) (pow_pos ha k) := by
  induction k with
  | zero =>
    ext z : 1
    simp [mobiusContactomorphism_one]
  | succ k ih =>
    ext z : 1
    rw [Function.iterate_succ', Function.comp_apply, ih]
    have hcomp := DFunLike.congr_fun
      (mobiusContactomorphism_trans n ha (pow_pos ha k)) z
    simpa [Diffeomorph.coe_trans, pow_succ'] using hcomp

/-- Smoothness of `(t, z) ↦ φ_{b(t)}(z)` for any smooth positive curve `b : ℝ → ℝ`. -/
private theorem contMDiff_mobiusCurve (n : ℕ) [Fact (1 ≤ n)] (b : ℝ → ℝ)
    (hb_diff : ContDiff ℝ ∞ b) (hb_pos : ∀ t : ℝ, 0 < b t) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) (𝓡 (2 * n - 1)) ∞
      (fun p : I × StdSphere n ↦ mobiusContactomorphism n (b p.1) (hb_pos p.1) p.2) := by
  refine ContMDiff.codRestrict_sphere ?_ _
  let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  let e₀ : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single i₀ 1
  let D : I × StdSphere n → ℂ := fun p ↦
    (((1 - (b p.1) ^ 2 : ℝ) : ℂ) * (p.2 : EuclideanSpace ℂ (Fin n)) i₀ +
      ((1 + (b p.1) ^ 2 : ℝ) : ℂ))
  let N : I × StdSphere n → EuclideanSpace ℂ (Fin n) := fun p ↦
    ((2 * b p.1 : ℝ) : ℂ) • (p.2 : EuclideanSpace ℂ (Fin n)) +
      ((((1 - b p.1) ^ 2 : ℝ) : ℂ) * (p.2 : EuclideanSpace ℂ (Fin n)) i₀ +
        ((1 - (b p.1) ^ 2 : ℝ) : ℂ)) • e₀
  have heq : (fun p : I × StdSphere n ↦
      (mobiusContactomorphism n (b p.1) (hb_pos p.1) p.2 : EuclideanSpace ℂ (Fin n))) =
      fun p ↦ (D p)⁻¹ • N p := by
    funext p
    have hden : D p ≠ 0 := mobiusDenom_ne_zero n (hb_pos p.1) p.2
    ext j
    by_cases hj : j = i₀
    · subst hj
      rw [mobiusContactomorphism_apply_zero]
      have h2_r : 2 * b p.1 + (1 - b p.1) ^ 2 = 1 + (b p.1) ^ 2 := by ring
      have h2_c : ((2 * b p.1 : ℝ) : ℂ) + (((1 - b p.1) ^ 2 : ℝ) : ℂ) =
          (((1 + (b p.1) ^ 2 : ℝ) : ℂ)) := by exact_mod_cast h2_r
      simp only [N, D, i₀, e₀, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, ↓reduceIte,
        smul_eq_mul, mul_one, div_eq_inv_mul]
      congr 1
      calc
        (((1 + (b p.1) ^ 2 : ℝ) : ℂ) * (p.2 : EuclideanSpace ℂ (Fin n)) ⟨0, _⟩ +
            ((1 - (b p.1) ^ 2 : ℝ) : ℂ))
          = (((2 * b p.1 : ℝ) : ℂ) + (((1 - b p.1) ^ 2 : ℝ) : ℂ)) *
              (p.2 : EuclideanSpace ℂ (Fin n)) ⟨0, _⟩ + ((1 - (b p.1) ^ 2 : ℝ) : ℂ) := by
              rw [h2_c]
        _ = ((2 * b p.1 : ℝ) : ℂ) * (p.2 : EuclideanSpace ℂ (Fin n)) ⟨0, _⟩ +
              ((((1 - b p.1) ^ 2 : ℝ) : ℂ) * (p.2 : EuclideanSpace ℂ (Fin n)) ⟨0, _⟩ +
                ((1 - (b p.1) ^ 2 : ℝ) : ℂ)) := by ring
    · rw [mobiusContactomorphism_apply_ne _ _ _ _ hj]
      simp [N, D, i₀, e₀, hj, div_eq_inv_mul]
  change ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
    (fun p : I × StdSphere n ↦
      (mobiusContactomorphism n (b p.1) (hb_pos p.1) p.2 : EuclideanSpace ℂ (Fin n)))
  rw [heq]
  have ht : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : I × StdSphere n ↦ (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have hb_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : I × StdSphere n ↦ b p.1) :=
    hb_diff.contMDiff.comp ht
  have hz_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1)))
      𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
      (fun p : I × StdSphere n ↦ (p.2 : EuclideanSpace ℂ (Fin n))) :=
    (contMDiff_coe_sphere (n := 2 * n - 1)).comp contMDiff_snd
  have hz0_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞
      (fun p : I × StdSphere n ↦ (p.2 : EuclideanSpace ℂ (Fin n)) i₀) :=
    ((EuclideanSpace.proj i₀).restrictScalars ℝ).contDiff.contMDiff.comp hz_md
  have hofReal : ∀ f : I × StdSphere n → ℝ,
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ (fun p ↦ (f p : ℂ)) := fun f hf ↦
    Complex.ofRealCLM.contDiff.contMDiff.comp hf
  have hmul_r : ∀ f g : I × StdSphere n → ℝ,
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞ f →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞ g →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞ (fun p ↦ f p * g p) := fun f g hf hg ↦
    (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℝ)).contDiff.contMDiff.comp (hf.prodMk_space hg)
  have hmul_c : ∀ f g : I × StdSphere n → ℂ,
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ f →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ g →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ (fun p ↦ f p * g p) := fun f g hf hg ↦
    (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℂ)).contDiff.contMDiff.comp (hf.prodMk_space hg)
  have hsmul_v : ∀ (c : I × StdSphere n → ℂ) (v : I × StdSphere n → EuclideanSpace ℂ (Fin n)),
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ v →
      ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞
        (fun p ↦ c p • v p) := fun c v hc hv ↦
    ((isBoundedBilinearMap_smul (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin n))).contDiff.restrict_scalars
      ℝ).contMDiff.comp (hc.prodMk_space hv)
  have hb2_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : I × StdSphere n ↦ b p.1 ^ 2) := by
    simpa [sq] using hmul_r _ _ hb_md hb_md
  have h1mb2_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : I × StdSphere n ↦ 1 - (b p.1) ^ 2) :=
    contMDiff_const.sub hb2_md
  have h1mb_sq_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞
      (fun p : I × StdSphere n ↦ (1 - b p.1) ^ 2) := by
    have h1mb : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℝ) ∞
        (fun p : I × StdSphere n ↦ 1 - b p.1) :=
      contMDiff_const.sub hb_md
    simpa [sq] using hmul_r _ _ h1mb h1mb
  have hD_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ D :=
    (hmul_c _ _ (hofReal _ h1mb2_md) hz0_md).add
      (hofReal _ (contMDiff_const.add hb2_md))
  have hN_md : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1)))
      𝓘(ℝ, EuclideanSpace ℂ (Fin n)) ∞ N :=
    (hsmul_v _ _ (hofReal _ (hmul_r _ _ contMDiff_const hb_md)) hz_md).add
      (hsmul_v _ _ ((hmul_c _ _ (hofReal _ h1mb_sq_md) hz0_md).add (hofReal _ h1mb2_md))
        contMDiff_const)
  have hD_inv : ContMDiff ((𝓡∂ 1).prod (𝓡 (2 * n - 1))) 𝓘(ℝ, ℂ) ∞ (fun p ↦ (D p)⁻¹) :=
    fun p ↦ (contDiffAt_inv (𝕜 := ℝ)
      (mobiusDenom_ne_zero n (hb_pos p.1) p.2)).contMDiffAt.comp p (hD_md p)
  exact hsmul_v _ _ hD_inv hN_md

/-- Smooth isotopy from `id` to `φ_a` through Möbius contactomorphisms
`t ↦ φ_{exp(t log a)}` (`t ∈ [0, 1]`). -/
def mobiusDiffeotopy (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) :
    TauCeti.Diffeotopy (𝓡 (2 * n - 1)) ∞ (StdSphere n) where
  toDiffeomorph :=
    { toFun := fun p ↦ (p.1, mobiusContactomorphism n (Real.exp ((p.1 : ℝ) * Real.log a))
        (by rw [mul_comm, ← Real.rpow_def_of_pos ha]; exact Real.rpow_pos_of_pos ha _) p.2)
      invFun := fun p ↦ (p.1, mobiusContactomorphism n (Real.exp (-((p.1 : ℝ) * Real.log a)))
        (Real.exp_pos _) p.2)
      left_inv := fun ⟨t, z⟩ ↦ by
        ext : 1
        · rfl
        · have h := DFunLike.congr_fun
            (mobiusContactomorphism_trans n (Real.exp_pos (-((t : ℝ) * Real.log a)))
              (Real.exp_pos ((t : ℝ) * Real.log a))) z
          have hexp : Real.exp (-((t : ℝ) * Real.log a)) *
              Real.exp ((t : ℝ) * Real.log a) = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          simpa [Diffeomorph.coe_trans, hexp, mobiusContactomorphism_one] using h
      right_inv := fun ⟨t, z⟩ ↦ by
        ext : 1
        · rfl
        · have h := DFunLike.congr_fun
            (mobiusContactomorphism_trans n (Real.exp_pos ((t : ℝ) * Real.log a))
              (Real.exp_pos (-((t : ℝ) * Real.log a)))) z
          have hexp : Real.exp ((t : ℝ) * Real.log a) *
              Real.exp (-((t : ℝ) * Real.log a)) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          simpa [Diffeomorph.coe_trans, hexp, mobiusContactomorphism_one] using h
      contMDiff_toFun :=
        contMDiff_fst.prodMk (contMDiff_mobiusCurve n (fun t ↦ Real.exp (t * Real.log a))
          (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)) (fun _ ↦ Real.exp_pos _))
      contMDiff_invFun :=
        contMDiff_fst.prodMk (contMDiff_mobiusCurve n (fun t ↦ Real.exp (-(t * Real.log a)))
          (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const).neg) (fun _ ↦ Real.exp_pos _)) }
  fst_apply _ := rfl
  snd_apply_zero' x := by
    change mobiusContactomorphism n (Real.exp (((0 : I) : ℝ) * Real.log a))
      (Real.exp_pos _) x = x
    have h0 : ((0 : I) : ℝ) * Real.log a = 0 := by simp
    have h1 : mobiusContactomorphism n (Real.exp (((0 : I) : ℝ) * Real.log a))
        (Real.exp_pos _) = mobiusContactomorphism n (Real.exp 0) (Real.exp_pos 0) := by
      congr 1
      exact congrArg Real.exp h0
    have h2 : mobiusContactomorphism n (Real.exp 0) (Real.exp_pos 0) =
        mobiusContactomorphism n 1 zero_lt_one := by
      congr 1
      exact Real.exp_zero
    rw [h1, h2, mobiusContactomorphism_one]
    rfl

/-- Every time slice of `mobiusDiffeotopy n a ha` is a Möbius contactomorphism. -/
theorem mobiusDiffeotopy_timeSlice (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) (t : I) :
    (mobiusDiffeotopy n a ha).timeSlice t =
      mobiusContactomorphism n (Real.exp ((t : ℝ) * Real.log a)) (Real.exp_pos _) := by
  apply _root_.Diffeomorph.ext
  intro z
  rw [TauCeti.Diffeotopy.timeSlice_apply]
  rfl

/-- The final diffeomorphism `(mobiusDiffeotopy n a ha).final` equals
`mobiusContactomorphism n a ha`. -/
theorem mobiusDiffeotopy_final (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) :
    (mobiusDiffeotopy n a ha).final = mobiusContactomorphism n a ha := by
  rw [TauCeti.Diffeotopy.final_def, mobiusDiffeotopy_timeSlice]
  have hexp : Real.exp (((1 : I) : ℝ) * Real.log a) = a := by
    simp [Real.exp_log ha]
  simp only [hexp]

/-- Every time slice of `mobiusDiffeotopy` is a coorientation-preserving contactomorphism. -/
theorem preservesCoorientation_mobiusDiffeotopy_timeSlice (n : ℕ) [Fact (1 ≤ n)]
    (a : ℝ) (ha : 0 < a) (t : I) :
    ((mobiusDiffeotopy n a ha).timeSlice t).PreservesCoorientation
      (stdSphereContactForm n) (stdSphereContactForm n) := by
  rw [mobiusDiffeotopy_timeSlice]
  exact preservesCoorientation_mobiusContactomorphism n _ _

end ExplicitContactomorphism

section FixedPointsAndScaling

/-- `P = (-1, 0, …, 0)` is fixed by `φ_a`. -/
theorem mobiusContactomorphism_poleP (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) :
    mobiusContactomorphism n a ha (UnitaryIndef.poleP n) = UnitaryIndef.poleP n := by
  have hr : ((1 + a ^ 2) * (-1) + (1 - a ^ 2)) / ((1 - a ^ 2) * (-1) + (1 + a ^ 2)) = -1 := by
    have hnum : (1 + a ^ 2) * (-1) + (1 - a ^ 2) = -(2 * a ^ 2) := by ring
    have hden : (1 - a ^ 2) * (-1) + (1 + a ^ 2) = 2 * a ^ 2 := by ring
    rw [hnum, hden]
    field_simp [ha.ne']
  have hc : (((1 + a ^ 2 : ℝ) : ℂ) * (-1) + ((1 - a ^ 2 : ℝ) : ℂ)) /
      (((1 - a ^ 2 : ℝ) : ℂ) * (-1) + ((1 + a ^ 2 : ℝ) : ℂ)) = -1 := by
    exact_mod_cast hr
  ext j
  by_cases hj : j = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  · subst hj
    rw [mobiusContactomorphism_apply_zero]
    simp only [UnitaryIndef.coe_poleP, PiLp.single_apply, ↓reduceIte]
    exact hc
  · rw [mobiusContactomorphism_apply_ne _ _ _ _ hj]
    simp [UnitaryIndef.coe_poleP, hj]

/-- `Q = (1, 0, …, 0)` is fixed by `φ_a`. -/
theorem mobiusContactomorphism_poleQ (n : ℕ) [Fact (1 ≤ n)] (a : ℝ) (ha : 0 < a) :
    mobiusContactomorphism n a ha (UnitaryIndef.poleQ n) = UnitaryIndef.poleQ n := by
  have hr : ((1 + a ^ 2) * 1 + (1 - a ^ 2)) / ((1 - a ^ 2) * 1 + (1 + a ^ 2)) = 1 := by
    field_simp
    ring
  have hc : (((1 + a ^ 2 : ℝ) : ℂ) * 1 + ((1 - a ^ 2 : ℝ) : ℂ)) /
      (((1 - a ^ 2 : ℝ) : ℂ) * 1 + ((1 + a ^ 2 : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hr
  ext j
  by_cases hj : j = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
  · subst hj
    rw [mobiusContactomorphism_apply_zero]
    simp only [UnitaryIndef.coe_poleQ, PiLp.single_apply, ↓reduceIte]
    exact hc
  · rw [mobiusContactomorphism_apply_ne _ _ _ _ hj]
    simp [UnitaryIndef.coe_poleQ, hj]

/-- For `a ∈ (0, 1)`, `P` and `Q` are the unique fixed points of `φ_a` on `S^{2n-1}`. -/
theorem mobiusContactomorphism_fix_iff (n : ℕ) [Fact (1 ≤ n)] {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (z : StdSphere n) :
    mobiusContactomorphism n a ha0 z = z ↔
      z = UnitaryIndef.poleP n ∨ z = UnitaryIndef.poleQ n := by
  constructor
  · intro hfix
    let i₀ : Fin n := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one Fact.out⟩
    have h0 := congrArg (fun w : StdSphere n ↦ (w : EuclideanSpace ℂ (Fin n)) i₀) hfix
    rw [mobiusContactomorphism_apply_zero] at h0
    have hden := mobiusDenom_ne_zero n ha0 z
    have hmul : (((1 + a ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) i₀ +
        ((1 - a ^ 2 : ℝ) : ℂ)) =
        (z : EuclideanSpace ℂ (Fin n)) i₀ *
          (((1 - a ^ 2 : ℝ) : ℂ) * (z : EuclideanSpace ℂ (Fin n)) i₀ +
            ((1 + a ^ 2 : ℝ) : ℂ)) :=
      (div_eq_iff hden).mp h0
    have hne_1a2 : (((1 - a ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      have : 1 - a ^ 2 ≠ 0 := by nlinarith
      exact_mod_cast this
    have hsq : ((z : EuclideanSpace ℂ (Fin n)) i₀ - 1) *
        ((z : EuclideanSpace ℂ (Fin n)) i₀ + 1) = 0 := by
      apply mul_left_cancel₀ hne_1a2
      rw [mul_zero]
      linear_combination -hmul
    have hsum : ∑ j : Fin n, ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, norm_eq_of_mem_sphere z, one_pow]
    rcases mul_eq_zero.mp hsq with hQ | hP
    · right
      have hz0 : (z : EuclideanSpace ℂ (Fin n)) i₀ = 1 := sub_eq_zero.mp hQ
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [UnitaryIndef.coe_poleQ, hz0, i₀]
      · have hsplit := Finset.add_sum_erase Finset.univ
          (fun k : Fin n ↦ ‖(z : EuclideanSpace ℂ (Fin n)) k‖ ^ 2) (Finset.mem_univ i₀)
        rw [hz0, norm_one, one_pow] at hsplit
        have hrest_zero : ∑ k ∈ Finset.univ.erase i₀,
            ‖(z : EuclideanSpace ℂ (Fin n)) k‖ ^ 2 = 0 := by linarith
        have hj_zero : ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest_zero j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hzj : (z : EuclideanSpace ℂ (Fin n)) j = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hj_zero)
        simp [UnitaryIndef.coe_poleQ, i₀, hj, hzj]
    · left
      have hz0 : (z : EuclideanSpace ℂ (Fin n)) i₀ = -1 := add_eq_zero_iff_eq_neg.mp hP
      ext j
      by_cases hj : j = i₀
      · subst hj
        simp [UnitaryIndef.coe_poleP, hz0, i₀]
      · have hsplit := Finset.add_sum_erase Finset.univ
          (fun k : Fin n ↦ ‖(z : EuclideanSpace ℂ (Fin n)) k‖ ^ 2) (Finset.mem_univ i₀)
        rw [hz0, norm_neg, norm_one, one_pow] at hsplit
        have hrest_zero : ∑ k ∈ Finset.univ.erase i₀,
            ‖(z : EuclideanSpace ℂ (Fin n)) k‖ ^ 2 = 0 := by linarith
        have hj_zero : ‖(z : EuclideanSpace ℂ (Fin n)) j‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hrest_zero j
            (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        have hzj : (z : EuclideanSpace ℂ (Fin n)) j = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hj_zero)
        simp [UnitaryIndef.coe_poleP, i₀, hj, hzj]
  · rintro (rfl | rfl)
    · exact mobiusContactomorphism_poleP n a ha0
    · exact mobiusContactomorphism_poleQ n a ha0

/-- The scaling factor of `φ_a` at `P` is strictly positive for `a ∈ (0, 1)`. -/
theorem scalingFactor_mobiusContactomorphism_poleP (n : ℕ) [Fact (1 ≤ n)]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    0 < scalingFactor (isContactForm_stdSphereContactForm n)
      (preservesCoorientation_mobiusContactomorphism n a ha0) (UnitaryIndef.poleP n) := by
  have hsf := (mobiusMatrix n a ha0).scalingFactor_eq n (UnitaryIndef.poleP n)
  have heq : scalingFactor (isContactForm_stdSphereContactForm n)
      (preservesCoorientation_mobiusContactomorphism n a ha0) (UnitaryIndef.poleP n) =
      scalingFactor (isContactForm_stdSphereContactForm n)
        ((mobiusMatrix n a ha0).preservesCoorientation n) (UnitaryIndef.poleP n) := rfl
  rw [heq, hsf]
  have hr : ((1 + a ^ 2) / (2 * a)) * 1 + ((1 - a ^ 2) / (2 * a)) * (-1) = a := by
    field_simp [ha0.ne']
    ring
  have hfst : ((mobiusMatrix n a ha0).toLinearEquiv
      (UnitaryIndef.liftVec (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)))).1 = (a : ℂ) := by
    rw [mobiusMatrix_apply_fst]
    change (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
        (UnitaryIndef.poleP n : EuclideanSpace ℂ (Fin n)) ⟨0, _⟩ = (a : ℂ)
    simp only [UnitaryIndef.coe_poleP, PiLp.single_apply, ↓reduceIte]
    exact_mod_cast hr
  rw [hfst, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hlog : Real.log a < 0 := Real.log_neg ha0 ha1
  linarith

/-- The scaling factor of `φ_a` at `Q` is strictly negative for `a ∈ (0, 1)`. -/
theorem scalingFactor_mobiusContactomorphism_poleQ (n : ℕ) [Fact (1 ≤ n)]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    scalingFactor (isContactForm_stdSphereContactForm n)
      (preservesCoorientation_mobiusContactomorphism n a ha0) (UnitaryIndef.poleQ n) < 0 := by
  have hsf := (mobiusMatrix n a ha0).scalingFactor_eq n (UnitaryIndef.poleQ n)
  have heq : scalingFactor (isContactForm_stdSphereContactForm n)
      (preservesCoorientation_mobiusContactomorphism n a ha0) (UnitaryIndef.poleQ n) =
      scalingFactor (isContactForm_stdSphereContactForm n)
        ((mobiusMatrix n a ha0).preservesCoorientation n) (UnitaryIndef.poleQ n) := rfl
  rw [heq, hsf]
  have hr : ((1 + a ^ 2) / (2 * a)) * 1 + ((1 - a ^ 2) / (2 * a)) * 1 = a⁻¹ := by
    field_simp [ha0.ne']
    ring
  have hfst : ((mobiusMatrix n a ha0).toLinearEquiv
      (UnitaryIndef.liftVec (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)))).1 =
      (a⁻¹ : ℂ) := by
    rw [mobiusMatrix_apply_fst]
    change (((1 + a ^ 2) / (2 * a) : ℝ) : ℂ) * 1 +
      (((1 - a ^ 2) / (2 * a) : ℝ) : ℂ) *
        (UnitaryIndef.poleQ n : EuclideanSpace ℂ (Fin n)) ⟨0, _⟩ = (a⁻¹ : ℂ)
    simp only [UnitaryIndef.coe_poleQ, PiLp.single_apply, ↓reduceIte]
    exact_mod_cast hr
  rw [hfst, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha0.le)]
  have hlog : 0 < Real.log a⁻¹ := by
    rw [Real.log_inv]
    linarith [Real.log_neg ha0 ha1]
  linarith

end FixedPointsAndScaling

end Papers.arxiv_2210_11002
