module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Antônio do Couto Fernandes,
   "Möbius inversion of surfaces in the Minkowski 3-space", arXiv:2211.10323,
   https://arxiv.org/abs/2211.10323. Original paper copyright (c) 2022 the author,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2211_10323.ParabolicSet

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Parabolic Set of Euclidean and Inverted Spheres (`\ref{fig:inv_esfera}`, `\ref{teo:inv_cp}`)

This module formalizes the sphere-chart parabolic calculus, Figure `\ref{fig:inv_esfera}`, and the
origin counterexample to the unguarded statement of Theorem `\ref{teo:inv_cp}` from Section 4 of
Marco Antônio do Couto Fernandes, "Möbius inversion of surfaces in the Minkowski 3-space"
(`arXiv:2211.10323v1`):

1. **Orthonormal sphere chart and `parabolicSet_euclidSphere_eq_empty`**: `sphereChart`,
   `contDiffAt_sphereChart`, `parabolicSet_euclidSphere_eq_empty`, and the global algebraic
   identity `extParabolicFun (mobiusInv ∘ sphereChart) 0 = (r⁶ / q⁸) * sphereF * sphereG`.
2. **Parabolic set of inverted spheres**: `sphereF`, `sphereG`,
   `mem_parabolicSet_invertedSphere_iff`.
3. **Counterexample (`\ref{fig:inv_esfera}`)**: `invSphereExPoint_mem_invertedSphere`,
   `invSphereExPoint_mem_parabolicSet`, and `euclidSphere_not_preserve_parabolicSet`.
4. **Origin counterexample to Theorem `\ref{teo:inv_cp}`**:
   `parabolicSet_invertedSphere_zero_empty` and `not_parabolicSet_invertedSphere_empty_iff_all`
   (explicit counterexample at `p₀ = 0`, complementing the sharp characterization under `p₀ ≠ 0`
   in `SphereCharacterization.lean`).

## Main declarations

- `Papers.arxiv_2211_10323.sphereF`, `Papers.arxiv_2211_10323.sphereG`
- `Papers.arxiv_2211_10323.parabolicSet_euclidSphere_eq_empty`
- `Papers.arxiv_2211_10323.mem_parabolicSet_invertedSphere_iff`
- `Papers.arxiv_2211_10323.invSphereExPoint`,
  `Papers.arxiv_2211_10323.invSphereExPoint_mem_invertedSphere`,
  `Papers.arxiv_2211_10323.invSphereExPoint_mem_parabolicSet`,
  `Papers.arxiv_2211_10323.euclidSphere_not_preserve_parabolicSet`
- `Papers.arxiv_2211_10323.parabolicSet_invertedSphere_zero_empty`,
  `Papers.arxiv_2211_10323.not_parabolicSet_invertedSphere_empty_iff_all`

## Source correspondence

- `arXiv:2211.10323v1`, Section 4:
  `invSphereExPoint`, `invSphereExPoint_mem_invertedSphere`, `invSphereExPoint_mem_parabolicSet`,
  `parabolicSet_euclidSphere_eq_empty`, `euclidSphere_not_preserve_parabolicSet`.
- `arXiv:2211.10323v1`, Section 4:
  `mem_parabolicSet_invertedSphere_iff`, `parabolicSet_invertedSphere_zero_empty`,
  `not_parabolicSet_invertedSphere_empty_iff_all`.

## Formalization notes

- In `arXiv:2211.10323v1`, Section 4 (`M_bius_Inversion.tex:490-492`), Theorem `\ref{teo:inv_cp}`
  omits the hypothesis `p₀ ≠ 0`. When `p₀ = (0, 0, 0)` and `r > 0`, neither
  `√(a² + b²) > 2r + √(c² + r²)` nor `|c| > 2r + √(a² + b² + r²)` holds, yet
  `sphereF 0 r w = r²(1 + 2w₂²) > 0` and `sphereG 0 r w = 3r²(2w₂² - 1) = -3⟨p, p⟩ ≠ 0` on
  `S(0, r) \ LC`, so the parabolic set of `S_M(0, r)` is empty
  (`parabolicSet_invertedSphere_zero_empty`, `not_parabolicSet_invertedSphere_empty_iff_all`).
  Adding `p₀ ≠ 0` makes the equivalence valid (`parabolicSet_invertedSphere_empty_iff` in
  `SphereCharacterization.lean`).
-/

@[expose] public section

open ParametricSurface
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

namespace Papers.arxiv_2211_10323

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Sphere Chart, Orthonormal Frame Calculus, and `parabolicSet_invertedSphere` -/

section SphereCalculus

/-- First polynomial factor `f` in the parabolic equation of an inverted Euclidean sphere
`S_M(p₀, r)` at `p = p₀ + r • w` (`‖w‖ = 1`):
`-p₀ 0 ^ 2 - p₀ 1 ^ 2 + p₀ 2 ^ 2 + r ^ 2 + 4 * p₀ 2 * r * w 2 + 2 * r ^ 2 * w 2 ^ 2`. -/
noncomputable def sphereF (p₀ : ℝ³) (r : ℝ) (w : ℝ³) : ℝ :=
  -(p₀ 0 ^ 2) - p₀ 1 ^ 2 + p₀ 2 ^ 2 + r ^ 2 + 4 * p₀ 2 * r * w 2 + 2 * r ^ 2 * w 2 ^ 2

/-- Definitional unfolding of `sphereF`. -/
theorem sphereF_def (p₀ : ℝ³) (r : ℝ) (w : ℝ³) :
    sphereF p₀ r w =
      -(p₀ 0 ^ 2) - p₀ 1 ^ 2 + p₀ 2 ^ 2 + r ^ 2 + 4 * p₀ 2 * r * w 2 + 2 * r ^ 2 * w 2 ^ 2 :=
  rfl

/-- Evaluation formula for `sphereF`. -/
@[simp, grind =] theorem sphereF_apply (p₀ : ℝ³) (r : ℝ) (w : ℝ³) :
    sphereF p₀ r w =
      -(p₀ 0 ^ 2) - p₀ 1 ^ 2 + p₀ 2 ^ 2 + r ^ 2 + 4 * p₀ 2 * r * w 2 + 2 * r ^ 2 * w 2 ^ 2 :=
  rfl

/-- Second polynomial factor `g` in the parabolic equation of an inverted Euclidean sphere
`S_M(p₀, r)` at `p = p₀ + r • w` (`‖w‖ = 1`):
`-p₀ 0 ^ 2 - p₀ 1 ^ 2 + p₀ 2 ^ 2 + 4 * p₀ 2 * r * w 2 ^ 3 + 3 * r ^ 2 * (2 * w 2 ^ 2 - 1) -
4 * r * (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2)`. -/
noncomputable def sphereG (p₀ : ℝ³) (r : ℝ) (w : ℝ³) : ℝ :=
  -(p₀ 0 ^ 2) - p₀ 1 ^ 2 + p₀ 2 ^ 2 + 4 * p₀ 2 * r * w 2 ^ 3 +
    3 * r ^ 2 * (2 * w 2 ^ 2 - 1) - 4 * r * (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2)

/-- Definitional unfolding of `sphereG`. -/
theorem sphereG_def (p₀ : ℝ³) (r : ℝ) (w : ℝ³) :
    sphereG p₀ r w =
      -(p₀ 0 ^ 2) - p₀ 1 ^ 2 + p₀ 2 ^ 2 + 4 * p₀ 2 * r * w 2 ^ 3 +
        3 * r ^ 2 * (2 * w 2 ^ 2 - 1) - 4 * r * (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2) :=
  rfl

/-- Evaluation formula for `sphereG`. -/
@[simp, grind =] theorem sphereG_apply (p₀ : ℝ³) (r : ℝ) (w : ℝ³) :
    sphereG p₀ r w =
      -(p₀ 0 ^ 2) - p₀ 1 ^ 2 + p₀ 2 ^ 2 + 4 * p₀ 2 * r * w 2 ^ 3 +
        3 * r ^ 2 * (2 * w 2 ^ 2 - 1) - 4 * r * (p₀ 0 * w 0 + p₀ 1 * w 1) * (1 - w 2 ^ 2) :=
  rfl

/-- Given any unit vector `w ∈ S²`, extract two orthonormal tangent vectors `e₀, e₁ ⊥ w` forming
an orthonormal basis `![e₀, e₁, w]` of `ℝ³`. -/
private lemma exists_orthonormal_tangentFrame {w : ℝ³} (hw : ‖w‖ = 1) :
    ∃ e₀ e₁ : ℝ³,
      ‖e₀‖ = 1 ∧ ‖e₁‖ = 1 ∧ ⟪e₀, e₁⟫_ℝ = 0 ∧ ⟪e₀, w⟫_ℝ = 0 ∧ ⟪e₁, w⟫_ℝ = 0 ∧
        e₀ 2 ^ 2 + e₁ 2 ^ 2 + w 2 ^ 2 = 1 ∧
        ‖WithLp.toLp 2 (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁)‖ = 1 ∧
        ∃ s : ℝ, s ^ 2 = 1 ∧ WithLp.toLp 2 (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁) = s • w := by
  let S₀ : Set ℝ³ := {w}
  have hw_orth : Orthonormal ℝ (Subtype.val : S₀ → ℝ³) := by
    rw [orthonormal_iff_ite]
    intro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = w := by simpa [S₀] using ha
    have hb' : b = w := by simpa [S₀] using hb
    subst ha'; subst hb'
    simp [hw]
  obtain ⟨u, b_u, hSu, hb_u⟩ := hw_orth.exists_orthonormalBasis_extension
  have hcard : Fintype.card u = 3 := by
    have := (Module.finrank_eq_card_basis b_u.toBasis).symm
    rwa [finrank_euclideanSpace_fin] at this
  let equiv3 : Fin 3 ≃ u := (Fintype.equivFinOfCardEq hcard).symm
  let b : OrthonormalBasis (Fin 3) ℝ ℝ³ := b_u.reindex equiv3.symm
  have hb_w : ∃ k₀ : Fin 3, b k₀ = w := by
    have hmem : w ∈ u := hSu (by simp [S₀])
    refine ⟨equiv3.symm ⟨w, hmem⟩, ?_⟩
    simp [b, hb_u]
  obtain ⟨k₀, hk₀⟩ := hb_w
  let idx : Fin 2 → Fin 3 := fun i ↦
    if i = 0 then (if k₀ = 0 then 1 else 0)
    else (if k₀ = 2 then 1 else 2)
  have hidx_ne : idx 0 ≠ idx 1 := by fin_cases k₀ <;> decide
  have hidx_k0_0 : idx 0 ≠ k₀ := by fin_cases k₀ <;> decide
  have hidx_k0_1 : idx 1 ≠ k₀ := by fin_cases k₀ <;> decide
  let e₀ : ℝ³ := b (idx 0)
  let e₁ : ℝ³ := b (idx 1)
  have hon := b.orthonormal
  have he0_n : ‖e₀‖ = 1 := hon.1 (idx 0)
  have he1_n : ‖e₁‖ = 1 := hon.1 (idx 1)
  have he01 : ⟪e₀, e₁⟫_ℝ = 0 := hon.2 hidx_ne
  have he0w : ⟪e₀, w⟫_ℝ = 0 := by rw [← hk₀]; exact hon.2 hidx_k0_0
  have he1w : ⟪e₁, w⟫_ℝ = 0 := by rw [← hk₀]; exact hon.2 hidx_k0_1
  have hpars : e₀ 2 ^ 2 + e₁ 2 ^ 2 + w 2 ^ 2 = 1 := by
    have hsum := b.sum_sq_inner_right (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    have hnorm : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ) : ℝ³)‖ ^ 2 = 1 := by
      rw [PiLp.norm_single, norm_one, one_pow]
    rw [hnorm, Fin.sum_univ_three] at hsum
    have hproj : ∀ k : Fin 3, ⟪b k, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = (b k) 2 :=
      fun k ↦ by rw [real_inner_comm, EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [hproj 0, hproj 1, hproj 2] at hsum
    fin_cases k₀
    · dsimp only [e₀, e₁, idx] at *; rw [← hk₀]; norm_num at *; linarith
    · dsimp only [e₀, e₁, idx] at *; rw [← hk₀]; norm_num at *; linarith
    · dsimp only [e₀, e₁, idx] at *; rw [← hk₀]; norm_num at *; linarith
  let c : ℝ³ := WithLp.toLp 2 (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁)
  have hcross_e0 : ⟪c, e₀⟫_ℝ = 0 := by
    rw [real_inner_comm]
    dsimp only [c]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change star (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁) ⬝ᵥ WithLp.ofLp e₀ = 0
    rw [star_trivial, dotProduct_comm]
    exact dot_self_cross (WithLp.ofLp e₀) (WithLp.ofLp e₁)
  have hcross_e1 : ⟪c, e₁⟫_ℝ = 0 := by
    rw [real_inner_comm]
    dsimp only [c]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change star (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁) ⬝ᵥ WithLp.ofLp e₁ = 0
    rw [star_trivial, dotProduct_comm]
    exact dot_cross_self (WithLp.ofLp e₀) (WithLp.ofLp e₁)
  have hcross_norm_sq : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp only [c]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, cross_dot_cross]
    have he0_dot : WithLp.ofLp e₀ ⬝ᵥ WithLp.ofLp e₀ = 1 := by
      have h := real_inner_self_eq_norm_sq e₀
      rw [he0_n, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa using h
    have he1_dot : WithLp.ofLp e₁ ⬝ᵥ WithLp.ofLp e₁ = 1 := by
      have h := real_inner_self_eq_norm_sq e₁
      rw [he1_n, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa using h
    have he01_dot : WithLp.ofLp e₀ ⬝ᵥ WithLp.ofLp e₁ = 0 := by
      have h := he01
      rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa using h
    have he10_dot : WithLp.ofLp e₁ ⬝ᵥ WithLp.ofLp e₀ = 0 := by
      rw [dotProduct_comm, he01_dot]
    rw [he0_dot, he1_dot, he01_dot, he10_dot]
    norm_num
  have hcross_norm : ‖c‖ = 1 := by
    nlinarith [norm_nonneg c, hcross_norm_sq]
  let s : ℝ := ⟪c, w⟫_ℝ
  have hrepr := b.sum_repr' c
  have hcross_eq : c = s • w := by
    have hsum3 : ∀ i : Fin 3, i = idx 0 ∨ i = idx 1 ∨ i = k₀ := by
      fin_cases k₀ <;> decide
    have hval : ∑ k : Fin 3, ⟪b k, c⟫_ℝ • b k = s • w := by
      have hsub : ∀ k : Fin 3,
          ⟪b k, c⟫_ℝ • b k = if k = k₀ then s • w else 0 := fun k ↦ by
        rcases hsum3 k with rfl | rfl | rfl
        · have h0 : ⟪b (idx 0), c⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact hcross_e0
          simp [hidx_k0_0, h0]
        · have h1 : ⟪b (idx 1), c⟫_ℝ = 0 := by
            rw [real_inner_comm]
            exact hcross_e1
          simp [hidx_k0_1, h1]
        · simp [hk₀, s, real_inner_comm]
      simp_rw [hsub]
      simp
    simpa [hval] using hrepr.symm
  have hs_sq : s ^ 2 = 1 := by
    have h1 : ‖c‖ ^ 2 = ‖s • w‖ ^ 2 := congrArg (fun z : ℝ³ ↦ ‖z‖ ^ 2) hcross_eq
    rw [hcross_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, hw, one_pow, mul_one, sq_abs] at h1
    exact h1.symm
  exact ⟨e₀, e₁, he0_n, he1_n, he01, he0w, he1w, hpars, hcross_norm, s, hs_sq, hcross_eq⟩

private noncomputable def sphereChart (p₀ : ℝ³) (r : ℝ) (e₀ e₁ w : ℝ³) (u : ℝ²) : ℝ³ :=
  p₀ + r • (u 0 • e₀ + u 1 • e₁ + Real.sqrt (1 - ‖u‖ ^ 2) • w)

private lemma sphereChart_mem_sphere {p₀ e₀ e₁ w : ℝ³} {r : ℝ} (hr : 0 < r)
    (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1) (hw : ‖w‖ = 1)
    (he01 : ⟪e₀, e₁⟫_ℝ = 0) (he0w : ⟪e₀, w⟫_ℝ = 0) (he1w : ⟪e₁, w⟫_ℝ = 0)
    {u : ℝ²} (hu : ‖u‖ ≤ 1) :
    sphereChart p₀ r e₀ e₁ w u ∈ euclidSphere p₀ r := by
  rw [mem_euclidSphere_iff, dist_eq_norm, sphereChart, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hr.le]
  have hn : ‖u 0 • e₀ + u 1 • e₁ + Real.sqrt (1 - ‖u‖ ^ 2) • w‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    have hsqrt : Real.sqrt (1 - ‖u‖ ^ 2) ^ 2 = 1 - ‖u‖ ^ 2 :=
      Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [norm_nonneg u]))
    have he0_sq : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he0, one_pow]
    have he1_sq : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he1, one_pow]
    have hw_sq : ⟪w, w⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hw, one_pow]
    have he10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he01
    have hwe0 : ⟪w, e₀⟫_ℝ = 0 := by rw [real_inner_comm]; exact he0w
    have hwe1 : ⟪w, e₁⟫_ℝ = 0 := by rw [real_inner_comm]; exact he1w
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      he0_sq, he1_sq, hw_sq, he01, he0w, he1w, he10, hwe0, hwe1]
    linarith [hu_sq, hsqrt]
  have h1 : ‖u 0 • e₀ + u 1 • e₁ + Real.sqrt (1 - ‖u‖ ^ 2) • w‖ = 1 := by
    nlinarith [norm_nonneg (u 0 • e₀ + u 1 • e₁ + Real.sqrt (1 - ‖u‖ ^ 2) • w), hn]
  rw [h1, mul_one]

private lemma contDiffAt_sphereChart (p₀ : ℝ³) (r : ℝ) (e₀ e₁ w : ℝ³) :
    ContDiffAt ℝ ∞ (sphereChart p₀ r e₀ e₁ w) 0 := by
  have hrad : ContDiffAt ℝ ∞ (fun u : ℝ² ↦ 1 - ‖u‖ ^ 2) 0 :=
    contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt)
  have hsqrt : ContDiffAt ℝ ∞ (fun u : ℝ² ↦ Real.sqrt (1 - ‖u‖ ^ 2)) 0 :=
    ContDiffAt.sqrt hrad (by simp)
  have hu0 : ContDiffAt ℝ ∞ (fun u : ℝ² ↦ u 0) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.contDiffAt
  have hu1 : ContDiffAt ℝ ∞ (fun u : ℝ² ↦ u 1) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.contDiffAt
  have hlin : ContDiffAt ℝ ∞
      (fun u : ℝ² ↦ u 0 • e₀ + u 1 • e₁ + Real.sqrt (1 - ‖u‖ ^ 2) • w) 0 :=
    ((hu0.smul (contDiffAt_const (c := e₀))).add
      (hu1.smul (contDiffAt_const (c := e₁)))).add
      (hsqrt.smul (contDiffAt_const (c := w)))
  exact (contDiffAt_const (c := p₀)).add ((contDiffAt_const (c := r)).smul hlin)

private lemma hasFDerivAt_sqrt_one_sub_norm_sq {u : ℝ²} (hu : ‖u‖ < 1) :
    HasFDerivAt (fun v : ℝ² ↦ Real.sqrt (1 - ‖v‖ ^ 2))
      ((-(1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))) • innerSL ℝ u) u := by
  have hrad_fderiv : HasFDerivAt (fun v : ℝ² ↦ 1 - ‖v‖ ^ 2) ((-2 : ℝ) • innerSL ℝ u) u := by
    have hn : HasFDerivAt (fun v : ℝ² ↦ ‖v‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
      simpa [two_smul] using (hasFDerivAt_id u).norm_sq
    exact ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) u).sub hn).congr_fderiv (by ext v; simp)
  have hpos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u, hu]
  have hsq : HasFDerivAt (fun v : ℝ² ↦ Real.sqrt (1 - ‖v‖ ^ 2))
      ((1 / (2 * Real.sqrt (1 - ‖u‖ ^ 2))) • ((-2 : ℝ) • innerSL ℝ u)) u :=
    hrad_fderiv.sqrt hpos.ne'
  refine hsq.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hsqrt_ne : Real.sqrt (1 - ‖u‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hrpow : (1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 - ‖u‖ ^ 2))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  simp only [smul_apply, smul_eq_mul, hrpow]
  field_simp [hsqrt_ne]

private lemma fderiv_fderiv_sqrt_one_sub_norm_sq :
    fderiv ℝ (fderiv ℝ (fun v : ℝ² ↦ Real.sqrt (1 - ‖v‖ ^ 2))) 0 = -innerSL ℝ := by
  let g : ℝ² → ℝ := fun v ↦ Real.sqrt (1 - ‖v‖ ^ 2)
  let α : ℝ² → ℝ := fun u ↦ -(1 - ‖u‖ ^ 2) ^ (-(1 / 2 : ℝ))
  have hrad_cd : ContDiff ℝ ∞ (fun u : ℝ² ↦ 1 - ‖u‖ ^ 2) :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hα_diff : DifferentiableAt ℝ α 0 := by
    have hcd : ContDiffAt ℝ ∞ α 0 :=
      (hrad_cd.contDiffAt.rpow contDiffAt_const (by norm_num)).neg
    exact hcd.differentiableAt (by simp)
  have hL_diff : HasFDerivAt (fun u : ℝ² ↦ (innerSL ℝ u : ℝ² →L[ℝ] ℝ))
      (innerSL ℝ : ℝ² →L[ℝ] ℝ² →L[ℝ] ℝ) 0 := (innerSL ℝ).hasFDerivAt
  have hprod := hα_diff.hasFDerivAt.smul hL_diff
  have hev : fderiv ℝ g =ᶠ[𝓝 0] fun u ↦ α u • innerSL ℝ u := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun u hu ↦ ?_
    have hnorm : ‖u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
    exact (hasFDerivAt_sqrt_one_sub_norm_sq hnorm).fderiv
  have hfd := hprod.congr_of_eventuallyEq hev
  rw [hfd.fderiv]
  ext v w
  have hα0 : α 0 = -1 := by simp [α]
  have hL0 : (innerSL ℝ (0 : ℝ²) : ℝ² →L[ℝ] ℝ) = 0 := map_zero (innerSL ℝ)
  simp only [add_apply, neg_apply, ContinuousLinearMap.smulRight_apply, hα0, hL0,
    smul_zero, add_zero, neg_one_smul]

private lemma smul_crossProduct_smul (r : ℝ) (e₀ e₁ : ℝ³) :
    WithLp.toLp 2 (WithLp.ofLp (r • e₀) ⨯₃ WithLp.ofLp (r • e₁)) =
      r ^ 2 • WithLp.toLp 2 (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁) := by
  ext i
  fin_cases i <;> simp [cross_apply] <;> ring

private lemma fderiv_sphereChart_eventually (p₀ : ℝ³) (r : ℝ) (e₀ e₁ w : ℝ³) :
    ∀ᶠ u in 𝓝 (0 : ℝ²),
      fderiv ℝ (sphereChart p₀ r e₀ e₁ w) u =
        r • (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e₀ +
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e₁) +
          (fderiv ℝ (fun v : ℝ² ↦ Real.sqrt (1 - ‖v‖ ^ 2)) u).smulRight w) := by
  let g : ℝ² → ℝ := fun u ↦ Real.sqrt (1 - ‖u‖ ^ 2)
  have hg_cd : ContDiffAt ℝ ∞ g 0 :=
    ContDiffAt.sqrt (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) (by simp)
  have hgd : ∀ᶠ u in 𝓝 (0 : ℝ²), DifferentiableAt ℝ g u :=
    ((hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)).mono fun u hu ↦
      hu.differentiableAt (by simp)
  let L0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let L1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  filter_upwards [hgd] with u hu
  have h1 := ((L0.hasFDerivAt (x := u)).smul_const e₀).add
    ((L1.hasFDerivAt (x := u)).smul_const e₁)
  have h2 := hu.hasFDerivAt.smul_const w
  exact (((h1.add h2).const_smul r).const_add p₀).fderiv

private lemma paramTangent_sphereChart_zero (p₀ : ℝ³) (r : ℝ) (e₀ e₁ w : ℝ³) (i : Fin 2) :
    paramTangent (sphereChart p₀ r e₀ e₁ w) 0 i = if i = 0 then r • e₀ else r • e₁ := by
  have h0 := (fderiv_sphereChart_eventually p₀ r e₀ e₁ w).self_of_nhds
  have hg0 : fderiv ℝ (fun v : ℝ² ↦ Real.sqrt (1 - ‖v‖ ^ 2)) 0 = 0 := by
    simpa using (hasFDerivAt_sqrt_one_sub_norm_sq (u := (0 : ℝ²)) (by simp)).fderiv
  rw [paramTangent_def, h0]
  simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, hg0, zero_apply,
    zero_smul, add_zero]
  fin_cases i <;> simp

private lemma paramSecondDeriv_sphereChart_zero (p₀ : ℝ³) (r : ℝ) (e₀ e₁ w : ℝ³)
    (i j : Fin 2) :
    paramSecondDeriv (sphereChart p₀ r e₀ e₁ w) 0 i j = if i = j then (-r) • w else 0 := by
  let g : ℝ² → ℝ := fun u ↦ Real.sqrt (1 - ‖u‖ ^ 2)
  have hg_cd : ContDiffAt ℝ ∞ g 0 :=
    ContDiffAt.sqrt (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt) (by simp)
  let L0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let L1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let ej : ℝ² := EuclideanSpace.single j 1
  let v₀ : ℝ³ := L0 ej • e₀ + L1 ej • e₁
  let ψ : ℝ² → ℝ³ := fun u ↦ r • (v₀ + (fderiv ℝ g u ej) • w)
  have hev_tan : (fun u ↦ paramTangent (sphereChart p₀ r e₀ e₁ w) u j) =ᶠ[𝓝 0] ψ := by
    filter_upwards [fderiv_sphereChart_eventually p₀ r e₀ e₁ w] with u hu
    rw [paramTangent_def, hu]
    simp only [smul_apply, add_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hdiff1 : DifferentiableAt ℝ (fderiv ℝ g) 0 :=
    (hg_cd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hclm : HasFDerivAt (fun u ↦ fderiv ℝ g u ej)
      ((ContinuousLinearMap.apply ℝ ℝ ej).comp (fderiv ℝ (fderiv ℝ g) 0)) 0 :=
    (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp 0 hdiff1.hasFDerivAt
  have hψ : HasFDerivAt ψ
      (r • (((ContinuousLinearMap.apply ℝ ℝ ej).comp
        (fderiv ℝ (fderiv ℝ g) 0)).smulRight w)) 0 :=
    ((hclm.smul_const w).const_add v₀).const_smul r
  rw [paramSecondDeriv_def, hev_tan.fderiv_eq, hψ.fderiv]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,
    show fderiv ℝ (fderiv ℝ g) 0 = -innerSL ℝ from fderiv_fderiv_sqrt_one_sub_norm_sq,
    neg_apply]
  change r • -(innerSL ℝ (EuclideanSpace.single i 1) ej) • w = if i = j then (-r) • w else 0
  have hin : innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) ej = if i = j then (1 : ℝ) else 0 := by
    rw [innerSL_apply_apply]
    change ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ = _
    rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    fin_cases i <;> fin_cases j <;> simp
  rw [hin]
  split_ifs
  · simp [neg_smul]
  · simp

private lemma derivatives_sphereChart (p₀ : ℝ³) (r : ℝ) (e₀ e₁ w : ℝ³) :
    sphereChart p₀ r e₀ e₁ w 0 = p₀ + r • w ∧
    (∀ i : Fin 2, paramTangent (sphereChart p₀ r e₀ e₁ w) 0 i =
      if i = 0 then r • e₀ else r • e₁) ∧
    (∀ i j : Fin 2, paramSecondDeriv (sphereChart p₀ r e₀ e₁ w) 0 i j =
      if i = j then (-r) • w else 0) :=
  ⟨by simp [sphereChart], paramTangent_sphereChart_zero p₀ r e₀ e₁ w,
    paramSecondDeriv_sphereChart_zero p₀ r e₀ e₁ w⟩

private lemma extParabolicFun_mobiusInv_sphereChart {p₀ e₀ e₁ w : ℝ³} {r : ℝ}
    (hw : ‖w‖ = 1) (he0 : ‖e₀‖ = 1) (he1 : ‖e₁‖ = 1)
    (he01 : ⟪e₀, e₁⟫_ℝ = 0) (_he0w : ⟪e₀, w⟫_ℝ = 0) (_he1w : ⟪e₁, w⟫_ℝ = 0)
    (hpars : e₀ 2 ^ 2 + e₁ 2 ^ 2 + w 2 ^ 2 = 1)
    {s : ℝ} (hs : s ^ 2 = 1) (hcross : WithLp.toLp 2 (WithLp.ofLp e₀ ⨯₃ WithLp.ofLp e₁) = s • w)
    (hpLC : p₀ + r • w ∉ lightCone) :
    let φ := sphereChart p₀ r e₀ e₁ w
    let q := minkowskiInner (p₀ + r • w) (p₀ + r • w)
    normalCross φ 0 = (s * r ^ 2) • w ∧
    extParabolicFun (mobiusInv ∘ φ) 0 =
      (r ^ 6 / q ^ 8) * sphereF p₀ r w * sphereG p₀ r w := by
  intro φ q
  obtain ⟨hφ0, htan, hsec⟩ := derivatives_sphereChart p₀ r e₀ e₁ w
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := (contDiffAt_sphereChart p₀ r e₀ e₁ w).of_le (by simp)
  have hnc : normalCross φ 0 = (s * r ^ 2) • w := by
    rw [normalCross_def, htan 0, htan 1]
    simp only [one_ne_zero, ↓reduceIte]
    rw [smul_crossProduct_smul, hcross, smul_smul]
    ring_nf
  have hφLC : φ 0 ∉ lightCone := by change sphereChart p₀ r e₀ e₁ w 0 ∉ lightCone; rwa [hφ0]
  have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq w
    rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  have he0_sq : e₀ 0 ^ 2 + e₀ 1 ^ 2 + e₀ 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq e₀
    rw [he0, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  have he1_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 + e₁ 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq e₁
    rw [he1, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
    simp only [RCLike.inner_apply, conj_trivial] at h
    linarith
  have hE : minkE φ 0 = r ^ 2 * (1 - 2 * e₀ 2 ^ 2) := by
    rw [minkE_def, htan 0]
    simp only [↓reduceIte]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_apply]
    nlinarith [he0_sq]
  have hF : minkF φ 0 = r ^ 2 * (-2 * e₀ 2 * e₁ 2) := by
    rw [minkF_def, htan 0, htan 1]
    simp only [one_ne_zero, ↓reduceIte]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_apply]
    have hin : e₀ 0 * e₁ 0 + e₀ 1 * e₁ 1 + e₀ 2 * e₁ 2 = 0 := by
      have h := he01
      rw [PiLp.inner_apply, Fin.sum_univ_three] at h
      simp only [RCLike.inner_apply, conj_trivial] at h
      linarith
    nlinarith [hin]
  have hG : minkG φ 0 = r ^ 2 * (1 - 2 * e₁ 2 ^ 2) := by
    rw [minkG_def, htan 1]
    simp only [one_ne_zero, ↓reduceIte]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_apply]
    nlinarith [he1_sq]
  have hL : extL φ 0 = -(s * r ^ 3) := by
    rw [extL_def, minkowskiInner_minkNormalCross_eq_inner_normalCross, hnc, hsec 0 0]
    simp only [ite_true, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow]
    ring
  have hM : extM φ 0 = 0 := by
    rw [extM_def, minkowskiInner_minkNormalCross_eq_inner_normalCross, hnc, hsec 0 1]
    simp
  have hN : extN φ 0 = -(s * r ^ 3) := by
    rw [extN_def, minkowskiInner_minkNormalCross_eq_inner_normalCross, hnc, hsec 1 1]
    simp only [ite_true, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow]
    ring
  have hwp : ⟪w, p₀ + r • w⟫_ℝ = p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  have hα : -2 * minkowskiInner (minkNormalCross φ 0) (mobiusInv (φ 0)) =
      -2 * s * r ^ 2 * (p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r) / q := by
    have hφ0' : φ 0 = p₀ + r • w := hφ0
    rw [minkowskiInner_minkNormalCross_eq_inner_normalCross, hnc, hφ0', mobiusInv_def,
      real_inner_smul_left, real_inner_smul_right, hwp]
    change -2 * (s * r ^ 2 * (q⁻¹ * (p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r))) = _
    ring
  have hq_def : q = (p₀ 0 + r * w 0) ^ 2 + (p₀ 1 + r * w 1) ^ 2 - (p₀ 2 + r * w 2) ^ 2 := by
    dsimp [q]
    rw [minkowskiInner_apply]
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hq_ne : minkowskiInner (φ 0) (φ 0) ≠ 0 := hφLC
  have hq_eq : minkowskiInner (φ 0) (φ 0) = q := by
    change minkowskiInner (sphereChart p₀ r e₀ e₁ w 0) (sphereChart p₀ r e₀ e₁ w 0) = q
    rw [hφ0]
  refine ⟨hnc, ?_⟩
  rw [extParabolicFun_mobiusInv hφ_cd hφLC]
  rw [hα, hL, hM, hN, hE, hF, hG, hq_eq]
  have hq_ne' : q ≠ 0 := hq_eq ▸ hq_ne
  have hs' : s ^ 2 = 1 := hs
  have hq_sub : q = p₀ 0 ^ 2 + p₀ 1 ^ 2 - p₀ 2 ^ 2 +
      2 * r * (p₀ 0 * w 0 + p₀ 1 * w 1 - p₀ 2 * w 2) + r ^ 2 * (1 - 2 * w 2 ^ 2) := by
    rw [hq_def]
    linear_combination r ^ 2 * hw_sq
  have hEaddG : (1 - 2 * e₀ 2 ^ 2) + (1 - 2 * e₁ 2 ^ 2) = 2 * w 2 ^ 2 := by
    linear_combination -2 * hpars
  have hEFG : (1 - 2 * e₀ 2 ^ 2) * (1 - 2 * e₁ 2 ^ 2) - (-2 * e₀ 2 * e₁ 2) ^ 2 =
      2 * w 2 ^ 2 - 1 := by
    linear_combination -2 * hpars
  have hpoly :
      ((-q + 2 * r * (p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r) * (1 - 2 * e₀ 2 ^ 2)) *
        (-q + 2 * r * (p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r) * (1 - 2 * e₁ 2 ^ 2)) -
        (2 * r * (p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r) * (-2 * e₀ 2 * e₁ 2)) ^ 2) =
      sphereF p₀ r w * sphereG p₀ r w := by
    set W := p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r
    calc
      ((-q + 2 * r * W * (1 - 2 * e₀ 2 ^ 2)) * (-q + 2 * r * W * (1 - 2 * e₁ 2 ^ 2)) -
          (2 * r * W * (-2 * e₀ 2 * e₁ 2)) ^ 2)
        = q ^ 2 - 2 * q * r * W * ((1 - 2 * e₀ 2 ^ 2) + (1 - 2 * e₁ 2 ^ 2)) +
            4 * r ^ 2 * W ^ 2 *
              ((1 - 2 * e₀ 2 ^ 2) * (1 - 2 * e₁ 2 ^ 2) - (-2 * e₀ 2 * e₁ 2) ^ 2) := by ring
      _ = q ^ 2 - 4 * q * r * W * w 2 ^ 2 + 4 * r ^ 2 * W ^ 2 * (2 * w 2 ^ 2 - 1) := by
          rw [hEaddG, hEFG]; ring
      _ = sphereF p₀ r w * sphereG p₀ r w := by
          rw [hq_sub, sphereF_def, sphereG_def]; dsimp [W]; ring
  rw [sphereF_def, sphereG_def] at hpoly
  rw [sphereF_def, sphereG_def]
  set W := p₀ 0 * w 0 + p₀ 1 * w 1 + p₀ 2 * w 2 + r
  have hnum :
      (-(s * r ^ 3) - -2 * s * r ^ 2 * W / q * (r ^ 2 * (1 - 2 * e₀ 2 ^ 2))) *
          (-(s * r ^ 3) - -2 * s * r ^ 2 * W / q * (r ^ 2 * (1 - 2 * e₁ 2 ^ 2))) -
        (0 - -2 * s * r ^ 2 * W / q * (r ^ 2 * (-2 * e₀ 2 * e₁ 2))) ^ 2 =
      (s ^ 2 * r ^ 6 / q ^ 2) *
        ((-q + 2 * r * W * (1 - 2 * e₀ 2 ^ 2)) * (-q + 2 * r * W * (1 - 2 * e₁ 2 ^ 2)) -
          (2 * r * W * (-2 * e₀ 2 * e₁ 2)) ^ 2) := by
    field_simp [hq_ne']; ring
  change ((-(s * r ^ 3) - -2 * s * r ^ 2 * W / q * (r ^ 2 * (1 - 2 * e₀ 2 ^ 2))) *
      (-(s * r ^ 3) - -2 * s * r ^ 2 * W / q * (r ^ 2 * (1 - 2 * e₁ 2 ^ 2))) -
    (0 - -2 * s * r ^ 2 * W / q * (r ^ 2 * (-2 * e₀ 2 * e₁ 2))) ^ 2) / q ^ 6 = _
  rw [hnum, hs', hpoly]
  field_simp [hq_ne']

/-- Every Euclidean sphere `euclidSphere p₀ r` (`r > 0`) has empty parabolic set. -/
theorem parabolicSet_euclidSphere_eq_empty (p₀ : ℝ³) {r : ℝ} (hr : 0 < r) :
    parabolicSet (euclidSphere p₀ r) = ∅ := by
  ext p
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  have hpS : p ∈ euclidSphere p₀ r := hp.1
  let w : ℝ³ := r⁻¹ • (p - p₀)
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm,
      mem_euclidSphere_iff.mp hpS, inv_mul_cancel₀ hr.ne']
  obtain ⟨e₀, e₁, he0, he1, he01, he0w, he1w, _, _, s, hs, hcross⟩ :=
    exists_orthonormal_tangentFrame hw
  let φ := sphereChart p₀ r e₀ e₁ w
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := (contDiffAt_sphereChart p₀ r e₀ e₁ w).of_le (by simp)
  have hφ0 : φ 0 = p := by
    change sphereChart p₀ r e₀ e₁ w 0 = p
    rw [(derivatives_sphereChart p₀ r e₀ e₁ w).1]
    simp [w, smul_smul, mul_inv_cancel₀ hr.ne']
  have hnc_eq : normalCross φ 0 = (s * r ^ 2) • w := by
    rw [normalCross_def, (derivatives_sphereChart p₀ r e₀ e₁ w).2.1 0,
      (derivatives_sphereChart p₀ r e₀ e₁ w).2.1 1]
    simp only [one_ne_zero, ↓reduceIte]
    rw [smul_crossProduct_smul, hcross, smul_smul]
    ring_nf
  have hs_ne : s ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hs; norm_num at hs
  have hφnc : normalCross φ 0 ≠ 0 := by
    rw [hnc_eq]
    refine smul_ne_zero (mul_ne_zero hs_ne (pow_ne_zero 2 hr.ne')) ?_
    exact norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hφS : ∀ᶠ u in 𝓝 0, φ u ∈ euclidSphere p₀ r :=
    Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 one_pos) fun u hu ↦
      sphereChart_mem_sphere hr he0 he1 hw he01 he0w he1w
        (by simpa [Metric.mem_closedBall] using hu)
  have hext : extParabolicFun φ 0 = 0 :=
    (mem_parabolicSet_iff_of_submanifold (r := ∞) (by simp)
      (isEmbeddedSubmanifold_euclidSphere p₀ hr) hφ_cd hφ0 hφnc hφS).mp hp
  have hL : extL φ 0 = -(s * r ^ 3) := by
    rw [extL_def, minkowskiInner_minkNormalCross_eq_inner_normalCross, hnc_eq,
      (derivatives_sphereChart p₀ r e₀ e₁ w).2.2 0 0]
    simp only [ite_true, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow]
    ring
  have hM : extM φ 0 = 0 := by
    rw [extM_def, minkowskiInner_minkNormalCross_eq_inner_normalCross,
      (derivatives_sphereChart p₀ r e₀ e₁ w).2.2 0 1]
    simp
  have hN : extN φ 0 = -(s * r ^ 3) := by
    rw [extN_def, minkowskiInner_minkNormalCross_eq_inner_normalCross, hnc_eq,
      (derivatives_sphereChart p₀ r e₀ e₁ w).2.2 1 1]
    simp only [ite_true, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hw, one_pow]
    ring
  rw [extParabolicFun_def, hL, hM, hN] at hext
  have hs_pow : s ^ 2 * r ^ 6 = 0 := by linarith
  rw [hs, one_mul] at hs_pow
  exact pow_ne_zero 6 hr.ne' hs_pow

/-- Pointwise parabolic-set criterion on `invertedSphere p₀ r`: for `w : ℝ³` with `‖w‖ = 1`
and `p₀ + r • w ∉ lightCone`, `mobiusInv (p₀ + r • w) ∈ parabolicSet (invertedSphere p₀ r)` if and
only if `sphereF p₀ r w = 0 ∨ sphereG p₀ r w = 0`. -/
theorem mem_parabolicSet_invertedSphere_iff {p₀ w : ℝ³} {r : ℝ} (hr : 0 < r)
    (hw : ‖w‖ = 1) (hpLC : p₀ + r • w ∉ lightCone) :
    mobiusInv (p₀ + r • w) ∈ parabolicSet (invertedSphere p₀ r) ↔
      sphereF p₀ r w = 0 ∨ sphereG p₀ r w = 0 := by
  obtain ⟨e₀, e₁, he0, he1, he01, he0w, he1w, hpars, _, s, hs, hcross⟩ :=
    exists_orthonormal_tangentFrame hw
  let φ := sphereChart p₀ r e₀ e₁ w
  let ψ := mobiusInv ∘ φ
  have hφ_cd : ContDiffAt ℝ 2 φ 0 := (contDiffAt_sphereChart p₀ r e₀ e₁ w).of_le (by simp)
  have hφ0 : φ 0 = p₀ + r • w := (derivatives_sphereChart p₀ r e₀ e₁ w).1
  have hφLC : φ 0 ∉ lightCone := by rwa [hφ0]
  have hm_cd : ContDiffAt ℝ 2 mobiusInv (φ 0) :=
    (contDiffAt_mobiusInv hφLC).of_le (by simp)
  have hψ_cd : ContDiffAt ℝ 2 ψ 0 := hm_cd.comp 0 hφ_cd
  have hψ0 : ψ 0 = mobiusInv (p₀ + r • w) := by simp [ψ, hφ0]
  obtain ⟨hnc, hext⟩ := extParabolicFun_mobiusInv_sphereChart hw he0 he1 he01 he0w he1w hpars
    hs hcross hpLC
  have hφnc : normalCross φ 0 ≠ 0 := by
    rw [hnc]
    have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, zero_pow two_ne_zero] at hs; norm_num at hs
    refine smul_ne_zero (mul_ne_zero hs_ne (pow_ne_zero 2 hr.ne')) ?_
    exact norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hψnc : normalCross ψ 0 ≠ 0 :=
    (normalCross_mobiusInv_ne_zero_iff (hφ_cd.differentiableAt (by norm_num)) hφLC).mpr hφnc
  have hψS : ∀ᶠ u in 𝓝 0, ψ u ∈ invertedSphere p₀ r := by
    have hball : ∀ᶠ u in 𝓝 0, φ u ∈ euclidSphere p₀ r :=
      Filter.eventually_of_mem (Metric.closedBall_mem_nhds 0 one_pos) fun u hu ↦
        sphereChart_mem_sphere hr he0 he1 hw he01 he0w he1w
          (by simpa [Metric.mem_closedBall] using hu)
    have hnlc : ∀ᶠ u in 𝓝 0, φ u ∉ lightCone :=
      (continuous_minkowskiInner_self.continuousAt.comp hφ_cd.continuousAt).eventually_ne hφLC
    filter_upwards [hball, hnlc] with u huS huLC
    change mobiusInv (φ u) ∈ invertedSphere p₀ r
    rw [invertedSphere_eq_image]
    exact ⟨φ u, ⟨huS, huLC⟩, rfl⟩
  rw [mem_parabolicSet_iff_of_submanifold (r := ∞) (by simp)
    (isEmbeddedSubmanifold_invertedSphere p₀ hr) hψ_cd hψ0 hψnc hψS]
  change extParabolicFun (mobiusInv ∘ φ) 0 = 0 ↔ _
  rw [hext]
  have hq : minkowskiInner (p₀ + r • w) (p₀ + r • w) ≠ 0 := hpLC
  have hfac : r ^ 6 / minkowskiInner (p₀ + r • w) (p₀ + r • w) ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 6 hr.ne') (pow_ne_zero 8 hq)
  rw [mul_assoc, mul_eq_zero, or_iff_right hfac, mul_eq_zero]

end SphereCalculus

/-! ### 2. Counterexample (`\ref{fig:inv_esfera}`) and Theorem `\ref{teo:inv_cp}` -/

section InverseSphereParabolic

/-- Explicit point `q_ex = (3/4, √15 / 12, 0)` on `invertedSphere (2, 0, 0) 1` belonging to its
parabolic set (Section 4, Figure `\ref{fig:inv_esfera}`). -/
noncomputable def invSphereExPoint : ℝ³ := !₂[3 / 4, Real.sqrt 15 / 12, 0]

/-- Definitional unfolding of `invSphereExPoint`. -/
theorem invSphereExPoint_def :
    invSphereExPoint = (!₂[3 / 4, Real.sqrt 15 / 12, 0] : ℝ³) := rfl

private noncomputable def invSphereExW : ℝ³ := !₂[-7 / 8, Real.sqrt 15 / 8, 0]

private lemma invSphereExW_norm : ‖invSphereExW‖ = 1 := by
  have hn : ‖invSphereExW‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, invSphereExW, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hs : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    linear_combination hs / 64
  nlinarith [norm_nonneg invSphereExW, hn]

private lemma invSphereExPoint_eq_mobiusInv :
    invSphereExPoint = mobiusInv ((!₂[2, 0, 0] : ℝ³) + (1 : ℝ) • invSphereExW) := by
  have hs : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hmink : minkowskiInner ((!₂[2, 0, 0] : ℝ³) + (1 : ℝ) • invSphereExW)
      ((!₂[2, 0, 0] : ℝ³) + (1 : ℝ) • invSphereExW) = 3 / 2 := by
    rw [minkowskiInner_apply]
    simp only [invSphereExW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination hs / 64
  ext i
  rw [mobiusInv_def, hmink]
  fin_cases i <;>
    simp [invSphereExPoint, invSphereExW] <;>
    ring

/-- `invSphereExPoint ∈ invertedSphere (!₂[2, 0, 0]) 1`. -/
theorem invSphereExPoint_mem_invertedSphere :
    invSphereExPoint ∈ invertedSphere (!₂[2, 0, 0] : ℝ³) 1 := by
  have hpS : ((!₂[2, 0, 0] : ℝ³) + (1 : ℝ) • invSphereExW) ∈
      euclidSphere (!₂[2, 0, 0] : ℝ³) 1 := by
    rw [mem_euclidSphere_iff, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_one,
      one_mul, invSphereExW_norm]
  have hpLC : ((!₂[2, 0, 0] : ℝ³) + (1 : ℝ) • invSphereExW) ∉ lightCone := by
    rw [mem_lightCone_iff, minkowskiInner_apply]
    simp only [invSphereExW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hs : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    intro h0
    have hval : (2 + -7 / 8 : ℝ) * (2 + -7 / 8) +
        (0 + Real.sqrt 15 / 8) * (0 + Real.sqrt 15 / 8) - (0 + 0) * (0 + 0) = 3 / 2 := by
      linear_combination hs / 64
    linarith
  rw [invSphereExPoint_eq_mobiusInv, invertedSphere_eq_image]
  exact ⟨_, ⟨hpS, hpLC⟩, rfl⟩

/-- `invSphereExPoint ∈ parabolicSet (invertedSphere (!₂[2, 0, 0]) 1)`
(Section 4, `\ref{fig:inv_esfera}` counterexample). -/
theorem invSphereExPoint_mem_parabolicSet :
    invSphereExPoint ∈ parabolicSet (invertedSphere (!₂[2, 0, 0] : ℝ³) 1) := by
  have hs : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hpLC : ((!₂[2, 0, 0] : ℝ³) + (1 : ℝ) • invSphereExW) ∉ lightCone := by
    rw [mem_lightCone_iff, minkowskiInner_apply]
    simp only [invSphereExW, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    intro h0
    have hval : ((2 + -7 / 8 : ℝ) * (2 + -7 / 8) +
        (0 + Real.sqrt 15 / 8) * (0 + Real.sqrt 15 / 8) - (0 + 0) * (0 + 0)) = 3 / 2 := by
      linear_combination hs / 64
    linarith
  rw [invSphereExPoint_eq_mobiusInv,
    mem_parabolicSet_invertedSphere_iff one_pos invSphereExW_norm hpLC]
  right
  simp only [sphereG_def, invSphereExW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Non-preservation of the parabolic set: `parabolicSet (euclidSphere (!₂[2, 0, 0]) 1) = ∅`,
whereas `parabolicSet (invertedSphere (!₂[2, 0, 0]) 1)` is nonempty. -/
theorem euclidSphere_not_preserve_parabolicSet :
    parabolicSet (euclidSphere (!₂[2, 0, 0] : ℝ³) 1) = ∅ ∧
      (parabolicSet (invertedSphere (!₂[2, 0, 0] : ℝ³) 1)).Nonempty :=
  ⟨parabolicSet_euclidSphere_eq_empty _ one_pos,
    ⟨invSphereExPoint, invSphereExPoint_mem_parabolicSet⟩⟩

/-- **Counterexample to unguarded `\ref{teo:inv_cp}` at `p₀ = 0`** (`M_bius_Inversion.tex:490-492`):
for the origin-centered sphere `euclidSphere 0 r` (`r > 0`), neither `0 > 2r + r` nor `0 > 2r + r`
holds, yet the parabolic set of `invertedSphere 0 r` is empty (`sphereF 0 r w > 0` and
`sphereG 0 r w = -3⟨p, p⟩ ≠ 0`). -/
theorem parabolicSet_invertedSphere_zero_empty {r : ℝ} (hr : 0 < r) :
    parabolicSet (invertedSphere (0 : ℝ³) r) = ∅ ∧
      ¬ (2 * r + Real.sqrt ((0 : ℝ) ^ 2 + r ^ 2) < Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2)) ∧
      ¬ (2 * r + Real.sqrt ((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + r ^ 2) < |(0 : ℝ)|) := by
  refine ⟨?_, ?_, ?_⟩
  · ext q
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hq
    obtain ⟨hqLC, hpS⟩ := mem_invertedSphere_iff.mp hq.1
    set p := mobiusInv q
    have hpLC : p ∉ lightCone := mobiusInv_mem_compl_lightCone hqLC
    have hqp : mobiusInv p = q := mobiusInv_mobiusInv hqLC
    let w : ℝ³ := r⁻¹ • p
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        show ‖p‖ = dist p 0 from (dist_zero_right p).symm, mem_euclidSphere_iff.mp hpS,
        inv_mul_cancel₀ hr.ne']
    have hp_eq : (0 : ℝ³) + r • w = p := by
      rw [zero_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hpar := (mem_parabolicSet_invertedSphere_iff (p₀ := 0) hr hw
      (hp_eq.symm ▸ hpLC)).mp (by rwa [hp_eq, hqp])
    have hf_pos : 0 < sphereF (0 : ℝ³) r w := by
      simp only [sphereF_def, PiLp.zero_apply, neg_zero, zero_pow two_ne_zero]
      nlinarith [sq_pos_of_ne_zero hr.ne', sq_nonneg (w 2)]
    have hg_ne : sphereG (0 : ℝ³) r w ≠ 0 := by
      have hw_sq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
        have h := real_inner_self_eq_norm_sq w
        rw [hw, one_pow, PiLp.inner_apply, Fin.sum_univ_three] at h
        simp only [RCLike.inner_apply, conj_trivial] at h
        linarith
      have hmink : minkowskiInner p p = r ^ 2 * (1 - 2 * w 2 ^ 2) := by
        rw [← hp_eq, zero_add, minkowskiInner_smul_left, minkowskiInner_smul_right,
          minkowskiInner_apply]
        calc r * (r * (w 0 * w 0 + w 1 * w 1 - w 2 * w 2))
            = r ^ 2 * ((w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - 2 * w 2 ^ 2) := by ring
          _ = r ^ 2 * (1 - 2 * w 2 ^ 2) := by rw [hw_sq]
      have hg_eq : sphereG (0 : ℝ³) r w = -3 * minkowskiInner p p := by
        simp only [sphereG_def, PiLp.zero_apply]
        rw [hmink]
        ring
      rw [hg_eq, mul_ne_zero_iff]
      exact ⟨by norm_num, hpLC⟩
    rcases hpar with hf | hg
    · linarith
    · exact hg_ne hg
  · norm_num; have hsq : 0 ≤ Real.sqrt (r ^ 2) := Real.sqrt_nonneg _; linarith
  · norm_num; have hsq : 0 ≤ Real.sqrt (r ^ 2) := Real.sqrt_nonneg _; linarith

/-- Disproof of the unguarded statement of Theorem `\ref{teo:inv_cp}`
(`M_bius_Inversion.tex:490-492`) without the hypothesis `p₀ ≠ 0`, witnessed at `p₀ = 0`, `r = 1`. -/
theorem not_parabolicSet_invertedSphere_empty_iff_all :
    ¬ ∀ (p₀ : ℝ³) {r : ℝ}, 0 < r →
        (parabolicSet (invertedSphere p₀ r) = ∅ ↔
          2 * r + Real.sqrt (p₀ 2 ^ 2 + r ^ 2) < Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2) ∨
          2 * r + Real.sqrt (p₀ 0 ^ 2 + p₀ 1 ^ 2 + r ^ 2) < |p₀ 2|) := by
  intro hall
  obtain ⟨hemp, h1, h2⟩ := parabolicSet_invertedSphere_zero_empty one_pos
  have hor := (hall (0 : ℝ³) one_pos).mp hemp
  simp only [PiLp.zero_apply] at hor
  exact hor.elim h1 h2

end InverseSphereParabolic

end Papers.arxiv_2211_10323
