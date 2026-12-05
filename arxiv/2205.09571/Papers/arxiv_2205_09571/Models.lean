module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyang Liu, Xiantao Xiao, Liwei Zhang,
   "Augmented Lagrangian Methods for Time-varying Constrained Online Convex Optimization",
   arXiv:2205.09571, https://arxiv.org/abs/2205.09571. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09571.Problem
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Tactic

/-!
# Conservative Lower Models and Convex Quadratic Forms

Formalizes the conservative lower model constructions of Section 2.3 and supporting convex
quadratic form theory from Liu, Xiao, and Zhang, *Augmented Lagrangian Methods for Time-varying
Constrained Online Convex Optimization* (`arXiv:2205.09571`), under standard Lean axioms:

1. **Conservative lower models** (`linModelF`, `linModelG`, `quadLinModelF`, `truncModelF`,
   `plainModelF`, `plainModelG`): global convexity, domination, anchor agreement, pointwise
   model comparison inequalities (`linModelF_le_quadLinModelF`, `linModelF_le_truncModelF`),
   uniform constraint bounds (`isGlobalLowerModel_*`, `exists_νg_*`), finite-dimensional
   subgradient selectors (`exists_subgrad_selectors_of_hasBoundedSubgrad`), and uniform
   constraint bounds (`exists_uniform_constraint_bound`).
2. **Convex quadratic forms** (`quadFormObj`): global convexity (`convexOn_quadFormObj`) and
   exact unique Hilbert-space subgradient characterization (`hilbertSubdiff_quadFormObj`).

The concrete Section 4 applications (online network resource allocation, online logistic
regression, and delayed online QCQP) live in `Examples.lean` and `LogisticRegression.lean`.

## Main declarations

- `Papers.arxiv_2205_09571.hilbertSubdiff_inner_add_const`.
- `Papers.arxiv_2205_09571.linModelF`, `linModelG`, `isGlobalLowerModel_linModel`,
  `exists_νg_linModel`, `hilbertSubdiff_add_sq_le_of_strongConvexOn`, `quadLinModelF`,
  `linModelF_le_quadLinModelF`, `isGlobalLowerModel_quadLinModel`, `exists_νg_quadLinModel`,
  `truncModelF`, `linModelF_le_truncModelF`, `isGlobalLowerModel_truncModel`,
  `exists_νg_truncModel`, `plainModelF`, `plainModelG`, `isGlobalLowerModel_plainModel`,
  `exists_subgrad_selectors_of_hasBoundedSubgrad`, `exists_uniform_constraint_bound`,
  `exists_νg_plainModel`.
- `Papers.arxiv_2205_09571.quadFormObj`, `convexOn_quadFormObj`, `hilbertSubdiff_quadFormObj`.

## Source correspondence

Corresponds to Section 2.3 (Linearized, Quadratic-linearized, Truncated, and Plain models) of
`arXiv:2205.09571`, together with convex quadratic form helpers used by the Section 4 examples.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators InnerProductSpace Matrix Topology

namespace Papers.arxiv_2205_09571

/-! ### Helper lemmas for affine functions and Euclidean coordinates -/

section Helpers

private lemma convexOn_const_add_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (u x : E) : ConvexOn ℝ Set.univ (fun y ↦ c + ⟪u, y - x⟫_ℝ) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
  have hvec : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
    calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
      _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  rw [hvec, inner_add_right, real_inner_smul_right, real_inner_smul_right]; linarith

private lemma abs_apply_le_norm_euclidean {p : ℕ} (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    |v i| ≤ ‖v‖ := by
  have h1 := apply_le_norm_euclidean v i
  have h2 : -v i ≤ ‖v‖ := by simpa [norm_neg] using apply_le_norm_euclidean (-v) i
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma euclideanSpace_norm_le_of_coord_abs_le {p : ℕ} {v : EuclideanSpace ℝ (Fin p)}
    {B : ℝ} (hB : 0 ≤ B) (hv : ∀ i : Fin p, |v i| ≤ B) : ‖v‖ ≤ √(p : ℝ) * B := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg p)]
  calc ∑ i : Fin p, v i ^ 2
      ≤ ∑ _i : Fin p, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]; exact sq_le_sq' (by linarith [abs_nonneg (v i)]) (hv i)
    _ = (p : ℝ) * B ^ 2 := by simp

/-- Characterization of the Hilbert-space subdifferential of an affine inner-product functional. -/
theorem hilbertSubdiff_inner_add_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) (c : ℝ) (x : E) :
    ∀ u : E, u ∈ Optimization.hilbertSubdiff (fun z ↦ ⟪a, z⟫_ℝ + c) x ↔ u = a := by
  intro u; rw [Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro hu
    have hspec := hu (x + (u - a)); rw [add_sub_cancel_left, inner_add_right] at hspec
    have hle : ⟪u - a, u - a⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (u - a)])
      (norm_nonneg _)))
  · rintro rfl y; rw [inner_sub_right]; linarith

end Helpers

/-! ### Section 2.3: Conservative lower models and uniform constraint bounds -/

section ConservativeLowerModels

/-- Linearized lower model `F_{t, x}(y) = f_t(x) + ⟪u_{t, x}, y - x⟫_ℝ`. -/
noncomputable def linModelF {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x y : E) : ℝ :=
  f t x + ⟪u t x, y - x⟫_ℝ

/-- Definitional unfolding of `linModelF`. -/
theorem linModelF_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) :
    linModelF f u = fun t x y ↦ f t x + ⟪u t x, y - x⟫_ℝ := rfl

/-- Pointwise evaluation of `linModelF`. -/
@[simp, grind =]
theorem linModelF_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x y : E) :
    linModelF f u t x y = f t x + ⟪u t x, y - x⟫_ℝ := rfl

/-- Linearized constraint lower model
`G^{(i)}_{t, x}(y) = g_t^{(i)}(x) + ⟪v_{t, x}^{(i)}, y - x⟫_ℝ`. -/
noncomputable def linModelG {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (v : ℕ → E → Fin p → E)
    (t : ℕ) (x y : E) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i ↦ g t x i + ⟪v t x i, y - x⟫_ℝ)

/-- Definitional unfolding of `linModelG`. -/
theorem linModelG_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ}
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (v : ℕ → E → Fin p → E) :
    linModelG g v = fun t x y ↦ WithLp.toLp 2 (fun i ↦ g t x i + ⟪v t x i, y - x⟫_ℝ) := rfl

/-- Coordinatewise evaluation of `linModelG`. -/
@[simp, grind =]
theorem linModelG_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {p : ℕ}
    (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (v : ℕ → E → Fin p → E)
    (t : ℕ) (x y : E) (i : Fin p) :
    linModelG g v t x y i = g t x i + ⟪v t x i, y - x⟫_ℝ := rfl

/-- Global convexity of `linModelF f u t x`. -/
theorem convexOn_linModelF {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x : E) :
    ConvexOn ℝ Set.univ (linModelF f u t x) :=
  convexOn_const_add_inner (f t x) (u t x) x

/-- Global coordinatewise convexity of `linModelG g v t x · i`. -/
theorem convexOn_linModelG {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p)) (v : ℕ → E → Fin p → E)
    (t : ℕ) (x : E) (i : Fin p) :
    ConvexOn ℝ Set.univ (fun y ↦ linModelG g v t x y i) :=
  convexOn_const_add_inner (g t x i) (v t x i) x

/-- Verification that the linearized model satisfies `IsGlobalLowerModel` given subgradient
selectors and a uniform bound `νg > 0` on `C`. -/
theorem isGlobalLowerModel_linModel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {u : ℕ → E → E} {v : ℕ → E → Fin p → E}
    {T : ℕ} {νg : ℝ} (hνg_pos : 0 < νg)
    (hu : ∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x)
    (hνg : ∀ t < T, ∀ x ∈ C, ∀ y ∈ C, ‖linModelG g v t x y‖ ≤ νg) :
    IsGlobalLowerModel C f g (linModelF f u) (linModelG g v) T νg := by
  rw [isGlobalLowerModel_def]
  exact ⟨hνg_pos, fun t ht x hx ↦ ⟨convexOn_linModelF f u t x,
    fun y ↦ (Optimization.mem_hilbertSubdiff_iff.mp (hu t ht x hx)) y, by simp [linModelF_apply],
    fun i ↦ ⟨convexOn_linModelG g v t x i,
      fun y ↦ (Optimization.mem_hilbertSubdiff_iff.mp (hv t ht x hx i)) y,
      by simp [linModelG_apply]⟩, hνg t ht x hx⟩⟩

private lemma linModelG_norm_bound_of_hasBoundedSubgrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {v : ℕ → E → Fin p → E}
    {T : ℕ} {D κf κg : ℝ} {x₀ : E} (hx₀ : x₀ ∈ C)
    (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x) :
    ∀ t < T, ∀ x ∈ C, ∀ y ∈ C,
      ‖linModelG g v t x y‖ ≤ √(p : ℝ) * ((∑ s ∈ Finset.range T, ‖g s x₀‖) + 2 * κg * D) + 1 := by
  rw [hasBoundedDiam_def] at hD; rw [hasBoundedSubgrad_def] at hSub
  intro t ht x hx y hy
  have hv_bound : ∀ z ∈ C, ∀ i : Fin p, ‖v t z i‖ ≤ κg := fun z hz i ↦
    ((hSub.2.2 t ht).2.2 z hz).2 i (v t z i) (hv t ht z hz i)
  have hsum_nn : 0 ≤ ∑ s ∈ Finset.range T, ‖g s x₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hB_nn : 0 ≤ (∑ s ∈ Finset.range T, ‖g s x₀‖) + 2 * κg * D := by
    have : 0 ≤ κg * D := mul_nonneg hSub.2.1.le hD.1.le; linarith
  have hcoord : ∀ i : Fin p,
      |linModelG g v t x y i| ≤ (∑ s ∈ Finset.range T, ‖g s x₀‖) + 2 * κg * D := fun i ↦ by
    have hdiff := (Optimization.abs_sub_le_of_mem_hilbertSubdiff (hv t ht x hx i)
      (hv t ht x₀ hx₀ i)).trans (mul_le_mul (max_le (hv_bound x hx i) (hv_bound x₀ hx₀ i))
      (hD.2 x hx x₀ hx₀) (norm_nonneg _) hSub.2.1.le)
    have hx₀_le : |g t x₀ i| ≤ ∑ s ∈ Finset.range T, ‖g s x₀‖ :=
      (abs_apply_le_norm_euclidean (g t x₀) i).trans
        (Finset.single_le_sum (fun s _ ↦ norm_nonneg (g s x₀)) (Finset.mem_range.mpr ht))
    have htri : |g t x i| ≤ |g t x i - g t x₀ i| + |g t x₀ i| := by
      simpa [sub_add_cancel] using abs_add_le (g t x i - g t x₀ i) (g t x₀ i)
    have hlin_le : |⟪v t x i, y - x⟫_ℝ| ≤ κg * D := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hv_bound x hx i) (hD.2 y hy x hx) (norm_nonneg _) hSub.2.1.le)
    have htri2 : |linModelG g v t x y i| ≤ |g t x i| + |⟪v t x i, y - x⟫_ℝ| := by
      rw [linModelG_apply]; exact abs_add_le _ _
    linarith
  exact (euclideanSpace_norm_le_of_coord_abs_le hB_nn hcoord).trans (by linarith)

/-- Existence of a positive uniform bound `νg > 0` making `(linModelF, linModelG)` a global
lower model whenever `C` is nonempty with bounded diameter and bounded subgradients. -/
theorem exists_νg_linModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {u : ℕ → E → E} {v : ℕ → E → Fin p → E} {T : ℕ} {D κf κg : ℝ}
    (hC_ne : C.Nonempty) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hu : ∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x) :
    ∃ νg > 0, IsGlobalLowerModel C f g (linModelF f u) (linModelG g v) T νg := by
  obtain ⟨x₀, hx₀⟩ := hC_ne
  let νg : ℝ := √(p : ℝ) * ((∑ s ∈ Finset.range T, ‖g s x₀‖) + 2 * κg * D) + 1
  have hD' := (hasBoundedDiam_def C D).mp hD
  have hSub' := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  have hνg_pos : 0 < νg := by
    have h1 : 0 ≤ ∑ s ∈ Finset.range T, ‖g s x₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ κg * D := mul_nonneg hSub'.2.1.le hD'.1.le
    have h3 : 0 ≤ √(p : ℝ) * ((∑ s ∈ Finset.range T, ‖g s x₀‖) + 2 * κg * D) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    dsimp only [νg]; linarith
  exact ⟨νg, hνg_pos, isGlobalLowerModel_linModel hνg_pos hu hv
    (linModelG_norm_bound_of_hasBoundedSubgrad hx₀ hD hSub hv)⟩

/-- First-order quadratic lower bound for a strongly convex function at any Hilbert subgradient,
proved via directional segment limits on `𝓝[>] 0`. -/
theorem hilbertSubdiff_add_sq_le_of_strongConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {φ : E → ℝ} {ι : ℝ} {x u : E}
    (hι : 0 ≤ ι) (hφ : StrongConvexOn Set.univ ι φ)
    (hu : u ∈ Optimization.hilbertSubdiff φ x) (y : E) :
    φ x + ⟪u, y - x⟫_ℝ + (ι / 2) * ‖y - x‖ ^ 2 ≤ φ y := by
  have hslope : ∀ a ∈ Ioo (0 : ℝ) 1,
      ⟪u, y - x⟫_ℝ + (1 - a) * ((ι / 2) * ‖y - x‖ ^ 2) ≤ φ y - φ x := fun a ha ↦ by
    set z : E := (1 - a) • x + a • y
    have hsub := (Optimization.mem_hilbertSubdiff_iff.mp hu) z
    have hzx : z - x = a • (y - x) := by dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
    have hsc := hφ.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ha.2.le) ha.1.le
      (sub_add_cancel 1 a)
    simp only [smul_eq_mul, norm_sub_rev x y] at hsc; rw [hzx, real_inner_smul_right] at hsub
    exact le_of_mul_le_mul_left (by linarith) ha.1
  have htend : Tendsto (fun a : ℝ ↦ ⟪u, y - x⟫_ℝ + (1 - a) * ((ι / 2) * ‖y - x‖ ^ 2))
      (𝓝[>] 0) (𝓝 (⟪u, y - x⟫_ℝ + (1 - 0) * ((ι / 2) * ‖y - x‖ ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  have hlim := le_of_tendsto htend (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hslope)
  have hι_div : 0 ≤ ι / 2 := div_nonneg hι zero_le_two
  linarith

/-- Quadratic-linearized lower model
`F_{t, x}(y) = f_t(x) + ⟪u_{t, x}, y - x⟫_ℝ + (ι / 2) * ‖y - x‖ ^ 2`. -/
noncomputable def quadLinModelF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (ι : ℝ) (t : ℕ) (x y : E) : ℝ :=
  f t x + ⟪u t x, y - x⟫_ℝ + (ι / 2) * ‖y - x‖ ^ 2

/-- Definitional unfolding of `quadLinModelF`. -/
theorem quadLinModelF_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (ι : ℝ) :
    quadLinModelF f u ι = fun t x y ↦ f t x + ⟪u t x, y - x⟫_ℝ + (ι / 2) * ‖y - x‖ ^ 2 := rfl

/-- Pointwise evaluation of `quadLinModelF`. -/
@[simp, grind =]
theorem quadLinModelF_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (ι : ℝ) (t : ℕ) (x y : E) :
    quadLinModelF f u ι t x y = f t x + ⟪u t x, y - x⟫_ℝ + (ι / 2) * ‖y - x‖ ^ 2 := rfl

/-- Pointwise tightening: for `0 ≤ ι`, the quadratic-linearized model dominates the linearized
model everywhere. -/
theorem linModelF_le_quadLinModelF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) {ι : ℝ} (hι : 0 ≤ ι) (t : ℕ) (x y : E) :
    linModelF f u t x y ≤ quadLinModelF f u ι t x y := by
  rw [linModelF_apply, quadLinModelF_apply]
  have hnn : 0 ≤ (ι / 2) * ‖y - x‖ ^ 2 := by positivity
  linarith

/-- Global convexity of `quadLinModelF f u ι t x` whenever `0 ≤ ι`. -/
theorem convexOn_quadLinModelF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) {ι : ℝ} (hι : 0 ≤ ι) (t : ℕ) (x : E) :
    ConvexOn ℝ Set.univ (quadLinModelF f u ι t x) :=
  (convexOn_const_add_inner (f t x) (u t x) x).add
    (((Optimization.strongConvexOn_norm_sub_sq convex_univ x).convexOn
      (fun r ↦ by positivity)).smul (div_nonneg hι zero_le_two))

/-- Verification that `(quadLinModelF, linModelG)` satisfies `IsGlobalLowerModel` when each
`f t` is `ι`-strongly convex (`0 ≤ ι`). -/
theorem isGlobalLowerModel_quadLinModel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {u : ℕ → E → E} {v : ℕ → E → Fin p → E}
    {ι : ℝ} {T : ℕ} {νg : ℝ} (hι : 0 ≤ ι) (hνg_pos : 0 < νg)
    (hf_sc : ∀ t < T, StrongConvexOn Set.univ ι (f t))
    (hu : ∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x)
    (hνg : ∀ t < T, ∀ x ∈ C, ∀ y ∈ C, ‖linModelG g v t x y‖ ≤ νg) :
    IsGlobalLowerModel C f g (quadLinModelF f u ι) (linModelG g v) T νg := by
  rw [isGlobalLowerModel_def]
  exact ⟨hνg_pos, fun t ht x hx ↦ ⟨convexOn_quadLinModelF f u hι t x,
    fun y ↦ hilbertSubdiff_add_sq_le_of_strongConvexOn hι (hf_sc t ht) (hu t ht x hx) y,
    by simp [quadLinModelF_apply], fun i ↦ ⟨convexOn_linModelG g v t x i,
      fun y ↦ (Optimization.mem_hilbertSubdiff_iff.mp (hv t ht x hx i)) y,
      by simp [linModelG_apply]⟩, hνg t ht x hx⟩⟩

/-- Existence of `νg > 0` making `(quadLinModelF, linModelG)` a global lower model. -/
theorem exists_νg_quadLinModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {u : ℕ → E → E} {v : ℕ → E → Fin p → E} {ι : ℝ} {T : ℕ} {D κf κg : ℝ}
    (hι : 0 ≤ ι) (hC_ne : C.Nonempty) (hD : HasBoundedDiam C D)
    (hSub : HasBoundedSubgrad C f g T κf κg) (hf_sc : ∀ t < T, StrongConvexOn Set.univ ι (f t))
    (hu : ∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x) :
    ∃ νg > 0, IsGlobalLowerModel C f g (quadLinModelF f u ι) (linModelG g v) T νg := by
  obtain ⟨νg, hνg_pos, hlin⟩ := exists_νg_linModel hC_ne hD hSub hu hv
  rw [isGlobalLowerModel_def] at hlin
  exact ⟨νg, hνg_pos, isGlobalLowerModel_quadLinModel hι hνg_pos hf_sc hu hv
    fun t ht x hx y hy ↦ (hlin.2 t ht x hx).2.2.2.2 y hy⟩

/-- Truncated lower model `F_{t, x}(y) = max (f_t(x) + ⟪u_{t, x}, y - x⟫_ℝ) 0`. -/
noncomputable def truncModelF {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x y : E) : ℝ := max (f t x + ⟪u t x, y - x⟫_ℝ) 0

/-- Definitional unfolding of `truncModelF`. -/
theorem truncModelF_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) :
    truncModelF f u = fun t x y ↦ max (f t x + ⟪u t x, y - x⟫_ℝ) 0 := rfl

/-- Pointwise evaluation of `truncModelF`. -/
@[simp, grind =]
theorem truncModelF_apply {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x y : E) :
    truncModelF f u t x y = max (f t x + ⟪u t x, y - x⟫_ℝ) 0 := rfl

/-- Pointwise tightening: the truncated model dominates the linearized model everywhere. -/
theorem linModelF_le_truncModelF {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x y : E) :
    linModelF f u t x y ≤ truncModelF f u t x y := by
  rw [linModelF_apply, truncModelF_apply]
  exact le_max_left _ _

/-- Global convexity of `truncModelF f u t x`. -/
theorem convexOn_truncModelF {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E → ℝ) (u : ℕ → E → E) (t : ℕ) (x : E) :
    ConvexOn ℝ Set.univ (truncModelF f u t x) :=
  Optimization.convexOn_posPart_comp (convexOn_const_add_inner (f t x) (u t x) x)

/-- Verification that `(truncModelF, linModelG)` satisfies `IsGlobalLowerModel` when all
`f t` are globally nonnegative. -/
theorem isGlobalLowerModel_truncModel {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {u : ℕ → E → E} {v : ℕ → E → Fin p → E}
    {T : ℕ} {νg : ℝ} (hνg_pos : 0 < νg) (hf_nn : ∀ t < T, ∀ y : E, 0 ≤ f t y)
    (hu : ∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x)
    (hνg : ∀ t < T, ∀ x ∈ C, ∀ y ∈ C, ‖linModelG g v t x y‖ ≤ νg) :
    IsGlobalLowerModel C f g (truncModelF f u) (linModelG g v) T νg := by
  rw [isGlobalLowerModel_def]
  exact ⟨hνg_pos, fun t ht x hx ↦ ⟨convexOn_truncModelF f u t x,
    fun y ↦ max_le ((Optimization.mem_hilbertSubdiff_iff.mp (hu t ht x hx)) y) (hf_nn t ht y),
    by simp [truncModelF_apply, max_eq_left (hf_nn t ht x)],
    fun i ↦ ⟨convexOn_linModelG g v t x i,
      fun y ↦ (Optimization.mem_hilbertSubdiff_iff.mp (hv t ht x hx i)) y,
      by simp [linModelG_apply]⟩, hνg t ht x hx⟩⟩

/-- Existence of `νg > 0` making `(truncModelF, linModelG)` a global lower model. -/
theorem exists_νg_truncModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℕ} {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)}
    {u : ℕ → E → E} {v : ℕ → E → Fin p → E} {T : ℕ} {D κf κg : ℝ}
    (hC_ne : C.Nonempty) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg)
    (hf_nn : ∀ t < T, ∀ y : E, 0 ≤ f t y)
    (hu : ∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hv : ∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
      v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x) :
    ∃ νg > 0, IsGlobalLowerModel C f g (truncModelF f u) (linModelG g v) T νg := by
  obtain ⟨νg, hνg_pos, hlin⟩ := exists_νg_linModel hC_ne hD hSub hu hv
  rw [isGlobalLowerModel_def] at hlin
  exact ⟨νg, hνg_pos, isGlobalLowerModel_truncModel hνg_pos hf_nn hu hv
    fun t ht x hx y hy ↦ (hlin.2 t ht x hx).2.2.2.2 y hy⟩

/-- Plain lower model for the objective: `F_{t, x}(y) = f_t(y)`. -/
def plainModelF {E : Type*} (f : ℕ → E → ℝ) (t : ℕ) (_x y : E) : ℝ := f t y

/-- Definitional unfolding of `plainModelF`. -/
theorem plainModelF_def {E : Type*} (f : ℕ → E → ℝ) : plainModelF f = fun t _ y ↦ f t y := rfl

/-- Pointwise evaluation of `plainModelF`. -/
@[simp, grind =]
theorem plainModelF_apply {E : Type*} (f : ℕ → E → ℝ) (t : ℕ) (x y : E) :
    plainModelF f t x y = f t y := rfl

/-- Plain lower model for constraints: `G_{t, x}(y) = g_t(y)`. -/
def plainModelG {E : Type*} {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (_x y : E) : EuclideanSpace ℝ (Fin p) := g t y

/-- Definitional unfolding of `plainModelG`. -/
theorem plainModelG_def {E : Type*} {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p)) :
    plainModelG g = fun t _ y ↦ g t y := rfl

/-- Pointwise evaluation of `plainModelG`. -/
@[simp, grind =]
theorem plainModelG_apply {E : Type*} {p : ℕ} (g : ℕ → E → EuclideanSpace ℝ (Fin p))
    (t : ℕ) (x y : E) : plainModelG g t x y = g t y := rfl

/-- Verification that `(plainModelF, plainModelG)` satisfies `IsGlobalLowerModel` whenever
the losses and constraints are globally convex and `g_t` is uniformly bounded on `C`. -/
theorem isGlobalLowerModel_plainModel {E : Type*} [AddCommMonoid E] [Module ℝ E] {p : ℕ}
    {C : Set E} {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {νg : ℝ}
    (hνg_pos : 0 < νg) (hf_conv : ∀ t < T, ConvexOn ℝ Set.univ (f t))
    (hg_conv : ∀ t < T, ∀ i : Fin p, ConvexOn ℝ Set.univ (fun y ↦ g t y i))
    (hνg : ∀ t < T, ∀ y ∈ C, ‖g t y‖ ≤ νg) :
    IsGlobalLowerModel C f g (plainModelF f) (plainModelG g) T νg := by
  rw [isGlobalLowerModel_def]
  exact ⟨hνg_pos, fun t ht _ _ ↦ ⟨hf_conv t ht, fun _ ↦ le_rfl, rfl,
    fun i ↦ ⟨hg_conv t ht i, fun _ ↦ le_rfl, rfl⟩, hνg t ht⟩⟩

private lemma exists_bounded_hilbertSubdiff_selector {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} {φ : E → ℝ} {κ : ℝ}
    (hconv : ConvexOn ℝ Set.univ φ)
    (hb : ∀ x ∈ C, ∀ w ∈ Optimization.hilbertSubdiff φ x, ‖w‖ ≤ κ) (x : E) :
    ∃ w : E, x ∈ C → w ∈ Optimization.hilbertSubdiff φ x ∧ ‖w‖ ≤ κ := by
  by_cases hx : x ∈ C
  · obtain ⟨w, hw⟩ := hconv.exists_forall_add_inner_le isOpen_univ (Set.mem_univ x)
    have hw' : w ∈ Optimization.hilbertSubdiff φ x :=
      Optimization.mem_hilbertSubdiff_iff.mpr fun y ↦ by
        simpa [real_inner_comm] using hw y (Set.mem_univ y)
    exact ⟨w, fun _ ↦ ⟨hw', hb x hx w hw'⟩⟩
  · exact ⟨0, fun h ↦ (hx h).elim⟩

/-- In finite dimensions, `HasBoundedSubgrad` guarantees the existence of bounded Hilbert
subgradient selectors for `f_t` and `g_t^{(i)}` on `C` for `t < T`. -/
theorem exists_subgrad_selectors_of_hasBoundedSubgrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} {C : Set E}
    {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {κf κg : ℝ}
    (hSub : HasBoundedSubgrad C f g T κf κg) :
    ∃ (u : ℕ → E → E) (v : ℕ → E → Fin p → E),
      (∀ t < T, ∀ x ∈ C, u t x ∈ Optimization.hilbertSubdiff (f t) x ∧ ‖u t x‖ ≤ κf) ∧
      (∀ t < T, ∀ x ∈ C, ∀ i : Fin p,
        v t x i ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x ∧ ‖v t x i‖ ≤ κg) := by
  classical
  rw [hasBoundedSubgrad_def] at hSub
  have hu_ex : ∀ t x, ∃ w : E,
      t < T → x ∈ C → w ∈ Optimization.hilbertSubdiff (f t) x ∧ ‖w‖ ≤ κf := fun t x ↦
    if ht : t < T then by
      obtain ⟨w, hw⟩ := exists_bounded_hilbertSubdiff_selector (hSub.2.2 t ht).1
        (fun z hz ↦ ((hSub.2.2 t ht).2.2 z hz).1) x
      exact ⟨w, fun _ hx ↦ hw hx⟩
    else ⟨0, fun h _ ↦ (ht h).elim⟩
  have hv_ex : ∀ t x i, ∃ w : E, t < T → x ∈ C →
      w ∈ Optimization.hilbertSubdiff (fun z ↦ g t z i) x ∧ ‖w‖ ≤ κg := fun t x i ↦
    if ht : t < T then by
      obtain ⟨w, hw⟩ := exists_bounded_hilbertSubdiff_selector ((hSub.2.2 t ht).2.1 i)
        (fun z hz ↦ ((hSub.2.2 t ht).2.2 z hz).2 i) x
      exact ⟨w, fun _ hx ↦ hw hx⟩
    else ⟨0, fun h _ ↦ (ht h).elim⟩
  exact ⟨fun t x ↦ Classical.choose (hu_ex t x), fun t x i ↦ Classical.choose (hv_ex t x i),
    fun t ht x hx ↦ Classical.choose_spec (hu_ex t x) ht hx,
    fun t ht x hx i ↦ Classical.choose_spec (hv_ex t x i) ht hx⟩

/-- In finite dimensions, bounded diameter and bounded subgradients yield a positive uniform
bound `νg > 0` with `‖g t x‖ ≤ νg` for all `t < T` and `x ∈ C`. -/
theorem exists_uniform_constraint_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {p : ℕ} {C : Set E}
    {f : ℕ → E → ℝ} {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {D κf κg : ℝ}
    (hC_ne : C.Nonempty) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg) :
    ∃ νg > 0, ∀ t < T, ∀ x ∈ C, ‖g t x‖ ≤ νg := by
  obtain ⟨_, v, _, hv⟩ := exists_subgrad_selectors_of_hasBoundedSubgrad hSub
  obtain ⟨x₀, hx₀⟩ := hC_ne
  have hD' := (hasBoundedDiam_def C D).mp hD
  have hSub' := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  let νg : ℝ := √(p : ℝ) * ((∑ s ∈ Finset.range T, ‖g s x₀‖) + κg * D) + 1
  have hB_nn : 0 ≤ (∑ s ∈ Finset.range T, ‖g s x₀‖) + κg * D := by
    have h1 : 0 ≤ ∑ s ∈ Finset.range T, ‖g s x₀‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ κg * D := mul_nonneg hSub'.2.1.le hD'.1.le
    linarith
  have hνg_pos : 0 < νg := by
    have h1 : 0 ≤ √(p : ℝ) * ((∑ s ∈ Finset.range T, ‖g s x₀‖) + κg * D) :=
      mul_nonneg (Real.sqrt_nonneg _) hB_nn
    dsimp only [νg]; linarith
  refine ⟨νg, hνg_pos, fun t ht x hx ↦ ?_⟩
  have hcoord : ∀ i : Fin p, |g t x i| ≤ (∑ s ∈ Finset.range T, ‖g s x₀‖) + κg * D := fun i ↦ by
    have hvx := hv t ht x hx i; have hv₀ := hv t ht x₀ hx₀ i
    have hdiff := (Optimization.abs_sub_le_of_mem_hilbertSubdiff hvx.1 hv₀.1).trans
      (mul_le_mul (max_le hvx.2 hv₀.2) (hD'.2 x hx x₀ hx₀) (norm_nonneg _) hSub'.2.1.le)
    have hx₀_le : |g t x₀ i| ≤ ∑ s ∈ Finset.range T, ‖g s x₀‖ :=
      (abs_apply_le_norm_euclidean (g t x₀) i).trans
        (Finset.single_le_sum (fun s _ ↦ norm_nonneg (g s x₀)) (Finset.mem_range.mpr ht))
    have htri : |g t x i| ≤ |g t x i - g t x₀ i| + |g t x₀ i| := by
      simpa [sub_add_cancel] using abs_add_le (g t x i - g t x₀ i) (g t x₀ i)
    linarith
  exact (euclideanSpace_norm_le_of_coord_abs_le hB_nn hcoord).trans (by linarith)

/-- Existence of a positive uniform bound `νg > 0` for the plain model in finite dimensions. -/
theorem exists_νg_plainModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℕ} {C : Set E} {f : ℕ → E → ℝ}
    {g : ℕ → E → EuclideanSpace ℝ (Fin p)} {T : ℕ} {D κf κg : ℝ}
    (hC_ne : C.Nonempty) (hD : HasBoundedDiam C D) (hSub : HasBoundedSubgrad C f g T κf κg) :
    ∃ νg > 0, IsGlobalLowerModel C f g (plainModelF f) (plainModelG g) T νg := by
  obtain ⟨νg, hνg_pos, hνg⟩ := exists_uniform_constraint_bound hC_ne hD hSub
  have hSub' := (hasBoundedSubgrad_def C f g T κf κg).mp hSub
  exact ⟨νg, hνg_pos, isGlobalLowerModel_plainModel hνg_pos
    (fun t ht ↦ (hSub'.2.2 t ht).1) (fun t ht ↦ (hSub'.2.2 t ht).2.1) hνg⟩

end ConservativeLowerModels

/-! ### Convex quadratic forms and Hilbert subdifferentials -/

section QuadraticForm

/-- Convex-quadratic functional `x ↦ (1 / 2) * ⟪x, A x⟫_ℝ + ⟪b, x⟫_ℝ + e` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadFormObj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (e : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + e

/-- Definitional unfolding of `quadFormObj`. -/
theorem quadFormObj_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (e : ℝ) :
    quadFormObj A b e = fun x ↦ (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + e := rfl

/-- Pointwise evaluation of `quadFormObj`. -/
@[simp, grind =]
theorem quadFormObj_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (e : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadFormObj A b e x = (1 / 2 : ℝ) * ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪b, x⟫_ℝ + e := rfl

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, A.toEuclideanLin x⟫_ℝ := by
  have h := hA.dotProduct_mulVec_nonneg (WithLp.ofLp x)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp] using h

private lemma inner_toEuclideanLin_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := by
  have hadj := Optimization.isAdjointPair_toEuclideanLin_transpose A
  have hAT : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  rw [hadj.inner_right y x, hAT, real_inner_comm]

private lemma quadFormObj_sub_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (b : EuclideanSpace ℝ (Fin n)) (e : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    quadFormObj A b e y - quadFormObj A b e x =
      ⟪A.toEuclideanLin x + b, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪y - x, A.toEuclideanLin (y - x)⟫_ℝ := by
  have hsymm := inner_toEuclideanLin_symm hA x y
  have hs1 : ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪y, A.toEuclideanLin x⟫_ℝ := real_inner_comm _ _
  have hs2 : ⟪A.toEuclideanLin x, x⟫_ℝ = ⟪x, A.toEuclideanLin x⟫_ℝ := real_inner_comm _ _
  simp only [quadFormObj_apply, map_sub, inner_sub_left, inner_sub_right, inner_add_left]; linarith

/-- If `A` is positive semidefinite, then `quadFormObj A b e` is globally convex on
`EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_quadFormObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (b : EuclideanSpace ℝ (Fin n)) (e : ℝ) :
    ConvexOn ℝ Set.univ (quadFormObj A b e) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb hab ↦ ?_⟩
  obtain rfl : b' = 1 - a := by linarith
  have hsymm := inner_toEuclideanLin_symm hA.isHermitian x y
  have hquad_nn : 0 ≤ a * (1 - a) * ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg ha hb) (inner_toEuclideanLin_nonneg_of_posSemidef hA (x - y))
  have hxy_expand : ⟪x - y, A.toEuclideanLin (x - y)⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ - 2 * ⟪y, A.toEuclideanLin x⟫_ℝ + ⟪y, A.toEuclideanLin y⟫_ℝ := by
    simp only [map_sub, inner_sub_left, inner_sub_right]; linarith
  simp only [quadFormObj_apply, smul_eq_mul, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  rw [hsymm]; rw [hxy_expand] at hquad_nn; linarith

/-- Exact characterization of the Hilbert-space subdifferential of a convex quadratic form:
`u ∈ hilbertSubdiff (quadFormObj A b e) x ↔ u = A.toEuclideanLin x + b`. -/
theorem hilbertSubdiff_quadFormObj {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (b : EuclideanSpace ℝ (Fin n)) (e : ℝ) (x u : EuclideanSpace ℝ (Fin n)) :
    u ∈ Optimization.hilbertSubdiff (quadFormObj A b e) x ↔ u = A.toEuclideanLin x + b := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  constructor
  · intro hu
    set g := A.toEuclideanLin x + b; set d := u - g
    by_contra hne
    have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    set q : ℝ := ⟪d, A.toEuclideanLin d⟫_ℝ; set t : ℝ := ‖d‖ ^ 2 / (|q| + 1)
    have ht_pos : 0 < t := div_pos hd_pos (by positivity)
    have hspec := hu (x + t • d)
    have hexp := quadFormObj_sub_eq hA.isHermitian b e x (x + t • d)
    have hsub : x + t • d - x = t • d := by abel
    rw [hsub, map_smul, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right] at hexp
    rw [hsub, real_inner_smul_right] at hspec
    change quadFormObj A b e (x + t • d) - quadFormObj A b e x =
      t * ⟪g, d⟫_ℝ + 1 / 2 * (t * (t * q)) at hexp
    have hud : t * ⟪u, d⟫_ℝ - t * ⟪g, d⟫_ℝ = t * ⟪d, d⟫_ℝ := by
      dsimp only [d]; rw [← mul_sub, inner_sub_left]
    have hdiv : ‖d‖ ^ 2 ≤ (t / 2) * q := by
      have h1 : t * ⟪d, d⟫_ℝ ≤ (1 / 2 : ℝ) * (t * (t * q)) := by linarith
      rw [real_inner_self_eq_norm_sq] at h1; exact le_of_mul_le_mul_left (by linarith) ht_pos
    have htq : t * q ≤ ‖d‖ ^ 2 := by
      dsimp only [t]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self q]) hd_pos.le
    linarith
  · rintro rfl y
    have hexp := quadFormObj_sub_eq hA.isHermitian b e x y
    have hnn := inner_toEuclideanLin_nonneg_of_posSemidef hA (y - x); linarith

end QuadraticForm

end Papers.arxiv_2205_09571
