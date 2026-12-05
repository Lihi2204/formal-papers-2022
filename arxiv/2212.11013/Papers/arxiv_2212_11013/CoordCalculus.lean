module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.VectorField
public import Papers.arxiv_2212_11013.Defs
public import TauCeti.Geometry.Manifold.Distribution
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Coordinate Calculus and Spatial Lie-Bracket Infrastructure on `Fin n → ℝ`

This module provides shared first- and second-order coordinate partial derivative calculus
(`coordDeriv`, `coordDeriv2`, `stdBasisVec`) together with spatial Lie-bracket formulas and
Frobenius involutivity reduction theorems on `(Fin n → ℝ) × ℝ` used across Section 3 of
Wojciech Kryński, *Deformations of dispersionless Lax systems* (`arXiv:2212.11013v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_11013.coordDeriv_of_hasFDerivAt`,
  `Papers.arxiv_2212_11013.contDiffAt_coordDeriv`,
  `Papers.arxiv_2212_11013.contDiffAt_coordDeriv2`,
  `Papers.arxiv_2212_11013.differentiableAt_coordDeriv`,
  `Papers.arxiv_2212_11013.differentiableAt_coordDeriv2`: regularity and Fréchet-derivative
  evaluation for coordinate partial derivatives.
* `Papers.arxiv_2212_11013.coordDeriv_coordDeriv2_swap23`,
  `Papers.arxiv_2212_11013.coordDeriv_coordDeriv2_swap12`: third-order mixed partial symmetry
  identities.
* `Papers.arxiv_2212_11013.coordDeriv_const`, `Papers.arxiv_2212_11013.coordDeriv_id_apply`,
  `Papers.arxiv_2212_11013.coordDeriv_comp_coord`, `Papers.arxiv_2212_11013.coordDeriv_add`,
  `Papers.arxiv_2212_11013.coordDeriv_sub`, `Papers.arxiv_2212_11013.coordDeriv_neg`,
  `Papers.arxiv_2212_11013.coordDeriv_mul`, `Papers.arxiv_2212_11013.coordDeriv_const_mul`,
  `Papers.arxiv_2212_11013.coordDeriv_div`: linearity, Leibniz, and quotient rules.
* `Papers.arxiv_2212_11013.eq_sum_stdBasisVec`,
  `Papers.arxiv_2212_11013.fderiv_eq_sum_coordDeriv`,
  `Papers.arxiv_2212_11013.fderiv_coordDeriv_apply`: basis expansion of vectors and Fréchet
  derivatives.
* `Papers.arxiv_2212_11013.lieBracket_spatial_prod`,
  `Papers.arxiv_2212_11013.lieBracket_spatial`: Lie brackets of spatial vector fields on
  `(Fin n → ℝ) × ℝ`.
* `Papers.arxiv_2212_11013.isInvolutiveDistributionOn_of_decomp`,
  `Papers.arxiv_2212_11013.involutiveOn_of_two_frame_coords`: Frobenius involutivity reductions
  for distributions spanned by local frames.

## Source correspondence

* `deformations.tex`, lines 199–353 (Section 3 coordinate
  partial-derivative calculus and Lie-bracket involutivity primitives).
-/

public section

namespace Papers.arxiv_2212_11013

open Filter Set
open scoped ContDiff Manifold Topology

/-! ### Coordinate partial derivative calculus on `Fin n → ℝ` -/

section CoordCalculus

/-- Coordinate projection `y ↦ y i` as a continuous linear map on `Fin n → ℝ`. -/
abbrev coordProj {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i

/-- Real quotient differentiability at points where the denominator is nonzero. -/
theorem differentiableAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hg0 : g x ≠ 0) : DifferentiableAt ℝ (fun y ↦ f y / g y) x := by
  change DifferentiableAt ℝ (f / g) x
  rw [div_eq_mul_inv]
  exact hf.mul (hg.inv hg0)

/-- Differentiability of a single-coordinate composition `y ↦ g (y r)` on `Fin n → ℝ`. -/
theorem differentiableAt_comp_coord {n : ℕ} (r : Fin n) {g : ℝ → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (x r)) : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ g (y r)) x :=
  hg.comp x (coordProj r).differentiableAt

/-- Differentiability of a finite product of pointwise differentiable real-valued maps. -/
theorem differentiableAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    simp only [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Evaluates `coordDeriv i f x` from a witnessed Fréchet derivative `HasFDerivAt f f' x`. -/
theorem coordDeriv_of_hasFDerivAt {n : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    {f' : (Fin n → ℝ) →L[ℝ] ℝ} {x : Fin n → ℝ} (hf : HasFDerivAt f f' x) :
    coordDeriv i f x = f' (stdBasisVec i) := by
  rw [coordDeriv_def, hf.fderiv]

/-- If `u : (Fin n → ℝ) → ℝ` is `C^r` at `x` with `m + 1 ≤ r`, then its `i`-th coordinate
partial derivative `coordDeriv i u` is `C^m` at `x`. -/
theorem contDiffAt_coordDeriv {n : ℕ} (i : Fin n) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {m r : ℕ∞ω} (hu : ContDiffAt ℝ r u x) (hmr : m + 1 ≤ r) :
    ContDiffAt ℝ m (coordDeriv i u) x := by
  have heq : coordDeriv i u = ContinuousLinearMap.apply ℝ ℝ (stdBasisVec i) ∘ fderiv ℝ u := by
    ext y
    exact coordDeriv_def i u y
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (stdBasisVec i)).contDiff.contDiffAt.comp x
    (hu.fderiv_right hmr)

/-- If `u : (Fin n → ℝ) → ℝ` is `C^r` at `x` with `m + 2 ≤ r`, then its second coordinate
partial derivative `coordDeriv2 i j u` is `C^m` at `x`. -/
theorem contDiffAt_coordDeriv2 {n : ℕ} (i j : Fin n) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {m r : ℕ∞ω} (hu : ContDiffAt ℝ r u x) (hmr : m + 2 ≤ r) :
    ContDiffAt ℝ m (coordDeriv2 i j u) x := by
  have heq : coordDeriv2 i j u = coordDeriv j (coordDeriv i u) := by
    ext y
    exact coordDeriv2_def i j u y
  have hmr' : m + 1 + 1 ≤ r := by
    simpa only [add_assoc, show (1 : ℕ∞ω) + 1 = 2 from rfl] using hmr
  rw [heq]
  exact contDiffAt_coordDeriv j (contDiffAt_coordDeriv i hu hmr') le_rfl

/-- Every `C^2` function at `x` has differentiable first coordinate partial derivatives at `x`. -/
theorem differentiableAt_coordDeriv {n : ℕ} (i : Fin n) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (coordDeriv i u) x :=
  (contDiffAt_coordDeriv i hu (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero

/-- Every `C^3` function at `x` has differentiable second coordinate partial derivatives
at `x`. -/
theorem differentiableAt_coordDeriv2 {n : ℕ} (i j : Fin n) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hu : ContDiffAt ℝ 3 u x) : DifferentiableAt ℝ (coordDeriv2 i j u) x :=
  (contDiffAt_coordDeriv2 i j hu (by norm_num : (1 : ℕ∞ω) + 2 ≤ 3)).differentiableAt one_ne_zero

/-- Symmetry in the last two differentiation indices of a third partial derivative
`∂_k u_{ij} = ∂_j u_{ik}` for `C^3` functions. -/
theorem coordDeriv_coordDeriv2_swap23 {n : ℕ} (i j k : Fin n) {u : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hu : ContDiffAt ℝ 3 u x) :
    coordDeriv k (coordDeriv2 i j u) x = coordDeriv j (coordDeriv2 i k u) x := by
  have h1 : coordDeriv k (coordDeriv2 i j u) x = coordDeriv2 j k (coordDeriv i u) x := by
    have heq : coordDeriv2 i j u = coordDeriv j (coordDeriv i u) := by
      ext y
      exact coordDeriv2_def i j u y
    rw [heq, ← coordDeriv2_def]
  have h2 : coordDeriv j (coordDeriv2 i k u) x = coordDeriv2 k j (coordDeriv i u) x := by
    have heq : coordDeriv2 i k u = coordDeriv k (coordDeriv i u) := by
      ext y
      exact coordDeriv2_def i k u y
    rw [heq, ← coordDeriv2_def]
  rw [h1, h2]
  exact coordDeriv2_comm j k (contDiffAt_coordDeriv i hu (by norm_num : (2 : ℕ∞ω) + 1 ≤ 3)) le_rfl

/-- Symmetry in the first two differentiation indices of a third partial derivative
`∂_k u_{ij} = ∂_k u_{ji}` for `C^3` functions. -/
theorem coordDeriv_coordDeriv2_swap12 {n : ℕ} (i j k : Fin n) {u : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hu : ContDiffAt ℝ 3 u x) :
    coordDeriv k (coordDeriv2 i j u) x = coordDeriv k (coordDeriv2 j i u) x := by
  apply coordDeriv_congr_nhds k
  filter_upwards [hu.eventually (by simp)] with y hy using coordDeriv2_comm i j hy (by norm_num)

/-- Coordinate partial derivative of a constant function is zero. -/
theorem coordDeriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : Fin n → ℝ) :
    coordDeriv i (fun _ ↦ c) x = 0 := by
  rw [coordDeriv_def]
  simp

/-- Coordinate partial derivative of the `i`-th coordinate projection `y ↦ y i` along `e_k`
equals `stdBasisVec k i`. -/
theorem coordDeriv_id_apply {n : ℕ} (k i : Fin n) (x : Fin n → ℝ) :
    coordDeriv k (fun y : Fin n → ℝ ↦ y i) x = stdBasisVec k i := by
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ y i) (coordProj i) x :=
    (coordProj i).hasFDerivAt
  rw [coordDeriv_of_hasFDerivAt k hd]
  rfl

/-- Coordinate partial derivative of a single-coordinate composition `y ↦ g (y j)`. -/
theorem coordDeriv_comp_coord {n : ℕ} (i j : Fin n) {g : ℝ → ℝ} {x : Fin n → ℝ}
    (hg : DifferentiableAt ℝ g (x j)) :
    coordDeriv i (fun y : Fin n → ℝ ↦ g (y j)) x = if j = i then deriv g (x j) else 0 := by
  have hf : HasFDerivAt (fun y : Fin n → ℝ ↦ g (y j)) (deriv g (x j) • coordProj j) x :=
    hg.hasDerivAt.comp_hasFDerivAt x (coordProj j).hasFDerivAt
  rw [coordDeriv_of_hasFDerivAt i hf]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hji h).elim, stdBasisVec_apply_ne hji, mul_zero]

/-- Sum rule for `coordDeriv`. -/
theorem coordDeriv_add {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv k (fun y ↦ f y + g y) x = coordDeriv k f x + coordDeriv k g x := by
  change coordDeriv k (f + g) x = _
  rw [coordDeriv_of_hasFDerivAt k (hf.hasFDerivAt.add hg.hasFDerivAt)]
  simp [coordDeriv_def]

/-- Difference rule for `coordDeriv`. -/
theorem coordDeriv_sub {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv k (fun y ↦ f y - g y) x = coordDeriv k f x - coordDeriv k g x := by
  change coordDeriv k (f - g) x = _
  rw [coordDeriv_of_hasFDerivAt k (hf.hasFDerivAt.sub hg.hasFDerivAt)]
  simp [coordDeriv_def]

/-- Negation rule for `coordDeriv`. -/
theorem coordDeriv_neg {n : ℕ} (k : Fin n) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv k (fun y ↦ -f y) x = -coordDeriv k f x := by
  change coordDeriv k (-f) x = _
  rw [coordDeriv_of_hasFDerivAt k hf.hasFDerivAt.neg]
  simp [coordDeriv_def]

/-- Product rule for `coordDeriv`. -/
theorem coordDeriv_mul {n : ℕ} (k : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordDeriv k (fun y ↦ f y * g y) x = coordDeriv k f x * g x + f x * coordDeriv k g x := by
  change coordDeriv k (f * g) x = _
  rw [coordDeriv_of_hasFDerivAt k (hf.hasFDerivAt.mul hg.hasFDerivAt)]
  simp only [add_apply, smul_apply, smul_eq_mul, ← coordDeriv_def]
  ring

/-- Constant scalar-multiplication rule for `coordDeriv`. -/
theorem coordDeriv_const_mul {n : ℕ} (k : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    coordDeriv k (fun y ↦ c * f y) x = c * coordDeriv k f x := by
  rw [coordDeriv_mul k (differentiableAt_const c) hf, coordDeriv_const, zero_mul, zero_add]

/-- Quotient rule for `coordDeriv`. -/
theorem coordDeriv_div {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) :
    coordDeriv i (fun y ↦ f y / g y) x =
      (coordDeriv i f x * g x - f x * coordDeriv i g x) / (g x) ^ 2 := by
  have hfg_ev : (fun y ↦ (f y / g y) * g y) =ᶠ[𝓝 x] f := by
    filter_upwards [hg.continuousAt.eventually_ne hg0] with y hy using div_mul_cancel₀ (f y) hy
  have hmul := coordDeriv_mul i (differentiableAt_div_real hf hg hg0) hg
  rw [coordDeriv_congr_nhds i hfg_ev] at hmul
  field_simp [hg0] at hmul ⊢
  linarith

/-- Decomposition of any vector `v : Fin n → ℝ` in the standard basis `stdBasisVec`. -/
theorem eq_sum_stdBasisVec {n : ℕ} (v : Fin n → ℝ) :
    v = ∑ i : Fin n, v i • stdBasisVec i := by
  ext j
  simp [Finset.sum_apply, stdBasisVec_def, Pi.single_apply]

/-- Expansion of `fderiv ℝ f x v` in coordinate partial derivatives along the standard basis. -/
theorem fderiv_eq_sum_coordDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (v : Fin n → ℝ) :
    fderiv ℝ f x v = ∑ i : Fin n, v i * coordDeriv i f x := by
  conv_lhs => rw [eq_sum_stdBasisVec v]
  simp [map_sum, map_smul, coordDeriv_def, smul_eq_mul]

/-- Evaluation of `fderiv ℝ (fun y ↦ y i) x v` as `v i`. -/
theorem fderiv_coord_apply {n : ℕ} (i : Fin n) (x v : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ y i) x v = v i := by
  have hd : HasFDerivAt (fun y : Fin n → ℝ ↦ y i) (coordProj i) x := (coordProj i).hasFDerivAt
  rw [hd.fderiv]
  rfl

/-- Expansion of `fderiv ℝ (coordDeriv i u) x v` in second coordinate partial derivatives. -/
theorem fderiv_coordDeriv_apply {n : ℕ} (i : Fin n) {u : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (v : Fin n → ℝ) :
    fderiv ℝ (coordDeriv i u) x v = ∑ j : Fin n, v j * coordDeriv2 i j u x := by
  rw [fderiv_eq_sum_coordDeriv]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [coordDeriv2_def]

end CoordCalculus

/-! ### Spatial Lie brackets and Frobenius involutivity reductions -/

section SpatialLieBracket

/-- Projecting the Lie bracket of two purely spatial vector fields `(v, 0)` and `(w, 0)` on
`(Fin n → ℝ) × ℝ` onto `(Fin n → ℝ)` yields the `μ`-frozen spatial Lie bracket with zero
vertical component. -/
theorem lieBracket_spatial_prod {n : ℕ} {v w : (Fin n → ℝ) × ℝ → Fin n → ℝ}
    {x : Fin n → ℝ} {μ : ℝ} (hv : DifferentiableAt ℝ v (x, μ))
    (hw : DifferentiableAt ℝ w (x, μ)) :
    VectorField.lieBracket ℝ (fun p : (Fin n → ℝ) × ℝ ↦ (v p, (0 : ℝ)))
      (fun p : (Fin n → ℝ) × ℝ ↦ (w p, (0 : ℝ))) (x, μ) =
      (VectorField.lieBracket ℝ (fun y ↦ v (y, μ)) (fun y ↦ w (y, μ)) x, 0) := by
  have hinl : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, μ))
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const μ x)
  have hV := hv.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) (x, μ))
  have hW := hw.hasFDerivAt.prodMk (hasFDerivAt_const (0 : ℝ) (x, μ))
  have hvx : fderiv ℝ (fun y ↦ v (y, μ)) x =
      (fderiv ℝ v (x, μ)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) :=
    (hv.hasFDerivAt.comp x hinl).fderiv
  have hwx : fderiv ℝ (fun y ↦ w (y, μ)) x =
      (fderiv ℝ w (x, μ)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) :=
    (hw.hasFDerivAt.comp x hinl).fderiv
  simp [VectorField.lieBracket, hV.fderiv, hW.fderiv, hvx, hwx]

/-- Explicit coordinate-sum formula for the Lie bracket of two purely spatial vector fields
`(F₁, 0)` and `(F₂, 0)` on `(Fin n → ℝ) × ℝ`. -/
theorem lieBracket_spatial {n : ℕ} {F₁ F₂ : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {x : Fin n → ℝ} {lam : ℝ}
    (h₁ : DifferentiableAt ℝ (fun b : (Fin n → ℝ) × ℝ ↦ (F₁ b.1 b.2, (0 : ℝ))) (x, lam))
    (h₂ : DifferentiableAt ℝ (fun b : (Fin n → ℝ) × ℝ ↦ (F₂ b.1 b.2, (0 : ℝ))) (x, lam)) :
    VectorField.lieBracket ℝ
      (fun b : (Fin n → ℝ) × ℝ ↦ (F₁ b.1 b.2, (0 : ℝ)))
      (fun b : (Fin n → ℝ) × ℝ ↦ (F₂ b.1 b.2, (0 : ℝ))) (x, lam) =
      (fun m : Fin n ↦ ∑ k : Fin n,
        (F₁ x lam k * coordDeriv k (fun y ↦ F₂ y lam m) x -
          F₂ x lam k * coordDeriv k (fun y ↦ F₁ y lam m) x), 0) := by
  have hf₁ : DifferentiableAt ℝ (fun b : (Fin n → ℝ) × ℝ ↦ F₁ b.1 b.2) (x, lam) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).differentiableAt.comp (x, lam) h₁
  have hf₂ : DifferentiableAt ℝ (fun b : (Fin n → ℝ) × ℝ ↦ F₂ b.1 b.2) (x, lam) :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).differentiableAt.comp (x, lam) h₂
  rw [lieBracket_spatial_prod hf₁ hf₂]
  have hinl : HasFDerivAt (fun y : Fin n → ℝ ↦ (y, lam))
      (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const lam x)
  have hcomp : ∀ (F : (Fin n → ℝ) → ℝ → Fin n → ℝ),
      DifferentiableAt ℝ (fun b : (Fin n → ℝ) × ℝ ↦ F b.1 b.2) (x, lam) →
      ∀ (v : Fin n → ℝ) (m : Fin n),
        fderiv ℝ (fun y ↦ F y lam) x v m =
          ∑ k : Fin n, v k * coordDeriv k (fun y ↦ F y lam m) x := by
    intro F hF v m
    have hFy : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ F y lam) x :=
      show DifferentiableAt ℝ ((fun b : (Fin n → ℝ) × ℝ ↦ F b.1 b.2) ∘ fun y ↦ (y, lam)) x from
        hF.comp x hinl.differentiableAt
    have hm : HasFDerivAt (fun y : Fin n → ℝ ↦ F y lam m)
        ((coordProj m).comp (fderiv ℝ (fun y : Fin n → ℝ ↦ F y lam) x)) x :=
      (coordProj m).hasFDerivAt.comp x hFy.hasFDerivAt
    have hmv : fderiv ℝ (fun y : Fin n → ℝ ↦ F y lam) x v m =
        fderiv ℝ (fun y : Fin n → ℝ ↦ F y lam m) x v := by
      rw [hm.fderiv]
      rfl
    rw [hmv, fderiv_eq_sum_coordDeriv]
  congr 1
  ext m
  rw [VectorField.lieBracket_eq]
  dsimp only [Pi.sub_apply]
  rw [hcomp F₂ hf₂ (F₁ x lam) m, hcomp F₁ hf₁ (F₂ x lam) m, Finset.sum_sub_distrib]

private theorem lieBracket_sum_smul_mem_model {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] {X : ι → E → E} {f g : ι → E → ℝ} {p : E}
    (M : Submodule ℝ E) (hX : ∀ i, DifferentiableAt ℝ (X i) p) (hXM : ∀ i, X i p ∈ M)
    (hXX : ∀ i j, VectorField.lieBracket ℝ (X i) (X j) p ∈ M)
    (hf : ∀ i, DifferentiableAt ℝ (f i) p) (hg : ∀ i, DifferentiableAt ℝ (g i) p) :
    VectorField.lieBracket ℝ (fun q ↦ ∑ i, f i q • X i q)
      (fun q ↦ ∑ j, g j q • X j q) p ∈ M := by
  classical
  have hsum_diff : ∀ (h : ι → E → ℝ), (∀ i, DifferentiableAt ℝ (h i) p) →
      ∀ s : Finset ι, DifferentiableAt ℝ (fun q ↦ ∑ i ∈ s, h i q • X i q) p := by
    intro h hh s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      simp only [Finset.sum_insert has]
      exact ((hh a).smul (hX a)).add ih
  have hright : ∀ {Y : E → E}, DifferentiableAt ℝ Y p →
      (∀ j, VectorField.lieBracket ℝ Y (X j) p ∈ M) →
      ∀ t : Finset ι,
        VectorField.lieBracket ℝ Y (fun q ↦ ∑ j ∈ t, g j q • X j q) p ∈ M := by
    intro Y hY hYX t
    induction t using Finset.induction_on with
    | empty =>
      change VectorField.lieBracket ℝ Y 0 p ∈ M
      simp
    | insert a t hat ih =>
      rw [show (fun q ↦ ∑ j ∈ insert a t, g j q • X j q) =
          g a • X a + (fun q ↦ ∑ j ∈ t, g j q • X j q) from
          funext fun q ↦ Finset.sum_insert hat,
        VectorField.lieBracket_add_right ((hg a).smul (hX a)) (hsum_diff g hg t)]
      change VectorField.lieBracket ℝ Y (fun q ↦ g a q • X a q) p +
        VectorField.lieBracket ℝ Y (fun q ↦ ∑ j ∈ t, g j q • X j q) p ∈ M
      rw [VectorField.lieBracket_smul_right (hg a) (hX a)]
      exact M.add_mem (M.add_mem (M.smul_mem _ (hXM a)) (M.smul_mem _ (hYX a))) ih
  have hleft : ∀ s : Finset ι,
      VectorField.lieBracket ℝ (fun q ↦ ∑ i ∈ s, f i q • X i q)
        (fun q ↦ ∑ j, g j q • X j q) p ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      change VectorField.lieBracket ℝ 0 (fun q ↦ ∑ j, g j q • X j q) p ∈ M
      simp
    | insert a s has ih =>
      rw [show (fun q ↦ ∑ i ∈ insert a s, f i q • X i q) =
          f a • X a + (fun q ↦ ∑ i ∈ s, f i q • X i q) from
          funext fun q ↦ Finset.sum_insert has,
        VectorField.lieBracket_add_left ((hf a).smul (hX a)) (hsum_diff f hf s)]
      change VectorField.lieBracket ℝ (fun q ↦ f a q • X a q)
          (fun q ↦ ∑ j, g j q • X j q) p +
        VectorField.lieBracket ℝ (fun q ↦ ∑ i ∈ s, f i q • X i q)
          (fun q ↦ ∑ j, g j q • X j q) p ∈ M
      rw [VectorField.lieBracket_smul_left (hf a) (hX a)]
      exact M.add_mem (M.add_mem
        (M.smul_mem (-(fderiv ℝ (f a) p) (∑ j, g j p • X j p)) (hXM a))
        (M.smul_mem _ (hright (hX a) (hXX a) Finset.univ))) ih
  exact hleft Finset.univ

/-- Equivalence between involutivity of a distribution `D` on an open set `S ⊆ E` and closure
of the Lie brackets `[X i, X j]` in `span {X k}`, given dual frame coordinates `coord` and
nonzero differentiable denominators `denom`. -/
theorem isInvolutiveDistributionOn_of_decomp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
    {D : ∀ p : E, Submodule ℝ (TangentSpace 𝓘(ℝ, E) p)}
    {X : ι → E → E} {coord : ι → (E →L[ℝ] ℝ)} {denom : ι → E → ℝ} {S : Set E} (hS : IsOpen S)
    (hX_diff : ∀ i, ∀ p ∈ S, DifferentiableAt ℝ (X i) p)
    (hD_eq : ∀ p ∈ S, TauCeti.distributionModelFiber D p =
      Submodule.span ℝ (Set.range fun i ↦ X i p))
    (hdenom_diff : ∀ i, ∀ p ∈ S, DifferentiableAt ℝ (denom i) p)
    (hdenom_ne : ∀ i, ∀ p ∈ S, denom i p ≠ 0)
    (hdecomp : ∀ p ∈ S, ∀ v ∈ Submodule.span ℝ (Set.range fun i ↦ X i p),
      v = ∑ i, (coord i v / denom i p) • X i p) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, E) D S ↔
      ∀ i j, ∀ p ∈ S,
        VectorField.lieBracket ℝ (X i) (X j) p ∈
          Submodule.span ℝ (Set.range fun k ↦ X k p) := by
  have hmem_iff : ∀ p ∈ S, ∀ v : TangentSpace 𝓘(ℝ, E) p,
      v ∈ D p ↔ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v) ∈
        Submodule.span ℝ (Set.range fun i ↦ X i p) := fun p hp v ↦ by
    rw [← hD_eq p hp, TauCeti.mem_distributionModelFiber]
    simp
  constructor
  · intro hinv i j p hp
    let Xvf : ι → ∀ q : E, TangentSpace 𝓘(ℝ, E) q := fun k q ↦ X k q
    have hX_on : ∀ k, MDiff[S] (T% (Xvf k)) := fun k ↦
      TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mpr fun q hq ↦
        (hX_diff k q hq).differentiableWithinAt
    have hmem := hinv.mlieBracket_mem hS Subset.rfl (hX_on i) (hX_on j)
      (fun q hq ↦ (hmem_iff q hq (Xvf i q)).mpr (Submodule.subset_span ⟨i, rfl⟩))
      (fun q hq ↦ (hmem_iff q hq (Xvf j q)).mpr (Submodule.subset_span ⟨j, rfl⟩)) hp
    rwa [hmem_iff p hp, VectorField.mlieBracket_eq_lieBracket] at hmem
  · intro hbr
    rw [TauCeti.isInvolutiveDistributionOn_iff]
    intro O hO hOS V W hV hW hVD hWD p hp
    have hpS : p ∈ S := hOS hp
    let V₀ : E → E := V
    let W₀ : E → E := W
    have hVp : DifferentiableAt ℝ V₀ p :=
      (TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hV).differentiableAt
        (hO.mem_nhds hp)
    have hWp : DifferentiableAt ℝ W₀ p :=
      (TauCeti.mdifferentiableOn_vectorSpace_iff_differentiableOn.mp hW).differentiableAt
        (hO.mem_nhds hp)
    have hV_eq : V₀ =ᶠ[𝓝 p] (fun q ↦ ∑ i, (coord i (V₀ q) / denom i q) • X i q) := by
      filter_upwards [hO.mem_nhds hp] with q hq using
        hdecomp q (hOS hq) (V₀ q) ((hmem_iff q (hOS hq) (V q)).mp (hVD q hq))
    have hW_eq : W₀ =ᶠ[𝓝 p] (fun q ↦ ∑ i, (coord i (W₀ q) / denom i q) • X i q) := by
      filter_upwards [hO.mem_nhds hp] with q hq using
        hdecomp q (hOS hq) (W₀ q) ((hmem_iff q (hOS hq) (W q)).mp (hWD q hq))
    rw [hmem_iff p hpS, VectorField.mlieBracket_eq_lieBracket]
    change VectorField.lieBracket ℝ V₀ W₀ p ∈ _
    rw [Filter.EventuallyEq.lieBracket_vectorField_eq hV_eq hW_eq]
    exact lieBracket_sum_smul_mem_model _ (fun i ↦ hX_diff i p hpS)
      (fun i ↦ Submodule.subset_span ⟨i, rfl⟩) (fun i j ↦ hbr i j p hpS)
      (fun i ↦ differentiableAt_div_real ((coord i).differentiableAt.comp p hVp)
        (hdenom_diff i p hpS) (hdenom_ne i p hpS))
      (fun i ↦ differentiableAt_div_real ((coord i).differentiableAt.comp p hWp)
        (hdenom_diff i p hpS) (hdenom_ne i p hpS))

/-- Involutivity criterion on an open set `S ⊆ (Fin 4 → ℝ) × ℝ` for a two-vector-field frame
whose `2`- and `3`-components form a diagonal invertible block `diag(c₀, c₁)` on `S`. -/
theorem involutiveOn_of_two_frame_coords
    {X : Fin 2 → ((Fin 4 → ℝ) × ℝ) → ((Fin 4 → ℝ) × ℝ)}
    {S : Set ((Fin 4 → ℝ) × ℝ)} (hS : IsOpen S)
    (hX_diff : ∀ a : Fin 2, DifferentiableOn ℝ (X a) S)
    (hbr : ∀ b ∈ S, VectorField.lieBracket ℝ (X 0) (X 1) b ∈
      Submodule.span ℝ (Set.range fun a ↦ X a b))
    {c₀ c₁ : ((Fin 4 → ℝ) × ℝ) → ℝ}
    (hc₀ : DifferentiableOn ℝ c₀ S) (hc₁ : DifferentiableOn ℝ c₁ S)
    (hnc₀ : ∀ b ∈ S, c₀ b ≠ 0) (hnc₁ : ∀ b ∈ S, c₁ b ≠ 0)
    (hX02 : ∀ b ∈ S, (X 0 b).1 2 = c₀ b) (hX03 : ∀ b ∈ S, (X 0 b).1 3 = 0)
    (hX12 : ∀ b ∈ S, (X 1 b).1 2 = 0) (hX13 : ∀ b ∈ S, (X 1 b).1 3 = c₁ b) :
    TauCeti.IsInvolutiveDistributionOn 𝓘(ℝ, (Fin 4 → ℝ) × ℝ)
      (fun b ↦ Submodule.span ℝ (Set.range fun a ↦
        (X a b : TangentSpace 𝓘(ℝ, (Fin 4 → ℝ) × ℝ) b)))
      S := by
  let coord : Fin 2 → (((Fin 4 → ℝ) × ℝ) →L[ℝ] ℝ)
    | 0 => (coordProj (2 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)
    | 1 => (coordProj (3 : Fin 4)).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) ℝ)
  let denom : Fin 2 → ((Fin 4 → ℝ) × ℝ) → ℝ
    | 0 => c₀
    | 1 => c₁
  refine (isInvolutiveDistributionOn_of_decomp (X := X) (coord := coord) (denom := denom) hS
    (fun a b hb ↦ (hX_diff a b hb).differentiableAt (hS.mem_nhds hb))
    (fun b _ ↦ TauCeti.distributionModelFiber_eq b)
    (fun a b hb ↦ by
      fin_cases a
      · exact (hc₀ b hb).differentiableAt (hS.mem_nhds hb)
      · exact (hc₁ b hb).differentiableAt (hS.mem_nhds hb))
    (fun a b hb ↦ by fin_cases a; exacts [hnc₀ b hb, hnc₁ b hb])
    (fun b hb v hv ↦ ?_)).mpr (fun i j b hb ↦ ?_)
  · rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨α, hα⟩
    rw [Fin.sum_univ_two] at hα ⊢
    have hc2 := congr_arg (fun z : (Fin 4 → ℝ) × ℝ ↦ z.1 2) hα
    have hc3 := congr_arg (fun z : (Fin 4 → ℝ) × ℝ ↦ z.1 3) hα
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hX02 b hb, hX03 b hb, hX12 b hb, hX13 b hb, mul_zero, add_zero, zero_add] at hc2 hc3
    have hα0 : α 0 = coord 0 v / denom 0 b := by
      change α 0 = v.1 2 / c₀ b
      rw [← hc2, mul_div_cancel_right₀ _ (hnc₀ b hb)]
    have hα1 : α 1 = coord 1 v / denom 1 b := by
      change α 1 = v.1 3 / c₁ b
      rw [← hc3, mul_div_cancel_right₀ _ (hnc₁ b hb)]
    rw [← hα0, ← hα1, hα]
  · fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, VectorField.lieBracket_self, Pi.zero_apply]
      exact Submodule.zero_mem _
    · exact hbr b hb
    · simp only [Fin.mk_one, Fin.zero_eta]
      rw [VectorField.lieBracket_swap]
      exact Submodule.neg_mem _ (hbr b hb)
    · simp only [Fin.mk_one, VectorField.lieBracket_self, Pi.zero_apply]
      exact Submodule.zero_mem _

end SpatialLieBracket

end Papers.arxiv_2212_11013
