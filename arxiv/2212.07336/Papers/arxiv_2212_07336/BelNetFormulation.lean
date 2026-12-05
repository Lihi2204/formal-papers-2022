module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zecheng Zhang, Wing Tat Leung, Hayden
   Schaeffer, "BelNet: Basis enhanced learning, a mesh-free neural operator", arXiv:2212.07336
   (v1), https://arxiv.org/abs/2212.07336. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07336.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# BelNet Formulation, Matrix Architecture Equivalence, and Sensor Adaptation

Formalization under standard Lean axioms of Section 3 (`BelNet Formulation`) and
`net_structure.tex` of Zecheng Zhang, Wing Tat Leung, and Hayden Schaeffer, *BelNet: Basis enhanced
learning, a mesh-free neural operator* (`arXiv:2212.07336v1`; *Proceedings of the Royal Society A*
**479**, 20230043, 2023, DOI `10.1098/rspa.2023.0043`).

Covers separable and Hilbert feature-map kernels, linear and nonlinear BelNet algebra, stacked
matrix equivalence (`eval_eq_matrixEval`), single-network multi-sensor adaptation
(`exists_projVec_eq`, `exists_projVec_eq_pair`), $C^m$ regularity in $x$, the multi-dimensional
`BelNetSpatialParams` generalization and `d₁ = 1` equivalence, and non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2212_07336

open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory

/-! ### 1. Separable and Hilbert feature-map kernels -/

/-- Bochner integral factorization for a finite-rank separable kernel:
$\int \kappa(x, y) u(y)\, d\mu(y) = \sum_k q_k(x) \int p_k(y) u(y)\, d\mu(y)$. -/
theorem integral_separableKernel_mul {X Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {K : ℕ}
    (p : Fin K → Ω → ℝ) (q : Fin K → X → ℝ) (u : Ω → ℝ) (x : X)
    (hint : ∀ k, Integrable (fun y ↦ p k y * u y) μ) :
    ∫ y, separableKernel p q x y * u y ∂μ = ∑ k : Fin K, q k x * ∫ y, p k y * u y ∂μ := by
  have hpoint : (fun y ↦ separableKernel p q x y * u y) =
      fun y ↦ ∑ k : Fin K, q k x * (p k y * u y) := by
    ext y; rw [separableKernel_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hpoint, integral_finsetSum _ fun k _ ↦ (hint k).const_mul (q k x)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (q k x) (fun y ↦ p k y * u y)

/-- Symmetry of the feature-map kernel: $\kappa(x, y) = \kappa(y, x)$. -/
theorem featureKernel_symm {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (φ : X → H) (x y : X) : featureKernel φ x y = featureKernel φ y x := by
  rw [featureKernel_apply, featureKernel_apply, real_inner_comm]

/-- Quadratic forms of `featureKernel` equal $\|\sum_i c_i \varphi(\mathrm{pts}_i)\|^2$. -/
theorem sum_mul_featureKernel_eq_norm_sq {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : X → H) {n : ℕ} (pts : Fin n → X) (c : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, c i * c j * featureKernel φ (pts i) (pts j) =
      ‖∑ i : Fin n, c i • φ (pts i)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [featureKernel_apply]; ring

/-- Positive semidefiniteness of `featureKernel` on all finite point configurations. -/
theorem sum_mul_featureKernel_nonneg {X H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : X → H) {n : ℕ} (pts : Fin n → X) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * featureKernel φ (pts i) (pts j) := by
  rw [sum_mul_featureKernel_eq_norm_sq]; exact sq_nonneg _

/-- Any feature map into `EuclideanSpace ℝ (Fin K)` induces a rank-$K$ `separableKernel`. -/
theorem featureKernel_euclideanSpace_eq_separableKernel {X : Type*} {K : ℕ}
    (φ : X → EuclideanSpace ℝ (Fin K)) (x y : X) :
    featureKernel φ x y = separableKernel (fun k z ↦ φ z k) (fun k z ↦ φ z k) x y := by
  rw [featureKernel_apply, separableKernel_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-! ### 2. Linear and nonlinear BelNet algebra -/

@[simp, grind =] theorem linearBelNetEval_zero {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y) (x : X) :
    linearBelNetEval q p y 0 x = 0 := by simp [linearBelNetEval_apply]

@[simp, grind =] theorem linearBelNetEval_add {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y)
    (u₁ u₂ : Y → R) (x : X) :
    linearBelNetEval q p y (u₁ + u₂) x =
      linearBelNetEval q p y u₁ x + linearBelNetEval q p y u₂ x := by
  simp only [linearBelNetEval_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem linearBelNetEval_smul {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y)
    (c : R) (u : Y → R) (x : X) :
    linearBelNetEval q p y (c • u) x = c * linearBelNetEval q p y u x := by
  simp only [linearBelNetEval_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `linearBelNetEval` bundled as an `R`-linear map `(Y → R) →ₗ[R] (X → R)` in `u`. -/
def linearBelNetEvalLinearMap {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y) :
    (Y → R) →ₗ[R] (X → R) where
  toFun u := linearBelNetEval q p y u
  map_add' u₁ u₂ := funext fun x ↦ linearBelNetEval_add q p y u₁ u₂ x
  map_smul' c u := funext fun x ↦ by simp [linearBelNetEval_smul]

@[simp, grind =] theorem linearBelNetEvalLinearMap_apply {R X Y : Type*} [CommSemiring R]
    {κ ν : Type*} [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y)
    (u : Y → R) (x : X) : linearBelNetEvalLinearMap q p y u x = linearBelNetEval q p y u x := by rfl

/-- Vector dot-product form $G_\theta(u)(x) = \sum_k q_k(x) (p_k \cdot \hat{u})$. -/
theorem linearBelNetEval_eq_sum_dotProduct {R X Y : Type*} [CommSemiring R] {κ ν : Type*}
    [Fintype κ] [Fintype ν] (q : κ → X → R) (p : κ → ν → R) (y : ν → Y) (u : Y → R) (x : X) :
    linearBelNetEval q p y u x = ∑ k, q k x * (p k ⬝ᵥ fun j ↦ u (y j)) := by
  rw [linearBelNetEval_apply]; rfl

/-- Reduction of `nonlinearBasisEval` with identity activation to `linearBelNetEval`. -/
theorem nonlinearBasisEval_id {X Y : Type*} {K N : ℕ}
    (q : Fin K → X → ℝ) (p : Fin K → Fin N → ℝ) (y : Fin N → Y) (u : Y → ℝ) (x : X) :
    nonlinearBasisEval q id p y u x = linearBelNetEval q p y u x := by
  rw [nonlinearBasisEval_apply, linearBelNetEval_apply]; rfl

/-! ### 3. Two-neuron projection helper and 1D-sensor BelNet properties -/

/-- Exact two-neuron interpolation of two weight tables `p₁, p₂` on any two distinct input vectors
`z₁ ≠ z₂ : ι → ℝ` for any non-constant activation `aY`. -/
private lemma exists_twoNeuron_proj {ι : Type*} [Fintype ι] {K N N₁ : ℕ} (hN₁ : 2 ≤ N₁)
    {aY : ℝ → ℝ} (haY : ∃ t₀ t₁ : ℝ, aY t₀ ≠ aY t₁) {z₁ z₂ : ι → ℝ} (hz : z₁ ≠ z₂)
    (p₁ p₂ : Fin K → Fin N → ℝ) :
    ∃ (wY1 : Fin K → Matrix (Fin N₁) ι ℝ) (wY2 : Fin K → Matrix (Fin N) (Fin N₁) ℝ)
      (bY : Fin K → Fin N₁ → ℝ),
      (∀ k, (wY2 k).mulVec (fun m ↦ aY ((wY1 k).mulVec z₁ m + bY k m)) = p₁ k) ∧
      (∀ k, (wY2 k).mulVec (fun m ↦ aY ((wY1 k).mulVec z₂ m + bY k m)) = p₂ k) := by
  classical
  have hsep : ∃ t₀ t₁ : ℝ, aY t₀ ≠ 0 ∧ aY t₀ - aY t₁ ≠ 0 := by
    rcases haY with ⟨s₀, s₁, hs⟩
    by_cases h0 : aY s₀ = 0
    · exact ⟨s₁, s₀, fun h1 ↦ hs (h0.trans h1.symm), sub_ne_zero.mpr (Ne.symm hs)⟩
    · exact ⟨s₀, s₁, h0, sub_ne_zero.mpr hs⟩
  rcases hsep with ⟨t₀, t₁, ha₀, hΔ⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, z₁ i₀ ≠ z₂ i₀ := Function.ne_iff.mp hz
  have hdz : z₁ i₀ - z₂ i₀ ≠ 0 := sub_ne_zero.mpr hi₀
  let α : ℝ := (t₀ - t₁) / (z₁ i₀ - z₂ i₀)
  let β : ℝ := t₀ - α * z₁ i₀
  let m₀ : Fin N₁ := ⟨0, by omega⟩; let m₁ : Fin N₁ := ⟨1, by omega⟩
  have hmne : m₀ ≠ m₁ := fun h ↦ by have := congrArg Fin.val h; norm_num [m₀, m₁] at this
  let wY1 : Fin K → Matrix (Fin N₁) ι ℝ :=
    fun _ ↦ Matrix.of fun m i ↦ if m = m₀ ∧ i = i₀ then α else 0
  let bY : Fin K → Fin N₁ → ℝ := fun _ m ↦ if m = m₀ then β else t₀
  let wY2 : Fin K → Matrix (Fin N) (Fin N₁) ℝ := fun k ↦ Matrix.of fun j m ↦
    if m = m₀ then (p₁ k j - p₂ k j) / (aY t₀ - aY t₁)
    else if m = m₁ then (aY t₀ * p₂ k j - aY t₁ * p₁ k j) / (aY t₀ * (aY t₀ - aY t₁)) else 0
  have haff₁ : ∀ k, (wY1 k).mulVec z₁ m₀ + bY k m₀ = t₀ := fun k ↦ by
    simp only [wY1, bY, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and, ↓reduceIte,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]; ring
  have haff₂ : ∀ k, (wY1 k).mulVec z₂ m₀ + bY k m₀ = t₁ := fun k ↦ by
    simp only [wY1, bY, Matrix.mulVec, dotProduct, Matrix.of_apply, true_and, ↓reduceIte,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    dsimp only [α, β]; field_simp [hdz]; ring
  have hconst : ∀ (z : ι → ℝ) k, (wY1 k).mulVec z m₁ + bY k m₁ = t₀ := fun z k ↦ by
    simp [wY1, bY, hmne.symm, Matrix.mulVec, dotProduct]
  have hsum : ∀ (k : Fin K) (j : Fin N) (v : Fin N₁ → ℝ), (wY2 k).mulVec v j =
      ((p₁ k j - p₂ k j) / (aY t₀ - aY t₁)) * v m₀ +
      ((aY t₀ * p₂ k j - aY t₁ * p₁ k j) / (aY t₀ * (aY t₀ - aY t₁))) * v m₁ := by
    intro k j v; rw [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hmne.symm, Finset.mem_univ m₁⟩)]
    have hrest :
        ∑ m ∈ ((Finset.univ : Finset (Fin N₁)).erase m₀).erase m₁, wY2 k j m * v m = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [wY2, (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1, (Finset.mem_erase.mp hm).1]
    rw [hrest, add_zero]; simp [wY2, hmne.symm]
  refine ⟨wY1, wY2, bY, fun k ↦ ?_, fun k ↦ ?_⟩
  · ext j; rw [hsum, haff₁ k, hconst z₁ k]; field_simp [ha₀, hΔ]; ring
  · ext j; rw [hsum, haff₂ k, hconst z₂ k]; field_simp [ha₀, hΔ]; ring

namespace BelNetParams

/-- `BelNetParams.eval` as an instance of `nonlinearBasisEval`. -/
theorem eval_eq_nonlinearBasisEval {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.eval aX aY aU y u x =
      nonlinearBasisEval (fun k z ↦ aX (⟪θ.qDir k, z⟫_ℝ + θ.bX k)) aU (θ.projVec aY y) y u x := by
  rw [eval_def, nonlinearBasisEval_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← projVec_def, dotProduct_comm, dotProduct]

/-- Equivalence between coordinatewise `BelNetParams.eval` and stacked `BelNetParams.matrixEval`. -/
theorem eval_eq_matrixEval {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.eval aX aY aU y u x = θ.matrixEval aX aY aU y u x := by
  rw [eval_def, matrixEval_def, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconstr : θ.constrMatrix.mulVec (fun l ↦ x l) k = ⟪θ.qDir k, x⟫_ℝ := by
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]
  have hproj : (θ.projMatrix aY y).mulVec (fun j ↦ u (y j)) k =
      (fun j ↦ u (y j)) ⬝ᵥ θ.projVec aY y k := by
    rw [Matrix.mulVec, dotProduct_comm, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [projMatrix_apply]
  rw [hconstr, hproj, projVec_def, mul_comm]

/-- Single-neuron realization of any constant weight family $p \in \mathbb{R}^{K \times N}$ when
$0 < N_1$ and $a_y \not\equiv 0$, reducing `eval` with $a_u = \mathrm{id}$ to `linearBelNetEval`. -/
theorem exists_projVec_eq {d K N N₁ : ℕ} (hN₁ : 0 < N₁) {aY : ℝ → ℝ} (haY : ∃ t₀ : ℝ, aY t₀ ≠ 0)
    (qDir : Fin K → EuclideanSpace ℝ (Fin d)) (bX : Fin K → ℝ) (p : Fin K → Fin N → ℝ) :
    ∃ θ : BelNetParams d K N N₁, θ.qDir = qDir ∧ θ.bX = bX ∧
      (∀ (y : Fin N → ℝ) (k : Fin K), θ.projVec aY y k = p k) ∧
      ∀ (aX : ℝ → ℝ) (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        θ.eval aX aY id y u x =
          linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) p y u x := by
  rcases haY with ⟨t₀, ht₀⟩
  let m₀ : Fin N₁ := ⟨0, hN₁⟩
  let θ : BelNetParams d K N N₁ := {
    qDir := qDir, wY1 := 0, bX := bX, bY := fun _ _ ↦ t₀
    wY2 := fun k ↦ Matrix.of fun j m ↦ if m = m₀ then p k j / aY t₀ else 0 }
  have hproj : ∀ (y : Fin N → ℝ) (k : Fin K), θ.projVec aY y k = p k := fun y k ↦ by
    ext j; simp [θ, Matrix.mulVec, dotProduct, div_mul_cancel₀ _ ht₀]
  refine ⟨θ, rfl, rfl, hproj, fun aX y u x ↦ ?_⟩
  rw [eval_eq_nonlinearBasisEval, funext (hproj y), nonlinearBasisEval_id]

/-- Single-network multi-sensor adaptation: whenever $2 \le N_1$ and $a_y$ is non-constant, a
single `θ : BelNetParams d K N N₁` simultaneously maps any two distinct sensor vectors `y₁ ≠ y₂`
to arbitrary weight tables `p₁, p₂` and reduces to `linearBelNetEval` on both grids. -/
theorem exists_projVec_eq_pair {d K N N₁ : ℕ} (hN₁ : 2 ≤ N₁) {aY : ℝ → ℝ}
    (haY : ∃ t₀ t₁ : ℝ, aY t₀ ≠ aY t₁) (qDir : Fin K → EuclideanSpace ℝ (Fin d))
    (bX : Fin K → ℝ) (y₁ y₂ : Fin N → ℝ) (hy : y₁ ≠ y₂) (p₁ p₂ : Fin K → Fin N → ℝ) :
    ∃ θ : BelNetParams d K N N₁, θ.qDir = qDir ∧ θ.bX = bX ∧
      (∀ k : Fin K, θ.projVec aY y₁ k = p₁ k) ∧
      (∀ k : Fin K, θ.projVec aY y₂ k = p₂ k) ∧
      (∀ (aX : ℝ → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        θ.eval aX aY id y₁ u x =
          linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) p₁ y₁ u x) ∧
      (∀ (aX : ℝ → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        θ.eval aX aY id y₂ u x =
          linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) p₂ y₂ u x) := by
  obtain ⟨wY1, wY2, bY, hp₁, hp₂⟩ := exists_twoNeuron_proj hN₁ haY hy p₁ p₂
  let θ : BelNetParams d K N N₁ := ⟨qDir, wY1, wY2, bX, bY⟩
  have h₁ : ∀ k : Fin K, θ.projVec aY y₁ k = p₁ k := fun k ↦ by rw [projVec_def]; exact hp₁ k
  have h₂ : ∀ k : Fin K, θ.projVec aY y₂ k = p₂ k := fun k ↦ by rw [projVec_def]; exact hp₂ k
  refine ⟨θ, rfl, rfl, h₁, h₂, fun aX u x ↦ ?_, fun aX u x ↦ ?_⟩
  · rw [eval_eq_nonlinearBasisEval, funext h₁, nonlinearBasisEval_id]
  · rw [eval_eq_nonlinearBasisEval, funext h₂, nonlinearBasisEval_id]

/-- Continuity of $x \mapsto \theta.\mathrm{eval}(a_x, a_y, a_u, y, u, x)$ on $\mathbb{R}^d$ when
$a_x$ is continuous. -/
theorem continuous_eval_x {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁)
    {aX : ℝ → ℝ} (haX : Continuous aX) (aY aU : ℝ → ℝ) (y : Fin N → ℝ) (u : ℝ → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ θ.eval aX aY aU y u x) := by
  simp_rw [eval_def]
  exact continuous_finsetSum _ fun k _ ↦
    (haX.comp ((continuous_const.inner continuous_id).add continuous_const)).mul continuous_const

/-- $C^m$ smoothness of $x \mapsto \theta.\mathrm{eval}(a_x, a_y, a_u, y, u, x)$ on $\mathbb{R}^d$
when $a_x$ is $C^m$. -/
theorem contDiff_eval_x {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁) {m : WithTop ℕ∞}
    {aX : ℝ → ℝ} (haX : ContDiff ℝ m aX) (aY aU : ℝ → ℝ) (y : Fin N → ℝ) (u : ℝ → ℝ) :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦ θ.eval aX aY aU y u x) := by
  simp_rw [eval_def]
  exact ContDiff.sum fun k _ ↦
    (haX.comp (((contDiff_const (c := θ.qDir k)).inner ℝ contDiff_id).add contDiff_const)).mul
      contDiff_const

end BelNetParams

/-! ### 4. Domain-independent multi-dimensional sensor BelNet properties -/

namespace BelNetSpatialParams

/-- `BelNetSpatialParams.eval` as an instance of `nonlinearBasisEval`. -/
theorem eval_eq_nonlinearBasisEval {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.eval aX aY aU y u x =
      nonlinearBasisEval (fun k z ↦ aX (⟪θ.qDir k, z⟫_ℝ + θ.bX k)) aU (θ.projVec aY y) y u x := by
  rw [eval_def, nonlinearBasisEval_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_comm, dotProduct]

/-- Exact equivalence between `BelNetSpatialParams.eval` and `BelNetSpatialParams.matrixEval`. -/
theorem eval_eq_matrixEval {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
    (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    θ.eval aX aY aU y u x = θ.matrixEval aX aY aU y u x := by
  rw [eval_def, matrixEval_def, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconstr : θ.constrMatrix.mulVec (fun l ↦ x l) k = ⟪θ.qDir k, x⟫_ℝ := by
    rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [mul_comm]
  have hproj : (θ.projMatrix aY y).mulVec (fun j ↦ u (y j)) k =
      (fun j ↦ u (y j)) ⬝ᵥ θ.projVec aY y k := by
    rw [Matrix.mulVec, dotProduct_comm, dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [projMatrix_apply]
  rw [hconstr, hproj, mul_comm]

/-- Single-neuron realization of any target weight family `p` for `BelNetSpatialParams`. -/
theorem exists_projVec_eq {d₁ d K N N₁ : ℕ} (hN₁ : 0 < N₁) {aY : ℝ → ℝ}
    (haY : ∃ t₀ : ℝ, aY t₀ ≠ 0) (qDir : Fin K → EuclideanSpace ℝ (Fin d))
    (bX : Fin K → ℝ) (p : Fin K → Fin N → ℝ) :
    ∃ θ : BelNetSpatialParams d₁ d K N N₁, θ.qDir = qDir ∧ θ.bX = bX ∧
      (∀ (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (k : Fin K), θ.projVec aY y k = p k) ∧
      ∀ (aX : ℝ → ℝ) (y : Fin N → EuclideanSpace ℝ (Fin d₁))
        (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        θ.eval aX aY id y u x =
          linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) p y u x := by
  rcases haY with ⟨t₀, ht₀⟩
  let m₀ : Fin N₁ := ⟨0, hN₁⟩
  let θ : BelNetSpatialParams d₁ d K N N₁ := {
    qDir := qDir, wY1 := 0, bX := bX, bY := fun _ _ ↦ t₀
    wY2 := fun k ↦ Matrix.of fun j m ↦ if m = m₀ then p k j / aY t₀ else 0 }
  have hproj : ∀ (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (k : Fin K),
      θ.projVec aY y k = p k := fun y k ↦ by
    ext j; simp [θ, Matrix.mulVec, dotProduct, div_mul_cancel₀ _ ht₀]
  refine ⟨θ, rfl, rfl, hproj, fun aX y u x ↦ ?_⟩
  rw [eval_eq_nonlinearBasisEval, funext (hproj y), nonlinearBasisEval_id]

/-- Single-network multi-sensor adaptation for `BelNetSpatialParams`: for $2 \le N_1$ and any
non-constant $a_y$, a single `θ` simultaneously maps distinct $d_1$-dimensional sensor grids
`y₁ ≠ y₂` to arbitrary weight tables `p₁, p₂`. -/
theorem exists_projVec_eq_pair {d₁ d K N N₁ : ℕ} (hN₁ : 2 ≤ N₁) {aY : ℝ → ℝ}
    (haY : ∃ t₀ t₁ : ℝ, aY t₀ ≠ aY t₁) (qDir : Fin K → EuclideanSpace ℝ (Fin d))
    (bX : Fin K → ℝ) (y₁ y₂ : Fin N → EuclideanSpace ℝ (Fin d₁)) (hy : y₁ ≠ y₂)
    (p₁ p₂ : Fin K → Fin N → ℝ) :
    ∃ θ : BelNetSpatialParams d₁ d K N N₁, θ.qDir = qDir ∧ θ.bX = bX ∧
      (∀ k : Fin K, θ.projVec aY y₁ k = p₁ k) ∧
      (∀ k : Fin K, θ.projVec aY y₂ k = p₂ k) ∧
      (∀ (aX : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        θ.eval aX aY id y₁ u x =
          linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) p₁ y₁ u x) ∧
      (∀ (aX : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin d₁) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        θ.eval aX aY id y₂ u x =
          linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) p₂ y₂ u x) := by
  have hz : (fun idx : Fin N × Fin d₁ ↦ y₁ idx.1 idx.2) ≠
      (fun idx : Fin N × Fin d₁ ↦ y₂ idx.1 idx.2) :=
    fun h ↦ hy (funext fun j ↦ by ext l; exact congrFun h (j, l))
  obtain ⟨wY1, wY2, bY, hp₁, hp₂⟩ := exists_twoNeuron_proj hN₁ haY hz p₁ p₂
  let θ : BelNetSpatialParams d₁ d K N N₁ := ⟨qDir, wY1, wY2, bX, bY⟩
  have h₁ : ∀ k : Fin K, θ.projVec aY y₁ k = p₁ k := fun k ↦ by rw [projVec_def]; exact hp₁ k
  have h₂ : ∀ k : Fin K, θ.projVec aY y₂ k = p₂ k := fun k ↦ by rw [projVec_def]; exact hp₂ k
  refine ⟨θ, rfl, rfl, h₁, h₂, fun aX u x ↦ ?_, fun aX u x ↦ ?_⟩
  · rw [eval_eq_nonlinearBasisEval, funext h₁, nonlinearBasisEval_id]
  · rw [eval_eq_nonlinearBasisEval, funext h₂, nonlinearBasisEval_id]

/-- Continuity of `BelNetSpatialParams.eval` in $x \in \mathbb{R}^d$ when $a_x$ is continuous. -/
theorem continuous_eval_x {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁)
    {aX : ℝ → ℝ} (haX : Continuous aX) (aY aU : ℝ → ℝ)
    (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (u : EuclideanSpace ℝ (Fin d₁) → ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ θ.eval aX aY aU y u x) := by
  simp_rw [eval_def]
  exact continuous_finsetSum _ fun k _ ↦
    (haX.comp ((continuous_const.inner continuous_id).add continuous_const)).mul continuous_const

/-- $C^m$ smoothness of `BelNetSpatialParams.eval` in $x \in \mathbb{R}^d$ when $a_x$ is $C^m$. -/
theorem contDiff_eval_x {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁) {m : WithTop ℕ∞}
    {aX : ℝ → ℝ} (haX : ContDiff ℝ m aX) (aY aU : ℝ → ℝ)
    (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (u : EuclideanSpace ℝ (Fin d₁) → ℝ) :
    ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦ θ.eval aX aY aU y u x) := by
  simp_rw [eval_def]
  exact ContDiff.sum fun k _ ↦
    (haX.comp (((contDiff_const (c := θ.qDir k)).inner ℝ contDiff_id).add contDiff_const)).mul
      contDiff_const

/-- Canonical equivalence `BelNetSpatialParams 1 d K N N₁ ≃ BelNetParams d K N N₁`. -/
def equivBelNetParams (d K N N₁ : ℕ) :
    BelNetSpatialParams 1 d K N N₁ ≃ BelNetParams d K N N₁ where
  toFun θ := ⟨θ.qDir, fun k ↦ Matrix.of fun m j ↦ θ.wY1 k m (j, 0), θ.wY2, θ.bX, θ.bY⟩
  invFun θ := ⟨θ.qDir, fun k ↦ Matrix.of fun m idx ↦ θ.wY1 k m idx.1, θ.wY2, θ.bX, θ.bY⟩
  left_inv θ := by
    ext k m idx
    · rfl
    · cases idx with | mk j l => fin_cases l; rfl
    all_goals rfl
  right_inv θ := by ext <;> simp

@[simp, grind =] theorem equivBelNetParams_apply_qDir {d K N N₁ : ℕ}
    (θ : BelNetSpatialParams 1 d K N N₁) : (equivBelNetParams d K N N₁ θ).qDir = θ.qDir := by rfl

@[simp, grind =] theorem equivBelNetParams_symm_apply_qDir {d K N N₁ : ℕ}
    (θ : BelNetParams d K N N₁) : ((equivBelNetParams d K N N₁).symm θ).qDir = θ.qDir := by rfl

@[simp, grind =] theorem equivBelNetParams_apply_bX {d K N N₁ : ℕ}
    (θ : BelNetSpatialParams 1 d K N N₁) : (equivBelNetParams d K N N₁ θ).bX = θ.bX := by rfl

@[simp, grind =] theorem equivBelNetParams_symm_apply_bX {d K N N₁ : ℕ}
    (θ : BelNetParams d K N N₁) : ((equivBelNetParams d K N N₁).symm θ).bX = θ.bX := by rfl

/-- Evaluation agreement between `BelNetSpatialParams 1` and `BelNetParams` under
`equivBelNetParams`. -/
theorem eval_symm_equivBelNetParams {d K N N₁ : ℕ} (θ : BelNetParams d K N N₁)
    (aX aY aU : ℝ → ℝ) (y : Fin N → ℝ) (u : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ((equivBelNetParams d K N N₁).symm θ).eval aX aY aU
      (fun j ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ y j) (fun z ↦ u (z 0)) x =
      θ.eval aX aY aU y u x := by
  rw [eval_def, BelNetParams.eval_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2; rw [projVec_def]; congr 2; ext m; congr 1
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  simp [equivBelNetParams, Fintype.sum_prod_type]

end BelNetSpatialParams

/-! ### 5. Concrete intended-domain non-vacuity witnesses -/

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr zero_lt_one) (Real.cosh_pos 1)

/-- Non-constancy of `Real.tanh`: `Real.tanh 0 ≠ Real.tanh 1`. -/
theorem exists_tanh_ne : ∃ t₀ t₁ : ℝ, Real.tanh t₀ ≠ Real.tanh t₁ :=
  ⟨0, 1, by rw [Real.tanh_zero]; exact tanh_one_pos.ne⟩

/-- Concrete two-mode `BelNetParams 2 2 3 4` instance in $\mathbb{R}^2$. -/
noncomputable def witnessBelNetParams : BelNetParams 2 2 3 4 where
  qDir := ![!₂[1, 0], !₂[0, 1]]
  wY1 := fun k ↦ Matrix.of fun m j ↦ if m.val = j.val then (k.val + 1 : ℝ) else 0
  wY2 := fun k ↦ Matrix.of fun j m ↦ if j.val = 0 ∧ m.val = 0 then (k.val + 1 : ℝ) else 0
  bX := 0
  bY := fun _ _ ↦ 1

/-- Non-vacuity witness for `BelNetParams` with `Real.tanh` and ReLU activations: real-analytic
output agreeing with `matrixEval` and taking three pairwise distinct values on $\mathbb{R}^2$. -/
theorem witnessBelNetParams_nonvacuous :
    let y : Fin 3 → ℝ := ![0, 1 / 3, 1]
    let u : ℝ → ℝ := fun s ↦ s ^ 2 + 1
    let relu : ℝ → ℝ := fun t ↦ max 0 t
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦
      witnessBelNetParams.eval Real.tanh Real.tanh relu y u x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      witnessBelNetParams.eval Real.tanh Real.tanh relu y u x =
        witnessBelNetParams.matrixEval Real.tanh Real.tanh relu y u x) ∧
    witnessBelNetParams.eval Real.tanh Real.tanh relu y u !₂[0, 0] = 0 ∧
    0 < witnessBelNetParams.eval Real.tanh Real.tanh relu y u !₂[1, 0] ∧
    witnessBelNetParams.eval Real.tanh Real.tanh relu y u !₂[1, 0] <
      witnessBelNetParams.eval Real.tanh Real.tanh relu y u !₂[0, 1] := by
  dsimp only
  have htanh_smooth : ContDiff ℝ ⊤ Real.tanh := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'
  have hpv (k : Fin 2) :
      ((fun j : Fin 3 ↦ (![(0 : ℝ), 1 / 3, 1] j) ^ 2 + 1) ⬝ᵥ
        witnessBelNetParams.projVec Real.tanh ![0, 1 / 3, 1] k) =
      (k.val + 1 : ℝ) * Real.tanh 1 := by
    rw [dotProduct, Fin.sum_univ_three]
    simp [witnessBelNetParams, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have heval (a b : ℝ) : witnessBelNetParams.eval Real.tanh Real.tanh (fun t ↦ max 0 t)
      ![0, 1 / 3, 1] (fun s ↦ s ^ 2 + 1) !₂[a, b] =
      Real.tanh a * Real.tanh 1 + Real.tanh b * (2 * Real.tanh 1) := by
    have h2pos : (0 : ℝ) ≤ 2 * Real.tanh 1 := by linarith [tanh_one_pos]
    rw [BelNetParams.eval_def, Fin.sum_univ_two]
    simp_rw [← BelNetParams.projVec_def]
    rw [hpv 0, hpv 1]
    simp [witnessBelNetParams, PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [max_eq_right tanh_one_pos.le, max_eq_right h2pos]
  refine ⟨witnessBelNetParams.contDiff_eval_x htanh_smooth _ _ _ _,
    fun x ↦ witnessBelNetParams.eval_eq_matrixEval _ _ _ _ _ x,
    by rw [heval]; simp, by rw [heval]; simp [tanh_one_pos.ne'],
    by rw [heval, heval]; simp; nlinarith [tanh_one_pos]⟩

/-- Concrete `BelNetSpatialParams 2 3 2 2 3` mapping 2D sensors into $\mathbb{R}^3$. -/
noncomputable def witnessBelNetSpatialParams : BelNetSpatialParams 2 3 2 2 3 where
  qDir := ![!₂[1, 0, 1], !₂[0, 1, 2]]
  wY1 := fun _ ↦ Matrix.of fun m idx ↦ if m.val = idx.1.val ∧ idx.2 = 0 then 1 else 0
  wY2 := fun k ↦ Matrix.of fun j m ↦ if j = 0 ∧ m = 0 then (k.val + 1 : ℝ) else 0
  bX := 0
  bY := fun _ _ ↦ 1

/-- Non-vacuity witness for `BelNetSpatialParams` across distinct dimensions (`d₁ = 2 ≠ 3 = d`). -/
theorem witnessBelNetSpatialParams_nonvacuous :
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1]]
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 ^ 2 + z 1 ^ 2 + 1
    let relu : ℝ → ℝ := fun t ↦ max 0 t
    (∀ x : EuclideanSpace ℝ (Fin 3),
      witnessBelNetSpatialParams.eval Real.tanh Real.tanh relu y u x =
        witnessBelNetSpatialParams.matrixEval Real.tanh Real.tanh relu y u x) ∧
    witnessBelNetSpatialParams.eval Real.tanh Real.tanh relu y u !₂[0, 0, 0] = 0 ∧
    0 < witnessBelNetSpatialParams.eval Real.tanh Real.tanh relu y u !₂[1, 0, 0] ∧
    witnessBelNetSpatialParams.eval Real.tanh Real.tanh relu y u !₂[1, 0, 0] <
      witnessBelNetSpatialParams.eval Real.tanh Real.tanh relu y u !₂[0, 1, 0] := by
  dsimp only
  let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[0, 0], !₂[1, 1]]
  let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0 ^ 2 + z 1 ^ 2 + 1
  have hpv (k : Fin 2) : ((fun j ↦ u (y j)) ⬝ᵥ witnessBelNetSpatialParams.projVec Real.tanh y k) =
      (k.val + 1 : ℝ) * Real.tanh 1 := by
    rw [dotProduct, Fin.sum_univ_two]
    simp [witnessBelNetSpatialParams, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, y, u]
  have heval (a b c : ℝ) : witnessBelNetSpatialParams.eval Real.tanh Real.tanh (fun t ↦ max 0 t)
      y u !₂[a, b, c] =
      Real.tanh (a + c) * Real.tanh 1 + Real.tanh (b + 2 * c) * (2 * Real.tanh 1) := by
    have h2pos : (0 : ℝ) ≤ 2 * Real.tanh 1 := by linarith [tanh_one_pos]
    rw [BelNetSpatialParams.eval_def, Fin.sum_univ_two, hpv 0, hpv 1]
    simp [witnessBelNetSpatialParams, PiLp.inner_apply, Fin.sum_univ_three]
    norm_num [max_eq_right tanh_one_pos.le, max_eq_right h2pos, mul_comm c 2]
  exact ⟨fun x ↦ witnessBelNetSpatialParams.eval_eq_matrixEval _ _ _ _ _ x,
    by rw [heval]; simp, by rw [heval]; simp [tanh_one_pos.ne'],
    by rw [heval, heval]; simp; nlinarith [tanh_one_pos]⟩

/-- Witness for single-network two-grid adaptation with `Real.tanh`: a single
`BelNetParams 2 2 3 2` simultaneously realizes distinct weight tables on two distinct grids. -/
theorem witness_projVec_eq_pair_tanh :
    let y₁ : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let y₂ : Fin 3 → ℝ := ![1 / 4, 3 / 4, 1]
    let p₁ : Fin 2 → Fin 3 → ℝ := ![![1 / 6, 2 / 3, 1 / 6], ![1 / 3, 1 / 3, 1 / 3]]
    let p₂ : Fin 2 → Fin 3 → ℝ := ![![1 / 2, 1 / 4, 1 / 4], ![0, 1 / 2, 1 / 2]]
    y₁ ≠ y₂ ∧ p₁ ≠ p₂ ∧
      ∃ θ : BelNetParams 2 2 3 2,
        (∀ k : Fin 2, θ.projVec Real.tanh y₁ k = p₁ k) ∧
        (∀ k : Fin 2, θ.projVec Real.tanh y₂ k = p₂ k) := by
  dsimp only
  have hy : (![(0 : ℝ), 1 / 2, 1] : Fin 3 → ℝ) ≠ ![1 / 4, 3 / 4, 1] := fun h ↦ by
    have := congrFun h 0; norm_num at this
  have hp : (![![(1 / 6 : ℝ), 2 / 3, 1 / 6], ![1 / 3, 1 / 3, 1 / 3]] : Fin 2 → Fin 3 → ℝ) ≠
      ![![1 / 2, 1 / 4, 1 / 4], ![0, 1 / 2, 1 / 2]] := fun h ↦ by
    have := congrFun (congrFun h 0) 0; norm_num at this
  obtain ⟨θ, _, _, h₁, h₂, _, _⟩ :=
    BelNetParams.exists_projVec_eq_pair (le_refl 2) exists_tanh_ne
      (![!₂[1, 0], !₂[0, 1]] : Fin 2 → EuclideanSpace ℝ (Fin 2)) 0
      ![0, 1 / 2, 1] ![1 / 4, 3 / 4, 1] hy
      ![![1 / 6, 2 / 3, 1 / 6], ![1 / 3, 1 / 3, 1 / 3]]
      ![![1 / 2, 1 / 4, 1 / 4], ![0, 1 / 2, 1 / 2]]
  exact ⟨hy, hp, θ, h₁, h₂⟩

end Papers.arxiv_2212_07336
