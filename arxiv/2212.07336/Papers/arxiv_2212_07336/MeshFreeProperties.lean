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

public import PaperLib.Analysis.Approximation.OperatorApproximation.TauberWiener
public import Papers.arxiv_2212_07336.BelNetFormulation
public import Papers.arxiv_2212_07336.LagrangeQuadrature

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Multi-Scale De-Aliasing and Mesh-Free Structural Properties of BelNet

Formalization under standard Lean axioms of the discretization-invariance, multi-scale aliasing
resolution, prediction-freeness, and domain-independence properties in Sections 1–2 (`main.tex`
lines 166–256, Table 1, Figs. 2–5, `disc_free.tex`, `pred_free.tex`, `domain_free.tex`) of Zecheng
Zhang, Wing Tat Leung, and Hayden Schaeffer, *BelNet: Basis enhanced learning, a mesh-free neural
operator* (`arXiv:2212.07336v1`; *Proceedings of the Royal Society A* **479**, 20230043, 2023,
DOI `10.1098/rspa.2023.0043`).

## Main declarations

* **Multi-scale aliasing obstruction (`Section 1`)**: `aliasingSampleOne`, `aliasingSampleTwo`,
  `uniformThreeSensors`, `adaptedThreeSensors`, `aliasingSampleOne_ne_aliasingSampleTwo`,
  `aliasingSampleOne_uniformThreeSensors`, `aliasingSampleTwo_uniformThreeSensors`,
  `aliasingSampleTwo_adaptedThreeSensors`, `fixedSensorDeepONet_uniformThreeSensors_eq`,
  `not_exists_uniformThreeSensors_deepONet_approx`.
* **Discretization-invariant `Real.tanh` BelNet separation (`Section 2`)**:
  `belNet_separates_aliased_samples`.
* **Mesh-free structural properties (`Section 3`)**: `BelNetSpatialParams.uniform_lagrange_approx`,
  `belNetSpatial_mesh_free_properties`, `belNetSpatial_mesh_free_witness`.
-/

public section

namespace Papers.arxiv_2212_07336

open MeasureTheory PaperLib
open scoped BigOperators InnerProductSpace Matrix Polynomial Topology

/-! ### 1. Multi-scale aliasing obstruction for fixed-sensor DeepONet -/

/-- Fundamental-frequency sample $u_1(y) = \sin(y)$ on $[0, 2\pi]$. -/
noncomputable def aliasingSampleOne : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ) :=
  ⟨fun y ↦ Real.sin (y : ℝ), Real.continuous_sin.comp continuous_subtype_val⟩

@[simp, grind =]
theorem aliasingSampleOne_apply (y : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    aliasingSampleOne y = Real.sin (y : ℝ) := by rfl

/-- Multi-scale sample $u_2(y) = \sin(4 y)$ on $[0, 2\pi]$. -/
noncomputable def aliasingSampleTwo : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ) :=
  ⟨fun y ↦ Real.sin (4 * (y : ℝ)),
    Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)⟩

@[simp, grind =]
theorem aliasingSampleTwo_apply (y : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    aliasingSampleTwo y = Real.sin (4 * (y : ℝ)) := by rfl

/-- Uniform 3-sensor grid $(0, \pi, 2\pi)$ on $[0, 2\pi]$. -/
noncomputable def uniformThreeSensors : Fin 3 → Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ![⟨0, ⟨le_rfl, by positivity⟩⟩,
    ⟨Real.pi, ⟨Real.pi_nonneg, by linarith [Real.pi_pos]⟩⟩,
    ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩⟩]

theorem uniformThreeSensors_apply (j : Fin 3) :
    uniformThreeSensors j =
      ![⟨0, ⟨le_rfl, by positivity⟩⟩,
        ⟨Real.pi, ⟨Real.pi_nonneg, by linarith [Real.pi_pos]⟩⟩,
        ⟨2 * Real.pi, ⟨by positivity, le_rfl⟩⟩] j := by rfl

/-- Sample-adapted 3-sensor configuration $(0, 2\pi - \pi/8, \pi - \pi/8 - \pi/4)$ on $[0, 2\pi]$
resolving the frequency-4 aliasing. -/
noncomputable def adaptedThreeSensors : Fin 3 → Set.Icc (0 : ℝ) (2 * Real.pi) :=
  ![⟨0, ⟨le_rfl, by positivity⟩⟩,
    ⟨2 * Real.pi - Real.pi / 8, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩,
    ⟨Real.pi - Real.pi / 8 - Real.pi / 4, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩]

theorem adaptedThreeSensors_apply (j : Fin 3) :
    adaptedThreeSensors j =
      ![⟨0, ⟨le_rfl, by positivity⟩⟩,
        ⟨2 * Real.pi - Real.pi / 8, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩,
        ⟨Real.pi - Real.pi / 8 - Real.pi / 4,
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩] j := by rfl

/-- `aliasingSampleOne` ($\sin y$) and `aliasingSampleTwo` ($\sin(4 y)$) are distinct continuous
functions on $[0, 2\pi]$. -/
theorem aliasingSampleOne_ne_aliasingSampleTwo : aliasingSampleOne ≠ aliasingSampleTwo := by
  intro heq
  let y₀ : Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have hval := DFunLike.congr_fun heq y₀
  simp only [aliasingSampleOne_apply, aliasingSampleTwo_apply, y₀] at hval
  have h4 : 4 * (Real.pi / 2) = 2 * Real.pi := by ring
  rw [Real.sin_pi_div_two, h4, Real.sin_two_pi] at hval
  exact one_ne_zero hval

/-- On `uniformThreeSensors`, `aliasingSampleOne` vanishes identically. -/
theorem aliasingSampleOne_uniformThreeSensors :
    (fun j : Fin 3 ↦ aliasingSampleOne (uniformThreeSensors j)) = 0 := by
  ext j
  fin_cases j <;> simp [uniformThreeSensors_apply, Real.sin_pi, Real.sin_two_pi]

/-- On `uniformThreeSensors`, `aliasingSampleTwo` also vanishes identically, aliasing completely
with `aliasingSampleOne`. -/
theorem aliasingSampleTwo_uniformThreeSensors :
    (fun j : Fin 3 ↦ aliasingSampleTwo (uniformThreeSensors j)) = 0 := by
  ext j
  fin_cases j
  · simp [uniformThreeSensors_apply]
  · simp only [Fin.mk_one, aliasingSampleTwo_apply, uniformThreeSensors_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
    simpa using Real.sin_nat_mul_pi 4
  · simp only [Fin.reduceFinMk, aliasingSampleTwo_apply, uniformThreeSensors_apply,
      Matrix.cons_val, Pi.zero_apply]
    have h8 : 4 * (2 * Real.pi) = (8 : ℕ) * Real.pi := by push_cast; ring
    rw [h8, Real.sin_nat_mul_pi]

/-- On `adaptedThreeSensors`, `aliasingSampleTwo` evaluates to `![0, -1, 1]`, breaking the
fixed-grid aliasing with `aliasingSampleOne`. -/
theorem aliasingSampleTwo_adaptedThreeSensors :
    (fun j : Fin 3 ↦ aliasingSampleTwo (adaptedThreeSensors j)) = ![0, -1, 1] ∧
      (fun j : Fin 3 ↦ aliasingSampleTwo (adaptedThreeSensors j)) ≠
        (fun j : Fin 3 ↦ aliasingSampleOne (uniformThreeSensors j)) := by
  have heval : (fun j : Fin 3 ↦ aliasingSampleTwo (adaptedThreeSensors j)) = ![0, -1, 1] := by
    ext j
    fin_cases j
    · simp [adaptedThreeSensors_apply]
    · simp only [Fin.mk_one, aliasingSampleTwo_apply, adaptedThreeSensors_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      have h1 : 4 * (2 * Real.pi - Real.pi / 8) = -(Real.pi / 2) + (4 : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [h1, Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    · simp only [Fin.reduceFinMk, aliasingSampleTwo_apply, adaptedThreeSensors_apply,
        Matrix.cons_val]
      have h2 : 4 * (Real.pi - Real.pi / 8 - Real.pi / 4) = Real.pi / 2 + 2 * Real.pi := by ring
      rw [h2, Real.sin_add_two_pi, Real.sin_pi_div_two]
  refine ⟨heval, ?_⟩
  rw [heval, aliasingSampleOne_uniformThreeSensors]
  intro h0
  have h1 := congrFun h0 1
  norm_num at h1

/-- Every fixed-sensor DeepONet branch-trunk inner product on `uniformThreeSensors` assigns
identical output fields to `aliasingSampleOne` and `aliasingSampleTwo`. -/
theorem fixedSensorDeepONet_uniformThreeSensors_eq {d K : ℕ}
    (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin K))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K))
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪g (WithLp.toLp 2 fun j ↦ aliasingSampleOne (uniformThreeSensors j)), f x⟫_ℝ =
      ⟪g (WithLp.toLp 2 fun j ↦ aliasingSampleTwo (uniformThreeSensors j)), f x⟫_ℝ := by
  rw [aliasingSampleOne_uniformThreeSensors, aliasingSampleTwo_uniformThreeSensors]

/-- Aliasing obstruction for fixed-sensor DeepONet on `uniformThreeSensors`: whenever a target
operator $G : V \to C(K_2, \mathbb{R})$ separates `aliasingSampleOne` and `aliasingSampleTwo` by at
least $2\varepsilon$ at some $x_0 \in K_2$, no branch map $g$ and trunk map $f$ on
`uniformThreeSensors` can achieve uniform error $< \varepsilon$ on $V \times K_2$. -/
theorem not_exists_uniformThreeSensors_deepONet_approx {d : ℕ}
    {K₂ : Set (EuclideanSpace ℝ (Fin d))}
    {V : Set C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ)}
    (hu₁ : aliasingSampleOne ∈ V) (hu₂ : aliasingSampleTwo ∈ V)
    (G : V → C(K₂, ℝ)) {ε : ℝ} (x₀ : K₂)
    (hsep : 2 * ε ≤ |G ⟨aliasingSampleOne, hu₁⟩ x₀ - G ⟨aliasingSampleTwo, hu₂⟩ x₀|) :
    ¬ ∃ (K : ℕ) (g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin K))
        (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin K)),
      ∀ (u : V) (x : K₂),
        |G u x - ⟪g (WithLp.toLp 2 fun j ↦ (u : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℝ))
          (uniformThreeSensors j)), f (x : EuclideanSpace ℝ (Fin d))⟫_ℝ| < ε := by
  rintro ⟨K, g, f, happrox⟩
  have h1 := happrox ⟨aliasingSampleOne, hu₁⟩ x₀
  have h2 := happrox ⟨aliasingSampleTwo, hu₂⟩ x₀
  rw [← fixedSensorDeepONet_uniformThreeSensors_eq g f x₀] at h2
  have htri := abs_sub_le (G ⟨aliasingSampleOne, hu₁⟩ x₀)
    ⟪g (WithLp.toLp 2 fun j ↦ aliasingSampleOne (uniformThreeSensors j)),
      f (x₀ : EuclideanSpace ℝ (Fin d))⟫_ℝ
    (G ⟨aliasingSampleTwo, hu₂⟩ x₀)
  rw [abs_sub_comm
    ⟪g (WithLp.toLp 2 fun j ↦ aliasingSampleOne (uniformThreeSensors j)),
      f (x₀ : EuclideanSpace ℝ (Fin d))⟫_ℝ] at htri
  linarith

/-! ### 2. Discretization-invariant `Real.tanh` BelNet separation of aliased samples -/

/-- Discretization-invariant BelNet resolves the multi-scale aliasing with `Real.tanh` across all
three activation layers: a single parameter tuple `θ : BelNetParams 1 1 3 2` separates
`(aliasingSampleOne, uniformThreeSensors)` from `(aliasingSampleTwo, adaptedThreeSensors)`. -/
theorem belNet_separates_aliased_samples :
    ∃ θ : BelNetParams 1 1 3 2,
      θ.eval Real.tanh Real.tanh Real.tanh (fun j ↦ (uniformThreeSensors j : ℝ))
        (fun s ↦ Real.sin s) (WithLp.toLp 2 ![1]) = 0 ∧
      θ.eval Real.tanh Real.tanh Real.tanh (fun j ↦ (adaptedThreeSensors j : ℝ))
        (fun s ↦ Real.sin (4 * s)) (WithLp.toLp 2 ![1]) = Real.tanh 1 ^ 2 ∧
      θ.eval Real.tanh Real.tanh Real.tanh (fun j ↦ (uniformThreeSensors j : ℝ))
        (fun s ↦ Real.sin s) (WithLp.toLp 2 ![1]) ≠
      θ.eval Real.tanh Real.tanh Real.tanh (fun j ↦ (adaptedThreeSensors j : ℝ))
        (fun s ↦ Real.sin (4 * s)) (WithLp.toLp 2 ![1]) := by
  let y₁ : Fin 3 → ℝ := fun j ↦ (uniformThreeSensors j : ℝ)
  let y₂ : Fin 3 → ℝ := fun j ↦ (adaptedThreeSensors j : ℝ)
  have hy : y₁ ≠ y₂ := fun h ↦ by
    have h1 := congrFun h 1
    simp only [y₁, y₂, uniformThreeSensors_apply, adaptedThreeSensors_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith [Real.pi_pos]
  obtain ⟨θ, hq, hb, _, hp₂, _, _⟩ :=
    BelNetParams.exists_projVec_eq_pair (d := 1) (K := 1) (N := 3) (N₁ := 2) (le_refl 2)
      exists_tanh_ne (fun _ ↦ WithLp.toLp 2 ![1]) 0 y₁ y₂ hy
      (fun _ ↦ ![0, 0, 1]) (fun _ ↦ ![0, 0, 1])
  have hev₁ : θ.eval Real.tanh Real.tanh Real.tanh y₁ (fun s ↦ Real.sin s)
      (WithLp.toLp 2 ![1]) = 0 := by
    rw [BelNetParams.eval_def, Fin.sum_univ_one]
    simp_rw [← BelNetParams.projVec_def]
    have hs₁ : (fun j : Fin 3 ↦ Real.sin (y₁ j)) =
        fun j ↦ aliasingSampleOne (uniformThreeSensors j) := rfl
    rw [hs₁, aliasingSampleOne_uniformThreeSensors]
    simp
  have hev₂ : θ.eval Real.tanh Real.tanh Real.tanh y₂ (fun s ↦ Real.sin (4 * s))
      (WithLp.toLp 2 ![1]) = Real.tanh 1 ^ 2 := by
    rw [BelNetParams.eval_def, Fin.sum_univ_one]
    simp_rw [← BelNetParams.projVec_def]
    have hs₂ : (fun j : Fin 3 ↦ Real.sin (4 * y₂ j)) =
        fun j ↦ aliasingSampleTwo (adaptedThreeSensors j) := rfl
    have hinn : ⟪WithLp.toLp 2 (![1] : Fin 1 → ℝ), WithLp.toLp 2 ![1]⟫_ℝ = 1 := by
      rw [PiLp.inner_apply]; simp
    have hdot : (![0, -1, 1] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, 1] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [hs₂, aliasingSampleTwo_adaptedThreeSensors.1, hp₂ 0, hq, hb, Pi.zero_apply, add_zero,
      hinn, hdot, sq]
  have htanh1 : Real.tanh 1 ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_pos_iff.mpr zero_lt_one).ne' (Real.cosh_pos 1).ne'
  refine ⟨θ, hev₁, hev₂, ?_⟩
  rw [hev₁, hev₂]
  exact (sq_pos_of_ne_zero htanh1).ne

/-! ### 3. Mesh-free structural properties of BelNet -/

/-- Uniform Tauber–Wiener BelNet operator approximation for `BelNetSpatialParams` (`d₁ = 1`)
across arbitrary compact families `K_y` of injective `(N + 1)`-sensor grids in
`EuclideanSpace ℝ (Fin 1)`. -/
theorem BelNetSpatialParams.uniform_lagrange_approx {d K N : ℕ} {a b : ℝ} (hab : a ≤ b)
    (p : Fin K → ℝ → ℝ) (hp : ∀ k, ContinuousOn (p k) (Set.Icc a b))
    {K_y : Set (Fin (N + 1) → EuclideanSpace ℝ (Fin 1))} (hKy : IsCompact K_y)
    (hKy_inj : ∀ y ∈ K_y, Function.Injective y)
    {aX aY : ℝ → ℝ} (haX : Continuous aX) (haY : Real.IsTauberWiener aY)
    (qDir : Fin K → EuclideanSpace ℝ (Fin d)) (bX : Fin K → ℝ)
    {K_x : Set (EuclideanSpace ℝ (Fin d))} (hKx : IsCompact K_x)
    {V : Set ℝ[X]} (hV_deg : ∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ N)
    (hV_bdd : ∃ M_u : ℝ, ∀ u ∈ V, ∀ i : ℕ, |u.coeff i| ≤ M_u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N₁ : ℕ) (_ : 0 < N₁) (θ : BelNetSpatialParams 1 d K (N + 1) N₁),
      θ.qDir = qDir ∧ θ.bX = bX ∧
      ∀ y ∈ K_y, ∀ u ∈ V, ∀ x ∈ K_x,
        |θ.eval aX aY id y (fun z ↦ u.eval (z 0)) x -
          ∫ t in Set.Icc a b,
            separableKernel p (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) x t * u.eval t| < ε := by
  let toVec : (Fin (N + 1) → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun y ↦ WithLp.toLp 2 fun j ↦ y j 0
  have htoVec : Continuous toVec := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp (continuous_apply j))
  have hKy' : IsCompact (toVec '' K_y) := hKy.image htoVec
  have hKy'_inj : ∀ y' ∈ toVec '' K_y, Function.Injective (y' : Fin (N + 1) → ℝ) := by
    rintro _ ⟨y, hy, rfl⟩ i j hij
    exact hKy_inj y hy (by ext l; fin_cases l; exact hij)
  obtain ⟨N₁, hN₁, η, hqDir, hbX, happrox⟩ :=
    belNet_uniform_lagrange_approx hab p hp hKy' hKy'_inj haX haY qDir bX hKx hV_deg hV_bdd hε
  refine ⟨N₁, hN₁, (BelNetSpatialParams.equivBelNetParams d K (N + 1) N₁).symm η,
    by simp [hqDir], by simp [hbX], fun y hy u hu x hx ↦ ?_⟩
  have hy_eq : (fun j : Fin (N + 1) ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦ (toVec y : Fin (N + 1) → ℝ) j) = y :=
    funext fun j ↦ by ext l; fin_cases l; rfl
  have hev := BelNetSpatialParams.eval_symm_equivBelNetParams η aX aY id
    (toVec y : Fin (N + 1) → ℝ) (fun t ↦ u.eval t) x
  rw [hy_eq] at hev
  rw [hev]
  exact happrox (toVec y) ⟨y, hy, rfl⟩ u hu x hx

/-- Comprehensive mesh-free structural theorem for `BelNetSpatialParams` (`main.tex`
Section 2.2–2.4, Table 1):
1. **Domain-independence & continuum prediction-freeness**: for any input dimension $d_1$,
   independent output dimension $d$ (e.g., space-to-spacetime $d = d_1 + 1$), sensor grid $y$,
   and input $u$, `θ.eval` agrees identically with `θ.matrixEval` across $\mathbb{R}^d$ and is
   $C^m$-smooth in $x \in \mathbb{R}^d$ whenever $a_x$ is $C^m$;
2. **Single-network exact two-grid discretization-invariance on $\mathbb{P}_N$**: for $2 \le N_1$,
   $a \le b$, non-constant $a_y$, integrable $p_k \in L^1([a, b])$, and any two injective
   $(N + 1)$-sensor grids $y_1, y_2$, a single `θ : BelNetSpatialParams 1 d K (N + 1) N₁`
   reproduces $\int_{[a, b]} \kappa(x, t) u(t)\, dt$ on both $y_1$ and $y_2$ for all
   $u \in \mathrm{degreeLE}\, \mathbb{R}\, N$ and $x \in \mathbb{R}^d$;
3. **Uniform Tauber–Wiener discretization-invariant approximation**: for continuous $p_k$ on
   $[a, b]$, continuous $a_x$, Tauber–Wiener $a_y$, compact injective $(N + 1)$-grid family $K_y$,
   compact $K_x \subseteq \mathbb{R}^d$, and coefficient-bounded $V \subseteq \mathrm{degreeLE}\,
   \mathbb{R}\, N$, a single `θ : BelNetSpatialParams 1 d K (N + 1) N₁` uniformly approximates the
   continuum integral within $\varepsilon$ across all $y \in K_y$, $u \in V$, and $x \in K_x$. -/
theorem belNetSpatial_mesh_free_properties :
    (∀ {d₁ d K N N₁ : ℕ} (θ : BelNetSpatialParams d₁ d K N N₁) {m : WithTop ℕ∞}
        {aX : ℝ → ℝ}, ContDiff ℝ m aX → ∀ (aY aU : ℝ → ℝ)
        (y : Fin N → EuclideanSpace ℝ (Fin d₁)) (u : EuclideanSpace ℝ (Fin d₁) → ℝ),
        ContDiff ℝ m (fun x : EuclideanSpace ℝ (Fin d) ↦ θ.eval aX aY aU y u x) ∧
          ∀ x : EuclideanSpace ℝ (Fin d),
            θ.eval aX aY aU y u x = θ.matrixEval aX aY aU y u x) ∧
    (∀ {d K N N₁ : ℕ}, 2 ≤ N₁ → ∀ {a b : ℝ}, a ≤ b →
        ∀ {aY : ℝ → ℝ}, (∃ t₀ t₁ : ℝ, aY t₀ ≠ aY t₁) →
        ∀ (aX : ℝ → ℝ) (qDir : Fin K → EuclideanSpace ℝ (Fin d)) (bX : Fin K → ℝ)
          (p : Fin K → ℝ → ℝ),
          (∀ k, IntegrableOn (p k) (Set.Icc a b) volume) →
        ∀ (y₁ y₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin 1)),
          Function.Injective y₁ → Function.Injective y₂ →
          ∃ θ : BelNetSpatialParams 1 d K (N + 1) N₁,
            θ.qDir = qDir ∧ θ.bX = bX ∧
            ∀ (u : ℝ[X]), u ∈ Polynomial.degreeLE ℝ N →
              ∀ (x : EuclideanSpace ℝ (Fin d)),
                θ.eval aX aY id y₁ (fun z ↦ u.eval (z 0)) x =
                  (∫ t in Set.Icc a b,
                    separableKernel p (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) x t * u.eval t) ∧
                θ.eval aX aY id y₂ (fun z ↦ u.eval (z 0)) x =
                  (∫ t in Set.Icc a b,
                    separableKernel p (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) x t * u.eval t)) ∧
    (∀ {d K N : ℕ} {a b : ℝ}, a ≤ b →
        ∀ (p : Fin K → ℝ → ℝ), (∀ k, ContinuousOn (p k) (Set.Icc a b)) →
        ∀ {K_y : Set (Fin (N + 1) → EuclideanSpace ℝ (Fin 1))},
          IsCompact K_y → (∀ y ∈ K_y, Function.Injective y) →
        ∀ {aX aY : ℝ → ℝ}, Continuous aX → Real.IsTauberWiener aY →
        ∀ (qDir : Fin K → EuclideanSpace ℝ (Fin d)) (bX : Fin K → ℝ)
          {K_x : Set (EuclideanSpace ℝ (Fin d))}, IsCompact K_x →
        ∀ {V : Set ℝ[X]}, (∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ N) →
          (∃ M_u : ℝ, ∀ u ∈ V, ∀ i : ℕ, |u.coeff i| ≤ M_u) →
        ∀ {ε : ℝ}, 0 < ε →
          ∃ (N₁ : ℕ) (_ : 0 < N₁) (θ : BelNetSpatialParams 1 d K (N + 1) N₁),
            θ.qDir = qDir ∧ θ.bX = bX ∧
            ∀ y ∈ K_y, ∀ u ∈ V, ∀ x ∈ K_x,
              |θ.eval aX aY id y (fun z ↦ u.eval (z 0)) x -
                ∫ t in Set.Icc a b,
                  separableKernel p (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) x t * u.eval t| < ε) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d₁ d K N N₁ θ m aX haX aY aU y u
    exact ⟨θ.contDiff_eval_x haX aY aU y u, fun x ↦ θ.eval_eq_matrixEval aX aY aU y u x⟩
  · intro d K N N₁ hN₁ a b hab aY haY aX qDir bX p hp y₁ y₂ hy₁ hy₂
    let y₁' : Fin (N + 1) → ℝ := fun j ↦ y₁ j 0
    let y₂' : Fin (N + 1) → ℝ := fun j ↦ y₂ j 0
    have hy₁' : Function.Injective y₁' := fun i j hij ↦ hy₁ (by ext l; fin_cases l; exact hij)
    have hy₂' : Function.Injective y₂' := fun i j hij ↦ hy₂ (by ext l; fin_cases l; exact hij)
    let w₁ : Fin K → Fin (N + 1) → ℝ := fun k ↦ lagrangeQuadWeight a b (p k) y₁'
    let w₂ : Fin K → Fin (N + 1) → ℝ := fun k ↦ lagrangeQuadWeight a b (p k) y₂'
    have hlin : ∀ (w : Fin K → Fin (N + 1) → ℝ) (y : Fin (N + 1) → EuclideanSpace ℝ (Fin 1))
        (u : ℝ[X]) (x : EuclideanSpace ℝ (Fin d)),
        linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) w y
          (fun z ↦ u.eval (z 0)) x =
        linearBelNetEval (fun k z ↦ aX (⟪qDir k, z⟫_ℝ + bX k)) w (fun j ↦ y j 0)
          (fun t ↦ u.eval t) x := fun w y u x ↦ by
      simp only [linearBelNetEval_apply]
    by_cases hy : y₁ = y₂
    · subst hy
      have haY₀ : ∃ t₀ : ℝ, aY t₀ ≠ 0 := by
        rcases haY with ⟨t₀, t₁, ht⟩
        by_cases h0 : aY t₀ = 0
        · exact ⟨t₁, fun h1 ↦ ht (h0.trans h1.symm)⟩
        · exact ⟨t₀, h0⟩
      obtain ⟨θ, hq, hb, _, hev⟩ :=
        BelNetSpatialParams.exists_projVec_eq (N₁ := N₁) (by omega) haY₀ qDir bX w₁
      refine ⟨θ, hq, hb, fun u hu x ↦ ?_⟩
      have hint := linearBelNetEval_lagrangeQuadWeight_eq_integral hab p hp
        (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) y₁' hy₁' u hu x
      have heq := (hev aX y₁ (fun z ↦ u.eval (z 0)) x).trans ((hlin w₁ y₁ u x).trans hint)
      exact ⟨heq, heq⟩
    · obtain ⟨θ, hq, hb, _, _, hev₁, hev₂⟩ :=
        BelNetSpatialParams.exists_projVec_eq_pair hN₁ haY qDir bX y₁ y₂ hy w₁ w₂
      refine ⟨θ, hq, hb, fun u hu x ↦ ?_⟩
      have hint₁ := linearBelNetEval_lagrangeQuadWeight_eq_integral hab p hp
        (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) y₁' hy₁' u hu x
      have hint₂ := linearBelNetEval_lagrangeQuadWeight_eq_integral hab p hp
        (fun k w ↦ aX (⟪qDir k, w⟫_ℝ + bX k)) y₂' hy₂' u hu x
      exact ⟨(hev₁ aX (fun z ↦ u.eval (z 0)) x).trans ((hlin w₁ y₁ u x).trans hint₁),
        (hev₂ aX (fun z ↦ u.eval (z 0)) x).trans ((hlin w₂ y₂ u x).trans hint₂)⟩
  · intro d K N a b hab p hp K_y hKy hKy_inj aX aY haX haY qDir bX K_x hKx V hV_deg hV_bdd ε hε
    exact BelNetSpatialParams.uniform_lagrange_approx hab p hp hKy hKy_inj haX haY qDir bX
      hKx hV_deg hV_bdd hε

/-- Joint space-to-spacetime (`d₁ = 1`, `d = 2`) non-vacuity witness exercising all three pillars
of `belNetSpatial_mesh_free_properties` with `Real.tanh` activations. -/
theorem belNetSpatial_mesh_free_witness :
    let y₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1] ]
    let y₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![3 / 4] ]
    let K_y : Set (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
      (fun s : ℝ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![s] ]) '' Set.Icc (1 / 2 : ℝ) 1
    let K_x : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let V : Set ℝ[X] := (fun c : ℝ ↦ Polynomial.X + Polynomial.C c) '' Set.Icc (0 : ℝ) 1
    let p : Fin 1 → ℝ → ℝ := ![fun t ↦ t + 1]
    let qDir : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1] ]
    let u₀ : ℝ[X] := Polynomial.X + 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    Function.Injective y₁ ∧ Function.Injective y₂ ∧ y₁ ≠ y₂ ∧
      IsCompact K_y ∧ (∀ y ∈ K_y, Function.Injective y) ∧
      IsCompact K_x ∧ (∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ 1) ∧ u₀ ∈ V ∧
      (∃ θ : BelNetSpatialParams 1 2 1 2 2,
        (∀ (y : Fin 2 → EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1) → ℝ),
          ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ θ.eval Real.tanh Real.tanh id y u x) ∧
          ∀ x : EuclideanSpace ℝ (Fin 2),
            θ.eval Real.tanh Real.tanh id y u x = θ.matrixEval Real.tanh Real.tanh id y u x) ∧
        (∀ u ∈ Polynomial.degreeLE ℝ 1, ∀ x : EuclideanSpace ℝ (Fin 2),
          θ.eval Real.tanh Real.tanh id y₁ (fun z ↦ u.eval (z 0)) x =
            (∫ t in Set.Icc (0 : ℝ) 1,
              separableKernel p (fun k w ↦ Real.tanh (⟪qDir k, w⟫_ℝ)) x t * u.eval t) ∧
          θ.eval Real.tanh Real.tanh id y₂ (fun z ↦ u.eval (z 0)) x =
            (∫ t in Set.Icc (0 : ℝ) 1,
              separableKernel p (fun k w ↦ Real.tanh (⟪qDir k, w⟫_ℝ)) x t * u.eval t) ∧
          θ.eval Real.tanh Real.tanh id y₁ (fun z ↦ u.eval (z 0)) x =
            θ.eval Real.tanh Real.tanh id y₂ (fun z ↦ u.eval (z 0)) x) ∧
        θ.eval Real.tanh Real.tanh id y₁ (fun z ↦ u₀.eval (z 0)) x₀ = Real.tanh 1 * (7 / 3) ∧
        θ.eval Real.tanh Real.tanh id y₁ (fun z ↦ u₀.eval (z 0)) x₀ ≠ 0) ∧
      (∃ (N₁ : ℕ) (_ : 0 < N₁) (η : BelNetSpatialParams 1 2 1 2 N₁),
        (∀ (y : Fin 2 → EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin 1) → ℝ),
          ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ η.eval Real.tanh Real.tanh id y u x) ∧
          ∀ x : EuclideanSpace ℝ (Fin 2),
            η.eval Real.tanh Real.tanh id y u x = η.matrixEval Real.tanh Real.tanh id y u x) ∧
        ∀ y ∈ K_y, ∀ u ∈ V, ∀ x ∈ K_x,
          |η.eval Real.tanh Real.tanh id y (fun z ↦ u.eval (z 0)) x -
            ∫ t in Set.Icc (0 : ℝ) 1,
              separableKernel p (fun k w ↦ Real.tanh (⟪qDir k, w⟫_ℝ)) x t * u.eval t| <
            1 / 100) := by
  dsimp only
  let y₁ : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1] ]
  let y₂ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![1 / 4], WithLp.toLp 2 ![3 / 4] ]
  have hy₁ : Function.Injective y₁ := fun i j hij ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [y₁] at h0
  have hy₂ : Function.Injective y₂ := fun i j hij ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [y₂] at h0
  have hyne : y₁ ≠ y₂ := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) (congrFun h 0)
    norm_num [y₁, y₂] at h0
  let K_y : Set (Fin 2 → EuclideanSpace ℝ (Fin 1)) :=
    (fun s : ℝ ↦ ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![s] ]) '' Set.Icc (1 / 2 : ℝ) 1
  have hKy : IsCompact K_y := isCompact_Icc.image (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const
    · exact (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun l ↦ by fin_cases l; exact continuous_id))
  have hKy_inj : ∀ y ∈ K_y, Function.Injective y := by
    rintro _ ⟨s, ⟨hs, _⟩, rfl⟩ i j hij
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (simp at h0; linarith)
  let V : Set ℝ[X] := (fun c : ℝ ↦ Polynomial.X + Polynomial.C c) '' Set.Icc (0 : ℝ) 1
  have hV_deg : ∀ u ∈ V, u ∈ Polynomial.degreeLE ℝ 1 := by
    rintro _ ⟨c, _, rfl⟩; rw [Polynomial.mem_degreeLE]; compute_degree!
  have hV_bdd : ∃ M_u : ℝ, ∀ u ∈ V, ∀ i : ℕ, |u.coeff i| ≤ M_u := by
    refine ⟨1, ?_⟩
    rintro _ ⟨c, ⟨hc₀, hc₁⟩, rfl⟩ i
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    rcases i with _ | _ | i
    · simpa [abs_of_nonneg hc₀] using hc₁
    all_goals simp
  let u₀ : ℝ[X] := Polynomial.X + 1
  have hu₀_mem : u₀ ∈ V := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [u₀]⟩
  let p : Fin 1 → ℝ → ℝ := ![fun t ↦ t + 1]
  have hp_cont : ∀ k : Fin 1, ContinuousOn (p k) (Set.Icc (0 : ℝ) 1) := fun k ↦ by
    fin_cases k; exact continuousOn_id.add continuousOn_const
  let qDir : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 1] ]
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have htanh_smooth : ContDiff ℝ ⊤ Real.tanh := by
    rw [show Real.tanh = fun t ↦ Real.sinh t / Real.cosh t from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'
  obtain ⟨hP1, hP2, hP3⟩ := belNetSpatial_mesh_free_properties
  obtain ⟨θ, _, _, hθ_eq⟩ := hP2 (le_refl 2) (zero_le_one' ℝ) exists_tanh_ne Real.tanh qDir 0
    p (fun k ↦ (hp_cont k).integrableOn_Icc) y₁ y₂ hy₁ hy₂
  have hqx : ⟪qDir 0, x₀⟫_ℝ = 1 := by simp [qDir, x₀, PiLp.inner_apply, Fin.sum_univ_two]
  have hθ_int : θ.eval Real.tanh Real.tanh id y₁ (fun z ↦ u₀.eval (z 0)) x₀ =
      Real.tanh 1 * (7 / 3) := by
    have h1 := (hθ_eq u₀ (hV_deg u₀ hu₀_mem) x₀).1
    simp only [Pi.zero_apply, add_zero] at h1
    rw [h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    have hfun : (fun t : ℝ ↦ separableKernel p (fun k w ↦ Real.tanh (⟪qDir k, w⟫_ℝ)) x₀ t *
        u₀.eval t) = fun t : ℝ ↦ Real.tanh 1 * (t + 1) ^ 2 := by
      ext t
      simp only [separableKernel_apply, Fin.sum_univ_one, hqx, p, u₀, Matrix.cons_val_zero,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t ^ 2) 1, integral_pow]
    norm_num
  have hθ_ne : θ.eval Real.tanh Real.tanh id y₁ (fun z ↦ u₀.eval (z 0)) x₀ ≠ 0 := by
    rw [hθ_int, Real.tanh_eq_sinh_div_cosh]
    exact mul_ne_zero
      (div_ne_zero (Real.sinh_pos_iff.mpr zero_lt_one).ne' (Real.cosh_pos 1).ne') (by norm_num)
  obtain ⟨N₁, hN₁, η, _, _, hη_approx⟩ := hP3 (zero_le_one' ℝ) p hp_cont hKy hKy_inj
    htanh_smooth.continuous Real.isTauberWiener_tanh qDir 0 (isCompact_closedBall 0 1)
    hV_deg hV_bdd (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨hy₁, hy₂, hyne, hKy, hKy_inj, isCompact_closedBall 0 1, hV_deg, hu₀_mem, ?_, ?_⟩
  · refine ⟨θ, fun y u ↦ hP1 θ htanh_smooth Real.tanh id y u, fun u hu x ↦ ?_, hθ_int, hθ_ne⟩
    obtain ⟨h1, h2⟩ := hθ_eq u hu x
    simp only [Pi.zero_apply, add_zero] at h1 h2
    exact ⟨h1, h2, h1.trans h2.symm⟩
  · refine ⟨N₁, hN₁, η, fun y u ↦ hP1 η htanh_smooth Real.tanh id y u, fun y hy u hu x hx ↦ ?_⟩
    have hη := hη_approx y hy u hu x hx
    simp only [Pi.zero_apply, add_zero] at hη
    exact hη

end Papers.arxiv_2212_07336
