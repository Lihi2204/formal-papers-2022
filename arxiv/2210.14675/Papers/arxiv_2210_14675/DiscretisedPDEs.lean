module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hugo Melchers, Daan Crommelin, Barry Koren,
   Vlado Menkovski, Benjamin Sanderse, "Comparison of neural closure models for discretised
   PDEs", arXiv:2210.14675 (v1), https://arxiv.org/abs/2210.14675, DOI:
   https://doi.org/10.1016/j.camwa.2023.04.030. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2210_14675.Preliminaries
public import Papers.arxiv_2210_14675.ErrorBounds

/-!
# Spatial Discretisations of Burgers' and Kuramoto-Sivashinsky Equations

This module formalizes the finite-volume spatial discretisations, random smooth initial conditions,
amplitude normalization, spatial chunk-averaging downsampling, and Lyapunov spectrum approximations
for Burgers' equation and the Kuramoto-Sivashinsky (K-S) equation from Section 4 and Appendix A of
Melchers, Crommelin, Koren, Menkovski, and Sanderse, *Comparison of neural closure models for
discretised PDEs* (`arXiv:2210.14675v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_14675.fourierInitialState`,
  `Papers.arxiv_2210_14675.trigInitialState`,
  `Papers.arxiv_2210_14675.fourierInitialState_eq_trigInitialState`: random smooth initial
  condition expansion in complex Fourier modes ($1 \le k \le 10$) and its equivalence with the real
  sine/cosine trigonometric expansion.
* `Papers.arxiv_2210_14675.maxAbsGrid`,
  `Papers.arxiv_2210_14675.normalizeInitialState2`,
  `Papers.arxiv_2210_14675.maxAbsGrid_normalizeInitialState2`: discrete $L^\infty$ grid norm and
  amplitude normalization enforcing $\max_i |\mathbf{u}_i(0)| = 2$.
* `Papers.arxiv_2210_14675.downsampleAvg`,
  `Papers.arxiv_2210_14675.downsampleAvg_add`,
  `Papers.arxiv_2210_14675.downsampleAvg_smul`,
  `Papers.arxiv_2210_14675.downsampleAvg_const`: spatial downsampling operator averaging fine
  finite-volume states over contiguous blocks of $M$ cells.
* `Papers.arxiv_2210_14675.burgersCentralFlux`,
  `Papers.arxiv_2210_14675.burgersArtDiffCoeff`,
  `Papers.arxiv_2210_14675.burgersNumFlux`,
  `Papers.arxiv_2210_14675.stencilDiff2`,
  `Papers.arxiv_2210_14675.burgersRHS`: Jameson's finite-volume spatial discretisation of
  Burgers' equation with artificial diffusion on a periodic grid $\mathbb{Z}/N_x\mathbb{Z}$.
* `Papers.arxiv_2210_14675.sum_burgersRHS_eq_zero`,
  `Papers.arxiv_2210_14675.sum_burgersConservingClosure_eq_zero`,
  `Papers.arxiv_2210_14675.burgersRHS_periodicShift`,
  `Papers.arxiv_2210_14675.burgersRHS_const`,
  `Papers.arxiv_2210_14675.sum_mul_burgersCentralFlux_diff_eq_zero`,
  `Papers.arxiv_2210_14675.exists_downsampleAvg_burgersRHS_ne`: discrete momentum conservation,
  periodic translation equivariance, constant-state equilibrium, Jameson kinetic-energy conservation
  of the central quadratic flux, and non-commutation of spatial downsampling with the coarse
  Burgers operator.
* `Papers.arxiv_2210_14675.ksLyapunovEigenvalue`,
  `Papers.arxiv_2210_14675.ksLyapunovMax`,
  `Papers.arxiv_2210_14675.ksLyapunovEigenvalue_anti`: Edson et al. Lyapunov spectrum
  approximation for the Kuramoto-Sivashinsky equation and quantitative bounds at $L = 64$.
* `Papers.arxiv_2210_14675.stencilDiff4`,
  `Papers.arxiv_2210_14675.stencilDiff4_eq_stencilDiff2_comp`,
  `Papers.arxiv_2210_14675.ksRHSFluxForm`,
  `Papers.arxiv_2210_14675.ksRHS`,
  `Papers.arxiv_2210_14675.ksRHS_eq_ksRHSFluxForm`,
  `Papers.arxiv_2210_14675.sum_ksRHS_eq_zero`,
  `Papers.arxiv_2210_14675.sum_ksConservingClosure_eq_zero`,
  `Papers.arxiv_2210_14675.ksRHS_periodicShift`,
  `Papers.arxiv_2210_14675.ksRHS_const`,
  `Papers.arxiv_2210_14675.sum_mul_ksRHS`,
  `Papers.arxiv_2210_14675.not_lipschitz_burgersRHS`,
  `Papers.arxiv_2210_14675.not_lipschitz_ksRHS`: 5-wide fourth-derivative stencil, equivalence of
  the flux-difference and expanded forms of the discretised Kuramoto-Sivashinsky ODE, momentum
  conservation, translation equivariance, discrete kinetic-energy balance separating the
  destabilising anti-diffusion and stabilising hyper-diffusion terms, and non-existence of a global
  Lipschitz constant for both quadratic PDE operators.

## Source correspondence

* Appendix A (, `6-appendix.tex:3-17, 56-65`):
  Equation (13), amplitude normalization to
  $\max_i |\mathbf{u}_i(0)| = 2$, and spatial downsampling by chunk averaging.
* Appendix A.1 (, `6-appendix.tex:18-118`) and Section 4.1
  (`4-numerical-experiments.tex:10-43`): Equations (14)–(15c) and
  Figure 8.
* Appendix A.2 (, `6-appendix.tex:119-214`) and
  Section 4.2 (`4-numerical-experiments.tex:173-224`): Equations (16a)–(17) and the Edson et al.
  Lyapunov
  exponent and Lyapunov time approximations.
* Section 3.1 (`3-theory.tex:56-58`): failure of global Lipschitz continuity for quadratic PDE
  right-hand sides (`not_lipschitz_burgersRHS`, `not_lipschitz_ksRHS`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2210_14675

/-! ### Section 1: Random Smooth Initial States, Amplitude Normalization & Spatial Downsampling -/

/-- Random smooth initial state on a periodic grid of $N_x$ finite volumes generated from complex
Fourier coefficients $\hat{u}_k, \hat{u}_{-k}$ across wave numbers $1 \le k \le 10$:
$$\mathbf{u}_i(0) = \mathrm{Re}\left(\sum_{k=1}^{10} \hat{u}_k \exp(2\pi \mathrm{i} i k / N_x)
  + \sum_{k=1}^{10} \hat{u}_{-k} \exp(-2\pi \mathrm{i} i k / N_x)\right).$$
Here `k : Fin 10` indexes wave number $k_{\mathrm{phys}} = k + 1 \in \{1, \dots, 10\}$. -/
noncomputable def fourierInitialState (N_x : ℕ) (u_pos u_neg : Fin 10 → ℂ)
    (i : ZMod N_x) : ℝ :=
  (∑ k : Fin 10,
    (u_pos k * Complex.exp
        (2 * Real.pi * Complex.I * (i.val : ℂ) * ((k.val + 1 : ℕ) : ℂ) / (N_x : ℂ)) +
      u_neg k * Complex.exp
        (-2 * Real.pi * Complex.I * (i.val : ℂ) * ((k.val + 1 : ℕ) : ℂ) / (N_x : ℂ)))).re
theorem fourierInitialState_def (N_x : ℕ) (u_pos u_neg : Fin 10 → ℂ) (i : ZMod N_x) :
    fourierInitialState N_x u_pos u_neg i =
      (∑ k : Fin 10,
        (u_pos k * Complex.exp
            (2 * Real.pi * Complex.I * (i.val : ℂ) * ((k.val + 1 : ℕ) : ℂ) / (N_x : ℂ)) +
          u_neg k * Complex.exp
            (-2 * Real.pi * Complex.I * (i.val : ℂ) * ((k.val + 1 : ℕ) : ℂ) / (N_x : ℂ)))).re := by
  rfl

/-- Real trigonometric initial state expansion as a sum of cosine and sine waves with wave numbers
$1 \le k \le 10$ on a grid of $N_x$ finite volumes:
$$\mathbf{u}_i(0) = \sum_{k=1}^{10} \left(a_k \cos(2\pi i k / N_x)
  + b_k \sin(2\pi i k / N_x)\right).$$ -/
noncomputable def trigInitialState (N_x : ℕ) (a b : Fin 10 → ℝ) (i : ZMod N_x) : ℝ :=
  ∑ k : Fin 10,
    (a k * Real.cos (2 * Real.pi * (i.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (N_x : ℝ)) +
      b k * Real.sin (2 * Real.pi * (i.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (N_x : ℝ)))
theorem trigInitialState_def (N_x : ℕ) (a b : Fin 10 → ℝ) (i : ZMod N_x) :
    trigInitialState N_x a b i =
      ∑ k : Fin 10,
        (a k * Real.cos (2 * Real.pi * (i.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (N_x : ℝ)) +
          b k * Real.sin (2 * Real.pi * (i.val : ℝ) * ((k.val + 1 : ℕ) : ℝ) / (N_x : ℝ))) := by
  rfl

@[simp]
theorem fourierInitialState_zero (N_x : ℕ) : fourierInitialState N_x 0 0 = 0 := by
  ext i; simp [fourierInitialState]
@[simp]
theorem trigInitialState_zero (N_x : ℕ) : trigInitialState N_x 0 0 = 0 := by
  ext i; simp [trigInitialState]

theorem trigInitialState_add (N_x : ℕ) (a₁ a₂ b₁ b₂ : Fin 10 → ℝ) :
    trigInitialState N_x (a₁ + a₂) (b₁ + b₂) =
      trigInitialState N_x a₁ b₁ + trigInitialState N_x a₂ b₂ := by
  ext i; simp only [trigInitialState, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem trigInitialState_smul (N_x : ℕ) (c : ℝ) (a b : Fin 10 → ℝ) :
    trigInitialState N_x (c • a) (c • b) = c • trigInitialState N_x a b := by
  ext i; simp only [trigInitialState, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma complex_fourier_arg_eq (N_x i_val m : ℕ) :
    (2 * Real.pi * Complex.I * (i_val : ℂ) * (m : ℂ) / (N_x : ℂ)) =
      ((2 * Real.pi * (i_val : ℝ) * (m : ℝ) / (N_x : ℝ) : ℝ) : ℂ) * Complex.I := by
  push_cast; ring
private lemma complex_fourier_neg_arg_eq (N_x i_val m : ℕ) :
    (-2 * Real.pi * Complex.I * (i_val : ℂ) * (m : ℂ) / (N_x : ℂ)) =
      ((-(2 * Real.pi * (i_val : ℝ) * (m : ℝ) / (N_x : ℝ)) : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

/-- The complex Fourier initial condition `fourierInitialState` coincides with the real sine/cosine
expansion `trigInitialState` with cosine coefficients $a_k = \mathrm{Re}(\hat{u}_k + \hat{u}_{-k})$
and sine coefficients $b_k = -\mathrm{Im}(\hat{u}_k - \hat{u}_{-k})$. -/
theorem fourierInitialState_eq_trigInitialState (N_x : ℕ) (u_pos u_neg : Fin 10 → ℂ)
    (i : ZMod N_x) :
    fourierInitialState N_x u_pos u_neg i =
      trigInitialState N_x (fun k ↦ (u_pos k + u_neg k).re)
        (fun k ↦ -(u_pos k - u_neg k).im) i := by
  unfold fourierInitialState trigInitialState
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [complex_fourier_arg_eq N_x i.val (k.val + 1),
    complex_fourier_neg_arg_eq N_x i.val (k.val + 1)]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg]
  ring

/-- Discrete $L^\infty$ amplitude $\max_{i \in \mathbb{Z}/N_x\mathbb{Z}} |\mathbf{u}_i|$ of a grid
state on a nonempty periodic grid $\mathbb{Z}/N_x\mathbb{Z}$. -/
noncomputable def maxAbsGrid {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|)
theorem maxAbsGrid_def {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    maxAbsGrid u = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |u i|) := by rfl

/-- Every component of $\mathbf{u}$ is bounded in absolute value by `maxAbsGrid u`. -/
theorem le_maxAbsGrid {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    |u i| ≤ maxAbsGrid u :=
  Finset.le_sup' (fun j ↦ |u j|) (Finset.mem_univ i)
theorem maxAbsGrid_le_iff {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) (c : ℝ) :
    maxAbsGrid u ≤ c ↔ ∀ i : ZMod N_x, |u i| ≤ c := by
  unfold maxAbsGrid; simp

/-- The maximum grid amplitude `maxAbsGrid u` is attained at some grid index $i$. -/
theorem exists_abs_eq_maxAbsGrid {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∃ i : ZMod N_x, |u i| = maxAbsGrid u := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : ZMod N_x ↦ |u j|)
  exact ⟨i, hi.symm⟩

/-- The maximum grid amplitude `maxAbsGrid u` is always non-negative. -/
theorem maxAbsGrid_nonneg {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) : 0 ≤ maxAbsGrid u :=
  le_trans (abs_nonneg (u 0)) (le_maxAbsGrid u 0)
@[simp]
theorem maxAbsGrid_zero {N_x : ℕ} [NeZero N_x] : maxAbsGrid (0 : ZMod N_x → ℝ) = 0 := by
  refine le_antisymm ?_ (maxAbsGrid_nonneg 0); rw [maxAbsGrid_le_iff]; intro i; simp
theorem maxAbsGrid_eq_zero_iff {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    maxAbsGrid u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_nonpos_iff.mp (by simpa [h] using le_maxAbsGrid u i), ?_⟩
  rintro rfl; exact maxAbsGrid_zero

/-- If $\mathbf{u}$ has at least one nonzero entry, its maximum grid amplitude is strictly
positive. -/
theorem maxAbsGrid_pos_of_ne_zero {N_x : ℕ} [NeZero N_x] {u : ZMod N_x → ℝ}
    (hu : ∃ i : ZMod N_x, u i ≠ 0) : 0 < maxAbsGrid u := by
  rcases hu with ⟨i, hi⟩; exact lt_of_lt_of_le (abs_pos.mpr hi) (le_maxAbsGrid u i)

/-- Positive homogeneity of `maxAbsGrid` under scalar multiplication. -/
theorem maxAbsGrid_smul {N_x : ℕ} [NeZero N_x] (c : ℝ) (u : ZMod N_x → ℝ) :
    maxAbsGrid (fun i ↦ c * u i) = |c| * maxAbsGrid u := by
  apply le_antisymm
  · rw [maxAbsGrid_le_iff]; intro i; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (le_maxAbsGrid u i) (abs_nonneg c)
  · obtain ⟨i, hi⟩ := exists_abs_eq_maxAbsGrid u
    rw [← hi, ← abs_mul]; exact le_maxAbsGrid (fun j ↦ c * u j) i

/-- Periodic shifts preserve the maximum grid amplitude `maxAbsGrid`. -/
@[simp]
theorem maxAbsGrid_periodicShift {N_x : ℕ} [NeZero N_x] (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    maxAbsGrid (periodicShift s u) = maxAbsGrid u := by
  apply le_antisymm
  · rw [maxAbsGrid_le_iff]; intro i; rw [periodicShift_apply]; exact le_maxAbsGrid u (i + s)
  · rw [maxAbsGrid_le_iff]; intro i
    have h : u i = periodicShift s u (i - s) := by simp [periodicShift_apply]
    rw [h]; exact le_maxAbsGrid (periodicShift s u) (i - s)

/-- Initial condition normalization rescaling a grid state $\mathbf{u}$ so that
$\max_i |\mathbf{u}_i(0)| = 2$. -/
noncomputable def normalizeInitialState2 {N_x : ℕ} [NeZero N_x]
    (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ := (2 / maxAbsGrid u) * u i
theorem normalizeInitialState2_def {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    normalizeInitialState2 u = fun i ↦ (2 / maxAbsGrid u) * u i := by rfl
@[simp, grind =]
theorem normalizeInitialState2_apply {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    normalizeInitialState2 u i = (2 / maxAbsGrid u) * u i := by rfl

/-- For any nonzero initial state $\mathbf{u}$, the normalized initial state
`normalizeInitialState2 u` has maximum grid amplitude equal to $2$. -/
theorem maxAbsGrid_normalizeInitialState2 {N_x : ℕ} [NeZero N_x] {u : ZMod N_x → ℝ}
    (hu : ∃ i : ZMod N_x, u i ≠ 0) : maxAbsGrid (normalizeInitialState2 u) = 2 := by
  have hpos : 0 < maxAbsGrid u := maxAbsGrid_pos_of_ne_zero hu
  unfold normalizeInitialState2
  rw [maxAbsGrid_smul, abs_of_pos (div_pos two_pos hpos), div_mul_cancel₀ 2 hpos.ne']

/-- Every component of the normalized initial state is bounded in magnitude by $2$. -/
theorem abs_normalizeInitialState2_le_two {N_x : ℕ} [NeZero N_x]
    (u : ZMod N_x → ℝ) (i : ZMod N_x) : |normalizeInitialState2 u i| ≤ 2 := by
  by_cases hu : ∃ j : ZMod N_x, u j ≠ 0
  · rw [← maxAbsGrid_normalizeInitialState2 hu]; exact le_maxAbsGrid (normalizeInitialState2 u) i
  · push Not at hu; simp [normalizeInitialState2, hu i]

/-- For any nonzero initial state $\mathbf{u}$, there exists a grid cell $i$ at which
$|\mathrm{normalizeInitialState2}(\mathbf{u})_i| = 2$. -/
theorem exists_abs_normalizeInitialState2_eq_two {N_x : ℕ} [NeZero N_x] {u : ZMod N_x → ℝ}
    (hu : ∃ i : ZMod N_x, u i ≠ 0) : ∃ i : ZMod N_x, |normalizeInitialState2 u i| = 2 := by
  obtain ⟨i, hi⟩ := exists_abs_eq_maxAbsGrid (normalizeInitialState2 u)
  exact ⟨i, hi.trans (maxAbsGrid_normalizeInitialState2 hu)⟩

/-- Spatial downsampling operator averaging a fine-grid solution on $\mathbb{Z}/(M N_x)\mathbb{Z}$
over contiguous chunks of $M$ finite volumes to produce a coarse-grid state on
$\mathbb{Z}/N_x\mathbb{Z}$:
$$(\mathcal{D}_M \mathbf{u}_{\mathrm{fine}})_i
  = \frac{1}{M} \sum_{r=0}^{M-1} (\mathbf{u}_{\mathrm{fine}})_{M i + r}.$$ -/
noncomputable def downsampleAvg (N_x M : ℕ)
    (u_fine : ZMod (M * N_x) → ℝ) (i : ZMod N_x) : ℝ :=
  (1 / (M : ℝ)) * ∑ r : Fin M, u_fine ((M * i.val + r.val : ℕ) : ZMod (M * N_x))
theorem downsampleAvg_def (N_x M : ℕ) (u_fine : ZMod (M * N_x) → ℝ) :
    downsampleAvg N_x M u_fine =
      fun i ↦ (1 / (M : ℝ)) * ∑ r : Fin M, u_fine ((M * i.val + r.val : ℕ) : ZMod (M * N_x)) := by
  rfl
@[simp, grind =]
theorem downsampleAvg_apply (N_x M : ℕ) (u_fine : ZMod (M * N_x) → ℝ) (i : ZMod N_x) :
    downsampleAvg N_x M u_fine i =
      (1 / (M : ℝ)) * ∑ r : Fin M, u_fine ((M * i.val + r.val : ℕ) : ZMod (M * N_x)) := by
  rfl

/-- Spatial chunk-averaging downsampling is additive. -/
theorem downsampleAvg_add (N_x M : ℕ) (u v : ZMod (M * N_x) → ℝ) :
    downsampleAvg N_x M (u + v) = downsampleAvg N_x M u + downsampleAvg N_x M v := by
  ext i; simp only [downsampleAvg_apply, Pi.add_apply, Finset.sum_add_distrib, mul_add]
/-- Spatial chunk-averaging downsampling commutes with scalar multiplication. -/
theorem downsampleAvg_smul (N_x M : ℕ) (c : ℝ) (u : ZMod (M * N_x) → ℝ) :
    downsampleAvg N_x M (c • u) = c • downsampleAvg N_x M u := by
  ext i; simp only [downsampleAvg_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
/-- Spatial chunk-averaging downsampling distributes over subtraction. -/
theorem downsampleAvg_sub (N_x M : ℕ) (u v : ZMod (M * N_x) → ℝ) :
    downsampleAvg N_x M (u - v) = downsampleAvg N_x M u - downsampleAvg N_x M v := by
  ext i; simp only [downsampleAvg_apply, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]
@[simp]
theorem downsampleAvg_zero (N_x M : ℕ) :
    downsampleAvg N_x M (0 : ZMod (M * N_x) → ℝ) = 0 := by
  ext i; simp [downsampleAvg]

/-- Spatial chunk-averaging downsampling packaged as a linear map from the fine grid space
$\mathbb{R}^{\mathbb{Z}/(M N_x)\mathbb{Z}}$ to the coarse grid space
$\mathbb{R}^{\mathbb{Z}/N_x\mathbb{Z}}$. -/
noncomputable def downsampleAvgLinearMap (N_x M : ℕ) :
    (ZMod (M * N_x) → ℝ) →ₗ[ℝ] (ZMod N_x → ℝ) where
  toFun := downsampleAvg N_x M
  map_add' := downsampleAvg_add N_x M
  map_smul' := downsampleAvg_smul N_x M
@[simp]
theorem downsampleAvgLinearMap_apply (N_x M : ℕ) (u : ZMod (M * N_x) → ℝ) :
    downsampleAvgLinearMap N_x M u = downsampleAvg N_x M u := by rfl

/-- When the downsampling factor $M$ is positive, downsampling a spatially constant fine-grid
state with value $c$ yields the spatially constant coarse-grid state with value $c$. -/
@[simp]
theorem downsampleAvg_const (N_x : ℕ) {M : ℕ} (hM : 0 < M) (c : ℝ) :
    downsampleAvg N_x M (fun _ ↦ c) = fun _ ↦ c := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  ext i
  simp only [downsampleAvg_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hM_ne]

/-- Spatial chunk-averaging downsampling preserves point-wise non-negativity. -/
theorem downsampleAvg_nonneg (N_x M : ℕ) {u : ZMod (M * N_x) → ℝ}
    (hu : ∀ j : ZMod (M * N_x), 0 ≤ u j) (i : ZMod N_x) : 0 ≤ downsampleAvg N_x M u i := by
  unfold downsampleAvg; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ hu _)

/-- Spatial chunk-averaging downsampling does not increase the discrete $L^\infty$ amplitude
`maxAbsGrid`. -/
theorem abs_downsampleAvg_le_maxAbsGrid {N_x M : ℕ} [NeZero (M * N_x)] (hM : 0 < M)
    (u : ZMod (M * N_x) → ℝ) (i : ZMod N_x) : |downsampleAvg N_x M u i| ≤ maxAbsGrid u := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  unfold downsampleAvg; rw [abs_mul, abs_of_pos (one_div_pos.mpr hM_pos)]
  have hsum :
      |∑ r : Fin M, u ((M * i.val + r.val : ℕ) : ZMod (M * N_x))| ≤ (M : ℝ) * maxAbsGrid u := by
    calc
      |∑ r : Fin M, u ((M * i.val + r.val : ℕ) : ZMod (M * N_x))| ≤
          ∑ r : Fin M, |u ((M * i.val + r.val : ℕ) : ZMod (M * N_x))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin M, maxAbsGrid u := Finset.sum_le_sum fun r _ ↦ le_maxAbsGrid u _
      _ = (M : ℝ) * maxAbsGrid u := by simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (1 / (M : ℝ)) * |∑ r : Fin M, u ((M * i.val + r.val : ℕ) : ZMod (M * N_x))| ≤
        (1 / (M : ℝ)) * ((M : ℝ) * maxAbsGrid u) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = maxAbsGrid u := by field_simp [hM_pos.ne']

/-! ### Section 2: Burgers' Equation Spatial Discretisation (Appendix A.1) -/

/-- Jameson's second-order central quadratic convective flux at cell interface $i + 1/2$:
$$\mathbf{f}^{\mathrm{central}}_{i+1/2}
  = \frac{1}{6}\left(\mathbf{u}_i^2 + \mathbf{u}_i \mathbf{u}_{i+1} + \mathbf{u}_{i+1}^2\right).$$
-/
noncomputable def burgersCentralFlux {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  (1 / 6 : ℝ) * (u i ^ 2 + u i * u (i + 1) + u (i + 1) ^ 2)
theorem burgersCentralFlux_def {N_x : ℕ} (u : ZMod N_x → ℝ) :
    burgersCentralFlux u =
      fun i ↦ (1 / 6 : ℝ) * (u i ^ 2 + u i * u (i + 1) + u (i + 1) ^ 2) := by rfl
@[simp, grind =]
theorem burgersCentralFlux_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    burgersCentralFlux u i =
      (1 / 6 : ℝ) * (u i ^ 2 + u i * u (i + 1) + u (i + 1) ^ 2) := by rfl

/-- The central quadratic flux $\frac{1}{6}(\mathbf{u}_i^2 + \mathbf{u}_i \mathbf{u}_{i+1} +
\mathbf{u}_{i+1}^2)$ is everywhere non-negative. -/
theorem burgersCentralFlux_nonneg {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    0 ≤ burgersCentralFlux u i := by
  unfold burgersCentralFlux
  have hsq : u i ^ 2 + u i * u (i + 1) + u (i + 1) ^ 2 =
      (u i + u (i + 1) / 2) ^ 2 + (3 / 4 : ℝ) * u (i + 1) ^ 2 := by ring
  rw [hsq]; positivity

/-- On a spatially constant state $c$, the central quadratic flux evaluates to the exact physical
Burgers flux $\frac{1}{2} c^2$. -/
theorem burgersCentralFlux_const {N_x : ℕ} (c : ℝ) (i : ZMod N_x) :
    burgersCentralFlux (fun (_ : ZMod N_x) ↦ c) i = (1 / 2 : ℝ) * c ^ 2 := by
  unfold burgersCentralFlux; ring

/-- Jameson's artificial diffusion coefficient $\alpha_{i+1/2}$ at cell interface $i + 1/2$:
$$\alpha_{i+1/2} = \frac{1}{4}|\mathbf{u}_i + \mathbf{u}_{i+1}|
  - \frac{1}{12}(\mathbf{u}_{i+1} - \mathbf{u}_i).$$ -/
noncomputable def burgersArtDiffCoeff {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  (1 / 4 : ℝ) * |u i + u (i + 1)| - (1 / 12 : ℝ) * (u (i + 1) - u i)

theorem burgersArtDiffCoeff_def {N_x : ℕ} (u : ZMod N_x → ℝ) :
    burgersArtDiffCoeff u =
      fun i ↦ (1 / 4 : ℝ) * |u i + u (i + 1)| - (1 / 12 : ℝ) * (u (i + 1) - u i) := by rfl
@[simp, grind =]
theorem burgersArtDiffCoeff_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    burgersArtDiffCoeff u i =
      (1 / 4 : ℝ) * |u i + u (i + 1)| - (1 / 12 : ℝ) * (u (i + 1) - u i) := by rfl

/-- Jameson's numerical convective flux $\mathbf{f}_{i+1/2}$ combining the central quadratic flux
with the first-order artificial diffusion term:
$$\mathbf{f}_{i+1/2} = \frac{1}{6}\left(\mathbf{u}_i^2 + \mathbf{u}_i \mathbf{u}_{i+1}
  + \mathbf{u}_{i+1}^2\right) - \alpha_{i+1/2}\left(\mathbf{u}_{i+1} - \mathbf{u}_i\right).$$ -/
noncomputable def burgersNumFlux {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  burgersCentralFlux u i - burgersArtDiffCoeff u i * (u (i + 1) - u i)
theorem burgersNumFlux_def {N_x : ℕ} (u : ZMod N_x → ℝ) :
    burgersNumFlux u =
      fun i ↦ burgersCentralFlux u i - burgersArtDiffCoeff u i * (u (i + 1) - u i) := by rfl
@[simp, grind =]
theorem burgersNumFlux_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    burgersNumFlux u i =
      burgersCentralFlux u i - burgersArtDiffCoeff u i * (u (i + 1) - u i) := by rfl

/-- On a spatially constant state $c$, the numerical flux $\mathbf{f}_{i+1/2}$ evaluates to the
exact physical Burgers flux $\frac{1}{2} c^2$. -/
theorem burgersNumFlux_const {N_x : ℕ} (c : ℝ) (i : ZMod N_x) :
    burgersNumFlux (fun (_ : ZMod N_x) ↦ c) i = (1 / 2 : ℝ) * c ^ 2 := by
  simp only [burgersNumFlux_apply, burgersCentralFlux_const, sub_self, mul_zero, sub_zero]

/-- The 3-wide second-derivative finite-difference stencil on a periodic grid
$\mathbb{Z}/N_x\mathbb{Z}$:
$$(D_2 \mathbf{u})_i = \mathbf{u}_{i-1} - 2\mathbf{u}_i + \mathbf{u}_{i+1}.$$ -/
def stencilDiff2 {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  u (i - 1) - 2 * u i + u (i + 1)
theorem stencilDiff2_def {N_x : ℕ} (u : ZMod N_x → ℝ) :
    stencilDiff2 u = fun i ↦ u (i - 1) - 2 * u i + u (i + 1) := by rfl
@[simp, grind =]
theorem stencilDiff2_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    stencilDiff2 u i = u (i - 1) - 2 * u i + u (i + 1) := by rfl

/-- The 3-wide second-derivative stencil equals the backward difference of the forward difference
`fwdDiff u i - fwdDiff u (i - 1)`. -/
theorem stencilDiff2_eq_fwdDiff_sub {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    stencilDiff2 u i = fwdDiff u i - fwdDiff u (i - 1) := by
  simp only [stencilDiff2_apply, fwdDiff_apply, sub_add_cancel]; ring
theorem stencilDiff2_add {N_x : ℕ} (u v : ZMod N_x → ℝ) :
    stencilDiff2 (u + v) = stencilDiff2 u + stencilDiff2 v := by
  ext i; simp only [stencilDiff2_apply, Pi.add_apply]; ring
theorem stencilDiff2_smul {N_x : ℕ} (c : ℝ) (u : ZMod N_x → ℝ) :
    stencilDiff2 (c • u) = c • stencilDiff2 u := by
  ext i; simp only [stencilDiff2_apply, Pi.smul_apply, smul_eq_mul]; ring
@[simp]
theorem stencilDiff2_const {N_x : ℕ} (c : ℝ) :
    stencilDiff2 (fun (_ : ZMod N_x) ↦ c) = 0 := by
  ext i; simp only [stencilDiff2_apply, Pi.zero_apply]; ring
@[simp]
theorem stencilDiff2_zero {N_x : ℕ} : stencilDiff2 (0 : ZMod N_x → ℝ) = 0 :=
  stencilDiff2_const 0

private lemma sum_sub_prev_eq_zero {N_x : ℕ} [NeZero N_x] (g : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, (g i - g (i - 1)) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hshift : (∑ i : ZMod N_x, g (i - 1)) = ∑ i : ZMod N_x, g i :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N_x)) g
  linarith

/-- The components of the 3-wide second-derivative stencil sum to zero over a periodic grid. -/
theorem sum_stencilDiff2_eq_zero {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, stencilDiff2 u i = 0 := by
  simp_rw [stencilDiff2_eq_fwdDiff_sub]; exact sum_sub_prev_eq_zero (fwdDiff u)

/-- Discrete summation by parts for the 3-wide second-derivative stencil on a periodic grid:
$$\sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} \mathbf{u}_i (D_2 \mathbf{u})_i
  = -\sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} (\Delta_{\mathrm{fwd}} \mathbf{u})_i^2.$$ -/
theorem sum_mul_stencilDiff2_eq_neg_sum_fwdDiff_sq {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i * stencilDiff2 u i = -∑ i : ZMod N_x, fwdDiff u i ^ 2 := by
  let g : ZMod N_x → ℝ := fun i ↦ u (i + 1) * fwdDiff u i
  have hdecomp : ∀ i : ZMod N_x,
      u i * stencilDiff2 u i + fwdDiff u i ^ 2 = g i - g (i - 1) := by
    intro i; dsimp only [g]; simp only [stencilDiff2_apply, fwdDiff_apply, sub_add_cancel]; ring
  have hsum : ∑ i : ZMod N_x, (u i * stencilDiff2 u i + fwdDiff u i ^ 2) = 0 := by
    simp_rw [hdecomp]; exact sum_sub_prev_eq_zero g
  rw [Finset.sum_add_distrib] at hsum; linarith

/-- The discrete inner product $\sum_i \mathbf{u}_i (D_2 \mathbf{u})_i$ is always non-positive. -/
theorem sum_mul_stencilDiff2_nonpos {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i * stencilDiff2 u i ≤ 0 := by
  rw [sum_mul_stencilDiff2_eq_neg_sum_fwdDiff_sq]
  exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- Right-hand side $f(\mathbf{u})$ of Jameson's finite-volume spatial discretisation of Burgers'
equation on a periodic grid $\mathbb{Z}/N_x\mathbb{Z}$ with viscosity $\nu$ and cell width
$\Delta x$:
$$f(\mathbf{u})_i = \frac{\nu}{\Delta x^2}\left(\mathbf{u}_{i-1} - 2\mathbf{u}_i +
  \mathbf{u}_{i+1}\right) - \frac{1}{\Delta x}\left(\mathbf{f}_{i+1/2} -
  \mathbf{f}_{i-1/2}\right).$$ -/
noncomputable def burgersRHS {N_x : ℕ} (ν dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  (ν / dx ^ 2) * stencilDiff2 u i - (1 / dx) * (burgersNumFlux u i - burgersNumFlux u (i - 1))

theorem burgersRHS_def {N_x : ℕ} (ν dx : ℝ) (u : ZMod N_x → ℝ) :
    burgersRHS ν dx u =
      fun i ↦ (ν / dx ^ 2) * stencilDiff2 u i -
        (1 / dx) * (burgersNumFlux u i - burgersNumFlux u (i - 1)) := by rfl

@[simp, grind =]
theorem burgersRHS_apply {N_x : ℕ} (ν dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    burgersRHS ν dx u i =
      (ν / dx ^ 2) * stencilDiff2 u i -
        (1 / dx) * (burgersNumFlux u i - burgersNumFlux u (i - 1)) := by rfl

/-- Discrete momentum conservation for the semi-discrete Burgers operator: the sum of
`burgersRHS ν dx u i` over all finite volumes $i \in \mathbb{Z}/N_x\mathbb{Z}$ is identically
zero. -/
theorem sum_burgersRHS_eq_zero {N_x : ℕ} [NeZero N_x] (ν dx : ℝ) (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, burgersRHS ν dx u i = 0 := by
  simp_rw [burgersRHS_apply]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_stencilDiff2_eq_zero, sum_sub_prev_eq_zero (burgersNumFlux u)]
  ring

/-- Any neural closure model for Burgers' equation equipped with the terminal forward-difference
layer `conservingClosureRHS (burgersRHS ν dx) nn` conserves total discrete momentum for all
states $\mathbf{u}$ and network parameters $\vartheta$. -/
theorem sum_burgersConservingClosure_eq_zero {N_x : ℕ} [NeZero N_x] {Θ : Type*}
    (ν dx : ℝ) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : Θ) :
    ∑ i : ZMod N_x, conservingClosureRHS (burgersRHS ν dx) nn u ϑ i = 0 :=
  sum_conservingClosureRHS_eq_zero (burgersRHS ν dx) nn u ϑ (sum_burgersRHS_eq_zero ν dx u)

theorem burgersCentralFlux_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    burgersCentralFlux (periodicShift s u) = periodicShift s (burgersCentralFlux u) := by
  ext i; simp only [burgersCentralFlux_apply, periodicShift_apply]
  have h : i + 1 + s = i + s + 1 := by ring
  rw [h]

theorem burgersArtDiffCoeff_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    burgersArtDiffCoeff (periodicShift s u) = periodicShift s (burgersArtDiffCoeff u) := by
  ext i; simp only [burgersArtDiffCoeff_apply, periodicShift_apply]
  have h : i + 1 + s = i + s + 1 := by ring
  rw [h]

theorem burgersNumFlux_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    burgersNumFlux (periodicShift s u) = periodicShift s (burgersNumFlux u) := by
  ext i
  simp only [burgersNumFlux_apply, burgersCentralFlux_periodicShift,
    burgersArtDiffCoeff_periodicShift, periodicShift_apply]
  have h : i + 1 + s = i + s + 1 := by ring
  rw [h]

theorem stencilDiff2_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    stencilDiff2 (periodicShift s u) = periodicShift s (stencilDiff2 u) := by
  ext i; simp only [stencilDiff2_apply, periodicShift_apply]
  have h1 : i - 1 + s = i + s - 1 := by ring
  have h2 : i + 1 + s = i + s + 1 := by ring
  rw [h1, h2]

/-- Periodic translation equivariance of the semi-discrete Burgers operator: shifting the input
grid state by $s$ cells shifts the output time derivative by $s$ cells. -/
theorem burgersRHS_periodicShift {N_x : ℕ} (ν dx : ℝ) (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    burgersRHS ν dx (periodicShift s u) = periodicShift s (burgersRHS ν dx u) := by
  ext i
  simp only [burgersRHS_apply, stencilDiff2_periodicShift, burgersNumFlux_periodicShift,
    periodicShift_apply]
  have h : i - 1 + s = i + s - 1 := by ring
  rw [h]

/-- Every spatially constant state $\mathbf{u}_i \equiv c$ is a steady-state equilibrium of the
semi-discrete Burgers operator. -/
@[simp]
theorem burgersRHS_const {N_x : ℕ} (ν dx c : ℝ) :
    burgersRHS ν dx (fun (_ : ZMod N_x) ↦ c) = 0 := by
  ext i
  simp only [burgersRHS_apply, stencilDiff2_const, Pi.zero_apply, burgersNumFlux_const, sub_self,
    mul_zero]

@[simp]
theorem burgersRHS_zero {N_x : ℕ} (ν dx : ℝ) : burgersRHS ν dx (0 : ZMod N_x → ℝ) = 0 :=
  burgersRHS_const ν dx 0

/-- Jameson's discrete kinetic-energy conservation identity for the central quadratic convective
flux on a periodic grid:
$$\sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} \mathbf{u}_i
  \left(\mathbf{f}^{\mathrm{central}}_{i+1/2} - \mathbf{f}^{\mathrm{central}}_{i-1/2}\right)
  = 0.$$ -/
theorem sum_mul_burgersCentralFlux_diff_eq_zero {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i * (burgersCentralFlux u i - burgersCentralFlux u (i - 1)) = 0 := by
  let g : ZMod N_x → ℝ := fun i ↦ (1 / 6 : ℝ) * (u i ^ 2 * u (i + 1) + u i * u (i + 1) ^ 2)
  have htele : ∀ i : ZMod N_x,
      u i * (burgersCentralFlux u i - burgersCentralFlux u (i - 1)) = g i - g (i - 1) := by
    intro i; dsimp only [g]; simp only [burgersCentralFlux_apply, sub_add_cancel]; ring
  simp_rw [htele]; exact sum_sub_prev_eq_zero g

/-- Discrete kinetic-energy dissipation rate of the central-flux Burgers operator (with
$\alpha = 0$): the quadratic convective term contributes zero net energy change, leaving only the
viscous dissipation $-\frac{\nu}{\Delta x^2} \sum_i (\Delta_{\mathrm{fwd}} \mathbf{u})_i^2$. -/
theorem sum_mul_burgersCentral_dissipation {N_x : ℕ} [NeZero N_x] (ν dx : ℝ) (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i *
        ((ν / dx ^ 2) * stencilDiff2 u i -
          (1 / dx) * (burgersCentralFlux u i - burgersCentralFlux u (i - 1))) =
      -(ν / dx ^ 2) * ∑ i : ZMod N_x, fwdDiff u i ^ 2 := by
  have hsplit : ∀ i : ZMod N_x,
      u i * ((ν / dx ^ 2) * stencilDiff2 u i -
          (1 / dx) * (burgersCentralFlux u i - burgersCentralFlux u (i - 1))) =
        (ν / dx ^ 2) * (u i * stencilDiff2 u i) -
          (1 / dx) * (u i * (burgersCentralFlux u i - burgersCentralFlux u (i - 1))) :=
    fun _ ↦ by ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_mul_stencilDiff2_eq_neg_sum_fwdDiff_sq, sum_mul_burgersCentralFlux_diff_eq_zero]
  ring

/-- Fine-grid test state $\mathbf{u}_{\mathrm{fine}} = (2, 0, 1, 1)$ on $\mathbb{Z}/4\mathbb{Z}$
used to witness the non-commutation of spatial chunk-averaging downsampling with the coarse
Burgers operator. -/
private def burgersNonCommuteWitness (j : ZMod 4) : ℝ :=
  if j = 0 then 2 else if j = 1 then 0 else 1

@[simp] private lemma burgersNonCommuteWitness_zero : burgersNonCommuteWitness 0 = 2 := rfl
@[simp] private lemma burgersNonCommuteWitness_one : burgersNonCommuteWitness 1 = 0 := rfl
@[simp] private lemma burgersNonCommuteWitness_two : burgersNonCommuteWitness 2 = 1 := rfl
@[simp] private lemma burgersNonCommuteWitness_three : burgersNonCommuteWitness 3 = 1 := rfl

private lemma downsampleAvg_burgersNonCommuteWitness :
    downsampleAvg 2 2 burgersNonCommuteWitness = fun _ ↦ 1 := by
  ext i; rw [downsampleAvg_apply, Fin.sum_univ_two]; fin_cases i
  · change (1 / (2 : ℝ)) *
      (burgersNonCommuteWitness (0 : ZMod 4) + burgersNonCommuteWitness (1 : ZMod 4)) = 1; simp
  · change (1 / (2 : ℝ)) *
      (burgersNonCommuteWitness (2 : ZMod 4) + burgersNonCommuteWitness (3 : ZMod 4)) = 1
    simp; norm_num

private lemma downsampleAvg_burgersRHS_witness_zero (ν dx : ℝ) :
    downsampleAvg 2 2 (burgersRHS ν (dx / 2) burgersNonCommuteWitness) 0 = 1 / (2 * dx) := by
  rw [downsampleAvg_apply, Fin.sum_univ_two]
  change (1 / (2 : ℝ)) *
      (burgersRHS ν (dx / 2) burgersNonCommuteWitness 0 +
        burgersRHS ν (dx / 2) burgersNonCommuteWitness 1) = 1 / (2 * dx)
  have h0m1 : ((0 : ZMod 4) - 1) = (3 : ZMod 4) := rfl
  have h1m1 : ((1 : ZMod 4) - 1) = (0 : ZMod 4) := rfl
  have h0p1 : ((0 : ZMod 4) + 1) = (1 : ZMod 4) := rfl
  have h1p1 : ((1 : ZMod 4) + 1) = (2 : ZMod 4) := rfl
  have h3p1 : ((3 : ZMod 4) + 1) = (0 : ZMod 4) := rfl
  have hdiff :
      stencilDiff2 burgersNonCommuteWitness 0 + stencilDiff2 burgersNonCommuteWitness 1 = 0 := by
    simp only [stencilDiff2_apply, h0m1, h0p1, h1m1, h1p1, burgersNonCommuteWitness_zero,
      burgersNonCommuteWitness_one, burgersNonCommuteWitness_two, burgersNonCommuteWitness_three]
    norm_num
  have hflux1 : burgersNumFlux burgersNonCommuteWitness 1 = 0 := by
    simp only [burgersNumFlux_apply, burgersCentralFlux_apply, burgersArtDiffCoeff_apply, h1p1,
      burgersNonCommuteWitness_one, burgersNonCommuteWitness_two]; norm_num
  have hflux3 : burgersNumFlux burgersNonCommuteWitness 3 = 1 / 2 := by
    simp only [burgersNumFlux_apply, burgersCentralFlux_apply, burgersArtDiffCoeff_apply, h3p1,
      burgersNonCommuteWitness_three, burgersNonCommuteWitness_zero]; norm_num
  have hsum :
      burgersRHS ν (dx / 2) burgersNonCommuteWitness 0 +
        burgersRHS ν (dx / 2) burgersNonCommuteWitness 1 =
      (ν / (dx / 2) ^ 2) *
          (stencilDiff2 burgersNonCommuteWitness 0 + stencilDiff2 burgersNonCommuteWitness 1) -
        (1 / (dx / 2)) *
          (burgersNumFlux burgersNonCommuteWitness 1 -
            burgersNumFlux burgersNonCommuteWitness 3) := by
    simp only [burgersRHS_apply, h0m1, h1m1]; ring
  rw [hsum, hdiff, hflux1, hflux3]; ring

/-- Non-commutation of spatial chunk-averaging downsampling and the Burgers spatial discretisation
operator: for any viscosity $\nu \in \mathbb{R}$ and spatial step $\Delta x > 0$, there exists a
fine-grid state $\mathbf{u}_{\mathrm{fine}} \in \mathbb{R}^{\mathbb{Z}/4\mathbb{Z}}$ such that
downsampling the fine-grid Burgers time derivative does not equal evaluating the coarse-grid
Burgers operator on the downsampled state:
$$\mathcal{D}_2\left(f_{\mathrm{fine}}(\mathbf{u}_{\mathrm{fine}})\right)
  \neq f_{\mathrm{coarse}}\left(\mathcal{D}_2 \mathbf{u}_{\mathrm{fine}}\right).$$
This formalizes the closure discrepancy illustrated in Appendix A.1, motivating the addition of the
neural closure term $\mathrm{NN}(\mathbf{u}; \vartheta)$. -/
theorem exists_downsampleAvg_burgersRHS_ne (ν dx : ℝ) (hdx : 0 < dx) :
    ∃ u_fine : ZMod 4 → ℝ,
      downsampleAvg 2 2 (burgersRHS ν (dx / 2) u_fine) ≠
        burgersRHS ν dx (downsampleAvg 2 2 u_fine) := by
  refine ⟨burgersNonCommuteWitness, fun h_eq ↦ ?_⟩
  have h_at_zero := congr_fun h_eq 0
  rw [downsampleAvg_burgersRHS_witness_zero, downsampleAvg_burgersNonCommuteWitness,
    burgersRHS_const, Pi.zero_apply] at h_at_zero
  have hpos : (0 : ℝ) < 1 / (2 * dx) := by positivity
  linarith

/-! ### Section 3: Kuramoto-Sivashinsky Spatial Discretisation & Lyapunov Spectrum (Appendix A.2) -/

/-- Edson et al. empirical approximation for the $i$-th Lyapunov eigenvalue of the periodic
Kuramoto-Sivashinsky equation on a domain of length $L$:
$$\lambda_i(L) = 0.093 - \frac{0.94}{L}(i - 0.39).$$ -/
noncomputable def ksLyapunovEigenvalue (L : ℝ) (i : ℕ) : ℝ :=
  (93 / 1000 : ℝ) - (94 / 100 : ℝ) / L * ((i : ℝ) - (39 / 100 : ℝ))

theorem ksLyapunovEigenvalue_def (L : ℝ) (i : ℕ) :
    ksLyapunovEigenvalue L i =
      (93 / 1000 : ℝ) - (94 / 100 : ℝ) / L * ((i : ℝ) - (39 / 100 : ℝ)) := by rfl

/-- Edson et al. approximation for the maximal Lyapunov exponent $\lambda_{\max}(L)$ of the
periodic Kuramoto-Sivashinsky equation on a domain of length $L$:
$$\lambda_{\max}(L) = 0.093 - \frac{0.57}{L}.$$ -/
noncomputable def ksLyapunovMax (L : ℝ) : ℝ :=
  (93 / 1000 : ℝ) - (57 / 100 : ℝ) / L

theorem ksLyapunovMax_def (L : ℝ) :
    ksLyapunovMax L = (93 / 1000 : ℝ) - (57 / 100 : ℝ) / L := by rfl

/-- For positive domain length $L > 0$, the approximated Lyapunov spectrum $\lambda_i(L)$ is
strictly decreasing in the mode index $i$. -/
theorem ksLyapunovEigenvalue_strictAnti {L : ℝ} (hL : 0 < L) :
    StrictAnti (ksLyapunovEigenvalue L) := by
  intro i j hij; unfold ksLyapunovEigenvalue
  have hij_real : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  have hcoeff : 0 < (94 / 100 : ℝ) / L := by positivity
  linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hij_real (39 / 100 : ℝ)) hcoeff]

/-- For positive domain length $L > 0$, the approximated Lyapunov spectrum $\lambda_i(L)$ is
monotonically non-increasing (`Antitone`) in the mode index $i$. -/
theorem ksLyapunovEigenvalue_anti {L : ℝ} (hL : 0 < L) : Antitone (ksLyapunovEigenvalue L) :=
  (ksLyapunovEigenvalue_strictAnti hL).antitone

/-- The leading mode ($i = 1$) of `ksLyapunovEigenvalue L` satisfies
$\lambda_1(L) = 0.093 - \frac{0.5734}{L}$, matching `ksLyapunovMax L` to within
$\frac{0.0034}{L}$. -/
theorem ksLyapunovEigenvalue_one_sub_ksLyapunovMax (L : ℝ) :
    ksLyapunovEigenvalue L 1 - ksLyapunovMax L = -(34 / 10000 : ℝ) / L := by
  unfold ksLyapunovEigenvalue ksLyapunovMax; push_cast; ring

/-- The maximal Lyapunov exponent approximation $\lambda_{\max}(L) = 0.093 - 0.57 / L$ is strictly
increasing with respect to the domain length $L > 0$. -/
theorem ksLyapunovMax_strictMonoOn : StrictMonoOn ksLyapunovMax (Set.Ioi 0) := by
  intro L₁ hL₁ L₂ _ hlt; unfold ksLyapunovMax
  have hL₁_pos : 0 < L₁ := hL₁
  linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 57 / 100) hL₁_pos hlt]

/-- For the Kuramoto-Sivashinsky domain length $L = 64$, the maximal Lyapunov exponent
$\lambda_{\max}(64) = \frac{2691}{32000} = 0.08409375$ is strictly positive. -/
theorem ksLyapunovMax_64_pos : 0 < ksLyapunovMax 64 := by
  unfold ksLyapunovMax; norm_num

/-- At $L = 64$, the maximal Lyapunov exponent $\lambda_{\max}(64)$ agrees with the reported value
$0.084$ to within $10^{-4} < 10^{-3}$. -/
theorem abs_ksLyapunovMax_64_sub_approx :
    |ksLyapunovMax 64 - (84 / 1000 : ℝ)| < 1 / 1000 := by
  unfold ksLyapunovMax; norm_num

/-- At $L = 64$, the corresponding Lyapunov time $t_{\mathrm{lyap}} = \lambda_{\max}(64)^{-1} =
\frac{32000}{2691} \approx 11.8915$ agrees with the reported value $t_{\mathrm{lyap}} \approx 12$
to within $\frac{1}{5}$. -/
theorem abs_lyapunovTime_ksLyapunovMax_64_sub_twelve :
    |lyapunovTime (ksLyapunovMax 64) - 12| < 1 / 5 := by
  rw [lyapunovTime_def, ksLyapunovMax_def]; norm_num

/-- The 5-wide fourth-derivative finite-difference stencil on a periodic grid
$\mathbb{Z}/N_x\mathbb{Z}$:
$$(D_4 \mathbf{u})_i = \mathbf{u}_{i-2} - 4\mathbf{u}_{i-1} + 6\mathbf{u}_i
  - 4\mathbf{u}_{i+1} + \mathbf{u}_{i+2}.$$ -/
def stencilDiff4 {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2)

theorem stencilDiff4_def {N_x : ℕ} (u : ZMod N_x → ℝ) :
    stencilDiff4 u =
      fun i ↦ u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2) := by rfl

@[simp, grind =]
theorem stencilDiff4_apply {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    stencilDiff4 u i =
      u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2) := by rfl

/-- The 5-wide fourth-derivative stencil is the exact two-fold composition of the 3-wide
second-derivative stencil: $D_4 \mathbf{u} = D_2(D_2 \mathbf{u})$. -/
theorem stencilDiff4_eq_stencilDiff2_comp {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    stencilDiff4 u i = stencilDiff2 (stencilDiff2 u) i := by
  simp only [stencilDiff4_apply, stencilDiff2_apply]
  have h1 : i - 1 - 1 = i - 2 := by ring
  have h2 : i - 1 + 1 = i := by ring
  have h3 : i + 1 - 1 = i := by ring
  have h4 : i + 1 + 1 = i + 2 := by ring
  rw [h1, h2, h3, h4]; ring

theorem stencilDiff4_add {N_x : ℕ} (u v : ZMod N_x → ℝ) :
    stencilDiff4 (u + v) = stencilDiff4 u + stencilDiff4 v := by
  ext i; simp only [stencilDiff4_apply, Pi.add_apply]; ring

theorem stencilDiff4_smul {N_x : ℕ} (c : ℝ) (u : ZMod N_x → ℝ) :
    stencilDiff4 (c • u) = c • stencilDiff4 u := by
  ext i; simp only [stencilDiff4_apply, Pi.smul_apply, smul_eq_mul]; ring

@[simp]
theorem stencilDiff4_const {N_x : ℕ} (c : ℝ) :
    stencilDiff4 (fun (_ : ZMod N_x) ↦ c) = 0 := by
  ext i; simp only [stencilDiff4_apply, Pi.zero_apply]; ring

@[simp]
theorem stencilDiff4_zero {N_x : ℕ} : stencilDiff4 (0 : ZMod N_x → ℝ) = 0 :=
  stencilDiff4_const 0

/-- The components of the 5-wide fourth-derivative stencil sum to zero over a periodic grid. -/
theorem sum_stencilDiff4_eq_zero {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, stencilDiff4 u i = 0 := by
  simp_rw [stencilDiff4_eq_stencilDiff2_comp]; exact sum_stencilDiff2_eq_zero (stencilDiff2 u)

theorem stencilDiff4_periodicShift {N_x : ℕ} (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    stencilDiff4 (periodicShift s u) = periodicShift s (stencilDiff4 u) := by
  ext i
  rw [stencilDiff4_eq_stencilDiff2_comp, stencilDiff2_periodicShift,
    stencilDiff2_periodicShift, periodicShift_apply, ← stencilDiff4_eq_stencilDiff2_comp,
    periodicShift_apply]

private lemma sum_mul_stencilDiff2_symm {N_x : ℕ} [NeZero N_x] (u v : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i * stencilDiff2 v i = ∑ i : ZMod N_x, stencilDiff2 u i * v i := by
  let g : ZMod N_x → ℝ := fun i ↦ u i * v (i + 1) - u (i + 1) * v i
  have hdecomp : ∀ i : ZMod N_x,
      u i * stencilDiff2 v i - stencilDiff2 u i * v i = g i - g (i - 1) := by
    intro i; dsimp only [g]; simp only [stencilDiff2_apply, sub_add_cancel]; ring
  have hsum : ∑ i : ZMod N_x, (u i * stencilDiff2 v i - stencilDiff2 u i * v i) = 0 := by
    simp_rw [hdecomp]; exact sum_sub_prev_eq_zero g
  rw [Finset.sum_sub_distrib] at hsum; linarith

/-- Discrete summation by parts for the 5-wide fourth-derivative stencil on a periodic grid:
$$\sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} \mathbf{u}_i (D_4 \mathbf{u})_i
  = \sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} (D_2 \mathbf{u})_i^2.$$ -/
theorem sum_mul_stencilDiff4_eq_sum_stencilDiff2_sq {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i * stencilDiff4 u i = ∑ i : ZMod N_x, stencilDiff2 u i ^ 2 := by
  simp_rw [stencilDiff4_eq_stencilDiff2_comp]
  rw [sum_mul_stencilDiff2_symm u (stencilDiff2 u)]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The discrete inner product $\sum_i \mathbf{u}_i (D_4 \mathbf{u})_i$ is always non-negative. -/
theorem sum_mul_stencilDiff4_nonneg {N_x : ℕ} [NeZero N_x] (u : ZMod N_x → ℝ) :
    0 ≤ ∑ i : ZMod N_x, u i * stencilDiff4 u i := by
  rw [sum_mul_stencilDiff4_eq_sum_stencilDiff2_sq]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- Flux-difference form of the semi-discrete Kuramoto-Sivashinsky operator on a periodic grid
$\mathbb{Z}/N_x\mathbb{Z}$ with spatial step $\Delta x$, combining the central quadratic flux
difference (`burgersCentralFlux`), the 3-wide anti-diffusion stencil (`stencilDiff2`), and the
5-wide hyper-diffusion stencil (`stencilDiff4`). -/
noncomputable def ksRHSFluxForm {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  -(1 / dx) * (burgersCentralFlux u i - burgersCentralFlux u (i - 1)) -
    (1 / dx ^ 2) * stencilDiff2 u i - (1 / dx ^ 4) * stencilDiff4 u i

theorem ksRHSFluxForm_def {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) :
    ksRHSFluxForm dx u =
      fun i ↦ -(1 / dx) * (burgersCentralFlux u i - burgersCentralFlux u (i - 1)) -
        (1 / dx ^ 2) * stencilDiff2 u i - (1 / dx ^ 4) * stencilDiff4 u i := by rfl

@[simp, grind =]
theorem ksRHSFluxForm_apply {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    ksRHSFluxForm dx u i =
      -(1 / dx) * (burgersCentralFlux u i - burgersCentralFlux u (i - 1)) -
        (1 / dx ^ 2) * stencilDiff2 u i - (1 / dx ^ 4) * stencilDiff4 u i := by rfl

/-- Expanded right-hand side $f(\mathbf{u})$ of the semi-discrete Kuramoto-Sivashinsky ODE on a
periodic grid $\mathbb{Z}/N_x\mathbb{Z}$ with cell width $\Delta x$:
$$\begin{aligned}
  f(\mathbf{u})_i &= -\frac{1}{6\Delta x}\left(\mathbf{u}_{i+1}^2 - \mathbf{u}_{i-1}^2
    + \mathbf{u}_i(\mathbf{u}_{i+1} - \mathbf{u}_{i-1})\right) \\
  &\quad - \frac{1}{\Delta x^2}\left(\mathbf{u}_{i-1} - 2\mathbf{u}_i + \mathbf{u}_{i+1}\right)
    - \frac{1}{\Delta x^4}\left(\mathbf{u}_{i-2} - 4\mathbf{u}_{i-1} + 6\mathbf{u}_i
    - 4\mathbf{u}_{i+1} + \mathbf{u}_{i+2}\right).
\end{aligned}$$ -/
noncomputable def ksRHS {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) : ℝ :=
  -(1 / (6 * dx)) * (u (i + 1) ^ 2 - u (i - 1) ^ 2 + u i * (u (i + 1) - u (i - 1))) -
    (1 / dx ^ 2) * (u (i - 1) - 2 * u i + u (i + 1)) -
    (1 / dx ^ 4) * (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2))

theorem ksRHS_def {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) :
    ksRHS dx u =
      fun i ↦ -(1 / (6 * dx)) * (u (i + 1) ^ 2 - u (i - 1) ^ 2 + u i * (u (i + 1) - u (i - 1))) -
        (1 / dx ^ 2) * (u (i - 1) - 2 * u i + u (i + 1)) -
        (1 / dx ^ 4) * (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2)) := by rfl

@[simp, grind =]
theorem ksRHS_apply {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    ksRHS dx u i =
      -(1 / (6 * dx)) * (u (i + 1) ^ 2 - u (i - 1) ^ 2 + u i * (u (i + 1) - u (i - 1))) -
        (1 / dx ^ 2) * (u (i - 1) - 2 * u i + u (i + 1)) -
        (1 / dx ^ 4) * (u (i - 2) - 4 * u (i - 1) + 6 * u i - 4 * u (i + 1) + u (i + 2)) := by rfl

/-- The difference of Jameson's central quadratic flux across cell $i$ simplifies to
$\frac{1}{6}(\mathbf{u}_{i+1}^2 - \mathbf{u}_{i-1}^2 + \mathbf{u}_i(\mathbf{u}_{i+1} -
\mathbf{u}_{i-1}))$, with the $\mathbf{u}_i^2$ terms canceling identically. -/
theorem burgersCentralFlux_sub_prev {N_x : ℕ} (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    burgersCentralFlux u i - burgersCentralFlux u (i - 1) =
      (1 / 6 : ℝ) * (u (i + 1) ^ 2 - u (i - 1) ^ 2 + u i * (u (i + 1) - u (i - 1))) := by
  simp only [burgersCentralFlux_apply, sub_add_cancel]; ring

/-- The expanded Kuramoto-Sivashinsky discretisation `ksRHS` is algebraically identical to the
flux-difference form `ksRHSFluxForm`. -/
theorem ksRHS_eq_ksRHSFluxForm {N_x : ℕ} (dx : ℝ) (u : ZMod N_x → ℝ) (i : ZMod N_x) :
    ksRHS dx u i = ksRHSFluxForm dx u i := by
  simp only [ksRHS_apply, ksRHSFluxForm_apply, burgersCentralFlux_sub_prev, stencilDiff2_apply,
    stencilDiff4_apply]
  ring

/-- Discrete momentum conservation for the semi-discrete Kuramoto-Sivashinsky operator: the sum of
`ksRHS dx u i` over all finite volumes $i \in \mathbb{Z}/N_x\mathbb{Z}$ is identically zero. -/
theorem sum_ksRHS_eq_zero {N_x : ℕ} [NeZero N_x] (dx : ℝ) (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, ksRHS dx u i = 0 := by
  simp_rw [ksRHS_eq_ksRHSFluxForm, ksRHSFluxForm_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_sub_prev_eq_zero (burgersCentralFlux u), sum_stencilDiff2_eq_zero,
    sum_stencilDiff4_eq_zero]
  ring

/-- Any neural closure model for the Kuramoto-Sivashinsky equation equipped with the terminal
forward-difference layer `conservingClosureRHS (ksRHS dx) nn` conserves total discrete momentum for
all states $\mathbf{u}$ and network parameters $\vartheta$. -/
theorem sum_ksConservingClosure_eq_zero {N_x : ℕ} [NeZero N_x] {Θ : Type*}
    (dx : ℝ) (nn : (ZMod N_x → ℝ) → Θ → (ZMod N_x → ℝ)) (u : ZMod N_x → ℝ) (ϑ : Θ) :
    ∑ i : ZMod N_x, conservingClosureRHS (ksRHS dx) nn u ϑ i = 0 :=
  sum_conservingClosureRHS_eq_zero (ksRHS dx) nn u ϑ (sum_ksRHS_eq_zero dx u)

/-- Periodic translation equivariance of the semi-discrete Kuramoto-Sivashinsky operator: shifting
the input grid state by $s$ cells shifts the output time derivative by $s$ cells. -/
theorem ksRHS_periodicShift {N_x : ℕ} (dx : ℝ) (s : ZMod N_x) (u : ZMod N_x → ℝ) :
    ksRHS dx (periodicShift s u) = periodicShift s (ksRHS dx u) := by
  ext i
  simp only [ksRHS_eq_ksRHSFluxForm, ksRHSFluxForm_apply, burgersCentralFlux_periodicShift,
    stencilDiff2_periodicShift, stencilDiff4_periodicShift, periodicShift_apply]
  have h : i - 1 + s = i + s - 1 := by ring
  rw [h]

/-- Every spatially constant state $\mathbf{u}_i \equiv c$ is a steady-state equilibrium of the
semi-discrete Kuramoto-Sivashinsky operator. -/
@[simp]
theorem ksRHS_const {N_x : ℕ} (dx c : ℝ) : ksRHS dx (fun (_ : ZMod N_x) ↦ c) = 0 := by
  ext i; simp only [ksRHS_apply, Pi.zero_apply]; ring

@[simp]
theorem ksRHS_zero {N_x : ℕ} (dx : ℝ) : ksRHS dx (0 : ZMod N_x → ℝ) = 0 :=
  ksRHS_const dx 0

/-- Discrete kinetic-energy balance for the semi-discrete Kuramoto-Sivashinsky operator on a
periodic grid:
$$\sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} \mathbf{u}_i f_{\mathrm{KS}}(\mathbf{u})_i
  = \frac{1}{\Delta x^2} \sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} (\Delta_{\mathrm{fwd}}\mathbf{u})_i^2
    - \frac{1}{\Delta x^4} \sum_{i \in \mathbb{Z}/N_x\mathbb{Z}} (D_2 \mathbf{u})_i^2.$$
The nonlinear convective flux conserves kinetic energy identically, the destabilising
anti-diffusion term $-\partial^2 u/\partial x^2$ injects energy at rate
$+\frac{1}{\Delta x^2}\sum_i (\Delta_{\mathrm{fwd}}\mathbf{u})_i^2 \ge 0$, and the stabilising
hyper-diffusion term $-\partial^4 u/\partial x^4$ dissipates energy at rate
$-\frac{1}{\Delta x^4}\sum_i (D_2 \mathbf{u})_i^2 \le 0$. -/
theorem sum_mul_ksRHS {N_x : ℕ} [NeZero N_x] (dx : ℝ) (u : ZMod N_x → ℝ) :
    ∑ i : ZMod N_x, u i * ksRHS dx u i =
      (1 / dx ^ 2) * (∑ i : ZMod N_x, fwdDiff u i ^ 2) -
        (1 / dx ^ 4) * (∑ i : ZMod N_x, stencilDiff2 u i ^ 2) := by
  have hsplit : ∀ i : ZMod N_x,
      u i * ksRHS dx u i =
        -(1 / dx) * (u i * (burgersCentralFlux u i - burgersCentralFlux u (i - 1))) -
          (1 / dx ^ 2) * (u i * stencilDiff2 u i) -
          (1 / dx ^ 4) * (u i * stencilDiff4 u i) := by
    intro i; rw [ksRHS_eq_ksRHSFluxForm, ksRHSFluxForm_apply]; ring
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, sum_mul_burgersCentralFlux_diff_eq_zero,
    sum_mul_stencilDiff2_eq_neg_sum_fwdDiff_sq, sum_mul_stencilDiff4_eq_sum_stencilDiff2_sq]
  ring

/-! ### Section 4: Failure of Global Lipschitz Continuity for Quadratic PDE Operators -/

private lemma zmod_one_ne_zero {N_x : ℕ} (hN : 3 ≤ N_x) : (1 : ZMod N_x) ≠ 0 := by
  have : NeZero N_x := ⟨by omega⟩
  intro h
  have hv := congr_arg ZMod.val h
  have h1 : (1 : ZMod N_x).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  rw [h1, ZMod.val_zero] at hv
  omega

private lemma zmod_two_ne_zero {N_x : ℕ} (hN : 3 ≤ N_x) : (2 : ZMod N_x) ≠ 0 := by
  have : NeZero N_x := ⟨by omega⟩
  intro h
  have hv := congr_arg ZMod.val h
  have h2 : (2 : ZMod N_x).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast_of_lt (by omega)]
  rw [h2, ZMod.val_zero] at hv
  omega

private lemma maxAbsGrid_single_eq {N_x : ℕ} [NeZero N_x] {R : ℝ} (hR : 0 ≤ R) :
    maxAbsGrid (fun i : ZMod N_x ↦ if i = 0 then R else 0) = R := by
  apply le_antisymm
  · rw [maxAbsGrid_le_iff]; intro i
    split_ifs <;> simp [abs_of_nonneg hR, hR]
  · simpa [abs_of_nonneg hR] using le_maxAbsGrid (fun i : ZMod N_x ↦ if i = 0 then R else 0) 0

/-- Failure of global Lipschitz continuity for Jameson's finite-volume Burgers operator
(`3-theory.tex:56-58`): on any periodic grid with $N_x \ge 3$ and $\Delta x \neq 0$, the quadratic
convective flux prevents `burgersRHS ν dx` from admitting any global Lipschitz constant with
respect to `maxAbsGrid`. -/
theorem not_lipschitz_burgersRHS {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x) (ν dx : ℝ) (hdx : dx ≠ 0) :
    ¬ ∃ C : ℝ, ∀ u v : ZMod N_x → ℝ,
      maxAbsGrid (burgersRHS ν dx u - burgersRHS ν dx v) ≤ C * maxAbsGrid (u - v) := by
  rintro ⟨C, hC⟩
  have h10 : (1 : ZMod N_x) ≠ 0 := zmod_one_ne_zero hN
  have h20 : (2 : ZMod N_x) ≠ 0 := zmod_two_ne_zero hN
  have hdx_pos : 0 < |dx| := abs_pos.mpr hdx
  let R : ℝ := max 1 (2 * |dx| * (|C| + |ν / dx ^ 2| + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u : ZMod N_x → ℝ := fun i ↦ if i = 0 then R else 0
  have hbound := hC u 0
  rw [burgersRHS_zero, sub_zero, sub_zero, maxAbsGrid_single_eq hR_pos.le] at hbound
  have hval : burgersRHS ν dx u 1 = (ν / dx ^ 2) * R + R ^ 2 / (2 * dx) := by
    have h1m1 : (1 : ZMod N_x) - 1 = 0 := by ring
    have h1p1 : (1 : ZMod N_x) + 1 = 2 := by ring
    have h0p1 : (0 : ZMod N_x) + 1 = 1 := by ring
    simp only [burgersRHS_apply, stencilDiff2_apply, burgersNumFlux_apply,
      burgersCentralFlux_apply, burgersArtDiffCoeff_apply, h1m1, h1p1, h0p1, u, ite_true, h10,
      h20, ite_false, add_zero, abs_of_pos hR_pos]
    ring
  have hle_at_1 : |burgersRHS ν dx u 1| ≤ C * R := le_trans (le_maxAbsGrid _ 1) hbound
  rw [hval] at hle_at_1
  have htri : |R ^ 2 / (2 * dx)| - |(ν / dx ^ 2) * R| ≤ |(ν / dx ^ 2) * R + R ^ 2 / (2 * dx)| := by
    have := abs_sub_abs_le_abs_sub (R ^ 2 / (2 * dx)) (-((ν / dx ^ 2) * R))
    simpa [sub_neg_eq_add, add_comm] using this
  have hquad : |R ^ 2 / (2 * dx)| = R ^ 2 / (2 * |dx|) := by
    rw [abs_div, abs_pow, abs_of_pos hR_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlin : |(ν / dx ^ 2) * R| = |ν / dx ^ 2| * R := by rw [abs_mul, abs_of_pos hR_pos]
  rw [hquad, hlin] at htri
  have hC_le : C * R ≤ |C| * R := mul_le_mul_of_nonneg_right (le_abs_self C) hR_pos.le
  have hkey : R ^ 2 / (2 * |dx|) ≤ (|C| + |ν / dx ^ 2|) * R := by linarith
  have hR_le : R ≤ 2 * |dx| * (|C| + |ν / dx ^ 2|) := by
    have hmul : R ^ 2 ≤ (2 * |dx|) * ((|C| + |ν / dx ^ 2|) * R) := by
      have h2dx : 0 < 2 * |dx| := by positivity
      exact (div_le_iff₀ h2dx).mp hkey |> fun h ↦ by linarith
    nlinarith
  have hR_ge : 2 * |dx| * (|C| + |ν / dx ^ 2| + 1) ≤ R := le_max_right _ _
  linarith

/-- Failure of global Lipschitz continuity for the semi-discrete Kuramoto-Sivashinsky operator
(`3-theory.tex:56-58`): on any periodic grid with $N_x \ge 3$ and $\Delta x \neq 0$, the quadratic
convective term prevents `ksRHS dx` from admitting any global Lipschitz constant with respect to
`maxAbsGrid`. -/
theorem not_lipschitz_ksRHS {N_x : ℕ} [NeZero N_x] (hN : 3 ≤ N_x) (dx : ℝ) (hdx : dx ≠ 0) :
    ¬ ∃ C : ℝ, ∀ u v : ZMod N_x → ℝ,
      maxAbsGrid (ksRHS dx u - ksRHS dx v) ≤ C * maxAbsGrid (u - v) := by
  rintro ⟨C, hC⟩
  have h10 : (1 : ZMod N_x) ≠ 0 := zmod_one_ne_zero hN
  have h20 : (2 : ZMod N_x) ≠ 0 := zmod_two_ne_zero hN
  have hm10 : (-1 : ZMod N_x) ≠ 0 := by
    intro h; exact h10 (neg_eq_zero.mp h)
  have hdx_pos : 0 < |dx| := abs_pos.mpr hdx
  let Llin : ℝ := 1 / dx ^ 2 + 5 / dx ^ 4
  let R : ℝ := max 1 (6 * |dx| * (|C| + Llin + 1))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u : ZMod N_x → ℝ := fun i ↦ if i = 0 then R else 0
  have hbound := hC u 0
  rw [ksRHS_zero, sub_zero, sub_zero, maxAbsGrid_single_eq hR_pos.le] at hbound
  let B : ℝ := -(1 / dx ^ 2) * R - (1 / dx ^ 4) * (-4 * R + u 3)
  have hval : ksRHS dx u 1 = R ^ 2 / (6 * dx) + B := by
    have h1m1 : (1 : ZMod N_x) - 1 = 0 := by ring
    have h1p1 : (1 : ZMod N_x) + 1 = 2 := by ring
    have h1m2 : (1 : ZMod N_x) - 2 = -1 := by ring
    have h1p2 : (1 : ZMod N_x) + 2 = 3 := by ring
    simp only [ksRHS_apply, h1m1, h1p1, h1m2, h1p2, B]
    have hu0 : u 0 = R := by simp [u]
    have hu1 : u 1 = 0 := by simp [u, h10]
    have hu2 : u 2 = 0 := by simp [u, h20]
    have hum1 : u (-1) = 0 := by simp [u, hm10]
    rw [hu0, hu1, hu2, hum1]
    ring
  have hle_at_1 : |ksRHS dx u 1| ≤ C * R := le_trans (le_maxAbsGrid _ 1) hbound
  rw [hval] at hle_at_1
  have hu3_abs : |u 3| ≤ R := by
    dsimp only [u]; split_ifs <;> simp [abs_of_pos hR_pos, hR_pos.le]
  have hlin_bound : |B| ≤ Llin * R := by
    have hdx2 : 0 ≤ 1 / dx ^ 2 := by positivity
    have hdx4 : 0 ≤ 1 / dx ^ 4 := by positivity
    dsimp only [B]
    calc |-(1 / dx ^ 2) * R - (1 / dx ^ 4) * (-4 * R + u 3)|
      _ ≤ |-(1 / dx ^ 2) * R| + |(1 / dx ^ 4) * (-4 * R + u 3)| := abs_sub _ _
      _ = (1 / dx ^ 2) * R + (1 / dx ^ 4) * |-4 * R + u 3| := by
          rw [abs_mul, abs_neg, abs_of_nonneg hdx2, abs_of_pos hR_pos,
            abs_mul, abs_of_nonneg hdx4]
      _ ≤ (1 / dx ^ 2) * R + (1 / dx ^ 4) * (|-4 * R| + |u 3|) := by
          gcongr; exact abs_add_le _ _
      _ ≤ (1 / dx ^ 2) * R + (1 / dx ^ 4) * (4 * R + R) := by
          gcongr
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hR_pos]
      _ = Llin * R := by dsimp only [Llin]; ring
  have htri : |R ^ 2 / (6 * dx)| - |B| ≤ |R ^ 2 / (6 * dx) + B| := by
    have := abs_sub_abs_le_abs_sub (R ^ 2 / (6 * dx)) (-B)
    simpa [sub_neg_eq_add] using this
  have hquad : |R ^ 2 / (6 * dx)| = R ^ 2 / (6 * |dx|) := by
    rw [abs_div, abs_pow, abs_of_pos hR_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  rw [hquad] at htri
  have hC_le : C * R ≤ |C| * R := mul_le_mul_of_nonneg_right (le_abs_self C) hR_pos.le
  have hkey : R ^ 2 / (6 * |dx|) ≤ (|C| + Llin) * R := by linarith
  have hR_le : R ≤ 6 * |dx| * (|C| + Llin) := by
    have h6dx : 0 < 6 * |dx| := by positivity
    have hmul : R ^ 2 ≤ (6 * |dx|) * ((|C| + Llin) * R) :=
      (div_le_iff₀ h6dx).mp hkey |> fun h ↦ by linarith
    nlinarith
  have hR_ge : 6 * |dx| * (|C| + Llin + 1) ≤ R := le_max_right _ _
  linarith

end Papers.arxiv_2210_14675
