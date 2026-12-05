module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darshan Gadginmath, Vishaal Krishnan,
   Fabio Pasqualetti, "Data-Driven Feedback Linearization using the Koopman Generator",
   arXiv:2210.05046 (v1), https://arxiv.org/abs/2210.05046. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_05046.Defs

/-!
# Iterative KGFL Alternating Gradient Descent and Stationarity

This module formalizes the Gauss–Seidel alternating gradient-descent algorithm (Algorithm 1, KGFL),
explicit partial Fréchet derivatives, fixed-point stationarity, and convex partial optimality over
`(G, J)` for `arXiv:2210.05046v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.05046».kgflResidual`, `Papers.«arxiv-2210.05046».kgflGradK`,
  `Papers.«arxiv-2210.05046».kgflGradG`, `Papers.«arxiv-2210.05046».kgflGradJ`: samplewise
  Brunovsky residual and partial gradients of `fullStateDerivCost` with respect to `K`, `G`, and
  `J`.
* `Papers.«arxiv-2210.05046».hasFDerivAt_fullStateDerivCost_K`,
  `Papers.«arxiv-2210.05046».fderiv_fullStateDerivCost_K_apply`,
  `Papers.«arxiv-2210.05046».hasFDerivAt_fullStateDerivCost_G`,
  `Papers.«arxiv-2210.05046».fderiv_fullStateDerivCost_G_apply`,
  `Papers.«arxiv-2210.05046».hasFDerivAt_fullStateDerivCost_J`,
  `Papers.«arxiv-2210.05046».fderiv_fullStateDerivCost_J_apply`: partial Fréchet derivatives of
  `fullStateDerivCost` and their directional evaluations.
* `Papers.«arxiv-2210.05046».kgflStep`, `Papers.«arxiv-2210.05046».kgflIter`,
  `Papers.«arxiv-2210.05046».kgfl_fixedPoint_iff_grad_eq_zero`,
  `Papers.«arxiv-2210.05046».kgflGradGJ_eq_zero_iff_minimizes`: Gauss–Seidel alternating gradient
  step, multi-step iterates, fixed-point stationarity equivalence, and exact global partial
  minimization over `(G, J)`.

## Source correspondence

* `main_2.tex` (`arXiv:2210.05046v1`):
  - Subsection III-B.1 (`\label{algo:datadriven}`, lines 961–985): `kgflResidual`, `kgflGradK`,
    `kgflGradG`, `kgflGradJ`, `hasFDerivAt_fullStateDerivCost_K`,
    `fderiv_fullStateDerivCost_K_apply`, `hasFDerivAt_fullStateDerivCost_G`,
    `fderiv_fullStateDerivCost_G_apply`, `hasFDerivAt_fullStateDerivCost_J`,
    `fderiv_fullStateDerivCost_J_apply`, `kgflStep`, `kgflIter`,
    `kgfl_fixedPoint_iff_grad_eq_zero`, `kgflGradGJ_eq_zero_iff_minimizes`.

-/

public section

namespace Papers.arxiv_2210_05046

open Matrix

section KGFLAlgorithm

variable {r M k N : ℕ}

/-- Samplewise residual vector `(dD_t K) - A (D_t K) - b (Gᵀ θ_t + Jᵀ γ_t u_t)` in `Fin r → ℝ`
for `fullStateDerivCost`. -/
def kgflResidual (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) (t : Fin N) : Fin r → ℝ :=
  fun i ↦ (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
    brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t)

theorem kgflResidual_def (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ)
    (t : Fin N) :
    kgflResidual D dD Θ Γ u K G J t =
      fun i ↦ (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
        brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t) := by rfl

@[simp, grind =]
theorem kgflResidual_apply (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ)
    (t : Fin N) (i : Fin r) :
    kgflResidual D dD Θ Γ u K G J t i =
      (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
        brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t) := by rfl

/-- Partial gradient `∇_K C(K, G, J)` of `fullStateDerivCost D dD Θ Γ u` with respect to `K`. -/
def kgflGradK (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) : Fin M → ℝ :=
  (2 : ℝ) • ∑ t : Fin N, (dD t - brunovskyA r * D t)ᵀ *ᵥ kgflResidual D dD Θ Γ u K G J t

theorem kgflGradK_def (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    kgflGradK D dD Θ Γ u K G J =
      (2 : ℝ) • ∑ t : Fin N, (dD t - brunovskyA r * D t)ᵀ *ᵥ kgflResidual D dD Θ Γ u K G J t := by
  rfl

@[simp, grind =]
theorem kgflGradK_apply (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ)
    (m : Fin M) :
    kgflGradK D dD Θ Γ u K G J m =
      2 * ∑ t : Fin N, ((dD t - brunovskyA r * D t)ᵀ *ᵥ kgflResidual D dD Θ Γ u K G J t) m := by
  simp [kgflGradK, Finset.sum_apply]

/-- Partial gradient `∇_G C(K, G, J)` of `fullStateDerivCost D dD Θ Γ u` with respect to `G`. -/
def kgflGradG (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) : Fin k → ℝ :=
  -(2 : ℝ) • ∑ t : Fin N,
    (brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t) • fun j ↦ Θ j t

theorem kgflGradG_def (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    kgflGradG D dD Θ Γ u K G J =
      -(2 : ℝ) • ∑ t : Fin N,
        (brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t) • fun j ↦ Θ j t := by rfl

@[simp, grind =]
theorem kgflGradG_apply (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ)
    (j : Fin k) :
    kgflGradG D dD Θ Γ u K G J j =
      -(2 * ∑ t : Fin N, (brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t) * Θ j t) := by
  simp [kgflGradG, Finset.sum_apply]

/-- Partial gradient `∇_J C(K, G, J)` of `fullStateDerivCost D dD Θ Γ u` with respect to `J`. -/
def kgflGradJ (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) : Fin k → ℝ :=
  -(2 : ℝ) • ∑ t : Fin N,
    ((brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t) * u t) • fun j ↦ Γ j t

theorem kgflGradJ_def (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    kgflGradJ D dD Θ Γ u K G J =
      -(2 : ℝ) • ∑ t : Fin N,
        ((brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t) * u t) • fun j ↦ Γ j t := by rfl

@[simp, grind =]
theorem kgflGradJ_apply (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ)
    (j : Fin k) :
    kgflGradJ D dD Θ Γ u K G J j =
      -(2 * ∑ t : Fin N,
        ((brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t) * u t) * Γ j t) := by
  simp [kgflGradJ, Finset.sum_apply]

private lemma hasFDerivAt_sq_of_hasFDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {q : F → ℝ} {dq : F →L[ℝ] ℝ} {x : F} (hq : HasFDerivAt q dq x) :
    HasFDerivAt (fun y ↦ (q y) ^ 2) ((2 * q x) • dq) x := by
  convert hq.mul hq using 1
  · ext y; simp [sq]
  · ext δ; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma fullStateDerivCost_eq_sum_kgflResidual_sq
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    fullStateDerivCost D dD Θ Γ u K G J =
      ∑ t : Fin N, ∑ i : Fin r, (kgflResidual D dD Θ Γ u K G J t i) ^ 2 := by
  rw [fullStateDerivCost_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [kgflResidual_apply]

private lemma clm_sum_proj_apply {n : ℕ} (w y : Fin n → ℝ) :
    (∑ m : Fin n, w m • (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) y =
      ∑ m : Fin n, w m * y m := by
  simp

private lemma hasFDerivAt_sum_sq_affine {n : ℕ}
    (c : Fin N → Fin r → ℝ) (a : Fin N → Fin r → Fin n → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ t : Fin N, ∑ i : Fin r, (c t i + y ⬝ᵥ a t i) ^ 2)
      (∑ m : Fin n,
        (2 * ∑ t : Fin N, ∑ i : Fin r, (c t i + x ⬝ᵥ a t i) * a t i m) •
          (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
  have hterm : ∀ (t : Fin N) (i : Fin r),
      HasFDerivAt (fun y : Fin n → ℝ ↦ (c t i + y ⬝ᵥ a t i) ^ 2)
        ((2 * (c t i + x ⬝ᵥ a t i)) •
          ∑ m : Fin n, a t i m • (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    intro t i
    have hlin : (fun y : Fin n → ℝ ↦ y ⬝ᵥ a t i) =
        fun y ↦ (∑ m : Fin n, a t i m • (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) y := by
      ext y
      rw [clm_sum_proj_apply, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hd0 : HasFDerivAt (fun y : Fin n → ℝ ↦ y ⬝ᵥ a t i)
        (∑ m : Fin n, a t i m • (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
      rw [hlin]
      exact ContinuousLinearMap.hasFDerivAt _
    exact hasFDerivAt_sq_of_hasFDerivAt (hd0.const_add (c t i))
  have hsum : HasFDerivAt
      (fun y : Fin n → ℝ ↦ ∑ t : Fin N, ∑ i : Fin r, (c t i + y ⬝ᵥ a t i) ^ 2)
      (∑ t : Fin N, ∑ i : Fin r,
        (2 * (c t i + x ⬝ᵥ a t i)) •
          ∑ m : Fin n, a t i m • (ContinuousLinearMap.proj m : (Fin n → ℝ) →L[ℝ] ℝ)) x := by
    simpa only [Finset.sum_fn] using
      (HasFDerivAt.sum (u := Finset.univ) fun t _ ↦ by
        simpa only [Finset.sum_fn] using
          HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm t i)
  convert hsum using 1
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Fréchet derivative of `fullStateDerivCost D dD Θ Γ u` with respect to `K`: along any
perturbation `δ : Fin M → ℝ`, the derivative evaluates to `kgflGradK D dD Θ Γ u K G J ⬝ᵥ δ`. -/
theorem hasFDerivAt_fullStateDerivCost_K
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    HasFDerivAt (fun K' ↦ fullStateDerivCost D dD Θ Γ u K' G J)
      (∑ m : Fin M,
        kgflGradK D dD Θ Γ u K G J m • (ContinuousLinearMap.proj m : (Fin M → ℝ) →L[ℝ] ℝ)) K := by
  let c : Fin N → Fin r → ℝ := fun t i ↦
    -(brunovskyBVec r i * (G ⬝ᵥ (fun j ↦ Θ j t) + (J ⬝ᵥ fun j ↦ Γ j t) * u t))
  let a : Fin N → Fin r → Fin M → ℝ := fun t i m ↦ (dD t - brunovskyA r * D t) i m
  have hres : ∀ (K' : Fin M → ℝ) (t : Fin N) (i : Fin r),
      kgflResidual D dD Θ Γ u K' G J t i = c t i + K' ⬝ᵥ a t i := by
    intro K' t i
    rw [kgflResidual_apply]
    have hmul : (brunovskyA r *ᵥ (D t *ᵥ K')) i = ((brunovskyA r * D t) *ᵥ K') i := by
      rw [Matrix.mulVec_mulVec]
    have hsub : (dD t *ᵥ K') i - ((brunovskyA r * D t) *ᵥ K') i = K' ⬝ᵥ a t i := by
      simp only [a, mulVec, dotProduct, Matrix.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, hsub]; dsimp [c]; ring
  have hfun : (fun K' ↦ fullStateDerivCost D dD Θ Γ u K' G J) =
      fun K' ↦ ∑ t : Fin N, ∑ i : Fin r, (c t i + K' ⬝ᵥ a t i) ^ 2 := by
    ext K'; rw [fullStateDerivCost_eq_sum_kgflResidual_sq]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hres]
  rw [hfun]
  convert hasFDerivAt_sum_sq_affine c a K using 1
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp_rw [← hres K]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, kgflGradK_apply, mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun m _ ↦ congrArg (· * δ m) <| congrArg (2 * ·) <|
    Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Directional evaluation of `fderiv` of `fullStateDerivCost` in `K`. -/
theorem fderiv_fullStateDerivCost_K_apply
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) (δ : Fin M → ℝ) :
    fderiv ℝ (fun K' ↦ fullStateDerivCost D dD Θ Γ u K' G J) K δ =
      kgflGradK D dD Θ Γ u K G J ⬝ᵥ δ := by
  rw [(hasFDerivAt_fullStateDerivCost_K D dD Θ Γ u K G J).fderiv, clm_sum_proj_apply, dotProduct]

/-- Fréchet derivative of `fullStateDerivCost D dD Θ Γ u` with respect to `G`: along any
perturbation `δ : Fin k → ℝ`, the derivative evaluates to `kgflGradG D dD Θ Γ u K G J ⬝ᵥ δ`. -/
theorem hasFDerivAt_fullStateDerivCost_G
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    HasFDerivAt (fun G' ↦ fullStateDerivCost D dD Θ Γ u K G' J)
      (∑ j : Fin k,
        kgflGradG D dD Θ Γ u K G J j • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) G := by
  let c : Fin N → Fin r → ℝ := fun t i ↦
    (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
      brunovskyBVec r i * ((J ⬝ᵥ fun j ↦ Γ j t) * u t)
  let a : Fin N → Fin r → Fin k → ℝ := fun t i j ↦ -brunovskyBVec r i * Θ j t
  have hres : ∀ (G' : Fin k → ℝ) (t : Fin N) (i : Fin r),
      kgflResidual D dD Θ Γ u K G' J t i = c t i + G' ⬝ᵥ a t i := by
    intro G' t i
    rw [kgflResidual_apply]
    dsimp only [c, a]
    simp only [dotProduct, mul_add, Finset.mul_sum]
    have hneg : -(∑ x : Fin k, brunovskyBVec r i * (G' x * Θ x t)) =
        ∑ x : Fin k, G' x * (-brunovskyBVec r i * Θ x t) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hfun : (fun G' ↦ fullStateDerivCost D dD Θ Γ u K G' J) =
      fun G' ↦ ∑ t : Fin N, ∑ i : Fin r, (c t i + G' ⬝ᵥ a t i) ^ 2 := by
    ext G'; rw [fullStateDerivCost_eq_sum_kgflResidual_sq]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hres]
  rw [hfun]
  convert hasFDerivAt_sum_sq_affine c a G using 1
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp_rw [← hres G]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, kgflGradG_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * δ j) ?_
  simp only [a, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Directional evaluation of `fderiv` of `fullStateDerivCost` in `G`. -/
theorem fderiv_fullStateDerivCost_G_apply
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) (δ : Fin k → ℝ) :
    fderiv ℝ (fun G' ↦ fullStateDerivCost D dD Θ Γ u K G' J) G δ =
      kgflGradG D dD Θ Γ u K G J ⬝ᵥ δ := by
  rw [(hasFDerivAt_fullStateDerivCost_G D dD Θ Γ u K G J).fderiv, clm_sum_proj_apply, dotProduct]

/-- Fréchet derivative of `fullStateDerivCost D dD Θ Γ u` with respect to `J`: along any
perturbation `δ : Fin k → ℝ`, the derivative evaluates to `kgflGradJ D dD Θ Γ u K G J ⬝ᵥ δ`. -/
theorem hasFDerivAt_fullStateDerivCost_J
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    HasFDerivAt (fun J' ↦ fullStateDerivCost D dD Θ Γ u K G J')
      (∑ j : Fin k,
        kgflGradJ D dD Θ Γ u K G J j • (ContinuousLinearMap.proj j : (Fin k → ℝ) →L[ℝ] ℝ)) J := by
  let c : Fin N → Fin r → ℝ := fun t i ↦
    (dD t *ᵥ K) i - (brunovskyA r *ᵥ (D t *ᵥ K)) i -
      brunovskyBVec r i * (G ⬝ᵥ fun j ↦ Θ j t)
  let a : Fin N → Fin r → Fin k → ℝ := fun t i j ↦ -(brunovskyBVec r i * u t) * Γ j t
  have hres : ∀ (J' : Fin k → ℝ) (t : Fin N) (i : Fin r),
      kgflResidual D dD Θ Γ u K G J' t i = c t i + J' ⬝ᵥ a t i := by
    intro J' t i
    rw [kgflResidual_apply]
    dsimp only [c, a]
    simp only [dotProduct, mul_add, Finset.mul_sum, Finset.sum_mul]
    have hneg : -(∑ x : Fin k, brunovskyBVec r i * (J' x * Γ x t * u t)) =
        ∑ x : Fin k, J' x * (-(brunovskyBVec r i * u t) * Γ x t) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hfun : (fun J' ↦ fullStateDerivCost D dD Θ Γ u K G J') =
      fun J' ↦ ∑ t : Fin N, ∑ i : Fin r, (c t i + J' ⬝ᵥ a t i) ^ 2 := by
    ext J'; rw [fullStateDerivCost_eq_sum_kgflResidual_sq]
    exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hres]
  rw [hfun]
  convert hasFDerivAt_sum_sq_affine c a J using 1
  refine ContinuousLinearMap.ext fun δ ↦ ?_
  simp_rw [← hres J]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, kgflGradJ_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * δ j) ?_
  simp only [a, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Directional evaluation of `fderiv` of `fullStateDerivCost` in `J`. -/
theorem fderiv_fullStateDerivCost_J_apply
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) (δ : Fin k → ℝ) :
    fderiv ℝ (fun J' ↦ fullStateDerivCost D dD Θ Γ u K G J') J δ =
      kgflGradJ D dD Θ Γ u K G J ⬝ᵥ δ := by
  rw [(hasFDerivAt_fullStateDerivCost_J D dD Θ Γ u K G J).fderiv, clm_sum_proj_apply, dotProduct]

/-- One Gauss–Seidel alternating gradient-descent step of the KGFL algorithm updating `K`, then
`G` using the updated `K'`, and finally `J` using `(K', G')` with step size `ε`. -/
def kgflStep (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (ε : ℝ) (p : (Fin M → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :
    (Fin M → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) :=
  let K' := p.1 - ε • kgflGradK D dD Θ Γ u p.1 p.2.1 p.2.2
  let G' := p.2.1 - ε • kgflGradG D dD Θ Γ u K' p.2.1 p.2.2
  let J' := p.2.2 - ε • kgflGradJ D dD Θ Γ u K' G' p.2.2
  (K', G', J')

theorem kgflStep_def (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (ε : ℝ) :
    kgflStep D dD Θ Γ u ε = fun p ↦
      let K' := p.1 - ε • kgflGradK D dD Θ Γ u p.1 p.2.1 p.2.2
      let G' := p.2.1 - ε • kgflGradG D dD Θ Γ u K' p.2.1 p.2.2
      let J' := p.2.2 - ε • kgflGradJ D dD Θ Γ u K' G' p.2.2
      (K', G', J') := by rfl

@[simp, grind =]
theorem kgflStep_apply (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (ε : ℝ)
    (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    kgflStep D dD Θ Γ u ε (K, G, J) =
      let K' := K - ε • kgflGradK D dD Θ Γ u K G J
      let G' := G - ε • kgflGradG D dD Θ Γ u K' G J
      let J' := J - ε • kgflGradJ D dD Θ Γ u K' G' J
      (K', G', J') := by rfl

/-- `E_iter`-step iterate `(kgflStep D dD Θ Γ u ε)^[E_iter] p₀` of the KGFL algorithm. -/
def kgflIter (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (ε : ℝ) (E_iter : ℕ)
    (p₀ : (Fin M → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :
    (Fin M → ℝ) × (Fin k → ℝ) × (Fin k → ℝ) :=
  (kgflStep D dD Θ Γ u ε)^[E_iter] p₀

theorem kgflIter_def (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (ε : ℝ) (E_iter : ℕ) :
    kgflIter D dD Θ Γ u ε E_iter = (kgflStep D dD Θ Γ u ε)^[E_iter] := by rfl

@[simp, grind =]
theorem kgflIter_zero (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (ε : ℝ)
    (p₀ : (Fin M → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :
    kgflIter D dD Θ Γ u ε 0 p₀ = p₀ := by rfl

@[simp, grind =]
theorem kgflIter_succ (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ)
    (Θ Γ : Matrix (Fin k) (Fin N) ℝ) (u : Fin N → ℝ) (ε : ℝ) (E_iter : ℕ)
    (p₀ : (Fin M → ℝ) × (Fin k → ℝ) × (Fin k → ℝ)) :
    kgflIter D dD Θ Γ u ε (E_iter + 1) p₀ =
      kgflStep D dD Θ Γ u ε (kgflIter D dD Θ Γ u ε E_iter p₀) := by
  exact Function.iterate_succ_apply' (kgflStep D dD Θ Γ u ε) E_iter p₀

/-- For any nonzero learning rate `ε ≠ 0`, `(K, G, J)` is a fixed point of `kgflStep` if and
only if all three partial gradients `kgflGradK`, `kgflGradG`, and `kgflGradJ` vanish at
`(K, G, J)`. -/
theorem kgfl_fixedPoint_iff_grad_eq_zero
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) {ε : ℝ} (hε : ε ≠ 0) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    kgflStep D dD Θ Γ u ε (K, G, J) = (K, G, J) ↔
      kgflGradK D dD Θ Γ u K G J = 0 ∧
        kgflGradG D dD Θ Γ u K G J = 0 ∧
        kgflGradJ D dD Θ Γ u K G J = 0 := by
  rw [kgflStep_apply, Prod.mk.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨hK, hG, hJ⟩
    have hgK := (smul_eq_zero.mp (sub_eq_self.mp hK)).resolve_left hε
    rw [hK] at hG hJ
    have hgG := (smul_eq_zero.mp (sub_eq_self.mp hG)).resolve_left hε
    rw [hG] at hJ
    exact ⟨hgK, hgG, (smul_eq_zero.mp (sub_eq_self.mp hJ)).resolve_left hε⟩
  · rintro ⟨hgK, hgG, hgJ⟩
    simp [hgK, hgG, hgJ]

private lemma fullStateDerivCost_quadratic_expansion_GJ
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J G' J' : Fin k → ℝ) :
    fullStateDerivCost D dD Θ Γ u K G' J' =
      fullStateDerivCost D dD Θ Γ u K G J +
        kgflGradG D dD Θ Γ u K G J ⬝ᵥ (G' - G) +
        kgflGradJ D dD Θ Γ u K G J ⬝ᵥ (J' - J) +
        ∑ t : Fin N, ∑ i : Fin r,
          (brunovskyBVec r i * ((G' - G) ⬝ᵥ (fun j ↦ Θ j t) +
            ((J' - J) ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2 := by
  let bDot : Fin N → ℝ := fun t ↦ brunovskyBVec r ⬝ᵥ kgflResidual D dD Θ Γ u K G J t
  let s : Fin N → ℝ := fun t ↦
    (G' - G) ⬝ᵥ (fun j ↦ Θ j t) + ((J' - J) ⬝ᵥ fun j ↦ Γ j t) * u t
  have hterm : ∀ (t : Fin N) (i : Fin r),
      (kgflResidual D dD Θ Γ u K G' J' t i) ^ 2 =
        (kgflResidual D dD Θ Γ u K G J t i) ^ 2 -
          2 * (brunovskyBVec r i * kgflResidual D dD Θ Γ u K G J t i) * s t +
          (brunovskyBVec r i * s t) ^ 2 := by
    intro t i
    have hdiff : kgflResidual D dD Θ Γ u K G' J' t i =
        kgflResidual D dD Θ Γ u K G J t i - brunovskyBVec r i * s t := by
      simp only [kgflResidual_apply, s, sub_dotProduct]; ring
    rw [hdiff]; ring
  have hlinG : kgflGradG D dD Θ Γ u K G J ⬝ᵥ (G' - G) =
      -(2 * ∑ t : Fin N, bDot t * ((G' - G) ⬝ᵥ fun j ↦ Θ j t)) := by
    have hexp : ∀ j : Fin k,
        kgflGradG D dD Θ Γ u K G J j = -(2 * ∑ t : Fin N, bDot t * Θ j t) :=
      kgflGradG_apply D dD Θ Γ u K G J
    simp only [dotProduct, hexp, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib, neg_inj,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlinJ : kgflGradJ D dD Θ Γ u K G J ⬝ᵥ (J' - J) =
      -(2 * ∑ t : Fin N, (bDot t * u t) * ((J' - J) ⬝ᵥ fun j ↦ Γ j t)) := by
    have hexp : ∀ j : Fin k,
        kgflGradJ D dD Θ Γ u K G J j = -(2 * ∑ t : Fin N, (bDot t * u t) * Γ j t) :=
      kgflGradJ_apply D dD Θ Γ u K G J
    simp only [dotProduct, hexp, Pi.sub_apply, neg_mul, Finset.sum_neg_distrib, neg_inj,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum : ∑ t : Fin N, ∑ i : Fin r, (kgflResidual D dD Θ Γ u K G' J' t i) ^ 2 =
      (∑ t : Fin N, ∑ i : Fin r, (kgflResidual D dD Θ Γ u K G J t i) ^ 2) -
        2 * (∑ t : Fin N, bDot t * s t) +
        ∑ t : Fin N, ∑ i : Fin r, (brunovskyBVec r i * s t) ^ 2 := by
    trans ∑ t : Fin N, ((∑ i : Fin r, (kgflResidual D dD Θ Γ u K G J t i) ^ 2) -
      2 * (bDot t * s t) + ∑ i : Fin r, (brunovskyBVec r i * s t) ^ 2)
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hmid : (∑ i : Fin r,
          2 * (brunovskyBVec r i * kgflResidual D dD Θ Γ u K G J t i) * s t) =
            2 * (bDot t * s t) := by
        simp only [bDot, dotProduct, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hmid]
    · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hsplit_mid : (∑ t : Fin N, bDot t * s t) =
      (∑ t : Fin N, bDot t * ((G' - G) ⬝ᵥ fun j ↦ Θ j t)) +
        ∑ t : Fin N, (bDot t * u t) * ((J' - J) ⬝ᵥ fun j ↦ Γ j t) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [s]; ring
  rw [fullStateDerivCost_eq_sum_kgflResidual_sq D dD Θ Γ u K G' J', hsum,
    ← fullStateDerivCost_eq_sum_kgflResidual_sq D dD Θ Γ u K G J, hlinG, hlinJ, hsplit_mid]
  ring

private lemma vec_eq_zero_of_quad_nonneg {g : Fin k → ℝ} (Q : ℝ) (hQ : 0 ≤ Q)
    (hineq : ∀ s : ℝ, 0 ≤ -(s * (g ⬝ᵥ g)) + s ^ 2 * Q) : g = 0 := by
  let S := g ⬝ᵥ g
  have hden : 0 < 2 * (1 + Q) := by linarith
  have hstep := hineq (S / (2 * (1 + Q)))
  have hS0 : S = 0 := by
    have hscaled := mul_nonneg hstep (sq_pos_of_pos hden).le
    have halg : (-(S / (2 * (1 + Q)) * S) + (S / (2 * (1 + Q))) ^ 2 * Q) *
        (2 * (1 + Q)) ^ 2 = -(S ^ 2 * (2 + Q)) := by field_simp [hden.ne']; ring
    rw [halg] at hscaled
    exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg S))
  have hsum0 : ∑ j : Fin k, (g j) ^ 2 = 0 := by simpa only [S, dotProduct, sq] using hS0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (g j)).mp hsum0
  ext j
  exact sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))

/-- Convex partial-optimality theorem for KGFL: for fixed `K`, the partial gradients `kgflGradG`
and `kgflGradJ` vanish at `(G, J)` if and only if `(G, J)` globally minimizes
`fullStateDerivCost D dD Θ Γ u K` over all `(G', J')`. -/
theorem kgflGradGJ_eq_zero_iff_minimizes
    (D dD : Fin N → Matrix (Fin r) (Fin M) ℝ) (Θ Γ : Matrix (Fin k) (Fin N) ℝ)
    (u : Fin N → ℝ) (K : Fin M → ℝ) (G J : Fin k → ℝ) :
    (kgflGradG D dD Θ Γ u K G J = 0 ∧ kgflGradJ D dD Θ Γ u K G J = 0) ↔
      ∀ G' J' : Fin k → ℝ,
        fullStateDerivCost D dD Θ Γ u K G J ≤ fullStateDerivCost D dD Θ Γ u K G' J' := by
  constructor
  · rintro ⟨hgG, hgJ⟩ G' J'
    rw [fullStateDerivCost_quadratic_expansion_GJ D dD Θ Γ u K G J G' J',
      hgG, hgJ, zero_dotProduct, zero_dotProduct, add_zero, add_zero]
    have hnn : 0 ≤ ∑ t : Fin N, ∑ i : Fin r,
        (brunovskyBVec r i * ((G' - G) ⬝ᵥ (fun j ↦ Θ j t) +
          ((J' - J) ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  · intro hmin
    let gG := kgflGradG D dD Θ Γ u K G J
    let gJ := kgflGradJ D dD Θ Γ u K G J
    have hgG : gG = 0 := by
      let QG : ℝ := ∑ t : Fin N, ∑ i : Fin r,
        (brunovskyBVec r i * (gG ⬝ᵥ fun j ↦ Θ j t)) ^ 2
      have hQG : 0 ≤ QG := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine vec_eq_zero_of_quad_nonneg QG hQG fun s ↦ ?_
      have hle := hmin (G - s • gG) J
      rw [fullStateDerivCost_quadratic_expansion_GJ D dD Θ Γ u K G J (G - s • gG) J] at hle
      have hsubG : G - s • gG - G = (-s) • gG := by ext j; simp
      rw [hsubG, sub_self, dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul] at hle
      have hquad :
          (∑ t : Fin N, ∑ i : Fin r,
            (brunovskyBVec r i * (((-s) • gG) ⬝ᵥ (fun j ↦ Θ j t) +
              ((0 : Fin k → ℝ) ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2) = s ^ 2 * QG := by
        simp only [QG, zero_dotProduct, zero_mul, add_zero, smul_dotProduct, smul_eq_mul,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hquad] at hle
      linarith
    have hgJ : gJ = 0 := by
      let QJ : ℝ := ∑ t : Fin N, ∑ i : Fin r,
        (brunovskyBVec r i * ((gJ ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2
      have hQJ : 0 ≤ QJ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      refine vec_eq_zero_of_quad_nonneg QJ hQJ fun s ↦ ?_
      have hle := hmin G (J - s • gJ)
      rw [fullStateDerivCost_quadratic_expansion_GJ D dD Θ Γ u K G J G (J - s • gJ)] at hle
      have hsubJ : J - s • gJ - J = (-s) • gJ := by ext j; simp
      rw [sub_self, hsubJ, dotProduct_zero, add_zero, dotProduct_smul, smul_eq_mul] at hle
      have hquad :
          (∑ t : Fin N, ∑ i : Fin r,
            (brunovskyBVec r i * (((0 : Fin k → ℝ) ⬝ᵥ fun j ↦ Θ j t) +
              (((-s) • gJ) ⬝ᵥ fun j ↦ Γ j t) * u t)) ^ 2) = s ^ 2 * QJ := by
        simp only [QJ, zero_dotProduct, zero_add, smul_dotProduct, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hquad] at hle
      linarith
    exact ⟨hgG, hgJ⟩

end KGFLAlgorithm

end Papers.arxiv_2210_05046
