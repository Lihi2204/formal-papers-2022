module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.Normalization
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.RestrictedFamilies
public import Papers.arxiv_2208_06934.SchwarzianBounds
public import Papers.arxiv_2208_06934.SchwarzianIntegrability
public import Papers.arxiv_2208_06934.SchwarzianNorm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.OrderBounds
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Dimension-One Counterexamples and Higher-Dimensional Non-Möbius Witnesses

This module establishes two complementary collections of results for Martin Chuaqui and Rodrigo
Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934v1`), proved
in Lean under standard Lean axioms:

1. **Dimension-one (`n = 1`) counterexamples**: In complex dimension `n = 1`, Oda's Schwarzian
   coefficients `S^k_{ij} f` vanish identically for every locally biholomorphic map `f`, so the
   one-parameter exponential family `dimOneExpMap c` (`z ↦ (exp(c z_0) - 1) / c`) belongs to
   `polydiskFamily 1 0` for every `c ≠ 0`. Using `dimOneExpMap c`, we prove explicit disproofs at
   `n = 1` for Lemma 2.4 `(2.8)`, Lemma 2.5 `(2.12)` and `(2.14)`, Lemma 3.3, Corollary 3.4,
   Lemma 3.5, Theorem 3.6, Theorem 3.8, Corollary 3.9, Theorem 3.10, Corollary 3.11, Theorem 3.12,
   Theorem 4.1, and Theorem 4.2, confirming the necessity of `2 ≤ n`.
2. **Higher-dimensional (`2 ≤ n`) non-Möbius witnesses and line 198 counterexample**: We construct
   the normalized coordinate-slice holomorphic map `coordSliceWitness n c` and prove that for
   `2 ≤ n` and small nonzero `c` it belongs to `polydiskFamily n α` in the small-norm regime
   `n √n α ≤ 1 / 6.1` while having strictly positive Schwarzian operator norm, non-vanishing
   Jacobian gradient at the origin, and no projective Möbius representation on `polydisk n`. We also
   exhibit a polydisk automorphism `Complex.polydiscMoebius a` (`2 ≤ n`) disproving the literal
   `i ≠ j, k ≠ j` vanishing claim at `main.tex` line 198 when `i = k ≠ j`.

## Source correspondence

* Sections 2–4 of `arXiv:2208.06934v1`: dimension-one boundary analysis for `2 ≤ n` hypotheses,
  `main.tex` line 198 index-condition counterexample, and non-Möbius witness verification on
  `polydisk n`.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix Topology

namespace Papers.arxiv_2208_06934

/-! ### 1. Dimension-One Exponential Family `dimOneExpMap` -/

/-- One-parameter family of entire maps on `Fin 1 → ℂ` given by
`dimOneExpMap c z = fun _ ↦ (exp(c * z 0) - 1) / c`. For `c ≠ 0`, `dimOneExpMap c` is locally
biholomorphic on `polydisk 1` with `f(0) = 0`, `Df(0) = I`, and `‖S_f‖ = 0`. -/
@[nolint defsWithUnderscore]
def dimOneExpMap (c : ℂ) (z : Fin 1 → ℂ) : Fin 1 → ℂ :=
  fun _ ↦ (Complex.exp (c * z 0) - 1) / c

/-- Definitional unfolding of `dimOneExpMap`. -/
lemma dimOneExpMap_def (c : ℂ) (z : Fin 1 → ℂ) :
    dimOneExpMap c z = fun _ ↦ (Complex.exp (c * z 0) - 1) / c := by rfl

/-- Coordinate evaluation of `dimOneExpMap`. -/
@[simp] lemma dimOneExpMap_apply (c : ℂ) (z : Fin 1 → ℂ) (i : Fin 1) :
    dimOneExpMap c z i = (Complex.exp (c * z 0) - 1) / c := by rfl

private def cProj1 (i : Fin 1) : (Fin 1 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i

private lemma differentiable_dimOneExpMap (c : ℂ) : Differentiable ℂ (dimOneExpMap c) :=
  fun z ↦ differentiableAt_pi.mpr fun _ ↦ by
    simp only [dimOneExpMap_apply, div_eq_mul_inv]
    exact (((((cProj1 0).differentiableAt (x := z)).const_mul c).cexp).sub_const 1).mul_const c⁻¹

private lemma jacMatrix_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (z : Fin 1 → ℂ) :
    jacMatrix (dimOneExpMap c) z = Matrix.of fun _ _ ↦ Complex.exp (c * z 0) := by
  ext l j
  have hcoord : DifferentiableAt ℂ (fun w ↦ dimOneExpMap c w 0) z :=
    (cProj1 0).differentiableAt.comp z (differentiable_dimOneExpMap c z)
  rw [Fin.eq_zero l, Fin.eq_zero j, jacMatrix_apply, cPartial_eq_deriv_update hcoord 0]
  have hupd : (fun s : ℂ ↦ dimOneExpMap c (update z 0 s) 0) =
      fun s ↦ (Complex.exp (c * s) - 1) / c := by ext s; simp [dimOneExpMap]
  have hd : HasDerivAt (fun s : ℂ ↦ (Complex.exp (c * s) - 1) / c)
      ((Complex.exp (c * z 0) * (c * 1)) / c) (z 0) :=
    ((((hasDerivAt_id (z 0)).const_mul c).cexp).sub_const 1).div_const c
  rw [hupd, hd.deriv]
  simp only [Matrix.of_apply, mul_one, mul_div_cancel_right₀ _ hc]

private lemma complexJacobian_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (z : Fin 1 → ℂ) :
    complexJacobian (dimOneExpMap c) z = Complex.exp (c * z 0) := by
  rw [complexJacobian_def, jacMatrix_dimOneExpMap hc z, Matrix.det_fin_one]; rfl

private lemma isLocallyBiholomorphicOn_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (Ω : Set (Fin 1 → ℂ)) :
    IsLocallyBiholomorphicOn (dimOneExpMap c) Ω :=
  (isLocallyBiholomorphicOn_iff _ _).mpr ⟨(differentiable_dimOneExpMap c).differentiableOn,
    fun z _ ↦ by rw [complexJacobian_dimOneExpMap hc z]; exact Complex.exp_ne_zero _⟩

private lemma schwarzianQuad_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (z v : Fin 1 → ℂ) :
    schwarzianQuad (dimOneExpMap c) z v = 0 := by
  ext k; rw [schwarzianQuad_apply_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [schwarzianCoeff_dim_one_eq_zero isOpen_univ (isLocallyBiholomorphicOn_dimOneExpMap hc _)
    (Set.mem_univ z) k i j, mul_zero]

/-- For every `c ≠ 0`, `r : ℝ`, and `0 ≤ α`, `dimOneExpMap c` belongs to `polydiskFamilyR 1 r α`. -/
lemma dimOneExpMap_mem_polydiskFamilyR {c : ℂ} (hc : c ≠ 0) (r : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    dimOneExpMap c ∈ polydiskFamilyR 1 r α := by
  rw [mem_polydiskFamilyR_iff]
  have hf0 : dimOneExpMap c 0 = 0 := by ext i; simp [dimOneExpMap]
  have hjac0 : jacMatrix (dimOneExpMap c) 0 = 1 := by
    ext l j; rw [jacMatrix_dimOneExpMap hc 0, Fin.eq_zero l, Fin.eq_zero j]; simp
  refine ⟨isLocallyBiholomorphicOn_dimOneExpMap hc _, hf0, hjac0, hα, fun z _ v ↦ ?_⟩
  rw [schwarzianQuad_dimOneExpMap hc z v, bergmanNorm_zero_right]
  exact mul_nonneg hα (sq_nonneg _)

/-- For every `c ≠ 0` and `0 ≤ α`, `dimOneExpMap c` belongs to `polydiskFamily 1 α`. -/
lemma dimOneExpMap_mem_polydiskFamily {c : ℂ} (hc : c ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    dimOneExpMap c ∈ polydiskFamily 1 α := by
  rw [← polydiskFamilyR_one]; exact dimOneExpMap_mem_polydiskFamilyR hc 1 hα

/-- For every `c ≠ 0`, `dimOneExpMap c` belongs to `polydiskFamily 1 0`. -/
theorem dimOneExpMap_mem_polydiskFamily_zero {c : ℂ} (hc : c ≠ 0) :
    dimOneExpMap c ∈ polydiskFamily 1 0 :=
  dimOneExpMap_mem_polydiskFamily hc le_rfl

/-- The Schwarzian operator norm of `dimOneExpMap c` (`c ≠ 0`) vanishes. -/
lemma schwarzianOpNorm_dimOneExpMap {c : ℂ} (hc : c ≠ 0) :
    schwarzianOpNorm (dimOneExpMap c) = 0 :=
  le_antisymm (mem_polydiskFamily_iff.mp (dimOneExpMap_mem_polydiskFamily_zero hc)).2.2.2.2
    (schwarzianOpNorm_nonneg _)

private lemma cPartial_exp_linear (a : ℂ) (z : Fin 1 → ℂ) :
    cPartial 0 (fun w : Fin 1 → ℂ ↦ Complex.exp (a * w 0)) z = a * Complex.exp (a * z 0) := by
  have hd : DifferentiableAt ℂ (fun w : Fin 1 → ℂ ↦ Complex.exp (a * w 0)) z :=
    ((differentiableAt_apply 0 z).const_mul a).cexp
  rw [cPartial_eq_deriv_update hd 0]
  have hupd : (fun s : ℂ ↦ Complex.exp (a * update z 0 s 0)) =
      fun s ↦ Complex.exp (a * id s) := by ext s; simp
  rw [hupd, (((hasDerivAt_id (z 0)).const_mul a).cexp).deriv]
  dsimp only [id]; ring

/-- Complex Jacobian gradient of `dimOneExpMap c`: `∂_0 J_{f_c}(z) = c * exp(c * z_0)`. -/
lemma cGrad_complexJacobian_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (z : Fin 1 → ℂ) :
    cGrad (complexJacobian (dimOneExpMap c)) z 0 = c * Complex.exp (c * z 0) := by
  rw [cGrad_apply, funext (complexJacobian_dimOneExpMap hc), cPartial_exp_linear c z]

/-- At the origin, `euclidNorm (cGrad (complexJacobian (dimOneExpMap c)) 0) = ‖c‖`. -/
lemma euclidNorm_cGrad_complexJacobian_dimOneExpMap_zero {c : ℂ} (hc : c ≠ 0) :
    euclidNorm (cGrad (complexJacobian (dimOneExpMap c)) 0) = ‖c‖ := by
  rw [euclidNorm_def, Fin.sum_univ_one, cGrad_complexJacobian_dimOneExpMap hc 0]
  simp [Real.sqrt_sq (norm_nonneg c)]

/-- Zeroth-order Schwarzian coefficient `S^0_{ij}(dimOneExpMap c)(z) = c ^ 2 / 4`. -/
lemma schwarzianZeroCoeff_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (i j : Fin 1) (z : Fin 1 → ℂ) :
    schwarzianZeroCoeff (dimOneExpMap c) i j z = c ^ 2 / 4 := by
  let u₀ : (Fin 1 → ℂ) → ℂ := fun w ↦ Complex.exp (-(c / 2) * w 0)
  have hu₀_diff : DifferentiableOn ℂ u₀ Set.univ :=
    fun w _ ↦ (((differentiableAt_apply 0 w).const_mul (-(c / 2))).cexp).differentiableWithinAt
  have hpow : ∀ w ∈ (Set.univ : Set (Fin 1 → ℂ)),
      u₀ w ^ (1 + 1) * complexJacobian (dimOneExpMap c) w = 1 := fun w _ ↦ by
    rw [complexJacobian_dimOneExpMap hc w]; dsimp only [u₀]
    rw [sq, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have hexp : -(c / 2) * w 0 + (-(c / 2) * w 0 + c * w 0) = 0 := by ring
    rw [hexp, Complex.exp_zero]
  rw [Fin.eq_zero i, Fin.eq_zero j,
    schwarzianZeroCoeff_eq_of_pow_mul isOpen_univ (differentiable_dimOneExpMap c).differentiableOn
      hu₀_diff one_ne_zero hpow (Set.mem_univ z) 0 0]
  have hu1 : cPartial 0 u₀ = fun w ↦ -(c / 2) * u₀ w :=
    funext fun w ↦ cPartial_exp_linear (-(c / 2)) w
  have hu2 : cPartial2 0 0 u₀ z = (c ^ 2 / 4) * u₀ z := by
    rw [cPartial2_def, hu1, cPartial_const_mul, cPartial_exp_linear]; dsimp only [u₀]; ring
  have hS0 : ∑ k : Fin 1, cPartial k u₀ z * schwarzianCoeff (dimOneExpMap c) k 0 0 z = 0 := by
    rw [Fin.sum_univ_one,
      schwarzianCoeff_dim_one_eq_zero isOpen_univ (isLocallyBiholomorphicOn_dimOneExpMap hc _)
        (Set.mem_univ z) 0 0 0, mul_zero]
  have hu₀_ne : u₀ z ≠ 0 := Complex.exp_ne_zero _
  rw [hu2, hS0, sub_zero]; field_simp [hu₀_ne]

private lemma one_add_normCoeff_mul_dimOneExpMap {c : ℂ} (hc : c ≠ 0) (z : Fin 1 → ℂ) :
    1 + ∑ i : Fin 1, normCoeff (dimOneExpMap c) i * dimOneExpMap c z i =
      (1 + Complex.exp (c * z 0)) / 2 := by
  have hn0 : normCoeff (dimOneExpMap c) 0 = c / 2 := by
    rw [normCoeff_apply, ← cGrad_apply, cGrad_complexJacobian_dimOneExpMap hc 0]
    simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one]; ring
  rw [Fin.sum_univ_one, hn0, dimOneExpMap_apply]; field_simp [hc]; ring

private def dimOneExpRoot (c : ℂ) (z : Fin 1 → ℂ) : ℂ := Complex.exp (-(c / 2) * z 0)

private lemma dimOneExpSol_props {c : ℂ} (hc : c ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    let f := dimOneExpMap c
    let u₀ := dimOneExpRoot c
    let u := normalizedPDESol f u₀
    polydiskPDEBounded (schwarzianSystem f) α ∧
      (∀ z ∈ polydisk 1, u₀ z ^ (1 + 1) * complexJacobian f z = 1) ∧
      (schwarzianSystem f).IsSolution (polydisk 1) u ∧ u 0 = 1 ∧ cGrad u 0 = 0 ∧
      ∀ z : Fin 1 → ℂ, u z =
        (Complex.exp (-(c / 2) * z 0) + Complex.exp ((c / 2) * z 0)) / 2 := by
  intro f u₀ u
  have hf_mem := mem_polydiskFamily_iff.mp (dimOneExpMap_mem_polydiskFamily hc hα)
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf_mem.2.2.2.1, hf_mem.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf_mem.1 hbd
  have hu₀_diff : DifferentiableOn ℂ u₀ (polydisk 1) :=
    fun w _ ↦ (((differentiableAt_apply 0 w).const_mul (-(c / 2))).cexp).differentiableWithinAt
  have hu₀0 : u₀ 0 = 1 := by simp [u₀, dimOneExpRoot]
  have hpow : ∀ z ∈ polydisk 1, u₀ z ^ (1 + 1) * complexJacobian f z = 1 := fun z _ ↦ by
    rw [complexJacobian_dimOneExpMap hc z]; dsimp only [u₀, dimOneExpRoot]
    rw [sq, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    have hexp : -(c / 2) * z 0 + (-(c / 2) * z 0 + c * z 0) = 0 := by ring
    rw [hexp, Complex.exp_zero]
  have hspec := normalizedPDESol_spec hf_mem.1 hf_mem.2.1 hf_mem.2.2.1 hu₀_diff hu₀0 hpow
  refine ⟨hS, hpow, hspec.1, hspec.2.1, hspec.2.2.1, fun z ↦ ?_⟩
  dsimp only [u, f, u₀, dimOneExpRoot]
  rw [normalizedPDESol_apply, one_add_normCoeff_mul_dimOneExpMap hc z]
  dsimp only [dimOneExpRoot]
  have hmul : Complex.exp (c * z 0) * Complex.exp (-(c / 2) * z 0) =
      Complex.exp ((c / 2) * z 0) := by rw [← Complex.exp_add]; congr 1; ring
  linear_combination (1 / 2 : ℂ) * hmul

private lemma exp_ne_neg_one_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    Complex.exp w ≠ -1 := by
  intro h
  have him : Real.exp w.re * Real.sin w.im = 0 := by
    simpa [Complex.exp_im] using congrArg Complex.im h
  have hsin : Real.sin w.im = 0 := (mul_eq_zero.mp him).resolve_left (Real.exp_pos w.re).ne'
  have hre : Real.exp w.re * Real.cos w.im = -1 := by
    simpa [Complex.exp_re] using congrArg Complex.re h
  rcases lt_trichotomy w.im 0 with hlt | h0 | hgt
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [(abs_lt.mp hw).1])
    rw [Real.sin_neg, hsin, neg_zero] at hpos; exact lt_irrefl 0 hpos
  · rw [h0, Real.cos_zero, mul_one] at hre; linarith [Real.exp_pos w.re]
  · linarith [Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.mp hw).2]

private lemma not_differentiableAt_normalizedMap_of_mul_eq_pi_I {c : ℂ} (hc : c ≠ 0)
    {z : Fin 1 → ℂ} (hcz : c * z 0 = (Real.pi : ℂ) * Complex.I) :
    1 + ∑ i : Fin 1, normCoeff (dimOneExpMap c) i * dimOneExpMap c z i = 0 ∧
      ¬ DifferentiableAt ℂ (normalizedMap (dimOneExpMap c)) z := by
  let f := dimOneExpMap c
  let D : (Fin 1 → ℂ) → ℂ := fun w ↦ 1 + ∑ i : Fin 1, normCoeff f i * f w i
  have hDz : D z = 0 := by
    dsimp only [D, f]; rw [one_add_normCoeff_mul_dimOneExpMap hc z, hcz, Complex.exp_pi_mul_I]; ring
  refine ⟨hDz, fun hdiff ↦ ?_⟩
  have hcont_g : ContinuousAt (fun w ↦ normalizedMap f w 0) z :=
    (cProj1 0).continuous.continuousAt.comp hdiff.continuousAt
  have hcont_D : ContinuousAt D z := by
    have hd : Differentiable ℂ D := fun w ↦
      (differentiableAt_const 1).add (DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_const _).mul
          ((cProj1 i).differentiableAt.comp w (differentiable_dimOneExpMap c w)))
    exact hd.continuous.continuousAt
  have hcont_prod : ContinuousAt (fun w ↦ D w * normalizedMap f w 0) z := hcont_D.mul hcont_g
  let wseq : ℕ → Fin 1 → ℂ := fun k _ ↦ (1 + 1 / ((k : ℂ) + 3)) * z 0
  have hw_tend : Tendsto wseq Filter.atTop (𝓝 z) := by
    rw [tendsto_pi_nhds]; intro i; rw [Fin.eq_zero i]
    have hreal : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 3)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv : Tendsto (fun k : ℕ ↦ (1 : ℂ) / ((k : ℂ) + 3)) Filter.atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hreal
    have hm := ((tendsto_const_nhds (x := (1 : ℂ))).add hinv).mul (tendsto_const_nhds (x := z 0))
    simpa [wseq] using hm
  have hD_ne : ∀ k : ℕ, D (wseq k) ≠ 0 := fun k ↦ by
    dsimp only [D, f, wseq]; rw [one_add_normCoeff_mul_dimOneExpMap hc]
    have hmul : c * ((1 + 1 / ((k : ℂ) + 3)) * z 0) =
        (Real.pi : ℂ) * Complex.I + ((Real.pi / ((k : ℝ) + 3) : ℝ) : ℂ) * Complex.I := by
      calc c * ((1 + 1 / ((k : ℂ) + 3)) * z 0)
          = (1 + 1 / ((k : ℂ) + 3)) * ((Real.pi : ℂ) * Complex.I) := by rw [← hcz]; ring
        _ = (Real.pi : ℂ) * Complex.I + ((Real.pi / ((k : ℝ) + 3) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
    rw [hmul, Complex.exp_add, Complex.exp_pi_mul_I]
    intro h0
    have hexp1 : Complex.exp (((Real.pi / ((k : ℝ) + 3) : ℝ) : ℂ) * Complex.I) = 1 := by
      linear_combination -2 * h0
    have him := congrArg Complex.im hexp1
    rw [Complex.exp_mul_I] at him
    simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.sin_ofReal_re,
      Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
      Complex.one_im] at him
    have hθ_pos : 0 < Real.pi / ((k : ℝ) + 3) := div_pos Real.pi_pos (by positivity)
    have hθ_lt : Real.pi / ((k : ℝ) + 3) < Real.pi :=
      div_lt_self Real.pi_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt]
  have hprod_eq : ∀ k : ℕ, D (wseq k) * normalizedMap f (wseq k) 0 = f (wseq k) 0 := fun k ↦ by
    rw [normalizedMap_apply, moebiusNormMap_apply]; exact mul_div_cancel₀ _ (hD_ne k)
  have ht1 : Tendsto (fun k ↦ D (wseq k) * normalizedMap f (wseq k) 0) Filter.atTop (𝓝 0) := by
    simpa [Function.comp_def, hDz] using hcont_prod.tendsto.comp hw_tend
  have ht2 : Tendsto (fun k ↦ D (wseq k) * normalizedMap f (wseq k) 0)
      Filter.atTop (𝓝 (f z 0)) := by
    simp_rw [hprod_eq]
    have hcf : Continuous fun w : Fin 1 → ℂ ↦ f w 0 :=
      (cProj1 0).continuous.comp (differentiable_dimOneExpMap c).continuous
    simpa [Function.comp_def] using hcf.continuousAt.tendsto.comp hw_tend
  have hfz0 : f z 0 = 0 := tendsto_nhds_unique ht2 ht1
  have hfz_val : f z 0 = -2 / c := by
    simp only [f, dimOneExpMap_apply, hcz, Complex.exp_pi_mul_I]; ring
  rw [hfz_val] at hfz0
  rcases div_eq_zero_iff.mp hfz0 with h2 | hc0
  · norm_num at h2
  · exact hc hc0

/-! ### 2. Explicit `n = 1` Counterexamples for Sections 2, 3, and 4 -/

/-- **Dimension-one counterexample to Lemma 2.4 `(2.8)`**: for every `0 ≤ α`, the bound
`‖S^0_f(z)(v)‖ ≤ (5 n^2 α + 2 n (n + 1) α^2) / (1 - ‖z‖^2)^2` fails at `n = 1`. -/
theorem counterexample_dim_one_lemma24_zeroQuad {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∀ f ∈ polydiskFamily 1 α, ∀ z ∈ polydisk 1, ∀ v : Fin 1 → ℂ, ‖v‖ = 1 →
      ‖schwarzianZeroQuad f z v‖ ≤
        (5 * (1 : ℝ) ^ 2 * α + 2 * (1 : ℝ) * ((1 : ℝ) + 1) * α ^ 2) / (1 - ‖z‖ ^ 2) ^ 2 := by
  intro hall
  let M : ℝ := 5 * (1 : ℝ) ^ 2 * α + 2 * (1 : ℝ) * ((1 : ℝ) + 1) * α ^ 2
  have hM_nonneg : 0 ≤ M := by dsimp [M]; positivity
  let c : ℂ := ((2 * (M + 1) : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let v : Fin 1 → ℂ := fun _ ↦ 1
  have h := hall (dimOneExpMap c) (dimOneExpMap_mem_polydiskFamily hc hα) 0
    (zero_mem_polydisk 1) v (by simp [v, pi_norm_const])
  have hquad : schwarzianZeroQuad (dimOneExpMap c) 0 v = (((M + 1) ^ 2 : ℝ) : ℂ) := by
    rw [schwarzianZeroQuad_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one,
      schwarzianZeroCoeff_dimOneExpMap hc 0 0 0]
    dsimp [v, c]; push_cast; ring
  rw [hquad, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow,
    div_one] at h
  nlinarith

/-- **Dimension-one counterexample to Lemma 2.5 `(2.12)` and `(2.14)`**: for every `0 ≤ α`
(including `α = 0`, where `1 * √1 * α ≤ 3 √2 - 4`), `(1 - ‖z‖^2)^2 * |B(ζ, z)|` admits no finite
uniform upper bound over `polydiskPDEBounded S α`. -/
theorem counterexample_dim_one_lemma25_sliceVec {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∃ M : ℝ, ∀ S : SchwarzianPDE 1, polydiskPDEBounded S α →
      ∀ z ∈ polydisk 1, ∀ ζ : Fin 1 → ℂ, ‖ζ‖ = 1 →
        (1 - ‖z‖ ^ 2) ^ 2 * euclidNorm (pdeSliceVec S ζ z) ≤ M := by
  rintro ⟨M, hM⟩
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let c : ℂ := ((2 * B : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  let ζ : Fin 1 → ℂ := fun _ ↦ 1
  have h := hM (schwarzianSystem (dimOneExpMap c)) (dimOneExpSol_props hc hα).1 0
    (zero_mem_polydisk 1) ζ (by simp [ζ, pi_norm_const])
  have hvec : euclidNorm (pdeSliceVec (schwarzianSystem (dimOneExpMap c)) ζ 0) = B ^ 2 := by
    rw [euclidNorm_def, Fin.sum_univ_one, pdeSliceVec_apply, Fin.sum_univ_one,
      schwarzianSystem_P0, schwarzianZeroCoeff_dimOneExpMap hc 0 0 0]
    have hc_eq : (1 : ℂ) * (c ^ 2 / 4) = ((B ^ 2 : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
    simp only [ζ, hc_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg B),
      Real.sqrt_sq (sq_nonneg B)]
  rw [hvec] at h
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, one_pow,
    one_mul] at h
  have hle : max M 0 + 1 ≤ B ^ 2 := by dsimp [B]; nlinarith [le_max_right M 0]
  linarith [le_max_left M 0]

private lemma half_pt_mem_polydisk : (fun _ : Fin 1 ↦ (1 / 2 : ℂ)) ∈ polydisk 1 := by
  rw [mem_polydisk_iff]; intro _; norm_num

private lemma norm_dimOneExpSol_half_gt {x : ℝ} (hx : 0 < x) :
    let c : ℂ := ((4 * x : ℝ) : ℂ)
    x / 2 < ‖normalizedPDESol (dimOneExpMap c) (dimOneExpRoot c) (fun _ ↦ (1 / 2 : ℂ))‖ := by
  intro c
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hu_eq := (dimOneExpSol_props hc le_rfl).2.2.2.2.2 (fun _ ↦ (1 / 2 : ℂ))
  have huz : normalizedPDESol (dimOneExpMap c) (dimOneExpRoot c) (fun _ ↦ (1 / 2 : ℂ)) =
      (((Real.exp (-x) + Real.exp x) / 2 : ℝ) : ℂ) := by
    rw [hu_eq]
    have h1 : -(c / 2) * (1 / 2 : ℂ) = ((-x : ℝ) : ℂ) := by dsimp [c]; push_cast; ring
    have h2 : (c / 2) * (1 / 2 : ℂ) = (x : ℂ) := by dsimp [c]; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; ring
  rw [huz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]

/-- **Dimension-one counterexample to Lemma 3.3**: for every `0 ≤ α`, normalized solutions `u`
(`u(0) = 1`, `∇u(0) = 0`) of systems satisfying `polydiskPDEBounded S α` are unbounded at the
single interior point `z = 1 / 2 ∈ polydisk 1`. -/
theorem counterexample_dim_one_lemma33 {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∃ B : ℝ, ∀ (S : SchwarzianPDE 1) (u : (Fin 1 → ℂ) → ℂ),
      polydiskPDEBounded S α → S.IsSolution (polydisk 1) u → u 0 = 1 → cGrad u 0 = 0 →
        ‖u (fun _ ↦ (1 / 2 : ℂ))‖ ≤ B := by
  rintro ⟨B, hB⟩
  let x : ℝ := 2 * (max B 0 + 1)
  have hx_pos : 0 < x := by dsimp [x]; positivity
  let c : ℂ := ((4 * x : ℝ) : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  obtain ⟨hS, _, hsol, hu0, hgrad0, _⟩ := dimOneExpSol_props hc hα
  have hle := hB _ _ hS hsol hu0 hgrad0
  have hgt := norm_dimOneExpSol_half_gt hx_pos
  dsimp [c, x] at hgt hle
  linarith [le_max_left B 0]

/-- **Dimension-one counterexample to Corollary 3.4**: for every `0 ≤ α` (including `α > 0`), there
exists a sequence of systems satisfying `polydiskPDEBounded (S_seq m) α` and normalized solutions
`u_seq m` (`u_seq m 0 = 1`, `∇(u_seq m)(0) = 0`) with no locally uniformly convergent subsequence
on `polydisk 1`. -/
theorem counterexample_dim_one_corollary34 {α : ℝ} (hα : 0 ≤ α) :
    ¬ ∀ (S_seq : ℕ → SchwarzianPDE 1) (u_seq : ℕ → (Fin 1 → ℂ) → ℂ),
      (∀ m, polydiskPDEBounded (S_seq m) α ∧ (S_seq m).IsSolution (polydisk 1) (u_seq m) ∧
        u_seq m 0 = 1 ∧ cGrad (u_seq m) 0 = 0) →
      ∃ (u_lim : (Fin 1 → ℂ) → ℂ) (φ : ℕ → ℕ),
        StrictMono φ ∧ TendstoLocallyUniformlyOn (u_seq ∘ φ) u_lim Filter.atTop (polydisk 1) := by
  intro hall
  let x : ℕ → ℝ := fun m ↦ 2 * ((m : ℝ) + 1)
  let c : ℕ → ℂ := fun m ↦ ((4 * x m : ℝ) : ℂ)
  have hc : ∀ m, c m ≠ 0 := fun m ↦ Complex.ofReal_ne_zero.mpr (by dsimp [x]; positivity)
  let S_seq : ℕ → SchwarzianPDE 1 := fun m ↦ schwarzianSystem (dimOneExpMap (c m))
  let u_seq : ℕ → (Fin 1 → ℂ) → ℂ :=
    fun m ↦ normalizedPDESol (dimOneExpMap (c m)) (dimOneExpRoot (c m))
  obtain ⟨u_lim, φ, hφ, hconv⟩ := hall S_seq u_seq fun m ↦ by
    obtain ⟨hS, _, hsol, hu0, hgrad0, _⟩ := dimOneExpSol_props (hc m) hα
    exact ⟨hS, hsol, hu0, hgrad0⟩
  let z : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hpt : Tendsto (fun k ↦ ‖u_seq (φ k) z‖) Filter.atTop (𝓝 ‖u_lim z‖) :=
    (continuous_norm.tendsto _).comp (hconv.tendsto_at half_pt_mem_polydisk)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpt 1 zero_lt_one
  obtain ⟨K, hK⟩ := exists_nat_gt (‖u_lim z‖ + 1)
  let k : ℕ := max N K
  have hdist : dist ‖u_seq (φ k) z‖ ‖u_lim z‖ < 1 := hN k (le_max_left N K)
  rw [Real.dist_eq] at hdist
  have hgt : ((φ k : ℝ) + 1) < ‖u_seq (φ k) z‖ := by
    have h := norm_dimOneExpSol_half_gt (show 0 < x (φ k) by dsimp [x]; positivity)
    simpa [u_seq, c, x, z] using h
  have hkφ : (k : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hφ.id_le k
  have hKk : ‖u_lim z‖ + 1 < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast le_max_right N K)
  linarith [(abs_lt.mp hdist).2]

/-- **Dimension-one counterexample to Lemma 3.5**: for every `0 ≤ α`, there is no positive radius
`r₀ > 0` on which `1 + ∑ i, normCoeff f i * f z i ≠ 0` for all `f ∈ polydiskFamily 1 α`, nor any
`r₀ > 0` on which all `g ∈ normalizedPolydiskFamily 1 α` are holomorphic. -/
theorem counterexample_dim_one_lemma35 {α : ℝ} (hα : 0 ≤ α) :
    (¬ ∃ r₀ > 0, ∀ f ∈ polydiskFamily 1 α, ∀ z ∈ polydiskR 1 r₀,
        1 + ∑ i : Fin 1, normCoeff f i * f z i ≠ 0) ∧
      (¬ ∃ r₀ > 0, ∀ g ∈ normalizedPolydiskFamily 1 α,
        DifferentiableOn ℂ g (polydiskR 1 r₀)) := by
  have hcommon : ∀ {r₀ : ℝ}, 0 < r₀ → ∃ f ∈ polydiskFamily 1 α, ∃ z ∈ polydiskR 1 r₀,
      1 + ∑ i : Fin 1, normCoeff f i * f z i = 0 ∧
        ¬ DifferentiableOn ℂ (normalizedMap f) (polydiskR 1 r₀) := fun {r₀} hr₀ ↦ by
    let t : ℝ := min r₀ 1 / 2
    have ht_pos : 0 < t := half_pos (lt_min hr₀ zero_lt_one)
    have ht_lt_r0 : t < r₀ := lt_of_lt_of_le (half_lt_self (lt_min hr₀ zero_lt_one))
      (min_le_left _ _)
    let c : ℂ := ((Real.pi / t : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (div_pos Real.pi_pos ht_pos).ne') Complex.I_ne_zero
    let z : Fin 1 → ℂ := fun _ ↦ (t : ℂ)
    have hz : z ∈ polydiskR 1 r₀ := (mem_polydiskR_iff hr₀).mpr fun _ ↦ by
      simp [z, Complex.norm_real, abs_of_pos ht_pos, ht_lt_r0]
    have hcz : c * z 0 = (Real.pi : ℂ) * Complex.I := by
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      dsimp [c, z]; push_cast; field_simp [ht_ne]
    obtain ⟨hzero, hndiff_at⟩ := not_differentiableAt_normalizedMap_of_mul_eq_pi_I hc hcz
    exact ⟨dimOneExpMap c, dimOneExpMap_mem_polydiskFamily hc hα, z, hz, hzero, fun hdiff ↦
      hndiff_at (hdiff.differentiableAt ((isOpen_polydiskR 1 r₀).mem_nhds hz))⟩
  exact ⟨fun ⟨r₀, hr₀, hall⟩ ↦ by
      obtain ⟨f, hf, z, hz, h0, _⟩ := hcommon hr₀; exact hall f hf z hz h0,
    fun ⟨r₀, hr₀, hall⟩ ↦ by
      obtain ⟨f, hf, _, _, _, hnd⟩ := hcommon hr₀
      exact hnd (hall _ (normalizedMap_mem_normalizedPolydiskFamily hf))⟩

/-- **Dimension-one counterexample to `(4.1)` and Theorem 4.1**: for every `r : ℝ` and `0 ≤ α`,
`{|∇J_f(0)| | f ∈ polydiskFamilyR 1 r α}` is unbounded above and admits no extremal mapping in
`polydiskFamilyR 1 r α`. -/
theorem counterexample_dim_one_theorem41 (r : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    ¬ BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR 1 r α} ∧
      ¬ ∃ f₀ ∈ polydiskFamilyR 1 r α, ∀ f ∈ polydiskFamilyR 1 r α,
        euclidNorm (cGrad (complexJacobian f) 0) ≤
          euclidNorm (cGrad (complexJacobian f₀) 0) := by
  have hunbdd :
      ¬ BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamilyR 1 r α} := by
    rintro ⟨M, hM⟩
    let R : ℝ := max M 0 + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    let c : ℂ := (R : ℂ)
    have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hle : euclidNorm (cGrad (complexJacobian (dimOneExpMap c)) 0) ≤ M :=
      hM ⟨dimOneExpMap c, dimOneExpMap_mem_polydiskFamilyR hc r hα, rfl⟩
    rw [euclidNorm_cGrad_complexJacobian_dimOneExpMap_zero hc] at hle
    have hc_norm : ‖c‖ = R := by simp [c, Complex.norm_real, abs_of_pos hR_pos]
    rw [hc_norm] at hle; dsimp [R] at hle; linarith [le_max_left M 0]
  exact ⟨hunbdd, fun ⟨f₀, _, hf₀⟩ ↦
    hunbdd ⟨euclidNorm (cGrad (complexJacobian f₀) 0), by rintro _ ⟨f, hf, rfl⟩; exact hf₀ f hf⟩⟩

/-- **Dimension-one counterexample to Theorem 3.6**: for every `0 ≤ α`, `{|∇J_f(0)| | f ∈ 𝓕_α}` is
unbounded above in dimension `1`, and no positive Euclidean ball around `0` is covered by every
`f '' polydisk 1` for `f ∈ polydiskFamily 1 α`. -/
theorem counterexample_dim_one_theorem36 {α : ℝ} (hα : 0 ≤ α) :
    (¬ BddAbove {euclidNorm (cGrad (complexJacobian f) 0) | f ∈ polydiskFamily 1 α}) ∧
      (¬ ∃ s₀ > 0, ∀ f ∈ polydiskFamily 1 α,
        {w : Fin 1 → ℂ | euclidNorm w < s₀} ⊆ f '' polydisk 1) := by
  refine ⟨by simpa only [polydiskFamilyR_one] using (counterexample_dim_one_theorem41 1 hα).1, ?_⟩
  rintro ⟨s₀, hs₀, hcov⟩
  let R : ℝ := 2 / s₀
  have hR_pos : 0 < R := div_pos zero_lt_two hs₀
  let c : ℂ := (R : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
  let w : Fin 1 → ℂ := fun _ ↦ -1 / c
  have hw_norm : euclidNorm w < s₀ := by
    rw [euclidNorm_def, Fin.sum_univ_one]
    have hwn : ‖w 0‖ = s₀ / 2 := by
      simp only [w, c, norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR_pos]
      dsimp [R]; field_simp [hs₀.ne']
    rw [hwn, Real.sqrt_sq (by positivity)]; linarith
  obtain ⟨z, _, hfz⟩ := hcov (dimOneExpMap c) (dimOneExpMap_mem_polydiskFamily hc hα) hw_norm
  have hmul := congrArg (fun x : ℂ ↦ x * c) (congrFun hfz 0)
  simp only [dimOneExpMap_apply, w, div_mul_cancel₀ _ hc] at hmul
  exact Complex.exp_ne_zero (c * z 0) (by linear_combination hmul)

/-- **Dimension-one counterexample to Theorem 3.8**: at `α = 0` (`1 * √1 * 0 ≤ 1 / 6.1`), there
exist a system satisfying `polydiskPDEBounded S 0` and its normalized solution `u` (`u(0) = 1`,
`∇u(0) = 0`) that vanishes at `z = 1 / 2 ∈ polydisk 1`. -/
theorem counterexample_dim_one_theorem38 :
    (1 : ℝ) * Real.sqrt 1 * 0 ≤ 1 / 6.1 ∧
      ∃ (S : SchwarzianPDE 1) (u : (Fin 1 → ℂ) → ℂ) (z : Fin 1 → ℂ),
        polydiskPDEBounded S 0 ∧ S.IsSolution (polydisk 1) u ∧
        u 0 = 1 ∧ cGrad u 0 = 0 ∧ z ∈ polydisk 1 ∧ u z = 0 := by
  refine ⟨by norm_num, ?_⟩
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨hS, hpow, hsol, hu0, hgrad0, _⟩ := dimOneExpSol_props hc le_rfl
  let z : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hcz : c * z 0 = (Real.pi : ℂ) * Complex.I := by dsimp [c, z]; ring
  have hden0 := (not_differentiableAt_normalizedMap_of_mul_eq_pi_I hc hcz).1
  exact ⟨_, _, z, hS, hsol, hu0, hgrad0, half_pt_mem_polydisk,
    (normalizedPDESol_eq_zero_iff hpow half_pt_mem_polydisk).mpr hden0⟩

/-- **Dimension-one counterexample to Corollary 3.9**: at `α = 0` (`1 * √1 * 0 ≤ 1 / 6.1`), there
exists `f ∈ polydiskFamily 1 0` hitting the normalization hyperplane inside `polydisk 1` such that
`normalizedMap f ∈ normalizedPolydiskFamily 1 0` is not holomorphic on `polydisk 1`. -/
theorem counterexample_dim_one_corollary39 :
    (1 : ℝ) * Real.sqrt 1 * 0 ≤ 1 / 6.1 ∧
      (∃ f ∈ polydiskFamily 1 0, ∃ z ∈ polydisk 1,
        1 + ∑ i : Fin 1, normCoeff f i * f z i = 0 ∧
          ¬ DifferentiableOn ℂ (normalizedMap f) (polydisk 1)) ∧
      ¬ ∀ g ∈ normalizedPolydiskFamily 1 0, DifferentiableOn ℂ g (polydisk 1) := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  let z : Fin 1 → ℂ := fun _ ↦ (1 / 2 : ℂ)
  have hcz : c * z 0 = (Real.pi : ℂ) * Complex.I := by dsimp [c, z]; ring
  obtain ⟨hden0, hndiff_at⟩ := not_differentiableAt_normalizedMap_of_mul_eq_pi_I hc hcz
  have hndiff_on : ¬ DifferentiableOn ℂ (normalizedMap (dimOneExpMap c)) (polydisk 1) :=
    fun hdiff ↦ hndiff_at (hdiff.differentiableAt
      ((isOpen_polydisk 1).mem_nhds half_pt_mem_polydisk))
  have hf_mem := dimOneExpMap_mem_polydiskFamily_zero hc
  exact ⟨by norm_num, ⟨dimOneExpMap c, hf_mem, z, half_pt_mem_polydisk, hden0, hndiff_on⟩,
    fun hall ↦ hndiff_on (hall _ (normalizedMap_mem_normalizedPolydiskFamily hf_mem))⟩

/-- **Dimension-one counterexample to Theorem 3.10**: at `α = 0` (`1 * √1 * 0 ≤ 1 / 6.1`), the
lower bound `(1 - ‖z‖^2)^(√n / 2) ≤ ‖u(z)‖` fails on `polydisk 1`. -/
theorem counterexample_dim_one_theorem310 :
    (1 : ℝ) * Real.sqrt 1 * 0 ≤ 1 / 6.1 ∧
      ¬ ∀ (S : SchwarzianPDE 1) (u : (Fin 1 → ℂ) → ℂ),
        polydiskPDEBounded S 0 → S.IsSolution (polydisk 1) u → u 0 = 1 → cGrad u 0 = 0 →
          ∀ z ∈ polydisk 1, (1 - ‖z‖ ^ 2) ^ (Real.sqrt 1 / 2) ≤ ‖u z‖ := by
  obtain ⟨hα0, S, u, z, hS, hsol, hu0, hgrad0, hz, huz⟩ := counterexample_dim_one_theorem38
  refine ⟨hα0, fun hall ↦ ?_⟩
  have hle := hall S u hS hsol hu0 hgrad0 z hz
  have h1sub : 0 < 1 - ‖z‖ ^ 2 := by
    have hzn : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
    nlinarith [norm_nonneg z]
  have hpos : 0 < (1 - ‖z‖ ^ 2) ^ (Real.sqrt 1 / 2) := Real.rpow_pos_of_pos h1sub _
  rw [huz, norm_zero] at hle; linarith

/-- **Dimension-one counterexample to Corollary 3.11**: at `α = 0` (`1 * √1 * 0 ≤ 1 / 6.1`), for
`c = π i`, `g = normalizedMap (dimOneExpMap c)` belongs to `normalizedPolydiskFamily 1 0` and is
genuinely locally biholomorphic on all of `polydisk 1`, yet at `z = 2 / 3 ∈ polydisk 1` its complex
Jacobian has `‖J_g(z)‖ = 4 > 9 / 5 = 1 / (1 - ‖z‖^2)^(√1 * (1 + 1) / 2)`. -/
theorem counterexample_dim_one_corollary311 :
    (1 : ℝ) * Real.sqrt 1 * 0 ≤ 1 / 6.1 ∧
      ∃ g ∈ normalizedPolydiskFamily 1 0,
        IsLocallyBiholomorphicOn g (polydisk 1) ∧
        ∃ z ∈ polydisk 1,
          1 / (1 - ‖z‖ ^ 2) ^ (Real.sqrt 1 * ((1 : ℝ) + 1) / 2) < ‖complexJacobian g z‖ := by
  refine ⟨by norm_num, ?_⟩
  let c : ℂ := (Real.pi : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  let f := dimOneExpMap c
  have hf_mem := dimOneExpMap_mem_polydiskFamily_zero hc
  have hf' := mem_polydiskFamily_iff.mp hf_mem
  have hden_ne : ∀ w ∈ polydisk 1, 1 + ∑ i : Fin 1, normCoeff f i * f w i ≠ 0 := fun w hw ↦ by
    dsimp only [f]; rw [one_add_normCoeff_mul_dimOneExpMap hc w]
    have him_lt : |(c * w 0).im| < Real.pi := by
      have him_eq : (c * w 0).im = Real.pi * (w 0).re := by simp [c, Complex.mul_im]
      rw [him_eq, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_lt_of_lt_one_right Real.pi_pos
        (lt_of_le_of_lt (Complex.abs_re_le_norm (w 0)) (mem_polydisk_iff.mp hw 0))
    intro h0; exact exp_ne_neg_one_of_abs_im_lt_pi him_lt (by linear_combination 2 * h0)
  have hg_bih : IsLocallyBiholomorphicOn (normalizedMap f) (polydisk 1) := by
    have hfull := isLocallyBiholomorphicOn_normalizedMap (isOpen_polydisk 1) hf'.1
    have hdom : {w ∈ polydisk 1 | 1 + ∑ i : Fin 1, normCoeff f i * f w i ≠ 0} = polydisk 1 :=
      Set.ext fun w ↦ ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, hden_ne w hw⟩⟩
    rwa [hdom] at hfull
  obtain ⟨_, hpow, _, _, _, hu_eq⟩ := dimOneExpSol_props hc le_rfl
  let z : Fin 1 → ℂ := fun _ ↦ (2 / 3 : ℂ)
  have hz : z ∈ polydisk 1 := by rw [mem_polydisk_iff]; intro _; norm_num [z]
  have huz_val : normalizedPDESol f (dimOneExpRoot c) z = (1 / 2 : ℂ) := by
    dsimp only [f]; rw [hu_eq z]
    let θ : ℝ := Real.pi / 3
    have h1 : -(c / 2) * z 0 = ((-θ : ℝ) : ℂ) * Complex.I := by dsimp [c, z, θ]; push_cast; ring
    have h2 : (c / 2) * z 0 = (θ : ℂ) * Complex.I := by dsimp [c, z, θ]; push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    have hring : (Complex.cos θ + -(Complex.sin θ) * Complex.I +
        (Complex.cos θ + Complex.sin θ * Complex.I)) / 2 = Complex.cos θ := by ring
    rw [hring, ← Complex.ofReal_cos]; dsimp [θ]; rw [Real.cos_pi_div_three]; norm_num
  have huz_ne : normalizedPDESol f (dimOneExpRoot c) z ≠ 0 := by rw [huz_val]; norm_num
  have hJ_mul := pow_mul_complexJacobian_normalizedMap hf'.1 hpow hz huz_ne
  rw [huz_val] at hJ_mul
  have hJz : complexJacobian (normalizedMap f) z = 4 := by linear_combination 4 * hJ_mul
  have hzn : ‖z‖ = 2 / 3 := by
    change ‖(fun _ : Fin 1 ↦ (2 / 3 : ℂ))‖ = 2 / 3; rw [pi_norm_const]; norm_num
  refine ⟨normalizedMap f, normalizedMap_mem_normalizedPolydiskFamily hf_mem, hg_bih, z, hz, ?_⟩
  rw [hJz, hzn, Real.sqrt_one]; norm_num

/-- **Dimension-one counterexample to Theorem 3.12**: for every `0 ≤ α`, at `z₀ = 0` (where
`Df(0) = I`, `η(0) = 1`, `J_f(0) = 1`, and `β = α + 2 √2 ‖0‖ = α`), both the covering-radius claim
`(1 / 2) (1 - ‖0‖) s₀(1, β)` and any finite logarithmic Jacobian gradient bound fail on
`polydiskFamily 1 α`. -/
theorem counterexample_dim_one_theorem312 {α : ℝ} (hα : 0 ≤ α) :
    (¬ ∀ f ∈ polydiskFamily 1 α,
        {w : Fin 1 → ℂ |
          euclidNorm (w - f 0) <
            (1 / 2) * (1 - ‖(0 : Fin 1 → ℂ)‖) *
              coveringRadius 1 (α + 2 * Real.sqrt 2 * ‖(0 : Fin 1 → ℂ)‖)} ⊆
          f '' polydisk 1) ∧
      (¬ ∃ L : ℝ, ∀ f ∈ polydiskFamily 1 α,
        ‖cGrad (complexJacobian f) 0‖ ≤
          (L + 2 * ‖(0 : Fin 1 → ℂ)‖) / (1 - ‖(0 : Fin 1 → ℂ)‖ ^ 2) *
            ‖complexJacobian f 0‖) := by
  obtain ⟨hunbdd, hnocov⟩ := counterexample_dim_one_theorem36 hα
  refine ⟨fun hall ↦ hnocov ⟨(1 / 2) * coveringRadius 1 α,
      mul_pos (by norm_num) (coveringRadius_pos hα), fun f hf w hw ↦ ?_⟩, ?_⟩
  · have hf0 : f 0 = 0 := (mem_polydiskFamily_iff.mp hf).2.1
    exact hall f hf (by simpa [hf0] using hw)
  · rintro ⟨L, hL⟩
    refine hunbdd ⟨max L 0, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf' := mem_polydiskFamily_iff.mp hf
    have hJ0 : complexJacobian f 0 = 1 := by rw [complexJacobian_def, hf'.2.2.1, Matrix.det_one]
    have h := hL f hf
    simp only [norm_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sub_zero, div_one, hJ0, norm_one, mul_one] at h
    have heucl : euclidNorm (cGrad (complexJacobian f) 0) = ‖cGrad (complexJacobian f) 0‖ := by
      rw [euclidNorm_def, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
      exact le_antisymm (norm_le_pi_norm _ 0)
        ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by rw [Fin.eq_zero i])
    linarith [le_max_left L 0]

/-- **Dimension-one counterexample to Theorem 4.2**: there is no constant `m : ℝ` bounding
`|∇J_f(0)|` by `2 * (1 + 1) + m` on `polydiskFamily 1 0`, nor by `2 * (1 + 1) + m * α ^ (1 + σ)`
across `0 ≤ α` for any exponent `σ : ℝ`. -/
theorem counterexample_dim_one_theorem42 :
    (¬ ∃ m : ℝ, ∀ f ∈ polydiskFamily 1 0,
        euclidNorm (cGrad (complexJacobian f) 0) ≤ 2 * ((1 : ℝ) + 1) + m) ∧
      ∀ σ : ℝ, ¬ ∃ m : ℝ, ∀ {α : ℝ}, 0 ≤ α → ∀ f ∈ polydiskFamily 1 α,
        euclidNorm (cGrad (complexJacobian f) 0) ≤
          2 * ((1 : ℝ) + 1) + m * α ^ (1 + σ) := by
  have hunbdd := (counterexample_dim_one_theorem36 (α := 0) le_rfl).1
  exact ⟨fun ⟨m, hm⟩ ↦ hunbdd ⟨2 * ((1 : ℝ) + 1) + m, by rintro _ ⟨f, hf, rfl⟩; exact hm f hf⟩,
    fun σ ⟨m, hm⟩ ↦ hunbdd ⟨2 * ((1 : ℝ) + 1) + m * (0 : ℝ) ^ (1 + σ),
      by rintro _ ⟨f, hf, rfl⟩; exact hm le_rfl f hf⟩⟩

/-! ### 3. Higher-Dimensional Non-Möbius Witness `coordSliceWitness` (`2 ≤ n`) -/

/-- Normalized coordinate-slice holomorphic mapping on `Fin n → ℂ`:
`coordSliceWitness n c z j = z_0 / (1 - conj c * z_0)` if `j.val = 0`, and `z_j` otherwise. -/
@[nolint defsWithUnderscore]
def coordSliceWitness (n : ℕ) (c : ℂ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ if j.val = 0 then z j / (1 - starRingEnd ℂ c * z j) else z j

/-- Definitional unfolding of `coordSliceWitness`. -/
lemma coordSliceWitness_def (n : ℕ) (c : ℂ) (z : Fin n → ℂ) :
    coordSliceWitness n c z =
      fun j ↦ if j.val = 0 then z j / (1 - starRingEnd ℂ c * z j) else z j := by rfl

/-- Coordinate evaluation of `coordSliceWitness`. -/
@[simp] lemma coordSliceWitness_apply (n : ℕ) (c : ℂ) (z : Fin n → ℂ) (j : Fin n) :
    coordSliceWitness n c z j =
      if j.val = 0 then z j / (1 - starRingEnd ℂ c * z j) else z j := by rfl

private lemma one_sub_conj_mul_ne_zero_of_lt {c w : ℂ} (hc : ‖c‖ < 1) (hw : ‖w‖ < 1) :
    1 - starRingEnd ℂ c * w ≠ 0 :=
  TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball
    (mem_ball_zero_iff.mpr hw) (mem_ball_zero_iff.mpr hc)

private lemma pi_single_mem_polydisk {n : ℕ} (i : Fin n) {c : ℂ} (hc : ‖c‖ < 1) :
    Pi.single i c ∈ polydisk n := by
  rw [mem_polydisk_iff]; intro m
  by_cases hm : m = i
  · subst hm; simpa using hc
  · simp [hm]

private lemma hasDerivAt_coordSlice1D {c w : ℂ} (hden : 1 - starRingEnd ℂ c * w ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ s / (1 - starRingEnd ℂ c * s))
      (1 / (1 - starRingEnd ℂ c * w) ^ 2) w := by
  have hd : HasDerivAt (fun s : ℂ ↦ 1 - starRingEnd ℂ c * s) (-starRingEnd ℂ c) w := by
    simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ c)).const_sub 1
  refine ((hasDerivAt_id w).div hd hden).congr_deriv ?_
  dsimp only [id]; ring

private lemma differentiableOn_coordSliceWitness {n : ℕ} {c : ℂ} (hc : ‖c‖ < 1) :
    DifferentiableOn ℂ (coordSliceWitness n c) (polydisk n) := by
  intro z hz
  refine differentiableWithinAt_pi.mpr fun j ↦ ?_
  have hwj : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ w j) z := differentiableAt_apply j z
  by_cases hj : j.val = 0
  · have hden := one_sub_conj_mul_ne_zero_of_lt hc (mem_polydisk_iff.mp hz j)
    have hdiff := hwj.mul (((hwj.const_mul (starRingEnd ℂ c)).const_sub (1 : ℂ)).inv hden)
    exact hdiff.differentiableWithinAt.congr
      (fun x _ ↦ by simp [hj, div_eq_mul_inv])
      (by simp [hj, div_eq_mul_inv])
  · simpa [coordSliceWitness_def, hj] using hwj.differentiableWithinAt

private lemma jacMatrix_coordSliceWitness {n : ℕ} {c : ℂ} (hc : ‖c‖ < 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    jacMatrix (coordSliceWitness n c) z =
      Matrix.diagonal fun j ↦
        if j.val = 0 then 1 / (1 - starRingEnd ℂ c * z j) ^ 2 else 1 := by
  have hdiff := (differentiableOn_coordSliceWitness hc).differentiableAt
    ((isOpen_polydisk n).mem_nhds hz)
  ext l j
  have hcoord : DifferentiableAt ℂ (fun w ↦ coordSliceWitness n c w l) z :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) l).differentiableAt.comp z hdiff
  rw [jacMatrix_apply, cPartial_eq_deriv_update hcoord j]
  by_cases hlj : l = j
  · subst hlj
    by_cases hl0 : l.val = 0
    · have hupd : (fun s : ℂ ↦ coordSliceWitness n c (update z l s) l) =
          fun s ↦ s / (1 - starRingEnd ℂ c * s) := by ext s; simp [coordSliceWitness_apply, hl0]
      have hden := one_sub_conj_mul_ne_zero_of_lt hc (mem_polydisk_iff.mp hz l)
      rw [hupd, (hasDerivAt_coordSlice1D hden).deriv, Matrix.diagonal_apply_eq]
      simp [hl0]
    · have hupd : (fun s : ℂ ↦ coordSliceWitness n c (update z l s) l) = id := by
        ext s; simp [coordSliceWitness_apply, hl0]
      rw [hupd, (hasDerivAt_id (z l)).deriv, Matrix.diagonal_apply_eq]
      simp [hl0]
  · have hupd : (fun s : ℂ ↦ coordSliceWitness n c (update z j s) l) =
        fun _ ↦ coordSliceWitness n c z l := by
      ext s; simp [coordSliceWitness_apply, Function.update_of_ne hlj]
    rw [hupd, deriv_const, Matrix.diagonal_apply_ne _ hlj]

private lemma isLocallyBiholomorphicOn_coordSliceWitness {n : ℕ} {c : ℂ} (hc : ‖c‖ < 1) :
    IsLocallyBiholomorphicOn (coordSliceWitness n c) (polydisk n) := by
  rw [isLocallyBiholomorphicOn_iff]
  refine ⟨differentiableOn_coordSliceWitness hc, fun z hz ↦ ?_⟩
  rw [complexJacobian_def, jacMatrix_coordSliceWitness hc hz, Matrix.det_diagonal]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  by_cases hj : j.val = 0
  · simp only [hj, ↓reduceIte]
    exact div_ne_zero one_ne_zero
      (pow_ne_zero 2 (one_sub_conj_mul_ne_zero_of_lt hc (mem_polydisk_iff.mp hz j)))
  · simp [hj]

private lemma schwarzianCoeff_coordSliceWitness_eq_polydiscMoebius {n : ℕ} (hn : 1 ≤ n)
    {c : ℂ} (hc : ‖c‖ < 1) {z : Fin n → ℂ} (hz : z ∈ polydisk n) (k i j : Fin n) :
    schwarzianCoeff (coordSliceWitness n c) k i j z =
      schwarzianCoeff (Complex.polydiscMoebius (Pi.single ⟨0, hn⟩ c)) k i j z := by
  let i₀ : Fin n := ⟨0, hn⟩
  let a : Fin n → ℂ := Pi.single i₀ c
  have ha : a ∈ polydisk n := pi_single_mem_polydisk i₀ hc
  let d : ℂ := 1 - starRingEnd ℂ c * c
  have hd_ne : d ≠ 0 := one_sub_conj_mul_ne_zero_of_lt hc hc
  let Dinv : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun m ↦ if m.val = 0 then d⁻¹ else 1
  have hD_det : IsUnit Dinv.det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro m _; by_cases hm : m.val = 0 <;> simp [hm, hd_ne]
  let b : Fin n → ℂ := Pi.single i₀ (d⁻¹ * c)
  have heq : Set.EqOn (coordSliceWitness n c)
      (fun w ↦ Dinv *ᵥ Complex.polydiscMoebius a w + b) (polydisk n) := by
    intro w hw; ext m
    change coordSliceWitness n c w m = (Dinv *ᵥ Complex.polydiscMoebius a w) m + b m
    have hmulv : (Dinv *ᵥ Complex.polydiscMoebius a w) m =
        (if m.val = 0 then d⁻¹ else 1) * Complex.polydiscMoebius a w m := by
      simp [Dinv, Matrix.mulVec, dotProduct, Matrix.diagonal]
    rw [coordSliceWitness_apply, hmulv, Complex.polydiscMoebius_apply]
    by_cases hm0 : m.val = 0
    · have hm_eq : m = i₀ := Fin.ext hm0
      subst hm_eq
      have hden := one_sub_conj_mul_ne_zero_of_lt hc (mem_polydisk_iff.mp hw i₀)
      have hden' : 1 - w i₀ * starRingEnd ℂ c ≠ 0 := by rw [mul_comm]; exact hden
      simp only [a, b, Pi.single_eq_same, hm0, ↓reduceIte]
      dsimp only [d, i₀] at hd_ne hden hden' ⊢
      field_simp [hd_ne, hden, hden']
      ring
    · have hmi : m ≠ i₀ := fun h ↦ hm0 (congrArg Fin.val h)
      simp [a, b, hm0, hmi]
  rw [schwarzianCoeff_congr (isOpen_polydisk n) heq hz k i j,
    schwarzianCoeff_linear_comp (isOpen_polydisk n) (isLocallyBiholomorphicOn_polydiscMoebius ha)
      hD_det b hz k i j]

/-- For `1 ≤ n`, `‖c‖ < 1`, and `2 √2 ‖c‖ ≤ α`, `coordSliceWitness n c` belongs to
`polydiskFamily n α`. -/
theorem coordSliceWitness_mem_polydiskFamily {n : ℕ} (hn : 1 ≤ n) {c : ℂ} (hc : ‖c‖ < 1)
    {α : ℝ} (hα : 2 * Real.sqrt 2 * ‖c‖ ≤ α) :
    coordSliceWitness n c ∈ polydiskFamily n α := by
  let i₀ : Fin n := ⟨0, hn⟩
  let a : Fin n → ℂ := Pi.single i₀ c
  have ha : a ∈ polydisk n := pi_single_mem_polydisk i₀ hc
  have ha_norm : ‖a‖ = ‖c‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg c)).mpr fun m ↦ by
      by_cases hm : m = i₀ <;> simp [a, hm]) (by simpa [a] using norm_le_pi_norm a i₀)
  rw [mem_polydiskFamily_iff_bound]
  have hf0 : coordSliceWitness n c 0 = 0 := by ext m; simp [coordSliceWitness_apply]
  have hjac0 : jacMatrix (coordSliceWitness n c) 0 = 1 := by
    rw [jacMatrix_coordSliceWitness hc (zero_mem_polydisk n)]
    ext l j; by_cases hlj : l = j <;> simp [Matrix.diagonal, Matrix.one_apply, hlj]
  refine ⟨isLocallyBiholomorphicOn_coordSliceWitness hc, hf0, hjac0,
    le_trans (by positivity) hα, fun z hz v ↦ ?_⟩
  have hquad_eq : schwarzianQuad (coordSliceWitness n c) z v =
      schwarzianQuad (Complex.polydiscMoebius a) z v := by
    ext k; rw [schwarzianQuad_apply_eq_sum, schwarzianQuad_apply_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [schwarzianCoeff_coordSliceWitness_eq_polydiscMoebius hn hc hz k i j]
  rw [hquad_eq]
  exact (bergmanNorm_schwarzianQuad_polydiscMoebius_le ha hz v).trans
    (by rw [ha_norm]; exact mul_le_mul_of_nonneg_right hα (sq_nonneg _))

/-- For `2 ≤ n`, `c ≠ 0`, and `‖c‖ < 1`, the `(0, 0, 0)` Schwarzian coefficient of
`coordSliceWitness n c` at the origin equals `2 * (n - 1) / (n + 1) * conj c ≠ 0`. -/
theorem schwarzianCoeff_coordSliceWitness_zero_ne_zero {n : ℕ} (hn : 2 ≤ n) {c : ℂ}
    (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) :
    schwarzianCoeff (coordSliceWitness n c) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ 0 =
        2 * ((n : ℂ) - 1) / ((n : ℂ) + 1) * starRingEnd ℂ c ∧
      schwarzianCoeff (coordSliceWitness n c) ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨0, by omega⟩ 0 ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  have ha : Pi.single i₀ c ∈ polydisk n := pi_single_mem_polydisk i₀ hc1
  have hval : schwarzianCoeff (coordSliceWitness n c) i₀ i₀ i₀ 0 =
      2 * ((n : ℂ) - 1) / ((n : ℂ) + 1) * starRingEnd ℂ c := by
    rw [schwarzianCoeff_coordSliceWitness_eq_polydiscMoebius (show 1 ≤ n by omega) hc1
      (zero_mem_polydisk n) i₀ i₀ i₀,
      schwarzianCoeff_polydiscMoebius_diag ha (zero_mem_polydisk n) i₀]
    simp only [Pi.single_eq_same, Pi.zero_apply, mul_zero, sub_zero, div_one]; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  have hn_sub : ((n : ℂ) - 1) ≠ 0 := by
    have : ((n : ℝ) - 1) ≠ 0 := by linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn]
    exact_mod_cast this
  have hn_add : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hn_sub) hn_add)
    (by simpa using star_ne_zero.mpr hc0)

/-- For `2 ≤ n`, `c ≠ 0`, and `‖c‖ < 1`, `coordSliceWitness n c` does not coincide on `polydisk n`
with any invertible projective Möbius transformation, has strictly positive Schwarzian operator
norm, and satisfies `(∇J_f(0))_0 = 2 * conj c ≠ 0`. -/
theorem coordSliceWitness_not_moebius_and_pos_norm {n : ℕ} (hn : 2 ≤ n) {c : ℂ}
    (hc0 : c ≠ 0) (hc1 : ‖c‖ < 1) :
    (¬ ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        IsUnit A.det ∧ Set.EqOn (coordSliceWitness n c) (moebiusTransform A) (polydisk n)) ∧
      0 < schwarzianOpNorm (coordSliceWitness n c) ∧
      cGrad (complexJacobian (coordSliceWitness n c)) 0 ⟨0, by omega⟩ = 2 * starRingEnd ℂ c ∧
      cGrad (complexJacobian (coordSliceWitness n c)) 0 ≠ 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hS0 := schwarzianCoeff_coordSliceWitness_zero_ne_zero hn hc0 hc1
  have hnot_moeb : ¬ ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
      IsUnit A.det ∧ Set.EqOn (coordSliceWitness n c) (moebiusTransform A) (polydisk n) := by
    rintro ⟨A, hA, heq⟩
    let z₁ : Fin n → ℂ := Pi.single i₁ (1 / 2 : ℂ)
    have hz₁ : z₁ ∈ polydisk n := pi_single_mem_polydisk i₁ (by norm_num)
    have hden_ne : moebiusLinearForm A 0 z₁ ≠ 0 := fun h0 ↦ by
      have hm := congrFun (heq hz₁) i₁
      rw [coordSliceWitness_apply, moebiusTransform_apply, h0, div_zero] at hm
      simp [i₁, z₁] at hm
    let U : Set (Fin n → ℂ) := polydisk n ∩ {w | moebiusLinearForm A 0 w ≠ 0}
    have hL_diff : Differentiable ℂ (moebiusLinearForm A 0) := fun w ↦ by
      rw [funext (moebiusLinearForm_def A 0)]
      exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun m _ ↦
        (differentiableAt_const _).mul (differentiableAt_apply m w))
    have hU_open : IsOpen U := (isOpen_polydisk n).inter
      (hL_diff.continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl)
    have hS_z1_zero : schwarzianCoeff (coordSliceWitness n c) i₀ i₀ i₀ z₁ = 0 := by
      rw [schwarzianCoeff_congr hU_open (heq.mono Set.inter_subset_left) ⟨hz₁, hden_ne⟩ i₀ i₀ i₀]
      exact (schwarzianCoeff_moebiusTransform_eq_zero hA).2 z₁ hden_ne i₀ i₀ i₀
    have ha : Pi.single i₀ c ∈ polydisk n := pi_single_mem_polydisk i₀ hc1
    have hz₁_i0 : z₁ i₀ = 0 := Pi.single_eq_of_ne (fun h ↦ by injection h with h'; omega) _
    have hS_z1_eq : schwarzianCoeff (coordSliceWitness n c) i₀ i₀ i₀ z₁ =
        schwarzianCoeff (coordSliceWitness n c) i₀ i₀ i₀ 0 := by
      rw [schwarzianCoeff_coordSliceWitness_eq_polydiscMoebius (show 1 ≤ n by omega) hc1 hz₁
          i₀ i₀ i₀, schwarzianCoeff_polydiscMoebius_diag ha hz₁ i₀, hz₁_i0,
        schwarzianCoeff_coordSliceWitness_eq_polydiscMoebius (show 1 ≤ n by omega) hc1
          (zero_mem_polydisk n) i₀ i₀ i₀,
        schwarzianCoeff_polydiscMoebius_diag ha (zero_mem_polydisk n) i₀]; rfl
    exact hS0.2 (hS_z1_eq ▸ hS_z1_zero)
  have hnorm_pos : 0 < schwarzianOpNorm (coordSliceWitness n c) := by
    by_contra hnot
    have hf' := mem_polydiskFamily_iff.mp (coordSliceWitness_mem_polydiskFamily
      (show 1 ≤ n by omega) hc1 (le_refl (2 * Real.sqrt 2 * ‖c‖)))
    have h0_mem : coordSliceWitness n c ∈ polydiskFamily n 0 :=
      mem_polydiskFamily_iff.mpr ⟨hf'.1, hf'.2.1, hf'.2.2.1, hf'.2.2.2.1, not_lt.mp hnot⟩
    have hbd0 := (mem_polydiskFamily_iff_bound.mp h0_mem).2.2.2.2 0 (zero_mem_polydisk n)
      (Pi.single i₀ 1)
    rw [zero_mul] at hbd0
    have hb_nonneg :
        0 ≤ bergmanNorm 0 (schwarzianQuad (coordSliceWitness n c) 0 (Pi.single i₀ 1)) := by
      rw [bergmanNorm_def]; exact Real.sqrt_nonneg _
    have hq0 : schwarzianQuad (coordSliceWitness n c) 0 (Pi.single i₀ 1) = 0 :=
      (bergmanNorm_eq_zero_iff (zero_mem_polydisk n) _).mp (le_antisymm hbd0 hb_nonneg)
    have hcoeff0 : schwarzianCoeff (coordSliceWitness n c) i₀ i₀ i₀ 0 = 0 := by
      rw [← schwarzianQuad_single_apply (coordSliceWitness n c) 0 i₀ i₀, hq0, Pi.zero_apply]
    exact hS0.2 hcoeff0
  have hgrad0 : cGrad (complexJacobian (coordSliceWitness n c)) 0 i₀ = 2 * starRingEnd ℂ c := by
    have hev : complexJacobian (coordSliceWitness n c) =ᶠ[𝓝 (0 : Fin n → ℂ)]
        fun w ↦ ((1 - starRingEnd ℂ c * w i₀) ^ 2)⁻¹ := by
      filter_upwards [(isOpen_polydisk n).mem_nhds (zero_mem_polydisk n)] with w hw
      rw [complexJacobian_def, jacMatrix_coordSliceWitness hc1 hw, Matrix.det_diagonal,
        Finset.prod_eq_single i₀]
      · simp [i₀, one_div]
      · intro m _ hm; simp [show m.val ≠ 0 from fun h ↦ hm (Fin.ext h)]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    have hwi : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦ w i₀) 0 := differentiableAt_apply i₀ 0
    have hdiff_rhs : DifferentiableAt ℂ (fun w : Fin n → ℂ ↦
        ((1 - starRingEnd ℂ c * w i₀) ^ 2)⁻¹) 0 :=
      ((((differentiableAt_const (1 : ℂ)).sub
        (hwi.const_mul (starRingEnd ℂ c))).pow 2).inv (by norm_num))
    rw [cGrad_apply, cPartial_def, hev.fderiv_eq, ← cPartial_def,
      cPartial_eq_deriv_update hdiff_rhs i₀]
    have hupd : (fun s : ℂ ↦
        ((1 - starRingEnd ℂ c * update (0 : Fin n → ℂ) i₀ s i₀) ^ 2)⁻¹) =
        ((fun s ↦ (1 - starRingEnd ℂ c * s) ^ 2))⁻¹ := by ext s; simp
    have hd_inner : HasDerivAt (fun s : ℂ ↦ (1 - starRingEnd ℂ c * s) ^ 2)
        (2 * (1 - starRingEnd ℂ c * 0) ^ 1 * (-starRingEnd ℂ c)) 0 :=
      (((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ c)).const_sub 1 |>.congr_deriv
        (by ring)).pow 2
    have h0i : (0 : Fin n → ℂ) i₀ = 0 := rfl
    rw [hupd, h0i, (hd_inner.inv (by norm_num)).deriv]; ring
  have hgrad_ne : cGrad (complexJacobian (coordSliceWitness n c)) 0 ≠ 0 := fun h0 ↦ by
    have h := congrFun h0 i₀
    rw [hgrad0, Pi.zero_apply] at h
    exact mul_ne_zero two_ne_zero (by simpa using star_ne_zero.mpr hc0) h
  exact ⟨hnot_moeb, hnorm_pos, hgrad0, hgrad_ne⟩

/-- **Joint non-vacuity witness in the small-norm regime for `2 ≤ n`**: setting
`α = 1 / (6.1 * n * √n)` and `c = α / (4 * √2)`, the mapping `coordSliceWitness n c` satisfies
`0 < α`, `n √n α ≤ 1 / 6.1`, `coordSliceWitness n c ∈ polydiskFamily n α`,
`polydiskPDEBounded (schwarzianSystem (coordSliceWitness n c)) α`,
`0 < schwarzianOpNorm (coordSliceWitness n c)`, `∇J_f(0) ≠ 0`, and is not equal on `polydisk n` to
any invertible projective Möbius transformation. -/
theorem exists_nonMoebius_smallNorm_polydiskFamily {n : ℕ} (hn : 2 ≤ n) :
    let α : ℝ := 1 / (6.1 * (n : ℝ) * Real.sqrt n)
    let c : ℂ := ((α / (4 * Real.sqrt 2) : ℝ) : ℂ)
    0 < α ∧ (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1 ∧
      coordSliceWitness n c ∈ polydiskFamily n α ∧
      polydiskPDEBounded (schwarzianSystem (coordSliceWitness n c)) α ∧
      0 < schwarzianOpNorm (coordSliceWitness n c) ∧
      cGrad (complexJacobian (coordSliceWitness n c)) 0 ≠ 0 ∧
      ¬ ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
        IsUnit A.det ∧ Set.EqOn (coordSliceWitness n c) (moebiusTransform A) (polydisk n) := by
  intro α c
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt_ge_one : 1 ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hden_gt_one : 1 < 6.1 * (n : ℝ) * Real.sqrt n := by nlinarith
  have hα_pos : 0 < α := div_pos zero_lt_one (lt_trans zero_lt_one hden_gt_one)
  have hα_lt_one : α < 1 := (div_lt_one (lt_trans zero_lt_one hden_gt_one)).mpr hden_gt_one
  have hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1 := by
    dsimp [α]
    have hne1 : (n : ℝ) ≠ 0 := by linarith
    have hne2 : Real.sqrt n ≠ 0 := (lt_of_lt_of_le zero_lt_one hsqrt_ge_one).ne'
    field_simp [hne1, hne2]; linarith
  have hc_real_pos : 0 < α / (4 * Real.sqrt 2) := div_pos hα_pos (by positivity)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr hc_real_pos.ne'
  have hc_norm : ‖c‖ = α / (4 * Real.sqrt 2) := by
    dsimp [c]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_real_pos]
  have hc1 : ‖c‖ < 1 := by
    rw [hc_norm]
    have h4 : 1 < 4 * Real.sqrt 2 := by
      linarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 by norm_num)]
    exact (div_lt_one (lt_trans zero_lt_one h4)).mpr (lt_trans hα_lt_one h4)
  have hbound : 2 * Real.sqrt 2 * ‖c‖ ≤ α := by
    rw [hc_norm]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hsq2]; linarith
  have hf_mem := coordSliceWitness_mem_polydiskFamily (show 1 ≤ n by omega) hc1 hbound
  have hf' := mem_polydiskFamily_iff.mp hf_mem
  have hbd : HasBoundedSchwarzian (coordSliceWitness n c) α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  obtain ⟨hnot_moeb, hnorm_pos, _, hgrad_ne⟩ :=
    coordSliceWitness_not_moebius_and_pos_norm hn hc0 hc1
  exact ⟨hα_pos, hsmall, hf_mem, hS, hnorm_pos, hgrad_ne, hnot_moeb⟩

/-- **Higher-dimensional counterexample to `main.tex` line 198** (`S^k_{ij} ψ(z) = 0` for
`i ≠ j, k ≠ j`): for every `2 ≤ n`, taking `a = Pi.single 1 (1 / 2) ∈ polydisk n`,
`k = 0`, `i = 0`, `j = 1`, we have `i ≠ j` and `k ≠ j`, yet
`schwarzianCoeff (Complex.polydiscMoebius a) 0 0 1 0 = -(1 / (n + 1)) ≠ 0`. -/
theorem counterexample_moebius_line198 {n : ℕ} (hn : 2 ≤ n) :
    ∃ (a z : Fin n → ℂ) (k i j : Fin n),
      a ∈ polydisk n ∧ z ∈ polydisk n ∧ i ≠ j ∧ k ≠ j ∧
        schwarzianCoeff (Complex.polydiscMoebius a) k i j z ≠ 0 := by
  let k : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hkj : k ≠ j := fun h ↦ by injection h with h'; omega
  let a : Fin n → ℂ := Pi.single j (1 / 2 : ℂ)
  have ha : a ∈ polydisk n := pi_single_mem_polydisk j (by norm_num)
  refine ⟨a, 0, k, k, j, ha, zero_mem_polydisk n, hkj, hkj, ?_⟩
  rw [schwarzianCoeff_polydiscMoebius_left ha (zero_mem_polydisk n) hkj.symm]
  simp only [a, Pi.single_eq_same, Pi.zero_apply, mul_zero, sub_zero, div_one]
  have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
  have hval : -(1 / ((n : ℂ) + 1)) * (2 * ((1 / 2 : ℝ) : ℂ)) = -(1 / ((n : ℂ) + 1)) := by
    push_cast; ring
  rw [hval]
  exact neg_ne_zero.mpr (div_ne_zero one_ne_zero hn1)

end Papers.arxiv_2208_06934
