module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longfei Gao, "Strongly Imposing the Free
   Surface Boundary Condition for Wave Equations with Finite Difference Operators",
   arXiv:2209.00713, https://arxiv.org/abs/2209.00713, DOI: https://doi.org/10.1137/22m1519572.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2209_00713.OneDimWave
public import Papers.arxiv_2209_00713.VonNeumannCFL

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar Second-Order Reduction, Generalized Spectral Stability, and Periodic Spectral Radii

Formalizes under standard Lean axioms the continuous scalar stress wave reduction (Section S3)
and the semi-discrete generalized eigenvalue, Rayleigh-quotient,
staggered leapfrog `[-2i, 2i]`, and periodic fourth-order `7 / (3 Δx)` spectral radius theory
(Section S4, Tables S-1 and S-2): `oneDimWave_secondOrder_sigma`, `semiDiscreteMassBlock`,
`semiDiscreteStiffBlock`, `IsGenEigenpairLarge.re_eq_zero`, `reducedStiffM`,
`semiDiscreteWaveODE_secondOrder_vel`, `exists_isGenEigenpairLarge_iff`,
`IsGenEigenpairLarge.norm_le_of_rayleigh_le`, `exists_isGenEigenpairLarge_of_rayleigh_ge`,
`leapfrog_imag_stability_iff`, `periodicDiffM`, `periodic_rayleigh_le`,
`exists_isGenEigenpairLarge_periodic_nyquist`, `periodic_table_s1_spectral_radii`, and
`periodic_table_s2_scaled_spectral_radius`. Source discrepancies: None.
-/

@[expose] public section
namespace Papers.arxiv_2209_00713
open Set Filter
open scoped Topology Matrix ComplexOrder
/-! ### Part 1: Continuous Second-Order Scalar Stress Wave Reduction -/
/-- Eliminating velocity from a 1D wave solution yields the second-order scalar stress PDE. -/
theorem oneDimWave_secondOrder_sigma {ρ c : ℝ → ℝ} {sv sσ v σ : ℝ → ℝ → ℝ} {xL xR : ℝ}
    (hsol : IsOneDimWaveSolution ρ c sv sσ v σ xL xR) (t : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo xL xR)
    {σtt qx sσt vxt vtx : ℝ} (hσtt : HasDerivAt (fun τ ↦ deriv (fun s ↦ σ s x) τ) σtt t)
    (hqx : HasDerivAt (fun y ↦ (1 / ρ y) * (deriv (σ t) y + sv t y)) qx x)
    (hsσt : HasDerivAt (fun τ ↦ sσ τ x) sσt t) (hvxt : HasDerivAt (fun τ ↦ deriv (v τ) x) vxt t)
    (hvtx : HasDerivAt (fun y ↦ deriv (fun τ ↦ v τ y) t) vtx x) (hmix : vxt = vtx) :
    (1 / (ρ x * (c x) ^ 2)) * σtt = qx + sσt := by
  have hrel_t : (fun τ ↦ (1 / (ρ x * (c x) ^ 2)) * deriv (fun s ↦ σ s x) τ) =
      fun τ ↦ deriv (v τ) x + sσ τ x := funext fun τ ↦ by
    obtain ⟨_, _, _, vx, σt, _, _, hvx, hσt, _, _, heq2⟩ := hsol τ x (Ioo_subset_Icc_self hx)
    rw [hσt.deriv, hvx.deriv, heq2]
  have hdt_lhs := hrel_t ▸ hσtt.const_mul (1 / (ρ x * (c x) ^ 2))
  have hev_x : (fun y ↦ deriv (fun τ ↦ v τ y) t) =ᶠ[𝓝 x]
      fun y ↦ (1 / ρ y) * (deriv (σ t) y + sv t y) := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    obtain ⟨hρy, _, vt, _, _, σx, hvt, _, _, hσx, heq1, _⟩ := hsol t y hy
    rw [hvt.deriv, hσx.deriv]; have hρne : ρ y ≠ 0 := hρy.ne'; field_simp [hρne]; linarith
  rw [hdt_lhs.unique (hvxt.add hsσt), hmix, hvtx.unique (hqx.congr_of_eventuallyEq hev_x)]
/-- Homogeneous unit-medium specialization (`ρ = 1`, `c = 1`, `sv = 0`, `sσ = 0`): `∂_tt = ∂_xx`. -/
theorem oneDimWave_secondOrder_sigma_homogeneous {v σ : ℝ → ℝ → ℝ} {xL xR : ℝ}
    (hsol : IsOneDimWaveSolution (fun _ ↦ 1) (fun _ ↦ 1) 0 0 v σ xL xR) (t : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo xL xR) {σtt σxx vxt vtx : ℝ}
    (hσtt : HasDerivAt (fun τ ↦ deriv (fun s ↦ σ s x) τ) σtt t)
    (hσxx : HasDerivAt (deriv (σ t)) σxx x) (hvxt : HasDerivAt (fun τ ↦ deriv (v τ) x) vxt t)
    (hvtx : HasDerivAt (fun y ↦ deriv (fun τ ↦ v τ y) t) vtx x) (hmix : vxt = vtx) :
    σtt = σxx := by
  linarith [oneDimWave_secondOrder_sigma hsol t hx hσtt (by simpa using hσxx)
    (hasDerivAt_const t 0) hvxt hvtx hmix]
private lemma hd8pi (z : ℝ) : HasDerivAt (fun s ↦ 8 * Real.pi * s) (8 * Real.pi) z := by
  simpa using (hasDerivAt_id z).const_mul (8 * Real.pi)
/-- Non-vacuous instantiation on `(manufacturedVel1D, manufacturedSigma1D)` on `(0, 1)`. -/
theorem manufacturedSigma1D_secondOrder_wave : (∀ t : ℝ, ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun τ ↦ deriv (fun s ↦ manufacturedSigma1D s x) τ) t =
        deriv (deriv (manufacturedSigma1D t)) x ∧
      deriv (deriv (manufacturedSigma1D t)) x = -(64 * Real.pi ^ 2) * manufacturedSigma1D t x) ∧
    deriv (deriv (manufacturedSigma1D (1 / 16))) (1 / 16) ≠ 0 := by
  have hσt (x τ) : deriv (fun s ↦ manufacturedSigma1D s x) τ =
      8 * Real.pi * Real.sin (8 * Real.pi * x) * Real.cos (8 * Real.pi * τ) :=
    ((((hd8pi τ).sin).const_mul _).congr_deriv (by ring)).deriv
  have hσx (t y) : deriv (manufacturedSigma1D t) y =
      8 * Real.pi * Real.cos (8 * Real.pi * y) * Real.sin (8 * Real.pi * t) :=
    ((((hd8pi y).sin).mul_const _).congr_deriv (by ring)).deriv
  have hvx (τ x) : deriv (manufacturedVel1D τ) x =
      8 * Real.pi * Real.sin (8 * Real.pi * x) * Real.cos (8 * Real.pi * τ) :=
    (((((hd8pi x).cos).neg).mul_const _).congr_deriv (by ring)).deriv
  have hvt (t y) : deriv (fun τ ↦ manufacturedVel1D τ y) t =
      8 * Real.pi * Real.cos (8 * Real.pi * y) * Real.sin (8 * Real.pi * t) :=
    ((((hd8pi t).cos).const_mul (-Real.cos (8 * Real.pi * y))).congr_deriv (by ring)).deriv
  have hσxx (t x) : HasDerivAt (deriv (manufacturedSigma1D t))
      (-(64 * Real.pi ^ 2) * manufacturedSigma1D t x) x := by
    rw [funext (hσx t)]; exact ((((hd8pi x).cos).const_mul (8 * Real.pi)).mul_const _).congr_deriv
      (by rw [manufacturedSigma1D_def]; ring)
  refine ⟨fun t x hx ↦ ?_, ?_⟩
  · have hσtt : HasDerivAt (fun τ ↦ deriv (fun s ↦ manufacturedSigma1D s x) τ)
        (-(64 * Real.pi ^ 2) * manufacturedSigma1D t x) t := by
      rw [funext (hσt x)]; exact (((hd8pi t).cos).const_mul _).congr_deriv
        (by rw [manufacturedSigma1D_def]; ring)
    have hvxt : HasDerivAt (fun τ ↦ deriv (manufacturedVel1D τ) x)
        (-(64 * Real.pi ^ 2) * Real.sin (8 * Real.pi * x) * Real.sin (8 * Real.pi * t)) t := by
      rw [funext fun τ ↦ hvx τ x]; exact (((hd8pi t).cos).const_mul _).congr_deriv (by ring)
    have hvtx : HasDerivAt (fun y ↦ deriv (fun τ ↦ manufacturedVel1D τ y) t)
        (-(64 * Real.pi ^ 2) * Real.sin (8 * Real.pi * x) * Real.sin (8 * Real.pi * t)) x := by
      rw [funext (hvt t)]; exact ((((hd8pi x).cos).const_mul (8 * Real.pi)).mul_const
        _).congr_deriv (by ring)
    rw [hσtt.deriv, (hσxx t x).deriv]; exact ⟨oneDimWave_secondOrder_sigma_homogeneous
      isOneDimWaveSolution_manufactured t hx hσtt (hσxx t x) hvxt hvtx rfl, rfl⟩
  · rw [(hσxx (1 / 16) (1 / 16)).deriv, manufacturedSigma1D_def,
      show (8 : ℝ) * Real.pi * (1 / 16) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    nlinarith [sq_pos_of_pos Real.pi_pos]
/-! ### Part 2: Generalized Eigenvalue Block System and Purely Imaginary Spectrum -/
/-- Block-diagonal norm/mass matrix `diag(AM, AN)` on `M ⊕ N`. -/
def semiDiscreteMassBlock {M N : Type*} (AM : Matrix M M ℝ) (AN : Matrix N N ℝ) :
    Matrix (M ⊕ N) (M ⊕ N) ℝ := Matrix.fromBlocks AM 0 0 AN
theorem semiDiscreteMassBlock_def {M N : Type*} (AM : Matrix M M ℝ) (AN : Matrix N N ℝ) :
    semiDiscreteMassBlock AM AN = Matrix.fromBlocks AM 0 0 AN := rfl
/-- Off-diagonal staggered operator matrix `[0, AM * DNt; AN * DMt, 0]` on `M ⊕ N`. -/
def semiDiscreteStiffBlock {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) : Matrix (M ⊕ N) (M ⊕ N) ℝ :=
  Matrix.fromBlocks 0 (AM * DNt) (AN * DMt) 0
theorem semiDiscreteStiffBlock_def {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) :
    semiDiscreteStiffBlock AM AN DNt DMt = Matrix.fromBlocks 0 (AM * DNt) (AN * DMt) 0 := rfl
/-- Skew-symmetry of `semiDiscreteStiffBlock AM AN DNt DMt` holds iff `sbpQ AM AN DNt DMt = 0`. -/
theorem semiDiscreteStiffBlock_transpose_eq_neg_iff {M N : Type*} [Fintype M] [Fintype N]
    (AM : Matrix M M ℝ) (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) :
    (semiDiscreteStiffBlock AM AN DNt DMt)ᵀ = -semiDiscreteStiffBlock AM AN DNt DMt ↔
      sbpQ AM AN DNt DMt = 0 := by
  rw [semiDiscreteStiffBlock_def, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_inj, sbpQ_def]
  refine ⟨fun ⟨_, _, h21, _⟩ ↦ by rw [h21, add_neg_cancel], fun hQ ↦ ?_⟩
  have h21 := eq_neg_of_add_eq_zero_right hQ; exact ⟨by simp, by
    rw [← Matrix.transpose_transpose (AM * DNt), h21, Matrix.transpose_neg, neg_neg], h21, by simp⟩
/-- Complex generalized eigenpair `(lam, w)` of block stiffness and mass matrices. -/
def IsGenEigenpairLarge {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) (lam : ℂ) (w : M ⊕ N → ℂ) :
    Prop := w ≠ 0 ∧ (semiDiscreteStiffBlock AM AN DNt DMt).map Complex.ofReal *ᵥ w =
      lam • ((semiDiscreteMassBlock AM AN).map Complex.ofReal *ᵥ w)
theorem isGenEigenpairLarge_def {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) (lam : ℂ) (w : M ⊕ N → ℂ) :
    IsGenEigenpairLarge AM AN DNt DMt lam w ↔ w ≠ 0 ∧
      (semiDiscreteStiffBlock AM AN DNt DMt).map Complex.ofReal *ᵥ w =
        lam • ((semiDiscreteMassBlock AM AN).map Complex.ofReal *ᵥ w) := Iff.rfl
private lemma ofReal_diag_mv {K : Type*} [Fintype K] [DecidableEq K] (d : K → ℝ) (z : K → ℂ) :
    (Matrix.diagonal d).map Complex.ofReal *ᵥ z = fun k ↦ (d k : ℂ) * z k := by
  ext k; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, apply_ite Complex.ofReal]
private lemma ofReal_mul {A B C : Type*} [Fintype B] (P : Matrix A B ℝ) (Q : Matrix B C ℝ) :
    (P * Q).map Complex.ofReal = P.map Complex.ofReal * Q.map Complex.ofReal := by
  ext i k; simp [Matrix.mul_apply]
private lemma ofReal_mv {A B : Type*} [Fintype B] (P : Matrix A B ℝ) (v : B → ℝ) :
    P.map Complex.ofReal *ᵥ (fun b ↦ (v b : ℂ)) = fun a ↦ ((P *ᵥ v) a : ℂ) := by
  ext a; simp [Matrix.mulVec, dotProduct]
private lemma eigenpair_blocks {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) (lam : ℂ) (w : M ⊕ N → ℂ) :
    IsGenEigenpairLarge AM AN DNt DMt lam w ↔ w ≠ 0 ∧
      (AM * DNt).map Complex.ofReal *ᵥ (w ∘ Sum.inr) =
        lam • (AM.map Complex.ofReal *ᵥ (w ∘ Sum.inl)) ∧
      (AN * DMt).map Complex.ofReal *ᵥ (w ∘ Sum.inl) =
        lam • (AN.map Complex.ofReal *ᵥ (w ∘ Sum.inr)) := by
  rw [isGenEigenpairLarge_def, semiDiscreteStiffBlock_def, semiDiscreteMassBlock_def]
  simp only [Matrix.fromBlocks_map, Matrix.map_zero _ Complex.ofReal_zero, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add, add_zero]
  refine and_congr_right' ⟨fun h ↦ ⟨funext fun k ↦ congrFun h (Sum.inl k),
    funext fun i ↦ congrFun h (Sum.inr i)⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  ext x; cases x with | inl k => exact congrFun h1 k | inr i => exact congrFun h2 i
/-! ### Part 3: Symmetric Reduced System, Eigenvalue Correspondence, and Rayleigh Bounds -/
/-- Symmetric reduced stiffness matrix `(DMt)ᵀ * diag(aN) * DMt` on the `M`-grid. -/
def reducedStiffM {M N : Type*} [Fintype N] [DecidableEq N] (aN : N → ℝ) (DMt : Matrix N M ℝ) :
    Matrix M M ℝ := DMtᵀ * Matrix.diagonal aN * DMt
theorem reducedStiffM_def {M N : Type*} [Fintype N] [DecidableEq N] (aN : N → ℝ)
    (DMt : Matrix N M ℝ) : reducedStiffM aN DMt = DMtᵀ * Matrix.diagonal aN * DMt := rfl
/-- `reducedStiffM aN DMt` is always symmetric. -/
theorem reducedStiffM_isSymm {M N : Type*} [Fintype N] [DecidableEq N] (aN : N → ℝ)
    (DMt : Matrix N M ℝ) : (reducedStiffM aN DMt).IsSymm := by
  rw [Matrix.IsSymm, reducedStiffM_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose, Matrix.mul_assoc]
/-- Quadratic-form identity `u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) = ∑ i, aN i * (DMt *ᵥ u) i ^ 2`. -/
theorem dotProduct_reducedStiffM_mulVec {M N : Type*} [Fintype M] [Fintype N] [DecidableEq N]
    (aN : N → ℝ) (DMt : Matrix N M ℝ) (u : M → ℝ) :
    u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) = ∑ i : N, aN i * (DMt *ᵥ u) i ^ 2 := by
  rw [reducedStiffM_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Positive semi-definiteness of `reducedStiffM aN DMt` when `aN ≥ 0`. -/
theorem dotProduct_reducedStiffM_mulVec_nonneg {M N : Type*} [Fintype M] [Fintype N]
    [DecidableEq N] {aN : N → ℝ} (haN : ∀ i, 0 ≤ aN i) (DMt : Matrix N M ℝ) (u : M → ℝ) :
    0 ≤ u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) := by
  rw [dotProduct_reducedStiffM_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (haN i) (sq_nonneg _)
/-- Homogeneous first-order semi-discrete wave ODE `(d/dt) mass * [V; sv] = stiff * [V; sv]`. -/
def IsSemiDiscreteWaveODE {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) (V : ℝ → M → ℝ)
    (sv : ℝ → N → ℝ) : Prop := ∀ t : ℝ, ∃ dV : M → ℝ, ∃ dsv : N → ℝ,
  (∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t) ∧ (∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t) ∧
  semiDiscreteMassBlock AM AN *ᵥ Sum.elim dV dsv =
    semiDiscreteStiffBlock AM AN DNt DMt *ᵥ Sum.elim (V t) (sv t)
theorem isSemiDiscreteWaveODE_def {M N : Type*} [Fintype M] [Fintype N] (AM : Matrix M M ℝ)
    (AN : Matrix N N ℝ) (DNt : Matrix M N ℝ) (DMt : Matrix N M ℝ) (V : ℝ → M → ℝ)
    (sv : ℝ → N → ℝ) : IsSemiDiscreteWaveODE AM AN DNt DMt V sv ↔ ∀ t, ∃ dV dsv,
      (∀ k, HasDerivAt (fun τ ↦ V τ k) (dV k) t) ∧ (∀ i, HasDerivAt (fun τ ↦ sv τ i) (dsv i) t) ∧
      semiDiscreteMassBlock AM AN *ᵥ Sum.elim dV dsv =
        semiDiscreteStiffBlock AM AN DNt DMt *ᵥ Sum.elim (V t) (sv t) := Iff.rfl
private lemma diag_pos {M : Type*} [Fintype M] [DecidableEq M] {aM : M → ℝ} (haM : ∀ k, 0 < aM k)
    {u : M → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ (Matrix.diagonal aM *ᵥ u) := by
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu; simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_pos' (fun k _ ↦ by nlinarith [haM k, mul_self_nonneg (u k)])
    ⟨k₀, Finset.mem_univ k₀, by nlinarith [haM k₀, mul_self_pos.mpr hk₀]⟩
section DiagonalSBP
variable {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
variable {aM : M → ℝ} {aN : N → ℝ} {DNt : Matrix M N ℝ} {DMt : Matrix N M ℝ}
/-- Every generalized eigenvalue with positive diagonal weights and `sbpQ = 0` has `lam.re = 0`. -/
theorem IsGenEigenpairLarge.re_eq_zero {lam : ℂ} {w : M ⊕ N → ℂ} (haM : ∀ k, 0 < aM k)
    (haN : ∀ i, 0 < aN i) (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) :
    lam.re = 0 := by
  set SR := semiDiscreteStiffBlock (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt
  set d : M ⊕ N → ℝ := Sum.elim aM aN; set μ : ℝ := ∑ x : M ⊕ N, d x * Complex.normSq (w x)
  have hskew : SRᵀ = -SR := (semiDiscreteStiffBlock_transpose_eq_neg_iff _ _ _ _).mpr hQ
  have hS_quad : star (star w ⬝ᵥ (SR.map Complex.ofReal *ᵥ w)) =
      -(star w ⬝ᵥ (SR.map Complex.ofReal *ᵥ w)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, map_sum, map_mul,
      Matrix.map_apply, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal,
      ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [show SR y x = -SR x y by simpa [Matrix.transpose_apply] using congrFun (congrFun hskew x) y,
      Complex.ofReal_neg]; ring
  have hB_quad : star w ⬝ᵥ ((semiDiscreteMassBlock (Matrix.diagonal aM)
      (Matrix.diagonal aN)).map Complex.ofReal *ᵥ w) = (μ : ℂ) := by
    rw [semiDiscreteMassBlock_def, Matrix.fromBlocks_diagonal, ofReal_diag_mv]
    simp only [μ, dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [← Complex.mul_conj]; ring
  have hd_pos (x : M ⊕ N) : 0 < d x := by cases x with | inl k => exact haM k | inr i => exact haN i
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp h.1; have hμ_pos : 0 < μ := Finset.sum_pos'
    (fun x _ ↦ mul_nonneg (hd_pos x).le (Complex.normSq_nonneg (w x)))
    ⟨x₀, Finset.mem_univ x₀, mul_pos (hd_pos x₀) (Complex.normSq_pos.mpr hx₀)⟩
  rw [h.2, dotProduct_smul, smul_eq_mul, hB_quad] at hS_quad
  have hre := congrArg Complex.re hS_quad; simp only [Complex.star_def, Complex.conj_re,
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  exact (mul_eq_zero.mp (by linarith : lam.re * μ = 0)).resolve_right hμ_pos.ne'
/-- Generalized eigenvalues under positive diagonal weights and `sbpQ = 0` lie on `i ℝ`. -/
theorem IsGenEigenpairLarge.eq_I_mul_im {lam : ℂ} {w : M ⊕ N → ℂ} (haM : ∀ k, 0 < aM k)
    (haN : ∀ i, 0 < aN i) (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) :
    lam = Complex.I * (lam.im : ℂ) := by apply Complex.ext <;> simp [h.re_eq_zero haM haN hQ]
/-- Norm of a generalized eigenvalue on the imaginary axis equals `|lam.im|`. -/
theorem IsGenEigenpairLarge.norm_eq_abs_im {lam : ℂ} {w : M ⊕ N → ℂ} (haM : ∀ k, 0 < aM k)
    (haN : ∀ i, 0 < aN i) (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) :
    ‖lam‖ = |lam.im| := by
  conv_lhs => rw [h.eq_I_mul_im haM haN hQ]
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
private lemma diag_sbp_tr (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) :
    Matrix.diagonal aM * DNt = -(DMtᵀ * Matrix.diagonal aN) := by
  simpa [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.diagonal_transpose] using
    congrArg Matrix.transpose (eq_neg_of_add_eq_zero_right hQ)
/-- Second-order ODE reduction `diag(aM) V''(t) = -reducedStiffM aN DMt V(t)`. -/
theorem semiDiscreteWaveODE_secondOrder_vel {V : ℝ → M → ℝ} {sv : ℝ → N → ℝ} (haN : ∀ i, aN i ≠ 0)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (hode : IsSemiDiscreteWaveODE (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt V sv)
    {t : ℝ} {d2V : M → ℝ} (hd2V : ∀ k, HasDerivAt (fun τ ↦ deriv (fun s ↦ V s k) τ) (d2V k) t) :
    (Matrix.diagonal aM).mulVec d2V = -(reducedStiffM aN DMt).mulVec (V t) := by
  obtain ⟨_, dsv_t, _, hsv_t, hblk_t⟩ := hode t
  have hsv : dsv_t = DMt *ᵥ V t := funext fun i ↦ mul_left_cancel₀ (haN i) <| by
    simpa only [semiDiscreteMassBlock_def, semiDiscreteStiffBlock_def, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
      Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec] using congrFun hblk_t (Sum.inr i)
  have hV2 : Matrix.diagonal aM *ᵥ d2V = (Matrix.diagonal aM * DNt) *ᵥ dsv_t := funext fun k ↦ by
    have hrel_k : (fun τ ↦ aM k * deriv (fun s ↦ V s k) τ) =
        fun τ ↦ ∑ i : N, (Matrix.diagonal aM * DNt) k i * sv τ i := funext fun τ ↦ by
      obtain ⟨dV_τ, _, hV_τ, _, hblk_τ⟩ := hode τ; have hinl := congrFun hblk_τ (Sum.inl k)
      simp only [semiDiscreteMassBlock_def, semiDiscreteStiffBlock_def, Matrix.fromBlocks_mulVec,
        Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_inl, Sum.elim_comp_inl,
        Sum.elim_comp_inr, Matrix.mulVec_diagonal] at hinl; rwa [(hV_τ k).deriv]
    rw [Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
    exact (hrel_k ▸ (hd2V k).const_mul (aM k)).unique
      (HasDerivAt.fun_sum fun i _ ↦ (hsv_t i).const_mul ((Matrix.diagonal aM * DNt) k i))
  rw [hV2, hsv, diag_sbp_tr hQ, Matrix.neg_mulVec, Matrix.mulVec_mulVec, ← reducedStiffM_def]
/-- Forward correspondence: nonzero eigenmodes yield real reduced eigenvectors at `lam.im ^ 2`. -/
theorem IsGenEigenpairLarge.exists_real_reducedEigenvec {lam : ℂ} {w : M ⊕ N → ℂ}
    (haM : ∀ k, 0 < aM k) (haN : ∀ i, 0 < aN i)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w)
    (hlam : lam ≠ 0) : lam.re = 0 ∧ 0 < lam.im ^ 2 ∧ ∃ u : M → ℝ, u ≠ 0 ∧
      reducedStiffM aN DMt *ᵥ u = (lam.im ^ 2) • (Matrix.diagonal aM *ᵥ u) := by
  have hre := h.re_eq_zero haM haN hQ; have him_eq := h.eq_I_mul_im haM haN hQ
  have him_ne : lam.im ≠ 0 := fun him0 ↦ hlam (by rw [him_eq, him0]; simp)
  obtain ⟨hw, h1, h2⟩ := (eigenpair_blocks _ _ _ _ _ _).mp h
  set wL : M → ℂ := w ∘ Sum.inl; set wR : N → ℂ := w ∘ Sum.inr
  have hwL_ne : wL ≠ 0 := fun hwL0 ↦ hw <| by
    have hwR0 : wR = 0 := funext fun i ↦ by
      have hi := congrFun h2 i
      rw [hwL0, Matrix.mulVec_zero, ofReal_diag_mv, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hi.symm).resolve_left hlam)).resolve_left
        (Complex.ofReal_ne_zero.mpr (haN i).ne')
    ext x; cases x with | inl k => exact congrFun hwL0 k | inr i => exact congrFun hwR0 i
  have hredC : (reducedStiffM aN DMt).map Complex.ofReal *ᵥ wL =
      fun k ↦ ((lam.im ^ 2 * aM k : ℝ) : ℂ) * wL k := neg_injective <| by
    calc -((reducedStiffM aN DMt).map Complex.ofReal *ᵥ wL)
        = -(DMtᵀ.map Complex.ofReal *ᵥ ((Matrix.diagonal aN * DMt).map Complex.ofReal *ᵥ wL)) := by
          rw [reducedStiffM_def, Matrix.mul_assoc, ofReal_mul, Matrix.mulVec_mulVec]
      _ = (Matrix.diagonal aM * DNt).map Complex.ofReal *ᵥ (lam • wR) := by
          rw [h2, ← Matrix.mulVec_smul, diag_sbp_tr hQ, Matrix.map_neg _ Complex.ofReal_neg,
            Matrix.neg_mulVec, ofReal_mul, Matrix.mulVec_mulVec]
      _ = (lam * lam) • ((Matrix.diagonal aM).map Complex.ofReal *ᵥ wL) := by
          rw [Matrix.mulVec_smul, h1, smul_smul]
      _ = -((fun k ↦ ((lam.im ^ 2 * aM k : ℝ) : ℂ) * wL k)) := by
          have hsq : lam * lam = -((lam.im : ℂ) ^ 2) := by
            conv_lhs => rw [him_eq]
            rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
          rw [hsq, ofReal_diag_mv]; ext k
          simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
            Complex.ofReal_pow]; ring
  have hre_vec : reducedStiffM aN DMt *ᵥ (fun k ↦ (wL k).re) =
      (lam.im ^ 2) • (Matrix.diagonal aM *ᵥ (fun k ↦ (wL k).re)) := funext fun k ↦ by
    rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, Matrix.mulVec, dotProduct]
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, ← Complex.ofReal_pow, mul_assoc] using
      congrArg Complex.re (congrFun hredC k)
  have him_vec : reducedStiffM aN DMt *ᵥ (fun k ↦ (wL k).im) =
      (lam.im ^ 2) • (Matrix.diagonal aM *ᵥ (fun k ↦ (wL k).im)) := funext fun k ↦ by
    rw [Pi.smul_apply, Matrix.mulVec_diagonal, smul_eq_mul, Matrix.mulVec, dotProduct]
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, ← Complex.ofReal_pow, mul_assoc] using
      congrArg Complex.im (congrFun hredC k)
  refine ⟨hre, sq_pos_of_ne_zero him_ne, ?_⟩
  by_cases hre_ne : (fun k ↦ (wL k).re) ≠ 0; · exact ⟨_, hre_ne, hre_vec⟩
  · push Not at hre_ne; refine ⟨fun k ↦ (wL k).im, fun him0 ↦ hwL_ne ?_, him_vec⟩
    ext k; exact Complex.ext (congrFun hre_ne k) (congrFun him0 k)
/-- Converse correspondence lifting `u ≠ 0` at `ω ^ 2` (`ω ≠ 0`) to `Complex.I * ω`. -/
theorem exists_isGenEigenpairLarge_of_reducedEigenvec {u : M → ℝ} {ω : ℝ} (hu : u ≠ 0) (hω : ω ≠ 0)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (heig : reducedStiffM aN DMt *ᵥ u = (ω ^ 2) • (Matrix.diagonal aM *ᵥ u)) :
    ∃ w : M ⊕ N → ℂ, IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt
      (Complex.I * (ω : ℂ)) w := by
  set lam : ℂ := Complex.I * (ω : ℂ)
  have hlam_ne : lam ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  refine ⟨Sum.elim (fun k ↦ lam * (u k : ℂ)) (fun i ↦ ((DMt *ᵥ u) i : ℂ)), ?_⟩
  rw [eigenpair_blocks]; refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hu
    exact fun hw0 ↦ mul_ne_zero hlam_ne (Complex.ofReal_ne_zero.mpr hk₀) (congrFun hw0 (Sum.inl k₀))
  · rw [Sum.elim_comp_inr, Sum.elim_comp_inl, diag_sbp_tr hQ, Matrix.map_neg _ Complex.ofReal_neg,
      Matrix.neg_mulVec, ofReal_diag_mv, ofReal_mv, Matrix.mulVec_mulVec, ← reducedStiffM_def, heig]
    ext k; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal,
      Complex.ofReal_mul, Complex.ofReal_pow]
    have hlam_sq : lam * lam = -((ω : ℂ) ^ 2) := by
      dsimp only [lam]; rw [mul_mul_mul_comm, Complex.I_mul_I]; ring
    linear_combination -((aM k : ℂ) * (u k : ℂ)) * hlam_sq
  · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, ofReal_mul, ← Matrix.mulVec_mulVec, ofReal_diag_mv,
      ofReal_diag_mv]; ext i; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Conjugate imaginary eigenvalue companion `-(Complex.I * ω)` for a reduced eigenvector `u`. -/
theorem exists_isGenEigenpairLarge_neg_of_reducedEigenvec {u : M → ℝ} {ω : ℝ} (hu : u ≠ 0)
    (hω : ω ≠ 0) (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0)
    (heig : reducedStiffM aN DMt *ᵥ u = (ω ^ 2) • (Matrix.diagonal aM *ᵥ u)) :
    ∃ w : M ⊕ N → ℂ, IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt
      (-(Complex.I * (ω : ℂ))) w := by
  simpa [Complex.ofReal_neg, mul_neg] using
    exists_isGenEigenpairLarge_of_reducedEigenvec hu (neg_ne_zero.mpr hω) hQ (by rwa [neg_sq])
/-- Equivalence between nonzero generalized eigenvalues and real reduced eigenvectors. -/
theorem exists_isGenEigenpairLarge_iff {lam : ℂ} (haM : ∀ k, 0 < aM k) (haN : ∀ i, 0 < aN i)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) (hlam : lam ≠ 0) :
    (∃ w : M ⊕ N → ℂ, IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) ↔
      lam.re = 0 ∧ ∃ u : M → ℝ, u ≠ 0 ∧
        reducedStiffM aN DMt *ᵥ u = (lam.im ^ 2) • (Matrix.diagonal aM *ᵥ u) := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨hre, u, hu, heig⟩ ↦ ?_⟩
  · obtain ⟨hre, _, u, hu, heig⟩ := hw.exists_real_reducedEigenvec haM haN hQ hlam
    exact ⟨hre, u, hu, heig⟩
  · have hlam_eq : lam = Complex.I * (lam.im : ℂ) := by apply Complex.ext <;> simp [hre]
    rw [hlam_eq]; exact exists_isGenEigenpairLarge_of_reducedEigenvec hu
      (fun him0 ↦ hlam (by rw [hlam_eq, him0]; simp)) hQ heig
/-- Rayleigh-quotient spectral upper bound `‖lam‖ ≤ R`. -/
theorem IsGenEigenpairLarge.norm_le_of_rayleigh_le {lam : ℂ} {w : M ⊕ N → ℂ} {R : ℝ}
    (haM : ∀ k, 0 < aM k) (haN : ∀ i, 0 < aN i)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) (hR : 0 ≤ R)
    (hub : ∀ u : M → ℝ, u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) ≤ R ^ 2 * (u ⬝ᵥ (Matrix.diagonal aM *ᵥ u)))
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) :
    ‖lam‖ ≤ R := by
  by_cases hlam : lam = 0; · subst hlam; simpa using hR
  · obtain ⟨_, _, u, hu, heig⟩ := h.exists_real_reducedEigenvec haM haN hQ hlam
    have hquad := hub u; rw [heig, dotProduct_smul, smul_eq_mul] at hquad
    rw [h.norm_eq_abs_im haM haN hQ]; exact abs_le.mpr (abs_le_of_sq_le_sq'
      (le_of_mul_le_mul_right hquad (diag_pos haM hu)) hR)
/-- Strict Rayleigh-quotient spectral upper bound `‖lam‖ < R` for nonzero eigenvalues. -/
theorem IsGenEigenpairLarge.norm_lt_of_rayleigh_lt {lam : ℂ} {w : M ⊕ N → ℂ} {R : ℝ}
    (haM : ∀ k, 0 < aM k) (haN : ∀ i, 0 < aN i)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) (hR : 0 ≤ R)
    (hub : ∀ u : M → ℝ, u ≠ 0 →
      u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) < R ^ 2 * (u ⬝ᵥ (Matrix.diagonal aM *ᵥ u)))
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w)
    (hlam : lam ≠ 0) : ‖lam‖ < R := by
  obtain ⟨_, _, u, hu, heig⟩ := h.exists_real_reducedEigenvec haM haN hQ hlam
  have hquad := hub u hu; rw [heig, dotProduct_smul, smul_eq_mul] at hquad
  have hsq := lt_of_mul_lt_mul_right hquad (diag_pos haM hu).le
  rw [h.norm_eq_abs_im haM haN hQ]; rw [← sq_abs] at hsq; nlinarith [abs_nonneg lam.im]
/-- Rayleigh-quotient spectral lower bound producing `(lam, w)` with `r ≤ ‖lam‖`. -/
theorem exists_isGenEigenpairLarge_of_rayleigh_ge {u : M → ℝ} {r : ℝ} (haM : ∀ k, 0 < aM k)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) (hr : 0 < r) (hu : u ≠ 0)
    (hlb : r ^ 2 * (u ⬝ᵥ (Matrix.diagonal aM *ᵥ u)) ≤ u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u)) :
    ∃ lam : ℂ, ∃ w : M ⊕ N → ℂ,
      IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w ∧ r ≤ ‖lam‖ := by
  set s : M → ℝ := fun k ↦ (Real.sqrt (aM k))⁻¹; set D : Matrix M M ℝ := Matrix.diagonal s
  set H : Matrix M M ℝ := D * reducedStiffM aN DMt * D
  have hs_ne (k : M) : s k ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (haM k)).ne'
  have hH : H.IsHermitian := by
    dsimp only [H, D]; rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.diagonal_transpose, (reducedStiffM_isSymm aN DMt).eq,
      ← Matrix.mul_assoc]
  set U : Matrix M M ℝ := (hH.eigenvectorUnitary : Matrix M M ℝ)
  obtain ⟨hUtU, hUUt⟩ : Uᵀ * U = 1 ∧ U * Uᵀ = 1 := Unitary.mem_iff.mp hH.eigenvectorUnitary.2
  have hHU : H * U = U * Matrix.diagonal hH.eigenvalues := by
    ext k j; have hcol : (fun l ↦ U l j) = ⇑(hH.eigenvectorBasis j) :=
      funext fun l ↦ hH.eigenvectorUnitary_apply l j
    rw [Matrix.mul_diagonal]; simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Pi.smul_apply, smul_eq_mul, ← hcol, mul_comm (hH.eigenvalues j)] using
      congrFun (hH.mulVec_eigenvectorBasis j) k
  set y : M → ℝ := fun k ↦ Real.sqrt (aM k) * u k; let c : M → ℝ := Uᵀ *ᵥ y
  have hDy : D *ᵥ y = u := funext fun k ↦ by
    simpa [D, s, y, Matrix.mulVec_diagonal] using
      inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (haM k)).ne' (u k)
  have hyy : y ⬝ᵥ y = u ⬝ᵥ (Matrix.diagonal aM *ᵥ u) := by
    simp only [dotProduct, y, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun k _ ↦ by
      linear_combination (u k ^ 2) * Real.mul_self_sqrt (haM k).le
  have hyHy : y ⬝ᵥ (H *ᵥ y) = u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) := by
    simp only [H, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hDy]; rw [Matrix.dotProduct_mulVec]
    congr 1; ext k; simp only [D, Matrix.vecMul_diagonal, y, s]
    rw [mul_comm, inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (haM k)).ne']
  have hUc : U *ᵥ c = y := by dsimp only [c]; rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
  have hcc : ∑ j : M, c j ^ 2 = y ⬝ᵥ y := by
    rw [show (∑ j : M, c j ^ 2) = (Uᵀ *ᵥ y) ⬝ᵥ (Uᵀ *ᵥ y) by simp [c, dotProduct, sq]]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUUt,
      Matrix.one_mulVec]
  have hcHc : y ⬝ᵥ (H *ᵥ y) = ∑ j : M, hH.eigenvalues j * c j ^ 2 := by
    conv_lhs => rw [← hUc]
    rw [Matrix.mulVec_mulVec c H U, hHU, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.transpose_transpose U, Matrix.vecMul_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  obtain ⟨j, hj⟩ : ∃ j : M, r ^ 2 ≤ hH.eigenvalues j := by
    by_contra! hlt; obtain ⟨j₀, _, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (hcc.trans hyy ▸ diag_pos haM hu).ne'
    have hsum_lt := Finset.sum_lt_sum (s := Finset.univ)
      (fun j _ ↦ mul_le_mul_of_nonneg_right (hlt j).le (sq_nonneg (c j))) ⟨j₀, Finset.mem_univ j₀,
        mul_lt_mul_of_pos_right (hlt j₀) (sq_pos_of_ne_zero fun h0 ↦ hj₀ (by simp [h0]))⟩
    rw [← Finset.mul_sum, hcc, hyy, ← hcHc, hyHy] at hsum_lt; linarith
  set ω : ℝ := Real.sqrt (hH.eigenvalues j)
  have hω_pos : 0 < ω := lt_of_lt_of_le hr (Real.le_sqrt_of_sq_le hj)
  let v : M → ℝ := ⇑(hH.eigenvectorBasis j); let u_eig : M → ℝ := D *ᵥ v
  have hv_ne : v ≠ 0 := fun hv0 ↦ zero_ne_one <| by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 j
    rwa [show hH.eigenvectorBasis j = 0 by ext k; exact congrFun hv0 k, norm_zero] at hnorm
  have hu_eig_ne : u_eig ≠ 0 := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne; exact fun hu0 ↦ mul_ne_zero (hs_ne k₀) hk₀
      (by simpa [u_eig, D, Matrix.mulVec_diagonal] using congrFun hu0 k₀)
  have heig_u : reducedStiffM aN DMt *ᵥ u_eig = (ω ^ 2) • (Matrix.diagonal aM *ᵥ u_eig) := by
    have hω_sq : ω ^ 2 = hH.eigenvalues j := Real.sq_sqrt (le_trans (sq_nonneg r) hj)
    ext k; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
    apply mul_left_cancel₀ (hs_ne k)
    have hk : s k * (reducedStiffM aN DMt *ᵥ u_eig) k = ω ^ 2 * v k := by
      rw [hω_sq]; simpa only [H, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, D,
        Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, u_eig, v] using
        congrFun (hH.mulVec_eigenvectorBasis j) k
    have hs2 : aM k * (s k * s k) = 1 := by
      linear_combination -(s k ^ 2) * Real.mul_self_sqrt (haM k).le +
        (Real.sqrt (aM k) * s k + 1) * mul_inv_cancel₀ (Real.sqrt_pos.mpr (haM k)).ne'
    rw [hk]; dsimp only [u_eig, D]; rw [Matrix.mulVec_diagonal]
    linear_combination -(ω ^ 2 * v k) * hs2
  obtain ⟨w, hw⟩ := exists_isGenEigenpairLarge_of_reducedEigenvec hu_eig_ne hω_pos.ne' hQ heig_u
  refine ⟨Complex.I * (ω : ℂ), w, hw, ?_⟩
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hω_pos]
  exact Real.le_sqrt_of_sq_le hj
/-! ### Part 4: Staggered Leapfrog Imaginary-Axis Stability Region `[-2i, 2i]` -/
/-- Single-eigenmode leapfrog stability equivalence for any `(lam, w)` of `IsGenEigenpairLarge`. -/
theorem IsGenEigenpairLarge.leapfrog_stable_iff {lam : ℂ} {w : M ⊕ N → ℂ} {dt : ℝ}
    (haM : ∀ k, 0 < aM k) (haN : ∀ i, 0 < aN i)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) (hdt : 0 < dt)
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) :
    (∀ G : ℂ, IsGrowthFactor (-(lam.im ^ 2)) dt G → ‖G‖ ≤ 1) ↔ ‖lam‖ * dt ≤ 2 := by
  rw [isGrowthFactor_all_norm_le_one_iff, growthDiscriminant_neg_sq_nonpos_iff, abs_mul,
    abs_of_pos hdt, h.norm_eq_abs_im haM haN hQ]
/-- Mode stability `‖lam‖ * dt ≤ 2` and `‖G‖ = 1` under `R * dt ≤ 2`. -/
theorem IsGenEigenpairLarge.leapfrog_stable_of_rayleigh_le {lam : ℂ} {w : M ⊕ N → ℂ} {R dt : ℝ}
    (haM : ∀ k, 0 < aM k) (haN : ∀ i, 0 < aN i)
    (hQ : sbpQ (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt = 0) (hR : 0 ≤ R)
    (hub : ∀ u : M → ℝ, u ⬝ᵥ (reducedStiffM aN DMt *ᵥ u) ≤ R ^ 2 * (u ⬝ᵥ (Matrix.diagonal aM *ᵥ u)))
    (hdt : 0 < dt) (hcfl : R * dt ≤ 2)
    (h : IsGenEigenpairLarge (Matrix.diagonal aM) (Matrix.diagonal aN) DNt DMt lam w) :
    ‖lam‖ * dt ≤ 2 ∧ ∀ G : ℂ, IsGrowthFactor (-(lam.im ^ 2)) dt G → ‖G‖ = 1 := by
  have hnorm := le_trans
    (mul_le_mul_of_nonneg_right (h.norm_le_of_rayleigh_le haM haN hQ hR hub) hdt.le) hcfl
  have hΔ : growthDiscriminant (-(lam.im ^ 2)) dt ≤ 0 := by
    rwa [growthDiscriminant_neg_sq_nonpos_iff, abs_mul, abs_of_pos hdt,
      ← h.norm_eq_abs_im haM haN hQ]
  exact ⟨hnorm, fun _ hG ↦ hG.norm_eq_one_of_discriminant_nonpos hΔ⟩
end DiagonalSBP
/-- Imaginary-axis staggered leapfrog stability equivalence `|ω| * dt ≤ 2`. -/
theorem leapfrog_imag_stability_iff {dt : ℝ} (hdt : 0 < dt) (ω : ℝ) :
    (∀ G : ℂ, G ^ 2 - (2 - (((ω * dt) ^ 2 : ℝ) : ℂ)) * G + 1 = 0 → ‖G‖ ≤ 1) ↔ |ω| * dt ≤ 2 := by
  have heq (G : ℂ) : (G ^ 2 - (2 - (((ω * dt) ^ 2 : ℝ) : ℂ)) * G + 1 = 0) ↔
      IsGrowthFactor (-(ω ^ 2)) dt G := by
    rw [isGrowthFactor_def, show (2 : ℂ) - (((ω * dt) ^ 2 : ℝ) : ℂ) =
      ((2 + -(ω ^ 2) * dt ^ 2 : ℝ) : ℂ) by push_cast; ring]
  simp_rw [heq, isGrowthFactor_all_norm_le_one_iff, growthDiscriminant_neg_sq_nonpos_iff, abs_mul,
    abs_of_pos hdt]
/-! ### Part 5: Periodic 4th-Order Staggered Reference Spectral Radius and Tables -/
/-- Uniform periodic norm weight `Δx` on `Fin N`. -/
def periodicWeight (N : ℕ) (dx : ℝ) : Fin N → ℝ := fun _ ↦ dx
theorem periodicWeight_def (N : ℕ) (dx : ℝ) : periodicWeight N dx = fun _ ↦ dx := rfl
@[simp, grind =] theorem periodicWeight_apply (N : ℕ) (dx : ℝ) (i : Fin N) :
    periodicWeight N dx i = dx := rfl
/-- Periodic fourth-order staggered `M → N` finite-difference matrix on `Fin N`. -/
noncomputable def periodicDiffM (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ dx⁻¹ * ((if j.1 = (i.1 + N - 2) % N then (1 / 24 : ℝ) else 0) +
    (if j.1 = (i.1 + N - 1) % N then -(9 / 8 : ℝ) else 0) + (if j.1 = i.1 then (9 / 8 : ℝ) else 0) +
    (if j.1 = (i.1 + 1) % N then -(1 / 24 : ℝ) else 0))
theorem periodicDiffM_def (N : ℕ) (dx : ℝ) : periodicDiffM N dx = Matrix.of fun i j ↦ dx⁻¹ *
    ((if j.1 = (i.1 + N - 2) % N then (1 / 24 : ℝ) else 0) +
      (if j.1 = (i.1 + N - 1) % N then -(9 / 8 : ℝ) else 0) + (if j.1 = i.1 then (9 / 8 : ℝ) else 0)
      + (if j.1 = (i.1 + 1) % N then -(1 / 24 : ℝ) else 0)) := rfl
/-- Periodic fourth-order staggered `N → M` finite-difference matrix `-(periodicDiffM N dx)ᵀ`. -/
noncomputable def periodicDiffN (N : ℕ) (dx : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  -(periodicDiffM N dx)ᵀ
theorem periodicDiffN_def (N : ℕ) (dx : ℝ) : periodicDiffN N dx = -(periodicDiffM N dx)ᵀ := rfl
/-- Exact skew-adjoint SBP balance `sbpQ = 0` for the periodic fourth-order staggered operators. -/
theorem sbpQ_periodic_eq_zero (N : ℕ) (dx : ℝ) : sbpQ (Matrix.diagonal (periodicWeight N dx))
    (Matrix.diagonal (periodicWeight N dx)) (periodicDiffN N dx) (periodicDiffM N dx) = 0 := by
  ext i j; simp [sbpQ_diagonal_apply, periodicDiffN]
private lemma mod_two_mul {m N : ℕ} (hm : m < 2 * N) : m % N = if m < N then m else m - N := by
  split_ifs with h; · exact Nat.mod_eq_of_lt h
  · conv_lhs => rw [show m = N + (m - N) by omega]
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
private def cycAdd {N : ℕ} (hN : 0 < N) {s : ℕ} (hs : s < N) : Fin N ≃ Fin N where
  toFun i := ⟨(i.1 + s) % N, Nat.mod_lt _ hN⟩
  invFun j := ⟨(j.1 + (N - s)) % N, Nat.mod_lt _ hN⟩
  left_inv i := by
    apply Fin.ext; dsimp only; have hlt := Nat.mod_lt (i.1 + s) hN
    rw [mod_two_mul (N := N) (by omega), mod_two_mul (N := N) (by omega)]; split_ifs <;> omega
  right_inv j := by
    apply Fin.ext; dsimp only; have hlt := Nat.mod_lt (j.1 + (N - s)) hN
    rw [mod_two_mul (N := N) (by omega), mod_two_mul (N := N) (by omega)]; split_ifs <;> omega
private lemma sum_ite_fin {N : ℕ} (k : Fin N) (c : ℝ) (u : Fin N → ℝ) :
    (∑ j : Fin N, (if j.1 = k.1 then c else 0) * u j) = c * u k := by
  rw [Finset.sum_eq_single k]; · simp
  · intro j _ hjk; simp [show j.1 ≠ k.1 from fun hv ↦ hjk (Fin.ext hv)]
  · intro hk; exact absurd (Finset.mem_univ k) hk
private lemma pDiffM_mv {N : ℕ} (hN4 : 4 ≤ N) (dx : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    (periodicDiffM N dx *ᵥ u) i = dx⁻¹ * ((1 / 24 : ℝ) * u (cycAdd (by omega) (s := N - 2)
      (by omega) i) - (9 / 8 : ℝ) * u (cycAdd (by omega) (s := N - 1) (by omega) i) +
      (9 / 8 : ℝ) * u i - (1 / 24 : ℝ) * u (cycAdd (by omega) (s := 1) (by omega) i)) := by
  have hN0 : 0 < N := (by omega); let kp := cycAdd hN0 (s := 1) (by omega) i
  let k2 := cycAdd hN0 (s := N - 2) (by omega) i; let k1 := cycAdd hN0 (s := N - 1) (by omega) i
  have hk2 : (i.1 + N - 2) % N = k2.1 := by dsimp only [k2, cycAdd]; congr 1; omega
  have hk1 : (i.1 + N - 1) % N = k1.1 := by dsimp only [k1, cycAdd]; congr 1; omega
  simp only [Matrix.mulVec, dotProduct, periodicDiffM_def, Matrix.of_apply, hk2, hk1,
    show (i.1 + 1) % N = kp.1 from rfl, mul_assoc, ← Finset.mul_sum, add_mul,
    Finset.sum_add_distrib, sum_ite_fin]; dsimp only [k2, k1, kp]; ring
/-- Sharp Rayleigh upper bound `(7 / (3 * dx)) ^ 2` for the periodic fourth-order operator. -/
theorem periodic_rayleigh_le {N : ℕ} (hN4 : 4 ≤ N) {dx : ℝ} (hdx : 0 < dx) (u : Fin N → ℝ) :
    u ⬝ᵥ (reducedStiffM (periodicWeight N dx) (periodicDiffM N dx) *ᵥ u) ≤
      (7 / (3 * dx)) ^ 2 * (u ⬝ᵥ (Matrix.diagonal (periodicWeight N dx) *ᵥ u)) := by
  have hN0 : 0 < N := (by omega); set ep := cycAdd hN0 (s := 1) (by omega)
  set e2 := cycAdd hN0 (s := N - 2) (by omega); set e1 := cycAdd hN0 (s := N - 1) (by omega)
  have hcs (a b c d : ℝ) :
      ((1 / 24 : ℝ) * a - (9 / 8 : ℝ) * b + (9 / 8 : ℝ) * c - (1 / 24 : ℝ) * d) ^ 2 ≤
        (7 / 3 : ℝ) * ((1 / 24 : ℝ) * a ^ 2 + (9 / 8 : ℝ) * b ^ 2 +
          (9 / 8 : ℝ) * c ^ 2 + (1 / 24 : ℝ) * d ^ 2) := by
    nlinarith [sq_nonneg (a + b), sq_nonneg (a - c), sq_nonneg (a + d),
      sq_nonneg (b + c), sq_nonneg (b - d), sq_nonneg (c + d)]
  rw [dotProduct_reducedStiffM_mulVec]; simp only [periodicWeight_apply, pDiffM_mv hN4 dx u,
    dotProduct, Matrix.mulVec_diagonal]
  have hsum_le : (∑ i : Fin N, ((1 / 24 : ℝ) * u (e2 i) - (9 / 8 : ℝ) * u (e1 i) +
      (9 / 8 : ℝ) * u i - (1 / 24 : ℝ) * u (ep i)) ^ 2) ≤ (49 / 9 : ℝ) * ∑ i : Fin N, u i ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ hcs (u (e2 i)) (u (e1 i)) (u i) (u (ep i))).trans_eq <| by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp e2 (fun j ↦ u j ^ 2),
        Equiv.sum_comp e1 (fun j ↦ u j ^ 2), Equiv.sum_comp ep (fun j ↦ u j ^ 2)]; ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ dx * (dx⁻¹) ^ 2)
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [show (∑ i : Fin N, u i * (dx * u i)) = dx * ∑ i : Fin N, u i ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    have hne : dx ≠ 0 := hdx.ne'; field_simp [hne]; ring
/-- Every periodic generalized eigenvalue satisfies `‖lam‖ ≤ 7 / (3 * dx)`. -/
theorem IsGenEigenpairLarge.norm_le_periodic {N : ℕ} (hN4 : 4 ≤ N) {dx : ℝ} (hdx : 0 < dx)
    {lam : ℂ} {w : Fin N ⊕ Fin N → ℂ} (h : IsGenEigenpairLarge (Matrix.diagonal (periodicWeight N
      dx)) (Matrix.diagonal (periodicWeight N dx)) (periodicDiffN N dx) (periodicDiffM N dx) lam
      w) : ‖lam‖ ≤ 7 / (3 * dx) :=
  h.norm_le_of_rayleigh_le (fun _ ↦ hdx) (fun _ ↦ hdx) (sbpQ_periodic_eq_zero N dx)
    (by positivity) (periodic_rayleigh_le hN4 hdx)
/-- Alternating Nyquist grid mode `u_nyq(j) = (-1)^j` on `Fin N`. -/
def periodicNyquist (N : ℕ) : Fin N → ℝ := fun j ↦ (-1 : ℝ) ^ j.1
theorem periodicNyquist_def (N : ℕ) : periodicNyquist N = fun j ↦ (-1 : ℝ) ^ j.1 := rfl
@[simp, grind =] theorem periodicNyquist_apply (N : ℕ) (j : Fin N) :
    periodicNyquist N j = (-1 : ℝ) ^ j.1 := rfl
private lemma neg1_mod2 (n : ℕ) : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2]
  rw [pow_add, pow_mul]; norm_num
private lemma neg1_neg {a b : ℕ} (h : a % 2 ≠ b % 2) : (-1 : ℝ) ^ a = -((-1 : ℝ) ^ b) := by
  rw [neg1_mod2 a, neg1_mod2 b]; rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp_all
/-- On an even periodic grid with `4 ≤ N`, `periodicNyquist N` has eigenvalue `7 / (3 * dx)`. -/
theorem periodicDiffM_mulVec_nyquist {N : ℕ} (hN4 : 4 ≤ N) (hEven : Even N) (dx : ℝ) :
    periodicDiffM N dx *ᵥ periodicNyquist N = (7 / (3 * dx)) • periodicNyquist N := by
  obtain ⟨m, rfl⟩ := hEven; ext i; rw [pDiffM_mv hN4, Pi.smul_apply, smul_eq_mul]
  simp only [periodicNyquist_apply, cycAdd, Equiv.coe_fn_mk]
  have hp2 : (-1 : ℝ) ^ ((i.1 + (m + m - 2)) % (m + m)) = (-1 : ℝ) ^ i.1 := by
    rw [neg1_mod2, neg1_mod2 i.1]; congr 1
    rw [mod_two_mul (N := m + m) (by omega)]; split_ifs <;> omega
  have hp1 : (-1 : ℝ) ^ ((i.1 + (m + m - 1)) % (m + m)) = -((-1 : ℝ) ^ i.1) := by
    rw [mod_two_mul (N := m + m) (by omega)]; split_ifs <;> exact neg1_neg (by omega)
  have hpp : (-1 : ℝ) ^ ((i.1 + 1) % (m + m)) = -((-1 : ℝ) ^ i.1) := by
    rw [mod_two_mul (N := m + m) (by omega)]; split_ifs <;> exact neg1_neg (by omega)
  rw [hp2, hp1, hpp, div_eq_mul_inv]; ring
/-- Nyquist eigenpair at `Complex.I * (7 / (3 * dx))` attaining `‖lam‖ = 7 / (3 * dx)`. -/
theorem exists_isGenEigenpairLarge_periodic_nyquist {N : ℕ} (hN4 : 4 ≤ N) (hEven : Even N)
    {dx : ℝ} (hdx : 0 < dx) : ∃ w : Fin N ⊕ Fin N → ℂ, IsGenEigenpairLarge
      (Matrix.diagonal (periodicWeight N dx)) (Matrix.diagonal (periodicWeight N dx))
      (periodicDiffN N dx) (periodicDiffM N dx) (Complex.I * ((7 / (3 * dx) : ℝ) : ℂ)) w ∧
      ‖Complex.I * ((7 / (3 * dx) : ℝ) : ℂ)‖ = 7 / (3 * dx) := by
  have hu_ne : periodicNyquist N ≠ 0 := fun h0 ↦
    by simpa [periodicNyquist] using congrFun h0 ⟨0, by omega⟩
  set R : ℝ := 7 / (3 * dx); have hR_pos : 0 < R := by positivity
  let P : Matrix (Fin N) (Fin N) ℝ := (R ^ 2) • Matrix.diagonal (periodicWeight N dx) -
    reducedStiffM (periodicWeight N dx) (periodicDiffM N dx)
  have hPpsd : P.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr <|
      (Matrix.isSymm_diagonal _).smul (R ^ 2) |>.sub (reducedStiffM_isSymm _ _)) fun v ↦ by
    simp only [star_trivial, P, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]; linarith [periodic_rayleigh_le hN4 hdx v]
  have hu0 : star (periodicNyquist N) ⬝ᵥ (P *ᵥ periodicNyquist N) = 0 := by
    rw [star_trivial]; dsimp only [P]; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, dotProduct_reducedStiffM_mulVec,
      periodicDiffM_mulVec_nyquist hN4 hEven dx]
    simp only [dotProduct, Matrix.mulVec_diagonal, periodicWeight_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]; exact sub_eq_zero.mpr (Finset.sum_congr rfl fun _ _ ↦ by dsimp [R]; ring)
  have heig : reducedStiffM (periodicWeight N dx) (periodicDiffM N dx) *ᵥ periodicNyquist N =
      (R ^ 2) • (Matrix.diagonal (periodicWeight N dx) *ᵥ periodicNyquist N) := by
    have hz := hPpsd.dotProduct_mulVec_zero_iff.mp hu0
    simp only [P, Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hz; exact hz.symm
  obtain ⟨w, hw⟩ := exists_isGenEigenpairLarge_of_reducedEigenvec hu_ne hR_pos.ne'
    (sbpQ_periodic_eq_zero N dx) heig
  refine ⟨w, hw, ?_⟩
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos]
/-- Periodic reference spectral radii `280 / 3, 1120 / 3, 4480 / 3` at `Δx = 1/40, 1/160, 1/640`. -/
theorem periodic_table_s1_spectral_radii : (7 / (3 * (1 / 40 : ℝ)) = 280 / 3 ∧
      7 / (3 * (1 / 160 : ℝ)) = 1120 / 3 ∧ 7 / (3 * (1 / 640 : ℝ)) = 4480 / 3) ∧
    ∀ (N : ℕ) (dx R : ℝ), ((N = 40 ∧ dx = 1 / 40 ∧ R = 280 / 3) ∨
      (N = 160 ∧ dx = 1 / 160 ∧ R = 1120 / 3) ∨ (N = 640 ∧ dx = 1 / 640 ∧ R = 4480 / 3)) →
      (∀ lam w, IsGenEigenpairLarge (Matrix.diagonal (periodicWeight N dx))
        (Matrix.diagonal (periodicWeight N dx)) (periodicDiffN N dx) (periodicDiffM N dx) lam w →
        ‖lam‖ ≤ R) ∧ ∃ lam w, IsGenEigenpairLarge (Matrix.diagonal (periodicWeight N dx))
          (Matrix.diagonal (periodicWeight N dx)) (periodicDiffN N dx) (periodicDiffM N dx) lam w ∧
          ‖lam‖ = R := by
  refine ⟨by norm_num, fun N dx R h ↦ ?_⟩
  have ⟨hN4, hEven, hdx, hR⟩ : 4 ≤ N ∧ Even N ∧ 0 < dx ∧ 7 / (3 * dx) = R := by
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by decide, ⟨20, rfl⟩, by norm_num, by norm_num⟩
    · exact ⟨by decide, ⟨80, rfl⟩, by norm_num, by norm_num⟩
    · exact ⟨by decide, ⟨320, rfl⟩, by norm_num, by norm_num⟩
  obtain ⟨w, hw, hnorm⟩ := exists_isGenEigenpairLarge_periodic_nyquist hN4 hEven hdx
  exact ⟨fun _ _ hp ↦ hR ▸ hp.norm_le_periodic hN4 hdx, _, w, hw, hR ▸ hnorm⟩
/-- Courant-scaled periodic spectral radius `(6/7)*dx*(7/(3*dx)) = 2` and leapfrog stability. -/
theorem periodic_table_s2_scaled_spectral_radius {N : ℕ} (hN4 : 4 ≤ N) {dx : ℝ} (hdx : 0 < dx) :
    ((6 / 7 : ℝ) * dx) * (7 / (3 * dx)) = 2 ∧ ∀ lam : ℂ, ∀ w : Fin N ⊕ Fin N → ℂ,
      IsGenEigenpairLarge (Matrix.diagonal (periodicWeight N dx))
        (Matrix.diagonal (periodicWeight N dx)) (periodicDiffN N dx) (periodicDiffM N dx) lam w →
      ‖lam‖ * ((6 / 7 : ℝ) * dx) ≤ 2 ∧
        ∀ G : ℂ, IsGrowthFactor (-(lam.im ^ 2)) ((6 / 7 : ℝ) * dx) G → ‖G‖ = 1 := by
  have hscale : ((6 / 7 : ℝ) * dx) * (7 / (3 * dx)) = 2 := by
    have hne : dx ≠ 0 := hdx.ne'; field_simp [hne]; ring
  exact ⟨hscale, fun _ _ h ↦ h.leapfrog_stable_of_rayleigh_le (fun _ ↦ hdx) (fun _ ↦ hdx)
    (sbpQ_periodic_eq_zero N dx) (by positivity) (periodic_rayleigh_le hN4 hdx)
    (by positivity) (by linarith [hscale])⟩
end Papers.arxiv_2209_00713
