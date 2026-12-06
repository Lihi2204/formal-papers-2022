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

public import Papers.arxiv_2208_06934.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree

/-!
# Section 2 Integrability, Composition Law, and Möbius Characterization

This module formalizes the remaining Section 2 foundations from Martin Chuaqui and
Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934`),
proved in Lean under standard Lean axioms.

## Main declarations

* `SchwarzianPDE.eq_zero_of_eq_zero_of_cGrad_eq_zero`: uniqueness for solutions of the
  overdetermined Schwarzian PDE system with vanishing value and gradient at a point.
* `wronskianMatrix`, `wronskianMatrix_det_ne_zero`, `cPartial_det_wronskianMatrix_eq_zero`:
  Wronskian matrix of `n + 1` solutions, nonvanishing along a linearly independent solution
  basis, and constancy of the Wronskian determinant in canonical form.
* `SchwarzianPDE.compat_identity`, `SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical`,
  `SchwarzianPDE.P0_eq_of_ne_of_isCompletelyIntegrableCanonical`,
  `schwarzianZeroCoeff_eq_sum_cPartial`, `schwarzianZeroCoeff_eq_of_ne`: Hernández's
  integrability compatibility identity and explicit formulas for `P^0_{ij}` and `S^0_{ij} f`.
* `exists_isLocallyBiholomorphicOn_eq_of_isCompletelyIntegrableCanonical`,
  `exists_nhds_isLocallyBiholomorphicOn_schwarzianSystem_eq`: converse of the PDE system
  reconstruction via solution quotients `f_m = u_m / u_0`.
* `schwarzianCoeff_comp`, `schwarzianCoeff_linear_comp`, `schwarzianCoeff_dilation`:
  chain rule for Oda's Schwarzian coefficients, affine left-invariance, and dilation scaling.
* `moebiusLinearForm`, `moebiusTransform`, `schwarzianCoeff_moebiusTransform_eq_zero`,
  `schwarzianCoeff_eq_zero_iff_moebiusTransform`, `schwarzianCoeff_dim_one_eq_zero`,
  `exists_not_moebius_schwarzianCoeff_eq_zero_dim_one`: Oda's Möbius characterization for
  `2 ≤ n` and the non-Möbius exponential counterexample in dimension `n = 1`.

## Source correspondence

* Section 2 (lines 88–137 and 317–340): composition law, converse of the linear PDE system,
  Oda's Möbius characterization (`n ≥ 2`), and Hernández's compatibility formulas for `S^0_{ij}`.

## Formalization Notes

None in the subset formalized in this module.
-/

public section

noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2208_06934

/-! ### Private calculus and linear-algebra helpers -/

private def cProj {n : ℕ} (i : Fin n) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i

private lemma cPartial_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hg : ∀ a ∈ s, DifferentiableAt ℂ (g a) z) (i : Fin n) :
    cPartial i (fun w ↦ ∑ a ∈ s, g a w) z = ∑ a ∈ s, cPartial i (g a) z := by
  have hsum : HasFDerivAt (fun w ↦ ∑ a ∈ s, g a w) (∑ a ∈ s, fderiv ℂ (g a) z) z :=
    HasFDerivAt.fun_sum fun a ha ↦ (hg a ha).hasFDerivAt
  simp only [cPartial_def, hsum.fderiv, sum_apply]

private lemma cPartial_div {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (hg0 : g z ≠ 0) (i : Fin n) :
    cPartial i (fun w ↦ f w / g w) z =
      (cPartial i f z * g z - f z * cPartial i g z) / g z ^ 2 := by
  have hinv : HasFDerivAt (fun w ↦ (g w)⁻¹) (-(g z ^ 2)⁻¹ • fderiv ℂ g z) z := by
    refine ((hasFDerivAt_inv hg0).comp z hg.hasFDerivAt).congr_fderiv ?_
    ext v; simp [smul_eq_mul, mul_comm]
  have hmul : HasFDerivAt (fun w ↦ f w / g w)
      (f z • (-(g z ^ 2)⁻¹ • fderiv ℂ g z) + (g z)⁻¹ • fderiv ℂ f z) z := by
    simpa only [div_eq_mul_inv] using hf.hasFDerivAt.fun_mul hinv
  rw [cPartial_def, hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, ← cPartial_def]
  field_simp [hg0]; ring

private lemma differentiableWithinAt_cdiv {n : ℕ} {f g : (Fin n → ℂ) → ℂ} {s : Set (Fin n → ℂ)}
    {z : Fin n → ℂ} (hf : DifferentiableWithinAt ℂ f s z)
    (hg : DifferentiableWithinAt ℂ g s z) (hg0 : g z ≠ 0) :
    DifferentiableWithinAt ℂ (fun w ↦ f w / g w) s z :=
  (hf.hasFDerivWithinAt.fun_mul
    ((hasFDerivAt_inv hg0).comp_hasFDerivWithinAt z
      hg.hasFDerivWithinAt)).differentiableWithinAt.congr
    (fun w _ ↦ div_eq_mul_inv (f w) (g w)) (div_eq_mul_inv (f z) (g z))

private lemma continuousOn_sum {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma vecMul_eq_zero_of_isUnit_det {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : IsUnit M.det) (v : Fin m → ℂ) (hv : ∀ α, ∑ r, v r * M r α = 0) :
    ∀ r, v r = 0 := by
  have hvec : Mᵀ *ᵥ v = 0 := by ext α; simpa [Matrix.mulVec, dotProduct, mul_comm] using hv α
  have hMT : IsUnit Mᵀ.det := by rw [Matrix.det_transpose]; exact hM
  have hres := congrArg (Mᵀ⁻¹ *ᵥ ·) hvec
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMT, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hres
  exact fun r ↦ congrFun hres r

private lemma det_shearingLower_eq_one {n : ℕ} (c : Fin n → ℂ) :
    (Matrix.of (Fin.cases (Fin.cases (1 : ℂ) (fun _ ↦ 0))
      (fun j ↦ Fin.cases (c j) (fun k ↦ if j = k then 1 else 0)))).det = 1 := by
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
    (fun j ↦ Fin.cases (c j) (fun k ↦ if j = k then 1 else 0)))
  have htri : L.IsLowerTriangular := fun r s hrs ↦ by
    cases r using Fin.cases with
    | zero => cases s using Fin.cases with
      | zero => exact absurd hrs (lt_irrefl _) | succ k => rfl
    | succ j => cases s using Fin.cases with
      | zero => exact absurd (Fin.succ_pos j) hrs.not_gt
      | succ k => simp [L, show j ≠ k from fun heq ↦ by subst heq; exact lt_irrefl _ hrs]
  rw [Matrix.det_of_isLowerTriangular L htri]
  exact Finset.prod_eq_one fun r _ ↦ by
    cases r using Fin.cases with | zero => rfl | succ j => simp [L]

private lemma eq_const_of_cPartial_eq_zero {n : ℕ} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {g : (Fin n → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g Ω) (hg0 : ∀ z ∈ Ω, ∀ j, cPartial j g z = 0)
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Ω) : ∀ z ∈ Ω, g z = g z₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hconst_ball : ∀ w ∈ ball z₀ r, g w = g z₀ := fun w hw ↦
    (convex_ball z₀ r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (hg.mono hball)
      (fun x hx ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hx]
        ext v; rw [fderiv_apply_eq_sum_cPartial g x v, zero_apply]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [hg0 x (hball hx) j, smul_zero])
      hw (mem_ball_self hr)
  exact Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn hΩ hconn hg hz₀
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) hconst_ball)

private lemma cPartial_translate {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : (Fin n → ℂ) → E} {z₀ w : Fin n → ℂ} (hh : DifferentiableAt ℂ h (z₀ + w)) (i : Fin n) :
    cPartial i (fun x ↦ h (z₀ + x)) w = cPartial i h (z₀ + w) := by
  have htr : HasFDerivAt (fun x : Fin n → ℂ ↦ z₀ + x)
      (ContinuousLinearMap.id ℂ (Fin n → ℂ)) w := (hasFDerivAt_id w).const_add z₀
  have hc : HasFDerivAt (fun x ↦ h (z₀ + x)) (fderiv ℂ h (z₀ + w)) w := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hh.hasFDerivAt.comp w htr
  rw [cPartial_def, cPartial_def, hc.fderiv]

private lemma cPartial2_translate {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) {h : (Fin n → ℂ) → E}
    (hh : DifferentiableOn ℂ h Ω) {z₀ w : Fin n → ℂ} {r : ℝ}
    (hball : ball z₀ r ⊆ Ω) (hw : w ∈ ball (0 : Fin n → ℂ) r) (i j : Fin n) :
    cPartial2 i j (fun x ↦ h (z₀ + x)) w = cPartial2 i j h (z₀ + w) := by
  have hev : (fun x ↦ cPartial j (fun y ↦ h (z₀ + y)) x) =ᶠ[𝓝 w]
      (fun x ↦ cPartial j h (z₀ + x)) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx
    exact cPartial_translate (hh.differentiableAt (hΩ.mem_nhds
      (hball (by simpa [mem_ball, dist_eq_norm] using hx)))) j
  have hdiff_j : DifferentiableAt ℂ (cPartial j h) (z₀ + w) :=
    (differentiableOn_cPartial hΩ hh j).differentiableAt (hΩ.mem_nhds
      (hball (by simpa [mem_ball, dist_eq_norm] using hw)))
  rw [cPartial2_def, cPartial_def, hev.fderiv_eq, ← cPartial_def,
    cPartial_translate hdiff_j i, cPartial2_def]

private lemma schwarzianCoeff_translate {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {z₀ : Fin n → ℂ} {r : ℝ} (hball : ball z₀ r ⊆ Ω) :
    let g : (Fin n → ℂ) → (Fin n → ℂ) := fun x ↦ f (z₀ + x)
    IsLocallyBiholomorphicOn g (ball 0 r) ∧
      (∀ w ∈ ball 0 r, ∀ k i j, schwarzianCoeff g k i j w = schwarzianCoeff f k i j (z₀ + w)) ∧
      (∀ w ∈ ball 0 r, ∀ i j,
        schwarzianZeroCoeff g i j w = schwarzianZeroCoeff f i j (z₀ + w)) := by
  intro g
  have hmap : MapsTo (fun x : Fin n → ℂ ↦ z₀ + x) (ball 0 r) Ω := fun x hx ↦
    hball (by simpa [mem_ball, dist_eq_norm] using hx)
  have hg_diff : DifferentiableOn ℂ g (ball 0 r) :=
    hf.1.comp ((differentiable_const z₀).add differentiable_id).differentiableOn hmap
  have hjac : ∀ w ∈ ball 0 r, jacMatrix g w = jacMatrix f (z₀ + w) := fun w hw ↦ by
    ext l m
    have hfl : DifferentiableAt ℂ (fun y ↦ f y l) (z₀ + w) :=
      (cProj l).differentiableAt.comp _ (hf.1.differentiableAt (hΩ.mem_nhds (hmap hw)))
    rw [jacMatrix_apply, jacMatrix_apply]; exact cPartial_translate hfl m
  have hJ : ∀ w ∈ ball 0 r, complexJacobian g w = complexJacobian f (z₀ + w) := fun w hw ↦ by
    rw [complexJacobian_def, complexJacobian_def, hjac w hw]
  have hg_bih : IsLocallyBiholomorphicOn g (ball 0 r) :=
    ⟨hg_diff, fun w hw ↦ by rw [hjac w hw]; exact hf.2 (z₀ + w) (hmap hw)⟩
  have hJdiff := differentiableOn_complexJacobian hΩ hf.1
  have hJ1 : ∀ w ∈ ball 0 r, ∀ m,
      cPartial m (complexJacobian g) w = cPartial m (complexJacobian f) (z₀ + w) :=
    fun w hw m ↦ by
      have hJ_ev : complexJacobian g =ᶠ[𝓝 w] fun x ↦ complexJacobian f (z₀ + x) := by
        filter_upwards [isOpen_ball.mem_nhds hw] with x hx; exact hJ x hx
      rw [cPartial_def, hJ_ev.fderiv_eq, ← cPartial_def]
      exact cPartial_translate (hJdiff.differentiableAt (hΩ.mem_nhds (hmap hw))) m
  have hS : ∀ w ∈ ball 0 r, ∀ k i j,
      schwarzianCoeff g k i j w = schwarzianCoeff f k i j (z₀ + w) := fun w hw k i j ↦ by
    have hf2 : ∀ l, cPartial2 i j (fun x ↦ g x l) w = cPartial2 i j (fun x ↦ f x l) (z₀ + w) :=
      fun l ↦ cPartial2_translate hΩ (fun y hy ↦
        (cProj l).differentiableAt.comp_differentiableWithinAt y (hf.1 y hy)) hball hw i j
    simp_rw [schwarzianCoeff_def, hf2, hjac w hw, hJ w hw, hJ1 w hw]
  have hS0 : ∀ w ∈ ball 0 r, ∀ i j,
      schwarzianZeroCoeff g i j w = schwarzianZeroCoeff f i j (z₀ + w) := fun w hw i j ↦ by
    have hJ2 : cPartial2 i j (complexJacobian g) w = cPartial2 i j (complexJacobian f) (z₀ + w) :=
      by
        have hev1 : cPartial j (complexJacobian g) =ᶠ[𝓝 w]
            fun x ↦ cPartial j (complexJacobian f) (z₀ + x) := by
          filter_upwards [isOpen_ball.mem_nhds hw] with x hx; exact hJ1 x hx j
        rw [cPartial2_def, cPartial_def, hev1.fderiv_eq, ← cPartial_def]
        exact cPartial_translate ((differentiableOn_cPartial hΩ hJdiff j).differentiableAt
          (hΩ.mem_nhds (hmap hw))) i
    simp_rw [schwarzianZeroCoeff_def, hJ2, hJ w hw, hJ1 w hw, hS w hw]
  exact ⟨hg_bih, hS, hS0⟩

/-! ### Uniqueness and Wronskian of the overdetermined PDE system -/

namespace SchwarzianPDE

/-- If `u` solves a holomorphic Schwarzian PDE system `S` on an open preconnected set `Ω` and
both `u z₀ = 0` and `cGrad u z₀ = 0` at some `z₀ ∈ Ω`, then `u` vanishes identically on `Ω`. -/
theorem eq_zero_of_eq_zero_of_cGrad_eq_zero {n : ℕ} {S : SchwarzianPDE n}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : (Fin n → ℂ) → ℂ} (hsol : S.IsSolution Ω u)
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Ω) (hu₀ : u z₀ = 0) (hgrad₀ : cGrad u z₀ = 0)
    (hS : S.HolomorphicOn Ω) :
    ∀ z ∈ Ω, u z = 0 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
  have hball_zero : ∀ z ∈ ball z₀ r, u z = 0 := by
    intro z hz
    let h : Fin n → ℂ := z - z₀
    have hh_lt : ‖h‖ < r := by simpa [h, mem_ball, dist_eq_norm] using hz
    let γ : ℝ → Fin n → ℂ := fun t ↦ z₀ + (t : ℂ) • h
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ hball <| by
      rw [mem_ball, dist_eq_norm]
      calc ‖γ t - z₀‖ = |t| * ‖h‖ := by simp [γ, norm_smul]
        _ ≤ 1 * ‖h‖ := by gcongr; rw [abs_of_nonneg ht.1]; exact ht.2
        _ < r := by simpa using hh_lt
    let Φ : ℝ → ℝ := fun t ↦
      ∑ k, ∑ i, ∑ j, ‖S.P k i j (γ t)‖ + ∑ i, ∑ j, ‖S.P0 i j (γ t)‖
    have hγ_cont : Continuous γ :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
    have hΦ_cont : ContinuousOn Φ (Icc 0 1) :=
      (continuousOn_sum _ fun k _ ↦ continuousOn_sum _ fun i _ ↦
        continuousOn_sum _ fun j _ ↦ ((hS.1 k i j).continuousOn.comp
          hγ_cont.continuousOn hγ_mem).norm).add
        (continuousOn_sum _ fun i _ ↦ continuousOn_sum _ fun j _ ↦
          ((hS.2 i j).continuousOn.comp hγ_cont.continuousOn hγ_mem).norm)
    obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hΦ_cont
    let M : ℝ := Φ t₁
    have hP_le : ∀ k i j, ∀ t ∈ Icc (0 : ℝ) 1, ‖S.P k i j (γ t)‖ ≤ M := fun k i j t ht ↦ by
      have h1 : ‖S.P k i j (γ t)‖ ≤ ∑ j', ‖S.P k i j' (γ t)‖ :=
        Finset.single_le_sum (fun j' _ ↦ norm_nonneg (S.P k i j' (γ t))) (Finset.mem_univ j)
      have h2 : ∑ j', ‖S.P k i j' (γ t)‖ ≤ ∑ i', ∑ j', ‖S.P k i' j' (γ t)‖ :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖S.P k i' j' (γ t)‖)
          (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h3 : ∑ i', ∑ j', ‖S.P k i' j' (γ t)‖ ≤ ∑ k', ∑ i', ∑ j', ‖S.P k' i' j' (γ t)‖ :=
        Finset.single_le_sum (f := fun k' ↦ ∑ i', ∑ j', ‖S.P k' i' j' (γ t)‖)
          (fun k' _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ k)
      exact ((h1.trans h2).trans h3).trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (ht₁ ht))
    have hP0_le : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ‖S.P0 i j (γ t)‖ ≤ M := fun i j t ht ↦ by
      have h1 : ‖S.P0 i j (γ t)‖ ≤ ∑ j', ‖S.P0 i j' (γ t)‖ :=
        Finset.single_le_sum (fun j' _ ↦ norm_nonneg (S.P0 i j' (γ t))) (Finset.mem_univ j)
      have h2 : ∑ j', ‖S.P0 i j' (γ t)‖ ≤ ∑ i', ∑ j', ‖S.P0 i' j' (γ t)‖ :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j', ‖S.P0 i' j' (γ t)‖)
          (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      exact (h1.trans h2).trans ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans (ht₁ ht))
    let F : ℝ → ℂ × (Fin n → ℂ) := fun t ↦ (u (γ t), fun j ↦ cPartial j u (γ t))
    let F' : ℝ → ℂ × (Fin n → ℂ) := fun t ↦
      (∑ j, h j * cPartial j u (γ t),
       fun j ↦ ∑ i, h i *
         (∑ k, S.P k i j (γ t) * cPartial k u (γ t) + S.P0 i j (γ t) * u (γ t)))
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ h t := fun t ↦ by
      have hsc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
      simpa [γ] using (hsc.smul_const h).const_add z₀
    have hF_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t ht ↦ by
      have hmem := hγ_mem t ht
      have h1 : HasDerivAt (fun s ↦ u (γ s)) (∑ j, h j * cPartial j u (γ t)) t := by
        have hd := ((hsol.1.differentiableAt (hΩ.mem_nhds hmem)).hasFDerivAt.restrictScalars
          ℝ).comp_hasDerivAt t (hγ_deriv t)
        simpa [Function.comp_def, fderiv_apply_eq_sum_cPartial u (γ t) h, smul_eq_mul] using hd
      have h2 : HasDerivAt (fun s j ↦ cPartial j u (γ s))
          (fun j ↦ ∑ i, h i *
            (∑ k, S.P k i j (γ t) * cPartial k u (γ t) + S.P0 i j (γ t) * u (γ t))) t := by
        rw [hasDerivAt_pi]
        intro j
        have hd := (((differentiableOn_cPartial hΩ hsol.1 j).differentiableAt
          (hΩ.mem_nhds hmem)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (hγ_deriv t)
        refine hd.congr_deriv ?_
        simp only [ContinuousLinearMap.coe_restrictScalars',
          fderiv_apply_eq_sum_cPartial (cPartial j u) (γ t) h, smul_eq_mul, ← cPartial2_def]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hsol.2 (γ t) hmem i j]
      exact h1.prodMk h2
    let K : ℝ := (∑ j, ‖h j‖) + (∑ i, ‖h i‖) * (((n : ℝ) + 1) * M)
    have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖F' t‖ ≤ K * ‖F t‖ := fun t ht ↦ by
      have ht' : t ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self ht
      have hFu : ‖u (γ t)‖ ≤ ‖F t‖ := le_max_left _ _
      have hFdu : ∀ k, ‖cPartial k u (γ t)‖ ≤ ‖F t‖ := fun k ↦
        (norm_le_pi_norm (fun j ↦ cPartial j u (γ t)) k).trans (le_max_right _ _)
      have hb1 : ‖(F' t).1‖ ≤ (∑ j, ‖h j‖) * ‖F t‖ := by
        calc ‖∑ j, h j * cPartial j u (γ t)‖
            ≤ ∑ j, ‖h j‖ * ‖cPartial j u (γ t)‖ := by
              simpa only [norm_mul] using norm_sum_le Finset.univ (fun j ↦ h j * cPartial j u (γ t))
          _ ≤ ∑ j, ‖h j‖ * ‖F t‖ := Finset.sum_le_sum fun j _ ↦ by gcongr; exact hFdu j
          _ = (∑ j, ‖h j‖) * ‖F t‖ := (Finset.sum_mul _ _ _).symm
      have hb2_j : ∀ j, ‖(F' t).2 j‖ ≤ ((∑ i, ‖h i‖) * (((n : ℝ) + 1) * M)) * ‖F t‖ := fun j ↦ by
        have hterm : ∀ i, ‖∑ k, S.P k i j (γ t) * cPartial k u (γ t) +
            S.P0 i j (γ t) * u (γ t)‖ ≤ ((n : ℝ) + 1) * M * ‖F t‖ := fun i ↦ by
          calc ‖∑ k, S.P k i j (γ t) * cPartial k u (γ t) + S.P0 i j (γ t) * u (γ t)‖
              ≤ ∑ k, ‖S.P k i j (γ t)‖ * ‖cPartial k u (γ t)‖ +
                  ‖S.P0 i j (γ t)‖ * ‖u (γ t)‖ := by
                refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_mul]))
                simpa only [norm_mul] using norm_sum_le Finset.univ
                  (fun k ↦ S.P k i j (γ t) * cPartial k u (γ t))
            _ ≤ ∑ _k : Fin n, M * ‖F t‖ + M * ‖F t‖ := by
                gcongr with k; exacts [hP_le k i j t ht', hFdu k, hP0_le i j t ht']
            _ = ((n : ℝ) + 1) * M * ‖F t‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
        calc ‖(F' t).2 j‖
            ≤ ∑ i, ‖h i‖ * ‖∑ k, S.P k i j (γ t) * cPartial k u (γ t) +
                S.P0 i j (γ t) * u (γ t)‖ := by
              simpa only [norm_mul] using norm_sum_le Finset.univ
                (fun i ↦ h i * (∑ k, S.P k i j (γ t) * cPartial k u (γ t) +
                  S.P0 i j (γ t) * u (γ t)))
          _ ≤ ∑ i, ‖h i‖ * (((n : ℝ) + 1) * M * ‖F t‖) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm i) (norm_nonneg _)
          _ = ((∑ i, ‖h i‖) * (((n : ℝ) + 1) * M)) * ‖F t‖ := by rw [← Finset.sum_mul]; ring
      exact max_le
        (hb1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
          (norm_nonneg _)))
        (((pi_norm_le_iff_of_nonneg (by positivity)).mpr hb2_j).trans
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)))
    have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hF_deriv t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (by ext <;> simp [F, γ, hu₀, ← cGrad_apply, hgrad₀]) hbound
    simpa [F, γ, h] using congrArg Prod.fst (hzero 1 (right_mem_Icc.mpr zero_le_one))
  exact Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn hΩ hconn hsol.1 hz₀
    (mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self hr)) hball_zero)

end SchwarzianPDE

/-- The `(n + 1) × (n + 1)` Wronskian matrix of a family `u : Fin (n + 1) → (Fin n → ℂ) → ℂ`
at `z`, with row `0` given by `u α z` and row `i.succ` given by `∂_i u_α(z)`. -/
@[nolint defsWithUnderscore]
def wronskianMatrix {n : ℕ} (u : Fin (n + 1) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of (Fin.cases (fun α ↦ u α z) (fun i α ↦ cPartial i (u α) z))

lemma wronskianMatrix_def {n : ℕ} (u : Fin (n + 1) → (Fin n → ℂ) → ℂ) (z : Fin n → ℂ) :
    wronskianMatrix u z =
      Matrix.of (Fin.cases (fun α ↦ u α z) (fun i α ↦ cPartial i (u α) z)) := by rfl

@[simp] lemma wronskianMatrix_apply_zero {n : ℕ} (u : Fin (n + 1) → (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (α : Fin (n + 1)) : wronskianMatrix u z 0 α = u α z := by rfl

@[simp] lemma wronskianMatrix_apply_succ {n : ℕ} (u : Fin (n + 1) → (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) (i : Fin n) (α : Fin (n + 1)) :
    wronskianMatrix u z i.succ α = cPartial i (u α) z := by rfl

/-- The Wronskian determinant of any `n + 1` linearly independent solutions of a holomorphic
Schwarzian PDE system on an open preconnected set `Ω` never vanishes on `Ω`. -/
theorem wronskianMatrix_det_ne_zero {n : ℕ} {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hS : S.HolomorphicOn Ω)
    {u : Fin (n + 1) → (Fin n → ℂ) → ℂ} (hsol : ∀ α, S.IsSolution Ω (u α))
    (hli : LinearIndependent ℂ (fun α ↦ Set.domRestrict Ω (u α))) :
    ∀ z ∈ Ω, (wronskianMatrix u z).det ≠ 0 := by
  intro z hz hdet
  obtain ⟨c, hcne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let v : (Fin n → ℂ) → ℂ := fun w ↦ ∑ α, c α * u α w
  have hv_z : v z = 0 := by simpa [v, Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul 0
  have hgrad_z : cGrad v z = 0 := by
    ext i
    have hcpi : cPartial i v z = ∑ α, c α * cPartial i (u α) z := by
      rw [show v = fun w ↦ ∑ α, (fun x ↦ c α * u α x) w from rfl,
        cPartial_sum Finset.univ (fun α _ ↦ (hsol α).1.differentiableAt (hΩ.mem_nhds hz)
          |>.const_mul (c α)) i]
      exact Finset.sum_congr rfl fun α _ ↦ cPartial_const_mul (c α) i
    rw [cGrad_apply, hcpi]
    simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hmul i.succ
  have hv_zero := S.eq_zero_of_eq_zero_of_cGrad_eq_zero hΩ hconn
    (S.isSolution_sum hΩ c hsol) hz hv_z hgrad_z hS
  have hlin : ∑ α, c α • Set.domRestrict Ω (u α) = 0 := by
    ext ⟨w, hw⟩; simpa [v, Finset.sum_apply, smul_eq_mul] using hv_zero w hw
  exact hcne (funext ((Fintype.linearIndependent_iff.mp hli) c hlin))

/-- Every first partial derivative of the Wronskian determinant of `n + 1` solutions of a
canonical Schwarzian PDE system vanishes on `Ω`. -/
theorem cPartial_det_wronskianMatrix_eq_zero {n : ℕ} {S : SchwarzianPDE n}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hcan : S.IsCanonical Ω)
    {u : Fin (n + 1) → (Fin n → ℂ) → ℂ} (hsol : ∀ α, S.IsSolution Ω (u α)) :
    ∀ z ∈ Ω, ∀ j, cPartial j (fun w ↦ (wronskianMatrix u w).det) z = 0 := by
  intro z hz j
  let W : (Fin n → ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := wronskianMatrix u
  have hW_entry : ∀ r α, DifferentiableAt ℂ (fun w ↦ W w r α) z := fun r α ↦
    Fin.cases ((hsol α).1.differentiableAt (hΩ.mem_nhds hz))
      (fun i ↦ (differentiableOn_cPartial hΩ (hsol α).1 i).differentiableAt (hΩ.mem_nhds hz)) r
  let detM : ContinuousMultilinearMap ℂ (fun _ : Fin (n + 1) ↦ Fin (n + 1) → ℂ) ℂ :=
    { (Matrix.detRowAlternating :
        (Fin (n + 1) → ℂ) [⋀^Fin (n + 1)]→ₗ[ℂ] ℂ).toMultilinearMap with
      cont := by
        change Continuous (fun M : Fin (n + 1) → Fin (n + 1) → ℂ ↦ (Matrix.of M).det)
        simp only [Matrix.det_apply, Matrix.of_apply]; fun_prop }
  have hW_rows : HasFDerivAt (fun w r α ↦ W w r α)
      (ContinuousLinearMap.pi fun r ↦ ContinuousLinearMap.pi fun α ↦
        fderiv ℂ (fun w ↦ W w r α) z) z :=
    hasFDerivAt_pi.mpr fun r ↦ hasFDerivAt_pi.mpr fun α ↦ (hW_entry r α).hasFDerivAt
  have hdet_fd := (detM.hasFDerivAt (fun r α ↦ W z r α)).comp z hW_rows
  have hsum : cPartial j (fun w ↦ (W w).det) z =
      ∑ r : Fin (n + 1), ((W z).updateRow r (fun α ↦ cPartial j (fun w ↦ W w r α) z)).det := by
    have heq : (fun w ↦ (W w).det) = detM ∘ fun w r α ↦ W w r α := rfl
    rw [cPartial_def, heq, hdet_fd.fderiv, ContinuousLinearMap.comp_apply,
      ContinuousMultilinearMap.linearDeriv_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change detM (Function.update (fun r' α ↦ W z r' α) r
      ((ContinuousLinearMap.pi fun r' ↦ ContinuousLinearMap.pi fun α ↦
        fderiv ℂ (fun w ↦ W w r' α) z) (Pi.single j 1) r)) =
      detM (fun row α ↦ ((W z).updateRow r (fun α ↦ cPartial j (fun w ↦ W w r α) z)) row α)
    refine congrArg (detM ·) (funext fun row ↦ funext fun α ↦ ?_)
    by_cases hrow : row = r <;> simp [hrow, Function.update, Matrix.updateRow_apply,
      ContinuousLinearMap.pi_apply, cPartial_def]
  rw [hsum, Fin.sum_univ_succ]
  have h0 : ((W z).updateRow 0 (fun α ↦ cPartial j (fun w ↦ W w 0 α) z)).det = 0 := by
    refine Matrix.det_zero_of_row_eq (Fin.succ_ne_zero j).symm ?_
    ext α; simp [W, Matrix.updateRow_apply]
  have hsucc : ∀ i : Fin n,
      ((W z).updateRow i.succ (fun α ↦ cPartial j (fun w ↦ W w i.succ α) z)).det =
        S.P i j i z * (W z).det := fun i ↦ by
    let c : Fin (n + 1) → ℂ := Fin.cases (S.P0 j i z) (fun k ↦ S.P k j i z)
    have hrow : (fun α ↦ cPartial j (fun w ↦ W w i.succ α) z) = ∑ β, c β • W z β := by
      ext α
      simp only [W, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ,
        c, Fin.cases_zero, Fin.cases_succ, wronskianMatrix_apply_zero, wronskianMatrix_apply_succ]
      change cPartial2 j i (u α) z = S.P0 j i z * u α z + ∑ k, S.P k j i z * cPartial k (u α) z
      rw [(hsol α).2 z hz j i, add_comm]
    rw [hrow, Matrix.det_updateRow_sum]
    simp [c]
  simp_rw [h0, zero_add, hsucc, ← Finset.sum_mul, hcan.1 z hz j, zero_mul]

private lemma det_wronskianMatrix_eq_const {n : ℕ} {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hcan : S.IsCanonical Ω)
    {u : Fin (n + 1) → (Fin n → ℂ) → ℂ} (hsol : ∀ α, S.IsSolution Ω (u α))
    {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Ω) :
    ∀ z ∈ Ω, (wronskianMatrix u z).det = (wronskianMatrix u z₀).det := by
  have hdiff : DifferentiableOn ℂ (fun w ↦ (wronskianMatrix u w).det) Ω := fun w hw ↦ by
    change DifferentiableWithinAt ℂ
      (fun x ↦ (Matrix.of (fun r α ↦ wronskianMatrix u x r α)).det) Ω w
    simp_rw [Matrix.det_apply]
    refine DifferentiableWithinAt.fun_sum fun σ _ ↦ DifferentiableWithinAt.const_smul ?_ _
    have hrow : ∀ r a, DifferentiableWithinAt ℂ (fun x ↦ wronskianMatrix u x r a) Ω w := fun r a ↦
      Fin.cases ((hsol a).1 w hw)
        (fun i ↦ differentiableOn_cPartial hΩ (hsol a).1 i w hw) r
    have hprod : ∀ s : Finset (Fin (n + 1)),
        DifferentiableWithinAt ℂ (fun x ↦ ∏ i ∈ s, wronskianMatrix u x (σ i) i) Ω w := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [differentiableWithinAt_const]
      | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hrow (σ a) a).fun_mul ih
    exact hprod Finset.univ
  exact eq_const_of_cPartial_eq_zero hΩ hconn hdiff
    (cPartial_det_wronskianMatrix_eq_zero hΩ hcan hsol) hz₀

/-! ### Hernández integrability identities -/

namespace SchwarzianPDE

/-- Hernández's compatibility identity `[He]` for a completely integrable canonical Schwarzian
PDE system:
`∂_m P^r_{ab} + ∑_k P^k_{ab} P^r_{mk} + δ^r_m P^0_{ab} =`
`∂_a P^r_{mb} + ∑_k P^k_{mb} P^r_{ak} + δ^r_a P^0_{mb}`. -/
theorem compat_identity {n : ℕ} {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : S.IsCompletelyIntegrableCanonical Ω) {z : Fin n → ℂ} (hz : z ∈ Ω)
    (m a b r : Fin n) :
    cPartial m (S.P r a b) z + ∑ k, S.P k a b z * S.P r m k z +
        (if r = m then (1 : ℂ) else 0) * S.P0 a b z =
      cPartial a (S.P r m b) z + ∑ k, S.P k m b z * S.P r a k z +
        (if r = a then (1 : ℂ) else 0) * S.P0 m b z := by
  obtain ⟨_, hhol, u, hsol, hli⟩ := hS
  have hW_ne := wronskianMatrix_det_ne_zero hΩ hconn hhol hsol hli z hz
  have hexpand : ∀ x y α, cPartial x (cPartial2 y b (u α)) z =
      (cPartial x (S.P0 y b) z + ∑ k, S.P k y b z * S.P0 x k z) * u α z +
      ∑ r', (cPartial x (S.P r' y b) z + ∑ k, S.P k y b z * S.P r' x k z +
        (if r' = x then (1 : ℂ) else 0) * S.P0 y b z) * cPartial r' (u α) z := by
    intro x y α
    have hev : cPartial2 y b (u α) =ᶠ[𝓝 z]
        fun w ↦ ∑ k, S.P k y b w * cPartial k (u α) w + S.P0 y b w * u α w := by
      filter_upwards [hΩ.mem_nhds hz] with w hw; exact (hsol α).2 w hw y b
    have hP_at : ∀ k, DifferentiableAt ℂ (S.P k y b) z :=
      fun k ↦ (hhol.1 k y b).differentiableAt (hΩ.mem_nhds hz)
    have hP0_at : DifferentiableAt ℂ (S.P0 y b) z := (hhol.2 y b).differentiableAt (hΩ.mem_nhds hz)
    have hu_at : DifferentiableAt ℂ (u α) z := (hsol α).1.differentiableAt (hΩ.mem_nhds hz)
    have hdu_at : ∀ k, DifferentiableAt ℂ (cPartial k (u α)) z :=
      fun k ↦ (differentiableOn_cPartial hΩ (hsol α).1 k).differentiableAt (hΩ.mem_nhds hz)
    have hterm_at : ∀ k, DifferentiableAt ℂ (fun w ↦ S.P k y b w * cPartial k (u α) w) z :=
      fun k ↦ (hP_at k).fun_mul (hdu_at k)
    rw [cPartial_def, hev.fderiv_eq, ← cPartial_def,
      cPartial_add (DifferentiableAt.fun_sum fun k _ ↦ hterm_at k) (hP0_at.fun_mul hu_at) x,
      cPartial_sum Finset.univ (fun k _ ↦ hterm_at k) x, cPartial_mul hP0_at hu_at x]
    have hsum_d : ∑ k, cPartial x (fun w ↦ S.P k y b w * cPartial k (u α) w) z =
        ∑ k, (cPartial x (S.P k y b) z * cPartial k (u α) z +
          S.P k y b z * (∑ r', S.P r' x k z * cPartial r' (u α) z + S.P0 x k z * u α z)) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [cPartial_mul (hP_at k) (hdu_at k) x, ← cPartial2_def, (hsol α).2 z hz x k]
    rw [hsum_d]
    have hcomm : ∑ k, ∑ r', S.P k y b z * (S.P r' x k z * cPartial r' (u α) z) =
        ∑ r', (∑ k, S.P k y b z * S.P r' x k z) * cPartial r' (u α) z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r' _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hconst : ∑ k, S.P k y b z * (S.P0 x k z * u α z) =
        (∑ k, S.P k y b z * S.P0 x k z) * u α z := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hdelta : S.P0 y b z * cPartial x (u α) z =
        ∑ r', ((if r' = x then (1 : ℂ) else 0) * S.P0 y b z) * cPartial r' (u α) z := by simp
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [hcomm, hconst, hdelta]; simp only [add_mul, Finset.sum_add_distrib]; abel
  let v : Fin (n + 1) → ℂ := Fin.cases
    ((cPartial m (S.P0 a b) z + ∑ k, S.P k a b z * S.P0 m k z) -
      (cPartial a (S.P0 m b) z + ∑ k, S.P k m b z * S.P0 a k z))
    (fun r' ↦ (cPartial m (S.P r' a b) z + ∑ k, S.P k a b z * S.P r' m k z +
        (if r' = m then (1 : ℂ) else 0) * S.P0 a b z) -
      (cPartial a (S.P r' m b) z + ∑ k, S.P k m b z * S.P r' a k z +
        (if r' = a then (1 : ℂ) else 0) * S.P0 m b z))
  have hv : ∀ α, ∑ row, v row * wronskianMatrix u z row α = 0 := fun α ↦ by
    have heq2 : ∀ x y, cPartial2 x y (u α) = cPartial x (cPartial y (u α)) :=
      fun x y ↦ funext fun _ ↦ cPartial2_def x y (u α) _
    have hcomm : cPartial m (cPartial2 a b (u α)) z = cPartial a (cPartial2 m b (u α)) z := by
      rw [heq2 a b, heq2 m b]
      exact cPartial2_comm hΩ (differentiableOn_cPartial hΩ (hsol α).1 b) hz m a
    have hsub := sub_eq_zero.mpr hcomm
    rw [hexpand m a α, hexpand a m α] at hsub
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cases_zero, Fin.cases_succ, wronskianMatrix_apply_zero,
      wronskianMatrix_apply_succ, sub_mul, Finset.sum_sub_distrib]
    linear_combination hsub
  exact sub_eq_zero.mp (by simpa [v] using
    vecMul_eq_zero_of_isUnit_det (isUnit_iff_ne_zero.mpr hW_ne) v hv r.succ)

/-- Explicit formula for `P^0_{ab}` of a completely integrable canonical Schwarzian PDE system
when `2 ≤ n`. -/
theorem P0_eq_of_isCompletelyIntegrableCanonical {n : ℕ} (hn : 2 ≤ n)
    {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : S.IsCompletelyIntegrableCanonical Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (a b : Fin n) :
    S.P0 a b z =
      -(1 / ((n : ℂ) - 1)) * ∑ r, cPartial r (S.P r a b) z +
        (1 / ((n : ℂ) - 1)) * ∑ r, ∑ k, S.P k r b z * S.P r a k z := by
  have hcan := hS.1
  have hhol := hS.2.1
  have hsum : ∑ r, (cPartial r (S.P r a b) z + ∑ k, S.P k a b z * S.P r r k z +
        (if r = r then (1 : ℂ) else 0) * S.P0 a b z) =
      ∑ r, (cPartial a (S.P r r b) z + ∑ k, S.P k r b z * S.P r a k z +
        (if r = a then (1 : ℂ) else 0) * S.P0 r b z) :=
    Finset.sum_congr rfl fun r _ ↦ compat_identity hΩ hconn hS hz r a b r
  have htr_lhs : ∑ r, ∑ k, S.P k a b z * S.P r r k z = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum, show ∑ r, S.P r r k z = 0 from
      (Finset.sum_congr rfl fun r _ ↦ hcan.2.1 z hz r r k).trans (hcan.1 z hz k), mul_zero]
  have htr_rhs : ∑ r, cPartial a (S.P r r b) z = 0 := by
    rw [← cPartial_sum Finset.univ
      (fun r _ ↦ (hhol.1 r r b).differentiableAt (hΩ.mem_nhds hz)) a]
    have hev : (fun w ↦ ∑ r, S.P r r b w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact (Finset.sum_congr rfl fun r _ ↦ hcan.2.1 w hw r r b).trans (hcan.1 w hw b)
    rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply]
  simp only [Finset.sum_add_distrib, ite_true, one_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    htr_lhs, add_zero, htr_rhs, zero_add] at hsum
  have hn1 : ((n : ℂ) - 1) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
  have hmul : ((n : ℂ) - 1) * S.P0 a b z =
      -(∑ r, cPartial r (S.P r a b) z) + ∑ r, ∑ k, S.P k r b z * S.P r a k z := by
    linear_combination hsum
  field_simp [hn1]; linear_combination hmul

/-- Off-diagonal formula for `P^0_{ij}` (`i ≠ j`) of a completely integrable canonical
Schwarzian PDE system. -/
theorem P0_eq_of_ne_of_isCompletelyIntegrableCanonical {n : ℕ} {S : SchwarzianPDE n}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : S.IsCompletelyIntegrableCanonical Ω) {z : Fin n → ℂ} (hz : z ∈ Ω)
    {i j : Fin n} (hij : i ≠ j) :
    S.P0 i j z =
      cPartial j (S.P i i i) z - cPartial i (S.P i i j) z +
        ∑ k, S.P k i i z * S.P i k j z - ∑ k, S.P k i j z * S.P i k i z := by
  have hcan := hS.1
  have hcompat := compat_identity hΩ hconn hS hz j i i i
  have hsymm_der : cPartial i (S.P i j i) z = cPartial i (S.P i i j) z := by
    have hev : S.P i j i =ᶠ[𝓝 z] S.P i i j := by
      filter_upwards [hΩ.mem_nhds hz] with w hw; exact hcan.2.1 w hw i j i
    rw [cPartial_def, hev.fderiv_eq, cPartial_def]
  have hsum1 : ∑ k, S.P k i i z * S.P i j k z = ∑ k, S.P k i i z * S.P i k j z :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcan.2.1 z hz i j k]
  have hsum2 : ∑ k, S.P k j i z * S.P i i k z = ∑ k, S.P k i j z * S.P i k i z :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hcan.2.1 z hz k j i, hcan.2.1 z hz i i k]
  rw [ite_eq_right hij, zero_mul, add_zero, ite_eq_left rfl, one_mul, hsymm_der, hsum1, hsum2,
    hcan.2.2 z hz j i] at hcompat
  linear_combination -hcompat

end SchwarzianPDE

private lemma cPartial_schwarzianCoeff_translate {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {z : Fin n → ℂ} (hz : z ∈ Ω) {r : ℝ} (hr : 0 < r)
    (hS : ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ k i j,
      schwarzianCoeff (fun x ↦ f (z + x)) k i j w = schwarzianCoeff f k i j (z + w))
    (m k a b : Fin n) :
    cPartial m (schwarzianCoeff (fun x ↦ f (z + x)) k a b) 0 =
      cPartial m (schwarzianCoeff f k a b) z := by
  have hev : schwarzianCoeff (fun x ↦ f (z + x)) k a b =ᶠ[𝓝 (0 : Fin n → ℂ)]
      fun x ↦ schwarzianCoeff f k a b (z + x) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with x hx; exact hS x hx k a b
  have hz' : z + 0 ∈ Ω := by simpa using hz
  rw [cPartial_def, hev.fderiv_eq, ← cPartial_def]
  simpa only [add_zero] using cPartial_translate
    ((differentiableOn_schwarzianCoeff hΩ hf k a b).differentiableAt (hΩ.mem_nhds hz')) m

/-- Hernández's formula expressing `S^0_{ab} f` in terms of `S^k_{ab} f` for any locally
biholomorphic map `f` in dimension `2 ≤ n`. -/
theorem schwarzianZeroCoeff_eq_sum_cPartial {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω)
    (hf : IsLocallyBiholomorphicOn f Ω) {z : Fin n → ℂ} (hz : z ∈ Ω) (a b : Fin n) :
    schwarzianZeroCoeff f a b z =
      -(1 / ((n : ℂ) - 1)) * ∑ r, cPartial r (schwarzianCoeff f r a b) z +
        (1 / ((n : ℂ) - 1)) * ∑ r, ∑ k,
          schwarzianCoeff f k r b z * schwarzianCoeff f r a k z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  obtain ⟨hg_bih, hS, hS0⟩ := schwarzianCoeff_translate hΩ hf hball
  have hsys := isCompletelyIntegrableCanonical_schwarzianSystem
    isOpen_ball (convex_ball 0 r) (mem_ball_self hr) hg_bih
  have hP0 := SchwarzianPDE.P0_eq_of_isCompletelyIntegrableCanonical hn isOpen_ball
    (convex_ball (0 : Fin n → ℂ) r).isPreconnected hsys (mem_ball_self hr) a b
  have h0_mem : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := mem_ball_self hr
  simp only [schwarzianSystem_P, schwarzianSystem_P0] at hP0
  rw [hS0 0 h0_mem a b, add_zero] at hP0
  simpa only [cPartial_schwarzianCoeff_translate hΩ hf hz hr hS, hS 0 h0_mem, add_zero] using hP0

/-- Off-diagonal Hernández formula for `S^0_{ij} f` (`i ≠ j`) for any locally biholomorphic
map `f`. -/
theorem schwarzianZeroCoeff_eq_of_ne {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {z : Fin n → ℂ} (hz : z ∈ Ω) {i j : Fin n} (hij : i ≠ j) :
    schwarzianZeroCoeff f i j z =
      cPartial j (schwarzianCoeff f i i i) z - cPartial i (schwarzianCoeff f i i j) z +
        ∑ k, schwarzianCoeff f k i i z * schwarzianCoeff f i k j z -
        ∑ k, schwarzianCoeff f k i j z * schwarzianCoeff f i k i z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z hz
  obtain ⟨hg_bih, hS, hS0⟩ := schwarzianCoeff_translate hΩ hf hball
  have hsys := isCompletelyIntegrableCanonical_schwarzianSystem
    isOpen_ball (convex_ball 0 r) (mem_ball_self hr) hg_bih
  have hP0 := SchwarzianPDE.P0_eq_of_ne_of_isCompletelyIntegrableCanonical isOpen_ball
    (convex_ball (0 : Fin n → ℂ) r).isPreconnected hsys (mem_ball_self hr) hij
  have h0_mem : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := mem_ball_self hr
  simp only [schwarzianSystem_P, schwarzianSystem_P0] at hP0
  rw [hS0 0 h0_mem i j, add_zero] at hP0
  simpa only [cPartial_schwarzianCoeff_translate hΩ hf hz hr hS, hS 0 h0_mem, add_zero] using hP0

/-! ### Converse of the PDE system (2.2) and composition law (2.1) -/

private lemma pow_mul_complexJacobian_eq_det_wronskianMatrix {n : ℕ}
    {u : Fin (n + 1) → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hu : ∀ α, DifferentiableAt ℂ (u α) z) (hu0 : u 0 z ≠ 0) :
    let f : (Fin n → ℂ) → (Fin n → ℂ) := fun w m ↦ u m.succ w / u 0 w
    u 0 z ^ (n + 1) * complexJacobian f z = (wronskianMatrix u z).det := by
  intro f
  let W := wronskianMatrix u z
  let c : Fin n → ℂ := fun j ↦ -(cPartial j (u 0) z / u 0 z)
  let L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
      (fun j ↦ Fin.cases (c j) (fun k ↦ if j = k then 1 else 0)))
  have hLW_col0 : ∀ j : Fin n, (L * W) j.succ 0 = 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hsum : ∑ k : Fin n, L j.succ k.succ * W k.succ 0 = cPartial j (u 0) z := by
      simp [L, W, ite_mul]
    change L j.succ 0 * W 0 0 + ∑ k : Fin n, L j.succ k.succ * W k.succ 0 = 0
    rw [hsum]; change -(cPartial j (u 0) z / u 0 z) * u 0 z + cPartial j (u 0) z = 0
    field_simp [hu0]; ring
  have hLW_sub : ∀ j m : Fin n, (L * W) j.succ m.succ = u 0 z * jacMatrix f z m j := fun j m ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    have hsum : ∑ k : Fin n, L j.succ k.succ * W k.succ m.succ = cPartial j (u m.succ) z := by
      simp [L, W, ite_mul]
    change L j.succ 0 * W 0 m.succ + ∑ k : Fin n, L j.succ k.succ * W k.succ m.succ = _
    rw [hsum, jacMatrix_apply]
    change -(cPartial j (u 0) z / u 0 z) * u m.succ z + cPartial j (u m.succ) z =
      u 0 z * cPartial j (fun w ↦ u m.succ w / u 0 w) z
    rw [cPartial_div (hu m.succ) (hu 0) hu0 j]; field_simp [hu0]; ring
  have hLW_det : (L * W).det = u 0 z ^ (n + 1) * complexJacobian f z := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : ∑ j : Fin n, (-1 : ℂ) ^ ((j.succ : ℕ)) * (L * W) j.succ 0 *
        ((L * W).submatrix j.succ.succAbove Fin.succ).det = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hLW_col0 j, mul_zero, zero_mul]
    have h00 : (L * W) 0 0 = u 0 z := by
      rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [L, W, show ∀ k : Fin n, L 0 k.succ = 0 from fun _ ↦ rfl]
    have hsub : (L * W).submatrix Fin.succ Fin.succ = u 0 z • (jacMatrix f z)ᵀ := by
      ext j m; simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.transpose_apply]; exact hLW_sub j m
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, h00, hsub,
      Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, complexJacobian_def, ← mul_assoc,
      ← pow_succ']
  rw [← hLW_det, Matrix.det_mul, det_shearingLower_eq_one c, one_mul]

private lemma isSolution_schwarzianSystem_quotient_succ {n : ℕ}
    {u : Fin (n + 1) → (Fin n → ℂ) → ℂ} {Ω₀ : Set (Fin n → ℂ)}
    (hΩ₀ : IsOpen Ω₀) (hu : ∀ α, DifferentiableOn ℂ (u α) Ω₀) (hu0_ne : ∀ w ∈ Ω₀, u 0 w ≠ 0)
    {c : ℂ} (hc : c ≠ 0)
    (hconst : ∀ w ∈ Ω₀, u 0 w ^ (n + 1) *
      complexJacobian (fun x m ↦ u m.succ x / u 0 x) w = c) :
    let f : (Fin n → ℂ) → (Fin n → ℂ) := fun x m ↦ u m.succ x / u 0 x
    IsLocallyBiholomorphicOn f Ω₀ → ∀ α, (schwarzianSystem f).IsSolution Ω₀ (u α) := by
  intro f hf_bih
  refine Fin.cases (isSolution_schwarzianSystem_of_pow_mul hΩ₀ hf_bih.1 (hu 0) hc hconst)
    fun m ↦ ?_
  have hm := isSolution_mul_schwarzianSystem hΩ₀ hf_bih (hu 0) hc hconst m
  refine ⟨hu m.succ, fun w hw a b ↦ ?_⟩
  have hev : ∀ x ∈ Ω₀, (fun y ↦ f y m * u 0 y) =ᶠ[𝓝 x] u m.succ := fun x hx ↦ by
    filter_upwards [hΩ₀.mem_nhds hx] with y hy; simp [f, div_mul_cancel₀ _ (hu0_ne y hy)]
  have h1 : ∀ a', cPartial a' (fun x ↦ f x m * u 0 x) w = cPartial a' (u m.succ) w :=
    fun a' ↦ by rw [cPartial_def, (hev w hw).fderiv_eq, cPartial_def]
  have h2 : cPartial2 a b (fun x ↦ f x m * u 0 x) w = cPartial2 a b (u m.succ) w := by
    have hev1 : cPartial b (fun x ↦ f x m * u 0 x) =ᶠ[𝓝 w] cPartial b (u m.succ) := by
      filter_upwards [hΩ₀.mem_nhds hw] with x hx
      rw [cPartial_def, (hev x hx).fderiv_eq, cPartial_def]
    rw [cPartial2_def, cPartial_def, hev1.fderiv_eq, ← cPartial_def, ← cPartial2_def]
  simpa only [schwarzianSystem_P, schwarzianSystem_P0, h1, h2, f,
    div_mul_cancel₀ _ (hu0_ne w hw)] using hm.2 w hw a b

private lemma quotient_isLocallyBiholomorphicOn_of_basis {n : ℕ} {S : SchwarzianPDE n}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hcan : S.IsCanonical Ω) (hS : S.HolomorphicOn Ω)
    {u : Fin (n + 1) → (Fin n → ℂ) → ℂ} (hsol : ∀ α, S.IsSolution Ω (u α))
    (hli : LinearIndependent ℂ (fun α ↦ Set.domRestrict Ω (u α))) :
    let Ω₀ : Set (Fin n → ℂ) := {z ∈ Ω | u 0 z ≠ 0}
    let f : (Fin n → ℂ) → (Fin n → ℂ) := fun z m ↦ u m.succ z / u 0 z
    IsOpen Ω₀ ∧ IsLocallyBiholomorphicOn f Ω₀ ∧
      (∀ z ∈ Ω₀,
        u 0 z ^ (n + 1) * complexJacobian f z = (wronskianMatrix u z).det ∧
          (wronskianMatrix u z).det ≠ 0) ∧
      (∀ z ∈ Ω₀, ∀ k i j,
        schwarzianCoeff f k i j z = S.P k i j z ∧ schwarzianZeroCoeff f i j z = S.P0 i j z) := by
  intro Ω₀ f
  have hΩ₀_open : IsOpen Ω₀ :=
    (hsol 0).1.continuousOn.isOpen_inter_preimage hΩ isClosed_singleton.isOpen_compl
  have hf_diff : DifferentiableOn ℂ f Ω₀ := fun z hz ↦ differentiableWithinAt_pi.mpr fun m ↦
    differentiableWithinAt_cdiv ((hsol m.succ).1 z hz.1 |>.mono fun _ hw ↦ hw.1)
      ((hsol 0).1 z hz.1 |>.mono fun _ hw ↦ hw.1) hz.2
  have hdet_ne := wronskianMatrix_det_ne_zero hΩ hconn hS hsol hli
  have hpow_det : ∀ z ∈ Ω₀, u 0 z ^ (n + 1) * complexJacobian f z = (wronskianMatrix u z).det ∧
      (wronskianMatrix u z).det ≠ 0 := fun z hz ↦
    ⟨pow_mul_complexJacobian_eq_det_wronskianMatrix
      (fun α ↦ (hsol α).1.differentiableAt (hΩ.mem_nhds hz.1)) hz.2, hdet_ne z hz.1⟩
  have hf_bih : IsLocallyBiholomorphicOn f Ω₀ := by
    rw [isLocallyBiholomorphicOn_iff]
    refine ⟨hf_diff, fun z hz hJz ↦ ?_⟩
    obtain ⟨heq, hne⟩ := hpow_det z hz; rw [hJz, mul_zero] at heq; exact hne heq.symm
  have hcoeff : ∀ z ∈ Ω₀, ∀ k i j,
      schwarzianCoeff f k i j z = S.P k i j z ∧ schwarzianZeroCoeff f i j z = S.P0 i j z := by
    intro z hz k i j
    have hconst : ∀ w ∈ Ω₀, u 0 w ^ (n + 1) * complexJacobian f w = (wronskianMatrix u z).det :=
      fun w hw ↦ (hpow_det w hw).1.trans (det_wronskianMatrix_eq_const hΩ hconn hcan hsol hz.1
        w hw.1)
    have hu_sf := isSolution_schwarzianSystem_quotient_succ hΩ₀_open
      (fun α ↦ (hsol α).1.mono fun _ hw ↦ hw.1) (fun _ hw ↦ hw.2) (hdet_ne z hz.1) hconst hf_bih
    let v : Fin (n + 1) → ℂ := Fin.cases
      (schwarzianZeroCoeff f i j z - S.P0 i j z)
      (fun r ↦ schwarzianCoeff f r i j z - S.P r i j z)
    have hv : ∀ α, ∑ row, v row * wronskianMatrix u z row α = 0 := fun α ↦ by
      have h1 := (hu_sf α).2 z hz i j
      have h2 := (hsol α).2 z hz.1 i j
      simp only [schwarzianSystem_P, schwarzianSystem_P0] at h1
      change cPartial2 i j (u α) z =
        ∑ r, schwarzianCoeff f r i j z * cPartial r (u α) z + schwarzianZeroCoeff f i j z * u α z
        at h1
      rw [Fin.sum_univ_succ]
      simp only [v, Fin.cases_zero, Fin.cases_succ, wronskianMatrix_apply_zero,
        wronskianMatrix_apply_succ, sub_mul, Finset.sum_sub_distrib]
      linear_combination h2 - h1
    have hv0 := vecMul_eq_zero_of_isUnit_det (isUnit_iff_ne_zero.mpr (hdet_ne z hz.1)) v hv
    exact ⟨sub_eq_zero.mp (by simpa [v] using hv0 k.succ),
      sub_eq_zero.mp (by simpa [v] using hv0 0)⟩
  exact ⟨hΩ₀_open, hf_bih, hpow_det, hcoeff⟩

/-- Converse of the Schwarzian PDE system (2.2): for any completely integrable canonical system
`S` on an open preconnected set `Ω` with solution basis `u`, the quotient map
`f_m = u_{m+1} / u_0` is locally biholomorphic on `{z ∈ Ω | u_0 z ≠ 0}`, satisfies
`u_0^(n+1) J_f = det W ≠ 0`, and has Schwarzian coefficients equal to `S`. -/
theorem exists_isLocallyBiholomorphicOn_eq_of_isCompletelyIntegrableCanonical {n : ℕ}
    {S : SchwarzianPDE n} {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : S.IsCompletelyIntegrableCanonical Ω) :
    ∃ u : Fin (n + 1) → (Fin n → ℂ) → ℂ,
      (∀ α, S.IsSolution Ω (u α)) ∧
      LinearIndependent ℂ (fun α ↦ Set.domRestrict Ω (u α)) ∧
      IsOpen {z ∈ Ω | u 0 z ≠ 0} ∧
      IsLocallyBiholomorphicOn (fun z m ↦ u m.succ z / u 0 z) {z ∈ Ω | u 0 z ≠ 0} ∧
      (∀ z ∈ Ω, u 0 z ≠ 0 →
        u 0 z ^ (n + 1) *
            complexJacobian (fun w m ↦ u m.succ w / u 0 w) z = (wronskianMatrix u z).det ∧
          (wronskianMatrix u z).det ≠ 0) ∧
      (∀ z ∈ Ω, u 0 z ≠ 0 → ∀ k i j,
        schwarzianCoeff (fun w m ↦ u m.succ w / u 0 w) k i j z = S.P k i j z ∧
        schwarzianZeroCoeff (fun w m ↦ u m.succ w / u 0 w) i j z = S.P0 i j z) := by
  obtain ⟨hcan, hhol, u, hsol, hli⟩ := hS
  obtain ⟨hopen, hbih, hdet, hcoeff⟩ :=
    quotient_isLocallyBiholomorphicOn_of_basis hΩ hconn hcan hhol hsol hli
  exact ⟨u, hsol, hli, hopen, hbih, fun z hz h0 ↦ hdet z ⟨hz, h0⟩,
    fun z hz h0 ↦ hcoeff z ⟨hz, h0⟩⟩

/-- Local version of the converse of (2.2): around any `z₀ ∈ Ω`, a completely integrable
canonical Schwarzian PDE system `S` equals `schwarzianSystem f` on an open neighborhood of `z₀`
for some locally biholomorphic map `f`. -/
theorem exists_nhds_isLocallyBiholomorphicOn_schwarzianSystem_eq {n : ℕ} {S : SchwarzianPDE n}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (hS : S.IsCompletelyIntegrableCanonical Ω) {z₀ : Fin n → ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ U ⊆ Ω, IsOpen U ∧ z₀ ∈ U ∧ ∃ f : (Fin n → ℂ) → (Fin n → ℂ),
      IsLocallyBiholomorphicOn f U ∧
      ∀ z ∈ U, ∀ k i j,
        schwarzianCoeff f k i j z = S.P k i j z ∧ schwarzianZeroCoeff f i j z = S.P0 i j z := by
  obtain ⟨hcan, hhol, u, hsol, hli⟩ := hS
  have hW_ne := wronskianMatrix_det_ne_zero hΩ hconn hhol hsol hli z₀ hz₀
  have hex_α : ∃ α : Fin (n + 1), u α z₀ ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hW_ne (Matrix.det_eq_zero_of_row_eq_zero 0 hnone)
  obtain ⟨α, hα⟩ := hex_α
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 α
  let u' : Fin (n + 1) → (Fin n → ℂ) → ℂ := u ∘ σ
  obtain ⟨hopen, hbih, _, hcoeff⟩ := quotient_isLocallyBiholomorphicOn_of_basis hΩ hconn hcan hhol
    (fun β ↦ hsol (σ β)) (hli.comp σ σ.injective)
  refine ⟨{z ∈ Ω | u' 0 z ≠ 0}, fun _ hz ↦ hz.1, hopen, ⟨hz₀, by simpa [u', σ] using hα⟩,
    fun z m ↦ u' m.succ z / u' 0 z, hbih, hcoeff⟩

/-- Composition law `(2.1)` for Oda's Schwarzian coefficients:
`S^k_{ij}(g ∘ f)(z) = S^k_{ij} f(z) + ∑_{l,m,r} S^r_{lm} g(f(z)) (∂_i f_l)(∂_j f_m)(Df⁻¹)_{kr}`. -/
theorem schwarzianCoeff_comp {n : ℕ} {f g : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω₁ Ω₂ : Set (Fin n → ℂ)} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hg : IsLocallyBiholomorphicOn g Ω₂) (hf : IsLocallyBiholomorphicOn f Ω₁)
    (hmap : MapsTo f Ω₁ Ω₂) {z : Fin n → ℂ} (hz : z ∈ Ω₁) (k i j : Fin n) :
    schwarzianCoeff (g ∘ f) k i j z =
      schwarzianCoeff f k i j z +
        ∑ l, ∑ m, ∑ r,
          schwarzianCoeff g r l m (f z) * jacMatrix f z l i * jacMatrix f z m j *
            (jacMatrix f z)⁻¹ k r := by
  let A := jacMatrix f z
  let B := jacMatrix g (f z)
  have hA : IsUnit A.det := hf.2 z hz
  have hB : IsUnit B.det := hg.2 (f z) (hmap hz)
  have hA_eq : ∀ l q, cPartial q (fun w ↦ f w l) z = A l q := fun _ _ ↦ rfl
  have hB_eq : ∀ p m, cPartial m (fun y ↦ g y p) (f z) = B p m := fun _ _ ↦ rfl
  have hgf_inv : (jacMatrix (g ∘ f) z)⁻¹ = A⁻¹ * B⁻¹ := by
    rw [jacMatrix_comp (hg.1.differentiableAt (hΩ₂.mem_nhds (hmap hz)))
      (hf.1.differentiableAt (hΩ₁.mem_nhds hz)), Matrix.mul_inv_rev]
  have hf_coord : ∀ m, DifferentiableOn ℂ (fun x ↦ f x m) Ω₁ := fun m x hx ↦
    (cProj m).differentiableAt.comp_differentiableWithinAt x (hf.1 x hx)
  have hg_coord : ∀ p, DifferentiableOn ℂ (fun y ↦ g y p) Ω₂ := fun p y hy ↦
    (cProj p).differentiableAt.comp_differentiableWithinAt y (hg.1 y hy)
  have h2_comp : ∀ p, cPartial2 i j (fun x ↦ (g ∘ f) x p) z =
      ∑ m, (cPartial2 i j (fun x ↦ f x m) z * B p m +
        A m j * ∑ l, A l i * cPartial2 l m (fun y ↦ g y p) (f z)) := fun p ↦ by
    have hev : cPartial j (fun x ↦ (g ∘ f) x p) =ᶠ[𝓝 z]
        fun x ↦ ∑ m, cPartial j (fun w ↦ f w m) x * cPartial m (fun y ↦ g y p) (f x) := by
      filter_upwards [hΩ₁.mem_nhds hz] with x hx
      simpa only [Function.comp_def, smul_eq_mul] using
        cPartial_comp ((hg_coord p).differentiableAt (hΩ₂.mem_nhds (hmap hx)))
          (hf.1.differentiableAt (hΩ₁.mem_nhds hx)) j
    have hf1_at : ∀ m, DifferentiableAt ℂ (fun x ↦ cPartial j (fun w ↦ f w m) x) z :=
      fun m ↦ (differentiableOn_cPartial hΩ₁ (hf_coord m) j).differentiableAt (hΩ₁.mem_nhds hz)
    have hg1_at : ∀ m, DifferentiableAt ℂ (fun x ↦ cPartial m (fun y ↦ g y p) (f x)) z :=
      fun m ↦ ((differentiableOn_cPartial hΩ₂ (hg_coord p) m).differentiableAt
        (hΩ₂.mem_nhds (hmap hz))).comp z (hf.1.differentiableAt (hΩ₁.mem_nhds hz))
    rw [cPartial2_def, cPartial_def, hev.fderiv_eq, ← cPartial_def,
      cPartial_sum Finset.univ (fun m _ ↦ (hf1_at m).fun_mul (hg1_at m)) i]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [cPartial_mul (hf1_at m) (hg1_at m) i, ← cPartial2_def]
    have hcomp_m : cPartial i (fun x ↦ cPartial m (fun y ↦ g y p) (f x)) z =
        ∑ l, A l i * cPartial2 l m (fun y ↦ g y p) (f z) := by
      rw [show (fun x ↦ cPartial m (fun y ↦ g y p) (f x)) =
        (cPartial m (fun y ↦ g y p)) ∘ f from rfl,
        cPartial_comp ((differentiableOn_cPartial hΩ₂ (hg_coord p) m).differentiableAt
          (hΩ₂.mem_nhds (hmap hz))) (hf.1.differentiableAt (hΩ₁.mem_nhds hz)) i]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [smul_eq_mul, hA_eq l i, ← cPartial2_def]
    rw [hcomp_m, hA_eq m j, hB_eq p m]
  have hterm1 : ∑ p, cPartial2 i j (fun x ↦ (g ∘ f) x p) z * (jacMatrix (g ∘ f) z)⁻¹ k p =
      ∑ m, cPartial2 i j (fun x ↦ f x m) z * A⁻¹ k m +
        ∑ l, ∑ m, ∑ r, (∑ p, cPartial2 l m (fun y ↦ g y p) (f z) * B⁻¹ r p) *
          A l i * A m j * A⁻¹ k r := by
    simp_rw [h2_comp, hgf_inv, Matrix.mul_apply, Finset.sum_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      calc ∑ m, ∑ p, cPartial2 i j (fun x ↦ f x m) z * B p m * ∑ r, A⁻¹ k r * B⁻¹ r p
          = ∑ m, ∑ r, cPartial2 i j (fun x ↦ f x m) z * A⁻¹ k r * (∑ p, B⁻¹ r p * B p m) := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦ by ring
        _ = ∑ m, ∑ r, cPartial2 i j (fun x ↦ f x m) z * A⁻¹ k r *
              (if r = m then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            have hinv := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M r m)
              (Matrix.nonsing_inv_mul B hB)
            simpa [Matrix.mul_apply, Matrix.one_apply] using
              congrArg (cPartial2 i j (fun x ↦ f x m) z * A⁻¹ k r * ·) hinv
        _ = ∑ m, cPartial2 i j (fun x ↦ f x m) z * A⁻¹ k m := by simp
    · let term : Fin n → Fin n → Fin n → Fin n → ℂ := fun p m l r ↦
        cPartial2 l m (fun y ↦ g y p) (f z) * B⁻¹ r p * A l i * A m j * A⁻¹ k r
      have hL : ∑ p, ∑ m, A m j * (∑ l, A l i * cPartial2 l m (fun y ↦ g y p) (f z)) *
            ∑ r, A⁻¹ k r * B⁻¹ r p = ∑ p, ∑ m, ∑ l, ∑ r, term p m l r :=
        Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦ by
          rw [Finset.mul_sum]
          refine (Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [term]; ring).trans Finset.sum_comm
      change ∑ p, ∑ m, (A m j * ∑ l, A l i * cPartial2 l m (fun y ↦ g y p) (f z)) *
            ∑ r, A⁻¹ k r * B⁻¹ r p =
          ∑ l, ∑ m, ∑ r, ∑ p, term p m l r
      rw [hL]
      calc ∑ p, ∑ m, ∑ l, ∑ r, term p m l r
          = ∑ m, ∑ p, ∑ l, ∑ r, term p m l r := Finset.sum_comm
        _ = ∑ m, ∑ l, ∑ p, ∑ r, term p m l r := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ l, ∑ m, ∑ p, ∑ r, term p m l r := Finset.sum_comm
        _ = ∑ l, ∑ m, ∑ r, ∑ p, term p m l r :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hJf_ne : complexJacobian f z ≠ 0 := by rw [complexJacobian_def]; exact hA.ne_zero
  have hJg_ne : complexJacobian g (f z) ≠ 0 := by rw [complexJacobian_def]; exact hB.ne_zero
  have hlog_comp : ∀ q : Fin n,
      cPartial q (complexJacobian (g ∘ f)) z / complexJacobian (g ∘ f) z =
        cPartial q (complexJacobian f) z / complexJacobian f z +
          ∑ s, A s q * (cPartial s (complexJacobian g) (f z) / complexJacobian g (f z)) := by
    intro q
    have hev : complexJacobian (g ∘ f) =ᶠ[𝓝 z]
        fun x ↦ complexJacobian g (f x) * complexJacobian f x := by
      filter_upwards [hΩ₁.mem_nhds hz] with x hx
      exact complexJacobian_comp (hg.1.differentiableAt (hΩ₂.mem_nhds (hmap hx)))
        (hf.1.differentiableAt (hΩ₁.mem_nhds hx))
    have hJg_at : DifferentiableAt ℂ (fun x ↦ complexJacobian g (f x)) z :=
      ((differentiableOn_complexJacobian hΩ₂ hg.1).differentiableAt
        (hΩ₂.mem_nhds (hmap hz))).comp z (hf.1.differentiableAt (hΩ₁.mem_nhds hz))
    have hJf_at : DifferentiableAt ℂ (complexJacobian f) z :=
      (differentiableOn_complexJacobian hΩ₁ hf.1).differentiableAt (hΩ₁.mem_nhds hz)
    have hcomp_q : cPartial q (fun x ↦ complexJacobian g (f x)) z =
        ∑ s, A s q * cPartial s (complexJacobian g) (f z) := by
      rw [show (fun x ↦ complexJacobian g (f x)) = complexJacobian g ∘ f from rfl,
        cPartial_comp ((differentiableOn_complexJacobian hΩ₂ hg.1).differentiableAt
          (hΩ₂.mem_nhds (hmap hz))) (hf.1.differentiableAt (hΩ₁.mem_nhds hz)) q]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_eq_mul, hA_eq s q]
    rw [cPartial_def, hev.fderiv_eq, ← cPartial_def, cPartial_mul hJg_at hJf_at q, hcomp_q,
      complexJacobian_comp (hg.1.differentiableAt (hΩ₂.mem_nhds (hmap hz)))
        (hf.1.differentiableAt (hΩ₁.mem_nhds hz)), Finset.sum_mul, add_div, Finset.sum_div,
      add_comm]
    congr 1
    · field_simp [hJf_ne, hJg_ne]
    · exact Finset.sum_congr rfl fun s _ ↦ by field_simp [hJf_ne, hJg_ne]
  have hinvA : ∀ q, ∑ l, A⁻¹ k l * A l q = if k = q then (1 : ℂ) else 0 := fun q ↦ by
    simpa [Matrix.mul_apply, Matrix.one_apply] using
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M k q) (Matrix.nonsing_inv_mul A hA)
  have hsum_d1 : ∑ l, ∑ m, ∑ r,
      (if r = l then (1 : ℂ) else 0) * (cPartial m (complexJacobian g) (f z) /
        complexJacobian g (f z)) * A l i * A m j * A⁻¹ k r =
      (if k = i then (1 : ℂ) else 0) *
        ∑ m, A m j * (cPartial m (complexJacobian g) (f z) / complexJacobian g (f z)) := by
    calc ∑ l, ∑ m, ∑ r, (if r = l then (1 : ℂ) else 0) *
            (cPartial m (complexJacobian g) (f z) / complexJacobian g (f z)) *
            A l i * A m j * A⁻¹ k r
        = (∑ l, A⁻¹ k l * A l i) *
            ∑ m, A m j * (cPartial m (complexJacobian g) (f z) / complexJacobian g (f z)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      _ = _ := by rw [hinvA i]
  have hsum_d2 : ∑ l, ∑ m, ∑ r,
      (if r = m then (1 : ℂ) else 0) * (cPartial l (complexJacobian g) (f z) /
        complexJacobian g (f z)) * A l i * A m j * A⁻¹ k r =
      (if k = j then (1 : ℂ) else 0) *
        ∑ l, A l i * (cPartial l (complexJacobian g) (f z) / complexJacobian g (f z)) := by
    calc ∑ l, ∑ m, ∑ r, (if r = m then (1 : ℂ) else 0) *
            (cPartial l (complexJacobian g) (f z) / complexJacobian g (f z)) *
            A l i * A m j * A⁻¹ k r
        = (∑ m, A⁻¹ k m * A m j) *
            ∑ l, A l i * (cPartial l (complexJacobian g) (f z) / complexJacobian g (f z)) := by
          rw [Finset.sum_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          ring
      _ = _ := by rw [hinvA j]
  simp only [schwarzianCoeff_def, hterm1, hlog_comp]
  have hrhs : ∑ l, ∑ m, ∑ r,
      (∑ p, cPartial2 l m (fun w ↦ g w p) (f z) * B⁻¹ r p -
        1 / ((n : ℂ) + 1) * ((if r = l then (1 : ℂ) else 0) *
            (cPartial m (complexJacobian g) (f z) / complexJacobian g (f z)) +
          (if r = m then (1 : ℂ) else 0) *
            (cPartial l (complexJacobian g) (f z) / complexJacobian g (f z)))) *
        A l i * A m j * A⁻¹ k r =
      (∑ l, ∑ m, ∑ r, (∑ p, cPartial2 l m (fun y ↦ g y p) (f z) * B⁻¹ r p) *
          A l i * A m j * A⁻¹ k r) -
        1 / ((n : ℂ) + 1) * ((if k = i then (1 : ℂ) else 0) *
            ∑ m, A m j * (cPartial m (complexJacobian g) (f z) / complexJacobian g (f z)) +
          (if k = j then (1 : ℂ) else 0) *
            ∑ l, A l i * (cPartial l (complexJacobian g) (f z) / complexJacobian g (f z))) := by
    simp only [sub_mul, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hfactor : ∀ (f' : Fin n → Fin n → Fin n → ℂ) (R : ℂ),
        ∑ l, ∑ m, ∑ r, f' l m r = R →
        ∑ l, ∑ m, ∑ r, 1 / ((n : ℂ) + 1) * f' l m r = 1 / ((n : ℂ) + 1) * R := by
      intro f' R hR
      rw [← hR, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm
    have hf1 := hfactor _ _ hsum_d1
    have hf2 := hfactor _ _ hsum_d2
    simp only [mul_assoc] at hf1 hf2 ⊢
    rw [hf1, hf2]
  rw [hrhs]
  ring

private lemma isLocallyBiholomorphicOn_affine {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : IsUnit A.det) (b : Fin n → ℂ) :
    let T : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ A *ᵥ w + b
    IsLocallyBiholomorphicOn T Set.univ ∧
      (∀ w, jacMatrix T w = A) ∧
      (∀ w k i j, schwarzianCoeff T k i j w = 0) := by
  intro T
  let AL : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
    { toLinearMap := A.mulVecLin
      cont := LinearMap.continuous_of_finiteDimensional _ }
  have hT_diff : Differentiable ℂ T := AL.differentiable.add (differentiable_const b)
  have hjac : ∀ w, jacMatrix T w = A := fun w ↦ by
    ext l m
    have hfd : HasFDerivAt T AL w := AL.hasFDerivAt.add_const b
    rw [jacMatrix_apply, cPartial_apply_coord (hT_diff w) l m, hfd.fderiv]
    simp [AL, Matrix.mulVec_single]
  have hT_bih : IsLocallyBiholomorphicOn T Set.univ :=
    ⟨hT_diff.differentiableOn, fun w _ ↦ by rw [hjac w]; exact hA⟩
  have hS : ∀ w k i j, schwarzianCoeff T k i j w = 0 := fun w k i j ↦ by
    have h2 : ∀ l, cPartial2 i j (fun x ↦ T x l) w = 0 := fun l ↦ by
      have hc : cPartial j (fun y ↦ T y l) = fun _ ↦ A l j := by
        ext x; rw [← jacMatrix_apply, hjac x]
      rw [cPartial2_def, hc, cPartial_def, fderiv_const_apply, zero_apply]
    have hJ : (complexJacobian T) = fun _ ↦ A.det := by
      ext x; rw [complexJacobian_def, hjac x]
    have hJ1 : ∀ m, cPartial m (complexJacobian T) w = 0 := fun m ↦ by
      rw [hJ, cPartial_def, fderiv_const_apply, zero_apply]
    simp [schwarzianCoeff_def, h2, hJ1]
  exact ⟨hT_bih, hjac, hS⟩

/-- Invariance of Oda's Schwarzian coefficients under left composition with an invertible
affine map `w ↦ A *ᵥ w + b`. -/
theorem schwarzianCoeff_linear_comp {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A.det) (b : Fin n → ℂ)
    {z : Fin n → ℂ} (hz : z ∈ Ω) (k i j : Fin n) :
    schwarzianCoeff (fun w ↦ A *ᵥ f w + b) k i j z = schwarzianCoeff f k i j z := by
  obtain ⟨hT_bih, _, hTS⟩ := isLocallyBiholomorphicOn_affine A hA b
  have hcomp := schwarzianCoeff_comp hΩ isOpen_univ hT_bih hf (mapsTo_univ f Ω) hz k i j
  simpa [Function.comp_def, hTS] using hcomp

/-- Transformation of Oda's Schwarzian coefficients under dilation `z ↦ s⁻¹ • f (s • z)`. -/
theorem schwarzianCoeff_dilation {n : ℕ} {f : (Fin n → ℂ) → (Fin n → ℂ)}
    {Ω : Set (Fin n → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {s : ℂ} (hs : s ≠ 0) {z : Fin n → ℂ} (hz : s • z ∈ Ω) (k i j : Fin n) :
    schwarzianCoeff (fun w ↦ s⁻¹ • f (s • w)) k i j z =
      s * schwarzianCoeff f k i j (s • z) := by
  let Ω' : Set (Fin n → ℂ) := (fun w : Fin n → ℂ ↦ s • w) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage (continuous_const_smul s)
  let A : Matrix (Fin n) (Fin n) ℂ := s • (1 : Matrix (Fin n) (Fin n) ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ := s⁻¹ • (1 : Matrix (Fin n) (Fin n) ℂ)
  have hA_det : IsUnit A.det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hs)
  have hB_det : IsUnit B.det := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero n (inv_ne_zero hs))
  obtain ⟨hA_bih, hA_jac, hA_S⟩ := isLocallyBiholomorphicOn_affine A hA_det 0
  have hA_eq : (fun w ↦ A *ᵥ w + 0) = fun w ↦ s • w := by ext w l; simp [A, Matrix.smul_mulVec]
  have hB_eq : (fun w ↦ B *ᵥ f (s • w) + 0) = fun w ↦ s⁻¹ • f (s • w) := by
    ext w l; simp [B, Matrix.smul_mulVec]
  rw [hA_eq] at hA_bih hA_jac hA_S
  have hsc_bih : IsLocallyBiholomorphicOn (fun w ↦ s • w) Ω' :=
    ⟨hA_bih.1.mono (subset_univ _), fun w _ ↦ hA_bih.2 w (mem_univ w)⟩
  have hmap : MapsTo (fun w : Fin n → ℂ ↦ s • w) Ω' Ω := fun _ hw ↦ hw
  have hinner_bih := isLocallyBiholomorphicOn_comp hΩ' hΩ hf hsc_bih hmap
  have hleft : schwarzianCoeff (fun w ↦ s⁻¹ • f (s • w)) k i j z =
      schwarzianCoeff (f ∘ (fun w ↦ s • w)) k i j z := by
    have hl := schwarzianCoeff_linear_comp hΩ' hinner_bih hB_det 0 hz k i j
    change schwarzianCoeff (fun w ↦ B *ᵥ f (s • w) + 0) k i j z = _ at hl
    rwa [hB_eq] at hl
  have hAinv : A⁻¹ = B := Matrix.inv_eq_right_inv (by
    ext l m; by_cases hlm : l = m <;> simp [A, B, Matrix.mul_apply, Matrix.one_apply, hlm,
      mul_inv_cancel₀ hs])
  rw [hleft, schwarzianCoeff_comp hΩ' hΩ hf hsc_bih hmap hz k i j, hA_S, zero_add, hA_jac z, hAinv]
  calc ∑ l, ∑ m, ∑ r, schwarzianCoeff f r l m (s • z) * A l i * A m j * B k r
      = ∑ l, ∑ m, ∑ r, schwarzianCoeff f r l m (s • z) *
          (if l = i then s else 0) * (if m = j then s else 0) *
          (if k = r then s⁻¹ else 0) :=
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
          Finset.sum_congr rfl fun r _ ↦ by simp [A, B, Matrix.one_apply]
    _ = schwarzianCoeff f k i j (s • z) * s * s * s⁻¹ := by
        rw [Finset.sum_eq_single i (fun l _ hl ↦ by simp [hl])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]
        rw [Finset.sum_eq_single j (fun m _ hm ↦ by simp [hm])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        rw [Finset.sum_eq_single k (fun r _ hr ↦ by simp [hr.symm])
          (fun hk ↦ absurd (Finset.mem_univ k) hk)]
        simp
    _ = s * schwarzianCoeff f k i j (s • z) := by
        rw [mul_assoc _ s s⁻¹, mul_inv_cancel₀ hs, mul_one, mul_comm]

/-! ### Möbius transformations, Oda's characterization (n ≥ 2), and n = 1 witness -/

/-- Homogeneous linear form `l_i(z) = A_{i,0} + ∑_{j=1}^n A_{i,j} z_j`. -/
@[nolint defsWithUnderscore]
def moebiusLinearForm {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) (z : Fin n → ℂ) : ℂ :=
  A i 0 + ∑ j : Fin n, A i j.succ * z j

/-- Multivariate Möbius transformation `M(z) = (l_1(z)/l_0(z), ..., l_n(z)/l_0(z))`. -/
@[nolint defsWithUnderscore]
def moebiusTransform {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (z : Fin n → ℂ) : Fin n → ℂ :=
  fun m ↦ moebiusLinearForm A m.succ z / moebiusLinearForm A 0 z

lemma moebiusLinearForm_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (i : Fin (n + 1)) (z : Fin n → ℂ) :
    moebiusLinearForm A i z = A i 0 + ∑ j : Fin n, A i j.succ * z j := by rfl

lemma moebiusTransform_def {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (z : Fin n → ℂ) :
    moebiusTransform A z =
      fun m ↦ moebiusLinearForm A m.succ z / moebiusLinearForm A 0 z := by rfl

@[simp] lemma moebiusTransform_apply {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (z : Fin n → ℂ) (m : Fin n) :
    moebiusTransform A z m = moebiusLinearForm A m.succ z / moebiusLinearForm A 0 z := by rfl

private lemma differentiable_moebiusLinearForm {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (α : Fin (n + 1)) :
    Differentiable ℂ (moebiusLinearForm A α) :=
  (differentiable_const _).add
    (Differentiable.fun_sum fun j _ ↦ (differentiable_const _).mul (differentiable_apply j))

private lemma cPartial_moebiusLinearForm {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (α : Fin (n + 1)) (i : Fin n) (z : Fin n → ℂ) :
    cPartial i (moebiusLinearForm A α) z = A α i.succ := by
  have hs : HasFDerivAt (fun w : Fin n → ℂ ↦ ∑ j : Fin n, A α j.succ * w j)
      (∑ j : Fin n, A α j.succ • cProj j) z :=
    HasFDerivAt.fun_sum fun j _ ↦ (cProj j).hasFDerivAt.const_mul (A α j.succ)
  rw [cPartial_def]
  change fderiv ℂ (fun w ↦ A α 0 + ∑ j : Fin n, A α j.succ * w j) z (Pi.single i 1) = _
  rw [(hs.const_add (A α 0)).fderiv, sum_apply]
  simp [cProj, Pi.single_apply, smul_eq_mul]

private lemma cPartial2_moebiusLinearForm {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (α : Fin (n + 1)) (i j : Fin n)
    (z : Fin n → ℂ) : cPartial2 i j (moebiusLinearForm A α) z = 0 := by
  have hc : cPartial j (moebiusLinearForm A α) = fun _ ↦ A α j.succ :=
    funext fun w ↦ cPartial_moebiusLinearForm A α j w
  rw [cPartial2_def, hc, cPartial_def, fderiv_const_apply, zero_apply]

private lemma det_wronskianMatrix_moebiusLinearForm {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (z : Fin n → ℂ) :
    (wronskianMatrix (moebiusLinearForm A) z).det = A.det := by
  let E : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (Fin.cases (Fin.cases 1 z)
    (fun i ↦ Fin.cases 0 (fun j ↦ if i = j then 1 else 0)))
  have hE_tri : E.IsUpperTriangular := fun r s hrs ↦ by
    cases r using Fin.cases with
    | zero => cases s using Fin.cases with
      | zero => exact absurd hrs (lt_irrefl _) | succ j => exact absurd (Fin.succ_pos j) hrs.not_gt
    | succ i => cases s using Fin.cases with
      | zero => rfl
      | succ j => simp [E, show i ≠ j from fun heq ↦ by subst heq; exact lt_irrefl _ hrs]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_tri]
    exact Finset.prod_eq_one fun r _ ↦ by
      cases r using Fin.cases with | zero => rfl | succ i => simp [E]
  have hW : wronskianMatrix (moebiusLinearForm A) z = E * Aᵀ := by
    ext r α
    cases r using Fin.cases with
    | zero => simp [E, Matrix.mul_apply, Fin.sum_univ_succ, moebiusLinearForm_def, mul_comm]
    | succ i =>
        rw [wronskianMatrix_apply_succ, cPartial_moebiusLinearForm, Matrix.mul_apply,
          Fin.sum_univ_succ]
        simp [E]
  rw [hW, Matrix.det_mul, hE_det, one_mul, Matrix.det_transpose]

/-- Every invertible projective Möbius transformation `moebiusTransform A` is locally
biholomorphic on `{z | moebiusLinearForm A 0 z ≠ 0}` and has vanishing Oda Schwarzian
coefficients there. -/
theorem schwarzianCoeff_moebiusTransform_eq_zero {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : IsUnit A.det) :
    IsLocallyBiholomorphicOn (moebiusTransform A) {z | moebiusLinearForm A 0 z ≠ 0} ∧
      ∀ z ∈ {z | moebiusLinearForm A 0 z ≠ 0}, ∀ k i j,
        schwarzianCoeff (moebiusTransform A) k i j z = 0 := by
  let Ω : Set (Fin n → ℂ) := {z | moebiusLinearForm A 0 z ≠ 0}
  have hΩ_open : IsOpen Ω :=
    (differentiable_moebiusLinearForm A 0).continuous.isOpen_preimage _
      isClosed_singleton.isOpen_compl
  have hu_diff : ∀ α, DifferentiableOn ℂ (moebiusLinearForm A α) Ω :=
    fun α ↦ (differentiable_moebiusLinearForm A α).differentiableOn
  have hM_diff : DifferentiableOn ℂ (moebiusTransform A) Ω := fun z hz ↦
    differentiableWithinAt_pi.mpr fun m ↦
      differentiableWithinAt_cdiv (hu_diff m.succ z hz) (hu_diff 0 z hz) hz
  have hpow_det : ∀ z ∈ Ω,
      moebiusLinearForm A 0 z ^ (n + 1) * complexJacobian (moebiusTransform A) z = A.det :=
    fun z hz ↦ by
      rw [← det_wronskianMatrix_moebiusLinearForm A z]
      exact pow_mul_complexJacobian_eq_det_wronskianMatrix
        (fun α ↦ (differentiable_moebiusLinearForm A α) z) hz
  have hM_bih : IsLocallyBiholomorphicOn (moebiusTransform A) Ω := by
    rw [isLocallyBiholomorphicOn_iff]
    refine ⟨hM_diff, fun z hz hJz ↦ ?_⟩
    have h := hpow_det z hz; rw [hJz, mul_zero] at h; exact hA.ne_zero h.symm
  refine ⟨hM_bih, fun z hz k i j ↦ ?_⟩
  have hu_sf := isSolution_schwarzianSystem_quotient_succ hΩ_open hu_diff
    (fun _ hw ↦ hw) hA.ne_zero hpow_det hM_bih
  let v : Fin (n + 1) → ℂ := Fin.cases
    (schwarzianZeroCoeff (moebiusTransform A) i j z)
    (fun r ↦ schwarzianCoeff (moebiusTransform A) r i j z)
  have hv : ∀ α, ∑ row, v row * wronskianMatrix (moebiusLinearForm A) z row α = 0 := fun α ↦ by
    have h1 := (hu_sf α).2 z hz i j
    simp only [schwarzianSystem_P, schwarzianSystem_P0, cPartial2_moebiusLinearForm] at h1
    change 0 = ∑ r, schwarzianCoeff (moebiusTransform A) r i j z *
      cPartial r (moebiusLinearForm A α) z +
      schwarzianZeroCoeff (moebiusTransform A) i j z * moebiusLinearForm A α z at h1
    rw [Fin.sum_univ_succ]
    simp only [v, Fin.cases_zero, Fin.cases_succ, wronskianMatrix_apply_zero,
      wronskianMatrix_apply_succ]
    linear_combination -h1
  have hW_unit : IsUnit (wronskianMatrix (moebiusLinearForm A) z).det := by
    rw [det_wronskianMatrix_moebiusLinearForm]; exact hA
  exact by simpa [v] using vecMul_eq_zero_of_isUnit_det hW_unit v hv k.succ

private lemma eq_affine_of_cPartial2_eq_zero_ball {n : ℕ} {r : ℝ} (hr : 0 < r)
    {h : (Fin n → ℂ) → ℂ} (hh : DifferentiableOn ℂ h (ball 0 r))
    (h2 : ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ i j, cPartial2 i j h w = 0) :
    ∀ w ∈ ball (0 : Fin n → ℂ) r, h w = h 0 + ∑ j : Fin n, cPartial j h 0 * w j := by
  have h1 : ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ j, cPartial j h w = cPartial j h 0 := fun w hw j ↦
    (convex_ball (0 : Fin n → ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (differentiableOn_cPartial isOpen_ball hh j)
      (fun x hx ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hx]
        ext v; rw [fderiv_apply_eq_sum_cPartial (cPartial j h) x v, zero_apply]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [← cPartial2_def, h2 x hx i j, smul_zero])
      hw (mem_ball_self hr)
  let q : (Fin n → ℂ) → ℂ := fun w ↦ h w - (h 0 + ∑ j : Fin n, cPartial j h 0 * w j)
  have hq_diff : DifferentiableOn ℂ q (ball 0 r) :=
    hh.sub ((differentiableOn_const _).add
      (DifferentiableOn.fun_sum fun j _ ↦
        (differentiableOn_const _).mul (differentiable_apply j).differentiableOn))
  have hq_const : ∀ w ∈ ball (0 : Fin n → ℂ) r, q w = q 0 := fun w hw ↦
    (convex_ball (0 : Fin n → ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) hq_diff
      (fun x hx ↦ by
        rw [fderivWithin_of_isOpen isOpen_ball hx]
        have hs : HasFDerivAt (fun y : Fin n → ℂ ↦ ∑ j, cPartial j h 0 * y j)
            (∑ j : Fin n, cPartial j h 0 • cProj j) x :=
          HasFDerivAt.fun_sum fun j _ ↦ (cProj j).hasFDerivAt.const_mul (cPartial j h 0)
        have hsub := (hh.differentiableAt (isOpen_ball.mem_nhds hx)).hasFDerivAt.fun_sub
          (hs.const_add (h 0))
        change fderiv ℂ (fun y ↦ h y - (h 0 + ∑ j, cPartial j h 0 * y j)) x = 0
        rw [hsub.fderiv]
        ext v
        rw [sub_apply, fderiv_apply_eq_sum_cPartial h x v, sum_apply, zero_apply, sub_eq_zero]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [cProj, h1 x hx j, smul_eq_mul, mul_comm])
      hw (mem_ball_self hr)
  intro w hw
  have hqw := hq_const w hw
  rw [show q 0 = 0 by simp [q]] at hqw
  exact sub_eq_zero.mp hqw

/-- **Oda's Möbius characterization (`2 ≤ n`)**: on a nonempty open preconnected domain
`Ω ⊆ Fin n → ℂ`, a locally biholomorphic map `f` has identically vanishing Oda Schwarzian
coefficients on `Ω` if and only if `f` agrees on `Ω` with an invertible projective Möbius
transformation whose denominator does not vanish on `Ω`. -/
theorem schwarzianCoeff_eq_zero_iff_moebiusTransform {n : ℕ} (hn : 2 ≤ n)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} {Ω : Set (Fin n → ℂ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (hf : IsLocallyBiholomorphicOn f Ω) :
    (∀ z ∈ Ω, ∀ k i j, schwarzianCoeff f k i j z = 0) ↔
      ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, IsUnit A.det ∧
        (∀ z ∈ Ω, moebiusLinearForm A 0 z ≠ 0) ∧
        (∀ z ∈ Ω, f z = moebiusTransform A z) := by
  refine ⟨fun hS0 ↦ ?_, fun ⟨A, hA, hden, hfeq⟩ z hz k i j ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
    obtain ⟨hg_bih, hS_g, _⟩ := schwarzianCoeff_translate hΩ hf hball
    let g : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ f (z₀ + w)
    have h0_mem : (0 : Fin n → ℂ) ∈ ball (0 : Fin n → ℂ) r := mem_ball_self hr
    obtain ⟨v₀, hv₀_diff, hv₀_0, hpow, _⟩ :=
      exists_differentiableOn_pow_mul_eq_jacobian_zero isOpen_ball (convex_ball 0 r) h0_mem hg_bih
    have hJg0 : complexJacobian g 0 ≠ 0 := (hg_bih.2 0 h0_mem).ne_zero
    let v : Fin (n + 1) → (Fin n → ℂ) → ℂ := Fin.cases v₀ (fun m w ↦ g w m * v₀ w)
    have hv_sol : ∀ α, (schwarzianSystem g).IsSolution (ball 0 r) (v α) :=
      Fin.cases (isSolution_schwarzianSystem_of_pow_mul isOpen_ball hg_bih.1 hv₀_diff hJg0 hpow)
        (fun m ↦ isSolution_mul_schwarzianSystem isOpen_ball hg_bih hv₀_diff hJg0 hpow m)
    have hgS : ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ k i j, schwarzianCoeff g k i j w = 0 :=
      fun w hw k i j ↦ by
        rw [hS_g w hw k i j]
        exact hS0 (z₀ + w) (hball (by simpa [mem_ball, dist_eq_norm] using hw)) k i j
    have hgS0 : ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ i j, schwarzianZeroCoeff g i j w = 0 := by
      intro w hw i j
      rw [schwarzianZeroCoeff_eq_sum_cPartial hn isOpen_ball hg_bih hw i j]
      have hder : ∀ m, cPartial m (schwarzianCoeff g m i j) w = 0 := fun m ↦ by
        have hev : schwarzianCoeff g m i j =ᶠ[𝓝 w] fun _ ↦ (0 : ℂ) := by
          filter_upwards [isOpen_ball.mem_nhds hw] with x hx; exact hgS x hx m i j
        rw [cPartial_def, hev.fderiv_eq, fderiv_const_apply, zero_apply]
      have hgS' : ∀ m k', schwarzianCoeff g m k' j w = 0 ∧ schwarzianCoeff g m i k' w = 0 :=
        fun m k' ↦ ⟨hgS w hw m k' j, hgS w hw m i k'⟩
      dsimp only [g] at hder hgS'; simp [hder, hgS']
    have hv_c2 : ∀ α, ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ i j, cPartial2 i j (v α) w = 0 := by
      intro α w hw i j
      simpa [hgS w hw, hgS0 w hw] using (hv_sol α).2 w hw i j
    let A₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (fun α ↦ Fin.cases (v α 0) (fun j ↦ cPartial j (v α) 0))
    have hv_lin : ∀ w ∈ ball (0 : Fin n → ℂ) r, ∀ α, v α w = moebiusLinearForm A₀ α w :=
      fun w hw α ↦ by
        rw [eq_affine_of_cPartial2_eq_zero_ball hr (hv_sol α).1 (hv_c2 α) w hw]; rfl
    have hA₀_det : IsUnit A₀.det := by
      have hW0 : wronskianMatrix v 0 = A₀ᵀ := by ext row α; cases row using Fin.cases <;> rfl
      have hv00 : v 0 0 = 1 := hv₀_0
      have hpow0 := pow_mul_complexJacobian_eq_det_wronskianMatrix
        (fun α ↦ (hv_sol α).1.differentiableAt (isOpen_ball.mem_nhds h0_mem))
        (by rw [hv00]; exact one_ne_zero)
      dsimp only at hpow0
      rw [hW0, Matrix.det_transpose, hv00, one_pow, one_mul] at hpow0
      have hquot_eq : jacMatrix (fun w m ↦ v m.succ w / v 0 w) 0 = jacMatrix g 0 := by
        ext l m
        have hv0_ne : ∀ w ∈ ball (0 : Fin n → ℂ) r, v₀ w ≠ 0 := fun w hw h0 ↦ by
          have := hpow w hw; simp [h0] at this; exact hJg0 this.symm
        have heq_l : EqOn (fun w ↦ v l.succ w / v 0 w) (fun w ↦ g w l) (ball 0 r) :=
          fun w hw ↦ by
            change (g w l * v₀ w) / v₀ w = g w l; exact mul_div_cancel_right₀ _ (hv0_ne w hw)
        rw [jacMatrix_apply, jacMatrix_apply]; exact cPartial_congr isOpen_ball heq_l h0_mem m
      rw [← hpow0, complexJacobian_def, hquot_eq, ← complexJacobian_def]
      exact isUnit_iff_ne_zero.mpr hJg0
    let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of (Fin.cases (Fin.cases 1 (fun _ ↦ 0))
        (fun j ↦ Fin.cases (-z₀ j) (fun k ↦ if j = k then 1 else 0)))
    let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := A₀ * T
    have hA_det : IsUnit A.det := by
      rw [Matrix.det_mul, det_shearingLower_eq_one (fun j ↦ -z₀ j), mul_one]; exact hA₀_det
    have hform_shift : ∀ α z, moebiusLinearForm A α z = moebiusLinearForm A₀ α (z - z₀) := by
      intro α z; simp only [moebiusLinearForm_def, A, Matrix.mul_apply, Fin.sum_univ_succ]
      have hT0 : ∀ j : Fin n, T j.succ 0 = -z₀ j := fun _ ↦ rfl
      have hTsucc : ∀ k : Fin n,
          A₀ α 0 * T 0 k.succ + ∑ j : Fin n, A₀ α j.succ * T j.succ k.succ = A₀ α k.succ :=
        fun k ↦ by have h0k : T 0 k.succ = 0 := rfl; simp [T, h0k, mul_ite]
      have hfirst : A₀ α 0 * T 0 0 + ∑ j : Fin n, A₀ α j.succ * T j.succ 0 =
          A₀ α 0 - ∑ j : Fin n, A₀ α j.succ * z₀ j := by
        have h00 : T 0 0 = 1 := rfl
        simp [h00, hT0, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
      rw [hfirst]; simp_rw [hTsucc, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    have hball_eq : ∀ z ∈ ball z₀ r, ∀ m : Fin n,
        moebiusLinearForm A 0 z * f z m = moebiusLinearForm A m.succ z := fun z hz m ↦ by
      have hw : z - z₀ ∈ ball (0 : Fin n → ℂ) r := by simpa [mem_ball, dist_eq_norm] using hz
      have h0 : moebiusLinearForm A 0 z = v₀ (z - z₀) := by
        rw [hform_shift 0 z, ← hv_lin (z - z₀) hw 0]; rfl
      have hm : moebiusLinearForm A m.succ z = g (z - z₀) m * v₀ (z - z₀) := by
        rw [hform_shift m.succ z, ← hv_lin (z - z₀) hw m.succ]; rfl
      have hg_z : g (z - z₀) = f z := by simp [g]
      rw [h0, hm, hg_z, mul_comm]
    have hΩ_eq : ∀ z ∈ Ω, ∀ m : Fin n,
        moebiusLinearForm A 0 z * f z m = moebiusLinearForm A m.succ z := fun z hz m ↦ by
      have hdiff_m : DifferentiableOn ℂ
          (fun w ↦ moebiusLinearForm A 0 w * f w m - moebiusLinearForm A m.succ w) Ω :=
        ((differentiable_moebiusLinearForm A 0).differentiableOn.fun_mul
          (fun w hw ↦ (cProj m).differentiableAt.comp_differentiableWithinAt w
            (hf.1 w hw))).fun_sub
          (differentiable_moebiusLinearForm A m.succ).differentiableOn
      have hev_m : (fun w ↦ moebiusLinearForm A 0 w * f w m - moebiusLinearForm A m.succ w)
          =ᶠ[𝓝 z₀] fun _ ↦ (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with w hw
        exact sub_eq_zero.mpr (hball_eq w hw m)
      exact sub_eq_zero.mp
        (Complex.forall_eq_of_eventuallyEq_nhds_of_differentiableOn hΩ hconn hdiff_m hz₀ hev_m z hz)
    have hden_ne : ∀ z ∈ Ω, moebiusLinearForm A 0 z ≠ 0 := fun z hz h0 ↦ by
      let vec : Fin (n + 1) → ℂ := Fin.cases 1 z
      have hAvec : A *ᵥ vec = 0 := by
        ext α
        have hlin : moebiusLinearForm A α z = 0 := by
          refine Fin.cases h0 (fun m ↦ ?_) α
          have := hΩ_eq z hz m; rw [h0, zero_mul] at this; exact this.symm
        simpa [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, moebiusLinearForm_def] using hlin
      have hvec0 := congrArg (A⁻¹ *ᵥ ·) hAvec
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hvec0
      have h10 := congrFun hvec0 0
      simp [vec] at h10
    refine ⟨A, hA_det, hden_ne, fun z hz ↦ ?_⟩
    ext m; rw [moebiusTransform_apply, eq_div_iff (hden_ne z hz), mul_comm]; exact hΩ_eq z hz m
  · rw [schwarzianCoeff_congr hΩ hfeq hz k i j]
    exact (schwarzianCoeff_moebiusTransform_eq_zero hA).2 z (hden z hz) k i j

/-- In complex dimension `n = 1`, Oda's Schwarzian coefficient `S^0_{00} f` vanishes identically
for every locally biholomorphic map `f`. -/
theorem schwarzianCoeff_dim_one_eq_zero {f : (Fin 1 → ℂ) → (Fin 1 → ℂ)}
    {Ω : Set (Fin 1 → ℂ)} (hΩ : IsOpen Ω) (hf : IsLocallyBiholomorphicOn f Ω)
    {z : Fin 1 → ℂ} (hz : z ∈ Ω) (k i j : Fin 1) :
    schwarzianCoeff f k i j z = 0 := by
  rw [Fin.eq_zero k, Fin.eq_zero i, Fin.eq_zero j]
  simpa only [Fin.sum_univ_one] using sum_schwarzianCoeff_eq_zero hΩ hf.1 hz (hf.2 z hz) 0

/-- Dimension-1 counterexample: on `polydisk 1`, the map `z ↦ exp(z₀) - 1` is locally
biholomorphic with identically vanishing Oda Schwarzian coefficient `S^0_{00}`, yet is not equal
on `polydisk 1` to any projective Möbius transformation. -/
theorem exists_not_moebius_schwarzianCoeff_eq_zero_dim_one :
    ∃ f : (Fin 1 → ℂ) → (Fin 1 → ℂ),
      (∀ z m, f z m = Complex.exp (z 0) - 1) ∧
      IsLocallyBiholomorphicOn f (polydisk 1) ∧
      (∀ z ∈ polydisk 1, ∀ k i j, schwarzianCoeff f k i j z = 0) ∧
      ¬ ∃ A : Matrix (Fin 2) (Fin 2) ℂ, IsUnit A.det ∧
        (∀ z ∈ polydisk 1, moebiusLinearForm A 0 z ≠ 0) ∧
        (∀ z ∈ polydisk 1, f z = moebiusTransform A z) := by
  let f : (Fin 1 → ℂ) → (Fin 1 → ℂ) := fun z _ ↦ Complex.exp (z 0) - 1
  have hf_diff : Differentiable ℂ f := differentiable_pi.mpr fun _ ↦
    (Complex.differentiable_exp.comp (differentiable_apply 0)).sub (differentiable_const 1)
  have hf_jac : ∀ z : Fin 1 → ℂ, jacMatrix f z = Matrix.of (fun _ _ ↦ Complex.exp (z 0)) := by
    intro z; ext l m
    have h0d : DifferentiableAt ℂ (fun w ↦ f w 0) z := (cProj 0).differentiableAt.comp z (hf_diff z)
    rw [Fin.eq_zero l, Fin.eq_zero m, jacMatrix_apply, cPartial_eq_deriv_update h0d 0]
    have hupd : (fun s : ℂ ↦ f (update z 0 s) 0) = fun s ↦ Complex.exp s - 1 := by ext s; simp [f]
    rw [hupd]; simp [((Complex.hasDerivAt_exp (z 0)).sub_const 1).deriv]
  have hf_bih : IsLocallyBiholomorphicOn f (polydisk 1) := by
    rw [isLocallyBiholomorphicOn_iff]
    refine ⟨hf_diff.differentiableOn, fun z _ ↦ ?_⟩
    rw [complexJacobian_def, hf_jac z, Matrix.det_fin_one]; exact Complex.exp_ne_zero (z 0)
  refine ⟨f, fun _ _ ↦ rfl, hf_bih, fun z hz k i j ↦
    schwarzianCoeff_dim_one_eq_zero (isOpen_polydisk 1) hf_bih hz k i j, ?_⟩
  rintro ⟨A, _, hden, hfeq⟩
  let a : ℂ := A 0 0; let b : ℂ := A 0 1; let c : ℂ := A 1 0; let d : ℂ := A 1 1
  have ha_ne : a ≠ 0 := by simpa [a, moebiusLinearForm_def] using hden 0 (zero_mem_polydisk 1)
  let F : ℂ → ℂ := fun t ↦ (a + b * t) * (Complex.exp t - 1) - (c + d * t)
  let F₁ : ℂ → ℂ := fun t ↦ (a + b + b * t) * Complex.exp t - (b + d)
  let F₂ : ℂ → ℂ := fun t ↦ (a + 2 * b + b * t) * Complex.exp t
  have hF_zero : ∀ t ∈ ball (0 : ℂ) 1, F t = 0 := fun t ht ↦ by
    have hz : (fun _ : Fin 1 ↦ t) ∈ polydisk 1 := by
      rw [mem_polydisk_iff]; intro _; simpa [mem_ball_zero_iff] using ht
    have hmul := congrArg (· * moebiusLinearForm A 0 (fun _ : Fin 1 ↦ t)) (congrFun (hfeq _ hz) 0)
    rw [moebiusTransform_apply, div_mul_cancel₀ _ (hden _ hz)] at hmul
    simp only [moebiusLinearForm_def, Fin.sum_univ_one] at hmul
    have hfe : f (fun _ : Fin 1 ↦ t) 0 = Complex.exp t - 1 := rfl
    change _ * (a + b * t) = c + d * t at hmul
    rw [hfe, mul_comm] at hmul; exact sub_eq_zero.mpr hmul
  have hF_d : ∀ t : ℂ, HasDerivAt F (F₁ t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).const_mul b).const_add a
    have h3 := ((hasDerivAt_id t).const_mul d).const_add c
    simp only [mul_one] at h1 h3
    refine ((h1.mul ((Complex.hasDerivAt_exp t).sub_const 1)).sub h3).congr_deriv ?_
    simp [F₁]; ring
  have hF₁_d : ∀ t : ℂ, HasDerivAt F₁ (F₂ t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id t).const_mul b).const_add (a + b)
    simp only [mul_one] at h1
    refine ((h1.mul (Complex.hasDerivAt_exp t)).sub_const (b + d)).congr_deriv ?_
    simp [F₂]; ring
  have hF₁_zero : ∀ t ∈ ball (0 : ℂ) 1, F₁ t = 0 := fun t ht ↦ by
    have hev : F =ᶠ[𝓝 t] fun _ ↦ 0 := Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht) hF_zero
    rw [← (hF_d t).deriv, hev.deriv_eq, deriv_const]
  have hF₂_zero : ∀ t ∈ ball (0 : ℂ) 1, F₂ t = 0 := fun t ht ↦ by
    have hev : F₁ =ᶠ[𝓝 t] fun _ ↦ 0 :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht) hF₁_zero
    rw [← (hF₁_d t).deriv, hev.deriv_eq, deriv_const]
  have h0 : a + 2 * b = 0 := by simpa [F₂] using hF₂_zero 0 (mem_ball_self (α := ℂ) zero_lt_one)
  have hhalf : a + 2 * b + b * (1 / 2 : ℂ) = 0 :=
    (mul_eq_zero.mp (hF₂_zero (1 / 2 : ℂ) (by rw [mem_ball_zero_iff]; norm_num))).resolve_right
      (Complex.exp_ne_zero _)
  exact ha_ne (by linear_combination h0 - 2 * (2 * (hhalf - h0)))

end Papers.arxiv_2208_06934
