module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojun Dong, Fengyu Le, Meng Zhang,
   Si-Jing Tao, Chao Wang, Yong-Jian Han, Guo-Ping Guo, "Generalization to the Natural Gradient
   Descent", arXiv:2210.02764, https://arxiv.org/abs/2210.02764. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02764.LeastSquaresMPS
public import Papers.arxiv_2210_02764.OpenBoundaryMPS
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Open-Boundary $L = 2, D = 2$ Least-Squares MPS Witnesses

Concrete open-boundary $L = 2, D = 2$ spin-singlet witnesses for Section 4.1 of Dong, Le, Zhang,
Tao, Wang, Han, and Guo,
*Generalization to the Natural Gradient Descent* (`arXiv:2210.02764`):

- `mpsWitnessLeftL2D2`, `mpsWitnessRightL2D2`, `mpsWitnessParamL2D2`,
  `mpsSingletChartMap`, and `mpsSingletChart`.
- `mpsSingletChart_posDef_witness`: joint non-degeneracy witness on the 3-parameter
  open-boundary chart proving injectivity of `J_D`, `J_Hilb`, and `J_W`, positive definiteness of
  all four pullback metrics `lsmMetricD`, `lsmMetricIH1`, `lsmMetricIH2` (for every `0 < ε`), and
  `lsmMetricW`, and all four pushforward orthogonal projection identities.
- `mpsWitness_L2_D2`: unconditional witness on the full 8-parameter open-boundary MPS space
  `openBoundaryMpsStateParam 2 2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_02764

open Optimization.NaturalGradient
open scoped ContDiff Matrix


section LeastSquaresWitnesses

/-- Left `2 × 2` open-boundary tensor realizing the unnormalized spin-singlet
$|01\rangle - |10\rangle$. -/
@[nolint defsWithUnderscore]
def mpsWitnessLeftL2D2 : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 1

/-- Right `2 × 2` open-boundary tensor realizing the unnormalized spin-singlet
$|01\rangle - |10\rangle$. -/
@[nolint defsWithUnderscore]
def mpsWitnessRightL2D2 : Fin 2 → Fin 2 → ℝ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0

/-- Flat 8-parameter vector in `EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim 2 2))` for the
$L = 2, D = 2$ open-boundary spin-singlet witness. -/
@[nolint defsWithUnderscore]
def mpsWitnessParamL2D2 : EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim 2 2)) :=
  paramOfOpenBoundaryMps 2 2 mpsWitnessLeftL2D2 Fin.elim0 mpsWitnessRightL2D2

/-- Smooth 3-parameter embedding into the 8-dimensional open-boundary `L = 2, D = 2` MPS parameter
space centered at `mpsWitnessParamL2D2`. -/
@[nolint defsWithUnderscore]
def mpsSingletChartMap (t : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin (openBoundaryMpsParamDim 2 2)) :=
  paramOfOpenBoundaryMps 2 2
    (fun σ b ↦ match σ, b with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 + t 1
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => t 2
      | ⟨1, _⟩, ⟨1, _⟩ => 1)
    Fin.elim0
    (fun σ a ↦ match σ, a with
      | ⟨0, _⟩, ⟨0, _⟩ => t 0
      | ⟨0, _⟩, ⟨1, _⟩ => -1
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 0)

/-- 3-parameter open-boundary MPS singlet chart
`t ↦ openBoundaryMpsStateParam 2 2 _ (mpsSingletChartMap t)`. -/
@[nolint defsWithUnderscore]
def mpsSingletChart (t : EuclideanSpace ℝ (Fin 3)) : SpinConfig 2 → ℝ :=
  openBoundaryMpsStateParam 2 2 (by omega) (mpsSingletChartMap t)

private lemma mpsSingletChartMap_zero : mpsSingletChartMap 0 = mpsWitnessParamL2D2 := by
  have hL : (fun σ b : Fin 2 ↦ match σ, b with
      | ⟨0, _⟩, ⟨0, _⟩ => 1 + (0 : EuclideanSpace ℝ (Fin 3)) 1
      | ⟨0, _⟩, ⟨1, _⟩ => 0
      | ⟨1, _⟩, ⟨0, _⟩ => (0 : EuclideanSpace ℝ (Fin 3)) 2
      | ⟨1, _⟩, ⟨1, _⟩ => 1) = mpsWitnessLeftL2D2 := by
    ext σ b; fin_cases σ <;> fin_cases b <;> simp [mpsWitnessLeftL2D2]
  have hR : (fun σ a : Fin 2 ↦ match σ, a with
      | ⟨0, _⟩, ⟨0, _⟩ => (0 : EuclideanSpace ℝ (Fin 3)) 0
      | ⟨0, _⟩, ⟨1, _⟩ => -1
      | ⟨1, _⟩, ⟨0, _⟩ => 1
      | ⟨1, _⟩, ⟨1, _⟩ => 0) = mpsWitnessRightL2D2 := by
    ext σ a; fin_cases σ <;> fin_cases a <;> simp [mpsWitnessRightL2D2]
  rw [mpsSingletChartMap, mpsWitnessParamL2D2, hL, hR]

private lemma contDiff_mpsSingletChartMap : ContDiff ℝ ∞ mpsSingletChartMap := by
  refine (EuclideanSpace.equiv (Fin (openBoundaryMpsParamDim 2 2)) ℝ).symm.contDiff.comp ?_
  refine contDiff_pi.mpr fun idx ↦ ?_
  change ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) ↦ mpsSingletChartMap x idx
  simp_rw [mpsSingletChartMap, paramOfOpenBoundaryMps_apply]
  fin_cases idx <;> dsimp
  all_goals first
    | exact contDiff_const
    | exact (contDiff_const.add
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)
    | exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
    | exact (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff

private lemma mpsSingletChart_eval (t : EuclideanSpace ℝ (Fin 3)) (s : SpinConfig 2) :
    mpsSingletChart t s =
      if s 0 = 0 ∧ s 1 = 0 then (1 + t 1) * t 0
      else if s 0 = 0 ∧ s 1 = 1 then 1 + t 1
      else if s 0 = 1 ∧ s 1 = 0 then t 2 * t 0 - 1
      else t 2 := by
  rw [mpsSingletChart, openBoundaryMpsStateParam_def, openBoundaryMpsAmplitude_def, Nat.sub_self,
    openBoundaryMpsPrefix_zero]
  simp only [mpsSingletChartMap, openBoundaryLeftTensor_paramOfOpenBoundaryMps,
    openBoundaryRightTensor_paramOfOpenBoundaryMps, dotProduct, Fin.sum_univ_two]
  have hs0 : s 0 = 0 ∨ s 0 = 1 := by omega
  have hs1 : s 1 = 0 ∨ s 1 = 1 := by omega
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> simp [h0, h1]; ring

private lemma mpsWitness_eval_L2_D2 (s : SpinConfig 2) :
    openBoundaryMpsStateParam 2 2 (by omega) mpsWitnessParamL2D2 s =
      if s 0 = 0 ∧ s 1 = 1 then 1 else if s 0 = 1 ∧ s 1 = 0 then -1 else 0 := by
  rw [← mpsSingletChartMap_zero]; change mpsSingletChart 0 s = _
  rw [mpsSingletChart_eval]
  have hs0 : s 0 = 0 ∨ s 0 = 1 := by omega
  have hs1 : s 1 = 0 ∨ s 1 = 1 := by omega
  rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> simp [h0, h1]

private lemma stateNormSq_mpsSingletChart (t : EuclideanSpace ℝ (Fin 3)) :
    stateNormSq (mpsSingletChart t) =
      ((1 + t 1) * t 0) ^ 2 + (1 + t 1) ^ 2 + (t 2 * t 0 - 1) ^ 2 + (t 2) ^ 2 := by
  let e : SpinConfig 2 ≃ Fin 2 × Fin 2 :=
    { toFun := fun s ↦ (s 0, s 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun s ↦ by funext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl }
  have hs_eq : ∀ s : SpinConfig 2, s = fun i ↦ if i = 0 then s 0 else s 1 := fun s ↦ by
    funext i; fin_cases i <;> rfl
  rw [stateNormSq_def]
  have hsplit : (∑ s : SpinConfig 2, (mpsSingletChart t s) ^ 2) =
      ∑ p : Fin 2 × Fin 2, (mpsSingletChart t (e.symm p)) ^ 2 :=
    Fintype.sum_equiv e _ _ fun s ↦ by dsimp [e]; rw [← hs_eq s]
  rw [hsplit, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.isValue, mpsSingletChart_eval, e]
  simp; ring

private lemma reducedDensityMatrix_fin_two (W : SpinConfig 2 → ℝ) (p q : Fin 2 × Fin 2) :
    let cfg : Fin 2 → Fin 2 → SpinConfig 2 := fun a b i ↦ if i = 0 then a else b
    reducedDensityMatrix W 0 (by omega) p q =
      W (cfg p.1 p.2) * W (cfg q.1 q.2) / stateNormSq W := by
  intro cfg
  rw [reducedDensityMatrix_apply]
  congr 1
  rw [Finset.sum_eq_single (cfg p.1 p.2)]
  · have hr : replaceTwoSites (cfg p.1 p.2) 0 q.1 q.2 = cfg q.1 q.2 := by
      funext k; rw [replaceTwoSites_def]; fin_cases k <;> simp [cfg]
    simp [cfg, hr]
  · intro s _ hs
    rw [ite_eq_right]; rintro ⟨h0, h1⟩; apply hs; funext k; fin_cases k
    · exact h0
    · exact h1
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma contDiff_mpsSingletChart (s : SpinConfig 2) :
    ContDiff ℝ ∞ (fun t : EuclideanSpace ℝ (Fin 3) ↦ mpsSingletChart t s) :=
  (contDiff_openBoundaryMpsStateParam 2 2 (by omega) s).comp contDiff_mpsSingletChartMap

private lemma hasFDerivAt_mpsSingletChart_00 :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ mpsSingletChart t (fun _ ↦ 0))
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
  have heq : (fun t : EuclideanSpace ℝ (Fin 3) ↦ mpsSingletChart t (fun _ ↦ 0)) =
      fun t ↦ (1 + t 1) * t 0 := funext fun t ↦ by rw [mpsSingletChart_eval]; simp
  rw [heq]
  have h1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ 1 + t 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h := (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).fun_add
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    simpa [zero_add] using h
  have h0 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hm : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ (1 + t 1) * t 0)
      ((1 + (0 : EuclideanSpace ℝ (Fin 3)) 1) • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
        ((0 : EuclideanSpace ℝ (Fin 3)) 0) • (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := h1.fun_mul h0
  exact hm.congr_fderiv (by ext v; simp)

private lemma hasFDerivAt_mpsSingletChart_01 :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦
        mpsSingletChart t (fun i ↦ if i = 0 then 0 else 1))
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
  have heq : (fun t : EuclideanSpace ℝ (Fin 3) ↦
      mpsSingletChart t (fun i ↦ if i = 0 then 0 else 1)) =
      fun t ↦ 1 + t 1 := funext fun t ↦ by rw [mpsSingletChart_eval]; simp
  rw [heq]
  have h := (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).fun_add
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  simpa [zero_add] using h

private lemma hasFDerivAt_mpsSingletChart_11 :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ mpsSingletChart t (fun _ ↦ 1))
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
  have heq : (fun t : EuclideanSpace ℝ (Fin 3) ↦ mpsSingletChart t (fun _ ↦ 1)) =
      fun t ↦ t 2 := funext fun t ↦ by rw [mpsSingletChart_eval]; simp
  rw [heq]
  exact (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt

private lemma hasFDerivAt_stateNormSq_mpsSingletChart :
    HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ stateNormSq (mpsSingletChart t))
      ((2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
  have heq : (fun t : EuclideanSpace ℝ (Fin 3) ↦ stateNormSq (mpsSingletChart t)) =
      fun t ↦ ((1 + t 1) * t 0) ^ 2 + (1 + t 1) ^ 2 + (t 2 * t 0 - 1) ^ 2 + (t 2) ^ 2 :=
    funext stateNormSq_mpsSingletChart
  rw [heq]
  have h0 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ 1 + t 1)
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
    have h := (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).fun_add
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
    simpa [zero_add] using h
  have h2 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 2)
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp0 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ (1 + t 1) * t 0)
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    HasFDerivAt.congr_fderiv (h1.fun_mul h0) (by ext v; simp)
  have hp2 : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 3) ↦ t 2 * t 0 - 1)
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 :=
    HasFDerivAt.congr_fderiv ((h2.fun_mul h0).sub_const 1) (by ext v; simp)
  have hsum := (((hp0.pow 2).fun_add (h1.pow 2)).fun_add (hp2.pow 2)).fun_add (h2.pow 2)
  exact HasFDerivAt.congr_fderiv hsum (by ext v; simp [smul_eq_mul, nsmul_eq_mul])

private lemma injective_coordJacobian_lsmRefMPS_singletChart :
    Function.Injective (coordJacobianMatrix (lsmRefMPS mpsSingletChart) 0).mulVecLin := by
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  have hcol : ∀ (s : SpinConfig 2) (k : Fin 3),
      (fderiv ℝ (fun t ↦ mpsSingletChart t s) 0 =
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) → u k = 0 := by
    intro s k hfderiv
    have hrow := congrFun hu (spinConfigEquiv 2 s)
    rw [Matrix.mulVecLin_apply] at hrow
    simp only [Pi.zero_apply] at hrow
    have hmul : (coordJacobianMatrix (lsmRefMPS mpsSingletChart) 0 *ᵥ u) (spinConfigEquiv 2 s) =
        ∑ i : Fin 3, fderiv ℝ (fun t ↦ mpsSingletChart t s) 0
          (EuclideanSpace.single i (1 : ℝ)) * u i := by
      simp only [Matrix.mulVec, dotProduct, coordJacobianMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfn : (fun z ↦ lsmRefMPS mpsSingletChart z (spinConfigEquiv 2 s)) =
          fun z ↦ mpsSingletChart z s := funext fun z ↦ by
        change mpsSingletChart z ((spinConfigEquiv 2).symm (spinConfigEquiv 2 s)) = _
        simp
      rw [hfn]
    rw [hmul, hfderiv] at hrow
    have hsimp : (∑ i : Fin 3,
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          (EuclideanSpace.single i (1 : ℝ)) * u i) = u k := by
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro i _ hi; simp [EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    exact hsimp ▸ hrow
  ext k; fin_cases k
  · exact hcol _ 0 hasFDerivAt_mpsSingletChart_00.fderiv
  · exact hcol _ 1 hasFDerivAt_mpsSingletChart_01.fderiv
  · exact hcol _ 2 hasFDerivAt_mpsSingletChart_11.fderiv

private lemma hasFDerivAt_div_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun z ↦ f z / g z) ((1 / g x) • f' - (f x / g x ^ 2) • g') x := by
  have hinv : HasFDerivAt (fun z ↦ (g z)⁻¹) ((-(g x ^ 2)⁻¹) • g') x :=
    HasFDerivAt.congr_fderiv ((hasFDerivAt_inv hx).comp x hg)
      (by ext v; simp [smul_eq_mul]; ring)
  have hmul : HasFDerivAt (fun z ↦ f z * (g z)⁻¹)
      (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := hf.fun_mul hinv
  have hdiv : HasFDerivAt (fun z ↦ f z / g z)
      (f x • ((-(g x ^ 2)⁻¹) • g') + (g x)⁻¹ • f') x := by
    rwa [show (fun z ↦ f z / g z) = fun z ↦ f z * (g z)⁻¹ from
      funext fun z ↦ div_eq_mul_inv (f z) (g z)]
  exact hdiv.congr_fderiv (by ext v; simp [div_eq_mul_inv, smul_eq_mul]; ring)

private lemma injective_coordJacobian_lsmRefHilbert_singletChart :
    Function.Injective (coordJacobianMatrix (lsmRefHilbert mpsSingletChart) 0).mulVecLin := by
  have hZ0 : stateNormSq (mpsSingletChart 0) = 2 := by
    rw [stateNormSq_mpsSingletChart]; simp; norm_num
  have hZne : stateNormSq (mpsSingletChart 0) ≠ 0 := by rw [hZ0]; norm_num
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := by norm_num
  have hsqrt : HasFDerivAt (fun t ↦ Real.sqrt (stateNormSq (mpsSingletChart t)))
      ((1 / Real.sqrt 2) • (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
    HasFDerivAt.congr_fderiv (hasFDerivAt_stateNormSq_mpsSingletChart.sqrt hZne) (by
      ext v; rw [hZ0]; simp [smul_eq_mul]; ring)
  have hcol : ∀ (s : SpinConfig 2) (k : Fin 3) (c : ℝ), c ≠ 0 →
      HasFDerivAt (fun t ↦ mpsSingletChart t s / Real.sqrt (stateNormSq (mpsSingletChart t)))
        (c • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 →
      ∀ u_val : Fin 3 → ℝ,
        (coordJacobianMatrix (lsmRefHilbert mpsSingletChart) 0).mulVecLin u_val = 0 →
        u_val k = 0 := by
    intro s k c hc hd u hu
    have hrow := congrFun hu (spinConfigEquiv 2 s)
    rw [Matrix.mulVecLin_apply] at hrow
    simp only [Pi.zero_apply] at hrow
    have hmul : (coordJacobianMatrix (lsmRefHilbert mpsSingletChart) 0 *ᵥ u)
          (spinConfigEquiv 2 s) =
        ∑ i : Fin 3, fderiv ℝ (fun t ↦ mpsSingletChart t s /
          Real.sqrt (stateNormSq (mpsSingletChart t))) 0
            (EuclideanSpace.single i (1 : ℝ)) * u i := by
      simp only [Matrix.mulVec, dotProduct, coordJacobianMatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfn : (fun z ↦ lsmRefHilbert mpsSingletChart z (spinConfigEquiv 2 s)) =
          fun z ↦ mpsSingletChart z s / Real.sqrt (stateNormSq (mpsSingletChart z)) :=
        funext fun z ↦ by
          change mpsSingletChart z ((spinConfigEquiv 2).symm (spinConfigEquiv 2 s)) /
            Real.sqrt (stateNormSq (mpsSingletChart z)) = _
          simp
      rw [hfn]
    rw [hmul, hd.fderiv] at hrow
    have hsimp : (∑ i : Fin 3, (c • (EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (EuclideanSpace.single i (1 : ℝ)) * u i) =
        c * u k := by
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro i _ hi; simp [EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsimp] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left hc
  have hd00 : HasFDerivAt (fun t ↦ mpsSingletChart t (fun _ ↦ 0) /
      Real.sqrt (stateNormSq (mpsSingletChart t)))
      ((1 / Real.sqrt 2) • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
    have hval : mpsSingletChart 0 (fun _ ↦ 0) = 0 := by rw [mpsSingletChart_eval]; simp
    exact (hasFDerivAt_div_real hasFDerivAt_mpsSingletChart_00 hsqrt
      (by rw [hZ0]; exact hsqrt_ne)).congr_fderiv (by ext v; simp [hZ0, hval])
  have hd01 : HasFDerivAt (fun t ↦ mpsSingletChart t (fun i ↦ if i = 0 then 0 else 1) /
      Real.sqrt (stateNormSq (mpsSingletChart t)))
      ((1 / (2 * Real.sqrt 2)) • (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
    have hval : mpsSingletChart 0 (fun i ↦ if i = 0 then 0 else 1) = 1 := by
      rw [mpsSingletChart_eval]; simp
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    refine (hasFDerivAt_div_real hasFDerivAt_mpsSingletChart_01 hsqrt
      (by rw [hZ0]; exact hsqrt_ne)).congr_fderiv (by
      ext v
      simp only [sub_apply, smul_apply, smul_eq_mul, hZ0, hval]
      rw [hsq2]; field_simp; ring)
  have hd11 : HasFDerivAt (fun t ↦ mpsSingletChart t (fun _ ↦ 1) /
      Real.sqrt (stateNormSq (mpsSingletChart t)))
      ((1 / Real.sqrt 2) • (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
    have hval : mpsSingletChart 0 (fun _ ↦ 1) = 0 := by rw [mpsSingletChart_eval]; simp
    exact (hasFDerivAt_div_real hasFDerivAt_mpsSingletChart_11 hsqrt
      (by rw [hZ0]; exact hsqrt_ne)).congr_fderiv (by ext v; simp [hZ0, hval])
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  ext k; fin_cases k
  · exact hcol _ 0 (1 / Real.sqrt 2) (by positivity) hd00 u hu
  · exact hcol _ 1 (1 / (2 * Real.sqrt 2)) (by positivity) hd01 u hu
  · exact hcol _ 2 (1 / Real.sqrt 2) (by positivity) hd11 u hu

private lemma injective_coordJacobian_lsmRefDensity_singletChart :
    Function.Injective (coordJacobianMatrix (lsmRefDensity mpsSingletChart) 0).mulVecLin := by
  have hZ0 : stateNormSq (mpsSingletChart 0) = 2 := by
    rw [stateNormSq_mpsSingletChart]; simp; norm_num
  have hZne : stateNormSq (mpsSingletChart 0) ≠ 0 := by rw [hZ0]; norm_num
  let cfg : Fin 2 → Fin 2 → SpinConfig 2 := fun a b i ↦ if i = 0 then a else b
  have hc00 : cfg 0 0 = fun _ ↦ 0 := by ext i; fin_cases i <;> rfl
  have hc01 : cfg 0 1 = fun i ↦ if i = 0 then 0 else 1 := rfl
  have hc11 : cfg 1 1 = fun _ ↦ 1 := by ext i; fin_cases i <;> rfl
  have h00_val : mpsSingletChart 0 (cfg 0 0) = 0 := by rw [hc00, mpsSingletChart_eval]; simp
  have h01_val : mpsSingletChart 0 (cfg 0 1) = 1 := by rw [hc01, mpsSingletChart_eval]; simp
  have h11_val : mpsSingletChart 0 (cfg 1 1) = 0 := by rw [hc11, mpsSingletChart_eval]; simp
  have hd0001 : HasFDerivAt
      (fun t ↦ mpsSingletChart t (cfg 0 0) * mpsSingletChart t (cfg 0 1) /
        stateNormSq (mpsSingletChart t))
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
    have hnum : HasFDerivAt
        (fun t ↦ mpsSingletChart t (cfg 0 0) * mpsSingletChart t (cfg 0 1))
        (mpsSingletChart 0 (cfg 0 0) • (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          mpsSingletChart 0 (cfg 0 1) • (EuclideanSpace.proj (0 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
      (hc00 ▸ hasFDerivAt_mpsSingletChart_00).fun_mul
        (hc01 ▸ hasFDerivAt_mpsSingletChart_01)
    exact (hasFDerivAt_div_real hnum hasFDerivAt_stateNormSq_mpsSingletChart hZne).congr_fderiv
      (by ext v; simp [h00_val, h01_val, hZ0])
  have hd0101 : HasFDerivAt
      (fun t ↦ mpsSingletChart t (cfg 0 1) * mpsSingletChart t (cfg 0 1) /
        stateNormSq (mpsSingletChart t))
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (1 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
    have hnum : HasFDerivAt
        (fun t ↦ mpsSingletChart t (cfg 0 1) * mpsSingletChart t (cfg 0 1))
        (mpsSingletChart 0 (cfg 0 1) • (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          mpsSingletChart 0 (cfg 0 1) • (EuclideanSpace.proj (1 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
      (hc01 ▸ hasFDerivAt_mpsSingletChart_01).fun_mul
        (hc01 ▸ hasFDerivAt_mpsSingletChart_01)
    exact (hasFDerivAt_div_real hnum hasFDerivAt_stateNormSq_mpsSingletChart hZne).congr_fderiv
      (by ext v; simp [h01_val, hZ0]; ring)
  have hd1101 : HasFDerivAt
      (fun t ↦ mpsSingletChart t (cfg 1 1) * mpsSingletChart t (cfg 0 1) /
        stateNormSq (mpsSingletChart t))
      ((1 / 2 : ℝ) • (EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 := by
    have hnum : HasFDerivAt
        (fun t ↦ mpsSingletChart t (cfg 1 1) * mpsSingletChart t (cfg 0 1))
        (mpsSingletChart 0 (cfg 1 1) • (EuclideanSpace.proj (1 : Fin 3) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) +
          mpsSingletChart 0 (cfg 0 1) • (EuclideanSpace.proj (2 : Fin 3) :
            EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 :=
      (hc11 ▸ hasFDerivAt_mpsSingletChart_11).fun_mul
        (hc01 ▸ hasFDerivAt_mpsSingletChart_01)
    exact (hasFDerivAt_div_real hnum hasFDerivAt_stateNormSq_mpsSingletChart hZne).congr_fderiv
      (by ext v; simp [h11_val, h01_val, hZ0])
  have hcol : ∀ (p q : Fin 2 × Fin 2) (k : Fin 3),
      HasFDerivAt (fun t ↦ mpsSingletChart t (cfg p.1 p.2) *
          mpsSingletChart t (cfg q.1 q.2) / stateNormSq (mpsSingletChart t))
        ((1 / 2 : ℝ) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) 0 →
      ∀ u : Fin 3 → ℝ,
        (coordJacobianMatrix (lsmRefDensity mpsSingletChart) 0).mulVecLin u = 0 → u k = 0 := by
    intro p q k hd u hu
    let α := densityCoordEquiv 2 (0, p, q)
    have hrow := congrFun hu α
    rw [Matrix.mulVecLin_apply] at hrow
    simp only [Pi.zero_apply] at hrow
    have hfn : (fun z : EuclideanSpace ℝ (Fin 3) ↦
        lsmRefDensity mpsSingletChart z α) =
        fun z ↦ mpsSingletChart z (cfg p.1 p.2) * mpsSingletChart z (cfg q.1 q.2) /
          stateNormSq (mpsSingletChart z) := funext fun z ↦ by
      have hid : (densityCoordEquiv 2).symm α = (0, p, q) := Equiv.symm_apply_apply _ _
      change reducedDensityMatrix (mpsSingletChart z)
        ((densityCoordEquiv 2).symm α).1.1 _
        ((densityCoordEquiv 2).symm α).2.1 ((densityCoordEquiv 2).symm α).2.2 = _
      simp only [hid]
      exact reducedDensityMatrix_fin_two (mpsSingletChart z) p q
    have hmul : (coordJacobianMatrix (lsmRefDensity mpsSingletChart) 0 *ᵥ u) α =
        ∑ i : Fin 3, fderiv ℝ (fun z ↦ lsmRefDensity mpsSingletChart z α) 0
          (EuclideanSpace.single i (1 : ℝ)) * u i := by
      simp only [Matrix.mulVec, dotProduct, coordJacobianMatrix_apply]
    rw [hmul, hfn, hd.fderiv] at hrow
    have hsimp : (∑ i : Fin 3, ((1 / 2 : ℝ) • (EuclideanSpace.proj k :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) (EuclideanSpace.single i (1 : ℝ)) * u i) =
        (1 / 2 : ℝ) * u k := by
      rw [Finset.sum_eq_single k]
      · simp [EuclideanSpace.single]
      · intro i _ hi; simp [EuclideanSpace.single, hi]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hsimp] at hrow
    exact (mul_eq_zero.mp hrow).resolve_left (by norm_num)
  refine (injective_iff_map_eq_zero _).2 fun u hu ↦ ?_
  ext k; fin_cases k
  · exact hcol (0, 0) (0, 1) 0 hd0001 u hu
  · exact hcol (0, 1) (0, 1) 1 hd0101 u hu
  · exact hcol (1, 1) (0, 1) 2 hd1101 u hu

/-- Non-degenerate 3-parameter open-boundary $L = 2, D = 2$ MPS singlet chart witness jointly
satisfying injectivity of `J_D`, `J_Hilb`, and `J_W`, positive definiteness of all four pullback
metrics `lsmMetricD`, `lsmMetricIH1`, `lsmMetricIH2` (for every `0 < ε`), and `lsmMetricW`, and
all four pushforward orthogonal projection identities. -/
theorem mpsSingletChart_posDef_witness (ε : ℝ) (hε : 0 < ε) :
    let W := mpsSingletChart
    let t₀ : EuclideanSpace ℝ (Fin 3) := 0
    let Dtilde : (i : ℕ) → i + 1 < 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun i hi ↦ reducedDensityMatrix (W t₀) i hi
    let g_D : Fin ((2 - 1) * 16) → ℝ := fun _ ↦ 1
    let g_H : Fin (2 ^ 2) → ℝ := fun _ ↦ 1
    W t₀ = openBoundaryMpsStateParam 2 2 (by omega) mpsWitnessParamL2D2 ∧
      stateNormSq (W t₀) = 2 ∧ lsmCost (W t₀) Dtilde = 0 ∧
      Function.Injective (coordJacobianMatrix (lsmRefDensity W) t₀).mulVecLin ∧
      Function.Injective (coordJacobianMatrix (lsmRefHilbert W) t₀).mulVecLin ∧
      Function.Injective (coordJacobianMatrix (lsmRefMPS W) t₀).mulVecLin ∧
      (lsmMetricD W t₀).PosDef ∧ (lsmMetricIH1 W t₀).PosDef ∧
      (lsmMetricIH2 W Dtilde ε t₀).PosDef ∧ (lsmMetricW W t₀).PosDef ∧
      (coordJacobianMatrix (lsmRefDensity W) t₀ *ᵥ
          (- (lsmMetricD W t₀)⁻¹ *ᵥ ((coordJacobianMatrix (lsmRefDensity W) t₀)ᵀ *ᵥ g_D)) =
        - metricOrthProjMatrix (coordJacobianMatrix (lsmRefDensity W) t₀) 1 *ᵥ
          ((1 : Matrix (Fin ((2 - 1) * 16)) (Fin ((2 - 1) * 16)) ℝ)⁻¹ *ᵥ g_D)) ∧
      (coordJacobianMatrix (lsmRefHilbert W) t₀ *ᵥ
          (- (lsmMetricIH1 W t₀)⁻¹ *ᵥ ((coordJacobianMatrix (lsmRefHilbert W) t₀)ᵀ *ᵥ g_H)) =
        - metricOrthProjMatrix (coordJacobianMatrix (lsmRefHilbert W) t₀) 1 *ᵥ
          ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ)⁻¹ *ᵥ g_H)) ∧
      (coordJacobianMatrix (lsmRefHilbert W) t₀ *ᵥ
          (- (lsmMetricIH2 W Dtilde ε t₀)⁻¹ *ᵥ
            ((coordJacobianMatrix (lsmRefHilbert W) t₀)ᵀ *ᵥ g_H)) =
        - metricOrthProjMatrix (coordJacobianMatrix (lsmRefHilbert W) t₀)
            (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W t₀)) ε) *ᵥ
          ((regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W t₀)) ε)⁻¹ *ᵥ g_H)) ∧
      (coordJacobianMatrix (lsmRefMPS W) t₀ *ᵥ
          (- (lsmMetricW W t₀)⁻¹ *ᵥ ((coordJacobianMatrix (lsmRefMPS W) t₀)ᵀ *ᵥ g_H)) =
        - metricOrthProjMatrix (coordJacobianMatrix (lsmRefMPS W) t₀) 1 *ᵥ
          ((1 : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℝ)⁻¹ *ᵥ g_H)) := by
  intro W t₀ Dtilde g_D g_H
  have hW0 : W t₀ = openBoundaryMpsStateParam 2 2 (by omega) mpsWitnessParamL2D2 := by
    simp [W, t₀, mpsSingletChart, mpsSingletChartMap_zero]
  have hnorm : stateNormSq (W t₀) = 2 := by
    rw [stateNormSq_mpsSingletChart]; simp [t₀]; norm_num
  have hne : stateNormSq (W t₀) ≠ 0 := by rw [hnorm]; norm_num
  have hG : (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W t₀)) ε).PosDef :=
    posDef_regHessian_lsmHilbert_zero_residual W hne hε
  have hJD := injective_coordJacobian_lsmRefDensity_singletChart
  have hJH := injective_coordJacobian_lsmRefHilbert_singletChart
  have hJW := injective_coordJacobian_lsmRefMPS_singletChart
  exact ⟨hW0, hnorm, lsmCost_eq_zero_of_eq (W t₀) Dtilde fun _ _ ↦ rfl, hJD, hJH, hJW,
    posDef_lsmMetricD W hJD, posDef_lsmMetricIH1 W hJH, posDef_lsmMetricIH2 W Dtilde hG hJH,
    posDef_lsmMetricW W hJW, mulVec_neg_inv_lsmMetricD W hJD g_D,
    mulVec_neg_inv_lsmMetricIH1 W hJH g_H, mulVec_neg_inv_lsmMetricIH2 W Dtilde hG hJH g_H,
    mulVec_neg_inv_lsmMetricW W hJW g_H⟩

/-- Unconditional non-vacuity witness on the 8-parameter true open-boundary $L = 2, D = 2$ MPS
space `openBoundaryMpsStateParam 2 2`: the spin-singlet state at `mpsWitnessParamL2D2` has
`stateNormSq = 2 ≠ 0`, unit-trace PSD reduced density matrix, zero least-squares cost,
unconditionally `PosSemidef` Hilbert Hessian and `PosDef` regularized Hessian for every `0 < ε`,
and positive-semidefinite nonzero pullback metrics `lsmMetricD`, `lsmMetricIH1`, `lsmMetricIH2`,
and `lsmMetricW`. -/
theorem mpsWitness_L2_D2 (ε : ℝ) (hε : 0 < ε) :
    let W := openBoundaryMpsStateParam 2 2 (by omega)
    let x := mpsWitnessParamL2D2
    let Dtilde : (i : ℕ) → i + 1 < 2 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun i hi ↦ reducedDensityMatrix (W x) i hi
    stateNormSq (W x) = 2 ∧ stateNormSq (W x) ≠ 0 ∧
      Matrix.trace (reducedDensityMatrix (W x) 0 (by omega)) = 1 ∧
      (reducedDensityMatrix (W x) 0 (by omega)).PosSemidef ∧ lsmCost (W x) Dtilde = 0 ∧
      (lsmHilbertHessian Dtilde (lsmRefHilbert W x)).PosSemidef ∧
      (regHessianMatrix (lsmHilbertHessian Dtilde (lsmRefHilbert W x)) ε).PosDef ∧
      (lsmMetricD W x).PosSemidef ∧ lsmMetricD W x ≠ 0 ∧
      (lsmMetricIH1 W x).PosSemidef ∧ lsmMetricIH1 W x ≠ 0 ∧
      (lsmMetricIH2 W Dtilde ε x).PosSemidef ∧ lsmMetricIH2 W Dtilde ε x ≠ 0 ∧
      (lsmMetricW W x).PosSemidef ∧ lsmMetricW W x ≠ 0 := by
  intro W x Dtilde
  have hnorm : stateNormSq (W x) = 2 := by
    have h0 : W x = mpsSingletChart 0 := by
      simp [W, x, mpsSingletChart, mpsSingletChartMap_zero]
    rw [h0, stateNormSq_mpsSingletChart]; simp; norm_num
  have hne : stateNormSq (W x) ≠ 0 := by rw [hnorm]; norm_num
  have hy : ∀ i (hi : i + 1 < 2),
      unnormReducedDensityMatrix
        (fun s ↦ lsmRefHilbert W x (spinConfigEquiv 2 s)) i hi = Dtilde i hi :=
    fun i hi ↦ unnormRdm_lsmRefHilbert_eq hne i hi
  have hH_psd := posSemidef_lsmHilbertHessian_of_eq Dtilde hy
  have hG_pd := posDef_regHessian_lsmHilbert_zero_residual W hne hε
  have hw := mpsSingletChart_posDef_witness ε hε
  have hmap_diff : DifferentiableAt ℝ mpsSingletChartMap 0 :=
    contDiff_mpsSingletChartMap.differentiable (by simp) 0
  have hW_smooth : ∀ s : SpinConfig 2,
      ContDiff ℝ ∞ (fun z ↦ openBoundaryMpsStateParam 2 2 (by omega) z s) :=
    contDiff_openBoundaryMpsStateParam 2 2 (by omega)
  have hD_diff : DifferentiableAt ℝ (lsmRefDensity W) x :=
    (contDiffAt_lsmRefDensity hW_smooth hne).differentiableAt (by simp)
  have hH_diff : DifferentiableAt ℝ (lsmRefHilbert W) x :=
    (contDiffAt_lsmRefHilbert hW_smooth hne).differentiableAt (by simp)
  have hM_diff : DifferentiableAt ℝ (lsmRefMPS W) x :=
    (contDiff_lsmRefMPS hW_smooth).differentiable (by simp) x
  have hJD_comp : coordJacobianMatrix (lsmRefDensity mpsSingletChart) 0 =
      coordJacobianMatrix (lsmRefDensity W) x * coordJacobianMatrix mpsSingletChartMap 0 := by
    change coordJacobianMatrix ((lsmRefDensity W) ∘ mpsSingletChartMap) 0 = _
    rw [coordJacobianMatrix_comp (by rwa [mpsSingletChartMap_zero]) hmap_diff,
      mpsSingletChartMap_zero]
  have hJH_comp : coordJacobianMatrix (lsmRefHilbert mpsSingletChart) 0 =
      coordJacobianMatrix (lsmRefHilbert W) x * coordJacobianMatrix mpsSingletChartMap 0 := by
    change coordJacobianMatrix ((lsmRefHilbert W) ∘ mpsSingletChartMap) 0 = _
    rw [coordJacobianMatrix_comp (by rwa [mpsSingletChartMap_zero]) hmap_diff,
      mpsSingletChartMap_zero]
  have hJM_comp : coordJacobianMatrix (lsmRefMPS mpsSingletChart) 0 =
      coordJacobianMatrix (lsmRefMPS W) x * coordJacobianMatrix mpsSingletChartMap 0 := by
    change coordJacobianMatrix ((lsmRefMPS W) ∘ mpsSingletChartMap) 0 = _
    rw [coordJacobianMatrix_comp (by rwa [mpsSingletChartMap_zero]) hmap_diff,
      mpsSingletChartMap_zero]
  have hnonzero_of_pullback : ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
      {B : Matrix (Fin 3) (Fin 3) ℝ} {J : Matrix (Fin n) (Fin 3) ℝ},
      B = pullbackMetricMatrix J A → B.PosDef → A ≠ 0 := by
    intro n A B J hB hB_pd hA0
    have hB0 : B = 0 := by rw [hB, hA0, pullbackMetricMatrix_def, Matrix.mul_zero, Matrix.zero_mul]
    rw [hB0] at hB_pd
    have hlt := hB_pd.dotProduct_mulVec_pos (x := fun _ : Fin 3 ↦ (1 : ℝ)) (fun h ↦ by
      have h0 := congrFun h 0; norm_num at h0)
    simp at hlt
  have hD_ne : lsmMetricD W x ≠ 0 := hnonzero_of_pullback
    (show lsmMetricD mpsSingletChart 0 =
        pullbackMetricMatrix (coordJacobianMatrix mpsSingletChartMap 0) (lsmMetricD W x) by
      rw [lsmMetricD_def, hJD_comp, pullbackMetricMatrix_mul, lsmMetricD_def]) hw.2.2.2.2.2.2.1
  have hIH1_ne : lsmMetricIH1 W x ≠ 0 := hnonzero_of_pullback
    (show lsmMetricIH1 mpsSingletChart 0 =
        pullbackMetricMatrix (coordJacobianMatrix mpsSingletChartMap 0) (lsmMetricIH1 W x) by
      rw [lsmMetricIH1_def, hJH_comp, pullbackMetricMatrix_mul, lsmMetricIH1_def])
    hw.2.2.2.2.2.2.2.1
  have hIH2_ne : lsmMetricIH2 W Dtilde ε x ≠ 0 := by
    have hcomp : lsmMetricIH2 mpsSingletChart
        (fun i hi ↦ reducedDensityMatrix (mpsSingletChart 0) i hi) ε 0 =
        pullbackMetricMatrix (coordJacobianMatrix mpsSingletChartMap 0)
          (lsmMetricIH2 W Dtilde ε x) := by
      have href : lsmRefHilbert mpsSingletChart 0 = lsmRefHilbert W x := by
        simp [lsmRefHilbert_def, mpsSingletChart, mpsSingletChartMap_zero, W, x]
      have hDeq : (fun i hi ↦ reducedDensityMatrix (mpsSingletChart 0) i hi) = Dtilde := by
        funext i hi; simp [Dtilde, mpsSingletChart, mpsSingletChartMap_zero, W, x]
      rw [lsmMetricIH2_def, hJH_comp, pullbackMetricMatrix_mul, lsmMetricIH2_def, href, hDeq]
    exact hnonzero_of_pullback hcomp hw.2.2.2.2.2.2.2.2.1
  have hW_ne : lsmMetricW W x ≠ 0 := hnonzero_of_pullback
    (show lsmMetricW mpsSingletChart 0 =
        pullbackMetricMatrix (coordJacobianMatrix mpsSingletChartMap 0) (lsmMetricW W x) by
      rw [lsmMetricW_def, hJM_comp, pullbackMetricMatrix_mul, lsmMetricW_def])
    hw.2.2.2.2.2.2.2.2.2.1
  exact ⟨hnorm, hne, reducedDensityMatrix_trace hne 0 (by omega),
    reducedDensityMatrix_posSemidef (W x) 0 (by omega),
    lsmCost_eq_zero_of_eq (W x) Dtilde fun _ _ ↦ rfl, hH_psd, hG_pd,
    posSemidef_lsmMetricD W x, hD_ne, posSemidef_lsmMetricIH1 W x, hIH1_ne,
    posSemidef_lsmMetricIH2 W Dtilde hG_pd.posSemidef, hIH2_ne,
    posSemidef_lsmMetricW W x, hW_ne⟩

end LeastSquaresWitnesses
end Papers.arxiv_2210_02764
end
end
