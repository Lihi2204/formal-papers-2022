/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11377.EulerSystem

import PaperLib.Analysis.PseudodifferentialHyperbolic.SymmetricHyperbolic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Local Existence of Classical $C^1$ Solutions to the Damped Compressible Euler Equations

Local-in-time existence of positive-density $C^1([0, T) \times \mathbb{R}^n)$ solutions to the
multidimensional isentropic compressible Euler equations with time-dependent damping
(`\eqref{main}`), proved under standard Lean axioms via the Kato–Majda quasilinear symmetric
hyperbolic theory (`TauCeti.katoMajda_quasilinear_symmetricHyperbolic`) applied to the autonomous
augmented $(\theta, u, \tau)$ reformulation of `\eqref{rmain}` on $\mathbb{R}^n$.

## Main declarations

* `Papers.arxiv_2211_11377.thetaInitPerturbation`,
  `Papers.arxiv_2211_11377.thetaInitPerturbation_def`,
  `Papers.arxiv_2211_11377.mul_thetaInitPerturbation`,
  `Papers.arxiv_2211_11377.support_thetaInitPerturbation_subset`,
  `Papers.arxiv_2211_11377.tendsto_thetaInitPerturbation_nhdsWithin_zero`: transformed initial
  sound-speed perturbation $\theta_0(x)$, compact support preservation, and the
  $\varepsilon \to 0^+$ asymptotic $\theta_0(x) \to \rho_0(x)$.
* `Papers.arxiv_2211_11377.dampedEuler_local_existence`: local $C^1$ positive-density existence
  for `IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u` given $C_c^\infty$ initial
  perturbations satisfying $1 + \varepsilon \rho_0(x) > 0$ everywhere.
* `Papers.arxiv_2211_11377.eulerLifespan_pos_of_pos_init`: strict positivity of `eulerLifespan`.
* `Papers.arxiv_2211_11377.exists_eps_dampedEuler_local_existence`: existence of an amplitude
  threshold $\varepsilon_1 > 0$ such that every $\varepsilon \in (0, \varepsilon_1)$ yields positive
  initial density, a local $C^1$ solution, and positive lifespan.
* `Papers.arxiv_2211_11377.dampedEuler_local_existence_bump_3d`: non-degenerate 3D compactly
  supported smooth bump witness.

## Source correspondence

Section 3 (`\label{sec:reformulation}`, lines 1384–1441) of N.-A. Lai and N. M. Schiavone,
*Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces techniques*
(`arXiv:2211.11377v1`, `20221121_LaiSchiavone.tex`):
* Initial transformed perturbation $\theta_0(x)$ (`lines 1413–1422`): `thetaInitPerturbation`,
  `mul_thetaInitPerturbation`, `support_thetaInitPerturbation_subset`,
  `tendsto_thetaInitPerturbation_nhdsWithin_zero`.
* Local $C^1$ positive-density existence (`lines 1424–1433`): `dampedEuler_local_existence`,
  `eulerLifespan_pos_of_pos_init`, `exists_eps_dampedEuler_local_existence`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Topology
open BesselPotentialSpace (toZeroAtInftyCLM)
open EuclideanSpace (single)
open TauCeti (CoordinateSpace)
open scoped ContDiff RealInnerProductSpace SchwartzMap BesselPotentialSpace

namespace Papers.arxiv_2211_11377

/-! ### 1. Transformed Initial Sound-Speed Perturbation $\theta_0$ -/

section InitialThetaPerturbation

private lemma hasDerivAt_eulerThetaVar {γ r : ℝ} (hγ : γ ≠ 1) (hr : 0 < r) :
    HasDerivAt (eulerThetaVar γ) (eulerSoundSpeed γ r / r) r := by
  have heq : eulerThetaVar γ = fun x ↦ (2 / (γ - 1)) * (x ^ ((γ - 1) / 2) - 1) := by
    ext x; rw [eulerThetaVar_def, eulerSoundSpeed_def]
  rw [heq]
  refine (((Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hr.ne')).sub_const 1).const_mul
    (2 / (γ - 1))).congr_deriv ?_
  rw [eulerSoundSpeed_def, Real.rpow_sub_one hr.ne']; field_simp [sub_ne_zero.mpr hγ, hr.ne']

/-- Transformed initial sound-speed perturbation
$\theta_0(x) = \frac{1}{\varepsilon} \cdot \frac{2}{\gamma - 1}(\sigma(1 + \varepsilon
\rho_0(x)) - 1)$ for $\varepsilon \neq 0$, extended continuously at $\varepsilon = 0$ by
$\rho_0(x)$. -/
def thetaInitPerturbation {n : ℕ} (γ ε : ℝ) (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ε = 0 then ρ₀ x else eulerThetaVar γ (1 + ε * ρ₀ x) / ε

/-- Definitional unfolding of `thetaInitPerturbation`. -/
theorem thetaInitPerturbation_def {n : ℕ} (γ ε : ℝ) (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    thetaInitPerturbation γ ε ρ₀ x =
      if ε = 0 then ρ₀ x else eulerThetaVar γ (1 + ε * ρ₀ x) / ε := rfl

/-- Exact scaling relation $\varepsilon \theta_0(x) = \theta(1 + \varepsilon \rho_0(x))$ for all
$\varepsilon \in \mathbb{R}$. -/
@[simp, grind =]
theorem mul_thetaInitPerturbation {n : ℕ} (γ ε : ℝ) (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ε * thetaInitPerturbation γ ε ρ₀ x = eulerThetaVar γ (1 + ε * ρ₀ x) := by
  by_cases hε : ε = 0 <;> simp [thetaInitPerturbation_def, hε, mul_div_cancel₀]

/-- Compact support preservation: if $\rho_0$ vanishes for $\|x\| > R$, then so does
`thetaInitPerturbation γ ε ρ₀`. -/
theorem support_thetaInitPerturbation_subset {n : ℕ} {γ ε R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) :
    thetaInitPerturbation γ ε ρ₀ x = 0 := by
  by_cases hε : ε = 0 <;> simp [thetaInitPerturbation_def, hε, hsupp x hx]

/-- Small-amplitude asymptotic $\theta_0(x) \to \rho_0(x)$ as $\varepsilon \to 0^+$ when
$\gamma > 1$. -/
theorem tendsto_thetaInitPerturbation_nhdsWithin_zero {n : ℕ} {γ : ℝ} (hγ : 1 < γ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun ε ↦ thetaInitPerturbation γ ε ρ₀ x) (𝓝[>] 0) (𝓝 (ρ₀ x)) := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ 1 + ε * ρ₀ x) (ρ₀ x) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).mul_const (ρ₀ x)).const_add (1 : ℝ) using 1; simp
  have houter : HasDerivAt (eulerThetaVar γ) 1 (1 + 0 * ρ₀ x) := by
    simpa only [zero_mul, add_zero, eulerSoundSpeed_one, div_one] using
      hasDerivAt_eulerThetaVar hγ.ne' one_pos
  have hslope := ((houter.comp (0 : ℝ) hlin).congr_deriv (one_mul _)).tendsto_slope_zero
  simp only [Function.comp_apply, zero_mul, add_zero, eulerThetaVar_one, sub_zero,
    smul_eq_mul] at hslope
  refine (hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : ε ≠ 0 := ne_of_gt hε; simp [thetaInitPerturbation_def, hε0, div_eq_inv_mul]

end InitialThetaPerturbation

/-! ### 2. Autonomous Quasilinear Symmetric Hyperbolic Embedding of `\eqref{rmain}` -/

section QuasilinearEmbedding

private def idxTheta (n : ℕ) : Fin (n + 2) := 0
private def idxVel {n : ℕ} (i : Fin n) : Fin (n + 2) := ⟨i.1 + 1, by omega⟩
private def idxTau (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

private lemma idxTheta_ne_idxVel {n : ℕ} (i : Fin n) : idxTheta n ≠ idxVel i := by
  intro h; have := congrArg Fin.val h; dsimp [idxTheta, idxVel] at this; omega
private lemma idxTheta_ne_idxTau (n : ℕ) : idxTheta n ≠ idxTau n := by
  intro h; have := congrArg Fin.val h; dsimp [idxTheta, idxTau] at this; omega
private lemma idxVel_ne_idxTau {n : ℕ} (i : Fin n) : idxVel i ≠ idxTau n := by
  intro h; have := congrArg Fin.val h; dsimp [idxVel, idxTau] at this; omega
private lemma idxVel_injective (n : ℕ) : Function.Injective (idxVel (n := n)) := by
  intro i j h; ext; have := congrArg Fin.val h; dsimp [idxVel] at this; omega

private lemma fin_n_add_two_cases {n : ℕ} (α : Fin (n + 2)) :
    α = idxTheta n ∨ (∃ i : Fin n, α = idxVel i) ∨ α = idxTau n := by
  rcases eq_or_ne α.1 0 with h0 | h0
  · exact Or.inl (Fin.ext h0)
  · rcases eq_or_ne α.1 (n + 1) with hn | hn
    · exact Or.inr (Or.inr (Fin.ext hn))
    · exact Or.inr (Or.inl ⟨⟨α.1 - 1, by omega⟩, Fin.ext (by dsimp [idxVel]; omega)⟩)

private lemma sum_fin_n_add_two {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (n + 2) → M) :
    ∑ α : Fin (n + 2), f α = f (idxTheta n) + (∑ i : Fin n, f (idxVel i)) + f (idxTau n) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]; rfl

private def coordCLM {n : ℕ} (α : Fin (n + 2)) : (Fin (n + 2) → ℂ) →L[ℝ] ℂ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) ↦ ℂ) α
private def reCoordCLM {n : ℕ} (α : Fin (n + 2)) : (Fin (n + 2) → ℂ) →L[ℝ] ℝ :=
  Complex.reCLM.comp (coordCLM α)
private def projVelCLM (n : ℕ) : (Fin (n + 2) → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ reCoordCLM (idxVel i))
private lemma projVelCLM_apply {n : ℕ} (w : Fin (n + 2) → ℂ) (i : Fin n) :
    projVelCLM n w i = (w (idxVel i)).re := rfl

private def posClamp (r : ℝ) : ℝ :=
  1 / 2 + (r - 1 / 2) * Real.smoothTransition (2 * (r - 1 / 2))

private lemma one_half_le_posClamp (r : ℝ) : 1 / 2 ≤ posClamp r := by
  by_cases hr : r ≤ 1 / 2
  · have htr := Real.smoothTransition.zero_of_nonpos (by linarith : 2 * (r - 1 / 2) ≤ 0)
    dsimp only [posClamp]; rw [htr]; norm_num
  · have htr := Real.smoothTransition.nonneg (2 * (r - 1 / 2)); dsimp only [posClamp]; nlinarith

private lemma posClamp_eq_of_one_le {r : ℝ} (hr : 1 ≤ r) : posClamp r = r := by
  have htr := Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * (r - 1 / 2))
  dsimp only [posClamp]; rw [htr]; ring

private lemma contDiff_posClamp : ContDiff ℝ ∞ posClamp :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))))

private lemma one_add_log_posClamp_pos (r : ℝ) : 0 < 1 + Real.log (posClamp r) := by
  have hle := Real.log_le_log (by norm_num) (one_half_le_posClamp r)
  have hlog2 := (Real.log_lt_iff_lt_exp zero_lt_two).mpr
    (by linarith [Real.add_one_lt_exp one_ne_zero])
  rw [one_div, Real.log_inv] at hle; linarith

private def dampFn (μ lam r : ℝ) : ℝ := μ * (1 + Real.log (posClamp r)) ^ (-lam)
private lemma dampFn_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (lam r : ℝ) : 0 ≤ dampFn μ lam r :=
  mul_nonneg hμ (Real.rpow_pos_of_pos (one_add_log_posClamp_pos r) _).le
private lemma dampFn_exp (μ lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    dampFn μ lam (Real.exp t) = μ / (1 + t) ^ lam := by
  rw [dampFn, posClamp_eq_of_one_le (Real.one_le_exp ht), Real.log_exp,
    Real.rpow_neg (by linarith), div_eq_mul_inv]

private lemma contDiff_dampFn (μ lam : ℝ) : ContDiff ℝ ∞ (dampFn μ lam) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_posClamp.log fun r ↦
    (lt_of_lt_of_le (by norm_num) (one_half_le_posClamp r)).ne')).rpow_const_of_ne
    fun r ↦ (one_add_log_posClamp_pos r).ne')

private def euler𝒜Real (n : ℕ) (γ : ℝ) (j : Fin n) (w : Fin (n + 2) → ℂ)
    (α β : Fin (n + 2)) : ℝ :=
  let σ : ℝ := 1 + ((γ - 1) / 2) * (w (idxTheta n)).re; let uj : ℝ := (w (idxVel j)).re
  if α = idxTheta n ∧ β = idxTheta n then uj
  else if α = idxTheta n ∧ β = idxVel j then σ
  else if α = idxVel j ∧ β = idxTheta n then σ
  else if α = β ∧ α ≠ idxTheta n ∧ α ≠ idxTau n then uj else 0

private lemma euler𝒜Real_symm (n : ℕ) (γ : ℝ) (j : Fin n) (w : Fin (n + 2) → ℂ)
    (α β : Fin (n + 2)) : euler𝒜Real n γ j w α β = euler𝒜Real n γ j w β α := by
  dsimp only [euler𝒜Real]
  rcases fin_n_add_two_cases α with rfl | ⟨i, rfl⟩ | rfl <;>
    rcases fin_n_add_two_cases β with rfl | ⟨k, rfl⟩ | rfl
  · rfl
  · by_cases hk : k = j <;> simp [idxTheta_ne_idxVel, (idxTheta_ne_idxVel _).symm, hk]
  · simp [idxTheta_ne_idxTau, (idxTheta_ne_idxTau _).symm]
  · by_cases hi : i = j <;> simp [idxTheta_ne_idxVel, (idxTheta_ne_idxVel _).symm, hi]
  · by_cases hik : i = k
    · subst hik; simp [(idxTheta_ne_idxVel _).symm, idxVel_ne_idxTau]
    · have hne : idxVel i ≠ idxVel k := fun h ↦ hik (idxVel_injective n h)
      simp [(idxTheta_ne_idxVel _).symm, hne, hne.symm]
  · simp [(idxTheta_ne_idxVel _).symm, idxVel_ne_idxTau, (idxVel_ne_idxTau _).symm,
      (idxTheta_ne_idxTau _).symm]
  · simp [idxTheta_ne_idxTau, (idxTheta_ne_idxTau _).symm]
  · simp [(idxTheta_ne_idxVel _).symm, idxVel_ne_idxTau, (idxVel_ne_idxTau _).symm,
      (idxTheta_ne_idxTau _).symm]
  · rfl

private def euler𝒜 (n : ℕ) (γ : ℝ) (j : Fin n) (w : Fin (n + 2) → ℂ) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ :=
  Matrix.of fun α β ↦ ((euler𝒜Real n γ j w α β : ℝ) : ℂ)

private def eulerℱ (n : ℕ) (μ lam : ℝ) (w : Fin (n + 2) → ℂ) (α : Fin (n + 2)) : ℂ :=
  if α = idxTheta n then 0 else if α = idxTau n then w (idxTau n)
  else -((dampFn μ lam (w (idxTau n)).re : ℝ) : ℂ) * w α

private lemma isSmoothQuasilinearSymmetricHyperbolic_euler (n : ℕ) (γ μ lam : ℝ) :
    TauCeti.IsSmoothQuasilinearSymmetricHyperbolic (univ : Set (Fin (n + 2) → ℂ))
      (fun _ ↦ (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ)) (euler𝒜 n γ) (eulerℱ n μ lam) := by
  rw [TauCeti.isSmoothQuasilinearSymmetricHyperbolic_iff]
  have hσ_cd : ContDiff ℝ ∞ (fun w : Fin (n + 2) → ℂ ↦
      ((1 + ((γ - 1) / 2) * reCoordCLM (idxTheta n) w : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_const.mul (reCoordCLM (idxTheta n)).contDiff))
  have huj_cd : ∀ j : Fin n,
      ContDiff ℝ ∞ (fun w : Fin (n + 2) → ℂ ↦ ((reCoordCLM (idxVel j) w : ℝ) : ℂ)) := fun j ↦
    Complex.ofRealCLM.contDiff.comp (reCoordCLM (idxVel j)).contDiff
  refine ⟨isOpen_univ, mem_univ _, fun _ _ ↦ contDiffOn_const, fun j α β ↦ ?_, ?_, ?_, ?_⟩
  · dsimp only [euler𝒜, Matrix.of_apply, euler𝒜Real]; split_ifs
    · exact (huj_cd j).contDiffOn
    · exact hσ_cd.contDiffOn
    · exact hσ_cd.contDiffOn
    · exact (huj_cd j).contDiffOn
    · exact contDiffOn_const
  · refine (contDiff_pi.mpr fun α ↦ ?_).contDiffOn; dsimp only [eulerℱ]; split_ifs
    · exact contDiff_const
    · exact (coordCLM (idxTau n)).contDiff
    · exact (Complex.ofRealCLM.contDiff.comp
        ((contDiff_dampFn μ lam).comp (reCoordCLM (idxTau n)).contDiff)).neg.mul
        (coordCLM α).contDiff
  · ext α; dsimp only [eulerℱ]; split_ifs <;> simp
  · intro w _; refine ⟨Matrix.isHermitian_one, fun j ↦ ?_, fun v hv ↦ ?_⟩
    · ext α β; simp [Matrix.conjTranspose_apply, euler𝒜, euler𝒜Real_symm]
    · have hre : (dotProduct (star v) ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ).mulVec v)).re =
          ∑ α, ‖v α‖ ^ 2 := by
        simp only [Matrix.one_mulVec, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre]; obtain ⟨α, hα⟩ := Function.ne_iff.mp hv
      exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hα) 2)
        (Finset.single_le_sum (fun β _ ↦ sq_nonneg ‖v β‖) (Finset.mem_univ α))

end QuasilinearEmbedding

/-! ### 3. Coarse Finite Speed for the Real $(\theta, u)$ System -/

section RealFiniteSpeed

private lemma contDiffOn_Ico_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) :
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ f s x)
      (fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) t) ∧
    (∀ t ∈ Ico 0 T, ∀ x, HasFDerivAt (f t) ((fderivWithin ℝ (Function.uncurry f)
      (Ico 0 T ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x) := by
  have hdiff := hf.differentiableOn one_ne_zero; refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hmem : (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E) := ⟨ht, mem_univ x⟩
    have hsub : Ioo 0 T ×ˢ (univ : Set E) ⊆ Ico 0 T ×ˢ (univ : Set E) :=
      prod_mono Ioo_subset_Ico_self Subset.rfl
    have hda := ((hdiff (t, x) (hsub hmem)).mono hsub).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
    have heq := hda.hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ) (t, x) (hsub hmem))
    exact ((hda.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt).congr_deriv
      (show (fderiv ℝ (Function.uncurry f) (t, x) ∘L ContinuousLinearMap.inl ℝ ℝ E) 1 =
        fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) (1, 0) by
        simp [ContinuousLinearMap.comp_apply, heq])
  · exact ((hdiff (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y _ ↦ ⟨ht, mem_univ y⟩).hasFDerivAt
      univ_mem

private lemma contDiffOn_Ico_slice_space {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (f t) :=
  contDiffOn_univ.mp <| hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ ↦ ⟨ht, mem_univ x⟩

private lemma hasFDerivAt_eucl_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin n)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : E}
    (hf : HasFDerivAt f f' x) (i : Fin n) :
    HasFDerivAt (fun y ↦ f y i) ((PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i).comp f') x := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
  change HasFDerivAt (P ∘ f) (P.comp f') x; exact P.hasFDerivAt.comp x hf

private lemma contDiff_eucl_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) (i : Fin n) :
    ContDiff ℝ 1 (fun y ↦ f y i) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
  change ContDiff ℝ 1 (P ∘ f); exact P.contDiff.comp hf

private lemma sum_mul_fderiv_single_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i • L (single i 1) = L v := by
  have hsum : (∑ i : Fin n, v i • single i (1 : ℝ)) = v := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul L (v i) (single i 1)).symm

private lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x v : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [show (fun y ↦ f y * g y) = f * g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

private lemma sum_sq_eucl {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (v i) ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

private lemma outside_closedBall_lt {n : ℕ} {R_sp : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) : R_sp < ‖x‖ := by
  simpa [mem_closedBall, dist_zero_right] using hx

private def coneNegWeight {n : ℕ} (speed shift : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (δ t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((shift - speed * t - √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ)

private lemma coneNegWeight_hyperbolic_ineq {n : ℕ} {speed shift δ t : ℝ}
    {x₀ x u : EuclideanSpace ℝ (Fin n)} {θ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c)
    (hsp : 0 < (shift - speed * t - √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ → ‖u‖ + c ≤ speed) :
    (1 / 2) * deriv (fun s ↦ coneNegWeight speed shift x₀ δ s x) t * (θ ^ 2 + ‖u‖ ^ 2) +
      (1 / 2) * fderiv ℝ (coneNegWeight speed shift x₀ δ t) x u * (θ ^ 2 + ‖u‖ ^ 2) +
      c * θ * fderiv ℝ (coneNegWeight speed shift x₀ δ t) x u ≤ 0 := by
  let arg := (shift - speed * t - √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ
  have hpos : 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := by positivity
  let q : EuclideanSpace ℝ (Fin n) := (√(‖x - x₀‖ ^ 2 + δ ^ 2))⁻¹ • (x - x₀)
  have hq : ‖q‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)),
      ← div_eq_inv_mul, div_lt_one (Real.sqrt_pos.mpr hpos)]
    conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x - x₀))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hδ))
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y - x₀‖ ^ 2 + δ ^ 2))
      (innerSL ℝ q) x := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 + δ ^ 2)
        ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
      simpa [Function.comp_def, two_nsmul, two_smul] using (((hasStrictFDerivAt_norm_sq
        (x - x₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).add_const (δ ^ 2))
    exact ((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x h1).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [q, smul_eq_mul]; ring)
  have hwt : deriv (fun s ↦ coneNegWeight speed shift x₀ δ s x) t =
      deriv Real.smoothTransition arg * (-speed / δ) :=
    ((((((hasDerivAt_id t).const_mul speed).const_sub shift).sub_const
      (√(‖x - x₀‖ ^ 2 + δ ^ 2))).div_const δ).congr_deriv (by ring)).smoothTransition.deriv
  have hφx : HasFDerivAt (fun y ↦ (shift - speed * t - √(‖y - x₀‖ ^ 2 + δ ^ 2)) / δ)
      ((-1 / δ) • innerSL ℝ q) x := by
    simpa [div_eq_inv_mul] using
      (((hasFDerivAt_const (𝕜 := ℝ) (shift - speed * t) x).sub hsq).const_mul δ⁻¹).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul])
  have hwx : fderiv ℝ (coneNegWeight speed shift x₀ δ t) x u =
      deriv Real.smoothTransition arg * ((-1 / δ) * ⟪q, u⟫) := by
    rw [show coneNegWeight speed shift x₀ δ t = fun y ↦
      Real.smoothTransition ((shift - speed * t - √(‖y - x₀‖ ^ 2 + δ ^ 2)) / δ) from rfl,
      hφx.smoothTransition.fderiv]; dsimp only [arg]; simp [smul_eq_mul]
  rw [hwt, hwx]; by_cases harg : arg ≤ 0
  · have hmin : IsLocalMin Real.smoothTransition 0 :=
      Eventually.of_forall fun y ↦ by simpa using Real.smoothTransition.nonneg y
    simp [harg.lt_or_eq.elim Real.smoothTransition.deriv_of_neg fun h ↦ h ▸ hmin.deriv_eq_zero]
  · have hsp' := hsp (lt_of_not_ge harg)
    have hqu : |(-1 : ℝ) * ⟪q, u⟫| ≤ ‖u‖ := by
      simpa using (abs_real_inner_le_norm q u).trans (mul_le_of_le_one_left (norm_nonneg _) hq.le)
    have hA : (1 / 2) * ((-1 : ℝ) * ⟪q, u⟫) * (θ ^ 2 + ‖u‖ ^ 2) ≤
        (1 / 2) * ‖u‖ * (θ ^ 2 + ‖u‖ ^ 2) := by
      have := (le_abs_self _).trans hqu; nlinarith [sq_nonneg θ, sq_nonneg ‖u‖]
    have hB : c * θ * ((-1 : ℝ) * ⟪q, u⟫) ≤ (1 / 2) * c * (θ ^ 2 + ‖u‖ ^ 2) := by
      have h1 : θ * ((-1 : ℝ) * ⟪q, u⟫) ≤ |θ| * ‖u‖ :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hqu (abs_nonneg _))
      nlinarith [two_mul_le_add_sq |θ| ‖u‖, sq_abs θ, hc]
    have hfac : (1 / 2) * (deriv Real.smoothTransition arg * (-speed / δ)) * (θ ^ 2 + ‖u‖ ^ 2) +
        (1 / 2) * (deriv Real.smoothTransition arg * ((-1 / δ) * ⟪q, u⟫)) * (θ ^ 2 + ‖u‖ ^ 2) +
        c * θ * (deriv Real.smoothTransition arg * ((-1 / δ) * ⟪q, u⟫)) =
        (deriv Real.smoothTransition arg / δ) * (-(speed / 2) * (θ ^ 2 + ‖u‖ ^ 2) +
          ((1 / 2) * ((-1 : ℝ) * ⟪q, u⟫) * (θ ^ 2 + ‖u‖ ^ 2) +
            c * θ * ((-1 : ℝ) * ⟪q, u⟫))) := by ring
    rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg Real.smoothTransition.monotone.deriv_nonneg hδ.le)
      (by nlinarith [sq_nonneg θ, sq_nonneg ‖u‖, norm_nonneg u])

private lemma integrable_of_vanish_outside_closedBall {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport <| HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) fun x hx ↦
    hsupp x (outside_closedBall_lt hx)

private lemma sum_integral_mul_fderiv_eq_neg {n : ℕ} (R_sp : ℝ)
    {f g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hvan : ∀ i, ∀ x, R_sp < ‖x‖ → f i x = 0) :
    (∫ x, ∑ i : Fin n, f i x * fderiv ℝ (g i) x (single i 1) =
      -∫ x, ∑ i : Fin n, fderiv ℝ (f i) x (single i 1) * g i x) ∧
    Integrable (fun x ↦ ∑ i : Fin n, f i x * fderiv ℝ (g i) x (single i 1)) volume ∧
    Integrable (fun x ↦ ∑ i : Fin n, fderiv ℝ (f i) x (single i 1) * g i x) volume := by
  have hfd0 : ∀ i, ∀ x, R_sp < ‖x‖ → fderiv ℝ (f i) x = 0 := fun i x hx ↦ by
    have hev : f i =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) (hvan i)
    rw [hev.fderiv_eq, fderiv_const_apply]
  have hi1 : ∀ i, Integrable (fun x ↦ f i x * fderiv ℝ (g i) x (single i 1)) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((hf i).continuous.mul (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun x hx ↦ by simp [hvan i x hx]
  have hi2 : ∀ i, Integrable (fun x ↦ fderiv ℝ (f i) x (single i 1) * g i x) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hg i).continuous)
      fun x hx ↦ by rw [hfd0 i x hx]; simp
  have hi3 : ∀ i, Integrable (fun x ↦ f i x * g i x) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp ((hf i).continuous.mul (hg i).continuous)
      fun x hx ↦ by simp [hvan i x hx]
  refine ⟨?_, integrable_finsetSum _ fun i _ ↦ hi1 i, integrable_finsetSum _ fun i _ ↦ hi2 i⟩
  rw [integral_finsetSum _ fun i _ ↦ hi1 i, integral_finsetSum _ fun i _ ↦ hi2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi2 i) (hi1 i) (hi3 i)
    (fun x _ ↦ (hf i).differentiable one_ne_zero x) (fun x _ ↦ (hg i).differentiable one_ne_zero x)

private lemma hasDerivAt_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ w s x) (fderiv ℝ (Function.uncurry w) (t, x) (1, 0)) t := by
  simpa [Function.comp_def, ContinuousLinearMap.coe_comp] using
    ((hwc.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t x)).hasDerivAt

private def thetaVelEnergyDens {n : ℕ} (θ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * (w t x * (θ t x ^ 2 + ‖u t x‖ ^ 2))

private def thetaVelEnergyDerivDens {n : ℕ} (T : ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * (fderiv ℝ (Function.uncurry w) (t, x) (1, 0) * (θ t x ^ 2 + ‖u t x‖ ^ 2)) +
    w t x * (θ t x * fderivWithin ℝ (Function.uncurry θ) (Ico 0 T ×ˢ univ) (t, x) (1, 0) +
      ∑ i : Fin n, u t x i *
        (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) i)

private lemma thetaVel_pointwise_energy_le {n : ℕ} {T₁ t : ℝ} (ht : t ∈ Ioo 0 T₁)
    {θ c damp : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hθc : ContDiffOn ℝ 1 (Function.uncurry θ) (Ico 0 T₁ ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T₁ ×ˢ univ))
    (hdamp_nn : ∀ x, 0 ≤ damp t x)
    (hθ_pde : ∀ x, deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) +
      c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1) = 0)
    (hu_pde : ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) +
      c t x * fderiv ℝ (θ t) x (single i 1) + damp t x * u t x i = 0)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (hwnn : ∀ x, 0 ≤ w t x) (x : EuclideanSpace ℝ (Fin n)) :
    thetaVelEnergyDerivDens T₁ θ u w t x ≤
      (1 / 2) * deriv (fun s ↦ w s x) t * (θ t x ^ 2 + ‖u t x‖ ^ 2) -
      (1 / 2) * ∑ j : Fin n, (w t x * u t x j) *
        fderiv ℝ (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) x (single j 1) -
      ∑ i : Fin n, (w t x * c t x) * fderiv ℝ (fun y ↦ θ t y * u t y i) x (single i 1) := by
  have htIco := Ioo_subset_Ico_self ht
  have hθ_fd := contDiffOn_Ico_hasFDerivAt hθc; have hu_fd := contDiffOn_Ico_hasFDerivAt huc
  have hθ_cd := contDiffOn_Ico_slice_space hθc htIco
  have hui_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ u t y i) := fun i ↦
    contDiff_eucl_coord (contDiffOn_Ico_slice_space huc htIco) i
  have hut_eq : ∀ i : Fin n, (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ)
      (t, x) (1, 0)) i = deriv (fun s ↦ u s x i) t := fun i ↦
    ((PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (hu_fd.1 t ht x)).deriv.symm
  have hut_val : ∀ i : Fin n, deriv (fun s ↦ u s x i) t =
      -(∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) -
        c t x * fderiv ℝ (θ t) x (single i 1) - damp t x * u t x i := fun i ↦ by
    linarith [hu_pde x i]
  have hfd_norm : ∀ j : Fin n, fderiv ℝ (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) x (single j 1) =
      2 * θ t x * fderiv ℝ (θ t) x (single j 1) +
        2 * ∑ i : Fin n, u t x i * fderiv ℝ (fun y ↦ u t y i) x (single j 1) := fun j ↦ by
    have hsum : (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) = (fun y ↦ θ t y ^ 2) +
        ∑ i : Fin n, fun y ↦ (u t y i) ^ 2 := funext fun y ↦ by simp [sum_sq_eucl, Finset.sum_apply]
    rw [hsum, (((hθ_cd.differentiable one_ne_zero x).hasFDerivAt.pow 2).add (HasFDerivAt.sum
      fun i _ ↦ ((hui_cd i).differentiable one_ne_zero x).hasFDerivAt.pow 2)).fderiv]
    simp [Finset.mul_sum, smul_eq_mul, mul_assoc]
  have hfd_prod : ∀ i : Fin n, fderiv ℝ (fun y ↦ θ t y * u t y i) x (single i 1) =
      θ t x * fderiv ℝ (fun y ↦ u t y i) x (single i 1) +
        u t x i * fderiv ℝ (θ t) x (single i 1) := fun i ↦ by
    rw [fderiv_mul_apply (hθ_cd.differentiable one_ne_zero x)
      ((hui_cd i).differentiable one_ne_zero x)]; ring
  have hs1 : ∑ i : Fin n, w t x * (u t x i * (θ t x * fderiv ℝ (θ t) x (single i 1))) =
      w t x * (θ t x * fderiv ℝ (θ t) x (u t x)) := by
    have hθ_lin := (sum_mul_fderiv_single_eq (fderiv ℝ (θ t) x) (u t x)).symm
    simp only [smul_eq_mul] at hθ_lin; rw [hθ_lin, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ i : Fin n, w t x * (u t x i *
        ∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) =
      ∑ j : Fin n, (1 / 2) * (w t x * u t x j *
        (2 * ∑ i : Fin n, u t x i * fderiv ℝ (fun y ↦ u t y i) x (single j 1))) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3 : ∑ i : Fin n, (w t x * c t x) * (θ t x * fderiv ℝ (fun y ↦ u t y i) x (single i 1)) =
      w t x * (θ t x * (c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3b : ∑ i : Fin n, (w t x * c t x) * (u t x i * fderiv ℝ (θ t) x (single i 1)) =
      ∑ i : Fin n, w t x * (u t x i * (c t x * fderiv ℝ (θ t) x (single i 1))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1b : ∑ j : Fin n, (1 / 2) * (w t x * u t x j *
        (2 * θ t x * fderiv ℝ (θ t) x (single j 1))) =
      ∑ i : Fin n, w t x * (u t x i * (θ t x * fderiv ℝ (θ t) x (single i 1))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdamp_le : 0 ≤ ∑ i : Fin n, w t x * (u t x i * (damp t x * u t x i)) :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [show w t x * (u t x i * (damp t x * u t x i)) = w t x * damp t x * (u t x i) ^ 2 by ring]
      exact mul_nonneg (mul_nonneg (hwnn x) (hdamp_nn x)) (sq_nonneg _)
  dsimp only [thetaVelEnergyDerivDens]
  rw [(hasDerivAt_uncurry_fst hwc t x).deriv.symm, (hθ_fd.1 t ht x).deriv.symm,
    show deriv (fun s ↦ θ s x) t = -fderiv ℝ (θ t) x (u t x) -
      c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1) by linarith [hθ_pde x]]
  simp only [hut_eq, hut_val, hfd_norm, hfd_prod, mul_add, mul_sub, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [Finset.mul_sum] at hs2 hs3; linarith [hs1, hs1b, hs2, hs3, hs3b, hdamp_le]

private lemma thetaVel_ibp_energy_bound {n : ℕ} {T₁ b R_sp t M₀ : ℝ}
    (ht : t ∈ Ioo 0 b) (hb : b < T₁) {θ c damp : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hθc : ContDiffOn ℝ 1 (Function.uncurry θ) (Ico 0 T₁ ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T₁ ×ˢ univ))
    (hcc : ContDiffOn ℝ 1 (Function.uncurry c) (Ico 0 T₁ ×ˢ univ))
    (hdamp_nn : ∀ x, 0 ≤ damp t x)
    (hθ_pde : ∀ x, deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) +
      c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1) = 0)
    (hu_pde : ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) +
      c t x * fderiv ℝ (θ t) x (single i 1) + damp t x * u t x i = 0)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (hwnn : ∀ x, 0 ≤ w t x) (hsupp_w : ∀ s ∈ Icc 0 b, ∀ x, R_sp < ‖x‖ → w s x = 0)
    (hD_int : Integrable (thetaVelEnergyDerivDens T₁ θ u w t) volume)
    (hcone : ∀ x, (1 / 2) * deriv (fun s ↦ w s x) t * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
      (1 / 2) * fderiv ℝ (w t) x (u t x) * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
      c t x * θ t x * fderiv ℝ (w t) x (u t x) ≤ 0)
    (hM₀ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp,
      (1 / 2) * |∑ i : Fin n, (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) (t, x)
          (0, single i 1)) i| +
        (1 / 2) * ‖(fderivWithin ℝ (Function.uncurry c) (Ico 0 T₁ ×ˢ univ) (t, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ _)‖ ≤ M₀) :
    ∫ x : EuclideanSpace ℝ (Fin n), thetaVelEnergyDerivDens T₁ θ u w t x ≤
      (2 * M₀) * ∫ x : EuclideanSpace ℝ (Fin n), thetaVelEnergyDens θ u w t x := by
  have ht0T : t ∈ Ioo 0 T₁ := ⟨ht.1, ht.2.trans hb⟩
  have htIco := Ioo_subset_Ico_self ht0T; have htIcc := Ioo_subset_Icc_self ht
  have hu_fd := contDiffOn_Ico_hasFDerivAt huc; have hc_fd := contDiffOn_Ico_hasFDerivAt hcc
  have hw_cd : ContDiff ℝ 1 (w t) := hwc.comp (contDiff_const.prodMk contDiff_id)
  have hθ_cd := contDiffOn_Ico_slice_space hθc htIco
  have hc_cd := contDiffOn_Ico_slice_space hcc htIco
  have hui_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ u t y i) := fun i ↦
    contDiff_eucl_coord (contDiffOn_Ico_slice_space huc htIco) i
  have hθu_cd : ContDiff ℝ 1 (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) := by
    have hsum : (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) = fun y ↦ θ t y ^ 2 + ∑ i, (u t y i) ^ 2 :=
      funext fun y ↦ by rw [sum_sq_eucl]
    rw [hsum]; exact (hθ_cd.pow 2).add (ContDiff.sum fun i _ ↦ (hui_cd i).pow 2)
  have hderiv_w_cont : Continuous fun x ↦ deriv (fun s ↦ w s x) t := by
    simp_rw [show ∀ x, deriv (fun s ↦ w s x) t = fderiv ℝ (Function.uncurry w) (t, x) (1, 0) from
      fun x ↦ (hasDerivAt_uncurry_fst hwc t x).deriv]
    exact ((hwc.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  let I₁ := fun x ↦ (1 / 2) * deriv (fun s ↦ w s x) t * (θ t x ^ 2 + ‖u t x‖ ^ 2)
  let I₂ := fun x ↦ ∑ j : Fin n, (w t x * u t x j) *
    fderiv ℝ (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) x (single j 1)
  let I₃ := fun x ↦ ∑ i : Fin n, (w t x * c t x) *
    fderiv ℝ (fun y ↦ θ t y * u t y i) x (single i 1)
  let S₂ := fun x ↦ ∑ j : Fin n,
    fderiv ℝ (fun y ↦ w t y * u t y j) x (single j 1) * (θ t x ^ 2 + ‖u t x‖ ^ 2)
  let S₃ := fun x ↦ ∑ i : Fin n,
    fderiv ℝ (fun y ↦ w t y * c t y) x (single i 1) * (θ t x * u t x i)
  have hwt_van : ∀ x, R_sp < ‖x‖ → deriv (fun s ↦ w s x) t = 0 := fun x hx ↦ by
    have hev : (fun s ↦ w s x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hsupp_w s (Ioo_subset_Icc_self hs) x hx
    rw [hev.deriv_eq, deriv_const]
  have h_int1 : Integrable I₁ volume := integrable_of_vanish_outside_closedBall R_sp
    ((continuous_const.mul hderiv_w_cont).mul hθu_cd.continuous)
    fun x hx ↦ by simp [I₁, hwt_van x hx]
  obtain ⟨hibp1, hi2, hs2⟩ := sum_integral_mul_fderiv_eq_neg R_sp
    (f := fun j y ↦ w t y * u t y j) (g := fun _ y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2)
    (fun j ↦ hw_cd.mul (hui_cd j)) (fun _ ↦ hθu_cd) fun _ x hx ↦ by simp [hsupp_w t htIcc x hx]
  obtain ⟨hibp2, hi3, hs3⟩ := sum_integral_mul_fderiv_eq_neg R_sp
    (f := fun _ y ↦ w t y * c t y) (g := fun i y ↦ θ t y * u t y i)
    (fun _ ↦ hw_cd.mul hc_cd) (fun i ↦ hθ_cd.mul (hui_cd i))
    fun _ x hx ↦ by simp [hsupp_w t htIcc x hx]
  have h_le_int : ∫ x, thetaVelEnergyDerivDens T₁ θ u w t x ≤
      ∫ x, I₁ x + (1 / 2) * S₂ x + S₃ x := by
    have h12 : Integrable (fun x ↦ I₁ x - (1 / 2) * I₂ x) volume :=
      h_int1.sub (hi2.const_mul (1 / 2))
    refine (integral_mono hD_int (h12.sub hi3) fun x ↦
      thetaVel_pointwise_energy_le ht0T hθc huc hdamp_nn hθ_pde hu_pde hwc hwnn x).trans_eq ?_
    calc (∫ x, (I₁ x - (1 / 2) * I₂ x) - I₃ x)
        = ((∫ x, I₁ x) - (1 / 2) * ∫ x, I₂ x) - ∫ x, I₃ x := by
            rw [integral_sub h12 hi3, integral_sub h_int1 (hi2.const_mul (1 / 2)),
              integral_const_mul]
      _ = ((∫ x, I₁ x) + (1 / 2) * ∫ x, S₂ x) + ∫ x, S₃ x := by
            dsimp only [I₂, I₃, S₂, S₃]; linarith [hibp1, hibp2]
      _ = ∫ x, (I₁ x + (1 / 2) * S₂ x) + S₃ x := by
            have h1S2 : Integrable (fun x ↦ I₁ x + (1 / 2) * S₂ x) volume :=
              h_int1.add (hs2.const_mul (1 / 2))
            symm; rw [integral_add h1S2 hs3, integral_add h_int1 (hs2.const_mul (1 / 2)),
              integral_const_mul]
  have hG_le : ∀ x, I₁ x + (1 / 2) * S₂ x + S₃ x ≤
      (2 * M₀) * thetaVelEnergyDens θ u w t x := fun x ↦ by
    let divU : ℝ := ∑ i : Fin n, (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) (t, x)
      (0, single i 1)) i
    have hdiv_eq : divU = ∑ j : Fin n, fderiv ℝ (fun y ↦ u t y j) x (single j 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [(hasFDerivAt_eucl_coord (hu_fd.2 t htIco x) j).fderiv]; rfl
    have hS2 : S₂ x = (fderiv ℝ (w t) x (u t x) + w t x * divU) * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by
      have h1 : ∀ j, fderiv ℝ (fun y ↦ w t y * u t y j) x (single j 1) =
          u t x j * fderiv ℝ (w t) x (single j 1) +
            w t x * fderiv ℝ (fun y ↦ u t y j) x (single j 1) := fun j ↦ by
        rw [fderiv_mul_apply (hw_cd.differentiable one_ne_zero x)
          ((hui_cd j).differentiable one_ne_zero x)]; ring
      dsimp only [S₂]; rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ h1 j,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← hdiv_eq,
        ← sum_mul_fderiv_single_eq (fderiv ℝ (w t) x) (u t x)]; simp [smul_eq_mul]
    have hS3 : S₃ x =
        c t x * θ t x * fderiv ℝ (w t) x (u t x) + w t x * θ t x * fderiv ℝ (c t) x (u t x) := by
      have h1 : ∀ i, fderiv ℝ (fun y ↦ w t y * c t y) x (single i 1) * (θ t x * u t x i) =
          c t x * θ t x * (u t x i * fderiv ℝ (w t) x (single i 1)) +
            w t x * θ t x * (u t x i * fderiv ℝ (c t) x (single i 1)) := fun i ↦ by
        rw [fderiv_mul_apply (hw_cd.differentiable one_ne_zero x)
          (hc_cd.differentiable one_ne_zero x)]; ring
      dsimp only [S₃]; rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← sum_mul_fderiv_single_eq (fderiv ℝ (w t) x) (u t x),
        ← sum_mul_fderiv_single_eq (fderiv ℝ (c t) x) (u t x)]; simp [smul_eq_mul]
    dsimp only [I₁, thetaVelEnergyDens]; rw [hS2, hS3]
    have h2 : w t x * ((1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
        θ t x * fderiv ℝ (c t) x (u t x)) ≤
        (2 * M₀) * ((1 / 2) * (w t x * (θ t x ^ 2 + ‖u t x‖ ^ 2))) := by
      by_cases hx : x ∈ closedBall 0 R_sp
      · have hle : θ t x * fderiv ℝ (c t) x (u t x) ≤ |θ t x| * (‖fderiv ℝ (c t) x‖ * ‖u t x‖) :=
          ((le_abs_self _).trans (abs_mul _ _).le).trans
            (mul_le_mul_of_nonneg_left ((fderiv ℝ (c t) x).le_opNorm (u t x)) (abs_nonneg _))
        have hsq := two_mul_le_add_sq |θ t x| ‖u t x‖; rw [sq_abs] at hsq
        have hc_term : θ t x * fderiv ℝ (c t) x (u t x) ≤
            (1 / 2) * ‖fderiv ℝ (c t) x‖ * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by
          nlinarith [norm_nonneg (fderiv ℝ (c t) x)]
        have hdiv_term : (1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) ≤
            (1 / 2) * |divU| * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by gcongr; exact le_abs_self _
        have hM := hM₀ x hx; rw [← (hc_fd.2 t htIco x).fderiv] at hM
        have hsum_bd : (1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
            θ t x * fderiv ℝ (c t) x (u t x) ≤ M₀ * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by
          nlinarith [sq_nonneg (θ t x), sq_nonneg ‖u t x‖]
        exact (mul_le_mul_of_nonneg_left hsum_bd (hwnn x)).trans_eq (by ring)
      · simp [hsupp_w t htIcc x (outside_closedBall_lt hx)]
    linarith [hcone x]
  have hF_int : Integrable (fun x ↦ (2 * M₀) * thetaVelEnergyDens θ u w t x) volume :=
    (integrable_of_vanish_outside_closedBall R_sp
      (continuous_const.mul (hw_cd.continuous.mul hθu_cd.continuous))
      fun x hx ↦ by simp [hsupp_w t htIcc x hx]).const_mul (2 * M₀)
  exact h_le_int.trans ((integral_mono (Integrable.add (f := fun x ↦ I₁ x + (1 / 2) * S₂ x)
    (g := S₃) (Integrable.add (f := I₁) (g := fun x ↦ (1 / 2) * S₂ x) h_int1
    (hs2.const_mul (1 / 2))) hs3) hF_int hG_le).trans_eq (integral_const_mul _ _))

private lemma thetaVel_energy_deriv_on_Ioo {n : ℕ} {T₁ b R_sp : ℝ} (hb : b < T₁)
    {θ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hθc : ContDiffOn ℝ 1 (Function.uncurry θ) (Ico 0 T₁ ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T₁ ×ˢ univ))
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (hsupp_w : ∀ t ∈ Icc 0 b, ∀ x, R_sp < ‖x‖ → w t x = 0) :
    ContinuousOn (fun t ↦ ∫ x, thetaVelEnergyDens θ u w t x) (Icc 0 b) ∧
    (∀ t ∈ Ioo 0 b, Integrable (thetaVelEnergyDerivDens T₁ θ u w t) volume) ∧
    (∀ t ∈ Ioo 0 b, HasDerivAt (fun s ↦ ∫ x, thetaVelEnergyDens θ u w s x)
      (∫ x, thetaVelEnergyDerivDens T₁ θ u w t x) t) := by
  let E := EuclideanSpace ℝ (Fin n)
  let F := thetaVelEnergyDens θ u w; let F' := thetaVelEnergyDerivDens T₁ θ u w
  have hIcc : Icc 0 b ⊆ Ico 0 T₁ := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hb⟩
  have hIoo : Ioo 0 b ⊆ Ioo 0 T₁ := fun t ht ↦ ⟨ht.1, ht.2.trans hb⟩
  have hθ_fd := contDiffOn_Ico_hasFDerivAt hθc; have hu_fd := contDiffOn_Ico_hasFDerivAt huc
  have hθ' := hθc.continuousOn.mono (prod_mono hIcc Subset.rfl)
  have hu' := huc.continuousOn.mono (prod_mono hIcc Subset.rfl)
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 b ×ˢ univ) :=
    continuousOn_const.mul (hwc.continuous.continuousOn.mul
      ((hθ'.pow 2).add ((continuous_norm.comp_continuousOn hu').pow 2)))
  have hu_uniq := (uniqueDiffOn_Ico (0 : ℝ) T₁).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E))
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc 0 b ×ˢ univ) := by
    let P : Fin n → E →L[ℝ] ℝ := fun i ↦ PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
    exact (continuousOn_const.mul ((((hwc.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn).mul ((hθ'.pow 2).add ((continuous_norm.comp_continuousOn
      hu').pow 2)))).add (hwc.continuous.continuousOn.mul ((hθ'.mul
      (((hθc.continuousOn_fderivWithin hu_uniq le_rfl).mono
        (prod_mono hIcc Subset.rfl)).clm_apply continuousOn_const)).add
      (continuousOn_finsetSum Finset.univ fun i _ ↦ ((P i).continuous.comp_continuousOn hu').mul
        ((P i).continuous.comp_continuousOn (((huc.continuousOn_fderivWithin
          hu_uniq le_rfl).mono (prod_mono hIcc Subset.rfl)).clm_apply continuousOn_const)))))
  have hK : IsCompact (Icc (0 : ℝ) b ×ˢ closedBall (0 : E) R_sp) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R_sp)
  obtain ⟨B₀, hB₀⟩ :=
    hK.exists_bound_of_continuousOn (hF_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨B₁, hB₁⟩ :=
    hK.exists_bound_of_continuousOn (hF'_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  have hvan_F : ∀ t ∈ Icc 0 b, ∀ x, R_sp < ‖x‖ → F t x = 0 := fun t ht x hx ↦ by
    simp [F, thetaVelEnergyDens, hsupp_w t ht x hx]
  have hF_sl : ∀ t ∈ Icc 0 b, Continuous (F t) := fun t ht ↦ continuousOn_univ.mp <|
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩
  have hF'_sl : ∀ t ∈ Icc 0 b, Continuous (F' t) := fun t ht ↦ continuousOn_univ.mp <|
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩
  have hvan_F' : ∀ t ∈ Ioo 0 b, ∀ x, R_sp < ‖x‖ → F' t x = 0 := fun t ht x hx ↦ by
    have hev : (fun s ↦ w s x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hsupp_w s (Ioo_subset_Icc_self hs) x hx
    have hwt0 : fderiv ℝ (Function.uncurry w) (t, x) (1, 0) = 0 := by
      rw [← (hasDerivAt_uncurry_fst hwc t x).deriv, hev.deriv_eq, deriv_const]
    simp [F', thetaVelEnergyDerivDens, hsupp_w t (Ioo_subset_Icc_self ht) x hx, hwt0]
  refine ⟨?_, fun t ht ↦ integrable_of_vanish_outside_closedBall R_sp
      (hF'_sl t (Ioo_subset_Icc_self ht)) (hvan_F' t ht), fun t₀ ht₀ ↦ ?_⟩
  · exact continuousOn_of_dominated (fun t ht ↦ (hF_sl t ht).aestronglyMeasurable)
      (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B₀ 0))
      (fun t ht ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : E) R_sp
        · rw [indicator_of_mem hx]; exact (hB₀ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx,
            show thetaVelEnergyDens θ u w t x = 0 from hvan_F t ht x (outside_closedBall_lt hx),
            norm_zero])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall fun x ↦ hF_cont.comp (continuous_id.prodMk
        continuous_const).continuousOn fun t ht ↦ ⟨ht, mem_univ x⟩)
  · let r : ℝ := min t₀ (b - t₀) / 2
    have hr : 0 < r := half_pos (lt_min ht₀.1 (sub_pos.mpr ht₀.2))
    have hsub : ball t₀ r ⊆ Ioo 0 b := fun t ht ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [r] at ht
      exact ⟨by linarith [min_le_left t₀ (b - t₀)], by linarith [min_le_right t₀ (b - t₀)]⟩
    have hpt : ∀ x, ∀ t ∈ ball t₀ r, HasDerivAt (fun s ↦ F s x) (F' t x) t := fun x t ht ↦ by
      have hun : HasDerivAt (fun s ↦ ‖u s x‖ ^ 2) (∑ i : Fin n, 2 * u t x i *
          (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) (t, x) (1, 0)) i) t := by
        have hsum : (fun s ↦ ‖u s x‖ ^ 2) = ∑ i : Fin n, fun s ↦ (u s x i) ^ 2 :=
          funext fun s ↦ by simp [sum_sq_eucl, Finset.sum_apply]
        rw [hsum]; exact HasDerivAt.sum fun i _ ↦ by
          have hci : HasDerivAt (fun s ↦ u s x i)
              ((fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) (t, x) (1, 0)) i) t :=
            (PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t
              (hu_fd.1 t (hIoo (hsub ht)) x)
          exact (hci.pow 2).congr_deriv (by ring)
      refine (((hasDerivAt_uncurry_fst hwc t x).mul
        (((hθ_fd.1 t (hIoo (hsub ht)) x).pow 2).add hun)).const_mul (1 / 2)).congr_deriv ?_
      norm_num; dsimp only [F', thetaVelEnergyDerivDens]; simp only [mul_add, Finset.mul_sum]
      have hs : ∑ i : Fin n, 1 / 2 * (w t x * (2 * u t x i *
          (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) (t, x) (1, 0)) i)) =
          ∑ i : Fin n, w t x * (u t x i *
            (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) (t, x) (1, 0)) i) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hs]; ring
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := t₀) (s := ball t₀ r)
      (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B₁ 0)) (ball_mem_nhds t₀ hr)
      (eventually_of_mem (ball_mem_nhds t₀ hr) fun t ht ↦
        (hF_sl t (Ioo_subset_Icc_self (hsub ht))).aestronglyMeasurable)
      (integrable_of_vanish_outside_closedBall R_sp (hF_sl t₀ (Ioo_subset_Icc_self ht₀))
        (hvan_F t₀ (Ioo_subset_Icc_self ht₀)))
      (integrable_of_vanish_outside_closedBall R_sp (hF'_sl t₀ (Ioo_subset_Icc_self ht₀))
        (hvan_F' t₀ ht₀)).aestronglyMeasurable
      (Eventually.of_forall fun x t ht ↦ by
        by_cases hx : x ∈ closedBall (0 : E) R_sp
        · rw [indicator_of_mem hx]
          exact (hB₁ (t, x) ⟨Ioo_subset_Icc_self (hsub ht), hx⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hvan_F' t (hsub ht) x (outside_closedBall_lt hx), norm_zero])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall hpt)).2

private lemma thetaVel_coarse_finite_speed {n : ℕ} {T₁ R Λ : ℝ} (hΛ : 0 ≤ Λ)
    {θ c damp : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hθc : ContDiffOn ℝ 1 (Function.uncurry θ) (Ico 0 T₁ ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T₁ ×ˢ univ))
    (hcc : ContDiffOn ℝ 1 (Function.uncurry c) (Ico 0 T₁ ×ˢ univ))
    (hc_nn : ∀ t ∈ Ico 0 T₁, ∀ x, 0 ≤ c t x) (hdamp_nn : ∀ t ∈ Ico 0 T₁, ∀ x, 0 ≤ damp t x)
    (hbd : ∀ t ∈ Ico 0 T₁, ∀ x, ‖u t x‖ + c t x ≤ Λ)
    (hinit : ∀ x, R < ‖x‖ → θ 0 x = 0 ∧ u 0 x = 0)
    (hθ_pde : ∀ t ∈ Ioo 0 T₁, ∀ x, deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) +
      c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1) = 0)
    (hu_pde : ∀ t ∈ Ioo 0 T₁, ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) +
      c t x * fderiv ℝ (θ t) x (single i 1) + damp t x * u t x i = 0) :
    ∀ t ∈ Ico 0 T₁, ∀ x, R + Λ * t < ‖x‖ → θ t x = 0 ∧ u t x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  intro s hs y hy; rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [mul_zero, add_zero] at hy; exact hinit y hy
  let δ : ℝ := (‖y‖ - (R + Λ * s)) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let R_sp : ℝ := ‖y‖ + Λ * s + 2 * δ; let w := coneNegWeight Λ (Λ * s + 2 * δ) y δ
  have hwc : ContDiff ℝ 1 (Function.uncurry w) := by
    have hsq : ContDiff ℝ 1 (fun p : ℝ × E ↦ √(‖p.2 - y‖ ^ 2 + δ ^ 2)) :=
      (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).add contDiff_const).sqrt
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)).ne'
    exact (Real.smoothTransition.contDiff (n := 1)).comp
      (((contDiff_const.sub (contDiff_const.mul contDiff_fst)).sub hsq).div_const δ)
  have hsupp_w : ∀ τ ∈ Icc 0 s, ∀ z, R_sp < ‖z‖ → w τ z = 0 := fun τ hτ z hz ↦ by
    have h1 := norm_sub_norm_le z y
    have h2 : ‖z - y‖ ≤ √(‖z - y‖ ^ 2 + δ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (z - y))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
    have hΛτ : 0 ≤ Λ * τ := mul_nonneg hΛ hτ.1
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hKsub : Icc 0 s ×ˢ closedBall (0 : E) R_sp ⊆ Ico 0 T₁ ×ˢ univ :=
    prod_mono (fun t ht ↦ ⟨ht.1, ht.2.trans_lt hs.2⟩) (subset_univ _)
  have hu_uniq := (uniqueDiffOn_Ico (0 : ℝ) T₁).prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := E))
  have haux_cont : ContinuousOn (fun p : ℝ × E ↦ (1 / 2) * |∑ i : Fin n,
      (fderivWithin ℝ (Function.uncurry u) (Ico 0 T₁ ×ˢ univ) p (0, single i 1)) i| +
      (1 / 2) * ‖(fderivWithin ℝ (Function.uncurry c) (Ico 0 T₁ ×ˢ univ) p).comp
      (ContinuousLinearMap.inr ℝ ℝ E)‖) (Icc 0 s ×ˢ closedBall (0 : E) R_sp) := by
    let P : Fin n → E →L[ℝ] ℝ := fun i ↦ PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
    exact (continuousOn_const.mul (continuous_abs.comp_continuousOn
      (continuousOn_finsetSum Finset.univ fun i _ ↦ (P i).continuous.comp_continuousOn
        (((huc.continuousOn_fderivWithin hu_uniq le_rfl).mono
          hKsub).clm_apply continuousOn_const)))).add (continuousOn_const.mul
      (continuous_norm.comp_continuousOn (((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
        ((hcc.continuousOn_fderivWithin hu_uniq le_rfl).mono hKsub))))
  obtain ⟨M₀_raw, hM₀⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E)
    R_sp)).exists_bound_of_continuousOn haux_cont
  let M : ℝ := 2 * max M₀_raw 0
  obtain ⟨hEn_cont, hD_int, hEn_deriv⟩ := thetaVel_energy_deriv_on_Ioo hs.2 hθc huc hwc hsupp_w
  let En : ℝ → ℝ := fun t ↦ ∫ x : E, thetaVelEnergyDens θ u w t x
  let En' : ℝ → ℝ := fun t ↦ ∫ x : E, thetaVelEnergyDerivDens T₁ θ u w t x
  have hEn'_le : ∀ t ∈ Ioo 0 s, En' t ≤ M * En t := fun t ht ↦ by
    have htIco : t ∈ Ico 0 T₁ := ⟨ht.1.le, ht.2.trans hs.2⟩
    have ht0T : t ∈ Ioo 0 T₁ := ⟨ht.1, ht.2.trans hs.2⟩
    exact thetaVel_ibp_energy_bound ht hs.2 hθc huc hcc (hdamp_nn t htIco)
      (hθ_pde t ht0T) (hu_pde t ht0T) hwc (fun _ ↦ Real.smoothTransition.nonneg _) hsupp_w
      (hD_int t ht) (fun x ↦ coneNegWeight_hyperbolic_ineq hδ (hc_nn t htIco x)
        fun _ ↦ hbd t htIco x)
      fun x hx ↦ ((le_abs_self _).trans (hM₀ (t, x) ⟨Ioo_subset_Icc_self ht, hx⟩)).trans
        (le_max_left _ _)
  let gEn : ℝ → ℝ := fun t ↦ Real.exp (-M * t) * En t
  have hg_cont : ContinuousOn gEn (Icc 0 s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hEn_cont
  have hg_deriv : ∀ t ∈ Ioo 0 s, HasDerivAt gEn (Real.exp (-M * t) * (En' t - M * En t)) t :=
    fun t ht ↦ by
      have hexp : HasDerivAt (fun r ↦ Real.exp (-M * r)) (-M * Real.exp (-M * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-M)).exp
      exact (hexp.mul (hEn_deriv t ht)).congr_deriv (by ring)
  have hanti : AntitoneOn gEn (Icc 0 s) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 s) hg_cont
      (fun t ht ↦ by
        rw [interior_Icc] at ht; exact (hg_deriv t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hg_deriv t ht).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hEn'_le t ht)))
  have hinit0 : ∀ z, w 0 z * (θ 0 z ^ 2 + ‖u 0 z‖ ^ 2) = 0 := fun z ↦ by
    by_cases hle : (Λ * s + 2 * δ - Λ * 0 - √(‖z - y‖ ^ 2 + δ ^ 2)) / δ ≤ 0
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos hle) _
    · have h1 := (div_pos_iff_of_pos_right hδ).mp (lt_of_not_ge hle)
      have h2 : ‖z - y‖ ≤ √(‖z - y‖ ^ 2 + δ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (z - y))]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))
      have htri := norm_sub_norm_le y z; rw [norm_sub_rev] at htri; dsimp only [δ] at h1
      obtain ⟨hθ0, hu0⟩ := hinit z (by linarith : R < ‖z‖); simp [hθ0, hu0]
  have hEn_le : En s ≤ 0 := by
    have hstep := hanti (left_mem_Icc.mpr hs_pos.le) (right_mem_Icc.mpr hs_pos.le) hs_pos.le
    dsimp only [gEn] at hstep
    rw [show En 0 = 0 by simp [En, thetaVelEnergyDens, hinit0], mul_zero] at hstep
    exact nonpos_of_mul_nonpos_right hstep (Real.exp_pos _)
  have hFs_nn : ∀ z : E, 0 ≤ thetaVelEnergyDens θ u w s z := fun z ↦
    mul_nonneg (by norm_num) (mul_nonneg (Real.smoothTransition.nonneg _) (by positivity))
  have hFs_cont : Continuous (thetaVelEnergyDens θ u w s) :=
    continuous_const.mul ((hwc.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (((contDiffOn_Ico_slice_space hθc hs).continuous.pow 2).add
        ((continuous_norm.comp (contDiffOn_Ico_slice_space huc hs).continuous).pow 2)))
  have hvan_Fs : ∀ z, R_sp < ‖z‖ → thetaVelEnergyDens θ u w s z = 0 := fun z hz ↦ by
    simp [thetaVelEnergyDens, hsupp_w s (right_mem_Icc.mpr hs_pos.le) z hz]
  have hall0 : thetaVelEnergyDens θ u w s y = 0 := congrFun
    ((hFs_cont.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hFs_nn
        (integrable_of_vanish_outside_closedBall R_sp hFs_cont hvan_Fs)).mp
        (le_antisymm hEn_le (integral_nonneg hFs_nn)))) y
  have hws : w s y = 1 := by
    have harg : (Λ * s + 2 * δ - Λ * s - √(‖y - y‖ ^ 2 + δ ^ 2)) / δ = 1 := by
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
      field_simp [hδ.ne']; ring
    dsimp only [w, coneNegWeight]; exact Real.smoothTransition.one_of_one_le harg.ge
  have hsum0 : θ s y ^ 2 + ‖u s y‖ ^ 2 = 0 := by simpa [thetaVelEnergyDens, hws] using hall0
  exact ⟨by nlinarith [sq_nonneg (θ s y), sq_nonneg ‖u s y‖],
    norm_eq_zero.mp (by nlinarith [sq_nonneg (θ s y), sq_nonneg ‖u s y‖])⟩

end RealFiniteSpeed

/-! ### 4. Local Existence of Classical $C^1$ Solutions -/

section LocalExistence

private lemma exists_euler_init_bessel {n : ℕ} {γ ε R : ℝ} (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hpos₀ : ∀ x, 0 < 1 + ε * ρ₀ x) :
    let s : ℝ := (n : ℝ) / 2 + 2
    have hs0 : (n : ℝ) / 2 < s := by dsimp [s]; linarith
    let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) :=
      ⟨R + 2, R + 3, by linarith, by linarith⟩
    ∃ (U₀ : Fin (n + 2) → H^{s}(CoordinateSpace n, ℂ)) (B₀ : ℝ),
      0 ≤ B₀ ∧
      (∀ x, TauCeti.sobolevVectorRep hs0 U₀ x ∈ closedBall (0 : Fin (n + 2) → ℂ) B₀) ∧
      (∀ x, TauCeti.sobolevVectorRep hs0 U₀ x (idxTheta n) =
          ((eulerThetaVar γ (1 + ε * ρ₀ x) : ℝ) : ℂ)) ∧
      (∀ x i, TauCeti.sobolevVectorRep hs0 U₀ x (idxVel i) = ((ε * u₀ x i : ℝ) : ℂ)) ∧
      (∀ x, TauCeti.sobolevVectorRep hs0 U₀ x (idxTau n) = ((χ x : ℝ) : ℂ)) := by
  intro s hs0 χ
  have hs' : Module.finrank ℝ (CoordinateSpace n) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; dsimp [s]; linarith
  let uVelVal : Fin (n + 2) → CoordinateSpace n → ℝ := fun α x ↦
    ∑ i : Fin n, if α = idxVel i then ε * u₀ x i else 0
  let g₀ : Fin (n + 2) → CoordinateSpace n → ℂ := fun α x ↦
    if α = idxTheta n then ((eulerThetaVar γ (1 + ε * ρ₀ x) : ℝ) : ℂ)
    else if α = idxTau n then ((χ x : ℝ) : ℂ) else ((uVelVal α x : ℝ) : ℂ)
  have hθ_cd : ContDiff ℝ ∞ (fun x ↦ eulerThetaVar γ (1 + ε * ρ₀ x)) := by
    have heq : (fun x ↦ eulerThetaVar γ (1 + ε * ρ₀ x)) =
        fun x ↦ (2 / (γ - 1)) * ((1 + ε * ρ₀ x) ^ ((γ - 1) / 2) - 1) := by
      ext x; rw [eulerThetaVar_def, eulerSoundSpeed_def]
    rw [heq]; exact (((contDiff_const.add (contDiff_const.mul hρ₀)).rpow_const_of_ne
      fun x ↦ (hpos₀ x).ne').sub contDiff_const).const_smul (2 / (γ - 1))
  have huVel_cd : ∀ α, ContDiff ℝ ∞ (uVelVal α) := fun α ↦ ContDiff.sum fun i _ ↦ by
    by_cases h : α = idxVel i
    · simpa [h] using contDiff_const.mul
        ((PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i).contDiff.comp hu₀)
    · simpa [h] using contDiff_const
  have hg₀_cd : ∀ α, ContDiff ℝ ∞ (g₀ α) := fun α ↦ by
    dsimp only [g₀]; split_ifs
    · exact Complex.ofRealCLM.contDiff.comp hθ_cd
    · exact Complex.ofRealCLM.contDiff.comp χ.contDiff
    · exact Complex.ofRealCLM.contDiff.comp (huVel_cd α)
  have hg₀_cs : ∀ α, HasCompactSupport (g₀ α) := fun α ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (R + 3)) fun x hx ↦ by
      rw [Function.mem_support] at hx; by_contra hnot
      have hgt : R + 3 < ‖x‖ := outside_closedBall_lt hnot
      obtain ⟨hρ0, hu0⟩ := hsupp x (by linarith)
      have hχ0 : χ x = 0 := χ.zero_of_le_dist (by simpa [dist_zero_right] using hgt.le)
      have huVel0 : uVelVal α x = 0 := Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp [hu0]
      apply hx; dsimp only [g₀]; split_ifs <;> simp [hρ0, hχ0, huVel0]
  let U₀ : Fin (n + 2) → H^{s}(CoordinateSpace n, ℂ) :=
    fun α ↦ SchwartzMap.toBesselPotentialSpaceCLM s 2 ((hg₀_cs α).toSchwartzMap (hg₀_cd α))
  let B₀ : ℝ := ∑ α : Fin (n + 2), ‖toZeroAtInftyCLM hs' (U₀ α)‖
  have hrep : ∀ x α, TauCeti.sobolevVectorRep hs0 U₀ x α = g₀ α x := fun x α ↦ by
    rw [TauCeti.sobolevVectorRep_apply,
      BesselPotentialSpace.toZeroAtInftyCLM_toBesselPotentialSpaceCLM]; rfl
  refine ⟨U₀, B₀, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_, fun x ↦ ?_,
    fun x i ↦ ?_, fun x ↦ ?_⟩
  · rw [mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    intro α; rw [TauCeti.sobolevVectorRep_apply]
    exact (((toZeroAtInftyCLM hs' (U₀ α)).toBCF.norm_coe_le_norm x).trans_eq
      (toZeroAtInftyCLM hs' (U₀ α)).norm_toBCF_eq_norm).trans (Finset.single_le_sum
      (fun β _ ↦ norm_nonneg (toZeroAtInftyCLM hs' (U₀ β))) (Finset.mem_univ α))
  · rw [hrep]; simp only [g₀, ↓reduceIte]
  · have hsum : uVelVal (idxVel i) x = ε * u₀ x i := by
      dsimp only [uVelVal]; rw [Finset.sum_eq_single i
        (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ (hj (idxVel_injective n h).symm).elim)
        (by simp), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    rw [hrep]; simp only [g₀, (idxTheta_ne_idxVel i).symm, idxVel_ne_idxTau i, ↓reduceIte, hsum]
  · rw [hrep]; simp only [g₀, (idxTheta_ne_idxTau n).symm, ↓reduceIte]

private lemma extract_real_fields_pde {n : ℕ} {γ μ lam T₂ : ℝ} {Tstar : WithTop ℝ}
    (hT₂_lt : (T₂ : WithTop ℝ) < Tstar) {s : ℝ} (hs : (n : ℝ) / 2 + 1 < s)
    {U₀ : Fin (n + 2) → H^{s}(CoordinateSpace n, ℂ)}
    {U : ℝ → Fin (n + 2) → H^{s}(CoordinateSpace n, ℂ)}
    (hSol : TauCeti.IsQuasilinearSymmetricHyperbolicSolution Tstar s univ (fun _ ↦ 1)
      (euler𝒜 n γ) (eulerℱ n μ lam) U₀ U) :
    let hs0 : (n : ℝ) / 2 < s := by linarith
    let W := fun t x ↦ TauCeti.sobolevVectorRep hs0 (U t) x
    let θ := fun t x ↦ (W t x (idxTheta n)).re
    let u := fun t x ↦ projVelCLM n (W t x)
    let τ := fun t x ↦ (W t x (idxTau n)).re
    ContDiffOn ℝ 1 (Function.uncurry θ) (Ico 0 T₂ ×ˢ univ) ∧
    ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T₂ ×ˢ univ) ∧
    (∀ t ∈ Ioo 0 T₂, ∀ x, deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) +
      (1 + ((γ - 1) / 2) * θ t x) * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1) = 0) ∧
    (∀ t ∈ Ioo 0 T₂, ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) +
      (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (single i 1) +
      dampFn μ lam (τ t x) * u t x i = 0) ∧
    (∀ t ∈ Ico 0 T₂, ∀ x, τ t x = Real.exp t * τ 0 x) := by
  intro hs0 W θ u τ
  rw [TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff] at hSol
  obtain ⟨_, dtU, _, _, _, _, _, hW_cd, hW_pt, hW_pde⟩ := hSol
  have hIco_sub : Ico 0 T₂ ⊆ TauCeti.quasilinearTimeDom Tstar := fun t ht ↦ by
    rw [TauCeti.mem_quasilinearTimeDom_iff]
    exact ⟨ht.1, lt_trans (WithTop.coe_lt_coe.mpr ht.2) hT₂_lt⟩
  have hW_cd2 := hW_cd.mono (prod_mono hIco_sub Subset.rfl)
  have hre_deriv : ∀ {t : ℝ} (ht : t ∈ Ioo 0 T₂) (x : CoordinateSpace n) (α : Fin (n + 2)),
      deriv (fun s ↦ (W s x α).re) t = (TauCeti.sobolevVectorRep (by linarith) (dtU t) x α).re :=
    fun {t} ht x α ↦ by
      have hnhds : TauCeti.quasilinearTimeDom Tstar ∈ 𝓝 t :=
        mem_nhds_iff.mpr ⟨Ioo 0 T₂, fun s hs ↦ hIco_sub (Ioo_subset_Ico_self hs), isOpen_Ioo, ht⟩
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (((hW_pt t (hIco_sub (Ioo_subset_Ico_self ht)) x).2.2 α).hasDerivAt hnhds)).deriv
  have hre_fderiv : ∀ {t : ℝ} (ht : t ∈ Ico 0 T₂) (x v : CoordinateSpace n) (α : Fin (n + 2)),
      (fderiv ℝ (fun y ↦ W t y α) x v).re = fderiv ℝ (fun y ↦ (W t y α).re) x v :=
    fun {t} ht x v α ↦ congrArg (fun L : CoordinateSpace n →L[ℝ] ℝ ↦ L v)
      (Complex.reCLM.hasFDerivAt.comp x ((coordCLM α).differentiableAt.comp x
        (hW_pt t (hIco_sub ht) x).2.1).hasFDerivAt).fderiv.symm
  refine ⟨(reCoordCLM (idxTheta n)).contDiff.of_le le_top |>.comp_contDiffOn hW_cd2,
    (projVelCLM n).contDiff.of_le le_top |>.comp_contDiffOn hW_cd2,
    fun t ht x ↦ ?_, fun t ht x i ↦ ?_, fun t ht x ↦ ?_⟩
  · have hp := congrArg Complex.re (hW_pde t (hIco_sub (Ioo_subset_Ico_self ht)) x (idxTheta n))
    simp only [Complex.add_re, Complex.re_sum, eulerℱ, ↓reduceIte, Complex.zero_re] at hp
    have htime : (∑ β : Fin (n + 2), ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (idxTheta n) β *
        TauCeti.sobolevVectorRep (by linarith) (dtU t) x β).re) = deriv (fun s ↦ θ s x) t := by
      rw [Finset.sum_eq_single (idxTheta n) (fun _ _ h ↦ by simp [Matrix.one_apply_ne' h])
        (by simp)]
      simp only [Matrix.one_apply_eq, one_mul]; exact (hre_deriv ht x (idxTheta n)).symm
    have hsp : ∀ j : Fin n, (∑ β : Fin (n + 2), (euler𝒜 n γ j (W t x) (idxTheta n) β *
          fderiv ℝ (fun y ↦ W t y β) x (single j 1)).re) =
        u t x j * fderiv ℝ (θ t) x (single j 1) +
          (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (fun y ↦ u t y j) x (single j 1) := fun j ↦ by
      simp only [euler𝒜, Matrix.of_apply, Complex.re_ofReal_mul,
        hre_fderiv (Ioo_subset_Ico_self ht) x (single j 1)]
      rw [sum_fin_n_add_two]
      have hsum_vel : (∑ i : Fin n, euler𝒜Real n γ j (W t x) (idxTheta n) (idxVel i) *
          fderiv ℝ (fun y ↦ (W t y (idxVel i)).re) x (single j 1)) =
          (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (fun y ↦ u t y j) x (single j 1) := by
        rw [Finset.sum_eq_single j (fun i _ hi ↦ by
          simp [euler𝒜Real, (idxTheta_ne_idxVel i).symm, (idxVel_injective n).ne hi]) (by simp)]
        simp [euler𝒜Real, u, projVelCLM_apply]; rfl
      rw [hsum_vel]
      simp [euler𝒜Real, (idxTheta_ne_idxTau n).symm, (idxVel_ne_idxTau j).symm, θ, u,
        projVelCLM_apply]
    have hθ_u : ∑ j : Fin n, u t x j * fderiv ℝ (θ t) x (single j 1) =
        fderiv ℝ (θ t) x (u t x) := by
      simpa [smul_eq_mul] using sum_mul_fderiv_single_eq (fderiv ℝ (θ t) x) (u t x)
    rw [htime, Finset.sum_congr rfl fun j _ ↦ hsp j, Finset.sum_add_distrib, hθ_u,
      ← Finset.mul_sum] at hp; linarith
  · have hp := congrArg Complex.re (hW_pde t (hIco_sub (Ioo_subset_Ico_self ht)) x (idxVel i))
    simp only [Complex.add_re, Complex.re_sum, eulerℱ, (idxTheta_ne_idxVel i).symm, ↓reduceIte,
      idxVel_ne_idxTau i] at hp
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul] at hp
    have htime : (∑ β : Fin (n + 2), ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (idxVel i) β *
        TauCeti.sobolevVectorRep (by linarith) (dtU t) x β).re) = deriv (fun s ↦ u s x i) t := by
      rw [Finset.sum_eq_single (idxVel i) (fun _ _ h ↦ by simp [Matrix.one_apply_ne' h]) (by simp)]
      simp only [Matrix.one_apply_eq, one_mul]; exact (hre_deriv ht x (idxVel i)).symm
    have hsp : ∀ j : Fin n, (∑ β : Fin (n + 2), (euler𝒜 n γ j (W t x) (idxVel i) β *
          fderiv ℝ (fun y ↦ W t y β) x (single j 1)).re) =
        (if i = j then (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (single j 1) else 0) +
          u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1) := fun j ↦ by
      simp only [euler𝒜, Matrix.of_apply, Complex.re_ofReal_mul,
        hre_fderiv (Ioo_subset_Ico_self ht) x (single j 1)]
      rw [sum_fin_n_add_two]
      have hsum_vel : (∑ k : Fin n, euler𝒜Real n γ j (W t x) (idxVel i) (idxVel k) *
          fderiv ℝ (fun y ↦ (W t y (idxVel k)).re) x (single j 1)) =
          u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1) := by
        rw [Finset.sum_eq_single i (fun k _ hk ↦ by
          have hne : idxVel i ≠ idxVel k := fun h ↦ hk (idxVel_injective n h).symm
          simp [euler𝒜Real, (idxTheta_ne_idxVel i).symm, (idxTheta_ne_idxVel k).symm, hne])
          (by simp)]
        simp [euler𝒜Real, (idxTheta_ne_idxVel i).symm, idxVel_ne_idxTau i, u, projVelCLM_apply]
      rw [hsum_vel]
      by_cases hij : i = j
      · subst hij
        simp [euler𝒜Real, (idxTheta_ne_idxVel i).symm, idxVel_ne_idxTau i,
          (idxTheta_ne_idxTau n).symm, θ]
      · have hne : idxVel i ≠ idxVel j := fun h ↦ hij (idxVel_injective n h)
        simp [euler𝒜Real, (idxTheta_ne_idxVel i).symm, hne, idxVel_ne_idxTau i,
          (idxTheta_ne_idxTau n).symm, hij]
    have hθ_sum : (∑ j : Fin n, if i = j then (1 + ((γ - 1) / 2) * θ t x) *
        fderiv ℝ (θ t) x (single j 1) else 0) =
        (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (single i 1) := by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]; simp
    rw [htime, Finset.sum_congr rfl fun j _ ↦ hsp j, Finset.sum_add_distrib, hθ_sum] at hp
    have hrhs : -dampFn μ lam (TauCeti.sobolevVectorRep hs0 (U t) x (idxTau n)).re *
        (TauCeti.sobolevVectorRep hs0 (U t) x (idxVel i)).re = -(dampFn μ lam (τ t x) * u t x i) :=
      by dsimp only [τ, u, W]; rw [projVelCLM_apply]; ring
    linarith [hp, hrhs]
  · rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    have hode : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r ↦ Real.exp (-r) * τ r x) 0 (Icc 0 t) s := by
      intro r hr; have hrIco : r ∈ Ico 0 T₂ := ⟨hr.1, hr.2.trans_lt ht.2⟩
      have hτ_d : HasDerivWithinAt (fun q ↦ τ q x)
          (TauCeti.sobolevVectorRep (by linarith) (dtU r) x (idxTau n)).re (Icc 0 t) r :=
        (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt r
          ((hW_pt r (hIco_sub hrIco) x).2.2 (idxTau n))).mono fun q hq ↦
            hIco_sub ⟨hq.1, hq.2.trans_lt ht.2⟩
      have hp := congrArg Complex.re (hW_pde r (hIco_sub hrIco) x (idxTau n))
      simp only [Complex.add_re, Complex.re_sum, eulerℱ, (idxTheta_ne_idxTau n).symm,
        ↓reduceIte] at hp
      have h1 : (∑ β : Fin (n + 2), ((1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (idxTau n) β *
          TauCeti.sobolevVectorRep (by linarith) (dtU r) x β).re) =
          (TauCeti.sobolevVectorRep (by linarith) (dtU r) x (idxTau n)).re := by
        rw [Finset.sum_eq_single (idxTau n) (fun _ _ h ↦ by simp [Matrix.one_apply_ne' h])
          (by simp)]; simp
      have h2 : ∀ j : Fin n, (∑ β : Fin (n + 2), (euler𝒜 n γ j (W r x) (idxTau n) β *
          fderiv ℝ (fun y ↦ W r y β) x (single j 1)).re) = 0 := fun j ↦
        Finset.sum_eq_zero fun β _ ↦ by
          simp [euler𝒜, euler𝒜Real, (idxTheta_ne_idxTau n).symm, (idxVel_ne_idxTau j).symm]
      rw [h1, Finset.sum_eq_zero fun j _ ↦ h2 j, add_zero] at hp
      refine (((hasDerivAt_neg r).exp.hasDerivWithinAt).mul (hp ▸ hτ_d)).congr_deriv ?_
      dsimp only [τ, W]; ring
    have hconst := (convex_Icc 0 t).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hode r hr).differentiableWithinAt)
      (fun r hr ↦ by rw [(hode r hr).hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc ht_pos r hr)]; simp)
      (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    have hmul : Real.exp (-t) * τ t x = τ 0 x := by simpa using hconst.symm
    calc τ t x = Real.exp t * (Real.exp (-t) * τ t x) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp t * τ 0 x := by rw [hmul]

private lemma short_time_pos_and_speed {n : ℕ} {γ ε R T₂ : ℝ} (hγ : 1 < γ) (hR : 0 < R)
    (hT₂_pos : 0 < T₂) {s : ℝ} (hs0 : (n : ℝ) / 2 < s)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ₀ : ContDiff ℝ ∞ ρ₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0) (hpos₀ : ∀ x, 0 < 1 + ε * ρ₀ x)
    {U : ℝ → Fin (n + 2) → H^{s}(CoordinateSpace n, ℂ)}
    (hU_cont : ContinuousOn U (Ico 0 T₂))
    (hθ₀ : ∀ x, (TauCeti.sobolevVectorRep hs0 (U 0) x (idxTheta n)).re =
      eulerThetaVar γ (1 + ε * ρ₀ x)) :
    let W := fun t x ↦ TauCeti.sobolevVectorRep hs0 (U t) x
    let θ := fun t x ↦ (W t x (idxTheta n)).re
    let u := fun t x ↦ projVelCLM n (W t x)
    ∃ T₁ ∈ Ioo 0 (min T₂ 1), ∃ Λ ≥ 1, ∃ Mρ > 0,
      (∀ t ∈ Ico 0 T₁, ∀ x, 0 < 1 + ((γ - 1) / 2) * θ t x) ∧
      (∀ t ∈ Ico 0 T₁, ∀ x, ‖u t x‖ + (1 + ((γ - 1) / 2) * θ t x) ≤ Λ) ∧
      (∀ t ∈ Ico 0 T₁, ∀ x, ‖u t x‖ ≤ Mρ ∧ 1 + ((γ - 1) / 2) * θ t x ≤ Mρ) ∧
      R + Λ * T₁ < R + 2 := by
  intro W θ u
  have hs' : Module.finrank ℝ (CoordinateSpace n) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hc0_cont : Continuous fun x ↦ eulerSoundSpeed γ (1 + ε * ρ₀ x) := by
    rw [show (fun x ↦ eulerSoundSpeed γ (1 + ε * ρ₀ x)) =
      fun x ↦ (1 + ε * ρ₀ x) ^ ((γ - 1) / 2) from funext fun x ↦ eulerSoundSpeed_def _ _]
    exact (continuous_const.add (continuous_const.mul hρ₀.continuous)).rpow_const
      fun x ↦ Or.inl (hpos₀ x).ne'
  obtain ⟨xm, _, hxm⟩ := (isCompact_closedBall (0 : CoordinateSpace n) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR.le⟩ hc0_cont.continuousOn
  let c_min : ℝ := min 1 (eulerSoundSpeed γ (1 + ε * ρ₀ xm))
  have hcmin_pos : 0 < c_min := lt_min zero_lt_one (eulerSoundSpeed_pos (hpos₀ xm))
  have hcmin_le : ∀ x, c_min ≤ 1 + ((γ - 1) / 2) * θ 0 x := fun x ↦ by
    dsimp only [θ, W]; rw [hθ₀ x, one_add_mul_eulerThetaVar hγ.ne']
    by_cases hx : x ∈ closedBall (0 : CoordinateSpace n) R
    · exact (min_le_right _ _).trans (hxm hx)
    · simp [c_min, hsupp x (outside_closedBall_lt hx)]
  let C_sob : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace n) (F := ℂ) hs'‖
  have hCsob_nn : 0 ≤ C_sob := norm_nonneg _
  let η : ℝ := (c_min / 2) / (((γ - 1) / 2) * (C_sob + 1))
  have hη : 0 < η := div_pos (half_pos hcmin_pos) (mul_pos (by linarith) (by linarith))
  obtain ⟨δ_raw, hδ_raw, hδ_cont⟩ := Metric.continuousWithinAt_iff.mp
    (hU_cont 0 (left_mem_Ico.mpr hT₂_pos)) η hη
  let δ₀ : ℝ := min (T₂ / 2) (min (δ_raw / 2) (1 / 2))
  have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hT₂_pos) (lt_min (half_pos hδ_raw) (by norm_num))
  have hδ₀_lt_T₂ : δ₀ < T₂ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT₂_pos)
  have hδ₀_lt_1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _)
    (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hpt_le : ∀ (v : H^{s}(CoordinateSpace n, ℂ)) x, ‖toZeroAtInftyCLM hs' v x‖ ≤ C_sob * ‖v‖ :=
    fun v x ↦ (((toZeroAtInftyCLM hs' v).toBCF.norm_coe_le_norm x).trans_eq
      (toZeroAtInftyCLM hs' v).norm_toBCF_eq_norm).trans ((toZeroAtInftyCLM hs').le_opNorm v)
  have hc_pos_δ : ∀ t ∈ Icc 0 δ₀, ∀ x, 0 < 1 + ((γ - 1) / 2) * θ t x := fun t ht x ↦ by
    have hdist : dist t 0 < δ_raw := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact ht.2.trans_lt ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
        (half_lt_self hδ_raw)))
    have hU_lt : ‖U t - U 0‖ < η :=
      by simpa [dist_eq_norm] using hδ_cont ⟨ht.1, ht.2.trans_lt hδ₀_lt_T₂⟩ hdist
    have hsub : ‖W t x (idxTheta n) - W 0 x (idxTheta n)‖ ≤ C_sob * ‖U t (idxTheta n) -
        U 0 (idxTheta n)‖ := by
      simpa [W, TauCeti.sobolevVectorRep_apply, map_sub] using
        hpt_le (U t (idxTheta n) - U 0 (idxTheta n)) x
    have hdiff : |θ t x - θ 0 x| ≤ C_sob * η :=
      (Complex.abs_re_le_norm _).trans (hsub.trans (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (U t - U 0) (idxTheta n)).trans hU_lt.le) hCsob_nn))
    have h2 : ((γ - 1) / 2) * ((C_sob + 1) * η) = c_min / 2 := by
      dsimp only [η]; field_simp [(by linarith : γ - 1 ≠ 0), (by linarith : C_sob + 1 ≠ 0)]
    have hmul_lt : ((γ - 1) / 2) * |θ t x - θ 0 x| < c_min / 2 :=
      (mul_le_mul_of_nonneg_left hdiff (by linarith)).trans_lt
        ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (by linarith) hη) (by linarith)).trans_eq
          h2)
    have hdrop : ((γ - 1) / 2) * (θ 0 x - θ t x) < c_min / 2 :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_sub_comm _ _))
        (by linarith)).trans_lt hmul_lt
    linarith [hcmin_le x, hcmin_pos]
  obtain ⟨B_U, hBU⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := δ₀)).exists_bound_of_continuousOn
    (hU_cont.mono (Icc_subset_Ico_right hδ₀_lt_T₂))
  let M_unif : ℝ := C_sob * max B_U 0
  have hW_bd : ∀ t ∈ Icc 0 δ₀, ∀ x α, ‖W t x α‖ ≤ M_unif := fun t ht x α ↦ by
    dsimp only [W, M_unif]; rw [TauCeti.sobolevVectorRep_apply]
    exact (hpt_le (U t α) x).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (U t) α).trans ((hBU t ht).trans (le_max_left B_U 0))) hCsob_nn)
  let Mρ : ℝ := max (((n : ℝ) + 1) * M_unif) (max (1 + ((γ - 1) / 2) * M_unif) 1)
  have hMρ_pos : 0 < Mρ := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hbox_δ : ∀ t ∈ Icc 0 δ₀, ∀ x, ‖u t x‖ ≤ Mρ ∧ 1 + ((γ - 1) / 2) * θ t x ≤ Mρ := by
    intro t ht x; refine ⟨?_, ?_⟩
    · have hMunif_nn : 0 ≤ M_unif := mul_nonneg hCsob_nn (le_max_right _ _)
      have hsq : ‖u t x‖ ^ 2 ≤ (((n : ℝ) + 1) * M_unif) ^ 2 := by
        rw [← sum_sq_eucl]
        have hn_le : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        calc ∑ i : Fin n, (u t x i) ^ 2 ≤ ∑ _i : Fin n, M_unif ^ 2 := Finset.sum_le_sum
              fun i _ ↦ by
                have hle : |u t x i| ≤ M_unif := by
                  rw [show u t x i = (W t x (idxVel i)).re from projVelCLM_apply _ _]
                  exact (Complex.abs_re_le_norm _).trans (hW_bd t ht x (idxVel i))
                exact (sq_abs (u t x i)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hle 2)
          _ = (n : ℝ) * M_unif ^ 2 := by simp
          _ ≤ ((n : ℝ) + 1) ^ 2 * M_unif ^ 2 := mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)
          _ = (((n : ℝ) + 1) * M_unif) ^ 2 := (mul_pow _ _ 2).symm
      exact (abs_le_of_sq_le_sq' hsq (by positivity)).2.trans (le_max_left _ _)
    · have hθ_le := (le_abs_self _).trans
        ((Complex.abs_re_le_norm _).trans (hW_bd t ht x (idxTheta n)))
      exact (add_le_add_right (mul_le_mul_of_nonneg_left hθ_le (by linarith)) 1).trans
        ((le_max_left _ _).trans (le_max_right _ _))
  let Λ : ℝ := max (2 * Mρ) 1; have hΛ_ge : 1 ≤ Λ := le_max_right _ _
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ_ge
  let T₁ : ℝ := min δ₀ (1 / Λ)
  have hsub : ∀ t ∈ Ico 0 T₁, t ∈ Icc 0 δ₀ := fun t ht ↦ ⟨ht.1, ht.2.le.trans (min_le_left _ _)⟩
  refine ⟨T₁, ⟨lt_min hδ₀_pos (div_pos one_pos hΛ_pos),
    lt_min ((min_le_left _ _).trans_lt hδ₀_lt_T₂) ((min_le_left _ _).trans_lt hδ₀_lt_1)⟩,
    Λ, hΛ_ge, Mρ, hMρ_pos, fun t ht x ↦ hc_pos_δ t (hsub t ht) x,
    fun t ht x ↦ (add_le_add (hbox_δ t (hsub t ht) x).1 (hbox_δ t (hsub t ht) x).2).trans
      (by linarith [le_max_left (2 * Mρ) 1]),
    fun t ht x ↦ hbox_δ t (hsub t ht) x, ?_⟩
  calc R + Λ * T₁ ≤ R + Λ * (1 / Λ) := by gcongr; exact min_le_right _ _
    _ = R + 1 := by rw [mul_one_div_cancel hΛ_pos.ne']
    _ < R + 2 := by linarith

/-- **Local $C^1$ existence for the damped compressible Euler equations** (Section 3): for
$\gamma > 1$, $\mu \ge 0$, $R > 0$, $\lambda, \varepsilon \in
\mathbb{R}$, and compactly supported smooth perturbations $\rho_0, u_0 \in C_c^\infty(\mathbb{R}^n)$
supported in $\{\|x\| \le R\}$ with strictly positive initial density $1 + \varepsilon \rho_0(x) >
0$ everywhere, there exist $T > 0$ and a classical $C^1([0, T) \times \mathbb{R}^n)$
positive-density solution $(\rho, u)$ satisfying `IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀
u₀ ρ u`. -/
theorem dampedEuler_local_existence {n : ℕ} {γ μ lam ε R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R)
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hpos₀ : ∀ x, 0 < 1 + ε * ρ₀ x) :
    ∃ T > 0, ∃ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u := by
  let s : ℝ := (n : ℝ) / 2 + 2
  have hs : (n : ℝ) / 2 + 1 < s := by dsimp [s]; linarith
  have hs0 : (n : ℝ) / 2 < s := by linarith
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨R + 2, R + 3, by linarith, by linarith⟩
  obtain ⟨U₀, B₀, _, hU₀_mem, hU₀_θ, hU₀_u, hU₀_τ⟩ :=
    exists_euler_init_bessel (γ := γ) (ε := ε) hR hρ₀ hu₀ hsupp hpos₀
  obtain ⟨Tstar, U, hTstar_pos, hSol, _, _⟩ := TauCeti.katoMajda_quasilinear_symmetricHyperbolic
    (isSmoothQuasilinearSymmetricHyperbolic_euler n γ μ lam) hs U₀ (isCompact_closedBall 0 B₀)
    (subset_univ _) hU₀_mem
  obtain ⟨T₂, hT₂_pos, hT₂_lt⟩ : ∃ T₂ : ℝ, 0 < T₂ ∧ (T₂ : WithTop ℝ) < Tstar := by
    cases Tstar with
    | top => exact ⟨1, one_pos, WithTop.coe_lt_top 1⟩
    | coe T₀ =>
      have hT₀ : 0 < T₀ := WithTop.coe_lt_coe.mp hTstar_pos
      exact ⟨T₀ / 2, half_pos hT₀, WithTop.coe_lt_coe.mpr (half_lt_self hT₀)⟩
  have hSol' := hSol; rw [TauCeti.isQuasilinearSymmetricHyperbolicSolution_iff] at hSol'
  obtain ⟨_, _, _, hU_cont, _, _, hU0, _, _, _⟩ := hSol'
  have hIco_sub : Ico 0 T₂ ⊆ TauCeti.quasilinearTimeDom Tstar := fun t ht ↦ by
    rw [TauCeti.mem_quasilinearTimeDom_iff]
    exact ⟨ht.1, lt_trans (WithTop.coe_lt_coe.mpr ht.2) hT₂_lt⟩
  obtain ⟨hθ_cd2, hu_cd2, hθ_pde2, hu_pde2, hτ_eq⟩ := extract_real_fields_pde hT₂_lt hs hSol
  let W := fun t x ↦ TauCeti.sobolevVectorRep hs0 (U t) x
  let θ := fun t x ↦ (W t x (idxTheta n)).re
  let u := fun t x ↦ projVelCLM n (W t x)
  let τ := fun t x ↦ (W t x (idxTau n)).re
  obtain ⟨T₁, hT₁_mem, Λ, hΛ_ge, Mρ, hMρ_pos, hc_pos, hbd, hbox, hcone_R⟩ :=
    short_time_pos_and_speed hγ hR hT₂_pos hs0 hρ₀ (fun x hx ↦ (hsupp x hx).1) hpos₀
      (hU_cont.mono hIco_sub) (fun x ↦ by rw [hU0, hU₀_θ x]; rfl)
  have hT₁_le_T₂ : T₁ ≤ T₂ := hT₁_mem.2.le.trans (min_le_left _ _)
  have hIco₁ : Ico 0 T₁ ×ˢ (univ : Set (CoordinateSpace n)) ⊆ Ico 0 T₂ ×ˢ univ :=
    prod_mono (Ico_subset_Ico_right hT₁_le_T₂) Subset.rfl
  have hθ_cd1 := hθ_cd2.mono hIco₁; have hu_cd1 := hu_cd2.mono hIco₁
  let c : ℝ → CoordinateSpace n → ℝ := fun t x ↦ 1 + ((γ - 1) / 2) * θ t x
  have hcc1 : ContDiffOn ℝ 1 (Function.uncurry c) (Ico 0 T₁ ×ˢ univ) :=
    contDiffOn_const.add (contDiffOn_const.mul hθ_cd1)
  have hθ₀_eq : ∀ x, θ 0 x = eulerThetaVar γ (1 + ε * ρ₀ x) := fun x ↦ by
    dsimp only [θ, W]; rw [hU0, hU₀_θ x]; rfl
  have hu₀_eq : ∀ x, u 0 x = ε • u₀ x := fun x ↦ by
    ext i; dsimp only [u, W]; rw [projVelCLM_apply, hU0, hU₀_u x i]; rfl
  have hfs := thetaVel_coarse_finite_speed (θ := θ) (u := u) (zero_le_one.trans hΛ_ge)
    hθ_cd1 hu_cd1 hcc1 (fun t ht x ↦ (hc_pos t ht x).le) (fun _ _ _ ↦ dampFn_nonneg hμ lam _) hbd
    (fun x hx ↦ ⟨by rw [hθ₀_eq x, (hsupp x hx).1, mul_zero, add_zero, eulerThetaVar_one],
      by rw [hu₀_eq x, (hsupp x hx).2, smul_zero]⟩)
    (fun t ht ↦ hθ_pde2 t ⟨ht.1, ht.2.trans_le hT₁_le_T₂⟩)
    (fun t ht ↦ hu_pde2 t ⟨ht.1, ht.2.trans_le hT₁_le_T₂⟩)
  let ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun t x ↦ (c t x) ^ (2 / (γ - 1))
  have hρpos : ∀ t ∈ Ico 0 T₁, ∀ x, 0 < ρ t x := fun t ht x ↦
    Real.rpow_pos_of_pos (hc_pos t ht x) _
  have hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T₁ ×ˢ univ) :=
    hcc1.rpow_const_of_ne fun p hp ↦ (hc_pos p.1 hp.1 p.2).ne'
  have hθ_of_ρ : ∀ t ∈ Ico 0 T₁, ∀ x, eulerThetaVar γ (ρ t x) = θ t x := fun t ht x ↦ by
    have hγ1 : γ - 1 ≠ 0 := by linarith
    rw [eulerThetaVar_def, eulerSoundSpeed_def]; dsimp only [ρ]
    rw [← Real.rpow_mul (hc_pos t ht x).le,
      show (2 / (γ - 1)) * ((γ - 1) / 2) = 1 by field_simp [hγ1], Real.rpow_one]
    dsimp only [c]; field_simp [hγ1]; ring
  have hrm : (∀ t ∈ Ioo 0 T₁, ∀ x, deriv (fun s ↦ eulerThetaVar γ (ρ s x)) t +
      fderiv ℝ (fun y ↦ eulerThetaVar γ (ρ t y)) x (u t x) +
      (1 + ((γ - 1) / 2) * eulerThetaVar γ (ρ t x)) *
        ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (single i 1) = 0) ∧
      (∀ t ∈ Ioo 0 T₁, ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (single j 1)) +
      (1 + ((γ - 1) / 2) * eulerThetaVar γ (ρ t x)) *
        fderiv ℝ (fun y ↦ eulerThetaVar γ (ρ t y)) x (single i 1) +
      (μ / (1 + t) ^ lam) * u t x i = 0) := by
    refine ⟨fun t ht x ↦ ?_, fun t ht x i ↦ ?_⟩
    · have hev : (fun s ↦ eulerThetaVar γ (ρ s x)) =ᶠ[𝓝 t] fun s ↦ θ s x :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          hθ_of_ρ s (Ioo_subset_Ico_self hs) x
      rw [hev.deriv_eq, funext (hθ_of_ρ t (Ioo_subset_Ico_self ht)),
        hθ_of_ρ t (Ioo_subset_Ico_self ht) x]
      exact hθ_pde2 t ⟨ht.1, ht.2.trans_le hT₁_le_T₂⟩ x
    · have hdamp_eq : (μ / (1 + t) ^ lam) * u t x i = dampFn μ lam (τ t x) * u t x i := by
        by_cases hx : ‖x‖ ≤ R + 2
        · have hτ0 : τ 0 x = 1 := by
            dsimp only [τ, W]; rw [hU0, hU₀_τ x, Complex.ofReal_re]
            exact χ.one_of_mem_closedBall (by simpa [mem_closedBall, dist_zero_right] using hx)
          have hτ_t : τ t x = Real.exp t := by
            have h := hτ_eq t ⟨ht.1.le, ht.2.trans_le hT₁_le_T₂⟩ x
            dsimp only [τ, W] at h hτ0 ⊢; rw [h, hτ0, mul_one]
          rw [hτ_t, dampFn_exp μ lam ht.1.le]
        · have hxgt : R + Λ * t < ‖x‖ := by
            have := not_le.mp hx
            have hΛt : Λ * t ≤ Λ * T₁ := mul_le_mul_of_nonneg_left ht.2.le (by linarith)
            linarith
          simp [(hfs t (Ioo_subset_Ico_self ht) x hxgt).2]
      rw [funext (hθ_of_ρ t (Ioo_subset_Ico_self ht)), hθ_of_ρ t (Ioo_subset_Ico_self ht) x,
        hdamp_eq]
      exact hu_pde2 t ⟨ht.1, ht.2.trans_le hT₁_le_T₂⟩ x i
  have hpde := (isDampedEulerSolution_iff_rmain (μ := μ) (lam := lam) hγ hρc hu_cd1 hρpos).mpr hrm
  refine ⟨T₁, hT₁_mem.1, ρ, u, isDampedEulerSolution_iff.mpr
    ⟨hT₁_mem.1, hρc, hu_cd1, hρpos, fun T₀ hT₀ ↦ ?_, hpde.1, hpde.2, fun x ↦ ⟨hu₀_eq x, ?_⟩⟩⟩
  · refine isBounded_iff_forall_norm_le.mpr ⟨Mρ ^ (2 / (γ - 1)) + Mρ, ?_⟩
    rintro _ ⟨⟨t, x⟩, ⟨ht, _⟩, rfl⟩
    have ht1 : t ∈ Ico 0 T₁ := ⟨ht.1, ht.2.trans_lt hT₀.2⟩
    have hρ_le : |ρ t x| ≤ Mρ ^ (2 / (γ - 1)) := by
      rw [abs_of_pos (hρpos t ht1 x)]
      exact Real.rpow_le_rpow (hc_pos t ht1 x).le (hbox t ht1 x).2 (by positivity)
    rw [Prod.norm_def, Real.norm_eq_abs]
    exact max_le (hρ_le.trans (le_add_of_nonneg_right hMρ_pos.le))
      ((hbox t ht1 x).1.trans (le_add_of_nonneg_left (by positivity)))
  · dsimp only [ρ, c]; rw [hθ₀_eq x, one_add_mul_eulerThetaVar hγ.ne', eulerSoundSpeed_def,
      ← Real.rpow_mul (hpos₀ x).le,
      show ((γ - 1) / 2) * (2 / (γ - 1)) = 1 by field_simp [(by linarith : γ - 1 ≠ 0)],
      Real.rpow_one]

/-- Strict positivity of the damped Euler lifespan `eulerLifespan` whenever the compactly
supported smooth initial data satisfy $1 + \varepsilon \rho_0(x) > 0$ everywhere. -/
theorem eulerLifespan_pos_of_pos_init {n : ℕ} {γ μ lam ε R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R)
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hpos₀ : ∀ x, 0 < 1 + ε * ρ₀ x) :
    (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 μ lam ε ρ₀ u₀ := by
  obtain ⟨T, hT, ρ, u, hsol⟩ := dampedEuler_local_existence hγ hμ hR hρ₀ hu₀ hsupp hpos₀
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hT) (le_eulerLifespan_of_solution hsol)

/-- For any compactly supported smooth perturbations $\rho_0, u_0 \in C_c^\infty(\mathbb{R}^n)$,
there exists $\varepsilon_1 > 0$ such that for all $\varepsilon \in (0, \varepsilon_1)$, the initial
density $1 + \varepsilon \rho_0(x)$ is strictly positive everywhere, a local $C^1$ solution exists,
and `eulerLifespan` is strictly positive. -/
theorem exists_eps_dampedEuler_local_existence {n : ℕ} {γ μ lam R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R)
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0) :
    ∃ ε₁ > 0, ∀ ε ∈ Ioo 0 ε₁,
      (∀ x, 0 < 1 + ε * ρ₀ x) ∧
      (∃ T > 0, ∃ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u) ∧
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 μ lam ε ρ₀ u₀ := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    R).exists_bound_of_continuousOn hρ₀.continuous.continuousOn
  let M₀ : ℝ := max M 0
  have hbd : ∀ x : EuclideanSpace ℝ (Fin n), |ρ₀ x| ≤ M₀ := fun x ↦ by
    by_cases hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R
    · exact (hM x hx).trans (le_max_left _ _)
    · simp [M₀, (hsupp x (outside_closedBall_lt hx)).1]
  refine ⟨(M₀ + 1)⁻¹, inv_pos.mpr (by linarith [le_max_right M 0]), fun ε hε ↦ ?_⟩
  have hpos₀ : ∀ x, 0 < 1 + ε * ρ₀ x := fun x ↦ by
    have hlt : ε * |ρ₀ x| < (M₀ + 1)⁻¹ * (M₀ + 1) := mul_lt_mul' hε.2.le (by linarith [hbd x])
      (abs_nonneg _) (inv_pos.mpr (by linarith [le_max_right M 0]))
    rw [inv_mul_cancel₀ (by linarith [le_max_right M 0])] at hlt
    have habs : -(ε * ρ₀ x) ≤ ε * |ρ₀ x| :=
      (neg_le_abs (ε * ρ₀ x)).trans_eq (by rw [abs_mul, abs_of_pos hε.1])
    linarith
  exact ⟨hpos₀, dampedEuler_local_existence hγ hμ hR hρ₀ hu₀ hsupp hpos₀,
    eulerLifespan_pos_of_pos_init hγ hμ hR hρ₀ hu₀ hsupp hpos₀⟩

/-- Non-degenerate 3D witness for `dampedEuler_local_existence` and
`eulerLifespan_pos_of_pos_init` with nontrivial $C_c^\infty(\mathbb{R}^3)$ bump perturbations
($\gamma = 5 / 3$, $\mu = 1$, $\lambda = 1$, $\varepsilon = 1 / 2$). -/
theorem dampedEuler_local_existence_bump_3d :
    ∃ (ρ₀ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ ρ₀ ∧ ContDiff ℝ ∞ u₀ ∧
      (∀ x, (1 : ℝ) < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0) ∧
      ρ₀ 0 = 1 ∧ u₀ 0 ≠ 0 ∧
      (∃ T > 0, ∃ ρ u,
        IsDampedEulerSolution (5 / 3) (1 / (5 / 3)) 1 1 1 (1 / 2) T ρ₀ u₀ ρ u) ∧
      (0 : WithTop ℝ) < eulerLifespan 3 (5 / 3) (1 / (5 / 3)) 1 1 1 (1 / 2) ρ₀ u₀ := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ρ₀ : EuclideanSpace ℝ (Fin 3) → ℝ := b
  let u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦ b x • single 0 (1 : ℝ)
  have hb0 : ρ₀ 0 = 1 := b.one_of_mem_closedBall (mem_closedBall_self (by norm_num))
  have hu0_ne : u₀ 0 ≠ 0 := by
    intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [u₀, show b 0 = 1 from hb0] at h0
  have hsupp : ∀ x, (1 : ℝ) < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0 := fun x hx ↦ by
    have hb0' : b x = 0 := b.zero_of_le_dist (by simpa [dist_zero_right] using hx.le)
    exact ⟨hb0', by simp [u₀, hb0']⟩
  have hpos₀ : ∀ x, 0 < 1 + (1 / 2 : ℝ) * ρ₀ x := fun x ↦ by linarith [b.nonneg' x]
  exact ⟨ρ₀, u₀, b.contDiff, b.contDiff.smul contDiff_const, hsupp, hb0, hu0_ne,
    dampedEuler_local_existence (by norm_num) zero_le_one one_pos b.contDiff
      (b.contDiff.smul contDiff_const) hsupp hpos₀,
    eulerLifespan_pos_of_pos_init (by norm_num) zero_le_one one_pos b.contDiff
      (b.contDiff.smul contDiff_const) hsupp hpos₀⟩

end LocalExistence

end Papers.arxiv_2211_11377

end
