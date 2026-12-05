module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11072.InnerAndGlobalBootstrap
public import Papers.arxiv_2212_11072.BlowUp

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Sided Lifespan, Spatial Derivative Blow-Up, and Global Existence (`arXiv:2212.11072v2`)

Formalizes Sections 5–6, complete Theorem 1.1 (`\label{main5}`, `main.tex:156–175, 1445–1492`),
Lemma 6.1 (`\label{s-esx}`, `main.tex:1493–1513`), Theorem 1.2 (`\label{main5g}`,
`main.tex:176–185`), and unconditional non-vacuity witnesses for `arXiv:2212.11072v2` under
standard Lean axioms. Note: `main.tex:181–182` has a Case-1 uncentered typo refuted in
`Counterexamples.lean`; `global_existence_perturbed_damping` proves the sharp centered bounds on
$|u - 1|, |v|, |p'(u) - p'(1)|, |u_x|, |v_x|, |u_t|, |v_t|$.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff ENNReal Topology

/-! ### 1. Characteristic Damping-Derivative Integrals under `IsPerturbedDampingBound` -/

private lemma continuousOn_deriv_halfSpace_space' {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ a p.1 y) p.2) (Ici 0 ×ˢ univ) := by
  refine ((ha.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
    le_rfl).clm_apply (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
  have h := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.2
    ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)).hasDerivWithinAt
    (show MapsTo (fun y : ℝ ↦ (p.1, y)) univ (Ici (0 : ℝ) ×ˢ univ) from fun _ _ ↦ ⟨hp.1, trivial⟩)
  exact (hasDerivWithinAt_univ.mp (h : HasDerivWithinAt (fun y ↦ a p.1 y) _ univ p.2)).deriv

private lemma continuousOn_derivWithin_halfSpace_time' {a : ℝ → ℝ → ℝ}
    (ha : ContDiffOn ℝ 1 (Function.uncurry a) (Ici 0 ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun s ↦ a s p.2) (Ici 0) p.1) (Ici 0 ×ˢ univ) := by
  refine ((ha.continuousOn_fderivWithin ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ)
    le_rfl).clm_apply (continuousOn_const (c := ((1 : ℝ), (0 : ℝ))))).congr fun p hp ↦ ?_
  have h := (ha.differentiableOn one_ne_zero p hp).hasFDerivWithinAt.comp_hasDerivWithinAt p.1
    ((hasDerivWithinAt_id p.1 (Ici 0)).prodMk (hasDerivWithinAt_const p.1 (Ici 0) p.2))
    (show MapsTo (fun s : ℝ ↦ (s, p.2)) (Ici 0) (Ici (0 : ℝ) ×ˢ univ) from fun _ hs ↦ ⟨hs, trivial⟩)
  exact (h : HasDerivWithinAt (fun s ↦ a s p.2) _ (Ici 0) p.1).derivWithin
    (uniqueDiffOn_Ici 0 p.1 hp.1)

private lemma integral_perturbed_damping_derivs_along_curve {γ μ₀ Ca T t : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ u₀ v₀ Φ : ℝ → ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (sgn : ℝ)
    (hΦ_c : ContinuousOn Φ (Icc 0 t)) (hsgn : (sgn = 1 ∧ Φ 0 ≤ Φ t) ∨ (sgn = -1 ∧ Φ t ≤ Φ 0))
    (hΦ_d : ∀ σ ∈ Ioo 0 t, HasDerivAt Φ (sgn * lagrangianSoundSpeed γ (u σ (Φ σ))) σ)
    (hc : ∀ σ ∈ Icc 0 t, lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (Φ σ))) :
    (∫ τ in (0 : ℝ)..t, (|a τ (Φ τ) - μ₀| + |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| +
        |deriv (fun z ↦ a τ z) (Φ τ)|)) ≤ (1 + 4 / lagrangianSoundSpeed γ 1) * Ca := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have huIcc : uIcc 0 t = Icc 0 t := uIcc_of_le ht.1
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1
  have ha₂_c := ha.boundedC1Real.contDiff.continuous; have hf_c := ha₂_c.comp_continuousOn hΦ_c
  let A₂ : ℝ → ℝ := fun y ↦ ∫ ξ in (0 : ℝ)..y, a₂ ξ
  have hA₂_d (y : ℝ) : HasDerivAt A₂ (a₂ y) y := (ha₂_c.integral_hasStrictDerivAt 0 y).hasDerivAt
  have hg_c : ContinuousOn (fun σ ↦ a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ))) (Icc 0 t) :=
    hf_c.mul ((contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp
      ((DiagonalHyperbolic.spaceTimeSlab_def 0 T ▸ hcl.contDiffOn_u.continuousOn).comp
        (continuousOn_id.prodMk hΦ_c) fun _ hσ ↦ ⟨hsub hσ, mem_univ _⟩)
      fun σ hσ ↦ hcl.u_pos (hsub hσ) (Φ σ))
  have hftc := integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((continuous_iff_continuousAt.mpr fun y ↦ (hA₂_d y).continuousAt).comp_continuousOn
      hΦ_c).const_mul sgn)
    (fun σ hσ ↦ (((hA₂_d (Φ σ)).comp σ (hΦ_d σ hσ)).const_mul sgn).congr_deriv
      (by rcases hsgn with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> ring))
    (hg_c.mono (by rw [huIcc])).intervalIntegrable
  have hspace_le : sgn * A₂ (Φ t) - sgn * A₂ (Φ 0) ≤ Ca := by
    have hdiff : A₂ (Φ t) - A₂ (Φ 0) = ∫ ξ in (Φ 0)..(Φ t), a₂ ξ := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (ha₂_c.intervalIntegrable (μ := volume) 0 (Φ 0))
        (ha₂_c.intervalIntegrable (μ := volume) (Φ 0) (Φ t))
      dsimp [A₂] at this ⊢; linarith
    rcases hsgn with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
    · rw [one_mul, one_mul, hdiff]; exact ha.intervalIntegral_space_le hle
    · rw [show -1 * A₂ (Φ t) - -1 * A₂ (Φ 0) = -(A₂ (Φ t) - A₂ (Φ 0)) by ring, hdiff,
        ← intervalIntegral.integral_symm]; exact ha.intervalIntegral_space_le hle
  have hmono : lagrangianSoundSpeed γ 1 / 4 * (∫ σ in (0 : ℝ)..t, a₂ (Φ σ)) ≤
      ∫ σ in (0 : ℝ)..t, a₂ (Φ σ) * lagrangianSoundSpeed γ (u σ (Φ σ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1
      ((hf_c.const_mul _).mono (by rw [huIcc])).intervalIntegrable
      (hg_c.mono (by rw [huIcc])).intervalIntegrable
      fun σ hσ ↦ by nlinarith [hc σ hσ, ha.a₂_nonneg (Φ σ)]
  have hc1 := lagrangianSoundSpeed_pos (γ := γ) one_pos
  have hspace : (∫ σ in (0 : ℝ)..t, a₂ (Φ σ)) ≤ 4 / lagrangianSoundSpeed γ 1 * Ca :=
    ((le_div_iff₀' (by positivity : 0 < lagrangianSoundSpeed γ 1 / 4)).mpr
      (hmono.trans (hftc.le.trans hspace_le))).trans_eq (by field_simp [hc1.ne'])
  have hp_half : MapsTo (fun σ ↦ (σ, Φ σ)) (Icc 0 t) (Ici 0 ×ˢ univ) := fun _ hσ ↦ ⟨hσ.1, trivial⟩
  have ha₁_c := (isBoundedC1HalfLine_iff.mp ha.boundedC1HalfLine).1.continuousOn.mono
    (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
  have hle : (∫ τ in (0 : ℝ)..t, (|a τ (Φ τ) - μ₀| + |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| +
        |deriv (fun z ↦ a τ z) (Φ τ)|)) ≤ ∫ τ in (0 : ℝ)..t, (a₁ τ + a₂ (Φ τ)) :=
    intervalIntegral.integral_mono_on ht.1
      ((((((ha_c1.continuousOn.comp (continuousOn_id.prodMk hΦ_c) hp_half).sub
          (continuousOn_const (c := μ₀))).abs.add ((continuousOn_derivWithin_halfSpace_time'
          ha_c1).comp (continuousOn_id.prodMk hΦ_c) hp_half).abs).add
        ((continuousOn_deriv_halfSpace_space' ha_c1).comp
          (continuousOn_id.prodMk hΦ_c) hp_half).abs)).mono (by rw [huIcc])).intervalIntegrable
      ((ha₁_c.add hf_c).mono (by rw [huIcc])).intervalIntegrable
      fun τ hτ ↦ by linarith [ha.pointwise_bound hτ.1 (Φ τ)]
  rw [intervalIntegral.integral_add (f := a₁) (g := fun τ ↦ a₂ (Φ τ))
      (ha₁_c.mono (by rw [huIcc])).intervalIntegrable
      (hf_c.mono (by rw [huIcc])).intervalIntegrable] at hle
  linarith [ha.intervalIntegral_time_le ht.1]

/-- Uniform $L^1$ bound on $|a - \mu_0| + |a_t| + |a_x|$ along $x_+(\cdot; 0, x_0)$. -/
theorem integral_perturbed_damping_derivs_charCurvePlus_le {γ μ₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (charCurvePlus γ u 0 x₀ σ)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ τ in (0 : ℝ)..t, (|a τ (charCurvePlus γ u 0 x₀ τ) - μ₀| +
        |derivWithin (fun s ↦ a s (charCurvePlus γ u 0 x₀ τ)) (Ici 0) τ| +
        |deriv (fun z ↦ a τ z) (charCurvePlus γ u 0 x₀ τ)|)) ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  refine integral_perturbed_damping_derivs_along_curve ha hsol ht 1
    ((continuousOn_charCurvePlus hsol h0 x₀).mono (Icc_subset_Icc_right ht.2))
    (Or.inl ⟨rfl, (charCurvePlus_comp hsol h0 ht h0 x₀).symm ▸
      charCurvePlus_le_self_of_le hsol le_rfl ht.1 ht.2 _⟩)
    (fun σ hσ ↦ by
      rw [one_mul]; exact (hasDerivWithinAt_charCurvePlus hsol h0
        (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le ht.2⟩) x₀).hasDerivAt
        (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2)))
    (fun σ hσ ↦ hc_lo σ ⟨hσ.1, hσ.2.trans ht.2⟩)

/-- Uniform $L^1$ bound on $|a - \mu_0| + |a_t| + |a_x|$ along $x_-(\cdot; 0, x_0)$. -/
theorem integral_perturbed_damping_derivs_charCurveMinus_le {γ μ₀ : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ : ℝ → ℝ} {Ca : ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) {u₀ v₀ : ℝ → ℝ}
    {T : ℝ} {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) {x₀ : ℝ}
    (hc_lo : ∀ σ ∈ Icc 0 T,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ (charCurveMinus γ u 0 x₀ σ)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ τ in (0 : ℝ)..t, (|a τ (charCurveMinus γ u 0 x₀ τ) - μ₀| +
        |derivWithin (fun s ↦ a s (charCurveMinus γ u 0 x₀ τ)) (Ici 0) τ| +
        |deriv (fun z ↦ a τ z) (charCurveMinus γ u 0 x₀ τ)|)) ≤
      (1 + 4 / lagrangianSoundSpeed γ 1) * Ca := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hsol.isClassicalEulerDampedSolOn.nonneg⟩
  refine integral_perturbed_damping_derivs_along_curve ha hsol ht (-1)
    ((continuousOn_charCurveMinus hsol h0 x₀).mono (Icc_subset_Icc_right ht.2))
    (Or.inr ⟨rfl, (charCurveMinus_comp hsol h0 ht h0 x₀).symm ▸
      self_le_charCurveMinus_of_le hsol le_rfl ht.1 ht.2 _⟩)
    (fun σ hσ ↦ by
      rw [neg_one_mul]; exact (hasDerivWithinAt_charCurveMinus hsol h0
        (Ioo_subset_Icc_self ⟨hσ.1, hσ.2.trans_le ht.2⟩) x₀).hasDerivAt
        (Icc_mem_nhds hσ.1 (hσ.2.trans_le ht.2)))
    (fun σ hσ ↦ hc_lo σ ⟨hσ.1, hσ.2.trans ht.2⟩)

/-! ### 2. Unified Weighted Riccati Bounds and Scalar Quadratic Continuity Bootstrap -/

/-- Upper-bound constant for the Riccati quadratic coefficient on $u \in [1/2, 2]$. -/
def riccatiQuadUpperConst (γ Ca : ℝ) : ℝ :=
  dampingFactorBound γ Ca * ((γ + 1) / 4) *
    max ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4))

/-- Defining equation for `riccatiQuadUpperConst`. -/
theorem riccatiQuadUpperConst_def (γ Ca : ℝ) :
    riccatiQuadUpperConst γ Ca = dampingFactorBound γ Ca * ((γ + 1) / 4) *
      max ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4)) := by rfl

/-- Strict positivity of `riccatiQuadUpperConst γ Ca` for $\gamma > 1$. -/
theorem riccatiQuadUpperConst_pos {γ : ℝ} (hγ : 1 < γ) (Ca : ℝ) :
    0 < riccatiQuadUpperConst γ Ca := by
  rw [riccatiQuadUpperConst_def]
  exact mul_pos (mul_pos (dampingFactorBound_pos γ Ca) (div_pos (by linarith) (by norm_num)))
    ((Real.rpow_pos_of_pos (by norm_num) _).trans_le (le_max_left _ _))

/-- Linear-error amplitude $C_{\mathrm{lin}}(\gamma, \mu_0, C_a, \|\varphi\|_{C^1},
\|\psi\|_{C^1}) > 0$ controlling the initial and damping-error terms in the weighted Riccati
integral inequality for all $\mu_0 \ge 0$. -/
def riccatiPerturbLinConst (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) : ℝ :=
  2 * (max normPsiC1 0 + 2 * max normPhiC1 0) + 1 +
    dampingFactorBound γ Ca * globalBootstrapConst γ Ca (max normPhiC1 0) (max normPsiC1 0) *
      (max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4)) *
        (2 * max μ₀ 0 + max Ca 0 + (5 / 2) * max Ca 0 * (max Ca 0 + 2)) + 5 * max Ca 0)

/-- Defining equation for `riccatiPerturbLinConst`. -/
theorem riccatiPerturbLinConst_def (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) :
    riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1 =
      2 * (max normPsiC1 0 + 2 * max normPhiC1 0) + 1 +
        dampingFactorBound γ Ca * globalBootstrapConst γ Ca (max normPhiC1 0) (max normPsiC1 0) *
          (max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4)) *
            (2 * max μ₀ 0 + max Ca 0 + (5 / 2) * max Ca 0 * (max Ca 0 + 2)) + 5 * max Ca 0) := by
  rfl

private lemma riccatiPerturbLinConst_ge (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) :
    2 * (max normPsiC1 0 + 2 * max normPhiC1 0) + 1 ≤
      riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1 := by
  rw [riccatiPerturbLinConst_def]
  have hφ := le_max_right normPhiC1 0; have hψ := le_max_right normPsiC1 0
  have hμ := le_max_right μ₀ 0; have hCa := le_max_right Ca 0
  have hA := (dampingFactorBound_pos γ Ca).le; have hB := (globalBootstrapConst_pos γ Ca hφ hψ).le
  have hθ : 0 ≤ max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4)) :=
    (Real.rpow_pos_of_pos (by norm_num) _).le.trans (le_max_left _ _)
  exact le_add_of_nonneg_right (by positivity)

/-- Strict positivity of `riccatiPerturbLinConst` for all real inputs. -/
theorem riccatiPerturbLinConst_pos (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) :
    0 < riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1 := by
  linarith [riccatiPerturbLinConst_ge γ μ₀ Ca normPhiC1 normPsiC1,
    le_max_right normPhiC1 0, le_max_right normPsiC1 0]

private lemma globalBootstrapConst_linf_le_c1 (γ Ca : ℝ) (φ ψ : ℝ → ℝ) :
    globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) ≤
      globalBootstrapConst γ Ca (c1RealNorm φ) (c1RealNorm ψ) := by
  rw [globalBootstrapConst_def, globalBootstrapConst_def, bootstrapConst_def, bootstrapConst_def,
    initRiemannConst_def, initRiemannConst_def]
  have h1 :=
    (c1RealNorm_eq_linfRealNorm_add φ).symm ▸ le_add_of_nonneg_right (linfRealNorm_nonneg _)
  have h2 :=
    (c1RealNorm_eq_linfRealNorm_add ψ).symm ▸ le_add_of_nonneg_right (linfRealNorm_nonneg _)
  have hpow : 0 ≤ 2 * (2 : ℝ) ^ ((γ + 1) / 2) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by nlinarith)
    (riemannBoundConst_pos γ Ca).le) (zero_le_one.trans (le_max_left _ _))

private lemma exp_neg_mul_integral_exp_le {lam t : ℝ} (hlam : 0 < lam) :
    Real.exp (-lam * t) * (∫ τ in (0 : ℝ)..t, Real.exp (lam * τ)) ≤ lam⁻¹ := by
  have hint : (∫ τ in (0 : ℝ)..t, Real.exp (lam * τ)) = (Real.exp (lam * t) - 1) / lam := by
    simpa only [mul_zero, Real.exp_zero, sub_div] using integral_eq_sub_of_hasDerivAt
      (f := fun τ ↦ Real.exp (lam * τ) / lam) (f' := fun τ ↦ Real.exp (lam * τ))
      (fun τ _ ↦ (((Real.hasDerivAt_exp _).comp τ
        ((hasDerivAt_id τ).const_mul lam)).div_const lam).congr_deriv
        (by simp only [id_eq]; field_simp [hlam.ne']))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
  rw [hint, ← mul_div_assoc, mul_sub, mul_one, ← Real.exp_add, show -lam * t + lam * t = 0 by ring,
    Real.exp_zero, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-lam * t)])
    (inv_nonneg.mpr hlam.le)).trans_eq (one_mul _)

private lemma scalar_exp_quad_bootstrap {T A K lam : ℝ} {f : ℝ → ℝ} (hT : 0 ≤ T)
    (hf_c : ContinuousOn f (Icc 0 T)) (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hA : 0 < A) (hK : 0 < K) (hlam : 0 ≤ lam)
    (hineq : ∀ t ∈ Icc 0 T, f t ≤
      A + K * Real.exp (-lam * t) * ∫ τ in (0 : ℝ)..t, Real.exp (lam * τ) * (f τ) ^ 2)
    (hcond : (lam = 0 ∧ 4 * K * A * T < 1) ∨ (0 < lam ∧ 4 * K * A < lam)) :
    ∀ t ∈ Icc 0 T, f t < 2 * A := by
  by_contra hnot; push Not at hnot
  have hE_cl : IsClosed {t ∈ Icc 0 T | 2 * A ≤ f t} := by
    convert hf_c.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 2 * A)) using 1
    ext t; simp
  obtain ⟨tStar, htStar_E, htStar_min⟩ :=
    (isCompact_Icc.of_isClosed_subset hE_cl fun _ hx ↦ hx.1).exists_isMinOn hnot continuousOn_id
  have htStar_mem : tStar ∈ Icc 0 T := htStar_E.1
  have hlt_on : ∀ τ ∈ Ico 0 tStar, f τ ≤ 2 * A := fun τ hτ ↦ by
    by_contra hgt; push Not at hgt
    exact not_le_of_gt hτ.2 (htStar_min ⟨⟨hτ.1, hτ.2.le.trans htStar_mem.2⟩, hgt.le⟩)
  have hle_on : ∀ τ ∈ Icc 0 tStar, f τ ≤ 2 * A := fun τ hτ ↦ by
    rcases lt_or_eq_of_le hτ.2 with hlt | hτ_eq
    · exact hlt_on τ ⟨hτ.1, hlt⟩
    · rw [hτ_eq]; rcases eq_or_lt_of_le htStar_mem.1 with h0 | ht_pos
      · have h0_le := hineq 0 ⟨le_rfl, hT⟩
        simp only [intervalIntegral.integral_same, mul_zero, add_zero] at h0_le; rw [← h0]; linarith
      · have hev : ∀ᶠ x in 𝓝[<] tStar, x ∈ Ioo 0 tStar :=
          mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨0, ht_pos, Subset.rfl⟩
        exact le_of_tendsto ((hf_c tStar htStar_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_id.mono_left nhdsWithin_le_nhds)
            (hev.mono fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans htStar_mem.2⟩)))
          (hev.mono fun x hx ↦ hlt_on x ⟨hx.1.le, hx.2⟩)
  have hsub : uIcc 0 tStar ⊆ Icc 0 T := by
    rw [uIcc_of_le htStar_mem.1]; exact Icc_subset_Icc_right htStar_mem.2
  have hE_c : Continuous (fun τ ↦ Real.exp (lam * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint_mono : (∫ τ in (0 : ℝ)..tStar, Real.exp (lam * τ) * (f τ) ^ 2) ≤
      (2 * A) ^ 2 * ∫ τ in (0 : ℝ)..tStar, Real.exp (lam * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on htStar_mem.1
      ((hE_c.continuousOn.mul (hf_c.pow 2)).mono hsub).intervalIntegrable
      ((hE_c.continuousOn.const_mul _).mono hsub).intervalIntegrable fun τ hτ ↦ by
        have hsq : (f τ) ^ 2 ≤ (2 * A) ^ 2 := by
          nlinarith [hf_nn τ ⟨hτ.1, hτ.2.trans htStar_mem.2⟩, hle_on τ hτ]
        exact (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hstep := (hineq tStar htStar_mem).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hint_mono (mul_nonneg hK.le (Real.exp_pos _).le)) A)
  rcases hcond with ⟨rfl, h4⟩ | ⟨hlam_pos, h4⟩
  · simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hstep
    nlinarith [htStar_E.2, (mul_le_mul_of_nonneg_left htStar_mem.2 (by positivity :
      0 ≤ 4 * K * A)).trans_lt h4]
  · have hterm : K * Real.exp (-lam * tStar) *
        ((2 * A) ^ 2 * ∫ τ in (0 : ℝ)..tStar, Real.exp (lam * τ)) ≤ 4 * K * A ^ 2 * lam⁻¹ :=
      (by ring : _ = 4 * K * A ^ 2 *
        (Real.exp (-lam * tStar) * ∫ τ in (0 : ℝ)..tStar, Real.exp (lam * τ))).trans_le
        (mul_le_mul_of_nonneg_left (exp_neg_mul_integral_exp_le hlam_pos) (by positivity))
    linarith [htStar_E.2, (mul_inv_lt_iff₀ hlam_pos).mpr (by nlinarith : 4 * K * A ^ 2 < A * lam)]

private lemma riccati_ibp_term_bound {γ μ₀ Ca t Mθ sign : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ Φ A uΦ D g : ℝ → ℝ} (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    (ht : 0 ≤ t) (hMθ : 0 ≤ Mθ) (hsign : |sign| = 1) (hD_on : ContinuousOn D (Icc 0 t))
    (hθ_on : ContinuousOn (fun τ ↦ thetaAux γ (uΦ τ)) (Icc 0 t))
    (hdw_c : ContinuousOn (fun τ ↦ A τ * g τ) (Icc 0 t))
    (hg_eq : ∀ τ ∈ Icc 0 t, g τ = a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ +
      sign * (lagrangianSoundSpeed γ (uΦ τ) * deriv (fun z ↦ a τ z) (Φ τ)))
    (hD_eq : ∀ τ ∈ Icc 0 t, D τ = |a τ (Φ τ) - μ₀| +
      |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| + |deriv (fun z ↦ a τ z) (Φ τ)|)
    (hA_pos : ∀ τ ∈ Icc 0 t, 0 < A τ)
    (hA_hi : ∀ τ ∈ Icc 0 t, A τ ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2))
    (hu_pos : ∀ τ ∈ Icc 0 t, 0 < uΦ τ) (hc_hi : ∀ τ ∈ Icc 0 t, lagrangianSoundSpeed γ (uΦ τ) ≤ 2)
    (hθ_b : ∀ τ ∈ Icc 0 t, |thetaAux γ (uΦ τ)| ≤ Mθ)
    (hdamp_int : (∫ τ in (0 : ℝ)..t, D τ) ≤ 5 * Ca) :
    Real.exp (-(μ₀ / 2) * t) * |(1 / 2) * (∫ τ in (0 : ℝ)..t, A τ * g τ * thetaAux γ (uΦ τ))| ≤
      dampingFactorBound γ Ca * Mθ * (μ₀ + (5 / 2) * Ca * (Ca + 2)) := by
  set BA := dampingFactorBound γ Ca; have hBA : 0 < BA := dampingFactorBound_pos γ Ca
  have hμ₀ := ha.mu0_nonneg; have hCa := ha.ca_nonneg; have huIcc := uIcc_of_le ht
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hE_c : Continuous (fun τ ↦ Real.exp (μ₀ * τ / 2)) :=
    Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const 2)
  have hpt : ∀ τ ∈ Icc 0 t, |A τ * g τ * thetaAux γ (uΦ τ)| ≤ BA * Mθ *
      (μ₀ ^ 2 * Real.exp (μ₀ * τ / 2) + (Ca + 2) * Real.exp (μ₀ * t / 2) * D τ) := fun τ hτ ↦ by
    have hsq : a τ (Φ τ) ^ 2 / 2 ≤ μ₀ ^ 2 + Ca * |a τ (Φ τ) - μ₀| := by
      have h2 : (a τ (Φ τ) - μ₀) ^ 2 ≤ Ca * |a τ (Φ τ) - μ₀| := by
        rw [← sq_abs (a τ (Φ τ) - μ₀)]
        nlinarith only [abs_damping_sub_mu0_le_of_isPerturbedDampingBound ha hτ.1 (Φ τ),
          abs_nonneg (a τ (Φ τ) - μ₀)]
      nlinarith only [h2, sq_nonneg ((a τ (Φ τ) - μ₀) - μ₀)]
    have htri := (abs_add_le (a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ)
      (sign * (lagrangianSoundSpeed γ (uΦ τ) * deriv (fun z ↦ a τ z) (Φ τ)))).trans
      (add_le_add (abs_add_le _ _) le_rfl)
    rw [abs_of_nonneg (div_nonneg (sq_nonneg (a τ (Φ τ))) two_pos.le), abs_mul, hsign, one_mul,
      abs_mul, abs_of_nonneg (lagrangianSoundSpeed_nonneg (hu_pos τ hτ).le)] at htri
    have hbr : |g τ| ≤ μ₀ ^ 2 + (Ca + 2) * D τ := by
      rw [hg_eq τ hτ, hD_eq τ hτ]; nlinarith only [htri, hsq, hc_hi τ hτ, hCa,
        abs_nonneg (a τ (Φ τ) - μ₀), abs_nonneg (derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ),
        abs_nonneg (deriv (fun z ↦ a τ z) (Φ τ))]
    have hD_nn : 0 ≤ D τ := by rw [hD_eq τ hτ]; positivity
    have h2 : Real.exp (μ₀ * τ / 2) * ((Ca + 2) * D τ) ≤
        Real.exp (μ₀ * t / 2) * ((Ca + 2) * D τ) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hμ₀, hτ.2]))
        (mul_nonneg (by linarith) hD_nn)
    have hstep1 := (mul_le_mul (hA_hi τ hτ) hbr (abs_nonneg _)
      (mul_nonneg hBA.le (Real.exp_pos _).le)).trans (by nlinarith only [hBA, h2] :
        BA * Real.exp (μ₀ * τ / 2) * (μ₀ ^ 2 + (Ca + 2) * D τ) ≤
        BA * (μ₀ ^ 2 * Real.exp (μ₀ * τ / 2) + (Ca + 2) * Real.exp (μ₀ * t / 2) * D τ))
    rw [abs_mul, abs_mul, abs_of_pos (hA_pos τ hτ)]
    exact (mul_le_mul hstep1 (hθ_b τ hτ) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun τ ↦ A τ * g τ * thetaAux γ (uΦ τ)) (μ := volume) ht
  have h1i : IntervalIntegrable (fun τ ↦ μ₀ ^ 2 * Real.exp (μ₀ * τ / 2)) volume 0 t :=
    ((hE_c.continuousOn.const_mul _).mono (by rw [huIcc])).intervalIntegrable
  have h2i : IntervalIntegrable (fun τ ↦ (Ca + 2) * Real.exp (μ₀ * t / 2) * D τ) volume 0 t :=
    ((hD_on.const_mul _).mono (by rw [huIcc])).intervalIntegrable
  have hint : (∫ τ in (0 : ℝ)..t, |A τ * g τ * thetaAux γ (uΦ τ)|) ≤ BA * Mθ *
      (μ₀ ^ 2 * (∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2)) +
        (Ca + 2) * Real.exp (μ₀ * t / 2) * ∫ τ in (0 : ℝ)..t, D τ) := by
    have h0 := intervalIntegral.integral_mono_on (μ := volume) ht
      ((hdw_c.mul hθ_on).abs.mono (by rw [huIcc])).intervalIntegrable
      ((h1i.add h2i).const_mul _) hpt
    rwa [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1i h2i,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h0
  have hμ_int : Real.exp (-(μ₀ / 2) * t) * (μ₀ ^ 2 * ∫ τ in (0 : ℝ)..t, Real.exp (μ₀ * τ / 2)) ≤
      2 * μ₀ := by
    rcases eq_or_lt_of_le hμ₀ with rfl | hμ_pos
    · simp
    · rw [intervalIntegral.integral_congr fun τ _ ↦ show Real.exp (μ₀ * τ / 2) =
        Real.exp ((μ₀ / 2) * τ) by ring_nf]
      exact (by ring : _ = μ₀ ^ 2 * (Real.exp (-(μ₀ / 2) * t) *
        ∫ τ in (0 : ℝ)..t, Real.exp ((μ₀ / 2) * τ))).trans_le ((mul_le_mul_of_nonneg_left
          (exp_neg_mul_integral_exp_le (half_pos hμ_pos)) (sq_nonneg _)).trans_eq
            (by field_simp [hμ_pos.ne']))
  have hD_part : Real.exp (-(μ₀ / 2) * t) *
      ((Ca + 2) * Real.exp (μ₀ * t / 2) * ∫ τ in (0 : ℝ)..t, D τ) ≤ 5 * Ca * (Ca + 2) := by
    rw [show Real.exp (-(μ₀ / 2) * t) * ((Ca + 2) * Real.exp (μ₀ * t / 2) * ∫ τ in (0 : ℝ)..t, D τ)
      = (Real.exp (-(μ₀ / 2) * t) * Real.exp (μ₀ * t / 2)) * ((Ca + 2) * ∫ τ in (0 : ℝ)..t, D τ)
      by ring, ← Real.exp_add, show -(μ₀ / 2) * t + μ₀ * t / 2 = 0 by ring, Real.exp_zero, one_mul]
    exact (mul_le_mul_of_nonneg_left hdamp_int (by linarith)).trans_eq (by ring)
  nlinarith only [mul_le_mul_of_nonneg_left (habs.trans hint)
      (mul_nonneg (Real.exp_pos (-(μ₀ / 2) * t)).le (by norm_num : (0 : ℝ) ≤ 1 / 2)),
    mul_le_mul_of_nonneg_left (add_le_add hμ_int hD_part) (by positivity : 0 ≤ (1 / 2) * (BA * Mθ))]

private lemma riccati_quad_term_bound {γ μ₀ Ca t : ℝ} {A uΦ F : ℝ → ℝ}
    (hγ : 1 < γ) (ht : 0 ≤ t) (hA_on : ContinuousOn A (Icc 0 t))
    (hu_on : ContinuousOn uΦ (Icc 0 t)) (hF_c : ContinuousOn F (Icc 0 t))
    (hA_lo : ∀ τ ∈ Icc 0 t, (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ A τ)
    (hu_icc : ∀ τ ∈ Icc 0 t, uΦ τ ∈ Icc (1 / 2 : ℝ) 2) :
    Real.exp (-(μ₀ / 2) * t) *
      |∫ τ in (0 : ℝ)..t, (A τ)⁻¹ * ((γ + 1) / 4) * (uΦ τ) ^ ((γ - 3) / 4) * (F τ) ^ 2| ≤
      riccatiQuadUpperConst γ Ca * Real.exp (-(μ₀ / 2) * t) *
        ∫ τ in (0 : ℝ)..t, Real.exp ((μ₀ / 2) * τ) * (Real.exp (-(μ₀ / 2) * τ) * |F τ|) ^ 2 := by
  have hBA := dampingFactorBound_pos γ Ca; have huIcc := uIcc_of_le ht
  have hA_pos : ∀ τ ∈ Icc 0 t, 0 < A τ := fun τ hτ ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hBA) (Real.exp_pos _)) (hA_lo τ hτ)
  have hu_pos : ∀ τ ∈ Icc 0 t, 0 < uΦ τ := fun τ hτ ↦ lt_of_lt_of_le (by norm_num) (hu_icc τ hτ).1
  have hq_on : ContinuousOn (fun τ ↦ (A τ)⁻¹ * ((γ + 1) / 4) * (uΦ τ) ^ ((γ - 3) / 4) * (F τ) ^ 2)
      (Icc 0 t) := (((hA_on.inv₀ fun τ hτ ↦ (hA_pos τ hτ).ne').mul continuousOn_const).mul
      (hu_on.rpow_const fun τ hτ ↦ Or.inl (hu_pos τ hτ).ne')).mul (hF_c.pow 2)
  have hrhs_on : ContinuousOn (fun τ ↦ riccatiQuadUpperConst γ Ca *
      (Real.exp ((μ₀ / 2) * τ) * (Real.exp (-(μ₀ / 2) * τ) * |F τ|) ^ 2)) (Icc 0 t) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        hF_c.abs).pow 2)).const_mul _
  have habs := intervalIntegral.abs_integral_le_integral_abs
    (f := fun τ ↦ (A τ)⁻¹ * ((γ + 1) / 4) * (uΦ τ) ^ ((γ - 3) / 4) * (F τ) ^ 2) (μ := volume) ht
  have hmono := intervalIntegral.integral_mono_on (μ := volume) ht
    (hq_on.abs.mono (by rw [huIcc])).intervalIntegrable
    (hrhs_on.mono (by rw [huIcc])).intervalIntegrable fun τ hτ ↦ by
      have hAinv : (A τ)⁻¹ ≤ dampingFactorBound γ Ca * Real.exp (-(μ₀ / 2) * τ) := by
        have h1 := inv_anti₀ (mul_pos (inv_pos.mpr hBA) (Real.exp_pos _)) (hA_lo τ hτ)
        rwa [mul_inv, inv_inv, ← Real.exp_neg, show -(μ₀ * τ / 2) = -(μ₀ / 2) * τ by ring] at h1
      have hrpow : (uΦ τ) ^ ((γ - 3) / 4) ≤
          max ((1 / 2 : ℝ) ^ ((γ - 3) / 4)) ((2 : ℝ) ^ ((γ - 3) / 4)) := by
        rcases le_or_gt 0 ((γ - 3) / 4) with hexp | hexp
        · exact (Real.rpow_le_rpow (hu_pos τ hτ).le (hu_icc τ hτ).2 hexp).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos (by norm_num) (hu_icc τ hτ).1 hexp.le).trans
            (le_max_left _ _)
      have hsq : Real.exp (-(μ₀ / 2) * τ) * (F τ) ^ 2 =
          Real.exp ((μ₀ / 2) * τ) * (Real.exp (-(μ₀ / 2) * τ) * |F τ|) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring_nf
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (hA_pos τ hτ).le)
          (by linarith)) (Real.rpow_nonneg (hu_pos τ hτ).le _)) (sq_nonneg _)),
        riccatiQuadUpperConst_def]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hAinv (by linarith))
        hrpow (Real.rpow_nonneg (hu_pos τ hτ).le _) (by positivity)) (sq_nonneg _)).trans_eq
        (by rw [← hsq]; ring)
  rw [intervalIntegral.integral_const_mul] at hmono
  exact (mul_le_mul_of_nonneg_left (habs.trans hmono) (Real.exp_pos _).le).trans_eq (by ring)

private lemma riccati_abs_bound_along_curve {γ μ₀ Ca ε T x₀ sign : ℝ}
    {a u v : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ Φ A F : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hsol : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    (hsign : |sign| = 1) (hΦ_c : ContinuousOn Φ (Icc 0 T)) (hΦ0 : Φ 0 = x₀)
    (hA_on : ContinuousOn A (Icc 0 T))
    (hA_b : ∀ τ ∈ Icc 0 T, (dampingFactorBound γ Ca)⁻¹ * Real.exp (μ₀ * τ / 2) ≤ A τ ∧
      A τ ≤ dampingFactorBound γ Ca * Real.exp (μ₀ * τ / 2))
    (hF_c : ContinuousOn F (Icc 0 T)) (hF0_le : |F 0| ≤ 2 * (c1RealNorm ψ + 2 * c1RealNorm φ) * ε)
    (heq : ∀ t ∈ Icc 0 T, F t = F 0 + (1 / 2) * (∫ τ in (0 : ℝ)..t,
        derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ * thetaAux γ (u τ (Φ τ))) -
      (1 / 2) * (A t * a t (Φ t) * thetaAux γ (u t (Φ t)) - a 0 x₀ * thetaAux γ (u 0 x₀)) -
      (∫ τ in (0 : ℝ)..t, A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
        Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
        (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))) -
      ∫ τ in (0 : ℝ)..t, (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (F τ) ^ 2)
    (hdw_eq : 0 < T → ∀ τ ∈ Icc 0 T, derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ =
      A τ * (a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ +
        sign * (lagrangianSoundSpeed γ (u τ (Φ τ)) * deriv (fun z ↦ a τ z) (Φ τ))))
    (hdamp_int : ∀ t ∈ Icc 0 T, (∫ τ in (0 : ℝ)..t, (|a τ (Φ τ) - μ₀| +
      |derivWithin (fun r ↦ a r (Φ τ)) (Ici 0) τ| + |deriv (fun z ↦ a τ z) (Φ τ)|)) ≤ 5 * Ca)
    (hcond : (μ₀ / 2 = 0 ∧ 4 * riccatiQuadUpperConst γ Ca *
        (riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε) * T < 1) ∨
      (0 < μ₀ / 2 ∧ 4 * riccatiQuadUpperConst γ Ca *
        (riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε) < μ₀ / 2)) :
    ∀ t ∈ Icc 0 T, Real.exp (-(μ₀ / 2) * t) * |F t| <
      2 * (riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε) := by
  have hcl := hsol.isClassicalEulerDampedSolOn
  have hboot := bootstrap_estimates_global_slab hγ ha ha_nn hφ hψ hε0 hε hsol
  refine scalar_exp_quad_bootstrap hcl.nonneg
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hF_c.abs)
    (fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
    (mul_pos (riccatiPerturbLinConst_pos γ μ₀ Ca _ _) hε0)
    (riccatiQuadUpperConst_pos hγ Ca) (div_nonneg ha.mu0_nonneg two_pos.le) (fun t ht ↦ ?_) hcond
  set BA := dampingFactorBound γ Ca
  set CB := globalBootstrapConst γ Ca (c1RealNorm φ) (c1RealNorm ψ)
  set Cθ := max ((1 / 2 : ℝ) ^ (-(γ + 1) / 4)) ((2 : ℝ) ^ (-(γ + 1) / 4))
  have hμ₀ := ha.mu0_nonneg; have hCa := ha.ca_nonneg; have hBA_pos := dampingFactorBound_pos γ Ca
  have hCB_mono := globalBootstrapConst_linf_le_c1 γ Ca φ ψ
  have hCB_pos := globalBootstrapConst_pos γ Ca (c1RealNorm_nonneg φ) (c1RealNorm_nonneg ψ)
  have hCθ_pos : 0 < Cθ := (Real.rpow_pos_of_pos (by norm_num) _).trans_le (le_max_left _ _)
  have hEt_le1 : Real.exp (-(μ₀ / 2) * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht.1)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero]
    refine hF0_le.trans (mul_le_mul_of_nonneg_right ?_ hε0.le)
    have hge := riccatiPerturbLinConst_ge γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
    rw [max_eq_left (c1RealNorm_nonneg ψ), max_eq_left (c1RealNorm_nonneg φ)] at hge; linarith
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have huIcc : uIcc 0 t ⊆ Icc 0 T := by rw [uIcc_of_le ht.1]; exact hsub
  have ha_c1 := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1
  have hp_half : MapsTo (fun s ↦ (s, Φ s)) (Icc 0 T) (Ici 0 ×ˢ univ) := fun _ hs ↦ ⟨hs.1, trivial⟩
  have hp_slab : MapsTo (fun s : ℝ ↦ (s, Φ s)) (Icc 0 T) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hs ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hs
  have ha_on := ha_c1.continuousOn.comp (continuousOn_id.prodMk hΦ_c) hp_half
  have hat_on := (continuousOn_derivWithin_halfSpace_time' ha_c1).comp
    (continuousOn_id.prodMk hΦ_c) hp_half
  have hax_on := (continuousOn_deriv_halfSpace_space' ha_c1).comp
    (continuousOn_id.prodMk hΦ_c) hp_half
  let D : ℝ → ℝ := fun τ ↦
    |a τ (Φ τ) - μ₀| + |derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ| + |deriv (fun z ↦ a τ z) (Φ τ)|
  have hD_on : ContinuousOn D (Icc 0 T) :=
    ((ha_on.sub continuousOn_const).abs.add hat_on.abs).add hax_on.abs
  have hu_on := hcl.contDiffOn_u.continuousOn.comp (continuousOn_id.prodMk hΦ_c) hp_slab
  have hv_on := hcl.contDiffOn_v.continuousOn.comp (continuousOn_id.prodMk hΦ_c) hp_slab
  have hθ_on := (contDiffOn_thetaAux γ).continuousOn.comp hu_on fun τ hτ ↦ hcl.u_pos hτ (Φ τ)
  have hc_on := (contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_on
    fun τ hτ ↦ hcl.u_pos hτ (Φ τ)
  have hA_pos : ∀ τ ∈ Icc 0 T, 0 < A τ := fun τ hτ ↦
    lt_of_lt_of_le (mul_pos (inv_pos.mpr hBA_pos) (Real.exp_pos _)) (hA_b τ hτ).1
  have hθ_b : ∀ τ ∈ Icc 0 T, |thetaAux γ (u τ (Φ τ))| ≤ Cθ * CB * ε := fun τ hτ ↦
    (abs_thetaAux_le_mul_abs_sub_one_on_Icc (by norm_num) (by norm_num) (by norm_num)
      (hboot τ hτ (Φ τ)).2.2.1).trans ((mul_le_mul_of_nonneg_left
        ((hboot τ hτ (Φ τ)).2.2.2.1.trans (mul_le_mul_of_nonneg_right hCB_mono hε0.le))
        hCθ_pos.le).trans_eq (by ring))
  have hEA_le : ∀ τ ∈ Icc 0 t, Real.exp (-(μ₀ / 2) * t) * A τ ≤ BA := fun τ hτ ↦ by
    have hexp : Real.exp (-(μ₀ / 2) * t) * Real.exp (μ₀ * τ / 2) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith only [hμ₀, hτ.2])
    exact (mul_le_mul_of_nonneg_left (hA_b τ (hsub hτ)).2 (Real.exp_pos _).le).trans
      ((by ring : _ = BA * (Real.exp (-(μ₀ / 2) * t) * Real.exp (μ₀ * τ / 2))).trans_le
        ((mul_le_mul_of_nonneg_left hexp hBA_pos.le).trans_eq (mul_one _)))
  set x1 := (1 / 2) * (∫ τ in (0 : ℝ)..t,
    derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ * thetaAux γ (u τ (Φ τ)))
  set x2 := (1 / 2) * (A t * a t (Φ t) * thetaAux γ (u t (Φ t)) - a 0 x₀ * thetaAux γ (u 0 x₀))
  set x3 := ∫ τ in (0 : ℝ)..t, A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
    Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
    (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ)))
  set x4 := ∫ τ in (0 : ℝ)..t, (A τ)⁻¹ * ((γ + 1) / 4) * (u τ (Φ τ)) ^ ((γ - 3) / 4) * (F τ) ^ 2
  have hterm1 : Real.exp (-(μ₀ / 2) * t) * |x1| ≤
      BA * CB * Cθ * (μ₀ + (5 / 2) * Ca * (Ca + 2)) * ε := by
    dsimp only [x1]
    set g : ℝ → ℝ := fun τ ↦ a τ (Φ τ) ^ 2 / 2 + derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ +
      sign * (lagrangianSoundSpeed γ (u τ (Φ τ)) * deriv (fun z ↦ a τ z) (Φ τ))
    rw [show (∫ τ in (0 : ℝ)..t, derivWithin (fun s ↦ A s * a s (Φ s)) (Icc 0 T) τ *
        thetaAux γ (u τ (Φ τ))) = ∫ τ in (0 : ℝ)..t, A τ * g τ * thetaAux γ (u τ (Φ τ)) from
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le ht.1] at hτ; rw [hdw_eq (ht_pos.trans_le ht.2) τ (hsub hτ)]]
    exact (riccati_ibp_term_bound (g := g) ha ht.1 (by positivity : 0 ≤ Cθ * CB * ε) hsign
      (hD_on.mono hsub) (hθ_on.mono hsub)
      ((hA_on.mul ((((ha_on.pow 2).div_const 2).add hat_on).add
        ((hc_on.mul hax_on).const_mul sign))).mono hsub)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun τ hτ ↦ hA_pos τ (hsub hτ))
      (fun τ hτ ↦ (hA_b τ (hsub hτ)).2) (fun τ hτ ↦ hcl.u_pos (hsub hτ) (Φ τ))
      (fun τ hτ ↦ by
        have h := (hboot τ (hsub hτ) (Φ τ)).2.1; rwa [lagrangianSoundSpeed_one, mul_one] at h)
      (fun τ hτ ↦ hθ_b τ (hsub hτ)) (hdamp_int t ht)).trans_eq (by dsimp only [BA]; ring)
  have hterm2 : Real.exp (-(μ₀ / 2) * t) * |x2| ≤ BA * CB * Cθ * (μ₀ + Ca) * ε := by
    have hbt : Real.exp (-(μ₀ / 2) * t) * |A t * a t (Φ t) * thetaAux γ (u t (Φ t))| ≤
        BA * (μ₀ + Ca) * (Cθ * CB * ε) := by
      rw [abs_mul, abs_mul, abs_of_pos (hA_pos t ht), ← mul_assoc, ← mul_assoc]
      exact mul_le_mul (mul_le_mul (hEA_le t ⟨ht.1, le_rfl⟩)
        (abs_damping_le_of_isPerturbedDampingBound ha ht.1 (Φ t))
        (abs_nonneg _) hBA_pos.le) (hθ_b t ht) (abs_nonneg _) (by positivity)
    have hb0 : Real.exp (-(μ₀ / 2) * t) * |a 0 x₀ * thetaAux γ (u 0 x₀)| ≤
        BA * (μ₀ + Ca) * (Cθ * CB * ε) := by
      have hθ0 := hθ_b 0 ⟨le_rfl, hcl.nonneg⟩; rw [hΦ0] at hθ0; rw [abs_mul]
      exact (mul_le_mul (hEt_le1.trans (one_le_dampingFactorBound γ hCa))
        (mul_le_mul (abs_damping_le_of_isPerturbedDampingBound ha le_rfl x₀) hθ0 (abs_nonneg _)
          (by positivity)) (by positivity) hBA_pos.le).trans_eq (by ring)
    dsimp only [x2]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith only [abs_sub (A t * a t (Φ t) * thetaAux γ (u t (Φ t)))
      (a 0 x₀ * thetaAux γ (u 0 x₀)), hbt, hb0, Real.exp_pos (-(μ₀ / 2) * t)]
  have hterm3 : Real.exp (-(μ₀ / 2) * t) * |x3| ≤ 5 * Ca * BA * CB * ε := by
    have hrs_on : ContinuousOn (fun τ ↦ riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) +
        riemannS γ (u τ (Φ τ)) (v τ (Φ τ))) (Icc 0 T) := by
      rw [funext fun τ ↦ riemannR_add_riemannS γ (u τ (Φ τ)) (v τ (Φ τ))]; exact hv_on.const_mul 2
    have hf_on := ((hA_on.mul (hax_on.div_const 2)).mul
      (Real.continuous_sqrt.comp_continuousOn hc_on)).mul hrs_on
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (f := fun τ ↦ A τ * (deriv (fun z ↦ a τ z) (Φ τ) / 2) *
        Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) *
        (riemannR γ (u τ (Φ τ)) (v τ (Φ τ)) + riemannS γ (u τ (Φ τ)) (v τ (Φ τ))))
      (μ := volume) ht.1
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
      ((hf_on.abs.const_mul (Real.exp (-(μ₀ / 2) * t))).mono huIcc).intervalIntegrable
      ((hD_on.const_mul (BA * CB * ε)).mono huIcc).intervalIntegrable fun τ hτ ↦ by
        have hτT := hsub hτ; have hb := hboot τ hτT (Φ τ)
        have hsqrt2 : Real.sqrt (lagrangianSoundSpeed γ (u τ (Φ τ))) ≤ 2 := by
          have h := hb.2.1; rw [lagrangianSoundSpeed_one, mul_one] at h
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
        have hax_le : |deriv (fun z ↦ a τ z) (Φ τ) / 2| ≤ D τ / 2 := by
          rw [abs_div, abs_two]; dsimp only [D]
          linarith [abs_nonneg (a τ (Φ τ) - μ₀),
            abs_nonneg (derivWithin (fun s ↦ a s (Φ τ)) (Ici 0) τ)]
        have hrs_b := (abs_add_le _ _).trans
          (hb.2.2.2.2.2.trans (mul_le_mul_of_nonneg_right hCB_mono hε0.le))
        dsimp only [Pi.mul_apply, Pi.abs_apply, Function.comp_apply, id_eq]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hA_pos τ hτT),
          abs_of_nonneg (Real.sqrt_nonneg _), ← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact (mul_le_mul (mul_le_mul (mul_le_mul (hEA_le τ hτ) hax_le (abs_nonneg _) hBA_pos.le)
          hsqrt2 (Real.sqrt_nonneg _) (by positivity)) hrs_b (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    exact (mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le).trans
      (hmono.trans ((mul_le_mul_of_nonneg_left (hdamp_int t ht) (by positivity)).trans_eq
        (by ring)))
  have hterm4 := riccati_quad_term_bound (uΦ := fun τ ↦ u τ (Φ τ)) hγ ht.1 (hA_on.mono hsub)
    (hu_on.mono hsub) (hF_c.mono hsub) (fun τ hτ ↦ (hA_b τ (hsub hτ)).1)
    (fun τ hτ ↦ (hboot τ (hsub hτ) (Φ τ)).2.2.1)
  have hF_abs : |F t| ≤ |F 0| + |x1| + |x2| + |x3| + |x4| := by
    rw [heq t ht]; linarith [abs_sub (F 0 + x1 - x2 - x3) x4, abs_sub (F 0 + x1 - x2) x3,
      abs_sub (F 0 + x1) x2, abs_add_le (F 0) x1]
  have h0_term : Real.exp (-(μ₀ / 2) * t) * |F 0| ≤ 2 * (c1RealNorm ψ + 2 * c1RealNorm φ) * ε :=
    (mul_le_mul_of_nonneg_right hEt_le1 (abs_nonneg _)).trans ((one_mul _).trans_le hF0_le)
  have hlin_eq : 2 * (c1RealNorm ψ + 2 * c1RealNorm φ) * ε +
      BA * CB * Cθ * (μ₀ + (5 / 2) * Ca * (Ca + 2)) * ε +
      BA * CB * Cθ * (μ₀ + Ca) * ε + 5 * Ca * BA * CB * ε ≤
      riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε := by
    rw [riccatiPerturbLinConst_def, max_eq_left (c1RealNorm_nonneg ψ),
      max_eq_left (c1RealNorm_nonneg φ), max_eq_left hμ₀, max_eq_left hCa]
    dsimp only [BA, CB, Cθ]; linarith
  linarith only [mul_le_mul_of_nonneg_left hF_abs (Real.exp_pos (-(μ₀ / 2) * t)).le,
    h0_term, hterm1, hterm2, hterm3, hterm4, hlin_eq]

private lemma deriv_riemann_perturbedInit_abs {γ ε x₀ : ℝ} {φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hu_pos : 0 < perturbedInitU ε φ x₀)
    (hc_le : lagrangianSoundSpeed γ (perturbedInitU ε φ x₀) ≤ 2) :
    |Real.sqrt (lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)) *
        deriv (fun y ↦ riemannS γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y)) x₀| ≤
      2 * (c1RealNorm ψ + 2 * c1RealNorm φ) * ε ∧
    |Real.sqrt (lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)) *
        deriv (fun y ↦ riemannR γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y)) x₀| ≤
      2 * (c1RealNorm ψ + 2 * c1RealNorm φ) * ε := by
  have hd_u : HasDerivAt (perturbedInitU ε φ) (ε * deriv φ x₀) x₀ :=
    (funext (perturbedInitU_def ε φ)) ▸ ((hφ.differentiable x₀).hasDerivAt.const_mul ε).const_add 1
  have hd_v : HasDerivAt (perturbedInitV ε ψ) (ε * deriv ψ x₀) x₀ :=
    (funext (perturbedInitV_def ε ψ)) ▸ (hψ.differentiable x₀).hasDerivAt.const_mul ε
  have hd_η := (hasDerivAt_lagrangianEnthalpyAux hγ hu_pos).comp x₀ hd_u
  have hd_s := ((hd_v.add hd_η).sub_const (2 / (γ - 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ riemannS_def γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y))
  have hd_r := ((hd_v.sub hd_η).add_const (2 / (γ - 1))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ riemannR_def γ (perturbedInitU ε φ y) (perturbedInitV ε ψ y))
  set c0 := lagrangianSoundSpeed γ (perturbedInitU ε φ x₀)
  have hsqrt : Real.sqrt c0 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hsum : |ε * deriv ψ x₀| + |c0 * (ε * deriv φ x₀)| ≤
      (c1RealNorm ψ + 2 * c1RealNorm φ) * ε := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε0, abs_of_pos (lagrangianSoundSpeed_pos hu_pos)]
    linarith [mul_le_mul_of_nonneg_left (hψ.abs_deriv_le_c1RealNorm x₀) hε0.le,
      mul_le_mul hc_le (mul_le_mul_of_nonneg_left (hφ.abs_deriv_le_c1RealNorm x₀) hε0.le)
        (by positivity) zero_le_two]
  have hs1 : |ε * deriv ψ x₀ + -c0 * (ε * deriv φ x₀)| ≤
      (c1RealNorm ψ + 2 * c1RealNorm φ) * ε := by
    rw [neg_mul, ← sub_eq_add_neg]; exact (abs_sub _ _).trans hsum
  have hr1 : |ε * deriv ψ x₀ - -c0 * (ε * deriv φ x₀)| ≤
      (c1RealNorm ψ + 2 * c1RealNorm φ) * ε := by
    rw [neg_mul, sub_neg_eq_add]; exact (abs_add_le _ _).trans hsum
  rw [hd_s.deriv, hd_r.deriv, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact ⟨(mul_le_mul hsqrt hs1 (abs_nonneg _) zero_le_two).trans_eq (by ring),
    (mul_le_mul hsqrt hr1 (abs_nonneg _) zero_le_two).trans_eq (by ring)⟩

private lemma riemann_deriv_slab_bounds_of_quad_cond {γ μ₀ Ca ε T : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hsol : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v)
    (hcond : (μ₀ = 0 ∧ 4 * riccatiQuadUpperConst γ Ca *
        (riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε) * T < 1) ∨
      (0 < μ₀ ∧ 4 * riccatiQuadUpperConst γ Ca *
        (riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε) < μ₀ / 2)) :
    let CL := riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
    let CA := dampingFactorBound γ Ca
    let CB := globalBootstrapConst γ Ca (c1RealNorm φ) (c1RealNorm ψ)
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun y ↦ riemannR γ (u t y) (v t y)) x| ≤ 4 * CA * CL * ε ∧
      |deriv (fun y ↦ riemannS γ (u t y) (v t y)) x| ≤ 4 * CA * CL * ε ∧
      |deriv (fun y ↦ u t y) x| ≤ 8 * CA * CL * ε ∧ |deriv (fun y ↦ v t y) x| ≤ 4 * CA * CL * ε ∧
      (0 < T → |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ 4 * CA * CL * ε ∧
        |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ (8 * CA * CL + (μ₀ + Ca) * CB) * ε) := by
  intro CL CA CB
  have hcl := hsol.isClassicalEulerDampedSolOn; have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hcl.nonneg⟩
  have hboot := bootstrap_estimates_global_slab hγ ha ha_nn hφ hψ hε0 hε hsol
  have ha_on := (isBoundedC1HalfSpace_iff.mp ha.boundedC1HalfSpace).1.continuousOn
  have hbo1 : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      lagrangianSoundSpeed γ 1 / 4 ≤ lagrangianSoundSpeed γ (u σ y) ∧
      lagrangianSoundSpeed γ (u σ y) ≤ 4 * lagrangianSoundSpeed γ 1 := fun σ hσ y ↦ by
    have hb := hboot σ hσ y; have := lagrangianSoundSpeed_pos (γ := γ) one_pos
    exact ⟨by linarith [hb.1], by linarith [hb.2.1]⟩
  have hA_plus_b (x₀ : ℝ) : ∀ τ ∈ Icc 0 T,
      CA⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorPlus γ a u τ 0 x₀ ∧
        dampingFactorPlus γ a u τ 0 x₀ ≤ CA * Real.exp (μ₀ * τ / 2) := fun τ hτ ↦ by
    rw [show dampingFactorPlus γ a u τ 0 x₀ = dampingFactorPlus γ a u τ T (charCurvePlus γ u 0 x₀ T)
      by rw [dampingFactorPlus_def, dampingFactorPlus_def]; congr 1
         exact intervalIntegral.integral_congr fun σ hσ ↦ by
           rw [uIcc_of_le hτ.1] at hσ
           rw [charCurvePlus_comp hsol h0T ⟨hcl.nonneg, le_rfl⟩ ⟨hσ.1, hσ.2.trans hτ.2⟩ x₀]]
    exact dampingFactorPlus_bounds_of_isPerturbedDampingBound hγ ha hcl hbo1 hτ.1 hτ.2 le_rfl _
  have hA_minus_b (x₀ : ℝ) : ∀ τ ∈ Icc 0 T,
      CA⁻¹ * Real.exp (μ₀ * τ / 2) ≤ dampingFactorMinus γ a u τ 0 x₀ ∧
        dampingFactorMinus γ a u τ 0 x₀ ≤ CA * Real.exp (μ₀ * τ / 2) := fun τ hτ ↦ by
    rw [show dampingFactorMinus γ a u τ 0 x₀ =
        dampingFactorMinus γ a u τ T (charCurveMinus γ u 0 x₀ T)
      by rw [dampingFactorMinus_def, dampingFactorMinus_def]; congr 1
         exact intervalIntegral.integral_congr fun σ hσ ↦ by
           rw [uIcc_of_le hτ.1] at hσ
           rw [charCurveMinus_comp hsol h0T ⟨hcl.nonneg, le_rfl⟩ ⟨hσ.1, hσ.2.trans hτ.2⟩ x₀]]
    exact dampingFactorMinus_bounds_of_isPerturbedDampingBound hγ ha hcl hbo1 hτ.1 hτ.2 le_rfl _
  have hcond' : (μ₀ / 2 = 0 ∧ 4 * riccatiQuadUpperConst γ Ca * (CL * ε) * T < 1) ∨
      (0 < μ₀ / 2 ∧ 4 * riccatiQuadUpperConst γ Ca * (CL * ε) < μ₀ / 2) :=
    hcond.imp (fun ⟨h0, h1⟩ ↦ ⟨by linarith, h1⟩) (fun ⟨hpos, h1⟩ ↦ ⟨half_pos hpos, h1⟩)
  have hhc0 (x₀ : ℝ) : lagrangianSoundSpeed γ (perturbedInitU ε φ x₀) ≤ 2 := by
    have h := (hboot 0 h0T x₀).2.1; rwa [hcl.init_u x₀, lagrangianSoundSpeed_one, mul_one] at h
  have hQ_bound (x₀ : ℝ) := riccati_abs_bound_along_curve (sign := 1) hγ ha ha_nn hφ hψ hε0 hε hsol
    abs_one (continuousOn_charCurvePlus hsol h0T x₀) (charCurvePlus_self γ u le_rfl x₀)
    (fun s hs ↦ (hasDerivWithinAt_dampingFactorPlus hsol ha_on h0T hs x₀).continuousWithinAt)
    (hA_plus_b x₀) (continuousOn_riccatiQ hγ hsol ha_on x₀)
    (by rw [riccatiQ_zero, funext hcl.init_u, funext hcl.init_v]
        exact (deriv_riemann_perturbedInit_abs hγ hφ hψ hε0
          (hcl.init_u x₀ ▸ hcl.u_pos h0T x₀) (hhc0 x₀)).1)
    (fun t ht ↦ riccatiQ_eq hγ hsol ha.boundedC1HalfSpace ht x₀)
    (fun hT τ hτ ↦ by
      rw [derivWithin_dampingFactorPlus_mul_damping hsol ha.boundedC1HalfSpace hT hτ x₀, one_mul])
    (fun t ht ↦ by
      have h := integral_perturbed_damping_derivs_charCurvePlus_le (x₀ := x₀) ha hsol
        (fun σ hσ ↦ (hbo1 σ hσ _).1) ht
      rw [lagrangianSoundSpeed_one] at h; exact h.trans_eq (by ring)) hcond'
  have hY_bound (x₀ : ℝ) := riccati_abs_bound_along_curve (sign := -1) hγ ha ha_nn hφ hψ hε0 hε hsol
    (by norm_num) (continuousOn_charCurveMinus hsol h0T x₀) (charCurveMinus_self γ u le_rfl x₀)
    (fun s hs ↦ (hasDerivWithinAt_dampingFactorMinus hsol ha_on h0T hs x₀).continuousWithinAt)
    (hA_minus_b x₀) (continuousOn_riccatiY hγ hsol ha_on x₀)
    (by rw [riccatiY_zero, funext hcl.init_u, funext hcl.init_v]
        exact (deriv_riemann_perturbedInit_abs hγ hφ hψ hε0
          (hcl.init_u x₀ ▸ hcl.u_pos h0T x₀) (hhc0 x₀)).2)
    (fun t ht ↦ riccatiY_eq hγ hsol ha.boundedC1HalfSpace ht x₀)
    (fun hT τ hτ ↦ by
      rw [derivWithin_dampingFactorMinus_mul_damping hsol ha.boundedC1HalfSpace hT hτ x₀]; ring)
    (fun t ht ↦ by
      have h := integral_perturbed_damping_derivs_charCurveMinus_le (x₀ := x₀) ha hsol
        (fun σ hσ ↦ (hbo1 σ hσ _).1) ht
      rw [lagrangianSoundSpeed_one] at h; exact h.trans_eq (by ring)) hcond'
  intro t ht x; have hb := hboot t ht x
  set dr := deriv (fun y ↦ riemannR γ (u t y) (v t y)) x
  set ds := deriv (fun y ↦ riemannS γ (u t y) (v t y)) x
  have hc_lo : (1 / 2 : ℝ) ≤ lagrangianSoundSpeed γ (u t x) := by
    have h := hb.1; rwa [lagrangianSoundSpeed_one] at h
  have hc_hi : lagrangianSoundSpeed γ (u t x) ≤ 2 := by
    have h := hb.2.1; rwa [lagrangianSoundSpeed_one, mul_one] at h
  have hsqrt_lo : (1 / 2 : ℝ) ≤ Real.sqrt (lagrangianSoundSpeed γ (u t x)) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hCA_pos := dampingFactorBound_pos γ Ca
  have hCL_pos := riccatiPerturbLinConst_pos γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
  have hCACL_nn : 0 ≤ CA * CL * ε := by positivity
  have hextract {A_val d_val : ℝ} (hA_lo : CA⁻¹ * Real.exp (μ₀ * t / 2) ≤ A_val)
      (hbd : Real.exp (-(μ₀ / 2) * t) *
        (A_val * Real.sqrt (lagrangianSoundSpeed γ (u t x)) * |d_val|) ≤ 2 * (CL * ε)) :
      |d_val| ≤ 4 * CA * CL * ε := by
    have hEA_lo : CA⁻¹ ≤ Real.exp (-(μ₀ / 2) * t) * A_val :=
      (by rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add,
        show -(μ₀ / 2) * t + μ₀ * t / 2 = 0 by ring, Real.exp_zero, mul_one] :
        CA⁻¹ = Real.exp (-(μ₀ / 2) * t) * (CA⁻¹ * Real.exp (μ₀ * t / 2))).trans_le
        (mul_le_mul_of_nonneg_left hA_lo (Real.exp_pos _).le)
    have hprod_lo : (CA⁻¹ * (1 / 2)) * |d_val| ≤ 2 * (CL * ε) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul hEA_lo hsqrt_lo (by norm_num)
        ((inv_nonneg.mpr hCA_pos.le).trans hEA_lo)) (abs_nonneg _)).trans
          ((by ring : _ = Real.exp (-(μ₀ / 2) * t) *
            (A_val * Real.sqrt (lagrangianSoundSpeed γ (u t x)) * |d_val|)).trans_le hbd)
    exact (by dsimp only [CA]; field_simp [hCA_pos.ne'] :
      |d_val| = (2 * CA) * ((CA⁻¹ * (1 / 2)) * |d_val|)).trans_le
      ((mul_le_mul_of_nonneg_left hprod_lo (by linarith : (0 : ℝ) ≤ 2 * CA)).trans_eq (by ring))
  have hrx : |dr| ≤ 4 * CA * CL * ε := by
    let x₀ := charCurveMinus γ u t x 0; have hY := (hY_bound x₀ t ht).le
    rw [riccatiY_def, show charCurveMinus γ u 0 x₀ t = x by
        dsimp only [x₀]; rw [charCurveMinus_comp hsol ht h0T ht x, charCurveMinus_self γ u ht.1 x],
      abs_mul, abs_mul, abs_of_pos (dampingFactorMinus_pos γ a u t 0 x₀),
      abs_of_nonneg (Real.sqrt_nonneg _)] at hY
    exact hextract (hA_minus_b x₀ t ht).1 hY
  have hsx : |ds| ≤ 4 * CA * CL * ε := by
    let x₀ := charCurvePlus γ u t x 0; have hQ := (hQ_bound x₀ t ht).le
    rw [riccatiQ_def, show charCurvePlus γ u 0 x₀ t = x by
        dsimp only [x₀]; rw [charCurvePlus_comp hsol ht h0T ht x, charCurvePlus_self γ u ht.1 x],
      abs_mul, abs_mul, abs_of_pos (dampingFactorPlus_pos γ a u t 0 x₀),
      abs_of_nonneg (Real.sqrt_nonneg _)] at hQ
    exact hextract (hA_plus_b x₀ t ht).1 hQ
  have hdiff : |dr - ds| ≤ 8 * CA * CL * ε := (abs_sub _ _).trans (by linarith)
  have huv_x : |deriv (fun y ↦ u t y) x| ≤ 8 * CA * CL * ε ∧
      |deriv (fun y ↦ v t y) x| ≤ 4 * CA * CL * ε := by
    rcases eq_or_lt_of_le hcl.nonneg with rfl | hT_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      have hCL_ge := riccatiPerturbLinConst_ge γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
      rw [max_eq_left (c1RealNorm_nonneg ψ), max_eq_left (c1RealNorm_nonneg φ)] at hCL_ge
      have hdu : HasDerivAt (fun y ↦ u 0 y) (ε * deriv φ x) x :=
        (funext fun y ↦ (hcl.init_u y).trans (perturbedInitU_def ε φ y)).symm ▸
          ((hφ.differentiable x).hasDerivAt.const_mul ε).const_add 1
      have hdv : HasDerivAt (fun y ↦ v 0 y) (ε * deriv ψ x) x :=
        (funext fun y ↦ (hcl.init_v y).trans (perturbedInitV_def ε ψ y)).symm ▸
          (hψ.differentiable x).hasDerivAt.const_mul ε
      rw [hdu.deriv, hdv.deriv, abs_mul, abs_mul, abs_of_pos hε0]
      have hCL_le := le_mul_of_one_le_left hCL_pos.le (one_le_dampingFactorBound γ ha.ca_nonneg)
      exact ⟨by nlinarith [hφ.abs_deriv_le_c1RealNorm x, c1RealNorm_nonneg φ, c1RealNorm_nonneg ψ],
        by nlinarith [hψ.abs_deriv_le_c1RealNorm x, c1RealNorm_nonneg φ, c1RealNorm_nonneg ψ]⟩
    · refine ⟨?_, by rw [deriv_v_space_eq_add_div hγ hcl hT_pos ht x, abs_div, abs_two]
                     linarith [abs_add_le dr ds]⟩
      rw [deriv_u_space_eq_sub_div_soundSpeed hγ hcl hT_pos ht x, abs_div,
        abs_of_pos (by linarith : 0 < 2 * lagrangianSoundSpeed γ (u t x))]
      exact (div_le_iff₀ (by linarith)).mpr (by nlinarith [hc_lo, hCACL_nn])
  refine ⟨hrx, hsx, huv_x.1, huv_x.2, fun hT_pos ↦ ⟨by
      rw [derivWithin_u_time_eq_add_div hγ hcl hT_pos ht x, abs_div, abs_two]
      linarith [abs_add_le dr ds], ?_⟩⟩
  rw [derivWithin_v_time_eq_riemann hγ hcl hT_pos ht x]
  have h1 : |lagrangianSoundSpeed γ (u t x) * (dr - ds) / 2| ≤ 8 * CA * CL * ε := by
    rw [abs_div, abs_two, abs_mul, abs_of_pos (lagrangianSoundSpeed_pos (hcl.u_pos ht x))]
    nlinarith [hc_hi, hCACL_nn, abs_nonneg (dr - ds)]
  have h2 : |a t x * v t x| ≤ (μ₀ + Ca) * CB * ε := by
    rw [abs_mul]; exact (mul_le_mul (abs_damping_le_of_isPerturbedDampingBound ha ht.1 x)
      (hb.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (globalBootstrapConst_linf_le_c1 γ Ca φ ψ)
        hε0.le)) (abs_nonneg _) (add_nonneg ha.mu0_nonneg ha.ca_nonneg)).trans_eq (by ring)
  exact (abs_sub _ _).trans (by linarith)

/-! ### 3. Section 5 Lifespan Lower Bound and Complete Theorem 1.1 -/

/-- Explicit positive constant $C'$ in the Section 5 lifespan lower bound (`main.tex:169, 1488`). -/
def lifespanLowerConst (γ Ca normPhiC1 normPsiC1 : ℝ) : ℝ :=
  1 / (4 * riccatiQuadUpperConst γ Ca * riccatiPerturbLinConst γ 0 Ca normPhiC1 normPsiC1)

/-- Defining equation for `lifespanLowerConst`. -/
theorem lifespanLowerConst_def (γ Ca normPhiC1 normPsiC1 : ℝ) :
    lifespanLowerConst γ Ca normPhiC1 normPsiC1 =
      1 / (4 * riccatiQuadUpperConst γ Ca *
        riccatiPerturbLinConst γ 0 Ca normPhiC1 normPsiC1) := by rfl

/-- Strict positivity of `lifespanLowerConst` for all $\gamma > 1$. -/
theorem lifespanLowerConst_pos {γ : ℝ} (hγ : 1 < γ) (Ca normPhiC1 normPsiC1 : ℝ) :
    0 < lifespanLowerConst γ Ca normPhiC1 normPsiC1 :=
  div_pos one_pos (mul_pos (mul_pos (by norm_num) (riccatiQuadUpperConst_pos hγ Ca))
    (riccatiPerturbLinConst_pos γ 0 Ca normPhiC1 normPsiC1))

private lemma isBoundedC1Real_const_add_mul (c ε : ℝ) {f : ℝ → ℝ} (hf : IsBoundedC1Real f) :
    IsBoundedC1Real (fun x ↦ c + ε * f x) := by
  obtain ⟨hcd, M, _, hM⟩ := isBoundedC1Real_iff.mp hf
  refine isBoundedC1Real_iff.mpr ⟨contDiff_const.add (contDiff_const.mul hcd), |c| + |ε| * M,
    by positivity, fun x ↦ ⟨(abs_add_le _ _).trans ?_, ?_⟩⟩
  · rw [abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hM x).1 (abs_nonneg _))
  · rw [(((hf.differentiable x).hasDerivAt.const_mul ε).const_add c).deriv, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hM x).2 (abs_nonneg _)).trans
      (le_add_of_nonneg_left (abs_nonneg _))

private lemma isBoundedC1Real_perturbedInit (ε : ℝ) {φ ψ : ℝ → ℝ} (hφ : IsBoundedC1Real φ)
    (hψ : IsBoundedC1Real ψ) :
    IsBoundedC1Real (perturbedInitU ε φ) ∧ IsBoundedC1Real (perturbedInitV ε ψ) :=
  ⟨(funext (perturbedInitU_def ε φ)).symm ▸ isBoundedC1Real_const_add_mul 1 ε hφ,
   (funext fun x ↦ (perturbedInitV_def ε ψ x).trans (zero_add _).symm).symm ▸
     isBoundedC1Real_const_add_mul 0 ε hψ⟩

private lemma perturbedInitU_sep_of_globalBootstrapEps0 {γ Ca ε : ℝ} {φ ψ : ℝ → ℝ} (hγ : 1 < γ)
    (hCa : 0 ≤ Ca) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ)) :
    ∃ δ₀ > 0, ∀ x : ℝ, δ₀ ≤ perturbedInitU ε φ x := by
  have hε_init : ε ≤ initPerturbEps0 γ (linfRealNorm φ) (linfRealNorm ψ) := by
    rw [globalBootstrapEps0_def, bootstrapEps0_def] at hε; rw [initPerturbEps0_def]
    have hC1 := one_le_riemannBoundConst γ hCa
    have hI := initRiemannConst_pos γ (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)
    exact hε.trans (min_le_min_left _ (div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le hI
      (by nlinarith)))
  exact ⟨1 / 2, by norm_num, fun x ↦
    (perturbedInitU_bounds_of_le_initPerturbEps0 hγ hφ hψ hε0 hε_init x).1⟩

private lemma false_of_eulerMaxLifespan_lt_top_of_uniform_slab_bounds {γ μ₀ Ca ε M : ℝ}
    {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca)
    (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ))
    (hfin : eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤)
    (hder_bd : let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
      let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
      ∀ S : ℝ, 0 < S → S < (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal →
        IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) S u v →
        ∀ t ∈ Ico 0 S, ∀ x : ℝ, |derivWithin (fun τ ↦ u τ x) (Icc 0 S) t| ≤ M ∧
          |derivWithin (fun τ ↦ v τ x) (Icc 0 S) t| ≤ M ∧
          |deriv (fun y ↦ u t y) x| ≤ M ∧ |deriv (fun y ↦ v t y) x| ≤ M) : False := by
  have ⟨δ₀, hδ₀, hlo⟩ := perturbedInitU_sep_of_globalBootstrapEps0 hγ ha.ca_nonneg hφ hψ hε0 hε
  obtain ⟨hu₀_c1, hv₀_c1⟩ := isBoundedC1Real_perturbedInit ε hφ hψ
  have hpos := eulerMaxLifespan_pos hγ ha.boundedC1HalfSpace hu₀_c1 hv₀_c1 ⟨δ₀, hδ₀, hlo⟩
  set Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
  let Btot : ℝ≥0∞ := ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal ((2 : ℝ) ^ (γ + 1))
  obtain ⟨t, ht, hgt⟩ := (eulerMaxLifespan_lt_top_blowup_alternative hγ ha.boundedC1HalfSpace
    hu₀_c1 hv₀_c1 ⟨δ₀, hδ₀, hlo⟩ hfin).2 Btot (by simp [Btot])
  set S : ℝ := (t + Tstar) / 2
  have htS : t < S := by dsimp [S]; linarith [ht.2]
  have hS_lt : S < Tstar := by dsimp [S]; linarith [ht.2]
  have hsolS := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha.boundedC1HalfSpace
    (fun x ↦ hδ₀.trans_le (hlo x)) (ht.1.trans_lt htS).le
    ((lt_toReal_eulerMaxLifespan_iff hpos hfin S).mp hS_lt)).1
  have hboot := bootstrap_estimates_global_slab hγ ha ha_nn hφ hψ hε0 hε hsolS t ⟨ht.1, htS.le⟩
  refine (hgt.trans_le ?_).false; rw [eulerTotalNormAt_def]
  refine add_le_add (eulerDerivNormAt_le_of_bounds fun x _ ↦ ?_) (linfENNNormOn_le_iff.mpr fun x _ ↦
    ENNReal.ofReal_le_ofReal (abs_deriv_lagrangianPressure_le_of_mem_Icc hγ (hboot x).2.2.1))
  obtain ⟨hu_eq, hv_eq⟩ := eulerMaxSol_derivWithin_Ici_eq_Icc_of_lt γ a
    (perturbedInitU ε φ) (perturbedInitV ε ψ) htS x
  rw [hu_eq, hv_eq]; exact hder_bd S (ht.1.trans_lt htS) hS_lt hsolS t ⟨ht.1, htS⟩ x

/-- **Section 5 Lifespan Lower Bound** (`main.tex:169, 1477–1489`): for every $\gamma > 1$,
$\mu_0 = 0$, $a \ge 0$, $\varphi, \psi \in C^1_b(\mathbb{R})$, and
$0 < \varepsilon \le \mathrm{globalBootstrapEps0}$, one has $C' \varepsilon^{-1} \le T^*$. -/
theorem lifespan_lower_bound_of_nonneg_damping {γ Ca ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (ha : IsPerturbedDampingBound 0 a a₁ a₂ Ca)
    (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hε0 : 0 < ε) (hε : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ)) :
    ENNReal.ofReal (lifespanLowerConst γ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε⁻¹) ≤
      eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) := by
  by_contra hlt; push Not at hlt; have hfin := hlt.trans ENNReal.ofReal_lt_top
  have hTstar_lt : (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal <
      lifespanLowerConst γ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε⁻¹ := by
    rw [← ENNReal.ofReal_toReal hfin.ne] at hlt
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (lifespanLowerConst_pos hγ Ca _ _)
      (inv_pos.mpr hε0))).mp hlt
  let CL := riccatiPerturbLinConst γ 0 Ca (c1RealNorm φ) (c1RealNorm ψ)
  let CA := dampingFactorBound γ Ca; let CB :=
    globalBootstrapConst γ Ca (c1RealNorm φ) (c1RealNorm ψ)
  refine false_of_eulerMaxLifespan_lt_top_of_uniform_slab_bounds
    (M := (8 * CA * CL + (0 + Ca) * CB) * ε) hγ ha ha_nn hφ hψ hε0 hε hfin
    fun S hS_pos hS_lt hsolS t ht x ↦ ?_
  have h4S : 4 * riccatiQuadUpperConst γ Ca * (CL * ε) * S < 1 := by
    have hKpos : 0 < 4 * riccatiQuadUpperConst γ Ca * (CL * ε) :=
      mul_pos (mul_pos (by norm_num) (riccatiQuadUpperConst_pos hγ Ca))
        (mul_pos (riccatiPerturbLinConst_pos γ 0 Ca _ _) hε0)
    have h1 : 4 * riccatiQuadUpperConst γ Ca * (CL * ε) *
        (lifespanLowerConst γ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε⁻¹) = 1 := by
      dsimp only [CL]; rw [lifespanLowerConst_def]
      field_simp [(riccatiQuadUpperConst_pos hγ Ca).ne',
        (riccatiPerturbLinConst_pos γ 0 Ca (c1RealNorm φ) (c1RealNorm ψ)).ne', hε0.ne']
    linarith [mul_lt_mul_of_pos_left (hS_lt.trans hTstar_lt) hKpos]
  obtain ⟨_, _, hux, hvx, ht_b⟩ := riemann_deriv_slab_bounds_of_quad_cond hγ ha ha_nn hφ hψ hε0 hε
    hsolS (Or.inl ⟨rfl, h4S⟩) t ⟨ht.1, ht.2.le⟩ x
  obtain ⟨hut, hvt⟩ := ht_b hS_pos
  have hCB_nn := mul_nonneg (mul_nonneg (by linarith [ha.ca_nonneg] : 0 ≤ 0 + Ca)
    (globalBootstrapConst_pos γ Ca (c1RealNorm_nonneg φ) (c1RealNorm_nonneg ψ)).le) hε0.le
  have hCACL_nn : 0 ≤ CA * CL * ε := mul_nonneg (mul_nonneg (dampingFactorBound_pos γ Ca).le
    (riccatiPerturbLinConst_pos γ 0 Ca _ _).le) hε0.le
  exact ⟨by linarith, hvt, by linarith, by linarith⟩

/-- **Theorem 1.1 (spatial-derivative `limsup = ∞` blow-up under $a \ge 0$)** (`main.tex:173`,
`1490–1492`): for $\gamma > 1$, $\mu_0 = 0$, $a \ge 0$, small $\varepsilon$, $\psi_x(x_0) \le -K$,
$T^* < \infty$ and $\limsup_{t \uparrow T^*} \|(u_x, v_x)(t)\|_\infty = \infty$. -/
theorem main_blowup_deriv_space_limsup {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsPerturbedDampingBound 0 a a₁ a₂ Ca)
    (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K) (hψx : deriv ψ x₀ ≤ -K)
    (hε0 : 0 < ε) (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤ ∧
      Filter.limsup (fun t ↦ pairLinfENNNormOn univ
        (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x)) (𝓝[<] Tstar) = ⊤ ∧
      ∀ M : ℝ, ∀ t₀ < Tstar, ∃ t ∈ Ico t₀ Tstar, ∃ x : ℝ,
        M ≤ max |deriv (fun y ↦ u t y) x| |deriv (fun y ↦ v t y) x| := by
  intro u v Tstar; have ha_sep := isPerturbedDampingBound_zero_iff.mp ha
  have hfin := (main_blowup_lifespan_le hγ ha_sep hφ hψ hK hψx hε0 hε).1
  have htot := main_blowup_totalNorm_limsup hγ ha_sep hφ hψ hK hψx hε0 hε
  have hε_boot : ε ≤ globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ) :=
    (hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)).trans_eq (globalBootstrapEps0_def ..).symm
  have ⟨δ₀, hδ₀, hlo⟩ := perturbedInitU_sep_of_globalBootstrapEps0 hγ ha.ca_nonneg hφ hψ hε0 hε_boot
  obtain ⟨hu₀_c1, hv₀_c1⟩ := isBoundedC1Real_perturbedInit ε hφ hψ
  have hpos := eulerMaxLifespan_pos hγ ha.boundedC1HalfSpace hu₀_c1 hv₀_c1 ⟨δ₀, hδ₀, hlo⟩
  have hlimsup : Filter.limsup (fun t ↦ pairLinfENNNormOn univ
      (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x)) (𝓝[<] Tstar) = ⊤ := by
    by_contra hne
    have hlt : Filter.limsup (fun t ↦ pairLinfENNNormOn univ
        (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x)) (𝓝[<] Tstar) < ⊤ :=
      lt_top_iff_ne_top.mpr hne
    rw [Filter.limsup_eq, sInf_lt_iff] at hlt
    obtain ⟨B, hB_ev, hB_top⟩ := hlt
    set b := B.toReal
    let M : ℝ := (2 : ℝ) ^ (γ + 1) * b +
      Ca * (globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) * ε)
    have hM_ge_b : b ≤ M := by
      have := Real.one_le_rpow one_le_two (by linarith : (0 : ℝ) ≤ γ + 1)
      have := mul_nonneg ha.ca_nonneg (mul_nonneg (globalBootstrapConst_pos γ Ca
        (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)).le hε0.le)
      dsimp only [M]; nlinarith [ENNReal.toReal_nonneg (a := B)]
    let Btot : ℝ≥0∞ := ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal ((2 : ℝ) ^ (γ + 1))
    have hle_tot : Filter.limsup (eulerTotalNormAt γ u v) (𝓝[<] Tstar) ≤ Btot := by
      rw [Filter.limsup_eq]; refine sInf_le ?_
      filter_upwards [hB_ev, mem_nhdsLT_iff_exists_Ioo_subset.mpr
        ⟨0, ENNReal.toReal_pos hpos.ne' hfin.ne, Ioo_subset_Ico_self⟩] with t htB htIco
      set S : ℝ := (t + Tstar) / 2; have htS : t < S := by dsimp [S]; linarith [htIco.2]
      have hS_pos : 0 < S := htIco.1.trans_lt htS
      have hsolS := (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha.boundedC1HalfSpace
        (fun x ↦ hδ₀.trans_le (hlo x)) hS_pos.le ((lt_toReal_eulerMaxLifespan_iff hpos hfin S).mp
          (by dsimp [S]; linarith [htIco.2]))).1
      have hboot := bootstrap_estimates_global_slab hγ ha ha_nn hφ hψ hε0 hε_boot hsolS t
        ⟨htIco.1, htS.le⟩
      rw [eulerTotalNormAt_def]
      refine add_le_add (eulerDerivNormAt_le_of_bounds fun x _ ↦ ?_) (linfENNNormOn_le_iff.mpr
        fun x _ ↦ ENNReal.ofReal_le_ofReal (abs_deriv_lagrangianPressure_le_of_mem_Icc hγ
          (hboot x).2.2.1))
      have hsp := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp (((le_pairLinfENNNormOn
        _ _ (mem_univ x)).trans htB).trans_eq (ENNReal.ofReal_toReal hB_top.ne).symm)
      have hux := (le_max_left _ _).trans hsp; have hvx := (le_max_right _ _).trans hsp
      obtain ⟨hu_eq, hv_eq⟩ := eulerMaxSol_derivWithin_Ici_eq_Icc_of_lt γ a
        (perturbedInitU ε φ) (perturbedInitV ε ψ) htS x
      obtain ⟨hpde1, hpde2⟩ :=
        hsolS.isClassicalEulerDampedSolOn.pde_of_pos hS_pos ⟨htIco.1, htS.le⟩ x
      refine ⟨by rw [hu_eq, show derivWithin (fun τ ↦ u τ x) (Icc 0 S) t = deriv (fun y ↦ v t y) x
            by linarith]; exact hvx.trans hM_ge_b, ?_, hux.trans hM_ge_b, hvx.trans hM_ge_b⟩
      rw [hv_eq, show derivWithin (fun τ ↦ v τ x) (Icc 0 S) t =
        -(deriv (lagrangianPressure γ) (u t x) * deriv (fun y ↦ u t y) x) - a t x * v t x by
          linarith]
      refine (abs_sub _ _).trans ?_; rw [abs_neg, abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (abs_deriv_lagrangianPressure_le_of_mem_Icc hγ (hboot x).2.2.1)
          hux (abs_nonneg _) (by positivity))
        (mul_le_mul (abs_damping_le_of_isSeparatedDampingBound ha_sep htIco.1 x)
          (hboot x).2.2.2.2.1 (abs_nonneg _) ha.ca_nonneg)
    rw [htot] at hle_tot; exact ((by simp [Btot] : Btot < ⊤).trans_le hle_tot).false
  refine ⟨hfin, hlimsup, fun M t₀ ht₀ ↦ ?_⟩
  by_contra hno; push Not at hno
  have hle : Filter.limsup (fun t ↦ pairLinfENNNormOn univ (fun x ↦ deriv (fun y ↦ u t y) x)
      (fun x ↦ deriv (fun y ↦ v t y) x)) (𝓝[<] Tstar) ≤ ENNReal.ofReal M := by
    rw [Filter.limsup_eq]; refine sInf_le ?_
    filter_upwards [mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨t₀, ht₀, Ioo_subset_Ico_self⟩] with t ht
    exact pairLinfENNNormOn_le_iff.mpr fun x _ ↦ ENNReal.ofReal_le_ofReal (hno t ht x).le
  rw [hlimsup] at hle; exact (ENNReal.ofReal_lt_top.trans_le hle).false

/-- **Complete Theorem 1.1 (`\label{main5}`, `v2`)** (`main.tex:156–175`): finite lifespan
$T^* \le C \varepsilon^{-1}$ and total-norm blow-up for all $\gamma > 1$, $\mu_0 = 0$; under
$a \ge 0$ (`\eqref{asg-d}`), two-sided lifespan $C' \varepsilon^{-1} \le T^* \le C \varepsilon^{-1}$
and spatial-derivative `limsup = ∞` blow-up. -/
theorem main_blowup_v2_complete {γ Ca ε K x₀ : ℝ} {a : ℝ → ℝ → ℝ} {a₁ a₂ φ ψ : ℝ → ℝ}
    (hγ : 1 < γ) (ha : IsPerturbedDampingBound 0 a a₁ a₂ Ca)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ)
    (hK : blowUpThreshold γ Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K) (hψx : deriv ψ x₀ ≤ -K)
    (hε0 : 0 < ε) (hε : ε ≤ blowUpEps0 γ Ca (c1RealNorm φ) (linfRealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let Tstar := (eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
    eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤ ∧
      Tstar ≤ blowUpLifespanConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ ∧
      Filter.limsup (eulerTotalNormAt γ u v) (𝓝[<] Tstar) = ⊤ ∧
      ((∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) →
        lifespanLowerConst γ Ca (c1RealNorm φ) (c1RealNorm ψ) * ε⁻¹ ≤ Tstar ∧
        Tstar ≤ blowUpLifespanConst γ Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ ∧
        Filter.limsup (fun t ↦ pairLinfENNNormOn univ
          (fun x ↦ deriv (fun y ↦ u t y) x) (fun x ↦ deriv (fun y ↦ v t y) x)) (𝓝[<] Tstar) =
            ⊤) := by
  intro u v Tstar; have ha_sep := isPerturbedDampingBound_zero_iff.mp ha
  have hlife := main_blowup_lifespan_le hγ ha_sep hφ hψ hK hψx hε0 hε
  refine ⟨hlife.1, hlife.2, main_blowup_totalNorm_limsup hγ ha_sep hφ hψ hK hψx hε0 hε,
    fun ha_nn ↦ ⟨(ENNReal.ofReal_le_iff_le_toReal hlife.1.ne).mp
      (lifespan_lower_bound_of_nonneg_damping hγ ha ha_nn hφ hψ hε0
        ((hε.trans (blowUpEps0_le_bootstrapEps0 hγ Ca φ ψ)).trans_eq
          (globalBootstrapEps0_def ..).symm)),
      hlife.2, (main_blowup_deriv_space_limsup hγ ha ha_nn hφ hψ hK hψx hε0 hε).2.1⟩⟩

/-! ### 4. Section 6 Lemma 6.1 and Theorem 1.2 -/

/-- Smallness threshold $\varepsilon_1 > 0$ for global existence under $\mu_0 > 0$. -/
def globalExistEps0 (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) : ℝ :=
  min (globalBootstrapEps0 γ Ca (max normPhiC1 0) (max normPsiC1 0))
    (μ₀ / (16 * riccatiQuadUpperConst γ Ca * riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1))

/-- Uniform $O(\varepsilon)$ amplitude constant $C > 0$ for Lemma 6.1 and Theorem 1.2. -/
def globalExistConst (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) : ℝ :=
  ((max γ 1 + 1) * (2 : ℝ) ^ (max γ 1 + 2) + max μ₀ 0 + max Ca 0 + 1) *
      globalBootstrapConst γ Ca (max normPhiC1 0) (max normPsiC1 0) +
    8 * dampingFactorBound γ Ca * riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1

/-- Defining equation for `globalExistEps0`. -/
theorem globalExistEps0_def (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) :
    globalExistEps0 γ μ₀ Ca normPhiC1 normPsiC1 =
      min (globalBootstrapEps0 γ Ca (max normPhiC1 0) (max normPsiC1 0))
        (μ₀ / (16 * riccatiQuadUpperConst γ Ca *
          riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1)) := by rfl

/-- Defining equation for `globalExistConst`. -/
theorem globalExistConst_def (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) :
    globalExistConst γ μ₀ Ca normPhiC1 normPsiC1 =
      ((max γ 1 + 1) * (2 : ℝ) ^ (max γ 1 + 2) + max μ₀ 0 + max Ca 0 + 1) *
          globalBootstrapConst γ Ca (max normPhiC1 0) (max normPsiC1 0) +
        8 * dampingFactorBound γ Ca * riccatiPerturbLinConst γ μ₀ Ca normPhiC1 normPsiC1 := by rfl

/-- Strict positivity of `globalExistEps0` for $\gamma > 1$ and $\mu_0 > 0$. -/
theorem globalExistEps0_pos {γ μ₀ : ℝ} (hγ : 1 < γ) (hμ₀ : 0 < μ₀)
    (Ca normPhiC1 normPsiC1 : ℝ) : 0 < globalExistEps0 γ μ₀ Ca normPhiC1 normPsiC1 :=
  lt_min (globalBootstrapEps0_pos hγ Ca (le_max_right _ _) (le_max_right _ _))
    (div_pos hμ₀ (mul_pos (mul_pos (by norm_num) (riccatiQuadUpperConst_pos hγ Ca))
      (riccatiPerturbLinConst_pos γ μ₀ Ca normPhiC1 normPsiC1)))

/-- Strict positivity of `globalExistConst` for all real inputs. -/
theorem globalExistConst_pos (γ μ₀ Ca normPhiC1 normPsiC1 : ℝ) :
    0 < globalExistConst γ μ₀ Ca normPhiC1 normPsiC1 := by
  rw [globalExistConst_def]
  have h1 : 0 < max γ 1 + 1 := by linarith [le_max_right γ 1]
  have h2 := Real.rpow_pos_of_pos two_pos (max γ 1 + 2)
  have hB := globalBootstrapConst_pos γ Ca (le_max_right normPhiC1 0) (le_max_right normPsiC1 0)
  have hA := dampingFactorBound_pos γ Ca; have hL :=
    riccatiPerturbLinConst_pos γ μ₀ Ca normPhiC1 normPsiC1
  have hμ := le_max_right μ₀ 0; have hCa := le_max_right Ca 0; positivity

private lemma abs_deriv_lagrangianPressure_sub_one_le {γ u : ℝ} (hγ : 1 < γ)
    (hu : u ∈ Icc (1 / 2 : ℝ) 2) :
    |deriv (lagrangianPressure γ) u - deriv (lagrangianPressure γ) 1| ≤
      (γ + 1) * (2 : ℝ) ^ (γ + 2) * |u - 1| := by
  have hd : ∀ ξ ∈ Icc (1 / 2 : ℝ) 2, HasDerivWithinAt (deriv (lagrangianPressure γ))
      ((γ + 1) * ξ ^ (-(γ + 2))) (Icc (1 / 2 : ℝ) 2) ξ := fun ξ hξ ↦ by
    have hξ0 : 0 < ξ := lt_of_lt_of_le (by norm_num) hξ.1
    refine (((Real.hasDerivAt_rpow_const (p := -(γ + 1)) (Or.inl hξ0.ne')).neg
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hξ0) fun x hx ↦
        deriv_lagrangianPressure (by linarith) hx)).hasDerivWithinAt.congr_deriv
      (by rw [show -(γ + 1) - 1 = -(γ + 2) by ring]; ring)
  have hnorm : ∀ ξ ∈ Icc (1 / 2 : ℝ) 2,
      ‖(γ + 1) * ξ ^ (-(γ + 2))‖ ≤ (γ + 1) * (2 : ℝ) ^ (γ + 2) := fun ξ hξ ↦ by
    have hξ0 : 0 < ξ := lt_of_lt_of_le (by norm_num) hξ.1
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos hξ0 _))]
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_nonpos (by norm_num) hξ.1
      (by linarith)).trans_eq (by rw [one_div, Real.inv_rpow zero_le_two,
        ← Real.rpow_neg zero_le_two, neg_neg])) (by linarith)
  simpa only [Real.norm_eq_abs] using (convex_Icc (1 / 2 : ℝ) 2
    ).norm_image_sub_le_of_norm_hasDerivWithin_le hd hnorm (by norm_num) hu

private lemma globalExistEps0_le_bootstrap {γ μ₀ Ca : ℝ} {φ ψ : ℝ → ℝ} (hγ : 1 < γ) :
    globalExistEps0 γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) ≤
      globalBootstrapEps0 γ Ca (linfRealNorm φ) (linfRealNorm ψ) := by
  rw [globalExistEps0_def, max_eq_left (c1RealNorm_nonneg φ), max_eq_left (c1RealNorm_nonneg ψ)]
  refine (min_le_left _ _).trans ?_
  rw [globalBootstrapEps0_def, globalBootstrapEps0_def, bootstrapEps0_def, bootstrapEps0_def]
  have h1 : linfRealNorm φ ≤ c1RealNorm φ :=
    (c1RealNorm_eq_linfRealNorm_add φ).symm ▸ le_add_of_nonneg_right (linfRealNorm_nonneg _)
  have h2 : linfRealNorm ψ ≤ c1RealNorm ψ :=
    (c1RealNorm_eq_linfRealNorm_add ψ).symm ▸ le_add_of_nonneg_right (linfRealNorm_nonneg _)
  have hI_le : initRiemannConst γ (linfRealNorm φ) (linfRealNorm ψ) ≤
      initRiemannConst γ (c1RealNorm φ) (c1RealNorm ψ) := by
    rw [initRiemannConst_def, initRiemannConst_def]
    have : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ ((γ + 1) / 2) := by positivity
    nlinarith
  exact min_le_min (div_le_div_of_nonneg_left zero_le_one (by linarith [linfRealNorm_nonneg φ])
      (by linarith)) (div_le_div_of_nonneg_left (smallRiemannDelta_pos hγ).le
      (mul_pos (riemannBoundConst_pos γ Ca)
        (initRiemannConst_pos γ (linfRealNorm_nonneg φ) (linfRealNorm_nonneg ψ)))
      (mul_le_mul_of_nonneg_left hI_le (riemannBoundConst_pos γ Ca).le))

/-- **Section 6, Lemma 6.1** (`main.tex:1497–1513`): $T$-independent
$O(\varepsilon)$ derivative bounds on $(r_x, s_x)$, $(u_x, v_x)$, and $(u_t, v_t)$ for $\gamma > 1$,
$\mu_0 > 0$, $a \ge 0$, and $0 < \varepsilon \le \mathrm{globalExistEps0}$. -/
theorem global_riemann_deriv_bounds_slab {γ μ₀ Ca ε T : ℝ} {a u v : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (hμ₀ : 0 < μ₀)
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ globalExistEps0 γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ))
    (hsol : IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) :
    let C := globalExistConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
    ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      |deriv (fun y ↦ riemannR γ (u t y) (v t y)) x| +
        |deriv (fun y ↦ riemannS γ (u t y) (v t y)) x| ≤ C * ε ∧
      |deriv (fun y ↦ u t y) x| ≤ C * ε ∧ |deriv (fun y ↦ v t y) x| ≤ C * ε ∧
      (0 < T → |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ C * ε ∧
        |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ C * ε) := by
  intro C; set CL := riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
  set CA := dampingFactorBound γ Ca; set CB :=
    globalBootstrapConst γ Ca (c1RealNorm φ) (c1RealNorm ψ)
  have hquad_lt : 4 * riccatiQuadUpperConst γ Ca * (CL * ε) < μ₀ / 2 := by
    have hε_r := (globalExistEps0_def .. ▸ hε).trans (min_le_right _ _)
    have hKpos : 0 < 4 * riccatiQuadUpperConst γ Ca * CL :=
      mul_pos (mul_pos (by norm_num) (riccatiQuadUpperConst_pos hγ Ca))
        (riccatiPerturbLinConst_pos γ μ₀ Ca _ _)
    have heq : 4 * riccatiQuadUpperConst γ Ca * CL *
        (μ₀ / (16 * riccatiQuadUpperConst γ Ca * CL)) = μ₀ / 4 := by
      dsimp only [CL]; field_simp [(riccatiQuadUpperConst_pos hγ Ca).ne',
        (riccatiPerturbLinConst_pos γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)).ne']; ring
    linarith [mul_le_mul_of_nonneg_left hε_r hKpos.le]
  have hder := riemann_deriv_slab_bounds_of_quad_cond hγ ha ha_nn hφ hψ hε0
    (hε.trans (globalExistEps0_le_bootstrap hγ)) hsol (Or.inr ⟨hμ₀, hquad_lt⟩)
  have hCB_nn := (globalBootstrapConst_pos γ Ca (c1RealNorm_nonneg φ) (c1RealNorm_nonneg ψ)).le
  have hCA_CL_nn : 0 ≤ CA * CL :=
    mul_nonneg (dampingFactorBound_pos γ Ca).le (riccatiPerturbLinConst_pos γ μ₀ Ca _ _).le
  have hμCa_CB_nn := mul_nonneg (add_nonneg hμ₀.le ha.ca_nonneg) hCB_nn
  have h8_le : 8 * CA * CL + (μ₀ + Ca) * CB ≤ C := by
    dsimp only [C, CL, CA, CB]
    rw [globalExistConst_def, max_eq_left hγ.le, max_eq_left hμ₀.le, max_eq_left ha.ca_nonneg,
      max_eq_left (c1RealNorm_nonneg φ), max_eq_left (c1RealNorm_nonneg ψ)]
    have := mul_nonneg (by linarith : 0 ≤ γ + 1) (Real.rpow_pos_of_pos two_pos (γ + 2)).le
    nlinarith
  intro t ht x; obtain ⟨hrx, hsx, hux, hvx, ht_b⟩ := hder t ht x
  exact ⟨by nlinarith, by nlinarith, by nlinarith, fun hT_pos ↦
    let ⟨hut, hvt⟩ := ht_b hT_pos; ⟨by nlinarith, by nlinarith⟩⟩

private lemma contDiffOn_halfSpace_of_forall_slab {F : ℝ × ℝ → ℝ}
    (h : ∀ T : ℝ, 0 ≤ T → ContDiffOn ℝ 1 F (DiagonalHyperbolic.spaceTimeSlab 0 T)) :
    ContDiffOn ℝ 1 F (Ici 0 ×ˢ univ) := fun p hp ↦ by
  refine (h (p.1 + 1) (by linarith [mem_Ici.mp hp.1]) p
    (DiagonalHyperbolic.mem_spaceTimeSlab.mpr ⟨mem_Ici.mp hp.1, by linarith⟩)).congr_set
    (Filter.eventuallyEqSet_iff.mpr (Filter.eventually_of_mem (((isOpen_Iio (a := p.1 + 1)).prod
      isOpen_univ).mem_nhds ⟨mem_Iio.mpr (by linarith), mem_univ p.2⟩) fun q hq ↦ ?_))
  simp only [DiagonalHyperbolic.spaceTimeSlab_def, mem_prod, mem_Icc, mem_Ici, mem_univ, and_true]
  exact ⟨fun h1 ↦ h1.1, fun h1 ↦ ⟨h1, (mem_Iio.mp hq.1).le⟩⟩

/-- **Theorem 1.2 (`\label{main5g}`, `v2`)** (`main.tex:176–185`): global lifespan `⊤`, global
`IsBoundedC1HalfSpace` classical solution, uniqueness on every `[0, T]`, and sharp centered
$O(\varepsilon)$ bounds on $|u - 1|, |v|, |p'(u) - p'(1)|, |u_x|, |v_x|, |u_t|, |v_t|$. -/
theorem global_existence_perturbed_damping {γ μ₀ Ca ε : ℝ} {a : ℝ → ℝ → ℝ}
    {a₁ a₂ φ ψ : ℝ → ℝ} (hγ : 1 < γ) (hμ₀ : 0 < μ₀)
    (ha : IsPerturbedDampingBound μ₀ a a₁ a₂ Ca) (ha_nn : ∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x)
    (hφ : IsBoundedC1Real φ) (hψ : IsBoundedC1Real ψ) (hε0 : 0 < ε)
    (hε : ε ≤ globalExistEps0 γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)) :
    let u := eulerMaxSolU γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let v := eulerMaxSolV γ a (perturbedInitU ε φ) (perturbedInitV ε ψ)
    let C := globalExistConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)
    eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) = ⊤ ∧
      (∀ T ≥ 0, IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v) ∧
      IsBoundedC1HalfSpace u ∧ IsBoundedC1HalfSpace v ∧
      (∀ (T : ℝ) (u' v' : ℝ → ℝ → ℝ),
        IsClassicalEulerDampedSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u' v' →
        ∀ t ∈ Icc 0 T, ∀ x : ℝ, u' t x = u t x ∧ v' t x = v t x) ∧
      ∀ t ≥ 0, ∀ x : ℝ,
        |u t x - 1| ≤ C * ε ∧ |v t x| ≤ C * ε ∧
        |deriv (lagrangianPressure γ) (u t x) - deriv (lagrangianPressure γ) 1| ≤ C * ε ∧
        |deriv (fun y ↦ u t y) x| ≤ C * ε ∧ |deriv (fun y ↦ v t y) x| ≤ C * ε ∧
        |derivWithin (fun τ ↦ u τ x) (Ici 0) t| ≤ C * ε ∧
        |derivWithin (fun τ ↦ v τ x) (Ici 0) t| ≤ C * ε := by
  intro u v C; have hε_boot := hε.trans (globalExistEps0_le_bootstrap hγ)
  have ⟨δ₀, hδ₀, hlo⟩ := perturbedInitU_sep_of_globalBootstrapEps0 hγ ha.ca_nonneg hφ hψ hε0 hε_boot
  have hu₀_pos : ∀ x : ℝ, 0 < perturbedInitU ε φ x := fun x ↦ hδ₀.trans_le (hlo x)
  have htop : eulerMaxLifespan γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) = ⊤ :=
    by_contra fun hne ↦ false_of_eulerMaxLifespan_lt_top_of_uniform_slab_bounds (M := C * ε) hγ ha
      ha_nn hφ hψ hε0 hε_boot (lt_top_iff_ne_top.mpr hne) fun S hS_pos _ hsolS t ht x ↦
        let ⟨_, hux, hvx, ht_b⟩ := global_riemann_deriv_bounds_slab hγ hμ₀ ha ha_nn hφ hψ hε0 hε
          hsolS t ⟨ht.1, ht.2.le⟩ x
        let ⟨hut, hvt⟩ := ht_b hS_pos; ⟨hut, hvt, hux, hvx⟩
  have hslab : ∀ T ≥ 0,
      IsSeparatedVacuumEulerSolOn γ a (perturbedInitU ε φ) (perturbedInitV ε ψ) T u v :=
    fun T hT ↦ (isSeparatedVacuumEulerSolOn_eulerMaxSol hγ ha.boundedC1HalfSpace hu₀_pos hT
      (htop ▸ ENNReal.ofReal_lt_top)).1
  have hC_ge_CB : globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) ≤ C ∧
      (γ + 1) * (2 : ℝ) ^ (γ + 2) *
        globalBootstrapConst γ Ca (linfRealNorm φ) (linfRealNorm ψ) ≤ C := by
    have hmono := globalBootstrapConst_linf_le_c1 γ Ca φ ψ
    have hB_nn := (globalBootstrapConst_pos γ Ca (c1RealNorm_nonneg φ) (c1RealNorm_nonneg ψ)).le
    have hpow := mul_nonneg (by linarith : 0 ≤ γ + 1) (Real.rpow_pos_of_pos two_pos (γ + 2)).le
    have h8_nn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤
      8) (dampingFactorBound_pos γ Ca).le)
      (riccatiPerturbLinConst_pos γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ)).le
    have hC_eq : C = ((γ + 1) * (2 : ℝ) ^ (γ + 2) + μ₀ + Ca + 1) *
        globalBootstrapConst γ Ca (c1RealNorm φ) (c1RealNorm ψ) + 8 * dampingFactorBound γ Ca *
          riccatiPerturbLinConst γ μ₀ Ca (c1RealNorm φ) (c1RealNorm ψ) := by
      dsimp only [C]; rw [globalExistConst_def, max_eq_left hγ.le, max_eq_left hμ₀.le,
        max_eq_left ha.ca_nonneg, max_eq_left (c1RealNorm_nonneg φ),
          max_eq_left (c1RealNorm_nonneg ψ)]
    have := add_nonneg hμ₀.le ha.ca_nonneg; exact ⟨by nlinarith, by nlinarith⟩
  have hpt_bounds : ∀ t ≥ 0, ∀ x : ℝ, |u t x - 1| ≤ C * ε ∧ |v t x| ≤ C * ε ∧
      |deriv (lagrangianPressure γ) (u t x) - deriv (lagrangianPressure γ) 1| ≤ C * ε ∧
      |deriv (fun y ↦ u t y) x| ≤ C * ε ∧ |deriv (fun y ↦ v t y) x| ≤ C * ε ∧
      |derivWithin (fun τ ↦ u τ x) (Ici 0) t| ≤ C * ε ∧
      |derivWithin (fun τ ↦ v τ x) (Ici 0) t| ≤ C * ε := fun t ht x ↦ by
    have hS_pos : 0 < t + 1 := by linarith
    have htS : t < t + 1 := by linarith
    have hsolS := hslab (t + 1) hS_pos.le
    have hboot := bootstrap_estimates_global_slab hγ ha ha_nn hφ hψ hε0 hε_boot hsolS t ⟨ht,
      htS.le⟩ x
    have hder := global_riemann_deriv_bounds_slab hγ hμ₀ ha ha_nn hφ hψ hε0 hε hsolS t ⟨ht,
      htS.le⟩ x
    obtain ⟨hut, hvt⟩ := hder.2.2.2 hS_pos
    obtain ⟨hu_eq, hv_eq⟩ := eulerMaxSol_derivWithin_Ici_eq_Icc_of_lt γ a
      (perturbedInitU ε φ) (perturbedInitV ε ψ) htS x
    exact ⟨hboot.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC_ge_CB.1 hε0.le),
      hboot.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right hC_ge_CB.1 hε0.le),
      (abs_deriv_lagrangianPressure_sub_one_le hγ hboot.2.2.1).trans
        ((mul_le_mul_of_nonneg_left hboot.2.2.2.1 (mul_nonneg (by linarith)
          (Real.rpow_pos_of_pos two_pos _).le)).trans (by nlinarith [hC_ge_CB.2])),
      hder.2.1, hder.2.2.1, hu_eq ▸ hut, hv_eq ▸ hvt⟩
  have hCε_nn : 0 ≤ C * ε := mul_nonneg (globalExistConst_pos γ μ₀ Ca _ _).le hε0.le
  refine ⟨htop, hslab, isBoundedC1HalfSpace_iff.mpr ⟨contDiffOn_halfSpace_of_forall_slab fun T hT ↦
        (hslab T hT).isClassicalEulerDampedSolOn.contDiffOn_u, 1 + C * ε, by linarith,
      fun t ht x ↦ let ⟨hu1, _, _, hux, _, hut, _⟩ := hpt_bounds t ht x
        ⟨by have h := abs_add_le (u t x - 1) 1; rw [sub_add_cancel, abs_one] at h; linarith,
         hut.trans (le_add_of_nonneg_left zero_le_one),
         hux.trans (le_add_of_nonneg_left zero_le_one)⟩⟩,
    isBoundedC1HalfSpace_iff.mpr ⟨contDiffOn_halfSpace_of_forall_slab fun T hT ↦
        (hslab T hT).isClassicalEulerDampedSolOn.contDiffOn_v, C * ε, hCε_nn,
      fun t ht x ↦ let ⟨_, hv, _, _, hvx, _, hvt⟩ := hpt_bounds t ht x; ⟨hv, hvt, hvx⟩⟩,
    fun T _ _ hcl' ↦ eq_eulerMaxSol_of_isClassicalEulerDampedSolOn hγ ha.boundedC1HalfSpace hcl'
      (htop ▸ ENNReal.ofReal_lt_top), hpt_bounds⟩

/-! ### 5. Unconditional Non-Vacuity Witnesses (`Theorem 1.2` and `v2 Theorem 1.1`) -/

private lemma scaledQuinticStep_ne_zero {a L x₀ : ℝ} (ha : a ≠ 0) (hL : L ≠ 0) :
    scaledQuinticStep a L x₀ ≠ 0 := fun h0 ↦ by
  have hd : deriv (scaledQuinticStep a L x₀) x₀ = 0 := by rw [h0]; exact deriv_const x₀ 0
  rw [deriv_scaledQuinticStep_self] at hd; exact mul_ne_zero ha hL hd

private lemma constAddCanonicalDamping_ne_zero {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀) :
    constAddCanonicalDamping μ₀ ≠ 0 := fun h0 ↦ by
  have hval := congrFun (congrFun h0 0) 0
  rw [constAddCanonicalDamping_def, canonicalDamping_def] at hval; norm_num at hval; linarith

private lemma blowUpThreshold_mono_right {γ Ca m₁ m₂ m₂' : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂)
    (h₂ : m₂ ≤ m₂') : blowUpThreshold γ Ca m₁ m₂ ≤ blowUpThreshold γ Ca m₁ m₂' := by
  rw [blowUpThreshold_def, blowUpThreshold_def, blowUpBaseSlope_def, blowUpBaseSlope_def,
    riccatiPerturbErrorConst_def, riccatiPerturbErrorConst_def, initRiemannConst_def,
    initRiemannConst_def, max_eq_left hm₁, max_eq_left hm₂, max_eq_left (hm₂.trans h₂)]
  linarith [mul_le_mul_of_nonneg_left (by linarith :
    2 * (2 : ℝ) ^ ((γ + 1) / 2) * m₁ + 2 * m₂ + 1 ≤
      2 * (2 : ℝ) ^ ((γ + 1) / 2) * m₁ + 2 * m₂' + 1) (riccatiSmallErrorConst_pos γ Ca).le]

/-- **Unconditional non-vacuity witness for Theorem 1.2** using
$\gamma = 2$, $\mu_0 = 1$, $a = \mathrm{constAddCanonicalDamping}\,1 \neq 0$, and non-zero
`scaledQuinticStep` profiles. -/
theorem theorem_main5g_witness :
    let Ca : ℝ := 3 + 2 * Real.pi
    let a := constAddCanonicalDamping 1
    let φ := scaledQuinticStep (1 / 4) 1 0
    let ψ := scaledQuinticStep (-1 / 4) 1 0
    IsPerturbedDampingBound 1 a canonicalDampingTime canonicalDampingSpace Ca ∧ a ≠ 0 ∧
      (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
      IsBoundedC1Real φ ∧ φ ≠ 0 ∧ IsBoundedC1Real ψ ∧ ψ ≠ 0 ∧
      0 < globalExistEps0 2 1 Ca (c1RealNorm φ) (c1RealNorm ψ) ∧
      ∀ ε ∈ Ioc 0 (globalExistEps0 2 1 Ca (c1RealNorm φ) (c1RealNorm ψ)),
        let u := eulerMaxSolU 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ)
        let v := eulerMaxSolV 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ)
        let C := globalExistConst 2 1 Ca (c1RealNorm φ) (c1RealNorm ψ)
        eulerMaxLifespan 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ) = ⊤ ∧
          IsBoundedC1HalfSpace u ∧ IsBoundedC1HalfSpace v ∧
          ∀ t ≥ 0, ∀ x : ℝ, |u t x - 1| ≤ C * ε ∧ |v t x| ≤ C * ε ∧
            |deriv (lagrangianPressure 2) (u t x) - deriv (lagrangianPressure 2) 1| ≤ C * ε ∧
            |deriv (fun y ↦ u t y) x| ≤ C * ε ∧ |deriv (fun y ↦ v t y) x| ≤ C * ε ∧
            |derivWithin (fun τ ↦ u τ x) (Ici 0) t| ≤ C * ε ∧
            |derivWithin (fun τ ↦ v τ x) (Ici 0) t| ≤ C * ε := by
  intro Ca a φ ψ; have hγ : (1 : ℝ) < 2 := by norm_num
  have ha := isPerturbedDampingBound_constAddCanonicalDamping zero_le_one
  have ha_nn := constAddCanonicalDamping_nonneg zero_le_one
  have hφ := isBoundedC1Real_scaledQuinticStep (1 / 4) 1 0
  have hψ := isBoundedC1Real_scaledQuinticStep (-1 / 4) 1 0
  exact ⟨ha, constAddCanonicalDamping_ne_zero zero_le_one, ha_nn, hφ,
    scaledQuinticStep_ne_zero (by norm_num) one_ne_zero, hψ,
    scaledQuinticStep_ne_zero (by norm_num) one_ne_zero, globalExistEps0_pos hγ one_pos Ca _ _,
    fun ε ⟨hε0, hε⟩ ↦ let h := global_existence_perturbed_damping hγ one_pos ha ha_nn hφ hψ hε0 hε
      ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **Unconditional non-vacuity witness for complete `v2` Theorem 1.1** using
$\gamma = 2$, $\mu_0 = 0$, $a = \mathrm{constAddCanonicalDamping}\,0 \neq 0$, and non-zero
`scaledQuinticStep` profiles. -/
theorem main_blowup_v2_witness :
    let Ca : ℝ := 3 + 2 * Real.pi
    let a := constAddCanonicalDamping 0
    let φ := scaledQuinticStep (1 / 4) 1 0
    let L : ℝ := max 4 (4 * blowUpThreshold 2 Ca (c1RealNorm φ) (2 / 15))
    let ψ := scaledQuinticStep (-1 / 4) L 0
    IsPerturbedDampingBound 0 a canonicalDampingTime canonicalDampingSpace Ca ∧ a ≠ 0 ∧
      (∀ t ≥ 0, ∀ x : ℝ, 0 ≤ a t x) ∧
      IsBoundedC1Real φ ∧ φ ≠ 0 ∧ IsBoundedC1Real ψ ∧ ψ ≠ 0 ∧
      (∃ K : ℝ, blowUpThreshold 2 Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ K ∧ deriv ψ 0 ≤ -K) ∧
      0 < blowUpEps0 2 Ca (c1RealNorm φ) (linfRealNorm ψ) ∧
      ∀ ε ∈ Ioc 0 (blowUpEps0 2 Ca (c1RealNorm φ) (linfRealNorm ψ)),
        let u := eulerMaxSolU 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ)
        let v := eulerMaxSolV 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ)
        let Tstar := (eulerMaxLifespan 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ)).toReal
        eulerMaxLifespan 2 a (perturbedInitU ε φ) (perturbedInitV ε ψ) < ⊤ ∧
          lifespanLowerConst 2 Ca (c1RealNorm φ) (c1RealNorm ψ) * ε⁻¹ ≤ Tstar ∧
          Tstar ≤ blowUpLifespanConst 2 Ca (c1RealNorm φ) (linfRealNorm ψ) * ε⁻¹ ∧
          Filter.limsup (fun t ↦ pairLinfENNNormOn univ (fun x ↦ deriv (fun y ↦ u t y) x)
            (fun x ↦ deriv (fun y ↦ v t y) x)) (𝓝[<] Tstar) = ⊤ := by
  intro Ca a φ L ψ; have hγ : (1 : ℝ) < 2 := by norm_num
  have ha := isPerturbedDampingBound_constAddCanonicalDamping le_rfl
  have ha_nn := constAddCanonicalDamping_nonneg le_rfl
  have hφ := isBoundedC1Real_scaledQuinticStep (1 / 4) 1 0
  have hψ := isBoundedC1Real_scaledQuinticStep (-1 / 4) L 0
  have hL4 : 4 ≤ L := le_max_left _ _
  have hK : blowUpThreshold 2 Ca (c1RealNorm φ) (linfRealNorm ψ) ≤ L / 4 := by
    have hmono := blowUpThreshold_mono_right (γ := 2) (Ca := Ca) (c1RealNorm_nonneg φ)
      (linfRealNorm_nonneg ψ) ((linfRealNorm_scaledQuinticStep_le (-1 / 4) L 0).trans_eq
        (by norm_num : |-1 / 4| * (8 / 15 : ℝ) = 2 / 15))
    linarith [le_max_right (4 : ℝ) (4 * blowUpThreshold 2 Ca (c1RealNorm φ) (2 / 15))]
  have hderiv0 : deriv ψ 0 ≤ -(L / 4) := by dsimp [ψ]; rw [deriv_scaledQuinticStep_self]; linarith
  exact ⟨ha, constAddCanonicalDamping_ne_zero le_rfl, ha_nn, hφ,
    scaledQuinticStep_ne_zero (by norm_num) one_ne_zero, hψ,
    scaledQuinticStep_ne_zero (by norm_num) (by linarith), ⟨L / 4, hK, hderiv0⟩,
    blowUpEps0_pos hγ Ca (c1RealNorm_nonneg φ) (linfRealNorm_nonneg ψ), fun ε ⟨hε0, hε⟩ ↦
      let h := main_blowup_v2_complete hγ ha hφ hψ hK hderiv0 hε0 hε
      let ⟨hlo, hhi, hlim⟩ := h.2.2.2 ha_nn; ⟨h.1, hlo, hhi, hlim⟩⟩

end Papers.arxiv_2212_11072
