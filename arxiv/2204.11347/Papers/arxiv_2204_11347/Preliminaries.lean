module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomás Godoy, Pablo Rocha, "A decay estimate
   for the Fourier transform of certain singular measures in $\mathbb{R}^{4}$ and applications",
   arXiv:2204.11347, https://arxiv.org/abs/2204.11347. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2204_11347.Defs
public import Papers.arxiv_2204_11347.SpectralPreliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Preliminaries: Slice Identity and Lower Bounds for $|H(\zeta, s)|$

This file completes Section 2 (Preliminaries) of Godoy and Rocha (`arXiv:2204.11347`),
re-exporting the spectral results of `SpectralPreliminaries` and formalizing:
- Expression of $\alpha_1^2 Q_{(1, s)}(\zeta)$ in terms of $G(\zeta, s)$, $G_s(\zeta, s)$, and
  $G_{ss}(\zeta, s)$ via Euler's homogeneity equations (Lemma `\ref{Gs}`),
- Lower bounds for $|H(\zeta, s)|$ with exact prefactors $\alpha_1^2 D$ and $\alpha_1^2 \tilde{D}$
  (Remark `\ref{lower bound}`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_11347

open Set Filter
open scoped ContDiff InnerProductSpace Matrix Topology

/-! ### Euler homogeneity identity — Lemma `\ref{Gs}` -/

/-- The differential expression
$H(\zeta, s) = m(m - \alpha_1) G G_{ss} + \alpha_2(\alpha_1 - \alpha_2) s G_s G_{ss} -
(m - \alpha_2)^2 G_s^2$ from Lemma `\ref{Gs}` and Remark `\ref{lower bound}`. -/
noncomputable def sliceH (φ : R2 → R2) (α₁ α₂ m : ℝ) (ζ : R2) (s : ℝ) : ℝ :=
  m * (m - α₁) * sliceG φ ζ s * iteratedDeriv 2 (sliceG φ ζ) s +
    α₂ * (α₁ - α₂) * s * deriv (sliceG φ ζ) s * iteratedDeriv 2 (sliceG φ ζ) s -
    (m - α₂) ^ 2 * (deriv (sliceG φ ζ) s) ^ 2

theorem sliceH_def (φ : R2 → R2) (α₁ α₂ m : ℝ) (ζ : R2) (s : ℝ) :
    sliceH φ α₁ α₂ m ζ s =
      m * (m - α₁) * sliceG φ ζ s * iteratedDeriv 2 (sliceG φ ζ) s +
        α₂ * (α₁ - α₂) * s * deriv (sliceG φ ζ) s * iteratedDeriv 2 (sliceG φ ζ) s -
        (m - α₂) ^ 2 * (deriv (sliceG φ ζ) s) ^ 2 := by
  rw [sliceH]

private noncomputable def anisoDilCLM' (α₁ α₂ t : ℝ) : R2 →L[ℝ] R2 :=
  (t ^ α₁ • EuclideanSpace.proj (0 : Fin 2)).smulRight (vec2 1 0) +
    (t ^ α₂ • EuclideanSpace.proj (1 : Fin 2)).smulRight (vec2 0 1)

private theorem anisoDilCLM'_apply (α₁ α₂ t : ℝ) (x : R2) :
    anisoDilCLM' α₁ α₂ t x = anisoDil α₁ α₂ t x := by
  ext i
  fin_cases i <;> simp [anisoDilCLM', anisoDil_def]

private theorem partial1_contDiffOn' {f : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ω f U) : ContDiffOn ℝ ω (partial1 f) U := by
  have hfd : ContDiffOn ℝ ω (fderiv ℝ f) U :=
    fun x hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (vec2 1 0)).contDiff.comp_contDiffOn hfd).congr
    fun x _ ↦ partial1_def f x

private theorem partial2_contDiffOn' {f : R2 → ℝ} {U : Set R2} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ω f U) : ContDiffOn ℝ ω (partial2 f) U := by
  have hfd : ContDiffOn ℝ ω (fderiv ℝ f) U :=
    fun x hx ↦ ((hf.contDiffAt (hU.mem_nhds hx)).fderiv_right le_rfl).contDiffWithinAt
  exact ((ContinuousLinearMap.apply ℝ ℝ (vec2 0 1)).contDiff.comp_contDiffOn hfd).congr
    fun x _ ↦ partial2_def f x

private theorem partial1_partial2_homog' {g : R2 → ℝ} {α₁ α₂ a b r : ℝ}
    (hα₁ : α₁ ≠ 0) (hg : ContDiffOn ℝ 1 g (sectorV α₁ α₂ a b))
    (hhom : ∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t → g (anisoDil α₁ α₂ t x) = t ^ r * g x) :
    (∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t →
      partial1 g (anisoDil α₁ α₂ t x) = t ^ (r - α₁) * partial1 g x) ∧
      (∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t →
        partial2 g (anisoDil α₁ α₂ t x) = t ^ (r - α₂) * partial2 g x) := by
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁
  have hderiv : ∀ x ∈ U, ∀ t : ℝ, 0 < t →
      (fderiv ℝ g (anisoDil α₁ α₂ t x)).comp (anisoDilCLM' α₁ α₂ t) =
        t ^ r • fderiv ℝ g x := by
    intro x hx t ht
    have htx : anisoDil α₁ α₂ t x ∈ U := (anisoDil_mem_sectorV_iff ht x).mpr hx
    have hdiff_x : DifferentiableAt ℝ g x :=
      (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hdiff_tx : DifferentiableAt ℝ g (anisoDil α₁ α₂ t x) :=
      (hg.contDiffAt (hU.mem_nhds htx)).differentiableAt one_ne_zero
    have hcomp : HasFDerivAt (fun y ↦ g (anisoDil α₁ α₂ t y))
        ((fderiv ℝ g (anisoDil α₁ α₂ t x)).comp (anisoDilCLM' α₁ α₂ t)) x := by
      have heq_fn : (anisoDilCLM' α₁ α₂ t : R2 → R2) = anisoDil α₁ α₂ t :=
        funext (anisoDilCLM'_apply α₁ α₂ t)
      have hlin : HasFDerivAt (anisoDil α₁ α₂ t) (anisoDilCLM' α₁ α₂ t) x :=
        heq_fn ▸ (anisoDilCLM' α₁ α₂ t).hasFDerivAt
      exact hdiff_tx.hasFDerivAt.comp x hlin
    have hev : (fun y ↦ g (anisoDil α₁ α₂ t y)) =ᶠ[𝓝 x] (fun y ↦ t ^ r * g y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact hhom y hy t ht
    have hcomp2 : HasFDerivAt (fun y ↦ g (anisoDil α₁ α₂ t y)) (t ^ r • fderiv ℝ g x) x :=
      (hdiff_x.hasFDerivAt.const_smul (t ^ r)).congr_of_eventuallyEq hev
    exact hcomp.unique hcomp2
  refine ⟨?_, ?_⟩
  · intro x hx t ht
    have hev := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (vec2 1 0)) (hderiv x hx t ht)
    have hvec : anisoDilCLM' α₁ α₂ t (vec2 1 0) = t ^ α₁ • vec2 1 0 := by
      ext i
      fin_cases i <;> simp [anisoDilCLM'_apply, anisoDil_def]
    simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul, smul_apply,
      ← partial1_def] at hev
    have hpos : t ^ α₁ ≠ 0 := (Real.rpow_pos_of_pos ht α₁).ne'
    have hsub : t ^ r = t ^ α₁ * t ^ (r - α₁) := by
      rw [← Real.rpow_add ht, add_sub_cancel]
    have hgoal : t ^ α₁ * partial1 g (anisoDil α₁ α₂ t x) =
        t ^ α₁ * (t ^ (r - α₁) * partial1 g x) := by
      calc
        t ^ α₁ * partial1 g (anisoDil α₁ α₂ t x) = t ^ r * partial1 g x := hev
        _ = t ^ α₁ * (t ^ (r - α₁) * partial1 g x) := by rw [hsub]; ring
    exact mul_left_cancel₀ hpos hgoal
  · intro x hx t ht
    have hev := congrArg (fun L : R2 →L[ℝ] ℝ ↦ L (vec2 0 1)) (hderiv x hx t ht)
    have hvec : anisoDilCLM' α₁ α₂ t (vec2 0 1) = t ^ α₂ • vec2 0 1 := by
      ext i
      fin_cases i <;> simp [anisoDilCLM'_apply, anisoDil_def]
    simp only [ContinuousLinearMap.comp_apply, hvec, map_smul, smul_eq_mul, smul_apply,
      ← partial2_def] at hev
    have hpos : t ^ α₂ ≠ 0 := (Real.rpow_pos_of_pos ht α₂).ne'
    have hsub : t ^ r = t ^ α₂ * t ^ (r - α₂) := by
      rw [← Real.rpow_add ht, add_sub_cancel]
    have hgoal : t ^ α₂ * partial2 g (anisoDil α₁ α₂ t x) =
        t ^ α₂ * (t ^ (r - α₂) * partial2 g x) := by
      calc
        t ^ α₂ * partial2 g (anisoDil α₁ α₂ t x) = t ^ r * partial2 g x := hev
        _ = t ^ α₂ * (t ^ (r - α₂) * partial2 g x) := by rw [hsub]; ring
    exact mul_left_cancel₀ hpos hgoal

private theorem euler_homog_eq {g : R2 → ℝ} {α₁ α₂ a b r : ℝ}
    (hα₁ : α₁ ≠ 0) (hg : ContDiffOn ℝ 1 g (sectorV α₁ α₂ a b))
    (hhom : ∀ x ∈ sectorV α₁ α₂ a b, ∀ t : ℝ, 0 < t → g (anisoDil α₁ α₂ t x) = t ^ r * g x)
    {x : R2} (hx : x ∈ sectorV α₁ α₂ a b) :
    r * g x = α₁ * x 0 * partial1 g x + α₂ * x 1 * partial2 g x := by
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁
  have hdiff_x : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hcurve : HasDerivAt (fun t : ℝ ↦ anisoDil α₁ α₂ t x)
      (vec2 (α₁ * x 0) (α₂ * x 1)) 1 := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t ^ α₁ * x 0) (α₁ * x 0) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)).mul_const (x 0)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ α₂ * x 1) (α₂ * x 1) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)).mul_const (x 1)
    have heq_f : (fun t : ℝ ↦ anisoDil α₁ α₂ t x) =
        (fun y : ℝ ↦ (y ^ α₁ * x 0) • vec2 1 0) + (fun y : ℝ ↦ (y ^ α₂ * x 1) • vec2 0 1) := by
      ext t i
      fin_cases i <;> simp [anisoDil_def]
    have heq_d : vec2 (α₁ * x 0) (α₂ * x 1) = (α₁ * x 0) • vec2 1 0 + (α₂ * x 1) • vec2 0 1 := by
      ext i
      fin_cases i <;> simp
    rw [heq_f, heq_d]
    exact (h0.smul_const (vec2 1 0)).add (h1.smul_const (vec2 0 1))
  have hcomp1 : HasDerivAt (fun t : ℝ ↦ g (anisoDil α₁ α₂ t x))
      (fderiv ℝ g x (vec2 (α₁ * x 0) (α₂ * x 1))) 1 := by
    have hdiff_1 : DifferentiableAt ℝ g (anisoDil α₁ α₂ 1 x) := by
      rw [anisoDil_one]
      exact hdiff_x
    have hcomp0 := hdiff_1.hasFDerivAt.comp_hasDerivAt 1 hcurve
    rwa [anisoDil_one] at hcomp0
  have hev : (fun t : ℝ ↦ g (anisoDil α₁ α₂ t x)) =ᶠ[𝓝 (1 : ℝ)] (fun t : ℝ ↦ t ^ r * g x) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with t ht
    exact hhom x hx t ht
  have hcomp2 : HasDerivAt (fun t : ℝ ↦ g (anisoDil α₁ α₂ t x)) (r * g x) 1 := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ r * g x) (r * g x) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).rpow_const (Or.inl one_ne_zero)).mul_const (g x)
    exact hpow.congr_of_eventuallyEq hev
  have heq := hcomp2.unique hcomp1
  have hvec : vec2 (α₁ * x 0) (α₂ * x 1) = (α₁ * x 0) • vec2 1 0 + (α₂ * x 1) • vec2 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    ← partial1_def, ← partial2_def] at heq
  exact heq

private theorem hessian2_linear_comb {f₁ f₂ : R2 → ℝ} {x : R2}
    (hf₁ : ContDiffAt ℝ 2 f₁ x) (hf₂ : ContDiffAt ℝ 2 f₂ x) (c₁ c₂ : ℝ) :
    hessian2 (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) x = c₁ • hessian2 f₁ x + c₂ • hessian2 f₂ x := by
  have h1_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₁ y :=
    (hf₁.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have h2_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f₂ y :=
    (hf₂.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)
  have hp1_ev : partial1 (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) =ᶠ[𝓝 x]
      fun y ↦ c₁ * partial1 f₁ y + c₂ * partial1 f₂ y := by
    filter_upwards [h1_ev, h2_ev] with y hy1 hy2
    have hfd : fderiv ℝ (fun z ↦ c₁ * f₁ z + c₂ * f₂ z) y =
        c₁ • fderiv ℝ f₁ y + c₂ • fderiv ℝ f₂ y :=
      ((hy1.hasFDerivAt.const_smul c₁).add (hy2.hasFDerivAt.const_smul c₂)).fderiv
    rw [partial1_def, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partial1_def]
  have hp2_ev : partial2 (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) =ᶠ[𝓝 x]
      fun y ↦ c₁ * partial2 f₁ y + c₂ * partial2 f₂ y := by
    filter_upwards [h1_ev, h2_ev] with y hy1 hy2
    have hfd : fderiv ℝ (fun z ↦ c₁ * f₁ z + c₂ * f₂ z) y =
        c₁ • fderiv ℝ f₁ y + c₂ • fderiv ℝ f₂ y :=
      ((hy1.hasFDerivAt.const_smul c₁).add (hy2.hasFDerivAt.const_smul c₂)).fderiv
    rw [partial2_def, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partial2_def]
  have hdp1_1 : DifferentiableAt ℝ (partial1 f₁) x := by
    rw [partial1_fun_def]
    exact (hf₁.fderiv_right_succ.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdp1_2 : DifferentiableAt ℝ (partial1 f₂) x := by
    rw [partial1_fun_def]
    exact (hf₂.fderiv_right_succ.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdp2_1 : DifferentiableAt ℝ (partial2 f₁) x := by
    rw [partial2_fun_def]
    exact (hf₁.fderiv_right_succ.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have hdp2_2 : DifferentiableAt ℝ (partial2 f₂) x := by
    rw [partial2_fun_def]
    exact (hf₂.fderiv_right_succ.differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  have h11 : partial1 (partial1 fun y ↦ c₁ * f₁ y + c₂ * f₂ y) x =
      c₁ * partial1 (partial1 f₁) x + c₂ * partial1 (partial1 f₂) x := by
    have hfd : fderiv ℝ (fun z ↦ c₁ * partial1 f₁ z + c₂ * partial1 f₂ z) x =
        c₁ • fderiv ℝ (partial1 f₁) x + c₂ • fderiv ℝ (partial1 f₂) x :=
      ((hdp1_1.hasFDerivAt.const_smul c₁).add (hdp1_2.hasFDerivAt.const_smul c₂)).fderiv
    rw [partial1_def, hp1_ev.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partial1_def]
  have h12 : partial1 (partial2 fun y ↦ c₁ * f₁ y + c₂ * f₂ y) x =
      c₁ * partial1 (partial2 f₁) x + c₂ * partial1 (partial2 f₂) x := by
    have hfd : fderiv ℝ (fun z ↦ c₁ * partial2 f₁ z + c₂ * partial2 f₂ z) x =
        c₁ • fderiv ℝ (partial2 f₁) x + c₂ • fderiv ℝ (partial2 f₂) x :=
      ((hdp2_1.hasFDerivAt.const_smul c₁).add (hdp2_2.hasFDerivAt.const_smul c₂)).fderiv
    rw [partial1_def, hp2_ev.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partial1_def]
  have h21 : partial2 (partial1 fun y ↦ c₁ * f₁ y + c₂ * f₂ y) x =
      c₁ * partial2 (partial1 f₁) x + c₂ * partial2 (partial1 f₂) x := by
    have hfd : fderiv ℝ (fun z ↦ c₁ * partial1 f₁ z + c₂ * partial1 f₂ z) x =
        c₁ • fderiv ℝ (partial1 f₁) x + c₂ • fderiv ℝ (partial1 f₂) x :=
      ((hdp1_1.hasFDerivAt.const_smul c₁).add (hdp1_2.hasFDerivAt.const_smul c₂)).fderiv
    rw [partial2_def, hp1_ev.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partial2_def]
  have h22 : partial2 (partial2 fun y ↦ c₁ * f₁ y + c₂ * f₂ y) x =
      c₁ * partial2 (partial2 f₁) x + c₂ * partial2 (partial2 f₂) x := by
    have hfd : fderiv ℝ (fun z ↦ c₁ * partial2 f₁ z + c₂ * partial2 f₂ z) x =
        c₁ • fderiv ℝ (partial2 f₁) x + c₂ • fderiv ℝ (partial2 f₂) x :=
      ((hdp2_1.hasFDerivAt.const_smul c₁).add (hdp2_2.hasFDerivAt.const_smul c₂)).fderiv
    rw [partial2_def, hp2_ev.fderiv_eq, hfd]
    simp only [add_apply, smul_apply, smul_eq_mul, ← partial2_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hessian2_apply_zero_zero, hessian2_apply_zero_one,
    hessian2_apply_one_zero, hessian2_apply_one_one, h11, h12, h21, h22]

/-- Lemma `\ref{Gs}`: for every $\zeta \in S^1$ and $s \in (a, b)$,
$\alpha_1^2 Q_{(1, s)}(\zeta) = H(\zeta, s)$. -/
theorem alpha_one_sq_mul_quadFormQ_eq {φ : R2 → R2} {α₁ α₂ m a b : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    {ζ : R2} (_hζ : ζ ∈ unitCircle2) {s : ℝ} (hs : s ∈ Ioo a b) :
    α₁ ^ 2 * quadFormQ φ (vec2 1 s) ζ = sliceH φ α₁ α₂ m ζ s := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  rcases (hasHypH2_iff φ α₁ α₂ m a b).mp hH2 with ⟨hα₁, _, _, _, hφhom⟩
  set U := sectorV α₁ α₂ a b
  have hU : IsOpen U := isOpen_sectorV hα₁.ne'
  set Ψ : R2 → ℝ := fun x ↦ ⟪φ x, ζ⟫_ℝ
  have hΨ_eq : Ψ = fun x ↦ ζ 0 * φ x 0 + ζ 1 * φ x 1 := by
    ext x
    simp [Ψ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hφ0_cd : ContDiffOn ℝ ω (fun y ↦ φ y 0) U :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ
  have hφ1_cd : ContDiffOn ℝ ω (fun y ↦ φ y 1) U :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hφ
  have hΨ_cd : ContDiffOn ℝ ω Ψ U := by
    rw [hΨ_eq]
    exact (contDiffOn_const.mul hφ0_cd).add (contDiffOn_const.mul hφ1_cd)
  have hΨ_hom : ∀ x ∈ U, ∀ t : ℝ, 0 < t → Ψ (anisoDil α₁ α₂ t x) = t ^ m * Ψ x := by
    intro x hx t ht
    simp only [Ψ, hφhom x hx t ht, inner_smul_left, RCLike.conj_to_real]
  set x₀ := vec2 1 s
  have hx₀ : x₀ ∈ U := by
    simpa [x₀, anisoDil_one] using anisoDil_vec2_mem_sectorV hs zero_lt_one
  have hp1_cd : ContDiffOn ℝ ω (partial1 Ψ) U := partial1_contDiffOn' hU hΨ_cd
  have hp2_cd : ContDiffOn ℝ ω (partial2 Ψ) U := partial2_contDiffOn' hU hΨ_cd
  obtain ⟨hp1_hom, hp2_hom⟩ := partial1_partial2_homog' hα₁.ne' (hΨ_cd.of_le (by norm_num)) hΨ_hom
  have heul0 := euler_homog_eq hα₁.ne' (hΨ_cd.of_le (by norm_num)) hΨ_hom hx₀
  have heul1 := euler_homog_eq hα₁.ne' (hp1_cd.of_le (by norm_num)) hp1_hom hx₀
  have heul2 := euler_homog_eq hα₁.ne' (hp2_cd.of_le (by norm_num)) hp2_hom hx₀
  have hsym : partial2 (partial1 Ψ) x₀ = partial1 (partial2 Ψ) x₀ :=
    partial2_partial1_eq ((hΨ_cd.contDiffAt (hU.mem_nhds hx₀)).of_le (by norm_num))
  have hline : ∀ u ∈ Ioo a b, HasDerivAt (fun v : ℝ ↦ vec2 1 v) (vec2 0 1) u := by
    intro u _
    have heq_line : (fun v : ℝ ↦ vec2 1 v) = fun v : ℝ ↦ vec2 1 0 + v • vec2 0 1 := by
      ext v i
      fin_cases i <;> simp
    rw [heq_line]
    simpa using ((hasDerivAt_id u).smul_const (vec2 0 1)).const_add (vec2 1 0)
  have hsg : sliceG φ ζ = Ψ ∘ vec2 1 := by
    ext u
    rw [Function.comp_apply, sliceG_def]
  have hGs : deriv (sliceG φ ζ) s = partial2 Ψ x₀ := by
    have hd : HasDerivAt (sliceG φ ζ) (partial2 Ψ x₀) s := by
      have hdiff : DifferentiableAt ℝ Ψ x₀ :=
        (hΨ_cd.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp)
      rw [hsg, partial2_def]
      exact hdiff.hasFDerivAt.comp_hasDerivAt s (hline s hs)
    exact hd.deriv
  have hGss : iteratedDeriv 2 (sliceG φ ζ) s = partial2 (partial2 Ψ) x₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv (sliceG φ ζ) =ᶠ[𝓝 s] fun u : ℝ ↦ partial2 Ψ (vec2 1 u) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      have hu_mem : vec2 1 u ∈ U := by
        simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hu zero_lt_one
      have hdiff : DifferentiableAt ℝ Ψ (vec2 1 u) :=
        (hΨ_cd.contDiffAt (hU.mem_nhds hu_mem)).differentiableAt (by simp)
      rw [hsg, partial2_def]
      exact (hdiff.hasFDerivAt.comp_hasDerivAt u (hline u hu)).deriv
    have hd2 : HasDerivAt (fun u : ℝ ↦ partial2 Ψ (vec2 1 u)) (partial2 (partial2 Ψ) x₀) s := by
      have hdiff : DifferentiableAt ℝ (partial2 Ψ) x₀ :=
        (hp2_cd.contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by simp)
      rw [partial2_def]
      exact hdiff.hasFDerivAt.comp_hasDerivAt s (hline s hs)
    exact (hd2.congr_of_eventuallyEq hev).deriv
  have hdetQ : quadFormQ φ x₀ ζ = (hessian2 Ψ x₀).det := by
    have h0_at : ContDiffAt ℝ 2 (fun y ↦ φ y 0) x₀ :=
      (hφ0_cd.contDiffAt (hU.mem_nhds hx₀)).of_le (by norm_num)
    have h1_at : ContDiffAt ℝ 2 (fun y ↦ φ y 1) x₀ :=
      (hφ1_cd.contDiffAt (hU.mem_nhds hx₀)).of_le (by norm_num)
    rw [quadFormQ_def, ← hessian2_linear_comb h0_at h1_at (ζ 0) (ζ 1), ← hΨ_eq]
  rw [hdetQ, sliceH_def, hGs, hGss, sliceG_def]
  simp only [hessian2_apply_zero_zero, hessian2_apply_zero_one, hessian2_apply_one_zero,
    hessian2_apply_one_one, Matrix.det_fin_two, hsym]
  have hx0_0 : x₀ 0 = 1 := vec2_apply_zero 1 s
  have hx0_1 : x₀ 1 = s := vec2_apply_one 1 s
  rw [hx0_0, hx0_1, mul_one] at heul0 heul1 heul2
  rw [hsym] at heul1
  change α₁ ^ 2 * _ =
    m * (m - α₁) * Ψ x₀ * partial2 (partial2 Ψ) x₀ +
      α₂ * (α₁ - α₂) * s * partial2 Ψ x₀ * partial2 (partial2 Ψ) x₀ -
      (m - α₂) ^ 2 * (partial2 Ψ x₀) ^ 2
  set G := Ψ x₀
  set P1 := partial1 Ψ x₀
  set Gs := partial2 Ψ x₀
  set P11 := partial1 (partial1 Ψ) x₀
  set P12 := partial1 (partial2 Ψ) x₀
  set Gss := partial2 (partial2 Ψ) x₀
  linear_combination (-((m - α₁) * Gss)) * heul0 + (-(α₁ * Gss)) * heul1 +
    ((m - α₂) * Gs + α₁ * P12) * heul2

/-! ### Lower bounds for $|H(\zeta, s)|$ — Remark `\ref{lower bound}` -/

private theorem abs_sliceH_ge_of_elliptic {φ : R2 → R2} {α₁ α₂ m a b c d σ s D0 : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    (hs_cd : s ∈ Icc c d) (hs_ne : s ≠ σ)
    {Λ₁ Λ₂ : R2 → ℝ}
    (hΛ_eig : ∀ x ∈ sectorV α₁ α₂ a b,
      (Λ₁ x = eigenvalueK1 φ x ∧ Λ₂ x = eigenvalueK2 φ x) ∨
        (Λ₁ x = eigenvalueK2 φ x ∧ Λ₂ x = eigenvalueK1 φ x))
    (hmin_ge : D0 ≤ min |Λ₁ (vec2 1 s)| |Λ₂ (vec2 1 s)|)
    {ζ : R2} (hζ : ζ ∈ unitCircle2) :
    α₁ ^ 2 * D0 ≤ |sliceH φ α₁ α₂ m ζ s| := by
  have hφ := (hasHypH1_iff φ α₁ α₂ a b).mp hH1
  obtain ⟨hα₁, _, _, _, _⟩ := (hasHypH2_iff φ α₁ α₂ m a b).mp hH2
  obtain ⟨hac, _, _, hdb, hnonell⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  have hs_ab : s ∈ Ioo a b := ⟨lt_of_lt_of_le hac hs_cd.1, lt_of_le_of_lt hs_cd.2 hdb⟩
  have hx_mem : vec2 1 s ∈ sectorV α₁ α₂ a b := by
    simpa [anisoDil_one] using anisoDil_vec2_mem_sectorV hs_ab zero_lt_one
  have hell : IsEllipticPoint φ (vec2 1 s) := by
    by_contra hnot
    have hmem_closed : vec2 1 s ∈ sectorVClosed α₁ α₂ c d :=
      mem_sectorVClosed_iff.mpr ⟨s, hs_cd, 1, zero_lt_one, (anisoDil_one α₁ α₂ (vec2 1 s)).symm⟩
    have hmem_ray : vec2 1 s ∈ {x | ∃ t : ℝ, 0 < t ∧ x = anisoDil α₁ α₂ t (vec2 1 σ)} := by
      rw [← hnonell]
      exact ⟨hmem_closed, hnot⟩
    rcases hmem_ray with ⟨t, ht, heq⟩
    have h0 : (1 : ℝ) = t ^ α₁ := by
      simpa [anisoDil_def] using congrArg (fun v : R2 ↦ v 0) heq
    have ht1 : t = 1 := by
      have hpow := congrArg (fun r : ℝ ↦ r ^ (1 / α₁)) h0
      rw [Real.one_rpow, ← Real.rpow_mul ht.le, mul_one_div_cancel hα₁.ne', Real.rpow_one] at hpow
      exact hpow.symm
    have h1 : s = σ := by
      simpa [anisoDil_def, ht1] using congrArg (fun v : R2 ↦ v 1) heq
    exact hs_ne h1
  have hφ_at : ContDiffAt ℝ 2 φ (vec2 1 s) :=
    (hφ.contDiffAt ((isOpen_sectorV hα₁.ne').mem_nhds hx_mem)).of_le (by norm_num)
  have hinf := (elliptic_point_eigenvalueK1_eigenvalueK2 hx_mem hφ_at hell).2
  have hmin_eq : min |eigenvalueK1 φ (vec2 1 s)| |eigenvalueK2 φ (vec2 1 s)| =
      min |Λ₁ (vec2 1 s)| |Λ₂ (vec2 1 s)| := by
    rcases hΛ_eig (vec2 1 s) hx_mem with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
    · rw [e1, e2, min_comm]
  have hcont : Continuous fun η : R2 ↦ |quadFormQ φ (vec2 1 s) η| := by
    refine Continuous.abs ?_
    have hfn : quadFormQ φ (vec2 1 s) = fun η : R2 ↦
        Matrix.det (η 0 • hessian2 (fun y ↦ φ y 0) (vec2 1 s) +
          η 1 • hessian2 (fun y ↦ φ y 1) (vec2 1 s)) := by
      ext η
      rw [quadFormQ_def]
    rw [hfn]
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h0 : Continuous fun η : R2 ↦ η 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun η : R2 ↦ η 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    fun_prop
  have hcomp : IsCompact ((fun η ↦ |quadFormQ φ (vec2 1 s) η|) '' unitCircle2) :=
    isCompact_unitCircle2.image hcont
  have hle_q : sInf ((fun η ↦ |quadFormQ φ (vec2 1 s) η|) '' unitCircle2) ≤
      |quadFormQ φ (vec2 1 s) ζ| :=
    csInf_le hcomp.bddBelow ⟨ζ, hζ, rfl⟩
  rw [← alpha_one_sq_mul_quadFormQ_eq hH1 hH2 hζ hs_ab, abs_mul, abs_of_nonneg (sq_nonneg α₁)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α₁)
  linarith [hinf, hmin_eq, hmin_ge, hle_q]

/-- Remark `\ref{lower bound}` `(i)`: for $\sigma \in (c, d]$ and $\delta > 0$ small enough,
$|H(\zeta, s)| \ge \alpha_1^2 D |s - \sigma|^{n_1}$ for all $s \in (\sigma - \delta, \sigma)$ and
$\zeta \in S^1$. -/
theorem abs_sliceH_ge_left {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) (hcσ : c < σ)
    {Λ₁ Λ₂ : R2 → ℝ}
    (hΛ_eig : ∀ x ∈ sectorV α₁ α₂ a b,
      (Λ₁ x = eigenvalueK1 φ x ∧ Λ₂ x = eigenvalueK2 φ x) ∨
        (Λ₁ x = eigenvalueK2 φ x ∧ Λ₂ x = eigenvalueK1 φ x))
    {n₁ : ℕ} {D δ₀ : ℝ}
    (hbound : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ s ∈ Ioo (σ - δ) σ, ∀ t : ℝ, 0 < t →
        D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₁ ≤
          min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|)
    {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ min δ₀ (σ - c)) :
    ∀ s ∈ Ioo (σ - δ) σ, ∀ ζ ∈ unitCircle2,
      (α₁ ^ 2 * D) * |s - σ| ^ n₁ ≤ |sliceH φ α₁ α₂ m ζ s| := by
  obtain ⟨_, _, hσd, _, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  intro s hs ζ hζ
  have hc_le_s : c ≤ s := by linarith [hs.1, min_le_right δ₀ (σ - c)]
  have hs_cd : s ∈ Icc c d :=
    ⟨(le_min hc_le_s hcσ.le).trans (min_le_left s σ), by linarith [hs.2, hσd]⟩
  have hmin_ge : D * |s - σ| ^ n₁ ≤ min |Λ₁ (vec2 1 s)| |Λ₂ (vec2 1 s)| := by
    have h1 := hbound δ hδ (le_trans hδle (min_le_left δ₀ (σ - c))) s hs 1 zero_lt_one
    simpa [anisoDil_one, Real.one_rpow] using h1
  calc
    (α₁ ^ 2 * D) * |s - σ| ^ n₁ = α₁ ^ 2 * (D * |s - σ| ^ n₁) := by ring
    _ ≤ |sliceH φ α₁ α₂ m ζ s| :=
      abs_sliceH_ge_of_elliptic hH1 hH2 hH3 hs_cd hs.2.ne hΛ_eig hmin_ge hζ

/-- Remark `\ref{lower bound}` `(ii)`: for $\sigma \in [c, d)$ and $\delta > 0$ small enough,
$|H(\zeta, s)| \ge \alpha_1^2 D |s - \sigma|^{n_2}$ for all $s \in (\sigma, \sigma + \delta)$ and
$\zeta \in S^1$. -/
theorem abs_sliceH_ge_right {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ) (hσd : σ < d)
    {Λ₁ Λ₂ : R2 → ℝ}
    (hΛ_eig : ∀ x ∈ sectorV α₁ α₂ a b,
      (Λ₁ x = eigenvalueK1 φ x ∧ Λ₂ x = eigenvalueK2 φ x) ∨
        (Λ₁ x = eigenvalueK2 φ x ∧ Λ₂ x = eigenvalueK1 φ x))
    {n₂ : ℕ} {D δ₀ : ℝ}
    (hbound : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ s ∈ Ioo σ (σ + δ), ∀ t : ℝ, 0 < t →
        D * t ^ homDegBeta α₁ α₂ m * |s - σ| ^ n₂ ≤
          min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|)
    {δ : ℝ} (hδ : 0 < δ) (hδle : δ ≤ min δ₀ (d - σ)) :
    ∀ s ∈ Ioo σ (σ + δ), ∀ ζ ∈ unitCircle2,
      (α₁ ^ 2 * D) * |s - σ| ^ n₂ ≤ |sliceH φ α₁ α₂ m ζ s| := by
  obtain ⟨_, hcσ, _, _, _⟩ := (hasHypH3_iff φ α₁ α₂ a b c d σ).mp hH3
  intro s hs ζ hζ
  have hs_le_d : s ≤ d := by linarith [hs.2, min_le_right δ₀ (d - σ)]
  have hs_cd : s ∈ Icc c d :=
    ⟨by linarith [hs.1, hcσ], (le_max_left s σ).trans (max_le hs_le_d hσd.le)⟩
  have hmin_ge : D * |s - σ| ^ n₂ ≤ min |Λ₁ (vec2 1 s)| |Λ₂ (vec2 1 s)| := by
    have h1 := hbound δ hδ (le_trans hδle (min_le_left δ₀ (d - σ))) s hs 1 zero_lt_one
    simpa [anisoDil_one, Real.one_rpow] using h1
  calc
    (α₁ ^ 2 * D) * |s - σ| ^ n₂ = α₁ ^ 2 * (D * |s - σ| ^ n₂) := by ring
    _ ≤ |sliceH φ α₁ α₂ m ζ s| :=
      abs_sliceH_ge_of_elliptic hH1 hH2 hH3 hs_cd hs.1.ne' hΛ_eig hmin_ge hζ

/-- Remark `\ref{lower bound}` `(iii)`: on any compact set
$I \subseteq [c, d] \setminus \{\sigma\}$,
$|H(\zeta, s)| \ge \alpha_1^2 \tilde{D}$ for all $s \in I$ and $\zeta \in S^1$. -/
theorem abs_sliceH_ge_compact {φ : R2 → R2} {α₁ α₂ m a b c d σ : ℝ}
    (hH1 : HasHypH1 φ α₁ α₂ a b) (hH2 : HasHypH2 φ α₁ α₂ m a b)
    (hH3 : HasHypH3 φ α₁ α₂ a b c d σ)
    {Λ₁ Λ₂ : R2 → ℝ}
    (hΛ_eig : ∀ x ∈ sectorV α₁ α₂ a b,
      (Λ₁ x = eigenvalueK1 φ x ∧ Λ₂ x = eigenvalueK2 φ x) ∨
        (Λ₁ x = eigenvalueK2 φ x ∧ Λ₂ x = eigenvalueK1 φ x))
    {I : Set ℝ} (hIsub : I ⊆ Icc c d \ {σ}) {D_tilde : ℝ}
    (hbound : ∀ s ∈ I, ∀ t : ℝ, 0 < t →
      D_tilde * t ^ homDegBeta α₁ α₂ m ≤
        min |Λ₁ (anisoDil α₁ α₂ t (vec2 1 s))| |Λ₂ (anisoDil α₁ α₂ t (vec2 1 s))|) :
    ∀ s ∈ I, ∀ ζ ∈ unitCircle2, α₁ ^ 2 * D_tilde ≤ |sliceH φ α₁ α₂ m ζ s| := by
  intro s hs ζ hζ
  obtain ⟨hs_cd, hs_ne⟩ := hIsub hs
  have hmin_ge : D_tilde ≤ min |Λ₁ (vec2 1 s)| |Λ₂ (vec2 1 s)| := by
    have h1 := hbound s hs 1 zero_lt_one
    simpa [anisoDil_one, Real.one_rpow] using h1
  exact abs_sliceH_ge_of_elliptic hH1 hH2 hH3 hs_cd hs_ne hΛ_eig hmin_ge hζ

end Papers.arxiv_2204_11347

end
