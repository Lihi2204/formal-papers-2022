module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Marsic, Christophe Geuzaine,
   Herbert De Gersem, "Transmission operators for the non-overlapping Schwarz method for solving
   Helmholtz problems in rectangular cavities", arXiv:2205.06518,
   https://arxiv.org/abs/2205.06518v3, DOI: https://doi.org/10.1016/j.camwa.2023.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.Approximation.PadeCotangent.MittagLeffler
public import Papers.arxiv_2205_06518.ModelAndSchwarz

import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Cavity Dirichlet-to-Neumann Map and Non-Overlapping Convergence Analysis

This module formalizes the exact Fourier symbol and transverse sine-mode multiplier realization of
the rectangular cavity Dirichlet-to-Neumann (DtN) map, the one-dimensional Helmholtz mode boundary
value problem calculations of Appendix A, and the non-overlapping parallel Schwarz convergence
factor formula from Section 3.1 and Appendix A of N. Marsic, C. Geuzaine, and H. De Gersem,
*Transmission operators for the non-overlapping Schwarz method for solving Helmholtz problems in
rectangular cavities* (`arXiv:2205.06518v3`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_06518.sineSymbolOp`, `Papers.arxiv_2205_06518.sineSymbolOp_sine`,
  `Papers.arxiv_2205_06518.sineSymbolOp_fourierModeFreq`,
  `Papers.arxiv_2205_06518.sineSymbolOp_interfaceTrace_finiteSineExpansion`: $\mathbb{C}$-linear
  pseudo-differential multiplier operator $\mathrm{Op}\{\lambda\}$ acting on transverse sine modes
  $y \mapsto \sin(s y)$ for $s \in \mathbb{S}$ and finite sine expansions.
* `Papers.arxiv_2205_06518.modeExponent`, `Papers.arxiv_2205_06518.cavityDtNSymbol`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol01`, `Papers.arxiv_2205_06518.cavityDtNSymbol10`,
  `Papers.arxiv_2205_06518.cavityDtNOp`, `Papers.arxiv_2205_06518.cavityDtNOp01`,
  `Papers.arxiv_2205_06518.cavityDtNOp10`,
  `Papers.arxiv_2205_06518.IsSubdomainDirichletNonResonant`: longitudinal mode exponent
  $\alpha(s)$,
  piecewise real cavity DtN Fourier symbol $\lambda_{ij}^{\mathrm{c,dtn}}(s)$ bridged to
  `Real.mulCot`, `Real.mulCoth`, and `Complex.coth`, DtN operators on $\Sigma_{01}, \Sigma_{10}$,
  and subdomain Dirichlet non-resonance.
* `Papers.arxiv_2205_06518.eq_cosh_add_sinh_of_isModeHelmholtzODE`,
  `Papers.arxiv_2205_06518.eq_linear_of_isModeHelmholtzODE`,
  `Papers.arxiv_2205_06518.derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero`,
  `Papers.arxiv_2205_06518.derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero`,
  `Papers.arxiv_2205_06518.schwarzNumer`, `Papers.arxiv_2205_06518.schwarzDenom`,
  `Papers.arxiv_2205_06518.schwarzConvFactorSq`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.two_step_convFactorSq`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.eq_zero_of_two_step_cavityDtNSymbol`,
  `Papers.arxiv_2205_06518.IsSchwarzStep.eq_zero_of_two_step_cavityDtNOp_sineWaveMode`: general 1D
  Helmholtz mode ODE representation on $[a, b]$, Appendix A subdomain profile and endpoint DtN
  identities, non-overlapping convergence factor $\rho^2(s)$, and exact two-step nilpotency of the
  cavity DtN operator in 1D and 2D.

## Source correspondence

* `\label{eq:fourier:rho}`,
  `\label{eq:dij}` (`ddm.tex:388–442, 569–571`): `Papers.arxiv_2205_06518.sineSymbolOp`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol`, `Papers.arxiv_2205_06518.cavityDtNSymbol01`,
  `Papers.arxiv_2205_06518.cavityDtNSymbol10`, `Papers.arxiv_2205_06518.cavityDtNOp`,
  `Papers.arxiv_2205_06518.cavityDtNOp01`, `Papers.arxiv_2205_06518.cavityDtNOp10`,
  `Papers.arxiv_2205_06518.schwarzNumer`, `Papers.arxiv_2205_06518.schwarzDenom`,
  `Papers.arxiv_2205_06518.schwarzConvFactorSq`.
* `\label{eq:alpha}` (`ddm.tex:486–494`): `Papers.arxiv_2205_06518.modeExponent`.
* `\label{sec:dtn}` (`ddm.tex:2195–2332`):
  `Papers.arxiv_2205_06518.eq_cosh_add_sinh_of_isModeHelmholtzODE`,
  `Papers.arxiv_2205_06518.eq_linear_of_isModeHelmholtzODE`,
  `Papers.arxiv_2205_06518.eq_div_sinh_of_isModeHelmholtzODE_of_left_eq_zero`,
  `Papers.arxiv_2205_06518.eq_div_sinh_of_isModeHelmholtzODE_of_right_eq_zero`,
  `Papers.arxiv_2205_06518.derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero`,
  `Papers.arxiv_2205_06518.derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.two_step_convFactorSq`,
  `Papers.arxiv_2205_06518.IsFourierModeSchwarzStep.eq_zero_of_two_step_cavityDtNSymbol`.

## Formalization Notes

* **Interface evaluation point in `\eqref{eq:ddm:fourier:bnd:x0}` (`ddm.tex:383–386` vs
  `ddm.tex:2208–2220`)**: Equation `\eqref{eq:ddm:fourier:bnd:x0}` writes
  $P_i^n(s) = \widehat{p}_i^n(0, s)$ (which corresponds to the symmetric partition $t = 1/2$ where
  $\gamma(t) = 0$), whereas Appendix A (`ddm.tex:2208–2220, 2285–2294`) derives the general-split
  profile formulas normalized so that $\widehat{p}_0^{n+1}(\gamma(t), s) = P_0^{n+1}(s)$ and
  $\widehat{p}_1^{n+1}(\gamma(t), s) = P_1^{n+1}(s)$. For $t \neq 1/2$, $x = 0$ need not lie in
  both subdomains and the Appendix A profile does not equal $P_0^{n+1}(s)$ at $x = 0$
  (`Papers.arxiv_2205_06518.zero_notMem_subdomain0_and_modeProfile_at_zero_ne_interface_witness`).
  All mode
  amplitude recurrences are therefore stated directly for the interface values at $\gamma(t)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2205_06518

open Filter Set
open scoped Real Topology

/-! ### 1. Transverse sine-mode pseudo-differential multiplier operator -/

section SineSymbolOp

private lemma integral_sin_fourierModeFreq_pnat_mul {h : ℝ} (hh : 0 < h) (m n : ℕ+) :
    ∫ y in (0 : ℝ)..h,
      Real.sin (fourierModeFreq h m * y) * Real.sin (fourierModeFreq h n * y) =
        if m = n then h / 2 else 0 := by
  let c : ℝ := Real.pi / h
  have hc : c ≠ 0 := div_ne_zero Real.pi_ne_zero hh.ne'
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero m.ne_zero
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m' : ℝ) + 1) * θ) * Real.sin (((n' : ℝ) + 1) * θ)
  have hrew : (fun y : ℝ ↦
      Real.sin (fourierModeFreq h m * y) * Real.sin (fourierModeFreq h n * y)) =
      fun y : ℝ ↦ g (c * y) := by
    ext y; dsimp only [g, c]
    rw [fourierModeFreq_def, fourierModeFreq_def, hm', hn']; push_cast; congr 2 <;> ring
  rw [hrew, intervalIntegral.integral_comp_mul_left g hc, mul_zero,
    show c * h = Real.pi by dsimp only [c]; exact div_mul_cancel₀ Real.pi hh.ne',
    smul_eq_mul, TauCeti.integral_sin_succ_mul_sin_succ]
  have hm_eq : (m : ℕ) = m' + 1 := hm'
  have hn_eq : (n : ℕ) = n' + 1 := hn'
  have hiff : m' = n' ↔ m = n := ⟨fun h ↦ PNat.eq (by omega), fun h ↦ by subst h; omega⟩
  dsimp only [c]
  split_ifs with h1 h2 h2
  · field_simp [Real.pi_ne_zero, hh.ne']
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · simp

private lemma coeff_eq_zero_of_sum_sin_eq_zero {h : ℝ} (hh : 0 < h) {s : Finset ℕ+}
    {r : ℕ+ → ℝ} (hsum : ∀ y : ℝ, ∑ m ∈ s, r m * Real.sin (fourierModeFreq h m * y) = 0)
    {n : ℕ+} (hn : n ∈ s) : r n = 0 := by
  have hint0 : ∫ y in (0 : ℝ)..h,
      (∑ m ∈ s, r m * Real.sin (fourierModeFreq h m * y)) *
        Real.sin (fourierModeFreq h n * y) = 0 := by
    simp_rw [hsum, zero_mul, intervalIntegral.integral_zero]
  have hint_sum : ∫ y in (0 : ℝ)..h,
      (∑ m ∈ s, r m * Real.sin (fourierModeFreq h m * y)) *
        Real.sin (fourierModeFreq h n * y) =
      ∑ m ∈ s, r m * ∫ y in (0 : ℝ)..h,
        Real.sin (fourierModeFreq h m * y) * Real.sin (fourierModeFreq h n * y) := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _
    · intro m _; exact (by fun_prop : Continuous _).intervalIntegrable 0 h
  rw [hint_sum] at hint0
  simp_rw [integral_sin_fourierModeFreq_pnat_mul hh, mul_ite, mul_zero] at hint0
  rw [Finset.sum_ite_eq' s n, ite_eq_left hn] at hint0
  exact (mul_eq_zero.mp hint0).resolve_right (half_pos hh).ne'

/-- For $h > 0$, the transverse sine modes $y \mapsto \sin(s_m y)$ indexed by positive mode
numbers $m \in \mathbb{N}_+$ are $\mathbb{C}$-linearly independent in $\mathbb{R} \to \mathbb{C}$.
-/
theorem linearIndependent_sine_fourierModeFreq {h : ℝ} (hh : 0 < h) :
    LinearIndependent ℂ
      (fun m : ℕ+ ↦ fun y : ℝ ↦ Complex.ofReal (Real.sin (fourierModeFreq h m * y))) := by
  rw [linearIndependent_iff']
  intro s c hc n hn
  have hre : ∀ y : ℝ, ∑ m ∈ s, (c m).re * Real.sin (fourierModeFreq h m * y) = 0 := fun y ↦ by
    have hy := congrArg Complex.re (congrFun hc y)
    rw [Finset.sum_apply, Complex.re_sum] at hy
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans hy
    change ((c m * (Real.sin (fourierModeFreq h m * y) : ℂ)).re) = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have him : ∀ y : ℝ, ∑ m ∈ s, (c m).im * Real.sin (fourierModeFreq h m * y) = 0 := fun y ↦ by
    have hy := congrArg Complex.im (congrFun hc y)
    rw [Finset.sum_apply, Complex.im_sum] at hy
    refine (Finset.sum_congr rfl fun m _ ↦ ?_).symm.trans hy
    change ((c m * (Real.sin (fourierModeFreq h m * y) : ℂ)).im) = _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  exact Complex.ext (coeff_eq_zero_of_sum_sin_eq_zero hh hre hn)
    (coeff_eq_zero_of_sum_sin_eq_zero hh him hn)

/-- The $\mathbb{C}$-linear pseudo-differential multiplier assignment $\mathrm{Op}\{\lambda\}$
mapping a Fourier symbol $\lambda : \mathbb{R} \to \mathbb{C}$ to a $\mathbb{C}$-linear operator on
$\mathbb{R} \to \mathbb{C}$ that multiplies each transverse sine mode $y \mapsto \sin(s y)$
($s \in \mathbb{S}$) by $\lambda(s)$ (returning `0` when $h \le 0$). -/
def sineSymbolOp (h : ℝ) : (ℝ → ℂ) →ₗ[ℂ] ((ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) :=
  if hh : 0 < h then
    let vec : ℕ+ → (ℝ → ℂ) := fun m y ↦ Complex.ofReal (Real.sin (fourierModeFreq h m * y))
    let V : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (Set.range vec)
    let W : Submodule ℂ (ℝ → ℂ) := V.exists_isCompl.choose
    let hVW : IsCompl V W := V.exists_isCompl.choose_spec
    let proj : (ℝ → ℂ) →ₗ[ℂ] V := V.projectionOnto W hVW
    let B : Module.Basis ℕ+ ℂ V := Module.Basis.span (linearIndependent_sine_fourierModeFreq hh)
    let targetMap : (ℝ → ℂ) →ₗ[ℂ] (ℕ+ → (ℝ → ℂ)) :=
      { toFun := fun sym m ↦ sym (fourierModeFreq h m) • vec m
        map_add' := fun sym₁ sym₂ ↦ by ext m y; simp [add_mul]
        map_smul' := fun c sym ↦ by ext m y; simp [mul_assoc] }
    let extendMap : (V →ₗ[ℂ] (ℝ → ℂ)) →ₗ[ℂ] ((ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ)) :=
      { toFun := fun T ↦ T.comp proj
        map_add' := fun T₁ T₂ ↦ by ext f y; rfl
        map_smul' := fun c T ↦ by ext f y; rfl }
    extendMap.comp ((B.constr ℂ).toLinearMap.comp targetMap)
  else 0

/-- For $h \le 0$, `sineSymbolOp h` is the zero linear map. -/
theorem sineSymbolOp_of_le_zero {h : ℝ} (hh : h ≤ 0) : sineSymbolOp h = 0 := by
  rw [sineSymbolOp, dite_eq_right hh.not_gt]

/-- Action of `sineSymbolOp h sym` on the $m$-th transverse sine mode ($m \ge 1$, $h > 0$). -/
theorem sineSymbolOp_fourierModeFreq {h : ℝ} (hh : 0 < h) (sym : ℝ → ℂ) {m : ℕ}
    (hm : 0 < m) :
    sineSymbolOp h sym (fun y ↦ Complex.ofReal (Real.sin (fourierModeFreq h m * y))) =
      fun y ↦ sym (fourierModeFreq h m) *
        Complex.ofReal (Real.sin (fourierModeFreq h m * y)) := by
  let m' : ℕ+ := ⟨m, hm⟩
  let vec : ℕ+ → (ℝ → ℂ) := fun k y ↦ Complex.ofReal (Real.sin (fourierModeFreq h k * y))
  let V : Submodule ℂ (ℝ → ℂ) := Submodule.span ℂ (Set.range vec)
  let W : Submodule ℂ (ℝ → ℂ) := V.exists_isCompl.choose
  let hVW : IsCompl V W := V.exists_isCompl.choose_spec
  let B : Module.Basis ℕ+ ℂ V := Module.Basis.span (linearIndependent_sine_fourierModeFreq hh)
  have hmem : vec m' ∈ V := Submodule.subset_span (Set.mem_range_self m')
  have hproj : V.projectionOnto W hVW (vec m') = B m' := by
    rw [Submodule.projectionOnto_apply_of_mem_left hVW hmem]
    ext y
    exact (congrFun (congrArg Subtype.val (Module.Basis.span_apply
      (linearIndependent_sine_fourierModeFreq hh) m')) y).symm
  change sineSymbolOp h sym (vec m') = _
  rw [sineSymbolOp, dite_eq_left hh]
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hproj, Module.Basis.constr_basis]; rfl

/-- Action of `sineSymbolOp h sym` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem sineSymbolOp_sine {h : ℝ} (hh : 0 < h) (sym : ℝ → ℂ) {s : ℝ}
    (hs : s ∈ fourierFreqSet h) :
    sineSymbolOp h sym (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ sym s * Complex.ofReal (Real.sin (s * y)) := by
  obtain ⟨m, hm, rfl⟩ := (mem_fourierFreqSet_iff h s).mp hs
  exact sineSymbolOp_fourierModeFreq hh sym hm

/-- Action of `sineSymbolOp h sym` on a transverse slice $y \mapsto \mathrm{finiteSineExpansion}$
at horizontal position $x$. -/
theorem sineSymbolOp_finiteSineExpansion_point2D {h : ℝ} (hh : 0 < h) (sym : ℝ → ℂ)
    (N : ℕ) (pHat : ℕ → ℝ → ℂ) (x : ℝ) :
    sineSymbolOp h sym (fun y ↦ finiteSineExpansion h N pHat (point2D x y)) =
      fun y ↦ finiteSineExpansion h N
        (fun m x' ↦ sym (fourierModeFreq h m) * pHat m x') (point2D x y) := by
  have hexp : (fun y ↦ finiteSineExpansion h N pHat (point2D x y)) =
      ∑ m ∈ Finset.Icc 1 N,
        pHat m x • (fun y : ℝ ↦ Complex.ofReal (Real.sin (fourierModeFreq h m * y))) := by
    ext y; rw [finiteSineExpansion_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sineWaveMode_point2D, Pi.smul_apply, smul_eq_mul]
  rw [hexp, map_sum]; ext y; rw [Finset.sum_apply, finiteSineExpansion_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_pos : 0 < m := Nat.succ_le_iff.mp (Finset.mem_Icc.mp hm).1
  rw [map_smul, sineSymbolOp_fourierModeFreq hh sym hm_pos, Pi.smul_apply, smul_eq_mul,
    sineWaveMode_point2D]; ring

/-- Action of `sineSymbolOp h sym` on the interface trace of `finiteSineExpansion`. -/
theorem sineSymbolOp_interfaceTrace_finiteSineExpansion {h : ℝ} (hh : 0 < h) (ℓ t : ℝ)
    (sym : ℝ → ℂ) (N : ℕ) (pHat : ℕ → ℝ → ℂ) :
    sineSymbolOp h sym (interfaceTrace ℓ t (finiteSineExpansion h N pHat)) =
      interfaceTrace ℓ t
        (finiteSineExpansion h N (fun m x ↦ sym (fourierModeFreq h m) * pHat m x)) := by
  rw [interfaceTrace_def, interfaceTrace_def]
  exact sineSymbolOp_finiteSineExpansion_point2D hh sym N pHat (interfacePos ℓ t)

end SineSymbolOp

/-! ### 2. Longitudinal mode exponent $\alpha(s)$ and cavity DtN symbol -/

section ModeExponentAndDtNSymbol

/-- The longitudinal mode exponent $\alpha(s) \in \mathbb{C}$ associated with wavenumber $k$ and
transverse frequency $s$: $-i\sqrt{k^2 - s^2}$ if $s^2 < k^2$, $0$ if $s^2 = k^2$, and
$\sqrt{s^2 - k^2}$ if $s^2 > k^2$. -/
def modeExponent (k s : ℝ) : ℂ :=
  if s ^ 2 < k ^ 2 then -Complex.I * Real.sqrt (k ^ 2 - s ^ 2)
  else if s ^ 2 = k ^ 2 then 0
  else Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2))

/-- Definitional expansion of `Papers.arxiv_2205_06518.modeExponent`. -/
theorem modeExponent_def (k s : ℝ) :
    modeExponent k s =
      if s ^ 2 < k ^ 2 then -Complex.I * Real.sqrt (k ^ 2 - s ^ 2)
      else if s ^ 2 = k ^ 2 then 0
      else Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2)) := rfl

theorem modeExponent_of_lt {k s : ℝ} (h : s ^ 2 < k ^ 2) :
    modeExponent k s = -Complex.I * Real.sqrt (k ^ 2 - s ^ 2) := ite_eq_left h

theorem modeExponent_of_eq {k s : ℝ} (h : s ^ 2 = k ^ 2) : modeExponent k s = 0 := by
  rw [modeExponent_def, ite_eq_right h.not_lt, ite_eq_left h]

theorem modeExponent_of_gt {k s : ℝ} (h : k ^ 2 < s ^ 2) :
    modeExponent k s = Complex.ofReal (Real.sqrt (s ^ 2 - k ^ 2)) := by
  rw [modeExponent_def, ite_eq_right h.not_gt, ite_eq_right h.ne']

/-- Fundamental dispersion identity $\alpha(s)^2 = s^2 - k^2$ across all three regimes. -/
@[simp, grind =] theorem modeExponent_sq (k s : ℝ) :
    modeExponent k s ^ 2 = (s : ℂ) ^ 2 - (k : ℂ) ^ 2 := by
  rcases lt_trichotomy (s ^ 2) (k ^ 2) with hlt | heq | hgt
  · rw [modeExponent_of_lt hlt, mul_pow, neg_sq, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr hlt.le)]; push_cast; ring
  · rw [modeExponent_of_eq heq]
    have heqC : (s : ℂ) ^ 2 = (k : ℂ) ^ 2 := by exact_mod_cast heq
    simp [heqC]
  · rw [modeExponent_of_gt hgt, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr hgt.le)]
    push_cast; ring

@[simp, grind =] theorem modeExponent_eq_zero_iff {k s : ℝ} :
    modeExponent k s = 0 ↔ s ^ 2 = k ^ 2 := by
  refine ⟨fun h0 ↦ ?_, modeExponent_of_eq⟩
  have hsq : modeExponent k s ^ 2 = 0 := by rw [h0, zero_pow two_ne_zero]
  rw [modeExponent_sq, sub_eq_zero] at hsq
  exact_mod_cast hsq

theorem modeExponent_ne_zero_iff {k s : ℝ} : modeExponent k s ≠ 0 ↔ s ^ 2 ≠ k ^ 2 :=
  modeExponent_eq_zero_iff.not

@[simp, grind =] theorem modeExponent_neg_right (k s : ℝ) :
    modeExponent k (-s) = modeExponent k s := by simp only [modeExponent_def, neg_sq]

@[simp, grind =] theorem modeExponent_neg_left (k s : ℝ) :
    modeExponent (-k) s = modeExponent k s := by simp only [modeExponent_def, neg_sq]

@[simp] theorem modeExponent_self (k : ℝ) : modeExponent k k = 0 := modeExponent_of_eq rfl

/-- Exact real Fourier symbol $\lambda^{\mathrm{c,dtn}}(L, k, s)$ of the Dirichlet-to-Neumann map
for a rectangular cavity strip of horizontal width $L$: $\sqrt{k^2 - s^2}\cot(L\sqrt{k^2 - s^2})$
for $s^2 < k^2$, $1/L$ for $s^2 = k^2$, and $\sqrt{s^2 - k^2}\coth(L\sqrt{s^2 - k^2})$ for
$s^2 > k^2$. -/
def cavityDtNSymbol (L k s : ℝ) : ℝ :=
  if s ^ 2 < k ^ 2 then Real.sqrt (k ^ 2 - s ^ 2) * Real.cot (L * Real.sqrt (k ^ 2 - s ^ 2))
  else if s ^ 2 = k ^ 2 then 1 / L
  else Real.sqrt (s ^ 2 - k ^ 2) * Real.coth (L * Real.sqrt (s ^ 2 - k ^ 2))

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDtNSymbol`. -/
theorem cavityDtNSymbol_def (L k s : ℝ) :
    cavityDtNSymbol L k s =
      if s ^ 2 < k ^ 2 then Real.sqrt (k ^ 2 - s ^ 2) * Real.cot (L * Real.sqrt (k ^ 2 - s ^ 2))
      else if s ^ 2 = k ^ 2 then 1 / L
      else Real.sqrt (s ^ 2 - k ^ 2) * Real.coth (L * Real.sqrt (s ^ 2 - k ^ 2)) := rfl

theorem cavityDtNSymbol_of_lt {L k s : ℝ} (h : s ^ 2 < k ^ 2) :
    cavityDtNSymbol L k s =
      Real.sqrt (k ^ 2 - s ^ 2) * Real.cot (L * Real.sqrt (k ^ 2 - s ^ 2)) := ite_eq_left h

theorem cavityDtNSymbol_of_eq {L k s : ℝ} (h : s ^ 2 = k ^ 2) : cavityDtNSymbol L k s = 1 / L := by
  rw [cavityDtNSymbol_def, ite_eq_right h.not_lt, ite_eq_left h]

theorem cavityDtNSymbol_of_gt {L k s : ℝ} (h : k ^ 2 < s ^ 2) :
    cavityDtNSymbol L k s =
      Real.sqrt (s ^ 2 - k ^ 2) * Real.coth (L * Real.sqrt (s ^ 2 - k ^ 2)) := by
  rw [cavityDtNSymbol_def, ite_eq_right h.not_gt, ite_eq_right h.ne']

@[simp, grind =] theorem cavityDtNSymbol_neg_right (L k s : ℝ) :
    cavityDtNSymbol L k (-s) = cavityDtNSymbol L k s := by simp only [cavityDtNSymbol_def, neg_sq]

@[simp, grind =] theorem cavityDtNSymbol_neg_mid (L k s : ℝ) :
    cavityDtNSymbol L (-k) s = cavityDtNSymbol L k s := by simp only [cavityDtNSymbol_def, neg_sq]

/-- Bridge to `Real.mulCot` across the propagating and cutoff regimes ($s^2 \le k^2$, $L \neq 0$).
-/
theorem cavityDtNSymbol_eq_inv_mul_mulCot {L k s : ℝ} (hL : L ≠ 0) (hs : s ^ 2 ≤ k ^ 2) :
    cavityDtNSymbol L k s = L⁻¹ * Real.mulCot (L * Real.sqrt (k ^ 2 - s ^ 2)) := by
  rcases eq_or_lt_of_le hs with heq | hlt
  · rw [cavityDtNSymbol_of_eq heq, heq, sub_self, Real.sqrt_zero, mul_zero, Real.mulCot_zero,
      mul_one, one_div]
  · have hβ : Real.sqrt (k ^ 2 - s ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hlt)).ne'
    rw [cavityDtNSymbol_of_lt hlt, Real.mulCot_eq_mul_cot (mul_ne_zero hL hβ)]; field_simp [hL]

/-- Bridge to `Real.mulCoth` across the cutoff and evanescent regimes ($k^2 \le s^2$, $L \neq 0$).
-/
theorem cavityDtNSymbol_eq_inv_mul_mulCoth {L k s : ℝ} (hL : L ≠ 0) (hs : k ^ 2 ≤ s ^ 2) :
    cavityDtNSymbol L k s = L⁻¹ * Real.mulCoth (L * Real.sqrt (s ^ 2 - k ^ 2)) := by
  rcases eq_or_lt_of_le hs with heq | hgt
  · rw [cavityDtNSymbol_of_eq heq.symm, heq, sub_self, Real.sqrt_zero, mul_zero, Real.mulCoth_zero,
      mul_one, one_div]
  · have hα : Real.sqrt (s ^ 2 - k ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hgt)).ne'
    rw [cavityDtNSymbol_of_gt hgt, Real.mulCoth_of_ne_zero (mul_ne_zero hL hα)]; field_simp [hL]

/-- Unified complex representation `(cavityDtNSymbol L k s : ℂ) = L⁻¹ * Complex.mulCoth (α(s) * L)`
valid across all three regimes whenever $L \neq 0$. -/
theorem ofReal_cavityDtNSymbol_eq_inv_mul_mulCoth {L k s : ℝ} (hL : L ≠ 0) :
    (cavityDtNSymbol L k s : ℂ) = (L : ℂ)⁻¹ * Complex.mulCoth (modeExponent k s * L) := by
  rcases le_total (s ^ 2) (k ^ 2) with hle | hge
  · rw [cavityDtNSymbol_eq_inv_mul_mulCot hL hle]
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [modeExponent_of_eq heq, heq, sub_self, Real.sqrt_zero, mul_zero, zero_mul,
        Real.mulCot_zero, Complex.mulCoth_zero]; push_cast; rfl
    · rw [modeExponent_of_lt hlt]
      have harg : -Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ) =
          -(Complex.I * ↑(L * Real.sqrt (k ^ 2 - s ^ 2))) := by push_cast; ring
      rw [harg, Complex.mulCoth_neg, Complex.mulCoth_mul_I, Complex.mulCot_ofReal]; push_cast; rfl
  · rw [cavityDtNSymbol_eq_inv_mul_mulCoth hL hge]
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [modeExponent_of_eq heq.symm, heq, sub_self, Real.sqrt_zero, mul_zero, zero_mul,
        Real.mulCoth_zero, Complex.mulCoth_zero]; push_cast; rfl
    · rw [modeExponent_of_gt hgt]
      have harg : (↑(Real.sqrt (s ^ 2 - k ^ 2)) : ℂ) * (L : ℂ) =
          ↑(L * Real.sqrt (s ^ 2 - k ^ 2)) := by push_cast; ring
      rw [harg, Complex.mulCoth_ofReal]; push_cast; rfl

/-- Unified complex hyperbolic cotangent formula
`(cavityDtNSymbol L k s : ℂ) = modeExponent k s * Complex.coth (modeExponent k s * L)` for all
non-cutoff modes $s^2 \neq k^2$. -/
theorem ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth {L k s : ℝ} (hs : s ^ 2 ≠ k ^ 2) :
    (cavityDtNSymbol L k s : ℂ) = modeExponent k s * Complex.coth (modeExponent k s * L) := by
  by_cases hL : L = 0
  · subst hL
    rcases lt_or_gt_of_ne hs with hlt | hgt
    · rw [cavityDtNSymbol_of_lt hlt, zero_mul, Real.cot_eq_cos_div_sin, Real.sin_zero, div_zero,
        mul_zero]; simp
    · rw [cavityDtNSymbol_of_gt hgt, zero_mul, Real.coth_zero, mul_zero]; simp
  · have hα : modeExponent k s ≠ 0 := modeExponent_ne_zero_iff.mpr hs
    have hL' : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    rw [ofReal_cavityDtNSymbol_eq_inv_mul_mulCoth hL,
      Complex.mulCoth_of_ne_zero (mul_ne_zero hα hL')]; field_simp [hL']

/-- For $L > 0$ and $s^2 \ge k^2$, `cavityDtNSymbol L k s` is strictly positive. -/
theorem cavityDtNSymbol_pos_of_ge {L k s : ℝ} (hL : 0 < L) (hs : k ^ 2 ≤ s ^ 2) :
    0 < cavityDtNSymbol L k s := by
  rw [cavityDtNSymbol_eq_inv_mul_mulCoth hL.ne' hs]
  exact mul_pos (inv_pos.mpr hL) (Real.mulCoth_pos _)

/-- Cavity DtN Fourier symbol $\lambda_{01}^{\mathrm{c,dtn}}(s)$ for $\Sigma_{01}$, governed by the
opposite subdomain width $\ell_{10} = (1 - t)\ell$. -/
def cavityDtNSymbol01 (ℓ t k s : ℝ) : ℝ := cavityDtNSymbol (subdomainLen10 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDtNSymbol01`. -/
theorem cavityDtNSymbol01_def (ℓ t k s : ℝ) :
    cavityDtNSymbol01 ℓ t k s = cavityDtNSymbol (subdomainLen10 ℓ t) k s := rfl

/-- Cavity DtN Fourier symbol $\lambda_{10}^{\mathrm{c,dtn}}(s)$ for $\Sigma_{10}$, governed by the
opposite subdomain width $\ell_{01} = t\ell$. -/
def cavityDtNSymbol10 (ℓ t k s : ℝ) : ℝ := cavityDtNSymbol (subdomainLen01 ℓ t) k s

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDtNSymbol10`. -/
theorem cavityDtNSymbol10_def (ℓ t k s : ℝ) :
    cavityDtNSymbol10 ℓ t k s = cavityDtNSymbol (subdomainLen01 ℓ t) k s := rfl

/-- Non-local cavity DtN transmission operator
$\mathrm{Op}\{\lambda^{\mathrm{c,dtn}}(L, k, \cdot)\}$ for a strip of height $h$ and width $L$. -/
def cavityDtNOp (h L k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  sineSymbolOp h (fun s ↦ (cavityDtNSymbol L k s : ℂ))

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDtNOp`. -/
theorem cavityDtNOp_def (h L k : ℝ) :
    cavityDtNOp h L k = sineSymbolOp h (fun s ↦ (cavityDtNSymbol L k s : ℂ)) := rfl

/-- Action of `cavityDtNOp h L k` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem cavityDtNOp_sine {h L k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityDtNOp h L k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityDtNSymbol L k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  sineSymbolOp_sine hh _ hs

/-- Optimal non-local cavity DtN operator $\mathcal{S}_{01}^{\mathrm{c,dtn}}$ on $\Sigma_{01}$. -/
def cavityDtNOp01 (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityDtNOp h (subdomainLen10 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDtNOp01`. -/
theorem cavityDtNOp01_def (ℓ h t k : ℝ) :
    cavityDtNOp01 ℓ h t k = cavityDtNOp h (subdomainLen10 ℓ t) k := rfl

/-- Action of `cavityDtNOp01 ℓ h t k` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem cavityDtNOp01_sine {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityDtNOp01 ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityDtNSymbol01 ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  cavityDtNOp_sine hh hs

/-- Optimal non-local cavity DtN operator $\mathcal{S}_{10}^{\mathrm{c,dtn}}$ on $\Sigma_{10}$. -/
def cavityDtNOp10 (ℓ h t k : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) :=
  cavityDtNOp h (subdomainLen01 ℓ t) k

/-- Definitional expansion of `Papers.arxiv_2205_06518.cavityDtNOp10`. -/
theorem cavityDtNOp10_def (ℓ h t k : ℝ) :
    cavityDtNOp10 ℓ h t k = cavityDtNOp h (subdomainLen01 ℓ t) k := rfl

/-- Action of `cavityDtNOp10 ℓ h t k` on any admissible transverse sine mode $s \in \mathbb{S}$
($h > 0$). -/
theorem cavityDtNOp10_sine {ℓ h t k s : ℝ} (hh : 0 < h) (hs : s ∈ fourierFreqSet h) :
    cavityDtNOp10 ℓ h t k (fun y ↦ Complex.ofReal (Real.sin (s * y))) =
      fun y ↦ (cavityDtNSymbol10 ℓ t k s : ℂ) * Complex.ofReal (Real.sin (s * y)) :=
  cavityDtNOp_sine hh hs

/-- Subdomain Dirichlet non-resonance at transverse frequency $s$ on a strip of width $L > 0$:
the 1D Dirichlet mode BVP on an interval of length $L$ has no nontrivial homogeneous Dirichlet
eigenmode at wavenumber $k$. -/
def IsSubdomainDirichletNonResonant (L k s : ℝ) : Prop :=
  0 < L ∧ (s ^ 2 < k ^ 2 → Real.sin (L * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0)

@[simp, grind =] theorem isSubdomainDirichletNonResonant_iff (L k s : ℝ) :
    IsSubdomainDirichletNonResonant L k s ↔
      0 < L ∧ (s ^ 2 < k ^ 2 → Real.sin (L * Real.sqrt (k ^ 2 - s ^ 2)) ≠ 0) := Iff.rfl

/-- Complex hyperbolic sine characterization of `IsSubdomainDirichletNonResonant`. -/
theorem isSubdomainDirichletNonResonant_iff_sinh_ne_zero (L k s : ℝ) :
    IsSubdomainDirichletNonResonant L k s ↔
      0 < L ∧ (s ^ 2 ≠ k ^ 2 → Complex.sinh (modeExponent k s * L) ≠ 0) := by
  rw [isSubdomainDirichletNonResonant_iff]
  refine and_congr_right fun hL ↦ ⟨fun hsin hne ↦ ?_, fun hsinh hlt ↦ ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [modeExponent_of_lt hlt]
      have harg : -Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ) =
          -(↑(L * Real.sqrt (k ^ 2 - s ^ 2)) * Complex.I) := by push_cast; ring
      rw [harg, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin, neg_ne_zero]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hsin hlt)) Complex.I_ne_zero
    · rw [modeExponent_of_gt hgt]
      have hpos : 0 < L * Real.sqrt (s ^ 2 - k ^ 2) :=
        mul_pos hL (Real.sqrt_pos.mpr (sub_pos.mpr hgt))
      have harg : (↑(Real.sqrt (s ^ 2 - k ^ 2)) : ℂ) * (L : ℂ) =
          ↑(L * Real.sqrt (s ^ 2 - k ^ 2)) := by push_cast; ring
      rw [harg, ← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr hpos).ne'
  · intro h0; apply hsinh hlt.ne; rw [modeExponent_of_lt hlt]
    have harg : -Complex.I * ↑(Real.sqrt (k ^ 2 - s ^ 2)) * (L : ℂ) =
        -(↑(L * Real.sqrt (k ^ 2 - s ^ 2)) * Complex.I) := by push_cast; ring
    rw [harg, Complex.sinh_neg, Complex.sinh_mul_I, ← Complex.ofReal_sin, h0,
      Complex.ofReal_zero, zero_mul, neg_zero]

/-- Every cutoff or evanescent mode ($k^2 \le s^2$) is Dirichlet non-resonant for $L > 0$. -/
theorem isSubdomainDirichletNonResonant_of_le {L k s : ℝ} (hL : 0 < L) (hs : k ^ 2 ≤ s ^ 2) :
    IsSubdomainDirichletNonResonant L k s := ⟨hL, fun hlt ↦ absurd hlt hs.not_gt⟩

/-- Spectral characterization of `IsSubdomainDirichletNonResonant` at transverse mode frequency
$s = (m_y + 1)\pi / h$ ($h > 0$). -/
theorem isSubdomainDirichletNonResonant_fourierModeFreq_iff {L h k : ℝ} (my : ℕ) :
    IsSubdomainDirichletNonResonant L k (fourierModeFreq h (my + 1)) ↔
      0 < L ∧ ∀ mx : ℕ, k ^ 2 ≠ cavityEigenvalue L h mx my := by
  rw [isSubdomainDirichletNonResonant_iff]
  refine and_congr_right fun hL ↦ ⟨fun hsin mx heq ↦ ?_, fun hne hlt hsin0 ↦ ?_⟩
  · rw [cavityEigenvalue_def] at heq
    have hs_eq : fourierModeFreq h (my + 1) = ((my + 1 : ℕ) : ℝ) * Real.pi / h :=
      fourierModeFreq_def h (my + 1)
    have hpos_x : 0 < ((mx + 1 : ℕ) : ℝ) * Real.pi / L := by positivity
    have hlt : fourierModeFreq h (my + 1) ^ 2 < k ^ 2 := by
      rw [hs_eq, heq]; linarith [sq_pos_of_pos hpos_x]
    have hdiff : k ^ 2 - fourierModeFreq h (my + 1) ^ 2 =
        (((mx + 1 : ℕ) : ℝ) * Real.pi / L) ^ 2 := by rw [hs_eq, heq]; ring
    apply hsin hlt
    rw [hdiff, Real.sqrt_sq hpos_x.le, mul_div_cancel₀ _ hL.ne', Real.sin_nat_mul_pi]
  · obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hsin0
    have hprod_pos : 0 < L * Real.sqrt (k ^ 2 - fourierModeFreq h (my + 1) ^ 2) :=
      mul_pos hL (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
    have hn_pos : (0 : ℤ) < n := by
      have hn_real : 0 < (n : ℝ) := by nlinarith [hn, Real.pi_pos, hprod_pos]
      exact_mod_cast hn_real
    obtain ⟨mx, rfl⟩ : ∃ mx : ℕ, n = (mx + 1 : ℕ) := ⟨Int.toNat (n - 1), by omega⟩
    apply hne mx
    rw [cavityEigenvalue_def, ← fourierModeFreq_def h (my + 1)]
    have hdiv : Real.sqrt (k ^ 2 - fourierModeFreq h (my + 1) ^ 2) =
        ((mx + 1 : ℕ) : ℝ) * Real.pi / L := by rw [eq_div_iff hL.ne']; linear_combination hn.symm
    have hsq := congrArg (· ^ 2) hdiv
    rw [Real.sq_sqrt (sub_nonneg.mpr hlt.le)] at hsq; linarith

end ModeExponentAndDtNSymbol

/-! ### 3. Appendix A: 1D mode ODE representation, endpoint DtN, and Schwarz convergence -/

section AppendixA

private lemma hasDerivAt_u_and_du_of_isModeHelmholtzODE {k s a b : ℝ} (hab : a < b) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) :
    DifferentiableOn ℝ u (Icc a b) ∧
      DifferentiableOn ℝ (derivWithin u (Icc a b)) (Icc a b) ∧
      (∀ x ∈ Ioo a b, HasDerivAt u (derivWithin u (Icc a b) x) x) ∧
      (∀ x ∈ Ioo a b,
        HasDerivAt (derivWithin u (Icc a b)) (modeExponent k s ^ 2 * u x) x) := by
  rcases (isModeHelmholtzODE_iff k s (Icc a b) u).mp hu with ⟨hc2, hode⟩
  have huniq : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hdu0' : DifferentiableOn ℝ u (Icc a b) := by
    simpa only [iteratedDerivWithin_zero] using
      hc2.differentiableOn_iteratedDerivWithin (n := 2) (m := 0) (by norm_num) huniq
  have hdu1' : DifferentiableOn ℝ (derivWithin u (Icc a b)) (Icc a b) := by
    simpa only [iteratedDerivWithin_one] using
      hc2.differentiableOn_iteratedDerivWithin (n := 2) (m := 1) (by norm_num) huniq
  refine ⟨hdu0', hdu1', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hdu0' x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · have h2 := hode x (Ioo_subset_Icc_self hx)
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one] at h2
    have hval : derivWithin (derivWithin u (Icc a b)) (Icc a b) x =
        modeExponent k s ^ 2 * u x := by rw [modeExponent_sq]; linear_combination h2
    rw [← hval]
    exact (hdu1' x (Ioo_subset_Icc_self hx)).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 hx.2)

private lemma hasDerivAt_cexp_const_mul_sub (α : ℂ) (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (α * ((y : ℂ) - a)))
      (α * Complex.exp (α * ((x : ℂ) - a))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * ((y : ℂ) - a)) α x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (a : ℂ)).const_mul α
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_ccosh_const_mul_sub (α : ℂ) (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cosh (α * ((y : ℂ) - a)))
      (α * Complex.sinh (α * ((x : ℂ) - a))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * ((y : ℂ) - a)) α x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (a : ℂ)).const_mul α
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_cosh _).comp x hlin

private lemma hasDerivAt_csinh_const_mul_sub (α : ℂ) (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sinh (α * ((y : ℂ) - a)))
      (α * Complex.cosh (α * ((x : ℂ) - a))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * ((y : ℂ) - a)) α x := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (a : ℂ)).const_mul α
  simpa [Function.comp_def, mul_comm] using (Complex.hasDerivAt_sinh _).comp x hlin

private lemma constant_on_Icc_of_hasDerivAt_Ioo {f : ℝ → ℂ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hderiv : ∀ x ∈ Ioo a b, HasDerivAt f 0 x)
    {x : ℝ} (hx : x ∈ Icc a b) : f x = f a := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · rfl
  · have hre : (f x).re = (f a).re := by
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun y ↦ (f y).re) (fun _ ↦ 0) hax
        (Complex.continuous_re.comp_continuousOn (hcont.mono (Icc_subset_Icc_right hx.2)))
        fun y hy ↦ by
          change HasDerivAt (Complex.reCLM ∘ f) 0 y
          simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
            (hderiv y ⟨hy.1, hy.2.trans_le hx.2⟩)
      have h0 : ((f x).re - (f a).re) / (x - a) = 0 := hc.symm
      rw [div_eq_zero_iff] at h0; linarith [h0.resolve_right (sub_ne_zero.mpr hax.ne')]
    have him : (f x).im = (f a).im := by
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun y ↦ (f y).im) (fun _ ↦ 0) hax
        (Complex.continuous_im.comp_continuousOn (hcont.mono (Icc_subset_Icc_right hx.2)))
        fun y hy ↦ by
          change HasDerivAt (Complex.imCLM ∘ f) 0 y
          simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt y
            (hderiv y ⟨hy.1, hy.2.trans_le hx.2⟩)
      have h0 : ((f x).im - (f a).im) / (x - a) = 0 := hc.symm
      rw [div_eq_zero_iff] at h0; linarith [h0.resolve_right (sub_ne_zero.mpr hax.ne')]
    exact Complex.ext hre him

/-- General hyperbolic representation of any solution to the 1D Helmholtz mode ODE
$u'' + (k^2 - s^2)u = 0$ on $[a, b]$ ($a < b$) for $s^2 \neq k^2$:
$u(x) = u(a)\cosh(\alpha(x - a)) + \frac{u'(a)}{\alpha}\sinh(\alpha(x - a))$. -/
theorem eq_cosh_add_sinh_of_isModeHelmholtzODE {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 ≠ k ^ 2) {u : ℝ → ℂ} (hu : IsModeHelmholtzODE k s (Icc a b) u)
    {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u a * Complex.cosh (modeExponent k s * (x - a)) +
      (derivWithin u (Icc a b) a / modeExponent k s) *
        Complex.sinh (modeExponent k s * (x - a)) := by
  let α := modeExponent k s
  have hα : α ≠ 0 := modeExponent_ne_zero_iff.mpr hs
  obtain ⟨hu_diff, hdu_diff, hdu, hddu⟩ := hasDerivAt_u_and_du_of_isModeHelmholtzODE hab hu
  let du := derivWithin u (Icc a b)
  let gp : ℝ → ℂ := fun y ↦ Complex.exp (-α * ((y : ℂ) - a)) * (du y + α * u y)
  let gm : ℝ → ℂ := fun y ↦ Complex.exp (α * ((y : ℂ) - a)) * (du y - α * u y)
  have hgp_cont : ContinuousOn gp (Icc a b) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.sub continuous_const))).continuousOn.mul
      (hdu_diff.continuousOn.add (continuousOn_const.mul hu_diff.continuousOn))
  have hgm_cont : ContinuousOn gm (Icc a b) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.sub continuous_const))).continuousOn.mul
      (hdu_diff.continuousOn.sub (continuousOn_const.mul hu_diff.continuousOn))
  have hgp_eq : gp x = gp a := constant_on_Icc_of_hasDerivAt_Ioo hgp_cont (fun y hy ↦ by
    have hsum : HasDerivAt (fun z ↦ du z + α * u z) (α ^ 2 * u y + α * du y) y :=
      (hddu y hy).add ((hdu y hy).const_mul α)
    convert (hasDerivAt_cexp_const_mul_sub (-α) a y).mul hsum using 1; ring) hx
  have hgm_eq : gm x = gm a := constant_on_Icc_of_hasDerivAt_Ioo hgm_cont (fun y hy ↦ by
    have hsum : HasDerivAt (fun z ↦ du z - α * u z) (α ^ 2 * u y - α * du y) y :=
      (hddu y hy).sub ((hdu y hy).const_mul α)
    convert (hasDerivAt_cexp_const_mul_sub α a y).mul hsum using 1; ring) hx
  have hp : du x + α * u x = Complex.exp (α * ((x : ℂ) - a)) * (du a + α * u a) := by
    have := congrArg (Complex.exp (α * ((x : ℂ) - a)) * ·) hgp_eq; dsimp only [gp] at this
    rw [← mul_assoc, ← Complex.exp_add, show α * ((x : ℂ) - a) + -α * ((x : ℂ) - a) = 0 by ring,
      Complex.exp_zero, one_mul, sub_self, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  have hm : du x - α * u x = Complex.exp (-α * ((x : ℂ) - a)) * (du a - α * u a) := by
    have := congrArg (Complex.exp (-α * ((x : ℂ) - a)) * ·) hgm_eq; dsimp only [gm] at this
    rw [← mul_assoc, ← Complex.exp_add, show -α * ((x : ℂ) - a) + α * ((x : ℂ) - a) = 0 by ring,
      Complex.exp_zero, one_mul, sub_self, mul_zero, Complex.exp_zero, one_mul] at this
    exact this
  have htwo_c : 2 * Complex.cosh (α * ((x : ℂ) - a)) =
      Complex.exp (α * ((x : ℂ) - a)) + Complex.exp (-(α * ((x : ℂ) - a))) := Complex.two_cosh _
  have htwo_s : 2 * Complex.sinh (α * ((x : ℂ) - a)) =
      Complex.exp (α * ((x : ℂ) - a)) - Complex.exp (-(α * ((x : ℂ) - a))) := Complex.two_sinh _
  have hneg : -(α * ((x : ℂ) - a)) = -α * ((x : ℂ) - a) := by ring
  rw [hneg] at htwo_c htwo_s
  change u x =
    u a * Complex.cosh (α * ((x : ℂ) - a)) + (du a / α) * Complex.sinh (α * ((x : ℂ) - a))
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hα)
  calc 2 * α * u x = (du x + α * u x) - (du x - α * u x) := by ring
    _ = Complex.exp (α * ((x : ℂ) - a)) * (du a + α * u a) -
        Complex.exp (-α * ((x : ℂ) - a)) * (du a - α * u a) := by rw [hp, hm]
    _ = α * u a * (Complex.exp (α * ((x : ℂ) - a)) + Complex.exp (-α * ((x : ℂ) - a))) +
        du a * (Complex.exp (α * ((x : ℂ) - a)) - Complex.exp (-α * ((x : ℂ) - a))) := by ring
    _ = α * u a * (2 * Complex.cosh (α * ((x : ℂ) - a))) +
        du a * (2 * Complex.sinh (α * ((x : ℂ) - a))) := by rw [htwo_c, htwo_s]
    _ = 2 * α * (u a * Complex.cosh (α * ((x : ℂ) - a)) +
        du a / α * Complex.sinh (α * ((x : ℂ) - a))) := by field_simp [hα]

/-- General first-derivative representation of any solution to the 1D Helmholtz mode ODE
$u'' + (k^2 - s^2)u = 0$ on $[a, b]$ ($a < b$) for $s^2 \neq k^2$:
$u'(x) = \alpha\,u(a)\sinh(\alpha(x - a)) + u'(a)\cosh(\alpha(x - a))$. -/
theorem derivWithin_eq_sinh_add_cosh_of_isModeHelmholtzODE {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 ≠ k ^ 2) {u : ℝ → ℂ} (hu : IsModeHelmholtzODE k s (Icc a b) u)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin u (Icc a b) x =
      u a * modeExponent k s * Complex.sinh (modeExponent k s * (x - a)) +
        derivWithin u (Icc a b) a * Complex.cosh (modeExponent k s * (x - a)) := by
  let α := modeExponent k s
  have hα : α ≠ 0 := modeExponent_ne_zero_iff.mpr hs
  let v : ℝ → ℂ := fun y ↦ u a * Complex.cosh (α * ((y : ℂ) - a)) +
    (derivWithin u (Icc a b) a / α) * Complex.sinh (α * ((y : ℂ) - a))
  have heq : EqOn u v (Icc a b) := fun y hy ↦ by
    simpa [v, α] using eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu hy
  rw [derivWithin_congr heq (heq hx)]
  have h0 := ((hasDerivAt_ccosh_const_mul_sub α a x).const_mul (u a)).add
    ((hasDerivAt_csinh_const_mul_sub α a x).const_mul (derivWithin u (Icc a b) a / α))
  have hcoef : u a * (α * Complex.sinh (α * ((x : ℂ) - a))) +
      derivWithin u (Icc a b) a / α * (α * Complex.cosh (α * ((x : ℂ) - a))) =
      u a * α * Complex.sinh (α * ((x : ℂ) - a)) +
        derivWithin u (Icc a b) a * Complex.cosh (α * ((x : ℂ) - a)) := by field_simp [hα]
  have hadd : HasDerivWithinAt v (u a * α * Complex.sinh (α * ((x : ℂ) - a)) +
      derivWithin u (Icc a b) a * Complex.cosh (α * ((x : ℂ) - a))) (Icc a b) x := by
    rw [← hcoef]; exact h0.hasDerivWithinAt
  exact hadd.derivWithin (uniqueDiffOn_Icc hab x hx)

/-- General linear representation of any solution to the cutoff 1D Helmholtz mode ODE
$u'' = 0$ ($s^2 = k^2$) on $[a, b]$ ($a < b$):
$u(x) = u(a) + u'(a)(x - a)$. -/
theorem eq_linear_of_isModeHelmholtzODE {k s a b : ℝ} (hab : a < b) (hs : s ^ 2 = k ^ 2)
    {u : ℝ → ℂ} (hu : IsModeHelmholtzODE k s (Icc a b) u) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u a + derivWithin u (Icc a b) a * (x - a) := by
  obtain ⟨hu_diff, hdu_diff, hdu, hddu⟩ := hasDerivAt_u_and_du_of_isModeHelmholtzODE hab hu
  have hα0 : modeExponent k s ^ 2 = 0 := by rw [modeExponent_of_eq hs, zero_pow two_ne_zero]
  have hdu_const : ∀ y ∈ Icc a b, derivWithin u (Icc a b) y = derivWithin u (Icc a b) a :=
    fun y hy ↦ constant_on_Icc_of_hasDerivAt_Ioo hdu_diff.continuousOn (fun z hz ↦ by
      simpa [hα0] using hddu z hz) hy
  let g : ℝ → ℂ := fun y ↦ u y - derivWithin u (Icc a b) a * ((y : ℂ) - a)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hu_diff.continuousOn.sub (continuousOn_const.mul
      (Complex.continuous_ofReal.continuousOn.sub continuousOn_const))
  have hg_eq : g x = g a := constant_on_Icc_of_hasDerivAt_Ioo hg_cont (fun z hz ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ derivWithin u (Icc a b) a * ((y : ℂ) - a))
        (derivWithin u (Icc a b) a) z := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := z)).sub_const (a : ℂ)).const_mul _
    have hsub := (hdu z hz).sub hlin
    rw [hdu_const z (Ioo_subset_Icc_self hz), sub_self] at hsub; exact hsub) hx
  dsimp only [g] at hg_eq; rw [sub_self, mul_zero, sub_zero] at hg_eq; linear_combination hg_eq

/-- Constant first derivative for any solution to the cutoff 1D Helmholtz mode ODE ($s^2 = k^2$)
on $[a, b]$ ($a < b$). -/
theorem derivWithin_eq_const_of_isModeHelmholtzODE {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 = k ^ 2) {u : ℝ → ℂ} (hu : IsModeHelmholtzODE k s (Icc a b) u)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin u (Icc a b) x = derivWithin u (Icc a b) a := by
  obtain ⟨_, hdu_diff, _, hddu⟩ := hasDerivAt_u_and_du_of_isModeHelmholtzODE hab hu
  have hα0 : modeExponent k s ^ 2 = 0 := by rw [modeExponent_of_eq hs, zero_pow two_ne_zero]
  exact constant_on_Icc_of_hasDerivAt_Ioo hdu_diff.continuousOn (fun z hz ↦ by
    simpa [hα0] using hddu z hz) hx

/-- Smoothness and ODE verification for `A * cosh (α * (x - a)) + B * sinh (α * (x - a))`. -/
theorem isModeHelmholtzODE_cosh_add_sinh (k s a b : ℝ) (hab : a < b) (A B : ℂ) :
    IsModeHelmholtzODE k s (Icc a b)
      (fun x ↦ A * Complex.cosh (modeExponent k s * (x - a)) +
        B * Complex.sinh (modeExponent k s * (x - a))) := by
  let α := modeExponent k s
  let u : ℝ → ℂ := fun x ↦ A * Complex.cosh (α * ((x : ℂ) - a)) +
    B * Complex.sinh (α * ((x : ℂ) - a))
  have haff : ContDiff ℝ 2 (fun x : ℝ ↦ α * ((x : ℂ) - a)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const)
  have hc2 : ContDiff ℝ 2 u :=
    (contDiff_const.mul ((Complex.contDiff_cosh (n := 2)).restrict_scalars ℝ |>.comp haff)).add
      (contDiff_const.mul ((Complex.contDiff_sinh (n := 2)).restrict_scalars ℝ |>.comp haff))
  have hdu : deriv u = fun x : ℝ ↦ A * α * Complex.sinh (α * ((x : ℂ) - a)) +
      B * α * Complex.cosh (α * ((x : ℂ) - a)) := by
    ext x
    convert (((hasDerivAt_ccosh_const_mul_sub α a x).const_mul A).add
      ((hasDerivAt_csinh_const_mul_sub α a x).const_mul B)).deriv using 1; ring
  have hddu : ∀ x : ℝ, deriv (deriv u) x = α ^ 2 * u x := fun x ↦ by
    rw [hdu]
    convert (((hasDerivAt_csinh_const_mul_sub α a x).const_mul (A * α)).add
      ((hasDerivAt_ccosh_const_mul_sub α a x).const_mul (B * α))).deriv using 1
    dsimp only [u]; ring
  exact isModeHelmholtzODE_of_contDiff hab hc2 fun x _ ↦ by
    rw [hddu x, show ((k : ℂ) ^ 2 - (s : ℂ) ^ 2) = -(α ^ 2) by
      dsimp only [α]; rw [modeExponent_sq]; ring]; ring

/-- Dirichlet-normalized profile on $[a, b]$ with $u(a) = 0$ ($s^2 \neq k^2$):
$u(x) = u(b)\,\frac{\sinh(\alpha(x - a))}{\sinh(\alpha(b - a))}$. -/
theorem eq_div_sinh_of_isModeHelmholtzODE_of_left_eq_zero {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 ≠ k ^ 2) (hres : IsSubdomainDirichletNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (ha : u a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u b * (Complex.sinh (modeExponent k s * (x - a)) /
      Complex.sinh (modeExponent k s * (b - a))) := by
  let α := modeExponent k s
  have hsinh_ne : Complex.sinh (α * ((b : ℂ) - a)) ≠ 0 := by
    have h0 := ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero (b - a) k s).mp hres).2 hs
    simpa [Complex.ofReal_sub] using h0
  have hform : ∀ y ∈ Icc a b,
      u y = (derivWithin u (Icc a b) a / α) * Complex.sinh (α * ((y : ℂ) - a)) := fun y hy ↦ by
    have h := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu hy
    rw [ha, zero_mul, zero_add] at h; exact h
  have hb := hform b (right_mem_Icc.mpr hab.le)
  have hx' := hform x hx
  have hdu_a : derivWithin u (Icc a b) a / α = u b / Complex.sinh (α * ((b : ℂ) - a)) := by
    rw [hb, mul_div_cancel_right₀ _ hsinh_ne]
  rw [hx', hdu_a]; ring

/-- Dirichlet-normalized profile on $[a, b]$ with $u(b) = 0$ ($s^2 \neq k^2$):
$u(x) = u(a)\,\frac{\sinh(\alpha(b - x))}{\sinh(\alpha(b - a))}$. -/
theorem eq_div_sinh_of_isModeHelmholtzODE_of_right_eq_zero {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 ≠ k ^ 2) (hres : IsSubdomainDirichletNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (hb : u b = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u a * (Complex.sinh (modeExponent k s * (b - x)) /
      Complex.sinh (modeExponent k s * (b - a))) := by
  let α := modeExponent k s
  have hsinh_ne : Complex.sinh (α * ((b : ℂ) - a)) ≠ 0 := by
    have h0 := ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero (b - a) k s).mp hres).2 hs
    simpa [Complex.ofReal_sub] using h0
  have hb_eq := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
  rw [hb] at hb_eq
  have hx_eq := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu hx
  have hcross : u x * Complex.sinh (α * ((b : ℂ) - a)) =
      u a * Complex.sinh (α * ((b : ℂ) - x)) := by
    have hadd_sub : α * ((b : ℂ) - a) - α * ((x : ℂ) - a) = α * ((b : ℂ) - x) := by ring
    calc u x * Complex.sinh (α * ((b : ℂ) - a))
        = (u a * Complex.cosh (α * ((x : ℂ) - a)) +
            derivWithin u (Icc a b) a / α * Complex.sinh (α * ((x : ℂ) - a))) *
            Complex.sinh (α * ((b : ℂ) - a)) -
          (u a * Complex.cosh (α * ((b : ℂ) - a)) +
            derivWithin u (Icc a b) a / α * Complex.sinh (α * ((b : ℂ) - a))) *
            Complex.sinh (α * ((x : ℂ) - a)) := by rw [← hx_eq, ← hb_eq]; ring
      _ = u a * (Complex.sinh (α * ((b : ℂ) - a)) * Complex.cosh (α * ((x : ℂ) - a)) -
            Complex.cosh (α * ((b : ℂ) - a)) * Complex.sinh (α * ((x : ℂ) - a))) := by ring
      _ = u a * Complex.sinh (α * ((b : ℂ) - x)) := by rw [← Complex.sinh_sub, hadd_sub]
  calc u x = (u x * Complex.sinh (α * ((b : ℂ) - a))) / Complex.sinh (α * ((b : ℂ) - a)) := by
        rw [mul_div_cancel_right₀ _ hsinh_ne]
    _ = u a * (Complex.sinh (α * ((b : ℂ) - x)) / Complex.sinh (α * ((b : ℂ) - a))) := by
        rw [hcross]; ring

/-- Interior derivative of a solution with $u(a) = 0$ ($s^2 \neq k^2$) on $[a, b]$:
$u'(x) = \alpha\,u(b)\,\frac{\cosh(\alpha(x - a))}{\sinh(\alpha(b - a))}$. -/
theorem derivWithin_eq_mul_cosh_div_sinh_of_left_eq_zero {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 ≠ k ^ 2) (hres : IsSubdomainDirichletNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (ha : u a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin u (Icc a b) x = modeExponent k s * u b *
      (Complex.cosh (modeExponent k s * (x - a)) /
        Complex.sinh (modeExponent k s * (b - a))) := by
  let α := modeExponent k s
  have hα : α ≠ 0 := modeExponent_ne_zero_iff.mpr hs
  have hsinh_ne : Complex.sinh (α * ((b : ℂ) - a)) ≠ 0 := by
    have h0 := ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero (b - a) k s).mp hres).2 hs
    simpa [Complex.ofReal_sub] using h0
  have hb := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
  have hdx := derivWithin_eq_sinh_add_cosh_of_isModeHelmholtzODE hab hs hu hx
  rw [ha, zero_mul, zero_add] at hb; rw [ha, zero_mul, zero_mul, zero_add] at hdx
  have hdu_a : derivWithin u (Icc a b) a = α * (u b / Complex.sinh (α * ((b : ℂ) - a))) := by
    apply mul_right_cancel₀ hsinh_ne
    calc derivWithin u (Icc a b) a * Complex.sinh (α * ((b : ℂ) - a))
        = α * (derivWithin u (Icc a b) a / α * Complex.sinh (α * ((b : ℂ) - a))) := by
          field_simp [hα]
      _ = α * u b := by rw [← hb]
      _ = α * (u b / Complex.sinh (α * ((b : ℂ) - a))) * Complex.sinh (α * ((b : ℂ) - a)) := by
          field_simp [hsinh_ne]
  rw [hdx, hdu_a]; ring

/-- Interior derivative of a solution with $u(b) = 0$ ($s^2 \neq k^2$) on $[a, b]$:
$u'(x) = -\alpha\,u(a)\,\frac{\cosh(\alpha(b - x))}{\sinh(\alpha(b - a))}$. -/
theorem derivWithin_eq_neg_mul_cosh_div_sinh_of_right_eq_zero {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 ≠ k ^ 2) (hres : IsSubdomainDirichletNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (hb : u b = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin u (Icc a b) x = -(modeExponent k s * u a *
      (Complex.cosh (modeExponent k s * (b - x)) /
        Complex.sinh (modeExponent k s * (b - a)))) := by
  let α := modeExponent k s
  have hα : α ≠ 0 := modeExponent_ne_zero_iff.mpr hs
  have hsinh_ne : Complex.sinh (α * ((b : ℂ) - a)) ≠ 0 := by
    have h0 := ((isSubdomainDirichletNonResonant_iff_sinh_ne_zero (b - a) k s).mp hres).2 hs
    simpa [Complex.ofReal_sub] using h0
  have hb_eq := eq_cosh_add_sinh_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
  have hdx := derivWithin_eq_sinh_add_cosh_of_isModeHelmholtzODE hab hs hu hx
  rw [hb] at hb_eq
  have hdu_a : derivWithin u (Icc a b) a * Complex.sinh (α * ((b : ℂ) - a)) =
      -(α * u a * Complex.cosh (α * ((b : ℂ) - a))) := by
    apply mul_left_cancel₀ (inv_ne_zero hα)
    have h0 : u a * Complex.cosh (α * ((b : ℂ) - a)) +
        α⁻¹ * (derivWithin u (Icc a b) a * Complex.sinh (α * ((b : ℂ) - a))) = 0 := by
      convert hb_eq.symm using 1; ring
    calc α⁻¹ * (derivWithin u (Icc a b) a * Complex.sinh (α * ((b : ℂ) - a)))
        = -(u a * Complex.cosh (α * ((b : ℂ) - a))) := by linear_combination h0
      _ = α⁻¹ * -(α * u a * Complex.cosh (α * ((b : ℂ) - a))) := by field_simp [hα]
  have harg : α * ((b : ℂ) - x) = α * ((b : ℂ) - a) - α * ((x : ℂ) - a) := by ring
  rw [hdx, harg, Complex.cosh_sub]
  apply mul_right_cancel₀ hsinh_ne
  change (u a * α * Complex.sinh (α * ((x : ℂ) - a)) +
      derivWithin u (Icc a b) a * Complex.cosh (α * ((x : ℂ) - a))) *
      Complex.sinh (α * ((b : ℂ) - a)) =
    -(α * u a * ((Complex.cosh (α * ((b : ℂ) - a)) * Complex.cosh (α * ((x : ℂ) - a)) -
        Complex.sinh (α * ((b : ℂ) - a)) * Complex.sinh (α * ((x : ℂ) - a))) /
      Complex.sinh (α * ((b : ℂ) - a)))) * Complex.sinh (α * ((b : ℂ) - a))
  rw [neg_mul, mul_assoc (α * u a), div_mul_cancel₀ _ hsinh_ne]
  calc (u a * α * Complex.sinh (α * ((x : ℂ) - a)) +
          derivWithin u (Icc a b) a * Complex.cosh (α * ((x : ℂ) - a))) *
        Complex.sinh (α * ((b : ℂ) - a))
      = u a * α * Complex.sinh (α * ((x : ℂ) - a)) * Complex.sinh (α * ((b : ℂ) - a)) +
          (derivWithin u (Icc a b) a * Complex.sinh (α * ((b : ℂ) - a))) *
            Complex.cosh (α * ((x : ℂ) - a)) := by ring
    _ = u a * α * Complex.sinh (α * ((x : ℂ) - a)) * Complex.sinh (α * ((b : ℂ) - a)) -
          α * u a * Complex.cosh (α * ((b : ℂ) - a)) * Complex.cosh (α * ((x : ℂ) - a)) := by
        rw [hdu_a]; ring
    _ = -(α * u a * (Complex.cosh (α * ((b : ℂ) - a)) * Complex.cosh (α * ((x : ℂ) - a)) -
          Complex.sinh (α * ((b : ℂ) - a)) * Complex.sinh (α * ((x : ℂ) - a)))) := by ring

/-- Cutoff-mode linear profile on $[a, b]$ with $u(a) = 0$ ($s^2 = k^2$):
$u(x) = u(b)\,\frac{x - a}{b - a}$. -/
theorem eq_div_sub_of_isModeHelmholtzODE_of_left_eq_zero {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 = k ^ 2) {u : ℝ → ℂ} (hu : IsModeHelmholtzODE k s (Icc a b) u) (ha : u a = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u b * (((x : ℂ) - a) / ((b : ℂ) - a)) := by
  have hba : ((b : ℂ) - a) ≠ 0 := by
    simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (sub_pos.mpr hab).ne'
  have hb := eq_linear_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
  have hx' := eq_linear_of_isModeHelmholtzODE hab hs hu hx
  rw [ha, zero_add] at hb hx'
  have hdu : derivWithin u (Icc a b) a = u b / ((b : ℂ) - a) := by
    rw [hb, mul_div_cancel_right₀ _ hba]
  rw [hx', hdu]; ring

/-- Cutoff-mode linear profile on $[a, b]$ with $u(b) = 0$ ($s^2 = k^2$):
$u(x) = u(a)\,\frac{b - x}{b - a}$. -/
theorem eq_div_sub_of_isModeHelmholtzODE_of_right_eq_zero {k s a b : ℝ} (hab : a < b)
    (hs : s ^ 2 = k ^ 2) {u : ℝ → ℂ} (hu : IsModeHelmholtzODE k s (Icc a b) u) (hb : u b = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    u x = u a * (((b : ℂ) - x) / ((b : ℂ) - a)) := by
  have hba : ((b : ℂ) - a) ≠ 0 := by
    simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr (sub_pos.mpr hab).ne'
  have hb' := eq_linear_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
  have hx' := eq_linear_of_isModeHelmholtzODE hab hs hu hx
  rw [hb] at hb'
  have hdu : derivWithin u (Icc a b) a = -(u a / ((b : ℂ) - a)) := by
    apply mul_right_cancel₀ hba; rw [neg_mul, div_mul_cancel₀ _ hba]; linear_combination hb'.symm
  rw [hx', hdu]; field_simp [hba]; ring

/-- Right-endpoint Dirichlet-to-Neumann identity on $[a, b]$ with $u(a) = 0$:
$u'(b) = \lambda^{\mathrm{c,dtn}}(b - a, k, s)\,u(b)$. -/
theorem derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero {k s a b : ℝ} (hab : a < b)
    (hres : IsSubdomainDirichletNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (ha : u a = 0) :
    derivWithin u (Icc a b) b = (cavityDtNSymbol (b - a) k s : ℂ) * u b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hs : s ^ 2 = k ^ 2
  · rw [cavityDtNSymbol_of_eq hs, derivWithin_eq_const_of_isModeHelmholtzODE hab hs hu
      (right_mem_Icc.mpr hab.le)]
    have hb := eq_linear_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
    rw [ha, zero_add] at hb
    have hbaC : ((b : ℂ) - a) ≠ 0 := by
      simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr hba.ne'
    push_cast; rw [hb]; field_simp [hbaC]
  · rw [derivWithin_eq_mul_cosh_div_sinh_of_left_eq_zero hab hs hres hu ha
      (right_mem_Icc.mpr hab.le), ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
      Complex.coth_def, Complex.ofReal_sub]
    ring

/-- Left-endpoint outward Dirichlet-to-Neumann identity on $[a, b]$ with $u(b) = 0$:
$-u'(a) = \lambda^{\mathrm{c,dtn}}(b - a, k, s)\,u(a)$. -/
theorem derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero {k s a b : ℝ} (hab : a < b)
    (hres : IsSubdomainDirichletNonResonant (b - a) k s) {u : ℝ → ℂ}
    (hu : IsModeHelmholtzODE k s (Icc a b) u) (hb : u b = 0) :
    -derivWithin u (Icc a b) a = (cavityDtNSymbol (b - a) k s : ℂ) * u a := by
  have hba : 0 < b - a := sub_pos.mpr hab
  by_cases hs : s ^ 2 = k ^ 2
  · rw [cavityDtNSymbol_of_eq hs]
    have hb' := eq_linear_of_isModeHelmholtzODE hab hs hu (right_mem_Icc.mpr hab.le)
    rw [hb] at hb'
    have hbaC : ((b : ℂ) - a) ≠ 0 := by
      simpa [Complex.ofReal_sub] using Complex.ofReal_ne_zero.mpr hba.ne'
    push_cast; apply mul_right_cancel₀ hbaC
    calc -derivWithin u (Icc a b) a * (↑b - ↑a) = u a := by linear_combination hb'
      _ = 1 / (↑b - ↑a) * u a * (↑b - ↑a) := by field_simp [hbaC]
  · rw [derivWithin_eq_neg_mul_cosh_div_sinh_of_right_eq_zero hab hs hres hu hb
      (left_mem_Icc.mpr hab.le), neg_neg, ofReal_cavityDtNSymbol_eq_modeExponent_mul_coth hs,
      Complex.coth_def, Complex.ofReal_sub]
    ring

/-- Numerator factor $n_{ij}(s) = \lambda_{ij} - \lambda_{ij}^{\mathrm{c,dtn}}(s)$
in `\eqref{eq:dij}`. -/
def schwarzNumer (lam dtn : ℂ) : ℂ := lam - dtn

/-- Definitional expansion of `Papers.arxiv_2205_06518.schwarzNumer`. -/
theorem schwarzNumer_def (lam dtn : ℂ) : schwarzNumer lam dtn = lam - dtn := rfl

/-- Denominator factor $d_{ij}(s) = \lambda_{ij} + \lambda_{ji}^{\mathrm{c,dtn}}(s)$
in `\eqref{eq:dij}`. -/
def schwarzDenom (lam dtnOther : ℂ) : ℂ := lam + dtnOther

/-- Definitional expansion of `Papers.arxiv_2205_06518.schwarzDenom`. -/
theorem schwarzDenom_def (lam dtnOther : ℂ) : schwarzDenom lam dtnOther = lam + dtnOther := rfl

/-- Squared non-overlapping Fourier Schwarz convergence factor $\rho^2(s)$ in
`\eqref{eq:fourier:rho}`:
$((\lambda_{01} - \lambda_{01}^{\mathrm{c,dtn}}) / (\lambda_{01} + \lambda_{10}^{\mathrm{c,dtn}}))
 ((\lambda_{10} - \lambda_{10}^{\mathrm{c,dtn}}) / (\lambda_{10} + \lambda_{01}^{\mathrm{c,dtn}}))$.
-/
def schwarzConvFactorSq (ℓ t k s : ℝ) (lam01 lam10 : ℂ) : ℂ :=
  (schwarzNumer lam01 (cavityDtNSymbol01 ℓ t k s) /
      schwarzDenom lam01 (cavityDtNSymbol10 ℓ t k s)) *
    (schwarzNumer lam10 (cavityDtNSymbol10 ℓ t k s) /
      schwarzDenom lam10 (cavityDtNSymbol01 ℓ t k s))

/-- Definitional expansion of `Papers.arxiv_2205_06518.schwarzConvFactorSq`. -/
theorem schwarzConvFactorSq_def (ℓ t k s : ℝ) (lam01 lam10 : ℂ) :
    schwarzConvFactorSq ℓ t k s lam01 lam10 =
      ((lam01 - cavityDtNSymbol01 ℓ t k s) / (lam01 + cavityDtNSymbol10 ℓ t k s)) *
        ((lam10 - cavityDtNSymbol10 ℓ t k s) / (lam10 + cavityDtNSymbol01 ℓ t k s)) := rfl

@[simp] theorem schwarzConvFactorSq_cavityDtNSymbol01 (ℓ t k s : ℝ) (lam10 : ℂ) :
    schwarzConvFactorSq ℓ t k s (cavityDtNSymbol01 ℓ t k s) lam10 = 0 := by
  simp [schwarzConvFactorSq_def]

@[simp] theorem schwarzConvFactorSq_cavityDtNSymbol10 (ℓ t k s : ℝ) (lam01 : ℂ) :
    schwarzConvFactorSq ℓ t k s lam01 (cavityDtNSymbol10 ℓ t k s) = 0 := by
  simp [schwarzConvFactorSq_def]

private lemma subdomain_interval_props {ℓ t k s : ℝ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s) :
    -ℓ / 2 < interfacePos ℓ t ∧ interfacePos ℓ t < ℓ / 2 ∧
      IsSubdomainDirichletNonResonant (interfacePos ℓ t - (-ℓ / 2)) k s ∧
      IsSubdomainDirichletNonResonant (ℓ / 2 - interfacePos ℓ t) k s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [interfacePos_def]; nlinarith [ht.1]
  · rw [interfacePos_def]; nlinarith [ht.2]
  · rwa [interfacePos_sub_neg_half]
  · rwa [half_sub_interfacePos]

/-- Single-step interface amplitude recurrence on $[-\ell/2, \gamma(t)]$ for
`IsFourierModeSchwarzStep`:
$(\lambda_{01} + \lambda_{10}^{\mathrm{c,dtn}}) P_0^{n+1} =
(\lambda_{01} - \lambda_{01}^{\mathrm{c,dtn}}) P_1^n$. -/
theorem IsFourierModeSchwarzStep.interface_rel0 {ℓ t k s : ℝ} {lam01 lam10 : ℂ}
    {u0Prev u1Prev u0Next u1Next : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1Prev)
    (hbcPrev1 : u1Prev (ℓ / 2) = 0)
    (hStep : IsFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next) :
    (lam01 + cavityDtNSymbol10 ℓ t k s) * u0Next (interfacePos ℓ t) =
      (lam01 - cavityDtNSymbol01 ℓ t k s) * u1Prev (interfacePos ℓ t) := by
  obtain ⟨hγ_lo, hγ_hi, hres0', hres1'⟩ := subdomain_interval_props hℓ ht hres0 hres1
  rcases hStep with ⟨hode0, htr0, hbc0, _, _, _⟩
  have hd0 := derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero hγ_lo hres0' hode0 hbc0
  have hd1 := derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero hγ_hi hres1' hPrev1 hbcPrev1
  rw [interfacePos_sub_neg_half] at hd0; rw [half_sub_interfacePos] at hd1
  change derivWithin u0Next (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam01 * u0Next (interfacePos ℓ t) =
      derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam01 * u1Prev (interfacePos ℓ t) at htr0
  rw [hd0, show derivWithin u1Prev (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) =
      -(cavityDtNSymbol (subdomainLen10 ℓ t) k s : ℂ) * u1Prev (interfacePos ℓ t) by
    linear_combination -hd1] at htr0
  rw [cavityDtNSymbol01_def, cavityDtNSymbol10_def]; linear_combination htr0

/-- Single-step interface amplitude recurrence on $[\gamma(t), \ell/2]$ for
`IsFourierModeSchwarzStep`:
$(\lambda_{10} + \lambda_{01}^{\mathrm{c,dtn}}) P_1^{n+1} =
(\lambda_{10} - \lambda_{10}^{\mathrm{c,dtn}}) P_0^n$. -/
theorem IsFourierModeSchwarzStep.interface_rel1 {ℓ t k s : ℝ} {lam01 lam10 : ℂ}
    {u0Prev u1Prev u0Next u1Next : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0Prev)
    (hbcPrev0 : u0Prev (-ℓ / 2) = 0)
    (hStep : IsFourierModeSchwarzStep ℓ t k s lam01 lam10 u0Prev u1Prev u0Next u1Next) :
    (lam10 + cavityDtNSymbol01 ℓ t k s) * u1Next (interfacePos ℓ t) =
      (lam10 - cavityDtNSymbol10 ℓ t k s) * u0Prev (interfacePos ℓ t) := by
  obtain ⟨hγ_lo, hγ_hi, hres0', hres1'⟩ := subdomain_interval_props hℓ ht hres0 hres1
  rcases hStep with ⟨_, _, _, hode1, htr1, hbc1⟩
  have hd1 := derivWithin_left_of_isModeHelmholtzODE_of_right_eq_zero hγ_hi hres1' hode1 hbc1
  have hd0 := derivWithin_right_of_isModeHelmholtzODE_of_left_eq_zero hγ_lo hres0' hPrev0 hbcPrev0
  rw [interfacePos_sub_neg_half] at hd0; rw [half_sub_interfacePos] at hd1
  change -derivWithin u1Next (Icc (interfacePos ℓ t) (ℓ / 2)) (interfacePos ℓ t) +
        lam10 * u1Next (interfacePos ℓ t) =
      -derivWithin u0Prev (Icc (-ℓ / 2) (interfacePos ℓ t)) (interfacePos ℓ t) +
        lam10 * u0Prev (interfacePos ℓ t) at htr1
  rw [hd1, hd0] at htr1; rw [cavityDtNSymbol01_def, cavityDtNSymbol10_def]; linear_combination htr1

/-- **Two-step non-overlapping Schwarz convergence factor formula (`\eqref{eq:fourier:rho}`).** -/
theorem IsFourierModeSchwarzStep.two_step_convFactorSq {ℓ t k s : ℝ} {lam01 lam10 : ℂ}
    {u0_0 u1_0 u0_1 u1_1 u0_2 u1_2 : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0_0)
    (hbcPrev0 : u0_0 (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1_0)
    (hbcPrev1 : u1_0 (ℓ / 2) = 0)
    (hStep1 : IsFourierModeSchwarzStep ℓ t k s lam01 lam10 u0_0 u1_0 u0_1 u1_1)
    (hStep2 : IsFourierModeSchwarzStep ℓ t k s lam01 lam10 u0_1 u1_1 u0_2 u1_2)
    (hden0 : lam01 + cavityDtNSymbol10 ℓ t k s ≠ 0)
    (hden1 : lam10 + cavityDtNSymbol01 ℓ t k s ≠ 0) :
    u0_2 (interfacePos ℓ t) = schwarzConvFactorSq ℓ t k s lam01 lam10 * u0_0 (interfacePos ℓ t) ∧
      u1_2 (interfacePos ℓ t) =
        schwarzConvFactorSq ℓ t k s lam01 lam10 * u1_0 (interfacePos ℓ t) := by
  have r0_2 := hStep2.interface_rel0 hℓ ht hres0 hres1 hStep1.2.2.2.1 hStep1.2.2.2.2.2
  have r1_1 := hStep1.interface_rel1 hℓ ht hres0 hres1 hPrev0 hbcPrev0
  have r1_2 := hStep2.interface_rel1 hℓ ht hres0 hres1 hStep1.1 hStep1.2.2.1
  have r0_1 := hStep1.interface_rel0 hℓ ht hres0 hres1 hPrev1 hbcPrev1
  rw [schwarzConvFactorSq_def]
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero hden0 hden1)
    calc (lam01 + cavityDtNSymbol10 ℓ t k s) * (lam10 + cavityDtNSymbol01 ℓ t k s) *
          u0_2 (interfacePos ℓ t)
        = (lam10 + cavityDtNSymbol01 ℓ t k s) *
            ((lam01 - cavityDtNSymbol01 ℓ t k s) * u1_1 (interfacePos ℓ t)) := by
          rw [← r0_2]; ring
      _ = (lam01 - cavityDtNSymbol01 ℓ t k s) *
            ((lam10 - cavityDtNSymbol10 ℓ t k s) * u0_0 (interfacePos ℓ t)) := by
          rw [← r1_1]; ring
      _ = (lam01 + cavityDtNSymbol10 ℓ t k s) * (lam10 + cavityDtNSymbol01 ℓ t k s) *
            (((lam01 - cavityDtNSymbol01 ℓ t k s) / (lam01 + cavityDtNSymbol10 ℓ t k s)) *
              ((lam10 - cavityDtNSymbol10 ℓ t k s) / (lam10 + cavityDtNSymbol01 ℓ t k s)) *
              u0_0 (interfacePos ℓ t)) := by field_simp [hden0, hden1]
  · apply mul_left_cancel₀ (mul_ne_zero hden0 hden1)
    calc (lam01 + cavityDtNSymbol10 ℓ t k s) * (lam10 + cavityDtNSymbol01 ℓ t k s) *
          u1_2 (interfacePos ℓ t)
        = (lam01 + cavityDtNSymbol10 ℓ t k s) *
            ((lam10 - cavityDtNSymbol10 ℓ t k s) * u0_1 (interfacePos ℓ t)) := by
          rw [← r1_2]; ring
      _ = (lam10 - cavityDtNSymbol10 ℓ t k s) *
            ((lam01 - cavityDtNSymbol01 ℓ t k s) * u1_0 (interfacePos ℓ t)) := by
          rw [← r0_1]; ring
      _ = (lam01 + cavityDtNSymbol10 ℓ t k s) * (lam10 + cavityDtNSymbol01 ℓ t k s) *
            (((lam01 - cavityDtNSymbol01 ℓ t k s) / (lam01 + cavityDtNSymbol10 ℓ t k s)) *
              ((lam10 - cavityDtNSymbol10 ℓ t k s) / (lam10 + cavityDtNSymbol01 ℓ t k s)) *
              u1_0 (interfacePos ℓ t)) := by field_simp [hden0, hden1]

/-- **Exact two-step nilpotency of the optimal cavity DtN symbol in 1D.** -/
theorem IsFourierModeSchwarzStep.eq_zero_of_two_step_cavityDtNSymbol {ℓ t k s : ℝ}
    {u0_0 u1_0 u0_1 u1_1 u0_2 u1_2 : ℝ → ℂ} (hℓ : 0 < ℓ) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0_0)
    (hbcPrev0 : u0_0 (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1_0)
    (hbcPrev1 : u1_0 (ℓ / 2) = 0)
    (hStep1 : IsFourierModeSchwarzStep ℓ t k s
      (cavityDtNSymbol01 ℓ t k s) (cavityDtNSymbol10 ℓ t k s) u0_0 u1_0 u0_1 u1_1)
    (hStep2 : IsFourierModeSchwarzStep ℓ t k s
      (cavityDtNSymbol01 ℓ t k s) (cavityDtNSymbol10 ℓ t k s) u0_1 u1_1 u0_2 u1_2)
    (hsum : (cavityDtNSymbol01 ℓ t k s : ℂ) + cavityDtNSymbol10 ℓ t k s ≠ 0) :
    (∀ x ∈ Icc (-ℓ / 2) (interfacePos ℓ t), u0_2 x = 0) ∧
      (∀ x ∈ Icc (interfacePos ℓ t) (ℓ / 2), u1_2 x = 0) := by
  have hsum' : (cavityDtNSymbol10 ℓ t k s : ℂ) + cavityDtNSymbol01 ℓ t k s ≠ 0 := by rwa [add_comm]
  obtain ⟨hu0_γ, hu1_γ⟩ := hStep1.two_step_convFactorSq hℓ ht hres0 hres1 hPrev0 hbcPrev0
    hPrev1 hbcPrev1 hStep2 hsum hsum'
  rw [schwarzConvFactorSq_cavityDtNSymbol01, zero_mul] at hu0_γ hu1_γ
  obtain ⟨hγ_lo, hγ_hi, hres0', hres1'⟩ := subdomain_interval_props hℓ ht hres0 hres1
  constructor
  · intro x hx
    by_cases hs : s ^ 2 = k ^ 2
    · rw [eq_div_sub_of_isModeHelmholtzODE_of_left_eq_zero hγ_lo hs hStep2.1 hStep2.2.2.1 hx,
        hu0_γ, zero_mul]
    · rw [eq_div_sinh_of_isModeHelmholtzODE_of_left_eq_zero hγ_lo hs hres0' hStep2.1
        hStep2.2.2.1 hx, hu0_γ, zero_mul]
  · intro x hx
    by_cases hs : s ^ 2 = k ^ 2
    · rw [eq_div_sub_of_isModeHelmholtzODE_of_right_eq_zero hγ_hi hs hStep2.2.2.2.1
        hStep2.2.2.2.2.2 hx, hu1_γ, zero_mul]
    · rw [eq_div_sinh_of_isModeHelmholtzODE_of_right_eq_zero hγ_hi hs hres1' hStep2.2.2.2.1
        hStep2.2.2.2.2.2 hx, hu1_γ, zero_mul]

/-- **Two-dimensional exact two-step nilpotency of `cavityDtNOp01` and `cavityDtNOp10` on
transverse sine modes.** -/
theorem IsSchwarzStep.eq_zero_of_two_step_cavityDtNOp_sineWaveMode {ℓ h t k s : ℝ}
    {u0_0 u1_0 u0_1 u1_1 u0_2 u1_2 : ℝ → ℂ} (hℓ : 0 < ℓ) (hh : 0 < h)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ fourierFreqSet h)
    (hres0 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s)
    (hres1 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s)
    (hu0_0 : ContDiff ℝ 2 u0_0) (hu1_0 : ContDiff ℝ 2 u1_0)
    (hu0_1 : ContDiff ℝ 2 u0_1) (hu1_1 : ContDiff ℝ 2 u1_1)
    (hu0_2 : ContDiff ℝ 2 u0_2) (hu1_2 : ContDiff ℝ 2 u1_2)
    (hPrev0 : IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0_0)
    (hbcPrev0 : u0_0 (-ℓ / 2) = 0)
    (hPrev1 : IsModeHelmholtzODE k s (Icc (interfacePos ℓ t) (ℓ / 2)) u1_0)
    (hbcPrev1 : u1_0 (ℓ / 2) = 0)
    (hStep1 : IsSchwarzStep ℓ h t k (cavityDtNOp01 ℓ h t k) (cavityDtNOp10 ℓ h t k) 0
      (sineWaveMode s u0_0) (sineWaveMode s u1_0)
      (sineWaveMode s u0_1) (sineWaveMode s u1_1))
    (hStep2 : IsSchwarzStep ℓ h t k (cavityDtNOp01 ℓ h t k) (cavityDtNOp10 ℓ h t k) 0
      (sineWaveMode s u0_1) (sineWaveMode s u1_1)
      (sineWaveMode s u0_2) (sineWaveMode s u1_2))
    (hsum : (cavityDtNSymbol01 ℓ t k s : ℂ) + cavityDtNSymbol10 ℓ t k s ≠ 0) :
    (∀ q ∈ subdomain0 ℓ h t, sineWaveMode s u0_2 q = 0) ∧
      (∀ q ∈ subdomain1 ℓ h t, sineWaveMode s u1_2 q = 0) := by
  have hm1 := (isSchwarzStep_sineWaveMode_iff_isFourierModeSchwarzStep hℓ hh ht hs hu0_0 hu1_0
    hu0_1 hu1_1 (cavityDtNOp01_sine hh hs) (cavityDtNOp10_sine hh hs)).mp hStep1
  have hm2 := (isSchwarzStep_sineWaveMode_iff_isFourierModeSchwarzStep hℓ hh ht hs hu0_1 hu1_1
    hu0_2 hu1_2 (cavityDtNOp01_sine hh hs) (cavityDtNOp10_sine hh hs)).mp hStep2
  obtain ⟨hz0, hz1⟩ := hm1.eq_zero_of_two_step_cavityDtNSymbol hℓ ht hres0 hres1 hPrev0 hbcPrev0
    hPrev1 hbcPrev1 hm2 hsum
  exact ⟨fun q hq ↦ by simp [sineWaveMode_apply, hz0 (q 0) ⟨hq.1, hq.2.1⟩],
    fun q hq ↦ by simp [sineWaveMode_apply, hz1 (q 0) ⟨hq.1, hq.2.1⟩]⟩

/-- Witness for Source Erratum 1: on the non-resonant cavity $\ell = 4, h = \pi, t = 1/4, k = 1$
with admissible mode $s = \pi / h = 1 \in \mathbb{S}$, the center line $x = 0$ lies strictly
outside $\Omega_0 = [-2, -1] \times [0, \pi]$ and the normalized Appendix A profile evaluates away
from $P_0$ at $x = 0$. -/
theorem zero_notMem_subdomain0_and_modeProfile_at_zero_ne_interface_witness :
    let ℓ : ℝ := 4
    let h : ℝ := Real.pi
    let t : ℝ := 1 / 4
    let k : ℝ := 1
    let s : ℝ := fourierModeFreq h 1
    let u0 : ℝ → ℂ := fun x ↦ (x : ℂ) + 2
    0 < ℓ ∧ 0 < h ∧ t ∈ Ioo (0 : ℝ) 1 ∧ 0 < k ∧
      IsNonResonantWavenumber ℓ h k ∧ s ∈ fourierFreqSet h ∧
      IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s ∧
      IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s ∧
      point2D 0 (h / 2) ∉ subdomain0 ℓ h t ∧
      IsModeHelmholtzODE k s (Icc (-ℓ / 2) (interfacePos ℓ t)) u0 ∧
      u0 (-ℓ / 2) = 0 ∧
      u0 0 ≠ u0 (interfacePos ℓ t) := by
  intro ℓ h t k s u0
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs_eq : s = 1 := by
    dsimp [s, h]; rw [fourierModeFreq_def]; field_simp [hpi.ne']; norm_num
  have hγ : interfacePos ℓ t = -1 := by rw [interfacePos_def]; norm_num [ℓ, t]
  have hnonres : IsNonResonantWavenumber ℓ h k := by
    rw [isNonResonantWavenumber_iff]; intro mx my
    rw [cavityEigenvalue_def]; dsimp only [ℓ, h, k]
    have hmx_pos : (0 : ℝ) < ((mx + 1 : ℕ) : ℝ) * Real.pi / 4 := by positivity
    have hmy_ge : (1 : ℝ) ≤ ((my + 1 : ℕ) : ℝ) * Real.pi / Real.pi := by
      rw [mul_div_cancel_right₀ _ hpi.ne']
      exact_mod_cast Nat.succ_pos my
    have hy_sq : (1 : ℝ) ≤ (((my + 1 : ℕ) : ℝ) * Real.pi / Real.pi) ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hmx_pos]
  have hres01 : IsSubdomainDirichletNonResonant (subdomainLen01 ℓ t) k s := by
    rw [isSubdomainDirichletNonResonant_iff, subdomainLen01_def, hs_eq]
    exact ⟨by norm_num [ℓ, t], fun hlt ↦ absurd hlt (by norm_num [k])⟩
  have hres10 : IsSubdomainDirichletNonResonant (subdomainLen10 ℓ t) k s := by
    rw [isSubdomainDirichletNonResonant_iff, subdomainLen10_def, hs_eq]
    exact ⟨by norm_num [ℓ, t], fun hlt ↦ absurd hlt (by norm_num [k])⟩
  refine ⟨by norm_num [ℓ], hpi, ⟨by norm_num [t], by norm_num [t]⟩, by norm_num [k],
    hnonres, fourierModeFreq_mem_fourierFreqSet h zero_lt_one, hres01, hres10, ?_, ?_, ?_, ?_⟩
  · simp [mem_subdomain0_iff, hγ]
  · have hc2 : ContDiff ℝ 2 u0 := Complex.ofRealCLM.contDiff.add contDiff_const
    have hdu : deriv u0 = fun _ ↦ (1 : ℂ) := by
      ext x; change deriv (fun y : ℝ ↦ (y : ℂ) + 2) x = 1
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const (2 : ℂ)).deriv
    exact isModeHelmholtzODE_of_contDiff (by dsimp only [ℓ]; rw [hγ]; norm_num) hc2 fun x _ ↦ by
      rw [hdu, deriv_const, hs_eq]; norm_num [k]
  · norm_num [u0, ℓ]
  · rw [hγ]; norm_num [u0]

end AppendixA

end Papers.arxiv_2205_06518

end
