module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih Yu Chang, "Random Parametrization Double Tensors Integrals and Their Applications",
arXiv:2205.03523 (v1), https://arxiv.org/abs/2205.03523. Original paper copyright (c) 2022 Shih Yu
Chang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2205_03523.FourierBounds
public import Papers.arxiv_2205_03523.SymbolSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Log-Ratio Fourier and Laplace Symbol Bounds

Formalizes projective symbol-norm bounds and $\Psi_U$ membership for bivariate functions of
logarithmic ratios $(x, y) \mapsto g(\log(\gamma(x) / \kappa(y)))$ represented via Fourier and
bilateral Laplace integrals in `arXiv:2205.03523v1`:

* `fourierChar`, `logRatioChar`, `logRatioChar_eq_cpow`, `fourierChar_log_div`, `posClamp`,
  `lipschitzWith_log_posClamp`, `uniformContinuous_log_posClamp`: oscillatory characters,
  imaginary-power factors $(\gamma(x))^{i s} (\kappa(y))^{-i s}$, and lower-clamped positive maps.
* `cor1_fourier_psiNorm_le_l1`, `cor1_fourier_psiNorm_le`, `cor1_fourier_psiNorm_le_of_hasDerivAt`,
  `cor1_fourier_psiNorm_le_real`, `cor1_fourier_memPsiU_of_l1`, `cor1_fourier_memPsiU`,
  `cor1_fourier_memPsiU_of_hasDerivAt`, `cor1_fourier_memPsiU_real`: Fourier log-ratio symbol
  norm bounds and $\Psi_U$ membership.
* `cor2_laplace_psiNorm_le_l1`, `cor2_laplace_psiNorm_le_repaired`,
  `cor2_laplace_psiNorm_le_repaired_max`, `erratum_cor2_laplace_counterexample`: bilateral Laplace
  log-ratio bounds and undamped-norm counterexample.

## Source correspondence

* Section 3 (`\label{cor:bound for psi norm Fourier}`, lines 440–490): `fourierChar`,
  `logRatioChar`,
  `logRatioChar_eq_cpow`, `fourierChar_log_div`, `cor1_fourier_psiNorm_le_l1`,
  `cor1_fourier_psiNorm_le`, `cor1_fourier_psiNorm_le_of_hasDerivAt`,
  `cor1_fourier_psiNorm_le_real`, `cor1_fourier_memPsiU_of_l1`, `cor1_fourier_memPsiU`.
* Section 3 (`\label{thm:bound for psi norm Laplace}`, lines 492–542): `cor2_laplace_psiNorm_le_l1`,
  `cor2_laplace_psiNorm_le_repaired`, `cor2_laplace_psiNorm_le_repaired_max`,
  `erratum_cor2_laplace_counterexample`.

## Formalization Notes

* In `\label{thm:bound for psi norm Laplace}` (`\label{eq1:thm:bound for psi norm Laplace}`,
  line 511, and step $\le_2$ on line 536 of `arXiv:2205.03523v1`),
  $g(t) = \int_{\mathbb{R}} \tilde{g}(s) e^{\alpha t + i t s}\,\mathrm{d}s$ makes $\tilde{g}$ the
  Fourier synthesis density of $h(t) = e^{-\alpha t} g(t)$, whereas step $\le_2$ applies
  `\label{lma:FT bound}` to $g$ itself. Taking $\alpha = 1$,
  $h(t) = (1 - (t + 4)^2)^2 \mathbf{1}_{[-5, -3]}(t)$, $g(t) = e^t h(t)$, $\gamma \equiv 1$, and
  $\kappa \equiv e^4$ gives $\|\psi\|_\Psi = e^{-4}$ while the literal right-hand side is at most
  $10 e^{-7} < e^{-4}$ (`erratum_cor2_laplace_counterexample`). Both the $L^1$ bound on line 534
  (`cor2_laplace_psiNorm_le_l1`) and the damped $H^1(\mathbb{R})$ bound
  (`cor2_laplace_psiNorm_le_repaired`, `cor2_laplace_psiNorm_le_repaired_max`) hold under standard
  Lean axioms.
-/

public section

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2205_03523

/-! ### Oscillatory Characters, Log-Ratio Factors, and Clamped Positive Maps -/

/-- The univariate oscillatory character $t \mapsto \exp(i s t)$ at angular frequency $s$. -/
noncomputable def fourierChar (s t : ℝ) : ℂ := Complex.exp (Complex.I * (s : ℂ) * (t : ℂ))

/-- Explicit formula for `fourierChar`. -/
theorem fourierChar_def (s t : ℝ) :
    fourierChar s t = Complex.exp (Complex.I * (s : ℂ) * (t : ℂ)) := by rfl

@[simp, grind =] theorem fourierChar_zero_left (t : ℝ) : fourierChar 0 t = 1 := by
  simp [fourierChar_def]

@[simp, grind =] theorem fourierChar_zero_right (s : ℝ) : fourierChar s 0 = 1 := by
  simp [fourierChar_def]

/-- Symmetry of `fourierChar` in frequency and spatial arguments. -/
theorem fourierChar_comm (s t : ℝ) : fourierChar s t = fourierChar t s := by
  rw [fourierChar_def, fourierChar_def]; congr 1; ring

/-- Every value of `fourierChar` lies on the unit circle in $\mathbb{C}$. -/
@[simp, grind =] theorem norm_fourierChar (s t : ℝ) : ‖fourierChar s t‖ = 1 := by
  rw [fourierChar_def, show Complex.I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- For every $s \in \mathbb{R}$, `fourierChar s` is a bounded univariate function. -/
theorem isBoundedFunc_fourierChar (s : ℝ) : IsBoundedFunc (fourierChar s) :=
  isBoundedFunc_of_bound (C := 1) fun t ↦ (norm_fourierChar s t).le

/-- For every $s \in \mathbb{R}$, `fourierChar s` has unit supremum norm. -/
@[simp, grind =] theorem funcSupNorm_fourierChar (s : ℝ) : funcSupNorm (fourierChar s) = 1 :=
  le_antisymm (funcSupNorm_le_of_bound fun t ↦ (norm_fourierChar s t).le)
    ((norm_fourierChar s 0).symm.le.trans
      (norm_apply_le_funcSupNorm (isBoundedFunc_fourierChar s) 0))

/-- Addition law for `fourierChar` in the spatial variable. -/
theorem fourierChar_add (s t₁ t₂ : ℝ) :
    fourierChar s (t₁ + t₂) = fourierChar s t₁ * fourierChar s t₂ := by
  rw [fourierChar_def, fourierChar_def, fourierChar_def, ← Complex.exp_add]; congr 1
  push_cast; ring

/-- Negating the spatial argument of `fourierChar` negates the frequency argument. -/
theorem fourierChar_neg_right (s t : ℝ) : fourierChar s (-t) = fourierChar (-s) t := by
  rw [fourierChar_def, fourierChar_def]; congr 1; push_cast; ring

/-- Subtraction factorization $\exp(i s (t_1 - t_2)) = \exp(i s t_1) \exp(-i s t_2)$. -/
theorem fourierChar_sub (s t₁ t₂ : ℝ) :
    fourierChar s (t₁ - t₂) = fourierChar s t₁ * fourierChar (-s) t₂ := by
  rw [sub_eq_add_neg, fourierChar_add, fourierChar_neg_right]

private lemma hasDerivAt_fourierChar (s t : ℝ) :
    HasDerivAt (fourierChar s) (Complex.I * (s : ℂ) * fourierChar s t) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ Complex.I * (s : ℂ) * (u : ℂ)) (Complex.I * (s : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (s : ℂ))
  exact (hlin.cexp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦
    (fourierChar_def s u).symm)).congr_deriv (by rw [fourierChar_def]; ring)

/-- For every $s \in \mathbb{R}$, `fourierChar s` is Lipschitz with constant $\|s\|_+ = |s|$. -/
theorem lipschitzWith_fourierChar (s : ℝ) : LipschitzWith ‖s‖₊ (fourierChar s) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_fourierChar s t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_fourierChar s t).deriv, ← NNReal.coe_le_coe]
  simp only [coe_nnNorm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, norm_fourierChar,
    mul_one, le_rfl]

/-- The log-ratio character $x \mapsto \exp(i s \log \gamma(x))$ at frequency $s \in \mathbb{R}$. -/
noncomputable def logRatioChar (γ : ℝ → ℝ) (s x : ℝ) : ℂ := fourierChar s (Real.log (γ x))

/-- Explicit formula for `logRatioChar`. -/
theorem logRatioChar_def (γ : ℝ → ℝ) (s x : ℝ) :
    logRatioChar γ s x = fourierChar s (Real.log (γ x)) := by rfl

/-- When $\gamma(x) > 0$, `logRatioChar γ s x` equals the complex power $(\gamma(x))^{i s}$. -/
theorem logRatioChar_eq_cpow {γ : ℝ → ℝ} {x : ℝ} (hγ : 0 < γ x) (s : ℝ) :
    logRatioChar γ s x = (γ x : ℂ) ^ (Complex.I * (s : ℂ)) := by
  rw [logRatioChar_def, fourierChar_def,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hγ.ne'), ← Complex.ofReal_log hγ.le]
  congr 1; ring

/-- When $\kappa(y) > 0$, `logRatioChar κ (-s) y` equals the complex power $(\kappa(y))^{-i s}$. -/
theorem logRatioChar_neg_eq_cpow {κ : ℝ → ℝ} {y : ℝ} (hκ : 0 < κ y) (s : ℝ) :
    logRatioChar κ (-s) y = (κ y : ℂ) ^ (-Complex.I * (s : ℂ)) := by
  rw [logRatioChar_eq_cpow hκ (-s)]; congr 1; push_cast; ring

/-- Every value of `logRatioChar` has unit modulus. -/
@[simp, grind =] theorem norm_logRatioChar (γ : ℝ → ℝ) (s x : ℝ) : ‖logRatioChar γ s x‖ = 1 := by
  rw [logRatioChar_def, norm_fourierChar]

/-- For every $\gamma$ and $s \in \mathbb{R}$, `logRatioChar γ s` is a bounded univariate map. -/
theorem isBoundedFunc_logRatioChar (γ : ℝ → ℝ) (s : ℝ) : IsBoundedFunc (logRatioChar γ s) :=
  isBoundedFunc_of_bound (C := 1) fun x ↦ (norm_logRatioChar γ s x).le

/-- For every $\gamma$ and $s \in \mathbb{R}$, `logRatioChar γ s` has unit supremum norm. -/
@[simp, grind =] theorem funcSupNorm_logRatioChar (γ : ℝ → ℝ) (s : ℝ) :
    funcSupNorm (logRatioChar γ s) = 1 :=
  le_antisymm (funcSupNorm_le_of_bound fun x ↦ (norm_logRatioChar γ s x).le)
    ((norm_logRatioChar γ s 0).symm.le.trans
      (norm_apply_le_funcSupNorm (isBoundedFunc_logRatioChar γ s) 0))

/-- Multiplicative separation of `fourierChar` at $\log(\gamma(x) / \kappa(y))$ for
$\gamma(x) > 0$ and $\kappa(y) > 0$. -/
theorem fourierChar_log_div {γ κ : ℝ → ℝ} {x y : ℝ} (hγ : 0 < γ x) (hκ : 0 < κ y) (s : ℝ) :
    fourierChar s (Real.log (γ x / κ y)) = logRatioChar γ s x * logRatioChar κ (-s) y := by
  rw [Real.log_div hγ.ne' hκ.ne', fourierChar_sub, ← logRatioChar_def, ← logRatioChar_def]

/-- Lower-clamped positive map $x \mapsto \max(x, \varepsilon)$ at threshold $\varepsilon$. -/
def posClamp (ε x : ℝ) : ℝ := max x ε

/-- Explicit formula for `posClamp`. -/
theorem posClamp_def (ε x : ℝ) : posClamp ε x = max x ε := by rfl

/-- `posClamp ε x` is bounded below by $\varepsilon$. -/
theorem le_posClamp (ε x : ℝ) : ε ≤ posClamp ε x := le_max_right x ε

/-- `posClamp ε x` dominates $x$. -/
theorem self_le_posClamp (ε x : ℝ) : x ≤ posClamp ε x := le_max_left x ε

/-- For $\varepsilon > 0$, `posClamp ε x` is strictly positive. -/
theorem posClamp_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < posClamp ε x :=
  hε.trans_le (le_posClamp ε x)

/-- On $[\varepsilon, \infty)$, `posClamp ε` acts as the identity. -/
@[simp, grind =] theorem posClamp_eq_self {ε x : ℝ} (hx : ε ≤ x) : posClamp ε x = x :=
  max_eq_left hx

/-- On $(-\infty, \varepsilon]$, `posClamp ε` evaluates to $\varepsilon$. -/
theorem posClamp_eq_of_le {ε x : ℝ} (hx : x ≤ ε) : posClamp ε x = ε := max_eq_right hx

/-- For every $\varepsilon \in \mathbb{R}$, `posClamp ε` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_posClamp (ε : ℝ) : LipschitzWith 1 (posClamp ε) := by
  rw [show posClamp ε = fun x ↦ max x ε from funext (posClamp_def ε)]
  simpa using LipschitzWith.id.max (LipschitzWith.const ε)

private lemma abs_log_sub_le_inv_mul_of_le {ε u v : ℝ} (hε : 0 < ε) (hu : ε ≤ u) (hv : ε ≤ v) :
    |Real.log u - Real.log v| ≤ ε⁻¹ * |u - v| := by
  have hord : ∀ {a b : ℝ}, ε ≤ a → a ≤ b → |Real.log a - Real.log b| ≤ ε⁻¹ * |a - b| := by
    intro a b ha hab
    have ha_pos : 0 < a := hε.trans_le ha
    have hb_pos : 0 < b := ha_pos.trans_le hab
    rw [abs_sub_comm, (Real.log_div hb_pos.ne' ha_pos.ne').symm,
      abs_of_nonneg (Real.log_nonneg ((one_le_div ha_pos).mpr hab)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
    calc Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
      _ = (b - a) / a := div_sub_one ha_pos.ne'
      _ ≤ (b - a) / ε := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hε ha
      _ = ε⁻¹ * (b - a) := div_eq_inv_mul _ _
  rcases le_total u v with huv | hvu
  · exact hord hu huv
  · rw [abs_sub_comm, abs_sub_comm u v]; exact hord hv hvu

/-- For $\varepsilon > 0$, $x \mapsto \log(\mathrm{posClamp}\,\varepsilon\,x)$ is
$\varepsilon^{-1}$-Lipschitz. -/
theorem lipschitzWith_log_posClamp {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩ (fun x ↦ Real.log (posClamp ε x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact (abs_log_sub_le_inv_mul_of_le hε (le_posClamp ε x) (le_posClamp ε y)).trans
    (mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (lipschitzWith_posClamp ε).dist_le_mul x y)
      (inv_nonneg.mpr hε.le))

/-- For $\varepsilon > 0$, $x \mapsto \log(\mathrm{posClamp}\,\varepsilon\,x)$ is uniformly
continuous on $\mathbb{R}$. -/
theorem uniformContinuous_log_posClamp {ε : ℝ} (hε : 0 < ε) :
    UniformContinuous (fun x ↦ Real.log (posClamp ε x)) :=
  (lipschitzWith_log_posClamp hε).uniformContinuous

/-! ### Fourier Log-Ratio Symbol Norm Bounds and $\Psi_U$ Membership -/

private lemma aestronglyMeasurable_logRatioChar (γ : ℝ → ℝ) (x : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ logRatioChar γ s x) volume :=
  (show Continuous fun s : ℝ ↦ logRatioChar γ s x by
    simp_rw [logRatioChar_def, fourierChar_def]; fun_prop).aestronglyMeasurable

private lemma aestronglyMeasurable_logRatioChar_neg (κ : ℝ → ℝ) (y : ℝ) :
    AEStronglyMeasurable (fun s : ℝ ↦ logRatioChar κ (-s) y) volume :=
  (show Continuous fun s : ℝ ↦ logRatioChar κ (-s) y by
    simp_rw [logRatioChar_def, fourierChar_def]; fun_prop).aestronglyMeasurable

/-- Projective symbol-norm $L^1$ bound for Fourier-synthesized log-ratio symbols: if
$g(t) = \int_{\mathbb{R}} \tilde{g}(s) e^{i t s}\,\mathrm{d}s$ with $\tilde{g} \in L^1(\mathbb{R})$
and $\gamma, \kappa : \mathbb{R} \to (0, \infty)$, then
$\psi(x, y) = g(\log(\gamma(x) / \kappa(y)))$ satisfies
$\psi \in \Psi$ and $\|\psi\|_\Psi \le \int_{\mathbb{R}} \|\tilde{g}(s)\|\,\mathrm{d}s$. -/
theorem cor1_fourier_psiNorm_le_l1 {g gTilde : ℝ → ℂ} {γ κ : ℝ → ℝ}
    (hgTilde : Integrable gTilde volume)
    (hg : ∀ t : ℝ, g t = ∫ s : ℝ, gTilde s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y) :
    MemPsi (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ∧
      psiNorm (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ≤ ∫ s : ℝ, ‖gTilde s‖ := by
  obtain ⟨hmem, hle⟩ := thm1_psiNorm_le_l1 (g := g) (gTilde := gTilde)
    (K := fun s t ↦ Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
    (β := fun p ↦ Real.log (γ p.1 / κ p.2)) (fA := logRatioChar γ)
    (fB := fun s y ↦ logRatioChar κ (-s) y) (cA := 1) (cB := 1) zero_le_one zero_le_one hgTilde
    (aestronglyMeasurable_logRatioChar γ) (aestronglyMeasurable_logRatioChar_neg κ)
    (fun s ↦ ⟨isBoundedFunc_logRatioChar γ s, (funcSupNorm_logRatioChar γ s).le⟩)
    (fun s ↦ ⟨isBoundedFunc_logRatioChar κ (-s), (funcSupNorm_logRatioChar κ (-s)).le⟩)
    (fun t ↦ by rw [hg t]; congr 1; ext s; exact mul_comm _ _)
    (fun s x y ↦ by rw [← fourierChar_log_div (hγ x) (hκ y) s, fourierChar_def]; congr 1; ring)
  exact ⟨hmem, hle.trans_eq (by ring)⟩

/-- Projective symbol-norm $H^1(\mathbb{R})$ bound for log-ratio symbols under
$g(b) - g(a) = \int_a^b dg(t)\,\mathrm{d}t$ with $g, dg \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem cor1_fourier_psiNorm_le {g dg : ℝ → ℂ} {γ κ : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y) :
    MemPsi (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ∧
      psiNorm (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ≤ fourierBoundInf g dg := by
  obtain ⟨hint, hl1⟩ := fourierSynthesisDensity_l1_bound hg hdg hftc
  obtain ⟨hmem, hpsi⟩ := cor1_fourier_psiNorm_le_l1 hint
    (eq_integral_fourierSynthesisDensity hg hdg hftc) hγ hκ
  exact ⟨hmem, hpsi.trans hl1⟩

/-- Projective symbol-norm $H^1(\mathbb{R})$ bound for log-ratio symbols when $g$ has pointwise
derivative $dg$ everywhere on $\mathbb{R}$. -/
theorem cor1_fourier_psiNorm_le_of_hasDerivAt {g dg : ℝ → ℂ} {γ κ : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y) :
    MemPsi (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ∧
      psiNorm (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ≤ fourierBoundInf g dg := by
  obtain ⟨hint, hl1⟩ := fourierSynthesisDensity_l1_bound_of_hasDerivAt hg hdg hderiv
  obtain ⟨hmem, hpsi⟩ := cor1_fourier_psiNorm_le_l1 hint
    (eq_integral_fourierSynthesisDensity_of_hasDerivAt hg hdg hderiv) hγ hκ
  exact ⟨hmem, hpsi.trans hl1⟩

/-- Projective symbol-norm $H^1(\mathbb{R})$ bound for real-valued differentiable profiles
$g : \mathbb{R} \to \mathbb{R}$ composed with $\log(\gamma(x) / \kappa(y))$. -/
theorem cor1_fourier_psiNorm_le_real {g : ℝ → ℝ} {γ κ : ℝ → ℝ}
    (hdiff : Differentiable ℝ g) (hg : MemLp (fun t ↦ (g t : ℂ)) 2 volume)
    (hdg : MemLp (fun t ↦ ((deriv g t : ℝ) : ℂ)) 2 volume)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y) :
    MemPsi (fun p ↦ (g (Real.log (γ p.1 / κ p.2)) : ℂ)) ∧
      psiNorm (fun p ↦ (g (Real.log (γ p.1 / κ p.2)) : ℂ)) ≤ realFourierBoundInf g := by
  rw [realFourierBoundInf_def]
  exact cor1_fourier_psiNorm_le_of_hasDerivAt hg hdg
    (fun t ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt) hγ hκ

private lemma uniformEquicontinuous_fourierChar_comp {L : ℝ → ℝ} (huc : UniformContinuous L)
    (sgn : ℝ) (hsgn : |sgn| = 1) (k : ℕ) :
    UniformEquicontinuous (fun (s : Set.Icc (-(k : ℝ)) k) x ↦ fourierChar (sgn * s.1) (L x)) := by
  rw [Metric.uniformEquicontinuous_iff]; intro η hη
  have hk_pos : 0 < (k : ℝ) + 1 := by positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.mp huc (η / ((k : ℝ) + 1))
    (div_pos hη hk_pos)
  refine ⟨δ, hδ, fun x₁ x₂ hx s ↦ ?_⟩
  have hs_abs : |sgn * s.1| ≤ (k : ℝ) + 1 := by
    rw [abs_mul, hsgn, one_mul]; exact (abs_le.mpr s.2).trans (by linarith)
  calc dist (fourierChar (sgn * s.1) (L x₁)) (fourierChar (sgn * s.1) (L x₂))
      ≤ (‖sgn * s.1‖₊ : ℝ) * dist (L x₁) (L x₂) :=
        (lipschitzWith_fourierChar (sgn * s.1)).dist_le_mul (L x₁) (L x₂)
    _ = |sgn * s.1| * dist (L x₁) (L x₂) := by rw [coe_nnNorm, Real.norm_eq_abs]
    _ ≤ ((k : ℝ) + 1) * dist (L x₁) (L x₂) := mul_le_mul_of_nonneg_right hs_abs dist_nonneg
    _ < ((k : ℝ) + 1) * (η / ((k : ℝ) + 1)) := mul_lt_mul_of_pos_left (hmod hx) hk_pos
    _ = η := mul_div_cancel₀ η hk_pos.ne'

/-- Membership in $\Psi_U$ for Fourier-synthesized log-ratio symbols when $x \mapsto \log \gamma(x)$
and $y \mapsto \log \kappa(y)$ are uniformly continuous. -/
theorem cor1_fourier_memPsiU_of_l1 {g gTilde : ℝ → ℂ} {γ κ : ℝ → ℝ}
    (hgTilde : Integrable gTilde volume)
    (hg : ∀ t : ℝ, g t = ∫ s : ℝ, gTilde s * Complex.exp (Complex.I * (t : ℂ) * (s : ℂ)))
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hucγ : UniformContinuous (fun x ↦ Real.log (γ x)))
    (hucκ : UniformContinuous (fun y ↦ Real.log (κ y))) :
    MemPsiU (fun p ↦ g (Real.log (γ p.1 / κ p.2))) := by
  refine memPsiU_of_l1_continuous_family hgTilde
    (aestronglyMeasurable_logRatioChar γ) (aestronglyMeasurable_logRatioChar_neg κ)
    (fun s x ↦ (norm_logRatioChar γ s x).le) (fun s y ↦ (norm_logRatioChar κ (-s) y).le)
    (fun k ↦ ?_) (fun k ↦ ?_) (fun x y ↦ ?_)
  · convert uniformEquicontinuous_fourierChar_comp hucγ 1 (by norm_num) k using 1
    ext s x; simp [logRatioChar_def]
  · convert uniformEquicontinuous_fourierChar_comp hucκ (-1) (by norm_num) k using 1
    ext s y; simp [logRatioChar_def]
  · rw [hg (Real.log (γ x / κ y))]; congr 1; ext s
    have hsep : Complex.exp (Complex.I * (Real.log (γ x / κ y) : ℂ) * (s : ℂ)) =
        logRatioChar γ s x * logRatioChar κ (-s) y := by
      rw [← fourierChar_log_div (hγ x) (hκ y) s, fourierChar_def]; congr 1; ring
    rw [hsep, mul_assoc]

/-- Membership in $\Psi_U$ for $H^1(\mathbb{R})$ log-ratio symbols under the interval fundamental
theorem of calculus when $\log \circ \gamma$ and $\log \circ \kappa$ are uniformly continuous. -/
theorem cor1_fourier_memPsiU {g dg : ℝ → ℂ} {γ κ : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume)
    (hftc : ∀ a b : ℝ, g b - g a = ∫ t in a..b, dg t)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hucγ : UniformContinuous (fun x ↦ Real.log (γ x)))
    (hucκ : UniformContinuous (fun y ↦ Real.log (κ y))) :
    MemPsiU (fun p ↦ g (Real.log (γ p.1 / κ p.2))) :=
  cor1_fourier_memPsiU_of_l1 (integrable_fourierSynthesisDensity hg hdg hftc)
    (eq_integral_fourierSynthesisDensity hg hdg hftc) hγ hκ hucγ hucκ

/-- Membership in $\Psi_U$ for $H^1(\mathbb{R})$ log-ratio symbols when $g$ has pointwise
derivative $dg$ everywhere and $\log \circ \gamma$, $\log \circ \kappa$ are uniformly
continuous. -/
theorem cor1_fourier_memPsiU_of_hasDerivAt {g dg : ℝ → ℂ} {γ κ : ℝ → ℝ}
    (hg : MemLp g 2 volume) (hdg : MemLp dg 2 volume) (hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hucγ : UniformContinuous (fun x ↦ Real.log (γ x)))
    (hucκ : UniformContinuous (fun y ↦ Real.log (κ y))) :
    MemPsiU (fun p ↦ g (Real.log (γ p.1 / κ p.2))) :=
  cor1_fourier_memPsiU_of_l1 (integrable_fourierSynthesisDensity_of_hasDerivAt hg hdg hderiv)
    (eq_integral_fourierSynthesisDensity_of_hasDerivAt hg hdg hderiv) hγ hκ hucγ hucκ

/-- Membership in $\Psi_U$ for real-valued differentiable $H^1(\mathbb{R})$ profiles composed with
$\log(\gamma(x) / \kappa(y))$ when $\log \circ \gamma$ and $\log \circ \kappa$ are uniformly
continuous. -/
theorem cor1_fourier_memPsiU_real {g : ℝ → ℝ} {γ κ : ℝ → ℝ}
    (hdiff : Differentiable ℝ g) (hg : MemLp (fun t ↦ (g t : ℂ)) 2 volume)
    (hdg : MemLp (fun t ↦ ((deriv g t : ℝ) : ℂ)) 2 volume)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hucγ : UniformContinuous (fun x ↦ Real.log (γ x)))
    (hucκ : UniformContinuous (fun y ↦ Real.log (κ y))) :
    MemPsiU (fun p ↦ (g (Real.log (γ p.1 / κ p.2)) : ℂ)) :=
  cor1_fourier_memPsiU_of_hasDerivAt hg hdg
    (fun t ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt) hγ hκ hucγ hucκ

/-! ### Bilateral Laplace Log-Ratio Bounds and Undamped-Norm Counterexample -/

private lemma exp_laplace_log_div {α : ℝ} {γ κ : ℝ → ℝ} {x y : ℝ}
    (hγ : 0 < γ x) (hκ : 0 < κ y) (s : ℝ) :
    Complex.exp ((α : ℂ) * (Real.log (γ x / κ y) : ℂ) +
        Complex.I * (Real.log (γ x / κ y) : ℂ) * (s : ℂ)) =
      (((γ x) ^ α : ℝ) : ℂ) * logRatioChar γ s x *
        ((((κ y) ^ (-α) : ℝ) : ℂ) * logRatioChar κ (-s) y) := by
  have hrpow : Real.exp (α * Real.log (γ x / κ y)) = (γ x) ^ α * (κ y) ^ (-α) := by
    rw [Real.log_div hγ.ne' hκ.ne', Real.rpow_def_of_pos hγ, Real.rpow_def_of_pos hκ,
      ← Real.exp_add]; congr 1; ring
  have hchar : Complex.exp (Complex.I * (Real.log (γ x / κ y) : ℂ) * (s : ℂ)) =
      logRatioChar γ s x * logRatioChar κ (-s) y := by
    rw [← fourierChar_log_div hγ hκ s, fourierChar_def]; congr 1; ring
  rw [Complex.exp_add, show (α : ℂ) * (Real.log (γ x / κ y) : ℂ) =
      ((α * Real.log (γ x / κ y) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_exp, hrpow, Complex.ofReal_mul, hchar]; ring

/-- Projective symbol-norm $L^1$ bound for bilateral Laplace log-ratio symbols: if
$g(t) = \int_{\mathbb{R}} \tilde{g}(s) e^{\alpha t + i t s}\,\mathrm{d}s$ with
$\tilde{g} \in L^1(\mathbb{R})$, $\gamma, \kappa : \mathbb{R} \to (0, \infty)$,
$(\gamma(x))^\alpha \le M_\gamma$, and $(\kappa(y))^{-\alpha} \le M_\kappa$, then
$\|\psi\|_\Psi \le M_\gamma M_\kappa \int_{\mathbb{R}} \|\tilde{g}(s)\|\,\mathrm{d}s$. -/
theorem cor2_laplace_psiNorm_le_l1 {α : ℝ} {g gTilde : ℝ → ℂ} {γ κ : ℝ → ℝ} {Mγ Mκ : ℝ}
    (hgTilde : Integrable gTilde volume)
    (hg : ∀ t : ℝ,
      g t = ∫ s : ℝ, gTilde s * Complex.exp ((α : ℂ) * (t : ℂ) + Complex.I * (t : ℂ) * (s : ℂ)))
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hMγ : ∀ x : ℝ, (γ x) ^ α ≤ Mγ) (hMκ : ∀ y : ℝ, (κ y) ^ (-α) ≤ Mκ) :
    MemPsi (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ∧
      psiNorm (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ≤ Mγ * Mκ * ∫ s : ℝ, ‖gTilde s‖ := by
  have hMγ_nn : 0 ≤ Mγ := (Real.rpow_pos_of_pos (hγ 0) α).le.trans (hMγ 0)
  have hMκ_nn : 0 ≤ Mκ := (Real.rpow_pos_of_pos (hκ 0) (-α)).le.trans (hMκ 0)
  let fA : ℝ → ℝ → ℂ := fun s x ↦ (((γ x) ^ α : ℝ) : ℂ) * logRatioChar γ s x
  let fB : ℝ → ℝ → ℂ := fun s y ↦ (((κ y) ^ (-α) : ℝ) : ℂ) * logRatioChar κ (-s) y
  have hptA : ∀ s x : ℝ, ‖fA s x‖ ≤ Mγ := fun s x ↦ by
    dsimp only [fA]; rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_pos_of_pos (hγ x) α).le,
      norm_logRatioChar, mul_one]; exact hMγ x
  have hptB : ∀ s y : ℝ, ‖fB s y‖ ≤ Mκ := fun s y ↦ by
    dsimp only [fB]; rw [norm_mul, Complex.norm_of_nonneg (Real.rpow_pos_of_pos (hκ y) (-α)).le,
      norm_logRatioChar, mul_one]; exact hMκ y
  exact thm1_psiNorm_le_l1 (g := g) (gTilde := gTilde)
    (K := fun s t ↦ Complex.exp ((α : ℂ) * (t : ℂ) + Complex.I * (t : ℂ) * (s : ℂ)))
    (β := fun p ↦ Real.log (γ p.1 / κ p.2)) (fA := fA) (fB := fB) (cA := Mγ) (cB := Mκ)
    hMγ_nn hMκ_nn hgTilde (fun x ↦ (aestronglyMeasurable_logRatioChar γ x).const_mul _)
    (fun y ↦ (aestronglyMeasurable_logRatioChar_neg κ y).const_mul _)
    (fun s ↦ ⟨isBoundedFunc_of_bound (hptA s), funcSupNorm_le_of_bound (hptA s)⟩)
    (fun s ↦ ⟨isBoundedFunc_of_bound (hptB s), funcSupNorm_le_of_bound (hptB s)⟩)
    (fun t ↦ by rw [hg t]; congr 1; ext s; exact mul_comm _ _)
    (fun s x y ↦ exp_laplace_log_div (hγ x) (hκ y) s)

/-- Repaired bilateral Laplace $H^1(\mathbb{R})$ bound on `psiNorm`: if the exponentially damped
profile $h(t) = e^{-\alpha t} g(t)$ and its weak derivative $dh$ belong to $L^2(\mathbb{R})$ with
$h(b) - h(a) = \int_a^b dh(t)\,\mathrm{d}t$, then
$\|\psi\|_\Psi \le M_\gamma M_\kappa\,\mathrm{fourierBoundInf}\,h\,dh$. -/
theorem cor2_laplace_psiNorm_le_repaired {α : ℝ} {g dh : ℝ → ℂ} {γ κ : ℝ → ℝ} {Mγ Mκ : ℝ}
    (hh : MemLp (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * (t : ℂ)) * g t) 2 volume)
    (hdh : MemLp dh 2 volume)
    (hftc : ∀ a b : ℝ, (Complex.exp (-(α : ℂ) * (b : ℂ)) * g b) -
      (Complex.exp (-(α : ℂ) * (a : ℂ)) * g a) = ∫ t in a..b, dh t)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hMγ : ∀ x : ℝ, (γ x) ^ α ≤ Mγ) (hMκ : ∀ y : ℝ, (κ y) ^ (-α) ≤ Mκ) :
    MemPsi (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ∧
      psiNorm (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ≤
        Mγ * Mκ * fourierBoundInf (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * (t : ℂ)) * g t) dh := by
  have hMγ_nn : 0 ≤ Mγ := (Real.rpow_pos_of_pos (hγ 0) α).le.trans (hMγ 0)
  have hMκ_nn : 0 ≤ Mκ := (Real.rpow_pos_of_pos (hκ 0) (-α)).le.trans (hMκ 0)
  obtain ⟨hint, hl1⟩ := fourierSynthesisDensity_l1_bound hh hdh hftc
  have hg_rep : ∀ t : ℝ, g t = ∫ s : ℝ, fourierSynthesisDensity hh s *
      Complex.exp ((α : ℂ) * (t : ℂ) + Complex.I * (t : ℂ) * (s : ℂ)) := fun t ↦ by
    have hg_eq : g t = Complex.exp ((α : ℂ) * (t : ℂ)) *
        (Complex.exp (-(α : ℂ) * (t : ℂ)) * g t) := by
      rw [← mul_assoc, ← Complex.exp_add, show (α : ℂ) * (t : ℂ) + -(α : ℂ) * (t : ℂ) = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [hg_eq, eq_integral_fourierSynthesisDensity hh hdh hftc t, ← integral_const_mul]
    congr 1; ext s; rw [Complex.exp_add]; ring
  obtain ⟨hmem, hpsi⟩ := cor2_laplace_psiNorm_le_l1 hint hg_rep hγ hκ hMγ hMκ
  exact ⟨hmem, hpsi.trans (mul_le_mul_of_nonneg_left hl1 (mul_nonneg hMγ_nn hMκ_nn))⟩

/-- Repaired bilateral Laplace $H^1(\mathbb{R})$ bound when $\gamma^\alpha$ and $\kappa^{-\alpha}$
attain their maxima at $x^*$ and $y^*$. -/
theorem cor2_laplace_psiNorm_le_repaired_max {α : ℝ} {g dh : ℝ → ℂ} {γ κ : ℝ → ℝ} {xStar yStar : ℝ}
    (hh : MemLp (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * (t : ℂ)) * g t) 2 volume)
    (hdh : MemLp dh 2 volume)
    (hftc : ∀ a b : ℝ, (Complex.exp (-(α : ℂ) * (b : ℂ)) * g b) -
      (Complex.exp (-(α : ℂ) * (a : ℂ)) * g a) = ∫ t in a..b, dh t)
    (hγ : ∀ x : ℝ, 0 < γ x) (hκ : ∀ y : ℝ, 0 < κ y)
    (hMγ : ∀ x : ℝ, (γ x) ^ α ≤ (γ xStar) ^ α) (hMκ : ∀ y : ℝ, (κ y) ^ (-α) ≤ (κ yStar) ^ (-α)) :
    MemPsi (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ∧
      psiNorm (fun p ↦ g (Real.log (γ p.1 / κ p.2))) ≤
        (γ xStar) ^ α * (κ yStar) ^ (-α) *
          fourierBoundInf (fun t : ℝ ↦ Complex.exp (-(α : ℂ) * (t : ℂ)) * g t) dh :=
  cor2_laplace_psiNorm_le_repaired hh hdh hftc hγ hκ hMγ hMκ

private lemma memLp_and_l2Norm_le_of_Icc_bound {f : ℝ → ℂ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hf_meas : AEStronglyMeasurable f volume)
    (hf_supp : ∀ t : ℝ, t ∉ Set.Icc a b → f t = 0) (hf_bound : ∀ t ∈ Set.Icc a b, ‖f t‖ ≤ M) :
    MemLp f 2 volume ∧ l2Norm f ≤ Real.sqrt (b - a) * M := by
  let K : Set ℝ := Set.Icc a b
  have hvol_lt : volume K < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hdom : Integrable (K.indicator fun _ : ℝ ↦ M ^ 2) volume :=
    (integrableOn_const hvol_lt.ne).integrable_indicator measurableSet_Icc
  have hpt : ∀ t : ℝ, ‖f t‖ ^ 2 ≤ K.indicator (fun _ : ℝ ↦ M ^ 2) t := fun t ↦ by
    by_cases ht : t ∈ K
    · rw [Set.indicator_of_mem ht]; exact pow_le_pow_left₀ (norm_nonneg _) (hf_bound t ht) 2
    · rw [Set.indicator_of_notMem ht, hf_supp t ht]; simp
  have hf_lp : MemLp f 2 volume := (memLp_two_iff_integrable_sq_norm hf_meas).mpr <|
    hdom.mono' (hf_meas.norm.pow 2)
      (Filter.Eventually.of_forall fun t ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t)
  refine ⟨hf_lp, nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) hM) ?_⟩
  rw [← sq, ← sq, l2Norm_sq_eq_integral_norm_sq hf_lp, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab)]
  refine (integral_mono (hf_lp.integrable_norm_pow two_ne_zero) hdom hpt).trans_eq ?_
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma hasDerivAt_laplace_bump (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ if |s + 4| ≤ 1 then (((1 - (s + 4) ^ 2) ^ 2 : ℝ) : ℂ) else 0)
      (if |t + 4| ≤ 1 then (((-4 * (t + 4) * (1 - (t + 4) ^ 2) : ℝ)) : ℂ) else 0) t := by
  let φ : ℝ → ℝ := fun s ↦ (1 - (s + 4) ^ 2) ^ 2
  let dφ : ℝ → ℝ := fun s ↦ -4 * (s + 4) * (1 - (s + 4) ^ 2)
  have hφC : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (φ r : ℂ)) (dφ s : ℂ) s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 - (r + 4) ^ 2) (-(2 * (s + 4) * 1)) s := by
      simpa using (((hasDerivAt_id s).add_const 4).pow 2).const_sub 1
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
      ((h1.pow 2).congr_deriv (by
        change 2 * (1 - (s + 4) ^ 2) ^ (2 - 1) * -(2 * (s + 4) * 1) =
          -4 * (s + 4) * (1 - (s + 4) ^ 2)
        ring))
  rcases lt_trichotomy |t + 4| 1 with hlt | heq | hgt
  · have hev : (fun s : ℝ ↦ if |s + 4| ≤ 1 then (φ s : ℂ) else 0) =ᶠ[𝓝 t]
        fun s : ℝ ↦ (φ s : ℂ) := by
      filter_upwards [(isOpen_lt (f := fun s : ℝ ↦ |s + 4|)
        (by fun_prop) continuous_const).mem_nhds hlt] with s hs
      exact ite_eq_left_iff.mpr fun h ↦ absurd hs.le h
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]; exact (hφC t).congr_of_eventuallyEq hev
  · have hsq : (t + 4) ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
    have hφt : φ t = 0 := by simp [φ, hsq]
    have hdφt : dφ t = 0 := by simp [dφ, hsq]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq.le h, show (-4 * (t + 4) * (1 - (t + 4) ^ 2)) = 0
      from hdφt, Complex.ofReal_zero, hasDerivAt_iff_tendsto]
    refine squeeze_zero (fun s ↦ by positivity) (fun s ↦ ?_) (hasDerivAt_iff_tendsto.mp (hφC t))
    change ‖s - t‖⁻¹ *
        ‖(if |s + 4| ≤ 1 then (φ s : ℂ) else 0) -
          (if |t + 4| ≤ 1 then (φ t : ℂ) else 0) - (s - t) • (0 : ℂ)‖ ≤
      ‖s - t‖⁻¹ * ‖(φ s : ℂ) - (φ t : ℂ) - (s - t) • (dφ t : ℂ)‖
    rw [ite_eq_left_iff.mpr fun h ↦ absurd heq.le h]
    simp only [hφt, hdφt, Complex.ofReal_zero, smul_zero, sub_zero]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (norm_nonneg _))
    split_ifs <;> [exact le_rfl; simp]
  · have hev : (fun s : ℝ ↦ if |s + 4| ≤ 1 then (φ s : ℂ) else 0) =ᶠ[𝓝 t]
        fun _ : ℝ ↦ (0 : ℂ) := by
      filter_upwards [(isOpen_lt (g := fun s : ℝ ↦ |s + 4|)
        continuous_const (by fun_prop)).mem_nhds hgt] with s hs
      exact ite_eq_right_iff.mpr fun h ↦ absurd (h.trans_lt hs) (lt_irrefl _)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (h.trans_lt hgt) (lt_irrefl _)]
    exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev

/-- Explicit counterexample refuting the literal undamped $H^1(\mathbb{R})$ Laplace bound
$\|\psi\|_\Psi \le \gamma(x^*)^\alpha \kappa(y^*)^{-\alpha}\,\mathrm{fourierBoundInf}\,g\,dg$:
for $\alpha = 1$, $h(t) = (1 - (t + 4)^2)^2 \mathbf{1}_{[-5, -3]}(t)$, $g(t) = e^t h(t)$,
$\gamma \equiv 1$, and $\kappa \equiv e^4$, every hypothesis holds with $\|\psi\|_\Psi = e^{-4}$,
whereas $\gamma(x^*)^\alpha \kappa(y^*)^{-\alpha}\,\mathrm{fourierBoundInf}\,g\,dg \le 10 e^{-7}
< e^{-4}$. -/
theorem erratum_cor2_laplace_counterexample :
    let α : ℝ := 1
    let h : ℝ → ℂ := fun t ↦ if |t + 4| ≤ 1 then (((1 - (t + 4) ^ 2) ^ 2 : ℝ) : ℂ) else 0
    let dh : ℝ → ℂ := fun t ↦ if |t + 4| ≤ 1 then (((-4 * (t + 4) * (1 - (t + 4) ^ 2) : ℝ)) : ℂ)
      else 0
    let g : ℝ → ℂ := fun t ↦ Complex.exp (t : ℂ) * h t
    let dg : ℝ → ℂ := fun t ↦ Complex.exp (t : ℂ) * (h t + dh t)
    let γ : ℝ → ℝ := fun _ ↦ 1; let κ : ℝ → ℝ := fun _ ↦ Real.exp 4
    let xStar : ℝ := 0; let yStar : ℝ := 0
    let ψ : ℝ × ℝ → ℂ := fun p ↦ g (Real.log (γ p.1 / κ p.2))
    (∀ x : ℝ, 0 < γ x) ∧ (∀ x : ℝ, (γ x) ^ α ≤ (γ xStar) ^ α) ∧
    (∀ y : ℝ, 0 < κ y) ∧ (∀ y : ℝ, (κ y) ^ (-α) ≤ (κ yStar) ^ (-α)) ∧
    MemLp g 2 volume ∧ MemLp dg 2 volume ∧ (∀ t : ℝ, HasDerivAt g (dg t) t) ∧
    (∃ gTilde : ℝ → ℂ, Integrable gTilde volume ∧ ∀ t : ℝ, g t = ∫ s : ℝ,
      gTilde s * Complex.exp ((α : ℂ) * (t : ℂ) + Complex.I * (t : ℂ) * (s : ℂ))) ∧
    MemPsi ψ ∧ psiNorm ψ = Real.exp (-4) ∧
    ¬ (psiNorm ψ ≤ (γ xStar) ^ α * (κ yStar) ^ (-α) * fourierBoundInf g dg) := by
  intro α h dh g dg γ κ xStar yStar ψ
  let K : Set ℝ := Set.Icc (-5 : ℝ) (-3)
  have hmemK : ∀ t : ℝ, t ∈ K ↔ |t + 4| ≤ 1 := fun t ↦ by
    simp only [K, Set.mem_Icc, abs_le]; constructor <;> intro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hexp_meas : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (t : ℂ)) volume :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hh_meas : AEStronglyMeasurable h volume := by
    rw [show h = K.indicator (fun t : ℝ ↦ (((1 - (t + 4) ^ 2) ^ 2 : ℝ) : ℂ)) by
      ext t; by_cases ht : t ∈ K <;> simp [h, ht, (hmemK t).mp, mt (hmemK t).mpr]]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Icc
  have hdh_meas : AEStronglyMeasurable dh volume := by
    rw [show dh = K.indicator (fun t : ℝ ↦ (((-4 * (t + 4) * (1 - (t + 4) ^ 2) : ℝ)) : ℂ)) by
      ext t; by_cases ht : t ∈ K <;> simp [dh, ht, (hmemK t).mp, mt (hmemK t).mpr]]
    exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Icc
  have hh_bound : ∀ t ∈ K, ‖h t‖ ≤ 1 := fun t ht ↦ by
    have hsq_le : (t + 4) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [(hmemK t).mp ht, abs_nonneg (t + 4)]
    simp only [h, (hmemK t).mp ht, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_pow,
      abs_of_nonneg (sub_nonneg.mpr hsq_le)]; nlinarith [sq_nonneg (t + 4)]
  have hdh_bound : ∀ t ∈ K, ‖dh t‖ ≤ 4 := fun t ht ↦ by
    have habs : |t + 4| ≤ 1 := (hmemK t).mp ht
    have hsq_le : (t + 4) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (t + 4)]
    simp only [dh, habs, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_mul, abs_mul, show |(-4 : ℝ)| = 4 by norm_num, abs_of_nonneg (sub_nonneg.mpr hsq_le)]
    nlinarith [abs_nonneg (t + 4), sq_nonneg (t + 4)]
  obtain ⟨hh_lp, -⟩ := memLp_and_l2Norm_le_of_Icc_bound (by norm_num : (-5 : ℝ) ≤ -3) zero_le_one
    hh_meas (fun t ht ↦ by simp [h, mt (hmemK t).mpr ht]) hh_bound
  obtain ⟨hdh_lp, -⟩ := memLp_and_l2Norm_le_of_Icc_bound (by norm_num : (-5 : ℝ) ≤ -3) (by norm_num)
    hdh_meas (fun t ht ↦ by simp [dh, mt (hmemK t).mpr ht]) hdh_bound
  obtain ⟨hg_lp, hg_l2⟩ := memLp_and_l2Norm_le_of_Icc_bound (f := g)
    (by norm_num : (-5 : ℝ) ≤ -3) (Real.exp_pos (-3)).le (hexp_meas.mul hh_meas)
    (fun t ht ↦ by simp [g, h, mt (hmemK t).mpr ht]) fun t ht ↦ by
      change ‖Complex.exp (t : ℂ) * h t‖ ≤ Real.exp (-3)
      rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos t).le]
      exact (mul_le_mul (Real.exp_le_exp.mpr ht.2) (hh_bound t ht) (norm_nonneg _)
        (Real.exp_pos _).le).trans_eq (mul_one _)
  obtain ⟨hdg_lp, hdg_l2⟩ := memLp_and_l2Norm_le_of_Icc_bound (f := dg)
    (by norm_num : (-5 : ℝ) ≤ -3) (by positivity : 0 ≤ 5 * Real.exp (-3))
    (hexp_meas.mul (hh_meas.add hdh_meas)) (fun t ht ↦ by simp [dg, h, dh, mt (hmemK t).mpr ht])
    fun t ht ↦ by
      change ‖Complex.exp (t : ℂ) * (h t + dh t)‖ ≤ 5 * Real.exp (-3)
      rw [norm_mul, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos t).le]
      exact (mul_le_mul (Real.exp_le_exp.mpr ht.2)
        ((norm_add_le _ _).trans (by linarith [hh_bound t ht, hdh_bound t ht]))
        (norm_nonneg _) (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp (r : ℂ)) (Complex.exp (t : ℂ)) t :=
    fun t ↦ by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).cexp
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (dg t) t := fun t ↦
    ((hexp_d t).mul (hasDerivAt_laplace_bump t)).congr_deriv (by
      change Complex.exp (t : ℂ) * h t + Complex.exp (t : ℂ) * dh t =
        Complex.exp (t : ℂ) * (h t + dh t)
      ring)
  have hψ_eq : ψ = fun _ : ℝ × ℝ ↦ ((Real.exp (-4) : ℝ) : ℂ) := by
    ext ⟨x, y⟩
    have hlog : Real.log (γ x / κ y) = -4 := by
      dsimp only [γ, κ]; rw [one_div, ← Real.exp_neg, Real.log_exp]
    dsimp only [ψ, g, h]
    rw [hlog, ite_eq_left_iff.mpr fun hc ↦ absurd (by norm_num : |(-4 : ℝ) + 4| ≤ 1) hc,
      ← Complex.ofReal_exp]; norm_num
  have hψ_norm : psiNorm ψ = Real.exp (-4) := by
    rw [hψ_eq, psiNorm_const, Complex.norm_of_nonneg (Real.exp_pos (-4)).le]
  have hfbi_le : fourierBoundInf g dg ≤ 10 * Real.exp (-3) := by
    rw [fourierBoundInf_eq_two_mul_sqrt]
    have hsq_num : Real.sqrt (-3 - -5) = Real.sqrt 2 := by congr 1; norm_num
    have hm1 := mul_le_mul (hg_l2.trans_eq (by rw [hsq_num])) (hdg_l2.trans_eq (by rw [hsq_num]))
      (l2Norm_nonneg dg) (by positivity)
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hprod : 2 * l2Norm g * l2Norm dg ≤ (5 * Real.exp (-3)) ^ 2 :=
      calc 2 * l2Norm g * l2Norm dg = 2 * (l2Norm g * l2Norm dg) := mul_assoc _ _ _
        _ ≤ 2 * ((Real.sqrt 2 * Real.exp (-3)) * (Real.sqrt 2 * (5 * Real.exp (-3)))) :=
            mul_le_mul_of_nonneg_left hm1 zero_le_two
        _ = 20 * Real.exp (-3) ^ 2 := by linear_combination 10 * Real.exp (-3) ^ 2 * hsq2
        _ ≤ (5 * Real.exp (-3)) ^ 2 := by nlinarith [sq_nonneg (Real.exp (-3))]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprod) zero_le_two).trans_eq
      (by rw [Real.sqrt_sq (by positivity)]; ring)
  have hexp3_gt : 10 < Real.exp 3 := by
    have h5 : (8 / 5 : ℝ) ^ 5 ≤ Real.exp (3 / 5) ^ 5 :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (3 / 5 : ℝ)]) 5
    rw [← Real.exp_nat_mul, show (5 : ℕ) * (3 / 5 : ℝ) = 3 by norm_num] at h5
    linarith [show (10 : ℝ) < (8 / 5 : ℝ) ^ 5 by norm_num]
  refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ le_rfl, fun _ ↦ Real.exp_pos 4, fun _ ↦ le_rfl,
    hg_lp, hdg_lp, hg_deriv, ?_, hψ_eq ▸ memPsi_const _, hψ_norm, ?_⟩
  · refine ⟨fourierSynthesisDensity hh_lp,
      (fourierSynthesisDensity_l1_bound_of_hasDerivAt hh_lp hdh_lp hasDerivAt_laplace_bump).1,
      fun t ↦ ?_⟩
    dsimp only [g, α]
    rw [eq_integral_fourierSynthesisDensity_of_hasDerivAt hh_lp hdh_lp hasDerivAt_laplace_bump t,
      ← integral_const_mul]; congr 1; ext s; rw [Complex.exp_add, Complex.ofReal_one, one_mul]; ring
  · rw [hψ_norm]; push Not
    have hfac : (γ xStar) ^ α * (κ yStar) ^ (-α) = Real.exp (-4) := by
      dsimp only [γ, κ, α, xStar, yStar]; rw [Real.one_rpow, one_mul, ← Real.exp_mul]; norm_num
    have h10 : 10 * Real.exp (-3) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 3)]; exact hexp3_gt
    rw [hfac]
    exact (mul_le_mul_of_nonneg_left hfbi_le (Real.exp_pos (-4)).le).trans_lt
      ((mul_lt_mul_of_pos_left h10 (Real.exp_pos (-4))).trans_eq (mul_one _))

end Papers.arxiv_2205_03523
