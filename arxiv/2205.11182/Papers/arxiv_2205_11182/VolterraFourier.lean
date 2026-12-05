module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Amodio, L. Brugnano, F. Iavernaro, "A
   note on a stable algorithm for computing the fractional integrals of orthogonal polynomials",
   arXiv:2205.11182, https://arxiv.org/abs/2205.11182, DOI:
   https://doi.org/10.1016/j.aml.2022.108338. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11182.Defs
public import Papers.arxiv_2205_11182.FractionalCalculus
public import Papers.arxiv_2205_11182.RecurrenceAlgorithms
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Volterra Integral Reformulation and Orthonormal Polynomial Fourier Series

Formalizes the Volterra fractional integral reformulation of scalar Caputo initial value problems
and the orthonormal polynomial Fourier expansion properties from Section 1 of P. Amodio,
L. Brugnano, and F. Iavernaro, *"A note on a stable algorithm for computing the fractional
integrals of orthogonal polynomials"* (`arXiv:2205.11182v1`,
`threterm_new.tex`), proved under standard Lean axioms.

## Main declarations

- `volterra_of_isCaputoIVPSolution`, `isCaputoIVPSolution_of_volterra`,
  `caputoDerivExact_of_volterra`, `isCaputoIVPSolution_one_of_volterra`: equivalence between the
  Caputo fractional initial value problem $y^{(\alpha)}(t) = f(t, y(t))$ with $y(0) = y_0$ and the
  Volterra fractional integral equation $y(t) = y_0 + I_{0^+}^\alpha(s \mapsto f(s, y(s)))(t)$.
- `orthonormalFourierCoeff_withDensity`: weighted Lebesgue density integral representation of the
  orthonormal Fourier coefficients $\gamma_j(y) = \int_0^1 w(c)\, P_j(c)\, f(c T, y(c
  T))\,\mathrm{d}c$.
- `sum_orthonormalFourierCoeff_mul_eval_eq`,
  `eq_sum_orthonormalFourierCoeff_mul_eval_of_mem_Icc`: exact finite-series polynomial
  reproduction when $c \mapsto f(c T, y(c T))$ agrees on $[0, 1]$ with a polynomial of degree $< s$.
- `integral_sub_sum_orthonormalFourierCoeff_sq`,
  `integral_sub_sum_orthonormalFourierCoeff_sq_le`,
  `tendsto_integral_sub_sum_orthonormalFourierCoeff_sq`,
  `hasSum_orthonormalFourierCoeff_sq`: $L^2(\mu)$ Pythagorean identity, best-approximation
  optimality, $L^2(\mu)$ convergence of truncated Fourier series, and Parseval's identity.
- `volterra_caputo_ivp_witness`: concrete non-degenerate joint-hypothesis witness for the Caputo
  initial value problem $y^{(1 / 2)}(t) = t$ on $(0, 1]$ with $y(0) = 0$.

## Source correspondence

* `threterm_new.tex` (`arXiv:2205.11182v1`, Section 1):
  - `\label{inifrac}`, `\label{prop}`: `volterra_of_isCaputoIVPSolution`,
    `isCaputoIVPSolution_of_volterra`, `caputoDerivExact_of_volterra`,
    `isCaputoIVPSolution_one_of_volterra`, `volterra_caputo_ivp_witness`.
  - `\label{orto}`, `\label{wc}`, `\label{serie}`, `\label{gamj}`:
    `orthonormalFourierCoeff_withDensity`, `sum_orthonormalFourierCoeff_mul_eval_eq`,
    `eq_sum_orthonormalFourierCoeff_mul_eval_of_mem_Icc`,
    `integral_sub_sum_orthonormalFourierCoeff_sq`,
    `integral_sub_sum_orthonormalFourierCoeff_sq_le`,
    `tendsto_integral_sub_sum_orthonormalFourierCoeff_sq`,
    `hasSum_orthonormalFourierCoeff_sq`.
-/

public section

namespace Papers.arxiv_2205_11182

open Filter MeasureTheory Polynomial Set
open scoped ContDiff ENNReal Polynomial Topology

/-! ### Caputo–Volterra Fractional Integral Reformulation -/

private lemma caputoDeriv_congr_Ioo {α t : ℝ} {f g : ℝ → ℝ}
    (heq : Set.EqOn f g (Set.Ioo 0 t)) :
    caputoDeriv α 0 f t = caputoDeriv α 0 g t := by
  rw [← caputoDerivOrder_one, ← caputoDerivOrder_one]
  exact caputoDerivOrder_congr heq

private lemma caputoDerivExact_congr_of_isOpen {α t : ℝ} {U : Set ℝ} {f g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hU : IsOpen U) (ht : t ∈ U)
    (hsub : Set.Ioo 0 t ⊆ U) (heq : Set.EqOn f g U) :
    caputoDerivExact α 0 f t = caputoDerivExact α 0 g t := by
  rcases hα1.lt_or_eq with hlt | rfl
  · rw [caputoDerivExact_eq_caputoDeriv hα0 hlt, caputoDerivExact_eq_caputoDeriv hα0 hlt]
    exact caputoDeriv_congr_Ioo (heq.mono hsub)
  · rw [caputoDerivExact_one_eq_deriv, caputoDerivExact_one_eq_deriv]
    exact (Filter.eventuallyEq_of_mem (hU.mem_nhds ht) heq).deriv_eq

private lemma caputoDerivExact_const_add {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (y₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    caputoDerivExact α 0 (fun s ↦ y₀ + g s) t = caputoDerivExact α 0 g t := by
  rcases hα1.lt_or_eq with hlt | rfl
  · rw [caputoDerivExact_eq_caputoDeriv hα0 hlt, caputoDerivExact_eq_caputoDeriv hα0 hlt,
      caputoDeriv_def, caputoDeriv_def]
    exact riemannLiouvilleIntegral_congr fun s _ ↦ deriv_const_add y₀
  · rw [caputoDerivExact_one_eq_deriv, caputoDerivExact_one_eq_deriv]
    exact deriv_const_add y₀

/-- **Forward Caputo-to-Volterra reformulation**: if $0 < \alpha \le 1$, $y \in C^1([0, T])$, and
`IsCaputoIVPSolution α T f y₀ y` holds, then $y$ satisfies the Volterra fractional integral
equation $y(t) = y_0 + I_{0^+}^\alpha(s \mapsto f(s, y(s)))(t)$ for all $t \in [0, T]$. -/
theorem volterra_of_isCaputoIVPSolution {α T y₀ : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hy : ContDiffOn ℝ 1 y (Set.Icc 0 T))
    (hivp : IsCaputoIVPSolution α T f y₀ y) :
    ∀ t ∈ Set.Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t := by
  rw [isCaputoIVPSolution_iff] at hivp
  intro t ht
  have hinv := riemannLiouvilleIntegral_caputoDerivExact hα0 hα1 hy ht
  have hcongr : riemannLiouvilleIntegral α 0 (caputoDerivExact α 0 y) t =
      riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ hivp.2 s ⟨hs.1, hs.2.le.trans ht.2⟩
  rw [hcongr, hivp.1] at hinv
  linarith

/-- **Converse Volterra-to-Caputo reformulation ($0 < \alpha < 1$)**: if $0 < \alpha < 1$,
$T \ge 0$, $s \mapsto f(s, y(s))$ belongs to $C^1([0, T])$, and
$y(t) = y_0 + I_{0^+}^\alpha(s \mapsto f(s, y(s)))(t)$ for all $t \in [0, T]$, then
`IsCaputoIVPSolution α T f y₀ y` holds on $(0, T]$. -/
theorem isCaputoIVPSolution_of_volterra {α T y₀ : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 ≤ T)
    (hg : ContDiffOn ℝ 1 (fun s ↦ f s (y s)) (Set.Icc 0 T))
    (hvol : ∀ t ∈ Set.Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t) :
    IsCaputoIVPSolution α T f y₀ y := by
  rw [isCaputoIVPSolution_iff]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · simpa using hvol 0 ⟨le_rfl, hT⟩
  · let g : ℝ → ℝ := fun s ↦ f s (y s)
    have heq_Ioo : Set.EqOn y (fun s ↦ y₀ + riemannLiouvilleIntegral α 0 g s) (Set.Ioo 0 t) :=
      fun s hs ↦ hvol s ⟨hs.1.le, hs.2.le.trans ht.2⟩
    rw [caputoDerivExact_eq_caputoDeriv hα0 hα1, caputoDeriv_congr_Ioo heq_Ioo,
      ← caputoDerivExact_eq_caputoDeriv hα0 hα1, caputoDerivExact_const_add hα0 hα1.le,
      caputoDerivExact_eq_caputoDeriv hα0 hα1]
    exact caputoDeriv_riemannLiouvilleIntegral hα0 hα1 hg ht

/-- **Interior Volterra-to-Caputo reformulation ($0 < \alpha \le 1$)**: if $0 < \alpha \le 1$,
$T \ge 0$, $s \mapsto f(s, y(s))$ belongs to $C^1([0, T])$, and
$y(t) = y_0 + I_{0^+}^\alpha(s \mapsto f(s, y(s)))(t)$ for all $t \in [0, T]$, then $y(0) = y_0$
and `caputoDerivExact α 0 y t = f t (y t)` for all $t \in (0, T)$. -/
theorem caputoDerivExact_of_volterra {α T y₀ : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hT : 0 ≤ T)
    (hg : ContDiffOn ℝ 1 (fun s ↦ f s (y s)) (Set.Icc 0 T))
    (hvol : ∀ t ∈ Set.Icc 0 T, y t = y₀ + riemannLiouvilleIntegral α 0 (fun s ↦ f s (y s)) t) :
    y 0 = y₀ ∧ ∀ t ∈ Set.Ioo 0 T, caputoDerivExact α 0 y t = f t (y t) := by
  refine ⟨by simpa using hvol 0 ⟨le_rfl, hT⟩, fun t ht ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ f s (y s)
  have heq_open : Set.EqOn y (fun s ↦ y₀ + riemannLiouvilleIntegral α 0 g s) (Set.Ioo 0 T) :=
    fun s hs ↦ hvol s (Set.Ioo_subset_Icc_self hs)
  rw [caputoDerivExact_congr_of_isOpen hα0 hα1 isOpen_Ioo ht
      (Set.Ioo_subset_Ioo_right ht.2.le) heq_open,
    caputoDerivExact_const_add hα0 hα1]
  exact caputoDerivExact_riemannLiouvilleIntegral hα0 hα1 hg ht

/-- **Boundary-extended Volterra-to-Caputo reformulation at $\alpha = 1$**: if $0 \le T < T'$,
$s \mapsto f(s, y(s))$ belongs to $C^1([0, T'])$, and
$y(t) = y_0 + I_{0^+}^1(s \mapsto f(s, y(s)))(t)$ for all $t \in [0, T']$, then
`IsCaputoIVPSolution 1 T f y₀ y` holds on $(0, T]$. -/
theorem isCaputoIVPSolution_one_of_volterra {T T' y₀ : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hT : 0 ≤ T) (hTT' : T < T')
    (hg : ContDiffOn ℝ 1 (fun s ↦ f s (y s)) (Set.Icc 0 T'))
    (hvol : ∀ t ∈ Set.Icc 0 T', y t = y₀ + riemannLiouvilleIntegral 1 0 (fun s ↦ f s (y s)) t) :
    IsCaputoIVPSolution 1 T f y₀ y := by
  have h := caputoDerivExact_of_volterra zero_lt_one le_rfl (hT.trans hTT'.le) hg hvol
  exact ⟨h.1, fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans_lt hTT'⟩⟩

/-! ### Orthonormal Polynomial Fourier Coefficients and $L^2(\mu)$ Convergence -/

/-- When $\mu$ is the weighted Lebesgue measure $w(c)\,\mathrm{d}c$ restricted to $[0, 1]$
for a measurable weight $w \ge 0$ on $[0, 1]$, `orthonormalFourierCoeff` coincides with the
interval integral $\int_0^1 w(c)\, P_j(c)\, f(c T, y(c T))\,\mathrm{d}c$. -/
theorem orthonormalFourierCoeff_withDensity {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_nonneg : ∀ c ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w c)
    (P : ℕ → ℝ[X]) (T : ℝ) (f : ℝ → ℝ → ℝ) (y : ℝ → ℝ) (j : ℕ) :
    orthonormalFourierCoeff
        ((volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun c ↦ ENNReal.ofReal (w c)))
        P T f y j =
      ∫ c in (0 : ℝ)..1, w c * (P j).eval c * f (c * T) (y (c * T)) := by
  rw [orthonormalFourierCoeff_def,
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with c hc
  rw [ENNReal.toReal_ofReal (hw_nonneg c hc), smul_eq_mul, mul_assoc]

private lemma eq_sum_integral_mul_poly_of_mem_degreeLT
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ} {q : ℝ[X]}
    (hq : q ∈ Polynomial.degreeLT ℝ s) :
    q = ∑ j ∈ Finset.range s, C (∫ x, (P j).eval x * q.eval x ∂μ) * P j := by
  rw [← span_poly_Iio_eq_degreeLT hs s] at hq
  induction hq using Submodule.span_induction with
  | mem r hr =>
    obtain ⟨k, hk_mem, rfl⟩ := hr
    have hk_range : k ∈ Finset.range s := Finset.mem_range.mpr (Set.mem_Iio.mp hk_mem)
    symm
    calc ∑ j ∈ Finset.range s, C (∫ x, (P j).eval x * (P k).eval x ∂μ) * P j
        = ∑ j ∈ Finset.range s, C (if j = k then (1 : ℝ) else 0) * P j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hs.integral_eval_mul j k]
      _ = P k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro j _ hjk
              simp [hjk]
            · intro hk_not
              exact (hk_not hk_range).elim
  | zero => simp
  | add q₁ q₂ _ _ ih₁ ih₂ =>
    have hcongr : ∀ j ∈ Finset.range s,
        C (∫ x, (P j).eval x * (q₁ + q₂).eval x ∂μ) * P j =
          C (∫ x, (P j).eval x * q₁.eval x ∂μ) * P j +
            C (∫ x, (P j).eval x * q₂.eval x ∂μ) * P j := by
      intro j _
      have h1 : Integrable (fun x ↦ (P j).eval x * q₁.eval x) μ :=
        hs.integrable_of_continuous (by fun_prop)
      have h2 : Integrable (fun x ↦ (P j).eval x * q₂.eval x) μ :=
        hs.integrable_of_continuous (by fun_prop)
      simp_rw [eval_add, mul_add]
      rw [integral_add h1 h2, map_add, add_mul]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← ih₁, ← ih₂]
  | smul a r _ ih =>
    have hcongr : ∀ j ∈ Finset.range s,
        C (∫ x, (P j).eval x * (a • r).eval x ∂μ) * P j =
          a • (C (∫ x, (P j).eval x * r.eval x ∂μ) * P j) := by
      intro j _
      have hfun : (fun x ↦ (P j).eval x * (a • r).eval x) =
          fun x ↦ a * ((P j).eval x * r.eval x) := by
        ext x
        rw [eval_smul, smul_eq_mul, mul_left_comm]
      rw [hfun, integral_const_mul, map_mul, smul_eq_C_mul, mul_assoc]
    rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum, ← ih]

/-- **Polynomial reproduction of truncated orthonormal Fourier series**: if
$c \mapsto f(c T, y(c T))$ agrees on $[0, 1]$ with a polynomial $q$ of degree $< s$, then the
$s$-term Fourier expansion $\sum_{j = 0}^{s - 1} \gamma_j(y) P_j(c)$ equals $q(c)$ for all
$c \in \mathbb{R}$. -/
theorem sum_orthonormalFourierCoeff_mul_eval_eq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ}
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {q : ℝ[X]}
    (hq : q.natDegree < s)
    (hfq : ∀ c ∈ Set.Icc 0 1, f (c * T) (y (c * T)) = q.eval c) (c : ℝ) :
    ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c = q.eval c := by
  have hq_mem : q ∈ Polynomial.degreeLT ℝ s := by
    rw [Polynomial.mem_degreeLT]
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]
      exact WithBot.bot_lt_coe s
    · rw [degree_eq_natDegree hq0, Nat.cast_lt]
      exact hq
  have hcoeff : ∀ j : ℕ, orthonormalFourierCoeff μ P T f y j =
      ∫ x, (P j).eval x * q.eval x ∂μ := fun j ↦ by
    rw [orthonormalFourierCoeff_def]
    refine integral_congr_ae ?_
    filter_upwards [hs.ae_mem_Icc] with x hx
    rw [hfq x hx]
  have hpoly := congrArg (eval c) (eq_sum_integral_mul_poly_of_mem_degreeLT hs hq_mem)
  rw [eval_finsetSum] at hpoly
  rw [hpoly]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcoeff j, eval_mul, eval_C]

/-- Corollary of `sum_orthonormalFourierCoeff_mul_eval_eq`: when $c \mapsto f(c T, y(c T))$
agrees on $[0, 1]$ with a polynomial $q$ of degree $< s$, the rescaled vector field coincides on
$[0, 1]$ with its $s$-term orthonormal Fourier expansion. -/
theorem eq_sum_orthonormalFourierCoeff_mul_eval_of_mem_Icc
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {s : ℕ}
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ} {q : ℝ[X]}
    (hq : q.natDegree < s)
    (hfq : ∀ c ∈ Set.Icc 0 1, f (c * T) (y (c * T)) = q.eval c)
    {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    f (c * T) (y (c * T)) =
      ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c := by
  rw [hfq c hc, sum_orthonormalFourierCoeff_mul_eval_eq hs hq hfq c]

private lemma integrable_of_continuousOn_Icc
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) :
    Integrable g μ := by
  let extG : ℝ → ℝ := fun c ↦ g (Set.projIcc 0 1 zero_le_one c)
  have hext_cont : Continuous extG :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun c ↦
      (Set.projIcc 0 1 zero_le_one c).2
  have hae : extG =ᵐ[μ] g := by
    filter_upwards [hs.ae_mem_Icc] with c hc
    dsimp only [extG]
    rw [Set.projIcc_of_mem zero_le_one hc]
  exact (hs.integrable_of_continuous hext_cont).congr hae

private lemma integral_sub_sum_mul_eval_sq_eq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hcont : ContinuousOn (fun c ↦ f (c * T) (y (c * T))) (Set.Icc 0 1))
    (s : ℕ) (η : ℕ → ℝ) :
    ∫ c, (f (c * T) (y (c * T)) - ∑ j ∈ Finset.range s, η j * (P j).eval c) ^ 2 ∂μ =
      (∫ c, f (c * T) (y (c * T)) ^ 2 ∂μ) -
        2 * (∑ j ∈ Finset.range s, η j * orthonormalFourierCoeff μ P T f y j) +
        ∑ j ∈ Finset.range s, η j ^ 2 := by
  let g : ℝ → ℝ := fun c ↦ f (c * T) (y (c * T))
  let S : ℝ → ℝ := fun c ↦ ∑ j ∈ Finset.range s, η j * (P j).eval c
  have hS_cont : Continuous S := by fun_prop
  have hg2_int : Integrable (fun c ↦ g c ^ 2) μ :=
    integrable_of_continuousOn_Icc hs (hcont.pow 2)
  have hgS_int : Integrable (fun c ↦ 2 * (g c * S c)) μ :=
    integrable_of_continuousOn_Icc hs (continuousOn_const.mul (hcont.mul hS_cont.continuousOn))
  have hg_sub_int : Integrable (fun c ↦ g c ^ 2 - 2 * (g c * S c)) μ := hg2_int.sub hgS_int
  have hS2_int : Integrable (fun c ↦ S c ^ 2) μ :=
    hs.integrable_of_continuous (hS_cont.pow 2)
  have hexpand : ∀ c, (g c - S c) ^ 2 = (g c ^ 2 - 2 * (g c * S c)) + S c ^ 2 := fun c ↦ by ring
  have hint_cross : ∫ c, 2 * (g c * S c) ∂μ =
      2 * ∑ j ∈ Finset.range s, η j * orthonormalFourierCoeff μ P T f y j := by
    rw [integral_const_mul]
    congr 1
    have hmul : ∀ c, g c * S c = ∑ j ∈ Finset.range s, η j * ((P j).eval c * g c) := fun c ↦ by
      dsimp only [S]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hmul]
    rw [integral_finsetSum _ fun j _ ↦
      show Integrable (fun c ↦ η j * ((P j).eval c * g c)) μ from
        integrable_of_continuousOn_Icc hs
          (continuousOn_const.mul ((P j).continuous.continuousOn.mul hcont))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, orthonormalFourierCoeff_def]
  have hint_sq : ∫ c, S c ^ 2 ∂μ = ∑ j ∈ Finset.range s, η j ^ 2 := by
    have hsq : ∀ c, S c ^ 2 =
        ∑ j ∈ Finset.range s, ∑ k ∈ Finset.range s,
          (η j * η k) * ((P j).eval c * (P k).eval c) := fun c ↦ by
      dsimp only [S]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hsq]
    rw [integral_finsetSum _ fun j _ ↦ hs.integrable_of_continuous (by fun_prop)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [integral_finsetSum _ fun k _ ↦ hs.integrable_of_continuous (by fun_prop)]
    calc ∑ k ∈ Finset.range s, ∫ c, (η j * η k) * ((P j).eval c * (P k).eval c) ∂μ
        = ∑ k ∈ Finset.range s, (η j * η k) * (if j = k then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_const_mul, hs.integral_eval_mul j k]
      _ = η j ^ 2 := by
            rw [Finset.sum_eq_single j]
            · simp [sq]
            · intro k _ hkj; simp [Ne.symm hkj]
            · intro hj_not; exact (hj_not hj).elim
  change ∫ c, (g c - S c) ^ 2 ∂μ = _
  simp_rw [hexpand]
  rw [integral_add hg_sub_int hS2_int, integral_sub hg2_int hgS_int, hint_cross, hint_sq]

/-- **$L^2(\mu)$ Pythagorean identity for orthonormal Fourier coefficients**: when
$c \mapsto f(c T, y(c T))$ is continuous on $[0, 1]$, the squared $L^2(\mu)$ truncation error plus
$\sum_{j = 0}^{s - 1} \gamma_j(y)^2$ equals $\int f(c T, y(c T))^2\,\mathrm{d}\mu(c)$. -/
theorem integral_sub_sum_orthonormalFourierCoeff_sq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hcont : ContinuousOn (fun c ↦ f (c * T) (y (c * T))) (Set.Icc 0 1)) (s : ℕ) :
    (∫ c, (f (c * T) (y (c * T)) -
        ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c) ^ 2 ∂μ) +
      ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j ^ 2 =
      ∫ c, f (c * T) (y (c * T)) ^ 2 ∂μ := by
  rw [integral_sub_sum_mul_eval_sq_eq hs hcont s (orthonormalFourierCoeff μ P T f y)]
  have hmul_sq : ∑ j ∈ Finset.range s,
      orthonormalFourierCoeff μ P T f y j * orthonormalFourierCoeff μ P T f y j =
      ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [hmul_sq]
  ring

/-- **$L^2(\mu)$ best-approximation optimality of orthonormal Fourier coefficients**: among all
degree-$(s - 1)$ expansions $\sum_{j = 0}^{s - 1} \eta_j P_j$, the Fourier coefficients
$\gamma_j(y)$ minimize the squared $L^2(\mu)$ residual of $c \mapsto f(c T, y(c T))$. -/
theorem integral_sub_sum_orthonormalFourierCoeff_sq_le
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hcont : ContinuousOn (fun c ↦ f (c * T) (y (c * T))) (Set.Icc 0 1))
    (s : ℕ) (η : ℕ → ℝ) :
    ∫ c, (f (c * T) (y (c * T)) -
        ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c) ^ 2 ∂μ ≤
      ∫ c, (f (c * T) (y (c * T)) - ∑ j ∈ Finset.range s, η j * (P j).eval c) ^ 2 ∂μ := by
  let γ := orthonormalFourierCoeff μ P T f y
  have hγ := integral_sub_sum_mul_eval_sq_eq hs hcont s γ
  have hη := integral_sub_sum_mul_eval_sq_eq hs hcont s η
  have hdiff :
      (∫ c, (f (c * T) (y (c * T)) - ∑ j ∈ Finset.range s, η j * (P j).eval c) ^ 2 ∂μ) -
        (∫ c, (f (c * T) (y (c * T)) - ∑ j ∈ Finset.range s, γ j * (P j).eval c) ^ 2 ∂μ) =
      ∑ j ∈ Finset.range s, (η j - γ j) ^ 2 := by
    rw [hη, hγ]
    have hsum : ∑ j ∈ Finset.range s, (η j - γ j) ^ 2 =
        (∑ j ∈ Finset.range s, η j ^ 2) - 2 * (∑ j ∈ Finset.range s, η j * γ j) +
          ∑ j ∈ Finset.range s, γ j * γ j := by
      have h1 : ∑ j ∈ Finset.range s, (η j - γ j) ^ 2 =
          ∑ j ∈ Finset.range s, ((η j ^ 2 - 2 * (η j * γ j)) + γ j * γ j) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hγ_sq : ∑ j ∈ Finset.range s, γ j ^ 2 = ∑ j ∈ Finset.range s, γ j * γ j :=
      Finset.sum_congr rfl fun j _ ↦ sq _
    rw [hsum, hγ_sq]
    ring
  have hnn : 0 ≤ ∑ j ∈ Finset.range s, (η j - γ j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

/-- **$L^2(\mu)$ convergence of truncated orthonormal Fourier series**: when
$c \mapsto f(c T, y(c T))$ is continuous on $[0, 1]$, the squared $L^2(\mu)$ truncation error
tends to $0$ as $s \to \infty$. -/
theorem tendsto_integral_sub_sum_orthonormalFourierCoeff_sq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hcont : ContinuousOn (fun c ↦ f (c * T) (y (c * T))) (Set.Icc 0 1)) :
    Tendsto
      (fun s ↦ ∫ c, (f (c * T) (y (c * T)) -
        ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := μ.real Set.univ
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hM1 : 0 < M + 1 := by linarith
  let δ : ℝ := Real.sqrt (ε / (M + 1))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hM1)
  obtain ⟨q, hq⟩ :=
    exists_polynomial_near_of_continuousOn 0 1 (fun c ↦ f (c * T) (y (c * T))) hcont δ hδ
  refine ⟨q.natDegree + 1, fun s hs_le ↦ ?_⟩
  have hq_mem : q ∈ Polynomial.degreeLT ℝ s := by
    rw [Polynomial.mem_degreeLT]
    by_cases hq0 : q = 0
    · rw [hq0, degree_zero]; exact WithBot.bot_lt_coe s
    · rw [degree_eq_natDegree hq0, Nat.cast_lt]; omega
  let η : ℕ → ℝ := fun j ↦ ∫ x, (P j).eval x * q.eval x ∂μ
  have hq_eval : ∀ c : ℝ, ∑ j ∈ Finset.range s, η j * (P j).eval c = q.eval c := fun c ↦ by
    have hpoly := congrArg (eval c) (eq_sum_integral_mul_poly_of_mem_degreeLT hs hq_mem)
    rw [eval_finsetSum] at hpoly
    rw [hpoly]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [eval_mul, eval_C]
  have hbest := integral_sub_sum_orthonormalFourierCoeff_sq_le hs hcont s η
  simp_rw [hq_eval] at hbest
  have hint_lhs : Integrable (fun c ↦ (f (c * T) (y (c * T)) - q.eval c) ^ 2) μ :=
    integrable_of_continuousOn_Icc hs ((hcont.sub q.continuous.continuousOn).pow 2)
  have hae_le : (fun c ↦ (f (c * T) (y (c * T)) - q.eval c) ^ 2) ≤ᵐ[μ] fun _ ↦ δ ^ 2 := by
    filter_upwards [hs.ae_mem_Icc] with c hc
    have habs : |f (c * T) (y (c * T)) - q.eval c| ≤ δ := by
      rw [abs_sub_comm]
      exact (hq c hc).le
    calc (f (c * T) (y (c * T)) - q.eval c) ^ 2
        = |f (c * T) (y (c * T)) - q.eval c| ^ 2 := (sq_abs _).symm
      _ ≤ δ ^ 2 := sq_le_sq.mpr (by rwa [abs_abs, abs_of_pos hδ])
  have hint_bound : ∫ c, (f (c * T) (y (c * T)) - q.eval c) ^ 2 ∂μ ≤ M * δ ^ 2 := by
    calc ∫ c, (f (c * T) (y (c * T)) - q.eval c) ^ 2 ∂μ
        ≤ ∫ _ : ℝ, δ ^ 2 ∂μ := integral_mono_ae hint_lhs (integrable_const _) hae_le
      _ = M * δ ^ 2 := by simp [M]
  have hδ_sq : δ ^ 2 = ε / (M + 1) := Real.sq_sqrt (div_nonneg hε.le hM1.le)
  rw [hδ_sq] at hint_bound
  have hM_lt : M * (ε / (M + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ hM1]
    nlinarith
  have herr_nonneg : 0 ≤ ∫ c, (f (c * T) (y (c * T)) -
      ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nonneg]
  linarith

/-- **Parseval's identity for orthonormal Fourier coefficients**: when
$c \mapsto f(c T, y(c T))$ is continuous on $[0, 1]$, the square-sum of the Fourier coefficients
$\sum_{j = 0}^\infty \gamma_j(y)^2$ converges to $\int f(c T, y(c T))^2\,\mathrm{d}\mu(c)$. -/
theorem hasSum_orthonormalFourierCoeff_sq
    {μ : Measure ℝ} [IsFiniteMeasure μ] {P : ℕ → ℝ[X]} {α_jac β_jac : ℕ → ℝ}
    (hs : IsThreeTermOrthonormalSystem 0 1 μ P α_jac β_jac)
    {T : ℝ} {f : ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hcont : ContinuousOn (fun c ↦ f (c * T) (y (c * T))) (Set.Icc 0 1)) :
    HasSum (fun j ↦ orthonormalFourierCoeff μ P T f y j ^ 2)
      (∫ c, f (c * T) (y (c * T)) ^ 2 ∂μ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j ↦ sq_nonneg _]
  have hseq : (fun s ↦ ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j ^ 2) =
      fun s ↦ (∫ c, f (c * T) (y (c * T)) ^ 2 ∂μ) -
        ∫ c, (f (c * T) (y (c * T)) -
          ∑ j ∈ Finset.range s, orthonormalFourierCoeff μ P T f y j * (P j).eval c) ^ 2 ∂μ := by
    ext s
    linarith [integral_sub_sum_orthonormalFourierCoeff_sq hs hcont s]
  rw [hseq]
  simpa using tendsto_const_nhds.sub (tendsto_integral_sub_sum_orthonormalFourierCoeff_sq hs hcont)

/-! ### Non-Degenerate Caputo–Volterra IVP Witness -/

/-- Concrete non-degenerate joint-hypothesis witness verifying `IsCaputoIVPSolution` and the
Volterra fractional integral equivalence on $y(t) = t^{3 / 2} / \Gamma(5 / 2)$ solving
$y^{(1 / 2)}(t) = t$ on $(0, 1]$ with $y(0) = 0$. -/
theorem volterra_caputo_ivp_witness :
    let y : ℝ → ℝ := fun t ↦ t ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ)
    let f : ℝ → ℝ → ℝ := fun t _ ↦ t
    ContDiffOn ℝ 1 y (Set.Icc 0 1) ∧
      ContDiffOn ℝ 1 (fun s ↦ f s (y s)) (Set.Icc 0 1) ∧
      IsCaputoIVPSolution (1 / 2) 1 f 0 y ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, y t =
        0 + riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ f s (y s)) t) ∧
      y 1 ≠ 0 := by
  dsimp only
  have hy_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ)) (Set.Icc 0 1)
    :=
    ((Real.contDiff_rpow_const_of_le (n := 1) (by norm_num : ((1 : ℕ) : ℝ) ≤ 3 / 2)).div_const
      (Real.Gamma (5 / 2 : ℝ))).contDiffOn
  have hf_c1 : ContDiffOn ℝ 1 (fun s : ℝ ↦ s) (Set.Icc 0 1) := contDiff_id.contDiffOn
  have hvol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      t ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ) =
        0 + riemannLiouvilleIntegral (1 / 2) 0 (fun s ↦ s) t := by
    intro t ht
    have hpow := riemannLiouvilleIntegral_pow (by norm_num : (0 : ℝ) < 1 / 2) 1 ht.1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hpow
    rw [zero_add, hpow]
    have hexp1 : (1 / 2 : ℝ) + 1 + 1 = 5 / 2 := by norm_num
    have hexp2 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [hexp1, hexp2]
    ring
  have hivp : IsCaputoIVPSolution (1 / 2) 1 (fun t _ ↦ t) 0
      (fun t : ℝ ↦ t ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ)) :=
    isCaputoIVPSolution_of_volterra (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      zero_le_one hf_c1 hvol
  have hy1 : (1 : ℝ) ^ (3 / 2 : ℝ) / Real.Gamma (5 / 2 : ℝ) ≠ 0 := by
    have hG : 0 < Real.Gamma (5 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
    rw [Real.one_rpow]
    exact div_ne_zero one_ne_zero hG.ne'
  exact ⟨hy_c1, hf_c1, hivp, hvol, hy1⟩

end Papers.arxiv_2205_11182

end
