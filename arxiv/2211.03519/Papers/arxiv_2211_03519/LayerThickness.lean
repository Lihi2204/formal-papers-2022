module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gelu Paşa, "Unbounded eigenfunctions in the
   stability problem for a three-layer flow in porous media", arXiv:2211.03519,
   https://arxiv.org/abs/2211.03519. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2211_03519.UnboundedEigenfunctions

/-!
# Layer-Thickness Exponential Growth and Intended-Domain Benchmark

This module formalizes the intermediate-layer thickness analysis from Section 3, Remark 4 of
Gelu Paşa, *Unbounded eigenfunctions in the stability problem for a three-layer flow in porous
media* (`arXiv:2211.03519v1`), together with standing-assumption-compliant counterexamples for the
fixed-wavenumber non-degeneracy hypotheses and a comprehensive joint benchmark across all regimes,
under standard Lean axioms.

Normalizing the downstream interface at $b = 0$ and setting $a = -L$ ($L = b - a > 0$) with upstream
modal amplitude $A_L = e^{k L}$ ($A_L e^{k a} = 1$), the upstream trace takes the form
$f_L(-L, k) = 1 + Y_L(k) e^{2 k L}$ (`remark4_width_formula`). Along the exact width-parametric
dispersion branch `widthDispersionBranch` ($\sigma_L(k) \to E_a(k) / (\mu_L + \mu)$ as
$L \to \infty$), any fixed wavenumber $k$ above `branchThreshold` satisfying the non-resonance
condition $(\mu_R - \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$ exhibits quantitative exponential growth
$|f_L(-L, k)| \ge c e^{k L} \to +\infty$ as $L \to \infty$ — even in the degenerate case where the
limiting amplitude ratio $Y_*(k)$ vanishes (`remark4_widthDispersionBranch_growth_in_width`).
Moreover, under only the standing physical assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, and
$T_a, T_b > 0$, this exponential layer-thickness growth holds unconditionally for all sufficiently
large fixed wavenumbers $k$ (`remark4_eventually_fixed_k_exponential_growth`,
`remark4_exists_fixed_k_exponential_growth`).

## Main declarations

- `remark4_width_formula`, `remark4_exponential_growth_in_width`,
  `remark4_dispersionBranch1_amplitudeSolution`: upstream profile identity
  $f(-L, k) = 1 + Y(k) e^{2 k L}$, frozen-branch divergence as $L \to \infty$, and pointwise
  realizability along `dispersionBranch1`.
- `widthDispersionBranch`, `widthDispersionBranch2`, `widthDispersionBranch_def`,
  `widthDispersionBranch2_def`: the two width-parametric quadratic dispersion branches on
  $(-L, 0)$ converging to $E_a(k) / (\mu_L + \mu)$ and $E_b(k) / (\mu_R + \mu)$ as $L \to \infty$.
- `remark4_widthDispersionBranch_growth_in_width`: quantitative exponential layer-thickness growth
  $|f_L(-L, k)| \ge c e^{k L} \to +\infty$ as $L \to \infty$ for fixed
  $k > \mathrm{branchThreshold}$ with $(\mu_R - \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$ (without any
  $(\mu_R + \mu)$ non-resonance assumption).
- `remark4_eventually_fixed_k_exponential_growth`, `remark4_exists_fixed_k_exponential_growth`:
  unconditional fixed-wavenumber exponential growth in layer thickness $L \to \infty$ for all
  sufficiently large $k > 0$ under only the standing physical assumptions.
- `remark4_zero_edgeTermA_constant_counterexample`,
  `remark4_resonant_coeffH_bounded_counterexample`: standing-assumption-compliant counterexamples
  showing that at specific finite wavenumbers $k > 0$ where $E_a(k) = 0$ or
  $(\mu_R - \mu) E_a(k) = (\mu_L + \mu) E_b(k)$, every dispersion-branch solution with
  $A_L = e^{k L}$ remains uniformly bounded as $L \to \infty$.
- `intendedDomain_joint_benchmark`: joint benchmark on
  $(\mu_L, \mu, \mu_R, U, T_a, T_b) = (1, 2, 3, 1, 1, 2)$ simultaneously witnessing high-wavenumber
  blow-up on $(-10, -1)$, high-wavenumber decay on $(-2, -3 / 2)$, and exponential layer-thickness
  growth on $(-L, 0)$.

## Source correspondence

- Exponential dependence on intermediate-layer thickness $(b - a)$ at $b = 0$ (Section 3, Remark 4):
  `remark4_width_formula`, `remark4_exponential_growth_in_width`,
  `remark4_dispersionBranch1_amplitudeSolution`, `widthDispersionBranch`,
  `remark4_widthDispersionBranch_growth_in_width`,
  `remark4_eventually_fixed_k_exponential_growth`, and
  `remark4_exists_fixed_k_exponential_growth`.

## Formalization Notes

1. **Fixed-wavenumber non-degeneracy in Section 3, Remark 4**:
   In `arXiv:2211.03519v1`, Remark 4 fixes a wavenumber $k > 0$ with $b = 0$ ($b - a = L > 0$) and
   normalized upstream factor $A_L e^{k a} = 1$, writing $B_L e^{-k a} = Y_L(k) e^{2 k L}$ to infer
   exponential growth of $|f_L(-L, k)|$ as the layer thickness $L \to \infty$. Because the exact
   dispersion relation depends on $L$ through $e^{-2 k L}$, two finite-wavenumber degeneracies can
   occur at isolated wavenumbers $k > 0$ under all standing physical assumptions:
   - At a capillary-viscous balance wavenumber where $E_a(k) = 0$
     ($k \le \mathrm{branchThreshold}$), $d(k) = \mu_L + \mu$ is independent of $\sigma$, so every
     amplitude solution with $A_L = e^{k L}$ has constant upstream trace
     $f_L(-L, k) = 2\mu / (\mu_L + \mu)$ for all $L > 0$
     (`remark4_zero_edgeTermA_constant_counterexample`).
   - At a finite resonant wavenumber $k > \mathrm{branchThreshold}$ where
     $(\mu_R - \mu) E_a(k) = (\mu_L + \mu) E_b(k)$, the $E_a(k) / (\mu_L + \mu)$ root has
     $d(k) = h(k) = 0$ (admitting no solution with $A_L = e^{k L}$), while every dispersion root
     admitting an amplitude solution with $A_L = e^{k L}$ satisfies $|f_L(-L, k)| < 1$ uniformly for
     all $L > 0$ (`remark4_resonant_coeffH_bounded_counterexample`).
   For $k > \mathrm{branchThreshold}$ with $(\mu_R - \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$ — which
   holds automatically for all sufficiently large $k$ whenever $U > 0$ — exponential growth in $L$
   holds unconditionally (`remark4_widthDispersionBranch_growth_in_width`,
   `remark4_eventually_fixed_k_exponential_growth`).
-/

public section

namespace Papers.arxiv_2211_03519

/-! ### 1. Intermediate-Layer Thickness Formulas and Exact Width Branches -/

/-- Upstream profile formula on the interval $(-L, 0)$ ($L > 0$, $b = 0$) when the upstream modal
amplitude is normalized to $A = e^{k L}$ ($A e^{k a} = 1$): if $(e^{k L}, B)$ solves the algebraic
stability system and $h(k) \ne 0$, then $B e^{k L} = Y(k) e^{2 k L}$ and
$f(-L, k) = 1 + Y(k) e^{2 k L}$. -/
theorem remark4_width_formula {μL μ μR U L Ta Tb k B : ℝ} {σ : ℝ → ℝ}
    (hL : 0 < L)
    (hamp : IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb σ k (Real.exp (k * L)) B)
    (hH : coeffH μ μR U Tb σ k ≠ 0) :
    B * Real.exp (k * L) = coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L) ∧
      modalProfile (-L) 0 k (Real.exp (k * L)) B (-L) =
        1 + coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L) := by
  have hB := B_mul_exp_neg_eq_coeffRatioY hamp hH
  have hexp_neg : -k * (-L) = k * L := by ring
  have hexp_rhs : Real.exp (k * L) * Real.exp (k * (2 * (0 : ℝ) - -L)) = Real.exp (2 * k * L) := by
    rw [← Real.exp_add]; ring_nf
  have hB_eq : B * Real.exp (k * L) = coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L) := by
    rw [← hexp_neg, hB, mul_assoc, hexp_rhs]
  refine ⟨hB_eq, ?_⟩
  rw [modalProfile_apply_left (by linarith : -L ≤ (0 : ℝ)), hexp_neg, hB_eq]
  have hexp1 : Real.exp (k * L) * Real.exp (k * (-L)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rw [hexp1]

/-- Exponential growth in the layer thickness $L = b - a$ for fixed wavenumber $k > 0$ and fixed
growth-rate value $\sigma(k)$ when $Y(k) \ne 0$: $|1 + Y(k) e^{2 k L}| \to +\infty$ as
$L \to \infty$. -/
theorem remark4_exponential_growth_in_width {μ μR U Tb k : ℝ} {σ : ℝ → ℝ}
    (hk : 0 < k) (hY : coeffRatioY μ μR U Tb σ k ≠ 0) :
    Filter.Tendsto (fun L ↦ |1 + coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L)|)
      Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun L : ℝ ↦ (2 * k) * L) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id
  have hexp : Filter.Tendsto (fun L ↦ |coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L)|)
      Filter.atTop Filter.atTop := by
    refine (Filter.Tendsto.const_mul_atTop (abs_pos.2 hY)
      (Real.tendsto_exp_atTop.comp hlin)).congr fun L ↦ ?_
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_assoc]
  have hdiff :
      Filter.Tendsto (fun L ↦ |coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L)| - 1)
        Filter.atTop Filter.atTop :=
    hexp.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  refine Filter.tendsto_atTop_mono (fun L ↦ ?_) hdiff
  have htri := abs_sub_abs_le_abs_sub (coeffRatioY μ μR U Tb σ k * Real.exp (2 * k * L)) (-1)
  rw [abs_neg, abs_one, sub_neg_eq_add, add_comm] at htri
  exact htri

/-- Pointwise width-parameterized amplitude solution on $(-L, 0)$ along `dispersionBranch1`: for
any $L > 0$ and any wavenumber $k$ above `branchThreshold` satisfying
$(\mu_R - \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$, `dispersionBranch1` furnishes an exact amplitude
solution with $A_L = e^{k L}$ and $f(-L, k) = 1 + Y_L(k) e^{2 k L}$. -/
theorem remark4_dispersionBranch1_amplitudeSolution {μL μ μR U L Ta Tb k : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hL : 0 < L)
    (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k)
    (hresH : (μR - μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k) :
    let σL := dispersionBranch1 μL μ μR U (-L) 0 Ta Tb
    let AL := Real.exp (k * L)
    let BL := coeffRatioY μ μR U Tb σL k * AL
    σL k ≠ 0 ∧
      dispersionLHS μL μ μR U (-L) 0 Ta Tb σL k = 0 ∧
      coeffH μ μR U Tb σL k ≠ 0 ∧
      IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb σL k AL BL ∧
      modalProfile (-L) 0 k AL BL (-L) = 1 + coeffRatioY μ μR U Tb σL k * Real.exp (2 * k * L) := by
  intro σL AL BL
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hab : -L < (0 : ℝ) := by linarith
  obtain ⟨hσ_ne, hdisp⟩ :=
    dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_gt hμL hμ hμR hab hTa hTb hk
  obtain ⟨hEa, hEb⟩ := edgeTerms_lt_zero_of_gt_branchThreshold hμ_pos hTa hTb hk
  have hresCG : (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL - μ) * edgeTermB μ μR U Tb k := by
    have hneg : (μR + μ) * edgeTermA μL μ U Ta k < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hEa
    have hpos : 0 < (μL - μ) * edgeTermB μ μR U Tb k :=
      mul_pos_of_neg_of_neg (by linarith) hEb
    linarith
  have hH_ne : coeffH μ μR U Tb σL k ≠ 0 :=
    (coeffs_ne_zero_of_dispersionLHS_eq_zero hdisp hμ_pos.ne' hσ_ne hresH hresCG).2.2.2
  have hamp : IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb σL k AL BL := by
    have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hH_ne AL
    simpa [BL] using hsol
  exact ⟨hσ_ne, hdisp, hH_ne, hamp, (remark4_width_formula hL hamp hH_ne).2⟩

private noncomputable def wQuadA2 (μL μ μR U Ta Tb L k : ℝ) : ℝ :=
  (1 - Real.exp (-2 * k * L)) * edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k

private noncomputable def wQuadB1 (μL μ μR U Ta Tb L k : ℝ) : ℝ :=
  ((μL + μ) * edgeTermB μ μR U Tb k + (μR + μ) * edgeTermA μL μ U Ta k) -
    Real.exp (-2 * k * L) *
      ((μL - μ) * edgeTermB μ μR U Tb k + (μR - μ) * edgeTermA μL μ U Ta k)

private noncomputable def wQuadC0 (μL μ μR L k : ℝ) : ℝ :=
  (μL + μ) * (μR + μ) - Real.exp (-2 * k * L) * (μL - μ) * (μR - μ)

private noncomputable def wQuadDisc (μL μ μR U Ta Tb L k : ℝ) : ℝ :=
  wQuadB1 μL μ μR U Ta Tb L k ^ 2 -
    4 * wQuadA2 μL μ μR U Ta Tb L k * wQuadC0 μL μ μR L k

private noncomputable def wSign (μL μ μR U Ta Tb k : ℝ) : ℝ :=
  if (μR + μ) * edgeTermA μL μ U Ta k ≤ (μL + μ) * edgeTermB μ μR U Tb k then 1 else -1

private lemma wSign_sq (μL μ μR U Ta Tb k : ℝ) : wSign μL μ μR U Ta Tb k ^ 2 = 1 := by
  simp only [wSign]; split_ifs <;> norm_num

/-- First width-parametric quadratic dispersion branch $\sigma_L(k)$ on $(-L, 0)$ ($b = 0$),
selecting at each wavenumber $k$ the dispersion root that converges to $E_a(k) / (\mu_L + \mu)$ as
the intermediate-layer thickness $L \to \infty$. -/
noncomputable def widthDispersionBranch (μL μ μR U Ta Tb L k : ℝ) : ℝ :=
  2 * wQuadA2 μL μ μR U Ta Tb L k /
    (wQuadB1 μL μ μR U Ta Tb L k +
      wSign μL μ μR U Ta Tb k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k))

/-- Companion second width-parametric quadratic dispersion branch $\sigma_{2, L}(k)$ on $(-L, 0)$
($b = 0$), selecting at each wavenumber $k$ the dispersion root that converges to
$E_b(k) / (\mu_R + \mu)$ as $L \to \infty$. -/
noncomputable def widthDispersionBranch2 (μL μ μR U Ta Tb L k : ℝ) : ℝ :=
  2 * wQuadA2 μL μ μR U Ta Tb L k /
    (wQuadB1 μL μ μR U Ta Tb L k -
      wSign μL μ μR U Ta Tb k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k))

/-- Explicit public formula for `widthDispersionBranch` in terms of `edgeTermA` and `edgeTermB`. -/
theorem widthDispersionBranch_def (μL μ μR U Ta Tb L k : ℝ) :
    widthDispersionBranch μL μ μR U Ta Tb L k =
      let Ea := edgeTermA μL μ U Ta k
      let Eb := edgeTermB μ μR U Tb k
      let α := Real.exp (-2 * k * L)
      let A2 := (1 - α) * Ea * Eb
      let B1 := ((μL + μ) * Eb + (μR + μ) * Ea) - α * ((μL - μ) * Eb + (μR - μ) * Ea)
      let C0 := (μL + μ) * (μR + μ) - α * (μL - μ) * (μR - μ)
      let sgn := if (μR + μ) * Ea ≤ (μL + μ) * Eb then (1 : ℝ) else -1
      2 * A2 / (B1 + sgn * Real.sqrt (B1 ^ 2 - 4 * A2 * C0)) := by
  rfl

/-- Explicit public formula for `widthDispersionBranch2` in terms of `edgeTermA` and `edgeTermB`. -/
theorem widthDispersionBranch2_def (μL μ μR U Ta Tb L k : ℝ) :
    widthDispersionBranch2 μL μ μR U Ta Tb L k =
      let Ea := edgeTermA μL μ U Ta k
      let Eb := edgeTermB μ μR U Tb k
      let α := Real.exp (-2 * k * L)
      let A2 := (1 - α) * Ea * Eb
      let B1 := ((μL + μ) * Eb + (μR + μ) * Ea) - α * ((μL - μ) * Eb + (μR - μ) * Ea)
      let C0 := (μL + μ) * (μR + μ) - α * (μL - μ) * (μR - μ)
      let sgn := if (μR + μ) * Ea ≤ (μL + μ) * Eb then (1 : ℝ) else -1
      2 * A2 / (B1 - sgn * Real.sqrt (B1 ^ 2 - 4 * A2 * C0)) := by
  rfl

private lemma widthBranchSign_ne_zero_and_dispersionLHS_eq_zero
    {μL μ μR U Ta Tb L k : ℝ} {sgn : ℝ → ℝ} {σ : ℝ → ℝ}
    (hsgn : sgn k ^ 2 = 1)
    (hσ : σ k = 2 * wQuadA2 μL μ μR U Ta Tb L k /
      (wQuadB1 μL μ μR U Ta Tb L k + sgn k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k)))
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR)
    (hL : 0 < L) (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k) :
    σ k ≠ 0 ∧ dispersionLHS μL μ μR U (-L) 0 Ta Tb σ k = 0 := by
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hk0 : 0 < k := lt_trans zero_lt_one
    (lt_of_le_of_lt (one_le_branchThreshold μL μ μR U Ta Tb) hk)
  obtain ⟨hEa, hEb⟩ := edgeTerms_lt_zero_of_gt_branchThreshold hμ_pos hTa hTb hk
  have hα_pos : 0 < Real.exp (-2 * k * L) := Real.exp_pos _
  have hα_lt : Real.exp (-2 * k * L) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  have hA2_pos : 0 < wQuadA2 μL μ μR U Ta Tb L k := by
    simp only [wQuadA2]
    have hprod := mul_pos_of_neg_of_neg hEa hEb
    have h1α := sub_pos.2 hα_lt
    nlinarith
  have hC0_pos : 0 < wQuadC0 μL μ μR L k := by
    simp only [wQuadC0]
    have h1 : 0 < (μL + μ) * (μR + μ) := mul_pos (by linarith) (by linarith)
    have h2 : (μL - μ) * (μR - μ) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    nlinarith
  have hB1_neg : wQuadB1 μL μ μR U Ta Tb L k < 0 := by
    have hc1 : 0 < μL + μ - Real.exp (-2 * k * L) * (μL - μ) := by nlinarith
    have hc2 : 0 < μR + μ - Real.exp (-2 * k * L) * (μR - μ) := by nlinarith
    have hid : wQuadB1 μL μ μR U Ta Tb L k =
        (μL + μ - Real.exp (-2 * k * L) * (μL - μ)) * edgeTermB μ μR U Tb k +
          (μR + μ - Real.exp (-2 * k * L) * (μR - μ)) * edgeTermA μL μ U Ta k := by
      simp only [wQuadB1]; ring
    rw [hid]; nlinarith
  have hΔ_nonneg : 0 ≤ wQuadDisc μL μ μR U Ta Tb L k := by
    have hid : wQuadDisc μL μ μR U Ta Tb L k =
        (((μR + μ - Real.exp (-2 * k * L) * (μR - μ)) * edgeTermA μL μ U Ta k -
          (μL + μ - Real.exp (-2 * k * L) * (μL - μ)) * edgeTermB μ μR U Tb k) ^ 2) +
        16 * μ ^ 2 * Real.exp (-2 * k * L) *
          (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k) := by
      simp only [wQuadDisc, wQuadA2, wQuadB1, wQuadC0]; ring
    have hprod := mul_pos_of_neg_of_neg hEa hEb
    rw [hid]; positivity
  have hΔ_lt : wQuadDisc μL μ μR U Ta Tb L k < (-wQuadB1 μL μ μR U Ta Tb L k) ^ 2 := by
    simp only [wQuadDisc, neg_sq]; nlinarith
  have hden_neg : wQuadB1 μL μ μR U Ta Tb L k +
      sgn k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k) < 0 := by
    have hsq : (sgn k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k)) ^ 2 <
        (-wQuadB1 μL μ μR U Ta Tb L k) ^ 2 := by
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt hΔ_nonneg]; exact hΔ_lt
    have habs := sq_lt_sq.1 hsq
    rw [abs_of_pos (neg_pos.2 hB1_neg)] at habs
    linarith [le_abs_self (sgn k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k))]
  have hσ_ne : σ k ≠ 0 := by
    rw [hσ]
    exact div_ne_zero (by linarith) hden_neg.ne
  refine ⟨hσ_ne, ?_⟩
  let X : ℝ := (wQuadB1 μL μ μR U Ta Tb L k +
    sgn k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k)) /
    (2 * wQuadA2 μL μ μR U Ta Tb L k)
  have hdiv : ∀ E : ℝ, E / σ k = E * X := fun E ↦ by
    rw [hσ]
    dsimp only [X]
    field_simp [hA2_pos.ne', hden_neg.ne]
  have hquad : -wQuadA2 μL μ μR U Ta Tb L k * X ^ 2 +
      wQuadB1 μL μ μR U Ta Tb L k * X - wQuadC0 μL μ μR L k = 0 := by
    have hS2 : (sgn k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k)) ^ 2 =
        wQuadB1 μL μ μR U Ta Tb L k ^ 2 -
          4 * wQuadA2 μL μ μR U Ta Tb L k * wQuadC0 μL μ μR L k := by
      rw [mul_pow, hsgn, one_mul, Real.sq_sqrt hΔ_nonneg, wQuadDisc]
    dsimp only [X]
    field_simp [hA2_pos.ne']
    linear_combination -hS2
  rw [dispersionLHS_def, coeffC_def, coeffD_def, coeffG_def, coeffH_def, hdiv, hdiv]
  have hexp : Real.exp (2 * k * (-L - 0)) = Real.exp (-2 * k * L) := by ring_nf
  rw [hexp]
  simp only [wQuadA2, wQuadB1, wQuadC0] at hquad
  linear_combination hquad

/-! ### 2. Quantitative Exponential Growth in Layer Thickness -/

/-- Quantitative exponential divergence in layer thickness $L \to \infty$ along
`widthDispersionBranch`: for any $0 < \mu_L < \mu < \mu_R$, $U \in \mathbb{R}$, $T_a, T_b > 0$, and
any fixed wavenumber $k$ above `branchThreshold` satisfying the single non-resonance condition
$(\mu_R - \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$, $\sigma_L(k)$ solves `dispersionLHS = 0` for every
$L > 0$, converges to $E_a(k) / (\mu_L + \mu)$ as $L \to \infty$ with limiting amplitude ratio
$Y_*(k)$ (which is nonzero iff $(\mu_R + \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$), and satisfies the
quantitative exponential lower bound $|f_L(-L, k)| \ge c e^{k L} \to +\infty$ even when
$Y_*(k) = 0$. -/
theorem remark4_widthDispersionBranch_growth_in_width {μL μ μR : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (U : ℝ)
    {Ta Tb k : ℝ} (hTa : 0 < Ta) (hTb : 0 < Tb)
    (hk : branchThreshold μL μ μR U Ta Tb < k)
    (hresH : (μR - μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k) :
    let σ := widthDispersionBranch μL μ μR U Ta Tb
    let A := fun L ↦ Real.exp (k * L)
    let B := fun L ↦ coeffRatioY μ μR U Tb (σ L) k * A L
    let Ystar := -(μR + μ - edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k * (μL + μ)) /
      (μR - μ - edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k * (μL + μ))
    (∀ L > 0, σ L k ≠ 0 ∧
      dispersionLHS μL μ μR U (-L) 0 Ta Tb (σ L) k = 0 ∧
      coeffH μ μR U Tb (σ L) k ≠ 0 ∧
      IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb (σ L) k (A L) (B L) ∧
      IsMiddleLayerODESolution (-L) 0 k (modalProfile (-L) 0 k (A L) (B L)) ∧
      IsOuterDecayProfile (-L) 0 k (modalProfile (-L) 0 k (A L) (B L))) ∧
    Filter.Tendsto (fun L ↦ σ L k) Filter.atTop
      (nhds (edgeTermA μL μ U Ta k / (μL + μ))) ∧
    Filter.Tendsto (fun L ↦ coeffRatioY μ μR U Tb (σ L) k) Filter.atTop (nhds Ystar) ∧
    (Ystar ≠ 0 ↔ (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k) ∧
    (∃ c > 0, ∀ᶠ L in Filter.atTop,
      c * Real.exp (k * L) ≤ |modalProfile (-L) 0 k (A L) (B L) (-L)|) ∧
    Filter.Tendsto (fun L ↦ |modalProfile (-L) 0 k (A L) (B L) (-L)|)
      Filter.atTop Filter.atTop := by
  intro σ A B Ystar
  have hμ_pos : 0 < μ := lt_trans hμL hμ
  have hμLμ_pos : 0 < μL + μ := by linarith
  have hk0 : 0 < k := lt_trans zero_lt_one
    (lt_of_le_of_lt (one_le_branchThreshold μL μ μR U Ta Tb) hk)
  obtain ⟨hEa, hEb⟩ := edgeTerms_lt_zero_of_gt_branchThreshold hμ_pos hTa hTb hk
  have hresCG : (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL - μ) * edgeTermB μ μR U Tb k := by
    have hneg : (μR + μ) * edgeTermA μL μ U Ta k < 0 :=
      mul_neg_of_pos_of_neg (by linarith) hEa
    have hpos : 0 < (μL - μ) * edgeTermB μ μR U Tb k :=
      mul_pos_of_neg_of_neg (by linarith) hEb
    linarith
  have hall_L : ∀ L > 0, σ L k ≠ 0 ∧
      dispersionLHS μL μ μR U (-L) 0 Ta Tb (σ L) k = 0 ∧
      coeffD μL μ U Ta (σ L) k ≠ 0 ∧
      coeffH μ μR U Tb (σ L) k ≠ 0 ∧
      IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb (σ L) k (A L) (B L) := by
    intro L hL
    obtain ⟨hσ_ne, hdisp⟩ := widthBranchSign_ne_zero_and_dispersionLHS_eq_zero
      (sgn := wSign μL μ μR U Ta Tb) (σ := σ L) (wSign_sq μL μ μR U Ta Tb k) rfl
      hμL hμ hμR hL hTa hTb hk
    obtain ⟨_, hD_ne, _, hH_ne⟩ :=
      coeffs_ne_zero_of_dispersionLHS_eq_zero hdisp hμ_pos.ne' hσ_ne hresH hresCG
    have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hH_ne (A L)
    have hamp : IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb (σ L) k (A L) (B L) := by
      simpa [B] using hsol
    exact ⟨hσ_ne, hdisp, hD_ne, hH_ne, hamp⟩
  have hα_lim : Filter.Tendsto (fun L : ℝ ↦ Real.exp (-2 * k * L)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun L : ℝ ↦ (-2 * k) * L) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
    exact (Real.tendsto_exp_atBot.comp hlin).congr fun L ↦ by
      dsimp only [Function.comp_apply]
  have hσ_lim : Filter.Tendsto (fun L ↦ σ L k) Filter.atTop
      (nhds (edgeTermA μL μ U Ta k / (μL + μ))) := by
    have hA2_lim : Filter.Tendsto (fun L ↦ wQuadA2 μL μ μR U Ta Tb L k) Filter.atTop
        (nhds (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k)) := by
      have h1 : Filter.Tendsto (fun L ↦ 1 - Real.exp (-2 * k * L)) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hα_lim
      simpa [wQuadA2] using (h1.mul tendsto_const_nhds).mul tendsto_const_nhds
    have hB1_lim : Filter.Tendsto (fun L ↦ wQuadB1 μL μ μR U Ta Tb L k) Filter.atTop
        (nhds ((μL + μ) * edgeTermB μ μR U Tb k + (μR + μ) * edgeTermA μL μ U Ta k)) := by
      have h0 : Filter.Tendsto
          (fun L ↦ Real.exp (-2 * k * L) *
            ((μL - μ) * edgeTermB μ μR U Tb k + (μR - μ) * edgeTermA μL μ U Ta k))
          Filter.atTop (nhds 0) := by
        simpa using hα_lim.mul tendsto_const_nhds
      have hsub := (tendsto_const_nhds (x :=
        (μL + μ) * edgeTermB μ μR U Tb k + (μR + μ) * edgeTermA μL μ U Ta k)).sub h0
      rw [sub_zero] at hsub
      exact hsub.congr fun _ ↦ rfl
    have hC0_lim : Filter.Tendsto (fun L ↦ wQuadC0 μL μ μR L k) Filter.atTop
        (nhds ((μL + μ) * (μR + μ))) := by
      have h0 : Filter.Tendsto (fun L ↦ Real.exp (-2 * k * L) * (μL - μ) * (μR - μ))
          Filter.atTop (nhds 0) := by
        simpa using (hα_lim.mul tendsto_const_nhds).mul tendsto_const_nhds
      have hsub := (tendsto_const_nhds (x := (μL + μ) * (μR + μ))).sub h0
      rw [sub_zero] at hsub
      exact hsub.congr fun _ ↦ rfl
    have hDisc_lim : Filter.Tendsto (fun L ↦ wQuadDisc μL μ μR U Ta Tb L k) Filter.atTop
        (nhds (((μL + μ) * edgeTermB μ μR U Tb k - (μR + μ) * edgeTermA μL μ U Ta k) ^ 2)) := by
      have hraw := (hB1_lim.pow 2).sub
        (((tendsto_const_nhds (x := (4 : ℝ))).mul hA2_lim).mul hC0_lim)
      have hid : ((μL + μ) * edgeTermB μ μR U Tb k + (μR + μ) * edgeTermA μL μ U Ta k) ^ 2 -
          4 * (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k) * ((μL + μ) * (μR + μ)) =
          ((μL + μ) * edgeTermB μ μR U Tb k - (μR + μ) * edgeTermA μL μ U Ta k) ^ 2 := by ring
      rwa [hid] at hraw
    have hsqrt_lim : Filter.Tendsto (fun L ↦ Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k))
        Filter.atTop
        (nhds |(μL + μ) * edgeTermB μ μR U Tb k - (μR + μ) * edgeTermA μL μ U Ta k|) := by
      have hcomp := (Real.continuous_sqrt.tendsto _).comp hDisc_lim
      rw [Real.sqrt_sq_eq_abs] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    have hden_val : ((μL + μ) * edgeTermB μ μR U Tb k + (μR + μ) * edgeTermA μL μ U Ta k) +
        wSign μL μ μR U Ta Tb k *
          |(μL + μ) * edgeTermB μ μR U Tb k - (μR + μ) * edgeTermA μL μ U Ta k| =
        2 * (μL + μ) * edgeTermB μ μR U Tb k := by
      simp only [wSign]
      split_ifs with hle
      · rw [abs_of_nonneg (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    have hden_lim : Filter.Tendsto
        (fun L ↦ wQuadB1 μL μ μR U Ta Tb L k +
          wSign μL μ μR U Ta Tb k * Real.sqrt (wQuadDisc μL μ μR U Ta Tb L k))
        Filter.atTop (nhds (2 * (μL + μ) * edgeTermB μ μR U Tb k)) := by
      rw [← hden_val]
      exact hB1_lim.add (tendsto_const_nhds.mul hsqrt_lim)
    have hden_ne : 2 * (μL + μ) * edgeTermB μ μR U Tb k ≠ 0 :=
      mul_ne_zero (by linarith) hEb.ne
    have hquot := ((tendsto_const_nhds (x := (2 : ℝ))).mul hA2_lim).div hden_lim hden_ne
    have hval : 2 * (edgeTermA μL μ U Ta k * edgeTermB μ μR U Tb k) /
        (2 * (μL + μ) * edgeTermB μ μR U Tb k) = edgeTermA μL μ U Ta k / (μL + μ) := by
      field_simp [hμLμ_pos.ne', hEb.ne]
    rwa [hval] at hquot
  have hσ_lim_ne : edgeTermA μL μ U Ta k / (μL + μ) ≠ 0 := div_ne_zero hEa.ne hμLμ_pos.ne'
  have hd_lim : Filter.Tendsto (fun L ↦ coeffD μL μ U Ta (σ L) k) Filter.atTop (nhds 0) := by
    have hdiv := (tendsto_const_nhds (x := edgeTermA μL μ U Ta k)).div hσ_lim hσ_lim_ne
    have hval : edgeTermA μL μ U Ta k / (edgeTermA μL μ U Ta k / (μL + μ)) = μL + μ := by
      field_simp [hEa.ne, hμLμ_pos.ne']
    rw [hval] at hdiv
    have hsub := (tendsto_const_nhds (x := μL + μ)).sub hdiv
    rw [sub_self] at hsub
    exact hsub.congr fun L ↦ (coeffD_def μL μ U Ta (σ L) k).symm
  have hc_lim : Filter.Tendsto (fun L ↦ coeffC μL μ U Ta (σ L) k)
      Filter.atTop (nhds (-2 * μ)) := by
    have hsub := hd_lim.sub (tendsto_const_nhds (x := 2 * μ))
    have h0 : (0 : ℝ) - 2 * μ = -2 * μ := by ring
    rw [h0] at hsub
    exact hsub.congr fun L ↦ (coeffC_eq_coeffD_sub μL μ U Ta (σ L) k).symm
  let r : ℝ := edgeTermB μ μR U Tb k / edgeTermA μL μ U Ta k
  have hr_pos : 0 < r := div_pos_of_neg_of_neg hEb hEa
  let gstar : ℝ := μR + μ - r * (μL + μ)
  let hstar : ℝ := μR - μ - r * (μL + μ)
  have hh_lim_ne : hstar ≠ 0 := by
    intro h0; apply hresH; dsimp only [hstar, r] at h0; field_simp [hEa.ne] at h0; linarith
  have hEb_div_lim : Filter.Tendsto (fun L ↦ edgeTermB μ μR U Tb k / σ L k)
      Filter.atTop (nhds (r * (μL + μ))) := by
    have hdiv := (tendsto_const_nhds (x := edgeTermB μ μR U Tb k)).div hσ_lim hσ_lim_ne
    have hval : edgeTermB μ μR U Tb k / (edgeTermA μL μ U Ta k / (μL + μ)) = r * (μL + μ) := by
      dsimp only [r]; field_simp [hEa.ne, hμLμ_pos.ne']
    rwa [hval] at hdiv
  have hg_lim : Filter.Tendsto (fun L ↦ coeffG μ μR U Tb (σ L) k) Filter.atTop (nhds gstar) :=
    ((tendsto_const_nhds (x := μR + μ)).sub hEb_div_lim).congr fun L ↦
      (coeffG_def μ μR U Tb (σ L) k).symm
  have hh_lim : Filter.Tendsto (fun L ↦ coeffH μ μR U Tb (σ L) k) Filter.atTop (nhds hstar) :=
    ((tendsto_const_nhds (x := μR - μ)).sub hEb_div_lim).congr fun L ↦
      (coeffH_def μ μR U Tb (σ L) k).symm
  have hY_lim : Filter.Tendsto (fun L ↦ coeffRatioY μ μR U Tb (σ L) k) Filter.atTop
      (nhds Ystar) :=
    (hg_lim.neg.div hh_lim hh_lim_ne).congr fun L ↦ (coeffRatioY_def μ μR U Tb (σ L) k).symm
  have hYstar_iff :
      Ystar ≠ 0 ↔ (μR + μ) * edgeTermA μL μ U Ta k ≠ (μL + μ) * edgeTermB μ μR U Tb k := by
    dsimp only [Ystar]
    rw [div_ne_zero_iff, neg_ne_zero]
    refine ⟨fun ⟨hg0, _⟩ heq ↦ hg0 ?_, fun hne ↦ ⟨fun h0 ↦ hne ?_, hh_lim_ne⟩⟩
    · field_simp [hEa.ne]; linarith
    · field_simp [hEa.ne] at h0; linarith
  have hD_exp_bound : ∃ C > 0, ∀ᶠ L in Filter.atTop,
      |coeffD μL μ U Ta (σ L) k| ≤ C * Real.exp (-k * L) := by
    let M_CH : ℝ := (2 * μ + 1) * (|hstar| + 1)
    have hM_CH_pos : 0 < M_CH := by dsimp only [M_CH]; positivity
    have hc_ub : ∀ᶠ L in Filter.atTop, |coeffC μL μ U Ta (σ L) k| ≤ 2 * μ + 1 := by
      filter_upwards [hc_lim.abs.eventually
        (Iio_mem_nhds (by rw [abs_of_neg (by linarith : -2 * μ < 0)]; linarith :
          |-2 * μ| < 2 * μ + 1))]
        with L hL
      exact hL.le
    have hh_ub : ∀ᶠ L in Filter.atTop, |coeffH μ μR U Tb (σ L) k| ≤ |hstar| + 1 := by
      filter_upwards [hh_lim.abs.eventually (Iio_mem_nhds (lt_add_one |hstar|))] with L hL
      exact hL.le
    have hgd_ub : ∀ᶠ L in Filter.atTop,
        |coeffG μ μR U Tb (σ L) k| * |coeffD μL μ U Ta (σ L) k| ≤
          M_CH * Real.exp (-2 * k * L) := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hc_ub, hh_ub] with L hL hcL hhL
      have hdisp := (hall_L L hL).2.1
      rw [dispersionLHS_def] at hdisp
      have hexp : Real.exp (2 * k * (-L - 0)) = Real.exp (-2 * k * L) := by ring_nf
      rw [hexp] at hdisp
      have hid : coeffG μ μR U Tb (σ L) k * coeffD μL μ U Ta (σ L) k =
          Real.exp (-2 * k * L) * coeffC μL μ U Ta (σ L) k * coeffH μ μR U Tb (σ L) k := by
        linarith
      have habs := congr_arg abs hid
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)] at habs
      rw [habs]
      have hch : |coeffC μL μ U Ta (σ L) k| * |coeffH μ μR U Tb (σ L) k| ≤ M_CH :=
        mul_le_mul hcL hhL (abs_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hch (Real.exp_pos (-2 * k * L)).le
      linarith
    by_cases hg0 : gstar = 0
    · refine ⟨Real.sqrt (M_CH / r), Real.sqrt_pos.2 (div_pos hM_CH_pos hr_pos), ?_⟩
      filter_upwards [hgd_ub] with L hgd
      have hG_eq : coeffG μ μR U Tb (σ L) k = r * coeffD μL μ U Ta (σ L) k := by
        have hEb_eq : edgeTermB μ μR U Tb k = r * edgeTermA μL μ U Ta k := by
          dsimp only [r]; exact (div_mul_cancel₀ _ hEa.ne).symm
        have hdiff : coeffG μ μR U Tb (σ L) k - r * coeffD μL μ U Ta (σ L) k = gstar := by
          rw [coeffG_def, coeffD_def, hEb_eq]; dsimp only [gstar]; ring
        linarith
      rw [hG_eq, abs_mul, abs_of_pos hr_pos] at hgd
      have hsq_le : |coeffD μL μ U Ta (σ L) k| ^ 2 ≤
          (Real.sqrt (M_CH / r) * Real.exp (-k * L)) ^ 2 := by
        have hexp_sq : Real.exp (-2 * k * L) = Real.exp (-k * L) ^ 2 := by
          rw [← Real.exp_nat_mul]; ring_nf
        rw [mul_pow, Real.sq_sqrt (div_pos hM_CH_pos hr_pos).le]
        rw [hexp_sq] at hgd
        have hdiv := (le_div_iff₀' hr_pos).2 (by linarith :
          r * |coeffD μL μ U Ta (σ L) k| ^ 2 ≤ M_CH * Real.exp (-k * L) ^ 2)
        have hring : M_CH * Real.exp (-k * L) ^ 2 / r = M_CH / r * Real.exp (-k * L) ^ 2 := by ring
        linarith
      have hrhs_pos : 0 < Real.sqrt (M_CH / r) * Real.exp (-k * L) :=
        mul_pos (Real.sqrt_pos.2 (div_pos hM_CH_pos hr_pos)) (Real.exp_pos _)
      nlinarith [abs_nonneg (coeffD μL μ U Ta (σ L) k), hrhs_pos, hsq_le]
    · have hg_pos : 0 < |gstar| := abs_pos.2 hg0
      refine ⟨2 * M_CH / |gstar|, by positivity, ?_⟩
      have hg_lb : ∀ᶠ L in Filter.atTop, |gstar| / 2 ≤ |coeffG μ μR U Tb (σ L) k| := by
        filter_upwards [hg_lim.abs.eventually (Ioi_mem_nhds (half_lt_self hg_pos))] with L hL
        exact hL.le
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ), hgd_ub, hg_lb] with L hL0 hgd hgL
      have hexp_le : Real.exp (-2 * k * L) ≤ Real.exp (-k * L) :=
        Real.exp_le_exp.2 (by nlinarith)
      have h1 : |gstar| / 2 * |coeffD μL μ U Ta (σ L) k| ≤ M_CH * Real.exp (-k * L) := by
        have hmul1 := mul_le_mul_of_nonneg_right hgL (abs_nonneg (coeffD μL μ U Ta (σ L) k))
        have hmul2 := mul_le_mul_of_nonneg_left hexp_le hM_CH_pos.le
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hg_pos]
      linarith
  obtain ⟨C, hC_pos, hD_le_ev⟩ := hD_exp_bound
  have hexp_growth : ∀ᶠ L in Filter.atTop,
      (2 * μ / C) * Real.exp (k * L) ≤ |modalProfile (-L) 0 k (A L) (B L) (-L)| := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hD_le_ev] with L hL hDL
    obtain ⟨_, _, hD_ne, _, hamp⟩ := hall_L L hL
    have helim := neg_two_mu_mul_exp_eq (by linarith : -L ≤ (0 : ℝ)) hamp
    have hexp1 : A L * Real.exp (k * (-L)) = 1 := by
      dsimp only [A]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [mul_assoc, hexp1, mul_one] at helim
    have hprod_abs : |coeffD μL μ U Ta (σ L) k| *
        |modalProfile (-L) 0 k (A L) (B L) (-L)| = 2 * μ := by
      have helim' : coeffD μL μ U Ta (σ L) k *
          modalProfile (-L) 0 k (A L) (B L) (-L) = 2 * μ := by linarith
      have habs := congr_arg abs helim'
      rwa [abs_mul, abs_of_pos (by linarith : 0 < 2 * μ)] at habs
    have h1 : 2 * μ ≤ C * Real.exp (-k * L) * |modalProfile (-L) 0 k (A L) (B L) (-L)| := by
      rw [← hprod_abs]
      exact mul_le_mul_of_nonneg_right hDL (abs_nonneg _)
    have h2 : 2 * μ * Real.exp (k * L) ≤ C * |modalProfile (-L) 0 k (A L) (B L) (-L)| := by
      have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (k * L)).le
      have hexp_cancel : Real.exp (-k * L) * Real.exp (k * L) = 1 := by
        rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
      have hring : C * Real.exp (-k * L) * |modalProfile (-L) 0 k (A L) (B L) (-L)| *
          Real.exp (k * L) =
          C * |modalProfile (-L) 0 k (A L) (B L) (-L)| *
            (Real.exp (-k * L) * Real.exp (k * L)) := by ring
      rw [hring, hexp_cancel, mul_one] at hmul
      exact hmul
    rw [div_mul_eq_mul_div, div_le_iff₀ hC_pos]
    linarith
  have hmod_top : Filter.Tendsto (fun L ↦ |modalProfile (-L) 0 k (A L) (B L) (-L)|)
      Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun L : ℝ ↦ k * L) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hk0 Filter.tendsto_id
    have hlow : Filter.Tendsto (fun L : ℝ ↦ (2 * μ / C) * Real.exp (k * L))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) (Real.tendsto_exp_atTop.comp hlin)
    exact Filter.tendsto_atTop_mono' Filter.atTop hexp_growth hlow
  refine ⟨fun L hL ↦ ?_, hσ_lim, hY_lim, hYstar_iff, ⟨2 * μ / C, by positivity, hexp_growth⟩,
    hmod_top⟩
  obtain ⟨hσ_ne, hdisp, _, hH_ne, hamp⟩ := hall_L L hL
  exact ⟨hσ_ne, hdisp, hH_ne, hamp, isMiddleLayerODESolution_modalProfile (-L) 0 k (A L) (B L),
    isOuterDecayProfile_modalProfile (by linarith : -L ≤ (0 : ℝ)) k (A L) (B L)⟩

/-- Unconditional eventual fixed-wavenumber layer-thickness growth: under only the standing
physical assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, and $T_a, T_b > 0$ (with zero extra
threshold or non-resonance binders), for all sufficiently large wavenumbers $k > 0$, the exact
width-dependent branch `widthDispersionBranch` produces normal-mode solutions whose upstream trace
grows exponentially as $|f_L(-L, k)| \ge c e^{k L} \to +\infty$ as $L \to \infty$. -/
theorem remark4_eventually_fixed_k_exponential_growth {μL μ μR U Ta Tb : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U)
    (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ∀ᶠ k in Filter.atTop,
      0 < k ∧
      (∀ L > 0,
        widthDispersionBranch μL μ μR U Ta Tb L k ≠ 0 ∧
        dispersionLHS μL μ μR U (-L) 0 Ta Tb (widthDispersionBranch μL μ μR U Ta Tb L) k = 0 ∧
        coeffH μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k ≠ 0 ∧
        IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb (widthDispersionBranch μL μ μR U Ta Tb L) k
          (Real.exp (k * L))
          (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
            Real.exp (k * L)) ∧
        IsMiddleLayerODESolution (-L) 0 k
          (modalProfile (-L) 0 k (Real.exp (k * L))
            (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
              Real.exp (k * L))) ∧
        IsOuterDecayProfile (-L) 0 k
          (modalProfile (-L) 0 k (Real.exp (k * L))
            (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
              Real.exp (k * L)))) ∧
      Filter.Tendsto (fun L ↦ widthDispersionBranch μL μ μR U Ta Tb L k) Filter.atTop
        (nhds (edgeTermA μL μ U Ta k / (μL + μ))) ∧
      (∃ c > 0, ∀ᶠ L in Filter.atTop,
        c * Real.exp (k * L) ≤
          |modalProfile (-L) 0 k (Real.exp (k * L))
            (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
              Real.exp (k * L)) (-L)|) ∧
      Filter.Tendsto
        (fun L ↦ |modalProfile (-L) 0 k (Real.exp (k * L))
          (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
            Real.exp (k * L)) (-L)|)
        Filter.atTop Filter.atTop := by
  filter_upwards [Filter.eventually_gt_atTop (branchThreshold μL μ μR U Ta Tb),
    eventually_nonresonant_coeffH (Ta := Ta) (Tb := Tb) hμL hμ hμR hU] with k hk hresH
  have hk0 : 0 < k := lt_trans zero_lt_one
    (lt_of_le_of_lt (one_le_branchThreshold μL μ μR U Ta Tb) hk)
  obtain ⟨hall_L, hσ_lim, _, _, hexp, htop⟩ :=
    remark4_widthDispersionBranch_growth_in_width hμL hμ hμR U hTa hTb hk hresH
  exact ⟨hk0, hall_L, hσ_lim, hexp, htop⟩

/-- Unconditional existential fixed-wavenumber layer-thickness growth: under only the standing
physical assumptions $0 < \mu_L < \mu < \mu_R$, $U > 0$, and $T_a, T_b > 0$, there exists a fixed
wavenumber $k > 0$ along `widthDispersionBranch` for which $|f_L(-L, k)| \ge c e^{k L} \to +\infty$
as the intermediate-layer thickness $L \to \infty$. -/
theorem remark4_exists_fixed_k_exponential_growth {μL μ μR U Ta Tb : ℝ}
    (hμL : 0 < μL) (hμ : μL < μ) (hμR : μ < μR) (hU : 0 < U)
    (hTa : 0 < Ta) (hTb : 0 < Tb) :
    ∃ k > 0,
      (∀ L > 0,
        widthDispersionBranch μL μ μR U Ta Tb L k ≠ 0 ∧
        dispersionLHS μL μ μR U (-L) 0 Ta Tb (widthDispersionBranch μL μ μR U Ta Tb L) k = 0 ∧
        coeffH μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k ≠ 0 ∧
        IsAmplitudeSolution μL μ μR U (-L) 0 Ta Tb (widthDispersionBranch μL μ μR U Ta Tb L) k
          (Real.exp (k * L))
          (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
            Real.exp (k * L)) ∧
        IsMiddleLayerODESolution (-L) 0 k
          (modalProfile (-L) 0 k (Real.exp (k * L))
            (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
              Real.exp (k * L))) ∧
        IsOuterDecayProfile (-L) 0 k
          (modalProfile (-L) 0 k (Real.exp (k * L))
            (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
              Real.exp (k * L)))) ∧
      Filter.Tendsto (fun L ↦ widthDispersionBranch μL μ μR U Ta Tb L k) Filter.atTop
        (nhds (edgeTermA μL μ U Ta k / (μL + μ))) ∧
      (∃ c > 0, ∀ᶠ L in Filter.atTop,
        c * Real.exp (k * L) ≤
          |modalProfile (-L) 0 k (Real.exp (k * L))
            (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
              Real.exp (k * L)) (-L)|) ∧
      Filter.Tendsto
        (fun L ↦ |modalProfile (-L) 0 k (Real.exp (k * L))
          (coeffRatioY μ μR U Tb (widthDispersionBranch μL μ μR U Ta Tb L) k *
            Real.exp (k * L)) (-L)|)
        Filter.atTop Filter.atTop :=
  (remark4_eventually_fixed_k_exponential_growth hμL hμ hμR hU hTa hTb).exists

/-! ### 3. Fixed-Wavenumber Degeneracy Counterexamples -/

/-- Standing-assumption-compliant counterexample showing the necessity of $k >
\mathrm{branchThreshold}$ ($E_a(k) \ne 0$) for fixed-wavenumber layer-thickness growth: on
$(\mu_L, \mu, \mu_R, U, T_a, T_b) = (1, 2, 3, 1, 1, 2)$ at $k = 1 > 0$ (where $E_a(1) = 0$),
`dispersionBranch1` furnishes an exact amplitude solution on $(-L, 0)$ with $A_L = e^L$ for every
$L > 0$, yet for **every** $L > 0$, **every** $\sigma : \mathbb{R} \to \mathbb{R}$, and **every**
$B \in \mathbb{R}$ solving `IsAmplitudeSolution` with $A_L = e^L$, the upstream trace is identically
$f_L(-L, 1) = 4 / 3$ (constant in $L$ rather than growing exponentially). -/
theorem remark4_zero_edgeTermA_constant_counterexample :
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 1) ∧
    edgeTermA 1 2 1 1 1 = 0 ∧
    ¬ branchThreshold 1 2 3 1 1 2 < 1 ∧
    (∀ L > 0,
      let σL := dispersionBranch1 1 2 3 1 (-L) 0 1 2
      let BL := coeffRatioY 2 3 1 2 σL 1 * Real.exp L
      σL 1 ≠ 0 ∧
        dispersionLHS 1 2 3 1 (-L) 0 1 2 σL 1 = 0 ∧
        coeffH 2 3 1 2 σL 1 ≠ 0 ∧
        IsAmplitudeSolution 1 2 3 1 (-L) 0 1 2 σL 1 (Real.exp L) BL) ∧
    (∀ L > 0, ∀ (σ : ℝ → ℝ) (B : ℝ),
      IsAmplitudeSolution 1 2 3 1 (-L) 0 1 2 σ 1 (Real.exp L) B →
        modalProfile (-L) 0 1 (Real.exp L) B (-L) = 4 / 3) := by
  have hEa0 : edgeTermA 1 2 1 1 1 = 0 := by rw [edgeTermA_def]; norm_num
  have hbt : ¬ branchThreshold 1 2 3 1 1 2 < 1 :=
    not_lt.2 (one_le_branchThreshold 1 2 3 1 1 2)
  refine ⟨by norm_num, hEa0, hbt, ?_, ?_⟩
  · intro L hL σL BL
    have hab : -L < (0 : ℝ) := by linarith
    obtain ⟨hσ_ne, hdisp⟩ := dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos
      (μL := 1) (μ := 2) (μR := 3) (U := 1) (a := -L) (b := 0) (Ta := 1) (Tb := 2) (k := 1)
      (by norm_num) (by norm_num) (by norm_num) hab (by norm_num) zero_lt_one
    have hD3 : coeffD 1 2 1 1 σL 1 = 3 := by
      rw [coeffD_def, hEa0, zero_div]; norm_num
    have hH_ne : coeffH 2 3 1 2 σL 1 ≠ 0 := by
      intro hH0
      obtain ⟨A, B, hAB, hamp⟩ :=
        (exists_nontrivial_isAmplitudeSolution_iff 1 2 3 1 (-L) 0 1 2 σL 1).2 hdisp
      have hD0 := (coeffD_eq_zero_iff_coeffH_eq_zero hamp hAB (by norm_num)).2 hH0
      linarith
    have hamp : IsAmplitudeSolution 1 2 3 1 (-L) 0 1 2 σL 1 (Real.exp L) BL := by
      have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp hH_ne (Real.exp L)
      simpa [BL] using hsol
    exact ⟨hσ_ne, hdisp, hH_ne, hamp⟩
  · intro L hL σ B hamp
    have helim := neg_two_mu_mul_exp_eq (by linarith : -L ≤ (0 : ℝ)) hamp
    have hexp1 : Real.exp L * Real.exp (1 * (-L)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hD3 : coeffD 1 2 1 1 σ 1 = 3 := by
      rw [coeffD_def, hEa0, zero_div]; norm_num
    rw [mul_assoc, hexp1, mul_one, hD3] at helim
    linarith

/-- Standing-assumption-compliant counterexample showing the necessity of the non-resonance
condition $(\mu_R - \mu) E_a(k) \ne (\mu_L + \mu) E_b(k)$ for fixed-wavenumber layer-thickness
growth: on $(\mu_L, \mu, \mu_R, U, T_a, T_b) = (1, 2, 5, 1, 10, 11)$ at $k = \sqrt{2} >
\mathrm{branchThreshold}$, `widthDispersionBranch` has $h(\sqrt{2}) = 0$ and admits no amplitude
solution with $A_L = e^{\sqrt{2} L}$, `widthDispersionBranch2` furnishes a valid dispersion and
amplitude solution on $(-L, 0)$ for every $L > 0$, and for **every** $L > 0$, **every**
$\sigma : \mathbb{R} \to \mathbb{R}$ solving `dispersionLHS = 0` at $\sqrt{2}$, and **every**
$B \in \mathbb{R}$ solving `IsAmplitudeSolution` with $A_L = e^{\sqrt{2} L}$, the upstream trace
satisfies $|f_L(-L, \sqrt{2})| < 1$ uniformly in $L$. -/
theorem remark4_resonant_coeffH_bounded_counterexample :
    let k₀ := Real.sqrt 2
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 5 ∧ (0 : ℝ) < 1 ∧
      (0 : ℝ) < 10 ∧ (0 : ℝ) < 11) ∧
    branchThreshold 1 2 5 1 10 11 < k₀ ∧
    (5 - 2 : ℝ) * edgeTermA 1 2 1 10 k₀ = (1 + 2) * edgeTermB 2 5 1 11 k₀ ∧
    (5 + 2 : ℝ) * edgeTermA 1 2 1 10 k₀ ≠ (1 + 2) * edgeTermB 2 5 1 11 k₀ ∧
    (∀ L > 0,
      let σ₁ := widthDispersionBranch 1 2 5 1 10 11 L
      let σ₂ := widthDispersionBranch2 1 2 5 1 10 11 L
      let A := Real.exp (k₀ * L)
      let B₂ := coeffRatioY 2 5 1 11 σ₂ k₀ * A
      (¬ ∃ B : ℝ, IsAmplitudeSolution 1 2 5 1 (-L) 0 10 11 σ₁ k₀ A B) ∧
      σ₂ k₀ ≠ 0 ∧
      dispersionLHS 1 2 5 1 (-L) 0 10 11 σ₂ k₀ = 0 ∧
      coeffH 2 5 1 11 σ₂ k₀ ≠ 0 ∧
      IsAmplitudeSolution 1 2 5 1 (-L) 0 10 11 σ₂ k₀ A B₂) ∧
    (∀ L > 0, ∀ (σ : ℝ → ℝ) (B : ℝ),
      dispersionLHS 1 2 5 1 (-L) 0 10 11 σ k₀ = 0 →
      IsAmplitudeSolution 1 2 5 1 (-L) 0 10 11 σ k₀ (Real.exp (k₀ * L)) B →
        |modalProfile (-L) 0 k₀ (Real.exp (k₀ * L)) B (-L)| < 1) := by
  intro k₀
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.2 (by norm_num)
  have hk₀_sq : k₀ ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk₀_cube : k₀ ^ 3 = 2 * k₀ := by rw [pow_succ, hk₀_sq]
  have hbt_eq : branchThreshold 1 2 5 1 10 11 = 1 := by
    rw [branchThreshold_def]
    have hm1 : max (0 : ℝ) ((2 - 1) * 1 / 10) = 1 / 10 := by norm_num
    have hm2 : max (0 : ℝ) ((5 - 2) * 1 / 11) = 3 / 11 := by norm_num
    rw [hm1, hm2]
    have hs1 : Real.sqrt (1 / 10) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    have hs2 : Real.sqrt (3 / 11) ≤ 1 := Real.sqrt_le_one.2 (by norm_num)
    exact max_eq_left (max_le hs1 hs2)
  have hbt_lt : branchThreshold 1 2 5 1 10 11 < k₀ := by
    rw [hbt_eq]
    exact Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)
  let E₀ : ℝ := -(19 / 2) * k₀
  have hE₀_neg : E₀ < 0 := by dsimp only [E₀]; linarith
  have hEa : edgeTermA 1 2 1 10 k₀ = E₀ := by
    rw [edgeTermA_def, hk₀_cube]; dsimp only [E₀]; ring
  have hEb : edgeTermB 2 5 1 11 k₀ = E₀ := by
    rw [edgeTermB_def, hk₀_cube]; dsimp only [E₀]; ring
  have hresH_eq : (5 - 2 : ℝ) * edgeTermA 1 2 1 10 k₀ = (1 + 2) * edgeTermB 2 5 1 11 k₀ := by
    rw [hEa, hEb]; ring
  have hresG_ne : (5 + 2 : ℝ) * edgeTermA 1 2 1 10 k₀ ≠ (1 + 2) * edgeTermB 2 5 1 11 k₀ := by
    rw [hEa, hEb]; intro h; linarith
  have hwSign : wSign 1 2 5 1 10 11 k₀ = 1 := by
    simp only [wSign, hEa, hEb]
    split_ifs with hle
    · rfl
    · exfalso; linarith
  refine ⟨by norm_num, hbt_lt, hresH_eq, hresG_ne, ?_, ?_⟩
  · intro L hL σ₁ σ₂ A B₂
    let α : ℝ := Real.exp (-2 * k₀ * L)
    have hα_pos : 0 < α := Real.exp_pos _
    have hα_lt : α < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt
    have hDisc_sqrt : Real.sqrt (wQuadDisc 1 2 5 1 10 11 L k₀) = -4 * (1 + α) * E₀ := by
      have hid : wQuadDisc 1 2 5 1 10 11 L k₀ = (-4 * (1 + α) * E₀) ^ 2 := by
        simp only [wQuadDisc, wQuadA2, wQuadB1, wQuadC0, hEa, hEb, α]
        ring
      have hpos : 0 ≤ -4 * (1 + α) * E₀ := by nlinarith
      rw [hid, Real.sqrt_sq hpos]
    have hexp_α : Real.exp (-2 * k₀ * L) = α := rfl
    have hσ₁_val : σ₁ k₀ = E₀ / 3 := by
      simp only [σ₁, widthDispersionBranch, wQuadA2, wQuadB1, hexp_α, hEa, hEb, hwSign, hDisc_sqrt]
      rw [div_eq_div_iff (by nlinarith) (by norm_num)]
      ring
    have hno_B : ¬ ∃ B : ℝ, IsAmplitudeSolution 1 2 5 1 (-L) 0 10 11 σ₁ k₀ A B := by
      rintro ⟨B, hamp⟩
      have helim := neg_two_mu_mul_exp_eq (by linarith : -L ≤ (0 : ℝ)) hamp
      have hexp1 : A * Real.exp (k₀ * (-L)) = 1 := by
        dsimp only [A]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have hD0 : coeffD 1 2 1 10 σ₁ k₀ = 0 := by
        rw [coeffD_def, hEa, hσ₁_val, div_div_eq_mul_div, mul_comm,
          mul_div_cancel_right₀ _ hE₀_neg.ne]
        norm_num
      rw [mul_assoc, hexp1, mul_one, hD0, neg_zero, zero_mul] at helim
      norm_num at helim
    obtain ⟨hσ₂_ne, hdisp₂⟩ := widthBranchSign_ne_zero_and_dispersionLHS_eq_zero
      (sgn := fun q ↦ -wSign 1 2 5 1 10 11 q) (σ := σ₂)
      (by rw [neg_sq]; exact wSign_sq 1 2 5 1 10 11 k₀)
      (by simp only [σ₂, widthDispersionBranch2, sub_eq_add_neg, neg_mul])
      (by norm_num) (by norm_num) (by norm_num) hL (by norm_num) (by norm_num) hbt_lt
    have hσ₂_val : σ₂ k₀ = (1 - α) / (7 + α) * E₀ := by
      simp only [σ₂, widthDispersionBranch2, wQuadA2, wQuadB1, hexp_α, hEa, hEb, hwSign,
        hDisc_sqrt, div_mul_eq_mul_div]
      rw [div_eq_div_iff (by nlinarith) (by linarith)]
      ring
    have hH₂_ne : coeffH 2 5 1 11 σ₂ k₀ ≠ 0 := by
      rw [coeffH_def, hEb, hσ₂_val]
      have hquot : E₀ / ((1 - α) / (7 + α) * E₀) = (7 + α) / (1 - α) := by
        field_simp [hE₀_neg.ne, h1α_pos.ne', (by linarith : 7 + α ≠ 0)]
      rw [hquot]
      have hgt7 : 7 < (7 + α) / (1 - α) := by
        rw [lt_div_iff₀ h1α_pos]; linarith
      linarith
    have hamp₂ : IsAmplitudeSolution 1 2 5 1 (-L) 0 10 11 σ₂ k₀ A B₂ := by
      have hsol := isAmplitudeSolution_of_dispersionLHS_eq_zero hdisp₂ hH₂_ne A
      simpa [B₂] using hsol
    exact ⟨hno_B, hσ₂_ne, hdisp₂, hH₂_ne, hamp₂⟩
  · intro L hL σ B hdisp hamp
    let α : ℝ := Real.exp (-2 * k₀ * L)
    have hα_pos : 0 < α := Real.exp_pos _
    have hα_lt : α < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    have h1α_pos : 0 < 1 - α := sub_pos.2 hα_lt
    let I : ℝ := E₀ / σ k₀
    have helim := neg_two_mu_mul_exp_eq (by linarith : -L ≤ (0 : ℝ)) hamp
    have hexp1 : Real.exp (k₀ * L) * Real.exp (k₀ * (-L)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [mul_assoc, hexp1, mul_one] at helim
    have hD_eq : coeffD 1 2 1 10 σ k₀ = 3 - I := by
      rw [coeffD_def, hEa]; dsimp only [I]; ring
    have h3I_ne : 3 - I ≠ 0 := by
      intro h0
      rw [hD_eq, h0, neg_zero, zero_mul] at helim
      norm_num at helim
    have hfactor : (3 - I) * ((1 - α) * I - (7 + α)) = 0 := by
      rw [dispersionLHS_def, coeffC_def, coeffD_def, coeffG_def, coeffH_def, hEa, hEb] at hdisp
      have hexp2 : Real.exp (2 * k₀ * (-L - 0)) = α := by dsimp only [α]; ring_nf
      rw [hexp2] at hdisp
      dsimp only [I]
      linear_combination hdisp
    have hI_rel : (1 - α) * I = 7 + α :=
      sub_eq_zero.1 ((mul_eq_zero.1 hfactor).resolve_left h3I_ne)
    have hI_gt7 : 7 < I := by
      have h1 : (1 - α) * 7 < (1 - α) * I := by linarith
      exact lt_of_mul_lt_mul_left h1 h1α_pos.le
    have hD_abs : 4 < |coeffD 1 2 1 10 σ k₀| := by
      rw [hD_eq, abs_of_neg (by linarith)]
      linarith
    have hprod_abs : |coeffD 1 2 1 10 σ k₀| *
        |modalProfile (-L) 0 k₀ (Real.exp (k₀ * L)) B (-L)| = 4 := by
      have helim' : coeffD 1 2 1 10 σ k₀ *
          modalProfile (-L) 0 k₀ (Real.exp (k₀ * L)) B (-L) = 4 := by linarith
      have habs := congr_arg abs helim'
      rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
    nlinarith [abs_nonneg (modalProfile (-L) 0 k₀ (Real.exp (k₀ * L)) B (-L)), hD_abs, hprod_abs]

/-! ### 4. Joint Intended-Domain Benchmark -/

/-- Comprehensive joint benchmark on physical parameters
$(\mu_L, \mu, \mu_R, U, T_a, T_b) = (1, 2, 3, 1, 1, 2)$ verifying simultaneously all standing
viscosity, velocity, and surface-tension inequalities, all surface-tension non-resonance
conditions, global positivity-range dispersion solvability, branch continuity, $d(k) \to 0$,
high-wavenumber constant-amplitude blow-up $|f(-10, k)| \to +\infty$ on $(a, b) = (-10, -1)$
($2 b - a > 0$), high-wavenumber constant-amplitude decay $f(-2, k) \to 0$ on
$(a, b) = (-2, -3 / 2)$ ($2 b - a < 0$), and fixed-wavenumber exponential layer-thickness growth
$|f_L(-L, k)| \to +\infty$ as $L \to \infty$ on $(-L, 0)$. -/
theorem intendedDomain_joint_benchmark :
    let σ₁ := dispersionBranch1 1 2 3 1 (-10) (-1) 1 2
    let B₁ := fun k ↦ coeffRatioY 2 3 1 2 σ₁ k * Real.exp (-2 * k)
    let σ₂ := dispersionBranch1 1 2 3 1 (-2) (-3 / 2) 1 2
    let B₂ := fun k ↦ coeffRatioY 2 3 1 2 σ₂ k * Real.exp (-3 * k)
    let σw := widthDispersionBranch 1 2 3 1 1 2
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < 2 ∧ (2 : ℝ) < 3 ∧ (-10 : ℝ) < -1 ∧ (-1 : ℝ) ≤ 0 ∧
      (0 : ℝ) < 2 * (-1 : ℝ) - (-10) ∧ (-2 : ℝ) < -3 / 2 ∧ (-3 / 2 : ℝ) ≤ 0 ∧
      2 * (-3 / 2 : ℝ) - (-2) < 0 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2) ∧
    ((2 : ℝ) / 1 ≠ (3 + 2) / (1 + 2) ∧ (2 : ℝ) / 1 ≠ (3 - 2) / (1 + 2) ∧
      (2 - 1 : ℝ) * 1 * 2 ≠ (3 - 2) * 1 * 1) ∧
    (∀ k > 0, σ₁ k ≠ 0 ∧ dispersionLHS 1 2 3 1 (-10) (-1) 1 2 σ₁ k = 0) ∧
    ContinuousOn σ₁ (Set.Ici (branchThreshold 1 2 3 1 1 2 + 1)) ∧
    Filter.Tendsto (coeffD 1 2 1 1 σ₁) Filter.atTop (nhds 0) ∧
    (∀ᶠ k in Filter.atTop,
      IsAmplitudeSolution 1 2 3 1 (-10) (-1) 1 2 σ₁ k 1 (B₁ k) ∧
      IsMiddleLayerODESolution (-10) (-1) k (modalProfile (-10) (-1) k 1 (B₁ k)) ∧
      IsOuterDecayProfile (-10) (-1) k (modalProfile (-10) (-1) k 1 (B₁ k))) ∧
    Filter.Tendsto (fun k ↦ |modalProfile (-10) (-1) k 1 (B₁ k) (-10)|)
      Filter.atTop Filter.atTop ∧
    (∀ᶠ k in Filter.atTop,
      IsAmplitudeSolution 1 2 3 1 (-2) (-3 / 2) 1 2 σ₂ k 1 (B₂ k)) ∧
    Filter.Tendsto (fun k ↦ modalProfile (-2) (-3 / 2) k 1 (B₂ k) (-2))
      Filter.atTop (nhds 0) ∧
    (∃ k > 0,
      let A := fun L ↦ Real.exp (k * L)
      let B := fun L ↦ coeffRatioY 2 3 1 2 (σw L) k * A L
      (∀ L > 0, IsAmplitudeSolution 1 2 3 1 (-L) 0 1 2 (σw L) k (A L) (B L)) ∧
      Filter.Tendsto (fun L ↦ |modalProfile (-L) 0 k (A L) (B L) (-L)|)
        Filter.atTop Filter.atTop) := by
  intro σ₁ B₁ σ₂ B₂ σw
  have hab₁ : (-10 : ℝ) < -1 := by norm_num
  obtain ⟨hamp₁, _, _, hmod_top₁, _⟩ :=
    constant_amplitude_unbounded_minus_ten_minus_one
      (μL := 1) (μ := 2) (μR := 3) (U := 1) (Ta := 1) (Tb := 2) (D := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) one_ne_zero
  obtain ⟨hamp₂, _, _, hmod_zero₂⟩ :=
    constant_amplitude_tendsto_zero_minus_two_minus_three_halves
      (μL := 1) (μ := 2) (μR := 3) (U := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
      (Ta := 1) (Tb := 2) (by norm_num) (by norm_num)
  obtain ⟨kw, hkw_pos, hall_w, _, _, htop_w⟩ :=
    remark4_exists_fixed_k_exponential_growth
      (μL := 1) (μ := 2) (μR := 3) (U := 1) (Ta := 1) (Tb := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨by norm_num, by norm_num,
    fun _ hk ↦ dispersionBranch1_ne_zero_and_dispersionLHS_eq_zero_of_pos
      (by norm_num) (by norm_num) (by norm_num) hab₁ (by norm_num) hk,
    continuousOn_dispersionBranch1
      (by norm_num) (by norm_num) (by norm_num) hab₁ (by norm_num) (by norm_num),
    tendsto_coeffD_dispersionBranch1 (by norm_num) hab₁ (by norm_num) (by norm_num),
    ?_, ?_, ?_, ?_, ⟨kw, hkw_pos, fun L hL ↦ (hall_w L hL).2.2.2.1, htop_w⟩⟩
  · filter_upwards [hamp₁] with k hk
    rw [mul_one] at hk
    exact ⟨hk, isMiddleLayerODESolution_modalProfile (-10) (-1) k 1 (B₁ k),
      isOuterDecayProfile_modalProfile hab₁.le k 1 (B₁ k)⟩
  · exact hmod_top₁.congr fun k ↦ by
      dsimp only [B₁]
      rw [mul_one]
  · filter_upwards [hamp₂] with k hk
    rwa [mul_one] at hk
  · exact hmod_zero₂.congr fun k ↦ by
      dsimp only [B₂]
      rw [mul_one]

end Papers.arxiv_2211_03519
