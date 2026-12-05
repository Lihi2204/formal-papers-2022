module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v1), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2208_06444.GasPipeSecondOrder
public import Papers.arxiv_2208_06444.ProblemAndMaster

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Gas Pipe Lipschitz Continuity, Derivative Bounds, and Box Filtering

This module formalizes under standard Lean axioms the outlet pressure law $p_v(p_u, \chi) :=
p(L, p_u, \chi)$ at the end of a cylindrical real-gas pipe, the subsonic pipe bound invariant,
multivariate Lipschitz continuity with respect to weighted $\ell_1$ norms on convex domains and
hyperrectangles, exact box-maximization and strict lower bounds for the first partial derivatives of
$p_v$, explicit box-dependent weighted $\ell_1$ Lipschitz seminorms for mass-flow variables, and
the sub-box infeasibility filter.

## Main declarations

- `Papers.arxiv_2208_06444.pipeOutletPressure`, `Papers.arxiv_2208_06444.PipeVarBounds`,
  `Papers.arxiv_2208_06444.SatisfiesGasPipeBounds`:
  outlet pressure function $p_v(p_u, \chi) = p(L, p_u, \chi)$, pipe variable bounds, and subsonic
  solvability over $[\underline{p}_u, \overline{p}_u] \times [\underline{\chi}, \overline{\chi}]$.
- `Papers.arxiv_2208_06444.abs_sub_le_weightedL1Seminorm_of_convex`,
  `Papers.arxiv_2208_06444.isLipschitzOnBox_weightedL1Seminorm`:
  multivariate Lipschitz continuity with constant $L = 1$ with respect to the weighted $\ell_1$
  seminorm on convex sets and coordinate boxes.
- `Papers.arxiv_2208_06444.isMaxOn_pipePressureDerivPu_of_fluxPlus_nonneg`,
  `Papers.arxiv_2208_06444.isMaxOn_pipePressureDerivPu_of_fluxPlus_neg`,
  `Papers.arxiv_2208_06444.isMaxOn_abs_pipePressureDerivPu`:
  maximizers of $\partial_{p_u} p_v$ on a nonempty sub-box $[\underline{p}_u^-, \overline{p}_u^+]
  \times [\chi^-, \chi^+]$.
- `Papers.arxiv_2208_06444.isMinOn_pipePressureDerivFlux_nonneg`,
  `Papers.arxiv_2208_06444.pipePressureDerivFlux_gt_reverse_of_fluxMinus_neg`,
  `Papers.arxiv_2208_06444.exists_isMinOn_pipePressureDerivFlux_nonpos`:
  exact minimizer on $\chi \ge 0$ and strict flow-reversal lower bound on $\chi \le 0$ for
  $\partial_\chi p_v$.
- `Papers.arxiv_2208_06444.pipeWeightPu`, `Papers.arxiv_2208_06444.pipeWeightFlow`,
  `Papers.arxiv_2208_06444.pipeBoxSeminorm`,
  `Papers.arxiv_2208_06444.isLipschitzOnBox_pipeOutletPressure_flow`,
  `Papers.arxiv_2208_06444.pipeOutletPressure_notMem_Icc_of_filter`:
  computable weighted $\ell_1$ seminorm and Lipschitz theorem for $(p_u, q) \mapsto
  p_v(p_u, q / A)$ and sub-box infeasibility pruning.

## Source correspondence

- `case-study-gas.tex` (Section 5.2, lines 335–450):
  outlet pressure $p_v(p_u, \chi)$, Assumption 2, Lemma 5.3, Theorem 5.4, and Theorem 5.5.
- `appendix.tex` (Appendix A, lines 479–517):
  proofs of Theorem 5.4 and Theorem 5.5.
- `case-study-gas.tex` (Section 5.3, lines 471–490):
  infeasible sub-box detection criterion.

## Formalization Notes

None (the Section 5.3 gas-pipe Big-$M$ formula and asymmetric flow counterexample are formalized
in `Papers.arxiv_2208_06444.GasPipeBigM`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

/-! ### Outlet pressure function and subsonic variable bounds -/

/-- Outlet gas pressure $p_v(p_u, \chi) := p(L, p_u, \chi)$ at the end $x = L$ of a pipe. -/
noncomputable def pipeOutletPressure (P : PipeParams) (p_u χ : ℝ) : ℝ :=
  pipePressure P P.length p_u χ

theorem pipeOutletPressure_def (P : PipeParams) (p_u χ : ℝ) :
    pipeOutletPressure P p_u χ = pipePressure P P.length p_u χ := rfl

/-- Pure-data lower and upper bounds on inlet pressure $p_u$, mass flow $q$, and outlet pressure
$p_v$ of a gas pipe. -/
@[ext]
structure PipeVarBounds where
  /-- Lower bound $\underline{p}_u$ on inlet pressure. -/
  puLb : ℝ
  /-- Upper bound $\overline{p}_u$ on inlet pressure. -/
  puUb : ℝ
  /-- Lower bound $\underline{q}$ on pipe mass flow. -/
  qLb : ℝ
  /-- Upper bound $\overline{q}$ on pipe mass flow. -/
  qUb : ℝ
  /-- Lower bound $\underline{p}_v$ on outlet pressure. -/
  pvLb : ℝ
  /-- Upper bound $\overline{p}_v$ on outlet pressure. -/
  pvUb : ℝ

/-- Derived lower mass-flux bound $\underline{\chi} = \underline{q} / A$. -/
noncomputable def PipeVarBounds.fluxLb (B : PipeVarBounds) (P : PipeParams) : ℝ :=
  B.qLb / P.crossArea

/-- Derived upper mass-flux bound $\overline{\chi} = \overline{q} / A$. -/
noncomputable def PipeVarBounds.fluxUb (B : PipeVarBounds) (P : PipeParams) : ℝ :=
  B.qUb / P.crossArea

theorem PipeVarBounds.fluxLb_def (B : PipeVarBounds) (P : PipeParams) :
    B.fluxLb P = B.qLb / P.crossArea := rfl

theorem PipeVarBounds.fluxUb_def (B : PipeVarBounds) (P : PipeParams) :
    B.fluxUb P = B.qUb / P.crossArea := rfl

/-- Standing subsonic bound condition for a gas pipe: ordered variable bounds together with
subsonic inlet and outlet pressures on the entire box
$[\underline{p}_u, \overline{p}_u] \times [\underline{\chi}, \overline{\chi}]$. -/
def SatisfiesGasPipeBounds (P : PipeParams) (B : PipeVarBounds) : Prop :=
  B.puLb ≤ B.puUb ∧ B.qLb ≤ B.qUb ∧ B.pvLb ≤ B.pvUb ∧
    ∀ p_u ∈ Set.Icc B.puLb B.puUb, ∀ χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P),
      HasSubsonicOutlet P P.length p_u χ

theorem satisfiesGasPipeBounds_def (P : PipeParams) (B : PipeVarBounds) :
    SatisfiesGasPipeBounds P B =
      (B.puLb ≤ B.puUb ∧ B.qLb ≤ B.qUb ∧ B.pvLb ≤ B.pvUb ∧
        ∀ p_u ∈ Set.Icc B.puLb B.puUb, ∀ χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P),
          HasSubsonicOutlet P P.length p_u χ) := rfl

@[simp, grind =]
theorem satisfiesGasPipeBounds_iff {P : PipeParams} {B : PipeVarBounds} :
    SatisfiesGasPipeBounds P B ↔
      B.puLb ≤ B.puUb ∧ B.qLb ≤ B.qUb ∧ B.pvLb ≤ B.pvUb ∧
        ∀ p_u ∈ Set.Icc B.puLb B.puUb, ∀ χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P),
          HasSubsonicOutlet P P.length p_u χ := Iff.rfl

section GasPipeBoundsAPI

variable {P : PipeParams} {B : PipeVarBounds}

theorem SatisfiesGasPipeBounds.puLb_le_puUb (hB : SatisfiesGasPipeBounds P B) :
    B.puLb ≤ B.puUb := hB.1

theorem SatisfiesGasPipeBounds.qLb_le_qUb (hB : SatisfiesGasPipeBounds P B) :
    B.qLb ≤ B.qUb := hB.2.1

theorem SatisfiesGasPipeBounds.pvLb_le_pvUb (hB : SatisfiesGasPipeBounds P B) :
    B.pvLb ≤ B.pvUb := hB.2.2.1

theorem SatisfiesGasPipeBounds.fluxLb_le_fluxUb (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) : B.fluxLb P ≤ B.fluxUb P :=
  div_le_div_of_nonneg_right hB.qLb_le_qUb hP.crossArea_pos.le

theorem SatisfiesGasPipeBounds.hasSubsonicOutlet (hB : SatisfiesGasPipeBounds P B)
    {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb)
    (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    HasSubsonicOutlet P P.length p_u χ :=
  hB.2.2.2 p_u hpu χ hχ

/-- Every inlet pressure in $[\underline{p}_u, \overline{p}_u]$ lies in the subsonic interval
$(|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$ for every $\chi \in [\underline{\chi},
\overline{\chi}]$. -/
theorem SatisfiesGasPipeBounds.pu_mem_subsonicInterval (hB : SatisfiesGasPipeBounds P B)
    {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb)
    (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    p_u ∈ subsonicInterval P χ :=
  (hB.hasSubsonicOutlet hpu hχ).1

/-- For every $(p_u, \chi) \in [\underline{p}_u, \overline{p}_u] \times [\underline{\chi},
\overline{\chi}]$, the outlet pressure $p_v(p_u, \chi)$ lies in the subsonic interval
$(|\chi| \sqrt{R_{\mathrm{s}} T}, 1 / |\alpha|)$. -/
theorem SatisfiesGasPipeBounds.outlet_mem_subsonicInterval (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb)
    (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    pipeOutletPressure P p_u χ ∈ subsonicInterval P χ :=
  pipePressure_mem_subsonicInterval hP (hB.hasSubsonicOutlet hpu hχ)

/-- Under `IsPhysicalPipe` and `SatisfiesGasPipeBounds`, the lower inlet pressure bound
$\underline{p}_u$ is strictly positive. -/
theorem SatisfiesGasPipeBounds.puLb_pos (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) : 0 < B.puLb := by
  have hSub := hB.pu_mem_subsonicInterval ⟨le_rfl, hB.puLb_le_puUb⟩
    ⟨le_rfl, hB.fluxLb_le_fluxUb hP⟩
  exact (subsonicInterval_bounds hP hSub).2.2

/-- Strict positivity of inlet pressure, subsonic denominator $p_u^2 - \chi^2 R_{\mathrm{s}} T > 0$,
and compressibility factor $1 + \alpha p_u > 0$ across the pipe domain. -/
theorem SatisfiesGasPipeBounds.pu_bounds (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb)
    (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    0 < p_u ^ 2 - χ ^ 2 * P.rsT ∧ 0 < 1 + P.agaAlpha * p_u ∧ 0 < p_u :=
  subsonicInterval_bounds hP (hB.pu_mem_subsonicInterval hpu hχ)

/-- Strict positivity of outlet pressure $p_v(p_u, \chi) > 0$, subsonic denominator
$p_v^2 - \chi^2 R_{\mathrm{s}} T > 0$, and compressibility factor $1 + \alpha p_v > 0$ across the
pipe domain. -/
theorem SatisfiesGasPipeBounds.outlet_bounds (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb)
    (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    0 < pipeOutletPressure P p_u χ ^ 2 - χ ^ 2 * P.rsT ∧
      0 < 1 + P.agaAlpha * pipeOutletPressure P p_u χ ∧
      0 < pipeOutletPressure P p_u χ :=
  subsonicInterval_bounds hP (hB.outlet_mem_subsonicInterval hP hpu hχ)

theorem SatisfiesGasPipeBounds.outlet_pos (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {p_u χ : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb)
    (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    0 < pipeOutletPressure P p_u χ :=
  (hB.outlet_bounds hP hpu hχ).2.2

/-- Strict monotonicity of $p_u \mapsto p_v(p_u, \chi)$ on $[\underline{p}_u, \overline{p}_u]$. -/
theorem strictMonoOn_pipeOutletPressure_pu (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {χ : ℝ} (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    StrictMonoOn (fun u ↦ pipeOutletPressure P u χ) (Set.Icc B.puLb B.puUb) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · intro u hu
    exact (hasDerivAt_pipePressure_pu hP
      (hB.hasSubsonicOutlet hu hχ)).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    have huIcc : u ∈ Set.Icc B.puLb B.puUb := ⟨hu.1.le, hu.2.le⟩
    have hOut := hB.hasSubsonicOutlet huIcc hχ
    rw [show (fun u ↦ pipeOutletPressure P u χ) = (fun u ↦ pipePressure P P.length u χ) from rfl,
      (hasDerivAt_pipePressure_pu hP hOut).deriv]
    exact pipePressureDerivPu_pos hP hOut

/-- Antitonicity of $\chi \mapsto p_v(p_u, \chi)$ on $[\underline{\chi}, \overline{\chi}]$. -/
theorem antitoneOn_pipeOutletPressure_flux (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {p_u : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb) :
    AntitoneOn (fun q ↦ pipeOutletPressure P p_u q) (Set.Icc (B.fluxLb P) (B.fluxUb P)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
  · intro q hq
    exact (hasDerivAt_pipePressure_flux hP
      (hB.hasSubsonicOutlet hpu hq)).continuousAt.continuousWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    exact (hasDerivAt_pipePressure_flux hP
      (hB.hasSubsonicOutlet hpu ⟨hq.1.le, hq.2.le⟩)).differentiableAt.differentiableWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    have hqIcc : q ∈ Set.Icc (B.fluxLb P) (B.fluxUb P) := ⟨hq.1.le, hq.2.le⟩
    have hOut := hB.hasSubsonicOutlet hpu hqIcc
    have hEq : (fun q ↦ pipeOutletPressure P p_u q) = fun q ↦ pipePressure P P.length p_u q := rfl
    rw [hEq, (hasDerivAt_pipePressure_flux hP hOut).deriv]
    by_cases hq0 : q = 0
    · simp [hq0]
    · exact (pipePressureDerivFlux_neg hP hP.length_pos hq0 hOut).le

end GasPipeBoundsAPI

/-! ### Multivariate Lipschitz continuity for weighted $\ell_1$ seminorms -/

/-- Multivariate Lipschitz bound on a convex set $D \subseteq \mathbb{R}^\iota$: if $f$ has
Fréchet derivative $\sum_i \partial_i f(x) \mathrm{proj}_i$ within $D$ with $|\partial_i f(x)| \le
w_i$ for all $x \in D$, then $|f(x) - f(y)| \le \lVert x - y \rVert_w$ for all $x, y \in D$. -/
theorem abs_sub_le_weightedL1Seminorm_of_convexWithin {ι : Type*} [Fintype ι]
    {D : Set (ι → ℝ)} (hConv : Convex ℝ D) {f : (ι → ℝ) → ℝ} {df : ι → (ι → ℝ) → ℝ}
    {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i)
    (hf : ∀ x ∈ D, HasFDerivWithinAt f
      (∑ i : ι, df i x • ContinuousLinearMap.proj (R := ℝ) i) D x)
    (hBound : ∀ i : ι, ∀ x ∈ D, |df i x| ≤ w i)
    {x y : ι → ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    |f x - f y| ≤ weightedL1Seminorm w hw (x - y) := by
  let γ : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • y + t • x
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D := fun t ht ↦
    hConv hy hx (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (x - y) t := fun t ↦ by
    have h1 : HasDerivAt γ ((-1 : ℝ) • y + (1 : ℝ) • x) t :=
      (((hasDerivAt_id t).const_sub 1).smul_const y).add ((hasDerivAt_id t).smul_const x)
    exact (show (-1 : ℝ) • y + (1 : ℝ) • x = x - y by ext; simp; ring) ▸ h1
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ γ) (∑ i : ι, df i (γ t) * (x i - y i)) (Set.Icc 0 1) t := by
    intro t ht
    have hcomp := (hf (γ t) (hγ_mem t ht)).comp_hasDerivWithinAt t
      (hγ_deriv t).hasDerivWithinAt hγ_mem
    exact hcomp.congr_deriv (by simp [smul_eq_mul, mul_comm])
  have hg_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖∑ i : ι, df i (γ t) * (x i - y i)‖ ≤ weightedL1Seminorm w hw (x - y) := by
    intro t ht
    rw [Real.norm_eq_abs, weightedL1Seminorm_apply]
    calc |∑ i : ι, df i (γ t) * (x i - y i)|
        ≤ ∑ i : ι, |df i (γ t) * (x i - y i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, |x i - y i| * |df i (γ t)| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm]
      _ ≤ ∑ i : ι, |x i - y i| * w i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hBound i (γ t) (hγ_mem t ht)) (abs_nonneg _)
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hγ0 : (f ∘ γ) 0 = f y := by simp [γ]
  have hγ1 : (f ∘ γ) 1 = f x := by simp [γ]
  rw [hγ1, hγ0] at hMVT
  simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hMVT

/-- Multivariate Lipschitz bound on a convex set $D \subseteq \mathbb{R}^\iota$ for functions
Fréchet-differentiable at each point of $D$. -/
theorem abs_sub_le_weightedL1Seminorm_of_convex {ι : Type*} [Fintype ι]
    {D : Set (ι → ℝ)} (hConv : Convex ℝ D) {f : (ι → ℝ) → ℝ} {df : ι → (ι → ℝ) → ℝ}
    {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i)
    (hf : ∀ x ∈ D, HasFDerivAt f
      (∑ i : ι, df i x • ContinuousLinearMap.proj (R := ℝ) i) x)
    (hBound : ∀ i : ι, ∀ x ∈ D, |df i x| ≤ w i)
    {x y : ι → ℝ} (hx : x ∈ D) (hy : y ∈ D) :
    |f x - f y| ≤ weightedL1Seminorm w hw (x - y) :=
  abs_sub_le_weightedL1Seminorm_of_convexWithin hConv hw
    (fun z hz ↦ (hf z hz).hasFDerivWithinAt) hBound hx hy

/-- Box corollary: any function on `Set.Icc vLb vUb` whose partial derivatives are bounded in
magnitude by `w` is Lipschitz continuous with constant $L = 1$ with respect to
`weightedL1Seminorm w hw`. -/
theorem isLipschitzOnBox_weightedL1Seminorm {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {df : ι → (ι → ℝ) → ℝ} {w : ι → ℝ} (hw : ∀ i : ι, 0 ≤ w i)
    {vLb vUb : ι → ℝ}
    (hf : ∀ x ∈ Set.Icc vLb vUb, HasFDerivAt f
      (∑ i : ι, df i x • ContinuousLinearMap.proj (R := ℝ) i) x)
    (hBound : ∀ i : ι, ∀ x ∈ Set.Icc vLb vUb, |df i x| ≤ w i) :
    IsLipschitzOnBox f (weightedL1Seminorm w hw) 1 vLb vUb :=
  ⟨zero_le_one, fun x hx y hy ↦ by
    simpa only [one_mul] using
      abs_sub_le_weightedL1Seminorm_of_convex (convex_Icc vLb vUb) hw hf hBound hx hy⟩

/-! ### Extrema of $\partial_{p_u} p_v$ and $\partial_\chi p_v$ on sub-boxes -/

section PipeDerivBounds

variable {P : PipeParams} {B : PipeVarBounds}
  {puMinus puPlus fluxMinus fluxPlus : ℝ}

private theorem pipePressureDerivPuFlux_nonneg (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hOut : HasSubsonicOutlet P x p_u χ) :
    0 ≤ pipePressureDerivPuFlux P x p_u χ := by
  by_cases hχ : χ = 0
  · subst hχ; rw [pipePressureDerivPuFlux_zero hP hOut.1]
  · exact (pipePressureDerivPuFlux_pos hP hx hχ hOut).le

private theorem monotoneOn_pipePressureDerivPu_flux (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {p_u : ℝ} (hpu : p_u ∈ Set.Icc B.puLb B.puUb) :
    MonotoneOn (fun q ↦ pipePressureDerivPu P P.length p_u q)
      (Set.Icc (B.fluxLb P) (B.fluxUb P)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro q hq
    exact (hasDerivAt_pipePressureDerivPu_flux hP
      (hB.hasSubsonicOutlet hpu hq)).continuousAt.continuousWithinAt
  · intro q hq; rw [interior_Icc] at hq
    exact (hasDerivAt_pipePressureDerivPu_flux hP
      (hB.hasSubsonicOutlet hpu ⟨hq.1.le, hq.2.le⟩)).differentiableAt.differentiableWithinAt
  · intro q hq; rw [interior_Icc] at hq
    have hOut := hB.hasSubsonicOutlet hpu ⟨hq.1.le, hq.2.le⟩
    rw [(hasDerivAt_pipePressureDerivPu_flux hP hOut).deriv]
    exact pipePressureDerivPuFlux_nonneg hP hP.length_pos hOut

private theorem monotoneOn_pipePressureDerivFlux_pu (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) {χ : ℝ} (hχ : χ ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    MonotoneOn (fun u ↦ pipePressureDerivFlux P P.length u χ) (Set.Icc B.puLb B.puUb) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro u hu
    exact (hasDerivAt_pipePressureDerivFlux_pu hP
      (hB.hasSubsonicOutlet hu hχ)).continuousAt.continuousWithinAt
  · intro u hu; rw [interior_Icc] at hu
    exact (hasDerivAt_pipePressureDerivFlux_pu hP
      (hB.hasSubsonicOutlet ⟨hu.1.le, hu.2.le⟩ hχ)).differentiableAt.differentiableWithinAt
  · intro u hu; rw [interior_Icc] at hu
    have hOut := hB.hasSubsonicOutlet ⟨hu.1.le, hu.2.le⟩ hχ
    rw [(hasDerivAt_pipePressureDerivFlux_pu hP hOut).deriv]
    exact pipePressureDerivPuFlux_nonneg hP hP.length_pos hOut

private theorem pipePressureDerivPuPu_nonpos_of_nonneg (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : 0 ≤ χ) (hOut : HasSubsonicOutlet P x p_u χ) :
    pipePressureDerivPuPu P x p_u χ ≤ 0 := by
  have hsign := pipePressureDerivPuPu_sign hP hx hOut
  rcases eq_or_lt_of_le hχ with rfl | hpos
  · simp at hsign; exact hsign.le
  · rw [Real.sign_of_pos hpos] at hsign
    rcases lt_trichotomy (pipePressureDerivPuPu P x p_u χ) 0 with h | h | h
    · exact h.le
    · simp [h] at hsign
    · rw [Real.sign_of_pos h] at hsign; norm_num at hsign

private theorem pipePressureDerivPuPu_pos_of_neg (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hx : 0 < x) (hχ : χ < 0) (hOut : HasSubsonicOutlet P x p_u χ) :
    0 < pipePressureDerivPuPu P x p_u χ := by
  have hsign := pipePressureDerivPuPu_sign hP hx hOut
  rw [Real.sign_of_neg hχ] at hsign
  rcases lt_trichotomy 0 (pipePressureDerivPuPu P x p_u χ) with h | h | h
  · exact h
  · simp [← h] at hsign
  · rw [Real.sign_of_neg h] at hsign; norm_num at hsign

/-- Strict positivity $\frac{\partial p_v}{\partial p_u}(p_u, \chi) > 0$ at every point of a
sub-box $[p_u^-, p_u^+] \times [\chi^-, \chi^+] \subseteq [\underline{p}_u, \overline{p}_u]
\times [\underline{\chi}, \overline{\chi}]$. -/
theorem pipePressureDerivPu_pos_on_box (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    {uq : ℝ × ℝ} (huq : uq ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) :
    0 < pipePressureDerivPu P P.length uq.1 uq.2 :=
  pipePressureDerivPu_pos hP (hB.hasSubsonicOutlet (hSubPu huq.1) (hSubFlux huq.2))

/-- When $\chi^+ \ge 0$, $\frac{\partial p_v}{\partial p_u}$ attains its maximum over a nonempty
sub-box $[p_u^-, p_u^+] \times [\chi^-, \chi^+]$ at $(p_u^-, \chi^+)$. -/
theorem isMaxOn_pipePressureDerivPu_of_fluxPlus_nonneg (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    (hfp : 0 ≤ fluxPlus) :
    (puMinus, fluxPlus) ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus ∧
      IsMaxOn (fun uq : ℝ × ℝ ↦ pipePressureDerivPu P P.length uq.1 uq.2)
        (Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) (puMinus, fluxPlus) := by
  have hfp_mem : fluxPlus ∈ Set.Icc (B.fluxLb P) (B.fluxUb P) :=
    hSubFlux ⟨hflux, le_rfl⟩
  have hAntiPu : AntitoneOn (fun u ↦ pipePressureDerivPu P P.length u fluxPlus)
      (Set.Icc B.puLb B.puUb) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro u hu
      exact (hasDerivAt_pipePressureDerivPu_pu hP
        (hB.hasSubsonicOutlet hu hfp_mem)).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_pipePressureDerivPu_pu hP
        (hB.hasSubsonicOutlet ⟨hu.1.le, hu.2.le⟩ hfp_mem)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      have hOut := hB.hasSubsonicOutlet ⟨hu.1.le, hu.2.le⟩ hfp_mem
      rw [(hasDerivAt_pipePressureDerivPu_pu hP hOut).deriv]
      exact pipePressureDerivPuPu_nonpos_of_nonneg hP hP.length_pos hfp hOut
  refine ⟨⟨⟨le_rfl, hpu⟩, ⟨hflux, le_rfl⟩⟩, fun uq huq ↦ ?_⟩
  have h1 : pipePressureDerivPu P P.length uq.1 uq.2 ≤
      pipePressureDerivPu P P.length uq.1 fluxPlus :=
    monotoneOn_pipePressureDerivPu_flux hP hB (hSubPu huq.1) (hSubFlux huq.2) hfp_mem huq.2.2
  have h2 : pipePressureDerivPu P P.length uq.1 fluxPlus ≤
      pipePressureDerivPu P P.length puMinus fluxPlus :=
    hAntiPu (hSubPu ⟨le_rfl, hpu⟩) (hSubPu huq.1) huq.1.1
  exact h1.trans h2

/-- When $\chi^+ < 0$, $\frac{\partial p_v}{\partial p_u}$ attains its maximum over a nonempty
sub-box $[p_u^-, p_u^+] \times [\chi^-, \chi^+]$ at $(p_u^+, \chi^+)$. -/
theorem isMaxOn_pipePressureDerivPu_of_fluxPlus_neg (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    (hfp : fluxPlus < 0) :
    (puPlus, fluxPlus) ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus ∧
      IsMaxOn (fun uq : ℝ × ℝ ↦ pipePressureDerivPu P P.length uq.1 uq.2)
        (Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) (puPlus, fluxPlus) := by
  have hfp_mem : fluxPlus ∈ Set.Icc (B.fluxLb P) (B.fluxUb P) :=
    hSubFlux ⟨hflux, le_rfl⟩
  have hMonoPu : MonotoneOn (fun u ↦ pipePressureDerivPu P P.length u fluxPlus)
      (Set.Icc B.puLb B.puUb) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro u hu
      exact (hasDerivAt_pipePressureDerivPu_pu hP
        (hB.hasSubsonicOutlet hu hfp_mem)).continuousAt.continuousWithinAt
    · intro u hu; rw [interior_Icc] at hu
      exact (hasDerivAt_pipePressureDerivPu_pu hP
        (hB.hasSubsonicOutlet ⟨hu.1.le, hu.2.le⟩ hfp_mem)).differentiableAt.differentiableWithinAt
    · intro u hu; rw [interior_Icc] at hu
      have hOut := hB.hasSubsonicOutlet ⟨hu.1.le, hu.2.le⟩ hfp_mem
      rw [(hasDerivAt_pipePressureDerivPu_pu hP hOut).deriv]
      exact (pipePressureDerivPuPu_pos_of_neg hP hP.length_pos hfp hOut).le
  refine ⟨⟨⟨hpu, le_rfl⟩, ⟨hflux, le_rfl⟩⟩, fun uq huq ↦ ?_⟩
  have h1 : pipePressureDerivPu P P.length uq.1 uq.2 ≤
      pipePressureDerivPu P P.length uq.1 fluxPlus :=
    monotoneOn_pipePressureDerivPu_flux hP hB (hSubPu huq.1) (hSubFlux huq.2) hfp_mem huq.2.2
  have h2 : pipePressureDerivPu P P.length uq.1 fluxPlus ≤
      pipePressureDerivPu P P.length puPlus fluxPlus :=
    hMonoPu (hSubPu huq.1) (hSubPu ⟨hpu, le_rfl⟩) huq.1.2
  exact h1.trans h2

/-- Combined maximizer of $\left|\frac{\partial p_v}{\partial p_u}\right|$ on a nonempty sub-box
$[p_u^-, p_u^+] \times [\chi^-, \chi^+]$: attained at $(p_u^-, \chi^+)$ if $\chi^+ \ge 0$, and at
$(p_u^+, \chi^+)$ otherwise. -/
theorem isMaxOn_abs_pipePressureDerivPu (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    let uStar := (if 0 ≤ fluxPlus then puMinus else puPlus, fluxPlus)
    uStar ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus ∧
      IsMaxOn (fun uq : ℝ × ℝ ↦ |pipePressureDerivPu P P.length uq.1 uq.2|)
        (Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) uStar := by
  dsimp only
  by_cases hfp : 0 ≤ fluxPlus
  · rw [ite_eq_left hfp]
    obtain ⟨hMem, hMax⟩ :=
      isMaxOn_pipePressureDerivPu_of_fluxPlus_nonneg hP hB hpu hflux hSubPu hSubFlux hfp
    refine ⟨hMem, fun uq huq ↦ ?_⟩
    change |pipePressureDerivPu P P.length uq.1 uq.2| ≤
      |pipePressureDerivPu P P.length puMinus fluxPlus|
    rw [abs_of_pos (pipePressureDerivPu_pos_on_box hP hB hSubPu hSubFlux huq),
      abs_of_pos (pipePressureDerivPu_pos_on_box hP hB hSubPu hSubFlux hMem)]
    exact hMax huq
  · rw [ite_eq_right hfp]
    obtain ⟨hMem, hMax⟩ := isMaxOn_pipePressureDerivPu_of_fluxPlus_neg hP hB hpu hflux hSubPu
      hSubFlux (lt_of_not_ge hfp)
    refine ⟨hMem, fun uq huq ↦ ?_⟩
    change |pipePressureDerivPu P P.length uq.1 uq.2| ≤
      |pipePressureDerivPu P P.length puPlus fluxPlus|
    rw [abs_of_pos (pipePressureDerivPu_pos_on_box hP hB hSubPu hSubFlux huq),
      abs_of_pos (pipePressureDerivPu_pos_on_box hP hB hSubPu hSubFlux hMem)]
    exact hMax huq

/-- Nonpositivity $\frac{\partial p_v}{\partial \chi}(p_u, \chi) \le 0$ at every point of a
sub-box $[p_u^-, p_u^+] \times [\chi^-, \chi^+] \subseteq [\underline{p}_u, \overline{p}_u]
\times [\underline{\chi}, \overline{\chi}]$. -/
theorem pipePressureDerivFlux_nonpos_on_box (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    {uq : ℝ × ℝ} (huq : uq ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) :
    pipePressureDerivFlux P P.length uq.1 uq.2 ≤ 0 := by
  by_cases hχ : uq.2 = 0
  · simp [hχ]
  · exact (pipePressureDerivFlux_neg hP hP.length_pos hχ
      (hB.hasSubsonicOutlet (hSubPu huq.1) (hSubFlux huq.2))).le

private theorem continuousAt_pipePressureDerivFlux_joint (hP : IsPhysicalPipe P)
    {x p_u χ : ℝ} (hOut : HasSubsonicOutlet P x p_u χ) :
    ContinuousAt (fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P x uq.1 uq.2) (p_u, χ) := by
  set p := pipePressure P x p_u χ
  have hp_sub : p ∈ subsonicInterval P χ := pipePressure_mem_subsonicInterval hP hOut
  rcases subsonicInterval_bounds hP hp_sub with ⟨_, hcf_p, hp_pos⟩
  rcases subsonicInterval_bounds hP hOut.1 with ⟨_, hcf_u, hpu_pos⟩
  have hContP : ContinuousAt (fun uq : ℝ × ℝ ↦ pipePressure P x uq.1 uq.2) (p_u, χ) :=
    continuousAt_pipePressure hP hOut
  have hEq : (fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P x uq.1 uq.2) =
      fun uq : ℝ × ℝ ↦
        (2 * uq.2 * P.rsT * Real.log (((1 + P.agaAlpha * uq.1) * pipePressure P x uq.1 uq.2) /
            ((1 + P.agaAlpha * pipePressure P x uq.1 uq.2) * uq.1)) -
          P.rsT * |uq.2| * P.scaledFriction * x) /
        ((pipePressure P x uq.1 uq.2 ^ 2 - uq.2 ^ 2 * P.rsT) /
          (pipePressure P x uq.1 uq.2 * (1 + P.agaAlpha * pipePressure P x uq.1 uq.2))) := by
    ext uq; rw [pipePressureDerivFlux_def, pipeAuxFDeriv_def]
  rw [hEq]
  have hRatioCont : ContinuousAt
      (fun uq : ℝ × ℝ ↦ ((1 + P.agaAlpha * uq.1) * pipePressure P x uq.1 uq.2) /
        ((1 + P.agaAlpha * pipePressure P x uq.1 uq.2) * uq.1)) (p_u, χ) := by
    refine ContinuousAt.div ?_ ?_ (mul_ne_zero hcf_p.ne' hpu_pos.ne')
    · exact (continuousAt_const.add (continuousAt_const.mul continuousAt_fst)).mul hContP
    · exact (continuousAt_const.add (continuousAt_const.mul hContP)).mul continuousAt_fst
  have hLogCont := hRatioCont.log (div_pos (mul_pos hcf_u hp_pos) (mul_pos hcf_p hpu_pos)).ne'
  have hDenCont : ContinuousAt
      (fun uq : ℝ × ℝ ↦ (pipePressure P x uq.1 uq.2 ^ 2 - uq.2 ^ 2 * P.rsT) /
        (pipePressure P x uq.1 uq.2 * (1 + P.agaAlpha * pipePressure P x uq.1 uq.2))) (p_u, χ) := by
    refine ContinuousAt.div ?_ ?_ (mul_ne_zero hp_pos.ne' hcf_p.ne')
    · exact (hContP.pow 2).sub ((continuousAt_snd.pow 2).mul continuousAt_const)
    · exact hContP.mul (continuousAt_const.add (continuousAt_const.mul hContP))
  have hNumCont : ContinuousAt
      (fun uq : ℝ × ℝ ↦
        2 * uq.2 * P.rsT * Real.log (((1 + P.agaAlpha * uq.1) * pipePressure P x uq.1 uq.2) /
          ((1 + P.agaAlpha * pipePressure P x uq.1 uq.2) * uq.1)) -
        P.rsT * |uq.2| * P.scaledFriction * x) (p_u, χ) :=
    (((continuousAt_const.mul continuousAt_snd).mul continuousAt_const).mul hLogCont).sub
      (((continuousAt_const.mul (continuous_abs.continuousAt.comp continuousAt_snd)).mul
        continuousAt_const).mul continuousAt_const)
  have hFpPos := pipeAuxFDeriv_pos hP hp_sub
  rw [pipeAuxFDeriv_def] at hFpPos
  exact hNumCont.div hDenCont hFpPos.ne'

/-- First part of the mass-flux sensitivity bound: if $\chi^+ \ge 0$ on a nonempty sub-box
$X = [p_u^-, p_u^+] \times [\chi^-, \chi^+]$, then $(p_u^-, \chi^+)$ minimizes
$\frac{\partial p_v}{\partial \chi}$ (and maximizes
$\left|\frac{\partial p_v}{\partial \chi}\right|$) over $X \cap (\mathbb{R} \times
\mathbb{R}_{\ge 0})$. -/
theorem isMinOn_pipePressureDerivFlux_nonneg (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    (hfp : 0 ≤ fluxPlus) :
    let S := (Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) ∩ (Set.univ ×ˢ Set.Ici 0)
    (puMinus, fluxPlus) ∈ S ∧
      IsMinOn (fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) S
        (puMinus, fluxPlus) ∧
      IsMaxOn (fun uq : ℝ × ℝ ↦ |pipePressureDerivFlux P P.length uq.1 uq.2|) S
        (puMinus, fluxPlus) ∧
      sInf ((fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) '' S) =
        pipePressureDerivFlux P P.length puMinus fluxPlus := by
  intro S
  have hMem : (puMinus, fluxPlus) ∈ S := ⟨⟨⟨le_rfl, hpu⟩, ⟨hflux, le_rfl⟩⟩, ⟨trivial, hfp⟩⟩
  let a := max 0 fluxMinus
  have ha0 : 0 ≤ a := le_max_left 0 fluxMinus
  have ha_le_fp : a ≤ fluxPlus := max_le hfp hflux
  have hSubA : Set.Icc a fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P) :=
    (Set.Icc_subset_Icc_left (le_max_right 0 fluxMinus)).trans hSubFlux
  have hpuMinus_mem : puMinus ∈ Set.Icc B.puLb B.puUb := hSubPu ⟨le_rfl, hpu⟩
  have hAntiQ : AntitoneOn (fun q ↦ pipePressureDerivFlux P P.length puMinus q)
      (Set.Icc a fluxPlus) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro q hq
      have hCont := continuousAt_pipePressureDerivFlux_joint hP
        (hB.hasSubsonicOutlet hpuMinus_mem (hSubA hq))
      have hin : ContinuousAt (fun r : ℝ ↦ (puMinus, r)) q :=
        continuousAt_const.prodMk continuousAt_id
      exact (hCont.comp hin).continuousWithinAt
    · intro q hq; rw [interior_Icc] at hq
      have hq_pos : 0 < q := lt_of_le_of_lt ha0 hq.1
      exact (hasDerivAt_pipePressureDerivFlux_flux hP hq_pos.ne'
        (hB.hasSubsonicOutlet hpuMinus_mem
          (hSubA ⟨hq.1.le, hq.2.le⟩))).differentiableAt.differentiableWithinAt
    · intro q hq; rw [interior_Icc] at hq
      have hq_pos : 0 < q := lt_of_le_of_lt ha0 hq.1
      have hOut := hB.hasSubsonicOutlet hpuMinus_mem (hSubA ⟨hq.1.le, hq.2.le⟩)
      rw [(hasDerivAt_pipePressureDerivFlux_flux hP hq_pos.ne' hOut).deriv]
      exact (pipePressureDerivFluxFlux_neg_of_flux_pos hP hP.length_pos hq_pos hOut).le
  have hMin : IsMinOn (fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) S
      (puMinus, fluxPlus) := by
    intro uq huq
    have hq_mem_a : uq.2 ∈ Set.Icc a fluxPlus := ⟨max_le huq.2.2 huq.1.2.1, huq.1.2.2⟩
    have h1 : pipePressureDerivFlux P P.length puMinus fluxPlus ≤
        pipePressureDerivFlux P P.length puMinus uq.2 :=
      hAntiQ hq_mem_a ⟨ha_le_fp, le_rfl⟩ huq.1.2.2
    have h2 : pipePressureDerivFlux P P.length puMinus uq.2 ≤
        pipePressureDerivFlux P P.length uq.1 uq.2 :=
      monotoneOn_pipePressureDerivFlux_pu hP hB (hSubFlux huq.1.2)
        hpuMinus_mem (hSubPu huq.1.1) huq.1.1.1
    exact h1.trans h2
  have hMaxAbs : IsMaxOn (fun uq : ℝ × ℝ ↦ |pipePressureDerivFlux P P.length uq.1 uq.2|) S
      (puMinus, fluxPlus) := by
    intro uq huq
    change |pipePressureDerivFlux P P.length uq.1 uq.2| ≤
      |pipePressureDerivFlux P P.length puMinus fluxPlus|
    rw [abs_of_nonpos (pipePressureDerivFlux_nonpos_on_box hP hB hSubPu hSubFlux huq.1),
      abs_of_nonpos (pipePressureDerivFlux_nonpos_on_box hP hB hSubPu hSubFlux hMem.1)]
    exact neg_le_neg (hMin huq)
  have hsInf : sInf ((fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) '' S) =
      pipePressureDerivFlux P P.length puMinus fluxPlus := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨pipePressureDerivFlux P P.length puMinus fluxPlus,
        by rintro _ ⟨z, hz, rfl⟩; exact hMin hz⟩ ⟨(puMinus, fluxPlus), hMem, rfl⟩
    · exact le_csInf ⟨_, (puMinus, fluxPlus), hMem, rfl⟩
        (by rintro _ ⟨z, hz, rfl⟩; exact hMin hz)
  exact ⟨hMem, hMin, hMaxAbs, hsInf⟩

/-- Pointwise strict flow-reversal lower bound for $\chi \le 0$: when $\chi^- < 0$, every
$(p_u, \chi) \in ([p_u^-, p_u^+] \times [\chi^-, \chi^+]) \cap (\mathbb{R} \times
\mathbb{R}_{\le 0})$ satisfies $\frac{\partial p_v}{\partial \chi}(p_v(p_u^-, \chi^-), -\chi^-) <
\frac{\partial p_v}{\partial \chi}(p_u, \chi)$. -/
theorem pipePressureDerivFlux_gt_reverse_of_fluxMinus_neg (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    (hfm : fluxMinus < 0) {uq : ℝ × ℝ}
    (huq : uq ∈ (Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) ∩
      (Set.univ ×ˢ Set.Iic 0)) :
    pipePressureDerivFlux P P.length (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus) <
      pipePressureDerivFlux P P.length uq.1 uq.2 := by
  have hpuMinus_mem : puMinus ∈ Set.Icc B.puLb B.puUb := hSubPu ⟨le_rfl, hpu⟩
  have hfm_mem : fluxMinus ∈ Set.Icc (B.fluxLb P) (B.fluxUb P) := hSubFlux ⟨le_rfl, hflux⟩
  have hOut_fm : HasSubsonicOutlet P P.length puMinus fluxMinus :=
    hB.hasSubsonicOutlet hpuMinus_mem hfm_mem
  rcases eq_or_lt_of_le huq.2.2 with hq0 | hq_neg
  · rw [hq0, pipePressureDerivFlux_zero]
    exact pipePressureDerivFlux_neg hP hP.length_pos (neg_ne_zero.mpr hfm.ne)
      (hasSubsonicOutlet_reverse hP hOut_fm)
  · have hSubSeg : Set.Icc fluxMinus uq.2 ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P) :=
      (Set.Icc_subset_Icc_right huq.1.2.2).trans hSubFlux
    have hMonoRev : MonotoneOn
        (fun q ↦ pipePressureDerivFlux P P.length (pipePressure P P.length puMinus q) (-q))
        (Set.Icc fluxMinus uq.2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro q hq
        have hq_lt : q < 0 := lt_of_le_of_lt hq.2 hq_neg
        exact (hasDerivAt_reversedFluxDeriv P hP hq_lt.ne
          (hB.hasSubsonicOutlet hpuMinus_mem (hSubSeg hq))).continuousAt.continuousWithinAt
      · intro q hq; rw [interior_Icc] at hq
        have hq_lt : q < 0 := lt_of_lt_of_le hq.2 hq_neg.le
        exact (hasDerivAt_reversedFluxDeriv P hP hq_lt.ne
          (hB.hasSubsonicOutlet hpuMinus_mem
            (hSubSeg ⟨hq.1.le, hq.2.le⟩))).differentiableAt.differentiableWithinAt
      · intro q hq; rw [interior_Icc] at hq
        have hq_lt : q < 0 := lt_of_lt_of_le hq.2 hq_neg.le
        have hOut_q := hB.hasSubsonicOutlet hpuMinus_mem (hSubSeg ⟨hq.1.le, hq.2.le⟩)
        rw [(hasDerivAt_reversedFluxDeriv P hP hq_lt.ne hOut_q).deriv]
        exact (reversedFluxDerivDeriv_pos_of_flux_neg hP hP.length_pos hq_lt hOut_q).le
    have hStep1 : pipePressureDerivFlux P P.length
          (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus) ≤
        pipePressureDerivFlux P P.length (pipePressure P P.length puMinus uq.2) (-uq.2) :=
      hMonoRev ⟨le_rfl, huq.1.2.1⟩ ⟨huq.1.2.1, le_rfl⟩ huq.1.2.1
    have hStep2 : pipePressureDerivFlux P P.length (pipePressure P P.length puMinus uq.2) (-uq.2) <
        pipePressureDerivFlux P P.length puMinus uq.2 :=
      pipePressureDerivFlux_reverse_lt hP hP.length_pos hq_neg
        (hB.hasSubsonicOutlet hpuMinus_mem (hSubFlux huq.1.2))
    have hStep3 : pipePressureDerivFlux P P.length puMinus uq.2 ≤
        pipePressureDerivFlux P P.length uq.1 uq.2 :=
      monotoneOn_pipePressureDerivFlux_pu hP hB (hSubFlux huq.1.2)
        hpuMinus_mem (hSubPu huq.1.1) huq.1.1.1
    exact (lt_of_le_of_lt hStep1 hStep2).trans_le hStep3

/-- Second part of the mass-flux sensitivity bound: when $\chi^- < 0$ on a nonempty sub-box
$X = [p_u^-, p_u^+] \times [\chi^-, \chi^+]$, $\frac{\partial p_v}{\partial \chi}$ attains its
minimum on the compact nonempty set $X \cap (\mathbb{R} \times \mathbb{R}_{\le 0})$, and that
minimum strictly exceeds $\frac{\partial p_v}{\partial \chi}(p_v(p_u^-, \chi^-), -\chi^-)$. -/
theorem exists_isMinOn_pipePressureDerivFlux_nonpos (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    (hfm : fluxMinus < 0) :
    let S := (Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) ∩ (Set.univ ×ˢ Set.Iic 0)
    S.Nonempty ∧ IsCompact S ∧
      (∃ uqMin ∈ S,
        IsMinOn (fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) S uqMin ∧
        pipePressureDerivFlux P P.length (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus) <
          pipePressureDerivFlux P P.length uqMin.1 uqMin.2) ∧
      pipePressureDerivFlux P P.length (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus) <
        sInf ((fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) '' S) := by
  intro S
  have hNe : S.Nonempty :=
    ⟨(puMinus, fluxMinus), ⟨⟨le_rfl, hpu⟩, ⟨le_rfl, hflux⟩⟩, ⟨trivial, hfm.le⟩⟩
  have hComp : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_univ.prod isClosed_Iic)
  have hContS : ContinuousOn (fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) S :=
    fun uq huq ↦ (continuousAt_pipePressureDerivFlux_joint hP
      (hB.hasSubsonicOutlet (hSubPu huq.1.1) (hSubFlux huq.1.2))).continuousWithinAt
  obtain ⟨uqMin, huqMin, hMin⟩ := hComp.exists_isMinOn hNe hContS
  have hStrict :=
    pipePressureDerivFlux_gt_reverse_of_fluxMinus_neg hP hB hpu hflux hSubPu hSubFlux hfm huqMin
  have hsInfEq : sInf ((fun uq : ℝ × ℝ ↦ pipePressureDerivFlux P P.length uq.1 uq.2) '' S) =
      pipePressureDerivFlux P P.length uqMin.1 uqMin.2 := by
    refine le_antisymm ?_ ?_
    · exact csInf_le ⟨_, by rintro _ ⟨z, hz, rfl⟩; exact hMin hz⟩ ⟨uqMin, huqMin, rfl⟩
    · exact le_csInf ⟨_, uqMin, huqMin, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hMin hz)
  exact ⟨hNe, hComp, ⟨uqMin, huqMin, hMin, hStrict⟩, hsInfEq ▸ hStrict⟩

end PipeDerivBounds

/-! ### Explicit pipe weighted-$\ell_1$ seminorms, box-infeasibility filter, and Big-$M$ -/

/-- Explicit nonnegative upper bound on $|\partial_{p_u} p_v|$ over $[p_u^-, p_u^+] \times
[\chi^-, \chi^+]$. -/
noncomputable def pipeWeightPu (P : PipeParams) (puMinus puPlus fluxPlus : ℝ) : ℝ :=
  max 0 (pipePressureDerivPu P P.length (if 0 ≤ fluxPlus then puMinus else puPlus) fluxPlus)

theorem pipeWeightPu_def (P : PipeParams) (puMinus puPlus fluxPlus : ℝ) :
    pipeWeightPu P puMinus puPlus fluxPlus =
      max 0 (pipePressureDerivPu P P.length (if 0 ≤ fluxPlus then puMinus else puPlus) fluxPlus) :=
  rfl

theorem pipeWeightPu_nonneg (P : PipeParams) (puMinus puPlus fluxPlus : ℝ) :
    0 ≤ pipeWeightPu P puMinus puPlus fluxPlus :=
  le_max_left 0 _

/-- Explicit nonnegative upper bound on $|\partial_\chi p_v|$ over $[p_u^-, p_u^+] \times
[\chi^-, \chi^+]$, combining the exact $\chi \ge 0$ maximum and the strict $\chi < 0$ flow-reversal
bound. -/
noncomputable def pipeFluxDerivBound (P : PipeParams) (puMinus fluxMinus fluxPlus : ℝ) : ℝ :=
  max 0 (max
    (if 0 ≤ fluxPlus then -pipePressureDerivFlux P P.length puMinus fluxPlus else 0)
    (if fluxMinus < 0 then
      -pipePressureDerivFlux P P.length (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus)
    else 0))

theorem pipeFluxDerivBound_def (P : PipeParams) (puMinus fluxMinus fluxPlus : ℝ) :
    pipeFluxDerivBound P puMinus fluxMinus fluxPlus =
      max 0 (max
        (if 0 ≤ fluxPlus then -pipePressureDerivFlux P P.length puMinus fluxPlus else 0)
        (if fluxMinus < 0 then
          -pipePressureDerivFlux P P.length (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus)
        else 0)) := rfl

theorem pipeFluxDerivBound_nonneg (P : PipeParams) (puMinus fluxMinus fluxPlus : ℝ) :
    0 ≤ pipeFluxDerivBound P puMinus fluxMinus fluxPlus :=
  le_max_left 0 _

/-- Explicit nonnegative upper bound on $|\partial_q p_v(p_u, q / A)|$ over $[p_u^-, p_u^+] \times
[q^-, q^+]$, incorporating the cross-sectional area chain-rule factor $1 / A$. -/
noncomputable def pipeWeightFlow (P : PipeParams) (puMinus qMinus qPlus : ℝ) : ℝ :=
  pipeFluxDerivBound P puMinus (qMinus / P.crossArea) (qPlus / P.crossArea) / |P.crossArea|

theorem pipeWeightFlow_def (P : PipeParams) (puMinus qMinus qPlus : ℝ) :
    pipeWeightFlow P puMinus qMinus qPlus =
      pipeFluxDerivBound P puMinus (qMinus / P.crossArea) (qPlus / P.crossArea) / |P.crossArea| :=
  rfl

theorem pipeWeightFlow_nonneg (P : PipeParams) (puMinus qMinus qPlus : ℝ) :
    0 ≤ pipeWeightFlow P puMinus qMinus qPlus :=
  div_nonneg (pipeFluxDerivBound_nonneg P puMinus _ _) (abs_nonneg _)

/-- Two-dimensional weight vector $(w_{p_u}, w_q)$ on `Fin 2 → ℝ` for $(p_u, q)$. -/
noncomputable def pipeBoxWeights (P : PipeParams) (puMinus puPlus qMinus qPlus : ℝ) : Fin 2 → ℝ :=
  ![pipeWeightPu P puMinus puPlus (qPlus / P.crossArea), pipeWeightFlow P puMinus qMinus qPlus]

theorem pipeBoxWeights_nonneg (P : PipeParams) (puMinus puPlus qMinus qPlus : ℝ) (i : Fin 2) :
    0 ≤ pipeBoxWeights P puMinus puPlus qMinus qPlus i := by
  fin_cases i
  · exact pipeWeightPu_nonneg P puMinus puPlus _
  · exact pipeWeightFlow_nonneg P puMinus qMinus qPlus

/-- Computable weighted $\ell_1$ seminorm on `Fin 2 → ℝ` for $(p_u, q) \in [p_u^-, p_u^+] \times
[q^-, q^+]$. -/
noncomputable def pipeBoxSeminorm (P : PipeParams) (puMinus puPlus qMinus qPlus : ℝ) :
    Seminorm ℝ (Fin 2 → ℝ) :=
  weightedL1Seminorm (pipeBoxWeights P puMinus puPlus qMinus qPlus)
    (pipeBoxWeights_nonneg P puMinus puPlus qMinus qPlus)

@[simp, grind =]
theorem pipeBoxSeminorm_apply (P : PipeParams) (puMinus puPlus qMinus qPlus : ℝ)
    (v : Fin 2 → ℝ) :
    pipeBoxSeminorm P puMinus puPlus qMinus qPlus v =
      |v 0| * pipeWeightPu P puMinus puPlus (qPlus / P.crossArea) +
        |v 1| * pipeWeightFlow P puMinus qMinus qPlus := by
  simp [pipeBoxSeminorm, Fin.sum_univ_two, pipeBoxWeights]

theorem isMonotoneSeminorm_pipeBoxSeminorm (P : PipeParams) (puMinus puPlus qMinus qPlus : ℝ) :
    IsMonotoneSeminorm (pipeBoxSeminorm P puMinus puPlus qMinus qPlus) :=
  isMonotoneSeminorm_weightedL1Seminorm _ _

section PipeLipschitzAndFilter

variable {P : PipeParams} {B : PipeVarBounds}
  {puMinus puPlus qMinus qPlus fluxMinus fluxPlus : ℝ}

/-- On any nonempty sub-box of a subsonic pipe domain, `pipeWeightPu` is strictly positive and
equals the exact maximum of $\partial_{p_u} p_v$. -/
theorem pipeWeightPu_eq_and_pos (hP : IsPhysicalPipe P) (hB : SatisfiesGasPipeBounds P B)
    (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P)) :
    pipeWeightPu P puMinus puPlus fluxPlus =
      pipePressureDerivPu P P.length (if 0 ≤ fluxPlus then puMinus else puPlus) fluxPlus ∧
    0 < pipeWeightPu P puMinus puPlus fluxPlus := by
  obtain ⟨hMem, _⟩ := isMaxOn_abs_pipePressureDerivPu hP hB hpu hflux hSubPu hSubFlux
  have hPos := pipePressureDerivPu_pos_on_box hP hB hSubPu hSubFlux hMem
  have hEq : pipeWeightPu P puMinus puPlus fluxPlus =
      pipePressureDerivPu P P.length (if 0 ≤ fluxPlus then puMinus else puPlus) fluxPlus :=
    max_eq_right hPos.le
  exact ⟨hEq, hEq ▸ hPos⟩

/-- Pointwise bound $|\partial_\chi p_v(p_u, \chi)| \le \mathrm{pipeFluxDerivBound}$ across any
sub-box $[p_u^-, p_u^+] \times [\chi^-, \chi^+]$, whether unidirectional or straddling
$\chi = 0$. -/
theorem abs_pipePressureDerivFlux_le_pipeFluxDerivBound (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    {uq : ℝ × ℝ} (huq : uq ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) :
    |pipePressureDerivFlux P P.length uq.1 uq.2| ≤
      pipeFluxDerivBound P puMinus fluxMinus fluxPlus := by
  by_cases hq_nonneg : 0 ≤ uq.2
  · have hfp : 0 ≤ fluxPlus := hq_nonneg.trans huq.2.2
    obtain ⟨hMem, _, hMaxAbs, _⟩ :=
      isMinOn_pipePressureDerivFlux_nonneg hP hB hpu hflux hSubPu hSubFlux hfp
    have hLe : |pipePressureDerivFlux P P.length uq.1 uq.2| ≤
        -pipePressureDerivFlux P P.length puMinus fluxPlus := by
      have h1 : |pipePressureDerivFlux P P.length uq.1 uq.2| ≤
          |pipePressureDerivFlux P P.length puMinus fluxPlus| :=
        hMaxAbs ⟨huq, ⟨trivial, hq_nonneg⟩⟩
      rwa [abs_of_nonpos (pipePressureDerivFlux_nonpos_on_box hP hB hSubPu hSubFlux hMem.1)] at h1
    refine hLe.trans ?_
    rw [pipeFluxDerivBound_def, ite_eq_left hfp]
    exact (le_max_left _ _).trans (le_max_right 0 _)
  · have hq_neg : uq.2 < 0 := lt_of_not_ge hq_nonneg
    have hfm : fluxMinus < 0 := lt_of_le_of_lt huq.2.1 hq_neg
    have hGt := pipePressureDerivFlux_gt_reverse_of_fluxMinus_neg hP hB hpu hflux hSubPu hSubFlux
      hfm ⟨huq, ⟨trivial, hq_neg.le⟩⟩
    have hNonpos := pipePressureDerivFlux_nonpos_on_box hP hB hSubPu hSubFlux huq
    have hLe : |pipePressureDerivFlux P P.length uq.1 uq.2| ≤
        -pipePressureDerivFlux P P.length
          (pipeOutletPressure P puMinus fluxMinus) (-fluxMinus) := by
      rw [abs_of_nonpos hNonpos]; linarith
    refine hLe.trans ?_
    rw [pipeFluxDerivBound_def, ite_eq_left hfm]
    exact (le_max_right _ _).trans (le_max_right 0 _)

/-- Whenever $q^- < q^+$, both weights in `pipeBoxWeights` are strictly positive and
`pipeBoxSeminorm` is a definite norm (`IsDefiniteSeminorm`). -/
theorem isDefiniteSeminorm_pipeBoxSeminorm_of_lt (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hq : qMinus < qPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubQ : Set.Icc qMinus qPlus ⊆ Set.Icc B.qLb B.qUb) :
    IsDefiniteSeminorm (pipeBoxSeminorm P puMinus puPlus qMinus qPlus) := by
  have hSubFlux : Set.Icc (qMinus / P.crossArea) (qPlus / P.crossArea) ⊆
      Set.Icc (B.fluxLb P) (B.fluxUb P) :=
    Set.Icc_subset_Icc
      (div_le_div_of_nonneg_right (hSubQ ⟨le_rfl, hq.le⟩).1 hP.crossArea_pos.le)
      (div_le_div_of_nonneg_right (hSubQ ⟨hq.le, le_rfl⟩).2 hP.crossArea_pos.le)
  have hflux_lt : qMinus / P.crossArea < qPlus / P.crossArea :=
    div_lt_div_of_pos_right hq hP.crossArea_pos
  refine isDefiniteSeminorm_weightedL1Seminorm _ _ fun i ↦ ?_
  fin_cases i
  · exact (pipeWeightPu_eq_and_pos hP hB hpu hflux_lt.le hSubPu hSubFlux).2
  · change 0 < pipeWeightFlow P puMinus qMinus qPlus
    rw [pipeWeightFlow_def]
    refine div_pos ?_ (abs_pos.mpr hP.crossArea_pos.ne')
    rcases lt_or_ge 0 (qPlus / P.crossArea) with hfp_pos | hfp_nonpos
    · have hOut := hB.hasSubsonicOutlet (hSubPu ⟨le_rfl, hpu⟩)
        (hSubFlux ⟨hflux_lt.le, le_rfl⟩)
      have hNeg := pipePressureDerivFlux_neg hP hP.length_pos hfp_pos.ne' hOut
      rw [pipeFluxDerivBound_def, ite_eq_left hfp_pos.le]
      exact (neg_pos.mpr hNeg).trans_le ((le_max_left _ _).trans (le_max_right 0 _))
    · have hfm_neg : qMinus / P.crossArea < 0 := lt_of_lt_of_le hflux_lt hfp_nonpos
      have hOut := hB.hasSubsonicOutlet (hSubPu ⟨le_rfl, hpu⟩)
        (hSubFlux ⟨le_rfl, hflux_lt.le⟩)
      have hNeg := pipePressureDerivFlux_neg hP hP.length_pos (neg_ne_zero.mpr hfm_neg.ne)
        (hasSubsonicOutlet_reverse hP hOut)
      rw [pipeFluxDerivBound_def, ite_eq_left hfm_neg]
      exact (neg_pos.mpr hNeg).trans_le ((le_max_right _ _).trans (le_max_right 0 _))

/-- Explicit $1$-Lipschitz theorem for $(p_u, q) \mapsto p_v(p_u, q / A)$ on any sub-box
$[p_u^-, p_u^+] \times [q^-, q^+] \subseteq [\underline{p}_u, \overline{p}_u] \times
[\underline{q}, \overline{q}]$ with respect to `pipeBoxSeminorm`. -/
theorem isLipschitzOnBox_pipeOutletPressure_flow (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hq : qMinus ≤ qPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubQ : Set.Icc qMinus qPlus ⊆ Set.Icc B.qLb B.qUb) :
    IsLipschitzOnBox (fun uq : Fin 2 → ℝ ↦ pipeOutletPressure P (uq 0) (uq 1 / P.crossArea))
      (pipeBoxSeminorm P puMinus puPlus qMinus qPlus) 1
      ![puMinus, qMinus] ![puPlus, qPlus] := by
  have hSubFlux : Set.Icc (qMinus / P.crossArea) (qPlus / P.crossArea) ⊆
      Set.Icc (B.fluxLb P) (B.fluxUb P) :=
    Set.Icc_subset_Icc
      (div_le_div_of_nonneg_right (hSubQ ⟨le_rfl, hq⟩).1 hP.crossArea_pos.le)
      (div_le_div_of_nonneg_right (hSubQ ⟨hq, le_rfl⟩).2 hP.crossArea_pos.le)
  have hflux : qMinus / P.crossArea ≤ qPlus / P.crossArea :=
    div_le_div_of_nonneg_right hq hP.crossArea_pos.le
  let df : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i uq ↦
    if i = 0 then pipePressureDerivPu P P.length (uq 0) (uq 1 / P.crossArea)
    else pipePressureDerivFlux P P.length (uq 0) (uq 1 / P.crossArea) / P.crossArea
  refine isLipschitzOnBox_weightedL1Seminorm (df := df)
    (pipeBoxWeights_nonneg P puMinus puPlus qMinus qPlus) ?_ ?_
  · intro uq huq
    have hu0 : uq 0 ∈ Set.Icc puMinus puPlus := ⟨huq.1 0, huq.2 0⟩
    have hu1 : uq 1 / P.crossArea ∈ Set.Icc (qMinus / P.crossArea) (qPlus / P.crossArea) :=
      ⟨div_le_div_of_nonneg_right (huq.1 1) hP.crossArea_pos.le,
        div_le_div_of_nonneg_right (huq.2 1) hP.crossArea_pos.le⟩
    have hOut := hB.hasSubsonicOutlet (hSubPu hu0) (hSubFlux hu1)
    have hIn0 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) uq :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    have hIn1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1 / P.crossArea)
        ((1 / P.crossArea) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) uq := by
      have hp1 : HasFDerivAt (fun v : Fin 2 → ℝ ↦ v 1)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) uq :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
      simpa only [div_eq_inv_mul, mul_one] using hp1.const_mul P.crossArea⁻¹
    have hComp := (hasFDerivAt_pipePressure hP hOut).comp uq (hIn0.prodMk hIn1)
    have hLinEq : (pipePressureDerivPu P P.length (uq 0) (uq 1 / P.crossArea) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          pipePressureDerivFlux P P.length (uq 0) (uq 1 / P.crossArea) •
            ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).prod
          ((1 / P.crossArea) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) =
        ∑ i : Fin 2, df i uq • ContinuousLinearMap.proj (R := ℝ) i := by
      ext v
      simp [Fin.sum_univ_two, df, div_eq_mul_inv, mul_assoc, mul_comm]
    exact hLinEq ▸ hComp
  · intro i uq huq
    have hu0 : uq 0 ∈ Set.Icc puMinus puPlus := ⟨huq.1 0, huq.2 0⟩
    have hu1 : uq 1 / P.crossArea ∈ Set.Icc (qMinus / P.crossArea) (qPlus / P.crossArea) :=
      ⟨div_le_div_of_nonneg_right (huq.1 1) hP.crossArea_pos.le,
        div_le_div_of_nonneg_right (huq.2 1) hP.crossArea_pos.le⟩
    have huPair : (uq 0, uq 1 / P.crossArea) ∈
        Set.Icc puMinus puPlus ×ˢ Set.Icc (qMinus / P.crossArea) (qPlus / P.crossArea) :=
      ⟨hu0, hu1⟩
    fin_cases i
    · change |pipePressureDerivPu P P.length (uq 0) (uq 1 / P.crossArea)| ≤
        pipeWeightPu P puMinus puPlus (qPlus / P.crossArea)
      obtain ⟨hMemMax, hMaxPu⟩ := isMaxOn_abs_pipePressureDerivPu hP hB hpu hflux hSubPu hSubFlux
      have hLe : |pipePressureDerivPu P P.length (uq 0) (uq 1 / P.crossArea)| ≤
          |pipePressureDerivPu P P.length
            (if 0 ≤ qPlus / P.crossArea then puMinus else puPlus) (qPlus / P.crossArea)| :=
        hMaxPu huPair
      rw [abs_of_pos (pipePressureDerivPu_pos_on_box hP hB hSubPu hSubFlux hMemMax)] at hLe
      exact hLe.trans (le_max_right 0 _)
    · change |pipePressureDerivFlux P P.length (uq 0) (uq 1 / P.crossArea) / P.crossArea| ≤
        pipeWeightFlow P puMinus qMinus qPlus
      rw [abs_div, pipeWeightFlow_def]
      exact div_le_div_of_nonneg_right
        (abs_pipePressureDerivFlux_le_pipeFluxDerivBound hP hB hpu hflux hSubPu hSubFlux huPair)
        (abs_nonneg _)

/-- Endpoint enclosure of $p_v(p_u, \chi)$ on any sub-box $[p_u^-, p_u^+] \times [\chi^-, \chi^+]$:
because $\partial_{p_u} p_v > 0$ and $\partial_\chi p_v \le 0$, $p_v$ lies between
$p_v(p_u^-, \chi^+)$ and $p_v(p_u^+, \chi^-)$. -/
theorem pipeOutletPressure_mem_Icc_of_mem_subbox (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    {p_u χ : ℝ} (huq : (p_u, χ) ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) :
    pipeOutletPressure P puMinus fluxPlus ≤ pipeOutletPressure P p_u χ ∧
      pipeOutletPressure P p_u χ ≤ pipeOutletPressure P puPlus fluxMinus := by
  have hMonoPu := fun q (hq : q ∈ Set.Icc (B.fluxLb P) (B.fluxUb P)) ↦
    (strictMonoOn_pipeOutletPressure_pu hP hB hq).monotoneOn
  have hAntiFlux := fun u (hu : u ∈ Set.Icc B.puLb B.puUb) ↦
    antitoneOn_pipeOutletPressure_flux hP hB hu
  refine ⟨?_, ?_⟩
  · calc pipeOutletPressure P puMinus fluxPlus
        ≤ pipeOutletPressure P puMinus χ :=
          hAntiFlux puMinus (hSubPu ⟨le_rfl, hpu⟩) (hSubFlux huq.2)
            (hSubFlux ⟨hflux, le_rfl⟩) huq.2.2
      _ ≤ pipeOutletPressure P p_u χ :=
          hMonoPu χ (hSubFlux huq.2) (hSubPu ⟨le_rfl, hpu⟩) (hSubPu huq.1) huq.1.1
  · calc pipeOutletPressure P p_u χ
        ≤ pipeOutletPressure P puPlus χ :=
          hMonoPu χ (hSubFlux huq.2) (hSubPu huq.1) (hSubPu ⟨hpu, le_rfl⟩) huq.1.2
      _ ≤ pipeOutletPressure P puPlus fluxMinus :=
          hAntiFlux puPlus (hSubPu ⟨hpu, le_rfl⟩) (hSubFlux ⟨le_rfl, hflux⟩)
            (hSubFlux huq.2) huq.2.1

/-- Pipe sub-box infeasibility filter: if $(\chi^- \ge 0 \land p_v(p_u^+, \chi^-) <
\underline{p}_v)$ or $(\chi^+ \le 0 \land p_v(p_u^-, \chi^+) > \overline{p}_v)$, then no
$(p_u, \chi)$ in $[p_u^-, p_u^+] \times [\chi^-, \chi^+]$ produces a feasible outlet pressure in
$[\underline{p}_v, \overline{p}_v]$. -/
theorem pipeOutletPressure_notMem_Icc_of_filter (hP : IsPhysicalPipe P)
    (hB : SatisfiesGasPipeBounds P B) (hpu : puMinus ≤ puPlus) (hflux : fluxMinus ≤ fluxPlus)
    (hSubPu : Set.Icc puMinus puPlus ⊆ Set.Icc B.puLb B.puUb)
    (hSubFlux : Set.Icc fluxMinus fluxPlus ⊆ Set.Icc (B.fluxLb P) (B.fluxUb P))
    (hFilter : (0 ≤ fluxMinus ∧ pipeOutletPressure P puPlus fluxMinus < B.pvLb) ∨
      (fluxPlus ≤ 0 ∧ B.pvUb < pipeOutletPressure P puMinus fluxPlus))
    {p_u χ : ℝ} (huq : (p_u, χ) ∈ Set.Icc puMinus puPlus ×ˢ Set.Icc fluxMinus fluxPlus) :
    pipeOutletPressure P p_u χ ∉ Set.Icc B.pvLb B.pvUb := by
  obtain ⟨hLo, hHi⟩ :=
    pipeOutletPressure_mem_Icc_of_mem_subbox hP hB hpu hflux hSubPu hSubFlux huq
  intro hMem
  rcases hFilter with ⟨_, hLtLb⟩ | ⟨_, hGtUb⟩
  · linarith [hMem.1]
  · linarith [hMem.2]

end PipeLipschitzAndFilter

end Papers.arxiv_2208_06444
