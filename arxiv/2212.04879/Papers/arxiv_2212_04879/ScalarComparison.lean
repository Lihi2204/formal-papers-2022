module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georges Bastin, Jean-Michel Coron, Amaury
   Hayat, "Diffusion and robustness of boundary feedback stabilization of hyperbolic systems",
   arXiv:2212.04879, https://arxiv.org/abs/2212.04879, DOI:
   https://doi.org/10.1007/s00498-022-00335-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04879.BoundaryMatrix
public import Papers.arxiv_2212_04879.InviscidControl
public import Papers.arxiv_2212_04879.ViscousSpectrum

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.ConditionallyCompletePartialOrder.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Scalar Comparison Systems and Destabilization by Diffusion

Lean 4 formalization under standard Lean axioms of the simplified two-state scalar transport
comparison system, its exact finite-time deadbeat stability on $[0, 1]$ and lack of robustness
against small plant transport-velocity perturbations, its viscous advection-diffusion counterpart,
the characteristic function $F_\eta(s)$, spectrum $\mathcal{S}_\eta$, and maximal spectral abscissa
$\sigma_\eta$, and an unconditional Rouché-theorem proof that adding any positive diffusion
$\eta > 0$ yields $\sigma_\eta \ge 0$ (and hence $\sigma_\eta > -\varepsilon$ for all
$\varepsilon > 0$), from Georges Bastin, Jean-Michel Coron, and Amaury Hayat, *Diffusion and
robustness of boundary feedback stabilization of hyperbolic systems* (`arXiv:2212.04879v1`,
Section 6).

## Main declarations

- **Inviscid scalar comparison system**:
  - `Papers.arxiv_2212_04879.IsScalarInviscidSolution`,
    `Papers.arxiv_2212_04879.IsCausalScalarInviscidSolution`: global and causal forward-time
    $[0, \infty) \times [0, 1]$ solution predicates coupled by `scalarBoundaryMatrix`.
  - `Papers.arxiv_2212_04879.causalScalarInviscid_yHat_eq_y`,
    `Papers.arxiv_2212_04879.causalScalarInviscid_y_zero_eq_zero`,
    `Papers.arxiv_2212_04879.causalScalarInviscid_eq_zero`,
    `Papers.arxiv_2212_04879.exists_nondegenerate_causalScalarInviscid`: synchronization on
    $[0, 1]$ for $t \ge 1$, boundary vanishing for $t \ge 1$, exact finite-time extinction on
    $[0, 1]$ for $t \ge 2$, and smooth nonzero sharpness witness on $[1, 2)$.
  - `Papers.arxiv_2212_04879.det_exp_smul_one_sub_scalarBoundaryMatrix`,
    `Papers.arxiv_2212_04879.scalarInviscidSpectrum`,
    `Papers.arxiv_2212_04879.scalarInviscidSpectrum_eq_empty`,
    `Papers.arxiv_2212_04879.perturbedScalarInviscidSpectrum`,
    `Papers.arxiv_2212_04879.perturbedScalarInviscidSpectrum_zero`,
    `Papers.arxiv_2212_04879.exists_unstable_pole_perturbedScalarInviscid`: frequency-domain
    characteristic equation $e^{2s} = 0$ and open right half-plane instability under arbitrarily
    small plant velocity perturbations $1 + \varepsilon$.
- **Viscous scalar comparison system and characteristic spectrum**:
  - `Papers.arxiv_2212_04879.IsScalarViscousSolution`,
    `Papers.arxiv_2212_04879.isScalarViscousSolution_const_iff`,
    `Papers.arxiv_2212_04879.IsScalarViscousFreqSolution`: time-domain and frequency-domain
    coupled viscous plant / inviscid observer comparison systems.
  - `Papers.arxiv_2212_04879.scalarViscousCharFn`,
    `Papers.arxiv_2212_04879.scalarViscousCharFn_eq_div`,
    `Papers.arxiv_2212_04879.scalarViscousSpectrum`,
    `Papers.arxiv_2212_04879.scalarViscousMaxAbscissa`,
    `Papers.arxiv_2212_04879.mem_scalarViscousSpectrum_iff_exists_freqSolution`: characteristic
    function $F_\eta(s)$, closed-form quotient identity in terms of $\lambda_1(s)$ and
    $\lambda_2(s)$, spectrum $\mathcal{S}_\eta$, maximal spectral abscissa $\sigma_\eta$, and
    exact spatial BVP eigenvalue equivalence.
  - `Papers.arxiv_2212_04879.nonempty_scalarViscousSpectrum`,
    `Papers.arxiv_2212_04879.bddAbove_re_scalarViscousSpectrum`,
    `Papers.arxiv_2212_04879.le_scalarViscousMaxAbscissa_of_mem`,
    `Papers.arxiv_2212_04879.lt_scalarViscousMaxAbscissa_iff`: nonemptiness and boundedness above
    of $\mathrm{Re}(\mathcal{S}_\eta)$ ensuring well-posedness of $\sigma_\eta$.
- **Unconditional destabilization by diffusion via Rouché's theorem**:
  - `Papers.arxiv_2212_04879.exists_mem_scalarViscousSpectrum_re_gt`,
    `Papers.arxiv_2212_04879.nonneg_scalarViscousMaxAbscissa`,
    `Papers.arxiv_2212_04879.exists_eta_neg_lt_scalarViscousMaxAbscissa`: existence of
    eigenvalues arbitrarily close to the imaginary axis near $i (2k + 1) \pi$, nonnegativity
    $\sigma_\eta \ge 0$ for every $\eta > 0$, and unconditional proof of the paper's destabilization
    claim $\sigma_\eta > -\varepsilon$.

## Source correspondence

- `arxiv-2022-12-09.tex` (`arXiv:2212.04879v1`), Section 6
  (`\label{sectionscalar}`, lines 705–758):
  - Lines 709–721 (`\eqref{scalarsys}`, `\eqref{scalarsys1}`, `\eqref{scalarsys2}`): inviscid
    scalar comparison system, characteristic equation $e^{2s} = 0$, finite-time extinction at
    $t \ge 1$ and $t \ge 2$, and non-robustness with respect to transport-delay inaccuracy.
  - Lines 722–745 (`\eqref{clscalarsys}`, `\eqref{clscalarsys1}`, `\eqref{clscalarsys2}`,
    `\eqref{bcclscalarsys1}`, `\eqref{bcclscalarsys2}`, `\eqref{bcclscalarsys3}`, lines 734–744):
    viscous scalar comparison system, characteristic function $F_\eta(s)$, spectrum
    $\mathcal{S}_\eta$, and maximal spectral abscissa $\sigma_\eta$.
  - Lines 747–750: destabilization claim $\sigma_\eta > -\varepsilon$ for small
    positive diffusion $\eta \in (0, \eta_1)$, proved unconditionally here (in fact for all
    $\eta > 0$ via $\sigma_\eta \ge 0$).

## Formalization notes

- On line 720 of `arXiv:2212.04879v1`, the prose states $\bar{\rho}(\mathbf{K}) = \sqrt{2}$ for
  the $2 \times 2$ coupling matrix
  $\mathbf{K} = \bigl(\begin{smallmatrix} 1 & -1 \\ 1 & -1 \end{smallmatrix}\bigr)$ in
  `\eqref{scalarsys}`. As proved in `phaseSpectralRadius_scalarBoundaryMatrix` and
  `phaseSpectralRadius_scalarBoundaryMatrix_ne_sqrt_two` (`BoundaryMatrix.lean`), the exact
  Silkowski phase spectral radius is $\bar{\rho}(\mathbf{K}) = 2 \neq \sqrt{2}$ (attained at the
  phase pair $(0, \pi)$). Since $2 > 1$ (`one_lt_phaseSpectralRadius_scalarBoundaryMatrix`), the
  qualitative conclusion that exponential stability is non-robust against small delay perturbations
  remains valid and is proved directly in `exists_unstable_pole_perturbedScalarInviscid`.
-/

public section

namespace Papers.arxiv_2212_04879

open scoped Matrix

/-! ### Inviscid scalar comparison system and finite-time extinction -/

/-- Global time-domain solution predicate for the two-state inviscid scalar comparison system
$\partial_t y + \partial_x y = 0$, $\partial_t \hat{y} + \partial_x \hat{y} = 0$ coupled at the
boundaries by $(y(t, 0), \hat{y}(t, 0))^\top = \mathbf{K} (y(t, 1), \hat{y}(t, 1))^\top$. -/
def IsScalarInviscidSolution (y yHat : ℝ → ℝ → ℝ) : Prop :=
  SatisfiesTransportPDE 1 y ∧
    SatisfiesTransportPDE 1 yHat ∧
    ∀ t : ℝ, ![y t 0, yHat t 0] = scalarBoundaryMatrix *ᵥ ![y t 1, yHat t 1]

/-- Unfolding equation for `IsScalarInviscidSolution`. -/
theorem isScalarInviscidSolution_def (y yHat : ℝ → ℝ → ℝ) :
    IsScalarInviscidSolution y yHat =
      (SatisfiesTransportPDE 1 y ∧
        SatisfiesTransportPDE 1 yHat ∧
        ∀ t : ℝ, ![y t 0, yHat t 0] = scalarBoundaryMatrix *ᵥ ![y t 1, yHat t 1]) := by rfl

private lemma vec2_eq_iff {α : Type*} {a b c d : α} :
    (![a, b] : Fin 2 → α) = ![c, d] ↔ a = c ∧ b = d := by
  refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  ext i
  fin_cases i <;> simp [h1, h2]

/-- Componentwise characterization of `IsScalarInviscidSolution` showing the boundary conditions
$y(t, 0) = y(t, 1) - \hat{y}(t, 1)$ and $\hat{y}(t, 0) = y(t, 0)$. -/
theorem isScalarInviscidSolution_iff {y yHat : ℝ → ℝ → ℝ} :
    IsScalarInviscidSolution y yHat ↔
      SatisfiesTransportPDE 1 y ∧
        SatisfiesTransportPDE 1 yHat ∧
        (∀ t : ℝ, y t 0 = y t 1 - yHat t 1) ∧
        ∀ t : ℝ, yHat t 0 = y t 0 := by
  rw [isScalarInviscidSolution_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [scalarBoundaryMatrix_mulVec, vec2_eq_iff]
  refine ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ (h t).2.trans (h t).1.symm⟩,
    fun ⟨h1, h2⟩ t ↦ ⟨h1 t, (h2 t).trans (h1 t)⟩⟩

/-- Causal forward-time $[0, \infty) \times [0, 1]$ solution predicate for the inviscid scalar
comparison system starting from arbitrary differentiable profiles at $t = 0$. -/
def IsCausalScalarInviscidSolution (y yHat : ℝ → ℝ → ℝ) : Prop :=
  (∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
    DifferentiableAt ℝ (Function.uncurry y) (t, x) ∧
    partialT y t x + 1 * partialX y t x = 0) ∧
  (∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
    DifferentiableAt ℝ (Function.uncurry yHat) (t, x) ∧
    partialT yHat t x + 1 * partialX yHat t x = 0) ∧
  ∀ t : ℝ, 0 ≤ t → ![y t 0, yHat t 0] = scalarBoundaryMatrix *ᵥ ![y t 1, yHat t 1]

/-- Unfolding equation for `IsCausalScalarInviscidSolution`. -/
theorem isCausalScalarInviscidSolution_def (y yHat : ℝ → ℝ → ℝ) :
    IsCausalScalarInviscidSolution y yHat =
      ((∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
          DifferentiableAt ℝ (Function.uncurry y) (t, x) ∧
          partialT y t x + 1 * partialX y t x = 0) ∧
        (∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
          DifferentiableAt ℝ (Function.uncurry yHat) (t, x) ∧
          partialT yHat t x + 1 * partialX yHat t x = 0) ∧
        ∀ t : ℝ, 0 ≤ t → ![y t 0, yHat t 0] = scalarBoundaryMatrix *ᵥ ![y t 1, yHat t 1]) := by
  rfl

/-- Componentwise characterization of `IsCausalScalarInviscidSolution` on
$[0, \infty) \times [0, 1]$. -/
theorem isCausalScalarInviscidSolution_iff {y yHat : ℝ → ℝ → ℝ} :
    IsCausalScalarInviscidSolution y yHat ↔
      (∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
        DifferentiableAt ℝ (Function.uncurry y) (t, x) ∧
        partialT y t x + partialX y t x = 0) ∧
      (∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
        DifferentiableAt ℝ (Function.uncurry yHat) (t, x) ∧
        partialT yHat t x + partialX yHat t x = 0) ∧
      (∀ t : ℝ, 0 ≤ t → y t 0 = y t 1 - yHat t 1) ∧
      ∀ t : ℝ, 0 ≤ t → yHat t 0 = y t 0 := by
  rw [isCausalScalarInviscidSolution_def]
  simp only [one_mul, scalarBoundaryMatrix_mulVec, vec2_eq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1, fun t ht ↦ (h t ht).2.trans (h t ht).1.symm⟩,
    fun ⟨h1, h2⟩ t ht ↦ ⟨h1 t ht, (h2 t ht).trans (h1 t ht)⟩⟩

/-- Every global `IsScalarInviscidSolution` restricts to a causal $[0, \infty) \times [0, 1]$
solution `IsCausalScalarInviscidSolution`. -/
theorem IsScalarInviscidSolution.isCausalScalarInviscidSolution {y yHat : ℝ → ℝ → ℝ}
    (h : IsScalarInviscidSolution y yHat) :
    IsCausalScalarInviscidSolution y yHat := by
  rcases h with ⟨hy, hyHat, hbc⟩
  rw [satisfiesTransportPDE_def] at hy hyHat
  exact ⟨fun t x _ _ ↦ ⟨hy.1 (t, x), hy.2 t x⟩,
    fun t x _ _ ↦ ⟨hyHat.1 (t, x), hyHat.2 t x⟩,
    fun t _ ↦ hbc t⟩

/-- Method of characteristics on $[0, \infty) \times [0, 1]$ at unit velocity: for $x \in [0, 1]$
and $x \le t$, a causal unit-velocity transport solution satisfies $y(t, x) = y(t - x, 0)$. -/
private lemma causal_unit_eval_eq_boundary_shift {y : ℝ → ℝ → ℝ}
    (hy : ∀ t x : ℝ, 0 ≤ t → x ∈ Set.Icc 0 1 →
      DifferentiableAt ℝ (Function.uncurry y) (t, x) ∧
      partialT y t x + 1 * partialX y t x = 0)
    {t x : ℝ} (hx : x ∈ Set.Icc 0 1) (ht : x ≤ t) :
    y t x = y (t - x) 0 := by
  let g : ℝ → ℝ := fun r ↦ y (t - x + r) r
  have hg : ∀ r ∈ Set.Icc 0 x, HasDerivAt g 0 r := fun r hr ↦ by
    have ht' : 0 ≤ t - x + r := by linarith [hr.1]
    have hr_mem : r ∈ Set.Icc 0 1 := ⟨hr.1, hr.2.trans hx.2⟩
    obtain ⟨hdiff, hpde⟩ := hy (t - x + r) r ht' hr_mem
    set p : ℝ × ℝ := (t - x + r, r)
    set L : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (Function.uncurry y) p
    have hF : HasFDerivAt (Function.uncurry y) L p := hdiff.hasFDerivAt
    have hT : HasDerivAt (fun τ ↦ y τ r) (L (1, 0)) (t - x + r) := by
      have hpT : HasDerivAt (fun τ : ℝ ↦ (τ, r)) (1, 0) (t - x + r) :=
        (hasDerivAt_id (t - x + r)).prodMk (hasDerivAt_const (t - x + r) r)
      exact hF.comp_hasDerivAt (t - x + r) hpT
    have hX : HasDerivAt (fun ξ ↦ y (t - x + r) ξ) (L (0, 1)) r := by
      have hpX : HasDerivAt (fun ξ : ℝ ↦ (t - x + r, ξ)) (0, 1) r :=
        (hasDerivAt_const r (t - x + r)).prodMk (hasDerivAt_id r)
      exact hF.comp_hasDerivAt r hpX
    have hcomp : HasDerivAt g (L (1, 1)) r := by
      have hpg : HasDerivAt (fun ξ : ℝ ↦ (t - x + ξ, ξ)) (1, 1) r :=
        ((hasDerivAt_id r).const_add (t - x)).prodMk (hasDerivAt_id r)
      exact hF.comp_hasDerivAt (f := fun ξ : ℝ ↦ (t - x + ξ, ξ)) r hpg
    have hL : L (1, 1) = 0 := by
      have hdecomp : ((1 : ℝ), (1 : ℝ)) = (1, 0) + (0, 1) := by ext <;> simp
      rw [hdecomp, map_add, ← hT.deriv, ← hX.deriv]
      rw [partialT_def, partialX_def, one_mul] at hpde
      exact hpde
    rwa [hL] at hcomp
  have hnorm : ‖g x - g 0‖ ≤ 0 * ‖x - 0‖ :=
    (convex_Icc 0 x).norm_image_sub_le_of_norm_deriv_le
      (fun r hr ↦ (hg r hr).differentiableAt)
      (fun r hr ↦ by rw [(hg r hr).deriv, norm_zero])
      ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
  have hzero : g x - g 0 = 0 := norm_le_zero_iff.mp (by simpa using hnorm)
  simpa [g] using sub_eq_zero.mp hzero

/-- Finite-time synchronization of the inviscid scalar comparison system: for every $t \ge 1$ and
$x \in [0, 1]$, $\hat{y}(t, x) = y(t, x)$. -/
theorem causalScalarInviscid_yHat_eq_y {y yHat : ℝ → ℝ → ℝ}
    (h : IsCausalScalarInviscidSolution y yHat) {t x : ℝ} (ht : 1 ≤ t) (hx : x ∈ Set.Icc 0 1) :
    yHat t x = y t x := by
  have hxt : x ≤ t := hx.2.trans ht
  have ht0 : 0 ≤ t - x := sub_nonneg.mpr hxt
  have hbc := (isCausalScalarInviscidSolution_iff.mp h).2.2.2 (t - x) ht0
  rw [causal_unit_eval_eq_boundary_shift h.2.1 hx hxt,
    causal_unit_eval_eq_boundary_shift h.1 hx hxt, hbc]

/-- Boundary vanishing for $t \ge 1$ in the inviscid scalar comparison system: both $y(t, 0) = 0$
and $\hat{y}(t, 0) = 0$. -/
theorem causalScalarInviscid_y_zero_eq_zero {y yHat : ℝ → ℝ → ℝ}
    (h : IsCausalScalarInviscidSolution y yHat) {t : ℝ} (ht : 1 ≤ t) :
    y t 0 = 0 ∧ yHat t 0 = 0 := by
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsync : yHat t 1 = y t 1 :=
    causalScalarInviscid_yHat_eq_y h ht ⟨zero_le_one, le_rfl⟩
  obtain ⟨_, _, hbc1, hbc2⟩ := isCausalScalarInviscidSolution_iff.mp h
  have hy0 : y t 0 = 0 := by rw [hbc1 t ht0, hsync, sub_self]
  exact ⟨hy0, (hbc2 t ht0).trans hy0⟩

/-- Exact finite-time stability of the inviscid scalar comparison system: for every $t \ge 2$ and
$x \in [0, 1]$, both $y(t, x) = 0$ and $\hat{y}(t, x) = 0$. -/
theorem causalScalarInviscid_eq_zero {y yHat : ℝ → ℝ → ℝ}
    (h : IsCausalScalarInviscidSolution y yHat) {t x : ℝ} (ht : 2 ≤ t) (hx : x ∈ Set.Icc 0 1) :
    y t x = 0 ∧ yHat t x = 0 := by
  have hxt : x ≤ t := by linarith [hx.2]
  have ht1 : 1 ≤ t - x := by linarith [hx.2]
  obtain ⟨hy0, hyHat0⟩ := causalScalarInviscid_y_zero_eq_zero h ht1
  refine ⟨?_, ?_⟩
  · rw [causal_unit_eval_eq_boundary_shift h.1 hx hxt, hy0]
  · rw [causal_unit_eval_eq_boundary_shift h.2.1 hx hxt, hyHat0]

/-- Every global `IsScalarInviscidSolution` on $\mathbb{R} \times \mathbb{R}$ vanishes identically
because characteristics propagate the $t \ge 2$ extinction across all times. -/
theorem IsScalarInviscidSolution.eq_zero {y yHat : ℝ → ℝ → ℝ}
    (h : IsScalarInviscidSolution y yHat) :
    y = 0 ∧ yHat = 0 := by
  obtain ⟨hy, hyHat, hbc1, hbc2⟩ := isScalarInviscidSolution_iff.mp h
  have hsync1 : ∀ t : ℝ, yHat t 1 = y t 1 := fun t ↦ by
    rw [hyHat.eval_one_eq_boundary_shift one_pos t, hy.eval_one_eq_boundary_shift one_pos t,
      hbc2 (t - 1 / 1)]
  have hy0 : ∀ t : ℝ, y t 0 = 0 := fun t ↦ by rw [hbc1 t, hsync1 t, sub_self]
  refine ⟨funext fun t ↦ funext fun x ↦ ?_, funext fun t ↦ funext fun x ↦ ?_⟩
  · rw [hy.eval_eq_boundary_shift one_pos t x, hy0]
    rfl
  · rw [hyHat.eval_eq_boundary_shift one_pos t x, hbc2, hy0]
    rfl

/-- Smooth cubic cutoff $u \mapsto (\min(u, 0))^3$, differentiable everywhere on $\mathbb{R}$. -/
private def scalarCubicCutoff (u : ℝ) : ℝ := min u 0 ^ 3

private lemma differentiable_scalarCubicCutoff : Differentiable ℝ scalarCubicCutoff := fun u ↦ by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have heq : scalarCubicCutoff =ᶠ[nhds u] fun s ↦ s ^ 3 := by
      filter_upwards [gt_mem_nhds hu] with s hs
      simp [scalarCubicCutoff, min_eq_left hs.le]
    exact (differentiableAt_id.pow 3).congr_of_eventuallyEq heq
  · refine HasDerivAt.differentiableAt (f' := (0 : ℝ)) ?_
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.sqrt_pos.mpr hε)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    have hmin : |min h 0| ≤ |h| := by
      rcases le_or_gt h 0 with hle | hgt
      · simp [min_eq_left hle]
      · simp [min_eq_right hgt.le]
    have hsq : |h| ^ 2 ≤ ε := by
      have hlt := sq_lt_sq.mpr (by rwa [abs_of_pos (Real.sqrt_pos.mpr hε)] : |h| < |Real.sqrt ε|)
      rw [Real.sq_sqrt hε.le] at hlt
      rw [sq_abs]
      exact hlt.le
    have hpow : |min h 0| ^ 3 ≤ ε * |h| :=
      calc
        |min h 0| ^ 3 ≤ |h| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hmin 3
        _ = |h| ^ 2 * |h| := by ring
        _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hsq (abs_nonneg h)
    simpa [scalarCubicCutoff, Real.norm_eq_abs, abs_pow] using hpow
  · have heq : scalarCubicCutoff =ᶠ[nhds u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [lt_mem_nhds hu] with s hs
      simp [scalarCubicCutoff, min_eq_right hs.le]
    exact (differentiableAt_const 0).congr_of_eventuallyEq heq

/-- Non-degenerate smooth inhabitation and sharpness of the $t = 2$ extinction time for
`IsCausalScalarInviscidSolution`: there exist smooth solutions $(y, \hat{y})$ with $y(0, 0) \neq 0$
and $y(t, 1) \neq 0$ for every $t \in [1, 2)$. -/
theorem exists_nondegenerate_causalScalarInviscid :
    ∃ y yHat : ℝ → ℝ → ℝ,
      IsCausalScalarInviscidSolution y yHat ∧
      y 0 0 ≠ 0 ∧
      ∀ t ∈ Set.Ico 1 2, y t 1 ≠ 0 := by
  let φ : ℝ → ℝ := fun u ↦ scalarCubicCutoff (u - 1)
  let φHat : ℝ → ℝ := fun u ↦ φ u - φ (u + 1)
  have hφ : Differentiable ℝ φ :=
    differentiable_scalarCubicCutoff.comp (differentiable_id.sub_const 1)
  have hφHat : Differentiable ℝ φHat :=
    hφ.sub (hφ.comp (differentiable_id.add_const 1))
  have hy : SatisfiesTransportPDE 1 (fun t x ↦ φ (t - x / 1)) :=
    satisfiesTransportPDE_travelingWave one_ne_zero hφ
  have hyHat : SatisfiesTransportPDE 1 (fun t x ↦ φHat (t - x / 1)) :=
    satisfiesTransportPDE_travelingWave one_ne_zero hφHat
  rw [satisfiesTransportPDE_def] at hy hyHat
  refine ⟨fun t x ↦ φ (t - x / 1), fun t x ↦ φHat (t - x / 1), ?_, ?_, fun t ht ↦ ?_⟩
  · refine ⟨fun t x _ _ ↦ ⟨hy.1 (t, x), hy.2 t x⟩,
      fun t x _ _ ↦ ⟨hyHat.1 (t, x), hyHat.2 t x⟩,
      fun t ht ↦ ?_⟩
    rw [scalarBoundaryMatrix_mulVec, vec2_eq_iff]
    have hφ_shift : φ (t + 1) = 0 := by
      simp [φ, scalarCubicCutoff, add_sub_cancel_right, min_eq_right ht]
    have hdiff : φ (t - 1 / 1) - φHat (t - 1 / 1) = φ (t - 0 / 1) := by
      simp only [φHat, div_one, sub_zero, sub_add_cancel]
      ring
    refine ⟨hdiff.symm, ?_⟩
    simp only [φHat, zero_div, sub_zero, hφ_shift, sub_zero] at hdiff ⊢
    exact hdiff.symm
  · simp [φ, scalarCubicCutoff]
  · have hlt : t - 1 / 1 - 1 < 0 := by linarith [ht.2]
    change min (t - 1 / 1 - 1) 0 ^ 3 ≠ 0
    rw [min_eq_left hlt.le]
    exact pow_ne_zero 3 hlt.ne

/-! ### Frequency-domain inviscid characteristic equation and delay-perturbation instability -/

/-- Determinant identity $\det(e^s I - \mathbf{K}) = e^{2s}$ for the $2 \times 2$ scalar comparison
boundary matrix $\mathbf{K} = \bigl(\begin{smallmatrix} 1 & -1 \\ 1 & -1 \end{smallmatrix}\bigr)$,
explaining why the inviscid frequency-domain characteristic equation reduces to $e^{2s} = 0$. -/
theorem det_exp_smul_one_sub_scalarBoundaryMatrix (s : ℂ) :
    Matrix.det (Complex.exp s • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      scalarBoundaryMatrix.map Complex.ofReal) = Complex.exp (2 * s) := by
  rw [Matrix.det_fin_two, scalarBoundaryMatrix_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
    Complex.ofReal_neg]
  norm_num
  have htwo : 2 * s = s + s := by ring
  rw [htwo, Complex.exp_add]
  ring

/-- Characteristic spectrum $\{s \in \mathbb{C} \mid e^{2s} = 0\}$ of the nominal inviscid scalar
comparison system. -/
def scalarInviscidSpectrum : Set ℂ :=
  {s : ℂ | Complex.exp (2 * s) = 0}

/-- Unfolding equation for `scalarInviscidSpectrum`. -/
theorem scalarInviscidSpectrum_def :
    scalarInviscidSpectrum = {s : ℂ | Complex.exp (2 * s) = 0} := by rfl

@[grind =]
theorem mem_scalarInviscidSpectrum_iff {s : ℂ} :
    s ∈ scalarInviscidSpectrum ↔ Complex.exp (2 * s) = 0 := by rfl

/-- The inviscid scalar comparison spectrum is empty because $e^{2s}$ never vanishes on
$\mathbb{C}$. -/
@[simp, grind =]
theorem scalarInviscidSpectrum_eq_empty : scalarInviscidSpectrum = ∅ := by
  ext s
  simp [mem_scalarInviscidSpectrum_iff, Complex.exp_ne_zero]

/-- Characteristic spectrum $\{s \in \mathbb{C} \mid e^{-s/(1 + \varepsilon)} - e^{-s} - 1 = 0\}$
of the inviscid scalar comparison system when the physical plant transport velocity is perturbed to
$1 + \varepsilon$ while the observer retains nominal unit velocity $1$. -/
def perturbedScalarInviscidSpectrum (ε : ℝ) : Set ℂ :=
  {s : ℂ | Complex.exp (-s / (1 + (ε : ℂ))) - Complex.exp (-s) - 1 = 0}

/-- Unfolding equation for `perturbedScalarInviscidSpectrum`. -/
theorem perturbedScalarInviscidSpectrum_def (ε : ℝ) :
    perturbedScalarInviscidSpectrum ε =
      {s : ℂ | Complex.exp (-s / (1 + (ε : ℂ))) - Complex.exp (-s) - 1 = 0} := by rfl

@[simp, grind =]
theorem mem_perturbedScalarInviscidSpectrum_iff {ε : ℝ} {s : ℂ} :
    s ∈ perturbedScalarInviscidSpectrum ε ↔
      Complex.exp (-s / (1 + (ε : ℂ))) - Complex.exp (-s) - 1 = 0 := by rfl

/-- At zero velocity perturbation $\varepsilon = 0$, the scalar inviscid characteristic equation
reduces to $-1 = 0$ and has empty spectrum. -/
@[simp, grind =]
theorem perturbedScalarInviscidSpectrum_zero : perturbedScalarInviscidSpectrum 0 = ∅ := by
  ext s
  simp

/-- Lack of delay-robustness of the inviscid scalar comparison system: for every
$\varepsilon_0 > 0$, there exists a plant velocity perturbation $\varepsilon \in (0, \varepsilon_0)$
admitting an eigenvalue $s \in \mathrm{perturbedScalarInviscidSpectrum}(\varepsilon)$ in the open
right half-plane $\mathrm{Re}(s) > 0$. -/
theorem exists_unstable_pole_perturbedScalarInviscid {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Set.Ioo 0 ε₀, ∃ s ∈ perturbedScalarInviscidSpectrum ε, 0 < s.re := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * ε₀))
  let m : ℕ := n + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm_gt : 1 / (2 * ε₀) < (m : ℝ) := lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
  let ε : ℝ := 1 / (2 * (m : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_lt : ε < ε₀ := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hm_gt
    linarith
  let M : ℝ := 2 * (m : ℝ) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have h1εC : (1 : ℂ) + (ε : ℂ) = (M : ℂ) / (2 * (m : ℂ)) := by
    have hmC : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
    dsimp [ε, M]
    push_cast
    field_simp [hmC]
  let ψ : ℝ → ℝ := fun σ ↦ Real.exp (-2 * (m : ℝ) * σ / M) + Real.exp (-σ)
  let σ₁ : ℝ := 2 * Real.log 3
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hσ₁_pos : 0 < σ₁ := by dsimp [σ₁]; positivity
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 σ₁) := by
    refine Continuous.continuousOn ?_
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const M)).add
      (Real.continuous_exp.comp continuous_neg)
  have hψ0 : ψ 0 = 2 := by simp [ψ]; norm_num
  have hψ_end : ψ σ₁ < 1 := by
    have h₁ : -2 * (m : ℝ) * σ₁ / M < -Real.log 3 := by
      rw [div_lt_iff₀ hM_pos]
      dsimp [M, σ₁]
      nlinarith
    have h₂ : -σ₁ < -Real.log 3 := by dsimp [σ₁]; linarith
    have hexp3 : Real.exp (-Real.log 3) = 1 / 3 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3), one_div]
    have he₁ : Real.exp (-2 * (m : ℝ) * σ₁ / M) < 1 / 3 := hexp3 ▸ Real.exp_lt_exp.mpr h₁
    have he₂ : Real.exp (-σ₁) < 1 / 3 := hexp3 ▸ Real.exp_lt_exp.mpr h₂
    dsimp [ψ]
    linarith
  have hmem_ivt : (1 : ℝ) ∈ Set.Ioo (ψ σ₁) (ψ 0) := ⟨hψ_end, by rw [hψ0]; norm_num⟩
  obtain ⟨σ, hσ_mem, hψσ⟩ := intermediate_value_Ioo' hσ₁_pos.le hψ_cont hmem_ivt
  let s : ℂ := (σ : ℂ) + Complex.I * Real.pi * (M : ℂ)
  refine ⟨ε, ⟨hε_pos, hε_lt⟩, s, ?_, ?_⟩
  · rw [mem_perturbedScalarInviscidSpectrum_iff, h1εC]
    have hexp1 : Complex.exp (-s / ((M : ℂ) / (2 * (m : ℂ)))) =
        ((Real.exp (-2 * (m : ℝ) * σ / M) : ℝ) : ℂ) := by
      have harg : -s / ((M : ℂ) / (2 * (m : ℂ))) =
          ((-2 * (m : ℝ) * σ / M : ℝ) : ℂ) +
            ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [s]
        push_cast
        field_simp [hMC]
        ring
      rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨-(m : ℤ), rfl⟩),
        mul_one, ← Complex.ofReal_exp]
    have hexp2 : Complex.exp (-s) = -((Real.exp (-σ) : ℝ) : ℂ) := by
      have harg : -s = ((-σ : ℝ) : ℂ) + -(Real.pi * Complex.I) +
          ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [s, M]
        push_cast
        ring
      rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨-(m : ℤ), rfl⟩), mul_one,
        Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one,
        ← Complex.ofReal_exp]
      ring
    rw [hexp1, hexp2]
    have hreal : Real.exp (-2 * (m : ℝ) * σ / M) - (-Real.exp (-σ)) - 1 = 0 := by
      dsimp [ψ] at hψσ
      linarith
    exact_mod_cast hreal
  · have hs_re : s.re = σ := by
      have hs' : s = (σ : ℂ) + (((Real.pi * M : ℝ) : ℂ) * Complex.I) := by
        simp only [s]; push_cast; ring
      rw [hs']
      simp
    rw [hs_re]
    exact hσ_mem.1

/-! ### Viscous scalar comparison system, characteristic function, and spectrum -/

/-- Time-domain solution predicate for the viscous scalar comparison system consisting of the
advection-diffusion plant $\partial_t y + \partial_x y - \eta \partial_{xx} y = 0$ coupled with the
inviscid transport observer $\partial_t \hat{y} + \partial_x \hat{y} = 0$ via
$y(t, 0) = y(t, 1) - \hat{y}(t, 1)$, $\hat{y}(t, 0) = y(t, 0)$, and $\partial_x y(t, 1) = 0$. -/
def IsScalarViscousSolution (η : ℝ) (y yHat : ℝ → ℝ → ℝ) : Prop :=
  SatisfiesAdvectionDiffusionPDE η 1 y ∧
    SatisfiesTransportPDE 1 yHat ∧
    (∀ t : ℝ, y t 0 = y t 1 - yHat t 1) ∧
    (∀ t : ℝ, yHat t 0 = y t 0) ∧
    ∀ t : ℝ, deriv (y t) 1 = 0

/-- Unfolding equation for `IsScalarViscousSolution`. -/
theorem isScalarViscousSolution_def (η : ℝ) (y yHat : ℝ → ℝ → ℝ) :
    IsScalarViscousSolution η y yHat =
      (SatisfiesAdvectionDiffusionPDE η 1 y ∧
        SatisfiesTransportPDE 1 yHat ∧
        (∀ t : ℝ, y t 0 = y t 1 - yHat t 1) ∧
        (∀ t : ℝ, yHat t 0 = y t 0) ∧
        ∀ t : ℝ, deriv (y t) 1 = 0) := by rfl

/-- Constant profiles $(c, d)$ solve `IsScalarViscousSolution η` if and only if $c = 0$ and
$d = 0$. -/
@[simp]
theorem isScalarViscousSolution_const_iff (η c d : ℝ) :
    IsScalarViscousSolution η (fun _ _ ↦ c) (fun _ _ ↦ d) ↔ c = 0 ∧ d = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, hd⟩ ↦ ?_⟩
  · have h1 : c = c - d := h.2.2.1 0
    have h2 : d = c := h.2.2.2.1 0
    exact ⟨by linarith, by linarith⟩
  · subst hc hd
    have hpde : SatisfiesAdvectionDiffusionPDE η 1 (fun _ _ ↦ 0) := by
      simpa using satisfiesAdvectionDiffusionPDE_exp_mode η 1 0 0 0 (by ring)
    exact ⟨hpde, satisfiesTransportPDE_const 1 0, fun _ ↦ by ring, fun _ ↦ rfl, fun _ ↦ by simp⟩

/-- Frequency-domain boundary-value problem for the viscous scalar comparison system:
$s y(x) + y'(x) - \eta y''(x) = 0$ with $y'(1) = 0$, coupled with $s \hat{y}(x) + \hat{y}'(x) = 0$
via $y(0) = y(1) - \hat{y}(1)$ and $\hat{y}(0) = y(0)$. -/
def IsScalarViscousFreqSolution (η : ℝ) (s : ℂ) (y yHat : ℝ → ℂ) : Prop :=
  SatisfiesFreqViscousBVP η 0 s y ∧
    ContDiff ℝ 1 yHat ∧
    (∀ x : ℝ, s * yHat x + deriv yHat x = 0) ∧
    y 0 = y 1 - yHat 1 ∧
    yHat 0 = y 0

/-- Unfolding equation for `IsScalarViscousFreqSolution`. -/
theorem isScalarViscousFreqSolution_def (η : ℝ) (s : ℂ) (y yHat : ℝ → ℂ) :
    IsScalarViscousFreqSolution η s y yHat =
      (SatisfiesFreqViscousBVP η 0 s y ∧
        ContDiff ℝ 1 yHat ∧
        (∀ x : ℝ, s * yHat x + deriv yHat x = 0) ∧
        y 0 = y 1 - yHat 1 ∧
        yHat 0 = y 0) := by rfl

private lemma scalar_eq_mul_exp_of_deriv_eq {lam : ℂ} {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (hode : ∀ x : ℝ, deriv f x = lam * f x) (x : ℝ) :
    f x = f 0 * Complex.exp (lam * (x : ℂ)) := by
  let g : ℝ → ℂ := fun ξ ↦ Complex.exp (-lam * (ξ : ℂ)) * f ξ
  have hg_deriv : ∀ ξ : ℝ, HasDerivAt g 0 ξ := fun ξ ↦ by
    have hexp : HasDerivAt (fun u : ℝ ↦ Complex.exp (-lam * (u : ℂ)))
        (-lam * Complex.exp (-lam * (ξ : ℂ))) ξ := by
      have h1 := (Complex.hasDerivAt_exp (-lam * (ξ : ℂ))).comp (ξ : ℂ)
        ((hasDerivAt_id (ξ : ℂ)).const_mul (-lam))
      simpa [mul_comm] using h1.comp_ofReal
    have hfξ : HasDerivAt f (lam * f ξ) ξ := by rw [← hode ξ]; exact (hf ξ).hasDerivAt
    convert hexp.mul hfξ using 1; ring
  have hg_const : g x = g 0 :=
    is_const_of_deriv_eq_zero (fun ξ ↦ (hg_deriv ξ).differentiableAt)
      (fun ξ ↦ (hg_deriv ξ).deriv) x 0
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0] at hg_const
  calc
    f x = Complex.exp (lam * (x : ℂ)) * g x := by
      simp only [g, ← mul_assoc, ← Complex.exp_add]
      simp
    _ = f 0 * Complex.exp (lam * (x : ℂ)) := by rw [hg_const, mul_comm]

/-- Every solution of `IsScalarViscousFreqSolution η s` satisfies the pure-delay relation
$\hat{y}(x) = \hat{y}(0) e^{-s x}$ for all $x \in \mathbb{R}$. -/
theorem IsScalarViscousFreqSolution.yHat_eq {η : ℝ} {s : ℂ} {y yHat : ℝ → ℂ}
    (hsol : IsScalarViscousFreqSolution η s y yHat) (x : ℝ) :
    yHat x = yHat 0 * Complex.exp (-s * (x : ℂ)) := by
  have hdiff : Differentiable ℝ yHat := hsol.2.1.differentiable one_ne_zero
  have hode : ∀ ξ : ℝ, deriv yHat ξ = -s * yHat ξ := fun ξ ↦ by
    linear_combination hsol.2.2.1 ξ
  exact scalar_eq_mul_exp_of_deriv_eq hdiff hode x

/-- Every solution of `IsScalarViscousFreqSolution η s` satisfies the right-boundary delay relation
$\hat{y}(1) = e^{-s} \hat{y}(0)$. -/
theorem IsScalarViscousFreqSolution.yHat_apply_one {η : ℝ} {s : ℂ} {y yHat : ℝ → ℂ}
    (hsol : IsScalarViscousFreqSolution η s y yHat) :
    yHat 1 = Complex.exp (-s) * yHat 0 := by
  rw [hsol.yHat_eq 1]; simp [mul_comm]

/-- Characteristic function $F_\eta(s) = D_{\eta,0}(s) (1 + e^{-s})$ of the viscous scalar
comparison system, globally defined across the double-root point $1 + 4\eta s = 0$. -/
noncomputable def scalarViscousCharFn (η : ℝ) (s : ℂ) : ℂ :=
  viscousTransferDenom η 0 s * (1 + Complex.exp (-s))

/-- Unfolding equation for `scalarViscousCharFn`. -/
theorem scalarViscousCharFn_def (η : ℝ) (s : ℂ) :
    scalarViscousCharFn η s = viscousTransferDenom η 0 s * (1 + Complex.exp (-s)) := by rfl

/-- When $\eta \neq 0$ and $1 + 4 \eta s \neq 0$, `scalarViscousCharFn` agrees with the explicit
exponential quotient
$\frac{(\lambda_1(s) e^{\lambda_1(s)} - \lambda_2(s) e^{\lambda_2(s)})(1 + e^{-s})}{(\lambda_1(s) -
\lambda_2(s)) e^{\lambda_1(s) + \lambda_2(s)}}$. -/
theorem scalarViscousCharFn_eq_div {η : ℝ} (hη : η ≠ 0) {s : ℂ}
    (hdisc : 1 + 4 * (η : ℂ) * s ≠ 0) :
    scalarViscousCharFn η s =
      ((lambda1 η s * Complex.exp (lambda1 η s) -
          lambda2 η s * Complex.exp (lambda2 η s)) *
        (1 + Complex.exp (-s))) /
      ((lambda1 η s - lambda2 η s) *
        Complex.exp (lambda1 η s + lambda2 η s)) := by
  have hdisc' : viscousDisc η 0 s ≠ 0 := by rwa [viscousDisc_zero_eps]
  rw [scalarViscousCharFn_def, viscousTransferDenom_eq_div hη hdisc',
    ← lambda1_def, ← lambda2_def]
  set l1 := lambda1 η s
  set l2 := lambda2 η s
  have hexp_ne : Complex.exp (l1 + l2) ≠ 0 := Complex.exp_ne_zero _
  have he1 : Complex.exp (-l2) * Complex.exp (l1 + l2) = Complex.exp l1 := by
    rw [← Complex.exp_add]; congr 1; ring
  have he2 : Complex.exp (-l1) * Complex.exp (l1 + l2) = Complex.exp l2 := by
    rw [← Complex.exp_add]; congr 1; ring
  have hnum : (l1 * Complex.exp (-l2) - l2 * Complex.exp (-l1)) * Complex.exp (l1 + l2) =
      l1 * Complex.exp l1 - l2 * Complex.exp l2 := by
    calc
      (l1 * Complex.exp (-l2) - l2 * Complex.exp (-l1)) * Complex.exp (l1 + l2)
        = l1 * (Complex.exp (-l2) * Complex.exp (l1 + l2)) -
            l2 * (Complex.exp (-l1) * Complex.exp (l1 + l2)) := by ring
      _ = l1 * Complex.exp l1 - l2 * Complex.exp l2 := by rw [he1, he2]
  rw [div_mul_eq_mul_div, ← mul_div_mul_right _ _ hexp_ne]
  congr 1
  linear_combination (1 + Complex.exp (-s)) * hnum

/-- Continuity of `scalarViscousCharFn η` on $\mathbb{C}$ for every $\eta \neq 0$. -/
theorem continuous_scalarViscousCharFn {η : ℝ} (hη : η ≠ 0) :
    Continuous (scalarViscousCharFn η) := by
  have hD : Continuous (fun s : ℂ ↦ viscousTransferDenom η 0 s) :=
    (continuous_viscousTransferDenom hη).comp (continuous_const.prodMk continuous_id)
  exact hD.mul (continuous_const.add (Complex.continuous_exp.comp continuous_neg))

/-- Characteristic spectrum $\mathcal{S}_\eta = \{s \in \mathbb{C} \mid F_\eta(s) - 1 = 0\}$ of the
viscous scalar comparison system. -/
def scalarViscousSpectrum (η : ℝ) : Set ℂ :=
  {s : ℂ | scalarViscousCharFn η s - 1 = 0}

/-- Unfolding equation for `scalarViscousSpectrum`. -/
theorem scalarViscousSpectrum_def (η : ℝ) :
    scalarViscousSpectrum η = {s : ℂ | scalarViscousCharFn η s - 1 = 0} := by rfl

@[simp, grind =]
theorem mem_scalarViscousSpectrum_iff {η : ℝ} {s : ℂ} :
    s ∈ scalarViscousSpectrum η ↔ scalarViscousCharFn η s - 1 = 0 := by rfl

/-- Maximal spectral abscissa $\sigma_\eta = \sup \{\mathrm{Re}(s) \mid s \in \mathcal{S}_\eta\}$
of the viscous scalar comparison system. -/
noncomputable def scalarViscousMaxAbscissa (η : ℝ) : ℝ :=
  sSup (Complex.re '' scalarViscousSpectrum η)

/-- Unfolding equation for `scalarViscousMaxAbscissa`. -/
theorem scalarViscousMaxAbscissa_def (η : ℝ) :
    scalarViscousMaxAbscissa η = sSup (Complex.re '' scalarViscousSpectrum η) := by rfl

/-- For every $\eta > 0$ and $s \in \mathbb{C}$, $s$ belongs to `scalarViscousSpectrum η` if and
only if the frequency-domain boundary-value system `IsScalarViscousFreqSolution η s` admits a
nonzero solution $(y, \hat{y})$. -/
theorem mem_scalarViscousSpectrum_iff_exists_freqSolution {η : ℝ} (hη : 0 < η) (s : ℂ) :
    s ∈ scalarViscousSpectrum η ↔
      ∃ y yHat : ℝ → ℂ, IsScalarViscousFreqSolution η s y yHat ∧ (y ≠ 0 ∨ yHat ≠ 0) := by
  rw [mem_scalarViscousSpectrum_iff, scalarViscousCharFn_def]
  set D := viscousTransferDenom η 0 s
  refine ⟨fun hchar ↦ ?_, ?_⟩
  · refine ⟨freqViscousSol η 0 s 1, fun x : ℝ ↦ D * Complex.exp (-s * (x : ℂ)), ?_, ?_⟩
    · have hyHat_cd : ContDiff ℝ 1 (fun x : ℝ ↦ D * Complex.exp (-s * (x : ℂ))) := by
        have hc : ContDiff ℂ 1 (fun z : ℂ ↦ D * Complex.exp (-s * z)) :=
          contDiff_const.mul (Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id))
        convert (hc.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff using 1
        ext x; simp
      have hyHat_ode : ∀ x : ℝ, s * (D * Complex.exp (-s * (x : ℂ))) +
          deriv (fun ξ : ℝ ↦ D * Complex.exp (-s * (ξ : ℂ))) x = 0 := fun x ↦ by
        have hc : HasDerivAt (fun z : ℂ ↦ D * Complex.exp (-s * z))
            (D * (Complex.exp (-s * (x : ℂ)) * (-s * 1))) (x : ℂ) :=
          ((Complex.hasDerivAt_exp (-s * (x : ℂ))).comp (x : ℂ)
            ((hasDerivAt_id (x : ℂ)).const_mul (-s))).const_mul D
        rw [hc.comp_ofReal.deriv]; ring
      refine ⟨satisfiesFreqViscousBVP_freqViscousSol hη 0 s 1, hyHat_cd, hyHat_ode, ?_,
        by simp [D]⟩
      simp only [freqViscousSol_zero, freqViscousSol_one, mul_one, Complex.ofReal_one]
      linear_combination hchar
    · exact Or.inl fun h0 ↦ by simpa using congrFun h0 1
  · rintro ⟨y, yHat, hsol, hne⟩
    have hy0 : y 0 = D * y 1 := hsol.1.apply_zero_eq hη
    have hyHat1 : yHat 1 = Complex.exp (-s) * yHat 0 := hsol.yHat_apply_one
    have hbc1 : y 0 = y 1 - yHat 1 := hsol.2.2.2.1
    have hbc2 : yHat 0 = y 0 := hsol.2.2.2.2
    have hrel : (D * (1 + Complex.exp (-s)) - 1) * y 1 = 0 := by
      have h1 : D * y 1 = y 1 - Complex.exp (-s) * (D * y 1) := by
        calc
          D * y 1 = y 0 := hy0.symm
          _ = y 1 - yHat 1 := hbc1
          _ = y 1 - Complex.exp (-s) * yHat 0 := by rw [hyHat1]
          _ = y 1 - Complex.exp (-s) * (D * y 1) := by rw [hbc2, hy0]
      linear_combination h1
    have hy1_ne : y 1 ≠ 0 := by
      intro hy1_0
      have hy_fn : y = 0 := funext fun x ↦ by
        rw [hsol.1.eq_freqViscousSol hη x, hy1_0, freqViscousSol_def, zero_mul, Pi.zero_apply]
      have hyHat_fn : yHat = 0 := funext fun x ↦ by
        rw [hsol.yHat_eq x, hbc2, hy0, hy1_0, mul_zero, zero_mul, Pi.zero_apply]
      rcases hne with h | h <;> [exact h hy_fn; exact h hyHat_fn]
    exact (mul_eq_zero.mp hrel).resolve_right hy1_ne

/-- For every $\eta > 0$, `scalarViscousSpectrum η` is a closed subset of $\mathbb{C}$. -/
theorem isClosed_scalarViscousSpectrum {η : ℝ} (hη : 0 < η) :
    IsClosed (scalarViscousSpectrum η) := by
  rw [scalarViscousSpectrum_def]
  exact isClosed_eq ((continuous_scalarViscousCharFn hη.ne').sub continuous_const) continuous_const

/-- Every `scalarViscousSpectrum η` with $\eta > 0$ contains a negative real eigenvalue
$x_0 \in (-\infty, 0]$. -/
theorem exists_real_mem_scalarViscousSpectrum {η : ℝ} (hη : 0 < η) :
    ∃ x₀ : ℝ, x₀ ≤ 0 ∧ (x₀ : ℂ) ∈ scalarViscousSpectrum η := by
  obtain ⟨x₁, hx₁_neg, hD₁⟩ := exists_real_viscousTransferDenom_eq_zero hη 0
  let d : ℝ → ℝ := fun x ↦ (viscousTransferDenom η 0 (x : ℂ)).re
  let g : ℝ → ℝ := fun x ↦ d x * (1 + Real.exp (-x)) - 1
  have hd_eq : ∀ x : ℝ, viscousTransferDenom η 0 (x : ℂ) = (d x : ℂ) := fun x ↦
    Complex.ext (by simp [d]) (by simp [viscousTransferDenom_im_ofReal η 0 x hη])
  have hd_cont : Continuous d :=
    Complex.continuous_re.comp ((continuous_viscousTransferDenom hη.ne').comp
      (continuous_const.prodMk Complex.continuous_ofReal))
  have hg_cont : Continuous g :=
    (hd_cont.mul (continuous_const.add (Real.continuous_exp.comp continuous_neg))).sub
      continuous_const
  have hg_x₁ : g x₁ = -1 := by simp [g, d, hD₁]
  have hD₀ : viscousTransferDenom η 0 0 = 1 := viscousTransferDenom_zero_of_pos hη (by norm_num)
  have hg_0 : g 0 = 1 := by
    simp only [g, d, Complex.ofReal_zero, hD₀, Complex.one_re, neg_zero, Real.exp_zero]
    norm_num
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := intermediate_value_Icc hx₁_neg.le hg_cont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g x₁) (g 0) from
      ⟨by rw [hg_x₁]; norm_num, by rw [hg_0]; norm_num⟩)
  refine ⟨x₀, hx₀_mem.2, ?_⟩
  rw [mem_scalarViscousSpectrum_iff, scalarViscousCharFn_def, hd_eq x₀,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  rw [show (d x₀ : ℂ) * (1 + ((Real.exp (-x₀) : ℝ) : ℂ)) - 1 = ((g x₀ : ℝ) : ℂ) by
    simp only [g]; push_cast; ring, hx₀_zero, Complex.ofReal_zero]

/-- For every $\eta > 0$, the spectrum `scalarViscousSpectrum η` is nonempty. -/
theorem nonempty_scalarViscousSpectrum {η : ℝ} (hη : 0 < η) :
    (scalarViscousSpectrum η).Nonempty := by
  obtain ⟨x₀, _, hx₀⟩ := exists_real_mem_scalarViscousSpectrum hη
  exact ⟨(x₀ : ℂ), hx₀⟩

/-- For every $\eta > 0$, the set of real parts of `scalarViscousSpectrum η` is bounded above. -/
theorem bddAbove_re_scalarViscousSpectrum {η : ℝ} (hη : 0 < η) :
    BddAbove (Complex.re '' scalarViscousSpectrum η) := by
  by_contra hnot
  rw [bddAbove_def] at hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ s : ℂ, s ∈ scalarViscousSpectrum η ∧ max 1 (n : ℝ) < s.re := fun n ↦ by
    obtain ⟨_, ⟨s, hs, rfl⟩, hgt⟩ := hnot (max 1 (n : ℝ))
    exact ⟨s, hs, hgt⟩
  choose s hs_mem hs_gt using hex
  have hre_ge_one : ∀ n : ℕ, 1 ≤ (s n).re := fun n ↦ (le_max_left 1 (n : ℝ)).trans (hs_gt n).le
  have hs_norm : Filter.Tendsto (fun n : ℕ ↦ ‖s n‖) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
    exact ((le_max_right 1 (n : ℝ)).trans (hs_gt n).le).trans (Complex.re_le_norm (s n))
  have hD_atTop := tendsto_norm_viscousTransferDenom_atTop (B := 1) hη
    (ε := fun _ ↦ 0) ⟨0, fun _ ↦ by simp⟩ hre_ge_one hs_norm
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp hD_atTop 3).exists
  have hexp_le : ‖Complex.exp (-s N)‖ ≤ 1 / 2 := by
    rw [Complex.norm_exp, Complex.neg_re]
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]
      exact (inv_le_comm₀ (Real.exp_pos 1) (by positivity)).mpr (by simpa [one_div] using hexp1)
    exact (Real.exp_le_exp.mpr (by linarith [hre_ge_one N])).trans hexp_neg1
  have hone_add : 1 / 2 ≤ ‖(1 : ℂ) + Complex.exp (-s N)‖ := by
    have htri : (1 : ℝ) ≤ ‖(1 : ℂ) + Complex.exp (-s N)‖ + ‖Complex.exp (-s N)‖ := by
      simpa using norm_sub_le ((1 : ℂ) + Complex.exp (-s N)) (Complex.exp (-s N))
    linarith
  have hF_eq : scalarViscousCharFn η (s N) = 1 :=
    sub_eq_zero.mp (mem_scalarViscousSpectrum_iff.mp (hs_mem N))
  have hF_norm : ‖scalarViscousCharFn η (s N)‖ = 1 := by rw [hF_eq, norm_one]
  have hF_ge : 3 / 2 ≤ ‖scalarViscousCharFn η (s N)‖ := by
    rw [scalarViscousCharFn_def, norm_mul]
    nlinarith [norm_nonneg (viscousTransferDenom η 0 (s N)),
      norm_nonneg ((1 : ℂ) + Complex.exp (-s N))]
  linarith

/-- Every eigenvalue $s \in \mathcal{S}_\eta$ with $\eta > 0$ satisfies
$\mathrm{Re}(s) \le \sigma_\eta$. -/
theorem le_scalarViscousMaxAbscissa_of_mem {η : ℝ} (hη : 0 < η) {s : ℂ}
    (hs : s ∈ scalarViscousSpectrum η) :
    s.re ≤ scalarViscousMaxAbscissa η :=
  le_csSup (bddAbove_re_scalarViscousSpectrum hη) ⟨s, hs, rfl⟩

/-- For $\eta > 0$, an upper bound $\sigma_\eta \le M$ holds if and only if every
$s \in \mathcal{S}_\eta$ satisfies $\mathrm{Re}(s) \le M$. -/
theorem scalarViscousMaxAbscissa_le_iff {η : ℝ} (hη : 0 < η) (M : ℝ) :
    scalarViscousMaxAbscissa η ≤ M ↔ ∀ s ∈ scalarViscousSpectrum η, s.re ≤ M := by
  rw [scalarViscousMaxAbscissa_def,
    csSup_le_iff (bddAbove_re_scalarViscousSpectrum hη)
      ((nonempty_scalarViscousSpectrum hη).image Complex.re),
    Set.forall_mem_image]

/-- For $\eta > 0$, a strict lower bound $M < \sigma_\eta$ holds if and only if there exists
$s \in \mathcal{S}_\eta$ with $M < \mathrm{Re}(s)$. -/
theorem lt_scalarViscousMaxAbscissa_iff {η : ℝ} (hη : 0 < η) (M : ℝ) :
    M < scalarViscousMaxAbscissa η ↔ ∃ s ∈ scalarViscousSpectrum η, M < s.re := by
  rw [scalarViscousMaxAbscissa_def,
    lt_csSup_iff (bddAbove_re_scalarViscousSpectrum hη)
      ((nonempty_scalarViscousSpectrum hη).image Complex.re),
    Set.exists_mem_image]

/-! ### Unconditional destabilization by diffusion via Rouché's theorem -/

/-- Circle lower bound $r / 2 \le \|1 - e^{-\zeta}\|$ on $|\zeta| = r$ when $0 < r \le 1 / 8$,
proved via a two-step convex Mean Value Theorem estimate on the closed disk. -/
private lemma half_radius_le_norm_one_sub_exp_neg {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 8)
    {ζ : ℂ} (hζ : ζ ∈ Metric.sphere (0 : ℂ) r) :
    r / 2 ≤ ‖(1 : ℂ) - Complex.exp (-ζ)‖ := by
  have hexp_half : Real.exp (1 / 2) ≤ 2 := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2)).le
    rw [inv_mul_cancel₀ (Real.exp_pos (1 / 2)).ne'] at hmul
    linarith
  let eNeg : ℂ → ℂ := fun u ↦ Complex.exp (-u)
  have heNeg_deriv : ∀ u : ℂ, HasDerivAt eNeg (-Complex.exp (-u)) u := fun u ↦ by
    have h := (hasDerivAt_id u).neg.cexp
    simpa [eNeg, mul_neg, mul_one] using h
  have heNeg_diff_bound : ∀ u ∈ Metric.closedBall (0 : ℂ) r, ‖Complex.exp (-u) - 1‖ ≤ 1 / 2 := by
    intro u hu
    have hu_norm : ‖u‖ ≤ r := by simpa using hu
    have hstep1 : ‖eNeg u - eNeg 0‖ ≤ 2 * ‖u - 0‖ :=
      (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
        (fun w _ ↦ (heNeg_deriv w).differentiableAt)
        (fun w hw ↦ by
          have hw_norm : ‖w‖ ≤ r := by simpa using hw
          have hw_re : -w.re ≤ 1 / 2 := by
            have habs : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
            linarith [neg_le_of_abs_le habs]
          rw [(heNeg_deriv w).deriv, norm_neg, Complex.norm_exp, Complex.neg_re]
          exact (Real.exp_le_exp.mpr hw_re).trans hexp_half)
        (Metric.mem_closedBall_self hr_pos.le) hu
    have he0 : eNeg 0 = 1 := by simp [eNeg]
    rw [he0, sub_zero] at hstep1
    linarith
  let rem : ℂ → ℂ := fun u ↦ 1 - Complex.exp (-u) - u
  have hrem_deriv : ∀ u : ℂ, HasDerivAt rem (Complex.exp (-u) - 1) u := fun u ↦ by
    have h := ((hasDerivAt_const u (1 : ℂ)).sub (heNeg_deriv u)).sub (hasDerivAt_id u)
    convert h using 1
    · rfl
    · ring
  have hζ_closed : ζ ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hζ
  have hζ_norm : ‖ζ‖ = r := by simpa using hζ
  have hstep2 : ‖rem ζ - rem 0‖ ≤ (1 / 2) * ‖ζ - 0‖ :=
    (convex_closedBall (0 : ℂ) r).norm_image_sub_le_of_norm_deriv_le
      (fun w _ ↦ (hrem_deriv w).differentiableAt)
      (fun w hw ↦ by rw [(hrem_deriv w).deriv]; exact heNeg_diff_bound w hw)
      (Metric.mem_closedBall_self hr_pos.le) hζ_closed
  have hrem0 : rem 0 = 0 := by simp [rem]
  rw [hrem0, sub_zero, sub_zero, hζ_norm] at hstep2
  have htri : ‖ζ‖ ≤ ‖(1 : ℂ) - Complex.exp (-ζ)‖ + ‖rem ζ‖ := by
    have h := norm_sub_le ((1 : ℂ) - Complex.exp (-ζ)) (rem ζ)
    have hid : ((1 : ℂ) - Complex.exp (-ζ)) - rem ζ = ζ := by simp [rem]
    rwa [hid] at h
  rw [hζ_norm] at htri
  linarith

/-- Shifted imaginary-axis frequency $s_k(\zeta) = i (2k + 1) \pi + \zeta$. -/
private noncomputable def oddPiShift (k : ℕ) (ζ : ℂ) : ℂ :=
  Complex.I * (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : ℂ) + ζ

private lemma oddPiShift_re (k : ℕ) (ζ : ℂ) : (oddPiShift k ζ).re = ζ.re := by
  simp [oddPiShift]

private lemma oddPiShift_im (k : ℕ) (ζ : ℂ) :
    (oddPiShift k ζ).im = (2 * (k : ℝ) + 1) * Real.pi + ζ.im := by
  simp [oddPiShift]

private lemma one_add_exp_neg_oddPiShift (k : ℕ) (ζ : ℂ) :
    1 + Complex.exp (-(oddPiShift k ζ)) = 1 - Complex.exp (-ζ) := by
  have harg : -(oddPiShift k ζ) =
      -ζ + -(Real.pi * Complex.I) + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [oddPiShift]
    push_cast
    ring
  have hpi : Complex.exp (-(Real.pi * Complex.I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [harg, Complex.exp_add, (Complex.exp_eq_one_iff.mpr ⟨-(k : ℤ), rfl⟩), mul_one,
    Complex.exp_add, hpi]
  ring

/-- On any small closed disk $|\zeta| \le r \le 1 / 8$, the shifted discriminant
`viscousDisc η 0 (oddPiShift k ζ)` has strictly positive imaginary part for $\eta > 0$, hence lies
in `Complex.slitPlane`, so $\zeta \mapsto D_{\eta,0}(s_k(\zeta))$ is complex analytic on a
neighborhood of the closed disk. -/
private lemma analyticOnNhd_viscousTransferDenom_oddPiShift {η r : ℝ} (hη : 0 < η)
    (hr_le : r ≤ 1 / 8) (k : ℕ) :
    AnalyticOnNhd ℂ (fun ζ ↦ viscousTransferDenom η 0 (oddPiShift k ζ))
      (Metric.closedBall (0 : ℂ) r) := by
  intro ζ₀ hζ₀
  have hζ₀_norm : ‖ζ₀‖ ≤ r := by simpa using hζ₀
  have hζ₀_im : -r ≤ ζ₀.im := neg_le_of_abs_le ((Complex.abs_im_le_norm ζ₀).trans hζ₀_norm)
  have hpi_ge : (2 : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    nlinarith [Real.two_le_pi]
  have him_pos : 0 < (oddPiShift k ζ₀).im := by
    rw [oddPiShift_im]
    linarith
  have hslit : viscousDisc η 0 (oddPiShift k ζ₀) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff.mpr (Or.inr ?_)
    have him_disc : (viscousDisc η 0 (oddPiShift k ζ₀)).im = 4 * η * (oddPiShift k ζ₀).im := by
      rw [viscousDisc_zero_eps]
      simp [Complex.add_im, Complex.mul_im]
    rw [him_disc]
    positivity
  have hshift_an : AnalyticAt ℂ (oddPiShift k) ζ₀ := analyticAt_const.add analyticAt_id
  have hdisc_an : AnalyticAt ℂ (fun ζ ↦ viscousDisc η 0 (oddPiShift k ζ)) ζ₀ := by
    have hfn : (fun ζ ↦ viscousDisc η 0 (oddPiShift k ζ)) =
        fun ζ ↦ 1 + (4 * (η : ℂ)) * oddPiShift k ζ := by
      ext ζ; exact viscousDisc_zero_eps η (oddPiShift k ζ)
    rw [hfn]
    exact analyticAt_const.add (analyticAt_const.mul hshift_an)
  have hcSqrt_an : AnalyticAt ℂ (fun ζ ↦ cSqrt (viscousDisc η 0 (oddPiShift k ζ))) ζ₀ :=
    AnalyticAt.comp (f := fun ζ ↦ viscousDisc η 0 (oddPiShift k ζ))
      (analyticAt_cSqrt hslit) hdisc_an
  have hμ_an : AnalyticAt ℂ
      (fun ζ ↦ cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ))) ζ₀ := by
    have hdiv : (fun ζ ↦ cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ))) =
        fun ζ ↦ cSqrt (viscousDisc η 0 (oddPiShift k ζ)) * (2 * (η : ℂ))⁻¹ := by
      ext ζ; rw [div_eq_mul_inv]
    rw [hdiv]
    exact AnalyticAt.mul hcSqrt_an analyticAt_const
  have hcosh_an : AnalyticAt ℂ
      (fun ζ ↦ Complex.cosh (cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ)))) ζ₀ := by
    have hcosh_eq :
        (fun ζ ↦ Complex.cosh (cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ)))) =
          fun ζ ↦ (Complex.exp (cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ))) +
            Complex.exp (-(cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ))))) *
              (2 : ℂ)⁻¹ := by
      ext ζ; rw [Complex.cosh, div_eq_mul_inv]
    rw [hcosh_eq]
    exact AnalyticAt.mul (hμ_an.cexp.add hμ_an.neg.cexp) analyticAt_const
  have hsinh_an : AnalyticAt ℂ
      (fun ζ ↦ sinhOverZ (cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ)))) ζ₀ :=
    (analyticAt_sinhOverZ _).comp
      (f := fun ζ ↦ cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ))) hμ_an
  have hfn_D : (fun ζ ↦ viscousTransferDenom η 0 (oddPiShift k ζ)) = fun ζ ↦
      let α : ℂ := ((1 + (0 : ℝ) : ℝ) : ℂ) / (2 * (η : ℂ))
      let μ : ℂ := cSqrt (viscousDisc η 0 (oddPiShift k ζ)) / (2 * (η : ℂ))
      Complex.exp (-α) * (Complex.cosh μ + α * sinhOverZ μ) :=
    funext fun ζ ↦ viscousTransferDenom_def η 0 (oddPiShift k ζ)
  rw [hfn_D]
  exact AnalyticAt.mul analyticAt_const (hcosh_an.add (AnalyticAt.mul analyticAt_const hsinh_an))

/-- Uniform high-frequency norm growth of `viscousTransferDenom` on the shifted closed disks
$s_k(\overline{B}(0, r))$ as $k \to \infty$. -/
private lemma exists_oddPiShift_norm_viscousTransferDenom_gt {η r M : ℝ} (hη : 0 < η) :
    ∃ k : ℕ, ∀ ζ ∈ Metric.closedBall (0 : ℂ) r,
      M < ‖viscousTransferDenom η 0 (oddPiShift k ζ)‖ := by
  by_contra hnot
  push Not at hnot
  choose ζ hζ_ball hζ_le using hnot
  let s : ℕ → ℂ := fun k ↦ oddPiShift k (ζ k)
  have hre : ∀ k : ℕ, -r ≤ (s k).re := fun k ↦ by
    have hnorm : ‖ζ k‖ ≤ r := by simpa using hζ_ball k
    rw [show (s k).re = (ζ k).re from oddPiShift_re k (ζ k)]
    exact neg_le_of_abs_le ((Complex.abs_re_le_norm (ζ k)).trans hnorm)
  have hs_norm : Filter.Tendsto (fun k : ℕ ↦ ‖s k‖) Filter.atTop Filter.atTop := by
    have hlin : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) - r) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    refine Filter.tendsto_atTop_mono (fun k ↦ ?_) hlin
    have hnorm_ζ : ‖ζ k‖ ≤ r := by simpa using hζ_ball k
    have him_ζ : -r ≤ (ζ k).im := neg_le_of_abs_le ((Complex.abs_im_le_norm (ζ k)).trans hnorm_ζ)
    have hk_pi : (k : ℝ) ≤ (2 * (k : ℝ) + 1) * Real.pi := by
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith [Real.two_le_pi]
    have him_s : (k : ℝ) - r ≤ (s k).im := by
      change (k : ℝ) - r ≤ (oddPiShift k (ζ k)).im
      rw [oddPiShift_im]
      linarith
    exact him_s.trans (( le_abs_self _ ).trans (Complex.abs_im_le_norm (s k)))
  have hD_atTop := tendsto_norm_viscousTransferDenom_atTop (B := -r) hη
    (ε := fun _ ↦ 0) ⟨0, fun _ ↦ by simp⟩ hre hs_norm
  obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hD_atTop (max M 0 + 1)).exists
  have hgt : M < ‖viscousTransferDenom η 0 (oddPiShift k (ζ k))‖ := by
    linarith [le_max_left M 0, hk]
  exact hgt.not_ge (hζ_le k)

/-- For every positive diffusion $\eta > 0$ and every tolerance $\varepsilon > 0$, Rouché's theorem
produces an eigenvalue $s \in \mathcal{S}_\eta$ near $i (2k + 1) \pi$ satisfying
$-\varepsilon < \mathrm{Re}(s)$. -/
theorem exists_mem_scalarViscousSpectrum_re_gt {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ s ∈ scalarViscousSpectrum η, -ε < s.re := by
  let r : ℝ := min (ε / 2) (1 / 8)
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_le_eps : r ≤ ε / 2 := min_le_left _ _
  have hr_le_eighth : r ≤ 1 / 8 := min_le_right _ _
  obtain ⟨k, hk_gt⟩ :=
    exists_oddPiShift_norm_viscousTransferDenom_gt (M := 4 / r) hη
  let f : ℂ → ℂ := fun ζ ↦ 1 - Complex.exp (-ζ)
  let g : ℂ → ℂ := fun ζ ↦ -(viscousTransferDenom η 0 (oddPiShift k ζ))⁻¹
  have hf_an : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) r) := fun z _ ↦
    analyticAt_const.sub analyticAt_id.neg.cexp
  have hD_an := analyticOnNhd_viscousTransferDenom_oddPiShift hη hr_le_eighth k
  have hD_ne : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r,
      viscousTransferDenom η 0 (oddPiShift k ζ) ≠ 0 := fun ζ hζ h0 ↦ by
    have hgt := hk_gt ζ hζ
    rw [h0, norm_zero] at hgt
    linarith [div_pos (by positivity : (0 : ℝ) < 4) hr_pos]
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall (0 : ℂ) r) := fun ζ hζ ↦
    ((hD_an ζ hζ).inv (hD_ne ζ hζ)).neg
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖g ζ‖ < ‖f ζ‖ := fun ζ hζ ↦ by
    have hζ_closed : ζ ∈ Metric.closedBall (0 : ℂ) r := Metric.sphere_subset_closedBall hζ
    have hD_bound : 4 / r < ‖viscousTransferDenom η 0 (oddPiShift k ζ)‖ := hk_gt ζ hζ_closed
    have hg_lt : ‖g ζ‖ < r / 4 := by
      simp only [g, norm_neg, norm_inv]
      have hinv := inv_strictAnti₀ (div_pos (by positivity : (0 : ℝ) < 4) hr_pos) hD_bound
      rwa [inv_div] at hinv
    have hf_ge : r / 2 ≤ ‖f ζ‖ :=
      half_radius_le_norm_one_sub_exp_neg hr_pos hr_le_eighth hζ
    linarith
  have hf_zero : ∃ ζ ∈ Metric.ball (0 : ℂ) r, f ζ = 0 :=
    ⟨0, Metric.mem_ball_self hr_pos, by simp [f]⟩
  obtain ⟨ζStar, hζStar_ball, hfg_zero⟩ :=
    (TauCeti.rouche_add_exists_eq_zero_iff hf_an hg_an hsphere).mp hf_zero
  refine ⟨oddPiShift k ζStar, ?_, ?_⟩
  · rw [mem_scalarViscousSpectrum_iff, scalarViscousCharFn_def, one_add_exp_neg_oddPiShift]
    have hD_ne_star : viscousTransferDenom η 0 (oddPiShift k ζStar) ≠ 0 :=
      hD_ne ζStar (Metric.ball_subset_closedBall hζStar_ball)
    have hmul := congrArg (fun w ↦ viscousTransferDenom η 0 (oddPiShift k ζStar) * w) hfg_zero
    dsimp only [f, g] at hmul
    rw [mul_zero, mul_add, mul_neg, mul_inv_cancel₀ hD_ne_star] at hmul
    linear_combination hmul
  · rw [oddPiShift_re]
    have hnorm_lt : ‖ζStar‖ < r := by simpa using hζStar_ball
    have hre_ge : -‖ζStar‖ ≤ ζStar.re := neg_le_of_abs_le (Complex.abs_re_le_norm ζStar)
    linarith

/-- For every positive diffusion $\eta > 0$, the maximal spectral abscissa of the viscous scalar
comparison system satisfies $0 \le \sigma_\eta$, demonstrating that arbitrarily small or large
diffusion destroys the exponential stability of the inviscid comparison system. -/
theorem nonneg_scalarViscousMaxAbscissa {η : ℝ} (hη : 0 < η) :
    0 ≤ scalarViscousMaxAbscissa η := by
  by_contra hlt
  push Not at hlt
  obtain ⟨s, hs, hre⟩ := exists_mem_scalarViscousSpectrum_re_gt hη (neg_pos.mpr hlt)
  linarith [le_scalarViscousMaxAbscissa_of_mem hη hs]

/-- Unconditional destabilization of the scalar comparison system by small diffusion: for every
$\varepsilon > 0$, there exists $\eta_1 > 0$ such that for all $\eta \in (0, \eta_1)$, the maximal
spectral abscissa satisfies $-\varepsilon < \sigma_\eta$. -/
theorem exists_eta_neg_lt_scalarViscousMaxAbscissa {ε : ℝ} (hε : 0 < ε) :
    ∃ η₁ > 0, ∀ η ∈ Set.Ioo 0 η₁, -ε < scalarViscousMaxAbscissa η := by
  refine ⟨1, one_pos, fun η hη ↦ ?_⟩
  linarith [nonneg_scalarViscousMaxAbscissa hη.1]

end Papers.arxiv_2212_04879
