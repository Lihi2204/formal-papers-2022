module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v1,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.HalfBallLinking
public import PaperLib.Optimization.Minimax.KyFanMinimax
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Papers.arxiv_2202_09628.ChoquardPekar
public import Papers.arxiv_2202_09628.Defs
public import Papers.arxiv_2202_09628.SpectralDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2202_09628.EnergyRegularity
import Papers.arxiv_2202_09628.FlatTorusSobolev
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

/-!
# Formal Counterexamples for Source Formalization Notes (`arXiv:2202.09628v1`)

Compiling counterexamples on genuine carriers for the seven compiled-source discrepancies in
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v1`), documented under `## Formalization Notes` in
`Papers/arxiv_2202_09628/README.md`.

## Main declarations

- `Papers.arxiv_2202_09628.erratum_lemma7_not_differentiable_without_continuity`:
  for every `EllipticHeatKernelOperator` on a nonempty closed Riemannian manifold, the step
  nonlinearity $f(x, z) = \mathbf{1}_{z \ge 0}$ satisfies $f(x, \cdot) \in L^1_{\mathrm{loc}}$ and
  polynomial growth $|f(x, z)| \le 1 + |z|$, yet `energyFunctional op 0 f` is not Fréchet
  differentiable at $0$ (refuting literal Lemma 7 without continuity in $z$).
- `Papers.arxiv_2202_09628.erratum_thm9_sup_norm_not_critical_value`:
  on `EuclideanSpace ℝ (Fin 2)`, the shifted quartic saddle functional satisfies all hypotheses of
  Rabinowitz's linking theorem, yet the absolute-value minimax level
  $\inf_{\rho \in \Gamma} \|\Phi \circ \rho\|_\infty \ge 8$ exceeds $\sup \Phi \le -1$ and is not
  a critical value, whereas the signed level `CalculusOfVariations.linkingMinimaxLevel` is attained
  at a critical point.
- `Papers.arxiv_2202_09628.erratum_assumptionA_zero_nonlinearity`:
  for every `EllipticHeatKernelOperator` on a nonempty closed Riemannian manifold, $f \equiv 0$
  satisfies literal `SatisfiesAssumptionA` and oddness, yet violates the superquadratic lower bound
  on $F$, violates $(\mathrm{PS})_0$ for a resonant constant potential, admits only the trivial weak
  solution $u = 0$ for $a \equiv c$, and admits no sequence of weak solutions with diverging energy.
- `Papers.arxiv_2202_09628.erratum_thm13_missing_minus_sign`:
  for every `EllipticHeatKernelOperator`, the odd cubic nonlinearity $f(x, z) = z^3$ satisfies
  `SatisfiesAssumptionARepaired`, yet the displayed equation $H u = c u + u^3$ (i.e.,
  $-H_c u = -u^3$) admits only $u = 0$ as a weak solution.
- `Papers.arxiv_2202_09628.erratum_thm15_conjugate_sign`:
  on any nontrivial real Hilbert space $E$, for $\varphi(u) = \frac{1}{2}\|u\|^2$ and a unit
  constant operator $\Lambda u = \langle e_0, \cdot \rangle$,
  `Optimization.ghoussoubFunctional φ Λ 0 = 1/2` whereas the formula
  $\varphi(0) - \varphi'(\Lambda 0) + (\Lambda 0)(0) = -1/2$.
- `Papers.arxiv_2202_09628.erratum_thm15_abs_coercivity`:
  on $\mathbb{R}$, for $\varphi \equiv 0$ and $\Lambda u = (-1 - u^2)\,\mathrm{id}$, the norm
  $\|\varphi(u) + (\Lambda u)(u)\| \to +\infty$ as $|u| \to \infty$, yet
  `Optimization.ghoussoubFunctional φ Λ u ≠ 0` and $-\Lambda u \notin \partial\varphi(u)$ for every
  $u \in \mathbb{R}$.
- `Papers.arxiv_2202_09628.erratum_thm12_relaxed_lower_bound_factor_half`:
  for every `EllipticHeatKernelOperator` on a nonempty closed 2D Riemannian manifold, there exist a
  constant potential $a$, a `SpectralDecomposition op a` with $\mu_m < 0$, and a smooth
  nonlinearity $f$ satisfying all hypotheses of `thm_link_PDE_relaxed_lower_bound` with the literal
  `main.tex:1091` lower bound $\mu_m z^2 \le F(x, z)$ (missing the factor $1/2$), yet
  $\Phi(u) > 0$ for an eigenfunction $u \in \mathscr{E}_{\le m}$ (refuting
  $\Phi|_{\mathscr{E}_{\le m}} \le 0$ at `main.tex:1079`).
- `Papers.arxiv_2202_09628.erratum_thm16_general_missing_sign`:
  for every `EllipticHeatKernelOperator` on `UnitAddTorus.FlatRiemannian 2`, there exist uniformly
  continuous $f, g : \mathbb{R} \to \mathbb{R}$ with polynomial growth $|f(z)| \le 1 + |z|$ and
  $|g(z)| \le C(1 + |z|)$, $a \equiv 0 \in L^\infty$ ($a \ge 0$), and $w \equiv -1 \in L^1$
  ($w \le 0$) such that `IsWeakChoquardPekarGeneralSolution op a w f g u` fails for every
  $u \in \mathscr{E}$ (refuting `main.tex:1262-1266` without sign conditions on $f, g$).

## Source correspondence

- `main.tex` (`arXiv:2202.09628v1`):
  - Section 3, Lemma 7 (`main.tex:794-815`):
    `erratum_lemma7_not_differentiable_without_continuity`.
  - Section 3.1, Theorem 9 (, `main.tex:906-918`):
    `erratum_thm9_sup_norm_not_critical_value`.
  - Section 3.2–3.3, Assumption (A), Proposition 11, Theorems 12–13
    (, , ,
    `main.tex:954-981, 1048-1101`): `erratum_assumptionA_zero_nonlinearity`.
  - Section 3.3, Theorem 13 (, `main.tex:1095-1101`):
    `erratum_thm13_missing_minus_sign`.
  - Section 4, Theorem 15 (, `main.tex:1181-1194`):
    `erratum_thm15_conjugate_sign`, `erratum_thm15_abs_coercivity`.
  - Section 3.4, Theorem 12 relaxed lower-bound remark (`main.tex:1079, 1091`):
    `erratum_thm12_relaxed_lower_bound_factor_half`.
  - Section 4, Theorem 16 general nonlinearity remark (`main.tex:1262-1266`):
    `erratum_thm16_general_missing_sign`.

## Formalization notes

See `Papers/arxiv_2202_09628/README.md` (`## Formalization Notes`) for full discussion and
repaired statements.
-/

public section

open Bundle ContinuousLinearMap Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

/-! ### Shared helpers for resolvent positivity and eigenpairs on closed Riemannian manifolds -/

section NonlinearityHelpers

private lemma primitiveF_heaviside {S : Type*} (x : S) (z : ℝ) :
    primitiveF (fun (_ : S) (r : ℝ) ↦ if 0 ≤ r then (1 : ℝ) else 0) x z = max z 0 := by
  rw [primitiveF_def]
  rcases le_total 0 z with hz | hz
  · rw [max_eq_left hz]
    have hcongr : Set.EqOn (fun r : ℝ ↦ if 0 ≤ r then (1 : ℝ) else 0) (fun _ : ℝ ↦ (1 : ℝ))
        (Set.uIcc 0 z) := by
      intro r hr
      rw [Set.uIcc_of_le hz] at hr
      simp [hr.1]
    rw [intervalIntegral.integral_congr hcongr]
    simp
  · rw [max_eq_right hz]
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
      rw [ae_iff]
      simp
    have hcongr : ∀ᵐ r ∂volume, r ∈ Set.uIoc 0 z →
        (if 0 ≤ r then (1 : ℝ) else 0) = (0 : ℝ) := by
      filter_upwards [hne] with r hr_ne hr
      rw [Set.uIoc_of_ge hz] at hr
      have hr_lt : r < 0 := lt_of_le_of_ne hr.2 hr_ne
      simp [not_le.mpr hr_lt]
    rw [intervalIntegral.integral_congr_ae hcongr]
    simp

private lemma satisfiesAssumptionA_zero {S : Type*} [TopologicalSpace S] :
    SatisfiesAssumptionA (fun (_ : S) (_ : ℝ) ↦ (0 : ℝ)) := by
  rw [satisfiesAssumptionA_def]
  refine ⟨continuous_const, fun _ ↦ differentiable_const 0, ?_,
    ⟨3, by norm_num, 0, le_rfl, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    fun ε hε ↦ ⟨1, one_pos, fun _ z _ ↦ by simp [mul_nonneg hε.le (abs_nonneg z)]⟩,
    fun _ _ ↦ by simp [primitiveF_def],
    ⟨1, one_pos, 3, by norm_num, fun _ _ _ ↦ by simp [primitiveF_def]⟩⟩
  have hderiv : (fun p : S × ℝ ↦ deriv (fun _ : ℝ ↦ (0 : ℝ)) p.2) = fun _ ↦ 0 := by
    ext p
    simp
  rw [hderiv]
  exact continuous_const

private lemma satisfiesAssumptionARepaired_cube {S : Type*} [TopologicalSpace S] :
    SatisfiesAssumptionARepaired (fun (_ : S) (z : ℝ) ↦ z ^ 3) := by
  have hderiv_eq : ∀ z : ℝ, deriv (fun r : ℝ ↦ r ^ 3) z = 3 * z ^ 2 := fun z ↦ by
    have h := hasDerivAt_pow 3 z
    simp [h.deriv]
  have hprim : ∀ (x : S) (z : ℝ), primitiveF (fun (_ : S) (r : ℝ) ↦ r ^ 3) x z = z ^ 4 / 4 := by
    intro x z
    rw [primitiveF_def, integral_pow]
    norm_num
  rw [satisfiesAssumptionARepaired_def]
  refine ⟨continuous_snd.pow 3, fun _ ↦ differentiable_id.pow 3, ?_, ?_, ?_, ?_, ?_⟩
  · have hfun : (fun p : S × ℝ ↦ deriv (fun r : ℝ ↦ r ^ 3) p.2) = fun p ↦ 3 * p.2 ^ 2 := by
      ext p
      exact hderiv_eq p.2
    rw [hfun]
    exact continuous_const.mul (continuous_snd.pow 2)
  · refine ⟨4, by norm_num, 3, by norm_num, fun _ z ↦ ?_, fun _ z ↦ ?_⟩
    · rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_pow]
      nlinarith [pow_nonneg (abs_nonneg z) 3]
    · rw [hderiv_eq z, show (4 : ℝ) - 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg z), sq_abs]
      linarith
  · intro ε hε
    refine ⟨min 1 (Real.sqrt ε), lt_min one_pos (Real.sqrt_pos.mpr hε), fun _ z hz ↦ ?_⟩
    have hsq : |z| ^ 2 ≤ ε := by
      have hz_le : |z| ≤ Real.sqrt ε := hz.trans (min_le_right _ _)
      calc |z| ^ 2 ≤ (Real.sqrt ε) ^ 2 := sq_le_sq' (by linarith [abs_nonneg z]) hz_le
        _ = ε := Real.sq_sqrt hε.le
    calc |z ^ 3| = |z| ^ 2 * |z| := by rw [abs_pow]; ring
      _ ≤ ε * |z| := mul_le_mul_of_nonneg_right hsq (abs_nonneg z)
  · intro x z
    rw [hprim x z]
    positivity
  · refine ⟨1, one_pos, 4, by norm_num, ⟨1 / 4, by norm_num, fun x ↦ ?_⟩, fun x z _ ↦ ?_⟩
    · rw [hprim x 1, hprim x (-1)]
      norm_num
    · rw [hprim x z]
      linarith [show z * z ^ 3 = z ^ 4 by ring]

end NonlinearityHelpers

section ManifoldErrata

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private lemma const_one_toLp_ne_zero [Nonempty S] :
    (memLp_const (μ := TauCeti.riemannianVolume I S) (p := 2) (1 : ℝ)).toLp
        (fun _ : S ↦ (1 : ℝ)) ≠ 0 := by
  set μ := TauCeti.riemannianVolume I S
  intro hzero
  have h1 : ((memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ : S ↦ (1 : ℝ)) : S → ℝ) =ᵐ[μ]
      (fun _ : S ↦ (1 : ℝ)) := MemLp.coeFn_toLp _
  have h0 : ((memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ : S ↦ (1 : ℝ)) : S → ℝ) =ᵐ[μ]
      (fun _ : S ↦ (0 : ℝ)) := hzero ▸ Lp.coeFn_zero ℝ 2 μ
  have hae : ∀ᵐ _ ∂μ, (1 : ℝ) = (0 : ℝ) := h1.symm.trans h0
  have huniv : μ Set.univ = 0 := by
    have hset : (Set.ofPred fun _ : S ↦ ¬((1 : ℝ) = (0 : ℝ))) = Set.univ := by
      ext
      simp
    rwa [ae_iff, hset] at hae
  have hpos : 0 < TauCeti.riemannianTotalVolume I S := TauCeti.riemannianTotalVolume_pos
  rw [TauCeti.riemannianTotalVolume_def, Measure.real_def, huniv] at hpos
  simp at hpos

private lemma exists_nonneg_resolvent_witness [Nonempty S] (op : EllipticHeatKernelOperator I S) :
    ∃ u₁ : op.Energy, u₁ ≠ 0 ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume I S), 0 ≤ op.toL2 u₁ x) ∧
      ∫ x, op.toL2 u₁ x ∂(TauCeti.riemannianVolume I S) = ‖u₁‖ ^ 2 := by
  set μ := TauCeti.riemannianVolume I S
  let c₁ : Lp ℝ 2 μ := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ : S ↦ (1 : ℝ))
  let u₁ : op.Energy := op.resolvent 0 le_rfl c₁
  have hc₁_ae : (c₁ : S → ℝ) =ᵐ[μ] (fun _ : S ↦ (1 : ℝ)) := MemLp.coeFn_toLp _
  have hc₁_ne : c₁ ≠ 0 := const_one_toLp_ne_zero (I := I) (S := S)
  have hu₁_ne : u₁ ≠ 0 := by
    intro hu₁_zero
    have horth : ∀ v : op.Energy, ⟪c₁, op.toL2 v⟫_ℝ = 0 := fun v ↦ by
      have h := op.resolvent_inner_eq 0 le_rfl c₁ v
      change ⟪u₁, v⟫_ℝ + 0 * ⟪op.toL2 u₁, op.toL2 v⟫_ℝ = ⟪c₁, op.toL2 v⟫_ℝ at h
      simpa [hu₁_zero] using h.symm
    have hvanish : ∀ y : Lp ℝ 2 μ, ⟪c₁, y⟫_ℝ = 0 := by
      intro y
      have hcont : Continuous (fun w : Lp ℝ 2 μ ↦ ⟪c₁, w⟫_ℝ) :=
        continuous_const.inner continuous_id
      exact congrFun (op.toL2_denseRange.equalizer hcont continuous_const (funext horth)) y
    have hnorm : ‖c₁‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      exact hvanish c₁
    exact hc₁_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  have hu₁_nonneg : ∀ᵐ x ∂μ, 0 ≤ op.toL2 u₁ x := by
    refine op.resolvent_nonneg_ae 0 le_rfl c₁ ?_
    filter_upwards [hc₁_ae] with x hx
    linarith
  have hu₁_int : ∫ x, op.toL2 u₁ x ∂μ = ‖u₁‖ ^ 2 := by
    have hinner := op.resolvent_inner_eq 0 le_rfl c₁ u₁
    change ⟪u₁, u₁⟫_ℝ + 0 * ⟪op.toL2 u₁, op.toL2 u₁⟫_ℝ = ⟪c₁, op.toL2 u₁⟫_ℝ at hinner
    simp only [zero_mul, add_zero, real_inner_self_eq_norm_sq] at hinner
    rw [hinner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hc₁_ae] with x hx
    simp [RCLike.inner_apply, hx]
  exact ⟨u₁, hu₁_ne, hu₁_nonneg, hu₁_int⟩

/-! ### Erratum 1: Lemma 7 (`main.tex:809-815`) -/

/-- **Erratum 1 (Lemma 7, `main.tex:794-815`)**: for every `EllipticHeatKernelOperator` on a
nonempty closed Riemannian manifold, the step function $f(x, z) = \mathbf{1}_{z \ge 0}$ satisfies
$f(x, \cdot) \in L^1_{\mathrm{loc}}(\mathbb{R})$ and the linear growth bound
$|f(x, z)| \le 1 + |z|^1$, and $a \equiv 0 \in L^2(\mathcal{S})$, yet the energy functional
`energyFunctional op 0 f` is not Fréchet differentiable at $0$ (hence not $C^1$). -/
theorem erratum_lemma7_not_differentiable_without_continuity
    [Nonempty S] (op : EllipticHeatKernelOperator I S) :
    let a : S → ℝ := 0
    let f : S → ℝ → ℝ := fun _ z ↦ if 0 ≤ z then 1 else 0
    MemLp a 2 (TauCeti.riemannianVolume I S) ∧
    (∀ x : S, LocallyIntegrable (f x) volume) ∧
    (∀ (x : S) (z : ℝ), |f x z| ≤ 1 + |z| ^ (1 : ℝ)) ∧
    ¬ DifferentiableAt ℝ (energyFunctional op a f) 0 ∧
    ¬ ContDiff ℝ 1 (energyFunctional op a f) := by
  intro a f
  set μ := TauCeti.riemannianVolume I S
  have ha : MemLp a 2 μ := MemLp.zero
  have hloc : ∀ x : S, LocallyIntegrable (f x) volume := fun _ ↦ by
    have hfun : (fun z : ℝ ↦ if 0 ≤ z then (1 : ℝ) else 0) =
        Set.indicator (Set.Ici (0 : ℝ)) (fun _ ↦ (1 : ℝ)) := by
      ext z
      simp [Set.indicator]
    change LocallyIntegrable (fun z : ℝ ↦ if 0 ≤ z then (1 : ℝ) else 0) volume
    rw [hfun]
    exact (locallyIntegrable_const (1 : ℝ)).indicator measurableSet_Ici
  have hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ 1 + |z| ^ (1 : ℝ) := fun _ z ↦ by
    rw [Real.rpow_one]
    dsimp only [f]
    split_ifs
    · simp [abs_nonneg]
    · simp only [abs_zero]
      linarith [abs_nonneg z]
  have hnot_diff : ¬ DifferentiableAt ℝ (energyFunctional op a f) 0 := by
    intro hdiff
    obtain ⟨u₁, hu₁_ne, hu₁_nonneg, hu₁_int⟩ := exists_nonneg_resolvent_witness op
    let g : ℝ → ℝ := fun t ↦ energyFunctional op a f (t • u₁)
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have hray : DifferentiableAt ℝ (fun t : ℝ ↦ t • u₁) 0 :=
        differentiableAt_id.smul_const u₁
      have hdiff' : DifferentiableAt ℝ (energyFunctional op a f) ((fun t : ℝ ↦ t • u₁) 0) := by
        simpa using hdiff
      exact hdiff'.comp (0 : ℝ) hray
    have hg_nonneg : ∀ t : ℝ, 0 ≤ t →
        g t = (1 / 2 : ℝ) * t ^ 2 * ‖u₁‖ ^ 2 - t * ‖u₁‖ ^ 2 := fun t ht ↦ by
      dsimp only [g]
      rw [energyFunctional_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hae : (fun x : S ↦ (1 / 2 : ℝ) * a x * (op.toL2 (t • u₁) x) ^ 2 -
            primitiveF f x (op.toL2 (t • u₁) x)) =ᵐ[μ]
          (fun x : S ↦ -(t * op.toL2 u₁ x)) := by
        filter_upwards [op.toL2.map_smul t u₁ ▸ Lp.coeFn_smul t (op.toL2 u₁), hu₁_nonneg]
          with x hsmul hx_nn
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul
        dsimp only [a, f]
        rw [hsmul, primitiveF_heaviside, max_eq_left (mul_nonneg ht hx_nn)]
        simp
      rw [integral_congr_ae hae, integral_neg, integral_const_mul, hu₁_int]
      ring
    have hg_nonpos : ∀ t : ℝ, t ≤ 0 → g t = (1 / 2 : ℝ) * t ^ 2 * ‖u₁‖ ^ 2 := fun t ht ↦ by
      dsimp only [g]
      rw [energyFunctional_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hae : (fun x : S ↦ (1 / 2 : ℝ) * a x * (op.toL2 (t • u₁) x) ^ 2 -
            primitiveF f x (op.toL2 (t • u₁) x)) =ᵐ[μ] (fun _ : S ↦ (0 : ℝ)) := by
        filter_upwards [op.toL2.map_smul t u₁ ▸ Lp.coeFn_smul t (op.toL2 u₁), hu₁_nonneg]
          with x hsmul hx_nn
        simp only [Pi.smul_apply, smul_eq_mul] at hsmul
        dsimp only [a, f]
        rw [hsmul, primitiveF_heaviside, max_eq_right (mul_nonpos_of_nonpos_of_nonneg ht hx_nn)]
        simp
      rw [integral_congr_ae hae, integral_zero]
      ring
    have hright : HasDerivWithinAt g (-(‖u₁‖ ^ 2)) (Set.Ici (0 : ℝ)) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 * ‖u₁‖ ^ 2 - t * ‖u₁‖ ^ 2)
          (-(‖u₁‖ ^ 2)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 * ‖u₁‖ ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const (‖u₁‖ ^ 2)
        have h2 : HasDerivAt (fun t : ℝ ↦ t * ‖u₁‖ ^ 2) (‖u₁‖ ^ 2) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const (‖u₁‖ ^ 2)
        have hsub := h1.sub h2
        rw [zero_sub] at hsub
        exact hsub
      exact hpoly.hasDerivWithinAt.congr (fun t ht ↦ hg_nonneg t ht) (hg_nonneg 0 le_rfl)
    have hleft : HasDerivWithinAt g 0 (Set.Iic (0 : ℝ)) 0 := by
      have hpoly : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 * ‖u₁‖ ^ 2) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const (‖u₁‖ ^ 2)
      exact hpoly.hasDerivWithinAt.congr (fun t ht ↦ hg_nonpos t ht) (hg_nonpos 0 le_rfl)
    have h1 : deriv g 0 = -(‖u₁‖ ^ 2) :=
      (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici 0))
    have h2 : deriv g 0 = 0 :=
      (hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hleft.derivWithin (uniqueDiffWithinAt_Iic 0))
    have hnorm_zero : ‖u₁‖ ^ 2 = 0 := by linarith
    exact hu₁_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero))
  have hnot_c1 : ¬ ContDiff ℝ 1 (energyFunctional op a f) := fun hc1 ↦
    hnot_diff ((hc1.differentiable one_ne_zero) 0)
  exact ⟨ha, hloc, hgrow, hnot_diff, hnot_c1⟩

/-! ### Erratum 3: Literal Assumption (A) (`main.tex:954-966`) -/

private lemma exists_eigenpair_of_operator [Nonempty S] (op : EllipticHeatKernelOperator I S) :
    ∃ (e₀ : op.Energy) (μ₀ : ℝ),
      e₀ ≠ 0 ∧ ∀ v : op.Energy, ⟪e₀, v⟫_ℝ = μ₀ * ⟪op.toL2 e₀, op.toL2 v⟫_ℝ := by
  let T : op.Energy →L[ℝ] op.Energy := (op.resolvent 0 le_rfl).comp op.toL2
  have hT_comp : IsCompactOperator T :=
    op.toL2_compact.clm_comp (op.resolvent 0 le_rfl)
  have hT_symm : (T : op.Energy →ₗ[ℝ] op.Energy).IsSymmetric := by
    intro u v
    change ⟪op.resolvent 0 le_rfl (op.toL2 u), v⟫_ℝ = ⟪u, op.resolvent 0 le_rfl (op.toL2 v)⟫_ℝ
    have hu := op.resolvent_inner_eq 0 le_rfl (op.toL2 u) v
    have hv := op.resolvent_inner_eq 0 le_rfl (op.toL2 v) u
    simp only [zero_mul, add_zero] at hu hv
    rw [hu, real_inner_comm (op.toL2 v) (op.toL2 u), ← hv, real_inner_comm]
  have hT_ne : T ≠ 0 := by
    intro hT0
    obtain ⟨u₁, hu₁_ne, -, -⟩ := exists_nonneg_resolvent_witness op
    have hinner := op.resolvent_inner_eq 0 le_rfl (op.toL2 u₁) u₁
    simp only [zero_mul, add_zero] at hinner
    have hTu₁ : T u₁ = 0 := by simp [hT0]
    change op.resolvent 0 le_rfl (op.toL2 u₁) = 0 at hTu₁
    rw [hTu₁, inner_zero_left, real_inner_self_eq_norm_sq] at hinner
    have htoL2_zero : op.toL2 u₁ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hinner.symm)
    exact hu₁_ne (op.toL2_injective (htoL2_zero.trans (map_zero op.toL2).symm))
  have hex_ev : ∃ lam : ℝ, Module.End.HasEigenvalue (T : Module.End ℝ op.Energy) lam ∧ lam ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT_ne ((T.eq_zero_of_forall_hasEigenvalue_eq_zero hT_comp hT_symm).mp hall)
  obtain ⟨lam, hlam_ev, hlam_ne⟩ := hex_ev
  obtain ⟨e₀, he₀_mem, he₀_ne⟩ := hlam_ev.exists_hasEigenvector
  have hTe₀ : T e₀ = lam • e₀ := (Module.End.mem_eigenspace_iff).mp he₀_mem
  refine ⟨e₀, lam⁻¹, he₀_ne, fun v ↦ ?_⟩
  have hinner := op.resolvent_inner_eq 0 le_rfl (op.toL2 e₀) v
  simp only [zero_mul, add_zero] at hinner
  change ⟪T e₀, v⟫_ℝ = ⟪op.toL2 e₀, op.toL2 v⟫_ℝ at hinner
  rw [hTe₀, inner_smul_left, conj_trivial] at hinner
  rw [← hinner, ← mul_assoc, inv_mul_cancel₀ hlam_ne, one_mul]

/-- **Erratum 3 (Literal Assumption (A), `main.tex:954-966`)**: for every
`EllipticHeatKernelOperator` on a nonempty closed Riemannian manifold, the identically zero
nonlinearity $f_0 \equiv 0$ satisfies literal `SatisfiesAssumptionA` and oddness, yet:
1. the superquadratic lower bound `\eqref{EqInequalityF}` fails for $F \equiv 0$,
2. there exists a constant potential $a_{\mathrm{res}} \in L^2(\mathcal{S})$ for which
   `energyFunctional op a_res f₀` fails the Palais--Smale condition $(\mathrm{PS})_0$
   (refuting Proposition 11),
3. for $a_0 \equiv c \in L^2(\mathcal{S})$, the only weak solution of $-H u + a_0 u = f_0(\cdot, u)$
   is $u = 0$ (refuting Theorem 12), and
4. consequently no sequence of weak solutions has energy diverging to $+\infty$ (refuting
   Theorem 13). -/
theorem erratum_assumptionA_zero_nonlinearity
    [Nonempty S] (op : EllipticHeatKernelOperator I S) :
    let f₀ : S → ℝ → ℝ := fun _ _ ↦ 0
    let a₀ : S → ℝ := fun _ ↦ op.shift
    SatisfiesAssumptionA f₀ ∧
    (∀ (x : S) (z : ℝ), f₀ x (-z) = -f₀ x z) ∧
    (¬ ∃ (γ c₁ c₂ : ℝ), 2 < γ ∧ 0 < c₁ ∧
      ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f₀ x z) ∧
    (∃ a_res : S → ℝ, MemLp a_res 2 (TauCeti.riemannianVolume I S) ∧
      ¬ TauCeti.IsPalaisSmaleAt (energyFunctional op a_res f₀) 0) ∧
    MemLp a₀ 2 (TauCeti.riemannianVolume I S) ∧
    (∀ u : op.Energy, IsWeakSolutionUnshifted op a₀ f₀ u → u = 0) ∧
    ¬ ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolutionUnshifted op a₀ f₀ (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op (fun x ↦ a₀ x - op.shift) f₀ (u n)) atTop atTop := by
  intro f₀ a₀
  set μ := TauCeti.riemannianVolume I S
  have hA : SatisfiesAssumptionA f₀ := satisfiesAssumptionA_zero
  have hodd : ∀ (x : S) (z : ℝ), f₀ x (-z) = -f₀ x z := fun _ _ ↦ by simp [f₀]
  have hno_lb : ¬ ∃ (γ c₁ c₂ : ℝ), 2 < γ ∧ 0 < c₁ ∧
      ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f₀ x z := by
    rintro ⟨γ, c₁, c₂, hγ, hc₁, hbound⟩
    obtain ⟨x₀⟩ := ‹Nonempty S›
    let z : ℝ := max 1 (c₂ / c₁ + 1)
    have hz1 : 1 ≤ z := le_max_left 1 _
    have hz_nonneg : 0 ≤ z := zero_le_one.trans hz1
    have hpow : z ≤ |z| ^ γ := by
      rw [abs_of_nonneg hz_nonneg]
      calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
        _ ≤ z ^ γ := Real.rpow_le_rpow_of_exponent_le hz1 (by linarith)
    have hle := hbound x₀ z
    simp only [f₀, primitiveF_def, intervalIntegral.integral_zero] at hle
    have hcz : c₁ * z ≤ c₂ := by nlinarith [mul_le_mul_of_nonneg_left hpow hc₁.le]
    have hdiv : z ≤ c₂ / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
    linarith [le_max_right (1 : ℝ) (c₂ / c₁ + 1)]
  have hf₀_cont : Continuous (Function.uncurry f₀) := continuous_const
  have hf₀_grow : ∀ (x : S) (z : ℝ), |f₀ x z| ≤ 0 * (1 + |z| ^ (0 : ℝ)) := fun _ _ ↦ by simp [f₀]
  have hnot_ps : ∃ a_res : S → ℝ, MemLp a_res 2 μ ∧
      ¬ TauCeti.IsPalaisSmaleAt (energyFunctional op a_res f₀) 0 := by
    obtain ⟨e₀, μ₀, he₀_ne, he₀_eq⟩ := exists_eigenpair_of_operator op
    let a_res : S → ℝ := fun _ ↦ -μ₀
    have ha_res : MemLp a_res 2 μ := memLp_const (-μ₀)
    have hseq_val : ∀ n : ℕ, energyFunctional op a_res f₀ ((n : ℝ) • e₀) = 0 := fun n ↦ by
      rw [energyFunctional_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hae : (fun x : S ↦ (1 / 2 : ℝ) * a_res x * (op.toL2 ((n : ℝ) • e₀) x) ^ 2 -
            primitiveF f₀ x (op.toL2 ((n : ℝ) • e₀) x)) =ᵐ[μ]
          (fun x : S ↦ ((1 / 2 : ℝ) * (n : ℝ) ^ 2 * (-μ₀)) *
            ⟪op.toL2 e₀ x, op.toL2 e₀ x⟫_ℝ) := by
        filter_upwards [op.toL2.map_smul (n : ℝ) e₀ ▸ Lp.coeFn_smul (n : ℝ) (op.toL2 e₀)]
          with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        simp only [a_res, f₀, primitiveF_def, intervalIntegral.integral_zero, sub_zero, hx,
          RCLike.inner_apply, conj_trivial]
        ring
      rw [integral_congr_ae hae, integral_const_mul, ← L2.inner_def]
      have hself := he₀_eq e₀
      rw [real_inner_self_eq_norm_sq] at hself
      rw [hself]
      ring
    have hseq_deriv : ∀ n : ℕ, fderiv ℝ (energyFunctional op a_res f₀) ((n : ℝ) • e₀) = 0 := by
      intro n
      ext v
      rw [fderiv_energyFunctional_apply op (by norm_num : (1 : ℝ≥0∞) < 2) ha_res hf₀_cont le_rfl
        hf₀_grow ((n : ℝ) • e₀) v, zero_apply]
      have hae : (fun x : S ↦ a_res x * op.toL2 ((n : ℝ) • e₀) x * op.toL2 v x -
            f₀ x (op.toL2 ((n : ℝ) • e₀) x) * op.toL2 v x) =ᵐ[μ]
          (fun x : S ↦ (-(μ₀ * (n : ℝ))) * ⟪op.toL2 e₀ x, op.toL2 v x⟫_ℝ) := by
        filter_upwards [op.toL2.map_smul (n : ℝ) e₀ ▸ Lp.coeFn_smul (n : ℝ) (op.toL2 e₀)]
          with x hx
        simp only [Pi.smul_apply, smul_eq_mul] at hx
        simp only [a_res, f₀, zero_mul, sub_zero, hx, RCLike.inner_apply, conj_trivial]
        ring
      rw [integral_congr_ae hae, integral_const_mul, ← L2.inner_def, inner_smul_left, conj_trivial,
        he₀_eq v]
      ring
    have hps_seq : TauCeti.IsPalaisSmaleSeqAt (energyFunctional op a_res f₀) 0
        (fun n : ℕ ↦ (n : ℝ) • e₀) := by
      rw [TauCeti.isPalaisSmaleSeqAt_iff]
      constructor
      · have hfun : energyFunctional op a_res f₀ ∘ (fun n : ℕ ↦ (n : ℝ) • e₀) = fun _ ↦ 0 :=
          funext hseq_val
        rw [hfun]
        exact tendsto_const_nhds
      · simp_rw [hseq_deriv, norm_zero]
        exact tendsto_const_nhds
    refine ⟨a_res, ha_res, fun hps ↦ ?_⟩
    obtain ⟨x₀, σ, hσ, hconv⟩ := (TauCeti.isPalaisSmaleAt_iff.mp hps) _ hps_seq
    have hnorm_conv : Tendsto (fun n : ℕ ↦ ‖(σ n : ℝ) • e₀‖) atTop (𝓝 ‖x₀‖) := hconv.norm
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hnorm_conv) 1 one_pos
    have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((‖x₀‖ + 1) / ‖e₀‖)
    let N : ℕ := max N₀ N₁
    have hdist := hN₀ N (le_max_left N₀ N₁)
    rw [Real.dist_eq, abs_lt, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      at hdist
    have hle_cast : (N₁ : ℝ) ≤ (σ N : ℝ) := by
      exact_mod_cast (le_max_right N₀ N₁).trans (hσ.id_le N)
    have hgt : ‖x₀‖ + 1 < (N₁ : ℝ) * ‖e₀‖ := (div_lt_iff₀ he₀_pos).mp hN₁
    nlinarith [mul_le_mul_of_nonneg_right hle_cast he₀_pos.le]
  have ha₀ : MemLp a₀ 2 μ := memLp_const op.shift
  have htriv : ∀ u : op.Energy, IsWeakSolutionUnshifted op a₀ f₀ u → u = 0 := by
    intro u hu
    rw [isWeakSolutionUnshifted_iff] at hu
    have hshift : (fun x : S ↦ a₀ x - op.shift) = 0 := by
      ext x
      simp [a₀]
    rw [hshift] at hu
    have htest := (isWeakSolution_iff_forall_eq_zero op (by norm_num : (1 : ℝ≥0∞) < 2) MemLp.zero
      hf₀_cont le_rfl hf₀_grow u).mp hu u
    simp only [Pi.zero_apply, zero_mul, f₀, sub_self, integral_zero, add_zero,
      real_inner_self_eq_norm_sq] at htest
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp htest)
  have hno_div : ¬ ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolutionUnshifted op a₀ f₀ (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op (fun x ↦ a₀ x - op.shift) f₀ (u n)) atTop atTop := by
    rintro ⟨u, hu, hdiv⟩
    have hconst : (fun n ↦ energyFunctional op (fun x ↦ a₀ x - op.shift) f₀ (u n)) = fun _ ↦ 0 := by
      ext n
      rw [htriv (u n) (hu n), energyFunctional_def]
      simp [a₀, f₀, primitiveF_def]
    rw [hconst] at hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hdiv) 1)
    linarith [hN N le_rfl]
  exact ⟨hA, hodd, hno_lb, hnot_ps, ha₀, htriv, hno_div⟩

/-! ### Erratum 4: Theorem 13 sign error (`main.tex:1098`, `H u = a u + f(·, u)`) -/

/-- **Erratum 4 (Theorem 13 sign error, `main.tex:1098`)**: for every `EllipticHeatKernelOperator`,
the odd cubic nonlinearity $f(x, z) = z^3$ satisfies `SatisfiesAssumptionARepaired` and
$a \equiv c \in L^2(\mathcal{S})$, yet the displayed equation $H u = a u + f(\cdot, u)$
(which for $a = c$ reads $-H_c u = -u^3$) has only the trivial weak solution $u = 0$, and hence
admits no sequence of weak solutions with diverging energy. -/
theorem erratum_thm13_missing_minus_sign (op : EllipticHeatKernelOperator I S) :
    let f : S → ℝ → ℝ := fun _ z ↦ z ^ 3
    let a : S → ℝ := fun _ ↦ op.shift
    SatisfiesAssumptionARepaired f ∧
    (∀ (x : S) (z : ℝ), f x (-z) = -f x z) ∧
    MemLp a 2 (TauCeti.riemannianVolume I S) ∧
    (∀ u : op.Energy, IsWeakSolution op 0 (fun x z ↦ -f x z) u → u = 0) ∧
    (∀ u : op.Energy, IsWeakSolutionUnshifted op a (fun x z ↦ -f x z) u → u = 0) ∧
    ¬ ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolutionUnshifted op a (fun x z ↦ -f x z) (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op (fun x ↦ a x - op.shift) f (u n)) atTop atTop := by
  intro f a
  set μ := TauCeti.riemannianVolume I S
  have hrep : SatisfiesAssumptionARepaired f := satisfiesAssumptionARepaired_cube
  have hodd : ∀ (x : S) (z : ℝ), f x (-z) = -f x z := fun _ z ↦ by dsimp only [f]; ring
  have ha : MemLp a 2 μ := memLp_const op.shift
  have hneg_cont : Continuous (Function.uncurry (fun (x : S) (z : ℝ) ↦ -f x z)) :=
    (continuous_snd.pow 3).neg
  have hneg_grow : ∀ (x : S) (z : ℝ), |-f x z| ≤ 1 * (1 + |z| ^ (3 : ℝ)) := fun _ z ↦ by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, abs_neg, abs_pow]
    linarith [pow_nonneg (abs_nonneg z) 3]
  have htriv_shifted : ∀ u : op.Energy, IsWeakSolution op 0 (fun x z ↦ -f x z) u → u = 0 := by
    intro u hu
    have htest := (isWeakSolution_iff_forall_eq_zero op (by norm_num : (1 : ℝ≥0∞) < 2) MemLp.zero
      hneg_cont (by norm_num : (0 : ℝ) ≤ 3) hneg_grow u).mp hu u
    have hfun : (fun x : S ↦ (0 : S → ℝ) x * op.toL2 u x * op.toL2 u x -
        (-f x (op.toL2 u x)) * op.toL2 u x) = fun x : S ↦ (op.toL2 u x) ^ 4 := by
      ext x
      dsimp only [f]
      simp only [Pi.zero_apply, zero_mul, neg_mul, sub_neg_eq_add, zero_add]
      ring
    rw [hfun, real_inner_self_eq_norm_sq] at htest
    have hint_nn : 0 ≤ ∫ x, (op.toL2 u x) ^ 4 ∂μ :=
      integral_nonneg fun x ↦ by positivity
    have hnorm_sq : ‖u‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖u‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
  have htriv_unshifted : ∀ u : op.Energy,
      IsWeakSolutionUnshifted op a (fun x z ↦ -f x z) u → u = 0 := by
    intro u hu
    rw [isWeakSolutionUnshifted_iff] at hu
    have hshift : (fun x : S ↦ a x - op.shift) = 0 := by
      ext x
      simp [a]
    rw [hshift] at hu
    exact htriv_shifted u hu
  have hno_div : ¬ ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolutionUnshifted op a (fun x z ↦ -f x z) (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op (fun x ↦ a x - op.shift) f (u n)) atTop atTop := by
    rintro ⟨u, hu, hdiv⟩
    have hconst : (fun n ↦ energyFunctional op (fun x ↦ a x - op.shift) f (u n)) = fun _ ↦ 0 := by
      ext n
      rw [htriv_unshifted (u n) (hu n), energyFunctional_def]
      have hae : (fun x : S ↦ (1 / 2 : ℝ) * (a x - op.shift) * (op.toL2 0 x) ^ 2 -
            primitiveF f x (op.toL2 0 x)) =ᵐ[μ] (fun _ : S ↦ (0 : ℝ)) := by
        filter_upwards [map_zero op.toL2 ▸ Lp.coeFn_zero ℝ 2 μ] with x hx
        rw [hx]
        simp [a]
      rw [integral_congr_ae hae, integral_zero]
      simp
    rw [hconst] at hdiv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp hdiv) 1)
    linarith [hN N le_rfl]
  exact ⟨hrep, hodd, ha, htriv_shifted, htriv_unshifted, hno_div⟩

end ManifoldErrata

/-! ### Erratum 2: Theorem 9 (, `main.tex:913`) -/

section LinkingErratum

private lemma isCompl_span_fin_two :
    IsCompl (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro x ⟨hxY, hxZ⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxY
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxZ
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
    have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    rw [h10, h00, mul_zero, mul_one] at h0
    simp [← h0]
  · rw [eq_top_iff]
    rintro x -
    have hdecomp : x = x 0 • e₀ + x 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e₀)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e₁)))

/-- **Erratum 2 (Theorem 9, , `main.tex:906-918`)**: on the real Hilbert space
`EuclideanSpace ℝ (Fin 2)` with orthogonal splitting $Y = \mathbb{R} e_0$, $Z = \mathbb{R} e_1$,
$y_0 = e_1$, and radii $r_1 = 1 < r_2 = 2$, the shifted quartic saddle functional
$\varphi(x_0, x_1) = -\frac{1}{2} x_0^2 + x_1^2 - \frac{1}{4}(x_0^2 + x_1^2)^2 - 2$ is $C^1$,
satisfies the global Palais--Smale condition, and strictly separates $\partial\mathcal{B}_2$ below
$S_1 \cap Z$. Yet the absolute-value minimax level
$b_{\mathrm{abs}} = \inf_{\rho \in \Gamma} \|\varphi \circ \rho\|_\infty$ satisfies
$b_{\mathrm{abs}} \ge 8$ while $\varphi \le -1$ everywhere, so $b_{\mathrm{abs}}$ is not a critical
value of $\varphi$; by contrast, the signed level `CalculusOfVariations.linkingMinimaxLevel` is
attained at a critical point of $\varphi$. -/
theorem erratum_thm9_sup_norm_not_critical_value :
    ∃ (Y Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (y₀ : EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCompl Y Z ∧
      IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ y ∈ Y, ∀ z ∈ Z, ⟪y, z⟫_ℝ = 0) ∧
      y₀ ∈ Z ∧ ‖y₀‖ = 1 ∧
      ContDiff ℝ 1 φ ∧
      TauCeti.IsPalaisSmale φ ∧
      sSup (φ '' CalculusOfVariations.linkingHalfBallBoundary Y y₀ 2) <
        sInf (φ '' {z ∈ Z | ‖z‖ = 1}) ∧
      let b_abs : ℝ :=
        sInf ((fun ρ : C(CalculusOfVariations.linkingHalfBall Y y₀ 2,
              EuclideanSpace ℝ (Fin 2)) ↦
            ⨆ u : CalculusOfVariations.linkingHalfBall Y y₀ 2, |φ (ρ u)|) ''
          CalculusOfVariations.linkingAdmissibleSet Y y₀ 2)
      (8 : ℝ) ≤ b_abs ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), φ u ≤ -1) ∧
      (¬ ∃ u : EuclideanSpace ℝ (Fin 2), fderiv ℝ φ u = 0 ∧ φ u = b_abs) ∧
      (∃ u : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ φ u = 0 ∧ φ u = CalculusOfVariations.linkingMinimaxLevel φ Y y₀ 2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -(1 / 2) * (x 0) ^ 2 + (x 1) ^ 2 - (1 / 4) * ((x 0) ^ 2 + (x 1) ^ 2) ^ 2 - 2
  have hcompl : IsCompl Y Z := isCompl_span_fin_two
  have hZ_closed : IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) := Z.isClosed_of_finiteDimensional
  have hortho : ∀ y ∈ Y, ∀ z ∈ Z, ⟪y, z⟫_ℝ = 0 := by
    intro y hy z hz
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left]
    simp [e₁]
  have he₁_mem : e₁ ∈ Z := Submodule.subset_span (mem_singleton e₁)
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hφ_c1 : ContDiff ℝ 1 φ := by
    have hφ_eq : φ = fun x ↦
        -(1 / 2) * (c₀ x) ^ 2 + (c₁ x) ^ 2 - (1 / 4) * ((c₀ x) ^ 2 + (c₁ x) ^ 2) ^ 2 - 2 := rfl
    rw [hφ_eq]
    exact (((contDiff_const.mul (c₀.contDiff.pow 2)).add (c₁.contDiff.pow 2)).sub
      (contDiff_const.mul (((c₀.contDiff.pow 2).add (c₁.contDiff.pow 2)).pow 2))).sub
      contDiff_const
  have hps : TauCeti.IsPalaisSmale φ := by
    rw [← TauCeti.isPalaisSmale_neg]
    refine TauCeti.isPalaisSmale_of_bounded_sublevels fun c ↦ ⟨max 3 (Real.sqrt (max c 0)), ?_⟩
    intro x hx
    have hle : (1 / 4 : ℝ) * (‖x‖ ^ 2) ^ 2 - ‖x‖ ^ 2 + 2 ≤ c := by
      dsimp only [φ] at hx
      rw [hnorm_sq x]
      nlinarith [sq_nonneg (x 0)]
    by_cases h3 : ‖x‖ ≤ 3
    · exact h3.trans (le_max_left _ _)
    · push Not at h3
      have hsq_ge : 9 ≤ ‖x‖ ^ 2 := by nlinarith
      have hsq_le : ‖x‖ ^ 2 ≤ max c 0 := by nlinarith [le_max_left c 0]
      have hsqrt : ‖x‖ ≤ Real.sqrt (max c 0) := by
        rw [← Real.sqrt_sq (norm_nonneg x)]
        exact Real.sqrt_le_sqrt hsq_le
      exact hsqrt.trans (le_max_right _ _)
  have hbdry : ∀ u ∈ CalculusOfVariations.linkingHalfBallBoundary Y e₁ 2, φ u ≤ -2 := by
    intro u hu
    rw [CalculusOfVariations.mem_linkingHalfBallBoundary_iff] at hu
    rcases hu with ⟨y, hy, t, -, rfl, ⟨rfl, -⟩ | hnorm⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hu0 : (a • e₀ + (0 : ℝ) • e₁) 0 = a := by simp [e₀, e₁]
      have hu1 : (a • e₀ + (0 : ℝ) • e₁) 1 = 0 := by simp [e₀, e₁]
      dsimp only [φ]
      rw [hu0, hu1]
      nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
    · have hsq : ((y + t • e₁) 0) ^ 2 + ((y + t • e₁) 1) ^ 2 = 4 := by
        rw [← hnorm_sq, hnorm]
        norm_num
      dsimp only [φ]
      rw [hsq]
      nlinarith [sq_nonneg ((y + t • e₁) 0)]
  have hsphere : ∀ z ∈ Z, ‖z‖ = 1 → φ z = -(5 / 4 : ℝ) := by
    intro z hz hznorm
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hz0 : (b • e₁) 0 = 0 := by simp [e₁]
    have hz1 : (b • e₁) 1 = b := by simp [e₁]
    have hsq : b ^ 2 = 1 := by
      have h := hnorm_sq (b • e₁)
      rw [hznorm, hz0, hz1] at h
      linarith
    dsimp only [φ]
    rw [hz0, hz1, hsq]
    norm_num
  have hsep_sup_inf :
      sSup (φ '' CalculusOfVariations.linkingHalfBallBoundary Y e₁ 2) <
        sInf (φ '' {z ∈ Z | ‖z‖ = 1}) := by
    have hbdry_ne : (φ '' CalculusOfVariations.linkingHalfBallBoundary Y e₁ 2).Nonempty :=
      (CalculusOfVariations.linkingHalfBallBoundary_nonempty (by norm_num)).image φ
    have hsup_le : sSup (φ '' CalculusOfVariations.linkingHalfBallBoundary Y e₁ 2) ≤ -2 := by
      refine csSup_le hbdry_ne ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hbdry u hu
    have hsph_ne : (φ '' {z ∈ Z | ‖z‖ = 1}).Nonempty :=
      ⟨φ e₁, e₁, ⟨he₁_mem, he₁_norm⟩, rfl⟩
    have hle_inf : -(5 / 4 : ℝ) ≤ sInf (φ '' {z ∈ Z | ‖z‖ = 1}) := by
      refine le_csInf hsph_ne ?_
      rintro _ ⟨z, ⟨hz, hznorm⟩, rfl⟩
      exact (hsphere z hz hznorm).ge
    linarith
  have hupper : ∀ u : EuclideanSpace ℝ (Fin 2), φ u ≤ -1 := fun u ↦ by
    dsimp only [φ]
    nlinarith [sq_nonneg (u 0), sq_nonneg ((u 1) ^ 2 - 2), sq_nonneg (u 1)]
  let b_abs : ℝ :=
    sInf ((fun ρ : C(CalculusOfVariations.linkingHalfBall Y e₁ 2, EuclideanSpace ℝ (Fin 2)) ↦
        ⨆ u : CalculusOfVariations.linkingHalfBall Y e₁ 2, |φ (ρ u)|) ''
      CalculusOfVariations.linkingAdmissibleSet Y e₁ 2)
  have hb_ge : (8 : ℝ) ≤ b_abs := by
    have hne : ((fun ρ : C(CalculusOfVariations.linkingHalfBall Y e₁ 2,
          EuclideanSpace ℝ (Fin 2)) ↦
        ⨆ u : CalculusOfVariations.linkingHalfBall Y e₁ 2, |φ (ρ u)|) ''
      CalculusOfVariations.linkingAdmissibleSet Y e₁ 2).Nonempty :=
      ⟨_, CalculusOfVariations.linkingHalfBallInclusion Y e₁ 2,
        CalculusOfVariations.id_mem_linkingAdmissibleSet Y e₁ 2, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    have h2e0_norm : ‖(2 : ℝ) • e₀‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp [e₀]
    have h2e0_bdry : (2 : ℝ) • e₀ ∈ CalculusOfVariations.linkingHalfBallBoundary Y e₁ 2 :=
      CalculusOfVariations.mem_linkingHalfBallBoundary_iff.mpr
        ⟨(2 : ℝ) • e₀, Submodule.smul_mem Y 2 (Submodule.subset_span (mem_singleton e₀)),
          0, le_rfl, by simp, Or.inl ⟨rfl, by simp [h2e0_norm]⟩⟩
    have h2e0_mem : (2 : ℝ) • e₀ ∈ CalculusOfVariations.linkingHalfBall Y e₁ 2 :=
      CalculusOfVariations.linkingHalfBallBoundary_subset Y e₁ 2 h2e0_bdry
    let u₀ : CalculusOfVariations.linkingHalfBall Y e₁ 2 := ⟨(2 : ℝ) • e₀, h2e0_mem⟩
    have hρ_u0 : ρ u₀ = (2 : ℝ) • e₀ :=
      CalculusOfVariations.mem_linkingAdmissibleSet_iff.mp hρ u₀ h2e0_bdry
    have hval_u0 : |φ (ρ u₀)| = 8 := by
      rw [hρ_u0]
      have h0 : ((2 : ℝ) • e₀) 0 = 2 := by simp [e₀]
      have h1 : ((2 : ℝ) • e₀) 1 = 0 := by simp [e₀]
      dsimp only [φ]
      rw [h0, h1]
      norm_num
    have : CompactSpace (CalculusOfVariations.linkingHalfBall Y e₁ 2) :=
      isCompact_iff_compactSpace.mp (CalculusOfVariations.isCompact_linkingHalfBall e₁ 2)
    have hbdd : BddAbove (Set.range fun u : CalculusOfVariations.linkingHalfBall Y e₁ 2 ↦
        |φ (ρ u)|) :=
      (isCompact_range ((hφ_c1.continuous.comp ρ.continuous).abs)).bddAbove
    exact hval_u0.ge.trans (le_ciSup hbdd u₀)
  have hno_crit : ¬ ∃ u : EuclideanSpace ℝ (Fin 2), fderiv ℝ φ u = 0 ∧ φ u = b_abs := by
    rintro ⟨u, -, hu⟩
    linarith [hupper u, hb_ge]
  obtain ⟨uStar, hvalStar, hcritStar, -⟩ :=
    CalculusOfVariations.rabinowitz_linking hcompl hZ_closed one_pos (by norm_num : (1 : ℝ) < 2)
      he₁_mem he₁_norm hφ_c1
      ⟨-(5 / 4 : ℝ), fun u hu ↦ lt_of_le_of_lt (hbdry u hu) (by norm_num),
        fun z hz hznorm ↦ (hsphere z hz hznorm).ge⟩
      (hps.isPalaisSmaleAt _)
  exact ⟨Y, Z, e₁, φ, hcompl, hZ_closed, hortho, he₁_mem, he₁_norm, hφ_c1, hps, hsep_sup_inf,
    hb_ge, hupper, hno_crit, ⟨uStar, hcritStar, hvalStar⟩⟩

end LinkingErratum

/-! ### Erratum 5: Theorem 15 (, `main.tex:1188, 1190`) -/

section GhoussoubErratum

private lemma fenchelConjugate_half_norm_sq_unit {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : E} (hw : ‖w‖ = 1) :
    TauCeti.fenchelConjugate (Optimization.dualEvalBilin E)
      (fun v : E ↦ (((1 / 2 : ℝ) * ‖v‖ ^ 2 : ℝ) : EReal)) (innerSL ℝ w) =
      ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine TauCeti.fenchelConjugate_le _ fun v ↦ ?_
    rw [Optimization.dualEvalBilin_apply, innerSL_apply_apply, ← EReal.coe_sub,
      EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖v - w‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, hw, real_inner_comm w v] at hsq
    linarith
  · have h := TauCeti.sub_le_fenchelConjugate (Optimization.dualEvalBilin E)
      (fun v : E ↦ (((1 / 2 : ℝ) * ‖v‖ ^ 2 : ℝ) : EReal)) w (innerSL ℝ w)
    rw [Optimization.dualEvalBilin_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq, hw,
      ← EReal.coe_sub] at h
    convert h using 2
    norm_num

/-- **Erratum 5(a) (Theorem 15 conjugate sign, `main.tex:1188`)**: on every nontrivial real inner
product space $E$ (in particular, every nontrivial real Hilbert space), for the convex continuous
lower-bounded functional $\varphi(u) = \frac{1}{2}\|u\|^2$ and the weakly regular constant operator
$\Lambda u = \langle e_0, \cdot \rangle$ ($\|e_0\| = 1$), the self-dual functional
`Optimization.ghoussoubFunctional` evaluates to $1/2$ at $u = 0$, whereas the formula
$\varphi(0) - \varphi'(\Lambda 0) + (\Lambda 0)(0)$ evaluates to $-1/2$. -/
theorem erratum_thm15_conjugate_sign {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (φ : E → ℝ) (Λ : E → StrongDual ℝ E),
      ConvexOn ℝ Set.univ φ ∧
      LowerSemicontinuous φ ∧
      BddBelow (Set.range φ) ∧
      Optimization.IsWeaklyRegularOnBalls Λ ∧
      Optimization.ghoussoubFunctional φ Λ 0 = ((1 / 2 : ℝ) : EReal) ∧
      (φ 0 : EReal) -
        TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (Λ 0) +
        (Λ 0 0 : EReal) = ((-(1 / 2) : ℝ) : EReal) ∧
      Optimization.ghoussoubFunctional φ Λ 0 ≠
        (φ 0 : EReal) -
          TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (Λ 0) +
          (Λ 0 0 : EReal) := by
  obtain ⟨w, hw_ne⟩ := exists_ne (0 : E)
  let e₀ : E := ‖w‖⁻¹ • w
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hw_ne)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  let φ : E → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
  let Λ : E → StrongDual ℝ E := fun _ ↦ innerSL ℝ e₀
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    dsimp only [φ]
    simp only [smul_eq_mul]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
          _ = a * ‖x‖ + b * ‖y‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
      have hle_sq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) htri
      have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        rw [show b = 1 - a by linarith]
        ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    linarith
  have hφ_lsc : LowerSemicontinuous φ :=
    (continuous_const.mul (continuous_norm.pow 2)).lowerSemicontinuous
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨u, rfl⟩; dsimp only [φ]; positivity⟩
  have hΛ_reg : Optimization.IsWeaklyRegularOnBalls Λ := by
    refine Optimization.IsWeaklyRegularOnBalls.of_weak (fun _ ↦ continuous_const) ?_
    exact (WeakBilin.eval_continuous (topDualPairing ℝ E).flip (innerSL ℝ e₀)).lowerSemicontinuous
  have hconj_pos :
      TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (Λ 0) =
        ((1 / 2 : ℝ) : EReal) :=
    fenchelConjugate_half_norm_sq_unit he₀_norm
  have hconj_neg :
      TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (-Λ 0) =
        ((1 / 2 : ℝ) : EReal) := by
    have hneg_eq : -Λ 0 = innerSL ℝ (-e₀) := by
      ext v
      simp [Λ]
    rw [hneg_eq]
    exact fenchelConjugate_half_norm_sq_unit (by simpa using he₀_norm)
  have htrue : Optimization.ghoussoubFunctional φ Λ 0 = ((1 / 2 : ℝ) : EReal) := by
    rw [Optimization.ghoussoubFunctional_eq_add_fenchelConjugate, hconj_neg]
    simp [φ, Λ]
  have hwrong : (φ 0 : EReal) -
      TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (Λ 0) +
      (Λ 0 0 : EReal) = ((-(1 / 2) : ℝ) : EReal) := by
    rw [hconj_pos]
    simp only [φ, Λ, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      map_zero, EReal.coe_zero, zero_sub, add_zero, EReal.coe_neg]
  have hne : Optimization.ghoussoubFunctional φ Λ 0 ≠
      (φ 0 : EReal) -
        TauCeti.fenchelConjugate (Optimization.dualEvalBilin E) (fun v ↦ (φ v : EReal)) (Λ 0) +
        (Λ 0 0 : EReal) := by
    rw [htrue, hwrong, ne_eq, EReal.coe_eq_coe_iff]
    norm_num
  exact ⟨φ, Λ, hφ_conv, hφ_lsc, hφ_bdd, hΛ_reg, htrue, hwrong, hne⟩

/-- **Erratum 5(b) (Theorem 15 coercivity norm, `main.tex:1190`)**: on $\mathbb{R}$, for
$\varphi \equiv 0$ (convex, continuous, bounded below) and the weakly regular operator
$\Lambda u = (-1 - u^2)\,\mathrm{id}$, the absolute value $\|\varphi(u) + (\Lambda u)(u)\|$ tends
to $+\infty$ as $\|u\| \to \infty$, yet `Optimization.ghoussoubFunctional φ Λ u` never vanishes and
$-\Lambda u \notin \partial\varphi(u)$ for every $u \in \mathbb{R}$. -/
theorem erratum_thm15_abs_coercivity :
    let φ : ℝ → ℝ := fun _ ↦ 0
    let Λ : ℝ → StrongDual ℝ ℝ := fun u ↦ (-1 - u ^ 2) • ContinuousLinearMap.id ℝ ℝ
    ConvexOn ℝ Set.univ φ ∧
    LowerSemicontinuous φ ∧
    BddBelow (Set.range φ) ∧
    Optimization.IsWeaklyRegularOnBalls Λ ∧
    Tendsto (fun u : ℝ ↦ ‖φ u + Λ u u‖) (Bornology.cobounded ℝ) atTop ∧
    ∀ u : ℝ, Optimization.ghoussoubFunctional φ Λ u ≠ 0 ∧
      -Λ u ∉ TauCeti.subdifferential (Optimization.dualEvalBilin ℝ) (fun v ↦ (φ v : EReal)) u := by
  intro φ Λ
  have hφ_conv : ConvexOn ℝ Set.univ φ := convexOn_const 0 convex_univ
  have hφ_lsc : LowerSemicontinuous φ := lowerSemicontinuous_const
  have hφ_bdd : BddBelow (Set.range φ) := ⟨0, by rintro _ ⟨u, rfl⟩; simp [φ]⟩
  have hid_cont : Continuous (fun x : WeakSpace ℝ ℝ ↦
      (ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ ℝ).flip (ContinuousLinearMap.id ℝ ℝ)
  have hΛ_reg : Optimization.IsWeaklyRegularOnBalls Λ := by
    refine Optimization.IsWeaklyRegularOnBalls.of_weak (fun v ↦ ?_) ?_
    · have hfun : (fun x : WeakSpace ℝ ℝ ↦ Λ ((toWeakSpace ℝ ℝ).symm x) v) =
          fun x ↦ (-1 - ((ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x)) ^ 2) * v := by
        ext x
        simp [Λ]
      rw [hfun]
      exact (continuous_const.sub (hid_cont.pow 2)).mul continuous_const
    · have hdiag : (fun x : WeakSpace ℝ ℝ ↦
          Λ ((toWeakSpace ℝ ℝ).symm x) ((toWeakSpace ℝ ℝ).symm x)) =
          fun x ↦ (-1 - ((ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x)) ^ 2) *
            (ContinuousLinearMap.id ℝ ℝ) ((toWeakSpace ℝ ℝ).symm x) := by
        ext x
        simp [Λ]
      rw [hdiag]
      exact ((continuous_const.sub (hid_cont.pow 2)).mul hid_cont).lowerSemicontinuous
  have hcoerc_abs : Tendsto (fun u : ℝ ↦ ‖φ u + Λ u u‖) (Bornology.cobounded ℝ) atTop := by
    refine tendsto_atTop_mono (fun u : ℝ ↦ ?_) tendsto_norm_cobounded_atTop
    simp only [φ, Λ, zero_add, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul]
    have hge : (1 : ℝ) ≤ |-1 - u ^ 2| := by
      rw [abs_of_neg (by nlinarith [sq_nonneg u])]
      nlinarith [sq_nonneg u]
    nlinarith [abs_nonneg u]
  have hno_sol : ∀ u : ℝ, Optimization.ghoussoubFunctional φ Λ u ≠ 0 ∧
      -Λ u ∉ TauCeti.subdifferential (Optimization.dualEvalBilin ℝ) (fun v ↦ (φ v : EReal)) u := by
    intro u
    have hnot_sub : -Λ u ∉ TauCeti.subdifferential (Optimization.dualEvalBilin ℝ)
        (fun v ↦ (φ v : EReal)) u := by
      rw [TauCeti.mem_subdifferential_coe_iff]
      intro h
      have h1 := h (u + 1)
      rw [Optimization.dualEvalBilin_apply] at h1
      simp only [φ, Λ, neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at h1
      nlinarith [sq_nonneg u]
    exact ⟨fun h0 ↦ hnot_sub ((Optimization.ghoussoubFunctional_eq_zero_iff φ Λ u).mp h0), hnot_sub⟩
  exact ⟨hφ_conv, hφ_lsc, hφ_bdd, hΛ_reg, hcoerc_abs, hno_sol⟩

end GhoussoubErratum

/-! ### Erratum 6: Theorem 12 relaxed lower-bound remark (`main.tex:1079, 1091`) -/

section RelaxedLowerBoundErratum

private noncomputable def bumpPrim (α ε η z : ℝ) : ℝ :=
  -(3 / 4 : ℝ) * α * (z ^ 4 / (z ^ 2 + ε ^ 2)) + η * z ^ 4

private noncomputable def bumpNonlin (α ε η z : ℝ) : ℝ :=
  -(3 / 4 : ℝ) * α * ((2 * z ^ 5 + 4 * ε ^ 2 * z ^ 3) / (z ^ 2 + ε ^ 2) ^ 2) + 4 * η * z ^ 3

private lemma hasDerivAt_bumpPrim {α ε η : ℝ} (hε : 0 < ε) (z : ℝ) :
    HasDerivAt (bumpPrim α ε η) (bumpNonlin α ε η z) z := by
  have hden : z ^ 2 + ε ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun r : ℝ ↦ r ^ 4) (4 * z ^ 3) z := by
    simpa [Nat.cast_ofNat] using hasDerivAt_pow 4 z
  have hden_d : HasDerivAt (fun r : ℝ ↦ r ^ 2 + ε ^ 2) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const (ε ^ 2)
  have hquot := (hnum.div hden_d hden).const_mul (-(3 / 4 : ℝ) * α)
  have hpow := hnum.const_mul η
  convert hquot.add hpow using 1
  · ext r; simp [bumpPrim]
  · dsimp only [bumpNonlin]; field_simp [hden]; ring

private lemma primitiveF_bumpNonlin {S : Type*} {α ε η : ℝ} (hε : 0 < ε) (x : S) (z : ℝ) :
    primitiveF (fun (_ : S) (r : ℝ) ↦ bumpNonlin α ε η r) x z = bumpPrim α ε η z := by
  rw [primitiveF_def]
  have hcont : Continuous (bumpNonlin α ε η) := by
    refine Continuous.add ?_ (continuous_const.mul (continuous_id.pow 3))
    refine continuous_const.mul (Continuous.div ?_ ?_ fun r ↦ by positivity)
    · exact (continuous_const.mul (continuous_id.pow 5)).add
        (continuous_const.mul (continuous_id.pow 3))
    · exact ((continuous_id.pow 2).add continuous_const).pow 2
  have hint : IntervalIntegrable (bumpNonlin α ε η) volume 0 z :=
    hcont.intervalIntegrable 0 z
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hasDerivAt_bumpPrim hε r) hint]
  simp [bumpPrim]

/-- **Erratum 6 (Theorem 12 relaxed lower-bound remark, `main.tex:1079, 1091`)**: for every
`EllipticHeatKernelOperator` on a nonempty closed 2D Riemannian manifold, there exist a constant
potential $a$, a `SpectralDecomposition op a` with $\mu_m < 0$, and a smooth nonlinearity $f$
satisfying all regularity, growth, small-$z$, and Ambrosetti–Rabinowitz hypotheses of
`thm_link_PDE_relaxed_lower_bound` together with the literal `main.tex:1091` lower bound
$\mu_m z^2 \le F(x, z)$ (lacking the factor $1/2$), yet $\Phi(u) > 0$ for an eigenfunction
$u \in \mathscr{E}_{\le m}$ (refuting the step $\Phi|_{\mathscr{E}_{\le m}} \le 0$ on
`main.tex:1079`). -/
theorem erratum_thm12_relaxed_lower_bound_factor_half
    {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
    {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH} [I.Boundaryless]
    {S : Type*} [MetricSpace S] [CompactSpace S] [Nonempty S]
    [ChartedSpace MH S] [IsManifold I (⊤ : ℕ∞) S] [MeasurableSpace S] [BorelSpace S]
    [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) ME (fun x : S ↦ TangentSpace I x)]
    [IsRiemannianManifold I S]
    (hdim : Module.finrank ℝ ME = 2) (op : EllipticHeatKernelOperator I S) :
    ∃ (a : S → ℝ) (sd : SpectralDecomposition op a) (f : S → ℝ → ℝ),
      MemLp a 2 (TauCeti.riemannianVolume I S) ∧
      sd.numNonpos ≠ 0 ∧
      sd.eigenvalue (sd.numNonpos - 1) < 0 ∧
      Continuous (Function.uncurry f) ∧
      (∃ ℓ : ℝ, 2 < ℓ ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|) ∧
      (∀ (x : S) (z : ℝ),
        sd.eigenvalue (sd.numNonpos - 1) * z ^ 2 ≤ primitiveF f x z) ∧
      (∃ k : ℝ, 0 < k ∧ ∃ γ : ℝ, 2 < γ ∧
        (∃ c₀ : ℝ, 0 < c₀ ∧
          ∀ x : S, c₀ ≤ primitiveF f x k ∧ c₀ ≤ primitiveF f x (-k)) ∧
        ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z) ∧
      ∃ u ∈ sd.lowSubspace sd.numNonpos, 0 < energyFunctional op a f u := by
  set μ := TauCeti.riemannianVolume I S
  have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
  obtain ⟨sd₀⟩ := nonempty_spectralDecomposition_of_memLp hdim op h2 (memLp_const (0 : ℝ))
  have hex : ∃ k : ℕ, sd₀.eigenvalue 0 < sd₀.eigenvalue k := by
    obtain ⟨k, hk⟩ :=
      (tendsto_atTop.mp sd₀.eigenvalue_tendsto_atTop (sd₀.eigenvalue 0 + 1)).exists
    exact ⟨k, by linarith⟩
  let M : ℕ := Nat.find hex
  have hM_gt : sd₀.eigenvalue 0 < sd₀.eigenvalue M := Nat.find_spec hex
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0
    rw [hM0] at hM_gt
    exact lt_irrefl _ hM_gt
  let s : ℝ := (sd₀.eigenvalue 0 + sd₀.eigenvalue M) / 2
  let sd : SpectralDecomposition op (fun _ : S ↦ (0 : ℝ) - s) :=
    { basisL2 := sd₀.basisL2
      basisEnergy := sd₀.basisEnergy
      toL2_basisEnergy := sd₀.toL2_basisEnergy
      eigenvalue := fun i ↦ sd₀.eigenvalue i - s
      eigenvalue_mono := fun _ _ hij ↦ sub_le_sub_right (sd₀.eigenvalue_mono hij) s
      eigenvalue_tendsto_atTop := by
        simpa only [sub_eq_add_neg] using
          sd₀.eigenvalue_tendsto_atTop.atTop_add (tendsto_const_nhds (x := -s))
      dense_span_basisEnergy := sd₀.dense_span_basisEnergy
      potential_aestronglyMeasurable := aestronglyMeasurable_const
      formBoundConst := |(0 : ℝ) - s| + 1
      formBoundConst_pos := by positivity
      integrable_abs_mul_sq := fun u ↦ ((Lp.memLp (op.toL2 u)).integrable_sq).const_mul _
      integral_abs_mul_sq_le := fun u ↦ by
        have hsq : ∫ x, (op.toL2 u x) ^ 2 ∂μ = ‖op.toL2 u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [sq])
        rw [integral_const_mul, hsq]
        nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖op.toL2 u‖]
      bilin_basisEnergy_left := fun i w ↦ by
        have h0 := sd₀.bilin_basisEnergy_left i w
        simp only [zero_mul, integral_zero, add_zero] at h0
        have hinner : ∫ x, op.toL2 (sd₀.basisEnergy i) x * op.toL2 w x ∂μ =
            ⟪sd₀.basisL2 i, op.toL2 w⟫_ℝ := by
          rw [← sd₀.toL2_basisEnergy i, L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [mul_comm])
        have heq : ∫ x, ((0 : ℝ) - s) * op.toL2 (sd₀.basisEnergy i) x * op.toL2 w x ∂μ =
            -s * ∫ x, op.toL2 (sd₀.basisEnergy i) x * op.toL2 w x ∂μ := by
          rw [← integral_const_mul]; congr 1; ext x; ring
        rw [heq, hinner, h0]; ring }
  have hsd_ev : ∀ i : ℕ, sd.eigenvalue i = sd₀.eigenvalue i - s := fun _ ↦ rfl
  have hlt_zero : ∀ i < M, sd.eigenvalue i < 0 := fun i hi ↦ by
    have hle : sd₀.eigenvalue i ≤ sd₀.eigenvalue 0 := not_lt.mp (Nat.find_min hex hi)
    rw [hsd_ev i]; dsimp only [s]; linarith
  have hgt_zero : ∀ i, M ≤ i → 0 < sd.eigenvalue i := fun i hi ↦ by
    have hge : sd₀.eigenvalue M ≤ sd₀.eigenvalue i := sd₀.eigenvalue_mono hi
    rw [hsd_ev i]; dsimp only [s]; linarith
  have hnum : sd.numNonpos = M := by
    have hset : {i : ℕ | sd.eigenvalue i ≤ 0} = (Finset.range M : Set ℕ) := by
      ext i; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range]
      constructor
      · intro hi; by_contra hge; exact not_lt.mpr hi (hgt_zero i (not_lt.mp hge))
      · intro hi; exact (hlt_zero i hi).le
    rw [sd.numNonpos_def, hset, Set.ncard_coe_finset, Finset.card_range]
  have hnum_ne : sd.numNonpos ≠ 0 := by omega
  have hμm_neg : sd.eigenvalue (sd.numNonpos - 1) < 0 := hlt_zero _ (by omega)
  set α : ℝ := -sd.eigenvalue (sd.numNonpos - 1)
  have hα : 0 < α := neg_pos.mpr hμm_neg
  let u : op.Energy := sd.basisEnergy (sd.numNonpos - 1)
  have hu_mem : u ∈ sd.lowSubspace sd.numNonpos :=
    sd.basisEnergy_mem_lowSubspace (by omega)
  have hu_L2_sq : ∫ x, (op.toL2 u x) ^ 2 ∂μ = 1 := by
    have hnorm := sd.basisL2.orthonormal.1 (sd.numNonpos - 1)
    have h1 : ‖op.toL2 u‖ ^ 2 = 1 := by
      rw [show op.toL2 u = sd.basisL2 (sd.numNonpos - 1) from sd.toL2_basisEnergy _, hnorm,
        one_pow]
    rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [sq]
  have hu_sq_int : Integrable (fun x ↦ (op.toL2 u x) ^ 2) μ := (Lp.memLp (op.toL2 u)).integrable_sq
  have htend : Tendsto (fun n : ℕ ↦
      ∫ x, (op.toL2 u x) ^ 4 / ((op.toL2 u x) ^ 2 + ((1 : ℝ) / (n + 1)) ^ 2) ∂μ)
      atTop (𝓝 (∫ x, (op.toL2 u x) ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (op.toL2 u x) ^ 2)
      (fun n ↦ ?_) hu_sq_int (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · have hm : AEMeasurable (op.toL2 u : S → ℝ) μ := (Lp.aestronglyMeasurable _).aemeasurable
      exact ((hm.pow_const 4).div ((hm.pow_const 2).add aemeasurable_const)).aestronglyMeasurable
    · have hpos_den : 0 < (op.toL2 u x) ^ 2 + ((1 : ℝ) / (n + 1)) ^ 2 := by positivity
      have hnn : 0 ≤ (op.toL2 u x) ^ 4 / ((op.toL2 u x) ^ 2 + ((1 : ℝ) / (n + 1)) ^ 2) := by
        positivity
      rw [Real.norm_of_nonneg hnn, div_le_iff₀ hpos_den]
      nlinarith [sq_nonneg (op.toL2 u x), sq_nonneg ((1 : ℝ) / ((n : ℝ) + 1))]
    · by_cases hx : op.toL2 u x = 0
      · simp [hx]
      · have hsq_ne : (op.toL2 u x) ^ 2 ≠ 0 := pow_ne_zero 2 hx
        have hzero : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
        have hlim := (tendsto_const_nhds (x := (op.toL2 u x) ^ 4)).div
          ((tendsto_const_nhds (x := (op.toL2 u x) ^ 2)).add hzero) (by simpa using hsq_ne)
        have hval : (op.toL2 u x) ^ 4 / ((op.toL2 u x) ^ 2 + 0) = (op.toL2 u x) ^ 2 := by
          field_simp [hsq_ne]; ring
        rw [hval] at hlim
        exact hlim
  rw [hu_L2_sq] at htend
  obtain ⟨n₀, hn₀⟩ := (tendsto_order.mp htend).1 (7 / 8 : ℝ) (by norm_num) |>.exists
  set ε₀ : ℝ := (1 : ℝ) / (n₀ + 1)
  have hε₀ : 0 < ε₀ := by positivity
  have hu_L4 : Integrable (fun x ↦ (op.toL2 u x) ^ 4) μ := by
    have h4 : (1 : ℝ≥0∞) < 4 := by norm_num
    have h4_top : (4 : ℝ≥0∞) ≠ ∞ := by simp
    have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    have hm4 : MemLp (op.toL2 u : S → ℝ) 4 μ :=
      (Lp.memLp (op.toLq 4 h4 h4_top u)).ae_eq (op.toLq_ae_eq_toL2 4 h4 h4_top u)
    have hint4 := hm4.integrable_norm_rpow (by norm_num) h4_top
    refine hint4.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs,
      show |op.toL2 u x| ^ 4 = (op.toL2 u x) ^ 4 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  have hI4_nn : 0 ≤ ∫ x, (op.toL2 u x) ^ 4 ∂μ := integral_nonneg fun x ↦ by positivity
  set η₀ : ℝ := (α / 16) / (1 + ∫ x, (op.toL2 u x) ^ 4 ∂μ)
  have hη₀ : 0 < η₀ := by positivity
  let f : S → ℝ → ℝ := fun _ z ↦ bumpNonlin α ε₀ η₀ z
  have hf_cont : Continuous (Function.uncurry f) := by
    have hc : Continuous (bumpNonlin α ε₀ η₀) := by
      refine Continuous.add ?_ (continuous_const.mul (continuous_id.pow 3))
      refine continuous_const.mul (Continuous.div ?_ ?_ fun r ↦ by positivity)
      · exact (continuous_const.mul (continuous_id.pow 5)).add
          (continuous_const.mul (continuous_id.pow 3))
      · exact ((continuous_id.pow 2).add continuous_const).pow 2
    exact hc.comp continuous_snd
  have hf_abs : ∀ z : ℝ, |bumpNonlin α ε₀ η₀ z| ≤
      (3 * α / ε₀ ^ 2 + 4 * η₀) * |z| ^ 3 := fun z ↦ by
    have hden_pos : 0 < z ^ 2 + ε₀ ^ 2 := by positivity
    have h1 : |2 * z ^ 5 + 4 * ε₀ ^ 2 * z ^ 3| ≤ 4 * (z ^ 2 + ε₀ ^ 2) * |z| ^ 3 := by
      have heq : 2 * z ^ 5 + 4 * ε₀ ^ 2 * z ^ 3 = (2 * z ^ 2 + 4 * ε₀ ^ 2) * z ^ 3 := by ring
      rw [heq, abs_mul, abs_pow, abs_of_nonneg (by positivity : 0 ≤ 2 * z ^ 2 + 4 * ε₀ ^ 2)]
      nlinarith [pow_nonneg (abs_nonneg z) 3, sq_nonneg z]
    have hdiv : |(2 * z ^ 5 + 4 * ε₀ ^ 2 * z ^ 3) / (z ^ 2 + ε₀ ^ 2) ^ 2| ≤
        (4 / ε₀ ^ 2) * |z| ^ 3 := by
      rw [abs_div, abs_of_pos (pow_pos hden_pos 2), div_le_iff₀ (pow_pos hden_pos 2)]
      have hmul : 4 * (z ^ 2 + ε₀ ^ 2) * |z| ^ 3 ≤
          (4 / ε₀ ^ 2) * |z| ^ 3 * (z ^ 2 + ε₀ ^ 2) ^ 2 := by
        have hsq : ε₀ ^ 2 * (z ^ 2 + ε₀ ^ 2) ≤ (z ^ 2 + ε₀ ^ 2) ^ 2 := by
          rw [sq (z ^ 2 + ε₀ ^ 2)]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg z)) hden_pos.le
        have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (4 / ε₀ ^ 2) * |z| ^ 3)
        have hsimp : (4 / ε₀ ^ 2) * |z| ^ 3 * (ε₀ ^ 2 * (z ^ 2 + ε₀ ^ 2)) =
            4 * (z ^ 2 + ε₀ ^ 2) * |z| ^ 3 := by field_simp [hε₀.ne']
        linarith
      exact h1.trans hmul
    calc |bumpNonlin α ε₀ η₀ z|
        ≤ |-(3 / 4 : ℝ) * α * ((2 * z ^ 5 + 4 * ε₀ ^ 2 * z ^ 3) / (z ^ 2 + ε₀ ^ 2) ^ 2)| +
            |4 * η₀ * z ^ 3| := abs_add_le _ _
      _ = (3 / 4 : ℝ) * α * |(2 * z ^ 5 + 4 * ε₀ ^ 2 * z ^ 3) / (z ^ 2 + ε₀ ^ 2) ^ 2| +
            4 * η₀ * |z| ^ 3 := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_neg (by norm_num : -(3 / 4 : ℝ) < 0),
            abs_of_pos hα, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hη₀, abs_pow]
          ring
      _ ≤ (3 / 4 : ℝ) * α * ((4 / ε₀ ^ 2) * |z| ^ 3) + 4 * η₀ * |z| ^ 3 := by
          gcongr
      _ = (3 * α / ε₀ ^ 2 + 4 * η₀) * |z| ^ 3 := by ring
  set C₀ : ℝ := 3 * α / ε₀ ^ 2 + 4 * η₀
  have hC₀ : 0 < C₀ := by positivity
  refine ⟨fun _ ↦ (0 : ℝ) - s, sd, f, memLp_const _, hnum_ne, hμm_neg, hf_cont, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨4, by norm_num, C₀, hC₀.le, fun _ z ↦ ?_⟩
    rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (hf_abs z).trans (by nlinarith [pow_nonneg (abs_nonneg z) 3])
  · intro ε hε
    refine ⟨Real.sqrt (ε / C₀), Real.sqrt_pos.mpr (div_pos hε hC₀), fun x z hz ↦ ?_⟩
    have hsq : |z| ^ 2 ≤ ε / C₀ := by
      calc |z| ^ 2 ≤ (Real.sqrt (ε / C₀)) ^ 2 := sq_le_sq' (by linarith [abs_nonneg z]) hz
        _ = ε / C₀ := Real.sq_sqrt (div_pos hε hC₀).le
    have hmul : C₀ * |z| ^ 2 ≤ ε := (le_div_iff₀' hC₀).mp hsq
    calc |f x z| ≤ C₀ * |z| ^ 3 := hf_abs z
      _ = (C₀ * |z| ^ 2) * |z| := by ring
      _ ≤ ε * |z| := mul_le_mul_of_nonneg_right hmul (abs_nonneg z)
  · intro x z
    rw [primitiveF_bumpNonlin hε₀ x z]
    dsimp only [bumpPrim]
    have hden_pos : 0 < z ^ 2 + ε₀ ^ 2 := by positivity
    have hfrac : z ^ 4 / (z ^ 2 + ε₀ ^ 2) ≤ z ^ 2 := by
      rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg z, sq_nonneg ε₀]
    have hα_eq : sd.eigenvalue (sd.numNonpos - 1) = -α := by dsimp [α]; ring
    rw [hα_eq]
    nlinarith [sq_nonneg z, pow_nonneg (sq_nonneg z) 2]
  · set k : ℝ := max ε₀ (Real.sqrt (2 * α / η₀)) + 1
    have hk : 0 < k := by positivity
    have hk_ge_ε : ε₀ ≤ k := by linarith [le_max_left ε₀ (Real.sqrt (2 * α / η₀))]
    have hk_sq : 2 * α / η₀ ≤ k ^ 2 := by
      have h1 : Real.sqrt (2 * α / η₀) ≤ k := by
        linarith [le_max_right ε₀ (Real.sqrt (2 * α / η₀))]
      calc 2 * α / η₀ = (Real.sqrt (2 * α / η₀)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ k ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * α / η₀)]) h1
    refine ⟨k, hk, 3, by norm_num, ⟨(η₀ / 2) * k ^ 4, by positivity, fun x ↦ ?_⟩, fun x z hz ↦ ?_⟩
    · have hbase : ∀ z : ℝ, z ^ 2 = k ^ 2 → (η₀ / 2) * k ^ 4 ≤ primitiveF f x z := fun z hz2 ↦ by
        rw [primitiveF_bumpNonlin hε₀ x z]; dsimp only [bumpPrim]
        have hden_pos : 0 < z ^ 2 + ε₀ ^ 2 := by positivity
        have hfrac : z ^ 4 / (z ^ 2 + ε₀ ^ 2) ≤ k ^ 2 := by
          have h1 : z ^ 4 / (z ^ 2 + ε₀ ^ 2) ≤ z ^ 2 := by
            rw [div_le_iff₀ hden_pos]; nlinarith [sq_nonneg z, sq_nonneg ε₀]
          linarith
        have hηk : 2 * α ≤ η₀ * k ^ 2 := by linarith [(div_le_iff₀ hη₀).mp hk_sq]
        have hz4 : z ^ 4 = k ^ 4 := by nlinarith
        nlinarith [sq_nonneg k]
      exact ⟨hbase k rfl, hbase (-k) (by ring)⟩
    · rw [primitiveF_bumpNonlin hε₀ x z]; dsimp only [f, bumpPrim, bumpNonlin]
      have hden_pos : 0 < z ^ 2 + ε₀ ^ 2 := by positivity
      have hdiff : z * bumpNonlin α ε₀ η₀ z - 3 * bumpPrim α ε₀ η₀ z =
          η₀ * z ^ 4 + (3 / 4 : ℝ) * α * (z ^ 4 * (z ^ 2 - ε₀ ^ 2) / (z ^ 2 + ε₀ ^ 2) ^ 2) := by
        dsimp only [bumpPrim, bumpNonlin]
        field_simp [hden_pos.ne']
        ring
      have hz_ge_ε : ε₀ ^ 2 ≤ z ^ 2 := by
        have h1 : ε₀ ≤ |z| := hk_ge_ε.trans hz
        simpa [sq_abs] using sq_le_sq' (by linarith) h1
      have hnn : 0 ≤ η₀ * z ^ 4 +
          (3 / 4 : ℝ) * α * (z ^ 4 * (z ^ 2 - ε₀ ^ 2) / (z ^ 2 + ε₀ ^ 2) ^ 2) :=
        add_nonneg (by positivity) (mul_nonneg (by positivity)
          (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hz_ge_ε)) (by positivity)))
      dsimp only [bumpPrim, bumpNonlin] at hdiff
      linarith
  · refine ⟨u, hu_mem, ?_⟩
    rw [energyFunctional_def]
    have hquad_int : Integrable (fun x ↦ (1 / 2 : ℝ) * ((0 : ℝ) - s) * (op.toL2 u x) ^ 2) μ :=
      hu_sq_int.const_mul _
    have hfrac_int : Integrable (fun x ↦ (op.toL2 u x) ^ 4 / ((op.toL2 u x) ^ 2 + ε₀ ^ 2)) μ := by
      refine hu_sq_int.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · have hm : AEMeasurable (op.toL2 u : S → ℝ) μ := (Lp.aestronglyMeasurable _).aemeasurable
        exact ((hm.pow_const 4).div ((hm.pow_const 2).add aemeasurable_const)).aestronglyMeasurable
      · have hden_pos : 0 < (op.toL2 u x) ^ 2 + ε₀ ^ 2 := by positivity
        rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ hden_pos]
        nlinarith [sq_nonneg (op.toL2 u x), sq_nonneg ε₀]
    have hF_int : Integrable (fun x ↦ primitiveF f x (op.toL2 u x)) μ := by
      have heq : (fun x ↦ primitiveF f x (op.toL2 u x)) = fun x ↦ bumpPrim α ε₀ η₀ (op.toL2 u x) :=
        funext fun x ↦ primitiveF_bumpNonlin hε₀ x _
      rw [heq]; dsimp only [bumpPrim]
      exact (hfrac_int.const_mul _).add (hu_L4.const_mul η₀)
    rw [integral_sub hquad_int hF_int]
    have hquad_eq : (1 / 2 : ℝ) * ‖u‖ ^ 2 +
        ∫ x, (1 / 2 : ℝ) * ((0 : ℝ) - s) * (op.toL2 u x) ^ 2 ∂μ = -(α / 2) := by
      have hdiag := sd.energy_diag (sd.numNonpos - 1)
      have hlin : ∫ x, (1 / 2 : ℝ) * ((0 : ℝ) - s) * (op.toL2 u x) ^ 2 ∂μ =
          (1 / 2 : ℝ) * ∫ x, ((0 : ℝ) - s) * (op.toL2 u x) ^ 2 ∂μ := by
        rw [← integral_const_mul]; congr 1; ext x; ring
      rw [hlin]
      change ‖u‖ ^ 2 + ∫ x, ((0 : ℝ) - s) * (op.toL2 u x) ^ 2 ∂μ =
        sd.eigenvalue (sd.numNonpos - 1) at hdiag
      linarith
    have hF_eq : ∫ x, primitiveF f x (op.toL2 u x) ∂μ =
        -(3 / 4 : ℝ) * α * ∫ x, (op.toL2 u x) ^ 4 / ((op.toL2 u x) ^ 2 + ε₀ ^ 2) ∂μ +
          η₀ * ∫ x, (op.toL2 u x) ^ 4 ∂μ := by
      have heq : (fun x ↦ primitiveF f x (op.toL2 u x)) = fun x ↦ bumpPrim α ε₀ η₀ (op.toL2 u x) :=
        funext fun x ↦ primitiveF_bumpNonlin hε₀ x _
      rw [heq]; dsimp only [bumpPrim]
      rw [integral_add (hfrac_int.const_mul _) (hu_L4.const_mul _), integral_const_mul,
        integral_const_mul]
    have hη_bound : η₀ * ∫ x, (op.toL2 u x) ^ 4 ∂μ ≤ α / 16 := by
      dsimp only [η₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    nlinarith

end RelaxedLowerBoundErratum

/-! ### Erratum 7: Theorem 16 general nonlinearity remark (`main.tex:1262-1266`) -/

section ChoquardGeneralErratum

/-- **Erratum 7 (Theorem 16 general nonlinearity remark, `main.tex:1262-1266`)**: for every
`EllipticHeatKernelOperator` on `UnitAddTorus.FlatRiemannian 2`, there exist uniformly continuous
nonlinearities $f, g : \mathbb{R} \to \mathbb{R}$ with polynomial growth $|f(z)| \le 1 + |z|$ and
$|g(z)| \le C_g (1 + |z|)$, a bounded nonnegative potential $a \equiv 0 \in L^\infty(\mathbb{T}^2)$,
and an integrable nonpositive kernel $w \equiv -1 \in L^1(\mathbb{T}^2)$ such that
`IsWeakChoquardPekarGeneralSolution op a w f g u` fails for every $u \in \mathscr{E}$. Thus the
sign/coercivity assumptions in `thm_choquard_pekar_general` cannot be dropped. -/
theorem erratum_thm16_general_missing_sign
    (op : EllipticHeatKernelOperator (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (UnitAddTorus.FlatRiemannian 2)) :
    ∃ (a w : UnitAddTorus.FlatRiemannian 2 → ℝ) (f g : ℝ → ℝ) (Cf Cg : ℝ),
      MemLp a ∞ (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)), 0 ≤ a x) ∧
      Integrable w (TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)) ∧
      (∀ᵐ x ∂(TauCeti.riemannianVolume (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (UnitAddTorus.FlatRiemannian 2)), w x ≤ 0) ∧
      UniformContinuous f ∧ UniformContinuous g ∧
      (∀ z : ℝ, |f z| ≤ Cf * (1 + |z| ^ (1 : ℝ))) ∧
      (∀ z : ℝ, |g z| ≤ Cg * (1 + |z| ^ ((2 : ℝ) - 1))) ∧
      ∀ u : op.Energy, ¬ IsWeakChoquardPekarGeneralSolution op a w f g u := by
  set μ := TauCeti.riemannianVolume flatTorus2Model FlatTorus2
  have : IsProbabilityMeasure μ := isProbabilityMeasure_flatTorus2Vol
  let c₁ : Lp ℝ 2 μ := (memLp_const (μ := μ) (p := 2) (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let u₁ : op.Energy := op.resolvent 0 le_rfl c₁
  have hc₁_ae : (c₁ : FlatTorus2 → ℝ) =ᵐ[μ] (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp _
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := FlatTorus2)).isBounded
  set cmin : ℝ := (1 / op.gaussConst₁) * Real.exp (-2 * op.gaussConst₂ * D ^ 2)
  have hcmin_pos : 0 < cmin := by
    have := op.gaussConst₁_pos; positivity
  set δ : ℝ := (1 / 2 : ℝ) * cmin
  have hδ_pos : 0 < δ := by positivity
  have hu₁_ge : ∀ᵐ x ∂μ, δ ≤ op.toL2 u₁ x := by
    have hae := op.resolvent_ae_eq_lintegral 0 le_rfl c₁
      (by filter_upwards [hc₁_ae] with x hx; linarith)
    filter_upwards [hae] with x hx
    have hlow_int : ENNReal.ofReal δ ≤ ENNReal.ofReal (op.toL2 u₁ x) := by
      rw [hx]
      have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦
        Set.mem_Ioi.mpr (by linarith [ht.1])
      refine le_trans ?_ (lintegral_mono_set hsub)
      have hpt : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ENNReal.ofReal cmin ≤
          ENNReal.ofReal (Real.exp (-0 * t)) *
            ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) * ENNReal.ofReal (c₁ y) ∂μ := by
        intro t ht
        simp only [neg_zero, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul]
        have hy_le : ∀ᵐ y ∂μ, ENNReal.ofReal cmin ≤
            ENNReal.ofReal (op.heatKernel t x y) * ENNReal.ofReal (c₁ y) := by
          filter_upwards [hc₁_ae] with y hy
          rw [hy, ENNReal.ofReal_one, mul_one]
          refine ENNReal.ofReal_le_ofReal ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          have hkt := op.heatKernel_lower ht_pos ht.2 x y
          have ha1 := op.gaussConst₁_pos
          have ha2 := op.gaussConst₂_pos
          have hdist : dist x y ≤ D := hD (Set.mem_univ x) (Set.mem_univ y)
          have hD_nn : 0 ≤ D := dist_nonneg.trans hdist
          have hcoef : 1 / op.gaussConst₁ ≤ 1 / (op.gaussConst₁ * t) :=
            one_div_le_one_div_of_le (mul_pos ha1 ht_pos) (by nlinarith [ht.2])
          have hexp : Real.exp (-2 * op.gaussConst₂ * D ^ 2) ≤
              Real.exp (-op.gaussConst₂ * dist x y ^ 2 / t) := by
            apply Real.exp_le_exp.mpr
            have hsq : dist x y ^ 2 ≤ D ^ 2 :=
              sq_le_sq' (by linarith [dist_nonneg (x := x) (y := y)]) hdist
            have h1 : op.gaussConst₂ * dist x y ^ 2 ≤ op.gaussConst₂ * D ^ 2 :=
              mul_le_mul_of_nonneg_left hsq ha2.le
            have h2 : op.gaussConst₂ * D ^ 2 ≤ 2 * op.gaussConst₂ * D ^ 2 * t := by
              nlinarith [ht.1, mul_nonneg ha2.le (sq_nonneg D)]
            rw [le_div_iff₀ ht_pos]
            linarith
          exact (mul_le_mul hcoef hexp (Real.exp_pos _).le
            (div_nonneg zero_le_one (mul_pos ha1 ht_pos).le)).trans hkt
        calc ENNReal.ofReal cmin = ∫⁻ _ : FlatTorus2, ENNReal.ofReal cmin ∂μ := by
              rw [lintegral_const, measure_univ, mul_one]
          _ ≤ ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) * ENNReal.ofReal (c₁ y) ∂μ :=
              lintegral_mono_ae hy_le
      calc ENNReal.ofReal δ = ENNReal.ofReal cmin * volume (Set.Icc (1 / 2 : ℝ) 1) := by
            rw [Real.volume_Icc, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
              ← ENNReal.ofReal_mul hcmin_pos.le, mul_comm]
        _ = ∫⁻ _ in Set.Icc (1 / 2 : ℝ) 1, ENNReal.ofReal cmin := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ t in Set.Icc (1 / 2 : ℝ) 1, ENNReal.ofReal (Real.exp (-0 * t)) *
              ∫⁻ y, ENNReal.ofReal (op.heatKernel t x y) * ENNReal.ofReal (c₁ y) ∂μ :=
            setLIntegral_mono' measurableSet_Icc hpt
    exact (ENNReal.ofReal_le_ofReal_iff (by
      by_contra hneg
      have h0 : ENNReal.ofReal (op.toL2 u₁ x) = 0 := ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)
      rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hlow_int
      linarith)).mp hlow_int
  set α : ℝ := 1 / δ
  have hα_pos : 0 < α := by positivity
  let a : FlatTorus2 → ℝ := fun _ ↦ 0
  let w : FlatTorus2 → ℝ := fun _ ↦ -1
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun z ↦ -1 - α * |z|
  refine ⟨a, w, f, g, 1, 1 + α, memLp_const 0, Eventually.of_forall fun _ ↦ le_rfl,
    integrable_const (-1), Eventually.of_forall fun _ ↦ by norm_num, uniformContinuous_const,
    ?_, fun z ↦ by simp [f], fun z ↦ ?_, fun u hsol ↦ ?_⟩
  · have hlip : LipschitzWith ⟨α, hα_pos.le⟩ g := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g, Real.dist_eq]
      have h1 : (-1 - α * |x|) - (-1 - α * |y|) = α * (|y| - |x|) := by ring
      rw [h1, abs_mul, abs_of_pos hα_pos]
      exact mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using abs_abs_sub_abs_le y x)
        hα_pos.le
    exact hlip.uniformContinuous
  · simp only [g, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    rw [abs_of_neg (by nlinarith [abs_nonneg z])]
    nlinarith [abs_nonneg z]
  · have htest := hsol.eq u₁
    have hlhs : ⟪u, u₁⟫_ℝ + ∫ x, a x * op.toL2 u x * op.toL2 u₁ x ∂μ =
        ∫ x, op.toL2 u x ∂μ := by
      have ha0 : ∫ x, a x * op.toL2 u x * op.toL2 u₁ x ∂μ = 0 := by simp [a]
      rw [ha0, add_zero, real_inner_comm]
      have hres := op.resolvent_inner_eq 0 le_rfl c₁ u
      change ⟪u₁, u⟫_ℝ + 0 * ⟪op.toL2 u₁, op.toL2 u⟫_ℝ = ⟪c₁, op.toL2 u⟫_ℝ at hres
      rw [zero_mul, add_zero] at hres
      rw [hres, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hc₁_ae] with x hx
      simp [RCLike.inner_apply, hx]
    have hconv : ∀ x : FlatTorus2, torusConv w (fun y ↦ f (op.toL2 u y)) x = -1 := fun x ↦ by
      rw [torusConv_def]
      simp [w, f]
    have hrhs_eq : (fun x ↦ torusConv w (fun y ↦ f (op.toL2 u y)) x * g (op.toL2 u x) *
        op.toL2 u₁ x) = fun x ↦ (1 + α * |op.toL2 u x|) * op.toL2 u₁ x := by
      ext x; rw [hconv x]; dsimp only [g]; ring
    have hu_int : Integrable (fun x ↦ |op.toL2 u x|) μ :=
      ((Lp.memLp (op.toL2 u)).integrable one_le_two).abs
    have hrhs_int : Integrable (fun x ↦ (1 + α * |op.toL2 u x|) * op.toL2 u₁ x) μ := by
      have h1 : Integrable (fun x ↦ op.toL2 u₁ x) μ :=
        (Lp.memLp (op.toL2 u₁)).integrable one_le_two
      have h2 : Integrable (fun x ↦ |op.toL2 u x| * op.toL2 u₁ x) μ :=
        ((Lp.memLp (op.toL2 u)).abs).integrable_mul (Lp.memLp (op.toL2 u₁))
      refine (h1.add (h2.const_mul α)).congr (Eventually.of_forall fun x ↦ ?_)
      simp only [Pi.add_apply]; ring
    have hlow_int : ∫ x, (δ + |op.toL2 u x|) ∂μ ≤
        ∫ x, (1 + α * |op.toL2 u x|) * op.toL2 u₁ x ∂μ := by
      refine integral_mono_ae ((integrable_const δ).add hu_int) hrhs_int ?_
      filter_upwards [hu₁_ge] with x hx
      have hmul : (1 + α * |op.toL2 u x|) * δ ≤ (1 + α * |op.toL2 u x|) * op.toL2 u₁ x :=
        mul_le_mul_of_nonneg_left hx (by positivity)
      have hsimp : (1 + α * |op.toL2 u x|) * δ = δ + |op.toL2 u x| := by
        dsimp only [α]; field_simp [hδ_pos.ne']
      linarith
    have hleft_le : ∫ x, op.toL2 u x ∂μ ≤ ∫ x, |op.toL2 u x| ∂μ :=
      integral_mono ((Lp.memLp (op.toL2 u)).integrable one_le_two) hu_int fun x ↦ le_abs_self _
    have hdelta_eq : ∫ x, (δ + |op.toL2 u x|) ∂μ = δ + ∫ x, |op.toL2 u x| ∂μ := by
      rw [integral_add (integrable_const δ) hu_int, integral_const, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_smul]
    rw [hlhs, hrhs_eq] at htest
    linarith

end ChoquardGeneralErratum

end Papers.arxiv_2202_09628
