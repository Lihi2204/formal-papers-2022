module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Bailleul, H. Eulry, T. Robert,
   "Variational methods for some singular stochastic elliptic PDEs", arXiv:2202.09628v2,
   https://arxiv.org/abs/2202.09628. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.BartschFountain
public import PaperLib.Analysis.CalculusOfVariations.HalfBallLinking
public import Papers.arxiv_2202_09628.EnergyRegularity
public import Papers.arxiv_2202_09628.SpectralDecomposition

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Mountain Pass Minimax Principles and the Palais-Smale Condition (`arXiv:2202.09628v2`)

Formalization of Section 3.2 and Section 3.3 of I. Bailleul, H. Eulry, and T. Robert,
*Variational methods for some singular stochastic elliptic PDEs* (`arXiv:2202.09628v2`).

## Main declarations

- `Papers.arxiv_2202_09628.thm_rabinowitz_linking`,
  `Papers.arxiv_2202_09628.thm_rabinowitz_linking_low_high`: Rabinowitz's linking theorem on
  the spectral decompositions $\mathscr{E} = \mathscr{E}_{\le k} \oplus \mathscr{E}_{> k}$ and
  $\mathscr{E} = \mathrm{lowSubspace}\,N \oplus \mathrm{highSubspace}\,N$ of $\Phi$.
- `Papers.arxiv_2202_09628.thm_bartsch_fountain`: Bartsch's fountain theorem specialized to
  the energy functional $\Phi$ on $\mathscr{E}_{\le n} \oplus \mathscr{E}_{> n}$ for odd
  nonlinearities $f$.
- `Papers.arxiv_2202_09628.exists_superquadratic_lower_bound_primitiveF_of_params`,
  `Papers.arxiv_2202_09628.exists_superquadratic_lower_bound_primitiveF`: global superquadratic
  lower bound $F(x, z) \ge c_1 |z|^\gamma - c_2$ derived from the Ambrosetti-Rabinowitz condition
  under `SatisfiesAssumptionARepaired`.
- `Papers.arxiv_2202_09628.exists_primitiveF_le_quad_add_rpow`: small- and large-$z$ primitive
  estimate $|F(x, z)| \le \theta |z|^2 + c_\theta |z|^\ell$ under `SatisfiesAssumptionA`.
- `Papers.arxiv_2202_09628.isPalaisSmale_energyFunctional_of_spectralDecomposition`,
  `Papers.arxiv_2202_09628.potential_PS`,
  `Papers.arxiv_2202_09628.potential_PS_unshifted`: verification of the global Palais-Smale
  condition $(\mathrm{PS})_b$ for all $b \in \mathbb{R}$ on $\mathscr{E}$.

## Source correspondence

- `main.tex` (`arXiv:2202.09628v2`):
  - Section 3.2, Rabinowitz's linking theorem (, lines 906–918):
    `thm_rabinowitz_linking`, `thm_rabinowitz_linking_low_high`.
  - Section 3.2, Bartsch's fountain theorem (, lines 927–935):
    `thm_bartsch_fountain`.
  - Section 3.3, Ambrosetti-Rabinowitz primitive lower bound (`\eqref{EqInequalityF}`,
    lines 978–982): `exists_superquadratic_lower_bound_primitiveF_of_params`,
    `exists_superquadratic_lower_bound_primitiveF`.
  - Section 3.4, combined quadratic-power primitive bound (line 1063):
    `exists_primitiveF_le_quad_add_rpow`.
  - Section 3.3, Palais-Smale property (, lines 971–1029):
    `isPalaisSmale_energyFunctional_of_spectralDecomposition`, `potential_PS`,
    `potential_PS_unshifted`.

## Formalization notes

See `Papers/arxiv_2202_09628/README.md` (`## Formalization Notes`) for:
1. Replacing $\inf_{\rho \in \Gamma} \|\Phi \circ \rho\|_\infty$ in  (`main.tex`
   line 913) by the signed minimax value `CalculusOfVariations.linkingMinimaxLevel`
   ($\inf_{\rho \in \Gamma} \sup_{\mathcal{B}_{r_2}} (\Phi \circ \rho)$).
2. Strengthening literal Assumption (A) to `SatisfiesAssumptionARepaired` (excluding $f \equiv 0$)
   in `\eqref{EqInequalityF}` and .
-/

public section

open Bundle Filter MeasureTheory Metric PaperLib.CalculusOfVariations Set Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

/-! ### 1. Rabinowitz linking and Bartsch fountain theorems on $\mathscr{E}$ (Section 3.2) -/

section MinimaxOnEnergy

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private lemma exists_energyFunctional_le_on_ball (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (R : ℝ) :
    ∃ M : ℝ, ∀ u : op.Energy, ‖u‖ ≤ R → energyFunctional op a f u ≤ M := by
  let μ := TauCeti.riemannianVolume I S
  obtain ⟨Ca, hCa_nn, hCa⟩ := exists_abs_quadPotential_le op hp ha
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    have hC_nn : 0 ≤ C :=
      nonneg_of_mul_nonneg_left ((abs_nonneg (f x₀ 0)).trans (hgrow x₀ 0))
        (by linarith [Real.rpow_nonneg (abs_nonneg 0) r])
    let q₀ : ℝ := max 2 (r + 1)
    have hq₀_two : 2 ≤ q₀ := le_max_left 2 (r + 1)
    have hq₀_one : 1 < q₀ := lt_of_lt_of_le one_lt_two hq₀_two
    have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_one
    have hq : 1 < ENNReal.ofReal q₀ := by
      rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hq₀_pos]
    have hq_top : ENNReal.ofReal q₀ ≠ ∞ := ENNReal.ofReal_ne_top
    let hfact : Fact (1 ≤ ENNReal.ofReal q₀) := ⟨hq.le⟩
    let T := op.toLq (ENNReal.ofReal q₀) hq hq_top
    let R' : ℝ := max R 0
    have hR'_nn : 0 ≤ R' := le_max_right R 0
    let K_F : ℝ := C * (1 + 1 / (r + 1))
    have hK_F_nn : 0 ≤ K_F := by positivity
    let M : ℝ := ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Ca) * R' ^ 2 +
      K_F * (μ.real univ + (‖T‖ * R') ^ q₀)
    refine ⟨M, fun u hu ↦ ?_⟩
    have huR' : ‖u‖ ≤ R' := hu.trans (le_max_left R 0)
    rw [energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hr hgrow u]
    have hquad : (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * quadPotential op a u u ≤
        ((1 / 2 : ℝ) + (1 / 2 : ℝ) * Ca) * R' ^ 2 := by
      have h1 : ‖u‖ ^ 2 ≤ R' ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) huR'
      have h2 : quadPotential op a u u ≤ Ca * R' ^ 2 := by
        calc quadPotential op a u u
            ≤ |quadPotential op a u u| := le_abs_self _
          _ ≤ Ca * ‖u‖ * ‖u‖ := hCa u u
          _ ≤ Ca * R' * R' := by
              gcongr
          _ = Ca * R' ^ 2 := by ring
      linarith
    have hprim : -∫ x, primitiveF f x (op.toL2 u x) ∂μ ≤
        K_F * (μ.real univ + (‖T‖ * R') ^ q₀) := by
      let uq := T u
      have huq_rpow : Integrable (fun x ↦ |uq x| ^ q₀) μ := by
        have h := (Lp.memLp uq).integrable_norm_rpow (zero_lt_one.trans hq).ne' hq_top
        simpa only [ENNReal.toReal_ofReal hq₀_pos.le, Real.norm_eq_abs] using h
      have hint_rpow : ∫ x, |uq x| ^ q₀ ∂μ = ‖uq‖ ^ q₀ := by
        have hof : ∫⁻ x, ‖uq x‖ₑ ^ q₀ ∂μ = ENNReal.ofReal (∫ x, |uq x| ^ q₀ ∂μ) := by
          rw [lintegral_congr fun _ ↦ by
            rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq₀_pos.le]]
          exact (ofReal_integral_eq_lintegral_ofReal huq_rpow
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
        have hnn : 0 ≤ ∫ x, |uq x| ^ q₀ ∂μ :=
          integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
        rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq).ne' hq_top
          (Lp.aestronglyMeasurable uq), ENNReal.toReal_ofReal hq₀_pos.le, hof, ENNReal.toReal_rpow,
          ← ENNReal.rpow_mul, one_div_mul_cancel hq₀_pos.ne', ENNReal.rpow_one,
          ENNReal.toReal_ofReal hnn]
      have hae : (fun x ↦ primitiveF f x (op.toL2 u x)) =ᵐ[μ]
          fun x ↦ primitiveF f x (uq x) := by
        filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u] with x hx
        rw [hx]
      have hpt : ∀ x : S, |primitiveF f x (uq x)| ≤ K_F * (1 + |uq x| ^ q₀) := fun x ↦ by
        have hz1 : |uq x| ≤ 1 + |uq x| ^ q₀ := by
          rcases le_or_gt |uq x| 1 with hz | hz
          · linarith [Real.rpow_nonneg (abs_nonneg (uq x)) q₀]
          · have hle := Real.rpow_le_rpow_of_exponent_le hz.le hq₀_one.le
            rw [Real.rpow_one] at hle
            linarith
        have hzr : |uq x| ^ (r + 1) ≤ 1 + |uq x| ^ q₀ := by
          rcases le_or_gt |uq x| 1 with hz | hz
          · have h1 : |uq x| ^ (r + 1) ≤ 1 :=
              (Real.rpow_le_rpow (abs_nonneg _) hz (by linarith)).trans_eq (Real.one_rpow _)
            linarith [Real.rpow_nonneg (abs_nonneg (uq x)) q₀]
          · have hle := Real.rpow_le_rpow_of_exponent_le hz.le (le_max_right 2 (r + 1))
            linarith
        calc |primitiveF f x (uq x)|
            ≤ C * (|uq x| + |uq x| ^ (r + 1) / (r + 1)) :=
              abs_primitiveF_le hr hgrow x
                ((hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable) (uq x)
          _ ≤ C * ((1 + |uq x| ^ q₀) + (1 + |uq x| ^ q₀) / (r + 1)) := by
              have : 0 < r + 1 := by linarith
              gcongr
          _ = K_F * (1 + |uq x| ^ q₀) := by dsimp only [K_F]; ring
      have hint_u := (integrable_primitiveF_comp op hf_cont hr hgrow u).congr hae
      have hdom : Integrable (fun x ↦ K_F * (1 + |uq x| ^ q₀)) μ :=
        ((integrable_const 1).add huq_rpow).const_mul K_F
      have habs_int : |∫ x, primitiveF f x (op.toL2 u x) ∂μ| ≤
          K_F * (μ.real univ + ‖uq‖ ^ q₀) := by
        rw [integral_congr_ae hae]
        calc |∫ x, primitiveF f x (uq x) ∂μ|
            ≤ ∫ x, |primitiveF f x (uq x)| ∂μ := abs_integral_le_integral_abs
          _ ≤ ∫ x, K_F * (1 + |uq x| ^ q₀) ∂μ := integral_mono hint_u.norm hdom hpt
          _ = K_F * (μ.real univ + ‖uq‖ ^ q₀) := by
              rw [integral_const_mul, integral_add (integrable_const 1) huq_rpow, integral_const,
                smul_eq_mul, mul_one, hint_rpow]
      have huq_le : ‖uq‖ ^ q₀ ≤ (‖T‖ * R') ^ q₀ := by
        refine Real.rpow_le_rpow (norm_nonneg _) ?_ hq₀_pos.le
        exact (T.le_opNorm u).trans (mul_le_mul_of_nonneg_left huR' (norm_nonneg T))
      linarith [neg_abs_le (∫ x, primitiveF f x (op.toL2 u x) ∂μ),
        mul_le_mul_of_nonneg_left huq_le hK_F_nn]
    dsimp only [M]
    linarith
  · have : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨((1 / 2 : ℝ) + (1 / 2 : ℝ) * Ca) * (max R 0) ^ 2, fun u hu ↦ ?_⟩
    rw [energyFunctional_def,
      integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ IsEmpty.elim ‹IsEmpty S› x), add_zero]
    have huR' : ‖u‖ ≤ max R 0 := hu.trans (le_max_left R 0)
    have hsq : ‖u‖ ^ 2 ≤ (max R 0) ^ 2 := sq_le_sq' (by linarith [norm_nonneg u]) huR'
    nlinarith [sq_nonneg (max R 0)]

/-- **Rabinowitz's linking theorem on `lowSubspace N ⊕ highSubspace N`**:
for any cutoff $N \in \mathbb{N}$ (including $N = 0$, corresponding to $m = -1$ when all eigenvalues
are strictly positive), if $0 < r_1 < r_2$, $y_0 \in \mathrm{highSubspace}\,N$ has $\|y_0\| = r_1$,
$\Phi$ separates the relative boundary $\partial\mathcal{B}_{r_2}$ strictly below the sphere
$S_{r_1} \cap \mathrm{highSubspace}\,N$, and $\Phi$ satisfies $(\mathrm{PS})_b$ at the signed
minimax value $b = \mathrm{linkingMinimaxLevel}\,\Phi\,(\mathrm{lowSubspace}\,N)\,y_0\,r_2$, then
$b$ is a critical value of $\Phi$ attained at a weak solution $u \in \mathscr{E}$. -/
theorem thm_rabinowitz_linking_low_high {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ} {r C : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    (N : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : op.Energy}
    (hy₀ : y₀ ∈ sd.highSubspace N) (hy₀_norm : ‖y₀‖ = r₁)
    (hbdd : BddBelow (energyFunctional op a f '' {z ∈ sd.highSubspace N | ‖z‖ = r₁}))
    (hsep : sSup (energyFunctional op a f '' linkingHalfBallBoundary (sd.lowSubspace N) y₀ r₂) <
      sInf (energyFunctional op a f '' {z ∈ sd.highSubspace N | ‖z‖ = r₁}))
    (hps : TauCeti.IsPalaisSmaleAt (energyFunctional op a f)
      (linkingMinimaxLevel (energyFunctional op a f) (sd.lowSubspace N) y₀ r₂)) :
    ∃ u : op.Energy,
      energyFunctional op a f u =
        linkingMinimaxLevel (energyFunctional op a f) (sd.lowSubspace N) y₀ r₂ ∧
      IsWeakSolution op a f u ∧
      sInf (energyFunctional op a f '' {z ∈ sd.highSubspace N | ‖z‖ = r₁}) ≤
        energyFunctional op a f u := by
  have _ : FiniteDimensional ℝ (sd.lowSubspace N) := sd.finiteDimensional_lowSubspace N
  obtain ⟨u, hval, hcrit, hlb⟩ :=
    rabinowitz_linking_of_sSup_lt_sInf (sd.isCompl_lowSubspace_highSubspace N)
      (sd.isClosed_highSubspace N) hr₁ hr₁₂ hy₀ hy₀_norm
      (contDiff_energyFunctional op hp ha hf_cont hr hgrow) hbdd hsep hps
  exact ⟨u, hval, isWeakSolution_of_fderiv_eq_zero op hp ha hf_cont hr hgrow hcrit, hlb⟩

/-- **Rabinowitz's linking theorem on $\mathscr{E}_{\le k} \oplus \mathscr{E}_{> k}$**:
specialization of Rabinowitz's linking theorem to the spectral subspaces
`sd.subspaceLE k` and `sd.subspaceGT k` ($k \in \mathbb{N}$), using the signed minimax value
`CalculusOfVariations.linkingMinimaxLevel` (see `README.md`, `## Formalization Notes`). -/
theorem thm_rabinowitz_linking {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ} {r C : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    (k : ℕ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : op.Energy}
    (hy₀ : y₀ ∈ sd.subspaceGT k) (hy₀_norm : ‖y₀‖ = r₁)
    (hbdd : BddBelow (energyFunctional op a f '' {z ∈ sd.subspaceGT k | ‖z‖ = r₁}))
    (hsep : sSup (energyFunctional op a f '' linkingHalfBallBoundary (sd.subspaceLE k) y₀ r₂) <
      sInf (energyFunctional op a f '' {z ∈ sd.subspaceGT k | ‖z‖ = r₁}))
    (hps : TauCeti.IsPalaisSmaleAt (energyFunctional op a f)
      (linkingMinimaxLevel (energyFunctional op a f) (sd.subspaceLE k) y₀ r₂)) :
    ∃ u : op.Energy,
      energyFunctional op a f u =
        linkingMinimaxLevel (energyFunctional op a f) (sd.subspaceLE k) y₀ r₂ ∧
      IsWeakSolution op a f u ∧
      sInf (energyFunctional op a f '' {z ∈ sd.subspaceGT k | ‖z‖ = r₁}) ≤
        energyFunctional op a f u := by
  simp only [SpectralDecomposition.subspaceLE_eq_lowSubspace,
    SpectralDecomposition.subspaceGT_eq_highSubspace] at hy₀ hbdd hsep hps ⊢
  exact thm_rabinowitz_linking_low_high sd hp ha hf_cont hr hgrow (k + 1) hr₁ hr₁₂ hy₀ hy₀_norm
    hbdd hsep hps

/-- **Bartsch's fountain theorem on $\mathscr{E}_{\le n} \oplus \mathscr{E}_{> n}$**: if $f$ is
odd in $z$, $\Phi$ satisfies $(\mathrm{PS})_b$ for all
$b \in \mathbb{R}$, and $0 < r_{1,n} < r_{2,n}$ satisfy $\Phi \le 0$ on
$\{u \in \mathscr{E}_{\le n} \mid \|u\|_{\mathscr{E}} = r_{2,n}\}$ and
$\inf_{u \in \mathscr{E}_{> n}, \|u\|_{\mathscr{E}} = r_{1,n}} \Phi(u) \to +\infty$, then $\Phi$
admits a sequence of critical points (weak solutions) whose energy values diverge to $+\infty$. -/
theorem thm_bartsch_fountain {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ} {r C : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    (hodd : ∀ (x : S) (z : ℝ), f x (-z) = -f x z)
    (hps : TauCeti.IsPalaisSmale (energyFunctional op a f))
    {r₁ r₂ : ℕ → ℝ} (hr_pos : ∀ n, 0 < r₁ n ∧ r₁ n < r₂ n)
    (hbdry : ∀ n, ∀ u ∈ sd.subspaceLE n, ‖u‖ = r₂ n → energyFunctional op a f u ≤ 0)
    (hinner : ∀ M : ℝ, ∃ N : ℕ, ∀ n ≥ N, ∀ u ∈ sd.subspaceGT n, ‖u‖ = r₁ n →
      M ≤ energyFunctional op a f u) :
    ∃ u : ℕ → op.Energy,
      (∀ n, IsWeakSolution op a f (u n)) ∧
      Tendsto (fun n ↦ energyFunctional op a f (u n)) atTop atTop := by
  have hY_fin : ∀ n, FiniteDimensional ℝ (sd.subspaceLE n) := fun n ↦ by
    rw [sd.subspaceLE_eq_lowSubspace]; exact sd.finiteDimensional_lowSubspace (n + 1)
  have hcompl : ∀ n, IsCompl (sd.subspaceLE n) (sd.subspaceGT n) := fun n ↦ by
    rw [sd.subspaceLE_eq_lowSubspace, sd.subspaceGT_eq_highSubspace]
    exact sd.isCompl_lowSubspace_highSubspace (n + 1)
  have hZ_closed : ∀ n, IsClosed (sd.subspaceGT n : Set op.Energy) := fun n ↦ by
    rw [sd.subspaceGT_eq_highSubspace]; exact sd.isClosed_highSubspace (n + 1)
  have hdim : ∀ n, Module.finrank ℝ (sd.subspaceLE n) <
      Module.finrank ℝ (sd.subspaceLE (n + 1)) := fun n ↦ by
    rw [sd.subspaceLE_eq_lowSubspace, sd.subspaceLE_eq_lowSubspace,
      sd.finrank_lowSubspace, sd.finrank_lowSubspace]
    omega
  obtain ⟨u, hu_crit, hu_lim⟩ := bartsch_fountain_of_bddAbove_ball
    (contDiff_energyFunctional op hp ha hf_cont hr hgrow)
    (energyFunctional_neg_of_odd op a hodd) hps
    (exists_energyFunctional_le_on_ball op hp ha hf_cont hr hgrow)
    hY_fin hcompl hZ_closed hdim hr_pos hbdry hinner
  exact ⟨u, fun n ↦ isWeakSolution_of_fderiv_eq_zero op hp ha hf_cont hr hgrow (hu_crit n), hu_lim⟩

end MinimaxOnEnergy

/-! ### 2. Superquadratic & polynomial primitive bounds under Assumption (A) (Sections 3.3–3.4) -/

section AssumptionABounds

/-- **Global superquadratic primitive lower bound** from a small-$z$ lower bound `-M ≤ F(x, z)`
on `|z| < k` ($M \ge 0$), without requiring global nonnegativity `F ≥ 0`. -/
theorem exists_superquadratic_lower_bound_primitiveF_of_small_lower {S : Type*}
    {f : S → ℝ → ℝ} (hf_cont : ∀ x : S, Continuous (f x)) {M k γ c₀ : ℝ} (hM_nn : 0 ≤ M)
    (hk : 0 < k) (hγ : 2 < γ) (hc₀ : 0 < c₀)
    (hF_small : ∀ (x : S) (z : ℝ), |z| < k → -M ≤ primitiveF f x z)
    (hbase : ∀ x : S, c₀ ≤ primitiveF f x k ∧ c₀ ≤ primitiveF f x (-k))
    (har : ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z) :
    let c₁ := c₀ * k ^ (-γ)
    0 < c₁ ∧ ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - (c₀ + M) ≤ primitiveF f x z := by
  let c₁ : ℝ := c₀ * k ^ (-γ)
  have hk_rpow_pos : 0 < k ^ (-γ) := Real.rpow_pos_of_pos hk (-γ)
  have hc₁ : 0 < c₁ := mul_pos hc₀ hk_rpow_pos
  refine ⟨hc₁, fun x z ↦ ?_⟩
  have hfx : Continuous (f x) := hf_cont x
  have hF_deriv : ∀ w : ℝ, HasDerivAt (primitiveF f x) (f x w) w := fun w ↦ by
    rw [show primitiveF f x = fun u ↦ ∫ r in (0 : ℝ)..u, f x r from funext (primitiveF_def f x)]
    exact (intervalIntegral.integral_hasStrictDerivAt_right (hfx.intervalIntegrable 0 w)
      (hfx.stronglyMeasurableAtFilter volume (𝓝 w)) hfx.continuousAt).hasDerivAt
  have hpow_split : ∀ s : ℝ, 0 < s → s ^ (-γ) = s * s ^ (-γ - 1) := fun s hs ↦ by
    calc s ^ (-γ)
        = s ^ ((1 : ℝ) + (-γ - 1)) := by congr 1; ring
      _ = s ^ (1 : ℝ) * s ^ (-γ - 1) := Real.rpow_add hs 1 (-γ - 1)
      _ = s * s ^ (-γ - 1) := by rw [Real.rpow_one]
  have hpos_ray : ∀ t : ℝ, k ≤ t → c₁ * t ^ γ ≤ primitiveF f x t := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ primitiveF f x s * s ^ (-γ)
    have hg_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt g ((s * f x s - γ * primitiveF f x s) * s ^ (-γ - 1)) s := fun s hs ↦ by
      have hd1 := hF_deriv s
      have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ (-γ)) ((-γ) * s ^ (-γ - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.ne')
      refine (hd1.mul hd2).congr_deriv ?_
      rw [hpow_split s hs]; ring
    have hg_cont : ContinuousOn g (Set.Ici k) := fun s (hs : k ≤ s) ↦
      (hg_deriv s (hk.trans_le hs)).continuousAt.continuousWithinAt
    have hg_mono : MonotoneOn g (Set.Ici k) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici k) hg_cont
        (f' := fun s ↦ (s * f x s - γ * primitiveF f x s) * s ^ (-γ - 1))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact (hg_deriv s (hk.trans hs)).hasDerivWithinAt
      · rw [interior_Ici] at hs
        have hks : k ≤ |s| := hs.le.trans (le_abs_self s)
        have hsub : 0 ≤ s * f x s - γ * primitiveF f x s := sub_nonneg.mpr (har x s hks)
        exact mul_nonneg hsub (Real.rpow_nonneg (hk.trans hs).le _)
    have hgk_le : g k ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
    have ht_pos : 0 < t := hk.trans_le ht
    have hgt_mul : g t * t ^ γ = primitiveF f x t := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc c₁ * t ^ γ
        = (c₀ * k ^ (-γ)) * t ^ γ := rfl
      _ ≤ (primitiveF f x k * k ^ (-γ)) * t ^ γ := by
          gcongr
          exact (hbase x).1
      _ = g k * t ^ γ := rfl
      _ ≤ g t * t ^ γ := mul_le_mul_of_nonneg_right hgk_le (Real.rpow_nonneg ht_pos.le γ)
      _ = primitiveF f x t := hgt_mul
  have hneg_ray : ∀ t : ℝ, k ≤ t → c₁ * t ^ γ ≤ primitiveF f x (-t) := fun t ht ↦ by
    let g : ℝ → ℝ := fun s ↦ primitiveF f x (-s) * s ^ (-γ)
    have hg_deriv : ∀ s : ℝ, 0 < s →
        HasDerivAt g (((-s) * f x (-s) - γ * primitiveF f x (-s)) * s ^ (-γ - 1)) s := fun s hs ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ primitiveF f x (-u)) (-f x (-s)) s := by
        have hc := HasDerivAt.comp s (hF_deriv (-s)) (hasDerivAt_neg s)
        simpa only [Function.comp_def, mul_neg, mul_one] using hc
      have hd2 : HasDerivAt (fun u : ℝ ↦ u ^ (-γ)) ((-γ) * s ^ (-γ - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inl hs.ne')
      refine (hd1.mul hd2).congr_deriv ?_
      rw [hpow_split s hs]; ring
    have hg_cont : ContinuousOn g (Set.Ici k) := fun s (hs : k ≤ s) ↦
      (hg_deriv s (hk.trans_le hs)).continuousAt.continuousWithinAt
    have hg_mono : MonotoneOn g (Set.Ici k) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici k) hg_cont
        (f' := fun s ↦ ((-s) * f x (-s) - γ * primitiveF f x (-s)) * s ^ (-γ - 1))
        (fun s hs ↦ ?_) (fun s hs ↦ ?_)
      · rw [interior_Ici] at hs
        exact (hg_deriv s (hk.trans hs)).hasDerivWithinAt
      · rw [interior_Ici] at hs
        have hks : k ≤ |-s| := by rw [abs_neg]; exact hs.le.trans (le_abs_self s)
        have hsub : 0 ≤ (-s) * f x (-s) - γ * primitiveF f x (-s) :=
          sub_nonneg.mpr (har x (-s) hks)
        exact mul_nonneg hsub (Real.rpow_nonneg (hk.trans hs).le _)
    have hgk_le : g k ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht ht
    have ht_pos : 0 < t := hk.trans_le ht
    have hgt_mul : g t * t ^ γ = primitiveF f x (-t) := by
      dsimp only [g]
      rw [mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    calc c₁ * t ^ γ
        = (c₀ * k ^ (-γ)) * t ^ γ := rfl
      _ ≤ (primitiveF f x (-k) * k ^ (-γ)) * t ^ γ := by
          gcongr
          exact (hbase x).2
      _ = g k * t ^ γ := rfl
      _ ≤ g t * t ^ γ := mul_le_mul_of_nonneg_right hgk_le (Real.rpow_nonneg ht_pos.le γ)
      _ = primitiveF f x (-t) := hgt_mul
  rcases le_or_gt k |z| with hkz | hkz
  · rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz] at hkz ⊢
      linarith [hpos_ray z hkz]
    · rw [abs_of_nonpos hz] at hkz ⊢
      have h := hneg_ray (-z) hkz
      rw [neg_neg] at h
      linarith
  · have hz_pow : c₁ * |z| ^ γ ≤ c₀ := by
      calc c₁ * |z| ^ γ
          ≤ c₁ * k ^ γ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (abs_nonneg z) hkz.le (by linarith)) hc₁.le
        _ = c₀ * (k ^ (-γ) * k ^ γ) := by dsimp only [c₁]; ring
        _ = c₀ := by rw [← Real.rpow_add hk, neg_add_cancel, Real.rpow_zero, mul_one]
    linarith [hF_small x z hkz]

/-- **Global superquadratic primitive lower bound (`\eqref{EqInequalityF}`) with explicit
parameters**: if $f(x, \cdot)$ is continuous, $F \ge 0$, $F(x, \pm k) \ge c_0 > 0$, and
$\gamma F(x, z) \le z f(x, z)$ for $|z| \ge k$ ($k > 0$, $\gamma > 2$), then
$F(x, z) \ge (c_0 k^{-\gamma}) |z|^\gamma - c_0$ on all of $S \times \mathbb{R}$. -/
theorem exists_superquadratic_lower_bound_primitiveF_of_params {S : Type*} {f : S → ℝ → ℝ}
    (hf_cont : ∀ x : S, Continuous (f x))
    (hF_nonneg : ∀ (x : S) (z : ℝ), 0 ≤ primitiveF f x z)
    {k γ c₀ : ℝ} (hk : 0 < k) (hγ : 2 < γ) (hc₀ : 0 < c₀)
    (hbase : ∀ x : S, c₀ ≤ primitiveF f x k ∧ c₀ ≤ primitiveF f x (-k))
    (har : ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z) :
    let c₁ := c₀ * k ^ (-γ)
    0 < c₁ ∧ ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₀ ≤ primitiveF f x z := by
  have h := exists_superquadratic_lower_bound_primitiveF_of_small_lower hf_cont (M := 0) le_rfl
    hk hγ hc₀ (fun x z _ ↦ by linarith [hF_nonneg x z]) hbase har
  simpa only [add_zero] using h

/-- **Global superquadratic primitive lower bound (`\eqref{EqInequalityF}`)** under
`SatisfiesAssumptionARepaired`: there exist $k > 0$, $\gamma > 2$, and $c_1, c_2 > 0$ such that
$\gamma F(x, z) \le z f(x, z)$ for $|z| \ge k$ and $F(x, z) \ge c_1 |z|^\gamma - c_2$ on all of
$S \times \mathbb{R}$. -/
theorem exists_superquadratic_lower_bound_primitiveF {S : Type*} [TopologicalSpace S]
    {f : S → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f) :
    ∃ (k γ c₁ c₂ : ℝ), 0 < k ∧ 2 < γ ∧ 0 < c₁ ∧ 0 < c₂ ∧
      (∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z) ∧
      ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f x z := by
  rw [satisfiesAssumptionARepaired_def] at hf
  rcases hf with ⟨hf_cont, _, _, _, _, hF_nn, k, hk, γ, hγ, ⟨c₀, hc₀, hbase⟩, har⟩
  have hfx : ∀ x : S, Continuous (f x) := fun x ↦ hf_cont.comp (Continuous.prodMk_right x)
  obtain ⟨hc₁, hbound⟩ :=
    exists_superquadratic_lower_bound_primitiveF_of_params hfx hF_nn hk hγ hc₀ hbase har
  exact ⟨k, γ, c₀ * k ^ (-γ), c₀, hk, hγ, hc₁, hc₀, har, hbound⟩

/-- **Combined small- and large-$z$ primitive upper bound (`main.tex:1063`)**: if
$f(x, \cdot) \in L^1_{\mathrm{loc}}(\mathbb{R})$ for all $x \in S$, $f(x, z) = o(z)$ as $z \to 0$
uniformly in $x$, and $|f(x, z)| \le C (1 + |z|^{\ell - 1})$ with $\ell > 2$, then for every
$\theta > 0$ there exists $c_\theta > 0$ such that
$|F(x, z)| \le \theta |z|^2 + c_\theta |z|^\ell$ for all $(x, z) \in S \times \mathbb{R}$. -/
theorem exists_primitiveF_le_quad_add_rpow_of_bounds {S : Type*} {f : S → ℝ → ℝ}
    (hf_loc : ∀ x : S, LocallyIntegrable (f x) volume)
    {ℓ C : ℝ} (hℓ : 2 < ℓ) (hC : 0 ≤ C)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1)))
    (ho : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : S) (z : ℝ), |z| ≤ δ → |f x z| ≤ ε * |z|)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ c_θ > 0, ∀ (x : S) (z : ℝ), |primitiveF f x z| ≤ θ * |z| ^ 2 + c_θ * |z| ^ ℓ := by
  obtain ⟨δ, hδ_pos, hδ⟩ := ho (2 * θ) (by positivity)
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  let c_θ : ℝ := C * (δ ^ (1 - ℓ) + 1 / ℓ) + 1
  have hc_θ_pos : 0 < c_θ := by
    have : 0 ≤ C * (δ ^ (1 - ℓ) + 1 / ℓ) :=
      mul_nonneg hC (add_nonneg (Real.rpow_nonneg hδ_pos.le _) (by positivity))
    linarith
  refine ⟨c_θ, hc_θ_pos, fun x z ↦ ?_⟩
  rcases le_or_gt |z| δ with hz_small | hz_large
  · have hsmall_int : ∀ s : ℝ, 0 ≤ s → s ≤ δ →
        ∫ t in (0 : ℝ)..s, (2 * θ) * t = θ * s ^ 2 := fun s _ _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hF_small : |primitiveF f x z| ≤ θ * |z| ^ 2 := by
      rcases le_total 0 z with hz0 | hz0
      · have hloc_int : IntervalIntegrable (f x) volume 0 z :=
          ((hf_loc x).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
        have hzδ : z ≤ δ := by rwa [abs_of_nonneg hz0] at hz_small
        rw [primitiveF_def, abs_of_nonneg hz0, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hz0).trans ?_
        refine (intervalIntegral.integral_mono_on hz0 hloc_int.norm
          (show IntervalIntegrable (fun t : ℝ ↦ (2 * θ) * t) volume 0 z from
            (continuous_const.mul continuous_id).intervalIntegrable 0 z)
          fun t ht ↦ ?_).trans_eq (hsmall_int z hz0 hzδ)
        rw [Real.norm_eq_abs]
        have ht_abs : |t| = t := abs_of_nonneg ht.1
        have htδ : |t| ≤ δ := ht_abs.le.trans (ht.2.trans hzδ)
        simpa only [ht_abs] using hδ x t htδ
      · have hnz : 0 ≤ -z := neg_nonneg.mpr hz0
        have hnzδ : -z ≤ δ := by rwa [abs_of_nonpos hz0] at hz_small
        have hloc_int : IntervalIntegrable (f x) volume z 0 :=
          ((hf_loc x).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
        have hflip : primitiveF f x z = -∫ t in z..(0 : ℝ), f x t := by
          rw [primitiveF_def, intervalIntegral.integral_symm]
        have hsmall_neg : ∫ t in z..(0 : ℝ), (2 * θ) * (-t) = θ * (-z) ^ 2 := by
          rw [intervalIntegral.integral_comp_neg, neg_zero]
          exact hsmall_int (-z) hnz hnzδ
        rw [hflip, abs_neg, abs_of_nonpos hz0, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_integral_norm hz0).trans ?_
        refine (intervalIntegral.integral_mono_on hz0 hloc_int.norm
          (show IntervalIntegrable (fun t : ℝ ↦ (2 * θ) * (-t)) volume z 0 from
            (continuous_const.mul continuous_id.neg).intervalIntegrable z 0)
          fun t ht ↦ ?_).trans_eq hsmall_neg
        rw [Real.norm_eq_abs]
        have ht_abs : |t| = -t := abs_of_nonpos ht.2
        have htδ : |t| ≤ δ := by rw [ht_abs]; linarith [ht.1, hnzδ]
        have h := hδ x t htδ
        rwa [ht_abs] at h
    have hpow_nn : 0 ≤ c_θ * |z| ^ ℓ :=
      mul_nonneg hc_θ_pos.le (Real.rpow_nonneg (abs_nonneg z) ℓ)
    linarith
  · have hz_pos : 0 < |z| := hδ_pos.trans hz_large
    have habs_F : |primitiveF f x z| ≤ C * (|z| + |z| ^ ℓ / ℓ) := by
      have h := abs_primitiveF_le hℓ1_nn hgrow x (hf_loc x) z
      rwa [sub_add_cancel] at h
    have hz_le_pow : |z| ≤ δ ^ (1 - ℓ) * |z| ^ ℓ := by
      have h1 : δ ^ (ℓ - 1) ≤ |z| ^ (ℓ - 1) :=
        Real.rpow_le_rpow hδ_pos.le hz_large.le hℓ1_nn
      have h2 : (1 : ℝ) ≤ δ ^ (1 - ℓ) * |z| ^ (ℓ - 1) := by
        calc (1 : ℝ)
            = δ ^ (1 - ℓ) * δ ^ (ℓ - 1) := by
              rw [← Real.rpow_add hδ_pos, show 1 - ℓ + (ℓ - 1) = 0 by ring, Real.rpow_zero]
          _ ≤ δ ^ (1 - ℓ) * |z| ^ (ℓ - 1) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hδ_pos.le _)
      calc |z|
          = 1 * |z| ^ (1 : ℝ) := by rw [one_mul, Real.rpow_one]
        _ ≤ (δ ^ (1 - ℓ) * |z| ^ (ℓ - 1)) * |z| ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_right h2 (by rw [Real.rpow_one]; exact hz_pos.le)
        _ = δ ^ (1 - ℓ) * |z| ^ ℓ := by
            rw [mul_assoc, ← Real.rpow_add hz_pos, sub_add_cancel]
    have hquad_nn : 0 ≤ θ * |z| ^ 2 := by positivity
    calc |primitiveF f x z|
        ≤ C * (|z| + |z| ^ ℓ / ℓ) := habs_F
      _ ≤ C * (δ ^ (1 - ℓ) * |z| ^ ℓ + |z| ^ ℓ / ℓ) := by gcongr
      _ = (C * (δ ^ (1 - ℓ) + 1 / ℓ)) * |z| ^ ℓ := by ring
      _ ≤ θ * |z| ^ 2 + c_θ * |z| ^ ℓ := by
          dsimp only [c_θ]
          nlinarith [Real.rpow_nonneg (abs_nonneg z) ℓ]

/-- **Combined small- and large-$z$ primitive upper bound (`main.tex:1063`)** under
`SatisfiesAssumptionA`: for any $\theta > 0$, there exist $\ell > 2$ and $c_\theta > 0$ (where
$\ell$ is the polynomial growth exponent from Assumption (A)) such that
$|F(x, z)| \le \theta |z|^2 + c_\theta |z|^\ell$ for all $(x, z) \in S \times \mathbb{R}$. -/
theorem exists_primitiveF_le_quad_add_rpow {S : Type*} [TopologicalSpace S] {f : S → ℝ → ℝ}
    (hf : SatisfiesAssumptionA f) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (ℓ : ℝ), 2 < ℓ ∧ ∃ c_θ > 0,
      (∃ C ≥ 0, ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ (ℓ - 1))) ∧
      ∀ (x : S) (z : ℝ), |primitiveF f x z| ≤ θ * |z| ^ 2 + c_θ * |z| ^ ℓ := by
  rw [satisfiesAssumptionA_def] at hf
  rcases hf with ⟨hf_cont, _, _, ⟨ℓ, hℓ, C, hC, hgrow, _⟩, ho, _, _⟩
  obtain ⟨c_θ, hc_θ, hbound⟩ := exists_primitiveF_le_quad_add_rpow_of_bounds
    (fun x ↦ (hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable) hℓ hC hgrow ho hθ
  exact ⟨ℓ, hℓ, c_θ, hc_θ, ⟨C, hC, hgrow⟩, hbound⟩

end AssumptionABounds

/-! ### 3. Verification of the Palais-Smale condition (Section 3.3, Proposition 11) -/

section PalaisSmaleProof

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Finite-dimensional norm lower bound for the injective $L^2(\mathcal{S})$ embedding on any
finite-dimensional subspace $W \le \mathscr{E}$: there exists $\kappa > 0$ such that
$\kappa \|y\|_{\mathscr{E}} \le \|y\|_{L^2(\mathcal{S})}$ for all $y \in W$. -/
theorem exists_norm_le_norm_toL2_on_finiteDimensional (op : EllipticHeatKernelOperator I S)
    (W : Submodule ℝ op.Energy) [FiniteDimensional ℝ W] :
    ∃ κ > 0, ∀ y ∈ W, κ * ‖y‖ ≤ ‖op.toL2 y‖ := by
  let L : W →ₗ[ℝ] Lp ℝ 2 (TauCeti.riemannianVolume I S) :=
    op.toL2.toLinearMap.comp W.subtype
  have hker : LinearMap.ker L = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro x y hxy
    exact Subtype.ext (op.toL2_injective hxy)
  obtain ⟨K, hK_pos, hanti⟩ := L.exists_antilipschitzWith hker
  have hK_real_pos : 0 < (K : ℝ) := by exact_mod_cast hK_pos
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK_real_pos, fun y hy ↦ ?_⟩
  have hbound : ‖(⟨y, hy⟩ : W)‖ ≤ (K : ℝ) * ‖L ⟨y, hy⟩‖ := by
    simpa only [map_zero, dist_zero_right] using hanti.le_mul_dist ⟨y, hy⟩ 0
  change ‖y‖ ≤ (K : ℝ) * ‖op.toL2 y‖ at hbound
  exact (inv_mul_le_iff₀ hK_real_pos).mpr hbound

/-- Finite-measure Hölder lower bound $\|g\|_{L^2}^\gamma \le V^{(\gamma - 2)/2} \int |g|^\gamma$
for $\gamma > 2$ on a nonempty compact Riemannian manifold. -/
theorem norm_L2_rpow_le_const_mul_integral_rpow [Nonempty S] {γ : ℝ} (hγ : 2 < γ) :
    ∃ c_vol > 0, ∀ (g : S → ℝ)
      (_ : MemLp g (ENNReal.ofReal γ) (TauCeti.riemannianVolume I S))
      (hg2 : Lp ℝ 2 (TauCeti.riemannianVolume I S)),
      (hg2 : S → ℝ) =ᵐ[TauCeti.riemannianVolume I S] g →
      c_vol * ‖hg2‖ ^ γ ≤ ∫ x, |g x| ^ γ ∂(TauCeti.riemannianVolume I S) := by
  let μ := TauCeti.riemannianVolume I S
  have hγ_pos : 0 < γ := by linarith
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume I S := TauCeti.riemannianTotalVolume_pos
  let V : ℝ := TauCeti.riemannianTotalVolume I S
  let K_V : ℝ := (V ^ (1 / 2 - 1 / γ)) ^ γ
  have hK_V_pos : 0 < K_V := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hvol_pos _) γ
  refine ⟨K_V⁻¹, inv_pos.mpr hK_V_pos, fun g hg hg2 hae ↦ ?_⟩
  have hμ_univ_toReal : (μ univ).toReal = V := by
    rw [← TauCeti.ofReal_riemannianTotalVolume, ENNReal.toReal_ofReal hvol_pos.le]
  have h2_le_γ : (2 : ℝ≥0∞) ≤ ENNReal.ofReal γ := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hγ.le
  have heLp_le := eLpNorm_le_eLpNorm_mul_rpow_measure_univ h2_le_γ hg.aestronglyMeasurable
  have hexp_nn : 0 ≤ 1 / (2 : ℝ) - 1 / γ :=
    sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_two hγ.le)
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2_toReal, ENNReal.toReal_ofReal hγ_pos.le] at heLp_le
  have htop : eLpNorm g (ENNReal.ofReal γ) μ * μ univ ^ (1 / 2 - 1 / γ) ≠ ∞ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top μ _))
  have htoReal_le : ‖hg2‖ ≤
      (eLpNorm g (ENNReal.ofReal γ) μ).toReal * V ^ (1 / 2 - 1 / γ) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae]
    exact (ENNReal.toReal_mono htop heLp_le).trans_eq
      (by rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, hμ_univ_toReal])
  have hrpow_le : ‖hg2‖ ^ γ ≤
      (eLpNorm g (ENNReal.ofReal γ) μ).toReal ^ γ * K_V :=
    (Real.rpow_le_rpow (norm_nonneg _) htoReal_le hγ_pos.le).trans_eq
      (Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_pos_of_pos hvol_pos _).le)
  have hint_eq : (eLpNorm g (ENNReal.ofReal γ) μ).toReal ^ γ = ∫ x, |g x| ^ γ ∂μ := by
    have hp0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ_pos).ne'
    have hint : Integrable (fun x ↦ |g x| ^ γ) μ := by
      have h := hg.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
      simpa only [ENNReal.toReal_ofReal hγ_pos.le, Real.norm_eq_abs] using h
    have hofReal : ∫⁻ x, ‖g x‖ₑ ^ γ ∂μ = ENNReal.ofReal (∫ x, |g x| ^ γ ∂μ) := by
      rw [lintegral_congr fun _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hγ_pos.le]]
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
    have hnonneg : 0 ≤ ∫ x, |g x| ^ γ ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal hγ_pos.le, hofReal, ENNReal.toReal_rpow,
      ← ENNReal.rpow_mul, one_div_mul_cancel hγ_pos.ne', ENNReal.rpow_one,
      ENNReal.toReal_ofReal hnonneg]
  rw [inv_mul_le_iff₀ hK_V_pos, mul_comm K_V, ← hint_eq]
  exact hrpow_le

private lemma rpow_gt_two_dominates_sq {γ : ℝ} (hγ : 2 < γ) {A B : ℝ} (hB : 0 < B) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r → A * r ^ 2 ≤ B * r ^ γ + K := by
  by_cases hA : A ≤ 0
  · refine ⟨0, fun r hr ↦ ?_⟩
    have h1 : A * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hA (sq_nonneg r)
    have h2 : 0 ≤ B * r ^ γ := mul_nonneg hB.le (Real.rpow_nonneg hr γ)
    linarith
  · push Not at hA
    let R₀ : ℝ := max 1 ((A / B) ^ (1 / (γ - 2)))
    have hR₀_ge1 : 1 ≤ R₀ := le_max_left 1 _
    have hγ2_pos : 0 < γ - 2 := sub_pos.mpr hγ
    refine ⟨A * R₀ ^ 2, fun r hr ↦ ?_⟩
    rcases le_or_gt r R₀ with hr_le | hr_gt
    · have h1 : A * r ^ 2 ≤ A * R₀ ^ 2 := by
        gcongr
      have h2 : 0 ≤ B * r ^ γ := mul_nonneg hB.le (Real.rpow_nonneg hr γ)
      linarith
    · have hr_pos : 0 < r := (zero_lt_one.trans_le hR₀_ge1).trans hr_gt
      have hAB_le : A / B ≤ r ^ (γ - 2) := by
        have hbase : (A / B) ^ (1 / (γ - 2)) ≤ r := (le_max_right 1 _).trans hr_gt.le
        calc A / B
            = ((A / B) ^ (1 / (γ - 2))) ^ (γ - 2) := by
              rw [← Real.rpow_mul (div_pos hA hB).le, one_div_mul_cancel hγ2_pos.ne',
                Real.rpow_one]
          _ ≤ r ^ (γ - 2) := Real.rpow_le_rpow (Real.rpow_nonneg (div_pos hA hB).le _)
              hbase hγ2_pos.le
      have hAr2 : A * r ^ 2 ≤ B * r ^ γ := by
        have h1 : A ≤ B * r ^ (γ - 2) := by
          rw [mul_comm]; exact (div_le_iff₀ hB).mp hAB_le
        calc A * r ^ 2
            ≤ (B * r ^ (γ - 2)) * r ^ (2 : ℝ) := by
              rw [Real.rpow_two]
              exact mul_le_mul_of_nonneg_right h1 (sq_nonneg r)
          _ = B * r ^ γ := by
              rw [mul_assoc, ← Real.rpow_add hr_pos, sub_add_cancel]
      linarith [show 0 ≤ A * R₀ ^ 2 by positivity]

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (y z : E) :
    ‖y + z‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have h1 : ‖y + z‖ ≤ ‖y‖ + ‖z‖ := norm_add_le y z
  have h2 : ‖y + z‖ ^ 2 ≤ (‖y‖ + ‖z‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (y + z), norm_nonneg y, norm_nonneg z]) h1
  nlinarith [sq_nonneg (‖y‖ - ‖z‖)]

private lemma le_of_quad_le_linear {α M β r : ℝ} (hα : 0 < α) (hr : 0 ≤ r)
    (hquad : α / 2 * r ^ 2 ≤ M + β * r) :
    r ≤ max 1 ((2 / α) * (max M 0 + max β 0)) := by
  by_contra hgt
  push Not at hgt
  have hgt1 : 1 < r := (le_max_left 1 _).trans_lt hgt
  have hgt2 : (2 / α) * (max M 0 + max β 0) < r := (le_max_right 1 _).trans_lt hgt
  have hmul1 : max M 0 + max β 0 < (α / 2) * r := by
    have h := mul_lt_mul_of_pos_left hgt2 (half_pos hα)
    have heq : α / 2 * (2 / α * (max M 0 + max β 0)) = max M 0 + max β 0 := by
      field_simp [hα.ne']
    rwa [heq] at h
  have hmul2 : (max M 0 + max β 0) * r < (α / 2) * r ^ 2 := by
    have h := mul_lt_mul_of_pos_right hmul1 (zero_lt_one.trans hgt1)
    rwa [mul_assoc, ← sq] at h
  have hM : M ≤ max M 0 := le_max_left M 0
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hβ : β ≤ max β 0 := le_max_left β 0
  have hlin : M + β * r ≤ (max M 0 + max β 0) * r := by nlinarith
  linarith

omit [MetricSpace S] [CompactSpace S] [MeasurableSpace S] [BorelSpace S] in
private lemma pointwise_ar_combination_bound {f : S → ℝ → ℝ}
    (hf_loc : ∀ x : S, LocallyIntegrable (f x) volume)
    {k γ c₁ c₂ ℓ Cf β : ℝ} (hk : 0 < k) (hγ : 2 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hℓ : 2 < ℓ) (hCf_nn : 0 ≤ Cf) (hβ_pos : 0 < β) (hγβ_gt1 : 1 < γ * β)
    (hgrow_f : ∀ (x : S) (z : ℝ), |f x z| ≤ Cf * (1 + |z| ^ (ℓ - 1)))
    (har : ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)
    (hF_low : ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f x z) :
    ∃ K_AR : ℝ, ∀ (x : S) (z : ℝ),
      (γ * β - 1) * c₁ * |z| ^ γ - K_AR ≤ β * (f x z * z) - primitiveF f x z := by
  have hℓ_pos : 0 < ℓ := by linarith
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hγβ_sub_pos : 0 < γ * β - 1 := sub_pos.mpr hγβ_gt1
  let C_small : ℝ :=
    Cf * (k + k ^ ℓ / ℓ) + β * k * (Cf * (1 + k ^ (ℓ - 1))) + (γ * β - 1) * c₁ * k ^ γ
  refine ⟨(γ * β - 1) * c₂ + C_small, fun x z ↦ ?_⟩
  rcases le_or_gt k |z| with hkz | hkz
  · have h1 : γ * primitiveF f x z ≤ z * f x z := har x z hkz
    have h2 : (γ * β - 1) * primitiveF f x z ≤ β * (f x z * z) - primitiveF f x z := by
      nlinarith [hβ_pos]
    have h3 : (γ * β - 1) * (c₁ * |z| ^ γ - c₂) ≤ (γ * β - 1) * primitiveF f x z :=
      mul_le_mul_of_nonneg_left (hF_low x z) hγβ_sub_pos.le
    have hC_small_nn : 0 ≤ C_small := by positivity
    linarith
  · have habs_F : |primitiveF f x z| ≤ Cf * (k + k ^ ℓ / ℓ) := by
      have h := abs_primitiveF_le hℓ1_nn hgrow_f x (hf_loc x) z
      rw [sub_add_cancel] at h
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hCf_nn)
      exact add_le_add hkz.le
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg z) hkz.le hℓ_pos.le) hℓ_pos.le)
    have habs_fz : |β * (f x z * z)| ≤ β * k * (Cf * (1 + k ^ (ℓ - 1))) := by
      rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
      have hf_kz : |f x z| ≤ Cf * (1 + k ^ (ℓ - 1)) :=
        (hgrow_f x z).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (Real.rpow_le_rpow (abs_nonneg z) hkz.le hℓ1_nn)) hCf_nn)
      calc β * (|f x z| * |z|)
          ≤ β * ((Cf * (1 + k ^ (ℓ - 1))) * k) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hf_kz hkz.le (abs_nonneg z) (by positivity)) hβ_pos.le
        _ = β * k * (Cf * (1 + k ^ (ℓ - 1))) := by ring
    have hz_pow : (γ * β - 1) * c₁ * |z| ^ γ ≤ (γ * β - 1) * c₁ * k ^ γ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg z) hkz.le hγ_pos.le) (by positivity)
    have h_low_F : -Cf * (k + k ^ ℓ / ℓ) ≤ -primitiveF f x z := by
      linarith [le_abs_self (primitiveF f x z)]
    have h_low_fz : -(β * k * (Cf * (1 + k ^ (ℓ - 1)))) ≤ β * (f x z * z) := by
      linarith [neg_abs_le (β * (f x z * z))]
    dsimp only [C_small]
    linarith [mul_nonneg hγβ_sub_pos.le hc₂.le]

private lemma energy_sub_beta_fderiv_eq (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (β : ℝ) (u : op.Energy) :
    energyFunctional op a f u - β * (fderiv ℝ (energyFunctional op a f) u u) =
      (1 / 2 - β) *
        (‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) +
        ∫ x, (β * (f x (op.toL2 u x) * op.toL2 u x) - primitiveF f x (op.toL2 u x))
          ∂(TauCeti.riemannianVolume I S) := by
  rw [energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hr hgrow u,
    fderiv_energyFunctional_apply op hp ha hf_cont hr hgrow u u,
    real_inner_self_eq_norm_sq, quadPotential_def]
  have hint_a := integrable_quadPotential_of_memLp op hp ha u u
  have hint_f := integrable_nemytskii_mul op hf_cont hr hgrow u u
  have hint_F := integrable_primitiveF_comp op hf_cont hr hgrow u
  rw [integral_sub hint_a hint_f]
  have ha_sq : ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S) =
      ∫ x, a x * op.toL2 u x * op.toL2 u x ∂(TauCeti.riemannianVolume I S) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hf_int : ∫ x, (β * (f x (op.toL2 u x) * op.toL2 u x) - primitiveF f x (op.toL2 u x))
      ∂(TauCeti.riemannianVolume I S) =
      β * (∫ x, f x (op.toL2 u x) * op.toL2 u x ∂(TauCeti.riemannianVolume I S)) -
        ∫ x, primitiveF f x (op.toL2 u x) ∂(TauCeti.riemannianVolume I S) := by
    rw [integral_sub (hint_f.const_mul β) hint_F, integral_const_mul]
  rw [ha_sq, hf_int]
  ring

private lemma ar_integral_lower_bound (op : EllipticHeatKernelOperator I S)
    {f : S → ℝ → ℝ} {r C γ c₁ β K_AR : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hr : 0 ≤ r) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    (hγ : 2 < γ) (hγ_gt1 : 1 < ENNReal.ofReal γ) [Fact (1 ≤ ENNReal.ofReal γ)]
    (hpt : ∀ (x : S) (z : ℝ),
      (γ * β - 1) * c₁ * |z| ^ γ - K_AR ≤ β * (f x z * z) - primitiveF f x z)
    (u : op.Energy) :
    (γ * β - 1) * c₁ *
        (∫ x, |op.toLq (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u x| ^ γ
          ∂(TauCeti.riemannianVolume I S)) -
      K_AR * (TauCeti.riemannianVolume I S).real univ ≤
      ∫ x, (β * (f x (op.toL2 u x) * op.toL2 u x) - primitiveF f x (op.toL2 u x))
        ∂(TauCeti.riemannianVolume I S) := by
  have hγ_pos : 0 < γ := by linarith
  let uγ := op.toLq (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u
  have hint_rhs : Integrable (fun x ↦ β * (f x (op.toL2 u x) * op.toL2 u x) -
      primitiveF f x (op.toL2 u x)) (TauCeti.riemannianVolume I S) :=
    ((integrable_nemytskii_mul op hf_cont hr hgrow u u).const_mul β).sub
      (integrable_primitiveF_comp op hf_cont hr hgrow u)
  have hint_rpow : Integrable (fun x ↦ |uγ x| ^ γ) (TauCeti.riemannianVolume I S) := by
    have hp0 : ENNReal.ofReal γ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ_pos).ne'
    have h := (Lp.memLp uγ).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    simpa only [ENNReal.toReal_ofReal hγ_pos.le, Real.norm_eq_abs] using h
  have hint_lhs : Integrable (fun x ↦ (γ * β - 1) * c₁ * |uγ x| ^ γ - K_AR)
      (TauCeti.riemannianVolume I S) :=
    (hint_rpow.const_mul _).sub (integrable_const _)
  have hae_le : ∀ᵐ x ∂(TauCeti.riemannianVolume I S),
      (γ * β - 1) * c₁ * |uγ x| ^ γ - K_AR ≤
        β * (f x (op.toL2 u x) * op.toL2 u x) - primitiveF f x (op.toL2 u x) := by
    filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u] with x hx
    rw [hx]
    exact hpt x (op.toL2 u x)
  have hmono := integral_mono_ae hint_lhs hint_rhs hae_le
  rw [integral_sub (hint_rpow.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, mul_comm ((TauCeti.riemannianVolume I S).real univ)] at hmono
  exact hmono

private lemma exists_ar_coercivity_energy_sub_fderiv_of_bounds [Nonempty S]
    {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {ℓ Cf k γ c₁ c₂ : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hℓ : 2 < ℓ) (hCf_nn : 0 ≤ Cf)
    (hgrow_f : ∀ (x : S) (z : ℝ), |f x z| ≤ Cf * (1 + |z| ^ (ℓ - 1)))
    (hk : 0 < k) (hγ : 2 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (har : ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)
    (hF_low : ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f x z) :
    ∃ (β α₀ C_const : ℝ), 0 < β ∧ 0 < α₀ ∧
      ∀ u : op.Energy,
        α₀ / 2 * ‖u‖ ^ 2 - C_const ≤
          energyFunctional op a f u - β * (fderiv ℝ (energyFunctional op a f) u u) := by
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hγ_gt1 : 1 < ENNReal.ofReal γ := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hγ_pos]; linarith
  let hfact_γ : Fact (1 ≤ ENNReal.ofReal γ) := ⟨hγ_gt1.le⟩
  obtain ⟨c_vol, hc_vol_pos, hc_vol_gen⟩ :=
    norm_L2_rpow_le_const_mul_integral_rpow (I := I) (S := S) hγ
  have _ : FiniteDimensional ℝ (sd.lowSubspace sd.numNonpos) :=
    sd.finiteDimensional_lowSubspace sd.numNonpos
  obtain ⟨κ, hκ_pos, hκ⟩ :=
    exists_norm_le_norm_toL2_on_finiteDimensional op (sd.lowSubspace sd.numNonpos)
  let β : ℝ := (1 / γ + 1 / 2) / 2
  have hβ_gt : 1 / γ < β := by
    have : 1 / γ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hγ
    dsimp only [β]; linarith
  have hβ_lt : β < 1 / 2 := by
    have : 1 / γ < 1 / 2 := one_div_lt_one_div_of_lt zero_lt_two hγ
    dsimp only [β]; linarith
  have hβ_pos : 0 < β := (one_div_pos.mpr hγ_pos).trans hβ_gt
  have hγβ_gt1 : 1 < γ * β := by
    have h := mul_lt_mul_of_pos_left hβ_gt hγ_pos
    rwa [mul_one_div_cancel hγ_pos.ne'] at h
  have hhalf_sub_pos : 0 < 1 / 2 - β := sub_pos.mpr hβ_lt
  obtain ⟨K_AR, hpt_AR⟩ := pointwise_ar_combination_bound
    (fun x ↦ (hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable)
    hk hγ hc₁ hc₂ hℓ hCf_nn hβ_pos hγβ_gt1 hgrow_f har hF_low
  let c_main : ℝ := (γ * β - 1) * c₁ * c_vol
  have hc_main_pos : 0 < c_main := by positivity
  obtain ⟨K_abs, hK_abs⟩ := rpow_gt_two_dominates_sq hγ (A := (1 / 2 - β) * |sd.eigenvalue 0|)
    (B := c_main / 2) (half_pos hc_main_pos)
  let α_Y : ℝ := (c_main / 2) * κ ^ γ
  have hα_Y_pos : 0 < α_Y := mul_pos (half_pos hc_main_pos) (Real.rpow_pos_of_pos hκ_pos γ)
  obtain ⟨K_Y, hK_Y⟩ := rpow_gt_two_dominates_sq hγ (A := α_Y) (B := α_Y) hα_Y_pos
  let α_Z : ℝ := (1 / 2 - β) * sd.posSpectralGap
  let α₀ : ℝ := min α_Y α_Z
  have hα₀_pos : 0 < α₀ := lt_min hα_Y_pos (mul_pos hhalf_sub_pos sd.posSpectralGap_pos)
  let C_const : ℝ :=
    K_AR * (TauCeti.riemannianVolume I S).real univ + max K_abs 0 + max K_Y 0
  refine ⟨β, α₀, C_const, hβ_pos, hα₀_pos, fun u ↦ ?_⟩
  have htop : u ∈ sd.lowSubspace sd.numNonpos ⊔ sd.highSubspace sd.numNonpos := by
    rw [(sd.isCompl_lowSubspace_highSubspace _).sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  have hu_eq : u = y + z := hyz.symm
  have hquad_scaled :
      (1 / 2 - β) * (sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2 + sd.posSpectralGap * ‖z‖ ^ 2) ≤
        (1 / 2 - β) *
          (‖u‖ ^ 2 + ∫ x, a x * (op.toL2 u x) ^ 2 ∂(TauCeti.riemannianVolume I S)) := by
    refine mul_le_mul_of_nonneg_left ?_ hhalf_sub_pos.le
    rw [hu_eq, sd.quadForm_add_of_mem_lowSubspace_highSubspace hy hz]
    exact add_le_add (sd.eigenvalue_zero_mul_norm_toL2_sq_le_of_mem_lowSubspace hy)
      (sd.posSpectralGap_mul_norm_sq_le hz)
  have hy_L2_le : ‖op.toL2 y‖ ≤ ‖op.toL2 u‖ := by
    have hpyth : ‖op.toL2 y‖ ^ 2 ≤ ‖op.toL2 u‖ ^ 2 := by
      rw [hu_eq, sd.norm_toL2_add_sq_of_mem_lowSubspace_highSubspace hy hz]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hpyth)
  let uγ := op.toLq (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u
  have hc_vol_u : c_vol * ‖op.toL2 u‖ ^ γ ≤
      ∫ x, |uγ x| ^ γ ∂(TauCeti.riemannianVolume I S) :=
    hc_vol_gen uγ (Lp.memLp uγ) (op.toL2 u)
      (op.toLq_ae_eq_toL2 (ENNReal.ofReal γ) hγ_gt1 ENNReal.ofReal_ne_top u).symm
  have hy_rpow_le : c_main * ‖op.toL2 y‖ ^ γ ≤
      (γ * β - 1) * c₁ * ∫ x, |uγ x| ^ γ ∂(TauCeti.riemannianVolume I S) := by
    calc c_main * ‖op.toL2 y‖ ^ γ
        ≤ c_main * ‖op.toL2 u‖ ^ γ :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hy_L2_le hγ_pos.le) hc_main_pos.le
      _ = (γ * β - 1) * c₁ * (c_vol * ‖op.toL2 u‖ ^ γ) := by dsimp only [c_main]; ring
      _ ≤ (γ * β - 1) * c₁ * ∫ x, |uγ x| ^ γ ∂(TauCeti.riemannianVolume I S) :=
          mul_le_mul_of_nonneg_left hc_vol_u (by positivity)
  have hnonlin_low := ar_integral_lower_bound op hf_cont hℓ1_nn hgrow_f hγ hγ_gt1 hpt_AR u
  have h_abs_mu0 :
      (c_main / 2) * ‖op.toL2 y‖ ^ γ - max K_abs 0 ≤
        (1 / 2 - β) * (sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2) + c_main * ‖op.toL2 y‖ ^ γ := by
    have h1 := hK_abs ‖op.toL2 y‖ (norm_nonneg _)
    have h2 : -|sd.eigenvalue 0| * ‖op.toL2 y‖ ^ 2 ≤ sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (neg_abs_le _) (sq_nonneg _)
    have h3 : (1 / 2 - β) * (-|sd.eigenvalue 0| * ‖op.toL2 y‖ ^ 2) ≤
        (1 / 2 - β) * (sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left h2 hhalf_sub_pos.le
    have hK_le : K_abs ≤ max K_abs 0 := le_max_left K_abs 0
    have hrew : (1 / 2 - β) * (-|sd.eigenvalue 0| * ‖op.toL2 y‖ ^ 2) =
        -((1 / 2 - β) * |sd.eigenvalue 0| * ‖op.toL2 y‖ ^ 2) := by ring
    rw [hrew] at h3
    linarith [h1, h3, hK_le]
  have hy_norm_sq : α_Y * ‖y‖ ^ 2 - max K_Y 0 ≤ (c_main / 2) * ‖op.toL2 y‖ ^ γ := by
    have hκ_rpow : α_Y * ‖y‖ ^ γ ≤ (c_main / 2) * ‖op.toL2 y‖ ^ γ := by
      calc α_Y * ‖y‖ ^ γ
          = (c_main / 2) * (κ * ‖y‖) ^ γ := by
            dsimp only [α_Y]
            rw [Real.mul_rpow hκ_pos.le (norm_nonneg y), mul_assoc]
        _ ≤ (c_main / 2) * ‖op.toL2 y‖ ^ γ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (mul_nonneg hκ_pos.le (norm_nonneg y)) (hκ y hy) hγ_pos.le)
              (half_pos hc_main_pos).le
    have hY_sq := hK_Y ‖y‖ (norm_nonneg y)
    have hKY_le : K_Y ≤ max K_Y 0 := le_max_left K_Y 0
    linarith [hκ_rpow, hY_sq, hKY_le]
  have h_half_un : α₀ / 2 * ‖u‖ ^ 2 ≤ α_Y * ‖y‖ ^ 2 + α_Z * ‖z‖ ^ 2 := by
    have h1 : ‖u‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 + ‖z‖ ^ 2) := hu_eq ▸ norm_add_sq_le_two_mul y z
    have h2 : α₀ / 2 * ‖u‖ ^ 2 ≤ α₀ * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by
      calc α₀ / 2 * ‖u‖ ^ 2
          ≤ α₀ / 2 * (2 * (‖y‖ ^ 2 + ‖z‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (half_pos hα₀_pos).le
        _ = α₀ * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by ring
    have h3 : α₀ * (‖y‖ ^ 2 + ‖z‖ ^ 2) ≤ α_Y * ‖y‖ ^ 2 + α_Z * ‖z‖ ^ 2 := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left α_Y α_Z) (sq_nonneg ‖y‖))
        (mul_le_mul_of_nonneg_right (min_le_right α_Y α_Z) (sq_nonneg ‖z‖))
    exact h2.trans h3
  rw [energy_sub_beta_fderiv_eq op hp ha hf_cont hℓ1_nn hgrow_f β u]
  have hquad_exp : (1 / 2 - β) *
      (sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2 + sd.posSpectralGap * ‖z‖ ^ 2) =
      (1 / 2 - β) * (sd.eigenvalue 0 * ‖op.toL2 y‖ ^ 2) + α_Z * ‖z‖ ^ 2 := by
    dsimp only [α_Z]; ring
  rw [hquad_exp] at hquad_scaled
  change α₀ / 2 * ‖u‖ ^ 2 -
      (K_AR * (TauCeti.riemannianVolume I S).real univ + max K_abs 0 + max K_Y 0) ≤ _
  linarith [hquad_scaled, hnonlin_low, hy_rpow_le, h_abs_mu0, hy_norm_sq, h_half_un]

private theorem isBounded_of_palaisSmaleSeqAt_of_bounds [Nonempty S]
    {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {ℓ Cf k γ c₁ c₂ : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hℓ : 2 < ℓ) (hCf_nn : 0 ≤ Cf)
    (hgrow_f : ∀ (x : S) (z : ℝ), |f x z| ≤ Cf * (1 + |z| ^ (ℓ - 1)))
    (hk : 0 < k) (hγ : 2 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (har : ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)
    (hF_low : ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f x z)
    {b : ℝ} {u : ℕ → op.Energy}
    (hps_seq : TauCeti.IsPalaisSmaleSeqAt (energyFunctional op a f) b u) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨β, α₀, C_const, hβ_pos, hα₀_pos, hcoerc⟩ :=
    exists_ar_coercivity_energy_sub_fderiv_of_bounds sd hp ha hf_cont hℓ hCf_nn hgrow_f
      hk hγ hc₁ hc₂ har hF_low
  have hΦ_ev : ∀ᶠ n in atTop, energyFunctional op a f (u n) ≤ b + 1 :=
    hps_seq.tendsto_apply.eventually (ge_mem_nhds (lt_add_one b))
  have hΦ'_ev : ∀ᶠ n in atTop, ‖fderiv ℝ (energyFunctional op a f) (u n)‖ ≤ 1 :=
    hps_seq.tendsto_norm_fderiv.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hΦ_ev.and hΦ'_ev)
  let R_tail : ℝ := max 1 ((2 / α₀) * (max (b + 1 + C_const) 0 + max β 0))
  have h_tail : ∀ n ≥ N₀, ‖u n‖ ≤ R_tail := fun n hn ↦ by
    rcases hN₀ n hn with ⟨hΦn, hΦ'n⟩
    have hderiv_le : -β * (fderiv ℝ (energyFunctional op a f) (u n) (u n)) ≤ β * ‖u n‖ := by
      have habs : |fderiv ℝ (energyFunctional op a f) (u n) (u n)| ≤ ‖u n‖ := by
        calc |fderiv ℝ (energyFunctional op a f) (u n) (u n)|
            = ‖fderiv ℝ (energyFunctional op a f) (u n) (u n)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (energyFunctional op a f) (u n)‖ * ‖u n‖ :=
              (fderiv ℝ (energyFunctional op a f) (u n)).le_opNorm (u n)
          _ ≤ 1 * ‖u n‖ := mul_le_mul_of_nonneg_right hΦ'n (norm_nonneg _)
          _ = ‖u n‖ := one_mul _
      have hneg := neg_abs_le (fderiv ℝ (energyFunctional op a f) (u n) (u n))
      nlinarith [hβ_pos]
    have hquad : α₀ / 2 * ‖u n‖ ^ 2 ≤ (b + 1 + C_const) + β * ‖u n‖ := by
      linarith [hcoerc (u n), hΦn, hderiv_le]
    exact le_of_quad_le_linear hα₀_pos (norm_nonneg (u n)) hquad
  let R_all : ℝ := R_tail + ∑ k ∈ Finset.range N₀, ‖u k‖
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨R_all, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, ‖u k‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR_tail_nn : 0 ≤ R_tail := zero_le_one.trans (le_max_left 1 _)
  rcases lt_or_ge n N₀ with hn | hn
  · have hle_sum : ‖u n‖ ≤ ∑ k ∈ Finset.range N₀, ‖u k‖ :=
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
    dsimp only [R_all]; linarith
  · have hle_t := h_tail n hn
    dsimp only [R_all]; linarith

private theorem tendsto_strong_of_weak_palaisSmale
    (op : EllipticHeatKernelOperator I S) {a : S → ℝ} {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ} {r C : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {b : ℝ} {v : ℕ → op.Energy} {u₀ : op.Energy}
    (hv_bdd : Bornology.IsBounded (Set.range v))
    (hv_ps : TauCeti.IsPalaisSmaleSeqAt (energyFunctional op a f) b v)
    (hweak : ∀ w : op.Energy, Tendsto (fun n ↦ ⟪w, v n⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ)) :
    Tendsto v atTop (𝓝 u₀) := by
  have hpair_fderiv_lim : Tendsto
      (fun n ↦ (fderiv ℝ (energyFunctional op a f) (v n) -
        fderiv ℝ (energyFunctional op a f) u₀) (v n - u₀)) atTop (𝓝 0) := by
    obtain ⟨R_v, hR_v⟩ := (Metric.isBounded_iff_subset_closedBall (0 : op.Energy)).mp hv_bdd
    have hv_sub_bdd : ∀ n : ℕ, ‖v n - u₀‖ ≤ R_v + ‖u₀‖ := fun n ↦ by
      have hvn : ‖v n‖ ≤ R_v := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hR_v ⟨n, rfl⟩
      exact (norm_sub_le _ _).trans (add_le_add hvn le_rfl)
    have hterm1 : Tendsto
        (fun n ↦ fderiv ℝ (energyFunctional op a f) (v n) (v n - u₀)) atTop (𝓝 0) := by
      have hmaj : Tendsto
          (fun n ↦ ‖fderiv ℝ (energyFunctional op a f) (v n)‖ * (R_v + ‖u₀‖)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hv_ps.tendsto_norm_fderiv.mul_const (R_v + ‖u₀‖)
      refine squeeze_zero_norm (fun n ↦ ?_) hmaj
      exact ((fderiv ℝ (energyFunctional op a f) (v n)).le_opNorm (v n - u₀)).trans
        (mul_le_mul_of_nonneg_left (hv_sub_bdd n) (norm_nonneg _))
    have hterm2 : Tendsto
        (fun n ↦ fderiv ℝ (energyFunctional op a f) u₀ (v n - u₀)) atTop (𝓝 0) := by
      let w₀ : op.Energy :=
        (InnerProductSpace.toDual ℝ op.Energy).symm (fderiv ℝ (energyFunctional op a f) u₀)
      have heq : ∀ n : ℕ,
          fderiv ℝ (energyFunctional op a f) u₀ (v n - u₀) = ⟪w₀, v n⟫_ℝ - ⟪w₀, u₀⟫_ℝ := fun n ↦ by
        rw [map_sub]
        simp [w₀]
      simp_rw [heq]
      simpa only [sub_self] using (hweak w₀).sub_const ⟪w₀, u₀⟫_ℝ
    simpa only [sub_apply, sub_zero] using hterm1.sub hterm2
  have hquad_lim : Tendsto (fun n ↦ quadPotential op a (v n - u₀) (v n - u₀)) atTop (𝓝 0) :=
    (tendsto_quadPotential_sub_of_weak_tendsto op hp ha hweak).1
  have hnem_lim : Tendsto
      (fun n ↦ ∫ x, (f x (op.toL2 (v n) x) - f x (op.toL2 u₀ x)) * op.toL2 (v n - u₀) x
        ∂(TauCeti.riemannianVolume I S))
      atTop (𝓝 0) :=
    tendsto_nemytskii_pairing_sub_of_weak_tendsto op hf_cont hr hgrow hweak
  have hnorm_sq_eq : ∀ n : ℕ,
      ‖v n - u₀‖ ^ 2 =
        (fderiv ℝ (energyFunctional op a f) (v n) -
          fderiv ℝ (energyFunctional op a f) u₀) (v n - u₀) -
          quadPotential op a (v n - u₀) (v n - u₀) +
          ∫ x, (f x (op.toL2 (v n) x) - f x (op.toL2 u₀ x)) * op.toL2 (v n - u₀) x
            ∂(TauCeti.riemannianVolume I S) :=
    fun n ↦ by
      rw [sub_apply,
        fderiv_energyFunctional_apply op hp ha hf_cont hr hgrow (v n) (v n - u₀),
        fderiv_energyFunctional_apply op hp ha hf_cont hr hgrow u₀ (v n - u₀)]
      have hinner_diff : ⟪v n, v n - u₀⟫_ℝ - ⟪u₀, v n - u₀⟫_ℝ = ‖v n - u₀‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      have hint_vn_a := integrable_quadPotential_of_memLp op hp ha (v n) (v n - u₀)
      have hint_vn_f := integrable_nemytskii_mul op hf_cont hr hgrow (v n) (v n - u₀)
      have hint_u0_a := integrable_quadPotential_of_memLp op hp ha u₀ (v n - u₀)
      have hint_u0_f := integrable_nemytskii_mul op hf_cont hr hgrow u₀ (v n - u₀)
      rw [integral_sub hint_vn_a hint_vn_f, integral_sub hint_u0_a hint_u0_f]
      have hquad_diff :
          (∫ x, a x * op.toL2 (v n) x * op.toL2 (v n - u₀) x
              ∂(TauCeti.riemannianVolume I S)) -
            ∫ x, a x * op.toL2 u₀ x * op.toL2 (v n - u₀) x
              ∂(TauCeti.riemannianVolume I S) =
            quadPotential op a (v n - u₀) (v n - u₀) := by
        rw [← integral_sub hint_vn_a hint_u0_a, quadPotential_def]
        refine integral_congr_ae ?_
        filter_upwards [op.toL2.map_sub (v n) u₀ ▸ Lp.coeFn_sub (op.toL2 (v n)) (op.toL2 u₀)]
          with x hx
        simp only [Pi.sub_apply] at hx
        rw [hx]; ring
      have hnem_diff :
          (∫ x, (f x (op.toL2 (v n) x) - f x (op.toL2 u₀ x)) * op.toL2 (v n - u₀) x
              ∂(TauCeti.riemannianVolume I S)) =
            (∫ x, f x (op.toL2 (v n) x) * op.toL2 (v n - u₀) x
                ∂(TauCeti.riemannianVolume I S)) -
              ∫ x, f x (op.toL2 u₀ x) * op.toL2 (v n - u₀) x
                ∂(TauCeti.riemannianVolume I S) := by
        rw [← integral_sub hint_vn_f hint_u0_f]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
      linarith
  have hnorm_sq_lim : Tendsto (fun n ↦ ‖v n - u₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq_eq]
    simpa using (hpair_fderiv_lim.sub hquad_lim).add hnem_lim
  have hnorm_lim : Tendsto (fun n ↦ ‖v n - u₀‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_lim
    simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_lim

/-- **Global Palais-Smale condition from explicit growth and Ambrosetti-Rabinowitz lower
bounds**: requires only polynomial growth, the AR inequality for `|z| ≥ k`, and a global
superquadratic lower bound `F(x, z) ≥ c₁ |z|^γ - c₂` (so it applies equally under the relaxed
lower bound of `main.tex:1091`). -/
theorem isPalaisSmale_energyFunctional_of_bounds [Nonempty S]
    {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {ℓ Cf k γ c₁ c₂ : ℝ} (hf_cont : Continuous (Function.uncurry f))
    (hℓ : 2 < ℓ) (hCf_nn : 0 ≤ Cf)
    (hgrow_f : ∀ (x : S) (z : ℝ), |f x z| ≤ Cf * (1 + |z| ^ (ℓ - 1)))
    (hk : 0 < k) (hγ : 2 < γ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (har : ∀ (x : S) (z : ℝ), k ≤ |z| → γ * primitiveF f x z ≤ z * f x z)
    (hF_low : ∀ (x : S) (z : ℝ), c₁ * |z| ^ γ - c₂ ≤ primitiveF f x z) :
    TauCeti.IsPalaisSmale (energyFunctional op a f) := by
  have hℓ1_nn : 0 ≤ ℓ - 1 := by linarith
  rw [TauCeti.isPalaisSmale_iff]
  intro b
  rw [TauCeti.isPalaisSmaleAt_iff]
  intro u hps_seq
  have hu_bdd : Bornology.IsBounded (Set.range u) :=
    isBounded_of_palaisSmaleSeqAt_of_bounds sd hp ha hf_cont hℓ hCf_nn hgrow_f
      hk hγ hc₁ hc₂ har hF_low hps_seq
  obtain ⟨u₀, σ, hσ_mono, hweak⟩ := op.exists_weak_subseq_of_bounded hu_bdd
  have hv_bdd : Bornology.IsBounded (Set.range (u ∘ σ)) :=
    hu_bdd.subset (Set.range_comp_subset_range σ u)
  exact ⟨u₀, σ, hσ_mono,
    tendsto_strong_of_weak_palaisSmale op hp ha hf_cont hℓ1_nn hgrow_f hv_bdd
      (hps_seq.comp_strictMono hσ_mono) hweak⟩

/-- **Proposition 11: global Palais-Smale condition from a spectral
decomposition**: given a nonempty compact Riemannian manifold $S$, a potential
$a \in L^p(S)$ ($p > 1$), a spectral decomposition `sd : SpectralDecomposition op a`, and a
nonlinearity $f$ satisfying `SatisfiesAssumptionARepaired`, the energy functional $\Phi$ satisfies
$(\mathrm{PS})_b$ at every level $b \in \mathbb{R}$. -/
theorem isPalaisSmale_energyFunctional_of_spectralDecomposition [Nonempty S]
    {op : EllipticHeatKernelOperator I S} {a : S → ℝ}
    (sd : SpectralDecomposition op a) {p : ℝ≥0∞} (hp : 1 < p)
    (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    (hf : SatisfiesAssumptionARepaired f) :
    TauCeti.IsPalaisSmale (energyFunctional op a f) := by
  obtain ⟨k, γ, c₁, c₂, hk, hγ, hc₁, hc₂, har, hF_low⟩ :=
    exists_superquadratic_lower_bound_primitiveF hf
  rw [satisfiesAssumptionARepaired_def] at hf
  rcases hf with ⟨hf_cont, _, _, ⟨ℓ, hℓ, Cf, hCf_nn, hgrow_f, _⟩, _, _, _⟩
  exact isPalaisSmale_energyFunctional_of_bounds sd hp ha hf_cont hℓ hCf_nn hgrow_f
    hk hγ hc₁ hc₂ har hF_low

end PalaisSmaleProof

/-! ### 4. Closed 2D Riemannian surfaces: Proposition 11 without extra `sd` binder -/

section ClosedSurfacePS

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {IB : ModelWithCorners ℝ E H} [IB.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold IB ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace IB x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace IB x)]
  [IsContMDiffRiemannianBundle IB ∞ E (fun x : M ↦ TangentSpace IB x)]
  [IsRiemannianManifold IB M]

/-- **Proposition 11 on a closed 2D Riemannian surface**: for any
$a \in L^p(\mathcal{S})$ ($p > 1$) and any nonlinearity $f$ satisfying
`SatisfiesAssumptionARepaired`, the energy functional $\Phi$ of $-H_c u + a u = f(\cdot, u)$
satisfies the Palais-Smale condition $(\mathrm{PS})_b$ for all $b \in \mathbb{R}$. -/
theorem potential_PS [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {f : M → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f) :
    TauCeti.IsPalaisSmale (energyFunctional op a f) := by
  obtain ⟨sd⟩ := nonempty_spectralDecomposition_of_memLp hdim op hp ha
  exact isPalaisSmale_energyFunctional_of_spectralDecomposition sd hp ha hf

/-- **Proposition 11 for the unshifted potential $a - c$**: on a closed
2D Riemannian surface, the energy functional associated with $-H u + a u = f(\cdot, u)$ satisfies
$(\mathrm{PS})_b$ for all $b \in \mathbb{R}$. -/
theorem potential_PS_unshifted [Nonempty M] (hdim : Module.finrank ℝ E = 2)
    (op : EllipticHeatKernelOperator IB M) {p : ℝ≥0∞} (hp : 1 < p)
    {a : M → ℝ} (ha : MemLp a p (TauCeti.riemannianVolume IB M))
    {f : M → ℝ → ℝ} (hf : SatisfiesAssumptionARepaired f) :
    TauCeti.IsPalaisSmale (energyFunctional op (fun x ↦ a x - op.shift) f) :=
  potential_PS hdim op hp (ha.sub (memLp_const op.shift)) hf

end ClosedSurfacePS

end Papers.arxiv_2202_09628
