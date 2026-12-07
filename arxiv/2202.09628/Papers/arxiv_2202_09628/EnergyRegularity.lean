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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Papers.arxiv_2202_09628.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Energy Functional Regularity and Weak Solutions (`arXiv:2202.09628v2`)

Regularity of the energy functional $\Phi$ on the energy Hilbert space $\mathscr{E}$, variational
characterization of weak solutions to $-H_c u + a u = f(\cdot, u)$, evenness of $\Phi$ for odd
nonlinearities, and compact-embedding Nemytskii continuity helpers for Section 3 of
I. Bailleul, H. Eulry, and T. Robert, *Variational methods for some singular stochastic elliptic
PDEs* (`arXiv:2202.09628v2`).

## Main declarations

- `Papers.arxiv_2202_09628.EllipticHeatKernelOperator.separableSpace_energy`,
  `Papers.arxiv_2202_09628.EllipticHeatKernelOperator.tendsto_toLq_of_weak_tendsto`,
  `Papers.arxiv_2202_09628.EllipticHeatKernelOperator.exists_weak_subseq_of_bounded`:
  separability of $\mathscr{E}$, weak-to-strong $L^q(\mathcal{S})$ convergence via the compact
  embedding $\mathscr{E} \hookrightarrow L^q(\mathcal{S})$, and weak sequential compactness of
  bounded sequences in $\mathscr{E}$.
- `Papers.arxiv_2202_09628.quadPotential`, `Papers.arxiv_2202_09628.quadPotentialCLM`,
  `Papers.arxiv_2202_09628.hasFDerivAt_half_quadPotential`,
  `Papers.arxiv_2202_09628.contDiff_half_quadPotential`,
  `Papers.arxiv_2202_09628.tendsto_quadPotential_sub_of_weak_tendsto`: boundedness, $C^1$
  regularity, and weak continuity of $\int_{\mathcal{S}} a u v$ for $a \in L^p(\mathcal{S})$
  ($p > 1$).
- `Papers.arxiv_2202_09628.abs_primitiveF_le`,
  `Papers.arxiv_2202_09628.integrable_primitiveF_comp`,
  `Papers.arxiv_2202_09628.integrable_nemytskii_mul`,
  `Papers.arxiv_2202_09628.nemytskiiDerivCLM`,
  `Papers.arxiv_2202_09628.tendsto_nemytskii_Lp_of_tendsto_Lp`,
  `Papers.arxiv_2202_09628.hasFDerivAt_integral_primitiveF`,
  `Papers.arxiv_2202_09628.continuous_nemytskiiDerivCLM`,
  `Papers.arxiv_2202_09628.contDiff_integral_primitiveF`,
  `Papers.arxiv_2202_09628.tendsto_nemytskii_pairing_sub_of_weak_tendsto`: polynomial growth,
  Nemytskii $L^q \to L^{q'}$ continuity, and $C^1$ regularity of
  $u \mapsto \int_{\mathcal{S}} F(x, u(x))\,\mathrm{d}x$.
- `Papers.arxiv_2202_09628.energyDerivCLM`,
  `Papers.arxiv_2202_09628.hasFDerivAt_energyFunctional`,
  `Papers.arxiv_2202_09628.contDiff_energyFunctional`,
  `Papers.arxiv_2202_09628.fderiv_energyFunctional_apply`,
  `Papers.arxiv_2202_09628.isWeakSolution_iff_forall_eq_zero`,
  `Papers.arxiv_2202_09628.isWeakSolution_of_fderiv_eq_zero`,
  `Papers.arxiv_2202_09628.primitiveF_neg_of_odd`,
  `Papers.arxiv_2202_09628.energyFunctional_neg_of_odd`: $C^1$ regularity and Fréchet derivative
  formula for $\Phi$, test-function characterization of weak solutions, and symmetry under odd $f$.

## Source correspondence

- `main.tex` (`arXiv:2202.09628v2`):
  - Section 3, Lemma 7 (`main.tex:809-821`): `hasFDerivAt_energyFunctional`,
    `contDiff_energyFunctional`, `fderiv_energyFunctional_apply`.
  - Section 3, Definition 8 (, `main.tex:829-835`):
    `isWeakSolution_iff_forall_eq_zero`.
  - Section 3.3 (`main.tex:1098-1141`): `primitiveF_neg_of_odd`, `energyFunctional_neg_of_odd`.

## Formalization notes

See `Papers/arxiv_2202_09628/README.md` (`## Formalization Notes`) regarding the
continuity/measurability hypothesis on $f$ used to establish $C^1$ regularity of the Nemytskii
functional in Lemma 7.
-/

public section

open Bundle ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2202_09628

/-! ### 1. Separability and weak-to-strong compact embedding helpers -/

section EnergyCompactness

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- The energy Hilbert space $\mathscr{E}$ of an `EllipticHeatKernelOperator` on a compact
Riemannian manifold is separable. -/
scoped instance EllipticHeatKernelOperator.separableSpace_energy
    (op : EllipticHeatKernelOperator I S) : SeparableSpace op.Energy := by
  let T : op.Energy →L[ℝ] op.Energy := (op.resolvent 0 le_rfl).comp op.toL2
  have hball_sep : ∀ n : ℕ, IsSeparable (T '' Metric.closedBall (0 : op.Energy) (n : ℝ)) :=
    fun n ↦ by
      have hsep_L2 : IsSeparable (op.toL2 '' Metric.closedBall (0 : op.Energy) (n : ℝ)) :=
        (op.toL2_compact.isCompact_closure_image_closedBall (n : ℝ)).totallyBounded.isSeparable.mono
          subset_closure
      rw [show T '' Metric.closedBall (0 : op.Energy) (n : ℝ) =
        (op.resolvent 0 le_rfl) '' (op.toL2 '' Metric.closedBall (0 : op.Energy) (n : ℝ)) from by
        rw [← Set.image_comp]; rfl]
      exact hsep_L2.image (op.resolvent 0 le_rfl).continuous
  have hrange_eq : Set.range T = ⋃ n : ℕ, T '' Metric.closedBall (0 : op.Energy) (n : ℝ) := by
    ext y
    simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨_, x, _, hx⟩ ↦ ⟨x, hx⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
    exact ⟨n, x, hn, hx⟩
  let K : Submodule ℝ op.Energy := LinearMap.range T.toLinearMap
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have horth : ⟪v, T v⟫_ℝ = 0 := (Submodule.mem_orthogonal' K v).mp hv (T v) ⟨v, rfl⟩
    have hres := op.resolvent_inner_eq 0 le_rfl (op.toL2 v) v
    rw [zero_mul, add_zero, real_inner_comm] at hres
    exact op.toL2_injective
      ((inner_self_eq_zero.mp (hres.symm.trans horth)).trans (map_zero op.toL2).symm)
  have hK_top : K.topologicalClosure = ⊤ :=
    Submodule.orthogonal_eq_bot_iff.mp
      (eq_bot_iff.mpr ((Submodule.orthogonal_le K.le_topologicalClosure).trans hK_orth.le))
  have hcl : (Set.univ : Set op.Energy) = closure (Set.range T) := by
    change (Set.univ : Set op.Energy) = (K.topologicalClosure : Set op.Energy)
    rw [hK_top]; rfl
  rw [← isSeparable_univ_iff, hcl, hrange_eq]
  exact (IsSeparable.iUnion hball_sep).closure

/-- Equivalence between convergence in `WeakSpace ℝ op.Energy` and inner-product weak convergence
against all test elements in `op.Energy`. -/
theorem EllipticHeatKernelOperator.tendsto_toWeakSpace_iff_inner
    (op : EllipticHeatKernelOperator I S) {u : ℕ → op.Energy} {u₀ : op.Energy} :
    Tendsto (fun n ↦ toWeakSpace ℝ op.Energy (u n)) atTop (𝓝 (toWeakSpace ℝ op.Energy u₀)) ↔
      ∀ w : op.Energy, Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  refine ⟨fun h w ↦ h (innerSL ℝ w), fun h φ ↦ ?_⟩
  let w : op.Energy := (InnerProductSpace.toDual ℝ op.Energy).symm φ
  simpa [w] using h w

/-- Weak convergence in $\mathscr{E}$ implies strong norm convergence in $L^q(\mathcal{S})$ for
every $1 < q < \infty$ via compactness of $\mathscr{E} \hookrightarrow L^q(\mathcal{S})$. -/
theorem EllipticHeatKernelOperator.tendsto_toLq_of_weak_tendsto
    (op : EllipticHeatKernelOperator I S) (q : ℝ≥0∞) [Fact (1 ≤ q)] (hq : 1 < q)
    (hq_top : q ≠ ∞) {u : ℕ → op.Energy} {u₀ : op.Energy}
    (hweak : ∀ w : op.Energy, Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ)) :
    Tendsto (fun n ↦ op.toLq q hq hq_top (u n)) atTop (𝓝 (op.toLq q hq hq_top u₀)) := by
  let T := op.toLq q hq hq_top
  let g : ℕ → op.Energy →L[ℝ] ℝ := fun n ↦ innerSL ℝ (u n)
  have hg_pt : ∀ w : op.Energy, ∃ C : ℝ, ∀ n : ℕ, ‖g n w‖ ≤ C := fun w ↦ by
    have hconv : Tendsto (fun n ↦ g n w) atTop (𝓝 ⟪w, u₀⟫_ℝ) := by
      have heq : (fun n ↦ g n w) = fun n ↦ ⟪w, u n⟫_ℝ :=
        funext fun n ↦ real_inner_comm w (u n)
      rw [heq]; exact hweak w
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hconv).exists_norm_le
    exact ⟨C, fun n ↦ hC (g n w) ⟨n, rfl⟩⟩
  obtain ⟨M, hM⟩ := banach_steinhaus hg_pt
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← innerSL_apply_norm ℝ]
    exact hM n
  have hK_comp : IsCompact (closure (T '' Set.range u)) :=
    (op.toLq_compact q hq hq_top).isCompact_closure_image_of_bounded hu_bdd
  have hmem : ∀ᶠ n in atTop, T (u n) ∈ closure (T '' Set.range u) :=
    Eventually.of_forall fun n ↦ subset_closure ⟨u n, ⟨n, rfl⟩, rfl⟩
  have hweak_F : Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ q (TauCeti.riemannianVolume I S)) (T (u n)))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ q (TauCeti.riemannianVolume I S)) (T u₀))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    have hweak' := (op.tendsto_toWeakSpace_iff_inner).mpr hweak
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak'
    exact hweak' (φ.comp T)
  exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK_comp hmem hweak_F

/-- Weak convergence in $\mathscr{E}$ implies strong norm convergence in $L^2(\mathcal{S})$. -/
theorem EllipticHeatKernelOperator.tendsto_toL2_of_weak_tendsto
    (op : EllipticHeatKernelOperator I S) {u : ℕ → op.Energy} {u₀ : op.Energy}
    (hweak : ∀ w : op.Energy, Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ)) :
    Tendsto (fun n ↦ op.toL2 (u n)) atTop (𝓝 (op.toL2 u₀)) := by
  have h2 : (1 : ℝ≥0∞) < 2 := by norm_num
  simp_rw [fun v ↦ Lp.ext (op.toLq_ae_eq_toL2 2 h2 (by simp) v).symm]
  exact op.tendsto_toLq_of_weak_tendsto 2 h2 (by simp) hweak

/-- Every norm-bounded sequence in $\mathscr{E}$ admits a weakly convergent subsequence. -/
theorem EllipticHeatKernelOperator.exists_weak_subseq_of_bounded
    (op : EllipticHeatKernelOperator I S) {u : ℕ → op.Energy}
    (hbounded : Bornology.IsBounded (Set.range u)) :
    ∃ (u₀ : op.Energy) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ w : op.Energy, Tendsto (fun k ↦ ⟪w, u (φ k)⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : op.Energy)).mp hbounded
  have hseq_comp : IsSeqCompact (toWeakSpace ℝ op.Energy '' Metric.closedBall (0 : op.Energy) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact
      (TauCeti.isCompact_toWeakSpace_closedBall
        TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R)
  obtain ⟨_, ⟨u₀, _, rfl⟩, φ, hφ_mono, hφ_lim⟩ :=
    hseq_comp fun n ↦ ⟨u n, hR ⟨n, rfl⟩, rfl⟩
  exact ⟨u₀, φ, hφ_mono, (op.tendsto_toWeakSpace_iff_inner (u := u ∘ φ) (u₀ := u₀)).mp hφ_lim⟩

end EnergyCompactness

/-! ### 2. Quadratic potential form $a \in L^p(\mathcal{S})$ ($p > 1$) -/

section HolderHelpers

private lemma holderTriple_ofReal {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a⁻¹ + b⁻¹ = c⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal b) (ENNReal.ofReal c) where
  inv_add_inv_eq_inv := by
    rw [← ENNReal.ofReal_inv_of_pos ha, ← ENNReal.ofReal_inv_of_pos hb,
      ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_add (inv_nonneg.mpr ha.le)
        (inv_nonneg.mpr hb.le), h]

private lemma memLp_and_eLpNorm_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q r : ℝ≥0∞} (hr : 0 < r) {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ)
    [ENNReal.HolderTriple p q r] :
    MemLp (fun x ↦ f x * g x) r μ ∧
      eLpNorm (fun x ↦ f x * g x) r μ ≤ eLpNorm f p μ * eLpNorm g q μ := by
  rw [show (fun x ↦ f x * g x) = f • g from funext fun x ↦ (smul_eq_mul _ _).symm]
  exact ⟨hf.smul hg, eLpNorm_smul_le_mul_eLpNorm_of_pos hr⟩

private lemma abs_integral_mul_le_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} {f g : α → ℝ} (hf : MemLp f p μ) (hg : MemLp g q μ)
    [ENNReal.HolderTriple p q 1] :
    Integrable (fun x ↦ f x * g x) μ ∧
      |∫ x, f x * g x ∂μ| ≤ (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := by
  obtain ⟨hm, heLp⟩ := memLp_and_eLpNorm_mul_le zero_lt_one hf hg
  have hint : Integrable (fun x ↦ f x * g x) μ := memLp_one_iff_integrable.mp hm
  refine ⟨hint, ?_⟩
  have hint_norm : ∫ x, |f x * g x| ∂μ = (eLpNorm (fun x ↦ f x * g x) 1 μ).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
    simp only [Real.norm_eq_abs]
  calc |∫ x, f x * g x ∂μ|
      ≤ ∫ x, |f x * g x| ∂μ := abs_integral_le_integral_abs
    _ = (eLpNorm (fun x ↦ f x * g x) 1 μ).toReal := hint_norm
    _ ≤ (eLpNorm f p μ * eLpNorm g q μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) heLp
    _ = (eLpNorm f p μ).toReal * (eLpNorm g q μ).toReal := ENNReal.toReal_mul

end HolderHelpers

section QuadPotential

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Bilinear potential form $(u, v) \mapsto \int_{\mathcal{S}} a(x) u(x) v(x)\,\mathrm{d}x$ on
$\mathscr{E}$. -/
noncomputable def quadPotential (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    (u v : op.Energy) : ℝ :=
  ∫ x, a x * (op.toL2 u x) * (op.toL2 v x) ∂(TauCeti.riemannianVolume I S)

/-- Definitional characterization of `quadPotential`. -/
theorem quadPotential_def (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (u v : op.Energy) :
    quadPotential op a u v =
      ∫ x, a x * (op.toL2 u x) * (op.toL2 v x) ∂(TauCeti.riemannianVolume I S) := by
  rfl

/-- Symmetry of `quadPotential`. -/
theorem quadPotential_symm (op : EllipticHeatKernelOperator I S) (a : S → ℝ) (u v : op.Energy) :
    quadPotential op a u v = quadPotential op a v u := by
  rw [quadPotential_def, quadPotential_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

private theorem quadPotential_memLp_aux (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) :
    ∃ (q : ℝ≥0∞) (_ : Fact (1 ≤ q)) (hq : 1 < q) (hq_top : q ≠ ∞) (C₀ : ℝ),
      0 ≤ C₀ ∧ ∀ u v : op.Energy,
        Integrable (fun x ↦ a x * (op.toL2 u x) * (op.toL2 v x))
          (TauCeti.riemannianVolume I S) ∧
        |quadPotential op a u v| ≤
          C₀ * ‖op.toLq q hq hq_top u‖ * ‖op.toLq q hq hq_top v‖ := by
  let μ := TauCeti.riemannianVolume I S
  let p' : ℝ≥0∞ := min p 2
  have hp'1 : 1 < p' := lt_min hp (by norm_num)
  have hp'_top : p' ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right p 2)
  have ha' : MemLp a p' μ := ha.mono_exponent (min_le_left p 2)
  let p₀ : ℝ := p'.toReal
  have hp₀ : 1 < p₀ := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp'_top).mpr hp'1
  have hp₀_pos : 0 < p₀ := zero_lt_one.trans hp₀
  have hp₀_sub : 0 < p₀ - 1 := sub_pos.mpr hp₀
  have hp'_eq : ENNReal.ofReal p₀ = p' := ENNReal.ofReal_toReal hp'_top
  let r₀ : ℝ := p₀ / (p₀ - 1)
  have hr₀_pos : 0 < r₀ := div_pos hp₀_pos hp₀_sub
  let q₀ : ℝ := 2 * r₀
  have hq₀_one : 1 < q₀ := by
    have hr₀_one : 1 < r₀ := (one_lt_div hp₀_sub).mpr (by linarith)
    linarith
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_one
  let r : ℝ≥0∞ := ENNReal.ofReal r₀
  let q : ℝ≥0∞ := ENNReal.ofReal q₀
  have hq : 1 < q := by rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hq₀_pos]
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hfact : Fact (1 ≤ q) := ⟨hq.le⟩
  have h_qqr : ENNReal.HolderTriple q q r :=
    holderTriple_ofReal hq₀_pos hq₀_pos hr₀_pos (by dsimp [q₀]; field_simp [hr₀_pos.ne']; ring)
  have h_p'r1 : ENNReal.HolderTriple p' r 1 := by
    rw [← hp'_eq, ← ENNReal.ofReal_one]
    exact holderTriple_ofReal hp₀_pos hr₀_pos zero_lt_one
      (by dsimp [r₀]; field_simp [hp₀_pos.ne', hp₀_sub.ne']; ring)
  refine ⟨q, hfact, hq, hq_top, (eLpNorm a p' μ).toReal, ENNReal.toReal_nonneg, fun u v ↦ ?_⟩
  let uq := op.toLq q hq hq_top u
  let vq := op.toLq q hq hq_top v
  obtain ⟨huv_r, huv_norm⟩ :=
    memLp_and_eLpNorm_mul_le (ENNReal.ofReal_pos.mpr hr₀_pos) (Lp.memLp uq) (Lp.memLp vq)
  obtain ⟨hint_q, habs_q⟩ := abs_integral_mul_le_eLpNorm ha' huv_r
  have hae : (fun x ↦ a x * (uq x * vq x)) =ᵐ[μ]
      fun x ↦ a x * (op.toL2 u x) * (op.toL2 v x) := by
    filter_upwards [op.toLq_ae_eq_toL2 q hq hq_top u, op.toLq_ae_eq_toL2 q hq hq_top v]
      with x hux hvx
    rw [hux, hvx, mul_assoc]
  refine ⟨hint_q.congr hae, ?_⟩
  rw [quadPotential_def, ← integral_congr_ae hae]
  have htop : eLpNorm uq q μ * eLpNorm vq q μ ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.memLp uq).eLpNorm_ne_top (Lp.memLp vq).eLpNorm_ne_top
  have hle_r : (eLpNorm (fun x ↦ uq x * vq x) r μ).toReal ≤ ‖uq‖ * ‖vq‖ := by
    rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono htop huv_norm
  calc |∫ x, a x * (uq x * vq x) ∂μ|
      ≤ (eLpNorm a p' μ).toReal * (eLpNorm (fun x ↦ uq x * vq x) r μ).toReal := habs_q
    _ ≤ (eLpNorm a p' μ).toReal * (‖uq‖ * ‖vq‖) :=
          mul_le_mul_of_nonneg_left hle_r ENNReal.toReal_nonneg
    _ = (eLpNorm a p' μ).toReal * ‖uq‖ * ‖vq‖ := (mul_assoc _ _ _).symm

/-- For $a \in L^p(\mathcal{S})$ with $p > 1$ and $u, v \in \mathscr{E}$, the product $a u v$ is
integrable with respect to Riemannian volume. -/
theorem integrable_quadPotential_of_memLp (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) (u v : op.Energy) :
    Integrable (fun x ↦ a x * (op.toL2 u x) * (op.toL2 v x)) (TauCeti.riemannianVolume I S) :=
  ((quadPotential_memLp_aux op hp ha).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
    u v).1

/-- Boundedness of `quadPotential` on $\mathscr{E} \times \mathscr{E}$ for $a \in L^p(\mathcal{S})$
with $p > 1$. -/
theorem exists_abs_quadPotential_le (op : EllipticHeatKernelOperator I S) {a : S → ℝ} {p : ℝ≥0∞}
    (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) :
    ∃ C ≥ 0, ∀ u v : op.Energy, |quadPotential op a u v| ≤ C * ‖u‖ * ‖v‖ := by
  obtain ⟨q, hfact, hq, hq_top, C₀, hC₀, h⟩ := quadPotential_memLp_aux op hp ha
  let T := op.toLq q hq hq_top
  refine ⟨C₀ * ‖T‖ * ‖T‖, by positivity, fun u v ↦ ?_⟩
  calc |quadPotential op a u v|
      ≤ C₀ * ‖T u‖ * ‖T v‖ := (h u v).2
    _ ≤ C₀ * (‖T‖ * ‖u‖) * (‖T‖ * ‖v‖) := by
          gcongr
          · exact T.le_opNorm u
          · exact T.le_opNorm v
    _ = (C₀ * ‖T‖ * ‖T‖) * ‖u‖ * ‖v‖ := by ring

/-- Continuous bilinear form on $\mathscr{E}$ representing
$(u, v) \mapsto \int_{\mathcal{S}} a(x) u(x) v(x)\,\mathrm{d}x$ for $a \in L^p(\mathcal{S})$
($p > 1$). -/
noncomputable def quadPotentialCLM (op : EllipticHeatKernelOperator I S) {a : S → ℝ} {p : ℝ≥0∞}
    (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) :
    op.Energy →L[ℝ] op.Energy →L[ℝ] ℝ := by
  let μ := TauCeti.riemannianVolume I S
  have hadd_r : ∀ u v₁ v₂ : op.Energy, quadPotential op a u (v₁ + v₂) =
      quadPotential op a u v₁ + quadPotential op a u v₂ := fun u v₁ v₂ ↦ by
    have hae : (fun x ↦ a x * op.toL2 u x * op.toL2 (v₁ + v₂) x) =ᵐ[μ]
        fun x ↦ a x * op.toL2 u x * op.toL2 v₁ x + a x * op.toL2 u x * op.toL2 v₂ x := by
      filter_upwards [op.toL2.map_add v₁ v₂ ▸ Lp.coeFn_add (op.toL2 v₁) (op.toL2 v₂)] with x hx
      simp only [Pi.add_apply] at hx; rw [hx, mul_add]
    rw [quadPotential_def, integral_congr_ae hae,
      integral_add (integrable_quadPotential_of_memLp op hp ha u v₁)
        (integrable_quadPotential_of_memLp op hp ha u v₂)]
    rfl
  have hsmul_r : ∀ (c : ℝ) (u v : op.Energy),
      quadPotential op a u (c • v) = c * quadPotential op a u v := fun c u v ↦ by
    have hae : (fun x ↦ a x * op.toL2 u x * op.toL2 (c • v) x) =ᵐ[μ]
        fun x ↦ c * (a x * op.toL2 u x * op.toL2 v x) := by
      filter_upwards [op.toL2.map_smul c v ▸ Lp.coeFn_smul c (op.toL2 v)] with x hx
      simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring
    rw [quadPotential_def, integral_congr_ae hae, integral_const_mul]; rfl
  let B : op.Energy →ₗ[ℝ] op.Energy →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := quadPotential op a u
          map_add' := hadd_r u
          map_smul' := fun c v ↦ by simpa using hsmul_r c u v }
      map_add' := fun u₁ u₂ ↦ by
        ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [quadPotential_symm op a (u₁ + u₂) v, hadd_r, quadPotential_symm op a v u₁,
          quadPotential_symm op a v u₂]
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul]
        rw [quadPotential_symm op a (c • u) v, hsmul_r, quadPotential_symm op a v u] }
  exact B.mkContinuous₂ (exists_abs_quadPotential_le op hp ha).choose
    (exists_abs_quadPotential_le op hp ha).choose_spec.2

/-- Evaluation formula for `quadPotentialCLM`. -/
@[simp, grind =] theorem quadPotentialCLM_apply (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) (u v : op.Energy) :
    quadPotentialCLM op hp ha u v = quadPotential op a u v := by rfl

/-- Fréchet derivative of $u \mapsto \frac{1}{2} \int_{\mathcal{S}} a(x) u(x)^2\,\mathrm{d}x$ on
$\mathscr{E}$. -/
theorem hasFDerivAt_half_quadPotential (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) (u : op.Energy) :
    HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * quadPotential op a w w)
      (quadPotentialCLM op hp ha u) u := by
  let B := quadPotentialCLM op hp ha
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := (1 / 2 : ℝ) * ‖B‖ + 1
  have hM : 0 < M := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : op.Energy) (div_pos hε hM)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hdiff : (1 / 2 : ℝ) * quadPotential op a (u + h) (u + h) -
      (1 / 2 : ℝ) * quadPotential op a u u - B u h = (1 / 2 : ℝ) * B h h := by
    change (1 / 2 : ℝ) * B (u + h) (u + h) - (1 / 2 : ℝ) * B u u - B u h = (1 / 2 : ℝ) * B h h
    simp only [map_add, add_apply]
    have hsym : B h u = B u h := quadPotential_symm op a h u
    linarith
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hBhh : |B h h| ≤ ‖B‖ * ‖h‖ * ‖h‖ :=
    (B h).le_opNorm h |>.trans (mul_le_mul_of_nonneg_right (B.le_opNorm h) (norm_nonneg h))
  calc (1 / 2 : ℝ) * |B h h|
      ≤ ((1 / 2 : ℝ) * ‖B‖ * ‖h‖) * ‖h‖ := by nlinarith
    _ ≤ (M * (ε / M)) * ‖h‖ := by
          gcongr
          dsimp only [M]
          nlinarith [norm_nonneg h, div_nonneg hε.le hM.le]
    _ = ε * ‖h‖ := by field_simp [hM.ne']

/-- $C^1$ regularity of $u \mapsto \frac{1}{2} \int_{\mathcal{S}} a(x) u(x)^2\,\mathrm{d}x$ on
$\mathscr{E}$ for $a \in L^p(\mathcal{S})$ ($p > 1$). -/
theorem contDiff_half_quadPotential (op : EllipticHeatKernelOperator I S) {a : S → ℝ} {p : ℝ≥0∞}
    (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) :
    ContDiff ℝ 1 (fun w ↦ (1 / 2 : ℝ) * quadPotential op a w w) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_half_quadPotential op hp ha u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun w ↦ (1 / 2 : ℝ) * quadPotential op a w w) = quadPotentialCLM op hp ha from
    funext fun u ↦ (hasFDerivAt_half_quadPotential op hp ha u).fderiv]
  exact (quadPotentialCLM op hp ha).continuous

/-- Weak continuity of the quadratic potential form along weakly convergent sequences in
$\mathscr{E}$: both $\int_{\mathcal{S}} a (u_n - u_0)^2 \to 0$ and
$\int_{\mathcal{S}} a u_n^2 \to \int_{\mathcal{S}} a u_0^2$. -/
theorem tendsto_quadPotential_sub_of_weak_tendsto (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S))
    {u : ℕ → op.Energy} {u₀ : op.Energy}
    (hweak : ∀ w : op.Energy, Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ)) :
    Tendsto (fun n ↦ quadPotential op a (u n - u₀) (u n - u₀)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ quadPotential op a (u n) (u n)) atTop (𝓝 (quadPotential op a u₀ u₀)) := by
  obtain ⟨q, hfact, hq, hq_top, C₀, _, hbound⟩ := quadPotential_memLp_aux op hp ha
  let T := op.toLq q hq hq_top
  have hT_lim : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) :=
    op.tendsto_toLq_of_weak_tendsto q hq hq_top hweak
  have hT_sub_norm : Tendsto (fun n ↦ ‖T (u n - u₀)‖) atTop (𝓝 0) := by
    simp_rw [map_sub]; exact tendsto_iff_norm_sub_tendsto_zero.mp hT_lim
  have hlim1 : Tendsto (fun n ↦ C₀ * ‖T (u n - u₀)‖ * ‖T (u n - u₀)‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = C₀ * 0 * 0 by ring]
    exact (tendsto_const_nhds.mul hT_sub_norm).mul hT_sub_norm
  refine ⟨squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact (hbound _ _).2) hlim1, ?_⟩
  let B := quadPotentialCLM op hp ha
  have hdiff_eq : ∀ n : ℕ, quadPotential op a (u n) (u n) - quadPotential op a u₀ u₀ =
      quadPotential op a (u n - u₀) (u n + u₀) := fun n ↦ by
    have h1 : B (u n - u₀) (u n + u₀) = B (u n) (u n) - B u₀ u₀ := by
      simp only [map_sub, map_add, sub_apply, B, quadPotentialCLM_apply]
      rw [quadPotential_symm op a (u n) u₀]; ring
    exact h1.symm
  rw [← tendsto_sub_nhds_zero_iff]; simp_rw [hdiff_eq]
  have hT_add_norm : Tendsto (fun n ↦ ‖T (u n + u₀)‖) atTop (𝓝 ‖T u₀ + T u₀‖) := by
    simp_rw [map_add]; exact (hT_lim.add tendsto_const_nhds).norm
  have hlim2 : Tendsto (fun n ↦ C₀ * ‖T (u n - u₀)‖ * ‖T (u n + u₀)‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = C₀ * 0 * ‖T u₀ + T u₀‖ by ring]
    exact (tendsto_const_nhds.mul hT_sub_norm).mul hT_add_norm
  exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact (hbound _ _).2) hlim2

end QuadPotential

/-! ### 3. Nemytskii nonlinear term and primitive regularity -/

section NemytskiiHelpers

private lemma rpow_abs_le_one_add_rpow_abs {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (z : ℝ) :
    |z| ^ r ≤ 1 + |z| ^ s := by
  have hs_nonneg : 0 ≤ |z| ^ s := Real.rpow_nonneg (abs_nonneg z) s
  rcases le_or_gt |z| 1 with hz | hz
  · linarith [(Real.rpow_le_rpow (abs_nonneg z) hz hr).trans_eq (Real.one_rpow r)]
  · linarith [Real.rpow_le_rpow_of_exponent_le hz.le hrs]

private lemma add_rpow_le_two_rpow {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  rcases le_total a b with hab | hba
  · calc (a + b) ^ p ≤ (2 * b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = (2 : ℝ) ^ p * b ^ p := Real.mul_rpow zero_le_two hb
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by gcongr; linarith [Real.rpow_nonneg ha p]
  · calc (a + b) ^ p ≤ (2 * a) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) (by linarith) hp
      _ = (2 : ℝ) ^ p * a ^ p := Real.mul_rpow zero_le_two ha
      _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by gcongr; linarith [Real.rpow_nonneg hb p]

private lemma nonneg_const_of_growth {S : Type*} {f : S → ℝ → ℝ} {r C : ℝ}
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (x : S) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((abs_nonneg (f x 0)).trans (hgrow x 0))
    (by linarith [Real.rpow_nonneg (abs_nonneg 0) r])

private lemma nemytskii_rpow_le_general {S : Type*} {f : S → ℝ → ℝ} {r C q₀ s₀ : ℝ}
    (hr : 0 ≤ r) (hs₀ : 0 < s₀) (hrs : r * s₀ ≤ q₀)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (x : S) (z : ℝ) :
    |f x z| ^ s₀ ≤ (4 * C) ^ s₀ * (1 + |z| ^ q₀) := by
  have hC : 0 ≤ C := nonneg_const_of_growth hgrow x
  have hpt : |f x z| ≤ 2 * C * (1 + |z| ^ (q₀ / s₀)) := by
    have h1 := hgrow x z
    have h2 := rpow_abs_le_one_add_rpow_abs hr ((le_div_iff₀ hs₀).mpr hrs) z
    nlinarith [Real.rpow_nonneg (abs_nonneg z) (q₀ / s₀)]
  calc |f x z| ^ s₀
      ≤ (2 * C * (1 + |z| ^ (q₀ / s₀))) ^ s₀ := Real.rpow_le_rpow (abs_nonneg _) hpt hs₀.le
    _ = (2 * C) ^ s₀ * (1 + |z| ^ (q₀ / s₀)) ^ s₀ := Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (2 * C) ^ s₀ * ((2 : ℝ) ^ s₀ * (1 ^ s₀ + (|z| ^ (q₀ / s₀)) ^ s₀)) :=
          mul_le_mul_of_nonneg_left
            (add_rpow_le_two_rpow zero_le_one (Real.rpow_nonneg (abs_nonneg _) _) hs₀.le)
            (Real.rpow_nonneg (by positivity) _)
    _ = (4 * C) ^ s₀ * (1 + |z| ^ q₀) := by
          rw [Real.one_rpow, ← Real.rpow_mul (abs_nonneg _), div_mul_cancel₀ q₀ hs₀.ne',
            ← mul_assoc, ← Real.mul_rpow (by positivity) zero_le_two,
            show 2 * C * 2 = 4 * C by ring]

private lemma hasDerivAt_primitiveF {S : Type*} {f : S → ℝ → ℝ} (x : S) (hfx : Continuous (f x))
    (w : ℝ) : HasDerivAt (primitiveF f x) (f x w) w := by
  rw [show primitiveF f x = fun u ↦ ∫ r in (0 : ℝ)..u, f x r from funext (primitiveF_def f x)]
  exact (intervalIntegral.integral_hasStrictDerivAt_right (hfx.intervalIntegrable 0 w)
    (hfx.stronglyMeasurableAtFilter volume (𝓝 w)) hfx.continuousAt).hasDerivAt

private lemma hasDerivAt_primitiveF_affine {S : Type*} {f : S → ℝ → ℝ} (x : S)
    (hfx : Continuous (f x)) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ primitiveF f x (a + s * b)) (f x (a + t * b) * b) t :=
  (hasDerivAt_primitiveF x hfx (a + t * b)).comp t
    (by simpa using ((hasDerivAt_id t).mul_const b).const_add a)

end NemytskiiHelpers

section PrimitiveBounds

/-- Pointwise polynomial growth bound for $F(x, z) = \int_0^z f(x, t)\,\mathrm{d}t$: if
$|f(x, z)| \le C (1 + |z|^r)$ with $r \ge 0$, then
$|F(x, z)| \le C \left(|z| + \frac{|z|^{r + 1}}{r + 1}\right)$. -/
theorem abs_primitiveF_le {S : Type*} {f : S → ℝ → ℝ} {r C : ℝ}
    (hr : 0 ≤ r) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (x : S)
    (hf_loc : LocallyIntegrable (f x) volume) (z : ℝ) :
    |primitiveF f x z| ≤ C * (|z| + |z| ^ (r + 1) / (r + 1)) := by
  have hr1_pos : 0 < r + 1 := by linarith
  have hint_maj : ∀ s : ℝ, 0 ≤ s →
      ∫ t in (0 : ℝ)..s, C * (1 + t ^ r) = C * (s + s ^ (r + 1) / (r + 1)) := fun s hs ↦ by
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 s := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ t ^ r) volume 0 s :=
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr).intervalIntegrable_of_Icc hs
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
      integral_rpow (Or.inl (by linarith : -1 < r)), Real.zero_rpow hr1_pos.ne', sub_zero]
  rcases le_total 0 z with hz | hz
  · have hfi : IntervalIntegrable (f x) volume 0 z :=
      (hf_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    rw [primitiveF_def, abs_of_nonneg hz, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hz).trans
      ((intervalIntegral.integral_mono_on hz hfi.norm ((intervalIntegrable_const.add
        ((ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hr).intervalIntegrable_of_Icc
          hz)).const_mul C) fun t ht ↦ ?_).trans_eq (hint_maj z hz))
    rw [Real.norm_eq_abs]; have hg := hgrow x t; rwa [abs_of_nonneg ht.1] at hg
  · have hfi : IntervalIntegrable (f x) volume z 0 :=
      (hf_loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
    have hmaj_neg : IntervalIntegrable (fun t : ℝ ↦ C * (1 + (-t) ^ r)) volume z 0 :=
      (intervalIntegrable_const.add ((ContinuousOn.rpow_const continuousOn_id.neg
        fun _ _ ↦ Or.inr hr).intervalIntegrable_of_Icc hz)).const_mul C
    have hint_neg : ∫ t in z..(0 : ℝ), C * (1 + (-t) ^ r) =
        C * (-z + (-z) ^ (r + 1) / (r + 1)) := by
      rw [intervalIntegral.integral_comp_neg (f := fun t ↦ C * (1 + t ^ r)), neg_zero]
      exact hint_maj (-z) (neg_nonneg.mpr hz)
    rw [primitiveF_def, intervalIntegral.integral_symm z 0, abs_neg, abs_of_nonpos hz,
      ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hz).trans
      ((intervalIntegral.integral_mono_on hz hfi.norm hmaj_neg fun t ht ↦ ?_).trans_eq hint_neg)
    rw [Real.norm_eq_abs]; have hg := hgrow x t; rwa [abs_of_nonpos ht.2] at hg

private theorem primitiveF_eq_unit_integral {S : Type*} {f : S → ℝ → ℝ} (x : S)
    (hfx : Continuous (f x)) (z : ℝ) :
    primitiveF f x z = ∫ s in (0 : ℝ)..1, f x (s * z) * z := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ primitiveF f x (t * z)) (f x (s * z) * z) s := fun s _ ↦ by
    simpa only [zero_add] using hasDerivAt_primitiveF_affine x hfx 0 z s
  have hint : IntervalIntegrable (fun s : ℝ ↦ f x (s * z) * z) volume 0 1 :=
    ((hfx.comp (continuous_id.mul continuous_const)).mul continuous_const).intervalIntegrable 0 1
  simpa [one_mul, zero_mul] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

private theorem continuous_uncurry_primitiveF {S : Type*} [TopologicalSpace S]
    [FirstCountableTopology S] [CompactSpace S] {f : S → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (primitiveF f)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, z₀⟩
  have heq : Function.uncurry (primitiveF f) =
      fun p : S × ℝ ↦ ∫ s in (0 : ℝ)..1, f p.1 (s * p.2) * p.2 := by
    ext ⟨x, z⟩
    exact primitiveF_eq_unit_integral x (hf_cont.comp (Continuous.prodMk_right x)) z
  rw [heq]
  let K : Set (S × ℝ) := Set.univ ×ˢ Set.Icc (-(|z₀| + 1)) (|z₀| + 1)
  have hK_comp : IsCompact K := isCompact_univ.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hf_cont.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval
    (bound := fun _ ↦ (max M 0) * (|z₀| + 1)) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun _ ↦ ?_
    exact (((hf_cont.comp (continuous_const.prodMk (continuous_id.mul continuous_const))).mul
      continuous_const).aestronglyMeasurable)
  · have hnhds : {p : S × ℝ | |p.2| < |z₀| + 1} ∈ 𝓝 (x₀, z₀) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds (lt_add_one |z₀|)
    filter_upwards [hnhds] with p hp
    filter_upwards with s hs
    have hs01 : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hs
    have habs_sp : |s * p.2| ≤ |z₀| + 1 := by
      rw [abs_mul, abs_of_pos hs01.1]
      calc s * |p.2| ≤ 1 * (|z₀| + 1) := mul_le_mul hs01.2 hp.le (abs_nonneg _) zero_le_one
        _ = |z₀| + 1 := one_mul _
    have hsp_mem : (p.1, s * p.2) ∈ K :=
      ⟨trivial, by linarith [neg_abs_le (s * p.2)], (le_abs_self _).trans habs_sp⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hM _ hsp_mem).trans (le_max_left M 0)) hp.le (abs_nonneg _)
      (le_max_right M 0)
  · refine Eventually.of_forall fun _ _ ↦ ?_
    exact (((hf_cont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd))).mul
      continuous_snd).continuousAt)

end PrimitiveBounds

section NemytskiiRegularity

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

private noncomputable def nemytskiiExp (r : ℝ) : ℝ := max 2 (r + 1)

private lemma nemytskiiExp_gt_one (r : ℝ) : 1 < nemytskiiExp r :=
  lt_of_lt_of_le one_lt_two (le_max_left 2 (r + 1))

private lemma le_nemytskiiExp_sub_one (r : ℝ) : r ≤ nemytskiiExp r - 1 := by
  dsimp [nemytskiiExp]; linarith [le_max_right 2 (r + 1)]

private lemma exists_nemytskii_exp {r : ℝ} (hr : 0 ≤ r) :
    let q₀ := nemytskiiExp r
    let q := ENNReal.ofReal q₀
    let q' := ENNReal.ofReal (q₀ / (q₀ - 1))
    Fact (1 ≤ q) ∧ 1 < q ∧ q ≠ ∞ ∧ ENNReal.HolderTriple q' q 1 := by
  have _ := hr
  let q₀ := nemytskiiExp r
  have hq₀ : 1 < q₀ := nemytskiiExp_gt_one r
  have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  have hq₀'_pos : 0 < q₀ / (q₀ - 1) := div_pos hq₀_pos hq₀_sub
  have hq : 1 < ENNReal.ofReal q₀ := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff hq₀_pos]
  refine ⟨⟨hq.le⟩, hq, ENNReal.ofReal_ne_top, ?_⟩
  rw [← ENNReal.ofReal_one]
  exact holderTriple_ofReal hq₀'_pos hq₀_pos zero_lt_one (by
    field_simp [hq₀_pos.ne', hq₀_sub.ne']; rw [sub_add_cancel, div_self hq₀_pos.ne'])

/-- Integrability of $x \mapsto F(x, u(x))$ for $u \in \mathscr{E}$ under polynomial growth of
$f$. -/
theorem integrable_primitiveF_comp (op : EllipticHeatKernelOperator I S) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    Integrable (fun x ↦ primitiveF f x (op.toL2 u x)) (TauCeti.riemannianVolume I S) := by
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    have hC : 0 ≤ C := nonneg_const_of_growth hgrow x₀
    let q₀ := nemytskiiExp r
    have hq₀_one : 1 < q₀ := nemytskiiExp_gt_one r
    have hq₀_pos : 0 < q₀ := zero_lt_one.trans hq₀_one
    have hrq : r ≤ q₀ - 1 := le_nemytskiiExp_sub_one r
    obtain ⟨hfact, hq, hq_top, _⟩ := exists_nemytskii_exp hr
    let uq := op.toLq (ENNReal.ofReal q₀) hq hq_top u
    have huq_rpow : Integrable (fun x ↦ ‖uq x‖ ^ q₀) (TauCeti.riemannianVolume I S) := by
      have h := (Lp.memLp uq).integrable_norm_rpow (zero_lt_one.trans hq).ne' hq_top
      rwa [ENNReal.toReal_ofReal hq₀_pos.le] at h
    have hmaj_int : Integrable (fun x ↦ C * ((1 + ‖uq x‖ ^ q₀) +
        (1 + ‖uq x‖ ^ q₀) / (r + 1))) (TauCeti.riemannianVolume I S) :=
      (((integrable_const 1).add huq_rpow).add
        (((integrable_const 1).add huq_rpow).div_const (r + 1))).const_mul C
    have hF_meas : AEStronglyMeasurable (fun x ↦ primitiveF f x (uq x))
        (TauCeti.riemannianVolume I S) :=
      (continuous_uncurry_primitiveF hf_cont).comp_aestronglyMeasurable
        (measurable_id.aestronglyMeasurable.prodMk (Lp.memLp uq).aestronglyMeasurable)
    have hF_int : Integrable (fun x ↦ primitiveF f x (uq x)) (TauCeti.riemannianVolume I S) := by
      refine hmaj_int.mono' hF_meas (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      have hz1 : |uq x| ≤ 1 + ‖uq x‖ ^ q₀ := by
        simpa [Real.norm_eq_abs] using rpow_abs_le_one_add_rpow_abs zero_le_one hq₀_one.le (uq x)
      have hzr : |uq x| ^ (r + 1) ≤ 1 + ‖uq x‖ ^ q₀ := by
        simpa [Real.norm_eq_abs] using
          rpow_abs_le_one_add_rpow_abs (by linarith) (by linarith) (uq x)
      calc |primitiveF f x (uq x)|
          ≤ C * (|uq x| + |uq x| ^ (r + 1) / (r + 1)) :=
            abs_primitiveF_le hr hgrow x
              ((hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable) (uq x)
        _ ≤ C * ((1 + ‖uq x‖ ^ q₀) + (1 + ‖uq x‖ ^ q₀) / (r + 1)) := by gcongr
    refine hF_int.congr (by
      filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u] with x hx; rw [hx])
  · have : IsEmpty S := not_nonempty_iff.mp hS
    exact (integrable_const (0 : ℝ)).congr (Eventually.of_forall fun x ↦ IsEmpty.elim ‹IsEmpty S› x)

/-- $L^{s_0}$ membership of the Nemytskii composition $x \mapsto f(x, U(x))$ when $U \in L^{q_0}$
and $|f(x, z)| \le C (1 + |z|^r)$ with $r s_0 \le q_0$. -/
theorem memLp_nemytskii_of_memLp_general {f : S → ℝ → ℝ} {r C q₀ s₀ : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r) (hq₀ : 0 < q₀) (hs₀ : 0 < s₀)
    (hrs : r * s₀ ≤ q₀) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {U : S → ℝ} (hU : MemLp U (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)) :
    MemLp (fun x ↦ f x (U x)) (ENNReal.ofReal s₀) (TauCeti.riemannianVolume I S) := by
  by_cases hS : Nonempty S
  · have hmeas : AEStronglyMeasurable (fun x ↦ f x (U x)) (TauCeti.riemannianVolume I S) :=
      hf_cont.comp_aestronglyMeasurable
        (measurable_id.aestronglyMeasurable.prodMk hU.aestronglyMeasurable)
    rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hs₀).ne'
      ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hs₀.le]
    have hU_rpow : Integrable (fun x ↦ ‖U x‖ ^ q₀) (TauCeti.riemannianVolume I S) := by
      have h := hU.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq₀).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hq₀.le] at h
    have hmaj : Integrable (fun x ↦ (4 * C) ^ s₀ * (1 + ‖U x‖ ^ q₀))
        (TauCeti.riemannianVolume I S) :=
      ((integrable_const 1).add hU_rpow).const_mul _
    refine hmaj.mono' ((Real.continuous_rpow_const hs₀.le).comp_aestronglyMeasurable
      hmeas.norm) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_eq_abs]
    exact nemytskii_rpow_le_general hr hs₀ hrs hgrow x (U x)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    exact (memLp_const (0 : ℝ)).ae_eq (Eventually.of_forall fun x ↦ IsEmpty.elim ‹IsEmpty S› x)

omit [MetricSpace S] [CompactSpace S] [BorelSpace S] in
private lemma integral_abs_rpow_eq_toReal_eLpNorm_rpow {μ : Measure S} {g : S → ℝ} {p : ℝ}
    (hp : 0 < p) (hg : MemLp g (ENNReal.ofReal p) μ) :
    ∫ x, |g x| ^ p ∂μ = (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ p := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hint : Integrable (fun x ↦ |g x| ^ p) μ := by
    have h := hg.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
    rwa [ENNReal.toReal_ofReal hp.le] at h
  have hofReal : ∫⁻ x, ‖g x‖ₑ ^ p ∂μ = ENNReal.ofReal (∫ x, |g x| ^ p ∂μ) := by
    rw [lintegral_congr fun _ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]]
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).symm
  have hnonneg : 0 ≤ ∫ x, |g x| ^ p ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le, hofReal, ENNReal.toReal_rpow, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, ENNReal.toReal_ofReal hnonneg]

/-- Continuity of the Nemytskii operator from $L^{q_0}(\mathcal{S})$ into $L^{s_0}(\mathcal{S})$
for $1 \le q_0$, $0 < s_0$, and $0 \le r$ with $r s_0 \le q_0$. -/
theorem tendsto_nemytskii_Lp_general_of_tendsto_Lp {f : S → ℝ → ℝ} {r C q₀ s₀ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q₀)]
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r) (hq₀ : 0 < q₀) (hs₀ : 0 < s₀)
    (hrs : r * s₀ ≤ q₀) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {U : ℕ → Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    {U₀ : Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    (hlim : Tendsto U atTop (𝓝 U₀)) :
    Tendsto
      (fun n ↦ ∫ x, |f x (U n x) - f x (U₀ x)| ^ s₀ ∂(TauCeti.riemannianVolume I S))
      atTop (𝓝 0) := by
  let μ := TauCeti.riemannianVolume I S
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    have hC : 0 ≤ C := nonneg_const_of_growth hgrow x₀
    let K₀ : ℝ := (2 : ℝ) ^ s₀ * (4 * C) ^ s₀
    let K₁ : ℝ := K₀ * (2 + (2 : ℝ) ^ q₀)
    let K₂ : ℝ := K₀ * (2 : ℝ) ^ q₀
    let B : S → ℝ := fun x ↦ K₁ * (1 + ‖U₀ x‖ ^ q₀)
    have hB_nonneg : ∀ x : S, 0 ≤ B x := fun _ ↦ by positivity
    have hU₀_rpow : Integrable (fun x ↦ ‖U₀ x‖ ^ q₀) μ := by
      have h := (Lp.memLp U₀).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq₀).ne'
        ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hq₀.le] at h
    have hB_int : Integrable B μ := ((integrable_const 1).add hU₀_rpow).const_mul K₁
    have hpt_bound : ∀ (n : ℕ) (x : S),
        |f x (U n x) - f x (U₀ x)| ^ s₀ ≤ B x + K₂ * |U n x - U₀ x| ^ q₀ := fun n x ↦ by
      have hUn_pow : |U n x| ^ q₀ ≤ (2 : ℝ) ^ q₀ * (|U₀ x| ^ q₀ + |U n x - U₀ x| ^ q₀) := by
        have htri : |U n x| ≤ |U₀ x| + |U n x - U₀ x| :=
          (congrArg abs (show U n x = U₀ x + (U n x - U₀ x) by ring)).trans_le (abs_add_le _ _)
        exact (Real.rpow_le_rpow (abs_nonneg _) htri hq₀.le).trans
          (add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hq₀.le)
      calc |f x (U n x) - f x (U₀ x)| ^ s₀
          ≤ (|f x (U n x)| + |f x (U₀ x)|) ^ s₀ :=
              Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hs₀.le
        _ ≤ (2 : ℝ) ^ s₀ * (|f x (U n x)| ^ s₀ + |f x (U₀ x)| ^ s₀) :=
              add_rpow_le_two_rpow (abs_nonneg _) (abs_nonneg _) hs₀.le
        _ ≤ (2 : ℝ) ^ s₀ * ((4 * C) ^ s₀ * (1 + |U n x| ^ q₀) +
              (4 * C) ^ s₀ * (1 + |U₀ x| ^ q₀)) := by
              gcongr
              · exact nemytskii_rpow_le_general hr hs₀ hrs hgrow x (U n x)
              · exact nemytskii_rpow_le_general hr hs₀ hrs hgrow x (U₀ x)
        _ = K₀ * (2 + |U n x| ^ q₀ + |U₀ x| ^ q₀) := by dsimp [K₀]; ring
        _ ≤ K₀ * (2 + (2 : ℝ) ^ q₀ * (|U₀ x| ^ q₀ + |U n x - U₀ x| ^ q₀) + |U₀ x| ^ q₀) := by
              gcongr
        _ ≤ B x + K₂ * |U n x - U₀ x| ^ q₀ := by
              have hK₀ : 0 ≤ K₀ := by positivity
              have h2q : 0 ≤ (2 : ℝ) ^ q₀ := by positivity
              have habs_norm : |U₀ x| ^ q₀ = ‖U₀ x‖ ^ q₀ := by rw [Real.norm_eq_abs]
              dsimp only [B, K₁, K₂]
              rw [← habs_norm]
              nlinarith [mul_nonneg hK₀ (Real.rpow_nonneg (abs_nonneg (U₀ x)) q₀),
                mul_nonneg (mul_nonneg hK₀ h2q) (Real.rpow_nonneg (abs_nonneg (U₀ x)) q₀)]
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have hlim_sub : Tendsto (U ∘ ns) atTop (𝓝 U₀) := hlim.comp hns
    obtain ⟨ms, hms_mono, hae_conv⟩ :=
      (tendstoInMeasure_of_tendsto_Lp hlim_sub).exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    let V : ℕ → Lp ℝ (ENNReal.ofReal q₀) μ := U ∘ ns ∘ ms
    have hV_lim : Tendsto V atTop (𝓝 U₀) := hlim_sub.comp hms_mono.tendsto_atTop
    let A : ℕ → S → ℝ := fun k x ↦ |f x (V k x) - f x (U₀ x)| ^ s₀
    let W : ℕ → S → ℝ := fun k x ↦ min (A k x) (B x)
    let D : ℕ → S → ℝ := fun k x ↦ K₂ * |V k x - U₀ x| ^ q₀
    have hA_meas : ∀ k : ℕ, AEStronglyMeasurable (A k) μ := fun k ↦ by
      have hf1 := hf_cont.comp_aestronglyMeasurable
        (measurable_id.aestronglyMeasurable.prodMk (Lp.memLp (V k)).aestronglyMeasurable)
      have hf2 := hf_cont.comp_aestronglyMeasurable
        (measurable_id.aestronglyMeasurable.prodMk (Lp.memLp U₀).aestronglyMeasurable)
      exact (Real.continuous_rpow_const hs₀.le).comp_aestronglyMeasurable (hf1.sub hf2).norm
    have hA_int : ∀ k : ℕ, Integrable (A k) μ := fun k ↦ by
      have hm1 := memLp_nemytskii_of_memLp_general hf_cont hr hq₀ hs₀ hrs hgrow (Lp.memLp (V k))
      have hm2 := memLp_nemytskii_of_memLp_general hf_cont hr hq₀ hs₀ hrs hgrow (Lp.memLp U₀)
      have h := (hm1.sub hm2).integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs₀).ne'
        ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hs₀.le] at h
    have hW_int : ∀ k : ℕ, Integrable (W k) μ := fun k ↦
      hB_int.mono' ((hA_meas k).inf hB_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _)
          (hB_nonneg x))]
        exact min_le_right _ _)
    have hW_tendsto : Tendsto (fun k ↦ ∫ x, W k x ∂μ) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : S, (0 : ℝ) ∂μ from (integral_zero S ℝ).symm]
      refine tendsto_integral_of_dominated_convergence B
        (fun k ↦ (hW_int k).aestronglyMeasurable) hB_int
        (fun k ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _)
            (hB_nonneg x))]
          exact min_le_right _ _) ?_
      filter_upwards [hae_conv] with x hx
      have hfx : Continuous (f x) := hf_cont.comp (Continuous.prodMk_right x)
      have h1 : Tendsto (fun k ↦ |f x (V k x) - f x (U₀ x)|) atTop (𝓝 0) := by
        change Tendsto (fun k ↦ |f x (U (ns (ms k)) x) - f x (U₀ x)|) atTop (𝓝 0)
        simpa [sub_self] using (((hfx.tendsto (U₀ x)).comp hx).sub_const (f x (U₀ x))).abs
      have hA0 : Tendsto (fun k ↦ A k x) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hs₀.ne'] using
          ((Real.continuous_rpow_const hs₀.le).tendsto 0).comp h1
      simpa [W, min_eq_left (hB_nonneg x)] using hA0.min (tendsto_const_nhds (x := B x))
    have hD_int : ∀ k : ℕ, Integrable (D k) μ := fun k ↦ by
      have h := ((Lp.memLp (V k)).sub (Lp.memLp U₀)).integrable_norm_rpow
        (ENNReal.ofReal_pos.mpr hq₀).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hq₀.le] at h; exact h.const_mul K₂
    have hD_tendsto : Tendsto (fun k ↦ ∫ x, D k x ∂μ) atTop (𝓝 0) := by
      have hnorm_lim : Tendsto (fun k ↦ ‖V k - U₀‖ ^ q₀) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.zero_rpow hq₀.ne'] using
          ((Real.continuous_rpow_const hq₀.le).tendsto 0).comp
            (tendsto_iff_norm_sub_tendsto_zero.mp hV_lim)
      have heq_D : ∀ k : ℕ, ∫ x, D k x ∂μ = K₂ * ‖V k - U₀‖ ^ q₀ := fun k ↦ by
        dsimp only [D]; rw [integral_const_mul]; congr 1
        have hae_sub : (fun x ↦ |V k x - U₀ x| ^ q₀) =ᵐ[μ] fun x ↦ |(V k - U₀) x| ^ q₀ := by
          filter_upwards [Lp.coeFn_sub (V k) U₀] with x hx
          simp only [Pi.sub_apply] at hx; rw [hx]
        rw [integral_congr_ae hae_sub,
          integral_abs_rpow_eq_toReal_eLpNorm_rpow hq₀ (Lp.memLp (V k - U₀)), ← Lp.norm_def]
      simp_rw [heq_D]; simpa using hnorm_lim.const_mul K₂
    refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun k ↦ ?_) (by simpa using hW_tendsto.add hD_tendsto)
    calc ∫ x, A k x ∂μ
        ≤ ∫ x, (W k x + D k x) ∂μ := by
          refine integral_mono (hA_int k) ((hW_int k).add (hD_int k)) fun x ↦ ?_
          have hpb : A k x ≤ B x + D k x := hpt_bound (ns (ms k)) x
          have hDnn : 0 ≤ D k x := by dsimp only [D]; positivity
          rcases le_total (A k x) (B x) with hAB | hBA
          · simp only [W, min_eq_left hAB]; linarith
          · simp only [W, min_eq_right hBA]; exact hpb
      _ = ∫ x, W k x ∂μ + ∫ x, D k x ∂μ := integral_add (hW_int k) (hD_int k)
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have hz : ∀ n : ℕ, ∫ x, |f x (U n x) - f x (U₀ x)| ^ s₀ ∂μ = 0 := fun _ ↦
      integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ IsEmpty.elim ‹IsEmpty S› x)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hz n).symm)

/-- Convergence of the $L^{s_0}$ seminorm of $x \mapsto f(x, U_n(x)) - f(x, U_0(x))$ when
$U_n \to U_0$ in $L^{q_0}$ and $r s_0 \le q_0$. -/
theorem tendsto_eLpNorm_nemytskii_sub_general {f : S → ℝ → ℝ} {r C q₀ s₀ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q₀)]
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r) (hq₀ : 0 < q₀) (hs₀ : 0 < s₀)
    (hrs : r * s₀ ≤ q₀) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {U : ℕ → Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    {U₀ : Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    (hlim : Tendsto U atTop (𝓝 U₀)) :
    Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ f x (U n x) - f x (U₀ x))
        (ENNReal.ofReal s₀) (TauCeti.riemannianVolume I S)).toReal)
      atTop (𝓝 0) := by
  let μ := TauCeti.riemannianVolume I S
  have hint_lim := tendsto_nemytskii_Lp_general_of_tendsto_Lp hf_cont hr hq₀ hs₀ hrs hgrow hlim
  have heq : ∀ n : ℕ,
      (eLpNorm (fun x ↦ f x (U n x) - f x (U₀ x)) (ENNReal.ofReal s₀) μ).toReal =
        (∫ x, |f x (U n x) - f x (U₀ x)| ^ s₀ ∂μ) ^ (1 / s₀) := fun n ↦ by
    have hm := (memLp_nemytskii_of_memLp_general hf_cont hr hq₀ hs₀ hrs hgrow (Lp.memLp (U n))).sub
      (memLp_nemytskii_of_memLp_general hf_cont hr hq₀ hs₀ hrs hgrow (Lp.memLp U₀))
    have hpow := integral_abs_rpow_eq_toReal_eLpNorm_rpow hs₀ hm
    change (∫ x, |f x (U n x) - f x (U₀ x)| ^ s₀ ∂μ) =
      (eLpNorm (fun x ↦ f x (U n x) - f x (U₀ x)) (ENNReal.ofReal s₀) μ).toReal ^ s₀ at hpow
    rw [hpow, ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hs₀.ne', Real.rpow_one]
  change Tendsto
    (fun n ↦ (eLpNorm (fun x ↦ f x (U n x) - f x (U₀ x)) (ENNReal.ofReal s₀) μ).toReal)
    atTop (𝓝 0)
  simp_rw [heq]
  have h1div_pos : 0 < 1 / s₀ := one_div_pos.mpr hs₀
  have hrpow := ((Real.continuous_rpow_const h1div_pos.le).tendsto 0).comp hint_lim
  rw [Function.comp_def, Real.zero_rpow h1div_pos.ne'] at hrpow
  exact hrpow

private lemma conj_exp_mul_le {r q₀ : ℝ} (hq₀ : 1 < q₀) (hrq : r ≤ q₀ - 1) :
    r * (q₀ / (q₀ - 1)) ≤ q₀ := by
  have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
  calc r * (q₀ / (q₀ - 1)) ≤ (q₀ - 1) * (q₀ / (q₀ - 1)) :=
        mul_le_mul_of_nonneg_right hrq (div_nonneg (zero_lt_one.trans hq₀).le hq₀_sub.le)
    _ = q₀ := mul_div_cancel₀ q₀ hq₀_sub.ne'

private theorem memLp_nemytskii_of_memLp {f : S → ℝ → ℝ} {r C q₀ : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r) (hq₀ : 1 < q₀)
    (hrq : r ≤ q₀ - 1) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {U : S → ℝ} (hU : MemLp U (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)) :
    MemLp (fun x ↦ f x (U x)) (ENNReal.ofReal (q₀ / (q₀ - 1)))
      (TauCeti.riemannianVolume I S) :=
  memLp_nemytskii_of_memLp_general hf_cont hr (zero_lt_one.trans hq₀)
    (div_pos (zero_lt_one.trans hq₀) (sub_pos.mpr hq₀)) (conj_exp_mul_le hq₀ hrq) hgrow hU

/-- Continuity of the Nemytskii operator from $L^{q_0}(\mathcal{S})$ into
$L^{q_0 / (q_0 - 1)}(\mathcal{S})$ for $q_0 > 1$ with $0 \le r \le q_0 - 1$. -/
theorem tendsto_nemytskii_Lp_of_tendsto_Lp {f : S → ℝ → ℝ} {r C q₀ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q₀)]
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r) (hq₀ : 1 < q₀)
    (hrq : r ≤ q₀ - 1) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {U : ℕ → Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    {U₀ : Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    (hlim : Tendsto U atTop (𝓝 U₀)) :
    Tendsto
      (fun n ↦ ∫ x, |f x (U n x) - f x (U₀ x)| ^ (q₀ / (q₀ - 1))
        ∂(TauCeti.riemannianVolume I S))
      atTop (𝓝 0) :=
  tendsto_nemytskii_Lp_general_of_tendsto_Lp hf_cont hr (zero_lt_one.trans hq₀)
    (div_pos (zero_lt_one.trans hq₀) (sub_pos.mpr hq₀)) (conj_exp_mul_le hq₀ hrq) hgrow hlim

private theorem tendsto_eLpNorm_nemytskii_sub {f : S → ℝ → ℝ} {r C q₀ : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q₀)]
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r) (hq₀ : 1 < q₀)
    (hrq : r ≤ q₀ - 1) (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r))
    {U : ℕ → Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    {U₀ : Lp ℝ (ENNReal.ofReal q₀) (TauCeti.riemannianVolume I S)}
    (hlim : Tendsto U atTop (𝓝 U₀)) :
    Tendsto
      (fun n ↦ (eLpNorm (fun x ↦ f x (U n x) - f x (U₀ x))
        (ENNReal.ofReal (q₀ / (q₀ - 1))) (TauCeti.riemannianVolume I S)).toReal)
      atTop (𝓝 0) :=
  tendsto_eLpNorm_nemytskii_sub_general hf_cont hr (zero_lt_one.trans hq₀)
    (div_pos (zero_lt_one.trans hq₀) (sub_pos.mpr hq₀)) (conj_exp_mul_le hq₀ hrq) hgrow hlim

/-- Integrability of $x \mapsto f(x, u(x)) v(x)$ for $u, v \in \mathscr{E}$ under polynomial
growth of $f$. -/
theorem integrable_nemytskii_mul (op : EllipticHeatKernelOperator I S) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u v : op.Energy) :
    Integrable (fun x ↦ f x (op.toL2 u x) * op.toL2 v x) (TauCeti.riemannianVolume I S) := by
  let q₀ := nemytskiiExp r
  have hq₀ : 1 < q₀ := nemytskiiExp_gt_one r
  have hrq : r ≤ q₀ - 1 := le_nemytskiiExp_sub_one r
  obtain ⟨hfact, hq, hq_top, hconj⟩ := exists_nemytskii_exp hr
  let uq := op.toLq (ENNReal.ofReal q₀) hq hq_top u
  let vq := op.toLq (ENNReal.ofReal q₀) hq hq_top v
  refine (abs_integral_mul_le_eLpNorm
    (memLp_nemytskii_of_memLp hf_cont hr hq₀ hrq hgrow (Lp.memLp uq)) (Lp.memLp vq)).1.congr ?_
  filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u,
    op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top v] with x hux hvx
  rw [hux, hvx]

/-- Continuous linear functional $v \mapsto \int_{\mathcal{S}} f(x, u(x)) v(x)\,\mathrm{d}x$ on
$\mathscr{E}$ representing the Fréchet derivative of $u \mapsto \int_{\mathcal{S}} F(x, u(x))$. -/
noncomputable def nemytskiiDerivCLM (op : EllipticHeatKernelOperator I S) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    op.Energy →L[ℝ] ℝ := by
  let μ := TauCeti.riemannianVolume I S
  let q₀ := nemytskiiExp r
  have hq₀ : 1 < q₀ := nemytskiiExp_gt_one r
  have hrq : r ≤ q₀ - 1 := le_nemytskiiExp_sub_one r
  obtain ⟨hfact, hq, hq_top, hconj⟩ := exists_nemytskii_exp hr
  let T := op.toLq (ENNReal.ofReal q₀) hq hq_top
  let uq := T u
  let q' := ENNReal.ofReal (q₀ / (q₀ - 1))
  have hfu : MemLp (fun x ↦ f x (uq x)) q' μ :=
    memLp_nemytskii_of_memLp hf_cont hr hq₀ hrq hgrow (Lp.memLp uq)
  let L : op.Energy →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∫ x, f x (op.toL2 u x) * op.toL2 v x ∂μ
      map_add' := fun v₁ v₂ ↦ by
        have hae : (fun x ↦ f x (op.toL2 u x) * op.toL2 (v₁ + v₂) x) =ᵐ[μ]
            fun x ↦ f x (op.toL2 u x) * op.toL2 v₁ x + f x (op.toL2 u x) * op.toL2 v₂ x := by
          filter_upwards [op.toL2.map_add v₁ v₂ ▸ Lp.coeFn_add (op.toL2 v₁) (op.toL2 v₂)]
            with x hx
          simp only [Pi.add_apply] at hx; rw [hx, mul_add]
        rw [integral_congr_ae hae, integral_add (integrable_nemytskii_mul op hf_cont hr hgrow u v₁)
          (integrable_nemytskii_mul op hf_cont hr hgrow u v₂)]
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, smul_eq_mul]
        have hae : (fun x ↦ f x (op.toL2 u x) * op.toL2 (c • v) x) =ᵐ[μ]
            fun x ↦ c * (f x (op.toL2 u x) * op.toL2 v x) := by
          filter_upwards [op.toL2.map_smul c v ▸ Lp.coeFn_smul c (op.toL2 v)] with x hx
          simp only [Pi.smul_apply, smul_eq_mul] at hx; rw [hx]; ring
        rw [integral_congr_ae hae, integral_const_mul] }
  exact L.mkContinuous ((eLpNorm (fun x ↦ f x (uq x)) q' μ).toReal * ‖T‖) fun v ↦ by
    rw [Real.norm_eq_abs]
    have hae : (fun x ↦ f x (uq x) * (T v) x) =ᵐ[μ]
        fun x ↦ f x (op.toL2 u x) * op.toL2 v x := by
      filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u,
        op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top v] with x hux hvx
      rw [hux, hvx]
    have habs := (abs_integral_mul_le_eLpNorm hfu (Lp.memLp (T v))).2
    rw [← Lp.norm_def (T v), integral_congr_ae hae] at habs
    exact habs.trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (T.le_opNorm v) ENNReal.toReal_nonneg)

/-- Evaluation formula for `nemytskiiDerivCLM`. -/
@[simp, grind =] theorem nemytskiiDerivCLM_apply (op : EllipticHeatKernelOperator I S)
    {f : S → ℝ → ℝ} {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u v : op.Energy) :
    nemytskiiDerivCLM op hf_cont hr hgrow u v =
      ∫ x, f x (op.toL2 u x) * op.toL2 v x ∂(TauCeti.riemannianVolume I S) := by
  rfl

/-- Norm continuity of `u ↦ nemytskiiDerivCLM op hf_cont hr hgrow u` from $\mathscr{E}$ into
$\mathscr{E}'$. -/
theorem continuous_nemytskiiDerivCLM (op : EllipticHeatKernelOperator I S) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) :
    Continuous (nemytskiiDerivCLM op hf_cont hr hgrow) := by
  let μ := TauCeti.riemannianVolume I S
  let q₀ := nemytskiiExp r
  have hq₀ : 1 < q₀ := nemytskiiExp_gt_one r
  have hrq : r ≤ q₀ - 1 := le_nemytskiiExp_sub_one r
  obtain ⟨hfact, hq, hq_top, hconj⟩ := exists_nemytskii_exp hr
  let q' := ENNReal.ofReal (q₀ / (q₀ - 1))
  let T := op.toLq (ENNReal.ofReal q₀) hq hq_top
  let L := nemytskiiDerivCLM op hf_cont hr hgrow
  have hop_le : ∀ u₁ u₂ : op.Energy,
      ‖L u₁ - L u₂‖ ≤
        (eLpNorm (fun x ↦ f x ((T u₁) x) - f x ((T u₂) x)) q' μ).toReal * ‖T‖ :=
    fun u₁ u₂ ↦ opNorm_le_bound _ (by positivity) fun v ↦ by
      rw [sub_apply, Real.norm_eq_abs]
      rw [nemytskiiDerivCLM_apply, nemytskiiDerivCLM_apply,
        ← integral_sub (integrable_nemytskii_mul op hf_cont hr hgrow u₁ v)
          (integrable_nemytskii_mul op hf_cont hr hgrow u₂ v)]
      have hae : (fun x ↦ (f x ((T u₁) x) - f x ((T u₂) x)) * (T v) x) =ᵐ[μ]
          fun x ↦ f x (op.toL2 u₁ x) * op.toL2 v x - f x (op.toL2 u₂ x) * op.toL2 v x := by
        filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u₁,
          op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u₂,
          op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top v] with x hu1 hu2 hv
        rw [hu1, hu2, hv, sub_mul]
      have hdiff_lp : MemLp (fun x ↦ f x ((T u₁) x) - f x ((T u₂) x)) q' μ :=
        (memLp_nemytskii_of_memLp hf_cont hr hq₀ hrq hgrow (Lp.memLp (T u₁))).sub
          (memLp_nemytskii_of_memLp hf_cont hr hq₀ hrq hgrow (Lp.memLp (T u₂)))
      have habs := (abs_integral_mul_le_eLpNorm hdiff_lp (Lp.memLp (T v))).2
      rw [← Lp.norm_def (T v), integral_congr_ae hae] at habs
      exact habs.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (T.le_opNorm v) ENNReal.toReal_nonneg)
  refine SeqContinuous.continuous fun u u₀ hu ↦ ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT_lim : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) := (T.continuous.tendsto u₀).comp hu
  have heLp_lim := tendsto_eLpNorm_nemytskii_sub hf_cont hr hq₀ hrq hgrow hT_lim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hop_le (u n) u₀)
    (by simpa using heLp_lim.mul_const ‖T‖)

private theorem hasDerivAt_line_integral_primitiveF (op : EllipticHeatKernelOperator I S)
    {f : S → ℝ → ℝ} {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u v : op.Energy) (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, primitiveF f x (op.toL2 (u + t • v) x)
      ∂(TauCeti.riemannianVolume I S))
      (nemytskiiDerivCLM op hf_cont hr hgrow (u + s • v) v) s := by
  let μ := TauCeti.riemannianVolume I S
  by_cases hS : Nonempty S
  · obtain ⟨x₀⟩ := hS
    have hC : 0 ≤ C := nonneg_const_of_growth hgrow x₀
    let q₀ := nemytskiiExp r
    have hq₀ : 1 < q₀ := nemytskiiExp_gt_one r
    have hrq : r ≤ q₀ - 1 := le_nemytskiiExp_sub_one r
    obtain ⟨hfact, hq, hq_top, hconj⟩ := exists_nemytskii_exp hr
    have hq₀_sub : 0 < q₀ - 1 := sub_pos.mpr hq₀
    let q := ENNReal.ofReal q₀
    let q' := ENNReal.ofReal (q₀ / (q₀ - 1))
    let w := u + s • v
    let wq := op.toLq q hq hq_top w
    let vq := op.toLq q hq hq_top v
    have hae_line : ∀ h : ℝ, (fun x ↦ primitiveF f x (wq x + h * vq x)) =ᵐ[μ]
        fun x ↦ primitiveF f x (op.toL2 (u + (s + h) • v) x) := fun h ↦ by
      filter_upwards [op.toL2.map_add w (h • v) ▸ Lp.coeFn_add (op.toL2 w) (op.toL2 (h • v)),
        op.toL2.map_smul h v ▸ Lp.coeFn_smul h (op.toL2 v),
        op.toLq_ae_eq_toL2 q hq hq_top w, op.toLq_ae_eq_toL2 q hq hq_top v]
        with x hadd hsmul hw hv
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsmul
      have hu_eq : u + (s + h) • v = w + h • v := by simp [w, add_smul, add_assoc]
      rw [hu_eq, hadd, hsmul, hw, hv]
    have hderiv_eq : nemytskiiDerivCLM op hf_cont hr hgrow w v =
        ∫ x, f x (wq x) * vq x ∂μ := by
      rw [nemytskiiDerivCLM_apply]
      refine integral_congr_ae ?_
      filter_upwards [op.toLq_ae_eq_toL2 q hq hq_top w, op.toLq_ae_eq_toL2 q hq hq_top v]
        with x hw hv
      rw [hw, hv]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hslope_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0,
        h⁻¹ • ((∫ x, primitiveF f x (op.toL2 (u + (s + h) • v) x) ∂μ) -
          ∫ x, primitiveF f x (op.toL2 (u + s • v) x) ∂μ) =
        ∫ x, h⁻¹ * (primitiveF f x (wq x + h * vq x) - primitiveF f x (wq x)) ∂μ := by
      refine Eventually.of_forall fun h ↦ ?_
      have h0 : u + s • v = u + (s + 0) • v := by simp
      rw [h0, ← integral_congr_ae (hae_line h), ← integral_congr_ae (hae_line 0)]
      simp only [zero_mul, add_zero, smul_eq_mul]
      have hint1 := (integrable_primitiveF_comp op hf_cont hr hgrow (u + (s + h) • v)).congr
        (hae_line h).symm
      have hint0 := (integrable_primitiveF_comp op hf_cont hr hgrow (u + (s + 0) • v)).congr
        (by simpa only [zero_mul, add_zero] using (hae_line 0).symm)
      rw [← integral_sub hint1 hint0, ← integral_const_mul]
    rw [tendsto_congr' hslope_eq, hderiv_eq]
    let maj : S → ℝ := fun x ↦ 2 * C * (1 + (|wq x| + |vq x|) ^ (q₀ - 1)) * |vq x|
    have hmaj_int : Integrable maj μ := by
      have hsum_lp : MemLp (fun x ↦ |wq x| + |vq x|) q μ :=
        (Lp.memLp wq).norm.add (Lp.memLp vq).norm
      have hpow_lp : MemLp (fun x ↦ ‖|wq x| + |vq x|‖ ^ (q₀ - 1)) q' μ :=
        memLp_nemytskii_of_memLp (f := fun _ z ↦ |z| ^ (q₀ - 1)) (r := q₀ - 1) (C := 1)
          ((Real.continuous_rpow_const hq₀_sub.le).comp (continuous_abs.comp continuous_snd))
          hq₀_sub.le hq₀ le_rfl (fun _ z ↦ by
            rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _), one_mul]
            exact le_add_of_nonneg_left zero_le_one) hsum_lp
      have hpow_lp' : MemLp (fun x ↦ (|wq x| + |vq x|) ^ (q₀ - 1)) q' μ :=
        hpow_lp.ae_eq (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |wq x| + |vq x|)])
      have hleft_lp : MemLp (fun x ↦ 2 * C * (1 + (|wq x| + |vq x|) ^ (q₀ - 1))) q' μ :=
        ((memLp_const 1).add hpow_lp').const_mul (2 * C)
      exact (abs_integral_mul_le_eLpNorm hleft_lp (Lp.memLp vq).norm).1
    refine tendsto_integral_filter_of_dominated_convergence maj ?_ ?_ hmaj_int ?_
    · refine Eventually.of_forall fun h ↦ ?_
      have h1 := (continuous_uncurry_primitiveF hf_cont).comp_aestronglyMeasurable
        (measurable_id.aestronglyMeasurable.prodMk
          ((Lp.memLp wq).aestronglyMeasurable.add
            ((Lp.memLp vq).aestronglyMeasurable.const_mul h)))
      have h2 := (continuous_uncurry_primitiveF hf_cont).comp_aestronglyMeasurable
        (measurable_id.aestronglyMeasurable.prodMk (Lp.memLp wq).aestronglyMeasurable)
      exact (h1.sub h2).const_mul h⁻¹
    · have hnhds : Set.Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [hnhds, self_mem_nhdsWithin] with h hh1 hh_ne
      refine Eventually.of_forall fun x ↦ ?_
      have hfx : Continuous (f x) := hf_cont.comp (Continuous.prodMk_right x)
      have hunit : h⁻¹ * (primitiveF f x (wq x + h * vq x) - primitiveF f x (wq x)) =
          ∫ θ in (0 : ℝ)..1, f x (wq x + θ * (h * vq x)) * vq x := by
        have hderiv_θ : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun τ ↦ primitiveF f x (wq x + τ * (h * vq x)))
              (f x (wq x + θ * (h * vq x)) * (h * vq x)) θ :=
          fun θ _ ↦ hasDerivAt_primitiveF_affine x hfx (wq x) (h * vq x) θ
        have hint_θ : IntervalIntegrable (fun θ : ℝ ↦ f x (wq x + θ * (h * vq x)) * (h * vq x))
            volume 0 1 :=
          ((hfx.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
            continuous_const).intervalIntegrable 0 1
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_θ hint_θ
        simp only [one_mul, zero_mul, add_zero] at hftc
        rw [← hftc]
        have heq_int : (fun θ : ℝ ↦ f x (wq x + θ * (h * vq x)) * (h * vq x)) =
            fun θ ↦ h * (f x (wq x + θ * (h * vq x)) * vq x) := funext fun _ ↦ by ring
        rw [heq_int, intervalIntegral.integral_const_mul, inv_mul_cancel_left₀ hh_ne]
      rw [hunit]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := maj x) ?_).trans_eq
        (by norm_num)
      intro θ hθ
      have hθ01 : θ ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hθ
      have harg : |wq x + θ * (h * vq x)| ≤ |wq x| + |vq x| := by
        calc |wq x + θ * (h * vq x)|
            ≤ |wq x| + |θ * (h * vq x)| := abs_add_le _ _
          _ = |wq x| + θ * (|h| * |vq x|) := by rw [abs_mul, abs_mul, abs_of_pos hθ01.1]
          _ ≤ |wq x| + 1 * (1 * |vq x|) := by
                gcongr
                · exact hθ01.2
                · exact abs_le.mpr hh1
          _ = |wq x| + |vq x| := by ring
      have hf_le : |f x (wq x + θ * (h * vq x))| ≤
          2 * C * (1 + (|wq x| + |vq x|) ^ (q₀ - 1)) := by
        have hg := hgrow x (wq x + θ * (h * vq x))
        have hr_le := rpow_abs_le_one_add_rpow_abs hr hrq (wq x + θ * (h * vq x))
        have hmono := Real.rpow_le_rpow (abs_nonneg _) harg hq₀_sub.le
        nlinarith [Real.rpow_nonneg (by positivity : 0 ≤ |wq x| + |vq x|) (q₀ - 1)]
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hf_le (abs_nonneg _)
    · refine Eventually.of_forall fun x ↦ ?_
      have hfx : Continuous (f x) := hf_cont.comp (Continuous.prodMk_right x)
      have hd := hasDerivAt_primitiveF_affine x hfx (wq x) (vq x) 0
      rw [zero_mul, add_zero] at hd
      simpa [hasDerivAt_iff_tendsto_slope_zero] using hd
  · have : IsEmpty S := not_nonempty_iff.mp hS
    have hzero : (fun t : ℝ ↦ ∫ x, primitiveF f x (op.toL2 (u + t • v) x) ∂μ) = fun _ ↦ 0 :=
      funext fun _ ↦
        integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ IsEmpty.elim ‹IsEmpty S› x)
    have hd0 : nemytskiiDerivCLM op hf_cont hr hgrow (u + s • v) v = 0 := by
      rw [nemytskiiDerivCLM_apply]
      exact integral_eq_zero_of_ae (Eventually.of_forall fun x ↦ IsEmpty.elim ‹IsEmpty S› x)
    rw [hzero, hd0]
    exact hasDerivAt_const s 0

/-- Fréchet derivative of $u \mapsto \int_{\mathcal{S}} F(x, u(x))\,\mathrm{d}x$ on
$\mathscr{E}$. -/
theorem hasFDerivAt_integral_primitiveF (op : EllipticHeatKernelOperator I S) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    HasFDerivAt (fun w ↦ ∫ x, primitiveF f x (op.toL2 w x) ∂(TauCeti.riemannianVolume I S))
      (nemytskiiDerivCLM op hf_cont hr hgrow u) u := by
  let Ψ : op.Energy → ℝ := fun w ↦
    ∫ x, primitiveF f x (op.toL2 w x) ∂(TauCeti.riemannianVolume I S)
  let L := nemytskiiDerivCLM op hf_cont hr hgrow
  have hL_cont : Continuous L := continuous_nemytskiiDerivCLM op hf_cont hr hgrow
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hL_cont.continuousAt (x := u)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : op.Energy) hδ_pos] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hftc : Ψ (u + v) - Ψ u - L u v =
      ∫ s in (0 : ℝ)..1, (L (u + s • v) - L u) v := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Ψ (u + t • v) - t * L u v) ((L (u + s • v) - L u) v) s :=
      fun s _ ↦ (hasDerivAt_line_integral_primitiveF op hf_cont hr hgrow u v s).sub
        (by simpa using (hasDerivAt_id s).mul_const (L u v))
    have hin : Continuous fun s : ℝ ↦ u + s • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hint : IntervalIntegrable (fun s : ℝ ↦ (L (u + s • v) - L u) v) volume 0 1 :=
      (((hL_cont.comp hin).sub continuous_const).clm_apply continuous_const).intervalIntegrable 0 1
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero] at h
    linarith
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖v‖) ?_).trans_eq
    (by norm_num)
  intro s hs
  have hs01 : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa [Set.uIoc_of_le zero_le_one] using hs
  have hdist : dist (u + s • v) u < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs01.1.le]
    calc s * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hs01.2 (norm_nonneg v)
      _ = ‖v‖ := one_mul _
      _ < δ := hv
  have hop : ‖L (u + s • v) - L u‖ < ε := by simpa [dist_eq_norm] using hδ hdist
  exact ((L (u + s • v) - L u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hop.le (norm_nonneg v))

/-- $C^1$ regularity of $u \mapsto \int_{\mathcal{S}} F(x, u(x))\,\mathrm{d}x$ on $\mathscr{E}$. -/
theorem contDiff_integral_primitiveF (op : EllipticHeatKernelOperator I S) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) :
    ContDiff ℝ 1 (fun w ↦ ∫ x, primitiveF f x (op.toL2 w x) ∂(TauCeti.riemannianVolume I S)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_integral_primitiveF op hf_cont hr hgrow u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (fun w ↦ ∫ x, primitiveF f x (op.toL2 w x) ∂(TauCeti.riemannianVolume I S)) =
      nemytskiiDerivCLM op hf_cont hr hgrow from
    funext fun u ↦ (hasFDerivAt_integral_primitiveF op hf_cont hr hgrow u).fderiv]
  exact continuous_nemytskiiDerivCLM op hf_cont hr hgrow

/-- Vanishing of the Nemytskii difference pairing
$\int_{\mathcal{S}} (f(x, u_n(x)) - f(x, u_0(x)))(u_n(x) - u_0(x))\,\mathrm{d}x \to 0$ along any
weakly convergent sequence $u_n \rightharpoonup u_0$ in $\mathscr{E}$. -/
theorem tendsto_nemytskii_pairing_sub_of_weak_tendsto (op : EllipticHeatKernelOperator I S)
    {f : S → ℝ → ℝ} {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) {u : ℕ → op.Energy} {u₀ : op.Energy}
    (hweak : ∀ w : op.Energy, Tendsto (fun n ↦ ⟪w, u n⟫_ℝ) atTop (𝓝 ⟪w, u₀⟫_ℝ)) :
    Tendsto (fun n ↦ ∫ x, (f x (op.toL2 (u n) x) - f x (op.toL2 u₀ x)) * op.toL2 (u n - u₀) x
        ∂(TauCeti.riemannianVolume I S)) atTop (𝓝 0) := by
  let q₀ := nemytskiiExp r
  have hq₀ : 1 < q₀ := nemytskiiExp_gt_one r
  have hrq : r ≤ q₀ - 1 := le_nemytskiiExp_sub_one r
  obtain ⟨hfact, hq, hq_top, hconj⟩ := exists_nemytskii_exp hr
  let T := op.toLq (ENNReal.ofReal q₀) hq hq_top
  have hT_lim : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) :=
    op.tendsto_toLq_of_weak_tendsto (ENNReal.ofReal q₀) hq hq_top hweak
  have heLp_lim := tendsto_eLpNorm_nemytskii_sub hf_cont hr hq₀ hrq hgrow hT_lim
  have hnorm_sub : Tendsto (fun n ↦ ‖T (u n - u₀)‖) atTop (𝓝 0) := by
    simp_rw [map_sub]; exact tendsto_iff_norm_sub_tendsto_zero.mp hT_lim
  have hprod_lim : Tendsto (fun n ↦ (eLpNorm (fun x ↦ f x ((T (u n)) x) - f x ((T u₀) x))
      (ENNReal.ofReal (q₀ / (q₀ - 1))) (TauCeti.riemannianVolume I S)).toReal * ‖T (u n - u₀)‖)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = 0 * 0 from (zero_mul 0).symm]; exact heLp_lim.mul hnorm_sub
  refine squeeze_zero_norm (fun n ↦ ?_) hprod_lim
  rw [Real.norm_eq_abs]
  have hae : (fun x ↦ (f x ((T (u n)) x) - f x ((T u₀) x)) * (T (u n - u₀)) x)
      =ᵐ[TauCeti.riemannianVolume I S]
      fun x ↦ (f x (op.toL2 (u n) x) - f x (op.toL2 u₀ x)) * op.toL2 (u n - u₀) x := by
    filter_upwards [op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top (u n),
      op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top u₀,
      op.toLq_ae_eq_toL2 (ENNReal.ofReal q₀) hq hq_top (u n - u₀)] with x hun hu0 hsub
    rw [hun, hu0, hsub]
  rw [← integral_congr_ae hae]
  have hdiff_lp : MemLp (fun x ↦ f x ((T (u n)) x) - f x ((T u₀) x))
      (ENNReal.ofReal (q₀ / (q₀ - 1))) (TauCeti.riemannianVolume I S) :=
    (memLp_nemytskii_of_memLp hf_cont hr hq₀ hrq hgrow (Lp.memLp (T (u n)))).sub
      (memLp_nemytskii_of_memLp hf_cont hr hq₀ hrq hgrow (Lp.memLp (T u₀)))
  have habs := (abs_integral_mul_le_eLpNorm hdiff_lp (Lp.memLp (T (u n - u₀)))).2
  rwa [← Lp.norm_def (T (u n - u₀))] at habs

/-- If $z \mapsto f(x, z)$ is odd for every $x \in \mathcal{S}$, then $F(x, z)$ is even in $z$. -/
theorem primitiveF_neg_of_odd {S : Type*} {f : S → ℝ → ℝ}
    (hodd : ∀ (x : S) (z : ℝ), f x (-z) = -f x z) (x : S) (z : ℝ) :
    primitiveF f x (-z) = primitiveF f x z := by
  rw [primitiveF_def, primitiveF_def]
  have h1 : ∫ r in (0 : ℝ)..z, f x (-r) = ∫ r in (-z)..0, f x r := by simp
  rw [intervalIntegral.integral_symm 0 (-z),
    show (fun r ↦ f x (-r)) = fun r ↦ -f x r from funext (hodd x),
    intervalIntegral.integral_neg] at h1; linarith

end NemytskiiRegularity

/-! ### 4. Full energy functional regularity, weak solutions, and symmetry -/

section EnergyRegularity

variable {ME : Type*} [NormedAddCommGroup ME] [NormedSpace ℝ ME] [FiniteDimensional ℝ ME]
  {MH : Type*} [TopologicalSpace MH] {I : ModelWithCorners ℝ ME MH}
  {S : Type*} [MetricSpace S] [CompactSpace S]
  [ChartedSpace MH S] [IsManifold I 1 S] [MeasurableSpace S] [BorelSpace S]
  [RiemannianBundle (fun x : S ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle ME (fun x : S ↦ TangentSpace I x)]

/-- Continuous linear functional representing the Fréchet derivative $\Phi'(u) \in \mathscr{E}'$
of the energy functional $\Phi$ at $u \in \mathscr{E}$. -/
noncomputable def energyDerivCLM (op : EllipticHeatKernelOperator I S) {a : S → ℝ} {p : ℝ≥0∞}
    (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ} {r C : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    op.Energy →L[ℝ] ℝ :=
  innerSL ℝ u + quadPotentialCLM op hp ha u - nemytskiiDerivCLM op hf_cont hr hgrow u

/-- Evaluation formula for `energyDerivCLM`. -/
@[simp, grind =] theorem energyDerivCLM_apply (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u v : op.Energy) :
    energyDerivCLM op hp ha hf_cont hr hgrow u v =
      ⟪u, v⟫_ℝ +
        ∫ x, (a x * op.toL2 u x * op.toL2 v x - f x (op.toL2 u x) * op.toL2 v x)
          ∂(TauCeti.riemannianVolume I S) := by
  simp only [energyDerivCLM, sub_apply, add_apply, innerSL_apply_apply, quadPotentialCLM_apply,
    quadPotential_def, nemytskiiDerivCLM_apply]
  rw [add_sub_assoc, ← integral_sub (integrable_quadPotential_of_memLp op hp ha u v)
    (integrable_nemytskii_mul op hf_cont hr hgrow u v)]

/-- Decomposition of `energyFunctional` into kinetic, quadratic potential, and primitive terms
when $a \in L^p(\mathcal{S})$ ($p > 1$) and $f$ has polynomial growth. -/
theorem energyFunctional_eq_add_quadPotential_sub (op : EllipticHeatKernelOperator I S)
    {a : S → ℝ} {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S))
    {f : S → ℝ → ℝ} {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    energyFunctional op a f u =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + (1 / 2 : ℝ) * quadPotential op a u u -
        ∫ x, primitiveF f x (op.toL2 u x) ∂(TauCeti.riemannianVolume I S) := by
  rw [energyFunctional_def, quadPotential_def]
  have heq : (fun x ↦ (1 / 2 : ℝ) * a x * (op.toL2 u x) ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * (a x * op.toL2 u x * op.toL2 u x) := funext fun _ ↦ by ring
  rw [integral_sub (heq ▸ (integrable_quadPotential_of_memLp op hp ha u u).const_mul (1 / 2 : ℝ))
    (integrable_primitiveF_comp op hf_cont hr hgrow u), heq, integral_const_mul]; ring

/-- Fréchet differentiability of the energy functional $\Phi$ on $\mathscr{E}$ with derivative
`energyDerivCLM`. -/
theorem hasFDerivAt_energyFunctional (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    HasFDerivAt (energyFunctional op a f) (energyDerivCLM op hp ha hf_cont hr hgrow u) u := by
  have hnorm_sq : HasFDerivAt (fun w : op.Energy ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ u) u := by
    have hinner : HasFDerivAt (fun w : op.Energy ↦ ⟪w, w⟫_ℝ) (innerSL ℝ u + innerSL ℝ u) u :=
      ((hasFDerivAt_id u).inner ℝ (hasFDerivAt_id u)).congr_fderiv
        (by ext v; simp [real_inner_comm])
    have hhalf := hinner.const_mul (1 / 2 : ℝ)
    rw [show (fun w : op.Energy ↦ (1 / 2 : ℝ) * ⟪w, w⟫_ℝ) =
      fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 from funext fun w ↦ by rw [real_inner_self_eq_norm_sq]] at hhalf
    exact hhalf.congr_fderiv (by ext v; simp only [smul_apply, add_apply, smul_eq_mul]; ring)
  have hcomb := (hnorm_sq.add (hasFDerivAt_half_quadPotential op hp ha u)).sub
    (hasFDerivAt_integral_primitiveF op hf_cont hr hgrow u)
  rwa [show energyFunctional op a f = fun w ↦
      ((1 / 2 : ℝ) * ‖w‖ ^ 2 + (1 / 2 : ℝ) * quadPotential op a w w) -
        ∫ x, primitiveF f x (op.toL2 w x) ∂(TauCeti.riemannianVolume I S) from
    funext fun w ↦ energyFunctional_eq_add_quadPotential_sub op hp ha hf_cont hr hgrow w]

/-- $C^1$ regularity of the energy functional $\Phi$ on $\mathscr{E}$ for $a \in L^p(\mathcal{S})$
($p > 1$) and continuous $f$ with polynomial growth. -/
theorem contDiff_energyFunctional (op : EllipticHeatKernelOperator I S) {a : S → ℝ} {p : ℝ≥0∞}
    (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ} {r C : ℝ}
    (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) :
    ContDiff ℝ 1 (energyFunctional op a f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun u ↦ (hasFDerivAt_energyFunctional op hp ha hf_cont hr hgrow u).differentiableAt, ?_⟩
  rw [show fderiv ℝ (energyFunctional op a f) = energyDerivCLM op hp ha hf_cont hr hgrow from
    funext fun u ↦ (hasFDerivAt_energyFunctional op hp ha hf_cont hr hgrow u).fderiv]
  exact ((innerSL ℝ).continuous.add (quadPotentialCLM op hp ha).continuous).sub
    (continuous_nemytskiiDerivCLM op hf_cont hr hgrow)

/-- Explicit integral formula for the Fréchet derivative $\Phi'(u)(v)$ of `energyFunctional`. -/
theorem fderiv_energyFunctional_apply (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u v : op.Energy) :
    fderiv ℝ (energyFunctional op a f) u v =
      ⟪u, v⟫_ℝ +
        ∫ x, (a x * op.toL2 u x * op.toL2 v x - f x (op.toL2 u x) * op.toL2 v x)
          ∂(TauCeti.riemannianVolume I S) := by
  rw [(hasFDerivAt_energyFunctional op hp ha hf_cont hr hgrow u).fderiv, energyDerivCLM_apply]

/-- Variational test-function characterization of weak solutions to $-H_c u + a u = f(\cdot, u)$:
$u \in \mathscr{E}$ is a critical point of $\Phi$ iff
$\langle u, v \rangle_{\mathscr{E}} + \int_{\mathcal{S}} (a u v - f(\cdot, u) v) = 0$ for every
$v \in \mathscr{E}$. -/
theorem isWeakSolution_iff_forall_eq_zero (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) (u : op.Energy) :
    IsWeakSolution op a f u ↔
      ∀ v : op.Energy,
        ⟪u, v⟫_ℝ + ∫ x, (a x * op.toL2 u x * op.toL2 v x - f x (op.toL2 u x) * op.toL2 v x)
            ∂(TauCeti.riemannianVolume I S) = 0 := by
  have hloc : ∀ x : S, LocallyIntegrable (f x) volume := fun x ↦
    (hf_cont.comp (Continuous.prodMk_right x)).locallyIntegrable
  have hint : ∀ v : op.Energy,
      Integrable (fun x ↦ (1 / 2 : ℝ) * a x * (op.toL2 v x) ^ 2)
        (TauCeti.riemannianVolume I S) ∧
      Integrable (fun x ↦ primitiveF f x (op.toL2 v x)) (TauCeti.riemannianVolume I S) :=
    fun v ↦ ⟨((integrable_quadPotential_of_memLp op hp ha v v).const_mul (1 / 2 : ℝ)).congr
      (Eventually.of_forall fun _ ↦ by ring), integrable_primitiveF_comp op hf_cont hr hgrow v⟩
  have hderiv := hasFDerivAt_energyFunctional op hp ha hf_cont hr hgrow u
  rw [isWeakSolution_iff]
  refine ⟨fun ⟨_, _, h0⟩ v ↦ ?_, fun h ↦ ⟨hloc, hint, ?_⟩⟩
  · have hclm := ContinuousLinearMap.ext_iff.mp (hderiv.unique h0) v
    rwa [energyDerivCLM_apply, zero_apply] at hclm
  · have heq : energyDerivCLM op hp ha hf_cont hr hgrow u = 0 :=
      ContinuousLinearMap.ext fun v ↦ by rw [energyDerivCLM_apply, zero_apply]; exact h v
    exact heq ▸ hderiv

/-- Every critical point $u \in \mathscr{E}$ satisfying `fderiv ℝ (energyFunctional op a f) u = 0`
under polynomial growth of $f$ is a weak solution. -/
theorem isWeakSolution_of_fderiv_eq_zero (op : EllipticHeatKernelOperator I S) {a : S → ℝ}
    {p : ℝ≥0∞} (hp : 1 < p) (ha : MemLp a p (TauCeti.riemannianVolume I S)) {f : S → ℝ → ℝ}
    {r C : ℝ} (hf_cont : Continuous (Function.uncurry f)) (hr : 0 ≤ r)
    (hgrow : ∀ (x : S) (z : ℝ), |f x z| ≤ C * (1 + |z| ^ r)) {u : op.Energy}
    (hfderiv : fderiv ℝ (energyFunctional op a f) u = 0) :
    IsWeakSolution op a f u :=
  (isWeakSolution_iff_forall_eq_zero op hp ha hf_cont hr hgrow u).mpr fun v ↦ by
    rw [← fderiv_energyFunctional_apply op hp ha hf_cont hr hgrow u v, hfderiv, zero_apply]

/-- If $z \mapsto f(x, z)$ is odd for every $x \in \mathcal{S}$, then $\Phi$ is even on
$\mathscr{E}$. -/
theorem energyFunctional_neg_of_odd (op : EllipticHeatKernelOperator I S) (a : S → ℝ)
    {f : S → ℝ → ℝ} (hodd : ∀ (x : S) (z : ℝ), f x (-z) = -f x z) (u : op.Energy) :
    energyFunctional op a f (-u) = energyFunctional op a f u := by
  rw [energyFunctional_def, energyFunctional_def, norm_neg]
  refine congr_arg _ (integral_congr_ae ?_)
  filter_upwards [op.toL2.map_neg u ▸ Lp.coeFn_neg (op.toL2 u)] with x hx
  simp only [Pi.neg_apply] at hx
  rw [hx, neg_sq, primitiveF_neg_of_odd hodd x (op.toL2 u x)]

end EnergyRegularity

end Papers.arxiv_2202_09628
