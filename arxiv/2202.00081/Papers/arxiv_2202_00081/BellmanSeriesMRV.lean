module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v1),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.BellmanMatrixSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.BorelCantelli
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Multivariate Regular Variation of Discounted Bellman Return Series

Repaired multivariate regular variation transfer theorem, radial tail asymptotic, and
multivariate regular variation of the infinite discounted Bellman return series in Section 3.3
of Julian Gerstenberg, Ralph Neininger, and Denis Spiegel (2022), *On solutions of the
distributional Bellman equation* (`arXiv:2202.00081v1`). All results in this module are proved in
Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2202.00081».tendsto_bellmanSeries_div_of_continuity`: repaired multivariate
  regular variation transfer theorem for continuity sets of the return limit measure
  $\mu_{\mathbf{G}}$ bounded away from the origin.
- `Papers.«arxiv-2202.00081».tendsto_norm_bellmanSeries_div`: radial tail asymptotic comparing
  $\|\mathbf{G}\|$ to $\|\mathbf{R}^{(0)}\|$.
- `Papers.«arxiv-2202.00081».exists_spectralMeasure_bellmanSeries`: explicit spectral probability
  measure $P_{\Theta, \mathbf{G}}$, series identity for $\mu_{\mathbf{G}}$, and null-set
  characterization on measurable sets bounded away from the origin.
- `Papers.«arxiv-2202.00081».isMultivariateRegularlyVarying_bellmanSeries`: multivariate regular
  variation of the infinite discounted Bellman return series `bellmanSeries γ RJ` with index
  $\alpha > 0$.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (Section 3.3, `\label{thm:regulary_varying_tails_multivariate_general}`,
  `\label{eq:formula}`, `\label{eq:asymptotic}`, `arXiv:2202.00081v1`).

## Formalization notes

- In Section 3.3 of `arXiv:2202.00081v1`, the multivariate tail transfer theorem states the series
  limit formula for every $\mu_{\mathbf{R}}$-continuity set $C$ bounded away from the origin. When
  the transition matrices $\mathbf{J}^{(s)}$ are singular, the preimage of $\partial C$ under
  $\prod_{s=0}^{t-1} \mathbf{J}^{(s)}$ can carry positive $\mu_{\mathbf{R}}$-measure even when
  $\mu_{\mathbf{R}}(\partial C) = 0$. `tendsto_bellmanSeries_div_of_continuity` states the
  repaired theorem requiring $C$ to be a continuity set of the return limit measure
  $\mu_{\mathbf{G}}$.
-/

@[expose] public section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2202_00081

/-! ### Multivariate Regular Variation of Discounted Bellman Return Series -/

section BellmanSeries

private lemma tendsto_finset_sum_nhds {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Repaired multivariate regular variation transfer theorem for discounted affine Bellman series:
if $(\mathbf{R}^{(t)}, \mathbf{J}^{(t)})$ are i.i.d. with $\mathbf{R}^{(0)}$ multivariate regularly
varying of index $\alpha > 0$ and spectral measure $P_\Theta$, and $C \subset \mathbb{R}^d$ is a
measurable set bounded away from the origin that is a continuity set of the return limit measure
$\mu_{\mathbf{G}}$ (i.e.,
$E[\mu_{\mathbf{R}}((\prod_{s=0}^{t-1} \mathbf{J}^{(s)})^{-1}(\partial C))] = 0$ for every $t$),
then
$P\{x^{-1} \mathbf{G} \in C\} / P\{\|\mathbf{R}^{(0)}\| > x\} \to \sum_{t=0}^\infty
E[\mu_{\mathbf{R}}\{v \mid (\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) v \in C\}]$ as $x \to +\infty$. -/
theorem tendsto_bellmanSeries_div_of_continuity
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hMRV : IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P) /
          P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ)))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hC_meas : MeasurableSet C)
    (hC_bdd : ∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖)
    (hC_cont : ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
        frontier C}).toReal ∂P) = 0) :
    Tendsto (fun x ↦ P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} /
        P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖})
      atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ C} ∂P)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ_R := mrvLimitMeasure α P_Θ
  let A_t : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun t ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t
  let L_val : Set E → ℝ := fun B ↦ ∑' t : ℕ, ∫ ω, μ_R.real {x |
    WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P
  rcases Set.eq_empty_or_nonempty C with rfl | hC_ne
  · simp only [Set.mem_empty_iff_false, Set.ofPred_false, measureReal_empty, zero_div,
      integral_zero, tsum_zero, tendsto_const_nhds]
  obtain ⟨r, hr_pos, hr_le⟩ := hC_bdd
  obtain ⟨δ, hδ_bnds, hCp_meas, hCp_bdd, hCm_meas, hCm_sub, hCp_fr, hCm_fr, hL_plus, hL_minus⟩ :=
    exists_good_thickening_seq hγ0 hγ1 hIdent hMRV.α_pos P_Θ hC_ne hr_pos hr_le hC_cont
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  have h_sum_C : Summable (fun t : ℕ ↦ ∫ ω, μ_R.real {x |
      WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C} ∂P) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
      (fun t ↦ (tendsto_bellmanTerm_div hγ0 hIndep hIdent hMRV hSpec t hC_meas hr_pos hr_le
        (hC_cont t)).2.2 |> fun h ↦ ?_)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg hγ0.le _)
        (Real.rpow_lt_one hγ0.le hγ1 hMRV.α_pos)).mul_left ((2 * Real.sqrt d / r) ^ α))
    calc ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C} ∂P
        ≤ ∫ _ : Ω, (2 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (integrable_const _) (Eventually.of_forall fun ω ↦ (h ω).2)
      _ = (2 * Real.sqrt d / r) ^ α * (γ ^ α) ^ t := by simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀_plus⟩ := Metric.tendsto_atTop.mp hL_plus (ε / 4) (by linarith)
  obtain ⟨N₁, hN₁_minus⟩ := Metric.tendsto_atTop.mp hL_minus (ε / 4) (by linarith)
  let n₀ : ℕ := max N₀ N₁
  have hplus_close : |L_val (Metric.thickening (δ n₀) C) - L_val C| < ε / 4 := by
    have h := hN₀_plus n₀ (le_max_left _ _)
    rw [Real.dist_eq] at h
    exact h
  have hminus_close : |L_val (Metric.thickening (δ n₀) Cᶜ)ᶜ - L_val C| < ε / 4 := by
    have h := hN₁_minus n₀ (le_max_right _ _)
    rw [Real.dist_eq] at h
    exact h
  let δ₀ : ℝ := δ n₀
  have hδ₀_pos : 0 < δ₀ := (hδ_bnds n₀).1
  have hδ₀_lt : δ₀ < r / 2 := (hδ_bnds n₀).2
  let C_plus : Set E := Metric.thickening δ₀ C
  let C_minus : Set E := (Metric.thickening δ₀ Cᶜ)ᶜ
  have h_sum_Cp : Summable (fun t : ℕ ↦ ∫ ω, μ_R.real {x |
      WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_plus} ∂P) := by
    refine Summable.of_nonneg_of_le (fun t ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
      (fun t ↦ ?_) ((summable_geometric_of_lt_one (Real.rpow_nonneg hγ0.le _)
        (Real.rpow_lt_one hγ0.le hγ1 hMRV.α_pos)).mul_left ((2 * Real.sqrt d / (r / 2)) ^ α))
    have h2 := (tendsto_bellmanTerm_div hγ0 hIndep hIdent hMRV hSpec t (hCp_meas n₀)
      (half_pos hr_pos) (hCp_bdd n₀) (hCp_fr n₀ t)).2.2
    calc ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_plus} ∂P
        ≤ ∫ _ : Ω, (2 * Real.sqrt d / (r / 2)) ^ α * (γ ^ α) ^ t ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
            (integrable_const _) (Eventually.of_forall fun ω ↦ (h2 ω).2)
      _ = (2 * Real.sqrt d / (r / 2)) ^ α * (γ ^ α) ^ t := by simp
  have hsum_Cm : Summable (fun t : ℕ ↦ ∫ ω, μ_R.real {x |
      WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_minus} ∂P) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
      (fun t ↦ integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (tendsto_bellmanTerm_div hγ0 hIndep hIdent hMRV hSpec t hC_meas hr_pos hr_le
          (hC_cont t)).2.1
        (Eventually.of_forall fun ω ↦ by
          let c_t : ℝ := r / (2 * Real.sqrt d * γ ^ t)
          have hct_pos : 0 < c_t := by positivity
          exact measureReal_mono (fun _ hx ↦ hCm_sub n₀ hx)
            (lt_of_le_of_lt (measure_mono fun x hx ↦
              norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
                (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) hr_pos hr_le
                (subset_closure hx))
              (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos ▸
                ENNReal.ofReal_lt_top)).ne)) h_sum_C
  obtain ⟨M₁, hM₁_tail⟩ := eventually_atTop.mp
    (hsum_Cm.tendsto_sum_tsum_nat.eventually
      (Metric.ball_mem_nhds _ (by linarith : 0 < ε / 4)))
  obtain ⟨C_tail, hC_tail_pos, M₂, T_tail, hT_tail_pos, htail_le⟩ :=
    limsup_tail_bellmanSeries_le hγ0 hγ1 hIdent hMRV.α_pos hMRV.isRegularlyVarying_norm
      (half_pos hδ₀_pos)
  obtain ⟨M₃, hM₃⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hγ0.le _)
      (Real.rpow_lt_one hγ0.le hγ1 (half_pos hMRV.α_pos))).eventually
      (gt_mem_nhds (div_pos (by linarith : 0 < ε / 4) hC_tail_pos)))
  let M : ℕ := max (max M₁ M₂) (max M₃ 1)
  have hM_ge1 : 1 ≤ M := le_trans (le_max_right M₃ 1) (le_max_right _ _)
  have h_cp_tail : ∑ t ∈ Finset.range M,
      ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_plus} ∂P ≤ L_val C_plus :=
    h_sum_Cp.sum_le_tsum (Finset.range M) fun _ _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg
  have h_cm_tail : L_val C_minus - ∑ t ∈ Finset.range M,
      ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_minus} ∂P < ε / 4 := by
    have hball := hM₁_tail M (le_trans (le_max_left M₁ M₂) (le_max_left _ _))
    dsimp only [L_val]
    rw [Real.dist_eq, abs_sub_comm] at hball
    exact lt_of_le_of_lt (le_abs_self _) hball
  let η₁ : ℝ := min (r / 4) (δ₀ / 4) * (1 - γ) / Real.sqrt d
  have hη₁_pos : 0 < η₁ := by positivity
  have hη₁_r : Real.sqrt d * η₁ / (1 - γ) ≤ r / 4 := by
    calc Real.sqrt d * η₁ / (1 - γ) = min (r / 4) (δ₀ / 4) := by
          dsimp [η₁]; field_simp [hd_pos.ne', (sub_pos.mpr hγ1).ne']
      _ ≤ r / 4 := min_le_left _ _
  have hη₁_δ : Real.sqrt d * η₁ / (1 - γ) ≤ δ₀ / 4 := by
    calc Real.sqrt d * η₁ / (1 - γ) = min (r / 4) (δ₀ / 4) := by
          dsimp [η₁]; field_simp [hd_pos.ne', (sub_pos.mpr hγ1).ne']
      _ ≤ δ₀ / 4 := min_le_right _ _
  have hη₁_lt : Real.sqrt d * η₁ < r := by
    have : Real.sqrt d * η₁ = min (r / 4) (δ₀ / 4) * (1 - γ) := by
      dsimp [η₁]; field_simp [hd_pos.ne']
    nlinarith [min_le_left (r / 4) (δ₀ / 4)]
  let f : ℝ → ℝ := fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}
  have h_cp_lim : Tendsto (fun x ↦
      (∑ t ∈ Finset.range M, P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_plus}) /
        f x) atTop (𝓝 (∑ t ∈ Finset.range M,
      ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_plus} ∂P)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finset_sum_nhds _ fun t _ ↦ (tendsto_bellmanTerm_div hγ0 hIndep hIdent hMRV hSpec
      t (hCp_meas n₀) (half_pos hr_pos) (hCp_bdd n₀) (hCp_fr n₀ t)).1
  have h_cm_lim : Tendsto (fun x ↦
      (∑ t ∈ Finset.range M, P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus}) /
        f x) atTop (𝓝 (∑ t ∈ Finset.range M,
      ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ C_minus} ∂P)) := by
    simp_rw [Finset.sum_div]
    exact tendsto_finset_sum_nhds _ fun t _ ↦ (tendsto_bellmanTerm_div hγ0 hIndep hIdent hMRV hSpec
      t (hCm_meas n₀) hr_pos (fun z hz ↦ hr_le z (hCm_sub n₀ hz)) (hCm_fr n₀ t)).1
  let pairs : Finset (ℕ × ℕ) := (Finset.range M ×ˢ Finset.range M).filter (fun p ↦ p.1 ≠ p.2)
  have h_pairs_lim : Tendsto (fun x ↦
      (∑ p ∈ pairs, P.real {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
        η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) / f x) atTop (𝓝 0) := by
    simp_rw [Finset.sum_div]
    simpa using tendsto_finset_sum_nhds pairs fun p hp ↦
      tendsto_pair_big_jump_div hIndep hIdent hMRV.isRegularlyVarying_norm
        (Finset.mem_filter.mp hp).2 hη₁_pos
  obtain ⟨X₁, hX₁⟩ := Metric.tendsto_atTop.mp h_cp_lim (ε / 8) (by linarith)
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp h_cm_lim (ε / 8) (by linarith)
  obtain ⟨X₃, hX₃⟩ := Metric.tendsto_atTop.mp h_pairs_lim (ε / 8) (by linarith)
  obtain ⟨X₄, hX₄⟩ := eventually_atTop.mp hMRV.isRegularlyVarying_norm.eventually_pos
  let X : ℝ := max (max X₁ X₂) (max (max X₃ X₄) (max T_tail 1))
  refine ⟨X, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one
    ((le_max_right T_tail 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx)))
  have hfx_pos : 0 < f x := hX₄ x
    ((le_max_right X₃ X₄).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hx)))
  have hx_tail : T_tail ≤ x :=
    (le_max_left T_tail 1).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have h_tail_x : P.real {ω | (δ₀ / 2) * x <
      ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} / f x < ε / 4 := by
    have h1 := htail_le M (le_trans (le_max_right M₁ M₂) (le_max_left _ _)) x hx_tail
    have h2 := hM₃ M (le_trans (le_max_left M₃ 1) (le_max_right _ _))
    rw [lt_div_iff₀' hC_tail_pos] at h2
    exact lt_of_le_of_lt h1 h2
  have h_small_sum : ∀ (ω : Ω) (T : Finset ℕ),
      (∀ s ∈ T, ‖WithLp.toLp 2 (RJ s ω).1‖ ≤ η₁ * x) →
      ‖WithLp.toLp 2 (∑ s ∈ T, bellmanTerm γ RJ s ω)‖ ≤
        (Real.sqrt d * η₁ / (1 - γ)) * x := by
    intro ω T hT
    rw [WithLp.toLp_sum]
    calc ‖∑ s ∈ T, WithLp.toLp 2 (bellmanTerm γ RJ s ω)‖
        ≤ ∑ s ∈ T, ‖WithLp.toLp 2 (bellmanTerm γ RJ s ω)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ T, Real.sqrt d * η₁ * x * γ ^ s := Finset.sum_le_sum fun s hs ↦ by
          calc ‖WithLp.toLp 2 (bellmanTerm γ RJ s ω)‖
              ≤ Real.sqrt d * γ ^ s * ‖WithLp.toLp 2 (RJ s ω).1‖ :=
                norm_prod_bellmanMatrix_mulVec_le hγ0.le _ s _
            _ ≤ Real.sqrt d * γ ^ s * (η₁ * x) :=
                mul_le_mul_of_nonneg_left (hT s hs) (by positivity)
            _ = Real.sqrt d * η₁ * x * γ ^ s := by ring
      _ ≤ ∑' s : ℕ, (Real.sqrt d * η₁ * x) * γ ^ s :=
          Summable.sum_le_tsum T (fun _ _ ↦ by positivity)
            ((summable_geometric_of_lt_one hγ0.le hγ1).mul_left _)
      _ = (Real.sqrt d * η₁ / (1 - γ)) * x := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hγ0.le hγ1]; ring
  let J : Ω → Finset ℕ := fun ω ↦
    (Finset.range M).filter (fun t ↦ η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖)
  have h_upper_ae : ∀ᵐ ω ∂P,
      ω ∈ {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} →
      ω ∈ (⋃ t ∈ Finset.range M, {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_plus}) ∪
        ((⋃ p ∈ pairs, {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
          η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) ∪
        {ω | (δ₀ / 2) * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖}) := by
    filter_upwards [ae_summable_bellmanSeries hγ0 hγ1 hIdent hMRV.α_pos
      hMRV.isRegularlyVarying_norm] with ω hsum hωC
    by_cases htail : (δ₀ / 2) * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖
    · exact Or.inr (Or.inr htail)
    have htail_le' : ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖ ≤ (δ₀ / 2) * x :=
      not_lt.mp htail
    have hG_eq : WithLp.toLp 2 (bellmanSeries γ RJ ω) =
        WithLp.toLp 2 (∑ t ∈ Finset.range M, bellmanTerm γ RJ t ω) +
          WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω) := by
      rw [bellmanSeries_def, ← Summable.sum_add_tsum_nat_add M hsum, WithLp.toLp_add]
      simp_rw [Nat.add_comm _ M]; rfl
    rcases lt_or_ge 1 (J ω).card with hcard | hcard
    · obtain ⟨t₁, ht₁, t₂, ht₂, hne⟩ := Finset.one_lt_card.mp hcard
      rw [Finset.mem_filter] at ht₁ ht₂
      exact Or.inr (Or.inl (Set.mem_iUnion₂.mpr ⟨(t₁, t₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ht₁.1, ht₂.1⟩, hne⟩, ht₁.2, ht₂.2⟩))
    have hJ_ne : (J ω).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsmall := h_small_sum ω (Finset.range M) fun s hs ↦ by
        by_contra hlt
        have hs_mem : s ∈ J ω := Finset.mem_filter.mpr ⟨hs, not_le.mp hlt⟩
        rw [hempty] at hs_mem
        exact Finset.notMem_empty s hs_mem
      have hrG : r ≤ ‖x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω)‖ := hr_le _ hωC
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, hG_eq] at hrG
      have htri : x⁻¹ * ‖WithLp.toLp 2 (∑ t ∈ Finset.range M, bellmanTerm γ RJ t ω) +
          WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖ ≤
          x⁻¹ * ‖WithLp.toLp 2 (∑ t ∈ Finset.range M, bellmanTerm γ RJ t ω)‖ +
          x⁻¹ * ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (inv_nonneg.mpr hx0.le)
      have h1 : x⁻¹ * ‖WithLp.toLp 2 (∑ t ∈ Finset.range M, bellmanTerm γ RJ t ω)‖ ≤ r / 4 := by
        rw [inv_mul_le_iff₀ hx0, mul_comm]
        exact hsmall.trans (mul_le_mul_of_nonneg_right hη₁_r hx0.le)
      have h2 : x⁻¹ * ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖ ≤ δ₀ / 2 := by
        rw [inv_mul_le_iff₀ hx0, mul_comm]; exact htail_le'
      linarith
    have hcard1 : (J ω).card = 1 := le_antisymm hcard (Finset.one_le_card.mpr hJ_ne)
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hcard1
    have ht_mem : t ∈ Finset.range M :=
      (Finset.mem_filter.mp (ht_eq ▸ Finset.mem_singleton_self t)).1
    have h_erase_small : ∀ s ∈ (Finset.range M).erase t, ‖WithLp.toLp 2 (RJ s ω).1‖ ≤ η₁ * x := by
      intro s hs
      by_contra hlt
      have hsJ : s ∈ J ω := Finset.mem_filter.mpr ⟨Finset.erase_subset _ _ hs, not_le.mp hlt⟩
      rw [ht_eq, Finset.mem_singleton] at hsJ
      exact (Finset.ne_of_mem_erase hs) hsJ
    have h_sum_split : WithLp.toLp 2 (∑ s ∈ Finset.range M, bellmanTerm γ RJ s ω) =
        WithLp.toLp 2 (bellmanTerm γ RJ t ω) +
          WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω) := by
      rw [← Finset.add_sum_erase _ _ ht_mem, WithLp.toLp_add]
    have hdist : dist (x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω))
        (x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω)) < δ₀ := by
      rw [dist_eq_norm, hG_eq, h_sum_split, ← smul_sub]
      have hsub : WithLp.toLp 2 (bellmanTerm γ RJ t ω) -
          (WithLp.toLp 2 (bellmanTerm γ RJ t ω) +
            WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω) +
            WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)) =
          -(WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω) +
            WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)) := by abel
      rw [hsub, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, inv_mul_lt_iff₀ hx0]
      have h1 := (h_small_sum ω ((Finset.range M).erase t) h_erase_small).trans
        (mul_le_mul_of_nonneg_right hη₁_δ hx0.le)
      have hnorm_tri := norm_add_le
        (WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω))
        (WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω))
      linarith [mul_pos hδ₀_pos hx0]
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨t, ht_mem, Metric.mem_thickening_iff.mpr
      ⟨_, hωC, hdist⟩⟩)
  have h_upper_P : P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} / f x ≤
      (∑ t ∈ Finset.range M, P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_plus}) /
        f x +
      (∑ p ∈ pairs, P.real {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
        η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) / f x +
      P.real {ω | (δ₀ / 2) * x <
        ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} / f x := by
    have hpm : P {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} ≤
        (∑ t ∈ Finset.range M, P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_plus}) +
        (∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
          η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) +
        P {ω | (δ₀ / 2) * x < ‖WithLp.toLp 2 (∑' t : ℕ, bellmanTerm γ RJ (M + t) ω)‖} := by
      refine (measure_mono_ae h_upper_ae).trans ((measure_union_le _ _).trans ?_)
      rw [add_assoc]
      exact add_le_add (measure_biUnion_finset_le _ _)
        ((measure_union_le _ _).trans (add_le_add (measure_biUnion_finset_le _ _) le_rfl))
    have hsum1_ne : (∑ t ∈ Finset.range M,
        P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_plus}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
    have hsum2_ne : (∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
        η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
    have hreal_m := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hsum1_ne, hsum2_ne⟩, measure_ne_top P _⟩)
      hpm
    simp only [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hsum1_ne, hsum2_ne⟩)
      (measure_ne_top P _), ENNReal.toReal_add hsum1_ne hsum2_ne,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), ← measureReal_def] at hreal_m
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hreal_m hfx_pos.le
  let F_set : ℕ → Set Ω := fun t ↦
    {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus} \
      (⋃ s ∈ (Finset.range M).erase t, {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧
        η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖})
  have hF_disj : PairwiseDisjoint (Finset.range M) F_set := by
    intro t₁ ht₁ t₂ ht₂ hne
    simp only [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hbig : ∀ t, x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus →
        η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ := fun t ht ↦ by
      have hr1 : r ≤ ‖x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω)‖ := hr_le _ (hCm_sub n₀ ht)
      have hr2 := norm_prod_bellmanMatrix_mulVec_le hγ0.le (fun s ↦ (RJ s ω).2) t (RJ t ω).1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, le_inv_mul_iff₀ hx0] at hr1
      have hle_s : Real.sqrt d * γ ^ t * ‖WithLp.toLp 2 (RJ t ω).1‖ ≤
          Real.sqrt d * ‖WithLp.toLp 2 (RJ t ω).1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd_pos.le (pow_le_one₀ hγ0.le hγ1.le))
          (norm_nonneg _)
      change _ ≤ ‖WithLp.toLp 2 (bellmanTerm γ RJ t ω)‖ at hr1
      have hr1' : x * r ≤ Real.sqrt d * ‖WithLp.toLp 2 (RJ t ω).1‖ := hr1.trans (hr2.trans hle_s)
      have h_mul : Real.sqrt d * (η₁ * x) < x * r := by
        rw [show Real.sqrt d * (η₁ * x) = x * (Real.sqrt d * η₁) by ring]
        exact mul_lt_mul_of_pos_left hη₁_lt hx0
      exact lt_of_mul_lt_mul_left (h_mul.trans_le hr1') hd_pos.le
    exact h1.2 (Set.mem_iUnion₂.mpr
      ⟨t₂, Finset.mem_erase.mpr ⟨hne.symm, ht₂⟩, hbig t₁ h1.1, hbig t₂ h2.1⟩)
  have hF_meas : ∀ t ∈ Finset.range M, NullMeasurableSet (F_set t) P := by
    intro t _
    have hm1 : NullMeasurableSet {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus} P :=
      (AEMeasurable.nullMeasurableSet_preimage
        (((continuous_const_smul x⁻¹).measurable.comp
          ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable)).comp_aemeasurable
          (aemeasurable_bellmanTerm P γ (fun s ↦ (hIdent s).aemeasurable_fst) t))
        (hCm_meas n₀))
    have hcont : Continuous (fun p : (Fin d → ℝ) × (Fin d → Fin d) ↦ ‖WithLp.toLp 2 p.1‖) :=
      continuous_norm.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp continuous_fst)
    have hm2 : NullMeasurableSet (⋃ s ∈ (Finset.range M).erase t,
        {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧
          η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖}) P :=
      NullMeasurableSet.biUnion (Set.to_countable _) fun s _ ↦
        ((hcont.measurable.comp_aemeasurable
          (hIdent t).aemeasurable_fst).nullMeasurableSet_preimage measurableSet_Ioi).inter
          ((hcont.measurable.comp_aemeasurable
            (hIdent s).aemeasurable_fst).nullMeasurableSet_preimage measurableSet_Ioi)
    exact hm1.diff hm2
  have h_lower_ae : ∀ᵐ ω ∂P, ω ∈ (⋃ t ∈ Finset.range M, F_set t) →
      ω ∈ {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} ∪
        {ω | (δ₀ / 2) * x < ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖} := by
    filter_upwards [ae_summable_bellmanSeries hγ0 hγ1 hIdent hMRV.α_pos
      hMRV.isRegularlyVarying_norm] with ω hsum hU
    by_cases htl : (δ₀ / 2) * x < ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖
    · exact Or.inr htl
    refine Or.inl ?_
    obtain ⟨t, ht_mem, ht_term, ht_not⟩ := Set.mem_iUnion₂.mp hU
    have h1_big : η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ := by
      have hr1 : r ≤ ‖x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω)‖ := hr_le _ (hCm_sub n₀ ht_term)
      have hr2 := norm_prod_bellmanMatrix_mulVec_le hγ0.le (fun s ↦ (RJ s ω).2) t (RJ t ω).1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, le_inv_mul_iff₀ hx0] at hr1
      have hle_s : Real.sqrt d * γ ^ t * ‖WithLp.toLp 2 (RJ t ω).1‖ ≤
          Real.sqrt d * ‖WithLp.toLp 2 (RJ t ω).1‖ :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hd_pos.le (pow_le_one₀ hγ0.le hγ1.le))
          (norm_nonneg _)
      change _ ≤ ‖WithLp.toLp 2 (bellmanTerm γ RJ t ω)‖ at hr1
      have hr1' : x * r ≤ Real.sqrt d * ‖WithLp.toLp 2 (RJ t ω).1‖ := hr1.trans (hr2.trans hle_s)
      have h_mul : Real.sqrt d * (η₁ * x) < x * r := by
        rw [show Real.sqrt d * (η₁ * x) = x * (Real.sqrt d * η₁) by ring]
        exact mul_lt_mul_of_pos_left hη₁_lt hx0
      exact lt_of_mul_lt_mul_left (h_mul.trans_le hr1') hd_pos.le
    have h_erase_small : ∀ s ∈ (Finset.range M).erase t, ‖WithLp.toLp 2 (RJ s ω).1‖ ≤ η₁ * x :=
      fun s hs ↦ not_lt.mp fun hlt ↦ ht_not (Set.mem_iUnion₂.mpr ⟨s, hs, h1_big, hlt⟩)
    have hG_eq : WithLp.toLp 2 (bellmanSeries γ RJ ω) =
        WithLp.toLp 2 (bellmanTerm γ RJ t ω) +
          WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω) +
          WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω) := by
      rw [bellmanSeries_def, ← Summable.sum_add_tsum_nat_add M hsum,
        ← Finset.add_sum_erase _ _ ht_mem, WithLp.toLp_add, WithLp.toLp_add]
      simp_rw [Nat.add_comm _ M]; rfl
    have hdist : dist (x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω))
        (x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω)) < δ₀ := by
      rw [dist_eq_norm, hG_eq, ← smul_sub]
      have hsub : (WithLp.toLp 2 (bellmanTerm γ RJ t ω) +
          WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω) +
          WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)) -
          WithLp.toLp 2 (bellmanTerm γ RJ t ω) =
          WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω) +
          WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω) := by abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0, inv_mul_lt_iff₀ hx0]
      have h1 := (h_small_sum ω ((Finset.range M).erase t) h_erase_small).trans
        (mul_le_mul_of_nonneg_right hη₁_δ hx0.le)
      have h2 : ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖ ≤ (δ₀ / 2) * x :=
        not_lt.mp htl
      have hnorm_tri := norm_add_le
        (WithLp.toLp 2 (∑ s ∈ (Finset.range M).erase t, bellmanTerm γ RJ s ω))
        (WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω))
      linarith [mul_pos hδ₀_pos hx0]
    by_contra hnotC
    exact ht_term (Metric.mem_thickening_iff.mpr ⟨_, hnotC, by rwa [dist_comm]⟩)
  have h_lower_P : (∑ t ∈ Finset.range M,
      P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus}) / f x ≤
      P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} / f x +
      (∑ p ∈ pairs, P.real {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
        η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) / f x +
      P.real {ω | (δ₀ / 2) * x <
        ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖} / f x := by
    have h_each : ∀ t ∈ Finset.range M,
        P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus} ≤
          P (F_set t) + ∑ s ∈ (Finset.range M).erase t,
            P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧
              η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖} := fun t _ ↦
      (measure_mono (Set.subset_sdiff_union _ _)).trans
        ((measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    have hsum_erase : ∑ t ∈ Finset.range M, ∑ s ∈ (Finset.range M).erase t,
        P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧ η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖} =
        ∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
          η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖} := by
      have hsig : ∑ t ∈ Finset.range M, ∑ s ∈ (Finset.range M).erase t,
          P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧ η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖} =
          ∑ x_1 ∈ (Finset.range M).sigma (fun t ↦ (Finset.range M).erase t),
            P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ x_1.1 ω).1‖ ∧
              η₁ * x < ‖WithLp.toLp 2 (RJ x_1.2 ω).1‖} :=
        (Finset.sum_sigma' (Finset.range M) (fun t ↦ (Finset.range M).erase t)
          (fun t s ↦ P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧
            η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖}))
      have hbij : ∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
            η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖} =
          ∑ q ∈ (Finset.range M).sigma (fun t ↦ (Finset.range M).erase t),
            P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ q.1 ω).1‖ ∧
              η₁ * x < ‖WithLp.toLp 2 (RJ q.2 ω).1‖} :=
        Finset.sum_bij (fun p _ ↦ ⟨p.1, p.2⟩)
          (fun p hp ↦ Finset.mem_sigma.mpr
            ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
              Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.symm,
                (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩⟩)
          (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
          (fun ⟨t, s⟩ hts ↦ ⟨(t, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨(Finset.mem_sigma.mp hts).1, Finset.erase_subset _ _ (Finset.mem_sigma.mp hts).2⟩,
            (Finset.ne_of_mem_erase (Finset.mem_sigma.mp hts).2).symm⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      exact hsig.trans hbij.symm
    have hU_le : ∑ t ∈ Finset.range M, P (F_set t) ≤
        P {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} +
        P {ω | (δ₀ / 2) * x <
          ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖} := by
      rw [← measure_biUnion_finset₀ (hF_disj.mono' fun _ _ h ↦ h.aedisjoint) hF_meas]
      exact (measure_mono_ae h_lower_ae).trans (measure_union_le _ _)
    have hsum_all : ∑ t ∈ Finset.range M,
        P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus} ≤
        P {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} +
        (∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
          η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) +
        P {ω | (δ₀ / 2) * x <
          ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖} := by
      calc ∑ t ∈ Finset.range M, P {ω | x⁻¹ • WithLp.toLp 2 (bellmanTerm γ RJ t ω) ∈ C_minus}
          ≤ ∑ t ∈ Finset.range M, (P (F_set t) + ∑ s ∈ (Finset.range M).erase t,
              P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ t ω).1‖ ∧
                η₁ * x < ‖WithLp.toLp 2 (RJ s ω).1‖}) := Finset.sum_le_sum h_each
        _ = (∑ t ∈ Finset.range M, P (F_set t)) + ∑ p ∈ pairs,
              P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
                η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖} := by
            rw [Finset.sum_add_distrib, hsum_erase]
        _ ≤ (P {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} +
              P {ω | (δ₀ / 2) * x <
                ‖WithLp.toLp 2 (∑' k : ℕ, bellmanTerm γ RJ (M + k) ω)‖}) +
              ∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
                η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖} := add_le_add hU_le le_rfl
        _ = _ := by ring
    have hsum_pairs_ne : (∑ p ∈ pairs, P {ω | η₁ * x < ‖WithLp.toLp 2 (RJ p.1 ω).1‖ ∧
        η₁ * x < ‖WithLp.toLp 2 (RJ p.2 ω).1‖}) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _
    have hreal_m := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, hsum_pairs_ne⟩,
        measure_ne_top P _⟩) hsum_all
    simp only [
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, hsum_pairs_ne⟩)
        (measure_ne_top P _),
      ENNReal.toReal_add (measure_ne_top P _) hsum_pairs_ne,
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _), ← measureReal_def] at hreal_m
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hreal_m hfx_pos.le
  have h1_ball := hX₁ x ((le_max_left X₁ X₂).trans ((le_max_left _ _).trans hx))
  have h2_ball := hX₂ x ((le_max_right X₁ X₂).trans ((le_max_left _ _).trans hx))
  have h3_ball :=
    hX₃ x ((le_max_left X₃ X₄).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hx)))
  dsimp only [C_plus, C_minus, δ₀, f] at h_cp_tail h_cm_tail h1_ball h2_ball h3_ball
  dsimp only [C_plus, C_minus, δ₀, f] at h_upper_P h_lower_P h_tail_x
  rw [Real.dist_eq, abs_lt] at h1_ball h2_ball h3_ball
  change dist (P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} /
    P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) (L_val C) < ε
  rw [Real.dist_eq, abs_lt]
  rw [abs_lt] at hplus_close hminus_close
  constructor <;> linarith

/-- Radial tail asymptotic for the infinite discounted Bellman return series:
$P\{\|\mathbf{G}\| > x\} / P\{\|\mathbf{R}^{(0)}\| > x\} \to \sum_{t=0}^\infty
E[\mu_{\mathbf{R}}\{v \mid \|(\prod_{s=0}^{t-1} \mathbf{J}^{(s)}) v\| > 1\}]$ as $x \to +\infty$. -/
theorem tendsto_norm_bellmanSeries_div
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hMRV : IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P) /
          P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))) :
    Tendsto (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (bellmanSeries γ RJ ω)‖} /
        P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖})
      atTop (𝓝 (∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        1 < ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp)‖} ∂P)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let C : Set E := {z | 1 < ‖z‖}
  have hC_open : IsOpen C := isOpen_lt continuous_const continuous_norm
  have hC_cont : ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
      WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈
        frontier C}).toReal ∂P) = 0 := by
    intro t
    have : SigmaFinite (radialMeasure α) := sigmaFinite_radialMeasure α
    refine integral_eq_zero_of_ae (Eventually.of_forall fun ω ↦ ?_)
    let A := bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t
    have hsub_fr : {x : E | WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ frontier C} ⊆
        {x : E | ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = 1} := fun x hx ↦
      le_antisymm (not_lt.mp (hC_open.frontier_eq ▸ hx).2)
        ((isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr
          (fun _ hw ↦ le_of_lt hw) hx.1)
    have hnull : mrvLimitMeasure α P_Θ {x : E | ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = 1} = 0 := by
      rw [mrvLimitMeasure_eq_prod_Ioi α P_Θ
        (isClosed_eq (continuous_mulVec_toLp A).norm continuous_const).measurableSet,
        Measure.prod_apply_symm ((measurableSet_eq_fun (continuous_mulVec_toLp A).norm.measurable
          measurable_const).preimage (measurable_polarMap d) |>.inter
          (measurableSet_Ioi.prod MeasurableSet.univ))]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun θ ↦ ?_)
      let v : E := WithLp.toLp 2 (A *ᵥ (θ : E).ofLp)
      have hsub_r : {r : ℝ | (r, θ) ∈
          (polarMap d ⁻¹' {x : E | ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ = 1}) ∩
          (Set.Ioi (0 : ℝ) ×ˢ Set.univ)} ⊆ {‖v‖⁻¹} := by
        rintro r ⟨hr1, hr0, _⟩
        simp only [Set.mem_preimage, polarMap_apply] at hr1
        have hr1' : ‖WithLp.toLp 2 (A *ᵥ (r • (θ : E)).ofLp)‖ = 1 := hr1
        have hsm : A *ᵥ (r • (θ : E)).ofLp = r • (A *ᵥ (θ : E).ofLp) :=
          Matrix.mulVec_smul A r _
        rw [hsm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hr0] at hr1'
        exact eq_inv_of_mul_eq_one_left hr1'
      exact measure_mono_null hsub_r (radialMeasure_singleton α _)
    change (mrvLimitMeasure α P_Θ {x : E | WithLp.toLp 2 (A *ᵥ x.ofLp) ∈ frontier C}).toReal = 0
    rw [nonpos_iff_eq_zero.mp ((measure_mono hsub_fr).trans_eq hnull), ENNReal.toReal_zero]
  have ht := tendsto_bellmanSeries_div_of_continuity hγ0 hγ1 hIndep hIdent hMRV hSpec
    hC_open.measurableSet ⟨1, one_pos, fun _ hz ↦ le_of_lt hz⟩ hC_cont
  refine ht.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx0 ↦ ?_)
  congr 2; ext ω
  dsimp only [C, E]
  simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx0,
    lt_inv_mul_iff₀ hx0, mul_one]

/-- Existence and explicit series representation of the spherical spectral probability measure
$P_{\Theta, \mathbf{G}}$ and limit measure $\mu_{\mathbf{G}} = \mathrm{mrvLimitMeasure}\,\alpha\,
P_{\Theta, \mathbf{G}}$ of the infinite discounted Bellman return series `bellmanSeries γ RJ`:
for every measurable set $B \subset \mathbb{R}^d$ bounded away from the origin,
`c_rad * (mrvLimitMeasure α P_Θ_G).real B` equals the sum over $t \in \mathbb{N}$ of
$E[\mu_{\mathbf{R}}.\mathrm{real}\{x \mid (\prod_{s < t} \mathbf{J}^{(s)}) x \in B\}]$, and
$\mu_{\mathbf{G}}(B) = 0$ if and only if
$E[(\mu_{\mathbf{R}}\{x \mid (\prod_{s < t} \mathbf{J}^{(s)}) x \in B\}).\mathrm{toReal}] = 0$ for
every $t \in \mathbb{N}$. -/
theorem exists_spectralMeasure_bellmanSeries
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hMRV : IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) α)
    {P_Θ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    [IsProbabilityMeasure P_Θ]
    (hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P) /
          P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ))) :
    ∃ P_Θ_G : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
      IsProbabilityMeasure P_Θ_G ∧
      Asymptotics.IsRegularlyVarying
        (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (bellmanSeries γ RJ ω)‖}) (-α) ∧
      (∀ s : ℝ, 0 < s →
        ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ℝ,
          Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (bellmanSeries γ RJ ω)‖},
              evalOnUnitDirection f (WithLp.toLp 2 (bellmanSeries γ RJ ω)) ∂P) /
            P.real {ω | x < ‖WithLp.toLp 2 (bellmanSeries γ RJ ω)‖})
            atTop (𝓝 (s ^ (-α) * ∫ θ, f θ ∂P_Θ_G))) ∧
      (1 ≤ ∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
        1 < ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp)‖} ∂P) ∧
      (∀ B : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet B →
        (∃ r > 0, ∀ z ∈ B, r ≤ ‖z‖) →
        ((∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
            1 < ‖WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp)‖} ∂P) *
          (mrvLimitMeasure α P_Θ_G).real B =
          ∑' t : ℕ, ∫ ω, (mrvLimitMeasure α P_Θ).real {x |
            WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ B} ∂P) ∧
        (mrvLimitMeasure α P_Θ_G B = 0 ↔ ∀ t : ℕ, (∫ ω, ((mrvLimitMeasure α P_Θ) {x |
          WithLp.toLp 2 (bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ B}).toReal
            ∂P) = 0)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ_R := mrvLimitMeasure α P_Θ
  have : SigmaFinite μ_R := sigmaFinite_mrvLimitMeasure hMRV.α_pos P_Θ
  obtain ⟨θ₀, _⟩ := nonempty_of_measure_ne_zero (by simp : P_Θ Set.univ ≠ 0)
  let A_t : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ :=
    fun t ω ↦ bellmanMatrixProd γ (fun s ↦ (RJ s ω).2) t
  have hA_ae : ∀ t, AEMeasurable (A_t t) P :=
    fun t ↦ aemeasurable_bellmanProdMat P γ (fun s ↦ (hIdent s).aemeasurable_fst) t
  let A'_t : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (hA_ae t).mk (A_t t)
  let Φ : ℕ × Ω × E → E := fun p ↦ WithLp.toLp 2 (A'_t p.1 p.2.1 *ᵥ p.2.2.ofLp)
  have hΦ_meas : Measurable Φ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
      (measurable_mulVec
        (measurable_from_prod_countable_right fun t ↦ (hA_ae t).measurable_mk.comp measurable_fst)
        ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (measurable_snd.comp measurable_snd)))
  let base : Measure (ℕ × Ω × E) := Measure.count.prod (P.prod μ_R)
  have h_base_apply : ∀ {S : Set (ℕ × Ω × E)}, MeasurableSet S →
      base S = ∑' t : ℕ, ∫⁻ ω, μ_R {x | (t, ω, x) ∈ S} ∂P := by
    intro S hS
    change (Measure.count.prod (P.prod μ_R)) S = _
    rw [Measure.prod_apply hS, lintegral_countable']
    refine tsum_congr fun t ↦ ?_
    rw [Measure.prod_apply (hS.preimage measurable_prodMk_left), Measure.count_singleton,
      mul_one]
    rfl
  let U₁ : Set E := {z | 1 < ‖z‖}
  have hU₁_meas : MeasurableSet U₁ := (isOpen_lt continuous_const continuous_norm).measurableSet
  let μ_G₁ : Measure E := (base.restrict (Φ ⁻¹' U₁)).map Φ
  have h_mG₁_apply : ∀ {B : Set E}, MeasurableSet B →
      μ_G₁ B = ∑' t : ℕ, ∫⁻ ω, μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B ∩ U₁} ∂P := by
    intro B hB
    rw [Measure.map_apply hΦ_meas hB, Measure.restrict_apply (hΦ_meas hB),
      h_base_apply ((hΦ_meas hB).inter (hΦ_meas hU₁_meas))]
    refine tsum_congr fun t ↦ lintegral_congr_ae ((hA_ae t).ae_eq_mk.mono fun ω hω ↦ ?_)
    have hset : {x : E | (t, ω, x) ∈ Φ ⁻¹' B ∩ Φ ⁻¹' U₁} =
        {x : E | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B ∩ U₁} := by
      ext x
      dsimp only [Φ, A'_t]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, ← hω]
    dsimp only
    rw [hset]
  let c_enn : ℝ≥0∞ := μ_G₁ Set.univ
  have hc_ge1 : 1 ≤ c_enn := by
    change 1 ≤ μ_G₁ Set.univ
    rw [h_mG₁_apply MeasurableSet.univ, Set.univ_inter]
    refine le_trans ?_ (le_tsum (f := fun t ↦ ∫⁻ ω,
      μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ U₁} ∂P) 0)
    have h0 : ∫⁻ ω, μ_R {x : E | 1 < ‖WithLp.toLp 2 (A_t 0 ω *ᵥ x.ofLp)‖} ∂P = 1 := by
      have heq : ∀ ω, {x : E | 1 < ‖WithLp.toLp 2 (A_t 0 ω *ᵥ x.ofLp)‖} = U₁ := fun ω ↦ by
        ext x; simp [A_t, U₁]
      simp_rw [heq, μ_R, U₁]
      rw [mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ one_pos, Real.one_rpow, ENNReal.ofReal_one,
        lintegral_const, measure_univ, mul_one]
    exact h0.ge
  have hc_lt_top : c_enn < ⊤ := by
    change μ_G₁ Set.univ < ⊤
    rw [h_mG₁_apply MeasurableSet.univ, Set.univ_inter]
    have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
    have hle_t : ∀ t : ℕ,
        ∫⁻ ω, μ_R {x : E | 1 < ‖WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp)‖} ∂P ≤
          ENNReal.ofReal ((2 * Real.sqrt d) ^ α * (γ ^ α) ^ t) := fun t ↦ by
      have hsub : ∀ ω, {x : E | 1 < ‖WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp)‖} ⊆
          {x : E | (2 * Real.sqrt d * γ ^ t)⁻¹ < ‖x‖} := fun ω x hx ↦ by
        have hgt := norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
          (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) one_pos
          (fun _ hz ↦ le_of_lt hz)
          (subset_closure (show WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ {z : E | 1 < ‖z‖} from hx))
        simpa using hgt
      calc ∫⁻ ω, μ_R {x : E | 1 < ‖WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp)‖} ∂P
          ≤ ∫⁻ _ : Ω, μ_R {x : E | (2 * Real.sqrt d * γ ^ t)⁻¹ < ‖x‖} ∂P :=
            lintegral_mono fun ω ↦ measure_mono (hsub ω)
        _ = ENNReal.ofReal ((2 * Real.sqrt d) ^ α * (γ ^ α) ^ t) := by
            rw [lintegral_const, measure_univ, mul_one,
              mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ (by positivity)]
            congr 1
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_inv,
              Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
              ← Real.rpow_mul hγ0.le, mul_comm (t : ℝ) α, Real.rpow_mul hγ0.le, Real.rpow_natCast]
    exact lt_of_le_of_lt (tsum_le_tsum hle_t)
      ((summable_geometric_of_lt_one (Real.rpow_nonneg hγ0.le _)
        (Real.rpow_lt_one hγ0.le hγ1 hMRV.α_pos)).mul_left
          ((2 * Real.sqrt d) ^ α)).tsum_ofReal_lt_top
  have hc_ne0 : c_enn ≠ 0 := (zero_lt_one.trans_le hc_ge1).ne'
  let P_Θ_G : Measure (Metric.sphere (0 : E) 1) := (c_enn⁻¹ • μ_G₁).map (unitDir θ₀)
  have hP_Θ_G_prob : IsProbabilityMeasure P_Θ_G := ⟨by
    rw [Measure.map_apply (measurable_unitDir θ₀) MeasurableSet.univ, Set.preimage_univ,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel hc_ne0 hc_lt_top.ne]⟩
  have h_scale_scale :
      ∀ {s : ℝ} (hs : 0 < s) {B : Set E}, MeasurableSet B → B ⊆ {z | 0 < ‖z‖} →
      ∑' t : ℕ, ∫⁻ ω, μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ s • B} ∂P =
        ENNReal.ofReal (s ^ (-α)) *
          ∑' t : ℕ, ∫⁻ ω, μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P := by
    intro s hs B _ _
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun t ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω ↦ ?_
    have hset : {x : E | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ s • B} =
        s • {x : E | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne']
      rw [show s⁻¹ • WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) =
          WithLp.toLp 2 (A_t t ω *ᵥ (s⁻¹ • x).ofLp) from by
        rw [← WithLp.toLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul]]
    rw [hset, mrvLimitMeasure_smul α P_Θ hs]
  have h_restrict_eq : ∀ {s : ℝ}, 0 < s →
      (mrvLimitMeasure α P_Θ_G).restrict {z | s < ‖z‖} =
        c_enn⁻¹ • (base.restrict (Φ ⁻¹' {z | s < ‖z‖})).map Φ := by
    intro s hs_pos
    let U_s : Set E := {z | s < ‖z‖}
    have hUs_meas : MeasurableSet U_s := (isOpen_lt continuous_const continuous_norm).measurableSet
    let ν₁ : Measure E := (mrvLimitMeasure α P_Θ_G).restrict U_s
    let ν₂ : Measure E := c_enn⁻¹ • (base.restrict (Φ ⁻¹' U_s)).map Φ
    have h_sec : ∀ {a b : ℝ}, s < a → a < b →
        ∀ {A : Set (Metric.sphere (0 : E) 1)}, MeasurableSet A → P_Θ_G (frontier A) = 0 →
        Tendsto (fun _ : ℕ ↦ ν₁.real (polarSet (Set.Ioc a b) A)) atTop
          (𝓝 (ν₂.real (polarSet (Set.Ioc a b) A))) := by
      intro a b hsa hab A hA _
      let W := polarSet (Set.Ioc a b) A
      have hW_meas : MeasurableSet W := measurableSet_polarSet θ₀ measurableSet_Ioc hA
      have hW_sub_Us : W ⊆ U_s := fun _ hz ↦ lt_trans hsa hz.1.1
      have ha_pos : 0 < a := hs_pos.trans hsa
      have h_ray_eq : ∀ {t : ℝ}, 0 < t →
          ∑' k : ℕ, ∫⁻ ω, μ_R {x | t < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
            unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} ∂P =
          ENNReal.ofReal (t ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) := by
        intro t ht
        let B₁ : Set E := {z | 1 < ‖z‖ ∧ unitDir θ₀ z ∈ A}
        have hB₁_meas : MeasurableSet B₁ :=
          hU₁_meas.inter (hA.preimage (measurable_unitDir θ₀))
        have hB₁_eq : B₁ = unitDir θ₀ ⁻¹' A ∩ U₁ := by ext z; simp [B₁, U₁, and_comm]
        have h_smul_B₁ : t • B₁ = {z | t < ‖z‖ ∧ unitDir θ₀ z ∈ A} := by
          ext z; rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
          simp only [B₁, Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
            lt_inv_mul_iff₀ ht, mul_one]
          constructor
          · rintro ⟨hz_lt, hzA⟩
            have hzne := norm_ne_zero_iff.mp (ht.trans hz_lt).ne'
            exact ⟨hz_lt, by rwa [unitDir_smul_pos θ₀ ht hzne] at hzA⟩
          · rintro ⟨hz_lt, hzA⟩
            have hzne := norm_ne_zero_iff.mp (ht.trans hz_lt).ne'
            exact ⟨hz_lt, by rwa [unitDir_smul_pos θ₀ ht hzne]⟩
        have heq_tsum : (∑' k : ℕ, ∫⁻ ω, μ_R {x |
              t < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
                unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} ∂P) =
            ∑' k : ℕ, ∫⁻ ω, μ_R {x | WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp) ∈ t • B₁} ∂P :=
          tsum_congr fun k ↦ lintegral_congr fun ω ↦ by rw [h_smul_B₁]; rfl
        rw [heq_tsum,
          h_scale_scale ht hB₁_meas (fun _ hz ↦ zero_lt_one.trans (show 1 < ‖_‖ from hz.1)),
          ← hB₁_eq, h_mG₁_apply hB₁_meas]
        congr 1; refine tsum_congr fun k ↦ lintegral_congr fun ω ↦ ?_
        rw [Set.inter_eq_self_of_subset_left (show B₁ ⊆ U₁ from fun _ hz ↦ hz.1)]
      have hν₂_W : ν₂ W = c_enn⁻¹ * ENNReal.ofReal (a ^ (-α) - b ^ (-α)) *
          μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) := by
        dsimp only [ν₂]
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply hΦ_meas hW_meas,
          Measure.restrict_apply (hΦ_meas hW_meas), Set.preimage_inter.symm,
          Set.inter_eq_self_of_subset_left hW_sub_Us,
          h_base_apply (hΦ_meas hW_meas)]
        have h_tsum_eq : (∑' k : ℕ, ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ W} ∂P) =
            ENNReal.ofReal (a ^ (-α) - b ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) := by
          have ha_fin : ENNReal.ofReal (a ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) < ⊤ :=
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top
              ((measure_mono (Set.subset_univ _)).trans_lt hc_lt_top)
          have hb_le_a : ENNReal.ofReal (b ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) ≤
              ENNReal.ofReal (a ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal
              (Real.rpow_le_rpow_of_nonpos ha_pos hab.le (neg_nonpos.mpr hMRV.α_pos.le))) _
          have hdiff_set : ∀ k ω,
              {x : E | WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp) ∈ W} =
                {x : E | a < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
                  unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} \
                {x : E | b < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
                  unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} := fun k ω ↦ by
            ext x
            simp only [W, polarSet_mem_iff θ₀, Set.mem_Ioc, Set.mem_sdiff, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨ha1, hb1⟩, hne, hA1⟩
              have hdir : unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A := by
                convert hA1 using 1
              exact ⟨⟨ha1, hdir⟩, fun ⟨hb2, _⟩ ↦ not_lt_of_ge hb1 hb2⟩
            · rintro ⟨⟨ha1, hdir⟩, hnot⟩
              have hne := norm_ne_zero_iff.mp (ha_pos.trans ha1).ne'
              exact ⟨⟨ha1, not_lt.mp fun hb2 ↦ hnot ⟨hb2, hdir⟩⟩, hne, by
                convert hdir using 1⟩
          have h_add_tsum : (∑' k : ℕ, ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ W} ∂P) +
              ENNReal.ofReal (b ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) =
              ENNReal.ofReal (a ^ (-α)) * μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) := by
            rw [← h_ray_eq ha_pos, ← h_ray_eq (ha_pos.trans hab), ← tsum_add]
            refine tsum_congr fun k ↦ ?_
            have ha_ae : (fun ω ↦ μ_R {x | Φ (k, ω, x) ∈ W}) =ᵐ[P] fun ω ↦
                μ_R {x | WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp) ∈ W} :=
              (hA_ae k).ae_eq_mk.mono fun ω hω ↦ by dsimp only [Φ]; simp only [A'_t, ← hω]
            have hEm : MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × E |
                WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ W} :=
              hW_meas.preimage ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
                (measurable_mulVec measurable_fst
                  ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd)))
            have h_aesm_W : AEMeasurable (fun ω ↦ μ_R {x |
                WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp) ∈ W}) P :=
              ((measurable_measure_prodMk_left (ν := μ_R) hEm).comp
                (hA_ae k).measurable_mk).aemeasurable.congr
                ((hA_ae k).ae_eq_mk.mono fun ω hω ↦ by
                  dsimp only [Function.comp_apply]; rw [← hω]; rfl)
            rw [lintegral_congr_ae ha_ae, ← lintegral_add_left' h_aesm_W]
            refine lintegral_congr fun ω ↦ ?_
            rw [hdiff_set k ω]
            have hsub_ba : {x : E | b < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
                unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} ⊆
                {x : E | a < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
                  unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} :=
              fun x ⟨hb2, hd⟩ ↦ ⟨hab.trans hb2, hd⟩
            have hm_b : NullMeasurableSet {x : E | b < ‖WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)‖ ∧
                unitDir θ₀ (WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp)) ∈ A} μ_R :=
              ((isOpen_lt continuous_const
                (continuous_mulVec_toLp (A_t k ω)).norm).measurableSet.inter
                ((hA.preimage (measurable_unitDir θ₀)).preimage
                  (continuous_mulVec_toLp (A_t k ω)).measurable)).nullMeasurableSet
            rw [← measure_union₀ hm_b disjoint_sdiff_self_left.aedisjoint,
              Set.sdiff_union_of_subset hsub_ba]
          rw [ENNReal.ofReal_sub _ (Real.rpow_nonneg (ha_pos.trans hab).le _),
            ENNReal.sub_mul (fun _ _ ↦ ((measure_mono (Set.subset_univ _)).trans_lt hc_lt_top).ne),
            ← h_add_tsum, ENNReal.add_sub_cancel_right (lt_of_le_of_lt hb_le_a ha_fin).ne]
        change c_enn⁻¹ * ∑' k : ℕ, ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ W} ∂P = _
        rw [h_tsum_eq, ← mul_assoc]
      have hν₁_W : ν₁ W = ν₂ W := by
        dsimp only [ν₁, P_Θ_G]
        have hdiff_Ioi : Set.Ioi a \ Set.Ioi b = Set.Ioc a b := by ext u; simp
        have h_diff_meas : radialMeasure α (Set.Ioc a b) =
            ENNReal.ofReal (a ^ (-α) - b ^ (-α)) := by
          rw [← hdiff_Ioi,
            measure_sdiff (Set.Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet
              (radialMeasure_Ioi hMRV.α_pos (ha_pos.trans hab) ▸ ENNReal.ofReal_ne_top),
            radialMeasure_Ioi hMRV.α_pos ha_pos, radialMeasure_Ioi hMRV.α_pos (ha_pos.trans hab),
            ← ENNReal.ofReal_sub _ (Real.rpow_nonneg (ha_pos.trans hab).le _)]
        have h_mG₁_eq : μ_G₁ (unitDir θ₀ ⁻¹' A) = μ_G₁ (unitDir θ₀ ⁻¹' A ∩ U₁) := by
          rw [h_mG₁_apply (hA.preimage (measurable_unitDir θ₀)),
            h_mG₁_apply ((hA.preimage (measurable_unitDir θ₀)).inter hU₁_meas),
            Set.inter_assoc, Set.inter_self]
        rw [Measure.restrict_apply hW_meas, Set.inter_eq_self_of_subset_left hW_sub_Us,
          mrvLimitMeasure_polarSet α _ measurableSet_Ioc (fun _ h ↦ ha_pos.trans h.1) hA,
          h_diff_meas, Measure.map_apply (measurable_unitDir θ₀) hA, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, h_mG₁_eq, hν₂_W]
        ring
      change Tendsto (fun _ : ℕ ↦ ν₁.real W) atTop (𝓝 (ν₂.real W))
      simp only [measureReal_def, hν₁_W]
      exact tendsto_const_nhds
    have hν₁_tot : ν₁ Set.univ = ENNReal.ofReal (s ^ (-α)) := by
      dsimp only [ν₁]
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ_G hs_pos
    have hν₂_tot : ν₂ Set.univ = ENNReal.ofReal (s ^ (-α)) := by
      dsimp only [ν₂]
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        h_base_apply (hΦ_meas hUs_meas)]
      have h_tsum_Us : (∑' k : ℕ, ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ U_s} ∂P) =
          ENNReal.ofReal (s ^ (-α)) * c_enn := by
        have h_smul_U₁ : s • U₁ = U_s := by
          ext z; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs_pos.ne']
          simp [U₁, U_s, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
            lt_inv_mul_iff₀ hs_pos, mul_one]
        have heq_k : ∀ k : ℕ, (∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ U_s} ∂P) =
            ∫⁻ ω, μ_R {x | WithLp.toLp 2 (A_t k ω *ᵥ x.ofLp) ∈ s • U₁} ∂P := fun k ↦
          lintegral_congr_ae ((hA_ae k).ae_eq_mk.mono fun ω hω ↦ by
            rw [h_smul_U₁]; dsimp only [Φ]; change _ = μ_R {x | _ ∈ U_s}; simp only [A'_t, ← hω])
        simp_rw [heq_k]
        rw [h_scale_scale hs_pos hU₁_meas (fun _ hz ↦ zero_lt_one.trans (show 1 < ‖_‖ from hz))]
        congr 1
        dsimp only [c_enn]
        rw [h_mG₁_apply MeasurableSet.univ, Set.univ_inter]
      change c_enn⁻¹ * ∑' k : ℕ, ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ U_s} ∂P = _
      rw [h_tsum_Us, mul_comm (ENNReal.ofReal _) c_enn, ← mul_assoc,
        ENNReal.inv_mul_cancel hc_ne0 hc_lt_top.ne, one_mul]
    have : IsFiniteMeasure ν₁ := ⟨hν₁_tot.symm ▸ ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure ν₂ := ⟨hν₂_tot.symm ▸ ENNReal.ofReal_lt_top⟩
    have h_opens : ∀ G : Set E, IsOpen G → ν₂ G ≤ ν₁ G := fun G hG ↦ by
      have hν₂_restr : ν₂ = ν₂.restrict {z | s < ‖z‖} := by
        ext B hB
        dsimp only [ν₂]
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.restrict_apply hB,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.map_apply hΦ_meas hB, Measure.map_apply hΦ_meas (hB.inter hUs_meas),
          Measure.restrict_apply (hΦ_meas hB), Measure.restrict_apply (hΦ_meas (hB.inter hUs_meas)),
          Set.preimage_inter, Set.inter_assoc, Set.inter_self]
      have hlim := liminf_open_le_of_polarSector θ₀ P_Θ_G hs_pos (fun _ : ℕ ↦ ν₁) ν₂
        hν₂_restr h_sec G hG
      simpa using hlim
    have hs_pos_rpow : 0 < ENNReal.ofReal (s ^ (-α)) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs_pos _)
    have hs_ne_top : ENNReal.ofReal (s ^ (-α)) ≠ ⊤ := ENNReal.ofReal_ne_top
    let P₁ : ProbabilityMeasure E := ⟨(ENNReal.ofReal (s ^ (-α)))⁻¹ • ν₁, ⟨by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hν₁_tot,
        ENNReal.inv_mul_cancel hs_pos_rpow.ne' hs_ne_top]⟩⟩
    let P₂ : ProbabilityMeasure E := ⟨(ENNReal.ofReal (s ^ (-α)))⁻¹ • ν₂, ⟨by
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hν₂_tot,
        ENNReal.inv_mul_cancel hs_pos_rpow.ne' hs_ne_top]⟩⟩
    have htend : Tendsto (fun _ : ℕ ↦ P₁) atTop (𝓝 P₂) :=
      tendsto_of_forall_isOpen_le_liminf' fun G hG ↦ by
        simp only [P₁, P₂, ProbabilityMeasure.coe_mk, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          liminf_const]
        exact mul_le_mul_right (h_opens G hG) _
    have hP_eq : P₁ = P₂ := tendsto_const_nhds_iff.mp htend
    have hmeas_eq := congr_arg ProbabilityMeasure.toMeasure hP_eq
    ext B hB
    have hB_eq : (ENNReal.ofReal (s ^ (-α)))⁻¹ * ν₁ B = (ENNReal.ofReal (s ^ (-α)))⁻¹ * ν₂ B := by
      simpa [P₁, P₂] using congr_arg (fun μ : Measure E ↦ μ B) hmeas_eq
    exact (ENNReal.mul_right_inj (ENNReal.inv_ne_zero.mpr hs_ne_top)
      (ENNReal.inv_ne_top.mpr hs_pos_rpow.ne')).mp hB_eq
  have h_tsum_real_eq : ∀ {B : Set E}, MeasurableSet B →
      (∃ s₀ > 0, ∀ z ∈ B, s₀ ≤ ‖z‖) →
      (∑' t : ℕ, ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P) =
        (∑' t : ℕ, ∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P).toReal := by
    intro B hB ⟨s₀, hs₀, hB_sub⟩
    have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
    have hEm : MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × E |
        WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ B} :=
      hB.preimage ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (measurable_mulVec measurable_fst
          ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd)))
    have h_term_eq : ∀ t : ℕ,
        ENNReal.ofReal (∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P) =
          ∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P := fun t ↦ by
      let c_t : ℝ := s₀ / (2 * Real.sqrt d * γ ^ t)
      have hct_pos : 0 < c_t := by dsimp only [c_t]; positivity
      have hUt_fin : μ_R {x | c_t < ‖x‖} < ⊤ :=
        mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos ▸ ENNReal.ofReal_lt_top
      have hm : Measurable (fun ω ↦ μ_R {x | WithLp.toLp 2 (A'_t t ω *ᵥ x.ofLp) ∈ B}) :=
        (measurable_measure_prodMk_left (ν := μ_R) hEm).comp (hA_ae t).measurable_mk
      have hae_fin : ∀ᵐ ω ∂P, μ_R {x | WithLp.toLp 2 (A'_t t ω *ᵥ x.ofLp) ∈ B} < ⊤ :=
        (hA_ae t).ae_eq_mk.mono fun ω hω ↦ lt_of_le_of_lt (measure_mono fun x hx ↦
          norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
            (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) hs₀ hB_sub
            (subset_closure (show WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B by
              simpa only [Set.mem_ofPred_eq, A'_t, ← hω] using hx))) hUt_fin
      have h_int_eq : (∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P) =
          (∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P).toReal := by
        have hae1 : (fun ω ↦ μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B}) =ᵐ[P]
            fun ω ↦ (μ_R {x | WithLp.toLp 2 (A'_t t ω *ᵥ x.ofLp) ∈ B}).toReal :=
          (hA_ae t).ae_eq_mk.mono fun ω hω ↦ by
            simp only [measureReal_def, A'_t]; rw [← hω]
        have hae2 : (fun ω ↦ μ_R {x | Φ (t, ω, x) ∈ B}) =
            fun ω ↦ μ_R {x | WithLp.toLp 2 (A'_t t ω *ᵥ x.ofLp) ∈ B} := rfl
        rw [integral_congr_ae hae1, integral_toReal hm.aemeasurable hae_fin, hae2]
      have h_lt_top : ∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P < ⊤ := by
        have hae_le : (fun ω ↦ μ_R {x | Φ (t, ω, x) ∈ B}) ≤ᵐ[P]
            fun _ ↦ μ_R {x | c_t < ‖x‖} :=
          (hA_ae t).ae_eq_mk.mono fun ω hω ↦ measure_mono fun x hx ↦
            norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
              (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) hs₀ hB_sub
              (subset_closure (show WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B by
                simpa only [Set.mem_ofPred_eq, Φ, A'_t, ← hω] using hx))
        exact lt_of_le_of_lt (lintegral_mono_ae hae_le)
          (by simpa [lintegral_const, measure_univ] using hUt_fin)
      rw [h_int_eq, ENNReal.ofReal_toReal h_lt_top.ne]
    have h_sum_real : Summable (fun t : ℕ ↦
        ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)
        (fun t ↦ ?_) ((summable_geometric_of_lt_one (Real.rpow_nonneg hγ0.le _)
          (Real.rpow_lt_one hγ0.le hγ1 hMRV.α_pos)).mul_left ((2 * Real.sqrt d / s₀) ^ α))
      let c_t : ℝ := s₀ / (2 * Real.sqrt d * γ ^ t)
      have hct_pos : 0 < c_t := by dsimp only [c_t]; positivity
      have hle_ω : ∀ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ≤
          (2 * Real.sqrt d / s₀) ^ α * (γ ^ α) ^ t := fun ω ↦ by
        calc μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B}
            ≤ μ_R.real {x | c_t < ‖x‖} := measureReal_mono (fun x hx ↦
                norm_gt_ct_of_mem_closure hγ0 (A_t t ω) t
                  (fun y ↦ norm_prod_bellmanMatrix_mulVec_le hγ0.le _ t y.ofLp) hs₀ hB_sub
                  (subset_closure hx))
                (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos ▸ ENNReal.ofReal_lt_top).ne
          _ = c_t ^ (-α) := by
                rw [measureReal_def, mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ hct_pos,
                  ENNReal.toReal_ofReal (Real.rpow_nonneg hct_pos.le _)]
          _ = (2 * Real.sqrt d / s₀) ^ α * (γ ^ α) ^ t := by
                dsimp [c_t]
                rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
                  show 2 * Real.sqrt d * γ ^ t / s₀ = (2 * Real.sqrt d / s₀) * γ ^ t by ring,
                  Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
                  ← Real.rpow_mul hγ0.le, mul_comm (t : ℝ) α, Real.rpow_mul hγ0.le,
                  Real.rpow_natCast]
      calc ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P
          ≤ ∫ _ : Ω, (2 * Real.sqrt d / s₀) ^ α * (γ ^ α) ^ t ∂P :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ measureReal_nonneg)
              (integrable_const _) (Eventually.of_forall hle_ω)
        _ = (2 * Real.sqrt d / s₀) ^ α * (γ ^ α) ^ t := by simp
    have h_of_tsum := ENNReal.ofReal_tsum_of_nonneg
      (fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg) h_sum_real
    simp_rw [h_term_eq] at h_of_tsum
    rw [← h_of_tsum, ENNReal.toReal_ofReal
      (tsum_nonneg fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg)]
  have h_B_props : ∀ {B : Set E}, MeasurableSet B → (∃ r > 0, ∀ z ∈ B, r ≤ ‖z‖) →
      (c_enn.toReal * (mrvLimitMeasure α P_Θ_G).real B =
        ∑' t : ℕ, ∫ ω, μ_R.real {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P) ∧
      (mrvLimitMeasure α P_Θ_G B = 0 ↔
        ∀ t : ℕ, (∫ ω, (μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B}).toReal ∂P) = 0) := by
    intro B hB_meas ⟨r, hr_pos, hr_le⟩
    let s : ℝ := r / 2
    have hs_pos : 0 < s := half_pos hr_pos
    let U_s : Set E := {z | s < ‖z‖}
    have hB_sub_Us : B ⊆ U_s := fun z hz ↦ lt_of_lt_of_le (half_lt_self hr_pos) (hr_le z hz)
    have h_restr := h_restrict_eq hs_pos
    have h_meas_B : (mrvLimitMeasure α P_Θ_G) B =
        c_enn⁻¹ * ∑' t : ℕ, ∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P := by
      have h1 : ((mrvLimitMeasure α P_Θ_G).restrict U_s) B = (mrvLimitMeasure α P_Θ_G) B := by
        rw [Measure.restrict_apply hB_meas, Set.inter_eq_self_of_subset_left hB_sub_Us]
      rw [← h1, h_restr, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.map_apply hΦ_meas hB_meas, Measure.restrict_apply (hΦ_meas hB_meas),
        Set.preimage_inter.symm, Set.inter_eq_self_of_subset_left hB_sub_Us,
        h_base_apply (hΦ_meas hB_meas)]
      rfl
    have h_tsum_B : (∑' t : ℕ, ∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P) =
        c_enn * (mrvLimitMeasure α P_Θ_G) B := by
      rw [h_meas_B, ← mul_assoc, ENNReal.mul_inv_cancel hc_ne0 hc_lt_top.ne, one_mul]
    refine ⟨?_, ?_⟩
    · rw [h_tsum_real_eq hB_meas ⟨r, hr_pos, hr_le⟩, h_tsum_B, ENNReal.toReal_mul, measureReal_def]
    · constructor
      · intro hB0 t
        have h_tsum_0 : (∑' k : ℕ, ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ B} ∂P) = 0 := by
          rw [h_tsum_B, hB0, mul_zero]
        have ht0 : ∫⁻ ω, μ_R {x | Φ (t, ω, x) ∈ B} ∂P = 0 :=
          le_antisymm ((le_tsum (f := fun k ↦ ∫⁻ ω, μ_R {x | Φ (k, ω, x) ∈ B} ∂P) t).trans
            h_tsum_0.le) bot_le
        have hae_eq : (fun ω ↦ μ_R {x | Φ (t, ω, x) ∈ B}) =ᵐ[P]
            fun ω ↦ μ_R {x | WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} :=
          (hA_ae t).ae_eq_mk.mono fun ω hω ↦ by dsimp only [Φ]; simp only [A'_t, ← hω]
        rw [lintegral_congr_ae hae_eq] at ht0
        have h_aesm : AEMeasurable (fun ω ↦ μ_R {x |
            WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B}) P := by
          have hEm : MeasurableSet {p : Matrix (Fin d) (Fin d) ℝ × E |
              WithLp.toLp 2 (p.1 *ᵥ p.2.ofLp) ∈ B} :=
            hB_meas.preimage ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
              (measurable_mulVec measurable_fst
                ((PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp measurable_snd)))
          exact ((measurable_measure_prodMk_left (ν := μ_R) hEm).comp
            (hA_ae t).measurable_mk).aemeasurable.congr
            ((hA_ae t).ae_eq_mk.mono fun ω hω ↦ by
              dsimp only [Function.comp_apply]; rw [← hω]; rfl)
        have hae0 := (lintegral_eq_zero_iff' h_aesm).mp ht0
        exact integral_eq_zero_of_ae (hae0.mono fun ω hω ↦ by simp [hω])
      · intro h_all_zero
        have h_real_0 : (∑' t : ℕ, ∫ ω, μ_R.real {x |
            WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ B} ∂P) = 0 := by
          simp_rw [measureReal_def, h_all_zero, tsum_zero]
        rw [h_tsum_real_eq hB_meas ⟨r, hr_pos, hr_le⟩, h_tsum_B, ENNReal.toReal_mul] at h_real_0
        have hc_real_pos : 0 < c_enn.toReal := ENNReal.toReal_pos hc_ne0 hc_lt_top.ne
        have hB_real_0 : ((mrvLimitMeasure α P_Θ_G) B).toReal = 0 :=
          (mul_eq_zero.mp h_real_0).resolve_left hc_real_pos.ne'
        have hB_lt_top : (mrvLimitMeasure α P_Θ_G) B < ⊤ :=
          lt_of_le_of_lt (measure_mono hB_sub_Us)
            (mrvLimitMeasure_norm_gt hMRV.α_pos P_Θ_G hs_pos ▸ ENNReal.ofReal_lt_top)
        exact (ENNReal.toReal_eq_zero_iff _).mp hB_real_0 |>.resolve_right hB_lt_top.ne
  have h_den_eq : (∑' t : ℕ, ∫ ω, μ_R.real {x |
      1 < ‖WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp)‖} ∂P) = c_enn.toReal := by
    change (∑' t : ℕ, ∫ ω, μ_R.real {x |
      WithLp.toLp 2 (A_t t ω *ᵥ x.ofLp) ∈ U₁} ∂P) = c_enn.toReal
    rw [h_tsum_real_eq hU₁_meas ⟨1, one_pos, fun _ hz ↦ le_of_lt hz⟩]
    congr 1
    dsimp only [c_enn]
    rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, h_base_apply (hΦ_meas hU₁_meas)]
    rfl
  have hG_ae : AEMeasurable (fun ω ↦ WithLp.toLp 2 (bellmanSeries γ RJ ω)) P :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_bellmanSeries hγ0 hγ1 hIdent hMRV.α_pos hMRV.isRegularlyVarying_norm)
  have hLim_G : ∀ C : Set E, MeasurableSet C → (∃ r > 0, ∀ z ∈ C, r ≤ ‖z‖) →
      mrvLimitMeasure α P_Θ_G (frontier C) = 0 →
      Tendsto (fun x ↦ P.real {ω | x⁻¹ • WithLp.toLp 2 (bellmanSeries γ RJ ω) ∈ C} /
          P.real {ω | x < ‖WithLp.toLp 2 (bellmanSeries γ RJ ω)‖})
        atTop (𝓝 ((mrvLimitMeasure α P_Θ_G).real C)) := by
    intro C hC_meas ⟨r, hr_pos, hr_le⟩ hC_front
    have hCfr_bdd : ∃ r' > 0, ∀ z ∈ frontier C, r' ≤ ‖z‖ :=
      ⟨r, hr_pos, fun z hz ↦
        (isClosed_le continuous_const continuous_norm).closure_subset_iff.mpr hr_le hz.1⟩
    have hC_cont_G := (h_B_props isClosed_frontier.measurableSet hCfr_bdd).2.mp hC_front
    have h_num := tendsto_bellmanSeries_div_of_continuity hγ0 hγ1 hIndep hIdent hMRV hSpec
      hC_meas ⟨r, hr_pos, hr_le⟩ hC_cont_G
    have h_den := tendsto_norm_bellmanSeries_div hγ0 hγ1 hIndep hIdent hMRV hSpec
    rw [← (h_B_props hC_meas ⟨r, hr_pos, hr_le⟩).1] at h_num
    rw [h_den_eq] at h_den
    have hc_real_pos : 0 < c_enn.toReal := ENNReal.toReal_pos hc_ne0 hc_lt_top.ne
    have hdiv := h_num.div h_den hc_real_pos.ne'
    rw [mul_div_cancel_left₀ _ hc_real_pos.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hMRV.isRegularlyVarying_norm.eventually_pos] with x hx_pos
    exact div_div_div_cancel_right₀ hx_pos.ne' _ _
  obtain ⟨hRV_G, hSpec_G⟩ :=
    exists_spectralMeasure_of_tendsto_limitMeasure P hG_ae hMRV.α_pos P_Θ_G hLim_G
  refine ⟨P_Θ_G, hP_Θ_G_prob, hRV_G, hSpec_G, ?_, fun B hB hBbdd ↦ ?_⟩
  · rw [h_den_eq, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hc_lt_top.ne hc_ge1
  · rw [h_den_eq]
    exact h_B_props hB hBbdd

/-- The infinite discounted Bellman return series `bellmanSeries γ RJ` is multivariate regularly
varying with the same index $\alpha > 0$ as the innovation $\mathbf{R}^{(0)}$. -/
theorem isMultivariateRegularlyVarying_bellmanSeries
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d : ℕ} [NeZero d] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {RJ : ℕ → Ω → (Fin d → ℝ) × (Fin d → Fin d)}
    (hIndep : iIndepFun RJ P) (hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P)
    {α : ℝ} (hMRV : IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) α) :
    IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (bellmanSeries γ RJ ω)) α := by
  obtain ⟨P_Θ, _, hSpec⟩ := hMRV.2.2
  obtain ⟨P_Θ_G, hP_Θ_G_prob, hRV_G, hSpec_G, _, _⟩ :=
    exists_spectralMeasure_bellmanSeries hγ0 hγ1 hIndep hIdent hMRV hSpec
  exact ⟨hMRV.α_pos, hRV_G, P_Θ_G, hP_Θ_G_prob, hSpec_G⟩

end BellmanSeries

end Papers.arxiv_2202_00081
