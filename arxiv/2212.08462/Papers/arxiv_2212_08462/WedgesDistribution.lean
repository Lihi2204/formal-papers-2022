module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Diego Garlaschelli, Rajat
   Subhra Hazra, Margherita Lalli, "Inhomogeneous random graphs with infinite-mean fitness
   variables", arXiv:2212.08462 (v3), https://arxiv.org/abs/2212.08462, DOI:
   https://doi.org/10.1017/jpr.2025.10037. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08462.DegreeDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Asymptotic Wedge Distribution (Theorem 2(ii))

This module formalizes the Case 1 discrepancy analysis (counterexamples and sharp repair) for
Theorem 2(ii) of Avena, Garlaschelli, Hazra, and Lalli (`arXiv:2212.08462`, v3) under the standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `theorem2_ii_repaired_tendstoInDistribution`: sharp repair showing convergence in distribution
  of $\mathbb{W}_n(i)$ at $\varepsilon_n = n^{-1/\alpha}$ to
  $\frac{1}{2} D_\infty(i)(D_\infty(i) - 1)$.
- `theorem2_ii_false_limit`: refutation of the paper's un-halved limit
  $\mathbb{W}_n(i) \overset{d}{\longrightarrow} D_\infty(i)(D_\infty(i) - 1)$ for all
  $\alpha \in (0, 1)$ and any vertex selector `i`.
- `theorem2_ii_repaired_tail`: sharp tail asymptotic
  $\mathbb{P}(\frac{1}{2} D_\infty(i)(D_\infty(i) - 1) > x) \sim
  \frac{\Gamma(1 - \alpha)}{\sqrt{2}} x^{-1/2}$ as $x \to +\infty$.
- `theorem2_ii_unrepaired_limit_tail`: confirmation that the un-halved limit variable
  $D_\infty(i)(D_\infty(i) - 1)$ has tail $\Gamma(1 - \alpha) x^{-1/2}$.
- `theorem2_ii_repaired_tail_ne_unrepaired`: refutation of the constant $\Gamma(1 - \alpha)$ for
  the true limiting wedge distribution $\frac{1}{2} D_\infty(i)(D_\infty(i) - 1)$.

## Source correspondence

- `RevisedversionOct2024.tex`: eq. (2.9) (`\label{Def W_i}`,
  `L364–367`), Theorem 2(ii) (`\label{Th 2}`, `L383–386`), and its proof in Section 5
  (`\label{Proof: Th 2}`, `L967–1005`).

## Formalization notes

In eq. (2.9) (`L365`), $\mathbb{W}_n(i) = \frac{1}{2} \sum_{j \ne i} \sum_{k \ne i, j} a_{ij}
a_{ik} = \frac{1}{2} D_n(i)(D_n(i) - 1)$. In Theorem 2(ii) (`L384–386`) and its proof (`L969`),
the factor $\frac{1}{2}$ was omitted, yielding the false limit $D_\infty(i)(D_\infty(i) - 1)$ and
the tail constant $\Gamma(1 - \alpha)$ in place of $\Gamma(1 - \alpha) / \sqrt{2}$.
-/

public section

namespace Papers.arxiv_2212_08462

open Filter MeasureTheory ProbabilityTheory Real SimpleGraph Set Asymptotics
open scoped Topology Finset ENNReal NNReal Nat

private lemma mixedPoissonDegreeMeasure_singleton_two_ne_zero {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) :
    mixedPoissonDegreeMeasure α {2} ≠ 0 := by
  have : IsProbabilityMeasure (paretoMeasure 1 α) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hα0
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  rw [mixedPoissonDegreeMeasure_def, TauCeti.Probability.mixedPoissonMeasure_singleton,
    lintegral_map (by fun_prop) (by fun_prop)]
  intro h0
  have hae : ∀ᵐ w ∂(paretoMeasure 1 α),
      ENNReal.ofReal (Real.exp (-((Real.toNNReal (c * w ^ α) : ℝ))) *
        (Real.toNNReal (c * w ^ α) : ℝ) ^ 2 / (2 ! : ℝ)) = 0 :=
    (lintegral_eq_zero_iff' (by fun_prop)).mp h0
  obtain ⟨w, hw1, hw0⟩ := (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 α |>.and hae).exists
  have hcw : 0 < c * w ^ α := mul_pos hc (Real.rpow_pos_of_pos (zero_lt_one.trans_le hw1) _)
  rw [Real.coe_toNNReal _ hcw.le, ENNReal.ofReal_eq_zero] at hw0
  have hpos : 0 < Real.exp (-(c * w ^ α)) * (c * w ^ α) ^ 2 / (2 ! : ℝ) := by positivity
  linarith

/-- Repaired convergence in distribution of vertex wedges $\mathbb{W}_n(i)$ at
$\varepsilon_n = n^{-1/\alpha}$: $\mathbb{W}_n(i) \overset{d}{\longrightarrow}
\frac{1}{2} D_\infty(i)(D_\infty(i) - 1)$. -/
theorem theorem2_ii_repaired_tendstoInDistribution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n : ℕ, 1 ≤ n → Fin n) :
    @TendstoInDistribution ℕ ℝ ℕ (fun n ↦ SimpleGraph (Fin n)) _ _ _ _ _
      (fun n (G : SimpleGraph (Fin n)) ↦
        if hn : 1 ≤ n then vertexWedges G (i n hn) else 0)
      atTop (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) / 2)
      (fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      (fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _)
      (mixedPoissonDegreeMeasure α)
      (isProbabilityMeasure_mixedPoissonDegreeMeasure hα0) := by
  have : ∀ n : ℕ, IsProbabilityMeasure (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) :=
    fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have : IsProbabilityMeasure (mixedPoissonDegreeMeasure α) :=
    isProbabilityMeasure_mixedPoissonDegreeMeasure hα0
  have hcomp := (theorem1_ii_tendstoInDistribution_real hα0 hα1 i).continuous_comp
    (g := fun x : ℝ ↦ x * (x - 1) / 2) (by fun_prop)
  refine hcomp.congr (fun n ↦ ae_of_all _ fun G ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [Function.comp_apply]
  split_ifs with hn
  · exact (vertexWedges_eq_degree G (i n hn)).symm
  · norm_num

/-- Refutation of the un-halved limit: $\mathbb{W}_n(i)$ does not converge in
distribution to $D_\infty(i)(D_\infty(i) - 1)$ for any $\alpha \in (0, 1)$ and any vertex selector
`i`. -/
theorem theorem2_ii_false_limit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (i : ∀ n : ℕ, 1 ≤ n → Fin n) :
    ¬ @TendstoInDistribution ℕ ℝ ℕ (fun n ↦ SimpleGraph (Fin n)) _ _ _ _ _
      (fun n G ↦ if hn : 1 ≤ n then vertexWedges G (i n hn) else 0)
      atTop (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1))
      (fun n ↦ inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α)))
      (fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _)
      (mixedPoissonDegreeMeasure α)
      (isProbabilityMeasure_mixedPoissonDegreeMeasure hα0) := by
  intro hfalse
  have : ∀ n : ℕ, IsProbabilityMeasure (inhomogeneousGraphMeasure n α ((n : ℝ) ^ (-1 / α))) :=
    fun n ↦ isProbabilityMeasure_inhomogeneousGraphMeasure n hα0 _
  have : IsProbabilityMeasure (mixedPoissonDegreeMeasure α) :=
    isProbabilityMeasure_mixedPoissonDegreeMeasure hα0
  have htrue := theorem2_ii_repaired_tendstoInDistribution hα0 hα1 i
  have hlaw : (mixedPoissonDegreeMeasure α).map (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) / 2) =
      (mixedPoissonDegreeMeasure α).map (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) :=
    tendstoInDistribution_unique _ htrue hfalse
  have h1 := congrArg (fun m : Measure ℝ ↦ m {1}) hlaw
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 1)] at h1
  have hpre_rep : (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1) / 2) ⁻¹' {1} = {2} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | rfl | hk3
      · norm_num at hk
      · norm_num at hk
      · rfl
      · have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
        nlinarith
    · rintro rfl; norm_num
  have hpre_unrep : (fun k : ℕ ↦ (k : ℝ) * ((k : ℝ) - 1)) ⁻¹' {1} = ∅ := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · norm_num
    · norm_num
    · have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      nlinarith
  rw [hpre_rep, hpre_unrep, measure_empty] at h1
  exact mixedPoissonDegreeMeasure_singleton_two_ne_zero hα0 hα1 h1

private lemma tendsto_mixedPoisson_prod_pred_tail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun y : ℝ ↦
      (mixedPoissonDegreeMeasure α).real {k : ℕ | y < (k : ℝ) * ((k : ℝ) - 1)} /
        (Real.Gamma (1 - α) * (Real.sqrt y)⁻¹))
      atTop (𝓝 1) := by
  let μ := mixedPoissonDegreeMeasure α
  have : IsProbabilityMeasure μ := isProbabilityMeasure_mixedPoissonDegreeMeasure hα0
  let c : ℝ := Real.Gamma (1 - α)
  have hc : 0 < c := Real.Gamma_pos_of_pos (by linarith)
  have hsqrt_lim : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨(max B 0) ^ 2, fun y hy ↦ by
      calc B ≤ max B 0 := le_max_left B 0
        _ = Real.sqrt (max B 0 ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
        _ ≤ Real.sqrt y := Real.sqrt_le_sqrt hy⟩
  have hsqrt1_lim : Tendsto (fun y : ℝ ↦ Real.sqrt y + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ by
      obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp hsqrt_lim B
      exact ⟨M, fun y hy ↦ (hM y hy).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hupper : Tendsto (fun y : ℝ ↦
      μ.real {k : ℕ | Real.sqrt y < (k : ℝ)} / (c * (Real.sqrt y)⁻¹)) atTop (𝓝 1) :=
    (theorem1_ii_tail hα0 hα1).comp hsqrt_lim
  have hratio : Tendsto (fun y : ℝ ↦ Real.sqrt y / (Real.sqrt y + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun y : ℝ ↦ (1 + (Real.sqrt y)⁻¹)⁻¹) atTop (𝓝 (1 + 0)⁻¹) :=
      (tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hsqrt_lim)).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    dsimp only; field_simp [hs]
  have hlower : Tendsto (fun y : ℝ ↦
      μ.real {k : ℕ | Real.sqrt y + 1 < (k : ℝ)} / (c * (Real.sqrt y)⁻¹)) atTop (𝓝 1) := by
    have hprod := ((theorem1_ii_tail hα0 hα1).comp hsqrt1_lim).mul hratio
    rw [mul_one] at hprod
    refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_)
    have hs : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
    have hs1 : Real.sqrt y + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_apply, μ, c]
    field_simp [hc.ne', hs, hs1]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hsub : {k : ℕ | Real.sqrt y + 1 < (k : ℝ)} ⊆ {k : ℕ | y < (k : ℝ) * ((k : ℝ) - 1)} := by
      intro k (hk : Real.sqrt y + 1 < (k : ℝ))
      have hs_pos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
      have hk1 : Real.sqrt y < (k : ℝ) - 1 := by linarith
      have hsq : y < ((k : ℝ) - 1) ^ 2 := by
        calc y = (Real.sqrt y) ^ 2 := (Real.sq_sqrt hy.le).symm
          _ < ((k : ℝ) - 1) ^ 2 := sq_lt_sq' (by linarith) hk1
      change y < (k : ℝ) * ((k : ℝ) - 1)
      nlinarith
    exact div_le_div_of_nonneg_right (measureReal_mono hsub) (by positivity)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hsub : {k : ℕ | y < (k : ℝ) * ((k : ℝ) - 1)} ⊆ {k : ℕ | Real.sqrt y < (k : ℝ)} := by
      intro k (hk : y < (k : ℝ) * ((k : ℝ) - 1))
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
      · exfalso; norm_num at hk; linarith
      · exfalso; norm_num at hk; linarith
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hsq : y < (k : ℝ) ^ 2 := by nlinarith
        exact (Real.sqrt_lt' hk_pos).mpr hsq
    exact div_le_div_of_nonneg_right (measureReal_mono hsub) (by positivity)

/-- Repaired tail asymptotic for the limiting wedge distribution:
$\mathbb{P}(\frac{1}{2} D_\infty(i)(D_\infty(i) - 1) > x) \sim
\frac{\Gamma(1 - \alpha)}{\sqrt{2}} x^{-1/2}$ as $x \to +\infty$. -/
theorem theorem2_ii_repaired_tail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun x : ℝ ↦
      (mixedPoissonDegreeMeasure α).real {k : ℕ | x < (k : ℝ) * ((k : ℝ) - 1) / 2} /
        ((Real.Gamma (1 - α) / Real.sqrt 2) * x ^ (-(1 / 2 : ℝ))))
      atTop (𝓝 1) := by
  have h2x : Tendsto (fun x : ℝ ↦ 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop zero_lt_two
  refine ((tendsto_mixedPoisson_prod_pred_tail hα0 hα1).comp h2x).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hset : {k : ℕ | 2 * x < (k : ℝ) * ((k : ℝ) - 1)} =
      {k : ℕ | x < (k : ℝ) * ((k : ℝ) - 1) / 2} := by
    ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hrpow : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  dsimp only [Function.comp_apply]
  rw [hset, hrpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
  ring_nf

/-- Confirmation that the un-halved limit variable $D_\infty(i)(D_\infty(i) - 1)$ satisfies the
tail asymptotic $\Gamma(1 - \alpha) x^{-1/2}$ as $x \to +\infty$. -/
theorem theorem2_ii_unrepaired_limit_tail {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (fun x : ℝ ↦ (mixedPoissonDegreeMeasure α).real {k : ℕ | x < (k : ℝ) * ((k : ℝ) - 1)})
      ~[atTop] (fun x : ℝ ↦ Real.Gamma (1 - α) * x ^ (-(1 / 2 : ℝ))) := by
  refine Asymptotics.isEquivalent_of_tendsto_one ?_
  refine (tendsto_mixedPoisson_prod_pred_tail hα0 hα1).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hrpow : x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
    rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]
  dsimp only [Pi.div_apply]; rw [hrpow]

/-- Refutation of the un-halved tail constant: the true limiting wedge distribution
$\frac{1}{2} D_\infty(i)(D_\infty(i) - 1)$ does not satisfy the tail asymptotic
$\Gamma(1 - \alpha) x^{-1/2}$. -/
theorem theorem2_ii_repaired_tail_ne_unrepaired {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ ((fun x : ℝ ↦
        (mixedPoissonDegreeMeasure α).real {k : ℕ | x < (k : ℝ) * ((k : ℝ) - 1) / 2})
      ~[atTop] (fun x : ℝ ↦ Real.Gamma (1 - α) * x ^ (-(1 / 2 : ℝ)))) := by
  intro hequiv
  have hc : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hne : ∀ᶠ x : ℝ in atTop, Real.Gamma (1 - α) * x ^ (-(1 / 2 : ℝ)) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact mul_ne_zero hc.ne' (Real.rpow_pos_of_pos hx _).ne'
  have h1 : Tendsto (fun x : ℝ ↦
      (mixedPoissonDegreeMeasure α).real {k : ℕ | x < (k : ℝ) * ((k : ℝ) - 1) / 2} /
        (Real.Gamma (1 - α) * x ^ (-(1 / 2 : ℝ)))) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hne).mp hequiv
  have h2 : Tendsto (fun x : ℝ ↦
      (mixedPoissonDegreeMeasure α).real {k : ℕ | x < (k : ℝ) * ((k : ℝ) - 1) / 2} /
        (Real.Gamma (1 - α) * x ^ (-(1 / 2 : ℝ)))) atTop (𝓝 (1 / Real.sqrt 2)) := by
    refine ((theorem2_ii_repaired_tail hα0 hα1).div_const (Real.sqrt 2)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
  have heq : (1 : ℝ) = 1 / Real.sqrt 2 := tendsto_nhds_unique h1 h2
  have hs2_eq : Real.sqrt 2 = 1 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2] at heq
    exact heq
  have hsq := congrArg (· ^ 2) hs2_eq
  rw [Real.sq_sqrt (by norm_num), one_pow] at hsq
  norm_num at hsq

end Papers.arxiv_2212_08462
