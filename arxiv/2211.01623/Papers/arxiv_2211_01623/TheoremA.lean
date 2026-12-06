module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Azimi, I. Akbarbaglu, M. Asadipour,
   "Convex-Cyclic Weighted Translations On Locally Compact Groups", arXiv:2211.01623,
   https://arxiv.org/abs/2211.01623. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import PaperLib.Dynamics.LinearDynamics.ConvexCyclicity
public import PaperLib.MeasureTheory.Group.WeightedTranslation
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2211_01623.Defs

import Mathlib.Analysis.Normed.Operator.Basic
import Papers.arxiv_2211_01623.Criteria
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Theorem A and Global $L^\infty$ Vacuity for Weighted Translations

This module formalizes Theorem 2.1 (Theorem A) of M. R. Azimi, I. Akbarbaglu, and M. Asadipour,
*Convex-Cyclic Weighted Translations On Locally Compact Groups* (`arXiv:2211.01623`), together with
a disproof of its literal global-$L^\infty$ hypothesis, the empty dual point spectrum property of
hypercyclic operators, local inverse power operators, and hypercyclicity under compact-restricted
weight decay, all formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2211_01623.theoremA_global_lInf_vacuous_gt_one`,
  `Papers.arxiv_2211_01623.theoremA_global_lInf_vacuous_eq_one`,
  `Papers.arxiv_2211_01623.theoremA_global_lInf_vacuous`: disproofs showing that for any nonzero
  right-invariant Borel measure $\vartheta$ on a topological group $G$ and any weight
  $w \in \Psi(G)$, no scalar $\beta \ge 1$ can satisfy the literal global-$L^\infty$ `liminf = 0`
  hypotheses of Theorem 2.1 (Theorem A).
- `Papers.arxiv_2211_01623.empty_dual_pointSpectrum_of_isHypercyclic`: every hypercyclic
  continuous linear operator on a complex normed space has empty dual point spectrum.
- `Papers.arxiv_2211_01623.localInvPowOp`,
  `Papers.arxiv_2211_01623.weightedTranslation_pow_localInvPowOp_eq`: localized right-inverse
  power operator for $T_{g, w}^n$ on $L^p(G, \vartheta)$.
- `Papers.arxiv_2211_01623.exists_subseq_hypercyclic_weightedTranslation_of_compactDecay`,
  `Papers.arxiv_2211_01623.hypercyclic_weightedTranslation_of_compactDecay`: subsequence and
  full hypercyclicity of $T_{g, u}$ under compact-restricted weight decay.
- `Papers.arxiv_2211_01623.theoremA_gt_one`,
  `Papers.arxiv_2211_01623.theoremA_eq_one`,
  `Papers.arxiv_2211_01623.theoremA`: convex-transitivity and convex-cyclicity of $T_{g, w}$
  on $L^p(G, \vartheta)$ ($1 \le p < \infty$) under the repaired compact-restricted weight-decay
  hypotheses for $\beta > 1$ and $\beta = 1$.

## Source correspondence

Corresponds to `main.tex` (Section 2, lines 301--414):

- Literal global-$L^\infty$ condition of Theorem 2.1 (Theorem A):
  `theoremA_global_lInf_vacuous_gt_one`, `theoremA_global_lInf_vacuous_eq_one`,
  `theoremA_global_lInf_vacuous`.
- Hypercyclicity and $\sigma_p(T^*) = \emptyset$ used in case (i):
  `empty_dual_pointSpectrum_of_isHypercyclic`,
  `exists_subseq_hypercyclic_weightedTranslation_of_compactDecay`,
  `hypercyclic_weightedTranslation_of_compactDecay`.
- Theorem 2.1 (Theorem A) case (i) ($\beta > 1$), case (ii) ($\beta = 1$), and combined statement:
  `theoremA_gt_one`, `theoremA_eq_one`, `theoremA`.

## Formalization Notes

- **Global-$L^\infty$ vacuity (`main.tex:301-318`)**: Omitting compact subset restriction
  $B_k \subseteq K$ makes the global-$L^\infty$ `liminf = 0` pair impossible for every $\beta \ge 1$
  and $w \in \Psi(G)$ (`theoremA_global_lInf_vacuous`), whereas the compact-restricted
  common-subsequence formulation holds (`theoremA_gt_one`, `theoremA_eq_one`, `theoremA`).
- **Sign error in case (ii) (`main.tex:375,410`)**: $S_k := k(I - T_{g, w}) S^k_{g, w}$ gives
  $P_k(T_{g, w}) S_k(f) \to -f$; the repair uses $S_k := -k(I - T_{g, w}) S^k_{g, w}$.
- **Subsequence extraction in case (i) (`main.tex:352-355`)**: For a hypercyclic vector
  $f_0$, $f_0 - T_{g, \beta^{-1} w}^k(f_0) \to 0$ along a subsequence $k_j$, giving
  $\Vert P_{\varphi(k_j)}(T_{g, w}) y\Vert_p \to 0$.
- **Aperiodicity and convex-transitivity (`main.tex:302,370`)**: Sufficiency holds for any
  $g : G$ without assuming $g \in \mathfrak{AP}(G)$, and yields both
  `Dynamics.IsConvexTransitive` and `Dynamics.IsConvexCyclic` as shown in the proof.
-/

public section

namespace Papers.arxiv_2211_01623

open Filter MeasureTheory Polynomial
open scoped ENNReal NNReal Topology

/-! ### 1. Literal Global-$L^\infty$ Vacuity Disproof -/

section GlobalLInfVacuity

private lemma forwardProduct_add {G : Type*} [Group G] (g : G) (w : G → ℝ) (a b : ℕ) (x : G) :
    forwardProduct g w (a + b) x =
      forwardProduct g w a x * forwardProduct g w b (x * (g ^ a)⁻¹) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, forwardProduct_succ, ih, forwardProduct_succ, mul_assoc]
    congr 1
    simp only [diracConv_apply]
    rw [add_comm a b, pow_add, mul_inv_rev, mul_assoc]

private lemma forwardProduct_mul_nat {G : Type*} [Group G] (g : G) (w : G → ℝ) (q k₁ : ℕ)
    (x : G) :
    forwardProduct g w (q * k₁) x =
      ∏ j ∈ Finset.range q, forwardProduct g w k₁ (x * (g ^ (j * k₁))⁻¹) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, forwardProduct_add, ih, Finset.prod_range_succ]

private lemma exists_lower_bounds_of_eLpNorm_inv_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) (w : PsiWeight G ϑ)
    {k₁ : ℕ} (hk₁ : 1 ≤ k₁) {α η : ℝ} (hα : 0 < α) (hη : 0 < η)
    (hle : eLpNorm (fun x : G ↦ (η * α ^ k₁) * (forwardProduct g w k₁ x)⁻¹) ∞ ϑ ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      (∀ᵐ x ∂ϑ, η * α ^ k₁ ≤ forwardProduct g w k₁ x) ∧
      (∀ᵐ x ∂ϑ, c₀ ≤ w x) := by
  have hm_inv : AEStronglyMeasurable
      (fun x : G ↦ (η * α ^ k₁) * (forwardProduct g w k₁ x)⁻¹) ϑ :=
    (aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable
      k₁).aemeasurable.inv.aestronglyMeasurable.const_mul _
  rw [eLpNorm_exponent_top hm_inv] at hle
  have hle_ae : ∀ᵐ x ∂ϑ, ‖(η * α ^ k₁) * (forwardProduct g w k₁ x)⁻¹‖ₑ ≤ 1 :=
    (ae_le_eLpNormEssSup (f := fun x : G ↦ (η * α ^ k₁) * (forwardProduct g w k₁ x)⁻¹)
      (μ := ϑ)).mono fun _ hx ↦ hx.trans hle
  have hfwd : ∀ᵐ x ∂ϑ, η * α ^ k₁ ≤ forwardProduct g w k₁ x := by
    filter_upwards [hle_ae] with x hx
    have hpos_num : 0 < η * α ^ k₁ := mul_pos hη (pow_pos hα k₁)
    have hpos_den : 0 < forwardProduct g w k₁ x := forwardProduct_pos g w.pos k₁ x
    have hpos_prod : 0 < (η * α ^ k₁) * (forwardProduct g w k₁ x)⁻¹ :=
      mul_pos hpos_num (inv_pos.mpr hpos_den)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos hpos_prod, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one, ← div_eq_mul_inv, div_le_one hpos_den] at hx
    exact hx
  obtain ⟨M, hM_pos, hM_le⟩ := w.exists_pos_le
  let c₀ : ℝ := (η * α ^ k₁) / M ^ (k₁ - 1)
  have hc₀_pos : 0 < c₀ := div_pos (mul_pos hη (pow_pos hα k₁)) (pow_pos hM_pos _)
  refine ⟨c₀, hc₀_pos, hfwd, ?_⟩
  filter_upwards [hfwd] with x hx
  have hk_eq : k₁ = (k₁ - 1) + 1 := (Nat.sub_add_cancel hk₁).symm
  have hprod_le : forwardProduct g w (k₁ - 1) (x * g⁻¹) ≤ M ^ (k₁ - 1) := by
    rw [forwardProduct_eq_prod_diracConv]
    calc
      ∏ i ∈ Finset.range (k₁ - 1), diracConv (w : G → ℝ) (g ^ i) (x * g⁻¹)
        ≤ ∏ _ ∈ Finset.range (k₁ - 1), M := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
          · rw [diracConv_apply]
            exact (w.pos _).le
          · rw [diracConv_apply]
            exact hM_le _
      _ = M ^ (k₁ - 1) := by simp
  have hstep : forwardProduct g w k₁ x = w x * forwardProduct g w (k₁ - 1) (x * g⁻¹) := by
    conv_lhs => rw [hk_eq]
    exact forwardProduct_succ' g w (k₁ - 1) x
  have hmul : η * α ^ k₁ ≤ w x * M ^ (k₁ - 1) := by
    calc
      η * α ^ k₁ ≤ forwardProduct g w k₁ x := hx
      _ = w x * forwardProduct g w (k₁ - 1) (x * g⁻¹) := hstep
      _ ≤ w x * M ^ (k₁ - 1) := mul_le_mul_of_nonneg_left hprod_le (w.pos x).le
  exact (div_le_iff₀ (pow_pos hM_pos _)).mpr hmul

private lemma ae_lower_bound_forwardProduct_of_step {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (g : G) (w : PsiWeight G ϑ)
    {k₁ : ℕ} {α η c₀ : ℝ} (hα : 0 < α) (hη : 0 < η) (hc₀ : 0 < c₀)
    (hfwd : ∀ᵐ x ∂ϑ, η * α ^ k₁ ≤ forwardProduct g w k₁ x)
    (hwc : ∀ᵐ x ∂ϑ, c₀ ≤ w x) (m : ℕ) :
    ∀ᵐ x ∂ϑ, η ^ (m / k₁) * α ^ (m / k₁ * k₁) * c₀ ^ (m % k₁) ≤ forwardProduct g w m x := by
  let q : ℕ := m / k₁
  let r : ℕ := m % k₁
  have hfwd_all : ∀ᵐ x ∂ϑ, ∀ j : ℕ, η * α ^ k₁ ≤ forwardProduct g w k₁ (x * (g ^ (j * k₁))⁻¹) :=
    ae_all_iff.mpr fun j ↦
      (measurePreserving_mul_right ϑ (g ^ (j * k₁))⁻¹).quasiMeasurePreserving.ae hfwd
  have hwc_all : ∀ᵐ x ∂ϑ, ∀ i : ℕ, c₀ ≤ w (x * (g ^ (q * k₁ + i))⁻¹) :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_mul_right ϑ (g ^ (q * k₁ + i))⁻¹).quasiMeasurePreserving.ae hwc
  filter_upwards [hfwd_all, hwc_all] with x hxj hxi
  have hm_eq : m = q * k₁ + r := (Nat.div_add_mod' m k₁).symm
  have hq_lb : (η * α ^ k₁) ^ q ≤ forwardProduct g w (q * k₁) x := by
    rw [forwardProduct_mul_nat]
    calc
      (η * α ^ k₁) ^ q = ∏ _ ∈ Finset.range q, (η * α ^ k₁) := by simp
      _ ≤ ∏ j ∈ Finset.range q, forwardProduct g w k₁ (x * (g ^ (j * k₁))⁻¹) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hη.le (pow_nonneg hα.le k₁))
          (fun j _ ↦ hxj j)
  have hr_lb : c₀ ^ r ≤ forwardProduct g w r (x * (g ^ (q * k₁))⁻¹) := by
    rw [forwardProduct_eq_prod_diracConv]
    calc
      c₀ ^ r = ∏ _ ∈ Finset.range r, c₀ := by simp
      _ ≤ ∏ i ∈ Finset.range r, diracConv (w : G → ℝ) (g ^ i) (x * (g ^ (q * k₁))⁻¹) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ hc₀.le) fun i _ ↦ ?_
        rw [diracConv_apply, show x * (g ^ (q * k₁))⁻¹ * (g ^ i)⁻¹ =
          x * (g ^ (q * k₁ + i))⁻¹ by rw [add_comm (q * k₁) i, pow_add, mul_inv_rev, mul_assoc]]
        exact hxi i
  have hcomb : (η * α ^ k₁) ^ q * c₀ ^ r ≤
      forwardProduct g w (q * k₁) x * forwardProduct g w r (x * (g ^ (q * k₁))⁻¹) :=
    mul_le_mul hq_lb hr_lb (pow_nonneg hc₀.le r)
      (forwardProduct_pos g w.pos (q * k₁) x).le
  rw [← forwardProduct_add, ← hm_eq, mul_pow, ← pow_mul, mul_comm k₁ q] at hcomb
  exact hcomb

private lemma ofReal_le_eLpNorm_top_of_ae_le {G : Type*} [MeasurableSpace G]
    (ϑ : Measure G) (hϑ : ϑ ≠ 0) {f : G → ℝ} (hf_meas : AEStronglyMeasurable f ϑ)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ᵐ x ∂ϑ, L ≤ f x) :
    ENNReal.ofReal L ≤ eLpNorm f ∞ ϑ := by
  have : (ae ϑ).NeBot := MeasureTheory.ae_neBot.mpr hϑ
  rw [eLpNorm_exponent_top hf_meas]
  have h1 : ∀ᵐ x ∂ϑ, ENNReal.ofReal L ≤ ‖f x‖ₑ := by
    filter_upwards [hf] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hL.trans hx)]
    exact ENNReal.ofReal_le_ofReal hx
  obtain ⟨x, hx1, hx2⟩ := (h1.and (ae_le_eLpNormEssSup (f := f) (μ := ϑ))).exists
  exact hx1.trans hx2

private lemma not_ennreal_liminf_eq_zero_of_eventually_ofReal_le {u : ℕ → ℝ≥0∞}
    {lower : ℕ → ℝ} (h_le : ∀ᶠ m : ℕ in atTop, ENNReal.ofReal (lower m) ≤ u m)
    (h_lim : Tendsto lower atTop atTop) :
    Filter.liminf u atTop ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (tendsto_subseq_zero_iff_ennreal_liminf_eq_zero u).mp h0
  have hev1 : ∀ᶠ k : ℕ in atTop, u (φ k) < 1 := hφ_lim.eventually (eventually_lt_nhds zero_lt_one)
  have hev2 : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (lower (φ k)) ≤ u (φ k) :=
    hφ_mono.tendsto_atTop.eventually h_le
  have hev3 : ∀ᶠ k : ℕ in atTop, 2 ≤ lower (φ k) :=
    (h_lim.comp hφ_mono.tendsto_atTop).eventually (eventually_ge_atTop 2)
  obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((hev1.and hev2).and hev3).exists
  have hlt : (2 : ℝ≥0∞) < 1 := by
    calc
      (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
      _ ≤ ENNReal.ofReal (lower (φ k)) := ENNReal.ofReal_le_ofReal hk3
      _ ≤ u (φ k) := hk2
      _ < 1 := hk1
  norm_num at hlt

private lemma nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => omega

/-- **Literal global-$L^\infty$ vacuity disproof ($\beta > 1$)**: on any topological group `G`
with a nonzero right-invariant Borel measure `ϑ` and weight `w : PsiWeight G ϑ`, no scalar
`β > 1` satisfies both literal global-$L^\infty$ `liminf = 0` conditions of Theorem A. -/
theorem theoremA_global_lInf_vacuous_gt_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (hϑ : ϑ ≠ 0)
    (g : G) (w : PsiWeight G ϑ) {β : ℝ} (hβ : 1 < β) :
    ¬ (Filter.liminf (fun k : ℕ ↦
          eLpNorm (fun x : G ↦ β⁻¹ ^ k * backwardProduct g w k x) ∞ ϑ) atTop = 0 ∧
        Filter.liminf (fun k : ℕ ↦
          eLpNorm (fun x : G ↦ β ^ k * (forwardProduct g w k x)⁻¹) ∞ ϑ) atTop = 0) := by
  rintro ⟨h1, h2⟩
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (tendsto_subseq_zero_iff_ennreal_liminf_eq_zero _).mp h2
  have hev_k : ∀ᶠ j : ℕ in atTop, 1 ≤ φ j :=
    hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
  have hev_n : ∀ᶠ j : ℕ in atTop,
      eLpNorm (fun x : G ↦ β ^ φ j * (forwardProduct g w (φ j) x)⁻¹) ∞ ϑ <
        ENNReal.ofReal (1 / 2) :=
    hφ_lim.eventually (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨j, hk₁, hlt⟩ := (hev_k.and hev_n).exists
  let k₁ : ℕ := φ j
  have hle1 : eLpNorm (fun x : G ↦ (2 * β ^ k₁) * (forwardProduct g w k₁ x)⁻¹) ∞ ϑ ≤ 1 := by
    have hsmul : (fun x : G ↦ (2 * β ^ k₁) * (forwardProduct g w k₁ x)⁻¹) =
        (2 : ℝ) • (fun x : G ↦ β ^ k₁ * (forwardProduct g w k₁ x)⁻¹) := by
      ext x; simp [mul_assoc]
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_of_nonneg (by norm_num)]
    calc
      ENNReal.ofReal 2 * eLpNorm (fun x : G ↦ β ^ k₁ * (forwardProduct g w k₁ x)⁻¹) ∞ ϑ
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (1 / 2) := mul_le_mul_right hlt.le _
      _ = 1 := by
        rw [← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  obtain ⟨c₀, hc₀_pos, hfwd, hwc⟩ :=
    exists_lower_bounds_of_eLpNorm_inv_le ϑ g w hk₁ hβ_pos (by norm_num : (0 : ℝ) < 2) hle1
  let δ : ℝ := min (c₀ * β⁻¹) 1
  have hδ_pos : 0 < δ := lt_min (mul_pos hc₀_pos (inv_pos.mpr hβ_pos)) zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_c : δ ≤ c₀ * β⁻¹ := min_le_left _ _
  have h_le : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal ((2 : ℝ) ^ (m / k₁) * δ ^ k₁) ≤
        eLpNorm (fun x : G ↦ β⁻¹ ^ m * backwardProduct g w m x) ∞ ϑ := by
    refine Eventually.of_forall fun m ↦ ?_
    have hsmul : (fun x : G ↦ β⁻¹ ^ m * backwardProduct g w m x) =
        (β⁻¹ ^ m) • backwardProduct g w m := rfl
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_of_nonneg (pow_nonneg (inv_nonneg.mpr hβ_pos.le) m),
      eLpNorm_top_backwardProduct_eq_forwardProduct]
    have hlow := ae_lower_bound_forwardProduct_of_step ϑ g w hβ_pos
      (by norm_num : (0 : ℝ) < 2) hc₀_pos hfwd hwc m
    have heLp := ofReal_le_eLpNorm_top_of_ae_le ϑ hϑ
      (aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable m)
      (by positivity) hlow
    have hmul_le := mul_le_mul_right heLp (ENNReal.ofReal (β⁻¹ ^ m))
    rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hβ_pos.le) m)] at hmul_le
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmul_le
    have hm_eq : m = m / k₁ * k₁ + m % k₁ := (Nat.div_add_mod' m k₁).symm
    have hpow_m : β⁻¹ ^ m = β⁻¹ ^ (m / k₁ * k₁) * β⁻¹ ^ (m % k₁) := by
      conv_lhs => rw [hm_eq, pow_add]
    have hcancel : β⁻¹ ^ (m / k₁ * k₁) * β ^ (m / k₁ * k₁) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hβ_pos.ne', one_pow]
    have hr_le : m % k₁ ≤ k₁ := (Nat.mod_lt m hk₁).le
    have hδ_r : δ ^ k₁ ≤ (c₀ * β⁻¹) ^ (m % k₁) :=
      (pow_le_pow_of_le_one hδ_pos.le hδ_le_one hr_le).trans
        (pow_le_pow_left₀ hδ_pos.le hδ_le_c _)
    calc
      (2 : ℝ) ^ (m / k₁) * δ ^ k₁ ≤ (2 : ℝ) ^ (m / k₁) * (c₀ * β⁻¹) ^ (m % k₁) :=
        mul_le_mul_of_nonneg_left hδ_r (by positivity)
      _ = β⁻¹ ^ m * ((2 : ℝ) ^ (m / k₁) * β ^ (m / k₁ * k₁) * c₀ ^ (m % k₁)) := by
        rw [hpow_m, mul_pow]
        calc
          (2 : ℝ) ^ (m / k₁) * (c₀ ^ (m % k₁) * β⁻¹ ^ (m % k₁))
            = (2 : ℝ) ^ (m / k₁) * (β⁻¹ ^ (m / k₁ * k₁) * β ^ (m / k₁ * k₁)) *
                (c₀ ^ (m % k₁) * β⁻¹ ^ (m % k₁)) := by rw [hcancel, mul_one]
          _ = β⁻¹ ^ (m / k₁ * k₁) * β⁻¹ ^ (m % k₁) *
                ((2 : ℝ) ^ (m / k₁) * β ^ (m / k₁ * k₁) * c₀ ^ (m % k₁)) := by ring
  have hdiv_tendsto : Tendsto (fun m : ℕ ↦ m / k₁) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * k₁, fun m hm ↦ (Nat.le_div_iff_mul_le hk₁).mpr hm⟩
  have h_lim : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m / k₁) * δ ^ k₁) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      hdiv_tendsto).atTop_mul_const (pow_pos hδ_pos k₁)
  exact not_ennreal_liminf_eq_zero_of_eventually_ofReal_le h_le h_lim h1

/-- **Literal global-$L^\infty$ vacuity disproof ($\beta = 1$)**: on any topological group `G`
with a nonzero right-invariant Borel measure `ϑ` and weight `w : PsiWeight G ϑ`, the pair of
literal global-$L^\infty$ `liminf = 0` conditions for $\beta = 1$ in Theorem A is impossible. -/
theorem theoremA_global_lInf_vacuous_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (hϑ : ϑ ≠ 0)
    (g : G) (w : PsiWeight G ϑ) :
    ¬ (Filter.liminf (fun k : ℕ ↦
          eLpNorm (fun x : G ↦ (k : ℝ)⁻¹ * backwardProduct g w k x) ∞ ϑ) atTop = 0 ∧
        Filter.liminf (fun k : ℕ ↦
          eLpNorm (fun x : G ↦ (k : ℝ) * (forwardProduct g w k x)⁻¹) ∞ ϑ) atTop = 0) := by
  rintro ⟨h1, h2⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (tendsto_subseq_zero_iff_ennreal_liminf_eq_zero _).mp h2
  have hev_k : ∀ᶠ j : ℕ in atTop, 2 ≤ φ j :=
    hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 2)
  have hev_n : ∀ᶠ j : ℕ in atTop,
      eLpNorm (fun x : G ↦ (φ j : ℝ) * (forwardProduct g w (φ j) x)⁻¹) ∞ ϑ < 1 :=
    hφ_lim.eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨j, hk₂, hlt⟩ := (hev_k.and hev_n).exists
  let k₁ : ℕ := φ j
  have hk₁ : 1 ≤ k₁ := le_trans (by norm_num) hk₂
  have hk₁_gt : (1 : ℝ) < k₁ := by exact_mod_cast hk₂
  have hle1 : eLpNorm (fun x : G ↦ ((k₁ : ℝ) * (1 : ℝ) ^ k₁) *
      (forwardProduct g w k₁ x)⁻¹) ∞ ϑ ≤ 1 := by
    simpa only [one_pow, mul_one] using hlt.le
  obtain ⟨c₀, hc₀_pos, hfwd, hwc⟩ :=
    exists_lower_bounds_of_eLpNorm_inv_le ϑ g w hk₁ zero_lt_one (zero_lt_one.trans hk₁_gt) hle1
  let δ : ℝ := min c₀ 1
  have hδ_pos : 0 < δ := lt_min hc₀_pos zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right _ _
  have hδ_le_c : δ ≤ c₀ := min_le_left _ _
  have h_le : ∀ᶠ m : ℕ in atTop,
      ENNReal.ofReal (((m / k₁ + 1 : ℕ) * k₁ : ℝ)⁻¹ * (2 : ℝ) ^ (m / k₁) * δ ^ k₁) ≤
        eLpNorm (fun x : G ↦ (m : ℝ)⁻¹ * backwardProduct g w m x) ∞ ϑ := by
    rw [eventually_atTop]
    refine ⟨k₁, fun m hm ↦ ?_⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (hk₁.trans hm)
    have hsmul : (fun x : G ↦ (m : ℝ)⁻¹ * backwardProduct g w m x) =
        (m : ℝ)⁻¹ • backwardProduct g w m := rfl
    rw [hsmul, eLpNorm_const_smul, Real.eNorm_of_nonneg (inv_nonneg.mpr hm_pos.le),
      eLpNorm_top_backwardProduct_eq_forwardProduct]
    have hlow := ae_lower_bound_forwardProduct_of_step ϑ g w zero_lt_one
      (zero_lt_one.trans hk₁_gt) hc₀_pos hfwd hwc m
    have heLp := ofReal_le_eLpNorm_top_of_ae_le ϑ hϑ
      (aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable m)
      (by positivity) hlow
    have hmul_le := mul_le_mul_right heLp (ENNReal.ofReal (m : ℝ)⁻¹)
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le)] at hmul_le
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmul_le
    have hm_lt : (m : ℝ) ≤ ((m / k₁ + 1 : ℕ) * k₁ : ℝ) := by
      have hm_nat : m < (m / k₁ + 1) * k₁ := by
        rw [Nat.add_mul, one_mul]
        have := Nat.div_add_mod' m k₁
        have := Nat.mod_lt m hk₁
        omega
      exact_mod_cast hm_nat.le
    have hinv_le : ((m / k₁ + 1 : ℕ) * k₁ : ℝ)⁻¹ ≤ (m : ℝ)⁻¹ :=
      inv_anti₀ hm_pos hm_lt
    have hk_two : (2 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk₂
    have h2_le : (2 : ℝ) ^ (m / k₁) ≤ (k₁ : ℝ) ^ (m / k₁) :=
      pow_le_pow_left₀ (by norm_num) hk_two _
    have hr_le : m % k₁ ≤ k₁ := (Nat.mod_lt m hk₁).le
    have hδ_r : δ ^ k₁ ≤ c₀ ^ (m % k₁) :=
      (pow_le_pow_of_le_one hδ_pos.le hδ_le_one hr_le).trans
        (pow_le_pow_left₀ hδ_pos.le hδ_le_c _)
    calc
      ((m / k₁ + 1 : ℕ) * k₁ : ℝ)⁻¹ * (2 : ℝ) ^ (m / k₁) * δ ^ k₁
        ≤ (m : ℝ)⁻¹ * (k₁ : ℝ) ^ (m / k₁) * c₀ ^ (m % k₁) :=
          mul_le_mul (mul_le_mul hinv_le h2_le (by positivity) (by positivity))
            hδ_r (by positivity) (by positivity)
      _ = (m : ℝ)⁻¹ * ((k₁ : ℝ) ^ (m / k₁) * (1 : ℝ) ^ (m / k₁ * k₁) * c₀ ^ (m % k₁)) := by
          rw [one_pow, mul_one, mul_assoc]
  have hdiv_tendsto : Tendsto (fun m : ℕ ↦ m / k₁) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * k₁, fun m hm ↦ (Nat.le_div_iff_mul_le hk₁).mpr hm⟩
  have hq_lim : Tendsto (fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ q) atTop atTop := by
    have h_half : Tendsto (fun q : ℕ ↦ (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2)) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun q hq ↦ by omega⟩)).const_mul_atTop
        (by norm_num)
    refine tendsto_atTop_mono (fun q ↦ ?_) h_half
    have hq_nat : q + 1 ≤ 2 * (q / 2 + 1) := by omega
    have hpow_le : q / 2 + 1 ≤ 2 ^ (q / 2) := nat_add_one_le_two_pow (q / 2)
    have hden_le : ((q + 1 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ (q / 2) := by
      have : q + 1 ≤ 2 * 2 ^ (q / 2) := hq_nat.trans (Nat.mul_le_mul_left 2 hpow_le)
      exact_mod_cast this
    have hpow_split : (2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (q / 2) ≤ (2 : ℝ) ^ q := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_pos : (0 : ℝ) < (q + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos q)
    calc
      (1 / 2 : ℝ) * (2 : ℝ) ^ (q / 2)
        = (2 * (2 : ℝ) ^ (q / 2))⁻¹ * ((2 : ℝ) ^ (q / 2) * (2 : ℝ) ^ (q / 2)) := by
          field_simp
      _ ≤ ((q + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ q :=
        mul_le_mul (inv_anti₀ hq_pos hden_le) hpow_split (by positivity) (by positivity)
  have h_lim : Tendsto
      (fun m : ℕ ↦ ((m / k₁ + 1 : ℕ) * k₁ : ℝ)⁻¹ * (2 : ℝ) ^ (m / k₁) * δ ^ k₁)
      atTop atTop := by
    have h_rew : (fun m : ℕ ↦ ((m / k₁ + 1 : ℕ) * k₁ : ℝ)⁻¹ * (2 : ℝ) ^ (m / k₁) * δ ^ k₁) =
        fun m : ℕ ↦ (((m / k₁ + 1 : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ (m / k₁)) *
          ((k₁ : ℝ)⁻¹ * δ ^ k₁) := by
      ext m; rw [mul_inv]; ring
    rw [h_rew]
    exact (hq_lim.comp hdiv_tendsto).atTop_mul_const
      (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hk₁)) (pow_pos hδ_pos k₁))
  exact not_ennreal_liminf_eq_zero_of_eventually_ofReal_le h_le h_lim h1

/-- **Literal global-$L^\infty$ vacuity disproof**: on any topological group `G` with a nonzero
right-invariant Borel measure `ϑ` and weight `w : PsiWeight G ϑ`, there is no `β ≥ 1` satisfying
the literal global-$L^\infty$ `liminf = 0` hypotheses of Theorem A. -/
theorem theoremA_global_lInf_vacuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (hϑ : ϑ ≠ 0)
    (g : G) (w : PsiWeight G ϑ) :
    ¬ ∃ β : ℝ, 1 ≤ β ∧
      ((1 < β ∧
          Filter.liminf (fun k : ℕ ↦
            eLpNorm (fun x : G ↦ β⁻¹ ^ k * backwardProduct g w k x) ∞ ϑ) atTop = 0 ∧
          Filter.liminf (fun k : ℕ ↦
            eLpNorm (fun x : G ↦ β ^ k * (forwardProduct g w k x)⁻¹) ∞ ϑ) atTop = 0) ∨
       (β = 1 ∧
          Filter.liminf (fun k : ℕ ↦
            eLpNorm (fun x : G ↦ (k : ℝ)⁻¹ * backwardProduct g w k x) ∞ ϑ) atTop = 0 ∧
          Filter.liminf (fun k : ℕ ↦
            eLpNorm (fun x : G ↦ (k : ℝ) * (forwardProduct g w k x)⁻¹) ∞ ϑ) atTop = 0)) := by
  rintro ⟨β, _, ⟨hβ, hcond⟩ | ⟨rfl, hcond⟩⟩
  · exact theoremA_global_lInf_vacuous_gt_one ϑ hϑ g w hβ hcond
  · exact theoremA_global_lInf_vacuous_eq_one ϑ hϑ g w hcond

end GlobalLInfVacuity

/-! ### 2. Empty Dual Point Spectrum, Local Inverse Powers, and Hypercyclicity -/

section HypercyclicityAndDualSpectrum

private lemma not_dense_range_pow_mul (μ c : ℂ) : ¬ Dense (Set.range fun n : ℕ ↦ μ ^ n * c) := by
  intro hd
  by_cases hμ : ‖μ‖ ≤ 1
  · let z : ℂ := ((‖c‖ + 1 : ℝ) : ℂ)
    obtain ⟨_, hmem, ⟨n, rfl⟩⟩ := Metric.dense_iff.mp hd z (1 / 2) (by norm_num)
    rw [Metric.mem_ball, dist_comm] at hmem
    have hbd : ‖μ ^ n * c‖ ≤ ‖c‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg c) (pow_le_one₀ (norm_nonneg μ) hμ)
    have htri : 1 ≤ ‖z‖ - ‖μ ^ n * c‖ := by
      have hz : ‖z‖ = ‖c‖ + 1 := by
        dsimp [z]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hsub : ‖z‖ - ‖μ ^ n * c‖ ≤ dist z (μ ^ n * c) := by
      rw [Complex.dist_eq]
      exact norm_sub_norm_le z (μ ^ n * c)
    linarith
  · push Not at hμ
    by_cases hc : c = 0
    · obtain ⟨_, hmem, ⟨n, rfl⟩⟩ := Metric.dense_iff.mp hd (1 : ℂ) (1 / 2) (by norm_num)
      have hn : dist (μ ^ n * c) (1 : ℂ) < 1 / 2 := Metric.mem_ball.mp hmem
      simp [hc] at hn
      norm_num at hn
    · have h_tendsto : Tendsto (fun n : ℕ ↦ ‖μ‖ ^ n * ‖c‖) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hμ).atTop_mul_const (norm_pos_iff.mpr hc)
      obtain ⟨N, hN⟩ := (h_tendsto.eventually (eventually_ge_atTop 1)).exists_forall_of_atTop
      let s : Finset ℂ := (Finset.range N).image fun n : ℕ ↦ μ ^ n * c
      let U : Set ℂ := Metric.ball (0 : ℂ) 1 \ (s : Set ℂ)
      have hU_open : IsOpen U := Metric.isOpen_ball.sdiff s.finite_toSet.isClosed
      have hball_inf : (Metric.ball (0 : ℂ) 1).Infinite := by
        have hinj : Function.Injective (fun r : Set.Ioo (0 : ℝ) 1 ↦ (r.1 : ℂ)) :=
          fun a b h ↦ Subtype.ext (Complex.ofReal_injective h)
        have himg : Set.range (fun r : Set.Ioo (0 : ℝ) 1 ↦ (r.1 : ℂ)) ⊆ Metric.ball (0 : ℂ) 1 := by
          rintro _ ⟨⟨r, hr0, hr1⟩, rfl⟩
          rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          exact hr1
        have : Infinite (Set.Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
        exact (Set.infinite_range_of_injective hinj).mono himg
      have hU_ne : U.Nonempty := (hball_inf.sdiff s.finite_toSet).nonempty
      obtain ⟨_, ⟨hx_ball, hx_s⟩, ⟨n, rfl⟩⟩ := hd.inter_open_nonempty U hU_open hU_ne
      by_cases hnN : n < N
      · exact hx_s (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hnN, rfl⟩))
      · have hge : 1 ≤ ‖μ ^ n * c‖ := by
          rw [norm_mul, norm_pow]
          exact hN n (Nat.le_of_not_lt hnN)
        rw [Metric.mem_ball, dist_zero_right] at hx_ball
        linarith

/-- **Empty dual point spectrum for hypercyclic operators**: if `T : X →L[ℂ] X` is hypercyclic on
a complex normed space `X`, then `μ • id - T^*` is injective for every `μ : ℂ`. -/
theorem empty_dual_pointSpectrum_of_isHypercyclic {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {T : X →L[ℂ] X} (hT : Dynamics.IsHypercyclic T) (μ : ℂ) :
    Function.Injective
      (μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
        (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)) := by
  let L : StrongDual ℂ X →L[ℂ] StrongDual ℂ X :=
    μ • ContinuousLinearMap.id ℂ (StrongDual ℂ X) -
      (ContinuousLinearMap.precomp ℂ T : StrongDual ℂ X →L[ℂ] StrongDual ℂ X)
  rw [injective_iff_map_eq_zero]
  intro Λ hΛ
  by_contra hΛ_ne
  obtain ⟨y₀, hy₀⟩ := DFunLike.ne_iff.mp hΛ_ne
  have hΛT : ∀ x : X, Λ (T x) = μ * Λ x := by
    intro x
    have hx := DFunLike.congr_fun hΛ x
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.precomp_apply, ContinuousLinearMap.comp_apply, zero_apply,
      smul_eq_mul, sub_eq_zero] at hx
    exact hx.symm
  have hΛpow : ∀ (x : X) (n : ℕ), Λ ((T ^ n) x) = μ ^ n * Λ x := by
    intro x n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, hΛT, ih, pow_succ', mul_assoc]
  obtain ⟨x₀, hx₀⟩ := Dynamics.isHypercyclic_iff.mp hT
  rw [Dynamics.isHypercyclicVector_iff] at hx₀
  have hdense_im : Dense (Set.range fun n : ℕ ↦ μ ^ n * Λ x₀) := by
    rw [Metric.dense_iff]
    intro z ε hε
    let y : X := (z * (Λ y₀)⁻¹) • y₀
    have hy : Λ y = z := by
      rw [Λ.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hy₀, mul_one]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp Λ.continuous.continuousAt ε hε
    obtain ⟨_, hmem, ⟨n, rfl⟩⟩ := Metric.dense_iff.mp hx₀ y δ hδ_pos
    have hn : dist ((T ^ n) x₀) y < δ := Metric.mem_ball.mp hmem
    refine ⟨μ ^ n * Λ x₀, ?_, ⟨n, rfl⟩⟩
    rw [Metric.mem_ball, ← hΛpow x₀ n, ← hy]
    exact hδ hn
  exact not_dense_range_pow_mul μ (Λ x₀) hdense_im

/-- Local right-inverse power operator for `weightedTranslation ϑ p g w ^ n` supported on a
measurable set `B` where `(forwardProduct g w n)⁻¹` is essentially bounded. -/
@[expose, nolint defsWithUnderscore]
noncomputable def localInvPowOp {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) (n : ℕ) {B : Set G} (hB : MeasurableSet B)
    (hub : eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ ≠ ∞) :
    Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ :=
  (MeasureTheory.rightTranslateLp ϑ p (g⁻¹ ^ n)).toLinearIsometry.toContinuousLinearMap.comp
    (MeasureTheory.mulRealWeightLp ϑ p
      (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹)
      ((aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable
        n).aemeasurable.inv.aestronglyMeasurable.indicator hB)
      hub)

/-- Definitional characterization of `localInvPowOp`. -/
lemma localInvPowOp_def {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (ϑ : Measure G) [ϑ.IsMulRightInvariant]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : G) (w : PsiWeight G ϑ) (n : ℕ)
    {B : Set G} (hB : MeasurableSet B)
    (hub : eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ ≠ ∞) :
    localInvPowOp ϑ p g w n hB hub =
      (MeasureTheory.rightTranslateLp ϑ p (g⁻¹ ^ n)).toLinearIsometry.toContinuousLinearMap.comp
        (MeasureTheory.mulRealWeightLp ϑ p
          (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹)
          ((aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable
            n).aemeasurable.inv.aestronglyMeasurable.indicator hB)
          hub) :=
  rfl

/-- Operator norm bound for `localInvPowOp`. -/
theorem norm_localInvPowOp_le {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (ϑ : Measure G) [ϑ.IsMulRightInvariant]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (g : G) (w : PsiWeight G ϑ) (n : ℕ)
    {B : Set G} (hB : MeasurableSet B)
    (hub : eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ ≠ ∞) :
    ‖localInvPowOp ϑ p g w n hB hub‖ ≤
      (eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ).toReal := by
  rw [localInvPowOp_def]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 :
      ‖(MeasureTheory.rightTranslateLp ϑ p (g⁻¹ ^ n)).toLinearIsometry.toContinuousLinearMap‖ ≤
        1 :=
    (MeasureTheory.rightTranslateLp ϑ p (g⁻¹ ^ n)).toLinearIsometry.norm_toContinuousLinearMap_le
  have h2 := MeasureTheory.norm_mulRealWeightLp_le ϑ p
    (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹)
    ((aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable
      n).aemeasurable.inv.aestronglyMeasurable.indicator hB)
    hub
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Pointwise norm bound for `localInvPowOp`. -/
theorem norm_localInvPowOp_apply_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) (n : ℕ) {B : Set G} (hB : MeasurableSet B)
    (hub : eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ ≠ ∞)
    (z : Lp ℂ p ϑ) :
    ‖localInvPowOp ϑ p g w n hB hub z‖ ≤
      (eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ).toReal * ‖z‖ :=
  (ContinuousLinearMap.le_opNorm _ z).trans
    (mul_le_mul_of_nonneg_right (norm_localInvPowOp_le ϑ p g w n hB hub) (norm_nonneg z))

/-- Right-inverse cancellation: `(weightedTranslation ϑ p g w ^ n) (localInvPowOp ... z) = z`
whenever `z` vanishes `ϑ`-almost everywhere outside `B`. -/
theorem weightedTranslation_pow_localInvPowOp_eq {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : G) (w : PsiWeight G ϑ) (n : ℕ) {B : Set G} (hB : MeasurableSet B)
    (hub : eLpNorm (B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹) ∞ ϑ ≠ ∞)
    {z : Lp ℂ p ϑ} (hz : ∀ᵐ x ∂ϑ, x ∉ B → (z : G → ℂ) x = 0) :
    (weightedTranslation ϑ p g w ^ n) (localInvPowOp ϑ p g w n hB hub z) = z := by
  let u : G → ℝ := B.indicator fun x : G ↦ (forwardProduct g w n x)⁻¹
  let hum : AEStronglyMeasurable u ϑ :=
    (aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable
      n).aemeasurable.inv.aestronglyMeasurable.indicator hB
  let h : Lp ℂ p ϑ := MeasureTheory.mulRealWeightLp ϑ p u hum hub z
  have hlhs : localInvPowOp ϑ p g w n hB hub z = MeasureTheory.rightTranslateLp ϑ p (g⁻¹ ^ n) h :=
    rfl
  rw [hlhs]
  refine Lp.ext ?_
  have h1 := weightedTranslation_pow_ae_eq ϑ p g w n
    (MeasureTheory.rightTranslateLp ϑ p (g⁻¹ ^ n) h)
  have h2 := (measurePreserving_mul_right ϑ (g ^ n)⁻¹).quasiMeasurePreserving.ae_eq_comp
    (MeasureTheory.rightTranslateLp_ae_eq ϑ p (g⁻¹ ^ n) h)
  have h3 : ((h : Lp ℂ p ϑ) : G → ℂ) =ᵐ[ϑ] fun x : G ↦ (u x : ℂ) * (z : G → ℂ) x :=
    MeasureTheory.mulWeightLp_ae_eq ϑ p (fun x : G ↦ (u x : ℂ)) _ _ z
  filter_upwards [h1, h2, h3, hz] with x hx1 hx2 hx3 hzx
  rw [hx1, diracConv_apply]
  dsimp only [Function.comp_apply] at hx2
  rw [hx2, MeasureTheory.rightTranslateFun_apply, inv_pow, inv_inv, mul_assoc, inv_mul_cancel,
    mul_one, hx3]
  by_cases hxB : x ∈ B
  · dsimp [u]
    rw [Set.indicator_of_mem hxB, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (forwardProduct_pos g w.pos n x).ne', Complex.ofReal_one, one_mul]
  · simp [hzx hxB]

private lemma dense_setOf_dense_range_of_dense_tendsto_zero {X : Type*}
    [AddCommGroup X] [TopologicalSpace X] [ContinuousAdd X]
    [SecondCountableTopology X] [BaireSpace X]
    (F : ℕ → X →+ X) (hF_cont : ∀ k : ℕ, Continuous (F k))
    {D : Set X} (hD : Dense D)
    (hF0 : ∀ y ∈ D, Tendsto (fun k : ℕ ↦ F k y) atTop (nhds 0))
    (hR : ∀ z ∈ D, ∃ R : ℕ → X, Tendsto R atTop (nhds 0) ∧ ∀ᶠ k : ℕ in atTop, F k (R k) = z) :
    Dense {f₀ : X | Dense (Set.range fun k : ℕ ↦ F k f₀)} := by
  let Bas := {U : Set X | U ∈ TopologicalSpace.countableBasis X ∧ U.Nonempty}
  have hBas_count : Bas.Countable :=
    (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have : Countable Bas := hBas_count.to_subtype
  have heq : {f₀ : X | Dense (Set.range fun k : ℕ ↦ F k f₀)} =
      ⋂ b : Bas, ⋃ k : ℕ, ⇑(F k) ⁻¹' b.1 := by
    ext f₀
    rw [Set.mem_ofPred_eq, (TopologicalSpace.isBasis_countableBasis X).dense_iff, Set.mem_iInter]
    exact ⟨fun hf ⟨U, hU, hUne⟩ ↦ by
        obtain ⟨_, hmem, k, rfl⟩ := hf U hU hUne
        exact Set.mem_iUnion.mpr ⟨k, hmem⟩,
      fun hf U hU hUne ↦ by
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hf ⟨U, hU, hUne⟩)
        exact ⟨F k f₀, hk, k, rfl⟩⟩
  rw [heq]
  refine dense_of_mem_residual (countable_iInter_mem.mpr fun b ↦ ?_)
  refine residual_of_dense_open
    (isOpen_iUnion fun k ↦ ((TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1).preimage
      (hF_cont k))
    ((TopologicalSpace.isBasis_countableBasis X).dense_iff.mpr fun U hU hUne ↦ ?_)
  have hU_open : IsOpen U := (TopologicalSpace.isBasis_countableBasis X).isOpen hU
  have hb_open : IsOpen b.1 := (TopologicalSpace.isBasis_countableBasis X).isOpen b.2.1
  obtain ⟨y, hyU, hyD⟩ := hD.inter_open_nonempty U hU_open hUne
  obtain ⟨z, hzb, hzD⟩ := hD.inter_open_nonempty b.1 hb_open b.2.2
  obtain ⟨R, hR0, hFR⟩ := hR z hzD
  have hlimU : Tendsto (fun k : ℕ ↦ y + R k) atTop (nhds y) := by
    simpa only [add_zero] using tendsto_const_nhds.add hR0
  have hlimV : Tendsto (fun k : ℕ ↦ F k (y + R k)) atTop (nhds z) := by
    have hsum : Tendsto (fun k : ℕ ↦ F k y + F k (R k)) atTop (nhds z) := by
      have hFz : Tendsto (fun k : ℕ ↦ F k (R k)) atTop (nhds z) :=
        tendsto_const_nhds.congr' (hFR.mono fun _ h ↦ h.symm)
      simpa only [zero_add] using (hF0 y hyD).add hFz
    exact hsum.congr fun k ↦ (map_add (F k) y (R k)).symm
  obtain ⟨k, hkU, hkb⟩ :=
    ((hlimU.eventually (hU_open.mem_nhds hyU)).and (hlimV.eventually (hb_open.mem_nhds hzb))).exists
  exact ⟨y + R k, hkU, Set.mem_iUnion.mpr ⟨k, hkb⟩⟩

/-- **Subsequence and full hypercyclicity under compact-restricted decay**: if `u : PsiWeight G ϑ`
satisfies the compact-restricted weight-decay hypothesis for `u`, then
`A := weightedTranslation ϑ p g u` admits a strictly increasing subsequence `φ`, a countable dense
set `D ⊆ Lp ℂ p ϑ` on which `A ^ (φ k) → 0` and local right-inverse approximations `R_z k → 0`
hold, a dense set of `φ`-hypercyclic vectors, and `Dynamics.IsHypercyclic A`. -/
theorem exists_subseq_hypercyclic_weightedTranslation_of_compactDecay {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] [ϑ.Regular] [SigmaFinite ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : G) (u : PsiWeight G ϑ)
    (hK : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (backwardProduct g u (n k))) ∞ ϑ)
          atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ (forwardProduct g u (n k) x)⁻¹)) ∞ ϑ)
          atTop (nhds 0)) :
    ∃ (φ : ℕ → ℕ) (D : Set (Lp ℂ p ϑ)),
      StrictMono φ ∧ D.Countable ∧ Dense D ∧
      (∀ y ∈ D, Tendsto (fun k : ℕ ↦ (weightedTranslation ϑ p g u ^ φ k) y) atTop (nhds 0)) ∧
      (∀ z ∈ D, ∃ R : ℕ → Lp ℂ p ϑ,
        Tendsto R atTop (nhds 0) ∧
        ∀ᶠ k : ℕ in atTop, (weightedTranslation ϑ p g u ^ φ k) (R k) = z) ∧
      Dense {f₀ : Lp ℂ p ϑ | Dense (Set.range fun k : ℕ ↦ (weightedTranslation ϑ p g u ^ φ k) f₀)} ∧
      Dynamics.IsHypercyclic (weightedTranslation ϑ p g u) := by
  have hp_fact : Fact (p ≠ ∞) := ⟨hp⟩
  let u₁ : ℕ → G → ℝ := fun n ↦ backwardProduct g u n
  let u₂ : ℕ → G → ℝ := fun n x ↦ (forwardProduct g u n x)⁻¹
  have hu₁ : ∀ n : ℕ, AEStronglyMeasurable (u₁ n) ϑ := fun n ↦
    aestronglyMeasurable_backwardProduct ϑ g u.aestronglyMeasurable n
  have hu₂ : ∀ n : ℕ, AEStronglyMeasurable (u₂ n) ϑ := fun n ↦
    (aestronglyMeasurable_forwardProduct ϑ g u.aestronglyMeasurable
      n).aemeasurable.inv.aestronglyMeasurable
  obtain ⟨φ, D, hφ_mono, hD_count, hD_dense, hD_prop⟩ :=
    exists_seq_dense_compactSupport_tendsto ϑ p hp hu₁ hu₂ hK
  let A := weightedTranslation ϑ p g u
  have hAy : ∀ y ∈ D, Tendsto (fun k : ℕ ↦ (A ^ φ k) y) atTop (nhds 0) := by
    intro y hy
    obtain ⟨_, B, _, hB_prop, _, hy_B, hy_u1, _⟩ := hD_prop y hy
    have hnorm_le : ∀ᶠ k : ℕ in atTop,
        ‖(A ^ φ k) y‖ ≤ (eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ).toReal * ‖y‖ := by
      have hev_fin : ∀ᶠ k : ℕ in atTop,
          eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ < 1 :=
        hy_u1.eventually (eventually_lt_nhds zero_lt_one)
      refine hev_fin.mono fun k hk_lt ↦ ?_
      have hne_top : eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ ≠ ∞ :=
        (hk_lt.trans ENNReal.one_lt_top).ne
      let v : G → ℂ := fun x : G ↦ (((B k).indicator (u₁ (φ k)) x : ℝ) : ℂ)
      have hv_meas : AEStronglyMeasurable v ϑ :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable ((hu₁ (φ k)).indicator (hB_prop k).2)
      have hv_norm : eLpNorm v ∞ ϑ = eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ :=
        MeasureTheory.eLpNorm_ofReal_eq ϑ ∞ _ ((hu₁ (φ k)).indicator (hB_prop k).2)
      have hcomp_ae : (((A ^ φ k) y : Lp ℂ p ϑ) : G → ℂ) =ᵐ[ϑ]
          fun x : G ↦ v (x * (g ^ φ k)⁻¹) * (y : G → ℂ) (x * (g ^ φ k)⁻¹) := by
        have h1 := weightedTranslation_pow_ae_eq ϑ p g u (φ k) y
        have h2 := (measurePreserving_mul_right ϑ (g ^ φ k)⁻¹).quasiMeasurePreserving.ae (hy_B k)
        filter_upwards [h1, h2] with x hx1 hx2
        rw [hx1, diracConv_apply]
        by_cases hxB : x * (g ^ φ k)⁻¹ ∈ B k
        · have hback :
              backwardProduct g u (φ k) (x * (g ^ φ k)⁻¹) = forwardProduct g u (φ k) x := by
            have := congrFun (diracConv_pow_backwardProduct g (u : G → ℝ) (φ k)) x
            rwa [diracConv_apply] at this
          simp only [v, u₁, Set.indicator_of_mem hxB, hback]
        · simp [hx2 hxB]
      have hle_eLp : eLpNorm (((A ^ φ k) y : Lp ℂ p ϑ) : G → ℂ) p ϑ ≤
          eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ * eLpNorm (y : G → ℂ) p ϑ := by
        rw [eLpNorm_congr_ae hcomp_ae]
        have htr : eLpNorm (fun x : G ↦ v (x * (g ^ φ k)⁻¹) * (y : G → ℂ) (x * (g ^ φ k)⁻¹)) p ϑ =
            eLpNorm (fun z : G ↦ v z * (y : G → ℂ) z) p ϑ :=
          eLpNorm_comp_measurePreserving (hv_meas.mul (Lp.aestronglyMeasurable y))
            (measurePreserving_mul_right ϑ (g ^ φ k)⁻¹)
        rw [htr, ← hv_norm]
        exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hv_meas
      rw [Lp.norm_def, Lp.norm_def]
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hne_top (Lp.eLpNorm_ne_top y)) hle_eLp
      rwa [ENNReal.toReal_mul] at hreal
    have hlim_rhs : Tendsto
        (fun k : ℕ ↦ (eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ).toReal * ‖y‖)
        atTop (nhds 0) := by
      have htoReal : Tendsto (fun k : ℕ ↦ (eLpNorm ((B k).indicator (u₁ (φ k))) ∞ ϑ).toReal)
          atTop (nhds 0) := by
        rw [← ENNReal.toReal_zero]
        exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hy_u1
      simpa only [zero_mul] using htoReal.mul_const ‖y‖
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le
  have hAR : ∀ z ∈ D, ∃ R : ℕ → Lp ℂ p ϑ,
      Tendsto R atTop (nhds 0) ∧ ∀ᶠ k : ℕ in atTop, (A ^ φ k) (R k) = z := by
    intro z hz
    obtain ⟨_, B, _, hB_prop, _, hz_B, _, hz_u2⟩ := hD_prop z hz
    let R : ℕ → Lp ℂ p ϑ := fun k ↦
      if h : eLpNorm ((B k).indicator (u₂ (φ k))) ∞ ϑ ≠ ∞ then
        localInvPowOp ϑ p g u (φ k) (hB_prop k).2 h z
      else 0
    have hev_fin : ∀ᶠ k : ℕ in atTop, eLpNorm ((B k).indicator (u₂ (φ k))) ∞ ϑ ≠ ∞ :=
      (hz_u2.eventually (eventually_lt_nhds zero_lt_one)).mono fun _ h ↦
        (h.trans ENNReal.one_lt_top).ne
    refine ⟨R, ?_, ?_⟩
    · have hnorm_le : ∀ᶠ k : ℕ in atTop,
          ‖R k‖ ≤ (eLpNorm ((B k).indicator (u₂ (φ k))) ∞ ϑ).toReal * ‖z‖ := by
        refine hev_fin.mono fun k hk ↦ ?_
        dsimp [R]
        rw [dite_eq_left hk]
        exact norm_localInvPowOp_apply_le ϑ p g u (φ k) (hB_prop k).2 hk z
      have hlim_rhs : Tendsto
          (fun k : ℕ ↦ (eLpNorm ((B k).indicator (u₂ (φ k))) ∞ ϑ).toReal * ‖z‖)
          atTop (nhds 0) := by
        have htoReal : Tendsto (fun k : ℕ ↦ (eLpNorm ((B k).indicator (u₂ (φ k))) ∞ ϑ).toReal)
            atTop (nhds 0) := by
          rw [← ENNReal.toReal_zero]
          exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hz_u2
        simpa only [zero_mul] using htoReal.mul_const ‖z‖
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_le
    · refine hev_fin.mono fun k hk ↦ ?_
      dsimp [R]
      rw [dite_eq_left hk]
      exact weightedTranslation_pow_localInvPowOp_eq ϑ p g u (φ k) (hB_prop k).2 hk (hz_B k)
  have hHφ_dense :
      Dense {f₀ : Lp ℂ p ϑ | Dense (Set.range fun k : ℕ ↦ (A ^ φ k) f₀)} :=
    dense_setOf_dense_range_of_dense_tendsto_zero
      (fun k : ℕ ↦ (A ^ φ k).toAddMonoidHom)
      (fun k : ℕ ↦ (A ^ φ k).continuous) hD_dense hAy hAR
  have hA_hyp : Dynamics.IsHypercyclic A := by
    obtain ⟨f₀, hf₀⟩ := hHφ_dense.nonempty
    rw [Set.mem_ofPred_eq] at hf₀
    rw [Dynamics.isHypercyclic_iff]
    refine ⟨f₀, Dynamics.isHypercyclicVector_iff.mpr ?_⟩
    refine hf₀.mono ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨φ k, rfl⟩
  exact ⟨φ, D, hφ_mono, hD_count, hD_dense, hAy, hAR, hHφ_dense, hA_hyp⟩

/-- **Hypercyclicity under compact-restricted decay**: if `u : PsiWeight G ϑ` satisfies the
compact-restricted weight-decay hypothesis for `u`, then `weightedTranslation ϑ p g u` is
hypercyclic on `Lp ℂ p ϑ` ($1 \le p < \infty$). -/
theorem hypercyclic_weightedTranslation_of_compactDecay {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] [ϑ.Regular] [SigmaFinite ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : G) (u : PsiWeight G ϑ)
    (hK : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (backwardProduct g u (n k))) ∞ ϑ)
          atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ (forwardProduct g u (n k) x)⁻¹)) ∞ ϑ)
          atTop (nhds 0)) :
    Dynamics.IsHypercyclic (weightedTranslation ϑ p g u) :=
  let ⟨_, _, _, _, _, _, _, _, h⟩ :=
    exists_subseq_hypercyclic_weightedTranslation_of_compactDecay ϑ p hp g u hK
  h

end HypercyclicityAndDualSpectrum

/-! ### 3. Theorem A (Compact-Restricted Cases $\beta > 1$ and $\beta = 1$) -/

section TheoremA

private lemma backwardProduct_smul_const {G : Type*} [Group G] (g : G) (c : ℝ) (w : G → ℝ)
    (n : ℕ) (x : G) :
    backwardProduct g (fun y ↦ c * w y) n x = c ^ n * backwardProduct g w n x := by
  simp only [backwardProduct_eq_prod_diracConv, diracConv_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right]

private lemma forwardProduct_smul_const {G : Type*} [Group G] (g : G) (c : ℝ) (w : G → ℝ)
    (n : ℕ) (x : G) :
    forwardProduct g (fun y ↦ c * w y) n x = c ^ n * forwardProduct g w n x := by
  simp only [forwardProduct_eq_prod_diracConv, diracConv_apply, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_range]

private lemma denseRange_smul_of_ne_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {M : X →L[ℂ] X} (hM : DenseRange M) {c : ℂ} (hc : c ≠ 0) :
    DenseRange (c • M) := by
  have hsurj : Function.Surjective (fun x : X ↦ c • x) := fun y ↦
    ⟨c⁻¹ • y, by dsimp; rw [smul_smul, mul_inv_cancel₀ hc, one_smul]⟩
  exact hsurj.denseRange.comp hM (continuous_const_smul c)

private lemma exists_strictMono_subseq_tendsto_of_dense_range {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [Nontrivial X]
    {F : ℕ → X} (hF : Dense (Set.range F)) (x : X) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ 1 ≤ k 0 ∧ Tendsto (fun j : ℕ ↦ F (k j)) atTop (nhds x) := by
  classical
  have : PerfectSpace X := perfectSpace_of_module ℂ X
  have hstep : ∀ (N : ℕ) (ε : ℝ), 0 < ε → ∃ k : ℕ, N < k ∧ dist (F k) x < ε := by
    intro N ε hε
    let s : Finset X := (Finset.range (N + 1)).image F
    let U : Set X := Metric.ball x ε \ (s : Set X)
    have hU_open : IsOpen U := Metric.isOpen_ball.sdiff s.finite_toSet.isClosed
    have hU_ne : U.Nonempty := by
      have hball : (Metric.ball x ε).Infinite := by
        obtain ⟨v, hv⟩ := exists_ne (0 : X)
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hinj : Function.Injective (fun r : Set.Ioo (0 : ℝ) ε ↦ x + (r.1 * ‖v‖⁻¹) • v) := by
          intro a b h
          have h1 : (a.1 * ‖v‖⁻¹) • v = (b.1 * ‖v‖⁻¹) • v := by
            have := congrArg (· - x) h
            simpa only [add_sub_cancel_left] using this
          have h2 : a.1 * ‖v‖⁻¹ = b.1 * ‖v‖⁻¹ := smul_left_injective ℝ hv h1
          exact Subtype.ext (mul_right_cancel₀ (inv_ne_zero hv_pos.ne') h2)
        have himg : Set.range (fun r : Set.Ioo (0 : ℝ) ε ↦ x + (r.1 * ‖v‖⁻¹) • v) ⊆
            Metric.ball x ε := by
          rintro _ ⟨⟨r, hr0, hr1⟩, rfl⟩
          rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg (by positivity),
            mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
          exact hr1
        have : Infinite (Set.Ioo (0 : ℝ) ε) := (Set.Ioo_infinite hε).to_subtype
        exact (Set.infinite_range_of_injective hinj).mono himg
      exact (hball.sdiff s.finite_toSet).nonempty
    obtain ⟨_, ⟨hxU, hxs⟩, ⟨k, rfl⟩⟩ := hF.inter_open_nonempty U hU_open hU_ne
    refine ⟨k, ?_, hxU⟩
    by_contra hle
    exact hxs (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)), rfl⟩))
  let k : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 1 zero_lt_one))
    (fun j prev ↦ Classical.choose (hstep prev (1 / (j + 2 : ℝ)) (by positivity)))
  have hk_zero : k 0 = Classical.choose (hstep 0 1 zero_lt_one) := rfl
  have hk_succ : ∀ j : ℕ,
      k (j + 1) = Classical.choose (hstep (k j) (1 / (j + 2 : ℝ)) (by positivity)) := fun _ ↦ rfl
  have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hk_succ j]
    exact (Classical.choose_spec (hstep (k j) (1 / (j + 2 : ℝ)) (by positivity))).1
  have hk0 : 1 ≤ k 0 := by
    rw [hk_zero]
    exact (Classical.choose_spec (hstep 0 1 zero_lt_one)).1
  have hdist : ∀ j : ℕ, dist (F (k j)) x < 1 / (j + 1 : ℝ) := fun j ↦ by
    cases j with
    | zero =>
      rw [hk_zero]
      simpa using (Classical.choose_spec (hstep 0 1 zero_lt_one)).2
    | succ j =>
      rw [hk_succ j]
      simpa [add_assoc, one_add_one_eq_two] using
        (Classical.choose_spec (hstep (k j) (1 / (j + 2 : ℝ)) (by positivity))).2
  refine ⟨k, hk_mono, hk0, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun j hj ↦ (hdist j).trans_le ?_⟩
  have hinv : 1 / (j + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
  exact hinv.trans hN.le

/-- **Theorem A, case $\beta > 1$**: under the compact-restricted weight-decay hypothesis for
$\beta > 1$, the weighted translation operator `weightedTranslation ϑ p g w` on `Lp ℂ p ϑ`
($1 \le p < \infty$) is both convex-transitive and convex-cyclic. -/
theorem theoremA_gt_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] [ϑ.Regular] [SigmaFinite ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : G) (w : PsiWeight G ϑ)
    {β : ℝ} (hβ : 1 < β)
    (hK : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ β⁻¹ ^ (n k) * backwardProduct g w (n k) x)) ∞ ϑ)
          atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ β ^ (n k) * (forwardProduct g w (n k) x)⁻¹)) ∞ ϑ)
          atTop (nhds 0)) :
    Dynamics.IsConvexTransitive (weightedTranslation ϑ p g w) ∧
      Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w) := by
  have hp_fact : Fact (p ≠ ∞) := ⟨hp⟩
  have hβ_pos : 0 < β := zero_lt_one.trans hβ
  let T := weightedTranslation ϑ p g w
  let u : PsiWeight G ϑ := w.smul_pos (inv_pos.mpr hβ_pos)
  let A := weightedTranslation ϑ p g u
  have hA_eq : A = (β⁻¹ : ℂ) • T := by
    dsimp [A, T]
    simpa only [Complex.ofReal_inv] using
      weightedTranslation_smul_weight ϑ p g w (inv_pos.mpr hβ_pos)
  have hT_eq : T = (β : ℂ) • A := by
    rw [hA_eq, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hβ_pos.ne'), one_smul]
  have hT_pow : ∀ m : ℕ, T ^ m = ((β ^ m : ℝ) : ℂ) • (A ^ m) := by
    intro m
    rw [hT_eq, smul_pow, ← Complex.ofReal_pow]
  have hKu : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦ eLpNorm ((B k).indicator (backwardProduct g u (n k))) ∞ ϑ)
          atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ (forwardProduct g u (n k) x)⁻¹)) ∞ ϑ)
          atTop (nhds 0) := by
    intro K hK_comp hK_pos
    obtain ⟨n, B, hn_mono, hB_sub, hB_meas, hB_u1, hB_u2⟩ := hK K hK_comp hK_pos
    refine ⟨n, B, hn_mono, hB_sub, hB_meas, ?_, ?_⟩
    · have heq : (fun k : ℕ ↦ eLpNorm ((B k).indicator (backwardProduct g u (n k))) ∞ ϑ) =
          fun k : ℕ ↦ eLpNorm ((B k).indicator
            (fun x : G ↦ β⁻¹ ^ (n k) * backwardProduct g w (n k) x)) ∞ ϑ := by
        ext k
        congr 2
        ext x
        dsimp [u]
        rw [PsiWeight.smul_pos_def, backwardProduct_smul_const]
      rw [heq]
      exact hB_u1
    · have heq : (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ (forwardProduct g u (n k) x)⁻¹)) ∞ ϑ) =
          fun k : ℕ ↦ eLpNorm ((B k).indicator
            (fun x : G ↦ β ^ (n k) * (forwardProduct g w (n k) x)⁻¹)) ∞ ϑ := by
        ext k
        congr 2
        ext x
        dsimp [u]
        rw [PsiWeight.smul_pos_def, forwardProduct_smul_const, mul_inv_rev, inv_pow, inv_inv,
          mul_comm]
      rw [heq]
      exact hB_u2
  obtain ⟨φ, D, hφ_mono, _, hD_dense, _, hAR, hHφ_dense, hA_hyp⟩ :=
    exists_subseq_hypercyclic_weightedTranslation_of_compactDecay ϑ p hp g u hKu
  have hspec := empty_dual_pointSpectrum_of_isHypercyclic hA_hyp
  have h1A_dense : DenseRange ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - A) := by
    have hQ : (Polynomial.C (1 : ℂ) - Polynomial.X : ℂ[X]) ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    have haeval : Polynomial.aeval A (Polynomial.C (1 : ℂ) - Polynomial.X) = 1 - A := by
      simp [map_sub]
    have h := Dynamics.denseRange_aeval_of_empty_dual_pointSpectrum hspec hQ
    rwa [haeval] at h
  have hβT_eq : (β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T = (β : ℂ) • (1 - A) := by
    rw [smul_sub, hT_eq]
  have hβT_dense : DenseRange ((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) := by
    rw [hβT_eq]
    exact denseRange_smul_of_ne_zero h1A_dense (Complex.ofReal_ne_zero.mpr hβ_pos.ne')
  let Hφ : Set (Lp ℂ p ϑ) := {f₀ : Lp ℂ p ϑ | Dense (Set.range fun k : ℕ ↦ (A ^ φ k) f₀)}
  let Y : Set (Lp ℂ p ϑ) := ((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) '' Hφ
  have hY_dense : Dense Y := by
    rw [Metric.dense_iff]
    intro w ε hε
    obtain ⟨_, hv_ball, ⟨v, rfl⟩⟩ := Metric.dense_iff.mp hβT_dense w ε hε
    have hU_open : IsOpen (((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) ⁻¹' Metric.ball w ε) :=
      Metric.isOpen_ball.preimage ((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T).continuous
    have hU_ne : (((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) ⁻¹' Metric.ball w ε).Nonempty :=
      ⟨v, hv_ball⟩
    obtain ⟨f₀, hf₀U, hf₀H⟩ := hHφ_dense.inter_open_nonempty _ hU_open hU_ne
    exact ⟨((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) f₀, hf₀U, f₀, hf₀H, rfl⟩
  refine convexTransitive_criterion T hY_dense hD_dense ?_
  rintro y ⟨f₀, hf₀, rfl⟩ z hz
  obtain ⟨R, hR0, hARz⟩ := hAR z hz
  by_cases hnt : Nontrivial (Lp ℂ p ϑ)
  · obtain ⟨k, hk_mono, hk0, hk_lim⟩ :=
      exists_strictMono_subseq_tendsto_of_dense_range hf₀ f₀
    let P : ℕ → ℝ[X] := fun j ↦ Dynamics.geomConvexPoly β (φ (k j))
    let S : ℕ → Lp ℂ p ϑ → Lp ℂ p ϑ := fun j _ ↦
      ((-((β ^ φ (k j) - 1) / (β - 1)) * β⁻¹ ^ φ (k j) : ℝ) : ℂ) •
        (((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) (R (k j)))
    have hm_ge : ∀ j : ℕ, 1 ≤ φ (k j) := fun j ↦
      (hk0.trans (hk_mono.monotone (Nat.zero_le j))).trans (StrictMono.id_le hφ_mono (k j))
    have hm_tendsto : Tendsto (fun j : ℕ ↦ φ (k j)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hk_mono.tendsto_atTop
    have hP : ∀ j : ℕ, Dynamics.IsConvexPolynomial (P j) := fun j ↦
      Dynamics.isConvexPolynomial_geomConvexPoly hβ (hm_ge j)
    refine ⟨P, S, hP, ?_, ?_, ?_⟩
    · have heq : (fun j : ℕ ↦
          Dynamics.evalRealPoly (P j) T (((β : ℂ) • 1 - T) f₀)) =
          fun j : ℕ ↦ ((((β - 1) * β ^ φ (k j) / (β ^ φ (k j) - 1) : ℝ) : ℂ)) •
            (f₀ - (A ^ φ (k j)) f₀) := by
        funext j
        have hmul := DFunLike.congr_fun
          (Dynamics.evalRealPoly_geomConvexPoly_mul_sub β (φ (k j)) T) f₀
        rw [mul_apply_eq_comp] at hmul
        change Dynamics.evalRealPoly (P j) T (((β : ℂ) • 1 - T) f₀) = _ at hmul
        rw [hmul, smul_apply, sub_apply, smul_apply, one_apply_eq_self, hT_pow,
          smul_apply, Complex.coe_algebraMap, ← smul_sub, smul_smul, ← Complex.ofReal_mul]
        congr 2
        ring
      rw [heq]
      have hsc_lim : Tendsto
          (fun j : ℕ ↦ ((β - 1) * β ^ φ (k j) / (β ^ φ (k j) - 1) : ℝ))
          atTop (nhds (β - 1)) := by
        have hinv_lim : Tendsto (fun j : ℕ ↦ β⁻¹ ^ φ (k j)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ_pos.le)
            (inv_lt_one_of_one_lt₀ hβ)).comp hm_tendsto
        have hden_lim : Tendsto (fun j : ℕ ↦ (1 : ℝ) - β⁻¹ ^ φ (k j)) atTop (nhds (1 - 0)) :=
          tendsto_const_nhds.sub hinv_lim
        have hdiv_lim : Tendsto (fun j : ℕ ↦ (β - 1) / (1 - β⁻¹ ^ φ (k j)))
            atTop (nhds ((β - 1) / (1 - 0))) :=
          tendsto_const_nhds.div hden_lim (by norm_num)
        rw [sub_zero, div_one] at hdiv_lim
        refine hdiv_lim.congr' (Eventually.of_forall fun j ↦ ?_)
        have hpow_ne : β ^ φ (k j) ≠ 0 := (pow_pos hβ_pos _).ne'
        rw [inv_pow]
        field_simp [hpow_ne]
      have hvec_lim : Tendsto (fun j : ℕ ↦ f₀ - (A ^ φ (k j)) f₀) atTop (nhds 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := f₀)).sub hk_lim
      rw [← smul_zero ((β - 1 : ℝ) : ℂ)]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hsc_lim).smul hvec_lim
    · have hR_sub : Tendsto (fun j : ℕ ↦ R (k j)) atTop (nhds 0) :=
        hR0.comp hk_mono.tendsto_atTop
      have hsc_lim : Tendsto
          (fun j : ℕ ↦ -((β ^ φ (k j) - 1) / (β - 1)) * β⁻¹ ^ φ (k j))
          atTop (nhds (-(β - 1)⁻¹)) := by
        have hinv_lim : Tendsto (fun j : ℕ ↦ β⁻¹ ^ φ (k j)) atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβ_pos.le)
            (inv_lt_one_of_one_lt₀ hβ)).comp hm_tendsto
        have hlim : Tendsto (fun j : ℕ ↦ -(1 - β⁻¹ ^ φ (k j)) / (β - 1))
            atTop (nhds (-(1 - 0) / (β - 1))) :=
          ((tendsto_const_nhds.sub hinv_lim).neg).div_const _
        rw [sub_zero, neg_div, one_div] at hlim
        refine hlim.congr' (Eventually.of_forall fun j ↦ ?_)
        have hpow_ne : β ^ φ (k j) ≠ 0 := (pow_pos hβ_pos _).ne'
        rw [inv_pow]
        field_simp [hpow_ne]
        rw [mul_right_comm, ← mul_pow, mul_one_div_cancel hβ_pos.ne', one_pow, one_mul]
      have hvec_lim : Tendsto
          (fun j : ℕ ↦ ((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) (R (k j)))
          atTop (nhds 0) := by
        have hcomp : Tendsto
            (⇑((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) ∘ fun j : ℕ ↦ R (k j))
            atTop (nhds 0) := by
          simpa only [map_zero] using
            ((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T).continuous.continuousAt.tendsto.comp
              hR_sub
        exact hcomp
      rw [← smul_zero ((-(β - 1)⁻¹ : ℝ) : ℂ)]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hsc_lim).smul hvec_lim
    · have heq : (fun j : ℕ ↦ Dynamics.evalRealPoly (P j) T (S j z)) =
          fun j : ℕ ↦ (A ^ φ (k j)) (R (k j)) - R (k j) := by
        funext j
        have hm := hm_ge j
        have hnum_ne : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
        have hden_ne : β ^ φ (k j) - 1 ≠ 0 := (sub_pos.mpr (one_lt_pow₀ hβ (by omega))).ne'
        have hpow_ne : β ^ φ (k j) ≠ 0 := (pow_pos hβ_pos _).ne'
        change Dynamics.evalRealPoly (P j) T
          (((-((β ^ φ (k j) - 1) / (β - 1)) * β⁻¹ ^ φ (k j) : ℝ) : ℂ) •
            (((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) (R (k j)))) = _
        rw [map_smul]
        have hmul := DFunLike.congr_fun
          (Dynamics.evalRealPoly_geomConvexPoly_mul_sub β (φ (k j)) T) (R (k j))
        rw [mul_apply_eq_comp] at hmul
        change Dynamics.evalRealPoly (P j) T
          (((β : ℂ) • (1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) (R (k j))) = _ at hmul
        rw [hmul, smul_apply, sub_apply, smul_apply, one_apply_eq_self, hT_pow,
          smul_apply, Complex.coe_algebraMap, smul_smul, ← Complex.ofReal_mul]
        have hcoeff : (-((β ^ φ (k j) - 1) / (β - 1)) * β⁻¹ ^ φ (k j)) *
            ((β - 1) / (β ^ φ (k j) - 1)) = -(β⁻¹ ^ φ (k j)) := by
          field_simp [hnum_ne, hden_ne]
        rw [hcoeff, Complex.ofReal_neg, neg_smul, smul_sub, neg_sub, smul_smul, smul_smul,
          inv_pow, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpow_ne),
          one_smul, one_smul]
      rw [heq]
      have h1 : Tendsto (fun j : ℕ ↦ (A ^ φ (k j)) (R (k j))) atTop (nhds z) :=
        tendsto_const_nhds.congr' ((hk_mono.tendsto_atTop.eventually hARz).mono fun _ h ↦ h.symm)
      have h2 : Tendsto (fun j : ℕ ↦ R (k j)) atTop (nhds 0) :=
        hR0.comp hk_mono.tendsto_atTop
      simpa only [sub_zero] using h1.sub h2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    refine ⟨fun _ ↦ Dynamics.geomConvexPoly β 1, fun _ _ ↦ 0,
      fun _ ↦ Dynamics.isConvexPolynomial_geomConvexPoly hβ le_rfl, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _
    · exact tendsto_const_nhds.congr fun _ ↦ Subsingleton.elim _ _

/-- **Theorem A, case $\beta = 1$**: under the compact-restricted weight-decay hypothesis for
$\beta = 1$, the weighted translation operator `weightedTranslation ϑ p g w` on `Lp ℂ p ϑ`
($1 \le p < \infty$) is both convex-transitive and convex-cyclic. -/
theorem theoremA_eq_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] [ϑ.Regular] [SigmaFinite ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : G) (w : PsiWeight G ϑ)
    (hK : ∀ K : Set G, IsCompact K → 0 < ϑ K →
      ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
        StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
        Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ (n k : ℝ)⁻¹ * backwardProduct g w (n k) x)) ∞ ϑ)
          atTop (nhds 0) ∧
        Tendsto (fun k : ℕ ↦
          eLpNorm ((B k).indicator (fun x : G ↦ (n k : ℝ) * (forwardProduct g w (n k) x)⁻¹)) ∞ ϑ)
          atTop (nhds 0)) :
    Dynamics.IsConvexTransitive (weightedTranslation ϑ p g w) ∧
      Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w) := by
  have hp_fact : Fact (p ≠ ∞) := ⟨hp⟩
  let u₁ : ℕ → G → ℝ := fun n x ↦ (n : ℝ)⁻¹ * backwardProduct g w n x
  let u₂ : ℕ → G → ℝ := fun n x ↦ (n : ℝ) * (forwardProduct g w n x)⁻¹
  have hu₁ : ∀ n : ℕ, AEStronglyMeasurable (u₁ n) ϑ := fun n ↦
    (aestronglyMeasurable_backwardProduct ϑ g w.aestronglyMeasurable n).const_mul (n : ℝ)⁻¹
  have hu₂ : ∀ n : ℕ, AEStronglyMeasurable (u₂ n) ϑ := fun n ↦
    (aestronglyMeasurable_forwardProduct ϑ g w.aestronglyMeasurable
      n).aemeasurable.inv.aestronglyMeasurable.const_mul (n : ℝ)
  obtain ⟨φ, D, hφ_mono, _, hD_dense, hD_prop⟩ :=
    exists_seq_dense_compactSupport_tendsto ϑ p hp hu₁ hu₂ hK
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_ge : ∀ k : ℕ, 1 ≤ ψ k := fun k ↦
    (Nat.succ_pos k).trans_le (StrictMono.id_le hφ_mono (k + 1))
  have hψ_tendsto : Tendsto ψ atTop atTop :=
    hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  let T := weightedTranslation ϑ p g w
  have hS_step : ∀ z ∈ D, ∃ R : ℕ → Lp ℂ p ϑ,
      Tendsto (fun k : ℕ ↦ ((ψ k : ℝ) : ℂ) • R k) atTop (nhds 0) ∧
      Tendsto R atTop (nhds 0) ∧
      ∀ᶠ k : ℕ in atTop, (T ^ ψ k) (R k) = z := by
    intro z hz
    obtain ⟨_, B, _, hB_prop, _, hz_B, _, hz_u2⟩ := hD_prop z hz
    have hz_u2' : Tendsto
        (fun k : ℕ ↦ eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ) atTop (nhds 0) :=
      hz_u2.comp (tendsto_add_atTop_nat 1)
    have hscale : ∀ k : ℕ,
        eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ =
          ENNReal.ofReal (ψ k : ℝ) *
            eLpNorm ((B (k + 1)).indicator (fun x : G ↦ (forwardProduct g w (ψ k) x)⁻¹)) ∞ ϑ := by
      intro k
      have heq : (B (k + 1)).indicator (u₂ (ψ k)) =
          (ψ k : ℝ) • (B (k + 1)).indicator (fun x : G ↦ (forwardProduct g w (ψ k) x)⁻¹) := by
        ext x
        by_cases hx : x ∈ B (k + 1)
        · simp [u₂, hx]
        · simp [hx]
      rw [heq, eLpNorm_const_smul, Real.eNorm_of_nonneg (Nat.cast_nonneg _)]
    have hev_fin_u2 : ∀ᶠ k : ℕ in atTop,
        eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ ≠ ∞ :=
      (hz_u2'.eventually (eventually_lt_nhds zero_lt_one)).mono fun _ h ↦
        (h.trans ENNReal.one_lt_top).ne
    have hev_fin : ∀ᶠ k : ℕ in atTop,
        eLpNorm ((B (k + 1)).indicator (fun x : G ↦ (forwardProduct g w (ψ k) x)⁻¹)) ∞ ϑ ≠ ∞ := by
      refine hev_fin_u2.mono fun k hk htop ↦ hk ?_
      rw [hscale k, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (hψ_ge k))).ne']
    let R : ℕ → Lp ℂ p ϑ := fun k ↦
      if h : eLpNorm ((B (k + 1)).indicator (fun x : G ↦ (forwardProduct g w (ψ k) x)⁻¹)) ∞ ϑ ≠
          ∞ then
        localInvPowOp ϑ p g w (ψ k) (hB_prop (k + 1)).2 h z
      else 0
    have hψR_norm : ∀ᶠ k : ℕ in atTop,
        ‖((ψ k : ℝ) : ℂ) • R k‖ ≤
          (eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ).toReal * ‖z‖ := by
      refine hev_fin.mono fun k hk ↦ ?_
      dsimp [R]
      rw [dite_eq_left hk, norm_smul, Complex.norm_natCast]
      have h1 := norm_localInvPowOp_apply_le ϑ p g w (ψ k) (hB_prop (k + 1)).2 hk z
      have h2 : (ψ k : ℝ) *
          (eLpNorm ((B (k + 1)).indicator
            (fun x : G ↦ (forwardProduct g w (ψ k) x)⁻¹)) ∞ ϑ).toReal =
          (eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ).toReal := by
        rw [hscale k, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
      calc
        (ψ k : ℝ) * ‖localInvPowOp ϑ p g w (ψ k) (hB_prop (k + 1)).2 hk z‖
          ≤ (ψ k : ℝ) * ((eLpNorm ((B (k + 1)).indicator
              (fun x : G ↦ (forwardProduct g w (ψ k) x)⁻¹)) ∞ ϑ).toReal * ‖z‖) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = (eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ).toReal * ‖z‖ := by
          rw [← mul_assoc, h2]
    have hψR_lim : Tendsto (fun k : ℕ ↦ ((ψ k : ℝ) : ℂ) • R k) atTop (nhds 0) := by
      have hlim_rhs : Tendsto
          (fun k : ℕ ↦ (eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ).toReal * ‖z‖)
          atTop (nhds 0) := by
        have htoReal : Tendsto
            (fun k : ℕ ↦ (eLpNorm ((B (k + 1)).indicator (u₂ (ψ k))) ∞ ϑ).toReal)
            atTop (nhds 0) := by
          rw [← ENNReal.toReal_zero]
          exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hz_u2'
        simpa only [zero_mul] using htoReal.mul_const ‖z‖
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hψR_norm
    have hR_lim : Tendsto R atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at hψR_lim ⊢
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hψR_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hψ_ge k)
    refine ⟨R, hψR_lim, hR_lim, hev_fin.mono fun k hk ↦ ?_⟩
    dsimp [R]
    rw [dite_eq_left hk]
    exact weightedTranslation_pow_localInvPowOp_eq ϑ p g w (ψ k) (hB_prop (k + 1)).2 hk
      (hz_B (k + 1))
  have h1T_comm : ∀ (P : ℝ[X]) (v : Lp ℂ p ϑ),
      Dynamics.evalRealPoly P T ((1 - T) v) = (1 - T) (Dynamics.evalRealPoly P T v) := by
    intro P v
    have hpoly : P * (1 - Polynomial.X) = (1 - Polynomial.X) * P := mul_comm _ _
    have hev := congrArg (fun Q : ℝ[X] ↦ Dynamics.evalRealPoly Q T v) hpoly
    simpa only [Dynamics.evalRealPoly_mul, Dynamics.evalRealPoly_sub, Dynamics.evalRealPoly_one,
      Dynamics.evalRealPoly_X, mul_apply_eq_comp] using hev
  have h1T_denseRange : DenseRange ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) := by
    rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hD_sub : D ⊆ closure (Set.range ⇑((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T)) := by
      intro z hz
      obtain ⟨R, _, hR_lim, hTRz⟩ := hS_step z hz
      let S : ℕ → Lp ℂ p ϑ := fun k ↦ -((ψ k : ℝ) : ℂ) • ((1 - T) (R k))
      have hS_lim : Tendsto
          (fun k : ℕ ↦ Dynamics.evalRealPoly (Dynamics.cesaroConvexPoly (ψ k)) T (S k))
          atTop (nhds z) := by
        have heq : (fun k : ℕ ↦ Dynamics.evalRealPoly (Dynamics.cesaroConvexPoly (ψ k)) T (S k)) =
            fun k : ℕ ↦ (T ^ ψ k) (R k) - R k := by
          funext k
          have hmul := DFunLike.congr_fun
            (Dynamics.evalRealPoly_cesaroConvexPoly_mul_one_sub (ψ k) T) (R k)
          rw [mul_apply_eq_comp] at hmul
          have hcancel : ((ψ k : ℂ) * (((ψ k : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hψ_ge k))),
              Complex.ofReal_one]
          dsimp [S]
          rw [neg_smul, map_neg, map_smul, hmul, smul_apply, sub_apply, one_apply_eq_self,
            smul_smul, Complex.coe_algebraMap, hcancel, one_smul, neg_sub]
        rw [heq]
        have h1 : Tendsto (fun k : ℕ ↦ (T ^ ψ k) (R k)) atTop (nhds z) :=
          tendsto_const_nhds.congr' (hTRz.mono fun _ h ↦ h.symm)
        simpa only [sub_zero] using h1.sub hR_lim
      have hS_mem : ∀ k : ℕ,
          Dynamics.evalRealPoly (Dynamics.cesaroConvexPoly (ψ k)) T (S k) ∈
            Set.range ⇑((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) := fun k ↦ by
        refine ⟨Dynamics.evalRealPoly (Dynamics.cesaroConvexPoly (ψ k)) T
          (-((ψ k : ℝ) : ℂ) • R k), ?_⟩
        dsimp [S]
        conv_rhs => rw [neg_smul, map_neg, map_smul, h1T_comm]
        rw [map_smul, map_smul, neg_smul]
      exact mem_closure_of_tendsto hS_lim (Eventually.of_forall hS_mem)
    exact (closure_mono hD_sub).trans_eq closure_closure (hD_dense.closure_eq ▸ Set.mem_univ x)
  let Y : Set (Lp ℂ p ϑ) := ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) '' D
  have hY_dense : Dense Y :=
    h1T_denseRange.dense_image ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T).continuous hD_dense
  refine convexTransitive_criterion T hY_dense hD_dense ?_
  rintro y ⟨f, hfD, rfl⟩ z hzD
  obtain ⟨_, Bf, _, hBf_prop, _, hf_B, hf_u1, _⟩ := hD_prop f hfD
  obtain ⟨R, hψR_lim, hR_lim, hTRz⟩ := hS_step z hzD
  let P : ℕ → ℝ[X] := fun k ↦ Dynamics.cesaroConvexPoly (ψ k)
  let S : ℕ → Lp ℂ p ϑ → Lp ℂ p ϑ := fun k _ ↦ -((ψ k : ℝ) : ℂ) • ((1 - T) (R k))
  refine ⟨P, S, fun k ↦ Dynamics.isConvexPolynomial_cesaroConvexPoly (hψ_ge k), ?_, ?_, ?_⟩
  · have heq : (fun k : ℕ ↦ Dynamics.evalRealPoly (P k) T ((1 - T) f)) =
        fun k : ℕ ↦ (((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • f - (((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • (T ^ ψ k) f := by
      funext k
      have hmul := DFunLike.congr_fun
        (Dynamics.evalRealPoly_cesaroConvexPoly_mul_one_sub (ψ k) T) f
      simpa only [P, mul_apply_eq_comp, smul_apply, sub_apply, one_apply_eq_self,
        Complex.coe_algebraMap, smul_sub] using hmul
    rw [heq]
    have h1 : Tendsto (fun k : ℕ ↦ (((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • f) atTop (nhds 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ (ψ k : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hψ_tendsto)
      rw [← zero_smul ℂ f, ← Complex.ofReal_zero]
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hinv).smul tendsto_const_nhds
    have hf_u1' : Tendsto
        (fun k : ℕ ↦ eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ) atTop (nhds 0) :=
      hf_u1.comp (tendsto_add_atTop_nat 1)
    have h2_norm : ∀ᶠ k : ℕ in atTop,
        ‖(((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • (T ^ ψ k) f‖ ≤
          (eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ).toReal * ‖f‖ := by
      have hev_fin : ∀ᶠ k : ℕ in atTop,
          eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ < 1 :=
        hf_u1'.eventually (eventually_lt_nhds zero_lt_one)
      refine hev_fin.mono fun k hk_lt ↦ ?_
      have hne_top : eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ ≠ ∞ :=
        (hk_lt.trans ENNReal.one_lt_top).ne
      let v : G → ℂ := fun x : G ↦ (((Bf (k + 1)).indicator (u₁ (ψ k)) x : ℝ) : ℂ)
      have hv_meas : AEStronglyMeasurable v ϑ :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hu₁ (ψ k)).indicator (hBf_prop (k + 1)).2)
      have hv_norm : eLpNorm v ∞ ϑ = eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ :=
        MeasureTheory.eLpNorm_ofReal_eq ϑ ∞ _ ((hu₁ (ψ k)).indicator (hBf_prop (k + 1)).2)
      have hcomp_ae : (((((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • (T ^ ψ k) f : Lp ℂ p ϑ) : G → ℂ) =ᵐ[ϑ]
          fun x : G ↦ v (x * (g ^ ψ k)⁻¹) * (f : G → ℂ) (x * (g ^ ψ k)⁻¹) := by
        have h1 := Lp.coeFn_smul (((ψ k : ℝ)⁻¹ : ℝ) : ℂ) ((T ^ ψ k) f)
        have h2 := weightedTranslation_pow_ae_eq ϑ p g w (ψ k) f
        have h3 := (measurePreserving_mul_right ϑ (g ^ ψ k)⁻¹).quasiMeasurePreserving.ae
          (hf_B (k + 1))
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, diracConv_apply]
        by_cases hxB : x * (g ^ ψ k)⁻¹ ∈ Bf (k + 1)
        · have hback : backwardProduct g (w : G → ℝ) (ψ k) (x * (g ^ ψ k)⁻¹) =
              forwardProduct g w (ψ k) x := by
            have := congrFun (diracConv_pow_backwardProduct g (w : G → ℝ) (ψ k)) x
            rwa [diracConv_apply] at this
          simp only [v, u₁, Set.indicator_of_mem hxB, Complex.ofReal_mul, hback, mul_assoc]
        · simp [hx3 hxB]
      have hle_eLp : eLpNorm (((((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • (T ^ ψ k) f : Lp ℂ p ϑ) : G → ℂ) p ϑ ≤
          eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ * eLpNorm (f : G → ℂ) p ϑ := by
        rw [eLpNorm_congr_ae hcomp_ae]
        have htr : eLpNorm (fun x : G ↦ v (x * (g ^ ψ k)⁻¹) * (f : G → ℂ) (x * (g ^ ψ k)⁻¹)) p ϑ =
            eLpNorm (fun x : G ↦ v x * (f : G → ℂ) x) p ϑ :=
          eLpNorm_comp_measurePreserving (hv_meas.mul (Lp.aestronglyMeasurable f))
            (measurePreserving_mul_right ϑ (g ^ ψ k)⁻¹)
        rw [htr, ← hv_norm]
        exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm p hv_meas
      rw [Lp.norm_def, Lp.norm_def]
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hne_top (Lp.eLpNorm_ne_top f)) hle_eLp
      rwa [ENNReal.toReal_mul] at hreal
    have h2 : Tendsto (fun k : ℕ ↦ (((ψ k : ℝ)⁻¹ : ℝ) : ℂ) • (T ^ ψ k) f) atTop (nhds 0) := by
      have htoReal : Tendsto
          (fun k : ℕ ↦ (eLpNorm ((Bf (k + 1)).indicator (u₁ (ψ k))) ∞ ϑ).toReal)
          atTop (nhds 0) := by
        rw [← ENNReal.toReal_zero]
        exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hf_u1'
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa only [zero_mul] using htoReal.mul_const ‖f‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) h2_norm
    simpa only [sub_zero] using h1.sub h2
  · have heq : (fun k : ℕ ↦ S k z) =
        fun k : ℕ ↦ -(((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) (((ψ k : ℝ) : ℂ) • R k)) := by
      funext k
      dsimp [S]
      rw [neg_smul, map_smul]
    rw [heq, ← neg_zero]
    have h0 : Tendsto
        (fun k : ℕ ↦ ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T) (((ψ k : ℝ) : ℂ) • R k))
        atTop (nhds 0) := by
      rw [← map_zero ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T)]
      exact ((1 : Lp ℂ p ϑ →L[ℂ] Lp ℂ p ϑ) - T).continuous.continuousAt.tendsto.comp hψR_lim
    exact h0.neg
  · have heq : (fun k : ℕ ↦ Dynamics.evalRealPoly (P k) T (S k z)) =
        fun k : ℕ ↦ (T ^ ψ k) (R k) - R k := by
      funext k
      have hmul := DFunLike.congr_fun
        (Dynamics.evalRealPoly_cesaroConvexPoly_mul_one_sub (ψ k) T) (R k)
      rw [mul_apply_eq_comp] at hmul
      have hcancel : ((ψ k : ℂ) * (((ψ k : ℝ)⁻¹ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hψ_ge k))),
          Complex.ofReal_one]
      dsimp [S]
      rw [neg_smul, map_neg, map_smul, hmul, smul_apply, sub_apply, one_apply_eq_self, smul_smul,
        Complex.coe_algebraMap, hcancel, one_smul, neg_sub]
    rw [heq]
    have h1 : Tendsto (fun k : ℕ ↦ (T ^ ψ k) (R k)) atTop (nhds z) :=
      tendsto_const_nhds.congr' (hTRz.mono fun _ h ↦ h.symm)
    simpa only [sub_zero] using h1.sub hR_lim

/-- **Theorem A**: on a second-countable locally compact Hausdorff group `G` with regular
$\sigma$-finite right-invariant Borel measure `ϑ`, the weighted translation operator
`weightedTranslation ϑ p g w` on `Lp ℂ p ϑ` ($1 \le p < \infty$) is convex-transitive and
convex-cyclic whenever there exists $\beta \ge 1$ satisfying the compact-restricted weight-decay
hypothesis for $\beta > 1$ or $\beta = 1$. -/
theorem theoremA {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (ϑ : Measure G) [ϑ.IsMulRightInvariant] [ϑ.Regular] [SigmaFinite ϑ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (g : G) (w : PsiWeight G ϑ)
    (h : ∃ β : ℝ, 1 ≤ β ∧
      ((1 < β ∧
          ∀ K : Set G, IsCompact K → 0 < ϑ K →
            ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
              StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
              Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
              Tendsto (fun k : ℕ ↦
                eLpNorm ((B k).indicator
                  (fun x : G ↦ β⁻¹ ^ (n k) * backwardProduct g w (n k) x)) ∞ ϑ)
                atTop (nhds 0) ∧
              Tendsto (fun k : ℕ ↦
                eLpNorm ((B k).indicator
                  (fun x : G ↦ β ^ (n k) * (forwardProduct g w (n k) x)⁻¹)) ∞ ϑ)
                atTop (nhds 0)) ∨
       (β = 1 ∧
          ∀ K : Set G, IsCompact K → 0 < ϑ K →
            ∃ (n : ℕ → ℕ) (B : ℕ → Set G),
              StrictMono n ∧ (∀ k : ℕ, B k ⊆ K ∧ MeasurableSet (B k)) ∧
              Tendsto (fun k : ℕ ↦ ϑ (K \ B k)) atTop (nhds 0) ∧
              Tendsto (fun k : ℕ ↦
                eLpNorm ((B k).indicator
                  (fun x : G ↦ (n k : ℝ)⁻¹ * backwardProduct g w (n k) x)) ∞ ϑ)
                atTop (nhds 0) ∧
              Tendsto (fun k : ℕ ↦
                eLpNorm ((B k).indicator
                  (fun x : G ↦ (n k : ℝ) * (forwardProduct g w (n k) x)⁻¹)) ∞ ϑ)
                atTop (nhds 0)))) :
    Dynamics.IsConvexTransitive (weightedTranslation ϑ p g w) ∧
      Dynamics.IsConvexCyclic (weightedTranslation ϑ p g w) := by
  rcases h with ⟨β, _, ⟨hβ, hK⟩ | ⟨rfl, hK⟩⟩
  · exact theoremA_gt_one ϑ p hp g w hβ hK
  · exact theoremA_eq_one ϑ p hp g w hK

end TheoremA

end Papers.arxiv_2211_01623
