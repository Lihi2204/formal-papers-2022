module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2210_01516.ExchangeableRank
public import Papers.arxiv_2210_01516.Preliminaries

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# Conditional Permutation $p$-Value Validity under Conditional Independence

This module develops, under standard Lean axioms, the equivalence between discrete PMF
conditional independence `IsCondIndepPMF` and measure-theoretic `ProbabilityTheory.CondIndepFun`,
stratum-permutation likelihood invariance, the joint Conditional Permutation (CP) resampling law
`(S₀, S₁*, ..., S_B*)`, its $(B + 1)$-exchangeability under conditional independence, and exact
finite-sample Type-I error validity of CP resampling $p$-values in both joint-measure and random
variable forms (Theorem 1).

## Main declarations

* `Papers.arxiv_2210_01516.isCondIndepPMF_iff_condIndepFun`: equivalence between
  `IsCondIndepPMF p` and `ProbabilityTheory.CondIndepFun` of $X$ and $Y$ given $Z$ under
  `p.toMeasure`.
* `Papers.arxiv_2210_01516.prod_pmf_applyStratumPerm_eq`,
  `Papers.arxiv_2210_01516.cond_stratum_swap_symm_eq`: sample-level stratum-permutation
  likelihood invariance and pairwise inverse-permutation symmetry under `IsCondIndepPMF p`.
* `Papers.arxiv_2210_01516.cpJointMeasure`,
  `Papers.arxiv_2210_01516.isExchangeable_cpJointMeasure`: joint law of $(S_0, S_1^*, \dots,
  S_B^*)$ under CP resampling and its $(B + 1)$-exchangeability under `IsCondIndepPMF p`.
* `Papers.arxiv_2210_01516.measureReal_resampledPValue_cpJointMeasure_le`,
  `Papers.arxiv_2210_01516.measureReal_resampledPValue_cp_le`: finite-sample Type-I error
  control $P(\hat p_{\mathrm{CP}} \le \alpha) \le \alpha$ for all $\alpha \ge 0$ (Theorem 1).

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Section 3.1.1 & Appendix Proof of Theorem 1 `\label{pvaluesCP}` (lines 208–225, 655–708):
  `isCondIndepPMF_iff_condIndepFun`, `prod_pmf_applyStratumPerm_eq`,
  `cond_stratum_swap_symm_eq`, `cpJointMeasure`, `isExchangeable_cpJointMeasure`,
  `measureReal_resampledPValue_cpJointMeasure_le`, `measureReal_resampledPValue_cp_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_01516
open scoped Papers.arxiv_2210_01516

section ConditionalPermutationValidity

private lemma toMeasure_map_fZ_singleton {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Finite 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) (z : 𝒵) :
    (p.toMeasure.map fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.2) {z} =
      ∑ x' : 𝒳, ∑ y' : 𝒴, p (x', y', z) := by
  classical
  let _ := Fintype.ofFinite 𝒵
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z),
    p.toMeasure_apply_fintype, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  simp [Set.indicator_apply]

private lemma toMeasure_map_fZX_singleton {𝒳 𝒴 𝒵 : Type*}
    [Finite 𝒳] [Fintype 𝒴] [Finite 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (x : 𝒳) (z : 𝒵) :
    (p.toMeasure.map fun q : 𝒳 × 𝒴 × 𝒵 ↦ (q.2.2, q.1)) ({z} ×ˢ {x}) =
      ∑ y' : 𝒴, p (x, y', z) := by
  classical
  let _ := Fintype.ofFinite 𝒳
  let _ := Fintype.ofFinite 𝒵
  rw [Measure.map_apply Measurable.of_discrete
    ((measurableSet_singleton z).prod (measurableSet_singleton x)),
    p.toMeasure_apply_fintype, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    simp [Set.indicator_apply]
  · intro _ _ hne
    rw [Fintype.sum_prod_type]
    simp [hne]
  · simp

private lemma toMeasure_map_fZY_singleton {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Finite 𝒴] [Finite 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵]
    (p : PMF (𝒳 × 𝒴 × 𝒵)) (y : 𝒴) (z : 𝒵) :
    (p.toMeasure.map fun q : 𝒳 × 𝒴 × 𝒵 ↦ (q.2.2, q.2.1)) ({z} ×ˢ {y}) =
      ∑ x' : 𝒳, p (x', y, z) := by
  classical
  let _ := Fintype.ofFinite 𝒴
  let _ := Fintype.ofFinite 𝒵
  rw [Measure.map_apply Measurable.of_discrete
    ((measurableSet_singleton z).prod (measurableSet_singleton y)),
    p.toMeasure_apply_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
  · simp [Set.indicator_apply]
  · simp +contextual
  · simp

/-- Equivalence between discrete PMF conditional independence `IsCondIndepPMF p` and
`ProbabilityTheory.CondIndepFun` of $X$ and $Y$ given $Z$ under `p.toMeasure`. -/
theorem isCondIndepPMF_iff_condIndepFun {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Finite 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    IsCondIndepPMF p ↔
      ProbabilityTheory.CondIndepFun
        (MeasurableSpace.comap (fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.2) inferInstance)
        (Measurable.of_discrete (f := fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.2)).comap_le
        (fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.1) (fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.1) p.toMeasure := by
  classical
  let _ := Fintype.ofFinite 𝒵
  obtain ⟨⟨x₀, y₀, _⟩, _⟩ := p.support_nonempty
  have : Nonempty 𝒳 := ⟨x₀⟩
  have : Nonempty 𝒴 := ⟨y₀⟩
  let μ := p.toMeasure
  let fX : 𝒳 × 𝒴 × 𝒵 → 𝒳 := fun q ↦ q.1
  let fY : 𝒳 × 𝒴 × 𝒵 → 𝒴 := fun q ↦ q.2.1
  let fZ : 𝒳 × 𝒴 × 𝒵 → 𝒵 := fun q ↦ q.2.2
  rw [isCondIndepPMF_iff_ennreal,
    ProbabilityTheory.condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      Measurable.of_discrete Measurable.of_discrete (hk := Measurable.of_discrete),
    ← Measure.compProd_eq_comp_prod]
  have hext :
      (μ.map (fun q ↦ (fZ q, fX q, fY q)) =
        (μ.map fZ) ⊗ₘ (ProbabilityTheory.condDistrib fX fZ μ ×ₖ
          ProbabilityTheory.condDistrib fY fZ μ)) ↔
      ∀ (x : 𝒳) (y : 𝒴) (z : 𝒵),
        (μ.map (fun q ↦ (fZ q, fX q, fY q))) ({z} ×ˢ ({x} ×ˢ {y})) =
          ((μ.map fZ) ⊗ₘ (ProbabilityTheory.condDistrib fX fZ μ ×ₖ
            ProbabilityTheory.condDistrib fY fZ μ)) ({z} ×ˢ ({x} ×ˢ {y})) := by
    refine ⟨fun h x y z ↦ by rw [h], fun h ↦ Measure.ext_of_singleton fun ⟨z, x, y⟩ ↦ ?_⟩
    rw [show ({(z, x, y)} : Set (𝒵 × 𝒳 × 𝒴)) = {z} ×ˢ ({x} ×ˢ {y}) by
      ext ⟨_, _, _⟩; simp, h x y z]
  rw [hext]
  refine forall₃_congr fun x y z ↦ ?_
  have hlhs : (μ.map (fun q ↦ (fZ q, fX q, fY q))) ({z} ×ˢ ({x} ×ˢ {y})) = p (x, y, z) := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      show (fun q : 𝒳 × 𝒴 × 𝒵 ↦ (fZ q, fX q, fY q)) ⁻¹' ({z} ×ˢ ({x} ×ˢ {y})) = {(x, y, z)} by
        ext ⟨a, b, c⟩
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq, fX, fY,
          fZ]
        tauto,
      p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  have hrhs_base :
      ((μ.map fZ) ⊗ₘ (ProbabilityTheory.condDistrib fX fZ μ ×ₖ
        ProbabilityTheory.condDistrib fY fZ μ)) ({z} ×ˢ ({x} ×ˢ {y})) =
        (ProbabilityTheory.condDistrib fX fZ μ z {x} *
          ProbabilityTheory.condDistrib fY fZ μ z {y}) * (μ.map fZ {z}) := by
    rw [Measure.compProd_apply_prod (measurableSet_singleton z) MeasurableSet.of_discrete,
      lintegral_singleton, ProbabilityTheory.Kernel.prod_apply, Measure.prod_prod]
  rw [hlhs, hrhs_base]
  have hpZ : μ.map fZ {z} = ∑ x' : 𝒳, ∑ y' : 𝒴, p (x', y', z) := toMeasure_map_fZ_singleton p z
  by_cases hz : μ.map fZ {z} = 0
  · rw [hz, mul_zero]
    rw [hpZ] at hz
    have hx0 : ∑ y' : 𝒴, p (x, y', z) = 0 := nonpos_iff_eq_zero.mp
      ((Finset.single_le_sum (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
        (Finset.mem_univ x)).trans_eq hz)
    have hxyz : p (x, y, z) = 0 := nonpos_iff_eq_zero.mp
      ((Finset.single_le_sum (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
        (Finset.mem_univ y)).trans_eq hx0)
    simp [hz, hxyz, hx0]
  · have hz_top : μ.map fZ {z} ≠ ∞ := measure_ne_top _ _
    rw [ProbabilityTheory.condDistrib_apply_of_ne_zero Measurable.of_discrete
        Measurable.of_discrete z hz {x},
      ProbabilityTheory.condDistrib_apply_of_ne_zero Measurable.of_discrete
        Measurable.of_discrete z hz {y},
      toMeasure_map_fZX_singleton p x z, toMeasure_map_fZY_singleton p y z]
    set a := μ.map fZ {z}
    set b := ∑ y' : 𝒴, p (x, y', z)
    set c := ∑ x' : 𝒳, p (x', y, z)
    have hcancel : (a⁻¹ * b * (a⁻¹ * c)) * a = a⁻¹ * (b * c) := by
      calc (a⁻¹ * b * (a⁻¹ * c)) * a = a⁻¹ * (b * c) * (a⁻¹ * a) := by ring
        _ = a⁻¹ * (b * c) := by rw [ENNReal.inv_mul_cancel hz hz_top, mul_one]
    rw [hcancel, ← hpZ]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← mul_one (p (x, y, z)), ← ENNReal.mul_inv_cancel hz hz_top, ← mul_assoc, h, mul_comm]
    · rw [h, mul_comm a⁻¹, mul_assoc, ENNReal.inv_mul_cancel hz hz_top, mul_one]

/-- Sample-level stratum-permutation likelihood invariance under `IsCondIndepPMF p`: for every
sample and every $\pi \in \Pi(\mathbf{z})$, $\prod_i p(\mathrm{applyStratumPerm}\;s\;\pi\;i) =
\prod_i p(s_i)$. -/
theorem prod_pmf_applyStratumPerm_eq {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] {p : PMF (𝒳 × 𝒴 × 𝒵)} (hci : IsCondIndepPMF p)
    (sample : Fin n → 𝒳 × 𝒴 × 𝒵) {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ stratumPerms (fun i ↦ (sample i).2.2)) :
    (∏ i : Fin n, p (applyStratumPerm sample π i)) = ∏ i : Fin n, p (sample i) := by
  classical
  have hci' := isCondIndepPMF_iff_ennreal.mp hci
  let pZ (z : 𝒵) : ℝ≥0∞ := ∑ x' : 𝒳, ∑ y' : 𝒴, p (x', y', z)
  let pXZ (x : 𝒳) (z : 𝒵) : ℝ≥0∞ := ∑ y' : 𝒴, p (x, y', z)
  let pYZ (y : 𝒴) (z : 𝒵) : ℝ≥0∞ := ∑ x' : 𝒳, p (x', y, z)
  let qXZ (x : 𝒳) (z : 𝒵) : ℝ≥0∞ := if pZ z = 0 then 0 else pXZ x z * (pZ z)⁻¹
  have hfac (x : 𝒳) (y : 𝒴) (z : 𝒵) : p (x, y, z) = qXZ x z * pYZ y z := by
    dsimp [qXZ]
    split_ifs with hz
    · rw [zero_mul]
      have hx0 : pXZ x z ≤ pZ z := by
        dsimp only [pXZ, pZ]
        exact Finset.single_le_sum (f := fun x' ↦ ∑ y' : 𝒴, p (x', y', z))
          (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ x)
      exact nonpos_iff_eq_zero.mp
        (((Finset.single_le_sum (fun _ _ ↦ (zero_le : (0 : ℝ≥0∞) ≤ _))
          (Finset.mem_univ y)).trans hx0).trans_eq hz)
    · have hz_top : pZ z ≠ ∞ :=
        ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ p.apply_ne_top _
      rw [← mul_one (p (x, y, z)), ← ENNReal.mul_inv_cancel hz hz_top, ← mul_assoc, hci' x y z]
      ring
  have hterm_lhs (i : Fin n) : p (applyStratumPerm sample π i) =
      qXZ (sample (π i)).1 (sample (π i)).2.2 * pYZ (sample i).2.1 (sample i).2.2 := by
    rw [applyStratumPerm_apply, hfac, mem_stratumPerms_iff.mp hπ i]
  have hterm_rhs (i : Fin n) : p (sample i) =
      qXZ (sample i).1 (sample i).2.2 * pYZ (sample i).2.1 (sample i).2.2 := by
    rcases sample i with ⟨x, y, z⟩
    exact hfac x y z
  simp_rw [hterm_lhs, hterm_rhs, Finset.prod_mul_distrib]
  congr 1
  exact Equiv.prod_comp π fun i ↦ qXZ (sample i).1 (sample i).2.2

/-- Pairwise stratum-permutation symmetry identity via $\pi \mapsto \pi^{-1}$ on
`stratumPerms z`. -/
theorem cond_stratum_swap_symm_eq {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒵]
    {p : PMF (𝒳 × 𝒴 × 𝒵)} (hci : IsCondIndepPMF p)
    (x xStar : Fin n → 𝒳) (y : Fin n → 𝒴) (z : Fin n → 𝒵) :
    (∑ π : stratumPerms z,
      if xStar = fun i ↦ x (π.1 i) then ∏ i : Fin n, (p (x i, y i, z i)).toReal else 0) =
    ∑ π : stratumPerms z,
      if x = fun i ↦ xStar (π.1 i) then ∏ i : Fin n, (p (xStar i, y i, z i)).toReal else 0 := by
  refine Fintype.sum_equiv (Equiv.inv (stratumPerms z)) _ _ fun π ↦ ?_
  have hiff : (xStar = fun i ↦ x (π.1 i)) ↔ (x = fun i ↦ xStar ((π⁻¹).1 i)) :=
    ⟨fun h ↦ by ext i; simp [h], fun h ↦ by ext i; simp [h]⟩
  change (if xStar = fun i ↦ x (π.1 i) then ∏ i : Fin n, (p (x i, y i, z i)).toReal else 0) =
    if x = fun i ↦ xStar ((π⁻¹).1 i) then ∏ i : Fin n, (p (xStar i, y i, z i)).toReal else 0
  split_ifs with h1 h2 h3
  · rw [← ENNReal.toReal_prod, ← ENNReal.toReal_prod]
    have hperm := congrArg ENNReal.toReal
      (prod_pmf_applyStratumPerm_eq hci (fun i ↦ (x i, y i, z i)) π.2).symm
    simp only [applyStratumPerm_apply] at hperm
    refine hperm.trans (congrArg ENNReal.toReal (Finset.prod_congr rfl fun i _ ↦ ?_))
    rw [congrFun h1 i]
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h3))
  · rfl

private lemma pi_toMeasure_singleton {n : ℕ} {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α) (s : Fin n → α) :
    (Measure.pi fun _ : Fin n ↦ p.toMeasure) {s} = ∏ i : Fin n, p (s i) := by
  rw [show ({s} : Set (Fin n → α)) = Set.univ.pi fun i ↦ {s i} by ext; simp [funext_iff],
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦
    p.toMeasure_apply_singleton (s i) (measurableSet_singleton (s i))

/-- Joint law of the original i.i.d. sample $S_0 \sim p^{\otimes n}$ and $B$ conditionally
independent CP resampled samples $(S_1^*, \dots, S_B^*) \mid S_0 \sim
\mathrm{cpResampleMeasure}(S_0)^{\otimes B}$. -/
def cpJointMeasure {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    Measure ((Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd
    (ProbabilityTheory.Kernel.ofFunOfCountable
      fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ cpResampleMeasure s₀)

/-- Definitional formula for `cpJointMeasure`. -/
theorem cpJointMeasure_def {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cpJointMeasure n B p =
      (Measure.pi fun _ : Fin n ↦ p.toMeasure).compProd
        (ProbabilityTheory.Kernel.ofFunOfCountable
          fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ cpResampleMeasure s₀) := by
  rfl

/-- `cpJointMeasure n B p` is a probability measure. -/
scoped instance instIsProbabilityMeasureCpJointMeasure {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [Countable 𝒳] [Countable 𝒴] [Countable 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    (n B : ℕ) (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    IsProbabilityMeasure (cpJointMeasure n B p) := by
  have : ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofFunOfCountable
      fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ cpResampleMeasure s₀) :=
    ⟨fun s₀ ↦ by
      change IsProbabilityMeasure (Measure.pi fun _ : Fin B ↦ cpResampleMeasure s₀)
      infer_instance⟩
  rw [cpJointMeasure_def]
  infer_instance

private lemma compProd_ofFunOfCountable_pi_singleton {α : Type*}
    [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
    (μ : Measure α) [SFinite μ] (B : ℕ) (ν : α → Measure α) [∀ a, IsProbabilityMeasure (ν a)]
    (s₀ : α) (sStar : Fin B → α) :
    (μ.compProd (ProbabilityTheory.Kernel.ofFunOfCountable
      fun a ↦ Measure.pi fun _ : Fin B ↦ ν a)) {(s₀, sStar)} =
      μ {s₀} * ∏ b : Fin B, ν s₀ {sStar b} := by
  have : ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofFunOfCountable
      fun a ↦ Measure.pi fun _ : Fin B ↦ ν a) :=
    ⟨fun a ↦ by change IsProbabilityMeasure (Measure.pi fun _ : Fin B ↦ ν a); infer_instance⟩
  rw [show ({(s₀, sStar)} : Set (α × (Fin B → α))) = {s₀} ×ˢ {sStar} by ext ⟨_, _⟩; simp,
    Measure.compProd_apply_prod (measurableSet_singleton s₀) (measurableSet_singleton sStar),
    lintegral_singleton]
  change (Measure.pi fun _ : Fin B ↦ ν s₀) {sStar} * μ {s₀} = _
  rw [show ({sStar} : Set (Fin B → α)) = Set.univ.pi fun b ↦ {sStar b} by ext; simp [funext_iff],
    Measure.pi_pi, mul_comm]

private lemma preimage_cons_comp_perm_singleton {α : Type*} {B : ℕ}
    (σ : Equiv.Perm (Fin (B + 1))) (w : Fin (B + 1) → α) :
    (fun (q : α × (Fin B → α)) (j : Fin (B + 1)) ↦ (Fin.cons q.1 q.2 : Fin (B + 1) → α) (σ j)) ⁻¹'
        {w} =
      {(w (σ⁻¹ 0), fun b : Fin B ↦ w (σ⁻¹ b.succ))} := by
  ext ⟨s₀, sStar⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, funext_iff, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨by simpa using h (σ⁻¹ 0), fun b ↦ by simpa using h (σ⁻¹ b.succ)⟩,
    fun ⟨h0, hb⟩ j ↦ ?_⟩
  suffices ∀ k : Fin (B + 1), (Fin.cons s₀ sStar : Fin (B + 1) → α) k = w (σ⁻¹ k) by
    simpa using this (σ j)
  exact Fin.cases h0 hb

private lemma measurable_fin_cons {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {B : ℕ} {f0 : Ω → α} {fs : Fin B → Ω → α}
    (hf0 : Measurable f0) (hfs : ∀ b, Measurable (fs b)) :
    Measurable (fun ω ↦ (Fin.cons (f0 ω) (fun b ↦ fs b ω) : Fin (B + 1) → α)) := by
  rw [measurable_pi_iff]
  intro j
  refine Fin.cases (motive := fun j ↦ Measurable fun ω ↦
    (Fin.cons (f0 ω) (fun b ↦ fs b ω) : Fin (B + 1) → α) j) hf0 hfs j

private lemma cpResampleMeasure_singleton_eq_zero_of_not_orbit {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒳] [MeasurableSingletonClass 𝒴] [MeasurableSingletonClass 𝒵]
    {s₁ s₂ : Fin n → 𝒳 × 𝒴 × 𝒵}
    (hnot : ¬ ∃ π ∈ stratumPerms (fun i ↦ (s₁ i).2.2), applyStratumPerm s₁ π = s₂) :
    cpResampleMeasure s₁ {s₂} = 0 := by
  classical
  have : IsEmpty {π : stratumPerms (fun i ↦ (s₁ i).2.2) // applyStratumPerm s₁ π.1 = s₂} :=
    ⟨fun ⟨π, h⟩ ↦ hnot ⟨π.1, π.2, h⟩⟩
  have h0 : Nat.card {π : stratumPerms (fun i ↦ (s₁ i).2.2) // applyStratumPerm s₁ π.1 = s₂} =
      0 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  rw [cpResampleMeasure_singleton, h0, Nat.cast_zero, mul_zero]

/-- Under conditional independence `IsCondIndepPMF p`, the $(B + 1)$-tuple
`(S₀, S₁*, ..., S_B*)` (`fun q ↦ Fin.cons q.1 q.2`) is exchangeable under `cpJointMeasure n B p`. -/
theorem isExchangeable_cpJointMeasure {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵]
    (n B : ℕ) {p : PMF (𝒳 × 𝒴 × 𝒵)} (hci : IsCondIndepPMF p) :
    ProbabilityTheory.IsExchangeable
      (fun q : (Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵) ↦ Fin.cons q.1 q.2)
      (cpJointMeasure n B p) := by
  classical
  let S := Fin n → 𝒳 × 𝒴 × 𝒵
  let P₀ := Measure.pi fun _ : Fin n ↦ p.toMeasure
  let Orb (s₁ s₂ : S) : Prop :=
    ∃ π ∈ stratumPerms (fun i ↦ (s₁ i).2.2), applyStratumPerm s₁ π = s₂
  have horb_refl (s : S) : Orb s s := ⟨1, (stratumPerms _).one_mem, applyStratumPerm_one s⟩
  intro σ
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton w),
    preimage_cons_comp_perm_singleton σ w]
  have hpre_id := preimage_cons_comp_perm_singleton (1 : Equiv.Perm (Fin (B + 1))) w
  simp only [Equiv.Perm.one_apply, inv_one] at hpre_id
  rw [hpre_id, cpJointMeasure_def,
    compProd_ofFunOfCountable_pi_singleton P₀ B cpResampleMeasure,
    compProd_ofFunOfCountable_pi_singleton P₀ B cpResampleMeasure]
  by_cases hall : ∀ j : Fin (B + 1), Orb (w 0) (w j)
  · obtain ⟨π₀, hπ₀, heq₀⟩ := hall (σ⁻¹ 0)
    have hp₀ : P₀ {applyStratumPerm (w 0) π₀} = P₀ {w 0} := by
      rw [pi_toMeasure_singleton, pi_toMeasure_singleton]
      exact prod_pmf_applyStratumPerm_eq hci (w 0) hπ₀
    rw [← heq₀, hp₀, cpResampleMeasure_applyStratumPerm (w 0) hπ₀]
    congr 1
    have hconst (j : Fin (B + 1)) :
        cpResampleMeasure (w 0) {w j} = cpResampleMeasure (w 0) {w 0} := by
      obtain ⟨πj, hπj, heqj⟩ := hall j
      rw [← heqj]
      exact cpResampleMeasure_singleton_applyStratumPerm (w 0) hπj
    simp_rw [hconst]
  · have hrhs : (∏ b : Fin B, cpResampleMeasure (w 0) {w b.succ}) = 0 := by
      push Not at hall
      obtain ⟨j, hj⟩ := hall
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b₀, rfl⟩
      · exact False.elim (hj (horb_refl (w 0)))
      · exact Finset.prod_eq_zero (Finset.mem_univ b₀)
          (cpResampleMeasure_singleton_eq_zero_of_not_orbit hj)
    have hlhs : (∏ b : Fin B, cpResampleMeasure (w (σ⁻¹ 0)) {w (σ⁻¹ b.succ)}) = 0 := by
      have hnot_lhs : ¬ ∀ b : Fin B, Orb (w (σ⁻¹ 0)) (w (σ⁻¹ b.succ)) := fun h_all_b ↦ by
        have h_all_k : ∀ k : Fin (B + 1), Orb (w (σ⁻¹ 0)) (w (σ⁻¹ k)) :=
          Fin.cases (horb_refl (w (σ⁻¹ 0))) h_all_b
        obtain ⟨π₀, hπ₀, h0eq⟩ : Orb (w (σ⁻¹ 0)) (w 0) := by simpa using h_all_k (σ 0)
        exact hall fun j ↦ by
          obtain ⟨πj, hπj, hjeq⟩ : Orb (w (σ⁻¹ 0)) (w j) := by simpa using h_all_k (σ j)
          refine ⟨π₀⁻¹ * πj, ?_, ?_⟩
          · rw [← h0eq, stratumPerms_applyStratumPerm]
            exact (stratumPerms _).mul_mem ((stratumPerms _).inv_mem hπ₀) hπj
          · rw [← h0eq, applyStratumPerm_applyStratumPerm, mul_inv_cancel_left, hjeq]
      push Not at hnot_lhs
      obtain ⟨b₁, hb₁⟩ := hnot_lhs
      exact Finset.prod_eq_zero (Finset.mem_univ b₁)
        (cpResampleMeasure_singleton_eq_zero_of_not_orbit hb₁)
    rw [hlhs, hrhs, mul_zero, mul_zero]

/-- Validity of $p$-values for the Conditional Permutation resampling scheme (canonical joint-law
formulation): if $p$ satisfies `IsCondIndepPMF p`, then for every statistic $T$ and $\alpha \ge 0$,
$P_{\mathrm{CP}}(\hat p(T; S_0, S^*) \le \alpha) \le \alpha$. -/
theorem measureReal_resampledPValue_cpJointMeasure_le {𝒳 𝒴 𝒵 : Type*}
    [Fintype 𝒳] [Fintype 𝒴] [Countable 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵]
    {n B : ℕ} {p : PMF (𝒳 × 𝒴 × 𝒵)} (hci : IsCondIndepPMF p)
    (T : (Fin n → 𝒳 × 𝒴 × 𝒵) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    (cpJointMeasure n B p).real {q | resampledPValue T q.1 q.2 ≤ α} ≤ α := by
  have hW_meas :
      Measurable (fun q : (Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵) ↦
        (Fin.cons q.1 q.2 : Fin (B + 1) → Fin n → 𝒳 × 𝒴 × 𝒵)) :=
    measurable_fin_cons measurable_fst fun b ↦ (measurable_pi_apply b).comp measurable_snd
  simpa using measureReal_resampledPValue_le (isExchangeable_cpJointMeasure n B hci)
    hW_meas.aemeasurable (measurable_of_countable T) hα

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  exact (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
    (by simpa [Set.eq_empty_of_isEmpty (Set.univ : Set Ω)] using measure_univ (μ := P))

private lemma condIndepFun_pushforward_triple {Ω 𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Finite 𝒳] [Finite 𝒴] [Finite 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵]
    {X : Ω → 𝒳} {Y : Ω → 𝒴} {Z : Ω → 𝒵}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (hci : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap Z inferInstance) hZ.comap_le X Y P) :
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.2) inferInstance)
      (Measurable.of_discrete (f := fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.2)).comap_le
      (fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.1) (fun q : 𝒳 × 𝒴 × 𝒵 ↦ q.2.1)
      (P.map fun ω ↦ (X ω, Y ω, Z ω)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have : Nonempty 𝒳 := ⟨X (Classical.arbitrary Ω)⟩
  have : Nonempty 𝒴 := ⟨Y (Classical.arbitrary Ω)⟩
  let Φ : Ω → 𝒳 × 𝒴 × 𝒵 := fun ω ↦ (X ω, Y ω, Z ω)
  have hΦ : Measurable Φ := hX.prodMk (hY.prodMk hZ)
  have : IsProbabilityMeasure (P.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).mpr inferInstance
  let fX : 𝒳 × 𝒴 × 𝒵 → 𝒳 := fun q ↦ q.1
  let fY : 𝒳 × 𝒴 × 𝒵 → 𝒴 := fun q ↦ q.2.1
  let fZ : 𝒳 × 𝒴 × 𝒵 → 𝒵 := fun q ↦ q.2.2
  rw [ProbabilityTheory.condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      Measurable.of_discrete Measurable.of_discrete (hk := Measurable.of_discrete),
    ← Measure.compProd_eq_comp_prod]
  have hmap_Z : (P.map Φ).map fZ = P.map Z := by
    rw [Measure.map_map Measurable.of_discrete hΦ]
    rfl
  have hκX : ProbabilityTheory.condDistrib fX fZ (P.map Φ) =ᵐ[P.map Z]
      ProbabilityTheory.condDistrib X Z P := by
    rw [← hmap_Z]
    refine ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      Measurable.of_discrete Measurable.of_discrete ?_
    rw [hmap_Z, Measure.map_map Measurable.of_discrete hΦ]
    exact (ProbabilityTheory.compProd_map_condDistrib hZ.aemeasurable hX.aemeasurable).symm
  have hκY : ProbabilityTheory.condDistrib fY fZ (P.map Φ) =ᵐ[P.map Z]
      ProbabilityTheory.condDistrib Y Z P := by
    rw [← hmap_Z]
    refine ProbabilityTheory.condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
      Measurable.of_discrete Measurable.of_discrete ?_
    rw [hmap_Z, Measure.map_map Measurable.of_discrete hΦ]
    exact (ProbabilityTheory.compProd_map_condDistrib hZ.aemeasurable hY.aemeasurable).symm
  rw [Measure.map_map Measurable.of_discrete hΦ, hmap_Z]
  change P.map (fun ω ↦ (Z ω, X ω, Y ω)) = _
  rw [(ProbabilityTheory.condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib
      hX hY hZ).mp hci, ← Measure.compProd_eq_comp_prod]
  refine Measure.compProd_congr ?_
  filter_upwards [hκX, hκY] with z hxz hyz
  rw [ProbabilityTheory.Kernel.prod_apply, ProbabilityTheory.Kernel.prod_apply, hxz, hyz]

/-- Validity of $p$-values for the Conditional Permutation scheme in random-variable form on any
standard Borel probability space $(\Omega, P)$ (Theorem 1): given an i.i.d. discrete sample
$(X_i, Y_i, Z_i)_{i < n}$ satisfying $X_i \perp\!\!\!\perp Y_i \mid Z_i$ and conditionally
independent uniform stratum permutations $\pi_1, \dots, \pi_B$ given $(Z_i)_{i < n}$ independently
of $(X_i, Y_i)_{i < n}$, for every statistic $T$ and every $\alpha \ge 0$,
$P(\hat p(T; (X, Y, Z), (X_{\pi_b}, Y, Z)_{b < B}) \le \alpha) \le \alpha$. -/
theorem measureReal_resampledPValue_cp_le {Ω 𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Finite 𝒳] [Finite 𝒴] [Finite 𝒵]
    [MeasurableSpace 𝒳] [DiscreteMeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] [DiscreteMeasurableSpace 𝒴]
    [MeasurableSpace 𝒵] [DiscreteMeasurableSpace 𝒵] {n B : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [DiscreteMeasurableSpace (Equiv.Perm (Fin n))]
    {X : Fin n → Ω → 𝒳} {Y : Fin n → Ω → 𝒴} {Z : Fin n → Ω → 𝒵}
    {π : Fin B → Ω → Equiv.Perm (Fin n)}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hZ : ∀ i, Measurable (Z i)) (hπ : ∀ b, Measurable (π b))
    (h_indep : ProbabilityTheory.iIndepFun (fun i ω ↦ (X i ω, Y i ω, Z i ω)) P)
    (h_ident : ∀ i j : Fin n,
      ProbabilityTheory.IdentDistrib (fun ω ↦ (X i ω, Y i ω, Z i ω))
        (fun ω ↦ (X j ω, Y j ω, Z j ω)) P P)
    (h_ci : ∀ i : Fin n,
      ProbabilityTheory.CondIndepFun (MeasurableSpace.comap (Z i) inferInstance)
        (hZ i).comap_le (X i) (Y i) P)
    (h_π_indep : ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap (fun ω i ↦ Z i ω) inferInstance)
      (Measurable.of_eval hZ).comap_le
      (fun ω b ↦ π b ω) (fun ω i ↦ (X i ω, Y i ω)) P)
    (h_π_law : ∀ᵐ z ∂P.map (fun ω i ↦ Z i ω),
      ProbabilityTheory.condDistrib (fun ω b ↦ π b ω) (fun ω i ↦ Z i ω) P z =
        (Measure.pi fun _ : Fin B ↦
          ProbabilityTheory.uniformOn (Set.univ : Set (stratumPerms z))).map
          (fun g b ↦ (g b).1))
    (T : (Fin n → 𝒳 × 𝒴 × 𝒵) → ℝ) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | resampledPValue T (fun i ↦ (X i ω, Y i ω, Z i ω))
      (fun b i ↦ (X (π b ω i) ω, Y i ω, Z i ω)) ≤ α} ≤ α := by
  classical
  let _ := Fintype.ofFinite 𝒳
  let _ := Fintype.ofFinite 𝒴
  let _ := Fintype.ofFinite 𝒵
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hconst (ω : Ω) :
        resampledPValue T (fun i : Fin 0 ↦ (X i ω, Y i ω, Z i ω))
          (fun b (i : Fin 0) ↦ (X (π b ω i) ω, Y i ω, Z i ω)) = 1 := by
      have hsub : (fun b (i : Fin 0) ↦ (X (π b ω i) ω, Y i ω, Z i ω)) =
          fun _ (i : Fin 0) ↦ (X i ω, Y i ω, Z i ω) := by
        funext b
        exact Subsingleton.elim _ _
      rw [hsub, resampledPValue_eq_card_filter]
      simp [div_self (add_pos_of_pos_of_nonneg (zero_lt_one' ℝ) (Nat.cast_nonneg B)).ne']
    simp_rw [hconst]
    by_cases h1 : (1 : ℝ) ≤ α
    · exact measureReal_le_one.trans h1
    · rw [show ({ω : Ω | (1 : ℝ) ≤ α} : Set Ω) = ∅ by ext; simp [h1], measureReal_empty]
      exact hα
  · have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    let i₀ : Fin n := ⟨0, hn⟩
    let q (i : Fin n) (ω : Ω) : 𝒳 × 𝒴 × 𝒵 := (X i ω, Y i ω, Z i ω)
    have hq_meas (i : Fin n) : Measurable (q i) := (hX i).prodMk ((hY i).prodMk (hZ i))
    have : IsProbabilityMeasure (P.map (q i₀)) :=
      (Measure.isProbabilityMeasure_map_iff (hq_meas i₀).aemeasurable).mpr inferInstance
    let p : PMF (𝒳 × 𝒴 × 𝒵) := (P.map (q i₀)).toPMF
    have hp_meas : p.toMeasure = P.map (q i₀) := Measure.toPMF_toMeasure (P.map (q i₀))
    have hci_p : IsCondIndepPMF p := by
      rw [isCondIndepPMF_iff_condIndepFun]
      convert condIndepFun_pushforward_triple (hX i₀) (hY i₀) (hZ i₀) (h_ci i₀)
    let S₀ (ω : Ω) : Fin n → 𝒳 × 𝒴 × 𝒵 := fun i ↦ q i ω
    have hS₀_meas : Measurable S₀ := Measurable.of_eval hq_meas
    have hS₀_law : P.map S₀ = Measure.pi fun _ : Fin n ↦ p.toMeasure := by
      rw [(ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
        fun i ↦ (hq_meas i).aemeasurable).mp h_indep]
      congr 1
      funext i
      rw [hp_meas]
      exact (h_ident i i₀).map_eq
    let Z_vec (ω : Ω) : Fin n → 𝒵 := fun i ↦ Z i ω
    let XY_vec (ω : Ω) : Fin n → 𝒳 × 𝒴 := fun i ↦ (X i ω, Y i ω)
    let π_vec (ω : Ω) : Fin B → Equiv.Perm (Fin n) := fun b ↦ π b ω
    have hZ_vec : Measurable Z_vec := Measurable.of_eval hZ
    have hXY_vec : Measurable XY_vec := Measurable.of_eval fun i ↦ (hX i).prodMk (hY i)
    have hπ_vec : Measurable π_vec := Measurable.of_eval hπ
    have : Nonempty (Fin n → 𝒳 × 𝒴) := ⟨XY_vec (Classical.arbitrary Ω)⟩
    let κ_unif : ProbabilityTheory.Kernel (Fin n → 𝒵) (Fin B → Equiv.Perm (Fin n)) :=
      ProbabilityTheory.Kernel.ofFunOfCountable fun z ↦
        (Measure.pi fun _ : Fin B ↦
          ProbabilityTheory.uniformOn (Set.univ : Set (stratumPerms z))).map (fun g b ↦ (g b).1)
    have hκ_prob : ∀ z : Fin n → 𝒵, IsProbabilityMeasure (κ_unif z) := fun z ↦ by
      change IsProbabilityMeasure
        ((Measure.pi fun _ : Fin B ↦
          ProbabilityTheory.uniformOn (Set.univ : Set (stratumPerms z))).map (fun g b ↦ (g b).1))
      have : Nonempty (stratumPerms z) := ⟨1⟩
      have : IsProbabilityMeasure
          (ProbabilityTheory.uniformOn (Set.univ : Set (stratumPerms z))) :=
        ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
      exact (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
        inferInstance
    have : ProbabilityTheory.IsMarkovKernel κ_unif := ⟨hκ_prob⟩
    have hcond_prod :
        ProbabilityTheory.condDistrib π_vec (fun ω ↦ (Z_vec ω, XY_vec ω)) P =ᵐ[
          P.map (fun ω ↦ (Z_vec ω, XY_vec ω))] κ_unif.prodMkRight (Fin n → 𝒳 × 𝒴) := by
      have h1 := (ProbabilityTheory.condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
        hπ_vec hXY_vec hZ_vec).mp h_π_indep.symm
      have hmap_fst : (P.map (fun ω ↦ (Z_vec ω, XY_vec ω))).map Prod.fst = P.map Z_vec := by
        rw [Measure.map_map measurable_fst (hZ_vec.prodMk hXY_vec)]
        rfl
      have h2 : ∀ᵐ zxy ∂P.map (fun ω ↦ (Z_vec ω, XY_vec ω)),
          ProbabilityTheory.condDistrib π_vec Z_vec P zxy.1 = κ_unif zxy.1 := by
        rw [← hmap_fst] at h_π_law
        exact ae_of_ae_map measurable_fst.aemeasurable h_π_law
      filter_upwards [h1, h2] with zxy hz1 hz2
      rw [hz1, ProbabilityTheory.Kernel.prodMkRight_apply,
        ProbabilityTheory.Kernel.prodMkRight_apply, hz2]
    have hjoint_ZXY_π :
        P.map (fun ω ↦ ((Z_vec ω, XY_vec ω), π_vec ω)) =
          P.map (fun ω ↦ (Z_vec ω, XY_vec ω)) ⊗ₘ κ_unif.prodMkRight (Fin n → 𝒳 × 𝒴) := by
      rw [← ProbabilityTheory.compProd_map_condDistrib
        (hZ_vec.prodMk hXY_vec).aemeasurable hπ_vec.aemeasurable]
      exact Measure.compProd_congr hcond_prod
    let e : (Fin n → 𝒵) × (Fin n → 𝒳 × 𝒴) ≃ (Fin n → 𝒳 × 𝒴 × 𝒵) :=
      { toFun := fun zx i ↦ ((zx.2 i).1, (zx.2 i).2, zx.1 i)
        invFun := fun s ↦ (fun i ↦ (s i).2.2, fun i ↦ ((s i).1, (s i).2.1))
        left_inv := fun ⟨_, _⟩ ↦ by ext i <;> rfl
        right_inv := fun _ ↦ by ext i <;> rfl }
    let ψ : ((Fin n → 𝒵) × (Fin n → 𝒳 × 𝒴)) × (Fin B → Equiv.Perm (Fin n)) →
        (Fin n → 𝒳 × 𝒴 × 𝒵) × (Fin B → Fin n → 𝒳 × 𝒴 × 𝒵) :=
      fun q ↦ (e q.1, fun b ↦ applyStratumPerm (e q.1) (q.2 b))
    have hψ_meas : Measurable ψ := measurable_of_countable ψ
    have hjoint_law :
        P.map (fun ω ↦ (S₀ ω, fun b i ↦ (X (π b ω i) ω, Y i ω, Z i ω))) = cpJointMeasure n B p := by
      have hcomp_eq :
          P.map (fun ω ↦ (S₀ ω, fun b i ↦ (X (π b ω i) ω, Y i ω, Z i ω))) =
            (P.map (fun ω ↦ ((Z_vec ω, XY_vec ω), π_vec ω))).map ψ := by
        rw [Measure.map_map hψ_meas ((hZ_vec.prodMk hXY_vec).prodMk hπ_vec)]
        congr 1
        ext ω : 1
        simp only [ψ, Function.comp_apply, applyStratumPerm_def, e, Z_vec, XY_vec, π_vec, S₀, q,
          Equiv.coe_fn_mk]
      rw [hcomp_eq, hjoint_ZXY_π]
      have : ProbabilityTheory.IsMarkovKernel (ProbabilityTheory.Kernel.ofFunOfCountable
          fun s₀ : Fin n → 𝒳 × 𝒴 × 𝒵 ↦ Measure.pi fun _ : Fin B ↦ cpResampleMeasure s₀) :=
        ⟨fun s₀ ↦ by
          change IsProbabilityMeasure (Measure.pi fun _ : Fin B ↦ cpResampleMeasure s₀)
          infer_instance⟩
      refine Measure.ext_of_singleton fun ⟨s₀, sStar⟩ ↦ ?_
      rw [Measure.map_apply hψ_meas (measurableSet_singleton _),
        cpJointMeasure_def, compProd_ofFunOfCountable_pi_singleton _ B cpResampleMeasure]
      have hpre : ψ ⁻¹' {(s₀, sStar)} =
          {e.symm s₀} ×ˢ (Set.univ.pi fun b : Fin B ↦ (applyStratumPerm s₀) ⁻¹' {sStar b}) := by
        ext ⟨zx, g⟩
        simp only [ψ, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
          Set.mem_prod, Set.mem_pi, Set.mem_univ, true_implies]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1, e.symm_apply_apply], fun b ↦ ?_⟩,
          fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hb := congrFun h2 b
          rwa [h1] at hb
        · subst h1
          simp only [e.apply_symm_apply, true_and]
          ext b : 1
          exact h2 b
      rw [hpre, Measure.compProd_apply_prod (measurableSet_singleton _)
        (Set.Countable.measurableSet (Set.to_countable _)), lintegral_singleton]
      have hbase : P.map (fun ω ↦ (Z_vec ω, XY_vec ω)) {e.symm s₀} =
          (Measure.pi fun _ : Fin n ↦ p.toMeasure) {s₀} := by
        rw [← hS₀_law, Measure.map_apply (hZ_vec.prodMk hXY_vec) (measurableSet_singleton _),
          Measure.map_apply hS₀_meas (measurableSet_singleton _)]
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h]; rfl⟩
        have h' := congrArg e h
        simpa [e, Z_vec, XY_vec, S₀, q] using h'
      have hker :
          (κ_unif.prodMkRight (Fin n → 𝒳 × 𝒴) (e.symm s₀))
            (Set.univ.pi fun b : Fin B ↦ (applyStratumPerm s₀) ⁻¹' {sStar b}) =
            ∏ b : Fin B, cpResampleMeasure s₀ {sStar b} := by
        let z₀ : Fin n → 𝒵 := fun i ↦ (s₀ i).2.2
        have : Nonempty (stratumPerms z₀) := ⟨1⟩
        have : IsProbabilityMeasure
            (ProbabilityTheory.uniformOn (Set.univ : Set (stratumPerms z₀))) :=
          ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
        change ((Measure.pi fun _ : Fin B ↦
            ProbabilityTheory.uniformOn (Set.univ : Set (stratumPerms z₀))).map
            (fun g b ↦ (g b).1))
            (Set.univ.pi fun b : Fin B ↦ (applyStratumPerm s₀) ⁻¹' {sStar b}) = _
        rw [Measure.map_apply (measurable_of_countable _)
            (Set.Countable.measurableSet (Set.to_countable _)),
          show (fun (g : Fin B → stratumPerms z₀) (b : Fin B) ↦ (g b).1) ⁻¹'
              (Set.univ.pi fun b : Fin B ↦ (applyStratumPerm s₀) ⁻¹' {sStar b}) =
              Set.univ.pi fun b : Fin B ↦
                (fun π : stratumPerms z₀ ↦ applyStratumPerm s₀ π.1) ⁻¹' {sStar b} by ext; simp,
          Measure.pi_pi]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [cpResampleMeasure_eq_map_uniformOn,
          Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
      rw [hbase, hker, mul_comm]
    have hm : Measurable (fun ω ↦ (S₀ ω, fun b i ↦ (X (π b ω i) ω, Y i ω, Z i ω))) :=
      hS₀_meas.prodMk (Measurable.of_eval fun b ↦ Measurable.of_eval fun i ↦
        ((measurable_of_countable
            (fun p : Equiv.Perm (Fin n) × (Fin n → 𝒳) ↦ p.2 (p.1 i))).comp
          ((hπ b).prodMk (Measurable.of_eval hX))).prodMk ((hY i).prodMk (hZ i)))
    rw [measureReal_def,
      show {ω | resampledPValue T (fun i ↦ (X i ω, Y i ω, Z i ω))
          (fun b i ↦ (X (π b ω i) ω, Y i ω, Z i ω)) ≤ α} =
          (fun ω ↦ (S₀ ω, fun b i ↦ (X (π b ω i) ω, Y i ω, Z i ω))) ⁻¹'
            {q | resampledPValue T q.1 q.2 ≤ α} from rfl,
      ← Measure.map_apply hm (Set.Countable.measurableSet (Set.to_countable _)),
      hjoint_law, ← measureReal_def]
    exact measureReal_resampledPValue_cpJointMeasure_le hci_p T hα

end ConditionalPermutationValidity

end Papers.arxiv_2210_01516

end
