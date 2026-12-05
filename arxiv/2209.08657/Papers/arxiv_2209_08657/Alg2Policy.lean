module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.DualConcentration
public import Papers.arxiv_2209_08657.RegretDefinitions

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Marginal Survival Lipschitzness, Geometric Epoch Schedule, and Algorithm 2 Policy

First half of the formalization of Algorithm 2 (Dynamic Learning Algorithm) and Theorem
`\ref{7.2}` from Owen Shen, *Online Regenerative Learning* (`arXiv:2209.08657v1`), under
standard Lean axioms:

- Marginal conditional survival Lipschitzness `IsRegenerativeOLP.value_condDistrib_lipschitz` at
  any step `s : ℕ`, proved by disintegrating the cycle-arrival partition of `P.value s` into a
  finite convex mixture of within-cycle conditional distributions.
- Geometric epoch schedule (`alg2NumEpochs`, `alg2Delta`, `alg2EpochStart`, `alg2EpochIdx`) and
  Algorithm 2 (`alg2EpochPrice`, `alg2Policy`, together with the literal warmup-zero action rule
  `alg2LiteralAction`, `alg2LiteralRev`, `alg2LiteralRegret`, `alg2LiteralLeftover`,
  `alg2LiteralDepletion`) and their Borel measurability and feasibility APIs.

## Main declarations
- Marginal survival Lipschitzness: `IsRegenerativeOLP.value_condDistrib_lipschitz`.
- Geometric schedule & Algorithm 2: `alg2NumEpochs`, `alg2Delta`, `alg2EpochStart`,
  `alg2EpochIdx`, `alg2EpochPrice`, `alg2Policy`, `alg2LiteralAction`, `alg2LiteralRev`,
  `alg2LiteralRegret`, `alg2LiteralLeftover`, `alg2LiteralDepletion`.

## Source correspondence
- `main.tex` (`arXiv:2209.08657v1`):
  - Standing Assumption 2*(b) extended to step `s`:
    `IsRegenerativeOLP.value_condDistrib_lipschitz`.
  - Algorithm 2 (`\label{alg:2}`, L714–750): `alg2NumEpochs`, `alg2Delta`, `alg2EpochStart`,
    `alg2EpochIdx`, `alg2EpochPrice`, `alg2Policy`, `alg2LiteralAction`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Marginal Conditional Survival Lipschitzness -/

section ValueCondDistribLipschitz

private def smulKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (c : ℝ≥0∞) (η : Kernel α β) : Kernel α β where
  toFun a := c • η a
  measurable' := Measure.measurable_of_measurable_coe _ fun _ hs ↦ by
    simp_rw [_root_.smul_apply, smul_eq_mul]; exact measurable_const.mul (η.measurable_coe hs)

private lemma isFiniteKernel_smulKernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {c : ℝ≥0∞} (hc : c ≠ ∞) (η : Kernel α β) [IsFiniteKernel η] :
    IsFiniteKernel (smulKernel c η) :=
  ⟨⟨c * η.bound, ENNReal.mul_lt_top hc.lt_top η.bound_lt_top, fun a ↦ by
    change (c • η a) Set.univ ≤ c * η.bound; rw [_root_.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (η.measure_le_bound a Set.univ) zero_le⟩⟩

private lemma isFiniteKernel_finsetSum {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (I : Finset ι) (κ : ι → Kernel α β) (hκ : ∀ i ∈ I, IsFiniteKernel (κ i)) :
    IsFiniteKernel (∑ i ∈ I, κ i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using isFiniteKernel_zero α β
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; have := hκ a (Finset.mem_insert_self _ _)
    have := ih fun i hi ↦ hκ i (Finset.mem_insert_of_mem hi); infer_instance

/-- **Marginal conditional survival Lipschitzness** at step `s`: under `IsRegenerativeOLP`, the
regular conditional survival distribution of `(P.value s ·).2` given `(P.value s ·).1 = x` is
`muDens`-Lipschitz in `⟪x, q⟫` around `pStar` on `omegaP d_under rbar`. -/
theorem IsRegenerativeOLP.value_condDistrib_lipschitz {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m T : ℕ}
    {P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T}
    {d pStar : EuclideanSpace ℝ (Fin m)} {d_under d_bar rbar abar lamMin lamDens muDens : ℝ}
    (hOLP : IsRegenerativeOLP P d pStar d_under d_bar rbar abar lamMin lamDens muDens) (s : ℕ) :
    ∀ q ∈ omegaP d_under rbar,
      ∀ᵐ x ∂(μ.map fun ω ↦ (P.value s ω).1),
        |((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
          ((condDistrib (fun ω ↦ (P.value s ω).2) (fun ω ↦ (P.value s ω).1) μ x)
            (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤ muDens * |⟪x, q - pStar⟫_ℝ| := by
  classical
  intro q hq
  let I : Finset (ℕ × ℕ) := (Finset.range (s + 1)) ×ˢ (Finset.Icc 1 T)
  let B (k i : ℕ) : Set Ω := {ω | P.arrivalTime k ω + (i - 1) = s}
  let C (k i : ℕ) : Set Ω := {ω | i ≤ P.cycleLen k ω}
  let A (k i : ℕ) : Set Ω := B k i ∩ C k i
  let C_seq (j : ℕ) (ω : Ω) := (P.cycleLen j ω, P.cycleVal j ω)
  have hC_seq_m (j : ℕ) : Measurable (C_seq j) :=
    (P.measurable_cycleLen j).prodMk (P.measurable_cycleVal j)
  have hB_block (k i : ℕ) :
      MeasurableSet[TauCeti.Probability.blockSigma C_seq (Set.Iio k)] (B k i) := by
    have hmap : Measurable[TauCeti.Probability.blockSigma C_seq (Set.Iio k)]
        (fun ω (j : Fin k) ↦ P.cycleLen j.1 ω) :=
      (@measurable_pi_iff Ω (Fin k) (fun _ ↦ ℕ)
        (TauCeti.Probability.blockSigma C_seq (Set.Iio k)) _).mpr fun j ↦ measurable_fst.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := C_seq) (S := Set.Iio k) j.2)
    have harr_m : Measurable[TauCeti.Probability.blockSigma C_seq (Set.Iio k)] (P.arrivalTime k) :=
      (funext fun ω ↦ by
        simp only [Function.comp_apply, P.arrivalTime_def]
        exact (Fin.sum_univ_eq_sum_range (fun j ↦ P.cycleLen j ω) k).symm :
        P.arrivalTime k = (fun x : Fin k → ℕ ↦ ∑ j : Fin k, x j) ∘
          fun ω (j : Fin k) ↦ P.cycleLen j.1 ω) ▸
        (@measurable_of_countable (Fin k → ℕ) ℕ _ _ _ _ _).comp hmap
    exact (harr_m.add measurable_const) (measurableSet_singleton s)
  have hB_m (k i : ℕ) : MeasurableSet (B k i) :=
    TauCeti.Probability.blockSigma_le (Set.Iio k) (fun j _ ↦ hC_seq_m j) _ (hB_block k i)
  have hC_m (k i : ℕ) : MeasurableSet (C k i) :=
    measurableSet_le measurable_const (P.measurable_cycleLen k)
  have hA_m (k i : ℕ) : MeasurableSet (A k i) := (hB_m k i).inter (hC_m k i)
  have hval_on {k i : ℕ} {ω : Ω} (hi : 1 ≤ i) (hω : ω ∈ A k i) :
      P.renewalCount s ω = k ∧ P.value s ω = P.cycleVal k ω (i - 1) := by
    have h1 : P.arrivalTime k ω + (i - 1) = s := hω.1
    have h2 : i ≤ P.cycleLen k ω := hω.2
    have hrc : P.renewalCount s ω = k :=
      P.renewalCount_eq_iff.mpr ⟨by omega, by rw [P.arrivalTime_succ]; omega⟩
    refine ⟨hrc, ?_⟩; rw [P.value_def, hrc]; congr 1; omega
  have hcover (ω : Ω) : ∃ p ∈ I, ω ∈ A p.1 p.2 := by
    set k := P.renewalCount s ω; set i := (s - P.arrivalTime k ω) + 1
    have hbd := P.arrivalTime_renewalCount_succ_bounds s ω
    change P.arrivalTime k ω ≤ s ∧ s < P.arrivalTime (k + 1) ω at hbd
    rw [P.arrivalTime_succ] at hbd
    have hi_le : i ≤ P.cycleLen k ω := by dsimp [i]; omega
    exact ⟨(k, i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (P.renewalCount_le s ω)), Finset.mem_Icc.mpr ⟨by dsimp [i]; omega,
      hi_le.trans (P.cycleLen_le k ω)⟩⟩, ⟨by dsimp [B, i]; omega, hi_le⟩⟩
  have hdisj : (I : Set (ℕ × ℕ)).PairwiseDisjoint (fun p ↦ A p.1 p.2) := by
    rintro ⟨k₁, i₁⟩ hp₁ ⟨k₂, i₂⟩ hp₂ hne
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have hi₁ : 1 ≤ i₁ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁).2).1
    have hi₂ : 1 ≤ i₂ := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₂).2).1
    have hk : k₁ = k₂ := (hval_on hi₁ h1).1.symm.trans (hval_on hi₂ h2).1
    subst hk; have h11 : P.arrivalTime k₁ ω + (i₁ - 1) = s := h1.1
    have h21 : P.arrivalTime k₁ ω + (i₂ - 1) = s := h2.1
    exact hne (Prod.ext rfl (by omega))
  have hA_sum : ∑ p ∈ I, μ (A p.1 p.2) = 1 := by
    have hunion : (⋃ p ∈ I, A p.1 p.2) = Set.univ := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      let ⟨p, hp, hω⟩ := hcover ω; exact ⟨p, hp, hω⟩
    rw [← measure_biUnion_finset hdisj (fun p _ ↦ hA_m p.1 p.2), hunion, measure_univ]
  have hA_mul (k i : ℕ) : μ (A k i) = μ (B k i) * μ (C 0 i) := by
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint P.iIndepFun_cycle hC_seq_m
      (Set.Iio_disjoint_Ici (a := k) le_rfl)
    have hC_block : MeasurableSet[TauCeti.Probability.blockSigma C_seq (Set.Ici k)] (C k i) :=
      (measurable_fst.comp (TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := C_seq) (S := Set.Ici k) (Set.mem_Ici.mpr le_rfl)))
        (measurableSet_le measurable_const measurable_id)
    rw [(hind.indepSet_of_measurableSet (hB_block k i) hC_block).measure_inter_eq_mul]
    exact congrArg (μ (B k i) * ·) ((P.identDistrib_cycle k).measure_mem_eq (s := {z | i ≤ z.1})
      (measurableSet_le measurable_const measurable_fst))
  let X_s (ω : Ω) := (P.value s ω).1; let Y_s (ω : Ω) := (P.value s ω).2
  have hXs_m : Measurable X_s := measurable_fst.comp (P.measurable_value s)
  have hYs_m : Measurable Y_s := measurable_snd.comp (P.measurable_value s)
  let ν₀ := μ.map X_s
  let X0 (i : ℕ) (ω : Ω) := (P.cycleVal 0 ω (i - 1)).1
  let Y0 (i : ℕ) (ω : Ω) := (P.cycleVal 0 ω (i - 1)).2
  have hX0_m (i : ℕ) : Measurable (X0 i) :=
    measurable_fst.comp ((measurable_pi_apply (i - 1)).comp (P.measurable_cycleVal 0))
  have hY0_m (i : ℕ) : Measurable (Y0 i) :=
    measurable_snd.comp ((measurable_pi_apply (i - 1)).comp (P.measurable_cycleVal 0))
  have hX0_map (i : ℕ) : μ.map (X0 i) = ν₀ :=
    (hOLP.hfst_ident (i - 1)).map_eq.trans (hOLP.value_fst_iid.2 s).map_eq.symm
  let Ipos := I.filter fun p ↦ μ (A p.1 p.2) ≠ 0
  have hIpos_sum : ∑ p ∈ Ipos, μ (A p.1 p.2) = 1 := by
    rw [Finset.sum_filter_of_ne (fun _ _ hp0 ↦ hp0), hA_sum]
  let κ : Kernel (EuclideanSpace ℝ (Fin m)) ℝ :=
    ∑ p ∈ Ipos, smulKernel (μ (A p.1 p.2)) (condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2])
  have hκ_fin : IsFiniteKernel κ :=
    isFiniteKernel_finsetSum Ipos _ fun _ _ ↦ isFiniteKernel_smulKernel (measure_ne_top μ _) _
  have hcomp_eq : μ.map (fun ω ↦ (X_s ω, Y_s ω)) = ν₀ ⊗ₘ κ := by
    have : IsProbabilityMeasure (μ.map fun ω ↦ (X_s ω, Y_s ω)) :=
      ⟨by rw [Measure.map_apply (hXs_m.prodMk hYs_m) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
    refine Measure.ext_prod fun {S U} hS hU ↦ ?_
    rw [Measure.map_apply (hXs_m.prodMk hYs_m) (hS.prod hU), Measure.compProd_apply_prod hS hU]
    have hpre_eq : (fun ω ↦ (X_s ω, Y_s ω)) ⁻¹' (S ×ˢ U) =
        ⋃ p ∈ I, A p.1 p.2 ∩ ((fun ω ↦ (X_s ω, Y_s ω)) ⁻¹' (S ×ˢ U)) := by
      ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h ↦ let ⟨p, hp, hω⟩ := hcover ω; ⟨p, hp, hω, h⟩, fun ⟨_, _, _, h⟩ ↦ h⟩
    rw [hpre_eq, measure_biUnion_finset (fun p hp q hq hne ↦ (hdisj hp hq hne).mono
      Set.inter_subset_left Set.inter_subset_left) fun p _ ↦
      (hA_m p.1 p.2).inter ((hXs_m.prodMk hYs_m) (hS.prod hU))]
    have h_term (p : ℕ × ℕ) (hp : p ∈ I) :
        μ (A p.1 p.2 ∩ ((fun ω ↦ (X_s ω, Y_s ω)) ⁻¹' (S ×ˢ U))) =
          μ (A p.1 p.2) * ∫⁻ x in S, condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x U ∂ν₀ := by
      by_cases hp0 : μ (A p.1 p.2) = 0
      · rw [measure_mono_null Set.inter_subset_left hp0, hp0, zero_mul]
      · have hi1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
        have hC0_ne : μ (C 0 p.2) ≠ 0 := fun hc0 ↦ hp0 (by rw [hA_mul, hc0, mul_zero])
        have hC0_top : μ (C 0 p.2) ≠ ∞ := measure_ne_top μ _
        have : IsProbabilityMeasure μ[|C 0 p.2] :=
          ⟨by rw [cond_apply (hC_m 0 p.2), Set.inter_univ, ENNReal.inv_mul_cancel hC0_ne hC0_top]⟩
        have hcond_mapX : μ[|C 0 p.2].map (X0 p.2) = ν₀ := by
          ext T_m hT_m; rw [Measure.map_apply (hX0_m p.2) hT_m, cond_apply (hC_m 0 p.2)]
          have hinter := ((P.fst_cycle_indep hOLP.hfst_ident hOLP.hfst_indep_len).1 0
            (p.2 - 1)).measure_inter_preimage_eq_mul {n : ℕ | p.2 ≤ n} T_m
            MeasurableSet.of_discrete hT_m
          change μ (C 0 p.2 ∩ X0 p.2 ⁻¹' T_m) = μ (C 0 p.2) * μ (X0 p.2 ⁻¹' T_m) at hinter
          rw [hinter, ← mul_assoc, ENNReal.inv_mul_cancel hC0_ne hC0_top, one_mul,
            ← Measure.map_apply (hX0_m p.2) hT_m, hX0_map]
        have hprod_eq : (ν₀ ⊗ₘ condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2]) (S ×ˢ U) =
            (μ (C 0 p.2))⁻¹ * μ (C 0 p.2 ∩ ((fun ω ↦ (X0 p.2 ω, Y0 p.2 ω)) ⁻¹' (S ×ˢ U))) := by
          rw [← hcond_mapX, compProd_map_condDistrib (hX0_m p.2).aemeasurable
            (hY0_m p.2).aemeasurable, Measure.map_apply ((hX0_m p.2).prodMk (hY0_m p.2))
            (hS.prod hU), cond_apply (hC_m 0 p.2)]
        rw [Measure.compProd_apply_prod hS hU] at hprod_eq
        rw [hprod_eq, hA_mul p.1 p.2, mul_assoc, ← mul_assoc (μ (C 0 p.2)),
          ENNReal.mul_inv_cancel hC0_ne hC0_top, one_mul]
        let D : Set (ℕ × (ℕ → EuclideanSpace ℝ (Fin m) × ℝ)) :=
          {z | p.2 ≤ z.1 ∧ (z.2 (p.2 - 1)).1 ∈ S ∧ (z.2 (p.2 - 1)).2 ∈ U}
        have hD_m : MeasurableSet D := (measurableSet_le measurable_const measurable_fst).inter
          (((measurable_fst.comp ((measurable_pi_apply (p.2 - 1)).comp measurable_snd)) hS).inter
            ((measurable_snd.comp ((measurable_pi_apply (p.2 - 1)).comp measurable_snd)) hU))
        have hLHS_eq : A p.1 p.2 ∩ ((fun ω ↦ (X_s ω, Y_s ω)) ⁻¹' (S ×ˢ U)) =
            B p.1 p.2 ∩ (C_seq p.1 ⁻¹' D) := by
          ext ω; constructor
          · rintro ⟨hAω, hSU⟩; refine ⟨hAω.1, hAω.2, ?_⟩
            change (P.cycleVal p.1 ω (p.2 - 1)).1 ∈ S ∧ (P.cycleVal p.1 ω (p.2 - 1)).2 ∈ U
            rw [← (hval_on hi1 hAω).2]; exact hSU
          · rintro ⟨hBω, hCω, hSU⟩; refine ⟨⟨hBω, hCω⟩, ?_⟩
            change (P.value s ω).1 ∈ S ∧ (P.value s ω).2 ∈ U
            rw [(hval_on hi1 ⟨hBω, hCω⟩).2]; exact hSU
        have hE0_eq : C 0 p.2 ∩ ((fun ω ↦ (X0 p.2 ω, Y0 p.2 ω)) ⁻¹' (S ×ˢ U)) =
            C_seq 0 ⁻¹' D := by ext ω; simp [C, C_seq, D, X0, Y0, Set.mem_prod]
        have hind := TauCeti.Probability.indep_blockSigma_of_disjoint P.iIndepFun_cycle hC_seq_m
          (Set.Iio_disjoint_Ici (a := p.1) le_rfl)
        rw [hLHS_eq, hE0_eq, (hind.indepSet_of_measurableSet (hB_block p.1 p.2)
          ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := C_seq) (S := Set.Ici p.1)
            (Set.mem_Ici.mpr le_rfl)) hD_m)).measure_inter_eq_mul,
          (P.identDistrib_cycle p.1).measure_mem_eq hD_m]
    rw [Finset.sum_congr rfl h_term, (Finset.sum_filter_of_ne (p := fun p : ℕ × ℕ ↦
      μ (A p.1 p.2) ≠ 0) fun _ _ hne ↦ left_ne_zero_of_mul hne).symm]
    have hmul_lint (p : ℕ × ℕ) : μ (A p.1 p.2) *
        ∫⁻ x in S, condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x U ∂ν₀ =
        ∫⁻ x in S, smulKernel (μ (A p.1 p.2))
          (condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2]) x U ∂ν₀ := by
      rw [← lintegral_const_mul _ ((condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2]).measurable_coe hU)]
      exact lintegral_congr fun x ↦ by
        change _ = (μ (A p.1 p.2) • condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) U
        rw [_root_.smul_apply, smul_eq_mul]
    simp_rw [hmul_lint]
    rw [← lintegral_finsetSum _ fun p _ ↦ (smulKernel (μ (A p.1 p.2))
      (condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2])).measurable_coe hU]
    exact lintegral_congr fun x ↦ (Kernel.finsetSum_apply' Ipos _ x U).symm
  have hcd_eq :=
    condDistrib_ae_eq_of_measure_eq_compProd hXs_m.aemeasurable hYs_m.aemeasurable hcomp_eq
  have hae_dens : ∀ᵐ x ∂ν₀, ∀ p ∈ Ipos,
      |((condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
        ((condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal| ≤
        muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ| :=
    (ae_ball_iff Ipos.countable_toSet).mpr fun p hp ↦ by
      have hC0_ne : μ (C 0 p.2) ≠ 0 := fun hc0 ↦
        (Finset.mem_filter.mp hp).2 (by rw [hA_mul, hc0, mul_zero])
      have hd_p := hOLP.hdens p.2 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2 hC0_ne q hq
      rw [show (μ.map fun ω ↦ (P.cycleVal 0 ω (p.2 - 1)).1) = ν₀ from hX0_map p.2] at hd_p
      exact hd_p.mono fun _ hx ↦ hx.2
  filter_upwards [hcd_eq, hae_dens] with x hx_cd hx_dens
  rw [hx_cd]
  have hsum_eval (U : Set ℝ) : (κ x U).toReal = ∑ p ∈ Ipos,
      (μ (A p.1 p.2)).toReal * ((condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) U).toReal := by
    dsimp only [κ]; rw [Kernel.finsetSum_apply', ENNReal.toReal_sum fun p _ ↦ by
      change (μ (A p.1 p.2) • condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) U ≠ ∞
      rw [_root_.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top (measure_ne_top μ _) (measure_ne_top _ _)]
    exact Finset.sum_congr rfl fun p _ ↦ by
      change ((μ (A p.1 p.2) • condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) U).toReal = _
      rw [_root_.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
  have hsum_toReal : ∑ p ∈ Ipos, (μ (A p.1 p.2)).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun p _ ↦ measure_ne_top μ _), hIpos_sum, ENNReal.toReal_one]
  rw [hsum_eval _, hsum_eval _, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ p ∈ Ipos, |(μ (A p.1 p.2)).toReal *
          ((condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) (Set.Ioi ⟪x, q⟫_ℝ)).toReal -
        (μ (A p.1 p.2)).toReal *
          ((condDistrib (Y0 p.2) (X0 p.2) μ[|C 0 p.2] x) (Set.Ioi ⟪x, pStar⟫_ℝ)).toReal|
      ≤ ∑ p ∈ Ipos, (μ (A p.1 p.2)).toReal * (muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :=
        Finset.sum_le_sum fun p hp ↦ by
          rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hx_dens p hp) ENNReal.toReal_nonneg
    _ = (∑ p ∈ Ipos, (μ (A p.1 p.2)).toReal) * (muDens * |⟪x, q⟫_ℝ - ⟪x, pStar⟫_ℝ|) :=
        (Finset.sum_mul _ _ _).symm
    _ = muDens * |⟪x, q - pStar⟫_ℝ| := by rw [hsum_toReal, one_mul, inner_sub_right]

end ValueCondDistribLipschitz

/-! ### 2. Geometric Epoch Schedule and Algorithm 2 -/

section Alg2ScheduleAndPolicy

/-- Number of geometric epochs `L = ⌈log₂ n⌉` (`Nat.clog 2 n`) for Algorithm 2. -/
def alg2NumEpochs (n : ℕ) : ℕ := Nat.clog 2 n

theorem alg2NumEpochs_def (n : ℕ) : alg2NumEpochs n = Nat.clog 2 n := by rfl

theorem one_le_alg2NumEpochs {n : ℕ} (hn : 2 ≤ n) : 1 ≤ alg2NumEpochs n :=
  Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt (Nat.clog_pos (by norm_num) (by omega)))

theorem two_le_alg2NumEpochs {n : ℕ} (hn : 3 ≤ n) : 2 ≤ alg2NumEpochs n := by
  by_contra! hlt
  have h1 := (Nat.le_pow_clog (b := 2) (by norm_num) n).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp hlt))
  norm_num at h1; omega

theorem le_two_pow_alg2NumEpochs (n : ℕ) : n ≤ 2 ^ alg2NumEpochs n :=
  Nat.le_pow_clog (by norm_num) n

private lemma two_pow_alg2NumEpochs_sub_one_lt {n : ℕ} (hn : 2 ≤ n) :
    2 ^ (alg2NumEpochs n - 1) < n :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt (one_le_alg2NumEpochs hn) one_pos)

theorem alg2NumEpochs_le_three_log {n : ℕ} (hn : 3 ≤ n) :
    (alg2NumEpochs n : ℝ) ≤ 3 * Real.log n := by
  have hL := two_le_alg2NumEpochs hn
  have hpow : (2 : ℝ) ^ (alg2NumEpochs n - 1 : ℕ) < (n : ℝ) := by
    exact_mod_cast two_pow_alg2NumEpochs_sub_one_lt (by omega)
  have hlog : ((alg2NumEpochs n - 1 : ℕ) : ℝ) * Real.log 2 < Real.log n := by
    rw [← Real.log_pow]; exact Real.log_lt_log (by positivity) hpow
  have hL_le : (alg2NumEpochs n : ℝ) ≤ 2 * ((alg2NumEpochs n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : alg2NumEpochs n ≤ 2 * (alg2NumEpochs n - 1))
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  nlinarith [Real.log_two_gt_d9, show (0 : ℝ) ≤ ((alg2NumEpochs n - 1 : ℕ) : ℝ) from
    Nat.cast_nonneg _]

/-- Geometric epoch ratio `δ = n ^ (1 / L)` with `L = alg2NumEpochs n`. -/
def alg2Delta (n : ℕ) : ℝ := (n : ℝ) ^ (1 / (alg2NumEpochs n : ℝ))

theorem alg2Delta_def (n : ℕ) : alg2Delta n = (n : ℝ) ^ (1 / (alg2NumEpochs n : ℝ)) := by rfl

theorem one_lt_alg2Delta {n : ℕ} (hn : 2 ≤ n) : 1 < alg2Delta n := by
  have hL : (0 : ℝ) < (alg2NumEpochs n : ℝ) := Nat.cast_pos.mpr (one_le_alg2NumEpochs hn)
  exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by positivity)

theorem alg2Delta_le_two {n : ℕ} (hn : 2 ≤ n) : alg2Delta n ≤ 2 := by
  have hL : (0 : ℝ) < (alg2NumEpochs n : ℝ) := Nat.cast_pos.mpr (one_le_alg2NumEpochs hn)
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (alg2NumEpochs n : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast le_two_pow_alg2NumEpochs n
  calc alg2Delta n ≤ ((2 : ℝ) ^ (alg2NumEpochs n : ℝ)) ^ (1 / (alg2NumEpochs n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity)
    _ = 2 := by rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hL.ne', Real.rpow_one]

theorem alg2Delta_pow_alg2NumEpochs {n : ℕ} (hn : 2 ≤ n) :
    alg2Delta n ^ alg2NumEpochs n = (n : ℝ) := by
  have hL : (0 : ℝ) < (alg2NumEpochs n : ℝ) := Nat.cast_pos.mpr (one_le_alg2NumEpochs hn)
  rw [alg2Delta_def, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    one_div_mul_cancel hL.ne', Real.rpow_one]

theorem sqrt_two_le_alg2Delta {n : ℕ} (hn : 3 ≤ n) : Real.sqrt 2 ≤ alg2Delta n := by
  have hL := two_le_alg2NumEpochs hn
  have hL_pos : (0 : ℝ) < (alg2NumEpochs n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (2 : ℝ) ^ (alg2NumEpochs n - 1 : ℕ) < (n : ℝ) := by
    exact_mod_cast two_pow_alg2NumEpochs_sub_one_lt (by omega)
  have hhalf : (1 / 2 : ℝ) ≤ ((alg2NumEpochs n - 1 : ℕ) : ℝ) / (alg2NumEpochs n : ℝ) :=
    (div_le_div_iff₀ (by norm_num) hL_pos).mpr
      (by exact_mod_cast (by omega : 1 * alg2NumEpochs n ≤ (alg2NumEpochs n - 1) * 2))
  calc Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
    _ ≤ (2 : ℝ) ^ (((alg2NumEpochs n - 1 : ℕ) : ℝ) / (alg2NumEpochs n : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hhalf
    _ = ((2 : ℝ) ^ (alg2NumEpochs n - 1 : ℕ)) ^ (1 / (alg2NumEpochs n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div]
    _ ≤ (n : ℝ) ^ (1 / (alg2NumEpochs n : ℝ)) :=
        Real.rpow_le_rpow (by positivity) hpow.le (by positivity)

/-- Epoch boundary `alg2EpochStart n k`: `0` at `k = 0`, and `min ⌊δ ^ k⌋ n` for `k ≥ 1`. -/
def alg2EpochStart (n k : ℕ) : ℕ :=
  if k = 0 then 0 else min (Nat.floor ((alg2Delta n) ^ k)) n

theorem alg2EpochStart_def (n k : ℕ) :
    alg2EpochStart n k = if k = 0 then 0 else min (Nat.floor ((alg2Delta n) ^ k)) n := by rfl

@[simp] theorem alg2EpochStart_zero (n : ℕ) : alg2EpochStart n 0 = 0 := by rfl

theorem alg2EpochStart_mono {n : ℕ} (hn : 2 ≤ n) : Monotone (alg2EpochStart n) := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha; exact Nat.zero_le _
  · have hb : b ≠ 0 := by omega
    simp only [alg2EpochStart_def, ha, hb, ↓reduceIte]
    exact min_le_min (Nat.floor_mono (pow_le_pow_right₀ (one_lt_alg2Delta hn).le hab)) le_rfl

theorem alg2EpochStart_lt {n k : ℕ} (hn : 2 ≤ n) (hk : k < alg2NumEpochs n) :
    alg2EpochStart n k < n := by
  by_cases hk0 : k = 0
  · subst hk0; simp; omega
  · simp only [alg2EpochStart_def, hk0, ↓reduceIte]
    have hpow : alg2Delta n ^ k < (n : ℝ) := by
      rw [← alg2Delta_pow_alg2NumEpochs hn]; exact pow_lt_pow_right₀ (one_lt_alg2Delta hn) hk
    exact min_lt_of_left_lt ((Nat.floor_lt (pow_nonneg (zero_le_one.trans
      (one_lt_alg2Delta hn).le) k)).mpr hpow)

theorem one_le_alg2EpochStart {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : 1 ≤ alg2EpochStart n k := by
  have hk0 : k ≠ 0 := by omega
  simp only [alg2EpochStart_def, hk0, ↓reduceIte]
  exact le_min (Nat.le_floor (by exact_mod_cast one_le_pow₀ (one_lt_alg2Delta hn).le)) (by omega)

theorem alg2EpochStart_le_self (n k : ℕ) : alg2EpochStart n k ≤ n := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp [alg2EpochStart_def, hk0]

theorem alg2EpochStart_alg2NumEpochs {n : ℕ} (hn : 2 ≤ n) :
    alg2EpochStart n (alg2NumEpochs n) = n := by
  have hne : alg2NumEpochs n ≠ 0 := Nat.ne_of_gt (one_le_alg2NumEpochs hn)
  simp only [alg2EpochStart_def, hne, ↓reduceIte, alg2Delta_pow_alg2NumEpochs hn,
    Nat.floor_natCast, min_self]

theorem alg2EpochStart_one_le_two (n : ℕ) : alg2EpochStart n 1 ≤ 2 := by
  by_cases hn2 : 2 ≤ n
  · simp only [alg2EpochStart_def, one_ne_zero, ↓reduceIte, pow_one]
    exact (min_le_left _ _).trans (Nat.floor_le_of_le (alg2Delta_le_two hn2))
  · simp only [alg2EpochStart_def, one_ne_zero, ↓reduceIte]
    exact (min_le_right _ _).trans (by omega)

private def alg2EpochIdxNat (n t : ℕ) : ℕ :=
  ((Finset.range (alg2NumEpochs n)).filter fun k ↦ alg2EpochStart n k ≤ t).sup id

private lemma alg2EpochIdx_sup_mem {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    alg2EpochIdxNat n t ∈
      (Finset.range (alg2NumEpochs n)).filter fun k ↦ alg2EpochStart n k ≤ t := by
  let S := (Finset.range (alg2NumEpochs n)).filter fun k ↦ alg2EpochStart n k ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (one_le_alg2NumEpochs hn), by simp⟩⟩
  change S.sup id ∈ S
  rw [le_antisymm (Finset.sup_le fun k hk ↦ Finset.le_max' S k hk)
    (Finset.le_sup (f := id) (Finset.max'_mem S hS))]
  exact Finset.max'_mem S hS

/-- Active epoch index `k : Fin (alg2NumEpochs n)` at step `t` for `2 ≤ n`. -/
def alg2EpochIdx (n : ℕ) (hn : 2 ≤ n) (t : ℕ) : Fin (alg2NumEpochs n) :=
  ⟨alg2EpochIdxNat n t, Finset.mem_range.mp (Finset.mem_filter.mp (alg2EpochIdx_sup_mem hn t)).1⟩

theorem alg2EpochIdx_val_def {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (alg2EpochIdx n hn t).1 =
      ((Finset.range (alg2NumEpochs n)).filter fun k ↦ alg2EpochStart n k ≤ t).sup id := by rfl

theorem alg2EpochStart_alg2EpochIdx_le {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    alg2EpochStart n (alg2EpochIdx n hn t).1 ≤ t :=
  (Finset.mem_filter.mp (alg2EpochIdx_sup_mem hn t)).2

theorem alg2EpochIdx_eq_zero_of_lt {n t : ℕ} (hn : 2 ≤ n) (ht : t < alg2EpochStart n 1) :
    (alg2EpochIdx n hn t).1 = 0 := by
  by_contra hne
  exact absurd ((alg2EpochStart_mono hn (Nat.one_le_iff_ne_zero.mpr hne)).trans
    (alg2EpochStart_alg2EpochIdx_le hn t)) (not_le.mpr ht)

theorem one_le_alg2EpochIdx {n t : ℕ} (hn : 3 ≤ n) (ht : alg2EpochStart n 1 ≤ t) :
    1 ≤ (alg2EpochIdx n (by omega) t).1 := by
  rw [alg2EpochIdx_val_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by have := two_le_alg2NumEpochs hn; omega), ht⟩)

theorem lt_alg2EpochStart_alg2EpochIdx_succ {n t : ℕ} (hn : 2 ≤ n) :
    t < alg2EpochStart n ((alg2EpochIdx n hn t).1 + 1) ∨
      (alg2EpochIdx n hn t).1 + 1 = alg2NumEpochs n := by
  by_cases htop : (alg2EpochIdx n hn t).1 + 1 = alg2NumEpochs n
  · exact .inr htop
  · refine .inl ?_; by_contra! hle
    have hsup : (alg2EpochIdx n hn t).1 + 1 ≤ (alg2EpochIdx n hn t).1 := by
      rw [alg2EpochIdx_val_def]
      exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (lt_of_le_of_ne (alg2EpochIdx n hn t).2 htop), hle⟩)
    omega

theorem lt_alg2EpochStart_succ_of_lt {n : ℕ} (hn : 2 ≤ n) {t : ℕ} (ht : t < n) :
    t < alg2EpochStart n ((alg2EpochIdx n hn t).1 + 1) := by
  rcases lt_alg2EpochStart_alg2EpochIdx_succ (t := t) hn with hlt | htop
  · exact hlt
  · rw [htop, alg2EpochStart_alg2NumEpochs hn]; exact ht

/-- **Algorithm 2** dual price rule: returns `0` on the warmup prefix `t < t_1`, and returns the
empirical dual optimal selector `olpDualOptSelector d d_under rbar` computed on `Fin t_k` for
steps `t` in epoch `k ≥ 1`. -/
def alg2EpochPrice {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin m) :=
  if t < alg2EpochStart n 1 then 0
  else if huk : alg2EpochStart n (alg2EpochIdxNat n t) ≤ t then
    olpDualOptSelector d d_under rbar
      (fun j : Fin (alg2EpochStart n (alg2EpochIdxNat n t)) ↦ (h ⟨j.1, j.2.trans_le huk⟩).1.1)
      (fun j : Fin (alg2EpochStart n (alg2EpochIdxNat n t)) ↦ (h ⟨j.1, j.2.trans_le huk⟩).1.2)
  else 0

theorem alg2EpochPrice_def {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    alg2EpochPrice d d_under rbar n t h =
      if t < alg2EpochStart n 1 then 0
      else if huk : alg2EpochStart n (((Finset.range (alg2NumEpochs n)).filter
          fun k ↦ alg2EpochStart n k ≤ t).sup id) ≤ t then
        olpDualOptSelector d d_under rbar
          (fun j : Fin (alg2EpochStart n (((Finset.range (alg2NumEpochs n)).filter
              fun k ↦ alg2EpochStart n k ≤ t).sup id)) ↦ (h ⟨j.1, j.2.trans_le huk⟩).1.1)
          (fun j : Fin (alg2EpochStart n (((Finset.range (alg2NumEpochs n)).filter
              fun k ↦ alg2EpochStart n k ≤ t).sup id)) ↦ (h ⟨j.1, j.2.trans_le huk⟩).1.2)
      else 0 := by rfl

theorem alg2EpochPrice_zero_of_lt {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    {n t : ℕ} (ht : t < alg2EpochStart n 1)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    alg2EpochPrice d d_under rbar n t h = 0 := by simp [alg2EpochPrice_def, ht]

theorem alg2EpochPrice_mem_omegaP {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    alg2EpochPrice d d_under rbar n t h ∈ omegaP d_under rbar := by
  have h0 : (0 : EuclideanSpace ℝ (Fin m)) ∈ omegaP d_under rbar :=
    mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩
  rw [alg2EpochPrice_def]; split_ifs
  exacts [h0, olpDualOptSelector_mem_omegaP d hd_pos hrbar _ _, h0]

theorem measurable_alg2EpochPrice {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    (n t : ℕ) : Measurable (alg2EpochPrice d d_under rbar n t) := by
  by_cases ht : t < alg2EpochStart n 1
  · rw [show alg2EpochPrice d d_under rbar n t = fun _ ↦ 0 from
      funext fun _ ↦ alg2EpochPrice_zero_of_lt d d_under rbar ht _]
    exact measurable_const
  · by_cases huk : alg2EpochStart n (alg2EpochIdxNat n t) ≤ t
    · have hfn : alg2EpochPrice d d_under rbar n t = fun h ↦
          olpDualOptSelector d d_under rbar
            (fun j : Fin (alg2EpochStart n (alg2EpochIdxNat n t)) ↦
              (h ⟨j.1, j.2.trans_le huk⟩).1.1)
            (fun j : Fin (alg2EpochStart n (alg2EpochIdxNat n t)) ↦
              (h ⟨j.1, j.2.trans_le huk⟩).1.2) := by
        funext h; rw [alg2EpochPrice]; simp only [ht, ↓reduceIte, huk, ↓reduceDIte]
      rw [hfn]
      exact (measurable_olpDualOptSelector d d_under rbar).comp
        ((measurable_pi_iff.mpr fun _ ↦ measurable_fst.comp (measurable_fst.comp
          (measurable_pi_apply _))).prodMk (measurable_pi_iff.mpr fun _ ↦
            measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _))))
    · have hfn : alg2EpochPrice d d_under rbar n t = fun _ ↦ 0 := by
        funext h; rw [alg2EpochPrice]; simp only [ht, ↓reduceIte, huk, ↓reduceDIte]
      rw [hfn]; exact measurable_const

/-- **Algorithm 2 (Dynamic Learning Algorithm)** packaged as a `DualBasedPolicy`. -/
def alg2Policy {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n : ℕ) :
    DualBasedPolicy m where
  priceRule := alg2EpochPrice d d_under rbar n
  measurable_priceRule := measurable_alg2EpochPrice d d_under rbar n

theorem alg2Policy_def {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n : ℕ) :
    alg2Policy d d_under rbar n =
      { priceRule := alg2EpochPrice d d_under rbar n,
        measurable_priceRule := measurable_alg2EpochPrice d d_under rbar n } := by rfl

@[simp]
theorem alg2Policy_priceRule {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    (n t : ℕ) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    (alg2Policy d d_under rbar n).priceRule t h = alg2EpochPrice d d_under rbar n t h := by rfl

theorem alg2Policy_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (d_under rbar : ℝ) :
    olpPrimalFeasible a ((n : ℝ) • d) (dualPolicyAction a r d (alg2Policy d d_under rbar n)) :=
  dualPolicyAction_feasible a r hd (alg2Policy d d_under rbar n)

theorem dualPolicyPrice_alg2_mem_omegaP {m n : ℕ} {d : EuclideanSpace ℝ (Fin m)}
    {d_under rbar : ℝ} (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (t : Fin n) :
    dualPolicyPrice a r d (alg2Policy d d_under rbar n) t ∈ omegaP d_under rbar := by
  rw [dualPolicyPrice_def, alg2Policy_priceRule]
  exact alg2EpochPrice_mem_omegaP d hd_pos hrbar n t.1 _

theorem dualPolicyPrice_alg2_eq {m n : ℕ} (hn : 3 ≤ n)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m))
    (d_under rbar : ℝ) (t : Fin n) :
    let k := alg2EpochIdx n (by omega) t.1
    dualPolicyPrice a r d (alg2Policy d d_under rbar n) t =
      if k.1 = 0 then 0
      else olpDualOptSelector d d_under rbar
        (fun j : Fin (alg2EpochStart n k.1) ↦
          a ⟨j.1, ((alg2EpochStart_alg2EpochIdx_le (by omega) t.1).trans_lt' j.2).trans t.2⟩)
        (fun j : Fin (alg2EpochStart n k.1) ↦
          r ⟨j.1, ((alg2EpochStart_alg2EpochIdx_le (by omega) t.1).trans_lt' j.2).trans t.2⟩) := by
  intro k; rw [dualPolicyPrice_def, alg2Policy_priceRule, alg2EpochPrice_def]
  by_cases ht : t.1 < alg2EpochStart n 1
  · have hk0 : k.1 = 0 := alg2EpochIdx_eq_zero_of_lt (by omega) ht; simp [ht, hk0]
  · have hk1 : 1 ≤ k.1 := one_le_alg2EpochIdx hn (not_lt.mp ht)
    have hk0 : k.1 ≠ 0 := by omega
    have huk : alg2EpochStart n k.1 ≤ t.1 := alg2EpochStart_alg2EpochIdx_le (by omega) t.1
    simp only [ht, ↓reduceIte, hk0]
    change (if huk' : alg2EpochStart n k.1 ≤ t.1 then
      olpDualOptSelector d d_under rbar
        (fun j : Fin (alg2EpochStart n k.1) ↦ a ⟨j.1, (j.2.trans_le huk').trans t.2⟩)
        (fun j : Fin (alg2EpochStart n k.1) ↦ r ⟨j.1, (j.2.trans_le huk').trans t.2⟩) else 0) = _
    simp only [huk, ↓reduceDIte]

private def alg2LiteralActionNat {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : ℕ) : ℝ :=
  if ht : t < n then
    if t < alg2EpochStart n 1 then 0
    else
      let h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ := fun j : Fin t ↦
        ((a ⟨j.1, j.2.trans ht⟩, r ⟨j.1, j.2.trans ht⟩),
          alg2LiteralActionNat a r d d_under rbar j.1)
      let xTilde : ℝ :=
        if ⟪a ⟨t, ht⟩, alg2EpochPrice d d_under rbar n t h⟫_ℝ < r ⟨t, ht⟩ then 1 else 0
      if ∀ i : Fin m, (∑ j : Fin t, a ⟨j.1, j.2.trans ht⟩ i *
          alg2LiteralActionNat a r d d_under rbar j.1) +
          a ⟨t, ht⟩ i * xTilde ≤ (n : ℝ) * d i then xTilde else 0
  else 0
termination_by t
decreasing_by all_goals exact Fin.isLt _

/-- Literal online action sequence for Algorithm 2 (`main.tex` L720): sets `x_t = 0` on
`t < alg2EpochStart n 1`, and follows the greedy feasibility-checked `alg2EpochPrice` rule. -/
def alg2LiteralAction {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : Fin n) : ℝ :=
  alg2LiteralActionNat a r d d_under rbar t.1

/-- Total online revenue of literal Algorithm 2 (`alg2LiteralAction`). -/
def alg2LiteralRev {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) : ℝ :=
  ∑ t : Fin n, r t * alg2LiteralAction a r d d_under rbar t

/-- Expected regret of literal Algorithm 2 (`alg2LiteralAction`). -/
def alg2LiteralRegret {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, (offlineOptRev (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d -
    alg2LiteralRev (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
      d d_under rbar) ∂μ

theorem alg2LiteralRev_def {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) :
    alg2LiteralRev a r d d_under rbar =
      ∑ t : Fin n, r t * alg2LiteralAction a r d d_under rbar t := by rfl

theorem alg2LiteralRegret_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (n : ℕ) :
    alg2LiteralRegret P d d_under rbar n =
      ∫ ω, (offlineOptRev (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d -
        alg2LiteralRev (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2)
          d d_under rbar) ∂μ := by rfl

private lemma alg2LiteralActionNat_eq_ite {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : Fin n) :
    let h : Fin t.1 → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ := fun j : Fin t.1 ↦
      ((a ⟨j.1, j.2.trans t.2⟩, r ⟨j.1, j.2.trans t.2⟩),
        alg2LiteralAction a r d d_under rbar ⟨j.1, j.2.trans t.2⟩)
    let xTilde : ℝ := if ⟪a t, alg2EpochPrice d d_under rbar n t.1 h⟫_ℝ < r t then 1 else 0
    alg2LiteralAction a r d d_under rbar t =
      if t.1 < alg2EpochStart n 1 then 0
      else if ∀ i : Fin m, (∑ j : Fin t.1, a ⟨j.1, j.2.trans t.2⟩ i *
          alg2LiteralAction a r d d_under rbar ⟨j.1, j.2.trans t.2⟩) +
          a t i * xTilde ≤ (n : ℝ) * d i then xTilde else 0 := by
  dsimp only; rw [alg2LiteralAction]; conv_lhs => rw [alg2LiteralActionNat]
  simp only [t.2, ↓reduceDIte, Fin.eta, alg2LiteralAction]; rfl

theorem alg2LiteralAction_eq_zero_of_lt {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) {t : Fin n}
    (ht : t.1 < alg2EpochStart n 1) : alg2LiteralAction a r d d_under rbar t = 0 := by
  rw [alg2LiteralActionNat_eq_ite]; simp [ht]

theorem alg2LiteralAction_zero_or_one {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : Fin n) :
    alg2LiteralAction a r d d_under rbar t = 0 ∨ alg2LiteralAction a r d d_under rbar t = 1 := by
  rw [alg2LiteralActionNat_eq_ite]; dsimp only; split_ifs <;> simp

theorem alg2LiteralAction_nonneg {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : Fin n) :
    0 ≤ alg2LiteralAction a r d d_under rbar t := by
  rcases alg2LiteralAction_zero_or_one a r d d_under rbar t with h | h <;> linarith

theorem alg2LiteralAction_le_one {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : Fin n) :
    alg2LiteralAction a r d d_under rbar t ≤ 1 := by
  rcases alg2LiteralAction_zero_or_one a r d d_under rbar t with h | h <;> linarith

private lemma sum_fin_lt_eq_ite_a2 {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℝ) :
    (∑ j : Fin k, f ⟨j.1, j.2.trans_le hk⟩) = ∑ j : Fin n, if j.1 < k then f j else 0 := by
  symm; rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (j : Fin n) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun (j : Fin k) _ ↦ ⟨⟨j.1, j.2.trans_le hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)

theorem alg2LiteralAction_prefix_sum_le {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, 0 ≤ d i) (d_under rbar : ℝ) (t : ℕ) (i : Fin m) :
    (∑ j : Fin n, if j.1 < t then a j i * alg2LiteralAction a r d d_under rbar j else 0) ≤
      (n : ℝ) * d i := by
  induction t with
  | zero => simpa using mul_nonneg (Nat.cast_nonneg n) (hd i)
  | succ k ih =>
    by_cases hk : k < n
    · let f (j : Fin n) := a j i * alg2LiteralAction a r d d_under rbar j
      have hsplit : (∑ j : Fin n, if j.1 < k + 1 then f j else 0) =
          (∑ j : Fin n, if j.1 < k then f j else 0) + f ⟨k, hk⟩ := by
        rw [show (fun j : Fin n ↦ if j.1 < k + 1 then f j else 0) =
            fun j ↦ (if j.1 < k then f j else 0) + (if j = ⟨k, hk⟩ then f j else 0) from
          funext fun j ↦ by split_ifs <;> simp_all [Fin.ext_iff] <;> omega,
          Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
      change (∑ j : Fin n, if j.1 < k + 1 then f j else 0) ≤ _; rw [hsplit]
      by_cases hw : k < alg2EpochStart n 1
      · dsimp only [f]
        rw [alg2LiteralAction_eq_zero_of_lt a r d d_under rbar (t := ⟨k, hk⟩) hw, mul_zero,
          add_zero]; exact ih
      · dsimp only [f]; rw [alg2LiteralActionNat_eq_ite]; simp only [hw, ↓reduceIte]
        have hsum_eq := sum_fin_lt_eq_ite_a2 hk.le f
        split_ifs with hlt hfeas
        · have hfi := hfeas i; rw [hsum_eq] at hfi; exact hfi
        all_goals simpa using ih
    · exact by simpa only [show ∀ j : Fin n, (j.1 < k + 1 ↔ j.1 < k) from
        fun j ↦ by omega] using ih

theorem alg2LiteralAction_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (d_under rbar : ℝ) :
    olpPrimalFeasible a ((n : ℝ) • d) (alg2LiteralAction a r d d_under rbar) := by
  rw [olpPrimalFeasible_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ⟨alg2LiteralAction_nonneg _ _ _ _ _ j,
    alg2LiteralAction_le_one _ _ _ _ _ j⟩⟩
  simpa [PiLp.smul_apply, smul_eq_mul, Fin.is_lt] using
    alg2LiteralAction_prefix_sum_le a r hd d_under rbar n i

private lemma measurable_alg2LiteralActionNat {m n : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (d_under rbar : ℝ) (t : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      alg2LiteralActionNat z.1 z.2 d d_under rbar t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let Z := (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
    by_cases ht : t < n
    · by_cases hw : t < alg2EpochStart n 1
      · rw [show (fun z : Z ↦ alg2LiteralActionNat z.1 z.2 d d_under rbar t) = fun _ ↦ 0 from
          funext fun z ↦ by rw [alg2LiteralActionNat]; simp [ht, hw]]
        exact measurable_const
      · let pFn : Z → EuclideanSpace ℝ (Fin m) := fun z ↦
          alg2EpochPrice d d_under rbar n t fun j : Fin t ↦
            ((z.1 ⟨j.1, j.2.trans ht⟩, z.2 ⟨j.1, j.2.trans ht⟩),
              alg2LiteralActionNat z.1 z.2 d d_under rbar j.1)
        have hp : Measurable pFn := (measurable_alg2EpochPrice d d_under rbar n t).comp
          (measurable_pi_iff.mpr fun j ↦ (((measurable_pi_apply _).comp measurable_fst).prodMk
            ((measurable_pi_apply _).comp measurable_snd)).prodMk (ih j.1 j.2))
        let xT : Z → ℝ := fun z ↦ if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0
        have hxT : Measurable xT := Measurable.ite (measurableSet_lt
          (continuous_inner.measurable.comp (((measurable_pi_apply _).comp measurable_fst).prodMk
            hp)) ((measurable_pi_apply _).comp measurable_snd)) measurable_const measurable_const
        let fF : Fin m → Z → ℝ := fun i z ↦
          (∑ j : Fin t, z.1 ⟨j.1, j.2.trans ht⟩ i *
            alg2LiteralActionNat z.1 z.2 d d_under rbar j.1) + z.1 ⟨t, ht⟩ i * xT z
        have hset : MeasurableSet {z : Z | ∀ i : Fin m, fF i z ≤ (n : ℝ) * d i} := by
          rw [show {z : Z | ∀ i : Fin m, fF i z ≤ (n : ℝ) * d i} =
              ⋂ i : Fin m, {z : Z | fF i z ≤ (n : ℝ) * d i} by ext z; simp]
          exact MeasurableSet.iInter fun i ↦ measurableSet_le
            ((Finset.measurable_sum Finset.univ fun j _ ↦
              ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
                ((measurable_pi_apply _).comp measurable_fst)).mul (ih j.1 j.2)).add
              (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
                ((measurable_pi_apply _).comp measurable_fst)).mul hxT)) measurable_const
        rw [show (fun z : Z ↦ alg2LiteralActionNat z.1 z.2 d d_under rbar t) =
            fun z ↦ if ∀ i : Fin m, fF i z ≤ (n : ℝ) * d i then xT z else 0 from
          funext fun z ↦ by
            conv_lhs => rw [alg2LiteralActionNat]
            simp only [ht, ↓reduceDIte, hw, ↓reduceIte]; rfl]
        exact Measurable.ite hset hxT measurable_const
    · rw [show (fun z : Z ↦ alg2LiteralActionNat z.1 z.2 d d_under rbar t) = fun _ ↦ 0 from
        funext fun z ↦ by rw [alg2LiteralActionNat]; simp [ht]]
      exact measurable_const

theorem measurable_alg2LiteralAction {m n : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (d_under rbar : ℝ) (t : Fin n) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      alg2LiteralAction z.1 z.2 d d_under rbar t) :=
  measurable_alg2LiteralActionNat d d_under rbar t.1

private lemma alg2EpochPrice_congr_fst {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ)
    (n t : ℕ) {h₁ h₂ : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ}
    (h : ∀ j, (h₁ j).1 = (h₂ j).1) :
    alg2EpochPrice d d_under rbar n t h₁ = alg2EpochPrice d d_under rbar n t h₂ := by
  rw [alg2EpochPrice_def, alg2EpochPrice_def]; split_ifs
  · rfl
  · congr 1 <;> funext j <;> [exact congrArg Prod.fst (h _); exact congrArg Prod.snd (h _)]
  · rfl

/-- Prefix remaining inventory for literal Algorithm 2 (`alg2LiteralAction`) before step `t`. -/
def alg2LiteralLeftover {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : ℕ) (i : Fin m) : ℝ :=
  (n : ℝ) * d i -
    ∑ j : Fin n, if j.1 < t then alg2LiteralAction a r d d_under rbar j * a j i else 0

theorem alg2LiteralLeftover_def {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar : ℝ) (t : ℕ) (i : Fin m) :
    alg2LiteralLeftover a r d d_under rbar t i = (n : ℝ) * d i -
      ∑ j : Fin n, if j.1 < t then alg2LiteralAction a r d d_under rbar j * a j i else 0 := by
  rfl

theorem alg2LiteralLeftover_nonneg {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i)
    (d_under rbar : ℝ) (t : ℕ) (i : Fin m) :
    0 ≤ alg2LiteralLeftover a r d d_under rbar t i := by
  rw [alg2LiteralLeftover_def, sub_nonneg]
  have hp := alg2LiteralAction_prefix_sum_le a r hd d_under rbar t i
  exact (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [mul_comm]).le.trans hp

/-- Depletion stopping time `τ_s` for literal Algorithm 2 (`alg2LiteralAction`) at threshold `s`. -/
def alg2LiteralDepletion {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under rbar s : ℝ) : ℕ :=
  (insert n ((Finset.range n).filter fun t ↦
    ∃ i : Fin m, alg2LiteralLeftover a r d d_under rbar t i < s)).min'
    (Finset.insert_nonempty _ _)

theorem alg2LiteralDepletion_le {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (d_under rbar s : ℝ) :
    alg2LiteralDepletion a r d d_under rbar s ≤ n :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem exists_alg2LiteralLeftover_lt_of_lt {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) {d_under rbar s : ℝ}
    (hτ : alg2LiteralDepletion a r d d_under rbar s < n) :
    ∃ i : Fin m, alg2LiteralLeftover a r d d_under rbar
      (alg2LiteralDepletion a r d d_under rbar s) i < s := by
  have hmem := Finset.min'_mem (insert n ((Finset.range n).filter fun t ↦
    ∃ i : Fin m, alg2LiteralLeftover a r d d_under rbar t i < s)) (Finset.insert_nonempty _ _)
  change alg2LiteralDepletion a r d d_under rbar s ∈ _ at hmem
  rcases Finset.mem_insert.mp hmem with htop | hfilt
  · exact absurd htop hτ.ne
  · exact (Finset.mem_filter.mp hfilt).2

theorem alg2LiteralAction_eq_cand_of_ge_lt {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m))
    {d_under rbar abar : ℝ} {t : Fin n} (hw : alg2EpochStart n 1 ≤ t.1)
    (ht : t.1 < alg2LiteralDepletion a r d d_under rbar abar) (ha : ‖a t‖ ≤ abar) :
    alg2LiteralAction a r d d_under rbar t =
      if ⟪a t, dualPolicyPrice a r d (alg2Policy d d_under rbar n) t⟫_ℝ < r t then 1 else 0 := by
  have hle_b (i : Fin m) : abar ≤ alg2LiteralLeftover a r d d_under rbar t.1 i := by
    by_contra! hlt
    exact absurd (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr t.2, i, hlt⟩))) (not_le.mpr ht)
  rw [alg2LiteralActionNat_eq_ite]; dsimp only
  have hpeq : alg2EpochPrice d d_under rbar n t.1 (fun j : Fin t.1 ↦
      ((a ⟨j.1, j.2.trans t.2⟩, r ⟨j.1, j.2.trans t.2⟩),
        alg2LiteralAction a r d d_under rbar ⟨j.1, j.2.trans t.2⟩)) =
      dualPolicyPrice a r d (alg2Policy d d_under rbar n) t := by
    rw [dualPolicyPrice_def, alg2Policy_priceRule]
    exact alg2EpochPrice_congr_fst d d_under rbar n t.1 fun _ ↦ rfl
  simp only [hpeq, not_lt.mpr hw, ↓reduceIte]
  refine ite_eq_left_iff.mpr fun hnot ↦ absurd (fun i ↦ ?_) hnot
  have hsum_eq : (∑ j : Fin t.1, a ⟨j.1, j.2.trans t.2⟩ i *
      alg2LiteralAction a r d d_under rbar ⟨j.1, j.2.trans t.2⟩) =
      (n : ℝ) * d i - alg2LiteralLeftover a r d d_under rbar t.1 i := by
    rw [alg2LiteralLeftover, sub_sub_cancel,
      ← sum_fin_lt_eq_ite_a2 t.2.le fun j ↦ alg2LiteralAction a r d d_under rbar j * a j i]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hi_le : a t i ≤ abar := (le_abs_self (a t i)).trans
    ((Real.norm_eq_abs (a t i) ▸ PiLp.norm_apply_le (a t) i).trans ha)
  have hmul : a t i *
      (if ⟪a t, dualPolicyPrice a r d (alg2Policy d d_under rbar n) t⟫_ℝ < r t then 1 else 0) ≤
      abar := by split_ifs <;> linarith [(norm_nonneg (a t)).trans ha]
  linarith [hle_b i]

theorem measurable_alg2LiteralLeftover {m n : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (d_under rbar : ℝ) (t : ℕ) (i : Fin m) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      alg2LiteralLeftover z.1 z.2 d d_under rbar t i) := by
  simp_rw [alg2LiteralLeftover]
  refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  by_cases hj : j.1 < t
  · simp only [hj, ↓reduceIte]
    exact (measurable_alg2LiteralAction d d_under rbar j).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
        ((measurable_pi_apply j).comp measurable_fst))
  · simp only [hj, ↓reduceIte]; exact measurable_const

theorem measurable_alg2LiteralDepletion {m n : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (d_under rbar s : ℝ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      alg2LiteralDepletion z.1 z.2 d d_under rbar s) := by
  let Z := (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
  let S (z : Z) : Finset ℕ := insert n ((Finset.range n).filter fun t ↦
    ∃ i : Fin m, alg2LiteralLeftover z.1 z.2 d d_under rbar t i < s)
  let τ : Z → ℕ := fun z ↦ (S z).min' (Finset.insert_nonempty _ _)
  have hIic (k : ℕ) : MeasurableSet {z : Z | τ z ≤ k} := by
    rw [show {z : Z | τ z ≤ k} = {z | n ≤ k} ∪ ⋃ t ∈ (Finset.range n).filter (· ≤ k),
        ⋃ i : Fin m, {z | alg2LiteralLeftover z.1 z.2 d d_under rbar t i < s} by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_range]
      refine ⟨fun hk ↦ ?_, ?_⟩
      · rcases le_or_gt n k with hnk | hkn
        · exact .inl hnk
        · right
          rcases Finset.mem_insert.mp (Finset.min'_mem (S z) (Finset.insert_nonempty _ _)) with
            htop | hfilt
          · change τ z = n at htop; omega
          · obtain ⟨htn, i, hi⟩ := Finset.mem_filter.mp hfilt
            exact ⟨_, ⟨Finset.mem_range.mp htn, hk⟩, i, hi⟩
      · rintro (hnk | ⟨t, ⟨htn, htk⟩, i, hi⟩)
        · exact (Finset.min'_le (S z) _ (Finset.mem_insert_self _ _)).trans hnk
        · exact (Finset.min'_le (S z) _ (Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htn, i, hi⟩))).trans htk]
    exact MeasurableSet.union (if h : n ≤ k then by simp [h] else by simp [h])
      (MeasurableSet.biUnion ((Finset.range n).filter (· ≤ k)).countable_toSet fun t _ ↦
        MeasurableSet.iUnion fun i ↦ measurableSet_lt
          (measurable_alg2LiteralLeftover d d_under rbar t i) measurable_const)
  intro A _; rw [← Set.biUnion_of_singleton A, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable A) fun k _ ↦ ?_
  change MeasurableSet (τ ⁻¹' {k})
  cases k with
  | zero => rw [show τ ⁻¹' {0} = {z : Z | τ z ≤ 0} by ext z; simp]; exact hIic 0
  | succ k =>
    rw [show τ ⁻¹' {k + 1} = {z : Z | τ z ≤ k + 1} \ {z : Z | τ z ≤ k} by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega]
    exact (hIic (k + 1)).diff (hIic k)

end Alg2ScheduleAndPolicy

end Papers.arxiv_2209_08657

end
end
