module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "DWIFOB: A Dynamically Weighted Inertial Forward-Backward Algorithm for Monotone
   Inclusions", arXiv:2203.00028 (v1), https://arxiv.org/abs/2203.00028. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00028.PrimalDualDefs

import Papers.arxiv_2203_00028.DWIFOBAndAnderson
import Papers.arxiv_2203_00028.PFOBConvergence
import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Primal-Dual DWIFOB Theory, Resolvent Reduction, and Recursive Evaluation

Primal-dual monotone inclusion equivalence, maximal monotonicity and metric cocoercivity of the
Condat-Vũ saddle operators, preconditioned resolvent decomposition and weak convergence
(`cor:pd_dwifob_var1`), specialization to the Chambolle-Pock method (`rem:CP`), recursive
evaluation of $L$ and $\|\cdot\|_M^2$ (`subsec:efficient_evaluation`), and Fenchel-Rockafellar
saddle-point optimality characterization for Section 4 and Section 5 of `arXiv:2203.00028v1`.

## Main declarations

- Primal-dual translation (`ms.tex:419-438`): `mem_zeroSet_primal_iff_exists_mem_zeroSet_pd`,
  `isMaximalMonotone_pdOperatorA`, `isMetricOperator_pdMetricOp`,
  `isMetricCocoercive_pdOperatorC`, `pd_monotoneInclusionAssumptions`.
- Resolvent reduction, `DWIFOB` embedding, and Corollary 2 (`cor:pd_dwifob_var1`, `ms.tex:475-491`):
  `pd_pfobStepPoint_eq`, `IsPDDWIFOBSeq.isDWIFOBSeq`,
  `existsUnique_mem_zeroSet_pd_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq`,
  `exists_mem_zeroSet_primal_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq`.
- Chambolle-Pock specialization (`rem:CP`, `ms.tex:493-499`):
  `isPDDWIFOBSeq_eq_chambollePock`.
- Recursive evaluation (`subsec:efficient_evaluation`, `ms.tex:503-522`):
  `metricNorm_pdMetricOp_sq_eq`, `pdRecursiveEval_correct`.
- Primal-dual convex optimality equivalence (`eq:pd-optimality`, `ms.tex:540-553`):
  `isMinOn_comp_add_iff_mem_zeroSet_subdifferential`.

## Source correspondence

- `ms.tex` (`arXiv:2203.00028v1`):
  - Section 4:
    `mem_zeroSet_primal_iff_exists_mem_zeroSet_pd`, `isMaximalMonotone_pdOperatorA`,
    `isMetricOperator_pdMetricOp`, `isMetricCocoercive_pdOperatorC`,
    `pd_monotoneInclusionAssumptions`.
  - Section 4: `pd_pfobStepPoint_eq`, `IsPDDWIFOBSeq.isDWIFOBSeq`,
    `existsUnique_mem_zeroSet_pd_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq`,
    `exists_mem_zeroSet_primal_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq`.
  - Section 4: `isPDDWIFOBSeq_eq_chambollePock`.
  - Section 4.1: `metricNorm_pdMetricOp_sq_eq`, `pdRecursiveEval_correct`.
  - Section 5: `isMinOn_comp_add_iff_mem_zeroSet_subdifferential`.

## Formalization Notes

- In Section 4 (`ms.tex:430`), $\mathcal{C}(x, \mu) = (Cx, 0)$ is stated to be
  $1/\beta$-cocoercive with respect to $\|\cdot\|_M$; as proved in
  `isMetricCocoercive_pdOperatorC`, it is $(1 - \sigma \tau \|L\|^2)/\beta$-cocoercive
  (inverse modulus $\tilde{\beta} = \beta / (1 - \sigma \tau \|L\|^2)$).
-/

public section

open Filter MonotoneOperator Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2203_00028

/-! ### Primal-Dual Monotone Inclusion Translation -/

section PrimalDualTranslation

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Equivalence between primal zeros $x \in \mathrm{zer}(A + L^* B L + C)$ and primal-dual
zeros $(x, \mu) \in \mathrm{zer}(\mathcal{A} + \mathcal{C})$ (`ms.tex:427`). -/
theorem mem_zeroSet_primal_iff_exists_mem_zeroSet_pd
    {A : H → Set H} {B : K → Set K} (L : H →L[ℝ] K) {C : H → H} {x : H} :
    x ∈ zeroSet (opAdd A (opAdd (fun x ↦ L.adjoint '' B (L x)) (ofFun C))) ↔
      ∃ μ : K, WithLp.toLp 2 (x, μ) ∈
        zeroSet (opAdd (pdOperatorA A B L) (ofFun (pdOperatorC C))) := by
  simp only [mem_zeroSet_iff, mem_opAdd_iff, mem_ofFun_iff, Set.mem_image,
    mem_pdOperatorA_iff]
  constructor
  · rintro ⟨u, hu, _, ⟨_, ⟨μ, hμ, rfl⟩, _, rfl, rfl⟩, huv⟩
    refine ⟨μ, WithLp.toLp 2 (-C x, 0), ⟨?_, ?_⟩, pdOperatorC C (WithLp.toLp 2 (x, μ)), rfl, ?_⟩
    · have hu_eq : -C x - L.adjoint μ = u := by
        calc -C x - L.adjoint μ = (u + (L.adjoint μ + C x)) - C x - L.adjoint μ := by
              rw [huv, zero_sub]
          _ = u := by abel
      rwa [WithLp.ofLp_toLp, hu_eq]
    · rw [WithLp.ofLp_toLp, zero_add, mem_opInv_iff]
      exact hμ
    · apply WithLp.ofLp_injective
      ext <;> simp [pdOperatorC_apply]
  · rintro ⟨μ, w₁, ⟨hw₁_1, hw₁_2⟩, _, rfl, hw_sum⟩
    have hw1_eq : w₁.ofLp.1 = -C x := by
      have h1 := congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.1) hw_sum
      simp only [WithLp.ofLp_add, pdOperatorC_apply, WithLp.ofLp_zero, Prod.fst_add,
        Prod.fst_zero] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hw2_eq : w₁.ofLp.2 = 0 := by
      have h2 := congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.2) hw_sum
      simp only [WithLp.ofLp_add, pdOperatorC_apply, WithLp.ofLp_zero, Prod.snd_add,
        Prod.snd_zero, add_zero] at h2
      exact h2
    rw [hw1_eq] at hw₁_1
    rw [hw2_eq, zero_add, mem_opInv_iff] at hw₁_2
    refine ⟨-C x - L.adjoint μ, hw₁_1, L.adjoint μ + C x,
      ⟨L.adjoint μ, ⟨μ, hw₁_2, rfl⟩, C x, rfl, rfl⟩, ?_⟩
    abel

private def pdProdPairOp (A₁ : H → Set H) (A₂ : K → Set K)
    (z : WithLp 2 (H × K)) : Set (WithLp 2 (H × K)) :=
  {w | w.ofLp.1 ∈ A₁ z.ofLp.1 ∧ w.ofLp.2 ∈ A₂ z.ofLp.2}

private lemma isMaximalMonotone_pdProdPairOp
    {A₁ : H → Set H} {A₂ : K → Set K}
    (h₁ : IsMaximalMonotone A₁) (h₂ : IsMaximalMonotone A₂) :
    IsMaximalMonotone (pdProdPairOp A₁ A₂) := by
  rw [isMaximalMonotone_iff_surjective_id_add]
  refine ⟨fun x y u v hu hv ↦ ?_, fun y ↦ ?_⟩
  · simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub]
    exact add_nonneg (h₁.isSetMonotone hu.1 hv.1) (h₂.isSetMonotone hu.2 hv.2)
  · obtain ⟨x₁, hx₁⟩ := h₁.surjective_id_add y.ofLp.1
    obtain ⟨x₂, hx₂⟩ := h₂.surjective_id_add y.ofLp.2
    exact ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩

/-- Maximal monotonicity of the primal-dual saddle operator $\mathcal{A}(x, \mu) =
(Ax + L^* \mu) \times (-Lx + B^{-1}\mu)$ on `WithLp 2 (H × K)` (`ms.tex:430`, citing
Bauschke-Combettes Proposition 26.32). -/
theorem isMaximalMonotone_pdOperatorA
    {A : H → Set H} {B : K → Set K} (L : H →L[ℝ] K)
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B) :
    IsMaximalMonotone (pdOperatorA A B L) := by
  let D := pdProdPairOp A (opInv B)
  have hD : IsMaximalMonotone D := isMaximalMonotone_pdProdPairOp hA hB.opInv
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H K
  let p₁ : WithLp 2 (H × K) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H K).comp e.toContinuousLinearMap
  let p₂ : WithLp 2 (H × K) →L[ℝ] K :=
    (ContinuousLinearMap.snd ℝ H K).comp e.toContinuousLinearMap
  let S : WithLp 2 (H × K) →L[ℝ] WithLp 2 (H × K) :=
    e.symm.toContinuousLinearMap.comp ((L.adjoint.comp p₂).prod (-L.comp p₁))
  have hS_apply (z : WithLp 2 (H × K)) :
      S z = WithLp.toLp 2 (L.adjoint z.ofLp.2, -L z.ofLp.1) := rfl
  have hS : ∀ z : WithLp 2 (H × K), 0 ≤ ⟪z, S z⟫_ℝ := fun z ↦ by
    have h0 : ⟪z, S z⟫_ℝ = 0 := by
      simp only [hS_apply, WithLp.prod_inner_apply, inner_neg_right,
        ContinuousLinearMap.adjoint_inner_right]
      linarith [real_inner_comm (L z.ofLp.1) z.ofLp.2]
    exact h0.ge
  have heq : pdOperatorA A B L = opAdd D (ofFun S) := by
    funext z; ext w
    simp only [mem_pdOperatorA_iff, mem_opAdd_iff, mem_ofFun_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨w - S z, ⟨?_, ?_⟩, S z, rfl, sub_add_cancel w (S z)⟩
      · simpa [D, pdProdPairOp, WithLp.ofLp_sub, hS_apply] using h1
      · simpa [D, pdProdPairOp, WithLp.ofLp_sub, hS_apply, sub_neg_eq_add] using h2
    · rintro ⟨v, ⟨hv1, hv2⟩, _, rfl, rfl⟩
      refine ⟨?_, ?_⟩
      · simpa [D, pdProdPairOp, WithLp.ofLp_add, hS_apply] using hv1
      · simpa [D, pdProdPairOp, WithLp.ofLp_add, hS_apply] using hv2
  rw [heq]
  exact hD.add_continuousLinearMap hS

/-- Strong positivity and spectral bounds of the Condat-Vũ metric operator `pdMetricOp L τ σ`
when $\tau > 0$, $\sigma > 0$, and $\sigma \tau \|L\|^2 < 1$ (`ms.tex:431-437`). -/
theorem isMetricOperator_pdMetricOp
    (L : H →L[ℝ] K) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1) :
    IsMetricOperator (pdMetricOp L τ σ)
      (τ * ((1 - Real.sqrt (τ * σ) * ‖L‖) * min (1 / τ) (1 / σ)))
      (τ * ((1 + Real.sqrt (τ * σ) * ‖L‖) * max (1 / τ) (1 / σ))) := by
  have hCP := Optimization.isMetricOperator_chambollePockMetric L hτ hσ
    (by linarith [show τ * σ * ‖L‖ ^ 2 = σ * τ * ‖L‖ ^ 2 by ring])
  refine ⟨fun x y ↦ ?_, mul_pos hτ hCP.pos_lower, fun z ↦ ?_, fun z ↦ ?_⟩
  · change ⟪pdMetricOp L τ σ x, y⟫_ℝ = ⟪x, pdMetricOp L τ σ y⟫_ℝ
    simp only [pdMetricOp_def, smul_apply, real_inner_smul_left,
      real_inner_smul_right, hCP.inner_symm x y]
  · simp only [pdMetricOp_def, smul_apply, real_inner_smul_right]
    calc τ * ((1 - Real.sqrt (τ * σ) * ‖L‖) * min (1 / τ) (1 / σ)) * ‖z‖ ^ 2
        = τ * (((1 - Real.sqrt (τ * σ) * ‖L‖) * min (1 / τ) (1 / σ)) * ‖z‖ ^ 2) := by ring
      _ ≤ τ * ⟪z, Optimization.chambollePockMetric L τ σ z⟫_ℝ :=
          mul_le_mul_of_nonneg_left (hCP.lower_le z) hτ.le
  · simp only [pdMetricOp_def, smul_apply, real_inner_smul_right]
    calc τ * ⟪z, Optimization.chambollePockMetric L τ σ z⟫_ℝ
        ≤ τ * (((1 + Real.sqrt (τ * σ) * ‖L‖) * max (1 / τ) (1 / σ)) * ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hCP.le_upper z) hτ.le
      _ = τ * ((1 + Real.sqrt (τ * σ) * ‖L‖) * max (1 / τ) (1 / σ)) * ‖z‖ ^ 2 := by ring

/-- Repaired cocoercivity of $\mathcal{C}(x, \mu) = (Cx, 0)$ with respect to $\|\cdot\|_M$:
when $C$ is $(1 / \beta)$-cocoercive on $H$ and $\sigma \tau \|L\|^2 < 1$, $\mathcal{C}$ is
$(1 - \sigma \tau \|L\|^2) / \beta$-cocoercive with respect to $\|\cdot\|_M$ (`ms.tex:430`). -/
theorem isMetricCocoercive_pdOperatorC
    (L : H →L[ℝ] K) {C : H → H} {β τ σ lMin lMax : ℝ}
    {hM : IsMetricOperator (pdMetricOp L τ σ) lMin lMax}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1) (hβ : 0 < β)
    (hC : ∀ x y : H, (1 / β) * ‖C x - C y‖ ^ 2 ≤ ⟪C x - C y, x - y⟫_ℝ) :
    IsMetricCocoercive hM (β / (1 - σ * τ * ‖L‖ ^ 2)) (pdOperatorC C) := by
  have hden_pos : 0 < 1 - σ * τ * ‖L‖ ^ 2 := sub_pos.mpr hstep
  rw [isMetricCocoercive_iff]
  refine ⟨div_pos hβ hden_pos, fun z₁ z₂ ↦ ?_⟩
  set d : H := C z₁.ofLp.1 - C z₂.ofLp.1
  have hdiff : pdOperatorC C z₁ - pdOperatorC C z₂ = WithLp.toLp 2 (d, (0 : K)) := by
    apply WithLp.ofLp_injective
    ext <;> simp [pdOperatorC_apply, d]
  rw [hdiff]
  set w : WithLp 2 (H × K) := hM.toContinuousLinearEquiv.symm (WithLp.toLp 2 (d, (0 : K)))
  set wx : H := w.ofLp.1
  set wμ : K := w.ofLp.2
  have hMw : pdMetricOp L τ σ w = WithLp.toLp 2 (d, (0 : K)) :=
    hM.toContinuousLinearEquiv.apply_symm_apply (WithLp.toLp 2 (d, (0 : K)))
  have hMw₁ : wx - τ • L.adjoint wμ = d := by
    have h := congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.1) hMw
    simpa [pdMetricOp_apply L hτ.ne', wx, wμ] using h
  have hMw₂ : -(τ • L wx) + (τ / σ) • wμ = 0 := by
    have h := congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.2) hMw
    simpa [pdMetricOp_apply L hτ.ne', wx, wμ] using h
  have hwμ_eq : wμ = σ • L wx := by
    have h1 : (τ / σ) • wμ = τ • L wx := eq_of_sub_eq_zero (by
      calc (τ / σ) • wμ - τ • L wx = -(τ • L wx) + (τ / σ) • wμ := by abel
        _ = 0 := hMw₂)
    have h2 := congrArg (fun v : K ↦ (σ / τ) • v) h1
    simp only [smul_smul] at h2
    rwa [show σ / τ * (τ / σ) = 1 by field_simp [hτ.ne', hσ.ne'],
      show σ / τ * τ = σ by field_simp [hτ.ne'], one_smul] at h2
  have hinv_eq : metricInvNormSq hM (WithLp.toLp 2 (d, (0 : K))) = ⟪d, wx⟫_ℝ := by
    rw [metricInvNormSq_apply]
    change ⟪WithLp.toLp 2 (d, (0 : K)), w⟫_ℝ = ⟪d, wx⟫_ℝ
    simp [WithLp.prod_inner_apply, wx]
  have hd_wx_eq : ⟪d, wx⟫_ℝ = ‖wx‖ ^ 2 - σ * τ * ‖L wx‖ ^ 2 := by
    rw [← hMw₁, inner_sub_left, real_inner_self_eq_norm_sq, hwμ_eq, map_smul,
      real_inner_smul_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
    ring
  have hLwx_sq : ‖L wx‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖wx‖ ^ 2 := by
    calc ‖L wx‖ ^ 2 ≤ (‖L‖ * ‖wx‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm wx) 2
      _ = ‖L‖ ^ 2 * ‖wx‖ ^ 2 := by ring
  have hlower_dwx : (1 - σ * τ * ‖L‖ ^ 2) * ‖wx‖ ^ 2 ≤ ⟪d, wx⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left hLwx_sq (mul_nonneg hσ.le hτ.le)
    nlinarith
  have hinv_le : metricInvNormSq hM (WithLp.toLp 2 (d, (0 : K))) ≤
      ‖d‖ ^ 2 / (1 - σ * τ * ‖L‖ ^ 2) := by
    rw [hinv_eq]
    by_cases hwx0 : ‖wx‖ = 0
    · have h0 : ⟪d, wx⟫_ℝ = 0 := by rw [norm_eq_zero.mp hwx0, inner_zero_right]
      rw [h0]
      exact div_nonneg (sq_nonneg _) hden_pos.le
    · have hwx_pos : 0 < ‖wx‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hwx0)
      have hcs : ⟪d, wx⟫_ℝ ≤ ‖d‖ * ‖wx‖ := real_inner_le_norm d wx
      have hwx_le : (1 - σ * τ * ‖L‖ ^ 2) * ‖wx‖ ≤ ‖d‖ :=
        le_of_mul_le_mul_right (by nlinarith) hwx_pos
      have hwx_div : ‖wx‖ ≤ ‖d‖ / (1 - σ * τ * ‖L‖ ^ 2) := (le_div_iff₀' hden_pos).mpr hwx_le
      calc ⟪d, wx⟫_ℝ ≤ ‖d‖ * ‖wx‖ := hcs
        _ ≤ ‖d‖ * (‖d‖ / (1 - σ * τ * ‖L‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hwx_div (norm_nonneg _)
        _ = ‖d‖ ^ 2 / (1 - σ * τ * ‖L‖ ^ 2) := by ring
  have hcoef : 1 / (β / (1 - σ * τ * ‖L‖ ^ 2)) = (1 - σ * τ * ‖L‖ ^ 2) / β := one_div_div _ _
  rw [hcoef]
  calc ((1 - σ * τ * ‖L‖ ^ 2) / β) * metricInvNormSq hM (WithLp.toLp 2 (d, (0 : K)))
      ≤ ((1 - σ * τ * ‖L‖ ^ 2) / β) * (‖d‖ ^ 2 / (1 - σ * τ * ‖L‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv_le (div_nonneg hden_pos.le hβ.le)
    _ = (1 / β) * ‖d‖ ^ 2 := by field_simp [hden_pos.ne', hβ.ne']
    _ ≤ ⟪d, z₁.ofLp.1 - z₂.ofLp.1⟫_ℝ := hC z₁.ofLp.1 z₂.ofLp.1
    _ = ⟪WithLp.toLp 2 (d, (0 : K)), z₁ - z₂⟫_ℝ := by
        simp [WithLp.prod_inner_apply]

/-- Translates `PrimalDualAssumptions` into `MonotoneInclusionAssumptions` on `WithLp 2 (H × K)`
with effective inverse cocoercivity modulus $\tilde{\beta} = \beta / (1 - \sigma \tau \|L\|^2)$.
-/
theorem pd_monotoneInclusionAssumptions
    {A : H → Set H} {B : K → Set K} (L : H →L[ℝ] K) {C : H → H} {β τ σ lMin lMax : ℝ}
    {hM : IsMetricOperator (pdMetricOp L τ σ) lMin lMax}
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1)
    (hAssump : PrimalDualAssumptions A B L C β) :
    MonotoneInclusionAssumptions hM (pdOperatorA A B L) (pdOperatorC C)
      (β / (1 - σ * τ * ‖L‖ ^ 2)) where
  isMaximalMonotone_A :=
    isMaximalMonotone_pdOperatorA L hAssump.isMaximalMonotone_A hAssump.isMaximalMonotone_B
  isMetricCocoercive_C :=
    isMetricCocoercive_pdOperatorC L hτ hσ hstep hAssump.beta_pos hAssump.isCocoercive_C
  nonempty_zeroSet := by
    obtain ⟨x₀, hx₀⟩ := hAssump.nonempty_zeroSet
    obtain ⟨μ₀, hμ₀⟩ := (mem_zeroSet_primal_iff_exists_mem_zeroSet_pd L).mp hx₀
    exact ⟨WithLp.toLp 2 (x₀, μ₀), hμ₀⟩

end PrimalDualTranslation

/-! ### Resolvent Reduction and Corollary 2 (`cor:pd_dwifob_var1`) -/

section ResolventReduction

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Decomposition of the preconditioned forward-backward step $(M + \tau \mathcal{A})^{-1}
(M \widehat{z} - \tau \mathcal{C} \widehat{z})$ into sequential resolvents of $A$ and $B^{-1}$
(`ms.tex:482-488`). -/
theorem pd_pfobStepPoint_eq
    {A : H → Set H} {B : K → Set K} (L : H →L[ℝ] K) {C : H → H} {τ σ lMin lMax : ℝ}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    (hτ : 0 < τ) (hσ : 0 < σ)
    (hM : IsMetricOperator (pdMetricOp L τ σ) lMin lMax)
    (xHat : H) (μHat : K) :
    pfobStepPoint hM (pdOperatorA A B L) (pdOperatorC C) τ (WithLp.toLp 2 (xHat, μHat)) =
      WithLp.toLp 2
        (resolvent A τ (xHat - τ • L.adjoint μHat - τ • C xHat),
         resolvent (opInv B) σ
           (μHat + σ • L ((2 : ℝ) • resolvent A τ (xHat - τ • L.adjoint μHat - τ • C xHat) -
             xHat))) := by
  set px : H := resolvent A τ (xHat - τ • L.adjoint μHat - τ • C xHat)
  set pμ : K := resolvent (opInv B) σ (μHat + σ • L ((2 : ℝ) • px - xHat))
  set zHat : WithLp 2 (H × K) := WithLp.toLp 2 (xHat, μHat)
  set p : WithLp 2 (H × K) := WithLp.toLp 2 (px, pμ)
  rw [pfobStepPoint_apply]
  symm
  rw [(isMaximalMonotone_pdOperatorA L hA hB).eq_precondResolvent_iff hM hτ, mem_pdOperatorA_iff]
  have hinv : pdMetricOp L τ σ (hM.toContinuousLinearEquiv.symm (pdOperatorC C zHat)) =
      pdOperatorC C zHat :=
    hM.toContinuousLinearEquiv.apply_symm_apply (pdOperatorC C zHat)
  have hM_arg : pdMetricOp L τ σ
      ((zHat - τ • hM.toContinuousLinearEquiv.symm (pdOperatorC C zHat)) - p) =
      pdMetricOp L τ σ (zHat - p) - τ • pdOperatorC C zHat := by
    rw [sub_right_comm, map_sub, map_sub, map_smul, hinv]
  rw [hM_arg, smul_sub, smul_smul, one_div_mul_cancel hτ.ne', one_smul]
  refine ⟨?_, ?_⟩
  · have hpx_mem : τ⁻¹ • ((xHat - τ • L.adjoint μHat - τ • C xHat) - px) ∈ A px :=
      (hA.eq_resolvent_iff_mem hτ).mp rfl
    have h1 : ((1 / τ) • pdMetricOp L τ σ (zHat - p) - pdOperatorC C zHat).ofLp.1 -
        L.adjoint p.ofLp.2 =
        τ⁻¹ • ((xHat - τ • L.adjoint μHat - τ • C xHat) - px) := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, pdMetricOp_apply L hτ.ne', pdOperatorC_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, zHat, p, one_div, smul_sub, smul_smul,
        inv_mul_cancel₀ hτ.ne', one_smul, map_sub]
      module
    rwa [h1]
  · have hpμ_mem : σ⁻¹ • ((μHat + σ • L ((2 : ℝ) • px - xHat)) - pμ) ∈ opInv B pμ :=
      (hB.opInv.eq_resolvent_iff_mem hσ).mp rfl
    have h2 : ((1 / τ) • pdMetricOp L τ σ (zHat - p) - pdOperatorC C zHat).ofLp.2 +
        L p.ofLp.1 =
        σ⁻¹ • ((μHat + σ • L ((2 : ℝ) • px - xHat)) - pμ) := by
      simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, pdMetricOp_apply L hτ.ne', pdOperatorC_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_snd, zHat, p]
      rw [one_div, smul_add, smul_neg, smul_smul, smul_smul, inv_mul_cancel₀ hτ.ne', one_smul,
        show τ⁻¹ * (τ / σ) = σ⁻¹ by field_simp [hτ.ne', hσ.ne']]
      simp only [smul_sub, smul_add, smul_smul, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_smul,
        map_sub, map_smul]
      module
    rwa [h2]

/-- Every `IsPDDWIFOBSeq` trajectory induces an `IsDWIFOBSeq` trajectory on `WithLp 2 (H × K)`
with constant step size `fun _ ↦ τ` and metric `pdMetricOp L τ σ` (`cor:pd_dwifob_var1`,
`ms.tex:475-491`). -/
theorem IsPDDWIFOBSeq.isDWIFOBSeq
    {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K} {C : H → H}
    (hA : IsMaximalMonotone A) (hB : IsMaximalMonotone B)
    {βEff : ℝ} {m : ℕ} {lam zeta : ℕ → ℝ} {ξ τ σ ε : ℝ} {x₀ : H} {μ₀ : K}
    {x xHat px ux uHatx : ℕ → H} {μ μHat pμ uμ uHatμ : ℕ → K}
    {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (hseq : IsPDDWIFOBSeq A B L C βEff m lam zeta ξ τ σ ε x₀ μ₀
      x xHat px ux uHatx μ μHat pμ uμ uHatμ α)
    {lMin lMax : ℝ} (hM : IsMetricOperator (pdMetricOp L τ σ) lMin lMax) :
    IsDWIFOBSeq hM (pdOperatorA A B L) (pdOperatorC C) βEff m (fun _ ↦ τ) lam zeta ξ ε
      (WithLp.toLp 2 (x₀, μ₀))
      (fun n ↦ WithLp.toLp 2 (x n, μ n))
      (fun n ↦ WithLp.toLp 2 (xHat n, μHat n))
      (fun n ↦ WithLp.toLp 2 (px n, pμ n))
      (fun n ↦ WithLp.toLp 2 (ux n, uμ n))
      (fun n ↦ WithLp.toLp 2 (uHatx n, uHatμ n))
      α := by
  obtain ⟨hm, hτ, hσ, _, hε, hx0, hμ0, hxHat0, hμHat0, hux0, huμ0, hstep⟩ :=
    isPDDWIFOBSeq_iff.mp hseq
  rw [isDWIFOBSeq_iff]
  refine ⟨hm, hε, by rw [hx0, hμ0], by rw [hxHat0, hμHat0], ?_, fun n ↦ ?_⟩
  · apply WithLp.ofLp_injective
    ext <;> simp [hux0, huμ0]
  · obtain ⟨hpx_n, hpμ_n, hx_n, hμ_n, hsimp_n, huHatx_n, huHatμ_n, hu_n, hxHat_n, hμHat_n⟩ :=
      hstep n
    refine ⟨?_, ?_, ?_, ?_, hu_n, ?_⟩
    · rw [hpx_n, hpμ_n, hpx_n, pd_pfobStepPoint_eq L hA hB hτ hσ hM]
    · apply WithLp.ofLp_injective
      ext <;> simp [hx_n, hμ_n]
    · convert hsimp_n using 2 with i
      apply WithLp.ofLp_injective
      ext <;> rfl
    · apply WithLp.ofLp_injective
      ext <;> simp [huHatx_n, huHatμ_n, Prod.fst_sum, Prod.snd_sum]
    · apply WithLp.ofLp_injective
      ext <;> simp [hxHat_n, hμHat_n]

/-- Primal-dual joint weak convergence for `PD-DWIFOB`: under `PrimalDualAssumptions` and
`ParamAssumptions` with effective inverse cocoercivity modulus
$\tilde{\beta} = \beta / (1 - \sigma \tau \|L\|^2)$, the primal-dual iterates
$(x_n, \mu_n)$ converge weakly in `WithLp 2 (H × K)` to a unique saddle zero
$z^\star \in \mathrm{zer}(\mathcal{A} + \mathcal{C})$. -/
theorem existsUnique_mem_zeroSet_pd_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq
    {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K} {C : H → H}
    {β eps : ℝ} {m : ℕ} {lam zeta : ℕ → ℝ} {ξ τ σ ε : ℝ} {x₀ : H} {μ₀ : K}
    {x xHat px ux uHatx : ℕ → H} {μ μHat pμ uμ uHatμ : ℕ → K}
    {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (hAssump : PrimalDualAssumptions A B L C β)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1)
    (hp : ParamAssumptions (β / (1 - σ * τ * ‖L‖ ^ 2)) eps (fun _ ↦ τ) lam zeta)
    (hseq : IsPDDWIFOBSeq A B L C (β / (1 - σ * τ * ‖L‖ ^ 2)) m lam zeta ξ τ σ ε x₀ μ₀
      x xHat px ux uHatx μ μHat pμ uμ uHatμ α) :
    ∃! zStar : WithLp 2 (H × K),
      zStar ∈ zeroSet (opAdd (pdOperatorA A B L) (ofFun (pdOperatorC C))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (H × K)) (WithLp.toLp 2 (x n, μ n)))
        atTop (𝓝 (toWeakSpace ℝ (WithLp 2 (H × K)) zStar)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_of_isDWIFOBSeq
    (hM := isMetricOperator_pdMetricOp L hτ hσ hstep)
    (pd_monotoneInclusionAssumptions L hτ hσ hstep hAssump) hp
    (hseq.isDWIFOBSeq hAssump.isMaximalMonotone_A hAssump.isMaximalMonotone_B
      (isMetricOperator_pdMetricOp L hτ hσ hstep))

/-- **Corollary 2 (, `ms.tex:475-477`)**: Under
`PrimalDualAssumptions` on $0 \in A x + L^* B(L x) + C x$ and `ParamAssumptions` with the
repaired effective inverse cocoercivity modulus
$\tilde{\beta} = \beta / (1 - \sigma \tau \|L\|^2)$, the primal iterate sequence
$(x_n)_{n \in \mathbb{N}}$ generated by `PD-DWIFOB` (`alg:PD-DWIFOB`) converges weakly in $H$ to a
point in $\mathrm{zer}(A + L^* B L + C)$. -/
theorem exists_mem_zeroSet_primal_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq
    {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K} {C : H → H}
    {β eps : ℝ} {m : ℕ} {lam zeta : ℕ → ℝ} {ξ τ σ ε : ℝ} {x₀ : H} {μ₀ : K}
    {x xHat px ux uHatx : ℕ → H} {μ μHat pμ uμ uHatμ : ℕ → K}
    {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (hAssump : PrimalDualAssumptions A B L C β)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : σ * τ * ‖L‖ ^ 2 < 1)
    (hp : ParamAssumptions (β / (1 - σ * τ * ‖L‖ ^ 2)) eps (fun _ ↦ τ) lam zeta)
    (hseq : IsPDDWIFOBSeq A B L C (β / (1 - σ * τ * ‖L‖ ^ 2)) m lam zeta ξ τ σ ε x₀ μ₀
      x xHat px ux uHatx μ μHat pμ uμ uHatμ α) :
    ∃ xStar : H,
      xStar ∈ zeroSet (opAdd A (opAdd (fun x ↦ L.adjoint '' B (L x)) (ofFun C))) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨zStar, ⟨hzStar, hweak⟩, _⟩ :=
    existsUnique_mem_zeroSet_pd_and_tendsto_toWeakSpace_of_isPDDWIFOBSeq
      hAssump hτ hσ hstep hp hseq
  refine ⟨zStar.ofLp.1, ?_, ?_⟩
  · exact (mem_zeroSet_primal_iff_exists_mem_zeroSet_pd L).mpr
      ⟨zStar.ofLp.2, by simpa only [WithLp.toLp_ofLp] using hzStar⟩
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    let ψ : WithLp 2 (H × K) →L[ℝ] ℝ :=
      φ.comp ((ContinuousLinearMap.fst ℝ H K).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ H K).toContinuousLinearMap)
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak ψ

end ResolventReduction

/-! ### Chambolle-Pock Specialization (`rem:CP`) -/

section ChambollePockSpecialization

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- When $\lambda_n = 1$, $u_{x,n} = 0$, $u_{\mu,n} = 0$, and $C = 0$, `IsPDDWIFOBSeq` reduces
to the standard Chambolle-Pock iteration (`rem:CP`, `ms.tex:493-499`). -/
theorem isPDDWIFOBSeq_eq_chambollePock
    {A : H → Set H} {B : K → Set K} {L : H →L[ℝ] K}
    {βEff : ℝ} {m : ℕ} {zeta : ℕ → ℝ} {ξ τ σ ε : ℝ} {x₀ : H} {μ₀ : K}
    {x xHat px ux uHatx : ℕ → H} {μ μHat pμ uμ uHatμ : ℕ → K}
    {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (hseq : IsPDDWIFOBSeq A B L (fun _ ↦ 0) βEff m (fun _ ↦ 1) zeta ξ τ σ ε x₀ μ₀
      x xHat px ux uHatx μ μHat pμ uμ uHatμ α)
    (hux : ∀ n : ℕ, ux n = 0) (huμ : ∀ n : ℕ, uμ n = 0) (n : ℕ) :
    (x (n + 1), μ (n + 1)) =
      (resolvent A τ (x n - τ • L.adjoint (μ n)),
       resolvent (opInv B) σ (μ n + σ • L ((2 : ℝ) • x (n + 1) - x n))) := by
  obtain ⟨_, _, _, _, _, hx0, hμ0, hxHat0, hμHat0, _, _, hstep⟩ :=
    isPDDWIFOBSeq_iff.mp hseq
  have hxHat_eq (k : ℕ) : xHat k = x k := by
    cases k with
    | zero => rw [hx0, hxHat0]
    | succ k => rw [(hstep k).2.2.2.2.2.2.2.2.1, hux (k + 1), add_zero]
  have hμHat_eq (k : ℕ) : μHat k = μ k := by
    cases k with
    | zero => rw [hμ0, hμHat0]
    | succ k => rw [(hstep k).2.2.2.2.2.2.2.2.2, huμ (k + 1), add_zero]
  obtain ⟨hpx_n, hpμ_n, hx_n, hμ_n, -⟩ := hstep n
  have hx_succ : x (n + 1) = px n := by
    rw [hx_n, one_smul, hxHat_eq n, add_sub_cancel]
  have hμ_succ : μ (n + 1) = pμ n := by
    rw [hμ_n, one_smul, hμHat_eq n, add_sub_cancel]
  ext
  · rw [hx_succ, hpx_n, hxHat_eq n, hμHat_eq n, smul_zero, sub_zero]
  · rw [hμ_succ, hpμ_n, hμHat_eq n, hxHat_eq n, hx_succ]

end ChambollePockSpecialization

/-! ### Recursive Evaluation of $L$ and $\|\cdot\|_M^2$ (`subsec:efficient_evaluation`) -/

section RecursiveEvaluation

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Quadratic expansion of the $M$-induced norm squared $\|(u_x, u_\mu)\|_M^2 = \|u_x\|^2 +
\frac{\tau}{\sigma}\|u_\mu\|^2 - 2\tau\langle u_\mu, L u_x \rangle$ (`eq:recursive_norm`,
`ms.tex:518-520`). -/
theorem metricNorm_pdMetricOp_sq_eq
    (L : H →L[ℝ] K) {τ σ lMin lMax : ℝ}
    (hτ : 0 < τ) (hM : IsMetricOperator (pdMetricOp L τ σ) lMin lMax)
    (ux : H) (uμ : K) :
    metricNorm (pdMetricOp L τ σ) (WithLp.toLp 2 (ux, uμ)) ^ 2 =
      pdMetricNormSqFormula τ σ ux uμ (L ux) := by
  rw [metricNorm_sq hM, pdMetricOp_apply L hτ.ne', pdMetricNormSqFormula_apply]
  simp only [WithLp.prod_inner_apply, inner_sub_right, inner_add_right,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm (L ux) uμ]
  ring

/-- Correctness of the recursive update `pdRecursiveEvalStep`: initializing $L x_0 = L(x_0)$
and $L \widehat{x}_0 = L(\widehat{x}_0)$ and feeding $L p_{x,n} = L(p_{x,n})$ at each step
recovers $L x_n = L(x_n)$ and $L \widehat{x}_n = L(\widehat{x}_n)$ for all $n \in \mathbb{N}$
(`eq:recursion`, `ms.tex:508-514`). -/
theorem pdRecursiveEval_correct
    {A : H → Set H} {B : K → Set K} (L : H →L[ℝ] K) {C : H → H}
    {βEff : ℝ} {m : ℕ} {lam zeta : ℕ → ℝ} {ξ τ σ ε : ℝ} {x₀ : H} {μ₀ : K}
    {x xHat px ux uHatx : ℕ → H} {μ μHat pμ uμ uHatμ : ℕ → K}
    {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (hseq : IsPDDWIFOBSeq A B L C βEff m lam zeta ξ τ σ ε x₀ μ₀
      x xHat px ux uHatx μ μHat pμ uμ uHatμ α)
    {Lx LuHat LxHat : ℕ → K}
    (hLx0 : Lx 0 = L (x 0))
    (hLxHat0 : LxHat 0 = L (xHat 0))
    (hrec : ∀ n : ℕ,
      (Lx (n + 1), LuHat (n + 1), LxHat (n + 1)) =
        pdRecursiveEvalStep m n (lam n)
          (zeta n * Real.sqrt
            (dwifobBoundSq (pdMetricOp L τ σ) βEff (fun _ ↦ τ) lam
              (fun k ↦ WithLp.toLp 2 (px k, pμ k))
              (fun k ↦ WithLp.toLp 2 (x k, μ k))
              (fun k ↦ WithLp.toLp 2 (ux k, uμ k)) n) /
            (ε + metricNorm (pdMetricOp L τ σ) (WithLp.toLp 2 (uHatx (n + 1), uHatμ (n + 1)))))
          (α n) Lx (LxHat n) (L (px n))) :
    ∀ n : ℕ, Lx n = L (x n) ∧ LxHat n = L (xHat n) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hstep⟩ := isPDDWIFOBSeq_iff.mp hseq
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact ⟨hLx0, hLxHat0⟩
    | succ k =>
      have hk := ih k (Nat.lt_succ_self k)
      obtain ⟨_, _, hx_k, _, _, huHatx_k, _, hu_k, hxHat_k, _⟩ := hstep k
      have hrec_k := hrec k
      simp only [pdRecursiveEvalStep_apply, Prod.mk.injEq] at hrec_k
      obtain ⟨hLx_succ, hLuHat_succ, hLxHat_succ⟩ := hrec_k
      have hLx_eq : Lx (k + 1) = L (x (k + 1)) := by
        rw [hLx_succ, hk.1, hk.2, hx_k, map_add, map_smul, map_sub]
      have hLuHat_succ' : LuHat (k + 1) =
          Lx (k + 1) - ∑ i : Fin (min m k + 1), α k i • Lx (k - min m k + i.1 + 1) := by
        rw [hLuHat_succ, ← hLx_succ]
      have hLuHat_eq : LuHat (k + 1) = L (uHatx (k + 1)) := by
        rw [hLuHat_succ', hLx_eq, huHatx_k, map_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul]
        by_cases hi : i.1 = min m k
        · have hidx : k - min m k + i.1 + 1 = k + 1 := by omega
          rw [hidx, hLx_eq]
        · have hlt : k - min m k + i.1 + 1 < k + 1 := by omega
          rw [(ih _ hlt).1]
      have hux_eq : ux (k + 1) =
          (zeta k * Real.sqrt
            (dwifobBoundSq (pdMetricOp L τ σ) βEff (fun _ ↦ τ) lam
              (fun j ↦ WithLp.toLp 2 (px j, pμ j))
              (fun j ↦ WithLp.toLp 2 (x j, μ j))
              (fun j ↦ WithLp.toLp 2 (ux j, uμ j)) k) /
            (ε + metricNorm (pdMetricOp L τ σ)
              (WithLp.toLp 2 (uHatx (k + 1), uHatμ (k + 1))))) • uHatx (k + 1) := by
        have h1 := congrArg (fun z : WithLp 2 (H × K) ↦ z.ofLp.1) hu_k
        simpa [dwifobDeviation_apply] using h1
      have hLxHat_eq : LxHat (k + 1) = L (xHat (k + 1)) := by
        rw [hLxHat_succ, ← hLx_succ, ← hLuHat_succ', hLx_eq, hLuHat_eq, hxHat_k, hux_eq,
          map_add, map_smul]
      exact ⟨hLx_eq, hLxHat_eq⟩

end RecursiveEvaluation

/-! ### Primal-Dual Optimality Equivalence (`eq:pd-optimality`) -/

section OptimalityEquivalence

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- Fermat/Fenchel-Rockafellar optimality characterization (`eq:pd-optimality`, `ms.tex:550-553`):
for proper, convex, lower semicontinuous functions $f : K \to \overline{\mathbb{R}}$ and
$g : H \to \overline{\mathbb{R}}$ with full domain, $x^\star \in H$ globally minimizes
$x \mapsto f(Lx) + g(x)$ if and only if $0 \in L^* \partial f(L x^\star) + \partial g(x^\star)$. -/
theorem isMinOn_comp_add_iff_mem_zeroSet_subdifferential
    {f : K → EReal} {g : H → EReal} (L : H →L[ℝ] K)
    (hf : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {q : K × ℝ | f q.1 ≤ q.2})
    (hf_lsc : LowerSemicontinuous f)
    (hf_dom : ∀ y : K, f y ≠ ⊤)
    (hg : VariationalAnalysis.IsProperPotential g)
    (hg_conv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hg_lsc : LowerSemicontinuous g)
    (hg_dom : ∀ x : H, g x ≠ ⊤)
    (xStar : H) :
    IsMinOn (fun x ↦ f (L x) + g x) Set.univ xStar ↔
      xStar ∈ zeroSet (opAdd (fun x ↦ L.adjoint '' TauCeti.subdifferential (innerₗ K) f (L x))
        (TauCeti.subdifferential (innerₗ H) g)) := by
  constructor
  · intro hmin
    let _ := hg_lsc
    have hf_real (y : K) : f y = ((f y).toReal : EReal) :=
      (EReal.coe_toReal (hf_dom y) (hf.ne_bot y)).symm
    have hg_real (x : H) : g x = ((g x).toReal : EReal) :=
      (EReal.coe_toReal (hg_dom x) (hg.ne_bot x)).symm
    set rf : ℝ := (f (L xStar)).toReal
    set rg : ℝ := (g xStar).toReal
    have hmin_real (x : H) : rf + rg ≤ (f (L x)).toReal + (g x).toReal := by
      have hx := isMinOn_univ_iff.mp hmin x
      rw [hf_real (L xStar), hg_real xStar, hf_real (L x), hg_real x,
        ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
      exact hx
    let F : ℕ → Set K := fun n ↦ {y : K | f y ≤ (n : EReal)}
    have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦
      (lowerSemicontinuous_iff_isClosed_preimage.mp hf_lsc) (n : EReal)
    have hF_union : (⋃ n : ℕ, F n) = Set.univ := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, F, Set.mem_ofPred_eq]
      obtain ⟨n, hn⟩ := exists_nat_ge (f y).toReal
      refine ⟨n, ?_⟩
      rw [hf_real y]
      exact EReal.coe_le_coe_iff.mpr hn
    obtain ⟨n₀, y₀, hy₀⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_union
    let C₁ : Set (H × K × ℝ) := {q | f q.2.1 ≤ (q.2.2 : EReal)}
    have hC₁_conv : Convex ℝ C₁ :=
      hf_conv.linear_preimage (LinearMap.snd ℝ H (K × ℝ))
    let W : Set (H × K × ℝ) := Set.univ ×ˢ (interior (F n₀) ×ˢ Set.Ioi (n₀ : ℝ))
    have hW_sub : W ⊆ C₁ := fun q hq ↦ by
      have hy : f q.2.1 ≤ (n₀ : EReal) := interior_subset hq.2.1
      exact hy.trans (EReal.coe_le_coe_iff.mpr (le_of_lt hq.2.2))
    let q₀ : H × K × ℝ := ((0 : H), y₀, (n₀ : ℝ) + 1)
    have hq₀_int : q₀ ∈ interior C₁ :=
      interior_maximal hW_sub (isOpen_univ.prod (isOpen_interior.prod isOpen_Ioi))
        ⟨trivial, hy₀, by simp [q₀]⟩
    let C₂ : Set (H × K × ℝ) := {q | q.2.1 = L q.1 ∧ g q.1 ≤ ((rf + rg - q.2.2 : ℝ) : EReal)}
    have hC₂_conv : Convex ℝ C₂ := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      refine ⟨?_, ?_⟩
      · change a • q₁.2.1 + b • q₂.2.1 = L (a • q₁.1 + b • q₂.1)
        rw [hq₁.1, hq₂.1, map_add, map_smul, map_smul]
      · have hg_comb := hg_conv (x := (q₁.1, rf + rg - q₁.2.2)) (y := (q₂.1, rf + rg - q₂.2.2))
          hq₁.2 hq₂.2 ha hb hab
        simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hg_comb ⊢
        have ht_eq : a * (rf + rg - q₁.2.2) + b * (rf + rg - q₂.2.2) =
            rf + rg - (a * q₁.2.2 + b * q₂.2.2) := by
          linear_combination (rf + rg) * hab
        rwa [ht_eq] at hg_comb
    have hdisj : Disjoint (interior C₁) C₂ := by
      rw [Set.disjoint_left]
      intro q hq_int hq₂
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
      let q' : H × K × ℝ := (q.1, q.2.1, q.2.2 - δ / 2)
      have hq'_dist : dist q' q < δ := by
        simp only [q', Prod.dist_eq, dist_self, Real.dist_eq, sub_sub_cancel_left, abs_neg,
          abs_of_pos (half_pos hδ), max_eq_right (half_pos hδ).le]
        linarith
      have hq'_C₁ : q' ∈ C₁ := interior_subset (hball (Metric.mem_ball.mpr hq'_dist))
      have hf_le : (f q.2.1).toReal ≤ q.2.2 - δ / 2 := by
        have h := hq'_C₁
        change f q.2.1 ≤ ((q.2.2 - δ / 2 : ℝ) : EReal) at h
        rwa [hf_real q.2.1, EReal.coe_le_coe_iff] at h
      have hg_le : (g q.1).toReal ≤ rf + rg - q.2.2 := by
        have h := hq₂.2
        rwa [hg_real q.1, EReal.coe_le_coe_iff] at h
      have hsum := hmin_real q.1
      rw [← hq₂.1] at hsum
      linarith
    obtain ⟨φ, u, hφ₁, hφ₂⟩ :=
      geometric_hahn_banach_open hC₁_conv.interior isOpen_interior hC₂_conv hdisj
    have hφ_le_C₁ : ∀ q ∈ C₁, φ q ≤ u := fun q hq ↦ by
      have hlim : Tendsto (fun n : ℕ ↦ q + ((n : ℝ) + 1)⁻¹ • (q₀ - q)) atTop (𝓝 q) := by
        have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (tendsto_const_nhds (x := q)).add (h0.smul_const (q₀ - q))
      exact le_of_tendsto (φ.continuous.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun n ↦ (hφ₁ _ (hC₁_conv.add_smul_sub_mem_interior hq hq₀_int
          ⟨inv_pos.mpr (Nat.cast_add_one_pos n),
            inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩)).le)
    have hφ_split (x : H) (y : K) (t : ℝ) :
        φ (x, y, t) = φ (x, 0, 0) + φ (0, y, 0) + t * φ (0, 0, 1) := by
      have hxyz : ((x, y, t) : H × K × ℝ) = (x, 0, 0) + ((0, y, 0) + t • (0, 0, 1)) := by
        ext <;> simp
      rw [hxyz, map_add, map_add, map_smul, smul_eq_mul, add_assoc]
    have hφ_H : ∀ x : H, φ (x, 0, 0) = 0 := fun x ↦ by
      by_contra hx0
      let c₀ : ℝ := φ (0, y₀, 0) + ((n₀ : ℝ) + 1) * φ (0, 0, 1)
      let s : ℝ := (u - c₀ + 1) / φ (x, 0, 0)
      have hmem : (s • x, y₀, (n₀ : ℝ) + 1) ∈ interior C₁ :=
        interior_maximal hW_sub (isOpen_univ.prod (isOpen_interior.prod isOpen_Ioi))
          ⟨trivial, hy₀, by simp⟩
      have hlt := hφ₁ _ hmem
      have hsmul : ((s • x, (0 : K), (0 : ℝ)) : H × K × ℝ) = s • (x, 0, 0) := by
        ext <;> simp
      rw [hφ_split, hsmul, map_smul, smul_eq_mul, add_assoc] at hlt
      change s * φ (x, 0, 0) + c₀ < u at hlt
      have hs_mul : s * φ (x, 0, 0) = u - c₀ + 1 := div_mul_cancel₀ _ hx0
      linarith
    have hφ_eq (x : H) (y : K) (t : ℝ) : φ (x, y, t) = φ (0, y, 0) + t * φ (0, 0, 1) := by
      rw [hφ_split, hφ_H, zero_add]
    let qStar : H × K × ℝ := (xStar, L xStar, rf)
    have hqStar_C₁ : qStar ∈ C₁ := by
      change f (L xStar) ≤ (rf : EReal)
      rw [hf_real (L xStar)]
    have hqStar_C₂ : qStar ∈ C₂ := by
      refine ⟨rfl, ?_⟩
      change g xStar ≤ ((rf + rg - rf : ℝ) : EReal)
      rw [hg_real xStar, EReal.coe_le_coe_iff]
      dsimp only [rg]
      ring_nf
      exact le_rfl
    have hu_eq : φ (0, L xStar, 0) + rf * φ (0, 0, 1) = u := by
      have h1 := hφ_le_C₁ qStar hqStar_C₁
      have h2 := hφ₂ qStar hqStar_C₂
      rw [hφ_eq] at h1 h2
      linarith
    have ha_nonpos : φ (0, 0, 1) ≤ 0 := by
      have h1 := hφ_le_C₁ (xStar, L xStar, rf + 1) (by
        change f (L xStar) ≤ ((rf + 1 : ℝ) : EReal)
        rw [hf_real (L xStar), EReal.coe_le_coe_iff]
        linarith)
      rw [hφ_eq] at h1
      linarith
    have ha_ne_zero : φ (0, 0, 1) ≠ 0 := fun ha0 ↦ by
      have hu_Lx : φ (0, L xStar, 0) = u := by
        have h := hu_eq
        rw [ha0, mul_zero, add_zero] at h
        exact h
      have hK_le : ∀ y : K, φ (0, y, 0) ≤ u := fun y ↦ by
        have h1 := hφ_le_C₁ (0, y, (f y).toReal) (by
          change f y ≤ (((f y).toReal : ℝ) : EReal)
          conv_lhs => rw [hf_real y])
        rw [hφ_eq, ha0, mul_zero, add_zero] at h1
        exact h1
      have hK_eq : ∀ y : K, φ (0, y, 0) = u := fun y ↦ by
        refine le_antisymm (hK_le y) ?_
        have h1 := hK_le ((2 : ℝ) • L xStar - y)
        have hlin : ((0 : H), (2 : ℝ) • L xStar - y, (0 : ℝ)) =
            (2 : ℝ) • (0, L xStar, 0) - (0, y, 0) := by
          ext <;> simp
        rw [hlin, map_sub, map_smul, smul_eq_mul, hu_Lx] at h1
        linarith
      have h0 : φ (0, 0, 0) = 0 := map_zero φ
      have hu0 : u = 0 := (hK_eq 0).symm.trans h0
      have hq0_lt := hφ₁ q₀ hq₀_int
      rw [hφ_eq, ha0, mul_zero, add_zero, hK_eq y₀, hu0] at hq0_lt
      exact lt_irrefl 0 hq0_lt
    set a : ℝ := φ (0, 0, 1)
    have ha_neg : a < 0 := lt_of_le_of_ne ha_nonpos ha_ne_zero
    let inK : K →L[ℝ] H × K × ℝ :=
      (ContinuousLinearMap.inr ℝ H (K × ℝ)).comp (ContinuousLinearMap.inl ℝ K ℝ)
    let μStar : K := (InnerProductSpace.toDual ℝ K).symm (a⁻¹ • (φ.comp inK))
    have hμStar_apply (y : K) : φ (0, y, 0) = a * innerₗ K y μStar := by
      have h1 : innerₗ K y μStar = a⁻¹ * φ (0, y, 0) := by
        rw [innerₗ_apply_apply, real_inner_comm]
        change (InnerProductSpace.toDual ℝ K μStar) y = _
        rw [LinearIsometryEquiv.apply_symm_apply]
        rfl
      rw [h1, ← mul_assoc, mul_inv_cancel₀ ha_neg.ne, one_mul]
    have hμ_sub : -μStar ∈ TauCeti.subdifferential (innerₗ K) f (L xStar) := by
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ K) hf.ne_bot
        (hf_dom (L xStar))]
      intro y _
      have h1 := hφ_le_C₁ (0, y, (f y).toReal) (by
        change f y ≤ (((f y).toReal : ℝ) : EReal)
        conv_lhs => rw [hf_real y])
      rw [hφ_eq, hμStar_apply, ← hu_eq, hμStar_apply] at h1
      have hmul : a * ((f y).toReal + innerₗ K y μStar) ≤
          a * (rf + innerₗ K (L xStar) μStar) := by
        linarith
      have hdiv := mul_le_mul_of_nonpos_left hmul (inv_nonpos.mpr ha_neg.le)
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha_neg.ne, one_mul, one_mul] at hdiv
      rw [map_sub, LinearMap.sub_apply, map_neg, map_neg]
      dsimp only [rf] at hdiv ⊢
      linarith
    have hv_sub : L.adjoint μStar ∈ TauCeti.subdifferential (innerₗ H) g xStar := by
      rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg.ne_bot
        (hg_dom xStar)]
      intro x _
      have h1 := hφ₂ (x, L x, rf + rg - (g x).toReal) (by
        refine ⟨rfl, ?_⟩
        change g x ≤ ((rf + rg - (rf + rg - (g x).toReal) : ℝ) : EReal)
        rw [hg_real x, EReal.coe_le_coe_iff]
        ring_nf
        exact le_rfl)
      rw [hφ_eq, hμStar_apply, ← hu_eq, hμStar_apply] at h1
      have hadj (z : H) : innerₗ K (L z) μStar = innerₗ H z (L.adjoint μStar) := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right]
      rw [hadj xStar, hadj x] at h1
      have hmul : a * (rf + innerₗ H xStar (L.adjoint μStar)) ≤
          a * (innerₗ H x (L.adjoint μStar) + (rf + rg - (g x).toReal)) := by
        linarith
      have hdiv := mul_le_mul_of_nonpos_left hmul (inv_nonpos.mpr ha_neg.le)
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ha_neg.ne, one_mul, one_mul] at hdiv
      rw [map_sub, LinearMap.sub_apply]
      dsimp only [rg] at hdiv ⊢
      linarith
    rw [mem_zeroSet_iff, mem_opAdd_iff]
    exact ⟨L.adjoint (-μStar), ⟨-μStar, hμ_sub, rfl⟩, L.adjoint μStar, hv_sub, by
      rw [map_neg, neg_add_cancel]⟩
  · intro hzero
    rw [mem_zeroSet_iff, mem_opAdd_iff] at hzero
    obtain ⟨_, ⟨μStar, hμ_sub, rfl⟩, vStar, hv_sub, hsum⟩ := hzero
    have hv_eq : vStar = -L.adjoint μStar := eq_neg_of_add_eq_zero_right hsum
    rw [hv_eq] at hv_sub
    have hGStar_sub : L xStar ∈
        TauCeti.subdifferential (innerₗ K) (TauCeti.fenchelConjugate (innerₗ K) f) μStar := by
      simpa only [flip_innerₗ] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ K) hμ_sub
    have hzStar : WithLp.toLp 2 (xStar, μStar) ∈
        zeroSet (Optimization.chambollePockKKTOp g (TauCeti.fenchelConjugate (innerₗ K) f) L) :=
      Optimization.mem_zeroSet_chambollePockKKTOp_iff.mpr ⟨hv_sub, hGStar_sub⟩
    have hmin_swap :=
      Optimization.isMinOn_primal_of_mem_zeroSet_chambollePockKKTOp hf hf_conv hf_lsc hzStar
    simpa only [WithLp.ofLp_toLp, add_comm] using hmin_swap

end OptimalityEquivalence

end Papers.arxiv_2203_00028
