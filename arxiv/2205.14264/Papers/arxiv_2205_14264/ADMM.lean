module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Lessard, "The Analysis of
   Optimization Algorithms, A Dissipativity Approach", arXiv:2205.14264 (v1),
   https://arxiv.org/abs/2205.14264, DOI: https://doi.org/10.1109/MCS.2022.3157115. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2205_14264.Dissipativity
public import Papers.arxiv_2205_14264.SupplyRates

/-!
# Alternating Direction Method of Multipliers: Feedback Forms, SDP Certificate, and Tight Rates

Dissipativity analysis of the Alternating Direction Method of Multipliers (ADMM) for composite
unconstrained minimization $\min_x f(x) + g(x)$ from Laurent Lessard, *The Analysis of
Optimization Algorithms, A Dissipativity Approach* (`arXiv:2205.14264v1`, Sections 2.3 and 8):

## Main declarations

- **Proximal and subgradient feedback interconnections**: `admmProxFeedbackSystem` (explicit
  proximal loop), `admmGradFeedbackSystem` (implicit gradient/subgradient loop), trajectory
  equivalences (`isLTIFeedbackTrajectory_admmProx_iff`, `isLTIFeedbackTrajectory_admmGrad_iff`),
  first-order equivalence (`admm_prox_iff_grad`), and monotone subdifferential vs. firm
  nonexpansiveness (`admm_prox_firmNonexpansive_of_monotone_subdiff`).
- **Dissipation inequality and $4 \times 4$ SDP matrix**: `sectorZeroInfSupplyRate`,
  `admmSdpMatrix`, `admm_dissipation_eq_kroneckerQuadForm`, and dimension-independent geometric
  convergence `admm_hasGeometricRate_of_sdp`.
- **Analytic optimal SDP certificate**: `admmOptEta`, `admmOptRho`, `admmOptLam₂`, `admmOptP`,
  `admmOptP_posDef`, and `admm_optimal_sdp_feasible` at $\eta = 1 / \sqrt{L m}$ with rate
  $\rho = \sqrt{L} / (\sqrt{L} + \sqrt{m})$, $\lambda_1 = 1$, and $\lambda_2 = (L - m)^2 / L$.
- **Quadratic lower bound and Deng–Yin comparison**: `admmQuadUpdateFactor`,
  `admm_quadratic_iterates`, `admm_quadratic_lower_bound`, `dengYinBound`, and
  `admmOptRho_lt_dengYinBound`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2205.14264v1`): Section 2.3
(`eq:admm_prox`, `eq:admm_grad`, `fig:blkdiag_admm` / `fig3_admm`) and Section 8 (`eq:sectorlyap2`,
`eq:admm_sdp`, optimal certificate, `yinub`, and quadratic lower bound / `fig:admmplot`).
Errata: None.
-/

@[expose] public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_14264

/-! ### ADMM Updates and Feedback Interconnections -/

section ADMMFeedback

/-- Explicit proximal LTI feedback block for composite ADMM (`fig3_admm`, left panel) with state
`![z, w]`, oracle output `![u₁, u₂]`, and oracle input `![y₁, y₂]`. The stepsize `η` enters
through `admmProxOracles`. -/
def admmProxFeedbackSystem : LTIFeedbackSystem 2 2 where
  A := Matrix.of fun (i j : Fin 2) ↦ if i = 0 then 0 else if j = 0 then 0 else 1
  B := Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then 0 else 1) else if j = 0 then 1 else -1
  C := Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then 1 else -1) else if j = 0 then 0 else 1
  D := Matrix.of fun (i j : Fin 2) ↦ if i = 0 then 0 else if j = 0 then 1 else 0

/-- Proximal oracle tuple `(prox_{η f}, prox_{η g})` for the explicit ADMM loop. -/
def admmProxOracles {H : Type*} [NormedAddCommGroup H] (f g : H → EReal) (η : ℝ≥0) :
    Fin 2 → H → Set H :=
  fun i y ↦ match i with | 0 => {TauCeti.proximalMap f η y} | 1 => {TauCeti.proximalMap g η y}

/-- Proximal ADMM iteration (`eq:admm_prox`):
`x^{k+1} = prox_{η f}(z^k - w^k)`, `z^{k+1} = prox_{η g}(x^{k+1} + w^k)`, and
`w^{k+1} = w^k + x^{k+1} - z^{k+1}`. -/
def IsADMMProxIterates {H : Type*} [NormedAddCommGroup H] (f g : H → EReal) (η : ℝ≥0)
    (x z w : ℕ → H) : Prop :=
  ∀ k : ℕ,
    x (k + 1) = TauCeti.proximalMap f η (z k - w k) ∧
    z (k + 1) = TauCeti.proximalMap g η (x (k + 1) + w k) ∧
    w (k + 1) = w k + x (k + 1) - z (k + 1)

/-- Equivalence between proximal ADMM iterates `IsADMMProxIterates` and trajectories of
`admmProxFeedbackSystem` (`fig3_admm`, left). -/
theorem isLTIFeedbackTrajectory_admmProx_iff {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (f g : H → EReal) (η : ℝ≥0) (x z w : ℕ → H) :
    IsADMMProxIterates f g η x z w ↔
      IsLTIFeedbackTrajectory admmProxFeedbackSystem (admmProxOracles f g η)
        (fun k ↦ ![z k, w k])
        (fun k ↦ ![z k - w k, w k + x (k + 1)])
        (fun k ↦ ![x (k + 1), z (k + 1)]) := by
  rw [IsADMMProxIterates, isLTIFeedbackTrajectory_def]
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k i ↦ ?_⟩
    · obtain ⟨_, _, hw⟩ := h k
      ext i; fin_cases i
      · simp [admmProxFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two]
      · simp [admmProxFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two, hw]
        module
    · ext i; fin_cases i
      · simp [admmProxFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two]; module
      · simp [admmProxFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two]
    · obtain ⟨hx, hz, _⟩ := h k; fin_cases i
      · simp [admmProxOracles, hx]
      · simp [admmProxOracles, hz, add_comm]
  · rintro ⟨hξ, _, hΦ⟩ k
    have hξ1 := congr_fun (hξ k) 1
    simp only [admmProxFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two,
      Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, one_ne_zero, ↓reduceIte, zero_smul, one_smul,
      neg_smul, zero_add] at hξ1
    refine ⟨by simpa [admmProxOracles] using hΦ k 0,
      by simpa [admmProxOracles, add_comm] using hΦ k 1, by rw [hξ1]; module⟩

/-- Implicit gradient/subgradient LTI feedback block for composite ADMM (`fig3_admm`, right panel)
with stepsize `η : ℝ`, state `![z, w]`, oracle output `![u₁, u₂]`, and oracle input `![y₁, y₂]`. -/
def admmGradFeedbackSystem (η : ℝ) : LTIFeedbackSystem 2 2 where
  A := Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (if j = 0 then 1 else 0) else 0
  B := Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (-η) else (if j = 0 then 0 else η)
  C := Matrix.of fun (i j : Fin 2) ↦
    if i = 0 then (if j = 0 then 1 else -1) else if j = 0 then 1 else 0
  D := Matrix.of fun (i j : Fin 2) ↦ if i = 0 then (if j = 0 then -η else 0) else (-η)

/-- Oracle tuple `(∇f, ∂g)` for the implicit ADMM feedback interconnection. -/
def admmGradOracles {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradf : H → H) (g : H → EReal) : Fin 2 → H → Set H :=
  fun i y ↦ match i with | 0 => {gradf y} | 1 => TauCeti.subdifferential (innerₗ H) g y

/-- First-order gradient/subgradient ADMM iteration (`eq:admm_grad`):
`0 = ∇f(x^{k+1}) + η⁻¹ • (x^{k+1} - z^k + w^k)`,
`0 ∈ ∂g(z^{k+1}) + η⁻¹ • (z^{k+1} - x^{k+1} - w^k)`, and
`w^{k+1} = w^k + x^{k+1} - z^{k+1}`. -/
def IsADMMGradIterates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (gradf : H → H) (g : H → EReal) (η : ℝ) (x z w : ℕ → H) : Prop :=
  ∀ k : ℕ,
    gradf (x (k + 1)) + η⁻¹ • (x (k + 1) - z k + w k) = 0 ∧
    (∃ v ∈ TauCeti.subdifferential (innerₗ H) g (z (k + 1)),
      v + η⁻¹ • (z (k + 1) - x (k + 1) - w k) = 0) ∧
    w (k + 1) = w k + x (k + 1) - z (k + 1)

private lemma smul_eq_neg_of_add_inv_smul_eq_zero {H : Type*} [AddCommGroup H] [Module ℝ H]
    {η : ℝ} (hη : η ≠ 0) {u d : H} (h : u + η⁻¹ • d = 0) : η • u = -d := by
  have h1 : η • (u + η⁻¹ • d) = 0 := by rw [h, smul_zero]
  rw [smul_add, smul_inv_smul₀ hη] at h1; exact eq_neg_of_add_eq_zero_left h1

private lemma add_inv_smul_eq_zero_of_smul_eq_neg {H : Type*} [AddCommGroup H] [Module ℝ H]
    {η : ℝ} (hη : η ≠ 0) {u d : H} (h : η • u = -d) : u + η⁻¹ • d = 0 := by
  have h1 : η⁻¹ • (η • u) = η⁻¹ • (-d) := congr_arg (η⁻¹ • ·) h
  rw [inv_smul_smul₀ hη, smul_neg] at h1; exact add_eq_zero_iff_eq_neg.mpr h1

/-- Equivalence (`η ≠ 0`) between first-order ADMM iterates `IsADMMGradIterates` and trajectories
of `admmGradFeedbackSystem η` (`fig3_admm`, right) with `x^{k+1} = y₁^k` and `z^{k+1} = y₂^k`. -/
theorem isLTIFeedbackTrajectory_admmGrad_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {η : ℝ} (hη : η ≠ 0) (gradf : H → H) (g : H → EReal)
    (x z w : ℕ → H) :
    IsADMMGradIterates gradf g η x z w ↔
      ∃ u₂ : ℕ → H,
        IsLTIFeedbackTrajectory (admmGradFeedbackSystem η) (admmGradOracles gradf g)
          (fun k ↦ ![z k, w k])
          (fun k ↦ ![x (k + 1), z (k + 1)])
          (fun k ↦ ![gradf (x (k + 1)), u₂ k]) := by
  rw [IsADMMGradIterates]
  constructor
  · intro h
    choose u₂ hu₂_mem hu₂_eq using fun k ↦ (h k).2.1
    have hu₁ : ∀ k, η • gradf (x (k + 1)) = -(x (k + 1) - z k + w k) :=
      fun k ↦ smul_eq_neg_of_add_inv_smul_eq_zero hη (h k).1
    have hu₂ : ∀ k, η • u₂ k = -(z (k + 1) - x (k + 1) - w k) :=
      fun k ↦ smul_eq_neg_of_add_inv_smul_eq_zero hη (hu₂_eq k)
    refine ⟨u₂, fun k ↦ ?_, fun k ↦ ?_, fun k i ↦ ?_⟩
    · obtain ⟨_, _, hw⟩ := h k
      ext i; fin_cases i <;>
        simp only [admmGradFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two,
          Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
          one_smul, zero_smul, neg_smul, add_zero, zero_add, hu₁, hu₂, hw, neg_neg] <;>
        module
    · ext i; fin_cases i <;>
        simp only [admmGradFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two,
          Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero,
          one_smul, zero_smul, neg_smul, add_zero, hu₁, hu₂, neg_neg] <;>
        module
    · fin_cases i
      · simp [admmGradOracles]
      · exact hu₂_mem k
  · rintro ⟨u₂, hξ, hy, hΦ⟩ k
    have hξ0 := congr_fun (hξ k) 0; have hξ1 := congr_fun (hξ k) 1
    have hy0 := congr_fun (hy k) 0
    simp only [admmGradFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two,
      Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, one_ne_zero, one_smul, zero_smul,
      neg_smul, add_zero, zero_add] at hξ0 hξ1 hy0
    have hu₁ : η • gradf (x (k + 1)) = -(x (k + 1) - z k + w k) := by
      have h0 : x (k + 1) - (z k + -w k + -(η • gradf (x (k + 1)))) = 0 := by rw [← hy0]; module
      exact eq_of_sub_eq_zero (by convert h0 using 1; module)
    have hu₂ : η • u₂ k = -(z (k + 1) - x (k + 1) - w k) := by
      have h0 : z (k + 1) - (z k + (-(η • gradf (x (k + 1))) + -(η • u₂ k))) = 0 := by
        rw [← hξ0]; module
      rw [hu₁] at h0; exact eq_of_sub_eq_zero (by convert h0 using 1; module)
    refine ⟨add_inv_smul_eq_zero_of_smul_eq_neg hη hu₁,
      ⟨u₂ k, by simpa [admmGradOracles] using hΦ k 1,
        add_inv_smul_eq_zero_of_smul_eq_neg hη hu₂⟩, by rw [hξ1, hu₂]; module⟩

/-- Equivalence between proximal ADMM (`eq:admm_prox`) and first-order subgradient ADMM
(`eq:admm_grad`) on a real Hilbert space when `f` is convex with gradient `gradf`, `g` is proper,
lower semicontinuous, and convex, and `0 < η`. -/
theorem admm_prox_iff_grad {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_deriv : ∀ x : H, HasFDerivAt f (innerSL ℝ (gradf x)) x)
    (hg_prop : TauCeti.IsProper g)
    (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {η : ℝ≥0} (hη : 0 < η) (x z w : ℕ → H) :
    IsADMMProxIterates (fun y ↦ (f y : EReal)) g η x z w ↔
      IsADMMGradIterates gradf g (η : ℝ) x z w := by
  have hf_prop : TauCeti.IsProper (fun y ↦ (f y : EReal)) := TauCeti.isProper_coe f
  have hf_epi : Convex ℝ {p : H × ℝ | ((f p.1 : EReal)) ≤ p.2} := by
    simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hf_conv.convex_epigraph
  have hf_lsc : LowerSemicontinuous (fun y ↦ (f y : EReal)) :=
    (continuous_coe_real_ereal.comp
      (continuous_iff_continuousAt.mpr fun y ↦ (hf_deriv y).continuousAt)).lowerSemicontinuous
  refine forall_congr' fun k ↦ and_congr ?_ (and_congr_left fun _ ↦ ?_)
  · rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hf_prop hf_epi hf_lsc hη,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hf_prop hf_epi hη,
      TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hf_conv
        (hf_deriv (x (k + 1)))]
    refine ⟨fun h ↦ add_eq_zero_iff_neg_eq.mpr (by rw [← h, ← smul_neg]; congr 1; module),
      fun h ↦ ?_⟩
    have hneg := eq_neg_of_add_eq_zero_right h
    rw [show z k - w k - x (k + 1) = -(x (k + 1) - z k + w k) by module, smul_neg, hneg, neg_neg]
  · rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hη,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv hη]
    refine ⟨fun h ↦ ⟨(η : ℝ)⁻¹ • (x (k + 1) + w k - z (k + 1)), h, by
        rw [← smul_add, show x (k + 1) + w k - z (k + 1) + (z (k + 1) - x (k + 1) - w k) = 0 by
          module, smul_zero]⟩,
      fun ⟨v, hv, hveq⟩ ↦ ?_⟩
    have hv' : v = (η : ℝ)⁻¹ • (x (k + 1) + w k - z (k + 1)) := by
      rw [eq_neg_of_add_eq_zero_left hveq, ← smul_neg]; congr 1; module
    rwa [← hv']

/-- Correspondence between monotone subdifferentials (`∂g ∈ M_{0,∞}`) and firm nonexpansiveness of
the proximal operator (`prox_{η g} ∈ M_{0,1}`), together with the pointwise graph equivalence for
`0 < η`. -/
theorem admm_prox_firmNonexpansive_of_monotone_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → EReal}
    (hg_prop : TauCeti.IsProper g) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hg_lsc : LowerSemicontinuous g) {η : ℝ≥0} (hη : 0 < η) :
    IsMonotoneSubdiff (fun x : H ↦ TauCeti.subdifferential (innerₗ H) g x) ∧
      InSlopeClass 0 1 (TauCeti.proximalMap g η) ∧
      ∀ (y₁ y₂ u₁ u₂ : H),
        u₁ ∈ TauCeti.subdifferential (innerₗ H) g y₁ →
        u₂ ∈ TauCeti.subdifferential (innerₗ H) g y₂ →
        (TauCeti.proximalMap g η (y₁ + (η : ℝ) • u₁) = y₁ ∧
          TauCeti.proximalMap g η (y₂ + (η : ℝ) • u₂) = y₂ ∧
          (0 ≤ ⟪u₂ - u₁, y₂ - y₁⟫_ℝ ↔
            slopeSupplyRate 0 1 (y₁ + (η : ℝ) • u₁) (y₂ + (η : ℝ) • u₂) y₁ y₂ ≤ 0)) := by
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  have hp : ∀ y u, u ∈ TauCeti.subdifferential (innerₗ H) g y →
      TauCeti.proximalMap g η (y + (η : ℝ) • u) = y := fun y u hu ↦ by
    symm; rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hg_prop hg_conv hg_lsc hη,
      TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hg_prop hg_conv hη,
      add_sub_cancel_left, inv_smul_smul₀ hη_pos.ne']; exact hu
  refine ⟨isMonotoneSubdiff_subdifferential g,
    inSlopeClass_zero_one_proximalMap hg_prop hg_conv hg_lsc hη,
    fun y₁ y₂ u₁ u₂ hu₁ hu₂ ↦ ⟨hp y₁ u₁ hu₁, hp y₂ u₂ hu₂, ?_⟩⟩
  rw [slopeSupplyRate_zero_one_iff,
    show (y₂ + (η : ℝ) • u₂) - (y₁ + (η : ℝ) • u₁) = (y₂ - y₁) + (η : ℝ) • (u₂ - u₁) by module,
    inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    le_add_iff_nonneg_right, real_inner_comm (u₂ - u₁) (y₂ - y₁)]
  exact ⟨fun h ↦ mul_nonneg hη_pos.le h, fun h ↦ nonneg_of_mul_nonneg_right h hη_pos⟩

end ADMMFeedback

/-! ### ADMM Dissipation Inequality and $4 \times 4$ SDP Matrix -/

section ADMMSDP

/-- Limiting sector supply rate `S_C^{0,∞}(y, u) = -⟪y, u⟫_ℝ` for maximally monotone operators. -/
def sectorZeroInfSupplyRate {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (y u : H) : ℝ := -⟪y, u⟫_ℝ

/-- Symmetric $2 \times 2$ matrix representing `sectorZeroInfSupplyRate`. -/
def sectorZeroInfMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (i j : Fin 2) ↦ if i = j then 0 else -(1 / 2)

/-- Any subgradient pair `(y, u)` and `(yStar, uStar)` of `g : H → EReal` satisfies
`sectorZeroInfSupplyRate (y - yStar) (u - uStar) ≤ 0`. -/
theorem sectorZeroInfSupplyRate_sub_nonpos_of_mem_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (g : H → EReal) {y yStar u uStar : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) g y)
    (huStar : uStar ∈ TauCeti.subdifferential (innerₗ H) g yStar) :
    sectorZeroInfSupplyRate (y - yStar) (u - uStar) ≤ 0 := by
  rw [sectorZeroInfSupplyRate, real_inner_comm]
  linarith [isMonotoneSubdiff_subdifferential g hu huStar]

/-- Dividing `sectorSupplyRate 0 L y u` by `L` and sending `L → ∞` yields
`sectorZeroInfSupplyRate y u`. -/
theorem tendsto_div_sectorSupplyRate_zero_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (y u : H) :
    Tendsto (fun L : ℝ ↦ sectorSupplyRate 0 L y u / L) atTop
      (𝓝 (sectorZeroInfSupplyRate y u)) := by
  rw [tendsto_congr' (f₂ := fun L : ℝ ↦ sectorZeroInfSupplyRate y u + ‖u‖ ^ 2 / L)
    ((eventually_gt_atTop (0 : ℝ)).mono fun L hL ↦ by
      rw [sectorSupplyRate_apply, sectorZeroInfSupplyRate]; field_simp [hL.ne']; ring)]
  simpa using tendsto_const_nhds.add
    (tendsto_const_nhds.div_atTop (tendsto_id : Tendsto id atTop (atTop : Filter ℝ)))

/-- Next-state selector matrix `A_next` in `eq:admm_sdp`. -/
def admmSdpANext (η : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else -η) else if j = 3 then η else 0

/-- Current-state selector matrix `A_curr` in `eq:admm_sdp`. -/
def admmSdpACurr : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if i = 0 then (if j = 0 then 1 else 0) else if j = 1 then 1 else 0

/-- First oracle selector matrix `B₁` in `eq:admm_sdp`. -/
def admmSdpB₁ (η : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then -1 else if j = 2 then -η else 0)
    else if j = 2 then 1 else 0

/-- Second oracle selector matrix `B₂` in `eq:admm_sdp`. -/
def admmSdpB₂ (η : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun (i : Fin 2) (j : Fin 4) ↦
    if i = 0 then (if j = 0 then 1 else if j = 1 then 0 else -η) else if j = 3 then 1 else 0

/-- The $4 \times 4$ SDP matrix `M_ADMM` (`eq:admm_sdp`) whose negative semidefiniteness
`-admmSdpMatrix P ρ η lam₁ lam₂ m L ≥ 0` certifies the ADMM dissipation inequality
`eq:sectorlyap2`. -/
def admmSdpMatrix (P : Matrix (Fin 2) (Fin 2) ℝ) (ρ η lam₁ lam₂ m L : ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (admmSdpANext η)ᵀ * P * admmSdpANext η -
    ρ ^ 2 • (admmSdpACurrᵀ * P * admmSdpACurr) -
    lam₁ • ((admmSdpB₁ η)ᵀ * sectorMatrix m L * admmSdpB₁ η) -
    lam₂ • ((admmSdpB₂ η)ᵀ * sectorZeroInfMatrix * admmSdpB₂ η)

/-- `admmSdpMatrix` is symmetric whenever `P` is symmetric. -/
theorem isSymm_admmSdpMatrix {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsSymm)
    (ρ η lam₁ lam₂ m L : ℝ) :
    (admmSdpMatrix P ρ η lam₁ lam₂ m L).IsSymm := by
  have hQ₁ : ∀ a b, sectorMatrix m L a b = sectorMatrix m L b a :=
    fun a b ↦ congr_fun (congr_fun (isSymm_sectorMatrix m L) b) a
  have hQ₂ : sectorZeroInfMatrix.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hQ₂' : ∀ a b, sectorZeroInfMatrix a b = sectorZeroInfMatrix b a :=
    fun a b ↦ congr_fun (congr_fun hQ₂ b) a
  have hP' : ∀ a b, P a b = P b a := fun a b ↦ congr_fun (congr_fun hP b) a
  ext i j
  simp only [admmSdpMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Fin.sum_univ_two, hP', hQ₁, hQ₂']; ring

/-- Exact Kronecker quadratic form identity equating `MonotoneOperator.kroneckerQuadForm` of
`admmSdpMatrix` on `![Δz, Δw, Δu₁, Δu₂]` with the ADMM dissipation expression `eq:sectorlyap2`
on any real inner product space `H`. -/
theorem admm_dissipation_eq_kroneckerQuadForm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : Matrix (Fin 2) (Fin 2) ℝ) (ρ η lam₁ lam₂ m L : ℝ)
    (Δz Δw Δu₁ Δu₂ : H) :
    MonotoneOperator.kroneckerQuadForm (admmSdpMatrix P ρ η lam₁ lam₂ m L)
        ![Δz, Δw, Δu₁, Δu₂] =
      MonotoneOperator.kroneckerQuadForm P ![Δz - η • Δu₁ - η • Δu₂, η • Δu₂] -
        ρ ^ 2 * MonotoneOperator.kroneckerQuadForm P ![Δz, Δw] -
        lam₁ * sectorSupplyRate m L (Δz - Δw - η • Δu₁) Δu₁ -
        lam₂ * sectorZeroInfSupplyRate (Δz - η • Δu₁ - η • Δu₂) Δu₂ := by
  let ζ : Fin 4 → H := ![Δz, Δw, Δu₁, Δu₂]
  have hAnext : MonotoneOperator.kroneckerAct (admmSdpANext η) ζ =
      ![Δz - η • Δu₁ - η • Δu₂, η • Δu₂] := by
    ext i; fin_cases i <;>
      simp [ζ, admmSdpANext, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four]; module
  have hAcurr : MonotoneOperator.kroneckerAct admmSdpACurr ζ = ![Δz, Δw] := by
    ext i; fin_cases i <;> simp [ζ, admmSdpACurr, MonotoneOperator.kroneckerAct_apply]
  have hB₁ : MonotoneOperator.kroneckerAct (admmSdpB₁ η) ζ = ![Δz - Δw - η • Δu₁, Δu₁] := by
    ext i; fin_cases i <;>
      simp [ζ, admmSdpB₁, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four]; module
  have hB₂ : MonotoneOperator.kroneckerAct (admmSdpB₂ η) ζ = ![Δz - η • Δu₁ - η • Δu₂, Δu₂] := by
    ext i; fin_cases i <;>
      simp [ζ, admmSdpB₂, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_four]; module
  have hQ₁ : MonotoneOperator.kroneckerQuadForm (sectorMatrix m L)
      ![Δz - Δw - η • Δu₁, Δu₁] = sectorSupplyRate m L (Δz - Δw - η • Δu₁) Δu₁ := by
    simp only [MonotoneOperator.kroneckerQuadForm_def, MonotoneOperator.kroneckerAct_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sectorMatrix_zero_zero, sectorMatrix_zero_one, sectorMatrix_one_zero, sectorMatrix_one_one,
      sectorSupplyRate_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm Δu₁]; ring
  have hQ₂ : MonotoneOperator.kroneckerQuadForm sectorZeroInfMatrix
      ![Δz - η • Δu₁ - η • Δu₂, Δu₂] =
      sectorZeroInfSupplyRate (Δz - η • Δu₁ - η • Δu₂) Δu₂ := by
    simp only [MonotoneOperator.kroneckerQuadForm_def, MonotoneOperator.kroneckerAct_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sectorZeroInfMatrix, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
      sectorZeroInfSupplyRate, inner_add_left, real_inner_smul_left, real_inner_comm Δu₂]; ring
  change MonotoneOperator.kroneckerQuadForm (admmSdpMatrix P ρ η lam₁ lam₂ m L) ζ = _
  simp only [admmSdpMatrix, MonotoneOperator.kroneckerQuadForm_sub_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix,
    MonotoneOperator.kroneckerQuadForm_transpose_mul_mul, hAnext, hAcurr, hB₁, hB₂, hQ₁, hQ₂]

/-- Dimension-independent geometric convergence guarantee for ADMM from `eq:admm_sdp`:
if `P.PosDef`, `0 ≤ ρ`, `0 ≤ lam₁`, `0 ≤ lam₂`, `m < L`, and
`(-admmSdpMatrix P ρ η lam₁ lam₂ m L).PosSemidef`, then every trajectory of
`admmGradFeedbackSystem η` with `gradf ∈ InSmoothStrongConvexClass m L` and subdifferential
oracle `∂g` converges geometrically to any equilibrium `(ξStar, yStar, uStar)` with rate `ρ`. -/
theorem admm_hasGeometricRate_of_sdp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) {ρ η lam₁ lam₂ m L : ℝ}
    (hρ : 0 ≤ ρ) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂) (hmL : m < L)
    (hsdp : (-admmSdpMatrix P ρ η lam₁ lam₂ m L).PosSemidef)
    {gradf : H → H} (hf : InSmoothStrongConvexClass m L gradf) (g : H → EReal)
    {ξ : ℕ → Fin 2 → H} {y u : ℕ → Fin 2 → H}
    {ξStar : Fin 2 → H} {yStar uStar : Fin 2 → H}
    (htraj : IsLTIFeedbackTrajectory (admmGradFeedbackSystem η) (admmGradOracles gradf g) ξ y u)
    (heq : IsLTIFeedbackEquilibrium (admmGradFeedbackSystem η) (admmGradOracles gradf g)
      ξStar yStar uStar) :
    HasGeometricRate ρ (fun k ↦ WithLp.toLp 2 (ξ k)) (WithLp.toLp 2 ξStar) ∧
      ∃ K > 0, ∀ k : ℕ,
        ‖ξ k 0 - ξStar 0‖ ≤ K * ρ ^ k * ‖WithLp.toLp 2 (ξ 0) - WithLp.toLp 2 ξStar‖ ∧
        ‖ξ k 1 - ξStar 1‖ ≤ K * ρ ^ k * ‖WithLp.toLp 2 (ξ 0) - WithLp.toLp 2 ξStar‖ := by
  obtain ⟨hshift_traj, hshift_eq⟩ := isLTIFeedbackTrajectory_sub_equilibrium htraj heq
  obtain ⟨hξ, hy, hΦ⟩ := hshift_traj; obtain ⟨_, _, hΦs⟩ := hshift_eq
  have hf_slope : InSlopeClass m L gradf := inSlopeClass_of_inSmoothStrongConvexClass hmL hf
  have hpiLp : HasGeometricRate ρ (fun k ↦ WithLp.toLp 2 (ξ k)) (WithLp.toLp 2 ξStar) := by
    refine hasGeometricRate_of_quadStorage_dissipation (H := H) hP hρ
      (S := fun k ↦ lam₁ * sectorSupplyRate m L (y k 0 - yStar 0) (u k 0 - uStar 0) +
        lam₂ * sectorZeroInfSupplyRate (y k 1 - yStar 1) (u k 1 - uStar 1))
      (fun k ↦ ?_) (fun k ↦ ?_)
    · set Δz : H := ξ k 0 - ξStar 0; set Δw : H := ξ k 1 - ξStar 1
      set Δu₁ : H := u k 0 - uStar 0; set Δu₂ : H := u k 1 - uStar 1
      have hquad := kroneckerQuadForm_nonpos_of_neg_posSemidef (H := H) hsdp ![Δz, Δw, Δu₁, Δu₂]
      rw [admm_dissipation_eq_kroneckerQuadForm] at hquad
      have hk0 := congr_fun (hξ k) 0; have hk1 := congr_fun (hξ k) 1
      have hy0 := congr_fun (hy k) 0; have hy1 := congr_fun (hy k) 1
      simp only [admmGradFeedbackSystem, MonotoneOperator.kroneckerAct_apply, Fin.sum_univ_two,
        Pi.add_apply, Pi.sub_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        one_smul, zero_smul, neg_smul, add_zero, zero_add] at hk0 hk1 hy0 hy1
      have hnext_eq : WithLp.ofLp (WithLp.toLp 2 (ξ (k + 1)) - WithLp.toLp 2 ξStar) =
          ![Δz - η • Δu₁ - η • Δu₂, η • Δu₂] := by
        ext i; fin_cases i
        · change ξ (k + 1) 0 - ξStar 0 = Δz - η • Δu₁ - η • Δu₂
          rw [hk0]; simp only [Δz, Δu₁, Δu₂]; module
        · change ξ (k + 1) 1 - ξStar 1 = η • Δu₂; rw [hk1]
      have hcurr_eq : WithLp.ofLp (WithLp.toLp 2 (ξ k) - WithLp.toLp 2 ξStar) = ![Δz, Δw] := by
        ext i; fin_cases i <;> rfl
      have hy0_eq : y k 0 - yStar 0 = Δz - Δw - η • Δu₁ := by
        rw [hy0]; simp only [Δz, Δw, Δu₁]; module
      have hy1_eq : y k 1 - yStar 1 = Δz - η • Δu₁ - η • Δu₂ := by
        rw [hy1]; simp only [Δz, Δu₁, Δu₂]; module
      change _ ≤ lam₁ * sectorSupplyRate m L (y k 0 - yStar 0) Δu₁ +
        lam₂ * sectorZeroInfSupplyRate (y k 1 - yStar 1) Δu₂
      rw [hnext_eq, hcurr_eq, hy0_eq, hy1_eq]; linarith
    · have hsec1 : sectorSupplyRate m L (y k 0 - yStar 0) (u k 0 - uStar 0) ≤ 0 := by
        have hu₁ : u k 0 = gradf (y k 0) := by simpa [admmGradOracles] using hΦ k 0
        have hu₁s : uStar 0 = gradf (yStar 0) := by simpa [admmGradOracles] using hΦs 0
        rw [hu₁, hu₁s]; exact sectorSupplyRate_sub_nonpos_of_inSlopeClass hf_slope (y k 0) (yStar 0)
      have hsec2 : sectorZeroInfSupplyRate (y k 1 - yStar 1) (u k 1 - uStar 1) ≤ 0 :=
        sectorZeroInfSupplyRate_sub_nonpos_of_mem_subdifferential g
          (by simpa [admmGradOracles] using hΦ k 1) (by simpa [admmGradOracles] using hΦs 1)
      linarith [mul_nonpos_of_nonneg_of_nonpos hlam₁ hsec1,
        mul_nonpos_of_nonneg_of_nonpos hlam₂ hsec2]
  have hcoord : ∀ (i : Fin 2) (k : ℕ),
      ‖ξ k i - ξStar i‖ ≤ ‖WithLp.toLp 2 (ξ k) - WithLp.toLp 2 ξStar‖ := fun i k ↦
    le_of_sq_le_sq (by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun j : Fin 2 ↦ ‖ξ k j - ξStar j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) (norm_nonneg _)
  exact ⟨hpiLp, hpiLp.choose, hpiLp.choose_spec.1, fun k ↦
    ⟨(hcoord 0 k).trans (hpiLp.choose_spec.2 k), (hcoord 1 k).trans (hpiLp.choose_spec.2 k)⟩⟩

end ADMMSDP

/-! ### Explicit Analytic Optimal ADMM SDP Certificate -/

section OptimalCertificate

/-- Optimal ADMM stepsize `η = 1 / √(L * m)` (`main.tex` line 581). -/
def admmOptEta (m L : ℝ) : ℝ := 1 / Real.sqrt (L * m)

/-- Optimal ADMM geometric convergence rate `ρ = √L / (√L + √m)` (`main.tex` line 581). -/
def admmOptRho (m L : ℝ) : ℝ := Real.sqrt L / (Real.sqrt L + Real.sqrt m)

/-- Optimal second sector multiplier `λ₂ = (L - m)^2 / L` (`main.tex` line 581). -/
def admmOptLam₂ (m L : ℝ) : ℝ := (L - m) ^ 2 / L

/-- Analytic optimal $2 \times 2$ storage matrix `P` (`main.tex` line 583). -/
def admmOptP (m L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((Real.sqrt m * (Real.sqrt L + Real.sqrt m) * (L - m)) / 2) •
    Matrix.of fun (i j : Fin 2) ↦ if i = j then 1 else Real.sqrt (m / L)

private lemma dotProduct_admmOptP_mulVec {m L : ℝ} (hm : 0 ≤ m) {u v : ℝ} :
    ![u, v] ⬝ᵥ (admmOptP m L *ᵥ ![u, v]) =
      ((Real.sqrt m * (Real.sqrt L + Real.sqrt m) * (L - m)) / 2) *
        (u ^ 2 + 2 * (Real.sqrt m / Real.sqrt L) * u * v + v ^ 2) := by
  have hsqrt_div : Real.sqrt (m / L) = Real.sqrt m / Real.sqrt L := Real.sqrt_div hm L
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, admmOptP, hsqrt_div]; ring

private lemma sqrt_mul_eq_and_sq {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    Real.sqrt (L * m) = Real.sqrt L * Real.sqrt m ∧ Real.sqrt m ^ 2 = m ∧ Real.sqrt L ^ 2 = L :=
  ⟨Real.sqrt_mul hL.le m, Real.sq_sqrt hm.le, Real.sq_sqrt hL.le⟩

/-- Positive definiteness of the analytic storage matrix `admmOptP m L` whenever `0 < m < L`. -/
theorem admmOptP_posDef {m L : ℝ} (hm : 0 < m) (hmL : m < L) : (admmOptP m L).PosDef := by
  have hL : 0 < L := hm.trans hmL
  have ha : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hb : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) fun x hx ↦ ?_
  have hxsq : 0 < x 0 ^ 2 + x 1 ^ 2 := by
    by_contra hle
    have h0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have h1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (by ext i; fin_cases i <;> simp [h0, h1])
  rw [star_trivial, show x = ![x 0, x 1] by ext i; fin_cases i <;> rfl,
    dotProduct_admmOptP_mulVec hm.le,
    show ((Real.sqrt m * (Real.sqrt L + Real.sqrt m) * (L - m)) / 2) *
          (x 0 ^ 2 + 2 * (Real.sqrt m / Real.sqrt L) * x 0 * x 1 + x 1 ^ 2) =
        ((Real.sqrt m * (Real.sqrt L + Real.sqrt m) * (L - m)) / (2 * Real.sqrt L)) *
          ((Real.sqrt L - Real.sqrt m) * (x 0 ^ 2 + x 1 ^ 2) + Real.sqrt m * (x 0 + x 1) ^ 2) by
      field_simp [hb.ne']; ring]
  have hLm : 0 < L - m := sub_pos.mpr hmL
  have hsub : 0 < Real.sqrt L - Real.sqrt m := sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hmL)
  exact mul_pos (by positivity) (by nlinarith [sq_nonneg (x 0 + x 1)])

private lemma dotProduct_neg_admmSdpMatrix_mulVec (P : Matrix (Fin 2) (Fin 2) ℝ)
    (ρ η lam₁ lam₂ m L : ℝ) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ ((-admmSdpMatrix P ρ η lam₁ lam₂ m L) *ᵥ x) =
      ρ ^ 2 * (![x 0, x 1] ⬝ᵥ (P *ᵥ ![x 0, x 1])) -
        (![x 0 - η * x 2 - η * x 3, η * x 3] ⬝ᵥ (P *ᵥ ![x 0 - η * x 2 - η * x 3, η * x 3])) +
        lam₁ * sectorSupplyRate m L (x 0 - x 1 - η * x 2) (x 2) +
        lam₂ * sectorZeroInfSupplyRate (x 0 - η * x 2 - η * x 3) (x 3) := by
  have hk := admm_dissipation_eq_kroneckerQuadForm (H := ℝ) P ρ η lam₁ lam₂ m L
    (x 0) (x 1) (x 2) (x 3)
  have hvec : (![x 0, x 1, x 2, x 3] : Fin 4 → ℝ) = x := by ext i; fin_cases i <;> rfl
  have hquad : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ),
      MonotoneOperator.kroneckerQuadForm M v = v ⬝ᵥ (M *ᵥ v) := fun M v ↦ by
    simp [MonotoneOperator.kroneckerQuadForm_def, MonotoneOperator.kroneckerAct_apply,
      dotProduct, Matrix.mulVec]
  rw [hvec, hquad, hquad, hquad] at hk
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, smul_eq_mul] at hk ⊢; linarith

/-- Exact rank-one sum-of-squares factorization of the optimal ADMM SDP quadratic form for
`0 < m < L`. -/
theorem admm_optimal_sdp_quadForm_eq {m L : ℝ} (hm : 0 < m) (hmL : m < L) (x : Fin 4 → ℝ) :
    star x ⬝ᵥ
        ((-admmSdpMatrix (admmOptP m L) (admmOptRho m L) (admmOptEta m L) 1
          (admmOptLam₂ m L) m L) *ᵥ x) =
      ((Real.sqrt L + Real.sqrt m) / (2 * Real.sqrt m * L)) *
        (Real.sqrt (L * m) * (Real.sqrt m * x 0 - Real.sqrt L * x 1) -
          (Real.sqrt L + Real.sqrt m) * x 2) ^ 2 := by
  have hL : 0 < L := hm.trans hmL
  obtain ⟨hsqrt_mul, ha_sq, hb_sq⟩ := sqrt_mul_eq_and_sq hm hL
  rw [dotProduct_neg_admmSdpMatrix_mulVec, dotProduct_admmOptP_mulVec hm.le,
    dotProduct_admmOptP_mulVec hm.le]
  set a : ℝ := Real.sqrt m; set b : ℝ := Real.sqrt L
  have ha : 0 < a := Real.sqrt_pos.mpr hm; have hb : 0 < b := Real.sqrt_pos.mpr hL
  have hab_sum : b + a ≠ 0 := (add_pos hb ha).ne'
  simp only [admmOptRho, admmOptEta, admmOptLam₂, sectorSupplyRate_apply, sectorZeroInfSupplyRate,
    Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, hsqrt_mul]
  change (b / (b + a)) ^ 2 * _ - _ + 1 * _ + ((L - m) ^ 2 / L) * _ =
    ((b + a) / (2 * a * L)) * (b * a * (a * x 0 - b * x 1) - (b + a) * x 2) ^ 2
  rw [ha_sq.symm, hb_sq.symm]; field_simp [ha.ne', hb.ne', hab_sum]; ring

/-- Analytic feasibility of the $4 \times 4$ ADMM SDP (`eq:admm_sdp`) for all `0 < m < L` at
`η = 1 / √(L * m)`, `ρ = √L / (√L + √m)`, `λ₁ = 1`, `λ₂ = (L - m)^2 / L`, and `P = admmOptP m L`.
-/
theorem admm_optimal_sdp_feasible {m L : ℝ} (hm : 0 < m) (hmL : m < L) :
    (-admmSdpMatrix (admmOptP m L) (admmOptRho m L) (admmOptEta m L) 1
      (admmOptLam₂ m L) m L).PosSemidef := by
  have hL : 0 < L := hm.trans hmL
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((isSymm_admmSdpMatrix (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
      _ _ _ _ _ _).neg) fun x ↦ ?_
  rw [admm_optimal_sdp_quadForm_eq hm hmL x]; positivity

end OptimalCertificate

/-! ### Quadratic Lower Bound and Deng–Yin Comparison -/

section QuadraticLowerBoundAndDengYin

/-- Explicit proximal operator of the quadratic potential `y ↦ c / 2 * ‖y‖ ^ 2` (`c ≥ 0`, `η > 0`)
on a real Hilbert space: `prox_{η (c/2 ‖·‖^2)}(x) = (1 + η * c)⁻¹ • x`. -/
theorem proximalMap_half_mul_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) {η : ℝ≥0} (hη : 0 < η) (x : H) :
    TauCeti.proximalMap (fun y : H ↦ ((c / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) η x =
      (1 + (η : ℝ) * c)⁻¹ • x := by
  let q : H → ℝ := fun y ↦ c / 2 * ‖y‖ ^ 2
  have hq_prop : TauCeti.IsProper (fun y ↦ (q y : EReal)) := TauCeti.isProper_coe q
  have hq_conv : ConvexOn ℝ Set.univ q := by
    have hnorm : ConvexOn ℝ Set.univ (fun y : H ↦ ‖y‖ ^ 2) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
          norm_add_le (a • x) (b • y)
      have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
        nlinarith [norm_nonneg (a • x + b • y)]
      have h1 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        calc _ = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
          _ = _ := by ring
      simpa only [smul_eq_mul] using
        hsq.trans (by nlinarith [mul_nonneg ha hb, sq_nonneg (‖x‖ - ‖y‖)])
    simpa only [q, smul_eq_mul] using hnorm.smul (by positivity : 0 ≤ c / 2)
  have hq_epi : Convex ℝ {p : H × ℝ | ((q p.1 : EReal)) ≤ p.2} := by
    simpa only [EReal.coe_le_coe_iff, Set.mem_univ, true_and] using hq_conv.convex_epigraph
  have hq_deriv : ∀ y : H, HasFDerivAt q (innerSL ℝ (c • y)) y := fun y ↦ by
    refine (((hasStrictFDerivAt_norm_sq y).hasFDerivAt).const_smul (c / 2)).congr_fderiv ?_
    ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, nsmul_eq_mul,
      smul_eq_mul]; ring
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  have hden : 1 + (η : ℝ) * c ≠ 0 := by positivity
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hq_prop hq_epi
      ((continuous_coe_real_ereal.comp
        (continuous_iff_continuousAt.mpr fun y ↦ (hq_deriv y).continuousAt)).lowerSemicontinuous)
      hη,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential hq_prop hq_epi hη,
    TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt hq_conv
      (hq_deriv ((1 + (η : ℝ) * c)⁻¹ • x))]
  calc (η : ℝ)⁻¹ • (x - (1 + (η : ℝ) * c)⁻¹ • x)
      = ((η : ℝ)⁻¹ * (1 - (1 + (η : ℝ) * c)⁻¹)) • x := by module
    _ = (c * (1 + (η : ℝ) * c)⁻¹) • x := by congr 1; field_simp [hη_pos.ne', hden]; ring
    _ = c • ((1 + (η : ℝ) * c)⁻¹ • x) := by rw [smul_smul]

/-- Scalar contraction factor `(1 + η^2 * δ * lam) / ((1 + η * δ) * (1 + η * lam))` for ADMM
applied to quadratic potentials `f(x) = lam/2 ‖x‖^2` and `g(x) = δ/2 ‖x‖^2` (`main.tex` line 571).
-/
def admmQuadUpdateFactor (η δ lam : ℝ) : ℝ :=
  (1 + η ^ 2 * δ * lam) / ((1 + η * δ) * (1 + η * lam))

/-- Closed-form proximal ADMM update on quadratic potentials `f(x) = lam/2 ‖x‖^2` (`lam ≥ 0`)
and `g(x) = δ/2 ‖x‖^2` (`δ ≥ 0`): when initialized with `w 0 = (η * δ) • z 0`, the iterates
satisfy `z (k + 1) = admmQuadUpdateFactor η δ lam • z k` and `w (k + 1) = (η * δ) • z (k + 1)`
for every `k : ℕ` (`main.tex` line 571). -/
theorem admm_quadratic_iterates {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {lam δ : ℝ} (hlam : 0 ≤ lam) (hδ : 0 ≤ δ) {η : ℝ≥0} (hη : 0 < η)
    {x z w : ℕ → H}
    (hadmm : IsADMMProxIterates (fun y : H ↦ ((lam / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
      (fun y : H ↦ ((δ / 2 * ‖y‖ ^ 2 : ℝ) : EReal)) η x z w)
    (hw0 : w 0 = ((η : ℝ) * δ) • z 0) :
    ∀ k : ℕ, z (k + 1) = admmQuadUpdateFactor (η : ℝ) δ lam • z k ∧
      w (k + 1) = ((η : ℝ) * δ) • z (k + 1) := by
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  have hden_lam : 1 + (η : ℝ) * lam ≠ 0 := by positivity
  have hden_δ : 1 + (η : ℝ) * δ ≠ 0 := by positivity
  have hstep : ∀ k : ℕ, w k = ((η : ℝ) * δ) • z k →
      z (k + 1) = admmQuadUpdateFactor (η : ℝ) δ lam • z k ∧
      w (k + 1) = ((η : ℝ) * δ) • z (k + 1) := fun k hwk ↦ by
    obtain ⟨hxk, hzk, hwk1⟩ := hadmm k
    rw [proximalMap_half_mul_norm_sq hlam hη] at hxk; rw [proximalMap_half_mul_norm_sq hδ hη] at hzk
    have hxk' : x (k + 1) = ((1 + (η : ℝ) * lam)⁻¹ * (1 - (η : ℝ) * δ)) • z k := by
      rw [hxk, hwk]; module
    have hsum : x (k + 1) + w k = ((1 + (η : ℝ) ^ 2 * δ * lam) / (1 + (η : ℝ) * lam)) • z k := by
      rw [hxk', hwk, ← add_smul]; congr 1; field_simp [hden_lam]; ring
    have hz_eq : z (k + 1) = admmQuadUpdateFactor (η : ℝ) δ lam • z k := by
      rw [hzk, hsum, smul_smul, admmQuadUpdateFactor]; congr 1; field_simp [hden_δ, hden_lam]
    refine ⟨hz_eq, ?_⟩
    rw [hwk1, add_comm (w k) (x (k + 1)), hsum, hz_eq, admmQuadUpdateFactor, ← sub_smul, smul_smul]
    congr 1; field_simp [hden_δ, hden_lam]; ring
  intro k; induction k with | zero => exact hstep 0 hw0 | succ k ih => exact hstep (k + 1) ih.2

/-- Supremum of the quadratic ADMM contraction factor over `δ ≥ 0` and `lam ∈ [m, L]`
(`main.tex` line 575). -/
def admmQuadRateSup (η m L : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ δ ≥ 0, ∃ lam ∈ Set.Icc m L, r = admmQuadUpdateFactor η δ lam}

/-- Quadratic lower bound (`main.tex` lines 575–576): for `0 < m ≤ L` and `η > 0`,
`max (1 / (1 + η * m)) (η * L / (1 + η * L)) ≤ admmQuadRateSup η m L`, every uniform geometric
rate `ρ > 0` across all quadratic instances satisfies `admmQuadRateSup η m L ≤ ρ`, and at
`η = admmOptEta m L` the lower bound equals `admmOptRho m L`. -/
theorem admm_quadratic_lower_bound {m L : ℝ} (hm : 0 < m) (hmL : m ≤ L) {η : ℝ} (hη : 0 < η) :
    max (1 / (1 + η * m)) (η * L / (1 + η * L)) ≤ admmQuadRateSup η m L ∧
      (∀ ρ : ℝ, 0 < ρ →
        (∀ (δ : ℝ) (lam : ℝ), 0 ≤ δ → lam ∈ Set.Icc m L →
          HasGeometricRate ρ (fun k : ℕ ↦ admmQuadUpdateFactor η δ lam ^ k) 0) →
        admmQuadRateSup η m L ≤ ρ) ∧
      max (1 / (1 + admmOptEta m L * m)) (admmOptEta m L * L / (1 + admmOptEta m L * L)) =
        admmOptRho m L := by
  have hL : 0 < L := hm.trans_le hmL
  have hS_bdd : BddAbove {r : ℝ | ∃ δ ≥ 0, ∃ lam ∈ Set.Icc m L,
      r = admmQuadUpdateFactor η δ lam} := by
    refine ⟨1, ?_⟩; rintro r ⟨δ, hδ, lam, hlam, rfl⟩
    have hlam_nn : 0 ≤ lam := hm.le.trans hlam.1
    rw [admmQuadUpdateFactor, div_le_one (by positivity)]
    nlinarith [mul_nonneg hη.le hδ, mul_nonneg hη.le hlam_nn]
  have hleft_le : 1 / (1 + η * m) ≤ admmQuadRateSup η m L := by
    refine le_csSup hS_bdd ⟨0, le_rfl, m, ⟨le_rfl, hmL⟩, ?_⟩
    rw [admmQuadUpdateFactor]; have hm1 : 1 + η * m ≠ 0 := by positivity
    field_simp [hm1]; ring
  have hright_le : η * L / (1 + η * L) ≤ admmQuadRateSup η m L := by
    have hL1 : 0 < 1 + η * L := by positivity
    rcases le_or_gt (η * L) 1 with hsmall_L | hbig_L
    · exact (by
        rw [div_le_div_iff₀ hL1 (by positivity)]
        have hm_le_L : η * m ≤ η * L := mul_le_mul_of_nonneg_left hmL hη.le
        nlinarith [mul_nonneg hη.le hm.le] : η * L / (1 + η * L) ≤ 1 / (1 + η * m)).trans hleft_le
    · have hnum_pos : 0 < η * L - 1 := sub_pos.mpr hbig_L
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_gt⟩ := exists_nat_gt ((η * L - 1) / (ε * η * (1 + η * L)))
      set d : ℝ := (δ : ℝ)
      have hd_pos : 0 < d := lt_trans (by positivity) hδ_gt
      have hd1 : 0 < 1 + η * d := by positivity
      have hle_sup : admmQuadUpdateFactor η d L ≤ admmQuadRateSup η m L :=
        le_csSup hS_bdd ⟨d, hd_pos.le, L, ⟨hmL, le_rfl⟩, rfl⟩
      have hdiff : η * L / (1 + η * L) - admmQuadUpdateFactor η d L =
          (η * L - 1) / ((1 + η * d) * (1 + η * L)) := by
        rw [admmQuadUpdateFactor]; field_simp [hL1.ne', hd1.ne']; ring
      have hsmall : (η * L - 1) / ((1 + η * d) * (1 + η * L)) ≤ ε := by
        rw [div_le_iff₀ (mul_pos hd1 hL1)]
        have h1 : η * L - 1 < d * (ε * η * (1 + η * L)) := (div_lt_iff₀ (by positivity)).mp hδ_gt
        linarith [mul_pos hε hL1]
      linarith
  have hrho_bound : ∀ ρ : ℝ, 0 < ρ →
      (∀ (δ : ℝ) (lam : ℝ), 0 ≤ δ → lam ∈ Set.Icc m L →
        HasGeometricRate ρ (fun k : ℕ ↦ admmQuadUpdateFactor η δ lam ^ k) 0) →
      admmQuadRateSup η m L ≤ ρ := fun ρ hρ hgeom ↦ by
    refine csSup_le ⟨admmQuadUpdateFactor η 0 m, 0, le_rfl, m, ⟨le_rfl, hmL⟩, rfl⟩ ?_
    rintro r ⟨δ, hδ, lam, hlam, rfl⟩
    have hr_nn : 0 ≤ admmQuadUpdateFactor η δ lam := by
      have hlam_nn : 0 ≤ lam := hm.le.trans hlam.1; rw [admmQuadUpdateFactor]; positivity
    obtain ⟨K, _, hbound⟩ := hgeom δ lam hδ hlam
    by_contra! hgt
    obtain ⟨N, hN⟩ := exists_nat_gt (K / (admmQuadUpdateFactor η δ lam / ρ - 1))
    have hsub : 0 < admmQuadUpdateFactor η δ lam / ρ - 1 :=
      sub_pos.mpr ((one_lt_div hρ).mpr hgt)
    have hpow : 1 + (N : ℝ) * (admmQuadUpdateFactor η δ lam / ρ - 1) ≤
        (admmQuadUpdateFactor η δ lam / ρ) ^ N := by
      simpa only [add_sub_cancel] using
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ admmQuadUpdateFactor η δ lam / ρ - 1) N
    have hN' : K < (N : ℝ) * (admmQuadUpdateFactor η δ lam / ρ - 1) :=
      (div_lt_iff₀ hsub).mp hN
    have hKN : K < admmQuadUpdateFactor η δ lam ^ N / ρ ^ N := by rw [← div_pow]; linarith
    have hbN := hbound N
    simp only [sub_zero, pow_zero, abs_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr_nn N)] at hbN
    have hdiv_le : admmQuadUpdateFactor η δ lam ^ N / ρ ^ N ≤ K :=
      (div_le_iff₀ (pow_pos hρ N)).mpr hbN
    linarith
  have hopt_eq :
      max (1 / (1 + admmOptEta m L * m)) (admmOptEta m L * L / (1 + admmOptEta m L * L)) =
        admmOptRho m L := by
    obtain ⟨hsqrt_mul, ha_sq, hb_sq⟩ := sqrt_mul_eq_and_sq hm hL
    set a : ℝ := Real.sqrt m; set b : ℝ := Real.sqrt L
    have ha : 0 < a := Real.sqrt_pos.mpr hm; have hb : 0 < b := Real.sqrt_pos.mpr hL
    have hab_sum : b + a ≠ 0 := (add_pos hb ha).ne'
    have h1 : 1 / (1 + admmOptEta m L * m) = admmOptRho m L := by
      dsimp [admmOptEta, admmOptRho]; rw [hsqrt_mul]
      change 1 / (1 + 1 / (b * a) * m) = b / (b + a)
      rw [ha_sq.symm]; field_simp [ha.ne', hb.ne', hab_sum]
    have h2 : admmOptEta m L * L / (1 + admmOptEta m L * L) = admmOptRho m L := by
      dsimp [admmOptEta, admmOptRho]; rw [hsqrt_mul]
      change (1 / (b * a) * L) / (1 + 1 / (b * a) * L) = b / (b + a)
      rw [hb_sq.symm]; field_simp [ha.ne', hb.ne', hab_sum]; ring
    rw [h1, h2, max_self]
  exact ⟨max_le hleft_le hright_le, hrho_bound, hopt_eq⟩

/-- Analytical ADMM convergence rate upper bound of Deng and Yin (`yinub`, `main.tex` line 559):
`√((η^2 * L * m + 1) / (η^2 * L * m + 2 * η * m + 1))`. -/
def dengYinBound (η m L : ℝ) : ℝ :=
  Real.sqrt ((η ^ 2 * L * m + 1) / (η ^ 2 * L * m + 2 * η * m + 1))

/-- At `η = admmOptEta m L`, the Deng–Yin bound evaluates to `√(admmOptRho m L)`. -/
theorem dengYinBound_admmOptEta_eq {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    dengYinBound (admmOptEta m L) m L = Real.sqrt (admmOptRho m L) := by
  obtain ⟨hsqrt_mul, ha_sq, hb_sq⟩ := sqrt_mul_eq_and_sq hm hL
  set a : ℝ := Real.sqrt m; set b : ℝ := Real.sqrt L
  have ha : 0 < a := Real.sqrt_pos.mpr hm; have hb : 0 < b := Real.sqrt_pos.mpr hL
  have hab_sum : b + a ≠ 0 := (add_pos hb ha).ne'
  dsimp [dengYinBound, admmOptEta, admmOptRho]; rw [hsqrt_mul]
  change Real.sqrt (((1 / (b * a)) ^ 2 * L * m + 1) /
    ((1 / (b * a)) ^ 2 * L * m + 2 * (1 / (b * a)) * m + 1)) = Real.sqrt (b / (b + a))
  congr 1; rw [ha_sq.symm, hb_sq.symm]; field_simp [ha.ne', hb.ne', hab_sum]; ring

/-- Strict improvement of the optimal SDP rate over the Deng–Yin analytical bound
(`fig7_admm_plot`): for `0 < m < L`, `admmOptRho m L < dengYinBound (admmOptEta m L) m L`. -/
theorem admmOptRho_lt_dengYinBound {m L : ℝ} (hm : 0 < m) (hmL : m < L) :
    admmOptRho m L < dengYinBound (admmOptEta m L) m L := by
  have hL : 0 < L := hm.trans hmL
  rw [dengYinBound_admmOptEta_eq hm hL]
  have hrho_pos : 0 < admmOptRho m L := by rw [admmOptRho]; positivity
  have hrho_lt_one : admmOptRho m L < 1 := by
    rw [admmOptRho, div_lt_one (add_pos (Real.sqrt_pos.mpr hL) (Real.sqrt_pos.mpr hm))]
    linarith [Real.sqrt_pos.mpr hm]
  calc admmOptRho m L = Real.sqrt (admmOptRho m L ^ 2) := (Real.sqrt_sq hrho_pos.le).symm
    _ < Real.sqrt (admmOptRho m L) := Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)

end QuadraticLowerBoundAndDengYin

end Papers.arxiv_2205_14264
