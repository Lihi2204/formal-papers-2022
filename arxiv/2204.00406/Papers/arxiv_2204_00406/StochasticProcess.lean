module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Milzarek, Fabian Schaipp, Michael
   Ulbrich, "A Semismooth Newton Stochastic Proximal Point Algorithm with Variance Reduction",
   arXiv:2204.00406, https://arxiv.org/abs/2204.00406, DOI: https://doi.org/10.1137/22m1488181.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2204_00406.AuxiliaryVariance
public import Papers.arxiv_2204_00406.Defs
public import Papers.arxiv_2204_00406.NaturalResidualAndConjugate
public import Papers.arxiv_2204_00406.SubproblemInexactness
public import Papers.arxiv_2204_00406.SubproblemObjective

import TauCeti.Analysis.Convex.Strong

/-!
# Section 5 Constants, Stochastic SNSPP Process, and Second-Moment Trajectory Bounds

Formalizes the Section 5 Lipschitz/metric constants (`eqn:definition_of_constants`,
`spp_article.tex:539-546`), the filtered stochastic trajectory `SNSPPProcess` (`alg:snspp`,
`spp_article.tex:325-352`), the deterministic proximal reference update `detProxUpdate`
(`eq:b-barx`, `spp_article.tex:1030`), and automatic `MemLp 2` and objective integrability
bounds along `SNSPP` trajectories under deterministic or relative subproblem tolerances.

## Main declarations

* `Papers.arxiv_2204_00406.fFullLip`, `Papers.arxiv_2204_00406.sampledLip`,
  `Papers.arxiv_2204_00406.fFullLip_le_lBar`, `Papers.arxiv_2204_00406.sampledLip_le_lBar`,
  `Papers.arxiv_2204_00406.hasLipschitzGrad_fFull_fFullLip`,
  `Papers.arxiv_2204_00406.hasLipschitzGrad_sampledF_sampledLip`,
  `Papers.arxiv_2204_00406.norm_sampledM_le_mBar`, `Papers.arxiv_2204_00406.norm_fullM_le_mBar`
* `Papers.arxiv_2204_00406.SNSPPProcess`,
  `Papers.arxiv_2204_00406.SNSPPProcess.xTilde_meas`,
  `Papers.arxiv_2204_00406.SNSPPProcess.phi_xInner_ne_top`,
  `Papers.arxiv_2204_00406.SNSPPProcess.phi_xTilde_ne_top`,
  `Papers.arxiv_2204_00406.SNSPPProcess.psiObjReal_xTilde_optionII_le`
* `Papers.arxiv_2204_00406.exactSNSPPUpdate`, `Papers.arxiv_2204_00406.detProxUpdate`,
  `Papers.arxiv_2204_00406.detProxUpdate_eq_proximalMap`,
  `Papers.arxiv_2204_00406.continuous_detProxUpdate`,
  `Papers.arxiv_2204_00406.SNSPPProcess.memLp_of_tol_memLp`,
  `Papers.arxiv_2204_00406.SNSPPProcess.memLp_of_detTol`,
  `Papers.arxiv_2204_00406.SNSPPProcess.memLp_of_relTol`

## Source correspondence

Read against `spp_article.tex` (`arXiv:2204.00406`v1):

*  (lines 539--546): `fFullLip`, `fFullLip_le_lBar`,
  `hasLipschitzGrad_fFull_fFullLip`, `norm_sampledM_le_mBar`, `norm_fullM_le_mBar`,
  `sampledLip`, `sampledLip_le_lBar`, `hasLipschitzGrad_sampledF_sampledLip`.
*  (lines 325--352): `SNSPPProcess`, `SNSPPProcess.xTilde_meas`,
  `SNSPPProcess.phi_xInner_ne_top`, `SNSPPProcess.phi_xTilde_ne_top`,
  `SNSPPProcess.psiObjReal_xTilde_optionII_le` (cf. line 1521).
*  (line 1030): `detProxUpdate`, `detProxUpdate_eq_proximalMap`,
  `continuous_detProxUpdate`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace Gradient

namespace Papers.arxiv_2204_00406

/-! ### Section 5 Lipschitz and Metric Constants (`eqn:definition_of_constants`) -/

/-- Average component Lipschitz constant `(1 / N) ∑_i L_i ‖A_i‖^2` for `∇ f`
(`eqn:definition_of_constants`, `spp_article.tex:543`). -/
def fFullLip {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2

/-- Unfolded definition of `fFullLip`. -/
theorem fFullLip_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) :
    fFullLip P MA = (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 := by rfl

@[simp, grind =]
theorem fFullLip_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) :
    fFullLip P MA = (N : ℝ)⁻¹ * ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 := by rfl

/-- Nonnegativity of `fFullLip P MA`. -/
theorem fFullLip_nonneg {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) :
    0 ≤ fFullLip P MA :=
  (hasLipschitzGrad_fFull MA).1.nonneg

/-- Bound `fFullLip P MA ≤ lBar P MA` (`eqn:definition_of_constants`, `spp_article.tex:543`). -/
theorem fFullLip_le_lBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) :
    fFullLip P MA ≤ lBar P MA := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr P.N_pos
  have hsum : ∑ i : Fin N, (MA.L i : ℝ) * ‖P.A i‖ ^ 2 ≤ ∑ _i : Fin N, lBar P MA :=
    Finset.sum_le_sum fun i _ ↦ mul_norm_A_sq_le_lBar MA i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc fFullLip P MA
      ≤ (N : ℝ)⁻¹ * ((N : ℝ) * lBar P MA) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
    _ = lBar P MA := by field_simp [hN.ne']

/-- `fFull P` has `fFullLip P MA`-Lipschitz gradient `gradFFull P`
(`eqn:definition_of_constants`, `spp_article.tex:543`). -/
theorem hasLipschitzGrad_fFull_fFullLip {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) :
    TauCeti.HasLipschitzGrad (fFullLip P MA) (fFull P) (gradFFull P) :=
  (hasLipschitzGrad_fFull MA).1

/-- Operator norm bound `‖M_S‖ ≤ mBar P MA` (`eqn:definition_of_constants`,
`spp_article.tex:545`). -/
theorem norm_sampledM_le_mBar {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N) :
    ‖sampledM P MA.gamma κ‖ ≤ mBar P MA :=
  (sampledM_posSemidef_and_norm_le MA hb κ).2.1

/-- Operator norm bound `‖M_N‖ ≤ mBar P MA` (`eqn:definition_of_constants`,
`spp_article.tex:545`). -/
theorem norm_fullM_le_mBar {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) :
    ‖fullM P MA.gamma‖ ≤ mBar P MA :=
  (fullM_posSemidef_and_norm_le MA).2.1

/-- Mini-batch Lipschitz constant `(1 / b) ∑_{j=1}^b L_{κ(j)} ‖A_{κ(j)}‖^2` for `∇ f_S`
(`eqn:definition_of_constants`, `spp_article.tex:540, 544`). -/
def sampledLip {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (κ : Fin b → Fin N) : ℝ :=
  (b : ℝ)⁻¹ * ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2

/-- Unfolded definition of `sampledLip`. -/
theorem sampledLip_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (κ : Fin b → Fin N) :
    sampledLip P MA κ = (b : ℝ)⁻¹ * ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 := by rfl

@[simp, grind =]
theorem sampledLip_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (κ : Fin b → Fin N) :
    sampledLip P MA κ = (b : ℝ)⁻¹ * ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 := by rfl

/-- Nonnegativity of `sampledLip P MA κ`. -/
theorem sampledLip_nonneg {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (κ : Fin b → Fin N) :
    0 ≤ sampledLip P MA κ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (MA.L (κ j)).coe_nonneg (sq_nonneg _))

/-- Uniform upper bound `sampledLip P MA κ ≤ lBar P MA` for `0 < b`
(`eqn:definition_of_constants`, `spp_article.tex:544`). -/
theorem sampledLip_le_lBar {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N) :
    sampledLip P MA κ ≤ lBar P MA := by
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hsum : ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 ≤ ∑ _j : Fin b, lBar P MA :=
    Finset.sum_le_sum fun j _ ↦ mul_norm_A_sq_le_lBar MA (κ j)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  calc sampledLip P MA κ
      ≤ (b : ℝ)⁻¹ * ((b : ℝ) * lBar P MA) := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hb'.le)
    _ = lBar P MA := by field_simp [hb'.ne']

/-- `sampledF P κ` has `sampledLip P MA κ`-Lipschitz gradient `sampledGradF P κ`
(`eqn:definition_of_constants`, `spp_article.tex:540`). -/
theorem hasLipschitzGrad_sampledF_sampledLip {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (MA : MainAssumptions P) (κ : Fin b → Fin N) :
    TauCeti.HasLipschitzGrad (sampledLip P MA κ) (sampledF P κ) (sampledGradF P κ) := by
  refine ⟨sampledLip_nonneg P MA κ, hasFDerivAt_sampledF P κ, fun x y ↦ ?_⟩
  have hdiff : sampledGradF P κ x - sampledGradF P κ y =
      ((b : ℝ)⁻¹ : ℝ) • ∑ j : Fin b,
        ((P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) -
         (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin y))) := by
    simp only [sampledGradF_apply, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg b))]
  calc (b : ℝ)⁻¹ * ‖∑ j : Fin b,
          ((P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) -
           (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin y)))‖
      ≤ (b : ℝ)⁻¹ * ∑ j : Fin b,
          ‖(P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin x)) -
           (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin y))‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ (b : ℝ)⁻¹ * ∑ j : Fin b, (MA.L (κ j) : ℝ) * ‖P.A (κ j)‖ ^ 2 * ‖x - y‖ := by
        gcongr with j; exact norm_comp_grad_sub_le MA (κ j) x y
    _ = sampledLip P MA κ * ‖x - y‖ := by
        rw [sampledLip_apply, ← Finset.sum_mul, mul_assoc]

/-! ### Stochastic SNSPP Trajectory Structure (`alg:snspp`) -/

/-- A filtered stochastic trajectory generated by `SNSPP` (`alg:snspp`, `spp_article.tex:325-352`)
with inner loop length `innerLen > 0`, step sizes `α s k > 0`, constant batch size `b`
(`0 < b ≤ N`), and outer reference rule `option`. -/
structure SNSPPProcess {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (innerLen : ℕ) (innerLen_pos : 0 < innerLen)
    (α : ℕ → ℕ → ℝ≥0) (α_pos : ∀ s k, 0 < α s k) (b : ℕ) (hb_pos : 0 < b)
    (hb_le : b ≤ N) (option : SNSPPOption) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) where
  /-- Deterministic initial iterate `x̃^0 ∈ dom(φ)`. -/
  x0 : EuclideanSpace ℝ (Fin n)
  /-- Domain feasibility of `x̃^0`. -/
  x0_dom : P.phi x0 ≠ ⊤
  /-- Mini-batch indices `S_k^s` drawn at outer iteration `s`, inner iteration `k`. -/
  S : ℕ → ℕ → Ω → (Fin b → Fin N)
  /-- Adaptivity of `S_k^s` to `ℱ_{s m + k + 1}`. -/
  S_meas : ∀ s k, Measurable[ℱ (s * innerLen + k + 1)] (S s k)
  /-- Independence of `S_k^s` from the history `ℱ_{s m + k}`. -/
  S_indep : ∀ s k, Indep
    ((inferInstance : MeasurableSpace (Fin b → Fin N)).comap (S s k))
    (ℱ (s * innerLen + k)) μ
  /-- Uniform with-replacement sampling law on `[N]^b`. -/
  S_law : ∀ s k, μ.map (S s k) = uniformWithReplacementSampling b N
  /-- Subproblem stopping tolerances `ε_k^s ≥ 0` (possibly `ℱ_{s m + k}`-measurable). -/
  tol : ℕ → ℕ → Ω → ℝ
  /-- Nonnegativity of `tol s k`. -/
  tol_nonneg : ∀ s k ω, 0 ≤ tol s k ω
  /-- Measurability of `tol s k` with respect to `ℱ_{s m + k}`. -/
  tol_meas : ∀ s k, Measurable[ℱ (s * innerLen + k)] (tol s k)
  /-- Inner-loop primal iterates `x^{s, k}`. -/
  xInner : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- Outer-loop reference iterates `x̃^s`. -/
  xTilde : ℕ → Ω → EuclideanSpace ℝ (Fin n)
  /-- Dual subproblem iterates `ξ^{s, k+1}`. -/
  xi : ∀ (s k : ℕ) (ω : Ω), PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (S s k ω j))))
  /-- Inner initialization `x^{s, 0} = x̃^s`. -/
  xInner_zero : ∀ s ω, xInner s 0 ω = xTilde s ω
  /-- Initial outer iterate `x̃^0 = x_0`. -/
  xTilde_zero : ∀ ω, xTilde 0 ω = x0
  /-- Outer reference update rule (Option I vs Option II). -/
  xTilde_succ : ∀ s ω, xTilde (s + 1) ω =
    match option with
    | .optionI => snsppOuterOptionI innerLen (fun k ↦ xInner s k ω)
    | .optionII => snsppOuterOptionII innerLen (fun k ↦ xInner s k ω)
  /-- Inexact proximal-point step condition for every `0 ≤ k < innerLen`. -/
  step_spec : ∀ s k ω, k < innerLen →
    IsInexactSNSSPStep P MA.gamma (α s k) (tol s k ω) (muStar MA) (S s k ω)
      (xInner s k ω) (xTilde s ω) (xInner s (k + 1) ω) (xi s k ω)
  /-- Adaptivity of inner iterates `x^{s, k}` to `ℱ_{s m + k}` for `k ≤ innerLen`. -/
  xInner_meas : ∀ s k, k ≤ innerLen → Measurable[ℱ (s * innerLen + k)] (xInner s k)

namespace SNSPPProcess

private lemma avg_range_mem_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) (x : ℕ → E) {m : ℕ} (hm : 0 < m)
    (hx : ∀ k < m, x (k + 1) ∈ C) :
    ((m : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range m, x (k + 1) ∈ C := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Finset.smul_sum]
  exact hC.sum_mem (fun _ _ ↦ inv_nonneg.mpr hm'.le)
    (by simp [Finset.card_range, mul_inv_cancel₀ hm'.ne'])
    (fun k hk ↦ hx k (Finset.mem_range.mp hk))

private lemma convexOn_avg_range_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f) (x : ℕ → E) {m : ℕ} (hm : 0 < m)
    (hx : ∀ k < m, x (k + 1) ∈ C) :
    f (((m : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range m, x (k + 1)) ≤
      (m : ℝ)⁻¹ * ∑ k ∈ Finset.range m, f (x (k + 1)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [Finset.smul_sum, Finset.mul_sum]
  simpa only [smul_eq_mul] using hf.map_sum_le (t := Finset.range m) (w := fun _ ↦ (m : ℝ)⁻¹)
    (p := fun k ↦ x (k + 1)) (fun _ _ ↦ inv_nonneg.mpr hm'.le)
    (by simp [Finset.card_range, mul_inv_cancel₀ hm'.ne'])
    (fun k hk ↦ hx k (Finset.mem_range.mp hk))

/-- Adaptivity of outer iterates `x̃^s` to `ℱ_{s m}`. -/
theorem xTilde_meas {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ) :
    ∀ s, Measurable[ℱ (s * innerLen)] (run.xTilde s)
  | 0 => by
    have heq : run.xTilde 0 = fun _ ↦ run.x0 := funext run.xTilde_zero
    rw [heq]; exact measurable_const
  | s + 1 => by
    cases option with
    | optionI =>
      have heq : run.xTilde (s + 1) = run.xInner s innerLen :=
        funext fun ω ↦ (run.xTilde_succ s ω).trans (snsppOuterOptionI_apply innerLen _)
      rw [heq, Nat.succ_mul]
      exact run.xInner_meas s innerLen le_rfl
    | optionII =>
      have heq : run.xTilde (s + 1) = fun ω ↦
          ((innerLen : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range innerLen, run.xInner s (k + 1) ω :=
        funext fun ω ↦ (run.xTilde_succ s ω).trans (snsppOuterOptionII_apply innerLen _)
      rw [heq]
      refine Measurable.const_smul ?_ ((innerLen : ℝ)⁻¹)
      refine Finset.measurable_fun_sum (Finset.range innerLen) fun k hk ↦ ?_
      have hk_le : k + 1 ≤ innerLen := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hidx : s * innerLen + (k + 1) ≤ (s + 1) * innerLen := by
        rw [Nat.succ_mul]; exact Nat.add_le_add_left hk_le _
      exact (run.xInner_meas s (k + 1) hk_le).mono (ℱ.mono hidx) le_rfl

private theorem phi_dom_both {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ) (ω : Ω) :
    ∀ s, P.phi (run.xTilde s ω) ≠ ⊤ ∧ ∀ k ≤ innerLen, P.phi (run.xInner s k ω) ≠ ⊤
  | 0 => by
    have h0 : P.phi (run.xTilde 0 ω) ≠ ⊤ := by rw [run.xTilde_zero]; exact run.x0_dom
    refine ⟨h0, fun k hk ↦ ?_⟩
    cases k with
    | zero => rw [run.xInner_zero]; exact h0
    | succ k =>
      have hstep :=
        ((isInexactSNSSPStep_iff ..).mp (run.step_spec 0 k ω (Nat.lt_of_succ_le hk))).1
      rw [hstep, snsppUpdate_apply]
      exact TauCeti.apply_proximalMap_ne_top P.phi_proper P.phi_convex P.phi_lsc (α_pos 0 k) _
  | s + 1 => by
    have ih := phi_dom_both run ω s
    have hs1 : P.phi (run.xTilde (s + 1) ω) ≠ ⊤ := by
      have hsucc := run.xTilde_succ s ω
      cases option with
      | optionI =>
        rw [hsucc, snsppOuterOptionI_apply]; exact ih.2 innerLen le_rfl
      | optionII =>
        rw [hsucc, snsppOuterOptionII_apply]
        exact avg_range_mem_convex (TauCeti.convex_setOf_ne_top P.phi_convex)
          (fun k ↦ run.xInner s k ω) innerLen_pos
          fun k hk ↦ ih.2 (k + 1) (Nat.succ_le_of_lt hk)
    refine ⟨hs1, fun k hk ↦ ?_⟩
    cases k with
    | zero => rw [run.xInner_zero]; exact hs1
    | succ k =>
      have hstep :=
        ((isInexactSNSSPStep_iff ..).mp (run.step_spec (s + 1) k ω (Nat.lt_of_succ_le hk))).1
      rw [hstep, snsppUpdate_apply]
      exact TauCeti.apply_proximalMap_ne_top P.phi_proper P.phi_convex P.phi_lsc
        (α_pos (s + 1) k) _

/-- Every inner iterate `x^{s, k}` (`k ≤ innerLen`) remains in `dom(φ)`. -/
theorem phi_xInner_ne_top {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (s k : ℕ) (ω : Ω) (hk : k ≤ innerLen) :
    P.phi (run.xInner s k ω) ≠ ⊤ :=
  (phi_dom_both run ω s).2 k hk

/-- Every outer reference iterate `x̃^s` remains in `dom(φ)`. -/
theorem phi_xTilde_ne_top {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (s : ℕ) (ω : Ω) :
    P.phi (run.xTilde s ω) ≠ ⊤ :=
  (phi_dom_both run ω s).1

/-- Option II Jensen inequality (`spp_article.tex:1521`): when `option = .optionII` and `fFull P`
is convex, `ψ(x̃^{s+1}) ≤ (1 / m) ∑_{k=1}^m ψ(x^{s, k})`. -/
theorem psiObjReal_xTilde_optionII_le {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (hopt : option = .optionII) (hf_conv : ConvexOn ℝ Set.univ (fFull P))
    (s : ℕ) (ω : Ω) :
    psiObjReal P (run.xTilde (s + 1) ω) ≤
      (innerLen : ℝ)⁻¹ * ∑ k ∈ Finset.range innerLen, psiObjReal P (run.xInner s (k + 1) ω) := by
  set domφ := {z : EuclideanSpace ℝ (Fin n) | P.phi z ≠ ⊤}
  have hdom_conv : Convex ℝ domφ := TauCeti.convex_setOf_ne_top P.phi_convex
  have hpsi_conv : ConvexOn ℝ domφ (psiObjReal P) := by
    have heq : psiObjReal P = fun z ↦ fFull P z + (P.phi z).toReal :=
      funext (psiObjReal_apply P)
    rw [heq]
    exact (hf_conv.subset (subset_univ _) hdom_conv).add
      (TauCeti.convexOn_toReal P.phi_convex P.phi_proper.ne_bot)
  have hsucc := run.xTilde_succ s ω
  simp only [hopt, snsppOuterOptionII_apply] at hsucc
  rw [hsucc]
  exact convexOn_avg_range_le hpsi_conv (fun k ↦ run.xInner s k ω) innerLen_pos
    fun k hk ↦ run.phi_xInner_ne_top s (k + 1) ω (Nat.succ_le_of_lt hk)

end SNSPPProcess

/-! ### Deterministic Reference Updates and Automatic `MemLp 2` / `Integrable` Bounds -/

/-- Unique dual subproblem minimizer `ξ̂ ∈ 𝒟` for `(x, x̃, κ, α)` under `(A1)` and `(A4)`
(`thm:ssn_convergence`, `spp_article.tex:482-483`). -/
def exactSNSPPDual {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j)))) :=
  (existsUnique_minimizer_subprobUEreal MA CA hα hb κ x (-hatVShift P MA.gamma α κ x xTilde)).choose

/-- Unfolded definition of `exactSNSPPDual`. -/
theorem exactSNSPPDual_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    exactSNSPPDual P MA CA hα (hb := hb) κ x xTilde =
      (existsUnique_minimizer_subprobUEreal MA CA hα hb κ x
        (-hatVShift P MA.gamma α κ x xTilde)).choose := by rfl

/-- Exact stochastic proximal-point update `x̂⁺ = snsppUpdate ... ξ̂`
(`eq:xhat-def`, `spp_article.tex:1025`). -/
def exactSNSPPUpdate {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  snsppUpdate P MA.gamma α κ x xTilde (exactSNSPPDual P MA CA hα (hb := hb) κ x xTilde)

/-- Unfolded definition of `exactSNSPPUpdate`. -/
theorem exactSNSPPUpdate_def {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde =
      snsppUpdate P MA.gamma α κ x xTilde
        (exactSNSPPDual P MA CA hα (hb := hb) κ x xTilde) := by rfl

@[simp, grind =]
theorem exactSNSPPUpdate_apply {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde =
      snsppUpdate P MA.gamma α κ x xTilde
        (exactSNSPPDual P MA CA hα (hb := hb) κ x xTilde) := by rfl

/-- Uniform component gradient norm bound `max_{i} ‖A_i^⊤ ∇ f_i(A_i z)‖` at `z`. -/
def maxCompGradAt {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
    ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin z))‖

/-- Unfolded definition of `maxCompGradAt`. -/
theorem maxCompGradAt_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (z : EuclideanSpace ℝ (Fin n)) :
    maxCompGradAt P z = Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩ fun i : Fin N ↦
      ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin z))‖ := by rfl

private lemma grad_add_weightedNorm_mono {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {M : Matrix (Fin n) (Fin n) ℝ} (hf : ∀ z, HasFDerivAt f (innerSL ℝ (gradF z)) z)
    (hM : M.PosSemidef)
    (hconv : ConvexOn ℝ Set.univ (fun z ↦ f z + (1 / 2 : ℝ) * Matrix.weightedNorm M z ^ 2))
    (u w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪(gradF u + M.toEuclideanLin u) - (gradF w + M.toEuclideanLin w), u - w⟫_ℝ := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hquad (z : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2 : ℝ) * Matrix.weightedNorm M y ^ 2)
        (innerSL ℝ (M.toEuclideanLin z)) z := by
    let L := M.toEuclideanLin.toContinuousLinearMap
    have h1 : HasFDerivAt (fun y ↦ ⟪y, L y⟫_ℝ)
        ((innerSL ℝ (L z)) + ((innerSL ℝ z).comp L)) z := by
      refine ((hasFDerivAt_id z).inner (𝕜 := ℝ) L.hasFDerivAt).congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, add_apply, innerSL_apply_apply]
      rw [real_inner_comm (L z) v, add_comm]
    have hfun : (fun y ↦ (1 / 2 : ℝ) * Matrix.weightedNorm M y ^ 2) =
        fun y ↦ (1 / 2 : ℝ) * ⟪y, L y⟫_ℝ := by
      ext y; simp [L, Matrix.weightedNorm_sq_of_posSemidef hM]
    rw [hfun]
    refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap']
    have hsymv : ⟪z, M.toEuclideanLin v⟫_ℝ = ⟪M.toEuclideanLin z, v⟫_ℝ := by
      rw [Matrix.inner_toEuclideanLin_eq_inner_transpose M z v, hsymm.eq,
        real_inner_comm v (M.toEuclideanLin z)]
    rw [hsymv]; ring
  have hderiv (z : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt (fun y ↦ f y + (1 / 2 : ℝ) * Matrix.weightedNorm M y ^ 2)
        (innerSL ℝ (gradF z + M.toEuclideanLin z)) z :=
    ((hf z).add (hquad z)).congr_fderiv (by rw [map_add (innerSL ℝ)])
  have h1 := ConvexOn.add_inner_le_of_hasFDerivAt (g := fun z ↦ gradF z + M.toEuclideanLin z)
    hconv (hderiv u) w
  have h2 := ConvexOn.add_inner_le_of_hasFDerivAt (g := fun z ↦ gradF z + M.toEuclideanLin z)
    hconv (hderiv w) u
  rw [show w - u = -(u - w) by abel, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

private lemma maxCompGradAt_nonneg {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (z : EuclideanSpace ℝ (Fin n)) :
    0 ≤ maxCompGradAt P z :=
  (norm_nonneg _).trans
    (Finset.le_sup' (f := fun i : Fin N ↦
      ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin z))‖)
      (Finset.mem_univ ⟨0, P.N_pos⟩))

private lemma norm_sampledGradF_le_maxCompGradAt {N n b : ℕ} {m : Fin N → ℕ}
    (P : CompositeProblem N n m) (κ : Fin b → Fin N) (z : EuclideanSpace ℝ (Fin n)) :
    ‖sampledGradF P κ z‖ ≤ maxCompGradAt P z := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [sampledGradF_apply, CharP.cast_eq_zero, inv_zero, Finset.univ_eq_empty,
      Finset.sum_empty, smul_zero, norm_zero]
    exact (norm_nonneg _).trans
      (Finset.le_sup' (f := fun i : Fin N ↦
        ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin z))‖)
        (Finset.mem_univ ⟨0, P.N_pos⟩))
  · have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    rw [sampledGradF_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb'.le)]
    have hsum : ‖∑ j : Fin b,
        (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin z))‖ ≤
        (b : ℝ) * maxCompGradAt P z := by
      calc ‖∑ j : Fin b,
              (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin z))‖
          ≤ ∑ j : Fin b,
              ‖(P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin z))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin b, maxCompGradAt P z :=
            Finset.sum_le_sum fun j _ ↦
              Finset.le_sup' (f := fun i : Fin N ↦
                ‖(P.A i)ᵀ.toEuclideanLin (P.gradF i ((P.A i).toEuclideanLin z))‖)
                (Finset.mem_univ (κ j))
        _ = (b : ℝ) * maxCompGradAt P z := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (b : ℝ)⁻¹ * ‖∑ j : Fin b,
            (P.A (κ j))ᵀ.toEuclideanLin (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin z))‖
        ≤ (b : ℝ)⁻¹ * ((b : ℝ) * maxCompGradAt P z) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hb'.le)
      _ = maxCompGradAt P z := by field_simp [hb'.ne']

private lemma norm_vrShift_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) (hb : 0 < b) (κ : Fin b → Fin N)
    (xTilde : EuclideanSpace ℝ (Fin n)) :
    ‖vrShift P κ xTilde‖ ≤
      ‖gradFFull P 0‖ + maxCompGradAt P 0 + 2 * lBar P MA * ‖xTilde‖ := by
  have hfull := (hasLipschitzGrad_fFull MA).2.lipschitz xTilde 0
  have hsamp := (hasLipschitzGrad_sampledF MA hb κ).lipschitz xTilde 0
  rw [sub_zero] at hfull hsamp
  have h0 := norm_sampledGradF_le_maxCompGradAt P κ 0
  have h1 : ‖gradFFull P xTilde‖ ≤ ‖gradFFull P 0‖ + lBar P MA * ‖xTilde‖ := by
    linarith [norm_sub_norm_le (gradFFull P xTilde) (gradFFull P 0)]
  have h2 : ‖sampledGradF P κ xTilde‖ ≤ maxCompGradAt P 0 + lBar P MA * ‖xTilde‖ := by
    linarith [norm_sub_norm_le (sampledGradF P κ xTilde) (sampledGradF P κ 0)]
  rw [vrShift_apply]
  linarith [norm_sub_le (gradFFull P xTilde) (sampledGradF P κ xTilde)]

private lemma norm_exact_fixedPoint_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) (hb : 0 < b) (κ : Fin b → Fin N)
    (x xTilde xHat : EuclideanSpace ℝ (Fin n))
    (hxHat : xHat = TauCeti.proximalMap P.phi α
      (x - (α : ℝ) • (sampledGradF P κ xHat + vrShift P κ xTilde) -
        (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (xHat - x))) :
    let p₀ := TauCeti.proximalMap P.phi α 0
    ‖xHat‖ ≤ ‖p₀‖ + (α : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖ +
        ‖gradFFull P 0‖ + maxCompGradAt P 0) +
      (1 + (α : ℝ) * mBar P MA) * ‖x‖ +
      (2 * (α : ℝ) * lBar P MA) * ‖xTilde‖ := by
  intro p₀
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hM := sampledM_posSemidef_and_norm_le MA hb κ
  set M_S := sampledM P MA.gamma κ
  set gS : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ sampledGradF P κ z + M_S.toEuclideanLin z
  have hgS_mono : 0 ≤ ⟪gS xHat - gS p₀, xHat - p₀⟫_ℝ :=
    grad_add_weightedNorm_mono (hasFDerivAt_sampledF P κ) hM.1 hM.2.2.2 xHat p₀
  set rhs0 := x + (α : ℝ) • M_S.toEuclideanLin x - (α : ℝ) • vrShift P κ xTilde - (α : ℝ) • gS p₀
  have hu_eq : x - (α : ℝ) • (sampledGradF P κ xHat + vrShift P κ xTilde) -
      (α : ℝ) • M_S.toEuclideanLin (xHat - x) =
      rhs0 - (α : ℝ) • (gS xHat - gS p₀) := by
    simp only [rhs0, gS, map_sub, smul_add, smul_sub]; abel
  have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner P.phi_proper P.phi_convex P.phi_lsc hα
    (x - (α : ℝ) • (sampledGradF P κ xHat + vrShift P κ xTilde) -
      (α : ℝ) • M_S.toEuclideanLin (xHat - x)) 0
  rw [← hxHat, sub_zero, hu_eq, inner_sub_right, real_inner_smul_right,
    real_inner_comm (gS xHat - gS p₀) (xHat - p₀)] at hfirm
  have hinner_le : ⟪xHat - p₀, rhs0⟫_ℝ ≤ ‖xHat - p₀‖ * ‖rhs0‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hdiff_le : ‖xHat - p₀‖ ≤ ‖rhs0‖ := by
    rcases eq_or_ne xHat p₀ with rfl | hne
    · simp
    · have hnpos : 0 < ‖xHat - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      nlinarith [mul_nonneg hα'.le hgS_mono]
  have hrhs0_le : ‖rhs0‖ ≤ (α : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖ +
      ‖gradFFull P 0‖ + maxCompGradAt P 0) +
      (1 + (α : ℝ) * mBar P MA) * ‖x‖ +
      (2 * (α : ℝ) * lBar P MA) * ‖xTilde‖ := by
    have hMx : ‖(α : ℝ) • M_S.toEuclideanLin x‖ ≤ (α : ℝ) * mBar P MA * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
      exact (mul_le_mul_of_nonneg_left (hM.2.2.1 x) α.coe_nonneg).trans_eq (by ring)
    have hvr : ‖(α : ℝ) • vrShift P κ xTilde‖ ≤
        (α : ℝ) * (‖gradFFull P 0‖ + maxCompGradAt P 0 + 2 * lBar P MA * ‖xTilde‖) := by
      rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
      exact mul_le_mul_of_nonneg_left (norm_vrShift_le MA hb κ xTilde) α.coe_nonneg
    have hg0 : ‖(α : ℝ) • gS p₀‖ ≤ (α : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖) := by
      rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ α.coe_nonneg
      exact (norm_add_le _ _).trans
        (add_le_add (norm_sampledGradF_le_maxCompGradAt P κ p₀) (hM.2.2.1 p₀))
    linarith [norm_sub_le (x + (α : ℝ) • M_S.toEuclideanLin x - (α : ℝ) • vrShift P κ xTilde)
        ((α : ℝ) • gS p₀),
      norm_sub_le (x + (α : ℝ) • M_S.toEuclideanLin x) ((α : ℝ) • vrShift P κ xTilde),
      norm_add_le x ((α : ℝ) • M_S.toEuclideanLin x)]
  have hnorm_tri : ‖xHat‖ ≤ ‖p₀‖ + ‖xHat - p₀‖ := by
    have h := norm_add_le (xHat - p₀) p₀
    rw [sub_add_cancel] at h
    linarith
  linarith

/-- Linear growth bound on `exactSNSPPUpdate` in `(‖x‖, ‖xTilde‖)` with constants independent of
the mini-batch `κ`. -/
theorem norm_exactSNSPPUpdate_le {N n b : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (CA : ConjugateAssumptions P MA) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (κ : Fin b → Fin N) (x xTilde : EuclideanSpace ℝ (Fin n)) :
    let p₀ := TauCeti.proximalMap P.phi α 0
    ‖exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde‖ ≤
      ‖p₀‖ + (α : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖ +
          ‖gradFFull P 0‖ + maxCompGradAt P 0) +
        (1 + (α : ℝ) * mBar P MA) * ‖x‖ +
        (2 * (α : ℝ) * lBar P MA) * ‖xTilde‖ := by
  have hstep := isInexactSNSSPStep_of_norm_subprobV_le MA CA hα hb κ x xTilde (εSub := 0)
    (existsUnique_minimizer_subprobUEreal MA CA hα hb κ x
      (-hatVShift P MA.gamma α κ x xTilde)).choose_spec.1.1
    (by rw [(existsUnique_minimizer_subprobUEreal MA CA hα hb κ x
      (-hatVShift P MA.gamma α κ x xTilde)).choose_spec.1.2.2.1, norm_zero])
  rw [isInexactSNSSPStep_iff] at hstep
  obtain ⟨-, xiExact, hxiExact, hnorm⟩ := hstep
  rw [zero_div, norm_le_zero_iff, sub_eq_zero] at hnorm
  have hfp : exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde =
      TauCeti.proximalMap P.phi α
        (x - (α : ℝ) • (sampledGradF P κ (exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde) +
            vrShift P κ xTilde) -
          (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin
            (exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde - x)) := by
    refine ((snsppUpdate_subdifferential_exact_iff MA α κ x xTilde
      (exactSNSPPUpdate P MA CA hα (hb := hb) κ x xTilde) xiExact).mp ⟨?_, fun j ↦ ?_⟩).1
    · rw [exactSNSPPUpdate_apply, exactSNSPPDual_def, hnorm]
    · rw [exactSNSPPUpdate_apply, exactSNSPPDual_def, hnorm]
      exact (mem_subdifferential_fenchelConjugate_hatFI_iff MA (κ j) _ _).mpr (hxiExact j)
  exact norm_exact_fixedPoint_le MA hα hb κ x xTilde _ hfp

/-- Linear growth bound on an inexact `SNSPP` step `xNext` in `(‖x‖, ‖xTilde‖, ε)`. -/
theorem norm_inexactSNSSPStep_le {N n b : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) {ε : ℝ} {hb : 0 < b}
    {κ : Fin b → Fin N} {x xTilde xNext : EuclideanSpace ℝ (Fin n)}
    {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))}
    (hstep : IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xNext ξ) :
    let p₀ := TauCeti.proximalMap P.phi α 0
    ‖xNext‖ ≤
      ‖p₀‖ + (α : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖ +
          ‖gradFFull P 0‖ + maxCompGradAt P 0) +
        (1 + (α : ℝ) * mBar P MA) * ‖x‖ +
        (2 * (α : ℝ) * lBar P MA) * ‖xTilde‖ +
        ((α : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))) * ε := by
  intro p₀
  rw [isInexactSNSSPStep_iff] at hstep
  obtain ⟨hxNext, xiExact, hxiExact, hnorm⟩ := hstep
  set xHat := snsppUpdate P MA.gamma α κ x xTilde xiExact
  have herr := norm_snsppUpdate_sub_exact_le P hα (muStar_pos MA) hb hxNext hnorm
  have hfp : xHat = TauCeti.proximalMap P.phi α
      (x - (α : ℝ) • (sampledGradF P κ xHat + vrShift P κ xTilde) -
        (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (xHat - x)) := by
    refine ((snsppUpdate_subdifferential_exact_iff MA α κ x xTilde xHat xiExact).mp
      ⟨rfl, fun j ↦ (mem_subdifferential_fenchelConjugate_hatFI_iff MA (κ j) _ _).mpr
        (hxiExact j)⟩).1
  have hxHat_le := norm_exact_fixedPoint_le MA hα hb κ x xTilde xHat hfp
  have htri : ‖xNext‖ ≤ ‖xNext - xHat‖ + ‖xHat‖ := by
    have h := norm_add_le (xNext - xHat) xHat
    rw [sub_add_cancel] at h
    linarith
  linarith

/-- Deterministic full-metric proximal reference update
`x̄ = prox_{α ψ}^{I + α M_N}(x)` (`eq:b-barx`, `spp_article.tex:1030`). -/
def detProxUpdate {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  proxMetric (scaleEReal (α : ℝ) (psiObj P)) (1 + (α : ℝ) • fullM P MA.gamma) x

/-- Unfolded definition of `detProxUpdate`. -/
theorem detProxUpdate_def {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    detProxUpdate P MA α x =
      proxMetric (scaleEReal (α : ℝ) (psiObj P)) (1 + (α : ℝ) • fullM P MA.gamma) x := by rfl

@[simp, grind =]
theorem detProxUpdate_apply {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) (α : ℝ≥0) (x : EuclideanSpace ℝ (Fin n)) :
    detProxUpdate P MA α x =
      proxMetric (scaleEReal (α : ℝ) (psiObj P)) (1 + (α : ℝ) • fullM P MA.gamma) x := by rfl

/-- Implicit proximal-gradient characterization of `detProxUpdate`
(`eq:b-barx`, `spp_article.tex:1030`). -/
theorem detProxUpdate_eq_proximalMap {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin n)) :
    detProxUpdate P MA α x =
      TauCeti.proximalMap P.phi α
        (x - (α : ℝ) • gradFFull P (detProxUpdate P MA α x) -
          (α : ℝ) • (fullM P MA.gamma).toEuclideanLin (detProxUpdate P MA α x - x)) := by
  have hM := fullM_posSemidef_and_norm_le MA
  have hpsi : psiObj P = fun z ↦ (fFull P z : EReal) + P.phi z := funext (psiObj_apply P)
  have hbase : detProxUpdate P MA α x =
      proxMetric (scaleEReal (α : ℝ) (fun z ↦ (fFull P z : EReal) + P.phi z))
        (1 + (α : ℝ) • fullM P MA.gamma) x := by
    rw [detProxUpdate_apply, hpsi]
  exact (eq_proxMetric_composite_iff_eq_proximalMap
    (hasLipschitzGrad_fFull MA).1.hasFDerivAt hM.1 hM.2.2.2
    P.phi_proper P.phi_convex P.phi_lsc hα).mp hbase

/-- Global `(1 + α mBar)`-Lipschitz continuity of `detProxUpdate P MA α` for `0 < α`. -/
theorem lipschitzWith_detProxUpdate {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) :
    LipschitzWith ⟨1 + (α : ℝ) * mBar P MA, by positivity [mBar_nonneg MA]⟩
      (detProxUpdate P MA α) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hM := fullM_posSemidef_and_norm_le MA
  set M_N := fullM P MA.gamma
  set p₁ := detProxUpdate P MA α x₁
  set p₂ := detProxUpdate P MA α x₂
  change ‖p₁ - p₂‖ ≤ (1 + (α : ℝ) * mBar P MA) * ‖x₁ - x₂‖
  set gN : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun z ↦ gradFFull P z + M_N.toEuclideanLin z
  have hgN_mono : 0 ≤ ⟪gN p₁ - gN p₂, p₁ - p₂⟫_ℝ :=
    grad_add_weightedNorm_mono (hasLipschitzGrad_fFull MA).1.hasFDerivAt hM.1 hM.2.2.2 p₁ p₂
  have hfirm := TauCeti.norm_proximalMap_sub_sq_le_inner P.phi_proper P.phi_convex P.phi_lsc hα
    (x₁ - (α : ℝ) • gradFFull P p₁ - (α : ℝ) • M_N.toEuclideanLin (p₁ - x₁))
    (x₂ - (α : ℝ) • gradFFull P p₂ - (α : ℝ) • M_N.toEuclideanLin (p₂ - x₂))
  rw [← detProxUpdate_eq_proximalMap P MA hα x₁, ← detProxUpdate_eq_proximalMap P MA hα x₂] at hfirm
  have hdiff : (x₁ - (α : ℝ) • gradFFull P p₁ - (α : ℝ) • M_N.toEuclideanLin (p₁ - x₁)) -
      (x₂ - (α : ℝ) • gradFFull P p₂ - (α : ℝ) • M_N.toEuclideanLin (p₂ - x₂)) =
      ((x₁ - x₂) + (α : ℝ) • M_N.toEuclideanLin (x₁ - x₂)) - (α : ℝ) • (gN p₁ - gN p₂) := by
    simp only [gN, map_sub, smul_add, smul_sub]; abel
  rw [hdiff, inner_sub_right, real_inner_smul_right,
    real_inner_comm (gN p₁ - gN p₂) (p₁ - p₂)] at hfirm
  have hrhs : ⟪p₁ - p₂, (x₁ - x₂) + (α : ℝ) • M_N.toEuclideanLin (x₁ - x₂)⟫_ℝ ≤
      ‖p₁ - p₂‖ * ((1 + (α : ℝ) * mBar P MA) * ‖x₁ - x₂‖) := by
    have hcs := (le_abs_self _).trans
      (abs_real_inner_le_norm (p₁ - p₂) ((x₁ - x₂) + (α : ℝ) • M_N.toEuclideanLin (x₁ - x₂)))
    have hlin : ‖(x₁ - x₂) + (α : ℝ) • M_N.toEuclideanLin (x₁ - x₂)‖ ≤
        (1 + (α : ℝ) * mBar P MA) * ‖x₁ - x₂‖ := by
      have hMle := hM.2.2.1 (x₁ - x₂)
      calc ‖(x₁ - x₂) + (α : ℝ) • M_N.toEuclideanLin (x₁ - x₂)‖
          ≤ ‖x₁ - x₂‖ + ‖(α : ℝ) • M_N.toEuclideanLin (x₁ - x₂)‖ := norm_add_le _ _
        _ = ‖x₁ - x₂‖ + (α : ℝ) * ‖M_N.toEuclideanLin (x₁ - x₂)‖ := by
            rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
        _ ≤ ‖x₁ - x₂‖ + (α : ℝ) * (mBar P MA * ‖x₁ - x₂‖) := by gcongr
        _ = (1 + (α : ℝ) * mBar P MA) * ‖x₁ - x₂‖ := by ring
    exact hcs.trans (mul_le_mul_of_nonneg_left hlin (norm_nonneg _))
  rcases eq_or_ne p₁ p₂ with heq | hne
  · simp only [heq, sub_self, norm_zero]
    exact mul_nonneg (by positivity [mBar_nonneg MA]) (norm_nonneg (x₁ - x₂))
  · have hnpos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    nlinarith [mul_nonneg hα'.le hgN_mono]

/-- Continuity of `detProxUpdate P MA α` for `0 < α`. -/
theorem continuous_detProxUpdate {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m)
    (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α) :
    Continuous (detProxUpdate P MA α) :=
  (lipschitzWith_detProxUpdate P MA hα).continuous

private lemma memLp_two_of_le_linear {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hf_meas : AEStronglyMeasurable f μ)
    (C : ℝ) {g₁ g₂ g₃ : Ω → ℝ}
    (hg₁ : MemLp g₁ 2 μ) (hg₂ : MemLp g₂ 2 μ) (hg₃ : MemLp g₃ 2 μ)
    (hbound : ∀ ω, ‖f ω‖ ≤ C + g₁ ω + g₂ ω + g₃ ω) :
    MemLp f 2 μ := by
  have hrhs : MemLp (fun ω ↦ C + g₁ ω + g₂ ω + g₃ ω) 2 μ :=
    (((memLp_const C).add hg₁).add hg₂).add hg₃
  exact hrhs.of_le_mul (c := 1) hf_meas (.of_forall fun ω ↦ by
    rw [one_mul]; exact (hbound ω).trans (Real.le_norm_self _))

private lemma phi_toReal_affine_lower {N n : ℕ} {m : Fin N → ℕ} (P : CompositeProblem N n m) :
    ∃ c₀ c₁ : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
      ∀ x : EuclideanSpace ℝ (Fin n), P.phi x ≠ ⊤ → -c₀ - c₁ * ‖x‖ ≤ (P.phi x).toReal := by
  have hprop := TauCeti.isProper_fenchelConjugate_innerₗ P.phi_proper P.phi_convex P.phi_lsc
  obtain ⟨y₀, hy₀⟩ := hprop.exists_ne_top
  refine ⟨|(TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) P.phi y₀).toReal|,
    ‖y₀‖, abs_nonneg _, norm_nonneg _, fun x hx ↦ ?_⟩
  have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) P.phi x y₀
  rw [innerₗ_apply_apply,
    ← EReal.coe_toReal hx (P.phi_proper.ne_bot x),
    ← EReal.coe_toReal hy₀ (hprop.ne_bot y₀),
    ← EReal.coe_sub, EReal.coe_le_coe_iff] at hsub
  have hcs := abs_real_inner_le_norm x y₀
  have habs := le_abs_self
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) P.phi y₀).toReal
  linarith [(abs_le.mp hcs).1]

private lemma norm_xiExact_le {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    (MA : MainAssumptions P) :
    ∃ A₀ A₁ : ℝ, 0 ≤ A₀ ∧ 0 ≤ A₁ ∧
      ∀ {b : ℕ} {κ : Fin b → Fin N} {xHat : EuclideanSpace ℝ (Fin n)}
        {xiExact : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))},
        (∀ j : Fin b, xiExact j = P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat) +
          MA.gamma (κ j) • (P.A (κ j)).toEuclideanLin xHat) →
        ‖xiExact‖ ≤ Real.sqrt (b : ℝ) * (A₀ + A₁ * ‖xHat‖) := by
  let Lmax : ℝ := Finset.univ.sup' ⟨⟨0, P.N_pos⟩, Finset.mem_univ _⟩
    fun i : Fin N ↦ (MA.L i : ℝ) + MA.gamma i
  have hLmax : 0 ≤ Lmax :=
    (MA.L_add_gamma_pos ⟨0, P.N_pos⟩).le.trans
      (Finset.le_sup' (f := fun i : Fin N ↦ (MA.L i : ℝ) + MA.gamma i)
        (Finset.mem_univ ⟨0, P.N_pos⟩))
  let G0 : ℝ := ∑ i : Fin N, ‖P.gradF i 0‖
  have hG0 : 0 ≤ G0 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  refine ⟨G0, Lmax * Real.sqrt (aBar P), hG0, by positivity, ?_⟩
  intro b κ xHat xiExact hxiExact
  have hcomp (j : Fin b) : ‖xiExact j‖ ≤ G0 + Lmax * Real.sqrt (aBar P) * ‖xHat‖ := by
    rw [hxiExact j]
    have hlip := (MA.f_smooth (κ j)).lipschitz ((P.A (κ j)).toEuclideanLin xHat) 0
    rw [sub_zero] at hlip
    have hg0 : ‖P.gradF (κ j) 0‖ ≤ G0 :=
      Finset.single_le_sum (fun i _ ↦ norm_nonneg (P.gradF i 0)) (Finset.mem_univ (κ j))
    have hg_le : ‖P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat)‖ ≤
        G0 + (MA.L (κ j) : ℝ) * ‖(P.A (κ j)).toEuclideanLin xHat‖ := by
      linarith [norm_sub_norm_le (P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat))
        (P.gradF (κ j) 0)]
    have hAx : ‖(P.A (κ j)).toEuclideanLin xHat‖ ≤ Real.sqrt (aBar P) * ‖xHat‖ :=
      (Matrix.norm_toEuclideanLin_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_A_le_sqrt_aBar P (κ j)) (norm_nonneg _))
    have hLle : (MA.L (κ j) : ℝ) + MA.gamma (κ j) ≤ Lmax :=
      Finset.le_sup' (f := fun i : Fin N ↦ (MA.L i : ℝ) + MA.gamma i) (Finset.mem_univ (κ j))
    calc ‖P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat) +
            MA.gamma (κ j) • (P.A (κ j)).toEuclideanLin xHat‖
        ≤ ‖P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat)‖ +
            ‖MA.gamma (κ j) • (P.A (κ j)).toEuclideanLin xHat‖ := norm_add_le _ _
      _ = ‖P.gradF (κ j) ((P.A (κ j)).toEuclideanLin xHat)‖ +
            MA.gamma (κ j) * ‖(P.A (κ j)).toEuclideanLin xHat‖ := by
          rw [norm_smul, Real.norm_of_nonneg (MA.gamma_nonneg (κ j))]
      _ ≤ G0 + ((MA.L (κ j) : ℝ) + MA.gamma (κ j)) * ‖(P.A (κ j)).toEuclideanLin xHat‖ := by
          linarith
      _ ≤ G0 + Lmax * (Real.sqrt (aBar P) * ‖xHat‖) := by gcongr
      _ = G0 + Lmax * Real.sqrt (aBar P) * ‖xHat‖ := by ring
  have hsq : ‖xiExact‖ ^ 2 ≤
    (Real.sqrt (b : ℝ) * (G0 + Lmax * Real.sqrt (aBar P) * ‖xHat‖)) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg b)]
    calc ∑ j : Fin b, ‖xiExact j‖ ^ 2
        ≤ ∑ _j : Fin b, (G0 + Lmax * Real.sqrt (aBar P) * ‖xHat‖) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp j) 2
      _ = (b : ℝ) * (G0 + Lmax * Real.sqrt (aBar P) * ‖xHat‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [norm_nonneg xiExact,
    show 0 ≤ Real.sqrt (b : ℝ) * (G0 + Lmax * Real.sqrt (aBar P) * ‖xHat‖) by positivity]

private lemma norm_inexact_proxArg_sub_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (z₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ K₀ K₁ K₂ K₃ : ℝ, 0 ≤ K₀ ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ K₃ ∧
      ∀ {ε : ℝ} {κ : Fin b → Fin N} {x xTilde xNext : EuclideanSpace ℝ (Fin n)}
        {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))},
        IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xNext ξ →
        ‖x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P MA.gamma α κ x xTilde - z₀‖ ≤
          K₀ + K₁ * ‖x‖ + K₂ * ‖xTilde‖ + K₃ * ε := by
  obtain ⟨A₀, A₁, hA₀, hA₁, hxi_bnd⟩ := norm_xiExact_le MA
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hμ : 0 < muStar MA := muStar_pos MA
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  let p₀ := TauCeti.proximalMap P.phi α 0
  let C₀ := ‖p₀‖ + (α : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖ +
      ‖gradFFull P 0‖ + maxCompGradAt P 0)
  let C₁ := 1 + (α : ℝ) * mBar P MA
  let C₂ := 2 * (α : ℝ) * lBar P MA
  have hC₀ : 0 ≤ C₀ := by
    positivity [mBar_nonneg MA, maxCompGradAt_nonneg P p₀, maxCompGradAt_nonneg P 0]
  have hC₁ : 0 ≤ C₁ := by positivity [mBar_nonneg MA]
  have hC₂ : 0 ≤ C₂ := by positivity [lBar_nonneg MA]
  let B := (α : ℝ) * Real.sqrt (aBar P)
  have hB : 0 ≤ B := mul_nonneg α.coe_nonneg (Real.sqrt_nonneg _)
  let K₃ := B / (muStar MA * Real.sqrt (b : ℝ))
  have hK₃ : 0 ≤ K₃ := div_nonneg hB (mul_nonneg hμ.le (Real.sqrt_nonneg _))
  refine ⟨‖z₀‖ + B * (A₀ + A₁ * C₀) + (α : ℝ) * (‖gradFFull P 0‖ + maxCompGradAt P 0),
    1 + (α : ℝ) * mBar P MA + B * A₁ * C₁,
    B * A₁ * C₂ + 2 * (α : ℝ) * lBar P MA, K₃,
    by positivity [mBar_nonneg MA, hB, hA₀, hA₁, hC₀, maxCompGradAt_nonneg P 0],
    by positivity [mBar_nonneg MA, hB, hA₁, hC₁],
    by positivity [lBar_nonneg MA, hB, hA₁, hC₂], hK₃, ?_⟩
  intro ε κ x xTilde xNext ξ hstep
  rw [isInexactSNSSPStep_iff] at hstep
  obtain ⟨_, xiExact, hxiExact, hnorm⟩ := hstep
  set xHat := snsppUpdate P MA.gamma α κ x xTilde xiExact
  have hfp : xHat = TauCeti.proximalMap P.phi α
      (x - (α : ℝ) • (sampledGradF P κ xHat + vrShift P κ xTilde) -
        (α : ℝ) • (sampledM P MA.gamma κ).toEuclideanLin (xHat - x)) := by
    refine ((snsppUpdate_subdifferential_exact_iff MA α κ x xTilde xHat xiExact).mp
      ⟨rfl, fun j ↦ (mem_subdifferential_fenchelConjugate_hatFI_iff MA (κ j) _ _).mpr
        (hxiExact j)⟩).1
  have hxHat_le : ‖xHat‖ ≤ C₀ + C₁ * ‖x‖ + C₂ * ‖xTilde‖ :=
    norm_exact_fixedPoint_le MA hα hb κ x xTilde xHat hfp
  have hadj_exact : ‖batchAdjointCLM P κ xiExact‖ ≤ Real.sqrt (aBar P) * (A₀ + A₁ * ‖xHat‖) := by
    calc ‖batchAdjointCLM P κ xiExact‖
        ≤ Real.sqrt (aBar P) / Real.sqrt (b : ℝ) * ‖xiExact‖ :=
          norm_batchAdjointCLM_le P hb κ xiExact
      _ ≤ Real.sqrt (aBar P) / Real.sqrt (b : ℝ) *
            (Real.sqrt (b : ℝ) * (A₀ + A₁ * ‖xHat‖)) := by gcongr; exact hxi_bnd hxiExact
      _ = Real.sqrt (aBar P) * (A₀ + A₁ * ‖xHat‖) := by
          field_simp [(Real.sqrt_pos.mpr hb').ne']
  have hadj_tot : ‖(α : ℝ) • batchAdjointCLM P κ ξ‖ ≤
      B * (A₀ + A₁ * C₀) + (B * A₁ * C₁) * ‖x‖ + (B * A₁ * C₂) * ‖xTilde‖ + K₃ * ε := by
    rw [norm_smul, Real.norm_of_nonneg α.coe_nonneg]
    have hsplit : batchAdjointCLM P κ ξ =
        batchAdjointCLM P κ (ξ - xiExact) + batchAdjointCLM P κ xiExact := by
      rw [← map_add, sub_add_cancel]
    have herr := norm_batchAdjointCLM_sub_le P hμ hb hnorm
    have htri : ‖batchAdjointCLM P κ ξ‖ ≤
        ‖batchAdjointCLM P κ (ξ - xiExact)‖ + ‖batchAdjointCLM P κ xiExact‖ := by
      rw [hsplit]; exact norm_add_le _ _
    have hα_err : (α : ℝ) * (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε) =
        K₃ * ε := by simp only [K₃, B]; ring
    have hmul_xHat : (B * A₁) * ‖xHat‖ ≤ (B * A₁) * (C₀ + C₁ * ‖x‖ + C₂ * ‖xTilde‖) :=
      mul_le_mul_of_nonneg_left hxHat_le (by positivity)
    have hstep1 : (α : ℝ) * ‖batchAdjointCLM P κ ξ‖ ≤
        B * (A₀ + A₁ * ‖xHat‖) + K₃ * ε := by
      calc (α : ℝ) * ‖batchAdjointCLM P κ ξ‖
          ≤ (α : ℝ) * (Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ)) * ε +
              Real.sqrt (aBar P) * (A₀ + A₁ * ‖xHat‖)) := by
            refine mul_le_mul_of_nonneg_left ?_ α.coe_nonneg; linarith
        _ = B * (A₀ + A₁ * ‖xHat‖) + K₃ * ε := by
            rw [mul_add, hα_err]; simp only [B]; ring
    linarith [show B * (A₀ + A₁ * ‖xHat‖) = B * A₀ + (B * A₁) * ‖xHat‖ by ring,
      show B * (A₀ + A₁ * C₀) + (B * A₁ * C₁) * ‖x‖ + (B * A₁ * C₂) * ‖xTilde‖ =
        B * A₀ + (B * A₁) * (C₀ + C₁ * ‖x‖ + C₂ * ‖xTilde‖) by ring]
  have hhatv : ‖hatVShift P MA.gamma α κ x xTilde‖ ≤
      (α : ℝ) * (‖gradFFull P 0‖ + maxCompGradAt P 0 + 2 * lBar P MA * ‖xTilde‖) +
        (α : ℝ) * mBar P MA * ‖x‖ := by
    rw [hatVShift_apply, norm_smul, Real.norm_of_nonneg α.coe_nonneg]
    have hM := sampledM_posSemidef_and_norm_le MA hb κ
    calc (α : ℝ) * ‖vrShift P κ xTilde - (sampledM P MA.gamma κ).toEuclideanLin x‖
        ≤ (α : ℝ) * (‖vrShift P κ xTilde‖ + ‖(sampledM P MA.gamma κ).toEuclideanLin x‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) α.coe_nonneg
      _ ≤ (α : ℝ) * ((‖gradFFull P 0‖ + maxCompGradAt P 0 + 2 * lBar P MA * ‖xTilde‖) +
            mBar P MA * ‖x‖) := by
          gcongr
          · exact norm_vrShift_le MA hb κ xTilde
          · exact hM.2.2.1 x
      _ = (α : ℝ) * (‖gradFFull P 0‖ + maxCompGradAt P 0 + 2 * lBar P MA * ‖xTilde‖) +
            (α : ℝ) * mBar P MA * ‖x‖ := by ring
  linarith [norm_sub_le (x - (α : ℝ) • batchAdjointCLM P κ ξ -
    hatVShift P MA.gamma α κ x xTilde) z₀,
    norm_sub_le (x - (α : ℝ) • batchAdjointCLM P κ ξ) (hatVShift P MA.gamma α κ x xTilde),
    norm_sub_le x ((α : ℝ) • batchAdjointCLM P κ ξ)]

private lemma phi_toReal_inexactStep_quad_le {N n b : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P) {α : ℝ≥0} (hα : 0 < α)
    {hb : 0 < b} (z₀ : EuclideanSpace ℝ (Fin n)) (hz₀ : P.phi z₀ ≠ ⊤) :
    ∃ D₀ D₁ D₂ D₃ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧ 0 ≤ D₂ ∧ 0 ≤ D₃ ∧
      ∀ {ε : ℝ} {κ : Fin b → Fin N} {x xTilde xNext : EuclideanSpace ℝ (Fin n)}
        {ξ : PiLp 2 (fun j : Fin b ↦ EuclideanSpace ℝ (Fin (m (κ j))))},
        IsInexactSNSSPStep P MA.gamma α ε (muStar MA) κ x xTilde xNext ξ →
        (P.phi xNext).toReal ≤ D₀ + D₁ * ‖x‖ ^ 2 + D₂ * ‖xTilde‖ ^ 2 + D₃ * ε ^ 2 := by
  obtain ⟨K₀, K₁, K₂, K₃, hK₀, hK₁, hK₂, hK₃, hu_sub⟩ := norm_inexact_proxArg_sub_le MA hα (hb :=
    hb) z₀
  have hα' : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  let sc := (1 / (2 * (α : ℝ))) * 4
  refine ⟨|(P.phi z₀).toReal| + sc * K₀ ^ 2, sc * K₁ ^ 2, sc * K₂ ^ 2, sc * K₃ ^ 2,
    by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro ε κ x xTilde xNext ξ hstep
  have hxNext := ((isInexactSNSSPStep_iff ..).mp hstep).1
  let u := x - (α : ℝ) • batchAdjointCLM P κ ξ - hatVShift P MA.gamma α κ x xTilde
  have hprox := three_point_proximalMap_sub_le P.phi_proper P.phi_convex P.phi_lsc hα u 0 z₀ hz₀
  dsimp only at hprox
  rw [smul_zero, sub_zero, inner_zero_left, neg_zero, zero_add] at hprox
  have hsq_nonneg : 0 ≤ (1 / (2 * (α : ℝ))) *
      (‖TauCeti.proximalMap P.phi α u - u‖ ^ 2 + ‖TauCeti.proximalMap P.phi α u - z₀‖ ^ 2) := by
    positivity
  have hphi_le : (P.phi xNext).toReal ≤ (P.phi z₀).toReal + (1 / (2 * (α : ℝ))) * ‖u - z₀‖ ^ 2 := by
    rw [hxNext, snsppUpdate_apply]; linarith
  have hquad4 : ‖u - z₀‖ ^ 2 ≤
    4 * (K₀ ^ 2 + K₁ ^ 2 * ‖x‖ ^ 2 + K₂ ^ 2 * ‖xTilde‖ ^ 2 + K₃ ^ 2 * ε ^ 2) := by
    have h1 : ‖u - z₀‖ ^ 2 ≤ (K₀ + K₁ * ‖x‖ + K₂ * ‖xTilde‖ + K₃ * ε) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hu_sub hstep) 2
    nlinarith [sq_nonneg (K₀ - K₁ * ‖x‖), sq_nonneg (K₂ * ‖xTilde‖ - K₃ * ε),
      sq_nonneg ((K₀ + K₁ * ‖x‖) - (K₂ * ‖xTilde‖ + K₃ * ε))]
  have hmul : (1 / (2 * (α : ℝ))) * ‖u - z₀‖ ^ 2 ≤
      sc * K₀ ^ 2 + sc * K₁ ^ 2 * ‖x‖ ^ 2 + sc * K₂ ^ 2 * ‖xTilde‖ ^ 2 + sc * K₃ ^ 2 * ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hquad4 (by positivity : 0 ≤ 1 / (2 * (α : ℝ)))
    refine h1.trans_eq ?_; simp only [sc]; ring
  have hphi_z0 : (P.phi z₀).toReal ≤ |(P.phi z₀).toReal| := le_abs_self _
  linarith

namespace SNSPPProcess

private lemma memLp_two_finset_sum {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E]
    (s : Finset ℕ) (f : ℕ → Ω → E) (hf : ∀ k ∈ s, MemLp (f k) 2 μ) :
    MemLp (fun ω ↦ ∑ k ∈ s, f k ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have heq : (fun ω ↦ ∑ j ∈ insert k s, f j ω) = f k + fun ω ↦ ∑ j ∈ s, f j ω := by
      ext ω; simp [Finset.sum_insert hk]
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_finset_sum' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ℕ) (f : ℕ → Ω → ℝ) (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ s, f k ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have heq : (fun ω ↦ ∑ j ∈ insert k s, f j ω) = f k + fun ω ↦ ∑ j ∈ s, f j ω := by
      ext ω; simp [Finset.sum_insert hk]
    rw [heq]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma epoch_memLp_of_xTilde {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (s : ℕ) (hxTilde : MemLp (run.xTilde s) 2 μ) (htol : ∀ k, MemLp (run.tol s k) 2 μ) :
    (∀ k ≤ innerLen, MemLp (run.xInner s k) 2 μ) ∧ MemLp (run.xTilde (s + 1)) 2 μ := by
  have hxInner : ∀ k ≤ innerLen, MemLp (run.xInner s k) 2 μ := by
    intro k
    induction k with
    | zero =>
      intro _
      have heq : run.xInner s 0 = run.xTilde s := funext (run.xInner_zero s)
      rw [heq]; exact hxTilde
    | succ k ih =>
      intro hk
      have hk_lt : k < innerLen := Nat.lt_of_succ_le hk
      have hmeas : AEStronglyMeasurable (run.xInner s (k + 1)) μ :=
        ((run.xInner_meas s (k + 1) hk).mono (ℱ.le _) le_rfl).aestronglyMeasurable
      set p₀ := TauCeti.proximalMap P.phi (α s k) 0
      set C₀ := ‖p₀‖ + (α s k : ℝ) * (maxCompGradAt P p₀ + mBar P MA * ‖p₀‖ +
          ‖gradFFull P 0‖ + maxCompGradAt P 0)
      set C₁ := 1 + (α s k : ℝ) * mBar P MA
      set C₂ := 2 * (α s k : ℝ) * lBar P MA
      set C₃ := (α s k : ℝ) * Real.sqrt (aBar P) / (muStar MA * Real.sqrt (b : ℝ))
      refine memLp_two_of_le_linear hmeas C₀
        ((ih hk_lt.le).norm.const_mul C₁)
        (hxTilde.norm.const_mul C₂)
        ((htol k).norm.const_mul C₃)
        fun ω ↦ ?_
      have hbnd := norm_inexactSNSSPStep_le MA (α_pos s k) (hb :=
        hb_pos) (run.step_spec s k ω hk_lt)
      have htol_nn : ‖run.tol s k ω‖ = run.tol s k ω := Real.norm_of_nonneg (run.tol_nonneg s k ω)
      rw [htol_nn]
      exact hbnd
  refine ⟨hxInner, ?_⟩
  cases option with
  | optionI =>
    have heq : run.xTilde (s + 1) = run.xInner s innerLen :=
      funext fun ω ↦ (run.xTilde_succ s ω).trans (snsppOuterOptionI_apply innerLen _)
    rw [heq]; exact hxInner innerLen le_rfl
  | optionII =>
    have heq : run.xTilde (s + 1) = fun ω ↦
        ((innerLen : ℝ)⁻¹ : ℝ) • ∑ k ∈ Finset.range innerLen, run.xInner s (k + 1) ω :=
      funext fun ω ↦ (run.xTilde_succ s ω).trans (snsppOuterOptionII_apply innerLen _)
    rw [heq]
    refine MemLp.const_smul ?_ ((innerLen : ℝ)⁻¹)
    exact memLp_two_finset_sum (Finset.range innerLen) (fun k ↦ run.xInner s (k + 1))
      fun k hk ↦ hxInner (k + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hk))

private lemma integrable_psiObjReal_of_phi_upper {N n : ℕ} {m : Fin N → ℕ}
    {P : CompositeProblem N n m} (MA : MainAssumptions P)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin n)} (hX_meas : Measurable X) (hX_lp : MemLp X 2 μ)
    (hdom : ∀ ω, P.phi (X ω) ≠ ⊤)
    {R : Ω → ℝ} (hR_int : Integrable R μ) (hR_nn : ∀ ω, 0 ≤ R ω)
    (hphi_up : ∀ ω, (P.phi (X ω)).toReal ≤ R ω) :
    Integrable (fun ω ↦ psiObjReal P (X ω)) μ := by
  obtain ⟨c₀, c₁, hc₀, hc₁, hphi_lo⟩ := phi_toReal_affine_lower P
  have hfull_cont : Continuous (fFull P) := (hasLipschitzGrad_fFull MA).2.continuous
  have haes : AEStronglyMeasurable (fun ω ↦ psiObjReal P (X ω)) μ := by
    have heq : (fun ω ↦ psiObjReal P (X ω)) = fun ω ↦ fFull P (X ω) + (P.phi (X ω)).toReal :=
      funext fun ω ↦ psiObjReal_apply P (X ω)
    rw [heq]
    exact (hfull_cont.measurable.comp hX_meas).aestronglyMeasurable.add
      ((P.phi_lsc.measurable.comp hX_meas).ereal_toReal.aestronglyMeasurable)
  have hX1 : Integrable (fun ω ↦ ‖X ω‖) μ := (hX_lp.integrable one_le_two).norm
  have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hX_lp.integrable_norm_pow (by norm_num)
  have hdom_int : Integrable (fun ω ↦
      (|fFull P 0| + c₀) + (‖gradFFull P 0‖ + c₁) * ‖X ω‖ +
        (lBar P MA / 2) * ‖X ω‖ ^ 2 + R ω) μ :=
    (((integrable_const (|fFull P 0| + c₀)).add (hX1.const_mul (‖gradFFull P 0‖ + c₁))).add
      (hX2.const_mul (lBar P MA / 2))).add hR_int
  refine hdom_int.mono' haes (.of_forall fun ω ↦ ?_)
  rw [psiObjReal_apply, Real.norm_eq_abs]
  have hf_abs : |fFull P (X ω)| ≤
      |fFull P 0| + ‖gradFFull P 0‖ * ‖X ω‖ + (lBar P MA / 2) * ‖X ω‖ ^ 2 := by
    have hlip := ((hasLipschitzGrad_fFull MA).2.abs_sub_sub_inner_le 0 (X ω))
    rw [sub_zero] at hlip
    have hcs : |⟪gradFFull P 0, X ω⟫_ℝ| ≤ ‖gradFFull P 0‖ * ‖X ω‖ := abs_real_inner_le_norm _ _
    have hid : fFull P (X ω) =
        (fFull P (X ω) - fFull P 0 - ⟪gradFFull P 0, X ω⟫_ℝ) +
          (fFull P 0 + ⟪gradFFull P 0, X ω⟫_ℝ) := by ring
    have htri : |fFull P (X ω)| ≤
        |fFull P (X ω) - fFull P 0 - ⟪gradFFull P 0, X ω⟫_ℝ| +
          |fFull P 0 + ⟪gradFFull P 0, X ω⟫_ℝ| := by
      calc |fFull P (X ω)| =
              |(fFull P (X ω) - fFull P 0 - ⟪gradFFull P 0, X ω⟫_ℝ) +
                (fFull P 0 + ⟪gradFFull P 0, X ω⟫_ℝ)| := congrArg abs hid
        _ ≤ _ := abs_add_le _ _
    linarith [abs_add_le (fFull P 0) ⟪gradFFull P 0, X ω⟫_ℝ]
  have hphi_abs : |(P.phi (X ω)).toReal| ≤ c₀ + c₁ * ‖X ω‖ + R ω := by
    rw [abs_le]
    have hlo := hphi_lo (X ω) (hdom ω)
    have hup := hphi_up ω
    have hcx : 0 ≤ c₁ * ‖X ω‖ := mul_nonneg hc₁ (norm_nonneg _)
    have hR0 : 0 ≤ R ω := hR_nn ω
    constructor <;> linarith
  calc |fFull P (X ω) + (P.phi (X ω)).toReal|
      ≤ |fFull P (X ω)| + |(P.phi (X ω)).toReal| := abs_add_le _ _
    _ ≤ (|fFull P 0| + c₀) + (‖gradFFull P 0‖ + c₁) * ‖X ω‖ +
          (lBar P MA / 2) * ‖X ω‖ ^ 2 + R ω := by linarith

/-- Automatic `MemLp 2` and objective integrability along `SNSPP` trajectories whenever the
subproblem tolerances `tol s k` belong to `L²(μ)`. -/
theorem memLp_of_tol_memLp {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (htol : ∀ s k, MemLp (run.tol s k) 2 μ) :
    (∀ s k, k ≤ innerLen → MemLp (run.xInner s k) 2 μ) ∧
      (∀ s, MemLp (run.xTilde s) 2 μ) ∧
      (∀ s k, k ≤ innerLen → Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω)) μ) ∧
      (∀ s, Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω)) μ) := by
  have hxTilde_lp : ∀ s, MemLp (run.xTilde s) 2 μ := by
    intro s
    induction s with
    | zero =>
      have heq : run.xTilde 0 = fun _ ↦ run.x0 := funext run.xTilde_zero
      rw [heq]; exact memLp_const run.x0
    | succ s ih =>
      exact (epoch_memLp_of_xTilde run s ih (htol s)).2
  have hxInner_lp : ∀ s k, k ≤ innerLen → MemLp (run.xInner s k) 2 μ := fun s ↦
    (epoch_memLp_of_xTilde run s (hxTilde_lp s) (htol s)).1
  have hsucc_int : ∀ s k (hk : k < innerLen),
      ∃ R : Ω → ℝ, Integrable R μ ∧ (∀ ω, 0 ≤ R ω) ∧
        ∀ ω, (P.phi (run.xInner s (k + 1) ω)).toReal ≤ R ω := by
    intro s k hk
    obtain ⟨D₀, D₁, D₂, D₃, hD₀, hD₁, hD₂, hD₃, hquad⟩ :=
      phi_toReal_inexactStep_quad_le MA (α_pos s k) (hb := hb_pos) run.x0 run.x0_dom
    refine ⟨fun ω ↦ D₀ + D₁ * ‖run.xInner s k ω‖ ^ 2 + D₂ * ‖run.xTilde s ω‖ ^ 2 +
        D₃ * run.tol s k ω ^ 2, ?_, fun ω ↦ by positivity, fun ω ↦ ?_⟩
    · have h1 := (hxInner_lp s k hk.le).integrable_norm_pow (by norm_num)
      have h2 := (hxTilde_lp s).integrable_norm_pow (by norm_num)
      have h3 := (htol s k).integrable_norm_pow (by norm_num)
      simp only [Real.norm_eq_abs, sq_abs] at h3
      exact (((integrable_const D₀).add (h1.const_mul D₁)).add (h2.const_mul D₂)).add
        (h3.const_mul D₃)
    · exact hquad (run.step_spec s k ω hk)
  have hxTilde_int : ∀ s, Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω)) μ := by
    intro s
    have hmeas : Measurable (run.xTilde s) := (run.xTilde_meas s).mono (ℱ.le _) le_rfl
    cases s with
    | zero =>
      refine integrable_psiObjReal_of_phi_upper MA hmeas (hxTilde_lp 0)
        (run.phi_xTilde_ne_top 0) (integrable_const |(P.phi run.x0).toReal|)
        (fun _ ↦ abs_nonneg _) fun ω ↦ ?_
      rw [run.xTilde_zero]; exact le_abs_self _
    | succ s =>
      cases option with
      | optionI =>
        obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero innerLen_pos.ne'
        obtain ⟨R, hR_int, hR_nn, hR_up⟩ := hsucc_int s m' (by omega)
        refine integrable_psiObjReal_of_phi_upper MA hmeas (hxTilde_lp (s + 1))
          (run.phi_xTilde_ne_top (s + 1)) hR_int hR_nn fun ω ↦ ?_
        have hsucc := run.xTilde_succ s ω
        simp only [hsucc, snsppOuterOptionI_apply, hm']
        exact hR_up ω
      | optionII =>
        have hphi_conv := TauCeti.convexOn_toReal P.phi_convex P.phi_proper.ne_bot
        choose R hR_int hR_nn hR_up using fun k : Fin innerLen ↦ hsucc_int s k.1 k.2
        refine integrable_psiObjReal_of_phi_upper MA hmeas (hxTilde_lp (s + 1))
          (run.phi_xTilde_ne_top (s + 1))
          ((integrable_finset_sum' (Finset.range innerLen)
            (fun k ↦ if hk : k < innerLen then R ⟨k, hk⟩ else 0)
            (fun k hk ↦ by
              simp only [Finset.mem_range.mp hk, ↓reduceDIte]
              exact hR_int ⟨k, Finset.mem_range.mp hk⟩)).const_mul ((innerLen : ℝ)⁻¹))
          (fun ω ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun k hk ↦ by
              simp only [Finset.mem_range.mp hk, ↓reduceDIte]
              exact hR_nn ⟨k, Finset.mem_range.mp hk⟩ ω))
          fun ω ↦ ?_
        have hsucc := run.xTilde_succ s ω
        simp only [hsucc, snsppOuterOptionII_apply]
        have hj := convexOn_avg_range_le hphi_conv (fun k ↦ run.xInner s k ω) innerLen_pos
          fun k hk ↦ run.phi_xInner_ne_top s (k + 1) ω (Nat.succ_le_of_lt hk)
        refine hj.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
        refine Finset.sum_le_sum fun k hk ↦ ?_
        simp only [Finset.mem_range.mp hk, ↓reduceDIte]
        exact hR_up ⟨k, Finset.mem_range.mp hk⟩ ω
  have hxInner_int : ∀ s k, k ≤ innerLen →
    Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω)) μ := by
    intro s k hk
    cases k with
    | zero =>
      have heq : (fun ω ↦ psiObjReal P (run.xInner s 0 ω)) =
        fun ω ↦ psiObjReal P (run.xTilde s ω) :=
        funext fun ω ↦ by rw [run.xInner_zero]
      rw [heq]; exact hxTilde_int s
    | succ k =>
      obtain ⟨R, hR_int, hR_nn, hR_up⟩ := hsucc_int s k (Nat.lt_of_succ_le hk)
      have hmeas : Measurable (run.xInner s (k + 1)) :=
        (run.xInner_meas s (k + 1) hk).mono (ℱ.le _) le_rfl
      exact integrable_psiObjReal_of_phi_upper MA hmeas (hxInner_lp s (k + 1) hk)
        (run.phi_xInner_ne_top s (k + 1) · hk) hR_int hR_nn hR_up
  exact ⟨hxInner_lp, hxTilde_lp, hxInner_int, hxTilde_int⟩

/-- Specialization of `memLp_of_tol_memLp` to deterministic tolerance schedules
`tol s k ω = ε s k`. -/
theorem memLp_of_detTol {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (ε : ℕ → ℕ → ℝ) (htol : ∀ s k ω, run.tol s k ω = ε s k) :
    (∀ s k, k ≤ innerLen → MemLp (run.xInner s k) 2 μ) ∧
      (∀ s, MemLp (run.xTilde s) 2 μ) ∧
      (∀ s k, k ≤ innerLen → Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω)) μ) ∧
      (∀ s, Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω)) μ) := by
  refine run.memLp_of_tol_memLp fun s k ↦ ?_
  have heq : run.tol s k = fun _ ↦ ε s k := funext (htol s k)
  rw [heq]; exact memLp_const (ε s k)

/-- Specialization of `memLp_of_tol_memLp` to relative natural-residual tolerances
`tol s k ω ≤ δ s * ‖F_nat(x̃^s(ω))‖` (`eqn:eps_cond_strconvex`, `spp_article.tex:603`). -/
theorem memLp_of_relTol {N n : ℕ} {m : Fin N → ℕ} {P : CompositeProblem N n m}
    {MA : MainAssumptions P} {innerLen : ℕ} {innerLen_pos : 0 < innerLen}
    {α : ℕ → ℕ → ℝ≥0} {α_pos : ∀ s k, 0 < α s k} {b : ℕ} {hb_pos : 0 < b}
    {hb_le : b ≤ N} {option : SNSPPOption} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    (run : SNSPPProcess P MA innerLen innerLen_pos α α_pos b hb_pos hb_le option μ ℱ)
    (δ : ℕ → ℝ)
    (htol : ∀ s k ω, run.tol s k ω ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖) :
    (∀ s k, k ≤ innerLen → MemLp (run.xInner s k) 2 μ) ∧
      (∀ s, MemLp (run.xTilde s) 2 μ) ∧
      (∀ s k, k ≤ innerLen → Integrable (fun ω ↦ psiObjReal P (run.xInner s k ω)) μ) ∧
      (∀ s, Integrable (fun ω ↦ psiObjReal P (run.xTilde s ω)) μ) := by
  let L0 : ℝ≥0 := ⟨lBar P MA, lBar_nonneg MA⟩
  have hfnat_lip := lipschitzWith_fNat (gradF := gradFFull P) (L := L0)
    P.phi_proper P.phi_convex P.phi_lsc
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [dist_eq_norm]; exact (hasLipschitzGrad_fFull MA).2.lipschitz x y)
  have htol_of_xTilde (s : ℕ) (hxTilde : MemLp (run.xTilde s) 2 μ) (k : ℕ) :
      MemLp (run.tol s k) 2 μ := by
    have hmeas : AEStronglyMeasurable (run.tol s k) μ :=
      ((run.tol_meas s k).mono (ℱ.le _) le_rfl).aestronglyMeasurable
    refine memLp_two_of_le_linear hmeas (|δ s| * ‖fNat (gradFFull P) P.phi 0‖)
      (hxTilde.norm.const_mul (|δ s| * (2 + lBar P MA)))
      (memLp_const 0) (memLp_const 0) fun ω ↦ ?_
    rw [Real.norm_of_nonneg (run.tol_nonneg s k ω), add_zero, add_zero]
    have hfn : ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖ ≤
        ‖fNat (gradFFull P) P.phi 0‖ + (2 + lBar P MA) * ‖run.xTilde s ω‖ := by
      have hd := hfnat_lip.dist_le_mul (run.xTilde s ω) 0
      simp only [dist_eq_norm, sub_zero] at hd
      change ‖fNat (gradFFull P) P.phi (run.xTilde s ω) - fNat (gradFFull P) P.phi 0‖ ≤
        (2 + lBar P MA) * ‖run.xTilde s ω‖ at hd
      linarith [norm_sub_norm_le (fNat (gradFFull P) P.phi (run.xTilde s ω))
        (fNat (gradFFull P) P.phi 0)]
    calc run.tol s k ω
        ≤ δ s * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖ := htol s k ω
      _ ≤ |δ s| * ‖fNat (gradFFull P) P.phi (run.xTilde s ω)‖ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |δ s| * (‖fNat (gradFFull P) P.phi 0‖ + (2 + lBar P MA) * ‖run.xTilde s ω‖) :=
          mul_le_mul_of_nonneg_left hfn (abs_nonneg _)
      _ = |δ s| * ‖fNat (gradFFull P) P.phi 0‖ +
            |δ s| * (2 + lBar P MA) * ‖run.xTilde s ω‖ := by ring
  have hboth : ∀ s, MemLp (run.xTilde s) 2 μ ∧ ∀ k, MemLp (run.tol s k) 2 μ := by
    intro s
    induction s with
    | zero =>
      have hx0 : MemLp (run.xTilde 0) 2 μ := by
        have heq : run.xTilde 0 = fun _ ↦ run.x0 := funext run.xTilde_zero
        rw [heq]; exact memLp_const run.x0
      exact ⟨hx0, htol_of_xTilde 0 hx0⟩
    | succ s ih =>
      have hs1 := (epoch_memLp_of_xTilde run s ih.1 ih.2).2
      exact ⟨hs1, htol_of_xTilde (s + 1) hs1⟩
  exact run.memLp_of_tol_memLp fun s k ↦ (hboth s).2 k

end SNSPPProcess

end Papers.arxiv_2204_00406
