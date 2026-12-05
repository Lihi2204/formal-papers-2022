module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v1), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.PolyhedralProximal
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2209_10575.LevelSetSmoothness
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.ProximalGradientAlgorithms
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.WeakConvexity

import PaperLib.Analysis.Variational.MoreauDecomposition
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2209_10575.ValueFunction
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Convergence Analysis of Fixed-Stepsize and Backtracking PGD for $\Phi_{\eta,\mu}$

Formalization under standard Lean axioms of Section 6 (`\label{sec:convergence pgd}`,
`FS-Theory.tex:2005–2149`) of Aravkin, Burke, Sholokhov, and Zheng (`arXiv:2209.10575v1`):

- **Stationarity**: `IsPgdStationaryPoint`, `IsRelaxedStationaryPoint`, fixed-point and
  gradient-mapping characterizations, continuity of `TauCeti.proxGradStep` and
  `TauCeti.gradMapping`, and cluster-point stationarity.
- **General Beck (2017) Theorem 10.15**: `beck_thm10_15_fixedStep`, covering objective
  monotonicity, strict descent iff non-stationary, gradient-mapping convergence, $O(1/\sqrt{k+1})$
  rate bound, and cluster-point stationarity.
- **Section 6 localization (`\eqref{eq:hats}`)**: `hatRL2`, `hatUL2`, `inGamma0_hatRL2`,
  `pgdAssumptionB_hatUL2`, `hat_proxGradStep_eq_pgdFixedStep`, and localized convergence
  `convergence_pgdFixedRun_localized`.
- **Main theorem (`thm:convergence`)**: `phiOpt`, `convergence_pgdFixedRun` (`alg:MSR3`), and
  `convergence_pgdBacktrackIter` (`alg:pgd with bt`). See `ConvergenceErrata.lean` for Section 6
  errata counterexamples and a joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator Pointwise RealInnerProductSpace Topology

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Stationarity, Continuity of Proximal Steps, and Cluster Points -/

section Stationarity

/-- Stationary point condition `-g w ∈ ∂ ψ(w)` for a composite objective `f + ψ` on a real
Hilbert space (`AB17`, Theorem 10.15). -/
def IsPgdStationaryPoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → H) (ψ : H → EReal) (w : H) : Prop :=
  -g w ∈ TauCeti.subdifferential (innerₗ H) ψ w

/-- Definitional unfolding of `IsPgdStationaryPoint`. -/
theorem isPgdStationaryPoint_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : H → H) (ψ : H → EReal) (w : H) :
    IsPgdStationaryPoint g ψ w = (-g w ∈ TauCeti.subdifferential (innerₗ H) ψ w) := by rfl

/-- Fixed-point characterization of `IsPgdStationaryPoint` (`proxGradStep g ψ α w = w`). -/
theorem isPgdStationaryPoint_iff_proxGradStep_eq_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {ψ : H → EReal}
    (hr : TauCeti.InGamma0 ψ) {α : NNReal} (hα : 0 < α) (w : H) :
    IsPgdStationaryPoint g ψ w ↔ TauCeti.proxGradStep g ψ α w = w := by
  rw [isPgdStationaryPoint_def]
  exact (TauCeti.proxGradStep_eq_self_iff_neg_mem_subdifferential g hr.isProper
    hr.lowerSemicontinuous hr.convex_epigraph hα w).symm

/-- Gradient-mapping characterization of `IsPgdStationaryPoint` (`gradMapping g ψ α w = 0`). -/
theorem isPgdStationaryPoint_iff_gradMapping_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (g : H → H) {ψ : H → EReal}
    (hr : TauCeti.InGamma0 ψ) {α : NNReal} (hα : 0 < α) (w : H) :
    IsPgdStationaryPoint g ψ w ↔ TauCeti.gradMapping g ψ α w = 0 :=
  (isPgdStationaryPoint_iff_proxGradStep_eq_self g hr hα w).trans
    (TauCeti.proxGradStep_eq_self_iff_gradMapping_eq_zero g ψ hα w)

/-- Stationary points are fixed points of `TauCeti.proxGradIter`. -/
theorem proxGradIter_eq_self_of_stationary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → H} {ψ : H → EReal}
    (hr : TauCeti.InGamma0 ψ) {α : NNReal} (hα : 0 < α) {w : H}
    (hw : IsPgdStationaryPoint g ψ w) (k : ℕ) :
    TauCeti.proxGradIter g ψ α w k = w := by
  induction k with
  | zero => exact TauCeti.proxGradIter_zero g ψ α w
  | succ m ih =>
    rw [TauCeti.proxGradIter_succ, ih]
    exact (isPgdStationaryPoint_iff_proxGradStep_eq_self g hr hα w).mp hw

/-- Continuity of `TauCeti.proxGradStep g ψ α` when `ψ ∈ Γ₀`, `0 < α`, and `g` is continuous. -/
theorem continuous_proxGradStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → H} {ψ : H → EReal} (hr : TauCeti.InGamma0 ψ) {α : NNReal}
    (hα : 0 < α) (hg : Continuous g) : Continuous (TauCeti.proxGradStep g ψ α) := by
  have heq : TauCeti.proxGradStep g ψ α =
      fun x ↦ TauCeti.proximalMap ψ α (x - (α : ℝ) • g x) := by
    ext x; exact TauCeti.proxGradStep_def g ψ α x
  have hprox : Continuous (TauCeti.proximalMap ψ α) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy ↦ ?_⟩
    have hlip := TauCeti.lipschitzWith_proximalMap hr.isProper hr.convex_epigraph
      hr.lowerSemicontinuous hα
    exact (hlip.dist_le_mul y x |>.trans_eq (by simp)).trans_lt hy
  rw [heq]
  exact hprox.comp (continuous_id.sub (hg.const_smul (α : ℝ)))

/-- Continuity of `TauCeti.gradMapping g ψ α` when `ψ ∈ Γ₀`, `0 < α`, and `g` is continuous. -/
theorem continuous_gradMapping {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {g : H → H} {ψ : H → EReal} (hr : TauCeti.InGamma0 ψ) {α : NNReal}
    (hα : 0 < α) (hg : Continuous g) : Continuous (TauCeti.gradMapping g ψ α) := by
  have heq : TauCeti.gradMapping g ψ α =
      fun x ↦ (α : ℝ)⁻¹ • (x - TauCeti.proxGradStep g ψ α x) := by
    ext x; exact TauCeti.gradMapping_of_pos g ψ hα x
  rw [heq]
  exact (continuous_id.sub (continuous_proxGradStep hr hα hg)).const_smul (α : ℝ)⁻¹

/-- Every cluster point of a sequence along which `gradMapping g ψ α (w k) → 0` is a stationary
point. -/
theorem isPgdStationaryPoint_of_mapClusterPt {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {g : H → H} {ψ : H → EReal}
    (hr : TauCeti.InGamma0 ψ) {α : NNReal} (hα : 0 < α) (hg : Continuous g) {wSeq : ℕ → H}
    (hG : Tendsto (fun k ↦ TauCeti.gradMapping g ψ α (wSeq k)) atTop (𝓝 0)) {wStar : H}
    (hcp : MapClusterPt wStar atTop wSeq) : IsPgdStationaryPoint g ψ wStar := by
  rw [isPgdStationaryPoint_iff_gradMapping_eq_zero g hr hα]
  have hcp' : MapClusterPt (TauCeti.gradMapping g ψ α wStar) atTop
      (fun k ↦ TauCeti.gradMapping g ψ α (wSeq k)) :=
    mapClusterPt_comp.mpr ((continuous_gradMapping hr hα hg).continuousAt.mapClusterPt
      (mapClusterPt_def.mp hcp))
  have hcl : ClusterPt (TauCeti.gradMapping g ψ α wStar) (𝓝 0) :=
    (mapClusterPt_def.mp hcp').mono hG
  exact eq_of_nhds_neBot hcl.neBot

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Stationary point of the relaxed variable selection problem `\eqref{eq:relax3}`:
`-\nabla u_{\eta,\mu}(w) \in \partial \widetilde{R}(w)`. -/
def IsRelaxedStationaryPoint (R : Euc p × Euc q → EReal) (η μ : ℝ)
    (w : Euc p × Euc q) : Prop :=
  IsPgdStationaryPoint (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) (WithLp.toLp 2 w)

/-- Definitional unfolding of `IsRelaxedStationaryPoint`. -/
theorem isRelaxedStationaryPoint_def (R : Euc p × Euc q → EReal) (η μ : ℝ)
    (w : Euc p × Euc q) :
    IsRelaxedStationaryPoint n X Z Y Λ R η μ w =
      IsPgdStationaryPoint (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) (WithLp.toLp 2 w) := by
  rfl

/-- Fixed-point characterization of `IsRelaxedStationaryPoint` (`pgdFixedStep ... α w = w`). -/
theorem isRelaxedStationaryPoint_iff_pgdFixedStep_eq_self {R : Euc p × Euc q → EReal}
    (η μ : ℝ) (hr : TauCeti.InGamma0 (tildeRL2 R)) {α : NNReal} (hα : 0 < α)
    (w : WithLp 2 (Euc p × Euc q)) :
    IsRelaxedStationaryPoint n X Z Y Λ R η μ w.ofLp ↔
      pgdFixedStep n X Z Y Λ R η μ α w = w := by
  rw [isRelaxedStationaryPoint_def, pgdFixedStep_def, WithLp.toLp_ofLp]
  exact isPgdStationaryPoint_iff_proxGradStep_eq_self _ hr hα w

/-- Gradient-mapping characterization of `IsRelaxedStationaryPoint`. -/
theorem isRelaxedStationaryPoint_iff_pgdGradMapping_eq_zero {R : Euc p × Euc q → EReal}
    (η μ : ℝ) (hr : TauCeti.InGamma0 (tildeRL2 R)) {α : NNReal} (hα : 0 < α)
    (w : WithLp 2 (Euc p × Euc q)) :
    IsRelaxedStationaryPoint n X Z Y Λ R η μ w.ofLp ↔
      pgdGradMapping n X Z Y Λ R η μ α w = 0 := by
  rw [isRelaxedStationaryPoint_def, pgdGradMapping_def, WithLp.toLp_ofLp]
  exact isPgdStationaryPoint_iff_gradMapping_eq_zero _ hr hα w

/-- Continuity of `relaxedGradL2 n X Z Y Λ η μ` when `η > weakConvexityBarEta` and `0 ≤ μ`. -/
theorem continuous_relaxedGradL2 (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ) :
    Continuous (relaxedGradL2 n X Z Y Λ η μ) := by
  have heq : relaxedGradL2 n X Z Y Λ η μ =
      fun w ↦ η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)) := by
    ext w; exact relaxedGradL2_def n X Z Y Λ η μ w
  rw [heq]
  have hS : Continuous fun w : WithLp 2 (Euc p × Euc q) ↦
      WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp) :=
    (lipschitzWith_relaxedSolMap n X Z Y Λ hΛ hη hμ).continuous
  exact (continuous_id.sub hS).const_smul η

end

end Stationarity

/-! ### General Beck (2017) Theorem 10.15 Convergence -/

section BeckTheorem1015

private lemma telescoping_descent_rate_and_tendsto_zero {φ a : ℕ → ℝ} {φOpt M : ℝ}
    (hM : 0 < M) (hnn : ∀ k, 0 ≤ a k) (hlb : ∀ k, φOpt ≤ φ k)
    (hdesc : ∀ k, φ (k + 1) + M * (a k) ^ 2 ≤ φ k) :
    Antitone φ ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩ a ≤
        Real.sqrt (φ 0 - φOpt) / Real.sqrt (M * ((k : ℝ) + 1)) := by
  have hant : Antitone φ := antitone_nat_of_succ_le fun k ↦ by
    have hnonneg : 0 ≤ M * (a k) ^ 2 := mul_nonneg hM.le (sq_nonneg _)
    linarith [hdesc k]
  have hsum : ∀ k : ℕ, ∑ i ∈ Finset.range k, M * (a i) ^ 2 ≤ φ 0 - φ k := by
    intro k; induction k with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ]; linarith [hdesc m]
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ ∑ i ∈ Finset.range k, M * (a i) ^ 2) :=
    ⟨φ 0 - φOpt, by rintro _ ⟨k, rfl⟩; linarith [hsum k, hlb k]⟩
  have hmono : Monotone fun k : ℕ ↦ ∑ i ∈ Finset.range k, M * (a i) ^ 2 :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [Finset.sum_range_succ]; linarith [mul_nonneg hM.le (sq_nonneg (a k))]
  let s : ℕ → ℝ := fun k ↦ ∑ i ∈ Finset.range k, M * (a i) ^ 2
  have hlim_s : Tendsto s atTop (𝓝 (⨆ k, s k)) := tendsto_atTop_ciSup hmono hbdd
  have hlim_succ : Tendsto (fun k ↦ s (k + 1)) atTop (𝓝 (⨆ k, s k)) :=
    hlim_s.comp (tendsto_add_atTop_nat 1)
  have hlim_mul : Tendsto (fun k ↦ M * (a k) ^ 2) atTop (𝓝 0) := by
    have heq : (fun k ↦ M * (a k) ^ 2) = fun k ↦ s (k + 1) - s k := by
      ext k; simp only [s, Finset.sum_range_succ, add_sub_cancel_left]
    rw [heq]
    simpa only [sub_self] using hlim_succ.sub hlim_s
  have hlim_sq : Tendsto (fun k ↦ (a k) ^ 2) atTop (𝓝 0) := by
    simpa only [inv_mul_cancel_left₀ hM.ne', mul_zero] using hlim_mul.const_mul M⁻¹
  have hlim_a : Tendsto a atTop (𝓝 0) := by
    have heq : a = fun k ↦ Real.sqrt ((a k) ^ 2) := by
      ext k; exact (Real.sqrt_sq (hnn k)).symm
    rw [heq]
    simpa only [Real.sqrt_zero] using hlim_sq.sqrt
  refine ⟨hant, hlim_a, fun k ↦ ?_⟩
  let m := (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩ a
  have hm_nn : 0 ≤ m := (Finset.le_inf' _ _ fun i _ ↦ hnn i)
  have hm_sq : ∀ i ∈ Finset.range (k + 1), M * m ^ 2 ≤ M * (a i) ^ 2 := fun i hi ↦
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hm_nn (Finset.inf'_le a hi) 2) hM.le
  have hcard : ((k : ℝ) + 1) * (M * m ^ 2) =
      ∑ _i ∈ Finset.range (k + 1), M * m ^ 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hle_diff : ((k : ℝ) + 1) * (M * m ^ 2) ≤ φ 0 - φOpt := by
    calc ((k : ℝ) + 1) * (M * m ^ 2)
        = ∑ _i ∈ Finset.range (k + 1), M * m ^ 2 := hcard
      _ ≤ ∑ i ∈ Finset.range (k + 1), M * (a i) ^ 2 := Finset.sum_le_sum hm_sq
      _ ≤ φ 0 - φ (k + 1) := hsum (k + 1)
      _ ≤ φ 0 - φOpt := by linarith [hlb (k + 1)]
  have hpos_den : 0 < M * ((k : ℝ) + 1) := by positivity
  have hdiv : m ^ 2 ≤ (φ 0 - φOpt) / (M * ((k : ℝ) + 1)) := by
    rw [le_div_iff₀ hpos_den]; linarith [hle_diff]
  have hsqrt := Real.le_sqrt_of_sq_le hdiv
  rwa [Real.sqrt_div (sub_nonneg.mpr (hlb 0))] at hsqrt

/-- Beck (2017) Theorem 10.15 for fixed-stepsize proximal gradient descent on a general Hilbert
space `H` under smoothness `L > 0` and `0 < α < 2 / L`. -/
theorem beck_thm10_15_fixedStep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {g : H → H} {ψ : H → EReal}
    (hr : TauCeti.InGamma0 ψ) (hg : Continuous g) {L : ℝ} (hL : 0 < L)
    (hsmooth : ∀ x y : H, f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {α : NNReal} (hα : 0 < α) (hαL : (α : ℝ) < 2 / L)
    (hC : PgdAssumptionC (TauCeti.erealCompositeObj f ψ)) {w₀ : H} (hw₀ : ψ w₀ ≠ ⊤) :
    let w := TauCeti.proxGradIter g ψ α w₀
    let Φ := TauCeti.erealCompositeObj f ψ
    let ΦOpt := sInf (Set.range Φ)
    let M := (α : ℝ) * (1 - (α : ℝ) * L / 2)
    Antitone (fun k ↦ Φ (w k)) ∧
      (∀ k, Φ (w (k + 1)) < Φ (w k) ↔ ¬ IsPgdStationaryPoint g ψ (w k)) ∧
      Tendsto (fun k ↦ TauCeti.gradMapping g ψ α (w k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 0) ∧
      (∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
          (fun i ↦ ‖TauCeti.gradMapping g ψ α (w i)‖) ≤
        Real.sqrt ((Φ w₀).toReal - ΦOpt.toReal) / Real.sqrt (M * ((k : ℝ) + 1))) ∧
      (∀ wStar : H, MapClusterPt wStar atTop w → IsPgdStationaryPoint g ψ wStar) := by
  intro w Φ ΦOpt M
  rw [pgdAssumptionC_def] at hC
  obtain ⟨wStar, hwStar_min, hwStar_bot, hwStar_top⟩ := hC
  have hw_top : ∀ k, ψ (w k) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => simpa [w, TauCeti.proxGradIter_zero] using hw₀
    | succ m =>
      exact TauCeti.apply_proxGradIter_ne_top g hr.isProper hr.lowerSemicontinuous
        hr.convex_epigraph hα w₀ (Nat.succ_pos m)
  have hΦ_coe : ∀ k, Φ (w k) = ((TauCeti.compositeObj f ψ (w k) : ℝ) : EReal) := fun k ↦
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hr.isProper.ne_bot _) (hw_top k)
  have hΦ_toReal : ∀ k, (Φ (w k)).toReal = TauCeti.compositeObj f ψ (w k) := fun k ↦ by
    rw [hΦ_coe k, EReal.toReal_coe]
  have hΦOpt_eq : ΦOpt = Φ wStar :=
    le_antisymm (sInf_le ⟨wStar, rfl⟩)
      (le_sInf (by rintro _ ⟨x, rfl⟩; exact hwStar_min (mem_univ x)))
  have hΦOpt_le : ∀ k, ΦOpt.toReal ≤ (Φ (w k)).toReal := fun k ↦ by
    have hmin : Φ wStar ≤ Φ (w k) := hwStar_min (mem_univ _)
    have hk : ((Φ (w k)).toReal : EReal) = Φ (w k) := by rw [hΦ_toReal k, ← hΦ_coe k]
    rw [← EReal.coe_le_coe_iff, hΦOpt_eq, EReal.coe_toReal hwStar_top hwStar_bot, hk]
    exact hmin
  have hM_pos : 0 < M :=
    mul_pos (NNReal.coe_pos.mpr hα) (by linarith [(lt_div_iff₀ hL).mp hαL])
  have hdesc_real : ∀ k, (Φ (w (k + 1))).toReal + M * ‖TauCeti.gradMapping g ψ α (w k)‖ ^ 2 ≤
      (Φ (w k)).toReal := fun k ↦ by
    rw [hΦ_toReal (k + 1), hΦ_toReal k]
    have hstep := TauCeti.compositeObj_proxGradStep_le hr.isProper hr.lowerSemicontinuous
      hr.convex_epigraph hα hsmooth (hw_top k)
    dsimp only [w, M]
    rw [TauCeti.proxGradIter_succ]
    linarith [hstep]
  obtain ⟨hant_real, hlim_norm, hrate⟩ := telescoping_descent_rate_and_tendsto_zero hM_pos
    (fun k ↦ norm_nonneg _) hΦOpt_le hdesc_real
  have hant : Antitone (fun k ↦ Φ (w k)) := fun i j hij ↦ by
    change Φ (w j) ≤ Φ (w i)
    rw [hΦ_coe i, hΦ_coe j, EReal.coe_le_coe_iff, ← hΦ_toReal i, ← hΦ_toReal j]
    exact hant_real hij
  have hstrict : ∀ k, Φ (w (k + 1)) < Φ (w k) ↔ ¬ IsPgdStationaryPoint g ψ (w k) := fun k ↦ by
    constructor
    · intro hlt hstat
      have heq : w (k + 1) = w k := by
        dsimp only [w]
        rw [TauCeti.proxGradIter_succ]
        exact (isPgdStationaryPoint_iff_proxGradStep_eq_self g hr hα (w k)).mp hstat
      rw [heq] at hlt
      exact lt_irrefl _ hlt
    · intro hnot
      have hne : TauCeti.gradMapping g ψ α (w k) ≠ 0 := by
        intro hz
        exact hnot ((isPgdStationaryPoint_iff_gradMapping_eq_zero g hr hα (w k)).mpr hz)
      have hpos : 0 < M * ‖TauCeti.gradMapping g ψ α (w k)‖ ^ 2 :=
        mul_pos hM_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
      rw [hΦ_coe (k + 1), hΦ_coe k, EReal.coe_lt_coe_iff, ← hΦ_toReal (k + 1), ← hΦ_toReal k]
      linarith [hdesc_real k]
  have hlim_G : Tendsto (fun k ↦ TauCeti.gradMapping g ψ α (w k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm
  have hlim_step : Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have heq : (fun k ↦ ‖w (k + 1) - w k‖) =
        fun k ↦ (α : ℝ) * ‖TauCeti.gradMapping g ψ α (w k)‖ := by
      ext k
      dsimp only [w]
      rw [TauCeti.proxGradIter_succ]
      exact TauCeti.norm_proxGradStep_sub_eq g ψ hα (w k)
    rw [heq]
    simpa only [mul_zero] using hlim_norm.const_mul (α : ℝ)
  refine ⟨hant, hstrict, hlim_G, hlim_step, ?_, fun wS hcp ↦
    isPgdStationaryPoint_of_mapClusterPt hr hα hg hlim_G hcp⟩
  intro k
  simpa only [w, TauCeti.proxGradIter_zero] using hrate k

end BeckTheorem1015

/-! ### Section 6 Localization Equivalence (`\eqref{eq:hats}`) -/

section LocalizationEquivalence

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Hilbert-product pullback of `hatR` onto `WithLp 2 (Euc p × Euc q)`. -/
noncomputable def hatRL2 (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q) (ζ ωBar : ℝ)
    (w : WithLp 2 (Euc p × Euc q)) : EReal :=
  hatR n X Z Y Λ R η μ γmax ζ ωBar w.ofLp

/-- Definitional unfolding of `hatRL2`. -/
theorem hatRL2_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q) (ζ ωBar : ℝ)
    (w : WithLp 2 (Euc p × Euc q)) :
    hatRL2 n X Z Y Λ R η μ γmax ζ ωBar w =
      hatR n X Z Y Λ R η μ γmax ζ ωBar w.ofLp := by rfl

/-- Hilbert-product pullback of `hatU` onto `WithLp 2 (Euc p × Euc q)`. -/
noncomputable def hatUL2 (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ωBar εBar : ℝ) (w : WithLp 2 (Euc p × Euc q)) : EReal :=
  hatU n X Z Y Λ R η μ γmax ζ ωBar εBar w.ofLp

/-- Definitional unfolding of `hatUL2`. -/
theorem hatUL2_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ωBar εBar : ℝ) (w : WithLp 2 (Euc p × Euc q)) :
    hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar w =
      hatU n X Z Y Λ R η μ γmax ζ ωBar εBar w.ofLp := by rfl

/-- Membership of `hatRL2` in `Γ₀` (`TauCeti.InGamma0`) whenever
`valueBoundSublevel` is nonempty (`FS-Theory.tex:2067`). -/
theorem inGamma0_hatRL2 {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (η μ : ℝ) (γmax : Euc q) (ζ ωBar : ℝ)
    (hV : (valueBoundSublevel n X Z Y Λ R η μ γmax ζ).Nonempty) :
    TauCeti.InGamma0 (hatRL2 n X Z Y Λ R η μ γmax ζ ωBar) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  let D := localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar 0
  have hD_cl : IsClosed D := by
    dsimp [D]; rw [localizedDomainDfr_def, smoothedSublevelHull_def]; exact isClosed_closure
  have hD_conv : Convex ℝ D := by
    dsimp [D]; rw [localizedDomainDfr_def]; exact convex_smoothedSublevelHull n X Z Y Λ R η μ _ _ _
  have hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤ := by
    obtain ⟨w₀, hw₀⟩ := hV
    rw [mem_valueBoundSublevel_iff] at hw₀
    have hw₀_top : R w₀ ≠ ⊤ := fun htop ↦ EReal.coe_ne_top ζ (top_le_iff.mp <| by
      have h := hw₀.1
      rw [htop, EReal.coe_add_top, EReal.top_add_of_ne_bot
        (VariationalAnalysis.charIndicator_ne_bot _ _)] at h
      exact h)
    have hw₀_cone : w₀ ∈ nonnegCone p q := by
      by_contra hnot
      exact EReal.coe_ne_top ζ (top_le_iff.mp <| by
        have h := hw₀.1
        rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot
          (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot w₀⟩)] at h
        exact h)
    exact ⟨w₀, hw₀_cone, hw₀_top⟩
  have htr : TauCeti.InGamma0 (tildeRL2 R) := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
  have hlsc_D : LowerSemicontinuous (VariationalAnalysis.charIndicator D) :=
    VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hD_cl
  have hbot : ∀ w, hatRL2 n X Z Y Λ R η μ γmax ζ ωBar w ≠ ⊥ := fun w ↦ by
    rw [hatRL2_def, hatR_def]
    exact EReal.add_ne_bot_iff.mpr ⟨tildeR_ne_bot hR_bot _,
      VariationalAnalysis.charIndicator_ne_bot _ _⟩
  obtain ⟨w₀, hw₀⟩ := hV
  have hw₀_D : w₀ ∈ D := by
    dsimp [D]; rw [localizedDomainDfr_def, add_zero, add_zero, smoothedSublevelHull_def]
    refine subset_closure (subset_convexHull ℝ _ ⟨w₀, ?_, 0,
      ⟨0, (mem_unitClosedBallProd_iff 0).mpr (by simp), smul_zero ωBar⟩, add_zero w₀⟩)
    simpa using hw₀
  have hw₀_top : tildeR R w₀ ≠ ⊤ := by
    rw [mem_valueBoundSublevel_iff] at hw₀
    intro htop
    exact EReal.coe_ne_top ζ (top_le_iff.mp <| by
      have h := hw₀.1
      rw [add_assoc, ← tildeR_def, htop, EReal.coe_add_top] at h
      exact h)
  have hne_top : ∃ w, hatRL2 n X Z Y Λ R η μ γmax ζ ωBar w ≠ ⊤ := by
    refine ⟨e.symm w₀, ?_⟩
    rw [hatRL2_def, hatR_def, show (e.symm w₀).ofLp = w₀ from rfl,
      VariationalAnalysis.charIndicator_of_mem hw₀_D, add_zero]
    exact hw₀_top
  have hlsc : LowerSemicontinuous (hatRL2 n X Z Y Λ R η μ γmax ζ ωBar) := by
    have heq : hatRL2 n X Z Y Λ R η μ γmax ζ ωBar =
        fun w ↦ tildeRL2 R w + VariationalAnalysis.charIndicator D w.ofLp := by
      ext w; rw [hatRL2_def, hatR_def, tildeRL2_def]
    rw [heq]
    exact htr.lowerSemicontinuous.add' (hlsc_D.comp e.continuous) fun w ↦
      EReal.continuousAt_add (.inr (VariationalAnalysis.charIndicator_ne_bot _ _))
        (.inl (htr.isProper.ne_bot w))
  have hconv : Convex ℝ
      {z : WithLp 2 (Euc p × Euc q) × ℝ | hatRL2 n X Z Y Λ R η μ γmax ζ ωBar z.1 ≤ z.2} := by
    have hsub : {z : WithLp 2 (Euc p × Euc q) × ℝ |
          hatRL2 n X Z Y Λ R η μ γmax ζ ωBar z.1 ≤ z.2} =
        {z : WithLp 2 (Euc p × Euc q) × ℝ | tildeRL2 R z.1 ≤ z.2} ∩
          ((fun z : WithLp 2 (Euc p × Euc q) × ℝ ↦ z.1.ofLp) ⁻¹' D) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, hatRL2_def, hatR_def,
        tildeRL2_def]
      constructor
      · intro hz
        have hzD : z.1.ofLp ∈ D := by
          by_contra hnot
          exact EReal.coe_ne_top z.2 (top_le_iff.mp <| by
            rw [VariationalAnalysis.charIndicator_of_notMem hnot,
              EReal.add_top_of_ne_bot (tildeR_ne_bot hR_bot _)] at hz
            exact hz)
        rw [VariationalAnalysis.charIndicator_of_mem hzD, add_zero] at hz
        exact ⟨hz, hzD⟩
      · intro ⟨hz, hzD⟩
        rw [VariationalAnalysis.charIndicator_of_mem hzD, add_zero]
        exact hz
    rw [hsub]
    exact htr.convex_epigraph.inter (hD_conv.linear_preimage
      (e.toLinearMap.comp (LinearMap.fst ℝ _ ℝ)))
  rw [TauCeti.inGamma0_iff, TauCeti.isProper_iff]
  exact ⟨⟨hbot, hne_top⟩, hconv, hlsc⟩

/-- Verification of `PgdAssumptionB` for the localized smooth term `hatUL2` on
`WithLp 2 (Euc p × Euc q)` (`FS-Theory.tex:2067–2076`). -/
theorem pgdAssumptionB_hatUL2 (hΛ : ∀ i, (Λ i).PosDef)
    {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (γmax : Euc q) (ζ : ℝ) {ωBar εBar : ℝ} (hωBar : 0 ≤ ωBar) (hεBar : 0 < εBar)
    (hV : (valueBoundSublevel n X Z Y Λ R η μ γmax ζ).Nonempty) :
    PgdAssumptionB (hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar) (relaxedGradL2 n X Z Y Λ η μ)
      (hatRL2 n X Z Y Λ R η μ γmax ζ ωBar)
      (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  let D := localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar εBar
  have hD_cl : IsClosed D := by
    dsimp [D]; rw [localizedDomainDfr_def, smoothedSublevelHull_def]; exact isClosed_closure
  have hD_conv : Convex ℝ D := by
    dsimp [D]; rw [localizedDomainDfr_def]; exact convex_smoothedSublevelHull n X Z Y Λ R η μ _ _ _
  have hdom : {w : WithLp 2 (Euc p × Euc q) |
      hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar w ≠ ⊤} = e ⁻¹' D := by
    ext w
    rw [Set.mem_ofPred_eq, hatUL2_def, hatU_def, Set.mem_preimage]
    change (relaxedValueFun n X Z Y Λ η μ w.ofLp : EReal) +
        VariationalAnalysis.charIndicator D w.ofLp ≠ ⊤ ↔ w.ofLp ∈ D
    by_cases hw : w.ofLp ∈ D
    · rw [VariationalAnalysis.charIndicator_of_mem hw, add_zero]
      exact iff_of_true (EReal.coe_ne_top _) hw
    · rw [VariationalAnalysis.charIndicator_of_notMem hw, EReal.coe_add_top]
      exact iff_of_false (by simp) hw
  have hint_eq : interior {w : WithLp 2 (Euc p × Euc q) |
      hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar w ≠ ⊤} = e ⁻¹' interior D := by
    rw [hdom]; exact (e.toHomeomorph.preimage_interior D).symm
  have hprop : TauCeti.IsProper (hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar) := by
    rw [TauCeti.isProper_iff]
    refine ⟨fun w ↦ ?_, ?_⟩
    · rw [hatUL2_def, hatU_def]
      exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _,
        VariationalAnalysis.charIndicator_ne_bot _ _⟩
    · obtain ⟨w₀, hw₀⟩ := hV
      have hmem_D : (e.symm w₀).ofLp ∈ D := by
        dsimp [D]; rw [localizedDomainDfr_def, smoothedSublevelHull_def]
        apply subset_closure; apply subset_convexHull ℝ
        refine ⟨w₀, ?_, 0, ⟨0, (mem_unitClosedBallProd_iff 0).mpr (by simp), smul_zero _⟩,
          add_zero w₀⟩
        rw [mem_valueBoundSublevel_iff] at hw₀ ⊢
        refine ⟨hw₀.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)), fun j ↦ ?_⟩
        change w₀.2 j ≤ γmax j + (εBar • WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)) j
        simp only [PiLp.smul_apply, smul_eq_mul, mul_one]; linarith [hw₀.2 j]
      exact ⟨e.symm w₀, (Set.ext_iff.mp hdom (e.symm w₀)).mpr hmem_D⟩
  have hlsc : LowerSemicontinuous (hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar) := by
    have heq : hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar =
        fun w ↦ (relaxedValueFun n X Z Y Λ η μ w.ofLp : EReal) +
          VariationalAnalysis.charIndicator D w.ofLp := by
      ext w; rw [hatUL2_def, hatU_def]
    rw [heq]
    exact ((continuous_coe_real_ereal.comp
      ((continuous_relaxedValueFun n X Z Y Λ hΛ hη hμ).comp e.continuous)).lowerSemicontinuous).add'
      ((VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hD_cl).comp e.continuous)
      fun _ ↦ EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  have hdom_conv : Convex ℝ {w : WithLp 2 (Euc p × Euc q) |
      hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar w ≠ ⊤} := by
    rw [hdom]; exact hD_conv.linear_preimage e.toLinearMap
  have hsub_int : {w : WithLp 2 (Euc p × Euc q) |
      hatRL2 n X Z Y Λ R η μ γmax ζ ωBar w ≠ ⊤} ⊆
      interior {w : WithLp 2 (Euc p × Euc q) |
        hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar w ≠ ⊤} := by
    rw [hint_eq]
    intro w hw
    have hw' : hatR n X Z Y Λ R η μ γmax ζ ωBar w.ofLp ≠ ⊤ := hw
    exact dom_hatR_subset_interior_Dfr n X Z Y Λ hR_bot η μ γmax ζ hωBar hεBar hw'
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hsub_pos : 0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) :=
    sub_pos.mpr hη
  rw [pgdAssumptionB_def]
  refine ⟨hprop, hlsc, hdom_conv, hsub_int, by positivity, fun w hw ↦ ?_, fun x _ y _ ↦ ?_⟩
  · rw [hint_eq] at hw
    have hwD : w.ofLp ∈ interior D := hw
    have hnot_top : hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar w ≠ ⊤ :=
      (Set.ext_iff.mp hdom w).mpr (interior_subset (s := D) hwD)
    have hnot_bot := hprop.ne_bot w
    have hev : (fun u : WithLp 2 (Euc p × Euc q) ↦
          (hatUL2 n X Z Y Λ R η μ γmax ζ ωBar εBar u).toReal) =ᶠ[𝓝 w]
        fun u ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp := by
      have hnhds := (e.continuous.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hwD))
      filter_upwards [hnhds] with u hu
      have huD : u.ofLp ∈ D := interior_subset hu
      change (hatU n X Z Y Λ R η μ γmax ζ ωBar εBar u.ofLp).toReal = _
      rw [hatU_def, VariationalAnalysis.charIndicator_of_mem huD, add_zero, EReal.toReal_coe]
    refine ⟨hnot_bot, hnot_top, ?_⟩
    have hgrad := ((hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).congr_of_eventuallyEq
      hev).hasFDerivAt
    exact hgrad.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, relaxedGradL2_def])
  · rw [← relaxedGradL2_eq_gradient n X Z Y Λ hΛ hη hμ,
      ← relaxedGradL2_eq_gradient n X Z Y Λ hΛ hη hμ]
    exact norm_gradient_relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ x y

/-- Exact step equivalence between the localized (`hatR`) and unlocalized (`tildeRL2`) proximal
gradient steps whenever the next step lies in `localizedDomainDfr ... ωBar 0`
(`FS-Theory.tex:2060–2066`). -/
theorem hat_proxGradStep_eq_pgdFixedStep {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (η μ : ℝ) (γmax : Euc q) (ζ ωBar : ℝ)
    (hV : (valueBoundSublevel n X Z Y Λ R η μ γmax ζ).Nonempty)
    {t : NNReal} (ht : 0 < t) (w : WithLp 2 (Euc p × Euc q))
    (hp_D : (pgdFixedStep n X Z Y Λ R η μ t w).ofLp ∈
      localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar 0) :
    TauCeti.proxGradStep (relaxedGradL2 n X Z Y Λ η μ)
        (hatRL2 n X Z Y Λ R η μ γmax ζ ωBar) t w =
      pgdFixedStep n X Z Y Λ R η μ t w := by
  have hhat_g0 : TauCeti.InGamma0 (hatRL2 n X Z Y Λ R η μ γmax ζ ωBar) :=
    inGamma0_hatRL2 n X Z Y Λ hR_bot hR_lsc hR_conv η μ γmax ζ ωBar hV
  have hR_dom : ∃ v ∈ nonnegCone p q, R v ≠ ⊤ := by
    obtain ⟨v, hv⟩ := hV; rw [mem_valueBoundSublevel_iff] at hv
    refine ⟨v, ?_, ?_⟩
    · by_contra hnot
      exact EReal.coe_ne_top ζ (top_le_iff.mp <| by
        have h := hv.1
        rw [VariationalAnalysis.charIndicator_of_notMem hnot, EReal.add_top_of_ne_bot
          (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot v⟩)] at h
        exact h)
    · intro htop
      exact EReal.coe_ne_top ζ (top_le_iff.mp <| by
        have h := hv.1
        rw [htop, EReal.coe_add_top, EReal.top_add_of_ne_bot
          (VariationalAnalysis.charIndicator_ne_bot _ _)] at h
        exact h)
  have htilde_g0 : TauCeti.InGamma0 (tildeRL2 R) := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
  let y := w - (t : ℝ) • relaxedGradL2 n X Z Y Λ η μ w
  let p := pgdFixedStep n X Z Y Λ R η μ t w
  have hp_mem : p ∈ TauCeti.moreauYosidaResolvent (tildeRL2 R) t y := by
    dsimp [p, y]; rw [pgdFixedStep_def, TauCeti.proxGradStep_def]
    exact TauCeti.proximalMap_mem_moreauYosidaResolvent htilde_g0.isProper
      htilde_g0.convex_epigraph htilde_g0.lowerSemicontinuous ht y
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff] at hp_mem
  have hp_hat_mem : p ∈ TauCeti.moreauYosidaResolvent
      (hatRL2 n X Z Y Λ R η μ γmax ζ ωBar) t y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    have hp_eq : hatRL2 n X Z Y Λ R η μ γmax ζ ωBar p = tildeRL2 R p := by
      rw [hatRL2_def, hatR_def, VariationalAnalysis.charIndicator_of_mem hp_D, add_zero,
        tildeRL2_def]
    have hz_le : tildeRL2 R z ≤ hatRL2 n X Z Y Λ R η μ γmax ζ ωBar z := by
      rw [hatRL2_def, hatR_def, tildeRL2_def]
      by_cases hz : z.ofLp ∈ localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar 0
      · rw [VariationalAnalysis.charIndicator_of_mem hz, add_zero]
      · rw [VariationalAnalysis.charIndicator_of_notMem hz,
          EReal.add_top_of_ne_bot (tildeR_ne_bot hR_bot _)]
        exact le_top
    exact le_trans (by rw [hp_eq]; exact hp_mem z) (add_le_add hz_le le_rfl)
  rw [TauCeti.proxGradStep_def]
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent hhat_g0.isProper
    hhat_g0.convex_epigraph hhat_g0.lowerSemicontinuous ht).mpr hp_hat_mem).symm

/-- Convergence theorem for fixed-stepsize PGD (`alg:MSR3`) under a global quadratic descent
smoothness hypothesis `hsmooth` with constant `L > 0` (instantiated in `convergence_pgdFixedRun`
using the global smoothness bound on `relaxedValueFun`). -/
theorem convergence_pgdFixedRun_localized (hΛ : ∀ i, (Λ i).PosDef)
    {R : Euc p × Euc q → EReal} {η μ L : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    (hL : 0 < L)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {α : NNReal} (hα : 0 < α) (hαL : (α : ℝ) < 2 / L)
    {w₀ : WithLp 2 (Euc p × Euc q)} (hw₀ : tildeRL2 R w₀ ≠ ⊤) :
    let w := pgdFixedRun n X Z Y Λ R η μ α w₀
    let ΦOpt := sInf (Set.range (PhiL2 n X Z Y Λ R η μ))
    let M := (α : ℝ) * (1 - (α : ℝ) * L / 2)
    Antitone (fun k ↦ PhiL2 n X Z Y Λ R η μ (w k)) ∧
      (∀ k, PhiL2 n X Z Y Λ R η μ (w (k + 1)) < PhiL2 n X Z Y Λ R η μ (w k) ↔
        ¬ IsRelaxedStationaryPoint n X Z Y Λ R η μ (w k).ofLp) ∧
      Tendsto (fun k ↦ pgdGradMapping n X Z Y Λ R η μ α (w k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 0) ∧
      (∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
          (fun i ↦ ‖pgdGradMapping n X Z Y Λ R η μ α (w i)‖) ≤
        Real.sqrt ((PhiL2 n X Z Y Λ R η μ w₀).toReal - ΦOpt.toReal) /
          Real.sqrt (M * ((k : ℝ) + 1))) ∧
      (∀ wStar : WithLp 2 (Euc p × Euc q),
        MapClusterPt wStar atTop w → IsRelaxedStationaryPoint n X Z Y Λ R η μ wStar.ofLp) := by
  have hr := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
  have hC := pgdAssumptionC_PhiL2 n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond hR_dom
  have hg := continuous_relaxedGradL2 n X Z Y Λ hΛ hη hμ
  have heqΦ : PhiL2 n X Z Y Λ R η μ = TauCeti.erealCompositeObj
      (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
      (tildeRL2 R) := by
    ext u; exact PhiL2_def n X Z Y Λ R η μ u
  have heqRun : pgdFixedRun n X Z Y Λ R η μ α w₀ =
      TauCeti.proxGradIter (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) α w₀ := by
    ext k; exact pgdFixedRun_def n X Z Y Λ R η μ α w₀ k
  have heqG : pgdGradMapping n X Z Y Λ R η μ α =
      TauCeti.gradMapping (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) α := by
    ext u; exact pgdGradMapping_def n X Z Y Λ R η μ α u
  rw [heqΦ] at hC
  have hres := beck_thm10_15_fixedStep hr hg hL hsmooth hα hαL hC hw₀
  simpa only [← heqΦ, ← heqRun, ← heqG, isRelaxedStationaryPoint_def, WithLp.toLp_ofLp] using hres

end

end LocalizationEquivalence

/-! ### Main Convergence Theorem (`thm:convergence`) -/

section MainConvergenceTheorem

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Optimal value $\Phi_{\eta,\mu}^{\mathsf{OPT}} := \inf \Phi_{\eta,\mu}$ (`FS-Theory.tex:2133`).
-/
noncomputable def phiOpt (R : Euc p × Euc q → EReal) (η μ : ℝ) : EReal :=
  sInf (Set.range (PhiL2 n X Z Y Λ R η μ))

/-- Definitional unfolding of `phiOpt`. -/
theorem phiOpt_def (R : Euc p × Euc q → EReal) (η μ : ℝ) :
    phiOpt n X Z Y Λ R η μ = sInf (Set.range (PhiL2 n X Z Y Λ R η μ)) := by rfl

/-- `phiOpt` lower bounds every value of `PhiL2`. -/
theorem phiOpt_le (R : Euc p × Euc q → EReal) (η μ : ℝ) (w : WithLp 2 (Euc p × Euc q)) :
    phiOpt n X Z Y Λ R η μ ≤ PhiL2 n X Z Y Λ R η μ w :=
  sInf_le ⟨w, rfl⟩

/-- Under `thm:relaxed existence`, `phiOpt` is finite (`≠ ⊥` and `≠ ⊤`). -/
theorem phiOpt_ne_bot_and_ne_top (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) :
    phiOpt n X Z Y Λ R η μ ≠ ⊥ ∧ phiOpt n X Z Y Λ R η μ ≠ ⊤ := by
  have hC := pgdAssumptionC_PhiL2 n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond hR_dom
  rw [pgdAssumptionC_def] at hC
  obtain ⟨wStar, hwStar_min, hwStar_bot, hwStar_top⟩ := hC
  have heq : phiOpt n X Z Y Λ R η μ = PhiL2 n X Z Y Λ R η μ wStar :=
    le_antisymm (phiOpt_le n X Z Y Λ R η μ wStar)
      (le_sInf (by rintro _ ⟨w, rfl⟩; exact hwStar_min (mem_univ w)))
  rw [heq]; exact ⟨hwStar_bot, hwStar_top⟩

private lemma clusterPoint_in_compact_sublevel {E : Type*} [TopologicalSpace E] {K : Set E}
    (hK : IsCompact K) {u : ℕ → E} (hu : ∀ k, u k ∈ K) :
    ∃ x ∈ K, MapClusterPt x atTop u :=
  hK.exists_mapClusterPt (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall hu))

private lemma isRelaxedStationaryPoint_of_subseq_gradMapping {R : Euc p × Euc q → EReal}
    (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hr : TauCeti.InGamma0 (tildeRL2 R)) {r : NNReal} (hr_pos : 0 < r)
    {seq : ℕ → WithLp 2 (Euc p × Euc q)}
    (hG : Tendsto (fun k ↦ pgdGradMapping n X Z Y Λ R η μ r (seq k)) atTop (𝓝 0))
    {wStar : Euc p × Euc q} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hlim : Tendsto (fun j ↦ (seq (φ j)).ofLp) atTop (𝓝 wStar)) :
    IsRelaxedStationaryPoint n X Z Y Λ R η μ wStar := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  have hlimL2 : Tendsto (fun j ↦ seq (φ j)) atTop (𝓝 (WithLp.toLp 2 wStar)) :=
    (e.symm.continuous.tendsto wStar).comp hlim
  have hcp_comp : MapClusterPt (WithLp.toLp 2 wStar) (Filter.map φ atTop) seq :=
    mapClusterPt_comp.mp hlimL2.mapClusterPt
  have hcp : MapClusterPt (WithLp.toLp 2 wStar) atTop seq :=
    mapClusterPt_def.mpr ((mapClusterPt_def.mp hcp_comp).mono (Filter.map_mono hφ))
  simp only [pgdGradMapping_def] at hG
  have hS := isPgdStationaryPoint_of_mapClusterPt hr hr_pos
    (continuous_relaxedGradL2 n X Z Y Λ hΛ hη hμ) hG hcp
  simpa only [isRelaxedStationaryPoint_def] using hS

/-- **Theorem `thm:convergence` (Fixed-Stepsize `alg:MSR3`)** (`FS-Theory.tex:2082–2138`):
Either `γ^k` exceeds `γmax` in finitely many iterations (`0 < k`) and the algorithm terminates, or
all iterates remain in the compact level set `valueBoundSublevel`, `Phi` is antitone with strict
decrease iff non-stationary, `pgdGradMapping → 0`, step differences vanish, the $O(1/\sqrt{k+1})$
rate bound holds with `phiOpt`, cluster points exist, and every cluster point and subsequential
limit is a stationary point of `\eqref{eq:relax3}`. -/
theorem convergence_pgdFixedRun (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    (γmax : Euc q) {w₀ : WithLp 2 (Euc p × Euc q)} (hw₀ : tildeRL2 R w₀ ≠ ⊤)
    (hw₀_γ : ∀ j, w₀.ofLp.2 j < γmax j) {α : NNReal} (hα : 0 < α)
    (hαL : (α : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ
      (fun i ↦ (hΛ i).isHermitian)))) < 2) :
    let L := η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))
    let M := (α : ℝ) * (1 - (α : ℝ) * L / 2)
    let w := pgdFixedRun n X Z Y Λ R η μ α w₀
    (∃ k : ℕ, 0 < k ∧ ∃ j : Fin q, γmax j < (w k).ofLp.2 j) ∨
      ((∀ k j, (w k).ofLp.2 j ≤ γmax j) ∧
        Antitone (fun k ↦ PhiL2 n X Z Y Λ R η μ (w k)) ∧
        (∀ k, PhiL2 n X Z Y Λ R η μ (w (k + 1)) < PhiL2 n X Z Y Λ R η μ (w k) ↔
          ¬ IsRelaxedStationaryPoint n X Z Y Λ R η μ (w k).ofLp) ∧
        Tendsto (fun k ↦ pgdGradMapping n X Z Y Λ R η μ α (w k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 0) ∧
        (∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
            (fun i ↦ ‖pgdGradMapping n X Z Y Λ R η μ α (w i)‖) ≤
          Real.sqrt ((PhiL2 n X Z Y Λ R η μ w₀).toReal - (phiOpt n X Z Y Λ R η μ).toReal) /
            Real.sqrt (M * ((k : ℝ) + 1))) ∧
        (∀ k, (w k).ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax
          (PhiL2 n X Z Y Λ R η μ w₀).toReal) ∧
        (∃ wStar ∈ valueBoundSublevel n X Z Y Λ R η μ γmax (PhiL2 n X Z Y Λ R η μ w₀).toReal,
          MapClusterPt wStar atTop (fun k ↦ (w k).ofLp)) ∧
        (∀ wStar : Euc p × Euc q, MapClusterPt wStar atTop (fun k ↦ (w k).ofLp) →
          IsRelaxedStationaryPoint n X Z Y Λ R η μ wStar) ∧
        (∀ (wStar : Euc p × Euc q) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
          Tendsto (fun j ↦ (w (φ j)).ofLp) atTop (𝓝 wStar) →
          IsRelaxedStationaryPoint n X Z Y Λ R η μ wStar)) := by
  intro L M w
  by_cases hterm : ∃ k : ℕ, ∃ j : Fin q, γmax j < (w k).ofLp.2 j
  · obtain ⟨k, j, hkj⟩ := hterm
    refine Or.inl ⟨k, ?_, j, hkj⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · exfalso
      rw [show w 0 = w₀ from pgdFixedRun_zero n X Z Y Λ R η μ α w₀] at hkj
      exact (hw₀_γ j).not_gt hkj
    · exact hk_pos
  · right
    have hγ_le : ∀ k j, (w k).ofLp.2 j ≤ γmax j := by
      intro k j; by_contra hlt; exact hterm ⟨k, j, not_le.mp hlt⟩
    have hr := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
    have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
    have hsub_pos : 0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) :=
      sub_pos.mpr hη
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hsmooth := relaxedValueFun_quadratic_descent n X Z Y Λ hΛ hη hμ
    obtain ⟨hant, hstrict, hG, hstep, hrate, hcp⟩ :=
      convergence_pgdFixedRun_localized n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_conv hR_cond hR_dom
        hL_pos hsmooth hα ((lt_div_iff₀ hL_pos).mpr hαL) hw₀
    have hmem : ∀ k, (w k).ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax
        (PhiL2 n X Z Y Λ R η μ w₀).toReal := fun k ↦
      (pgdFixedRun_mem_valueBoundSublevel n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_conv hR_dom hα
        hαL.le γmax hw₀ k (hγ_le k)).2.2
    have hK := isCompact_valueBoundSublevel n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond γmax
      (PhiL2 n X Z Y Λ R η μ w₀).toReal
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
    refine ⟨hγ_le, hant, hstrict, hG, hstep, hrate, hmem,
      clusterPoint_in_compact_sublevel hK hmem, ?_, ?_⟩
    · intro wStar hcp_ofLp
      have hcpL2 : MapClusterPt (WithLp.toLp 2 wStar) atTop w :=
        mapClusterPt_comp.mpr (e.symm.continuous.continuousAt.mapClusterPt
          (mapClusterPt_def.mp hcp_ofLp))
      exact hcp (WithLp.toLp 2 wStar) hcpL2
    · exact fun wStar φ hφ hlim ↦
        isRelaxedStationaryPoint_of_subseq_gradMapping n X Z Y Λ hΛ hη hμ hr hα hG hφ hlim

/-- **Theorem `thm:convergence` (Backtracking `alg:pgd with bt`)** (`FS-Theory.tex:2082–2138`,
with repaired numerator factor $\tau\theta$ in $M_{\mathrm{rep}}$, repaired gradient-mapping
scaling $t_0^{-1}$, and repaired initialization condition $t_0 L \le 2$):
Either `γ^k` exceeds `γmax` in finitely many iterations and the algorithm terminates, or all
iterates `w^k` and `wBar^k` obey `γ ≤ γmax`, iterates remain in `valueBoundSublevel`, `Phi` is
antitone with strict decrease iff non-stationary, `pgdGradMapping` and step differences vanish, the
$O(1/\sqrt{k+1})$ rate bound holds with both `w^0` and `wBar₀`, cluster points exist, and every
cluster point and subsequential limit is stationary. -/
theorem convergence_pgdBacktrackIter (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    {η μ τ θ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    (hτ : τ ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) {t₀ : NNReal} (ht₀ : 0 < t₀)
    (ht₀L : (t₀ : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ
      (fun i ↦ (hΛ i).isHermitian)))) ≤ 2)
    (γmax : Euc q) {wBar₀ : WithLp 2 (Euc p × Euc q)} (hwBar₀ : tildeRL2 R wBar₀ ≠ ⊤)
    (hwBar₀_γ : ∀ j, wBar₀.ofLp.2 j < γmax j) :
    let L := η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))
    let M := 2 * (t₀ : ℝ) * τ * θ * (1 - τ) / max (2 * θ * (1 - τ)) ((t₀ : ℝ) * L)
    let st := pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀
    let w := fun k ↦ (st k).w
    (∃ k : ℕ, ∃ j : Fin q, γmax j < (w k).ofLp.2 j) ∨
      ((∀ k j, (w k).ofLp.2 j ≤ γmax j) ∧
        (∀ k j, (st k).wBar.ofLp.2 j ≤ γmax j) ∧
        Antitone (fun k ↦ PhiL2 n X Z Y Λ R η μ (w k)) ∧
        (∀ k, PhiL2 n X Z Y Λ R η μ (w (k + 1)) < PhiL2 n X Z Y Λ R η μ (w k) ↔
          ¬ IsRelaxedStationaryPoint n X Z Y Λ R η μ (w k).ofLp) ∧
        Tendsto (fun k ↦ pgdGradMapping n X Z Y Λ R η μ t₀ (w k)) atTop (𝓝 0) ∧
        Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 0) ∧
        (∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
            (fun i ↦ ‖pgdGradMapping n X Z Y Λ R η μ t₀ (w i)‖) ≤
          Real.sqrt ((PhiL2 n X Z Y Λ R η μ (w 0)).toReal - (phiOpt n X Z Y Λ R η μ).toReal) /
            Real.sqrt (M * ((k : ℝ) + 1))) ∧
        (∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
            (fun i ↦ ‖pgdGradMapping n X Z Y Λ R η μ t₀ (w i)‖) ≤
          Real.sqrt ((PhiL2 n X Z Y Λ R η μ wBar₀).toReal - (phiOpt n X Z Y Λ R η μ).toReal) /
            Real.sqrt (M * ((k : ℝ) + 1))) ∧
        (∀ k, (w k).ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax
          (PhiL2 n X Z Y Λ R η μ wBar₀).toReal) ∧
        (∃ wStar ∈ valueBoundSublevel n X Z Y Λ R η μ γmax (PhiL2 n X Z Y Λ R η μ wBar₀).toReal,
          MapClusterPt wStar atTop (fun k ↦ (w k).ofLp)) ∧
        (∀ wStar : Euc p × Euc q, MapClusterPt wStar atTop (fun k ↦ (w k).ofLp) →
          IsRelaxedStationaryPoint n X Z Y Λ R η μ wStar) ∧
        (∀ (wStar : Euc p × Euc q) (φ : ℕ → ℕ), Tendsto φ atTop atTop →
          Tendsto (fun j ↦ (w (φ j)).ofLp) atTop (𝓝 wStar) →
          IsRelaxedStationaryPoint n X Z Y Λ R η μ wStar)) := by
  intro L M st w
  by_cases hterm : ∃ k : ℕ, ∃ j : Fin q, γmax j < (w k).ofLp.2 j
  · exact Or.inl hterm
  · right
    have hγ_le : ∀ k j, (w k).ofLp.2 j ≤ γmax j := by
      intro k j; by_contra hlt; exact hterm ⟨k, j, not_le.mp hlt⟩
    have hwBar_γ_le : ∀ k j, (st k).wBar.ofLp.2 j ≤ γmax j := fun k j ↦ by
      cases k with
      | zero =>
        change ((pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ 0).wBar).ofLp.2 j ≤ γmax j
        rw [pgdBacktrackIter_zero, pgdBacktrackInit_def]
        exact (hwBar₀_γ j).le
      | succ m =>
        change ((pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ wBar₀ (m + 1)).wBar).ofLp.2 j ≤ γmax j
        rw [pgdBacktrackIter_succ, pgdBacktrackNextState_def]
        exact hγ_le m j
    have hr := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
    have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
    have hsub_pos : 0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) :=
      sub_pos.mpr hη
    have hL_pos : 0 < L := by dsimp [L]; positivity
    have hsmooth := relaxedValueFun_quadratic_descent n X Z Y Λ hΛ hη hμ
    have hw_top : ∀ k, tildeRL2 R (w k) ≠ ⊤ := fun k ↦
      (pgdBacktrackIter_mem_valueBoundSublevel n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_conv hR_dom
        hτ hθ ht₀ ht₀L γmax hwBar₀ k (hγ_le k)).1
    have hΦ_coe : ∀ k, PhiL2 n X Z Y Λ R η μ (w k) =
        ((TauCeti.compositeObj (fun u ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
          (tildeRL2 R) (w k) : ℝ) : EReal) := fun k ↦ by
      rw [PhiL2_def]; exact TauCeti.erealCompositeObj_eq_coe_compositeObj (hr.isProper.ne_bot _)
        (hw_top k)
    have hΦ_toReal : ∀ k, (PhiL2 n X Z Y Λ R η μ (w k)).toReal =
        TauCeti.compositeObj (fun u ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
          (tildeRL2 R) (w k) := fun k ↦ by rw [hΦ_coe k, EReal.toReal_coe]
    have hw_succ : ∀ k, w (k + 1) = pgdBacktrackStep n X Z Y Λ R η μ τ θ t₀ (w k) := fun k ↦ by
      dsimp only [w, st]
      rw [pgdBacktrackIter_succ, pgdBacktrackNextState_def, pgdBacktrackStep_def]
    have hM_pos : 0 < M := by
      dsimp [M]; have h1 : 0 < (t₀ : ℝ) := NNReal.coe_pos.mpr ht₀
      have h2 := hτ.1; have h3 := hθ.1; have h4 := sub_pos.mpr hτ.2
      have hden : 0 < max (2 * θ * (1 - τ)) ((t₀ : ℝ) * L) := lt_max_of_lt_left (by positivity)
      positivity
    have hdesc_real : ∀ k, (PhiL2 n X Z Y Λ R η μ (w (k + 1))).toReal +
        M * ‖pgdGradMapping n X Z Y Λ R η μ t₀ (w k)‖ ^ 2 ≤
        (PhiL2 n X Z Y Λ R η μ (w k)).toReal := fun k ↦ by
      rw [hw_succ k]
      exact pgdBacktrackStep_sufficient_descent n X Z Y Λ hr hτ hθ ht₀ hL_pos hsmooth (hw_top k)
    have hC := pgdAssumptionC_PhiL2 n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond hR_dom
    rw [pgdAssumptionC_def] at hC
    obtain ⟨wStar, hwStar_min, hwStar_bot, hwStar_top⟩ := hC
    have hΦOpt_eq : phiOpt n X Z Y Λ R η μ = PhiL2 n X Z Y Λ R η μ wStar :=
      le_antisymm (phiOpt_le n X Z Y Λ R η μ wStar)
        (le_sInf (by rintro _ ⟨u, rfl⟩; exact hwStar_min (mem_univ u)))
    have hΦOpt_le : ∀ k, (phiOpt n X Z Y Λ R η μ).toReal ≤ (PhiL2 n X Z Y Λ R η μ (w k)).toReal :=
      fun k ↦ by
      have hmin : PhiL2 n X Z Y Λ R η μ wStar ≤ PhiL2 n X Z Y Λ R η μ (w k) :=
        hwStar_min (mem_univ _)
      have hk : ((PhiL2 n X Z Y Λ R η μ (w k)).toReal : EReal) =
          PhiL2 n X Z Y Λ R η μ (w k) := by rw [hΦ_toReal k, ← hΦ_coe k]
      rw [← EReal.coe_le_coe_iff, hΦOpt_eq, EReal.coe_toReal hwStar_top hwStar_bot, hk]
      exact hmin
    obtain ⟨hant_real, hlim_norm, hrate⟩ := telescoping_descent_rate_and_tendsto_zero hM_pos
      (fun k ↦ norm_nonneg _) hΦOpt_le hdesc_real
    have hant : Antitone (fun k ↦ PhiL2 n X Z Y Λ R η μ (w k)) := fun i j hij ↦ by
      change PhiL2 n X Z Y Λ R η μ (w j) ≤ PhiL2 n X Z Y Λ R η μ (w i)
      rw [hΦ_coe i, hΦ_coe j, EReal.coe_le_coe_iff, ← hΦ_toReal i, ← hΦ_toReal j]
      exact hant_real hij
    have hstrict : ∀ k, PhiL2 n X Z Y Λ R η μ (w (k + 1)) < PhiL2 n X Z Y Λ R η μ (w k) ↔
        ¬ IsRelaxedStationaryPoint n X Z Y Λ R η μ (w k).ofLp := fun k ↦ by
      constructor
      · intro hlt hstat
        have hfix : pgdFixedStep n X Z Y Λ R η μ t₀ (w k) = w k :=
          (isRelaxedStationaryPoint_iff_pgdFixedStep_eq_self n X Z Y Λ η μ hr ht₀ (w k)).mp hstat
        have hcond0 : pgdBacktrackCond n X Z Y Λ R η μ τ
            (Real.toNNReal ((t₀ : ℝ) * θ ^ 0)) (w k) := by
          have ht0_eq : Real.toNNReal ((t₀ : ℝ) * θ ^ 0) = t₀ := by simp
          rw [ht0_eq, pgdBacktrackCond_def, hfix, sub_self, norm_zero, sq, mul_zero, mul_zero,
            EReal.coe_zero, add_zero]
        have hexp0 : pgdBacktrackExponent n X Z Y Λ R η μ τ θ t₀ (w k) = 0 :=
          Nat.eq_zero_of_le_zero ((pgdBacktrackExponent_def n X Z Y Λ R η μ τ θ t₀ (w k)) ▸
            Nat.sInf_le hcond0)
        have hstep_eq : pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ (w k) = t₀ := by
          rw [pgdBacktrackStepsize_def, hexp0, pow_zero, mul_one, Real.toNNReal_coe]
        have hnext_eq : w (k + 1) = w k := by
          rw [hw_succ k, pgdBacktrackStep_def, hstep_eq, hfix]
        rw [hnext_eq] at hlt
        exact lt_irrefl _ hlt
      · intro hnot
        have hne : pgdGradMapping n X Z Y Λ R η μ t₀ (w k) ≠ 0 := fun hz ↦
          hnot ((isRelaxedStationaryPoint_iff_pgdGradMapping_eq_zero n X Z Y Λ η μ hr ht₀
            (w k)).mpr hz)
        have hpos : 0 < M * ‖pgdGradMapping n X Z Y Λ R η μ t₀ (w k)‖ ^ 2 :=
          mul_pos hM_pos (sq_pos_of_pos (norm_pos_iff.mpr hne))
        rw [hΦ_coe (k + 1), hΦ_coe k, EReal.coe_lt_coe_iff, ← hΦ_toReal (k + 1),
          ← hΦ_toReal k]
        linarith [hdesc_real k]
    have hlim_G : Tendsto (fun k ↦ pgdGradMapping n X Z Y Λ R η μ t₀ (w k)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hlim_norm
    have hlim_step : Tendsto (fun k ↦ w (k + 1) - w k) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbd : ∀ k, (τ / (t₀ : ℝ)) * ‖w (k + 1) - w k‖ ^ 2 ≤
          (PhiL2 n X Z Y Λ R η μ (w k)).toReal - (PhiL2 n X Z Y Λ R η μ (w (k + 1))).toReal := by
        intro k
        let t := pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ (w k)
        have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr
          (pgdBacktrackStepsize_pos n X Z Y Λ R η μ τ hθ.1 ht₀ (w k))
        have ht_le : (t : ℝ) ≤ (t₀ : ℝ) := NNReal.coe_le_coe.mpr
          (pgdBacktrackStepsize_le n X Z Y Λ R η μ τ ⟨hθ.1.le, hθ.2.le⟩ t₀ (w k))
        have hcond := pgdBacktrackCond_stepsize n X Z Y Λ hr hτ hθ ht₀ hL_pos hsmooth (hw_top k)
        rw [pgdBacktrackCond_def] at hcond
        have hw1_eq : pgdFixedStep n X Z Y Λ R η μ t (w k) = w (k + 1) := by
          rw [hw_succ k, pgdBacktrackStep_def]
        rw [hw1_eq, hΦ_coe (k + 1), hΦ_coe k, ← hΦ_toReal (k + 1), ← hΦ_toReal k,
          ← EReal.coe_add, EReal.coe_le_coe_iff] at hcond
        have hle_div : τ / (t₀ : ℝ) ≤ τ / (t : ℝ) :=
          div_le_div_of_nonneg_left hτ.1.le ht_pos ht_le
        have hmul : (τ / (t₀ : ℝ)) * ‖w (k + 1) - w k‖ ^ 2 ≤
            (τ / (t : ℝ)) * ‖w k - w (k + 1)‖ ^ 2 := by
          rw [norm_sub_rev (w (k + 1)) (w k)]
          exact mul_le_mul_of_nonneg_right hle_div (sq_nonneg _)
        linarith [hcond, hmul]
      have hdiff_lim : Tendsto (fun k ↦
          (PhiL2 n X Z Y Λ R η μ (w k)).toReal - (PhiL2 n X Z Y Λ R η μ (w (k + 1))).toReal)
          atTop (𝓝 0) := by
        have hlim_phi := tendsto_atTop_ciInf hant_real
          ⟨(phiOpt n X Z Y Λ R η μ).toReal, by rintro _ ⟨k, rfl⟩; exact hΦOpt_le k⟩
        have hlim_succ : Tendsto (fun k ↦ (PhiL2 n X Z Y Λ R η μ (w (k + 1))).toReal)
            atTop (𝓝 _) := hlim_phi.comp (tendsto_add_atTop_nat 1)
        simpa only [sub_self] using hlim_phi.sub hlim_succ
      have hsq_lim : Tendsto (fun k ↦ ‖w (k + 1) - w k‖ ^ 2) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k ↦ (τ / (t₀ : ℝ)) * ‖w (k + 1) - w k‖ ^ 2) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiff_lim
            (fun k ↦ mul_nonneg (div_nonneg hτ.1.le (NNReal.coe_nonneg t₀)) (sq_nonneg _)) hbd
        have hc : (τ / (t₀ : ℝ)) ≠ 0 := (div_pos hτ.1 (NNReal.coe_pos.mpr ht₀)).ne'
        simpa only [inv_mul_cancel_left₀ hc, mul_zero] using h0.const_mul (τ / (t₀ : ℝ))⁻¹
      have heq : (fun k ↦ ‖w (k + 1) - w k‖) = fun k ↦ Real.sqrt (‖w (k + 1) - w k‖ ^ 2) := by
        ext k; exact (Real.sqrt_sq (norm_nonneg _)).symm
      rw [heq]; simpa only [Real.sqrt_zero] using hsq_lim.sqrt
    have hw0_le_wBar0 : (PhiL2 n X Z Y Λ R η μ (w 0)).toReal ≤
        (PhiL2 n X Z Y Λ R η μ wBar₀).toReal := by
      dsimp only [w, st]
      rw [pgdBacktrackIter_zero, pgdBacktrackInit_def]
      have hdesc0 := pgdFixedStep_sufficient_descent n X Z Y Λ hr ht₀ hsmooth hwBar₀
      have hnn0 : 0 ≤ (t₀ : ℝ) * (1 - (t₀ : ℝ) * L / 2) *
          ‖pgdGradMapping n X Z Y Λ R η μ t₀ wBar₀‖ ^ 2 :=
        mul_nonneg (mul_nonneg (NNReal.coe_nonneg t₀) (by linarith [ht₀L])) (sq_nonneg _)
      dsimp only; linarith [hdesc0, hnn0]
    have hrate_wBar : ∀ k, (Finset.range (k + 1)).inf' ⟨0, Finset.mem_range.mpr k.succ_pos⟩
        (fun i ↦ ‖pgdGradMapping n X Z Y Λ R η μ t₀ (w i)‖) ≤
        Real.sqrt ((PhiL2 n X Z Y Λ R η μ wBar₀).toReal - (phiOpt n X Z Y Λ R η μ).toReal) /
          Real.sqrt (M * ((k : ℝ) + 1)) := fun k ↦
      (hrate k).trans <| div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by linarith [hw0_le_wBar0])) (Real.sqrt_nonneg _)
    have hmem : ∀ k, (w k).ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax
        (PhiL2 n X Z Y Λ R η μ wBar₀).toReal := fun k ↦
      (pgdBacktrackIter_mem_valueBoundSublevel n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_conv hR_dom
        hτ hθ ht₀ ht₀L γmax hwBar₀ k (hγ_le k)).2.2
    have hK := isCompact_valueBoundSublevel n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond γmax
      (PhiL2 n X Z Y Λ R η μ wBar₀).toReal
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
    refine ⟨hγ_le, hwBar_γ_le, hant, hstrict, hlim_G, hlim_step, hrate, hrate_wBar, hmem,
      clusterPoint_in_compact_sublevel hK hmem, ?_, ?_⟩
    · intro wStar hcp_ofLp
      have hcpL2 : MapClusterPt (WithLp.toLp 2 wStar) atTop w :=
        mapClusterPt_comp.mpr (e.symm.continuous.continuousAt.mapClusterPt
          (mapClusterPt_def.mp hcp_ofLp))
      exact isPgdStationaryPoint_of_mapClusterPt hr ht₀
        (continuous_relaxedGradL2 n X Z Y Λ hΛ hη hμ)
        (by simpa only [pgdGradMapping_def] using hlim_G) hcpL2
    · exact fun wStar φ hφ hlim ↦
        isRelaxedStationaryPoint_of_subseq_gradMapping n X Z Y Λ hΛ hη hμ hr ht₀ hlim_G hφ hlim

end

end MainConvergenceTheorem

end Papers.arxiv_2209_10575
