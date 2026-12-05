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
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2209_10575.LevelSetSmoothness
public import Papers.arxiv_2209_10575.LikelihoodDerivatives
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.ValueFunction
public import Papers.arxiv_2209_10575.WeakConvexity

import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Convex.Subdifferential

/-!
# Proximal Gradient Algorithms, Backtracking, and Section 6 Localization

Formalization under standard Lean axioms of $\Phi_{\eta,\mu} = u_{\eta,\mu} + \widetilde{R}$
(`\eqref{eq:varphi}`), the Section 2 LME proximal-gradient step (`alg:pgd_for_lme`), fixed-stepsize
and backtracking PGD (`alg:MSR3`, `alg:pgd with bt`), Basic Assumptions (A)--(C), Beck--Teboulle
Theorem 10.9 gradient-mapping monotonicity, backtracking sufficient descent, level-set invariance,
and Section 6 domain localization $\mathfrak{D}(\omega,\varepsilon)$, $\hat{u}_{\eta,\mu}$,
$\hat{R}$ (`arXiv:2209.10575v1`, `FS-Theory.tex`).

## Main declarations

- **Composite objective**: `tildeR`, `tildeRL2`, `Phi`, `PhiL2`, `Phi_eq_PhiL2`,
  `inGamma0_tildeRL2`, `lowerSemicontinuous_Phi`, `lowerSemicontinuous_PhiL2`.
- **Section 2 (`alg:pgd_for_lme`)**: `pgdLmeGrad`, `pgdLmeStep`, `pgdLmeStep_mem_nonnegCone`,
  `pgdLmeStep_isMinOn_quadratic`.
- **Section 4 (`alg:MSR3`, `alg:pgd with bt`)**: `relaxedGradL2`, `relaxedGradL2_eq_gradient`,
  `pgdGradMapping`, `pgdFixedStep`, `pgdFixedRun`, `pgdBacktrackCond`, `pgdBacktrackCondLiteral`,
  `exists_pgdBacktrackExponent`, `pgdBacktrackExponent`, `pgdBacktrackStepsize`,
  `pgdBacktrackStep`, `PgdBacktrackState`, `pgdBacktrackInit`, `pgdBacktrackNextState`,
  `pgdBacktrackIter`, `gradMapping_norm_antitone`, `pgdFixedStep_sufficient_descent`,
  `pgdBacktrackStep_sufficient_descent`.
- **Assumptions (A)--(C) and Section 6 localization**: `PgdAssumptionA`, `PgdAssumptionB`,
  `PgdAssumptionC`, `pgdAssumptionB_relaxedValueFun_global`, `relaxedValueFun_quadratic_descent`,
  `pgdAssumptionC_PhiL2`, `localizedDomainDfr`, `hatU`, `hatR`,
  `localizedDomainDfr_nonempty_interior`, `dom_hatR_subset_interior_Dfr`,
  `hatU_lipschitzGrad_on_Dfr`, `pgdFixedRun_mem_valueBoundSublevel`,
  `pgdBacktrackIter_mem_valueBoundSublevel`.

## Formalization notes

1. `alg:pgd with bt` (`FS-Theory.tex:520`) writes $\Phi(w) \le \Phi(w^k) - \tau t \|w^k - w\|^2$
   (`pgdBacktrackCondLiteral`) instead of $\Phi(w) \le \Phi(w^k) - \frac{\tau}{t}\|w^k - w\|^2$
   (`pgdBacktrackCond`); similarly `thm:convergence` (`FS-Theory.tex:2105`) writes $\theta^2$
   instead of $\tau\theta$ in $M_{\mathrm{rep}} = 2 t_0 \tau\theta(1-\tau) /
   \max\{2\theta(1-\tau), t_0 L\}$ (`pgdBacktrackStep_sufficient_descent`).
2. Initialization `w^0` (`FS-Theory.tex:510`) uses `t_0` without backtracking, so
   $\Phi(w^0) \le \Phi(\bar{w}^0)$ requires $t_0 L \le 2$
   (`pgdBacktrackIter_mem_valueBoundSublevel`).
3. `\eqref{eq:hats}` (`FS-Theory.tex:2044`) writes
   $\hat{R} := R + \delta_{\mathfrak{D}(\bar\omega,0)}$ omitting
   $\delta_{\mathbb{R}^p \times \mathbb{R}_+^q}$ (corrected at line 2063; `hatR` uses `tildeR R`).
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Gradient Pointwise RealInnerProductSpace Topology

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Composite Objective $\Phi_{\eta,\mu}$ and Extended Regularizer $\widetilde{R}$ -/

section CompositeObjective

/-- Extended regularizer $\widetilde{R}(w) = R(w) + \delta_{\mathbb{R}^p \times \mathbb{R}_+^q}(w)$
(`\eqref{eq:varphi}`). -/
noncomputable def tildeR {p q : ℕ} (R : Euc p × Euc q → EReal) (w : Euc p × Euc q) : EReal :=
  R w + VariationalAnalysis.charIndicator (nonnegCone p q) w

/-- Definitional unfolding of `tildeR`. -/
theorem tildeR_def {p q : ℕ} (R : Euc p × Euc q → EReal) (w : Euc p × Euc q) :
    tildeR R w = R w + VariationalAnalysis.charIndicator (nonnegCone p q) w := by rfl

/-- Hilbert-product pullback of `tildeR` onto `WithLp 2 (Euc p × Euc q)`. -/
noncomputable def tildeRL2 {p q : ℕ} (R : Euc p × Euc q → EReal)
    (w : WithLp 2 (Euc p × Euc q)) : EReal :=
  tildeR R w.ofLp

/-- Definitional unfolding of `tildeRL2`. -/
theorem tildeRL2_def {p q : ℕ} (R : Euc p × Euc q → EReal) (w : WithLp 2 (Euc p × Euc q)) :
    tildeRL2 R w = tildeR R w.ofLp := by rfl

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Composite PGD objective $\Phi_{\eta,\mu}(\tilde w) = u_{\eta,\mu}(\tilde w) +
\widetilde{R}(\tilde w)$ (`\eqref{eq:varphi}`). -/
noncomputable def Phi (R : Euc p × Euc q → EReal) (η μ : ℝ) (w : Euc p × Euc q) : EReal :=
  (relaxedValueFun n X Z Y Λ η μ w : EReal) + tildeR R w

/-- Definitional unfolding of `Phi`. -/
theorem Phi_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (w : Euc p × Euc q) :
    Phi n X Z Y Λ R η μ w = (relaxedValueFun n X Z Y Λ η μ w : EReal) + tildeR R w := by rfl

/-- Hilbert-product composite objective `PhiL2` on `WithLp 2 (Euc p × Euc q)`. -/
noncomputable def PhiL2 (R : Euc p × Euc q → EReal) (η μ : ℝ)
    (w : WithLp 2 (Euc p × Euc q)) : EReal :=
  TauCeti.erealCompositeObj
    (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp) (tildeRL2 R) w

/-- Definitional unfolding of `PhiL2`. -/
theorem PhiL2_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (w : WithLp 2 (Euc p × Euc q)) :
    PhiL2 n X Z Y Λ R η μ w = TauCeti.erealCompositeObj
      (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
      (tildeRL2 R) w := by rfl

/-- Identification of `Phi` with `PhiL2`. -/
theorem Phi_eq_PhiL2 (R : Euc p × Euc q → EReal) (η μ : ℝ) (w : WithLp 2 (Euc p × Euc q)) :
    Phi n X Z Y Λ R η μ w.ofLp = PhiL2 n X Z Y Λ R η μ w := by rfl

end

/-- `tildeR R` avoids `⊥` whenever `R` avoids `⊥`. -/
theorem tildeR_ne_bot {p q : ℕ} {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (w : Euc p × Euc q) : tildeR R w ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨hR_bot w, VariationalAnalysis.charIndicator_ne_bot _ _⟩

/-- `tildeRL2 R` avoids `⊥` whenever `R` avoids `⊥`. -/
theorem tildeRL2_ne_bot {p q : ℕ} {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (w : WithLp 2 (Euc p × Euc q)) : tildeRL2 R w ≠ ⊥ :=
  tildeR_ne_bot hR_bot w.ofLp

/-- Outside `nonnegCone p q`, `tildeR R w = ⊤` when `R w ≠ ⊥`. -/
theorem tildeR_eq_top_of_not_nonneg {p q : ℕ} {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) {w : Euc p × Euc q} (hw : w ∉ nonnegCone p q) :
    tildeR R w = ⊤ := by
  rw [tildeR_def, VariationalAnalysis.charIndicator_of_notMem hw]
  exact EReal.add_top_of_ne_bot (hR_bot w)

private lemma mem_nonnegCone_of_tildeR_ne_top {p q : ℕ} {R : Euc p × Euc q → EReal}
    {w : Euc p × Euc q} (hbot : tildeR R w ≠ ⊥) (htop : tildeR R w ≠ ⊤) :
    w ∈ nonnegCone p q := by
  by_contra hw
  rw [tildeR_def, VariationalAnalysis.charIndicator_of_notMem hw] at hbot htop
  rcases eq_or_ne (R w) ⊥ with hR | hR
  · exact hbot (by rw [hR, EReal.bot_add])
  · exact htop (EReal.add_top_of_ne_bot hR)

/-- Lower semicontinuity of `tildeR R` from lower semicontinuity of `R`. -/
theorem lowerSemicontinuous_tildeR {p q : ℕ} {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) :
    LowerSemicontinuous (tildeR R) :=
  hR_lsc.add' (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
    (isClosed_nonnegCone p q)) fun w ↦
    EReal.continuousAt_add (.inr (VariationalAnalysis.charIndicator_ne_bot _ _)) (.inl (hR_bot w))

/-- `tildeRL2 R` belongs to $\Gamma_0$ (`TauCeti.InGamma0`: proper, epigraph-convex, and lower
semicontinuous) when `R` is proper on `nonnegCone p q`, lower semicontinuous, and epigraph-convex.
-/
theorem inGamma0_tildeRL2 {p q : ℕ} {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) :
    TauCeti.InGamma0 (tildeRL2 R) := by
  rw [TauCeti.inGamma0_iff, TauCeti.isProper_iff]
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)
  obtain ⟨w₀, hw₀_cone, hw₀_top⟩ := hR_dom
  refine ⟨⟨tildeRL2_ne_bot hR_bot, ⟨e.symm w₀, ?_⟩⟩, ?_,
    (lowerSemicontinuous_tildeR hR_bot hR_lsc).comp e.continuous⟩
  · rw [tildeRL2_def, tildeR_def, show (e.symm w₀).ofLp = w₀ from rfl,
      VariationalAnalysis.charIndicator_of_mem hw₀_cone, add_zero]
    exact hw₀_top
  · have hsub : {z : (Euc p × Euc q) × ℝ | tildeR R z.1 ≤ (z.2 : EReal)} =
        {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)} ∩ (Prod.fst ⁻¹' nonnegCone p q) := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hc := mem_nonnegCone_of_tildeR_ne_top (tildeR_ne_bot hR_bot z.1)
          (ne_top_of_le_ne_top (EReal.coe_ne_top z.2) hz)
        rw [tildeR_def, VariationalAnalysis.charIndicator_of_mem hc, add_zero] at hz
        exact ⟨hz, hc⟩
      · rw [tildeR_def, VariationalAnalysis.charIndicator_of_mem hz.2, add_zero]; exact hz.1
    have hconv : Convex ℝ {z : (Euc p × Euc q) × ℝ | tildeR R z.1 ≤ (z.2 : EReal)} :=
      hsub ▸ hR_conv.inter ((convex_nonnegCone p q).linear_preimage (LinearMap.fst ℝ _ ℝ))
    exact hconv.linear_preimage (e.toLinearMap.prodMap (LinearMap.id (R := ℝ)))

/-- Lower semicontinuity of `Phi`. -/
theorem lowerSemicontinuous_Phi {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) :
    LowerSemicontinuous (Phi n X Z Y Λ R η μ) :=
  (continuous_coe_real_ereal.comp
    (continuous_relaxedValueFun n X Z Y Λ hΛ hη hμ)).lowerSemicontinuous.add'
    (lowerSemicontinuous_tildeR hR_bot hR_lsc) fun _ ↦
    EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- Lower semicontinuity of `PhiL2`. -/
theorem lowerSemicontinuous_PhiL2 {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R) :
    LowerSemicontinuous (PhiL2 n X Z Y Λ R η μ) :=
  (lowerSemicontinuous_Phi n X Z Y Λ hΛ hη hμ hR_bot hR_lsc).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)).continuous

private lemma PhiL2_eq_coe {m p q : ℕ} (n : Fin m → ℕ)
    (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
    (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
    {R : Euc p × Euc q → EReal} {η μ : ℝ} {w : WithLp 2 (Euc p × Euc q)}
    (hbot : tildeRL2 R w ≠ ⊥) (htop : tildeRL2 R w ≠ ⊤) :
    PhiL2 n X Z Y Λ R η μ w = ((TauCeti.compositeObj
      (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
      (tildeRL2 R) w : ℝ) : EReal) := by
  rw [PhiL2_def]; exact TauCeti.erealCompositeObj_eq_coe_compositeObj hbot htop

end CompositeObjective

/-! ### Section 2 Algorithm (`alg:pgd_for_lme`) -/

section PgdForLme

variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- $\ell^2$-Hilbert gradient of the diagonal LME negative log-likelihood $\mathcal{L}$. -/
noncomputable def pgdLmeGrad (x : WithLp 2 (Euc p × Euc q)) : WithLp 2 (Euc p × Euc q) :=
  WithLp.toLp 2 (gradLmeDiagNegLogLik n X Z Y Λ x.ofLp.1 x.ofLp.2)

/-- Definitional unfolding of `pgdLmeGrad`. -/
theorem pgdLmeGrad_def (x : WithLp 2 (Euc p × Euc q)) :
    pgdLmeGrad n X Z Y Λ x =
      WithLp.toLp 2 (gradLmeDiagNegLogLik n X Z Y Λ x.ofLp.1 x.ofLp.2) := by rfl

/-- Single proximal-gradient step of Algorithm `alg:pgd_for_lme` (`FS-Theory.tex:312`). -/
noncomputable def pgdLmeStep (α : NNReal) (R : Euc p × Euc q → EReal)
    (w : WithLp 2 (Euc p × Euc q)) : WithLp 2 (Euc p × Euc q) :=
  TauCeti.proxGradStep (pgdLmeGrad n X Z Y Λ) (tildeRL2 R) α w

/-- Definitional unfolding of `pgdLmeStep`. -/
theorem pgdLmeStep_def (α : NNReal) (R : Euc p × Euc q → EReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdLmeStep n X Z Y Λ α R w =
      TauCeti.proxGradStep (pgdLmeGrad n X Z Y Λ) (tildeRL2 R) α w := by rfl

/-- Every iterate of `pgdLmeStep` with positive stepsize lies in `nonnegCone p q`. -/
theorem pgdLmeStep_mem_nonnegCone {α : NNReal} {R : Euc p × Euc q → EReal} (hα : 0 < α)
    (hr : TauCeti.InGamma0 (tildeRL2 R))
    (w : WithLp 2 (Euc p × Euc q)) :
    (pgdLmeStep n X Z Y Λ α R w).ofLp ∈ nonnegCone p q :=
  mem_nonnegCone_of_tildeR_ne_top (hr.isProper.ne_bot _) (TauCeti.apply_proxGradStep_ne_top
    (pgdLmeGrad n X Z Y Λ) hr.isProper hr.lowerSemicontinuous hr.convex_epigraph hα w)

/-- Quadratic subproblem characterization of `pgdLmeStep` (`FS-Theory.tex:326--327`). -/
theorem pgdLmeStep_isMinOn_quadratic {α : NNReal} {R : Euc p × Euc q → EReal} (hα : 0 < α)
    (hr : TauCeti.InGamma0 (tildeRL2 R))
    (w : WithLp 2 (Euc p × Euc q)) :
    IsMinOn (fun z : WithLp 2 (Euc p × Euc q) ↦
      (lmeDiagNegLogLik n X Z Y Λ w.ofLp.1 w.ofLp.2 : EReal) +
        (⟪pgdLmeGrad n X Z Y Λ w, z - w⟫ : EReal) + tildeRL2 R z +
        ((‖z - w‖ ^ 2 / (2 * (α : ℝ)) : ℝ) : EReal))
      Set.univ (pgdLmeStep n X Z Y Λ α R w) := by
  let g := pgdLmeGrad n X Z Y Λ w
  let px := pgdLmeStep n X Z Y Λ α R w
  have hp_eq : px = TauCeti.proximalMap (tildeRL2 R) α (w - (α : ℝ) • g) := by
    dsimp only [px]; rw [pgdLmeStep_def, TauCeti.proxGradStep_def]
  have hp_mem := TauCeti.proximalMap_mem_moreauYosidaResolvent hr.isProper hr.convex_epigraph
    hr.lowerSemicontinuous hα (w - (α : ℝ) • g)
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, ← hp_eq] at hp_mem
  have hp_top : tildeRL2 R px ≠ ⊤ := by
    rw [show px = TauCeti.proxGradStep (pgdLmeGrad n X Z Y Λ) (tildeRL2 R) α w from
      pgdLmeStep_def n X Z Y Λ α R w]
    exact TauCeti.apply_proxGradStep_ne_top
      (pgdLmeGrad n X Z Y Λ) hr.isProper hr.lowerSemicontinuous hr.convex_epigraph hα w
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  have hsq : ∀ z : WithLp 2 (Euc p × Euc q),
      ‖(w - (α : ℝ) • g) - z‖ ^ 2 / (2 * (α : ℝ)) =
        ‖z - w‖ ^ 2 / (2 * (α : ℝ)) + ⟪g, z - w⟫ + (α : ℝ) / 2 * ‖g‖ ^ 2 := fun z ↦ by
    rw [show (w - (α : ℝ) • g) - z = -((z - w) + (α : ℝ) • g) by module, norm_neg,
      norm_add_sq_real, real_inner_smul_right, real_inner_comm (z - w) g, norm_smul,
      Real.norm_of_nonneg hα_pos.le, mul_pow]
    field_simp [hα_pos.ne']
  rw [isMinOn_univ_iff]
  intro z
  rcases eq_or_ne (tildeRL2 R z) ⊤ with hz_top | hz_top
  · rw [hz_top, EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr
      ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩), EReal.top_add_coe]
    exact le_top
  · have hmin := hp_mem z
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hα, dist_eq_norm] at hmin
    rw [← EReal.coe_toReal hp_top (hr.isProper.ne_bot px),
      ← EReal.coe_toReal hz_top (hr.isProper.ne_bot z),
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, hsq px, hsq z] at hmin
    change (lmeDiagNegLogLik n X Z Y Λ w.ofLp.1 w.ofLp.2 : EReal) +
        (⟪g, px - w⟫ : EReal) + tildeRL2 R px + ((‖px - w‖ ^ 2 / (2 * (α : ℝ)) : ℝ) : EReal) ≤
      (lmeDiagNegLogLik n X Z Y Λ w.ofLp.1 w.ofLp.2 : EReal) +
        (⟪g, z - w⟫ : EReal) + tildeRL2 R z + ((‖z - w‖ ^ 2 / (2 * (α : ℝ)) : ℝ) : EReal)
    rw [← EReal.coe_toReal hp_top (hr.isProper.ne_bot px),
      ← EReal.coe_toReal hz_top (hr.isProper.ne_bot z),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [hmin]

end PgdForLme

/-! ### Fixed-Stepsize and Backtracking PGD (`alg:MSR3` and `alg:pgd with bt`) -/

section PgdAlgorithms

/-- Beck--Teboulle Theorem 10.9: for a closed convex proper regularizer `ψ` and `0 < s ≤ t`,
`‖gradMapping g ψ t x‖ ≤ ‖gradMapping g ψ s x‖` and
`s * ‖gradMapping g ψ s x‖ ≤ t * ‖gradMapping g ψ t x‖`. -/
theorem gradMapping_norm_antitone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H → H) {ψ : H → EReal}
    (hψ : TauCeti.IsProper ψ) (hlsc : LowerSemicontinuous ψ)
    (hconv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2}) {s t : NNReal} (hs : 0 < s) (hst : s ≤ t)
    (x : H) :
    ‖TauCeti.gradMapping g ψ t x‖ ≤ ‖TauCeti.gradMapping g ψ s x‖ ∧
      (s : ℝ) * ‖TauCeti.gradMapping g ψ s x‖ ≤ (t : ℝ) * ‖TauCeti.gradMapping g ψ t x‖ := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  set G_s := TauCeti.gradMapping g ψ s x
  set G_t := TauCeti.gradMapping g ψ t x
  have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H)
    (TauCeti.gradMapping_sub_mem_subdifferential g hψ hlsc hconv hs x)
    (TauCeti.gradMapping_sub_mem_subdifferential g hψ hlsc hconv ht x)
  rw [innerₗ_apply_apply, innerₗ_apply_apply,
    TauCeti.proxGradStep_eq_sub_smul_gradMapping g ψ hs x,
    TauCeti.proxGradStep_eq_sub_smul_gradMapping g ψ ht x,
    show (x - (t : ℝ) • G_t) - (x - (s : ℝ) • G_s) = (s : ℝ) • G_s - (t : ℝ) • G_t by module,
    ← sub_nonneg, ← inner_sub_right, show (G_t - g x) - (G_s - g x) = G_t - G_s by abel]
    at hmono
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    at hmono
  have hcomm : ⟪G_t, G_s⟫ = ⟪G_s, G_t⟫ := real_inner_comm _ _
  have hcs : ((s : ℝ) + (t : ℝ)) * ⟪G_s, G_t⟫ ≤ ((s : ℝ) + (t : ℝ)) * (‖G_s‖ * ‖G_t‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm G_s G_t) (by positivity)
  have hprod : ((t : ℝ) * ‖G_t‖ - (s : ℝ) * ‖G_s‖) * (‖G_t‖ - ‖G_s‖) ≤ 0 := by
    rw [hcomm] at hmono
    calc ((t : ℝ) * ‖G_t‖ - (s : ℝ) * ‖G_s‖) * (‖G_t‖ - ‖G_s‖)
        = (t : ℝ) * ‖G_t‖ ^ 2 + (s : ℝ) * ‖G_s‖ ^ 2 - ((s : ℝ) + (t : ℝ)) * (‖G_s‖ * ‖G_t‖) := by
          ring
      _ ≤ ((s : ℝ) + (t : ℝ)) * ⟪G_s, G_t⟫ - ((s : ℝ) + (t : ℝ)) * (‖G_s‖ * ‖G_t‖) := by
          gcongr; rw [add_mul]; linarith
      _ ≤ 0 := sub_nonpos.mpr hcs
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.mpr hs
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    have h1 : (s : ℝ) * ‖G_s‖ < (t : ℝ) * ‖G_t‖ :=
      (mul_lt_mul_of_pos_left hlt hs').trans_le (mul_le_mul_of_nonneg_right hst' (norm_nonneg G_t))
    linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hlt)]
  · by_contra! hlt
    have h1 : ‖G_t‖ < ‖G_s‖ := lt_of_mul_lt_mul_left
      ((mul_le_mul_of_nonneg_right hst' (norm_nonneg G_t)).trans_lt hlt) hs'.le
    linarith [mul_pos_of_neg_of_neg (sub_neg.mpr hlt) (sub_neg.mpr h1)]

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Explicit formula $\eta (w - \mathcal{S}_{\eta,\mu}(w))$ for $\nabla u_{\eta,\mu}$. -/
noncomputable def relaxedGradL2 (η μ : ℝ) (w : WithLp 2 (Euc p × Euc q)) :
    WithLp 2 (Euc p × Euc q) :=
  η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp))

/-- Definitional unfolding of `relaxedGradL2`. -/
theorem relaxedGradL2_def (η μ : ℝ) (w : WithLp 2 (Euc p × Euc q)) :
    relaxedGradL2 n X Z Y Λ η μ w =
      η • (w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w.ofLp)) := by rfl

/-- Identification of `gradient (fun u ↦ relaxedValueFun ... u.ofLp)` with `relaxedGradL2`. -/
theorem relaxedGradL2_eq_gradient (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : WithLp 2 (Euc p × Euc q)) :
    gradient (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp) w =
      relaxedGradL2 n X Z Y Λ η μ w :=
  gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ w

/-- Gradient mapping $G_r(w) = r^{-1}(w - \mathrm{prox}_{r\widetilde{R}}(w - r \nabla u(w)))$. -/
noncomputable def pgdGradMapping (R : Euc p × Euc q → EReal) (η μ : ℝ) (r : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : WithLp 2 (Euc p × Euc q) :=
  TauCeti.gradMapping (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) r w

/-- Definitional unfolding of `pgdGradMapping`. -/
theorem pgdGradMapping_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (r : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdGradMapping n X Z Y Λ R η μ r w =
      TauCeti.gradMapping (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) r w := by rfl

/-- Single fixed-stepsize PGD step (`alg:MSR3`, `FS-Theory.tex:492`). -/
noncomputable def pgdFixedStep (R : Euc p × Euc q → EReal) (η μ : ℝ) (α : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : WithLp 2 (Euc p × Euc q) :=
  TauCeti.proxGradStep (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) α w

/-- Definitional unfolding of `pgdFixedStep`. -/
theorem pgdFixedStep_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (α : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdFixedStep n X Z Y Λ R η μ α w =
      TauCeti.proxGradStep (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) α w := by rfl

/-- Fixed-stepsize PGD sequence (`alg:MSR3`, `FS-Theory.tex:487--496`). -/
noncomputable def pgdFixedRun (R : Euc p × Euc q → EReal) (η μ : ℝ) (α : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) (k : ℕ) : WithLp 2 (Euc p × Euc q) :=
  TauCeti.proxGradIter (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) α w₀ k

/-- Definitional unfolding of `pgdFixedRun`. -/
theorem pgdFixedRun_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (α : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) (k : ℕ) :
    pgdFixedRun n X Z Y Λ R η μ α w₀ k =
      TauCeti.proxGradIter (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R) α w₀ k := by rfl

/-- Zero-step evaluation of `pgdFixedRun`. -/
@[simp] theorem pgdFixedRun_zero (R : Euc p × Euc q → EReal) (η μ : ℝ) (α : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) : pgdFixedRun n X Z Y Λ R η μ α w₀ 0 = w₀ := by
  rw [pgdFixedRun_def]; exact TauCeti.proxGradIter_zero _ _ _ _

/-- Successor step of `pgdFixedRun`. -/
@[simp] theorem pgdFixedRun_succ (R : Euc p × Euc q → EReal) (η μ : ℝ) (α : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) (k : ℕ) :
    pgdFixedRun n X Z Y Λ R η μ α w₀ (k + 1) =
      pgdFixedStep n X Z Y Λ R η μ α (pgdFixedRun n X Z Y Λ R η μ α w₀ k) := by
  rw [pgdFixedRun_def, pgdFixedStep_def]; exact TauCeti.proxGradIter_succ _ _ _ _ _

/-- Repaired backtracking sufficient-decrease condition
$\Phi_{\eta,\mu}(w^+) + \frac{\tau}{t} \|w - w^+\|^2 \le \Phi_{\eta,\mu}(w)$. -/
def pgdBacktrackCond (R : Euc p × Euc q → EReal) (η μ τ : ℝ) (t : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : Prop :=
  PhiL2 n X Z Y Λ R η μ (pgdFixedStep n X Z Y Λ R η μ t w) +
      (((τ / (t : ℝ)) * ‖w - pgdFixedStep n X Z Y Λ R η μ t w‖ ^ 2 : ℝ) : EReal) ≤
    PhiL2 n X Z Y Λ R η μ w

/-- Definitional unfolding of `pgdBacktrackCond`. -/
theorem pgdBacktrackCond_def (R : Euc p × Euc q → EReal) (η μ τ : ℝ) (t : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackCond n X Z Y Λ R η μ τ t w =
      (PhiL2 n X Z Y Λ R η μ (pgdFixedStep n X Z Y Λ R η μ t w) +
        (((τ / (t : ℝ)) * ‖w - pgdFixedStep n X Z Y Λ R η μ t w‖ ^ 2 : ℝ) : EReal) ≤
        PhiL2 n X Z Y Λ R η μ w) := by rfl

/-- Equivalent gradient-mapping form of `pgdBacktrackCond` for `0 < t`. -/
theorem pgdBacktrackCond_iff_gradMapping (R : Euc p × Euc q → EReal) (η μ τ : ℝ)
    {t : NNReal} (ht : 0 < t) (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackCond n X Z Y Λ R η μ τ t w ↔
      PhiL2 n X Z Y Λ R η μ (pgdFixedStep n X Z Y Λ R η μ t w) +
          ((τ * (t : ℝ) * ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2 : ℝ) : EReal) ≤
        PhiL2 n X Z Y Λ R η μ w := by
  have ht' : (t : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ht).ne'
  rw [pgdBacktrackCond_def, norm_sub_rev, pgdFixedStep_def,
    TauCeti.norm_proxGradStep_sub_eq _ _ ht, ← pgdGradMapping_def, mul_pow,
    show (τ / (t : ℝ)) * ((t : ℝ) ^ 2 * ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2) =
      τ * (t : ℝ) * ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2 by field_simp]

/-- Literal backtracking predicate from `FS-Theory.tex:520` (`\tau t \|w^k - w\|^2`). -/
def pgdBacktrackCondLiteral (R : Euc p × Euc q → EReal) (η μ τ : ℝ) (t : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : Prop :=
  PhiL2 n X Z Y Λ R η μ (pgdFixedStep n X Z Y Λ R η μ t w) +
      (((τ * (t : ℝ)) * ‖w - pgdFixedStep n X Z Y Λ R η μ t w‖ ^ 2 : ℝ) : EReal) ≤
    PhiL2 n X Z Y Λ R η μ w

/-- Definitional unfolding of `pgdBacktrackCondLiteral`. -/
theorem pgdBacktrackCondLiteral_def (R : Euc p × Euc q → EReal) (η μ τ : ℝ) (t : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackCondLiteral n X Z Y Λ R η μ τ t w =
      (PhiL2 n X Z Y Λ R η μ (pgdFixedStep n X Z Y Λ R η μ t w) +
        (((τ * (t : ℝ)) * ‖w - pgdFixedStep n X Z Y Λ R η μ t w‖ ^ 2 : ℝ) : EReal) ≤
        PhiL2 n X Z Y Λ R η μ w) := by rfl

/-- Sufficient descent for a fixed-stepsize PGD step (`TauCeti.compositeObj_proxGradStep_le`). -/
theorem pgdFixedStep_sufficient_descent {R : Euc p × Euc q → EReal} {η μ L : ℝ} {α : NNReal}
    (hr : TauCeti.InGamma0 (tildeRL2 R)) (hα : 0 < α)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {w : WithLp 2 (Euc p × Euc q)} (hw : tildeRL2 R w ≠ ⊤) :
    (PhiL2 n X Z Y Λ R η μ (pgdFixedStep n X Z Y Λ R η μ α w)).toReal +
        (α : ℝ) * (1 - (α : ℝ) * L / 2) * ‖pgdGradMapping n X Z Y Λ R η μ α w‖ ^ 2 ≤
      (PhiL2 n X Z Y Λ R η μ w).toReal := by
  have hcomp := TauCeti.compositeObj_proxGradStep_le hr.isProper hr.lowerSemicontinuous
    hr.convex_epigraph hα hsmooth hw
  have hnext_top : tildeRL2 R (pgdFixedStep n X Z Y Λ R η μ α w) ≠ ⊤ := by
    rw [pgdFixedStep_def]
    exact TauCeti.apply_proxGradStep_ne_top (relaxedGradL2 n X Z Y Λ η μ)
      hr.isProper hr.lowerSemicontinuous hr.convex_epigraph hα w
  rw [PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hnext_top,
    PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hw, EReal.toReal_coe, EReal.toReal_coe,
    pgdFixedStep_def, pgdGradMapping_def]
  linarith [hcomp]

private lemma pgdBacktrackCond_of_le {R : Euc p × Euc q → EReal} {η μ τ L : ℝ} {t : NNReal}
    (hr : TauCeti.InGamma0 (tildeRL2 R)) (ht : 0 < t) (hL : 0 < L)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {w : WithLp 2 (Euc p × Euc q)} (hw : tildeRL2 R w ≠ ⊤) (hle : (t : ℝ) ≤ 2 * (1 - τ) / L) :
    pgdBacktrackCond n X Z Y Λ R η μ τ t w := by
  rw [pgdBacktrackCond_iff_gradMapping n X Z Y Λ R η μ τ ht]
  have hdesc := pgdFixedStep_sufficient_descent n X Z Y Λ hr ht hsmooth hw
  have htau : τ ≤ 1 - (t : ℝ) * L / 2 := by linarith [(le_div_iff₀ hL).mp hle]
  have hmul : τ * (t : ℝ) * ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2 ≤
      (t : ℝ) * (1 - (t : ℝ) * L / 2) * ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2 := by
    rw [mul_comm τ (t : ℝ)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htau (NNReal.coe_nonneg t)) (sq_nonneg _)
  have hnext_top : tildeRL2 R (pgdFixedStep n X Z Y Λ R η μ t w) ≠ ⊤ := by
    rw [pgdFixedStep_def]
    exact TauCeti.apply_proxGradStep_ne_top (relaxedGradL2 n X Z Y Λ η μ)
      hr.isProper hr.lowerSemicontinuous hr.convex_epigraph ht w
  rw [PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hnext_top,
    PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hw, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hnext_top,
    PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hw, EReal.toReal_coe, EReal.toReal_coe] at hdesc
  linarith [hdesc, hmul]

/-- Finite termination of backtracking line search (`exists_pgdBacktrackExponent`). -/
theorem exists_pgdBacktrackExponent {R : Euc p × Euc q → EReal} {η μ τ θ L : ℝ} {t₀ : NNReal}
    (hr : TauCeti.InGamma0 (tildeRL2 R))
    (hτ : τ ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) (ht₀ : 0 < t₀) (hL : 0 < L)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {w : WithLp 2 (Euc p × Euc q)} (hw : tildeRL2 R w ≠ ⊤) :
    ∃ s : ℕ, pgdBacktrackCond n X Z Y Λ R η μ τ (Real.toNNReal ((t₀ : ℝ) * θ ^ s)) w := by
  have htend : Tendsto (fun s : ℕ ↦ (t₀ : ℝ) * θ ^ s) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2)
  obtain ⟨s, hs⟩ := (htend.eventually
    (Iic_mem_nhds (div_pos (mul_pos zero_lt_two (sub_pos.mpr hτ.2)) hL))).exists
  have ht_pos : 0 < Real.toNNReal ((t₀ : ℝ) * θ ^ s) :=
    Real.toNNReal_pos.mpr (mul_pos (NNReal.coe_pos.mpr ht₀) (pow_pos hθ.1 s))
  refine ⟨s, pgdBacktrackCond_of_le n X Z Y Λ hr ht_pos hL hsmooth hw ?_⟩
  rwa [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg t₀) (pow_nonneg hθ.1.le s))]

/-- Smallest backtracking exponent `s : ℕ` satisfying `pgdBacktrackCond`. -/
noncomputable def pgdBacktrackExponent (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : ℕ :=
  sInf {s : ℕ | pgdBacktrackCond n X Z Y Λ R η μ τ (Real.toNNReal ((t₀ : ℝ) * θ ^ s)) w}

/-- Definitional unfolding of `pgdBacktrackExponent`. -/
theorem pgdBacktrackExponent_def (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackExponent n X Z Y Λ R η μ τ θ t₀ w =
      sInf {s : ℕ | pgdBacktrackCond n X Z Y Λ R η μ τ (Real.toNNReal ((t₀ : ℝ) * θ ^ s)) w} := by
  rfl

/-- Backtracking stepsize `t₀ * θ ^ s` selected by `pgdBacktrackExponent`. -/
noncomputable def pgdBacktrackStepsize (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : NNReal :=
  Real.toNNReal ((t₀ : ℝ) * θ ^ pgdBacktrackExponent n X Z Y Λ R η μ τ θ t₀ w)

/-- Definitional unfolding of `pgdBacktrackStepsize`. -/
theorem pgdBacktrackStepsize_def (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w =
      Real.toNNReal ((t₀ : ℝ) * θ ^ pgdBacktrackExponent n X Z Y Λ R η μ τ θ t₀ w) := by rfl

/-- Single backtracking PGD step. -/
noncomputable def pgdBacktrackStep (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) : WithLp 2 (Euc p × Euc q) :=
  pgdFixedStep n X Z Y Λ R η μ (pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w) w

/-- Definitional unfolding of `pgdBacktrackStep`. -/
theorem pgdBacktrackStep_def (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackStep n X Z Y Λ R η μ τ θ t₀ w =
      pgdFixedStep n X Z Y Λ R η μ (pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w) w := by
  rfl

/-- State tuple `(\bar{w}^k, w^k, t_k)` of Algorithm `alg:pgd with bt` (`FS-Theory.tex:502--526`).
-/
structure PgdBacktrackState (p q : ℕ) where
  /-- Previous iterate $\bar{w}^k$. -/
  wBar : WithLp 2 (Euc p × Euc q)
  /-- Current iterate $w^k$. -/
  w : WithLp 2 (Euc p × Euc q)
  /-- Accepted stepsize $t_k$. -/
  stepsize : NNReal

/-- Initial state of Algorithm `alg:pgd with bt` (`FS-Theory.tex:507--510`). -/
noncomputable def pgdBacktrackInit (R : Euc p × Euc q → EReal) (η μ : ℝ) (t₀ : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) : PgdBacktrackState p q :=
  ⟨w₀, pgdFixedStep n X Z Y Λ R η μ t₀ w₀, t₀⟩

/-- Definitional unfolding of `pgdBacktrackInit`. -/
theorem pgdBacktrackInit_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (t₀ : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackInit n X Z Y Λ R η μ t₀ w₀ =
      ⟨w₀, pgdFixedStep n X Z Y Λ R η μ t₀ w₀, t₀⟩ := by rfl

/-- Single transition of Algorithm `alg:pgd with bt` (`FS-Theory.tex:516--524`). -/
noncomputable def pgdBacktrackNextState (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (st : PgdBacktrackState p q) : PgdBacktrackState p q :=
  let tNext := pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ st.w
  ⟨st.w, pgdFixedStep n X Z Y Λ R η μ tNext st.w, tNext⟩

/-- Definitional unfolding of `pgdBacktrackNextState`. -/
theorem pgdBacktrackNextState_def (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (st : PgdBacktrackState p q) :
    pgdBacktrackNextState n X Z Y Λ R η μ τ θ t₀ st =
      let tNext := pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ st.w
      ⟨st.w, pgdFixedStep n X Z Y Λ R η μ tNext st.w, tNext⟩ := by rfl

/-- `k`-th state of Algorithm `alg:pgd with bt` (`FS-Theory.tex:502--530`). -/
noncomputable def pgdBacktrackIter (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) (k : ℕ) : PgdBacktrackState p q :=
  (pgdBacktrackNextState n X Z Y Λ R η μ τ θ t₀)^[k] (pgdBacktrackInit n X Z Y Λ R η μ t₀ w₀)

/-- Definitional unfolding of `pgdBacktrackIter`. -/
theorem pgdBacktrackIter_def (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) (k : ℕ) :
    pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k =
      (pgdBacktrackNextState n X Z Y Λ R η μ τ θ t₀)^[k]
        (pgdBacktrackInit n X Z Y Λ R η μ t₀ w₀) := by rfl

/-- Zero-step evaluation of `pgdBacktrackIter`. -/
@[simp] theorem pgdBacktrackIter_zero (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ 0 =
      pgdBacktrackInit n X Z Y Λ R η μ t₀ w₀ := by rfl

/-- Successor step of `pgdBacktrackIter`. -/
@[simp] theorem pgdBacktrackIter_succ (R : Euc p × Euc q → EReal) (η μ τ θ : ℝ) (t₀ : NNReal)
    (w₀ : WithLp 2 (Euc p × Euc q)) (k : ℕ) :
    pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ (k + 1) =
      pgdBacktrackNextState n X Z Y Λ R η μ τ θ t₀
        (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k) := by
  rw [pgdBacktrackIter_def]; exact Function.iterate_succ_apply' _ _ _

/-- Positivity of `pgdBacktrackStepsize`. -/
theorem pgdBacktrackStepsize_pos (R : Euc p × Euc q → EReal) (η μ τ : ℝ) {θ : ℝ} {t₀ : NNReal}
    (hθ : 0 < θ) (ht₀ : 0 < t₀) (w : WithLp 2 (Euc p × Euc q)) :
    0 < pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w := by
  rw [pgdBacktrackStepsize_def, Real.toNNReal_pos]
  exact mul_pos (NNReal.coe_pos.mpr ht₀) (pow_pos hθ _)

/-- Upper bound `pgdBacktrackStepsize ≤ t₀`. -/
theorem pgdBacktrackStepsize_le (R : Euc p × Euc q → EReal) (η μ τ : ℝ) {θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (t₀ : NNReal) (w : WithLp 2 (Euc p × Euc q)) :
    pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w ≤ t₀ := by
  rw [pgdBacktrackStepsize_def, Real.toNNReal_le_iff_le_coe]
  exact mul_le_of_le_one_right (NNReal.coe_nonneg t₀) (pow_le_one₀ hθ.1 hθ.2)

/-- Accepted backtracking stepsize satisfies `pgdBacktrackCond`. -/
theorem pgdBacktrackCond_stepsize {R : Euc p × Euc q → EReal} {η μ τ θ L : ℝ} {t₀ : NNReal}
    (hr : TauCeti.InGamma0 (tildeRL2 R))
    (hτ : τ ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) (ht₀ : 0 < t₀) (hL : 0 < L)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {w : WithLp 2 (Euc p × Euc q)} (hw : tildeRL2 R w ≠ ⊤) :
    pgdBacktrackCond n X Z Y Λ R η μ τ
      (pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w) w := by
  let ⟨s, hs⟩ := exists_pgdBacktrackExponent n X Z Y Λ hr hτ hθ ht₀ hL hsmooth hw
  have hne : {s : ℕ | pgdBacktrackCond n X Z Y Λ R η μ τ
      (Real.toNNReal ((t₀ : ℝ) * θ ^ s)) w}.Nonempty := ⟨s, hs⟩
  rw [pgdBacktrackStepsize_def, pgdBacktrackExponent_def]
  exact Nat.sInf_mem hne

/-- Uniform lower bound `min t₀ (2 * θ * (1 - τ) / L) ≤ pgdBacktrackStepsize`. -/
theorem pgdBacktrackStepsize_ge_min {R : Euc p × Euc q → EReal} {η μ : ℝ} (τ : ℝ) {θ L : ℝ}
    {t₀ : NNReal} (hr : TauCeti.InGamma0 (tildeRL2 R)) (hθ : θ ∈ Ioo 0 1) (ht₀ : 0 < t₀)
    (hL : 0 < L)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {w : WithLp 2 (Euc p × Euc q)} (hw : tildeRL2 R w ≠ ⊤) :
    min (t₀ : ℝ) (2 * θ * (1 - τ) / L) ≤
      (pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w : ℝ) := by
  rw [pgdBacktrackStepsize_def, Real.coe_toNNReal _
    (mul_nonneg (NNReal.coe_nonneg t₀) (pow_nonneg hθ.1.le _))]
  cases hs : pgdBacktrackExponent n X Z Y Λ R η μ τ θ t₀ w with
  | zero => rw [pow_zero, mul_one]; exact min_le_left _ _
  | succ m =>
    have hnot : ¬ pgdBacktrackCond n X Z Y Λ R η μ τ (Real.toNNReal ((t₀ : ℝ) * θ ^ m)) w := by
      rw [pgdBacktrackExponent_def] at hs
      exact Nat.notMem_of_lt_sInf (lt_of_lt_of_eq (Nat.lt_succ_self m) hs.symm)
    have hm_pos : 0 < Real.toNNReal ((t₀ : ℝ) * θ ^ m) :=
      Real.toNNReal_pos.mpr (mul_pos (NNReal.coe_pos.mpr ht₀) (pow_pos hθ.1 m))
    have hm_gt : 2 * (1 - τ) / L < (t₀ : ℝ) * θ ^ m := by
      by_contra! hle
      exact hnot (pgdBacktrackCond_of_le n X Z Y Λ hr hm_pos hL hsmooth hw <| by
        rwa [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg t₀) (pow_nonneg hθ.1.le m))])
    have hmul := mul_lt_mul_of_pos_left hm_gt hθ.1
    rw [show θ * (2 * (1 - τ) / L) = 2 * θ * (1 - τ) / L by ring,
      show θ * ((t₀ : ℝ) * θ ^ m) = (t₀ : ℝ) * θ ^ (m + 1) by ring] at hmul
    exact (min_le_right _ _).trans hmul.le

/-- Explicit backtracking sufficient-decrease inequality with repaired denominator
$M_{\mathrm{rep}} = \frac{2 t_0 \tau \theta (1 - \tau)}{\max\{2 \theta (1 - \tau), t_0 L\}}$. -/
theorem pgdBacktrackStep_sufficient_descent {R : Euc p × Euc q → EReal} {η μ τ θ L : ℝ}
    {t₀ : NNReal} (hr : TauCeti.InGamma0 (tildeRL2 R))
    (hτ : τ ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) (ht₀ : 0 < t₀) (hL : 0 < L)
    (hsmooth : ∀ x y : WithLp 2 (Euc p × Euc q),
      relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
        ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2)
    {w : WithLp 2 (Euc p × Euc q)} (hw : tildeRL2 R w ≠ ⊤) :
    (PhiL2 n X Z Y Λ R η μ (pgdBacktrackStep n X Z Y Λ R η μ τ θ t₀ w)).toReal +
        ((2 * (t₀ : ℝ) * τ * θ * (1 - τ)) / max (2 * θ * (1 - τ)) ((t₀ : ℝ) * L)) *
          ‖pgdGradMapping n X Z Y Λ R η μ t₀ w‖ ^ 2 ≤
      (PhiL2 n X Z Y Λ R η μ w).toReal := by
  set t := pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ w
  have ht_pos : 0 < t := pgdBacktrackStepsize_pos n X Z Y Λ R η μ τ hθ.1 ht₀ w
  have ht_le : t ≤ t₀ := pgdBacktrackStepsize_le n X Z Y Λ R η μ τ ⟨hθ.1.le, hθ.2.le⟩ t₀ w
  have hmin := pgdBacktrackStepsize_ge_min n X Z Y Λ τ hr hθ ht₀ hL hsmooth hw
  have hcond : pgdBacktrackCond n X Z Y Λ R η μ τ t w :=
    pgdBacktrackCond_stepsize n X Z Y Λ hr hτ hθ ht₀ hL hsmooth hw
  rw [pgdBacktrackCond_iff_gradMapping n X Z Y Λ R η μ τ ht_pos] at hcond
  have hnext_top : tildeRL2 R (pgdFixedStep n X Z Y Λ R η μ t w) ≠ ⊤ := by
    rw [pgdFixedStep_def]
    exact TauCeti.apply_proxGradStep_ne_top (relaxedGradL2 n X Z Y Λ η μ)
      hr.isProper hr.lowerSemicontinuous hr.convex_epigraph ht_pos w
  rw [PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hnext_top,
    PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hw, ← EReal.coe_add, EReal.coe_le_coe_iff]
    at hcond
  have hmin_eq : τ * min (t₀ : ℝ) (2 * θ * (1 - τ) / L) =
      (2 * (t₀ : ℝ) * τ * θ * (1 - τ)) / max (2 * θ * (1 - τ)) ((t₀ : ℝ) * L) := by
    have hnum_pos : 0 < 2 * θ * (1 - τ) := mul_pos (mul_pos zero_lt_two hθ.1) (sub_pos.mpr hτ.2)
    have ht0_pos : (0 : ℝ) < t₀ := NNReal.coe_pos.mpr ht₀
    rcases le_total ((t₀ : ℝ) * L) (2 * θ * (1 - τ)) with hle | hle
    · rw [max_eq_left hle, min_eq_left ((le_div_iff₀ hL).mpr hle)]
      exact (eq_div_iff hnum_pos.ne').mpr (by ring)
    · rw [max_eq_right hle, min_eq_right ((div_le_iff₀ hL).mpr hle)]
      exact (eq_div_iff (mul_pos ht0_pos hL).ne').mpr (by field_simp [hL.ne'])
  have hant := (gradMapping_norm_antitone (relaxedGradL2 n X Z Y Λ η μ) hr.isProper
    hr.lowerSemicontinuous hr.convex_epigraph ht_pos ht_le w).1
  have hsq : ‖pgdGradMapping n X Z Y Λ R η μ t₀ w‖ ^ 2 ≤
      ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hant 2
  have hdrop : (2 * (t₀ : ℝ) * τ * θ * (1 - τ)) / max (2 * θ * (1 - τ)) ((t₀ : ℝ) * L) *
      ‖pgdGradMapping n X Z Y Λ R η μ t₀ w‖ ^ 2 ≤
      τ * (t : ℝ) * ‖pgdGradMapping n X Z Y Λ R η μ t w‖ ^ 2 := by
    rw [← hmin_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmin hτ.1.le) hsq (sq_nonneg _)
      (mul_nonneg hτ.1.le (NNReal.coe_nonneg t))
  rw [pgdBacktrackStep_def, PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hnext_top,
    PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) hw, EReal.toReal_coe, EReal.toReal_coe]
  linarith [hdrop, hcond]

end

end PgdAlgorithms

/-! ### Basic Assumptions (A)--(C) and Section 6 Localization -/

section Localization

/-- Basic Assumption (A) (`FS-Theory.tex:552`): closedness, convexity, and properness of `r`. -/
def PgdAssumptionA {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
    (r : H → EReal) : Prop :=
  TauCeti.InGamma0 r

/-- Definitional unfolding of `PgdAssumptionA`. -/
theorem pgdAssumptionA_def {H : Type*} [TopologicalSpace H] [AddCommMonoid H] [Module ℝ H]
    (r : H → EReal) : PgdAssumptionA r = TauCeti.InGamma0 r := by rfl

/-- Basic Assumption (B) (`FS-Theory.tex:553--556`): `u` is closed, proper, has convex effective
domain containing `dom(r)` in its interior, and is `L`-smooth on `interior (dom u)` with
gradient `g`. -/
def PgdAssumptionB {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → EReal) (g : H → H) (r : H → EReal) (L : ℝ) : Prop :=
  TauCeti.IsProper u ∧ LowerSemicontinuous u ∧ Convex ℝ {w : H | u w ≠ ⊤} ∧
    {w : H | r w ≠ ⊤} ⊆ interior {w : H | u w ≠ ⊤} ∧ 0 < L ∧
    (∀ w ∈ interior {w : H | u w ≠ ⊤},
      u w ≠ ⊥ ∧ u w ≠ ⊤ ∧ HasFDerivAt (fun x ↦ (u x).toReal) (innerSL ℝ (g w)) w) ∧
    (∀ x ∈ interior {w : H | u w ≠ ⊤}, ∀ y ∈ interior {w : H | u w ≠ ⊤},
      ‖g x - g y‖ ≤ L * ‖x - y‖)

/-- Definitional unfolding of `PgdAssumptionB`. -/
theorem pgdAssumptionB_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : H → EReal) (g : H → H) (r : H → EReal) (L : ℝ) :
    PgdAssumptionB u g r L =
      (TauCeti.IsProper u ∧ LowerSemicontinuous u ∧ Convex ℝ {w : H | u w ≠ ⊤} ∧
        {w : H | r w ≠ ⊤} ⊆ interior {w : H | u w ≠ ⊤} ∧ 0 < L ∧
        (∀ w ∈ interior {w : H | u w ≠ ⊤},
          u w ≠ ⊥ ∧ u w ≠ ⊤ ∧ HasFDerivAt (fun x ↦ (u x).toReal) (innerSL ℝ (g w)) w) ∧
        (∀ x ∈ interior {w : H | u w ≠ ⊤}, ∀ y ∈ interior {w : H | u w ≠ ⊤},
          ‖g x - g y‖ ≤ L * ‖x - y‖)) := by rfl

/-- Basic Assumption (C) (`FS-Theory.tex:557--558`): existence of a finite global minimizer. -/
def PgdAssumptionC {H : Type*} (Φ : H → EReal) : Prop :=
  ∃ wStar : H, IsMinOn Φ Set.univ wStar ∧ Φ wStar ≠ ⊥ ∧ Φ wStar ≠ ⊤

/-- Definitional unfolding of `PgdAssumptionC`. -/
theorem pgdAssumptionC_def {H : Type*} (Φ : H → EReal) :
    PgdAssumptionC Φ = (∃ wStar : H, IsMinOn Φ Set.univ wStar ∧ Φ wStar ≠ ⊥ ∧ Φ wStar ≠ ⊤) := by
  rfl

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

private lemma hasFDerivAt_relaxedValueFun_innerSL (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (w : WithLp 2 (Euc p × Euc q)) :
    HasFDerivAt (fun x : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ x.ofLp)
      (innerSL ℝ (relaxedGradL2 n X Z Y Λ η μ w)) w :=
  ((hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).hasFDerivAt).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by
      rw [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, relaxedGradL2_def])

/-- Global verification of `PgdAssumptionB` for `relaxedValueFun` on `WithLp 2 (Euc p × Euc q)`
with $L = \eta (1 + \eta / (\eta - \bar\eta))$. -/
theorem pgdAssumptionB_relaxedValueFun_global (hΛ : ∀ i, (Λ i).PosDef)
    (R : Euc p × Euc q → EReal) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ) :
    PgdAssumptionB
      (fun w : WithLp 2 (Euc p × Euc q) ↦ (relaxedValueFun n X Z Y Λ η μ w.ofLp : EReal))
      (relaxedGradL2 n X Z Y Λ η μ) (tildeRL2 R)
      (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) := by
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hsub_pos : 0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) :=
    sub_pos.mpr hη
  have hdom : {w : WithLp 2 (Euc p × Euc q) |
      (relaxedValueFun n X Z Y Λ η μ w.ofLp : EReal) ≠ ⊤} = Set.univ := by
    ext w; simp [EReal.coe_ne_top]
  have hsub_int : {w : WithLp 2 (Euc p × Euc q) | tildeRL2 R w ≠ ⊤} ⊆
      interior {w : WithLp 2 (Euc p × Euc q) |
        (relaxedValueFun n X Z Y Λ η μ w.ofLp : EReal) ≠ ⊤} := by
    rw [hdom, interior_univ]; exact subset_univ _
  refine ⟨TauCeti.isProper_coe _, (continuous_coe_real_ereal.comp
      ((continuous_relaxedValueFun n X Z Y Λ hΛ hη hμ).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)).continuous)).lowerSemicontinuous,
    hdom ▸ convex_univ, hsub_int, by positivity,
    fun w _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by
      simpa only [EReal.toReal_coe] using
        hasFDerivAt_relaxedValueFun_innerSL n X Z Y Λ hΛ hη hμ w⟩,
    fun x _ y _ ↦ by
      rw [← relaxedGradL2_eq_gradient n X Z Y Λ hΛ hη hμ,
        ← relaxedGradL2_eq_gradient n X Z Y Λ hΛ hη hμ]
      exact norm_gradient_relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ x y⟩

/-- Global quadratic upper bound (`descent lemma`) for `relaxedValueFun` on
`WithLp 2 (Euc p × Euc q)`. -/
theorem relaxedValueFun_quadratic_descent (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (x y : WithLp 2 (Euc p × Euc q)) :
    relaxedValueFun n X Z Y Λ η μ y.ofLp ≤ relaxedValueFun n X Z Y Λ η μ x.ofLp +
      ⟪relaxedGradL2 n X Z Y Λ η μ x, y - x⟫ +
      (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) / 2 *
        ‖y - x‖ ^ 2 :=
  TauCeti.apply_le_add_inner_add_div_norm_sq
    (hasFDerivAt_relaxedValueFun_innerSL n X Z Y Λ hΛ hη hμ)
    (fun u v ↦ by
      rw [← relaxedGradL2_eq_gradient n X Z Y Λ hΛ hη hμ,
        ← relaxedGradL2_eq_gradient n X Z Y Λ hΛ hη hμ]
      exact norm_gradient_relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ u v) x y

/-- Verification of `PgdAssumptionC` for `PhiL2` under `thm:relaxed existence`. -/
theorem pgdAssumptionC_PhiL2 (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) :
    PgdAssumptionC (PhiL2 n X Z Y Λ R η μ) := by
  obtain ⟨⟨xStar, wStar⟩, hwStar_cone, -, -, hmin_top, hmin⟩ :=
    exists_finite_minOn_relaxedJointObj n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond hR_dom
  let wL : WithLp 2 (Euc p × Euc q) := WithLp.toLp 2 wStar
  have hwL_le : PhiL2 n X Z Y Λ R η μ wL ≤ relaxedJointObj n X Z Y Λ R η μ (xStar, wStar) := by
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, relaxedJointObj_def,
      show wL.ofLp = wStar from rfl,
      VariationalAnalysis.charIndicator_of_mem hwStar_cone, add_zero, add_zero]
    exact add_le_add (coe_relaxedValueFun_le n X Z Y Λ hΛ hη hμ wStar xStar) le_rfl
  refine ⟨wL, fun w _ ↦ ?_, (by
      rw [PhiL2_def]
      exact TauCeti.erealCompositeObj_ne_bot (tildeRL2_ne_bot hR_bot) wL),
    ne_top_of_le_ne_top hmin_top hwL_le⟩
  change PhiL2 n X Z Y Λ R η μ wL ≤ PhiL2 n X Z Y Λ R η μ w
  by_cases hw_cone : w.ofLp ∈ nonnegCone p q
  · by_cases hw_top : R w.ofLp = ⊤
    · have hphi_top : PhiL2 n X Z Y Λ R η μ w = ⊤ := by
        rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, hw_top, EReal.top_add_of_ne_bot
          (VariationalAnalysis.charIndicator_ne_bot _ _), EReal.coe_add_top]
      rw [hphi_top]; exact le_top
    · have hphi_eq : PhiL2 n X Z Y Λ R η μ w =
          relaxedJointObj n X Z Y Λ R η μ (relaxedSolMap n X Z Y Λ η μ w.ofLp, w.ofLp) := by
        rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, relaxedJointObj_def,
          coe_relaxedValueFun_eq n X Z Y Λ hΛ hη hμ w.ofLp,
          VariationalAnalysis.charIndicator_of_mem hw_cone, add_zero, add_zero]
      exact hwL_le.trans ((hmin (mem_univ _)).trans_eq hphi_eq.symm)
  · have hphi_top : PhiL2 n X Z Y Λ R η μ w = ⊤ := by
      rw [← Phi_eq_PhiL2, Phi_def, tildeR_eq_top_of_not_nonneg hR_bot hw_cone, EReal.coe_add_top]
    rw [hphi_top]; exact le_top

/-- Localized domain $\mathfrak{D}(\omega,\varepsilon) :=
\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max} + \varepsilon \mathbf{1}, \zeta + \varepsilon,
\omega + \varepsilon)$ (`FS-Theory.tex:2038--2039`). -/
noncomputable def localizedDomainDfr (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ω ε : ℝ) : Set (Euc p × Euc q) :=
  smoothedSublevelHull n X Z Y Λ R η μ
    (γmax + ε • WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)) (ζ + ε) (ω + ε)

/-- Definitional unfolding of `localizedDomainDfr`. -/
theorem localizedDomainDfr_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ω ε : ℝ) :
    localizedDomainDfr n X Z Y Λ R η μ γmax ζ ω ε = smoothedSublevelHull n X Z Y Λ R η μ
      (γmax + ε • WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)) (ζ + ε) (ω + ε) := by rfl

/-- Localized smooth term $\hat{u}_{\eta,\mu} := u_{\eta,\mu} +
\delta_{\mathfrak{D}(\bar\omega,\bar\varepsilon)}$ (`\eqref{eq:hats}`, `FS-Theory.tex:2043`). -/
noncomputable def hatU (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ωBar εBar : ℝ) (w : Euc p × Euc q) : EReal :=
  (relaxedValueFun n X Z Y Λ η μ w : EReal) +
    VariationalAnalysis.charIndicator (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar εBar) w

/-- Definitional unfolding of `hatU`. -/
theorem hatU_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ωBar εBar : ℝ) (w : Euc p × Euc q) :
    hatU n X Z Y Λ R η μ γmax ζ ωBar εBar w = (relaxedValueFun n X Z Y Λ η μ w : EReal) +
      VariationalAnalysis.charIndicator
        (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar εBar) w := by rfl

/-- Localized nonsmooth term $\hat{R} := \widetilde{R} + \delta_{\mathfrak{D}(\bar\omega,0)}$
(`\eqref{eq:hats}`, `FS-Theory.tex:2044, 2063`). -/
noncomputable def hatR (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ωBar : ℝ) (w : Euc p × Euc q) : EReal :=
  tildeR R w +
    VariationalAnalysis.charIndicator (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar 0) w

/-- Definitional unfolding of `hatR`. -/
theorem hatR_def (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ωBar : ℝ) (w : Euc p × Euc q) :
    hatR n X Z Y Λ R η μ γmax ζ ωBar w = tildeR R w +
      VariationalAnalysis.charIndicator (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar 0) w := by
  rfl

/-- Nonempty interior of $\mathfrak{D}(\omega,\varepsilon)$ when $\omega \ge 0$, $\varepsilon > 0$,
and $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta) \ne \emptyset$ (`FS-Theory.tex:2069--2070`). -/
theorem localizedDomainDfr_nonempty_interior (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ : ℝ) {ω ε : ℝ} (hω : 0 ≤ ω) (hε : 0 < ε)
    (hV : (valueBoundSublevel n X Z Y Λ R η μ γmax ζ).Nonempty) :
    (interior (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ω ε)).Nonempty := by
  refine nonempty_interior_smoothedSublevelHull n X Z Y Λ R η μ _ _ (by linarith) ?_
  obtain ⟨w, hw⟩ := hV
  rw [mem_valueBoundSublevel_iff] at hw
  refine ⟨w, (mem_valueBoundSublevel_iff _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hw.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)), fun j ↦ ?_⟩⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]; linarith [hw.2 j]

/-- Strict domain inclusion $\mathrm{dom}(\hat{R}) \subseteq
\mathrm{int}(\mathfrak{D}(\omega,\varepsilon))$ for $\omega \ge 0$ and $\varepsilon > 0$
(`FS-Theory.tex:2070`). -/
theorem dom_hatR_subset_interior_Dfr {R : Euc p × Euc q → EReal} (hR_bot : ∀ w, R w ≠ ⊥)
    (η μ : ℝ) (γmax : Euc q) (ζ : ℝ) {ω ε : ℝ} (hω : 0 ≤ ω) (hε : 0 < ε) :
    {w : Euc p × Euc q | hatR n X Z Y Λ R η μ γmax ζ ω w ≠ ⊤} ⊆
      interior (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ω ε) := by
  intro w hw
  have hw_D0 : w ∈ localizedDomainDfr n X Z Y Λ R η μ γmax ζ ω 0 := by
    by_contra hnot
    exact hw (by
      rw [hatR_def, VariationalAnalysis.charIndicator_of_notMem hnot]
      exact EReal.add_top_of_ne_bot (tildeR_ne_bot hR_bot w))
  refine mem_interior.mpr ⟨Metric.ball w ε, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hε⟩
  set d : Euc p × Euc q := y - w
  have hd : ‖d‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm, d] using hy
  set T := localizedDomainDfr n X Z Y Λ R η μ γmax ζ ω ε
  have hT_cl : IsClosed T := by
    dsimp only [T]; rw [localizedDomainDfr_def, smoothedSublevelHull_def]; exact isClosed_closure
  have hpre_cl : IsClosed ((fun u : Euc p × Euc q ↦ u + d) ⁻¹' T) :=
    hT_cl.preimage (continuous_id.add continuous_const)
  have hpre_conv : Convex ℝ ((fun u : Euc p × Euc q ↦ u + d) ⁻¹' T) := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v) + d ∈ T
    rw [show (a • u + b • v) + d = a • (u + d) + b • (v + d) by
      rw [smul_add, smul_add]; nth_rw 1 [← one_smul ℝ d, ← hab, add_smul]; abel]
    exact (convex_smoothedSublevelHull n X Z Y Λ R η μ _ _ _) hu hv ha hb hab
  have hbase : valueBoundSublevel n X Z Y Λ R η μ γmax ζ + ω • unitClosedBallProd p q ⊆
      (fun u : Euc p × Euc q ↦ u + d) ⁻¹' T := by
    rintro _ ⟨v, hv, _, ⟨b, hb, rfl⟩, rfl⟩
    change v + ω • b + d ∈ T
    have hv' : v ∈ valueBoundSublevel n X Z Y Λ R η μ
        (γmax + ε • WithLp.toLp 2 fun _ : Fin q ↦ (1 : ℝ)) (ζ + ε) := by
      rw [mem_valueBoundSublevel_iff] at hv ⊢
      refine ⟨hv.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)), fun j ↦ ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one]; linarith [hv.2 j]
    have hωε : 0 < ω + ε := by linarith
    have hball : ω • b + d ∈ (ω + ε) • unitClosedBallProd p q := by
      refine ⟨(ω + ε)⁻¹ • (ω • b + d), ?_, by simp [smul_inv_smul₀ hωε.ne']⟩
      rw [mem_unitClosedBallProd_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hωε).le,
        inv_mul_le_iff₀ hωε, mul_one]
      calc ‖ω • b + d‖ ≤ ‖ω • b‖ + ‖d‖ := norm_add_le _ _
        _ ≤ ω * ‖b‖ + ε := by rw [norm_smul, Real.norm_of_nonneg hω]; linarith
        _ ≤ ω * 1 + ε := by gcongr; exact (mem_unitClosedBallProd_iff b).mp hb
        _ = ω + ε := by ring
    rw [add_assoc]
    dsimp only [T]
    rw [localizedDomainDfr_def, smoothedSublevelHull_def]
    exact subset_closure (subset_convexHull ℝ _ ⟨v, hv', ω • b + d, hball, rfl⟩)
  have hsub := hpre_cl.closure_subset_iff.mpr (convexHull_min hbase hpre_conv)
  simp only [localizedDomainDfr_def, add_zero, zero_smul, smoothedSublevelHull_def] at hw_D0
  simpa only [mem_preimage, d, add_sub_cancel] using hsub hw_D0

/-- Lipschitz continuity of $\nabla \hat{u}_{\eta,\mu}$ on
$\mathrm{int}(\mathfrak{D}(\bar\omega,\bar\varepsilon))$ (`FS-Theory.tex:2071--2075`). -/
theorem hatU_lipschitzGrad_on_Dfr (hΛ : ∀ i, (Λ i).PosDef)
    (R : Euc p × Euc q → EReal) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (γmax : Euc q) (ζ ωBar εBar : ℝ) :
    let K_grad : NNReal :=
      ⟨η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))),
        by have := (weakConvexityBarEta_nonneg n Z Λ _).trans hη.le
           have := sub_pos.mpr hη; positivity⟩
    LipschitzOnWith K_grad
      (gradient (fun u : WithLp 2 (Euc p × Euc q) ↦
        (hatU n X Z Y Λ R η μ γmax ζ ωBar εBar u.ofLp).toReal))
      {w : WithLp 2 (Euc p × Euc q) |
        w.ofLp ∈ interior (localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar εBar)} := by
  intro K_grad w₁ hw₁ w₂ hw₂
  let D := localizedDomainDfr n X Z Y Λ R η μ γmax ζ ωBar εBar
  have hgrad_eq : ∀ w : WithLp 2 (Euc p × Euc q), w.ofLp ∈ interior D →
      gradient (fun u : WithLp 2 (Euc p × Euc q) ↦
        (hatU n X Z Y Λ R η μ γmax ζ ωBar εBar u.ofLp).toReal) w =
      gradient (fun u : WithLp 2 (Euc p × Euc q) ↦
        relaxedValueFun n X Z Y Λ η μ u.ofLp) w := fun w hw ↦ by
    have hev : (fun u : WithLp 2 (Euc p × Euc q) ↦
          (hatU n X Z Y Λ R η μ γmax ζ ωBar εBar u.ofLp).toReal) =ᶠ[𝓝 w]
        fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp := by
      have hcont := (WithLp.prodContinuousLinearEquiv 2 ℝ (Euc p) (Euc q)).continuous
      have hnhds := hcont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hw)
      filter_upwards [hnhds] with u hu
      have hu' : u.ofLp ∈ interior D := hu
      change (hatU n X Z Y Λ R η μ γmax ζ ωBar εBar u.ofLp).toReal = _
      rw [hatU_def, VariationalAnalysis.charIndicator_of_mem (interior_subset hu'), add_zero,
        EReal.toReal_coe]
    exact ((hasGradientAt_relaxedValueFun n X Z Y Λ hΛ hη hμ w).congr_of_eventuallyEq
      hev).gradient.trans (gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ w).symm
  rw [hgrad_eq w₁ hw₁, hgrad_eq w₂ hw₂]
  exact (lipschitzWith_gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ) w₁ w₂

private lemma mem_valueBoundSublevel_of_PhiL2_le {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (η μ : ℝ) (γmax : Euc q) (ζ : ℝ)
    {w : WithLp 2 (Euc p × Euc q)} (hw_top : tildeRL2 R w ≠ ⊤)
    (hle : (PhiL2 n X Z Y Λ R η μ w).toReal ≤ ζ) (hγ : ∀ j, w.ofLp.2 j ≤ γmax j) :
    w.ofLp ∈ valueBoundSublevel n X Z Y Λ R η μ γmax ζ := by
  have hcone : w.ofLp ∈ nonnegCone p q := mem_nonnegCone_of_tildeR_ne_top (tildeR_ne_bot hR_bot _)
    hw_top
  have hR_top : R w.ofLp ≠ ⊤ := fun htop ↦ hw_top <| by
    rw [tildeRL2_def, tildeR_def, htop, EReal.top_add_of_ne_bot
      (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have hphi : PhiL2 n X Z Y Λ R η μ w =
      ((relaxedValueFun n X Z Y Λ η μ w.ofLp + (R w.ofLp).toReal : ℝ) : EReal) := by
    rw [← Phi_eq_PhiL2, Phi_def, tildeR_def, VariationalAnalysis.charIndicator_of_mem hcone,
      add_zero, EReal.coe_add, EReal.coe_toReal hR_top (hR_bot _)]
  rw [hphi, EReal.toReal_coe] at hle
  rw [mem_valueBoundSublevel_iff, VariationalAnalysis.charIndicator_of_mem hcone, add_zero,
    ← EReal.coe_toReal hR_top (hR_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact ⟨hle, hγ⟩

/-- Level-set invariance of fixed-stepsize PGD (`alg:MSR3`) while $\gamma^k \le \gamma_{\max}$. -/
theorem pgdFixedRun_mem_valueBoundSublevel (hΛ : ∀ i, (Λ i).PosDef)
    {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤) {α : NNReal} (hα : 0 < α)
    (hαL : (α : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ
      (fun i ↦ (hΛ i).isHermitian)))) ≤ 2)
    (γmax : Euc q) {w₀ : WithLp 2 (Euc p × Euc q)} (hw₀ : tildeRL2 R w₀ ≠ ⊤) (k : ℕ)
    (hγ : ∀ j, (pgdFixedRun n X Z Y Λ R η μ α w₀ k).ofLp.2 j ≤ γmax j) :
    tildeRL2 R (pgdFixedRun n X Z Y Λ R η μ α w₀ k) ≠ ⊤ ∧
      PhiL2 n X Z Y Λ R η μ (pgdFixedRun n X Z Y Λ R η μ α w₀ k) ≠ ⊤ ∧
      (pgdFixedRun n X Z Y Λ R η μ α w₀ k).ofLp ∈
        valueBoundSublevel n X Z Y Λ R η μ γmax (PhiL2 n X Z Y Λ R η μ w₀).toReal := by
  have hr := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
  have hinv : ∀ m : ℕ, tildeRL2 R (pgdFixedRun n X Z Y Λ R η μ α w₀ m) ≠ ⊤ ∧
      (PhiL2 n X Z Y Λ R η μ (pgdFixedRun n X Z Y Λ R η μ α w₀ m)).toReal ≤
        (PhiL2 n X Z Y Λ R η μ w₀).toReal := by
    intro m; induction m with
    | zero => rw [pgdFixedRun_zero]; exact ⟨hw₀, le_rfl⟩
    | succ m ih =>
      rw [pgdFixedRun_succ]
      have hm_top : tildeRL2 R (pgdFixedStep n X Z Y Λ R η μ α
          (pgdFixedRun n X Z Y Λ R η μ α w₀ m)) ≠ ⊤ :=
        TauCeti.apply_proxGradStep_ne_top _ hr.isProper hr.lowerSemicontinuous hr.convex_epigraph
          hα _
      have hdesc := pgdFixedStep_sufficient_descent n X Z Y Λ hr hα
        (relaxedValueFun_quadratic_descent n X Z Y Λ hΛ hη hμ) ih.1
      have hnonneg : 0 ≤ (α : ℝ) * (1 - (α : ℝ) *
          (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) / 2) *
          ‖pgdGradMapping n X Z Y Λ R η μ α (pgdFixedRun n X Z Y Λ R η μ α w₀ m)‖ ^ 2 :=
        mul_nonneg (mul_nonneg (NNReal.coe_nonneg α) (by linarith [hαL])) (sq_nonneg _)
      exact ⟨hm_top, by linarith [hdesc, hnonneg, ih.2]⟩
  obtain ⟨htop, hle⟩ := hinv k
  refine ⟨htop, ?_, mem_valueBoundSublevel_of_PhiL2_le n X Z Y Λ hR_bot η μ γmax _ htop hle hγ⟩
  rw [PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) htop]; exact EReal.coe_ne_top _

/-- Level-set invariance of backtracking PGD (`alg:pgd with bt`) while $\gamma^k \le \gamma_{\max}$
under initial stepsize bound $t_0 L \le 2$. -/
theorem pgdBacktrackIter_mem_valueBoundSublevel (hΛ : ∀ i, (Λ i).PosDef)
    {R : Euc p × Euc q → EReal} {η μ τ θ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ)
    (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_conv : Convex ℝ {z : (Euc p × Euc q) × ℝ | R z.1 ≤ (z.2 : EReal)})
    (hR_dom : ∃ w ∈ nonnegCone p q, R w ≠ ⊤)
    (hτ : τ ∈ Ioo 0 1) (hθ : θ ∈ Ioo 0 1) {t₀ : NNReal} (ht₀ : 0 < t₀)
    (ht₀L : (t₀ : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ
      (fun i ↦ (hΛ i).isHermitian)))) ≤ 2)
    (γmax : Euc q) {w₀ : WithLp 2 (Euc p × Euc q)} (hw₀ : tildeRL2 R w₀ ≠ ⊤) (k : ℕ)
    (hγ : ∀ j, (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k).w.ofLp.2 j ≤ γmax j) :
    tildeRL2 R (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k).w ≠ ⊤ ∧
      PhiL2 n X Z Y Λ R η μ (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k).w ≠ ⊤ ∧
      (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ k).w.ofLp ∈
        valueBoundSublevel n X Z Y Λ R η μ γmax (PhiL2 n X Z Y Λ R η μ w₀).toReal := by
  have hr := inGamma0_tildeRL2 hR_bot hR_lsc hR_conv hR_dom
  have hη_pos : 0 < η := (weakConvexityBarEta_nonneg n Z Λ _).trans_lt hη
  have hsub_pos : 0 < η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) :=
    sub_pos.mpr hη
  have hL_pos : 0 < η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))) :=
    by positivity
  have hinv : ∀ m : ℕ, tildeRL2 R (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ m).w ≠ ⊤ ∧
      (PhiL2 n X Z Y Λ R η μ (pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ m).w).toReal ≤
        (PhiL2 n X Z Y Λ R η μ w₀).toReal := by
    intro m; induction m with
    | zero =>
      rw [pgdBacktrackIter_zero, pgdBacktrackInit_def]
      have h0_top : tildeRL2 R (pgdFixedStep n X Z Y Λ R η μ t₀ w₀) ≠ ⊤ :=
        TauCeti.apply_proxGradStep_ne_top _ hr.isProper hr.lowerSemicontinuous hr.convex_epigraph
          ht₀ _
      have hdesc := pgdFixedStep_sufficient_descent n X Z Y Λ hr ht₀
        (relaxedValueFun_quadratic_descent n X Z Y Λ hΛ hη hμ) hw₀
      have hnonneg : 0 ≤ (t₀ : ℝ) * (1 - (t₀ : ℝ) *
          (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))) / 2) *
          ‖pgdGradMapping n X Z Y Λ R η μ t₀ w₀‖ ^ 2 :=
        mul_nonneg (mul_nonneg (NNReal.coe_nonneg t₀) (by linarith [ht₀L])) (sq_nonneg _)
      exact ⟨h0_top, by dsimp only; linarith [hdesc, hnonneg]⟩
    | succ m ih =>
      rw [pgdBacktrackIter_succ, pgdBacktrackNextState_def]; dsimp only
      set st := pgdBacktrackIter n X Z Y Λ R η μ τ θ t₀ w₀ m
      have hm_top : tildeRL2 R (pgdFixedStep n X Z Y Λ R η μ
          (pgdBacktrackStepsize n X Z Y Λ R η μ τ θ t₀ st.w) st.w) ≠ ⊤ :=
        TauCeti.apply_proxGradStep_ne_top _ hr.isProper hr.lowerSemicontinuous hr.convex_epigraph
          (pgdBacktrackStepsize_pos n X Z Y Λ R η μ τ hθ.1 ht₀ st.w) _
      have hdesc := pgdBacktrackStep_sufficient_descent n X Z Y Λ hr hτ hθ ht₀ hL_pos
        (relaxedValueFun_quadratic_descent n X Z Y Λ hΛ hη hμ) ih.1
      rw [pgdBacktrackStep_def] at hdesc
      have hnonneg : 0 ≤ (2 * (t₀ : ℝ) * τ * θ * (1 - τ)) / max (2 * θ * (1 - τ))
          ((t₀ : ℝ) * (η * (1 + η / (η - weakConvexityBarEta n Z Λ
            (fun i ↦ (hΛ i).isHermitian))))) *
          ‖pgdGradMapping n X Z Y Λ R η μ t₀ st.w‖ ^ 2 :=
        mul_nonneg (div_nonneg (by
          have := NNReal.coe_nonneg t₀; have := hτ.1.le; have := hθ.1.le
          have := sub_pos.mpr hτ.2; positivity)
          (le_max_of_le_left (by have := hθ.1.le; have := sub_pos.mpr hτ.2; positivity)))
          (sq_nonneg _)
      exact ⟨hm_top, by linarith [hdesc, hnonneg, ih.2]⟩
  obtain ⟨htop, hle⟩ := hinv k
  refine ⟨htop, ?_, mem_valueBoundSublevel_of_PhiL2_le n X Z Y Λ hR_bot η μ γmax _ htop hle hγ⟩
  rw [PhiL2_eq_coe n X Z Y Λ (hr.isProper.ne_bot _) htop]; exact EReal.coe_ne_top _

end

end Localization

end Papers.arxiv_2209_10575
