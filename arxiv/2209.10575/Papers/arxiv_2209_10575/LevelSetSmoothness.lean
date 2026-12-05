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

public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Set
public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model
public import Papers.arxiv_2209_10575.RelaxationExistence
public import Papers.arxiv_2209_10575.ValueFunction
public import Papers.arxiv_2209_10575.WeakConvexity

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ClusterPt
import Papers.arxiv_2209_10575.BasicExistence
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Level Set Compactness, Convex Hulls, and Gradient Lipschitz Smoothness (`lem:grad u lip`)

Formalization under standard Lean axioms of $\widehat{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta)$,
$\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$, and
$\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega) = \mathrm{clco}(\mathcal{V} +
\omega\mathcal{B})$, their compactness, convexity, and repaired nonempty-interior theorems,
Lipschitz continuity of $\nabla u_{\eta,\mu}$ on $\widetilde{\mathcal{V}}$, and counterexamples
refuting all three errata in Lemma `lem:grad u lip` (`arXiv:2209.10575v1`, Section 5.4,
`FS-Theory.tex:1898–1991`).

-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped ComplexOrder Matrix.Norms.L2Operator Pointwise RealInnerProductSpace Topology

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### Private Algebraic, Coercivity, and 1D Model Helpers -/

private lemma sum_le_card_mul_norm_of_nonneg {q : ℕ} {γ : Euc q} (hγ : ∀ i, 0 ≤ γ i) :
    ∑ i, γ i ≤ (q : ℝ) * ‖γ‖ :=
  (Finset.sum_le_sum fun i _ ↦ by
    simpa [Real.norm_of_nonneg (hγ i)] using PiLp.norm_apply_le γ i).trans_eq (by simp)

private lemma norm_sq_le_prod_norm_sq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (x : E × F) : ‖x‖ ^ 2 ≤ ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with h | h <;>
    [rw [max_eq_right h]; rw [max_eq_left h]] <;> linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]

private lemma real_log_barrier_linear_lower_bound {q : ℕ} {μ a : ℝ} (hμ : 0 < μ) (ha : 0 < a)
    {γ : Euc q} (hγ : ∀ j, 0 < γ j) :
    (q : ℝ) * (μ * (1 + Real.log a)) - a * ∑ j : Fin q, γ j ≤
      -μ * ∑ j : Fin q, Real.log (γ j / μ) := by
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ show
      μ * (1 + Real.log a) - a * γ j ≤ -(μ * Real.log (γ j / μ)) from by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha (hγ j)) hμ)
    rw [mul_div_assoc, Real.log_mul ha.ne' (div_pos (hγ j) hμ).ne', ← mul_div_assoc] at hlog
    have hmul := mul_le_mul_of_nonneg_left
      (show Real.log (γ j / μ) ≤ a * γ j / μ - 1 - Real.log a by linarith) hμ.le
    rw [show μ * (a * γ j / μ - 1 - Real.log a) = a * γ j - μ * (1 + Real.log a) by
      field_simp [hμ.ne']; ring] at hmul
    linarith
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
  linarith

private lemma toLp_norm_le_sqrt_two_mul {p q : ℕ} (x : Euc p × Euc q) :
    ‖WithLp.toLp 2 x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt zero_le_two, two_mul, Prod.norm_def]
  change ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ (max ‖x.1‖ ‖x.2‖) ^ 2 + (max ‖x.1‖ ‖x.2‖) ^ 2
  exact add_le_add
    (sq_le_sq' (by linarith [norm_nonneg x.1, le_max_left ‖x.1‖ ‖x.2‖]) (le_max_left _ _))
    (sq_le_sq' (by linarith [norm_nonneg x.2, le_max_right ‖x.1‖ ‖x.2‖]) (le_max_right _ _))

private lemma lmeDiagNegLogLik_trivial_eq_zero (n : Fin 1 → ℕ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, Λ i = 1) (β γ : Euc 1) :
    lmeDiagNegLogLik n (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) Λ β γ = 0 := by
  rw [lmeDiagNegLogLik_def, lmeNegLogLik_def]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [omegaMat_def, hΛ i]

private lemma weakConvexityBarEta_zero_Z {m : ℕ} (q : ℕ) (n : Fin m → ℕ)
    (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).IsHermitian) :
    weakConvexityBarEta n (fun i ↦ (0 : Matrix (Fin (n i)) (Fin q) ℝ)) Λ hΛ = 0 := by
  have hnu : ∀ i : Fin m,
      nuGroup n (fun i ↦ (0 : Matrix (Fin (n i)) (Fin q) ℝ)) Λ hΛ i = 0 := fun i ↦ by
    rw [nuGroup_def]; split_ifs <;> simp
  rw [weakConvexityBarEta_def, show weakConvexityNu n _ Λ hΛ = 0 from by
    rw [weakConvexityNu_def]; split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnu i).le)
        ((hnu ⟨0, hm⟩) ▸ Finset.le_sup' _ (Finset.mem_univ _))
    · rfl, mul_zero]

private abbrev errN : Fin 1 → ℕ := fun _ ↦ 1
private abbrev errM0 : ∀ i, Matrix (Fin (errN i)) (Fin 1) ℝ := fun _ ↦ 0
private abbrev errY0 : ∀ i, Euc (errN i) := fun _ ↦ 0
private abbrev errL1 : ∀ i, Matrix (Fin (errN i)) (Fin (errN i)) ℝ := fun _ ↦ 1
private lemma err_hΛ : ∀ i, (errL1 i).PosDef := fun _ ↦ Matrix.PosDef.one
private lemma err_hη :
    weakConvexityBarEta errN errM0 errL1 (fun i ↦ (err_hΛ i).isHermitian) < (1 : ℝ) := by
  rw [weakConvexityBarEta_zero_Z 1]; exact one_pos

private lemma trivial_lme_u0_le {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t) :
    relaxedValueFun errN errM0 errM0 errY0 errL1 1 μ (0, 0) ≤
      -μ * Real.log (t / μ) + (1 / 2) * t ^ 2 := by
  let xHat : Euc 1 × Euc 1 := (0, WithLp.toLp 2 fun _ ↦ t)
  have h1 := relaxedValueFun_le_of_pos errN errM0 errM0 errY0 errL1 err_hΛ err_hη hμ (0, 0)
    (u := xHat) fun _ ↦ ht
  rw [lmeDiagNegLogLik_trivial_eq_zero errN errL1 (fun _ ↦ rfl) xHat.1 xHat.2, couplingQuad_def,
    show ‖xHat.1 - 0‖ ^ 2 = 0 by simp [xHat],
    show ‖xHat.2 - 0‖ ^ 2 = t ^ 2 by rw [sub_zero, EuclideanSpace.norm_sq_eq]; simp [xHat]] at h1
  exact h1.trans_eq (by simp [xHat])

private lemma err_u0_le : relaxedValueFun errN errM0 errM0 errY0 errL1 1 1 (0, 0) ≤ 1 / 2 := by
  simpa using trivial_lme_u0_le (μ := 1) (t := 1) one_pos one_pos

private lemma trivial_lme_u_one_one_decomp (w : Euc 1 × Euc 1) :
    let x := relaxedSolMap errN errM0 errM0 errY0 errL1 1 1 w
    0 < x.2 0 ∧ relaxedValueFun errN errM0 errM0 errY0 errL1 1 1 w = 1 / 2 +
      (x.2 0 - 1 - Real.log (x.2 0)) + (1 / 2) * (x.2 0 - w.2 0 - 1) ^ 2 +
      (1 / 2) * (x.1 0 - w.1 0) ^ 2 - w.2 0 := by
  intro x
  have hx_pos := relaxedSolMap_pos_of_pos errN errM0 errM0 errY0 errL1 err_hΛ err_hη one_pos w
  have hu := coe_relaxedValueFun_eq errN errM0 errM0 errY0 errL1 err_hΛ err_hη zero_le_one w
  rw [relaxedInnerObj_eq_coe_of_pos errN errM0 errM0 errY0 errL1 1 one_pos w hx_pos,
    EReal.coe_eq_coe_iff] at hu
  refine ⟨hx_pos 0, hu.trans ?_⟩
  rw [lmeDiagNegLogLik_trivial_eq_zero errN errL1 (fun _ ↦ rfl) x.1 x.2, couplingQuad_def,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs]; ring

private lemma err_snd_le_norm (w : Euc 1 × Euc 1) : w.2 0 ≤ ‖w‖ :=
  ((le_abs_self (w.2 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w.2 0)).trans
    (by rw [Prod.norm_def]; exact le_max_right _ _)

/-! ### Level Set and Hull Definitions -/

section Definitions

/-- Unit closed ball $\mathcal{B} \subseteq \mathbb{R}^p \times \mathbb{R}^q$ around `0`. -/
noncomputable def unitClosedBallProd (p q : ℕ) : Set (Euc p × Euc q) := Metric.closedBall 0 1

/-- Definitional unfolding of `unitClosedBallProd`. -/
theorem unitClosedBallProd_def (p q : ℕ) :
    unitClosedBallProd p q = Metric.closedBall (0 : Euc p × Euc q) 1 := by rfl

/-- Membership characterization for `unitClosedBallProd`. -/
@[simp] theorem mem_unitClosedBallProd_iff {p q : ℕ} (w : Euc p × Euc q) :
    w ∈ unitClosedBallProd p q ↔ ‖w‖ ≤ 1 := by
  rw [unitClosedBallProd_def, Metric.mem_closedBall, dist_zero_right]

/-- `unitClosedBallProd p q` is compact. -/
theorem isCompact_unitClosedBallProd (p q : ℕ) : IsCompact (unitClosedBallProd p q) :=
  isCompact_closedBall 0 1

/-- `unitClosedBallProd p q` is convex. -/
theorem convex_unitClosedBallProd (p q : ℕ) : Convex ℝ (unitClosedBallProd p q) :=
  convex_closedBall 0 1

/-- `unitClosedBallProd p q` is nonempty. -/
theorem nonempty_unitClosedBallProd (p q : ℕ) : (unitClosedBallProd p q).Nonempty :=
  ⟨0, Metric.mem_closedBall_self zero_le_one⟩

section
variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)
  (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q) (ζ : ℝ)

/-- Bounded joint sublevel set $\widehat{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta)$
(`FS-Theory.tex:1903–1905`). -/
noncomputable def jointBoundSublevel : Set ((Euc p × Euc q) × (Euc p × Euc q)) :=
  {z | relaxedJointObj n X Z Y Λ R η μ z ≤ (ζ : EReal) ∧
    (∀ j, z.1.2 j ≤ γmax j) ∧ (∀ j, z.2.2 j ≤ γmax j)}

/-- Definitional unfolding of `jointBoundSublevel`. -/
theorem jointBoundSublevel_def :
    jointBoundSublevel n X Z Y Λ R η μ γmax ζ = {z | relaxedJointObj n X Z Y Λ R η μ z ≤
      (ζ : EReal) ∧ (∀ j, z.1.2 j ≤ γmax j) ∧ (∀ j, z.2.2 j ≤ γmax j)} := by rfl

/-- Membership characterization for `jointBoundSublevel`. -/
@[simp] theorem mem_jointBoundSublevel_iff (z : (Euc p × Euc q) × (Euc p × Euc q)) :
    z ∈ jointBoundSublevel n X Z Y Λ R η μ γmax ζ ↔ relaxedJointObj n X Z Y Λ R η μ z ≤
      (ζ : EReal) ∧ (∀ j, z.1.2 j ≤ γmax j) ∧ (∀ j, z.2.2 j ≤ γmax j) := by rfl

/-- Bounded value-function sublevel set $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$
(`FS-Theory.tex:1908`). -/
noncomputable def valueBoundSublevel : Set (Euc p × Euc q) :=
  {w | (relaxedValueFun n X Z Y Λ η μ w : EReal) + R w +
      VariationalAnalysis.charIndicator (nonnegCone p q) w ≤ (ζ : EReal) ∧
    (∀ j, w.2 j ≤ γmax j)}

/-- Definitional unfolding of `valueBoundSublevel`. -/
theorem valueBoundSublevel_def :
    valueBoundSublevel n X Z Y Λ R η μ γmax ζ = {w | (relaxedValueFun n X Z Y Λ η μ w : EReal) +
      R w + VariationalAnalysis.charIndicator (nonnegCone p q) w ≤ (ζ : EReal) ∧
        (∀ j, w.2 j ≤ γmax j)} := by rfl

/-- Membership characterization for `valueBoundSublevel`. -/
@[simp] theorem mem_valueBoundSublevel_iff (w : Euc p × Euc q) :
    w ∈ valueBoundSublevel n X Z Y Λ R η μ γmax ζ ↔
      (relaxedValueFun n X Z Y Λ η μ w : EReal) + R w +
        VariationalAnalysis.charIndicator (nonnegCone p q) w ≤ (ζ : EReal) ∧
      (∀ j, w.2 j ≤ γmax j) := by rfl

/-- Closed convex hull $\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega) :=
\mathrm{clco}(\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta) + \omega \mathcal{B})$
(`FS-Theory.tex:1931`). -/
noncomputable def smoothedSublevelHull (ω : ℝ) : Set (Euc p × Euc q) :=
  closure (convexHull ℝ (valueBoundSublevel n X Z Y Λ R η μ γmax ζ + ω • unitClosedBallProd p q))

/-- Definitional unfolding of `smoothedSublevelHull`. -/
theorem smoothedSublevelHull_def (ω : ℝ) :
    smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω = closure (convexHull ℝ
      (valueBoundSublevel n X Z Y Λ R η μ γmax ζ + ω • unitClosedBallProd p q)) := by rfl

/-- Membership characterization for `smoothedSublevelHull`. -/
theorem mem_smoothedSublevelHull_iff (ω : ℝ) (w : Euc p × Euc q) :
    w ∈ smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω ↔ w ∈ closure (convexHull ℝ
      (valueBoundSublevel n X Z Y Λ R η μ γmax ζ + ω • unitClosedBallProd p q)) := by rfl

end

end Definitions

/-! ### Compactness of `\widehat{\mathcal{V}}` and `\mathcal{V}` (Repaired Item (1)) -/

section MainTheorems

variable {m p q : ℕ} (n : Fin m → ℕ)
  (X : ∀ i, Matrix (Fin (n i)) (Fin p) ℝ) (Z : ∀ i, Matrix (Fin (n i)) (Fin q) ℝ)
  (Y : ∀ i, Euc (n i)) (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ)

private lemma valueBoundSublevel_mem_cone_and_le {R : Euc p × Euc q → EReal}
    (hR_bot : ∀ w, R w ≠ ⊥) (η μ : ℝ) (γmax : Euc q) (ζ : ℝ) {w : Euc p × Euc q}
    (hw : w ∈ valueBoundSublevel n X Z Y Λ R η μ γmax ζ) :
    w ∈ nonnegCone p q ∧ R w ≠ ⊤ ∧ relaxedValueFun n X Z Y Λ η μ w + (R w).toReal ≤ ζ := by
  rw [mem_valueBoundSublevel_iff] at hw
  have hw_cone : w ∈ nonnegCone p q := by
    by_contra hnot
    have htop : (relaxedValueFun n X Z Y Λ η μ w : EReal) + R w +
        VariationalAnalysis.charIndicator (nonnegCone p q) w = ⊤ := by
      rw [VariationalAnalysis.charIndicator_of_notMem hnot,
        EReal.add_top_of_ne_bot (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot w⟩)]
    exact EReal.coe_ne_top ζ (top_le_iff.mp (htop ▸ hw.1))
  have hw_ne_top := ne_top_of_le_ne_top (EReal.coe_ne_top ζ) hw.1
  have hRw_top : R w ≠ ⊤ := fun htop ↦ hw_ne_top <| by
    rw [htop, EReal.coe_add_top,
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  have hw_le := hw.1
  rw [VariationalAnalysis.charIndicator_of_mem hw_cone, add_zero,
    ← EReal.coe_toReal hRw_top (hR_bot w), ← EReal.coe_add, EReal.coe_le_coe_iff] at hw_le
  exact ⟨hw_cone, hRw_top, hw_le⟩

/-- Compactness of $\widehat{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta)$ for all $\mu \ge 0$
and $\eta > \bar\eta$. -/
theorem isCompact_jointBoundSublevel (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (γmax : Euc q) (ζ : ℝ) :
    IsCompact (jointBoundSublevel n X Z Y Λ R η μ γmax ζ) := by
  have hsub :=
    (isLevelCompact_relaxedJointObj n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond).isCompact_sublevel ζ
  have hcl : ∀ f : (Euc p × Euc q) × (Euc p × Euc q) → Euc q, Continuous f →
      IsClosed (⋂ j : Fin q, {z | f z j ≤ γmax j}) := fun f hf ↦ isClosed_iInter fun j ↦
    isClosed_le ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp hf) continuous_const
  rw [show jointBoundSublevel n X Z Y Λ R η μ γmax ζ =
      {z | relaxedJointObj n X Z Y Λ R η μ z ≤ (ζ : EReal)} ∩
        ((⋂ j : Fin q, {z | z.1.2 j ≤ γmax j}) ∩ (⋂ j : Fin q, {z | z.2.2 j ≤ γmax j})) by
      ext z; simp]
  exact hsub.inter_right ((hcl _ (continuous_snd.comp continuous_fst)).inter
    (hcl _ (continuous_snd.comp continuous_snd)))

/-- Compactness of $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$ for all $\mu \ge 0$ and
$\eta > \bar\eta$, proved directly without the false inclusion `\eqref{eq:VV inclusion}`. -/
theorem isCompact_valueBoundSublevel (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (γmax : Euc q) (ζ : ℝ) :
    IsCompact (valueBoundSublevel n X Z Y Λ R η μ γmax ζ) := by
  let F : Euc p × Euc q → EReal := fun w ↦ (relaxedValueFun n X Z Y Λ η μ w : EReal) + R w +
    VariationalAnalysis.charIndicator (nonnegCone p q) w
  have hF_lsc : LowerSemicontinuous F := (((continuous_coe_real_ereal.comp
    (continuous_relaxedValueFun n X Z Y Λ hΛ hη hμ)).lowerSemicontinuous).add' hR_lsc
    fun _ ↦ EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).add'
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr (isClosed_nonnegCone p q))
    fun w ↦ EReal.continuousAt_add (.inr (VariationalAnalysis.charIndicator_ne_bot _ _))
      (.inl (EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hR_bot w⟩))
  have hV_closed : IsClosed (valueBoundSublevel n X Z Y Λ R η μ γmax ζ) := by
    rw [show valueBoundSublevel n X Z Y Λ R η μ γmax ζ =
      {w | F w ≤ (ζ : EReal)} ∩ ⋂ j : Fin q, {w | w.2 j ≤ γmax j} by ext w; simp [F]]
    exact (hF_lsc.isClosed_preimage (ζ : EReal)).inter (isClosed_iInter fun j ↦ isClosed_le
      ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp continuous_snd) continuous_const)
  have hV_bdd : Bornology.IsBounded (valueBoundSublevel n X Z Y Λ R η μ γmax ζ) := by
    have hη_pos : 0 < η :=
      (weakConvexityBarEta_nonneg n Z Λ fun i ↦ (hΛ i).isHermitian).trans_lt hη
    obtain ⟨wMin, -, hwMin⟩ := exists_minOn_lmeNegLogLik n X Z Y Λ hΛ
    set B : ℝ := lmeNegLogLik n X Z Y Λ wMin.1 wMin.2
    have hB_le : ∀ x : Euc p × Euc q, (∀ j, 0 ≤ x.2 j) → B ≤ lmeDiagNegLogLik n X Z Y Λ x.1 x.2 :=
      fun x hx ↦ (lmeDiagNegLogLik_def n X Z Y Λ x.1 x.2).symm ▸
        @hwMin (x.1, Matrix.diagonal x.2.ofLp) (Matrix.PosSemidef.diagonal hx)
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · refine ((hR_cond.1 rfl).2 (ζ - B)).subset fun w hw ↦ ?_
      obtain ⟨-, hRw_top, hw_le⟩ :=
        valueBoundSublevel_mem_cone_and_le n X Z Y Λ hR_bot η 0 γmax ζ hw
      let x := relaxedSolMap n X Z Y Λ η 0 w
      have hx_nn := relaxedSolMap_mem_nonnegCone n X Z Y Λ hΛ hη le_rfl w
      have hu_eq := coe_relaxedValueFun_eq n X Z Y Λ hΛ hη le_rfl w
      rw [relaxedInnerObj_eq_coe_of_zero n X Z Y Λ η w hx_nn, EReal.coe_eq_coe_iff] at hu_eq
      change R w ≤ ((ζ - B : ℝ) : EReal)
      rw [← EReal.coe_toReal hRw_top (hR_bot w), EReal.coe_le_coe_iff]
      linarith [hB_le x hx_nn, couplingQuad_nonneg hη_pos.le (x.1 - w.1) (x.2 - w.2)]
    · obtain ⟨α, hα, b, hR_lin⟩ := (hR_cond.2 hμ_pos).linear_lower_bound hR_bot hR_lsc
      let Q : ℝ := (q : ℝ) + 1
      let a : ℝ := α / (2 * Q)
      have ha : 0 < a := div_pos hα (by positivity)
      let K₀ : ℝ := B + (q : ℝ) * (μ * (1 + Real.log a)) + b - α ^ 2 / (4 * η)
      refine (Metric.isBounded_closedBall (x := (0 : Euc p × Euc q))
        (r := max 0 (2 * (ζ - K₀) / α))).subset fun w hw ↦ ?_
      obtain ⟨-, hRw_top, hw_le⟩ :=
        valueBoundSublevel_mem_cone_and_le n X Z Y Λ hR_bot η μ γmax ζ hw
      have hRw_lin := hR_lin w
      rw [← EReal.coe_toReal hRw_top (hR_bot w), EReal.coe_le_coe_iff] at hRw_lin
      let x := relaxedSolMap n X Z Y Λ η μ w
      have hx_pos := relaxedSolMap_pos_of_pos n X Z Y Λ hΛ hη hμ_pos w
      have hu_eq := coe_relaxedValueFun_eq n X Z Y Λ hΛ hη hμ_pos.le w
      rw [relaxedInnerObj_eq_coe_of_pos n X Z Y Λ η hμ_pos w hx_pos, EReal.coe_eq_coe_iff] at hu_eq
      have hsum_le : a * ∑ j : Fin q, x.2 j ≤ (α / 2) * (‖w‖ + ‖x - w‖) := by
        have htri : ‖x‖ ≤ ‖w‖ + ‖x - w‖ := by
          conv_lhs => rw [← add_sub_cancel w x]
          exact norm_add_le w (x - w)
        have h2 : ‖x.2‖ ≤ ‖w‖ + ‖x - w‖ :=
          (le_max_right ‖x.1‖ ‖x.2‖).trans (Prod.norm_def x ▸ htri)
        exact (mul_le_mul_of_nonneg_left ((sum_le_card_mul_norm_of_nonneg fun j ↦
          (hx_pos j).le).trans (mul_le_mul (show (q : ℝ) ≤ Q by dsimp [Q]; linarith) h2
            (norm_nonneg _) (by positivity))) ha.le).trans_eq <| by
          dsimp [a, Q]; field_simp [show (q : ℝ) + 1 ≠ 0 by positivity]
      have hbar_lb := real_log_barrier_linear_lower_bound hμ_pos ha hx_pos
      have hquad_lb : (η / 2) * ‖x - w‖ ^ 2 ≤ couplingQuad η (x.1 - w.1) (x.2 - w.2) := by
        rw [couplingQuad_def]
        exact mul_le_mul_of_nonneg_left (norm_sq_le_prod_norm_sq (x - w)) (half_pos hη_pos).le
      have hsq_comp : -(α ^ 2 / (4 * η)) ≤ (η / 4) * ‖x - w‖ ^ 2 - (α / 2) * ‖x - w‖ := by
        have hid : (η / 4) * (‖x - w‖ - α / η) ^ 2 = (η / 4) * ‖x - w‖ ^ 2 -
            (α / 2) * ‖x - w‖ + α ^ 2 / (4 * η) := by field_simp [hη_pos.ne']; ring
        nlinarith [sq_nonneg (‖x - w‖ - α / η)]
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ((le_div_iff₀ hα).mpr (by dsimp only [K₀]; linarith [hB_le x fun j ↦ (hx_pos j).le,
        show 0 ≤ (η / 4) * ‖x - w‖ ^ 2 by positivity])).trans (le_max_right 0 _)
  exact Metric.isCompact_of_isClosed_isBounded hV_closed hV_bdd

/-! ### Convexity, Compactness, and Nonempty Interior of `\widetilde{\mathcal{V}}` -/

/-- Convexity of $\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega)$. -/
theorem convex_smoothedSublevelHull (R : Euc p × Euc q → EReal) (η μ : ℝ) (γmax : Euc q)
    (ζ ω : ℝ) : Convex ℝ (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω) :=
  (convex_convexHull ℝ _).closure

/-- Compactness of $\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega)$ for all
$\mu \ge 0$, $\eta > \bar\eta$, and $\omega \in \mathbb{R}$. -/
theorem isCompact_smoothedSublevelHull (hΛ : ∀ i, (Λ i).PosDef) {R : Euc p × Euc q → EReal}
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_bot : ∀ w, R w ≠ ⊥) (hR_lsc : LowerSemicontinuous R)
    (hR_cond : (μ = 0 → IsLevelCompact R) ∧ (0 < μ → IsOneCoercive R))
    (γmax : Euc q) (ζ ω : ℝ) :
    IsCompact (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω) := by
  have hconv := ((isCompact_valueBoundSublevel n X Z Y Λ hΛ hη hμ hR_bot hR_lsc hR_cond γmax
    ζ).add ((isCompact_unitClosedBallProd p q).smul ω)).convexHull (𝕜 := ℝ)
  rw [smoothedSublevelHull_def, hconv.isClosed.closure_eq]
  exact hconv

/-- Repaired nonempty interior of $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$ at an interior
point $w_0$ where $0 < (w_0)_\gamma < \gamma_{\max}$, $u_{\eta,\mu}(w_0) + R(w_0) < \zeta$, and
$R$ is continuous at $w_0$. -/
theorem nonempty_interior_valueBoundSublevel (hΛ : ∀ i, (Λ i).PosDef)
    {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (γmax : Euc q) (ζ : ℝ)
    (hw₀ : ∃ w₀ : Euc p × Euc q, (∀ j, 0 < w₀.2 j ∧ w₀.2 j < γmax j) ∧
      (relaxedValueFun n X Z Y Λ η μ w₀ : EReal) + R w₀ < (ζ : EReal) ∧ ContinuousAt R w₀) :
    (interior (valueBoundSublevel n X Z Y Λ R η μ γmax ζ)).Nonempty := by
  obtain ⟨w₀, hw₀_bnd, hw₀_lt, hR_cont⟩ := hw₀
  have hg_cont : ContinuousAt
      (fun w : Euc p × Euc q ↦ (relaxedValueFun n X Z Y Λ η μ w : EReal) + R w) w₀ :=
    (EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).comp_of_eq
      ((continuous_coe_real_ereal.comp
        (continuous_relaxedValueFun n X Z Y Λ hΛ hη hμ)).continuousAt.prodMk hR_cont) rfl
  have h2 : ∀ᶠ w : Euc p × Euc q in 𝓝 w₀, ∀ j, 0 < w.2 j ∧ w.2 j < γmax j :=
    eventually_all.mpr fun j ↦
      ((isOpen_lt continuous_const ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp
        continuous_snd)).inter (isOpen_lt ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp
        continuous_snd) continuous_const)).eventually_mem (hw₀_bnd j)
  refine ⟨w₀, mem_interior_iff_mem_nhds.mpr <|
    ((hg_cont.eventually (Iio_mem_nhds hw₀_lt)).and h2).mono fun w hw ↦ ?_⟩
  rw [VariationalAnalysis.charIndicator_of_mem (fun j ↦ (hw.2 j).1.le), add_zero]
  exact ⟨hw.1.le, fun j ↦ (hw.2 j).2.le⟩

/-- Corollary of `nonempty_interior_valueBoundSublevel` allowing $w_0$ on the boundary of
`nonnegCone p q` when `R` is `ContinuousOn` `nonnegCone p q`. -/
theorem nonempty_interior_valueBoundSublevel_of_continuousOn (hΛ : ∀ i, (Λ i).PosDef)
    {R : Euc p × Euc q → EReal} {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (hR_cont : ContinuousOn R (nonnegCone p q)) (γmax : Euc q) (ζ : ℝ)
    (hw₀ : ∃ w₀ ∈ nonnegCone p q, (∀ j, w₀.2 j < γmax j) ∧
      (relaxedValueFun n X Z Y Λ η μ w₀ : EReal) + R w₀ < (ζ : EReal)) :
    (interior (valueBoundSublevel n X Z Y Λ R η μ γmax ζ)).Nonempty := by
  obtain ⟨w₀, hw₀_cone, hw₀_ub, hw₀_lt⟩ := hw₀
  let path : ℝ → Euc p × Euc q := fun t ↦
    (w₀.1, WithLp.toLp 2 fun j ↦ w₀.2 j + t * ((γmax j - w₀.2 j) / 2))
  have hpath0 : path 0 = w₀ := by ext j <;> simp [path]
  have hpath_cont : Continuous path :=
    continuous_const.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).comp
      (continuous_pi fun j ↦ continuous_const.add (continuous_id.mul continuous_const)))
  have hpath_cone : ∀ t ∈ Icc (0 : ℝ) 1, path t ∈ nonnegCone p q := fun t ht j ↦
    add_nonneg (hw₀_cone j) (mul_nonneg ht.1 (half_pos (sub_pos.mpr (hw₀_ub j))).le)
  have hg_within : ContinuousWithinAt
      (fun w : Euc p × Euc q ↦ (relaxedValueFun n X Z Y Λ η μ w : EReal) + R w)
      (nonnegCone p q) w₀ :=
    (EReal.continuousAt_add (.inl (EReal.coe_ne_top _))
      (.inl (EReal.coe_ne_bot _))).comp_continuousWithinAt
      (f := fun w ↦ ((relaxedValueFun n X Z Y Λ η μ w : EReal), R w))
      ((continuous_coe_real_ereal.comp
        (continuous_relaxedValueFun n X Z Y Λ hΛ hη hμ)).continuousWithinAt.prodMk
        (hR_cont w₀ hw₀_cone))
  rw [← hpath0] at hg_within
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) 1] 0,
      (relaxedValueFun n X Z Y Λ η μ (path t) : EReal) + R (path t) < (ζ : EReal) :=
    (hg_within.comp hpath_cont.continuousWithinAt hpath_cone).eventually
      (Iio_mem_nhds (by simpa [hpath0] using hw₀_lt))
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.mem_nhdsWithin_iff.mp hev
  let t₁ : ℝ := min (1 / 2) (δ / 2)
  have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (half_pos hδ)
  have ht₁_le1 : t₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht₁_mem : t₁ ∈ Metric.ball (0 : ℝ) δ ∩ Icc 0 1 := ⟨by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht₁_pos.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ), ht₁_pos.le, ht₁_le1⟩
  have hopen : IsOpen {w : Euc p × Euc q | ∀ j, 0 < w.2 j} := by
    rw [Set.ofPred_forall]; exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 (fun _ : Fin q ↦ ℝ) j).comp continuous_snd)
  have hgap : ∀ j, 0 < (γmax j - w₀.2 j) / 2 := fun j ↦ half_pos (sub_pos.mpr (hw₀_ub j))
  refine nonempty_interior_valueBoundSublevel n X Z Y Λ hΛ hη hμ γmax ζ ⟨path t₁, fun j ↦
    ⟨add_pos_of_nonneg_of_pos (hw₀_cone j) (mul_pos ht₁_pos (hgap j)), by
      have hstep := mul_le_of_le_one_left (hgap j).le ht₁_le1
      change w₀.2 j + t₁ * ((γmax j - w₀.2 j) / 2) < γmax j; linarith [hgap j]⟩,
    hδ_lt ht₁_mem, hR_cont.continuousAt <| Filter.mem_of_superset (hopen.mem_nhds fun j ↦
      add_pos_of_nonneg_of_pos (hw₀_cone j) (mul_pos ht₁_pos (hgap j))) fun w hw j ↦ (hw j).le⟩

/-- Repaired nonempty interior of $\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega)$
whenever $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta) \ne \emptyset$ and $\omega > 0$. -/
theorem nonempty_interior_smoothedSublevelHull (R : Euc p × Euc q → EReal) (η μ : ℝ)
    (γmax : Euc q) (ζ : ℝ) {ω : ℝ} (hω : 0 < ω)
    (hV : (valueBoundSublevel n X Z Y Λ R η μ γmax ζ).Nonempty) :
    (interior (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω)).Nonempty := by
  obtain ⟨w₀, hw₀⟩ := hV
  refine ⟨w₀, mem_interior.mpr ⟨Metric.ball w₀ ω, fun y hy ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hω⟩⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hmem_B : ω⁻¹ • (y - w₀) ∈ unitClosedBallProd p q := by
    rw [mem_unitClosedBallProd_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hω).le,
      inv_mul_le_iff₀ hω, mul_one]
    exact hy.le
  exact subset_closure (subset_convexHull ℝ _ ⟨w₀, hw₀, ω • (ω⁻¹ • (y - w₀)),
    Set.smul_mem_smul_set hmem_B, by simp [smul_inv_smul₀ hω.ne']⟩)

/-- When $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$ already has nonempty interior,
$\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega)$ has nonempty interior for every
$\omega \in \mathbb{R}$ (including $\omega = 0$). -/
theorem nonempty_interior_smoothedSublevelHull_of_nonempty_interior (R : Euc p × Euc q → EReal)
    (η μ : ℝ) (γmax : Euc q) (ζ ω : ℝ)
    (hV : (interior (valueBoundSublevel n X Z Y Λ R η μ γmax ζ)).Nonempty) :
    (interior (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω)).Nonempty :=
  hV.mono <| interior_mono fun w hw ↦ subset_closure (subset_convexHull ℝ _
    ⟨w, hw, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero ω⟩, add_zero w⟩)

/-! ### Lipschitz Continuity of `\nabla u_{\eta,\mu}` on `\widetilde{\mathcal{V}}` -/

/-- Lipschitz continuity of $\nabla u_{\eta,\mu}$ (in `WithLp 2 (Euc p × Euc q)`) on
$\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega)$. -/
theorem lipschitzOnWith_gradient_relaxedValueFun_smoothedSublevelHull (hΛ : ∀ i, (Λ i).PosDef)
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (R : Euc p × Euc q → EReal) (γmax : Euc q) (ζ ω : ℝ) :
    LipschitzOnWith
      ⟨η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian))),
        by have := (weakConvexityBarEta_nonneg n Z Λ _).trans hη.le
           have := sub_pos.mpr hη; positivity⟩
      (gradient (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp))
      {w : WithLp 2 (Euc p × Euc q) |
        w.ofLp ∈ smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω} :=
  (lipschitzWith_gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ).lipschitzOnWith

/-- Global Lipschitz continuity of `fderiv ℝ (relaxedValueFun ...)` directly on `Euc p × Euc q`.
-/
theorem lipschitzWith_fderiv_relaxedValueFun (hΛ : ∀ i, (Λ i).PosDef) {η μ : ℝ}
    (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η) (hμ : 0 ≤ μ) :
    LipschitzWith
      ⟨2 * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))),
        by have := (weakConvexityBarEta_nonneg n Z Λ _).trans hη.le
           have := sub_pos.mpr hη; positivity⟩
      (fderiv ℝ (relaxedValueFun n X Z Y Λ η μ)) := by
  set barEta := weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)
  set K_grad : ℝ := η * (1 + η / (η - barEta))
  have hη_nn : 0 ≤ η := (weakConvexityBarEta_nonneg n Z Λ _).trans hη.le
  have hK_nn : 0 ≤ K_grad :=
    mul_nonneg hη_nn (add_nonneg zero_le_one (div_nonneg hη_nn (sub_pos.mpr hη).le))
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg zero_le_two hK_nn) (norm_nonneg _)) fun d ↦ ?_
  let g : Euc p × Euc q → WithLp 2 (Euc p × Euc q) := fun w ↦
    gradient (fun u : WithLp 2 (Euc p × Euc q) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp)
      (WithLp.toLp 2 w)
  have hfd_apply : ∀ w : Euc p × Euc q,
      fderiv ℝ (relaxedValueFun n X Z Y Λ η μ) w d = ⟪g w, WithLp.toLp 2 d⟫ := fun w ↦ by
    rw [fderiv_relaxedValueFun n X Z Y Λ hΛ hη hμ w,
      show g w = η • (WithLp.toLp 2 w - WithLp.toLp 2 (relaxedSolMap n X Z Y Λ η μ w)) from
        gradient_relaxedValueFun n X Z Y Λ hΛ hη hμ (WithLp.toLp 2 w)]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, WithLp.prod_inner_apply,
      WithLp.ofLp_smul, WithLp.ofLp_sub, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub]
  have hg_lip : ‖g w₁ - g w₂‖ ≤ K_grad * (Real.sqrt 2 * ‖w₁ - w₂‖) :=
    (norm_gradient_relaxedValueFun_sub_le n X Z Y Λ hΛ hη hμ
      (WithLp.toLp 2 w₁) (WithLp.toLp 2 w₂)).trans <| mul_le_mul_of_nonneg_left
      (by rw [← WithLp.toLp_sub]; exact toLp_norm_le_sqrt_two_mul _) hK_nn
  calc ‖(fderiv ℝ (relaxedValueFun n X Z Y Λ η μ) w₁ -
          fderiv ℝ (relaxedValueFun n X Z Y Λ η μ) w₂) d‖
      = ‖⟪g w₁ - g w₂, WithLp.toLp 2 d⟫‖ := by rw [sub_apply, hfd_apply, hfd_apply, inner_sub_left]
    _ ≤ ‖g w₁ - g w₂‖ * ‖WithLp.toLp 2 d‖ := abs_real_inner_le_norm _ _
    _ ≤ (K_grad * (Real.sqrt 2 * ‖w₁ - w₂‖)) * (Real.sqrt 2 * ‖d‖) :=
        mul_le_mul hg_lip (toLp_norm_le_sqrt_two_mul d) (norm_nonneg _) (by positivity)
    _ = (2 * K_grad) * ‖w₁ - w₂‖ * ‖d‖ := by
        rw [show (K_grad * (Real.sqrt 2 * ‖w₁ - w₂‖)) * (Real.sqrt 2 * ‖d‖) =
          (Real.sqrt 2 * Real.sqrt 2) * K_grad * ‖w₁ - w₂‖ * ‖d‖ by ring,
          Real.mul_self_sqrt zero_le_two]

/-- Lipschitz continuity of `fderiv ℝ (relaxedValueFun ...)` on
$\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,\omega)$ directly in `Euc p × Euc q`. -/
theorem lipschitzOnWith_relaxedValueFun_fderiv_smoothedSublevelHull (hΛ : ∀ i, (Λ i).PosDef)
    {η μ : ℝ} (hη : weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η)
    (hμ : 0 ≤ μ) (R : Euc p × Euc q → EReal) (γmax : Euc q) (ζ ω : ℝ) :
    LipschitzOnWith
      ⟨2 * (η * (1 + η / (η - weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian)))),
        by have := (weakConvexityBarEta_nonneg n Z Λ _).trans hη.le
           have := sub_pos.mpr hη; positivity⟩
      (fderiv ℝ (relaxedValueFun n X Z Y Λ η μ))
      (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω) :=
  (lipschitzWith_fderiv_relaxedValueFun n X Z Y Λ hΛ hη hμ).lipschitzOnWith

end MainTheorems

/-! ### Errata Disproofs for `lem:grad u lip` -/

section ErrataDisproofs

private abbrev errG : Euc 1 := WithLp.toLp 2 fun _ ↦ 1
private noncomputable abbrev errR : Euc 1 × Euc 1 → EReal := fun w ↦ (‖w‖ : EReal)
private lemma errR_bot : ∀ w, errR w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot ‖w‖
private lemma errR_cont : Continuous errR := continuous_coe_real_ereal.comp continuous_norm
private lemma errR_coer : IsOneCoercive errR :=
  ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ by simp [errR]⟩

/-- Erratum 1 disproof (`FS-Theory.tex:1917–1925`): `\eqref{eq:VV inclusion}` fails on a valid
$(m=1, p=1, q=1)$ LME instance. -/
theorem not_valueBoundSublevel_subset_proj_jointBoundSublevel :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ : ℝ) (γmax : Euc 1) (ζ : ℝ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ j, 0 < γmax j) ∧ (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧
      IsOneCoercive R ∧ (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧
      ¬ (valueBoundSublevel n X Z Y Λ R η μ γmax ζ ⊆
        {w : Euc 1 × Euc 1 | (∀ j, w.2 j ≤ γmax j) ∧ ∃ x : Euc 1 × Euc 1,
          (∀ j, 0 < x.2 j) ∧ (x, w) ∈ jointBoundSublevel n X Z Y Λ R η μ γmax ζ}) := by
  let ζ : ℝ := relaxedValueFun errN errM0 errM0 errY0 errL1 1 100 (0, 0) + 1
  refine ⟨errN, errM0, errM0, errY0, errL1, err_hΛ, errR, 1, 100, errG, ζ,
    fun _ ↦ Nat.one_pos, err_hη, by norm_num, fun _ ↦ zero_lt_one, errR_bot,
    fun w ↦ EReal.coe_zero ▸ EReal.coe_le_coe_iff.mpr (norm_nonneg w),
    errR_cont.lowerSemicontinuous, errR_coer,
    ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩, fun hsub ↦ ?_⟩
  have h0_mem : (0, 0) ∈ valueBoundSublevel errN errM0 errM0 errY0 errL1 errR 1 100 errG ζ := by
    rw [mem_valueBoundSublevel_iff, VariationalAnalysis.charIndicator_of_mem (fun _ ↦ le_rfl),
      add_zero, show errR (0, 0) = 0 by simp [errR], add_zero, EReal.coe_le_coe_iff]
    exact ⟨by dsimp [ζ]; linarith, fun _ ↦ zero_le_one⟩
  obtain ⟨-, x, hx_pos, hx_joint⟩ := hsub h0_mem
  rw [mem_jointBoundSublevel_iff] at hx_joint
  have hx_le := hx_joint.1
  rw [relaxedJointObj_eq_coe_of_pos errN errM0 errM0 errY0 errL1 1 (by norm_num) hx_pos
    (fun _ ↦ le_rfl) (errR_bot (0, 0)) (EReal.coe_ne_top _), EReal.coe_le_coe_iff] at hx_le
  rw [show (errR (0, 0)).toReal = 0 by simp [errR]] at hx_le
  have hlog_lb : 200 * Real.log 10 ≤ -100 * ∑ j : Fin 1, Real.log (x.2 j / 100) := by
    have hlog := Real.log_le_log (div_pos (hx_pos 0) (by norm_num))
      (show x.2 0 / 100 ≤ 1 / 100 by linarith [hx_joint.2.1 0])
    rw [one_div, Real.log_inv, show (100 : ℝ) = (10 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; linarith
  have hu_ub : relaxedValueFun errN errM0 errM0 errY0 errL1 1 100 (0, 0) ≤
      100 * Real.log 10 + 50 := by
    have h := trivial_lme_u0_le (μ := 100) (t := 10) (by norm_num) (by norm_num)
    rw [show (10 : ℝ) / 100 = (10 : ℝ)⁻¹ by norm_num, Real.log_inv] at h; linarith
  have hlog10_gt : 1 < Real.log 10 := by
    have hexp : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at h
      nlinarith [Real.exp_pos (1 / 2 : ℝ), mul_inv_cancel₀ (Real.exp_pos (1 / 2 : ℝ)).ne']
    rw [Real.lt_log_iff_exp_lt (by norm_num), show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num,
      Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  dsimp [ζ] at hx_le
  linarith [lmeDiagNegLogLik_trivial_eq_zero errN errL1 (fun _ ↦ rfl) x.1 x.2,
    couplingQuad_nonneg zero_le_one (x.1 - 0) (x.2 - 0)]

/-- Erratum 2 disproof (`FS-Theory.tex:1927–1928`): $\zeta > u_{\eta,\mu}(\tilde w)$ does not
imply nonempty interior of $\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta)$ when $+R(\tilde w)$ is
present. -/
theorem not_nonempty_interior_valueBoundSublevel_of_unshifted_zeta :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ : ℝ) (γmax : Euc 1) (ζ : ℝ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ j, 0 < γmax j) ∧ (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧
      IsOneCoercive R ∧ Continuous R ∧ (∃ w ∈ nonnegCone 1 1, R w ≠ ⊤) ∧
      (∃ w₀ ∈ nonnegCone 1 1, (∀ j, w₀.2 j < γmax j) ∧
        R w₀ ≠ ⊤ ∧ relaxedValueFun n X Z Y Λ η μ w₀ < ζ) ∧
      ¬ (interior (valueBoundSublevel n X Z Y Λ R η μ γmax ζ)).Nonempty := by
  let R : Euc 1 × Euc 1 → EReal := fun w ↦ ((10 + ‖w‖ : ℝ) : EReal)
  have hR_bot : ∀ w, R w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot _
  have hR_cont : Continuous R :=
    continuous_coe_real_ereal.comp (continuous_const.add continuous_norm)
  refine ⟨errN, errM0, errM0, errY0, errL1, err_hΛ, R, 1, 1, errG, 1, fun _ ↦ Nat.one_pos,
    err_hη, one_pos, fun _ ↦ zero_lt_one, hR_bot,
    fun w ↦ EReal.coe_zero ▸ EReal.coe_le_coe_iff.mpr (by positivity),
    hR_cont.lowerSemicontinuous, ⟨1, zero_lt_one, 1, zero_lt_one,
      fun w _ ↦ by simpa [R] using EReal.coe_le_coe_iff.mpr (by linarith : 1 * ‖w‖ ≤ 10 + ‖w‖)⟩,
    hR_cont, ⟨(0, 0), fun _ ↦ le_rfl, EReal.coe_ne_top _⟩,
    ⟨(0, 0), fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, EReal.coe_ne_top _, by linarith [err_u0_le]⟩,
    fun ⟨w, hw⟩ ↦ ?_⟩
  obtain ⟨-, -, hw_le⟩ := valueBoundSublevel_mem_cone_and_le errN errM0 errM0 errY0 errL1 hR_bot 1 1
    errG 1 (interior_subset hw)
  obtain ⟨hx_pos, hu_decomp⟩ := trivial_lme_u_one_one_decomp w
  set x := relaxedSolMap errN errM0 errM0 errY0 errL1 1 1 w
  nlinarith [err_snd_le_norm w, Real.log_le_sub_one_of_pos hx_pos,
    show (R w).toReal = 10 + ‖w‖ from rfl, sq_nonneg (x.1 0 - w.1 0),
    sq_nonneg (x.2 0 - w.2 0 - 1)]

/-- Erratum 3 disproof (`FS-Theory.tex:1931–1935`): at $\omega = 0$,
$\widetilde{\mathcal{V}}(\eta,\mu,\gamma_{\max},\zeta,0)$ can have empty interior even when
$\mathcal{V}(\eta,\mu,\gamma_{\max},\zeta) \ne \emptyset$. -/
theorem not_nonempty_interior_smoothedSublevelHull_of_omega_zero :
    ∃ (n : Fin 1 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 1) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 1 × Euc 1 → EReal) (η μ : ℝ) (γmax : Euc 1) (ζ : ℝ),
      (∀ i, 0 < n i) ∧ weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧
      (∀ j, 0 < γmax j) ∧ (∀ w, R w ≠ ⊥) ∧ (∀ w, 0 ≤ R w) ∧ LowerSemicontinuous R ∧
      IsOneCoercive R ∧ Continuous R ∧ (valueBoundSublevel n X Z Y Λ R η μ γmax ζ).Nonempty ∧
      ¬ (interior (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ 0)).Nonempty := by
  have h0_mem : (0, 0) ∈ valueBoundSublevel errN errM0 errM0 errY0 errL1 errR 1 1 errG (1 / 2) := by
    rw [mem_valueBoundSublevel_iff, VariationalAnalysis.charIndicator_of_mem (fun _ ↦ le_rfl),
      add_zero, show errR (0, 0) = 0 by simp [errR], add_zero, EReal.coe_le_coe_iff]
    exact ⟨err_u0_le, fun _ ↦ zero_le_one⟩
  have hV_eq : valueBoundSublevel errN errM0 errM0 errY0 errL1 errR 1 1 errG (1 / 2) =
      {(0, 0)} := by
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.singleton_subset_iff.mpr h0_mem)
    obtain ⟨-, -, hw_le⟩ := valueBoundSublevel_mem_cone_and_le errN errM0 errM0 errY0 errL1
      errR_bot 1 1 errG (1 / 2) hw
    obtain ⟨hx_pos, hu_decomp⟩ := trivial_lme_u_one_one_decomp w
    set x := relaxedSolMap errN errM0 errM0 errY0 errL1 1 1 w
    have hRw : (errR w).toReal = ‖w‖ := rfl
    have hx2_eq1 : x.2 0 = 1 := by
      by_contra hne
      nlinarith [err_snd_le_norm w, Real.log_lt_sub_one_of_pos hx_pos hne,
        sq_nonneg (x.1 0 - w.1 0), sq_nonneg (x.2 0 - w.2 0 - 1)]
    have hsq2_eq0 : (x.2 0 - w.2 0 - 1) ^ 2 = 0 := by
      nlinarith [err_snd_le_norm w, Real.log_le_sub_one_of_pos hx_pos, sq_nonneg (x.1 0 - w.1 0)]
    have hw2_eq0 : w.2 0 = 0 := by linarith [sq_eq_zero_iff.mp hsq2_eq0]
    exact Set.mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm
      (by linarith [Real.log_le_sub_one_of_pos hx_pos,
        show 0 ≤ (1 / 2 : ℝ) * (x.1 0 - w.1 0) ^ 2 by positivity]) (norm_nonneg w)))
  refine ⟨errN, errM0, errM0, errY0, errL1, err_hΛ, errR, 1, 1, errG, 1 / 2,
    fun _ ↦ Nat.one_pos, err_hη, one_pos, fun _ ↦ zero_lt_one, errR_bot,
    fun w ↦ EReal.coe_zero ▸ EReal.coe_le_coe_iff.mpr (norm_nonneg w),
    errR_cont.lowerSemicontinuous, errR_coer, errR_cont, ⟨(0, 0), h0_mem⟩, ?_⟩
  rw [smoothedSublevelHull_def, hV_eq, Set.zero_smul_set (nonempty_unitClosedBallProd 1 1),
    show ({(0, 0)} + (0 : Set (Euc 1 × Euc 1))) = {(0, 0)} by ext w; simp,
    convexHull_singleton, isClosed_singleton.closure_eq, interior_singleton]
  exact Set.not_nonempty_empty

end ErrataDisproofs

/-! ### Non-Vacuity Witness -/

section Witness

private lemma minEigenvalue_one_fin2 :
    minEigenvalue (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one = 1 := by
  apply le_antisymm
  · simpa [dotProduct] using minEigenvalue_mul_norm_sq_le_dotProduct
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.isHermitian_one (EuclideanSpace.single 0 1)
  · rw [minEigenvalue_def, Finset.le_inf'_iff]; intro k _
    let h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian := Matrix.isHermitian_one
    let v : Euc 2 := h1.eigenvectorBasis k
    have hv1 : ‖v‖ = 1 := h1.eigenvectorBasis.orthonormal.norm_eq_one k
    have hmul : v.ofLp = (h1.eigenvalues k) • v.ofLp := by
      simpa [Matrix.one_mulVec] using h1.mulVec_eigenvectorBasis k
    obtain ⟨j, hj⟩ := Function.ne_iff.mp fun h0 ↦ by
      have : v = 0 := WithLp.ofLp_injective 2 h0; rw [this, norm_zero] at hv1; norm_num at hv1
    exact (mul_right_cancel₀ hj (by
      simpa [one_mul, Pi.smul_apply, smul_eq_mul] using congrFun hmul j)).le

/-- Nontrivial (`m = 2, p = 2, q = 2`) non-vacuity witness verifying joint satisfiability of
compactness, convexity, nonempty interior, and Lipschitz gradient on $\widetilde{\mathcal{V}}$. -/
theorem exists_levelSetSmoothness_witness :
    ∃ (n : Fin 2 → ℕ) (X Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ) (Y : ∀ i, Euc (n i))
      (Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ) (hΛ : ∀ i, (Λ i).PosDef)
      (R : Euc 2 × Euc 2 → EReal) (η μ : ℝ) (γmax : Euc 2) (ζ ω : ℝ)
      (K_grad K_fderiv : NNReal),
      0 < weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) ∧
      weakConvexityBarEta n Z Λ (fun i ↦ (hΛ i).isHermitian) < η ∧ 0 < μ ∧ 0 < ω ∧
      IsCompact (jointBoundSublevel n X Z Y Λ R η μ γmax ζ) ∧
      IsCompact (valueBoundSublevel n X Z Y Λ R η μ γmax ζ) ∧
      Convex ℝ (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω) ∧
      IsCompact (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω) ∧
      (interior (valueBoundSublevel n X Z Y Λ R η μ γmax ζ)).Nonempty ∧
      (interior (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω)).Nonempty ∧
      LipschitzOnWith K_grad
        (gradient (fun u : WithLp 2 (Euc 2 × Euc 2) ↦ relaxedValueFun n X Z Y Λ η μ u.ofLp))
        {w : WithLp 2 (Euc 2 × Euc 2) |
          w.ofLp ∈ smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω} ∧
      LipschitzOnWith K_fderiv (fderiv ℝ (relaxedValueFun n X Z Y Λ η μ))
        (smoothedSublevelHull n X Z Y Λ R η μ γmax ζ ω) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let X : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Z : ∀ i, Matrix (Fin (n i)) (Fin 2) ℝ := fun _ ↦ 1
  let Y : ∀ i, Euc (n i) := fun _ ↦ 0
  let Λ : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℝ := fun _ ↦ 1
  have hΛ : ∀ i, (Λ i).PosDef := fun _ ↦ Matrix.PosDef.one
  have hΛ_herm : ∀ i, (Λ i).IsHermitian := fun i ↦ (hΛ i).isHermitian
  have hnorm_one : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := le_antisymm Matrix.l2_opNorm_one_le
    (by have h := Matrix.norm_apply_le_l2_opNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
        simpa only [Matrix.one_apply_eq, norm_one] using h)
  have hnuGroup_eq : ∀ i : Fin 2, nuGroup n Z Λ hΛ_herm i = (1 / 2 : ℝ) := fun i ↦ by
    rw [nuGroup_of_pos n Z Λ hΛ_herm (i := i) Nat.zero_lt_two]
    dsimp [Z, Λ, n]; rw [minEigenvalue_one_fin2, hnorm_one]; norm_num
  have hnu_eq : weakConvexityNu n Z Λ hΛ_herm = (1 / 2 : ℝ) := by
    rw [weakConvexityNu_def]; split_ifs with hm
    · exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hnuGroup_eq i).le)
        ((hnuGroup_eq 0) ▸ Finset.le_sup' (nuGroup n Z Λ hΛ_herm) (Finset.mem_univ 0))
    · exact absurd Nat.zero_lt_two hm
  have hbarEta_eq : weakConvexityBarEta n Z Λ hΛ_herm = 1 := by
    rw [weakConvexityBarEta_def, hnu_eq]; norm_num
  have hη : weakConvexityBarEta n Z Λ hΛ_herm < (2 : ℝ) := by rw [hbarEta_eq]; exact one_lt_two
  let R : Euc 2 × Euc 2 → EReal := fun w ↦ (‖w‖ : EReal)
  have hR_bot : ∀ w, R w ≠ ⊥ := fun w ↦ EReal.coe_ne_bot ‖w‖
  have hR_cont : Continuous R := continuous_coe_real_ereal.comp continuous_norm
  have hL := hR_cont.lowerSemicontinuous
  have hR_cond : ((1 : ℝ) = 0 → IsLevelCompact R) ∧ ((0 : ℝ) < 1 → IsOneCoercive R) :=
    ⟨fun h ↦ absurd h one_ne_zero, fun _ ↦ ⟨1, zero_lt_one, 1, zero_lt_one, fun w _ ↦ by simp [R]⟩⟩
  let γmax : Euc 2 := WithLp.toLp 2 fun _ ↦ 2
  let w₀ : Euc 2 × Euc 2 := (0, WithLp.toLp 2 fun _ ↦ 1)
  let ζ : ℝ := relaxedValueFun n X Z Y Λ 2 1 w₀ + ‖w₀‖ + 1
  have hw₀_int := nonempty_interior_valueBoundSublevel n X Z Y Λ hΛ hη zero_le_one γmax ζ
    ⟨w₀, fun j ↦ ⟨zero_lt_one, by norm_num [w₀, γmax]⟩, by
      change (relaxedValueFun n X Z Y Λ 2 1 w₀ : EReal) + (‖w₀‖ : EReal) < (ζ : EReal)
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; dsimp [ζ]; linarith, hR_cont.continuousAt⟩
  exact ⟨n, X, Z, Y, Λ, hΛ, R, 2, 1, γmax, ζ, 1, _, _, by rw [hbarEta_eq]; exact one_pos, hη,
    one_pos, one_pos,
    isCompact_jointBoundSublevel n X Z Y Λ hΛ hη zero_le_one hR_bot hL hR_cond γmax ζ,
    isCompact_valueBoundSublevel n X Z Y Λ hΛ hη zero_le_one hR_bot hL hR_cond γmax ζ,
    convex_smoothedSublevelHull n X Z Y Λ R 2 1 γmax ζ 1,
    isCompact_smoothedSublevelHull n X Z Y Λ hΛ hη zero_le_one hR_bot hL hR_cond γmax ζ 1,
    hw₀_int,
    nonempty_interior_smoothedSublevelHull n X Z Y Λ R 2 1 γmax ζ one_pos
      (hw₀_int.mono interior_subset),
    lipschitzOnWith_gradient_relaxedValueFun_smoothedSublevelHull n X Z Y Λ hΛ hη
      zero_le_one R γmax ζ 1,
    lipschitzOnWith_relaxedValueFun_fderiv_smoothedSublevelHull n X Z Y Λ hΛ hη
      zero_le_one R γmax ζ 1⟩

end Witness

end Papers.arxiv_2209_10575
