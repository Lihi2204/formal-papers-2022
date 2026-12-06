module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v1), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.Merit
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.SparseSphere.Basic

import Papers.arxiv_2203_00252.Norms
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Section 2.3 Worked Merit-Function Examples

Formalizes both worked examples from Section 2.3 (`breg-3op.tex` L400–461) of Xin Jiang and
Lieven Vandenberghe, *"Bregman three-operator splitting methods"* (`arXiv:2203.00252`):

* **Linear equality constraint (`A x = b`, `g = δ_{b}`)**:
  support function of dual-norm balls `{z | q z ≤ γ}` (`γ * q⋆ y`) and Euclidean closed balls
  (`γ * ‖y‖`), infimal convolution `γ * q⋆(A x - b)`, conjugate `⟪z, b⟫`, and the exact-penalty
  merit function when `effDom f ∩ D ⊆ X`.
* **`ℓ₁` minimization with linear inequality constraint (`A x ≤ b`)**:
  `l1NormFun`, `leSublevelIndicator`, `linfBall`, conjugates (`f⋆ = δ_{‖·‖_∞ ≤ 1}` and
  `g⋆`), support functions of `linfBall n κ` and `linfBall m λ ∩ ℝ^m_+`, infimal convolutions,
  exact-penalty merit formula on `ℝ^n × ℝ^m_+`, and an explicit counterexample witness recording
  the paper's intermediate typo (`σ_Z(y) = λ ∑ max{0, y_i}` vs `λ ∑ |y_i|`) on
  `Z = {z | ‖z‖_∞ ≤ λ}`.
-/

public section

noncomputable section

open Filter Set Topology
open TauCeti (IsDualNormPair fenchelConjugate)
open VariationalAnalysis (InGamma0 charIndicator infConv supportFun)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section LinearEqualityExample

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Support function of the dual-norm ball `{z : F | q z ≤ γ}` equals `γ * q⋆ y` for `0 ≤ γ`. -/
theorem supportFun_dualNormBall {q qStar : F → ℝ} (hq : IsDualNormPair q qStar)
    {γ : ℝ} (hγ : 0 ≤ γ) (y : F) :
    supportFun (innerₗ F) {z : F | q z ≤ γ} y = ((γ * qStar y : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · refine (VariationalAnalysis.supportFun_le_iff (innerₗ F)).2 fun z hz ↦ ?_
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]
    exact (hq.inner_le z y).trans (mul_le_mul_of_nonneg_right hz (hq.nonneg_right y))
  · have htop_le : supportFun (innerₗ F) {z : F | q z ≤ γ} y ≤ ((γ * qStar y : ℝ) : EReal) :=
      (VariationalAnalysis.supportFun_le_iff (innerₗ F)).2 fun z hz ↦ by
        rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]
        exact (hq.inner_le z y).trans (mul_le_mul_of_nonneg_right hz (hq.nonneg_right y))
    have htop : supportFun (innerₗ F) {z : F | q z ≤ γ} y ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) htop_le
    have h0 : (0 : F) ∈ {z : F | q z ≤ γ} := by simp [hq.map_zero_left, hγ]
    have h0_le : (0 : EReal) ≤ supportFun (innerₗ F) {z : F | q z ≤ γ} y := by
      simpa [innerₗ_apply_apply] using VariationalAnalysis.le_supportFun (innerₗ F) h0 y
    have hbot : supportFun (innerₗ F) {z : F | q z ≤ γ} y ≠ ⊥ := fun hb ↦
      EReal.coe_ne_bot _ (le_bot_iff.1 (h0_le.trans_eq hb))
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    rcases eq_or_lt_of_le hγ with rfl | hγ_pos
    · rw [zero_mul, ← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
      exact h0_le
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨z₀, hz₀_le, hz₀_dual⟩ := hq.exists_dual_right y (div_pos hε hγ_pos)
      have hz_mem : (γ • z₀) ∈ {z : F | q z ≤ γ} := by
        change q (γ • z₀) ≤ γ
        rw [hq.smul_left, abs_of_nonneg hγ_pos.le]
        exact mul_le_of_le_one_right hγ_pos.le hz₀_le
      have hle := VariationalAnalysis.le_supportFun (innerₗ F) hz_mem y
      rw [innerₗ_apply_apply, real_inner_smul_left, ← EReal.coe_toReal htop hbot,
        EReal.coe_le_coe_iff] at hle
      have hmul := mul_le_mul_of_nonneg_left hz₀_dual hγ_pos.le
      rw [mul_sub, mul_div_cancel₀ _ hγ_pos.ne'] at hmul
      linarith

/-- Support function of the closed ball `Metric.closedBall (0 : F) γ` equals `γ * ‖y‖`
for `0 ≤ γ`. -/
theorem supportFun_closedBall {γ : ℝ} (hγ : 0 ≤ γ) (y : F) :
    supportFun (innerₗ F) (Metric.closedBall (0 : F) γ) y = ((γ * ‖y‖ : ℝ) : EReal) := by
  have hball : Metric.closedBall (0 : F) γ = {z : F | ‖z‖ ≤ γ} := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hball]
  exact supportFun_dualNormBall TauCeti.isDualNormPair_norm hγ y

/-- Fenchel conjugate of the singleton indicator `charIndicator {b}` is `z ↦ ⟪b, z⟫`. -/
@[simp] theorem fenchelConjugate_charIndicator_singleton (b z : F) :
    fenchelConjugate (innerₗ F) (charIndicator ({b} : Set F)) z = ((⟪b, z⟫_ℝ : ℝ) : EReal) := by
  rw [VariationalAnalysis.fenchelConjugate_charIndicator, VariationalAnalysis.supportFun_apply]
  refine le_antisymm (iSup₂_le fun u hu ↦ by simp [mem_singleton_iff.1 hu]) ?_
  have hle := VariationalAnalysis.le_supportFun (innerₗ F) (mem_singleton b) z
  rw [VariationalAnalysis.supportFun_apply, innerₗ_apply_apply] at hle
  exact hle

/-- Infimal convolution of `charIndicator {b}` with the support function of `{z | q z ≤ γ}`
equals `γ * q⋆ (y - b)` for `0 ≤ γ`. -/
theorem infConv_charIndicator_singleton_supportFun_dualNormBall {q qStar : F → ℝ}
    (hq : IsDualNormPair q qStar) {γ : ℝ} (hγ : 0 ≤ γ) (b y : F) :
    infConv (charIndicator ({b} : Set F)) (supportFun (innerₗ F) {z : F | q z ≤ γ}) y =
      ((γ * qStar (y - b) : ℝ) : EReal) := by
  rw [VariationalAnalysis.infConv_apply]
  refine le_antisymm ((iInf_le _ b).trans_eq ?_) (le_iInf fun u ↦ ?_)
  · rw [VariationalAnalysis.charIndicator_of_mem (mem_singleton b), zero_add,
      supportFun_dualNormBall hq hγ]
  · by_cases hu : u = b
    · rw [hu, VariationalAnalysis.charIndicator_of_mem (mem_singleton b), zero_add,
        supportFun_dualNormBall hq hγ]
    · rw [VariationalAnalysis.charIndicator_of_notMem hu, supportFun_dualNormBall hq hγ,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Infimal convolution of `charIndicator {b}` with the support function of
`Metric.closedBall (0 : F) γ` equals `γ * ‖y - b‖` for `0 ≤ γ`. -/
theorem infConv_charIndicator_singleton_supportFun_closedBall {γ : ℝ} (hγ : 0 ≤ γ) (b y : F) :
    infConv (charIndicator ({b} : Set F))
        (supportFun (innerₗ F) (Metric.closedBall (0 : F) γ)) y =
      ((γ * ‖y - b‖ : ℝ) : EReal) := by
  have hball : Metric.closedBall (0 : F) γ = {z : F | ‖z‖ ≤ γ} := by
    ext z; simp [Metric.mem_closedBall, dist_zero_right]
  rw [hball]
  exact infConv_charIndicator_singleton_supportFun_dualNormBall TauCeti.isDualNormPair_norm hγ b y

/-- Exact-penalty merit function for equality-constrained problems `A x = b` with dual-norm ball
`Z = {z' | q z' ≤ γ}` (`0 ≤ γ`) when `effDom f ∩ D ⊆ X`:
`meritFun ... x z = f x + h x + γ * q⋆(A x - b) + ⟪b, z⟫ + (f + h)⋆(-Aᵀ z)`. -/
theorem meritFun_eq_constraint_dualNormBall [CompleteSpace E] [CompleteSpace F]
    {f : E → EReal} {D : Set E}
    {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥) (hdom : (effDom f ∩ D).Nonempty)
    {A : E →L[ℝ] F} {X : Set E} (hX : effDom f ∩ D ⊆ X)
    {q qStar : F → ℝ} (hq : IsDualNormPair q qStar)
    {γ : ℝ} (hγ : 0 ≤ γ) (hZ_comp : IsCompact {z' : F | q z' ≤ γ}) (b : F)
    {x : E} (hx : x ∈ effDom f ∩ D) (z : F) :
    meritFun f (charIndicator ({b} : Set F)) D h A X {z' : F | q z' ≤ γ} x z =
      f x + extDomFun D h x + ((γ * qStar (A x - b) + ⟪b, z⟫_ℝ : ℝ) : EReal) +
        fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) := by
  have hg : InGamma0 (charIndicator ({b} : Set F)) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.2
      ⟨⟨b, mem_singleton b⟩, isClosed_singleton, convex_singleton b⟩
  have hZ_ne : ({z' : F | q z' ≤ γ} : Set F).Nonempty := ⟨0, by simp [hq.map_zero_left, hγ]⟩
  have hZ_conv : Convex ℝ {z' : F | q z' ≤ γ} := fun z₁ hz₁ z₂ hz₂ a b₀ ha hb₀ hab ↦ by
    have htri := dualNormPair_add_le_left hq (a • z₁) (b₀ • z₂)
    rw [hq.smul_left, hq.smul_left, abs_of_nonneg ha, abs_of_nonneg hb₀] at htri
    exact htri.trans (by
      calc a * q z₁ + b₀ * q z₂ ≤ a * γ + b₀ * γ :=
            add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb₀)
        _ = (a + b₀) * γ := by ring
        _ = γ := by rw [hab, one_mul])
  have hfx_coe := EReal.coe_toReal (mem_effDom_iff.1 hx.1) (hf_bot x)
  obtain ⟨x₀, hx₀f, hx₀D⟩ := hdom
  have hfh_x₀ : (f + extDomFun D h) x₀ ≠ ⊤ := by
    rw [Pi.add_apply, extDomFun_of_mem hx₀D]
    exact EReal.add_ne_top (mem_effDom_iff.1 hx₀f) (EReal.coe_ne_top _)
  have hconj_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfh_x₀
    (-ContinuousLinearMap.adjoint A z)
  have hinf_eq : (⨅ x' ∈ X, erealLagrangian f (charIndicator ({b} : Set F)) D h A x' z) =
      -fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) -
        ((⟪b, z⟫_ℝ : ℝ) : EReal) := by
    rw [iInf_mem_erealLagrangian_eq_of_subset hX,
      iInf_erealLagrangian_eq hf_bot ⟨b, by simp⟩ ⟨x₀, hx₀f, hx₀D⟩ A z,
      fenchelConjugate_charIndicator_singleton b z]
  rw [meritFun_apply,
    iSup_mem_erealLagrangian_eq_infConv hf_bot hg hZ_ne hZ_conv hZ_comp hx,
    infConv_charIndicator_singleton_supportFun_dualNormBall hq hγ b (A x), hinf_eq,
    sub_eq_add_neg]
  have hneg_add : -(-fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A z) - ((⟪b, z⟫_ℝ : ℝ) : EReal)) =
      ((⟪b, z⟫_ℝ : ℝ) : EReal) +
        fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) := by
    cases hval : fenchelConjugate (innerₗ E) (f + extDomFun D h)
        (-ContinuousLinearMap.adjoint A z) with
    | bot => exact absurd hval hconj_bot
    | top => simp
    | coe r =>
      simp only [← EReal.coe_neg, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  rw [hneg_add, ← hfx_coe, extDomFun_of_mem hx.2, EReal.coe_add]
  simp only [add_assoc]

/-- Euclidean specialization of `meritFun_eq_constraint_dualNormBall` with
`Z = Metric.closedBall (0 : F) γ` (`0 ≤ γ`) in a finite-dimensional Euclidean space `F`. -/
theorem meritFun_eq_constraint_closedBall [CompleteSpace E] [CompleteSpace F] [ProperSpace F]
    {f : E → EReal} {D : Set E} {h : E → ℝ} (hf_bot : ∀ u, f u ≠ ⊥)
    (hdom : (effDom f ∩ D).Nonempty) {A : E →L[ℝ] F} {X : Set E} (hX : effDom f ∩ D ⊆ X)
    {γ : ℝ} (hγ : 0 ≤ γ) (b : F) {x : E} (hx : x ∈ effDom f ∩ D) (z : F) :
    meritFun f (charIndicator ({b} : Set F)) D h A X (Metric.closedBall (0 : F) γ) x z =
      f x + extDomFun D h x + ((γ * ‖A x - b‖ + ⟪b, z⟫_ℝ : ℝ) : EReal) +
        fenchelConjugate (innerₗ E) (f + extDomFun D h) (-ContinuousLinearMap.adjoint A z) := by
  have hball : Metric.closedBall (0 : F) γ = {z' : F | ‖z'‖ ≤ γ} := by
    ext z'; simp [Metric.mem_closedBall, dist_zero_right]
  have hcomp : IsCompact {z' : F | ‖z'‖ ≤ γ} := by
    rw [← hball]; exact isCompact_closedBall (0 : F) γ
  rw [hball]
  exact meritFun_eq_constraint_dualNormBall hf_bot hdom hX
    TauCeti.isDualNormPair_norm hγ hcomp b hx z

end LinearEqualityExample

section L1InequalityExample

/-- Extended-real `ℓ₁` norm on `EuclideanSpace ℝ (Fin n)`: `∑ i, |x i|`. -/
def l1NormFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((EuclideanSpace.l1Norm x : ℝ) : EReal)

theorem l1NormFun_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    l1NormFun n x = ((EuclideanSpace.l1Norm x : ℝ) : EReal) := (rfl)

@[simp, grind =] theorem l1NormFun_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    l1NormFun n x = ((∑ i : Fin n, |x i| : ℝ) : EReal) := by
  rw [l1NormFun_def, EuclideanSpace.l1Norm_def]

/-- Indicator of `{y : EuclideanSpace ℝ (Fin m) | ∀ i, y i ≤ b i}`. -/
def leSublevelIndicator {m : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : EReal :=
  charIndicator {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} y

theorem leSublevelIndicator_def {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) :
    leSublevelIndicator b y = charIndicator {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} y :=
  (rfl)

@[simp, grind =] theorem leSublevelIndicator_apply {m : ℕ} (b y : EuclideanSpace ℝ (Fin m)) :
    leSublevelIndicator b y = charIndicator {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} y :=
  (rfl)

/-- Closed `ℓ_∞` ball `{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ κ}`. -/
def linfBall (n : ℕ) (κ : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, |x i| ≤ κ}

theorem linfBall_def (n : ℕ) (κ : ℝ) :
    linfBall n κ = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ κ} := (rfl)

@[simp, grind =] theorem mem_linfBall_iff {n : ℕ} {κ : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ linfBall n κ ↔ ∀ i : Fin n, |x i| ≤ κ := (Iff.rfl)

theorem isCompact_linfBall (n : ℕ) (κ : ℝ) : IsCompact (linfBall n κ) := by
  have hsub : linfBall n κ ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
      (Real.sqrt n * max κ 0) := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin n, ‖x i‖ ^ 2 ≤ (n : ℝ) * (max κ 0) ^ 2 := by
      calc ∑ i : Fin n, ‖x i‖ ^ 2
          ≤ ∑ _i : Fin n, (max κ 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hx i).trans (le_max_left _ _)) 2
        _ = (n : ℝ) * (max κ 0) ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin n, ‖x i‖ ^ 2)
        ≤ Real.sqrt ((n : ℝ) * (max κ 0) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt n * Real.sqrt ((max κ 0) ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt n * max κ 0 := by rw [Real.sqrt_sq (le_max_right κ 0)]
  have hcl : IsClosed (linfBall n κ) := by
    have heq : linfBall n κ = ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | |x i| ≤ κ} := by
      ext x; simp [mem_linfBall_iff]
    rw [heq]
    exact isClosed_iInter fun i ↦
      isClosed_le ((EuclideanSpace.proj i).continuous.abs) continuous_const
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) _).of_isClosed_subset hcl hsub

theorem convex_linfBall (n : ℕ) (κ : ℝ) : Convex ℝ (linfBall n κ) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_linfBall_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  calc |a * x i + b * y i|
      ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * κ + b * κ := add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = κ := by rw [← add_mul, hab, one_mul]

/-- Nonnegative orthant slice `{z : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ z i ∧ z i ≤ lam}`. -/
def nonnegLinfBall (m : ℕ) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {z | ∀ i : Fin m, 0 ≤ z i ∧ z i ≤ lam}

theorem nonnegLinfBall_def (m : ℕ) (lam : ℝ) :
    nonnegLinfBall m lam =
      {z : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 ≤ z i ∧ z i ≤ lam} := (rfl)

@[simp, grind =] theorem mem_nonnegLinfBall_iff {m : ℕ} {lam : ℝ}
    {z : EuclideanSpace ℝ (Fin m)} :
    z ∈ nonnegLinfBall m lam ↔ ∀ i : Fin m, 0 ≤ z i ∧ z i ≤ lam := (Iff.rfl)

theorem isCompact_nonnegLinfBall (m : ℕ) (lam : ℝ) : IsCompact (nonnegLinfBall m lam) := by
  have heq : nonnegLinfBall m lam =
      (⋂ i : Fin m, {z : EuclideanSpace ℝ (Fin m) | 0 ≤ z i}) ∩ linfBall m lam := by
    ext z
    simp only [mem_nonnegLinfBall_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      mem_linfBall_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (abs_of_nonneg (h i).1).symm ▸ (h i).2⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨h1 i, (abs_le.1 (h2 i)).2⟩⟩
  rw [heq]
  have hcl : IsClosed (⋂ i : Fin m, {z : EuclideanSpace ℝ (Fin m) | 0 ≤ z i}) :=
    isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous
  exact (isCompact_linfBall m lam).of_isClosed_subset
    (hcl.inter (isCompact_linfBall m lam).isClosed) Set.inter_subset_right

theorem convex_nonnegLinfBall (m : ℕ) (lam : ℝ) : Convex ℝ (nonnegLinfBall m lam) := by
  intro x hx y hy a b ha hb hab i
  simp only [mem_nonnegLinfBall_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
  refine ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1), ?_⟩
  calc a * x i + b * y i ≤ a * lam + b * lam :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha) (mul_le_mul_of_nonneg_left (hy i).2 hb)
    _ = lam := by rw [← add_mul, hab, one_mul]

theorem inGamma0_l1NormFun (n : ℕ) : InGamma0 (l1NormFun n) := by
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, by rw [l1NormFun_def]; exact EReal.coe_ne_top _⟩,
    continuous_coe_real_ereal.comp EuclideanSpace.continuous_l1Norm |>.lowerSemicontinuous, ?_⟩
  have hconv : ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have htri := EuclideanSpace.l1Norm_add_le (a • x) (b • y)
      rw [EuclideanSpace.l1Norm_smul, EuclideanSpace.l1Norm_smul,
        abs_of_nonneg ha, abs_of_nonneg hb] at htri
      exact htri⟩
  have hep := hconv.convex_epigraph
  refine fun p hp q hq a b ha hb hab ↦ ?_
  simp only [mem_ofPred_eq, l1NormFun_def, EReal.coe_le_coe_iff] at hp hq ⊢
  exact (hep ⟨Set.mem_univ _, hp⟩ ⟨Set.mem_univ _, hq⟩ ha hb hab).2

theorem inGamma0_leSublevelIndicator {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    InGamma0 (leSublevelIndicator b) := by
  refine VariationalAnalysis.inGamma0_charIndicator_iff.2 ⟨⟨b, fun _ ↦ le_rfl⟩, ?_, ?_⟩
  · have heq : {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} =
        ⋂ i : Fin m, {u : EuclideanSpace ℝ (Fin m) | u i ≤ b i} := by ext u; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le (EuclideanSpace.proj i).continuous continuous_const
  · intro x hx y hy c d hc hd hcd i
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc c * x i + d * y i ≤ c * b i + d * b i :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i) hc) (mul_le_mul_of_nonneg_left (hy i) hd)
      _ = (c + d) * b i := by ring
      _ = b i := by rw [hcd, one_mul]

/-- Support function of `linfBall n κ` equals `w ↦ κ * ∑ i, |w i|` for `0 ≤ κ`. -/
theorem supportFun_linfBall {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (w : EuclideanSpace ℝ (Fin n)) :
    supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) (linfBall n κ) w =
      ((κ * ∑ i : Fin n, |w i| : ℝ) : EReal) := by
  rw [VariationalAnalysis.supportFun_apply]
  refine le_antisymm (iSup₂_le fun u hu ↦ ?_) ?_
  · rw [innerₗ_apply_apply, EReal.coe_le_coe_iff, PiLp.inner_apply]
    calc ∑ i : Fin n, inner ℝ (u.ofLp i) (w.ofLp i)
        = ∑ i : Fin n, u i * w i := Finset.sum_congr rfl fun i _ ↦ by
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      _ ≤ ∑ i : Fin n, κ * |w i| := Finset.sum_le_sum fun i _ ↦ by
        calc u i * w i ≤ |u i * w i| := le_abs_self _
          _ = |u i| * |w i| := abs_mul _ _
          _ ≤ κ * |w i| := mul_le_mul_of_nonneg_right (mem_linfBall_iff.1 hu i) (abs_nonneg _)
      _ = κ * ∑ i : Fin n, |w i| := by rw [← Finset.mul_sum]
  · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦ if 0 ≤ w i then κ else -κ
    have hu : u ∈ linfBall n κ := fun i ↦ by
      dsimp only [u]; split_ifs <;> simp [abs_of_nonneg hκ]
    refine le_trans ?_ (le_biSup (fun x ↦
      (innerₗ (EuclideanSpace ℝ (Fin n)) x w : EReal)) hu)
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff, PiLp.inner_apply]
    have hsum : ∑ i : Fin n, inner ℝ (u.ofLp i) (w.ofLp i) = κ * ∑ i : Fin n, |w i| := by
      calc ∑ i : Fin n, inner ℝ (u.ofLp i) (w.ofLp i)
          = ∑ i : Fin n, κ * |w i| := Finset.sum_congr rfl fun i _ ↦ by
            rw [RCLike.inner_apply, conj_trivial, mul_comm]
            dsimp only [u]
            change (if 0 ≤ w i then κ else -κ) * w i = κ * |w i|
            split_ifs with hwi
            · rw [abs_of_nonneg hwi]
            · rw [abs_of_neg (not_le.1 hwi)]; ring
        _ = κ * ∑ i : Fin n, |w i| := by rw [← Finset.mul_sum]
    linarith

/-- Support function of the nonnegative orthant slice
`{z : EuclideanSpace ℝ (Fin m) | ∀ i, 0 ≤ z i ∧ z i ≤ lam}` equals
`y ↦ lam * ∑ i, max 0 (y i)` for `0 ≤ lam`. -/
theorem supportFun_nonneg_linfBall {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    supportFun (innerₗ (EuclideanSpace ℝ (Fin m)))
        {z : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 ≤ z i ∧ z i ≤ lam} y =
      ((lam * ∑ i : Fin m, max 0 (y i) : ℝ) : EReal) := by
  rw [VariationalAnalysis.supportFun_apply]
  refine le_antisymm (iSup₂_le fun z hz ↦ ?_) ?_
  · rw [innerₗ_apply_apply, EReal.coe_le_coe_iff, PiLp.inner_apply]
    calc ∑ i : Fin m, inner ℝ (z.ofLp i) (y.ofLp i)
        = ∑ i : Fin m, z i * y i := Finset.sum_congr rfl fun i _ ↦ by
          rw [RCLike.inner_apply, conj_trivial, mul_comm]
      _ ≤ ∑ i : Fin m, lam * max 0 (y i) := Finset.sum_le_sum fun i _ ↦ by
        calc z i * y i ≤ z i * max 0 (y i) :=
              mul_le_mul_of_nonneg_left (le_max_right 0 (y i)) (hz i).1
          _ ≤ lam * max 0 (y i) :=
              mul_le_mul_of_nonneg_right (hz i).2 (le_max_left 0 (y i))
      _ = lam * ∑ i : Fin m, max 0 (y i) := by rw [← Finset.mul_sum]
  · let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ if 0 ≤ y i then lam else 0
    have hz : z ∈ {z : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, 0 ≤ z i ∧ z i ≤ lam} := fun i ↦ by
      dsimp only [z]; split_ifs <;> simp [hlam]
    refine le_trans ?_ (le_biSup (fun x ↦
      (innerₗ (EuclideanSpace ℝ (Fin m)) x y : EReal)) hz)
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff, PiLp.inner_apply]
    have hsum : ∑ i : Fin m, inner ℝ (z.ofLp i) (y.ofLp i) =
        lam * ∑ i : Fin m, max 0 (y i) := by
      calc ∑ i : Fin m, inner ℝ (z.ofLp i) (y.ofLp i)
          = ∑ i : Fin m, lam * max 0 (y i) := Finset.sum_congr rfl fun i _ ↦ by
            rw [RCLike.inner_apply, conj_trivial, mul_comm]
            dsimp only [z]
            change (if 0 ≤ y i then lam else 0) * y i = lam * max 0 (y i)
            split_ifs with hyi
            · rw [max_eq_right hyi]
            · rw [max_eq_left (not_le.1 hyi).le]; ring
        _ = lam * ∑ i : Fin m, max 0 (y i) := by rw [← Finset.mul_sum]
    linarith

/-- Support function of `nonnegLinfBall m lam` equals `y ↦ lam * ∑ i, max 0 (y i)` for
`0 ≤ lam`. -/
theorem supportFun_nonnegLinfBall {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (y : EuclideanSpace ℝ (Fin m)) :
    supportFun (innerₗ (EuclideanSpace ℝ (Fin m))) (nonnegLinfBall m lam) y =
      ((lam * ∑ i : Fin m, max 0 (y i) : ℝ) : EReal) :=
  supportFun_nonneg_linfBall hlam y

/-- **Compiled-source erratum witness**: on `Z = {z | ∀ i, |z i| ≤ 1}` in `ℝ^1` and
`y = (-1 : ℝ^1)`, `σ_Z(y) = 1 ≠ 0 = 1 * max 0 (y 0)`, refuting the paper's intermediate formula
`σ_Z(y) = λ ∑ max{0, y_i}` for `Z = {z | ‖z‖_∞ ≤ λ}` (whereas the formula holds for
`Z ∩ ℝ^m_+`). -/
theorem supportFun_linfBall_ne_sum_max_witness :
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    supportFun (innerₗ (EuclideanSpace ℝ (Fin 1))) (linfBall 1 1) y = (1 : EReal) ∧
      ((1 * ∑ i : Fin 1, max 0 (y i) : ℝ) : EReal) = (0 : EReal) ∧
      supportFun (innerₗ (EuclideanSpace ℝ (Fin 1))) (linfBall 1 1) y ≠
        ((1 * ∑ i : Fin 1, max 0 (y i) : ℝ) : EReal) := by
  intro y
  have h1 : supportFun (innerₗ (EuclideanSpace ℝ (Fin 1))) (linfBall 1 1) y = (1 : EReal) := by
    rw [supportFun_linfBall zero_le_one]
    simp [y]
  have h2 : ((1 * ∑ i : Fin 1, max 0 (y i) : ℝ) : EReal) = (0 : EReal) := by
    simp [y]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

/-- Fenchel conjugate of `l1NormFun n` is `charIndicator (linfBall n 1)`. -/
theorem fenchelConjugate_l1NormFun (n : ℕ) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1NormFun n) =
      charIndicator (linfBall n 1) := by
  have h := VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator
    (convex_linfBall n 1) (isCompact_linfBall n 1).isClosed
  have hσ : supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) (linfBall n 1) = l1NormFun n := by
    ext w
    rw [supportFun_linfBall zero_le_one, one_mul, l1NormFun_apply]
  rwa [hσ] at h

/-- Infimal convolution of `f⋆ = charIndicator (linfBall n 1)` with `σ_{linfBall n κ}`
equals `κ * ∑ i, max 0 (|w i| - 1)` for `0 ≤ κ`. -/
theorem infConv_fenchelConjugate_l1NormFun_supportFun {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ)
    (w : EuclideanSpace ℝ (Fin n)) :
    infConv (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1NormFun n))
        (supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) (linfBall n κ)) w =
      ((κ * ∑ i : Fin n, max 0 (|w i| - 1) : ℝ) : EReal) := by
  rw [fenchelConjugate_l1NormFun n, VariationalAnalysis.infConv_apply]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if |w i| ≤ 1 then w i else if 0 ≤ w i then 1 else -1
    have hu : u ∈ linfBall n 1 := fun i ↦ by
      dsimp only [u]
      split_ifs with h1 h2
      · exact h1
      · simp
      · simp
    refine (iInf_le _ u).trans_eq ?_
    rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, supportFun_linfBall hκ]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |w i - u i| = max 0 (|w i| - 1)
    dsimp only [u]
    change |w i - (if |w i| ≤ 1 then w i else if 0 ≤ w i then 1 else -1)| = max 0 (|w i| - 1)
    split_ifs with h1 h2
    · rw [sub_self, abs_zero, max_eq_left (sub_nonpos.2 h1)]
    · have hw : 1 < w i := by rwa [abs_of_nonneg h2, not_le] at h1
      rw [abs_of_nonneg h2, abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    · have hw : w i < -1 := by
        rw [abs_of_neg (not_le.1 h2), not_le] at h1; linarith
      rw [abs_of_neg (not_le.1 h2), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · by_cases hu : u ∈ linfBall n 1
    · rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, supportFun_linfBall hκ,
        EReal.coe_le_coe_iff]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hκ
      have hui := mem_linfBall_iff.1 hu i
      have htri := abs_sub_abs_le_abs_sub (w i) (u i)
      change |w i| - |u i| ≤ |(w - u) i| at htri
      exact max_le (abs_nonneg _) (by linarith)
    · rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (by rw [supportFun_linfBall hκ]; exact EReal.coe_ne_bot _)]
      exact le_top

/-- Fenchel conjugate of `leSublevelIndicator b` is `⟪b, z⟫` when `∀ i, 0 ≤ z i` and `⊤`
otherwise. -/
theorem fenchelConjugate_leSublevelIndicator {m : ℕ} (b z : EuclideanSpace ℝ (Fin m)) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m))) (leSublevelIndicator b) z =
      (by classical exact if ∀ i : Fin m, 0 ≤ z i then ((⟪b, z⟫_ℝ : ℝ) : EReal) else ⊤) := by
  classical
  have hdef : leSublevelIndicator b =
      charIndicator {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} := by
    ext y; exact leSublevelIndicator_def b y
  rw [hdef, VariationalAnalysis.fenchelConjugate_charIndicator,
    VariationalAnalysis.supportFun_apply]
  split_ifs with hz
  · refine le_antisymm (iSup₂_le fun u hu ↦ ?_) ?_
    · rw [innerₗ_apply_apply, EReal.coe_le_coe_iff, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
      exact mul_le_mul_of_nonneg_left (hu i) (hz i)
    · have hle := VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ (Fin m)))
        (show b ∈ {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} from fun _ ↦ le_rfl) z
      rw [VariationalAnalysis.supportFun_apply, innerₗ_apply_apply] at hle
      exact hle
  · push Not at hz
    obtain ⟨i₀, hi₀⟩ := hz
    refine eq_top_iff.2 (le_of_forall_lt fun c hc ↦ ?_)
    induction c with
    | bot => exact bot_le.trans_lt (by
        have hle := VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ (Fin m)))
          (show b ∈ {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} from fun _ ↦ le_rfl) z
        rw [VariationalAnalysis.supportFun_apply] at hle
        exact lt_of_lt_of_le (EReal.bot_lt_coe _) hle)
    | top => exact absurd hc not_top_lt
    | coe r =>
      let t : ℝ := max 0 ((r - ⟪b, z⟫_ℝ + 1) / (-z i₀))
      let u : EuclideanSpace ℝ (Fin m) := b - EuclideanSpace.single i₀ t
      have ht_nn : 0 ≤ t := le_max_left 0 _
      have hu : u ∈ {v : EuclideanSpace ℝ (Fin m) | ∀ i, v i ≤ b i} := fun i ↦ by
        dsimp only [u]
        change b i - (WithLp.toLp 2 (Pi.single i₀ t) : EuclideanSpace ℝ (Fin m)) i ≤ b i
        by_cases hi : i = i₀
        · subst hi; simp [Pi.single_eq_same, ht_nn]
        · simp [Pi.single_eq_of_ne hi]
      refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_)
        (le_biSup (fun x ↦ (innerₗ (EuclideanSpace ℝ (Fin m)) x z : EReal)) hu)
      rw [innerₗ_apply_apply]
      dsimp only [u]
      rw [inner_sub_left, EuclideanSpace.inner_single_left, conj_trivial]
      have hmul : r - ⟪b, z⟫_ℝ + 1 ≤ -(t * z.ofLp i₀) := by
        have h1 := le_max_right 0 ((r - ⟪b, z⟫_ℝ + 1) / (-z i₀))
        change (r - ⟪b, z⟫_ℝ + 1) / (-z.ofLp i₀) ≤ t at h1
        rw [div_le_iff₀ (neg_pos.2 hi₀)] at h1
        exact h1.trans_eq (by ring)
      change r < ⟪b, z⟫_ℝ - t * z.ofLp i₀
      have hdiff : 1 ≤ (⟪b, z⟫_ℝ - t * z.ofLp i₀) - r := by
        calc (1 : ℝ) = (r - ⟪b, z⟫_ℝ + 1) + (⟪b, z⟫_ℝ - r) := by ring
          _ ≤ -(t * z.ofLp i₀) + (⟪b, z⟫_ℝ - r) := add_le_add hmul le_rfl
          _ = (⟪b, z⟫_ℝ - t * z.ofLp i₀) - r := by ring
      exact sub_pos.1 (lt_of_lt_of_le zero_lt_one hdiff)

/-- Infimal convolution of `leSublevelIndicator b` with `σ_{linfBall m lam}` equals
`lam * ∑ i, max 0 (y i - b i)` for `0 ≤ lam`. -/
theorem infConv_leSublevelIndicator_supportFun {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (b y : EuclideanSpace ℝ (Fin m)) :
    infConv (leSublevelIndicator b)
        (supportFun (innerₗ (EuclideanSpace ℝ (Fin m))) (linfBall m lam)) y =
      ((lam * ∑ i : Fin m, max 0 (y i - b i) : ℝ) : EReal) := by
  have hdef : leSublevelIndicator b =
      charIndicator {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} := by
    ext v; exact leSublevelIndicator_def b v
  rw [hdef, VariationalAnalysis.infConv_apply]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ min (y i) (b i)
    have hu : u ∈ {v : EuclideanSpace ℝ (Fin m) | ∀ i, v i ≤ b i} := fun i ↦ min_le_right _ _
    refine (iInf_le _ u).trans_eq ?_
    rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, supportFun_linfBall hlam]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |y i - min (y i) (b i)| = max 0 (y i - b i)
    rcases le_total (y i) (b i) with hyb | hby
    · rw [min_eq_left hyb, sub_self, abs_zero, max_eq_left (sub_nonpos.2 hyb)]
    · rw [min_eq_right hby, abs_of_nonneg (sub_nonneg.2 hby), max_eq_right (sub_nonneg.2 hby)]
  · by_cases hu : u ∈ {v : EuclideanSpace ℝ (Fin m) | ∀ i, v i ≤ b i}
    · rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, supportFun_linfBall hlam,
        EReal.coe_le_coe_iff]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hlam
      have hui : u i ≤ b i := hu i
      have hle : y i - b i ≤ |(y - u) i| := by
        change y i - b i ≤ |y i - u i|
        exact (sub_le_sub_left hui (y i)).trans (le_abs_self _)
      exact max_le (abs_nonneg _) hle
    · rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (by rw [supportFun_linfBall hlam]; exact EReal.coe_ne_bot _)]
      exact le_top

/-- Exact-penalty merit function for `ℓ₁` minimization subject to `A x ≤ b` with
`X = linfBall n κ` (`0 ≤ κ`) and `Z = linfBall m lam` (`0 ≤ lam`), on `ℝ^n × ℝ^m_+`. -/
theorem meritFun_l1_leSublevel {n m : ℕ} {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 0 ≤ lam)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin m)} (hz : ∀ i : Fin m, 0 ≤ z i) :
    meritFun (l1NormFun n) (leSublevelIndicator b) Set.univ (fun _ ↦ 0) A
        (linfBall n κ) (linfBall m lam) x z =
      (((∑ i : Fin n, |x i|) + lam * ∑ i : Fin m, max 0 (A x i - b i) + ⟪b, z⟫_ℝ +
        κ * ∑ i : Fin n, max 0 (|(ContinuousLinearMap.adjoint A z) i| - 1) : ℝ) : EReal) := by
  have hf := inGamma0_l1NormFun n
  have hg := inGamma0_leSublevelIndicator b
  have hX_ne : (linfBall n κ).Nonempty := ⟨0, fun _ ↦ by simp [hκ]⟩
  have hZ_ne : (linfBall m lam).Nonempty := ⟨0, fun _ ↦ by simp [hlam]⟩
  have hdom_X : (effDom (l1NormFun n) ∩ Set.univ ∩ linfBall n κ).Nonempty :=
    ⟨0, ⟨by rw [mem_effDom_iff, l1NormFun_def]; exact EReal.coe_ne_top _, trivial⟩,
      fun _ ↦ by simp [hκ]⟩
  have hx : x ∈ effDom (l1NormFun n) ∩ Set.univ :=
    ⟨by rw [mem_effDom_iff, l1NormFun_def]; exact EReal.coe_ne_top _, trivial⟩
  have hgz : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (leSublevelIndicator b) z = ((⟪b, z⟫_ℝ : ℝ) : EReal) := by
    rw [fenchelConjugate_leSublevelIndicator]
    exact ite_eq_left_iff.2 fun hnot ↦ absurd hz hnot
  have hz_dom : z ∈ effDom (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (leSublevelIndicator b)) := by
    rw [mem_effDom_iff, hgz]; exact EReal.coe_ne_top _
  have hfh_eq : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (l1NormFun n + extDomFun Set.univ (fun _ ↦ (0 : ℝ))) =
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1NormFun n) := by
    congr 1; ext u; simp [extDomFun_of_mem]
  rw [meritFun_eq_infConv hf hg isOpen_univ (convexOn_const 0 convex_univ)
      (fun _ _ ↦ differentiableAt_const 0) hX_ne (convex_linfBall n κ) (isCompact_linfBall n κ)
      hZ_ne (convex_linfBall m lam) (isCompact_linfBall m lam) hdom_X hx hz_dom,
    l1NormFun_apply, extDomFun_of_mem (Set.mem_univ x), EReal.coe_zero, add_zero,
    infConv_leSublevelIndicator_supportFun hlam b (A x), hgz, hfh_eq,
    infConv_fenchelConjugate_l1NormFun_supportFun hκ (-ContinuousLinearMap.adjoint A z)]
  have hneg_abs : ∀ i : Fin n,
      |(-ContinuousLinearMap.adjoint A z) i| = |(ContinuousLinearMap.adjoint A z) i| := fun i ↦
    abs_neg _
  change ((∑ i : Fin n, |x i| : ℝ) : EReal) +
      ((lam * ∑ i : Fin m, max 0 (A x i - b i) : ℝ) : EReal) +
      ((⟪b, z⟫_ℝ : ℝ) : EReal) +
      ((κ * ∑ i : Fin n, max 0 (|(-ContinuousLinearMap.adjoint A z) i| - 1) : ℝ) : EReal) = _
  simp_rw [hneg_abs]
  simp only [← EReal.coe_add]

/-- Infimal convolution of `leSublevelIndicator b` with `σ_{nonnegLinfBall m lam}` equals
`lam * ∑ i, max 0 (y i - b i)` for `0 ≤ lam`. -/
theorem infConv_leSublevelIndicator_supportFun_nonneg {m : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (b y : EuclideanSpace ℝ (Fin m)) :
    infConv (leSublevelIndicator b)
        (supportFun (innerₗ (EuclideanSpace ℝ (Fin m))) (nonnegLinfBall m lam)) y =
      ((lam * ∑ i : Fin m, max 0 (y i - b i) : ℝ) : EReal) := by
  have hdef : leSublevelIndicator b =
      charIndicator {u : EuclideanSpace ℝ (Fin m) | ∀ i, u i ≤ b i} := by
    ext v; exact leSublevelIndicator_def b v
  rw [hdef, VariationalAnalysis.infConv_apply]
  refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
  · let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ min (y i) (b i)
    have hu : u ∈ {v : EuclideanSpace ℝ (Fin m) | ∀ i, v i ≤ b i} := fun i ↦ min_le_right _ _
    refine (iInf_le _ u).trans_eq ?_
    rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, supportFun_nonnegLinfBall hlam]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change max 0 (y i - min (y i) (b i)) = max 0 (y i - b i)
    rcases le_total (y i) (b i) with hyb | hby
    · rw [min_eq_left hyb, sub_self, max_eq_left le_rfl, max_eq_left (sub_nonpos.2 hyb)]
    · rw [min_eq_right hby]
  · by_cases hu : u ∈ {v : EuclideanSpace ℝ (Fin m) | ∀ i, v i ≤ b i}
    · rw [VariationalAnalysis.charIndicator_of_mem hu, zero_add, supportFun_nonnegLinfBall hlam,
        EReal.coe_le_coe_iff]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hlam
      exact max_le (le_max_left 0 (y i - u i))
        ((sub_le_sub_left (hu i) (y i)).trans (le_max_right 0 (y i - u i)))
    · rw [VariationalAnalysis.charIndicator_of_notMem hu,
        EReal.top_add_of_ne_bot (by
          rw [supportFun_nonnegLinfBall hlam]; exact EReal.coe_ne_bot _)]
      exact le_top

/-- Exact-penalty merit function for `ℓ₁` minimization subject to `A x ≤ b` with
`X = linfBall n κ` (`0 ≤ κ`) and `Z = nonnegLinfBall m lam` (`0 ≤ lam`), on `ℝ^n × ℝ^m_+`. -/
theorem meritFun_l1_leSublevel_nonneg {n m : ℕ} {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 0 ≤ lam)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin m)} (hz : ∀ i : Fin m, 0 ≤ z i) :
    meritFun (l1NormFun n) (leSublevelIndicator b) Set.univ (fun _ ↦ 0) A
        (linfBall n κ) (nonnegLinfBall m lam) x z =
      (((∑ i : Fin n, |x i|) + lam * ∑ i : Fin m, max 0 (A x i - b i) + ⟪b, z⟫_ℝ +
        κ * ∑ i : Fin n, max 0 (|(ContinuousLinearMap.adjoint A z) i| - 1) : ℝ) : EReal) := by
  have hf := inGamma0_l1NormFun n
  have hg := inGamma0_leSublevelIndicator b
  have hX_ne : (linfBall n κ).Nonempty := ⟨0, fun _ ↦ by simp [hκ]⟩
  have hZ_ne : (nonnegLinfBall m lam).Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, by simp [hlam]⟩⟩
  have hdom_X : (effDom (l1NormFun n) ∩ Set.univ ∩ linfBall n κ).Nonempty :=
    ⟨0, ⟨by rw [mem_effDom_iff, l1NormFun_def]; exact EReal.coe_ne_top _, trivial⟩,
      fun _ ↦ by simp [hκ]⟩
  have hx : x ∈ effDom (l1NormFun n) ∩ Set.univ :=
    ⟨by rw [mem_effDom_iff, l1NormFun_def]; exact EReal.coe_ne_top _, trivial⟩
  have hgz : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (leSublevelIndicator b) z = ((⟪b, z⟫_ℝ : ℝ) : EReal) := by
    rw [fenchelConjugate_leSublevelIndicator]
    exact ite_eq_left_iff.2 fun hnot ↦ absurd hz hnot
  have hz_dom : z ∈ effDom (fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin m)))
      (leSublevelIndicator b)) := by
    rw [mem_effDom_iff, hgz]; exact EReal.coe_ne_top _
  have hfh_eq : fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n)))
      (l1NormFun n + extDomFun Set.univ (fun _ ↦ (0 : ℝ))) =
      fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1NormFun n) := by
    congr 1; ext u; simp [extDomFun_of_mem]
  rw [meritFun_eq_infConv hf hg isOpen_univ (convexOn_const 0 convex_univ)
      (fun _ _ ↦ differentiableAt_const 0) hX_ne (convex_linfBall n κ) (isCompact_linfBall n κ)
      hZ_ne (convex_nonnegLinfBall m lam) (isCompact_nonnegLinfBall m lam) hdom_X hx hz_dom,
    l1NormFun_apply, extDomFun_of_mem (Set.mem_univ x), EReal.coe_zero, add_zero,
    infConv_leSublevelIndicator_supportFun_nonneg hlam b (A x), hgz, hfh_eq,
    infConv_fenchelConjugate_l1NormFun_supportFun hκ (-ContinuousLinearMap.adjoint A z)]
  have hneg_abs : ∀ i : Fin n,
      |(-ContinuousLinearMap.adjoint A z) i| = |(ContinuousLinearMap.adjoint A z) i| := fun i ↦
    abs_neg _
  change ((∑ i : Fin n, |x i| : ℝ) : EReal) +
      ((lam * ∑ i : Fin m, max 0 (A x i - b i) : ℝ) : EReal) +
      ((⟪b, z⟫_ℝ : ℝ) : EReal) +
      ((κ * ∑ i : Fin n, max 0 (|(-ContinuousLinearMap.adjoint A z) i| - 1) : ℝ) : EReal) = _
  simp_rw [hneg_abs]
  simp only [← EReal.coe_add]

end L1InequalityExample

end Papers.arxiv_2203_00252

end

end
