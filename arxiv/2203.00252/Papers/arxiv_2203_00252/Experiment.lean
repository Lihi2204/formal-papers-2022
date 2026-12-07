module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Jiang, Lieven Vandenberghe, "Bregman
   three-operator splitting methods", arXiv:2203.00252 (v4), https://arxiv.org/abs/2203.00252,
   DOI: https://doi.org/10.1007/s10957-022-02125-9. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00252.BregmanProx
public import Papers.arxiv_2203_00252.CondatVuModel
public import Papers.arxiv_2203_00252.Norms
public import PaperLib.Analysis.Convex.SemiconvexSmooth
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Convex.FenchelRockafellar
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Numerical Experiment Setup, Dual Norms, and Lipschitz Constants (Section 8)

Formalizes the mathematical problem setup, operator norms, and smoothness constants of Section 8 of
Xin Jiang and Lieven Vandenberghe, *"Bregman three-operator splitting methods"*
(`arXiv:2203.00252`), proved under standard Lean axioms:

* Experiment potentials `expF`, `expG`, and `expH` `(e-exp-prob)` on `Convex.simplexHyperplane`
  and `EuclideanSpace.l1Norm`, together with `InGamma0` regularity, the exact Fenchel conjugate of
  the `ℓ₁` penalty via `‖WithLp.ofLp ·‖`, and the gradient and convexity of `expH`.
* Dual norm pair `IsDualNormPair EuclideanSpace.l1Norm (fun x ↦ ‖WithLp.ofLp x‖)` on
  `EuclideanSpace ℝ (Fin n)`.
* First-order difference matrix `diffMatrix` `(e-diff-mat)` and operator `diffOp`, general
  `(1, 2)`-operator norm column formula, exact equality `‖diffOp n‖_{1,2} = √2` for `3 ≤ n`,
  boundary counterexample `‖diffOp 2‖_{1,2} = 1 ≠ √2` at `n = 2`, and spectral bound
  `‖diffOp n‖ ≤ 2`.
* Lipschitz / relative smoothness constants `entryMaxGram` (`L₁`) and `spectralSq` (`L₂`) for
  `expH`, the Gram inequality `L₁ ≤ L₂` (`entryMaxGram_le_spectralSq`), and the `(e-setup)`
  Condat–Vũ vs. Bregman PD3O stepsize comparison
  (`condatVuStepCond_vs_bregmanPD3OStepCond_expSetup`).
-/

public section

noncomputable section

open Filter Set Topology Matrix
open TauCeti (IsDualNormPair fenchelConjugate)
open VariationalAnalysis (InGamma0 charIndicator halfNormSq)
open scoped InnerProductSpace

namespace Papers.arxiv_2203_00252

section SimplexAndNorms

private lemma convex_simplexHyperplane (n : ℕ) : Convex ℝ (Convex.simplexHyperplane (Fin n)) := by
  intro x hx y hy a b _ _ hab
  rw [Convex.mem_simplexHyperplane_iff] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx, hy, mul_one, hab]

private lemma isClosed_simplexHyperplane (n : ℕ) :
    IsClosed (Convex.simplexHyperplane (Fin n)) := by
  have heq : Convex.simplexHyperplane (Fin n) =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n, (EuclideanSpace.proj i) x) ⁻¹' {1} := by
    ext x; simp [Convex.mem_simplexHyperplane_iff]
  rw [heq]
  exact isClosed_singleton.preimage (by fun_prop)

private lemma simplexHyperplane_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (Convex.simplexHyperplane (Fin n)).Nonempty := by
  let : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  exact ⟨Convex.simplexBarycenter (Fin n),
    Convex.probSimplex_subset_simplexHyperplane (Fin n) Convex.simplexBarycenter_mem_probSimplex⟩

/-- The pair `(EuclideanSpace.l1Norm, ‖WithLp.ofLp ·‖)` is a dual-norm pair on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isDualNormPair_l1_linf (n : ℕ) :
    IsDualNormPair (EuclideanSpace.l1Norm (ι := Fin n))
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.ofLp x‖) := by
  refine IsDualNormPair.of_exists_dual_eq EuclideanSpace.l1Norm_nonneg
    (fun v ↦ norm_nonneg (WithLp.ofLp v)) EuclideanSpace.l1Norm_smul
    (fun c v ↦ by simpa [WithLp.ofLp_smul] using norm_smul c (WithLp.ofLp v))
    (fun x v ↦ ?_) (fun x ↦ ?_) (fun v ↦ ?_)
  · rw [PiLp.inner_apply]
    calc ∑ i : Fin n, ⟪x i, v i⟫_ℝ
        ≤ ∑ i : Fin n, |v i * x i| :=
          Finset.sum_le_sum fun i _ ↦ (le_abs_self (v i * x i)).trans_eq' rfl
      _ = ∑ i : Fin n, |x i| * |v i| := Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm]
      _ ≤ ∑ i : Fin n, |x i| * ‖WithLp.ofLp v‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (EuclideanSpace.abs_apply_le_pi_norm v i) (abs_nonneg _)
      _ = EuclideanSpace.l1Norm x * ‖WithLp.ofLp v‖ := by
          rw [← Finset.sum_mul, EuclideanSpace.l1Norm_def]
  · refine ⟨WithLp.toLp 2 (fun i : Fin n ↦ if 0 ≤ x i then (1 : ℝ) else -1), ?_, ?_⟩
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      change |(if 0 ≤ x i then (1 : ℝ) else -1)| ≤ 1
      split_ifs <;> norm_num
    · rw [PiLp.inner_apply, EuclideanSpace.l1Norm_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (if 0 ≤ x i then (1 : ℝ) else -1) * x i = |x i|
      split_ifs with hi
      · rw [one_mul, abs_of_nonneg hi]
      · rw [neg_one_mul, abs_of_neg (not_le.1 hi)]
  · by_cases hv : Nonempty (Fin n)
    · obtain ⟨i₀, hi₀⟩ := EuclideanSpace.exists_abs_eq_pi_norm v
      let s : ℝ := if 0 ≤ v i₀ then 1 else -1
      refine ⟨EuclideanSpace.single i₀ s, ?_, ?_⟩
      · rw [EuclideanSpace.l1Norm_single]; dsimp [s]; split_ifs <;> norm_num
      · rw [PiLp.inner_apply, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (by simp)]
        change v i₀ * (EuclideanSpace.single i₀ s) i₀ = ‖WithLp.ofLp v‖
        rw [show (EuclideanSpace.single i₀ s) i₀ = s by simp, mul_comm, ← hi₀]
        dsimp [s]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
    · have hempty : IsEmpty (Fin n) := not_nonempty_iff.mp hv
      have hv0 : v = 0 := Subsingleton.elim v 0
      exact ⟨0, by simp, by simp [hv0]⟩

/-- Symmetric dual-norm pair `(‖WithLp.ofLp ·‖, EuclideanSpace.l1Norm)` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isDualNormPair_linf_l1 (n : ℕ) :
    IsDualNormPair (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖WithLp.ofLp x‖)
      (EuclideanSpace.l1Norm (ι := Fin n)) :=
  (isDualNormPair_l1_linf n).symm

end SimplexAndNorms

section ExperimentPotentials

/-- Indicator function `δ_H` of `Convex.simplexHyperplane (Fin n)`. -/
def expF (n : ℕ) : EuclideanSpace ℝ (Fin n) → EReal :=
  charIndicator (Convex.simplexHyperplane (Fin n))

theorem expF_def (n : ℕ) : expF n = charIndicator (Convex.simplexHyperplane (Fin n)) := (rfl)

@[simp, grind =] theorem expF_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    expF n x = charIndicator (Convex.simplexHyperplane (Fin n)) x := (rfl)

theorem effDom_expF (n : ℕ) : effDom (expF n) = Convex.simplexHyperplane (Fin n) := by
  ext x; simp [effDom_def, expF_apply, VariationalAnalysis.charIndicator_eq_top_iff]

theorem expF_ne_bot (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : expF n x ≠ ⊥ :=
  VariationalAnalysis.charIndicator_ne_bot _ _

theorem inGamma0_expF {n : ℕ} (hn : 1 ≤ n) : InGamma0 (expF n) :=
  VariationalAnalysis.inGamma0_charIndicator_iff.2
    ⟨simplexHyperplane_nonempty hn, isClosed_simplexHyperplane n, convex_simplexHyperplane n⟩

/-- Scaled `ℓ₁` penalty `g(y) = λ * EuclideanSpace.l1Norm y` on `EuclideanSpace ℝ (Fin k)`. -/
def expG (k : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) : EReal :=
  ((lam * EuclideanSpace.l1Norm y : ℝ) : EReal)

theorem expG_def (k : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    expG k lam y = ((lam * EuclideanSpace.l1Norm y : ℝ) : EReal) := (rfl)

@[simp, grind =] theorem expG_apply (k : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    expG k lam y = ((lam * EuclideanSpace.l1Norm y : ℝ) : EReal) := (rfl)

theorem expG_ne_bot (k : ℕ) (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) : expG k lam y ≠ ⊥ :=
  EReal.coe_ne_bot _

theorem inGamma0_expG (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : InGamma0 (expG k lam) := by
  have hconv_on : ConvexOn ℝ univ (fun y : EuclideanSpace ℝ (Fin k) ↦
      lam * EuclideanSpace.l1Norm y) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul, EuclideanSpace.l1Norm_def, PiLp.add_apply, PiLp.smul_apply]
    have htri : ∀ i : Fin k, |a * x i + b * y i| ≤ a * |x i| + b * |y i| := fun i ↦
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    calc lam * ∑ i : Fin k, |a * x i + b * y i|
        ≤ lam * ∑ i : Fin k, (a * |x i| + b * |y i|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ htri i) hlam
      _ = a * (lam * ∑ i : Fin k, |x i|) + b * (lam * ∑ i : Fin k, |y i|) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin k) ↦ lam * EuclideanSpace.l1Norm y) :=
    continuous_const.mul EuclideanSpace.continuous_l1Norm
  refine ⟨⟨expG_ne_bot k lam, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous, ?_⟩
  have hepi := hconv_on.convex_epigraph
  convert hepi using 1
  ext ⟨y, r⟩
  simp only [expG_apply, mem_ofPred_eq, mem_univ, true_and, EReal.coe_le_coe_iff]

/-- Exact Fenchel conjugate of the scaled `ℓ₁` norm: indicator of the `ℓ∞` ball of radius `λ`. -/
theorem fenchelConjugate_expG (k : ℕ) (lam : ℝ) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin k))) (expG k lam) =
      charIndicator {z : EuclideanSpace ℝ (Fin k) | ∀ i : Fin k, |z i| ≤ lam} := by
  ext z
  by_cases hz : ∀ i : Fin k, |z i| ≤ lam
  · rw [VariationalAnalysis.charIndicator_of_mem hz]
    refine le_antisymm (TauCeti.fenchelConjugate_le (innerₗ _) fun y ↦ ?_) ?_
    · rw [innerₗ_apply_apply, expG_apply, ← EReal.coe_sub, ← EReal.coe_zero,
        EReal.coe_le_coe_iff, real_inner_comm, PiLp.inner_apply, EuclideanSpace.l1Norm_def,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      change y i * z i - lam * |y i| ≤ 0
      have h1 : y i * z i ≤ |y i| * |z i| := (le_abs_self _).trans_eq (abs_mul (y i) (z i))
      have h2 : |y i| * |z i| ≤ lam * |y i| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hz i) (abs_nonneg _)
      linarith
    · simpa [expG_apply] using TauCeti.sub_le_fenchelConjugate (innerₗ _) (expG k lam) 0 z
  · rw [VariationalAnalysis.charIndicator_of_notMem hz, eq_top_iff, TauCeti.fenchelConjugate_apply]
    push Not at hz
    obtain ⟨i₀, hi₀⟩ := hz
    refine le_of_forall_lt fun b hb ↦ ?_
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact absurd hb (not_lt_of_ge le_top)
    have hb_ge : ∃ M : ℝ, b ≤ (M : EReal) := by
      cases b with
      | bot => exact ⟨0, bot_le⟩
      | top => exact absurd rfl hb_top
      | coe r => exact ⟨r, le_rfl⟩
    obtain ⟨M, hMb⟩ := hb_ge
    let s : ℝ := if 0 ≤ z i₀ then 1 else -1
    have hs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hsz : s * z i₀ = |z i₀| := by
      dsimp [s]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
    have hdiff : 0 < |z i₀| - lam := sub_pos.2 hi₀
    let t : ℝ := (max 0 M + 1) / (|z i₀| - lam)
    have ht : 0 < t := by positivity
    let y : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ (t * s)
    have hinner : innerₗ (EuclideanSpace ℝ (Fin k)) y z = t * |z i₀| := by
      rw [innerₗ_apply_apply, real_inner_comm, PiLp.inner_apply,
        Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [y, hj]) (by simp)]
      change y i₀ * z i₀ = t * |z i₀|
      rw [show y i₀ = t * s by simp [y], mul_assoc, hsz]
    have hl1 : EuclideanSpace.l1Norm y = t := by
      rw [EuclideanSpace.l1Norm_single, abs_mul, hs, mul_one, abs_of_pos ht]
    have hlt_M : (M : EReal) < (innerₗ (EuclideanSpace ℝ (Fin k)) y z : EReal) - expG k lam y := by
      rw [expG_apply, hinner, hl1, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      have hprod : t * (|z i₀| - lam) = max 0 M + 1 := div_mul_cancel₀ _ hdiff.ne'
      linarith [le_max_right 0 M]
    exact lt_of_le_of_lt hMb (lt_of_lt_of_le hlt_M
      (le_iSup (fun x : EuclideanSpace ℝ (Fin k) ↦
        (innerₗ (EuclideanSpace ℝ (Fin k)) x z : EReal) - expG k lam x) y))

/-- Conjugate of `expG k lam` expressed via `‖WithLp.ofLp ·‖`. -/
theorem fenchelConjugate_expG_eq_linf (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin k))) (expG k lam) =
      charIndicator {z : EuclideanSpace ℝ (Fin k) | ‖WithLp.ofLp z‖ ≤ lam} := by
  rw [fenchelConjugate_expG k lam]
  congr 1; ext z
  simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := WithLp.ofLp z) hlam).symm

/-- Smooth least-squares objective `h(x) = (1 / 2) * ‖C x - b‖²`. -/
def expH {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖C x - b‖ ^ 2

theorem expH_def {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    expH C b x = (1 / 2 : ℝ) * ‖C x - b‖ ^ 2 := (rfl)

@[simp, grind =] theorem expH_apply {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    expH C b x = (1 / 2 : ℝ) * ‖C x - b‖ ^ 2 := (rfl)

theorem hasGradientAt_expH {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (expH C b) (ContinuousLinearMap.adjoint C (C u - b)) u := by
  have hf1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin m) ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
      (innerSL ℝ (C u - b)) (C u - b) := by
    convert hasFDerivAt_half_norm_sq (C u - b) using 1
  have hf2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ C z - b) C u := by
    simpa using (C.hasFDerivAt (x := u)).sub_const b
  have hcomp := hf1.comp u hf2
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp [innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left]

theorem differentiableAt_expH {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (expH C b) x :=
  (hasGradientAt_expH C b x).differentiableAt

theorem differentiable_expH {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    Differentiable ℝ (expH C b) := fun x ↦ differentiableAt_expH C b x

@[simp] theorem gradient_expH {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    gradient (expH C b) x = ContinuousLinearMap.adjoint C (C x - b) :=
  (hasGradientAt_expH C b x).gradient

/-- Exact Bregman divergence formula for the quadratic objective `expH C b`. -/
theorem expH_bregman_eq {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x y : EuclideanSpace ℝ (Fin n)) :
    expH C b x - expH C b y - ⟪gradient (expH C b) y, x - y⟫_ℝ =
      (1 / 2 : ℝ) * ‖C (x - y)‖ ^ 2 := by
  rw [expH_apply, expH_apply, gradient_expH, ContinuousLinearMap.adjoint_inner_left, map_sub]
  have hsub : (C x - b) - (C y - b) = C x - C y := by abel
  have hid := norm_sub_sq_real (C x - b) (C y - b)
  rw [hsub] at hid
  have hinner : ⟪C y - b, C x - C y⟫_ℝ = ⟪C x - b, C y - b⟫_ℝ - ‖C y - b‖ ^ 2 := by
    rw [← hsub, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (C y - b) (C x - b)]
  linarith

theorem convexOn_expH {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ univ (expH C b) := by
  rw [convexOn_univ_iff_bregmanDivergence_nonneg (differentiable_expH C b)]
  intro x y
  rw [(differentiableAt_expH C b y).hasGradientAt.hasFDerivAt.bregmanDivergence_eq,
    InnerProductSpace.toDual_apply_apply, expH_bregman_eq]
  positivity

end ExperimentPotentials

section DiffMatrixAndOpNorm

/-- First-order finite-difference matrix `A ∈ ℝ^{(n-1) × n}` with entries `-1` on the main
diagonal and `+1` on the first superdiagonal. -/
def diffMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j.1 = i.1 then (-1 : ℝ) else if j.1 = i.1 + 1 then 1 else 0

theorem diffMatrix_apply (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    diffMatrix n i j = if j.1 = i.1 then (-1 : ℝ) else if j.1 = i.1 + 1 then 1 else 0 := (rfl)

/-- Continuous linear finite-difference operator `A : ℝ^n →L[ℝ] ℝ^{n-1}`. -/
def diffOp (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n - 1)) :=
  (Matrix.toEuclideanLin (diffMatrix n)).toContinuousLinearMap

theorem diffOp_def (n : ℕ) :
    diffOp n = (Matrix.toEuclideanLin (diffMatrix n)).toContinuousLinearMap := (rfl)

@[simp, grind =] theorem diffOp_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    diffOp n x i = x ⟨i.1 + 1, by omega⟩ - x ⟨i.1, by omega⟩ := by
  rw [diffOp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.toLp_apply]
  simp only [Matrix.mulVec, dotProduct, diffMatrix_apply]
  let j₀ : Fin n := ⟨i.1, by omega⟩
  let j₁ : Fin n := ⟨i.1 + 1, by omega⟩
  have hne : j₀ ≠ j₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, j₁] at hv; omega
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase (Finset.univ.erase j₀) _
      (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j₁⟩)]
  have h0 : (if j₀.1 = i.1 then (-1 : ℝ) else if j₀.1 = i.1 + 1 then 1 else 0) * x j₀ =
      -x j₀ := by simp [j₀]
  have h1 : (if j₁.1 = i.1 then (-1 : ℝ) else if j₁.1 = i.1 + 1 then 1 else 0) * x j₁ =
      x j₁ := by simp [j₁]
  have hrest : ∑ j ∈ (Finset.univ.erase j₀).erase j₁,
      (if j.1 = i.1 then (-1 : ℝ) else if j.1 = i.1 + 1 then 1 else 0) * x j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ j₁ := (Finset.mem_erase.1 hj).1
    have hj0 : j ≠ j₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
    simp [show j.1 ≠ i.1 from fun h ↦ hj0 (Fin.ext h),
      show j.1 ≠ i.1 + 1 from fun h ↦ hj1 (Fin.ext h)]
  change _ = x j₁ - x j₀
  rw [h0, h1, hrest]; ring

private lemma euclideanSpace_eq_sum_single {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    u = ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  have hsum_apply : ∀ (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin n)),
      (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := fun s f ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  rw [hsum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
  simp

/-- General `(1, 2)`-operator norm column formula:
`dualPairOpNorm EuclideanSpace.l1Norm norm M` equals the supremum of the Euclidean norms of the
columns `M (EuclideanSpace.single j 1)`. -/
theorem dualPairOpNorm_l1_norm_eq_sSup_col {n k : ℕ}
    (M : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    dualPairOpNorm EuclideanSpace.l1Norm norm M =
      sSup (Set.range fun j : Fin n ↦ ‖M (EuclideanSpace.single j 1)‖) := by
  set S : Set ℝ := Set.range fun j : Fin n ↦ ‖M (EuclideanSpace.single j 1)‖
  have hS_bdd : BddAbove S := (Set.finite_range _).bddAbove
  have hS_nn : 0 ≤ sSup S := by
    by_cases hne : S.Nonempty
    · obtain ⟨_, ⟨j, rfl⟩⟩ := hne; exact (norm_nonneg _).trans (le_csSup hS_bdd ⟨j, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
  have hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ u : EuclideanSpace ℝ (Fin n),
      ∀ v : EuclideanSpace ℝ (Fin k), ⟪v, M u⟫_ℝ ≤ K * ‖v‖ * EuclideanSpace.l1Norm u :=
    dualPairOpNorm_bounded (isDualNormPair_l1_linf n) TauCeti.isDualNormPair_norm M
  refine le_antisymm ?_ ?_
  · refine dualPairOpNorm_le hS_nn fun u v ↦ ?_
    have hMu : ‖M u‖ ≤ sSup S * EuclideanSpace.l1Norm u := by
      have hrep : M u = ∑ j : Fin n, u j • M (EuclideanSpace.single j 1) := by
        conv_lhs => rw [euclideanSpace_eq_sum_single u]
        simp [map_sum, map_smul]
      rw [hrep]
      calc ‖∑ j : Fin n, u j • M (EuclideanSpace.single j 1)‖
          ≤ ∑ j : Fin n, ‖u j • M (EuclideanSpace.single j 1)‖ := norm_sum_le _ _
        _ = ∑ j : Fin n, |u j| * ‖M (EuclideanSpace.single j 1)‖ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ ∑ j : Fin n, |u j| * sSup S := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (le_csSup hS_bdd ⟨j, rfl⟩) (abs_nonneg _)
        _ = sSup S * EuclideanSpace.l1Norm u := by
            rw [← Finset.sum_mul, EuclideanSpace.l1Norm_def, mul_comm]
    calc ⟪v, M u⟫_ℝ ≤ ‖v‖ * ‖M u‖ := real_inner_le_norm v (M u)
      _ ≤ ‖v‖ * (sSup S * EuclideanSpace.l1Norm u) := mul_le_mul_of_nonneg_left hMu (norm_nonneg v)
      _ = sSup S * ‖v‖ * EuclideanSpace.l1Norm u := by ring
  · by_cases hne : S.Nonempty
    · refine csSup_le hne ?_; rintro _ ⟨j, rfl⟩
      have hj := dualNorm_apply_le_dualPairOpNorm EuclideanSpace.l1Norm_nonneg
        TauCeti.isDualNormPair_norm hbdd (EuclideanSpace.single j 1)
      rwa [EuclideanSpace.l1Norm_single, abs_one, mul_one] at hj
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]; exact dualPairOpNorm_nonneg _ _ _

/-- Euclidean norm of the `j`-th column of a matrix-induced operator equals `√(∑ i, (A i j)^2)`. -/
theorem norm_matrixOp_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap (EuclideanSpace.single j 1)‖ =
      Real.sqrt (∑ i : Fin m, (A i j) ^ 2) := by
  rw [norm_eq_sqrt_real_inner, PiLp.inner_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hval : ((Matrix.toEuclideanLin A).toContinuousLinearMap (EuclideanSpace.single j 1)) i =
      A i j := by
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
  rw [hval, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma diffOp_single_norm_sq {n : ℕ} (j : Fin n) :
    ‖diffOp n (EuclideanSpace.single j 1)‖ ^ 2 = ∑ i : Fin (n - 1), (diffMatrix n i j) ^ 2 := by
  rw [diffOp_def, norm_matrixOp_single, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma norm_diffOp_col_interior {n : ℕ} (hn : 3 ≤ n) {j : Fin n} (hj1 : 1 ≤ j.1)
    (hj2 : j.1 ≤ n - 2) :
    ‖diffOp n (EuclideanSpace.single j 1)‖ = Real.sqrt 2 := by
  have hsq : ‖diffOp n (EuclideanSpace.single j 1)‖ ^ 2 = 2 := by
    rw [diffOp_single_norm_sq]
    let i₀ : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
    let i₁ : Fin (n - 1) := ⟨j.1, by omega⟩
    have hne : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i₁⟩)]
    have ht0 : (diffMatrix n i₀ j) ^ 2 = 1 := by
      have h1 : j.1 = i₀.1 + 1 := by dsimp [i₀]; omega
      simp [diffMatrix_apply, h1]
    have ht1 : (diffMatrix n i₁ j) ^ 2 = 1 := by
      have h0 : j.1 = i₁.1 := by dsimp [i₁]
      simp [diffMatrix_apply, h0]
    have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, (diffMatrix n i j) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : i ≠ i₁ := (Finset.mem_erase.1 hi).1
      have hi0 : i ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      simp [diffMatrix_apply, show j.1 ≠ i.1 from fun h ↦ hi1 (Fin.ext h.symm),
        show j.1 ≠ i.1 + 1 from fun h ↦ hi0 (Fin.ext (by dsimp [i₀]; omega))]
    rw [ht0, ht1, hrest]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma norm_diffOp_col_le_sqrt_two {n : ℕ} (j : Fin n) :
    ‖diffOp n (EuclideanSpace.single j 1)‖ ≤ Real.sqrt 2 := by
  have hsq : ‖diffOp n (EuclideanSpace.single j 1)‖ ^ 2 ≤ 2 := by
    rw [diffOp_single_norm_sq]
    have hle : ∀ i : Fin (n - 1), (diffMatrix n i j) ^ 2 ≤
        (if j.1 = i.1 then (1 : ℝ) else 0) + (if j.1 = i.1 + 1 then (1 : ℝ) else 0) := by
      intro i; rw [diffMatrix_apply]; split_ifs <;> norm_num
    have hsum_le := (Finset.sum_le_sum fun i _ ↦ hle i).trans_eq
      (Finset.sum_add_distrib (s := Finset.univ))
    have hs1 : ∑ i : Fin (n - 1), (if j.1 = i.1 then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h : j.1 < n - 1
      · let i₁ : Fin (n - 1) := ⟨j.1, h⟩
        rw [Finset.sum_eq_single i₁ (fun i _ hi ↦ by simp [show j.1 ≠ i.1 from
          fun he ↦ hi (Fin.ext he.symm)]) (by simp)]
        split_ifs <;> norm_num
      · exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [show j.1 ≠ i.1 from fun he ↦ h (by omega)]).le.trans zero_le_one
    have hs2 : ∑ i : Fin (n - 1), (if j.1 = i.1 + 1 then (1 : ℝ) else 0) ≤ 1 := by
      by_cases h : 1 ≤ j.1 ∧ j.1 ≤ n - 1
      · let i₀ : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [show j.1 ≠ i.1 + 1 from
          fun he ↦ hi (Fin.ext (by simp [i₀]; omega))]) (by simp)]
        split_ifs <;> norm_num
      · exact (Finset.sum_eq_zero fun i _ ↦ by
          simp [show j.1 ≠ i.1 + 1 from fun he ↦ h ⟨by omega, by omega⟩]).le.trans zero_le_one
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- For `3 ≤ n`, the `(1, 2)`-operator norm of `diffOp n` is exactly `√2`. -/
theorem dualPairOpNorm_l1_norm_diffOp {n : ℕ} (hn : 3 ≤ n) :
    dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n) = Real.sqrt 2 := by
  rw [dualPairOpNorm_l1_norm_eq_sSup_col]
  let j₁ : Fin n := ⟨1, by omega⟩
  have hmem : Real.sqrt 2 ∈ Set.range (fun j : Fin n ↦ ‖diffOp n (EuclideanSpace.single j 1)‖) :=
    ⟨j₁, norm_diffOp_col_interior hn (by simp [j₁]) (by simp [j₁]; omega)⟩
  refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup (Set.finite_range _).bddAbove hmem)
  rintro _ ⟨j, rfl⟩
  exact norm_diffOp_col_le_sqrt_two j

/-- Boundary counterexample at `n = 2`: `‖diffOp 2‖_{1,2} = 1 ≠ √2`. -/
theorem dualPairOpNorm_l1_norm_diffOp_two :
    dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp 2) = 1 ∧
      dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp 2) ≠ Real.sqrt 2 := by
  have heq : dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp 2) = 1 := by
    rw [dualPairOpNorm_l1_norm_eq_sSup_col]
    have hcol : ∀ j : Fin 2, ‖diffOp 2 (EuclideanSpace.single j 1)‖ = 1 := fun j ↦ by
      have hsq : ‖diffOp 2 (EuclideanSpace.single j 1)‖ ^ 2 = 1 := by
        rw [diffOp_single_norm_sq]; fin_cases j <;> simp [diffMatrix_apply]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
    have hmem : (1 : ℝ) ∈ Set.range (fun j : Fin 2 ↦ ‖diffOp 2 (EuclideanSpace.single j 1)‖) :=
      ⟨0, hcol 0⟩
    refine le_antisymm (csSup_le ⟨_, hmem⟩ ?_) (le_csSup (Set.finite_range _).bddAbove hmem)
    rintro _ ⟨j, rfl⟩; exact (hcol j).le
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq] at h
  have hsq := congrArg (· ^ 2) h
  norm_num at hsq

/-- Spectral norm upper bound `‖diffOp n‖ ≤ 2` for all `n : ℕ`. -/
theorem norm_diffOp_le_two (n : ℕ) : ‖diffOp n‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖diffOp n x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (n - 1), ‖diffOp n x i‖ ^ 2 ≤
        2 * (x ⟨i.1 + 1, by omega⟩) ^ 2 + 2 * (x ⟨i.1, by omega⟩) ^ 2 := fun i ↦ by
      rw [diffOp_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x ⟨i.1 + 1, by omega⟩ + x ⟨i.1, by omega⟩)]
    have hsum_le := (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (Finset.sum_add_distrib (s := Finset.univ))
    have hsub : ∀ (g : Fin (n - 1) → Fin n), Function.Injective g →
        ∑ i : Fin (n - 1), 2 * (x (g i)) ^ 2 ≤ ∑ j : Fin n, 2 * (x j) ^ 2 := fun g hg ↦ by
      rw [← Finset.sum_image (f := fun j : Fin n ↦ 2 * (x j) ^ 2) fun a _ b _ hab ↦ hg hab]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ by positivity
    have hs1 := hsub (fun i ↦ ⟨i.1 + 1, by omega⟩)
      (fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hs0 := hsub (fun i ↦ ⟨i.1, by omega⟩)
      (fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    have hnorm : ∑ j : Fin n, (2 : ℝ) * (x j) ^ 2 = 2 * ‖x‖ ^ 2 := by
      rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
    linarith
  nlinarith [norm_nonneg (diffOp n x), norm_nonneg x]

private lemma diffOp_succ_quad_identity (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    4 * ‖x‖ ^ 2 =
      ‖diffOp (m + 1) x‖ ^ 2 + 2 * (x 0) ^ 2 + 2 * (x (Fin.last m)) ^ 2 +
        ∑ i : Fin m, (x i.succ + x i.castSucc) ^ 2 := by
  have hnorm : ‖x‖ ^ 2 = ∑ j : Fin (m + 1), (x j) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
  have hdiff : ‖diffOp (m + 1) x‖ ^ 2 = ∑ i : Fin m, (x i.succ - x i.castSucc) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diffOp_apply, Real.norm_eq_abs, sq_abs]
    rfl
  have hsucc := Fin.sum_univ_succ (fun j : Fin (m + 1) ↦ (x j) ^ 2)
  have hcast := Fin.sum_univ_castSucc (fun j : Fin (m + 1) ↦ (x j) ^ 2)
  have hpair : ∑ i : Fin m, (x i.succ - x i.castSucc) ^ 2 +
      ∑ i : Fin m, (x i.succ + x i.castSucc) ^ 2 =
      2 * ∑ i : Fin m, (x i.succ) ^ 2 + 2 * ∑ i : Fin m, (x i.castSucc) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hnorm, hdiff]
  linarith

/-- Strict spectral norm inequality `‖diffOp n‖ < 2` for `1 ≤ n`. -/
theorem norm_diffOp_lt_two {n : ℕ} (hn : 1 ≤ n) : ‖diffOp n‖ < 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let S : Set (EuclideanSpace ℝ (Fin (m + 1))) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]
  obtain ⟨x₀, hx₀S, hx₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1).exists_isMaxOn hS_ne
      (continuous_norm.comp (diffOp (m + 1)).continuous).continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hx₀S
  have hop_le : ‖diffOp (m + 1)‖ ≤ ‖diffOp (m + 1) x₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hmem : (‖x‖⁻¹ • x) ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le),
          inv_mul_cancel₀ hxn.ne']
      have hle := hx₀_max hmem
      change ‖diffOp (m + 1) (‖x‖⁻¹ • x)‖ ≤ ‖diffOp (m + 1) x₀‖ at hle
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hxn.le)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hxn.le
      rwa [mul_assoc, mul_comm ‖diffOp (m + 1) x‖, ← mul_assoc, inv_mul_cancel₀ hxn.ne',
        one_mul] at hmul
  have hx₀_le : ‖diffOp (m + 1) x₀‖ ≤ 2 := by
    calc ‖diffOp (m + 1) x₀‖ ≤ ‖diffOp (m + 1)‖ * ‖x₀‖ := (diffOp (m + 1)).le_opNorm x₀
      _ ≤ 2 * 1 := by rw [hx₀_norm]; linarith [norm_diffOp_le_two (m + 1)]
      _ = 2 := mul_one 2
  refine hop_le.trans_lt (lt_of_le_of_ne hx₀_le fun heq ↦ ?_)
  have hid := diffOp_succ_quad_identity m x₀
  rw [hx₀_norm, heq] at hid
  have hsum_nn : 0 ≤ ∑ i : Fin m, (x₀ i.succ + x₀ i.castSucc) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h0_sq : (x₀ 0) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (x₀ (Fin.last m))]
  have hsum_zero : ∑ i : Fin m, (x₀ i.succ + x₀ i.castSucc) ^ 2 = 0 := by
    nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ (Fin.last m))]
  have hstep : ∀ i : Fin m, x₀ i.succ + x₀ i.castSucc = 0 := fun i ↦ by
    have hsq0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).1 hsum_zero i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 hsq0
  have hx₀_zero : ∀ k : ℕ, ∀ hk : k < m + 1, x₀ ⟨k, hk⟩ = 0 := by
    intro k
    induction k with
    | zero => intro _; exact sq_eq_zero_iff.1 (le_antisymm h0_sq (sq_nonneg _))
    | succ k ih =>
      intro hk
      have hs := hstep ⟨k, by omega⟩
      have hcast : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
      have hsucc : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, hk⟩ := rfl
      rw [hcast, hsucc] at hs
      linarith [ih (by omega)]
  have hx₀_eq : x₀ = 0 := by ext j; exact hx₀_zero j.1 j.2
  rw [hx₀_eq, norm_zero] at hx₀_norm
  norm_num at hx₀_norm

private lemma norm_diffOp_ge_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ≤ ‖diffOp n‖ := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ (-1 : ℝ) ^ (i : ℕ)
  have hpow_sq : ∀ k : ℕ, ((-1 : ℝ) ^ k) ^ 2 = 1 := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hv_norm_sq : ‖v‖ ^ 2 = (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin n, ‖v i‖ ^ 2 = 1 := fun i ↦ by
      change ‖(-1 : ℝ) ^ (i : ℕ)‖ ^ 2 = 1
      rw [Real.norm_eq_abs, sq_abs, hpow_sq]
    calc ∑ i : Fin n, ‖v i‖ ^ 2 = ∑ _i : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = (n : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hv_norm : ‖v‖ = Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg v), hv_norm_sq]
  have hAv_norm_sq : ‖diffOp n v‖ ^ 2 = 4 * ((n - 1 : ℕ) : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (n - 1), ‖diffOp n v i‖ ^ 2 = 4 := fun i ↦ by
      rw [diffOp_apply, Real.norm_eq_abs, sq_abs]
      change ((-1 : ℝ) ^ (i.1 + 1) - (-1 : ℝ) ^ i.1) ^ 2 = 4
      have hdiff : (-1 : ℝ) ^ (i.1 + 1) - (-1 : ℝ) ^ i.1 = -2 * (-1 : ℝ) ^ i.1 := by
        rw [pow_succ]; ring
      rw [hdiff, mul_pow, hpow_sq]; norm_num
    calc ∑ i : Fin (n - 1), ‖diffOp n v i‖ ^ 2 = ∑ _i : Fin (n - 1), (4 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = 4 * ((n - 1 : ℕ) : ℝ) := by simp [mul_comm]
  have hAv_norm : ‖diffOp n v‖ = 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), hAv_norm_sq, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hle : 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ ‖diffOp n‖ * Real.sqrt (n : ℝ) := by
    rw [← hAv_norm, ← hv_norm]; exact (diffOp n).le_opNorm v
  rw [Real.sqrt_div (Nat.cast_nonneg _), ← mul_div_assoc, div_le_iff₀ (Real.sqrt_pos.2 hn_pos)]
  exact hle

/-- Asymptotic tightness of the spectral norm bound `‖diffOp n‖ ≤ 2`:
`‖diffOp n‖ → 2` as `n → ∞`. -/
theorem tendsto_norm_diffOp_atTop :
    Filter.Tendsto (fun n ↦ ‖diffOp n‖) Filter.atTop (nhds 2) := by
  have hratio : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hinv
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hn_pos.ne', one_div]
  have hlo : Tendsto (fun n : ℕ ↦ 2 * Real.sqrt (((n - 1 : ℕ) : ℝ) / (n : ℝ))) atTop (𝓝 2) := by
    simpa using (Real.continuous_sqrt.tendsto 1 |>.comp hratio).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact norm_diffOp_ge_two_sqrt hn
  · exact Filter.Eventually.of_forall norm_diffOp_le_two

end DiffMatrixAndOpNorm

section SmoothnessConstants

/-- Entrywise maximum magnitude `max_{i,j} |(Cᵀ C)_{i,j}|` of the Gram matrix `Cᵀ C`. -/
def entryMaxGram {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup (insert 0 ((fun p : Fin n × Fin n ↦ |(Cᵀ * C) p.1 p.2|) '' univ))

theorem entryMaxGram_def {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    entryMaxGram C =
      sSup (insert 0 ((fun p : Fin n × Fin n ↦ |(Cᵀ * C) p.1 p.2|) '' univ)) := (rfl)

private lemma entryMaxGram_bddAbove {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove (insert 0 ((fun p : Fin n × Fin n ↦ |(Cᵀ * C) p.1 p.2|) '' univ)) :=
  ((Set.finite_univ.image _).insert 0).bddAbove

theorem entryMaxGram_nonneg {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ entryMaxGram C :=
  le_csSup (entryMaxGram_bddAbove C) (mem_insert _ _)

theorem abs_transpose_mul_self_le_entryMaxGram {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (i j : Fin n) : |(Cᵀ * C) i j| ≤ entryMaxGram C :=
  le_csSup (entryMaxGram_bddAbove C) (mem_insert_of_mem _ ⟨(i, j), mem_univ _, rfl⟩)

/-- Squared spectral norm `‖C‖²` of a bounded linear operator `C`. -/
def spectralSq {n m : ℕ} (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) : ℝ :=
  ‖C‖ ^ 2

theorem spectralSq_def {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    spectralSq C = ‖C‖ ^ 2 := (rfl)

@[simp, grind =] theorem spectralSq_apply {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    spectralSq C = ‖C‖ ^ 2 := (rfl)

theorem spectralSq_nonneg {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    0 ≤ spectralSq C := sq_nonneg _

/-- Quadratic `ℓ₂` upper bound for `expH C b` with constant `L₂ = ‖C‖²`. -/
theorem expH_l2_quad_upper {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b x y : _) :
    expH C b x - expH C b y - ⟪gradient (expH C b) y, x - y⟫_ℝ ≤
      (spectralSq C / 2) * ‖x - y‖ ^ 2 := by
  rw [expH_bregman_eq, spectralSq_apply]
  have h1 : ‖C (x - y)‖ ^ 2 ≤ (‖C‖ * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm (x - y)) 2
  rw [mul_pow] at h1
  linarith

/-- Global relative smoothness of `expH C b` with respect to `halfNormSq` and `L₂ = ‖C‖²`. -/
theorem expH_isRelativelySmooth_halfNormSq {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    IsRelativelySmooth halfNormSq univ (expH C b) (spectralSq C) := by
  rw [isRelativelySmooth_iff]
  refine ⟨subset_univ _, fun x _ x' _ ↦ ?_⟩
  rw [bregmanDist_halfNormSq]
  linarith [expH_l2_quad_upper C b x x']

/-- Entrywise Gram upper bound `‖C u‖² ≤ entryMaxGram C * (EuclideanSpace.l1Norm u)²`. -/
theorem norm_matrixOp_sq_le_entryMaxGram_mul_l1Sq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n)) :
    ‖(Matrix.toEuclideanLin C).toContinuousLinearMap u‖ ^ 2 ≤
      entryMaxGram C * (EuclideanSpace.l1Norm u) ^ 2 := by
  let Cop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin C).toContinuousLinearMap
  have hinner : ‖Cop u‖ ^ 2 = ⟪u, Matrix.toEuclideanLin (Cᵀ * C) u⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪Matrix.toEuclideanLin C u, Cop u⟫_ℝ =
        ⟪u, (Matrix.toEuclideanLin C).adjoint (Cop u)⟫_ℝ :=
      (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin C) u (Cop u)).symm
    have h2 : (Matrix.toEuclideanLin C).adjoint = Matrix.toEuclideanLin Cᵀ := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
        Matrix.conjTranspose_eq_transpose_of_trivial]
    change ⟪Matrix.toEuclideanLin C u, Cop u⟫_ℝ = _
    rw [h1, h2]
    congr 1
    simp only [Cop, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_mul_same,
      LinearMap.comp_apply]
  rw [hinner, PiLp.inner_apply]
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct]
  calc ∑ i : Fin n, ⟪u i, ∑ j : Fin n, (Cᵀ * C) i j * u j⟫_ℝ
      = ∑ i : Fin n, ∑ j : Fin n, ((Cᵀ * C) i j * u j) * u i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (∑ j : Fin n, (Cᵀ * C) i j * u j) * u i = _
        rw [Finset.sum_mul]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |((Cᵀ * C) i j * u j) * u i| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ = ∑ i : Fin n, ∑ j : Fin n, |(Cᵀ * C) i j| * (|u j| * |u i|) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [abs_mul, abs_mul, mul_assoc]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, entryMaxGram C * (|u j| * |u i|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (abs_transpose_mul_self_le_entryMaxGram C i j)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = entryMaxGram C * (EuclideanSpace.l1Norm u) ^ 2 := by
        simp only [EuclideanSpace.l1Norm_def, sq, Finset.sum_mul, Finset.mul_sum]

/-- Quadratic `ℓ₁` upper bound for `expH` induced by `C : Matrix (Fin m) (Fin n) ℝ` with
constant `L₁ = entryMaxGram C`. -/
theorem expH_l1_quad_upper {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x y : EuclideanSpace ℝ (Fin n)) :
    expH (Matrix.toEuclideanLin C).toContinuousLinearMap b x -
        expH (Matrix.toEuclideanLin C).toContinuousLinearMap b y -
        ⟪gradient (expH (Matrix.toEuclideanLin C).toContinuousLinearMap b) y, x - y⟫_ℝ ≤
      (entryMaxGram C / 2) * (EuclideanSpace.l1Norm (x - y)) ^ 2 := by
  rw [expH_bregman_eq]
  have h := norm_matrixOp_sq_le_entryMaxGram_mul_l1Sq C (x - y)
  linarith

private lemma adjoint_comp_matrixOp {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanLin C).toContinuousLinearMap ∘L
      (Matrix.toEuclideanLin C).toContinuousLinearMap =
    (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℝ fun v ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have h1 : ⟪Matrix.toEuclideanLin C v, Matrix.toEuclideanLin C u⟫_ℝ =
      ⟪v, (Matrix.toEuclideanLin C).adjoint (Matrix.toEuclideanLin C u)⟫_ℝ :=
    (LinearMap.adjoint_inner_right (Matrix.toEuclideanLin C) v (Matrix.toEuclideanLin C u)).symm
  have h2 : (Matrix.toEuclideanLin C).adjoint = Matrix.toEuclideanLin Cᵀ := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  change ⟪Matrix.toEuclideanLin C v, Matrix.toEuclideanLin C u⟫_ℝ = _
  rw [h1, h2]

/-- Exact `(ℓ₁, ℓ_∞)` operator norm of the Gram operator `Cᵀ C` equals `entryMaxGram C`. -/
theorem dualPairOpNorm_l1_l1_gram {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    dualPairOpNorm EuclideanSpace.l1Norm EuclideanSpace.l1Norm
      (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap = entryMaxGram C := by
  let G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ u v : EuclideanSpace ℝ (Fin n),
      ⟪v, G u⟫_ℝ ≤ M * EuclideanSpace.l1Norm v * EuclideanSpace.l1Norm u :=
    dualPairOpNorm_bounded (isDualNormPair_l1_linf n) (isDualNormPair_l1_linf n) G
  refine le_antisymm ?_ ?_
  · refine dualPairOpNorm_le (entryMaxGram_nonneg C) fun u v ↦ ?_
    rw [PiLp.inner_apply]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.toLp_apply,
      Matrix.mulVec, dotProduct]
    calc ∑ i : Fin n, ⟪v i, ∑ j : Fin n, (Cᵀ * C) i j * u j⟫_ℝ
        = ∑ i : Fin n, ∑ j : Fin n, ((Cᵀ * C) i j * u j) * v i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (∑ j : Fin n, (Cᵀ * C) i j * u j) * v i = _
          rw [Finset.sum_mul]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |((Cᵀ * C) i j * u j) * v i| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
      _ = ∑ i : Fin n, ∑ j : Fin n, |(Cᵀ * C) i j| * (|u j| * |v i|) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, entryMaxGram C * (|u j| * |v i|) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (abs_transpose_mul_self_le_entryMaxGram C i j)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = entryMaxGram C * EuclideanSpace.l1Norm v * EuclideanSpace.l1Norm u := by
          simp only [EuclideanSpace.l1Norm_def, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · rw [entryMaxGram_def]
    refine csSup_le (insert_nonempty _ _) ?_
    rintro r (rfl | ⟨⟨i, j⟩, _, rfl⟩)
    · exact dualPairOpNorm_nonneg _ _ _
    · have hu := dualNorm_apply_le_dualPairOpNorm EuclideanSpace.l1Norm_nonneg
        (isDualNormPair_l1_linf n) hbdd (EuclideanSpace.single j (1 : ℝ))
      rw [EuclideanSpace.l1Norm_single, abs_one, mul_one] at hu
      have hent : G (EuclideanSpace.single j (1 : ℝ)) i = (Cᵀ * C) i j := by
        simp only [G, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.toLp_apply,
          Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
      exact (hent ▸
        EuclideanSpace.abs_apply_le_pi_norm (G (EuclideanSpace.single j (1 : ℝ))) i).trans hu

/-- Global `(ℓ₁, ℓ_∞)` gradient Lipschitz bound for `expH` with constant `L₁ = entryMaxGram C`. -/
theorem expH_l1_grad_diff_le {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x y : EuclideanSpace ℝ (Fin n)) :
    let Cop := (Matrix.toEuclideanLin C).toContinuousLinearMap
    ‖WithLp.ofLp (gradient (expH Cop b) x - gradient (expH Cop b) y)‖ ≤
      entryMaxGram C * EuclideanSpace.l1Norm (x - y) := by
  intro Cop
  have hgrad : gradient (expH Cop b) x - gradient (expH Cop b) y =
      (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap (x - y) := by
    rw [gradient_expH, gradient_expH, ← map_sub, sub_sub_sub_cancel_right, ← map_sub,
      ← ContinuousLinearMap.comp_apply, adjoint_comp_matrixOp]
  rw [hgrad, ← dualPairOpNorm_l1_l1_gram C]
  exact dualNorm_apply_le_dualPairOpNorm EuclideanSpace.l1Norm_nonneg (isDualNormPair_l1_linf n)
    (dualPairOpNorm_bounded (isDualNormPair_l1_linf n) (isDualNormPair_l1_linf n) _) (x - y)

/-- Sharpness of `L₁ = entryMaxGram C`: for `1 ≤ n`, there exist `x ≠ y` attaining equality
in the `(ℓ₁, ℓ_∞)` gradient Lipschitz bound for `expH`. -/
theorem exists_eq_expH_l1_grad_diff {m n : ℕ} (hn : 1 ≤ n) (C : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) :
    let Cop := (Matrix.toEuclideanLin C).toContinuousLinearMap
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ y ∧
      ‖WithLp.ofLp (gradient (expH Cop b) x - gradient (expH Cop b) y)‖ =
        entryMaxGram C * EuclideanSpace.l1Norm (x - y) := by
  intro Cop
  obtain ⟨⟨i₀, j₀⟩, _, hmax⟩ := Finset.univ.exists_max_image
    (fun p : Fin n × Fin n ↦ |(Cᵀ * C) p.1 p.2|)
    ⟨(⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
  have hmax_eq : entryMaxGram C = |(Cᵀ * C) i₀ j₀| := by
    rw [entryMaxGram_def]
    refine le_antisymm (csSup_le (insert_nonempty _ _) ?_)
      (le_csSup (entryMaxGram_bddAbove C) (mem_insert_of_mem _ ⟨(i₀, j₀), mem_univ _, rfl⟩))
    rintro r (rfl | ⟨p, _, rfl⟩)
    · exact abs_nonneg _
    · exact hmax p (Finset.mem_univ p)
  let x : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j₀ (1 : ℝ)
  refine ⟨x, 0, fun h ↦ by simpa [x] using congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u j₀) h, ?_⟩
  rw [sub_zero, EuclideanSpace.l1Norm_single, abs_one, mul_one]
  refine le_antisymm ?_ ?_
  · have hub := expH_l1_grad_diff_le C b x 0
    dsimp only at hub
    rwa [sub_zero, EuclideanSpace.l1Norm_single, abs_one, mul_one] at hub
  · have hgrad : gradient (expH Cop b) x - gradient (expH Cop b) 0 =
        (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap x := by
      rw [gradient_expH, gradient_expH, ← map_sub, sub_sub_sub_cancel_right, ← map_sub, sub_zero,
        ← ContinuousLinearMap.comp_apply, adjoint_comp_matrixOp]
    have hent : (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap x i₀ = (Cᵀ * C) i₀ j₀ := by
      simp only [x, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.toLp_apply,
        Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single j₀ (fun k _ hk ↦ by simp [hk]) (by simp)]; simp
    rw [hgrad, hmax_eq, ← hent]
    exact EuclideanSpace.abs_apply_le_pi_norm _ i₀

/-- Exact Euclidean operator norm of the Gram operator `C⋆ ∘L C` equals
`spectralSq C = ‖C‖²`. -/
theorem opNorm_gram_eq_spectralSq {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)) :
    ‖ContinuousLinearMap.adjoint C ∘L C‖ = spectralSq C := by
  rw [spectralSq_apply]
  refine le_antisymm ?_ ?_
  · calc ‖ContinuousLinearMap.adjoint C ∘L C‖
        ≤ ‖ContinuousLinearMap.adjoint C‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖C‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map, sq]
  · have hC_le : ‖C‖ ≤ Real.sqrt ‖ContinuousLinearMap.adjoint C ∘L C‖ := by
      refine ContinuousLinearMap.opNorm_le_bound C (Real.sqrt_nonneg _) fun u ↦ ?_
      have hsq : ‖C u‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint C ∘L C‖ * ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
        calc ⟪u, (ContinuousLinearMap.adjoint C ∘L C) u⟫_ℝ
            ≤ ‖u‖ * ‖(ContinuousLinearMap.adjoint C ∘L C) u‖ := real_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖ContinuousLinearMap.adjoint C ∘L C‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left ((ContinuousLinearMap.adjoint C ∘L C).le_opNorm u)
                (norm_nonneg u)
          _ = ‖ContinuousLinearMap.adjoint C ∘L C‖ * ‖u‖ ^ 2 := by ring
      rw [← Real.sqrt_sq (norm_nonneg (C u)), ← Real.sqrt_sq (norm_nonneg u),
        ← Real.sqrt_mul (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq
    calc ‖C‖ ^ 2 ≤ (Real.sqrt ‖ContinuousLinearMap.adjoint C ∘L C‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg C) hC_le 2
      _ = ‖ContinuousLinearMap.adjoint C ∘L C‖ := Real.sq_sqrt (norm_nonneg _)

/-- Global Euclidean gradient Lipschitz bound for `expH` with constant `L₂ = spectralSq C`. -/
theorem expH_l2_grad_diff_le {n m : ℕ}
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient (expH C b) x - gradient (expH C b) y‖ ≤ spectralSq C * ‖x - y‖ := by
  have hgrad : gradient (expH C b) x - gradient (expH C b) y =
      (ContinuousLinearMap.adjoint C ∘L C) (x - y) := by
    rw [gradient_expH, gradient_expH, ← map_sub, sub_sub_sub_cancel_right, ← map_sub,
      ContinuousLinearMap.comp_apply]
  rw [hgrad, ← opNorm_gram_eq_spectralSq C]
  exact (ContinuousLinearMap.adjoint C ∘L C).le_opNorm (x - y)

/-- Sharpness of `L₂ = spectralSq C`: for `1 ≤ n`, there exist `x ≠ y` attaining equality
in the Euclidean gradient Lipschitz bound for `expH`. -/
theorem exists_eq_expH_l2_grad_diff {n m : ℕ} (hn : 1 ≤ n)
    (C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) :
    ∃ x y : EuclideanSpace ℝ (Fin n), x ≠ y ∧
      ‖gradient (expH C b) x - gradient (expH C b) y‖ = spectralSq C * ‖x - y‖ := by
  let G := ContinuousLinearMap.adjoint C ∘L C
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := by
    refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]
  obtain ⟨x₀, hx₀S, hx₀_max⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMaxOn hS_ne
      (continuous_norm.comp G.continuous).continuousOn
  have hx₀_norm : ‖x₀‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hx₀S
  have hop_eq : ‖G x₀‖ = spectralSq C := by
    rw [← opNorm_gram_eq_spectralSq C]
    refine le_antisymm (by simpa [hx₀_norm] using G.le_opNorm x₀) ?_
    refine ContinuousLinearMap.opNorm_le_bound G (norm_nonneg _) fun u ↦ ?_
    by_cases hu : u = 0
    · simp [hu]
    · have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
      have hmem : (‖u‖⁻¹ • u) ∈ S := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le),
          inv_mul_cancel₀ hun.ne']
      have hle := hx₀_max hmem
      change ‖G (‖u‖⁻¹ • u)‖ ≤ ‖G x₀‖ at hle
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hun.le
      rwa [mul_assoc, mul_comm ‖G u‖, ← mul_assoc, inv_mul_cancel₀ hun.ne', one_mul] at hmul
  refine ⟨x₀, 0, fun h ↦ by rw [h, norm_zero] at hx₀_norm; norm_num at hx₀_norm, ?_⟩
  have hgrad : gradient (expH C b) x₀ - gradient (expH C b) 0 = G x₀ := by
    rw [gradient_expH, gradient_expH, ← map_sub, sub_sub_sub_cancel_right, ← map_sub, sub_zero,
      ContinuousLinearMap.comp_apply]
  rw [hgrad, sub_zero, hx₀_norm, mul_one, hop_eq]

/-- Entrywise Gram bound (`L₁ ≤ L₂`):
`entryMaxGram C ≤ spectralSq (Matrix.toEuclideanLin C).toContinuousLinearMap`. -/
theorem entryMaxGram_le_spectralSq {m n : ℕ} (C : Matrix (Fin m) (Fin n) ℝ) :
    entryMaxGram C ≤ spectralSq (Matrix.toEuclideanLin C).toContinuousLinearMap := by
  let Cop : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin C).toContinuousLinearMap
  change entryMaxGram C ≤ spectralSq Cop
  rw [entryMaxGram_def]
  refine csSup_le (insert_nonempty _ _) ?_
  rintro r (rfl | ⟨⟨i, j⟩, _, rfl⟩)
  · exact spectralSq_nonneg Cop
  · have hent : (Cᵀ * C) i j =
        ⟪Cop (EuclideanSpace.single i (1 : ℝ)), Cop (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
      have hadj :
          ⟪Cop (EuclideanSpace.single i (1 : ℝ)), Cop (EuclideanSpace.single j (1 : ℝ))⟫_ℝ =
            ⟪EuclideanSpace.single i (1 : ℝ),
              (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap
                (EuclideanSpace.single j (1 : ℝ))⟫_ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply,
          adjoint_comp_matrixOp]
      rw [hadj, PiLp.inner_apply,
        Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)]
      have hsingle : (EuclideanSpace.single i (1 : ℝ)) i = 1 := by simp
      have hcol : (Matrix.toEuclideanLin (Cᵀ * C)).toContinuousLinearMap
          (EuclideanSpace.single j (1 : ℝ)) i = (Cᵀ * C) i j := by
        simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, PiLp.toLp_apply,
          Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk]) (by simp)]
        simp
      rw [hsingle, hcol]
      simp
    have hcs :
        |(Cᵀ * C) i j| ≤
          ‖Cop (EuclideanSpace.single i (1 : ℝ))‖ * ‖Cop (EuclideanSpace.single j (1 : ℝ))‖ := by
      rw [hent, ← Real.norm_eq_abs]
      exact norm_inner_le_norm _ _
    have hnorm_single : ∀ k : Fin n, ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := fun k ↦ by
      rw [PiLp.norm_single, norm_one]
    have hi : ‖Cop (EuclideanSpace.single i (1 : ℝ))‖ ≤ ‖Cop‖ := by
      simpa [hnorm_single i] using Cop.le_opNorm (EuclideanSpace.single i (1 : ℝ))
    have hj : ‖Cop (EuclideanSpace.single j (1 : ℝ))‖ ≤ ‖Cop‖ := by
      simpa [hnorm_single j] using Cop.le_opNorm (EuclideanSpace.single j (1 : ℝ))
    calc |(Cᵀ * C) i j|
        ≤ ‖Cop (EuclideanSpace.single i (1 : ℝ))‖ * ‖Cop (EuclideanSpace.single j (1 : ℝ))‖ := hcs
      _ ≤ ‖Cop‖ * ‖Cop‖ := mul_le_mul hi hj (norm_nonneg _) (norm_nonneg _)
      _ = spectralSq Cop := by rw [spectralSq_apply, sq]

/-- Stepsize comparison in the Section 8 setup `(e-setup)` (Figures 7 and 9): when `3 ≤ n`,
`0 < L₁ := entryMaxGram C`, and `2 * L₁ < L₂ := spectralSq Cop`, the Condat–Vũ boundary choice
`(τ_cv, σ_cv) = (1 / (2 * L₁), L₁ / 2)` satisfies `CondatVuStepCond` with equality (`0 < σ * τ *
‖diffOp n‖_{1,2}^2`), the PD3O choice `(τ_pd3o, σ_pd3o) = (1 / L₂, L₂ / 4)` satisfies the PD3O
stepsize condition `(e-bpd3o-param)` (using `‖diffOp n‖ ≤ 2`) as well as `CondatVuStepCond`, and
the Condat–Vũ primal stepsize strictly exceeds PD3O's maximum primal stepsize (`τ_pd3o < τ_cv`, so
`(τ_cv, σ_cv)` violates PD3O's `τ ≤ 1 / L₂` bound). -/
theorem condatVuStepCond_vs_bregmanPD3OStepCond_expSetup {m n : ℕ} (hn : 3 ≤ n)
    (C : Matrix (Fin m) (Fin n) ℝ) (hL₁ : 0 < entryMaxGram C)
    (hgap : 2 * entryMaxGram C < spectralSq (Matrix.toEuclideanLin C).toContinuousLinearMap) :
    let L₁ := entryMaxGram C
    let L₂ := spectralSq (Matrix.toEuclideanLin C).toContinuousLinearMap
    let τ_cv := 1 / (2 * L₁)
    let σ_cv := L₁ / 2
    let τ_pd3o := 1 / L₂
    let σ_pd3o := L₂ / 4
    CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp n) L₁ τ_cv σ_cv ∧
      σ_cv * τ_cv * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 + τ_cv * L₁ = 1 ∧
      0 < σ_cv * τ_cv * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 ∧
      (0 < τ_pd3o ∧ 0 < σ_pd3o ∧ σ_pd3o * τ_pd3o * ‖diffOp n‖ ^ 2 ≤ 1 ∧ τ_pd3o ≤ 1 / L₂) ∧
      CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp n) L₁ τ_pd3o σ_pd3o ∧
      τ_pd3o < τ_cv ∧
      ¬ (0 < τ_cv ∧ 0 < σ_cv ∧ σ_cv * τ_cv * ‖diffOp n‖ ^ 2 ≤ 1 ∧ τ_cv ≤ 1 / L₂) := by
  intro L₁ L₂ τ_cv σ_cv τ_pd3o σ_pd3o
  have hL₂ : 0 < L₂ := by linarith
  have hA12_sq : (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 = 2 := by
    rw [dualPairOpNorm_l1_norm_diffOp hn, Real.sq_sqrt (by norm_num)]
  have hL₁_ne : L₁ ≠ 0 := hL₁.ne'
  have hterm_cv :
      σ_cv * τ_cv * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 = 1 / 2 := by
    dsimp [σ_cv, τ_cv]
    rw [hA12_sq]
    field_simp [hL₁_ne]
  have heq_cv :
      σ_cv * τ_cv * (dualPairOpNorm EuclideanSpace.l1Norm norm (diffOp n)) ^ 2 + τ_cv * L₁ = 1 := by
    rw [hterm_cv]
    dsimp [τ_cv]
    field_simp [hL₁_ne]
    norm_num
  have hcv : CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp n) L₁ τ_cv σ_cv :=
    condatVuStepCond_iff.2 ⟨by positivity, by positivity, heq_cv.le⟩
  have hpd3o :
      0 < τ_pd3o ∧ 0 < σ_pd3o ∧ σ_pd3o * τ_pd3o * ‖diffOp n‖ ^ 2 ≤ 1 ∧ τ_pd3o ≤ 1 / L₂ := by
    refine ⟨by positivity, by positivity, ?_, le_rfl⟩
    have hnorm_sq : ‖diffOp n‖ ^ 2 ≤ 4 := by
      linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_diffOp_le_two n) 2,
        show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hmul := mul_le_mul_of_nonneg_left hnorm_sq
      (by positivity : 0 ≤ σ_pd3o * τ_pd3o)
    have hid : σ_pd3o * τ_pd3o * 4 = 1 := by
      dsimp [σ_pd3o, τ_pd3o]
      field_simp [hL₂.ne']
    linarith
  have hpd3o_in_cv : CondatVuStepCond EuclideanSpace.l1Norm norm (diffOp n) L₁ τ_pd3o σ_pd3o := by
    rw [condatVuStepCond_iff]
    refine ⟨by positivity, by positivity, ?_⟩
    rw [hA12_sq]
    have h1 : σ_pd3o * τ_pd3o * 2 = 1 / 2 := by
      dsimp [σ_pd3o, τ_pd3o]
      field_simp [hL₂.ne']
      ring
    have h2 : τ_pd3o * L₁ < 1 / 2 := by
      dsimp [τ_pd3o]
      rw [one_div_mul_eq_div, div_lt_div_iff₀ hL₂ two_pos]
      linarith
    linarith
  have hτ_lt : τ_pd3o < τ_cv := one_div_lt_one_div_of_lt (by positivity) hgap
  have hnot_pd3o : ¬ (0 < τ_cv ∧ 0 < σ_cv ∧ σ_cv * τ_cv * ‖diffOp n‖ ^ 2 ≤ 1 ∧ τ_cv ≤ 1 / L₂) :=
    fun h ↦ by linarith [h.2.2.2]
  exact ⟨hcv, heq_cv, by linarith [hterm_cv], hpd3o, hpd3o_in_cv, hτ_lt, hnot_pd3o⟩

/-- Non-vacuity witness for `condatVuStepCond_vs_bregmanPD3OStepCond_expSetup`: the `1 × 3`
all-ones matrix satisfies `entryMaxGram C = 1` and `3 ≤ spectralSq Cop`, hence `0 < L₁` and
`2 * L₁ < L₂`. -/
theorem exists_expSetup_two_mul_entryMaxGram_lt_spectralSq :
    ∃ C : Matrix (Fin 1) (Fin 3) ℝ,
      0 < entryMaxGram C ∧
      2 * entryMaxGram C < spectralSq (Matrix.toEuclideanLin C).toContinuousLinearMap := by
  let C : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Cop : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (Matrix.toEuclideanLin C).toContinuousLinearMap
  have hgram : ∀ i j : Fin 3, (Cᵀ * C) i j = 1 := fun i j ↦ by
    simp [C, Matrix.mul_apply]
  have hL₁ : entryMaxGram C = 1 := by
    refine le_antisymm ?_ ?_
    · rw [entryMaxGram_def]
      refine csSup_le (insert_nonempty _ _) ?_
      rintro r (rfl | ⟨⟨i, j⟩, _, rfl⟩)
      · norm_num
      · dsimp only
        rw [hgram i j]
        norm_num
    · have h := abs_transpose_mul_self_le_entryMaxGram C 0 0
      rwa [hgram 0 0, abs_one] at h
  let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)
  have hu_sq : ‖u‖ ^ 2 = 3 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u]
  have hCu_sq : ‖Cop u‖ ^ 2 = 9 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h0 : Cop u 0 = 3 := by
      simp [Cop, C, u, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
    simp [h0]
    norm_num
  have hle : ‖Cop u‖ ^ 2 ≤ spectralSq Cop * ‖u‖ ^ 2 := by
    rw [spectralSq_apply, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (Cop.le_opNorm u) 2
  rw [hCu_sq, hu_sq] at hle
  refine ⟨C, by rw [hL₁]; exact zero_lt_one, ?_⟩
  change 2 * entryMaxGram C < spectralSq Cop
  rw [hL₁]
  linarith

end SmoothnessConstants

end Papers.arxiv_2203_00252

end

end
