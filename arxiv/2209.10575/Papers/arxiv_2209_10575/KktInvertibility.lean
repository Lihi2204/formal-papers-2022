module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Aravkin, James Burke, Aleksei
   Sholokhov, Peng Zheng, "Analysis of Relaxation Methods for Feature Selection in Mixed Effects
   Models", arXiv:2209.10575 (v2), https://arxiv.org/abs/2209.10575. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2209_10575.LogBarrier
public import Papers.arxiv_2209_10575.Model

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Module

/-!
# Primal-Dual KKT Mapping, Optimality Conditions, and Jacobian Invertibility

Formalization under standard Lean axioms of the primal-dual KKT mapping $G_{\eta,\mu}$, first-order
optimality conditions for the relaxed inner subproblem, Fréchet differentiability and smoothness of
$G_{\eta,\mu}$, strict complementary slackness, and the Schur-complement invertibility and explicit
block-inverse formula for $\nabla_{(\beta,\gamma,v)} G_{\eta,\mu}$ (Aravkin, Burke, Sholokhov, and
Zheng, `arXiv:2209.10575v2`).

## Main declarations

- `kktSystemMap`, `kktSystemMap_eq_zero_iff`, `StrictComplementarySlackness`,
  `strictComplementarySlackness_of_mul_eq_pos`,
  `strictComplementarySlackness_of_kktSystemMap_eq_zero`.
- `hasFDerivAt_realLogBarrier`, `isMin_relaxedInner_iff_kkt`, `kktMultiplier_unique`,
  `kktMultiplier_eq_neg_grad_logBarrier_of_pos`.
- `fderivKktSystemMap`, `fderivKktSystemMapLeft`, `hasStrictFDerivAt_kktSystemMap`,
  `hasFDerivAt_kktSystemMap`, `hasFDerivAt_kktSystemMap_left`, `contDiffAt_kktSystemMap`,
  `jacobianKktSystemMap`, `kktTripleEquiv`, `fderivKktSystemMapLeft_eq_jacobian`.
- `inv_fromBlocks_posDef_eq`, `posDef_schurComplement_of_posDef`, `kktSystemInverseMatrix`,
  `isUnit_jacobianKktSystemMap_iff`, `isUnit_schurComplementKkt_iff`,
  `isUnit_jacobianKktSystemMap_of_pos`, `inv_jacobianKktSystemMap_eq`.
-/

public section

namespace Papers.arxiv_2209_10575

open Filter Matrix Set
open scoped Topology RealInnerProductSpace

local notation:1024 "Euc " n:1024 => EuclideanSpace ℝ (Fin n)

/-! ### KKT System Mapping and Strict Complementary Slackness -/

/-- Primal-dual KKT residual mapping $G_{\eta,\mu}((\beta, \gamma, v), (\tilde\beta, \tilde\gamma))$
associated with partial gradients `(gBeta, gGamma)`, coupling parameter `η`, and barrier `μ`. -/
noncomputable def kktSystemMap {p q : ℕ} (gBeta : Euc p → Euc q → Euc p)
    (gGamma : Euc p → Euc q → Euc q) (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q) :
    Euc p × Euc q × Euc q :=
  (gBeta z.1 z.2.1 + η • (z.1 - w.1), gGamma z.1 z.2.1 + η • (z.2.1 - w.2) - z.2.2,
   WithLp.toLp 2 fun i : Fin q ↦ z.2.2 i * z.2.1 i - μ)

/-- Unapplied definitional unfolding of `kktSystemMap`. -/
theorem kktSystemMap_def {p q : ℕ} (gBeta : Euc p → Euc q → Euc p)
    (gGamma : Euc p → Euc q → Euc q) (η μ : ℝ) :
    kktSystemMap gBeta gGamma η μ = fun z w ↦
      (gBeta z.1 z.2.1 + η • (z.1 - w.1), gGamma z.1 z.2.1 + η • (z.2.1 - w.2) - z.2.2,
       WithLp.toLp 2 fun i : Fin q ↦ z.2.2 i * z.2.1 i - μ) := by rfl

/-- Evaluation of `kktSystemMap` at `(z, w)`. -/
@[simp, grind =] theorem kktSystemMap_apply {p q : ℕ} (gBeta : Euc p → Euc q → Euc p)
    (gGamma : Euc p → Euc q → Euc q) (η μ : ℝ) (z : Euc p × Euc q × Euc q) (w : Euc p × Euc q) :
    kktSystemMap gBeta gGamma η μ z w =
      (gBeta z.1 z.2.1 + η • (z.1 - w.1), gGamma z.1 z.2.1 + η • (z.2.1 - w.2) - z.2.2,
       WithLp.toLp 2 fun i : Fin q ↦ z.2.2 i * z.2.1 i - μ) := by rfl

/-- Characterization of zeroes of `kktSystemMap` in terms of the three block equations. -/
theorem kktSystemMap_eq_zero_iff {p q : ℕ} (gBeta : Euc p → Euc q → Euc p)
    (gGamma : Euc p → Euc q → Euc q) (η μ : ℝ) (β β_tilde : Euc p) (γ v γ_tilde : Euc q) :
    kktSystemMap gBeta gGamma η μ (β, γ, v) (β_tilde, γ_tilde) = 0 ↔
      gBeta β γ + η • (β - β_tilde) = 0 ∧
        gGamma β γ + η • (γ - γ_tilde) - v = 0 ∧ ∀ i : Fin q, v i * γ i = μ := by
  simp only [kktSystemMap_apply, Prod.mk_eq_zero]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · simpa [sub_eq_zero] using congrArg (fun u : Euc q ↦ u i) h
  · ext i; simpa [sub_eq_zero] using h i

/-- Strict complementary slackness condition $0 < v_i + \gamma_i$ for all
$i \in \{1, \dots, q\}$. -/
def StrictComplementarySlackness {q : ℕ} (γ v : Fin q → ℝ) : Prop := ∀ i : Fin q, 0 < v i + γ i

/-- Definitional unfolding of `StrictComplementarySlackness`. -/
theorem strictComplementarySlackness_def {q : ℕ} (γ v : Fin q → ℝ) :
    StrictComplementarySlackness γ v ↔ ∀ i : Fin q, 0 < v i + γ i := by rfl

/-- Logical characterization of `StrictComplementarySlackness`. -/
@[simp, grind =] theorem strictComplementarySlackness_iff {q : ℕ} {γ v : Fin q → ℝ} :
    StrictComplementarySlackness γ v ↔ ∀ i : Fin q, 0 < v i + γ i := by rfl

/-- When `0 < μ`, nonnegativity of `γ` and `v` together with `v i * γ i = μ` imply strict
positivity of both `γ` and `v` and hence `StrictComplementarySlackness γ v`. -/
theorem strictComplementarySlackness_of_mul_eq_pos {q : ℕ} {γ v : Fin q → ℝ} {μ : ℝ}
    (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i) (hμ : 0 < μ) (hcompl : ∀ i, v i * γ i = μ) :
    (∀ i, 0 < γ i) ∧ (∀ i, 0 < v i) ∧ StrictComplementarySlackness γ v := by
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦ (hγ i).lt_of_ne fun h0 ↦ by
    have := hcompl i; rw [← h0, mul_zero] at this; linarith
  have hv_pos : ∀ i, 0 < v i := fun i ↦ (hv i).lt_of_ne fun h0 ↦ by
    have := hcompl i; rw [← h0, zero_mul] at this; linarith
  exact ⟨hγ_pos, hv_pos, fun i ↦ add_pos (hv_pos i) (hγ_pos i)⟩

/-- Strict complementary slackness holds automatically at any nonnegative zero of `kktSystemMap`
whenever `0 < μ`. -/
theorem strictComplementarySlackness_of_kktSystemMap_eq_zero {p q : ℕ}
    {gBeta : Euc p → Euc q → Euc p} {gGamma : Euc p → Euc q → Euc q}
    {η μ : ℝ} {β : Euc p} {γ v : Euc q} {w : Euc p × Euc q}
    (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i) (hμ : 0 < μ)
    (hG : kktSystemMap gBeta gGamma η μ (β, γ, v) w = 0) : StrictComplementarySlackness γ v :=
  (strictComplementarySlackness_of_mul_eq_pos hγ hv hμ
    ((kktSystemMap_eq_zero_iff gBeta gGamma η μ β w.1 γ v w.2).mp hG).2.2).2.2

/-! ### KKT Optimality Conditions for the Relaxed Inner Subproblem -/

private noncomputable def gradPairCLM {p q : ℕ} (g₁ : Euc p) (g₂ : Euc q) :
    (Euc p × Euc q) →L[ℝ] ℝ :=
  (innerSL ℝ g₁).comp (ContinuousLinearMap.fst ℝ (Euc p) (Euc q)) +
    (innerSL ℝ g₂).comp (ContinuousLinearMap.snd ℝ (Euc p) (Euc q))

@[simp] private lemma gradPairCLM_apply {p q : ℕ} (g₁ : Euc p) (g₂ : Euc q) (d : Euc p × Euc q) :
    gradPairCLM g₁ g₂ d = ⟪g₁, d.1⟫ + ⟪g₂, d.2⟫ := rfl

private lemma inner_single_one {n : ℕ} (u : Euc n) (i : Fin n) :
    ⟪u, EuclideanSpace.single i (1 : ℝ)⟫ = u i := by simp [EuclideanSpace.inner_single_right]

private lemma hasFDerivAt_couplingQuad {p q : ℕ} (η : ℝ) (x w : Euc p × Euc q) :
    HasFDerivAt (fun u : Euc p × Euc q ↦ couplingQuad η (u.1 - w.1) (u.2 - w.2))
      (gradPairCLM (η • (x.1 - w.1)) (η • (x.2 - w.2))) x := by
  have h1 := (((hasFDerivAt_id (𝕜 := ℝ) x).fst).sub_const w.1).norm_sq
  have h2 := (((hasFDerivAt_id (𝕜 := ℝ) x).snd).sub_const w.2).norm_sq
  convert ((h1.add h2).const_mul (η / 2)) using 1
  · ext u; simp [couplingQuad_def]
  · apply ContinuousLinearMap.ext; rintro ⟨dβ, dγ⟩
    simp [innerSL_apply_apply, inner_sub_left, inner_smul_left]; ring

/-- Fréchet derivative of $\gamma \mapsto -\mu \sum_{i=1}^q \ln(\gamma_i / \mu)$ on the strictly
positive orthant. -/
theorem hasFDerivAt_realLogBarrier {q : ℕ} {μ : ℝ} (hμ : 0 < μ) {γ : Euc q} (hγ : ∀ i, 0 < γ i) :
    HasFDerivAt (fun u : Euc q ↦ -μ * ∑ i : Fin q, Real.log (u i / μ))
      (innerSL ℝ (WithLp.toLp 2 fun i : Fin q ↦ -μ / γ i)) γ := by
  let proj : Fin q → Euc q →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
  have hterm : ∀ i : Fin q, HasFDerivAt
      (fun u : Euc q ↦ Real.log (u i / μ)) (((γ i)⁻¹ : ℝ) • proj i) γ := fun i ↦ by
    have hdiv : HasFDerivAt (fun u : Euc q ↦ u i / μ) ((μ⁻¹ : ℝ) • proj i) γ := by
      convert (proj i).hasFDerivAt.const_mul μ⁻¹ using 1; ext u; exact div_eq_inv_mul (u i) μ
    convert hdiv.log (div_pos (hγ i) hμ).ne' using 1
    apply ContinuousLinearMap.ext; intro d; simp [proj]; field_simp [(hγ i).ne', hμ.ne']
  convert (HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul (-μ) using 1
  · ext u; simp [Finset.sum_apply]
  · apply ContinuousLinearMap.ext; intro d
    simp only [innerSL_apply_apply, PiLp.inner_apply, FunLike.coe_smul, FunLike.coe_sum,
      Pi.smul_apply, Finset.sum_apply, PiLp.proj_apply, RCLike.inner_apply, conj_trivial,
      smul_eq_mul, Finset.mul_sum, proj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [div_eq_mul_inv]; ring

private lemma convexOn_realLogBarrier {p q : ℕ} {μ : ℝ} (hμ : 0 < μ) :
    ConvexOn ℝ {x : Euc p × Euc q | ∀ i, 0 < x.2 i}
      (fun x ↦ -μ * ∑ i : Fin q, Real.log (x.2 i / μ)) := by
  have hdom : Convex ℝ {x : Euc p × Euc q | ∀ i, 0 < x.2 i} := fun x hx y hy a b ha hb hab i ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · obtain rfl : b = 1 := by linarith
      simpa using hy i
    · simpa using add_pos_of_pos_of_nonneg (mul_pos ha_pos (hx i)) (mul_nonneg hb (hy i).le)
  refine ⟨hdom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hepi := convex_epigraph_logBarrier (q := q) hμ.le
    (x := (x.2, -μ * ∑ i, Real.log (x.2 i / μ))) (y := (y.2, -μ * ∑ i, Real.log (y.2 i / μ)))
    (by rw [Set.mem_ofPred_eq, logBarrier_of_pos hμ hx])
    (by rw [Set.mem_ofPred_eq, logBarrier_of_pos hμ hy]) ha hb hab
  have hab_pos : ∀ i, 0 < (a • x.2 + b • y.2) i := hdom hx hy ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hepi
  rwa [logBarrier_of_pos hμ hab_pos, EReal.coe_le_coe_iff] at hepi

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ d : E} (hf : HasFDerivAt f f' x₀) :
    HasDerivAt (f ∘ fun t : ℝ ↦ x₀ + t • d) (f' d) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x₀
  exact (show HasFDerivAt f f' ((fun t : ℝ ↦ x₀ + t • d) 0) by
    simpa only [zero_smul, add_zero] using hf).comp_hasDerivAt (0 : ℝ) hline

private lemma convexOn_le_of_fderiv_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E} (hconv : ConvexOn ℝ S f) (hx₀ : x₀ ∈ S)
    (hf : HasFDerivAt f f' x₀) (hdir : ∀ x ∈ S, 0 ≤ f' (x - x₀)) : ∀ x ∈ S, f x₀ ≤ f x :=
  fun x hx ↦ by
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ ht ↦ ne_of_gt ht
  have hlim := (hasDerivAt_line (d := x - x₀) hf).tendsto_slope_zero.mono_left
    (nhdsWithin_mono 0 hsub)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ • ((f ∘ fun s : ℝ ↦ x₀ + s • (x - x₀)) (0 + t) -
      (f ∘ fun s : ℝ ↦ x₀ + s • (x - x₀)) 0) ≤ f x - f x₀ := by
    rw [eventually_nhdsWithin_iff]
    refine (gt_mem_nhds zero_lt_one).mono fun t ht1 (ht0 : 0 < t) ↦ ?_
    have hci := hconv.2 hx₀ hx (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    have hpt : (1 - t) • x₀ + t • x = x₀ + t • (x - x₀) := by module
    rw [hpt] at hci
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul] at hci ⊢
    simpa [ht0.ne'] using mul_le_mul_of_nonneg_left
      (by linarith : f (x₀ + t • (x - x₀)) - f x₀ ≤ t * (f x - f x₀)) (inv_pos.mpr ht0).le
  linarith [le_of_tendsto hlim hev, hdir x hx]

private lemma fderiv_nonneg_of_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ d : E} (hmin : ∀ x ∈ S, f x₀ ≤ f x)
    (hf : HasFDerivAt f f' x₀) {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ t, 0 < t → t < δ → x₀ + t • d ∈ S) : 0 ≤ f' d := by
  have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ ht ↦ ne_of_gt ht
  have hlim := (hasDerivAt_line (d := d) hf).tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hsub)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ t⁻¹ • ((f ∘ fun s : ℝ ↦ x₀ + s • d) (0 + t) - (f ∘ fun s : ℝ ↦ x₀ + s • d) 0) := by
    rw [eventually_nhdsWithin_iff]
    refine (gt_mem_nhds hδ).mono fun t htδ (ht0 : 0 < t) ↦ ?_
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht0).le (sub_nonneg.mpr (hmin _ (hmem t ht0 htδ)))
  exact ge_of_tendsto hlim hev

private lemma fderiv_eq_zero_of_min {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ d : E} (hmin : ∀ x ∈ S, f x₀ ≤ f x)
    (hf : HasFDerivAt f f' x₀) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂)
    (hm₁ : ∀ t, 0 < t → t < δ₁ → x₀ + t • d ∈ S)
    (hm₂ : ∀ t, 0 < t → t < δ₂ → x₀ + t • (-d) ∈ S) : f' d = 0 :=
  le_antisymm (by have h := fderiv_nonneg_of_min hmin hf hδ₂ hm₂; rw [map_neg] at h; linarith)
    (fderiv_nonneg_of_min hmin hf hδ₁ hm₁)

private lemma min_nonnegCone_iff {p q : ℕ} {g : Euc p × Euc q → ℝ} {g₁ : Euc p} {g₂ : Euc q}
    {β₀ : Euc p} {γ₀ : Euc q} (hγ₀ : (β₀, γ₀) ∈ nonnegCone p q)
    (hconv : ConvexOn ℝ (nonnegCone p q) g) (hf : HasFDerivAt g (gradPairCLM g₁ g₂) (β₀, γ₀)) :
    (∀ x ∈ nonnegCone p q, g (β₀, γ₀) ≤ g x) ↔
      g₁ = 0 ∧ (∀ i, 0 ≤ g₂ i) ∧ (∀ i, g₂ i * γ₀ i = 0) := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have hg₁ : g₁ = 0 := PiLp.ext fun j ↦ by
      simpa [inner_single_one] using fderiv_eq_zero_of_min hmin hf zero_lt_one zero_lt_one
        (d := (EuclideanSpace.single j 1, 0)) (fun _ _ _ i ↦ by simpa using hγ₀ i)
        (fun _ _ _ i ↦ by simpa using hγ₀ i)
    have hg₂ : ∀ i, 0 ≤ g₂ i := fun i ↦ by
      simpa [inner_single_one] using fderiv_nonneg_of_min hmin hf zero_lt_one
        (d := (0, EuclideanSpace.single i 1)) fun t ht0 _ k ↦ by
          by_cases hik : k = i
          · subst hik; simpa using add_nonneg (hγ₀ k) ht0.le
          · simpa [hik] using hγ₀ k
    refine ⟨hg₁, hg₂, fun i ↦ ?_⟩
    rcases eq_or_lt_of_le (hγ₀ i) with hi0 | hipos
    · rw [← hi0, mul_zero]
    · have hn : 0 ≤ -g₂ i := by
        simpa [inner_single_one] using fderiv_nonneg_of_min hmin hf hipos
          (d := (0, -EuclideanSpace.single i 1)) fun t _ htγ k ↦ by
            by_cases hik : k = i
            · subst hik; simpa [sub_eq_add_neg] using sub_nonneg.mpr htγ.le
            · simpa [hik] using hγ₀ k
      rw [le_antisymm (by linarith) (hg₂ i), zero_mul]
  · rintro ⟨rfl, hg₂, hcompl⟩
    refine convexOn_le_of_fderiv_nonneg hconv hγ₀ hf fun y hy ↦ ?_
    rw [gradPairCLM_apply, inner_zero_left, zero_add, PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, Prod.snd_sub, PiLp.sub_apply]
    nlinarith [hcompl i, hg₂ i, hy i]

private lemma min_openPos_iff {p q : ℕ} {g : Euc p × Euc q → ℝ} {g₁ : Euc p} {g₂ : Euc q}
    {β₀ : Euc p} {γ₀ : Euc q} (hγ₀ : ∀ i, 0 < γ₀ i)
    (hconv : ConvexOn ℝ {x : Euc p × Euc q | ∀ i, 0 < x.2 i} g)
    (hf : HasFDerivAt g (gradPairCLM g₁ g₂) (β₀, γ₀)) :
    (∀ x ∈ {x : Euc p × Euc q | ∀ i, 0 < x.2 i}, g (β₀, γ₀) ≤ g x) ↔ g₁ = 0 ∧ g₂ = 0 := by
  refine ⟨fun hmin ↦ ⟨PiLp.ext fun j ↦ ?_, PiLp.ext fun i ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · simpa [inner_single_one] using fderiv_eq_zero_of_min hmin hf zero_lt_one zero_lt_one
      (d := (EuclideanSpace.single j 1, 0)) (fun _ _ _ k ↦ by simpa using hγ₀ k)
      (fun _ _ _ k ↦ by simpa using hγ₀ k)
  · simpa [inner_single_one] using fderiv_eq_zero_of_min hmin hf zero_lt_one (hγ₀ i)
      (d := (0, EuclideanSpace.single i 1))
      (fun t ht0 _ k ↦ by
        by_cases hik : k = i
        · subst hik; simpa using add_pos (hγ₀ k) ht0
        · simpa [hik] using hγ₀ k)
      (fun t _ htγ k ↦ by
        by_cases hik : k = i
        · subst hik; simpa [sub_eq_add_neg] using sub_pos.mpr htγ
        · simpa [hik] using hγ₀ k)
  · subst h1 h2; exact convexOn_le_of_fderiv_nonneg hconv hγ₀ hf fun _ _ ↦ by simp

/-- Uniqueness of the KKT multiplier: if $G_{\eta,\mu}((\hat\beta, \hat\gamma, v_1), w) = 0$ and
$G_{\eta,\mu}((\hat\beta, \hat\gamma, v_2), w) = 0$, then $v_1 = v_2$. -/
theorem kktMultiplier_unique {p q : ℕ} {gBeta : Euc p → Euc q → Euc p}
    {gGamma : Euc p → Euc q → Euc q} {η μ : ℝ} {β : Euc p} {γ v₁ v₂ : Euc q} {w : Euc p × Euc q}
    (h₁ : kktSystemMap gBeta gGamma η μ (β, γ, v₁) w = 0)
    (h₂ : kktSystemMap gBeta gGamma η μ (β, γ, v₂) w = 0) : v₁ = v₂ :=
  (sub_eq_zero.mp ((kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mp h₁).2.1).symm.trans
    (sub_eq_zero.mp ((kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mp h₂).2.1)

/-- When `0 < μ`, any nonnegative KKT triple `(β, γ, v)` solving `kktSystemMap ... = 0` has
strictly positive `γ` and multiplier `v_i = μ / γ_i = -(\nabla \phi_\mu(\gamma))_i`. -/
theorem kktMultiplier_eq_neg_grad_logBarrier_of_pos {p q : ℕ} {gBeta : Euc p → Euc q → Euc p}
    {gGamma : Euc p → Euc q → Euc q} {η μ : ℝ} {β : Euc p} {γ v : Euc q} {w : Euc p × Euc q}
    (hμ : 0 < μ) (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i)
    (hG : kktSystemMap gBeta gGamma η μ (β, γ, v) w = 0) :
    (∀ i, 0 < γ i) ∧ v = WithLp.toLp 2 fun i : Fin q ↦ μ / γ i := by
  obtain ⟨_, _, hcompl⟩ := (kktSystemMap_eq_zero_iff gBeta gGamma η μ β w.1 γ v w.2).mp hG
  have hpos := (strictComplementarySlackness_of_mul_eq_pos hγ hv hμ hcompl).1
  exact ⟨hpos, PiLp.ext fun i ↦ eq_div_of_mul_eq (hpos i).ne' (hcompl i)⟩

private lemma ereal_coe_add₃_le (a b c d e f : ℝ) :
    ((a : EReal) + (b : EReal) + (c : EReal) ≤ (d : EReal) + (e : EReal) + (f : EReal)) ↔
      a + b + c ≤ d + e + f := by norm_cast

/-- First-order KKT optimality characterization for the relaxed inner minimization problem:
for $\mu \ge 0$, $(\hat\beta, \hat\gamma)$ minimizes
$(\beta, \gamma) \mapsto \mathcal{L}(\beta, \gamma) + \phi_\mu(\gamma) +
\kappa_\eta(\beta - \tilde\beta, \gamma - \tilde\gamma)$ over $\mathbb{R}^p \times \mathbb{R}^q$
if and only if $\hat\gamma \in \mathbb{R}_+^q$ and there exists $\hat v \in \mathbb{R}_+^q$ such
that $G_{\eta,\mu}((\hat\beta, \hat\gamma, \hat v), (\tilde\beta, \tilde\gamma)) = 0$. -/
theorem isMin_relaxedInner_iff_kkt {p q : ℕ}
    {L : Euc p → Euc q → ℝ} {gBeta : Euc p → Euc q → Euc p} {gGamma : Euc p → Euc q → Euc q}
    {η μ : ℝ} (hμ : 0 ≤ μ) (β₀ : Euc p) (γ₀ : Euc q) (w : Euc p × Euc q)
    (hgrad : ∀ x ∈ nonnegCone p q, HasFDerivAt (fun u : Euc p × Euc q ↦ L u.1 u.2)
      ((innerSL ℝ (gBeta x.1 x.2)).comp (ContinuousLinearMap.fst ℝ (Euc p) (Euc q)) +
        (innerSL ℝ (gGamma x.1 x.2)).comp (ContinuousLinearMap.snd ℝ (Euc p) (Euc q))) x)
    (hconv : ConvexOn ℝ (nonnegCone p q)
      (fun x : Euc p × Euc q ↦ L x.1 x.2 + couplingQuad η (x.1 - w.1) (x.2 - w.2))) :
    (∀ x : Euc p × Euc q,
      ((L β₀ γ₀ : ℝ) : EReal) + logBarrier q μ γ₀ +
          ((couplingQuad η (β₀ - w.1) (γ₀ - w.2) : ℝ) : EReal) ≤
        ((L x.1 x.2 : ℝ) : EReal) + logBarrier q μ x.2 +
          ((couplingQuad η (x.1 - w.1) (x.2 - w.2) : ℝ) : EReal)) ↔
      (∀ i, 0 ≤ γ₀ i) ∧ ∃ v₀ : Euc q,
        (∀ i, 0 ≤ v₀ i) ∧ kktSystemMap gBeta gGamma η μ (β₀, γ₀, v₀) w = 0 := by
  let Snn : Set (Euc q) := {γ | ∀ i, 0 ≤ γ i}
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · have hf_eq : ∀ {β : Euc p} {γ : Euc q} (_ : (β, γ) ∈ nonnegCone p q),
        HasFDerivAt (fun u : Euc p × Euc q ↦ L u.1 u.2 + couplingQuad η (u.1 - w.1) (u.2 - w.2))
          (gradPairCLM (gBeta β γ + η • (β - w.1)) (gGamma β γ + η • (γ - w.2))) (β, γ) := by
      intro β γ h
      convert (hgrad (β, γ) h).add (hasFDerivAt_couplingQuad η (β, γ) w) using 1
      apply ContinuousLinearMap.ext; rintro ⟨dβ, dγ⟩; simp [gradPairCLM_apply, inner_add_left]; ring
    refine ⟨fun hmin ↦ ?_, ?_⟩
    · have hγ₀ : γ₀ ∈ Snn := by
        by_contra hnot; have hle := hmin (0, 0); have h0 : (0 : Euc q) ∈ Snn := fun _ ↦ le_rfl
        rw [logBarrier_zero q γ₀, VariationalAnalysis.charIndicator_of_notMem hnot,
          EReal.coe_add_top, EReal.top_add_coe, logBarrier_zero q 0,
          VariationalAnalysis.charIndicator_of_mem h0, top_le_iff] at hle
        exact (EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top 0))
          (EReal.coe_ne_top _)) hle
      have hmin_r : ∀ x ∈ nonnegCone p q, L β₀ γ₀ + couplingQuad η (β₀ - w.1) (γ₀ - w.2) ≤
          L x.1 x.2 + couplingQuad η (x.1 - w.1) (x.2 - w.2) := fun x hx ↦ by
        have hle := hmin x; have hx' : x.2 ∈ Snn := hx
        rw [logBarrier_zero q γ₀, logBarrier_zero q x.2,
          VariationalAnalysis.charIndicator_of_mem hγ₀,
          VariationalAnalysis.charIndicator_of_mem hx', ← EReal.coe_zero, ereal_coe_add₃_le] at hle
        linarith
      obtain ⟨hg₁, hg₂, hc⟩ := (min_nonnegCone_iff hγ₀ hconv (hf_eq hγ₀)).mp hmin_r
      exact ⟨hγ₀, gGamma β₀ γ₀ + η • (γ₀ - w.2), hg₂,
        (kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mpr ⟨hg₁, sub_self _, hc⟩⟩
    · rintro ⟨hγ₀, v₀, hv₀, hG⟩ x
      obtain ⟨hg₁, hv_eq, hc⟩ := (kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mp hG
      rw [sub_eq_zero] at hv_eq; subst hv_eq
      by_cases hx : x.2 ∈ Snn
      · have hxy := (min_nonnegCone_iff hγ₀ hconv (hf_eq hγ₀)).mpr ⟨hg₁, hv₀, hc⟩ x hx
        have hγ₀' : γ₀ ∈ Snn := hγ₀
        rw [logBarrier_zero q γ₀, logBarrier_zero q x.2,
          VariationalAnalysis.charIndicator_of_mem hγ₀',
          VariationalAnalysis.charIndicator_of_mem hx, ← EReal.coe_zero, ereal_coe_add₃_le]
        linarith
      · rw [logBarrier_zero q x.2, VariationalAnalysis.charIndicator_of_notMem hx,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe]; exact le_top
  · have hf_pos : ∀ {β : Euc p} {γ : Euc q} (_ : ∀ i, 0 < γ i),
        HasFDerivAt (fun u : Euc p × Euc q ↦ (L u.1 u.2 + couplingQuad η (u.1 - w.1) (u.2 - w.2)) +
            (-μ * ∑ i, Real.log (u.2 i / μ)))
          (gradPairCLM (gBeta β γ + η • (β - w.1))
            (gGamma β γ + η • (γ - w.2) + WithLp.toLp 2 fun i : Fin q ↦ -μ / γ i)) (β, γ) := by
      intro β γ h
      have hlog := (hasFDerivAt_realLogBarrier hμ_pos h).comp (β, γ)
        (ContinuousLinearMap.snd ℝ (Euc p) (Euc q)).hasFDerivAt
      convert ((hgrad (β, γ) fun i ↦ (h i).le).add (hasFDerivAt_couplingQuad η (β, γ) w)).add
        hlog using 1
      · rfl
      · apply ContinuousLinearMap.ext; rintro ⟨dβ, dγ⟩
        simp [gradPairCLM_apply, inner_add_left]; ring
    have hconv_pos : ConvexOn ℝ {u : Euc p × Euc q | ∀ i, 0 < u.2 i}
        (fun u : Euc p × Euc q ↦ (L u.1 u.2 + couplingQuad η (u.1 - w.1) (u.2 - w.2)) +
          (-μ * ∑ i, Real.log (u.2 i / μ))) :=
      (hconv.subset (fun _ hu i ↦ (hu i).le) (convexOn_realLogBarrier hμ_pos).1).add
        (convexOn_realLogBarrier hμ_pos)
    refine ⟨fun hmin ↦ ?_, ?_⟩
    · have hγ₀_pos : ∀ i, 0 < γ₀ i := by
        by_contra hnot; have hle := hmin (0, WithLp.toLp 2 fun _ ↦ μ)
        rw [logBarrier_of_pos_not_pos hμ_pos hnot, EReal.coe_add_top, EReal.top_add_coe,
          logBarrier_of_pos hμ_pos (fun _ ↦ hμ_pos), top_le_iff] at hle
        exact (EReal.add_ne_top (EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _))
          (EReal.coe_ne_top _)) hle
      have hmin_r : ∀ x ∈ {u : Euc p × Euc q | ∀ i, 0 < u.2 i},
          (L β₀ γ₀ + couplingQuad η (β₀ - w.1) (γ₀ - w.2)) + (-μ * ∑ i, Real.log (γ₀ i / μ)) ≤
            (L x.1 x.2 + couplingQuad η (x.1 - w.1) (x.2 - w.2)) +
              (-μ * ∑ i, Real.log (x.2 i / μ)) := fun x hx ↦ by
        have hle := hmin x
        rw [logBarrier_of_pos hμ_pos hγ₀_pos, logBarrier_of_pos hμ_pos hx, ereal_coe_add₃_le] at hle
        linarith
      obtain ⟨hg₁, hg₂⟩ := (min_openPos_iff hγ₀_pos hconv_pos (hf_pos hγ₀_pos)).mp hmin_r
      refine ⟨fun i ↦ (hγ₀_pos i).le, WithLp.toLp 2 fun i : Fin q ↦ μ / γ₀ i,
        fun i ↦ div_nonneg hμ_pos.le (hγ₀_pos i).le,
        (kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mpr
          ⟨hg₁, ?_, fun i ↦ div_mul_cancel₀ μ (hγ₀_pos i).ne'⟩⟩
      ext i; have hi := congrArg (fun u : Euc q ↦ u i) hg₂
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, neg_div] at hi ⊢; linarith
    · rintro ⟨hγ₀, v₀, hv₀, hG⟩ x
      obtain ⟨hγ₀_pos, rfl⟩ := kktMultiplier_eq_neg_grad_logBarrier_of_pos hμ_pos hγ₀ hv₀ hG
      obtain ⟨hg₁, hv_eq, _⟩ := (kktSystemMap_eq_zero_iff _ _ _ _ _ _ _ _ _).mp hG
      have hg₂ : gGamma β₀ γ₀ + η • (γ₀ - w.2) +
          (WithLp.toLp 2 fun i : Fin q ↦ -μ / γ₀ i) = 0 := by
        ext i; have hi := congrArg (fun u : Euc q ↦ u i) hv_eq
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.zero_apply, neg_div] at hi ⊢; linarith
      by_cases hx : ∀ i, 0 < x.2 i
      · have hxy := (min_openPos_iff hγ₀_pos hconv_pos (hf_pos hγ₀_pos)).mpr ⟨hg₁, hg₂⟩ x hx
        rw [logBarrier_of_pos hμ_pos hγ₀_pos, logBarrier_of_pos hμ_pos hx, ereal_coe_add₃_le]
        linarith
      · rw [logBarrier_of_pos_not_pos hμ_pos hx,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), EReal.top_add_coe]; exact le_top

/-! ### Fréchet Derivative, Smoothness, and Block Jacobian of `kktSystemMap` -/

private noncomputable def hadamardDerivCLM {q : ℕ} (γ₀ v₀ : Euc q) : (Euc q × Euc q) →L[ℝ] Euc q :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin q ↦
      (v₀ i) • (EuclideanSpace.proj i : Euc q →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ _ _) +
        (γ₀ i) • (EuclideanSpace.proj i : Euc q →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Joint Fréchet derivative linear operator of `kktSystemMap` at `(z₀, w₀)`. -/
noncomputable def fderivKktSystemMap {p q : ℕ} (dgBeta : (Euc p × Euc q) →L[ℝ] Euc p)
    (dgGamma : (Euc p × Euc q) →L[ℝ] Euc q) (η : ℝ) (z₀ : Euc p × Euc q × Euc q) :
    ((Euc p × Euc q × Euc q) × (Euc p × Euc q)) →L[ℝ] (Euc p × Euc q × Euc q) :=
  let πz := ContinuousLinearMap.fst ℝ (Euc p × Euc q × Euc q) (Euc p × Euc q)
  let πw := ContinuousLinearMap.snd ℝ (Euc p × Euc q × Euc q) (Euc p × Euc q)
  let πβ := (ContinuousLinearMap.fst ℝ _ _).comp πz
  let πγv := (ContinuousLinearMap.snd ℝ _ _).comp πz
  let πγ := (ContinuousLinearMap.fst ℝ _ _).comp πγv
  let πv := (ContinuousLinearMap.snd ℝ _ _).comp πγv
  (dgBeta.comp (πβ.prod πγ) + η • (πβ - (ContinuousLinearMap.fst ℝ _ _).comp πw)).prod
    ((dgGamma.comp (πβ.prod πγ) + η • (πγ - (ContinuousLinearMap.snd ℝ _ _).comp πw) - πv).prod
      ((hadamardDerivCLM z₀.2.1 z₀.2.2).comp πγv))

/-- Evaluation of `fderivKktSystemMap` on a perturbation `(dz, dw)`. -/
@[simp, grind =] theorem fderivKktSystemMap_apply {p q : ℕ} (dgBeta : (Euc p × Euc q) →L[ℝ] Euc p)
    (dgGamma : (Euc p × Euc q) →L[ℝ] Euc q) (η : ℝ) (z₀ dz : Euc p × Euc q × Euc q)
    (dw : Euc p × Euc q) :
    fderivKktSystemMap dgBeta dgGamma η z₀ (dz, dw) =
      (dgBeta (dz.1, dz.2.1) + η • (dz.1 - dw.1),
       dgGamma (dz.1, dz.2.1) + η • (dz.2.1 - dw.2) - dz.2.2,
       WithLp.toLp 2 fun i : Fin q ↦ z₀.2.2 i * dz.2.1 i + z₀.2.1 i * dz.2.2 i) := by
  ext <;> simp [fderivKktSystemMap, hadamardDerivCLM]

/-- Partial Fréchet derivative linear operator of `kktSystemMap` with respect to `z = (β, γ, v)`. -/
noncomputable def fderivKktSystemMapLeft {p q : ℕ} (dgBeta : (Euc p × Euc q) →L[ℝ] Euc p)
    (dgGamma : (Euc p × Euc q) →L[ℝ] Euc q) (η : ℝ) (z₀ : Euc p × Euc q × Euc q) :
    (Euc p × Euc q × Euc q) →L[ℝ] (Euc p × Euc q × Euc q) :=
  (fderivKktSystemMap dgBeta dgGamma η z₀).comp (ContinuousLinearMap.inl ℝ _ _)

/-- Evaluation of `fderivKktSystemMapLeft` on a perturbation `dz = (dβ, dγ, dv)`. -/
@[simp, grind =] theorem fderivKktSystemMapLeft_apply {p q : ℕ}
    (dgBeta : (Euc p × Euc q) →L[ℝ] Euc p) (dgGamma : (Euc p × Euc q) →L[ℝ] Euc q) (η : ℝ)
    (z₀ dz : Euc p × Euc q × Euc q) :
    fderivKktSystemMapLeft dgBeta dgGamma η z₀ dz =
      (dgBeta (dz.1, dz.2.1) + η • dz.1, dgGamma (dz.1, dz.2.1) + η • dz.2.1 - dz.2.2,
       WithLp.toLp 2 fun i : Fin q ↦ z₀.2.2 i * dz.2.1 i + z₀.2.1 i * dz.2.2 i) := by
  simp [fderivKktSystemMapLeft]

private lemma hasStrictFDerivAt_hadamardSub {p q : ℕ} (μ : ℝ)
    (z₀ : Euc p × Euc q × Euc q) (w₀ : Euc p × Euc q) :
    HasStrictFDerivAt
      (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦
        (WithLp.toLp 2 fun i : Fin q ↦ u.1.2.2 i * u.1.2.1 i - μ : Euc q))
      ((hadamardDerivCLM z₀.2.1 z₀.2.2).comp
        ((ContinuousLinearMap.snd ℝ (Euc p) (Euc q × Euc q)).comp
          (ContinuousLinearMap.fst ℝ (Euc p × Euc q × Euc q) (Euc p × Euc q)))) (z₀, w₀) := by
  rw [hasStrictFDerivAt_euclidean]; intro i
  let πγv := (ContinuousLinearMap.snd ℝ (Euc p) (Euc q × Euc q)).comp
    (ContinuousLinearMap.fst ℝ (Euc p × Euc q × Euc q) (Euc p × Euc q))
  let proj : Euc q →L[ℝ] ℝ := EuclideanSpace.proj i
  have hv_i := (proj.comp ((ContinuousLinearMap.snd ℝ (Euc q) (Euc q)).comp πγv)).hasStrictFDerivAt
    (x := (z₀, w₀))
  have hγ_i := (proj.comp ((ContinuousLinearMap.fst ℝ (Euc q) (Euc q)).comp πγv)).hasStrictFDerivAt
    (x := (z₀, w₀))
  convert (hv_i.mul hγ_i).sub_const μ using 1
  · rfl
  · apply ContinuousLinearMap.ext; rintro ⟨dz, dw⟩; simp [hadamardDerivCLM, proj, πγv]

/-- Joint strict Fréchet differentiability of `kktSystemMap` when `(gBeta, gGamma)` are strictly
Fréchet differentiable at `(z₀.1, z₀.2.1)`. -/
theorem hasStrictFDerivAt_kktSystemMap {p q : ℕ} {gBeta : Euc p → Euc q → Euc p}
    {gGamma : Euc p → Euc q → Euc q} {dgBeta : (Euc p × Euc q) →L[ℝ] Euc p}
    {dgGamma : (Euc p × Euc q) →L[ℝ] Euc q} (η μ : ℝ) {z₀ : Euc p × Euc q × Euc q}
    (w₀ : Euc p × Euc q)
    (hgBeta : HasStrictFDerivAt (fun x : Euc p × Euc q ↦ gBeta x.1 x.2) dgBeta (z₀.1, z₀.2.1))
    (hgGamma : HasStrictFDerivAt (fun x : Euc p × Euc q ↦ gGamma x.1 x.2) dgGamma (z₀.1, z₀.2.1)) :
    HasStrictFDerivAt
      (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦ kktSystemMap gBeta gGamma η μ u.1 u.2)
      (fderivKktSystemMap dgBeta dgGamma η z₀) (z₀, w₀) := by
  have hu := hasStrictFDerivAt_id (𝕜 := ℝ) (z₀, w₀); have hβγ := hu.fst.fst.prodMk hu.fst.snd.fst
  have h1 := (hgBeta.comp (z₀, w₀) hβγ).add ((hu.fst.fst.sub hu.snd.fst).const_smul η)
  have h2 := ((hgGamma.comp (z₀, w₀) hβγ).add
    ((hu.fst.snd.fst.sub hu.snd.snd).const_smul η)).sub hu.fst.snd.snd
  exact h1.prodMk (h2.prodMk (hasStrictFDerivAt_hadamardSub μ z₀ w₀))

/-- Joint Fréchet differentiability of `kktSystemMap` when `(gBeta, gGamma)` are Fréchet
differentiable at `(z₀.1, z₀.2.1)`. -/
theorem hasFDerivAt_kktSystemMap {p q : ℕ} {gBeta : Euc p → Euc q → Euc p}
    {gGamma : Euc p → Euc q → Euc q} {dgBeta : (Euc p × Euc q) →L[ℝ] Euc p}
    {dgGamma : (Euc p × Euc q) →L[ℝ] Euc q} (η μ : ℝ) {z₀ : Euc p × Euc q × Euc q}
    (w₀ : Euc p × Euc q)
    (hgBeta : HasFDerivAt (fun x : Euc p × Euc q ↦ gBeta x.1 x.2) dgBeta (z₀.1, z₀.2.1))
    (hgGamma : HasFDerivAt (fun x : Euc p × Euc q ↦ gGamma x.1 x.2) dgGamma (z₀.1, z₀.2.1)) :
    HasFDerivAt
      (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦ kktSystemMap gBeta gGamma η μ u.1 u.2)
      (fderivKktSystemMap dgBeta dgGamma η z₀) (z₀, w₀) := by
  have hu := hasFDerivAt_id (𝕜 := ℝ) (z₀, w₀); have hβγ := hu.fst.fst.prodMk hu.fst.snd.fst
  have h1 := (hgBeta.comp (z₀, w₀) hβγ).add ((hu.fst.fst.sub hu.snd.fst).const_smul η)
  have h2 := ((hgGamma.comp (z₀, w₀) hβγ).add
    ((hu.fst.snd.fst.sub hu.snd.snd).const_smul η)).sub hu.fst.snd.snd
  exact h1.prodMk (h2.prodMk (hasStrictFDerivAt_hadamardSub μ z₀ w₀).hasFDerivAt)

/-- Partial Fréchet differentiability of `z ↦ kktSystemMap gBeta gGamma η μ z w₀` at `z₀`. -/
theorem hasFDerivAt_kktSystemMap_left {p q : ℕ} {gBeta : Euc p → Euc q → Euc p}
    {gGamma : Euc p → Euc q → Euc q} {dgBeta : (Euc p × Euc q) →L[ℝ] Euc p}
    {dgGamma : (Euc p × Euc q) →L[ℝ] Euc q} (η μ : ℝ) {z₀ : Euc p × Euc q × Euc q}
    (w₀ : Euc p × Euc q)
    (hgBeta : HasFDerivAt (fun x : Euc p × Euc q ↦ gBeta x.1 x.2) dgBeta (z₀.1, z₀.2.1))
    (hgGamma : HasFDerivAt (fun x : Euc p × Euc q ↦ gGamma x.1 x.2) dgGamma (z₀.1, z₀.2.1)) :
    HasFDerivAt (fun z ↦ kktSystemMap gBeta gGamma η μ z w₀)
      (fderivKktSystemMapLeft dgBeta dgGamma η z₀) z₀ := by
  convert (hasFDerivAt_kktSystemMap η μ w₀ hgBeta hgGamma).comp z₀
    ((hasFDerivAt_id (𝕜 := ℝ) z₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) w₀ z₀)) using 1
  · rfl
  · apply ContinuousLinearMap.ext; intro dz; simp [fderivKktSystemMapLeft]

/-- $C^n$ smoothness (for any `n : WithTop ℕ∞`, including $C^1$ and $C^\infty$) of `kktSystemMap`
at `(z₀, w₀)` whenever `(gBeta, gGamma)` are $C^n$ at `(z₀.1, z₀.2.1)`. -/
theorem contDiffAt_kktSystemMap {p q : ℕ} {n : WithTop ℕ∞} {gBeta : Euc p → Euc q → Euc p}
    {gGamma : Euc p → Euc q → Euc q} (η μ : ℝ) {z₀ : Euc p × Euc q × Euc q} (w₀ : Euc p × Euc q)
    (hgBeta : ContDiffAt ℝ n (fun x : Euc p × Euc q ↦ gBeta x.1 x.2) (z₀.1, z₀.2.1))
    (hgGamma : ContDiffAt ℝ n (fun x : Euc p × Euc q ↦ gGamma x.1 x.2) (z₀.1, z₀.2.1)) :
    ContDiffAt ℝ n
      (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦ kktSystemMap gBeta gGamma η μ u.1 u.2)
      (z₀, w₀) := by
  have hu : ContDiffAt ℝ n id (z₀, w₀) := contDiffAt_id
  have hβγ := hu.fst.fst.prodMk hu.fst.snd.fst
  have h1 := (hgBeta.comp (z₀, w₀) hβγ).add ((hu.fst.fst.sub hu.snd.fst).const_smul η)
  have h2 := ((hgGamma.comp (z₀, w₀) hβγ).add
    ((hu.fst.snd.fst.sub hu.snd.snd).const_smul η)).sub hu.fst.snd.snd
  have h3 : ContDiffAt ℝ n (fun u : (Euc p × Euc q × Euc q) × (Euc p × Euc q) ↦
      (WithLp.toLp 2 fun i : Fin q ↦ u.1.2.2 i * u.1.2.1 i - μ : Euc q)) (z₀, w₀) := by
    rw [contDiffAt_euclidean]; intro i; let proj : Euc q →L[ℝ] ℝ := EuclideanSpace.proj i
    exact ((proj.contDiff.contDiffAt.comp (z₀, w₀) hu.fst.snd.snd).mul
      (proj.contDiff.contDiffAt.comp (z₀, w₀) hu.fst.snd.fst)).sub contDiffAt_const
  exact (h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq Filter.EventuallyEq.rfl

/-- Block Jacobian matrix $\nabla_{(\beta,\gamma,v)} G_{\eta,\mu}$ built from a
$(p+q) \times (p+q)$ regularized Hessian block `H`, dual vector `v`, and variance vector `γ`. -/
def jacobianKktSystemMap {p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (γ v : Fin q → ℝ) : Matrix ((Fin p ⊕ Fin q) ⊕ Fin q) ((Fin p ⊕ Fin q) ⊕ Fin q) ℝ :=
  Matrix.fromBlocks H
    (Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ))
    (Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v)) (Matrix.diagonal γ)

/-- Definitional unfolding of `jacobianKktSystemMap`. -/
theorem jacobianKktSystemMap_def {p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (γ v : Fin q → ℝ) :
    jacobianKktSystemMap H γ v = Matrix.fromBlocks H
      (Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ))
      (Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v))
      (Matrix.diagonal γ) := by rfl

/-- Canonical continuous linear equivalence flattening a primal-dual triple `(β, γ, v)` into a
block vector in `EuclideanSpace ℝ ((Fin p ⊕ Fin q) ⊕ Fin q)`. -/
noncomputable def kktTripleEquiv (p q : ℕ) :
    (Euc p × Euc q × Euc q) ≃L[ℝ] EuclideanSpace ℝ ((Fin p ⊕ Fin q) ⊕ Fin q) :=
  (ContinuousLinearEquiv.prodAssoc ℝ (Euc p) (Euc q) (Euc q)).symm.trans
    (((EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p) (κ := Fin q)).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ (Euc q))).trans
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin p ⊕ Fin q) (κ := Fin q)).symm)

/-- Coordinatewise action of `kktTripleEquiv`. -/
@[simp] theorem kktTripleEquiv_apply {p q : ℕ} (β : Euc p) (γ v : Euc q) :
    (kktTripleEquiv p q (β, γ, v)).ofLp = Sum.elim (Sum.elim β.ofLp γ.ofLp) v.ofLp := by
  ext ((i | j) | k) <;> rfl

/-- Coordinatewise action of `(kktTripleEquiv p q).symm`. -/
@[simp] theorem kktTripleEquiv_symm_apply {p q : ℕ}
    (u : EuclideanSpace ℝ ((Fin p ⊕ Fin q) ⊕ Fin q)) :
    (kktTripleEquiv p q).symm u =
      (WithLp.toLp 2 (u.ofLp ∘ Sum.inl ∘ Sum.inl), WithLp.toLp 2 (u.ofLp ∘ Sum.inl ∘ Sum.inr),
       WithLp.toLp 2 (u.ofLp ∘ Sum.inr)) := by rfl

/-- Equivalence between `fderivKktSystemMapLeft` and multiplication by `jacobianKktSystemMap`
under `kktTripleEquiv`. -/
theorem fderivKktSystemMapLeft_eq_jacobian {p q : ℕ} (Hββ : Matrix (Fin p) (Fin p) ℝ)
    (R : Matrix (Fin p) (Fin q) ℝ) (Hγγ : Matrix (Fin q) (Fin q) ℝ) (η : ℝ)
    (z₀ dz : Euc p × Euc q × Euc q) {dgBeta : (Euc p × Euc q) →L[ℝ] Euc p}
    {dgGamma : (Euc p × Euc q) →L[ℝ] Euc q}
    (hdgBeta : ∀ x, dgBeta x = Matrix.toEuclideanLin Hββ x.1 + Matrix.toEuclideanLin R x.2)
    (hdgGamma : ∀ x, dgGamma x = Matrix.toEuclideanLin Rᵀ x.1 + Matrix.toEuclideanLin Hγγ x.2) :
    kktTripleEquiv p q (fderivKktSystemMapLeft dgBeta dgGamma η z₀ dz) =
      Matrix.toEuclideanLin
        (jacobianKktSystemMap (Matrix.fromBlocks (Hββ + η • 1) R Rᵀ (Hγγ + η • 1))
          z₀.2.1 z₀.2.2) (kktTripleEquiv p q dz) := by
  rcases dz with ⟨dβ, dγ, dv⟩; apply PiLp.ext; intro idx
  have hmul : (jacobianKktSystemMap (Matrix.fromBlocks (Hββ + η • 1) R Rᵀ (Hγγ + η • 1))
      z₀.2.1 z₀.2.2) *ᵥ (kktTripleEquiv p q (dβ, dγ, dv)).ofLp =
        (kktTripleEquiv p q (fderivKktSystemMapLeft dgBeta dgGamma η z₀ (dβ, dγ, dv))).ofLp := by
    rw [jacobianKktSystemMap_def, kktTripleEquiv_apply, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.fromBlocks_mulVec,
      Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
      Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      fderivKktSystemMapLeft_apply, hdgBeta, hdgGamma, kktTripleEquiv_apply]
    ext ((i | j) | k)
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; ring
    · simp [Matrix.mulVec_diagonal]
  exact (congrFun hmul idx).symm

/-! ### Schur-Complement Inverse and Invertibility of the KKT Jacobian -/

/-- For a symmetric positive definite $2 \times 2$ block matrix
$H = \begin{bmatrix} H_1 & R \\ R^T & H_2 \end{bmatrix}$, $H^{-1}$ is given by the explicit
$2 \times 2$ Schur-complement block formula. -/
theorem inv_fromBlocks_posDef_eq {p q : ℕ} {H₁ : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin q) ℝ} {H₂ : Matrix (Fin q) (Fin q) ℝ}
    (hH : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef) :
    let S := H₂ - Rᵀ * H₁⁻¹ * R
    (Matrix.fromBlocks H₁ R Rᵀ H₂)⁻¹ =
      Matrix.fromBlocks (H₁⁻¹ + H₁⁻¹ * R * S⁻¹ * Rᵀ * H₁⁻¹) (-(H₁⁻¹ * R * S⁻¹))
        (-(S⁻¹ * Rᵀ * H₁⁻¹)) S⁻¹ := by
  let _ : Invertible H₁ := (hH.submatrix Sum.inl_injective).isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks H₁ R Rᵀ H₂) := hH.isUnit.invertible
  let _ : Invertible (H₂ - Rᵀ * ⅟H₁ * R) := Matrix.invertibleOfFromBlocks₁₁Invertible H₁ R Rᵀ H₂
  simpa only [Matrix.invOf_eq_nonsing_inv] using Matrix.invOf_fromBlocks₁₁_eq H₁ R Rᵀ H₂

/-- Positive definiteness of the Schur complement $H_2 - R^T H_1^{-1} R$ when
$H = \begin{bmatrix} H_1 & R \\ R^T & H_2 \end{bmatrix}$ is positive definite. -/
theorem posDef_schurComplement_of_posDef {p q : ℕ} {H₁ : Matrix (Fin p) (Fin p) ℝ}
    {R : Matrix (Fin p) (Fin q) ℝ} {H₂ : Matrix (Fin q) (Fin q) ℝ}
    (hH : (Matrix.fromBlocks H₁ R Rᵀ H₂).PosDef) : (H₂ - Rᵀ * H₁⁻¹ * R).PosDef := by
  have h22 : ((Matrix.fromBlocks H₁ R Rᵀ H₂)⁻¹).toBlocks₂₂ = (H₂ - Rᵀ * H₁⁻¹ * R)⁻¹ := by
    rw [inv_fromBlocks_posDef_eq hH, Matrix.toBlocks_fromBlocks₂₂]
  have hpos_inv : ((Matrix.fromBlocks H₁ R Rᵀ H₂)⁻¹).toBlocks₂₂.PosDef :=
    hH.inv.submatrix Sum.inr_injective
  rwa [h22, Matrix.posDef_inv_iff] at hpos_inv

/-- Explicit Schur-complement block inverse matrix for $\nabla_{(\beta,\gamma,v)} G_{\eta,\mu}$
in terms of $\hat R := (H^{-1})_{12}$, $\hat H_2 := (H^{-1})_{22}$, and
$(D(\gamma) + D(v) \hat H_2)^{-1}$. -/
noncomputable def kktSystemInverseMatrix {p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (γ v : Fin q → ℝ) : Matrix ((Fin p ⊕ Fin q) ⊕ Fin q) ((Fin p ⊕ Fin q) ⊕ Fin q) ℝ :=
  let colBlock := Matrix.fromRows (H⁻¹).toBlocks₁₂ (H⁻¹).toBlocks₂₂
  let rowBlock := Matrix.fromCols (H⁻¹).toBlocks₁₂ᵀ (H⁻¹).toBlocks₂₂
  let Sinv := (Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂)⁻¹
  Matrix.fromBlocks (H⁻¹ - colBlock * Sinv * Matrix.diagonal v * rowBlock) (colBlock * Sinv)
    (-(Sinv * Matrix.diagonal v * rowBlock)) Sinv

/-- Definitional unfolding of `kktSystemInverseMatrix`. -/
theorem kktSystemInverseMatrix_def {p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (γ v : Fin q → ℝ) :
    kktSystemInverseMatrix H γ v =
      let colBlock := Matrix.fromRows (H⁻¹).toBlocks₁₂ (H⁻¹).toBlocks₂₂
      let rowBlock := Matrix.fromCols (H⁻¹).toBlocks₁₂ᵀ (H⁻¹).toBlocks₂₂
      let Sinv := (Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂)⁻¹
      Matrix.fromBlocks (H⁻¹ - colBlock * Sinv * Matrix.diagonal v * rowBlock) (colBlock * Sinv)
        (-(Sinv * Matrix.diagonal v * rowBlock)) Sinv := by rfl

private lemma inv_mul_fromRows_zero_neg_one {p q : ℕ}
    (M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) :
    M * Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ) =
      -Matrix.fromRows M.toBlocks₁₂ M.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [Matrix.fromBlocks_mul_fromRows]; simp [Matrix.fromRows_neg]

private lemma fromCols_zero_diag_mul_symm {p q : ℕ}
    {M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hM : M.IsSymm) (v : Fin q → ℝ) :
    Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v) * M =
      Matrix.diagonal v * Matrix.fromCols M.toBlocks₁₂ᵀ M.toBlocks₂₂ := by
  have h21 : M.toBlocks₂₁ = M.toBlocks₁₂ᵀ := by
    conv_lhs => rw [← hM.eq, ← Matrix.fromBlocks_toBlocks M, Matrix.fromBlocks_transpose,
      Matrix.toBlocks_fromBlocks₂₁]
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [Matrix.fromCols_mul_fromBlocks, h21, Matrix.mul_fromCols]; simp

private lemma schurComplement_kkt_eq {p q : ℕ} (H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ)
    (γ v : Fin q → ℝ) :
    Matrix.diagonal γ -
        Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v) * H⁻¹ *
          Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ) =
      Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂ := by
  rw [Matrix.mul_assoc, inv_mul_fromRows_zero_neg_one, Matrix.mul_neg,
    Matrix.fromCols_mul_fromRows]; simp [sub_neg_eq_add]

/-- Necessary and sufficient condition for invertibility of the KKT Jacobian:
for symmetric positive definite `H` and entrywise nonnegative `γ, v : Fin q → ℝ`,
`jacobianKktSystemMap H γ v` is invertible (`IsUnit`) if and only if strict complementary
slackness `StrictComplementarySlackness γ v` holds. -/
theorem isUnit_jacobianKktSystemMap_iff {p q : ℕ}
    {H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hH : H.PosDef)
    {γ v : Fin q → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i) :
    IsUnit (jacobianKktSystemMap H γ v) ↔ StrictComplementarySlackness γ v := by
  let _ : Invertible H := hH.isUnit.invertible
  refine ⟨fun hM i ↦ ?_, fun hscs ↦ ?_⟩
  · have hS : IsUnit (Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂) := by
      rw [jacobianKktSystemMap_def, Matrix.isUnit_fromBlocks_iff_of_invertible₁₁] at hM
      simpa only [Matrix.invOf_eq_nonsing_inv, schurComplement_kkt_eq] using hM
    by_contra hnot
    have hvi : v i = 0 := by linarith [not_lt.mp hnot, hv i, hγ i]
    have hγi : γ i = 0 := by linarith [not_lt.mp hnot, hv i, hγ i]
    have hrow : (Pi.single i (1 : ℝ)) ᵥ*
        (Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂) = 0 := by
      ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      rcases eq_or_ne i j with rfl | hij
      · simp [Matrix.diagonal_mul, hvi, hγi]
      · simp [Matrix.diagonal_mul, hvi, Matrix.diagonal_apply_ne _ hij]
    have hzero : (Pi.single i (1 : ℝ) : Fin q → ℝ) = 0 :=
      Matrix.vecMul_injective_of_isUnit hS (hrow.trans (Matrix.zero_vecMul _).symm)
    exact (one_ne_zero (α := ℝ)) (by simpa using congrFun hzero i)
  · rw [← Matrix.mulVec_injective_iff_isUnit]; intro u₁ u₂ hu
    suffices u₁ - u₂ = 0 by exact sub_eq_zero.mp this
    have hker : jacobianKktSystemMap H γ v *ᵥ (u₁ - u₂) = 0 := by
      rw [Matrix.mulVec_sub, hu, sub_self]
    set u := u₁ - u₂; let x : Fin p ⊕ Fin q → ℝ := u ∘ Sum.inl; let t : Fin q → ℝ := u ∘ Sum.inr
    have hu_eq : u = Sum.elim x t := (Sum.elim_comp_inl_inr u).symm
    rw [hu_eq, jacobianKktSystemMap_def, Matrix.fromBlocks_mulVec] at hker
    have h1 : H *ᵥ x +
        Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ) *ᵥ t = 0 :=
      funext fun idx ↦ by simpa using congrFun hker (Sum.inl idx)
    have h2 : Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v) *ᵥ x +
        Matrix.diagonal γ *ᵥ t = 0 := funext fun i ↦ by simpa using congrFun hker (Sum.inr i)
    have hHx : H *ᵥ x = Sum.elim (0 : Fin p → ℝ) t := by
      rw [Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec] at h1
      ext (i | j)
      · simpa using congrFun h1 (Sum.inl i)
      · have hj := congrFun h1 (Sum.inr j)
        simp only [Pi.add_apply, Sum.elim_inr, Pi.neg_apply, Pi.zero_apply] at hj ⊢; linarith
    let s : Fin q → ℝ := x ∘ Sum.inr
    have hst_nonpos : ∀ i : Fin q, s i * t i ≤ 0 := fun i ↦ by
      have hi := congrFun h2 i
      have hvs : (Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v) *ᵥ x) i =
          v i * s i := by
        rw [Matrix.fromCols_mulVec, Matrix.zero_mulVec, zero_add, Matrix.mulVec_diagonal]
      rw [Pi.add_apply, hvs, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
      have hid : (v i + γ i) * (s i * t i) + γ i * t i ^ 2 + v i * s i ^ 2 =
          (v i * s i + γ i * t i) * (s i + t i) := by ring
      rw [hi, zero_mul] at hid
      exact nonpos_of_mul_nonpos_right
        (by linarith [mul_nonneg (hγ i) (sq_nonneg (t i)), mul_nonneg (hv i) (sq_nonneg (s i))])
        (hscs i)
    have hquad_le : dotProduct x (H *ᵥ x) ≤ 0 := by
      rw [hHx, Matrix.dotProduct_block]
      simpa [s, dotProduct] using Finset.sum_nonpos fun i _ ↦ hst_nonpos i
    have hx_zero : x = 0 := by
      by_contra hx_ne
      linarith [show 0 < dotProduct x (H *ᵥ x) by
        simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx_ne]
    have ht_zero : t = 0 := by
      rw [hx_zero, Matrix.mulVec_zero] at hHx
      exact funext fun i ↦ (congrFun hHx (Sum.inr i)).symm
    rw [hu_eq, hx_zero, ht_zero]; ext (idx | i) <;> rfl

/-- Invertibility characterization for the Schur complement $D(\gamma) + D(v) (H^{-1})_{22}$. -/
theorem isUnit_schurComplementKkt_iff {p q : ℕ}
    {H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hH : H.PosDef)
    {γ v : Fin q → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i) :
    IsUnit (Matrix.diagonal γ + Matrix.diagonal v * (H⁻¹).toBlocks₂₂) ↔
      StrictComplementarySlackness γ v := by
  let _ : Invertible H := hH.isUnit.invertible
  rw [← isUnit_jacobianKktSystemMap_iff hH hγ hv, jacobianKktSystemMap_def,
    Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, Matrix.invOf_eq_nonsing_inv,
    schurComplement_kkt_eq]

/-- Automatic invertibility of `jacobianKktSystemMap H γ v` when `0 < μ` and `v i * γ i = μ`. -/
theorem isUnit_jacobianKktSystemMap_of_pos {p q : ℕ}
    {H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hH : H.PosDef)
    {γ v : Fin q → ℝ} {μ : ℝ} (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i)
    (hμ : 0 < μ) (hcompl : ∀ i, v i * γ i = μ) : IsUnit (jacobianKktSystemMap H γ v) :=
  (isUnit_jacobianKktSystemMap_iff hH hγ hv).mpr
    (strictComplementarySlackness_of_mul_eq_pos hγ hv hμ hcompl).2.2

/-- Explicit inverse formula: when `H` is symmetric positive definite, `γ, v ≥ 0`, and strict
complementary slackness holds, `(jacobianKktSystemMap H γ v)⁻¹` equals
`kktSystemInverseMatrix H γ v`. -/
theorem inv_jacobianKktSystemMap_eq {p q : ℕ}
    {H : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ} (hH : H.PosDef)
    {γ v : Fin q → ℝ} (hγ : ∀ i, 0 ≤ γ i) (hv : ∀ i, 0 ≤ v i)
    (hscs : StrictComplementarySlackness γ v) :
    (jacobianKktSystemMap H γ v)⁻¹ = kktSystemInverseMatrix H γ v := by
  let A := Matrix.fromRows (0 : Matrix (Fin p) (Fin q) ℝ) (-1 : Matrix (Fin q) (Fin q) ℝ)
  let Bt := Matrix.fromCols (0 : Matrix (Fin q) (Fin p) ℝ) (Matrix.diagonal v)
  have hM : IsUnit (jacobianKktSystemMap H γ v) :=
    (isUnit_jacobianKktSystemMap_iff hH hγ hv).mpr hscs
  let _ : Invertible H := hH.isUnit.invertible
  let _ : Invertible (Matrix.fromBlocks H A Bt (Matrix.diagonal γ)) := hM.invertible
  let _ : Invertible (Matrix.diagonal γ - Bt * ⅟H * A) :=
    Matrix.invertibleOfFromBlocks₁₁Invertible H A Bt (Matrix.diagonal γ)
  have hinv := Matrix.invOf_fromBlocks₁₁_eq H A Bt (Matrix.diagonal γ)
  simp only [Matrix.invOf_eq_nonsing_inv] at hinv; rw [schurComplement_kkt_eq H γ v] at hinv
  have hHinv_symm : (H⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hH.isHermitian.isSymm.eq]
  have hA : H⁻¹ * A = -Matrix.fromRows (H⁻¹).toBlocks₁₂ (H⁻¹).toBlocks₂₂ :=
    inv_mul_fromRows_zero_neg_one H⁻¹
  have hBt : Bt * H⁻¹ = Matrix.diagonal v * Matrix.fromCols (H⁻¹).toBlocks₁₂ᵀ (H⁻¹).toBlocks₂₂ :=
    fromCols_zero_diag_mul_symm hHinv_symm v
  rw [jacobianKktSystemMap_def]; change (Matrix.fromBlocks H A Bt (Matrix.diagonal γ))⁻¹ = _
  rw [hinv, kktSystemInverseMatrix_def]
  simp only [hA, hBt, Matrix.neg_mul, neg_neg, sub_eq_add_neg, Matrix.mul_assoc]

end Papers.arxiv_2209_10575
