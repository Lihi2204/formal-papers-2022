/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lian Hu, Songxiao Li, Rong Yang,
   "Generalized weighted composition operators on weighted Hardy spaces", arXiv:2204.10489,
   https://arxiv.org/abs/2204.10489. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Basic
public import PaperLib.Analysis.Complex.WeightedHardy.Composition
public import PaperLib.Analysis.Complex.WeightedHardy.ReproducingKernel
public import PaperLib.Analysis.Complex.WeightedHardy.WeightSequence
public import PaperLib.Analysis.OperatorTheory.ComplexSymmetric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Definitions and Adjoint Kernel Identity for Generalized Weighted Composition Operators

Sets up the canonical objects for Lian Hu, Songxiao Li, and Rong Yang,
"Generalized weighted composition operators on weighted Hardy spaces" (`arXiv:2204.10489`):

1. **Weight sequence bridge (`IsPaperWeight`)**: bridges positive weight sequences `β : ℕ → ℝ`
   with `β 0 = 1` and `1 ≤ liminf β(n)^{1/n}` (norm `‖f‖^2 = ∑' n, |a_n|^2 * β(n)^2`) to
   `Complex.IsDiscWeight (fun n ↦ β n ^ 2)` on `Complex.WeightedHardySpace (fun n ↦ β n ^ 2)`.
2. **Generalized conjugation (`genSchwarzConj`)**: constructs $J_w f(z) = \overline{f(w \bar{z})}$
   for `w : Circle` ($|w| = 1$) via `WeightedHardySpace.schwarzConj` and `rotationIso`, proves
   `InnerProductSpace.IsConjugation (genSchwarzConj β w)`, and computes its action on
   reproducing kernels and derivative reproducing kernels.
3. **Generalized weighted composition operator (`genWeightedCompOp`)**: upgrades
   $(D_{m,\psi,\varphi} f)(z) = \psi(z) f^{(m)}(\varphi(z))$ to a bounded linear operator on
   `WeightedHardySpace (fun n ↦ β n ^ 2)` via the sequential closed graph theorem and proves
   Lemma 1 (`lemma1_adjoint_reproducingKernel`):
   $D_{m,\psi,\varphi}^* K_\alpha = \overline{\psi(\alpha)} K_{\varphi(\alpha)}^{[m]}$.
4. **Auxiliary symbol series (`seriesP`, `seriesQ`)**: defines the holomorphic power series
   $p(z)$ and $q(z)$ on `Metric.ball (0 : ℂ) 1` appearing in the symbol characterization.

## Main declarations

* `Papers.arxiv_2204_10489.IsPaperWeight`,
  `Papers.arxiv_2204_10489.IsPaperWeight.isDiscWeight_sq`,
  `Papers.arxiv_2204_10489.isPaperWeight_const_one`.
* `Papers.arxiv_2204_10489.genSchwarzConj`,
  `Papers.arxiv_2204_10489.isConjugation_genSchwarzConj`,
  `Papers.arxiv_2204_10489.genSchwarzConj_reproducingKernel`,
  `Papers.arxiv_2204_10489.genSchwarzConj_derivReproducingKernel`.
* `Papers.arxiv_2204_10489.IsBoundedGenWeightedComp`,
  `Papers.arxiv_2204_10489.genWeightedCompOp`,
  `Papers.arxiv_2204_10489.lemma1_adjoint_reproducingKernel`,
  `Papers.arxiv_2204_10489.lemma1_adjoint_reproducingKernel_apply`.
* `Papers.arxiv_2204_10489.seriesP`, `Papers.arxiv_2204_10489.seriesQ`,
  `Papers.arxiv_2204_10489.hasFPowerSeriesOnBall_seriesP`,
  `Papers.arxiv_2204_10489.seriesQ_eq_mul_seriesP`.

## Source correspondence

In `main.tex` (`arXiv:2204.10489`):
- Section 1 (lines 95–126): `IsPaperWeight`, `genSchwarzConj`, `IsBoundedGenWeightedComp`,
  `genWeightedCompOp`.
-  (lines 141–151): `lemma1_adjoint_reproducingKernel`,
  `lemma1_adjoint_reproducingKernel_apply`.
- ,  (lines 166–172): `seriesP`, `seriesQ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_10489

open Complex Filter Metric Set Topology InnerProductSpace PaperLib
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

/-! ### Weight Sequence Bridge -/

section WeightBridge

/-- A sequence `β : ℕ → ℝ` is a weighted Hardy space weight sequence if `β n > 0` for all `n`,
`β 0 = 1`, and `1 ≤ liminf_{n → ∞} β(n)^{1/n}` in `ℝ≥0∞`. -/
def IsPaperWeight (β : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < β n) ∧ β 0 = 1 ∧
    (1 : ℝ≥0∞) ≤
      Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop

/-- Characterization of `IsPaperWeight`. -/
@[simp, grind =]
theorem isPaperWeight_iff {β : ℕ → ℝ} :
    IsPaperWeight β ↔ (∀ n : ℕ, 0 < β n) ∧ β 0 = 1 ∧
      (1 : ℝ≥0∞) ≤
        Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((β n) ^ ((n : ℝ)⁻¹))) Filter.atTop :=
  Iff.rfl

/-- Every entry of `IsPaperWeight β` is strictly positive. -/
theorem IsPaperWeight.pos {β : ℕ → ℝ} (hβ : IsPaperWeight β) (n : ℕ) : 0 < β n :=
  hβ.1 n

/-- Every entry of `IsPaperWeight β` is nonzero. -/
theorem IsPaperWeight.ne_zero {β : ℕ → ℝ} (hβ : IsPaperWeight β) (n : ℕ) : β n ≠ 0 :=
  (hβ.pos n).ne'

/-- Normalization `β 0 = 1` of `IsPaperWeight β`. -/
theorem IsPaperWeight.zero_eq {β : ℕ → ℝ} (hβ : IsPaperWeight β) : β 0 = 1 :=
  hβ.2.1

/-- If `IsPaperWeight β`, then `n ↦ β n ^ 2` satisfies `Complex.IsDiscWeight`. -/
theorem IsPaperWeight.isDiscWeight_sq {β : ℕ → ℝ} (hβ : IsPaperWeight β) :
    Complex.IsDiscWeight (fun n ↦ β n ^ 2) := by
  have haux : Complex.IsDiscWeight β := ⟨hβ.1, hβ.2.2⟩
  rw [Complex.isDiscWeight_iff_eventually_pow_le]
  refine ⟨fun n ↦ sq_pos_of_pos (hβ.pos n), fun r hr ↦ ?_⟩
  have hsqrt : Real.sqrt r ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg r, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hr.2)⟩
  filter_upwards [(Complex.isDiscWeight_iff_eventually_pow_le.mp haux).2 (Real.sqrt r) hsqrt] with
    n hn
  have hsq : ((Real.sqrt r) ^ n) ^ 2 ≤ β n ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (pow_nonneg hsqrt.1 n), abs_of_pos (hβ.pos n)]; exact hn)
  rwa [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hr.1] at hsq

/-- The constant weight `β n = 1` (classical Hardy space $H^2(\mathbb{D})$) satisfies
`IsPaperWeight`. -/
theorem isPaperWeight_const_one : IsPaperWeight (fun _ : ℕ ↦ (1 : ℝ)) :=
  ⟨fun _ ↦ zero_lt_one, rfl, Complex.instIsDiscWeightConstOne.one_le_liminf_rpow⟩

end WeightBridge

/-! ### Generalized Conjugation $J_w$ -/

section GeneralizedConjugation

private lemma star_coe_circle_mul (w : Circle) : star (w : ℂ) * (w : ℂ) = 1 := by
  have h : ‖(w : ℂ)‖ = 1 := Circle.norm_coe w
  rw [Complex.star_def, Complex.conj_mul', h]
  norm_num

private lemma coe_circle_inv (w : Circle) : ((w⁻¹ : Circle) : ℂ) = star (w : ℂ) := by
  have hmul : ((w⁻¹ * w : Circle) : ℂ) = 1 := by simp
  rw [Circle.coe_mul] at hmul
  calc
    ((w⁻¹ : Circle) : ℂ) = ((w⁻¹ : Circle) : ℂ) * ((w : ℂ) * star (w : ℂ)) := by
      rw [mul_comm (w : ℂ), star_coe_circle_mul, mul_one]
    _ = (((w⁻¹ : Circle) : ℂ) * (w : ℂ)) * star (w : ℂ) := by ring
    _ = star (w : ℂ) := by rw [hmul, one_mul]

/-- Generalized conjugation $J_w f(z) = \overline{f(w \bar{z})}$ on
`WeightedHardySpace (fun n ↦ β n ^ 2)` for `w : Circle` ($|w| = 1$). -/
def genSchwarzConj (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) :
    WeightedHardySpace (fun n ↦ β n ^ 2) ≃ₗᵢ⋆[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2) :=
  (WeightedHardySpace.schwarzConj (fun n ↦ β n ^ 2)).trans
    (WeightedHardySpace.rotationIso (fun n ↦ β n ^ 2) w⁻¹)

/-- Pointwise evaluation `⇑(genSchwarzConj β w f) z = star (⇑f (w * star z))`. -/
@[simp, grind =]
theorem genSchwarzConj_apply (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle)
    (f : WeightedHardySpace (fun n ↦ β n ^ 2)) (z : ℂ) :
    ⇑(genSchwarzConj β w f) z = star (⇑f ((w : ℂ) * star z)) := by
  change ⇑(WeightedHardySpace.rotationIso (fun n ↦ β n ^ 2) w⁻¹
    (WeightedHardySpace.schwarzConj (fun n ↦ β n ^ 2) f)) z = _
  rw [WeightedHardySpace.rotationIso_apply, WeightedHardySpace.schwarzConj_apply,
    coe_circle_inv, star_mul, star_star, mul_comm]

/-- Taylor coefficients of `genSchwarzConj β w f` are `(star w)^n * star (f.coeff n)`. -/
@[simp, grind =]
theorem coeff_genSchwarzConj (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle)
    (f : WeightedHardySpace (fun n ↦ β n ^ 2)) (n : ℕ) :
    (genSchwarzConj β w f).coeff n = (star (w : ℂ)) ^ n * star (f.coeff n) := by
  change (WeightedHardySpace.rotationIso (fun n ↦ β n ^ 2) w⁻¹
    (WeightedHardySpace.schwarzConj (fun n ↦ β n ^ 2) f)).coeff n = _
  rw [WeightedHardySpace.coeff_rotationIso, WeightedHardySpace.coeff_schwarzConj, coe_circle_inv]

/-- `genSchwarzConj β w` is an involutive conjugation (`InnerProductSpace.IsConjugation`). -/
theorem isConjugation_genSchwarzConj (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) :
    InnerProductSpace.IsConjugation (genSchwarzConj β w) := by
  intro f
  refine WeightedHardySpace.ext_coeff fun n ↦ ?_
  rw [coeff_genSchwarzConj, coeff_genSchwarzConj, star_mul, star_pow, star_star, star_star]
  calc
    (star (w : ℂ)) ^ n * (f.coeff n * (w : ℂ) ^ n) =
        (star (w : ℂ) * (w : ℂ)) ^ n * f.coeff n := by rw [mul_pow]; ring
    _ = f.coeff n := by rw [star_coe_circle_mul, one_pow, one_mul]

/-- `genSchwarzConj β w` is its own inverse. -/
@[simp]
theorem genSchwarzConj_symm (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) :
    (genSchwarzConj β w).symm = genSchwarzConj β w :=
  (isConjugation_genSchwarzConj β w).symm_eq

/-- Action of `genSchwarzConj β w` on reproducing kernels:
$J_w K_\alpha = K_{w \bar{\alpha}}$. -/
@[simp]
theorem genSchwarzConj_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle)
    {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    genSchwarzConj β w (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) =
      WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2)
        (by
          rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
          exact mem_ball_zero_iff.mp hα : (w : ℂ) * star α ∈ Metric.ball (0 : ℂ) 1) := by
  refine WeightedHardySpace.ext_coeff fun n ↦ ?_
  rw [coeff_genSchwarzConj, WeightedHardySpace.coeff_reproducingKernel,
    WeightedHardySpace.coeff_reproducingKernel, star_div₀, star_pow, Complex.star_def,
    Complex.conj_conj, Complex.conj_ofReal, map_mul, Complex.conj_conj, mul_pow, mul_div_assoc]

/-- Action of `genSchwarzConj β w` on derivative reproducing kernels:
$J_w K_\alpha^{[m]} = \bar{w}^m K_{w \bar{\alpha}}^{[m]}$. -/
@[simp]
theorem genSchwarzConj_derivReproducingKernel (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (w : Circle) (m : ℕ) {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    genSchwarzConj β w (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hα) =
      ((star (w : ℂ)) ^ m) •
        WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
          (by
            rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
            exact mem_ball_zero_iff.mp hα : (w : ℂ) * star α ∈ Metric.ball (0 : ℂ) 1) := by
  refine WeightedHardySpace.ext_coeff fun n ↦ ?_
  rw [coeff_genSchwarzConj, WeightedHardySpace.coeff_smul,
    WeightedHardySpace.coeff_derivReproducingKernel,
    WeightedHardySpace.coeff_derivReproducingKernel]
  split_ifs with hmn
  · simp only [star_div₀, star_mul, star_pow, Complex.star_def, Complex.conj_conj,
      Complex.conj_ofReal, map_mul, mul_pow]
    have hpow : (starRingEnd ℂ (w : ℂ)) ^ n =
        (starRingEnd ℂ (w : ℂ)) ^ m * (starRingEnd ℂ (w : ℂ)) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hpow]
    ring
  · simp

end GeneralizedConjugation

/-! ### Generalized Weighted Composition Operators and Lemma 1 -/

section GenWeightedComp

/-- `IsBoundedGenWeightedComp β m ψ φ` asserts that the generalized weighted composition map
$f \mapsto \psi \cdot (f^{(m)} \circ \varphi)$ maps `WeightedHardySpace (fun n ↦ β n ^ 2)`
into itself on `Metric.ball (0 : ℂ) 1`. -/
def IsBoundedGenWeightedComp (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ) : Prop :=
  ∀ f : WeightedHardySpace (fun n ↦ β n ^ 2),
    ∃ g : WeightedHardySpace (fun n ↦ β n ^ 2),
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ⇑g z = ψ z * iteratedDeriv m (DFunLike.coe f) (φ z)

/-- Characterization of `IsBoundedGenWeightedComp`. -/
@[simp, grind =]
theorem isBoundedGenWeightedComp_iff (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    {m : ℕ} {ψ φ : ℂ → ℂ} :
    IsBoundedGenWeightedComp β m ψ φ ↔
      ∀ f : WeightedHardySpace (fun n ↦ β n ^ 2),
        ∃ g : WeightedHardySpace (fun n ↦ β n ^ 2),
          ∀ z ∈ Metric.ball (0 : ℂ) 1, ⇑g z = ψ z * iteratedDeriv m (DFunLike.coe f) (φ z) :=
  Iff.rfl

private lemma seqClosedGraph_genWeightedComp (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (L : WeightedHardySpace (fun n ↦ β n ^ 2) →ₗ[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2))
    (hL : ∀ f : WeightedHardySpace (fun n ↦ β n ^ 2), ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ⇑(L f) z = ψ z * iteratedDeriv m (DFunLike.coe f) (φ z)) :
    ∀ (u : ℕ → WeightedHardySpace (fun n ↦ β n ^ 2))
      (f g : WeightedHardySpace (fun n ↦ β n ^ 2)),
      Tendsto u atTop (𝓝 f) → Tendsto (L ∘ u) atTop (𝓝 g) → g = L f := by
  intro u f g hu hLu
  refine WeightedHardySpace.ext fun z hz ↦ ?_
  have hlim_lhs : Tendsto (fun n : ℕ ↦ ⇑(L (u n)) z) atTop (𝓝 (⇑g z)) := by
    simpa only [Function.comp_def, WeightedHardySpace.evalCLM_apply] using
      ((WeightedHardySpace.evalCLM (fun n ↦ β n ^ 2) hz).continuous.tendsto g).comp hLu
  have hlim_rhs : Tendsto (fun n : ℕ ↦ ψ z * iteratedDeriv m (DFunLike.coe (u n)) (φ z)) atTop
      (𝓝 (ψ z * iteratedDeriv m (DFunLike.coe f) (φ z))) :=
    tendsto_const_nhds.mul
      (by
        simpa only [Function.comp_def, WeightedHardySpace.iteratedDerivCLM_apply] using
          ((WeightedHardySpace.iteratedDerivCLM (fun n ↦ β n ^ 2) m (hφ hz)).continuous.tendsto
            f).comp hu)
  have hlim_eq : (fun n : ℕ ↦ ⇑(L (u n)) z) =
      fun n : ℕ ↦ ψ z * iteratedDeriv m (DFunLike.coe (u n)) (φ z) :=
    funext fun n ↦ hL (u n) z hz
  rw [hlim_eq] at hlim_lhs
  exact (tendsto_nhds_unique hlim_lhs hlim_rhs).trans (hL f z hz).symm

/-- The bounded generalized weighted composition operator
$(D_{m,\psi,\varphi} f)(z) = \psi(z)\,f^{(m)}(\varphi(z))$ on
`WeightedHardySpace (fun n ↦ β n ^ 2)`, constructed via the sequential closed graph theorem. -/
def genWeightedCompOp (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ) (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ) :
    WeightedHardySpace (fun n ↦ β n ^ 2) →L[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2) :=
  let L : WeightedHardySpace (fun n ↦ β n ^ 2) →ₗ[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2) :=
    { toFun := fun f ↦ (hb f).choose
      map_add' := fun f₁ f₂ ↦ WeightedHardySpace.ext fun z hz ↦ by
        have h0 : ⇑(hb (f₁ + f₂)).choose z =
            ψ z * iteratedDeriv m (DFunLike.coe (f₁ + f₂)) (φ z) :=
          (hb (f₁ + f₂)).choose_spec z hz
        have h1 : ⇑(hb f₁).choose z = ψ z * iteratedDeriv m (DFunLike.coe f₁) (φ z) :=
          (hb f₁).choose_spec z hz
        have h2 : ⇑(hb f₂).choose z = ψ z * iteratedDeriv m (DFunLike.coe f₂) (φ z) :=
          (hb f₂).choose_spec z hz
        rw [WeightedHardySpace.add_apply, h0, h1, h2]
        have hadd : DFunLike.coe (f₁ + f₂) = DFunLike.coe f₁ + DFunLike.coe f₂ :=
          funext fun w ↦ WeightedHardySpace.add_apply f₁ f₂ w
        have hd₁ : ContDiffAt ℂ m (DFunLike.coe f₁) (φ z) :=
          (f₁.analyticOnNhd (φ z) (hφ hz)).contDiffAt.of_le le_top
        have hd₂ : ContDiffAt ℂ m (DFunLike.coe f₂) (φ z) :=
          (f₂.analyticOnNhd (φ z) (hφ hz)).contDiffAt.of_le le_top
        rw [hadd, iteratedDeriv_add hd₁ hd₂, mul_add]
      map_smul' := fun c f ↦ WeightedHardySpace.ext fun z hz ↦ by
        have h0 : ⇑(hb (c • f)).choose z =
            ψ z * iteratedDeriv m (DFunLike.coe (c • f)) (φ z) :=
          (hb (c • f)).choose_spec z hz
        have h1 : ⇑(hb f).choose z = ψ z * iteratedDeriv m (DFunLike.coe f) (φ z) :=
          (hb f).choose_spec z hz
        rw [RingHom.id_apply, WeightedHardySpace.smul_apply, h0, h1]
        have hsmul : DFunLike.coe (c • f) = c • DFunLike.coe f :=
          funext fun w ↦ WeightedHardySpace.smul_apply c f w
        rw [hsmul, iteratedDeriv_const_smul_field]
        ring }
  ContinuousLinearMap.ofSeqClosedGraph (g := L)
    (seqClosedGraph_genWeightedComp β m ψ φ hφ L fun f z hz ↦ (hb f).choose_spec z hz)

/-- Interior evaluation of `genWeightedCompOp` on `Metric.ball (0 : ℂ) 1`. -/
@[simp, grind =]
theorem genWeightedCompOp_apply_of_mem (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (f : WeightedHardySpace (fun n ↦ β n ^ 2)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ⇑(genWeightedCompOp β m ψ φ hφ hb f) z = ψ z * iteratedDeriv m (DFunLike.coe f) (φ z) :=
  (hb f).choose_spec z hz

/-- Outside `Metric.ball (0 : ℂ) 1`, `genWeightedCompOp` vanishes. -/
@[grind =]
theorem genWeightedCompOp_apply_of_notMem (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (f : WeightedHardySpace (fun n ↦ β n ^ 2)) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    ⇑(genWeightedCompOp β m ψ φ hφ hb f) z = 0 :=
  (genWeightedCompOp β m ψ φ hφ hb f).eq_zero_of_notMem hz

/-- Any bounded linear operator `T` acting on `Metric.ball (0 : ℂ) 1` as
`f ↦ ψ * (f^{(m)} ∘ φ)` agrees with `genWeightedCompOp`. -/
theorem eq_genWeightedCompOp (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (T : WeightedHardySpace (fun n ↦ β n ^ 2) →L[ℂ] WeightedHardySpace (fun n ↦ β n ^ 2))
    (hT : ∀ (f : WeightedHardySpace (fun n ↦ β n ^ 2)) {z : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 → ⇑(T f) z = ψ z * iteratedDeriv m (DFunLike.coe f) (φ z)) :
    T = genWeightedCompOp β m ψ φ hφ hb := by
  ext f z hz
  rw [hT f hz, genWeightedCompOp_apply_of_mem β m ψ φ hφ hb f hz]

/-- **Lemma 1**: For any `α ∈ Metric.ball (0 : ℂ) 1`, the adjoint of
$D_{m,\psi,\varphi}$ on $H^2(\beta)$ acts on the reproducing kernel $K_\alpha$ by
$D_{m,\psi,\varphi}^* K_\alpha = \overline{\psi(\alpha)}\,K_{\varphi(\alpha)}^{[m]}$. -/
theorem lemma1_adjoint_reproducingKernel (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (m : ℕ) (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ) {α : ℂ} (hα : α ∈ Metric.ball (0 : ℂ) 1) :
    (genWeightedCompOp β m ψ φ hφ hb).adjoint
        (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα) =
      star (ψ α) • WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m (hφ hα) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, WeightedHardySpace.inner_reproducingKernel_left,
    genWeightedCompOp_apply_of_mem β m ψ φ hφ hb f hα, inner_smul_left, starRingEnd_apply,
    star_star, WeightedHardySpace.inner_derivReproducingKernel_left]

/-- Pointwise evaluation of Lemma 1 at any `z : ℂ`. -/
theorem lemma1_adjoint_reproducingKernel_apply (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) (ψ φ : ℂ → ℂ)
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ) {α : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (z : ℂ) :
    ⇑((genWeightedCompOp β m ψ φ hφ hb).adjoint
        (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) z =
      star (ψ α) *
        DFunLike.coe (WeightedHardySpace.derivReproducingKernel
          (fun n ↦ β n ^ 2) m (hφ hα)) z := by
  rw [lemma1_adjoint_reproducingKernel β m ψ φ hφ hb hα]
  exact WeightedHardySpace.smul_apply _ _ z

end GenWeightedComp

/-! ### Auxiliary Power Series $p(z)$ and $q(z)$ -/

section AuxiliarySeries

/-- Auxiliary power series
$p(z) = \sum_{n=m}^\infty \frac{n!}{(n-m)!} \frac{(\bar{w} a_0 z)^{n-m}}{\beta(n)^2}$
from , indexed by $k = n - m \ge 0$. -/
def seriesP (β : ℕ → ℝ) (m : ℕ) (w a₀ z : ℂ) : ℂ :=
  ∑' k : ℕ, (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
    (star w * a₀ * z) ^ k

/-- Auxiliary power series
$q(z) = \sum_{n=m+1}^\infty \frac{n!}{(n-m-1)!} \frac{\bar{w}^n a_0^{n-m-1} z^{n-m}}{\beta(n)^2}$
from , indexed by $k = n - m - 1 \ge 0$. -/
def seriesQ (β : ℕ → ℝ) (m : ℕ) (w a₀ z : ℂ) : ℂ :=
  ∑' k : ℕ, (((m + 1 + k).factorial : ℂ) /
    ((k.factorial : ℂ) * ((β (m + 1 + k) ^ 2 : ℝ) : ℂ))) *
    (star w) ^ (m + 1 + k) * a₀ ^ k * z ^ (k + 1)

/-- Evaluation of `seriesP` at `z = 0`: $p(0) = m! / \beta(m)^2$. -/
@[simp, grind =]
theorem seriesP_zero (β : ℕ → ℝ) (m : ℕ) (w a₀ : ℂ) :
    seriesP β m w a₀ 0 = (m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ) := by
  unfold seriesP
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
  · rw [mul_zero, zero_pow hk, mul_zero]
  · simp

/-- Evaluation of `seriesQ` at `z = 0`: $q(0) = 0$. -/
@[simp, grind =]
theorem seriesQ_zero (β : ℕ → ℝ) (m : ℕ) (w a₀ : ℂ) :
    seriesQ β m w a₀ 0 = 0 := by
  unfold seriesQ
  exact (tsum_eq_single 0 fun _ _ ↦ by simp).trans (by simp)

/-- When `a₀ = 0`, `seriesP` reduces to the constant `m! / β(m)^2`. -/
@[simp]
theorem seriesP_a0_zero (β : ℕ → ℝ) (m : ℕ) (w z : ℂ) :
    seriesP β m w 0 z = (m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ) := by
  unfold seriesP
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
  · simp [zero_pow hk]
  · simp

/-- When `a₀ = 0`, `seriesQ` reduces to `((m+1)! * (star w)^(m+1) / β(m+1)^2) * z`. -/
@[simp]
theorem seriesQ_a0_zero (β : ℕ → ℝ) (m : ℕ) (w z : ℂ) :
    seriesQ β m w 0 z =
      (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ)) * (star w) ^ (m + 1) * z := by
  unfold seriesQ
  refine (tsum_eq_single 0 fun k hk ↦ ?_).trans ?_
  · simp [zero_pow hk]
  · simp

/-- Summability of the defining series of `seriesP` for `‖w‖ ≤ 1`, `‖a₀‖ < 1`, and `‖z‖ < 1`. -/
theorem summable_seriesP {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ z : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun k : ℕ ↦
      (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
        (star w * a₀ * z) ^ k := by
  have hprod_lt : ‖star w * a₀ * z‖ < 1 := by
    have ha₀_lt : ‖a₀‖ < 1 := mem_ball_zero_iff.mp ha₀
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc
      ‖star w * a₀ * z‖ = ‖w‖ * ‖a₀‖ * ‖z‖ := by rw [norm_mul, norm_mul, norm_star]
      _ ≤ 1 * ‖a₀‖ * 1 := by gcongr
      _ < 1 := by simpa using ha₀_lt
  have hsum := WeightedHardySpace.summable_descFactorial_sq_mul_pow_div
    (fun n ↦ β n ^ 2) m (r := Real.sqrt ‖star w * a₀ * z‖)
    ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hprod_lt)⟩
  refine Summable.of_norm (hsum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_)
  have hβpos : 0 < β (m + k) ^ 2 := IsDiscWeight.pos (β := fun n ↦ β n ^ 2) (m + k)
  have hdesc : ((m + k).descFactorial m : ℝ) = ((m + k).factorial : ℝ) / (k.factorial : ℝ) := by
    rw [Nat.descFactorial_eq_div (Nat.le_add_right m k), Nat.add_sub_cancel_left,
      Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_left k m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  have hpow : (Real.sqrt ‖star w * a₀ * z‖) ^ (2 * k) = ‖star w * a₀ * z‖ ^ k := by
    rw [pow_mul, Real.sq_sqrt (norm_nonneg _)]
  rw [norm_mul, norm_div, norm_mul, _root_.norm_natCast, _root_.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hβpos.le, norm_pow, hpow, ← div_div, ← hdesc, Nat.add_comm k m,
    div_mul_eq_mul_div]
  have hge : (1 : ℝ) ≤ ((m + k).descFactorial m : ℝ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_right m k)
  have h1 : ((m + k).descFactorial m : ℝ) ≤ ((m + k).descFactorial m : ℝ) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg _) k))
    hβpos.le

/-- Power series expansion of `seriesP β m w a₀` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasFPowerSeriesOnBall_seriesP {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) :
    HasFPowerSeriesOnBall (seriesP β m w a₀)
      (FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
        (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
          (star w * a₀) ^ k) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun k : ℕ ↦
    (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
      (star w * a₀) ^ k
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg r.coe_nonneg]
      exact_mod_cast ENNReal.coe_lt_one_iff.mp hr
    refine FormalMultilinearSeries.le_radius_of_summable_norm _
      ((summable_seriesP (β := β) m hw ha₀ hr1).norm.congr fun k ↦ ?_)
    rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
      norm_mul (star w * a₀), mul_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg, ← mul_assoc, ← norm_pow, ← norm_mul]
  have hps : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad
  have hsum : p.sum = seriesP β m w a₀ := by
    funext z
    rw [FormalMultilinearSeries.sum]
    unfold seriesP
    refine tsum_congr fun k ↦ ?_
    simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [mul_pow, mul_assoc]
    ring
  rwa [hsum] at hps

/-- Holomorphicity of `seriesP β m w a₀` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_seriesP {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (seriesP β m w a₀) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
  exact ((hasFPowerSeriesOnBall_seriesP (β := β) m hw ha₀).analyticAt_of_mem
    hmem).differentiableAt.differentiableWithinAt

/-- Factorization `seriesQ β m w a₀ z = (star w)^(m+1) * z * seriesP β (m + 1) w a₀ z`. -/
theorem seriesQ_eq_mul_seriesP (β : ℕ → ℝ) (m : ℕ) (w a₀ z : ℂ) :
    seriesQ β m w a₀ z = (star w) ^ (m + 1) * z * seriesP β (m + 1) w a₀ z := by
  unfold seriesQ seriesP
  rw [← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pow_add, mul_pow, mul_pow, pow_succ]
  ring

/-- Summability of the defining series of `seriesQ` for `‖w‖ ≤ 1`, `‖a₀‖ < 1`, and `‖z‖ < 1`. -/
theorem summable_seriesQ {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ z : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    Summable fun k : ℕ ↦
      (((m + 1 + k).factorial : ℂ) /
        ((k.factorial : ℂ) * ((β (m + 1 + k) ^ 2 : ℝ) : ℂ))) *
        (star w) ^ (m + 1 + k) * a₀ ^ k * z ^ (k + 1) := by
  refine ((summable_seriesP (β := β) (m + 1) hw ha₀ hz).mul_left ((star w) ^ (m + 1) * z)).congr
    fun k ↦ ?_
  rw [pow_add, mul_pow, mul_pow, pow_succ]
  ring

/-- Holomorphicity of `seriesQ β m w a₀` on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_seriesQ {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (seriesQ β m w a₀) (Metric.ball (0 : ℂ) 1) := by
  have heq : seriesQ β m w a₀ = fun z ↦ (star w) ^ (m + 1) * z * seriesP β (m + 1) w a₀ z :=
    funext (seriesQ_eq_mul_seriesP β m w a₀)
  rw [heq]
  exact ((differentiableOn_const _).mul differentiableOn_id).mul
    (differentiableOn_seriesP (β := β) (m + 1) hw ha₀)

/-- `k`-th derivative of `seriesP β m w a₀` at `0`. -/
theorem iteratedDeriv_seriesP_zero {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m k : ℕ)
    {w a₀ : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv k (seriesP β m w a₀) 0 =
      ((m + k).factorial : ℂ) / ((β (m + k) ^ 2 : ℝ) : ℂ) * (star w * a₀) ^ k := by
  have hfact := (hasFPowerSeriesOnBall_seriesP (β := β) m hw ha₀).factorial_smul (1 : ℂ) k
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    nsmul_eq_mul, ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  have hne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← hfact]
  field_simp [hne]

/-- First derivative of `seriesQ β m w a₀` at `0`. -/
theorem deriv_seriesQ_zero {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) :
    deriv (seriesQ β m w a₀) 0 =
      ((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star w) ^ (m + 1) := by
  have heq : seriesQ β m w a₀ = fun z ↦ (star w) ^ (m + 1) * (z * seriesP β (m + 1) w a₀ z) :=
    funext fun z ↦ by rw [seriesQ_eq_mul_seriesP, mul_assoc]
  have hdiffP : DifferentiableAt ℂ (seriesP β (m + 1) w a₀) 0 :=
    (differentiableOn_seriesP (β := β) (m + 1) hw ha₀).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hcm := deriv_const_mul (d := fun y : ℂ ↦ y * seriesP β (m + 1) w a₀ y) ((star w) ^ (m + 1))
    (differentiableAt_fun_id.mul hdiffP)
  have hprod := deriv_fun_mul (c := fun z : ℂ ↦ z) (d := seriesP β (m + 1) w a₀)
    differentiableAt_fun_id hdiffP
  rw [heq, hcm, hprod, deriv_id'', one_mul, zero_mul, add_zero, seriesP_zero]
  ring

end AuxiliarySeries

end Papers.arxiv_2204_10489
