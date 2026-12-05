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

public import Papers.arxiv_2204_10489.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Characterization of $J_w$-Symmetric Generalized Weighted Composition Operators (Theorem 1)

Formalizes Theorem 1 and its converse counterexample from Lian Hu, Songxiao Li,
and Rong Yang, "Generalized weighted composition operators on weighted Hardy spaces"
(`arXiv:2204.10489`, lines 155–313):

1. **Kernel symmetry criterion (`isCSymmetric_genSchwarzConj_iff_kernelEq`)**: proves that
   $D_{m,\psi,\varphi}$ is $J_w$-symmetric on $H^2(\beta)$ if and only if the kernel equation
    holds for all $z, \alpha \in \mathbb{D}$.
2. **Symbol characterization (`theorem1_symbol_psi`, `theorem1_symbol_phi_mul_seriesP`,
   `theorem1_symbol_phi`, `theorem1_forward`)**: derives  for $\psi$ and
    for $\varphi$ whenever $\psi \not\equiv 0$ and $D_{m,\psi,\varphi}$ is
   $J_w$-symmetric.
3. **Sufficiency when $a_0 = 0$ or $a_1 = 0$ (`theorem1_converse_of_eq_zero`)**: proves that
   equations  and  imply $J_w$-symmetry in Cases 1–3 ($a_0 = 0$ or
   $a_1 = 0$).
4. **Converse counterexample & disproof (`theorem1_converse_counterexample`,
   `not_theorem1_converse_only_if`)**: constructs explicit symbols on $H^2(1)$ with $w = 1$,
   $a_0 = 1/4 \ne 0$, $a_1 = 1/16 \ne 0$, $a_2 = 1 \ne 0$ satisfying ,
   , boundedness, and $J_1$-symmetry for every $m \in \mathbb{N}$, formally
   refuting the paper's converse necessity claim that $a_0 = 0$ or $a_1 = 0$
   (`not_theorem1_converse_only_if`).

## Main declarations

* `Papers.arxiv_2204_10489.isCSymmetric_genSchwarzConj_iff_kernelEq`.
* `Papers.arxiv_2204_10489.theorem1_symbol_psi`,
  `Papers.arxiv_2204_10489.theorem1_symbol_phi_mul_seriesP`,
  `Papers.arxiv_2204_10489.theorem1_symbol_phi`,
  `Papers.arxiv_2204_10489.theorem1_forward`.
* `Papers.arxiv_2204_10489.theorem1_converse_of_eq_zero`,
  `Papers.arxiv_2204_10489.theorem1_converse_counterexample`,
  `Papers.arxiv_2204_10489.not_theorem1_converse_only_if`.

## Source correspondence

In `main.tex` (`arXiv:2204.10489`):
- – (lines 178–197): `isCSymmetric_genSchwarzConj_iff_kernelEq`.
-  /  (lines 198–228): `theorem1_symbol_psi`.
- – /  (lines 229–266):
  `theorem1_symbol_phi_mul_seriesP`, `theorem1_symbol_phi`, `theorem1_forward`.
- Cases 1–3 (lines 296–312): `theorem1_converse_of_eq_zero`.
- Converse necessity claim (lines 174, 268–296): `theorem1_converse_counterexample`,
  `not_theorem1_converse_only_if`.

## Formalization Notes

In `main.tex` (`arXiv:2204.10489`), line 174 (Theorem 1 converse)
and lines 289–296 claim that for $\varphi, \psi$ given by –,
$D_{m,\psi,\varphi}$ is $J_w$-symmetric only if $a_0 = 0$ or $a_1 = 0$. This fails: on
$H^2(1)$ with $w = 1$, $a_0 = 1/4$, $a_1 = 1/16$, $a_2 = 1$, $\varphi(z) = (4 - z)^{-1}$, and
$\psi(z) = (4^{m+1}/m!) z^m (4 - z)^{-(m+1)}$, all hypotheses hold and $D_{m,\psi,\varphi}$ is
$J_1$-symmetric for every $m \in \mathbb{N}$ (`theorem1_converse_counterexample`,
`not_theorem1_converse_only_if`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_10489

open Complex Filter Metric Set Topology InnerProductSpace PaperLib
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

/-! ### Helper Identities for Derivative Kernels, Taylor Derivatives, and `seriesP` -/

section Helpers

private lemma circle_mul_star_mem_ball (w : Circle) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (w : ℂ) * star z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
  exact mem_ball_zero_iff.mp hz

private lemma descFactorial_add_eq_div_complex (m k : ℕ) :
    (((m + k).descFactorial m : ℝ) : ℂ) = ((m + k).factorial : ℂ) / (k.factorial : ℂ) := by
  have hreal : ((m + k).descFactorial m : ℝ) = ((m + k).factorial : ℝ) / (k.factorial : ℝ) := by
    rw [Nat.descFactorial_eq_div (Nat.le_add_right m k), Nat.add_sub_cancel_left,
      Nat.cast_div (Nat.factorial_dvd_factorial (Nat.le_add_left k m))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]
  simpa using congrArg (fun x : ℝ ↦ (x : ℂ)) hreal

private lemma seriesP_eq_tsum {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ z : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    seriesP β m w a₀ z =
      ∑' k : ℕ, (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
        (star w * a₀ * z) ^ k := by
  have hmem : z - 0 ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [← ENNReal.coe_one, Metric.eball_coe] using hz
  have hs := (hasFPowerSeriesOnBall_seriesP (β := β) m hw ha₀).hasSum hmem
  rw [sub_zero, zero_add] at hs
  refine hs.tsum_eq.symm.trans (tsum_congr fun k ↦ ?_)
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  ring

private lemma seriesQ_eq_tsum {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a₀ z : ℂ} (hw : ‖w‖ ≤ 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    seriesQ β m w a₀ z =
      ∑' k : ℕ, (((m + 1 + k).factorial : ℂ) /
        ((k.factorial : ℂ) * ((β (m + 1 + k) ^ 2 : ℝ) : ℂ))) *
        (star w) ^ (m + 1 + k) * a₀ ^ k * z ^ (k + 1) := by
  rw [seriesQ_eq_mul_seriesP, seriesP_eq_tsum (m + 1) hw ha₀ hz, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [pow_add, mul_pow, mul_pow, pow_succ]
  ring

private lemma derivReproducingKernel_apply_eq_tsum (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ) {u z : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hu) z =
      ∑' k : ℕ,
        (((m + k).factorial : ℂ) / ((k.factorial : ℂ) * ((β (m + k) ^ 2 : ℝ) : ℂ))) *
          (star u) ^ k * z ^ (m + k) := by
  let K := WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hu
  change K z = _
  rw [K.apply_of_mem hz, ← (K.hasSum_coeff_mul_pow hz).summable.sum_add_tsum_nat_add m]
  have hfin : ∑ i ∈ Finset.range m, K.coeff i * z ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [K, WeightedHardySpace.coeff_derivReproducingKernel,
        not_le.mpr (Finset.mem_range.mp hi)]
  rw [hfin, zero_add]
  refine tsum_congr fun k ↦ ?_
  simp only [K, WeightedHardySpace.coeff_derivReproducingKernel, Nat.add_comm k m,
    Nat.le_add_right m k, ↓reduceIte, Nat.add_sub_cancel_left, descFactorial_add_eq_div_complex,
    ← Complex.star_def]
  ring

private lemma derivReproducingKernel_apply_eq_pow_mul_seriesP (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) (m : ℕ) {a₀ z : ℂ}
    (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
      (circle_mul_star_mem_ball w ha₀)) z =
      z ^ m * seriesP β m (w : ℂ) a₀ z := by
  rw [derivReproducingKernel_apply_eq_tsum β m (circle_mul_star_mem_ball w ha₀) hz,
    seriesP_eq_tsum m (by simp) ha₀ hz, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [star_mul, star_star, mul_pow, mul_pow, pow_add]
  ring

private lemma iteratedDeriv_reproducingKernel_apply (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) (m : ℕ) {α ζ : ℂ}
    (hα : α ∈ Metric.ball (0 : ℂ) 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv m
        (DFunLike.coe (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2)
          (circle_mul_star_mem_ball w hα))) ζ =
      (star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) ζ α := by
  have hinner :
      iteratedDeriv m
          (DFunLike.coe (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2)
            (circle_mul_star_mem_ball w hα))) ζ =
        starRingEnd ℂ
          (DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hζ)
            ((w : ℂ) * star α)) := by
    calc
      iteratedDeriv m
          (DFunLike.coe (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2)
            (circle_mul_star_mem_ball w hα))) ζ
          = ⟪WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hζ,
              WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2)
                (circle_mul_star_mem_ball w hα)⟫_ℂ :=
            (WeightedHardySpace.inner_derivReproducingKernel_left (fun n ↦ β n ^ 2) m hζ _).symm
      _ = starRingEnd ℂ
            (DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m hζ)
              ((w : ℂ) * star α)) :=
            WeightedHardySpace.inner_reproducingKernel_right (fun n ↦ β n ^ 2)
              (circle_mul_star_mem_ball w hα) _
  rw [hinner, derivReproducingKernel_apply_eq_tsum β m hζ (circle_mul_star_mem_ball w hα),
    Complex.conj_tsum, seriesP_eq_tsum m (by simp) hζ hα, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [map_mul, map_div₀, map_natCast, Complex.conj_ofReal, map_pow, ← Complex.star_def,
    star_star]
  rw [mul_pow, mul_pow, mul_pow, pow_add]
  ring

private lemma seriesP_swap_args {β : ℕ → ℝ} [IsDiscWeight (fun n ↦ β n ^ 2)] (m : ℕ)
    {w a b : ℂ} (hw : ‖w‖ ≤ 1) (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hb : b ∈ Metric.ball (0 : ℂ) 1) :
    seriesP β m w a b = seriesP β m w b a := by
  rw [seriesP_eq_tsum m hw ha hb, seriesP_eq_tsum m hw hb ha]
  exact tsum_congr fun k ↦ by ring

private lemma analyticOnNhd_iteratedDeriv {f : ℂ → ℂ} {s : Set ℂ}
    (hf : AnalyticOnNhd ℂ f s) (m : ℕ) : AnalyticOnNhd ℂ (iteratedDeriv m f) s := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih => simpa only [iteratedDeriv_succ'] using ih hf.deriv

private lemma iteratedDeriv_pow_mul_zero (n m : ℕ) {g : ℂ → ℂ} (hg : ContDiffAt ℂ n g 0) :
    iteratedDeriv n (fun x : ℂ ↦ x ^ m * g x) 0 =
      if m ≤ n then (n.choose m : ℂ) * (m.factorial : ℂ) * iteratedDeriv (n - m) g 0 else 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hg]
  have hpow_ne : ∀ i : ℕ, i ≠ m → iteratedDeriv i (fun x : ℂ ↦ x ^ m) 0 = 0 := by
    intro i him
    rw [iteratedDeriv_fun_pow_zero, ite_eq_right_iff.mpr (fun h ↦ False.elim (him h)),
      Nat.cast_zero]
  split_ifs with hmn
  · refine (Finset.sum_eq_single m (fun i _ him ↦ by simp [hpow_ne i him])
      (fun hm ↦ False.elim (hm (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))))).trans ?_
    rw [iteratedDeriv_fun_pow_zero, ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))]
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have him : i ≠ m := fun h ↦ hmn (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simp [hpow_ne i him]

private lemma iteratedDeriv_mul_zero_of_vanish {f g : ℂ → ℂ} {k : ℕ}
    (hf : ContDiffAt ℂ k f 0) (hg : ContDiffAt ℂ k g 0)
    (hvan : ∀ j < k, iteratedDeriv j f 0 = 0) :
    iteratedDeriv k (fun x : ℂ ↦ f x * g x) 0 = iteratedDeriv k f 0 * g 0 := by
  rw [iteratedDeriv_fun_mul hf hg, Finset.sum_eq_single k]
  · simp
  · intro i hi hik
    have hlt : i < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hik
    simp [hvan i hlt]
  · intro hk; exact False.elim (hk (Finset.self_mem_range_succ k))

private lemma star_pow_mul_deriv_seriesP_eq_seriesQ (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) (m : ℕ) {z a₀ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) :
    (star (w : ℂ)) ^ m * deriv (seriesP β m (w : ℂ) z) a₀ = seriesQ β m (w : ℂ) a₀ z := by
  have hw : ‖(w : ℂ)‖ ≤ 1 := by simp
  have hdiff : DifferentiableOn ℂ (deriv (seriesP β m (w : ℂ) z)) (Metric.ball (0 : ℂ) 1) :=
    ((differentiableOn_seriesP (β := β) m hw hz).analyticOnNhd isOpen_ball).deriv.differentiableOn
  rw [← Complex.taylorSeries_eq_on_ball' ha₀ hdiff, seriesQ_eq_tsum m hw ha₀ hz, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hfac : ((m + 1 + k).factorial : ℂ) = ((m : ℂ) + (k : ℂ) + 1) * ((m + k).factorial : ℂ) := by
    rw [show m + 1 + k = (m + k) + 1 by omega, Nat.factorial_succ]
    push_cast
    ring
  rw [sub_zero, ← iteratedDeriv_succ', iteratedDeriv_seriesP_zero (β := β) m (k + 1) hw hz,
    show m + (k + 1) = m + 1 + k by omega, hfac]
  have hk1 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  rw [pow_add (star (w : ℂ) * z) k 1, pow_one, pow_add (star (w : ℂ)) (m + 1) k,
    pow_add (star (w : ℂ)) m 1, pow_one, mul_pow]
  field_simp [hk1]
  ring

end Helpers

/-! ### Kernel Equation Criterion -/

section KernelEquation

/-- **Kernel symmetry criterion** (–): $D_{m,\psi,\varphi}$ is
$J_w$-symmetric on $H^2(\beta)$ if and only if for all $z, \alpha \in \mathbb{D}$,
$\psi(\alpha)(\bar{w} z)^m p_{\varphi(\alpha)}(z) =
\psi(z)(\bar{w} \alpha)^m p_{\varphi(z)}(\alpha)$. -/
theorem isCSymmetric_genSchwarzConj_iff_kernelEq (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) (m : ℕ) {ψ φ : ℂ → ℂ}
    (hφ : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hb : IsBoundedGenWeightedComp β m ψ φ) :
    (genWeightedCompOp β m ψ φ hφ hb).IsCSymmetric (genSchwarzConj β w) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ α ∈ Metric.ball (0 : ℂ) 1,
        ψ α * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) (φ α) z =
          ψ z * (star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α := by
  let T := genWeightedCompOp β m ψ φ hφ hb
  let J := genSchwarzConj β w
  rw [(isConjugation_genSchwarzConj β w).isCSymmetric_iff_intertwine]
  have hker :
      (∀ (α : ℂ) (hα : α ∈ Metric.ball (0 : ℂ) 1),
        T (J (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα)) =
          J (T.adjoint (WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hα))) ↔
      ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ α ∈ Metric.ball (0 : ℂ) 1,
        ψ α * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) (φ α) z =
          ψ z * (star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α := by
    refine ⟨fun h z hz α hα ↦ ?_, fun h α hα ↦ WeightedHardySpace.ext fun z hz ↦ ?_⟩
    · have hpt := congrArg
        (fun f : WeightedHardySpace (fun n ↦ β n ^ 2) ↦ DFunLike.coe f z) (h α hα)
      dsimp only [T, J] at hpt
      rw [genSchwarzConj_reproducingKernel,
        genWeightedCompOp_apply_of_mem β m ψ φ hφ hb _ hz,
        iteratedDeriv_reproducingKernel_apply β w m hα (hφ hz),
        lemma1_adjoint_reproducingKernel, map_smulₛₗ, starRingEnd_apply, star_star,
        genSchwarzConj_derivReproducingKernel, WeightedHardySpace.smul_apply,
        WeightedHardySpace.smul_apply,
        derivReproducingKernel_apply_eq_pow_mul_seriesP β w m (hφ hα) hz] at hpt
      calc
        ψ α * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) (φ α) z
            = ψ α * ((star (w : ℂ)) ^ m * (z ^ m * seriesP β m (w : ℂ) (φ α) z)) := by
              rw [mul_pow]; ring
        _ = ψ z * ((star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α) := hpt.symm
        _ = ψ z * (star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α := by ring
    · dsimp only [T, J]
      rw [genSchwarzConj_reproducingKernel,
        genWeightedCompOp_apply_of_mem β m ψ φ hφ hb _ hz,
        iteratedDeriv_reproducingKernel_apply β w m hα (hφ hz),
        lemma1_adjoint_reproducingKernel, map_smulₛₗ, starRingEnd_apply, star_star,
        genSchwarzConj_derivReproducingKernel, WeightedHardySpace.smul_apply,
        WeightedHardySpace.smul_apply,
        derivReproducingKernel_apply_eq_pow_mul_seriesP β w m (hφ hα) hz]
      calc
        ψ z * ((star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α)
            = ψ α * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) (φ α) z := by
              rw [h z hz α hα]; ring
        _ = ψ α * ((star (w : ℂ)) ^ m * (z ^ m * seriesP β m (w : ℂ) (φ α) z)) := by
              rw [mul_pow]; ring
  refine ⟨fun h ↦ hker.mp fun α _ ↦ h _, fun h ↦ ?_⟩
  let S : Set (WeightedHardySpace (fun n ↦ β n ^ 2)) := {f | T (J f) = J (T.adjoint f)}
  have hclosed : IsClosed S :=
    isClosed_eq (T.continuous.comp J.continuous) (J.continuous.comp T.adjoint.continuous)
  have hspan :
      (Submodule.span ℂ
        {WeightedHardySpace.reproducingKernel (fun n ↦ β n ^ 2) hu |
          (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) 1)} :
        Set (WeightedHardySpace (fun n ↦ β n ^ 2))) ⊆ S := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ hx => rcases hx with ⟨u, hu, rfl⟩; exact hker.mpr h u hu
    | zero => simp [S]
    | add x y _ _ hx hy =>
      change T (J (x + y)) = J (T.adjoint (x + y))
      rw [map_add, map_add, map_add, map_add, hx, hy]
    | smul c x _ hx =>
      change T (J (c • x)) = J (T.adjoint (c • x))
      rw [map_smulₛₗ, map_smul, map_smul, map_smulₛₗ, hx]
  have huniv : S = Set.univ := by
    rw [← hclosed.closure_eq]
    exact Set.Subset.antisymm (Set.subset_univ _)
      ((WeightedHardySpace.dense_span_reproducingKernel
        (w := fun n ↦ β n ^ 2)).closure_eq ▸ closure_mono hspan)
  intro f
  change f ∈ S
  rw [huniv]
  trivial

end KernelEquation

/-! ### Forward Direction of Theorem 1 -/

section Theorem1Forward

private lemma star_coe_circle_ne_zero (w : Circle) : star (w : ℂ) ≠ 0 := by
  intro h
  have h1 : ‖star (w : ℂ)‖ = 1 := by rw [norm_star, Circle.norm_coe]
  rw [h, norm_zero] at h1
  norm_num at h1

private lemma exists_iteratedDeriv_ne_zero_of_ne_zero {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0) :
    ∃ k : ℕ, iteratedDeriv k ψ 0 ≠ 0 := by
  by_contra hall
  push Not at hall
  rcases hne with ⟨z, hz, hzne⟩
  have ht := Complex.taylorSeries_eq_on_ball' hz hψ
  simp [hall] at ht
  exact hzne ht.symm

private lemma iteratedDeriv_lt_zero_of_kernelEq (β : ℕ → ℝ)
    [IsDiscWeight (fun n ↦ β n ^ 2)] (w : Circle) (m : ℕ) {ψ φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ α ∈ Metric.ball (0 : ℂ) 1,
      ψ α * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) (φ α) z =
        ψ z * (star (w : ℂ) * α) ^ m * seriesP β m (w : ℂ) (φ z) α) :
    ∀ j < m, iteratedDeriv j ψ 0 = 0 := by
  classical
  have hex := exists_iteratedDeriv_ne_zero_of_ne_zero hψ hne
  let k₀ := Nat.find hex
  have hk₀ : iteratedDeriv k₀ ψ 0 ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j < k₀, iteratedDeriv j ψ 0 = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  suffices hle : m ≤ k₀ from fun j hj ↦ hmin j (lt_of_lt_of_le hj hle)
  by_contra hlt
  push Not at hlt
  have hw : ‖(w : ℂ)‖ ≤ 1 := by simp
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hdiffP : DifferentiableOn ℂ (fun α : ℂ ↦ seriesP β m (w : ℂ) α (φ 0))
      (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_seriesP (β := β) m hw (hφ.2 h0_mem)).congr
      fun α hα ↦ seriesP_swap_args m hw hα (hφ.2 h0_mem)
  have hcontP : ContinuousAt (fun α : ℂ ↦ seriesP β m (w : ℂ) α (φ 0)) 0 :=
    hdiffP.continuousOn.continuousAt (isOpen_ball.mem_nhds h0_mem)
  have hP0 : seriesP β m (w : ℂ) 0 (φ 0) ≠ 0 := by
    rw [seriesP_a0_zero]
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      (Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcontP ‖seriesP β m (w : ℂ) 0 (φ 0)‖ (norm_pos_iff.mpr hP0))
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_ball : (δ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_r : (δ : ℂ) ∈ Metric.ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have hPδ : seriesP β m (w : ℂ) (δ : ℂ) (φ 0) ≠ 0 := by
    intro h0
    have hd := hr_ball hδ_r
    change dist (seriesP β m (w : ℂ) (δ : ℂ) (φ 0)) (seriesP β m (w : ℂ) 0 (φ 0)) <
      ‖seriesP β m (w : ℂ) 0 (φ 0)‖ at hd
    rw [h0, dist_zero_left] at hd
    exact lt_irrefl _ hd
  have hfun :
      (fun z : ℂ ↦ z ^ m * (ψ (δ : ℂ) * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ (δ : ℂ)) z))
        =ᶠ[𝓝 0]
      (fun z : ℂ ↦ ψ z * ((star (w : ℂ) * (δ : ℂ)) ^ m * seriesP β m (w : ℂ) (δ : ℂ) (φ z))) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    have h1 := heq z hz (δ : ℂ) hδ_ball
    rw [seriesP_swap_args m hw (hφ.2 hz) hδ_ball] at h1
    calc
      z ^ m * (ψ (δ : ℂ) * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ (δ : ℂ)) z)
          = ψ (δ : ℂ) * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) (φ (δ : ℂ)) z := by
            rw [mul_pow]; ring
      _ = ψ z * ((star (w : ℂ) * (δ : ℂ)) ^ m * seriesP β m (w : ℂ) (δ : ℂ) (φ z)) := by
            rw [h1]; ring
  have hd_eq := hfun.iteratedDeriv_eq k₀
  have hc_lhs : ContDiffAt ℂ k₀
      (fun z : ℂ ↦ ψ (δ : ℂ) * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ (δ : ℂ)) z) 0 :=
    (((differentiableOn_const _).mul
      (differentiableOn_seriesP (β := β) m hw (hφ.2 hδ_ball))).analyticOnNhd
      isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hc_ψ : ContDiffAt ℂ k₀ ψ 0 := (hψ.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hc_rhs : ContDiffAt ℂ k₀
      (fun z : ℂ ↦ (star (w : ℂ) * (δ : ℂ)) ^ m * seriesP β m (w : ℂ) (δ : ℂ) (φ z)) 0 := by
    have hd_comp : DifferentiableOn ℂ
        (fun z : ℂ ↦ (star (w : ℂ) * (δ : ℂ)) ^ m * seriesP β m (w : ℂ) (δ : ℂ) (φ z))
        (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const _).mul
        ((differentiableOn_seriesP (β := β) m hw hδ_ball).comp hφ.1 hφ.2)
    exact (hd_comp.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  rw [iteratedDeriv_pow_mul_zero k₀ m hc_lhs,
    ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hlt h),
    iteratedDeriv_mul_zero_of_vanish hc_ψ hc_rhs hmin] at hd_eq
  have hrhs_ne : (star (w : ℂ) * (δ : ℂ)) ^ m * seriesP β m (w : ℂ) (δ : ℂ) (φ 0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero m (mul_ne_zero (star_coe_circle_ne_zero w)
      (Complex.ofReal_ne_zero.mpr hδ_pos.ne'))) hPδ
  exact hk₀ (mul_eq_zero.mp hd_eq.symm |>.resolve_right hrhs_ne)

/-- **Theorem 1, part (ii)**: if $\psi \not\equiv 0$ on $\mathbb{D}$ and
$D_{m,\psi,\varphi}$ is $J_w$-symmetric on $H^2(\beta)$, then $\psi^{(m)}(0) \ne 0$ and
$\psi(z) = \frac{\beta(m)^2 \psi^{(m)}(0)}{(m!)^2} K_{w\overline{\varphi(0)}}^{[m]}(z)$ on
$\mathbb{D}$. -/
theorem theorem1_symbol_psi (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (w : Circle) (m : ℕ) {ψ φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsym : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w)) :
    iteratedDeriv m ψ 0 ≠ 0 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ψ z = (((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)) *
          DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
            (z := (w : ℂ) * star (φ 0))
            (by
              rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
              exact mem_ball_zero_iff.mp (hφ.2 (mem_ball_self zero_lt_one)))) z := by
  have heq := (isCSymmetric_genSchwarzConj_iff_kernelEq β w m hφ.2 hb).mp hsym
  have hvan := iteratedDeriv_lt_zero_of_kernelEq β w m hφ hψ hne heq
  have hw : ‖(w : ℂ)‖ ≤ 1 := by simp
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hc_ψ : ContDiffAt ℂ m ψ 0 := (hψ.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hform : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ψ z = (((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)) *
        DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
          (circle_mul_star_mem_ball w (hφ.2 h0_mem))) z := by
    intro z hz
    have hfun :
        (fun α : ℂ ↦ ψ α * ((star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) z (φ α)))
          =ᶠ[𝓝 0]
        (fun α : ℂ ↦ α ^ m * (ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) α)) := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with α hα
      have h1 := heq z hz α hα
      rw [seriesP_swap_args m hw (hφ.2 hα) hz] at h1
      calc
        ψ α * ((star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) z (φ α))
            = ψ α * (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) z (φ α) := by ring
        _ = α ^ m * (ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) α) := by
              rw [h1, mul_pow]; ring
    have hd_eq := hfun.iteratedDeriv_eq m
    have hc_lhs : ContDiffAt ℂ m
        (fun α : ℂ ↦ (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) z (φ α)) 0 := by
      have hd1 : DifferentiableOn ℂ
          (fun α : ℂ ↦ (star (w : ℂ) * z) ^ m * seriesP β m (w : ℂ) z (φ α))
          (Metric.ball (0 : ℂ) 1) :=
        (differentiableOn_const _).mul
          ((differentiableOn_seriesP (β := β) m hw hz).comp hφ.1 hφ.2)
      exact (hd1.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
    have hc_rhs : ContDiffAt ℂ m
        (fun α : ℂ ↦ ψ z * (star (w : ℂ)) ^ m * seriesP β m (w : ℂ) (φ z) α) 0 :=
      (((differentiableOn_const _).mul
        (differentiableOn_seriesP (β := β) m hw (hφ.2 hz))).analyticOnNhd
        isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
    rw [iteratedDeriv_mul_zero_of_vanish hc_ψ hc_lhs hvan,
      iteratedDeriv_pow_mul_zero m m hc_rhs] at hd_eq
    simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iteratedDeriv_zero, seriesP_zero, seriesP_swap_args m hw hz (hφ.2 h0_mem), mul_pow] at hd_eq
    have hw_ne : (star (w : ℂ)) ^ m ≠ 0 := pow_ne_zero m (star_coe_circle_ne_zero w)
    have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hβ_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
    rw [derivReproducingKernel_apply_eq_pow_mul_seriesP β w m (hφ.2 h0_mem) hz]
    have hcancel :
        iteratedDeriv m ψ 0 * (z ^ m * seriesP β m (w : ℂ) (φ 0) z) =
          ψ z * ((m.factorial : ℂ) * ((m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ))) := by
      apply mul_left_cancel₀ hw_ne
      calc
        (star (w : ℂ)) ^ m * (iteratedDeriv m ψ 0 * (z ^ m * seriesP β m (w : ℂ) (φ 0) z))
            = iteratedDeriv m ψ 0 * ((star (w : ℂ)) ^ m * z ^ m * seriesP β m (w : ℂ) (φ 0) z) := by
              ring
        _ = (m.factorial : ℂ) * (ψ z * (star (w : ℂ)) ^ m *
              ((m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ))) := hd_eq
        _ = (star (w : ℂ)) ^ m *
              (ψ z * ((m.factorial : ℂ) * ((m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ)))) := by ring
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 2 hm_ne)]
    calc
      ψ z * (m.factorial : ℂ) ^ 2
          = ((β m ^ 2 : ℝ) : ℂ) *
              (ψ z * ((m.factorial : ℂ) * ((m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ)))) := by
            field_simp [hβ_ne]
      _ = ((β m ^ 2 : ℝ) : ℂ) * (iteratedDeriv m ψ 0 * (z ^ m * seriesP β m (w : ℂ) (φ 0) z)) := by
            rw [← hcancel]
      _ = ((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 * (z ^ m * seriesP β m (w : ℂ) (φ 0) z) := by
            ring
  refine ⟨fun h0 ↦ ?_, hform⟩
  rcases hne with ⟨z, hz, hzne⟩
  have hz0 := hform z hz
  rw [h0, mul_zero, zero_div, zero_mul] at hz0
  exact hzne hz0

/-- **Theorem 1, part (i) (cleared-denominator form)**:
under the hypotheses of `theorem1_symbol_psi`,
$p(z)\varphi(z) = \varphi(0)p(z) +
\frac{\beta(m+1)^2\varphi'(0)}{(m+1)\bar{w}^{m+1}\beta(m)^2} q(z)$
for all $z \in \mathbb{D}$. -/
theorem theorem1_symbol_phi_mul_seriesP (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (w : Circle) (m : ℕ) {ψ φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsym : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      seriesP β m (w : ℂ) (φ 0) z * φ z =
        φ 0 * seriesP β m (w : ℂ) (φ 0) z +
          (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
            seriesQ β m (w : ℂ) (φ 0) z := by
  have heq := (isCSymmetric_genSchwarzConj_iff_kernelEq β w m hφ.2 hb).mp hsym
  obtain ⟨hm_ne, hψ_eq⟩ := theorem1_symbol_psi β w m hφ hψ hne hb hsym
  have hw : ‖(w : ℂ)‖ ≤ 1 := by simp
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
  have hβm1_ne : ((β (m + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 1))
  have hm_ne_nat : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1_ne_nat : ((m + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hw_ne : (star (w : ℂ)) ^ m ≠ 0 := pow_ne_zero m (star_coe_circle_ne_zero w)
  let c : ℂ := ((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)
  have hc_ne : c ≠ 0 := div_ne_zero (mul_ne_zero hβm_ne hm_ne) (pow_ne_zero 2 hm_ne_nat)
  have hequ6 : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ α ∈ Metric.ball (0 : ℂ) 1,
      α ^ m * seriesP β m (w : ℂ) (φ 0) α * (z ^ m * seriesP β m (w : ℂ) (φ α) z) =
        z ^ m * seriesP β m (w : ℂ) (φ 0) z * (α ^ m * seriesP β m (w : ℂ) (φ z) α) := by
    intro z hz α hα
    have h1 := heq z hz α hα
    rw [hψ_eq α hα, hψ_eq z hz,
      derivReproducingKernel_apply_eq_pow_mul_seriesP β w m (hφ.2 h0_mem) hα,
      derivReproducingKernel_apply_eq_pow_mul_seriesP β w m (hφ.2 h0_mem) hz,
      mul_pow, mul_pow] at h1
    apply mul_left_cancel₀ (mul_ne_zero hc_ne hw_ne)
    calc
      c * (star (w : ℂ)) ^ m *
          (α ^ m * seriesP β m (w : ℂ) (φ 0) α * (z ^ m * seriesP β m (w : ℂ) (φ α) z))
          = c * (α ^ m * seriesP β m (w : ℂ) (φ 0) α) * ((star (w : ℂ)) ^ m * z ^ m) *
              seriesP β m (w : ℂ) (φ α) z := by ring
      _ = c * (z ^ m * seriesP β m (w : ℂ) (φ 0) z) * ((star (w : ℂ)) ^ m * α ^ m) *
            seriesP β m (w : ℂ) (φ z) α := h1
      _ = c * (star (w : ℂ)) ^ m *
            (z ^ m * seriesP β m (w : ℂ) (φ 0) z * (α ^ m * seriesP β m (w : ℂ) (φ z) α)) := by
          ring
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0; simp [seriesQ_zero, mul_comm]
  have hfun :
      (fun α : ℂ ↦ α ^ m * (z ^ m * (seriesP β m (w : ℂ) (φ 0) α * seriesP β m (w : ℂ) z (φ α))))
        =ᶠ[𝓝 0]
      (fun α : ℂ ↦ α ^ m * ((z ^ m * seriesP β m (w : ℂ) (φ 0) z) *
        seriesP β m (w : ℂ) (φ z) α)) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with α hα
    have h6 := hequ6 z hz α hα
    rw [seriesP_swap_args m hw (hφ.2 hα) hz] at h6
    calc
      α ^ m * (z ^ m * (seriesP β m (w : ℂ) (φ 0) α * seriesP β m (w : ℂ) z (φ α)))
          = α ^ m * seriesP β m (w : ℂ) (φ 0) α * (z ^ m * seriesP β m (w : ℂ) z (φ α)) := by ring
      _ = α ^ m * ((z ^ m * seriesP β m (w : ℂ) (φ 0) z) * seriesP β m (w : ℂ) (φ z) α) := by
          rw [h6]; ring
  have hd_eq := hfun.iteratedDeriv_eq (m + 1)
  have hdP0 : DifferentiableOn ℂ (seriesP β m (w : ℂ) (φ 0)) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_seriesP (β := β) m hw (hφ.2 h0_mem)
  have hdPz : DifferentiableOn ℂ (seriesP β m (w : ℂ) z) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_seriesP (β := β) m hw hz
  have hdPφz : DifferentiableOn ℂ (seriesP β m (w : ℂ) (φ z)) (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_seriesP (β := β) m hw (hφ.2 hz)
  have hc_lhs : ContDiffAt ℂ (m + 1)
      (fun α : ℂ ↦ z ^ m * (seriesP β m (w : ℂ) (φ 0) α * seriesP β m (w : ℂ) z (φ α))) 0 := by
    have hd1 : DifferentiableOn ℂ
        (fun α : ℂ ↦ z ^ m * (seriesP β m (w : ℂ) (φ 0) α * seriesP β m (w : ℂ) z (φ α)))
        (Metric.ball (0 : ℂ) 1) :=
      (differentiableOn_const _).mul (hdP0.mul (hdPz.comp hφ.1 hφ.2))
    exact (hd1.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hc_rhs : ContDiffAt ℂ (m + 1)
      (fun α : ℂ ↦ (z ^ m * seriesP β m (w : ℂ) (φ 0) z) * seriesP β m (w : ℂ) (φ z) α) 0 := by
    have hd_rhs : DifferentiableOn ℂ
        (fun α : ℂ ↦ (z ^ m * seriesP β m (w : ℂ) (φ 0) z) * seriesP β m (w : ℂ) (φ z) α)
        (Metric.ball (0 : ℂ) 1) := (differentiableOn_const _).mul hdPφz
    exact (hd_rhs.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  rw [iteratedDeriv_pow_mul_zero (m + 1) m hc_lhs,
    iteratedDeriv_pow_mul_zero (m + 1) m hc_rhs,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega : m ≤ m + 1))),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega : m ≤ m + 1)))] at hd_eq
  simp only [Nat.add_sub_cancel_left, Nat.choose_succ_self_right,
    Nat.cast_add, Nat.cast_one, iteratedDeriv_one] at hd_eq
  have hda_P0 : DifferentiableAt ℂ (seriesP β m (w : ℂ) (φ 0)) 0 :=
    hdP0.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hda_φ : DifferentiableAt ℂ φ 0 := hφ.1.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hda_Pz : DifferentiableAt ℂ (seriesP β m (w : ℂ) z) (φ 0) :=
    hdPz.differentiableAt (isOpen_ball.mem_nhds (hφ.2 h0_mem))
  have hda_Pφz : DifferentiableAt ℂ (seriesP β m (w : ℂ) (φ z)) 0 :=
    hdPφz.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hderiv_lhs :
      deriv (fun α : ℂ ↦ z ^ m * (seriesP β m (w : ℂ) (φ 0) α * seriesP β m (w : ℂ) z (φ α))) 0 =
      z ^ m *
        (deriv (seriesP β m (w : ℂ) (φ 0)) 0 * seriesP β m (w : ℂ) z (φ 0) +
          seriesP β m (w : ℂ) (φ 0) 0 * (deriv (seriesP β m (w : ℂ) z) (φ 0) * deriv φ 0)) :=
    ((hda_P0.hasDerivAt.mul (hda_Pz.hasDerivAt.comp 0 hda_φ.hasDerivAt)).const_mul (z ^ m)).deriv
  have hderiv_rhs :
      deriv (fun α : ℂ ↦ (z ^ m * seriesP β m (w : ℂ) (φ 0) z) * seriesP β m (w : ℂ) (φ z) α) 0 =
      (z ^ m * seriesP β m (w : ℂ) (φ 0) z) * deriv (seriesP β m (w : ℂ) (φ z)) 0 :=
    (hda_Pφz.hasDerivAt.const_mul (z ^ m * seriesP β m (w : ℂ) (φ 0) z)).deriv
  rw [hderiv_lhs, hderiv_rhs] at hd_eq
  have hdP0_val : deriv (seriesP β m (w : ℂ) (φ 0)) 0 =
      ((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ) * φ 0) := by
    simpa [iteratedDeriv_one] using iteratedDeriv_seriesP_zero (β := β) m 1 hw (hφ.2 h0_mem)
  have hdPφz_val : deriv (seriesP β m (w : ℂ) (φ z)) 0 =
      ((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ) * φ z) := by
    simpa [iteratedDeriv_one] using iteratedDeriv_seriesP_zero (β := β) m 1 hw (hφ.2 hz)
  rw [hdP0_val, hdPφz_val, seriesP_zero, seriesP_swap_args m hw hz (hφ.2 h0_mem)] at hd_eq
  have hfactor : ((m : ℂ) + 1) * (m.factorial : ℂ) = ((m + 1).factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hpre :
      ((m + 1).factorial : ℂ) * (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) *
        (star (w : ℂ) * φ 0) * seriesP β m (w : ℂ) (φ 0) z +
        (m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ) *
          (deriv (seriesP β m (w : ℂ) z) (φ 0) * deriv φ 0)) =
      ((m + 1).factorial : ℂ) * (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) *
        (star (w : ℂ) * φ z) * seriesP β m (w : ℂ) (φ 0) z) := by
    apply mul_left_cancel₀ (pow_ne_zero m hz0)
    calc
      z ^ m * (((m + 1).factorial : ℂ) *
          (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) *
            (star (w : ℂ) * φ 0) * seriesP β m (w : ℂ) (φ 0) z +
            (m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ) *
              (deriv (seriesP β m (w : ℂ) z) (φ 0) * deriv φ 0)))
          = ((m : ℂ) + 1) * (m.factorial : ℂ) *
              (z ^ m *
                (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ) * φ 0) *
                  seriesP β m (w : ℂ) (φ 0) z +
                  (m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ) *
                    (deriv (seriesP β m (w : ℂ) z) (φ 0) * deriv φ 0))) := by
            rw [hfactor]; ring
      _ = ((m : ℂ) + 1) * (m.factorial : ℂ) *
            ((z ^ m * seriesP β m (w : ℂ) (φ 0) z) *
              (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) * (star (w : ℂ) * φ z))) := hd_eq
      _ = z ^ m * (((m + 1).factorial : ℂ) *
            (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) *
              (star (w : ℂ) * φ z) * seriesP β m (w : ℂ) (φ 0) z)) := by
            rw [hfactor]; ring
  have hpre' := mul_left_cancel₀ hm1_ne_nat hpre
  have hq := star_pow_mul_deriv_seriesP_eq_seriesQ β w m hz (hφ.2 h0_mem)
  have hw1_ne : star (w : ℂ) ≠ 0 := star_coe_circle_ne_zero w
  have hm1_c_ne : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  calc
    seriesP β m (w : ℂ) (φ 0) z * φ z
        = (((β (m + 1) ^ 2 : ℝ) : ℂ) / (((m + 1).factorial : ℂ) * star (w : ℂ))) *
            (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) *
              (star (w : ℂ) * φ z) * seriesP β m (w : ℂ) (φ 0) z) := by
          field_simp [hβm1_ne, hm1_ne_nat, hw1_ne]
    _ = (((β (m + 1) ^ 2 : ℝ) : ℂ) / (((m + 1).factorial : ℂ) * star (w : ℂ))) *
          (((m + 1).factorial : ℂ) / ((β (m + 1) ^ 2 : ℝ) : ℂ) *
            (star (w : ℂ) * φ 0) * seriesP β m (w : ℂ) (φ 0) z +
            (m.factorial : ℂ) / ((β m ^ 2 : ℝ) : ℂ) *
              (deriv (seriesP β m (w : ℂ) z) (φ 0) * deriv φ 0)) := by rw [← hpre']
    _ = φ 0 * seriesP β m (w : ℂ) (φ 0) z +
          (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
            ((star (w : ℂ)) ^ m * deriv (seriesP β m (w : ℂ) z) (φ 0)) := by
          rw [← hfactor, pow_succ]
          field_simp [hβm1_ne, hβm_ne, hm_ne_nat, hm1_c_ne, hw1_ne, hw_ne]
          ring
    _ = φ 0 * seriesP β m (w : ℂ) (φ 0) z +
          (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
            seriesQ β m (w : ℂ) (φ 0) z := by rw [hq]

/-- **Theorem 1, part (i)**: whenever $p(z) \ne 0$ on $\mathbb{D}$,
$\varphi(z) = \varphi(0) +
\frac{\beta(m+1)^2 \varphi'(0) q(z)}{(m+1)\bar{w}^{m+1}\beta(m)^2 p(z)}$. -/
theorem theorem1_symbol_phi (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (w : Circle) (m : ℕ) {ψ φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsym : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hp : seriesP β m (w : ℂ) (φ 0) z ≠ 0) :
    φ z = φ 0 +
      (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z) /
        ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
          seriesP β m (w : ℂ) (φ 0) z) := by
  have hmul := theorem1_symbol_phi_mul_seriesP β w m hφ hψ hne hb hsym z hz
  have hw_ne : (star (w : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (star_coe_circle_ne_zero w)
  have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
  have hm1_ne : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hden_ne : (m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hm1_ne hw_ne) hβm_ne
  have hdiff_eq :
      (φ z - φ 0) * ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
          seriesP β m (w : ℂ) (φ 0) z) =
        ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z := by
    calc
      (φ z - φ 0) * ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
          seriesP β m (w : ℂ) (φ 0) z)
          = ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)) *
              (seriesP β m (w : ℂ) (φ 0) z * φ z - φ 0 * seriesP β m (w : ℂ) (φ 0) z) := by ring
      _ = ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ)) *
            ((((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
              ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
              seriesQ β m (w : ℂ) (φ 0) z) := by rw [hmul]; ring
      _ = ((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z := by
            field_simp [hm1_ne, hw_ne, hβm_ne]
  have hdiv :
      φ z - φ 0 =
        (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z) /
          ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
            seriesP β m (w : ℂ) (φ 0) z) :=
    (eq_div_iff (mul_ne_zero hden_ne hp)).mpr hdiff_eq
  calc
    φ z = φ 0 + (φ z - φ 0) := by ring
    _ = φ 0 +
          (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z) /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
              seriesP β m (w : ℂ) (φ 0) z) := by rw [hdiv]

/-- **Theorem 1 (forward direction)**: combines  and
 for any $J_w$-symmetric generalized weighted composition operator
$D_{m,\psi,\varphi}$ with $\psi \not\equiv 0$ on $H^2(\beta)$. -/
theorem theorem1_forward (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (w : Circle) (m : ℕ) {ψ φ : ℂ → ℂ}
    (hφ : IsDiscSelfMap φ) (hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
    (hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
    (hb : IsBoundedGenWeightedComp β m ψ φ)
    (hsym : (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w)) :
    iteratedDeriv m ψ 0 ≠ 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ψ z = (((β m ^ 2 : ℝ) : ℂ) * iteratedDeriv m ψ 0 / ((m.factorial : ℂ) ^ 2)) *
          DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
            (z := (w : ℂ) * star (φ 0))
            (by
              rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
              exact mem_ball_zero_iff.mp (hφ.2 (mem_ball_self zero_lt_one)))) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        seriesP β m (w : ℂ) (φ 0) z * φ z =
          φ 0 * seriesP β m (w : ℂ) (φ 0) z +
            (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 /
              ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ))) *
              seriesQ β m (w : ℂ) (φ 0) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, seriesP β m (w : ℂ) (φ 0) z ≠ 0 →
        φ z = φ 0 +
          (((β (m + 1) ^ 2 : ℝ) : ℂ) * deriv φ 0 * seriesQ β m (w : ℂ) (φ 0) z) /
            ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
              seriesP β m (w : ℂ) (φ 0) z)) :=
  ⟨(theorem1_symbol_psi β w m hφ hψ hne hb hsym).1,
   (theorem1_symbol_psi β w m hφ hψ hne hb hsym).2,
   theorem1_symbol_phi_mul_seriesP β w m hφ hψ hne hb hsym,
   fun _ hz hp ↦ theorem1_symbol_phi β w m hφ hψ hne hb hsym hz hp⟩

end Theorem1Forward

/-! ### Converse Cases 1–3 and Converse Counterexample -/

section Theorem1Converse

/-- **Theorem 1 converse for $a_0 = 0$ or $a_1 = 0$** (Cases 1–3, lines 296–312): if
$\varphi, \psi$ satisfy  and  on $\mathbb{D}$ with $a_0 = 0$ or
$a_1 = 0$, then $D_{m,\psi,\varphi}$ is $J_w$-symmetric on $H^2(\beta)$. -/
theorem theorem1_converse_of_eq_zero (β : ℕ → ℝ) [IsDiscWeight (fun n ↦ β n ^ 2)]
    (w : Circle) (m : ℕ) {a₀ a₁ a₂ : ℂ} (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1)
    (hzero : a₀ = 0 ∨ a₁ = 0) {ψ φ : ℂ → ℂ} (hφ : IsDiscSelfMap φ)
    (heqφ : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      φ z = a₀ +
        (((β (m + 1) ^ 2 : ℝ) : ℂ) * a₁ * seriesQ β m (w : ℂ) a₀ z) /
          ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
            seriesP β m (w : ℂ) a₀ z))
    (heqψ : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ψ z = (((β m ^ 2 : ℝ) : ℂ) * a₂ / ((m.factorial : ℂ) ^ 2)) *
        DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
          (z := (w : ℂ) * star a₀)
          (by
            rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
            exact mem_ball_zero_iff.mp ha₀)) z)
    (hb : IsBoundedGenWeightedComp β m ψ φ) :
    (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w) := by
  rw [isCSymmetric_genSchwarzConj_iff_kernelEq]
  have hw : ‖(w : ℂ)‖ ≤ 1 := by simp
  have hβm_ne : ((β m ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) m)
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rcases hzero with rfl | rfl
  · have hφ_lin : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = a₁ * z := by
      intro z hz
      rw [heqφ z hz, seriesP_a0_zero, seriesQ_a0_zero, zero_add]
      have hβm1_ne : ((β (m + 1) ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (IsDiscWeight.ne_zero (β := fun n ↦ β n ^ 2) (m + 1))
      have hw_ne : (star (w : ℂ)) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (star_coe_circle_ne_zero w)
      have hm1_ne : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hβm_ne, hβm1_ne, hm_ne, hm1_ne, hw_ne]
    have hψ_mon : ∀ z ∈ Metric.ball (0 : ℂ) 1, ψ z = (a₂ / (m.factorial : ℂ)) * z ^ m := by
      intro z hz
      rw [heqψ z hz, derivReproducingKernel_apply_eq_pow_mul_seriesP β w m ha₀ hz, seriesP_a0_zero]
      field_simp [hβm_ne, hm_ne]
    intro z hz α hα
    rw [hψ_mon α hα, hψ_mon z hz, hφ_lin α hα, hφ_lin z hz, mul_pow, mul_pow]
    have hP_eq : seriesP β m (w : ℂ) (a₁ * α) z = seriesP β m (w : ℂ) (a₁ * z) α := by
      rw [seriesP_eq_tsum m hw (hφ_lin α hα ▸ hφ.2 hα) hz,
        seriesP_eq_tsum m hw (hφ_lin z hz ▸ hφ.2 hz) hα]
      exact tsum_congr fun k ↦ by ring
    rw [hP_eq]
    ring
  · have hφ_const : ∀ z ∈ Metric.ball (0 : ℂ) 1, φ z = a₀ := fun z hz ↦ by
      rw [heqφ z hz]
      simp
    have hψ_ker : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        ψ z = (((β m ^ 2 : ℝ) : ℂ) * a₂ / ((m.factorial : ℂ) ^ 2)) *
          (z ^ m * seriesP β m (w : ℂ) a₀ z) := fun z hz ↦ by
      rw [heqψ z hz, derivReproducingKernel_apply_eq_pow_mul_seriesP β w m ha₀ hz]
    intro z hz α hα
    rw [hψ_ker α hα, hψ_ker z hz, hφ_const α hα, hφ_const z hz, mul_pow, mul_pow]
    ring

private lemma one_sub_mul_ne_zero_of_lt_one {a₀ z : ℂ} (ha₀ : ‖a₀‖ < 1) (hz : ‖z‖ < 1) :
    1 - a₀ * z ≠ 0 := by
  intro h0
  have h1 : ‖a₀ * z‖ = 1 := by
    rw [← norm_neg, show -(a₀ * z) = 1 - a₀ * z - 1 by ring, h0, zero_sub, norm_neg, norm_one]
  have hlt : ‖a₀ * z‖ < 1 := by
    rw [norm_mul]
    calc
      ‖a₀‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ha₀.le (norm_nonneg z)
      _ < 1 := by simpa using hz
  linarith

private lemma differentiableOn_one_sub_mul_inv {a₀ : ℂ} (ha₀ : ‖a₀‖ < 1) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ (1 - a₀ * ζ)⁻¹) (Metric.ball (0 : ℂ) 1) := by
  intro ζ hζ
  exact ((differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_const a₀).mul differentiableAt_id)).inv
    (one_sub_mul_ne_zero_of_lt_one ha₀ (mem_ball_zero_iff.mp hζ)) |>.differentiableWithinAt

private lemma iteratedDeriv_one_sub_mul_inv {a₀ : ℂ} (ha₀ : ‖a₀‖ < 1) (n : ℕ) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      iteratedDeriv n (fun ζ : ℂ ↦ (1 - a₀ * ζ)⁻¹) z =
        (n.factorial : ℂ) * a₀ ^ n / (1 - a₀ * z) ^ (n + 1) := by
  induction n with
  | zero =>
    intro z _
    simp [one_div]
  | succ n ih =>
    intro z hz
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv n (fun ζ : ℂ ↦ (1 - a₀ * ζ)⁻¹) =ᶠ[𝓝 z]
        fun ζ : ℂ ↦ (n.factorial : ℂ) * a₀ ^ n / (1 - a₀ * ζ) ^ (n + 1) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
      exact ih ζ hζ
    rw [hev.deriv_eq]
    have hne : 1 - a₀ * z ≠ 0 := one_sub_mul_ne_zero_of_lt_one ha₀ (mem_ball_zero_iff.mp hz)
    have h1 : HasDerivAt (fun ζ : ℂ ↦ 1 - a₀ * ζ) (-a₀) z := by
      simpa using ((hasDerivAt_id z).const_mul a₀).const_sub (1 : ℂ)
    have h2 : HasDerivAt (fun ζ : ℂ ↦ (1 - a₀ * ζ) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (1 - a₀ * z) ^ n * (-a₀)) z := by
      simpa using h1.fun_pow (n + 1)
    have h3 : HasDerivAt (fun ζ : ℂ ↦ (n.factorial : ℂ) * a₀ ^ n / (1 - a₀ * ζ) ^ (n + 1))
        (((n.factorial : ℂ) * a₀ ^ n) *
          (-(((n + 1 : ℕ) : ℂ) * (1 - a₀ * z) ^ n * (-a₀)) /
            ((1 - a₀ * z) ^ (n + 1)) ^ 2)) z := by
      simpa only [div_eq_mul_inv] using (h2.fun_inv (pow_ne_zero (n + 1) hne)).const_mul
        ((n.factorial : ℂ) * a₀ ^ n)
    rw [h3.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hpow_ne : (1 - a₀ * z) ^ n ≠ 0 := pow_ne_zero n hne
    field_simp [hne, hpow_ne]
    ring

private lemma seriesP_const_one_eq (m : ℕ) {a₀ z : ℂ}
    (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) (ha₀_ne : a₀ ≠ 0) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    seriesP (fun _ : ℕ ↦ (1 : ℝ)) m (1 : ℂ) a₀ z =
      (m.factorial : ℂ) / (1 - a₀ * z) ^ (m + 1) := by
  have : IsDiscWeight (fun n : ℕ ↦ (1 : ℝ) ^ 2) := isPaperWeight_const_one.isDiscWeight_sq
  have ha₀_lt : ‖a₀‖ < 1 := mem_ball_zero_iff.mp ha₀
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  let g : ℂ → ℂ := fun ζ ↦ (1 - a₀ * ζ)⁻¹
  have hg_diff : DifferentiableOn ℂ (iteratedDeriv m g) (Metric.ball (0 : ℂ) 1) :=
    (analyticOnNhd_iteratedDeriv ((differentiableOn_one_sub_mul_inv ha₀_lt).analyticOnNhd
      isOpen_ball) m).differentiableOn
  have ht := Complex.taylorSeries_eq_on_ball' hz hg_diff
  rw [iteratedDeriv_one_sub_mul_inv ha₀_lt m z hz] at ht
  have hsum :
      ∑' k : ℕ, (k.factorial : ℂ)⁻¹ * iteratedDeriv k (iteratedDeriv m g) 0 * (z - 0) ^ k =
        a₀ ^ m * seriesP (fun _ : ℕ ↦ (1 : ℝ)) m (1 : ℂ) a₀ z := by
    rw [seriesP_eq_tsum m (by norm_num) ha₀ hz, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    have hcomb : iteratedDeriv k (iteratedDeriv m g) 0 = iteratedDeriv (k + m) g 0 := by
      simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
    rw [sub_zero, hcomb, iteratedDeriv_one_sub_mul_inv ha₀_lt (k + m) 0 h0_mem]
    simp only [mul_zero, sub_zero, one_pow, div_one, star_one, one_mul, Complex.ofReal_one]
    rw [Nat.add_comm k m, pow_add, mul_pow]
    ring
  rw [hsum] at ht
  apply mul_left_cancel₀ (pow_ne_zero m ha₀_ne)
  calc
    a₀ ^ m * seriesP (fun _ : ℕ ↦ (1 : ℝ)) m (1 : ℂ) a₀ z
        = (m.factorial : ℂ) * a₀ ^ m / (1 - a₀ * z) ^ (m + 1) := ht
    _ = a₀ ^ m * ((m.factorial : ℂ) / (1 - a₀ * z) ^ (m + 1)) := by ring

private lemma four_sub_ne_zero_of_lt {z : ℂ} (hz : ‖z‖ < 3 / 2) : 4 - z ≠ 0 := by
  intro h0
  have hnorm : ‖(4 : ℂ)‖ ≤ ‖4 - z‖ + ‖z‖ := by simpa using norm_add_le (4 - z) z
  rw [h0, norm_zero, zero_add] at hnorm
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  linarith

private lemma isBoundedGenWeightedComp_counterexample (m : ℕ) :
    @IsBoundedGenWeightedComp (fun _ : ℕ ↦ (1 : ℝ)) isPaperWeight_const_one.isDiscWeight_sq m
      (fun z : ℂ ↦ (((4 : ℂ) ^ (m + 1)) / (m.factorial : ℂ)) * z ^ m / (4 - z) ^ (m + 1))
      (fun z : ℂ ↦ 1 / (4 - z)) := by
  have : IsDiscWeight (fun n : ℕ ↦ (1 : ℝ) ^ 2) := isPaperWeight_const_one.isDiscWeight_sq
  let φ : ℂ → ℂ := fun z ↦ 1 / (4 - z)
  let ψ : ℂ → ℂ := fun z ↦
    (((4 : ℂ) ^ (m + 1)) / (m.factorial : ℂ)) * z ^ m / (4 - z) ^ (m + 1)
  have hφ_big : MapsTo φ (Metric.ball (0 : ℂ) (3 / 2)) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz_lt : ‖z‖ < 3 / 2 := mem_ball_zero_iff.mp hz
    have h4 : ‖(4 : ℂ)‖ ≤ ‖4 - z‖ + ‖z‖ := by simpa using norm_add_le (4 - z) z
    have h4eq : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [mem_ball_zero_iff]
    dsimp only [φ]
    rw [norm_div, norm_one, div_lt_one (by linarith)]
    linarith
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) (3 / 2)) := by
    intro z hz
    exact ((differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_const (4 : ℂ)).sub differentiableAt_id)
      (four_sub_ne_zero_of_lt (mem_ball_zero_iff.mp hz))).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) (3 / 2)) := by
    intro z hz
    have hnum : DifferentiableAt ℂ
        (fun w : ℂ ↦ (((4 : ℂ) ^ (m + 1)) / (m.factorial : ℂ)) * w ^ m) z :=
      (differentiableAt_id.pow m).const_mul _
    have hden : DifferentiableAt ℂ (fun w : ℂ ↦ (4 - w) ^ (m + 1)) z :=
      ((differentiableAt_const (4 : ℂ)).sub differentiableAt_id).pow (m + 1)
    have hden_ne : (4 - z) ^ (m + 1) ≠ 0 :=
      pow_ne_zero (m + 1) (four_sub_ne_zero_of_lt (mem_ball_zero_iff.mp hz))
    exact (hnum.div hden hden_ne).differentiableWithinAt
  rw [isBoundedGenWeightedComp_iff]
  intro f
  let g : ℂ → ℂ := fun z ↦ ψ z * iteratedDeriv m (DFunLike.coe f) (φ z)
  have hf_deriv : DifferentiableOn ℂ (iteratedDeriv m (DFunLike.coe f)) (Metric.ball (0 : ℂ) 1) :=
    (analyticOnNhd_iteratedDeriv f.analyticOnNhd m).differentiableOn
  have hg_big : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) (3 / 2)) :=
    hψ_diff.mul (hf_deriv.comp hφ_diff hφ_big)
  have hsub1 : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball (0 : ℂ) (3 / 2) :=
    Metric.ball_subset_ball (by norm_num)
  have hsub54 : Metric.closedBall (0 : ℂ) (5 / 4) ⊆ Metric.ball (0 : ℂ) (3 / 2) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hg_ball : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := hg_big.mono hsub1
  have hg_diffCont : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (5 / 4)) := by
    refine ⟨hg_big.mono (Metric.ball_subset_closedBall.trans hsub54), ?_⟩
    rw [closure_ball (0 : ℂ) (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    exact (hg_big.mono hsub54).continuousOn
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) (5 / 4)).exists_bound_of_continuousOn
    ((hg_big.mono (Metric.sphere_subset_closedBall.trans hsub54)).continuousOn)
  let M₀ : ℝ := max M 0
  have hbound : ∀ z ∈ Metric.sphere (0 : ℂ) (5 / 4), ‖g z‖ ≤ M₀ := fun z hz ↦
    (hM z hz).trans (le_max_left M 0)
  have hsum :
      Summable (fun n : ℕ ↦ ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * ((1 : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ ↦ M₀ ^ 2 * (16 / 25 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (M₀ ^ 2)
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
      (by norm_num : (0 : ℝ) < 5 / 4) hg_diffCont hbound
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hcoeff_le : ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ≤ M₀ * (4 / 5 : ℝ) ^ n := by
      rw [norm_div, Complex.norm_natCast]
      calc
        ‖iteratedDeriv n g 0‖ / (n.factorial : ℝ)
            ≤ ((n.factorial : ℝ) * M₀ / (5 / 4 : ℝ) ^ n) / (n.factorial : ℝ) :=
              div_le_div_of_nonneg_right hcauchy hfact_pos.le
        _ = M₀ * (4 / 5 : ℝ) ^ n := by
              rw [show (4 / 5 : ℝ) = ((5 / 4 : ℝ))⁻¹ by norm_num, inv_pow, div_eq_mul_inv]
              field_simp [hfact_pos.ne']
    have hsq : ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 ≤ (M₀ * (4 / 5 : ℝ) ^ n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcoeff_le 2
    calc
      ‖iteratedDeriv n g 0 / (n.factorial : ℂ)‖ ^ 2 * ((1 : ℝ) ^ 2)
          ≤ (M₀ * (4 / 5 : ℝ) ^ n) ^ 2 := by simpa using hsq
      _ = M₀ ^ 2 * (16 / 25 : ℝ) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul]
          norm_num
  refine ⟨WeightedHardySpace.ofHolomorphicOn g hg_ball hsum, fun z hz ↦ ?_⟩
  exact WeightedHardySpace.ofHolomorphicOn_apply_of_mem g hg_ball hsum hz

/-- **Converse counterexample to Theorem 1** (disproving `main.tex`, line 174): for every
$m \in \mathbb{N}$, on $H^2(1)$ with $w = 1$, $a_0 = 1/4 \ne 0$, $a_1 = 1/16 \ne 0$,
$a_2 = 1 \ne 0$, $\varphi(z) = (4 - z)^{-1}$, and
$\psi(z) = (4^{m+1}/m!) z^m (4 - z)^{-(m+1)}$, all hypotheses of the converse hold
(including $\psi \not\equiv 0$) and $D_{m,\psi,\varphi}$ is $J_1$-symmetric on $H^2(1)$. -/
theorem theorem1_converse_counterexample (m : ℕ) :
    let a₀ : ℂ := 1 / 4
    let a₁ : ℂ := 1 / 16
    let a₂ : ℂ := 1
    let φ : ℂ → ℂ := fun z ↦ 1 / (4 - z)
    let ψ : ℂ → ℂ := fun z ↦
      (((4 : ℂ) ^ (m + 1)) / (m.factorial : ℂ)) * z ^ m / (4 - z) ^ (m + 1)
    ∃ (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) (ha₁ : a₁ ∈ Metric.ball (0 : ℂ) 1)
      (hφ : IsDiscSelfMap φ)
      (hb : @IsBoundedGenWeightedComp (fun _ : ℕ ↦ (1 : ℝ))
        isPaperWeight_const_one.isDiscWeight_sq m ψ φ),
      IsPaperWeight (fun _ : ℕ ↦ (1 : ℝ)) ∧
        a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
        DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) ∧
        (∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          seriesP (fun _ : ℕ ↦ (1 : ℝ)) m ((1 : Circle) : ℂ) a₀ z ≠ 0 ∧
            φ z = a₀ +
              ((((1 : ℝ) ^ 2 : ℝ) : ℂ) * a₁ *
                seriesQ (fun _ : ℕ ↦ (1 : ℝ)) m ((1 : Circle) : ℂ) a₀ z) /
                ((m + 1 : ℂ) * (star ((1 : Circle) : ℂ)) ^ (m + 1) *
                  (((1 : ℝ) ^ 2 : ℝ) : ℂ) *
                  seriesP (fun _ : ℕ ↦ (1 : ℝ)) m ((1 : Circle) : ℂ) a₀ z)) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1,
          ψ z = ((((1 : ℝ) ^ 2 : ℝ) : ℂ) * a₂ / ((m.factorial : ℂ) ^ 2)) *
            @DFunLike.coe (WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ) ^ 2)) ℂ (fun _ ↦ ℂ)
              (@WeightedHardySpace.instFunLike _ isPaperWeight_const_one.isDiscWeight_sq)
              (@WeightedHardySpace.derivReproducingKernel (fun _ : ℕ ↦ (1 : ℝ) ^ 2)
                isPaperWeight_const_one.isDiscWeight_sq m (((1 : Circle) : ℂ) * star a₀)
                (by
                  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
                  exact mem_ball_zero_iff.mp ha₀)) z) ∧
        @ContinuousLinearMap.IsCSymmetric (WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ) ^ 2))
          (@WeightedHardySpace.instNormedAddCommGroup _ isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instInnerProductSpace _ isPaperWeight_const_one.isDiscWeight_sq)
          (@WeightedHardySpace.instCompleteSpace _ isPaperWeight_const_one.isDiscWeight_sq)
          (@genSchwarzConj (fun _ : ℕ ↦ (1 : ℝ)) isPaperWeight_const_one.isDiscWeight_sq 1)
          (@genWeightedCompOp (fun _ : ℕ ↦ (1 : ℝ))
            isPaperWeight_const_one.isDiscWeight_sq m ψ φ hφ.2 hb) := by
  have : IsDiscWeight (fun n : ℕ ↦ (1 : ℝ) ^ 2) := isPaperWeight_const_one.isDiscWeight_sq
  intro a₀ a₁ a₂ φ ψ
  have ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp only [a₀]; norm_num
  have ha₁ : a₁ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp only [a₁]; norm_num
  have ha₀_ne : a₀ ≠ 0 := by dsimp only [a₀]; norm_num
  have ha₁_ne : a₁ ≠ 0 := by dsimp only [a₁]; norm_num
  have ha₂_ne : a₂ ≠ 0 := by dsimp only [a₂]; norm_num
  have hφ_maps : MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have h4 : ‖(4 : ℂ)‖ ≤ ‖4 - z‖ + ‖z‖ := by simpa using norm_add_le (4 - z) z
    have h4eq : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [mem_ball_zero_iff]; dsimp only [φ]
    rw [norm_div, norm_one, div_lt_one (by linarith)]
    linarith
  have hφ : IsDiscSelfMap φ := by
    refine ⟨fun z hz ↦ ?_, hφ_maps⟩
    have hz_lt : ‖z‖ < 3 / 2 := lt_trans (mem_ball_zero_iff.mp hz) (by norm_num)
    exact ((differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_const (4 : ℂ)).sub differentiableAt_id)
      (four_sub_ne_zero_of_lt hz_lt)).differentiableWithinAt
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have hz_lt : ‖z‖ < 3 / 2 := lt_trans (mem_ball_zero_iff.mp hz) (by norm_num)
    have hnum : DifferentiableAt ℂ
        (fun w : ℂ ↦ (((4 : ℂ) ^ (m + 1)) / (m.factorial : ℂ)) * w ^ m) z :=
      (differentiableAt_id.pow m).const_mul _
    have hden : DifferentiableAt ℂ (fun w : ℂ ↦ (4 - w) ^ (m + 1)) z :=
      ((differentiableAt_const (4 : ℂ)).sub differentiableAt_id).pow (m + 1)
    have hden_ne : (4 - z) ^ (m + 1) ≠ 0 :=
      pow_ne_zero (m + 1) (four_sub_ne_zero_of_lt hz_lt)
    exact (hnum.div hden hden_ne).differentiableWithinAt
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hψ_ne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0 := by
    refine ⟨(1 / 2 : ℂ), by rw [mem_ball_zero_iff]; norm_num, ?_⟩
    dsimp only [ψ]
    have h4_half : (4 : ℂ) - 1 / 2 ≠ 0 := four_sub_ne_zero_of_lt (by norm_num)
    exact div_ne_zero
      (mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) hm_ne)
        (pow_ne_zero m (by norm_num)))
      (pow_ne_zero (m + 1) h4_half)
  have hb : @IsBoundedGenWeightedComp (fun _ : ℕ ↦ (1 : ℝ))
      isPaperWeight_const_one.isDiscWeight_sq m ψ φ :=
    isBoundedGenWeightedComp_counterexample m
  have h4_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 4 - z ≠ 0 := fun z hz ↦
    four_sub_ne_zero_of_lt (lt_trans (mem_ball_zero_iff.mp hz) (by norm_num))
  have hP_formula : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      seriesP (fun _ : ℕ ↦ (1 : ℝ)) m ((1 : Circle) : ℂ) a₀ z =
        (m.factorial : ℂ) * (4 : ℂ) ^ (m + 1) / (4 - z) ^ (m + 1) := by
    intro z hz
    rw [Circle.coe_one, seriesP_const_one_eq m ha₀ ha₀_ne hz]
    dsimp only [a₀]
    have hsub : 1 - (1 / 4 : ℂ) * z = (4 - z) / 4 := by ring
    rw [hsub, div_pow, div_div_eq_mul_div]
  refine ⟨ha₀, ha₁, hφ, hb, isPaperWeight_const_one,
    ha₀_ne, ha₁_ne, ha₂_ne, hψ_diff, hψ_ne, ?_, ?_, ?_⟩
  · intro z hz
    have h4z := h4_ne z hz
    have hP_val := hP_formula hz
    have hP_ne : seriesP (fun _ : ℕ ↦ (1 : ℝ)) m ((1 : Circle) : ℂ) a₀ z ≠ 0 := by
      rw [hP_val]
      exact div_ne_zero (mul_ne_zero hm_ne (pow_ne_zero (m + 1) (by norm_num)))
        (pow_ne_zero (m + 1) h4z)
    refine ⟨hP_ne, ?_⟩
    rw [seriesQ_eq_mul_seriesP, hP_val, Circle.coe_one,
      seriesP_const_one_eq (m + 1) ha₀ ha₀_ne hz]
    have hsub : 1 - a₀ * z = (4 - z) / 4 := by dsimp only [a₀]; ring
    rw [hsub, div_pow, div_div_eq_mul_div]
    dsimp only [a₀, a₁, φ]
    simp only [star_one, one_pow, one_mul, Complex.ofReal_one]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ (4 : ℂ) (m + 1), pow_succ (4 - z) (m + 1)]
    have hm1_ne : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have hpow4 : (4 : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
    have hpow4z : (4 - z) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h4z
    field_simp [hm_ne, hm1_ne, h4z, hpow4, hpow4z]
    ring
  · intro z hz
    rw [derivReproducingKernel_apply_eq_pow_mul_seriesP (fun _ : ℕ ↦ (1 : ℝ)) 1 m ha₀ hz,
      hP_formula hz]
    dsimp only [a₂, ψ]
    simp only [Complex.ofReal_one, one_pow, one_mul]
    field_simp [hm_ne]
  · rw [isCSymmetric_genSchwarzConj_iff_kernelEq]
    intro z hz α hα
    have h4z := h4_ne z hz
    have h4α := h4_ne α hα
    have h4zα : 4 - z - α ≠ 0 := by
      intro h0
      have h1 : ‖(4 : ℂ)‖ ≤ ‖(4 - z - α) + z‖ + ‖α‖ := by
        have htri := norm_add_le ((4 - z - α) + z) α
        rwa [show ((4 - z - α) + z) + α = (4 : ℂ) by ring] at htri
      have h2 : ‖(4 - z - α) + z‖ = ‖z‖ := by rw [h0, zero_add]
      have h4eq : ‖(4 : ℂ)‖ = 4 := by norm_num
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hα_lt : ‖α‖ < 1 := mem_ball_zero_iff.mp hα
      rw [h2, h4eq] at h1
      linarith
    have h4αz : 4 - α - z ≠ 0 := by
      rwa [show 4 - α - z = 4 - z - α by ring]
    have hP_step : ∀ {u v : ℂ}, u ∈ Metric.ball (0 : ℂ) 1 → v ∈ Metric.ball (0 : ℂ) 1 →
        4 - u ≠ 0 → 4 - u - v ≠ 0 →
        seriesP (fun _ : ℕ ↦ (1 : ℝ)) m ((1 : Circle) : ℂ) (φ u) v =
          (m.factorial : ℂ) * (4 - u) ^ (m + 1) / (4 - u - v) ^ (m + 1) := by
      intro u v hu hv h4u h4uv
      have hφu_ne : φ u ≠ 0 := by dsimp only [φ]; exact one_div_ne_zero h4u
      rw [Circle.coe_one, seriesP_const_one_eq m (hφ_maps hu) hφu_ne hv]
      have hsub : 1 - φ u * v = (4 - u - v) / (4 - u) := by
        dsimp only [φ]
        field_simp [h4u]
      rw [hsub, div_pow, div_div_eq_mul_div]
    rw [hP_step hα hz h4α h4αz, hP_step hz hα h4z h4zα]
    dsimp only [ψ]
    simp only [Circle.coe_one, star_one, one_mul]
    have hpow4α : (4 - α) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h4α
    have hpow4z : (4 - z) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) h4z
    rw [show 4 - α - z = 4 - z - α by ring]
    field_simp [hm_ne, hpow4α, hpow4z]

/-- **Disproof of Theorem 1 converse necessity** (`main.tex`, lines 174, 289–296): for every
$m \in \mathbb{N}$, it is false that under all standing and Theorem 1 hypotheses (`IsPaperWeight`,
`IsDiscSelfMap`, holomorphic `ψ ≢ 0`, `IsBoundedGenWeightedComp`, , ,
and $J_w$-symmetry) one must have $a_0 = 0 \lor a_1 = 0$. -/
theorem not_theorem1_converse_only_if (m : ℕ) :
    ¬ ∀ (β : ℕ → ℝ) (_hβ : IsPaperWeight β) [IsDiscWeight (fun n ↦ β n ^ 2)]
      (w : Circle) (a₀ a₁ a₂ : ℂ)
      (ha₀ : a₀ ∈ Metric.ball (0 : ℂ) 1) (_ha₁ : a₁ ∈ Metric.ball (0 : ℂ) 1)
      (ψ φ : ℂ → ℂ) (hφ : IsDiscSelfMap φ)
      (_hψ : DifferentiableOn ℂ ψ (Metric.ball (0 : ℂ) 1))
      (_hne : ∃ z ∈ Metric.ball (0 : ℂ) 1, ψ z ≠ 0)
      (hb : IsBoundedGenWeightedComp β m ψ φ),
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        seriesP β m (w : ℂ) a₀ z ≠ 0 ∧
          φ z = a₀ +
            (((β (m + 1) ^ 2 : ℝ) : ℂ) * a₁ * seriesQ β m (w : ℂ) a₀ z) /
              ((m + 1 : ℂ) * (star (w : ℂ)) ^ (m + 1) * ((β m ^ 2 : ℝ) : ℂ) *
                seriesP β m (w : ℂ) a₀ z)) →
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        ψ z = (((β m ^ 2 : ℝ) : ℂ) * a₂ / ((m.factorial : ℂ) ^ 2)) *
          DFunLike.coe (WeightedHardySpace.derivReproducingKernel (fun n ↦ β n ^ 2) m
            (z := (w : ℂ) * star a₀)
            (by
              rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, one_mul, norm_star]
              exact mem_ball_zero_iff.mp ha₀)) z) →
      (genWeightedCompOp β m ψ φ hφ.2 hb).IsCSymmetric (genSchwarzConj β w) →
      a₀ = 0 ∨ a₁ = 0 := by
  intro hall
  obtain ⟨ha₀, ha₁, hφ, hb, hβ, ha₀_ne, ha₁_ne, _, hψ_diff, hψ_ne, heqφ, heqψ, hsym⟩ :=
    theorem1_converse_counterexample m
  have hcontra :=
    @hall (fun _ : ℕ ↦ (1 : ℝ)) hβ isPaperWeight_const_one.isDiscWeight_sq 1
      (1 / 4) (1 / 16) 1 ha₀ ha₁ _ _ hφ hψ_diff hψ_ne hb heqφ heqψ hsym
  rcases hcontra with h0 | h1
  · exact ha₀_ne h0
  · exact ha₁_ne h1

end Theorem1Converse

end Papers.arxiv_2204_10489
