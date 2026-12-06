module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William D. Banks, "Towards the Generalized
   Riemann Hypothesis using only zeros of the Riemann zeta function", arXiv:2205.04576,
   https://arxiv.org/abs/2205.04576, DOI: https://doi.org/10.1007/s40993-023-00426-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Papers.arxiv_2205_04576.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Integral Bounds and Operator Decay Estimates (Lemmas 3.1–3.2)

This module formalizes Lemmas 3.1 and 3.2 of Section 3 (`\label{sec:integralbounds}`) of
Banks (`arXiv:2205.04576`):
- **Lemma 3.1** (`\label{lem:mandalorian}`): $O_{\xi, B}(X^{-1})$ bound for the explicit-formula
  background integral via twofold integration by parts.
- **Lemma 3.2** (`\label{lem:technical}`): smoothness, topological support containment, and
  pointwise decay bounds for the iterated differential-multiplication operators
  $[\mathcal{D}\mathcal{L}]^k$ and $\mathcal{L}[\mathcal{D}\mathcal{L}]^k$ via the finite-sum
  function classes $\mathcal{V}(A, B, C)$, uniformly over all $u_0 \in \mathbb{R}$.

## Main declarations

- `Papers.arxiv_2205_04576.exists_norm_integral_one_sub_inv_cube_sub_le`: Lemma 3.1.
- `Papers.arxiv_2205_04576.opL`, `opD`, `opDL`, `opLDL`, `contDiffOn_opDL_compl`,
  `contDiffOn_opLDL_compl`, `opDL_eq_zero_of_notMem_tsupport`,
  `opLDL_eq_zero_of_notMem_tsupport`, `exists_norm_opDL_le`, `exists_norm_opLDL_le`: Lemma 3.2.

## Source correspondence

- `RH_versus_GRH_v02-uncommented.tex` (`arXiv:2205.04576`),
  Section 3 (`\label{sec:integralbounds}`, lines 271–406).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2205_04576

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Distributions

/-! ### 1. Lemma 3.1 (`lem:mandalorian`) -/

private noncomputable def kernelMandalorian (u : ℝ) : ℂ :=
  1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹

private lemma cube_sub_ne_zero_of_gt_one {u : ℝ} (hu : 1 < u) :
    (u : ℂ) ^ 3 - (u : ℂ) ≠ 0 := by
  have hreal : u ^ 3 - u ≠ 0 := by nlinarith [sq_nonneg (u - 1)]
  intro h0
  apply hreal
  exact_mod_cast h0

private lemma hasDerivAt_kernelMandalorian {u : ℝ} (hu : 1 < u) :
    HasDerivAt kernelMandalorian
      ((3 * (u : ℂ) ^ 2 - 1) / ((u : ℂ) ^ 3 - (u : ℂ)) ^ 2) u := by
  have hne : (u : ℂ) ^ 3 - (u : ℂ) ≠ 0 := cube_sub_ne_zero_of_gt_one hu
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
  have hpoly : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 3 - (t : ℂ)) (3 * (u : ℂ) ^ 2 - 1) u := by
    refine ((hofReal.pow 3).sub hofReal).congr_deriv ?_
    ring
  have hinv : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 3 - (t : ℂ))⁻¹)
      (-(3 * (u : ℂ) ^ 2 - 1) / ((u : ℂ) ^ 3 - (u : ℂ)) ^ 2) u := hpoly.inv hne
  refine (hinv.const_sub 1).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_kernelMandalorian {u : ℝ} (hu : 1 < u) :
    HasDerivAt (fun t : ℝ ↦ (3 * (t : ℂ) ^ 2 - 1) / ((t : ℂ) ^ 3 - (t : ℂ)) ^ 2)
      ((6 * (u : ℂ) * ((u : ℂ) ^ 3 - (u : ℂ)) - 2 * (3 * (u : ℂ) ^ 2 - 1) ^ 2) /
        ((u : ℂ) ^ 3 - (u : ℂ)) ^ 3) u := by
  have hne : (u : ℂ) ^ 3 - (u : ℂ) ≠ 0 := cube_sub_ne_zero_of_gt_one hu
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
  have hnum : HasDerivAt (fun t : ℝ ↦ 3 * (t : ℂ) ^ 2 - 1) (6 * (u : ℂ)) u := by
    refine (((hofReal.pow 2).const_mul 3).sub_const 1).congr_deriv ?_
    ring
  have hbase : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 3 - (t : ℂ)) (3 * (u : ℂ) ^ 2 - 1) u := by
    refine ((hofReal.pow 3).sub hofReal).congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ ((t : ℂ) ^ 3 - (t : ℂ)) ^ 2)
      (2 * ((u : ℂ) ^ 3 - (u : ℂ)) * (3 * (u : ℂ) ^ 2 - 1)) u := by
    refine (hbase.pow 2).congr_deriv ?_
    ring
  refine (hnum.div hden (pow_ne_zero 2 hne)).congr_deriv ?_
  field_simp [hne]

private lemma norm_kernelMandalorian_bounds {u : ℝ} (hu : 2 ≤ u) :
    ‖kernelMandalorian u‖ ≤ 2 ∧
      ‖(3 * (u : ℂ) ^ 2 - 1) / ((u : ℂ) ^ 3 - (u : ℂ)) ^ 2‖ ≤ 12 * u⁻¹ ∧
      ‖(6 * (u : ℂ) * ((u : ℂ) ^ 3 - (u : ℂ)) - 2 * (3 * (u : ℂ) ^ 2 - 1) ^ 2) /
          ((u : ℂ) ^ 3 - (u : ℂ)) ^ 3‖ ≤ 144 * (u ^ 2)⁻¹ := by
  have hu_pos : 0 < u := by linarith
  have hcu3 : u ^ 3 / 2 ≤ u ^ 3 - u := by nlinarith [sq_nonneg (u - 2)]
  have hnorm_sub : ‖(u : ℂ) ^ 3 - (u : ℂ)‖ = u ^ 3 - u := by
    rw [show (u : ℂ) ^ 3 - (u : ℂ) = ((u ^ 3 - u : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by nlinarith [sq_nonneg (u - 2)])]
  have hnorm_num1 : ‖3 * (u : ℂ) ^ 2 - 1‖ ≤ 3 * u ^ 2 := by
    rw [show 3 * (u : ℂ) ^ 2 - 1 = ((3 * u ^ 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_of_nonneg (by nlinarith)]
    linarith
  have hnorm_num2 :
      ‖6 * (u : ℂ) * ((u : ℂ) ^ 3 - (u : ℂ)) - 2 * (3 * (u : ℂ) ^ 2 - 1) ^ 2‖ ≤
        18 * u ^ 4 := by
    rw [show 6 * (u : ℂ) * ((u : ℂ) ^ 3 - (u : ℂ)) - 2 * (3 * (u : ℂ) ^ 2 - 1) ^ 2 =
        ((6 * u * (u ^ 3 - u) - 2 * (3 * u ^ 2 - 1) ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (u ^ 2 - 4)]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [kernelMandalorian]
    calc ‖1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹‖
        ≤ ‖(1 : ℂ)‖ + ‖((u : ℂ) ^ 3 - (u : ℂ))⁻¹‖ := norm_sub_le _ _
      _ = 1 + (u ^ 3 - u)⁻¹ := by rw [norm_one, norm_inv, hnorm_sub]
      _ ≤ 1 + 1 := by
          gcongr
          rw [inv_le_one_iff₀]
          right; nlinarith [sq_nonneg (u - 2)]
      _ = 2 := by norm_num
  · rw [norm_div, norm_pow, hnorm_sub]
    have hden2 : (u ^ 3 / 2) ^ 2 ≤ (u ^ 3 - u) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcu3 2
    have hpow : u ≤ u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 4)]
    calc ‖3 * (u : ℂ) ^ 2 - 1‖ / (u ^ 3 - u) ^ 2
        ≤ (3 * u ^ 2) / (u ^ 3 / 2) ^ 2 :=
          div_le_div₀ (by positivity) hnorm_num1 (by positivity) hden2
      _ = 12 * (u ^ 4)⁻¹ := by field_simp [hu_pos.ne']; ring
      _ ≤ 12 * u⁻¹ := by gcongr
  · rw [norm_div, norm_pow, hnorm_sub]
    have hden3 : (u ^ 3 / 2) ^ 3 ≤ (u ^ 3 - u) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hcu3 3
    have hpow : u ^ 2 ≤ u ^ 5 := by nlinarith [sq_nonneg (u ^ 2 - 4)]
    calc ‖6 * (u : ℂ) * ((u : ℂ) ^ 3 - (u : ℂ)) - 2 * (3 * (u : ℂ) ^ 2 - 1) ^ 2‖ /
            (u ^ 3 - u) ^ 3
        ≤ (18 * u ^ 4) / (u ^ 3 / 2) ^ 3 :=
          div_le_div₀ (by positivity) hnorm_num2 (by positivity) hden3
      _ = 144 * (u ^ 5)⁻¹ := by field_simp [hu_pos.ne']; ring
      _ ≤ 144 * (u ^ 2)⁻¹ := by gcongr

private lemma exists_norm_iteratedDeriv_le_of_testFunction
    (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (i : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, ‖iteratedDeriv i (F : ℝ → ℂ) u‖ ≤ M := by
  have hcont : Continuous (fun u : ℝ ↦ ‖iteratedDeriv i (F : ℝ → ℂ) u‖) :=
    (F.contDiff.continuous_iteratedDeriv i (by simp)).norm
  obtain ⟨a, b, _, hab, hsupp⟩ := exists_Icc_tsupport_subset F
  obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hcont.continuousOn
  refine ⟨max 1 (‖iteratedDeriv i (F : ℝ → ℂ) u₀‖ + 1), lt_max_of_lt_left zero_lt_one, fun u ↦ ?_⟩
  by_cases hu : u ∈ Icc a b
  · exact (hu₀ hu).trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  · have hnot : u ∉ tsupport (F : ℝ → ℂ) := fun hm ↦ hu (hsupp hm)
    have hopen : IsOpen (tsupport (F : ℝ → ℂ))ᶜ := (isClosed_tsupport (F : ℝ → ℂ)).isOpen_compl
    have hev : (F : ℝ → ℂ) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have hzero : iteratedDeriv i (F : ℝ → ℂ) u = 0 := by
      rw [hev.iteratedDeriv i |>.eq_of_nhds]
      exact iteratedDeriv_const_zero
    rw [hzero, norm_zero]
    positivity

private lemma hasDerivAt_fourierChar_neg_mul (ξ u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.fourierChar (-t * ξ) : ℂ))
      ((-2 * Real.pi * Complex.I * (ξ : ℂ)) * (Real.fourierChar (-u * ξ) : ℂ)) u := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -t * ξ) (-ξ) u := by
    simpa using ((hasDerivAt_id u).neg).mul_const ξ
  refine ((Real.hasDerivAt_fourierChar (-u * ξ)).scomp u hlin).congr_deriv ?_
  rw [Complex.real_smul]
  push_cast
  ring

/-- For every $\xi > 0$ and $B \in C_c^\infty(\mathbb{R}^+)$, the integral
$\int_0^\infty (1 - (u^3 - u)^{-1}) \mathbf{e}(-u \xi) B(u / X)\,du$ satisfies an explicit
$O_{\xi, B}(X^{-1})$ upper bound for all $X > X_B$. -/
theorem exists_norm_integral_one_sub_inv_cube_sub_le (ξ : ℝ) (hξ : 0 < ξ)
    (B : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, cutoffX B < X →
      ‖∫ u in Set.Ioi (0 : ℝ),
        (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * (Real.fourierChar (-u * ξ) : ℂ) * B (u / X)‖ ≤
        C * X⁻¹ := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_Icc_tsupport_subset B
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_norm_iteratedDeriv_le_of_testFunction B 0
  obtain ⟨M₁, hM₁_pos, hM₁⟩ := exists_norm_iteratedDeriv_le_of_testFunction B 1
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_norm_iteratedDeriv_le_of_testFunction B 2
  set K : ℝ := 144 * a ^ (-2 : ℝ) * M₀ + 24 * a⁻¹ * M₁ + 2 * M₂
  have hb_pos : 0 < b := ha.trans hab
  have hK_pos : 0 < K := by positivity
  set C : ℝ := b * K / (4 * Real.pi ^ 2 * ξ ^ 2)
  refine ⟨C, by positivity, fun X hX ↦ ?_⟩
  have hX_pos : 0 < X := (cutoffX_pos B).trans hX
  let k₁ : ℝ → ℂ := fun u ↦ (3 * (u : ℂ) ^ 2 - 1) / ((u : ℂ) ^ 3 - (u : ℂ)) ^ 2
  let k₂ : ℝ → ℂ := fun u ↦
    (6 * (u : ℂ) * ((u : ℂ) ^ 3 - (u : ℂ)) - 2 * (3 * (u : ℂ) ^ 2 - 1) ^ 2) /
      ((u : ℂ) ^ 3 - (u : ℂ)) ^ 3
  let b₀ : ℝ → ℂ := fun u ↦ B (u / X)
  let b₁ : ℝ → ℂ := fun u ↦ (X⁻¹ : ℂ) * deriv (B : ℝ → ℂ) (u / X)
  let b₂ : ℝ → ℂ := fun u ↦ ((X ^ 2)⁻¹ : ℂ) * iteratedDeriv 2 (B : ℝ → ℂ) (u / X)
  let g₀ : ℝ → ℂ := fun u ↦ kernelMandalorian u * b₀ u
  let g₁ : ℝ → ℂ := fun u ↦ k₁ u * b₀ u + kernelMandalorian u * b₁ u
  let g₂ : ℝ → ℂ := fun u ↦ k₂ u * b₀ u + 2 * k₁ u * b₁ u + kernelMandalorian u * b₂ u
  have hb₀_deriv : ∀ u : ℝ, HasDerivAt b₀ (b₁ u) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t / X) X⁻¹ u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const X⁻¹
    have hd : HasDerivAt (B : ℝ → ℂ) (deriv (B : ℝ → ℂ) (u / X)) (u / X) :=
      (B.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    refine (hd.scomp u hlin).congr_deriv ?_
    dsimp only [b₁]
    rw [Complex.real_smul]
    push_cast
    ring
  have hb₁_deriv : ∀ u : ℝ, HasDerivAt b₁ (b₂ u) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ t / X) X⁻¹ u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).mul_const X⁻¹
    have hd : HasDerivAt (deriv (B : ℝ → ℂ)) (deriv (deriv (B : ℝ → ℂ)) (u / X)) (u / X) := by
      have hdiff1 : Differentiable ℝ (iteratedDeriv 1 (B : ℝ → ℂ)) :=
        B.contDiff.differentiable_iteratedDeriv 1 (by simp)
      rw [iteratedDeriv_one] at hdiff1
      exact hdiff1.differentiableAt.hasDerivAt
    refine ((hd.scomp u hlin).const_mul (X⁻¹ : ℂ)).congr_deriv ?_
    dsimp only [b₂]
    rw [Complex.real_smul, show iteratedDeriv 2 (B : ℝ → ℂ) = deriv (deriv (B : ℝ → ℂ)) by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
    push_cast; field_simp [hX_pos.ne']
  have hg₀_deriv : ∀ u : ℝ, 1 < u → HasDerivAt g₀ (g₁ u) u := fun u hu ↦
    (hasDerivAt_kernelMandalorian hu).mul (hb₀_deriv u)
  have hg₁_deriv : ∀ u : ℝ, 1 < u → HasDerivAt g₁ (g₂ u) u := fun u hu ↦ by
    have hp1 := (hasDerivAt_deriv_kernelMandalorian hu).mul (hb₀_deriv u)
    have hp2 := (hasDerivAt_kernelMandalorian hu).mul (hb₁_deriv u)
    refine (hp1.add hp2).congr_deriv ?_
    dsimp only [g₂, k₁, k₂]; ring
  have hvanish_out : ∀ u : ℝ, u ∉ Icc (max 2 (X * a)) (X * b) →
      b₀ u = 0 ∧ b₁ u = 0 ∧ b₂ u = 0 := by
    intro u hu
    have hnot : u / X ∉ tsupport (B : ℝ → ℂ) := by
      intro hmem
      apply hu
      have hab_mem := hsupp hmem
      have h2 := two_le_of_div_mem_tsupport_of_cutoffX_lt hX hmem
      exact ⟨max_le h2 ((le_div_iff₀' hX_pos).mp hab_mem.1),
        (div_le_iff₀' hX_pos).mp hab_mem.2⟩
    have hopen : IsOpen (tsupport (B : ℝ → ℂ))ᶜ := (isClosed_tsupport (B : ℝ → ℂ)).isOpen_compl
    have hev : (B : ℝ → ℂ) =ᶠ[𝓝 (u / X)] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have h0 : B (u / X) = 0 := image_eq_zero_of_notMem_tsupport hnot
    have h1 : deriv (B : ℝ → ℂ) (u / X) = 0 := by
      rw [← iteratedDeriv_one, hev.iteratedDeriv 1 |>.eq_of_nhds, iteratedDeriv_const_zero]
    have h2 : iteratedDeriv 2 (B : ℝ → ℂ) (u / X) = 0 := by
      rw [hev.iteratedDeriv 2 |>.eq_of_nhds, iteratedDeriv_const_zero]
    exact ⟨h0, by simp [b₁, h1], by simp [b₂, h2]⟩
  set R : ℝ := max 3 (X * b + 1)
  have h1_lt_R : (3 / 2 : ℝ) < R := by
    have : (3 : ℝ) ≤ R := le_max_left _ _
    linarith
  have hg_end_left : g₀ (3 / 2) = 0 ∧ g₁ (3 / 2) = 0 := by
    have hout : (3 / 2 : ℝ) ∉ Icc (max 2 (X * a)) (X * b) := fun hm ↦ by
      have : (2 : ℝ) ≤ max 2 (X * a) := le_max_left _ _
      linarith [hm.1]
    obtain ⟨hb0, hb1, _⟩ := hvanish_out (3 / 2) hout
    exact ⟨by simp [g₀, hb0], by simp [g₁, hb0, hb1]⟩
  have hg_end_right : g₀ R = 0 ∧ g₁ R = 0 := by
    have hout : R ∉ Icc (max 2 (X * a)) (X * b) := fun hm ↦ by
      have : X * b + 1 ≤ R := le_max_right _ _
      linarith [hm.2]
    obtain ⟨hb0, hb1, _⟩ := hvanish_out R hout
    exact ⟨by simp [g₀, hb0], by simp [g₁, hb0, hb1]⟩
  set w0 : ℂ := -2 * Real.pi * Complex.I * (ξ : ℂ)
  have hw0_ne : w0 ≠ 0 := by
    dsimp only [w0]
    have hξc : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpic) Complex.I_ne_zero) hξc
  let E : ℝ → ℂ := fun u ↦ (Real.fourierChar (-u * ξ) : ℂ)
  have hE_deriv : ∀ u : ℝ, HasDerivAt E (w0 * E u) u := fun u ↦ hasDerivAt_fourierChar_neg_mul ξ u
  have hprim : ∀ u ∈ uIcc (3 / 2) R,
      HasDerivAt (fun t : ℝ ↦ (g₀ t / w0 - g₁ t / w0 ^ 2) * E t)
        (g₀ u * E u - (g₂ u / w0 ^ 2) * E u) u := by
    intro u hu
    rw [uIcc_of_le h1_lt_R.le] at hu
    have hu1 : 1 < u := by linarith [hu.1]
    have hd_bracket : HasDerivAt (fun t : ℝ ↦ g₀ t / w0 - g₁ t / w0 ^ 2)
        (g₁ u / w0 - g₂ u / w0 ^ 2) u :=
      ((hg₀_deriv u hu1).div_const w0).sub ((hg₁_deriv u hu1).div_const (w0 ^ 2))
    refine (hd_bracket.mul (hE_deriv u)).congr_deriv ?_
    field_simp [hw0_ne]
    ring
  have hcont_lhs : ContinuousOn (fun u : ℝ ↦ g₀ u * E u) (uIcc (3 / 2) R) := by
    rw [uIcc_of_le h1_lt_R.le]
    refine ContinuousOn.mul ?_ (by fun_prop)
    intro u hu
    exact ((hg₀_deriv u (by linarith [hu.1])).continuousAt).continuousWithinAt
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ (g₂ u / w0 ^ 2) * E u) (uIcc (3 / 2) R) := by
    rw [uIcc_of_le h1_lt_R.le]
    have hden_ne : ∀ u ∈ Icc (3 / 2) R, ((u : ℂ) ^ 3 - (u : ℂ)) ≠ 0 :=
      fun u hu ↦ cube_sub_ne_zero_of_gt_one (by linarith [hu.1])
    have hk1_c : ContinuousOn k₁ (Icc (3 / 2) R) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ pow_ne_zero 2 (hden_ne u hu)
    have hk2_c : ContinuousOn k₂ (Icc (3 / 2) R) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ pow_ne_zero 3 (hden_ne u hu)
    have hk0_c : ContinuousOn kernelMandalorian (Icc (3 / 2) R) :=
      continuousOn_const.sub (ContinuousOn.inv₀ (by fun_prop) hden_ne)
    have hb0_c : Continuous b₀ := B.continuous.comp (continuous_id.div_const X)
    have hb1_c : Continuous b₁ := by
      have hc1 : Continuous (deriv (B : ℝ → ℂ)) := by
        rw [← iteratedDeriv_one]
        exact B.contDiff.continuous_iteratedDeriv 1 (by simp)
      exact continuous_const.mul (hc1.comp (continuous_id.div_const X))
    have hb2_c : Continuous b₂ :=
      continuous_const.mul ((B.contDiff.continuous_iteratedDeriv 2 (by simp)).comp
        (continuous_id.div_const X))
    have hg2_c : ContinuousOn g₂ (Icc (3 / 2) R) :=
      ((hk2_c.mul hb0_c.continuousOn).add ((continuousOn_const.mul hk1_c).mul hb1_c.continuousOn))
        |>.add (hk0_c.mul hb2_c.continuousOn)
    exact (hg2_c.div_const (w0 ^ 2)).mul (by fun_prop : Continuous E).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
    (hcont_lhs.intervalIntegrable.sub hcont_rhs.intervalIntegrable)
  rw [intervalIntegral.integral_sub hcont_lhs.intervalIntegrable hcont_rhs.intervalIntegrable,
    hg_end_left.1, hg_end_left.2, hg_end_right.1, hg_end_right.2] at hftc
  have hibp : ∫ u in (3 / 2)..R, g₀ u * E u = ∫ u in (3 / 2)..R, (g₂ u / w0 ^ 2) * E u := by
    linear_combination hftc
  have hset_eq : ∫ u in Set.Ioi (0 : ℝ),
      (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * (Real.fourierChar (-u * ξ) : ℂ) * B (u / X) =
      ∫ u in (3 / 2)..R, g₀ u * E u := by
    rw [intervalIntegral.integral_of_le h1_lt_R.le]
    have hsub : Ioc (3 / 2) R ⊆ Ioi (0 : ℝ) := fun u hu ↦ by
      simp only [mem_Ioi]; linarith [hu.1]
    calc ∫ u in Set.Ioi (0 : ℝ),
            (1 - ((u : ℂ) ^ 3 - (u : ℂ))⁻¹) * (Real.fourierChar (-u * ξ) : ℂ) * B (u / X)
        = ∫ u in Set.Ioi (0 : ℝ), g₀ u * E u := by
            refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
            dsimp only [g₀, kernelMandalorian, b₀, E]
            ring
      _ = ∫ u in Ioc (3 / 2) R, g₀ u * E u := by
            refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
              measurableSet_Ioi.nullMeasurableSet hsub ?_
            refine Eventually.of_forall fun u ⟨_, hu_not⟩ ↦ ?_
            have hout : u ∉ Icc (max 2 (X * a)) (X * b) := fun hm ↦
              hu_not ⟨by linarith [hm.1, le_max_left 2 (X * a)],
                by linarith [hm.2, le_max_right 3 (X * b + 1)]⟩
            simp [g₀, (hvanish_out u hout).1]
  have hw0_norm : ‖w0 ^ 2‖ = 4 * Real.pi ^ 2 * ξ ^ 2 := by
    dsimp only [w0]
    rw [norm_pow, norm_mul, norm_mul, norm_mul, norm_neg,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
      Complex.norm_of_nonneg hξ.le]
    ring
  have hg2_bound : ∀ u : ℝ, ‖(g₂ u / w0 ^ 2) * E u‖ ≤
      (Icc (max 2 (X * a)) (X * b)).indicator
        (fun _ ↦ K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2)) u := by
    intro u
    by_cases hu : u ∈ Icc (max 2 (X * a)) (X * b)
    · rw [indicator_of_mem hu, norm_mul, Circle.norm_coe, mul_one, norm_div, hw0_norm]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hu2 : 2 ≤ u := (le_max_left 2 (X * a)).trans hu.1
      have hXa : X * a ≤ u := (le_max_right 2 (X * a)).trans hu.1
      have hu_pos : 0 < u := by linarith
      obtain ⟨hk0, hk1, hk2⟩ := norm_kernelMandalorian_bounds hu2
      have h_inv_u : u⁻¹ ≤ a⁻¹ * X⁻¹ := by
        rw [← mul_inv]
        exact inv_anti₀ (by positivity) (by linarith)
      have h_inv_u2 : (u ^ 2)⁻¹ ≤ a ^ (-2 : ℝ) * (X ^ 2)⁻¹ := by
        have hsq : (X * a) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hXa 2
        have hinv := inv_anti₀ (by positivity) hsq
        rwa [mul_pow, mul_inv, mul_comm ((X ^ 2)⁻¹),
          show (a ^ 2)⁻¹ = a ^ (-2 : ℝ) by rw [Real.rpow_neg ha.le, Real.rpow_two]] at hinv
      have hb0_le : ‖b₀ u‖ ≤ M₀ := by simpa [b₀] using hM₀ (u / X)
      have hb1_le : ‖b₁ u‖ ≤ X⁻¹ * M₁ := by
        dsimp only [b₁]
        rw [norm_mul, norm_inv, Complex.norm_of_nonneg hX_pos.le, ← iteratedDeriv_one]
        exact mul_le_mul_of_nonneg_left (hM₁ (u / X)) (by positivity)
      have hb2_le : ‖b₂ u‖ ≤ (X ^ 2)⁻¹ * M₂ := by
        dsimp only [b₂]
        rw [norm_mul, norm_inv, norm_pow, Complex.norm_of_nonneg hX_pos.le]
        exact mul_le_mul_of_nonneg_left (hM₂ (u / X)) (by positivity)
      have ht1 : ‖k₂ u * b₀ u‖ ≤ 144 * a ^ (-2 : ℝ) * M₀ * (X ^ 2)⁻¹ := by
        rw [norm_mul]
        calc ‖k₂ u‖ * ‖b₀ u‖
            ≤ (144 * (u ^ 2)⁻¹) * M₀ := mul_le_mul hk2 hb0_le (norm_nonneg _) (by positivity)
          _ ≤ (144 * (a ^ (-2 : ℝ) * (X ^ 2)⁻¹)) * M₀ := by gcongr
          _ = 144 * a ^ (-2 : ℝ) * M₀ * (X ^ 2)⁻¹ := by ring
      have ht2 : ‖2 * k₁ u * b₁ u‖ ≤ 24 * a⁻¹ * M₁ * (X ^ 2)⁻¹ := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        calc 2 * ‖k₁ u‖ * ‖b₁ u‖
            ≤ 2 * (12 * u⁻¹) * (X⁻¹ * M₁) := by
              gcongr
          _ ≤ 2 * (12 * (a⁻¹ * X⁻¹)) * (X⁻¹ * M₁) := by gcongr
          _ = 24 * a⁻¹ * M₁ * (X ^ 2)⁻¹ := by field_simp [hX_pos.ne']; ring
      have ht3 : ‖kernelMandalorian u * b₂ u‖ ≤ 2 * M₂ * (X ^ 2)⁻¹ := by
        rw [norm_mul]
        calc ‖kernelMandalorian u‖ * ‖b₂ u‖
            ≤ 2 * ((X ^ 2)⁻¹ * M₂) := mul_le_mul hk0 hb2_le (norm_nonneg _) (by positivity)
          _ = 2 * M₂ * (X ^ 2)⁻¹ := by ring
      dsimp only [g₂, K]
      calc ‖k₂ u * b₀ u + 2 * k₁ u * b₁ u + kernelMandalorian u * b₂ u‖
          ≤ ‖k₂ u * b₀ u‖ + ‖2 * k₁ u * b₁ u‖ + ‖kernelMandalorian u * b₂ u‖ :=
            norm_add₃_le
        _ ≤ 144 * a ^ (-2 : ℝ) * M₀ * (X ^ 2)⁻¹ + 24 * a⁻¹ * M₁ * (X ^ 2)⁻¹ +
              2 * M₂ * (X ^ 2)⁻¹ := by gcongr
        _ = (144 * a ^ (-2 : ℝ) * M₀ + 24 * a⁻¹ * M₁ + 2 * M₂) * (X ^ 2)⁻¹ := by ring
    · rw [indicator_of_notMem hu]
      obtain ⟨hb0, hb1, hb2⟩ := hvanish_out u hu
      simp [g₂, hb0, hb1, hb2]
  rw [hset_eq, hibp]
  have hind_int : IntervalIntegrable
      ((Icc (max 2 (X * a)) (X * b)).indicator
        (fun _ ↦ K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2))) volume (3 / 2) R := by
    refine Integrable.intervalIntegrable ?_
    exact (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  calc ‖∫ u in (3 / 2)..R, (g₂ u / w0 ^ 2) * E u‖
      ≤ ∫ u in (3 / 2)..R, (Icc (max 2 (X * a)) (X * b)).indicator
          (fun _ ↦ K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2)) u :=
        intervalIntegral.norm_integral_le_of_norm_le h1_lt_R.le
          (Eventually.of_forall fun u _ ↦ hg2_bound u) hind_int
    _ = ∫ u in Ioc (3 / 2) R, (Icc (max 2 (X * a)) (X * b)).indicator
          (fun _ ↦ K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2)) u :=
        intervalIntegral.integral_of_le h1_lt_R.le
    _ ≤ ∫ u : ℝ, (Icc (max 2 (X * a)) (X * b)).indicator
          (fun _ ↦ K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2)) u := by
        refine setIntegral_le_integral
          ((integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator
            measurableSet_Icc)
          (Eventually.of_forall fun u ↦ indicator_nonneg (fun _ _ ↦ by positivity) u)
    _ = volume.real (Icc (max 2 (X * a)) (X * b)) *
          (K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2)) := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
    _ ≤ (X * b) * (K * (X ^ 2)⁻¹ / (4 * Real.pi ^ 2 * ξ ^ 2)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Real.volume_real_Icc]
        rcases le_or_gt (max 2 (X * a)) (X * b) with hle | hgt
        · rw [max_eq_left (sub_nonneg.mpr hle)]
          have : 0 < max 2 (X * a) := lt_of_lt_of_le (by norm_num) (le_max_left 2 (X * a))
          linarith
        · rw [max_eq_right (sub_nonpos.mpr hgt.le)]
          positivity
    _ = C * X⁻¹ := by
        dsimp only [C]
        field_simp [hX_pos.ne', hξ.ne', Real.pi_ne_zero]

/-! ### 2. Lemma 3.2 (`lem:technical`) -/

/-- Multiplication-division operator $\mathcal{L}_{u_0} F(u) = u F(u) / (u_0 - u)$. -/
noncomputable def opL (u₀ : ℝ) (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  (u : ℂ) * F u / ((u₀ - u : ℝ) : ℂ)

/-- Defining formula for `opL`. -/
theorem opL_def (u₀ : ℝ) (F : ℝ → ℂ) (u : ℝ) :
    opL u₀ F u = (u : ℂ) * F u / ((u₀ - u : ℝ) : ℂ) := by
  rfl

/-- Differentiation operator $\mathcal{D} F(u) = F'(u)$. -/
noncomputable def opD (F : ℝ → ℂ) (u : ℝ) : ℂ :=
  deriv F u

/-- Defining formula for `opD`. -/
theorem opD_def (F : ℝ → ℂ) (u : ℝ) : opD F u = deriv F u := by
  rfl

/-- Iterated operator $[\mathcal{D}\mathcal{L}]^k F =
(\mathcal{D} \circ \mathcal{L}_{u_0})^k F$. -/
noncomputable def opDL (u₀ : ℝ) (k : ℕ) (F : ℝ → ℂ) : ℝ → ℂ :=
  (opD ∘ opL u₀)^[k] F

/-- Defining formula for `opDL`. -/
theorem opDL_def (u₀ : ℝ) (k : ℕ) (F : ℝ → ℂ) :
    opDL u₀ k F = (opD ∘ opL u₀)^[k] F := by
  rfl

/-- Operator $\mathcal{L}[\mathcal{D}\mathcal{L}]^k F =
\mathcal{L}_{u_0}([\mathcal{D}\mathcal{L}]^k F)$. -/
noncomputable def opLDL (u₀ : ℝ) (k : ℕ) (F : ℝ → ℂ) : ℝ → ℂ :=
  opL u₀ (opDL u₀ k F)

/-- Defining formula for `opLDL`. -/
theorem opLDL_def (u₀ : ℝ) (k : ℕ) (F : ℝ → ℂ) :
    opLDL u₀ k F = opL u₀ (opDL u₀ k F) := by
  rfl

@[simp, grind =]
theorem opDL_zero (u₀ : ℝ) (F : ℝ → ℂ) : opDL u₀ 0 F = F := by
  rfl

@[simp, grind =]
theorem opDL_succ (u₀ : ℝ) (k : ℕ) (F : ℝ → ℂ) :
    opDL u₀ (k + 1) F = opD (opL u₀ (opDL u₀ k F)) := by
  rw [opDL_def, opDL_def, Function.iterate_succ_apply']
  rfl

@[simp, grind =]
theorem opLDL_eq (u₀ : ℝ) (k : ℕ) (F : ℝ → ℂ) :
    opLDL u₀ k F = opL u₀ (opDL u₀ k F) := by
  rfl

private noncomputable def classVTerm
    (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) (B h j : ℕ) (u : ℝ) : ℂ :=
  (u : ℂ) ^ h * iteratedDeriv (h + B - j) (F : ℝ → ℂ) u / ((u₀ - u : ℝ) : ℂ) ^ j

private def classVIdx (A B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (A + 1)) ×ˢ (Finset.Icc A (A + B))).filter fun p ↦ p.2 ≤ p.1 + B

private lemma mem_classVIdx {A B : ℕ} {p : ℕ × ℕ} :
    p ∈ classVIdx A B ↔ p.1 ≤ A ∧ A ≤ p.2 ∧ p.2 ≤ A + B ∧ p.2 ≤ p.1 + B := by
  simp only [classVIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Icc,
    Nat.lt_succ_iff]
  tauto

private def InClassV (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ)
    (A B : ℕ) (C : ℝ) (G : ℝ → ℂ) : Prop :=
  ∃ c : ℕ × ℕ → ℂ, (∀ p, p ∉ classVIdx A B → c p = 0) ∧ (∀ p, ‖c p‖ ≤ C) ∧
    ∀ u : ℝ, u ≠ u₀ →
      G u = ∑ p ∈ classVIdx A B, c p * classVTerm F u₀ B p.1 p.2 u

private lemma inClassV_base (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) :
    InClassV F u₀ 0 0 1 (F : ℝ → ℂ) := by
  refine ⟨fun p ↦ if p = (0, 0) then 1 else 0, fun p hp ↦ ?_, fun p ↦ ?_, fun u _ ↦ ?_⟩
  · have hne : p ≠ (0, 0) := fun h ↦ hp (by rw [h, mem_classVIdx]; simp)
    simp [hne]
  · dsimp only
    split_ifs <;> simp
  · have hidx : classVIdx 0 0 = {(0, 0)} := by
      ext ⟨h, j⟩
      simp only [mem_classVIdx, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hidx, Finset.sum_singleton]
    simp [classVTerm]

private lemma inClassV_add {F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {u₀ : ℝ}
    {A B : ℕ} {C₁ C₂ : ℝ} {G₁ G₂ : ℝ → ℂ}
    (h₁ : InClassV F u₀ A B C₁ G₁) (h₂ : InClassV F u₀ A B C₂ G₂) :
    InClassV F u₀ A B (C₁ + C₂) (fun u ↦ G₁ u + G₂ u) := by
  obtain ⟨c₁, hc₁_out, hc₁_le, hG₁⟩ := h₁
  obtain ⟨c₂, hc₂_out, hc₂_le, hG₂⟩ := h₂
  refine ⟨fun p ↦ c₁ p + c₂ p, fun p hp ↦ by simp [hc₁_out p hp, hc₂_out p hp], fun p ↦ ?_,
    fun u hu ↦ ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hc₁_le p) (hc₂_le p))
  · dsimp only
    rw [hG₁ u hu, hG₂ u hu, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring

private lemma inClassV_mono_C {F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {u₀ : ℝ}
    {A B : ℕ} {C₁ C₂ : ℝ} (hC : C₁ ≤ C₂) {G : ℝ → ℂ} (hG : InClassV F u₀ A B C₁ G) :
    InClassV F u₀ A B C₂ G := by
  obtain ⟨c, hc_out, hc_le, hG_eq⟩ := hG
  exact ⟨c, hc_out, fun p ↦ (hc_le p).trans hC, hG_eq⟩

private lemma inClassV_opL {F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {u₀ : ℝ}
    {A B : ℕ} {C : ℝ} (hC : 0 ≤ C) {G : ℝ → ℂ} (hG : InClassV F u₀ A B C G) :
    InClassV F u₀ (A + 1) B C (opL u₀ G) := by
  obtain ⟨c, hc_out, hc_le, hG_eq⟩ := hG
  let c' : ℕ × ℕ → ℂ := fun p ↦ if 1 ≤ p.1 ∧ 1 ≤ p.2 then c (p.1 - 1, p.2 - 1) else 0
  refine ⟨c', fun p hp ↦ ?_, fun p ↦ ?_, fun u hu ↦ ?_⟩
  · dsimp only [c']
    split_ifs with h1
    · refine hc_out (p.1 - 1, p.2 - 1) fun hmem ↦ hp ?_
      rw [mem_classVIdx] at hmem ⊢
      omega
    · rfl
  · dsimp only [c']
    split_ifs
    · exact hc_le _
    · simp [hC]
  · rw [opL_def, hG_eq u hu, Finset.mul_sum, Finset.sum_div]
    symm
    refine Finset.sum_bij_ne_zero (fun p _ _ ↦ (p.1 - 1, p.2 - 1)) ?_ ?_ ?_ ?_
    · intro p hp hne
      have h1 : 1 ≤ p.1 ∧ 1 ≤ p.2 := by
        by_contra hnot
        exact hne (by simp [c', hnot])
      rw [mem_classVIdx] at hp ⊢
      omega
    · intro p₁ _ hne₁ p₂ _ hne₂ heq
      have h1 : 1 ≤ p₁.1 ∧ 1 ≤ p₁.2 := by by_contra hn; exact hne₁ (by simp [c', hn])
      have h2 : 1 ≤ p₂.1 ∧ 1 ≤ p₂.2 := by by_contra hn; exact hne₂ (by simp [c', hn])
      ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;> dsimp at this <;>
        omega
    · intro q hq hne
      refine ⟨(q.1 + 1, q.2 + 1), ?_, ?_, by simp⟩
      · rw [mem_classVIdx] at hq ⊢
        omega
      · intro h0
        apply hne
        have hterm : classVTerm F u₀ B (q.1 + 1) (q.2 + 1) u =
            (u : ℂ) * classVTerm F u₀ B q.1 q.2 u / ((u₀ - u : ℝ) : ℂ) := by
          dsimp only [classVTerm]
          have hsub : q.1 + 1 + B - (q.2 + 1) = q.1 + B - q.2 := by omega
          rw [hsub, pow_succ, pow_succ]
          ring
        have hc' : c' (q.1 + 1, q.2 + 1) = c q := by simp [c']
        rw [hc', hterm] at h0
        linear_combination h0
    · intro p hp hne
      have h1 : 1 ≤ p.1 ∧ 1 ≤ p.2 := by by_contra hn; exact hne (by simp [c', hn])
      have hc' : c' p = c (p.1 - 1, p.2 - 1) := by simp [c', h1]
      rw [hc']
      dsimp only [classVTerm]
      have hsub : p.1 - 1 + B - (p.2 - 1) = p.1 + B - p.2 := by omega
      have hpow1 : (u : ℂ) ^ p.1 = (u : ℂ) ^ (p.1 - 1) * (u : ℂ) := by
        conv_lhs => rw [show p.1 = (p.1 - 1) + 1 by omega]
        exact pow_succ _ _
      have hpow2 : ((u₀ - u : ℝ) : ℂ) ^ p.2 =
          ((u₀ - u : ℝ) : ℂ) ^ (p.2 - 1) * ((u₀ - u : ℝ) : ℂ) := by
        conv_lhs => rw [show p.2 = (p.2 - 1) + 1 by omega]
        exact pow_succ _ _
      rw [hsub, hpow1, hpow2]
      ring

private lemma contDiff_iteratedDeriv_testFunction
    (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (n : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv n (F : ℝ → ℂ)) := by
  induction n with
  | zero =>
    simpa [iteratedDeriv_zero] using F.contDiff
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma hasDerivAt_classVTerm
    (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) (B h j : ℕ) {u : ℝ}
    (hu : u ≠ u₀) (hij : j ≤ h + B) :
    HasDerivAt (classVTerm F u₀ B h j)
      ((if 1 ≤ h then (h : ℂ) * classVTerm F u₀ (B + 1) (h - 1) j u else 0) +
        classVTerm F u₀ (B + 1) h j u +
        (j : ℂ) * classVTerm F u₀ (B + 1) h (j + 1) u) u := by
  have hsub_ne : ((u₀ - u : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hu.symm)
  have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt (x := u)
  have hpow_u : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ h)
      (if 1 ≤ h then (h : ℂ) * (u : ℂ) ^ (h - 1) else 0) u := by
    rcases h with _ | h'
    · simpa using hasDerivAt_const u (1 : ℂ)
    · refine (hofReal.pow (h' + 1)).congr_deriv ?_
      simp
  have hd_F : HasDerivAt (iteratedDeriv (h + B - j) (F : ℝ → ℂ))
      (iteratedDeriv (h + (B + 1) - j) (F : ℝ → ℂ) u) u := by
    have hdiff : Differentiable ℝ (iteratedDeriv (h + B - j) (F : ℝ → ℂ)) :=
      (contDiff_iteratedDeriv_testFunction F (h + B - j)).differentiable (by simp)
    have hsucc : h + (B + 1) - j = (h + B - j) + 1 := by omega
    rw [hsucc, iteratedDeriv_succ]
    exact hdiff.differentiableAt.hasDerivAt
  have hnum := hpow_u.mul hd_F
  have hbase_den : HasDerivAt (fun t : ℝ ↦ ((u₀ - t : ℝ) : ℂ)) (-1) u := by
    have hsub_r : HasDerivAt (fun t : ℝ ↦ u₀ - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub u₀
    refine (Complex.ofRealCLM.hasDerivAt.scomp u hsub_r).congr_deriv ?_
    simp
  have hden : HasDerivAt (fun t : ℝ ↦ ((u₀ - t : ℝ) : ℂ) ^ j)
      (-(j : ℂ) * ((u₀ - u : ℝ) : ℂ) ^ (j - 1)) u := by
    rcases j with _ | j'
    · simpa using hasDerivAt_const u (1 : ℂ)
    · refine (hbase_den.pow (j' + 1)).congr_deriv ?_
      simp; ring
  refine (hnum.div hden (pow_ne_zero j hsub_ne)).congr_deriv ?_
  dsimp only [classVTerm, Pi.mul_apply]
  have hidx3 : h + (B + 1) - (j + 1) = h + B - j := by omega
  rw [hidx3]
  split_ifs with hh1
  · have hidx1 : h - 1 + (B + 1) - j = h + B - j := by omega
    rw [hidx1]
    rcases j with _ | j'
    · simp; ring
    · simp only [Nat.add_sub_cancel]
      field_simp [hsub_ne]
      ring
  · rcases j with _ | j'
    · simp
    · simp only [Nat.add_sub_cancel]
      field_simp [hsub_ne]
      ring

private lemma inClassV_opD {F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {u₀ : ℝ}
    {A B : ℕ} {C : ℝ} (hC : 0 ≤ C) {G : ℝ → ℂ} (hG : InClassV F u₀ A B C G) :
    InClassV F u₀ A (B + 1) ((2 * A + B + 1 : ℝ) * C) (opD G) := by
  obtain ⟨c, hc_out, hc_le, hG_eq⟩ := hG
  have hderiv_G : ∀ u : ℝ, u ≠ u₀ →
      opD G u =
        (∑ p ∈ classVIdx A B, c p *
          (if 1 ≤ p.1 then (p.1 : ℂ) * classVTerm F u₀ (B + 1) (p.1 - 1) p.2 u else 0)) +
        (∑ p ∈ classVIdx A B, c p * classVTerm F u₀ (B + 1) p.1 p.2 u) +
        (∑ p ∈ classVIdx A B, c p * ((p.2 : ℂ) * classVTerm F u₀ (B + 1) p.1 (p.2 + 1) u)) := by
    intro u hu
    have hev : G =ᶠ[𝓝 u] fun x ↦ ∑ p ∈ classVIdx A B, c p * classVTerm F u₀ B p.1 p.2 x := by
      filter_upwards [isOpen_ne.mem_nhds hu] with x hx
      exact hG_eq x hx
    have hd_sum : HasDerivAt (fun x ↦ ∑ p ∈ classVIdx A B, c p * classVTerm F u₀ B p.1 p.2 x)
        (∑ p ∈ classVIdx A B, c p *
          ((if 1 ≤ p.1 then (p.1 : ℂ) * classVTerm F u₀ (B + 1) (p.1 - 1) p.2 u else 0) +
            classVTerm F u₀ (B + 1) p.1 p.2 u +
            (p.2 : ℂ) * classVTerm F u₀ (B + 1) p.1 (p.2 + 1) u)) u := by
      refine HasDerivAt.fun_sum fun p hp ↦ ?_
      rw [mem_classVIdx] at hp
      exact (hasDerivAt_classVTerm F u₀ B p.1 p.2 hu (by omega)).const_mul (c p)
    rw [opD_def, (hd_sum.congr_of_eventuallyEq hev).deriv, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hG₁ : InClassV F u₀ A (B + 1) ((A : ℝ) * C)
      (fun u ↦ ∑ p ∈ classVIdx A B, c p *
        (if 1 ≤ p.1 then (p.1 : ℂ) * classVTerm F u₀ (B + 1) (p.1 - 1) p.2 u else 0)) := by
    let c₁ : ℕ × ℕ → ℂ := fun q ↦
      if q ∈ classVIdx A (B + 1) ∧ q.1 + 1 ≤ A then ((q.1 + 1 : ℕ) : ℂ) * c (q.1 + 1, q.2) else 0
    refine ⟨c₁, fun q hq ↦ by simp [c₁, hq], fun q ↦ ?_, fun u _ ↦ ?_⟩
    · dsimp only [c₁]
      split_ifs with hq
      · rw [norm_mul, Complex.norm_natCast]
        have hleA : ((q.1 + 1 : ℕ) : ℝ) ≤ A := by exact_mod_cast hq.2
        exact mul_le_mul hleA (hc_le _) (norm_nonneg _) (by positivity)
      · rw [norm_zero]; positivity
    · symm
      refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (q.1 + 1, q.2)) ?_ ?_ ?_ ?_
      · intro q hq hne
        have hcond : q.1 + 1 ≤ A ∧ q.2 ≤ A + B := by
          by_contra hn
          apply hne
          dsimp only [c₁]
          split_ifs with h1
          · have hnot : (q.1 + 1, q.2) ∉ classVIdx A B := by
              rw [mem_classVIdx] at hq ⊢
              omega
            simp [hc_out _ hnot]
          · simp
        rw [mem_classVIdx] at hq ⊢
        omega
      · intro q₁ _ _ q₂ _ _ heq
        ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
          dsimp at this <;> omega
      · intro p hp hne
        have hp1 : 1 ≤ p.1 := by by_contra hn; exact hne (by simp [hn])
        refine ⟨(p.1 - 1, p.2), ?_, ?_, Prod.ext (by dsimp; omega) rfl⟩
        · rw [mem_classVIdx] at hp ⊢
          omega
        · intro h0
          apply hne
          rw [mem_classVIdx] at hp
          have hmem' : (p.1 - 1, p.2) ∈ classVIdx A (B + 1) ∧ p.1 - 1 + 1 ≤ A := by
            rw [mem_classVIdx]
            omega
          have hp_eq : (p.1 - 1 + 1, p.2) = p := Prod.ext (by dsimp; omega) rfl
          have hc1 : c₁ (p.1 - 1, p.2) = (p.1 : ℂ) * c p := by
            dsimp only [c₁]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem' h), hp_eq]
            have hcast : ((p.1 - 1 + 1 : ℕ) : ℂ) = (p.1 : ℂ) := by congr 1; omega
            rw [hcast]
          rw [hc1] at h0
          simp only [hp1, ↓reduceIte]
          linear_combination h0
      · intro q hq hne
        have hcond : q ∈ classVIdx A (B + 1) ∧ q.1 + 1 ≤ A := by
          by_contra hn
          apply hne
          dsimp only [c₁]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]
        have hc1 : c₁ q = ((q.1 + 1 : ℕ) : ℂ) * c (q.1 + 1, q.2) := by
          dsimp only [c₁]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)
        rw [hc1]
        simp only [Nat.le_add_left 1 q.1, ↓reduceIte, Nat.add_sub_cancel]
        ring
  have hG₂ : InClassV F u₀ A (B + 1) C
      (fun u ↦ ∑ p ∈ classVIdx A B, c p * classVTerm F u₀ (B + 1) p.1 p.2 u) := by
    refine ⟨c, fun p hp ↦ hc_out p fun hm ↦ hp ?_, hc_le, fun u _ ↦ ?_⟩
    · rw [mem_classVIdx] at hm ⊢
      omega
    · refine Finset.sum_subset (fun p hp ↦ ?_) (fun p _ hpnot ↦ by simp [hc_out p hpnot])
      rw [mem_classVIdx] at hp ⊢
      omega
  have hG₃ : InClassV F u₀ A (B + 1) ((A + B : ℝ) * C)
      (fun u ↦ ∑ p ∈ classVIdx A B, c p * ((p.2 : ℂ) * classVTerm F u₀ (B + 1) p.1 (p.2 + 1) u)) :=
    by
    let c₃ : ℕ × ℕ → ℂ := fun q ↦
      if q ∈ classVIdx A (B + 1) ∧ A + 1 ≤ q.2 then ((q.2 - 1 : ℕ) : ℂ) * c (q.1, q.2 - 1) else 0
    refine ⟨c₃, fun q hq ↦ by simp [c₃, hq], fun q ↦ ?_, fun u _ ↦ ?_⟩
    · dsimp only [c₃]
      split_ifs with hq
      · rw [norm_mul, Complex.norm_natCast]
        have hq_mem := mem_classVIdx.mp hq.1
        have hleAB : ((q.2 - 1 : ℕ) : ℝ) ≤ A + B := by
          have : q.2 - 1 ≤ A + B := by omega
          exact_mod_cast this
        exact mul_le_mul hleAB (hc_le _) (norm_nonneg _) (by positivity)
      · rw [norm_zero]; positivity
    · symm
      refine Finset.sum_bij_ne_zero (fun q _ _ ↦ (q.1, q.2 - 1)) ?_ ?_ ?_ ?_
      · intro q hq hne
        have hcond : A + 1 ≤ q.2 := by
          by_contra hn
          apply hne
          dsimp only [c₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hn), zero_mul]
        rw [mem_classVIdx] at hq ⊢
        omega
      · intro q₁ _ hne₁ q₂ _ hne₂ heq
        have h1 : A + 1 ≤ q₁.2 := by
          by_contra hn
          apply hne₁
          dsimp only [c₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hn), zero_mul]
        have h2 : A + 1 ≤ q₂.2 := by
          by_contra hn
          apply hne₂
          dsimp only [c₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hn), zero_mul]
        ext <;> [have := congrArg Prod.fst heq; have := congrArg Prod.snd heq] <;>
          dsimp at this <;> omega
      · intro p hp hne
        refine ⟨(p.1, p.2 + 1), ?_, ?_, by simp⟩
        · rw [mem_classVIdx] at hp ⊢
          omega
        · intro h0
          apply hne
          rw [mem_classVIdx] at hp
          have hmem' : (p.1, p.2 + 1) ∈ classVIdx A (B + 1) ∧ A + 1 ≤ p.2 + 1 := by
            rw [mem_classVIdx]
            omega
          have hc3 : c₃ (p.1, p.2 + 1) = (p.2 : ℂ) * c p := by
            dsimp only [c₃]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmem' h)]
            simp
          rw [hc3] at h0
          linear_combination h0
      · intro q hq hne
        have hcond : q ∈ classVIdx A (B + 1) ∧ A + 1 ≤ q.2 := by
          by_contra hn
          apply hne
          dsimp only [c₃]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), zero_mul]
        have hc3 : c₃ q = ((q.2 - 1 : ℕ) : ℂ) * c (q.1, q.2 - 1) := by
          dsimp only [c₃]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)
        have hq2 : q.2 - 1 + 1 = q.2 := by omega
        rw [hc3, hq2]
        ring
  obtain ⟨c₁₂₃, hc_out_sum, hc_le_sum, hsum_eq⟩ := inClassV_add (inClassV_add hG₁ hG₂) hG₃
  refine ⟨c₁₂₃, hc_out_sum, fun p ↦ (hc_le_sum p).trans_eq (by ring), fun u hu ↦ ?_⟩
  rw [hderiv_G u hu, ← hsum_eq u hu]

private lemma inClassV_opDL (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) (k : ℕ) :
    InClassV F u₀ k k ((k.factorial * 3 ^ k : ℕ) : ℝ) (opDL u₀ k (F : ℝ → ℂ)) := by
  induction k with
  | zero =>
    simpa [opDL_zero] using inClassV_base F u₀
  | succ k ih =>
    rw [opDL_succ]
    have hC_nonneg : (0 : ℝ) ≤ ((k.factorial * 3 ^ k : ℕ) : ℝ) := by positivity
    have hL := inClassV_opL hC_nonneg ih
    have hD := inClassV_opD hC_nonneg hL
    refine inClassV_mono_C ?_ hD
    have hnat : (2 * (k + 1) + k + 1) * (k.factorial * 3 ^ k) ≤
        (k + 1).factorial * 3 ^ (k + 1) := by
      rw [Nat.factorial_succ, pow_succ]
      have hlin : 2 * (k + 1) + k + 1 ≤ 3 * (k + 1) := by omega
      calc (2 * (k + 1) + k + 1) * (k.factorial * 3 ^ k)
          ≤ (3 * (k + 1)) * (k.factorial * 3 ^ k) := Nat.mul_le_mul_right _ hlin
        _ = (k + 1) * k.factorial * (3 ^ k * 3) := by ring
    calc ((2 * ((k + 1 : ℕ) : ℝ) + (k : ℝ) + 1) * ((k.factorial * 3 ^ k : ℕ) : ℝ))
        = (((2 * (k + 1) + k + 1) * (k.factorial * 3 ^ k) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (((k + 1).factorial * 3 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnat

private lemma inClassV_opLDL (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) (k : ℕ) :
    InClassV F u₀ (k + 1) k ((k.factorial * 3 ^ k : ℕ) : ℝ) (opLDL u₀ k (F : ℝ → ℂ)) := by
  rw [opLDL_eq]
  exact inClassV_opL (by positivity) (inClassV_opDL F u₀ k)

private lemma contDiffOn_of_inClassV {F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)} {u₀ : ℝ}
    {A B : ℕ} {C : ℝ} {G : ℝ → ℂ} (hG : InClassV F u₀ A B C G) :
    ContDiffOn ℝ ∞ G {u : ℝ | u ≠ u₀} := by
  obtain ⟨c, _, _, hG_eq⟩ := hG
  have hterm_cd : ContDiffOn ℝ ∞
      (fun u ↦ ∑ p ∈ classVIdx A B, c p * classVTerm F u₀ B p.1 p.2 u) {u : ℝ | u ≠ u₀} := by
    refine ContDiffOn.sum fun p _ ↦ contDiffOn_const.mul ?_
    have hnum : ContDiff ℝ ∞
        (fun u : ℝ ↦ (u : ℂ) ^ p.1 * iteratedDeriv (p.1 + B - p.2) (F : ℝ → ℂ) u) :=
      (Complex.ofRealCLM.contDiff.pow p.1).mul
        (contDiff_iteratedDeriv_testFunction F (p.1 + B - p.2))
    have hden : ContDiff ℝ ∞ (fun u : ℝ ↦ ((u₀ - u : ℝ) : ℂ) ^ p.2) :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_id)).pow p.2
    have hinv : ContDiffOn ℝ ∞ (fun u : ℝ ↦ (((u₀ - u : ℝ) : ℂ) ^ p.2)⁻¹) {u : ℝ | u ≠ u₀} :=
      hden.contDiffOn.inv fun u (hu : u ≠ u₀) ↦
        pow_ne_zero p.2 (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hu.symm))
    exact (hnum.contDiffOn.mul hinv).congr fun u _ ↦ by
      simp only [classVTerm, div_eq_mul_inv]
  exact hterm_cd.congr fun u (hu : u ≠ u₀) ↦ hG_eq u hu

/-- `opDL u₀ k F` is smooth ($C^\infty$) on $\mathbb{R} \setminus \{u_0\}$ for every $u_0 \in
\mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem contDiffOn_opDL_compl (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (opDL u₀ k (F : ℝ → ℂ)) {u : ℝ | u ≠ u₀} :=
  contDiffOn_of_inClassV (inClassV_opDL F u₀ k)

/-- `opLDL u₀ k F` is smooth ($C^\infty$) on $\mathbb{R} \setminus \{u_0\}$ for every $u_0 \in
\mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem contDiffOn_opLDL_compl (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ) (k : ℕ) :
    ContDiffOn ℝ ∞ (opLDL u₀ k (F : ℝ → ℂ)) {u : ℝ | u ≠ u₀} :=
  contDiffOn_of_inClassV (inClassV_opLDL F u₀ k)

/-- `opDL u₀ k F` vanishes outside `tsupport F` for every $u_0 \in \mathbb{R}$ and $k \in
\mathbb{N}$. -/
theorem opDL_eq_zero_of_notMem_tsupport (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ)
    (k : ℕ) {u : ℝ} (hu : u ∉ tsupport (F : ℝ → ℂ)) :
    opDL u₀ k (F : ℝ → ℂ) u = 0 := by
  induction k generalizing u with
  | zero =>
    rw [opDL_zero]
    exact image_eq_zero_of_notMem_tsupport hu
  | succ k ih =>
    rw [opDL_succ, opD_def]
    have hopen : IsOpen (tsupport (F : ℝ → ℂ))ᶜ := (isClosed_tsupport (F : ℝ → ℂ)).isOpen_compl
    have hev : opL u₀ (opDL u₀ k (F : ℝ → ℂ)) =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hu] with x hx
      rw [opL_def, ih hx, mul_zero, zero_div]
    rw [hev.deriv_eq, deriv_const]

/-- `opLDL u₀ k F` vanishes outside `tsupport F` for every $u_0 \in \mathbb{R}$ and $k \in
\mathbb{N}$. -/
theorem opLDL_eq_zero_of_notMem_tsupport (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (u₀ : ℝ)
    (k : ℕ) {u : ℝ} (hu : u ∉ tsupport (F : ℝ → ℂ)) :
    opLDL u₀ k (F : ℝ → ℂ) u = 0 := by
  rw [opLDL_eq, opL_def, opDL_eq_zero_of_notMem_tsupport F u₀ k hu, mul_zero, zero_div]

private lemma rpow_neg_natCast_le_max {x : ℝ} (hx : 0 < x) {A B j : ℕ}
    (hjA : A ≤ j) (hjAB : j ≤ A + B) :
    x ^ (-(j : ℝ)) ≤ max (x ^ (-(A : ℝ))) (x ^ (-(A + B : ℝ))) := by
  rcases le_or_gt 1 x with hx1 | hx1
  · refine le_trans ?_ (le_max_left _ _)
    have hexp : -(j : ℝ) ≤ -(A : ℝ) := by
      have : (A : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjA
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hx1 hexp
  · refine le_trans ?_ (le_max_right _ _)
    have hexp : -(A + B : ℝ) ≤ -(j : ℝ) := by
      have : (j : ℝ) ≤ (A + B : ℝ) := by exact_mod_cast hjAB
      linarith
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1.le hexp

private lemma exists_norm_inClassV_le (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ))
    (A B : ℕ) {C₀ : ℝ} (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u₀ : ℝ) (G : ℝ → ℂ), InClassV F u₀ A B C₀ G →
      ∀ u : ℝ, u ≠ u₀ →
        ‖G u‖ ≤ C * max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) := by
  obtain ⟨a, b, ha, hab, hsupp⟩ := exists_Icc_tsupport_subset F
  have hb_pos : 0 < b := ha.trans hab
  have hM_all : ∃ M : ℝ, 0 < M ∧ ∀ i ≤ A + B, ∀ u : ℝ,
      ‖iteratedDeriv i (F : ℝ → ℂ) u‖ ≤ M := by
    let S : Finset ℕ := Finset.range (A + B + 1)
    choose Mf hMf_pos hMf using fun i : ℕ ↦ exists_norm_iteratedDeriv_le_of_testFunction F i
    have hsum_nonneg : 0 ≤ ∑ i ∈ S, Mf i := Finset.sum_nonneg fun i _ ↦ (hMf_pos i).le
    refine ⟨1 + ∑ i ∈ S, Mf i, by linarith, fun i hi u ↦ ?_⟩
    have hiS : i ∈ S := Finset.mem_range.mpr (by omega)
    calc ‖iteratedDeriv i (F : ℝ → ℂ) u‖
        ≤ Mf i := hMf i u
      _ ≤ ∑ j ∈ S, Mf j := Finset.single_le_sum (fun j _ ↦ (hMf_pos j).le) hiS
      _ ≤ 1 + ∑ j ∈ S, Mf j := by linarith
  obtain ⟨M, hM_pos, hM⟩ := hM_all
  let cardAB : ℝ := ((classVIdx A B).card : ℝ)
  refine ⟨(cardAB + 1) * C₀ * max (b ^ A) 1 * M, by positivity, fun u₀ G hG u hu ↦ ?_⟩
  obtain ⟨c, _, hc_le, hG_eq⟩ := hG
  rw [hG_eq u hu]
  by_cases hu_supp : u ∈ Icc a b
  · have hu_pos : 0 < u := ha.trans_le hu_supp.1
    have habs_pos : 0 < |u - u₀| := abs_pos.mpr (sub_ne_zero.mpr hu)
    have hterm_le : ∀ p ∈ classVIdx A B,
        ‖c p * classVTerm F u₀ B p.1 p.2 u‖ ≤
          C₀ * max (b ^ A) 1 * M * max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) := by
      intro p hp
      rw [mem_classVIdx] at hp
      dsimp only [classVTerm]
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow,
        Complex.norm_of_nonneg hu_pos.le, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have huh : u ^ p.1 ≤ max (b ^ A) 1 := by
        rcases le_or_gt b 1 with hb1 | hb1
        · refine le_trans ?_ (le_max_right _ _)
          exact pow_le_one₀ hu_pos.le (hu_supp.2.trans hb1)
        · refine le_trans ?_ (le_max_left _ _)
          calc u ^ p.1 ≤ b ^ p.1 := pow_le_pow_left₀ hu_pos.le hu_supp.2 p.1
            _ ≤ b ^ A := pow_le_pow_right₀ hb1.le (by omega)
      have hiter_le : ‖iteratedDeriv (p.1 + B - p.2) (F : ℝ → ℂ) u‖ ≤ M :=
        hM (p.1 + B - p.2) (by omega) u
      have hdiv_eq : 1 / |u - u₀| ^ p.2 = |u - u₀| ^ (-(p.2 : ℝ)) := by
        rw [one_div, Real.rpow_neg habs_pos.le, Real.rpow_natCast]
      have hrpow_le := rpow_neg_natCast_le_max habs_pos hp.2.1 hp.2.2.1
      calc ‖c p‖ * (u ^ p.1 * ‖iteratedDeriv (p.1 + B - p.2) (F : ℝ → ℂ) u‖ / |u - u₀| ^ p.2)
          = ‖c p‖ * u ^ p.1 * ‖iteratedDeriv (p.1 + B - p.2) (F : ℝ → ℂ) u‖ *
              (1 / |u - u₀| ^ p.2) := by ring
        _ ≤ C₀ * max (b ^ A) 1 * M *
              max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) := by
            rw [hdiv_eq]
            gcongr
            exact hc_le p
    calc ‖∑ p ∈ classVIdx A B, c p * classVTerm F u₀ B p.1 p.2 u‖
        ≤ ∑ p ∈ classVIdx A B, ‖c p * classVTerm F u₀ B p.1 p.2 u‖ := norm_sum_le _ _
      _ ≤ ∑ _p ∈ classVIdx A B,
            C₀ * max (b ^ A) 1 * M *
              max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) :=
          Finset.sum_le_sum hterm_le
      _ = cardAB * (C₀ * max (b ^ A) 1 * M *
            max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (cardAB + 1) * C₀ * max (b ^ A) 1 * M *
            max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) := by
          have hcard_le : cardAB ≤ cardAB + 1 := by linarith
          have hprod_nonneg : 0 ≤ C₀ * max (b ^ A) 1 * M *
              max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) := by positivity
          calc cardAB * (C₀ * max (b ^ A) 1 * M *
                  max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))))
              ≤ (cardAB + 1) * (C₀ * max (b ^ A) 1 * M *
                  max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ)))) :=
                mul_le_mul_of_nonneg_right hcard_le hprod_nonneg
            _ = (cardAB + 1) * C₀ * max (b ^ A) 1 * M *
                  max (|u - u₀| ^ (-(A : ℝ))) (|u - u₀| ^ (-(A + B : ℝ))) := by ring
  · have hnot : u ∉ tsupport (F : ℝ → ℂ) := fun hm ↦ hu_supp (hsupp hm)
    have hopen : IsOpen (tsupport (F : ℝ → ℂ))ᶜ := (isClosed_tsupport (F : ℝ → ℂ)).isOpen_compl
    have hev : (F : ℝ → ℂ) =ᶠ[𝓝 u] 0 := by
      filter_upwards [hopen.mem_nhds hnot] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    have hsum_zero : ∑ p ∈ classVIdx A B, c p * classVTerm F u₀ B p.1 p.2 u = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      dsimp only [classVTerm]
      have h0 : iteratedDeriv (p.1 + B - p.2) (F : ℝ → ℂ) u = 0 := by
        rw [hev.iteratedDeriv _ |>.eq_of_nhds, iteratedDeriv_const_zero]
      simp [h0]
    rw [hsum_zero, norm_zero]
    have habs_pos : 0 < |u - u₀| := abs_pos.mpr (sub_ne_zero.mpr hu)
    positivity

/-- **Uniform iterated operator bound for `opDL`**: for every
$F \in C_c^\infty(\mathbb{R}^+)$ and $k \in \mathbb{N}$, there exists $C > 0$ depending only on
$F$ and $k$ such that $\|[\mathcal{D}\mathcal{L}]^k F(u)\| \le C \max\{|u - u_0|^{-k},
|u - u_0|^{-2k}\}$ uniformly for all $u_0, u \in \mathbb{R}$ with $u \ne u_0$. -/
theorem exists_norm_opDL_le (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u₀ u : ℝ, u ≠ u₀ →
      ‖opDL u₀ k (F : ℝ → ℂ) u‖ ≤
        C * max (|u - u₀| ^ (-(k : ℝ))) (|u - u₀| ^ (-(2 * k : ℝ))) := by
  have hC₀ : 0 < ((k.factorial * 3 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos k) (pow_pos (by norm_num) k)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inClassV_le F k k hC₀
  refine ⟨C, hC_pos, fun u₀ u hu ↦ ?_⟩
  have hbd := hC u₀ (opDL u₀ k (F : ℝ → ℂ)) (inClassV_opDL F u₀ k) u hu
  rwa [show -((k : ℝ) + (k : ℝ)) = -(2 * k : ℝ) by ring] at hbd

/-- **Uniform iterated operator bound for `opLDL`**: for every
$F \in C_c^\infty(\mathbb{R}^+)$ and $k \in \mathbb{N}$, there exists $C > 0$ depending only on
$F$ and $k$ such that $\|\mathcal{L}[\mathcal{D}\mathcal{L}]^k F(u)\| \le C \max\{|u - u_0|^{-k},
|u - u_0|^{-2k - 1}\}$ uniformly for all $u_0, u \in \mathbb{R}$ with $u \ne u_0$. -/
theorem exists_norm_opLDL_le (F : 𝓓(⟨Set.Ioi (0 : ℝ), isOpen_Ioi⟩, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u₀ u : ℝ, u ≠ u₀ →
      ‖opLDL u₀ k (F : ℝ → ℂ) u‖ ≤
        C * max (|u - u₀| ^ (-(k : ℝ))) (|u - u₀| ^ (-(2 * k + 1 : ℝ))) := by
  have hC₀ : 0 < ((k.factorial * 3 ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos k) (pow_pos (by norm_num) k)
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_inClassV_le F (k + 1) k hC₀
  refine ⟨C, hC_pos, fun u₀ u hu ↦ ?_⟩
  have hbd := hC u₀ (opLDL u₀ k (F : ℝ → ℂ)) (inClassV_opLDL F u₀ k) u hu
  have habs_pos : 0 < |u - u₀| := abs_pos.mpr (sub_ne_zero.mpr hu)
  have hmax_le :
      max (|u - u₀| ^ (-((k + 1 : ℕ) : ℝ))) (|u - u₀| ^ (-(((k + 1 : ℕ) : ℝ) + (k : ℝ)))) ≤
        max (|u - u₀| ^ (-(k : ℝ))) (|u - u₀| ^ (-(2 * k + 1 : ℝ))) := by
    have h2k1 : -(((k + 1 : ℕ) : ℝ) + (k : ℝ)) = -(2 * k + 1 : ℝ) := by push_cast; ring
    rw [h2k1]
    refine max_le ?_ (le_max_right _ _)
    have hk_le : k ≤ k + 1 := Nat.le_succ k
    have hk_sum : k + 1 ≤ k + (k + 1) := by omega
    have htmp := rpow_neg_natCast_le_max habs_pos hk_le hk_sum
    rwa [show -((k : ℝ) + ((k + 1 : ℕ) : ℝ)) = -(2 * k + 1 : ℝ) by push_cast; ring] at htmp
  exact hbd.trans (mul_le_mul_of_nonneg_left hmax_le hC_pos.le)

end Papers.arxiv_2205_04576
