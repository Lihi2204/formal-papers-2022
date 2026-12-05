module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2208_09753.BenchmarkFunctions
public import Papers.arxiv_2208_09753.MainTheorem

/-!
# Concrete Benchmark Instantiations, Exact Correction Weight, and Taylor Remainder Sharpness

This module instantiates the main convergence and accuracy theorems on the concrete 3D benchmark
weakly singular kernels `kernelS1` (`s₁(x) = x₀² / ‖x‖^(7/2)`, `δ = 3/2`, `κ = 0`) and `kernelS2`
(`s₂(x) = x₀ / ‖x‖²`, `δ = 2`, `κ = 1`) together with `benchmarkPhi` (`C_c^8(ℝ³)`) and
`benchmarkSchwartzG 3` (`g(x) = exp(-‖x‖⁸)`), analytically proves the exact closed-form correction
weight `ω_{1, 0, 0} = 1 / 6` for `kernelS2` at `p = 1`, and establishes unconditional
counterexamples documenting both the asymptotic nature of `rhsVec` and the block-subscript typos in
Section 4.2.

## Main declarations

* Kernel parameters and `p = 1` weight for `kernelS2`:
  - `delta_kernelS1`, `kappa_kernelS1`,
    `delta_kernelS2`, `kappa_kernelS2`,
    `delta_oddKappaKernel6D`, `kappa_oddKappaKernel6D`
  - `e0_mem_nonnegGrid_kernelS2_one`, `nonnegGrid_kernelS2_one`,
    `limitWeights_kernelS2_one`
* Concrete 3D benchmark convergence theorems:
  - `benchmark_kernelS1_convergence`,
    `benchmark_kernelS2_convergence`,
    `benchmark_kernelS2_schwartz_three`
* Counterexamples to the literal remainder-free / unshifted formula in Corollary 3.8
  (`\label{corollary:Taylor for C}`) and subscript slips in Section 4.2, plus non-vacuity
  witness:
  - `not_exact_poly_rhsVec_kernelS1`,
    `not_odd_power_asymptotic_rhsVec_oddKappa6D`,
    `not_corollary_Taylor_for_C`,
    `not_corollary_Taylor_for_C_asymptotic`
  - `not_subblock_count_choose_sub_two`,
    `not_card_nonnegGridZeroOn_eq_posGrid_sub_kappa`
  - `exists_nondegenerate_kernel_and_testFunctions`

## Source correspondence

* Section 5 (`\label{section:Num Res}`), equations `\label{eq:s_1}`, `\label{eq:s_2}`,
  `\label{eq:reg_part 2}`, `\label{eq:pract C_c}`, Table `\label{table:correction_weights_2}`
  (`p = 1` analytical entry `ω_{1, 0, 0} = 1 / 6`), and Section 5.2 convergence orders `2p + 3.5`
  (`p = 0, 1, 2` for `s₁`) and `2p + 3` (`p = 1, 2, 3` for `s₂`).
* Section 3, Corollary 3.8 (`\label{corollary:Taylor for C}`, lines 469–488 of
  `arXiv:2208.09753v1`), and Section 4.2, Theorem 4.13 (`\label{theorem:structure off}`, line 856)
  and Lemma 4.14 (`\label{lemma: equivalence off}`, line 878).

## Formalization notes

* In Section 5.2 (line 977), the regular test function `benchmarkPhi` (`\label{eq:reg_part 2}`)
  belongs to `C_c^8(ℝ³)` (its ninth derivative jumps across the unit sphere `‖x‖ = 1`); for `s₂`
  with `p = 3`, the hypothesis `N > max (2p - κ + 2 + δ, n) = 9` of Theorem 3.1
  (`\label{theorem:MainTheorem}`) requires `C_c^{10}(ℝ³)` or `𝓢(ℝ³)`. Accordingly,
  `benchmark_kernelS2_convergence` covers `benchmarkPhi` for `1 ≤ p ≤ 2` (`2p + 3 ≤ 7 < 8`), while
  `benchmark_kernelS2_schwartz_three` covers `p = 3` (`O(h⁹)`) on `𝓢(ℝ³, ℝ)`.
* In Corollary 3.8 (`\label{corollary:Taylor for C}`, lines 469–473), the displayed formula omits
  the asymptotic remainder term (`not_exact_poly_rhsVec_kernelS1`, `not_corollary_Taylor_for_C`) and
  writes leading factor `h^{2p - κ + 2}` rather than `h^{2 * ⌊(2p - κ + 3) / 2⌋}`, which for odd
  `κ` predicts odd powers of `h` that cannot match the actual even-power expansion
  (`not_odd_power_asymptotic_rhsVec_oddKappa6D`, `not_corollary_Taylor_for_C_asymptotic`).
* In Section 4.2, Theorem 4.13 (`\label{theorem:structure off}`, line 856) prints `choose (n - 2) k`
  instead of `choose (n - κ) k` (`not_subblock_count_choose_sub_two`), and Lemma 4.14
  (`\label{lemma: equivalence off}`, line 878) prints `B_{k, j} = D_{n - κ}` instead of
  `B_{k, j} = D_{n - k}` (`not_card_nonnegGridZeroOn_eq_posGrid_sub_kappa`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Asymptotics BigOperators Real SchwartzMap

section KernelParameters

private lemma single_zero_ne_zero {m : ℕ} :
    (EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1))) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (m + 1)) ↦ v 0) h0
  simp at h1

private lemma delta_eq_of_apply_single {m : ℕ} (s : WeaklySingularKernel (m + 1)) {d : ℝ}
    (hs1 : s (EuclideanSpace.single 0 1) = 1)
    (hs2 : s ((2 : ℝ) • EuclideanSpace.single 0 1) = (2 : ℝ) ^ (d - ((m + 1 : ℕ) : ℝ))) :
    s.δ = d := by
  have hdil := s.dilation single_zero_ne_zero (h := 2) zero_lt_two
  change s ((2 : ℝ) • EuclideanSpace.single 0 1) =
    (2 : ℝ) ^ (s.δ - ((m + 1 : ℕ) : ℝ)) * s (EuclideanSpace.single 0 1) at hdil
  rw [hs1, hs2, mul_one] at hdil
  have hexp := (Real.rpow_right_inj zero_lt_two (by norm_num)).1 hdil.symm
  linarith

private lemma kappa_eq_zero_of_apply_single {m : ℕ} (s : WeaklySingularKernel (m + 1))
    (hs1 : s (EuclideanSpace.single 0 1) = 1)
    (hs_flip0 : s (flipCoord 0 (EuclideanSpace.single 0 1)) = 1) :
    s.κ = 0 := by
  have hsym := s.symm_eq 0 _ single_zero_ne_zero
  change s (flipCoord 0 (EuclideanSpace.single 0 1)) =
    if 0 < s.κ then -s (EuclideanSpace.single 0 1) else s (EuclideanSpace.single 0 1) at hsym
  rw [hs1, hs_flip0] at hsym
  by_cases hk : 0 < s.κ
  · simp [hk] at hsym; norm_num at hsym
  · omega

private lemma kappa_eq_one_of_apply_single {m : ℕ} (s : WeaklySingularKernel (m + 2))
    (hs1 : s (EuclideanSpace.single 0 1) = 1)
    (hs_flip0 : s (flipCoord 0 (EuclideanSpace.single 0 1)) = -1)
    (hs_flip1 : s (flipCoord 1 (EuclideanSpace.single 0 1)) = 1) :
    s.κ = 1 := by
  have hsym0 := s.symm_eq 0 _ single_zero_ne_zero
  have hsym1 := s.symm_eq 1 _ single_zero_ne_zero
  change s (flipCoord 0 (EuclideanSpace.single 0 1)) =
    if 0 < s.κ then -s (EuclideanSpace.single 0 1) else s (EuclideanSpace.single 0 1) at hsym0
  change s (flipCoord 1 (EuclideanSpace.single 0 1)) =
    if 1 < s.κ then -s (EuclideanSpace.single 0 1) else s (EuclideanSpace.single 0 1) at hsym1
  rw [hs1, hs_flip0] at hsym0
  rw [hs1, hs_flip1] at hsym1
  have hk0 : 0 < s.κ := by by_contra h; simp [h] at hsym0; norm_num at hsym0
  have hk1 : ¬(1 < s.κ) := by intro h; simp [h] at hsym1; norm_num at hsym1
  omega

/-- The 3D benchmark kernel `kernelS1` (`x₀² / ‖x‖^(7/2)`) has singularity exponent `δ = 3 / 2`. -/
theorem delta_kernelS1 : kernelS1.δ = 3 / 2 := by
  refine delta_eq_of_apply_single kernelS1 (by simp) ?_
  have hx0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
  have hxn : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ = 1 := by simp
  rw [kernelS1_apply, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, PiLp.smul_apply,
    smul_eq_mul, hx0, hxn, mul_one,
    show (2 : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_sub zero_lt_two]
  congr 1; norm_num

/-- The 3D benchmark kernel `kernelS1` (`x₀² / ‖x‖^(7/2)`) has `κ = 0` odd coordinates. -/
theorem kappa_kernelS1 : kernelS1.κ = 0 :=
  kappa_eq_zero_of_apply_single kernelS1 (by simp) (by simp)

/-- The 3D benchmark kernel `kernelS2` (`x₀ / ‖x‖²`) has singularity exponent `δ = 2`. -/
theorem delta_kernelS2 : kernelS2.δ = 2 := by
  refine delta_eq_of_apply_single kernelS2 (by simp) ?_
  have hx0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp
  have hxn : ‖(EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ = 1 := by simp
  rw [kernelS2_apply, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, PiLp.smul_apply,
    smul_eq_mul, hx0, hxn]
  norm_num

/-- The 3D benchmark kernel `kernelS2` (`x₀ / ‖x‖²`) has `κ = 1` odd coordinate. -/
theorem kappa_kernelS2 : kernelS2.κ = 1 :=
  kappa_eq_one_of_apply_single kernelS2 (by simp) (by simp) (by simp)

/-- The 6D odd-coordinate kernel `oddKappaKernel6D` (`x₀ / ‖x‖⁶`) has singularity exponent
`δ = 1`. -/
theorem delta_oddKappaKernel6D : oddKappaKernel6D.δ = 1 := by
  refine delta_eq_of_apply_single oddKappaKernel6D (by simp) ?_
  have hx0 : (EuclideanSpace.single (0 : Fin 6) (1 : ℝ)) 0 = 1 := by simp
  have hxn : ‖(EuclideanSpace.single (0 : Fin 6) (1 : ℝ))‖ = 1 := by simp
  rw [oddKappaKernel6D_apply, norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, PiLp.smul_apply,
    smul_eq_mul, hx0, hxn]
  norm_num

/-- The 6D odd-coordinate kernel `oddKappaKernel6D` (`x₀ / ‖x‖⁶`) has `κ = 1` odd coordinate. -/
theorem kappa_oddKappaKernel6D : oddKappaKernel6D.κ = 1 :=
  kappa_eq_one_of_apply_single oddKappaKernel6D (by simp) (by simp) (by simp)

end KernelParameters

section ExactWeightAndBenchmarks

/-- Membership of the unit multi-index `(1, 0, 0)` in `nonnegGrid 3 kernelS2.κ 1`. -/
theorem e0_mem_nonnegGrid_kernelS2_one :
    (![1, 0, 0] : Fin 3 → ℕ) ∈ nonnegGrid 3 kernelS2.κ 1 := by
  rw [mem_nonnegGrid, kappa_kernelS2]
  refine ⟨by simp [l1Norm_def, Fin.sum_univ_three], fun i hi ↦ ?_⟩
  obtain rfl : i = 0 := Fin.ext (by omega)
  simp

/-- For `kernelS2` (`κ = 1`) and `p = 1`, the non-negative index grid `nonnegGrid 3 kernelS2.κ 1`
consists solely of `(1, 0, 0)`. -/
theorem nonnegGrid_kernelS2_one : nonnegGrid 3 kernelS2.κ 1 = {![1, 0, 0]} := by
  ext ξ
  rw [Finset.mem_singleton]
  refine ⟨fun hξ ↦ ?_, by rintro rfl; exact e0_mem_nonnegGrid_kernelS2_one⟩
  rw [mem_nonnegGrid, kappa_kernelS2, l1Norm_def, Fin.sum_univ_three] at hξ
  have hpos : 0 < ξ 0 := hξ.2 0 (by simp)
  have h0 : ξ 0 = 1 := by omega
  have h1 : ξ 1 = 0 := by omega
  have h2 : ξ 2 = 0 := by omega
  ext j; fin_cases j <;> simp [h0, h1, h2]

/-- Exact closed-form limiting correction weight `ω_{1, 0, 0} = 1 / 6` for `kernelS2` at `p = 1`. -/
theorem limitWeights_kernelS2_one :
    limitWeights kernelS2 1 ⟨![1, 0, 0], e0_mem_nonnegGrid_kernelS2_one⟩ = 1 / 6 := by
  let ξ₀ : nonnegGrid 3 kernelS2.κ 1 := ⟨![1, 0, 0], e0_mem_nonnegGrid_kernelS2_one⟩
  have huniq : ∀ η : nonnegGrid 3 kernelS2.κ 1, η = ξ₀ := by
    rintro ⟨v, hv⟩
    rw [nonnegGrid_kernelS2_one, Finset.mem_singleton] at hv
    exact Subtype.ext hv
  have hsys := congrFun (coeffMatrix_mulVec_limitWeights kernelS2 1) ξ₀
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ξ₀
    (fun η _ hne ↦ absurd (huniq η) hne)
    (fun hnot ↦ absurd (Finset.mem_univ ξ₀) hnot)] at hsys
  have hmult : multCount (![1, 0, 0] : Fin 3 → ℕ) 0 = 2 := by rw [multCount_def]; decide
  have hK : coeffMatrix 3 kernelS2.κ 1 ξ₀ ξ₀ = 2 := by
    rw [coeffMatrix_apply_eq]
    change ((2 : ℝ) ^ (3 - multCount (![1, 0, 0] : Fin 3 → ℕ) 0) *
        ∏ l : Fin 3, ((![1, 0, 0] : Fin 3 → ℕ) l : ℝ) ^ (2 * (![1, 0, 0] : Fin 3 → ℕ) l)) *
      (∏ l : Fin 3, if l.val < kernelS2.κ then (((![1, 0, 0] : Fin 3 → ℕ) l : ℝ))⁻¹ else 1) = 2
    rw [kappa_kernelS2, hmult, Fin.prod_univ_three, Fin.prod_univ_three]
    norm_num
  have hshift : shiftedExponent kernelS2.κ (![1, 0, 0] : Fin 3 → ℕ) = ![1, 0, 0] := by
    ext l; fin_cases l <;> simp [shiftedExponent_apply, kappa_kernelS2]
  have hrhs : limitRhsVec kernelS2 1 ξ₀ = 1 / 3 := by
    rw [limitRhsVec_apply]
    change quadratureConst kernelS2 (shiftedExponent kernelS2.κ (![1, 0, 0] : Fin 3 → ℕ)) = 1 / 3
    rw [hshift, quadratureConst_kernelS2_e0]
  rw [hK, hrhs] at hsys
  linarith

/-- Concrete convergence and `O(h^(2p + 7/2))` quadrature accuracy for `kernelS1` (`p ≤ 2`),
`benchmarkPhi` (`C_c^8(ℝ³)`), and `benchmarkSchwartzG 3` (`exp(-‖x‖⁸)`). -/
theorem benchmark_kernelS1_convergence {p : ℕ} (hp : p ≤ 2) :
    (fun h ↦ WithLp.toLp 2
        (weightsAtStep kernelS1 p (benchmarkSchwartzG 3) h - limitWeights kernelS1 p))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ ((2 * p + 2 : ℕ) : ℝ)) ∧
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |modifiedTrapezoidal kernelS1 p (limitWeights kernelS1 p) h benchmarkPhi -
          ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), benchmarkPhi x * kernelS1 x| ≤
        C * h ^ ((2 * p : ℝ) + 7 / 2) := by
  have hκp : kernelS1.κ ≤ 2 * p := by simp [kappa_kernelS1]
  have hexp_w : 2 * (p : ℝ) - (kernelS1.κ : ℝ) + 2 = ((2 * p + 2 : ℕ) : ℝ) := by
    rw [kappa_kernelS1]; push_cast; ring
  have hexp_q : 2 * (p : ℝ) - (kernelS1.κ : ℝ) + 2 + kernelS1.δ = (2 * p : ℝ) + 7 / 2 := by
    rw [kappa_kernelS1, delta_kernelS1]; push_cast; ring
  have hN : max (2 * (p : ℝ) - (kernelS1.κ : ℝ) + 2 + kernelS1.δ) (3 : ℝ) < (8 : ℕ) := by
    rw [hexp_q]
    have hp_real : (p : ℝ) ≤ 2 := by exact_mod_cast hp
    push_cast
    exact max_lt (by linarith) (by norm_num)
  have hmain := mainTheorem_compact kernelS1 p hκp contDiff_benchmarkPhi
    hasCompactSupport_benchmarkPhi hN (benchmarkSchwartzG 3)
    (isRadiallySymmetric_benchmarkSchwartzG 3) (benchmarkSchwartzG_zero 3)
    (fun α hα1 hα2 ↦ multiPartialDeriv_benchmarkSchwartzG_zero α hα1
      (by rw [kappa_kernelS1] at hα2; omega))
  refine ⟨by simpa [hexp_w] using hmain.2.1, ?_⟩
  obtain ⟨C, hCpos, hC⟩ := hmain.2.2
  exact ⟨C, hCpos, fun h hh ↦ hexp_q ▸ hC h hh⟩

/-- Concrete convergence and `O(h^(2p + 3))` quadrature accuracy for `kernelS2` (`1 ≤ p ≤ 2`),
`benchmarkPhi` (`C_c^8(ℝ³)`), and `benchmarkSchwartzG 3` (`exp(-‖x‖⁸)`). -/
theorem benchmark_kernelS2_convergence {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    (fun h ↦ WithLp.toLp 2
        (weightsAtStep kernelS2 p (benchmarkSchwartzG 3) h - limitWeights kernelS2 p))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ ((2 * p + 1 : ℕ) : ℝ)) ∧
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |modifiedTrapezoidal kernelS2 p (limitWeights kernelS2 p) h benchmarkPhi -
          ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), benchmarkPhi x * kernelS2 x| ≤
        C * h ^ ((2 * p : ℝ) + 3) := by
  have hκp : kernelS2.κ ≤ 2 * p := by rw [kappa_kernelS2]; omega
  have hexp_w : 2 * (p : ℝ) - (kernelS2.κ : ℝ) + 2 = ((2 * p + 1 : ℕ) : ℝ) := by
    rw [kappa_kernelS2]; push_cast; ring
  have hexp_q : 2 * (p : ℝ) - (kernelS2.κ : ℝ) + 2 + kernelS2.δ = (2 * p : ℝ) + 3 := by
    rw [kappa_kernelS2, delta_kernelS2]; push_cast; ring
  have hN : max (2 * (p : ℝ) - (kernelS2.κ : ℝ) + 2 + kernelS2.δ) (3 : ℝ) < (8 : ℕ) := by
    rw [hexp_q]
    have hp_real : (p : ℝ) ≤ 2 := by exact_mod_cast hp2
    push_cast
    exact max_lt (by linarith) (by norm_num)
  have hmain := mainTheorem_compact kernelS2 p hκp contDiff_benchmarkPhi
    hasCompactSupport_benchmarkPhi hN (benchmarkSchwartzG 3)
    (isRadiallySymmetric_benchmarkSchwartzG 3) (benchmarkSchwartzG_zero 3)
    (fun α hα1 hα2 ↦ multiPartialDeriv_benchmarkSchwartzG_zero α hα1
      (by rw [kappa_kernelS2] at hα2; omega))
  refine ⟨by simpa [hexp_w] using hmain.2.1, ?_⟩
  obtain ⟨C, hCpos, hC⟩ := hmain.2.2
  exact ⟨C, hCpos, fun h hh ↦ hexp_q ▸ hC h hh⟩

/-- Concrete `p = 3` weight convergence (`O(h⁷)`) and ninth-order quadrature accuracy (`O(h⁹)`)
for `kernelS2` and `benchmarkSchwartzG 3` on any Schwartz regular test function `φ ∈ 𝓢(ℝ³, ℝ)`. -/
theorem benchmark_kernelS2_schwartz_three (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    (fun h ↦ WithLp.toLp 2
        (weightsAtStep kernelS2 3 (benchmarkSchwartzG 3) h - limitWeights kernelS2 3))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun h ↦ h ^ ((7 : ℕ) : ℝ)) ∧
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |modifiedTrapezoidal kernelS2 3 (limitWeights kernelS2 3) h φ -
          ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), φ x * kernelS2 x| ≤
        C * h ^ 9 := by
  have hκp : kernelS2.κ ≤ 2 * 3 := by rw [kappa_kernelS2]; omega
  have hexp_w : 2 * ((3 : ℕ) : ℝ) - (kernelS2.κ : ℝ) + 2 = ((7 : ℕ) : ℝ) := by
    rw [kappa_kernelS2]; norm_num
  have hmain := mainTheorem_schwartz kernelS2 3 hκp φ (benchmarkSchwartzG 3)
    (isRadiallySymmetric_benchmarkSchwartzG 3) (benchmarkSchwartzG_zero 3)
    (fun α hα1 hα2 ↦ multiPartialDeriv_benchmarkSchwartzG_zero α hα1
      (by rw [kappa_kernelS2] at hα2; omega))
  have hw := hmain.2.1
  rw [hexp_w] at hw
  refine ⟨hw, ?_⟩
  obtain ⟨C, hCpos, hC⟩ := hmain.2.2
  refine ⟨C, hCpos, fun h hh ↦ ?_⟩
  have h1 := hC h hh
  have hexp : h ^ (2 * ((3 : ℕ) : ℝ) - (kernelS2.κ : ℝ) + 2 + kernelS2.δ) = h ^ 9 := by
    rw [kappa_kernelS2, delta_kernelS2,
      show 2 * ((3 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) + 2 + 2 = ((9 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  rwa [hexp] at h1

end ExactWeightAndBenchmarks

section TaylorExpansionCounterexamples

private lemma sum_pow_eq_zero_or_exists_lower_bound :
    ∀ (d : ℕ) (b : ℕ → ℝ),
      (∀ u : ℝ, ∑ i ∈ Finset.range d, b i * u ^ i = 0) ∨
        ∃ c > 0, ∃ U ≥ 1, ∀ u : ℝ, U ≤ u → c ≤ |∑ i ∈ Finset.range d, b i * u ^ i|
  | 0, _ => Or.inl fun _ ↦ by simp
  | d + 1, b => by
    by_cases hbd : b d = 0
    · rcases sum_pow_eq_zero_or_exists_lower_bound d b with h0 | ⟨c, hc, U, hU, hle⟩
      · exact Or.inl fun u ↦ by rw [Finset.sum_range_succ, hbd, zero_mul, add_zero, h0 u]
      · exact Or.inr ⟨c, hc, U, hU, fun u hu ↦ by
          rw [Finset.sum_range_succ, hbd, zero_mul, add_zero]; exact hle u hu⟩
    · right
      have habs_pos : 0 < |b d| := abs_pos.2 hbd
      by_cases hd0 : d = 0
      · subst hd0
        exact ⟨|b 0|, habs_pos, 1, le_rfl, fun _ _ ↦ by simp⟩
      · let S : ℝ := ∑ i ∈ Finset.range d, |b i|
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        let U : ℝ := max 1 ((2 * S + |b d|) / |b d|)
        refine ⟨|b d| / 2, half_pos habs_pos, U, le_max_left _ _, fun u hu ↦ ?_⟩
        have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
        have hu0 : 0 ≤ u := zero_le_one.trans hu1
        have huS : 2 * S + |b d| ≤ |b d| * u := by
          have hdiv : (2 * S + |b d|) / |b d| ≤ u := (le_max_right _ _).trans hu
          have hm := (div_le_iff₀ habs_pos).1 hdiv
          linarith
        have hlow_sum : |∑ i ∈ Finset.range d, b i * u ^ i| ≤ S * u ^ (d - 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hid : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
          rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 i)]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu1 hid) (abs_nonneg _)
        have htop : |b d * u ^ d| = (|b d| * u) * u ^ (d - 1) := by
          have hu_pow : u ^ d = u * u ^ (d - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [abs_mul, abs_of_nonneg (pow_nonneg hu0 d), hu_pow, mul_assoc]
        have hpow_ge1 : 1 ≤ u ^ (d - 1) := one_le_pow₀ hu1
        have htri := abs_sub_le (b d * u ^ d) (∑ i ∈ Finset.range (d + 1), b i * u ^ i) 0
        have hdiff_eq : b d * u ^ d - ∑ i ∈ Finset.range (d + 1), b i * u ^ i =
            -(∑ i ∈ Finset.range d, b i * u ^ i) := by rw [Finset.sum_range_succ]; ring
        rw [sub_zero, sub_zero, hdiff_eq, abs_neg] at htri
        have hmul_le : (2 * S + |b d|) * u ^ (d - 1) ≤ (|b d| * u) * u ^ (d - 1) :=
          mul_le_mul_of_nonneg_right huS (pow_nonneg hu0 _)
        have hS_nn : 0 ≤ S * u ^ (d - 1) := mul_nonneg hS0 (pow_nonneg hu0 _)
        have hbd_le : |b d| ≤ |b d| * u ^ (d - 1) := le_mul_of_one_le_right habs_pos.le hpow_ge1
        have hexp_mul : (2 * S + |b d|) * u ^ (d - 1) =
            S * u ^ (d - 1) + S * u ^ (d - 1) + |b d| * u ^ (d - 1) := by ring
        linarith

private lemma exists_puncturedTrapezoidal_kernelS1_sq_decay :
    ∃ C > 0, ∀ h : ℝ, 1 ≤ h →
      0 ≤ puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x) ∧
      h ^ 2 * puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x) ≤ C := by
  let g₂ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
    SchwartzMap.smulLeftCLM ℝ (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) (benchmarkSchwartzG 3)
  have htemp : Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) :=
    Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin 3))
  have hg₂_apply : ∀ x : EuclideanSpace ℝ (Fin 3), g₂ x = ‖x‖ ^ 2 * benchmarkSchwartzG 3 x :=
    fun x ↦ by rw [SchwartzMap.smulLeftCLM_apply_apply htemp, smul_eq_mul]
  obtain ⟨C, hCpos, hC⟩ :=
    (HasPolyDecayDeriv.of_schwartz 0 g₂).exists_bound_puncturedTrapezoidal_ge_one kernelS1 0
  refine ⟨C, hCpos, fun h hh1 ↦ ?_⟩
  have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  have hsum1 : Summable fun β : {β : Fin 3 → ℤ // β ≠ 0} ↦
      benchmarkSchwartzG 3 (h • EuclideanSpace.intPoint β.1) *
        kernelS1 (h • EuclideanSpace.intPoint β.1) := by
    simpa only [monomial_zero, mul_one] using
      summable_puncturedTrapezoidal_schwartz (benchmarkSchwartzG 3) kernelS1 0 hh
  have hsum2 : Summable fun β : {β : Fin 3 → ℤ // β ≠ 0} ↦
      g₂ (h • EuclideanSpace.intPoint β.1) * kernelS1 (h • EuclideanSpace.intPoint β.1) := by
    simpa only [monomial_zero, mul_one] using
      summable_puncturedTrapezoidal_schwartz g₂ kernelS1 0 hh
  have hterm_nn : ∀ β : {β : Fin 3 → ℤ // β ≠ 0},
      0 ≤ benchmarkSchwartzG 3 (h • EuclideanSpace.intPoint β.1) *
        kernelS1 (h • EuclideanSpace.intPoint β.1) := fun β ↦ by
    rw [benchmarkSchwartzG_apply, kernelS1_apply]; positivity
  have hnn : 0 ≤ puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x) := by
    rw [puncturedTrapezoidal_def]
    exact mul_nonneg (pow_nonneg hh.le 3) (tsum_nonneg hterm_nn)
  refine ⟨hnn, ?_⟩
  have hterm_le : ∀ β : {β : Fin 3 → ℤ // β ≠ 0},
      h ^ 2 *
          (benchmarkSchwartzG 3 (h • EuclideanSpace.intPoint β.1) *
            kernelS1 (h • EuclideanSpace.intPoint β.1)) ≤
        g₂ (h • EuclideanSpace.intPoint β.1) * kernelS1 (h • EuclideanSpace.intPoint β.1) :=
    fun β ↦ by
      have hnorm : h ≤ ‖h • EuclideanSpace.intPoint β.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
        exact le_mul_of_one_le_right hh.le (norm_intPoint_ge_one β.2)
      rw [hg₂_apply, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hh.le hnorm 2) (hterm_nn β)
  have htsum_le := (hsum1.mul_left (h ^ 2)).tsum_le_tsum hterm_le hsum2
  rw [tsum_mul_left] at htsum_le
  have hg₂_bd : puncturedTrapezoidal h (fun x ↦ g₂ x * kernelS1 x) ≤ C :=
    (le_abs_self _).trans (by simpa only [monomial_zero, mul_one] using hC h hh1)
  calc h ^ 2 * puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x)
      = h ^ 3 * (h ^ 2 * ∑' β : {β : Fin 3 → ℤ // β ≠ 0},
          benchmarkSchwartzG 3 (h • EuclideanSpace.intPoint β.1) *
            kernelS1 (h • EuclideanSpace.intPoint β.1)) := by
        rw [puncturedTrapezoidal_def]; ring
    _ ≤ h ^ 3 * ∑' β : {β : Fin 3 → ℤ // β ≠ 0},
          g₂ (h • EuclideanSpace.intPoint β.1) * kernelS1 (h • EuclideanSpace.intPoint β.1) :=
        mul_le_mul_of_nonneg_left htsum_le (pow_nonneg hh.le 3)
    _ = puncturedTrapezoidal h (fun x ↦ g₂ x * kernelS1 x) := by rw [puncturedTrapezoidal_def]
    _ ≤ C := hg₂_bd

/-- Counterexample to the literal remainder-free polynomial identity for `rhsVec`: for `kernelS1`
(`n = 3`, `δ = 3/2`, `κ = 0`), `p = 0`, `g = benchmarkSchwartzG 3`, and every degree `k : ℕ`,
`rhsVec kernelS1 0 (benchmarkSchwartzG 3) h` is never equal to a finite polynomial
`limitRhsVec kernelS1 0 ξ + h ^ 2 * ∑_{j=0}^k A_j(ξ) h^(2j)` for all `h > 0`. -/
theorem not_exact_poly_rhsVec_kernelS1 (k : ℕ) :
    ¬∃ A : ℕ → nonnegGrid 3 kernelS1.κ 0 → ℝ, ∀ h : ℝ, 0 < h →
      rhsVec kernelS1 0 (benchmarkSchwartzG 3) h =
        fun ξ ↦ limitRhsVec kernelS1 0 ξ +
          h ^ 2 * ∑ j ∈ Finset.range (k + 1), A j ξ * h ^ (2 * j) := by
  rintro ⟨A, hA⟩
  have h0_mem : (0 : Fin 3 → ℕ) ∈ nonnegGrid 3 kernelS1.κ 0 := by
    rw [mem_nonnegGrid, kappa_kernelS1]
    exact ⟨by simp, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  let ξ₀ : nonnegGrid 3 kernelS1.κ 0 := ⟨0, h0_mem⟩
  let I₀ : ℝ := ∫ x, benchmarkSchwartzG 3 x * kernelS1 x
  have hI₀_pos : 0 < I₀ := integral_benchmarkSchwartzG_mul_kernelS1_pos
  obtain ⟨C₂, hC₂_pos, hT⟩ := exists_puncturedTrapezoidal_kernelS1_sq_decay
  let b : ℕ → ℝ := fun i ↦ if i = 0 then limitRhsVec kernelS1 0 ξ₀ else A (i - 1) ξ₀
  have hpoly_eq : ∀ h : ℝ,
      limitRhsVec kernelS1 0 ξ₀ + h ^ 2 * ∑ j ∈ Finset.range (k + 1), A j ξ₀ * h ^ (2 * j) =
        ∑ i ∈ Finset.range (k + 2), b i * (h ^ 2) ^ i := fun h ↦ by
    rw [Finset.sum_range_succ' (fun i ↦ b i * (h ^ 2) ^ i)]
    simp only [b, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel, pow_zero, mul_one, add_comm]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add]; ring
  have hshift0 : shiftedExponent kernelS1.κ ξ₀.1 = 0 := by
    ext l; change shiftedExponent kernelS1.κ (0 : Fin 3 → ℕ) l = 0
    simp [shiftedExponent_apply, kappa_kernelS1]
  have hid : ∀ h : ℝ, 0 < h →
      I₀ - puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x) =
        h ^ (3 / 2 : ℝ) * ∑ i ∈ Finset.range (k + 2), b i * (h ^ 2) ^ i := fun h hh ↦ by
    have hξ := congrFun (hA h hh) ξ₀
    rw [hpoly_eq h, rhsVec_apply] at hξ
    have hexp : 2 * (l1Norm ξ₀.1 : ℝ) - (kernelS1.κ : ℝ) + kernelS1.δ = 3 / 2 := by
      change 2 * (l1Norm (0 : Fin 3 → ℕ) : ℝ) - (kernelS1.κ : ℝ) + kernelS1.δ = 3 / 2
      simp [kappa_kernelS1, delta_kernelS1]
    rw [hexp, hshift0] at hξ
    simp only [monomial_zero, mul_one] at hξ
    have hpow_ne : h ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hh _).ne'
    calc I₀ - puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x)
        = h ^ (3 / 2 : ℝ) * ((1 / h ^ (3 / 2 : ℝ)) *
            (I₀ - puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x))) := by
          field_simp [hpow_ne]
      _ = h ^ (3 / 2 : ℝ) * ∑ i ∈ Finset.range (k + 2), b i * (h ^ 2) ^ i := by rw [hξ]
  rcases sum_pow_eq_zero_or_exists_lower_bound (k + 2) b with hzero | ⟨c, hc_pos, U, hU1, hlow⟩
  · let h : ℝ := max 1 (C₂ / I₀ + 1)
    have hh1 : 1 ≤ h := le_max_left _ _
    have hId := hid h (lt_of_lt_of_le zero_lt_one hh1)
    rw [hzero (h ^ 2), mul_zero] at hId
    have hTeq : puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x) = I₀ := by
      linarith
    have hTbd := (hT h hh1).2
    rw [hTeq] at hTbd
    have hhI : C₂ + I₀ ≤ h * I₀ := by
      have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (C₂ / I₀ + 1)) hI₀_pos.le
      rwa [add_mul, div_mul_cancel₀ _ hI₀_pos.ne', one_mul] at h1
    nlinarith
  · let B : ℝ := I₀ + C₂ + 1
    let h : ℝ := max U (B / c)
    have hhU : U ≤ h := le_max_left _ _
    have hh1 : 1 ≤ h := hU1.trans hhU
    have hh_pos : 0 < h := lt_of_lt_of_le zero_lt_one hh1
    have hP_ge : c ≤ |∑ i ∈ Finset.range (k + 2), b i * (h ^ 2) ^ i| := hlow (h ^ 2) (by nlinarith)
    have hrpow_ge : h ≤ h ^ (3 / 2 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hh1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    have hrhs_ge : B ≤ |h ^ (3 / 2 : ℝ) * ∑ i ∈ Finset.range (k + 2), b i * (h ^ 2) ^ i| := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hh_pos.le _)]
      have hBc : B ≤ h * c := by
        have hm := (div_le_iff₀ hc_pos).1 (le_max_right U (B / c))
        linarith
      exact hBc.trans (mul_le_mul hrpow_ge hP_ge hc_pos.le (Real.rpow_nonneg hh_pos.le _))
    obtain ⟨hTnn, hTsq⟩ := hT h hh1
    have hTle : puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x) ≤ C₂ := by
      have hsq1 : 1 ≤ h ^ 2 := one_le_pow₀ hh1
      nlinarith
    have hlhs_le : |I₀ - puncturedTrapezoidal h (fun x ↦ benchmarkSchwartzG 3 x * kernelS1 x)| ≤
        I₀ + C₂ := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← hid h hh_pos] at hrhs_ge
    linarith [show B = I₀ + C₂ + 1 from rfl]

/-- Counterexample for odd `κ`: for `oddKappaKernel6D` (`n = 6`, `δ = 1`, `κ = 1`), `p = 1`
(`2p ≥ κ`), `k = 1`, and the radially symmetric Schwartz function `perturbedSchwartzG6D` (whose
derivatives of orders `1` through `2p - κ + 1 = 3` vanish at `0`), the odd-power asymptotic
template `limitRhsVec + h ^ 3 * (A₀ + A₁ h²)` cannot approximate `rhsVec` to order `O(h⁷)` on
`(0, h₀)` for any `h₀ > 0`, because `rhsVec` has a genuine `(1 / 6) * h ^ 4` term. -/
theorem not_odd_power_asymptotic_rhsVec_oddKappa6D :
    ¬∃ (A : ℕ → nonnegGrid 6 oddKappaKernel6D.κ 1 → ℝ) (C : ℝ) (h₀ : ℝ),
      0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ → ∀ ξ : nonnegGrid 6 oddKappaKernel6D.κ 1,
        |rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D h ξ -
            (limitRhsVec oddKappaKernel6D 1 ξ +
              h ^ 3 * ∑ j ∈ Finset.range 2, A j ξ * h ^ (2 * j))| ≤
          C * h ^ 7 := by
  rintro ⟨A, C, h₀, hh₀, hbound⟩
  have he0_mem : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℕ) ∈ nonnegGrid 6 oddKappaKernel6D.κ 1 := by
    rw [mem_nonnegGrid, kappa_oddKappaKernel6D]
    refine ⟨by simp [l1Norm_def, Fin.sum_univ_six], fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    simp
  let ξ₁ : nonnegGrid 6 oddKappaKernel6D.κ 1 := ⟨![1, 0, 0, 0, 0, 0], he0_mem⟩
  have hshift : shiftedExponent oddKappaKernel6D.κ ξ₁.1 = ![1, 0, 0, 0, 0, 0] := by
    ext l
    change shiftedExponent oddKappaKernel6D.κ (![1, 0, 0, 0, 0, 0] : Fin 6 → ℕ) l = _
    fin_cases l <;> simp [shiftedExponent_apply, kappa_oddKappaKernel6D]
  have hexp : 2 * (l1Norm ξ₁.1 : ℝ) - (oddKappaKernel6D.κ : ℝ) + oddKappaKernel6D.δ = 2 := by
    change 2 * (l1Norm (![1, 0, 0, 0, 0, 0] : Fin 6 → ℕ) : ℝ) -
      (oddKappaKernel6D.κ : ℝ) + oddKappaKernel6D.δ = 2
    rw [kappa_oddKappaKernel6D, delta_oddKappaKernel6D]
    simp [l1Norm_def, Fin.sum_univ_six]
  obtain ⟨C₁, hC₁_pos, hasymp⟩ := exists_perturbedSchwartzG6D_oddKappaKernel6D_asymptotic
  let a₀ : ℝ := A 0 ξ₁
  let a₁ : ℝ := A 1 ξ₁
  let M : ℝ := max C 0 + C₁ + |a₁| + 1
  have hM_pos : 0 < M := by positivity
  have hquad_bd : ∀ t : ℝ, 0 < t → t < min h₀ 1 → |(1 / 6 : ℝ) * t - a₀| ≤ M * t ^ 2 := by
    intro t ht ht_lt
    have hth₀ : t < h₀ := lt_of_lt_of_le ht_lt (min_le_left _ _)
    have ht1 : t ≤ 1 := (lt_of_lt_of_le ht_lt (min_le_right _ _)).le
    have hb1 := hbound t ht hth₀ ξ₁
    have hb2 := hasymp t ht ht1
    have hrhs_eq : rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ =
        (1 / t ^ (2 : ℝ)) *
          ((∫ x, perturbedSchwartzG6D x * oddKappaKernel6D x *
              monomial ![1, 0, 0, 0, 0, 0] x) -
            puncturedTrapezoidal t
              (fun x ↦ perturbedSchwartzG6D x * oddKappaKernel6D x *
                monomial ![1, 0, 0, 0, 0, 0] x)) := by rw [rhsVec_apply, hexp, hshift]
    have hlim_eq : limitRhsVec oddKappaKernel6D 1 ξ₁ =
        quadratureConst oddKappaKernel6D ![1, 0, 0, 0, 0, 0] := by rw [limitRhsVec_apply, hshift]
    rw [← hrhs_eq, ← hlim_eq] at hb2
    have hsum2 : ∑ j ∈ Finset.range 2, A j ξ₁ * t ^ (2 * j) = a₀ + a₁ * t ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [a₀, a₁]
    rw [hsum2] at hb1
    have hdiff : t ^ 3 * ((1 / 6 : ℝ) * t - a₀) =
        (rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
          (limitRhsVec oddKappaKernel6D 1 ξ₁ + t ^ 3 * (a₀ + a₁ * t ^ 2))) -
        (rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
          (limitRhsVec oddKappaKernel6D 1 ξ₁ + (1 / 6 : ℝ) * t ^ 4)) +
        a₁ * t ^ 5 := by ring
    have hb1' : |rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
          (limitRhsVec oddKappaKernel6D 1 ξ₁ + t ^ 3 * (a₀ + a₁ * t ^ 2))| ≤
        max C 0 * t ^ 5 :=
      (hb1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht.le 7))).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by omega)) (le_max_right _ _))
    have hb2' : |rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
          (limitRhsVec oddKappaKernel6D 1 ξ₁ + (1 / 6 : ℝ) * t ^ 4)| ≤ C₁ * t ^ 5 :=
      hb2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (by omega)) hC₁_pos.le)
    have htot : t ^ 3 * |(1 / 6 : ℝ) * t - a₀| ≤ t ^ 3 * (M * t ^ 2) := by
      have hlhs : t ^ 3 * |(1 / 6 : ℝ) * t - a₀| = |t ^ 3 * ((1 / 6 : ℝ) * t - a₀)| := by
        rw [abs_mul, abs_of_pos (pow_pos ht 3)]
      have hM_eq : t ^ 3 * (M * t ^ 2) = (max C 0 + C₁ + |a₁| + 1) * t ^ 5 := by
        simp only [M]; ring
      rw [hlhs, hdiff, hM_eq]
      have htri1 := abs_add_le
        ((rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
            (limitRhsVec oddKappaKernel6D 1 ξ₁ + t ^ 3 * (a₀ + a₁ * t ^ 2))) -
          (rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
            (limitRhsVec oddKappaKernel6D 1 ξ₁ + (1 / 6 : ℝ) * t ^ 4)))
        (a₁ * t ^ 5)
      have htri2 := abs_sub
        (rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
          (limitRhsVec oddKappaKernel6D 1 ξ₁ + t ^ 3 * (a₀ + a₁ * t ^ 2)))
        (rhsVec oddKappaKernel6D 1 perturbedSchwartzG6D t ξ₁ -
          (limitRhsVec oddKappaKernel6D 1 ξ₁ + (1 / 6 : ℝ) * t ^ 4))
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le 5)] at htri1
      have hpow5_nn : 0 ≤ t ^ 5 := pow_nonneg ht.le 5
      linarith
    exact le_of_mul_le_mul_left htot (pow_pos ht 3)
  let δ₀ : ℝ := min h₀ 1
  have hδ₀_pos : 0 < δ₀ := lt_min hh₀ zero_lt_one
  let h : ℝ := min (δ₀ / 3) (1 / (60 * M))
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have h2h_lt : 2 * h < δ₀ := by linarith [min_le_left (δ₀ / 3) (1 / (60 * M))]
  have h1 := hquad_bd h hh_pos (by linarith)
  have h2 := hquad_bd (2 * h) (by positivity) h2h_lt
  have hsub : (1 / 6 : ℝ) * h = ((1 / 6 : ℝ) * (2 * h) - a₀) - ((1 / 6 : ℝ) * h - a₀) := by ring
  have htri := abs_sub ((1 / 6 : ℝ) * (2 * h) - a₀) ((1 / 6 : ℝ) * h - a₀)
  rw [← hsub, abs_of_pos (by positivity)] at htri
  have h5M : 5 * M * h ≤ 1 / 12 := by
    calc 5 * M * h ≤ 5 * M * (1 / (60 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = 1 / 12 := by field_simp [hM_pos.ne']; ring
  have hsq_le : 5 * M * h ^ 2 ≤ (1 / 12 : ℝ) * h := by
    calc 5 * M * h ^ 2 = (5 * M * h) * h := by ring
      _ ≤ (1 / 12 : ℝ) * h := mul_le_mul_of_nonneg_right h5M hh_pos.le
  nlinarith

end TaylorExpansionCounterexamples

section OffDiagonalSubscriptCounterexamples

/-- Counterexample to the literal sub-block count $\binom{n - 2}{k}$ in Theorem 4.13
(`\label{theorem:structure off}`, line 856): both for $(n, \kappa, k) = (3, 0, 2)$
($\binom{3}{2} = 3 \neq 0 = \binom{1}{2}$) and under the standing Section 4.2 regime
$\kappa \neq 0$, $0 < k < n - \kappa$, $2p \ge \kappa$ at $(n, \kappa, p, k) = (4, 1, 2, 2)$
(where all $\binom{4 - 1}{2} = 3$ sub-blocks $\mathcal{I}_J(4, 2; 0, 2)$ are nonempty, whereas
$\binom{4 - 2}{2} = 1$). -/
theorem not_subblock_count_choose_sub_two :
    ((Finset.univ.filter fun i : Fin 3 ↦ 0 ≤ i.val).powersetCard 2).card ≠ (3 - 2).choose 2 ∧
    ((Finset.univ.filter fun i : Fin 4 ↦ 1 ≤ i.val).powersetCard 2).card ≠ (4 - 2).choose 2 ∧
    ∀ J ∈ (Finset.univ.filter fun i : Fin 4 ↦ 1 ≤ i.val).powersetCard 2,
      (nonnegGridZeroOn 4 1 2 J).Nonempty := by
  simp only [nonnegGridZeroOn_def, nonnegGrid_def, l1Norm_def]
  decide

/-- Counterexample to the literal subscript $\boldsymbol{B}_{k, j} = \boldsymbol{D}_{n - \kappa}$
in Lemma 4.14 (`\label{lemma: equivalence off}`, line 878): for $(n, \kappa, p, k) =
(3, 1, 2, 2)$ and $J = \{1, 2\} \subseteq \{i \in \mathrm{Fin}\, 3 : 1 \le i\}$ with $|J| = 2$,
the sub-block index set $\mathcal{I}_J(3, 2; 0, 2)$ has cardinality $2$ (matching
$|\mathcal{I}^+(3 - 2, 2)| = 2$), whereas $\mathcal{I}^+(3 - 1, 2)$ has cardinality $1$. -/
theorem not_card_nonnegGridZeroOn_eq_posGrid_sub_kappa :
    (∀ i ∈ ({1, 2} : Finset (Fin 3)), 1 ≤ i.val) ∧
    ({1, 2} : Finset (Fin 3)).card = 2 ∧
    (nonnegGridZeroOn 3 1 2 ({1, 2} : Finset (Fin 3))).card ≠ (posGrid (3 - 1) 2).card := by
  simp only [nonnegGridZeroOn_def, nonnegGrid_def, posGrid_def, l1Norm_def]
  decide

end OffDiagonalSubscriptCounterexamples

section UniversalRefutationsAndNonVacuity

/-- Universal refutation of the literal remainder-free polynomial identity in Corollary 3.8
(`\label{corollary:Taylor for C}`, `main.tex` lines 469–473, `arXiv:2208.09753v1`), holding even
when `g` is restricted to radially symmetric Schwartz functions. -/
theorem not_corollary_Taylor_for_C :
    ¬(∀ (n : ℕ) (s : WeaklySingularKernel n) (p k : ℕ), s.κ ≤ 2 * p →
      ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        IsRadiallySymmetric g → g 0 = 1 →
        (∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
          multiPartialDeriv α g 0 = 0) →
        ∃ A : ℕ → nonnegGrid n s.κ p → ℝ, ∀ h : ℝ, 0 < h →
          rhsVec s p g h = fun ξ ↦ limitRhsVec s p ξ +
            h ^ (2 * p - s.κ + 2) * ∑ j ∈ Finset.range (k + 1), A j ξ * h ^ (2 * j)) := by
  intro h
  obtain ⟨A, hA⟩ := h 3 kernelS1 0 0 (by simp [kappa_kernelS1]) (benchmarkSchwartzG 3)
    (isRadiallySymmetric_benchmarkSchwartzG 3) (benchmarkSchwartzG_zero 3)
    (fun α h1 h2 ↦ multiPartialDeriv_benchmarkSchwartzG_zero α h1
      (by rw [kappa_kernelS1] at h2; omega))
  have hexp : 2 * 0 - kernelS1.κ + 2 = 2 := by rw [kappa_kernelS1]
  exact not_exact_poly_rhsVec_kernelS1 0 ⟨A, fun h hh ↦ by simpa only [hexp] using hA h hh⟩

/-- Universal refutation of the unshifted odd-power asymptotic template `h^(2p - κ + 2)` in
Corollary 3.8 (`\label{corollary:Taylor for C}`, `main.tex` lines 469–473, `arXiv:2208.09753v1`),
holding even when `g` is restricted to radially symmetric Schwartz functions. -/
theorem not_corollary_Taylor_for_C_asymptotic :
    ¬(∀ (n : ℕ) (s : WeaklySingularKernel n) (p k : ℕ), s.κ ≤ 2 * p →
      ∀ g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        IsRadiallySymmetric g → g 0 = 1 →
        (∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
          multiPartialDeriv α g 0 = 0) →
        ∃ (A : ℕ → nonnegGrid n s.κ p → ℝ) (C h₀ : ℝ), 0 < h₀ ∧
          ∀ h : ℝ, 0 < h → h < h₀ → ∀ ξ : nonnegGrid n s.κ p,
            |rhsVec s p g h ξ - (limitRhsVec s p ξ +
                h ^ (2 * p - s.κ + 2) * ∑ j ∈ Finset.range (k + 1), A j ξ * h ^ (2 * j))| ≤
              C * h ^ (2 * p - s.κ + 2 * k + 4)) := by
  intro h
  obtain ⟨A, C, h₀, hh₀, hA⟩ := h 6 oddKappaKernel6D 1 1 (by rw [kappa_oddKappaKernel6D]; omega)
    perturbedSchwartzG6D isRadiallySymmetric_perturbedSchwartzG6D perturbedSchwartzG6D_zero
    (fun α h1 h2 ↦ multiPartialDeriv_perturbedSchwartzG6D_zero α h1
      (by rw [kappa_oddKappaKernel6D] at h2; omega))
  have hexp1 : 2 * 1 - oddKappaKernel6D.κ + 2 = 3 := by rw [kappa_oddKappaKernel6D]
  have hexp2 : 2 * 1 - oddKappaKernel6D.κ + 2 * 1 + 4 = 7 := by rw [kappa_oddKappaKernel6D]
  exact not_odd_power_asymptotic_rhsVec_oddKappa6D
    ⟨A, C, h₀, hh₀, fun h hh hh0 ξ ↦ by simpa only [hexp1, hexp2] using hA h hh hh0 ξ⟩

/-- Standing-hypothesis non-vacuity witness: there exist non-degenerate `n ≥ 2`, an admissible
weakly singular kernel `s` with `0 < s.κ ≤ 2p`, a compactly supported `C^N` regular test function
`φ` with `N > max (2p - s.κ + 2 + s.δ) n`, and a radially symmetric Schwartz function `g` with
`g(0) = 1` and vanishing derivatives up to order `2p - s.κ + 1`. -/
theorem exists_nondegenerate_kernel_and_testFunctions :
    ∃ (n N : ℕ) (s : WeaklySingularKernel n) (p : ℕ)
      (φ : EuclideanSpace ℝ (Fin n) → ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)),
      2 ≤ n ∧ 0 < s.κ ∧ s.κ ≤ 2 * p ∧
      ContDiff ℝ N φ ∧ HasCompactSupport φ ∧
      max (2 * (p : ℝ) - (s.κ : ℝ) + 2 + s.δ) (n : ℝ) < N ∧
      IsRadiallySymmetric g ∧ g 0 = 1 ∧
      (∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ 2 * p - s.κ + 1 →
        multiPartialDeriv α g 0 = 0) :=
  ⟨3, 8, kernelS2, 1, benchmarkPhi, benchmarkSchwartzG 3,
    by decide, by rw [kappa_kernelS2]; decide, by rw [kappa_kernelS2]; decide,
    contDiff_benchmarkPhi, hasCompactSupport_benchmarkPhi,
    by rw [kappa_kernelS2, delta_kernelS2]; norm_num,
    isRadiallySymmetric_benchmarkSchwartzG 3, benchmarkSchwartzG_zero 3,
    fun α h1 h2 ↦ multiPartialDeriv_benchmarkSchwartzG_zero α h1
      (by rw [kappa_kernelS2] at h2; omega)⟩

end UniversalRefutationsAndNonVacuity

end Papers.arxiv_2208_09753

end
