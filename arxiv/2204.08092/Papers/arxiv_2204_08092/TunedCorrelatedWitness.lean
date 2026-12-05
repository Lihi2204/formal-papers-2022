module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith, "The
   Existence and Uniqueness of Solutions for Kernel-Based System Identification",
   arXiv:2204.08092 (v1), https://arxiv.org/abs/2204.08092. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08092.Defs
public import Papers.arxiv_2204_08092.StabilityAndRepresenter
public import Papers.arxiv_2204_08092.KernelIntegration
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tuned/Correlated Infinite-Dimensional Kernel Realizations and Joint Non-Vacuity

This module proves that the discrete-time and continuous-time **Tuned/Correlated (TC)** kernels
introduced in Section 1 of `arXiv:2204.08092v1` are genuine infinite-dimensional integrable Mercer
kernels, proves continuity of the LTI convolution functionals on their reproducing kernel Hilbert
spaces, and jointly instantiates Theorems 1, 2, 3, Lemma 4, Corollary 5, and Lemma 6 on concrete
non-degenerate system-identification inputs with nonzero global minimizers `gStar ≠ 0`, entirely
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.08092».discTCKernel`: discrete-time Tuned/Correlated kernel
  $\mathbb{k}_{\mathrm{TC}}(s, t) = \alpha^{\max(s, t)}$ for $\alpha \in (0, 1)$.
* `Papers.«arxiv-2204.08092».isDiscMercerKernel_discTCKernel`,
  `Papers.«arxiv-2204.08092».posDef_submatrix_discTCKernel`,
  `Papers.«arxiv-2204.08092».not_finiteDimensional_discMercerRKHS_discTCKernel`,
  `Papers.«arxiv-2204.08092».isDiscIntegrableKernel_discTCKernel`,
  `Papers.«arxiv-2204.08092».isDiscStableKernel_discTCKernel`: discrete-time Mercer, strict
  positive-definiteness on distinct nodes, infinite-dimensionality, integrability, and BIBO
  stability properties of `discTCKernel`.
* `Papers.«arxiv-2204.08092».contTCKernel`: continuous-time Tuned/Correlated kernel
  $\mathbb{k}_{\mathrm{TC}}(s, t) = e^{-\beta \max(s, t)}$ for $\beta > 0$.
* `Papers.«arxiv-2204.08092».isContMercerKernel_contTCKernel`,
  `Papers.«arxiv-2204.08092».posDef_submatrix_contTCKernel`,
  `Papers.«arxiv-2204.08092».not_finiteDimensional_contMercerRKHS_contTCKernel`,
  `Papers.«arxiv-2204.08092».isContIntegrableKernel_contTCKernel`,
  `Papers.«arxiv-2204.08092».isContStableKernel_contTCKernel`: continuous-time Mercer, strict
  positive-definiteness on distinct nodes, infinite-dimensionality, integrability, and BIBO
  stability properties of `contTCKernel`.
* `Papers.«arxiv-2204.08092».continuous_discConvApply_discTCKernel`,
  `Papers.«arxiv-2204.08092».continuous_contConvApply_contTCKernel`: continuity of
  $\mathrm{L}_\tau^u$ on any RKHS with a TC kernel.
* `Papers.«arxiv-2204.08092».tcUnitStepDisc`, `Papers.«arxiv-2204.08092».tcUnitStepCont`:
  nonzero bounded unit-step input signals.
* `Papers.«arxiv-2204.08092».exists_infiniteDim_discTC_kri_solution`,
  `Papers.«arxiv-2204.08092».exists_infiniteDim_contTC_kri_solution`,
  `Papers.«arxiv-2204.08092».exists_infiniteDim_discTC_half_kri_solution`,
  `Papers.«arxiv-2204.08092».exists_infiniteDim_contTC_one_kri_solution`: joint non-vacuity
  checks instantiating Theorems 1--3, Lemma 4, Corollary 5, and Lemma 6 with `gStar ≠ 0`.

## Source correspondence

* `sec_01_Introduction.tex` (line 7): tuned/correlated (TC) kernels for LTI identification.
* `sec_03_Problem.tex` and `sec_04_ConvolutionContinuity.tex`: Theorems 1, 2, 3, Lemma 4,
  Corollary 5, and Lemma 6.
-/

public section

namespace Papers.arxiv_2204_08092

open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Matrix Topology

/-! ### Generic infinite-dimensionality criterion for positive-definite kernels -/

/-- Finite kernel sections at a node tuple whose Gram submatrix is positive definite are linearly
independent in any complete RKHS with kernel `k`. -/
theorem linearIndependent_kerFun_one_of_posDef {T H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ] {k : T → T → ℝ}
    (hH : IsRKHSWithKernel H k) {n : ℕ} {t : Fin n → T}
    (ht : (Matrix.submatrix k t t).PosDef) :
    LinearIndependent ℝ (fun i : Fin n ↦ RKHS.kerFun H (t i) 1) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  by_contra ha0
  have hne : a ≠ 0 := fun h ↦ ha0 fun i ↦ congrFun h i
  have hnorm_zero : ‖∑ i : Fin n, a i • RKHS.kerFun H (t i) 1‖ ^ 2 = 0 := by
    rw [ha, norm_zero, sq, mul_zero]
  have hquad_zero : (star a ⬝ᵥ ((Matrix.submatrix k t t) *ᵥ a)) = 0 := by
    have hnorm_eq : ‖∑ i : Fin n, a i • RKHS.kerFun H (t i) 1‖ ^ 2 =
        star a ⬝ᵥ ((Matrix.submatrix k t t) *ᵥ a) := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
        hH.inner_kerFun_one, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change a i * (a j * k (t j) (t i)) = a i * (k (t i) (t j) * a j)
      rw [hH.symm (t j) (t i)]
      ring
    rw [← hnorm_eq, hnorm_zero]
  have hpos := ht.dotProduct_mulVec_pos hne
  linarith

/-- Any complete RKHS whose kernel admits positive-definite finite Gram submatrices of every size
is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_of_submatrix_posDef {T H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H T ℝ] {k : T → T → ℝ}
    (hH : IsRKHSWithKernel H k)
    (hpos : ∀ n : ℕ, ∃ t : Fin n → T, (Matrix.submatrix k t t).PosDef) :
    ¬ FiniteDimensional ℝ H := by
  intro hfd
  obtain ⟨t, ht⟩ := hpos (Module.finrank ℝ H + 1)
  have hcard := (linearIndependent_kerFun_one_of_posDef hH ht).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-! ### Discrete-time Tuned/Correlated (TC) kernel -/

/-- Discrete-time Tuned/Correlated (TC) kernel
$\mathbb{k}_{\mathrm{TC}}(s, t) = \alpha^{\max(s, t)}$ on $\mathbb{Z}_+ \times \mathbb{Z}_+$
for decay parameter $\alpha \in (0, 1)$ (`sec_01_Introduction.tex`). -/
def discTCKernel (α : ℝ) (s t : ℕ) : ℝ := α ^ max s t

theorem discTCKernel_def (α : ℝ) (s t : ℕ) :
    discTCKernel α s t = α ^ max s t := by rfl

@[simp]
theorem discTCKernel_apply (α : ℝ) (s t : ℕ) :
    discTCKernel α s t = α ^ max s t := by rfl

private theorem hasSum_ite_le_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ if k ≤ m then α ^ m else 0) (α ^ k * (1 - α)⁻¹) := by
  let f : ℕ → ℝ := fun m ↦ if k ≤ m then α ^ m else 0
  have hshift : HasSum (fun n : ℕ ↦ f (n + k)) (α ^ k * (1 - α)⁻¹) := by
    have heq : (fun n : ℕ ↦ f (n + k)) = fun n : ℕ ↦ α ^ k * α ^ n := by
      ext n
      dsimp [f]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left k n)).elim), add_comm, pow_add]
    rw [heq]
    exact (hasSum_geometric_of_lt_one hα0 hα1).mul_left (α ^ k)
  have hzero : ∑ i ∈ Finset.range k, f i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    dsimp [f]
    rw [ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt (Finset.mem_range.mp hi) h).elim)]
  have htot := (hasSum_nat_add_iff k).mp hshift
  rwa [hzero, add_zero] at htot

private theorem tsum_finset_sum_comm {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, Summable (g i)) :
    (∑ i ∈ s, ∑' m : ℕ, g i m) = ∑' m : ℕ, ∑ i ∈ s, g i m :=
  (hasSum_sum fun i hi ↦ (hg i hi).hasSum).tsum_eq.symm

private theorem discTCKernel_quadForm_eq {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {n : ℕ}
    (t : Fin n → ℕ) (a : Fin n → ℝ) :
    Summable (fun m : ℕ ↦ α ^ m * (∑ i : Fin n, if t i ≤ m then a i else 0) ^ 2) ∧
      ∑ i : Fin n, ∑ j : Fin n, a i * discTCKernel α (t i) (t j) * a j =
        (1 - α) * ∑' m : ℕ, α ^ m * (∑ i : Fin n, if t i ≤ m then a i else 0) ^ 2 := by
  let f : Fin n → Fin n → ℕ → ℝ := fun i j m ↦
    a i * a j * (if max (t i) (t j) ≤ m then α ^ m else 0)
  have hf_sum : ∀ i j : Fin n, Summable (f i j) := fun i j ↦
    (hasSum_ite_le_pow hα0 hα1 (max (t i) (t j))).summable.mul_left (a i * a j)
  have hf_tsum : ∀ i j : Fin n,
      a i * discTCKernel α (t i) (t j) * a j = (1 - α) * ∑' m : ℕ, f i j m := by
    intro i j
    have hts := (hasSum_ite_le_pow hα0 hα1 (max (t i) (t j))).tsum_eq
    have h1a : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.ne'
    dsimp [f]
    rw [discTCKernel_apply, tsum_mul_left, hts]
    field_simp
  have htot : Summable (fun m : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, f i j m) :=
    summable_sum fun i _ ↦ summable_sum fun j _ ↦ hf_sum i j
  have hterm : (fun m : ℕ ↦ ∑ i : Fin n, ∑ j : Fin n, f i j m) =
      fun m : ℕ ↦ α ^ m * (∑ i : Fin n, if t i ≤ m then a i else 0) ^ 2 := by
    ext m
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    by_cases hi : t i ≤ m
    · by_cases hj : t j ≤ m
      · simp [hi, hj]
        ring
      · simp [hi, hj]
    · by_cases hj : t j ≤ m
      · simp [hi, hj]
      · simp [hi, hj]
  refine ⟨hterm ▸ htot, ?_⟩
  calc ∑ i : Fin n, ∑ j : Fin n, a i * discTCKernel α (t i) (t j) * a j
      = ∑ i : Fin n, ∑ j : Fin n, (1 - α) * ∑' m : ℕ, f i j m :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hf_tsum i j
    _ = (1 - α) * ∑ i : Fin n, ∑ j : Fin n, ∑' m : ℕ, f i j m := by
        simp_rw [← Finset.mul_sum]
    _ = (1 - α) * ∑ i : Fin n, ∑' m : ℕ, ∑ j : Fin n, f i j m := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact tsum_finset_sum_comm Finset.univ (f i) fun j _ ↦ hf_sum i j
    _ = (1 - α) * ∑' m : ℕ, ∑ i : Fin n, ∑ j : Fin n, f i j m := by
        congr 1
        exact tsum_finset_sum_comm Finset.univ (fun i m ↦ ∑ j : Fin n, f i j m)
          fun i _ ↦ summable_sum fun j _ ↦ hf_sum i j
    _ = (1 - α) * ∑' m : ℕ, α ^ m * (∑ i : Fin n, if t i ≤ m then a i else 0) ^ 2 := by
        rw [hterm]

/-- `discTCKernel α` is a discrete-time Mercer kernel for `0 ≤ α < 1`. -/
theorem isDiscMercerKernel_discTCKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsDiscMercerKernel (discTCKernel α) where
  symm s t := by simp [discTCKernel_apply, max_comm]
  posSemidef n t a := by
    obtain ⟨_, hEq⟩ := discTCKernel_quadForm_eq hα0 hα1 t a
    rw [hEq]
    refine mul_nonneg (sub_nonneg.mpr hα1.le) (tsum_nonneg fun m ↦ ?_)
    exact mul_nonneg (pow_nonneg hα0 m) (sq_nonneg _)

/-- Strict positive definiteness of every finite submatrix `Matrix.submatrix (discTCKernel α) t t`
along any injective node tuple `t : Fin n → ℕ`, for `0 < α < 1`. -/
theorem posDef_submatrix_discTCKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ}
    {t : Fin n → ℕ} (ht : Function.Injective t) :
    (Matrix.submatrix (discTCKernel α) t t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    change discTCKernel α (t j) (t i) = discTCKernel α (t i) (t j)
    rw [discTCKernel_apply, discTCKernel_apply, max_comm]
  · obtain ⟨hs, hEq⟩ := discTCKernel_quadForm_eq hα0.le hα1 t a
    have hrew : (star a ⬝ᵥ ((Matrix.submatrix (discTCKernel α) t t) *ᵥ a)) =
        ∑ i : Fin n, ∑ j : Fin n, a i * discTCKernel α (t i) (t j) * a j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change a i * (discTCKernel α (t i) (t j) * a j) = a i * discTCKernel α (t i) (t j) * a j
      ring
    rw [hrew, hEq]
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ a i ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply ha
      ext i
      by_contra hi
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hEmp] at hmem
      exact Finset.notMem_empty i hmem
    let m : ℕ := (S.image t).min' (hS_ne.image t)
    obtain ⟨k, hkS, hk_eq⟩ := Finset.mem_image.mp ((S.image t).min'_mem (hS_ne.image t))
    have hak : a k ≠ 0 := (Finset.mem_filter.mp hkS).2
    have hterm_eq : (∑ i : Fin n, if t i ≤ m then a i else 0) = a k := by
      rw [Finset.sum_eq_single k]
      · rw [hk_eq, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim]
      · intro i _ hik
        by_cases hai : a i = 0
        · simp [hai]
        · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩
          have hm_le : m ≤ t i := Finset.min'_le _ _ (Finset.mem_image_of_mem t hiS)
          have hne : t i ≠ m := fun heq ↦ hik (ht (heq.trans hk_eq.symm))
          have hnot : ¬ (t i ≤ m) := not_le_of_gt (lt_of_le_of_ne hm_le hne.symm)
          simp [hnot]
      · intro hk_mem
        exact (hk_mem (Finset.mem_univ k)).elim
    have hle_tsum : α ^ m * a k ^ 2 ≤
        ∑' r : ℕ, α ^ r * (∑ i : Fin n, if t i ≤ r then a i else 0) ^ 2 := by
      have hsingle : α ^ m * (∑ i : Fin n, if t i ≤ m then a i else 0) ^ 2 ≤
          ∑' r : ℕ, α ^ r * (∑ i : Fin n, if t i ≤ r then a i else 0) ^ 2 :=
        hs.le_tsum m fun r _ ↦ mul_nonneg (pow_nonneg hα0.le r) (sq_nonneg _)
      rwa [hterm_eq] at hsingle
    have hpos_term : 0 < α ^ m * a k ^ 2 := mul_pos (pow_pos hα0 m) (sq_pos_of_ne_zero hak)
    exact mul_pos (sub_pos.mpr hα1) (lt_of_lt_of_le hpos_term hle_tsum)

/-- Any complete RKHS with discrete Tuned/Correlated kernel `discTCKernel α` (`0 < α < 1`) is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_of_isRKHSWithKernel_discTCKernel {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hH : IsRKHSWithKernel H (discTCKernel α)) :
    ¬ FiniteDimensional ℝ H :=
  not_finiteDimensional_of_submatrix_posDef hH fun _ ↦
    ⟨Fin.val, posDef_submatrix_discTCKernel hα0 hα1 Fin.val_injective⟩

/-- The canonical RKHS `DiscMercerRKHS` of `discTCKernel α` (`0 < α < 1`) is infinite-dimensional
over `ℝ`. -/
theorem not_finiteDimensional_discMercerRKHS_discTCKernel {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ¬ FiniteDimensional ℝ (DiscMercerRKHS (isDiscMercerKernel_discTCKernel hα0.le hα1)) := by
  let hkM := isDiscMercerKernel_discTCKernel hα0.le hα1
  let : RKHS ℝ (DiscMercerRKHS hkM) ℕ ℝ := hkM.matrixPosSemidef.rkhs
  exact not_finiteDimensional_of_isRKHSWithKernel_discTCKernel hα0 hα1
    (isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef)

/-- `discTCKernel α` is a discrete-time integrable Mercer kernel for `0 ≤ α < 1`. -/
theorem isDiscIntegrableKernel_discTCKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsDiscIntegrableKernel (discTCKernel α) := by
  rw [isDiscIntegrableKernel_iff]
  refine ⟨isDiscMercerKernel_discTCKernel hα0 hα1, ?_⟩
  let r : ℝ := Real.sqrt α
  have hr0 : 0 ≤ r := Real.sqrt_nonneg α
  have hr1 : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hα0 hα1
  have hr_sum : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ r ^ p.1 * r ^ p.2) :=
    hr_sum.mul_of_nonneg hr_sum (fun n ↦ pow_nonneg hr0 n) (fun n ↦ pow_nonneg hr0 n)
  refine Summable.of_nonneg_of_le (fun p ↦ pow_nonneg hα0 (max p.1 p.2)) (fun p ↦ ?_) hprod_sum
  change α ^ max p.1 p.2 ≤ r ^ p.1 * r ^ p.2
  have hsq : α = r ^ 2 := (Real.sq_sqrt hα0).symm
  rw [hsq, ← pow_mul, ← pow_add]
  refine pow_le_pow_of_le_one hr0 hr1.le ?_
  omega

/-- `discTCKernel α` is a discrete-time stable Mercer kernel for `0 ≤ α < 1`. -/
theorem isDiscStableKernel_discTCKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsDiscStableKernel (discTCKernel α) :=
  (isDiscIntegrableKernel_discTCKernel hα0 hα1).isDiscStableKernel

/-- Continuity of the discrete-time LTI convolution functional $\mathrm{L}_\tau^u$ on any
complete RKHS with kernel `discTCKernel α` (`0 ≤ α < 1`). -/
theorem continuous_discConvApply_discTCKernel {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]
    (hH : IsRKHSWithKernel H (discTCKernel α)) (u : lp (fun _ : ℤ ↦ ℝ) ⊤) (τ : ℤ) :
    Continuous (fun g : H ↦ discConvApply u τ g) := by
  have hk_int := isDiscIntegrableKernel_discTCKernel hα0 hα1
  have hk_stab := hk_int.isDiscStableKernel
  let r : ℝ := Real.sqrt α
  have hr0 : 0 ≤ r := Real.sqrt_nonneg α
  have hr1 : r < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hα0 hα1
  have hgeom : Summable (fun s : ℕ ↦ r ^ s) := summable_geometric_of_lt_one hr0 hr1
  let C : ℝ := ‖u‖ * (1 - r)⁻¹
  let L : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g ↦ discConvApply u τ g
      map_add' := fun g₁ g₂ ↦ by
        have hs₁ :=
          summable_mul_shift_of_summable u τ (hk_stab.summable_of_isRKHSWithKernel hH g₁)
        have hs₂ :=
          summable_mul_shift_of_summable u τ (hk_stab.summable_of_isRKHSWithKernel hH g₂)
        simp only [discConvApply_def, RKHS.coe_add, Pi.add_apply, add_mul, hs₁.tsum_add hs₂]
      map_smul' := fun c g ↦ by
        simp only [discConvApply_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          RingHom.id_apply, tsum_mul_left] }
    C fun g ↦ by
      have hg_sum := hk_stab.summable_of_isRKHSWithKernel hH g
      have hm_sum := summable_mul_shift_of_summable u τ hg_sum
      have hterm_bd : ∀ s : ℕ, |g s * u (τ - (s : ℤ))| ≤ (‖u‖ * ‖g‖) * r ^ s := fun s ↦ by
        have hgs := hH.abs_apply_le g s
        rw [discTCKernel_apply, max_self] at hgs
        have hsqrt : Real.sqrt (α ^ s) = r ^ s := by
          rw [show α = r ^ 2 from (Real.sq_sqrt hα0).symm, ← pow_mul, mul_comm 2 s, pow_mul,
            Real.sqrt_sq (pow_nonneg hr0 s)]
        rw [hsqrt] at hgs
        have hu := lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) u (τ - (s : ℤ))
        rw [Real.norm_eq_abs] at hu
        rw [abs_mul]
        calc |g s| * |u (τ - (s : ℤ))|
            ≤ (r ^ s * ‖g‖) * ‖u‖ := mul_le_mul hgs hu (abs_nonneg _) (by positivity)
          _ = (‖u‖ * ‖g‖) * r ^ s := by ring
      rw [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, discConvApply_def]
      calc |∑' s : ℕ, g s * u (τ - (s : ℤ))|
          ≤ ∑' s : ℕ, |g s * u (τ - (s : ℤ))| := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hm_sum.norm
        _ ≤ ∑' s : ℕ, (‖u‖ * ‖g‖) * r ^ s :=
            hm_sum.abs.tsum_le_tsum hterm_bd (hgeom.mul_left _)
        _ = (‖u‖ * ‖g‖) * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
        _ = C * ‖g‖ := by dsimp [C]; ring
  exact L.continuous

/-! ### Continuous-time Tuned/Correlated (TC) kernel -/

/-- Continuous-time Tuned/Correlated (TC) kernel
$\mathbb{k}_{\mathrm{TC}}(s, t) = e^{-\beta \max(s, t)}$ on $\mathbb{R}_+ \times \mathbb{R}_+$
for decay rate $\beta > 0$ (`sec_01_Introduction.tex`). -/
noncomputable def contTCKernel (β : ℝ) (s t : TimeCont) : ℝ :=
  Real.exp (-β * max s.1 t.1)

theorem contTCKernel_def (β : ℝ) (s t : TimeCont) :
    contTCKernel β s t = Real.exp (-β * max s.1 t.1) := by rfl

@[simp]
theorem contTCKernel_apply (β : ℝ) (s t : TimeCont) :
    contTCKernel β s t = Real.exp (-β * max s.1 t.1) := by rfl

private theorem integrableOn_sum_of_mem {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {A : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IntegrableOn (g i) A μ) :
    IntegrableOn (fun r : ℝ ↦ ∑ i ∈ s, g i r) A μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa only [Finset.sum_empty] using integrableOn_zero
  | insert a s ha ih =>
      have hsum : (fun r : ℝ ↦ ∑ i ∈ insert a s, g i r) = fun r : ℝ ↦ g a r + ∑ i ∈ s, g i r := by
        ext r; exact Finset.sum_insert ha
      rw [hsum]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem setIntegral_sum_of_mem {ι : Type*} (s : Finset ι) {μ : Measure ℝ}
    {A : Set ℝ} {g : ι → ℝ → ℝ} (hg : ∀ i ∈ s, IntegrableOn (g i) A μ) :
    (∑ i ∈ s, ∫ r in A, g i r ∂μ) = ∫ r in A, ∑ i ∈ s, g i r ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have ha_int : IntegrableOn (g a) A μ := hg a (Finset.mem_insert_self a s)
      have hs_int : IntegrableOn (fun r : ℝ ↦ ∑ i ∈ s, g i r) A μ :=
        integrableOn_sum_of_mem s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have hsum : (fun r : ℝ ↦ ∑ i ∈ insert a s, g i r) = fun r : ℝ ↦ g a r + ∑ i ∈ s, g i r := by
        ext r; exact Finset.sum_insert ha
      rw [Finset.sum_insert ha, hsum, integral_add ha_int hs_int,
        ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private theorem integrableOn_ite_le_exp {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    IntegrableOn (fun r : ℝ ↦ if c ≤ r then β * Real.exp (-β * r) else 0) (Set.Ioi 0) volume := by
  have hexp : IntegrableOn (fun r : ℝ ↦ β * Real.exp (-β * r)) (Set.Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hβ) 0).const_mul β
  have hmeas : Measurable (fun r : ℝ ↦ if c ≤ r then β * Real.exp (-β * r) else 0) :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_const.mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)))
      measurable_const
  refine hexp.mono' hmeas.aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs]
  split_ifs
  · rw [abs_of_nonneg (mul_nonneg hβ.le (Real.exp_pos _).le)]
  · rw [abs_zero]
    exact mul_nonneg hβ.le (Real.exp_pos _).le

private theorem setIntegral_ite_le_exp {β : ℝ} (hβ : 0 < β) {c : ℝ} (hc : 0 ≤ c) :
    ∫ r in Set.Ioi (0 : ℝ), (if c ≤ r then β * Real.exp (-β * r) else 0) = Real.exp (-β * c) := by
  have hae : (fun r : ℝ ↦ if c ≤ r then β * Real.exp (-β * r) else 0)
      =ᵐ[volume.restrict (Set.Ioi 0)]
      (Set.Ioi c).indicator (fun r : ℝ ↦ β * Real.exp (-β * r)) := by
    have hdiff : {r : ℝ | (if c ≤ r then β * Real.exp (-β * r) else 0) ≠
        (Set.Ioi c).indicator (fun r : ℝ ↦ β * Real.exp (-β * r)) r} ⊆ {c} := by
      intro r hr
      by_cases hrc : r = c
      · exact hrc
      · exfalso
        apply hr
        rcases lt_or_gt_of_ne hrc with hlt | hgt
        · have hnot1 : ¬ (c ≤ r) := not_le_of_gt hlt
          have hnot2 : r ∉ Set.Ioi c := not_lt_of_ge hlt.le
          simp [hnot1, hnot2]
        · have h1 : c ≤ r := hgt.le
          have h2 : r ∈ Set.Ioi c := hgt
          simp [h1, h2]
    have hzero : volume.restrict (Set.Ioi (0 : ℝ)) {c} = 0 :=
      nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le (Set.Ioi 0) {c}).trans_eq (measure_singleton c))
    rw [EventuallyEq, ae_iff]
    exact measure_mono_null hdiff hzero
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hc), integral_const_mul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hβ) c]
  field_simp

private theorem contTCKernel_quadForm_eq {β : ℝ} (hβ : 0 < β) {n : ℕ}
    (t : Fin n → TimeCont) (a : Fin n → ℝ) :
    IntegrableOn
        (fun r : ℝ ↦ β * Real.exp (-β * r) * (∑ i : Fin n, if (t i).1 ≤ r then a i else 0) ^ 2)
        (Set.Ioi 0) volume ∧
      ∑ i : Fin n, ∑ j : Fin n, a i * contTCKernel β (t i) (t j) * a j =
        ∫ r in Set.Ioi (0 : ℝ),
          β * Real.exp (-β * r) * (∑ i : Fin n, if (t i).1 ≤ r then a i else 0) ^ 2 := by
  let f : Fin n → Fin n → ℝ → ℝ := fun i j r ↦
    a i * a j * (if max (t i).1 (t j).1 ≤ r then β * Real.exp (-β * r) else 0)
  have hf_int : ∀ i j : Fin n, IntegrableOn (f i j) (Set.Ioi 0) volume := fun i j ↦
    (integrableOn_ite_le_exp hβ (max (t i).1 (t j).1)).const_mul (a i * a j)
  have hf_val : ∀ i j : Fin n,
      a i * contTCKernel β (t i) (t j) * a j = ∫ r in Set.Ioi (0 : ℝ), f i j r := fun i j ↦ by
    have hmax0 : 0 ≤ max (t i).1 (t j).1 := le_trans (t i).2 (le_max_left _ _)
    dsimp [f]
    rw [contTCKernel_apply, integral_const_mul, setIntegral_ite_le_exp hβ hmax0]
    ring
  have hsum_int :
      IntegrableOn (fun r : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, f i j r) (Set.Ioi 0) volume :=
    integrableOn_sum_of_mem Finset.univ fun i _ ↦
      integrableOn_sum_of_mem Finset.univ fun j _ ↦ hf_int i j
  have hterm : (fun r : ℝ ↦ ∑ i : Fin n, ∑ j : Fin n, f i j r) =
      fun r : ℝ ↦ β * Real.exp (-β * r) * (∑ i : Fin n, if (t i).1 ≤ r then a i else 0) ^ 2 := by
    ext r
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [f]
    by_cases hi : (t i).1 ≤ r
    · by_cases hj : (t j).1 ≤ r
      · simp [hi, hj]
        ring
      · simp [hi, hj]
    · by_cases hj : (t j).1 ≤ r
      · simp [hi, hj]
      · simp [hi, hj]
  refine ⟨hterm ▸ hsum_int, ?_⟩
  calc ∑ i : Fin n, ∑ j : Fin n, a i * contTCKernel β (t i) (t j) * a j
      = ∑ i : Fin n, ∑ j : Fin n, ∫ r in Set.Ioi (0 : ℝ), f i j r :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hf_val i j
    _ = ∑ i : Fin n, ∫ r in Set.Ioi (0 : ℝ), ∑ j : Fin n, f i j r := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact setIntegral_sum_of_mem Finset.univ fun j _ ↦ hf_int i j
    _ = ∫ r in Set.Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n, f i j r :=
        setIntegral_sum_of_mem Finset.univ fun i _ ↦
          integrableOn_sum_of_mem Finset.univ fun j _ ↦ hf_int i j
    _ = ∫ r in Set.Ioi (0 : ℝ),
          β * Real.exp (-β * r) * (∑ i : Fin n, if (t i).1 ≤ r then a i else 0) ^ 2 := by
        rw [hterm]

/-- `contTCKernel β` is a continuous-time Mercer kernel for `0 < β`. -/
theorem isContMercerKernel_contTCKernel {β : ℝ} (hβ : 0 < β) :
    IsContMercerKernel (contTCKernel β) where
  symm s t := by simp [contTCKernel_apply, max_comm]
  continuous := by
    refine Real.continuous_exp.comp (continuous_const.mul ?_)
    exact (continuous_subtype_val.comp continuous_fst).max
      (continuous_subtype_val.comp continuous_snd)
  posSemidef n t a := by
    obtain ⟨_, hEq⟩ := contTCKernel_quadForm_eq hβ t a
    rw [hEq]
    refine integral_nonneg fun r ↦ ?_
    exact mul_nonneg (mul_nonneg hβ.le (Real.exp_pos _).le) (sq_nonneg _)

/-- Strict positive definiteness of every finite submatrix `Matrix.submatrix (contTCKernel β) t t`
along any injective node tuple `t : Fin n → TimeCont`, for `0 < β`. -/
theorem posDef_submatrix_contTCKernel {β : ℝ} (hβ : 0 < β) {n : ℕ} {t : Fin n → TimeCont}
    (ht : Function.Injective t) :
    (Matrix.submatrix (contTCKernel β) t t).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    change contTCKernel β (t j) (t i) = contTCKernel β (t i) (t j)
    rw [contTCKernel_apply, contTCKernel_apply, max_comm]
  · obtain ⟨hint, hEq⟩ := contTCKernel_quadForm_eq hβ t a
    have hrew : (star a ⬝ᵥ ((Matrix.submatrix (contTCKernel β) t t) *ᵥ a)) =
        ∑ i : Fin n, ∑ j : Fin n, a i * contTCKernel β (t i) (t j) * a j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change a i * (contTCKernel β (t i) (t j) * a j) = a i * contTCKernel β (t i) (t j) * a j
      ring
    rw [hrew, hEq]
    let S : Finset (Fin n) := Finset.univ.filter (fun i ↦ a i ≠ 0)
    have hS_ne : S.Nonempty := by
      by_contra hEmp
      rw [Finset.not_nonempty_iff_eq_empty] at hEmp
      apply ha
      ext i
      by_contra hi
      have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hEmp] at hmem
      exact Finset.notMem_empty i hmem
    let u : ℝ := (S.image fun i ↦ (t i).1).min' (hS_ne.image _)
    obtain ⟨k, hkS, hk_eq⟩ :=
      Finset.mem_image.mp ((S.image fun i ↦ (t i).1).min'_mem (hS_ne.image _))
    have hak : a k ≠ 0 := (Finset.mem_filter.mp hkS).2
    have hu0 : 0 ≤ u := by
      change 0 ≤ (S.image fun i ↦ (t i).1).min' (hS_ne.image _)
      rw [← hk_eq]
      exact (t k).2
    let S' : Finset (Fin n) := S.erase k
    let v : ℝ :=
      if hS' : S'.Nonempty then (S'.image fun i ↦ (t i).1).min' (hS'.image _) else u + 1
    have huv : u < v := by
      dsimp [v]
      split_ifs with hS'
      · obtain ⟨j, hjS', hj_eq⟩ :=
          Finset.mem_image.mp ((S'.image fun i ↦ (t i).1).min'_mem (hS'.image _))
        have hjS : j ∈ S := Finset.mem_of_mem_erase hjS'
        have hjk : j ≠ k := (Finset.mem_erase.mp hjS').1
        have hu_le : u ≤ (t j).1 := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hjS)
        have hne : (t j).1 ≠ u := fun hval ↦ hjk (ht (Subtype.ext (hval.trans hk_eq.symm)))
        rw [← hj_eq]
        exact lt_of_le_of_ne hu_le hne.symm
      · linarith
    have hI_sub : Set.Ioo u v ⊆ Set.Ioi 0 := fun r hr ↦ lt_of_le_of_lt hu0 hr.1
    let φ : ℝ → ℝ := fun r ↦
      β * Real.exp (-β * r) * (∑ i : Fin n, if (t i).1 ≤ r then a i else 0) ^ 2
    have hφ_on : ∀ r ∈ Set.Ioo u v, φ r = β * Real.exp (-β * r) * a k ^ 2 := by
      intro r hr
      dsimp [φ]
      congr 2
      rw [Finset.sum_eq_single k]
      · have htk : (t k).1 ≤ r := by
          have hkr : u ≤ r := hr.1.le
          have hu_eq : (t k).1 = u := hk_eq
          linarith
        rw [ite_eq_left_iff.mpr fun h ↦ (h htk).elim]
      · intro i _ hik
        by_cases hai : a i = 0
        · simp [hai]
        · have hiS' : i ∈ S' :=
            Finset.mem_erase.mpr ⟨hik, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩⟩
          have hne' : S'.Nonempty := ⟨i, hiS'⟩
          have hv_eq : v = (S'.image fun j ↦ (t j).1).min' (hne'.image _) := by
            dsimp [v]
            split_ifs
            rfl
          have hv_le : v ≤ (t i).1 := by
            rw [hv_eq]
            exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hiS')
          have hnot : ¬ ((t i).1 ≤ r) := not_le_of_gt (lt_of_lt_of_le hr.2 hv_le)
          simp [hnot]
      · intro hk_mem
        exact (hk_mem (Finset.mem_univ k)).elim
    let c : ℝ := β * Real.exp (-β * v) * a k ^ 2
    have hc_pos : 0 < c := mul_pos (mul_pos hβ (Real.exp_pos _)) (sq_pos_of_ne_zero hak)
    have hI_int : IntegrableOn φ (Set.Ioo u v) volume := hint.mono_set hI_sub
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ c) (Set.Ioo u v) volume :=
      integrableOn_const (hs := Real.volume_Ioo.symm ▸ ENNReal.ofReal_lt_top.ne)
    have hmono : ∀ r ∈ Set.Ioo u v, c ≤ φ r := fun r hr ↦ by
      rw [hφ_on r hr]
      dsimp [c]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hβ.le) (sq_nonneg _)
      exact Real.exp_le_exp.mpr (by nlinarith [hr.2])
    have hc_int_pos : 0 < ∫ _ in Set.Ioo u v, c := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_pos.mpr huv).le, smul_eq_mul]
      exact mul_pos (sub_pos.mpr huv) hc_pos
    have hle_I : ∫ _ in Set.Ioo u v, c ≤ ∫ r in Set.Ioo u v, φ r :=
      setIntegral_mono_on hconst_int hI_int measurableSet_Ioo hmono
    have hle_tot : ∫ r in Set.Ioo u v, φ r ≤ ∫ r in Set.Ioi 0, φ r :=
      setIntegral_mono_set hint (Filter.Eventually.of_forall fun r ↦
        mul_nonneg (mul_nonneg hβ.le (Real.exp_pos _).le) (sq_nonneg _)) hI_sub.eventuallySubset
    exact lt_of_lt_of_le (lt_of_lt_of_le hc_int_pos hle_I) hle_tot

/-- Any complete RKHS with continuous Tuned/Correlated kernel `contTCKernel β` (`0 < β`) is
infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_of_isRKHSWithKernel_contTCKernel {β : ℝ} (hβ : 0 < β)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H (contTCKernel β)) :
    ¬ FiniteDimensional ℝ H :=
  not_finiteDimensional_of_submatrix_posDef hH fun n ↦
    ⟨fun m : Fin n ↦ ⟨(m : ℝ), Nat.cast_nonneg m⟩,
      posDef_submatrix_contTCKernel hβ fun _ _ hij ↦
        Fin.ext (Nat.cast_injective (congrArg Subtype.val hij))⟩

/-- The canonical RKHS `ContMercerRKHS` of `contTCKernel β` (`0 < β`) is infinite-dimensional
over `ℝ`. -/
theorem not_finiteDimensional_contMercerRKHS_contTCKernel {β : ℝ} (hβ : 0 < β) :
    ¬ FiniteDimensional ℝ (ContMercerRKHS (isContMercerKernel_contTCKernel hβ)) := by
  let hkM := isContMercerKernel_contTCKernel hβ
  let : RKHS ℝ (ContMercerRKHS hkM) TimeCont ℝ := hkM.matrixPosSemidef.rkhs
  exact not_finiteDimensional_of_isRKHSWithKernel_contTCKernel hβ
    (isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef)

private theorem integrable_halfExp_timeCont {β : ℝ} (hβ : 0 < β) :
    Integrable (fun s : TimeCont ↦ Real.exp (-(β / 2) * s.1)) timeContMeasure := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ Real.exp (-(β / 2) * x)) (Set.Ioi 0) volume :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  exact (integrable_timeCont_iff (fun x : ℝ ↦ Real.exp (-(β / 2) * x))).mpr
    (hIoi.congr_set_ae Ioi_ae_eq_Ici.symm)

/-- `contTCKernel β` is a continuous-time integrable Mercer kernel for `0 < β`. -/
theorem isContIntegrableKernel_contTCKernel {β : ℝ} (hβ : 0 < β) :
    IsContIntegrableKernel (contTCKernel β) := by
  rw [isContIntegrableKernel_iff]
  have hkM := isContMercerKernel_contTCKernel hβ
  refine ⟨hkM, ?_⟩
  have hf := integrable_halfExp_timeCont hβ
  have hprod : Integrable (fun p : TimeCont × TimeCont ↦
      Real.exp (-(β / 2) * p.1.1) * Real.exp (-(β / 2) * p.2.1))
      (timeContMeasure.prod timeContMeasure) := hf.mul_prod hf
  refine hprod.mono' hkM.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  rw [Function.uncurry_apply_pair, contTCKernel_apply, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hle : p.1.1 + p.2.1 ≤ 2 * max p.1.1 p.2.1 := by
    nlinarith [le_max_left p.1.1 p.2.1, le_max_right p.1.1 p.2.1]
  nlinarith

/-- `contTCKernel β` is a continuous-time stable Mercer kernel for `0 < β`. -/
theorem isContStableKernel_contTCKernel {β : ℝ} (hβ : 0 < β) :
    IsContStableKernel (contTCKernel β) :=
  (isContIntegrableKernel_contTCKernel hβ).isContStableKernel

/-- Continuity of the continuous-time LTI convolution functional $\mathrm{L}_\tau^u$ on any
complete RKHS with kernel `contTCKernel β` (`0 < β`). -/
theorem continuous_contConvApply_contTCKernel {β : ℝ} (hβ : 0 < β)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H TimeCont ℝ] (hH : IsRKHSWithKernel H (contTCKernel β))
    (u : Lp ℝ ⊤ (volume : Measure ℝ)) (τ : ℝ) :
    Continuous (fun g : H ↦ contConvApply u τ g) := by
  have hk_int := isContIntegrableKernel_contTCKernel hβ
  have hk_stab := hk_int.isContStableKernel
  have hexp_int := integrable_halfExp_timeCont hβ
  let M : ℝ := ∫ s : TimeCont, Real.exp (-(β / 2) * s.1) ∂timeContMeasure
  let C : ℝ := ‖u‖ * M
  let L : H →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun g ↦ contConvApply u τ g
      map_add' := fun g₁ g₂ ↦ by
        have h1 := integrable_mul_shift_of_integrable u τ
          (hk_stab.integrable_of_isRKHSWithKernel hH g₁)
        have h2 := integrable_mul_shift_of_integrable u τ
          (hk_stab.integrable_of_isRKHSWithKernel hH g₂)
        simp only [contConvApply_def, RKHS.coe_add, Pi.add_apply, add_mul, integral_add h1 h2]
      map_smul' := fun c g ↦ by
        simp only [contConvApply_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc,
          RingHom.id_apply, integral_const_mul] }
    C fun g ↦ by
      have hg_int := hk_stab.integrable_of_isRKHSWithKernel hH g
      have hm_int := integrable_mul_shift_of_integrable u τ hg_int
      have hbound : ∀ᵐ s : TimeCont ∂timeContMeasure,
          ‖g s * u (τ - s.1)‖ ≤ (‖u‖ * ‖g‖) * Real.exp (-(β / 2) * s.1) := by
        filter_upwards [ae_abs_lp_top_sub_le u τ] with s hs
        have hgs := hH.abs_apply_le g s
        rw [contTCKernel_apply, max_self] at hgs
        have hsqrt : Real.sqrt (Real.exp (-β * s.1)) = Real.exp (-(β / 2) * s.1) := by
          refine (Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _)).mpr ?_
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hsqrt] at hgs
        rw [Real.norm_eq_abs, abs_mul]
        calc |g s| * |u (τ - s.1)|
            ≤ (Real.exp (-(β / 2) * s.1) * ‖g‖) * ‖u‖ :=
              mul_le_mul hgs hs (abs_nonneg _) (by positivity)
          _ = (‖u‖ * ‖g‖) * Real.exp (-(β / 2) * s.1) := by ring
      rw [LinearMap.coe_mk, AddHom.coe_mk, contConvApply_def]
      calc ‖∫ s : TimeCont, g s * u (τ - s.1) ∂timeContMeasure‖
          ≤ ∫ s : TimeCont, ‖g s * u (τ - s.1)‖ ∂timeContMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ s : TimeCont, (‖u‖ * ‖g‖) * Real.exp (-(β / 2) * s.1) ∂timeContMeasure :=
            integral_mono_ae hm_int.norm (hexp_int.const_mul _) hbound
        _ = (‖u‖ * ‖g‖) * M := integral_const_mul _ _
        _ = C * ‖g‖ := by dsimp [C]; ring
  exact L.continuous

/-! ### Nonzero bounded unit-step input signals -/

/-- Discrete-time unit-step input signal $u_k = \mathbf{1}_{k \ge 0}$ in
$\ell^\infty(\mathbb{Z})$. -/
noncomputable def tcUnitStepDisc : lp (fun _ : ℤ ↦ ℝ) ⊤ :=
  ⟨fun k : ℤ ↦ if 0 ≤ k then 1 else 0, memℓp_infty ⟨1, by
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs]
    split_ifs <;> norm_num⟩⟩

@[simp]
theorem tcUnitStepDisc_apply (k : ℤ) :
    tcUnitStepDisc k = if 0 ≤ k then 1 else 0 := by rfl

theorem tcUnitStepDisc_ne_zero : tcUnitStepDisc ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : lp (fun _ : ℤ ↦ ℝ) ⊤ ↦ f 0) h
  simp at h0

/-- Measurable underlying function of the continuous-time unit-step signal
$\mathbf{1}_{[0, \infty)}$. -/
noncomputable def tcUnitStepContFun (x : ℝ) : ℝ := if 0 ≤ x then 1 else 0

theorem tcUnitStepContFun_memLp : MemLp tcUnitStepContFun ⊤ (volume : Measure ℝ) := by
  have hm : Measurable tcUnitStepContFun :=
    Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
  exact memLp_top_of_bound hm.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]
      dsimp [tcUnitStepContFun]
      split_ifs <;> norm_num)

/-- Continuous-time unit-step input signal $u = \mathbf{1}_{[0, \infty)} \in
L^\infty(\mathbb{R})$. -/
noncomputable def tcUnitStepCont : Lp ℝ ⊤ (volume : Measure ℝ) :=
  tcUnitStepContFun_memLp.toLp tcUnitStepContFun

theorem tcUnitStepCont_ne_zero : tcUnitStepCont ≠ 0 := by
  intro h
  have hae : (tcUnitStepCont : ℝ → ℝ) =ᵐ[volume] tcUnitStepContFun :=
    tcUnitStepContFun_memLp.coeFn_toLp
  have hae0 : (tcUnitStepCont : ℝ → ℝ) =ᵐ[volume] (0 : ℝ → ℝ) := by
    rw [h]
    exact Lp.coeFn_zero ℝ ⊤ (volume : Measure ℝ)
  have hfun : tcUnitStepContFun =ᵐ[volume] (0 : ℝ → ℝ) := hae.symm.trans hae0
  have hint0 : ∫ x in Set.Ioo (0 : ℝ) 1, tcUnitStepContFun x = 0 := by
    rw [setIntegral_congr_ae measurableSet_Ioo (hfun.mono fun _ hx _ ↦ hx)]
    simp
  have hint1 : ∫ x in Set.Ioo (0 : ℝ) 1, tcUnitStepContFun x = 1 := by
    have hcongr : Set.EqOn tcUnitStepContFun (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
      intro x hx
      dsimp [tcUnitStepContFun]
      simp [hx.1.le]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const, Measure.real_def,
      Real.volume_Ioo]
    norm_num
  linarith

/-! ### Joint non-vacuity theorems on infinite-dimensional TC kernels -/

/-- **Discrete-Time Joint Non-Vacuity**: for every decay parameter $\alpha \in (0, 1)$, the
Tuned/Correlated kernel `discTCKernel α` yields an infinite-dimensional integrable/stable Mercer
RKHS `H` satisfying Moore--Aronszajn uniqueness, BIBO stability, the representer theorem, and
interval kernel summation simultaneously on nonzero inputs `u ≠ 0`, `y ≠ 0`, `lam = 1 > 0`,
`nD = 2`, with a nonzero unique global minimizer `gStar ≠ 0`. -/
theorem exists_infiniteDim_discTC_kri_solution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    let hkM := isDiscMercerKernel_discTCKernel hα0.le hα1
    let H := DiscMercerRKHS hkM
    let : RKHS ℝ H ℕ ℝ := hkM.matrixPosSemidef.rkhs
    let u := tcUnitStepDisc
    let t : Fin 2 → ℤ := ![0, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1
    ¬ FiniteDimensional ℝ H ∧
      IsDiscIntegrableKernel (discTCKernel α) ∧
      IsDiscStableKernel (discTCKernel α) ∧
      ((∃ S : Submodule ℝ (ℕ → ℝ), Nonempty (FunctionSpaceRKHSStructure (discTCKernel α) S)) ∧
        ∀ (S₁ S₂ : Submodule ℝ (ℕ → ℝ))
          (st₁ : FunctionSpaceRKHSStructure (discTCKernel α) S₁)
          (st₂ : FunctionSpaceRKHSStructure (discTCKernel α) S₂),
          S₁ = S₂ ∧ ∀ (f g : ℕ → ℝ) (hf₁ : f ∈ S₁) (hg₁ : g ∈ S₁)
            (hf₂ : f ∈ S₂) (hg₂ : g ∈ S₂),
            st₁.core.inner ⟨f, hf₁⟩ ⟨g, hg₁⟩ = st₂.core.inner ⟨f, hf₂⟩ ⟨g, hg₂⟩) ∧
      IsRKHSWithKernel H (discTCKernel α) ∧
      (∀ g : H, Memℓp (g : ℕ → ℝ) 1 ∧ Summable (g : ℕ → ℝ)) ∧
      u ≠ 0 ∧ y ≠ 0 ∧ 0 < lam ∧
      (discOutputKernelMatrix (discTCKernel α) u t).PosSemidef ∧
      StrongConvexOn Set.univ (2 * lam) (discIdentObjective u t y lam : H → ℝ) ∧
      (∃ gStar : H,
        gStar ≠ 0 ∧
        ⇑gStar = discRepresenterFun (discTCKernel α) u t y lam ∧
        (∀ g : H, discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) ∧
        (∀ g : H, discIdentObjective u t y lam g ≤ discIdentObjective u t y lam gStar →
          g = gStar)) ∧
      (∃! h : H,
        (∀ s : ℕ, h s = ∑' r : discInterval (0 : ℕ∞) ⊤, discTCKernel α s r.1) ∧
          ‖h‖ ^ 2 =
            ∑' p : (discInterval (0 : ℕ∞) ⊤ ×ˢ discInterval (0 : ℕ∞) ⊤ : Set (ℕ × ℕ)),
              discTCKernel α p.1.1 p.1.2 ∧
          ∀ g : H, ∑' r : discInterval (0 : ℕ∞) ⊤, g r.1 = ⟪h, g⟫_ℝ) := by
  intro hkM H _ u t y lam
  have hH : IsRKHSWithKernel H (discTCKernel α) :=
    isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef
  have hk_int := isDiscIntegrableKernel_discTCKernel hα0.le hα1
  have hk_stab := hk_int.isDiscStableKernel
  have hmem_l1 := (isDiscStableKernel_iff_discMercerRKHS_subset_l1 hkM).mpr hk_stab
  have hsum_l1 := (isDiscStableKernel_iff_discMercerRKHS_summable hkM).mpr hk_stab
  have hL : ∀ i : Fin 2, Continuous (fun g : H ↦ discConvApply u (t i) g) := fun i ↦
    continuous_discConvApply_discTCKernel hα0.le hα1 hH u (t i)
  have hO := discOutputKernelMatrix_posSemidef hk_stab hH u t hL
  have hSC := strongConvexOn_discIdentObjective hk_stab hH u t y lam hL
  obtain ⟨gStar, hgStar_eq, hgStar_min, hgStar_uniq⟩ :=
    discRepresenter_thm hk_stab hH u t y one_pos hL
  have hgStar_ne : gStar ≠ 0 := by
    intro hzero
    let h0 : H := RKHS.kerFun H 0 1
    have hL0 : 0 < discConvApply u (t 0) h0 := by
      have htsum : discConvApply u (t 0) h0 = 1 := by
        rw [discConvApply_def]
        have hsingle : ∀ s : ℕ, s ≠ 0 → h0 s * u (t 0 - (s : ℤ)) = 0 := fun s hs ↦ by
          have ht0 : t 0 = 0 := rfl
          rw [ht0, tcUnitStepDisc_apply, ite_eq_right_iff.mpr (fun h ↦ by omega), mul_zero]
        rw [tsum_eq_single 0 hsingle]
        have h00 : h0 0 = 1 := by
          change (RKHS.kerFun H 0 1) 0 = 1
          rw [hH.kerFun_one_apply 0 0, discTCKernel_apply, max_self, pow_zero]
        have hu0 : u (t 0 - ((0 : ℕ) : ℤ)) = 1 := by
          have ht0 : t 0 = 0 := rfl
          rw [Nat.cast_zero, ht0, sub_zero, tcUnitStepDisc_apply,
            ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
        rw [h00, hu0, mul_one]
      linarith
    have hL1 : 0 ≤ discConvApply u (t 1) h0 := by
      rw [discConvApply_def]
      refine tsum_nonneg fun s ↦ mul_nonneg ?_ ?_
      · change 0 ≤ (RKHS.kerFun H 0 1) s
        rw [hH.kerFun_one_apply 0 s, discTCKernel_apply]
        exact pow_nonneg hα0.le _
      · rw [tcUnitStepDisc_apply]
        split_ifs <;> norm_num
    let B : ℝ := ∑ i : Fin 2, y i * discConvApply u (t i) h0
    let A : ℝ := (∑ i : Fin 2, (discConvApply u (t i) h0) ^ 2) + lam * ‖h0‖ ^ 2
    have hB_pos : 0 < B := by
      dsimp [B]
      rw [Fin.sum_univ_two]
      have hy0 : y 0 = 1 := rfl
      have hy1 : y 1 = 1 := rfl
      rw [hy0, hy1]
      linarith
    have hA_nonneg : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg zero_le_one (sq_nonneg _))
    let eps : ℝ := B / (A + 1)
    have heps_pos : 0 < eps := div_pos hB_pos (by linarith)
    have hlin_conv : ∀ i : Fin 2,
        discConvApply u (t i) (eps • h0 : H) = eps * discConvApply u (t i) h0 := fun i ↦ by
      have hclm := (discConvRKHSCLM hk_stab hH u (t i) (hL i)).map_smul eps h0
      simpa only [discConvRKHSCLM_apply, smul_eq_mul] using hclm
    have hJ0 : discIdentObjective u t y lam (0 : H) = ∑ i : Fin 2, (y i) ^ 2 := by
      have hconv0 : ∀ i : Fin 2, discConvApply u (t i) (0 : ℕ → ℝ) = 0 := fun i ↦ by
        have hclm := (discConvRKHSCLM hk_stab hH u (t i) (hL i)).map_zero
        simpa only [discConvRKHSCLM_apply, RKHS.coe_zero] using hclm
      simp [discIdentObjective_apply, hconv0]
    have hJeps : discIdentObjective u t y lam (eps • h0 : H) =
        (∑ i : Fin 2, (y i) ^ 2) - 2 * eps * B + eps ^ 2 * A := by
      rw [discIdentObjective_apply]
      have hsum_sq : (∑ i : Fin 2, (discConvApply u (t i) (eps • h0 : H) - y i) ^ 2) =
          (∑ i : Fin 2, (y i) ^ 2) - 2 * eps * B +
            eps ^ 2 * ∑ i : Fin 2, (discConvApply u (t i) h0) ^ 2 := by
        dsimp [B]
        simp only [Fin.sum_univ_two, hlin_conv]
        ring
      rw [hsum_sq, norm_smul, Real.norm_of_nonneg heps_pos.le, mul_pow]
      dsimp [A]
      ring
    have hlt :
        discIdentObjective u t y lam (eps • h0 : H) < discIdentObjective u t y lam (0 : H) := by
      rw [hJeps, hJ0]
      have hBA : eps * A < B := by
        dsimp [eps]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have hle := hgStar_min (eps • h0)
    rw [hzero] at hle
    change
      discIdentObjective u t y lam (0 : H) ≤ discIdentObjective u t y lam (eps • h0 : H) at hle
    linarith
  have hy_ne : y ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have hy0 : y 0 = 1 := rfl
    simp [hy0] at h0
  refine ⟨not_finiteDimensional_discMercerRKHS_discTCKernel hα0 hα1, hk_int, hk_stab,
    existsUnique_functionSpaceRKHS hkM.matrixPosSemidef, hH,
    fun g ↦ ⟨hmem_l1 g, hsum_l1 g⟩,
    tcUnitStepDisc_ne_zero, hy_ne, one_pos, hO, hSC,
    ⟨gStar, hgStar_ne, hgStar_eq, hgStar_min, hgStar_uniq⟩,
    existsUnique_mem_rkhs_sum_kernel_interval hH hk_int (0 : ℕ∞) ⊤⟩

/-- Concrete discrete-time joint non-vacuity check at decay parameter $\alpha = 1/2$. -/
theorem exists_infiniteDim_discTC_half_kri_solution :
    let α : ℝ := 1 / 2
    let hkM := isDiscMercerKernel_discTCKernel (by norm_num : (0 : ℝ) ≤ α) (by norm_num : α < 1)
    let H := DiscMercerRKHS hkM
    let : RKHS ℝ H ℕ ℝ := hkM.matrixPosSemidef.rkhs
    let u := tcUnitStepDisc
    let t : Fin 2 → ℤ := ![0, 1]
    let y : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1
    ¬ FiniteDimensional ℝ H ∧
      IsDiscIntegrableKernel (discTCKernel α) ∧
      (∃ gStar : H,
        gStar ≠ 0 ∧
        ⇑gStar = discRepresenterFun (discTCKernel α) u t y lam ∧
        (∀ g : H, discIdentObjective u t y lam gStar ≤ discIdentObjective u t y lam g) ∧
        (∀ g : H, discIdentObjective u t y lam g ≤ discIdentObjective u t y lam gStar →
          g = gStar)) := by
  obtain ⟨hinf, hint, _, _, _, _, _, _, _, _, _, hrep, _⟩ :=
    exists_infiniteDim_discTC_kri_solution (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨hinf, hint, hrep⟩

/-- **Continuous-Time Joint Non-Vacuity**: for every decay rate $\beta > 0$, the Tuned/Correlated
kernel `contTCKernel β` yields an infinite-dimensional integrable/stable Mercer RKHS `H`
satisfying Moore--Aronszajn uniqueness, BIBO stability, the representer theorem, kernel interval
integration, and double-integral inner-product identities simultaneously on nonzero inputs `u ≠ 0`,
`y ≠ 0`, `lam = 1 > 0`, `nD = 2`, with a nonzero unique global minimizer `gStar ≠ 0`. -/
theorem exists_infiniteDim_contTC_kri_solution {β : ℝ} (hβ : 0 < β) :
    let hkM := isContMercerKernel_contTCKernel hβ
    let H := ContMercerRKHS hkM
    let : RKHS ℝ H TimeCont ℝ := hkM.matrixPosSemidef.rkhs
    let u := tcUnitStepCont
    let t : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1
    ¬ FiniteDimensional ℝ H ∧
      IsContIntegrableKernel (contTCKernel β) ∧
      IsContStableKernel (contTCKernel β) ∧
      ((∃ S : Submodule ℝ (TimeCont → ℝ),
          Nonempty (FunctionSpaceRKHSStructure (contTCKernel β) S)) ∧
        ∀ (S₁ S₂ : Submodule ℝ (TimeCont → ℝ))
          (st₁ : FunctionSpaceRKHSStructure (contTCKernel β) S₁)
          (st₂ : FunctionSpaceRKHSStructure (contTCKernel β) S₂),
          S₁ = S₂ ∧ ∀ (f g : TimeCont → ℝ) (hf₁ : f ∈ S₁) (hg₁ : g ∈ S₁)
            (hf₂ : f ∈ S₂) (hg₂ : g ∈ S₂),
            st₁.core.inner ⟨f, hf₁⟩ ⟨g, hg₁⟩ = st₂.core.inner ⟨f, hf₂⟩ ⟨g, hg₂⟩) ∧
      IsRKHSWithKernel H (contTCKernel β) ∧
      (∀ g : H, Integrable (g : TimeCont → ℝ) timeContMeasure ∧
        MemLp (g : TimeCont → ℝ) 1 timeContMeasure) ∧
      u ≠ 0 ∧ y ≠ 0 ∧ 0 < lam ∧
      (contOutputKernelMatrix (contTCKernel β) u t).PosSemidef ∧
      StrongConvexOn Set.univ (2 * lam) (contIdentObjective u t y lam : H → ℝ) ∧
      (∃ gStar : H,
        gStar ≠ 0 ∧
        ⇑gStar = contRepresenterFun (contTCKernel β) u t y lam ∧
        (∀ g : H, contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) ∧
        (∀ g : H, contIdentObjective u t y lam g ≤ contIdentObjective u t y lam gStar →
          g = gStar)) ∧
      (∃! h : H,
        (∀ s : TimeCont, h s = ∫ r in contInterval (0 : EReal) (1 : EReal),
          contTCKernel β s r ∂timeContMeasure) ∧
          ‖h‖ ^ 2 =
            ∫ s in contInterval (0 : EReal) (1 : EReal),
              ∫ r in contInterval (0 : EReal) (1 : EReal),
                contTCKernel β s r ∂timeContMeasure ∂timeContMeasure ∧
          ∀ g : H, ∫ r in contInterval (0 : EReal) (1 : EReal), g r ∂timeContMeasure =
            ⟪h, g⟫_ℝ) ∧
      (⟪contKernelIntervalVec H (0 : EReal) (1 : EReal),
          contKernelIntervalVec H (1 : EReal) ⊤⟫_ℝ =
        ∫ s in contInterval (0 : EReal) (1 : EReal),
          ∫ r in contInterval (1 : EReal) ⊤,
            contTCKernel β s r ∂timeContMeasure ∂timeContMeasure) := by
  intro hkM H _ u t y lam
  have hH : IsRKHSWithKernel H (contTCKernel β) :=
    isRKHSWithKernel_mercerRKHS hkM.matrixPosSemidef
  have hk_int := isContIntegrableKernel_contTCKernel hβ
  have hk_stab := hk_int.isContStableKernel
  have hint_l1 := (isContStableKernel_iff_contMercerRKHS_subset_l1 hkM).mpr hk_stab
  have hmem_l1 := (isContStableKernel_iff_contMercerRKHS_memLp_one hkM).mpr hk_stab
  have hL : ∀ i : Fin 2, Continuous (fun g : H ↦ contConvApply u (t i) g) := fun i ↦
    continuous_contConvApply_contTCKernel hβ hH u (t i)
  have hO := contOutputKernelMatrix_posSemidef hk_stab hH u t hL
  have hSC := strongConvexOn_contIdentObjective hk_stab hH u t y lam hL
  obtain ⟨gStar, hgStar_eq, hgStar_min, hgStar_uniq⟩ :=
    contRepresenter_thm hk_stab hH u t y one_pos hL
  have hgStar_ne : gStar ≠ 0 := by
    intro hzero
    let h0 : H := RKHS.kerFun H ⟨0, le_rfl⟩ 1
    have h0_apply : ∀ s : TimeCont, h0 s = Real.exp (-β * s.1) := fun s ↦ by
      change (RKHS.kerFun H ⟨0, le_rfl⟩ 1) s = _
      rw [hH.kerFun_one_apply ⟨0, le_rfl⟩ s, contTCKernel_apply, max_eq_right s.2]
    have h0_int : Integrable (fun s : TimeCont ↦ h0 s * tcUnitStepContFun (t 0 - s.1))
        timeContMeasure := by
      have hg_int := hk_stab.integrable_of_isRKHSWithKernel hH h0
      have hm : Measurable (fun s : TimeCont ↦ tcUnitStepContFun (t 0 - s.1)) :=
        (Measurable.ite (measurableSet_le measurable_const measurable_id)
          measurable_const measurable_const).comp (measurable_const.sub measurable_subtype_coe)
      have hm_bdd : ∀ s : TimeCont, ‖tcUnitStepContFun (t 0 - s.1)‖ ≤ 1 := fun s ↦ by
        rw [Real.norm_eq_abs]
        dsimp [tcUnitStepContFun]
        split_ifs <;> norm_num
      exact hg_int.mul_bdd hm.aestronglyMeasurable (Filter.Eventually.of_forall hm_bdd)
    have hL0 : 0 < contConvApply u (t 0) h0 := by
      rw [show u = tcUnitStepContFun_memLp.toLp tcUnitStepContFun from rfl,
        contConvApply_toLp tcUnitStepContFun_memLp]
      let J : Set TimeCont := Set.Ioo (⟨0, le_rfl⟩ : TimeCont) ⟨1, zero_le_one⟩
      have hJ_sub : J = (Subtype.val : TimeCont → ℝ) ⁻¹' Set.Ioo 0 1 := by
        ext s; rfl
      have hJ_meas : MeasurableSet J :=
        hJ_sub ▸ measurableSet_Ioo.preimage measurable_subtype_coe
      have hJ_vol : timeContMeasure J = ENNReal.ofReal 1 := by
        rw [hJ_sub, ← Measure.map_apply measurable_subtype_coe measurableSet_Ioo,
          map_coe_timeContMeasure, Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Ioo 0 1) ↦ hx.1.le), Real.volume_Ioo]
        norm_num
      have hc_int : IntegrableOn (fun _ : TimeCont ↦ Real.exp (-β)) J timeContMeasure :=
        integrableOn_const (hs := hJ_vol.symm ▸ ENNReal.ofReal_lt_top.ne)
      have hc_pos : 0 < ∫ _ in J, Real.exp (-β) ∂timeContMeasure := by
        rw [setIntegral_const, Measure.real_def, hJ_vol, ENNReal.toReal_ofReal zero_le_one,
          smul_eq_mul, one_mul]
        exact Real.exp_pos _
      have hmono : ∀ s ∈ J, Real.exp (-β) ≤ h0 s * tcUnitStepContFun (t 0 - s.1) := fun s hs ↦ by
        have ht0 : t 0 = 1 := rfl
        have hs1 : s.1 ≤ 1 := hs.2.le
        have hstep : tcUnitStepContFun (t 0 - s.1) = 1 := by
          dsimp [tcUnitStepContFun]
          rw [ht0, ite_eq_left_iff.mpr (fun h ↦ (h (sub_nonneg.mpr hs1)).elim)]
        rw [hstep, mul_one, h0_apply s]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hle_J : ∫ _ in J, Real.exp (-β) ∂timeContMeasure ≤
          ∫ s in J, h0 s * tcUnitStepContFun (t 0 - s.1) ∂timeContMeasure :=
        setIntegral_mono_on hc_int h0_int.integrableOn hJ_meas hmono
      have hle_tot : ∫ s in J, h0 s * tcUnitStepContFun (t 0 - s.1) ∂timeContMeasure ≤
          ∫ s : TimeCont, h0 s * tcUnitStepContFun (t 0 - s.1) ∂timeContMeasure :=
        setIntegral_le_integral h0_int (Filter.Eventually.of_forall fun s ↦ by
          refine mul_nonneg ?_ ?_
          · rw [h0_apply s]; exact (Real.exp_pos _).le
          · dsimp [tcUnitStepContFun]; split_ifs <;> norm_num)
      exact lt_of_lt_of_le (lt_of_lt_of_le hc_pos hle_J) hle_tot
    have hL1 : 0 ≤ contConvApply u (t 1) h0 := by
      rw [show u = tcUnitStepContFun_memLp.toLp tcUnitStepContFun from rfl,
        contConvApply_toLp tcUnitStepContFun_memLp]
      refine integral_nonneg fun s ↦ mul_nonneg ?_ ?_
      · rw [h0_apply s]; exact (Real.exp_pos _).le
      · dsimp [tcUnitStepContFun]; split_ifs <;> norm_num
    let B : ℝ := ∑ i : Fin 2, y i * contConvApply u (t i) h0
    let A : ℝ := (∑ i : Fin 2, (contConvApply u (t i) h0) ^ 2) + lam * ‖h0‖ ^ 2
    have hB_pos : 0 < B := by
      dsimp [B]
      rw [Fin.sum_univ_two]
      have hy0 : y 0 = 1 := rfl
      have hy1 : y 1 = 1 := rfl
      rw [hy0, hy1]
      linarith
    have hA_nonneg : 0 ≤ A := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (mul_nonneg zero_le_one (sq_nonneg _))
    let eps : ℝ := B / (A + 1)
    have heps_pos : 0 < eps := div_pos hB_pos (by linarith)
    have hlin_conv : ∀ i : Fin 2,
        contConvApply u (t i) (eps • h0 : H) = eps * contConvApply u (t i) h0 := fun i ↦ by
      have hclm := (contConvRKHSCLM hk_stab hH u (t i) (hL i)).map_smul eps h0
      simpa only [contConvRKHSCLM_apply, smul_eq_mul] using hclm
    have hJ0 : contIdentObjective u t y lam (0 : H) = ∑ i : Fin 2, (y i) ^ 2 := by
      have hconv0 : ∀ i : Fin 2, contConvApply u (t i) (0 : TimeCont → ℝ) = 0 := fun i ↦ by
        have hclm := (contConvRKHSCLM hk_stab hH u (t i) (hL i)).map_zero
        simpa only [contConvRKHSCLM_apply, RKHS.coe_zero] using hclm
      simp [contIdentObjective_apply, hconv0]
    have hJeps : contIdentObjective u t y lam (eps • h0 : H) =
        (∑ i : Fin 2, (y i) ^ 2) - 2 * eps * B + eps ^ 2 * A := by
      rw [contIdentObjective_apply]
      have hsum_sq : (∑ i : Fin 2, (contConvApply u (t i) (eps • h0 : H) - y i) ^ 2) =
          (∑ i : Fin 2, (y i) ^ 2) - 2 * eps * B +
            eps ^ 2 * ∑ i : Fin 2, (contConvApply u (t i) h0) ^ 2 := by
        dsimp [B]
        simp only [Fin.sum_univ_two, hlin_conv]
        ring
      rw [hsum_sq, norm_smul, Real.norm_of_nonneg heps_pos.le, mul_pow]
      dsimp [A]
      ring
    have hlt :
        contIdentObjective u t y lam (eps • h0 : H) < contIdentObjective u t y lam (0 : H) := by
      rw [hJeps, hJ0]
      have hBA : eps * A < B := by
        dsimp [eps]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have hle := hgStar_min (eps • h0)
    rw [hzero] at hle
    change
      contIdentObjective u t y lam (0 : H) ≤ contIdentObjective u t y lam (eps • h0 : H) at hle
    linarith
  have hy_ne : y ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    have hy0 : y 0 = 1 := rfl
    simp [hy0] at h0
  have hcor5 := (inner_contKernelIntervalVec_eq_integrals hH hk_int
    (0 : EReal) (1 : EReal) (1 : EReal) ⊤).2.1
  refine ⟨not_finiteDimensional_contMercerRKHS_contTCKernel hβ, hk_int, hk_stab,
    existsUnique_functionSpaceRKHS hkM.matrixPosSemidef, hH,
    fun g ↦ ⟨hint_l1 g, hmem_l1 g⟩,
    tcUnitStepCont_ne_zero, hy_ne, one_pos, hO, hSC,
    ⟨gStar, hgStar_ne, hgStar_eq, hgStar_min, hgStar_uniq⟩,
    existsUnique_mem_rkhs_int_kernel_interval hH hk_int (0 : EReal) (1 : EReal),
    hcor5⟩

/-- Concrete continuous-time joint non-vacuity check at decay rate $\beta = 1$. -/
theorem exists_infiniteDim_contTC_one_kri_solution :
    let β : ℝ := 1
    let hkM := isContMercerKernel_contTCKernel (by norm_num : (0 : ℝ) < β)
    let H := ContMercerRKHS hkM
    let : RKHS ℝ H TimeCont ℝ := hkM.matrixPosSemidef.rkhs
    let u := tcUnitStepCont
    let t : Fin 2 → ℝ := ![1, 2]
    let y : Fin 2 → ℝ := ![1, 1]
    let lam : ℝ := 1
    ¬ FiniteDimensional ℝ H ∧
      IsContIntegrableKernel (contTCKernel β) ∧
      (∃ gStar : H,
        gStar ≠ 0 ∧
        ⇑gStar = contRepresenterFun (contTCKernel β) u t y lam ∧
        (∀ g : H, contIdentObjective u t y lam gStar ≤ contIdentObjective u t y lam g) ∧
        (∀ g : H, contIdentObjective u t y lam g ≤ contIdentObjective u t y lam gStar →
          g = gStar)) := by
  obtain ⟨hinf, hint, _, _, _, _, _, _, _, _, _, hrep, _, _⟩ :=
    exists_infiniteDim_contTC_kri_solution (by norm_num : (0 : ℝ) < 1)
  exact ⟨hinf, hint, hrep⟩

end Papers.arxiv_2204_08092
