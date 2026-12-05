module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, Nguyen Dat Thuc, Ajith
   Gunaratne, "Analysis and simulation of a variational stabilization for the Helmholtz equation
   with noisy Cauchy data", arXiv:2206.11323 (v2), https://arxiv.org/abs/2206.11323, DOI:
   https://doi.org/10.1007/s10543-023-00978-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11323.IterativeDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2206_11323.IterativeModes
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Unconditional Existence of the Iterative Linearization Sequence (`arXiv:2206.11323v2`, Section 4)

This module constructs the full iterative linearization sequence `\eqref{iterative}`
(`IsIterativeSequence`) unconditionally for every `k, γ : ℝ` and every `u0ε : H01Unit` via
recursive Duhamel Fourier-sine modal synthesis.

## Main results

* `exists_iterativeSequence`: for all `k, γ : ℝ` and `u0ε : H01Unit`, there exist trajectories
  `(seqU, seqUx, seqUxx)` satisfying `IsIterativeSequence k γ u0ε seqU seqUx seqUxx`.

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* Section 4, iterative linearization scheme `\eqref{iterative}` (`L796--804`) and non-vacuity of
  Theorem 7 (`L808--814`): `exists_iterativeSequence`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_11323

open MeasureTheory Set Filter TopologicalSpace
open scoped RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private lemma proj01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : proj01 x = ⟨x, hx⟩ :=
  Set.projIcc_of_mem zero_le_one hx

private lemma proj01_val_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : (proj01 x).1 = x :=
  congrArg Subtype.val (proj01_of_mem hx)

private lemma hasDerivAt_mul_const (c t : ℝ) : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
  simpa using (hasDerivAt_id t).const_mul c

/-! ### Elementary `Lp(0, 1)`, Orthonormal, and Cauchy Helpers -/

private lemma memLp_unitInterval_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : Continuous f) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 (by simp)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  have hIcc : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.MemLp.of_bound
      (hf.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
      (ae_restrict_of_forall_mem measurableSet_Icc hC)
  rwa [Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma norm_toLp_le_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    {C : ℝ} (hC0 : 0 ≤ C)
    (hbound : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_toLp]
  have hle : eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal C := by
    refine (eLpNorm_le_of_ae_bound hf.aestronglyMeasurable hbound).trans_eq ?_
    simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq (ENNReal.toReal_ofReal hC0)

private lemma integral_norm_lp_le_norm {E : Type*} [NormedAddCommGroup E]
    (g : Lp E 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in Set.Ioo (0 : ℝ) 1, ‖(g : ℝ → E) x‖ ≤ ‖g‖ := by
  have hvol1 : (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) Set.univ = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  have he1 : ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) 1, ‖(g : ℝ → E) x‖) ≤
      eLpNorm (g : ℝ → E) 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp g).integrable one_le_two),
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
    simpa [hvol1] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (one_le_two : (1 : ENNReal) ≤ 2) (Lp.aestronglyMeasurable g)
  have hto := ENNReal.toReal_mono (Lp.memLp g).eLpNorm_ne_top he1
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _), ← Lp.norm_def] at hto

private lemma coeFn_finset_sum_lp {ι E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ((∑ i ∈ s, f i : Lp E 2 μ) : ℝ → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : ℝ → E) x := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero E 2 μ
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2]

private lemma norm_toLp_smul_const_le {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (v : H1UnitDual)
    (hfv : MeasureTheory.MemLp (fun x ↦ f x • v) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖hfv.toLp (fun x ↦ f x • v)‖ ≤ ‖v‖ * ‖hf.toLp f‖ := by
  let sv : ℝ →L[ℝ] H1UnitDual := ContinuousLinearMap.toSpanSingleton ℝ v
  have heq : hfv.toLp (fun x ↦ f x • v) =
      sv.compLpL 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) (hf.toLp f) := by
    apply Lp.ext
    filter_upwards [hfv.coeFn_toLp, sv.coeFn_compLpL (hf.toLp f), hf.coeFn_toLp]
      with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  rw [heq]
  calc
    ‖sv.compLpL 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) (hf.toLp f)‖
        ≤ ‖sv.compLpL 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))‖ * ‖hf.toLp f‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖sv‖ * ‖hf.toLp f‖ := mul_le_mul_of_nonneg_right sv.norm_compLpL_le (norm_nonneg _)
    _ ≤ ‖v‖ * ‖hf.toLp f‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact ContinuousLinearMap.opNorm_le_bound sv (norm_nonneg v) fun c ↦ by
          simp [sv, norm_smul, mul_comm]

private lemma norm_sum_smul_sq_of_orthonormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {e : ℕ → H} (he : Orthonormal ℝ e) (s : Finset ℕ) (α : ℕ → ℝ) :
    ‖∑ j ∈ s, α j • e j‖ ^ 2 = ∑ j ∈ s, (α j) ^ 2 := by
  have horth := orthonormal_iff_ite.mp he
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, conj_trivial, horth i i, sq]
    simp
  · intro j _ hji
    rw [inner_smul_left, inner_smul_right, conj_trivial, horth i j]
    simp [hji.symm]
  · intro hi'; exact absurd hi hi'

private lemma cauchySeq_of_norm_sub_lt {X : Type*} [SeminormedAddCommGroup X]
    {f : ℕ → X} (hf : ∀ ε > 0, ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m → ‖f m - f n‖ < ε) :
    CauchySeq f := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := hf ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rcases le_total n m with hnm | hmn
  · rw [dist_eq_norm]; exact hN n m hn hnm
  · rw [dist_comm, dist_eq_norm]; exact hN m n hm hmn

private lemma summable_tail_bound {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha : Summable a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → n ≤ m → ∑ j ∈ Finset.Ico n m, a j < ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨N, fun n m hn hnm ↦ ?_⟩
  have hsum : ∑ j ∈ Finset.Ico n m, a j =
      (∑ j ∈ Finset.range m, a j) - ∑ j ∈ Finset.range n, a j := by
    rw [← Finset.sum_range_add_sum_Ico a hnm, add_sub_cancel_left]
  have hnn : 0 ≤ ∑ j ∈ Finset.Ico n m, a j := Finset.sum_nonneg fun j _ ↦ ha_nn j
  have hdist := hN m (hn.trans hnm) n hn
  rw [Real.dist_eq, ← hsum, abs_of_nonneg hnn] at hdist
  exact hdist

private lemma cauchySeq_of_sq_norm_sub_le {X : Type*} [SeminormedAddCommGroup X]
    {f : ℕ → X} {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha : Summable a)
    (hle : ∀ N M, N ≤ M → ‖f M - f N‖ ^ 2 ≤ ∑ j ∈ Finset.Ico N M, a j) :
    CauchySeq f := by
  refine cauchySeq_of_norm_sub_lt fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := summable_tail_bound ha_nn ha (sq_pos_of_pos hε)
  refine ⟨N₁, fun n m hn hnm ↦ ?_⟩
  have hsq : ‖f m - f n‖ ^ 2 < ε ^ 2 := (hle n m hnm).trans_lt (hN₁ n m hn hnm)
  nlinarith [norm_nonneg (f m - f n), hε]

/-! ### Spectral Partial Sums in `C([0, 1]; H¹₀)`, `C([0, 1]; L²)`, and `L²(0, 1; (H¹)')` -/

private lemma norm_sum_dirichletSineH01_sq (s : Finset ℕ) (α : ℕ → ℝ) :
    ‖∑ j ∈ s, α j • dirichletSineH01 j‖ ^ 2 =
      ∑ j ∈ s, (1 + dirichletEigenvalue j) * (α j) ^ 2 := by
  rw [norm_h01Unit_sq_eq, map_sum, map_sum]
  simp_rw [map_smul, h01ValL_dirichletSineH01, h01GradL_dirichletSineH01, smul_smul]
  rw [norm_sum_smul_sq_of_orthonormal orthonormal_dirichletSineL2,
    norm_sum_smul_sq_of_orthonormal orthonormal_dirichletCosineL2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, Real.sq_sqrt (dirichletEigenvalue_pos j).le]
  ring

private def partialSumIterU (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ) :
    C(Set.Icc (0 : ℝ) 1, H01Unit) :=
  ⟨fun x ↦ ∑ j ∈ Finset.range N, iterModeVal k γ u0ε q j x.1 • dirichletSineH01 j,
    by have := continuous_iterModeVal k γ u0ε q; fun_prop⟩

private def partialSumIterUx (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ) :
    C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) :=
  ⟨fun x ↦ ∑ j ∈ Finset.range N, iterModeDeriv k γ u0ε q j x.1 • dirichletSineL2 j,
    by have := continuous_iterModeDeriv k γ u0ε q; fun_prop⟩

private lemma cauchySeq_partialSumIterU (k γ : ℝ) (u0ε : H01Unit) (q : ℕ) :
    CauchySeq (partialSumIterU k γ u0ε q) := by
  let C : ℝ := iterModeScale k γ q
  have hC_nn : 0 ≤ C := zero_le_one.trans (one_le_iterModeScale k γ q)
  have ha : Summable fun j : ℕ ↦
      C ^ 2 * ((1 + dirichletEigenvalue j) * (iterCoeff0 u0ε j) ^ 2) := by
    have hbase : Summable fun j : ℕ ↦
        (1 + dirichletEigenvalue j) * (iterCoeff0 u0ε j) ^ 2 := by
      simpa [add_mul] using
        (summable_iterCoeff0_sq u0ε).add (summable_eigenvalue_mul_iterCoeff0_sq u0ε)
    exact hbase.mul_left (C ^ 2)
  have hnn : ∀ j : ℕ, 0 ≤ C ^ 2 * ((1 + dirichletEigenvalue j) * (iterCoeff0 u0ε j) ^ 2) :=
    fun j ↦ mul_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith [(dirichletEigenvalue_pos j).le]) (sq_nonneg _))
  refine cauchySeq_of_sq_norm_sub_le hnn ha fun N M hNM ↦ ?_
  have htail : ‖partialSumIterU k γ u0ε q M - partialSumIterU k γ u0ε q N‖ ≤
      Real.sqrt (∑ j ∈ Finset.Ico N M,
        C ^ 2 * ((1 + dirichletEigenvalue j) * (iterCoeff0 u0ε j) ^ 2)) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
    have hdiff : (partialSumIterU k γ u0ε q M - partialSumIterU k γ u0ε q N) x =
        ∑ j ∈ Finset.Ico N M, iterModeVal k γ u0ε q j x.1 • dirichletSineH01 j := by
      simp only [ContinuousMap.sub_apply, partialSumIterU, ContinuousMap.coe_mk]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hdiff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sum_dirichletSineH01_sq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have habs := abs_iterModeVal_le k γ u0ε q j x.2
    have hsq : (iterModeVal k γ u0ε q j x.1) ^ 2 ≤ C ^ 2 * (iterCoeff0 u0ε j) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, sq_abs] at h
      exact h
    have h1 : 0 ≤ 1 + dirichletEigenvalue j := by linarith [(dirichletEigenvalue_pos j).le]
    nlinarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htail 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ hnn j)] at hsq

private lemma cauchySeq_partialSumIterUx (k γ : ℝ) (u0ε : H01Unit) (q : ℕ) :
    CauchySeq (partialSumIterUx k γ u0ε q) := by
  cases q with
  | zero =>
    have hconst : partialSumIterUx k γ u0ε 0 = fun _ ↦ 0 := by
      ext N x; simp [partialSumIterUx, iterModeDeriv_zero_step]
    rw [hconst]
    exact tendsto_const_nhds.cauchySeq
  | succ q =>
    let C : ℝ := iterModeScale k γ (q + 1)
    have ha : Summable fun j : ℕ ↦
        C ^ 2 * (dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2) :=
      (summable_eigenvalue_mul_iterCoeff0_sq u0ε).mul_left (C ^ 2)
    have hnn : ∀ j : ℕ, 0 ≤ C ^ 2 * (dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2) :=
      fun j ↦ mul_nonneg (sq_nonneg _)
        (mul_nonneg (dirichletEigenvalue_pos j).le (sq_nonneg _))
    refine cauchySeq_of_sq_norm_sub_le hnn ha fun N M hNM ↦ ?_
    have htail : ‖partialSumIterUx k γ u0ε (q + 1) M - partialSumIterUx k γ u0ε (q + 1) N‖ ≤
        Real.sqrt (∑ j ∈ Finset.Ico N M,
          C ^ 2 * (dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2)) := by
      refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
      have hdiff : (partialSumIterUx k γ u0ε (q + 1) M - partialSumIterUx k γ u0ε (q + 1) N) x =
          ∑ j ∈ Finset.Ico N M, iterModeDeriv k γ u0ε (q + 1) j x.1 • dirichletSineL2 j := by
        simp only [ContinuousMap.sub_apply, partialSumIterUx, ContinuousMap.coe_mk]
        rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
      rw [hdiff]
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_sum_smul_sq_of_orthonormal orthonormal_dirichletSineL2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs := abs_iterModeDeriv_le k γ u0ε q j x.2
      have h := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, mul_pow, sq_abs, iterOmega_sq] at h
      linarith
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htail 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ hnn j)] at hsq

private lemma tendsto_partialSumIterU_zero (k γ : ℝ) (u0ε : H01Unit) (q : ℕ) :
    Tendsto (fun N ↦ partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      atTop (𝓝 u0ε) := by
  have hval : Tendsto (fun N ↦
        h01ValL (partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩))
      atTop (𝓝 (h01ValL u0ε)) := by
    have hsum := dirichletSineBasis.hasSum_repr (h01ValL u0ε)
    have hterm : (fun j ↦ (dirichletSineBasis.repr (h01ValL u0ε) j) • dirichletSineBasis j) =
        fun j ↦ iterCoeff0 u0ε j • dirichletSineL2 j := by
      ext j
      rw [dirichletSineBasis_repr_apply, dirichletSineBasis_apply, real_inner_comm, iterCoeff0_eq]
    rw [hterm] at hsum
    refine hsum.tendsto_sum_nat.congr fun N ↦ ?_
    simp only [partialSumIterU, ContinuousMap.coe_mk, iterModeVal_zero, map_sum, map_smul,
      h01ValL_dirichletSineH01]
  have hgrad : Tendsto (fun N ↦
        h01GradL (partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩))
      atTop (𝓝 (h01GradL u0ε)) := by
    have hsum := unitCosineBasis.hasSum_repr (h01GradL u0ε)
    have hzero : unitCosineBasis.repr (h01GradL u0ε) 0 = 0 := by
      have hsq_all := hasSum_unitCosineBasis_repr_sq (h01GradL u0ε)
      have hshift := (hasSum_nat_add_iff' (f := fun n : ℕ ↦
          (unitCosineBasis.repr (h01GradL u0ε) n) ^ 2) 1).mpr hsq_all
      have hgrad_sum : HasSum (fun j : ℕ ↦
          (unitCosineBasis.repr (h01GradL u0ε) (j + 1)) ^ 2) (‖h01GradL u0ε‖ ^ 2) := by
        refine (hasSum_norm_h01Grad_sq u0ε).congr_fun fun j ↦ ?_
        rw [HilbertBasis.repr_apply_apply, unitCosineBasis_apply (j + 1),
          ← dirichletCosineL2_def, real_inner_comm (h01GradL u0ε) (dirichletCosineL2 j),
          inner_h01Grad_dirichletCosineL2, mul_pow,
          Real.sq_sqrt (dirichletEigenvalue_pos j).le]
      have heq := hshift.unique hgrad_sum
      rw [Finset.sum_range_one] at heq
      nlinarith [sq_nonneg (unitCosineBasis.repr (h01GradL u0ε) 0)]
    refine (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Finset.sum_range_succ', hzero, zero_smul, add_zero]
    simp only [partialSumIterU, ContinuousMap.coe_mk, iterModeVal_zero, map_sum, map_smul,
      h01GradL_dirichletSineH01, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HilbertBasis.repr_apply_apply, unitCosineBasis_apply (j + 1),
      ← dirichletCosineL2_def, real_inner_comm, inner_h01Grad_dirichletCosineL2]
    congr 1; rw [iterCoeff0_eq]; ring
  have hsq : Tendsto (fun N ↦
      ‖partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩ - u0ε‖ ^ 2)
      atTop (𝓝 0) := by
    have heq : (fun N ↦
          ‖partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩ - u0ε‖ ^ 2) =
        fun N ↦
          ‖h01ValL (partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩) -
            h01ValL u0ε‖ ^ 2 +
          ‖h01GradL (partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩) -
            h01GradL u0ε‖ ^ 2 := by
      ext N; rw [norm_h01Unit_sq_eq, map_sub, map_sub]
    rw [heq]
    simpa [sub_self] using ((hval.sub_const (h01ValL u0ε)).norm.pow 2).add
      ((hgrad.sub_const (h01GradL u0ε)).norm.pow 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hsq) (ε ^ 2) (sq_pos_of_pos hε)] with N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hN
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (partialSumIterU k γ u0ε q N ⟨0, left_mem_Icc.mpr zero_le_one⟩ - u0ε)]

/-! ### Dual Integration-by-Parts Decomposition and `L²(0, 1; (H¹(0, 1))')` Convergence -/

private lemma contDiff_dirichletCosineFun (j : ℕ) : ContDiff ℝ 1 (dirichletCosineFun j) := by
  have hfun : dirichletCosineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * t) := by
    ext t; exact dirichletCosineFun_def j t
  rw [hfun]; fun_prop

private lemma hasDerivAt_dirichletCosineFun (j : ℕ) (y : ℝ) :
    HasDerivAt (dirichletCosineFun j) (-(iterOmega j * dirichletSineFun j y)) y := by
  have hfun : dirichletCosineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * t) := by
    ext t; exact dirichletCosineFun_def j t
  rw [hfun, iterOmega_eq, dirichletSineFun_def]
  convert ((hasDerivAt_mul_const _ y).cos).const_mul (Real.sqrt 2) using 1
  ring

private lemma integral_h1_value_mul_deriv_eq (u : H1Unit) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value u : ℝ → ℝ) y * deriv φ y =
      φ 1 * h1EvalOne u - φ 0 * h1EvalZero u -
        ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient u : ℝ → ℝ) y * φ y := by
  have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) := ⟨by simp⟩
  have hw : TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
      (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 := by
    simpa using (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (1 : ℝ)
  have hgrad_int : IntegrableOn (TauCeti.W1p.gradient u : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume :=
    (Lp.memLp (TauCeti.W1p.gradient u)).integrable one_le_two
  have hv_cont : ContinuousOn
      (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u (proj01 t)) (Set.Icc 0 1) :=
    ((TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp
      continuous_projIcc).continuousOn
  have hibp := hw.integral_deriv_smul_eq_sub hgrad_int hv_cont
    (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u) zero_le_one hφ
  simp only [smul_eq_mul, projIcc_of_mem zero_le_one (left_mem_Icc.mpr zero_le_one),
    projIcc_of_mem zero_le_one (right_mem_Icc.mpr zero_le_one)] at hibp
  have hL : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value u : ℝ → ℝ) y * deriv φ y =
      ∫ y in (0 : ℝ)..1,
        deriv φ y * TauCeti.W1p.intervalRepresentativeL zero_lt_one u (proj01 y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u] with y hy
    rw [hy, mul_comm]
  have hR : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient u : ℝ → ℝ) y * φ y =
      ∫ y in (0 : ℝ)..1, φ y * (TauCeti.W1p.gradient u : ℝ → ℝ) y :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hL, hibp, hR, h1EvalOne_apply, h1EvalZero_apply]

private lemma l2ToH1Dual_dirichletSineL2 (j : ℕ) :
    l2ToH1Dual (dirichletSineL2 j) =
      (iterOmega j)⁻¹ •
        ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL +
          Real.sqrt 2 • h1EvalZero - (Real.sqrt 2 * (-1 : ℝ) ^ (j + 1)) • h1EvalOne) := by
  have hω_pos : 0 < iterOmega j := iterOmega_pos j
  ext v
  have hibp := integral_h1_value_mul_deriv_eq v (contDiff_dirichletCosineFun j)
  have hφ0 : dirichletCosineFun j 0 = Real.sqrt 2 := by simp [dirichletCosineFun_def]
  have hφ1 : dirichletCosineFun j 1 = Real.sqrt 2 * (-1 : ℝ) ^ (j + 1) := by
    rw [dirichletCosineFun_def, mul_one,
      show (((j : ℝ) + 1) * Real.pi) = (((j + 1 : ℕ) : ℝ) * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_pi]
  have hLHS : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
        deriv (dirichletCosineFun j) y =
      -(iterOmega j * l2ToH1Dual (dirichletSineL2 j) v) := by
    have hd : ∀ y, deriv (dirichletCosineFun j) y = -(iterOmega j * dirichletSineFun j y) :=
      fun y ↦ (hasDerivAt_dirichletCosineFun j y).deriv
    simp_rw [hd]
    have hpull : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
          -(iterOmega j * dirichletSineFun j y) =
        -(iterOmega j) * ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
            dirichletSineFun j y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull]
    have hsin : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y * dirichletSineFun j y =
        l2ToH1Dual (dirichletSineL2 j) v := by
      rw [l2ToH1Dual_apply, real_inner_comm, h1ValL_apply, inner_unitIntervalL2_eq_integral,
        dirichletSineL2_def, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_dirichletSineFun j).coeFn_toLp] with y hy
      rw [hy]
    rw [hsin]; ring
  have hRHS : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.gradient v : ℝ → ℝ) y * dirichletCosineFun j y =
      ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL) v := by
    rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm, h1GradL_apply,
      inner_unitIntervalL2_eq_integral, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dirichletCosineL2 j] with y hy
    rw [hy]
  rw [hLHS, hφ0, hφ1, hRHS] at hibp
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  rw [eq_inv_mul_iff_mul_eq₀ hω_pos.ne']
  linarith

private lemma norm_innerSL_comp_h1GradL_le (g : UnitIntervalL2) :
    ‖(innerSL ℝ g).comp h1GradL‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm g (h1GradL v)).trans ?_
  rw [h1GradL_apply]
  exact mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v) (norm_nonneg g)

private def partialSumIterUxxFun (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ) (x : ℝ) : H1UnitDual :=
  ∑ j ∈ Finset.range N, iterModeSecondDeriv k γ u0ε q j x • l2ToH1Dual (dirichletSineL2 j)

private lemma continuous_partialSumIterUxxFun (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ) :
    Continuous (partialSumIterUxxFun k γ u0ε q N) := by
  have := continuous_iterModeSecondDeriv k γ u0ε q
  unfold partialSumIterUxxFun; fun_prop

private def partialSumIterUxx (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ) :
    Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_unitInterval_of_continuous (continuous_partialSumIterUxxFun k γ u0ε q N)).toLp
    (partialSumIterUxxFun k γ u0ε q N)

private lemma tendsto_iterBdry_tail_lp (k γ : ℝ) (u0ε : H01Unit) (q : ℕ) (σ : ℕ → ℝ)
    (hσ_sq : ∀ j, (σ j) ^ 2 = 1) (hσ_abs : ∀ j, |σ j| = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ N M : ℕ, N₁ ≤ N → N ≤ M →
      ‖(memLp_unitInterval_of_continuous (show Continuous fun x ↦
          ∑ j ∈ Finset.Ico N M,
            σ j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)
        from by have := continuous_iterModeVal k γ u0ε (q + 1); fun_prop)).toLp
        (fun x ↦ ∑ j ∈ Finset.Ico N M,
          σ j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x))‖ < ε := by
  have hsum_main : Summable fun j : ℕ ↦
      (σ j * iterOmega j * iterCoeff0 u0ε j) ^ 2 := by
    refine (summable_eigenvalue_mul_iterCoeff0_sq u0ε).congr fun j ↦ ?_
    rw [mul_pow, mul_pow, hσ_sq, one_mul, iterOmega_sq]
  let remCoeff : ℕ → ℝ := fun j ↦
    Real.sqrt 2 * iterBetaBound k γ * iterModeScale k γ q * |iterCoeff0 u0ε j|
  have hsum_rem : Summable remCoeff :=
    (summable_abs_iterCoeff0 u0ε).mul_left
      (Real.sqrt 2 * iterBetaBound k γ * iterModeScale k γ q)
  have hrem_nn : ∀ j, 0 ≤ remCoeff j := fun j ↦ by
    dsimp [remCoeff]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (iterBetaBound_nonneg k γ))
      (zero_le_one.trans (one_le_iterModeScale k γ q))) (abs_nonneg _)
  obtain ⟨Na, hNa⟩ := summable_tail_bound (fun _ ↦ sq_nonneg _) hsum_main
    (sq_pos_of_pos (half_pos hε))
  obtain ⟨Nb, hNb⟩ := summable_tail_bound hrem_nn hsum_rem (half_pos hε)
  refine ⟨max Na Nb, fun N M hN hNM ↦ ?_⟩
  have hNaN : Na ≤ N := (le_max_left _ _).trans hN
  have hNbN : Nb ≤ N := (le_max_right _ _).trans hN
  let fMain : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Ico N M, (σ j * iterOmega j * iterCoeff0 u0ε j) * dirichletCosineFun j x
  let fRem : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Ico N M,
      σ j * Real.sqrt 2 *
        (iterOmega j * iterModeVal k γ u0ε (q + 1) j x -
          iterOmega j * iterCoeff0 u0ε j * Real.cos (iterOmega j * x))
  have hfMain_c : Continuous fMain := by
    have := fun j ↦ (contDiff_dirichletCosineFun j).continuous; fun_prop
  have hfRem_c : Continuous fRem := by
    have := fun j ↦ continuous_iterModeVal k γ u0ε (q + 1) j
    fun_prop
  have hmMain := memLp_unitInterval_of_continuous hfMain_c
  have hmRem := memLp_unitInterval_of_continuous hfRem_c
  let hmSum := memLp_unitInterval_of_continuous (show Continuous fun x ↦
    ∑ j ∈ Finset.Ico N M,
      σ j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)
    from by have := continuous_iterModeVal k γ u0ε (q + 1); fun_prop)
  have hsplit : hmSum.toLp (fun x ↦ ∑ j ∈ Finset.Ico N M,
        σ j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) =
      hmMain.toLp fMain + hmRem.toLp fRem := by
    apply Lp.ext
    filter_upwards [hmSum.coeFn_toLp, hmMain.coeFn_toLp, hmRem.coeFn_toLp,
      Lp.coeFn_add (hmMain.toLp fMain) (hmRem.toLp fRem)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    simp only [fMain, fRem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcos : dirichletCosineFun j x = Real.sqrt 2 * Real.cos (iterOmega j * x) := by
      rw [dirichletCosineFun_def, iterOmega_eq]
    rw [hcos]
    ring
  have hMain_eq : hmMain.toLp fMain =
      ∑ j ∈ Finset.Ico N M, (σ j * iterOmega j * iterCoeff0 u0ε j) • dirichletCosineL2 j := by
    apply Lp.ext
    have hae_each : ∀ j ∈ Finset.Ico N M,
        (fun x ↦ ((σ j * iterOmega j * iterCoeff0 u0ε j) • dirichletCosineL2 j :
            UnitIntervalL2) x) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ (σ j * iterOmega j * iterCoeff0 u0ε j) * dirichletCosineFun j x := fun j _ ↦ by
      filter_upwards [Lp.coeFn_smul (σ j * iterOmega j * iterCoeff0 u0ε j) (dirichletCosineL2 j),
        coeFn_dirichletCosineL2 j] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hmMain.coeFn_toLp, (ae_ball_iff (Finset.Ico N M).countable_toSet).mpr hae_each,
      coeFn_finset_sum_lp (Finset.Ico N M)
        (fun j ↦ (σ j * iterOmega j * iterCoeff0 u0ε j) • dirichletCosineL2 j)]
      with x h1 hx hsum
    rw [h1, hsum]
    exact (Finset.sum_congr rfl fun j hj ↦ hx j hj).symm
  have hMain_norm : ‖hmMain.toLp fMain‖ < ε / 2 := by
    rw [hMain_eq]
    have hsq := (norm_sum_smul_sq_of_orthonormal orthonormal_dirichletCosineL2
      (Finset.Ico N M) (fun j ↦ σ j * iterOmega j * iterCoeff0 u0ε j)).trans_lt
      (hNa N M hNaN hNM)
    nlinarith [norm_nonneg (∑ j ∈ Finset.Ico N M,
      (σ j * iterOmega j * iterCoeff0 u0ε j) • dirichletCosineL2 j), half_pos hε]
  have hRem_norm : ‖hmRem.toLp fRem‖ < ε / 2 := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖fRem x‖ ≤ ∑ j ∈ Finset.Ico N M, remCoeff j := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hS := abs_iterModeVal_succ_sub_cos_le k γ u0ε q j (Ioo_subset_Icc_self hx)
      rw [abs_mul, abs_mul, hσ_abs, one_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have hmul : Real.sqrt 2 *
            |iterOmega j * iterModeVal k γ u0ε (q + 1) j x -
              iterOmega j * iterCoeff0 u0ε j * Real.cos (iterOmega j * x)| ≤
          Real.sqrt 2 * (iterBetaBound k γ * iterModeScale k γ q * |iterCoeff0 u0ε j|) :=
        mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg 2)
      dsimp [remCoeff]
      exact hmul.trans_eq (by ring)
    exact (norm_toLp_le_of_ae_bound hmRem (Finset.sum_nonneg fun j _ ↦ hrem_nn j)
      hae).trans_lt (hNb N M hNbN hNM)
  rw [hsplit]
  calc
    ‖hmMain.toLp fMain + hmRem.toLp fRem‖
        ≤ ‖hmMain.toLp fMain‖ + ‖hmRem.toLp fRem‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hMain_norm hRem_norm
    _ = ε := add_halves ε

private lemma cauchySeq_partialSumIterUxx (k γ : ℝ) (u0ε : H01Unit) (q : ℕ) :
    CauchySeq (partialSumIterUxx k γ u0ε q) := by
  refine cauchySeq_of_norm_sub_lt fun ε hε ↦ ?_
  let B : ℝ := iterBetaBound k γ
  let Cq : ℝ := iterModeScale k γ q
  let Cq1 : ℝ := iterModeScale k γ (q + 1)
  have hsum_beta : Summable fun j : ℕ ↦ (B * Cq) ^ 2 * (iterCoeff0 u0ε j) ^ 2 :=
    (summable_iterCoeff0_sq u0ε).mul_left ((B * Cq) ^ 2)
  have hsum_grad : Summable fun j : ℕ ↦
      Cq1 ^ 2 * (dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2) :=
    (summable_eigenvalue_mul_iterCoeff0_sq u0ε).mul_left (Cq1 ^ 2)
  obtain ⟨Nbeta, hNbeta⟩ := summable_tail_bound
    (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hsum_beta
    (sq_pos_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 4)))
  obtain ⟨Ngrad, hNgrad⟩ := summable_tail_bound
    (fun j ↦ mul_nonneg (sq_nonneg _) (mul_nonneg (dirichletEigenvalue_pos j).le (sq_nonneg _)))
    hsum_grad (sq_pos_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 4)))
  let σ0 : ℕ → ℝ := fun _ ↦ -1
  let σ1 : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ (j + 1)
  have hσ0_sq : ∀ j, (σ0 j) ^ 2 = 1 := fun _ ↦ by simp [σ0]
  have hσ0_abs : ∀ j, |σ0 j| = 1 := fun _ ↦ by simp [σ0]
  have hσ1_sq : ∀ j, (σ1 j) ^ 2 = 1 := fun j ↦ by
    dsimp [σ1]; rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]; simp
  have hσ1_abs : ∀ j, |σ1 j| = 1 := fun j ↦ by simp [σ1]
  have hpos0 : 0 < ε / (4 * (‖h1EvalZero‖ + 1)) := by positivity
  have hpos1 : 0 < ε / (4 * (‖h1EvalOne‖ + 1)) := by positivity
  obtain ⟨N0b, hN0b⟩ := tendsto_iterBdry_tail_lp k γ u0ε q σ0 hσ0_sq hσ0_abs hpos0
  obtain ⟨N1b, hN1b⟩ := tendsto_iterBdry_tail_lp k γ u0ε q σ1 hσ1_sq hσ1_abs hpos1
  refine ⟨max Nbeta (max Ngrad (max N0b N1b)), fun N M hN hNM ↦ ?_⟩
  have hNbeta_le : Nbeta ≤ N := (le_max_left _ _).trans hN
  have hNgrad_le : Ngrad ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN0b_le : N0b ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN1b_le : N1b ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  let fBeta : ℝ → H1UnitDual := fun x ↦ ∑ j ∈ Finset.Ico N M,
    (iterBeta k γ j * iterModeVal k γ u0ε q j x) • l2ToH1Dual (dirichletSineL2 j)
  let fGrad : ℝ → H1UnitDual := fun x ↦ ∑ j ∈ Finset.Ico N M,
    (-(iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) •
      ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL)
  let s0 : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Ico N M,
    σ0 j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)
  let s1 : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Ico N M,
    σ1 j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)
  have hfBeta_c : Continuous fBeta := by
    have := continuous_iterModeVal k γ u0ε q; dsimp [fBeta]; fun_prop
  have hfGrad_c : Continuous fGrad := by
    have := continuous_iterModeVal k γ u0ε (q + 1); dsimp [fGrad]; fun_prop
  have hs0_c : Continuous s0 := by
    have := continuous_iterModeVal k γ u0ε (q + 1); dsimp [s0]; fun_prop
  have hs1_c : Continuous s1 := by
    have := continuous_iterModeVal k γ u0ε (q + 1); dsimp [s1]; fun_prop
  have hmBeta := memLp_unitInterval_of_continuous hfBeta_c
  have hmGrad := memLp_unitInterval_of_continuous hfGrad_c
  have hms0 := memLp_unitInterval_of_continuous hs0_c
  have hms1 := memLp_unitInterval_of_continuous hs1_c
  have hmf0 : MeasureTheory.MemLp (fun x ↦ s0 x • h1EvalZero) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuous (hs0_c.smul continuous_const)
  have hmf1 : MeasureTheory.MemLp (fun x ↦ s1 x • h1EvalOne) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuous (hs1_c.smul continuous_const)
  have hsplit : partialSumIterUxx k γ u0ε q M - partialSumIterUxx k γ u0ε q N =
      hmBeta.toLp fBeta + hmGrad.toLp fGrad +
        hmf0.toLp (fun x ↦ s0 x • h1EvalZero) + hmf1.toLp (fun x ↦ s1 x • h1EvalOne) := by
    apply Lp.ext
    have hMfn : (partialSumIterUxx k γ u0ε q M : ℝ → H1UnitDual) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] partialSumIterUxxFun k γ u0ε q M :=
      (memLp_unitInterval_of_continuous (continuous_partialSumIterUxxFun k γ u0ε q M)).coeFn_toLp
    have hNfn : (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] partialSumIterUxxFun k γ u0ε q N :=
      (memLp_unitInterval_of_continuous (continuous_partialSumIterUxxFun k γ u0ε q N)).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (partialSumIterUxx k γ u0ε q M) (partialSumIterUxx k γ u0ε q N),
      hMfn, hNfn,
      Lp.coeFn_add
        (hmBeta.toLp fBeta + hmGrad.toLp fGrad + hmf0.toLp (fun x ↦ s0 x • h1EvalZero))
        (hmf1.toLp (fun x ↦ s1 x • h1EvalOne)),
      Lp.coeFn_add (hmBeta.toLp fBeta + hmGrad.toLp fGrad)
        (hmf0.toLp (fun x ↦ s0 x • h1EvalZero)),
      Lp.coeFn_add (hmBeta.toLp fBeta) (hmGrad.toLp fGrad),
      hmBeta.coeFn_toLp, hmGrad.coeFn_toLp, hmf0.coeFn_toLp, hmf1.coeFn_toLp]
      with x hsub hM hN' hadd1 hadd2 hadd3 hB hG h0 h1
    rw [hsub, Pi.sub_apply, hM, hN', hadd1, Pi.add_apply, hadd2, Pi.add_apply, hadd3,
      Pi.add_apply, hB, hG, h0, h1]
    have hdiff : partialSumIterUxxFun k γ u0ε q M x - partialSumIterUxxFun k γ u0ε q N x =
        ∑ j ∈ Finset.Ico N M,
          iterModeSecondDeriv k γ u0ε q j x • l2ToH1Dual (dirichletSineL2 j) := by
      simp only [partialSumIterUxxFun]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hdiff]
    have hterm : ∀ j ∈ Finset.Ico N M,
        iterModeSecondDeriv k γ u0ε q j x • l2ToH1Dual (dirichletSineL2 j) =
          (iterBeta k γ j * iterModeVal k γ u0ε q j x) • l2ToH1Dual (dirichletSineL2 j) +
          (-(iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) •
            ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL) +
          (σ0 j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) • h1EvalZero +
          (σ1 j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) • h1EvalOne := by
      intro j _
      rw [iterModeSecondDeriv_eq, sub_smul]
      have hfac : dirichletEigenvalue j * iterModeVal k γ u0ε (q + 1) j x * (iterOmega j)⁻¹ =
          iterOmega j * iterModeVal k γ u0ε (q + 1) j x := by
        have hne : iterOmega j ≠ 0 := (iterOmega_pos j).ne'
        rw [← iterOmega_sq j]; field_simp [hne]
      have h2 :
          -((dirichletEigenvalue j * iterModeVal k γ u0ε (q + 1) j x) •
              l2ToH1Dual (dirichletSineL2 j)) =
            (-(iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) •
              ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL) +
            (σ0 j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) • h1EvalZero +
            (σ1 j * (Real.sqrt 2 * iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) • h1EvalOne := by
        rw [l2ToH1Dual_dirichletSineL2 j, smul_smul, hfac, ← neg_smul, smul_sub, smul_add,
          smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
        dsimp [σ0, σ1]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
        · congr 1; ring
        · congr 1; ring
      rw [sub_eq_add_neg, h2, ← add_assoc, ← add_assoc]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul]
  have hBeta_norm : ‖hmBeta.toLp fBeta‖ < ε / 4 := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖fBeta x‖ ≤ Real.sqrt (∑ j ∈ Finset.Ico N M, (B * Cq) ^ 2 * (iterCoeff0 u0ε j) ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have heq : fBeta x =
          l2ToH1Dual (∑ j ∈ Finset.Ico N M,
            (iterBeta k γ j * iterModeVal k γ u0ε q j x) • dirichletSineL2 j) := by
        simp [fBeta, map_sum, map_smul]
      rw [heq]
      refine ((ContinuousLinearMap.le_opNorm l2ToH1Dual _).trans
        ((mul_le_mul norm_l2ToH1Dual_le le_rfl (norm_nonneg _) zero_le_one).trans_eq
          (one_mul _))).trans (Real.le_sqrt_of_sq_le ?_)
      rw [norm_sum_smul_sq_of_orthonormal orthonormal_dirichletSineL2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have habs : |iterBeta k γ j * iterModeVal k γ u0ε q j x| ≤
          B * Cq * |iterCoeff0 u0ε j| := by
        rw [abs_mul, abs_of_nonneg (iterBeta_nonneg k γ j), mul_assoc]
        exact mul_le_mul (iterBeta_le_iterBetaBound k γ j)
          (abs_iterModeVal_le k γ u0ε q j (Ioo_subset_Icc_self hx))
          (abs_nonneg _) (iterBetaBound_nonneg k γ)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at hsq
      have hrhs : (B * Cq * |iterCoeff0 u0ε j|) ^ 2 = (B * Cq) ^ 2 * (iterCoeff0 u0ε j) ^ 2 := by
        rw [mul_pow, sq_abs]
      linarith
    have hle := norm_toLp_le_of_ae_bound hmBeta (Real.sqrt_nonneg _) hae
    exact hle.trans_lt (Real.sqrt_lt' (by positivity) |>.mpr (hNbeta N M hNbeta_le hNM))
  have hGrad_norm : ‖hmGrad.toLp fGrad‖ < ε / 4 := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖fGrad x‖ ≤ Real.sqrt (∑ j ∈ Finset.Ico N M,
          Cq1 ^ 2 * (dirichletEigenvalue j * (iterCoeff0 u0ε j) ^ 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have heq : fGrad x =
          (innerSL ℝ (∑ j ∈ Finset.Ico N M,
            (-(iterOmega j * iterModeVal k γ u0ε (q + 1) j x)) • dirichletCosineL2 j)).comp
            h1GradL := by
        ext v
        dsimp [fGrad]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, sum_inner, inner_smul_left, conj_trivial]
      rw [heq]
      refine (norm_innerSL_comp_h1GradL_le _).trans (Real.le_sqrt_of_sq_le ?_)
      rw [norm_sum_smul_sq_of_orthonormal orthonormal_dirichletCosineL2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [neg_sq, mul_pow, iterOmega_sq]
      have habs := abs_iterModeVal_le k γ u0ε (q + 1) j (Ioo_subset_Icc_self hx)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs, mul_pow, sq_abs] at hsq
      have hμ : 0 ≤ dirichletEigenvalue j := (dirichletEigenvalue_pos j).le
      nlinarith
    have hle := norm_toLp_le_of_ae_bound hmGrad (Real.sqrt_nonneg _) hae
    exact hle.trans_lt (Real.sqrt_lt' (by positivity) |>.mpr (hNgrad N M hNgrad_le hNM))
  have hf0_norm : ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ < ε / 4 := by
    have h1 := norm_toLp_smul_const_le hms0 h1EvalZero hmf0
    have h2 := hN0b N M hN0b_le hNM
    have hne : ‖h1EvalZero‖ + 1 ≠ 0 := by positivity
    calc
      ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ ≤ ‖h1EvalZero‖ * ‖hms0.toLp s0‖ := h1
      _ ≤ (‖h1EvalZero‖ + 1) * ‖hms0.toLp s0‖ := by gcongr; linarith
      _ < (‖h1EvalZero‖ + 1) * (ε / (4 * (‖h1EvalZero‖ + 1))) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 4 := by field_simp [hne]
  have hf1_norm : ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ < ε / 4 := by
    have h1 := norm_toLp_smul_const_le hms1 h1EvalOne hmf1
    have h2 := hN1b N M hN1b_le hNM
    have hne : ‖h1EvalOne‖ + 1 ≠ 0 := by positivity
    calc
      ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ ≤ ‖h1EvalOne‖ * ‖hms1.toLp s1‖ := h1
      _ ≤ (‖h1EvalOne‖ + 1) * ‖hms1.toLp s1‖ := by gcongr; linarith
      _ < (‖h1EvalOne‖ + 1) * (ε / (4 * (‖h1EvalOne‖ + 1))) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 4 := by field_simp [hne]
  rw [hsplit]
  calc
    ‖hmBeta.toLp fBeta + hmGrad.toLp fGrad + hmf0.toLp (fun x ↦ s0 x • h1EvalZero) +
        hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖
        ≤ ‖hmBeta.toLp fBeta + hmGrad.toLp fGrad + hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ +
          ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ := norm_add_le _ _
    _ ≤ ‖hmBeta.toLp fBeta + hmGrad.toLp fGrad‖ +
          ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ +
          ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖hmBeta.toLp fBeta‖ + ‖hmGrad.toLp fGrad‖ +
          ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ +
          ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

/-! ### Passing to the Limit in `IsIterativeStep` and Main Existence Theorem -/

private lemma partialSumIterU_hasDeriv_eq_integral (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    h01ValL (partialSumIterU k γ u0ε (q + 1) N (proj01 x)) -
        h01ValL (partialSumIterU k γ u0ε (q + 1) N (proj01 0)) =
      ∫ t in (0 : ℝ)..x, partialSumIterUx k γ u0ε (q + 1) N (proj01 t) := by
  let f : ℝ → UnitIntervalL2 :=
    fun t ↦ ∑ j ∈ Finset.range N, iterModeVal k γ u0ε (q + 1) j t • dirichletSineL2 j
  let f' : ℝ → UnitIntervalL2 :=
    fun t ↦ ∑ j ∈ Finset.range N, iterModeDeriv k γ u0ε (q + 1) j t • dirichletSineL2 j
  have hf_der : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt f (f' t) t := fun t _ ↦ by
    simpa [f, f'] using HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_iterModeVal k γ u0ε q j t).smul_const (dirichletSineL2 j)
  have hf'_c : Continuous f' := by
    have := continuous_iterModeDeriv k γ u0ε (q + 1); dsimp [f']; fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_der (hf'_c.intervalIntegrable 0 x)
  have hL : h01ValL (partialSumIterU k γ u0ε (q + 1) N (proj01 x)) = f x := by
    dsimp [partialSumIterU, f]
    rw [proj01_val_of_mem hx, map_sum]
    simp_rw [map_smul, h01ValL_dirichletSineH01]
  have h0 : h01ValL (partialSumIterU k γ u0ε (q + 1) N (proj01 0)) = f 0 := by
    dsimp [partialSumIterU, f]
    rw [proj01_val_of_mem (left_mem_Icc.mpr zero_le_one), map_sum]
    simp_rw [map_smul, h01ValL_dirichletSineH01]
  have hR : ∫ t in (0 : ℝ)..x, partialSumIterUx k γ u0ε (q + 1) N (proj01 t) =
      ∫ t in (0 : ℝ)..x, f' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx.1] at ht
    simp [partialSumIterUx, proj01_val_of_mem ⟨ht.1, ht.2.trans hx.2⟩, f']
  rw [hL, h0, hR, hint]

private lemma partialSumIterUx_hasWeakDeriv (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ) :
    TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
      (fun t ↦ l2ToH1Dual (partialSumIterUx k γ u0ε (q + 1) N (proj01 t)))
      (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual) 1 := by
  let F : ℝ → H1UnitDual := fun t ↦
    ∑ j ∈ Finset.range N, iterModeDeriv k γ u0ε (q + 1) j t • l2ToH1Dual (dirichletSineL2 j)
  have hF_c : Continuous F := by
    have := continuous_iterModeDeriv k γ u0ε (q + 1); dsimp [F]; fun_prop
  have hF_der : ∀ x ∈ (unitIntervalOpen : Set ℝ),
      HasLineDerivAt ℝ F (partialSumIterUxxFun k γ u0ε q N x) x 1 := fun x _ ↦ by
    have hder : HasDerivAt F (partialSumIterUxxFun k γ u0ε q N x) x := by
      simpa [F, partialSumIterUxxFun] using HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_iterModeDeriv k γ u0ε q j x).smul_const (l2ToH1Dual (dirichletSineL2 j))
    simpa using hder.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hw := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hF_c.locallyIntegrable (μ := MeasureTheory.volume)).locallyIntegrableOn
      (unitIntervalOpen : Set ℝ))
    (((continuous_partialSumIterUxxFun k γ u0ε q N).locallyIntegrable
      (μ := MeasureTheory.volume)).locallyIntegrableOn (unitIntervalOpen : Set ℝ))
    hF_der
  have hae_u : F =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ l2ToH1Dual (partialSumIterUx k γ u0ε (q + 1) N (proj01 t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [F, partialSumIterUx, proj01_val_of_mem (Ioo_subset_Icc_self ht), map_sum, map_smul]
  have hm := memLp_unitInterval_of_continuous (continuous_partialSumIterUxxFun k γ u0ε q N)
  exact (hw.congr_ae hae_u).congr_ae_deriv hm.coeFn_toLp.symm

private lemma partialSumIter_weak_eq_zero (k γ : ℝ) (u0ε : H01Unit) (q N : ℕ)
    (ψ : H01Unit) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    partialSumIterUxxFun k γ u0ε q N x (h01InclL ψ) +
      ⟪h01GradL (partialSumIterU k γ u0ε (q + 1) N (proj01 x)), h01GradL ψ⟫ +
      ⟪operatorP k γ (h01ValL (partialSumIterU k γ u0ε q N (proj01 x))), h01ValL ψ⟫ -
      k ^ 2 * ⟪h01ValL (partialSumIterU k γ u0ε q N (proj01 x)), h01ValL ψ⟫ = 0 := by
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have h1 : partialSumIterUxxFun k γ u0ε q N x (h01InclL ψ) =
      ∑ j ∈ Finset.range N,
        iterModeSecondDeriv k γ u0ε q j x * ⟪dirichletSineL2 j, h01ValL ψ⟫ := by
    simp [partialSumIterUxxFun, l2ToH1Dual_apply, h1ValL_apply, h01InclL_apply, h01ValL_apply]
  have h2 : ⟪h01GradL (partialSumIterU k γ u0ε (q + 1) N (proj01 x)), h01GradL ψ⟫ =
      ∑ j ∈ Finset.range N, iterModeVal k γ u0ε (q + 1) j x *
        (dirichletEigenvalue j * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by
    simp only [partialSumIterU, ContinuousMap.coe_mk, proj01_val_of_mem hxI, map_sum, map_smul,
      h01GradL_dirichletSineH01, sum_inner, inner_smul_left, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (h01GradL ψ) (dirichletCosineL2 j), inner_h01Grad_dirichletCosineL2,
      show ⟪h01ValL ψ, dirichletSineL2 j⟫ = ⟪dirichletSineL2 j, h01ValL ψ⟫ from
        real_inner_comm _ _]
    have hsq := Real.mul_self_sqrt (dirichletEigenvalue_pos j).le
    calc
      iterModeVal k γ u0ε (q + 1) j x *
          (Real.sqrt (dirichletEigenvalue j) *
            (Real.sqrt (dirichletEigenvalue j) * ⟪dirichletSineL2 j, h01ValL ψ⟫))
          = iterModeVal k γ u0ε (q + 1) j x *
              ((Real.sqrt (dirichletEigenvalue j) * Real.sqrt (dirichletEigenvalue j)) *
                ⟪dirichletSineL2 j, h01ValL ψ⟫) := by ring
      _ = iterModeVal k γ u0ε (q + 1) j x *
            (dirichletEigenvalue j * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by rw [hsq]
  have h3 : ⟪operatorP k γ (h01ValL (partialSumIterU k γ u0ε q N (proj01 x))), h01ValL ψ⟫ =
      ∑ j ∈ Finset.range N, iterModeVal k γ u0ε q j x *
        ((if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
            -2 * eigenFreq k j
          else 0) * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by
    simp only [partialSumIterU, ContinuousMap.coe_mk, proj01_val_of_mem hxI, map_sum, map_smul,
      h01ValL_dirichletSineH01, operatorP_dirichletSineL2, sum_inner, inner_smul_left,
      conj_trivial]
  have h4 : k ^ 2 * ⟪h01ValL (partialSumIterU k γ u0ε q N (proj01 x)), h01ValL ψ⟫ =
      ∑ j ∈ Finset.range N, iterModeVal k γ u0ε q j x *
        (k ^ 2 * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by
    simp only [partialSumIterU, ContinuousMap.coe_mk, proj01_val_of_mem hxI, map_sum, map_smul,
      h01ValL_dirichletSineH01, sum_inner, inner_smul_left, conj_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [iterModeSecondDeriv_eq]
  have hβ := iterBeta_add_operatorP_coeff k γ j
  linear_combination (iterModeVal k γ u0ε q j x * ⟪dirichletSineL2 j, h01ValL ψ⟫) * hβ

private lemma isIterativeStep_of_limits (k γ : ℝ) (u0ε : H01Unit) (q : ℕ)
    {uPrev uNext : C(Set.Icc (0 : ℝ) 1, H01Unit)}
    {uNextX : C(Set.Icc (0 : ℝ) 1, UnitIntervalL2)}
    {uNextXX : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))}
    (huPrev : Tendsto (partialSumIterU k γ u0ε q) atTop (𝓝 uPrev))
    (huNext : Tendsto (partialSumIterU k γ u0ε (q + 1)) atTop (𝓝 uNext))
    (huNextX : Tendsto (partialSumIterUx k γ u0ε (q + 1)) atTop (𝓝 uNextX))
    (huNextXX : Tendsto (partialSumIterUxx k γ u0ε q) atTop (𝓝 uNextXX)) :
    IsIterativeStep k γ (h01InclL u0ε) uPrev uNext uNextX uNextXX := by
  have hint_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h01ValL (uNext (proj01 t)) - h01ValL (uNext (proj01 0)) =
        ∫ s in (0 : ℝ)..t, uNextX (proj01 s) := by
    intro t ht
    have hLHS : Tendsto (fun N ↦
        h01ValL (partialSumIterU k γ u0ε (q + 1) N (proj01 t)) -
          h01ValL (partialSumIterU k γ u0ε (q + 1) N (proj01 0)))
        atTop (𝓝 (h01ValL (uNext (proj01 t)) - h01ValL (uNext (proj01 0)))) :=
      (h01ValL.continuous.tendsto _ |>.comp
        ((ContinuousMap.evalCLM ℝ (proj01 t)).continuous.tendsto _ |>.comp huNext)).sub
        (h01ValL.continuous.tendsto _ |>.comp
          ((ContinuousMap.evalCLM ℝ (proj01 0)).continuous.tendsto _ |>.comp huNext))
    have hRHS : Tendsto (fun N ↦
          ∫ s in (0 : ℝ)..t, partialSumIterUx k γ u0ε (q + 1) N (proj01 s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, uNextX (proj01 s))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_norm_sub_tendsto_zero.mp huNextX) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      have hi1 : IntervalIntegrable (fun s ↦ partialSumIterUx k γ u0ε (q + 1) N (proj01 s))
          MeasureTheory.volume 0 t :=
        ((partialSumIterUx k γ u0ε (q + 1) N).continuous.comp continuous_projIcc).intervalIntegrable
          0 t
      have hi2 : IntervalIntegrable (fun s ↦ uNextX (proj01 s)) MeasureTheory.volume 0 t :=
        (uNextX.continuous.comp continuous_projIcc).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖partialSumIterUx k γ u0ε (q + 1) N (proj01 s) - uNextX (proj01 s)‖ ≤
            ‖partialSumIterUx k γ u0ε (q + 1) N - uNextX‖ := fun s _ ↦
        ContinuousMap.norm_coe_le_norm (partialSumIterUx k γ u0ε (q + 1) N - uNextX) (proj01 s)
      have hlen : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
        (mul_le_of_le_one_right (norm_nonneg _) hlen)
    exact tendsto_nhds_unique hLHS
      (hRHS.congr fun N ↦ (partialSumIterU_hasDeriv_eq_integral k γ u0ε q N ht).symm)
  refine
    { hasDeriv_u := fun x hx ↦ ?_
      hasWeakDeriv_ux := ?_
      weak_eq := fun ψ ↦ ?_
      init_val := ?_
      init_deriv := ?_ }
  · have hcont : Continuous fun t ↦ uNextX (proj01 t) := uNextX.continuous.comp continuous_projIcc
    have hder := ((hasDerivAt_const x (h01ValL (uNext (proj01 0)))).add
      (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 x)
        hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hcont.continuousAt)).hasDerivWithinAt (s := Set.Icc (0 : ℝ) 1)
    rw [zero_add] at hder
    exact hder.congr (fun t ht ↦ eq_add_of_sub_eq' (hint_eq t ht))
      (eq_add_of_sub_eq' (hint_eq x hx))
  · rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    have hIoo : (unitIntervalOpen : Set ℝ) = Set.Ioo (0 : ℝ) 1 := rfl
    have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
      ⟨by rw [hIoo]; simp⟩
    refine ⟨inferInstance, ?_, ?_, fun φ ↦ ?_⟩
    · exact ((l2ToH1Dual.continuous.comp
          (uNextX.continuous.comp continuous_projIcc)).locallyIntegrable
        (μ := MeasureTheory.volume)).locallyIntegrableOn _
    · exact IntegrableOn.locallyIntegrableOn (s := (unitIntervalOpen : Set ℝ))
        (f := (uNextXX : ℝ → H1UnitDual)) ((Lp.memLp uNextXX).integrable one_le_two)
    · have heq : ∀ N : ℕ,
          ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
              l2ToH1Dual (partialSumIterUx k γ u0ε (q + 1) N (proj01 x)) =
            -∫ x, (φ : ℝ → ℝ) x • (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual) x := fun N ↦
        (partialSumIterUx_hasWeakDeriv k γ u0ε q N).integral_lineDeriv_smul_eq_neg_integral_smul φ
      have hφ_c : Continuous (φ : ℝ → ℝ) := φ.contDiff.continuous
      have hdφ_c : Continuous (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1) := by
        have hdf : Continuous (fun x ↦ fderiv ℝ (φ : ℝ → ℝ) x 1) :=
          (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
        refine hdf.congr fun x ↦ ?_
        exact ((φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv).symm
      obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_c.continuousOn
      obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ_c.continuousOn
      have hC₀_nn : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0 (left_mem_Icc.mpr zero_le_one))
      have hC₁_nn : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 (left_mem_Icc.mpr zero_le_one))
      have hLHS : Tendsto (fun N ↦
          ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            l2ToH1Dual (partialSumIterUx k γ u0ε (q + 1) N (proj01 x)))
          atTop (𝓝 (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (uNextX (proj01 x)))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp huNextX).const_mul C₁)
          (fun _ ↦ norm_nonneg _) fun N ↦ ?_
        rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := MeasureTheory.volume) (Ω := unitIntervalOpen) φ 1,
          ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := MeasureTheory.volume) (Ω := unitIntervalOpen) φ 1]
        have hi1 : Integrable (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            l2ToH1Dual (partialSumIterUx k γ u0ε (q + 1) N (proj01 x)))
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
          ((hdφ_c.smul (l2ToH1Dual.continuous.comp
            ((partialSumIterUx k γ u0ε (q + 1) N).continuous.comp continuous_projIcc))).continuousOn
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        have hi2 : Integrable (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            l2ToH1Dual (uNextX (proj01 x)))
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
          ((hdφ_c.smul (l2ToH1Dual.continuous.comp
            (uNextX.continuous.comp continuous_projIcc))).continuousOn
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        rw [← integral_sub hi1 hi2]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ),
            ‖lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
                l2ToH1Dual (partialSumIterUx k γ u0ε (q + 1) N (proj01 x)) -
              lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (uNextX (proj01 x))‖ ≤
              C₁ * ‖partialSumIterUx k γ u0ε (q + 1) N - uNextX‖ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [← smul_sub, ← map_sub, norm_smul]
          refine mul_le_mul (hC₁ x (Ioo_subset_Icc_self hx)) ?_ (norm_nonneg _) hC₁_nn
          refine (ContinuousLinearMap.le_opNorm l2ToH1Dual _).trans ?_
          have hdiff : ‖partialSumIterUx k γ u0ε (q + 1) N (proj01 x) - uNextX (proj01 x)‖ ≤
              ‖partialSumIterUx k γ u0ε (q + 1) N - uNextX‖ :=
            ContinuousMap.norm_coe_le_norm (partialSumIterUx k γ u0ε (q + 1) N - uNextX) (proj01 x)
          exact (mul_le_mul norm_l2ToH1Dual_le hdiff (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          (integrable_const _) hle_ae
        rw [integral_const] at hmono
        have hvol :
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)).real Set.univ = 1 := by
          rw [Measure.real, Measure.restrict_apply_univ, hIoo, Real.volume_Ioo]
          simp
        simpa [hvol] using hmono
      have hRHS : Tendsto (fun N ↦
          -∫ x, (φ : ℝ → ℝ) x • (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual) x)
          atTop (𝓝 (-∫ x, (φ : ℝ → ℝ) x • (uNextXX : ℝ → H1UnitDual) x)) := by
        refine Tendsto.neg ?_
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp huNextXX).const_mul C₀)
          (fun _ ↦ norm_nonneg _) fun N ↦ ?_
        rw [← TauCeti.setIntegral_smul_eq_integral_smul (μ := MeasureTheory.volume)
            (Ω := unitIntervalOpen) φ,
          ← TauCeti.setIntegral_smul_eq_integral_smul (μ := MeasureTheory.volume)
            (Ω := unitIntervalOpen) φ]
        have h_int : ∀ f : Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
            Integrable (fun x ↦ (φ : ℝ → ℝ) x • (f : ℝ → H1UnitDual) x)
              (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) := fun f ↦
          (((Lp.memLp f).integrable one_le_two).norm.const_mul C₀).mono'
            ((hφ_c.aestronglyMeasurable.mono_measure Measure.restrict_le_self).smul
              (Lp.aestronglyMeasurable f))
            (by
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
              rw [norm_smul]
              exact mul_le_mul_of_nonneg_right (hC₀ x (Ioo_subset_Icc_self hx)) (norm_nonneg _))
        rw [← integral_sub (h_int (partialSumIterUxx k γ u0ε q N)) (h_int uNextXX)]
        have hsub_ae : (fun x ↦ (φ : ℝ → ℝ) x •
              (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual) x -
              (φ : ℝ → ℝ) x • (uNextXX : ℝ → H1UnitDual) x) =ᵐ[
              MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)]
            fun x ↦ (φ : ℝ → ℝ) x • ((partialSumIterUxx k γ u0ε q N - uNextXX :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x := by
          filter_upwards [Lp.coeFn_sub (partialSumIterUxx k γ u0ε q N) uNextXX] with x hx
          rw [hx, Pi.sub_apply, smul_sub]
        rw [integral_congr_ae hsub_ae]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hbound_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ),
            ‖(φ : ℝ → ℝ) x • ((partialSumIterUxx k γ u0ε q N - uNextXX :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x‖ ≤
            C₀ * ‖((partialSumIterUxx k γ u0ε q N - uNextXX :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x‖ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC₀ x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
        have hInt_norm : Integrable (fun x ↦ C₀ * ‖((partialSumIterUxx k γ u0ε q N - uNextXX :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x‖)
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
          ((Lp.memLp (partialSumIterUxx k γ u0ε q N -
            uNextXX)).integrable one_le_two).norm.const_mul
            C₀
        have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          hInt_norm hbound_ae
        rw [integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (integral_norm_lp_le_norm _) hC₀_nn)
      exact tendsto_nhds_unique hLHS (hRHS.congr fun N ↦ (heq N).symm)
  · have him : TendstoInMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
        (fun N ↦ (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual)) atTop
        (uNextXX : ℝ → H1UnitDual) :=
      MeasureTheory.tendstoInMeasure_of_tendsto_Lp huNextXX
    obtain ⟨ns, hns_mono, hns⟩ := him.exists_seq_tendsto_ae
    have hae_fn : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ N : ℕ,
        (partialSumIterUxx k γ u0ε q N : ℝ → H1UnitDual) x = partialSumIterUxxFun k γ u0ε q N x :=
      ae_all_iff.mpr fun N ↦
        (memLp_unitInterval_of_continuous (continuous_partialSumIterUxxFun k γ u0ε q N)).coeFn_toLp
    filter_upwards [hns, hae_fn, ae_restrict_mem measurableSet_Ioo] with x hx_t hfn hx_Ioo
    have ht1 : Tendsto (fun m ↦ partialSumIterUxxFun k γ u0ε q (ns m) x (h01InclL ψ))
        atTop (𝓝 ((uNextXX : ℝ → H1UnitDual) x (h01InclL ψ))) := by
      have h := ((ContinuousLinearMap.apply ℝ ℝ (h01InclL ψ)).continuous.tendsto _).comp hx_t
      refine h.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [hfn (ns m)]
    have huNext_pt : Tendsto (fun m ↦ partialSumIterU k γ u0ε (q + 1) (ns m) (proj01 x))
        atTop (𝓝 (uNext (proj01 x))) :=
      (((ContinuousMap.evalCLM ℝ (proj01 x)).continuous.tendsto _).comp huNext).comp
        hns_mono.tendsto_atTop
    have huPrev_pt : Tendsto (fun m ↦ partialSumIterU k γ u0ε q (ns m) (proj01 x))
        atTop (𝓝 (uPrev (proj01 x))) :=
      (((ContinuousMap.evalCLM ℝ (proj01 x)).continuous.tendsto _).comp huPrev).comp
        hns_mono.tendsto_atTop
    have ht2 : Tendsto (fun m ↦
          ⟪h01GradL (partialSumIterU k γ u0ε (q + 1) (ns m) (proj01 x)), h01GradL ψ⟫)
        atTop (𝓝 ⟪h01GradL (uNext (proj01 x)), h01GradL ψ⟫) :=
      ((h01GradL.continuous.tendsto _).comp huNext_pt).inner tendsto_const_nhds
    have ht3 : Tendsto (fun m ↦
          ⟪operatorP k γ (h01ValL (partialSumIterU k γ u0ε q (ns m) (proj01 x))), h01ValL ψ⟫)
        atTop (𝓝 ⟪operatorP k γ (h01ValL (uPrev (proj01 x))), h01ValL ψ⟫) :=
      (((operatorP k γ).continuous.tendsto _).comp
        ((h01ValL.continuous.tendsto _).comp huPrev_pt)).inner tendsto_const_nhds
    have ht4 : Tendsto (fun m ↦
          k ^ 2 * ⟪h01ValL (partialSumIterU k γ u0ε q (ns m) (proj01 x)), h01ValL ψ⟫)
        atTop (𝓝 (k ^ 2 * ⟪h01ValL (uPrev (proj01 x)), h01ValL ψ⟫)) :=
      tendsto_const_nhds.mul
        (((h01ValL.continuous.tendsto _).comp huPrev_pt).inner tendsto_const_nhds)
    have hsum_t := ((ht1.add ht2).add ht3).sub ht4
    have hzero : (fun m ↦
        partialSumIterUxxFun k γ u0ε q (ns m) x (h01InclL ψ) +
          ⟪h01GradL (partialSumIterU k γ u0ε (q + 1) (ns m) (proj01 x)), h01GradL ψ⟫ +
          ⟪operatorP k γ (h01ValL (partialSumIterU k γ u0ε q (ns m) (proj01 x))), h01ValL ψ⟫ -
          k ^ 2 * ⟪h01ValL (partialSumIterU k γ u0ε q (ns m) (proj01 x)), h01ValL ψ⟫) =
        fun _ ↦ 0 :=
      funext fun m ↦ partialSumIter_weak_eq_zero k γ u0ε q (ns m) ψ hx_Ioo
    rw [hzero] at hsum_t
    exact sub_eq_zero.mp (tendsto_nhds_unique hsum_t tendsto_const_nhds)
  · have hlim := ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr zero_le_one⟩).continuous.tendsto
      _).comp huNext
    change Tendsto (fun N ↦ partialSumIterU k γ u0ε (q + 1) N ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      atTop (𝓝 (uNext ⟨0, left_mem_Icc.mpr zero_le_one⟩)) at hlim
    exact congrArg h01InclL (tendsto_nhds_unique hlim (tendsto_partialSumIterU_zero k γ u0ε (q +
      1)))
  · have hlim := ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr zero_le_one⟩).continuous.tendsto
      _).comp huNextX
    change Tendsto (fun N ↦ partialSumIterUx k γ u0ε (q + 1) N ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      atTop (𝓝 (uNextX ⟨0, left_mem_Icc.mpr zero_le_one⟩)) at hlim
    have hzero : (fun N ↦ partialSumIterUx k γ u0ε (q + 1) N ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
        fun _ ↦ 0 := by
      ext N; simp [partialSumIterUx, iterModeDeriv_zero]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Unconditional existence of the Section 4 iterative linearization sequence `\eqref{iterative}`
for every `k, γ : ℝ` and initial datum `u0ε : H01Unit`. -/
theorem exists_iterativeSequence (k γ : ℝ) (u0ε : H01Unit) :
    ∃ seqU seqUx seqUxx, IsIterativeSequence k γ u0ε seqU seqUx seqUxx := by
  let hU := fun q ↦ cauchySeq_tendsto_of_complete (cauchySeq_partialSumIterU k γ u0ε q)
  let hUx := fun q ↦ cauchySeq_tendsto_of_complete (cauchySeq_partialSumIterUx k γ u0ε q)
  let hUxx := fun q ↦ cauchySeq_tendsto_of_complete (cauchySeq_partialSumIterUxx k γ u0ε q)
  let seqU : ℕ → C(Set.Icc (0 : ℝ) 1, H01Unit) := fun q ↦ Classical.choose (hU q)
  let seqUx : ℕ → C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) := fun q ↦ Classical.choose (hUx q)
  let seqUxx : ℕ → Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    fun q ↦ match q with
      | 0 => 0
      | q' + 1 => Classical.choose (hUxx q')
  have hseqU : ∀ q, Tendsto (partialSumIterU k γ u0ε q) atTop (𝓝 (seqU q)) :=
    fun q ↦ Classical.choose_spec (hU q)
  have hseqUx : ∀ q, Tendsto (partialSumIterUx k γ u0ε q) atTop (𝓝 (seqUx q)) :=
    fun q ↦ Classical.choose_spec (hUx q)
  have hseqUxx : ∀ q, Tendsto (partialSumIterUxx k γ u0ε q) atTop (𝓝 (seqUxx (q + 1))) :=
    fun q ↦ Classical.choose_spec (hUxx q)
  refine ⟨seqU, seqUx, seqUxx, ?_, ?_, ?_⟩
  · intro x
    have hlim := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto _).comp (hseqU 0)
    have hconst : (fun N ↦ partialSumIterU k γ u0ε 0 N x) =
        fun N ↦ partialSumIterU k γ u0ε 0 N ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
      ext N; simp [partialSumIterU, iterModeVal_zero_step]
    change Tendsto (fun N ↦ partialSumIterU k γ u0ε 0 N x) atTop (𝓝 (seqU 0 x)) at hlim
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim (tendsto_partialSumIterU_zero k γ u0ε 0)
  · intro x
    have hlim := ((ContinuousMap.evalCLM ℝ x).continuous.tendsto _).comp (hseqUx 0)
    change Tendsto (fun N ↦ partialSumIterUx k γ u0ε 0 N x) atTop (𝓝 (seqUx 0 x)) at hlim
    have hzero : (fun N ↦ partialSumIterUx k γ u0ε 0 N x) = fun _ ↦ 0 := by
      ext N; simp [partialSumIterUx, iterModeDeriv_zero_step]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · intro q
    exact isIterativeStep_of_limits k γ u0ε q (hseqU q) (hseqU (q + 1)) (hseqUx (q + 1))
      (hseqUxx q)

end Papers.arxiv_2206_11323
