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

public import Papers.arxiv_2206_11323.WeakSolutionUniqueness

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Existence and Uniqueness of Weak Solutions for `arxiv-2206.11323`

This module constructs the weak solution `IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx`
via Fourier sine spectral approximation and combines it with `weakSolution_unique` to prove
Theorem 3 (`\label{thm:weak}`, repaired for `u0ε : H01Unit`):

* `exists_weakSolution`: existence of `(uε, uεx, uεxx)` satisfying
  `IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx` for all `k, γ : ℝ` and `u0ε : H01Unit`.
* `existsUnique_weakSolution`: unique existence (`∃!`) of the weak solution triple
  `(uε, uεx, uεxx)` (Theorem 3).

## Source correspondence

`elsarticle-template.tex` (`arXiv:2206.11323v2`):
* Theorem 3 (`\label{thm:weak}`, L349--351): `exists_weakSolution`, `existsUnique_weakSolution`.
  (Definition 1 at L345 writes `u₀^ε ∈ H¹(0, 1)`; as proved in
  `not_exists_weakSolution_of_const_one`, existence requires `u₀^ε ∈ H¹₀(0, 1)`, formalized here
  with `u0ε : H01Unit` and `h01InclL u0ε`.)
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
    {f : ℕ → X} {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j) (ha : Summable a) (N₀ : ℕ)
    (hle : ∀ N M, N₀ ≤ N → N ≤ M → ‖f M - f N‖ ^ 2 ≤ ∑ j ∈ Finset.Ico N M, a j) :
    CauchySeq f := by
  refine cauchySeq_of_norm_sub_lt fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := summable_tail_bound ha_nn ha (sq_pos_of_pos hε)
  refine ⟨max N₀ N₁, fun n m hn hnm ↦ ?_⟩
  have hsq : ‖f m - f n‖ ^ 2 < ε ^ 2 :=
    (hle n m ((le_max_left _ _).trans hn) hnm).trans_lt (hN₁ n m ((le_max_right _ _).trans hn) hnm)
  nlinarith [norm_nonneg (f m - f n), hε]

/-! ### Modal Coefficient Functions and `H¹₀` / `L²` Spectral Convergence -/

private def coeff0 (u0ε : H01Unit) (j : ℕ) : ℝ :=
  ⟪h01ValL u0ε, dirichletSineL2 j⟫

private def modeVal (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) : ℝ :=
  if eigenFreq k j < 0 then
    coeff0 u0ε j * Real.cosh (Real.sqrt (-eigenFreq k j) * x)
  else if eigenFreq k j ≤ (Real.log γ) ^ 2 then
    coeff0 u0ε j * Real.cosh (Real.sqrt (eigenFreq k j) * x)
  else
    coeff0 u0ε j * Real.cos (Real.sqrt (eigenFreq k j) * x)

private def modeDeriv (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) : ℝ :=
  if eigenFreq k j < 0 then
    coeff0 u0ε j * Real.sqrt (-eigenFreq k j) * Real.sinh (Real.sqrt (-eigenFreq k j) * x)
  else if eigenFreq k j ≤ (Real.log γ) ^ 2 then
    coeff0 u0ε j * Real.sqrt (eigenFreq k j) * Real.sinh (Real.sqrt (eigenFreq k j) * x)
  else
    -(coeff0 u0ε j * Real.sqrt (eigenFreq k j) * Real.sin (Real.sqrt (eigenFreq k j) * x))

private def modeSecondDeriv (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) : ℝ :=
  if eigenFreq k j < 0 then
    coeff0 u0ε j * (-eigenFreq k j) * Real.cosh (Real.sqrt (-eigenFreq k j) * x)
  else if eigenFreq k j ≤ (Real.log γ) ^ 2 then
    coeff0 u0ε j * eigenFreq k j * Real.cosh (Real.sqrt (eigenFreq k j) * x)
  else
    -(coeff0 u0ε j * eigenFreq k j * Real.cos (Real.sqrt (eigenFreq k j) * x))

private lemma continuous_modeVal (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) :
    Continuous (modeVal k γ u0ε j) := by
  unfold modeVal; split_ifs <;> fun_prop

private lemma continuous_modeDeriv (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) :
    Continuous (modeDeriv k γ u0ε j) := by
  unfold modeDeriv; split_ifs <;> fun_prop

private lemma continuous_modeSecondDeriv (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) :
    Continuous (modeSecondDeriv k γ u0ε j) := by
  unfold modeSecondDeriv; split_ifs <;> fun_prop

private lemma modeVal_zero (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) :
    modeVal k γ u0ε j 0 = coeff0 u0ε j := by
  unfold modeVal; split_ifs <;> simp

private lemma modeDeriv_zero (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) :
    modeDeriv k γ u0ε j 0 = 0 := by
  unfold modeDeriv; split_ifs <;> simp

private lemma hasDerivAt_modeVal (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) :
    HasDerivAt (modeVal k γ u0ε j) (modeDeriv k γ u0ε j x) x := by
  unfold modeVal modeDeriv
  split_ifs
  · convert ((hasDerivAt_mul_const _ x).cosh.const_mul (coeff0 u0ε j)) using 1; ring
  · convert ((hasDerivAt_mul_const _ x).cosh.const_mul (coeff0 u0ε j)) using 1; ring
  · convert ((hasDerivAt_mul_const _ x).cos.const_mul (coeff0 u0ε j)) using 1; ring

private lemma hasDerivAt_modeDeriv (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) :
    HasDerivAt (modeDeriv k γ u0ε j) (modeSecondDeriv k γ u0ε j x) x := by
  unfold modeDeriv modeSecondDeriv
  split_ifs with h1 h2
  · have hsq : Real.sqrt (-eigenFreq k j) * Real.sqrt (-eigenFreq k j) = -eigenFreq k j :=
      Real.mul_self_sqrt (neg_pos.mpr h1).le
    convert ((hasDerivAt_mul_const _ x).sinh.const_mul
      (coeff0 u0ε j * Real.sqrt (-eigenFreq k j))) using 1
    calc
      coeff0 u0ε j * (-eigenFreq k j) * Real.cosh (Real.sqrt (-eigenFreq k j) * x)
          = coeff0 u0ε j * (Real.sqrt (-eigenFreq k j) * Real.sqrt (-eigenFreq k j)) *
              Real.cosh (Real.sqrt (-eigenFreq k j) * x) := by rw [hsq]
      _ = coeff0 u0ε j * Real.sqrt (-eigenFreq k j) *
            (Real.cosh (Real.sqrt (-eigenFreq k j) * x) * Real.sqrt (-eigenFreq k j)) := by ring
  · have hsq : Real.sqrt (eigenFreq k j) * Real.sqrt (eigenFreq k j) = eigenFreq k j :=
      Real.mul_self_sqrt (not_lt.mp h1)
    convert ((hasDerivAt_mul_const _ x).sinh.const_mul
      (coeff0 u0ε j * Real.sqrt (eigenFreq k j))) using 1
    calc
      coeff0 u0ε j * eigenFreq k j * Real.cosh (Real.sqrt (eigenFreq k j) * x)
          = coeff0 u0ε j * (Real.sqrt (eigenFreq k j) * Real.sqrt (eigenFreq k j)) *
              Real.cosh (Real.sqrt (eigenFreq k j) * x) := by rw [hsq]
      _ = coeff0 u0ε j * Real.sqrt (eigenFreq k j) *
            (Real.cosh (Real.sqrt (eigenFreq k j) * x) * Real.sqrt (eigenFreq k j)) := by ring
  · have hsq : Real.sqrt (eigenFreq k j) * Real.sqrt (eigenFreq k j) = eigenFreq k j :=
      Real.mul_self_sqrt (not_lt.mp h1)
    convert ((hasDerivAt_mul_const _ x).sin.const_mul
      (coeff0 u0ε j * Real.sqrt (eigenFreq k j))).neg using 1
    calc
      -(coeff0 u0ε j * eigenFreq k j * Real.cos (Real.sqrt (eigenFreq k j) * x))
          = -(coeff0 u0ε j * (Real.sqrt (eigenFreq k j) * Real.sqrt (eigenFreq k j)) *
              Real.cos (Real.sqrt (eigenFreq k j) * x)) := by rw [hsq]
      _ = -(coeff0 u0ε j * Real.sqrt (eigenFreq k j) *
            (Real.cos (Real.sqrt (eigenFreq k j) * x) * Real.sqrt (eigenFreq k j))) := by ring

private lemma modeSecondDeriv_eq_ode (k γ : ℝ) (u0ε : H01Unit) (j : ℕ) (x : ℝ) :
    modeSecondDeriv k γ u0ε j x =
      weakSolution_ode_coeff_freq k γ j * modeVal k γ u0ε j x := by
  by_cases h1 : eigenFreq k j < 0
  · have hnot : ¬ (0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2) :=
      fun h ↦ not_lt.mpr h.1 h1
    simp [modeSecondDeriv, modeVal, weakSolution_ode_coeff_freq_def, h1, hnot]; ring
  · by_cases h2 : eigenFreq k j ≤ (Real.log γ) ^ 2
    · have hand : 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 := ⟨not_lt.mp h1, h2⟩
      simp [modeSecondDeriv, modeVal, weakSolution_ode_coeff_freq_def, h1, h2, hand]; ring
    · have hnot : ¬ (0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2) :=
        fun h ↦ h2 h.2
      simp [modeSecondDeriv, modeVal, weakSolution_ode_coeff_freq_def, h1, h2]; ring

private def N₀ (k γ : ℝ) : ℕ :=
  (finsetA3 k ∪ finsetNotBUnionA3 k γ).sup id + 1

private lemma mem_setB_of_ge_N₀ {k γ : ℝ} {j : ℕ} (hj : N₀ k γ ≤ j) : j ∈ setB k γ := by
  have hnotA3 : j ∉ finsetA3 k := fun hmem ↦ by
    have hle := Finset.le_sup (f := id) (Finset.mem_union_left (finsetNotBUnionA3 k γ) hmem)
    dsimp only [id] at hle; dsimp [N₀] at hj; omega
  have hnotNB : j ∉ finsetNotBUnionA3 k γ := fun hmem ↦ by
    have hle := Finset.le_sup (f := id) (Finset.mem_union_right (finsetA3 k) hmem)
    dsimp only [id] at hle; dsimp [N₀] at hj; omega
  rw [mem_finsetA3_iff, mem_setA3_iff, not_lt] at hnotA3
  rw [mem_finsetNotBUnionA3_iff_bounds] at hnotNB
  have hgt : (Real.log γ) ^ 2 < eigenFreq k j := by
    by_contra hle; exact hnotNB ⟨hnotA3, not_lt.mp hle⟩
  exact (mem_setB_iff k γ j).mpr ⟨lt_of_le_of_lt (sq_nonneg _) hgt, hgt⟩

private lemma mode_eq_cos_of_ge_N₀ {k γ : ℝ} (u0ε : H01Unit) {j : ℕ} (hj : N₀ k γ ≤ j) (x : ℝ) :
    modeVal k γ u0ε j x = coeff0 u0ε j * Real.cos (Real.sqrt (eigenFreq k j) * x) ∧
    modeDeriv k γ u0ε j x =
      -(coeff0 u0ε j * Real.sqrt (eigenFreq k j) * Real.sin (Real.sqrt (eigenFreq k j) * x)) ∧
    modeSecondDeriv k γ u0ε j x =
      -(coeff0 u0ε j * eigenFreq k j * Real.cos (Real.sqrt (eigenFreq k j) * x)) := by
  have hB := (mem_setB_iff k γ j).mp (mem_setB_of_ge_N₀ hj)
  have h1 : ¬ eigenFreq k j < 0 := not_lt_of_gt hB.1
  have h2 : ¬ eigenFreq k j ≤ (Real.log γ) ^ 2 := not_le_of_gt hB.2
  simp [modeVal, modeDeriv, modeSecondDeriv, h1, h2]

private lemma modeVal_sq_le_of_ge_N₀ {k γ : ℝ} (u0ε : H01Unit) {j : ℕ} (hj : N₀ k γ ≤ j)
    (x : ℝ) :
    (modeVal k γ u0ε j x) ^ 2 ≤ (coeff0 u0ε j) ^ 2 := by
  rw [(mode_eq_cos_of_ge_N₀ u0ε hj x).1, mul_pow]
  have hcos : Real.cos (Real.sqrt (eigenFreq k j) * x) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_cos_le_one (Real.sqrt (eigenFreq k j) * x)) 2
  nlinarith [sq_nonneg (coeff0 u0ε j)]

private lemma modeDeriv_sq_le_of_ge_N₀ {k γ : ℝ} (u0ε : H01Unit) {j : ℕ} (hj : N₀ k γ ≤ j)
    (x : ℝ) :
    (modeDeriv k γ u0ε j x) ^ 2 ≤ dirichletEigenvalue j * (coeff0 u0ε j) ^ 2 := by
  have hB := (mem_setB_iff k γ j).mp (mem_setB_of_ge_N₀ hj)
  rw [(mode_eq_cos_of_ge_N₀ u0ε hj x).2.1, neg_sq, mul_pow, mul_pow, Real.sq_sqrt hB.1.le]
  have hsin : Real.sin (Real.sqrt (eigenFreq k j) * x) ^ 2 ≤ 1 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (Real.abs_sin_le_one (Real.sqrt (eigenFreq k j) * x)) 2
  have hle : eigenFreq k j ≤ dirichletEigenvalue j := by
    rw [eigenFreq_def]; linarith [sq_nonneg k]
  calc
    (coeff0 u0ε j) ^ 2 * eigenFreq k j * Real.sin (Real.sqrt (eigenFreq k j) * x) ^ 2
        ≤ (coeff0 u0ε j) ^ 2 * eigenFreq k j * 1 :=
          mul_le_mul_of_nonneg_left hsin (mul_nonneg (sq_nonneg _) hB.1.le)
    _ ≤ dirichletEigenvalue j * (coeff0 u0ε j) ^ 2 := by
        nlinarith [sq_nonneg (coeff0 u0ε j)]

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

private lemma summable_coeff0_sq (u0ε : H01Unit) :
    Summable fun j : ℕ ↦ (coeff0 u0ε j) ^ 2 := by
  have h := dirichletSineBasis.hasSum_inner_mul_inner (h01ValL u0ε) (h01ValL u0ε)
  refine (h.congr_fun fun j ↦ ?_).summable
  rw [dirichletSineBasis_apply, coeff0, sq]
  exact congrArg (⟪h01ValL u0ε, dirichletSineL2 j⟫ * ·) (real_inner_comm _ _)

private def partialSumU (k γ : ℝ) (u0ε : H01Unit) (N : ℕ) : C(Set.Icc (0 : ℝ) 1, H01Unit) :=
  ⟨fun x ↦ ∑ j ∈ Finset.range N, modeVal k γ u0ε j x.1 • dirichletSineH01 j,
    by have := continuous_modeVal k γ u0ε; fun_prop⟩

private def partialSumUx (k γ : ℝ) (u0ε : H01Unit) (N : ℕ) :
    C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) :=
  ⟨fun x ↦ ∑ j ∈ Finset.range N, modeDeriv k γ u0ε j x.1 • dirichletSineL2 j,
    by have := continuous_modeDeriv k γ u0ε; fun_prop⟩

private lemma cauchySeq_partialSumU (k γ : ℝ) (u0ε : H01Unit) :
    CauchySeq (partialSumU k γ u0ε) := by
  have ha : Summable fun j : ℕ ↦
      (1 + dirichletEigenvalue j) * (coeff0 u0ε j) ^ 2 := by
    simpa [add_mul, coeff0] using
      (summable_coeff0_sq u0ε).add (summable_eigenvalue_mul_sq_of_h01 u0ε)
  have hnn : ∀ j : ℕ, 0 ≤ (1 + dirichletEigenvalue j) * (coeff0 u0ε j) ^ 2 := fun j ↦
    mul_nonneg (by linarith [(dirichletEigenvalue_pos j).le]) (sq_nonneg _)
  refine cauchySeq_of_sq_norm_sub_le hnn ha (N₀ k γ) fun N M hN hNM ↦ ?_
  have htail : ‖partialSumU k γ u0ε M - partialSumU k γ u0ε N‖ ≤
      Real.sqrt (∑ j ∈ Finset.Ico N M,
        (1 + dirichletEigenvalue j) * (coeff0 u0ε j) ^ 2) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
    have hdiff : (partialSumU k γ u0ε M - partialSumU k γ u0ε N) x =
        ∑ j ∈ Finset.Ico N M, modeVal k γ u0ε j x.1 • dirichletSineH01 j := by
      simp only [ContinuousMap.sub_apply, partialSumU, ContinuousMap.coe_mk]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hdiff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sum_dirichletSineH01_sq]
    exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
      (modeVal_sq_le_of_ge_N₀ u0ε (hN.trans (Finset.mem_Ico.mp hj).1) x.1)
      (by linarith [(dirichletEigenvalue_pos j).le])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htail 2
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ hnn j)] at hsq

private lemma cauchySeq_partialSumUx (k γ : ℝ) (u0ε : H01Unit) :
    CauchySeq (partialSumUx k γ u0ε) := by
  have ha := summable_eigenvalue_mul_sq_of_h01 u0ε
  have hnn : ∀ j : ℕ, 0 ≤ dirichletEigenvalue j *
      ⟪h01ValL u0ε, dirichletSineL2 j⟫ ^ 2 := fun j ↦
    mul_nonneg (dirichletEigenvalue_pos j).le (sq_nonneg _)
  refine cauchySeq_of_sq_norm_sub_le hnn ha (N₀ k γ) fun N M hN hNM ↦ ?_
  have htail : ‖partialSumUx k γ u0ε M - partialSumUx k γ u0ε N‖ ≤
      Real.sqrt (∑ j ∈ Finset.Ico N M,
        dirichletEigenvalue j * (coeff0 u0ε j) ^ 2) := by
    refine (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).mpr fun x ↦ ?_
    have hdiff : (partialSumUx k γ u0ε M - partialSumUx k γ u0ε N) x =
        ∑ j ∈ Finset.Ico N M, modeDeriv k γ u0ε j x.1 • dirichletSineL2 j := by
      simp only [ContinuousMap.sub_apply, partialSumUx, ContinuousMap.coe_mk]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hdiff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [norm_sum_smul_sq_of_orthonormal orthonormal_dirichletSineL2]
    exact Finset.sum_le_sum fun j hj ↦
      modeDeriv_sq_le_of_ge_N₀ u0ε (hN.trans (Finset.mem_Ico.mp hj).1) x.1
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htail 2
  dsimp only [coeff0] at hsq
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ hnn j)] at hsq

private lemma tendsto_partialSumU_zero (k γ : ℝ) (u0ε : H01Unit) :
    Tendsto (fun N ↦ partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩)
      atTop (𝓝 u0ε) := by
  have hval : Tendsto (fun N ↦ h01ValL (partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩))
      atTop (𝓝 (h01ValL u0ε)) := by
    have hsum := dirichletSineBasis.hasSum_repr (h01ValL u0ε)
    have hterm : (fun j ↦ (dirichletSineBasis.repr (h01ValL u0ε) j) •
        dirichletSineBasis j) =
        fun j ↦ coeff0 u0ε j • dirichletSineL2 j := by
      ext j
      rw [dirichletSineBasis_repr_apply, dirichletSineBasis_apply,
        real_inner_comm]
      rfl
    rw [hterm] at hsum
    refine hsum.tendsto_sum_nat.congr fun N ↦ ?_
    simp only [partialSumU, ContinuousMap.coe_mk, modeVal_zero, map_sum, map_smul,
      h01ValL_dirichletSineH01]
  have hgrad : Tendsto (fun N ↦ h01GradL (partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩))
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
    simp only [partialSumU, ContinuousMap.coe_mk, modeVal_zero, map_sum, map_smul,
      h01GradL_dirichletSineH01, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [HilbertBasis.repr_apply_apply, unitCosineBasis_apply (j + 1),
      ← dirichletCosineL2_def, real_inner_comm, inner_h01Grad_dirichletCosineL2]
    congr 1; simp only [coeff0]; ring
  have hsq : Tendsto (fun N ↦
      ‖partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩ - u0ε‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun N ↦ ‖partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩ - u0ε‖ ^ 2) =
        fun N ↦
          ‖h01ValL (partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩) - h01ValL u0ε‖ ^ 2 +
          ‖h01GradL (partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩) -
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
  nlinarith [norm_nonneg (partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩ - u0ε)]

/-! ### Dual Integration-by-Parts Identity and `L²(0, 1; (H¹(0, 1))')` Convergence -/

private lemma contDiff_dirichletCosineFun (j : ℕ) : ContDiff ℝ 1 (dirichletCosineFun j) := by
  have hfun : dirichletCosineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * t) := by
    ext t; exact dirichletCosineFun_def j t
  rw [hfun]; fun_prop

private lemma hasDerivAt_dirichletCosineFun (j : ℕ) (y : ℝ) :
    HasDerivAt (dirichletCosineFun j)
      (-(Real.sqrt (dirichletEigenvalue j) *
        dirichletSineFun j y)) y := by
  have hfun : dirichletCosineFun j =
      fun t : ℝ ↦ Real.sqrt 2 * Real.cos (((j : ℝ) + 1) * Real.pi * t) := by
    ext t; exact dirichletCosineFun_def j t
  rw [hfun]
  have hsq : Real.sqrt (dirichletEigenvalue j) = ((j : ℝ) + 1) * Real.pi := by
    rw [dirichletEigenvalue_def]; exact Real.sqrt_sq (by positivity)
  rw [hsq, dirichletSineFun_def]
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
      (Real.sqrt (dirichletEigenvalue j))⁻¹ •
        ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL +
          Real.sqrt 2 • h1EvalZero - (Real.sqrt 2 * (-1 : ℝ) ^ (j + 1)) • h1EvalOne) := by
  have hsqrt_pos : 0 < Real.sqrt (dirichletEigenvalue j) :=
    Real.sqrt_pos.mpr (dirichletEigenvalue_pos j)
  ext v
  have hibp := integral_h1_value_mul_deriv_eq v (contDiff_dirichletCosineFun j)
  have hφ0 : dirichletCosineFun j 0 = Real.sqrt 2 := by simp [dirichletCosineFun_def]
  have hφ1 : dirichletCosineFun j 1 = Real.sqrt 2 * (-1 : ℝ) ^ (j + 1) := by
    rw [dirichletCosineFun_def, mul_one,
      show (((j : ℝ) + 1) * Real.pi) = (((j + 1 : ℕ) : ℝ) * Real.pi) by push_cast; ring,
      Real.cos_nat_mul_pi]
  have hLHS : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
        deriv (dirichletCosineFun j) y =
      -(Real.sqrt (dirichletEigenvalue j) *
        l2ToH1Dual (dirichletSineL2 j) v) := by
    have hd : ∀ y, deriv (dirichletCosineFun j) y =
        -(Real.sqrt (dirichletEigenvalue j) * dirichletSineFun j y) :=
      fun y ↦ (hasDerivAt_dirichletCosineFun j y).deriv
    simp_rw [hd]
    have hpull : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
          -(Real.sqrt (dirichletEigenvalue j) *
            dirichletSineFun j y) =
        -(Real.sqrt (dirichletEigenvalue j)) *
          ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
            dirichletSineFun j y := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hpull]
    have hsin : ∫ y in (0 : ℝ)..1, (TauCeti.W1p.value v : ℝ → ℝ) y *
          dirichletSineFun j y =
        l2ToH1Dual (dirichletSineL2 j) v := by
      rw [l2ToH1Dual_apply, real_inner_comm, h1ValL_apply,
        inner_unitIntervalL2_eq_integral,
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
      inner_unitIntervalL2_eq_integral,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_dirichletCosineL2 j] with y hy
    rw [hy]
  rw [hLHS, hφ0, hφ1, hRHS] at hibp
  simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
  rw [eq_inv_mul_iff_mul_eq₀ hsqrt_pos.ne']
  linarith

private def dualModeCoeff (k : ℝ) (u0ε : H01Unit) (j : ℕ) : ℝ :=
  (eigenFreq k j / Real.sqrt (dirichletEigenvalue j)) * coeff0 u0ε j

private lemma summable_dualModeCoeff_sq (k γ : ℝ) (u0ε : H01Unit) :
    Summable fun j : ℕ ↦ (dualModeCoeff k u0ε j) ^ 2 := by
  have hle : ∀ j : ℕ, N₀ k γ ≤ j →
      (dualModeCoeff k u0ε j) ^ 2 ≤ dirichletEigenvalue j * (coeff0 u0ε j) ^ 2 := by
    intro j hj
    have hB := (mem_setB_iff k γ j).mp (mem_setB_of_ge_N₀ hj)
    have hμ : 0 < dirichletEigenvalue j := dirichletEigenvalue_pos j
    have hlt : eigenFreq k j ≤ dirichletEigenvalue j := by
      rw [eigenFreq_def]; linarith [sq_nonneg k]
    have hratio : (eigenFreq k j / Real.sqrt (dirichletEigenvalue j)) ^ 2 ≤
        dirichletEigenvalue j := by
      rw [div_pow, Real.sq_sqrt hμ.le, div_le_iff₀ hμ, ← sq]
      exact pow_le_pow_left₀ hB.1.le hlt 2
    rw [dualModeCoeff, mul_pow]
    exact mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  rw [← summable_nat_add_iff (N₀ k γ)]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ hle _ (by omega)) ?_
  exact (summable_nat_add_iff (N₀ k γ)).mpr (summable_eigenvalue_mul_sq_of_h01 u0ε)

private def partialSumUxxFun (k γ : ℝ) (u0ε : H01Unit) (N : ℕ) (x : ℝ) : H1UnitDual :=
  ∑ j ∈ Finset.range N, modeSecondDeriv k γ u0ε j x • l2ToH1Dual (dirichletSineL2 j)

private lemma continuous_partialSumUxxFun (k γ : ℝ) (u0ε : H01Unit) (N : ℕ) :
    Continuous (partialSumUxxFun k γ u0ε N) := by
  have := continuous_modeSecondDeriv k γ u0ε
  unfold partialSumUxxFun; fun_prop

private def partialSumUxx (k γ : ℝ) (u0ε : H01Unit) (N : ℕ) :
    Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_unitInterval_of_continuous (continuous_partialSumUxxFun k γ u0ε N)).toLp
    (partialSumUxxFun k γ u0ε N)

private lemma norm_innerSL_comp_h1GradL_le (g : UnitIntervalL2) :
    ‖(innerSL ℝ g).comp h1GradL‖ ≤ ‖g‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm g (h1GradL v)).trans ?_
  rw [h1GradL_apply]
  exact mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_gradient_le v) (norm_nonneg g)

private lemma abs_cos_sub_dirichletCosineFun_le {k γ : ℝ} {j : ℕ} (hj : N₀ k γ ≤ j)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x) - dirichletCosineFun j x| ≤
      Real.sqrt 2 * k ^ 2 / (((j : ℝ) + 1) * Real.pi) := by
  have hB := (mem_setB_iff k γ j).mp (mem_setB_of_ge_N₀ hj)
  let a : ℝ := ((j : ℝ) + 1) * Real.pi
  let b : ℝ := Real.sqrt (eigenFreq k j)
  have ha_pos : 0 < a := by positivity
  have hb_nn : 0 ≤ b := Real.sqrt_nonneg _
  have hab_diff : (a - b) * (a + b) = k ^ 2 := by
    have ha2 : a ^ 2 = dirichletEigenvalue j := by
      dsimp [a]; rw [dirichletEigenvalue_def]
    have hb2 : b ^ 2 = eigenFreq k j := Real.sq_sqrt hB.1.le
    rw [show (a - b) * (a + b) = a ^ 2 - b ^ 2 by ring, ha2, hb2, eigenFreq_def]
    ring
  have hab_le : |b - a| ≤ k ^ 2 / a := by
    have hab_pos : 0 < a + b := by linarith
    have hba_nn : 0 ≤ a - b := by
      rw [← mul_nonneg_iff_left_nonneg_of_pos hab_pos, hab_diff]; positivity
    rw [abs_sub_comm, abs_of_nonneg hba_nn]
    calc
      a - b = k ^ 2 / (a + b) := (eq_div_iff hab_pos.ne').mpr hab_diff
      _ ≤ k ^ 2 / a := div_le_div_of_nonneg_left (sq_nonneg k) ha_pos (by linarith)
  rw [dirichletCosineFun_def, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  calc
    Real.sqrt 2 * |Real.cos (b * x) - Real.cos (a * x)|
        ≤ Real.sqrt 2 * |b * x - a * x| :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (Real.sqrt_nonneg 2)
    _ = Real.sqrt 2 * (|b - a| * |x|) := by rw [← sub_mul, abs_mul]
    _ ≤ Real.sqrt 2 * ((k ^ 2 / a) * 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
        refine mul_le_mul hab_le ?_ (abs_nonneg x) (by positivity)
        rw [abs_of_nonneg hx.1]; exact hx.2
    _ = Real.sqrt 2 * k ^ 2 / (((j : ℝ) + 1) * Real.pi) := by dsimp [a]; ring

private lemma tendsto_bdry_tail_lp (k γ : ℝ) (u0ε : H01Unit) (α : ℕ → ℝ)
    (hα : ∀ j, (α j) ^ 2 = (dualModeCoeff k u0ε j) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₁ ≥ N₀ k γ, ∀ N M : ℕ, N₁ ≤ N → N ≤ M →
      ‖(memLp_unitInterval_of_continuous (show Continuous fun x ↦
          ∑ j ∈ Finset.Ico N M, α j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))
        from by fun_prop)).toLp
        (fun x ↦ ∑ j ∈ Finset.Ico N M,
          α j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x)))‖ < ε := by
  have hsum_α2 : Summable fun j : ℕ ↦ (α j) ^ 2 := by
    simpa only [hα] using summable_dualModeCoeff_sq k γ u0ε
  have hsum_inv2 : Summable fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹ := by
    have hs := Real.summable_nat_rpow_inv.mpr one_lt_two
    rw [← summable_nat_add_iff 1] at hs
    refine hs.congr fun j ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  let remCoeff : ℕ → ℝ := fun j ↦ |α j| * (Real.sqrt 2 * k ^ 2 / (((j : ℝ) + 1) * Real.pi))
  have hsum_rem : Summable remCoeff := by
    have hdom : Summable fun j : ℕ ↦
        (Real.sqrt 2 * k ^ 2 / Real.pi) * ((α j) ^ 2 + (((j : ℝ) + 1) ^ 2)⁻¹) :=
      (hsum_α2.add hsum_inv2).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hdom
    have hmul_le : |α j| / ((j : ℝ) + 1) ≤ (α j) ^ 2 + (((j : ℝ) + 1) ^ 2)⁻¹ := by
      have h2 := two_mul_le_add_sq (|α j|) (((j : ℝ) + 1)⁻¹)
      rw [sq_abs, inv_pow] at h2
      rw [div_eq_mul_inv]
      linarith [mul_nonneg (abs_nonneg (α j))
        (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1))]
    have hrew : remCoeff j = (Real.sqrt 2 * k ^ 2 / Real.pi) * (|α j| / ((j : ℝ) + 1)) := by
      dsimp [remCoeff]
      have hne1 : ((j : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hne1, Real.pi_ne_zero]
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hmul_le (by positivity)
  obtain ⟨Na, hNa⟩ := summable_tail_bound (fun _ ↦ sq_nonneg _) hsum_α2
    (sq_pos_of_pos (half_pos hε))
  obtain ⟨Nb, hNb⟩ := summable_tail_bound (fun _ ↦ by positivity) hsum_rem (half_pos hε)
  refine ⟨max (N₀ k γ) (max Na Nb), le_max_left _ _, fun N M hN hNM ↦ ?_⟩
  have hN0 : N₀ k γ ≤ N := (le_max_left _ _).trans hN
  have hNaN : Na ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hNbN : Nb ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  let fMain : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Ico N M, α j * dirichletCosineFun j x
  let fRem : ℝ → ℝ := fun x ↦ ∑ j ∈ Finset.Ico N M,
    α j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x) - dirichletCosineFun j x)
  have hfMain_c : Continuous fMain := by
    have := fun j ↦ (contDiff_dirichletCosineFun j).continuous; fun_prop
  have hfRem_c : Continuous fRem := by
    have := fun j ↦ (contDiff_dirichletCosineFun j).continuous; fun_prop
  have hmMain := memLp_unitInterval_of_continuous hfMain_c
  have hmRem := memLp_unitInterval_of_continuous hfRem_c
  let hmSum := memLp_unitInterval_of_continuous (show Continuous fun x ↦
    ∑ j ∈ Finset.Ico N M, α j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))
    from by fun_prop)
  have hsplit : hmSum.toLp (fun x ↦ ∑ j ∈ Finset.Ico N M,
        α j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))) =
      hmMain.toLp fMain + hmRem.toLp fRem := by
    apply Lp.ext
    filter_upwards [hmSum.coeFn_toLp, hmMain.coeFn_toLp, hmRem.coeFn_toLp,
      Lp.coeFn_add (hmMain.toLp fMain) (hmRem.toLp fRem)] with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]
    simp only [fMain, fRem, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hMain_eq : hmMain.toLp fMain = ∑ j ∈ Finset.Ico N M, α j • dirichletCosineL2 j := by
    apply Lp.ext
    have hae_each : ∀ j ∈ Finset.Ico N M,
        (fun x ↦ (α j • dirichletCosineL2 j : UnitIntervalL2) x) =ᵐ[
          MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ α j * dirichletCosineFun j x := fun j _ ↦ by
      filter_upwards [Lp.coeFn_smul (α j) (dirichletCosineL2 j), coeFn_dirichletCosineL2 j]
        with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    filter_upwards [hmMain.coeFn_toLp, (ae_ball_iff (Finset.Ico N M).countable_toSet).mpr hae_each,
      coeFn_finset_sum_lp (Finset.Ico N M) (fun j ↦ α j • dirichletCosineL2 j)]
      with x h1 hx hsum
    rw [h1, hsum]
    exact (Finset.sum_congr rfl fun j hj ↦ hx j hj).symm
  have hMain_norm : ‖hmMain.toLp fMain‖ < ε / 2 := by
    rw [hMain_eq]
    have hsq := (norm_sum_smul_sq_of_orthonormal orthonormal_dirichletCosineL2
      (Finset.Ico N M) α).trans_lt (hNa N M hNaN hNM)
    nlinarith [norm_nonneg (∑ j ∈ Finset.Ico N M, α j • dirichletCosineL2 j), half_pos hε]
  have hRem_norm : ‖hmRem.toLp fRem‖ < ε / 2 := by
    have hae : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
        ‖fRem x‖ ≤ ∑ j ∈ Finset.Ico N M, remCoeff j := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left
        (abs_cos_sub_dirichletCosineFun_le (hN0.trans (Finset.mem_Ico.mp hj).1)
          (Ioo_subset_Icc_self hx))
        (abs_nonneg _)
    exact (norm_toLp_le_of_ae_bound hmRem (Finset.sum_nonneg fun _ _ ↦ by positivity)
      hae).trans_lt (hNb N M hNbN hNM)
  rw [hsplit]
  calc
    ‖hmMain.toLp fMain + hmRem.toLp fRem‖
        ≤ ‖hmMain.toLp fMain‖ + ‖hmRem.toLp fRem‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hMain_norm hRem_norm
    _ = ε := add_halves ε

private lemma cauchySeq_partialSumUxx (k γ : ℝ) (u0ε : H01Unit) :
    CauchySeq (partialSumUxx k γ u0ε) := by
  refine cauchySeq_of_norm_sub_lt fun ε hε ↦ ?_
  let d : ℕ → ℝ := dualModeCoeff k u0ε
  let α0 : ℕ → ℝ := fun j ↦ -d j
  let α1 : ℕ → ℝ := fun j ↦ d j * (-1 : ℝ) ^ (j + 1)
  have hα0 : ∀ j, (α0 j) ^ 2 = (d j) ^ 2 := fun j ↦ by simp [α0]
  have hα1 : ∀ j, (α1 j) ^ 2 = (d j) ^ 2 := fun j ↦ by
    dsimp [α1]; rw [mul_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]; simp
  obtain ⟨Nint, hNint⟩ := summable_tail_bound (fun _ ↦ sq_nonneg _)
    (summable_dualModeCoeff_sq k γ u0ε) (sq_pos_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 3)))
  have hpos0 : 0 < ε / (3 * (‖h1EvalZero‖ + 1)) := by positivity
  have hpos1 : 0 < ε / (3 * (‖h1EvalOne‖ + 1)) := by positivity
  obtain ⟨N0b, _, hN0b⟩ := tendsto_bdry_tail_lp k γ u0ε α0 hα0 hpos0
  obtain ⟨N1b, _, hN1b⟩ := tendsto_bdry_tail_lp k γ u0ε α1 hα1 hpos1
  refine ⟨max (N₀ k γ) (max Nint (max N0b N1b)), fun N M hN hNM ↦ ?_⟩
  have hN0 : N₀ k γ ≤ N := (le_max_left _ _).trans hN
  have hNint_le : Nint ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN0b_le : N0b ≤ N :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  have hN1b_le : N1b ≤ N :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN
  let fInt : ℝ → H1UnitDual := fun x ↦ ∑ j ∈ Finset.Ico N M,
    (-d j * Real.cos (Real.sqrt (eigenFreq k j) * x)) •
      ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL)
  let s0 : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Ico N M, α0 j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))
  let s1 : ℝ → ℝ := fun x ↦
    ∑ j ∈ Finset.Ico N M, α1 j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))
  have hfInt_c : Continuous fInt := by dsimp [fInt]; fun_prop
  have hs0_c : Continuous s0 := by dsimp [s0]; fun_prop
  have hs1_c : Continuous s1 := by dsimp [s1]; fun_prop
  have hmInt := memLp_unitInterval_of_continuous hfInt_c
  have hms0 := memLp_unitInterval_of_continuous hs0_c
  have hms1 := memLp_unitInterval_of_continuous hs1_c
  have hmf0 : MeasureTheory.MemLp (fun x ↦ s0 x • h1EvalZero) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuous (hs0_c.smul continuous_const)
  have hmf1 : MeasureTheory.MemLp (fun x ↦ s1 x • h1EvalOne) 2
      (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuous (hs1_c.smul continuous_const)
  have hsplit : partialSumUxx k γ u0ε M - partialSumUxx k γ u0ε N =
      hmInt.toLp fInt + hmf0.toLp (fun x ↦ s0 x • h1EvalZero) +
        hmf1.toLp (fun x ↦ s1 x • h1EvalOne) := by
    apply Lp.ext
    have hMfn : (partialSumUxx k γ u0ε M : ℝ → H1UnitDual) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] partialSumUxxFun k γ u0ε M :=
      (memLp_unitInterval_of_continuous (continuous_partialSumUxxFun k γ u0ε M)).coeFn_toLp
    have hNfn : (partialSumUxx k γ u0ε N : ℝ → H1UnitDual) =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] partialSumUxxFun k γ u0ε N :=
      (memLp_unitInterval_of_continuous (continuous_partialSumUxxFun k γ u0ε N)).coeFn_toLp
    filter_upwards [Lp.coeFn_sub (partialSumUxx k γ u0ε M) (partialSumUxx k γ u0ε N),
      hMfn, hNfn,
      Lp.coeFn_add (hmInt.toLp fInt + hmf0.toLp (fun x ↦ s0 x • h1EvalZero))
        (hmf1.toLp (fun x ↦ s1 x • h1EvalOne)),
      Lp.coeFn_add (hmInt.toLp fInt) (hmf0.toLp (fun x ↦ s0 x • h1EvalZero)),
      hmInt.coeFn_toLp, hmf0.coeFn_toLp, hmf1.coeFn_toLp]
      with x hsub hM hN' hadd1 hadd2 hI h0 h1
    rw [hsub, Pi.sub_apply, hM, hN', hadd1, Pi.add_apply, hadd2, Pi.add_apply, hI, h0, h1]
    have hdiff : partialSumUxxFun k γ u0ε M x - partialSumUxxFun k γ u0ε N x =
        ∑ j ∈ Finset.Ico N M,
          modeSecondDeriv k γ u0ε j x • l2ToH1Dual (dirichletSineL2 j) := by
      simp only [partialSumUxxFun]
      rw [← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
    rw [hdiff]
    have hterm : ∀ j ∈ Finset.Ico N M,
        modeSecondDeriv k γ u0ε j x • l2ToH1Dual (dirichletSineL2 j) =
          (-d j * Real.cos (Real.sqrt (eigenFreq k j) * x)) •
            ((innerSL ℝ (dirichletCosineL2 j)).comp h1GradL) +
          (α0 j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))) • h1EvalZero +
          (α1 j * (Real.sqrt 2 * Real.cos (Real.sqrt (eigenFreq k j) * x))) • h1EvalOne := by
      intro j hj
      rw [(mode_eq_cos_of_ge_N₀ u0ε (hN0.trans (Finset.mem_Ico.mp hj).1) x).2.2,
        l2ToH1Dual_dirichletSineL2, smul_smul]
      have hfac : -(coeff0 u0ε j * eigenFreq k j * Real.cos (Real.sqrt (eigenFreq k j) * x)) *
          (Real.sqrt (dirichletEigenvalue j))⁻¹ =
          -(d j * Real.cos (Real.sqrt (eigenFreq k j) * x)) := by
        dsimp [d, dualModeCoeff]; ring
      rw [hfac, smul_sub, smul_add, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
      dsimp [α0, α1]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
      · congr 1; ring
      · congr 1; ring
      · congr 1; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_smul, ← Finset.sum_smul]
  have hInt_norm : ‖hmInt.toLp fInt‖ < ε / 3 := by
    have hbound : ∀ x : ℝ, ‖fInt x‖ ≤ Real.sqrt (∑ j ∈ Finset.Ico N M, (d j) ^ 2) := fun x ↦ by
      have heq : fInt x =
          (innerSL ℝ (∑ j ∈ Finset.Ico N M,
            (-d j * Real.cos (Real.sqrt (eigenFreq k j) * x)) • dirichletCosineL2 j)).comp
            h1GradL := by
        ext v
        dsimp [fInt]
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply, smul_eq_mul, sum_inner, inner_smul_left, conj_trivial]
      rw [heq]
      refine (norm_innerSL_comp_h1GradL_le _).trans (Real.le_sqrt_of_sq_le ?_)
      rw [norm_sum_smul_sq_of_orthonormal orthonormal_dirichletCosineL2]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [mul_pow, neg_sq]
      have hcos : Real.cos (Real.sqrt (eigenFreq k j) * x) ^ 2 ≤ 1 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
          (Real.abs_cos_le_one (Real.sqrt (eigenFreq k j) * x)) 2
      nlinarith [sq_nonneg (d j)]
    have hle := norm_toLp_le_of_ae_bound hmInt (Real.sqrt_nonneg _) (Eventually.of_forall hbound)
    exact hle.trans_lt (Real.sqrt_lt' (by positivity) |>.mpr (hNint N M hNint_le hNM))
  have hf0_norm : ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ < ε / 3 := by
    have h1 := norm_toLp_smul_const_le hms0 h1EvalZero hmf0
    have h2 := hN0b N M hN0b_le hNM
    have hne : ‖h1EvalZero‖ + 1 ≠ 0 := by positivity
    calc
      ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ ≤ ‖h1EvalZero‖ * ‖hms0.toLp s0‖ := h1
      _ ≤ (‖h1EvalZero‖ + 1) * ‖hms0.toLp s0‖ := by gcongr; linarith
      _ < (‖h1EvalZero‖ + 1) * (ε / (3 * (‖h1EvalZero‖ + 1))) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 3 := by field_simp [hne]
  have hf1_norm : ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ < ε / 3 := by
    have h1 := norm_toLp_smul_const_le hms1 h1EvalOne hmf1
    have h2 := hN1b N M hN1b_le hNM
    have hne : ‖h1EvalOne‖ + 1 ≠ 0 := by positivity
    calc
      ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ ≤ ‖h1EvalOne‖ * ‖hms1.toLp s1‖ := h1
      _ ≤ (‖h1EvalOne‖ + 1) * ‖hms1.toLp s1‖ := by gcongr; linarith
      _ < (‖h1EvalOne‖ + 1) * (ε / (3 * (‖h1EvalOne‖ + 1))) :=
          mul_lt_mul_of_pos_left h2 (by positivity)
      _ = ε / 3 := by field_simp [hne]
  rw [hsplit]
  calc
    ‖hmInt.toLp fInt + hmf0.toLp (fun x ↦ s0 x • h1EvalZero) +
        hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖
        ≤ ‖hmInt.toLp fInt + hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ +
          ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ := norm_add_le _ _
    _ ≤ ‖hmInt.toLp fInt‖ + ‖hmf0.toLp (fun x ↦ s0 x • h1EvalZero)‖ +
          ‖hmf1.toLp (fun x ↦ s1 x • h1EvalOne)‖ := by gcongr; exact norm_add_le _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-! ### Passing to the Limit in `hasDeriv_u`, `hasWeakDeriv_ux`, and `weak_eq` -/

private lemma partialSumU_hasDeriv_eq_integral (k γ : ℝ) (u0ε : H01Unit) (N : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    h01ValL (partialSumU k γ u0ε N (proj01 x)) -
        h01ValL (partialSumU k γ u0ε N (proj01 0)) =
      ∫ t in (0 : ℝ)..x, partialSumUx k γ u0ε N (proj01 t) := by
  let f : ℝ → UnitIntervalL2 :=
    fun t ↦ ∑ j ∈ Finset.range N, modeVal k γ u0ε j t • dirichletSineL2 j
  let f' : ℝ → UnitIntervalL2 :=
    fun t ↦ ∑ j ∈ Finset.range N, modeDeriv k γ u0ε j t • dirichletSineL2 j
  have hf_der : ∀ t ∈ Set.uIcc (0 : ℝ) x, HasDerivAt f (f' t) t := fun t _ ↦ by
    simpa [f, f'] using HasDerivAt.fun_sum fun j _ ↦
      (hasDerivAt_modeVal k γ u0ε j t).smul_const (dirichletSineL2 j)
  have hf'_c : Continuous f' := by
    have := continuous_modeDeriv k γ u0ε; dsimp [f']; fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_der (hf'_c.intervalIntegrable 0 x)
  have hL : h01ValL (partialSumU k γ u0ε N (proj01 x)) = f x := by
    dsimp [partialSumU, f]
    rw [proj01_val_of_mem hx, map_sum]
    simp_rw [map_smul, h01ValL_dirichletSineH01]
  have h0 : h01ValL (partialSumU k γ u0ε N (proj01 0)) = f 0 := by
    dsimp [partialSumU, f]
    rw [proj01_val_of_mem (left_mem_Icc.mpr zero_le_one), map_sum]
    simp_rw [map_smul, h01ValL_dirichletSineH01]
  have hR : ∫ t in (0 : ℝ)..x, partialSumUx k γ u0ε N (proj01 t) = ∫ t in (0 : ℝ)..x, f' t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx.1] at ht
    simp [partialSumUx, proj01_val_of_mem ⟨ht.1, ht.2.trans hx.2⟩, f']
  rw [hL, h0, hR, hint]

private lemma partialSumUx_hasWeakDeriv (k γ : ℝ) (u0ε : H01Unit) (N : ℕ) :
    TauCeti.HasWeakLineDerivOn MeasureTheory.volume unitIntervalOpen
      (fun t ↦ l2ToH1Dual (partialSumUx k γ u0ε N (proj01 t)))
      (partialSumUxx k γ u0ε N : ℝ → H1UnitDual) 1 := by
  let F : ℝ → H1UnitDual := fun t ↦
    ∑ j ∈ Finset.range N, modeDeriv k γ u0ε j t • l2ToH1Dual (dirichletSineL2 j)
  have hF_c : Continuous F := by
    have := continuous_modeDeriv k γ u0ε; dsimp [F]; fun_prop
  have hF_der : ∀ x ∈ (unitIntervalOpen : Set ℝ),
      HasLineDerivAt ℝ F (partialSumUxxFun k γ u0ε N x) x 1 := fun x _ ↦ by
    have hder : HasDerivAt F (partialSumUxxFun k γ u0ε N x) x := by
      simpa [F, partialSumUxxFun] using HasDerivAt.fun_sum fun j _ ↦
        (hasDerivAt_modeDeriv k γ u0ε j x).smul_const
          (l2ToH1Dual (dirichletSineL2 j))
    simpa using hder.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hw := TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
    ((hF_c.locallyIntegrable (μ := MeasureTheory.volume)).locallyIntegrableOn
      (unitIntervalOpen : Set ℝ))
    (((continuous_partialSumUxxFun k γ u0ε N).locallyIntegrable
      (μ := MeasureTheory.volume)).locallyIntegrableOn (unitIntervalOpen : Set ℝ))
    hF_der
  have hae_u : F =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t ↦ l2ToH1Dual (partialSumUx k γ u0ε N (proj01 t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    simp [F, partialSumUx, proj01_val_of_mem (Ioo_subset_Icc_self ht), map_sum, map_smul]
  have hm := memLp_unitInterval_of_continuous (continuous_partialSumUxxFun k γ u0ε N)
  exact (hw.congr_ae hae_u).congr_ae_deriv hm.coeFn_toLp.symm

private lemma partialSum_weak_eq_zero (k γ : ℝ) (u0ε : H01Unit) (N : ℕ)
    (ψ : H01Unit) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    partialSumUxxFun k γ u0ε N x (h01InclL ψ) +
      ⟪h01GradL (partialSumU k γ u0ε N (proj01 x)), h01GradL ψ⟫ +
      ⟪operatorP k γ (h01ValL (partialSumU k γ u0ε N (proj01 x))), h01ValL ψ⟫ -
      k ^ 2 * ⟪h01ValL (partialSumU k γ u0ε N (proj01 x)), h01ValL ψ⟫ = 0 := by
  have hxI : x ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have h1 : partialSumUxxFun k γ u0ε N x (h01InclL ψ) =
      ∑ j ∈ Finset.range N,
        modeSecondDeriv k γ u0ε j x * ⟪dirichletSineL2 j, h01ValL ψ⟫ := by
    simp [partialSumUxxFun, l2ToH1Dual_apply, h1ValL_apply, h01InclL_apply, h01ValL_apply]
  have h2 : ⟪h01GradL (partialSumU k γ u0ε N (proj01 x)), h01GradL ψ⟫ =
      ∑ j ∈ Finset.range N, modeVal k γ u0ε j x *
        (dirichletEigenvalue j * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by
    simp only [partialSumU, ContinuousMap.coe_mk, proj01_val_of_mem hxI, map_sum, map_smul,
      h01GradL_dirichletSineH01, sum_inner, inner_smul_left, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (h01GradL ψ) (dirichletCosineL2 j), inner_h01Grad_dirichletCosineL2,
      show ⟪h01ValL ψ, dirichletSineL2 j⟫ =
        ⟪dirichletSineL2 j, h01ValL ψ⟫ from real_inner_comm _ _]
    have hsq := Real.mul_self_sqrt (dirichletEigenvalue_pos j).le
    calc
      modeVal k γ u0ε j x *
          (Real.sqrt (dirichletEigenvalue j) *
            (Real.sqrt (dirichletEigenvalue j) *
              ⟪dirichletSineL2 j, h01ValL ψ⟫))
          = modeVal k γ u0ε j x *
              ((Real.sqrt (dirichletEigenvalue j) *
                Real.sqrt (dirichletEigenvalue j)) *
                ⟪dirichletSineL2 j, h01ValL ψ⟫) := by ring
      _ = modeVal k γ u0ε j x *
            (dirichletEigenvalue j *
              ⟪dirichletSineL2 j, h01ValL ψ⟫) := by rw [hsq]
  have h3 : ⟪operatorP k γ (h01ValL (partialSumU k γ u0ε N (proj01 x))), h01ValL ψ⟫ =
      ∑ j ∈ Finset.range N, modeVal k γ u0ε j x *
        ((if 0 ≤ eigenFreq k j ∧ eigenFreq k j ≤ (Real.log γ) ^ 2 then
            -2 * eigenFreq k j
          else 0) * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by
    simp only [partialSumU, ContinuousMap.coe_mk, proj01_val_of_mem hxI, map_sum, map_smul,
      h01ValL_dirichletSineH01, operatorP_dirichletSineL2, sum_inner, inner_smul_left,
      conj_trivial]
  have h4 : k ^ 2 * ⟪h01ValL (partialSumU k γ u0ε N (proj01 x)), h01ValL ψ⟫ =
      ∑ j ∈ Finset.range N, modeVal k γ u0ε j x *
        (k ^ 2 * ⟪dirichletSineL2 j, h01ValL ψ⟫) := by
    simp only [partialSumU, ContinuousMap.coe_mk, proj01_val_of_mem hxI, map_sum, map_smul,
      h01ValL_dirichletSineH01, sum_inner, inner_smul_left, conj_trivial]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [modeSecondDeriv_eq_ode, weakSolution_ode_coeff_freq_def, eigenFreq_def]
  split_ifs <;> ring

/-! ### Main Existence and Unique-Existence Theorems -/

/-- Existence of a weak solution `(uε, uεx, uεxx)` satisfying `IsWeakSolution` to
`\eqref{reguHelm}` for all `k, γ : ℝ` and initial datum `u0ε : H01Unit`. -/
theorem exists_weakSolution (k γ : ℝ) (u0ε : H01Unit) :
    ∃ uε uεx uεxx, IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx := by
  obtain ⟨uε, huε⟩ := cauchySeq_tendsto_of_complete (cauchySeq_partialSumU k γ u0ε)
  obtain ⟨uεx, huεx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_partialSumUx k γ u0ε)
  obtain ⟨uεxx, huεxx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_partialSumUxx k γ u0ε)
  have hint_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      h01ValL (uε (proj01 t)) - h01ValL (uε (proj01 0)) =
        ∫ s in (0 : ℝ)..t, uεx (proj01 s) := by
    intro t ht
    have hLHS : Tendsto (fun N ↦
        h01ValL (partialSumU k γ u0ε N (proj01 t)) -
          h01ValL (partialSumU k γ u0ε N (proj01 0)))
        atTop (𝓝 (h01ValL (uε (proj01 t)) - h01ValL (uε (proj01 0)))) :=
      (h01ValL.continuous.tendsto _ |>.comp
        ((ContinuousMap.evalCLM ℝ (proj01 t)).continuous.tendsto _ |>.comp huε)).sub
        (h01ValL.continuous.tendsto _ |>.comp
          ((ContinuousMap.evalCLM ℝ (proj01 0)).continuous.tendsto _ |>.comp huε))
    have hRHS : Tendsto (fun N ↦ ∫ s in (0 : ℝ)..t, partialSumUx k γ u0ε N (proj01 s))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, uεx (proj01 s))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_norm_sub_tendsto_zero.mp huεx) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
      have hi1 : IntervalIntegrable (fun s ↦ partialSumUx k γ u0ε N (proj01 s))
          MeasureTheory.volume 0 t :=
        ((partialSumUx k γ u0ε N).continuous.comp continuous_projIcc).intervalIntegrable 0 t
      have hi2 : IntervalIntegrable (fun s ↦ uεx (proj01 s)) MeasureTheory.volume 0 t :=
        (uεx.continuous.comp continuous_projIcc).intervalIntegrable 0 t
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖partialSumUx k γ u0ε N (proj01 s) - uεx (proj01 s)‖ ≤
            ‖partialSumUx k γ u0ε N - uεx‖ := fun s _ ↦
        ContinuousMap.norm_coe_le_norm (partialSumUx k γ u0ε N - uεx) (proj01 s)
      have hlen : |t - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg ht.1]; exact ht.2
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
        (mul_le_of_le_one_right (norm_nonneg _) hlen)
    exact tendsto_nhds_unique hLHS
      (hRHS.congr fun N ↦ (partialSumU_hasDeriv_eq_integral k γ u0ε N ht).symm)
  refine ⟨uε, uεx, uεxx, ?_⟩
  refine
    { hasDeriv_u := fun x hx ↦ ?_
      hasWeakDeriv_ux := ?_
      weak_eq := fun ψ ↦ ?_
      init_val := ?_
      init_deriv := ?_ }
  · have hcont : Continuous fun t ↦ uεx (proj01 t) := uεx.continuous.comp continuous_projIcc
    have hder := ((hasDerivAt_const x (h01ValL (uε (proj01 0)))).add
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
    · exact ((l2ToH1Dual.continuous.comp (uεx.continuous.comp continuous_projIcc)).locallyIntegrable
        (μ := MeasureTheory.volume)).locallyIntegrableOn _
    · exact IntegrableOn.locallyIntegrableOn (s := (unitIntervalOpen : Set ℝ))
        (f := (uεxx : ℝ → H1UnitDual)) ((Lp.memLp uεxx).integrable one_le_two)
    · have heq : ∀ N : ℕ,
          ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (partialSumUx k γ u0ε N (proj01 x)) =
            -∫ x, (φ : ℝ → ℝ) x • (partialSumUxx k γ u0ε N : ℝ → H1UnitDual) x := fun N ↦
        (partialSumUx_hasWeakDeriv k γ u0ε N).integral_lineDeriv_smul_eq_neg_integral_smul φ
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
          ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (partialSumUx k γ u0ε N (proj01 x)))
          atTop (𝓝 (∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (uεx (proj01 x)))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp huεx).const_mul C₁)
          (fun _ ↦ norm_nonneg _) fun N ↦ ?_
        rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := MeasureTheory.volume) (Ω := unitIntervalOpen) φ 1,
          ← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
            (μ := MeasureTheory.volume) (Ω := unitIntervalOpen) φ 1]
        have hi1 : Integrable (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            l2ToH1Dual (partialSumUx k γ u0ε N (proj01 x)))
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
          ((hdφ_c.smul (l2ToH1Dual.continuous.comp
            ((partialSumUx k γ u0ε N).continuous.comp continuous_projIcc))).continuousOn
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        have hi2 : Integrable (fun x ↦ lineDeriv ℝ (φ : ℝ → ℝ) x 1 •
            l2ToH1Dual (uεx (proj01 x)))
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
          ((hdφ_c.smul (l2ToH1Dual.continuous.comp
            (uεx.continuous.comp continuous_projIcc))).continuousOn
            |>.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        rw [← integral_sub hi1 hi2]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ),
            ‖lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (partialSumUx k γ u0ε N (proj01 x)) -
              lineDeriv ℝ (φ : ℝ → ℝ) x 1 • l2ToH1Dual (uεx (proj01 x))‖ ≤
              C₁ * ‖partialSumUx k γ u0ε N - uεx‖ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [← smul_sub, ← map_sub, norm_smul]
          refine mul_le_mul (hC₁ x (Ioo_subset_Icc_self hx)) ?_ (norm_nonneg _) hC₁_nn
          refine (ContinuousLinearMap.le_opNorm l2ToH1Dual _).trans ?_
          have hdiff : ‖partialSumUx k γ u0ε N (proj01 x) - uεx (proj01 x)‖ ≤
              ‖partialSumUx k γ u0ε N - uεx‖ :=
            ContinuousMap.norm_coe_le_norm (partialSumUx k γ u0ε N - uεx) (proj01 x)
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
          -∫ x, (φ : ℝ → ℝ) x • (partialSumUxx k γ u0ε N : ℝ → H1UnitDual) x)
          atTop (𝓝 (-∫ x, (φ : ℝ → ℝ) x • (uεxx : ℝ → H1UnitDual) x)) := by
        refine Tendsto.neg ?_
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp huεxx).const_mul C₀)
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
        rw [← integral_sub (h_int (partialSumUxx k γ u0ε N)) (h_int uεxx)]
        have hsub_ae : (fun x ↦ (φ : ℝ → ℝ) x •
              (partialSumUxx k γ u0ε N : ℝ → H1UnitDual) x -
              (φ : ℝ → ℝ) x • (uεxx : ℝ → H1UnitDual) x) =ᵐ[
              MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)]
            fun x ↦ (φ : ℝ → ℝ) x • ((partialSumUxx k γ u0ε N - uεxx :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x := by
          filter_upwards [Lp.coeFn_sub (partialSumUxx k γ u0ε N) uεxx] with x hx
          rw [hx, Pi.sub_apply, smul_sub]
        rw [integral_congr_ae hsub_ae]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hbound_ae : ∀ᵐ x ∂MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ),
            ‖(φ : ℝ → ℝ) x • ((partialSumUxx k γ u0ε N - uεxx :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x‖ ≤
            C₀ * ‖((partialSumUxx k γ u0ε N - uεxx :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x‖ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (hC₀ x (Ioo_subset_Icc_self hx)) (norm_nonneg _)
        have hInt_norm : Integrable (fun x ↦ C₀ * ‖((partialSumUxx k γ u0ε N - uεxx :
              Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) :
              ℝ → H1UnitDual) x‖)
            (MeasureTheory.volume.restrict (unitIntervalOpen : Set ℝ)) :=
          ((Lp.memLp (partialSumUxx k γ u0ε N - uεxx)).integrable one_le_two).norm.const_mul C₀
        have hmono := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
          hInt_norm hbound_ae
        rw [integral_const_mul] at hmono
        exact hmono.trans (mul_le_mul_of_nonneg_left (integral_norm_lp_le_norm _) hC₀_nn)
      exact tendsto_nhds_unique hLHS (hRHS.congr fun N ↦ (heq N).symm)
  · have him : TendstoInMeasure (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))
        (fun N ↦ (partialSumUxx k γ u0ε N : ℝ → H1UnitDual)) atTop (uεxx : ℝ → H1UnitDual) :=
      MeasureTheory.tendstoInMeasure_of_tendsto_Lp huεxx
    obtain ⟨ns, hns_mono, hns⟩ := him.exists_seq_tendsto_ae
    have hae_fn : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1), ∀ N : ℕ,
        (partialSumUxx k γ u0ε N : ℝ → H1UnitDual) x = partialSumUxxFun k γ u0ε N x :=
      ae_all_iff.mpr fun N ↦
        (memLp_unitInterval_of_continuous (continuous_partialSumUxxFun k γ u0ε N)).coeFn_toLp
    filter_upwards [hns, hae_fn, ae_restrict_mem measurableSet_Ioo] with x hx_t hfn hx_Ioo
    have ht1 : Tendsto (fun m ↦ partialSumUxxFun k γ u0ε (ns m) x (h01InclL ψ))
        atTop (𝓝 ((uεxx : ℝ → H1UnitDual) x (h01InclL ψ))) := by
      have h := ((ContinuousLinearMap.apply ℝ ℝ (h01InclL ψ)).continuous.tendsto _).comp hx_t
      refine h.congr' (Eventually.of_forall fun m ↦ ?_)
      dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply]
      rw [hfn (ns m)]
    have hu_pt : Tendsto (fun m ↦ partialSumU k γ u0ε (ns m) (proj01 x))
        atTop (𝓝 (uε (proj01 x))) :=
      (((ContinuousMap.evalCLM ℝ (proj01 x)).continuous.tendsto _).comp huε).comp
        hns_mono.tendsto_atTop
    have ht2 : Tendsto (fun m ↦ ⟪h01GradL (partialSumU k γ u0ε (ns m) (proj01 x)), h01GradL ψ⟫)
        atTop (𝓝 ⟪h01GradL (uε (proj01 x)), h01GradL ψ⟫) :=
      ((h01GradL.continuous.tendsto _).comp hu_pt).inner tendsto_const_nhds
    have ht3 : Tendsto (fun m ↦
          ⟪operatorP k γ (h01ValL (partialSumU k γ u0ε (ns m) (proj01 x))), h01ValL ψ⟫)
        atTop (𝓝 ⟪operatorP k γ (h01ValL (uε (proj01 x))), h01ValL ψ⟫) :=
      (((operatorP k γ).continuous.tendsto _).comp
        ((h01ValL.continuous.tendsto _).comp hu_pt)).inner tendsto_const_nhds
    have ht4 : Tendsto (fun m ↦
          k ^ 2 * ⟪h01ValL (partialSumU k γ u0ε (ns m) (proj01 x)), h01ValL ψ⟫)
        atTop (𝓝 (k ^ 2 * ⟪h01ValL (uε (proj01 x)), h01ValL ψ⟫)) :=
      tendsto_const_nhds.mul (((h01ValL.continuous.tendsto _).comp hu_pt).inner tendsto_const_nhds)
    have hsum_t := ((ht1.add ht2).add ht3).sub ht4
    have hzero : (fun m ↦
        partialSumUxxFun k γ u0ε (ns m) x (h01InclL ψ) +
          ⟪h01GradL (partialSumU k γ u0ε (ns m) (proj01 x)), h01GradL ψ⟫ +
          ⟪operatorP k γ (h01ValL (partialSumU k γ u0ε (ns m) (proj01 x))), h01ValL ψ⟫ -
          k ^ 2 * ⟪h01ValL (partialSumU k γ u0ε (ns m) (proj01 x)), h01ValL ψ⟫) = fun _ ↦ 0 :=
      funext fun m ↦ partialSum_weak_eq_zero k γ u0ε (ns m) ψ hx_Ioo
    rw [hzero] at hsum_t
    exact sub_eq_zero.mp (tendsto_nhds_unique hsum_t tendsto_const_nhds)
  · have hlim := ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr zero_le_one⟩).continuous.tendsto
      _).comp huε
    change Tendsto (fun N ↦ partialSumU k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩) atTop
      (𝓝 (uε ⟨0, left_mem_Icc.mpr zero_le_one⟩)) at hlim
    exact congrArg h01InclL (tendsto_nhds_unique hlim (tendsto_partialSumU_zero k γ u0ε))
  · have hlim := ((ContinuousMap.evalCLM ℝ ⟨0, left_mem_Icc.mpr zero_le_one⟩).continuous.tendsto
      _).comp huεx
    change Tendsto (fun N ↦ partialSumUx k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩) atTop
      (𝓝 (uεx ⟨0, left_mem_Icc.mpr zero_le_one⟩)) at hlim
    have hzero : (fun N ↦ partialSumUx k γ u0ε N ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
        fun _ ↦ 0 := by
      ext N; simp [partialSumUx, modeDeriv_zero]
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Theorem 3, repaired for `u0ε : H01Unit`: for every `k, γ : ℝ` and
`u0ε : H01Unit`, there exists a unique weak solution `(uε, uεx, uεxx)` satisfying
`IsWeakSolution k γ (h01InclL u0ε) uε uεx uεxx`. -/
theorem existsUnique_weakSolution (k γ : ℝ) (u0ε : H01Unit) :
    ∃! sol : C(Set.Icc (0 : ℝ) 1, H01Unit) ×
      C(Set.Icc (0 : ℝ) 1, UnitIntervalL2) ×
      Lp H1UnitDual 2 (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)),
      IsWeakSolution k γ (h01InclL u0ε) sol.1 sol.2.1 sol.2.2 := by
  obtain ⟨uε, uεx, uεxx, hsol⟩ := exists_weakSolution k γ u0ε
  refine ⟨(uε, uεx, uεxx), hsol, ?_⟩
  rintro ⟨v, vx, vxx⟩ hv
  obtain ⟨h1, h2, h3⟩ := weakSolution_unique hv hsol
  exact Prod.ext h1 (Prod.ext h2 h3)

end Papers.arxiv_2206_11323
