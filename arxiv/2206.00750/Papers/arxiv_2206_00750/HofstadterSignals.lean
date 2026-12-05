module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Papers.arxiv_2206_00750.Defs
public import Papers.arxiv_2206_00750.ReplacementWeyl
public import Papers.arxiv_2206_00750.HofstadterNarayana

import Mathlib.Data.Nat.Find

/-!
# Circle Signals and Modular Equidistribution of Hofstadter's $H$ Sequence

This module formalizes Corollaries 4.4, 4.5, and 4.6 and the $\mathbb{Q}[\alpha]$ scaled-copies
remark of Rodrigo Angelo's *"A hidden signal in Hofstadter's $H$ sequence"* (`arXiv:2206.00750v1`):

## Main declarations

- `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterH`: Corollary 4.4, proving
  weak convergence of the empirical circle measures of $\beta H(n) \bmod 1$ for every
  $\beta \in \mathbb{R}$.
- `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterH_haar_of_notMem`: Corollary
  4.5, proving Haar equidistribution of $\beta H(n) \bmod 1$ whenever $\beta \notin
  \mathbb{Q}[\alpha]$.
- `Papers.arxiv_2206_00750.uniformDiscreteCircleMeasure`,
  `Papers.arxiv_2206_00750.tendsto_empiricalCircleMeasure_hofstadterH_div_nat`,
  `Papers.arxiv_2206_00750.tendsto_mod_hofstadterH`: Corollary 4.6, proving uniform distribution
  of $(H(n)/m) \bmod 1$ and $H(n) \bmod m$ for every modulus $m \ge 1$.
- `Papers.arxiv_2206_00750.exists_min_nat_mul_mem_adjoin_int`,
  `Papers.arxiv_2206_00750.hofstadterH_limitMeasure_mul_copies`: Section 4 remark showing that
  for $\beta \in \mathbb{Q}[\alpha]$ with minimal $m \ge 1$ such that $m\beta \in
  \mathbb{Z}[\alpha]$, the limit distribution of $\beta H(n) \bmod 1$ pushes forward under
  $x \mapsto m \cdot x$ to the limit distribution of $(m\beta)H(n) \bmod 1$, is $(1/m)$-translation
  invariant, and has Fourier moments supported on multiples of $m$.

## Source correspondence

Corresponds to `hofstadter_h.ver4.tex`, Corollaries 4.4–4.6
(lines 651–702).

## Formalization Notes

None in this module (in Corollary 4.6, $1 \le m$ is made explicit for modular equidistribution in
$\{0, \dots, m - 1\}$).
-/

@[expose] public section

open scoped ENNReal
open Filter MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2206_00750

private lemma int_eq_zero_of_abs_lt_half' {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz
  have : (-1 : ℤ) < z ∧ z < 1 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z), by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
  omega

lemma tendsto_weylSum_hofstadterH_of_mem {γ : ℝ}
    (hγ : γ ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)) :
    ∃ L : ℂ, Tendsto (weylSum (fun n ↦ γ * (hofstadterH n : ℝ))) atTop (𝓝 L) := by
  have hsum_shift : Summable (fun i ↦ Real.distInt (γ * ((genNarayanaShift 3 i : ℤ) : ℝ))) := by
    rw [← summable_nat_add_iff 1]
    simpa [genNarayanaShift_succ, narayana_def] using
      summable_distInt_narayana_of_mem_adjoin hγ
  have heq : weylSum (fun n ↦ γ * (hofstadterH n : ℝ)) =
      weylSum (fun n ↦ γ *
        (replacementSeq narayana (fun k ↦ (genNarayanaShift 3 k : ℤ)) n : ℝ)) := by
    ext n; simp [hofstadterH_eq_replacementSeq, realCast_replacementSeqNat]
  rw [heq]
  exact tendsto_weylSum_replacementSeq_of_summable (isMildSignature_genNarayana (by omega))
    (fun k ↦ (genNarayanaShift 3 k : ℤ)) γ hsum_shift

lemma tendsto_weylSum_hofstadterH_zero_of_notMem {γ : ℝ}
    (hγ : γ ∉ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)) :
    Tendsto (weylSum (fun n ↦ γ * (hofstadterH n : ℝ))) atTop (𝓝 0) := by
  have hnot_nar : ¬ Tendsto (fun i ↦ Real.distInt (γ * (narayana i : ℝ))) atTop (𝓝 0) :=
    fun hlim ↦ hγ (mem_adjoin_of_tendsto_distInt_narayana hlim)
  have hnot_shift :
      ¬ Tendsto (fun i ↦ Real.distInt (γ * ((genNarayanaShift 3 i : ℤ) : ℝ))) atTop (𝓝 0) := by
    intro hlim; apply hnot_nar
    simpa [genNarayanaShift_succ, narayana_def] using (tendsto_add_atTop_iff_nat 1).mpr hlim
  have heq : weylSum (fun n ↦ γ * (hofstadterH n : ℝ)) =
      weylSum (fun n ↦ γ *
        (replacementSeq narayana (fun k ↦ (genNarayanaShift 3 k : ℤ)) n : ℝ)) := by
    ext n; simp [hofstadterH_eq_replacementSeq, realCast_replacementSeqNat]
  rw [heq]
  exact tendsto_weylSum_replacementSeq_zero_of_not_tendsto (isMildSignature_genNarayana (by omega))
    (fun k ↦ (genNarayanaShift 3 k : ℤ)) γ hnot_shift

/-- **Corollary 4.4 (`arXiv:2206.00750v1`)**: for every real number $\beta \in \mathbb{R}$, the
empirical circle measures $\frac{1}{n}\sum_{j=0}^{n-1} \delta(\beta H(j) \bmod 1)$ converge weakly
to a probability measure on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterH (β : ℝ) :
    ∃ μ : ProbabilityMeasure UnitAddCircle,
      Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ) := by
  classical
  refine (tendsto_probabilityMeasure_of_forall_fourier_tendsto _ fun d ↦ ?_).imp fun _ h ↦ h.1
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n _
    simp
  · have hweyl : ∃ L : ℂ,
        Tendsto (weylSum (fun n ↦ ((d : ℝ) * β) * (hofstadterH n : ℝ))) atTop (𝓝 L) := by
      by_cases hmem : (d : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ)
      · exact tendsto_weylSum_hofstadterH_of_mem hmem
      · exact ⟨0, tendsto_weylSum_hofstadterH_zero_of_notMem hmem⟩
    obtain ⟨L, hL⟩ := hweyl
    refine ⟨L, hL.congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_fourier_empiricalCircleMeasure _ _ (by omega : n ≠ 0)]
    congr 1; ext j; ring

/-- **Corollary 4.5 (`arXiv:2206.00750v1`)**: if $\beta \notin \mathbb{Q}[\alpha]$, then
$\beta H(n) \bmod 1$ is equidistributed on `UnitAddCircle`, i.e., its empirical measures converge
weakly to `AddCircle.haarAddCircle.toProbabilityMeasure`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterH_haar_of_notMem {β : ℝ}
    (hβ : β ∉ Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ)) :
    Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop
      (𝓝 AddCircle.haarAddCircle.toProbabilityMeasure) := by
  refine tendsto_haarAddCircle_of_forall_fourier_tendsto_zero _ fun d hd ↦ ?_
  have hnotZ : (d : ℝ) * β ∉ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) := by
    intro hmemZ; apply hβ
    have hmemQ : (d : ℝ) * β ∈ Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ) :=
      (Algebra.adjoin_le fun x hx ↦ Algebra.subset_adjoin hx :
        Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) ≤
          (Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ)).restrictScalars ℤ) hmemZ
    have hprod : algebraMap ℚ ℝ (d : ℚ)⁻¹ * ((d : ℝ) * β) ∈
        Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ) :=
      mul_mem (algebraMap_mem _ _) hmemQ
    have heq : algebraMap ℚ ℝ (d : ℚ)⁻¹ * ((d : ℝ) * β) = β := by
      simp only [eq_ratCast, Rat.cast_inv, Rat.cast_intCast]
      field_simp [Int.cast_ne_zero.mpr hd]
    rwa [heq] at hprod
  refine (tendsto_weylSum_hofstadterH_zero_of_notMem hnotZ).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [integral_fourier_empiricalCircleMeasure _ _ (by omega : n ≠ 0)]
  congr 1; ext j; ring

private lemma not_mem_adjoin_of_div_nat {m d : ℕ} (hd1 : 1 ≤ d) (hdm : d < m) :
    (d : ℝ) / (m : ℝ) ∉ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) := by
  intro hmem
  have hlim := tendsto_distInt_narayana_of_mem_adjoin hmem
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) (1 / (2 * (m : ℝ))) (by positivity)
  have hdvd_ev : ∀ k, N ≤ k → (m : ℤ) ∣ (d : ℤ) * (narayana k : ℤ) := fun k hk ↦ by
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def] at h1
    refine ⟨round (((d : ℝ) / (m : ℝ)) * (narayana k : ℝ)),
      sub_eq_zero.mp (int_eq_zero_of_abs_lt_half' ?_)⟩
    rw [show (((d : ℤ) * (narayana k : ℤ) -
          (m : ℤ) * round (((d : ℝ) / (m : ℝ)) * (narayana k : ℝ)) : ℤ) : ℝ) =
        (m : ℝ) * (((d : ℝ) / (m : ℝ)) * (narayana k : ℝ) -
          (round (((d : ℝ) / (m : ℝ)) * (narayana k : ℝ)) : ℝ)) by
      push_cast; field_simp [hm_pos.ne'],
      abs_mul, abs_of_pos hm_pos, ← lt_div_iff₀' hm_pos]
    convert h1 using 1; ring
  have hdvd_all : ∀ k : ℕ, (m : ℤ) ∣ (d : ℤ) * (narayana k : ℤ) := fun k ↦ by
    induction hd_k : N - k using Nat.strong_induction_on generalizing k with
    | ind r ih =>
      by_cases hk : N ≤ k
      · exact hdvd_ev k hk
      · have hrec : (d : ℤ) * (narayana k : ℤ) =
            (d : ℤ) * (narayana (k + 3) : ℤ) - (d : ℤ) * (narayana (k + 2) : ℤ) := by
          have h3 : (narayana (k + 3) : ℤ) = (narayana (k + 2) : ℤ) + (narayana k : ℤ) := by
            exact_mod_cast narayana_add_three k
          rw [h3]; ring
        rw [hrec]
        exact dvd_sub (ih (N - (k + 3)) (by omega) (k + 3) rfl)
          (ih (N - (k + 2)) (by omega) (k + 2) rfl)
  have hdvd0 := hdvd_all 0
  rw [narayana_zero, Nat.cast_one, mul_one] at hdvd0
  have := Int.le_of_dvd (by exact_mod_cast hd1) hdvd0
  omega

private lemma fourier_div_nat_eq_one_iff {m : ℕ} (hm : 1 ≤ m) (z : ℤ) :
    fourier 1 (((z : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) = 1 ↔ (m : ℤ) ∣ z := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  simp only [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
    Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨q, hq⟩; refine ⟨q, ?_⟩
    have hqR : (z : ℝ) / (m : ℝ) = (q : ℝ) := by
      have hmul : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h1 : (((z : ℝ) / (m : ℝ) : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
        apply mul_left_cancel₀ hmul
        simpa [mul_assoc, mul_comm, mul_left_comm] using hq
      exact Complex.ofReal_injective h1
    apply Int.cast_injective (α := ℝ); push_cast
    rw [div_eq_iff hm_pos.ne'] at hqR; linarith
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdiv : ((m : ℂ) * (q : ℂ) / (m : ℂ)) = (q : ℂ) := mul_div_cancel_left₀ _ hmC
    calc (2 : ℂ) * ↑Real.pi * Complex.I * ((↑((m : ℤ) * q) : ℝ) / (m : ℝ) : ℝ)
        = ((m : ℂ) * (q : ℂ) / (m : ℂ)) * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
      _ = (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by rw [hdiv]

private lemma sum_fourier_mod_eq_ite {m : ℕ} (hm : 1 ≤ m) (x r : ℕ) (hr : r < m) :
    (∑ d ∈ Finset.range m,
        fourier 1 (-(((d : ℝ) * (r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) *
          fourier 1 (((d : ℝ) * ((x : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle)) =
      if x % m = r then (m : ℂ) else 0 := by
  set w : ℂ := fourier 1 ((((x : ℤ) - (r : ℤ) : ℤ) / (m : ℝ) : ℝ) : UnitAddCircle)
  have hterm : ∀ d : ℕ,
      fourier 1 (-(((d : ℝ) * (r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) *
        fourier 1 (((d : ℝ) * ((x : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) = w ^ d := fun d ↦ by
    have hcoe_neg : (-(((d : ℝ) * (r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) =
        (((-((d : ℝ) * (r : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle)) := rfl
    rw [hcoe_neg]
    simp only [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one]
    rw [← Complex.exp_add]
    have hexp_w : w ^ d = Complex.exp ((d : ℂ) * (2 * Real.pi * Complex.I *
        ((((x : ℤ) - (r : ℤ) : ℤ) / (m : ℝ) : ℝ) : ℂ))) := by
      simp only [w, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
        ← Complex.exp_nat_mul]
    rw [hexp_w]; congr 1; push_cast; ring
  simp_rw [hterm]
  have hwm : w ^ m = 1 := by
    have hpow : w ^ m = fourier 1 (((((x : ℤ) - (r : ℤ)) * (m : ℤ) : ℤ) / (m : ℝ) : ℝ) :
        UnitAddCircle) := by
      simp only [w, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
        ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpow, fourier_div_nat_eq_one_iff hm]; exact dvd_mul_left _ _
  have hw1_iff : w = 1 ↔ x % m = r := by
    rw [fourier_div_nat_eq_one_iff hm]
    constructor
    · intro hdvd
      have hxr : (x : ℤ) % (m : ℤ) = (r : ℤ) % (m : ℤ) := Int.ModEq.eq (Int.modEq_iff_dvd.mpr
        (by simpa [dvd_sub_comm] using hdvd))
      have hr_mod : (r : ℤ) % (m : ℤ) = (r : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      have hx_mod : ((x % m : ℕ) : ℤ) = (r : ℤ) := by rw [Int.natCast_emod, hxr, hr_mod]
      exact_mod_cast hx_mod
    · intro hmod; refine ⟨(x / m : ℕ), ?_⟩; have := Nat.div_add_mod x m; omega
  split_ifs with hmod
  · rw [hw1_iff.mpr hmod]; simp
  · have hw_ne : w ≠ 1 := fun h ↦ hmod (hw1_iff.mp h)
    have hgs := geom_sum_mul w m; rw [hwm, sub_self] at hgs
    exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hw_ne)

/-- The uniform discrete probability measure on `UnitAddCircle` supported at
$\{0/m, 1/m, \dots, (m - 1)/m\}$ for $m \ge 1$. -/
noncomputable def uniformDiscreteCircleMeasure (m : ℕ) (hm : 1 ≤ m) :
    ProbabilityMeasure UnitAddCircle :=
  have : IsProbabilityMeasure
      (((m : ℝ≥0∞)⁻¹) • Measure.sum (fun r : Fin m ↦
          Measure.dirac (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle))) :=
    IsProbabilityMeasure.mk (by
      simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega : m ≠ 0))
        (ENNReal.natCast_ne_top m)])
  (((m : ℝ≥0∞)⁻¹) • Measure.sum (fun r : Fin m ↦
      Measure.dirac (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle))).toProbabilityMeasure

@[simp]
lemma coe_uniformDiscreteCircleMeasure (m : ℕ) (hm : 1 ≤ m) :
    (uniformDiscreteCircleMeasure m hm : Measure UnitAddCircle) =
      ((m : ℝ≥0∞)⁻¹) • Measure.sum (fun r : Fin m ↦
        Measure.dirac (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) := rfl

/-- **Corollary 4.6 (weak convergence of $(H(n) / m) \bmod 1$, `arXiv:2206.00750v1`)**: for every
$m \ge 1$, the empirical measures of $(H(n) / m) \bmod 1$ converge weakly to the uniform discrete
probability measure `uniformDiscreteCircleMeasure m hm` supported at
$\{0/m, 1/m, \dots, (m - 1)/m\}$ on `UnitAddCircle`. -/
theorem tendsto_empiricalCircleMeasure_hofstadterH_div_nat {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (empiricalCircleMeasure (fun n ↦ (hofstadterH n : ℝ) / (m : ℝ))) atTop
      (𝓝 (uniformDiscreteCircleMeasure m hm)) := by
  rw [MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto]
  intro d
  have hdisc_int :
      ∫ x, (fourier d x : ℂ) ∂(uniformDiscreteCircleMeasure m hm : Measure UnitAddCircle) =
        if (m : ℤ) ∣ d then 1 else 0 := by
    rw [coe_uniformDiscreteCircleMeasure, integral_smul_measure, integral_sum_measure,
      tsum_fintype, Fin.sum_univ_eq_sum_range (fun r : ℕ ↦
        ∫ x, (fourier d x : ℂ) ∂Measure.dirac (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) m]
    · have hsum : (∑ r ∈ Finset.range m,
          ∫ x, (fourier d x : ℂ) ∂Measure.dirac (((r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)) =
          ∑ r ∈ Finset.range m,
            ((fourier 1 (((d : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle) : ℂ)) ^ r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_dirac]
        simp only [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
          ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast]
      set z : ℂ := fourier 1 (((d : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle)
      have hz_iff : z = 1 ↔ (m : ℤ) ∣ d := fourier_div_nat_eq_one_iff hm d
      have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      split_ifs with hdvd
      · rw [hz_iff.mpr hdvd]
        simp [hmC]
      · have hzne : z ≠ 1 := fun h ↦ hdvd (hz_iff.mp h)
        have hzm : z ^ m = 1 := by
          have hpow : z ^ m = fourier 1 ((((d : ℤ) * (m : ℤ) : ℤ) / (m : ℝ) : ℝ) :
              UnitAddCircle) := by
            simp only [z, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
              ← Complex.exp_nat_mul]
            congr 1; push_cast; ring
          rw [hpow, fourier_div_nat_eq_one_iff hm]; exact dvd_mul_left _ _
        have hgs := geom_sum_mul z m; rw [hzm, sub_self] at hgs
        rw [(mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hzne), mul_zero]
    · exact (map_continuous (fourier d)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [hdisc_int]
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_fourier_empiricalCircleMeasure _ _ (by omega), weylSum_of_ne_zero _ (by omega)]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hterm1 : ∀ j : ℕ,
        fourier 1 ((((m * q : ℤ) : ℝ) * ((hofstadterH j : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) =
          1 := fun j ↦ by
      have heq : ((m * q : ℤ) : ℝ) * ((hofstadterH j : ℝ) / (m : ℝ)) =
          ((q * (hofstadterH j : ℤ) : ℤ) : ℝ) := by push_cast; field_simp [hm_pos.ne']
      simp only [heq, fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one,
        Complex.exp_eq_one_iff]
      exact ⟨q * (hofstadterH j : ℤ), by push_cast; ring⟩
    simp only [hterm1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact (one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega : n ≠ 0) : (n : ℂ) ≠ 0)).symm
  · set r : ℕ := (d % (m : ℤ)).toNat
    have hr_lt : r < m := by
      have := Int.emod_nonneg d (by omega : (m : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos d (by omega : (0 : ℤ) < m)
      omega
    have hdr_eq : (d : ℤ) = (m : ℤ) * (d / (m : ℤ)) + (r : ℤ) := by
      have := Int.emod_nonneg d (by omega : (m : ℤ) ≠ 0)
      have := Int.mul_ediv_add_emod d (m : ℤ)
      have := Int.toNat_of_nonneg (a := d % (m : ℤ)) (by omega)
      omega
    have hr1 : 1 ≤ r := by
      by_contra hr0; apply hdvd
      rw [hdr_eq, show (r : ℤ) = 0 by omega, add_zero]; exact dvd_mul_right _ _
    have hweyl := tendsto_weylSum_hofstadterH_zero_of_notMem (not_mem_adjoin_of_div_nat hr1 hr_lt)
    refine hweyl.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [integral_fourier_empiricalCircleMeasure _ _ (by omega),
      weylSum_of_ne_zero _ (by omega), weylSum_of_ne_zero _ (by omega)]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    simp only [fourier_coe_apply, Int.cast_one, Complex.ofReal_one, mul_one, div_one]
    have hdiff_int : ((r : ℝ) / (m : ℝ) * (hofstadterH j : ℝ) -
        (d : ℝ) * ((hofstadterH j : ℝ) / (m : ℝ))) =
        -((d / (m : ℤ) * (hofstadterH j : ℤ) : ℤ) : ℝ) := by
      have hdrR : (d : ℝ) = (m : ℝ) * ((d / (m : ℤ) : ℤ) : ℝ) + (r : ℝ) := by
        exact_mod_cast hdr_eq
      rw [hdrR]; push_cast; field_simp [hm_pos.ne']; ring
    have hexp_eq : Complex.exp (2 * Real.pi * Complex.I *
          (((r : ℝ) / (m : ℝ) * (hofstadterH j : ℝ) : ℝ) : ℂ)) /
        Complex.exp (2 * Real.pi * Complex.I *
          (((d : ℝ) * ((hofstadterH j : ℝ) / (m : ℝ)) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_sub, Complex.exp_eq_one_iff]
      refine ⟨-(d / (m : ℤ) * (hofstadterH j : ℤ)), ?_⟩
      rw [← mul_sub, ← Complex.ofReal_sub, hdiff_int]; push_cast; ring
    exact eq_of_div_eq_one hexp_eq

/-- **Corollary 4.6 (`arXiv:2206.00750v1`)**: for every modulus $m \ge 1$ and every residue
$r < m$, the sequence $H(n) \bmod m$ is uniformly distributed in $\{0, 1, \dots, m - 1\}$. -/
theorem tendsto_mod_hofstadterH {m r : ℕ} (hm : 1 ≤ m) (hr : r < m) :
    Tendsto
      (fun N : ℕ ↦
        (((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (m : ℝ))) := by
  let c : ℕ → ℂ := fun d ↦
    fourier 1 (-(((d : ℝ) * (r : ℝ) / (m : ℝ) : ℝ) : UnitAddCircle))
  let W : ℕ → ℕ → ℂ := fun d N ↦
    weylSum (fun n ↦ ((d : ℝ) / (m : ℝ)) * (hofstadterH n : ℝ)) N
  have hfreq_eq : ∀ N : ℕ, 1 ≤ N →
      ((((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) / (N : ℝ) : ℂ) =
        (1 / (m : ℂ)) + (1 / (m : ℂ)) * ∑ d ∈ Finset.Ico 1 m, c d * W d N := by
    intro N hN
    have hN_ne : N ≠ 0 := by omega
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN_ne
    have hcard :
        ((((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) : ℂ) * (m : ℂ) =
          (N : ℂ) + (N : ℂ) * ∑ d ∈ Finset.Ico 1 m, c d * W d N := by
      have hsum :
          ((((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) : ℂ) * (m : ℂ) =
            ∑ n ∈ Finset.range N, ∑ d ∈ Finset.range m,
              c d *
                fourier 1 (((d : ℝ) * ((hofstadterH n : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) := by
        simp_rw [c, sum_fourier_mod_eq_ite hm _ r hr]; rw [← Finset.sum_filter]; simp [mul_comm]
      rw [hsum, Finset.sum_comm,
        show Finset.range m = insert 0 (Finset.Ico 1 m) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      have hd0 : (∑ x ∈ Finset.range N, c 0 *
          fourier 1 ((((0 : ℕ) : ℝ) * ((hofstadterH x : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle)) =
          (N : ℂ) := by
        have h1 : ∀ x ∈ Finset.range N, c 0 *
            fourier 1 ((((0 : ℕ) : ℝ) * ((hofstadterH x : ℝ) / (m : ℝ)) : ℝ) : UnitAddCircle) =
            1 := fun _ _ ↦ by simp [c]
        rw [Finset.sum_congr rfl h1]; simp
      rw [hd0]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [W]
      rw [weylSum_of_ne_zero _ hN_ne]
      simp_rw [show ∀ x : ℕ, ((d : ℝ) * ((hofstadterH x : ℝ) / (m : ℝ))) =
        ((d : ℝ) / (m : ℝ)) * (hofstadterH x : ℝ) from fun _ ↦ by ring]
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (N : ℂ), mul_assoc,
        ← mul_assoc _ (1 / (N : ℂ)), mul_one_div_cancel hNC, one_mul, Finset.mul_sum]
    calc ((((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) / (N : ℝ) : ℂ)
      _ = (((((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) : ℂ) *
            (m : ℂ)) / ((N : ℂ) * (m : ℂ)) := by push_cast; field_simp [hmC, hNC]
      _ = ((N : ℂ) + (N : ℂ) * ∑ d ∈ Finset.Ico 1 m, c d * W d N) / ((N : ℂ) * (m : ℂ)) := by
          rw [hcard]
      _ = (1 / (m : ℂ)) + (1 / (m : ℂ)) * ∑ d ∈ Finset.Ico 1 m, c d * W d N := by
          field_simp [hmC, hNC]
  have hsum_zero : Tendsto (fun N : ℕ ↦
      (1 / (m : ℂ)) + (1 / (m : ℂ)) * ∑ d ∈ Finset.Ico 1 m, c d * W d N)
      atTop (𝓝 (1 / (m : ℂ))) := by
    have hfin : Tendsto (fun N : ℕ ↦ ∑ d ∈ Finset.Ico 1 m, c d * W d N) atTop (𝓝 0) := by
      rw [← Finset.sum_const_zero]
      refine tendsto_finsetSum (Finset.Ico 1 m) fun d hd ↦ ?_
      rw [Finset.mem_Ico] at hd
      simpa using (tendsto_weylSum_hofstadterH_zero_of_notMem
        (not_mem_adjoin_of_div_nat hd.1 hd.2)).const_mul (c d)
    simpa using tendsto_const_nhds.add (hfin.const_mul (1 / (m : ℂ)))
  have hlimC : Tendsto (fun N : ℕ ↦
      ((((Finset.range N).filter (fun n ↦ hofstadterH n % m = r)).card : ℝ) / (N : ℝ) : ℂ))
      atTop (𝓝 (1 / (m : ℂ))) :=
    hsum_zero.congr'
      (by filter_upwards [eventually_ge_atTop 1] with N hN using (hfreq_eq N hN).symm)
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hlimC
  have h1m : (1 / (m : ℂ)).re = 1 / (m : ℝ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  simpa [Function.comp_def, h1m] using hre

/-- **Minimal denominator in $\mathbb{Q}[\alpha]$ (Section 4 remark)**:
for every $\beta \in \mathbb{Q}[\alpha]$ there exists a least positive natural number $m \ge 1$
such that $m\beta \in \mathbb{Z}[\alpha]$. -/
theorem exists_min_nat_mul_mem_adjoin_int {β : ℝ}
    (hβ : β ∈ Algebra.adjoin ℚ ({narayanaRoot} : Set ℝ)) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) ∧
      ∀ k : ℕ, 1 ≤ k → (k : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) → m ≤ k := by
  classical
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hβ
  obtain ⟨P, rfl⟩ := hβ
  let D : ℕ := P.support.prod fun i ↦ (P.coeff i).den
  have hD_pos : 1 ≤ D := Finset.prod_pos fun i _ ↦ (P.coeff i).pos
  have hD_mem : (D : ℝ) * aeval narayanaRoot P ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine sum_mem fun i hi ↦ ?_
    have hdvd : (P.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hcoeff : (D : ℝ) * (P.coeff i : ℝ) =
        (((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ) : ℤ) : ℝ) := by
      have hmul : ((D / (P.coeff i).den : ℕ) : ℝ) * ((P.coeff i).den : ℝ) = (D : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hq : ((P.coeff i).den : ℝ) * (P.coeff i : ℝ) = ((P.coeff i).num : ℝ) := by
        exact_mod_cast Rat.den_mul_eq_num (P.coeff i)
      calc (D : ℝ) * (P.coeff i : ℝ)
          = ((D / (P.coeff i).den : ℕ) : ℝ) * (((P.coeff i).den : ℝ) * (P.coeff i : ℝ)) := by
            rw [← hmul]; ring
        _ = ((D / (P.coeff i).den : ℕ) : ℝ) * ((P.coeff i).num : ℝ) := by rw [hq]
        _ = (((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ) : ℤ) : ℝ) := by
            rw [Int.cast_mul, Int.cast_natCast]; ring
    have hterm : (D : ℝ) * (algebraMap ℚ ℝ (P.coeff i) * narayanaRoot ^ i) =
        ((P.coeff i).num * ((D / (P.coeff i).den : ℕ) : ℤ)) • (narayanaRoot ^ i) := by
      rw [← mul_assoc, eq_ratCast, hcoeff, zsmul_eq_mul]
    rw [hterm]
    exact zsmul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) i) _
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) * aeval narayanaRoot P ∈
      Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) := ⟨D, hD_pos, hD_mem⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk1 hk_mem ↦ Nat.find_min' hex ⟨hk1, hk_mem⟩⟩

/-- **Section 4 scaled-copies remark (`arXiv:2206.00750v1`, lines 692–699)**:
if $\beta \in \mathbb{Q}[\alpha]$ and $m \ge 1$ is the smallest positive natural number with
$m\beta \in \mathbb{Z}[\alpha]$, then the limit distribution $\mu_\beta$ of $\beta H(n) \bmod 1$
and the limit distribution $\mu_{m\beta}$ of $(m\beta) H(n) \bmod 1$ satisfy:
1. $\widehat{\mu_\beta}(d) = \widehat{\mu_{m\beta}}(d/m)$ when $m \mid d$, and $0$ otherwise;
2. pushing $\mu_\beta$ forward under $x \mapsto m \cdot x$ yields $\mu_{m\beta}$;
3. $\mu_\beta$ is invariant under translation by $1 / m$ on `UnitAddCircle` (so it consists of
   $m$ consecutive scaled-down copies of $\mu_{m\beta}$). -/
theorem hofstadterH_limitMeasure_mul_copies {β : ℝ} {m : ℕ} (hm1 : 1 ≤ m)
    (hm_mem : (m : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ))
    (hm_min : ∀ k : ℕ, 1 ≤ k → (k : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) → m ≤ k)
    {μ_β μ_mβ : ProbabilityMeasure UnitAddCircle}
    (hμ_β : Tendsto (empiricalCircleMeasure (fun n ↦ β * (hofstadterH n : ℝ))) atTop (𝓝 μ_β))
    (hμ_mβ : Tendsto
      (empiricalCircleMeasure (fun n ↦ ((m : ℝ) * β) * (hofstadterH n : ℝ))) atTop (𝓝 μ_mβ)) :
    (∀ d : ℤ, ∫ x, fourier d x ∂(μ_β : Measure UnitAddCircle) =
      if (m : ℤ) ∣ d then ∫ x, fourier (d / (m : ℤ)) x ∂(μ_mβ : Measure UnitAddCircle)
      else 0) ∧
    Measure.map (fun x : UnitAddCircle ↦ (m : ℤ) • x) (μ_β : Measure UnitAddCircle) =
      (μ_mβ : Measure UnitAddCircle) ∧
    Measure.map (fun x : UnitAddCircle ↦ x + ((1 / (m : ℝ) : ℝ) : UnitAddCircle))
        (μ_β : Measure UnitAddCircle) =
      (μ_β : Measure UnitAddCircle) := by
  have hdvd_iff (d : ℤ) :
      (d : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) ↔ (m : ℤ) ∣ d := by
    constructor
    · intro hd_mem
      set g : ℕ := Int.gcd d (m : ℤ)
      have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero fun hg0 ↦ by
        have hm0 : (m : ℤ) = 0 := (Int.gcd_eq_zero_iff.mp hg0).2
        omega
      have hg_mem : (g : ℝ) * β ∈ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) := by
        have hbez : (g : ℝ) * β = (Int.gcdA d (m : ℤ)) • ((d : ℝ) * β) +
            (Int.gcdB d (m : ℤ)) • ((m : ℝ) * β) := by
          have h1 := congrArg (Int.cast : ℤ → ℝ) (Int.gcd_eq_gcd_ab d (m : ℤ))
          simp only [zsmul_eq_mul]; push_cast at h1 ⊢
          linear_combination β * h1
        rw [hbez]
        exact add_mem (zsmul_mem hd_mem _) (zsmul_mem hm_mem _)
      have hm_le : m ≤ g := hm_min g hg_pos hg_mem
      have hg_le : g ≤ m := Nat.le_of_dvd hm1 (by
        have hdvd := Int.gcd_dvd_right d (m : ℤ)
        exact_mod_cast Int.natCast_dvd.mp hdvd)
      have hgm : g = m := le_antisymm hg_le hm_le
      rw [← hgm]
      exact Int.gcd_dvd_left d (m : ℤ)
    · rintro ⟨q, rfl⟩
      rw [Int.cast_mul, Int.cast_natCast, mul_comm (m : ℝ) (q : ℝ), mul_assoc, ← zsmul_eq_mul]
      exact zsmul_mem hm_mem q
  have hfourier : ∀ d : ℤ, ∫ x, fourier d x ∂(μ_β : Measure UnitAddCircle) =
      if (m : ℤ) ∣ d then ∫ x, fourier (d / (m : ℤ)) x ∂(μ_mβ : Measure UnitAddCircle)
      else 0 := by
    intro d
    have hlim_β :=
      (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto.1 hμ_β) d
    split_ifs with hdvd
    · obtain ⟨q, rfl⟩ := hdvd
      have hq_eq : ((m : ℤ) * q) / (m : ℤ) = q :=
        Int.mul_ediv_cancel_left q (by omega : (m : ℤ) ≠ 0)
      rw [hq_eq]
      have hlim_mβ :=
        (MeasureTheory.ProbabilityMeasure.tendsto_iff_forall_integral_fourier_tendsto.1 hμ_mβ) q
      refine tendsto_nhds_unique hlim_β (hlim_mβ.congr' ?_)
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [integral_fourier_empiricalCircleMeasure _ _ (by omega),
        integral_fourier_empiricalCircleMeasure _ _ (by omega)]
      congr 1; ext j; push_cast; ring
    · have hnotZ : (d : ℝ) * β ∉ Algebra.adjoin ℤ ({narayanaRoot} : Set ℝ) :=
        fun hm_in ↦ hdvd ((hdvd_iff d).mp hm_in)
      have hweyl := (tendsto_weylSum_hofstadterH_zero_of_notMem hnotZ).congr' (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [show (fun j ↦ (d : ℝ) * β * (hofstadterH j : ℝ)) =
            fun j ↦ (d : ℝ) * (β * (hofstadterH j : ℝ)) from by ext j; ring,
          ← integral_fourier_empiricalCircleMeasure (fun j ↦ β * (hofstadterH j : ℝ)) d
          (by omega)])
      exact tendsto_nhds_unique hlim_β hweyl
  refine ⟨hfourier, ?_, ?_⟩
  · let φ : UnitAddCircle → UnitAddCircle := fun x ↦ (m : ℤ) • x
    have hφ_meas : Measurable φ := (continuous_zsmul (m : ℤ)).measurable
    have : IsProbabilityMeasure (Measure.map φ (μ_β : Measure UnitAddCircle)) := ⟨by
      rw [Measure.map_apply hφ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let ν : ProbabilityMeasure UnitAddCircle :=
      (Measure.map φ (μ_β : Measure UnitAddCircle)).toProbabilityMeasure
    have hν_eq : ν = μ_mβ := MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_fourier_eq
      fun d ↦ by
        rw [show (ν : Measure UnitAddCircle) = Measure.map φ (μ_β : Measure UnitAddCircle) from
            Measure.coe_toProbabilityMeasure _,
          integral_map hφ_meas.aemeasurable (map_continuous (fourier d)).aestronglyMeasurable]
        have hcomp : (fun x : UnitAddCircle ↦ fourier d (φ x)) =
            fun x : UnitAddCircle ↦ fourier ((m : ℤ) * d) x := by
          ext x
          simp only [φ, fourier_apply]
          congr 1
          rw [mul_comm, mul_zsmul]
        rw [hcomp, hfourier ((m : ℤ) * d)]
        simp [Int.mul_ediv_cancel_left d (by omega : (m : ℤ) ≠ 0)]
    exact congrArg (fun ρ : ProbabilityMeasure UnitAddCircle ↦ (ρ : Measure UnitAddCircle)) hν_eq
  · let ψ : UnitAddCircle → UnitAddCircle :=
      fun x ↦ x + ((1 / (m : ℝ) : ℝ) : UnitAddCircle)
    have hψ_meas : Measurable ψ := (continuous_id.add continuous_const).measurable
    have : IsProbabilityMeasure (Measure.map ψ (μ_β : Measure UnitAddCircle)) := ⟨by
      rw [Measure.map_apply hψ_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    let ν : ProbabilityMeasure UnitAddCircle :=
      (Measure.map ψ (μ_β : Measure UnitAddCircle)).toProbabilityMeasure
    have hν_eq : ν = μ_β := MeasureTheory.ProbabilityMeasure.ext_of_forall_integral_fourier_eq
      fun d ↦ by
        rw [show (ν : Measure UnitAddCircle) = Measure.map ψ (μ_β : Measure UnitAddCircle) from
            Measure.coe_toProbabilityMeasure _,
          integral_map hψ_meas.aemeasurable (map_continuous (fourier d)).aestronglyMeasurable]
        have hcomp : (fun x : UnitAddCircle ↦ fourier d (ψ x)) =
            fun x : UnitAddCircle ↦
              fourier d x * fourier d ((1 / (m : ℝ) : ℝ) : UnitAddCircle) := by
          ext x
          simp only [ψ, fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]
        rw [hcomp, integral_mul_const]
        by_cases hdvd : (m : ℤ) ∣ d
        · obtain ⟨q, rfl⟩ := hdvd
          have h1 : fourier ((m : ℤ) * q) ((1 / (m : ℝ) : ℝ) : UnitAddCircle) = 1 := by
            have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.exp_eq_one_iff]
            refine ⟨q, ?_⟩
            push_cast
            field_simp [hmC]
          rw [h1, mul_one]
        · rw [hfourier d]; simp [hdvd]
    exact congrArg (fun ρ : ProbabilityMeasure UnitAddCircle ↦ (ρ : Measure UnitAddCircle)) hν_eq

end Papers.arxiv_2206_00750
