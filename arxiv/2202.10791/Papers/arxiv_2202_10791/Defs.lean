module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Core Spaces, Fourier Transforms, and Time-Frequency Shifts for `arXiv:2202.10791`

This module defines the discrete lattice $\mathbb{Z}^n$, the unit torus $\mathbb{T}^n$, the
sequence spaces $\ell^p(\mathbb{Z}^n)$ and phase-space $L^p(\mathbb{Z}^n \times \mathbb{T}^n)$,
the discrete/torus Fourier transforms $\mathcal{F}_{\mathbb{Z}^n}$ and $\mathcal{F}_{\mathbb{T}^n}$
together with their $L^2$ Plancherel unitary equivalences, and the translation and modulation
operators $T_k$ and $M_w$ with their Fourier intertwiners.

## Main declarations

* `Papers.arxiv_2202_10791.Lat`, `Papers.arxiv_2202_10791.Torus`: $\mathbb{Z}^n$ and
  $\mathbb{T}^n$.
* `Papers.arxiv_2202_10791.ellP`, `Papers.arxiv_2202_10791.ell2`,
  `Papers.arxiv_2202_10791.phaseMeas`, `Papers.arxiv_2202_10791.PhaseLp`,
  `Papers.arxiv_2202_10791.L2Torus`: canonical sequence and phase-space $L^p$ spaces.
* `Papers.arxiv_2202_10791.eLpNorm_count_eq_tsum`,
  `Papers.arxiv_2202_10791.memLp_count_iff_memℓp`,
  `Papers.arxiv_2202_10791.eLpNorm_count_eq_ofReal_norm`: exact isometric bridge between `lp`
  and `eLpNorm` on `Measure.count`.
* `Papers.arxiv_2202_10791.fourierZn`, `Papers.arxiv_2202_10791.fourierTn`,
  `Papers.arxiv_2202_10791.fourierZnL2`, `Papers.arxiv_2202_10791.fourierTnL2`: Fourier
  transforms on $\mathbb{Z}^n$ and $\mathbb{T}^n$.
* `Papers.arxiv_2202_10791.transFun`, `Papers.arxiv_2202_10791.modFun`,
  `Papers.arxiv_2202_10791.transOp`, `Papers.arxiv_2202_10791.modOp`: translation and
  modulation operators and their Fourier intertwiners.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 1 (`main.tex:142-154`): $\ell^p(\mathbb{Z}^n)$, $L^p(\mathbb{T}^n)$,
    $\mathcal{F}_{\mathbb{Z}^n}$, $\mathcal{F}_{\mathbb{T}^n}$, $L^p(\mathbb{Z}^n \times \T^n)$.
  * Section 2 (`main.tex:168`): $T_k$ and $M_w$.
  * Section 5 (`main.tex:648, 655`): $\ell^1$ norms $|w|$ and $|k|$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Discrete Lattice $\mathbb{Z}^n$ and Unit Torus $\mathbb{T}^n$ -/

/-- The discrete integer lattice $\mathbb{Z}^n = \mathrm{Fin}\, n \to \mathbb{Z}$. -/
abbrev Lat (n : ℕ) : Type := Fin n → ℤ

/-- The $n$-dimensional unit torus $\mathbb{T}^n = (\mathbb{R} / \mathbb{Z})^n$. -/
abbrev Torus (n : ℕ) : Type := UnitAddTorus (Fin n)

/-- The discrete $\ell^1$ norm $|k| = |k_1| + \cdots + |k_n|$ on $\mathbb{Z}^n$ as a natural
number. -/
def l1Norm {n : ℕ} (k : Lat n) : ℕ := ∑ i : Fin n, (k i).natAbs

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (k : Lat n) :
    l1Norm k = ∑ i : Fin n, (k i).natAbs := by rw [l1Norm]

@[simp]
theorem l1Norm_zero (n : ℕ) : l1Norm (0 : Lat n) = 0 := by
  simp [l1Norm]

@[simp]
theorem l1Norm_neg {n : ℕ} (k : Lat n) : l1Norm (-k) = l1Norm k := by
  simp [l1Norm]

theorem l1Norm_add_le {n : ℕ} (k m : Lat n) :
    l1Norm (k + m) ≤ l1Norm k + l1Norm m := by
  simp only [l1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Int.natAbs_add_le (k i) (m i)

/-- The discrete $\ell^1$ norm $|k| = |k_1| + \cdots + |k_n|$ as a nonnegative real number. -/
def l1NormReal {n : ℕ} (k : Lat n) : ℝ := ∑ i : Fin n, |(k i : ℝ)|

/-- Definitional unfolding of `l1NormReal`. -/
theorem l1NormReal_def {n : ℕ} (k : Lat n) :
    l1NormReal k = ∑ i : Fin n, |(k i : ℝ)| := by rw [l1NormReal]

theorem l1NormReal_eq_natCast {n : ℕ} (k : Lat n) :
    l1NormReal k = (l1Norm k : ℝ) := by
  simp only [l1NormReal, l1Norm, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

@[simp]
theorem l1NormReal_nonneg {n : ℕ} (k : Lat n) : 0 ≤ l1NormReal k :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem l1NormReal_zero (n : ℕ) : l1NormReal (0 : Lat n) = 0 := by
  simp [l1NormReal]

@[simp]
theorem l1NormReal_neg {n : ℕ} (k : Lat n) : l1NormReal (-k) = l1NormReal k := by
  simp [l1NormReal]

theorem l1NormReal_add_le {n : ℕ} (k m : Lat n) :
    l1NormReal (k + m) ≤ l1NormReal k + l1NormReal m := by
  rw [l1NormReal_eq_natCast, l1NormReal_eq_natCast, l1NormReal_eq_natCast, ← Nat.cast_add]
  exact Nat.cast_le.mpr (l1Norm_add_le k m)

theorem finite_l1Norm_le (n R : ℕ) : {k : Lat n | l1Norm k ≤ R}.Finite := by
  let box : Finset (Lat n) :=
    Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-(R : ℤ)) (R : ℤ)
  refine box.finite_toSet.subset fun k hk ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hi : (k i).natAbs ≤ R :=
    (Finset.single_le_sum (f := fun j ↦ (k j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)).trans hk
  have habs : |k i| ≤ (R : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_le.mpr hi
  exact Finset.mem_Icc.mpr (abs_le.mp habs)

theorem finite_l1NormReal_le (n : ℕ) (T : ℝ) :
    {k : Lat n | l1NormReal k ≤ T}.Finite := by
  rcases lt_or_ge T 0 with hT | hT
  · have he : {k : Lat n | l1NormReal k ≤ T} = ∅ := by
      ext k
      simp [not_le.mpr (hT.trans_le (l1NormReal_nonneg k))]
    simp [he]
  · refine (finite_l1Norm_le n ⌊T⌋₊).subset fun k hk ↦ ?_
    rw [Set.mem_ofPred_eq, l1NormReal_eq_natCast] at hk
    exact Nat.le_floor hk

/-- The $\ell^1$ norm $|w| = |w_1| + \cdots + |w_n|$ on the torus $\mathbb{T}^n$, using the
quotient norm on `UnitAddCircle = ℝ / ℤ`. -/
def torusL1Norm {n : ℕ} (w : Torus n) : ℝ := ∑ i : Fin n, ‖w i‖

/-- Definitional unfolding of `torusL1Norm`. -/
theorem torusL1Norm_def {n : ℕ} (w : Torus n) :
    torusL1Norm w = ∑ i : Fin n, ‖w i‖ := by rw [torusL1Norm]

@[simp]
theorem torusL1Norm_nonneg {n : ℕ} (w : Torus n) : 0 ≤ torusL1Norm w :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

@[simp]
theorem torusL1Norm_zero (n : ℕ) : torusL1Norm (0 : Torus n) = 0 := by
  simp [torusL1Norm]

@[simp]
theorem torusL1Norm_neg {n : ℕ} (w : Torus n) : torusL1Norm (-w) = torusL1Norm w := by
  simp [torusL1Norm]

theorem torusL1Norm_le_half_mul {n : ℕ} (w : Torus n) : torusL1Norm w ≤ (n : ℝ) / 2 := by
  calc torusL1Norm w = ∑ i : Fin n, ‖w i‖ := by rw [torusL1Norm_def]
    _ ≤ ∑ _i : Fin n, |(1 : ℝ)| / 2 :=
        Finset.sum_le_sum fun i _ ↦ AddCircle.norm_le_half_period 1 one_ne_zero
    _ = (n : ℝ) / 2 := by
        simp [abs_one, nsmul_eq_mul]
        ring

theorem continuous_torusL1Norm (n : ℕ) : Continuous (torusL1Norm (n := n)) := by
  unfold torusL1Norm
  fun_prop

theorem measurable_torusL1Norm (n : ℕ) : Measurable (torusL1Norm (n := n)) :=
  (continuous_torusL1Norm n).measurable

/-!
### 2. Sequence Spaces $\ell^p(\mathbb{Z}^n)$ and Phase-Space $L^p$
-/

/-- The discrete sequence space $\ell^p(\mathbb{Z}^n)$ of complex-valued sequences. -/
abbrev ellP (n : ℕ) (p : ℝ≥0∞) : Type := lp (fun _ : Lat n ↦ ℂ) p

/-- The discrete Hilbert space $\ell^2(\mathbb{Z}^n)$. -/
abbrev ell2 (n : ℕ) : Type := ellP n 2

/-- The $L^2$ Hilbert space on the unit torus $\mathbb{T}^n$ with normalized Haar measure. -/
abbrev L2Torus (n : ℕ) : Type := Lp ℂ 2 (volume : Measure (Torus n))

/-- The product Haar measure on the phase space $\mathbb{Z}^n \times \mathbb{T}^n$ given by
counting measure on $\mathbb{Z}^n$ times normalized Haar probability measure on $\mathbb{T}^n$. -/
def phaseMeas (n : ℕ) : Measure (Lat n × Torus n) :=
  (Measure.count : Measure (Lat n)).prod (volume : Measure (Torus n))

/-- Definitional unfolding of `phaseMeas`. -/
theorem phaseMeas_def (n : ℕ) :
    phaseMeas n = (Measure.count : Measure (Lat n)).prod (volume : Measure (Torus n)) := by
  rw [phaseMeas]

instance instSigmaFinite_phaseMeas (n : ℕ) : SigmaFinite (phaseMeas n) := by
  rw [phaseMeas_def]
  infer_instance

/-- The phase-space $L^p(\mathbb{Z}^n \times \mathbb{T}^n)$ space. -/
abbrev PhaseLp (n : ℕ) (p : ℝ≥0∞) : Type := Lp ℂ p (phaseMeas n)

section EllPLpBridge

variable {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

private lemma aeStronglyMeasurable_of_countable (f : ι → ℂ) :
    AEStronglyMeasurable f Measure.count :=
  (measurable_of_countable f).aestronglyMeasurable

theorem eLpNorm_count_eq_tsum (f : ι → ℂ) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p Measure.count = (∑' i : ι, ‖f i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp0 hp (aeStronglyMeasurable_of_countable f), eLpNorm', lintegral_count]

theorem eLpNorm_top_count_eq_iSup (f : ι → ℂ) :
    eLpNorm f ∞ Measure.count = ⨆ i : ι, ‖f i‖ₑ := by
  rw [eLpNorm_exponent_top (aeStronglyMeasurable_of_countable f)]
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · exact eLpNormEssSup_le_of_ae_eNorm_bound
      (Eventually.of_forall fun i ↦ le_iSup (fun j : ι ↦ ‖f j‖ₑ) i)
  · exact (Measure.ae_count_iff.mp (ae_le_eLpNormEssSup (f := f) (μ := Measure.count))) i

theorem memLp_count_iff_memℓp (f : ι → ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    MemLp f p Measure.count ↔ Memℓp f p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · constructor
    · intro hf
      refine memℓp_infty ⟨(eLpNorm f ∞ Measure.count).toReal, ?_⟩
      rintro _ ⟨i, rfl⟩
      have hi : ‖f i‖ₑ ≤ eLpNorm f ∞ Measure.count :=
        (eLpNorm_top_count_eq_iSup f) ▸ le_iSup (fun j : ι ↦ ‖f j‖ₑ) i
      exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (by simpa [ofReal_norm] using hi.trans_eq (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne).symm)
    · rintro ⟨C, hC⟩
      rw [MemLp, eLpNorm_top_count_eq_iSup]
      exact (iSup_le fun i ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hC ⟨i, rfl⟩)).trans_lt ENNReal.ofReal_lt_top
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    constructor
    · intro hf
      rw [memℓp_gen_iff hpr]
      have hlt := hf.eLpNorm_lt_top
      rw [eLpNorm_count_eq_tsum f hp0 hp_top,
        ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr), lt_top_iff_ne_top] at hlt
      exact (ENNReal.summable_toReal hlt).congr fun i ↦ by
        rw [← ENNReal.toReal_rpow, toReal_eNorm]
    · intro hf
      rw [MemLp, eLpNorm_count_eq_tsum f hp0 hp_top,
        ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpr), lt_top_iff_ne_top]
      have hs : Summable fun i : ι ↦ ‖f i‖ ^ p.toReal := (memℓp_gen_iff hpr).mp hf
      rw [show (∑' i : ι, ‖f i‖ₑ ^ p.toReal) = ∑' i : ι, ENNReal.ofReal (‖f i‖ ^ p.toReal) from
        tsum_congr fun i ↦ by
          rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]]
      exact hs.tsum_ofReal_ne_top

theorem eLpNorm_count_eq_ofReal_norm {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : lp (fun _ : ι ↦ ℂ) p) :
    eLpNorm (⇑f) p Measure.count = ENNReal.ofReal ‖f‖ := by
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_top_count_eq_iSup, lp.norm_eq_ciSup]
    rcases isEmpty_or_nonempty ι with h | h
    · simp [lp.eq_zero' f]
    · have hbdd : BddAbove (Set.range fun i : ι ↦ ‖f i‖) := lp.memℓp f
      refine le_antisymm ?_ ?_
      · exact iSup_le fun i ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_ciSup hbdd i)
      · rw [ENNReal.ofReal_le_iff_le_toReal (by
          obtain ⟨C, hC⟩ := hbdd
          exact (iSup_le fun i ↦ by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hC ⟨i, rfl⟩)).trans_lt ENNReal.ofReal_lt_top |>.ne)]
        refine ciSup_le fun i ↦ ?_
        have hi : ‖f i‖ₑ ≤ ⨆ j : ι, ‖f j‖ₑ := le_iSup (fun j : ι ↦ ‖f j‖ₑ) i
        rw [← ofReal_norm] at hi
        have htop : (⨆ j : ι, ‖f j‖ₑ) ≠ ∞ := by
          obtain ⟨C, hC⟩ := hbdd
          exact (iSup_le fun j ↦ by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hC ⟨j, rfl⟩)).trans_lt ENNReal.ofReal_lt_top |>.ne
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (hi.trans_eq (ENNReal.ofReal_toReal htop).symm)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hs : Summable fun i : ι ↦ ‖f i‖ ^ p.toReal := (lp.memℓp f).summable hpr
    have hsum : (∑' i : ι, ‖(f : ι → ℂ) i‖ₑ ^ p.toReal) =
        ENNReal.ofReal (∑' i : ι, ‖f i‖ ^ p.toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
      refine tsum_congr fun i ↦ ?_
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
    rw [eLpNorm_count_eq_tsum (⇑f) hp0 hp_top, hsum,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]
    congr 1
    exact (lp.norm_eq_tsum_rpow hpr f).symm

end EllPLpBridge

section PhaseMeasHelpers

theorem integral_phaseMeas {n : ℕ} {f : Lat n × Torus n → ℂ} (hf : Integrable f (phaseMeas n)) :
    ∫ z, f z ∂phaseMeas n = ∑' m : Lat n, ∫ w : Torus n, f (m, w) := by
  rw [phaseMeas_def] at hf ⊢
  rw [integral_prod f hf, integral_countable hf.integral_prod_left]
  refine tsum_congr fun m ↦ ?_
  rw [MeasureTheory.count_real_singleton m, one_smul]

theorem lintegral_phaseMeas {n : ℕ} {f : Lat n × Torus n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂phaseMeas n = ∑' m : Lat n, ∫⁻ w : Torus n, f (m, w) := by
  rw [phaseMeas_def, lintegral_prod f hf.aemeasurable, lintegral_count]

theorem eLpNorm_phaseMeas_eq {n : ℕ} {f : Lat n × Torus n → ℂ} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f (phaseMeas n)) (hp0 : p ≠ 0) (hp : p ≠ ∞) :
    eLpNorm f p (phaseMeas n) =
      (∑' m : Lat n, ∫⁻ w : Torus n, ‖f (m, w)‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, phaseMeas_def,
    lintegral_prod _ (hf.eNorm.pow_const p.toReal), lintegral_count]

end PhaseMeasHelpers

/-! ### 3. Discrete and Torus Fourier Transforms & $L^2$ Plancherel Equivalences -/

section FourierTransforms

/-- Discrete Fourier transform $(\mathcal{F}_{\mathbb{Z}^n} F)(w) =
\sum_{k \in \mathbb{Z}^n} e^{-2\pi i k \cdot w} F(k)$. -/
def fourierZn {n : ℕ} (F : Lat n → ℂ) (w : Torus n) : ℂ :=
  ∑' k : Lat n, UnitAddTorus.mFourier (-k) w * F k

/-- Definitional unfolding of `fourierZn`. -/
theorem fourierZn_def {n : ℕ} (F : Lat n → ℂ) :
    fourierZn F = fun w ↦ ∑' k : Lat n, UnitAddTorus.mFourier (-k) w * F k := by
  ext w; rw [fourierZn]

@[simp]
theorem fourierZn_apply {n : ℕ} (F : Lat n → ℂ) (w : Torus n) :
    fourierZn F w = ∑' k : Lat n, UnitAddTorus.mFourier (-k) w * F k := by
  rw [fourierZn_def]

/-- Torus Fourier transform $(\mathcal{F}_{\mathbb{T}^n} f)(k) =
\int_{\mathbb{T}^n} e^{2\pi i k \cdot w} f(w)\,dw$. -/
def fourierTn {n : ℕ} (f : Torus n → ℂ) (k : Lat n) : ℂ :=
  UnitAddTorus.mFourierCoeff f (-k)

/-- Definitional unfolding of `fourierTn`. -/
theorem fourierTn_def {n : ℕ} (f : Torus n → ℂ) :
    fourierTn f = fun k ↦ UnitAddTorus.mFourierCoeff f (-k) := by
  ext k; rw [fourierTn]

@[simp]
theorem fourierTn_apply {n : ℕ} (f : Torus n → ℂ) (k : Lat n) :
    fourierTn f k = UnitAddTorus.mFourierCoeff f (-k) := by
  rw [fourierTn_def]

theorem fourierTn_eq_integral {n : ℕ} (f : Torus n → ℂ) (k : Lat n) :
    fourierTn f k = ∫ w : Torus n, UnitAddTorus.mFourier k w * f w := by
  rw [fourierTn_apply, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp only [neg_neg, smul_eq_mul]

theorem fourierTn_fourierZn {n : ℕ} {F : Lat n → ℂ} (hF : Summable fun k ↦ ‖F k‖) (k : Lat n) :
    fourierTn (fourierZn F) k = F k := by
  have h1 : fourierZn F = fun w ↦ ∑' j : Lat n, F j • UnitAddTorus.mFourier (-j) w := by
    ext w
    rw [fourierZn_apply]
    refine tsum_congr fun j ↦ ?_
    rw [smul_eq_mul, mul_comm]
  have h2 : (fun w ↦ ∑' j : Lat n, F j • UnitAddTorus.mFourier (-j) w) =
      fun w ↦ ∑' j : Lat n, F (-j) • UnitAddTorus.mFourier j w := by
    ext w
    calc (∑' j : Lat n, F j • UnitAddTorus.mFourier (-j) w)
        = ∑' j : Lat n, F (-(-j)) • UnitAddTorus.mFourier (-j) w :=
          tsum_congr fun j ↦ by simp
      _ = ∑' j : Lat n, F (-j) • UnitAddTorus.mFourier j w :=
          (Equiv.neg (Lat n)).tsum_eq (fun j ↦ F (-j) • UnitAddTorus.mFourier j w)
  rw [fourierTn_apply, h1, h2]
  simpa using TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier
    ((Equiv.neg (Lat n)).summable_iff.mpr hF) (-k)

theorem norm_fourierZn_le {n : ℕ} {F : Lat n → ℂ} (hF : Summable fun k ↦ ‖F k‖) (w : Torus n) :
    ‖fourierZn F w‖ ≤ ∑' k : Lat n, ‖F k‖ := by
  rw [fourierZn_apply]
  have hs : Summable fun k : Lat n ↦ ‖UnitAddTorus.mFourier (-k) w * F k‖ := by
    simpa [norm_mul, UnitAddTorus.norm_mFourier_apply] using hF
  calc ‖∑' k : Lat n, UnitAddTorus.mFourier (-k) w * F k‖
      ≤ ∑' k : Lat n, ‖UnitAddTorus.mFourier (-k) w * F k‖ := norm_tsum_le_tsum_norm hs
    _ = ∑' k : Lat n, ‖F k‖ := by
        refine tsum_congr fun k ↦ ?_
        rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]

theorem continuous_fourierZn {n : ℕ} {F : Lat n → ℂ} (hF : Summable fun k ↦ ‖F k‖) :
    Continuous (fourierZn F) := by
  rw [fourierZn_def]
  refine continuous_tsum (fun k ↦ by fun_prop) hF fun k w ↦ ?_
  rw [norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]

private lemma memℓp_comp_equiv {α : Type*} {p : ℝ≥0∞} (e : α ≃ α) {f : α → ℂ}
    (hf : Memℓp f p) : Memℓp (fun a ↦ f (e a)) p := by
  obtain rfl | rfl | hp := p.trichotomy
  · refine memℓp_zero ?_
    have hsub : {a : α | f (e a) ≠ 0} = e ⁻¹' {b : α | f b ≠ 0} := rfl
    rw [hsub]
    exact hf.finite_dsupport.preimage e.injective.injOn
  · refine memℓp_infty ?_
    obtain ⟨C, hC⟩ := hf.bddAbove
    exact ⟨C, fun _ ⟨a, ha⟩ ↦ ha ▸ hC ⟨e a, rfl⟩⟩
  · exact memℓp_gen ((e.summable_iff (f := fun b ↦ ‖f b‖ ^ p.toReal)).mpr (hf.summable hp))

private def lpCastTorus {d : Type*} {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastTorus {d : Type*} [Fintype d]
    {μ₁ μ₂ : Measure (UnitAddTorus d)} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (k : d → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastTorus h f) k = UnitAddTorus.mFourierCoeff f k := by
  subst h; rfl

private def flipSeqCLM (n : ℕ) : ell2 n ≃ₗᵢ[ℂ] ell2 n where
  toFun f := ⟨fun k ↦ f (-k), memℓp_comp_equiv (Equiv.neg (Lat n)) (lp.memℓp f)⟩
  invFun f := ⟨fun k ↦ f (-k), memℓp_comp_equiv (Equiv.neg (Lat n)) (lp.memℓp f)⟩
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl
  left_inv f := by ext k; simp
  right_inv f := by ext k; simp
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow hpos, lp.norm_eq_tsum_rpow hpos]
    congr 1
    exact (Equiv.neg (Lat n)).tsum_eq fun k ↦ ‖f k‖ ^ (2 : ℝ≥0∞).toReal

/-- Unitary isomorphism $\mathcal{F}_{\mathbb{T}^n} : L^2(\mathbb{T}^n) \xrightarrow{\sim}
\ell^2(\mathbb{Z}^n)$. -/
def fourierTnL2 (n : ℕ) : L2Torus n ≃ₗᵢ[ℂ] ell2 n :=
  ((lpCastTorus (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n))).trans
    (UnitAddTorus.mFourierBasis (d := Fin n)).repr).trans (flipSeqCLM n)

/-- Unitary isomorphism $\mathcal{F}_{\mathbb{Z}^n} : \ell^2(\mathbb{Z}^n) \xrightarrow{\sim}
L^2(\mathbb{T}^n)$, inverse and adjoint to $\mathcal{F}_{\mathbb{T}^n}$. -/
def fourierZnL2 (n : ℕ) : ell2 n ≃ₗᵢ[ℂ] L2Torus n :=
  (fourierTnL2 n).symm

@[simp]
theorem fourierTnL2_symm (n : ℕ) : (fourierTnL2 n).symm = fourierZnL2 n := by
  rw [fourierZnL2]

@[simp]
theorem fourierZnL2_symm (n : ℕ) : (fourierZnL2 n).symm = fourierTnL2 n := by
  rw [fourierZnL2, LinearIsometryEquiv.symm_symm]

@[simp]
theorem fourierTnL2_apply {n : ℕ} (f : L2Torus n) (k : Lat n) :
    fourierTnL2 n f k = fourierTn (⇑f) k := by
  change (UnitAddTorus.mFourierBasis (d := Fin n)).repr
    (lpCastTorus (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n)) f) (-k) =
    UnitAddTorus.mFourierCoeff (⇑f) (-k)
  rw [UnitAddTorus.mFourierBasis_repr, mFourierCoeff_lpCastTorus]

@[simp]
theorem fourierTnL2_fourierZnL2 {n : ℕ} (F : ell2 n) :
    fourierTnL2 n (fourierZnL2 n F) = F := by
  rw [fourierZnL2, LinearIsometryEquiv.apply_symm_apply]

@[simp]
theorem fourierZnL2_fourierTnL2 {n : ℕ} (f : L2Torus n) :
    fourierZnL2 n (fourierTnL2 n f) = f := by
  rw [fourierZnL2, LinearIsometryEquiv.symm_apply_apply]

theorem inner_fourierZnL2 {n : ℕ} (F G : ell2 n) :
    ⟪fourierZnL2 n F, fourierZnL2 n G⟫_ℂ = ⟪F, G⟫_ℂ :=
  (fourierZnL2 n).inner_map_map F G

theorem inner_fourierTnL2 {n : ℕ} (f g : L2Torus n) :
    ⟪fourierTnL2 n f, fourierTnL2 n g⟫_ℂ = ⟪f, g⟫_ℂ :=
  (fourierTnL2 n).inner_map_map f g

theorem norm_fourierZnL2 {n : ℕ} (F : ell2 n) : ‖fourierZnL2 n F‖ = ‖F‖ :=
  (fourierZnL2 n).norm_map F

theorem norm_fourierTnL2 {n : ℕ} (f : L2Torus n) : ‖fourierTnL2 n f‖ = ‖f‖ :=
  (fourierTnL2 n).norm_map f

theorem eq_of_fourierTn_eq {n : ℕ} {f g : L2Torus n}
    (h : ∀ k : Lat n, fourierTn (⇑f) k = fourierTn (⇑g) k) : f = g :=
  (fourierTnL2 n).injective (by ext k; rw [fourierTnL2_apply, fourierTnL2_apply, h k])

theorem fourierZnL2_eq_toLp_of_summable {n : ℕ} (F : ell2 n)
    (hF : Summable fun k : Lat n ↦ ‖F k‖) :
    (fourierZnL2 n F : Torus n → ℂ) =ᵐ[volume] fourierZn (⇑F) := by
  let fc : C(Torus n, ℂ) := ⟨fourierZn (⇑F), continuous_fourierZn hF⟩
  let fLp : L2Torus n := ContinuousMap.toLp 2 (volume : Measure (Torus n)) ℂ fc
  have hcoe : (fLp : Torus n → ℂ) =ᵐ[volume] ⇑fc :=
    ContinuousMap.coeFn_toLp (volume : Measure (Torus n)) fc
  have hEq : fourierZnL2 n F = fLp := by
    apply (fourierTnL2 n).injective
    ext k
    rw [fourierTnL2_fourierZnL2, fourierTnL2_apply, fourierTn_apply]
    have hcoeff :
        UnitAddTorus.mFourierCoeff (⇑fLp) (-k) = UnitAddTorus.mFourierCoeff (⇑fc) (-k) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with w hw
      rw [hw]
    rw [hcoeff]
    have hinv := fourierTn_fourierZn hF k
    rw [fourierTn_apply] at hinv
    exact hinv.symm
  rw [hEq]
  exact hcoe

theorem integral_conj_fourierZnL2_mul {n : ℕ} (F G : ell2 n) :
    ∫ w : Torus n, conj ((fourierZnL2 n F : Torus n → ℂ) w) *
      (fourierZnL2 n G : Torus n → ℂ) w = ⟪F, G⟫_ℂ := by
  rw [← inner_fourierZnL2 F G, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [RCLike.inner_apply, mul_comm])

end FourierTransforms

/-! ### 4. Translation and Modulation Operators $T_k, M_w$ and Intertwiners -/

section TimeFrequencyOperators

/-- Discrete translation operator $(T_k f)(m) = f(m - k)$ on functions $\mathbb{Z}^n \to
\mathbb{C}$. -/
def transFun {n : ℕ} (k : Lat n) (f : Lat n → ℂ) (m : Lat n) : ℂ := f (m - k)

/-- Definitional unfolding of `transFun`. -/
theorem transFun_def {n : ℕ} (k : Lat n) (f : Lat n → ℂ) :
    transFun k f = fun m ↦ f (m - k) := by
  ext m; rw [transFun]

@[simp]
theorem transFun_apply {n : ℕ} (k : Lat n) (f : Lat n → ℂ) (m : Lat n) :
    transFun k f m = f (m - k) := by rw [transFun_def]

/-- Discrete modulation operator $(M_w f)(m) = e^{2\pi i w \cdot m} f(m)$ on functions
$\mathbb{Z}^n \to \mathbb{C}$. -/
def modFun {n : ℕ} (w : Torus n) (f : Lat n → ℂ) (m : Lat n) : ℂ :=
  UnitAddTorus.mFourier m w * f m

/-- Definitional unfolding of `modFun`. -/
theorem modFun_def {n : ℕ} (w : Torus n) (f : Lat n → ℂ) :
    modFun w f = fun m ↦ UnitAddTorus.mFourier m w * f m := by
  ext m; rw [modFun]

@[simp]
theorem modFun_apply {n : ℕ} (w : Torus n) (f : Lat n → ℂ) (m : Lat n) :
    modFun w f m = UnitAddTorus.mFourier m w * f m := by rw [modFun_def]

@[simp]
theorem transFun_zero {n : ℕ} (f : Lat n → ℂ) : transFun (0 : Lat n) f = f := by
  ext m; simp

private lemma mFourier_eval_zero {n : ℕ} (m : Lat n) :
    UnitAddTorus.mFourier m (0 : Torus n) = 1 := by
  simp [UnitAddTorus.mFourier]

@[simp]
theorem modFun_zero {n : ℕ} (f : Lat n → ℂ) : modFun (0 : Torus n) f = f := by
  ext m
  rw [modFun_apply, mFourier_eval_zero, one_mul]

theorem transFun_transFun {n : ℕ} (k₁ k₂ : Lat n) (f : Lat n → ℂ) :
    transFun k₁ (transFun k₂ f) = transFun (k₁ + k₂) f := by
  ext m; simp [sub_sub]

theorem modFun_modFun {n : ℕ} (w₁ w₂ : Torus n) (f : Lat n → ℂ) :
    modFun w₁ (modFun w₂ f) = modFun (w₁ + w₂) f := by
  ext m
  simp only [modFun_apply, UnitAddTorus.mFourier_apply_add, mul_assoc]

theorem transFun_modFun {n : ℕ} (k : Lat n) (w : Torus n) (f : Lat n → ℂ) :
    transFun k (modFun w f) = UnitAddTorus.mFourier (-k) w • modFun w (transFun k f) := by
  ext m
  simp only [transFun_apply, modFun_apply, Pi.smul_apply, smul_eq_mul]
  rw [show m - k = m + (-k) by abel, UnitAddTorus.mFourier_add]
  ring

/-- Translation operator $T_k$ as a linear isometry equivalence on $\ell^p(\mathbb{Z}^n)$. -/
def transOp {n : ℕ} (k : Lat n) {p : ℝ≥0∞} [Fact (1 ≤ p)] : ellP n p ≃ₗᵢ[ℂ] ellP n p where
  toFun f := ⟨transFun k (⇑f), memℓp_comp_equiv (Equiv.subRight k) (lp.memℓp f)⟩
  invFun f := ⟨transFun (-k) (⇑f), memℓp_comp_equiv (Equiv.subRight (-k)) (lp.memℓp f)⟩
  map_add' _ _ := by ext m; rfl
  map_smul' _ _ := by ext m; rfl
  left_inv f := by ext m; simp
  right_inv f := by ext m; simp
  norm_map' f := by
    have hp1 : 1 ≤ p := Fact.out
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
      exact le_antisymm
        (ciSup_le fun m ↦ by
          simpa using le_ciSup (lp.memℓp f : BddAbove (Set.range fun j ↦ ‖f j‖)) (m - k))
        (ciSup_le fun m ↦ by
          have : ‖f m‖ = ‖transFun k (⇑f) (m + k)‖ := by simp
          rw [this]
          exact le_ciSup ((memℓp_comp_equiv (Equiv.subRight k) (lp.memℓp f)).bddAbove) (m + k))
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [lp.norm_eq_tsum_rpow hpr, lp.norm_eq_tsum_rpow hpr]
      congr 1
      exact (Equiv.subRight k).tsum_eq fun m ↦ ‖f m‖ ^ p.toReal

@[simp]
theorem transOp_apply {n : ℕ} (k : Lat n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) (m : Lat n) :
    transOp k f m = f (m - k) := by
  change transFun k (⇑f) m = f (m - k)
  exact transFun_apply k (⇑f) m

@[simp]
theorem transOp_symm {n : ℕ} (k : Lat n) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (transOp (n := n) (p := p) k).symm = transOp (-k) := by
  ext f : 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext m
  rw [transOp_apply, transOp_apply, sub_neg_eq_add, sub_add_cancel]

/-- Modulation operator $M_w$ as a linear isometry equivalence on $\ell^p(\mathbb{Z}^n)$. -/
def modOp {n : ℕ} (w : Torus n) {p : ℝ≥0∞} [Fact (1 ≤ p)] : ellP n p ≃ₗᵢ[ℂ] ellP n p where
  toFun f := ⟨modFun w (⇑f), (lp.memℓp f).mono' fun m ↦ by
    simp [UnitAddTorus.norm_mFourier_apply]⟩
  invFun f := ⟨modFun (-w) (⇑f), (lp.memℓp f).mono' fun m ↦ by
    simp [UnitAddTorus.norm_mFourier_apply]⟩
  map_add' x y := by
    ext m
    change modFun w (⇑(x + y)) m = modFun w (⇑x) m + modFun w (⇑y) m
    rw [modFun_apply, modFun_apply, modFun_apply, lp.coeFn_add, Pi.add_apply, mul_add]
  map_smul' c x := by
    ext m
    change modFun w (⇑(c • x)) m = c * modFun w (⇑x) m
    rw [modFun_apply, modFun_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  left_inv f := by
    ext m
    change modFun (-w) (modFun w (⇑f)) m = f m
    have hmul : UnitAddTorus.mFourier m (-w) * UnitAddTorus.mFourier m w = 1 := by
      rw [← UnitAddTorus.mFourier_apply_add, neg_add_cancel, mFourier_eval_zero]
    rw [modFun_apply, modFun_apply, ← mul_assoc, hmul, one_mul]
  right_inv f := by
    ext m
    change modFun w (modFun (-w) (⇑f)) m = f m
    have hmul : UnitAddTorus.mFourier m w * UnitAddTorus.mFourier m (-w) = 1 := by
      rw [← UnitAddTorus.mFourier_apply_add, add_neg_cancel, mFourier_eval_zero]
    rw [modFun_apply, modFun_apply, ← mul_assoc, hmul, one_mul]
  norm_map' f := by
    have hp1 : 1 ≤ p := Fact.out
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rcases eq_or_ne p ∞ with rfl | hp_top
    · rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
      congr 1; ext m
      simp [UnitAddTorus.norm_mFourier_apply]
    · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      rw [lp.norm_eq_tsum_rpow hpr, lp.norm_eq_tsum_rpow hpr]
      congr 1; refine tsum_congr fun m ↦ ?_
      simp [UnitAddTorus.norm_mFourier_apply]

@[simp]
theorem modOp_apply {n : ℕ} (w : Torus n) {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : ellP n p) (m : Lat n) :
    modOp w f m = UnitAddTorus.mFourier m w * f m := by
  change modFun w (⇑f) m = _
  exact modFun_apply w (⇑f) m

@[simp]
theorem modOp_symm {n : ℕ} (w : Torus n) {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    (modOp (n := n) (p := p) w).symm = modOp (-w) := by
  ext f : 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  ext m
  rw [modOp_apply, modOp_apply, ← mul_assoc, ← UnitAddTorus.mFourier_apply_add, add_neg_cancel,
    mFourier_eval_zero, one_mul]

theorem inner_transOp_left {n : ℕ} (k : Lat n) (f g : ell2 n) :
    ⟪transOp k f, g⟫_ℂ = ⟪f, transOp (-k) g⟫_ℂ := by
  have heq : g = transOp k (transOp (-k) g) := by
    rw [← transOp_symm, (transOp k).apply_symm_apply]
  conv_lhs => rw [heq]
  exact (transOp k).inner_map_map f (transOp (-k) g)

theorem inner_modOp_left {n : ℕ} (w : Torus n) (f g : ell2 n) :
    ⟪modOp w f, g⟫_ℂ = ⟪f, modOp (-w) g⟫_ℂ := by
  have heq : g = modOp w (modOp (-w) g) := by
    rw [← modOp_symm, (modOp w).apply_symm_apply]
  conv_lhs => rw [heq]
  exact (modOp w).inner_map_map f (modOp (-w) g)

/-- Continuous torus translation operator $(T_w \phi)(\xi) = \phi(\xi - w)$ on $L^2(\mathbb{T}^n)$.
-/
def torusTransL2 {n : ℕ} (w : Torus n) : L2Torus n ≃ₗᵢ[ℂ] L2Torus n :=
  (fourierTnL2 n).trans ((modOp w).trans (fourierZnL2 n))

/-- Continuous torus modulation operator $(M_m \phi)(\xi) = e^{2\pi i m \cdot \xi} \phi(\xi)$ on
$L^2(\mathbb{T}^n)$. -/
def torusModL2 {n : ℕ} (m : Lat n) : L2Torus n ≃ₗᵢ[ℂ] L2Torus n :=
  (fourierTnL2 n).trans ((transOp (-m)).trans (fourierZnL2 n))

@[simp]
theorem fourierTnL2_torusTransL2 {n : ℕ} (w : Torus n) (f : L2Torus n) :
    fourierTnL2 n (torusTransL2 w f) = modOp w (fourierTnL2 n f) := by
  rw [torusTransL2, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    fourierTnL2_fourierZnL2]

@[simp]
theorem fourierTnL2_torusModL2 {n : ℕ} (m : Lat n) (f : L2Torus n) :
    fourierTnL2 n (torusModL2 m f) = transOp (-m) (fourierTnL2 n f) := by
  rw [torusModL2, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    fourierTnL2_fourierZnL2]

theorem torusTransL2_ae {n : ℕ} (w : Torus n) (f : L2Torus n) :
    (torusTransL2 w f : Torus n → ℂ) =ᵐ[volume] fun ξ ↦ f (ξ - w) := by
  have hmp : MeasurePreserving (fun ξ : Torus n ↦ ξ - w) volume volume := by
    refine ⟨measurable_sub_const w, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply (measurable_sub_const w) hs, ← lintegral_indicator_one hs,
      ← lintegral_indicator_one (hs.preimage (measurable_sub_const w)),
      ← lintegral_sub_right_eq_self (fun x : Torus n ↦ s.indicator 1 x) w]
    exact lintegral_congr_ae (Eventually.of_forall fun x ↦ by simp [Set.indicator]; rfl)
  have hmem : MemLp (fun ξ : Torus n ↦ (f : Torus n → ℂ) (ξ - w)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving hmp
  let gLp : L2Torus n := hmem.toLp (fun ξ ↦ (f : Torus n → ℂ) (ξ - w))
  have hcoe : (gLp : Torus n → ℂ) =ᵐ[volume] fun ξ ↦ (f : Torus n → ℂ) (ξ - w) := hmem.coeFn_toLp
  have hEq : torusTransL2 w f = gLp := by
    apply (fourierTnL2 n).injective
    ext k
    rw [fourierTnL2_torusTransL2, modOp_apply, fourierTnL2_apply, fourierTnL2_apply,
      fourierTn_apply, fourierTn_apply]
    have h1 : UnitAddTorus.mFourierCoeff (⇑gLp) (-k) =
        UnitAddTorus.mFourierCoeff (fun ξ ↦ (f : Torus n → ℂ) (ξ - w)) (-k) := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
        TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with ξ hξ
      rw [hξ]
    rw [h1]
    have hm_inv : UnitAddTorus.mFourier (-k) (-w) = UnitAddTorus.mFourier k w := by
      have ha : UnitAddTorus.mFourier (-k) (-w) * UnitAddTorus.mFourier (-k) w = 1 := by
        rw [← UnitAddTorus.mFourier_apply_add, neg_add_cancel, mFourier_eval_zero]
      have hb : UnitAddTorus.mFourier k w * UnitAddTorus.mFourier (-k) w = 1 := by
        rw [← UnitAddTorus.mFourier_add, add_neg_cancel, UnitAddTorus.mFourier_zero]; rfl
      exact mul_right_cancel₀ (fun hz ↦ by rw [hz, mul_zero] at ha; exact zero_ne_one ha)
        (ha.trans hb.symm)
    have hshift := UnitAddTorus.mFourierCoeff_comp_add (⇑f) (-w) (-k)
    rw [show (fun ξ : Torus n ↦ (f : Torus n → ℂ) (ξ - w)) = fun ξ ↦ (f : Torus n → ℂ) (ξ + -w)
      from by funext ξ; rw [sub_eq_add_neg]]
    rw [hshift, hm_inv, smul_eq_mul]
  rw [hEq]
  exact hcoe

theorem torusModL2_ae {n : ℕ} (m : Lat n) (f : L2Torus n) :
    (torusModL2 m f : Torus n → ℂ) =ᵐ[volume] fun ξ ↦ UnitAddTorus.mFourier m ξ * f ξ := by
  have hmem : MemLp (fun ξ : Torus n ↦ UnitAddTorus.mFourier m ξ * (f : Torus n → ℂ) ξ) 2 volume :=
    (Lp.memLp f).of_le_mul (c := 1)
      ((UnitAddTorus.mFourier m).continuous.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun x ↦ by simp [UnitAddTorus.norm_mFourier_apply])
  let gLp : L2Torus n := hmem.toLp (fun ξ ↦ UnitAddTorus.mFourier m ξ * (f : Torus n → ℂ) ξ)
  have hcoe : (gLp : Torus n → ℂ) =ᵐ[volume]
      fun ξ ↦ UnitAddTorus.mFourier m ξ * (f : Torus n → ℂ) ξ := hmem.coeFn_toLp
  have hEq : torusModL2 m f = gLp := by
    apply (fourierTnL2 n).injective
    ext k
    rw [fourierTnL2_torusModL2, transOp_apply, fourierTnL2_apply, fourierTnL2_apply,
      fourierTn_eq_integral, fourierTn_eq_integral, sub_neg_eq_add]
    have h1 : ∫ ξ : Torus n, UnitAddTorus.mFourier k ξ * (gLp : Torus n → ℂ) ξ =
        ∫ ξ : Torus n, UnitAddTorus.mFourier k ξ *
          (UnitAddTorus.mFourier m ξ * (f : Torus n → ℂ) ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hcoe] with ξ hξ
      rw [hξ]
    rw [h1]
    congr 1 with ξ
    rw [← mul_assoc, ← UnitAddTorus.mFourier_add]
  rw [hEq]
  exact hcoe

theorem fourierZnL2_mod_trans {n : ℕ} (m : Lat n) (w : Torus n) (g : ell2 n) :
    fourierZnL2 n (modOp w (transOp m g)) = torusTransL2 w (torusModL2 (-m) (fourierZnL2 n g)) := by
  apply (fourierTnL2 n).injective
  rw [fourierTnL2_fourierZnL2, fourierTnL2_torusTransL2, fourierTnL2_torusModL2,
    fourierTnL2_fourierZnL2, neg_neg]

end TimeFrequencyOperators

end Papers.arxiv_2202_10791

end
