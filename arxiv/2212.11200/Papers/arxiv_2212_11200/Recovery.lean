module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Braides, "A simplified
   counterexample to the integral representation of the relaxation of double integrals",
   arXiv:2212.11200, https://arxiv.org/abs/2212.11200, DOI: https://doi.org/10.5802/crmath.558.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11200.StepFunctions

import TauCeti.MeasureTheory.Function.IntervalStep
import TauCeti.MeasureTheory.Function.L1Space.Dual
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Cell-splitting recovery sequence and weak-$L^p$ convergence

This module constructs the oscillatory cell-splitting recovery sequence `recoveryLp p u z n` taking
values in `{z, z + 1}` with exact cell-average matching on uniform partitions of `(0, 1)`, proves
exact evaluation of `braidesEnergy` along the sequence, establishes weak-$L^p$ convergence
(`1 ≤ p < ∞`) to `u` via step-function approximation against `L^∞` / `L^q` dual pairings, proves the
repaired `2t² - 2t + 1` recovery statement for line 122 of `main.tex`, and provides a compiling
counterexample to the `2t² + 2t + 1` sign slip on line 122.

## Main declarations

* Uniform partition helpers: `cell_bounds`, `unitLebesgueReal_cell`, `integral_eq_sum_cells`,
  `integrable_of_unitLebesgue_integrableOn`.
* Cell-splitting recovery sequence: `cellFrac`, `cellFrac_def`, `cellFrac_mem_Icc`, `recoveryFun`,
  `recoveryFun_def`, `measurable_recoveryFun`, `recoveryFun_eq_pair`, `memLp_recoveryFun`,
  `recoveryLp`, `recoveryLp_def`, `coeFn_recoveryLp`, `lpToL1CLM_recoveryLp`,
  `setIntegral_recoveryFun_cell`, `integral_recoveryFun`, `braidesEnergy_recoveryLp`.
* Weak-$L^p$ convergence and line-122 recovery/counterexample:
  `tendsto_integral_mul_recoveryFun`, `tendsto_toWeakSpace_recoveryLp`,
  `tendsto_toWeakSpace_recoveryLp_one`, `exists_recoverySeq_achieving_two_mul_sq_sub`,
  `not_exists_recoverySeq_achieving_two_mul_sq_add`,
  `not_exists_recoverySeq_two_mul_sq_add_const_half`.

## Source correspondence

* Source paper: `main.tex` (`arXiv:2212.11200`):
  - Line 122 and `\eqref{tuz}`: `cellFrac`, `recoveryFun`, `recoveryLp`, `braidesEnergy_recoveryLp`,
    `tendsto_toWeakSpace_recoveryLp`, `tendsto_toWeakSpace_recoveryLp_one`,
    `exists_recoverySeq_achieving_two_mul_sq_sub`,
    `not_exists_recoverySeq_achieving_two_mul_sq_add`,
    `not_exists_recoverySeq_two_mul_sq_add_const_half`.

## Formalization Notes

* `main.tex`, line 122 (`arXiv:2212.11200`): the prose states that a
  sequence `u_j ∈ {z, z + 1}` weakly converging to `u` achieves the value `2t² + 2t + 1` with
  `t = ∫_{(0,1)} u dx - z`. Comparing with `\eqref{limFj}` (`t² + (t - 1)² = 2t² - 2t + 1`, line
  112) and `\eqref{charac}` (line 125), the linear term has a sign slip (`+ 2t` in place of
  `- 2t`): `not_exists_recoverySeq_two_mul_sq_add_const_half` refutes `2t² + 2t + 1` on
  `u = Lp.const 1 unitLebesgue (1 / 2)`, `z = 0`, and `exists_recoverySeq_achieving_two_mul_sq_sub`
  establishes `2t² - 2t + 1`. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11200

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-! ### Uniform partition helpers -/

/-- Endpoint bounds for the `k`-th subinterval `(k/(n+1), (k+1)/(n+1)]` (`k < n + 1`). -/
theorem cell_bounds {n k : ℕ} (hk : k < n + 1) :
    (0 : ℝ) ≤ (k : ℝ) / ((n : ℝ) + 1) ∧
      (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) ∧
      ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hk
  exact ⟨by positivity, div_le_div_of_nonneg_right (by linarith) hn.le, (div_le_one hn).mpr hk'⟩

/-- Real-valued measure `1 / (n + 1)` of `(k/(n+1), (k+1)/(n+1)]` (`k < n + 1`) under
`unitLebesgue`. -/
theorem unitLebesgueReal_cell {n k : ℕ} (hk : k < n + 1) :
    unitLebesgue.real (Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))) =
      1 / ((n : ℝ) + 1) := by
  obtain ⟨h0, h1, h2⟩ := cell_bounds hk
  rw [unitLebesgueReal_Ioc_of_mem_Icc h0 h1 h2]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Decomposition of `∫ x, f x ∂unitLebesgue` into the sum over the `n + 1` uniform cells
`(k/(n+1), (k+1)/(n+1)]`. -/
theorem integral_eq_sum_cells (n : ℕ) {f : ℝ → ℝ} (hf : Integrable f unitLebesgue) :
    ∫ x, f x ∂unitLebesgue = ∑ k ∈ Finset.range (n + 1),
      ∫ x in Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)),
        f x ∂unitLebesgue := by
  let cell (k : ℕ) : Set ℝ := Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
  have hae_ioc : ∀ᵐ x ∂unitLebesgue, x ∈ Set.Ioc (0 : ℝ) 1 :=
    ae_unitLebesgue_mem_unitIntervalOpen.mono fun x hx ↦
      ⟨(mem_unitIntervalOpen_iff.mp hx).1, (mem_unitIntervalOpen_iff.mp hx).2.le⟩
  have hfull : ∫ x, f x ∂unitLebesgue = ∫ x in Set.Ioc (0 : ℝ) 1, f x ∂unitLebesgue := by
    conv_rhs => rw [Measure.restrict_eq_self_of_ae_mem hae_ioc]
  have hunion : (⋃ k ∈ Finset.range (n + 1), cell k) = Set.Ioc (0 : ℝ) 1 := by
    ext x
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_Ioc, cell]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    constructor
    · rintro ⟨k, hk, hx1, hx2⟩
      obtain ⟨h0, _, h2⟩ := cell_bounds hk
      exact ⟨h0.trans_lt hx1, hx2.trans h2⟩
    · rintro ⟨hx0, hx1⟩
      let m : ℕ := ⌈x * ((n : ℝ) + 1)⌉₊
      have hm_pos : 1 ≤ m := Nat.one_le_ceil_iff.mpr (mul_pos hx0 hn)
      have hm_le : m ≤ n + 1 := Nat.ceil_le.mpr (by
        have hmul : x * ((n : ℝ) + 1) ≤ 1 * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hx1 hn.le
        simpa using hmul)
      refine ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hm_pos zero_lt_one) hm_le, ?_, ?_⟩
      · have hlt : ((m - 1 : ℕ) : ℝ) < x * ((n : ℝ) + 1) :=
          Nat.lt_ceil.mp (Nat.sub_lt hm_pos zero_lt_one)
        exact (div_lt_iff₀ hn).mpr hlt
      · have hle : x * ((n : ℝ) + 1) ≤ (((m - 1 : ℕ) : ℝ) + 1) := by
          have hcast : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
            have := Nat.sub_add_cancel hm_pos
            exact_mod_cast this
          rw [hcast]
          exact Nat.le_ceil _
        exact (le_div_iff₀ hn).mpr hle
  have hdisj : (↑(Finset.range (n + 1)) : Set ℕ).Pairwise (Function.onFun Disjoint cell) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx1 hx2
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ((k₁ : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k₂ : ℝ) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn.le
      linarith [hx1.2, hx2.1]
    · have : ((k₂ : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k₁ : ℝ) / ((n : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hgt) hn.le
      linarith [hx2.2, hx1.1]
  rw [hfull, ← hunion]
  exact integral_biUnion_finset (Finset.range (n + 1)) (fun _ _ ↦ measurableSet_Ioc) hdisj
    (fun _ _ ↦ hf.integrableOn)

/-- Integrability with respect to `unitLebesgue` implies `IntegrableOn` `(0, 1]` under `volume`. -/
theorem integrable_of_unitLebesgue_integrableOn {h : ℝ → ℝ}
    (hh : Integrable h unitLebesgue) : IntegrableOn h (Set.Ioc 0 1) volume := by
  have hvol : unitLebesgue = volume.restrict (Set.Ioc 0 1) := by
    rw [unitLebesgue_def, unitIntervalOpen_def]
    exact Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))
  rw [IntegrableOn, ← hvol]
  exact hh

/-! ### Cell-splitting recovery sequence -/

/-- Local volume fraction of `u - z` on the `k`-th subinterval `(k/(n+1), (k+1)/(n+1)]`. -/
def cellFrac (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n k : ℕ) : ℝ :=
  ((n : ℝ) + 1) *
    ∫ x in Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)),
      (u x - z) ∂unitLebesgue

/-- Definitional unfolding of `cellFrac`. -/
theorem cellFrac_def (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n k : ℕ) :
    cellFrac u z n k =
      ((n : ℝ) + 1) *
        ∫ x in Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)),
          (u x - z) ∂unitLebesgue := by rfl

/-- Under `braidesConstraint u z`, every cell fraction `cellFrac u z n k` (`k < n + 1`) lies in
`[0, 1]`. -/
theorem cellFrac_mem_Icc {u : Lp ℝ 1 unitLebesgue} {z : ℝ} (hz : braidesConstraint u z)
    {n k : ℕ} (hk : k < n + 1) : cellFrac u z n k ∈ Set.Icc 0 1 := by
  let I : Set ℝ := Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
  have hae : ∀ᵐ x ∂unitLebesgue, u x ∈ Set.Icc z (z + 1) :=
    braidesConstraint_iff_ae_mem_Icc.mp hz
  have huI : IntegrableOn (fun x ↦ u x - z) I unitLebesgue :=
    (L1.integrable_coeFn u).integrableOn.sub integrableOn_const
  have h0 : 0 ≤ ∫ x in I, (u x - z) ∂unitLebesgue := by
    refine setIntegral_nonneg_of_ae_restrict ?_
    exact (ae_restrict_of_ae hae).mono fun x hx ↦ sub_nonneg.mpr hx.1
  have h1 : ∫ x in I, (u x - z) ∂unitLebesgue ≤ unitLebesgue.real I := by
    calc
      ∫ x in I, (u x - z) ∂unitLebesgue ≤ ∫ _ in I, (1 : ℝ) ∂unitLebesgue := by
        refine setIntegral_mono_ae_restrict huI integrableOn_const ?_
        exact (ae_restrict_of_ae hae).mono fun x hx ↦ by linarith [hx.2]
      _ = unitLebesgue.real I := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [cellFrac_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hn' : ((n : ℝ) + 1) ≠ 0 := by positivity
  refine ⟨mul_nonneg hn h0, ?_⟩
  calc
    ((n : ℝ) + 1) * ∫ x in I, (u x - z) ∂unitLebesgue ≤
        ((n : ℝ) + 1) * unitLebesgue.real I := mul_le_mul_of_nonneg_left h1 hn
    _ = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by rw [unitLebesgueReal_cell hk]
    _ = 1 := by field_simp

/-- Cell-splitting recovery function taking values in `{z, z + 1}` with matching cell averages. -/
def recoveryFun (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  z + ∑ k ∈ Finset.range (n + 1),
    (Set.Ioc ((k : ℝ) / ((n : ℝ) + 1))
      (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `recoveryFun`. -/
theorem recoveryFun_def (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) (x : ℝ) :
    recoveryFun u z n x =
      z + ∑ k ∈ Finset.range (n + 1),
        (Set.Ioc ((k : ℝ) / ((n : ℝ) + 1))
          (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- `recoveryFun u z n` is Borel measurable. -/
theorem measurable_recoveryFun (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) :
    Measurable (recoveryFun u z n) := by
  have hfun : recoveryFun u z n = fun x : ℝ ↦ z + ∑ k ∈ Finset.range (n + 1),
      (Set.Ioc ((k : ℝ) / ((n : ℝ) + 1))
        (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) x :=
    funext (recoveryFun_def u z n)
  rw [hfun]
  refine measurable_const.add (Finset.measurable_sum _ fun k _ ↦ ?_)
  exact measurable_const.indicator measurableSet_Ioc

private lemma mem_subCell_unique {u : Lp ℝ 1 unitLebesgue} {z : ℝ} (hz : braidesConstraint u z)
    {n k j : ℕ} (hk : k < n + 1) (_ : j < n + 1) {x : ℝ}
    (hxk : x ∈ Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1)))
    (hxj : x ∈ Set.Ioc ((j : ℝ) / ((n : ℝ) + 1)) (((j : ℝ) + 1) / ((n : ℝ) + 1))) :
    k = j := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcf := cellFrac_mem_Icc hz hk
  have hxk_hi : x ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
    hxk.2.trans (div_le_div_of_nonneg_right (by linarith [hcf.2]) hn.le)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hkj : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ (j : ℝ) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn.le
    linarith [hxk_hi, hxj.1]
  · have hjk : ((j : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k : ℝ) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hn.le
    linarith [hxj.2, hxk.1]

/-- Under `braidesConstraint u z`, `recoveryFun u z n x` takes values only in `{z, z + 1}`. -/
theorem recoveryFun_eq_pair {u : Lp ℝ 1 unitLebesgue} {z : ℝ} (hz : braidesConstraint u z)
    (n : ℕ) (x : ℝ) : recoveryFun u z n x = z ∨ recoveryFun u z n x = z + 1 := by
  let S (k : ℕ) : Set ℝ :=
    Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1))
  by_cases hex : ∃ k ∈ Finset.range (n + 1), x ∈ S k
  · obtain ⟨k, hk, hxk⟩ := hex
    right
    rw [recoveryFun_def]
    have hsum : ∑ j ∈ Finset.range (n + 1), (S j).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
      rw [Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hxk _
      · intro j hj hjk
        refine Set.indicator_of_notMem (fun hxj ↦ hjk ?_) _
        have hcf := cellFrac_mem_Icc hz (Finset.mem_range.mp hj)
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hsub : x ≤ ((j : ℝ) + 1) / ((n : ℝ) + 1) :=
          hxj.2.trans (div_le_div_of_nonneg_right (by linarith [hcf.2]) hn.le)
        exact (mem_subCell_unique hz (Finset.mem_range.mp hk) (Finset.mem_range.mp hj) hxk
          ⟨hxj.1, hsub⟩).symm
      · intro hnot; exact (hnot hk).elim
    rw [hsum]
  · left
    push Not at hex
    rw [recoveryFun_def]
    have hsum : ∑ j ∈ Finset.range (n + 1), (S j).indicator (fun _ ↦ (1 : ℝ)) x = 0 :=
      Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem (hex j hj) _
    rw [hsum, add_zero]

/-- `recoveryFun u z n` belongs to `Lᵖ(0, 1)` for every `p : ℝ≥0∞`. -/
theorem memLp_recoveryFun (p : ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) :
    MemLp (recoveryFun u z n) p unitLebesgue := by
  refine MemLp.of_bound (measurable_recoveryFun u z n).aestronglyMeasurable
    (|z| + ((n : ℝ) + 1)) (ae_of_all _ fun x ↦ ?_)
  rw [recoveryFun_def, Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k ∈ Finset.range (n + 1),
        |(Set.Ioc ((k : ℝ) / ((n : ℝ) + 1))
          (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1))).indicator (fun _ ↦ (1 : ℝ)) x|
      ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hx : x ∈ Set.Ioc ((k : ℝ) / ((n : ℝ) + 1))
          (((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1))
        · simp [hx]
        · simp [hx]
    _ = (n : ℝ) + 1 := by simp [Finset.sum_const, Finset.card_range]

/-- The `Lᵖ(0, 1)` class of `recoveryFun u z n`. -/
def recoveryLp (p : ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) :
    Lp ℝ p unitLebesgue :=
  (memLp_recoveryFun p u z n).toLp (recoveryFun u z n)

/-- Definitional unfolding of `recoveryLp`. -/
theorem recoveryLp_def (p : ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) :
    recoveryLp p u z n = (memLp_recoveryFun p u z n).toLp (recoveryFun u z n) := by rfl

/-- Almost-everywhere representative of `recoveryLp p u z n`. -/
theorem coeFn_recoveryLp (p : ℝ≥0∞) (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) :
    ⇑(recoveryLp p u z n) =ᵐ[unitLebesgue] recoveryFun u z n := by
  rw [recoveryLp_def]
  exact (memLp_recoveryFun p u z n).coeFn_toLp

/-- Embedding `recoveryLp p u z n` into `L¹(0, 1)` yields `recoveryLp 1 u z n`. -/
theorem lpToL1CLM_recoveryLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (u : Lp ℝ 1 unitLebesgue) (z : ℝ) (n : ℕ) :
    Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) (recoveryLp p u z n) = recoveryLp 1 u z n :=
  Lp.ext ((Filter.EventuallyEq.of_eq
    (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (Fact.out : 1 ≤ p) _)).trans
    ((coeFn_recoveryLp p u z n).trans (coeFn_recoveryLp 1 u z n).symm))

/-- Exact cell-average equality between `recoveryFun u z n` and `u` on every subinterval
`(k/(n+1), (k+1)/(n+1)]` (`k < n + 1`). -/
theorem setIntegral_recoveryFun_cell {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hz : braidesConstraint u z) {n k : ℕ} (hk : k < n + 1) :
    ∫ x in Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)),
      recoveryFun u z n x ∂unitLebesgue =
    ∫ x in Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)),
      u x ∂unitLebesgue := by
  let I : Set ℝ := Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
  let S (j : ℕ) : Set ℝ :=
    Set.Ioc ((j : ℝ) / ((n : ℝ) + 1)) (((j : ℝ) + cellFrac u z n j) / ((n : ℝ) + 1))
  have hcf := cellFrac_mem_Icc hz hk
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsub : S k ⊆ I := fun x hx ↦
    ⟨hx.1, hx.2.trans (div_le_div_of_nonneg_right (by linarith [hcf.2]) hn.le)⟩
  have h_eq : Set.EqOn (recoveryFun u z n) (fun x ↦ z + (S k).indicator (fun _ ↦ (1 : ℝ)) x) I := by
    intro x hx
    rw [recoveryFun_def]
    congr 1
    rw [Finset.sum_eq_single k]
    · intro j hj hjk
      refine Set.indicator_of_notMem (fun hxj ↦ hjk ?_) _
      exact mem_subCell_unique hz (Finset.mem_range.mp hj) hk hxj hx
    · intro hnot; exact (hnot (Finset.mem_range.mpr hk)).elim
  rw [setIntegral_congr_fun measurableSet_Ioc h_eq]
  have hS_int : IntegrableOn ((S k).indicator (fun _ ↦ (1 : ℝ))) I unitLebesgue :=
    ((integrableOn_const (hs := measure_ne_top _ _)).integrable_indicator
      measurableSet_Ioc).integrableOn
  rw [integral_add integrableOn_const hS_int, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr hsub, setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    mul_one]
  obtain ⟨h0, _, h2⟩ := cell_bounds hk
  have hSk_real : unitLebesgue.real (S k) = cellFrac u z n k / ((n : ℝ) + 1) := by
    have ha : (0 : ℝ) ≤ (k : ℝ) / ((n : ℝ) + 1) := h0
    have hab : (k : ℝ) / ((n : ℝ) + 1) ≤ ((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith [hcf.1]) hn.le
    have hb : ((k : ℝ) + cellFrac u z n k) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_div_of_nonneg_right (by linarith [hcf.2]) hn.le).trans h2
    rw [unitLebesgueReal_Ioc_of_mem_Icc ha hab hb]
    ring
  have hSk_eq : unitLebesgue.real (S k) = ∫ x in I, (u x - z) ∂unitLebesgue := by
    rw [hSk_real, cellFrac_def]
    have hn' : ((n : ℝ) + 1) ≠ 0 := hn.ne'
    change ((n : ℝ) + 1) * (∫ x in I, (u x - z) ∂unitLebesgue) / ((n : ℝ) + 1) = _
    field_simp
  rw [hSk_eq, integral_sub (L1.integrable_coeFn u).integrableOn integrableOn_const,
    setIntegral_const, smul_eq_mul]
  ring

/-- The total integral of `recoveryFun u z n` over `(0, 1)` equals `∫ u`. -/
theorem integral_recoveryFun {u : Lp ℝ 1 unitLebesgue} {z : ℝ} (hz : braidesConstraint u z)
    (n : ℕ) : ∫ x, recoveryFun u z n x ∂unitLebesgue = ∫ x, u x ∂unitLebesgue := by
  have hrec : Integrable (recoveryFun u z n) unitLebesgue :=
    (memLp_recoveryFun 1 u z n).integrable le_rfl
  rw [integral_eq_sum_cells n hrec, integral_eq_sum_cells n (L1.integrable_coeFn u)]
  exact Finset.sum_congr rfl fun k hk ↦ setIntegral_recoveryFun_cell hz (Finset.mem_range.mp hk)

/-- The Braides energy of `recoveryLp 1 u z n` equals the formula value at `z`. -/
theorem braidesEnergy_recoveryLp {u : Lp ℝ 1 unitLebesgue} {z : ℝ} (hz : braidesConstraint u z)
    (n : ℕ) :
    braidesEnergy (recoveryLp 1 u z n) =
      (((∫ x, u x ∂unitLebesgue - z) ^ 2 +
        (∫ x, u x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) := by
  have hae : ∀ᵐ x ∂unitLebesgue,
      (recoveryLp 1 u z n) x = z ∨ (recoveryLp 1 u z n) x = z + 1 :=
    (coeFn_recoveryLp 1 u z n).mono fun x hx ↦ hx ▸ recoveryFun_eq_pair hz n x
  have hint : ∫ x, (recoveryLp 1 u z n) x ∂unitLebesgue = ∫ x, u x ∂unitLebesgue :=
    (integral_congr_ae (coeFn_recoveryLp 1 u z n)).trans (integral_recoveryFun hz n)
  rw [(braidesEnergy_eq_of_ae_mem_pair hae).2, hint]

private lemma intervalStep_norm_le_ae {N : ℕ} (hN : 0 < N) (g : BoundedContinuousFunction ℝ ℝ) :
    ∀ᵐ x ∂unitLebesgue, ‖intervalStep 0 (1 / (N : ℝ)) g x‖ ≤ ‖g‖ := by
  refine ae_unitLebesgue_mem_unitIntervalOpen.mono fun x hx ↦ ?_
  rw [mem_unitIntervalOpen_iff] at hx
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  let i : ℕ := ⌊x / (1 / (N : ℝ))⌋₊
  have hx0 : 0 ≤ x / (1 / (N : ℝ)) := div_nonneg hx.1.le hδ.le
  have hlo : 0 + (i : ℝ) * (1 / (N : ℝ)) ≤ x := by
    have := mul_le_mul_of_nonneg_right (Nat.floor_le hx0) hδ.le
    rw [div_mul_cancel₀ _ hδ.ne'] at this
    simpa only [zero_add] using this
  have hhi : x < 0 + ((i : ℝ) + 1) * (1 / (N : ℝ)) := by
    have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (x / (1 / (N : ℝ)))) hδ
    rw [div_mul_cancel₀ _ hδ.ne'] at this
    simpa only [zero_add] using this
  rw [intervalStep_eq hδ g i ⟨hlo, hhi⟩]
  exact g.norm_coe_le_norm _

/-! ### Weak-$L^p$ convergence and line-122 recovery/counterexample -/

/-- For every `h ∈ L¹(0, 1)` and admissible `(u, z)`, `∫ h * recoveryFun u z n → ∫ h * u`. -/
theorem tendsto_integral_mul_recoveryFun {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hz : braidesConstraint u z) {h : ℝ → ℝ} (hh : Integrable h unitLebesgue) :
    Tendsto (fun n ↦ ∫ x, h x * recoveryFun u z n x ∂unitLebesgue)
      atTop (𝓝 (∫ x, h x * u x ∂unitLebesgue)) := by
  let M : ℝ := max |z| |z + 1|
  have hae_u : ∀ᵐ x ∂unitLebesgue, u x ∈ Set.Icc z (z + 1) :=
    braidesConstraint_iff_ae_mem_Icc.mp hz
  have hu_bdd : ∀ᵐ x ∂unitLebesgue, ‖u x‖ ≤ M := hae_u.mono fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hm1 : -M ≤ z := neg_le_of_abs_le (le_max_left _ _)
    have hm2 : z + 1 ≤ M := (le_abs_self _).trans (le_max_right _ _)
    exact ⟨hm1.trans hx.1, hx.2.trans hm2⟩
  have hrec_bdd (n : ℕ) : ∀ᵐ x ∂unitLebesgue, ‖recoveryFun u z n x‖ ≤ M :=
    ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]
      rcases recoveryFun_eq_pair hz n x with h0 | h1
      · calc |recoveryFun u z n x| = |z| := by rw [h0]
          _ ≤ M := le_max_left _ _
      · calc |recoveryFun u z n x| = |z + 1| := by rw [h1]
          _ ≤ M := le_max_right _ _
  have hmul_u : Integrable (fun x ↦ h x * u x) unitLebesgue := by
    have := hh.bdd_mul (Lp.aestronglyMeasurable u) hu_bdd
    simpa only [mul_comm] using this
  have hmul_rec (n : ℕ) : Integrable (fun x ↦ h x * recoveryFun u z n x) unitLebesgue := by
    have := hh.bdd_mul (measurable_recoveryFun u z n).aestronglyMeasurable (hrec_bdd n)
    simpa only [mul_comm] using this
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN, g, hg_approx⟩ :=
    (integrable_of_unitLebesgue_integrableOn hh).exists_intervalStep_integral_norm_sub_le
      zero_lt_one (half_pos hε)
  let s : ℝ → ℝ := intervalStep 0 (1 / (N : ℝ)) g
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ : (0 : ℝ) < 1 / (N : ℝ) := one_div_pos.mpr hNpos
  have hvol : unitLebesgue = volume.restrict (Set.Ioc 0 1) := by
    rw [unitLebesgue_def, unitIntervalOpen_def]
    exact Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1))
  have hs_approx : ∫ x, |s x - h x| ∂unitLebesgue ≤ ε / 2 := by
    rw [hvol]
    simpa [s, Real.norm_eq_abs, sub_zero, one_div] using hg_approx
  have hs_int : Integrable s unitLebesgue := by
    rw [hvol]
    exact integrableOn_intervalStep 0 1 (1 / (N : ℝ)) g
  have hdiff_bdd (n : ℕ) : ∀ᵐ x ∂unitLebesgue, |recoveryFun u z n x - u x| ≤ 1 := by
    filter_upwards [hae_u] with x hx
    rw [abs_le]
    rcases recoveryFun_eq_pair hz n x with h0 | h1
    · rw [h0]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rw [h1]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (((N : ℝ) + 1) * ‖g‖ / (ε / 2))
  refine ⟨n₀, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub (hmul_rec n) hmul_u]
  have hmul_s : Integrable (fun x ↦ s x * (recoveryFun u z n x - u x)) unitLebesgue := by
    have hae_diff : ∀ᵐ x ∂unitLebesgue, ‖recoveryFun u z n x - u x‖ ≤ 1 :=
      (hdiff_bdd n).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx
    have hmeas : AEStronglyMeasurable (fun x ↦ recoveryFun u z n x - u x) unitLebesgue :=
      (measurable_recoveryFun u z n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable u)
    simpa only [mul_comm] using hs_int.bdd_mul hmeas hae_diff
  have hmul_hs : Integrable (fun x ↦ (h x - s x) * (recoveryFun u z n x - u x)) unitLebesgue := by
    have hae_diff : ∀ᵐ x ∂unitLebesgue, ‖recoveryFun u z n x - u x‖ ≤ 1 :=
      (hdiff_bdd n).mono fun x hx ↦ by simpa only [Real.norm_eq_abs] using hx
    have hmeas : AEStronglyMeasurable (fun x ↦ recoveryFun u z n x - u x) unitLebesgue :=
      (measurable_recoveryFun u z n).aestronglyMeasurable.sub (Lp.aestronglyMeasurable u)
    convert (hh.sub hs_int).bdd_mul hmeas hae_diff using 1
    ext x
    simp only [Pi.sub_apply]
    ring
  have hsplit : (fun x ↦ h x * recoveryFun u z n x - h x * u x) =
      fun x ↦ (h x - s x) * (recoveryFun u z n x - u x) +
        s x * (recoveryFun u z n x - u x) := by
    ext x; ring
  rw [hsplit, integral_add hmul_hs hmul_s]
  have hterm1 : |∫ x, (h x - s x) * (recoveryFun u z n x - u x) ∂unitLebesgue| ≤ ε / 2 := by
    rw [← Real.norm_eq_abs]
    have hs_norm : ∫ x, ‖s x - h x‖ ∂unitLebesgue ≤ ε / 2 := by
      simpa only [Real.norm_eq_abs] using hs_approx
    refine ((norm_integral_le_integral_norm _).trans ?_).trans hs_norm
    refine integral_mono_ae hmul_hs.norm (hs_int.sub hh).norm ?_
    filter_upwards [hdiff_bdd n] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_sub_comm (h x) (s x)]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  let cell (k : ℕ) : Set ℝ := Set.Ioc ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1))
  let bad : Finset ℕ := (Finset.range (n + 1)).filter fun k ↦
    ((⌊((k : ℝ) / ((n : ℝ) + 1)) * (N : ℝ)⌋₊ : ℝ) + 1) / (N : ℝ) <
      ((k : ℝ) + 1) / ((n : ℝ) + 1)
  have hgood (k : ℕ) (hk : k ∈ Finset.range (n + 1)) (hnot : k ∉ bad) :
      ∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue = 0 := by
    simp only [bad, Finset.mem_filter, hk, true_and, not_lt] at hnot
    let m : ℕ := ⌊((k : ℝ) / ((n : ℝ) + 1)) * (N : ℝ)⌋₊
    have hnonneg : 0 ≤ ((k : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) := by positivity
    have hm_le : 0 + (m : ℝ) * (1 / (N : ℝ)) ≤ (k : ℝ) / ((n : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right (Nat.floor_le hnonneg) hδ.le
      have h1 : ((k : ℝ) / ((n : ℝ) + 1)) * (N : ℝ) * (1 / (N : ℝ)) =
          (k : ℝ) / ((n : ℝ) + 1) := by field_simp [hNpos.ne']
      simpa only [zero_add, h1] using this
    have hm_hi : ((k : ℝ) + 1) / ((n : ℝ) + 1) ≤ 0 + ((m : ℝ) + 1) * (1 / (N : ℝ)) := by
      simpa only [zero_add, mul_one_div] using hnot
    have hconst : ∀ᵐ x ∂unitLebesgue.restrict (cell k),
        s x = g (0 + (m : ℝ) * (1 / (N : ℝ))) := by
      have hae_sub : ∀ᵐ x ∂unitLebesgue.restrict (cell k),
          x ∈ Set.Ioo ((k : ℝ) / ((n : ℝ) + 1)) (((k : ℝ) + 1) / ((n : ℝ) + 1)) := by
        have hdiff : volume ({((k : ℝ) + 1) / ((n : ℝ) + 1)} : Set ℝ) = 0 := measure_singleton _
        have hnull : unitLebesgue {((k : ℝ) + 1) / ((n : ℝ) + 1)} = 0 := by
          rw [unitLebesgue_apply]
          exact le_antisymm ((measure_mono Set.inter_subset_left).trans_eq hdiff) bot_le
        have hne : ∀ᵐ x ∂unitLebesgue, x ≠ ((k : ℝ) + 1) / ((n : ℝ) + 1) :=
          ae_iff.mpr (by simpa using hnull)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne] with x hx hne'
        exact ⟨hx.1, lt_of_le_of_ne hx.2 hne'⟩
      refine hae_sub.mono fun x hx ↦
        intervalStep_eq hδ g m ⟨hm_le.trans hx.1.le, hx.2.trans_le hm_hi⟩
    have hae_mul : (fun x ↦ s x * (recoveryFun u z n x - u x)) =ᵐ[unitLebesgue.restrict (cell k)]
        fun x ↦ g (0 + (m : ℝ) * (1 / (N : ℝ))) * (recoveryFun u z n x - u x) :=
      hconst.mono fun x hx ↦ by dsimp only; rw [hx]
    rw [integral_congr_ae hae_mul, integral_const_mul,
      integral_sub ((memLp_recoveryFun 1 u z n).integrable le_rfl).integrableOn
        (L1.integrable_coeFn u).integrableOn,
      setIntegral_recoveryFun_cell hz (Finset.mem_range.mp hk), sub_self, mul_zero]
  have hbad_card : bad.card ≤ N + 1 := by
    let f (k : ℕ) : ℕ := ⌊((k : ℝ) / ((n : ℝ) + 1)) * (N : ℝ)⌋₊ + 1
    refine (Finset.card_le_card_of_injOn f (fun k hk ↦ ?_)
      (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)).trans_eq (Finset.card_range (N + 1))
    · simp only [bad, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
      have hklt : (k : ℝ) / ((n : ℝ) + 1) < 1 := by
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact (div_lt_one hn1).mpr (by exact_mod_cast hk.1)
      have hfloor : ⌊((k : ℝ) / ((n : ℝ) + 1)) * (N : ℝ)⌋₊ < N := by
        refine Nat.floor_lt' hN.ne' |>.mpr ?_
        have := mul_lt_mul_of_pos_right hklt hNpos
        simpa using this
      simpa only [Finset.coe_range, Set.mem_Iio, f] using Nat.add_lt_add_right hfloor 1
    · simp only [bad, Finset.mem_filter, Finset.mem_range, Finset.mem_coe] at hk₁ hk₂
      have hpt1 : ((f k₁ : ℝ) / (N : ℝ)) ∈
          Set.Ioo ((k₁ : ℝ) / ((n : ℝ) + 1)) (((k₁ : ℝ) + 1) / ((n : ℝ) + 1)) := by
        have h1 : (k₁ : ℝ) / ((n : ℝ) + 1) < ((f k₁ : ℝ)) / (N : ℝ) := by
          have := Nat.lt_floor_add_one (((k₁ : ℝ) / ((n : ℝ) + 1)) * (N : ℝ))
          rw [lt_div_iff₀ hNpos]
          simpa only [f, Nat.cast_add, Nat.cast_one] using this
        exact ⟨h1, by simpa only [f, Nat.cast_add, Nat.cast_one] using hk₁.2⟩
      have hpt2 : ((f k₂ : ℝ) / (N : ℝ)) ∈
          Set.Ioo ((k₂ : ℝ) / ((n : ℝ) + 1)) (((k₂ : ℝ) + 1) / ((n : ℝ) + 1)) := by
        have h1 : (k₂ : ℝ) / ((n : ℝ) + 1) < ((f k₂ : ℝ)) / (N : ℝ) := by
          have := Nat.lt_floor_add_one (((k₂ : ℝ) / ((n : ℝ) + 1)) * (N : ℝ))
          rw [lt_div_iff₀ hNpos]
          simpa only [f, Nat.cast_add, Nat.cast_one] using this
        exact ⟨h1, by simpa only [f, Nat.cast_add, Nat.cast_one] using hk₂.2⟩
      rw [← heq] at hpt2
      by_contra hne
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((k₁ : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k₂ : ℝ) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn1.le
        linarith [hpt1.2, hpt2.1]
      · have : ((k₂ : ℝ) + 1) / ((n : ℝ) + 1) ≤ (k₁ : ℝ) / ((n : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) hn1.le
        linarith [hpt2.2, hpt1.1]
  have hterm2 : |∫ x, s x * (recoveryFun u z n x - u x) ∂unitLebesgue| < ε / 2 := by
    rw [integral_eq_sum_cells n hmul_s]
    have hsum_eq : ∑ k ∈ Finset.range (n + 1),
        ∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue =
        ∑ k ∈ bad, ∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue := by
      have hsub : bad ⊆ Finset.range (n + 1) := Finset.filter_subset _ _
      rw [← Finset.sum_sdiff hsub]
      have hzero : ∑ k ∈ Finset.range (n + 1) \ bad,
          ∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue = 0 :=
        Finset.sum_eq_zero fun k hk ↦
          hgood k (Finset.mem_sdiff.mp hk).1 (Finset.mem_sdiff.mp hk).2
      rw [hzero, zero_add]
    rw [hsum_eq]
    have hcell_bound (k : ℕ) (hk : k ∈ bad) :
        |∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue| ≤
          ‖g‖ / ((n : ℝ) + 1) := by
      have hk' : k < n + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      rw [← Real.norm_eq_abs]
      calc
        ‖∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue‖
          ≤ ∫ x in cell k, ‖s x * (recoveryFun u z n x - u x)‖ ∂unitLebesgue :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in cell k, ‖g‖ ∂unitLebesgue := by
            refine integral_mono_ae hmul_s.integrableOn.norm integrableOn_const ?_
            filter_upwards [ae_restrict_of_ae (intervalStep_norm_le_ae hN g),
              ae_restrict_of_ae (hdiff_bdd n)] with x hgx hdx
            rw [norm_mul, Real.norm_eq_abs (recoveryFun u z n x - u x)]
            exact (mul_le_mul hgx hdx (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
        _ = ‖g‖ * (1 / ((n : ℝ) + 1)) := by
            rw [setIntegral_const, smul_eq_mul, unitLebesgueReal_cell hk', mul_comm]
        _ = ‖g‖ / ((n : ℝ) + 1) := mul_one_div _ _
    have hsum_le : |∑ k ∈ bad, ∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue| ≤
        (bad.card : ℝ) * (‖g‖ / ((n : ℝ) + 1)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ k ∈ bad, |∫ x in cell k, s x * (recoveryFun u z n x - u x) ∂unitLebesgue|
          ≤ ∑ _k ∈ bad, (‖g‖ / ((n : ℝ) + 1)) := Finset.sum_le_sum hcell_bound
        _ = (bad.card : ℝ) * (‖g‖ / ((n : ℝ) + 1)) := by simp [Finset.sum_const]
    have hgn : (bad.card : ℝ) * (‖g‖ / ((n : ℝ) + 1)) ≤
        ((N : ℝ) + 1) * ‖g‖ / ((n : ℝ) + 1) := by
      have hcard_r : (bad.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hbad_card
      have hdiv_nn : 0 ≤ ‖g‖ / ((n : ℝ) + 1) := div_nonneg (norm_nonneg g) (by positivity)
      calc
        (bad.card : ℝ) * (‖g‖ / ((n : ℝ) + 1)) ≤ ((N : ℝ) + 1) * (‖g‖ / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_r hdiv_nn
        _ = ((N : ℝ) + 1) * ‖g‖ / ((n : ℝ) + 1) := mul_div_assoc' _ _ _
    have hlt_half : ((N : ℝ) + 1) * ‖g‖ / ((n : ℝ) + 1) < ε / 2 := by
      have hn0_lt : ((N : ℝ) + 1) * ‖g‖ / (ε / 2) < (n : ℝ) + 1 :=
        hn₀.trans_le (by exact_mod_cast Nat.le_add_right_of_le hn)
      rwa [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        ← div_lt_iff₀' (half_pos hε)]
    exact hsum_le.trans_lt (hgn.trans_lt hlt_half)
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Weak convergence of `recoveryLp p (LpToL1CLM p u) z n` to `u` in `Lᵖ(0, 1)` for `1 ≤ p < ∞`. -/
theorem tendsto_toWeakSpace_recoveryLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {u : Lp ℝ p unitLebesgue} {z : ℝ}
    (hz : braidesConstraint (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) z) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ p unitLebesgue)
      (recoveryLp p (Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u) z n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ p unitLebesgue) u)) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro φ
  let u₁ : Lp ℝ 1 unitLebesgue := Lp.ofExponentLEL ℝ ℝ (Fact.out : 1 ≤ p) u
  have hu₁ : ⇑u₁ =ᵐ[unitLebesgue] ⇑u :=
    Filter.EventuallyEq.of_eq (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (Fact.out : 1 ≤ p) u)
  rcases eq_or_lt_of_le (Fact.out : 1 ≤ p) with rfl | hp1
  · let h : ℝ → ℝ := ⇑((Lp.dualOneEquiv ℝ unitLebesgue).symm φ)
    have hh : Integrable h unitLebesgue := (Lp.memLp _).integrable le_top
    have hval (n : ℕ) :
        φ (recoveryLp 1 u₁ z n) = ∫ x, h x * recoveryFun u₁ z n x ∂unitLebesgue := by
      rw [← Lp.integral_dualOneEquiv_symm_mul φ (recoveryLp 1 u₁ z n)]
      exact integral_congr_ae ((coeFn_recoveryLp 1 u₁ z n).mono fun x hx ↦ by
        dsimp only [h]; rw [hx])
    have hu_val : φ u = ∫ x, h x * u₁ x ∂unitLebesgue := by
      rw [← Lp.integral_dualOneEquiv_symm_mul φ u]
      exact integral_congr_ae (hu₁.mono fun x hx ↦ by dsimp only [h]; rw [hx])
    refine Filter.Tendsto.congr (fun n ↦ (hval n).symm) ?_
    rw [hu_val]
    exact tendsto_integral_mul_recoveryFun hz hh
  · let q : ℝ≥0∞ := p.conjExponent
    have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
    have hqp : q.HolderConjugate p := hpq.symm
    have hq1 : Fact (1 ≤ q) := ⟨hqp.one_le⟩
    let h : ℝ → ℝ := ⇑((Lp.dualEquiv ℝ unitLebesgue q p hp1 hp).symm φ)
    have hh : Integrable h unitLebesgue := (Lp.memLp _).integrable hqp.one_le
    have hval (n : ℕ) :
        φ (recoveryLp p u₁ z n) = ∫ x, h x * recoveryFun u₁ z n x ∂unitLebesgue := by
      rw [← Lp.integral_dualEquiv_symm_mul (p := q) hp1 hp φ (recoveryLp p u₁ z n)]
      exact integral_congr_ae ((coeFn_recoveryLp p u₁ z n).mono fun x hx ↦ by
        dsimp only [h]; rw [hx])
    have hu_val : φ u = ∫ x, h x * u₁ x ∂unitLebesgue := by
      rw [← Lp.integral_dualEquiv_symm_mul (p := q) hp1 hp φ u]
      exact integral_congr_ae (hu₁.mono fun x hx ↦ by dsimp only [h]; rw [hx])
    refine Filter.Tendsto.congr (fun n ↦ (hval n).symm) ?_
    rw [hu_val]
    exact tendsto_integral_mul_recoveryFun hz hh

/-- Weak-$L^1$ convergence of `recoveryLp 1 u z n` to `u` under `braidesConstraint u z`. -/
theorem tendsto_toWeakSpace_recoveryLp_one {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hz : braidesConstraint u z) :
    Tendsto (fun n ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (recoveryLp 1 u z n))
      atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) := by
  have hu₁ : Lp.ofExponentLEL ℝ ℝ (Fact.out : (1 : ℝ≥0∞) ≤ 1) u = u :=
    Lp.ofExponentLEL_self u
  have h := tendsto_toWeakSpace_recoveryLp (p := 1) ENNReal.one_ne_top (u := u) (z := z)
    (by rwa [hu₁])
  rwa [hu₁] at h

/-- Whenever `braidesConstraint u z` holds, there exists a sequence
`v : ℕ → Lp ℝ 1 unitLebesgue` taking values a.e. in `{z, z + 1}`, converging weakly in `L¹(0, 1)`
to `u`, and achieving energy `2t² - 2t + 1` where `t = ∫ x, u x ∂unitLebesgue - z`. -/
theorem exists_recoverySeq_achieving_two_mul_sq_sub {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (hz : braidesConstraint u z) :
    ∃ v : ℕ → Lp ℝ 1 unitLebesgue,
      (∀ j, ∀ᵐ x ∂unitLebesgue, v j x = z ∨ v j x = z + 1) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) ∧
      Tendsto (fun j ↦ braidesEnergy (v j)) atTop
        (𝓝 (((2 * (∫ x, u x ∂unitLebesgue - z) ^ 2 -
          2 * (∫ x, u x ∂unitLebesgue - z) + 1 : ℝ) : EReal))) := by
  refine ⟨recoveryLp 1 u z, fun j ↦ ?_, tendsto_toWeakSpace_recoveryLp_one hz, ?_⟩
  · exact (coeFn_recoveryLp 1 u z j).mono fun x hx ↦ hx ▸ recoveryFun_eq_pair hz j x
  · have hconst (j : ℕ) : braidesEnergy (recoveryLp 1 u z j) =
        (((2 * (∫ x, u x ∂unitLebesgue - z) ^ 2 -
          2 * (∫ x, u x ∂unitLebesgue - z) + 1 : ℝ) : EReal)) := by
      rw [braidesEnergy_recoveryLp hz j]
      congr 1
      ring
    simp_rw [hconst]
    exact tendsto_const_nhds

/-- Whenever `braidesConstraint u z` holds with `∫ u - z ≠ 0`, no sequence `v` taking values a.e.
in `{z, z + 1}` and converging weakly in `L¹(0, 1)` to `u` can achieve `2t² + 2t + 1` with
`t = ∫ x, u x ∂unitLebesgue - z`. -/
theorem not_exists_recoverySeq_achieving_two_mul_sq_add {u : Lp ℝ 1 unitLebesgue} {z : ℝ}
    (ht : ∫ x, u x ∂unitLebesgue - z ≠ 0) :
    ¬ ∃ v : ℕ → Lp ℝ 1 unitLebesgue,
      (∀ j, ∀ᵐ x ∂unitLebesgue, v j x = z ∨ v j x = z + 1) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
        atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) u)) ∧
      Tendsto (fun j ↦ braidesEnergy (v j)) atTop
        (𝓝 (((2 * (∫ x, u x ∂unitLebesgue - z) ^ 2 +
          2 * (∫ x, u x ∂unitLebesgue - z) + 1 : ℝ) : EReal))) := by
  rintro ⟨v, hv_pair, hv_weak, hv_lim⟩
  let t : ℝ := ∫ x, u x ∂unitLebesgue - z
  have hint_lim : Tendsto (fun j ↦ ∫ x, v j x ∂unitLebesgue) atTop
      (𝓝 (∫ x, u x ∂unitLebesgue)) :=
    tendsto_integral_of_tendsto_toWeakSpace hv_weak
  have htrue_lim : Tendsto (fun j ↦ braidesEnergy (v j)) atTop
      (𝓝 (((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal))) := by
    have heq (j : ℕ) : braidesEnergy (v j) =
        (((∫ x, v j x ∂unitLebesgue - z) ^ 2 +
          (∫ x, v j x ∂unitLebesgue - z - 1) ^ 2 : ℝ) : EReal) :=
      (braidesEnergy_eq_of_ae_mem_pair (hv_pair j)).2
    simp_rw [heq]
    have hgoal : (((2 * t ^ 2 - 2 * t + 1 : ℝ) : EReal)) =
        (((t ^ 2 + (t - 1) ^ 2 : ℝ) : EReal)) := by
      congr 1; ring
    rw [hgoal]
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    exact ((hint_lim.sub_const z).pow 2).add (((hint_lim.sub_const z).sub_const 1).pow 2)
  have heq_ereal := tendsto_nhds_unique htrue_lim hv_lim
  rw [EReal.coe_eq_coe_iff] at heq_ereal
  apply ht
  dsimp only [t] at heq_ereal
  linarith

/-- For the constant function `u = Lp.const 1 unitLebesgue (1 / 2)` and `z = 0`,
`braidesConstraint u z` holds (`t = 1 / 2`), yet no `{0, 1}`-valued sequence weakly converging to
`u` achieves energy `2t² + 2t + 1 = 5 / 2`. -/
theorem not_exists_recoverySeq_two_mul_sq_add_const_half :
    braidesConstraint (Lp.const 1 unitLebesgue (1 / 2)) 0 ∧
      ¬ ∃ v : ℕ → Lp ℝ 1 unitLebesgue,
        (∀ j, ∀ᵐ x ∂unitLebesgue, v j x = (0 : ℝ) ∨ v j x = (0 : ℝ) + 1) ∧
        Tendsto (fun j ↦ toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (v j))
          atTop (𝓝 (toWeakSpace ℝ (Lp ℝ 1 unitLebesgue) (Lp.const 1 unitLebesgue (1 / 2)))) ∧
        Tendsto (fun j ↦ braidesEnergy (v j)) atTop
          (𝓝 (((2 * (∫ x, (Lp.const 1 unitLebesgue (1 / 2)) x ∂unitLebesgue - 0) ^ 2 +
            2 * (∫ x, (Lp.const 1 unitLebesgue (1 / 2)) x ∂unitLebesgue - 0) + 1 : ℝ) :
              EReal))) := by
  refine ⟨?_, not_exists_recoverySeq_achieving_two_mul_sq_add ?_⟩
  · rw [braidesConstraint_iff, essInfEReal_const, essSupEReal_const, EReal.coe_le_coe_iff,
      EReal.coe_le_coe_iff]
    constructor <;> norm_num
  · rw [integral_lpConst]
    norm_num

end Papers.arxiv_2212_11200

end

end
