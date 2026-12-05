module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Dolbeault, David Krieg, Mario
   Ullrich, "A sharp upper bound for sampling numbers in $L_{2}$", arXiv:2204.12621,
   https://arxiv.org/abs/2204.12621, DOI: https://doi.org/10.1016/j.acha.2022.12.001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12621.HilbertCorollaries
public import Papers.arxiv_2204_12621.TensorProducts
public import Papers.arxiv_2204_12621.GeneralClasses

import Mathlib.Analysis.PSeries

/-!
# Tensor-Product RKHS Examples and Joint Intended-Domain Non-Vacuity

Formalization of `Example \ref{ex:tp}` (`main.tex` L1603--1639, `\eqref{eq:tp}`) of Dolbeault,
Krieg, and Ullrich (`arXiv:2204.12621v1`), together with explicit joint intended-domain
non-vacuity witnesses for all headline theorems of the formalization under standard Lean axioms.

## Main declarations

* `ex_tp_of_kolmogorovWidthE`, `ex_tp`: `Example \ref{ex:tp}` (`\eqref{eq:tp}`), proving
  $g_n(F_d) \lesssim n^{-\alpha} (\log n)^{\alpha (d - 1)}$ for the $d$-fold tensor product
  `RKHS.FinTensorProdSpace` whenever $d \ge 1$, $\alpha > 1/2$, and $g_n(F) \lesssim n^{-\alpha}$
  (or $d_n(F) \lesssim n^{-\alpha}$).
* `ex_tp_asymp`: asymptotic equivalence transfer (`main.tex` L1628--1633): if
  $d_n(F) \asymp n^{-\alpha}$ with $\alpha > 1/2$, then
  $d_n(F_d) \asymp g_n(F_d) \asymp n^{-\alpha} (\log n)^{\alpha (d - 1)}$.
* `nonvacuity_main_theorem_and_local`, `nonvacuity_thm_non_Hilbert_and_boundary`,
  `nonvacuity_ex_tp`: simultaneous non-degenerate witnesses verifying that all standing and local
  hypotheses of the headline theorems hold jointly on infinite-rank RKHS and dyadic classes.

## Source correspondence

* `main.tex` (`arXiv:2204.12621v1`, Section 8,
  `Example \ref{ex:tp}` L1603--1639, `\eqref{eq:tp}` L1623--1625).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12621

open Filter InnerProductSpace MeasureTheory TopologicalSpace
open scoped BigOperators ENNReal NNReal Topology

/-! ### 1. Finite Trace and All-Index Singular-Value Upgrades -/

section WidthUpgrades

private lemma rkhsFiniteTrace_of_kolmogorovWidthE_inv_pow {D H : Type*}
    {_mD : MeasurableSpace D} {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] [RKHS ℂ H D ℂ]
    (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) {α C₀ : ℝ} (hα : 1 / 2 < α) (hC₀ : 0 ≤ C₀)
    {N₀ : ℕ} (hdk : ∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤ ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α))) :
    rkhsFiniteTrace H μ := by
  rw [rkhsFiniteTrace_iff_summable_kolmogorovWidthE_sq hmem]
  let M : ℕ := max 1 N₀
  rw [← summable_nat_add_iff M]
  have hsum_base : Summable fun n : ℕ ↦ C₀ ^ 2 * ((n : ℝ) + 1) ^ (-(2 * α)) := by
    have h1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(2 * α)) :=
      ((Real.summable_one_div_nat_add_rpow 1 (2 * α)).mpr (by linarith)).congr fun n ↦ by
        rw [abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1), one_div,
          ← Real.rpow_neg (by positivity)]
    exact h1.mul_left (C₀ ^ 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum_base
  have hk_N₀ : N₀ ≤ n + M := (le_max_right 1 N₀).trans (Nat.le_add_left M n)
  have hk_pos : (0 : ℝ) < ((n + M : ℕ) : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N₀).trans (Nat.le_add_left M n))
  have hrhs_nn : 0 ≤ C₀ * ((n + M : ℕ) : ℝ) ^ (-α) :=
    mul_nonneg hC₀ (Real.rpow_nonneg hk_pos.le _)
  have hle : (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) (n + M)).toReal ≤
      C₀ * ((n + M : ℕ) : ℝ) ^ (-α) :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdk (n + M) hk_N₀)).trans_eq
      (ENNReal.toReal_ofReal hrhs_nn)
  have hsq : (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) (n + M)).toReal ^ 2 ≤
      C₀ ^ 2 * ((n + M : ℕ) : ℝ) ^ (-(2 * α)) := by
    refine (pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (((n + M : ℕ) : ℝ) ^ (-α)) 2, ← Real.rpow_mul hk_pos.le]
    congr 2; push_cast; ring
  have hk_rpow : ((n + M : ℕ) : ℝ) ^ (-(2 * α)) ≤ ((n : ℝ) + 1) ^ (-(2 * α)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by exact_mod_cast show n + 1 ≤ n + M by have := le_max_left 1 N₀; omega) (by linarith)
  exact hsq.trans (mul_le_mul_of_nonneg_left hk_rpow (sq_nonneg C₀))

private lemma rkhsSingVal_le_add_one_rpow {D H : Type*} {_mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) {α C₀ : ℝ} (hα : 0 < α)
    (hC₀ : 0 ≤ C₀) {N₀ : ℕ}
    (hdk : ∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤ ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α))) :
    ∃ C : ℝ, ∀ k : ℕ, rkhsSingVal H μ hmem k ≤ C * ((k : ℝ) + 1) ^ (-α) := by
  let N₁ : ℕ := max 1 N₀
  let C : ℝ := max (rkhsSingVal H μ hmem 0 * ((N₁ : ℝ) + 1) ^ α) (C₀ * (2 : ℝ) ^ α)
  refine ⟨C, fun k ↦ ?_⟩
  by_cases hk : k < N₁
  · have hk1 : (k : ℝ) + 1 ≤ (N₁ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk.le 1
    have hrpow : ((k : ℝ) + 1) ^ α ≤ ((N₁ : ℝ) + 1) ^ α :=
      Real.rpow_le_rpow (by positivity) hk1 hα.le
    have hmul1 : (1 : ℝ) ≤ ((N₁ : ℝ) + 1) ^ α * ((k : ℝ) + 1) ^ (-α) := by
      have heq : ((k : ℝ) + 1) ^ α * ((k : ℝ) + 1) ^ (-α) = 1 := by
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
      exact heq.symm.trans_le
        (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg (by positivity) _))
    calc rkhsSingVal H μ hmem k
        ≤ rkhsSingVal H μ hmem 0 := rkhsSingVal_antitone (Nat.zero_le k)
      _ ≤ rkhsSingVal H μ hmem 0 * (((N₁ : ℝ) + 1) ^ α * ((k : ℝ) + 1) ^ (-α)) :=
          le_mul_of_one_le_right (rkhsSingVal_nonneg 0) hmul1
      _ = (rkhsSingVal H μ hmem 0 * ((N₁ : ℝ) + 1) ^ α) * ((k : ℝ) + 1) ^ (-α) := by ring
      _ ≤ C * ((k : ℝ) + 1) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
  · have hk_ge : N₁ ≤ k := not_lt.mp hk
    have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk_ge
    have hkN₀ : N₀ ≤ k := (le_max_right 1 N₀).trans hk_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hdk_k : rkhsSingVal H μ hmem k ≤ C₀ * (k : ℝ) ^ (-α) := by
      rw [← toReal_kolmogorovWidthE_rkhsUnitBall]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdk k hkN₀)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC₀ (Real.rpow_nonneg hk_pos.le _)))
    have hk2 : (k : ℝ) + 1 ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ 2 * k)
    have hrpow : (2 : ℝ) ^ (-α) * (k : ℝ) ^ (-α) ≤ ((k : ℝ) + 1) ^ (-α) := by
      rw [← Real.mul_rpow zero_le_two hk_pos.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hk2 (by linarith)
    have hinv : (k : ℝ) ^ (-α) ≤ (2 : ℝ) ^ α * ((k : ℝ) + 1) ^ (-α) := by
      have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg zero_le_two α)
      rwa [← mul_assoc, ← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, one_mul]
        at hmul
    calc rkhsSingVal H μ hmem k
        ≤ C₀ * ((2 : ℝ) ^ α * ((k : ℝ) + 1) ^ (-α)) :=
          hdk_k.trans (mul_le_mul_of_nonneg_left hinv hC₀)
      _ = (C₀ * (2 : ℝ) ^ α) * ((k : ℝ) + 1) ^ (-α) := by ring
      _ ≤ C * ((k : ℝ) + 1) ^ (-α) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

private lemma le_rkhsSingVal_add_one_rpow {D H : Type*} {_mD : MeasurableSpace D}
    {μ : Measure D} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ) {α c₀ : ℝ} (hα : 0 < α)
    (hc₀ : 0 < c₀) {N₀ : ℕ}
    (hdk : ∀ n ≥ N₀, ENNReal.ofReal (c₀ * (n : ℝ) ^ (-α)) ≤
      Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
        (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * ((k : ℝ) + 1) ^ (-α) ≤ rkhsSingVal H μ hmem k := by
  let N₁ : ℕ := max 1 N₀
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 N₀)
  let c : ℝ := min (c₀ * (N₁ : ℝ) ^ (-α)) c₀
  have hc_pos : 0 < c := lt_min (mul_pos hc₀ (Real.rpow_pos_of_pos hN₁_pos _)) hc₀
  refine ⟨c, hc_pos, fun k ↦ ?_⟩
  by_cases hk : k < N₁
  · have hN₁_lb := hdk N₁ (le_max_right 1 N₀)
    rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := hmem),
      ENNReal.ofReal_le_ofReal_iff (rkhsSingVal_nonneg N₁)] at hN₁_lb
    have hrpow_le1 : ((k : ℝ) + 1) ^ (-α) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg k (α := ℝ)])
        (by linarith)
    calc c * ((k : ℝ) + 1) ^ (-α)
        ≤ (c₀ * (N₁ : ℝ) ^ (-α)) * 1 :=
          mul_le_mul (min_le_left _ _) hrpow_le1 (Real.rpow_nonneg (by positivity) _)
            (mul_nonneg hc₀.le (Real.rpow_nonneg hN₁_pos.le _))
      _ = c₀ * (N₁ : ℝ) ^ (-α) := mul_one _
      _ ≤ rkhsSingVal H μ hmem N₁ := hN₁_lb
      _ ≤ rkhsSingVal H μ hmem k := rkhsSingVal_antitone hk.le
  · have hk_ge : N₁ ≤ k := not_lt.mp hk
    have hk1 : 1 ≤ k := (le_max_left 1 N₀).trans hk_ge
    have hkN₀ : N₀ ≤ k := (le_max_right 1 N₀).trans hk_ge
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk_lb := hdk k hkN₀
    rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := hmem),
      ENNReal.ofReal_le_ofReal_iff (rkhsSingVal_nonneg k)] at hk_lb
    have hrpow : ((k : ℝ) + 1) ^ (-α) ≤ (k : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hk_pos (by linarith) (by linarith)
    exact ((mul_le_mul (min_le_right _ _) hrpow (Real.rpow_nonneg (by positivity) _) hc₀.le)).trans
      hk_lb

end WidthUpgrades

/-! ### 2. Tensor-Product RKHS Example (`Example \ref{ex:tp}`, `\eqref{eq:tp}`) -/

section TensorProductExample

/-- **Tensor-product RKHS sampling bound from univariate Kolmogorov widths (`main.tex`,
, `\eqref{eq:tp}`, L1603--1639).** If $d \ge 1$, $\alpha > 1/2$, and a separable
RKHS $H$ on $D$ satisfies $d_n(F) \le C_0 n^{-\alpha}$ for all $n \ge N_0$, then the unit ball
$F_d$ of the $d$-fold tensor product `RKHS.FinTensorProdSpace` on $D^d$ satisfies
$g_n(F_d) \lesssim n^{-\alpha} (\log n)^{\alpha(d - 1)}$. -/
theorem ex_tp_of_kolmogorovWidthE (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 1 / 2 < α)
    {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [SigmaFinite μ] [Nonempty D]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {N₀ : ℕ}
    (hdk : ∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
      (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤ ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α))) :
    let Hd := RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)
    let μd := Measure.pi fun _ : Fin d ↦ μ
    ∃ C_d : ℝ, 0 < C_d ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ≤
        ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) := by
  intro Hd μd
  have htrace : rkhsFiniteTrace H μ := rkhsFiniteTrace_of_kolmogorovWidthE_inv_pow hmem hα hC₀ hdk
  have hmem_d : ∀ f : Hd, MemLp (f : (Fin d → D) → ℂ) 2 μd :=
    memLp_finTensorProdSpace d hmem htrace
  have : SeparableSpace Hd := separableSpace_finTensorProdSpace d D H
  have hα_pos : 0 < α := by linarith
  obtain ⟨C, h_ub⟩ := rkhsSingVal_le_add_one_rpow hmem hα_pos hC₀ hdk
  obtain ⟨C_sv, N_sv, hC_sv, hN_sv⟩ :=
    rkhsSingVal_finTensorProdSpace_inv_pow_le hd hmem htrace hmem_d hα_pos h_ub
  let β : ℝ := -(α * ((d - 1 : ℕ) : ℝ))
  have hd_tensor : ∀ n ≥ N_sv, Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
      (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n ≤
      ENNReal.ofReal (C_sv * (n : ℝ) ^ (-α) * (Real.log n) ^ (-β)) := fun n hn ↦ by
    rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := hmem_d),
      show -β = α * ((d - 1 : ℕ) : ℝ) by dsimp [β]; ring]
    exact ENNReal.ofReal_le_ofReal (hN_sv n hn)
  obtain ⟨K, hK, hcor⟩ := cor_Hilbert α β (Or.inl hα)
  obtain ⟨N₁, hN₁⟩ := hcor (D := Fin d → D) (μ := μd) (H := Hd) (hmem := hmem_d) hC_sv.le hd_tensor
  refine ⟨C_sv * K, mul_pos hC_sv hK, N₁, fun n hn ↦ ?_⟩
  have hn1 := hN₁ n hn
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hα h] at hn1
  refine hn1.trans_eq ?_
  dsimp [β]; rw [neg_neg]; congr 1; ring

/-- **Example `\ref{ex:tp}` (`main.tex`, `\eqref{eq:tp}`, L1603--1639).** If $d \ge 1$,
$\alpha > 1/2$, and the unit ball $F$ of a separable RKHS $H$ on $D$ satisfies
$g_n(F) \le C_0 n^{-\alpha}$ for all $n \ge N_0$, then the unit ball $F_d$ of the $d$-fold tensor
product `RKHS.FinTensorProdSpace` on $D^d$ satisfies
$g_n(F_d) \lesssim n^{-\alpha} (\log n)^{\alpha (d - 1)}$. -/
theorem ex_tp (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 1 / 2 < α)
    {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [SigmaFinite μ] [Nonempty D]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {N₀ : ℕ}
    (hg : ∀ n ≥ N₀, MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) n ≤
      ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α))) :
    let Hd := RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)
    let μd := Measure.pi fun _ : Fin d ↦ μ
    ∃ C_d : ℝ, 0 < C_d ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
      MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ≤
        ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) :=
  ex_tp_of_kolmogorovWidthE d hd hα hmem hC₀ fun n hn ↦
    (kolmogorovWidthE_rkhsUnitBall_le_samplingNumberE H μ hmem n).trans (hg n hn)

/-- **Optimal asymptotic equivalence transfer for tensor-product RKHS (`main.tex`,
L1628--1633).** If $d \ge 1$, $\alpha > 1/2$, and $d_n(F) \asymp n^{-\alpha}$, then both the
Kolmogorov widths and the sampling numbers of the $d$-fold tensor product unit ball $F_d$ satisfy
$d_n(F_d) \asymp g_n(F_d) \asymp n^{-\alpha} (\log n)^{\alpha (d - 1)}$, establishing asymptotic
optimality of `\eqref{eq:tp}`. -/
theorem ex_tp_asymp (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 1 / 2 < α)
    {D : Type*} {_mD : MeasurableSpace D} {μ : Measure D} [SigmaFinite μ] [Nonempty D]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] [RKHS ℂ H D ℂ] (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) {N₀ : ℕ}
    (hdk : ∀ n ≥ N₀,
      ENNReal.ofReal (c₀ * (n : ℝ) ^ (-α)) ≤ Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦ (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ∧
      Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
        (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) n ≤ ENNReal.ofReal (C₀ * (n : ℝ) ^ (-α))) :
    let Hd := RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ D) (fun _ : Fin d ↦ H)
    let μd := Measure.pi fun _ : Fin d ↦ μ
    ∃ (hmem_d : ∀ f : Hd, MemLp (f : (Fin d → D) → ℂ) 2 μd) (c_d C_d : ℝ),
      0 < c_d ∧ 0 < C_d ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ENNReal.ofReal (c_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
          Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
            (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n ∧
        Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
          (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ∧
        ENNReal.ofReal (c_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
          MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ∧
        MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ≤
          ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) := by
  intro Hd μd
  have htrace : rkhsFiniteTrace H μ :=
    rkhsFiniteTrace_of_kolmogorovWidthE_inv_pow hmem hα hC₀.le fun n hn ↦ (hdk n hn).2
  have hmem_d : ∀ f : Hd, MemLp (f : (Fin d → D) → ℂ) 2 μd :=
    memLp_finTensorProdSpace d hmem htrace
  have : SeparableSpace Hd := separableSpace_finTensorProdSpace d D H
  have hα_pos : 0 < α := by linarith
  obtain ⟨c, hc, h_lb⟩ := le_rkhsSingVal_add_one_rpow hmem hα_pos hc₀ fun n hn ↦ (hdk n hn).1
  obtain ⟨C, h_ub⟩ := rkhsSingVal_le_add_one_rpow hmem hα_pos hC₀.le fun n hn ↦ (hdk n hn).2
  obtain ⟨c_sv, N_lb, hc_sv, hN_lb⟩ :=
    le_rkhsSingVal_finTensorProdSpace_inv_pow hd hmem htrace hmem_d hc hα_pos h_lb
  obtain ⟨C_sv, N_sv, hC_sv, hN_sv⟩ :=
    rkhsSingVal_finTensorProdSpace_inv_pow_le hd hmem htrace hmem_d hα_pos h_ub
  obtain ⟨C_samp, hC_samp, N_samp, hN_samp⟩ :=
    ex_tp_of_kolmogorovWidthE d hd hα hmem hC₀.le fun n hn ↦ (hdk n hn).2
  let C_d : ℝ := max C_sv C_samp
  let N₁ : ℕ := max 1 (max N_lb (max N_sv N_samp))
  refine ⟨hmem_d, c_sv, C_d, hc_sv, lt_of_lt_of_le hC_sv (le_max_left _ _), N₁, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_lb : N_lb ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_sv : N_sv ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hn_samp : N_samp ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  have hd_lb : ENNReal.ofReal (c_sv * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
      Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
        (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n := by
    rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := hmem_d)]
    exact ENNReal.ofReal_le_ofReal (hN_lb n hn_lb)
  have hd_ub : Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
      (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n ≤
      ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) := by
    rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := hmem_d)]
    refine ENNReal.ofReal_le_ofReal ((hN_sv n hn_sv).trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.rpow_nonneg hlog_nn _)
  have hg_lb : ENNReal.ofReal (c_sv * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
      MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n :=
    hd_lb.trans (kolmogorovWidthE_rkhsUnitBall_le_samplingNumberE Hd μd hmem_d n)
  have hg_ub : MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ≤
      ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) := by
    refine (hN_samp n hn_samp).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      (Real.rpow_nonneg hlog_nn _)
  exact ⟨hd_lb, hd_ub, hg_lb, hg_ub⟩

end TensorProductExample

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- **Joint intended-domain non-vacuity for `main_theorem` and `main_theorem_local`.**
`walshRKHS 1 0` on `walshDom` with Lebesgue probability measure `walshMeasure` is a separable
complex RKHS with infinite effective rank (`rkhsEffRank = ⊤`) and finite kernel trace, on which
both `main_theorem` and `main_theorem_local` apply nontrivially with strictly positive
sampling-error upper bounds. -/
theorem nonvacuity_main_theorem_and_local :
    ∃ (D : Type) (_mD : MeasurableSpace D) (μ : Measure D) (_ : Nonempty D)
      (_ : IsProbabilityMeasure μ) (H : Type) (_ : NormedAddCommGroup H)
      (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : SeparableSpace H)
      (_ : RKHS ℂ H D ℂ) (hmem : ∀ f : H, MemLp (f : D → ℂ) 2 μ)
      (htrace : rkhsFiniteTrace H μ), rkhsEffRank H μ hmem = ⊤ ∧
      ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
        MeasureTheory.samplingNumberE ℂ μ (rkhsUnitBall H) (c * m) ≤
          ENNReal.ofReal (Real.sqrt ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
            (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
              (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2)) ∧
        ∃ (n : ℕ) (x : Fin n → D) (φ : Fin n → H),
          n ≤ 43200 * m ∧
          ∀ f : H, ‖rkhsToLpCLM H μ hmem f -
            ∑ i : Fin n, f (x i) • rkhsToLpCLM H μ hmem (φ i)‖ ^ 2 ≤
            433 * max ((Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
              (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) m).toReal ^ 2)
              ((m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
                (Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
                  (memLp_rkhsUnitBall hmem f.1 f.2).toLp f.1) k.1).toReal ^ 2) *
              ‖f - rkhsProj H μ hmem
                (isCompactOperator_of_rkhsFiniteTrace hmem htrace) m f‖ ^ 2 := by
  let hcase : 1 / 2 < (1 : ℝ) ∨ ((1 : ℝ) = 1 / 2 ∧ 1 / 2 < (0 : ℝ)) := Or.inl (by norm_num)
  let H := walshRKHS 1 0 hcase
  have htrace : rkhsFiniteTrace H walshMeasure :=
    WeightedOrthoRKHS.rkhsFiniteTrace_weightedOrthoRKHS
  have : Nonempty walshDom := nonempty_walshDom
  obtain ⟨c, hc, hmain⟩ := main_theorem
  refine ⟨walshDom, inferInstance, walshMeasure, nonempty_walshDom,
    instIsProbabilityMeasureWalshMeasure, H, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, walshRKHS_memLp, htrace,
    WeightedOrthoRKHS.rkhsEffRank_eq_top, c, hc, fun m hm ↦ ?_⟩
  obtain ⟨n, x, φ, hn, _, hloc⟩ := main_theorem_local (hmem := walshRKHS_memLp) htrace hm
  exact ⟨hmain (hmem := walshRKHS_memLp) htrace m hm, n, x, φ, hn, hloc⟩

/-- **Joint intended-domain non-vacuity for `thm_non_Hilbert` and `thm_non_Hilbert_boundary`.**
Both `dyadicClass 2` (with $1 < p < 2$) and `logLogDyadicClass` (at the boundary $p = 2$, $s = 1/2$,
so $(d_n(F)\sqrt{\log(n+2)}) \in \ell_2$ and $g_n(F) \ge 1$) jointly satisfy `IsAssumptionA` and
the non-Hilbert sampling bounds on `unitHalfOpen` with `unitHalfOpenVolume`. -/
theorem nonvacuity_thm_non_Hilbert_and_boundary :
    Function.IsAssumptionA unitHalfOpenVolume (dyadicClass 2) ∧
      (∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m →
        MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume (dyadicClass 2) (c * m) ≤
          (ENNReal.ofReal (m : ℝ)⁻¹ * ∑' k : {k : ℕ // m ≤ k},
            Metric.kolmogorovWidthE ℂ (Set.range fun f : dyadicClass 2 ↦
              (memLp_dyadicClass (by norm_num : (1 : ℝ) < 2) f.1 f.2).toLp f.1)
              k.1 ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ))) ∧
      Function.IsAssumptionA unitHalfOpenVolume logLogDyadicClass ∧
      Summable (fun n : ℕ ↦ ((Metric.kolmogorovWidthE ℂ (Set.range fun f : logLogDyadicClass ↦
        (memLp_logLogDyadicClass f.1 f.2).toLp f.1) n).toReal *
        Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2) ∧
      (∀ n : ℕ, 1 ≤ MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume logLogDyadicClass n) ∧
      ∃ c_b : ℕ, 0 < c_b ∧ ∃ c_s : ℝ, 0 < c_s ∧ ∀ m : ℕ, 2 ≤ m →
        MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume logLogDyadicClass (c_b * m) ^ 2 ≤
          ENNReal.ofReal (c_s * (m : ℝ)⁻¹ * (Real.log m) ^ (-2 * (1 : ℝ) + 1)) *
            ∑' k : {k : ℕ // m ≤ k},
              Metric.kolmogorovWidthE ℂ (Set.range fun f : logLogDyadicClass ↦
                (memLp_logLogDyadicClass f.1 f.2).toLp f.1) k.1 ^ 2 *
                ENNReal.ofReal ((Real.log k.1) ^ (2 * (1 : ℝ))) := by
  have : Nonempty unitHalfOpen := nonempty_unitHalfOpen
  obtain ⟨c, hc, hthm⟩ := thm_non_Hilbert (3 / 2 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨c_b, hc_b, hbound_b⟩ := thm_non_Hilbert_boundary
  obtain ⟨c_s, hc_s, hthm_b⟩ := hbound_b 1 (by norm_num)
  refine ⟨isAssumptionA_dyadicClass (by norm_num : (1 : ℝ) < 2), ⟨c, hc, fun m hm ↦ ?_⟩,
    isAssumptionA_logLogDyadicClass, summable_kolmogorovWidthE_mul_sqrt_log_sq,
    one_le_samplingNumberE_logLogDyadicClass, c_b, hc_b, c_s, hc_s, fun m hm ↦ ?_⟩
  · exact hthm (dyadicClass 2) (isAssumptionA_dyadicClass (by norm_num)) m hm
  · exact hthm_b logLogDyadicClass isAssumptionA_logLogDyadicClass m hm

/-- **Joint intended-domain non-vacuity for `ex_tp` and `ex_tp_asymp`.**
For any dimension `d ≥ 1` and decay rate `α > 1/2`, the `d`-fold tensor product of `walshRKHS α 0`
on `Fin d → walshDom` with `Measure.pi (fun _ ↦ walshMeasure)` satisfies both `ex_tp` and
`ex_tp_asymp`, achieving two-sided asymptotic order $n^{-\alpha} (\log n)^{\alpha (d - 1)}$
for both $d_n(F_d)$ and $g_n(F_d)$. -/
theorem nonvacuity_ex_tp (d : ℕ) (hd : 1 ≤ d) {α : ℝ} (hα : 1 / 2 < α) :
    let hcase : 1 / 2 < α ∨ (α = 1 / 2 ∧ 1 / 2 < (0 : ℝ)) := Or.inl hα
    let H := walshRKHS α 0 hcase
    let Hd := RKHS.FinTensorProdSpace (𝕜 := ℂ) (fun _ : Fin d ↦ walshDom) (fun _ : Fin d ↦ H)
    let μd := Measure.pi fun _ : Fin d ↦ walshMeasure
    ∃ (hmem_d : ∀ f : Hd, MemLp (f : (Fin d → walshDom) → ℂ) 2 μd) (c_d C_d : ℝ),
      0 < c_d ∧ 0 < C_d ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁,
        ENNReal.ofReal (c_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
          Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
            (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n ∧
        Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall Hd ↦
          (memLp_rkhsUnitBall hmem_d f.1 f.2).toLp f.1) n ≤
          ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ∧
        ENNReal.ofReal (c_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
          MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ∧
        MeasureTheory.samplingNumberE ℂ μd (rkhsUnitBall Hd) n ≤
          ENNReal.ofReal (C_d * (n : ℝ) ^ (-α) * (Real.log n) ^ (α * ((d - 1 : ℕ) : ℝ))) := by
  intro hcase H Hd μd
  have hα_pos : 0 < α := by linarith
  obtain ⟨C₁, hC₁, hdk_ub⟩ := walshRKHS_kolmogorovWidthE_le hcase
  let K₀ : ℕ := walshK0 α 0
  let c₀ : ℝ := (2 : ℝ) ^ (-α)
  have hc₀ : 0 < c₀ := Real.rpow_pos_of_pos zero_lt_two _
  let N₀ : ℕ := max 2 K₀
  have hdk_both : ∀ n ≥ N₀,
      ENNReal.ofReal (c₀ * (n : ℝ) ^ (-α)) ≤ Metric.kolmogorovWidthE ℂ
        (Set.range fun f : rkhsUnitBall H ↦
          (memLp_rkhsUnitBall walshRKHS_memLp f.1 f.2).toLp f.1) n ∧
      Metric.kolmogorovWidthE ℂ (Set.range fun f : rkhsUnitBall H ↦
        (memLp_rkhsUnitBall walshRKHS_memLp f.1 f.2).toLp f.1) n ≤
        ENNReal.ofReal (C₁ * (n : ℝ) ^ (-α)) := by
    intro n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hnK : K₀ ≤ n := le_trans (le_max_right _ _) hn
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    refine ⟨?_, ?_⟩
    · rw [kolmogorovWidthE_rkhsUnitBall_eq_ofReal_rkhsSingVal (hmem := walshRKHS_memLp),
        show rkhsSingVal H walshMeasure walshRKHS_memLp n = walshWeight α 0 n from
          WeightedOrthoRKHS.rkhsSingVal_eq (walshWeight_strictAnti hα_pos).antitone n]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle2n : ((n + K₀ : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : n + K₀ ≤ 2 * n)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hle2n (by linarith : -α ≤ 0)
      rw [Real.mul_rpow zero_le_two hn_pos.le] at hrpow
      simpa [walshWeight_def, K₀, c₀] using hrpow
    · simpa using hdk_ub n hn
  have : Nonempty walshDom := nonempty_walshDom
  exact ex_tp_asymp d hd hα walshRKHS_memLp hc₀ hC₁ hdk_both

end NonVacuity

end Papers.arxiv_2204_12621
