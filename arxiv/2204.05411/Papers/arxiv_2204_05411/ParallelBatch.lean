module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jixiang Qing, Henry B. Moss, Tom Dhaene,
   Ivo Couckuyt, "$\{\text{PF}\}^2$ES: Parallel Feasible Pareto Frontier Entropy Search for
   Multi-Objective Bayesian Optimization", arXiv:2204.05411 (v1),
   https://arxiv.org/abs/2204.05411. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2204_05411.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Parallel Batch $\text{q-}\{\text{PF}\}^2\text{ES}$, Sigmoid Relaxation, and Gradients

Formalizes the batch event decomposition, smooth sigmoid box relaxation, sharp zero-temperature
limit, and reparameterized Fréchet gradient chain rule for parallel $\{\text{PF}\}^2\text{ES}$
($\text{q-}\{\text{PF}\}^2\text{ES}$).

## Main declarations

- `batchNonDomRegion_eq_iUnion`, `batchNonDomRegion_iUnion_eq`, `batchNonDomRegion_iUnion`:
  batch event union decomposition across hyperrectangles and batch elements.
- `axisBoxClosedSet_indicator_eq_prod`, `batchNonDomRegion_boxes_indicator_eq_sup`:
  product-of-indicators identity for a closed hyperrectangle and nested-maximum formula for the
  batch event indicator.
- `sigmoidBoxRelax_pos`, `sigmoidBoxRelax_lt_one`, `qPf2esMCUtility_pos`,
  `qPf2esMCUtility_lt_one`, `qPf2esApprox_sigmoid_pos`: strict `(0, 1)` bounds ensuring the inner
  Monte Carlo average stays inside the open domain of `-log(1 - ·)`.
- `tendsto_sigmoidBoxRelax_interior`, `tendsto_sigmoidBoxRelax_exterior`,
  `tendsto_qPf2esMCUtility_zero_right`, `tendsto_qPf2esApprox_zero_right`:
  sharp pointwise convergence as temperature `τ → 0⁺` away from box boundaries.
- `indepGaussianMeasure_map_reparam`, `indepGaussianMeasure_map_reparam_diagonal`:
  diagonal Gaussian reparameterization law pushing standard normal product samples to
  $\mathcal{N}(m, \mathrm{diag}(\sigma^2))$.
- `sigmoidBoxRelaxFDeriv`, `hasFDerivAt_sigmoidBoxRelax`, `differentiable_sigmoidBoxRelax`,
  `differentiable_sigmoidBoxRelax_comp_reparam`, `hasFDerivAt_qPf2esMCUtility_of_unique_max`,
  `hasFDerivAt_qPf2esApprox`, `hasFDerivAt_qPf2esApprox_simplified`,
  `hasFDerivAt_qPf2esApprox_reparam`, `hasFDerivAt_qPf2esApprox_mcUtility_reparam`:
  smoothness of sigmoid box factors, non-tie Fréchet differentiability of `qPf2esMCUtility`, and
  the exact reparameterized Fréchet gradient chain-rule formula.

## Source correspondence

Formalized from `sample_paper.tex` (`arXiv:2204.05411v1`):
- Section 4.1 Eq. (12) and Appendix C.1 Eq. (19)–(20)
  (, , L794–811): batch union decomposition, box
  indicator factorization, smooth sigmoid bounds, and `τ → 0⁺` convergence.
- Section 4.1 (L477) and Appendix C.2 Eq. (21) (L826): Gaussian reparameterization law,
  non-tie branch differentiability of `qPf2esMCUtility`, and exact chain-rule gradient formula
  for $\tilde{\alpha}_{\text{q-}\{\text{PF}\}^2\text{ES}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05411

open Filter Set
open scoped BigOperators NNReal Topology

/-! ### Batch Event Decomposition & Indicator Identities -/

/-- A batch lies in the non-dominated region `batchNonDomRegion q A` if and only if it lies in the
union over batch indices `l : Fin q` of the coordinatewise preimages `{h | h l ∈ A}`. -/
theorem batchNonDomRegion_eq_iUnion {H : Type*} (q : ℕ) (A : Set H) :
    batchNonDomRegion q A = ⋃ l : Fin q, {h : Fin q → H | h l ∈ A} := by
  ext h
  simp [mem_batchNonDomRegion_iff]

/-- The batch non-dominated region of a union of sets `⋃ i, B i` distributes as the union of the
individual batch non-dominated regions `⋃ i, batchNonDomRegion q (B i)`. -/
theorem batchNonDomRegion_iUnion_eq {H : Type*} {Np : ℕ} (q : ℕ) (B : Fin Np → Set H) :
    batchNonDomRegion q (⋃ i, B i) = ⋃ i : Fin Np, batchNonDomRegion q (B i) := by
  ext h
  simp only [mem_batchNonDomRegion_iff, Set.mem_iUnion]
  exact ⟨fun ⟨l, i, hl⟩ ↦ ⟨i, l, hl⟩, fun ⟨i, l, hl⟩ ↦ ⟨l, i, hl⟩⟩

/-- Double-union decomposition of `batchNonDomRegion q (⋃ i, B i)` over partition components `i`
and batch coordinates `l`. -/
theorem batchNonDomRegion_iUnion {H : Type*} {Np q : ℕ} (B : Fin Np → Set H) :
    batchNonDomRegion q (⋃ i, B i) =
      ⋃ i : Fin Np, ⋃ l : Fin q, {h : Fin q → H | h l ∈ B i} := by
  ext h
  simp only [mem_batchNonDomRegion_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨l, i, hl⟩ ↦ ⟨i, l, hl⟩, fun ⟨i, l, hl⟩ ↦ ⟨l, i, hl⟩⟩

/-- The indicator function of a closed axis-aligned hyperrectangle factors as the product of the
coordinatewise closed-interval indicators. -/
theorem axisBoxClosedSet_indicator_eq_prod {K : ℕ} (b : AxisBox K) (y : Fin K → ℝ) :
    (axisBoxClosedSet b).indicator (fun _ ↦ (1 : ℝ)) y =
      ∏ k : Fin K, (Set.Icc (b.lower k) (b.upper k)).indicator (fun _ ↦ (1 : ℝ)) (y k) := by
  classical
  by_cases hy : y ∈ axisBoxClosedSet b
  · rw [Set.indicator_of_mem hy]
    have hmem : ∀ k : Fin K, y k ∈ Set.Icc (b.lower k) (b.upper k) :=
      mem_axisBoxClosedSet_iff.mp hy
    symm
    exact Finset.prod_eq_one fun k _ ↦ Set.indicator_of_mem (hmem k) _
  · rw [Set.indicator_of_notMem hy]
    have hnot : ∃ k : Fin K, y k ∉ Set.Icc (b.lower k) (b.upper k) := by
      simpa [mem_axisBoxClosedSet_iff, Set.mem_Icc] using hy
    rcases hnot with ⟨k₀, hk₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ k₀) (Set.indicator_of_notMem hk₀ _)

private lemma prod_Icc_indicator_le_one {K : ℕ} (b : AxisBox K) (y : Fin K → ℝ) :
    (∏ k : Fin K, (Set.Icc (b.lower k) (b.upper k)).indicator (fun _ ↦ (1 : ℝ)) (y k)) ≤ 1 := by
  rw [← axisBoxClosedSet_indicator_eq_prod]
  classical
  by_cases hy : y ∈ axisBoxClosedSet b
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]; norm_num

private lemma prod_Icc_indicator_nonneg {K : ℕ} (b : AxisBox K) (y : Fin K → ℝ) :
    0 ≤ ∏ k : Fin K, (Set.Icc (b.lower k) (b.upper k)).indicator (fun _ ↦ (1 : ℝ)) (y k) := by
  rw [← axisBoxClosedSet_indicator_eq_prod]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y

/-- For `0 < Np` and `0 < q`, the indicator of the batch non-dominated union of closed boxes
equals the nested finite maximum of coordinatewise box-indicator products. -/
theorem batchNonDomRegion_boxes_indicator_eq_sup {Np q K : ℕ} (hNp : 0 < Np) (hq : 0 < q)
    (boxes : Fin Np → AxisBox K) (h : Fin q → Fin K → ℝ) :
    (batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes i))).indicator (fun _ ↦ (1 : ℝ)) h =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp))
        (fun i : Fin Np ↦
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq))
            (fun l : Fin q ↦
              ∏ k : Fin K,
                (Set.Icc ((boxes i).lower k) ((boxes i).upper k)).indicator
                  (fun _ ↦ (1 : ℝ)) (h l k))) := by
  classical
  have hNp_ne : (Finset.univ : Finset (Fin Np)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp)
  have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  by_cases hh : h ∈ batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes i))
  · rw [Set.indicator_of_mem hh]
    rw [batchNonDomRegion_iUnion] at hh
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hh
    rcases hh with ⟨i₀, l₀, hl₀⟩
    symm
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hNp_ne _ fun i _ ↦ ?_
      refine Finset.sup'_le hq_ne _ fun l _ ↦ ?_
      exact prod_Icc_indicator_le_one (boxes i) (h l)
    · have hprod :
          ∏ k : Fin K,
            (Set.Icc ((boxes i₀).lower k) ((boxes i₀).upper k)).indicator
              (fun _ ↦ (1 : ℝ)) (h l₀ k) = 1 := by
        rw [← axisBoxClosedSet_indicator_eq_prod]
        exact Set.indicator_of_mem hl₀ _
      calc
        (1 : ℝ) =
            ∏ k : Fin K,
              (Set.Icc ((boxes i₀).lower k) ((boxes i₀).upper k)).indicator
                (fun _ ↦ (1 : ℝ)) (h l₀ k) := hprod.symm
        _ ≤ Finset.univ.sup' hq_ne
              (fun l : Fin q ↦
                ∏ k : Fin K,
                  (Set.Icc ((boxes i₀).lower k) ((boxes i₀).upper k)).indicator
                    (fun _ ↦ (1 : ℝ)) (h l k)) :=
          Finset.le_sup'
            (fun l : Fin q ↦
              ∏ k : Fin K,
                (Set.Icc ((boxes i₀).lower k) ((boxes i₀).upper k)).indicator
                  (fun _ ↦ (1 : ℝ)) (h l k))
            (Finset.mem_univ l₀)
        _ ≤ Finset.univ.sup' hNp_ne
              (fun i : Fin Np ↦
                Finset.univ.sup' hq_ne
                  (fun l : Fin q ↦
                    ∏ k : Fin K,
                      (Set.Icc ((boxes i).lower k) ((boxes i).upper k)).indicator
                        (fun _ ↦ (1 : ℝ)) (h l k))) :=
          Finset.le_sup' (fun i : Fin Np ↦
            Finset.univ.sup' hq_ne fun l : Fin q ↦
              ∏ k : Fin K,
                (Set.Icc ((boxes i).lower k) ((boxes i).upper k)).indicator
                  (fun _ ↦ (1 : ℝ)) (h l k)) (Finset.mem_univ i₀)
  · rw [Set.indicator_of_notMem hh]
    symm
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hNp_ne _ fun i _ ↦ ?_
      refine Finset.sup'_le hq_ne _ fun l _ ↦ ?_
      have hnot : h l ∉ axisBoxClosedSet (boxes i) := by
        intro hmem
        apply hh
        rw [batchNonDomRegion_iUnion]
        exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨l, hmem⟩⟩
      rw [← axisBoxClosedSet_indicator_eq_prod, Set.indicator_of_notMem hnot]
    · let i₀ : Fin Np := ⟨0, hNp⟩
      let l₀ : Fin q := ⟨0, hq⟩
      exact le_trans (prod_Icc_indicator_nonneg (boxes i₀) (h l₀))
        (le_trans
          (Finset.le_sup'
            (fun l : Fin q ↦
              ∏ k : Fin K,
                (Set.Icc ((boxes i₀).lower k) ((boxes i₀).upper k)).indicator
                  (fun _ ↦ (1 : ℝ)) (h l k))
            (Finset.mem_univ l₀))
          (Finset.le_sup' (fun i : Fin Np ↦
            Finset.univ.sup' hq_ne fun l : Fin q ↦
              ∏ k : Fin K,
                (Set.Icc ((boxes i).lower k) ((boxes i).upper k)).indicator
                  (fun _ ↦ (1 : ℝ)) (h l k)) (Finset.mem_univ i₀)))

/-! ### Smooth Sigmoid Relaxation Bounds & Domain Safety -/

private lemma sigmoidBoxFactor_pos {K : ℕ} (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ) (k : Fin K) :
    0 < Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ) :=
  mul_pos (Real.sigmoid_pos _) (Real.sigmoid_pos _)

private lemma sigmoidBoxFactor_lt_one {K : ℕ} (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ)
    (k : Fin K) :
    Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ) < 1 := by
  have h₁ : Real.sigmoid ((h k - b.lower k) / τ) < 1 := Real.sigmoid_lt_one _
  have h₂ : Real.sigmoid ((b.upper k - h k) / τ) ≤ 1 := (Real.sigmoid_lt_one _).le
  have h₁_pos : 0 ≤ Real.sigmoid ((h k - b.lower k) / τ) := (Real.sigmoid_pos _).le
  calc
    Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ)
        ≤ Real.sigmoid ((h k - b.lower k) / τ) * 1 := mul_le_mul_of_nonneg_left h₂ h₁_pos
    _ = Real.sigmoid ((h k - b.lower k) / τ) := mul_one _
    _ < 1 := h₁

/-- The smooth sigmoid box relaxation `sigmoidBoxRelax τ b h` is strictly positive. -/
theorem sigmoidBoxRelax_pos {K : ℕ} (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ) :
    0 < sigmoidBoxRelax τ b h := by
  rw [sigmoidBoxRelax_def]
  exact Finset.prod_pos fun k _ ↦ sigmoidBoxFactor_pos τ b h k

/-- The smooth sigmoid box relaxation `sigmoidBoxRelax τ b h` is at most `1`. -/
theorem sigmoidBoxRelax_le_one {K : ℕ} (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ) :
    sigmoidBoxRelax τ b h ≤ 1 := by
  rw [sigmoidBoxRelax_def]
  exact Finset.prod_le_one₀ (fun k _ ↦ (sigmoidBoxFactor_pos τ b h k).le)
    fun k _ ↦ (sigmoidBoxFactor_lt_one τ b h k).le

/-- When `0 < K`, the smooth sigmoid box relaxation `sigmoidBoxRelax τ b h` is strictly less than
`1`. -/
theorem sigmoidBoxRelax_lt_one {K : ℕ} (hK : 0 < K) (τ : ℝ) (b : AxisBox K) (h : Fin K → ℝ) :
    sigmoidBoxRelax τ b h < 1 := by
  rw [sigmoidBoxRelax_def]
  let k₀ : Fin K := ⟨0, hK⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
  have htail_le_one :
      ∏ k ∈ Finset.univ.erase k₀,
        Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ) ≤ 1 :=
    Finset.prod_le_one₀ (fun k _ ↦ (sigmoidBoxFactor_pos τ b h k).le)
      fun k _ ↦ (sigmoidBoxFactor_lt_one τ b h k).le
  calc
    (Real.sigmoid ((h k₀ - b.lower k₀) / τ) * Real.sigmoid ((b.upper k₀ - h k₀) / τ)) *
        ∏ k ∈ Finset.univ.erase k₀,
          Real.sigmoid ((h k - b.lower k) / τ) * Real.sigmoid ((b.upper k - h k) / τ)
        ≤ Real.sigmoid ((h k₀ - b.lower k₀) / τ) * Real.sigmoid ((b.upper k₀ - h k₀) / τ) :=
      mul_le_of_le_one_right (sigmoidBoxFactor_pos τ b h k₀).le htail_le_one
    _ < 1 := sigmoidBoxFactor_lt_one τ b h k₀

/-- The smooth Monte Carlo batch utility `qPf2esMCUtility τ boxes h` is non-negative. -/
theorem qPf2esMCUtility_nonneg {Np q K : ℕ} (τ : ℝ) (boxes : Fin Np → AxisBox K)
    (h : Fin q → Fin K → ℝ) :
    0 ≤ qPf2esMCUtility τ boxes h := by
  rw [qPf2esMCUtility_def]
  split_ifs with hNp hq
  · have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
    let i₀ : Fin Np := ⟨0, hNp⟩
    let l₀ : Fin q := ⟨0, hq⟩
    exact le_trans (sigmoidBoxRelax_pos τ (boxes i₀) (h l₀)).le
      (le_trans
        (Finset.le_sup' (fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i₀) (h l))
          (Finset.mem_univ l₀))
        (Finset.le_sup' (fun i : Fin Np ↦
          Finset.univ.sup' hq_ne fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i) (h l))
          (Finset.mem_univ i₀)))
  · exact le_rfl
  · exact le_rfl

/-- For `0 < Np` and `0 < q`, the smooth Monte Carlo batch utility `qPf2esMCUtility τ boxes h` is
strictly positive. -/
theorem qPf2esMCUtility_pos {Np q K : ℕ} (hNp : 0 < Np) (hq : 0 < q) (τ : ℝ)
    (boxes : Fin Np → AxisBox K) (h : Fin q → Fin K → ℝ) :
    0 < qPf2esMCUtility τ boxes h := by
  rw [qPf2esMCUtility_def, dite_eq_left hNp, dite_eq_left hq]
  have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  let i₀ : Fin Np := ⟨0, hNp⟩
  let l₀ : Fin q := ⟨0, hq⟩
  exact lt_of_lt_of_le (sigmoidBoxRelax_pos τ (boxes i₀) (h l₀))
    (le_trans
      (Finset.le_sup' (fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i₀) (h l))
        (Finset.mem_univ l₀))
      (Finset.le_sup' (fun i : Fin Np ↦
        Finset.univ.sup' hq_ne fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i) (h l))
        (Finset.mem_univ i₀)))

/-- When `0 < K`, the smooth Monte Carlo batch utility `qPf2esMCUtility τ boxes h` is strictly
less than `1`. -/
theorem qPf2esMCUtility_lt_one {Np q K : ℕ} (hK : 0 < K) (τ : ℝ)
    (boxes : Fin Np → AxisBox K) (h : Fin q → Fin K → ℝ) :
    qPf2esMCUtility τ boxes h < 1 := by
  rw [qPf2esMCUtility_def]
  split_ifs with hNp hq
  · have hNp_ne : (Finset.univ : Finset (Fin Np)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp)
    have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
    rw [Finset.sup'_lt_iff hNp_ne]
    intro i _
    rw [Finset.sup'_lt_iff hq_ne]
    intro l _
    exact sigmoidBoxRelax_lt_one hK τ (boxes i) (h l)
  · exact zero_lt_one
  · exact zero_lt_one

/-- When `0 < K`, every inner Monte Carlo average of `qPf2esMCUtility` is strictly less than
`1` (for all `Nmc Np q : ℕ`). -/
theorem qPf2esMCUtility_avg_lt_one {Nmc Np q K : ℕ} (hK : 0 < K) (τ : ℝ)
    (boxes : Fin Np → AxisBox K) (samples : Fin Nmc → Fin q → Fin K → ℝ) :
    (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j) < 1 := by
  rcases Nat.eq_zero_or_pos Nmc with rfl | hNmc
  · simp
  · have hNmc_pos : (0 : ℝ) < Nmc := Nat.cast_pos.mpr hNmc
    have hNmc_ne : (Finset.univ : Finset (Fin Nmc)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNmc)
    have hsum : ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j) < ∑ _j : Fin Nmc, (1 : ℝ) :=
      Finset.sum_lt_sum_of_nonempty hNmc_ne fun j _ ↦
        qPf2esMCUtility_lt_one hK τ boxes (samples j)
    have hsum' : ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j) < (Nmc : ℝ) := by
      simpa using hsum
    calc
      (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j)
          < (Nmc : ℝ)⁻¹ * (Nmc : ℝ) := mul_lt_mul_of_pos_left hsum' (inv_pos.mpr hNmc_pos)
      _ = 1 := inv_mul_cancel₀ hNmc_pos.ne'

/-- Every inner Monte Carlo average of `qPf2esMCUtility` lies strictly in `(0, 1)` when `0 < Nmc`,
`0 < Np`, `0 < q`, and `0 < K`. -/
theorem qPf2esMCUtility_avg_mem_Ioo {Nmc Np q K : ℕ} (hNmc : 0 < Nmc) (hNp : 0 < Np)
    (hq : 0 < q) (hK : 0 < K) (τ : ℝ) (boxes : Fin Np → AxisBox K)
    (samples : Fin Nmc → Fin q → Fin K → ℝ) :
    (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j) ∈ Set.Ioo 0 1 := by
  have hNmc_pos : (0 : ℝ) < Nmc := Nat.cast_pos.mpr hNmc
  have hNmc_ne : (Finset.univ : Finset (Fin Nmc)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNmc)
  have hpos : 0 < (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j) := by
    refine mul_pos (inv_pos.mpr hNmc_pos) ?_
    exact Finset.sum_pos (fun j _ ↦ qPf2esMCUtility_pos hNp hq τ boxes (samples j)) hNmc_ne
  exact ⟨hpos, qPf2esMCUtility_avg_lt_one hK τ boxes samples⟩

/-- Complement `1 - avg` of the inner Monte Carlo average of `qPf2esMCUtility` lies strictly in
`(0, 1)`, keeping `Real.log (1 - avg)` strictly inside its positive domain. -/
theorem one_sub_qPf2esMCUtility_avg_mem_Ioo {Nmc Np q K : ℕ} (hNmc : 0 < Nmc) (hNp : 0 < Np)
    (hq : 0 < q) (hK : 0 < K) (τ : ℝ) (boxes : Fin Np → AxisBox K)
    (samples : Fin Nmc → Fin q → Fin K → ℝ) :
    1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, qPf2esMCUtility τ boxes (samples j) ∈ Set.Ioo 0 1 := by
  have hmem := qPf2esMCUtility_avg_mem_Ioo hNmc hNp hq hK τ boxes samples
  exact ⟨sub_pos.mpr hmem.2, sub_lt_self 1 hmem.1⟩

/-- If every inner Monte Carlo average `(Nmc : ℝ)⁻¹ * ∑ j, ℓ s (samples j)` lies strictly in
`(0, 1)` and `0 < NF`, then `qPf2esApprox ℓ samples` is strictly positive. -/
theorem qPf2esApprox_pos {NF Nmc : ℕ} {H : Type*} (hNF : 0 < NF)
    (ℓ : Fin NF → H → ℝ) (samples : Fin Nmc → H)
    (havg : ∀ s : Fin NF, (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, ℓ s (samples j) ∈ Set.Ioo 0 1) :
    0 < qPf2esApprox ℓ samples := by
  rw [qPf2esApprox_def, pf2esEmpirical_def]
  have hNF_pos : (0 : ℝ) < NF := Nat.cast_pos.mpr hNF
  have hNF_ne : (Finset.univ : Finset (Fin NF)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNF)
  refine mul_pos (inv_pos.mpr hNF_pos) (Finset.sum_pos (fun s _ ↦ ?_) hNF_ne)
  rw [pf2esIntegrand_def, neg_pos]
  exact Real.log_neg (sub_pos.mpr (havg s).2) (sub_lt_self 1 (havg s).1)

/-- For `0 < NF`, `0 < Nmc`, `0 < Np`, `0 < q`, and `0 < K`, the smooth sigmoid Monte Carlo
approximation `qPf2esApprox` is strictly positive. -/
theorem qPf2esApprox_sigmoid_pos {NF Nmc Np q K : ℕ} (hNF : 0 < NF) (hNmc : 0 < Nmc)
    (hNp : 0 < Np) (hq : 0 < q) (hK : 0 < K) (τ : ℝ)
    (boxes : Fin NF → Fin Np → AxisBox K) (samples : Fin Nmc → Fin q → Fin K → ℝ) :
    0 < qPf2esApprox (fun s h ↦ qPf2esMCUtility τ (boxes s) h) samples :=
  qPf2esApprox_pos hNF (fun s h ↦ qPf2esMCUtility τ (boxes s) h) samples
    fun s ↦ qPf2esMCUtility_avg_mem_Ioo hNmc hNp hq hK τ (boxes s) samples

/-! ### Sharp Zero-Temperature Limit as `τ → 0⁺` -/

private lemma tendsto_sigmoid_div_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ Real.sigmoid (c / τ)) (𝓝[>] 0) (𝓝 1) := by
  have hdiv : Tendsto (fun τ : ℝ ↦ c * τ⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
  simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_sigmoid_atTop.comp hdiv

private lemma tendsto_sigmoid_div_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun τ : ℝ ↦ Real.sigmoid (c / τ)) (𝓝[>] 0) (𝓝 0) := by
  have hdiv : Tendsto (fun τ : ℝ ↦ c * τ⁻¹) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atTop_of_neg hc tendsto_inv_nhdsGT_zero
  simpa only [div_eq_mul_inv, Function.comp_def] using Real.tendsto_sigmoid_atBot.comp hdiv

/-- On the open interior of a hyperrectangle `b`, `sigmoidBoxRelax τ b y` converges to `1` as
`τ → 0⁺`. -/
theorem tendsto_sigmoidBoxRelax_interior {K : ℕ} (b : AxisBox K) (y : Fin K → ℝ)
    (hy : ∀ k : Fin K, b.lower k < y k ∧ y k < b.upper k) :
    Tendsto (fun τ : ℝ ↦ sigmoidBoxRelax τ b y) (𝓝[>] 0) (𝓝 1) := by
  simp only [sigmoidBoxRelax_def]
  have hprod :
      Tendsto
        (fun τ : ℝ ↦
          ∏ k : Fin K,
            Real.sigmoid ((y k - b.lower k) / τ) * Real.sigmoid ((b.upper k - y k) / τ))
        (𝓝[>] 0) (𝓝 (∏ _k : Fin K, (1 : ℝ))) := by
    refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
    have h₁ := tendsto_sigmoid_div_pos (sub_pos.mpr (hy k).1)
    have h₂ := tendsto_sigmoid_div_pos (sub_pos.mpr (hy k).2)
    simpa only [mul_one] using h₁.mul h₂
  simpa only [Finset.prod_const_one] using hprod

/-- Strictly outside a hyperrectangle `b`, `sigmoidBoxRelax τ b y` converges to `0` as
`τ → 0⁺`. -/
theorem tendsto_sigmoidBoxRelax_exterior {K : ℕ} (b : AxisBox K) (y : Fin K → ℝ)
    (hy : ∃ k : Fin K, y k < b.lower k ∨ b.upper k < y k) :
    Tendsto (fun τ : ℝ ↦ sigmoidBoxRelax τ b y) (𝓝[>] 0) (𝓝 0) := by
  rcases hy with ⟨k₀, hk₀⟩
  have hfactor :
      Tendsto
        (fun τ : ℝ ↦
          Real.sigmoid ((y k₀ - b.lower k₀) / τ) * Real.sigmoid ((b.upper k₀ - y k₀) / τ))
        (𝓝[>] 0) (𝓝 0) := by
    rcases hk₀ with hlow | hup
    · have h₁ : Tendsto (fun τ : ℝ ↦ Real.sigmoid ((y k₀ - b.lower k₀) / τ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_sigmoid_div_neg (sub_neg.mpr hlow)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ ?_ ?_
      · intro τ
        exact (sigmoidBoxFactor_pos τ b y k₀).le
      · intro τ
        exact mul_le_of_le_one_right (Real.sigmoid_pos _).le (Real.sigmoid_lt_one _).le
    · have h₂ : Tendsto (fun τ : ℝ ↦ Real.sigmoid ((b.upper k₀ - y k₀) / τ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_sigmoid_div_neg (sub_neg.mpr hup)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ ?_ ?_
      · intro τ
        exact (sigmoidBoxFactor_pos τ b y k₀).le
      · intro τ
        exact mul_le_of_le_one_left (Real.sigmoid_pos _).le (Real.sigmoid_lt_one _).le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hfactor ?_ ?_
  · intro τ
    exact (sigmoidBoxRelax_pos τ b y).le
  · intro τ
    dsimp only
    rw [sigmoidBoxRelax_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have htail :
        ∏ k ∈ Finset.univ.erase k₀,
          Real.sigmoid ((y k - b.lower k) / τ) * Real.sigmoid ((b.upper k - y k) / τ) ≤ 1 :=
      Finset.prod_le_one₀ (fun k _ ↦ (sigmoidBoxFactor_pos τ b y k).le)
        fun k _ ↦ (sigmoidBoxFactor_lt_one τ b y k).le
    exact mul_le_of_le_one_right (sigmoidBoxFactor_pos τ b y k₀).le htail

private lemma tendsto_finset_sup' {α ι : Type*} {F : Filter α} (s : Finset ι) (hs : s.Nonempty)
    {f : ι → α → ℝ} {L : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) F (𝓝 (L i))) :
    Tendsto (fun x ↦ s.sup' hs (fun i ↦ f i x)) F (𝓝 (s.sup' hs L)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hne : s.Nonempty
    · have hfa : Tendsto (f a) F (𝓝 (L a)) := hf a (Finset.mem_insert_self a s)
      have hfs : Tendsto (fun x ↦ s.sup' hne (fun i ↦ f i x)) F (𝓝 (s.sup' hne L)) :=
        ih hne fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq_f : (fun x ↦ (insert a s).sup' hs (fun i ↦ f i x)) =
          (fun x ↦ max (f a x) (s.sup' hne (fun i ↦ f i x))) := by
        ext x
        exact Finset.sup'_insert hne fun i ↦ f i x
      rw [heq_f, Finset.sup'_insert hne L]
      exact hfa.max hfs
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      simpa using hf a (Finset.mem_singleton_self a)

/-- Away from the boundaries of all boxes `boxes i`, the smooth batch utility
`qPf2esMCUtility τ boxes h` converges as `τ → 0⁺` to the exact indicator of the batch
non-dominated union `batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes i))`. -/
theorem tendsto_qPf2esMCUtility_zero_right {Np q K : ℕ} (hNp : 0 < Np) (hq : 0 < q)
    (boxes : Fin Np → AxisBox K) (h : Fin q → Fin K → ℝ)
    (hbdry : ∀ i : Fin Np, ∀ l : Fin q, ∀ k : Fin K,
      h l k ≠ (boxes i).lower k ∧ h l k ≠ (boxes i).upper k) :
    Tendsto (fun τ : ℝ ↦ qPf2esMCUtility τ boxes h) (𝓝[>] 0)
      (𝓝 ((batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes i))).indicator
        (fun _ ↦ (1 : ℝ)) h)) := by
  have hNp_ne : (Finset.univ : Finset (Fin Np)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp)
  have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  have heq :
      (fun τ : ℝ ↦ qPf2esMCUtility τ boxes h) =
        fun τ : ℝ ↦
          Finset.univ.sup' hNp_ne fun i : Fin Np ↦
            Finset.univ.sup' hq_ne fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i) (h l) := by
    ext τ
    rw [qPf2esMCUtility_def, dite_eq_left hNp, dite_eq_left hq]
  rw [heq, batchNonDomRegion_boxes_indicator_eq_sup hNp hq boxes h]
  refine tendsto_finset_sup' Finset.univ hNp_ne fun i _ ↦ ?_
  refine tendsto_finset_sup' Finset.univ hq_ne fun l _ ↦ ?_
  rw [← axisBoxClosedSet_indicator_eq_prod]
  classical
  by_cases hmem : h l ∈ axisBoxClosedSet (boxes i)
  · rw [Set.indicator_of_mem hmem]
    refine tendsto_sigmoidBoxRelax_interior (boxes i) (h l) fun k ↦ ?_
    have hk := mem_axisBoxClosedSet_iff.mp hmem k
    have hb := hbdry i l k
    exact ⟨lt_of_le_of_ne hk.1 hb.1.symm, lt_of_le_of_ne hk.2 hb.2⟩
  · rw [Set.indicator_of_notMem hmem]
    refine tendsto_sigmoidBoxRelax_exterior (boxes i) (h l) ?_
    have hnot : ∃ k : Fin K, ¬ ((boxes i).lower k ≤ h l k ∧ h l k ≤ (boxes i).upper k) := by
      simpa [mem_axisBoxClosedSet_iff] using hmem
    rcases hnot with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rcases not_and_or.mp hk with hlow | hup
    · exact Or.inl (not_le.mp hlow)
    · exact Or.inr (not_le.mp hup)

/-- Away from box boundaries and when every exact indicator average is strictly below `1`, the
smoothed `qPf2esApprox` acquisition function converges as `τ → 0⁺` to the exact-indicator
Monte Carlo approximation. -/
theorem tendsto_qPf2esApprox_zero_right {NF Nmc Np q K : ℕ} (hNp : 0 < Np) (hq : 0 < q)
    (boxes : Fin NF → Fin Np → AxisBox K) (samples : Fin Nmc → Fin q → Fin K → ℝ)
    (hbdry : ∀ s : Fin NF, ∀ j : Fin Nmc, ∀ i : Fin Np, ∀ l : Fin q, ∀ k : Fin K,
      samples j l k ≠ (boxes s i).lower k ∧ samples j l k ≠ (boxes s i).upper k)
    (havg : ∀ s : Fin NF,
      (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc,
        (batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes s i))).indicator
          (fun _ ↦ (1 : ℝ)) (samples j) < 1) :
    Tendsto (fun τ : ℝ ↦ qPf2esApprox (fun s h ↦ qPf2esMCUtility τ (boxes s) h) samples) (𝓝[>] 0)
      (𝓝 (qPf2esApprox (fun s h ↦
        (batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes s i))).indicator (fun _ ↦ (1 : ℝ)) h)
        samples)) := by
  simp only [qPf2esApprox_def, pf2esEmpirical_def, pf2esIntegrand_def]
  refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun s _ ↦ ?_)
  have hsum_t :
      Tendsto
        (fun τ : ℝ ↦ (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, qPf2esMCUtility τ (boxes s) (samples j))
        (𝓝[>] 0)
        (𝓝 ((Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc,
          (batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes s i))).indicator
            (fun _ ↦ (1 : ℝ)) (samples j))) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum Finset.univ fun j _ ↦ ?_)
    exact tendsto_qPf2esMCUtility_zero_right hNp hq (boxes s) (samples j) (hbdry s j)
  have hsub_ne :
      1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc,
        (batchNonDomRegion q (⋃ i, axisBoxClosedSet (boxes s i))).indicator
          (fun _ ↦ (1 : ℝ)) (samples j) ≠ 0 :=
    ne_of_gt (sub_pos.mpr (havg s))
  exact (Real.continuousAt_log hsub_ne).neg.tendsto.comp (tendsto_const_nhds.sub hsum_t)

/-! ### Gaussian Reparameterization Law -/

/-- Diagonal Gaussian reparameterization law (Section 4.1, L477 & Appendix C.2, L826):
pushing independent standard normal samples `λ ~ 𝒩(0, I)` forward along the affine map
`z ↦ (k ↦ m k + σ k * z k)` yields the independent Gaussian product distribution
`𝒩(m, diag(σ²))`. -/
theorem indepGaussianMeasure_map_reparam {K : ℕ} (m σ : Fin K → ℝ) :
    MeasureTheory.Measure.map (fun z k ↦ m k + σ k * z k)
      (indepGaussianMeasure (0 : Fin K → ℝ) 1) =
      indepGaussianMeasure m (fun k ↦ NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k))) := by
  let f : Fin K → ℝ → ℝ := fun k t ↦ m k + σ k * t
  have hf : ∀ k : Fin K, Measurable (f k) := fun k ↦
    measurable_const.add (measurable_const.mul measurable_id)
  have hmap :
      ∀ k : Fin K,
        MeasureTheory.Measure.map (f k) (ProbabilityTheory.gaussianReal 0 1) =
          ProbabilityTheory.gaussianReal (m k) (NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k))) := by
    intro k
    have hcomp : f k = (fun t : ℝ ↦ m k + t) ∘ fun t : ℝ ↦ σ k * t := rfl
    calc
      MeasureTheory.Measure.map (f k) (ProbabilityTheory.gaussianReal 0 1)
          = MeasureTheory.Measure.map (fun t : ℝ ↦ m k + t)
              (MeasureTheory.Measure.map (fun t : ℝ ↦ σ k * t)
                (ProbabilityTheory.gaussianReal 0 1)) := by
            rw [hcomp, ← MeasureTheory.Measure.map_map (measurable_const_add (m k))
              (measurable_const_mul (σ k))]
      _ = MeasureTheory.Measure.map (fun t : ℝ ↦ m k + t)
            (ProbabilityTheory.gaussianReal (σ k * 0)
              (NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k)) * 1)) := by
            rw [ProbabilityTheory.gaussianReal_map_const_mul]
      _ = ProbabilityTheory.gaussianReal (σ k * 0 + m k)
            (NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k)) * 1) :=
            ProbabilityTheory.gaussianReal_map_const_add (m k)
      _ = ProbabilityTheory.gaussianReal (m k) (NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k))) := by
            simp
  have :
      ∀ k : Fin K,
        MeasureTheory.SigmaFinite
          (MeasureTheory.Measure.map (f k) (ProbabilityTheory.gaussianReal 0 1)) :=
    fun k ↦ by rw [hmap k]; infer_instance
  rw [indepGaussianMeasure_def, indepGaussianMeasure_def]
  change MeasureTheory.Measure.map (fun z k ↦ f k (z k))
      (MeasureTheory.Measure.pi fun _ : Fin K ↦ ProbabilityTheory.gaussianReal 0 1) =
    MeasureTheory.Measure.pi fun k ↦
      ProbabilityTheory.gaussianReal (m k) (NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k)))
  rw [MeasureTheory.Measure.pi_map_pi fun k ↦ (hf k).aemeasurable]
  exact congrArg MeasureTheory.Measure.pi (funext hmap)

/-- Matrix-diagonal form of `indepGaussianMeasure_map_reparam` matching the Cholesky
reparameterization `h = m + L λ` with diagonal factor `L = diag(σ)`. -/
theorem indepGaussianMeasure_map_reparam_diagonal {K : ℕ} (m σ : Fin K → ℝ) :
    MeasureTheory.Measure.map (fun z ↦ m + (Matrix.diagonal σ).mulVec z)
      (indepGaussianMeasure (0 : Fin K → ℝ) 1) =
      indepGaussianMeasure m (fun k ↦ NNReal.mk ((σ k) ^ 2) (sq_nonneg (σ k))) := by
  have heq : (fun z : Fin K → ℝ ↦ m + (Matrix.diagonal σ).mulVec z) =
      fun z k ↦ m k + σ k * z k := by
    ext z k
    simp [Matrix.mulVec_diagonal]
  rw [heq]
  exact indepGaussianMeasure_map_reparam m σ

/-! ### Differentiability & Reparameterized Gradient Chain Rule -/

/-- Explicit Fréchet derivative of `sigmoidBoxRelax τ b` at `y : Fin K → ℝ`. -/
noncomputable def sigmoidBoxRelaxFDeriv {K : ℕ} (τ : ℝ) (b : AxisBox K) (y : Fin K → ℝ) :
    (Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin K,
    (τ⁻¹ * sigmoidBoxRelax τ b y *
      (Real.sigmoid ((b.upper k - y k) / τ) -
        Real.sigmoid ((y k - b.lower k) / τ))) •
      (ContinuousLinearMap.proj k : (Fin K → ℝ) →L[ℝ] ℝ)

theorem sigmoidBoxRelaxFDeriv_def {K : ℕ} (τ : ℝ) (b : AxisBox K) (y : Fin K → ℝ) :
    sigmoidBoxRelaxFDeriv τ b y =
      ∑ k : Fin K,
        (τ⁻¹ * sigmoidBoxRelax τ b y *
          (Real.sigmoid ((b.upper k - y k) / τ) -
            Real.sigmoid ((y k - b.lower k) / τ))) •
          (ContinuousLinearMap.proj k : (Fin K → ℝ) →L[ℝ] ℝ) := by rfl

@[simp]
theorem sigmoidBoxRelaxFDeriv_apply {K : ℕ} (τ : ℝ) (b : AxisBox K) (y v : Fin K → ℝ) :
    sigmoidBoxRelaxFDeriv τ b y v =
      ∑ k : Fin K,
        (τ⁻¹ * sigmoidBoxRelax τ b y *
          (Real.sigmoid ((b.upper k - y k) / τ) -
            Real.sigmoid ((y k - b.lower k) / τ))) * v k := by
  simp [sigmoidBoxRelaxFDeriv_def, sum_apply]

private lemma hasDerivAt_sigmoidBoxFactor (τ l u t : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦ Real.sigmoid ((x - l) / τ) * Real.sigmoid ((u - x) / τ))
      (τ⁻¹ * (Real.sigmoid ((t - l) / τ) * Real.sigmoid ((u - t) / τ)) *
        (Real.sigmoid ((u - t) / τ) - Real.sigmoid ((t - l) / τ))) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (x - l) / τ) τ⁻¹ t := by
    simpa only [one_div] using ((hasDerivAt_id' t).sub_const l).div_const τ
  have hs1 :
      HasDerivAt (fun x : ℝ ↦ Real.sigmoid ((x - l) / τ))
        ((Real.sigmoid ((t - l) / τ) * (1 - Real.sigmoid ((t - l) / τ))) * τ⁻¹) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sigmoid ((t - l) / τ)).comp t h1
  have h2 : HasDerivAt (fun x : ℝ ↦ (u - x) / τ) (-τ⁻¹) t := by
    simpa only [neg_div, one_div] using ((hasDerivAt_id' t).const_sub u).div_const τ
  have hs2 :
      HasDerivAt (fun x : ℝ ↦ Real.sigmoid ((u - x) / τ))
        ((Real.sigmoid ((u - t) / τ) * (1 - Real.sigmoid ((u - t) / τ))) * (-τ⁻¹)) t := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_sigmoid ((u - t) / τ)).comp t h2
  convert hs1.mul hs2 using 1
  ring

/-- Explicit Fréchet derivative of `sigmoidBoxRelax τ b` at `y : Fin K → ℝ`. -/
theorem hasFDerivAt_sigmoidBoxRelax {K : ℕ} (τ : ℝ) (b : AxisBox K) (y : Fin K → ℝ) :
    HasFDerivAt (fun z : Fin K → ℝ ↦ sigmoidBoxRelax τ b z)
      (sigmoidBoxRelaxFDeriv τ b y) y := by
  have hcoord :
      ∀ k ∈ (Finset.univ : Finset (Fin K)),
        HasFDerivAt
          (fun z : Fin K → ℝ ↦
            Real.sigmoid ((z k - b.lower k) / τ) * Real.sigmoid ((b.upper k - z k) / τ))
          ((τ⁻¹ * (Real.sigmoid ((y k - b.lower k) / τ) *
              Real.sigmoid ((b.upper k - y k) / τ)) *
            (Real.sigmoid ((b.upper k - y k) / τ) -
              Real.sigmoid ((y k - b.lower k) / τ))) •
            (ContinuousLinearMap.proj k : (Fin K → ℝ) →L[ℝ] ℝ)) y := by
    intro k _
    exact (hasDerivAt_sigmoidBoxFactor τ (b.lower k) (b.upper k) (y k)).comp_hasFDerivAt y
      (ContinuousLinearMap.proj k : (Fin K → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hprod := HasFDerivAt.finsetProd hcoord
  have heq_fn :
      (fun z : Fin K → ℝ ↦
        ∏ k : Fin K,
          Real.sigmoid ((z k - b.lower k) / τ) * Real.sigmoid ((b.upper k - z k) / τ)) =
        fun z : Fin K → ℝ ↦ sigmoidBoxRelax τ b z := by
    ext z
    rw [sigmoidBoxRelax_def]
  have heq_fderiv :
      (∑ k : Fin K,
        (∏ j ∈ Finset.univ.erase k,
          Real.sigmoid ((y j - b.lower j) / τ) * Real.sigmoid ((b.upper j - y j) / τ)) •
          ((τ⁻¹ * (Real.sigmoid ((y k - b.lower k) / τ) *
              Real.sigmoid ((b.upper k - y k) / τ)) *
            (Real.sigmoid ((b.upper k - y k) / τ) -
              Real.sigmoid ((y k - b.lower k) / τ))) •
            (ContinuousLinearMap.proj k : (Fin K → ℝ) →L[ℝ] ℝ))) =
        sigmoidBoxRelaxFDeriv τ b y := by
    rw [sigmoidBoxRelaxFDeriv_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hmul :
        (∏ j ∈ Finset.univ.erase k,
            Real.sigmoid ((y j - b.lower j) / τ) * Real.sigmoid ((b.upper j - y j) / τ)) *
          (Real.sigmoid ((y k - b.lower k) / τ) * Real.sigmoid ((b.upper k - y k) / τ)) =
          sigmoidBoxRelax τ b y := by
      rw [sigmoidBoxRelax_def]
      exact Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ k)
    calc
      (∏ j ∈ Finset.univ.erase k,
          Real.sigmoid ((y j - b.lower j) / τ) * Real.sigmoid ((b.upper j - y j) / τ)) *
          (τ⁻¹ * (Real.sigmoid ((y k - b.lower k) / τ) *
              Real.sigmoid ((b.upper k - y k) / τ)) *
            (Real.sigmoid ((b.upper k - y k) / τ) -
              Real.sigmoid ((y k - b.lower k) / τ)))
          = τ⁻¹ * ((∏ j ∈ Finset.univ.erase k,
                Real.sigmoid ((y j - b.lower j) / τ) * Real.sigmoid ((b.upper j - y j) / τ)) *
              (Real.sigmoid ((y k - b.lower k) / τ) * Real.sigmoid ((b.upper k - y k) / τ))) *
              (Real.sigmoid ((b.upper k - y k) / τ) -
                Real.sigmoid ((y k - b.lower k) / τ)) := by ring
      _ = τ⁻¹ * sigmoidBoxRelax τ b y *
            (Real.sigmoid ((b.upper k - y k) / τ) -
              Real.sigmoid ((y k - b.lower k) / τ)) := by rw [hmul]
  rwa [heq_fn, heq_fderiv] at hprod

/-- The smooth sigmoid box relaxation `sigmoidBoxRelax τ b` is differentiable on `Fin K → ℝ`
for every `τ : ℝ` (in particular, for every positive temperature `τ > 0`). -/
theorem differentiable_sigmoidBoxRelax {K : ℕ} (τ : ℝ) (b : AxisBox K) :
    Differentiable ℝ (fun y : Fin K → ℝ ↦ sigmoidBoxRelax τ b y) :=
  fun y ↦ (hasFDerivAt_sigmoidBoxRelax τ b y).differentiableAt

/-- Under the Gaussian reparameterization `h(x) = m(x) + L(x) λ` with differentiable mean `m` and
continuous-linear factor `L`, every branch `x ↦ sigmoidBoxRelax τ b (m x + L x lam)` is
differentiable. -/
theorem differentiable_sigmoidBoxRelax_comp_reparam {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (τ : ℝ) (b : AxisBox K)
    {m : E → Fin K → ℝ} {L : E → (Fin K → ℝ) →L[ℝ] (Fin K → ℝ)} (lam : Fin K → ℝ)
    (hm : Differentiable ℝ m) (hL : Differentiable ℝ L) :
    Differentiable ℝ (fun x ↦ sigmoidBoxRelax τ b (m x + L x lam)) :=
  (differentiable_sigmoidBoxRelax τ b).comp (hm.add (hL.clm_apply (differentiable_const lam)))

/-- Matrix-valued version of `differentiable_sigmoidBoxRelax_comp_reparam`: for entrywise
differentiable Cholesky factor `L : E → Matrix (Fin K) (Fin K) ℝ`, `x ↦ sigmoidBoxRelax τ b
(m x + (L x).mulVec lam)` is differentiable. -/
theorem differentiable_sigmoidBoxRelax_comp_reparam_matrix {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℕ} (τ : ℝ) (b : AxisBox K)
    {m : E → Fin K → ℝ} {L : E → Matrix (Fin K) (Fin K) ℝ} (lam : Fin K → ℝ)
    (hm : Differentiable ℝ m) (hL : ∀ i j : Fin K, Differentiable ℝ (fun x ↦ L x i j)) :
    Differentiable ℝ (fun x ↦ sigmoidBoxRelax τ b (m x + (L x).mulVec lam)) := by
  have hmul : Differentiable ℝ (fun x ↦ (L x).mulVec lam) := by
    rw [differentiable_pi]
    intro i
    have heq : (fun x ↦ (L x).mulVec lam i) = ∑ j : Fin K, fun x ↦ L x i j * lam j := by
      ext x
      simp [Matrix.mulVec, dotProduct]
    rw [heq]
    exact Differentiable.sum fun j _ ↦ (hL i j).mul_const (lam j)
  exact (differentiable_sigmoidBoxRelax τ b).comp (hm.add hmul)

/-- Batch version of `differentiable_sigmoidBoxRelax_comp_reparam`: each inner box-relaxation
branch `x ↦ sigmoidBoxRelax τ b ((m x + L x lam) l)` appearing in the nested maximum of
`qPf2esMCUtility` is differentiable. -/
theorem differentiable_sigmoidBoxRelax_batch_comp_reparam {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q K : ℕ} (τ : ℝ) (b : AxisBox K) (l : Fin q)
    {m : E → Fin q → Fin K → ℝ}
    {L : E → (Fin q → Fin K → ℝ) →L[ℝ] (Fin q → Fin K → ℝ)}
    (lam : Fin q → Fin K → ℝ) (hm : Differentiable ℝ m) (hL : Differentiable ℝ L) :
    Differentiable ℝ (fun x ↦ sigmoidBoxRelax τ b ((m x + L x lam) l)) := by
  have hsum : Differentiable ℝ (fun x ↦ m x + L x lam) :=
    hm.add (hL.clm_apply (differentiable_const lam))
  have hcomp : Differentiable ℝ (fun x ↦ (m x + L x lam) l) := by
    simpa only [Function.comp_def] using (differentiable_apply l).comp hsum
  exact (differentiable_sigmoidBoxRelax τ b).comp hcomp

/-- Exact chain-rule Fréchet derivative of `qPf2esApprox` when every branch `u s j` has Fréchet
derivative `u' s j` at `X` and each Monte Carlo average satisfies
`(Nmc : ℝ)⁻¹ * ∑ j, u s j X < 1`. Matches the unsimplified double-negation form of the chain
rule. -/
theorem hasFDerivAt_qPf2esApprox {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {NF Nmc : ℕ} {u : Fin NF → Fin Nmc → E → ℝ} {u' : Fin NF → Fin Nmc → E →L[ℝ] ℝ} {X : E}
    (hu : ∀ s : Fin NF, ∀ j : Fin Nmc, HasFDerivAt (u s j) (u' s j) X)
    (havg : ∀ s : Fin NF, (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X < 1) :
    HasFDerivAt (fun x ↦ qPf2esApprox (fun s j ↦ u s j x) id)
      (-((NF : ℝ)⁻¹ •
        ∑ s : Fin NF,
          (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j)))) X := by
  have heq :
      (fun x ↦ qPf2esApprox (fun s j ↦ u s j x) id) =
        fun x ↦
          (NF : ℝ)⁻¹ * ∑ s : Fin NF,
            -Real.log (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j x) := by
    ext x
    simp only [qPf2esApprox_def, pf2esEmpirical_def, pf2esIntegrand_def, id_eq]
  rw [heq]
  have hterm :
      ∀ s : Fin NF,
        HasFDerivAt (fun x ↦ -Real.log (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j x))
          (-((1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j)))) X := by
    intro s
    have hsum : HasFDerivAt (fun x ↦ ∑ j : Fin Nmc, u s j x) (∑ j : Fin Nmc, u' s j) X :=
      HasFDerivAt.fun_sum fun j _ ↦ hu s j
    have hmul :
        HasFDerivAt (fun x ↦ (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j x)
          ((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j) X :=
      hsum.const_mul (Nmc : ℝ)⁻¹
    have hsub :
        HasFDerivAt (fun x ↦ 1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j x)
          (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j)) X :=
      hmul.const_sub 1
    have hne : 1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X ≠ 0 :=
      ne_of_gt (sub_pos.mpr (havg s))
    have hlog :
        HasFDerivAt (fun x ↦ Real.log (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j x))
          ((1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j))) X :=
      hsub.log hne
    exact hlog.neg
  have hsum_outer :
      HasFDerivAt (fun x ↦ ∑ s : Fin NF, -Real.log (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j x))
        (∑ s : Fin NF,
          -((1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j)))) X :=
    HasFDerivAt.fun_sum fun s _ ↦ hterm s
  have houter := hsum_outer.const_mul (NF : ℝ)⁻¹
  have heq_fderiv :
      (NF : ℝ)⁻¹ •
        ∑ s : Fin NF,
          -((1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j))) =
        -((NF : ℝ)⁻¹ •
          ∑ s : Fin NF,
            (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
              (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j))) := by
    rw [Finset.sum_neg_distrib, smul_neg]
  rw [← heq_fderiv]
  exact houter

/-- Simplified equivalent form of `hasFDerivAt_qPf2esApprox` after cancelling the two minus
signs. -/
theorem hasFDerivAt_qPf2esApprox_simplified {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {NF Nmc : ℕ} {u : Fin NF → Fin Nmc → E → ℝ} {u' : Fin NF → Fin Nmc → E →L[ℝ] ℝ} {X : E}
    (hu : ∀ s : Fin NF, ∀ j : Fin Nmc, HasFDerivAt (u s j) (u' s j) X)
    (havg : ∀ s : Fin NF, (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X < 1) :
    HasFDerivAt (fun x ↦ qPf2esApprox (fun s j ↦ u s j x) id)
      ((NF : ℝ)⁻¹ •
        ∑ s : Fin NF,
          (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            ((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j)) X := by
  have h := hasFDerivAt_qPf2esApprox hu havg
  have hsim :
      -((NF : ℝ)⁻¹ •
        ∑ s : Fin NF,
          (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
            (-((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j))) =
        (NF : ℝ)⁻¹ •
          ∑ s : Fin NF,
            (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, u s j X)⁻¹ •
              ((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, u' s j) := by
    simp only [smul_neg, Finset.sum_neg_distrib, neg_neg]
  rwa [hsim] at h

/-- Reparameterized Fréchet gradient of `qPf2esApprox` under `h_j(x) = m(x) + L(x) λ_j` with
held-fixed base samples `λ_j`. -/
theorem hasFDerivAt_qPf2esApprox_reparam {E V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {NF Nmc : ℕ}
    {ℓ : Fin NF → V → ℝ} {ℓ' : Fin NF → Fin Nmc → V →L[ℝ] ℝ}
    {m : E → V} {m' : E →L[ℝ] V} {L : E → V →L[ℝ] V} {L' : E →L[ℝ] V →L[ℝ] V}
    (lam : Fin Nmc → V) {X : E} (hm : HasFDerivAt m m' X) (hL : HasFDerivAt L L' X)
    (hℓ : ∀ s : Fin NF, ∀ j : Fin Nmc, HasFDerivAt (ℓ s) (ℓ' s j) (m X + L X (lam j)))
    (havg : ∀ s : Fin NF, (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, ℓ s (m X + L X (lam j)) < 1) :
    HasFDerivAt (fun x ↦ qPf2esApprox ℓ (fun j ↦ m x + L x (lam j)))
      ((NF : ℝ)⁻¹ •
        ∑ s : Fin NF,
          (1 - (Nmc : ℝ)⁻¹ * ∑ j : Fin Nmc, ℓ s (m X + L X (lam j)))⁻¹ •
            ((Nmc : ℝ)⁻¹ • ∑ j : Fin Nmc, (ℓ' s j).comp (m' + L'.flip (lam j)))) X := by
  have hcomp :
      ∀ s : Fin NF, ∀ j : Fin Nmc,
        HasFDerivAt (fun x ↦ ℓ s (m x + L x (lam j)))
          ((ℓ' s j).comp (m' + L'.flip (lam j))) X := by
    intro s j
    have hLapp : HasFDerivAt (fun x ↦ L x (lam j)) (L'.flip (lam j)) X := by
      simpa only [ContinuousLinearMap.comp_zero, zero_add] using
        hL.clm_apply (hasFDerivAt_const (lam j) X)
    exact (hℓ s j).comp X (hm.add hLapp)
  simpa only [qPf2esApprox_def, id_eq] using
    hasFDerivAt_qPf2esApprox_simplified hcomp havg

/-- Whenever `(i₀, l₀)` achieves the global maximum of `sigmoidBoxRelax τ (boxes i) (y l)`
across all `i : Fin Np` and `l : Fin q`, `qPf2esMCUtility τ boxes y` equals that active
branch. -/
theorem qPf2esMCUtility_eq_of_le {Np q K : ℕ} (τ : ℝ) (boxes : Fin Np → AxisBox K)
    (y : Fin q → Fin K → ℝ) (i₀ : Fin Np) (l₀ : Fin q)
    (hle : ∀ i : Fin Np, ∀ l : Fin q,
      sigmoidBoxRelax τ (boxes i) (y l) ≤ sigmoidBoxRelax τ (boxes i₀) (y l₀)) :
    qPf2esMCUtility τ boxes y = sigmoidBoxRelax τ (boxes i₀) (y l₀) := by
  have hNp : 0 < Np := Fin.pos i₀
  have hq : 0 < q := Fin.pos l₀
  have hNp_ne : (Finset.univ : Finset (Fin Np)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hNp)
  have hq_ne : (Finset.univ : Finset (Fin q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hq)
  rw [qPf2esMCUtility_def, dite_eq_left hNp, dite_eq_left hq]
  refine le_antisymm ?_ ?_
  · exact Finset.sup'_le hNp_ne _ fun i _ ↦
      Finset.sup'_le hq_ne _ fun l _ ↦ hle i l
  · exact le_trans
      (Finset.le_sup' (fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i₀) (y l))
        (Finset.mem_univ l₀))
      (Finset.le_sup' (fun i : Fin Np ↦
        Finset.univ.sup' hq_ne fun l : Fin q ↦ sigmoidBoxRelax τ (boxes i) (y l))
        (Finset.mem_univ i₀))

private lemma continuous_sigmoidBoxRelax {K : ℕ} (τ : ℝ) (b : AxisBox K) :
    Continuous (fun y : Fin K → ℝ ↦ sigmoidBoxRelax τ b y) :=
  continuous_iff_continuousAt.mpr fun y ↦ (hasFDerivAt_sigmoidBoxRelax τ b y).continuousAt

/-- On the non-tie locus where a unique pair `(i₀, l₀)` strictly maximizes
`sigmoidBoxRelax τ (boxes i) (y l)` at `y`, `qPf2esMCUtility τ boxes` agrees on a neighborhood of
`y` with the smooth branch `z ↦ sigmoidBoxRelax τ (boxes i₀) (z l₀)` and therefore has exact
Fréchet derivative at `y`. -/
theorem hasFDerivAt_qPf2esMCUtility_at_unique_max {Np q K : ℕ} (τ : ℝ)
    (boxes : Fin Np → AxisBox K) (y : Fin q → Fin K → ℝ) (i₀ : Fin Np) (l₀ : Fin q)
    (hmax : ∀ i : Fin Np, ∀ l : Fin q, (i, l) ≠ (i₀, l₀) →
      sigmoidBoxRelax τ (boxes i) (y l) < sigmoidBoxRelax τ (boxes i₀) (y l₀)) :
    HasFDerivAt (fun z : Fin q → Fin K → ℝ ↦ qPf2esMCUtility τ boxes z)
      ((sigmoidBoxRelaxFDeriv τ (boxes i₀) (y l₀)).comp
        (ContinuousLinearMap.proj l₀ : (Fin q → Fin K → ℝ) →L[ℝ] (Fin K → ℝ))) y := by
  have hev_pair :
      ∀ p : Fin Np × Fin q,
        ∀ᶠ z in 𝓝 y,
          p ≠ (i₀, l₀) →
            sigmoidBoxRelax τ (boxes p.1) (z p.2) < sigmoidBoxRelax τ (boxes i₀) (z l₀) := by
    intro p
    by_cases hp : p = (i₀, l₀)
    · exact Eventually.of_forall fun _ hne ↦ absurd hp hne
    · have hcont₁ :
          ContinuousAt (fun z : Fin q → Fin K → ℝ ↦ sigmoidBoxRelax τ (boxes p.1) (z p.2)) y :=
        ((continuous_sigmoidBoxRelax τ (boxes p.1)).comp (continuous_apply p.2)).continuousAt
      have hcont₂ :
          ContinuousAt (fun z : Fin q → Fin K → ℝ ↦ sigmoidBoxRelax τ (boxes i₀) (z l₀)) y :=
        ((continuous_sigmoidBoxRelax τ (boxes i₀)).comp (continuous_apply l₀)).continuousAt
      exact (hcont₁.eventually_lt hcont₂ (hmax p.1 p.2 hp)).mono fun _ hlt _ ↦ hlt
  have hev_all :
      ∀ᶠ z in 𝓝 y,
        ∀ p : Fin Np × Fin q,
          p ≠ (i₀, l₀) →
            sigmoidBoxRelax τ (boxes p.1) (z p.2) < sigmoidBoxRelax τ (boxes i₀) (z l₀) :=
    Filter.eventually_all.mpr hev_pair
  have hev_eq :
      (fun z : Fin q → Fin K → ℝ ↦ qPf2esMCUtility τ boxes z) =ᶠ[𝓝 y]
        fun z : Fin q → Fin K → ℝ ↦ sigmoidBoxRelax τ (boxes i₀) (z l₀) := by
    refine hev_all.mono fun z hz ↦ ?_
    refine qPf2esMCUtility_eq_of_le τ boxes z i₀ l₀ fun i l ↦ ?_
    by_cases hil : (i, l) = (i₀, l₀)
    · rcases Prod.ext_iff.mp hil with ⟨rfl, rfl⟩
      exact le_rfl
    · exact (hz (i, l) hil).le
  have hbranch :
      HasFDerivAt (fun z : Fin q → Fin K → ℝ ↦ sigmoidBoxRelax τ (boxes i₀) (z l₀))
        ((sigmoidBoxRelaxFDeriv τ (boxes i₀) (y l₀)).comp
          (ContinuousLinearMap.proj l₀ : (Fin q → Fin K → ℝ) →L[ℝ] (Fin K → ℝ))) y :=
    (hasFDerivAt_sigmoidBoxRelax τ (boxes i₀) (y l₀)).comp y
      (ContinuousLinearMap.proj l₀ : (Fin q → Fin K → ℝ) →L[ℝ] (Fin K → ℝ)).hasFDerivAt
  exact hbranch.congr_of_eventuallyEq hev_eq

/-- On the non-tie locus where a unique `(i₀, l₀)` strictly maximizes over all other `(i, l)` at
`h X` and `h` has Fréchet derivative `h'` at `X`, `x ↦ qPf2esMCUtility τ boxes (h x)` is
Fréchet differentiable at `X` with exact chain-rule derivative through the active box branch. -/
theorem hasFDerivAt_qPf2esMCUtility_of_unique_max {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Np q K : ℕ} (τ : ℝ) (boxes : Fin Np → AxisBox K)
    {h : E → Fin q → Fin K → ℝ} {h' : E →L[ℝ] (Fin q → Fin K → ℝ)} {X : E}
    (hh : HasFDerivAt h h' X) (i₀ : Fin Np) (l₀ : Fin q)
    (hmax : ∀ i : Fin Np, ∀ l : Fin q, (i, l) ≠ (i₀, l₀) →
      sigmoidBoxRelax τ (boxes i) (h X l) < sigmoidBoxRelax τ (boxes i₀) (h X l₀)) :
    HasFDerivAt (fun x ↦ qPf2esMCUtility τ boxes (h x))
      (((sigmoidBoxRelaxFDeriv τ (boxes i₀) (h X l₀)).comp
        (ContinuousLinearMap.proj l₀ : (Fin q → Fin K → ℝ) →L[ℝ] (Fin K → ℝ))).comp h') X :=
  (hasFDerivAt_qPf2esMCUtility_at_unique_max τ boxes (h X) i₀ l₀ hmax).comp X hh

/-- Exact reparameterized Fréchet gradient of `qPf2esApprox` evaluated directly on the paper's
Monte Carlo batch utility `qPf2esMCUtility` on the non-tie locus (Appendix C.2, Eq. 21 & L826):
whenever for each fantasy Pareto frontier `s : Fin NF` and Monte Carlo base sample `j : Fin Nmc`,
a unique pair `(i0 s j, l0 s j)` strictly maximizes `sigmoidBoxRelax τ (boxes s i) ((m X +
L X (lam j)) l)` at `X`, the full acquisition approximation `x ↦ qPf2esApprox (fun s h ↦
qPf2esMCUtility τ (boxes s) h) (fun j ↦ m x + L x (lam j))` is Fréchet differentiable at `X`
with the exact chain-rule gradient. -/
theorem hasFDerivAt_qPf2esApprox_mcUtility_reparam {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {NF Nmc Np q K : ℕ} (hK : 0 < K) (τ : ℝ)
    (boxes : Fin NF → Fin Np → AxisBox K)
    {m : E → Fin q → Fin K → ℝ} {m' : E →L[ℝ] (Fin q → Fin K → ℝ)}
    {L : E → (Fin q → Fin K → ℝ) →L[ℝ] (Fin q → Fin K → ℝ)}
    {L' : E →L[ℝ] (Fin q → Fin K → ℝ) →L[ℝ] (Fin q → Fin K → ℝ)}
    (lam : Fin Nmc → Fin q → Fin K → ℝ) {X : E}
    (hm : HasFDerivAt m m' X) (hL : HasFDerivAt L L' X)
    (i0 : Fin NF → Fin Nmc → Fin Np) (l0 : Fin NF → Fin Nmc → Fin q)
    (hmax : ∀ s : Fin NF, ∀ j : Fin Nmc, ∀ i : Fin Np, ∀ l : Fin q,
      (i, l) ≠ (i0 s j, l0 s j) →
      sigmoidBoxRelax τ (boxes s i) ((m X + L X (lam j)) l) <
        sigmoidBoxRelax τ (boxes s (i0 s j)) ((m X + L X (lam j)) (l0 s j))) :
    HasFDerivAt
      (fun x ↦
        qPf2esApprox (fun s h ↦ qPf2esMCUtility τ (boxes s) h) (fun j ↦ m x + L x (lam j)))
      ((NF : ℝ)⁻¹ •
        ∑ s : Fin NF,
          (1 - (Nmc : ℝ)⁻¹ *
            ∑ j : Fin Nmc, qPf2esMCUtility τ (boxes s) (m X + L X (lam j)))⁻¹ •
            ((Nmc : ℝ)⁻¹ •
              ∑ j : Fin Nmc,
                ((sigmoidBoxRelaxFDeriv τ (boxes s (i0 s j))
                    ((m X + L X (lam j)) (l0 s j))).comp
                  (ContinuousLinearMap.proj (l0 s j) :
                    (Fin q → Fin K → ℝ) →L[ℝ] (Fin K → ℝ))).comp
                  (m' + L'.flip (lam j)))) X :=
  hasFDerivAt_qPf2esApprox_reparam lam hm hL
    (fun s j ↦
      hasFDerivAt_qPf2esMCUtility_at_unique_max τ (boxes s) (m X + L X (lam j))
        (i0 s j) (l0 s j) (hmax s j))
    (fun s ↦ qPf2esMCUtility_avg_lt_one hK τ (boxes s) (fun j ↦ m X + L X (lam j)))

end Papers.arxiv_2204_05411

end
