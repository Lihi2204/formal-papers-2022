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

public import Papers.arxiv_2204_12621.DyadicIntervals
public import PaperLib.Analysis.Approximation.SamplingNumber
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic Examples Showing Sharpness of $L^2$ Sampling Bounds
Formalization of Section 7 (`Example \ref{ex1}`, L1652--1725, and `Example \ref{ex2}`,
L1730--1783) of Dolbeault, Krieg, and Ullrich (`arXiv:2204.12621v1`), constructing dyadic
step-function classes on `[0, 1)` showing sharpness of the $\alpha = 1/2$, $\beta > 1$ logarithmic
gap and the $p = 2$ / $s = 1/2$ boundary obstruction.
## Main declarations
* `dyadicCoeffSet`, `dyadicClass`, `memLp_dyadicClass`, `isAssumptionA_dyadicClass`,
  `kolmogorovWidthE_dyadicClass_le`, `exists_vanishing_dyadicClass_le_norm_integral`,
  `le_samplingNumberE_dyadicClass`: `Example \ref{ex1}` ($1 < \beta$).
* `logLogCoeffSet`, `logLogDyadicClass`, `logLogDyadicClassL2`, `isAssumptionA_logLogDyadicClass`,
  `kolmogorovWidthE_logLogDyadicClass_le`, `summable_kolmogorovWidthE_mul_sqrt_log_sq`,
  `exists_vanishing_logLogDyadicClass_le_norm_integral`,
  `one_le_samplingNumberE_logLogDyadicClass`: `Example \ref{ex2}` ($p = 2$ / $s = 1/2$ boundary).
* Formalization notes: None.
-/

@[expose] public section

namespace Papers.arxiv_2204_12621
open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. First Dyadic Example (`Example \ref{ex1}`) -/
section Example1
/-- Coefficient set $\mathcal C_\beta$: sequences $(c_{\ell, k})$ with
$\sum_{k < 2^\ell} |c_{\ell, k}|^2 \le (\ell + 1)^{-2\beta}$ for all $\ell \in \mathbb{N}$. -/
def dyadicCoeffSet (β : ℝ) : Set ((ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) :=
  {c | ∀ ℓ : ℕ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ ((ℓ : ℝ) + 1) ^ (-2 * β)}
@[simp, grind =]
theorem mem_dyadicCoeffSet_iff {β : ℝ} {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} :
    c ∈ dyadicCoeffSet β ↔
      ∀ ℓ : ℕ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ ((ℓ : ℝ) + 1) ^ (-2 * β) := Iff.rfl
/-- Function class $F_\beta = \{f_{\mathbf c} : \mathbf c \in \mathcal C_\beta\}$ on
`[0, 1)`. -/
noncomputable def dyadicClass (β : ℝ) : Set (unitHalfOpen → ℂ) :=
  Set.range fun c : dyadicCoeffSet β ↦ dyadicSeriesFunc c.1
@[simp, grind =]
theorem mem_dyadicClass_iff {β : ℝ} {f : unitHalfOpen → ℂ} :
    f ∈ dyadicClass β ↔ ∃ c ∈ dyadicCoeffSet β, dyadicSeriesFunc c = f :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hf⟩ ↦ ⟨⟨c, hc⟩, hf⟩⟩
private noncomputable def polyWeight (β : ℝ) (ℓ : ℕ) : ℝ := ((ℓ : ℝ) + 1) ^ (-β)
private lemma polyWeight_pos (β : ℝ) (ℓ : ℕ) : 0 < polyWeight β ℓ := by
  dsimp [polyWeight]; positivity
private lemma polyWeight_sq (β : ℝ) (ℓ : ℕ) :
    polyWeight β ℓ ^ 2 = ((ℓ : ℝ) + 1) ^ (-2 * β) := by
  dsimp [polyWeight]
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
private lemma polyWeight_antitone {β : ℝ} (hβ : 0 ≤ β) : Antitone (polyWeight β) := fun _ _ hℓ ↦
  Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast Nat.add_le_add_right hℓ 1)
    (neg_nonpos.mpr hβ)
private lemma summable_polyWeight {β : ℝ} (hβ : 1 < β) : Summable (polyWeight β) := by
  refine ((Real.summable_one_div_nat_add_rpow 1 β).mpr hβ).congr fun ℓ ↦ ?_
  dsimp [polyWeight]
  rw [abs_of_pos (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1), one_div, ← Real.rpow_neg (by positivity)]
private lemma norm_dyadicLevelTerm_le_polyWeight {β : ℝ} {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    (hc : c ∈ dyadicCoeffSet β) (ℓ : ℕ) (x : unitHalfOpen) :
    ‖dyadicLevelTerm c ℓ x‖ ≤ polyWeight β ℓ :=
  norm_dyadicLevelTerm_le_of_sum_sq_le (polyWeight_pos β ℓ).le
    (by simpa [polyWeight_sq] using hc ℓ) x
private lemma polyWeight_tail_le_rpow_log {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : 2 ≤ n) :
    (Real.sqrt 2)⁻¹ ^ (Nat.log 2 n + 1) * polyWeight β (Nat.log 2 n + 1) ≤
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β) := by
  have h1 := inv_sqrt_two_pow_le_rpow_neg_half (by omega) (Nat.lt_pow_succ_log_self one_lt_two n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlog_lt : Real.log (n : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by linarith [log_lt_natLog_add_one hn]
  have h2 : polyWeight β (Nat.log 2 n + 1) ≤ (Real.log (n : ℝ)) ^ (-β) := by
    dsimp [polyWeight]; push_cast
    rw [show (Nat.log 2 n : ℝ) + 1 + 1 = (Nat.log 2 n : ℝ) + 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hlog_pos hlog_lt (by linarith)
  exact mul_le_mul h1 h2 (polyWeight_pos β _).le (by positivity)
/-- Every series in `dyadicClass β` converges uniformly on `[0, 1)` when `1 < β`. -/
theorem tendstoUniformly_dyadicSeriesFunc_of_mem_dyadicCoeffSet {β : ℝ} (hβ : 1 < β)
    {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} (hc : c ∈ dyadicCoeffSet β) :
    TendstoUniformly (fun N x ↦ ∑ ℓ ∈ Finset.range N, dyadicLevelTerm c ℓ x)
      (dyadicSeriesFunc c) atTop :=
  tendstoUniformly_dyadicSeriesFunc_of_bound (summable_polyWeight hβ)
    (norm_dyadicLevelTerm_le_polyWeight hc)
/-- Every function in `dyadicClass β` (`1 < β`) belongs to `L²(unitHalfOpenVolume)`. -/
theorem memLp_dyadicClass {β : ℝ} (hβ : 1 < β) :
    ∀ f ∈ dyadicClass β, MemLp f 2 unitHalfOpenVolume := by
  rintro _ ⟨⟨c, hc⟩, rfl⟩; exact memLp_dyadicSeriesFunc_of_bound (summable_polyWeight hβ)
    (norm_dyadicLevelTerm_le_polyWeight hc)
/-- `dyadicClass β` satisfies Assumption A with respect to Lebesgue probability measure on
`[0, 1)` whenever `1 < β`. -/
theorem isAssumptionA_dyadicClass {β : ℝ} (hβ : 1 < β) :
    Function.IsAssumptionA unitHalfOpenVolume (dyadicClass β) := by
  refine Function.isAssumptionA_of_separable_supDist unitHalfOpenVolume ?_ ?_ ?_
  · rintro _ ⟨⟨c, hc⟩, rfl⟩
    exact bddAbove_dyadicSeriesFunc_of_bound (summable_polyWeight hβ)
      (norm_dyadicLevelTerm_le_polyWeight hc)
  · exact fun f hf ↦ (memLp_dyadicClass hβ f hf).aestronglyMeasurable
  · let S₀ : Set (unitHalfOpen → ℂ) :=
      (Set.range fun p : FinRatCoeffs ↦ dyadicSeriesFunc (finRatCoeff p)) ∩ dyadicClass β
    refine ⟨S₀, Set.inter_subset_right, (Set.countable_range _).mono Set.inter_subset_left, ?_⟩
    rintro _ ⟨⟨c, hc⟩, rfl⟩ ε hε; obtain ⟨p, hp_bound, hp_dist⟩ := exists_finRatCoeff_dist_lt
      (fun ℓ ↦ (polyWeight_pos β ℓ).le) (summable_polyWeight hβ)
      (fun ℓ ↦ by simpa [polyWeight_sq] using hc ℓ) hε
    refine ⟨dyadicSeriesFunc (finRatCoeff p),
      ⟨⟨p, rfl⟩, ⟨⟨finRatCoeff p, fun ℓ ↦ by simpa [polyWeight_sq] using hp_bound ℓ⟩, rfl⟩⟩,
      hp_dist⟩
/-- Kolmogorov width upper bound for `Example \ref{ex1}`:
$d_n(F_\beta) \lesssim n^{-1/2} (\log n)^{-\beta}$ for $\beta > 1$. -/
theorem kolmogorovWidthE_dyadicClass_le {β : ℝ} (hβ : 1 < β) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
        (Set.range fun f : dyadicClass β ↦ (memLp_dyadicClass hβ f.1 f.2).toLp f.1) n ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β)) := by
  let C : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  refine ⟨C, hC, 2, fun n hn ↦ ?_⟩
  let L : ℕ := Nat.log 2 n; have hrank : Module.rank ℂ (dyadicSubspace L) ≤ (n : Cardinal) := by
    rw [rank_dyadicSubspace]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine Metric.kolmogorovWidthE_le_of_forall_infEdist_le hrank ?_
  rintro _ ⟨⟨f, ⟨⟨c, hc⟩, rfl⟩⟩, rfl⟩
  have hinf := infEDist_toLp_dyadicSubspace_le_of_antitone (fun ℓ ↦ (polyWeight_pos β ℓ).le)
    (polyWeight_antitone (by linarith)) (summable_polyWeight hβ)
    (norm_dyadicLevelTerm_le_polyWeight hc) (fun ℓ ↦ by simpa [polyWeight_sq] using hc ℓ)
    (memLp_dyadicClass hβ _ ⟨⟨c, hc⟩, rfl⟩) L
  refine hinf.trans (ENNReal.ofReal_le_ofReal ?_)
  have htail := polyWeight_tail_le_rpow_log (β := β) (by linarith) hn
  exact ((mul_le_mul_of_nonneg_left htail hC.le).trans_eq' (by ring)).trans_eq (by ring)
/-- Quadrature and vanishing-function lower bound for `Example \ref{ex1}`: for large `n` and any
`n` sampling nodes, there exists $f \in F_\beta$ vanishing at every node with
$\left|\int_{[0, 1)} f \, dx\right| \gtrsim n^{-1/2} (\log n)^{-\beta + 1}$. -/
theorem exists_vanishing_dyadicClass_le_norm_integral {β : ℝ} (hβ : 1 < β) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ x : Fin n → unitHalfOpen,
      ∃ f ∈ dyadicClass β, (∀ i : Fin n, f (x i) = 0) ∧
        c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1) ≤
          ‖∫ t, f t ∂unitHalfOpenVolume‖ := by
  let C₀ : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hC₀ : 0 < C₀ := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  let c₁ : ℝ := (2 : ℝ) ^ (-β) * (2 / Real.log 2) ^ (-β + 1)
  have hlog2 : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hc₁ : 0 < c₁ := by positivity
  let c : ℝ := c₁ / 2
  have hc_pos : 0 < c := half_pos hc₁
  obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp (summable_polyWeight hβ).hasSum.tendsto_sum_nat
    1 zero_lt_one
  have htail_L₀ : ∑' j : ℕ, polyWeight β (j + (L₀ + 1)) ≤ 1 := by
    have hsplit := (summable_polyWeight hβ).sum_add_tsum_nat_add (L₀ + 1)
    have hdist := hL₀ (L₀ + 1) (Nat.le_succ L₀)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist; linarith
  let N₀ : ℕ := max 4 (max (2 ^ L₀) (Nat.ceil (Real.exp (2 * C₀ / c₁)) + 1))
  refine ⟨c, hc_pos, N₀, fun n hn x ↦ ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnL₀ : 2 ^ L₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_exp : Nat.ceil (Real.exp (2 * C₀ / c₁)) + 1 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : 0 < n := by omega
  let L : ℕ := Nat.log 2 n
  have hL_ge : L₀ ≤ L := Nat.le_log_of_pow_le one_lt_two hnL₀
  have hL_ge2 : 2 ≤ L := Nat.le_log_of_pow_le one_lt_two (by omega : 2 ^ 2 ≤ n)
  let v : ℕ → ℝ := fun ℓ ↦ if L < ℓ then polyWeight β ℓ else 0
  have hv_nn : ∀ ℓ, 0 ≤ v ℓ := fun ℓ ↦ by
    dsimp [v]
    split_ifs
    · exact (polyWeight_pos β ℓ).le
    · exact le_rfl
  have hv_le : ∀ ℓ, v ℓ ≤ polyWeight β ℓ := fun ℓ ↦ by
    dsimp [v]; split_ifs <;> [exact le_rfl; exact (polyWeight_pos β ℓ).le]
  let cL := dyadicCancelCoeff x v; have hcL_mem : cL ∈ dyadicCoeffSet β := fun ℓ ↦ by
    rw [sum_norm_dyadicCancelCoeff_sq hn_pos x v ℓ, ← polyWeight_sq]
    exact pow_le_pow_left₀ (hv_nn ℓ) (hv_le ℓ) 2
  let hterm : ℕ → ℝ := fun j ↦ (Real.sqrt ((dyadicCoveredIndices x (j + (L + 1))).card : ℝ))⁻¹ *
      polyWeight β (j + (L + 1))
  have hterm_nn : ∀ j, 0 ≤ hterm j := fun j ↦ mul_nonneg (by positivity) (polyWeight_pos β _).le
  have hterm_le : ∀ j, hterm j ≤ polyWeight β (j + (L + 1)) := fun j ↦
    mul_le_of_le_one_left (polyWeight_pos β _).le (inv_le_one_of_one_le₀
      (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (dyadicCoveredIndices_card_pos hn_pos x _))))
  have hsum_hterm : Summable hterm := Summable.of_nonneg_of_le hterm_nn hterm_le
    ((summable_polyWeight hβ).comp_injective (add_left_injective (L + 1)))
  let h : ℝ := ∑' j : ℕ, hterm j; have hh_nn : 0 ≤ h := tsum_nonneg hterm_nn
  have hh_le_one : h ≤ 1 := by
    have h1 : ∀ j, hterm j ≤ polyWeight β (j + (L₀ + 1)) := fun j ↦
      (hterm_le j).trans (polyWeight_antitone (by linarith) (by omega))
    exact (Summable.tsum_le_tsum h1 hsum_hterm
      ((summable_polyWeight hβ).comp_injective (add_left_injective (L₀ + 1)))).trans htail_L₀
  have hh_ge : c₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1) ≤ h := by
    have hterm_ge : ∀ j ∈ Finset.range (L + 2),
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-β) * ((L : ℝ) + 2) ^ (-β)) ≤ hterm j := fun j
          hj ↦ by
      have hinv := rpow_neg_half_le_inv_sqrt _ (n : ℝ)
        (Nat.cast_pos.mpr (dyadicCoveredIndices_card_pos hn_pos x (j + (L + 1))))
        (Nat.cast_le.mpr (dyadicCoveredIndices_card_le x (j + (L + 1))))
      have harg : ((j + (L + 1) : ℕ) : ℝ) + 1 ≤ 2 * ((L : ℝ) + 2) := by
        have hjR : (j : ℝ) < (L : ℝ) + 2 := by exact_mod_cast Finset.mem_range.mp hj
        push_cast; linarith
      have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < _) harg (by linarith
        : -β ≤ 0)
      rw [Real.mul_rpow zero_le_two (by positivity)] at hrpow
      exact mul_le_mul hinv hrpow (by positivity) (by positivity)
    have hadd : ((L : ℝ) + 2) * ((L : ℝ) + 2) ^ (-β) = ((L : ℝ) + 2) ^ (-β + 1) := by
      nth_rw 1 [← Real.rpow_one ((L : ℝ) + 2)]
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (L : ℝ) + 2)]; congr 1; ring
    have hsum_block :
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-β) * ((L : ℝ) + 2) ^ (-β + 1)) ≤
          ∑ j ∈ Finset.range (L + 2), hterm j := by
      have hle := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle; push_cast at hle
      calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-β) * ((L : ℝ) + 2) ^ (-β + 1))
          = ((L : ℝ) + 2) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) *
              ((2 : ℝ) ^ (-β) * ((L : ℝ) + 2) ^ (-β))) := by rw [← hadd]; ring
        _ ≤ ∑ j ∈ Finset.range (L + 2), hterm j := hle
    have hlog_ge : (2 / Real.log 2) ^ (-β + 1) * (Real.log (n : ℝ)) ^ (-β + 1) ≤
        ((L : ℝ) + 2) ^ (-β + 1) := by
      have hLlog : (L : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_pow 2 L]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn_pos.ne')
      have hL2 : (L : ℝ) + 2 ≤ (2 / Real.log 2) * Real.log (n : ℝ) := by
        have hL_real : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge2
        calc (L : ℝ) + 2 ≤ 2 * (L : ℝ) := by linarith
          _ = (2 / Real.log 2) * ((L : ℝ) * Real.log 2) := by field_simp
          _ ≤ (2 / Real.log 2) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left hLlog (by positivity)
      have hle := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (L : ℝ) + 2) hL2
        (by linarith : -β + 1 ≤ 0)
      rwa [Real.mul_rpow (by positivity)
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).le] at hle
    calc c₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1)
        = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-β) *
            ((2 / Real.log 2) ^ (-β + 1) * (Real.log (n : ℝ)) ^ (-β + 1))) := by dsimp [c₁]; ring
      _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((2 : ℝ) ^ (-β) * ((L : ℝ) + 2) ^ (-β + 1)) := by gcongr
      _ ≤ ∑ j ∈ Finset.range (L + 2), hterm j := hsum_block
      _ ≤ h := hsum_hterm.sum_le_tsum (Finset.range (L + 2)) (fun j _ ↦ hterm_nn j)
  have hcL_at : ∀ i : Fin n, dyadicSeriesFunc cL (x i) = (h : ℂ) := fun i ↦ by
    have hreal_sum : Summable fun ℓ : ℕ ↦
        (Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ := by
      rw [← summable_nat_add_iff (L + 1)]; exact hsum_hterm.congr fun j ↦ by
        dsimp only [hterm, v]; rw [ite_eq_left_iff.mpr (fun hlt ↦ (hlt (by omega)).elim)]
    have hsplit : (∑' ℓ : ℕ, (Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * v ℓ) = h := by
      rw [← hreal_sum.sum_add_tsum_nat_add (L + 1), Finset.sum_eq_zero (fun ℓ hℓ ↦ by
        have hle : ¬ L < ℓ := by have := Finset.mem_range.mp hℓ; omega
        dsimp only [v]; split_ifs; simp), zero_add]
      refine tsum_congr fun j ↦ by
        dsimp only [hterm, v]; rw [ite_eq_left_iff.mpr (fun hlt ↦ (hlt (by omega)).elim)]
    rw [dyadicSeriesFunc_dyadicCancelCoeff_at_of_summable x v hreal_sum i, hsplit]
  have hcL_memLp : MemLp (dyadicSeriesFunc cL) 2 unitHalfOpenVolume :=
    memLp_dyadicClass hβ _ ⟨⟨cL, hcL_mem⟩, rfl⟩
  have hcL_int : ‖∫ t, dyadicSeriesFunc cL t ∂unitHalfOpenVolume‖ ≤
      c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1) := by
    have hv0 : ∀ ℓ ≤ L, v ℓ = 0 := fun ℓ hℓ ↦ by
      dsimp only [v]; exact ite_eq_right_iff.mpr (fun hgt ↦ (Nat.not_lt.mpr hℓ hgt).elim)
    have hL2 := norm_integral_dyadicCancelCoeff_le hn_pos x (fun ℓ ↦ (polyWeight_pos β ℓ).le)
      (polyWeight_antitone (by linarith)) (summable_polyWeight hβ) hv_nn hv_le hv_le hv0 hcL_memLp
    have htail := polyWeight_tail_le_rpow_log (β := β) (by linarith) (by omega : 2 ≤ n)
    have hint_le : ‖∫ t, dyadicSeriesFunc cL t ∂unitHalfOpenVolume‖ ≤
        C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β) :=
      hL2.trans ((mul_le_mul_of_nonneg_left htail hC₀.le).trans_eq' (by ring) |>.trans_eq (by ring))
    have hlog_big : 2 * C₀ / c₁ ≤ Real.log (n : ℝ) := by
      have hexp_lt : Real.exp (2 * C₀ / c₁) < (n : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast hn_exp)
      simpa [Real.log_exp] using (Real.log_lt_log (Real.exp_pos _) hexp_lt).le
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hC₀_le : C₀ ≤ c * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog_big hc_pos.le
      have heq : c * (2 * C₀ / c₁) = C₀ := by dsimp [c]; field_simp
      exact heq.symm.trans_le hm
    exact (hint_le.trans (by gcongr : C₀ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β) ≤
      (c * Real.log (n : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β))).trans_eq
      (by rw [Real.rpow_add hlog_pos, Real.rpow_one]; ring)
  let cF := dyadicComplementCoeff h cL; have hcF_mem : cF ∈ dyadicCoeffSet β := fun ℓ ↦ by
    rcases ℓ with _ | ℓ
    · simp only [cF, dyadicComplementCoeff_apply, ↓reduceIte, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hh_nn, Nat.cast_zero, zero_add, Real.one_rpow]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, pow_zero, one_smul]; nlinarith
    · have heq : ∀ k : Fin (2 ^ (ℓ + 1)), ‖cF (ℓ + 1) k‖ ^ 2 = ‖cL (ℓ + 1) k‖ ^ 2 := fun k ↦ by
        simp [cF]
      simpa [heq] using hcL_mem (ℓ + 1)
  have hfc_fun : dyadicSeriesFunc cF = fun t ↦ (h : ℂ) - dyadicSeriesFunc cL t :=
    funext fun t ↦ dyadicSeriesFunc_dyadicComplementCoeff (h := h) (c := cL)
      (fun k ↦ by simp [cL, v]) (summable_polyWeight hβ)
      (norm_dyadicLevelTerm_le_polyWeight hcL_mem) t
  refine ⟨dyadicSeriesFunc cF, ⟨⟨cF, hcF_mem⟩, rfl⟩, fun i ↦ ?_, ?_⟩
  · rw [hfc_fun]; dsimp only; rw [hcL_at i, sub_self]
  · rw [hfc_fun]; dsimp only
    have hc_half : c₁ * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1) -
        c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1) =
        c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (n : ℝ)) ^ (-β + 1) := by dsimp [c]; ring
    linarith [hh_ge, hcL_int, sub_norm_integral_le_norm_integral hh_nn hcL_memLp]
/-- Sampling number lower bound for `Example \ref{ex1}`:
$g_n(F_\beta) \gtrsim n^{-1/2} (\log n)^{-\beta + 1}$ for $\beta > 1$. -/
theorem le_samplingNumberE_dyadicClass {β : ℝ} (hβ : 1 < β) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ENNReal.ofReal (c * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log n) ^ (-β + 1)) ≤
        MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume (dyadicClass β) n := by
  obtain ⟨c, hc, N₀, hN₀⟩ := exists_vanishing_dyadicClass_le_norm_integral hβ
  exact ⟨c, hc, N₀, fun n hn ↦
    ofReal_le_samplingNumberE_of_vanishing (memLp_dyadicClass hβ) (hN₀ n hn)⟩
end Example1

/-! ### 2. Boundary Dyadic Example (`Example \ref{ex2}`) -/
section Example2
/-- Coefficient set for `Example \ref{ex2}`: finitely supported sequences $(c_{\ell, k})$ with
$\sum_{k < 2^\ell} |c_{\ell, k}|^2 \le (\ell + 1)^{-2} (\log(\ell + e))^{-2}$. -/
def logLogCoeffSet : Set ((ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ) :=
  {c | (∃ M : ℕ, ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0) ∧
    ∀ ℓ : ℕ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤
      ((ℓ : ℝ) + 1) ^ (-2 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-2 : ℝ)}
@[simp, grind =]
theorem mem_logLogCoeffSet_iff {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ} :
    c ∈ logLogCoeffSet ↔ (∃ M : ℕ, ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0) ∧
      ∀ ℓ : ℕ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤
        ((ℓ : ℝ) + 1) ^ (-2 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-2 : ℝ) := Iff.rfl
/-- Function class $F$ from `Example \ref{ex2}` on `[0, 1)`. -/
noncomputable def logLogDyadicClass : Set (unitHalfOpen → ℂ) :=
  Set.range fun c : logLogCoeffSet ↦ dyadicSeriesFunc c.1
@[simp, grind =]
theorem mem_logLogDyadicClass_iff {f : unitHalfOpen → ℂ} :
    f ∈ logLogDyadicClass ↔ ∃ c ∈ logLogCoeffSet, dyadicSeriesFunc c = f :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.1, c.2, hc⟩, fun ⟨c, hc, hf⟩ ↦ ⟨⟨c, hc⟩, hf⟩⟩
private noncomputable def logLogWeight (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) + 1)⁻¹ * (Real.log ((ℓ : ℝ) + Real.exp 1))⁻¹
private lemma logLogWeight_zero : logLogWeight 0 = 1 := by simp [logLogWeight]
private lemma log_add_exp_ge_one (ℓ : ℕ) : 1 ≤ Real.log ((ℓ : ℝ) + Real.exp 1) := by
  simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
    (le_add_of_nonneg_left (Nat.cast_nonneg ℓ))
private lemma logLogWeight_pos (ℓ : ℕ) : 0 < logLogWeight ℓ := by
  have hlog := log_add_exp_ge_one ℓ; dsimp [logLogWeight]; positivity
private lemma logLogWeight_le_one (ℓ : ℕ) : logLogWeight ℓ ≤ 1 := by
  have hlog := log_add_exp_ge_one ℓ
  have h1 : ((ℓ : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) ℓ])
  have h2 : (Real.log ((ℓ : ℝ) + Real.exp 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlog
  dsimp [logLogWeight]
  exact (mul_le_mul h1 h2 (inv_nonneg.mpr (by linarith)) zero_le_one).trans_eq (one_mul 1)
private lemma logLogWeight_antitone : Antitone logLogWeight := by
  intro ℓ₁ ℓ₂ hℓ
  have hlog1 : 0 < Real.log ((ℓ₁ : ℝ) + Real.exp 1) := by linarith [log_add_exp_ge_one ℓ₁]
  have harg1 : (0 : ℝ) < (ℓ₁ : ℝ) + Real.exp 1 := by
    linarith [Real.exp_pos 1, Nat.cast_nonneg (α := ℝ) ℓ₁]
  have hcast : (ℓ₁ : ℝ) ≤ (ℓ₂ : ℝ) := Nat.cast_le.mpr hℓ; dsimp [logLogWeight]
  exact mul_le_mul (inv_anti₀ (by positivity) (by linarith))
    (inv_anti₀ hlog1 (Real.log_le_log harg1 (by linarith)))
    (inv_nonneg.mpr (by linarith [log_add_exp_ge_one ℓ₂])) (by positivity)
private lemma logLogWeight_sq (ℓ : ℕ) :
    logLogWeight ℓ ^ 2 =
      ((ℓ : ℝ) + 1) ^ (-2 : ℝ) * (Real.log ((ℓ : ℝ) + Real.exp 1)) ^ (-2 : ℝ) := by
  have hlog : 0 < Real.log ((ℓ : ℝ) + Real.exp 1) := by linarith [log_add_exp_ge_one ℓ]
  dsimp [logLogWeight]
  rw [mul_pow, inv_pow, inv_pow, Real.rpow_neg (by positivity), Real.rpow_neg hlog.le,
    show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
private lemma not_summable_logLogWeight : ¬ Summable logLogWeight := by
  rw [← summable_condensed_iff_of_nonneg (fun ℓ ↦ (logLogWeight_pos ℓ).le)
    (fun m n _ h ↦ logLogWeight_antitone h)]
  intro hsum; have hle : ∀ k : ℕ, (6 : ℝ)⁻¹ * (k : ℝ)⁻¹ ≤ (2 : ℝ) ^ k * logLogWeight (2 ^ k) := by
    intro k; rcases k with _ | k
    · simp only [Nat.cast_zero, inv_zero, mul_zero, pow_zero, one_mul]
      exact (logLogWeight_pos 1).le
    · have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ one_le_two
      have h1 : ((2 ^ (k + 1) : ℕ) : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ (k + 1) := by push_cast; linarith
      have h2 : Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by
        have hexp : ((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1 ≤ (2 : ℝ) ^ (k + 3) := by
          have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
          have hpow3 : (2 : ℝ) ^ (k + 3) = 4 * (2 : ℝ) ^ (k + 1) := by
            rw [show k + 3 = (k + 1) + 2 by ring, pow_add]; ring
          push_cast; linarith
        have hlog1 := Real.log_le_log (by positivity) hexp; rw [Real.log_pow] at hlog1
        exact hlog1.trans ((mul_le_of_le_one_right (by positivity) log_two_lt_one.le).trans
          (by push_cast; linarith))
      have hlog_pos : 0 < Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1) := by
        linarith [log_add_exp_ge_one (2 ^ (k + 1))]
      have hprod : (((2 ^ (k + 1) : ℕ) : ℝ) + 1) *
          Real.log (((2 ^ (k + 1) : ℕ) : ℝ) + Real.exp 1) ≤
          6 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) :=
        (mul_le_mul h1 h2 hlog_pos.le (by positivity)).trans_eq (by ring)
      have hmul := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity : (0 : ℝ) < _) hprod)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))
      dsimp [logLogWeight]; rw [← mul_inv (((2 ^ (k + 1) : ℕ) : ℝ) + 1)]; refine le_trans ?_ hmul
      have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp; exact le_rfl
  exact Real.not_summable_natCast_inv (by
    simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum).mul_left (6 : ℝ))
private lemma logLog_trunc_summable (M : ℕ) :
    Summable (fun ℓ ↦ if ℓ < M then logLogWeight ℓ else 0) :=
  summable_of_ne_finset_zero (s := Finset.range M) fun ℓ hℓ ↦ by
    simp [show ¬ ℓ < M by simpa [Finset.mem_range] using hℓ]
private lemma norm_dyadicLevelTerm_le_logLogTrunc {c : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ}
    {M : ℕ} (hM : ∀ ℓ ≥ M, ∀ k : Fin (2 ^ ℓ), c ℓ k = 0)
    (hc : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ logLogWeight ℓ ^ 2)
    (ℓ : ℕ) (x : unitHalfOpen) :
    ‖dyadicLevelTerm c ℓ x‖ ≤ if ℓ < M then logLogWeight ℓ else 0 := by
  split_ifs with hℓ
  · exact norm_dyadicLevelTerm_le_of_sum_sq_le (logLogWeight_pos ℓ).le (hc ℓ) x
  · simp [dyadicLevelTerm_apply, hM ℓ (Nat.le_of_not_lt hℓ)]
/-- Every function in `logLogDyadicClass` belongs to `L²(unitHalfOpenVolume)`. -/
theorem memLp_logLogDyadicClass :
    ∀ f ∈ logLogDyadicClass, MemLp f 2 unitHalfOpenVolume := by
  rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩
  exact memLp_dyadicSeriesFunc_of_bound (logLog_trunc_summable M)
    (norm_dyadicLevelTerm_le_logLogTrunc hM fun ℓ ↦ by simpa [logLogWeight_sq] using hc ℓ)
/-- The image of `logLogDyadicClass` inside `Lp ℂ 2 unitHalfOpenVolume`. -/
noncomputable def logLogDyadicClassL2 : Set (Lp ℂ 2 unitHalfOpenVolume) :=
  Set.range fun f : logLogDyadicClass ↦ (memLp_logLogDyadicClass f.1 f.2).toLp f.1
/-- `logLogDyadicClass` satisfies Assumption A with respect to Lebesgue probability measure on
`[0, 1)`. -/
theorem isAssumptionA_logLogDyadicClass :
    Function.IsAssumptionA unitHalfOpenVolume logLogDyadicClass := by
  refine Function.isAssumptionA_of_separable_supDist unitHalfOpenVolume ?_ ?_ ?_
  · rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩
    exact bddAbove_dyadicSeriesFunc_of_bound (logLog_trunc_summable M)
      (norm_dyadicLevelTerm_le_logLogTrunc hM fun ℓ ↦ by simpa [logLogWeight_sq] using hc ℓ)
  · exact fun f hf ↦ (memLp_logLogDyadicClass f hf).aestronglyMeasurable
  · let S₀ : Set (unitHalfOpen → ℂ) :=
      (Set.range fun p : FinRatCoeffs ↦ dyadicSeriesFunc (finRatCoeff p)) ∩ logLogDyadicClass
    refine ⟨S₀, Set.inter_subset_right, (Set.countable_range _).mono Set.inter_subset_left, ?_⟩
    rintro _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩ ε hε
    let a : ℕ → ℝ := fun ℓ ↦ if ℓ < M then logLogWeight ℓ else 0
    have ha_nn : ∀ ℓ, 0 ≤ a ℓ := fun ℓ ↦ by
      dsimp [a]; split_ifs <;> [exact (logLogWeight_pos ℓ).le; exact le_rfl]
    have hc_a : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ a ℓ ^ 2 := fun ℓ ↦ by
      dsimp [a]; split_ifs with hℓ
      · simpa [logLogWeight_sq] using hc ℓ
      · simp [hM ℓ (Nat.le_of_not_lt hℓ)]
    obtain ⟨p, hp_bound, hp_dist⟩ := exists_finRatCoeff_dist_lt ha_nn (logLog_trunc_summable M)
      hc_a hε
    have hp_mem : finRatCoeff p ∈ logLogCoeffSet := by
      refine ⟨⟨p.1, fun ℓ hℓ k ↦ by simp [Nat.not_lt_of_ge hℓ]⟩, fun ℓ ↦ ?_⟩
      have ha_le : a ℓ ≤ logLogWeight ℓ := by
        dsimp [a]; split_ifs <;> [exact le_rfl; exact (logLogWeight_pos ℓ).le]
      rw [← logLogWeight_sq]; exact (hp_bound ℓ).trans (pow_le_pow_left₀ (ha_nn ℓ) ha_le 2)
    refine ⟨dyadicSeriesFunc (finRatCoeff p), ⟨⟨p, rfl⟩, ⟨⟨finRatCoeff p, hp_mem⟩, rfl⟩⟩, hp_dist⟩
/-- Kolmogorov width upper bound for `Example \ref{ex2}`:
$d_n(F) \lesssim n^{-1/2} (\log n)^{-1} (\log \log n)^{-1}$. -/
theorem kolmogorovWidthE_logLogDyadicClass_le :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀, Metric.kolmogorovWidthE ℂ
        (Set.range fun f : logLogDyadicClass ↦ (memLp_logLogDyadicClass f.1 f.2).toLp f.1) n ≤
        ENNReal.ofReal (C * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log n) ^ (-1 : ℝ) * (Real.log (Real.log n)) ^ (-1 : ℝ)) := by
  let C : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
  have hC : 0 < C := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
  refine ⟨C, hC, 4, fun n hn ↦ ?_⟩
  let L : ℕ := Nat.log 2 n; have hrank : Module.rank ℂ (dyadicSubspace L) ≤ (n : Cardinal) := by
    rw [rank_dyadicSubspace]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  refine Metric.kolmogorovWidthE_le_of_forall_infEdist_le hrank ?_
  rintro _ ⟨⟨f, ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩⟩, rfl⟩
  have hc' : ∀ ℓ, ∑ k : Fin (2 ^ ℓ), ‖c ℓ k‖ ^ 2 ≤ logLogWeight ℓ ^ 2 := fun ℓ ↦ by
    simpa [logLogWeight_sq] using hc ℓ
  have hinf := infEDist_toLp_dyadicSubspace_le_of_antitone (fun ℓ ↦ (logLogWeight_pos ℓ).le)
    logLogWeight_antitone (logLog_trunc_summable M)
    (norm_dyadicLevelTerm_le_logLogTrunc hM hc') hc'
    (memLp_logLogDyadicClass _ ⟨⟨c, ⟨M, hM⟩, hc⟩, rfl⟩) L
  refine hinf.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 := inv_sqrt_two_pow_le_rpow_neg_half (by omega) (Nat.lt_pow_succ_log_self one_lt_two n)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < n)))
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  have hlog_lt1 := log_lt_natLog_add_one (by omega : 2 ≤ n)
  have hinv1 : ((L : ℝ) + 2)⁻¹ ≤ (Real.log (n : ℝ)) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]; exact inv_anti₀ (by linarith) (by linarith)
  have hinv2 : (Real.log ((L : ℝ) + 1 + Real.exp 1))⁻¹ ≤
      (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ hloglog_pos (Real.log_le_log (by linarith) (by linarith [Real.exp_pos 1]))
  have hlogL : 1 ≤ Real.log ((L : ℝ) + 1 + Real.exp 1) := by
    simpa using log_add_exp_ge_one (L + 1)
  have h2 : logLogWeight (L + 1) ≤
      (Real.log (n : ℝ)) ^ (-1 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ) := by
    dsimp [logLogWeight]; push_cast; rw [show (L : ℝ) + 1 + 1 = (L : ℝ) + 2 by ring]
    exact mul_le_mul hinv1 hinv2 (inv_nonneg.mpr (by linarith)) (Real.rpow_nonneg (by linarith) _)
  have h12 := mul_le_mul h1 h2 (logLogWeight_pos (L + 1)).le (by positivity)
  exact ((mul_le_mul_of_nonneg_left h12 hC.le).trans_eq' (by ring)).trans_eq (by ring)
private lemma summable_inv_nat_mul_log_sq_log :
    Summable fun n : ℕ ↦ ((n : ℝ) * Real.log n * (Real.log (Real.log n)) ^ 2)⁻¹ := by
  let f1 : ℕ → ℝ := fun n ↦ ((n : ℝ) * Real.log n * (Real.log (Real.log n)) ^ 2)⁻¹
  let f2 : ℕ → ℝ := fun k ↦ ((k : ℝ) * Real.log 2 * (Real.log ((k : ℝ) * Real.log 2)) ^ 2)⁻¹
  have hlog2_gt0 : 0 < Real.log 2 := by linarith [half_lt_log_two]
  have hlog2_pos : 0 ≤ Real.log 2 := hlog2_gt0.le
  have hlog64 : Real.exp 1 < Real.log (64 : ℝ) := by
    have hexp3 : Real.exp (3 : ℝ) < 64 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)).trans
        (by norm_num)
    have h3lt : (3 : ℝ) < Real.log (64 : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 3) hexp3
    exact Real.exp_one_lt_three.trans h3lt
  have hf2_step : ∀ m : ℕ, 2 ≤ m →
      (2 : ℝ) ^ m * f2 (2 ^ m) ≤ (16 / Real.log 2) * ((m : ℝ) ^ 2)⁻¹ := by
    intro m hm; have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm1 : (2 : ℝ) ^ (m - 1) ≤ (2 : ℝ) ^ m * Real.log 2 := by
      rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
      nlinarith [half_lt_log_two, pow_pos (zero_lt_two : (0 : ℝ) < 2) (m - 1)]
    have hlog_ge := Real.log_le_log (by positivity) hm1; rw [Real.log_pow] at hlog_ge
    have hm_cast : (m : ℝ) / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; linarith
    have harg : (m : ℝ) / 4 ≤ Real.log ((2 : ℝ) ^ m * Real.log 2) := by
      calc (m : ℝ) / 4 = ((m : ℝ) / 2) * (1 / 2) := by ring
        _ ≤ ((m - 1 : ℕ) : ℝ) * Real.log 2 :=
            mul_le_mul hm_cast half_lt_log_two.le (by positivity) (by positivity)
        _ ≤ Real.log ((2 : ℝ) ^ m * Real.log 2) := hlog_ge
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ) / 4) harg 2
    have hinv : (Real.log 2 * (Real.log ((2 : ℝ) ^ m * Real.log 2)) ^ 2)⁻¹ ≤
        (16 / Real.log 2) * ((m : ℝ) ^ 2)⁻¹ := by
      refine (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hsq hlog2_pos)).trans_eq ?_
      have hmne : (m : ℝ) ≠ 0 := hm0.ne'; have hl0 : Real.log 2 ≠ 0 := hlog2_gt0.ne'
      field_simp; norm_num
    dsimp [f2]; push_cast; have h2ne : (2 : ℝ) ^ m ≠ 0 := by positivity
    calc (2 : ℝ) ^ m * ((2 : ℝ) ^ m * Real.log 2 * (Real.log ((2 : ℝ) ^ m * Real.log 2)) ^ 2)⁻¹
        = (Real.log 2 * (Real.log ((2 : ℝ) ^ m * Real.log 2)) ^ 2)⁻¹ := by field_simp
      _ ≤ (16 / Real.log 2) * ((m : ℝ) ^ 2)⁻¹ := hinv
  have hsum_f2 : Summable f2 := by
    have h2 : Summable fun m : ℕ ↦ (2 : ℝ) ^ (m + 2) * f2 (2 ^ (m + 2)) :=
      Summable.of_nonneg_of_le (fun m ↦ by dsimp [f2]; positivity)
        (fun m ↦ hf2_step (m + 2) (by omega))
        (((Real.summable_nat_pow_inv.mpr one_lt_two).comp_injective
          (add_left_injective 2)).mul_left _)
    refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mp ((summable_nat_add_iff 2).mp h2)
    · exact Filter.eventually_atTop.mpr ⟨6, fun k _ ↦ by dsimp [f2]; positivity⟩
    · refine Filter.eventually_atTop.mpr ⟨6, fun k hk ↦ ?_⟩
      have harg_gt1 : 1 < (k : ℝ) * Real.log 2 := by
        have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [mul_le_mul hk6 half_lt_log_two.le (by norm_num) (by norm_num)]
      have hlog_pos : 0 < Real.log ((k : ℝ) * Real.log 2) := Real.log_pos harg_gt1
      have hlog_le : Real.log ((k : ℝ) * Real.log 2) ≤
          Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
        Real.log_le_log (by linarith)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hlog2_pos)
      dsimp [f2]; exact inv_anti₀ (by positivity) (mul_le_mul
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hlog2_pos)
        (pow_le_pow_left₀ hlog_pos.le hlog_le 2) (by positivity) (by positivity))
  have hsum_f1_6 : Summable fun k : ℕ ↦ (2 : ℝ) ^ (k + 6) * f1 (2 ^ (k + 6)) := by
    refine (hsum_f2.comp_injective (add_left_injective 6)).congr fun k ↦ ?_
    dsimp [f1, f2]; push_cast; rw [Real.log_pow]
    have h2ne : (2 : ℝ) ^ (k + 6) ≠ 0 := by positivity
    field_simp; push_cast; ring_nf
  refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).mp
    ((summable_nat_add_iff 6).mp hsum_f1_6)
  · exact Filter.eventually_atTop.mpr ⟨64, fun n _ ↦ by dsimp [f1]; positivity⟩
  · refine Filter.eventually_atTop.mpr ⟨64, fun n hn ↦ ?_⟩
    have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog_gt1 : 1 < Real.log (n : ℝ) :=
      (Real.exp_one_gt_two.trans' one_lt_two).trans
        (hlog64.trans_le (Real.log_le_log (by norm_num) hn64))
    have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast Nat.le_succ n)
    have hloglog_le := Real.log_le_log (by linarith) hlog_le
    exact inv_anti₀ (by positivity) (mul_le_mul (mul_le_mul (by exact_mod_cast Nat.le_succ n)
      hlog_le (by linarith) (by linarith)) (pow_le_pow_left₀ hloglog_pos.le hloglog_le 2)
      (by positivity) (by positivity))
private lemma logLog_width_sq_mul_log_le {n : ℕ} (hn : 64 ≤ n) {C d : ℝ} (hd0 : 0 ≤ d)
    (hd : d ≤ C * (n : ℝ) ^ (-(1 / 2 : ℝ)) *
      (Real.log (n : ℝ)) ^ (-1 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (-1 : ℝ)) :
    (d * Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2 ≤
      (2 * C ^ 2) * ((n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)⁻¹ := by
  have hexp4 : Real.exp 1 < (n : ℝ) :=
    Real.exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < n))
  have hlog_gt1 : 1 < Real.log (n : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp4
  have hloglog_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog_gt1
  have hlog_n2 : Real.log ((n : ℝ) + 2) ≤ 2 * Real.log (n : ℝ) := by
    have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsq : (n : ℝ) + 2 ≤ (n : ℝ) ^ (2 : ℕ) := by nlinarith
    simpa [Real.log_pow] using Real.log_le_log (by positivity) hsq
  have hlog_n2_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hd_sq : d ^ 2 ≤
      C ^ 2 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2)⁻¹ := by
    refine (pow_le_pow_left₀ hd0 hd 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, Real.rpow_neg_one, Real.rpow_neg_one,
      show ((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (n : ℝ)⁻¹ by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg n),
          show (-(1 / 2 : ℝ)) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one],
      inv_pow, inv_pow]; ring
  calc (d * Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2
      = d ^ 2 * Real.log ((n : ℝ) + 2) := by rw [mul_pow, Real.sq_sqrt hlog_n2_nn]
    _ ≤ (C ^ 2 * ((n : ℝ) * (Real.log (n : ℝ)) ^ 2 * (Real.log (Real.log (n : ℝ))) ^ 2)⁻¹) *
          (2 * Real.log (n : ℝ)) := mul_le_mul hd_sq hlog_n2 hlog_n2_nn (by positivity)
    _ = (2 * C ^ 2) * ((n : ℝ) * Real.log (n : ℝ) * (Real.log (Real.log (n : ℝ))) ^ 2)⁻¹ := by
        have hlne : Real.log (n : ℝ) ≠ 0 := by linarith
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hll0 : Real.log (Real.log (n : ℝ)) ≠ 0 := hloglog_pos.ne'
        field_simp
private lemma range_memLp_logLogDyadicClass_eq :
    (Set.range fun f : logLogDyadicClass ↦ (memLp_logLogDyadicClass f.1 f.2).toLp f.1) =
      logLogDyadicClassL2 := rfl
/-- Boundary integrability from `Example \ref{ex2}`:
$(d_n(F) \sqrt{\log(n + 2)}) \in \ell_2$. -/
theorem summable_kolmogorovWidthE_mul_sqrt_log_sq :
    Summable fun n : ℕ ↦ ((Metric.kolmogorovWidthE ℂ
        (Set.range fun f : logLogDyadicClass ↦
          (memLp_logLogDyadicClass f.1 f.2).toLp f.1) n).toReal *
        Real.sqrt (Real.log ((n : ℝ) + 2))) ^ 2 := by
  rw [range_memLp_logLogDyadicClass_eq]
  obtain ⟨C, hC, N₀, hN₀⟩ := kolmogorovWidthE_logLogDyadicClass_le
  let K₀ : ℕ := max N₀ 64; rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_)
    ((summable_inv_nat_mul_log_sq_log.comp_injective (add_left_injective K₀)).mul_left (2 * C ^ 2))
  have hm64 : 64 ≤ m + K₀ := le_trans (le_max_right _ _) (Nat.le_add_left K₀ m)
  have hlog_gt1 : 1 < Real.log ((m + K₀ : ℕ) : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
      (Real.exp_one_lt_three.trans (by exact_mod_cast (by omega : 3 < m + K₀)))
  have hll_nn : 0 ≤ Real.log (Real.log ((m + K₀ : ℕ) : ℝ)) := (Real.log_pos hlog_gt1).le
  have hrhs_nn : 0 ≤ C * ((m + K₀ : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
      (Real.log ((m + K₀ : ℕ) : ℝ)) ^ (-1 : ℝ) *
      (Real.log (Real.log ((m + K₀ : ℕ) : ℝ))) ^ (-1 : ℝ) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg hC.le ?_) ?_) ?_ <;> exact Real.rpow_nonneg (by
      positivity) _
  have hd_le := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hN₀ (m + K₀) (le_trans (le_max_left _ _) (Nat.le_add_left K₀ m)))).trans_eq
    (ENNReal.toReal_ofReal hrhs_nn)
  exact logLog_width_sq_mul_log_le hm64 ENNReal.toReal_nonneg hd_le
/-- Quadrature and vanishing-function lower bound for `Example \ref{ex2}`: for every `n : ℕ`,
every $\varepsilon > 0$, and any `n` sampling nodes, there exists $f \in F$ vanishing at every node
with $\left|\int_{[0, 1)} f \, dx\right| \ge 1 - \varepsilon$. -/
theorem exists_vanishing_logLogDyadicClass_le_norm_integral :
    ∀ (n : ℕ) {ε : ℝ} (_ : 0 < ε) (x : Fin n → unitHalfOpen),
      ∃ f ∈ logLogDyadicClass, (∀ i : Fin n, f (x i) = 0) ∧
        1 - ε ≤ ‖∫ t, f t ∂unitHalfOpenVolume‖ := by
  intro n ε hε x; rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · let c0 : (ℓ : ℕ) → Fin (2 ^ ℓ) → ℂ := fun ℓ _ ↦ if ℓ = 0 then (1 : ℂ) else 0
    have hc0_mem : c0 ∈ logLogCoeffSet :=
      ⟨⟨1, fun ℓ hℓ _ ↦ by simp [c0, show ℓ ≠ 0 by omega]⟩, fun ℓ ↦ by
        rcases ℓ with _ | ℓ
        · simp [c0]
        · rw [← logLogWeight_sq]
          simpa [c0] using sq_nonneg (logLogWeight (ℓ + 1))⟩
    have hfun : dyadicSeriesFunc c0 = fun _ ↦ (1 : ℂ) := funext fun t ↦ by
      rw [dyadicSeriesFunc_def, tsum_eq_sum (s := Finset.range 1) (fun ℓ hℓ ↦ by
        simp [dyadicLevelTerm_apply, c0, show ℓ ≠ 0 by simp at hℓ; omega])]
      simp [dyadicLevelTerm_apply, c0]
    refine ⟨dyadicSeriesFunc c0, ⟨⟨c0, hc0_mem⟩, rfl⟩, fun i ↦ Fin.elim0 i, ?_⟩
    rw [hfun, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, norm_one]
    linarith
  · let C₀ : ℝ := (1 - (Real.sqrt 2)⁻¹)⁻¹
    have hC₀ : 0 < C₀ := inv_pos.mpr (sub_pos.mpr inv_sqrt_two_lt_one)
    have htend_geom : Tendsto (fun L ↦ (Real.sqrt 2)⁻¹ ^ (L + 1) * C₀) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        inv_sqrt_two_lt_one).comp (tendsto_add_atTop_nat 1)).mul_const C₀
    obtain ⟨L, hL⟩ := Metric.tendsto_atTop.mp htend_geom ε hε
    have hC₀_tail : (Real.sqrt 2)⁻¹ ^ (L + 1) * C₀ ≤ ε := by
      have hdist := hL L le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
      exact hdist.le
    have htend_atTop :
        Tendsto (fun K ↦ ∑ j ∈ Finset.range K, logLogWeight (j + (L + 1))) atTop atTop := by
      rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg (fun j ↦ (logLogWeight_pos _).le)]
      exact fun hsum ↦ not_summable_logLogWeight ((summable_nat_add_iff (L + 1)).mp hsum)
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp htend_atTop (Real.sqrt (n : ℝ))
    let N : ℕ := L + 1 + K
    let v : ℕ → ℝ := fun ℓ ↦ if L + 1 ≤ ℓ ∧ ℓ < N then logLogWeight ℓ else 0
    have hv_nn : ∀ ℓ, 0 ≤ v ℓ := fun ℓ ↦ by
      dsimp [v]; split_ifs
      · exact (logLogWeight_pos ℓ).le
      · exact le_rfl
    have hv_le : ∀ ℓ, v ℓ ≤ logLogWeight ℓ := fun ℓ ↦ by
      dsimp [v]; split_ifs <;> [exact le_rfl; exact (logLogWeight_pos ℓ).le]
    set h : ℝ := ∑ ℓ ∈ Finset.Ico (L + 1) N,
      (Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * logLogWeight ℓ
    have hh_ge : 1 ≤ h := by
      have hterm_ge : ∀ ℓ ∈ Finset.Ico (L + 1) N, (Real.sqrt (n : ℝ))⁻¹ * logLogWeight ℓ ≤
            (Real.sqrt ((dyadicCoveredIndices x ℓ).card : ℝ))⁻¹ * logLogWeight ℓ := fun ℓ _ ↦
        mul_le_mul_of_nonneg_right (inv_anti₀
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (dyadicCoveredIndices_card_pos hn_pos x ℓ)))
          (Real.sqrt_le_sqrt (Nat.cast_le.mpr (dyadicCoveredIndices_card_le x ℓ))))
            (logLogWeight_pos ℓ).le
      have hsum_ico : ∑ ℓ ∈ Finset.Ico (L + 1) N, logLogWeight ℓ =
          ∑ j ∈ Finset.range K, logLogWeight (j + (L + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range, show N - (L + 1) = K by dsimp [N]; omega]
        exact Finset.sum_congr rfl fun j _ ↦ by ring_nf
      calc 1 = (Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) :=
            (inv_mul_cancel₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)).ne').symm
        _ ≤ (Real.sqrt (n : ℝ))⁻¹ * ∑ j ∈ Finset.range K, logLogWeight (j + (L + 1)) :=
            mul_le_mul_of_nonneg_left (hK K le_rfl) (by positivity)
        _ ≤ h := by rw [← hsum_ico, Finset.mul_sum]; exact Finset.sum_le_sum hterm_ge
    let w : ℕ → ℝ := fun ℓ ↦ h⁻¹ * v ℓ
    have hw_nn : ∀ ℓ, 0 ≤ w ℓ := fun ℓ ↦
      mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hh_ge)) (hv_nn ℓ)
    have hw_le : ∀ ℓ, w ℓ ≤ logLogWeight ℓ := fun ℓ ↦
      (mul_le_mul (inv_le_one_of_one_le₀ hh_ge) (hv_le ℓ) (hv_nn ℓ) zero_le_one).trans_eq
        (one_mul _)
    have hw_eq : ∀ ℓ ∈ Finset.Ico (L + 1) N, w ℓ = h⁻¹ * logLogWeight ℓ := fun ℓ hℓ ↦ by
      dsimp only [w, v]; rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_Ico.mp hℓ)).elim]
    have hw_out : ∀ ℓ ∉ Finset.Ico (L + 1) N, w ℓ = 0 := fun ℓ hℓ ↦ by
      dsimp only [w, v]
      rw [ite_eq_right_iff.mpr fun hmem ↦ (hℓ (Finset.mem_Ico.mpr hmem)).elim, mul_zero]
    let cL := dyadicCancelCoeff x w
    have hcL_out : ∀ ℓ ∉ Finset.Ico (L + 1) N, ∀ k : Fin (2 ^ ℓ), cL ℓ k = 0 := fun ℓ hℓ k ↦ by
      dsimp only [cL]; rw [dyadicCancelCoeff_apply, hw_out ℓ hℓ]; simp
    have hcL_zero : ∀ ℓ ≥ N, ∀ k : Fin (2 ^ ℓ), cL ℓ k = 0 := fun ℓ hℓ k ↦
      hcL_out ℓ (by rw [Finset.mem_Ico]; omega) k
    have hcL_mem : cL ∈ logLogCoeffSet := ⟨⟨N, hcL_zero⟩, fun ℓ ↦ by
      rw [sum_norm_dyadicCancelCoeff_sq hn_pos x w ℓ, ← logLogWeight_sq]
      exact pow_le_pow_left₀ (hw_nn ℓ) (hw_le ℓ) 2⟩
    have hcL_at : ∀ i : Fin n, dyadicSeriesFunc cL (x i) = (1 : ℂ) := fun i ↦ by
      rw [dyadicSeriesFunc_def, tsum_eq_sum fun ℓ hℓ ↦ by
        rw [dyadicLevelTerm_dyadicCancelCoeff_at x w ℓ i, hw_out ℓ hℓ, mul_zero]
        exact Complex.ofReal_zero]
      have hsum_ico : ∑ ℓ ∈ Finset.Ico (L + 1) N, dyadicLevelTerm cL ℓ (x i) =
          ((h⁻¹ * h : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
        rw [dyadicLevelTerm_dyadicCancelCoeff_at x w ℓ i, hw_eq ℓ hℓ]; push_cast; ring
      rw [hsum_ico, inv_mul_cancel₀ (by linarith), Complex.ofReal_one]
    have hcL_memLp : MemLp (dyadicSeriesFunc cL) 2 unitHalfOpenVolume :=
      memLp_logLogDyadicClass _ ⟨⟨cL, hcL_mem⟩, rfl⟩
    have hcL_int : ‖∫ t, dyadicSeriesFunc cL t ∂unitHalfOpenVolume‖ ≤ ε := by
      have hw0 : ∀ ℓ ≤ L, w ℓ = 0 := fun ℓ hℓ ↦ hw_out ℓ (by rw [Finset.mem_Ico]; omega)
      have hL2 := norm_integral_dyadicCancelCoeff_le hn_pos x (fun ℓ ↦ (logLogWeight_pos ℓ).le)
        logLogWeight_antitone (logLog_trunc_summable N) hw_nn hw_le
        (fun ℓ ↦ by
          by_cases hlt : ℓ < N
          · simpa [hlt] using hw_le ℓ
          · simp [hw_out ℓ (by rw [Finset.mem_Ico]; omega), hlt])
        hw0 hcL_memLp
      exact hL2.trans (((mul_le_mul_of_nonneg_left (logLogWeight_le_one (L + 1))
        (by positivity)).trans_eq (by ring)).trans hC₀_tail)
    let cF := dyadicComplementCoeff 1 cL
    have hcF_mem : cF ∈ logLogCoeffSet :=
      ⟨⟨max 1 N, fun ℓ hℓ k ↦ by
          simp [cF, show ℓ ≠ 0 by omega,
            hcL_out ℓ (by rw [Finset.mem_Ico]; omega) k]⟩, fun ℓ ↦ by
        rcases ℓ with _ | ℓ
        · simp [cF]
        · simpa [cF] using hcL_mem.2 (ℓ + 1)⟩
    have hfun : ∀ t : unitHalfOpen, dyadicSeriesFunc cF t = (1 : ℂ) - dyadicSeriesFunc cL t :=
      fun t ↦ dyadicSeriesFunc_dyadicComplementCoeff (h := 1) (c := cL)
        (fun k ↦ hcL_out 0 (by rw [Finset.mem_Ico]; omega) k) (logLog_trunc_summable N)
        (norm_dyadicLevelTerm_le_logLogTrunc hcL_zero fun ℓ ↦ by
          simpa [logLogWeight_sq] using hcL_mem.2 ℓ) t
    refine ⟨dyadicSeriesFunc cF, ⟨⟨cF, hcF_mem⟩, rfl⟩, fun i ↦ ?_, ?_⟩
    · rw [hfun (x i), hcL_at i, sub_self]
    · rw [show dyadicSeriesFunc cF = fun t ↦ ((1 : ℝ) : ℂ) - dyadicSeriesFunc cL t from
        funext hfun]
      linarith [sub_norm_integral_le_norm_integral zero_le_one hcL_memLp]
/-- Sampling number lower bound for `Example \ref{ex2}`:
$g_n(F) \ge 1$ for every $n \in \mathbb{N}$. -/
theorem one_le_samplingNumberE_logLogDyadicClass (n : ℕ) :
    1 ≤ MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume logLogDyadicClass n := by
  by_contra hlt; rw [not_le] at hlt; have hne_top := hlt.ne_top
  set s := (MeasureTheory.samplingNumberE ℂ unitHalfOpenVolume logLogDyadicClass n).toReal
  have hs_lt : s < 1 := (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mpr hlt
  let ε : ℝ := (1 - s) / 2; have hε : 0 < ε := by dsimp [ε]; linarith
  have hle := ofReal_le_samplingNumberE_of_vanishing memLp_logLogDyadicClass
    (exists_vanishing_logLogDyadicClass_le_norm_integral n hε)
  have hle_real := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
  dsimp [ε] at hle_real; linarith
end Example2
end Papers.arxiv_2204_12621
