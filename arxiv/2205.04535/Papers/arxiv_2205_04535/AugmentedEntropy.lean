module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramis Movassagh, Mario Szegedy, Guanyang
   Wang, "Repeated averages on graphs", arXiv:2205.04535, https://arxiv.org/abs/2205.04535, DOI:
   https://doi.org/10.1214/24-aap2050. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04535.CompleteGraphUpper
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.LeftRightNhds

/-!
# Repeated Averages: Augmented Entropy, Universal `Ω(n log n)` Lower Bound, and `K_n` Optimality

Formalization of Section 3.2.1 and Section 6.3 (`subsubsec: universallower`, `subsubsec:univproof`)
of Movassagh–Szegedy–Wang (`arXiv:2205.04535`), 100% under standard Lean axioms:

- `shannonEntropy`, `augmentedEntropy`, `IsProbVec`, `uniformVec`, `avgDeg` (`def:AugmentedEntropy`,
  `eqn: augmented entropy`).
- `shannonEntropy_avgStep_sub_le` (`lem:increase`): single-step entropy increase bound.
- `fannes_inequality` (`lemma:fa`) and `shannonEntropy_ge_of_l1Norm_sub_uniform` (`cor:logn`).
- `augmentedEntropy_ge_of_nonneg` (`lem:elem`), `avgExpect_augmentedEntropy_ge` and
  `avgExpect_augmentedEntropy_mixingTimeL1_ge` (`cor:exp`), `singleStep_shannonEntropy_sub_le`
  (`eq:eterm`), `singleStep_linear_sub_eq` (`eq:lterm`), `singleStep_augmentedEntropy_sub_le`
  (`eq:ee`, `eqn:estimate`), `avgExpect_augmentedEntropy_succ_sub_le` (`lem:jump`),
  `augmentedEntropy_lower_bound_of_lapMatrix_ineq` and `mixingTimeL1_ge_of_lapMatrix_ineq`
  (`thm:nlogn-gen`, `eq:thmeq`, `eq:thmeq2`).
- `exists_lapMatrix_mulVec_eq_deg_sub_avgDeg` (`eq:laplaciannew1`).
- `mixingTimeL1_universal_lower_bound` (`thm:genlb`): universal `Ω(n log n)` lower bound.
- `algebraicConnectivity_starGraph`, `gammaParam_starGraph`, `mixingTimeL1_starGraph_bounds`,
  `mixingTimeL1_starGraph_theta` (`cor:star`).
- `completeGraph_fastest_l1_eps_delta` and `completeGraph_fastest_l1_liminf` (`cor: fastest L1`).
-/

namespace Papers.arxiv_2205_04535

open scoped BigOperators Matrix ENNReal NNReal Topology InnerProductSpace

public section

variable {V : Type*}

/-! ### Entropy, augmented entropy, probability vectors, and average degree -/

/-- Discrete Shannon entropy `S(v) = ∑ᵢ (-vᵢ log vᵢ)` (`0 log 0 = 0`). -/
noncomputable def shannonEntropy [Fintype V] (v : V → ℝ) : ℝ :=
  ∑ i : V, Real.negMulLog (v i)

lemma shannonEntropy_def [Fintype V] (v : V → ℝ) :
    shannonEntropy v = ∑ i : V, Real.negMulLog (v i) := by rfl

/-- Augmented entropy `F(v) = S(v) + ∑ᵢ βᵢ vᵢ` (`def:AugmentedEntropy`). -/
noncomputable def augmentedEntropy [Fintype V] (β v : V → ℝ) : ℝ :=
  shannonEntropy v + ∑ i : V, β i * v i

lemma augmentedEntropy_def [Fintype V] (β v : V → ℝ) :
    augmentedEntropy β v = shannonEntropy v + ∑ i : V, β i * v i := by rfl

/-- Predicate that `v : V → ℝ` is a probability vector (`vᵢ ≥ 0` and `∑ᵢ vᵢ = 1`). -/
def IsProbVec [Fintype V] (v : V → ℝ) : Prop :=
  (∀ i, 0 ≤ v i) ∧ ∑ i : V, v i = 1

lemma isProbVec_def [Fintype V] (v : V → ℝ) :
    IsProbVec v ↔ (∀ i, 0 ≤ v i) ∧ ∑ i : V, v i = 1 := Iff.rfl

/-- Uniform probability vector `(1 / n, …, 1 / n)` on `V`. -/
noncomputable def uniformVec (V : Type*) [Fintype V] : V → ℝ :=
  fun _ ↦ (Fintype.card V : ℝ)⁻¹

lemma uniformVec_def (V : Type*) [Fintype V] :
    uniformVec V = fun _ ↦ (Fintype.card V : ℝ)⁻¹ := by rfl

/-- Average degree `d̄ = (1 / n) ∑ᵢ dᵢ` of a finite simple graph `G`. -/
noncomputable def avgDeg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ i : V, (G.degree i : ℝ)) / (Fintype.card V : ℝ)

lemma avgDeg_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDeg G = (∑ i : V, (G.degree i : ℝ)) / (Fintype.card V : ℝ) := by rfl

lemma avgDeg_eq_two_mul_card_edges_div [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDeg G = 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) := by
  rw [avgDeg_def, show (∑ i : V, (G.degree i : ℝ)) = 2 * (G.edgeFinset.card : ℝ) by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges]

lemma isProbVec_stdBasis [Fintype V] [DecidableEq V] (i : V) : IsProbVec (stdBasis i) :=
  ⟨fun k ↦ by by_cases h : k = i <;> simp [h], by simp [stdBasis_apply]⟩

lemma isProbVec_uniformVec (V : Type*) [Fintype V] [Nonempty V] : IsProbVec (uniformVec V) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨fun _ ↦ by rw [uniformVec_def]; positivity,
    by simp [uniformVec_def, Finset.sum_const, nsmul_eq_mul, hn]⟩

lemma isProbVec_avgStep [Fintype V] [DecidableEq V] (e : Sym2 V) {v : V → ℝ} (hv : IsProbVec v) :
    IsProbVec (avgStep e v) :=
  ⟨avgStep_nonneg e hv.1, (sum_avgStep e v).trans hv.2⟩

lemma isProbVec_avgWalk [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v₀ : V → ℝ} (hv : IsProbVec v₀) (t : ℕ) (ω : ℕ → G.edgeFinset) :
    IsProbVec (avgWalk G v₀ t ω) :=
  ⟨avgWalk_nonneg G hv.1 t ω, (sum_avgWalk G v₀ t ω).trans hv.2⟩

lemma vecMean_eq_uniformVec_of_isProbVec [Fintype V] {v : V → ℝ} (hv : IsProbVec v) :
    vecMean v = uniformVec V := by
  funext k; simp [vecMean_apply, uniformVec_def, hv.2]

lemma shannonEntropy_stdBasis [Fintype V] [DecidableEq V] (i : V) :
    shannonEntropy (stdBasis i) = 0 := by
  rw [shannonEntropy_def]
  exact Finset.sum_eq_zero fun j _ ↦ by by_cases h : j = i <;> simp [h]

lemma shannonEntropy_uniformVec (V : Type*) [Fintype V] [Nonempty V] :
    shannonEntropy (uniformVec V) = Real.log (Fintype.card V : ℝ) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [shannonEntropy_def]
  simp only [uniformVec_def, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hn]

/-- Canonical `PMF V` associated to a probability vector `v : V → ℝ`. -/
noncomputable def pmfOfProbVec [Fintype V] {v : V → ℝ} (hv : IsProbVec v) : PMF V :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (v i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hv.1 i), hv.2, ENNReal.ofReal_one])

lemma pmfOfProbVec_apply_toReal [Fintype V] {v : V → ℝ} (hv : IsProbVec v) (i : V) :
    (pmfOfProbVec hv i).toReal = v i := by
  rw [pmfOfProbVec, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hv.1 i)]

lemma pmfShannonEntropyReal_pmfOfProbVec [Fintype V] {v : V → ℝ} (hv : IsProbVec v) :
    InformationTheory.pmfShannonEntropyReal (pmfOfProbVec hv) = shannonEntropy v := by
  rw [InformationTheory.pmfShannonEntropyReal_def, shannonEntropy_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pmfOfProbVec_apply_toReal]

/-! ### Lemma `lem:increase`, Lemma `lemma:fa` (Fannes), and Corollary `cor:logn` -/

/-- Lemma `lem:increase`: averaging two distinct coordinates `vᵢ, vⱼ ≥ 0` increases the Shannon
entropy by at most `(log 2) (vᵢ + vⱼ)`. -/
theorem shannonEntropy_avgStep_sub_le [Fintype V] [DecidableEq V] {v : V → ℝ}
    (hv : ∀ k, 0 ≤ v k) {i j : V} (hij : i ≠ j) :
    shannonEntropy (avgStep s(i, j) v) - shannonEntropy v ≤ Real.log 2 * (v i + v j) := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
  have h1 : shannonEntropy (avgStep s(i, j) v) =
      Real.negMulLog (avgStep s(i, j) v i) + Real.negMulLog (avgStep s(i, j) v j) +
      ∑ k ∈ (Finset.univ.erase i).erase j, Real.negMulLog (avgStep s(i, j) v k) := by
    rw [shannonEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj, add_assoc]
  have h2 : shannonEntropy v = Real.negMulLog (v i) + Real.negMulLog (v j) +
      ∑ k ∈ (Finset.univ.erase i).erase j, Real.negMulLog (v k) := by
    rw [shannonEntropy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj, add_assoc]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, Real.negMulLog (avgStep s(i, j) v k) =
      ∑ k ∈ (Finset.univ.erase i).erase j, Real.negMulLog (v k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hk; rw [avgStep_mk_of_ne hk.2.1 hk.1 v]
  rw [h1, h2, hrest, avgStep_mk_left, avgStep_mk_right]
  have ha : 0 ≤ v i := hv i
  have hb : 0 ≤ v j := hv j
  rcases eq_or_lt_of_le (add_nonneg ha hb) with hab0 | hab_pos
  · have ha0 : v i = 0 := by linarith
    have hb0 : v j = 0 := by linarith
    simp [ha0, hb0]
  · have hlog_half : Real.log ((v i + v j) / 2) = Real.log (v i + v j) - Real.log 2 :=
      Real.log_div hab_pos.ne' (by norm_num)
    have hle_a : v i * (Real.log (v i) - Real.log (v i + v j)) ≤ 0 := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos ha_pos.le
          (sub_nonpos.mpr (Real.log_le_log ha_pos (by linarith)))
    have hle_b : v j * (Real.log (v j) - Real.log (v i + v j)) ≤ 0 := by
      rcases eq_or_lt_of_le hb with hb0 | hb_pos
      · rw [← hb0]; simp
      · exact mul_nonpos_of_nonneg_of_nonpos hb_pos.le
          (sub_nonpos.mpr (Real.log_le_log hb_pos (by linarith)))
    simp only [Real.negMulLog, hlog_half]; linarith

private lemma binEntropy_sub_mul_log_two_le (T : ℝ) (hT0 : 0 < T) (hT1 : T < 1) :
    Real.binEntropy T - T * Real.log 2 ≤ (Real.exp 1 * Real.log 2)⁻¹ := by
  have h1mT : 0 < 1 - T := sub_pos.mpr hT1
  have hlog32_le : Real.log (3 / 2) ≤ (Real.exp 1 * Real.log 2)⁻¹ := by
    have h1 : Real.log (3 / 2) ≤ 1 / 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have h2 : Real.exp 1 * Real.log 2 < 2 := by
      nlinarith [Real.exp_one_lt_d9, Real.log_two_lt_d9, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    have hpos : 0 < Real.exp 1 * Real.log 2 := mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num))
    exact h1.trans (by rw [one_div, inv_le_inv₀ (by norm_num) hpos]; exact h2.le)
  have hkl : Real.binEntropy T - T * Real.log 2 ≤ Real.log (3 / 2) := by
    have hmul_a := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < (3 * T)⁻¹ by positivity)) hT0.le
    have hmul_b := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < 2 / (3 * (1 - T)) by positivity)) h1mT.le
    have hlog_a : Real.log (3 * T)⁻¹ = -Real.log 3 - Real.log T := by
      rw [Real.log_inv, Real.log_mul (by norm_num) hT0.ne']; ring
    have hlog_b : Real.log (2 / (3 * (1 - T))) = Real.log 2 - Real.log 3 - Real.log (1 - T) := by
      rw [Real.log_div (by norm_num) (by positivity), Real.log_mul (by norm_num) h1mT.ne']; ring
    rw [hlog_a, show T * ((3 * T)⁻¹ - 1) = 1 / 3 - T by field_simp [hT0.ne']] at hmul_a
    rw [hlog_b, show (1 - T) * (2 / (3 * (1 - T)) - 1) = 2 / 3 - (1 - T) by
      field_simp [h1mT.ne']] at hmul_b
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog,
      Real.log_div (by norm_num) (by norm_num)]
    linarith
  exact hkl.trans hlog32_le

private lemma shannonEntropy_nonneg_of_isProbVec [Fintype V] {v : V → ℝ} (hv : IsProbVec v) :
    0 ≤ shannonEntropy v := by
  rw [← pmfShannonEntropyReal_pmfOfProbVec hv]
  exact InformationTheory.pmfShannonEntropyReal_nonneg _

private lemma shannonEntropy_le_log_card_of_isProbVec [Fintype V] {v : V → ℝ} (hv : IsProbVec v) :
    shannonEntropy v ≤ Real.log (Fintype.card V : ℝ) := by
  rw [← pmfShannonEntropyReal_pmfOfProbVec hv]
  exact InformationTheory.pmfShannonEntropyReal_le_log_card _

private lemma pmfOfProbVec_eq_mix [Fintype V] {v r p : V → ℝ}
    (hv : IsProbVec v) (hr : IsProbVec r) (hp : IsProbVec p) {a b : ℝ≥0} (hab : a + b = 1)
    (hcomb : ∀ i, v i = (a : ℝ) * r i + (b : ℝ) * p i) :
    pmfOfProbVec hv = (pmfOfProbVec hr).mix hab (pmfOfProbVec hp) := by
  ext i
  rw [PMF.mix_apply, pmfOfProbVec, pmfOfProbVec, pmfOfProbVec,
    PMF.ofFintype_apply, PMF.ofFintype_apply, PMF.ofFintype_apply,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg a), ← ENNReal.ofReal_mul (NNReal.coe_nonneg b),
    ← ENNReal.ofReal_add (mul_nonneg (NNReal.coe_nonneg a) (hr.1 i))
      (mul_nonneg (NNReal.coe_nonneg b) (hp.1 i)), hcomb i]

/-- Lemma `lemma:fa` (Fannes inequality): for any two probability distributions `v, w` on a finite
nonempty vertex set `V` of size `n`, `|S(v) - S(w)| ≤ ‖v - w‖₁ log n + 1 / (e log 2)`. -/
theorem fannes_inequality [Fintype V] [Nonempty V] {v w : V → ℝ}
    (hv : IsProbVec v) (hw : IsProbVec w) :
    |shannonEntropy v - shannonEntropy w| ≤
      l1Norm (v - w) * Real.log (Fintype.card V : ℝ) + (Real.exp 1 * Real.log 2)⁻¹ := by
  have hconst_pos : 0 < (Real.exp 1 * Real.log 2)⁻¹ :=
    inv_pos.mpr (mul_pos (Real.exp_pos 1) (Real.log_pos (by norm_num)))
  have hlogn_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  by_cases hcard1 : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    have hvw : v = w := funext fun i ↦ by
      have hsum : ∀ f : V → ℝ, f i = ∑ j : V, f j := fun f ↦
        (Finset.sum_eq_single i (fun j _ hji ↦ absurd (Subsingleton.elim j i) hji)
          (fun h ↦ absurd (Finset.mem_univ i) h)).symm
      rw [hsum v, hsum w, hv.2, hw.2]
    rw [hvw, sub_self, abs_zero]
    exact add_nonneg (mul_nonneg (l1Norm_nonneg _) hlogn_nn) hconst_pos.le
  · have hcard2 : 2 ≤ Fintype.card V := by have := Fintype.card_pos (α := V); omega
    have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hcard2)
    set T : ℝ := (1 / 2 : ℝ) * l1Norm (v - w)
    have hT_nn : 0 ≤ T := by dsimp only [T]; exact mul_nonneg (by norm_num) (l1Norm_nonneg _)
    have hsum_pos_neg :
        (∑ i : V, max (v i - w i) 0) = T ∧ (∑ i : V, max (w i - v i) 0) = T ∧
        (∑ i : V, min (v i) (w i)) = 1 - T := by
      have hdiff : ∀ i : V, max (v i - w i) 0 - max (w i - v i) 0 = v i - w i := fun i ↦ by
        rcases le_total (v i) (w i) with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      have hadd : ∀ i : V, max (v i - w i) 0 + max (w i - v i) 0 = |v i - w i| := fun i ↦ by
        rcases le_total (v i) (w i) with h | h
        · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
          ring
        · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
          ring
      have hmin : ∀ i : V, min (v i) (w i) + max (v i - w i) 0 = v i := fun i ↦ by
        rcases le_total (v i) (w i) with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      have hs1 : (∑ i : V, max (v i - w i) 0) - (∑ i : V, max (w i - v i) 0) = 0 := by
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ hdiff i,
          Finset.sum_sub_distrib, hv.2, hw.2, sub_self]
      have hs2 : (∑ i : V, max (v i - w i) 0) + (∑ i : V, max (w i - v i) 0) = 2 * T := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hadd i,
          show (∑ i : V, |v i - w i|) = l1Norm (v - w) from (l1Norm_def (v - w)).symm]
        dsimp only [T]; ring
      have hs3 : (∑ i : V, min (v i) (w i)) + (∑ i : V, max (v i - w i) 0) = 1 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hmin i, hv.2]
      exact ⟨by linarith, by linarith, by linarith⟩
    have hT_le1 : T ≤ 1 := by
      linarith [hsum_pos_neg.2.2,
        Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ le_min (hv.1 i) (hw.1 i)]
    rcases eq_or_lt_of_le hT_nn with hT0 | hT_pos
    · have hl10 : l1Norm (v - w) = 0 := by dsimp only [T] at hT0; linarith
      have hvw : v = w := funext fun i ↦ sub_eq_zero.mp <| abs_eq_zero.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ abs_nonneg ((v - w) j))).mp
          (by rwa [← l1Norm_def]) i (Finset.mem_univ i)
      rw [hvw, sub_self, abs_zero]
      exact add_nonneg (mul_nonneg (l1Norm_nonneg _) hlogn_nn) hconst_pos.le
    rcases eq_or_lt_of_le hT_le1 with hT1 | hT_lt1
    · have hl12 : l1Norm (v - w) = 2 := by dsimp only [T] at hT1; linarith
      rw [hl12, abs_le]
      constructor <;> linarith [shannonEntropy_nonneg_of_isProbVec hv,
        shannonEntropy_nonneg_of_isProbVec hw, shannonEntropy_le_log_card_of_isProbVec hv,
        shannonEntropy_le_log_card_of_isProbVec hw]
    · have h1mT_pos : 0 < 1 - T := sub_pos.mpr hT_lt1
      let r : V → ℝ := fun i ↦ min (v i) (w i) / (1 - T)
      let p : V → ℝ := fun i ↦ max (v i - w i) 0 / T
      let q : V → ℝ := fun i ↦ max (w i - v i) 0 / T
      have hr : IsProbVec r := ⟨fun i ↦ div_nonneg (le_min (hv.1 i) (hw.1 i)) h1mT_pos.le,
        by simp only [r, ← Finset.sum_div, hsum_pos_neg.2.2, div_self h1mT_pos.ne']⟩
      have hp : IsProbVec p := ⟨fun i ↦ div_nonneg (le_max_right _ _) hT_pos.le,
        by simp only [p, ← Finset.sum_div, hsum_pos_neg.1, div_self hT_pos.ne']⟩
      have hq : IsProbVec q := ⟨fun i ↦ div_nonneg (le_max_right _ _) hT_pos.le,
        by simp only [q, ← Finset.sum_div, hsum_pos_neg.2.1, div_self hT_pos.ne']⟩
      let a : ℝ≥0 := ⟨1 - T, h1mT_pos.le⟩
      let b : ℝ≥0 := ⟨T, hT_pos.le⟩
      have hab : a + b = 1 := by ext; change (1 - T) + T = 1; ring
      have hv_mix : pmfOfProbVec hv = (pmfOfProbVec hr).mix hab (pmfOfProbVec hp) :=
        pmfOfProbVec_eq_mix hv hr hp hab fun i ↦ by
          change v i = (1 - T) * (min (v i) (w i) / (1 - T)) + T * (max (v i - w i) 0 / T)
          rw [mul_div_cancel₀ _ h1mT_pos.ne', mul_div_cancel₀ _ hT_pos.ne']
          rcases le_total (v i) (w i) with h | h
          · rw [min_eq_left h, max_eq_right (by linarith)]; ring
          · rw [min_eq_right h, max_eq_left (by linarith)]; ring
      have hw_mix : pmfOfProbVec hw = (pmfOfProbVec hr).mix hab (pmfOfProbVec hq) :=
        pmfOfProbVec_eq_mix hw hr hq hab fun i ↦ by
          change w i = (1 - T) * (min (v i) (w i) / (1 - T)) + T * (max (w i - v i) 0 / T)
          rw [mul_div_cancel₀ _ h1mT_pos.ne', mul_div_cancel₀ _ hT_pos.ne']
          rcases le_total (v i) (w i) with h | h
          · rw [min_eq_left h, max_eq_left (by linarith)]; ring
          · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      have hv_lb := InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hab
        (pmfOfProbVec hr) (pmfOfProbVec hp)
      have hv_ub := InformationTheory.pmfShannonEntropyReal_mix_le_add_binEntropy hab
        (pmfOfProbVec hr) (pmfOfProbVec hp)
      have hw_lb := InformationTheory.add_mul_pmfShannonEntropyReal_le_mix hab
        (pmfOfProbVec hr) (pmfOfProbVec hq)
      have hw_ub := InformationTheory.pmfShannonEntropyReal_mix_le_add_binEntropy hab
        (pmfOfProbVec hr) (pmfOfProbVec hq)
      rw [← hv_mix, pmfShannonEntropyReal_pmfOfProbVec, pmfShannonEntropyReal_pmfOfProbVec,
        pmfShannonEntropyReal_pmfOfProbVec] at hv_lb hv_ub
      rw [← hw_mix, pmfShannonEntropyReal_pmfOfProbVec, pmfShannonEntropyReal_pmfOfProbVec,
        pmfShannonEntropyReal_pmfOfProbVec] at hw_lb hw_ub
      have hbin_eq : Real.binEntropy (a : ℝ) = Real.binEntropy T := Real.binEntropy_one_sub T
      rw [hbin_eq] at hv_ub hw_ub
      have hbin_bd := binEntropy_sub_mul_log_two_le T hT_pos hT_lt1
      have hT_log : T * Real.log 2 ≤ T * Real.log (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2_le hT_pos.le
      have hTp : (b : ℝ) * shannonEntropy p ≤ T * Real.log (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card_of_isProbVec hp) hT_pos.le
      have hTq : (b : ℝ) * shannonEntropy q ≤ T * Real.log (Fintype.card V : ℝ) :=
        mul_le_mul_of_nonneg_left (shannonEntropy_le_log_card_of_isProbVec hq) hT_pos.le
      have hTp0 : 0 ≤ (b : ℝ) * shannonEntropy p :=
        mul_nonneg hT_pos.le (shannonEntropy_nonneg_of_isProbVec hp)
      have hTq0 : 0 ≤ (b : ℝ) * shannonEntropy q :=
        mul_nonneg hT_pos.le (shannonEntropy_nonneg_of_isProbVec hq)
      rw [show l1Norm (v - w) = 2 * T by dsimp only [T]; ring, abs_le]
      constructor <;> linarith

/-- Corollary `cor:logn`: for any probability vector `v` on finite nonempty `V`,
`S(v) ≥ log n - ‖v - (1/n) 1‖₁ log n - 1 / (e log 2)`. -/
theorem shannonEntropy_ge_of_l1Norm_sub_uniform [Fintype V] [Nonempty V] {v : V → ℝ}
    (hv : IsProbVec v) :
    Real.log (Fintype.card V : ℝ) - l1Norm (v - uniformVec V) * Real.log (Fintype.card V : ℝ) -
        (Real.exp 1 * Real.log 2)⁻¹ ≤ shannonEntropy v := by
  have hfa := fannes_inequality hv (isProbVec_uniformVec V)
  rw [shannonEntropy_uniformVec, abs_le] at hfa; linarith

/-! ### Lemmas `lem:elem`, `cor:exp`, `lem:jump`, and Theorem `thm:nlogn-gen` -/

/-- Lemma `lem:elem`: if `β ≥ 0` and `v` is a probability vector, then
`F(v) ≥ log n - ‖v - (1/n) 1‖₁ log n - 1 / (e log 2)`. -/
theorem augmentedEntropy_ge_of_nonneg [Fintype V] [Nonempty V] {β v : V → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hv : IsProbVec v) :
    Real.log (Fintype.card V : ℝ) - l1Norm (v - uniformVec V) * Real.log (Fintype.card V : ℝ) -
        (Real.exp 1 * Real.log 2)⁻¹ ≤ augmentedEntropy β v := by
  rw [augmentedEntropy_def]
  linarith [shannonEntropy_ge_of_l1Norm_sub_uniform hv,
    Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ mul_nonneg (hβ i) (hv.1 i)]

/-- Corollary `cor:exp` (general time `t` form): for `β ≥ 0` and `IsProbVec v₀`,
`𝔼[F(v(t))] ≥ log n - 𝔼[‖v(t) - v̄‖₁] log n - 1 / (e log 2)`. -/
theorem avgExpect_augmentedEntropy_ge [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {β v₀ : V → ℝ} (hβ : ∀ i, 0 ≤ β i) (hv₀ : IsProbVec v₀) (t : ℕ) :
    Real.log (Fintype.card V : ℝ) -
        avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) *
          Real.log (Fintype.card V : ℝ) - (Real.exp 1 * Real.log 2)⁻¹ ≤
      avgExpect G hE (fun ω ↦ augmentedEntropy β (avgWalk G v₀ t ω)) := by
  have hmean : vecMean v₀ = uniformVec V := vecMean_eq_uniformVec_of_isProbVec hv₀
  have hpt : avgExpect G hE (fun ω ↦
      Real.log (Fintype.card V : ℝ) - l1Norm (avgWalk G v₀ t ω - vecMean v₀) *
        Real.log (Fintype.card V : ℝ) - (Real.exp 1 * Real.log 2)⁻¹) ≤
      avgExpect G hE (fun ω ↦ augmentedEntropy β (avgWalk G v₀ t ω)) := by
    rw [avgExpect_state_eq_finset_avg G hE v₀ t
        (fun u ↦ Real.log (Fintype.card V : ℝ) - l1Norm (u - vecMean v₀) *
          Real.log (Fintype.card V : ℝ) - (Real.exp 1 * Real.log 2)⁻¹),
      avgExpect_state_eq_finset_avg]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
    let ω : ℕ → G.edgeFinset :=
      fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
    have hσ : avgWalkFin G v₀ σ = avgWalk G v₀ t ω := by
      rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
    rw [hσ, hmean]; exact augmentedEntropy_ge_of_nonneg hβ (isProbVec_avgWalk G hv₀ t ω)
  rw [avgExpect_state_sub G hE v₀ t
      (fun u ↦ Real.log (Fintype.card V : ℝ) - l1Norm (u - vecMean v₀) *
        Real.log (Fintype.card V : ℝ)) (fun _ ↦ (Real.exp 1 * Real.log 2)⁻¹),
    avgExpect_state_sub G hE v₀ t (fun _ ↦ Real.log (Fintype.card V : ℝ))
      (fun u ↦ l1Norm (u - vecMean v₀) * Real.log (Fintype.card V : ℝ)),
    avgExpect_const, avgExpect_const,
    show avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀) *
        Real.log (Fintype.card V : ℝ)) =
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ t ω - vecMean v₀)) *
        Real.log (Fintype.card V : ℝ) by
      simpa [mul_comm] using avgExpect_state_smul G hE v₀ t (Real.log (Fintype.card V : ℝ))
        (fun u ↦ l1Norm (u - vecMean v₀))] at hpt
  exact hpt

private lemma mixingTimeL1_mem_of_connected [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∀ v₀ : V → ℝ, l1Norm v₀ = 1 →
      avgExpect G hE (fun ω ↦ l1Norm (avgWalk G v₀ (mixingTimeL1 G hE ε) ω - vecMean v₀)) ≤ ε := by
  let S : Set ℕ := {t : ℕ | ∀ u₀ : V → ℝ, l1Norm u₀ = 1 →
    avgExpect G hE (fun ω ↦ l1Norm (avgWalk G u₀ t ω - vecMean u₀)) ≤ ε}
  let T : ℕ := ⌈4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹)⌉₊
  have hS_ne : S.Nonempty := by
    refine ⟨T, fun u₀ hu₀ ↦ ?_⟩
    have hg : 0 < gammaParam G := gammaParam_pos hconn
    have hrate0 : 0 ≤ 1 - (2 * gammaParam G)⁻¹ := by
      linarith [inv_le_one_of_one_le₀ (one_le_two_mul_gammaParam hconn)]
    have hexp : (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) ≤
        Real.exp (-(T : ℝ) / (4 * gammaParam G)) := by
      have h1 : 1 - (2 * gammaParam G)⁻¹ ≤ Real.exp (-(2 * gammaParam G)⁻¹) := by
        linarith [Real.add_one_le_exp (-(2 * gammaParam G)⁻¹)]
      calc (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2)
          ≤ (Real.exp (-(2 * gammaParam G)⁻¹)) ^ ((T : ℝ) / 2) :=
            Real.rpow_le_rpow hrate0 h1 (by positivity)
        _ = Real.exp (-(2 * gammaParam G)⁻¹ * ((T : ℝ) / 2)) := (Real.exp_mul _ _).symm
        _ = Real.exp (-(T : ℝ) / (4 * gammaParam G)) := by congr 1; field_simp [hg.ne']; ring
    have hsqrt_pos : 0 < Real.sqrt (Fintype.card V : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hexp_le : Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ) ≤
        ε := by
      have hT_ge : 4 * gammaParam G * Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) ≤ (T : ℝ) :=
        Nat.le_ceil _
      have harg : -(T : ℝ) / (4 * gammaParam G) ≤
          Real.log (ε / Real.sqrt (Fintype.card V : ℝ)) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * gammaParam G)]
        have hlinv : Real.log (Real.sqrt (Fintype.card V : ℝ) * ε⁻¹) =
            -Real.log (ε / Real.sqrt (Fintype.card V : ℝ)) := by
          rw [← Real.log_inv]; congr 1; field_simp [hε.ne', hsqrt_pos.ne']
        nlinarith
      calc Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ)
          ≤ Real.exp (Real.log (ε / Real.sqrt (Fintype.card V : ℝ))) *
              Real.sqrt (Fintype.card V : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) hsqrt_pos.le
        _ = ε := by rw [Real.exp_log (div_pos hε hsqrt_pos)]; field_simp [hsqrt_pos.ne']
    have hv_le : l2Norm (u₀ - vecMean u₀) ≤ 1 :=
      (l2Norm_sub_vecMean_le u₀).trans (by rw [← hu₀]; exact l2Norm_le_l1Norm u₀)
    have hv_nn : 0 ≤ l2Norm (u₀ - vecMean u₀) := l2Norm_nonneg _
    calc avgExpect G hE (fun ω ↦ l1Norm (avgWalk G u₀ T ω - vecMean u₀))
        ≤ (1 - (2 * gammaParam G)⁻¹) ^ ((T : ℝ) / 2) * Real.sqrt (Fintype.card V : ℝ) *
            l2Norm (u₀ - vecMean u₀) := l21_convergence_upper hconn hE u₀ T
      _ ≤ Real.exp (-(T : ℝ) / (4 * gammaParam G)) * Real.sqrt (Fintype.card V : ℝ) * 1 := by
          gcongr
      _ ≤ ε := by linarith
  have hsInf : mixingTimeL1 G hE ε ∈ S := by rw [mixingTimeL1_def]; exact Nat.sInf_mem hS_ne
  exact hsInf

/-- Corollary `cor:exp` (at `t = t_{ε, 1}`): for a connected graph `G`, `ε > 0`, `β ≥ 0`, and
probability initialization `v₀`, `𝔼[F(v(t_{ε, 1}))] ≥ (1 - ε) log n - 1 / (e log 2)`. -/
theorem avgExpect_augmentedEntropy_mixingTimeL1_ge [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {β v₀ : V → ℝ} (hβ : ∀ i, 0 ≤ β i) (hv₀ : IsProbVec v₀)
    {ε : ℝ} (hε : 0 < ε) :
    (1 - ε) * Real.log (Fintype.card V : ℝ) - (Real.exp 1 * Real.log 2)⁻¹ ≤
      avgExpect G hE (fun ω ↦ augmentedEntropy β (avgWalk G v₀ (mixingTimeL1 G hE ε) ω)) := by
  have hv₀_l1 : l1Norm v₀ = 1 := by
    rw [l1Norm_def, ← hv₀.2]; exact Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hv₀.1 i)
  have hmem := mixingTimeL1_mem_of_connected hconn hE hε v₀ hv₀_l1
  have hlogn_nn : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)
  linarith [avgExpect_augmentedEntropy_ge G hE hβ hv₀ (mixingTimeL1 G hE ε),
    mul_le_mul_of_nonneg_right hmem hlogn_nn]

/-- Equation `eq:eterm`: single-step expected Shannon entropy increase is bounded by
`(log 2 / |E|) ∑ᵢ dᵢ vᵢ`. -/
theorem singleStep_shannonEntropy_sub_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, shannonEntropy (avgStep e.1 v) -
        shannonEntropy v ≤
      Real.log 2 * (∑ i : V, (G.degree i : ℝ) * v i) / (G.edgeFinset.card : ℝ) := by
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  let F : V → V → ℝ := fun a b ↦ v a + v b
  have hsymm : ∀ a b, F a b = F b a := fun a b ↦ add_comm _ _
  have hstep : ∑ e ∈ G.edgeFinset, (shannonEntropy (avgStep e v) - shannonEntropy v) ≤
      Real.log 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hsymm⟩ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeSet] at he
      exact shannonEntropy_avgStep_sub_le hv (G.ne_of_adj he)
  have hsumF : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨F, hsymm⟩ e = ∑ i : V, (G.degree i : ℝ) * v i := by
    have h2 := two_mul_sum_edgeFinset_sym2Lift G F hsymm
    have hrow1 : (∑ i : V, ∑ j : V, if G.Adj i j then v i else 0) =
        ∑ i : V, (G.degree i : ℝ) * v i := Finset.sum_congr rfl fun i _ ↦ by
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j : V ↦ G.Adj i j) =
        G.neighborFinset i by ext j; simp [SimpleGraph.mem_neighborFinset],
        Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]
    have hrow2 : (∑ i : V, ∑ j : V, if G.Adj i j then v j else 0) =
        ∑ i : V, (G.degree i : ℝ) * v i := by
      rw [Finset.sum_comm]
      have hsym : ∀ j : V, (∑ i : V, if G.Adj i j then v j else 0) =
          ∑ i : V, if G.Adj j i then v j else 0 := fun j ↦
        Finset.sum_congr rfl fun i _ ↦ by simp [SimpleGraph.adj_comm]
      simp_rw [hsym]; exact hrow1
    have hsplit : (∑ i : V, ∑ j : V, if G.Adj i j then F i j else 0) =
        (∑ i : V, ∑ j : V, if G.Adj i j then v i else 0) +
        (∑ i : V, ∑ j : V, if G.Adj i j then v j else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [F]
    rw [hsplit, hrow1, hrow2] at h2; linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_coe_sort G.edgeFinset (fun e ↦ shannonEntropy (avgStep e v)), hsumF] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr hEpos.le)
  have hlhs : (G.edgeFinset.card : ℝ)⁻¹ *
      ((∑ e : G.edgeFinset, shannonEntropy (avgStep e.1 v)) -
        (G.edgeFinset.card : ℝ) * shannonEntropy v) =
      (G.edgeFinset.card : ℝ)⁻¹ * (∑ e : G.edgeFinset, shannonEntropy (avgStep e.1 v)) -
        shannonEntropy v := by field_simp [hEpos.ne']
  rw [hlhs] at hmul
  simpa [div_eq_inv_mul, mul_assoc] using hmul

/-- Equation `eq:lterm`: exact one-step expected change of the linear term `∑ᵢ βᵢ vᵢ` is
`-((L β)ᵀ v) / (2 |E|)`. -/
theorem singleStep_linear_sub_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty) (β v : V → ℝ) :
    (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, (∑ i : V, β i * avgStep e.1 v i) -
        ∑ i : V, β i * v i =
      -(∑ i : V, (G.lapMatrix ℝ *ᵥ β) i * v i) / (2 * (G.edgeFinset.card : ℝ)) := by
  have hswap : (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, (∑ i : V, β i * avgStep e.1 v i) =
      ∑ i : V, β i * (avgMatrix G *ᵥ v) i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, ← singleStep_expect G hE v i]; ring
  rw [hswap, ← Finset.sum_sub_distrib]
  have hterm : ∀ i : V, β i * (avgMatrix G *ᵥ v) i - β i * v i =
      -(2 * (G.edgeFinset.card : ℝ))⁻¹ * (β i * (G.lapMatrix ℝ *ᵥ v) i) := fun i ↦ by
    rw [avgMatrix_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsym : (∑ i : V, β i * (G.lapMatrix ℝ *ᵥ v) i) =
      ∑ i : V, (G.lapMatrix ℝ *ᵥ β) i * v i := by
    change β ⬝ᵥ (G.lapMatrix ℝ *ᵥ v) = (G.lapMatrix ℝ *ᵥ β) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, show β ᵥ* G.lapMatrix ℝ = G.lapMatrix ℝ *ᵥ β by
      rw [← Matrix.mulVec_transpose, (G.isSymm_lapMatrix (R := ℝ)).eq]]
  rw [hsym]; ring

/-- Equations `eq:ee` & `eqn:estimate`: under the Laplacian inequality `eq:thmeq`, one-step
conditional expected growth of the augmented entropy `F(v)` is at most `2 C / n`. -/
theorem singleStep_augmentedEntropy_sub_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {β : V → ℝ} {C : ℝ}
    (hβ : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + C * avgDeg G / Real.log 2)
    {v : V → ℝ} (hv : IsProbVec v) :
    (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, augmentedEntropy β (avgStep e.1 v) -
        augmentedEntropy β v ≤ 2 * C / (Fintype.card V : ℝ) := by
  have hEpos : (0 : ℝ) < (G.edgeFinset.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsplit : (G.edgeFinset.card : ℝ)⁻¹ *
        ∑ e : G.edgeFinset, augmentedEntropy β (avgStep e.1 v) - augmentedEntropy β v =
      ((G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, shannonEntropy (avgStep e.1 v) -
        shannonEntropy v) +
      ((G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, (∑ i : V, β i * avgStep e.1 v i) -
        ∑ i : V, β i * v i) := by
    simp only [augmentedEntropy_def, Finset.sum_add_distrib, mul_add]; ring
  rw [hsplit, singleStep_linear_sub_eq G hE β v]
  have het := singleStep_shannonEntropy_sub_le G hE hv.1
  have hsum_le : ∑ i : V, (2 * Real.log 2 * (G.degree i : ℝ) - (G.lapMatrix ℝ *ᵥ β) i) * v i ≤
      2 * C * avgDeg G := by
    calc ∑ i : V, (2 * Real.log 2 * (G.degree i : ℝ) - (G.lapMatrix ℝ *ᵥ β) i) * v i
        ≤ ∑ i : V, (2 * C * avgDeg G) * v i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (by
            have hi := mul_le_mul_of_nonneg_left (hβ i) (by positivity : (0 : ℝ) ≤ 2 * Real.log 2)
            have hsimp : 2 * Real.log 2 *
                ((2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + C * avgDeg G / Real.log 2) =
                (G.lapMatrix ℝ *ᵥ β) i + 2 * C * avgDeg G := by field_simp [hlog2.ne']
            linarith) (hv.1 i)
      _ = 2 * C * avgDeg G := by rw [← Finset.mul_sum, hv.2, mul_one]
  have hcombine : Real.log 2 * (∑ i : V, (G.degree i : ℝ) * v i) / (G.edgeFinset.card : ℝ) +
      -(∑ i : V, (G.lapMatrix ℝ *ᵥ β) i * v i) / (2 * (G.edgeFinset.card : ℝ)) =
      (∑ i : V, (2 * Real.log 2 * (G.degree i : ℝ) - (G.lapMatrix ℝ *ᵥ β) i) * v i) /
        (2 * (G.edgeFinset.card : ℝ)) := by
    have hnum : 2 * Real.log 2 * (∑ i : V, (G.degree i : ℝ) * v i) -
        ∑ i : V, (G.lapMatrix ℝ *ᵥ β) i * v i =
        ∑ i : V, (2 * Real.log 2 * (G.degree i : ℝ) - (G.lapMatrix ℝ *ᵥ β) i) * v i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hnum]; field_simp [hEpos.ne']; ring
  have havg : (2 * C * avgDeg G) / (2 * (G.edgeFinset.card : ℝ)) =
      2 * C / (Fintype.card V : ℝ) := by
    rw [avgDeg_eq_two_mul_card_edges_div]; field_simp [hEpos.ne', hn_pos.ne']
  have h2E_nn : (0 : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by positivity
  linarith [div_le_div_of_nonneg_right hsum_le h2E_nn]

/-- Lemma `lem:jump`: for every `t ≥ 0` and probability initialization `v₀`,
`𝔼[F(v(t + 1))] - 𝔼[F(v(t))] ≤ 2 C / n`. -/
theorem avgExpect_augmentedEntropy_succ_sub_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {β : V → ℝ} {C : ℝ}
    (hβ : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + C * avgDeg G / Real.log 2)
    {v₀ : V → ℝ} (hv₀ : IsProbVec v₀) (t : ℕ) :
    avgExpect G hE (fun ω ↦ augmentedEntropy β (avgWalk G v₀ (t + 1) ω)) -
        avgExpect G hE (fun ω ↦ augmentedEntropy β (avgWalk G v₀ t ω)) ≤
      2 * C / (Fintype.card V : ℝ) := by
  rw [avgExpect_state_succ_last G hE v₀ t (augmentedEntropy β),
    ← avgExpect_state_sub G hE v₀ t
      (fun u ↦ (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, augmentedEntropy β (avgStep e.1 u))
      (augmentedEntropy β),
    ← avgExpect_const G hE (2 * C / (Fintype.card V : ℝ)),
    avgExpect_state_eq_finset_avg G hE v₀ t
      (fun u ↦ (G.edgeFinset.card : ℝ)⁻¹ * ∑ e : G.edgeFinset, augmentedEntropy β (avgStep e.1 u) -
        augmentedEntropy β u),
    avgExpect_state_eq_finset_avg G hE v₀ t (fun _ ↦ 2 * C / (Fintype.card V : ℝ))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ ↦ ?_) (by positivity)
  let ω : ℕ → G.edgeFinset :=
    fun k ↦ if hk : k < t then σ ⟨k, hk⟩ else ⟨hE.choose, hE.choose_spec⟩
  have hσ : avgWalkFin G v₀ σ = avgWalk G v₀ t ω := by
    rw [avgWalk_eq_avgWalkFin]; congr 1; funext j; simp [ω, j.isLt]
  rw [hσ]; exact singleStep_augmentedEntropy_sub_le G hE hβ (isProbVec_avgWalk G hv₀ t ω)

/-- Telescoping bound from `lem:jump`: `𝔼[F(v(t))] ≤ F(v₀) + (2 C / n) t`. -/
theorem avgExpect_augmentedEntropy_le [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {β : V → ℝ} {C : ℝ}
    (hβ : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + C * avgDeg G / Real.log 2)
    {v₀ : V → ℝ} (hv₀ : IsProbVec v₀) (t : ℕ) :
    avgExpect G hE (fun ω ↦ augmentedEntropy β (avgWalk G v₀ t ω)) ≤
      augmentedEntropy β v₀ + (2 * C / (Fintype.card V : ℝ)) * (t : ℝ) := by
  induction t with
  | zero => rw [avgExpect_state_zero]; simp
  | succ t ih =>
    have hstep := avgExpect_augmentedEntropy_succ_sub_le G hE hβ hv₀ t
    push_cast; linarith

/-- Theorem `thm:nlogn-gen` (`eq:thmeq`, `eq:thmeq2`): under the Laplacian inequality `eq:thmeq`
with `C > 0`, shifting `β` by its minimum yields a vertex `k` such that starting from
`v(0) = stdBasis k`, `𝔼[F_{β'}(v(t))] ≤ (2 C / n) t` and `𝔼[‖v(t) - v̄‖₁] ≥ ε` (resp. `> ε`)
whenever `t ≤` (resp. `<`) `((1 - ε) n log n - n / (e log 2)) / (2 C)`. -/
theorem augmentedEntropy_lower_bound_of_lapMatrix_ineq [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hE : G.edgeFinset.Nonempty)
    {β : V → ℝ} {C : ℝ} (hC : 0 < C)
    (hβ : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + C * avgDeg G / Real.log 2) :
    ∃ k : V,
      let β' : V → ℝ := fun i ↦ β i - β k
      (∀ t : ℕ, avgExpect G hE (fun ω ↦ augmentedEntropy β' (avgWalk G (stdBasis k) t ω)) ≤
        (2 * C / (Fintype.card V : ℝ)) * (t : ℝ)) ∧
      (∀ (ε : ℝ) (t : ℕ),
        (t : ℝ) ≤ ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) -
          (Fintype.card V : ℝ) / (Real.exp 1 * Real.log 2)) / (2 * C) →
        ε ≤ avgExpect G hE
          (fun ω ↦ l1Norm (avgWalk G (stdBasis k) t ω - vecMean (stdBasis k)))) ∧
      (∀ (ε : ℝ) (t : ℕ),
        (t : ℝ) < ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) -
          (Fintype.card V : ℝ) / (Real.exp 1 * Real.log 2)) / (2 * C) →
        ε < avgExpect G hE
          (fun ω ↦ l1Norm (avgWalk G (stdBasis k) t ω - vecMean (stdBasis k)))) := by
  obtain ⟨k, _, hk_min⟩ := Finset.exists_min_image Finset.univ β Finset.univ_nonempty
  refine ⟨k, ?_⟩
  intro β'
  have hβ'_nn : ∀ i, 0 ≤ β' i := fun i ↦ sub_nonneg.mpr (hk_min i (Finset.mem_univ i))
  have hlap_shift : G.lapMatrix ℝ *ᵥ β' = G.lapMatrix ℝ *ᵥ β := by
    rw [show β' = β - β k • (1 : V → ℝ) by funext i; simp [β'], Matrix.mulVec_sub,
      Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ, smul_zero, sub_zero]
  have hβ' : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β') i + C * avgDeg G / Real.log 2 := by
    rw [hlap_shift]; exact hβ
  have hF0 : augmentedEntropy β' (stdBasis k) = 0 := by
    rw [augmentedEntropy_def, shannonEntropy_stdBasis, zero_add]
    simp [stdBasis_apply, β']
  have hF_ub : ∀ t : ℕ,
      avgExpect G hE (fun ω ↦ augmentedEntropy β' (avgWalk G (stdBasis k) t ω)) ≤
        (2 * C / (Fintype.card V : ℝ)) * (t : ℝ) := fun t ↦ by
    simpa [hF0] using avgExpect_augmentedEntropy_le G hE hβ' (isProbVec_stdBasis k) t
  have hcard2 : 2 ≤ Fintype.card V := by
    obtain ⟨e, he⟩ := hE
    rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he
      have _ : Nontrivial V := ⟨⟨u, v, G.ne_of_adj he⟩⟩
      exact Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlogn_pos : 0 < Real.log (Fintype.card V : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hscale_eq : ∀ ε : ℝ, (2 * C / (Fintype.card V : ℝ)) *
      (((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) -
        (Fintype.card V : ℝ) / (Real.exp 1 * Real.log 2)) / (2 * C)) =
      (1 - ε) * Real.log (Fintype.card V : ℝ) - (Real.exp 1 * Real.log 2)⁻¹ := fun ε ↦ by
    field_simp [hn_pos.ne', hC.ne']
  have h2Cn_pos : (0 : ℝ) < 2 * C / (Fintype.card V : ℝ) := by positivity
  refine ⟨hF_ub, fun ε t ht ↦ ?_, fun ε t ht ↦ ?_⟩
  · have hlb := avgExpect_augmentedEntropy_ge G hE hβ'_nn (isProbVec_stdBasis k) t
    have hmul := mul_le_mul_of_nonneg_left ht h2Cn_pos.le
    rw [hscale_eq] at hmul
    exact le_of_mul_le_mul_right (by linarith [hF_ub t]) hlogn_pos
  · have hlb := avgExpect_augmentedEntropy_ge G hE hβ'_nn (isProbVec_stdBasis k) t
    have hmul := mul_lt_mul_of_pos_left ht h2Cn_pos
    rw [hscale_eq] at hmul
    exact lt_of_mul_lt_mul_right (by linarith [hF_ub t]) hlogn_pos.le

/-- Theorem `thm:nlogn-gen` (mixing-time form): for a connected graph `G`, `C > 0`, `ε > 0`, and
`β` satisfying `eq:thmeq`,
`((1 - ε) n log n - n / (e log 2)) / (2 C) ≤ t_{ε, 1}(G)`. -/
theorem mixingTimeL1_ge_of_lapMatrix_ineq [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {β : V → ℝ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hβ : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + C * avgDeg G / Real.log 2) :
    ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) -
        (Fintype.card V : ℝ) / (Real.exp 1 * Real.log 2)) / (2 * C) ≤
      (mixingTimeL1 G hE ε : ℝ) := by
  obtain ⟨k, _, _, hstrict⟩ := augmentedEntropy_lower_bound_of_lapMatrix_ineq G hE hC hβ
  by_contra hlt
  push Not at hlt
  linarith [hstrict ε (mixingTimeL1 G hE ε) hlt,
    mixingTimeL1_mem_of_connected hconn hE hε (stdBasis k) (l1Norm_stdBasis k)]

/-! ### Laplacian equation lemma (`eq:laplaciannew1`) and Theorem `thm:genlb` -/

/-- For a connected finite graph `G`, `L(G)` maps the zero-sum subspace `{x | ∑ x = 0}` onto
itself. -/
theorem exists_lapMatrix_mulVec_eq_of_sum_eq_zero [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {y : V → ℝ}
    (hy : ∑ i : V, y i = 0) :
    ∃ x : V → ℝ, (∑ i : V, x i = 0) ∧ G.lapMatrix ℝ *ᵥ x = y := by
  let ones : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  let W : Submodule ℝ (EuclideanSpace ℝ V) := (ℝ ∙ ones)ᗮ
  have hmem_W : ∀ v : EuclideanSpace ℝ V, v ∈ W ↔ ∑ i : V, WithLp.ofLp v i = 0 := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp [ones]
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin (G.lapMatrix ℝ)
  have hL_symm : L.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (G.isHermitian_lapMatrix ℝ)
  have hL_ones : L ones = 0 := PiLp.ext fun i ↦ by
    simpa [L, Matrix.toLpLin_apply, ones, Pi.one_def] using
      congrFun (G.lapMatrix_mulVec_one_eq_zero ℝ) i
  have hW_inv : ∀ v ∈ W, L v ∈ W := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hL_symm v ones, hL_ones, inner_zero_right]
  let LW : W →ₗ[ℝ] W := L.restrict hW_inv
  have hLW_inj : Function.Injective LW := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply Subtype.ext; apply PiLp.ext; intro i
    have hLw0 : G.lapMatrix ℝ *ᵥ (WithLp.ofLp (w : EuclideanSpace ℝ V)) = 0 := funext fun j ↦ by
      simpa [LW, L, LinearMap.restrict_apply, Matrix.toLpLin_apply] using
        congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hw)) j
    have hconst : ∀ j : V, WithLp.ofLp (w : EuclideanSpace ℝ V) j =
        WithLp.ofLp (w : EuclideanSpace ℝ V) i := fun j ↦
      (G.lapMatrix_mulVec_eq_zero_iff_forall_reachable.mp hLw0) j i (hconn j i)
    have hsum0 : ∑ j : V, WithLp.ofLp (w : EuclideanSpace ℝ V) j = 0 := (hmem_W w.1).mp w.2
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  obtain ⟨xW, hxW⟩ := (LinearMap.injective_iff_surjective.mp hLW_inj)
    ⟨WithLp.toLp 2 y, (hmem_W _).mpr hy⟩
  refine ⟨WithLp.ofLp (xW : EuclideanSpace ℝ V), (hmem_W xW.1).mp xW.2, funext fun i ↦ ?_⟩
  simpa [LW, L, LinearMap.restrict_apply, Matrix.toLpLin_apply] using
    congrFun (congrArg WithLp.ofLp (congrArg Subtype.val hxW)) i

/-- Laplacian equation lemma (`eq:laplaciannew1`): for any connected finite graph `G` and `c : ℝ`,
there exists `x` orthogonal to `1` (`∑ᵢ xᵢ = 0`) solving `L x = c (d - d̄ 1)`. -/
theorem exists_lapMatrix_mulVec_eq_deg_sub_avgDeg [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (c : ℝ) :
    ∃ x : V → ℝ, (∑ i : V, x i = 0) ∧
      G.lapMatrix ℝ *ᵥ x = fun i ↦ c * ((G.degree i : ℝ) - avgDeg G) := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact exists_lapMatrix_mulVec_eq_of_sum_eq_zero hconn (by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      avgDeg_def, mul_div_cancel₀ _ hn, sub_self, mul_zero])

/-- Theorem `thm:genlb`: universal `Ω(n log n)` lower bound on the `L¹` mixing time of every
connected graph `G` on `n ≥ 2` vertices and every `ε > 0`:
`t_{ε, 1}(G) ≥ ((1 - ε) n log n) / (2 log 2) - n / (2 e (log 2)^2)`. -/
theorem mixingTimeL1_universal_lower_bound [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hE : G.edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) / (2 * Real.log 2) -
        (Fintype.card V : ℝ) / (2 * Real.exp 1 * (Real.log 2) ^ 2) ≤
      (mixingTimeL1 G hE ε : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨β, _, hlap⟩ := exists_lapMatrix_mulVec_eq_deg_sub_avgDeg hconn (2 * Real.log 2)
  have hβ : ∀ i : V, (G.degree i : ℝ) ≤
      (2 * Real.log 2)⁻¹ * (G.lapMatrix ℝ *ᵥ β) i + Real.log 2 * avgDeg G / Real.log 2 := fun i ↦ by
    rw [congrFun hlap i]
    linarith [show (2 * Real.log 2)⁻¹ * (2 * Real.log 2 * ((G.degree i : ℝ) - avgDeg G)) +
      Real.log 2 * avgDeg G / Real.log 2 = (G.degree i : ℝ) by field_simp [hlog2.ne']; ring]
  have hlb := mixingTimeL1_ge_of_lapMatrix_ineq hconn hE hlog2 hε hβ
  have heq : ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ) -
        (Fintype.card V : ℝ) / (Real.exp 1 * Real.log 2)) / (2 * Real.log 2) =
      ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) / (2 * Real.log 2) -
        (Fintype.card V : ℝ) / (2 * Real.exp 1 * (Real.log 2) ^ 2) := by
    field_simp [hlog2.ne', (Real.exp_pos 1).ne']
  linarith

/-! ### Corollary `cor:star` (Star graph spectral parameters and `Θ_ε(n log n)` mixing time) -/

/-- Edge count of the star graph `SimpleGraph.starGraph r`: `|E| = |V| - 1`. -/
theorem card_edgeFinset_starGraph [Fintype V] [DecidableEq V] (r : V) :
    (SimpleGraph.starGraph r).edgeFinset.card = Fintype.card V - 1 := by
  have hdeg := (SimpleGraph.starGraph r).sum_degrees_eq_twice_card_edges
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), SimpleGraph.degree_starGraph_center] at hdeg
  have hleaves : ∑ v ∈ Finset.univ.erase r, (SimpleGraph.starGraph r).degree v =
      Fintype.card V - 1 := by
    rw [Finset.sum_congr rfl fun v hv ↦
      SimpleGraph.degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
      smul_eq_mul, mul_one]
  rw [hleaves] at hdeg; omega

/-- Algebraic connectivity of `SimpleGraph.starGraph r` on `n ≥ 3` vertices is `1`. -/
theorem algebraicConnectivity_starGraph [Fintype V] (h3 : 3 ≤ Fintype.card V) (r : V) :
    (SimpleGraph.starGraph r).algebraicConnectivity = 1 := by
  classical
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hL_leaf : ∀ (u : V → ℝ) (v : V), v ≠ r →
      ((SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ u) v = u v - u r := fun u v hvr ↦ by
    rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.degree_starGraph_of_ne_center hvr,
      Nat.cast_one, one_mul, show (SimpleGraph.starGraph r).neighborFinset v = {r} by
        ext x
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, Finset.mem_singleton]
        exact ⟨fun ⟨_, h⟩ ↦ h.resolve_left hvr, fun hx ↦ ⟨hx ▸ hvr, Or.inr hx⟩⟩,
      Finset.sum_singleton]
  have hL_center : ∀ (u : V → ℝ), (∑ x : V, u x = 0) →
      ((SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ u) r = (Fintype.card V : ℝ) * u r := fun u hu0 ↦ by
    rw [SimpleGraph.lapMatrix_mulVec_apply, SimpleGraph.degree_starGraph_center,
      Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one,
      show (SimpleGraph.starGraph r).neighborFinset r = Finset.univ.erase r by
        ext x; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.starGraph_adj, ne_comm],
      show ∑ x ∈ Finset.univ.erase r, u x = -u r by
        linarith [Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)]]
    ring
  have hge : 1 ≤ (SimpleGraph.starGraph r).algebraicConnectivity := by
    obtain ⟨u, hu1, hu0, heig⟩ :=
      SimpleGraph.exists_unit_eigenvector_algebraicConnectivity (SimpleGraph.starGraph r)
    have hquad : u ⬝ᵥ ((SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ u) =
        (∑ x : V, u x ^ 2) + (Fintype.card V : ℝ) * u r ^ 2 := by
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ r), hL_center u hu0]
      have hrest : ∑ v ∈ Finset.univ.erase r, u v * ((SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ u) v =
          (∑ v ∈ Finset.univ.erase r, u v ^ 2) - u r * ∑ v ∈ Finset.univ.erase r, u v :=
        calc ∑ v ∈ Finset.univ.erase r, u v * ((SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ u) v
            = ∑ v ∈ Finset.univ.erase r, (u v ^ 2 - u r * u v) :=
              Finset.sum_congr rfl fun v hv ↦ by
                rw [hL_leaf u v (Finset.mem_erase.mp hv).1]; ring
          _ = (∑ v ∈ Finset.univ.erase r, u v ^ 2) - u r * ∑ v ∈ Finset.univ.erase r, u v := by
              rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hsum_er : ∑ v ∈ Finset.univ.erase r, u v = -u r := by
        linarith [Finset.add_sum_erase Finset.univ u (Finset.mem_univ r)]
      have hsq_er : ∑ v ∈ Finset.univ.erase r, u v ^ 2 = (∑ x : V, u x ^ 2) - u r ^ 2 := by
        linarith [Finset.add_sum_erase Finset.univ (fun x : V ↦ u x ^ 2) (Finset.mem_univ r)]
      rw [hrest, hsum_er, hsq_er]; ring
    have heig_dot : u ⬝ᵥ ((SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ u) =
        (SimpleGraph.starGraph r).algebraicConnectivity := by
      rw [heig, dotProduct_smul, smul_eq_mul,
        show u ⬝ᵥ u = 1 by simpa [dotProduct, sq] using hu1, mul_one]
    have hnn : 0 ≤ (Fintype.card V : ℝ) * u r ^ 2 := by positivity
    linarith
  have hle : (SimpleGraph.starGraph r).algebraicConnectivity ≤ 1 := by
    have herase_card : 1 < (Finset.univ.erase r).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp herase_card
    have har : a ≠ r := (Finset.mem_erase.mp ha).1
    have hbr : b ≠ r := (Finset.mem_erase.mp hb).1
    let w : V → ℝ := stdBasis a - stdBasis b
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have ha0 := congrFun h0 a; simp [w, stdBasis_apply, hab] at ha0
    have hw_sum : ∑ x : V, w x = 0 := by simp [w, Finset.sum_sub_distrib, stdBasis_apply]
    have hw_r : w r = 0 := by simp [w, stdBasis_apply, har.symm, hbr.symm]
    have hw_eig : (SimpleGraph.starGraph r).lapMatrix ℝ *ᵥ w = (1 : ℝ) • w := funext fun v ↦ by
      by_cases hvr : v = r
      · subst hvr; rw [hL_center w hw_sum, hw_r]; simp [hw_r]
      · rw [hL_leaf w v hvr, hw_r]; simp
    exact SimpleGraph.algebraicConnectivity_le_of_eigenvector (SimpleGraph.starGraph r) hw_ne
      hw_sum hw_eig
  exact le_antisymm hle hge

/-- Spectral parameter `γ(starGraph r) = |V| - 1` on `|V| ≥ 3` vertices. -/
theorem gammaParam_starGraph [Fintype V] [DecidableEq V] (h3 : 3 ≤ Fintype.card V) (r : V) :
    gammaParam (SimpleGraph.starGraph r) = (Fintype.card V : ℝ) - 1 := by
  rw [gammaParam_def, card_edgeFinset_starGraph, algebraicConnectivity_starGraph h3 r, div_one,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]

/-- Corollary `cor:star` (explicit bounds): for the star graph on `n ≥ 3` vertices and `ε > 0`,
explicit `Ω_ε(n log n)` lower bound (via `thm:genlb`) and `O_ε(n log n)` upper bound (via
`mixingTimeL1_bounds` and `γ = n - 1`). -/
theorem mixingTimeL1_starGraph_bounds [Fintype V] [DecidableEq V] (h3 : 3 ≤ Fintype.card V)
    (r : V) (hE : (SimpleGraph.starGraph r).edgeFinset.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ((1 - ε) * (Fintype.card V : ℝ) * Real.log (Fintype.card V : ℝ)) / (2 * Real.log 2) -
        (Fintype.card V : ℝ) / (2 * Real.exp 1 * (Real.log 2) ^ 2) ≤
      (mixingTimeL1 (SimpleGraph.starGraph r) hE ε : ℝ) ∧
    mixingTimeL1 (SimpleGraph.starGraph r) hE ε ≤
      ⌈4 * ((Fintype.card V : ℝ) - 1) *
        (Real.log (Real.sqrt (Fintype.card V : ℝ)) + Real.log ε⁻¹)⌉₊ := by
  have _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨mixingTimeL1_universal_lower_bound (SimpleGraph.connected_starGraph r) hE hε, ?_⟩
  simpa [gammaParam_starGraph h3 r] using
    (mixingTimeL1_bounds (SimpleGraph.connected_starGraph r) hE hε).2

/-- Corollary `cor:star` (`Θ_ε(n log n)` form): for every `ε ∈ (0, 1)`, the star graph
`starGraph (0 : Fin (m + 1))` on `n = m + 1` vertices satisfies `t_{ε, 1} = Θ_ε(n log n)`. -/
theorem mixingTimeL1_starGraph_theta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 3 ≤ N ∧
      ∀ (m : ℕ), N ≤ m + 1 →
        ∀ (hE : (SimpleGraph.starGraph (0 : Fin (m + 1))).edgeFinset.Nonempty),
          c * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) ≤
              (mixingTimeL1 (SimpleGraph.starGraph (0 : Fin (m + 1))) hE ε : ℝ) ∧
            (mixingTimeL1 (SimpleGraph.starGraph (0 : Fin (m + 1))) hE ε : ℝ) ≤
              C * (((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := (1 - ε) / (4 * Real.log 2)
  let C : ℝ := 3 + 4 * max (Real.log ε⁻¹) 0
  let thresh : ℝ := 2 / ((1 - ε) * Real.exp 1 * Real.log 2)
  let N : ℕ := max 3 (⌈Real.exp thresh⌉₊ + 1)
  refine ⟨c, C, by dsimp only [c]; positivity, by dsimp only [C]; positivity,
    N, le_max_left _ _, fun m hm hE ↦ ?_⟩
  have h3 : 3 ≤ Fintype.card (Fin (m + 1)) := by simp; omega
  obtain ⟨hlb, hub⟩ := mixingTimeL1_starGraph_bounds h3 (0 : Fin (m + 1)) hE hε0
  simp only [Fintype.card_fin] at hlb hub
  set n : ℝ := ((m + 1 : ℕ) : ℝ)
  have hn3 : (3 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast (by omega : 3 ≤ m + 1)
  have hn_pos : 0 < n := by linarith
  have hlogn_ge1 : 1 ≤ Real.log n :=
    (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogn_big : thresh ≤ Real.log n := by
    have hN2 : ⌈Real.exp thresh⌉₊ + 1 ≤ m + 1 := (le_max_right _ _).trans hm
    have hceil_le : (⌈Real.exp thresh⌉₊ : ℝ) ≤ n := by
      dsimp only [n]; exact_mod_cast (by omega : ⌈Real.exp thresh⌉₊ ≤ m + 1)
    rw [← Real.log_exp thresh]
    exact Real.log_le_log (Real.exp_pos thresh) ((Nat.le_ceil _).trans hceil_le)
  constructor
  · have hrem : n / (2 * Real.exp 1 * (Real.log 2) ^ 2) ≤
        ((1 - ε) / (4 * Real.log 2)) * (n * Real.log n) := by
      have hmul := mul_le_mul_of_nonneg_left hlogn_big
        (by positivity : (0 : ℝ) ≤ ((1 - ε) / (4 * Real.log 2)) * n)
      have hsimp : ((1 - ε) / (4 * Real.log 2)) * n * thresh =
          n / (2 * Real.exp 1 * (Real.log 2) ^ 2) := by
        dsimp only [thresh]; field_simp [hlog2.ne', (Real.exp_pos 1).ne', (by linarith : 1 - ε ≠ 0)]
        ring
      linarith
    have hsplit : (1 - ε) * n * Real.log n / (2 * Real.log 2) =
        2 * (((1 - ε) / (4 * Real.log 2)) * (n * Real.log n)) := by ring
    dsimp only [c]; linarith
  · have hinner : 4 * (n - 1) * (Real.log (Real.sqrt n) + Real.log ε⁻¹) ≤
        (2 + 4 * max (Real.log ε⁻¹) 0) * (n * Real.log n) := by
      rw [Real.log_sqrt hn_pos.le]
      have hsum_le : Real.log n / 2 + Real.log ε⁻¹ ≤
          (1 / 2 + max (Real.log ε⁻¹) 0) * Real.log n :=
        (add_le_add_right (le_max_left (Real.log ε⁻¹) 0) _).trans
          (by nlinarith [le_max_right (Real.log ε⁻¹) 0])
      have hpos_r : 0 ≤ (1 / 2 + max (Real.log ε⁻¹) 0) * Real.log n := by positivity
      have hstep := (mul_le_mul_of_nonneg_left hsum_le (by linarith : 0 ≤ 4 * (n - 1))).trans
        (mul_le_mul_of_nonneg_right (by linarith : 4 * (n - 1) ≤ 4 * n) hpos_r)
      linarith
    have hceil_le : (⌈4 * (n - 1) * (Real.log (Real.sqrt n) + Real.log ε⁻¹)⌉₊ : ℝ) ≤
        (2 + 4 * max (Real.log ε⁻¹) 0) * (n * Real.log n) + 1 :=
      (Nat.cast_le.mpr (Nat.ceil_mono hinner)).trans (Nat.ceil_lt_add_one (by positivity)).le
    have hcast : (mixingTimeL1 (SimpleGraph.starGraph (0 : Fin (m + 1))) hE ε : ℝ) ≤
        (⌈4 * (n - 1) * (Real.log (Real.sqrt n) + Real.log ε⁻¹)⌉₊ : ℝ) := by exact_mod_cast hub
    have h1le : (1 : ℝ) ≤ n * Real.log n := by nlinarith
    dsimp only [C]; linarith

/-! ### Corollary `cor: fastest L1` (Asymptotic `L¹` optimality of the complete graph `K_n`) -/

/-- Corollary `cor: fastest L1` (`ε-δ-N` form): for any family `G` of connected graphs on `Fin n`
(`n ≥ 2`) and any `δ > 0`, there exists `ε₀ ∈ (0, 1)` such that for all `ε ∈ (0, ε₀)`,
eventually `1 - δ ≤ t_{ε, 1}(G_n) / t_{ε, 1}(K_n)`. -/
theorem completeGraph_fastest_l1_eps_delta
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hconn : ∀ n, 2 ≤ n → (G n).Connected) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ N : ℕ, 2 ≤ N ∧ ∀ (n : ℕ), N ≤ n →
        ∀ (hEG : (G n).edgeFinset.Nonempty)
          (hEK : (⊤ : SimpleGraph (Fin n)).edgeFinset.Nonempty),
          1 - δ ≤ (mixingTimeL1 (G n) hEG ε : ℝ) /
            (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ) := by
  by_cases hδ1 : 1 ≤ δ
  · refine ⟨1 / 2, by norm_num, by norm_num, fun ε _ _ ↦ ⟨2, le_rfl, fun n _ hEG hEK ↦ ?_⟩⟩
    linarith [show (0 : ℝ) ≤ (mixingTimeL1 (G n) hEG ε : ℝ) /
      (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ) by positivity]
  · push Not at hδ1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let ε₀ : ℝ := δ / 4
    let η : ℝ := δ / 4
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    refine ⟨ε₀, by dsimp only [ε₀]; positivity, by dsimp only [ε₀]; linarith,
      fun ε hε0 hε_lt ↦ ?_⟩
    obtain ⟨N₁, hN₁_ge2, hK_ub⟩ := completeGraph_mixingTimeL1_asymptotic_upper hε0 hη_pos
    let thresh : ℝ := 1 / (η * Real.exp 1 * Real.log 2)
    let N : ℕ := max N₁ (⌈Real.exp thresh⌉₊ + 1)
    refine ⟨N, hN₁_ge2.trans (le_max_left _ _), fun n hn hEG hEK ↦ ?_⟩
    have hn2 : 2 ≤ n := (hN₁_ge2.trans (le_max_left _ _)).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hN2_le : ⌈Real.exp thresh⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
    have hlogn_big : thresh ≤ Real.log (n : ℝ) := by
      have hceil_le : (⌈Real.exp thresh⌉₊ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.exp thresh⌉₊ ≤ n)
      rw [← Real.log_exp thresh]
      exact Real.log_le_log (Real.exp_pos thresh) ((Nat.le_ceil _).trans hceil_le)
    have hrem : (n : ℝ) / (2 * Real.exp 1 * (Real.log 2) ^ 2) ≤
        (η / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hlogn_big
        (by positivity : (0 : ℝ) ≤ (η / (2 * Real.log 2)) * (n : ℝ))
      have hsimp : (η / (2 * Real.log 2)) * (n : ℝ) * thresh =
          (n : ℝ) / (2 * Real.exp 1 * (Real.log 2) ^ 2) := by
        dsimp only [thresh]; field_simp [hη_pos.ne', hlog2.ne', (Real.exp_pos 1).ne']
      linarith
    have _ : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
    have hG_lb_raw := mixingTimeL1_universal_lower_bound (hconn n hn2) hEG hε0
    have hK_lb_raw := mixingTimeL1_universal_lower_bound (connected_top (V := Fin n)) hEK hε0
    simp only [Fintype.card_fin] at hG_lb_raw hK_lb_raw
    have hdiff_eq : (1 - ε) * (n : ℝ) * Real.log (n : ℝ) / (2 * Real.log 2) -
        (η / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) =
        ((1 - ε - η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
    have hG_lb : ((1 - ε - η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) ≤
        (mixingTimeL1 (G n) hEG ε : ℝ) := by linarith
    have hK_pos : 0 < (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ) := by
      have hK_lb : ((1 - ε - η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) ≤
          (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ) := by linarith
      have hcoef : 0 < (1 - ε - η) / (2 * Real.log 2) := by
        dsimp only [ε₀, η] at *; exact div_pos (by linarith) (by positivity)
      exact lt_of_lt_of_le (mul_pos hcoef (mul_pos hn_pos hlogn_pos)) hK_lb
    have hK_ub' : (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ) ≤
        ((1 + η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have h := hK_ub n ((le_max_left _ _).trans hn) hEK
      rw [div_le_iff₀ (mul_pos hn_pos hlogn_pos)] at h
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (2 * Real.log 2)⁻¹)
      have hlhs : (2 * Real.log 2)⁻¹ *
          (2 * Real.log 2 * (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ)) =
          (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) hEK ε : ℝ) := by field_simp [hlog2.ne']
      have hrhs : (2 * Real.log 2)⁻¹ * ((1 + η) * ((n : ℝ) * Real.log (n : ℝ))) =
          ((1 + η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    rw [le_div_iff₀ hK_pos]
    have hfrac : (1 - δ) * (1 + η) ≤ 1 - ε - η := by dsimp only [ε₀, η] at *; nlinarith
    have hscale : (1 - δ) * (((1 + η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ))) ≤
        ((1 - ε - η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hfrac
        (by positivity : (0 : ℝ) ≤ ((n : ℝ) * Real.log (n : ℝ)) / (2 * Real.log 2))
      have heq1 : (1 - δ) * (1 + η) * (((n : ℝ) * Real.log (n : ℝ)) / (2 * Real.log 2)) =
          (1 - δ) * (((1 + η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ))) := by ring
      have heq2 : (1 - ε - η) * (((n : ℝ) * Real.log (n : ℝ)) / (2 * Real.log 2)) =
          ((1 - ε - η) / (2 * Real.log 2)) * ((n : ℝ) * Real.log (n : ℝ)) := by ring
      linarith
    exact ((mul_le_mul_of_nonneg_left hK_ub' (by linarith)).trans hscale).trans hG_lb

/-- Corollary `cor: fastest L1` (`Filter.liminf` form in `EReal`, handling unbounded ratios such as
cycles where `t_{ε, 1}(G_n) / t_{ε, 1}(K_n) → +∞`):
`liminf_{ε → 0⁺} (liminf_{n → ∞} t_{ε, 1}(G_n) / t_{ε, 1}(K_n)) ≥ 1`. -/
theorem completeGraph_fastest_l1_liminf
    (G : (n : ℕ) → SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hconn : ∀ n, 2 ≤ n → (G n).Connected)
    (hEG : ∀ n, 2 ≤ n → (G n).edgeFinset.Nonempty)
    (hEK : ∀ n, 2 ≤ n → (⊤ : SimpleGraph (Fin n)).edgeFinset.Nonempty) :
    (1 : EReal) ≤
      Filter.liminf (fun ε : ℝ ↦
        Filter.liminf (fun n : ℕ ↦
          if hn : 2 ≤ n then
            (((mixingTimeL1 (G n) (hEG n hn) ε : ℝ) /
              (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) (hEK n hn) ε : ℝ)) : EReal)
          else 0) Filter.atTop) (𝓝[>] (0 : ℝ)) := by
  set L : EReal :=
    Filter.liminf (fun ε : ℝ ↦
      Filter.liminf (fun n : ℕ ↦
        if hn : 2 ≤ n then
          (((mixingTimeL1 (G n) (hEG n hn) ε : ℝ) /
            (mixingTimeL1 (⊤ : SimpleGraph (Fin n)) (hEK n hn) ε : ℝ)) : EReal)
        else 0) Filter.atTop) (𝓝[>] (0 : ℝ))
  have hge_one_sub : ∀ δ : ℝ, 0 < δ → (((1 - δ : ℝ) : EReal)) ≤ L := by
    intro δ hδ
    obtain ⟨ε₀, hε₀_pos, _, hbound⟩ := completeGraph_fastest_l1_eps_delta G hconn hδ
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    obtain ⟨N, hN2, hN⟩ := hbound ε hε.1 hε.2
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hn2 : 2 ≤ n := hN2.trans hn
    simp only [hn2, ↓reduceDIte]
    exact EReal.coe_le_coe_iff.mpr (hN n hn (hEG n hn2) (hEK n hn2))
  by_contra hlt
  push Not at hlt
  cases hL : L with
  | bot =>
    have h0 := hge_one_sub (1 / 2) (by norm_num)
    rw [hL] at h0; exact not_le_of_gt (EReal.bot_lt_coe (1 - 1 / 2 : ℝ)) h0
  | top =>
    rw [hL] at hlt; exact not_lt_of_ge le_top hlt
  | coe r =>
    rw [hL] at hlt
    have hr_lt : r < 1 := EReal.coe_lt_coe_iff.mp hlt
    have hbd := hge_one_sub ((1 - r) / 2) (by linarith)
    rw [hL, EReal.coe_le_coe_iff] at hbd; linarith

end

end Papers.arxiv_2205_04535
