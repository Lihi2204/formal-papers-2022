module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay Bhattiprolu, Euiwoong Lee, and Madhur
   Tulsiani, "Separating the NP-Hardness of the Grothendieck Problem from the Little-Grothendieck
   Problem", lipics-itcs-2022-22, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2022.22. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2022_22.Norms
public import Papers.lipics_itcs_2022_22.BerryEsseen
public import Papers.lipics_itcs_2022_22.GaussianNoiseIntegrand
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Probability.Gaussian.CDF
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Noise Stability and Level-1 Weight of Regular Linear Threshold Functions

This module formalizes Section 2.6, Theorem 2.11 of Bhattiprolu–Lee–Tulsiani (ITCS 2022),
proving the Sheppard–Mossel–O'Donnell–Oleszkiewicz noise stability and level-1 weight bounds
for regular linear threshold functions `f(x) = sgn(⟨a, x⟩ - θ)`.

## Main definitions

* `Papers.lipics_itcs_2022_22.ltf`: the linear threshold function `x ↦ sgn(⟨a, x⟩ - θ)` on
  `{±1}^ι`.

## Main results

* `Papers.lipics_itcs_2022_22.ltf_noiseStability_abs_sub_le`: two-sided noise stability bound
  `|∑_{k ≥ 1} ρ^k W_k(f) - (2/π) arcsin ρ| ≤ 400 · ε / √(1 - ρ²)` for unbiased regular LTFs.
* `Papers.lipics_itcs_2022_22.ltf_noiseStability_le`: Theorem 2.11 upper bound on
  `∑_{k ≥ 1} ρ^k W_k(f)` for unbiased regular LTFs.
* `Papers.lipics_itcs_2022_22.ltf_levelWeight_one_le`: Theorem 2.11 level-1 weight bound
  `W_1(f) ≤ 2 / π + 400 · √ε` for unbiased regular LTFs.
* `Papers.lipics_itcs_2022_22.shiftedLTF_levelWeight_one_le`: level-1 weight bound
  `W_1(ltf a θ) ≤ 2 / π + 400 · √ε` for general regular LTFs with arbitrary threshold `θ`.
-/

public section

namespace Papers.lipics_itcs_2022_22

open Finset MeasureTheory ProbabilityTheory Real
open Cslib.BitString
open scoped BigOperators NNReal ENNReal Topology

/-! ### Linear Threshold Functions and Basic Expectation Helpers -/

/-- The linear threshold function `x ↦ sgn(⟨a, x⟩ - θ)` on `{±1}^ι`. -/
noncomputable def ltf {ι : Type*} [Fintype ι] (a : ι → ℝ) (θ : ℝ) (x : ι → Bool) : ℝ :=
  sgn (∑ i, a i * signVal (x i) - θ)

/-- Unfolding identity for `ltf`. -/
theorem ltf_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (θ : ℝ) (x : ι → Bool) :
    ltf a θ x = sgn (∑ i, a i * signVal (x i) - θ) := by rfl

/-- Every LTF has square `1` pointwise. -/
theorem ltf_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) (θ : ℝ) (x : ι → Bool) :
    ltf a θ x ^ 2 = 1 := sgn_sq _

/-- Every LTF has absolute value `1` pointwise. -/
theorem abs_ltf {ι : Type*} [Fintype ι] (a : ι → ℝ) (θ : ℝ) (x : ι → Bool) :
    |ltf a θ x| = 1 := abs_sgn _

private noncomputable abbrev Φ : ℝ → ℝ := cdf (gaussianReal 0 1)

private lemma abs_expect_le_expect_abs {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    |𝔼 x, f x| ≤ 𝔼 x, |f x| := by
  simp only [Fintype.expect_eq_sum_div_card]
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  rw [abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hpos.le

private lemma expect_le_const_of_forall {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {c : ℝ} (hf : ∀ x, f x ≤ c) : 𝔼 x, f x ≤ c := by
  calc 𝔼 x, f x ≤ 𝔼 _ : α, c := Finset.expect_le_expect fun x _ => hf x
    _ = c := Finset.expect_const Finset.univ_nonempty c

private lemma abs_le_of_ellPNorm_top {ι : Type*} [Fintype ι] {a : ι → ℝ} {ε : ℝ}
    (h : ellPNorm ⊤ a ≤ ε) (i : ι) : |a i| ≤ ε := by
  rw [ellPNorm_top] at h
  exact (show |a i| ≤ ‖a‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm a i).trans h

/-! ### Coin-Conditioning Identity for Boolean Noise Stability -/

private lemma sum_subset_bern_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (S : Finset ι) :
    ∑ B : Finset ι with S ⊆ B, ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) = ρ ^ #S := by
  have hbij : ∑ B : Finset ι with S ⊆ B, ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) =
      ∑ T ∈ Sᶜ.powerset, ρ ^ (#S + #T) * (1 - ρ) ^ (#Sᶜ - #T) := by
    refine Finset.sum_bij (fun B _ => B \ S) (fun B hB => ?_) (fun B₁ hB₁ B₂ hB₂ heq => ?_)
      (fun T hT => ?_) (fun B hB => ?_)
    · simp only [mem_powerset, subset_compl_iff_disjoint_left]
      exact disjoint_sdiff_self_right
    · simp only [mem_filter, mem_univ, true_and] at hB₁ hB₂
      rw [← Finset.union_sdiff_of_subset hB₁, ← Finset.union_sdiff_of_subset hB₂, heq]
    · simp only [mem_powerset, subset_compl_iff_disjoint_left] at hT
      refine ⟨S ∪ T, by simp, ?_⟩
      exact Finset.union_sdiff_cancel_left hT
    · simp only [mem_filter, mem_univ, true_and] at hB
      have hdisj : Disjoint S (B \ S) := disjoint_sdiff_self_right
      have hcard : #B = #S + #(B \ S) := by
        rw [← Finset.card_union_of_disjoint hdisj, Finset.union_sdiff_of_subset hB]
      have hcompl : Fintype.card ι - #B = #Sᶜ - #(B \ S) := by
        have hSc : #Sᶜ = Fintype.card ι - #S := Finset.card_compl S
        omega
      rw [hcompl, hcard]
  rw [hbij]
  have hfactor : ∑ T ∈ Sᶜ.powerset, ρ ^ (#S + #T) * (1 - ρ) ^ (#Sᶜ - #T) =
      ρ ^ #S * ∑ T ∈ Sᶜ.powerset, ρ ^ #T * (1 - ρ) ^ (#Sᶜ - #T) := by
    rw [mul_sum]; refine sum_congr rfl fun T _ => ?_; rw [pow_add]; ring
  rw [hfactor]
  have hbinom : ∑ T ∈ Sᶜ.powerset, ρ ^ #T * (1 - ρ) ^ (#Sᶜ - #T) = (ρ + (1 - ρ)) ^ #Sᶜ := by
    rw [add_pow]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (#Sᶜ + 1))
      (fun T hT => Finset.mem_range.mpr (Nat.lt_succ_of_le
        (Finset.card_le_card (Finset.mem_powerset.mp hT))))]
    refine sum_congr rfl fun k hk => ?_
    have hfilt : Sᶜ.powerset.filter (fun T => #T = k) = Sᶜ.powersetCard k := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst : ∑ T ∈ Sᶜ.powersetCard k, ρ ^ #T * (1 - ρ) ^ (#Sᶜ - #T) =
        ∑ _T ∈ Sᶜ.powersetCard k, ρ ^ k * (1 - ρ) ^ (#Sᶜ - k) :=
      sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    ring
  rw [hbinom, add_sub_cancel, one_pow, mul_one]

/-- Exact coin-conditioning formula for `noiseStability ρ f` (pure Fourier algebra). -/
private lemma noiseStability_eq_coin_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ f =
      ∑ B : Finset ι, (ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B)) *
        𝔼 u : ι → Bool, (𝔼 v : ι → Bool, f (fun i => if i ∈ B then u i else v i)) ^ 2 := by
  have hinner (B : Finset ι) :
      𝔼 u : ι → Bool, (𝔼 v : ι → Bool, f (fun i => if i ∈ B then u i else v i)) ^ 2 =
        ∑ S : Finset ι with S ⊆ B, fourierCoeff f S ^ 2 := by
    let g : (ι → Bool) → ℝ := fun u => 𝔼 v : ι → Bool, f (fun i => if i ∈ B then u i else v i)
    have hg_eq : g = fun u => ∑ T : Finset ι, (if T ⊆ B then fourierCoeff f T else 0) *
        chi ℝ T u := by
      ext u
      have hdecomp : g u = ∑ T : Finset ι, fourierCoeff f T *
          𝔼 v : ι → Bool, chi ℝ T (fun i => if i ∈ B then u i else v i) := by
        simp only [g]
        conv_lhs =>
          arg 2; ext v
          rw [← sum_fourierCoeff_mul_chi f (fun i => if i ∈ B then u i else v i)]
        rw [Finset.expect_sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [← Finset.mul_expect]
      have hchi (T : Finset ι) :
          𝔼 v : ι → Bool, chi ℝ T (fun i => if i ∈ B then u i else v i) =
            if T ⊆ B then chi ℝ T u else 0 := by
        have hsplit (v : ι → Bool) :
            chi ℝ T (fun i => if i ∈ B then u i else v i) =
              chi ℝ (T ∩ B) u * chi ℝ (T \ B) v := by
          simp only [chi]
          have hU : T = (T ∩ B) ∪ (T \ B) := by
            ext x; by_cases hx : x ∈ B <;> simp
          have hdisj : Disjoint (T ∩ B) (T \ B) :=
            Finset.disjoint_left.mpr fun x h1 h2 =>
              (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
          conv_lhs => rw [hU]
          rw [Finset.prod_union hdisj]
          congr 1
          · refine prod_congr rfl fun i hi => by simp [(Finset.mem_inter.mp hi).2]
          · refine prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
        simp_rw [hsplit, ← Finset.mul_expect]
        have hexp_chi : 𝔼 v : ι → Bool, chi ℝ (T \ B) v = if T \ B = ∅ then 1 else 0 := by
          have := fourierCoeff_const (ι := ι) 1 (T \ B)
          simp only [fourierCoeff, one_mul] at this
          exact this
        rw [hexp_chi]
        by_cases hTB : T ⊆ B
        · have h1 : T \ B = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hTB
          simp [hTB, h1]
        · have h1 : T \ B ≠ ∅ := by rwa [ne_eq, Finset.sdiff_eq_empty_iff_subset]
          simp [hTB, h1]
      rw [hdecomp]
      refine sum_congr rfl fun T _ => ?_
      rw [hchi T]; split_ifs <;> ring
    have hg_fourier (S : Finset ι) :
        fourierCoeff g S = if S ⊆ B then fourierCoeff f S else 0 := by
      rw [hg_eq, fourierCoeff_sum_mul_chi]
    rw [expect_sq_eq_sum_fourierCoeff_sq g]
    simp_rw [hg_fourier]
    rw [Finset.sum_filter]
    refine sum_congr rfl fun S _ => by split_ifs <;> simp
  simp_rw [hinner, noiseStability_eq_sum]
  calc ∑ S : Finset ι, ρ ^ #S * fourierCoeff f S ^ 2
      = ∑ S : Finset ι, (∑ B : Finset ι with S ⊆ B,
          ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B)) * fourierCoeff f S ^ 2 := by
        refine sum_congr rfl fun S _ => by rw [sum_subset_bern_weight]
    _ = ∑ S : Finset ι, ∑ B : Finset ι,
          (if S ⊆ B then
            ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) * fourierCoeff f S ^ 2 else 0) := by
        refine sum_congr rfl fun S _ => ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine sum_congr rfl fun B _ => by split_ifs <;> simp
    _ = ∑ B : Finset ι, ∑ S : Finset ι,
          (if S ⊆ B then
            ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) * fourierCoeff f S ^ 2 else 0) :=
        Finset.sum_comm
    _ = ∑ B : Finset ι, (ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B)) *
          ∑ S : Finset ι with S ⊆ B, fourierCoeff f S ^ 2 := by
        refine sum_congr rfl fun B _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine sum_congr rfl fun S _ => by split_ifs <;> simp

/-! ### Variance of Random Subset Weight `p_B = ∑_{i ∈ B} a_i²` -/

private lemma bern_weight_sum_one {ι : Type*} [Fintype ι] (ρ : ℝ) :
    ∑ B : Finset ι, ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) = 1 := by
  classical
  simpa using sum_subset_bern_weight (ι := ι) ρ ∅

private lemma bern_weight_sum_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : ℝ) (i : ι) :
    ∑ B : Finset ι with i ∈ B, ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) = ρ := by
  simpa [Finset.singleton_subset_iff] using sum_subset_bern_weight (ι := ι) ρ {i}

private lemma bern_weight_sum_mem_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) {i j : ι} (hij : i ≠ j) :
    ∑ B : Finset ι with i ∈ B ∧ j ∈ B, ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B) = ρ ^ 2 := by
  have h := sum_subset_bern_weight (ι := ι) ρ {i, j}
  rw [Finset.card_pair hij] at h
  convert h using 2
  ext B; simp [Finset.insert_subset_iff]

private lemma bern_variance_subset_weight {ι : Type*} [Fintype ι]
    (ρ : ℝ) (a : ι → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    ∑ B : Finset ι, (ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B)) *
        ((∑ i ∈ B, a i ^ 2) - ρ) ^ 2 =
      ρ * (1 - ρ) * ∑ i, a i ^ 4 := by
  classical
  set w : Finset ι → ℝ := fun B => ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B)
  have hsum1 : ∑ B, w B = 1 := bern_weight_sum_one ρ
  have hmean : ∑ B, w B * (∑ i ∈ B, a i ^ 2) = ρ := by
    calc ∑ B, w B * ∑ i ∈ B, a i ^ 2
        = ∑ B, ∑ i : ι, (if i ∈ B then w B * a i ^ 2 else 0) := by
          refine sum_congr rfl fun B _ => ?_
          rw [mul_sum, ← Finset.sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext i; simp
      _ = ∑ i : ι, ∑ B : Finset ι, (if i ∈ B then w B * a i ^ 2 else 0) := Finset.sum_comm
      _ = ∑ i : ι, (∑ B : Finset ι with i ∈ B, w B) * a i ^ 2 := by
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine sum_congr rfl fun B _ => by split_ifs <;> simp
      _ = ∑ i : ι, ρ * a i ^ 2 := by
          refine sum_congr rfl fun i _ => by rw [bern_weight_sum_mem]
      _ = ρ := by rw [← mul_sum, ha, mul_one]
  have hsq : ∑ B, w B * (∑ i ∈ B, a i ^ 2) ^ 2 =
      ρ ^ 2 + ρ * (1 - ρ) * ∑ i, a i ^ 4 := by
    have hexp (B : Finset ι) : (∑ i ∈ B, a i ^ 2) ^ 2 =
        ∑ i : ι, ∑ j : ι, (if i ∈ B ∧ j ∈ B then a i ^ 2 * a j ^ 2 else 0) := by
      rw [sq, Finset.sum_mul_sum]
      have h1 : ∀ i ∈ B, ∑ j ∈ B, a i ^ 2 * a j ^ 2 =
          ∑ j : ι, (if i ∈ B ∧ j ∈ B then a i ^ 2 * a j ^ 2 else 0) := fun i hi => by
        rw [← Finset.sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext j; simp [hi]
      calc ∑ i ∈ B, ∑ j ∈ B, a i ^ 2 * a j ^ 2
          = ∑ i ∈ B, ∑ j : ι, (if i ∈ B ∧ j ∈ B then a i ^ 2 * a j ^ 2 else 0) :=
            sum_congr rfl h1
        _ = ∑ i : ι, if i ∈ B then ∑ j : ι, (if i ∈ B ∧ j ∈ B then a i ^ 2 * a j ^ 2 else 0)
            else 0 := by rw [← Finset.sum_filter]; refine sum_congr (by ext; simp) fun _ _ => rfl
        _ = ∑ i : ι, ∑ j : ι, (if i ∈ B ∧ j ∈ B then a i ^ 2 * a j ^ 2 else 0) := by
            refine sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ B
            · simp [hi]
            · simp [hi]
    calc ∑ B, w B * (∑ i ∈ B, a i ^ 2) ^ 2
        = ∑ B, ∑ i : ι, ∑ j : ι,
            (if i ∈ B ∧ j ∈ B then w B * (a i ^ 2 * a j ^ 2) else 0) := by
          refine sum_congr rfl fun B _ => ?_
          rw [hexp B, mul_sum]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          refine sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = ∑ i : ι, ∑ j : ι, (∑ B : Finset ι with i ∈ B ∧ j ∈ B, w B) * (a i ^ 2 * a j ^ 2) := by
          rw [Finset.sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine sum_congr rfl fun B _ => by split_ifs <;> simp
      _ = ∑ i : ι, ∑ j : ι, (if i = j then ρ * a i ^ 4 else ρ ^ 2 * (a i ^ 2 * a j ^ 2)) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte]
            have hmem : ∑ B : Finset ι with i ∈ B ∧ i ∈ B, w B = ρ := by
              convert bern_weight_sum_mem ρ i using 2; ext B; simp
            rw [hmem]; ring
          · simp only [hij, ↓reduceIte]
            rw [show ∑ B : Finset ι with i ∈ B ∧ j ∈ B, w B = ρ ^ 2 from
              bern_weight_sum_mem_pair ρ hij]
      _ = ∑ i : ι, ∑ j : ι, (ρ ^ 2 * (a i ^ 2 * a j ^ 2) +
            if i = j then ρ * (1 - ρ) * a i ^ 4 else 0) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]; ring
          · simp [hij]
      _ = ρ ^ 2 * (∑ i, a i ^ 2) * (∑ j, a j ^ 2) + ρ * (1 - ρ) * ∑ i, a i ^ 4 := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine sum_congr rfl fun j _ => by ring
          · rw [Finset.mul_sum]
            refine sum_congr rfl fun i _ => ?_
            simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      _ = ρ ^ 2 + ρ * (1 - ρ) * ∑ i, a i ^ 4 := by rw [ha]; ring
  calc ∑ B, w B * ((∑ i ∈ B, a i ^ 2) - ρ) ^ 2
      = ∑ B, w B * (∑ i ∈ B, a i ^ 2) ^ 2 - 2 * ρ * ∑ B, w B * (∑ i ∈ B, a i ^ 2) +
          ρ ^ 2 * ∑ B, w B := by
        rw [mul_sum, mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine sum_congr rfl fun B _ => by ring
    _ = ρ * (1 - ρ) * ∑ i, a i ^ 4 := by rw [hsq, hmean, hsum1]; ring

/-! ### Main Noise Stability Comparison for Positive `ρ ∈ (0, 1)` -/

/-- Helper comparing `g_B u = 𝔼_v[ltf a θ (u_B, v_{Bᶜ})]` with `2 Φ((s - θ)/√q_B) - 1`. -/
private lemma inner_expect_sq_sub_gaussNoiseIntegrand_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ha_inf : ∀ i, |a i| ≤ ε) (θ : ℝ)
    (B : Finset ι) (hq : 0 < ∑ i ∈ Bᶜ, a i ^ 2) (u : ι → Bool) :
    let q := ∑ i ∈ Bᶜ, a i ^ 2
    let s := ∑ i ∈ B, a i * signVal (u i)
    |(𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) ^ 2 -
        gaussNoiseIntegrand q θ s| ≤ 40 * ε / √q := by
  intro q s
  have hsq : 0 < √q := Real.sqrt_pos.mpr hq
  let aC : {i // i ∈ Bᶜ} → ℝ := fun i => a i.1
  have hnorm_aC : ellPNorm 2 aC = √q := by
    rw [ellPNorm_two]
    congr 1
    exact Finset.sum_coe_sort Bᶜ (fun i => a i ^ 2)
  have haC_pos : 0 < ellPNorm 2 aC := by rwa [hnorm_aC]
  have hg_eq : 𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i) =
      2 * (dens {w : {i // i ∈ Bᶜ} → Bool | ∑ i, aC i * signVal (w i) ≤ s - θ} : ℝ) - 1 := by
    have he_sum (v : ι → Bool) :
        ∑ i, a i * signVal (if i ∈ B then u i else v i) =
          s + ∑ i : {i // i ∈ Bᶜ}, aC i * signVal (v i.1) := by
      rw [← Finset.sum_add_sum_compl B (f := fun i => a i * signVal (if i ∈ B then u i else v i))]
      congr 1
      · refine sum_congr rfl fun i hi => by simp [hi]
      · rw [← Finset.sum_coe_sort Bᶜ (fun i => a i * signVal (if i ∈ B then u i else v i))]
        refine sum_congr rfl fun i _ => ?_
        have hni : i.1 ∉ B := Finset.mem_compl.mp i.2
        simp [hni, aC]
    have hsplit : 𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i) =
        𝔼 w : {i // i ∈ Bᶜ} → Bool, sgn (s + ∑ i, aC i * signVal (w i) - θ) := by
      simp_rw [ltf, he_sum]
      convert Fintype.expect_restrict_coordinates (p := fun i => i ∈ Bᶜ)
        (fun w => sgn (s + ∑ i : {i // i ∈ Bᶜ}, aC i * signVal (w i) - θ)) using 1
      exact Finset.expect_congr (by ext; simp) fun _ _ => rfl
    rw [hsplit, ← Fintype.expect_comp_not]
    have hpt (w : {i // i ∈ Bᶜ} → Bool) :
        sgn (s + ∑ i, aC i * signVal (!w i) - θ) =
          2 * (if ∑ i, aC i * signVal (w i) ≤ s - θ then (1 : ℝ) else 0) - 1 := by
      have hneg : ∑ i, aC i * signVal (!w i) = -(∑ i, aC i * signVal (w i)) := by
        simp [signVal_not, Finset.sum_neg_distrib]
      rw [hneg]
      split_ifs with hle
      · rw [sgn_of_nonneg (by linarith)]; norm_num
      · rw [sgn_of_neg (by linarith)]; norm_num
    simp_rw [hpt, Finset.expect_sub_distrib, ← Finset.mul_expect,
      Finset.expect_const Finset.univ_nonempty, Fintype.expect_boole]
  have hbe := berryEsseen_rademacher aC haC_pos (s - θ)
  rw [hnorm_aC] at hbe
  have h3_le : ellPNorm 3 aC ^ 3 / (√q) ^ 3 ≤ ε / √q := by
    rw [ellPNorm_three_pow_three, div_le_div_iff₀ (by positivity) hsq]
    have hsum3 : ∑ i : {i // i ∈ Bᶜ}, |aC i| ^ 3 ≤ ε * q := by
      calc ∑ i : {i // i ∈ Bᶜ}, |aC i| ^ 3
          = ∑ i : {i // i ∈ Bᶜ}, |a i.1| * a i.1 ^ 2 := by
            refine sum_congr rfl fun i _ => ?_; rw [← sq_abs (a i.1)]; ring
        _ ≤ ∑ i : {i // i ∈ Bᶜ}, ε * a i.1 ^ 2 := sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (ha_inf i.1) (sq_nonneg _)
        _ = ε * q := by rw [← mul_sum, Finset.sum_coe_sort Bᶜ (fun i => a i ^ 2)]
    calc (∑ i : {i // i ∈ Bᶜ}, |aC i| ^ 3) * √q ≤ (ε * q) * √q :=
          mul_le_mul_of_nonneg_right hsum3 hsq.le
      _ = ε * (√q) ^ 3 := by
          have : (√q) ^ 3 = q * √q := by rw [pow_succ, Real.sq_sqrt hq.le]
          rw [this]; ring
  have hdiff1 : |(𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) -
      (2 * Φ ((s - θ) / √q) - 1)| ≤ 20 * ε / √q := by
    rw [hg_eq]
    have : (2 * (dens {w : {i // i ∈ Bᶜ} → Bool | ∑ i, aC i * signVal (w i) ≤ s - θ} : ℝ) - 1) -
        (2 * Φ ((s - θ) / √q) - 1) =
        2 * ((dens {w : {i // i ∈ Bᶜ} → Bool | ∑ i, aC i * signVal (w i) ≤ s - θ} : ℝ) -
          Φ ((s - θ) / √q)) := by ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |(dens {w : {i // i ∈ Bᶜ} → Bool | ∑ i, aC i * signVal (w i) ≤ s - θ} : ℝ) -
          Φ ((s - θ) / √q)|
        ≤ 2 * (10 * (ellPNorm 3 aC ^ 3 / (√q) ^ 3)) := by gcongr
      _ ≤ 2 * (10 * (ε / √q)) := by gcongr
      _ = 20 * ε / √q := by ring
  have hbd1 : |𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)| ≤ 1 := by
    calc |𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)|
        ≤ 𝔼 v : ι → Bool, |ltf a θ (fun i => if i ∈ B then u i else v i)| :=
          abs_expect_le_expect_abs _
      _ = 1 := by simp [abs_ltf]
  have hbd2 : |2 * Φ ((s - θ) / √q) - 1| ≤ 1 := abs_two_mul_cdf_std_sub_one_le _
  rw [gaussNoiseIntegrand_eq]
  have hsq_diff : (𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) ^ 2 -
      (2 * Φ ((s - θ) / √q) - 1) ^ 2 =
      ((𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) -
        (2 * Φ ((s - θ) / √q) - 1)) *
      ((𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) +
        (2 * Φ ((s - θ) / √q) - 1)) := by ring
  rw [hsq_diff, abs_mul]
  calc |(𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) -
        (2 * Φ ((s - θ) / √q) - 1)| *
        |(𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) +
          (2 * Φ ((s - θ) / √q) - 1)|
      ≤ (20 * ε / √q) * 2 :=
        mul_le_mul hdiff1 ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
    _ = 40 * ε / √q := by ring

/-- Core comparison between `noiseStability ρ (ltf a θ)` and the averaged Gaussian noise
integrand for `ρ ∈ (0, 1)`. -/
private lemma noiseStability_ltf_pos_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε ρ : ℝ} (hε : 0 ≤ ε) (ha2 : ∑ i, a i ^ 2 = 1) (ha_inf : ∀ i, |a i| ≤ ε)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (θ : ℝ) :
    (noiseStability ρ (ltf a θ) - (2 * Φ (-θ) - 1) ^ 2 ≤
      2 / π * arcsin ρ + 160 * (ε / √(1 - ρ ^ 2))) ∧
    (θ = 0 → |noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ| ≤ 160 * (ε / √(1 - ρ ^ 2))) := by
  have h1mρ : 0 < 1 - ρ := by linarith
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsq1mρ2 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1mρ2
  by_cases hbig : 1 / 8 ≤ ε / √(1 - ρ ^ 2)
  · have hns_le : noiseStability ρ (ltf a θ) ≤ 1 := by
      calc noiseStability ρ (ltf a θ) ≤ 𝔼 x : ι → Bool, ltf a θ x ^ 2 :=
            noiseStability_le_expect_sq (abs_le.mpr ⟨by linarith, hρ1.le⟩) _
        _ = 1 := by simp [ltf_sq]
    have harc_nn : 0 ≤ 2 / π * arcsin ρ :=
      mul_nonneg (by positivity) (arcsin_nonneg.mpr hρ0.le)
    have harc_le : 2 / π * arcsin ρ ≤ 1 := by
      have hle : arcsin ρ ≤ π / 2 := arcsin_le_pi_div_two ρ
      have hπ : 0 < π := Real.pi_pos
      rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by field_simp)
    refine ⟨by nlinarith [sq_nonneg (2 * Φ (-θ) - 1)], fun _ => ?_⟩
    rw [abs_le]
    have hns0_le : noiseStability ρ (ltf a 0) ≤ 1 := by
      calc noiseStability ρ (ltf a 0) ≤ 𝔼 x : ι → Bool, ltf a 0 x ^ 2 :=
            noiseStability_le_expect_sq (abs_le.mpr ⟨by linarith, hρ1.le⟩) _
        _ = 1 := by simp [ltf_sq]
    have hns0_ge : 0 ≤ noiseStability ρ (ltf a 0) := by
      rw [noiseStability_eq_sum]
      exact sum_nonneg fun S _ => mul_nonneg (pow_nonneg hρ0.le _) (sq_nonneg _)
    constructor <;> linarith
  push Not at hbig
  set w : Finset ι → ℝ := fun B => ρ ^ #B * (1 - ρ) ^ (Fintype.card ι - #B)
  have hw_nn (B : Finset ι) : 0 ≤ w B := mul_nonneg (pow_nonneg hρ0.le _) (pow_nonneg h1mρ.le _)
  have hw_sum : ∑ B : Finset ι, w B = 1 := bern_weight_sum_one ρ
  set pB : Finset ι → ℝ := fun B => ∑ i ∈ B, a i ^ 2
  set qB : Finset ι → ℝ := fun B => ∑ i ∈ Bᶜ, a i ^ 2
  have hpq (B : Finset ι) : pB B + qB B = 1 := by
    simp only [pB, qB]; rw [Finset.sum_add_sum_compl, ha2]
  have hpB_nn (B : Finset ι) : 0 ≤ pB B := sum_nonneg fun _ _ => sq_nonneg _
  have hvar : ∑ B : Finset ι, w B * (pB B - ρ) ^ 2 ≤ ρ * (1 - ρ) * ε ^ 2 := by
    rw [bern_variance_subset_weight ρ a ha2]
    gcongr
    calc ∑ i, a i ^ 4 = ∑ i, a i ^ 2 * a i ^ 2 := by refine sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, ε ^ 2 * a i ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (a i)]; exact pow_le_pow_left₀ (abs_nonneg _) (ha_inf i) 2
      _ = ε ^ 2 := by rw [← mul_sum, ha2, mul_one]
  set G : Finset (Finset ι) := univ.filter fun B => |pB B - ρ| ≤ (1 - ρ) / 2
  have hGc_prob : ∑ B ∈ Gᶜ, w B ≤ ε / √(1 - ρ ^ 2) := by
    have hmarkov : ((1 - ρ) / 2) ^ 2 * ∑ B ∈ Gᶜ, w B ≤ ∑ B, w B * (pB B - ρ) ^ 2 := by
      rw [mul_sum]
      calc ∑ B ∈ Gᶜ, ((1 - ρ) / 2) ^ 2 * w B
          ≤ ∑ B ∈ Gᶜ, w B * (pB B - ρ) ^ 2 := by
            refine sum_le_sum fun B hB => ?_
            simp only [G, mem_compl, mem_filter, mem_univ, true_and, not_le] at hB
            have hsq : ((1 - ρ) / 2) ^ 2 ≤ (pB B - ρ) ^ 2 := by
              rw [← sq_abs (pB B - ρ)]
              exact pow_le_pow_left₀ (by positivity) hB.le 2
            nlinarith [hw_nn B]
        _ ≤ ∑ B : Finset ι, w B * (pB B - ρ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun B => mul_nonneg (hw_nn B) (sq_nonneg _)
    have h1 : ∑ B ∈ Gᶜ, w B ≤ 4 * ρ * ε ^ 2 / (1 - ρ) := by
      rw [le_div_iff₀ h1mρ]
      nlinarith
    have h2 : 4 * ρ * ε ^ 2 / (1 - ρ) = 4 * ρ * (1 + ρ) * (ε / √(1 - ρ ^ 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt h1mρ2.le]
      have hfac : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      rw [hfac]; field_simp
    have h3 : 4 * ρ * (1 + ρ) * (ε / √(1 - ρ ^ 2)) ^ 2 ≤ ε / √(1 - ρ ^ 2) := by
      have h4 : 4 * ρ * (1 + ρ) ≤ 8 := by nlinarith
      have he : 0 ≤ ε / √(1 - ρ ^ 2) := by positivity
      nlinarith
    linarith
  have hmean_abs : ∑ B : Finset ι, w B * |pB B - ρ| ≤ ε := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := univ)
      (f := fun B => √(w B)) (g := fun B => √(w B) * |pB B - ρ|)
    have hLHS : ∑ B : Finset ι, √(w B) * (√(w B) * |pB B - ρ|) =
        ∑ B : Finset ι, w B * |pB B - ρ| := by
      refine sum_congr rfl fun B _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hw_nn B)]
    have hR1 : ∑ B : Finset ι, √(w B) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hw_nn _)]; exact hw_sum
    have hR2 : ∑ B : Finset ι, (√(w B) * |pB B - ρ|) ^ 2 =
        ∑ B : Finset ι, w B * (pB B - ρ) ^ 2 := by
      refine sum_congr rfl fun B _ => ?_
      rw [mul_pow, Real.sq_sqrt (hw_nn _), sq_abs]
    rw [hLHS, hR1, hR2, one_mul] at hcs
    have hsq : (∑ B : Finset ι, w B * |pB B - ρ|) ^ 2 ≤ ε ^ 2 := by
      calc (∑ B : Finset ι, w B * |pB B - ρ|) ^ 2
          ≤ ρ * (1 - ρ) * ε ^ 2 := hcs.trans hvar
        _ ≤ 1 * ε ^ 2 := by
            have : ρ * (1 - ρ) ≤ 1 := by nlinarith
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = ε ^ 2 := one_mul _
    nlinarith [sum_nonneg fun B (_ : B ∈ univ) => mul_nonneg (hw_nn B) (abs_nonneg (pB B - ρ))]
  let termDisc : Finset ι → ℝ := fun B =>
    𝔼 u : ι → Bool, (𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) ^ 2
  let termGauss : Finset ι → ℝ := fun B =>
    ∫ z, gaussNoiseIntegrand (qB B) θ (√(pB B) * z) ∂gaussianReal 0 1
  have htermDisc_le1 (B : Finset ι) : 0 ≤ termDisc B ∧ termDisc B ≤ 1 := by
    constructor
    · exact Finset.expect_nonneg fun _ _ => sq_nonneg _
    · refine expect_le_const_of_forall fun u => ?_
      have h1 : |𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)| ≤ 1 := by
        calc |𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)|
            ≤ 𝔼 v : ι → Bool, |ltf a θ (fun i => if i ∈ B then u i else v i)| :=
              abs_expect_le_expect_abs _
          _ = 1 := by simp [abs_ltf]
      have h1' := abs_le.mp h1
      nlinarith
  have hgood_err (B : Finset ι) (hB : B ∈ G) :
      |termDisc B - termGauss B| ≤ 134 * (ε / √(1 - ρ ^ 2)) := by
    simp only [G, mem_filter, mem_univ, true_and] at hB
    have hq_ge : (1 - ρ) / 2 ≤ qB B := by
      have := (abs_le.mp hB).2; linarith [hpq B]
    have hq_pos : 0 < qB B := by linarith
    have hstep1 : |termDisc B -
        𝔼 u : ι → Bool, gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i))| ≤
        40 * ε / √(qB B) := by
      simp only [termDisc, ← Finset.expect_sub_distrib]
      calc |𝔼 u : ι → Bool, ((𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) ^ 2 -
            gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i)))|
          ≤ 𝔼 u : ι → Bool, |(𝔼 v : ι → Bool, ltf a θ (fun i => if i ∈ B then u i else v i)) ^ 2 -
              gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i))| :=
            abs_expect_le_expect_abs _
        _ ≤ 40 * ε / √(qB B) := expect_le_const_of_forall fun u =>
            inner_expect_sq_sub_gaussNoiseIntegrand_le a hε ha_inf θ B hq_pos u
    have hstep1_bound : 40 * ε / √(qB B) ≤ 80 * (ε / √(1 - ρ ^ 2)) := by
      have h1 : √(1 - ρ ^ 2) / 2 ≤ √(qB B) := by
        have hsq : (1 - ρ ^ 2) / 4 ≤ qB B := by
          have : (1 - ρ ^ 2) / 4 = (1 + ρ) / 2 * ((1 - ρ) / 2) := by ring
          rw [this]
          have : (1 + ρ) / 2 ≤ 1 := by linarith
          nlinarith
        calc √(1 - ρ ^ 2) / 2 = √((1 - ρ ^ 2) / 4) := by
              rw [Real.sqrt_div h1mρ2.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
          _ ≤ √(qB B) := Real.sqrt_le_sqrt hsq
      rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hq_pos) hsq1mρ2]
      nlinarith
    let aB : {i // i ∈ B} → ℝ := fun i => a i.1
    have hpB_eq : ∑ i : {i // i ∈ B}, aB i ^ 2 = pB B :=
      Finset.sum_coe_sort B (fun i => a i ^ 2)
    have hred : 𝔼 u : ι → Bool, gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i)) =
        𝔼 w : {i // i ∈ B} → Bool, gaussNoiseIntegrand (qB B) θ (∑ i, aB i * signVal (w i)) := by
      have hsum_eq (u : ι → Bool) :
          ∑ i ∈ B, a i * signVal (u i) = ∑ i : {i // i ∈ B}, aB i * signVal (u i.1) :=
        (Finset.sum_coe_sort B (fun i => a i * signVal (u i))).symm
      simp_rw [hsum_eq]
      convert Fintype.expect_restrict_coordinates (p := fun i => i ∈ B)
        (fun w => gaussNoiseIntegrand (qB B) θ (∑ i : {i // i ∈ B}, aB i * signVal (w i)))
        using 1
      exact Finset.expect_congr (by ext; simp) fun _ _ => rfl
    have hstep2 : |𝔼 u : ι → Bool, gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i)) -
        termGauss B| ≤ 54 * ε := by
      rw [hred]
      rcases le_or_gt (1 / 2 : ℝ) (pB B) with hbig_p | hsmall_p
      · have h := abs_expect_gaussNoiseIntegrand_sub_of_p_ge_half aB hε (fun i => ha_inf i.1)
          (by rwa [hpB_eq]) hq_pos θ
        rw [hpB_eq] at h
        exact h.trans (by linarith)
      · have hq_half : 1 / 2 ≤ qB B := by linarith [hpq B]
        have h := abs_expect_gaussNoiseIntegrand_sub_of_q_ge_half aB (fun i => ha_inf i.1)
          hq_half θ
        rw [hpB_eq] at h
        have hp_le1 : pB B ≤ 1 := by linarith [hpq B]
        exact h.trans (by nlinarith)
    have hε_le : ε ≤ ε / √(1 - ρ ^ 2) := by
      have h1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
      exact (le_div_iff₀ hsq1mρ2).mpr (by nlinarith)
    calc |termDisc B - termGauss B|
        ≤ |termDisc B -
            𝔼 u : ι → Bool, gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i))| +
          |𝔼 u : ι → Bool, gaussNoiseIntegrand (qB B) θ (∑ i ∈ B, a i * signVal (u i)) -
            termGauss B| := abs_sub_le _ _ _
      _ ≤ 80 * (ε / √(1 - ρ ^ 2)) + 54 * (ε / √(1 - ρ ^ 2)) := by linarith
      _ = 134 * (ε / √(1 - ρ ^ 2)) := by ring
  have harcsin_diff (B : Finset ι) (hB : B ∈ G) :
      |2 / π * arcsin (pB B) - 2 / π * arcsin ρ| ≤ 2 / √(1 - ρ ^ 2) * |pB B - ρ| := by
    simp only [G, mem_filter, mem_univ, true_and] at hB
    set u := min (pB B) ρ
    set v := max (pB B) ρ
    have hu0 : 0 ≤ u := le_min (hpB_nn B) hρ0.le
    have hv1 : v ≤ (1 + ρ) / 2 := max_le (by linarith [(abs_le.mp hB).2]) (by linarith)
    have hderiv_le : ∀ t ∈ Set.Icc u v, ‖deriv arcsin t‖ ≤ 2 / √(1 - ρ ^ 2) := by
      intro t ht
      have ht0 : 0 ≤ t := hu0.trans ht.1
      have ht1 : t ≤ (1 + ρ) / 2 := ht.2.trans hv1
      have h1mt2 : (1 - ρ ^ 2) / 4 ≤ 1 - t ^ 2 := by
        have h1mt : (1 - ρ) / 2 ≤ 1 - t := by linarith
        have h1pt : 1 ≤ 1 + t := by linarith
        have h1 : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
        have h2 : (1 - ρ ^ 2) / 4 = (1 - ρ) / 2 * ((1 + ρ) / 2) := by ring
        rw [h1, h2]; nlinarith
      have h1mt2_pos : 0 < 1 - t ^ 2 := by linarith
      rw [Real.deriv_arcsin]; dsimp only []
      rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr h1mt2_pos))]
      rw [one_div, inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr h1mt2_pos)]
      have hsq : √(1 - ρ ^ 2) / 2 ≤ √(1 - t ^ 2) := by
        calc √(1 - ρ ^ 2) / 2 = √((1 - ρ ^ 2) / 4) := by
              rw [Real.sqrt_div h1mρ2.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
          _ ≤ √(1 - t ^ 2) := Real.sqrt_le_sqrt h1mt2
      rw [div_mul_eq_mul_div, one_le_div hsq1mρ2]; linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc u v)
      (f := arcsin) (C := 2 / √(1 - ρ ^ 2))
      (fun t ht => (Real.hasDerivAt_arcsin (by linarith [hu0.trans ht.1])
        (by linarith [ht.2.trans hv1])).differentiableAt)
      hderiv_le (convex_Icc u v) ⟨min_le_right _ _, le_max_right _ _⟩
      ⟨min_le_left _ _, le_max_left _ _⟩
    simp only [Real.norm_eq_abs] at hmvt
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / π)]
    have h2π : 2 / π ≤ 1 := (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    calc 2 / π * |arcsin (pB B) - arcsin ρ|
        ≤ 1 * (2 / √(1 - ρ ^ 2) * |pB B - ρ|) :=
          mul_le_mul h2π hmvt (abs_nonneg _) zero_le_one
      _ = 2 / √(1 - ρ ^ 2) * |pB B - ρ| := one_mul _
  have hgauss_le (B : Finset ι) (hB : B ∈ G) :
      termGauss B - (2 * Φ (-θ) - 1) ^ 2 ≤ 2 / π * arcsin (pB B) := by
    simp only [G, mem_filter, mem_univ, true_and] at hB
    have hq_pos : 0 < qB B := by linarith [(abs_le.mp hB).2, hpq B]
    have hp_lt1 : pB B < 1 := by linarith [hpq B]
    rcases (hpB_nn B).eq_or_lt with hp0 | hp_pos
    · have hq1 : qB B = 1 := by linarith [hpq B]
      simp only [termGauss, ← hp0, hq1, Real.sqrt_zero, zero_mul, integral_const, probReal_univ,
        one_smul, gaussNoiseIntegrand_eq, Real.sqrt_one, zero_sub, div_one, Real.arcsin_zero,
        mul_zero, sub_self, le_refl]
    · have hq_eq : qB B = 1 - pB B := by linarith [hpq B]
      simpa only [termGauss, hq_eq] using integral_gaussNoiseIntegrand_sub_le hp_pos hp_lt1 θ
  have hgauss_zero (B : Finset ι) (hB : B ∈ G) (hθ : θ = 0) :
      termGauss B = 2 / π * arcsin (pB B) := by
    subst hθ
    simp only [G, mem_filter, mem_univ, true_and] at hB
    have hp_lt1 : pB B < 1 := by linarith [(abs_le.mp hB).2, hpq B]
    rcases (hpB_nn B).eq_or_lt with hp0 | hp_pos
    · have hq1 : qB B = 1 := by linarith [hpq B]
      have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
        simpa using cdf_gaussianReal_zero_zero (v := 1) one_ne_zero
      simp [termGauss, ← hp0, hq1, gaussNoiseIntegrand_eq, hΦ0]
    · have hq_eq : qB B = 1 - pB B := by linarith [hpq B]
      simpa only [termGauss, hq_eq] using integral_gaussNoiseIntegrand_zero hp_pos hp_lt1
  have hns_eq : noiseStability ρ (ltf a θ) = ∑ B : Finset ι, w B * termDisc B :=
    noiseStability_eq_coin_cond ρ (ltf a θ)
  have hsum_arc_diff : ∑ B ∈ G, w B * |2 / π * arcsin (pB B) - 2 / π * arcsin ρ| ≤
      2 * (ε / √(1 - ρ ^ 2)) := by
    calc ∑ B ∈ G, w B * |2 / π * arcsin (pB B) - 2 / π * arcsin ρ|
        ≤ ∑ B ∈ G, w B * (2 / √(1 - ρ ^ 2) * |pB B - ρ|) :=
          sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (harcsin_diff B hB) (hw_nn B)
      _ ≤ ∑ B : Finset ι, w B * (2 / √(1 - ρ ^ 2) * |pB B - ρ|) :=
          Finset.sum_le_univ_sum_of_nonneg fun B =>
            mul_nonneg (hw_nn B) (mul_nonneg (by positivity) (abs_nonneg _))
      _ = 2 / √(1 - ρ ^ 2) * ∑ B : Finset ι, w B * |pB B - ρ| := by
          rw [mul_sum]; refine sum_congr rfl fun B _ => by ring
      _ ≤ 2 / √(1 - ρ ^ 2) * ε := mul_le_mul_of_nonneg_left hmean_abs (by positivity)
      _ = 2 * (ε / √(1 - ρ ^ 2)) := by ring
  have hsum_good_err : ∑ B ∈ G, w B * |termDisc B - termGauss B| ≤
      134 * (ε / √(1 - ρ ^ 2)) := by
    calc ∑ B ∈ G, w B * |termDisc B - termGauss B|
        ≤ ∑ B ∈ G, w B * (134 * (ε / √(1 - ρ ^ 2))) :=
          sum_le_sum fun B hB => mul_le_mul_of_nonneg_left (hgood_err B hB) (hw_nn B)
      _ = (∑ B ∈ G, w B) * (134 * (ε / √(1 - ρ ^ 2))) := (sum_mul _ _ _).symm
      _ ≤ 1 * (134 * (ε / √(1 - ρ ^ 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← hw_sum]
          exact Finset.sum_le_univ_sum_of_nonneg hw_nn
      _ = 134 * (ε / √(1 - ρ ^ 2)) := one_mul _
  have harc_nn : 0 ≤ 2 / π * arcsin ρ :=
    mul_nonneg (by positivity) (arcsin_nonneg.mpr hρ0.le)
  have harc_le1 : 2 / π * arcsin ρ ≤ 1 := by
    have hle : arcsin ρ ≤ π / 2 := arcsin_le_pi_div_two ρ
    have hπ : 0 < π := Real.pi_pos
    rw [mul_comm]; exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by field_simp)
  constructor
  · rw [hns_eq]
    have hsplit : ∑ B : Finset ι, w B * termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ =
        ∑ B ∈ G, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ) +
        ∑ B ∈ Gᶜ, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ) := by
      have h1 : (2 * Φ (-θ) - 1) ^ 2 + 2 / π * arcsin ρ =
          ∑ B : Finset ι, w B * ((2 * Φ (-θ) - 1) ^ 2 + 2 / π * arcsin ρ) := by
        rw [← sum_mul, hw_sum, one_mul]
      calc ∑ B : Finset ι, w B * termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ
          = ∑ B : Finset ι, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ) := by
            have : ∑ B : Finset ι, w B * termDisc B - ((2 * Φ (-θ) - 1) ^ 2 + 2 / π * arcsin ρ) =
                ∑ B : Finset ι, (w B * termDisc B -
                  w B * ((2 * Φ (-θ) - 1) ^ 2 + 2 / π * arcsin ρ)) := by
              rw [Finset.sum_sub_distrib, ← h1]
            rw [show ∑ B : Finset ι, w B * termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ =
              ∑ B : Finset ι, w B * termDisc B - ((2 * Φ (-θ) - 1) ^ 2 + 2 / π * arcsin ρ) by ring,
              this]
            refine sum_congr rfl fun B _ => by ring
        _ = _ := (Finset.sum_add_sum_compl G _).symm
    have hG_part : ∑ B ∈ G, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ) ≤
        136 * (ε / √(1 - ρ ^ 2)) := by
      calc ∑ B ∈ G, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ)
          ≤ ∑ B ∈ G, w B * (|termDisc B - termGauss B| +
              |2 / π * arcsin (pB B) - 2 / π * arcsin ρ|) := by
            refine sum_le_sum fun B hB => mul_le_mul_of_nonneg_left ?_ (hw_nn B)
            have h1 := hgauss_le B hB
            have h2 := le_abs_self (termDisc B - termGauss B)
            have h3 := le_abs_self (2 / π * arcsin (pB B) - 2 / π * arcsin ρ)
            linarith
        _ = ∑ B ∈ G, w B * |termDisc B - termGauss B| +
            ∑ B ∈ G, w B * |2 / π * arcsin (pB B) - 2 / π * arcsin ρ| := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ 136 * (ε / √(1 - ρ ^ 2)) := by linarith
    have hGc_part : ∑ B ∈ Gᶜ, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ) ≤
        ε / √(1 - ρ ^ 2) := by
      calc ∑ B ∈ Gᶜ, w B * (termDisc B - (2 * Φ (-θ) - 1) ^ 2 - 2 / π * arcsin ρ)
          ≤ ∑ B ∈ Gᶜ, w B * 1 := by
            refine sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_ (hw_nn B)
            linarith [(htermDisc_le1 B).2, sq_nonneg (2 * Φ (-θ) - 1)]
        _ = ∑ B ∈ Gᶜ, w B := by simp
        _ ≤ ε / √(1 - ρ ^ 2) := hGc_prob
    have hε0 : 0 ≤ ε / √(1 - ρ ^ 2) := by positivity
    linarith
  · intro hθ
    subst hθ
    rw [hns_eq]
    have hsplit : ∑ B : Finset ι, w B * termDisc B - 2 / π * arcsin ρ =
        ∑ B ∈ G, w B * (termDisc B - 2 / π * arcsin ρ) +
        ∑ B ∈ Gᶜ, w B * (termDisc B - 2 / π * arcsin ρ) := by
      have h1 : 2 / π * arcsin ρ = ∑ B : Finset ι, w B * (2 / π * arcsin ρ) := by
        rw [← sum_mul, hw_sum, one_mul]
      calc ∑ B : Finset ι, w B * termDisc B - 2 / π * arcsin ρ
          = ∑ B : Finset ι, w B * (termDisc B - 2 / π * arcsin ρ) := by
            conv_lhs => rw [h1]
            rw [← Finset.sum_sub_distrib]
            refine sum_congr rfl fun B _ => by ring
        _ = _ := (Finset.sum_add_sum_compl G _).symm
    rw [hsplit]
    have hG_abs : |∑ B ∈ G, w B * (termDisc B - 2 / π * arcsin ρ)| ≤
        136 * (ε / √(1 - ρ ^ 2)) := by
      calc |∑ B ∈ G, w B * (termDisc B - 2 / π * arcsin ρ)|
          ≤ ∑ B ∈ G, |w B * (termDisc B - 2 / π * arcsin ρ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ B ∈ G, w B * (|termDisc B - termGauss B| +
              |2 / π * arcsin (pB B) - 2 / π * arcsin ρ|) := by
            refine sum_le_sum fun B hB => ?_
            rw [abs_mul, abs_of_nonneg (hw_nn B)]
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn B)
            rw [← hgauss_zero B hB rfl]
            exact abs_sub_le _ _ _
        _ = ∑ B ∈ G, w B * |termDisc B - termGauss B| +
            ∑ B ∈ G, w B * |2 / π * arcsin (pB B) - 2 / π * arcsin ρ| := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ 136 * (ε / √(1 - ρ ^ 2)) := by linarith
    have hGc_abs : |∑ B ∈ Gᶜ, w B * (termDisc B - 2 / π * arcsin ρ)| ≤
        ε / √(1 - ρ ^ 2) := by
      calc |∑ B ∈ Gᶜ, w B * (termDisc B - 2 / π * arcsin ρ)|
          ≤ ∑ B ∈ Gᶜ, |w B * (termDisc B - 2 / π * arcsin ρ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ B ∈ Gᶜ, w B := by
            refine sum_le_sum fun B _ => ?_
            rw [abs_mul, abs_of_nonneg (hw_nn B)]
            refine mul_le_of_le_one_right (hw_nn B) ?_
            rw [abs_le]
            constructor <;> linarith [(htermDisc_le1 B).1, (htermDisc_le1 B).2, harc_nn, harc_le1]
        _ ≤ ε / √(1 - ρ ^ 2) := hGc_prob
    have hε0 : 0 ≤ ε / √(1 - ρ ^ 2) := by positivity
    exact (abs_add_le _ _).trans (by linarith)

/-! ### Noise Operator `L^∞` Contraction & Negative `ρ` Symmetry -/

private lemma abs_noiseOp_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ M : ℝ} (hρ : -1 ≤ ρ) (hρ' : ρ ≤ 1) {g : (ι → Bool) → ℝ}
    (hg : ∀ x, |g x| ≤ M) (x : ι → Bool) : |noiseOp ρ g x| ≤ M := by
  rw [abs_le]
  constructor
  · have h1 := noiseOp_nonneg hρ hρ' (g := fun y => g y + M)
      (fun y => by linarith [(abs_le.mp (hg y)).1]) x
    rw [noiseOp_add, noiseOp_const] at h1; linarith
  · have h2 := noiseOp_nonneg hρ hρ' (g := fun y => M - g y)
      (fun y => by linarith [(abs_le.mp (hg y)).2]) x
    rw [noiseOp_sub, noiseOp_const] at h2; linarith

private lemma abs_noiseStability_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : -1 ≤ ρ) (hρ' : ρ ≤ 1) {f g : (ι → Bool) → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
    |noiseStability ρ f - noiseStability ρ g| ≤ 2 * 𝔼 x, |f x - g x| := by
  have heq : noiseStability ρ f - noiseStability ρ g =
      𝔼 x, (f x - g x) * noiseOp ρ (fun y => f y + g y) x := by
    have h1 : noiseStability ρ f = 𝔼 x, f x * noiseOp ρ f x := rfl
    have h2 : noiseStability ρ g = 𝔼 x, g x * noiseOp ρ g x := rfl
    have hcomm : 𝔼 x, f x * noiseOp ρ g x = 𝔼 x, g x * noiseOp ρ f x := by
      rw [expect_mul_noiseOp_comm]
      exact Finset.expect_congr rfl fun x _ => mul_comm _ _
    rw [h1, h2]
    have hpt (x : ι → Bool) : (f x - g x) * noiseOp ρ (fun y => f y + g y) x =
        (f x * noiseOp ρ f x - g x * noiseOp ρ g x) +
          (f x * noiseOp ρ g x - g x * noiseOp ρ f x) := by
      rw [noiseOp_add]; ring
    simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, hcomm, sub_self, add_zero]
  rw [heq]
  calc |𝔼 x, (f x - g x) * noiseOp ρ (fun y => f y + g y) x|
      ≤ 𝔼 x, |(f x - g x) * noiseOp ρ (fun y => f y + g y) x| :=
        abs_expect_le_expect_abs _
    _ ≤ 𝔼 x, |f x - g x| * 2 := by
        refine Finset.expect_le_expect fun x _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left
          (abs_noiseOp_le hρ hρ' (fun y => (abs_add_le _ _).trans (by linarith [hf y, hg y])) x)
          (abs_nonneg _)
    _ = 2 * 𝔼 x, |f x - g x| := by rw [← Finset.expect_mul, mul_comm]

private lemma arcsin_le_linear_cubic {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1 / 2) :
    arcsin ρ ≤ ρ + 10 * ρ ^ 3 := by
  let F : ℝ → ℝ := fun t => t + 10 * t ^ 3 - arcsin t
  have hF0 : F 0 = 0 := by simp [F]
  have hmono : MonotoneOn F (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) ?_ ?_ ?_
    · exact ((continuous_id.add ((continuous_pow 3).const_mul 10)).sub
        continuous_arcsin).continuousOn
    · intro t ht
      rw [interior_Icc] at ht
      exact (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul 10)).sub
        (Real.hasDerivAt_arcsin (by linarith [ht.1])
          (by linarith [ht.2]))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt F (1 + 30 * t ^ 2 - (√(1 - t ^ 2))⁻¹) t :=
        (((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).const_mul 10)).sub
          (Real.hasDerivAt_arcsin (by linarith [ht.1]) (by linarith [ht.2]))).congr_deriv
          (by norm_num; ring)
      rw [hd.deriv]
      have h1mt2 : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hsq_pos : 0 < √(1 - t ^ 2) := Real.sqrt_pos.mpr (by linarith)
      have hinv : (√(1 - t ^ 2))⁻¹ ≤ 1 + 30 * t ^ 2 := by
        rw [inv_le_iff_one_le_mul₀ hsq_pos]
        have hsq : 1 ≤ (1 + 30 * t ^ 2) ^ 2 * (1 - t ^ 2) := by
          have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
          have hfac : (1 + 30 * t ^ 2) ^ 2 * (1 - t ^ 2) - 1 =
              t ^ 2 * (59 + 840 * t ^ 2 - 900 * t ^ 4) := by ring
          have hinner : 0 ≤ 59 + 840 * t ^ 2 - 900 * t ^ 4 := by nlinarith [sq_nonneg t]
          nlinarith [sq_nonneg t]
        have h0 : 0 ≤ (1 + 30 * t ^ 2) * √(1 - t ^ 2) := by positivity
        nlinarith [Real.sq_sqrt (show 0 ≤ 1 - t ^ 2 by linarith),
          sq_nonneg ((1 + 30 * t ^ 2) * √(1 - t ^ 2) - 1)]
      linarith
  have := hmono ⟨le_rfl, by norm_num⟩ ⟨hρ0, hρ1⟩ hρ0
  simp only [F, hF0] at this; linarith

/-! ### Main Results: Theorem 2.11 and Shifted-LTF Level-1 Weight Bound -/

/-- **Two-sided noise stability of unbiased regular LTFs**: for `‖a‖_{ℓ_2} = 1`, `‖a‖_{ℓ_∞} ≤ ε`,
and any `ρ ∈ (-1, 1)`,
`|∑_{k ≥ 1} ρ^k W_k(ltf a 0) - (2/π) arcsin ρ| ≤ 400 · ε / √(1 - ρ²)`. -/
theorem ltf_noiseStability_abs_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε ρ : ℝ} (hε : 0 ≤ ε) (ha2 : ellPNorm 2 a = 1) (ha_inf : ellPNorm ⊤ a ≤ ε)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    |∑ k ∈ Finset.Icc 1 (Fintype.card ι), ρ ^ k * levelWeight k (ltf a 0) -
        2 / π * arcsin ρ| ≤ 400 * (ε / √(1 - ρ ^ 2)) := by
  have ha2_sum : ∑ i, a i ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ha2
    rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h
    exact h
  have ha_inf' : ∀ i, |a i| ≤ ε := abs_le_of_ellPNorm_top ha_inf
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hsq1mρ2 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.mpr h1mρ2
  have hε_le : ε ≤ ε / √(1 - ρ ^ 2) := by
    have h1 : √(1 - ρ ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith)
    exact (le_div_iff₀ hsq1mρ2).mpr (by nlinarith)
  have hsum_split : ∑ k ∈ Finset.Icc 1 (Fintype.card ι), ρ ^ k * levelWeight k (ltf a 0) =
      noiseStability ρ (ltf a 0) - levelWeight 0 (ltf a 0) := by
    rw [noiseStability_eq_sum_levelWeight, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
      pow_zero, one_mul]
    have hI : Finset.Ico 1 (Fintype.card ι + 1) = Finset.Icc 1 (Fintype.card ι) := by
      ext k; simp
    rw [hI]; ring
  have hzero_prob : (dens {x : ι → Bool | ∑ i, a i * signVal (x i) = 0} : ℝ) ≤ 20 * ε := by
    let S : (ι → Bool) → ℝ := fun x => ∑ i, a i * signVal (x i)
    have h1 : (dens {x : ι → Bool | S x = 0} : ℝ) =
        2 * (dens {x : ι → Bool | S x ≤ 0} : ℝ) - 1 := by
      have hge : (dens {x : ι → Bool | 0 ≤ S x} : ℝ) = (dens {x : ι → Bool | S x ≤ 0} : ℝ) := by
        rw [← Fintype.expect_boole, ← Fintype.expect_boole, ← Fintype.expect_comp_not]
        refine Finset.expect_congr rfl fun x _ => ?_
        have hneg : S (fun i => !x i) = -S x := by
          simp [S, signVal_not, Finset.sum_neg_distrib]
        simp [hneg]
      have hpt (x : ι → Bool) :
          (if S x = 0 then (1 : ℝ) else 0) =
            (if S x ≤ 0 then 1 else 0) + (if 0 ≤ S x then 1 else 0) - 1 := by
        rcases lt_trichotomy (S x) 0 with h | h | h
        · simp [h.ne, h.le, not_le.mpr h]
        · simp [h]
        · simp [h.ne', not_le.mpr h, h.le]
      rw [← Fintype.expect_boole]
      simp_rw [hpt, Finset.expect_sub_distrib, Finset.expect_add_distrib,
        Finset.expect_const Finset.univ_nonempty, Fintype.expect_boole]
      rw [hge]; ring
    have hbe := berryEsseen_rademacher a (by rw [ha2]; norm_num) 0
    have hΦ0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
      simpa using cdf_gaussianReal_zero_zero (v := 1) one_ne_zero
    rw [ha2, zero_div, one_pow, div_one, hΦ0] at hbe
    have h3 : ellPNorm 3 a ^ 3 ≤ ε := by
      rw [ellPNorm_three_pow_three]
      calc ∑ i, |a i| ^ 3 = ∑ i, |a i| * a i ^ 2 := by
            refine sum_congr rfl fun i _ => ?_; rw [← sq_abs (a i)]; ring
        _ ≤ ∑ i, ε * a i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_inf' i)
            (sq_nonneg _)
        _ = ε := by rw [← mul_sum, ha2_sum, mul_one]
    have hbd := (abs_le.mp hbe).2
    linarith
  have hW0_le : levelWeight 0 (ltf a 0) ≤ 20 * ε := by
    rw [levelWeight_zero]
    have hexp : 𝔼 x : ι → Bool, ltf a 0 x =
        (dens {x : ι → Bool | ∑ i, a i * signVal (x i) = 0} : ℝ) := by
      have hneg : 𝔼 x : ι → Bool, ltf a 0 x =
          𝔼 x : ι → Bool, sgn (-(∑ i, a i * signVal (x i))) := by
        rw [← Fintype.expect_comp_not]
        refine Finset.expect_congr rfl fun x _ => ?_
        have : ∑ i, a i * signVal (!x i) = -(∑ i, a i * signVal (x i)) := by
          simp [signVal_not, Finset.sum_neg_distrib]
        rw [ltf, sub_zero, this]
      have havg : 2 * 𝔼 x : ι → Bool, ltf a 0 x =
          𝔼 x : ι → Bool, (sgn (∑ i, a i * signVal (x i)) +
            sgn (-(∑ i, a i * signVal (x i)))) := by
        rw [Finset.expect_add_distrib, ← hneg]; simp [ltf, two_mul]
      have hpt (x : ι → Bool) :
          sgn (∑ i, a i * signVal (x i)) + sgn (-(∑ i, a i * signVal (x i))) =
            2 * (if ∑ i, a i * signVal (x i) = 0 then (1 : ℝ) else 0) := by
        by_cases h0 : ∑ i, a i * signVal (x i) = 0
        · simp [h0, sgn_of_nonneg le_rfl]; norm_num
        · simp [sgn_neg_of_ne_zero h0, h0]
      simp_rw [hpt, ← Finset.mul_expect, Fintype.expect_boole] at havg
      linarith
    rw [hexp]
    have hle1 : (dens {x : ι → Bool | ∑ i, a i * signVal (x i) = 0} : ℝ) ≤ 1 := by
      exact_mod_cast Finset.dens_le_one
    have hnn : 0 ≤ (dens {x : ι → Bool | ∑ i, a i * signVal (x i) = 0} : ℝ) := by positivity
    nlinarith
  rw [hsum_split]
  rcases lt_trichotomy ρ 0 with hρ_neg | rfl | hρ_pos
  · let f_odd : (ι → Bool) → ℝ := fun x =>
      let s := ∑ i, a i * signVal (x i)
      if 0 < s then 1 else if s < 0 then -1 else 0
    have hf_odd_bd (x : ι → Bool) : |f_odd x| ≤ 1 := by
      simp only [f_odd]; split_ifs <;> norm_num
    have hdiff_l1 : 𝔼 x : ι → Bool, |ltf a 0 x - f_odd x| =
        (dens {x : ι → Bool | ∑ i, a i * signVal (x i) = 0} : ℝ) := by
      rw [← Fintype.expect_boole]
      refine Finset.expect_congr rfl fun x _ => ?_
      simp only [ltf, sub_zero, f_odd]
      rcases lt_trichotomy (∑ i, a i * signVal (x i)) 0 with h | h | h
      · rw [sgn_of_neg h]; simp [not_lt.mpr h.le, h, h.ne]
      · rw [h, sgn_of_nonneg le_rfl]; simp
      · rw [sgn_of_nonneg h.le]; simp [h, h.ne']
    have hodd_neg : noiseStability ρ f_odd = -noiseStability (-ρ) f_odd := by
      have hfc_even (S : Finset ι) (hS : Even #S) : fourierCoeff f_odd S = 0 := by
        rw [fourierCoeff]
        have hneg : 𝔼 x : ι → Bool, f_odd x * chi ℝ S x =
            𝔼 x : ι → Bool, -(f_odd x * chi ℝ S x) := by
          rw [← Fintype.expect_comp_not (f := fun x => f_odd x * chi ℝ S x)]
          refine Finset.expect_congr rfl fun x _ => ?_
          have hs : ∑ i, a i * signVal (!x i) = -(∑ i, a i * signVal (x i)) := by
            simp [signVal_not, Finset.sum_neg_distrib]
          have hf_neg : f_odd (fun i => !x i) = -f_odd x := by
            simp only [f_odd, hs]
            rcases lt_trichotomy (∑ i, a i * signVal (x i)) 0 with h | h | h
            · simp [show 0 < -(∑ i, a i * signVal (x i)) by linarith, not_lt.mpr h.le, h]
            · simp [h]
            · simp [show ¬ 0 < -(∑ i, a i * signVal (x i)) by linarith,
                show -(∑ i, a i * signVal (x i)) < 0 by linarith, h]
          have hchi_neg : chi ℝ S (fun i => !x i) = chi ℝ S x := by
            simp only [chi]
            have hpt (i : ι) : ((-1 : ℝ) ^ (!x i).toNat) = -((-1 : ℝ) ^ (x i).toNat) := by
              cases x i <;> norm_num
            simp_rw [hpt, Finset.prod_neg, hS.neg_one_pow, one_mul]
          rw [hf_neg, hchi_neg]; ring
        rw [Finset.expect_neg_distrib] at hneg; linarith
      rw [noiseStability_eq_sum, noiseStability_eq_sum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun S _ => ?_
      by_cases hS : Even #S
      · rw [hfc_even S hS]; ring
      · have hodd : Odd #S := Nat.not_even_iff_odd.mp hS
        have hpow : (-ρ) ^ #S = -(ρ ^ #S) := by
          rw [neg_eq_neg_one_mul, mul_pow, hodd.neg_one_pow]; ring
        rw [hpow]; ring
    have hpos_approx := (noiseStability_ltf_pos_approx a hε ha2_sum ha_inf'
      (by linarith : 0 < -ρ) (by linarith : -ρ < 1) 0).2 rfl
    have h1 : |noiseStability ρ (ltf a 0) - noiseStability ρ f_odd| ≤ 40 * ε := by
      have := abs_noiseStability_sub_le (ρ := ρ) hρ1.le hρ2.le
        (fun x => (abs_ltf a 0 x).le) hf_odd_bd
      rw [hdiff_l1] at this; linarith
    have h2 : |noiseStability (-ρ) (ltf a 0) - noiseStability (-ρ) f_odd| ≤ 40 * ε := by
      have := abs_noiseStability_sub_le (ρ := -ρ) (by linarith) (by linarith)
        (fun x => (abs_ltf a 0 x).le) hf_odd_bd
      rw [hdiff_l1] at this; linarith
    have h3 : |noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ| ≤
        240 * (ε / √(1 - ρ ^ 2)) := by
      have harc_neg : 2 / π * arcsin (-ρ) = -(2 / π * arcsin ρ) := by
        rw [Real.arcsin_neg]; ring
      have hsq_eq : √(1 - (-ρ) ^ 2) = √(1 - ρ ^ 2) := by rw [neg_sq]
      rw [harc_neg, hsq_eq] at hpos_approx
      have htri : noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ =
          (noiseStability ρ (ltf a 0) - noiseStability ρ f_odd) +
          (noiseStability (-ρ) (ltf a 0) - noiseStability (-ρ) f_odd) -
          (noiseStability (-ρ) (ltf a 0) + 2 / π * arcsin ρ) := by
        rw [hodd_neg]; ring
      rw [htri]
      calc |(noiseStability ρ (ltf a 0) - noiseStability ρ f_odd) +
            (noiseStability (-ρ) (ltf a 0) - noiseStability (-ρ) f_odd) -
            (noiseStability (-ρ) (ltf a 0) + 2 / π * arcsin ρ)|
          ≤ |noiseStability ρ (ltf a 0) - noiseStability ρ f_odd| +
            |noiseStability (-ρ) (ltf a 0) - noiseStability (-ρ) f_odd| +
            |noiseStability (-ρ) (ltf a 0) - -(2 / π * arcsin ρ)| := by
            have := abs_sub ((noiseStability ρ (ltf a 0) - noiseStability ρ f_odd) +
              (noiseStability (-ρ) (ltf a 0) - noiseStability (-ρ) f_odd))
              (noiseStability (-ρ) (ltf a 0) + 2 / π * arcsin ρ)
            have h4 := abs_add_le (noiseStability ρ (ltf a 0) - noiseStability ρ f_odd)
              (noiseStability (-ρ) (ltf a 0) - noiseStability (-ρ) f_odd)
            have h5 : noiseStability (-ρ) (ltf a 0) - -(2 / π * arcsin ρ) =
                noiseStability (-ρ) (ltf a 0) + 2 / π * arcsin ρ := by ring
            rw [h5]; linarith
        _ ≤ 40 * ε + 40 * ε + 160 * (ε / √(1 - ρ ^ 2)) := by linarith
        _ ≤ 240 * (ε / √(1 - ρ ^ 2)) := by linarith
    have hW0_nn : 0 ≤ levelWeight 0 (ltf a 0) := levelWeight_nonneg 0 _
    calc |noiseStability ρ (ltf a 0) - levelWeight 0 (ltf a 0) - 2 / π * arcsin ρ|
        = |(noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ) - levelWeight 0 (ltf a 0)| := by
          congr 1; ring
      _ ≤ |noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ| + |levelWeight 0 (ltf a 0)| :=
          abs_sub _ _
      _ ≤ 240 * (ε / √(1 - ρ ^ 2)) + 20 * ε := by
          rw [abs_of_nonneg hW0_nn]; linarith
      _ ≤ 400 * (ε / √(1 - ρ ^ 2)) := by linarith
  · have h0 : noiseStability 0 (ltf a 0) - levelWeight 0 (ltf a 0) = 0 := by
      rw [← hsum_split]
      exact Finset.sum_eq_zero fun k hk => by
        rw [zero_pow (by simp at hk; omega), zero_mul]
    rw [h0, Real.arcsin_zero, mul_zero, sub_self, abs_zero]
    positivity
  · have hpos := (noiseStability_ltf_pos_approx a hε ha2_sum ha_inf' hρ_pos hρ2 0).2 rfl
    have hW0_nn : 0 ≤ levelWeight 0 (ltf a 0) := levelWeight_nonneg 0 _
    calc |noiseStability ρ (ltf a 0) - levelWeight 0 (ltf a 0) - 2 / π * arcsin ρ|
        = |(noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ) - levelWeight 0 (ltf a 0)| := by
          congr 1; ring
      _ ≤ |noiseStability ρ (ltf a 0) - 2 / π * arcsin ρ| + |levelWeight 0 (ltf a 0)| :=
          abs_sub _ _
      _ ≤ 160 * (ε / √(1 - ρ ^ 2)) + 20 * ε := by
          rw [abs_of_nonneg hW0_nn]; linarith
      _ ≤ 400 * (ε / √(1 - ρ ^ 2)) := by linarith

/-- **Theorem 2.11 (Noise Stability of Regular LTFs)**: for an unbiased LTF `f(x) = sgn(⟨a, x⟩)`
with `‖a‖_{ℓ_2} = 1` and `‖a‖_{ℓ_∞} ≤ ε`, and any `ρ ∈ (-1, 1)`,
`∑_{k ≥ 1} ρ^k W_k(f) ≤ (2 / π) arcsin ρ + 400 · ε / √(1 - ρ²)`. -/
theorem ltf_noiseStability_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε ρ : ℝ} (hε : 0 ≤ ε) (ha2 : ellPNorm 2 a = 1) (ha_inf : ellPNorm ⊤ a ≤ ε)
    (hρ1 : -1 < ρ) (hρ2 : ρ < 1) :
    ∑ k ∈ Finset.Icc 1 (Fintype.card ι), ρ ^ k * levelWeight k (ltf a 0) ≤
      2 / π * arcsin ρ + 400 * (ε / √(1 - ρ ^ 2)) := by
  have h := (abs_le.mp (ltf_noiseStability_abs_sub_le a hε ha2 ha_inf hρ1 hρ2)).2
  linarith

/-- **Level-1 weight bound for shifted regular LTFs**: for `‖a‖_{ℓ_2} = 1`, `‖a‖_{ℓ_∞} ≤ ε`,
and any threshold `θ : ℝ`, `W_1(ltf a θ) ≤ 2 / π + 400 · √ε`. -/
theorem shiftedLTF_levelWeight_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ha2 : ellPNorm 2 a = 1) (ha_inf : ellPNorm ⊤ a ≤ ε)
    (θ : ℝ) :
    levelWeight 1 (ltf a θ) ≤ 2 / π + 400 * √ε := by
  have ha2_sum : ∑ i, a i ^ 2 = 1 := by
    have h := congrArg (· ^ 2) ha2
    rw [ellPNorm_two, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), one_pow] at h
    exact h
  have ha_inf' : ∀ i, |a i| ≤ ε := abs_le_of_ellPNorm_top ha_inf
  have hW1_le1 : levelWeight 1 (ltf a θ) ≤ 1 := by
    have hsum := sum_levelWeight (ltf a θ)
    have hsq1 : 𝔼 x : ι → Bool, ltf a θ x ^ 2 = 1 := by simp [ltf_sq]
    rw [hsq1] at hsum
    by_cases h1 : 1 ∈ Finset.range (Fintype.card ι + 1)
    · exact (Finset.single_le_sum (fun k _ => levelWeight_nonneg k _) h1).trans hsum.le
    · rw [levelWeight_eq_zero_of_card_lt (by simp at h1; omega)]; norm_num
  rcases hε.eq_or_lt with rfl | hε_pos
  · exfalso
    have h0 : ∑ i, a i ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by
      have := ha_inf' i; rw [abs_nonpos_iff.mp this]; norm_num
    linarith
  by_cases hbig : (1 / 4 : ℝ) ≤ ε
  · have hsq : 1 / 2 ≤ √ε := by
      calc (1 / 2 : ℝ) = √((1 / 2 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √ε := Real.sqrt_le_sqrt (by linarith)
    have h2π : 0 ≤ 2 / π := by positivity
    linarith
  push Not at hbig
  set ρ := √ε
  have hρ0 : 0 < ρ := Real.sqrt_pos.mpr hε_pos
  have hρ_half : ρ ≤ 1 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by linarith⟩
  have hρ1 : ρ < 1 := by linarith
  have hmain := (noiseStability_ltf_pos_approx a hε ha2_sum ha_inf' hρ0 hρ1 θ).1
  have hW0_diff : (2 * Φ (-θ) - 1) ^ 2 - levelWeight 0 (ltf a θ) ≤ 40 * ε := by
    rw [levelWeight_zero]
    have hexp : 𝔼 x : ι → Bool, ltf a θ x =
        2 * (dens {x : ι → Bool | ∑ i, a i * signVal (x i) ≤ -θ} : ℝ) - 1 := by
      rw [← Fintype.expect_comp_not (f := ltf a θ)]
      have hpt (x : ι → Bool) :
          ltf a θ (fun i => !x i) =
            2 * (if ∑ i, a i * signVal (x i) ≤ -θ then (1 : ℝ) else 0) - 1 := by
        have hneg : ∑ i, a i * signVal (!x i) = -(∑ i, a i * signVal (x i)) := by
          simp [signVal_not, Finset.sum_neg_distrib]
        rw [ltf, hneg]
        by_cases hle : ∑ i, a i * signVal (x i) ≤ -θ
        · rw [sgn_of_nonneg (by linarith)]; simp [hle]; norm_num
        · rw [sgn_of_neg (by linarith)]; simp [hle]
      simp_rw [hpt, Finset.expect_sub_distrib, ← Finset.mul_expect,
        Finset.expect_const Finset.univ_nonempty, Fintype.expect_boole]
    have hbe := berryEsseen_rademacher a (by rw [ha2]; norm_num) (-θ)
    rw [ha2, div_one, one_pow, div_one] at hbe
    have h3 : ellPNorm 3 a ^ 3 ≤ ε := by
      rw [ellPNorm_three_pow_three]
      calc ∑ i, |a i| ^ 3 = ∑ i, |a i| * a i ^ 2 := by
            refine sum_congr rfl fun i _ => ?_; rw [← sq_abs (a i)]; ring
        _ ≤ ∑ i, ε * a i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_inf' i)
            (sq_nonneg _)
        _ = ε := by rw [← mul_sum, ha2_sum, mul_one]
    have hdiff : |(2 * Φ (-θ) - 1) - 𝔼 x : ι → Bool, ltf a θ x| ≤ 20 * ε := by
      rw [hexp]
      have : (2 * Φ (-θ) - 1) -
          (2 * (dens {x : ι → Bool | ∑ i, a i * signVal (x i) ≤ -θ} : ℝ) - 1) =
          -2 * ((dens {x : ι → Bool | ∑ i, a i * signVal (x i) ≤ -θ} : ℝ) - Φ (-θ)) := by ring
      rw [this, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hb1 : |2 * Φ (-θ) - 1| ≤ 1 := abs_two_mul_cdf_std_sub_one_le _
    have hb2 : |𝔼 x : ι → Bool, ltf a θ x| ≤ 1 := by
      calc |𝔼 x : ι → Bool, ltf a θ x| ≤ 𝔼 x : ι → Bool, |ltf a θ x| :=
            abs_expect_le_expect_abs _
        _ = 1 := by simp [abs_ltf]
    have hfac : (2 * Φ (-θ) - 1) ^ 2 - (𝔼 x : ι → Bool, ltf a θ x) ^ 2 =
        ((2 * Φ (-θ) - 1) - 𝔼 x : ι → Bool, ltf a θ x) *
        ((2 * Φ (-θ) - 1) + 𝔼 x : ι → Bool, ltf a θ x) := by ring
    calc (2 * Φ (-θ) - 1) ^ 2 - (𝔼 x : ι → Bool, ltf a θ x) ^ 2
        ≤ |(2 * Φ (-θ) - 1) ^ 2 - (𝔼 x : ι → Bool, ltf a θ x) ^ 2| := le_abs_self _
      _ = |(2 * Φ (-θ) - 1) - 𝔼 x : ι → Bool, ltf a θ x| *
            |(2 * Φ (-θ) - 1) + 𝔼 x : ι → Bool, ltf a θ x| := by rw [hfac, abs_mul]
      _ ≤ (20 * ε) * 2 := mul_le_mul hdiff ((abs_add_le _ _).trans (by linarith))
            (abs_nonneg _) (by positivity)
      _ = 40 * ε := by ring
  have hρW1 : ρ * levelWeight 1 (ltf a θ) ≤
      noiseStability ρ (ltf a θ) - levelWeight 0 (ltf a θ) := by
    rw [noiseStability_eq_sum_levelWeight, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _),
      pow_zero, one_mul, add_sub_cancel_left]
    by_cases h1 : 1 ∈ Finset.Ico 1 (Fintype.card ι + 1)
    · have hsingle := Finset.single_le_sum (f := fun k => ρ ^ k * levelWeight k (ltf a θ))
        (fun k _ => mul_nonneg (pow_nonneg hρ0.le _) (levelWeight_nonneg k _)) h1
      simpa using hsingle
    · rw [levelWeight_eq_zero_of_card_lt (by simp at h1; omega), mul_zero]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg hρ0.le _) (levelWeight_nonneg k _)
  have harc : arcsin ρ ≤ ρ + 10 * ρ ^ 3 := arcsin_le_linear_cubic hρ0.le hρ_half
  have hsq1 : 3 / 4 ≤ √(1 - ρ ^ 2) := by
    have : (3 / 4 : ℝ) ^ 2 ≤ 1 - ρ ^ 2 := by nlinarith
    exact (Real.le_sqrt (by norm_num) (by nlinarith)).mpr this
  have h160 : 160 * (ε / √(1 - ρ ^ 2)) ≤ 220 * ε := by
    have : ε / √(1 - ρ ^ 2) ≤ (4 / 3) * ε := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hcomb : ρ * levelWeight 1 (ltf a θ) ≤ 2 / π * ρ + 20 / π * ρ ^ 3 + 260 * ε := by
    have h2π : 0 < 2 / π := by positivity
    have : 2 / π * arcsin ρ ≤ 2 / π * ρ + 20 / π * ρ ^ 3 := by
      calc 2 / π * arcsin ρ ≤ 2 / π * (ρ + 10 * ρ ^ 3) :=
            mul_le_mul_of_nonneg_left harc h2π.le
        _ = 2 / π * ρ + 20 / π * ρ ^ 3 := by ring
    linarith
  have hρ_sq : ρ ^ 2 = ε := Real.sq_sqrt hε
  have hdiv : levelWeight 1 (ltf a θ) ≤ 2 / π + 20 / π * ρ ^ 2 + 260 * ρ := by
    rw [← mul_le_mul_iff_right₀ hρ0]
    calc ρ * levelWeight 1 (ltf a θ) ≤ 2 / π * ρ + 20 / π * ρ ^ 3 + 260 * ε := hcomb
      _ = ρ * (2 / π + 20 / π * ρ ^ 2 + 260 * ρ) := by
          have : 260 * ε = 260 * ρ * ρ := by rw [← hρ_sq]; ring
          rw [this]; ring
  have h20π : 20 / π * ρ ^ 2 ≤ 10 * ρ := by
    have h1 : 20 / π ≤ 20 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    nlinarith
  linarith

/-- **Theorem 2.11 (Level-1 Weight Corollary)**: for an unbiased regular LTF `f(x) = sgn(⟨a, x⟩)`
with `‖a‖_{ℓ_2} = 1` and `‖a‖_{ℓ_∞} ≤ ε`, `W_1(f) ≤ 2 / π + 400 · √ε`. -/
theorem ltf_levelWeight_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) (ha2 : ellPNorm 2 a = 1) (ha_inf : ellPNorm ⊤ a ≤ ε) :
    levelWeight 1 (ltf a 0) ≤ 2 / π + 400 * √ε :=
  shiftedLTF_levelWeight_one_le a hε ha2 ha_inf 0

end Papers.lipics_itcs_2022_22
