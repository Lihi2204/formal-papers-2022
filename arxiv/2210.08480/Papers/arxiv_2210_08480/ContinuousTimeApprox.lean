module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingwang Zhao, "Analytical Volume Analysis
   for the Finite-time Controllable Region of the Linear Discrete-time Systems",
   arXiv:2210.08480 (v1), https://arxiv.org/abs/2210.08480v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2210_08480.Defs
public import Papers.arxiv_2210_08480.ZonotopeVolume
public import Papers.arxiv_2210_08480.RecursiveVolume
public import Papers.arxiv_2210_08480.InfiniteVolume
public import Papers.arxiv_2210_08480.ContinuousTimeRegion

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Discrete-Time Approximation for Continuous-Time Reachable Volume (Theorem 7 Bridge)

This module proves the discrete-to-continuous volume limit bridging Theorem 4 to Theorem 7 of
`arXiv:2210.08480v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `tendsto_prod_mul_volumeFactorSum_ctSignedVolumeSum`: as `Δ = T / ((m + 1) * n) → 0⁺`,
  the normalized discrete-time product times
  `|volumeFactorSum ((m + 1) * n) (exp (λ_i Δ))|` converges to `|ctSignedVolumeSum T lam|`.
- `volumeReal_ctSingleInputReachableRegion_diagonal_of_strictMono`: sandwiches the continuous-time
  reachable region `R_T` between the piecewise-constant discrete reachable region `R_N^d` and
  `(1 + C / (m + 1)) • R_N^d` via interval-averaged controls and macro-block controllability,
  establishing Theorem 7 for strictly increasing nonzero real eigenvalues.

## Source correspondence

Source file: `paper13_2.tex` (`arXiv:2210.08480v1`), Section 6.3
(`\label{th:t22020107}`, `\label{eq:e220293}`–`\label{eq:e220296}`).
-/

public section

namespace Papers.arxiv_2210_08480

open Set Finset Matrix MeasureTheory Filter Topology
open scoped Pointwise

private lemma tendsto_finset_sum {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] {f : ι → ℕ → α} {a : ι → α} (s : Finset ι)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) atTop (𝓝 (a i))) :
    Filter.Tendsto (fun m ↦ ∑ i ∈ s, f i m) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod {ι α : Type*} [CommMonoid α] [TopologicalSpace α]
    [ContinuousMul α] {f : ι → ℕ → α} {a : ι → α} (s : Finset ι)
    (h : ∀ i ∈ s, Filter.Tendsto (f i) atTop (𝓝 (a i))) :
    Filter.Tendsto (fun m ↦ ∏ i ∈ s, f i m) atTop (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma singleInputControllabilityMatrix_diagonal_apply {n N : ℕ}
    (d beta : Fin n → ℝ) (i : Fin n) (k : Fin N) :
    singleInputControllabilityMatrix (Matrix.diagonal d) beta N i k =
      d i ^ (k : ℕ) * beta i := by
  rw [singleInputControllabilityMatrix_apply, Matrix.diagonal_pow, Matrix.mulVec_diagonal]; rfl

private lemma two_mul_pairCount_eq {n : ℕ} (S : Finset (Fin n)) :
    2 * (∑ i ∈ S, (S.filter (fun k ↦ i < k)).card) = S.card * (S.card - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have hsum : (∑ i ∈ insert a T, ((insert a T).filter (fun k ↦ i < k)).card) =
        (∑ i ∈ T, (T.filter (fun k ↦ i < k)).card) + T.card := by
      rw [Finset.sum_insert ha]
      have h1 : ((insert a T).filter (fun k ↦ a < k)).card = (T.filter (fun k ↦ a < k)).card := by
        congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hk, hlt⟩ ↦ ⟨hk.resolve_left (ne_of_gt hlt), hlt⟩,
          fun ⟨hk, hlt⟩ ↦ ⟨Or.inr hk, hlt⟩⟩
      have h2 : ∑ i ∈ T, ((insert a T).filter (fun k ↦ i < k)).card =
          (∑ i ∈ T, (T.filter (fun k ↦ i < k)).card) + (T.filter (fun i ↦ i < a)).card := by
        have ht : ∀ i ∈ T, ((insert a T).filter (fun k ↦ i < k)).card =
            (T.filter (fun k ↦ i < k)).card + if i < a then 1 else 0 := fun i _ ↦ by
          by_cases hia : i < a
          · simp only [hia, ↓reduceIte]
            have heq : (insert a T).filter (fun k ↦ i < k) =
                insert a (T.filter (fun k ↦ i < k)) := by
              ext k; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨hk, hik⟩ ↦ hk.elim Or.inl (fun hkT ↦ Or.inr ⟨hkT, hik⟩),
                fun hk ↦ hk.elim (fun hka ↦ ⟨Or.inl hka, hka ▸ hia⟩)
                  (fun ⟨hkT, hik⟩ ↦ ⟨Or.inr hkT, hik⟩)⟩
            rw [heq, Finset.card_insert_of_notMem (by simp [ha])]
          · simp only [hia, ↓reduceIte, add_zero]
            congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨hk, hik⟩ ↦ ⟨hk.resolve_left (fun hka ↦ hia (hka ▸ hik)), hik⟩,
              fun ⟨hk, hik⟩ ↦ ⟨Or.inr hk, hik⟩⟩
        rw [Finset.sum_congr rfl ht, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]
      have hpart : (T.filter (fun k ↦ a < k)).card + (T.filter (fun i ↦ i < a)).card = T.card := by
        have hunion : T.filter (fun k ↦ a < k) ∪ T.filter (fun i ↦ i < a) = T := by
          ext k; simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
          rcases lt_trichotomy a k with hlt | rfl | hgt
          · exact Or.inl ⟨hk, hlt⟩
          · exact absurd hk ha
          · exact Or.inr ⟨hk, hgt⟩
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2), hunion]
      rw [h1, h2]; omega
    have hstep : T.card * (T.card - 1) + 2 * T.card = (T.card + 1) * T.card := by
      cases hTc : T.card with
      | zero => simp
      | succ k => simp only [Nat.add_sub_cancel]; ring
    rw [hsum, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]; linarith

private lemma tendsto_exp_pair_ratio (a b : ℝ) (hab : a + b ≠ 0) :
    Filter.Tendsto (fun Δ : ℝ ↦ (Real.exp (b * Δ) - Real.exp (a * Δ)) /
        (1 - Real.exp ((a + b) * Δ))) (𝓝[≠] 0) (𝓝 (-((b - a) / (a + b)))) := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.exp (b * x) - Real.exp (a * x)) (b - a) 0 := by
    have hdb : HasDerivAt (fun x : ℝ ↦ Real.exp (b * x)) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul b).exp
    have hda : HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).exp
    exact hdb.fun_sub hda
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp ((a + b) * x)) (-(a + b)) 0 := by
    have hdab : HasDerivAt (fun x : ℝ ↦ Real.exp ((a + b) * x)) (a + b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (a + b)).exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hdab using 1
    ring
  have hs1 := hd1.tendsto_slope_zero
  have hs2 := hd2.tendsto_slope_zero
  simp only [zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero] at hs1 hs2
  have hdiv := hs1.div hs2 (neg_ne_zero.mpr hab)
  rw [show (b - a) / -(a + b) = -((b - a) / (a + b)) by field_simp [hab]] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : Δ ≠ 0)
  simp only [Pi.div_apply, smul_eq_mul]
  rw [mul_div_mul_left _ _ (inv_ne_zero hΔ)]

/-- **Discrete-to-continuous eigenvalue-sum limit** (`\label{eq:e220293}`–`\label{eq:e220296}`):
as `m → ∞` with `Δ_m = T / ((m + 1) * n)`, the discrete-time volume factor converges to
`|ctSignedVolumeSum T lam|`. -/
theorem tendsto_prod_mul_volumeFactorSum_ctSignedVolumeSum {n : ℕ} (hn : 0 < n)
    {lam : Fin n → ℝ} (hlam_ne : ∀ i, lam i ≠ 0)
    (hlam_sum : ∀ i j, i < j → lam i + lam j ≠ 0) {T : ℝ} (hT : 0 < T) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (∏ i : Fin n, |Real.exp (lam i * (T / (((m + 1) * n : ℕ) : ℝ))) - 1| / |lam i|) *
          |volumeFactorSum ((m + 1) * n)
            (fun i ↦ Real.exp (lam i * (T / (((m + 1) * n : ℕ) : ℝ))))|)
      atTop (𝓝 |ctSignedVolumeSum T lam|) := by
  let Δ : ℕ → ℝ := fun m ↦ T / (((m + 1) * n : ℕ) : ℝ)
  have hΔ_pos : ∀ m : ℕ, 0 < Δ m := fun m ↦
    div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos m) hn))
  have hΔ_tendsto : Filter.Tendsto Δ atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun m ↦ ne_of_gt (hΔ_pos m)⟩
    have hcast : Filter.Tendsto (fun m : ℕ ↦ (((m + 1) * n : ℕ) : ℝ)) atTop atTop := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (Nat.cast_pos.mpr hn)
    simpa [Δ] using tendsto_const_nhds.div_atTop hcast
  have hlim_signed : Filter.Tendsto
      (fun m : ℕ ↦ (∏ i : Fin n, (Real.exp (lam i * Δ m) - 1) / lam i) *
        volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp (lam i * Δ m)))
      atTop (𝓝 ((-1 : ℝ) ^ (n * (n + 1) / 2) * ctSignedVolumeSum T lam)) := by
    have heq_m : ∀ m : ℕ, (∏ i : Fin n, (Real.exp (lam i * Δ m) - 1) / lam i) *
        volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp (lam i * Δ m)) =
        ∑ J : Finset (Fin n),
          (-1 : ℝ) ^ (n * (n + 1) / 2) * ctSignCoeff n J * ctUpsilonExp lam J T *
            ((∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k),
              -((Real.exp (lam k * Δ m) - Real.exp (lam i * Δ m)) /
                (1 - Real.exp ((lam i + lam k) * Δ m)))) * (∏ i ∈ J, 1 / lam i)) *
            ((∏ i ∈ Jᶜ, ∏ k ∈ Jᶜ.filter (fun k ↦ i < k),
              -((Real.exp (lam k * Δ m) - Real.exp (lam i * Δ m)) /
                (1 - Real.exp ((lam i + lam k) * Δ m)))) * (∏ i ∈ Jᶜ, 1 / lam i)) := by
      intro m
      let μ := fun i : Fin n ↦ Real.exp (lam i * Δ m)
      have h1_ne : ∀ i, μ i ≠ 1 := fun i h ↦
        mul_ne_zero (hlam_ne i) (ne_of_gt (hΔ_pos m))
          (Real.exp_injective (h.trans Real.exp_zero.symm))
      have h1 : ∀ i, 1 - μ i ≠ 0 := fun i ↦ sub_ne_zero.mpr (h1_ne i).symm
      have h2_ne : ∀ i j, i < j → μ i * μ j ≠ 1 := fun i j hij h ↦
        mul_ne_zero (hlam_sum i j hij) (ne_of_gt (hΔ_pos m))
          (Real.exp_injective (by rw [add_mul, Real.exp_add, Real.exp_zero]; exact h))
      rw [volumeFactorSum_eq_analyticalVolumeSum_all _ μ h1_ne h2_ne, analyticalVolumeSum_def,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hS_factor : ∀ S : Finset (Fin n),
          (∏ i ∈ S, (μ i - 1) / lam i) * phiFactor μ S =
            (-1 : ℝ) ^ (S.card + ∑ i ∈ S, (S.filter (fun k ↦ i < k)).card) *
              ((∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k),
                -((μ k - μ i) / (1 - μ i * μ k))) * (∏ i ∈ S, 1 / lam i)) := fun S ↦ by
        rw [phiFactor_def]
        have hlin : (∏ i ∈ S, (μ i - 1) / lam i) * (∏ i ∈ S, 1 / (1 - μ i)) =
            (-1 : ℝ) ^ S.card * (∏ i ∈ S, 1 / lam i) := by
          rw [← Finset.prod_mul_distrib,
            Finset.prod_congr rfl (fun i _ ↦ show ((μ i - 1) / lam i) * (1 / (1 - μ i)) =
              (-1 : ℝ) * (1 / lam i) by have := h1 i; field_simp [this, hlam_ne i]; ring),
            Finset.prod_mul_distrib, Finset.prod_const]
        have hpair : (∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k),
              (μ k - μ i) / (1 - μ i * μ k)) =
            (-1 : ℝ) ^ (∑ i ∈ S, (S.filter (fun k ↦ i < k)).card) *
              (∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k), -((μ k - μ i) / (1 - μ i * μ k))) := by
          have hinner : ∀ i ∈ S,
              (∏ k ∈ S.filter (fun k ↦ i < k), (μ k - μ i) / (1 - μ i * μ k)) =
              (-1 : ℝ) ^ (S.filter (fun k ↦ i < k)).card *
                (∏ k ∈ S.filter (fun k ↦ i < k), -((μ k - μ i) / (1 - μ i * μ k))) :=
            fun i _ ↦ by
              rw [Finset.prod_congr rfl (fun k _ ↦ by ring : ∀ k ∈ S.filter (fun k ↦ i < k),
                (μ k - μ i) / (1 - μ i * μ k) = (-1 : ℝ) * -((μ k - μ i) / (1 - μ i * μ k))),
                Finset.prod_mul_distrib, Finset.prod_const]
          rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        rw [mul_left_comm (∏ i ∈ S, (μ i - 1) / lam i), hlin, hpair, pow_add]; ring
      have hups : upsilonPow μ J ((m + 1) * n) = ctUpsilonExp lam J T := by
        rw [upsilonPow_def, ctUpsilonExp_eq_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [μ, Δ]; rw [← Real.exp_nat_mul]; congr 1
        have hne0 : (((m + 1) * n : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero m) (Nat.ne_of_gt hn))
        field_simp [hne0]
      have hcard_J := two_mul_pairCount_eq J
      have hcard_Jc := two_mul_pairCount_eq Jᶜ
      have hcard_tot : J.card + Jᶜ.card = n := by
        rw [Finset.card_add_card_compl, Fintype.card_fin]
      have hsum2 : ∀ k : ℕ, 2 * k + k * (k - 1) = k * (k + 1) := fun k ↦ by
        cases k with
        | zero => simp
        | succ k => simp; ring
      have htri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
        cases n with
        | zero => simp
        | succ m' =>
          have hev : Even ((m' + 1) * (m' + 2)) := by
            rcases Nat.even_or_odd m' with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · exact ⟨(r + 1) * (2 * r + 1), by ring⟩
            · exact ⟨(r + 1) * (2 * r + 3), by ring⟩
          rcases hev with ⟨q, hq⟩
          have hq2 : (m' + 1) * (m' + 1 + 1) = 2 * q := by linarith
          rw [hq2, Nat.mul_div_right _ (by decide : 0 < 2)]
      have hpar : (J.card + ∑ i ∈ J, (J.filter (fun k ↦ i < k)).card) +
          (Jᶜ.card + ∑ i ∈ Jᶜ, (Jᶜ.filter (fun k ↦ i < k)).card) + J.card * Jᶜ.card =
          n * (n + 1) / 2 := by
        refine Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ?_
        calc 2 * ((J.card + ∑ i ∈ J, (J.filter (fun k ↦ i < k)).card) +
              (Jᶜ.card + ∑ i ∈ Jᶜ, (Jᶜ.filter (fun k ↦ i < k)).card) + J.card * Jᶜ.card)
            = (2 * J.card + 2 * ∑ i ∈ J, (J.filter (fun k ↦ i < k)).card) +
                (2 * Jᶜ.card + 2 * ∑ i ∈ Jᶜ, (Jᶜ.filter (fun k ↦ i < k)).card) +
                2 * (J.card * Jᶜ.card) := by ring
          _ = J.card * (J.card + 1) + Jᶜ.card * (Jᶜ.card + 1) + 2 * (J.card * Jᶜ.card) := by
              rw [hcard_J, hcard_Jc, hsum2 J.card, hsum2 Jᶜ.card]
          _ = (J.card + Jᶜ.card) * (J.card + Jᶜ.card + 1) := by ring
          _ = 2 * (n * (n + 1) / 2) := by rw [hcard_tot, htri]
      have hsign_eq : signCoeff n J *
          (-1 : ℝ) ^ (J.card + ∑ i ∈ J, (J.filter (fun k ↦ i < k)).card) *
          (-1 : ℝ) ^ (Jᶜ.card + ∑ i ∈ Jᶜ, (Jᶜ.filter (fun k ↦ i < k)).card) =
          (-1 : ℝ) ^ (n * (n + 1) / 2) * ctSignCoeff n J := by
        rw [ctSignCoeff_def, ← hpar, pow_add, pow_add, ← pow_add]
        have habs : ((-1 : ℝ) ^ (J.card * Jᶜ.card)) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
        linear_combination
          (signCoeff n J * (-1 : ℝ) ^ ((J.card + ∑ i ∈ J, (J.filter (fun k ↦ i < k)).card) +
            (Jᶜ.card + ∑ i ∈ Jᶜ, (Jᶜ.filter (fun k ↦ i < k)).card))) * habs.symm
      rw [← Finset.prod_mul_prod_compl J (fun i ↦ (μ i - 1) / lam i)]
      calc (∏ i ∈ J, (μ i - 1) / lam i) * (∏ i ∈ Jᶜ, (μ i - 1) / lam i) *
            (signCoeff n J * upsilonPow μ J ((m + 1) * n) * phiFactor μ J * phiFactor μ Jᶜ)
          = signCoeff n J * upsilonPow μ J ((m + 1) * n) *
              ((∏ i ∈ J, (μ i - 1) / lam i) * phiFactor μ J) *
              ((∏ i ∈ Jᶜ, (μ i - 1) / lam i) * phiFactor μ Jᶜ) := by ring
        _ = (signCoeff n J * (-1 : ℝ) ^ (J.card + ∑ i ∈ J, (J.filter (fun k ↦ i < k)).card) *
              (-1 : ℝ) ^ (Jᶜ.card + ∑ i ∈ Jᶜ, (Jᶜ.filter (fun k ↦ i < k)).card)) *
              upsilonPow μ J ((m + 1) * n) *
              ((∏ i ∈ J, ∏ k ∈ J.filter (fun k ↦ i < k),
                -((μ k - μ i) / (1 - μ i * μ k))) * (∏ i ∈ J, 1 / lam i)) *
              ((∏ i ∈ Jᶜ, ∏ k ∈ Jᶜ.filter (fun k ↦ i < k),
                -((μ k - μ i) / (1 - μ i * μ k))) * (∏ i ∈ Jᶜ, 1 / lam i)) := by
              rw [hS_factor J, hS_factor Jᶜ]; ring
        _ = _ := by
              rw [hsign_eq, hups]
              simp_rw [show ∀ i k : Fin n, 1 - μ i * μ k = 1 - Real.exp ((lam i + lam k) * Δ m) by
                intro i k; dsimp only [μ]; rw [add_mul, Real.exp_add]]; rfl
    simp_rw [heq_m]; rw [ctSignedVolumeSum_def, Finset.mul_sum]
    refine tendsto_finset_sum Finset.univ fun J _ ↦ ?_
    have hphi_lim : ∀ S : Finset (Fin n),
        Filter.Tendsto
          (fun m : ℕ ↦ (∏ i ∈ S, ∏ k ∈ S.filter (fun k ↦ i < k),
            -((Real.exp (lam k * Δ m) - Real.exp (lam i * Δ m)) /
              (1 - Real.exp ((lam i + lam k) * Δ m)))) * (∏ i ∈ S, 1 / lam i))
          atTop (𝓝 (ctSignedPhiFactor lam S)) := fun S ↦ by
      rw [ctSignedPhiFactor_def]
      refine (tendsto_finset_prod S fun i _ ↦ tendsto_finset_prod _ fun k hk ↦ ?_).mul
        tendsto_const_nhds
      have hik : i < k := (Finset.mem_filter.mp hk).2
      simpa using ((tendsto_exp_pair_ratio (lam i) (lam k) (hlam_sum i k hik)).comp hΔ_tendsto).neg
    rw [show (-1 : ℝ) ^ (n * (n + 1) / 2) * (ctSignCoeff n J * ctUpsilonExp lam J T *
        ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ) =
      ((-1 : ℝ) ^ (n * (n + 1) / 2) * ctSignCoeff n J * ctUpsilonExp lam J T) *
        (ctSignedPhiFactor lam J * ctSignedPhiFactor lam Jᶜ) by ring]
    exact ((tendsto_const_nhds (x := (-1 : ℝ) ^ (n * (n + 1) / 2) *
      ctSignCoeff n J * ctUpsilonExp lam J T)).mul
        ((hphi_lim J).mul (hphi_lim Jᶜ))).congr (fun m ↦ by ring)
  have habs_lim := hlim_signed.abs
  rw [show |(-1 : ℝ) ^ (n * (n + 1) / 2) * ctSignedVolumeSum T lam| = |ctSignedVolumeSum T lam| by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]] at habs_lim
  refine habs_lim.congr fun m ↦ ?_
  rw [abs_mul, Finset.abs_prod]; simp_rw [abs_div]; rfl

private lemma discrete_subset_ctSingleInputReachableRegion {n : ℕ} (lam beta : Fin n → ℝ)
    (hlam_ne : ∀ i, lam i ≠ 0) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 0 < N) :
    singleInputReachableRegion
      (Matrix.diagonal fun i ↦ Real.exp (lam i * (T / (N : ℝ))))
      (fun i ↦ beta i * ((Real.exp (lam i * (T / (N : ℝ))) - 1) / lam i)) N ⊆
      ctSingleInputReachableRegion (Matrix.diagonal lam) beta T := by
  let Δ : ℝ := T / (N : ℝ)
  have hΔ_pos : 0 < Δ := div_pos hT (Nat.cast_pos.mpr hN)
  intro x hx
  rw [singleInputReachableRegion_eq_image_Icc, Set.mem_image] at hx
  rcases hx with ⟨u_d, hu_d, rfl⟩
  rw [Set.mem_Icc, Pi.le_def, Pi.le_def] at hu_d
  rw [mem_ctSingleInputReachableRegion_iff_scalar]
  let u_c : ℝ → ℝ := fun t ↦
    ∑ k : Fin N, Set.indicator (Set.Ico ((k : ℝ) * Δ) (((k : ℕ) + 1 : ℝ) * Δ))
      (fun _ ↦ u_d k) t
  have huc_eq : ∀ (k₀ : Fin N) {t : ℝ},
      t ∈ Set.Ico ((k₀ : ℝ) * Δ) (((k₀ : ℕ) + 1 : ℝ) * Δ) → u_c t = u_d k₀ := fun k₀ {t} ht ↦ by
    dsimp only [u_c]
    rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ k₀) h)]
    · exact Set.indicator_of_mem ht _
    · refine Set.indicator_of_notMem (fun hk ↦ hne (Fin.ext ?_)) _
      have h1 : (k : ℕ) < (k₀ : ℕ) + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_of_le_of_lt hk.1 ht.2) (le_of_lt hΔ_pos)
      have h2 : (k₀ : ℕ) < (k : ℕ) + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_of_le_of_lt ht.1 hk.2) (le_of_lt hΔ_pos)
      omega
  have hu_meas : Measurable u_c :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.indicator measurableSet_Ico
  have hu_bound : ∀ t ∈ Set.Icc (0 : ℝ) T, |u_c t| ≤ 1 := fun t _ ↦ by
    by_cases hex : ∃ k : Fin N, t ∈ Set.Ico ((k : ℝ) * Δ) (((k : ℕ) + 1 : ℝ) * Δ)
    · rcases hex with ⟨k₀, hk₀⟩; rw [huc_eq k₀ hk₀, abs_le]; exact ⟨hu_d.1 k₀, hu_d.2 k₀⟩
    · push Not at hex
      rw [show u_c t = 0 from Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hex k) _,
        abs_zero]; exact zero_le_one
  refine ⟨u_c, hu_meas, hu_bound, fun i ↦ ?_⟩
  have hdiag_exp : ∀ t : ℝ, (NormedSpace.exp (t • Matrix.diagonal lam) *ᵥ beta) i =
      beta i * Real.exp (lam i * t) := fun t ↦ by
    have hsmul : t • Matrix.diagonal lam = Matrix.diagonal (fun j ↦ lam j * t) := by
      ext a b; simp [Matrix.diagonal, mul_comm]
    rw [hsmul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.exp_def]
    simp [Real.exp_eq_exp_ℝ, mul_comm]
  simp_rw [hdiag_exp]
  have hadj := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t ↦ beta i * Real.exp (lam i * t) * u_c t) (a := fun k : ℕ ↦ (k : ℝ) * Δ) (n := N)
    fun k hk ↦ ctIntervalIntegrable_mul_bounded (by push_cast; nlinarith)
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      hu_meas fun t ht ↦ hu_bound t ⟨le_trans (by positivity) ht.1, le_trans ht.2 (by
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
        calc (((k + 1 : ℕ) : ℝ) * Δ) ≤ (N : ℝ) * Δ :=
              mul_le_mul_of_nonneg_right hk1 (le_of_lt hΔ_pos)
          _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)))⟩
  rw [show ((0 : ℕ) : ℝ) * Δ = 0 by simp,
    mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))] at hadj
  rw [← hadj, ← Fin.sum_univ_eq_sum_range]
  simp only [Matrix.mulVec, dotProduct, singleInputControllabilityMatrix_diagonal_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_le : (k : ℝ) * Δ ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * Δ := by push_cast; nlinarith
  have hcongr : ∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
      beta i * Real.exp (lam i * t) * u_c t =
      ∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
      (beta i * u_d k) * Real.exp (lam i * t) := by
    rw [intervalIntegral.integral_of_le hk_le, intervalIntegral.integral_of_le hk_le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [huc_eq k ⟨le_of_lt ht.1, by push_cast at ht; exact ht.2⟩]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, TauCeti.integral_exp_mul (hlam_ne i)]
  push_cast
  have hexp_split :
      Real.exp (lam i * (((k : ℝ) + 1) * Δ)) - Real.exp (lam i * ((k : ℝ) * Δ)) =
      Real.exp (lam i * Δ) ^ (k : ℕ) * (Real.exp (lam i * Δ) - 1) := by
    rw [show lam i * (((k : ℝ) + 1) * Δ) = ((k : ℕ) : ℝ) * (lam i * Δ) + lam i * Δ by ring,
      show lam i * ((k : ℝ) * Δ) = ((k : ℕ) : ℝ) * (lam i * Δ) by ring,
      Real.exp_add, Real.exp_nat_mul]
    ring
  rw [hexp_split]; ring

private lemma macroBlock_cube_subset_discrete {n : ℕ} (hn : 0 < n) {lam beta : Fin n → ℝ}
    (hlam_ne : ∀ i, lam i ≠ 0) (hlam_inj : Function.Injective lam) (hbeta : ∀ i, beta i ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    ∃ r₀ > 0, ∀ m : ℕ, {z : Fin n → ℝ | ∀ i, |z i| ≤ r₀} ⊆
      singleInputReachableRegion
        (Matrix.diagonal fun i ↦ Real.exp (lam i * (T / (((m + 1) * n : ℕ) : ℝ))))
        (fun i ↦ beta i * ((Real.exp (lam i * (T / (((m + 1) * n : ℕ) : ℝ))) - 1) / lam i))
        ((m + 1) * n) := by
  let τ : ℝ := T / (n : ℝ)
  have hτ_pos : 0 < τ := div_pos hT (Nat.cast_pos.mpr hn)
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i ↦ beta i * ((Real.exp (lam i * τ) - 1) / lam i)) *
      Matrix.vandermonde (fun i ↦ Real.exp (lam i * τ))
  have hM_det : M.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_vandermonde]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (hbeta i) ?_) ?_
    · refine div_ne_zero (sub_ne_zero.mpr ?_) (hlam_ne i)
      intro h; exact mul_ne_zero (hlam_ne i) (ne_of_gt hτ_pos)
        (Real.exp_injective (h.trans Real.exp_zero.symm))
    · refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
      intro h; exact hij.symm (hlam_inj (mul_right_cancel₀ (ne_of_gt hτ_pos)
        (Real.exp_injective (sub_eq_zero.mp h))))
  let C_inv : ℝ := (∑ p : Fin n, ∑ i : Fin n, |M⁻¹ p i|) + 1
  have hC_pos : 0 < C_inv := by
    have : 0 ≤ ∑ p : Fin n, ∑ i : Fin n, |M⁻¹ p i| :=
      Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (M⁻¹ p i)
    linarith
  refine ⟨1 / C_inv, one_div_pos.mpr hC_pos, fun m z hz ↦ ?_⟩
  let N := (m + 1) * n
  let Δ := T / (N : ℝ)
  rw [singleInputReachableRegion_eq_image_Icc, Set.mem_image]
  let c : Fin n → ℝ := M⁻¹ *ᵥ z
  have hc_bound : ∀ p : Fin n, |c p| ≤ 1 := fun p ↦ by
    dsimp only [c, Matrix.mulVec, dotProduct]
    calc |∑ i : Fin n, M⁻¹ p i * z i|
        ≤ ∑ i : Fin n, |M⁻¹ p i * z i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin n, |M⁻¹ p i| * |z i| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin n, |M⁻¹ p i| * (1 / C_inv) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)
      _ = (∑ i : Fin n, |M⁻¹ p i|) * (1 / C_inv) := (Finset.sum_mul _ _ _).symm
      _ ≤ C_inv * (1 / C_inv) := by
          refine mul_le_mul_of_nonneg_right ?_ (one_div_nonneg.mpr (le_of_lt hC_pos))
          have hle := Finset.single_le_sum
            (f := fun q : Fin n ↦ ∑ i : Fin n, |M⁻¹ q i|)
            (fun q _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (M⁻¹ q i)) (Finset.mem_univ p)
          linarith
      _ = 1 := mul_one_div_cancel (ne_of_gt hC_pos)
  let u_d : Fin N → ℝ := fun k ↦
    c ⟨(k : ℕ) / (m + 1), Nat.div_lt_of_lt_mul (by dsimp only [N] at k; exact k.2)⟩
  refine ⟨u_d, ⟨fun k ↦ (abs_le.mp (hc_bound _)).1, fun k ↦ (abs_le.mp (hc_bound _)).2⟩, ?_⟩
  rw [← show M *ᵥ c = z by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM_det),
      Matrix.one_mulVec]]
  ext i
  simp only [Matrix.mulVec, dotProduct, singleInputControllabilityMatrix_diagonal_apply]
  have hbij : ∑ k : Fin N,
      (Real.exp (lam i * Δ) ^ (k : ℕ) *
        (beta i * ((Real.exp (lam i * Δ) - 1) / lam i))) * u_d k =
      ∑ p : Fin n, ∑ r : Fin (m + 1),
        (Real.exp (lam i * Δ) ^ ((p : ℕ) * (m + 1) + (r : ℕ)) *
          (beta i * ((Real.exp (lam i * Δ) - 1) / lam i))) * c p := by
    rw [← Fintype.sum_prod_type']
    refine (Finset.sum_bij
      (fun (pr : Fin n × Fin (m + 1)) _ ↦
        (⟨(pr.1 : ℕ) * (m + 1) + (pr.2 : ℕ), by
          have hp := pr.1.2; have hr := pr.2.2; dsimp only [N]; nlinarith⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun pr₁ _ pr₂ _ h ↦ ?_) (fun k _ ↦ ?_) (fun pr _ ↦ ?_)).symm
    · have hval := congrArg Fin.val h; dsimp at hval
      have h1 := pr₁.2.2; have h2 := pr₂.2.2
      have hfst : (pr₁.1 : ℕ) = (pr₂.1 : ℕ) := by nlinarith
      rw [hfst] at hval
      exact Prod.ext (Fin.ext hfst) (Fin.ext (by linarith))
    · refine ⟨(⟨(k : ℕ) / (m + 1),
          Nat.div_lt_of_lt_mul (by dsimp only [N] at k; exact k.2)⟩,
        ⟨(k : ℕ) % (m + 1), Nat.mod_lt _ (Nat.succ_pos m)⟩), Finset.mem_univ _,
        Fin.ext (by dsimp; rw [mul_comm _ (m + 1), Nat.div_add_mod])⟩
    · dsimp only [u_d]; have hr := pr.2.2
      have hdiv : ((pr.1 : ℕ) * (m + 1) + (pr.2 : ℕ)) / (m + 1) = (pr.1 : ℕ) := by
        rw [mul_comm, Nat.mul_add_div (Nat.succ_pos m), Nat.div_eq_of_lt hr, add_zero]
      congr 2; exact (Fin.ext hdiv).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinner : (∑ r : Fin (m + 1),
      (Real.exp (lam i * Δ) ^ ((p : ℕ) * (m + 1) + (r : ℕ)) *
        (beta i * ((Real.exp (lam i * Δ) - 1) / lam i))) * c p) =
      (Real.exp (lam i * Δ) ^ (m + 1)) ^ (p : ℕ) *
        (beta i * ((Real.exp (lam i * Δ) ^ (m + 1) - 1) / lam i)) * c p := by
    have hterm : ∀ r : Fin (m + 1),
        (Real.exp (lam i * Δ) ^ ((p : ℕ) * (m + 1) + (r : ℕ)) *
          (beta i * ((Real.exp (lam i * Δ) - 1) / lam i))) * c p =
        ((Real.exp (lam i * Δ) ^ (m + 1)) ^ (p : ℕ) * beta i *
          (Real.exp (lam i * Δ) - 1) / lam i * c p) *
          Real.exp (lam i * Δ) ^ (r : ℕ) := fun r ↦ by
      rw [pow_add, pow_mul]; ring
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
    have hgeom : (∑ k ∈ Finset.range (m + 1), Real.exp (lam i * Δ) ^ k) *
        (Real.exp (lam i * Δ) - 1) = Real.exp (lam i * Δ) ^ (m + 1) - 1 :=
      geom_sum_mul (Real.exp (lam i * Δ)) (m + 1)
    linear_combination
      ((Real.exp (lam i * Δ) ^ (m + 1)) ^ (p : ℕ) * beta i * c p / lam i) * hgeom
  have hpow_m1 : Real.exp (lam i * Δ) ^ (m + 1) = Real.exp (lam i * τ) := by
    rw [← Real.exp_nat_mul]; congr 1; dsimp only [Δ, N, τ]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    push_cast; field_simp [hm1, hn0]
  rw [hinner, hpow_m1]
  simp [M, Matrix.diagonal_mul, Matrix.vandermonde, mul_comm, mul_left_comm]

private lemma exp_sub_one_div_sub_one_bound {L T lam_i Δ : ℝ} (hT : 0 < T) (hΔ_pos : 0 < Δ)
    (hΔ_le : Δ ≤ T) (hlam_ne : lam_i ≠ 0) (hlam_L : |lam_i| ≤ L) :
    |(Real.exp (lam_i * Δ) - 1) / (lam_i * Δ) - 1| ≤ Real.exp (L * T) * L * Δ := by
  let E_max := Real.exp (L * T)
  have hE_pos : 0 < E_max := Real.exp_pos _
  have hL_nonneg : 0 ≤ L := le_trans (abs_nonneg _) hlam_L
  have havg : (Real.exp (lam_i * Δ) - 1) / (lam_i * Δ) - 1 =
      Δ⁻¹ * ∫ s in (0 : ℝ)..Δ, (Real.exp (lam_i * s) - 1) := by
    have hsub_int : ∫ s in (0 : ℝ)..Δ, (Real.exp (lam_i * s) - 1) =
        (∫ s in (0 : ℝ)..Δ, Real.exp (lam_i * s)) - ∫ _s in (0 : ℝ)..Δ, (1 : ℝ) :=
      intervalIntegral.integral_sub
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
        intervalIntegrable_const
    rw [hsub_int, TauCeti.integral_exp_mul hlam_ne, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one, mul_zero, Real.exp_zero]
    field_simp [ne_of_gt hΔ_pos, hlam_ne]
  rw [havg, abs_mul, abs_of_pos (inv_pos.mpr hΔ_pos), inv_mul_le_iff₀ hΔ_pos]
  have hnorm_s := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s : ℝ ↦ Real.exp (lam_i * s) - 1)
    (C := E_max * L * Δ) (a := 0) (b := Δ) fun s hs ↦ by
      rw [Set.uIoc_of_le (le_of_lt hΔ_pos)] at hs
      have ha : lam_i * s ≤ L * T := le_trans (le_abs_self _)
        (by rw [abs_mul, abs_of_nonneg (le_of_lt hs.1)]
            exact mul_le_mul hlam_L (le_trans hs.2 hΔ_le) (le_of_lt hs.1) hL_nonneg)
      have hderiv : ∀ x ∈ Set.Icc (min (lam_i * s) 0) (max (lam_i * s) 0),
          ‖Real.exp x‖ ≤ E_max := fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr (le_trans hx.2 (max_le ha (by positivity)))
      have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        hderiv (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩
        ⟨min_le_left _ _, le_max_left _ _⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.exp_zero] at hlip
      rw [Real.norm_eq_abs]
      calc |Real.exp (lam_i * s) - 1| ≤ E_max * |lam_i * s - 0| := hlip
        _ = E_max * (|lam_i| * s) := by rw [sub_zero, abs_mul, abs_of_pos hs.1]
        _ ≤ E_max * (L * Δ) := mul_le_mul_of_nonneg_left
            (mul_le_mul hlam_L hs.2 (le_of_lt hs.1) hL_nonneg) (le_of_lt hE_pos)
        _ = E_max * L * Δ := by ring
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hΔ_pos] at hnorm_s
  rw [mul_comm Δ]; exact hnorm_s

private lemma ctSingleInputReachableRegion_subset_one_add_smul_discrete {n : ℕ} (hn : 0 < n)
    {lam beta : Fin n → ℝ} (hlam_ne : ∀ i, lam i ≠ 0) (hlam_inj : Function.Injective lam)
    (hbeta : ∀ i, beta i ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ C > 0, ∀ m : ℕ,
      ctSingleInputReachableRegion (Matrix.diagonal lam) beta T ⊆
        (1 + C / ((m + 1 : ℕ) : ℝ)) •
          singleInputReachableRegion
            (Matrix.diagonal fun i ↦ Real.exp (lam i * (T / (((m + 1) * n : ℕ) : ℝ))))
            (fun i ↦ beta i * ((Real.exp (lam i * (T / (((m + 1) * n : ℕ) : ℝ))) - 1) / lam i))
            ((m + 1) * n) := by
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := macroBlock_cube_subset_discrete hn hlam_ne hlam_inj hbeta hT
  let L : ℝ := (∑ i : Fin n, |lam i|) + 1
  let B_max : ℝ := (∑ i : Fin n, |beta i|) + 1
  let E_max : ℝ := Real.exp (L * T)
  have hL_pos : 0 < L := by
    have : 0 ≤ ∑ i : Fin n, |lam i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
  have hB_pos : 0 < B_max := by
    have : 0 ≤ ∑ i : Fin n, |beta i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; linarith
  have hE_ge_one : 1 ≤ E_max := Real.one_le_exp (by positivity)
  have hE_pos : 0 < E_max := lt_of_lt_of_le zero_lt_one hE_ge_one
  let K₁ : ℝ := 2 * B_max * E_max ^ 2 * L * T
  let C : ℝ := K₁ * T / ((n : ℝ) * r₀)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun m x hx ↦ ?_⟩
  let N := (m + 1) * n
  let Δ := T / (N : ℝ)
  have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos m) hn
  have hΔ_pos : 0 < Δ := div_pos hT (Nat.cast_pos.mpr hN_pos)
  have hΔ_le_T : Δ ≤ T := div_le_self (le_of_lt hT) (by exact_mod_cast hN_pos)
  rw [mem_ctSingleInputReachableRegion_iff_scalar] at hx
  rcases hx with ⟨u, hu_meas, hu_bound, hx_int⟩
  let P_d := singleInputControllabilityMatrix
    (Matrix.diagonal fun i ↦ Real.exp (lam i * Δ))
    (fun i ↦ beta i * ((Real.exp (lam i * Δ) - 1) / lam i)) N
  let R_d := singleInputReachableRegion
    (Matrix.diagonal fun i ↦ Real.exp (lam i * Δ))
    (fun i ↦ beta i * ((Real.exp (lam i * Δ) - 1) / lam i)) N
  let u_d : Fin N → ℝ := fun k ↦
    Δ⁻¹ * ∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ, u t
  have hu_d_bound : ∀ k : Fin N, |u_d k| ≤ 1 := fun k ↦ by
    have hk_le : (k : ℝ) * Δ ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * Δ := by push_cast; nlinarith
    have hk_T : (((k : ℕ) + 1 : ℕ) : ℝ) * Δ ≤ T := by
      have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.2
      calc (((k : ℕ) + 1 : ℕ) : ℝ) * Δ ≤ (N : ℝ) * Δ :=
            mul_le_mul_of_nonneg_right (by push_cast; exact hk1) (le_of_lt hΔ_pos)
        _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos))
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
      (a := (k : ℝ) * Δ) (b := (((k : ℕ) + 1 : ℕ) : ℝ) * Δ) (f := u) fun t ht ↦ by
        rw [Set.uIoc_of_le hk_le] at ht; rw [Real.norm_eq_abs]
        exact hu_bound t ⟨le_trans (by positivity) (le_of_lt ht.1), le_trans ht.2 hk_T⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk_le)] at hnorm
    rw [show (((k : ℕ) + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ by push_cast; ring, one_mul] at hnorm
    dsimp only [u_d]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hΔ_pos), inv_mul_le_iff₀ hΔ_pos, mul_one]; exact hnorm
  let y : Fin n → ℝ := P_d *ᵥ u_d
  have hy_mem : y ∈ R_d := by
    dsimp only [R_d]; rw [singleInputReachableRegion_eq_image_Icc]
    exact ⟨u_d, ⟨fun k ↦ (abs_le.mp (hu_d_bound k)).1, fun k ↦ (abs_le.mp (hu_d_bound k)).2⟩, rfl⟩
  have hexp_lip : ∀ {a b : ℝ}, a ≤ L * T → b ≤ L * T →
      |Real.exp a - Real.exp b| ≤ E_max * |a - b| := by
    intro a b ha hb
    have hderiv : ∀ x ∈ Set.Icc (min a b) (max a b), ‖Real.exp x‖ ≤ E_max := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
      exact Real.exp_le_exp.mpr (le_trans hx.2 (max_le ha hb))
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
        hderiv (convex_Icc _ _) ⟨min_le_right a b, le_max_right a b⟩
        ⟨min_le_left a b, le_max_left a b⟩
  have hdiff_bound : ∀ i : Fin n, |x i - y i| ≤ K₁ * Δ := fun i ↦ by
    have hlam_L : |lam i| ≤ L := by
      have := Finset.single_le_sum (fun j _ ↦ abs_nonneg (lam j)) (Finset.mem_univ i)
      dsimp only [L]; linarith
    have hbeta_B : |beta i| ≤ B_max := by
      have := Finset.single_le_sum (fun j _ ↦ abs_nonneg (beta j)) (Finset.mem_univ i)
      dsimp only [B_max]; linarith
    have hdiag_exp : ∀ t : ℝ, (NormedSpace.exp (t • Matrix.diagonal lam) *ᵥ beta) i =
        beta i * Real.exp (lam i * t) := fun t ↦ by
      have hsmul : t • Matrix.diagonal lam = Matrix.diagonal (fun j ↦ lam j * t) := by
        ext a b; simp [Matrix.diagonal, mul_comm]
      rw [hsmul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.exp_def]
      simp [Real.exp_eq_exp_ℝ, mul_comm]
    have hx_split : x i = ∑ k : Fin N,
        ∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
          beta i * Real.exp (lam i * t) * u t := by
      rw [← hx_int i]; simp_rw [hdiag_exp]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals
        (f := fun t ↦ beta i * Real.exp (lam i * t) * u t) (a := fun k : ℕ ↦ (k : ℝ) * Δ)
        (n := N) fun k hk ↦ ctIntervalIntegrable_mul_bounded (by push_cast; nlinarith)
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
          hu_meas fun t ht ↦ hu_bound t ⟨le_trans (by positivity) ht.1, le_trans ht.2 (by
            have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
            calc (((k + 1 : ℕ) : ℝ) * Δ) ≤ (N : ℝ) * Δ :=
                  mul_le_mul_of_nonneg_right hk1 (le_of_lt hΔ_pos)
              _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)))⟩
      rw [show ((0 : ℕ) : ℝ) * Δ = 0 by simp,
        mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos))] at hadj
      rw [← hadj, ← Fin.sum_univ_eq_sum_range]
    have hy_split : y i = ∑ k : Fin N,
        ∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
          (beta i * Real.exp (lam i * ((k : ℝ) * Δ)) *
            ((Real.exp (lam i * Δ) - 1) / (lam i * Δ))) * u t := by
      dsimp only [y, P_d]
      simp only [Matrix.mulVec, dotProduct, singleInputControllabilityMatrix_diagonal_apply, u_d]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← Real.exp_nat_mul]
      rw [show (k : ℕ) * (lam i * Δ) = lam i * ((k : ℝ) * Δ) by ring]
      field_simp [ne_of_gt hΔ_pos, hlam_ne i]
    rw [hx_split, hy_split, ← Finset.sum_sub_distrib]
    calc |∑ k : Fin N, ((∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
            beta i * Real.exp (lam i * t) * u t) -
          (∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
            (beta i * Real.exp (lam i * ((k : ℝ) * Δ)) *
              ((Real.exp (lam i * Δ) - 1) / (lam i * Δ))) * u t))|
        ≤ ∑ k : Fin N, |(∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
            beta i * Real.exp (lam i * t) * u t) -
          (∫ t in ((k : ℝ) * Δ)..(((k : ℕ) + 1 : ℕ) : ℝ) * Δ,
            (beta i * Real.exp (lam i * ((k : ℝ) * Δ)) *
              ((Real.exp (lam i * Δ) - 1) / (lam i * Δ))) * u t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, (2 * B_max * E_max ^ 2 * L * Δ) * Δ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hk_le : (k : ℝ) * Δ ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * Δ := by push_cast; nlinarith
          have hk_T : (((k : ℕ) + 1 : ℕ) : ℝ) * Δ ≤ T := by
            have hk1 : ((k : ℕ) + 1 : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast Nat.succ_le_of_lt k.2
            calc (((k : ℕ) + 1 : ℕ) : ℝ) * Δ ≤ (N : ℝ) * Δ :=
                  mul_le_mul_of_nonneg_right (by push_cast; exact hk1) (le_of_lt hΔ_pos)
              _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos))
          have hint1 := ctIntervalIntegrable_mul_bounded hk_le
            (f := fun t : ℝ ↦ beta i * Real.exp (lam i * t))
            (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
            hu_meas fun t ht ↦ hu_bound t ⟨le_trans (by positivity) ht.1, le_trans ht.2 hk_T⟩
          have hint2 := ctIntervalIntegrable_mul_bounded hk_le
            (continuous_const : Continuous fun _ : ℝ ↦
              beta i * Real.exp (lam i * ((k : ℝ) * Δ)) *
                ((Real.exp (lam i * Δ) - 1) / (lam i * Δ)))
            hu_meas fun t ht ↦ hu_bound t ⟨le_trans (by positivity) ht.1, le_trans ht.2 hk_T⟩
          rw [← intervalIntegral.integral_sub hint1 hint2]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun t : ℝ ↦ beta i * Real.exp (lam i * t) * u t -
              (beta i * Real.exp (lam i * ((k : ℝ) * Δ)) *
                ((Real.exp (lam i * Δ) - 1) / (lam i * Δ))) * u t)
            (C := 2 * B_max * E_max ^ 2 * L * Δ)
            (a := (k : ℝ) * Δ) (b := (((k : ℕ) + 1 : ℕ) : ℝ) * Δ) fun t ht ↦ by
              rw [Set.uIoc_of_le hk_le] at ht
              have hL_nonneg : 0 ≤ L := le_of_lt hL_pos
              have hkT : (k : ℝ) * Δ ≤ T := le_trans hk_le hk_T
              have ht0 : 0 ≤ t := le_trans (by positivity) (le_of_lt ht.1)
              have htT : t ≤ T := le_trans ht.2 hk_T
              have hd1 : |Real.exp (lam i * t) - Real.exp (lam i * ((k : ℝ) * Δ))| ≤
                  E_max * L * Δ := by
                have ha : lam i * t ≤ L * T := le_trans (le_abs_self _)
                  (by rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_mul hlam_L htT ht0 hL_nonneg)
                have hb : lam i * ((k : ℝ) * Δ) ≤ L * T := le_trans (le_abs_self _)
                  (by rw [abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) * Δ by positivity)]
                      exact mul_le_mul hlam_L hkT (by positivity) hL_nonneg)
                have hdiff_t : |lam i * t - lam i * ((k : ℝ) * Δ)| ≤ L * Δ := by
                  rw [← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr ht.1)]
                  have hsub_le : t - (k : ℝ) * Δ ≤ Δ := by push_cast at ht; linarith [ht.2]
                  exact mul_le_mul hlam_L hsub_le (sub_nonneg.mpr (le_of_lt ht.1)) hL_nonneg
                calc |Real.exp (lam i * t) - Real.exp (lam i * ((k : ℝ) * Δ))|
                    ≤ E_max * |lam i * t - lam i * ((k : ℝ) * Δ)| := hexp_lip ha hb
                  _ ≤ E_max * (L * Δ) := mul_le_mul_of_nonneg_left hdiff_t (le_of_lt hE_pos)
                  _ = E_max * L * Δ := by ring
              have hd2 := exp_sub_one_div_sub_one_bound hT hΔ_pos hΔ_le_T (hlam_ne i) hlam_L
              have hd3 : |Real.exp (lam i * ((k : ℝ) * Δ))| ≤ E_max := by
                rw [abs_of_pos (Real.exp_pos _)]
                refine Real.exp_le_exp.mpr (le_trans (le_abs_self _) ?_)
                rw [abs_mul, abs_of_nonneg (show 0 ≤ (k : ℝ) * Δ by positivity)]
                exact mul_le_mul hlam_L hkT (by positivity) hL_nonneg
              rw [Real.norm_eq_abs]
              have hsplit_e : beta i * Real.exp (lam i * t) * u t -
                  (beta i * Real.exp (lam i * ((k : ℝ) * Δ)) *
                    ((Real.exp (lam i * Δ) - 1) / (lam i * Δ))) * u t =
                  beta i * u t * ((Real.exp (lam i * t) - Real.exp (lam i * ((k : ℝ) * Δ))) -
                    Real.exp (lam i * ((k : ℝ) * Δ)) *
                      ((Real.exp (lam i * Δ) - 1) / (lam i * Δ) - 1)) := by ring
              rw [hsplit_e, abs_mul, abs_mul]
              have hbrack : |(Real.exp (lam i * t) - Real.exp (lam i * ((k : ℝ) * Δ))) -
                  Real.exp (lam i * ((k : ℝ) * Δ)) *
                    ((Real.exp (lam i * Δ) - 1) / (lam i * Δ) - 1)| ≤ 2 * E_max ^ 2 * L * Δ := by
                have hE_le : E_max * (L * Δ) ≤ E_max ^ 2 * (L * Δ) :=
                  mul_le_mul_of_nonneg_right (by nlinarith [hE_ge_one]) (by positivity)
                calc _ ≤ |Real.exp (lam i * t) - Real.exp (lam i * ((k : ℝ) * Δ))| +
                      |Real.exp (lam i * ((k : ℝ) * Δ))| *
                        |(Real.exp (lam i * Δ) - 1) / (lam i * Δ) - 1| := by
                          rw [← abs_mul]; exact abs_sub _ _
                  _ ≤ E_max * L * Δ + E_max * (E_max * L * Δ) :=
                      add_le_add hd1 (mul_le_mul hd3 hd2 (abs_nonneg _) (le_of_lt hE_pos))
                  _ ≤ E_max ^ 2 * L * Δ + E_max ^ 2 * L * Δ := by linarith [hE_le]
                  _ = 2 * E_max ^ 2 * L * Δ := by ring
              have hu1 : |u t| ≤ 1 := hu_bound t ⟨ht0, htT⟩
              calc |beta i| * |u t| * |(Real.exp (lam i * t) - Real.exp (lam i * ((k : ℝ) * Δ))) -
                    Real.exp (lam i * ((k : ℝ) * Δ)) *
                      ((Real.exp (lam i * Δ) - 1) / (lam i * Δ) - 1)|
                  ≤ B_max * 1 * (2 * E_max ^ 2 * L * Δ) :=
                    mul_le_mul (mul_le_mul hbeta_B hu1 (abs_nonneg _) (le_of_lt hB_pos)) hbrack
                      (abs_nonneg _) (by positivity)
                _ = 2 * B_max * E_max ^ 2 * L * Δ := by ring
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk_le),
            show (((k : ℕ) + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ = Δ by push_cast; ring] at hnorm
          exact hnorm
      _ = K₁ * Δ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp only [K₁, Δ]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
          field_simp [hN_ne]
  let ε : ℝ := C / ((m + 1 : ℕ) : ℝ)
  have hε_pos : 0 < ε := div_pos hC_pos (Nat.cast_pos.mpr (Nat.succ_pos m))
  let z : Fin n → ℝ := fun i ↦ ε⁻¹ * (x i - y i)
  have hz_mem : z ∈ R_d := hr₀ m fun i ↦ by
    dsimp only [z]
    rw [abs_mul, abs_of_pos (inv_pos.mpr hε_pos), inv_mul_le_iff₀ hε_pos]
    have hK_eq : K₁ * Δ = ε * r₀ := by
      dsimp only [ε, C, Δ, N]
      have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
      have hr_ne : r₀ ≠ 0 := ne_of_gt hr₀_pos
      push_cast; field_simp [hm_ne, hn_ne, hr_ne]
    linarith [hdiff_bound i]
  have hrd_conv : Convex ℝ R_d := by
    rw [show R_d = P_d.toLin' '' Set.Icc (-1) 1 from
      singleInputReachableRegion_eq_image_Icc _ _ _]
    exact (convex_Icc (-1) 1).linear_image P_d.toLin'
  have h1ε_pos : 0 < 1 + ε := by linarith
  have hcomb : (1 / (1 + ε)) • y + (ε / (1 + ε)) • z ∈ R_d :=
    hrd_conv hy_mem hz_mem (by positivity) (by positivity) (by field_simp)
  refine ⟨(1 / (1 + ε)) • y + (ε / (1 + ε)) • z, hcomb, ?_⟩
  change (1 + ε) • ((1 / (1 + ε)) • y + (ε / (1 + ε)) • z) = x
  ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, z]
  field_simp [ne_of_gt h1ε_pos, ne_of_gt hε_pos]; ring

/-- **Theorem 7 (diagonal strictly-increasing case)**: for a diagonal system `(Matrix.diagonal
lam, beta)` over `0 < T` with
strictly increasing nonzero eigenvalues `lam` and `λ_i + λ_j ≠ 0` (`i < j`),
`volume.real (ctSingleInputReachableRegion (Matrix.diagonal lam) beta T) =
  2 ^ n * |∏ i, beta i| * |ctSignedVolumeSum T lam|`. -/
theorem volumeReal_ctSingleInputReachableRegion_diagonal_of_strictMono {n : ℕ}
    {lam : Fin n → ℝ} (beta : Fin n → ℝ) (hlam_ne : ∀ i, lam i ≠ 0)
    (hlam_mono : StrictMono lam) (hlam_sum : ∀ i j, i < j → lam i + lam j ≠ 0)
    {T : ℝ} (hT : 0 < T) :
    volume.real (ctSingleInputReachableRegion (Matrix.diagonal lam) beta T) =
      2 ^ n * |∏ i : Fin n, beta i| * |ctSignedVolumeSum T lam| := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have huniv : ctSingleInputReachableRegion (Matrix.diagonal lam) beta T = Set.univ := by
      ext x; simp only [mem_ctSingleInputReachableRegion_iff, Set.mem_univ, iff_true]
      exact ⟨fun _ _ ↦ 0, measurable_const, fun _ _ _ ↦ by norm_num, fun i ↦ i.elim0⟩
    have huniv_fin : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv, Measure.real, volume_pi, Measure.pi_univ, Fin.prod_univ_zero, ENNReal.toReal_one,
      ctSignedVolumeSum_def, huniv_fin, Finset.sum_singleton]
    simp
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hbeta0 : ∃ i : Fin n, beta i = 0
  · rcases hbeta0 with ⟨i₀, hi₀⟩
    let K : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj i₀)
    have hK_ne : K ≠ ⊤ := fun htop ↦ by
      have h1 : (fun _ : Fin n ↦ (1 : ℝ)) ∈ K := htop ▸ Submodule.mem_top
      simp [K] at h1
    have hsub :
        ctSingleInputReachableRegion (Matrix.diagonal lam) beta T ⊆ (K : Set (Fin n → ℝ)) := by
      intro x hx; rw [mem_ctSingleInputReachableRegion_iff_scalar] at hx
      rcases hx with ⟨u, _, _, hx_int⟩
      change x i₀ = 0; rw [← hx_int i₀]
      have h0 : ∀ t : ℝ,
          (NormedSpace.exp (t • Matrix.diagonal lam) *ᵥ beta) i₀ * u t = 0 := fun t ↦ by
        have hsmul : t • Matrix.diagonal lam = Matrix.diagonal (fun j ↦ lam j * t) := by
          ext a b; simp [Matrix.diagonal, mul_comm]
        rw [hsmul, Matrix.exp_diagonal, Matrix.mulVec_diagonal, Pi.exp_def]
        simp [hi₀]
      simp [h0]
    have hvol0 : volume (ctSingleInputReachableRegion (Matrix.diagonal lam) beta T) = 0 :=
      measure_mono_null hsub (Measure.addHaar_submodule volume K hK_ne)
    rw [Measure.real, hvol0, ENNReal.toReal_zero,
      Finset.prod_eq_zero (Finset.mem_univ i₀) hi₀, abs_zero, mul_zero, zero_mul]
  · push Not at hbeta0
    obtain ⟨C, hC_pos, hupper⟩ := ctSingleInputReachableRegion_subset_one_add_smul_discrete hn
      hlam_ne hlam_mono.injective hbeta0 hT
    let Δ : ℕ → ℝ := fun m ↦ T / (((m + 1) * n : ℕ) : ℝ)
    let R_d : ℕ → Set (Fin n → ℝ) := fun m ↦ singleInputReachableRegion
      (Matrix.diagonal fun i ↦ Real.exp (lam i * Δ m))
      (fun i ↦ beta i * ((Real.exp (lam i * Δ m) - 1) / lam i)) ((m + 1) * n)
    let R_T := ctSingleInputReachableRegion (Matrix.diagonal lam) beta T
    have hΔ_pos : ∀ m : ℕ, 0 < Δ m := fun m ↦
      div_pos hT (Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos m) hn))
    have hvol_d : ∀ m : ℕ, volume.real (R_d m) =
        2 ^ n * |∏ i : Fin n, beta i| *
          ((∏ i : Fin n, |Real.exp (lam i * Δ m) - 1| / |lam i|) *
            |volumeFactorSum ((m + 1) * n) (fun i ↦ Real.exp (lam i * Δ m))|) := fun m ↦ by
      have hpos : ∀ i : Fin n, 0 < Real.exp (lam i * Δ m) := fun _ ↦ Real.exp_pos _
      have hmono : StrictMono (fun i ↦ Real.exp (lam i * Δ m)) := fun i j hij ↦
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (hlam_mono hij) (hΔ_pos m))
      rw [volumeReal_singleInputReachableRegion_diagonal_of_pos _ _ hpos hmono.injective]
      have hprod : |∏ i : Fin n, beta i * ((Real.exp (lam i * Δ m) - 1) / lam i)| =
          |∏ i : Fin n, beta i| * ∏ i : Fin n, |Real.exp (lam i * Δ m) - 1| / |lam i| := by
        rw [Finset.prod_mul_distrib, abs_mul]; congr 1
        rw [Finset.abs_prod]; simp_rw [abs_div]
      rw [hprod]; ring
    have hlim_d : Filter.Tendsto (fun m : ℕ ↦ volume.real (R_d m)) atTop
        (𝓝 (2 ^ n * |∏ i : Fin n, beta i| * |ctSignedVolumeSum T lam|)) := by
      simp_rw [hvol_d]
      exact tendsto_const_nhds.mul
        (tendsto_prod_mul_volumeFactorSum_ctSignedVolumeSum hn hlam_ne hlam_sum hT)
    have hlim_eps : Filter.Tendsto (fun m : ℕ ↦ (1 + C / ((m + 1 : ℕ) : ℝ)) ^ n) atTop (𝓝 1) := by
      have hden : Filter.Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop := by
        simp_rw [Nat.cast_add, Nat.cast_one]
        exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h0 : Filter.Tendsto (fun m : ℕ ↦ C / ((m + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hden
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow n
    have hlim_u :
        Filter.Tendsto (fun m : ℕ ↦ (1 + C / ((m + 1 : ℕ) : ℝ)) ^ n * volume.real (R_d m))
        atTop (𝓝 (2 ^ n * |∏ i : Fin n, beta i| * |ctSignedVolumeSum T lam|)) := by
      simpa using hlim_eps.mul hlim_d
    have hcomp : ∀ m : ℕ, IsCompact (R_d m) := fun m ↦ by
      let P_m := singleInputControllabilityMatrix
        (Matrix.diagonal fun i ↦ Real.exp (lam i * Δ m))
        (fun i ↦ beta i * ((Real.exp (lam i * Δ m) - 1) / lam i)) ((m + 1) * n)
      rw [show R_d m = P_m.toLin' '' Set.Icc (-1) 1 from
        singleInputReachableRegion_eq_image_Icc _ _ _]
      exact isCompact_Icc.image P_m.toLin'.continuous_of_finiteDimensional
    have hle_lo : ∀ m : ℕ, volume.real (R_d m) ≤ volume.real R_T := fun m ↦ by
      have hsub := discrete_subset_ctSingleInputReachableRegion lam beta hlam_ne hT
        (Nat.mul_pos (Nat.succ_pos m) hn)
      have hfin : volume ((1 + C / ((m + 1 : ℕ) : ℝ)) • R_d m) ≠ ⊤ :=
        ne_of_lt (((hcomp m).smul _).measure_lt_top)
      exact ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono (hupper m)))
        (measure_mono hsub)
    have hle_hi : ∀ m : ℕ, volume.real R_T ≤
        (1 + C / ((m + 1 : ℕ) : ℝ)) ^ n * volume.real (R_d m) := fun m ↦ by
      have hfin : volume ((1 + C / ((m + 1 : ℕ) : ℝ)) • R_d m) ≠ ⊤ :=
        ne_of_lt (((hcomp m).smul _).measure_lt_top)
      have hsmul : volume.real ((1 + C / ((m + 1 : ℕ) : ℝ)) • R_d m) =
          (1 + C / ((m + 1 : ℕ) : ℝ)) ^ n * volume.real (R_d m) := by
        rw [Measure.real, Measure.addHaar_smul_of_nonneg volume (by positivity),
          Module.finrank_fin_fun ℝ, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (by positivity) n), ← Measure.real]
      rw [← hsmul]
      exact ENNReal.toReal_mono hfin (measure_mono (hupper m))
    exact tendsto_nhds_unique tendsto_const_nhds
      (tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_d hlim_u hle_lo hle_hi)

end Papers.arxiv_2210_08480
