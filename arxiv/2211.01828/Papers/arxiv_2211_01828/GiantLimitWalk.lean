module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Curien, "Erd\"os-R\'enyi
   Poissonized", arXiv:2211.01828, https://arxiv.org/abs/2211.01828. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Geometric
public import Papers.arxiv_2211_01828.FluidLimit

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Fixed-Horizon Limit Walk, Global Argmin `ℐ`, and Geometric Law of `K_c`

This module formalizes the fixed-horizon convergence, giant-start convergence, and geometric
pre-giant component law from Section 2.2 ("Refined estimates — CLT for the giant") of Nicolas
Curien's *Erdős–Rényi Poissonized* (`arXiv:2211.01828`, lines 262–265):

1. **Fixed-horizon limit on `ℕ → ℤ`**: for `c > 0`, the Lukasiewicz exploration walk
   `(S^{(n)}_k)_{k ≥ 0}` of `G_{Poi}(n, c / n)` converges in distribution on `ℕ → ℤ` (product
   topology) to `limitWalk c ω k = 𝒩(c k) - k` (`tendstoInDistribution_lukasiewiczWalk_limitWalk`).
2. **Global argmin `ℐ` and concavity coupling**: for `c > 1` and `0 < ε < β(c) / 2`, the giant
   start time `giantStartIndex ε n` converges in distribution to `limitGiantStart c`, and the
   count of stack components explored before the giant (`componentsBeforeGiant ε n`) converges in
   distribution to `limitComponentsBeforeGiant c` (`tendstoInDistribution_giantStartIndex`,
   `tendstoInDistribution_componentsBeforeGiant`).
3. **Geometric law of `K_c` and sign discrepancy witness**: the repaired count
   `limitComponentsBeforeGiant c ω = ℐ - 𝒩(c ℐ)` follows `geometricMeasure β(c)`
   (`hasLaw_limitComponentsBeforeGiant`), while the paper's literal formula
   `limitWalk c ω (limitGiantStart c ω) = 𝒩(c ℐ) - ℐ` is everywhere nonpositive and strictly
   negative with exact probability `1 - β(c) > 0` (`erratum_Kc_sign_negative`).

## Source correspondence

`PoissonER.tex` (lines 262–265):
- Fixed-horizon walk convergence (line 265): `limitWalk`,
  `tendstoInDistribution_lukasiewiczWalk_limitWalk`.
- Convergence of `I^{(n)} → ℐ` and `K_c` (line 265): `globalArgmin`, `limitGiantStart`,
  `componentsBeforeGiant`, `limitComponentsBeforeGiant`, `tendstoInDistribution_giantStartIndex`,
  `tendstoInDistribution_componentsBeforeGiant`, `hasLaw_limitComponentsBeforeGiant`,
  `erratum_Kc_sign_negative`.

## Formalization notes

In `arXiv:2211.01828` (line 265), `K_c = 𝒩(c · ℐ) - ℐ` has the reversed sign and takes
nonpositive integer values, being strictly negative with probability `1 - β(c) > 0`
(`erratum_Kc_sign_negative`). The negated nonnegative count `ℐ - 𝒩(c · ℐ)`
(`limitComponentsBeforeGiant c`) has the stated geometric law with success parameter `β(c)`
(`hasLaw_limitComponentsBeforeGiant`, see `README.md`).
-/

public section

namespace Papers.arxiv_2211_01828

open Filter MeasureTheory ProbabilityTheory SimpleGraph Topology
open scoped ENNReal NNReal Finset

/-! ### 1. Fixed-Horizon Limit Walk and Convergence on `ℕ → ℤ` -/

/-- The fixed-horizon limiting Lukasiewicz walk `k ↦ 𝒩(c k) - k` on `stdExpSpace`. -/
@[expose] noncomputable def limitWalk (c : ℝ) (ω : ℕ → ℝ) (k : ℕ) : ℤ :=
  (stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω : ℤ) - (k : ℤ)

/-- Definitional unfolding of `limitWalk`. -/
theorem limitWalk_def (c : ℝ) (ω : ℕ → ℝ) (k : ℕ) :
    limitWalk c ω k = (stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω : ℤ) - (k : ℤ) := rfl

/-- At `k = 0`, `limitWalk c ω 0 = 0`. -/
@[simp]
theorem limitWalk_zero (c : ℝ) (ω : ℕ → ℝ) : limitWalk c ω 0 = 0 := by
  simp [limitWalk_def]

/-- Every single-step increment of `limitWalk c ω` is at least `-1`. -/
theorem neg_one_le_limitWalk_sub (c : ℝ) (ω : ℕ → ℝ) (k : ℕ) :
    -1 ≤ limitWalk c ω (k + 1) - limitWalk c ω k := by
  rw [limitWalk_def, limitWalk_def]
  have hmono : stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω ≤
      stdPoissonProcess (Real.toNNReal c * ((k + 1 : ℕ) : ℝ≥0)) ω :=
    monotone_stdPoissonProcess ω
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ k)) zero_le)
  omega

/-- Coordinatewise measurability of `limitWalk c`. -/
@[fun_prop]
theorem measurable_limitWalk (c : ℝ) (k : ℕ) : Measurable (fun ω ↦ limitWalk c ω k) :=
  (measurable_of_countable (fun m : ℕ ↦ (m : ℤ) - (k : ℤ))).comp
    (measurable_stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)))

/-- Pathwise measurability of `limitWalk c : (ℕ → ℝ) → (ℕ → ℤ)`. -/
@[fun_prop]
theorem measurable_limitWalk_path (c : ℝ) : Measurable (limitWalk c) :=
  measurable_pi_iff.mpr (measurable_limitWalk c)

/-- Almost surely under `stdExpSpace`, `limitWalk c ω k → +∞` for every `c > 1`. -/
theorem ae_tendsto_limitWalk_atTop {c : ℝ} (hc : 1 < c) :
    ∀ᵐ ω ∂stdExpSpace, Tendsto (limitWalk c ω) atTop atTop := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hcoe : (Real.toNNReal c : ℝ) = c := Real.coe_toNNReal c hc0.le
  filter_upwards [ae_tendsto_stdPoissonProcess_div] with ω hω
  have ht_top : Tendsto (fun k : ℕ ↦ Real.toNNReal c * (k : ℝ≥0)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨K, hK⟩ := exists_nat_ge ((b : ℝ) / c)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hcoe, NNReal.coe_natCast]
    calc (b : ℝ) = c * ((b : ℝ) / c) := (mul_div_cancel₀ _ hc0.ne').symm
      _ ≤ c * (K : ℝ) := mul_le_mul_of_nonneg_left hK hc0.le
      _ ≤ c * (k : ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hc0.le
  have hdiv : Tendsto (fun k : ℕ ↦
      (stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω : ℝ) / (c * (k : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, NNReal.coe_mul, hcoe, NNReal.coe_natCast] using hω.comp ht_top
  have hη : 0 < (c - 1) / (2 * c) := div_pos (sub_pos.mpr hc) (by positivity)
  have hlin : Tendsto (fun k : ℕ ↦ ((c - 1) / 2) * (k : ℝ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (half_pos (sub_pos.mpr hc)) tendsto_natCast_atTop_atTop
  have hreal : Tendsto (fun k : ℕ ↦ (limitWalk c ω k : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hdiv.eventually (Ioi_mem_nhds (show 1 - (c - 1) / (2 * c) < 1 by linarith)),
      eventually_ge_atTop 1] with k hk hk1
    have hck : 0 < c * (k : ℝ) := mul_pos hc0 (Nat.cast_pos.mpr hk1)
    have hmul := (lt_div_iff₀ hck).mp hk
    have hcalc : (1 - (c - 1) / (2 * c)) * (c * (k : ℝ)) = ((c + 1) / 2) * (k : ℝ) := by
      field_simp [hc0.ne']; ring
    rw [limitWalk_def]; push_cast; linarith
  rw [Filter.tendsto_atTop_atTop] at hreal ⊢
  intro z
  obtain ⟨K, hK⟩ := hreal (z : ℝ)
  exact ⟨K, fun k hk ↦ Int.cast_le (R := ℝ).mp (hK k hk)⟩

/-- Coupled Poisson-process realization of the `G_{Poi}(n, c / n)` Lukasiewicz walk on
`stdExpSpace`. -/
@[expose] noncomputable def coupledWalk (c : ℝ) (n : ℕ) (ω : ℕ → ℝ) (k : ℕ) : ℤ :=
  (stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k) ω : ℤ) - (k : ℤ)

/-- Definitional unfolding of `coupledWalk`. -/
theorem coupledWalk_def (c : ℝ) (n : ℕ) (ω : ℕ → ℝ) (k : ℕ) :
    coupledWalk c n ω k =
      (stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k) ω : ℤ) - (k : ℤ) := rfl

/-- At `k = 0`, `coupledWalk c n ω 0 = 0`. -/
@[simp]
theorem coupledWalk_zero (c : ℝ) (n : ℕ) (ω : ℕ → ℝ) : coupledWalk c n ω 0 = 0 := by
  simp [coupledWalk_def]

/-- Coordinatewise measurability of `coupledWalk c n`. -/
@[fun_prop]
theorem measurable_coupledWalk (c : ℝ) (n k : ℕ) :
    Measurable (fun ω ↦ coupledWalk c n ω k) :=
  (measurable_of_countable (fun m : ℕ ↦ (m : ℤ) - (k : ℤ))).comp
    (measurable_stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k))

/-- Pathwise measurability of `coupledWalk c n : (ℕ → ℝ) → (ℕ → ℤ)`. -/
@[fun_prop]
theorem measurable_coupledWalk_path (c : ℝ) (n : ℕ) : Measurable (coupledWalk c n) :=
  measurable_pi_iff.mpr (measurable_coupledWalk c n)

/-- Every single-step increment of `coupledWalk c n ω` is at least `-1`. -/
theorem neg_one_le_coupledWalk_sub (c : ℝ) (n : ℕ) (ω : ℕ → ℝ) (k : ℕ) :
    -1 ≤ coupledWalk c n ω (k + 1) - coupledWalk c n ω k := by
  rw [coupledWalk_def, coupledWalk_def]
  have hmono : stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k) ω ≤
      stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) (k + 1)) ω :=
    monotone_stdPoissonProcess ω (monotone_lukaRate _ _ (Nat.le_succ k))
  omega

/-- Discrete intermediate value property for skip-free downward integer walks. -/
theorem exists_eq_of_neg_one_le_step {S : ℕ → ℤ} (hstep : ∀ i, -1 ≤ S (i + 1) - S i)
    {a b : ℕ} (hab : a ≤ b) {m : ℤ} (ha : m ≤ S a) (hb : S b ≤ m) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ S i = m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction d with
  | zero => exact ⟨a, le_rfl, le_rfl, le_antisymm (by simpa using hb) ha⟩
  | succ d ih =>
    by_cases hhit : S (a + (d + 1)) = m
    · exact ⟨a + (d + 1), Nat.le_add_right a (d + 1), le_rfl, hhit⟩
    · have hlt : S (a + (d + 1)) < m := lt_of_le_of_ne hb hhit
      have hprev : S (a + d) ≤ m := by
        have hs := hstep (a + d)
        rw [show a + d + 1 = a + (d + 1) by ring] at hs; omega
      obtain ⟨i, hai, hid, hi⟩ := ih hprev
      exact ⟨i, hai, hid.trans (Nat.le_succ _), hi⟩

/-- Every level `m ≤ coupledWalk c n ω a` is attained at some time `i ≥ a`. -/
theorem exists_coupledWalk_eq (c : ℝ) (n : ℕ) (ω : ℕ → ℝ) {a : ℕ} {m : ℤ}
    (hm : m ≤ coupledWalk c n ω a) : ∃ i ≥ a, coupledWalk c n ω i = m := by
  let b : ℕ := a + stdPoissonProcess (n : ℝ≥0) ω + m.natAbs
  have hle_n : lukaRate (n : ℝ≥0) (sparseEdgeProb c n) b ≤ (n : ℝ≥0) := by
    rw [← NNReal.coe_le_coe, coe_lukaRate, NNReal.coe_natCast]
    have hpow : 0 ≤ (1 - (sparseEdgeProb c n : ℝ)) ^ b :=
      pow_nonneg (sub_nonneg.mpr (unitInterval.le_one _)) b
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : coupledWalk c n ω b ≤ m := by
    have hmono : stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) b) ω ≤
        stdPoissonProcess (n : ℝ≥0) ω := monotone_stdPoissonProcess ω hle_n
    rw [coupledWalk_def]; dsimp only [b] at hmono ⊢; omega
  obtain ⟨i, hai, _, hi⟩ := exists_eq_of_neg_one_le_step (neg_one_le_coupledWalk_sub c n ω)
    (by omega : a ≤ b) hm hb
  exact ⟨i, hai, hi⟩

/-- Simultaneous equality in law between `lukasiewiczWalk` under `G_{Poi}(n, c / n)` and
`coupledWalk c n` on `stdExpSpace`. -/
theorem identDistrib_lukasiewiczWalk_coupledWalk (c : ℝ) (n : ℕ) :
    IdentDistrib lukasiewiczWalk (coupledWalk c n)
      (poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdExpSpace :=
  identDistrib_lukasiewiczWalk_stdPoissonProcess (n : ℝ≥0) (sparseEdgeProb c n)

private lemma measurableSet_of_depends_on_le (M : ℕ) (P : (ℕ → ℤ) → Prop)
    (hP : ∀ S₁ S₂ : ℕ → ℤ, (∀ k ≤ M, S₁ k = S₂ k) → (P S₁ ↔ P S₂)) :
    MeasurableSet {S : ℕ → ℤ | P S} := by
  let proj : (ℕ → ℤ) → (Fin (M + 1) → ℤ) := fun S i ↦ S i.1
  let A : Set (Fin (M + 1) → ℤ) := {v | P fun k ↦ if hk : k < M + 1 then v ⟨k, hk⟩ else 0}
  have heq : {S : ℕ → ℤ | P S} = proj ⁻¹' A := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, proj]
    exact hP S _ fun k hk ↦ by simp [Nat.lt_succ_of_le hk]
  rw [heq]
  exact (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (Set.to_countable A).measurableSet

private lemma tendsto_sum_range_real {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 (g i))) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range k, f i n) atTop (𝓝 (∑ i ∈ Finset.range k, g i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf k)

private lemma tendsto_sum_range_ennreal {f : ℕ → ℕ → ℝ≥0∞}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range k, f i n) atTop (𝓝 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    simpa only [add_zero] using ih.add (hf k)

private lemma tendsto_lukaRate_sparse {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ)) atTop
      (𝓝 (c * (k : ℝ))) := by
  have hsum : Tendsto (fun n : ℕ ↦ c * ∑ i ∈ Finset.range k, (1 - c / (n : ℝ)) ^ i) atTop
      (𝓝 (c * (k : ℝ))) := by
    have hterm (i : ℕ) : Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ i) atTop (𝓝 1) := by
      have h0 := tendsto_const_div_atTop_nhds_zero_nat c
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow i
    have hfin := tendsto_sum_range_real hterm k
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using hfin.const_mul c
  refine hsum.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max c 1))] with n hn
  have hcn : c ≤ (n : ℝ) := (le_max_left c 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le zero_lt_one ((le_max_right c 1).trans hn)
  rw [coe_lukaRate, coe_sparseEdgeProb hc.le hcn, NNReal.coe_natCast]
  have hgeom := geom_sum_mul_neg (1 - c / (n : ℝ)) k
  have hsub : 1 - (1 - c / (n : ℝ)) = c / (n : ℝ) := by ring
  rw [hsub] at hgeom
  calc c * ∑ i ∈ Finset.range k, (1 - c / (n : ℝ)) ^ i
      = (n : ℝ) * ((∑ i ∈ Finset.range k, (1 - c / (n : ℝ)) ^ i) * (c / (n : ℝ))) := by
          field_simp [hn_pos.ne']
    _ = (n : ℝ) * (1 - (1 - c / (n : ℝ)) ^ k) := by rw [hgeom]

private lemma stdExpSpace_stdPoissonProcess_ne (a b : ℝ≥0) :
    stdExpSpace {ω | stdPoissonProcess a ω ≠ stdPoissonProcess b ω} =
      ENNReal.ofReal (1 - Real.exp (-|(a : ℝ) - (b : ℝ)|)) := by
  wlog hab : a ≤ b generalizing a b
  · have hsym : {ω | stdPoissonProcess a ω ≠ stdPoissonProcess b ω} =
        {ω | stdPoissonProcess b ω ≠ stdPoissonProcess a ω} := by ext ω; simp [ne_comm]
    rw [hsym, abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have hsub : {ω | stdPoissonProcess a ω ≠ stdPoissonProcess b ω} =
      (fun ω ↦ stdPoissonProcess b ω - stdPoissonProcess a ω) ⁻¹' ({0}ᶜ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_singleton_iff, ne_eq]
    have hle : stdPoissonProcess a ω ≤ stdPoissonProcess b ω := monotone_stdPoissonProcess ω hab
    omega
  have hlaw := hasLaw_sub_stdPoissonProcess hab
  rw [hsub, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
    (measurableSet_singleton 0).compl, hlaw.map_eq,
    prob_compl_eq_one_sub (measurableSet_singleton 0), poissonMeasure_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, NNReal.coe_sub hab,
    abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hab)), neg_neg,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
  congr 3; ring

/-- For any fixed horizon `M : ℕ`, `coupledWalk c n` and `limitWalk c` agree identically on
`[0, M]` with probability tending to `1`. -/
theorem tendsto_prob_coupledWalk_ne_upto {c : ℝ} (hc : 0 < c) (M : ℕ) :
    Tendsto (fun n : ℕ ↦ stdExpSpace {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k})
      atTop (𝓝 0) := by
  have hterm (k : ℕ) : Tendsto (fun n : ℕ ↦
      stdExpSpace {ω | stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k) ω ≠
        stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω}) atTop (𝓝 0) := by
    have hlim : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (1 - Real.exp (-|(lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) -
          ((Real.toNNReal c * (k : ℝ≥0) : ℝ≥0) : ℝ)|))) atTop (𝓝 0) := by
      have hrate : Tendsto (fun n : ℕ ↦ (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) -
          ((Real.toNNReal c * (k : ℝ≥0) : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
        simpa [NNReal.coe_mul, Real.coe_toNNReal c hc.le, NNReal.coe_natCast, sub_self] using
          (tendsto_lukaRate_sparse hc k).sub_const (c * (k : ℝ))
      have hexp : Tendsto (fun n : ℕ ↦
          1 - Real.exp (-|(lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k : ℝ) -
            ((Real.toNNReal c * (k : ℝ≥0) : ℝ≥0) : ℝ)|)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (Real.continuous_exp.continuousAt.tendsto.comp hrate.abs.neg)
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
    exact hlim.congr fun n ↦ (stdExpSpace_stdPoissonProcess_ne _ _).symm
  have hsum := tendsto_sum_range_ennreal hterm (M + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hsub : {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} ⊆
      ⋃ k ∈ Finset.range (M + 1),
        {ω | stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k) ω ≠
          stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω} := by
    rintro ω ⟨k, hk, hne⟩
    refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) ?_
    intro heq
    apply hne; rw [coupledWalk_def, limitWalk_def, heq]
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)

/-- **Fixed-horizon convergence in distribution (`arXiv:2211.01828`, Section 2.2, line 265)**:
for every `c > 0`, the full Lukasiewicz walk `(S^{(n)}_k)_{k ≥ 0}` under `G_{Poi}(n, c / n)`
converges in distribution on `ℕ → ℤ` (with product topology) to `limitWalk c`. -/
theorem tendstoInDistribution_lukasiewiczWalk_limitWalk {c : ℝ} (hc : 0 < c) :
    TendstoInDistribution (fun (_ : ℕ) g ↦ lukasiewiczWalk g) atTop (limitWalk c)
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdExpSpace := by
  have hW_dist : TendstoInDistribution (coupledWalk c) atTop (limitWalk c)
      (fun _ ↦ stdExpSpace) stdExpSpace := by
    rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun n ↦ (measurable_coupledWalk_path c n).aemeasurable)
      (measurable_limitWalk_path c).aemeasurable]
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := ‖f‖ + 1
    have hB_pos : 0 < B := by positivity
    have hdiff_le : ∀ x y : ℕ → ℤ, |f x - f y| ≤ 2 * B := fun x y ↦ by
      have hx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
      have hy : |f y| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y
      linarith [(abs_sub (f x) (f y)).trans (add_le_add hx hy)]
    let V (M : ℕ) : Set (ℕ → ℤ) :=
      {x | ∀ y z : ℕ → ℤ, (∀ k ≤ M, y k = x k) → (∀ k ≤ M, z k = x k) → |f y - f z| < ε / 3}
    have hV_meas (M : ℕ) : MeasurableSet (V M) :=
      measurableSet_of_depends_on_le M _ fun x₁ x₂ hx ↦ by
        refine forall₂_congr fun y z ↦ ?_
        have h1 : (∀ k ≤ M, y k = x₁ k) ↔ (∀ k ≤ M, y k = x₂ k) :=
          forall₂_congr fun k hk ↦ by rw [hx k hk]
        have h2 : (∀ k ≤ M, z k = x₁ k) ↔ (∀ k ≤ M, z k = x₂ k) :=
          forall₂_congr fun k hk ↦ by rw [hx k hk]
        rw [h1, h2]
    have hV_anti : Antitone (fun M ↦ (V M)ᶜ) := fun M₁ M₂ hM x hx hx1 ↦ hx fun y z hy hz ↦
      hx1 y z (fun k hk ↦ hy k (hk.trans hM)) (fun k hk ↦ hz k (hk.trans hM))
    have hV_inter : ⋂ M : ℕ, (V M)ᶜ = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false,
        not_forall, not_not]
      have hcont := f.continuous.continuousAt (x := x)
      have hmem : f ⁻¹' Metric.ball (f x) (ε / 6) ∈ 𝓝 x :=
        hcont (Metric.ball_mem_nhds (f x) (by positivity))
      rw [nhds_pi, Filter.mem_pi] at hmem
      obtain ⟨s, hs, t, ht, hst⟩ := hmem
      let M : ℕ := hs.toFinset.sup id
      refine ⟨M, fun y z hy hz ↦ ?_⟩
      have hy_mem : y ∈ Set.pi s t := fun k hk ↦ by
        have hkM : k ≤ M := Finset.le_sup (f := id) (hs.mem_toFinset.mpr hk)
        rw [hy k hkM]; exact mem_of_mem_nhds (ht k)
      have hz_mem : z ∈ Set.pi s t := fun k hk ↦ by
        have hkM : k ≤ M := Finset.le_sup (f := id) (hs.mem_toFinset.mpr hk)
        rw [hz k hkM]; exact mem_of_mem_nhds (ht k)
      have hdy : |f y - f x| < ε / 6 := by simpa [Real.dist_eq] using hst hy_mem
      have hdz : |f z - f x| < ε / 6 := by simpa [Real.dist_eq] using hst hz_mem
      have htri : |f y - f z| ≤ |f y - f x| + |f z - f x| := by
        simpa [Real.dist_eq] using dist_triangle_right (f y) (f z) (f x)
      linarith
    have htail_lim : Tendsto (fun M ↦ stdExpSpace (limitWalk c ⁻¹' (V M)ᶜ)) atTop (𝓝 0) := by
      have h0 : stdExpSpace (⋂ M : ℕ, limitWalk c ⁻¹' (V M)ᶜ) = 0 := by
        rw [← Set.preimage_iInter, hV_inter, Set.preimage_empty, measure_empty]
      simpa only [Function.comp_def, h0] using
        tendsto_measure_iInter_atTop
          (fun M ↦ ((measurable_limitWalk_path c) (hV_meas M).compl).nullMeasurableSet)
          (fun _ _ hM ↦ Set.preimage_mono (hV_anti hM))
          ⟨0, measure_ne_top stdExpSpace _⟩
    have hη : 0 < ENNReal.ofReal (ε / (6 * B)) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨M, hM⟩ := (htail_lim.eventually (Iio_mem_nhds hη)).exists
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_prob_coupledWalk_ne_upto hc M).eventually (Iio_mem_nhds hη))
    refine ⟨N, fun n hn ↦ ?_⟩
    let Ebad : Set (ℕ → ℝ) := (limitWalk c ⁻¹' (V M)ᶜ) ∪
      {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k}
    have hEbad_meas : MeasurableSet Ebad :=
      ((measurable_limitWalk_path c) (hV_meas M).compl).union <| by
        have hbi : {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} =
            ⋃ k ∈ Finset.range (M + 1), {ω | coupledWalk c n ω k ≠ limitWalk c ω k} := by
          ext ω; simp
        rw [hbi]
        exact Finset.measurableSet_biUnion _ fun k _ ↦
          (measurableSet_eq_fun (measurable_coupledWalk c n k) (measurable_limitWalk c k)).compl
    have hEbad_lt : stdExpSpace.real Ebad < ε / (3 * B) := by
      have hmeas_lt : stdExpSpace Ebad < ENNReal.ofReal (ε / (3 * B)) := by
        calc stdExpSpace Ebad
            ≤ stdExpSpace (limitWalk c ⁻¹' (V M)ᶜ) +
                stdExpSpace {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} :=
              measure_union_le _ _
          _ < ENNReal.ofReal (ε / (6 * B)) + ENNReal.ofReal (ε / (6 * B)) :=
              ENNReal.add_lt_add hM (hN n hn)
          _ = ENNReal.ofReal (ε / (3 * B)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; field_simp [hB_pos.ne']; ring
      have hreal := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hmeas_lt
      rwa [ENNReal.toReal_ofReal (by positivity)] at hreal
    have hfW_int : Integrable (fun ω ↦ f (coupledWalk c n ω)) stdExpSpace :=
      Integrable.of_bound
        (f.continuous.measurable.comp (measurable_coupledWalk_path c n)).aestronglyMeasurable
        ‖f‖ (.of_forall fun ω ↦ f.norm_coe_le_norm _)
    have hfL_int : Integrable (fun ω ↦ f (limitWalk c ω)) stdExpSpace :=
      Integrable.of_bound
        (f.continuous.measurable.comp (measurable_limitWalk_path c)).aestronglyMeasurable
        ‖f‖ (.of_forall fun ω ↦ f.norm_coe_le_norm _)
    have hbound : ∀ ω, |f (coupledWalk c n ω) - f (limitWalk c ω)| ≤
        ε / 3 + Ebad.indicator (fun _ ↦ 2 * B) ω := by
      intro ω
      by_cases hω : ω ∈ Ebad
      · rw [Set.indicator_of_mem hω]; linarith [hdiff_le (coupledWalk c n ω) (limitWalk c ω)]
      · rw [Set.indicator_of_notMem hω, add_zero]
        simp only [Ebad, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
          not_or, not_not, not_exists, not_and] at hω
        exact (hω.1 (coupledWalk c n ω) (limitWalk c ω) hω.2 (fun _ _ ↦ rfl)).le
    have hdom_int : Integrable (fun ω ↦ ε / 3 + Ebad.indicator (fun _ ↦ 2 * B) ω) stdExpSpace :=
      (integrable_const _).add ((integrable_const (2 * B)).indicator hEbad_meas)
    rw [Real.dist_eq, ← integral_sub hfW_int hfL_int]
    calc |∫ ω, (f (coupledWalk c n ω) - f (limitWalk c ω)) ∂stdExpSpace|
        ≤ ∫ ω, |f (coupledWalk c n ω) - f (limitWalk c ω)| ∂stdExpSpace :=
          abs_integral_le_integral_abs
      _ ≤ ∫ ω, (ε / 3 + Ebad.indicator (fun _ ↦ 2 * B) ω) ∂stdExpSpace :=
          integral_mono (hfW_int.sub hfL_int).abs hdom_int hbound
      _ = ε / 3 + 2 * B * stdExpSpace.real Ebad := by
          rw [integral_add (integrable_const _) ((integrable_const (2 * B)).indicator hEbad_meas),
            integral_const, probReal_univ, smul_eq_mul, one_mul,
            integral_indicator_const _ hEbad_meas, smul_eq_mul, mul_comm]
      _ < ε / 3 + 2 * B * (ε / (3 * B)) := by nlinarith
      _ = ε := by field_simp [hB_pos.ne']; ring
  refine ⟨fun _ ↦ (measurable_pi_iff.mpr measurable_lukasiewiczWalk).aemeasurable,
    hW_dist.aemeasurable_limit,
    hW_dist.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact (identDistrib_lukasiewiczWalk_coupledWalk c n).map_eq.symm

/-! ### 2. Global Argmin `ℐ`, Concavity Coupling, and `K_c` -/

/-- Earliest global minimizer of a walk `S : ℕ → ℤ`, defaulting to `0` if `S` attains no global
minimum. -/
@[expose] noncomputable def globalArgmin (S : ℕ → ℤ) : ℕ := by
  classical
  exact if h : ∃ i : ℕ, ∀ j : ℕ, S i ≤ S j then Nat.find h else 0

/-- Definitional unfolding of `globalArgmin`. -/
theorem globalArgmin_def (S : ℕ → ℤ) :
    globalArgmin S = by
      classical exact if h : ∃ i : ℕ, ∀ j : ℕ, S i ≤ S j then Nat.find h else 0 := rfl

/-- Whenever `S` attains a global minimum, `globalArgmin S` minimizes `S` globally. -/
theorem globalArgmin_le {S : ℕ → ℤ} (h : ∃ i : ℕ, ∀ j : ℕ, S i ≤ S j) (j : ℕ) :
    S (globalArgmin S) ≤ S j := by
  classical
  simpa only [globalArgmin_def, h, ↓reduceDIte] using Nat.find_spec h j

/-- Every index strictly earlier than `globalArgmin S` has strictly larger value. -/
theorem globalArgmin_lt {S : ℕ → ℤ} {j : ℕ} (hj : j < globalArgmin S) :
    S (globalArgmin S) < S j := by
  classical
  by_cases h : ∃ i : ℕ, ∀ k : ℕ, S i ≤ S k
  · have hmin := globalArgmin_le h j
    refine lt_of_le_of_ne hmin fun heq ↦ ?_
    have hj_all : ∀ k, S j ≤ S k := fun k ↦ heq ▸ globalArgmin_le h k
    have hle : globalArgmin S ≤ j := by
      simp only [globalArgmin_def, h, ↓reduceDIte]
      exact Nat.find_min' h hj_all
    omega
  · simp only [globalArgmin_def, h, ↓reduceDIte] at hj; omega

/-- If `S k > S 0` for all `k > M`, then `globalArgmin S = earliestArgminOn S 0 M`. -/
theorem globalArgmin_eq_earliestArgminOn {S : ℕ → ℤ} {M : ℕ} (hM : ∀ k > M, S 0 < S k) :
    globalArgmin S = earliestArgminOn S 0 M := by
  set i₀ := earliestArgminOn S 0 M
  have hi₀_min0 : S i₀ ≤ S 0 := earliestArgminOn_min le_rfl (Nat.zero_le M)
  have hi₀_all : ∀ j : ℕ, S i₀ ≤ S j := fun j ↦ by
    by_cases hj : j ≤ M
    · exact earliestArgminOn_min (Nat.zero_le j) hj
    · linarith [hM j (not_le.mp hj)]
  have hex : ∃ i : ℕ, ∀ j : ℕ, S i ≤ S j := ⟨i₀, hi₀_all⟩
  have hle1 : globalArgmin S ≤ i₀ := by
    classical
    simp only [globalArgmin_def, hex, ↓reduceDIte]
    exact Nat.find_min' hex hi₀_all
  refine le_antisymm hle1 ?_
  by_contra! hlt
  have hltS : S i₀ < S (globalArgmin S) :=
    earliestArgminOn_lt (S := S) (a := 0) (b := M) (Nat.zero_le _) hlt
  have hleS : S (globalArgmin S) ≤ S i₀ := globalArgmin_le hex i₀
  omega

/-- Measurability of `globalArgmin : (ℕ → ℤ) → ℕ`. -/
@[fun_prop]
theorem measurable_globalArgmin : Measurable globalArgmin := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun k _ ↦ ?_
  have hle_meas (a b : ℕ) : MeasurableSet {S : ℕ → ℤ | S a ≤ S b} :=
    measurableSet_le (measurable_pi_apply a) (measurable_pi_apply b)
  have hlt_meas (a b : ℕ) : MeasurableSet {S : ℕ → ℤ | S a < S b} :=
    measurableSet_lt (measurable_pi_apply a) (measurable_pi_apply b)
  by_cases hk : k = 0
  · subst hk
    have hset : globalArgmin ⁻¹' {0} =
        (⋂ j : ℕ, {S : ℕ → ℤ | S 0 ≤ S j}) ∪ (⋂ i : ℕ, ⋃ j : ℕ, {S : ℕ → ℤ | S j < S i}) := by
      classical
      ext S
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iInter,
        Set.mem_iUnion, Set.mem_ofPred_eq, globalArgmin_def]
      by_cases hex : ∃ i, ∀ j, S i ≤ S j
      · simp only [hex, ↓reduceDIte, Nat.find_eq_zero]
        exact ⟨Or.inl, fun h ↦ h.elim id fun hno ↦ by
          obtain ⟨i, hi⟩ := hex; obtain ⟨j, hj⟩ := hno i; linarith [hi j]⟩
      · simp only [hex, ↓reduceDIte, true_iff]
        right; push Not at hex; exact hex
    rw [hset]
    exact (MeasurableSet.iInter fun j ↦ hle_meas 0 j).union
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun j ↦ hlt_meas j i)
  · have hset : globalArgmin ⁻¹' {k} =
        (⋂ j : ℕ, {S : ℕ → ℤ | S k ≤ S j}) ∩
          (⋂ i ∈ Finset.range k, ⋃ j : ℕ, {S : ℕ → ℤ | S j < S i}) := by
      classical
      ext S
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Finset.mem_range, Set.mem_iUnion, Set.mem_ofPred_eq, globalArgmin_def]
      by_cases hex : ∃ i, ∀ j, S i ≤ S j
      · simp only [hex, ↓reduceDIte, Nat.find_eq_iff, not_forall, not_le]
      · simp only [hex, ↓reduceDIte]
        exact ⟨fun h0 ↦ absurd h0.symm hk, fun ⟨hmin, _⟩ ↦ absurd ⟨k, hmin⟩ hex⟩
    rw [hset]
    exact (MeasurableSet.iInter fun j ↦ hle_meas k j).inter
      (Finset.measurableSet_biInter _ fun i _ ↦ MeasurableSet.iUnion fun j ↦ hlt_meas j i)

/-- Measurability of evaluating a measurable integer-valued process at a measurable random time. -/
theorem measurable_eval_at {Ω : Type*} [MeasurableSpace Ω] {S : Ω → ℕ → ℤ}
    (hS : ∀ k, Measurable fun ω ↦ S ω k) {τ : Ω → ℕ} (hτ : Measurable τ) :
    Measurable fun ω ↦ S ω (τ ω) := by
  intro s _
  rw [← Set.biUnion_of_singleton s, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable s) fun z _ ↦ ?_
  have heq : (fun ω ↦ S ω (τ ω)) ⁻¹' {z} =
      ⋃ k : ℕ, (τ ⁻¹' {k}) ∩ ((fun ω ↦ S ω k) ⁻¹' {z}) := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h ↦ ⟨τ ω, rfl, h⟩, fun ⟨k, hk, hz⟩ ↦ by rw [hk]; exact hz⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦
    (hτ (measurableSet_singleton k)).inter ((hS k) (measurableSet_singleton z))

/-- Earliest global minimizer `ℐ = argmin_{k ≥ 0} (𝒩(c k) - k)` of `limitWalk c`. -/
@[expose] noncomputable def limitGiantStart (c : ℝ) (ω : ℕ → ℝ) : ℕ :=
  globalArgmin (limitWalk c ω)

/-- Definitional unfolding of `limitGiantStart`. -/
theorem limitGiantStart_def (c : ℝ) (ω : ℕ → ℝ) :
    limitGiantStart c ω = globalArgmin (limitWalk c ω) := rfl

/-- Measurability of `limitGiantStart c`. -/
@[fun_prop]
theorem measurable_limitGiantStart (c : ℝ) : Measurable (limitGiantStart c) :=
  measurable_globalArgmin.comp (measurable_limitWalk_path c)

/-- The paper's literal expression `limitWalk c ω (limitGiantStart c ω)` is everywhere `≤ 0`. -/
theorem limitWalk_limitGiantStart_nonpos (c : ℝ) (ω : ℕ → ℝ) :
    limitWalk c ω (limitGiantStart c ω) ≤ 0 := by
  classical
  rw [limitGiantStart_def]
  by_cases h : ∃ i : ℕ, ∀ j : ℕ, limitWalk c ω i ≤ limitWalk c ω j
  · simpa only [limitWalk_zero] using globalArgmin_le h 0
  · simp [globalArgmin_def, h]

/-- Number of stack components explored before finding the giant excursion:
`-S_{I^{(n)}} = (-lukasiewiczWalk g (giantStartIndex ε n g)).toNat`. -/
@[expose] noncomputable def componentsBeforeGiant (ε : ℝ) (n : ℕ) (g : PoissonERGraph) : ℕ :=
  (-lukasiewiczWalk g (giantStartIndex ε n g)).toNat

/-- Definitional unfolding of `componentsBeforeGiant`. -/
theorem componentsBeforeGiant_def (ε : ℝ) (n : ℕ) (g : PoissonERGraph) :
    componentsBeforeGiant ε n g = (-lukasiewiczWalk g (giantStartIndex ε n g)).toNat := rfl

/-- Measurability of `componentsBeforeGiant ε n`. -/
@[fun_prop]
theorem measurable_componentsBeforeGiant (ε : ℝ) (n : ℕ) :
    Measurable (componentsBeforeGiant ε n) := by
  have heq : componentsBeforeGiant ε n =
      fun g ↦ (-lukasiewiczWalk g (giantStartIndex ε n g)).toNat :=
    funext (componentsBeforeGiant_def ε n)
  rw [heq]
  exact (measurable_of_countable (fun z : ℤ ↦ (-z).toNat)).comp
    (measurable_eval_at measurable_lukasiewiczWalk (measurable_giantStartIndex ε n))

/-- Repaired nonnegative limiting component count `K_c = ℐ - 𝒩(c ℐ)` before finding the giant. -/
@[expose] noncomputable def limitComponentsBeforeGiant (c : ℝ) (ω : ℕ → ℝ) : ℕ :=
  limitGiantStart c ω -
    stdPoissonProcess (Real.toNNReal c * (limitGiantStart c ω : ℝ≥0)) ω

/-- Definitional unfolding of `limitComponentsBeforeGiant`. -/
theorem limitComponentsBeforeGiant_def (c : ℝ) (ω : ℕ → ℝ) :
    limitComponentsBeforeGiant c ω =
      limitGiantStart c ω -
        stdPoissonProcess (Real.toNNReal c * (limitGiantStart c ω : ℝ≥0)) ω := rfl

/-- Everywhere on `stdExpSpace`, `limitWalk c ω (limitGiantStart c ω)` equals the negation of
`limitComponentsBeforeGiant c ω`. -/
theorem limitWalk_limitGiantStart_eq_neg_limitComponentsBeforeGiant (c : ℝ) (ω : ℕ → ℝ) :
    limitWalk c ω (limitGiantStart c ω) = -(limitComponentsBeforeGiant c ω : ℤ) := by
  have hle := limitWalk_limitGiantStart_nonpos c ω
  rw [limitWalk_def] at hle ⊢
  rw [limitComponentsBeforeGiant_def]
  omega

/-- Measurability of `limitComponentsBeforeGiant c`. -/
@[fun_prop]
theorem measurable_limitComponentsBeforeGiant (c : ℝ) :
    Measurable (limitComponentsBeforeGiant c) := by
  have heq : limitComponentsBeforeGiant c =
      fun ω ↦ (-limitWalk c ω (limitGiantStart c ω)).toNat := by
    funext ω
    rw [limitWalk_limitGiantStart_eq_neg_limitComponentsBeforeGiant, neg_neg, Int.toNat_natCast]
  rw [heq]
  exact (measurable_of_countable (fun z : ℤ ↦ (-z).toNat)).comp
    (measurable_eval_at (measurable_limitWalk c) (measurable_limitGiantStart c))

/-- Deterministic concavity coupling bound: for `c > 1` and `0 < ε < β(c) / 2`, the secant slope
`γ = (1 - exp (-c ε)) / ε` satisfies `1 < γ ≤ c`, `limitWalk γ ≤ limitWalk c` everywhere, and
`limitWalk γ ≤ coupledWalk c n` on `[0, ⌊ε n⌋₊]` for all `n ≥ c`. -/
theorem concavity_lower_rate {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    let γ : ℝ := (1 - Real.exp (-c * ε)) / ε
    1 < γ ∧ γ ≤ c ∧
      (∀ ω k, limitWalk γ ω k ≤ limitWalk c ω k) ∧
      (∀ n : ℕ, c ≤ (n : ℝ) → ∀ ω k, k ≤ ⌊ε * (n : ℝ)⌋₊ →
        limitWalk γ ω k ≤ coupledWalk c n ω k) := by
  intro γ
  have hdrift_pos : 0 < fluidDrift c ε :=
    fluidDrift_pos_of_lt_giantFraction hc hε0 (by linarith [giantFraction_pos hc])
  have hγ_gt : 1 < γ := by
    rw [one_lt_div hε0]; rw [fluidDrift_def] at hdrift_pos; linarith
  have hγ_le : γ ≤ c := by
    rw [div_le_iff₀ hε0]; linarith [Real.add_one_le_exp (-c * ε)]
  have hγ0 : 0 < γ := zero_lt_one.trans hγ_gt
  have hle_lim : ∀ ω k, limitWalk γ ω k ≤ limitWalk c ω k := fun ω k ↦ by
    rw [limitWalk_def, limitWalk_def]
    have hmono : stdPoissonProcess (Real.toNNReal γ * (k : ℝ≥0)) ω ≤
        stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω :=
      monotone_stdPoissonProcess ω
        (mul_le_mul_of_nonneg_right (Real.toNNReal_mono hγ_le) zero_le)
    omega
  refine ⟨hγ_gt, hγ_le, hle_lim, fun n hcn ω k hk ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := (zero_lt_one.trans hc).trans_le hcn
  have hrate_le : Real.toNNReal γ * (k : ℝ≥0) ≤ lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal γ hγ0.le, NNReal.coe_natCast,
      coe_lukaRate, coe_sparseEdgeProb (zero_lt_one.trans hc).le hcn, NNReal.coe_natCast]
    set t : ℝ := (k : ℝ) / (n : ℝ)
    have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have htε : t ≤ ε :=
      (div_le_iff₀ hn_pos).mpr ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity)))
    set s : ℝ := t / ε
    have hs0 : 0 ≤ s := div_nonneg ht0 hε0.le
    have hs1 : s ≤ 1 := (div_le_one hε0).mpr htε
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-c * ε))
      (sub_nonneg.mpr hs1) hs0 (by ring : (1 - s) + s = 1)
    have harg : (1 - s) • (0 : ℝ) + s • (-c * ε) = -c * t := by
      simp only [smul_eq_mul, mul_zero, zero_add, s]; field_simp [hε0.ne']
    rw [harg, Real.exp_zero, smul_eq_mul, mul_one, smul_eq_mul] at hconv
    have hsec : γ * t ≤ 1 - Real.exp (-c * t) := by
      have hcalc : γ * t = s * (1 - Real.exp (-c * ε)) := by
        dsimp only [γ, s]; field_simp [hε0.ne']
      linarith
    have hpow : (1 - c / (n : ℝ)) ^ k ≤ Real.exp (-c * t) := by
      have h1x : 0 ≤ 1 - c / (n : ℝ) := sub_nonneg.mpr ((div_le_one hn_pos).mpr hcn)
      calc (1 - c / (n : ℝ)) ^ k
          ≤ (Real.exp (-(c / (n : ℝ)))) ^ k :=
            pow_le_pow_left₀ h1x (by linarith [Real.add_one_le_exp (-(c / (n : ℝ)))]) k
        _ = Real.exp (-c * t) := by rw [← Real.exp_nat_mul]; congr 1; dsimp only [t]; ring
    have hmul := mul_le_mul_of_nonneg_left (hsec.trans (by linarith : 1 - Real.exp (-c * t) ≤
        1 - (1 - c / (n : ℝ)) ^ k)) hn_pos.le
    have hcancel : (n : ℝ) * (γ * t) = γ * (k : ℝ) := by dsimp only [t]; field_simp [hn_pos.ne']
    linarith
  rw [coupledWalk_def, limitWalk_def]
  have hmono : stdPoissonProcess (Real.toNNReal γ * (k : ℝ≥0)) ω ≤
      stdPoissonProcess (lukaRate (n : ℝ≥0) (sparseEdgeProb c n) k) ω :=
    monotone_stdPoissonProcess ω hrate_le
  omega

/-- On the coupled space `stdExpSpace`, both the giant start index and the walk value at the giant
start index equal their fixed-horizon limits with probability tending to `1`. -/
theorem tendsto_prob_coupled_giantStart_and_val {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    Tendsto (fun n : ℕ ↦ stdExpSpace {ω |
      earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ ≠ limitGiantStart c ω ∨
        coupledWalk c n ω (earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊) ≠
          limitWalk c ω (limitGiantStart c ω)}) atTop (𝓝 0) := by
  obtain ⟨hγ_gt, _, hγ_le_c, hγ_le_W⟩ := concavity_lower_rate hc hε0 hε
  set γ : ℝ := (1 - Real.exp (-c * ε)) / ε
  let tailSet (M : ℕ) : Set (ℕ → ℝ) := {ω | ∃ k > M, limitWalk γ ω k ≤ 0}
  have htail_meas (M : ℕ) : MeasurableSet (tailSet M) := by
    have heq : tailSet M = ⋃ k : ℕ, ⋃ (_ : M < k), {ω | limitWalk γ ω k ≤ 0} := by
      ext ω; simp [tailSet]
    rw [heq]
    exact MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_le (measurable_limitWalk γ k) measurable_const
  have htail_lim : Tendsto (fun M : ℕ ↦ stdExpSpace (tailSet M)) atTop (𝓝 0) := by
    have hsub_null : (⋂ M : ℕ, tailSet M) ⊆ {ω | ¬ Tendsto (limitWalk γ ω) atTop atTop} := by
      intro ω hω htend
      obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually_gt_atTop 0)
      obtain ⟨k, hkM, hk0⟩ := Set.mem_iInter.mp hω M
      linarith [hM k hkM.le]
    have hinter_null : stdExpSpace (⋂ M : ℕ, tailSet M) = 0 :=
      measure_mono_null hsub_null (ae_iff.mp (ae_tendsto_limitWalk_atTop hγ_gt))
    simpa only [Function.comp_def, hinter_null] using
      tendsto_measure_iInter_atTop (fun M ↦ (htail_meas M).nullMeasurableSet)
        (fun _ _ hM ω ⟨k, hk, hk0⟩ ↦ ⟨k, lt_of_le_of_lt hM hk, hk0⟩)
        ⟨0, measure_ne_top stdExpSpace _⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro δ hδ
  let δ' : ℝ≥0∞ := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  obtain ⟨M, hM⟩ := (htail_lim.eventually (Iio_mem_nhds (ENNReal.half_pos hδ'.ne'))).exists
  have hfl_top : Tendsto (fun n : ℕ ↦ ⌊ε * (n : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε0)
  rw [← eventually_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c),
    hfl_top.eventually_ge_atTop M,
    (tendsto_prob_coupledWalk_ne_upto (zero_lt_one.trans hc) M).eventually
      (Iio_mem_nhds (ENNReal.half_pos hδ'.ne'))] with n hcn hMn hne
  have hsub : {ω | earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ ≠ limitGiantStart c ω ∨
      coupledWalk c n ω (earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊) ≠
        limitWalk c ω (limitGiantStart c ω)} ⊆
      tailSet M ∪ {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, tailSet, Set.mem_ofPred_eq, not_or, not_exists, not_and,
      not_le, not_ne_iff] at hnot
    rcases hnot with ⟨hpos, heq⟩
    have hL_pos : ∀ k > M, limitWalk c ω 0 < limitWalk c ω k := fun k hk ↦ by
      rw [limitWalk_zero]; exact (hpos k hk).trans_le (hγ_le_c ω k)
    have hI_eq_M : limitGiantStart c ω = earliestArgminOn (limitWalk c ω) 0 M :=
      globalArgmin_eq_earliestArgminOn hL_pos
    have hW_eq_M : earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ =
        earliestArgminOn (coupledWalk c n ω) 0 M := by
      set i₁ := earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊
      set i₂ := earliestArgminOn (coupledWalk c n ω) 0 M
      have hi₁_le_M : i₁ ≤ M := by
        by_contra! hgt
        have hpos1 : 0 < coupledWalk c n ω i₁ :=
          (hpos i₁ hgt).trans_le (hγ_le_W n hcn ω i₁ (earliestArgminOn_le (Nat.zero_le _)))
        have hle0 : coupledWalk c n ω i₁ ≤ 0 := by
          simpa [coupledWalk_zero] using
            earliestArgminOn_min (S := coupledWalk c n ω) le_rfl (Nat.zero_le ⌊ε * (n : ℝ)⌋₊)
        omega
      have hi₂_le_fl : i₂ ≤ ⌊ε * (n : ℝ)⌋₊ := (earliestArgminOn_le (Nat.zero_le M)).trans hMn
      have hval_eq : coupledWalk c n ω i₁ = coupledWalk c n ω i₂ :=
        le_antisymm (earliestArgminOn_min (Nat.zero_le _) hi₂_le_fl)
          (earliestArgminOn_min (Nat.zero_le _) hi₁_le_M)
      rcases lt_trichotomy i₁ i₂ with hlt | hEq | hgt
      · linarith [earliestArgminOn_lt (S := coupledWalk c n ω) (a := 0) (b := M)
          (Nat.zero_le _) hlt]
      · exact hEq
      · linarith [earliestArgminOn_lt (S := coupledWalk c n ω) (a := 0) (b := ⌊ε * (n : ℝ)⌋₊)
          (Nat.zero_le _) hgt]
    have hM_eq : earliestArgminOn (coupledWalk c n ω) 0 M =
        earliestArgminOn (limitWalk c ω) 0 M := by
      set j₁ := earliestArgminOn (coupledWalk c n ω) 0 M
      set j₂ := earliestArgminOn (limitWalk c ω) 0 M
      have hj₁ : j₁ ≤ M := earliestArgminOn_le (Nat.zero_le M)
      have hj₂ : j₂ ≤ M := earliestArgminOn_le (Nat.zero_le M)
      have hval : limitWalk c ω j₁ = limitWalk c ω j₂ := le_antisymm
        (by rw [← heq j₁ hj₁, ← heq j₂ hj₂]; exact earliestArgminOn_min (Nat.zero_le _) hj₂)
        (earliestArgminOn_min (Nat.zero_le _) hj₁)
      rcases lt_trichotomy j₁ j₂ with hlt | hEq | hgt
      · linarith [earliestArgminOn_lt (S := limitWalk c ω) (a := 0) (b := M) (Nat.zero_le _) hlt]
      · exact hEq
      · have hlt' := earliestArgminOn_lt (S := coupledWalk c n ω) (a := 0) (b := M)
          (Nat.zero_le _) hgt
        rw [heq j₁ hj₁, heq j₂ hj₂] at hlt'; omega
    have hidx : earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊ = limitGiantStart c ω :=
      hW_eq_M.trans (hM_eq.trans hI_eq_M.symm)
    have hval : coupledWalk c n ω (earliestArgminOn (coupledWalk c n ω) 0 ⌊ε * (n : ℝ)⌋₊) =
        limitWalk c ω (limitGiantStart c ω) := by
      rw [hidx, heq _ (hI_eq_M ▸ earliestArgminOn_le (Nat.zero_le M))]
    rcases hω with h1 | h2
    · exact h1 hidx
    · exact h2 hval
  calc stdExpSpace _
      ≤ stdExpSpace (tailSet M ∪ {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k}) :=
        measure_mono hsub
    _ ≤ stdExpSpace (tailSet M) +
          stdExpSpace {ω | ∃ k ≤ M, coupledWalk c n ω k ≠ limitWalk c ω k} :=
        measure_union_le _ _
    _ ≤ δ' / 2 + δ' / 2 := add_le_add hM.le hne.le
    _ = δ' := ENNReal.add_halves _
    _ ≤ δ := min_le_left δ 1

private lemma tendstoInDistribution_of_prob_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ} {Z : Ω → ℕ}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z)
    (hne : Tendsto (fun n ↦ P {ω | X n ω ≠ Z ω}) atTop (𝓝 0)) :
    TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun n ↦ (hX n).aemeasurable) hZ.aemeasurable]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  let B : ℝ := ‖f‖ + 1
  have hB : 0 < B := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hne.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (show 0 < ε / (2 * B) by positivity))))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hE_meas : MeasurableSet {ω | X n ω ≠ Z ω} :=
    (measurableSet_eq_fun (hX n) hZ).compl
  have hreal : P.real {ω | X n ω ≠ Z ω} < ε / (2 * B) := by
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hN n hn)
    rwa [ENNReal.toReal_ofReal (by positivity)] at hlt
  have hfX : Integrable (fun ω ↦ f (X n ω)) P :=
    Integrable.of_bound (f.continuous.measurable.comp (hX n)).aestronglyMeasurable
      ‖f‖ (.of_forall fun ω ↦ f.norm_coe_le_norm _)
  have hfZ : Integrable (fun ω ↦ f (Z ω)) P :=
    Integrable.of_bound (f.continuous.measurable.comp hZ).aestronglyMeasurable
      ‖f‖ (.of_forall fun ω ↦ f.norm_coe_le_norm _)
  have hbound : ∀ ω, |f (X n ω) - f (Z ω)| ≤
      {ω | X n ω ≠ Z ω}.indicator (fun _ ↦ 2 * B) ω := by
    intro ω
    by_cases h : X n ω = Z ω
    · rw [h, sub_self, abs_zero, Set.indicator_of_notMem (by simp [h])]
    · rw [Set.indicator_of_mem h]
      have hx : |f (X n ω)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (X n ω)
      have hz : |f (Z ω)| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (Z ω)
      linarith [(abs_sub (f (X n ω)) (f (Z ω))).trans (add_le_add hx hz)]
  rw [Real.dist_eq, ← integral_sub hfX hfZ]
  calc |∫ ω, (f (X n ω) - f (Z ω)) ∂P|
      ≤ ∫ ω, |f (X n ω) - f (Z ω)| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, {ω | X n ω ≠ Z ω}.indicator (fun _ ↦ 2 * B) ω ∂P :=
        integral_mono (hfX.sub hfZ).abs ((integrable_const (2 * B)).indicator hE_meas) hbound
    _ = 2 * B * P.real {ω | X n ω ≠ Z ω} := by
        rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
    _ < 2 * B * (ε / (2 * B)) := by nlinarith
    _ = ε := by field_simp [hB.ne']

/-- **Convergence of giant start time `I^{(n)} → ℐ` (`arXiv:2211.01828`, line 265)**:
for `c > 1` and `0 < ε < β(c) / 2`, `giantStartIndex ε n` converges in distribution to
`limitGiantStart c`. -/
theorem tendstoInDistribution_giantStartIndex {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInDistribution (giantStartIndex ε) atTop (limitGiantStart c)
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdExpSpace := by
  let ψ (n : ℕ) (S : ℕ → ℤ) : ℕ := earliestArgminOn S 0 ⌊ε * (n : ℝ)⌋₊
  have hψ (n : ℕ) : Measurable (ψ n) :=
    measurable_earliestArgminOn (fun k ↦ measurable_pi_apply k) measurable_const measurable_const
  have hne : Tendsto (fun n ↦ stdExpSpace {ω |
      ψ n (coupledWalk c n ω) ≠ limitGiantStart c ω}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_coupled_giantStart_and_val hc hε0 hε) (fun _ ↦ bot_le) fun n ↦
        measure_mono fun _ h ↦ Or.inl h
  have hcoupled := tendstoInDistribution_of_prob_ne_zero
    (fun n ↦ (hψ n).comp (measurable_coupledWalk_path c n))
    (measurable_limitGiantStart c) hne
  refine ⟨fun n ↦ (measurable_giantStartIndex ε n).aemeasurable, hcoupled.aemeasurable_limit,
    hcoupled.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact ((identDistrib_lukasiewiczWalk_coupledWalk c n).comp (hψ n)).map_eq.symm

/-- **Convergence of pre-giant component count (`arXiv:2211.01828`, line 265)**:
for `c > 1` and `0 < ε < β(c) / 2`, `componentsBeforeGiant ε n` converges in distribution to
`limitComponentsBeforeGiant c`. -/
theorem tendstoInDistribution_componentsBeforeGiant {c ε : ℝ} (hc : 1 < c) (hε0 : 0 < ε)
    (hε : ε < giantFraction c / 2) :
    TendstoInDistribution (componentsBeforeGiant ε) atTop (limitComponentsBeforeGiant c)
      (fun n : ℕ ↦ poissonErdosRenyi (n : ℝ≥0) (sparseEdgeProb c n)) stdExpSpace := by
  let ψ (n : ℕ) (S : ℕ → ℤ) : ℕ := (-S (earliestArgminOn S 0 ⌊ε * (n : ℝ)⌋₊)).toNat
  have hψ (n : ℕ) : Measurable (ψ n) :=
    (measurable_of_countable (fun z : ℤ ↦ (-z).toNat)).comp
      (measurable_eval_at (fun k ↦ measurable_pi_apply k)
        (measurable_earliestArgminOn (fun k ↦ measurable_pi_apply k)
          measurable_const measurable_const))
  have hne : Tendsto (fun n ↦ stdExpSpace {ω |
      ψ n (coupledWalk c n ω) ≠ limitComponentsBeforeGiant c ω}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_prob_coupled_giantStart_and_val hc hε0 hε) (fun _ ↦ bot_le) fun n ↦
        measure_mono fun ω hω ↦ Or.inr fun heq ↦ hω ?_
    dsimp only [ψ]
    rw [heq, limitWalk_limitGiantStart_eq_neg_limitComponentsBeforeGiant, neg_neg,
      Int.toNat_natCast]
  have hcoupled := tendstoInDistribution_of_prob_ne_zero
    (fun n ↦ (hψ n).comp (measurable_coupledWalk_path c n))
    (measurable_limitComponentsBeforeGiant c) hne
  refine ⟨fun n ↦ (measurable_componentsBeforeGiant ε n).aemeasurable, hcoupled.aemeasurable_limit,
    hcoupled.tendsto.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
  exact ((identDistrib_lukasiewiczWalk_coupledWalk c n).comp (hψ n)).map_eq.symm

/-! ### 3. Geometric Law of `K_c` and Erratum 2 Counterexample -/

private def iidWalk (x : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range k, ((x i : ℤ) - 1)

private lemma iidWalk_zero (x : ℕ → ℕ) : iidWalk x 0 = 0 := by simp [iidWalk]

private lemma iidWalk_add (x : ℕ → ℕ) (k j : ℕ) :
    iidWalk x (k + j) = iidWalk x k + iidWalk (fun i ↦ x (k + i)) j := by
  dsimp only [iidWalk]
  rw [Finset.sum_range_add]

private lemma neg_one_le_iidWalk_sub (x : ℕ → ℕ) (k : ℕ) :
    -1 ≤ iidWalk x (k + 1) - iidWalk x k := by
  dsimp only [iidWalk]; rw [Finset.sum_range_succ]; omega

private lemma measurable_iidWalk (k : ℕ) : Measurable (fun x : ℕ → ℕ ↦ iidWalk x k) := by
  dsimp only [iidWalk]
  exact Finset.measurable_sum _ fun i _ ↦
    (measurable_of_countable (fun m : ℕ ↦ (m : ℤ) - 1)).comp (measurable_pi_apply i)

private lemma measurable_iidWalk_path : Measurable iidWalk :=
  measurable_pi_iff.mpr measurable_iidWalk

private lemma identDistrib_limitWalk_iidWalk (c : ℝ) :
    IdentDistrib (limitWalk c) iidWalk stdExpSpace
      (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure (Real.toNNReal c)) := by
  let r : ℝ≥0 := Real.toNNReal c
  let inc : (ℕ → ℝ) → (ℕ → ℕ) := fun ω j ↦
    stdPoissonProcess (r * ((j + 1 : ℕ) : ℝ≥0)) ω - stdPoissonProcess (r * (j : ℝ≥0)) ω
  have hinc_law (j : ℕ) : HasLaw (fun ω ↦ inc ω j) (poissonMeasure r) stdExpSpace := by
    have hle : r * (j : ℝ≥0) ≤ r * ((j + 1 : ℕ) : ℝ≥0) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ j)) zero_le
    have hsub : r * ((j + 1 : ℕ) : ℝ≥0) - r * (j : ℝ≥0) = r := by
      rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_tsub_cancel_left]
    simpa only [inc, hsub] using hasLaw_sub_stdPoissonProcess hle
  have hinc_indep : iIndepFun (fun j ω ↦ inc ω j) stdExpSpace := by
    rw [iIndepFun_iff_finset]
    intro s
    let m : ℕ := s.sup id + 1
    let t : Fin (m + 1) → ℝ≥0 := fun i ↦ r * (i.1 : ℝ≥0)
    have ht : Monotone t := fun i j hij ↦
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) zero_le
    have hind := indepFun_stdPoissonProcess_increments ht
    let emb : s → Fin m := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    exact hind.precomp (g := emb) fun i j h ↦ Subtype.ext (congrArg Fin.val h)
  have hinc_meas : Measurable inc := measurable_pi_iff.mpr fun j ↦
    (measurable_stdPoissonProcess _).sub (measurable_stdPoissonProcess _)
  have hinc_pi : HasLaw inc (Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r) stdExpSpace :=
    hinc_indep.hasLaw_infinitePi hinc_law hinc_meas.aemeasurable
  have hwalk_eq : limitWalk c = iidWalk ∘ inc := by
    funext ω k
    induction k with
    | zero => simp [iidWalk_zero]
    | succ k ih =>
      simp only [Function.comp_apply, iidWalk] at ih ⊢
      rw [Finset.sum_range_succ, ← ih, limitWalk_def, limitWalk_def]
      have hle : stdPoissonProcess (Real.toNNReal c * (k : ℝ≥0)) ω ≤
          stdPoissonProcess (Real.toNNReal c * ((k + 1 : ℕ) : ℝ≥0)) ω :=
        monotone_stdPoissonProcess ω
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ k)) zero_le)
      dsimp only [inc, r]
      omega
  rw [hwalk_eq]
  refine ⟨(measurable_iidWalk_path.comp hinc_meas).aemeasurable,
    measurable_iidWalk_path.aemeasurable, ?_⟩
  rw [← Measure.map_map measurable_iidWalk_path hinc_meas, hinc_pi.map_eq]

private def iidHitSet (m : ℕ) : Set (ℕ → ℕ) :=
  {x | ∃ k : ℕ, iidWalk x k = -(m : ℤ)}

private lemma measurableSet_iidHitSet (m : ℕ) : MeasurableSet (iidHitSet m) := by
  have heq : iidHitSet m = ⋃ k : ℕ, {x : ℕ → ℕ | iidWalk x k = -(m : ℤ)} := by
    ext x; simp [iidHitSet]
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (measurable_iidWalk k) (measurableSet_singleton (-(m : ℤ)))

private lemma iidWalk_hitSet_measure_eq_pow (r : ℝ≥0) (m : ℕ) :
    let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r
    μ (iidHitSet m) = (μ (iidHitSet 1)) ^ m := by
  intro μ
  induction m with
  | zero =>
    have huniv : iidHitSet 0 = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ ⟨0, iidWalk_zero x⟩
    simp [huniv]
  | succ m ih =>
    let A (k : ℕ) : Set (ℕ → ℕ) :=
      {x | iidWalk x k = -(m : ℤ) ∧ ∀ j < k, iidWalk x j ≠ -(m : ℤ)}
    have hA_disj : Pairwise (Function.onFun Disjoint A) := fun k₁ k₂ hne ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h2.2 k₁ hlt h1.1
        · exact h1.2 k₂ hgt h2.1
    have hA_union : ⋃ k : ℕ, A k = iidHitSet m := by
      ext x; simp only [Set.mem_iUnion, A, iidHitSet, Set.mem_ofPred_eq]
      refine ⟨fun ⟨k, hk, _⟩ ↦ ⟨k, hk⟩, fun hex ↦ ?_⟩
      let k : ℕ := firstHitBelow (iidWalk x) 0 (-(m : ℤ))
      refine ⟨k, firstHitBelow_eq (let ⟨i, hi⟩ := hex; ⟨i, Nat.zero_le i, hi⟩), fun j hj hEq ↦ ?_⟩
      have hle := firstHitBelow_le (S := iidWalk x) (a := 0) (Nat.zero_le j) hEq
      omega
    have hA_meas (k : ℕ) : MeasurableSet (A k) := by
      have heq : A k = ((fun x : ℕ → ℕ ↦ iidWalk x k) ⁻¹' {-(m : ℤ)}) ∩
          ⋂ j ∈ Finset.range k, ((fun x : ℕ → ℕ ↦ iidWalk x j) ⁻¹' {-(m : ℤ)})ᶜ := by
        ext x; simp [A]
      rw [heq]
      exact ((measurable_iidWalk k) (measurableSet_singleton _)).inter
        (Finset.measurableSet_biInter (Finset.range k) fun j _ ↦
          ((measurable_iidWalk j) (measurableSet_singleton _)).compl)
    have hsplit_union : iidHitSet (m + 1) = ⋃ k : ℕ, (A k ∩ iidHitSet (m + 1)) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx⟩ ↦ hx⟩
      obtain ⟨j, hj⟩ := hx
      have hm_hit : x ∈ iidHitSet m := by
        obtain ⟨i, _, _, hi⟩ := exists_eq_of_neg_one_le_step (neg_one_le_iidWalk_sub x)
          (Nat.zero_le j) (by rw [iidWalk_zero]; omega) (by omega : iidWalk x j ≤ -(m : ℤ))
        exact ⟨i, hi⟩
      rw [← hA_union, Set.mem_iUnion] at hm_hit
      obtain ⟨k, hk⟩ := hm_hit
      exact ⟨k, hk, ⟨j, hj⟩⟩
    have hterm (k : ℕ) : μ (A k ∩ iidHitSet (m + 1)) = μ (A k) * μ (iidHitSet 1) := by
      let B : Set (Fin k → ℕ) :=
        {v | (∑ i : Fin k, ((v i : ℤ) - 1)) = -(m : ℤ) ∧
          ∀ j : Fin k, (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j.1),
            ((v i : ℤ) - 1)) ≠ -(m : ℤ)}
      let proj : (ℕ → ℕ) → (Fin k → ℕ) := fun x i ↦ x i.1
      let shift : (ℕ → ℕ) → (ℕ → ℕ) := fun x j ↦ x (k + j)
      have hsum_eq (x : ℕ → ℕ) (j : ℕ) (hj : j ≤ k) :
          iidWalk x j = ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.1 < j),
            ((x i.1 : ℤ) - 1) := by
        dsimp only [iidWalk]
        refine (Finset.sum_bij (fun (i : Fin k) _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun a ha ↦ ⟨⟨a, (Finset.mem_range.mp ha).trans_le hj⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      have hA_eq : A k = proj ⁻¹' B := by
        ext x
        simp only [A, B, proj, Set.mem_ofPred_eq, Set.mem_preimage]
        have hk_sum : iidWalk x k = ∑ i : Fin k, ((x i.1 : ℤ) - 1) := by
          simpa using hsum_eq x k le_rfl
        rw [hk_sum]
        refine and_congr_right fun _ ↦ ⟨fun h j ↦ ?_, fun h j hj ↦ ?_⟩
        · rw [← hsum_eq x j.1 j.isLt.le]; exact h j.1 j.isLt
        · rw [hsum_eq x j hj.le]; exact h ⟨j, hj⟩
      have hshift_eq : A k ∩ iidHitSet (m + 1) = A k ∩ shift ⁻¹' iidHitSet 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_preimage, iidHitSet, Set.mem_ofPred_eq]
        refine and_congr_right fun hx ↦ ?_
        have hgt : ∀ j ≤ k, -(m : ℤ) ≤ iidWalk x j := fun j hj ↦ by
          by_contra! hlt
          obtain ⟨i, _, hij, hi⟩ := exists_eq_of_neg_one_le_step (neg_one_le_iidWalk_sub x)
            (Nat.zero_le j) (by rw [iidWalk_zero]; omega) hlt.le
          rcases lt_or_eq_of_le (hij.trans hj) with hil | rfl
          · exact hx.2 i hil hi
          · have hjk : j = i := le_antisymm hj hij
            subst hjk; linarith [hx.1]
        constructor
        · rintro ⟨i, hi⟩
          have hki : k ≤ i := by
            by_contra! hlt; have := hgt i hlt.le; omega
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hki
          refine ⟨d, ?_⟩
          have hadd := iidWalk_add x k d
          rw [hx.1] at hadd; dsimp only [shift]; omega
        · rintro ⟨d, hd⟩
          refine ⟨k + d, ?_⟩
          rw [iidWalk_add x k d, hx.1]; dsimp only [shift] at hd; omega
      have hpair := TauCeti.Probability.infinitePi_map_pair_comp
        (P := fun _ : ℕ ↦ poissonMeasure r) (e := (Fin.val : Fin k → ℕ))
        (g := fun j : ℕ ↦ k + j) (add_right_injective k)
        (Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ by dsimp only at hi hj; omega)
      have hmeas_pair : Measurable fun x : ℕ → ℕ ↦ (proj x, shift x) :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (k + j))
      have hpre_prod : A k ∩ shift ⁻¹' iidHitSet 1 =
          (fun x ↦ (proj x, shift x)) ⁻¹' (B ×ˢ iidHitSet 1) := by
        ext x; rw [hA_eq]; rfl
      rw [hshift_eq, hpre_prod,
        ← Measure.map_apply hmeas_pair
          ((MeasurableSet.of_discrete).prod (measurableSet_iidHitSet 1)),
        hpair, Measure.prod_prod, Measure.map_apply
          (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) .of_discrete, ← hA_eq]
    have hdisj' : Pairwise (Function.onFun Disjoint fun k ↦ A k ∩ iidHitSet (m + 1)) :=
      fun _ _ hne ↦ (hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    rw [hsplit_union, measure_iUnion hdisj' (fun k ↦ (hA_meas k).inter (measurableSet_iidHitSet _))]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion hA_disj hA_meas, hA_union, ih, pow_succ]

private lemma iidWalk_hit_neg_one_fixed_point {c : ℝ} (hc : 0 < c) :
    let r : ℝ≥0 := Real.toNNReal c
    let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r
    μ.real (iidHitSet 1) = Real.exp (-c * (1 - μ.real (iidHitSet 1))) := by
  intro r μ
  set q : ℝ := μ.real (iidHitSet 1)
  have hq0 : 0 ≤ q := measureReal_nonneg
  let shift1 : (ℕ → ℕ) → (ℕ → ℕ) := fun x j ↦ x (1 + j)
  have hpart : iidHitSet 1 = ⋃ d : ℕ, ({x : ℕ → ℕ | x 0 = d} ∩ shift1 ⁻¹' iidHitSet d) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, iidHitSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, hk⟩
      cases k with
      | zero => rw [iidWalk_zero] at hk; omega
      | succ j =>
        refine ⟨x 0, rfl, j, ?_⟩
        have hadd := iidWalk_add x 1 j
        rw [show 1 + j = j + 1 by omega] at hadd
        have hw1 : iidWalk x 1 = (x 0 : ℤ) - 1 := by simp [iidWalk]
        rw [hw1] at hadd
        dsimp only [shift1]; omega
    · rintro ⟨d, rfl, j, hj⟩
      refine ⟨1 + j, ?_⟩
      rw [iidWalk_add x 1 j, show iidWalk x 1 = (x 0 : ℤ) - 1 by simp [iidWalk]]
      dsimp only [shift1] at hj; omega
  have hdisj : Pairwise (Function.onFun Disjoint
      fun d : ℕ ↦ {x : ℕ → ℕ | x 0 = d} ∩ shift1 ⁻¹' iidHitSet d) :=
    fun d₁ d₂ hne ↦ Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.1.symm.trans h2.1)
  have hterm (d : ℕ) : μ ({x : ℕ → ℕ | x 0 = d} ∩ shift1 ⁻¹' iidHitSet d) =
      ENNReal.ofReal (Real.exp (-c) * c ^ d / (Nat.factorial d : ℝ) * q ^ d) := by
    have hpair := TauCeti.Probability.infinitePi_map_pair_comp
      (P := fun _ : ℕ ↦ poissonMeasure r) (e := fun _ : Unit ↦ (0 : ℕ))
      (g := fun j : ℕ ↦ 1 + j) (add_right_injective 1)
      (Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hj⟩ ↦ by dsimp only at hi hj; omega)
    let proj0 : (ℕ → ℕ) → (Unit → ℕ) := fun x _ ↦ x 0
    have hmeas_pair : Measurable fun x : ℕ → ℕ ↦ (proj0 x, shift1 x) :=
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0).prodMk
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j))
    let B : Set (Unit → ℕ) := {v | v () = d}
    have hpre : {x : ℕ → ℕ | x 0 = d} ∩ shift1 ⁻¹' iidHitSet d =
        (fun x ↦ (proj0 x, shift1 x)) ⁻¹' (B ×ˢ iidHitSet d) := by ext x; rfl
    have hA0 : μ (proj0 ⁻¹' B) = poissonMeasure r {d} := by
      have h1 : proj0 ⁻¹' B = (fun x : ℕ → ℕ ↦ x 0) ⁻¹' {d} := rfl
      rw [h1, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton d),
        Measure.infinitePi_map_eval]
    rw [hpre, ← Measure.map_apply hmeas_pair (.prod .of_discrete (measurableSet_iidHitSet d)),
      hpair, Measure.prod_prod,
      Measure.map_apply (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply 0) .of_discrete, hA0,
      iidWalk_hitSet_measure_eq_pow r d, poissonMeasure_singleton, ← ofReal_measureReal,
      ← ENNReal.ofReal_pow hq0, ← ENNReal.ofReal_mul (by positivity), Real.coe_toNNReal c hc.le]
  have htsum_eq : μ (iidHitSet 1) = ENNReal.ofReal (Real.exp ((q - 1) * c)) := by
    rw [hpart, measure_iUnion hdisj fun d ↦ by
      have h0 : MeasurableSet {x : ℕ → ℕ | x 0 = d} :=
        measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
      exact h0.inter
        ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (1 + j)) (measurableSet_iidHitSet d))]
    simp_rw [hterm]
    have hsum := TauCeti.Probability.hasSum_pow_poissonMeasure r q
    rw [Real.coe_toNNReal c hc.le] at hsum
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d ↦ by positivity) hsum.summable, hsum.tsum_eq]
  have hreal := congrArg ENNReal.toReal htsum_eq
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  rw [show (q - 1) * c = -c * (1 - q) by ring] at hreal
  exact hreal

private lemma stdExpSpace_limitComponentsBeforeGiant_ge {c : ℝ} (hc : 1 < c) (m : ℕ) :
    stdExpSpace {ω | m ≤ limitComponentsBeforeGiant c ω} =
      ENNReal.ofReal ((1 - giantFraction c) ^ m) := by
  let r : ℝ≥0 := Real.toNNReal c
  let μ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ poissonMeasure r
  have hid := identDistrib_limitWalk_iidWalk c
  have hhit_eq (k : ℕ) :
      stdExpSpace {ω | ∃ i : ℕ, limitWalk c ω i = -(k : ℤ)} = μ (iidHitSet k) := by
    let E : Set (ℕ → ℤ) := ⋃ i : ℕ, (fun S : ℕ → ℤ ↦ S i) ⁻¹' {-(k : ℤ)}
    have hE : MeasurableSet E := MeasurableSet.iUnion fun i ↦
      (measurable_pi_apply i) (measurableSet_singleton (-(k : ℤ)))
    have h1 : {ω | ∃ i : ℕ, limitWalk c ω i = -(k : ℤ)} = limitWalk c ⁻¹' E := by ext ω; simp [E]
    have h2 : iidHitSet k = iidWalk ⁻¹' E := by ext x; simp [E, iidHitSet]
    rw [h1, h2, hid.measure_mem_eq hE]
  set q : ℝ := μ.real (iidHitSet 1)
  have hq_le1 : q ≤ 1 := by
    dsimp only [q]; rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
  have hq_lt_one : q < 1 := by
    refine lt_of_le_of_ne hq_le1 fun hq1 ↦ ?_
    have hall : ∀ k : ℕ, μ (iidHitSet k) = 1 := fun k ↦ by
      rw [iidWalk_hitSet_measure_eq_pow r k, ← ofReal_measureReal]
      change ENNReal.ofReal q ^ k = 1
      rw [hq1, ENNReal.ofReal_one, one_pow]
    have hnull_union : μ (⋃ k : ℕ, (iidHitSet k)ᶜ) = 0 :=
      measure_iUnion_null fun k ↦ by
        rw [prob_compl_eq_one_sub (measurableSet_iidHitSet k), hall k, tsub_self]
    let T : Set (ℕ → ℤ) := ⋂ M : ℕ, ⋃ N : ℕ, ⋂ k ≥ N, {S | (M : ℤ) ≤ S k}
    have hT : MeasurableSet T := MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le measurable_const (measurable_pi_apply k)
    have hT_iff (S : ℕ → ℤ) : S ∈ T ↔ Tendsto S atTop atTop := by
      simp only [T, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, Filter.tendsto_atTop_atTop]
      constructor
      · intro h z; obtain ⟨N, hN⟩ := h z.toNat
        exact ⟨N, fun k hk ↦ by have := hN k hk; omega⟩
      · intro h M; obtain ⟨N, hN⟩ := h (M : ℤ); exact ⟨N, fun k hk ↦ hN k hk⟩
    have h1 : stdExpSpace (limitWalk c ⁻¹' Tᶜ) = 0 := by
      have heq : limitWalk c ⁻¹' Tᶜ = {ω | ¬ Tendsto (limitWalk c ω) atTop atTop} := by
        ext ω; simp [hT_iff]
      rw [heq]; exact ae_iff.mp (ae_tendsto_limitWalk_atTop hc)
    have hμ0 : μ (iidWalk ⁻¹' Tᶜ) = 0 := by rw [← hid.measure_mem_eq hT.compl, h1]
    have hμ1 : μ (iidWalk ⁻¹' T) = 1 := by
      have hcompl := prob_compl_eq_one_sub (μ := μ) (measurable_iidWalk_path hT)
      rw [← Set.preimage_compl, hμ0] at hcompl
      have hle1 : μ (iidWalk ⁻¹' T) ≤ 1 := prob_le_one
      exact le_antisymm hle1 (by rw [← tsub_eq_zero_iff_le]; exact hcompl.symm)
    have hsub : iidWalk ⁻¹' T ⊆ ⋃ k : ℕ, (iidHitSet k)ᶜ := by
      intro x hx
      rw [Set.mem_preimage, hT_iff] at hx
      obtain ⟨M, hM⟩ := eventually_atTop.mp (hx.eventually_ge_atTop (0 : ℤ))
      refine Set.mem_iUnion.mpr ⟨M + 1, fun ⟨j, hj⟩ ↦ ?_⟩
      by_cases hjm : M ≤ j
      · have := hM j hjm; omega
      · have hge : -(j : ℤ) ≤ iidWalk x j := by
          dsimp only [iidWalk]
          have hle : ∑ i ∈ Finset.range j, (-1 : ℤ) ≤ ∑ i ∈ Finset.range j, ((x i : ℤ) - 1) :=
            Finset.sum_le_sum fun i _ ↦ by omega
          simpa using hle
        omega
    have h01 : (1 : ℝ≥0∞) ≤ 0 := by rw [← hμ1, ← hnull_union]; exact measure_mono hsub
    exact absurd h01 (by simp)
  have hq_eq : q = 1 - giantFraction c := by
    have hfp := iidWalk_hit_neg_one_fixed_point (zero_lt_one.trans hc)
    have hdrift : fluidDrift c (1 - q) = 0 := by
      rw [fluidDrift_def]; linarith
    linarith [giantFraction_unique hc (sub_pos.mpr hq_lt_one) hdrift]
  have hae_iff : ∀ᵐ ω ∂stdExpSpace,
      (m ≤ limitComponentsBeforeGiant c ω) ↔ (∃ i : ℕ, limitWalk c ω i = -(m : ℤ)) := by
    filter_upwards [ae_tendsto_limitWalk_atTop hc] with ω hω
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hω.eventually_gt_atTop (0 : ℤ))
    have hex : ∃ i, ∀ j, limitWalk c ω i ≤ limitWalk c ω j := by
      refine ⟨earliestArgminOn (limitWalk c ω) 0 M, fun j ↦ ?_⟩
      by_cases hj : j ≤ M
      · exact earliestArgminOn_min (Nat.zero_le j) hj
      · have h0 : limitWalk c ω (earliestArgminOn (limitWalk c ω) 0 M) ≤ 0 := by
          simpa [limitWalk_zero] using
            earliestArgminOn_min (S := limitWalk c ω) le_rfl (Nat.zero_le M)
        linarith [hM j (le_of_not_ge hj)]
    have hneg := limitWalk_limitGiantStart_eq_neg_limitComponentsBeforeGiant c ω
    constructor
    · intro hm
      obtain ⟨i, _, _, hi⟩ := exists_eq_of_neg_one_le_step (neg_one_le_limitWalk_sub c ω)
        (Nat.zero_le (limitGiantStart c ω)) (by rw [limitWalk_zero]; omega)
        (by rw [hneg]; omega : limitWalk c ω (limitGiantStart c ω) ≤ -(m : ℤ))
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      have hmin := globalArgmin_le hex i
      rw [← limitGiantStart_def, hneg, hi] at hmin; omega
  have hmeas_eq : stdExpSpace {ω | m ≤ limitComponentsBeforeGiant c ω} =
      stdExpSpace {ω | ∃ i : ℕ, limitWalk c ω i = -(m : ℤ)} := by
    refine measure_congr ?_
    filter_upwards [hae_iff] with ω hω
    exact hω
  rw [hmeas_eq, hhit_eq m, iidWalk_hitSet_measure_eq_pow r m, ← ofReal_measureReal,
    ← ENNReal.ofReal_pow (measureReal_nonneg : 0 ≤ q)]
  change ENNReal.ofReal (q ^ m) = ENNReal.ofReal ((1 - giantFraction c) ^ m)
  rw [hq_eq]

/-- **Geometric law of `K_c = ℐ - 𝒩(c ℐ)` (`arXiv:2211.01828`, Section 2.2, line 265,
repaired)**: for every `c > 1`, `limitComponentsBeforeGiant c` has exact law
`geometricMeasure β(c)` on `stdExpSpace`. -/
theorem hasLaw_limitComponentsBeforeGiant {c : ℝ} (hc : 1 < c) :
    HasLaw (limitComponentsBeforeGiant c)
      (ProbabilityTheory.geometricMeasure ⟨giantFraction c, giantFraction_mem_unitInterval hc⟩)
      stdExpSpace := by
  let p : unitInterval := ⟨giantFraction c, giantFraction_mem_unitInterval hc⟩
  have hp_ne : p ≠ 0 := by
    intro h0
    have hval : (p : ℝ) = (0 : ℝ) := congrArg Subtype.val h0
    have hpos : 0 < (p : ℝ) := giantFraction_pos hc
    linarith
  refine ⟨(measurable_limitComponentsBeforeGiant c).aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply (measurable_limitComponentsBeforeGiant c) (measurableSet_singleton m),
    geometricMeasure_singleton hp_ne m]
  have hset : limitComponentsBeforeGiant c ⁻¹' {m} =
      {ω | m ≤ limitComponentsBeforeGiant c ω} \
        {ω | m + 1 ≤ limitComponentsBeforeGiant c ω} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
    omega
  have hsub : {ω | m + 1 ≤ limitComponentsBeforeGiant c ω} ⊆
      {ω | m ≤ limitComponentsBeforeGiant c ω} := fun _ h ↦ Nat.le_of_succ_le h
  have hmeas1 : MeasurableSet {ω | m + 1 ≤ limitComponentsBeforeGiant c ω} :=
    measurableSet_le measurable_const (measurable_limitComponentsBeforeGiant c)
  rw [hset, measure_sdiff hsub hmeas1.nullMeasurableSet (measure_ne_top _ _),
    stdExpSpace_limitComponentsBeforeGiant_ge hc m,
    stdExpSpace_limitComponentsBeforeGiant_ge hc (m + 1),
    ← ENNReal.ofReal_sub _ (pow_nonneg (sub_nonneg.mpr (giantFraction_lt_one hc).le) _)]
  congr 1; simp only [p]; ring

/-- **Erratum 2 (`arXiv:2211.01828`, Section 2.2, line 265)**: the paper writes
`K_c = 𝒩(c · ℐ) - ℐ` for the number of connected components explored before the giant and states
that it is geometric with parameter `β(c)`. In fact `limitWalk c ω (limitGiantStart c ω) ≤ 0`
everywhere and is strictly negative with exact probability `1 - β(c) > 0`; negating gives
`limitComponentsBeforeGiant c`, which has law `geometricMeasure β(c)`
(`hasLaw_limitComponentsBeforeGiant`). -/
theorem erratum_Kc_sign_negative {c : ℝ} (hc : 1 < c) :
    (∀ ω, limitWalk c ω (limitGiantStart c ω) ≤ 0) ∧
      stdExpSpace {ω | limitWalk c ω (limitGiantStart c ω) < 0} =
        ENNReal.ofReal (1 - giantFraction c) ∧
      0 < stdExpSpace {ω | limitWalk c ω (limitGiantStart c ω) < 0} := by
  have hset : {ω | limitWalk c ω (limitGiantStart c ω) < 0} =
      {ω | 1 ≤ limitComponentsBeforeGiant c ω} := by
    ext ω; simp only [Set.mem_ofPred_eq,
      limitWalk_limitGiantStart_eq_neg_limitComponentsBeforeGiant]; omega
  have hmeas : stdExpSpace {ω | limitWalk c ω (limitGiantStart c ω) < 0} =
      ENNReal.ofReal (1 - giantFraction c) := by
    rw [hset, stdExpSpace_limitComponentsBeforeGiant_ge hc 1, pow_one]
  exact ⟨limitWalk_limitGiantStart_nonpos c, hmeas,
    hmeas ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr (giantFraction_lt_one hc))⟩

end Papers.arxiv_2211_01828
