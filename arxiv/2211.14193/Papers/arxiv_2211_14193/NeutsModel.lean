module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Renato Fontes, Fabio P. Machado,
   Rinaldo B. Schinazi, "Null recurrence and transience for a binomial catastrophe model in
   random environment", arXiv:2211.14193v2, https://arxiv.org/abs/2211.14193. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14193.Defs
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Geometric
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Independence.Integration

/-!
# Section 5: Neuts' Model Coupling and Compound Logarithmic Tail Scaling

This module formalizes Section 5 ("Neuts' model", `main.tex:584-616`, together with the Section 3
summary `main.tex:144-151`) of Fontes, Machado, and Schinazi (`arXiv:2211.14193v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `Papers.arxiv_2211_14193.neutsRenewalTime`, `Papers.arxiv_2211_14193.neutsProcessY`,
  `Papers.arxiv_2211_14193.neutsEmbeddedX`, `Papers.arxiv_2211_14193.neutsCompoundZ`,
  `Papers.arxiv_2211_14193.neutsEmbeddedX_succ`: renewal times `T_k = ∑_{i=1}^k G_i`,
  generalized Neuts catastrophe process `(Y_n)`, embedded chain `X'_n = Y_{T_n - 1}`, compound
  influx `Z'_n = ∑_{k = T_{n-1} + 1}^{T_n - 1} Z_k`, and the embedded recursion
  (`main.tex:588-609`).
* `Papers.arxiv_2211_14193.integrable_log_compoundSum_iff`: equivalence of finite logarithmic
  moments `E[ln Z'] < +∞ ↔ E[ln Z_1] < +∞` for compound sums (`main.tex:150`, `main.tex:612-615`).
* `Papers.arxiv_2211_14193.one_sub_one_sub_logTailProb_pow_le_sum_Icc`,
  `Papers.arxiv_2211_14193.tendsto_sum_Icc_logTail_of_tendsto`,
  `Papers.arxiv_2211_14193.logTailProb_compoundSum_eq_tsum`,
  `Papers.arxiv_2211_14193.eventually_norm_mul_logTailProb_sum_Icc_le`,
  `Papers.arxiv_2211_14193.tendsto_compoundSum_logTail_of_tendsto`,
  `Papers.arxiv_2211_14193.tendsto_compoundSum_logTail_zero`,
  `Papers.arxiv_2211_14193.tendsto_compoundSum_logTail_atTop`: exact logarithmic tail scaling
  law `lim_{t → ∞} t P(ln (∑_{i=1}^{G'} Z_i) > t) = (p / (1 - p)) * c` and invariance of the
  `c = 0` and `c = +∞` regimes (`main.tex:612-615`).
* `Papers.arxiv_2211_14193.exists_compoundSum_probSpace_of_measure`,
  `Papers.arxiv_2211_14193.exists_mu_separating_compound_scaling`: concrete geometric law and
  product-space construction realizing the compound-sum logarithmic tail scaling.
-/

public section

namespace Papers.arxiv_2211_14193

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Topology unitInterval MeasureTheory

/-! ### Section 5: Neuts' model coupling (`main.tex:584-616`) -/

/-- The renewal times `T_k = ∑_{i=1}^k G_i` (`main.tex:591`). By convention, `T_0 = 0`. -/
def neutsRenewalTime {Ω : Type*} (G : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.Icc 1 k, G i ω

/-- Definitional unfolding of `neutsRenewalTime`. -/
theorem neutsRenewalTime_def {Ω : Type*} (G : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    neutsRenewalTime G k ω = ∑ i ∈ Finset.Icc 1 k, G i ω := by rfl

/-- At `k = 0`, `neutsRenewalTime G 0 ω = 0`. -/
@[simp]
theorem neutsRenewalTime_zero {Ω : Type*} (G : ℕ → Ω → ℕ) (ω : Ω) :
    neutsRenewalTime G 0 ω = 0 := by
  simp [neutsRenewalTime_def]

/-- Step recursion `T_{k+1} = T_k + G_{k+1}` (`main.tex:591`). -/
theorem neutsRenewalTime_succ {Ω : Type*} (G : ℕ → Ω → ℕ) (k : ℕ) (ω : Ω) :
    neutsRenewalTime G (k + 1) ω = neutsRenewalTime G k ω + G (k + 1) ω := by
  rw [neutsRenewalTime_def, neutsRenewalTime_def]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- Monotonicity of `k ↦ neutsRenewalTime G k ω`. -/
theorem neutsRenewalTime_mono {Ω : Type*} (G : ℕ → Ω → ℕ) (ω : Ω) :
    Monotone (fun k ↦ neutsRenewalTime G k ω) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [neutsRenewalTime_succ]
  exact Nat.le_add_right _ _

/-- Strict monotonicity of `k ↦ neutsRenewalTime G k ω` when `1 ≤ G_i(ω)` for all `i ≥ 1`. -/
theorem neutsRenewalTime_strictMono {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω}
    (hG : ∀ i ≥ 1, 1 ≤ G i ω) :
    StrictMono (fun k ↦ neutsRenewalTime G k ω) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [neutsRenewalTime_succ]
  have hk : 1 ≤ G (k + 1) ω := hG (k + 1) (Nat.succ_pos k)
  omega

/-- For `k ≥ 1`, `1 ≤ neutsRenewalTime G k ω` when `1 ≤ G_i(ω)` for all `i ≥ 1`. -/
theorem neutsRenewalTime_pos {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω}
    (hG : ∀ i ≥ 1, 1 ≤ G i ω) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ neutsRenewalTime G k ω := by
  have hlt : neutsRenewalTime G 0 ω < neutsRenewalTime G k ω :=
    neutsRenewalTime_strictMono hG (by omega)
  rw [neutsRenewalTime_zero] at hlt
  exact hlt

/-- Predicate stating that time `n` is a renewal time `n = T_k` for some `k ≥ 1`
(`main.tex:596`). -/
def IsNeutsRenewalTime {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Prop :=
  ∃ k ≥ 1, neutsRenewalTime G k ω = n

/-- Definitional unfolding of `IsNeutsRenewalTime`. -/
@[simp]
theorem isNeutsRenewalTime_iff {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    IsNeutsRenewalTime G n ω ↔ ∃ k ≥ 1, neutsRenewalTime G k ω = n := by rfl

/-- Classical decidability of `IsNeutsRenewalTime G n ω`. -/
noncomputable instance instDecidableIsNeutsRenewalTime {Ω : Type*}
    (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Decidable (IsNeutsRenewalTime G n ω) :=
  Classical.propDecidable _

/-- The generalized Neuts catastrophe process `Y_n` (`main.tex:594-600`):
* `Y_0 = Z_0`,
* if `n = T_k` for some `k ≥ 1` (and with the zero-sum convention of `main.tex:592` when
  `Y_{n-1} = 0`), `Y_n = ∑_{j=0}^{Y_{n-1}-1} ξ_{n, j}`,
* if `n ≠ T_k` for all `k ≥ 1`, `Y_n = Y_{n-1} + Z_n`. -/
noncomputable def neutsProcessY {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) :
    ℕ → Ω → ℕ
  | 0, ω => Z 0 ω
  | n + 1, ω =>
      let yPrev := neutsProcessY G Z ξ n ω
      if IsNeutsRenewalTime G (n + 1) ω then
        ∑ j ∈ Finset.range yPrev, ξ (n + 1) j ω
      else
        yPrev + Z (n + 1) ω

/-- Initial value `Y_0 = Z_0` (`main.tex:595`). -/
@[simp]
theorem neutsProcessY_zero {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (ω : Ω) :
    neutsProcessY G Z ξ 0 ω = Z 0 ω := by rfl

/-- One-step recursion for `neutsProcessY` (`main.tex:596-600`). -/
theorem neutsProcessY_succ {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    neutsProcessY G Z ξ (n + 1) ω =
      if IsNeutsRenewalTime G (n + 1) ω then
        ∑ j ∈ Finset.range (neutsProcessY G Z ξ n ω), ξ (n + 1) j ω
      else
        neutsProcessY G Z ξ n ω + Z (n + 1) ω := by rfl

/-- At a renewal time `n = T_k` (`k ≥ 1`), `Y_n = ∑_{j=0}^{Y_{n-1}-1} ξ_{n, j}`
(`main.tex:596-597`). -/
theorem neutsProcessY_of_isNeutsRenewalTime {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω} (h : IsNeutsRenewalTime G n ω) :
    neutsProcessY G Z ξ n ω =
      ∑ j ∈ Finset.range (neutsProcessY G Z ξ (n - 1) ω), ξ n j ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m] at h ⊢
  simp only [neutsProcessY_succ, h, ↓reduceIte, Nat.add_sub_cancel]

/-- At a non-renewal time `n ≥ 1`, `Y_n = Y_{n-1} + Z_n` (`main.tex:598-599`). -/
theorem neutsProcessY_of_not_isNeutsRenewalTime {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω} (h : ¬ IsNeutsRenewalTime G n ω) :
    neutsProcessY G Z ξ n ω = neutsProcessY G Z ξ (n - 1) ω + Z n ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m] at h ⊢
  simp only [neutsProcessY_succ, h, ↓reduceIte, Nat.add_sub_cancel]

/-- The embedded Markov chain `X'_n = Y_{T_n - 1}` observed immediately before each renewal time
`T_n` (`main.tex:602-603`). -/
noncomputable def neutsEmbeddedX {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) : ℕ :=
  neutsProcessY G Z ξ (neutsRenewalTime G n ω - 1) ω

/-- Definitional unfolding of `neutsEmbeddedX`. -/
theorem neutsEmbeddedX_def {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    (n : ℕ) (ω : Ω) :
    neutsEmbeddedX G Z ξ n ω = neutsProcessY G Z ξ (neutsRenewalTime G n ω - 1) ω := by rfl

/-- The compound influx `Z'_n = ∑_{k = T_{n-1} + 1}^{T_n - 1} Z_k` accumulated strictly between
renewal times `T_{n-1}` and `T_n` (`main.tex:605`). -/
def neutsCompoundZ {Ω : Type*} (G Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  ∑ k ∈ Finset.Icc (neutsRenewalTime G (n - 1) ω + 1) (neutsRenewalTime G n ω - 1), Z k ω

/-- Definitional unfolding of `neutsCompoundZ`. -/
theorem neutsCompoundZ_def {Ω : Type*} (G Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    neutsCompoundZ G Z n ω =
      ∑ k ∈ Finset.Icc (neutsRenewalTime G (n - 1) ω + 1) (neutsRenewalTime G n ω - 1),
        Z k ω := by rfl

/-- Evaluation of `neutsCompoundZ` at `n + 1`. -/
@[simp]
theorem neutsCompoundZ_succ {Ω : Type*} (G Z : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    neutsCompoundZ G Z (n + 1) ω =
      ∑ k ∈ Finset.Icc (neutsRenewalTime G n ω + 1) (neutsRenewalTime G (n + 1) ω - 1),
        Z k ω := by rfl

private lemma not_isNeutsRenewalTime_of_between {Ω : Type*} {G : ℕ → Ω → ℕ} {ω : Ω}
    (hG : ∀ i ≥ 1, 1 ≤ G i ω) (n : ℕ) {m : ℕ}
    (h1 : neutsRenewalTime G n ω < m) (h2 : m < neutsRenewalTime G (n + 1) ω) :
    ¬ IsNeutsRenewalTime G m ω := by
  rintro ⟨k, _, rfl⟩
  have hmono := (neutsRenewalTime_strictMono hG).monotone
  by_cases hkn : k ≤ n
  · exact lt_irrefl _ (lt_of_le_of_lt (hmono hkn) h1)
  · have hnk : n + 1 ≤ k := by omega
    exact lt_irrefl _ (lt_of_lt_of_le h2 (hmono hnk))

private lemma neutsProcessY_add_nonRenewal {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    (a d : ℕ) (ω : Ω)
    (hno : ∀ m ∈ Finset.Icc (a + 1) (a + d), ¬ IsNeutsRenewalTime G m ω) :
    neutsProcessY G Z ξ (a + d) ω =
      neutsProcessY G Z ξ a ω + ∑ k ∈ Finset.Icc (a + 1) (a + d), Z k ω := by
  induction d with
  | zero =>
    simp
  | succ d ih =>
    have hno_prev : ∀ m ∈ Finset.Icc (a + 1) (a + d), ¬ IsNeutsRenewalTime G m ω := by
      intro m hm
      refine hno m ?_
      simp only [Finset.mem_Icc] at hm ⊢
      omega
    have hno_top : ¬ IsNeutsRenewalTime G (a + d + 1) ω := by
      refine hno (a + d + 1) ?_
      simp only [Finset.mem_Icc]
      omega
    have hstep : neutsProcessY G Z ξ (a + (d + 1)) ω =
        neutsProcessY G Z ξ (a + d) ω + Z (a + d + 1) ω := by
      rw [← add_assoc, neutsProcessY_succ]
      simp only [hno_top, ↓reduceIte]
    rw [hstep, ih hno_prev, add_assoc]
    congr 1
    have hIcc : Finset.Icc (a + 1) (a + (d + 1)) =
        insert (a + d + 1) (Finset.Icc (a + 1) (a + d)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), add_comm]

/-- At the first embedded step `n = 1`, `X'_1 = Z_0 + Z'_1` when `1 ≤ G_i(ω)` for all `i ≥ 1`. -/
theorem neutsEmbeddedX_one {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ) {ω : Ω}
    (hG : ∀ i ≥ 1, 1 ≤ G i ω) :
    neutsEmbeddedX G Z ξ 1 ω = Z 0 ω + neutsCompoundZ G Z 1 ω := by
  rw [neutsEmbeddedX_def, neutsCompoundZ_def]
  simp only [Nat.sub_self, neutsRenewalTime_zero, zero_add]
  have hT1 : 1 ≤ neutsRenewalTime G 1 ω := neutsRenewalTime_pos hG le_rfl
  have hd : neutsRenewalTime G 1 ω - 1 = 0 + (neutsRenewalTime G 1 ω - 1) := by omega
  rw [hd, neutsProcessY_add_nonRenewal G Z ξ 0 (neutsRenewalTime G 1 ω - 1) ω]
  · simp
  · intro m hm
    simp only [Finset.mem_Icc, zero_add] at hm
    refine not_isNeutsRenewalTime_of_between hG 0 ?_ ?_
    · simp only [neutsRenewalTime_zero]
      omega
    · change m < neutsRenewalTime G 1 ω
      omega

/-- Embedded chain recursion (`main.tex:608`): for `n ≥ 1` and `1 ≤ G_i(ω)` for all `i ≥ 1`,
`X'_{n+1} = ∑_{j=0}^{X'_n - 1} ξ_{T_n, j} + Z'_{n+1}`. -/
theorem neutsEmbeddedX_succ {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {ω : Ω} (hG : ∀ i ≥ 1, 1 ≤ G i ω) :
    neutsEmbeddedX G Z ξ (n + 1) ω =
      (∑ j ∈ Finset.range (neutsEmbeddedX G Z ξ n ω), ξ (neutsRenewalTime G n ω) j ω) +
        neutsCompoundZ G Z (n + 1) ω := by
  rw [neutsEmbeddedX_def, neutsEmbeddedX_def, neutsCompoundZ_succ]
  set Tn := neutsRenewalTime G n ω
  set Tn1 := neutsRenewalTime G (n + 1) ω
  have hTn_pos : 1 ≤ Tn := neutsRenewalTime_pos hG hn
  have hlt : Tn < Tn1 := neutsRenewalTime_strictMono hG (Nat.lt_succ_self n)
  have hd : Tn1 - 1 = Tn + (Tn1 - 1 - Tn) := by omega
  have hadd := neutsProcessY_add_nonRenewal G Z ξ Tn (Tn1 - 1 - Tn) ω ?_
  · rw [← hd] at hadd
    rw [hadd]
    have hren : IsNeutsRenewalTime G Tn ω := ⟨n, hn, rfl⟩
    rw [neutsProcessY_of_isNeutsRenewalTime G Z ξ hTn_pos hren]
  · intro m hm
    simp only [Finset.mem_Icc] at hm
    exact not_isNeutsRenewalTime_of_between hG n (by omega) (by omega)

/-- When `Z_0(ω) = 0`, the embedded chain recursion `main.tex:608` holds for all `n : ℕ`
(including `n = 0`). -/
theorem neutsEmbeddedX_succ_of_init_zero {Ω : Type*} (G Z : ℕ → Ω → ℕ) (ξ : ℕ → ℕ → Ω → ℕ)
    (n : ℕ) {ω : Ω} (hG : ∀ i ≥ 1, 1 ≤ G i ω) (hZ0 : Z 0 ω = 0) :
    neutsEmbeddedX G Z ξ (n + 1) ω =
      (∑ j ∈ Finset.range (neutsEmbeddedX G Z ξ n ω), ξ (neutsRenewalTime G n ω) j ω) +
        neutsCompoundZ G Z (n + 1) ω := by
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [neutsEmbeddedX_one G Z ξ hG, neutsEmbeddedX_def]
    simp [hZ0]
  · exact neutsEmbeddedX_succ G Z ξ (Nat.one_le_iff_ne_zero.mpr hn0) hG

/-! ### Log-moment equivalence for compound sums (`main.tex:150`, `main.tex:612-615`) -/

private lemma measurable_select_nat {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {G' : Ω → ℕ} (hG' : Measurable G') (H : ℕ → Ω → α) (hH : ∀ m, Measurable (H m)) :
    Measurable (fun ω ↦ H (G' ω) ω) := by
  intro s hs
  have hpre : (fun ω ↦ H (G' ω) ω) ⁻¹' s =
      ⋃ m : ℕ, (G' ⁻¹' {m}) ∩ (H m ⁻¹' s) := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun m ↦ (hG' (measurableSet_singleton m)).inter (hH m hs)

private lemma log_compoundSum_pointwise_le (m : ℕ) (z : ℕ → ℕ)
    (hz : ∀ i ≥ 1, 1 ≤ z i) :
    Real.log ((max 1 (∑ i ∈ Finset.Icc 1 m, z i) : ℕ) : ℝ) ≤
      (m : ℝ) + ∑ i ∈ Finset.Icc 1 m, Real.log (z i : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hsum_pos : 1 ≤ ∑ i ∈ Finset.Icc 1 m, z i := by
      have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm1⟩
      exact le_trans (hz 1 le_rfl) (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (z i)) h1)
    rw [max_eq_right hsum_pos]
    have hprod_pos : 1 ≤ ∏ j ∈ Finset.Icc 1 m, z j :=
      Finset.one_le_prod fun j hj ↦ hz j (Finset.mem_Icc.mp hj).1
    have hsum_le_prod : ∑ i ∈ Finset.Icc 1 m, z i ≤ m * ∏ j ∈ Finset.Icc 1 m, z j := by
      calc
        ∑ i ∈ Finset.Icc 1 m, z i
          ≤ ∑ _i ∈ Finset.Icc 1 m, (∏ j ∈ Finset.Icc 1 m, z j) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact Finset.single_le_prod (fun j hj ↦ hz j (Finset.mem_Icc.mp hj).1) hi
        _ = m * ∏ j ∈ Finset.Icc 1 m, z j := by
            simp [Nat.card_Icc]
    have hcast_le : ((∑ i ∈ Finset.Icc 1 m, z i : ℕ) : ℝ) ≤
        (m : ℝ) * ∏ j ∈ Finset.Icc 1 m, (z j : ℝ) := by
      exact_mod_cast hsum_le_prod
    have hlog_le : Real.log ((∑ i ∈ Finset.Icc 1 m, z i : ℕ) : ℝ) ≤
        Real.log ((m : ℝ) * ∏ j ∈ Finset.Icc 1 m, (z j : ℝ)) :=
      Real.log_le_log (by exact_mod_cast hsum_pos) hcast_le
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hprod_ne : (∏ j ∈ Finset.Icc 1 m, (z j : ℝ)) ≠ 0 := by
      have : (1 : ℝ) ≤ ∏ j ∈ Finset.Icc 1 m, (z j : ℝ) := by exact_mod_cast hprod_pos
      linarith
    rw [Real.log_mul hm_ne hprod_ne,
      Real.log_prod (fun j hj ↦ by
        have : 1 ≤ z j := hz j (Finset.mem_Icc.mp hj).1
        positivity)] at hlog_le
    have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    linarith

private lemma ennreal_sum_Icc_eq_tsum (m : ℕ) (g : ℕ → ℝ≥0∞) :
    ∑ i ∈ Finset.Icc 1 m, g i =
      ∑' k : ℕ, ({n : ℕ | k + 1 ≤ n}.indicator (1 : ℕ → ℝ≥0∞) m) * g (k + 1) := by
  rw [tsum_eq_sum (s := Finset.range m)]
  · refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      simp only [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      refine ⟨k + 1, ?_, by omega⟩
      simp only [Finset.mem_range] at hk
      simp only [Finset.mem_Icc]
      omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hsub : i - 1 + 1 = i := by omega
      have hmem : m ∈ {n : ℕ | i - 1 + 1 ≤ n} := by
        change i - 1 + 1 ≤ m
        omega
      rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul, hsub]
  · intro k hk
    simp only [Finset.mem_range, not_lt] at hk
    have hnot : m ∉ {n : ℕ | k + 1 ≤ n} := by
      change ¬ (k + 1 ≤ m)
      omega
    rw [Set.indicator_of_notMem hnot, zero_mul]

/-- Equivalence of the Theorem 3 logarithmic moment condition `E[ln Z'] < +∞ ↔ E[ln Z_1] < +∞`
for a compound sum `Z' = ∑_{i=1}^{G'} Z_i` of i.i.d. positive integer random variables `Z_i ≥ 1`
independent of `G'` with `P(G' ≥ 1) > 0` and `E[G'] < +∞` (`main.tex:150`, `main.tex:612-615`). -/
theorem integrable_log_compoundSum_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G' : Ω → ℕ} {Z : ℕ → Ω → ℕ}
    (hG' : Measurable G') (hZ : ∀ i, Measurable (Z i))
    (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hindep : ∀ i ≥ 1, IndepFun G' (Z i) P)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P)
    (hG'_pos : 0 < P {ω | 1 ≤ G' ω})
    (hG'_int : Integrable (fun ω ↦ (G' ω : ℝ)) P) :
    Integrable (fun ω ↦ Real.log ((max 1 (∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) : ℕ) : ℝ)) P ↔
      Integrable (fun ω ↦ Real.log (Z 1 ω : ℝ)) P := by
  let S : Ω → ℕ := fun ω ↦ max 1 (∑ i ∈ Finset.Icc 1 (G' ω), Z i ω)
  have hS_meas : Measurable S := by
    refine measurable_select_nat hG' (fun m ω ↦ max 1 (∑ i ∈ Finset.Icc 1 m, Z i ω)) fun m ↦ ?_
    exact (measurable_from_top : Measurable (max 1 : ℕ → ℕ)).comp
      (Finset.measurable_sum _ fun i _ ↦ hZ i)
  have hlogNat : Measurable (fun n : ℕ ↦ Real.log (n : ℝ)) := measurable_from_top
  have hlogS_meas : Measurable (fun ω ↦ Real.log (S ω : ℝ)) := hlogNat.comp hS_meas
  have hlogZ1_meas : Measurable (fun ω ↦ Real.log (Z 1 ω : ℝ)) := hlogNat.comp (hZ 1)
  have hlogS_nonneg (ω : Ω) : 0 ≤ Real.log (S ω : ℝ) := Real.log_natCast_nonneg (S ω)
  have hlogZ1_nonneg (ω : Ω) : 0 ≤ Real.log (Z 1 ω : ℝ) := Real.log_natCast_nonneg (Z 1 ω)
  have hintS_iff : Integrable (fun ω ↦ Real.log (S ω : ℝ)) P ↔
      (∫⁻ ω, ENNReal.ofReal (Real.log (S ω : ℝ)) ∂P) < ⊤ := by
    rw [Integrable, and_iff_right hlogS_meas.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hlogS_nonneg)]
  have hintZ1_iff : Integrable (fun ω ↦ Real.log (Z 1 ω : ℝ)) P ↔
      (∫⁻ ω, ENNReal.ofReal (Real.log (Z 1 ω : ℝ)) ∂P) < ⊤ := by
    rw [Integrable, and_iff_right hlogZ1_meas.aestronglyMeasurable,
      hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hlogZ1_nonneg)]
  change Integrable (fun ω ↦ Real.log (S ω : ℝ)) P ↔
    Integrable (fun ω ↦ Real.log (Z 1 ω : ℝ)) P
  rw [hintS_iff, hintZ1_iff]
  have hG'_lint : (∫⁻ ω, (G' ω : ℝ≥0∞) ∂P) < ⊤ := by
    have h := (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω : Ω ↦ Nat.cast_nonneg (G' ω))).mp hG'_int.2
    simpa using h
  let indFun (k : ℕ) : ℕ → ℝ≥0∞ := {n : ℕ | k + 1 ≤ n}.indicator (1 : ℕ → ℝ≥0∞)
  let logEnn : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.log (n : ℝ))
  have hindFun_meas (k : ℕ) : Measurable (indFun k) := measurable_from_top
  have hlogEnn_meas : Measurable logEnn := measurable_from_top
  constructor
  · intro hS_lt
    have hind_ind1 : (indFun 0 ∘ G') ⟂ᵢ[P] (logEnn ∘ Z 1) :=
      (hindep 1 le_rfl).comp (hindFun_meas 0) hlogEnn_meas
    have hprod_le : (∫⁻ ω, (indFun 0 ∘ G') ω * (logEnn ∘ Z 1) ω ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.log (S ω : ℝ)) ∂P := by
      refine lintegral_mono fun ω ↦ ?_
      dsimp [indFun, logEnn, S]
      by_cases h1 : 1 ≤ G' ω
      · have hmem : G' ω ∈ {n : ℕ | 0 + 1 ≤ n} := h1
        rw [Set.indicator_of_mem hmem, Pi.one_apply, one_mul]
        have hZ1_pos : (0 : ℝ) < (Z 1 ω : ℝ) := by
          have := hZ_pos 1 le_rfl ω
          positivity
        refine ENNReal.ofReal_le_ofReal (Real.log_le_log hZ1_pos ?_)
        have h1_mem : 1 ∈ Finset.Icc 1 (G' ω) := Finset.mem_Icc.mpr ⟨le_rfl, h1⟩
        have hle : Z 1 ω ≤ max 1 (∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) :=
          le_trans (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Z i ω)) h1_mem)
            (le_max_right _ _)
        exact_mod_cast hle
      · have hnot : G' ω ∉ {n : ℕ | 0 + 1 ≤ n} := h1
        rw [Set.indicator_of_notMem hnot, zero_mul]
        exact zero_le
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      ((hindFun_meas 0).comp hG').aemeasurable
      (hlogEnn_meas.comp (hZ 1)).aemeasurable hind_ind1] at hprod_le
    have hlhs : ∫⁻ ω, (indFun 0 ∘ G') ω ∂P = P {ω | 1 ≤ G' ω} := by
      have : (indFun 0 ∘ G') = {ω | 1 ≤ G' ω}.indicator (1 : Ω → ℝ≥0∞) := by
        ext ω
        dsimp [indFun]
        by_cases h1 : 1 ≤ G' ω
        · have hm1 : G' ω ∈ {n : ℕ | 0 + 1 ≤ n} := h1
          have hm2 : ω ∈ {ω | 1 ≤ G' ω} := h1
          rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Pi.one_apply, Pi.one_apply]
        · have hm1 : G' ω ∉ {n : ℕ | 0 + 1 ≤ n} := h1
          have hm2 : ω ∉ {ω | 1 ≤ G' ω} := h1
          rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
      have hset_meas : MeasurableSet {ω | 1 ≤ G' ω} :=
        hG' (MeasurableSet.of_discrete (s := {n : ℕ | 1 ≤ n}))
      rw [this, lintegral_indicator_one hset_meas]
    rw [hlhs] at hprod_le
    have hlt_top := lt_of_le_of_lt hprod_le hS_lt
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    change (∫⁻ ω, (logEnn ∘ Z 1) ω ∂P) = ⊤ at htop
    rw [htop, ENNReal.mul_top hG'_pos.ne'] at hlt_top
    exact lt_irrefl ⊤ hlt_top
  · intro hZ1_lt
    have hle : (∫⁻ ω, ENNReal.ofReal (Real.log (S ω : ℝ)) ∂P) ≤
        (∫⁻ ω, (G' ω : ℝ≥0∞) ∂P) +
          (∫⁻ ω, (G' ω : ℝ≥0∞) ∂P) * ∫⁻ ω, ENNReal.ofReal (Real.log (Z 1 ω : ℝ)) ∂P := by
      have hpt (ω : Ω) : ENNReal.ofReal (Real.log (S ω : ℝ)) ≤
          (G' ω : ℝ≥0∞) +
            ∑' k : ℕ, (indFun k ∘ G') ω * (logEnn ∘ Z (k + 1)) ω := by
        have h1 := ENNReal.ofReal_le_ofReal
          (log_compoundSum_pointwise_le (G' ω) (fun i ↦ Z i ω) (fun i hi ↦ hZ_pos i hi ω))
        rw [ENNReal.ofReal_add (Nat.cast_nonneg (G' ω))
          (Finset.sum_nonneg fun i _ ↦ Real.log_natCast_nonneg (Z i ω)),
          ENNReal.ofReal_natCast,
          ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Real.log_natCast_nonneg (Z i ω)),
          ennreal_sum_Icc_eq_tsum] at h1
        exact h1
      refine (lintegral_mono hpt).trans ?_
      have hmeas_term (k : ℕ) : AEMeasurable (fun ω ↦
          (indFun k ∘ G') ω * (logEnn ∘ Z (k + 1)) ω) P :=
        (((hindFun_meas k).comp hG').mul (hlogEnn_meas.comp (hZ (k + 1)))).aemeasurable
      have hG'_cast_meas : Measurable (fun ω ↦ (G' ω : ℝ≥0∞)) :=
        (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ≥0∞)).comp hG'
      rw [lintegral_add_left hG'_cast_meas, lintegral_tsum hmeas_term]
      refine add_le_add_right ?_ _
      have hterm (k : ℕ) :
          (∫⁻ ω, (indFun k ∘ G') ω * (logEnn ∘ Z (k + 1)) ω ∂P) =
          (∫⁻ ω, (indFun k ∘ G') ω ∂P) *
            ∫⁻ ω, ENNReal.ofReal (Real.log (Z 1 ω : ℝ)) ∂P := by
        have hind_k : (indFun k ∘ G') ⟂ᵢ[P] (logEnn ∘ Z (k + 1)) :=
          (hindep (k + 1) (Nat.succ_pos k)).comp (hindFun_meas k) hlogEnn_meas
        rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
          ((hindFun_meas k).comp hG').aemeasurable
          (hlogEnn_meas.comp (hZ (k + 1))).aemeasurable hind_k]
        congr 1
        exact ((hident (k + 1) (Nat.succ_pos k)).comp hlogEnn_meas).lintegral_eq
      simp_rw [hterm, ENNReal.tsum_mul_right]
      refine mul_le_mul_left ?_ _
      rw [← lintegral_tsum (fun k ↦ ((hindFun_meas k).comp hG').aemeasurable)]
      refine lintegral_mono fun ω ↦ ?_
      have h1 := ennreal_sum_Icc_eq_tsum (G' ω) (fun _ ↦ (1 : ℝ≥0∞))
      simp only [mul_one, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
        mul_one] at h1
      exact h1.symm.le
    exact lt_of_le_of_lt hle
      (ENNReal.add_lt_top.mpr ⟨hG'_lint, ENNReal.mul_lt_top hG'_lint hZ1_lt⟩)

/-! ### Exact log-tail scaling law for compound sums (`main.tex:612-615`) -/

/-- For `p ∈ [0, 1)`, the tail sum of the geometric law `P(G' ≥ k) = p^k` (`k ≥ 1`) equals
`E[G'] = ∑_{k=0}^∞ p^{k+1} = p / (1 - p)` (`main.tex:614`). -/
theorem tsum_geom_tail_succ {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∑' k : ℕ, p ^ (k + 1)) = p / (1 - p) := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_of_lt_one hp0 hp1, div_eq_mul_inv]

/-- For `p ∈ [0, 1)`, the expectation `∑_{m=0}^∞ m * ((1 - p) * p^m)` of the geometric law
`P(G' = m) = (1 - p) * p^m` (`P(G' ≥ k) = p^k`) equals `p / (1 - p)` (`main.tex:614`). -/
theorem tsum_mul_neutsGeomWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (∑' m : ℕ, (m : ℝ) * ((1 - p) * p ^ m)) = p / (1 - p) := by
  have hnorm : ‖p‖ < 1 := by
    rw [Real.norm_of_nonneg hp0]
    exact hp1
  have hrew : (fun m : ℕ ↦ (m : ℝ) * ((1 - p) * p ^ m)) =
      fun m : ℕ ↦ (1 - p) * ((m : ℝ) * p ^ m) := by
    ext m
    ring
  rw [hrew, tsum_mul_left, tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  have h1p : 1 - p ≠ 0 := by linarith
  field_simp

/-- The geometric mean `E[G'] = p / (1 - p)` equals `1` if and only if `p = 1 / 2`. -/
theorem geom_mean_eq_one_iff {p : ℝ} (hp1 : p < 1) :
    p / (1 - p) = 1 ↔ p = 1 / 2 := by
  have h1p : 1 - p ≠ 0 := by linarith
  rw [div_eq_iff h1p]
  constructor <;> intro h <;> linarith

/-- Union-bound upper estimate for the logarithmic tail of an `m`-fold sum `∑_{i=1}^m Z_i` of
identically distributed positive integer random variables `Z_i ≥ 1`:
`P(ln (∑_{i=1}^m Z_i) > t) ≤ m * P(ln Z_1 > t - ln m)`. -/
theorem logTailProb_sum_Icc_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P) (t : ℝ) :
    logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t ≤
      (m : ℝ) * logTailProb P (Z 1) (t - Real.log (m : ℝ)) := by
  rw [logTailProb_apply, logTailProb_apply]
  have hsub : {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)} ⊆
      ⋃ i ∈ Finset.Icc 1 m, {ω : Ω | t - Real.log (m : ℝ) < Real.log (Z i ω : ℝ)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
    by_contra hall
    push Not at hall
    have hsum_le : ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ) ≤ Real.exp t := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      calc
        ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)
          = ∑ i ∈ Finset.Icc 1 m, (Z i ω : ℝ) := by push_cast; rfl
        _ ≤ ∑ _i ∈ Finset.Icc 1 m, Real.exp (t - Real.log (m : ℝ)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi1 : 1 ≤ Z i ω := hZ_pos i (Finset.mem_Icc.mp hi).1 ω
            have hpos : (0 : ℝ) < (Z i ω : ℝ) := by positivity
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr (hall i hi)
        _ = (m : ℝ) * Real.exp (t - Real.log (m : ℝ)) := by
            simp [Nat.card_Icc]
        _ = Real.exp t := by
            rw [Real.exp_sub, Real.exp_log hm_pos, mul_div_cancel₀ _ hm_pos.ne']
    have hsum_pos : 1 ≤ ∑ i ∈ Finset.Icc 1 m, Z i ω := by
      have h1 : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
      exact le_trans (hZ_pos 1 le_rfl ω)
        (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (Z i ω)) h1)
    have hpos : (0 : ℝ) < ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ) := by positivity
    have hlog_le : Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ) ≤ t := by
      simpa [Real.log_exp] using Real.log_le_log hpos hsum_le
    linarith
  have hle1 : P.real {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)} ≤
      ∑ i ∈ Finset.Icc 1 m, P.real {ω : Ω | t - Real.log (m : ℝ) < Real.log (Z i ω : ℝ)} :=
    (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
  have heq : ∀ i ∈ Finset.Icc 1 m,
      P.real {ω : Ω | t - Real.log (m : ℝ) < Real.log (Z i ω : ℝ)} =
        P.real {ω : Ω | t - Real.log (m : ℝ) < Real.log (Z 1 ω : ℝ)} := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hset : MeasurableSet {n : ℕ | t - Real.log (m : ℝ) < Real.log (n : ℝ)} :=
      MeasurableSet.of_discrete
    exact congrArg ENNReal.toReal ((hident i hi1).measure_mem_eq hset)
  rw [Finset.sum_congr rfl heq, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
    nsmul_eq_mul] at hle1
  exact hle1

private lemma one_sub_one_sub_pow_eq (x : ℝ) (m : ℕ) :
    1 - (1 - x) ^ m = x * ∑ j ∈ Finset.range m, (1 - x) ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ← ih, pow_succ]
    ring

/-- Lower-bound estimate for the logarithmic tail of an `m`-fold sum `∑_{i=1}^m Z_i` of i.i.d.
positive integer random variables `Z_i ≥ 1`:
`1 - (1 - P(ln Z_1 > t))^m ≤ P(ln (∑_{i=1}^m Z_i) > t)`. -/
theorem one_sub_one_sub_logTailProb_pow_le_sum_Icc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} {m : ℕ}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_pos : ∀ i ∈ Finset.Icc 1 m, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ∈ Finset.Icc 1 m, IdentDistrib (Z i) (Z 1) P P) (t : ℝ) :
    1 - (1 - logTailProb P (Z 1) t) ^ m ≤
      logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t := by
  rw [logTailProb_apply, logTailProb_apply]
  let S : Set Ω := {ω : Ω | t < Real.log ((∑ j ∈ Finset.Icc 1 m, Z j ω : ℕ) : ℝ)}
  let A : Set ℕ := {n : ℕ | Real.log (n : ℝ) ≤ t}
  have hsum_meas : Measurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 m, Z j ω) :=
    Finset.measurable_sum _ fun i _ ↦ hZ_meas i
  have hS_meas : MeasurableSet S :=
    hsum_meas (MeasurableSet.of_discrete (s := {n : ℕ | t < Real.log (n : ℝ)}))
  have hsub : Sᶜ ⊆ ⋂ i ∈ Finset.Icc 1 m, Z i ⁻¹' A := by
    intro ω hω
    simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hω
    simp only [A, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
    intro i hi
    have hi_pos : (0 : ℝ) < (Z i ω : ℝ) := by
      have := hZ_pos i hi ω
      positivity
    have hle_nat : Z i ω ≤ ∑ j ∈ Finset.Icc 1 m, Z j ω :=
      Finset.single_le_sum (fun j _ ↦ Nat.zero_le (Z j ω)) hi
    have hlog_le : Real.log (Z i ω : ℝ) ≤
        Real.log ((∑ j ∈ Finset.Icc 1 m, Z j ω : ℕ) : ℝ) :=
      Real.log_le_log hi_pos (by exact_mod_cast hle_nat)
    exact le_trans hlog_le hω
  have hbiInter : P (⋂ i ∈ Finset.Icc 1 m, Z i ⁻¹' A) =
      ∏ i ∈ Finset.Icc 1 m, P (Z i ⁻¹' A) :=
    hZ_indep.measure_inter_preimage_eq_mul (Finset.Icc 1 m) (fun _ _ ↦ MeasurableSet.of_discrete)
  have hbiInter_real : P.real (⋂ i ∈ Finset.Icc 1 m, Z i ⁻¹' A) =
      ∏ i ∈ Finset.Icc 1 m, P.real (Z i ⁻¹' A) := by
    simp only [Measure.real, hbiInter, ENNReal.toReal_prod]
  have hZ1_compl : Z 1 ⁻¹' A = {ω : Ω | t < Real.log (Z 1 ω : ℝ)}ᶜ := by
    ext ω
    simp [A]
  have hZ1_meas : MeasurableSet {ω : Ω | t < Real.log (Z 1 ω : ℝ)} :=
    hZ_meas 1 (MeasurableSet.of_discrete (s := {n : ℕ | t < Real.log (n : ℝ)}))
  have heq : ∀ i ∈ Finset.Icc 1 m,
      P.real (Z i ⁻¹' A) = 1 - P.real {ω : Ω | t < Real.log (Z 1 ω : ℝ)} := by
    intro i hi
    have h1 : P.real (Z i ⁻¹' A) = P.real (Z 1 ⁻¹' A) :=
      congrArg ENNReal.toReal ((hident i hi).measure_mem_eq MeasurableSet.of_discrete)
    rw [h1, hZ1_compl, probReal_compl_eq_one_sub hZ1_meas]
  have hprod : P.real (⋂ i ∈ Finset.Icc 1 m, Z i ⁻¹' A) =
      (1 - P.real {ω : Ω | t < Real.log (Z 1 ω : ℝ)}) ^ m := by
    rw [hbiInter_real, Finset.prod_congr rfl heq, Finset.prod_const, Nat.card_Icc,
      add_tsub_cancel_right]
  have hcompl_le : P.real Sᶜ ≤ (1 - P.real {ω : Ω | t < Real.log (Z 1 ω : ℝ)}) ^ m := by
    rw [← hprod]
    exact measureReal_mono hsub (measure_ne_top P _)
  rw [probReal_compl_eq_one_sub hS_meas] at hcompl_le
  change 1 - (1 - P.real {ω : Ω | t < Real.log (Z 1 ω : ℝ)}) ^ m ≤ P.real S
  linarith

/-- Exact logarithmic tail scaling for an `m`-term sum `∑_{i=1}^m Z_i` (`m ≥ 1`) of i.i.d.
positive integer random variables: if `t * P(ln Z_1 > t) → c`, then
`lim_{t → ∞} t * P(ln (∑_{i=1}^m Z_i) > t) = m * c`. -/
theorem tendsto_sum_Icc_logTail_of_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P)
    {c : ℝ} (hc : Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t)
      atTop (𝓝 ((m : ℝ) * c)) := by
  have hlower : ∀ t : ℝ,
      1 - (1 - logTailProb P (Z 1) t) ^ m ≤
        logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t :=
    one_sub_one_sub_logTailProb_pow_le_sum_Icc P hZ_meas hZ_indep
      (fun i hi ↦ hZ_pos i (Finset.mem_Icc.mp hi).1)
      (fun i hi ↦ hident i (Finset.mem_Icc.mp hi).1)
  have hq0 : Tendsto (logTailProb P (Z 1)) atTop (𝓝 0) := by
    have hmul := hc.mul tendsto_inv_atTop_zero
    rw [mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mul_comm t, mul_assoc, mul_inv_cancel₀ ht.ne', mul_one]
  have hlow_lim : Tendsto (fun t : ℝ ↦ t * (1 - (1 - logTailProb P (Z 1) t) ^ m))
      atTop (𝓝 ((m : ℝ) * c)) := by
    have hsum : ∀ k : ℕ,
        Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range k, (1 - logTailProb P (Z 1) t) ^ j)
          atTop (𝓝 (k : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp_rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
        refine ih.add ?_
        have hsub : Tendsto (fun t : ℝ ↦ 1 - logTailProb P (Z 1) t) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hq0
        simpa using hsub.pow k
    have hprod := hc.mul (hsum m)
    rw [mul_comm c (m : ℝ)] at hprod
    refine hprod.congr fun t ↦ ?_
    rw [one_sub_one_sub_pow_eq, ← mul_assoc]
  have hhigh_lim : Tendsto
      (fun t : ℝ ↦ t * ((m : ℝ) * logTailProb P (Z 1) (t - Real.log (m : ℝ))))
      atTop (𝓝 ((m : ℝ) * c)) := by
    have hshift : Tendsto (fun t : ℝ ↦ (t - Real.log (m : ℝ)) *
        logTailProb P (Z 1) (t - Real.log (m : ℝ))) atTop (𝓝 c) :=
      hc.comp (tendsto_atTop_add_const_right atTop (-Real.log (m : ℝ)) tendsto_id)
    have hrat : Tendsto (fun t : ℝ ↦ t / (t - Real.log (m : ℝ))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.log (m : ℝ) * t⁻¹)⁻¹)
          atTop (𝓝 ((1 - Real.log (m : ℝ) * 0)⁻¹)) :=
        Tendsto.inv₀
          (tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (Real.log (m : ℝ))))
          (by norm_num)
      rw [mul_zero, sub_zero, inv_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (max 0 (Real.log (m : ℝ)))] with t ht
      have ht0 : t ≠ 0 := (lt_of_le_of_lt (le_max_left 0 _) ht).ne'
      field_simp
    have hprod := (hrat.mul hshift).const_mul (m : ℝ)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.log (m : ℝ))] with t ht
    have hne : t - Real.log (m : ℝ) ≠ 0 := sub_ne_zero.mpr ht.ne'
    calc
      (m : ℝ) * (t / (t - Real.log (m : ℝ)) *
          ((t - Real.log (m : ℝ)) * logTailProb P (Z 1) (t - Real.log (m : ℝ))))
        = (m : ℝ) * ((t / (t - Real.log (m : ℝ)) * (t - Real.log (m : ℝ))) *
            logTailProb P (Z 1) (t - Real.log (m : ℝ))) := by ring
      _ = (m : ℝ) * (t * logTailProb P (Z 1) (t - Real.log (m : ℝ))) := by
          rw [div_mul_cancel₀ _ hne]
      _ = t * ((m : ℝ) * logTailProb P (Z 1) (t - Real.log (m : ℝ))) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (hlower t) ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact mul_le_mul_of_nonneg_left (logTailProb_sum_Icc_le P hm hZ_pos hident t) ht

private lemma tendsto_geom_tsum_of_tendsto {p c B : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    {q : ℕ → ℝ → ℝ}
    (hq_lim : ∀ m : ℕ, Tendsto (fun t : ℝ ↦ t * q m t) atTop (𝓝 ((m : ℝ) * c)))
    (hq_bound : ∀ᶠ t in atTop, ∀ m : ℕ, ‖t * q m t‖ ≤ B * (m : ℝ)) :
    Tendsto (fun t : ℝ ↦ t * ∑' m : ℕ, ((1 - p) * p ^ m) * q m t)
      atTop (𝓝 ((p / (1 - p)) * c)) := by
  have h1p : 0 ≤ 1 - p := by linarith
  have hnorm : ‖p‖ < 1 := by
    rw [Real.norm_of_nonneg hp0]
    exact hp1
  have hsum_bound : Summable (fun m : ℕ ↦ ((1 - p) * p ^ m) * (B * (m : ℝ))) := by
    have hs : Summable (fun m : ℕ ↦ ((1 - p) * B) * ((m : ℝ) * p ^ m)) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable.mul_left ((1 - p) * B)
    refine hs.congr fun m ↦ by ring
  have hdom : Tendsto (fun t : ℝ ↦ ∑' m : ℕ, ((1 - p) * p ^ m) * (t * q m t))
      atTop (𝓝 (∑' m : ℕ, ((1 - p) * p ^ m) * ((m : ℝ) * c))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_bound
      (fun m ↦ (hq_lim m).const_mul ((1 - p) * p ^ m)) ?_
    filter_upwards [hq_bound] with t ht m
    have hpm : 0 ≤ (1 - p) * p ^ m := mul_nonneg h1p (pow_nonneg hp0 m)
    rw [norm_mul, Real.norm_of_nonneg hpm]
    exact mul_le_mul_of_nonneg_left (ht m) hpm
  have htarget : (∑' m : ℕ, ((1 - p) * p ^ m) * ((m : ℝ) * c)) = (p / (1 - p)) * c := by
    have hrew : (fun m : ℕ ↦ ((1 - p) * p ^ m) * ((m : ℝ) * c)) =
        fun m : ℕ ↦ ((m : ℝ) * ((1 - p) * p ^ m)) * c := by
      ext m
      ring
    rw [hrew, tsum_mul_right, tsum_mul_neutsGeomWeight hp0 hp1]
  rw [htarget] at hdom
  refine hdom.congr fun t ↦ ?_
  rw [← tsum_mul_left]
  refine tsum_congr fun m ↦ by ring

/-- Law of total probability for the logarithmic tail of a geometric compound sum
`∑_{i=1}^{G'} Z_i`: conditioning on `G' = m` decomposes `P(ln (∑_{i=1}^{G'} Z_i) > t)` as
`∑_{m=0}^∞ (1 - p) p^m P(ln (∑_{i=1}^m Z_i) > t)`. -/
theorem logTailProb_compoundSum_eq_tsum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G' : Ω → ℕ} {Z : ℕ → Ω → ℕ} {p : ℝ}
    (hG'_meas : Measurable G') (hZ_meas : ∀ i, Measurable (Z i))
    (hindep : IndepFun G' (fun ω i ↦ Z i ω) P)
    (hG'_law : ∀ m : ℕ, P.real {ω | G' ω = m} = (1 - p) * p ^ m) (t : ℝ) :
    logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t =
      ∑' m : ℕ, ((1 - p) * p ^ m) *
        logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t := by
  rw [logTailProb_apply]
  let E : ℕ → Set Ω := fun m ↦
    {ω : Ω | G' ω = m} ∩ {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)}
  have hdecomp : {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 (G' ω), Z i ω : ℕ) : ℝ)} =
      ⋃ m : ℕ, E m := by
    ext ω
    simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      exact ⟨G' ω, rfl, h⟩
    · rintro ⟨m, rfl, h⟩
      exact h
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m₁ m₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne ?_
    exact h₁.1.symm.trans h₂.1
  have hE_meas : ∀ m : ℕ, MeasurableSet (E m) := by
    intro m
    have h1 : MeasurableSet {ω : Ω | G' ω = m} := hG'_meas (measurableSet_singleton m)
    have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) :=
      Finset.measurable_sum _ fun i _ ↦ hZ_meas i
    have h2 : MeasurableSet {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)} :=
      hsum_meas (MeasurableSet.of_discrete (s := {n : ℕ | t < Real.log (n : ℝ)}))
    exact h1.inter h2
  rw [hdecomp, Measure.real, measure_iUnion hdisj hE_meas,
    ENNReal.tsum_toReal_eq (fun m ↦ measure_ne_top P (E m))]
  refine tsum_congr fun m ↦ ?_
  have hsumFun_meas : Measurable (fun z : ℕ → ℕ ↦ ∑ i ∈ Finset.Icc 1 m, z i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hind_m : IndepFun G' (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) P :=
    hindep.comp measurable_id hsumFun_meas
  have hEm_eq : P (E m) =
      P {ω : Ω | G' ω = m} *
        P {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)} := by
    have hpreG : G' ⁻¹' {m} = {ω : Ω | G' ω = m} := by ext ω; simp
    have hpreS : (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) ⁻¹' {n : ℕ | t < Real.log (n : ℝ)} =
        {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 m, Z i ω : ℕ) : ℝ)} := rfl
    have h := hind_m.measure_inter_preimage_eq_mul {m}
      {n : ℕ | t < Real.log (n : ℝ)} (measurableSet_singleton m) MeasurableSet.of_discrete
    rw [hpreG, hpreS] at h
    exact h
  rw [hEm_eq, ENNReal.toReal_mul, ← Measure.real, ← Measure.real, hG'_law m, logTailProb_apply]

/-- Linear domination bound for the rescaled `m`-fold sum logarithmic tails: if
`t * P(ln Z_1 > t) → c`, then there exists `B : ℝ` such that eventually for all `m : ℕ`,
`‖t * P(ln (∑_{i=1}^m Z_i) > t)‖ ≤ B * m`. -/
theorem eventually_norm_mul_logTailProb_sum_Icc_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℕ} {c : ℝ}
    (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P)
    (hc : Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 c)) :
    ∃ B : ℝ, ∀ᶠ t in atTop, ∀ m : ℕ,
      ‖t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t‖ ≤ B * (m : ℝ) := by
  have hIio : ∀ᶠ u in atTop, u * logTailProb P (Z 1) u < c + 1 :=
    hc.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hIio
  set M : ℝ := max 1 (max T₀ (c + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMT₀ : T₀ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMc : c + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hbound_u : ∀ u : ℝ, 0 ≤ u → u * logTailProb P (Z 1) u ≤ M := by
    intro u hu
    by_cases hTu : T₀ ≤ u
    · exact le_trans (hT₀ u hTu).le hMc
    · push Not at hTu
      have hle1 : logTailProb P (Z 1) u ≤ 1 := by
        rw [logTailProb_apply]
        exact measureReal_le_one
      have hmul : u * logTailProb P (Z 1) u ≤ u * 1 := mul_le_mul_of_nonneg_left hle1 hu
      linarith
  refine ⟨2 * M + 2, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht m
  have ht0 : 0 ≤ t := by linarith
  have htail_nonneg : 0 ≤ logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t := by
    rw [logTailProb_apply]
    exact measureReal_nonneg
  rw [Real.norm_of_nonneg (mul_nonneg ht0 htail_nonneg)]
  rcases eq_or_ne m 0 with rfl | hm0
  · have hzero : logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 0, Z i ω) t = 0 := by
      rw [logTailProb_apply]
      have hempty : {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 0, Z i ω : ℕ) : ℝ)} = ∅ := by
        ext ω
        simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.sum_empty, Nat.cast_zero,
          Real.log_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        linarith
      rw [hempty, measureReal_empty]
    rw [hzero, mul_zero, Nat.cast_zero, mul_zero]
  · have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    by_cases hlog : Real.log (m : ℝ) ≤ t / 2
    · set u : ℝ := t - Real.log (m : ℝ)
      have hu0 : 0 ≤ u := by linarith
      have htu : t ≤ 2 * u := by linarith
      have hsum_le := logTailProb_sum_Icc_le P hm hZ_pos hident t
      have hq_nonneg : 0 ≤ logTailProb P (Z 1) u := by
        rw [logTailProb_apply]
        exact measureReal_nonneg
      calc
        t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t
          ≤ t * ((m : ℝ) * logTailProb P (Z 1) u) := mul_le_mul_of_nonneg_left hsum_le ht0
        _ ≤ (2 * u) * ((m : ℝ) * logTailProb P (Z 1) u) :=
            mul_le_mul_of_nonneg_right htu (mul_nonneg hm_pos.le hq_nonneg)
        _ = 2 * (m : ℝ) * (u * logTailProb P (Z 1) u) := by ring
        _ ≤ 2 * (m : ℝ) * M :=
            mul_le_mul_of_nonneg_left (hbound_u u hu0) (by positivity)
        _ = (2 * M) * (m : ℝ) := by ring
        _ ≤ (2 * M + 2) * (m : ℝ) := by nlinarith
    · push Not at hlog
      have hle1 : logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t ≤ 1 := by
        rw [logTailProb_apply]
        exact measureReal_le_one
      have hlog_m : Real.log (m : ℝ) ≤ (m : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hm_pos) (by linarith)
      have hmul : t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t ≤ t * 1 :=
        mul_le_mul_of_nonneg_left hle1 ht0
      nlinarith

/-- Exact compound-sum logarithmic tail scaling law (`main.tex:612-615`): for a geometric random
variable `G'` with `P(G' = m) = (1 - p) * p^m` (`p ∈ [0, 1)`) independent of an i.i.d. sequence
`Z_i ≥ 1` satisfying `t * P(ln Z_1 > t) → c`,
`lim_{t → ∞} t * P(ln (∑_{i=1}^{G'} Z_i) > t) = (p / (1 - p)) * c`. -/
theorem tendsto_compoundSum_logTail_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G' : Ω → ℕ} {Z : ℕ → Ω → ℕ} {p c : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hG'_meas : Measurable G')
    (hG'_law : ∀ m : ℕ, P.real {ω | G' ω = m} = (1 - p) * p ^ m)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P)
    (hindep : IndepFun G' (fun ω i ↦ Z i ω) P)
    (hc : Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t)
      atTop (𝓝 ((p / (1 - p)) * c)) := by
  obtain ⟨B, hB⟩ := eventually_norm_mul_logTailProb_sum_Icc_le hZ_pos hident hc
  have hq_lim : ∀ m : ℕ,
      Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 m, Z i ω) t)
        atTop (𝓝 ((m : ℝ) * c)) := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [Nat.cast_zero, zero_mul]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [logTailProb_apply]
      have hempty : {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 0, Z i ω : ℕ) : ℝ)} = ∅ := by
        ext ω
        simp only [Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)), Finset.sum_empty, Nat.cast_zero,
          Real.log_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact ht.le
      rw [hempty, measureReal_empty, mul_zero]
    · exact tendsto_sum_Icc_logTail_of_tendsto P (Nat.one_le_iff_ne_zero.mpr hm0)
        hZ_meas hZ_indep hZ_pos hident hc
  have htsum := tendsto_geom_tsum_of_tendsto hp0 hp1 hq_lim hB
  refine htsum.congr fun t ↦ ?_
  rw [logTailProb_compoundSum_eq_tsum hG'_meas hZ_meas hindep hG'_law t]

/-- Invariance of the `c = 0` regime under geometric compounding (`main.tex:612-615`): if
`t * P(ln Z_1 > t) → 0`, then `t * P(ln (∑_{i=1}^{G'} Z_i) > t) → 0`. -/
theorem tendsto_compoundSum_logTail_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G' : Ω → ℕ} {Z : ℕ → Ω → ℕ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hG'_meas : Measurable G')
    (hG'_law : ∀ m : ℕ, P.real {ω | G' ω = m} = (1 - p) * p ^ m)
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z P)
    (hZ_pos : ∀ i ≥ 1, ∀ ω, 1 ≤ Z i ω)
    (hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P)
    (hindep : IndepFun G' (fun ω i ↦ Z i ω) P)
    (hc : Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t)
      atTop (𝓝 0) := by
  simpa only [mul_zero] using tendsto_compoundSum_logTail_of_tendsto hp0 hp1 hG'_meas hG'_law
    hZ_meas hZ_indep hZ_pos hident hindep hc

/-- Invariance of the `c = +∞` regime under geometric compounding (`main.tex:612-615`): for
`p ∈ (0, 1)`, if `t * P(ln Z_1 > t) → +∞`, then `t * P(ln (∑_{i=1}^{G'} Z_i) > t) → +∞`. -/
theorem tendsto_compoundSum_logTail_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G' : Ω → ℕ} {Z : ℕ → Ω → ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (hG'_law : ∀ m : ℕ, P.real {ω | G' ω = m} = (1 - p) * p ^ m)
    (hindep : IndepFun G' (fun ω i ↦ Z i ω) P)
    (hinf : Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop atTop) :
    Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t)
      atTop atTop := by
  have hcoeff : 0 < (1 - p) * p := mul_pos (by linarith) hp0
  have hscaled : Tendsto (fun t : ℝ ↦ ((1 - p) * p) * (t * logTailProb P (Z 1) t))
      atTop atTop :=
    hinf.const_mul_atTop hcoeff
  refine tendsto_atTop_mono' atTop ?_ hscaled
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hsub : {ω : Ω | G' ω = 1} ∩ {ω : Ω | t < Real.log (Z 1 ω : ℝ)} ⊆
      {ω : Ω | t < Real.log ((∑ i ∈ Finset.Icc 1 (G' ω), Z i ω : ℕ) : ℝ)} := by
    intro ω hω
    rcases hω with ⟨hG1, hZ1⟩
    simp only [Set.mem_ofPred_eq] at hG1 hZ1 ⊢
    rw [hG1, Finset.Icc_self, Finset.sum_singleton]
    exact hZ1
  have hind1 : IndepFun G' (Z 1) P := hindep.comp measurable_id (measurable_pi_apply 1)
  have hinter : P ({ω : Ω | G' ω = 1} ∩ {ω : Ω | t < Real.log (Z 1 ω : ℝ)}) =
      P {ω : Ω | G' ω = 1} * P {ω : Ω | t < Real.log (Z 1 ω : ℝ)} := by
    have hpre1 : G' ⁻¹' {1} = {ω : Ω | G' ω = 1} := by ext ω; simp
    have hpreZ : Z 1 ⁻¹' {n : ℕ | t < Real.log (n : ℝ)} =
        {ω : Ω | t < Real.log (Z 1 ω : ℝ)} := rfl
    have h := hind1.measure_inter_preimage_eq_mul {1} {n : ℕ | t < Real.log (n : ℝ)}
      (measurableSet_singleton 1) MeasurableSet.of_discrete
    rw [hpre1, hpreZ] at h
    exact h
  have hle : ((1 - p) * p) * logTailProb P (Z 1) t ≤
      logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t := by
    rw [logTailProb_apply, logTailProb_apply]
    have h1 : P.real ({ω : Ω | G' ω = 1} ∩ {ω : Ω | t < Real.log (Z 1 ω : ℝ)}) =
        ((1 - p) * p) * P.real {ω : Ω | t < Real.log (Z 1 ω : ℝ)} := by
      rw [Measure.real, hinter, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
        hG'_law 1, pow_one]
    rw [← h1]
    exact measureReal_mono hsub (measure_ne_top P _)
  calc
    ((1 - p) * p) * (t * logTailProb P (Z 1) t)
      = t * (((1 - p) * p) * logTailProb P (Z 1) t) := by ring
    _ ≤ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t :=
        mul_le_mul_of_nonneg_left hle ht

/-! ### Concrete geometric law and product probability space (`main.tex:612-615`) -/

/-- Concrete product probability space realizing the Section 5 geometric compound sum
`Z' = ∑_{i=1}^{G'} Z_i` (`main.tex:612-615`): for any `p ∈ (0, 1)` and any probability measure
`μZ` on `ℕ` charging `{0}` with mass `0` and satisfying `t * μZ(ln k > t) → c`, the product
measure
`P = (ProbabilityTheory.geometricMeasure ⟨1 - p, ...⟩).prod (Measure.infinitePi (fun _ ↦ μZ))`
on `ℕ × (ℕ → ℕ)` with `G' ω = ω.1` and `Z i ω = max 1 (ω.2 i)` yields `t * P(ln Z_1 > t) → c`,
`t * P(ln (∑_{i=1}^{G'} Z_i) > t) → (p / (1 - p)) * c`, and `(p / (1 - p)) * c ≠ c` whenever
`c > 0` and `p ≠ 1 / 2`. -/
theorem exists_compoundSum_probSpace_of_measure {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1)
    (μZ : Measure ℕ) [IsProbabilityMeasure μZ] (hμZ0 : μZ {0} = 0)
    (hμZ : Tendsto (fun t : ℝ ↦ t * μZ.real {k : ℕ | t < Real.log (k : ℝ)}) atTop (𝓝 c)) :
    let P : Measure (ℕ × (ℕ → ℕ)) :=
      (ProbabilityTheory.geometricMeasure
        ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩).prod
        (Measure.infinitePi (fun _ : ℕ ↦ μZ))
    let G' : ℕ × (ℕ → ℕ) → ℕ := Prod.fst
    let Z : ℕ → ℕ × (ℕ → ℕ) → ℕ := fun i ω ↦ max 1 (ω.2 i)
    IsProbabilityMeasure P ∧
      Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 c) ∧
      Tendsto (fun t : ℝ ↦ t * logTailProb P (fun ω ↦ ∑ i ∈ Finset.Icc 1 (G' ω), Z i ω) t)
        atTop (𝓝 ((p / (1 - p)) * c)) ∧
      (0 < c → p ≠ 1 / 2 → (p / (1 - p)) * c ≠ c) := by
  let q : unitInterval := ⟨1 - p, sub_nonneg.mpr hp1.le, sub_le_self 1 hp0.le⟩
  let μG : Measure ℕ := ProbabilityTheory.geometricMeasure q
  let μPi : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ μZ)
  let P : Measure (ℕ × (ℕ → ℕ)) := μG.prod μPi
  let G' : ℕ × (ℕ → ℕ) → ℕ := Prod.fst
  let Z : ℕ → ℕ × (ℕ → ℕ) → ℕ := fun i ω ↦ max 1 (ω.2 i)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hG'_meas : Measurable G' := measurable_fst
  have hG'_law : ∀ m : ℕ, P.real {ω | G' ω = m} = (1 - p) * p ^ m := by
    intro m
    have hset : {ω : ℕ × (ℕ → ℕ) | G' ω = m} = ({m} : Set ℕ) ×ˢ (Set.univ : Set (ℕ → ℕ)) := by
      ext ω
      simp [G']
    have hq0 : q ≠ 0 := fun h ↦ by
      have := congrArg Subtype.val h
      dsimp [q] at this
      linarith
    rw [hset, Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real,
      ProbabilityTheory.geometricMeasure_real_singleton hq0 m]
    simp [q]
    ring
  have hZ_meas : ∀ i : ℕ, Measurable (Z i) := fun i ↦
    (measurable_from_top : Measurable (max 1 : ℕ → ℕ)).comp
      ((measurable_pi_apply i).comp measurable_snd)
  have hZ_pos : ∀ i ≥ 1, ∀ ω : ℕ × (ℕ → ℕ), 1 ≤ Z i ω := fun _ _ ω ↦ le_max_left 1 _
  have hmax1_ae : (max 1 : ℕ → ℕ) =ᵐ[μZ] id := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun k hk ↦ ?_) hμZ0
    simp only [Set.mem_ofPred_eq, id_eq] at hk
    simp only [Set.mem_singleton_iff]
    omega
  have hmap_max1 : μZ.map (max 1 : ℕ → ℕ) = μZ := by
    rw [Measure.map_congr hmax1_ae, Measure.map_id]
  have hmap_snd : P.map Prod.snd = μPi := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hZ_map : ∀ i : ℕ, P.map (Z i) = μZ := by
    intro i
    have hcomp : Z i = (max 1 : ℕ → ℕ) ∘ ((fun u : ℕ → ℕ ↦ u i) ∘ Prod.snd) := rfl
    rw [hcomp, ← Measure.map_map measurable_from_top ((measurable_pi_apply i).comp measurable_snd),
      ← Measure.map_map (measurable_pi_apply i) measurable_snd, hmap_snd,
      Measure.infinitePi_map_eval, hmap_max1]
  have hident : ∀ i ≥ 1, IdentDistrib (Z i) (Z 1) P P := fun i _ ↦
    ⟨(hZ_meas i).aemeasurable, (hZ_meas 1).aemeasurable, (hZ_map i).trans (hZ_map 1).symm⟩
  have hZ_indep : iIndepFun Z P := by
    have hpi : iIndepFun (fun i (u : ℕ → ℕ) ↦ max 1 (u i)) μPi :=
      iIndepFun_infinitePi (X := fun _ k ↦ max 1 k) (fun _ ↦ measurable_from_top)
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro s sets hsets
    have hpre_iInter : (⋂ i ∈ s, Z i ⁻¹' sets i) =
        Prod.snd ⁻¹' (⋂ i ∈ s, (fun u : ℕ → ℕ ↦ max 1 (u i)) ⁻¹' sets i) := by
      ext ω
      simp [Z]
    have hmeas_iInter :
        MeasurableSet (⋂ i ∈ s, (fun u : ℕ → ℕ ↦ max 1 (u i)) ⁻¹' sets i) :=
      MeasurableSet.biInter s.countable_toSet fun i hi ↦
        ((measurable_from_top : Measurable (max 1 : ℕ → ℕ)).comp (measurable_pi_apply i))
          (hsets i hi)
    rw [hpre_iInter, ← Measure.map_apply measurable_snd hmeas_iInter, hmap_snd,
      hpi.measure_inter_preimage_eq_mul s hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmeas_i : MeasurableSet ((fun u : ℕ → ℕ ↦ max 1 (u i)) ⁻¹' sets i) :=
      ((measurable_from_top : Measurable (max 1 : ℕ → ℕ)).comp (measurable_pi_apply i))
        (hsets i hi)
    rw [← hmap_snd, Measure.map_apply measurable_snd hmeas_i]
    rfl
  have hindep_fst_snd : IndepFun Prod.fst Prod.snd P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have h1 : Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t := by ext ω; simp
    have h2 : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (ℕ → ℕ)) := by ext ω; simp
    have h3 : Prod.snd ⁻¹' t = (Set.univ : Set ℕ) ×ˢ t := by ext ω; simp
    rw [h1, h2, h3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  have hindep : IndepFun G' (fun ω i ↦ Z i ω) P := by
    have hmeas_pi : Measurable (fun u : ℕ → ℕ ↦ fun i : ℕ ↦ max 1 (u i)) :=
      measurable_pi_iff.mpr fun i ↦ measurable_from_top.comp (measurable_pi_apply i)
    exact hindep_fst_snd.comp measurable_id hmeas_pi
  have hZ1_tail : ∀ t : ℝ, logTailProb P (Z 1) t = μZ.real {k : ℕ | t < Real.log (k : ℝ)} := by
    intro t
    rw [logTailProb_apply, Measure.real, Measure.real]
    have hmeas_set : MeasurableSet {k : ℕ | t < Real.log (k : ℝ)} := MeasurableSet.of_discrete
    have h1 := Measure.map_apply (hZ_meas 1) hmeas_set (μ := P)
    rw [hZ_map 1] at h1
    exact congrArg ENNReal.toReal h1.symm
  have hcZ1 : Tendsto (fun t : ℝ ↦ t * logTailProb P (Z 1) t) atTop (𝓝 c) := by
    simpa only [hZ1_tail] using hμZ
  have hcomp := tendsto_compoundSum_logTail_of_tendsto hp0.le hp1 hG'_meas hG'_law
    hZ_meas hZ_indep hZ_pos hident hindep hcZ1
  refine ⟨hP_prob, hcZ1, hcomp, ?_⟩
  intro hc_pos hp_ne hEq
  have hmean_ne : p / (1 - p) ≠ 1 := fun h ↦ hp_ne ((geom_mean_eq_one_iff hp1).mp h)
  have hmean_eq : p / (1 - p) = 1 := by
    calc
      p / (1 - p) = ((p / (1 - p)) * c) / c := (mul_div_cancel_right₀ _ hc_pos.ne').symm
      _ = c / c := by rw [hEq]
      _ = 1 := div_self hc_pos.ne'
  exact hmean_ne hmean_eq

/-- Scaling separation for Section 5 (`main.tex:612-615`): for any `p ∈ (0, 1)` with `p ≠ 1 / 2`
and any positive critical tail constant `c > 0`, the compound tail constant `c' = (p / (1 - p)) * c`
differs from `c`, and there exists an environment drift `μ > 0` strictly between `c` and `c'`. -/
theorem exists_mu_separating_compound_scaling {p c : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp_ne : p ≠ 1 / 2) (hc : 0 < c) :
    (p / (1 - p)) * c ≠ c ∧
      ∃ μ > 0,
        (c < μ ∧ μ < (p / (1 - p)) * c) ∨
          ((p / (1 - p)) * c < μ ∧ μ < c) := by
  have hmean_pos : 0 < p / (1 - p) := div_pos hp0 (by linarith)
  have hmean_ne : p / (1 - p) ≠ 1 :=
    fun h ↦ hp_ne ((geom_mean_eq_one_iff hp1).mp h)
  have hc'_ne : (p / (1 - p)) * c ≠ c := by
    intro h
    have : p / (1 - p) = 1 := by
      calc
        p / (1 - p) = ((p / (1 - p)) * c) / c := (mul_div_cancel_right₀ _ hc.ne').symm
        _ = c / c := by rw [h]
        _ = 1 := div_self hc.ne'
    exact hmean_ne this
  refine ⟨hc'_ne, (c + (p / (1 - p)) * c) / 2, by positivity, ?_⟩
  rcases lt_or_gt_of_ne hc'_ne with hlt | hgt
  · right
    constructor <;> linarith
  · left
    constructor <;> linarith

end Papers.arxiv_2211_14193
