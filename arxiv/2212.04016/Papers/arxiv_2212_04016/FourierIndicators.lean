module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Andrew Lanham, "Quantum-Inspired
   Approximations to Constraint Satisfaction Problems", arXiv:2212.04016,
   https://arxiv.org/abs/2212.04016. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fibers
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Papers.arxiv_2212_04016.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Fourier Analysis, Clause Indicators, and Bit Biases (`arXiv:2212.04016`, Section 2)

This module proves the Boolean Fourier analysis, clause complement indicator, oracle modularity,
bit-partition bias, and Hadamard-product theorems of Section 2 (and the orthogonality/convolution
identities used in Section 3) of S. Andrew Lanham, *Quantum-Inspired Approximations to Constraint
Satisfaction Problems* (`arXiv:2212.04016`).

## Main results

- `plancherel_sum`, `parseval_sum`: explicit `2⁻ⁿ`-normalized Plancherel and Parseval identities
  (`main.tex:76-78, 121`), via `Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul` and
  `Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq`.
- `clauseIndicator_eq_ite`, `fourierCoeff_clauseIndicator`, `card_fourierSupport_clauseIndicator`:
  exact complement-indicator behavior, Fourier spectrum, and `2^k`-sparsity of `k_m`
  (`main.tex:82-88`, Eq. `eq:inv_ind`).
- `oracleFn_eq_ite`, `sum_oracleFn_eq_card_solutionSet`, `oraclePMF_eq_uniformMass`,
  `modularity_of_sat`: exact satisfying-assignment indicator, uniform oracle distribution, and
  modularity (`main.tex:90-101`, Eq. `eq:modular`).
- `sum_clauseIndicator_mul_oracleFn`, `sum_clauseProd_mul_oracleFn`: orthogonality of first-order
  and higher-order clause indicators to `ω` (`main.tex:146, 162`).
- `bias1_eq_sum_singleBit`, `bias1_eq_pow_mul_fourierCoeff`, `fourierCoeff_condBit`,
  `card_fourierSupport_condBit_le`, `bias2Norm_eq_sum_fourierCoeff_sq`,
  `bias2Norm_eq_four_sum_fourierCoeff`, `bias2Eucl_eq_pow_mul_bias2Norm`: exact Fourier
  representations of `β_i` and `B_{2,i}`, conditioning update rule, and scale/mass properties
  (`main.tex:109-125, 225`, Eqs. `eq:bias1`, `eq:ell2bias`).
- `fourierCoeff_hadamardProd`, `card_fourierSupport_clauseProd_le`,
  `hadamard_fourierCoeff_ne_pointwise_mul`: exact XOR-convolution formula for Hadamard products,
  `2^{kv}` sparsity bound for `v`-fold clause products, and a concrete 3-SAT counterexample
  showing that `main.tex:162`'s informal notation `k̂_m(S) k̂_n(S)` differs from `(k_m ⊙ k_n)̂(S)`.
-/

public section

namespace Papers.arxiv_2212_04016

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

section Plancherel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Plancherel's theorem** (`main.tex:76-78`, Eq. (1)) in explicit `2⁻ⁿ`-normalized sum form,
instantiating `Cslib.BitString.expect_mul_eq_sum_fourierCoeff_mul`. -/
theorem plancherel_sum (f g : (ι → Bool) → ℝ) :
    (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ x : ι → Bool, f x * g x =
      ∑ S : Finset ι, fourierCoeff f S * fourierCoeff g S := by
  rw [← expect_mul_eq_sum_fourierCoeff_mul]
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

/-- **Parseval's theorem** (`main.tex:121`) in explicit `2⁻ⁿ`-normalized sum form, instantiating
`Cslib.BitString.expect_sq_eq_sum_fourierCoeff_sq`. -/
theorem parseval_sum (f : (ι → Bool) → ℝ) :
    (1 / (2 : ℝ) ^ Fintype.card ι) * ∑ x : ι → Bool, f x ^ 2 =
      ∑ S : Finset ι, fourierCoeff f S ^ 2 := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool]
  push_cast
  ring

end Plancherel

section ClauseIndicator

variable {ι : Type*} [DecidableEq ι]

private theorem factor_eq_zero_or_two {c : Clause ι} (hc : IsSimpleClause c)
    {i : ι} {b : Bool} (hl : (i, b) ∈ c) (s : ι → Bool) :
    1 - clauseSign c i * signVal (s i) = if truthOfSpin s i = b then 0 else 2 := by
  cases b
  · rw [clauseSign_of_mem_false hc hl]
    cases hs : s i <;> simp [signVal, truthOfSpin_apply, hs]; norm_num
  · rw [clauseSign_of_mem_true hl]
    cases hs : s i <;> simp [signVal, truthOfSpin_apply, hs]; norm_num

variable [Fintype ι]

/-- **Exact clause complement indicator** (`main.tex:82-86`, Eq. `eq:inv_ind`): for any proper
`k`-clause `c`, `clauseIndicator k c s` returns `0` when `c` is satisfied by `truthOfSpin s`
and `1` when `c` is falsified. -/
theorem clauseIndicator_eq_ite {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s = if c.eval (truthOfSpin s) then 0 else 1 := by
  rw [clauseIndicator_eq_prod_clauseVars]
  by_cases heval : c.eval (truthOfSpin s) = true
  · simp only [heval, ite_true]
    obtain ⟨⟨i, b⟩, hl, hsat⟩ := (Clause.eval_eq_true_iff _ _).mp heval
    have hi : i ∈ clauseVars c := mem_clauseVars_iff.mpr ⟨b, hl⟩
    have hzero : 1 - clauseSign c i * signVal (s i) = 0 := by
      rw [factor_eq_zero_or_two hc.isSimple hl s]
      simp [hsat]
    rw [Finset.prod_eq_zero hi hzero, mul_zero]
  · simp only [heval, ite_false, Bool.false_eq_true]
    have hprod : ∏ i ∈ clauseVars c, (1 - clauseSign c i * signVal (s i)) = (2 : ℝ) ^ k := by
      have hterm : ∀ i ∈ clauseVars c, 1 - clauseSign c i * signVal (s i) = 2 := by
        intro i hi
        obtain ⟨b, hl⟩ := mem_clauseVars_iff.mp hi
        have hnsat : truthOfSpin s i ≠ b := by
          intro hsat
          exact heval ((Clause.eval_eq_true_iff _ _).mpr ⟨(i, b), hl, hsat⟩)
        rw [factor_eq_zero_or_two hc.isSimple hl s]
        simp [hnsat]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_clauseVars_of_isProperKClause hc]
    rw [hprod]
    have h2 : ((2 : ℝ) ^ k) ≠ 0 := by positivity
    field_simp [h2]

/-- A proper `k`-clause indicator takes values in `{0, 1}` (`main.tex:102`). -/
theorem clauseIndicator_eq_zero_or_one {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s = 0 ∨ clauseIndicator k c s = 1 := by
  rw [clauseIndicator_eq_ite hc s]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A proper `k`-clause indicator is nonnegative. -/
theorem clauseIndicator_nonneg {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    0 ≤ clauseIndicator k c s := by
  rcases clauseIndicator_eq_zero_or_one hc s with h | h <;> linarith

/-- A proper `k`-clause indicator is at most `1`. -/
theorem clauseIndicator_le_one {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s ≤ 1 := by
  rcases clauseIndicator_eq_zero_or_one hc s with h | h <;> linarith

/-- `k_c(s) = 1` if and only if clause `c` is falsified by `truthOfSpin s`. -/
theorem clauseIndicator_eq_one_iff {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s = 1 ↔ c.eval (truthOfSpin s) = false := by
  rw [clauseIndicator_eq_ite hc s]
  cases h : c.eval (truthOfSpin s) <;> simp

/-- `k_c(s) = 0` if and only if clause `c` is satisfied by `truthOfSpin s`. -/
theorem clauseIndicator_eq_zero_iff {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s = 0 ↔ c.eval (truthOfSpin s) = true := by
  rw [clauseIndicator_eq_ite hc s]
  cases h : c.eval (truthOfSpin s) <;> simp

/-- Proper `k`-clause indicators are idempotent: `k_c(s) * k_c(s) = k_c(s)`. -/
theorem clauseIndicator_mul_self {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s * clauseIndicator k c s = clauseIndicator k c s := by
  rcases clauseIndicator_eq_zero_or_one hc s with h | h <;> simp [h]

/-- Complementary product identity `k_c(s) * (1 - k_c(s)) = 0`. -/
theorem clauseIndicator_mul_one_sub {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c)
    (s : ι → Bool) :
    clauseIndicator k c s * (1 - clauseIndicator k c s) = 0 := by
  rcases clauseIndicator_eq_zero_or_one hc s with h | h <;> simp [h]

/-- **Exact Fourier spectrum of a clause complement indicator** (`main.tex:85-87`):
`k̂_c(S) = 2⁻ᵏ ∏_{i ∈ S} (-c_i)` for `S ⊆ clauseVars c` and `0` otherwise. -/
theorem fourierCoeff_clauseIndicator (k : ℕ) (c : Clause ι) (S : Finset ι) :
    fourierCoeff (clauseIndicator k c) S =
      if S ⊆ clauseVars c then (1 / (2 : ℝ) ^ k) * ∏ i ∈ S, (-clauseSign c i) else 0 := by
  have hexp : clauseIndicator k c = fun s : ι → Bool ↦
      ∑ T : Finset ι,
        (if T ⊆ clauseVars c then (1 / (2 : ℝ) ^ k) * ∏ i ∈ T, (-clauseSign c i) else 0) *
          chi ℝ T s := by
    funext s
    rw [clauseIndicator_eq_prod_clauseVars]
    have hprod :
        ∏ i ∈ clauseVars c, (1 - clauseSign c i * signVal (s i)) =
          ∑ T ∈ (clauseVars c).powerset, (∏ i ∈ T, (-clauseSign c i)) * chi ℝ T s := by
      have hrew :
          ∏ i ∈ clauseVars c, (1 - clauseSign c i * signVal (s i)) =
            ∏ i ∈ clauseVars c, (1 + (-clauseSign c i) * signVal (s i)) :=
        Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hrew, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_mul_distrib, chi_eq_prod_signVal]
    rw [hprod, Finset.mul_sum]
    have hrhs :
        ∑ T : Finset ι,
          (if T ⊆ clauseVars c then (1 / (2 : ℝ) ^ k) * ∏ i ∈ T, (-clauseSign c i) else 0) *
            chi ℝ T s =
        ∑ T ∈ (clauseVars c).powerset,
          ((1 / (2 : ℝ) ^ k) * ∏ i ∈ T, (-clauseSign c i)) * chi ℝ T s := by
      have hite :
          ∑ T : Finset ι,
            (if T ⊆ clauseVars c then (1 / (2 : ℝ) ^ k) * ∏ i ∈ T, (-clauseSign c i) else 0) *
              chi ℝ T s =
          ∑ T : Finset ι,
            if T ⊆ clauseVars c then
              ((1 / (2 : ℝ) ^ k) * ∏ i ∈ T, (-clauseSign c i)) * chi ℝ T s
            else 0 := by
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        split_ifs <;> simp
      rw [hite, ← Finset.sum_filter]
      have hfilt :
          Finset.univ.filter (fun T : Finset ι ↦ T ⊆ clauseVars c) = (clauseVars c).powerset := by
        ext T
        simp [Finset.mem_powerset]
      rw [hfilt]
    rw [hrhs]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- The Fourier support of `clauseIndicator k c` is precisely the powerset of `clauseVars c`. -/
theorem fourierSupport_clauseIndicator (k : ℕ) (c : Clause ι) :
    fourierSupport (clauseIndicator k c) = (clauseVars c).powerset := by
  ext S
  rw [mem_fourierSupport_iff, fourierCoeff_clauseIndicator, Finset.mem_powerset]
  by_cases hS : S ⊆ clauseVars c
  · simp only [hS, ite_true, iff_true]
    refine mul_ne_zero (by positivity) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦
      neg_ne_zero.mpr (clauseSign_ne_zero_of_mem (hS hi))
  · simp [hS]

/-- **Exact `2^k`-sparsity of a proper `k`-CNF clause indicator** (`main.tex:87`):
the multilinear Fourier expansion of `k_c` has exactly `2^k` nonzero terms. -/
theorem card_fourierSupport_clauseIndicator {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c) :
    (fourierSupport (clauseIndicator k c)).card = 2 ^ k := by
  rw [fourierSupport_clauseIndicator, Finset.card_powerset,
    card_clauseVars_of_isProperKClause hc]

/-- Constant Fourier coefficient `k̂_c(∅) = 2⁻ᵏ`. -/
theorem fourierCoeff_clauseIndicator_empty (k : ℕ) (c : Clause ι) :
    fourierCoeff (clauseIndicator k c) ∅ = 1 / (2 : ℝ) ^ k := by
  rw [fourierCoeff_clauseIndicator]
  simp

/-- Degree-1 Fourier coefficient `k̂_c({i}) = -c_i / 2^k`. -/
theorem fourierCoeff_clauseIndicator_singleton (k : ℕ) (c : Clause ι) (i : ι) :
    fourierCoeff (clauseIndicator k c) {i} = -clauseSign c i / (2 : ℝ) ^ k := by
  rw [fourierCoeff_clauseIndicator]
  by_cases hi : i ∈ clauseVars c
  · have hsub : ({i} : Finset ι) ⊆ clauseVars c := Finset.singleton_subset_iff.mpr hi
    simp only [hsub, ite_true, Finset.prod_singleton]
    ring
  · have hnsub : ¬ ({i} : Finset ι) ⊆ clauseVars c := by
      simpa [Finset.singleton_subset_iff] using hi
    simp only [hnsub, ite_false]
    rw [clauseSign_of_notMem_clauseVars hi]
    ring

/-- Sum of squared Fourier coefficients of a proper `k`-clause indicator equals `2⁻ᵏ`. -/
theorem sum_fourierCoeff_clauseIndicator_sq {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c) :
    ∑ S : Finset ι, fourierCoeff (clauseIndicator k c) S ^ 2 = 1 / (2 : ℝ) ^ k := by
  rw [← expect_sq_eq_sum_fourierCoeff_sq]
  have hsq : ∀ s : ι → Bool, clauseIndicator k c s ^ 2 = clauseIndicator k c s := fun s ↦ by
    rw [sq, clauseIndicator_mul_self hc s]
  simp_rw [hsq]
  rw [← fourierCoeff_empty, fourierCoeff_clauseIndicator_empty]

end ClauseIndicator

section OracleAndModularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Exact oracle indicator characterization** (`main.tex:90-94`, Eq. (3)): for a proper
`k`-CNF formula `φ`, `oracleFn k φ s` is `1` if `truthOfSpin s` satisfies `φ` and `0`
otherwise. -/
theorem oracleFn_eq_ite {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    oracleFn k φ s = if φ.eval (truthOfSpin s) then 1 else 0 := by
  rw [oracleFn_apply]
  by_cases hsat : φ.eval (truthOfSpin s) = true
  · simp only [hsat, ite_true]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    have hcm : (φ.get m).eval (truthOfSpin s) = true :=
      (CNF.eval_eq_true_iff _ _).mp hsat (φ.get m) (List.get_mem φ m)
    rw [(clauseIndicator_eq_zero_iff (hφ.get m) s).mpr hcm, sub_zero]
  · simp only [hsat, Bool.false_eq_true, ite_false]
    have hex : ∃ c ∈ φ, c.eval (truthOfSpin s) ≠ true := by
      by_contra hall
      push Not at hall
      exact hsat ((CNF.eval_eq_true_iff _ _).mpr hall)
    obtain ⟨c, hc_mem, hc_false⟩ := hex
    obtain ⟨m, rfl⟩ := List.mem_iff_get.mp hc_mem
    have hcf : (φ.get m).eval (truthOfSpin s) = false := Bool.eq_false_iff.mpr hc_false
    have h1 : 1 - clauseIndicator k (φ.get m) s = 0 := by
      rw [(clauseIndicator_eq_one_iff (hφ.get m) s).mpr hcf, sub_self]
    exact Finset.prod_eq_zero (Finset.mem_univ m) h1

/-- `ω(s) = 1` if and only if `truthOfSpin s` satisfies `φ`. -/
theorem oracleFn_eq_one_iff {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    oracleFn k φ s = 1 ↔ φ.eval (truthOfSpin s) = true := by
  rw [oracleFn_eq_ite hφ s]
  cases h : φ.eval (truthOfSpin s) <;> simp

/-- `ω(s) = 0` if and only if `truthOfSpin s` falsifies `φ`. -/
theorem oracleFn_eq_zero_iff {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    oracleFn k φ s = 0 ↔ φ.eval (truthOfSpin s) = false := by
  rw [oracleFn_eq_ite hφ s]
  cases h : φ.eval (truthOfSpin s) <;> simp

/-- The oracle function is nonnegative. -/
theorem oracleFn_nonneg {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    0 ≤ oracleFn k φ s := by
  rw [oracleFn_eq_ite hφ s]
  split_ifs <;> norm_num

/-- The oracle function is idempotent: `ω(s)² = ω(s)`. -/
theorem oracleFn_sq {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    oracleFn k φ s ^ 2 = oracleFn k φ s := by
  rw [oracleFn_eq_ite hφ s]
  split_ifs <;> norm_num

/-- Summing `ω` over the cube counts the satisfying assignments (`main.tex:94, 141`). -/
theorem sum_oracleFn_eq_card_solutionSet {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) :
    ∑ s : ι → Bool, oracleFn k φ s = ((solutionSet φ).card : ℝ) := by
  have hrew : ∀ s : ι → Bool, oracleFn k φ s = if s ∈ solutionSet φ then (1 : ℝ) else 0 := by
    intro s
    rw [oracleFn_eq_ite hφ s]
    by_cases hs : s ∈ solutionSet φ
    · simp [hs, mem_solutionSet_iff.mp hs]
    · have hns : ¬ φ.eval (truthOfSpin s) = true := fun h ↦ hs (mem_solutionSet_iff.mpr h)
      simp [hs, hns]
  simp_rw [hrew, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- `∑_s ω(s) > 0` if and only if `φ` is satisfiable (`main.tex:141`). -/
theorem sum_oracleFn_pos_iff_satisfiable {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) :
    0 < ∑ s : ι → Bool, oracleFn k φ s ↔ φ.Satisfiable := by
  rw [sum_oracleFn_eq_card_solutionSet hφ, Nat.cast_pos, Finset.card_pos,
    solutionSet_nonempty_iff_satisfiable]

/-- The normalized oracle distribution `oraclePMF k φ` coincides identically with
`Cslib.BitString.uniformMass (solutionSet φ)` (`main.tex:94`). -/
theorem oraclePMF_eq_uniformMass {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    oraclePMF k φ s = uniformMass (solutionSet φ) s := by
  rw [oraclePMF_apply, oracleFn_eq_ite hφ s, sum_oracleFn_eq_card_solutionSet hφ, uniformMass]
  by_cases hs : s ∈ solutionSet φ
  · simp [hs, mem_solutionSet_iff.mp hs]
  · have hns : ¬ φ.eval (truthOfSpin s) = true := fun h ↦ hs (mem_solutionSet_iff.mpr h)
    simp [hs, hns]

/-- `oraclePMF` is nonnegative everywhere. -/
theorem oraclePMF_nonneg {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ) (s : ι → Bool) :
    0 ≤ oraclePMF k φ s := by
  rw [oraclePMF_eq_uniformMass hφ s]
  exact uniformMass_nonneg (solutionSet φ) s

/-- When `φ` is satisfiable, `oraclePMF k φ` sums to `1` (`main.tex:94`). -/
theorem sum_oraclePMF_eq_one {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    (hsat : φ.Satisfiable) :
    ∑ s : ι → Bool, oraclePMF k φ s = 1 := by
  simp_rw [oraclePMF_eq_uniformMass hφ]
  exact sum_uniformMass (solutionSet_nonempty_iff_satisfiable.mpr hsat)

/-- **Modularity property** (`main.tex:98-101`, Eq. `eq:modular`): for any satisfying
configuration `s` (`ω(s) = 1`) and any subset `S` of clause indices,
`∏_{ℓ ∈ S} (1 - k_ℓ(s)) = 1`. -/
theorem modularity_of_sat {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    {s : ι → Bool} (hs : oracleFn k φ s = 1) (S : Finset (Fin φ.length)) :
    ∏ m ∈ S, (1 - clauseIndicator k (φ.get m) s) = 1 := by
  have hsat : φ.eval (truthOfSpin s) = true := (oracleFn_eq_one_iff hφ s).mp hs
  refine Finset.prod_eq_one fun m _ ↦ ?_
  have hcm : (φ.get m).eval (truthOfSpin s) = true :=
    (CNF.eval_eq_true_iff _ _).mp hsat (φ.get m) (List.get_mem φ m)
  rw [(clauseIndicator_eq_zero_iff (hφ.get m) s).mpr hcm, sub_zero]

/-- Pointwise orthogonality: `k_m(s) * ω(s) = 0` for every clause `m` and configuration `s`. -/
theorem clauseIndicator_mul_oracleFn_eq_zero {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    (m : Fin φ.length) (s : ι → Bool) :
    clauseIndicator k (φ.get m) s * oracleFn k φ s = 0 := by
  rw [oracleFn_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
  rw [← mul_assoc, clauseIndicator_mul_one_sub (hφ.get m) s, zero_mul]

/-- **First-order clause-oracle orthogonality** (`main.tex:146`, Eq. (9)):
`⟨k_m, ω⟩ = ∑_s k_m(s) ω(s) = 0` for every clause `m`. -/
theorem sum_clauseIndicator_mul_oracleFn {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    (m : Fin φ.length) :
    ∑ s : ι → Bool, clauseIndicator k (φ.get m) s * oracleFn k φ s = 0 :=
  Finset.sum_eq_zero fun s _ ↦ clauseIndicator_mul_oracleFn_eq_zero hφ m s

/-- Pointwise higher-order orthogonality: for any nonempty clause subset `I`,
`(∏_{m ∈ I} k_m(s)) * ω(s) = 0` (`main.tex:162`). -/
theorem clauseProd_mul_oracleFn_eq_zero {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    {I : Finset (Fin φ.length)} (hI : I.Nonempty) (s : ι → Bool) :
    clauseProd k φ I s * oracleFn k φ s = 0 := by
  obtain ⟨m, hm⟩ := hI
  rw [clauseProd_apply, ← Finset.mul_prod_erase I _ hm]
  rw [mul_assoc, mul_left_comm, clauseIndicator_mul_oracleFn_eq_zero hφ m s, mul_zero]

/-- **Higher-order Hadamard product orthogonality** (`main.tex:162`):
`⟨∏_{m ∈ I} k_m, ω⟩ = 0` for every nonempty clause subset `I`. -/
theorem sum_clauseProd_mul_oracleFn {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    {I : Finset (Fin φ.length)} (hI : I.Nonempty) :
    ∑ s : ι → Bool, clauseProd k φ I s * oracleFn k φ s = 0 :=
  Finset.sum_eq_zero fun s _ ↦ clauseProd_mul_oracleFn_eq_zero hφ hI s

end OracleAndModularity

section BitBiases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper splitting a sum over `ι → Bool` into the `s i = false` (`s_i = +1`) and
`s i = true` (`s_i = -1`) slices. -/
theorem sum_eq_sum_filter_false_add_true (f : (ι → Bool) → ℝ) (i : ι) :
    ∑ s : ι → Bool, f s =
      (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s) +
        (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s) := by
  have hcomp : Finset.univ.filter (fun s : ι → Bool ↦ ¬ s i = false) =
      Finset.univ.filter (fun s : ι → Bool ↦ s i = true) := by
    ext s
    cases h : s i <;> simp [h]
  rw [← hcomp]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : ι → Bool ↦ s i = false) f).symm

/-- First-order bias equals the inner product `⟨e_i, f⟩ = ∑_s s_i f(s)` (`main.tex:114`). -/
theorem bias1_eq_sum_singleBit (f : (ι → Bool) → ℝ) (i : ι) :
    bias1 f i = ∑ s : ι → Bool, singleBitFn i s * f s := by
  rw [sum_eq_sum_filter_false_add_true (fun s ↦ singleBitFn i s * f s) i, bias1_apply]
  have hfalse :
      ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), singleBitFn i s * f s =
        ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsi : s i = false := (Finset.mem_filter.mp hs).2
    simp [singleBitFn_apply, hsi]
  have htrue :
      ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), singleBitFn i s * f s =
        -(∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsi : s i = true := (Finset.mem_filter.mp hs).2
    simp [singleBitFn_apply, hsi]
  rw [hfalse, htrue, sub_eq_add_neg]

/-- **First-order bias via degree-1 Fourier coefficient** (`main.tex:116`, Eq. (6)):
`β_i(f) = 2^n f̂({i})`. -/
theorem bias1_eq_pow_mul_fourierCoeff (f : (ι → Bool) → ℝ) (i : ι) :
    bias1 f i = (2 : ℝ) ^ Fintype.card ι * fourierCoeff f {i} := by
  rw [bias1_eq_sum_singleBit, fourierCoeff_eq_sum]
  have h2 : ((2 : ℝ) ^ Fintype.card ι) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ h2]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [singleBitFn_apply, chi_singleton, mul_comm]

/-- **Exact Fourier transform under bit conditioning** (`main.tex:225`):
conditioning `f` on `s_i = signVal b` zeroes all coefficients containing `i` and maps
`f̂(S)` (for `i ∉ S`) to `f̂(S) + signVal b * f̂(insert i S)`. -/
theorem fourierCoeff_condBit (f : (ι → Bool) → ℝ) (i : ι) (b : Bool) (S : Finset ι) :
    fourierCoeff (condBit f i b) S =
      if i ∈ S then 0 else fourierCoeff f S + signVal b * fourierCoeff f (insert i S) := by
  have hexp : condBit f i b = fun s : ι → Bool ↦
      ∑ T : Finset ι,
        (if i ∈ T then 0 else fourierCoeff f T + signVal b * fourierCoeff f (insert i T)) *
          chi ℝ T s := by
    funext s
    rw [condBit_apply, ← sum_fourierCoeff_mul_chi f (Function.update s i b)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset ι ↦ i ∈ T)]
    have hnot :
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∉ T),
          fourierCoeff f T * chi ℝ T (Function.update s i b) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∉ T),
          fourierCoeff f T * chi ℝ T s := by
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [chi_update_of_notMem (Finset.mem_filter.mp hT).2]
    have hmem :
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∈ T),
          fourierCoeff f T * chi ℝ T (Function.update s i b) =
        ∑ U ∈ Finset.univ.filter (fun U : Finset ι ↦ i ∉ U),
          (signVal b * fourierCoeff f (insert i U)) * chi ℝ U s := by
      refine Finset.sum_nbij (fun T ↦ T.erase i) ?_ ?_ ?_ ?_
      · intro T _
        simp
      · intro T₁ hT₁ T₂ hT₂ heq
        dsimp only at heq
        have h1 : i ∈ T₁ := (Finset.mem_filter.mp hT₁).2
        have h2 : i ∈ T₂ := (Finset.mem_filter.mp hT₂).2
        rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
      · intro U hU
        have hUi : i ∉ U := (Finset.mem_filter.mp hU).2
        refine ⟨insert i U, ?_, Finset.erase_insert hUi⟩
        simp
      · intro T hT
        have hTi : i ∈ T := (Finset.mem_filter.mp hT).2
        rw [Finset.insert_erase hTi, chi_update_of_mem hTi, ← signVal_eq_neg_one_pow]
        ring
    rw [hnot, hmem, add_comm, ← Finset.sum_add_distrib]
    have hsimp :
        ∑ T : Finset ι,
          (if i ∈ T then 0 else fourierCoeff f T + signVal b * fourierCoeff f (insert i T)) *
            chi ℝ T s =
        ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∉ T),
          (fourierCoeff f T + signVal b * fourierCoeff f (insert i T)) * chi ℝ T s := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T : Finset ι ↦ i ∈ T)]
      have hz :
          ∑ T ∈ Finset.univ.filter (fun T : Finset ι ↦ i ∈ T),
            (if i ∈ T then 0 else fourierCoeff f T + signVal b * fourierCoeff f (insert i T)) *
              chi ℝ T s = 0 := by
        refine Finset.sum_eq_zero fun T hT ↦ ?_
        simp [(Finset.mem_filter.mp hT).2]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      simp [(Finset.mem_filter.mp hT).2]
    rw [hsimp]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    ring
  rw [hexp, fourierCoeff_sum_mul_chi]

/-- Conditioning on a bit never increases Fourier sparsity (`main.tex:125, 225`). -/
theorem card_fourierSupport_condBit_le (f : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    (fourierSupport (condBit f i b)).card ≤ (fourierSupport f).card := by
  classical
  let g : Finset ι → Finset ι := fun S ↦ if fourierCoeff f S ≠ 0 then S else insert i S
  refine Finset.card_le_card_of_injOn g ?_ ?_
  · intro S hS
    have hnz : fourierCoeff (condBit f i b) S ≠ 0 := mem_fourierSupport_iff.mp hS
    rw [fourierCoeff_condBit] at hnz
    have hi : i ∉ S := by
      intro him
      simp [him] at hnz
    simp only [hi, ite_false] at hnz
    rw [Finset.mem_coe, mem_fourierSupport_iff]
    dsimp only [g]
    split_ifs with h0
    · exact h0
    · push Not at h0
      intro h1
      rw [h0, h1, mul_zero, add_zero] at hnz
      exact hnz rfl
  · intro S₁ hS₁ S₂ hS₂ heq
    have hi1 : i ∉ S₁ := by
      have hnz := mem_fourierSupport_iff.mp (Finset.mem_coe.mp hS₁)
      rw [fourierCoeff_condBit] at hnz
      intro him
      simp [him] at hnz
    have hi2 : i ∉ S₂ := by
      have hnz := mem_fourierSupport_iff.mp (Finset.mem_coe.mp hS₂)
      rw [fourierCoeff_condBit] at hnz
      intro him
      simp [him] at hnz
    have herase : ∀ S : Finset ι, i ∉ S → (g S).erase i = S := by
      intro S hSi
      dsimp only [g]
      split_ifs
      · exact Finset.erase_eq_of_notMem hSi
      · exact Finset.erase_insert hSi
    rw [← herase S₁ hi1, ← herase S₂ hi2, heq]

/-- Summing `condBit f i b` over the full cube doubles the sum over the `s i = b` slice. -/
theorem sum_condBit_eq_two_mul_sum_filter (f : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    ∑ s : ι → Bool, condBit f i b s =
      2 * ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : ι → Bool ↦ s i = b)]
  have hsame :
      ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), condBit f i b s =
        ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsi : s i = b := (Finset.mem_filter.mp hs).2
    rw [condBit_apply, ← hsi, Function.update_eq_self]
  have hother :
      ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ ¬ s i = b), condBit f i b s =
        ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s := by
    refine Finset.sum_nbij (fun s ↦ Function.update s i b) ?_ ?_ ?_ ?_
    · intro s _
      simp
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : s₁ i = !b := by
        have hne : s₁ i ≠ b := (Finset.mem_filter.mp hs₁).2
        cases hb : b <;> cases h : s₁ i <;> simp_all
      have h2 : s₂ i = !b := by
        have hne : s₂ i ≠ b := (Finset.mem_filter.mp hs₂).2
        cases hb : b <;> cases h : s₂ i <;> simp_all
      funext j
      by_cases hj : j = i
      · subst hj
        rw [h1, h2]
      · have := congrFun heq j
        simpa [hj] using this
    · intro t ht
      have hti : t i = b := (Finset.mem_filter.mp ht).2
      refine ⟨Function.update t i (!b), ?_, ?_⟩
      · simp
      · dsimp only
        rw [Function.update_idem, ← hti, Function.update_eq_self]
    · intro s _
      rw [condBit_apply]
  rw [hsame, hother, two_mul]

/-- **Parseval formula for the `L²` partition bias `B_{2,i}`**
(`main.tex:121-125`, Eq. `eq:ell2bias`):
`B_{2,i}(f) = ∑_S f̂(S | s_i = 1)² - ∑_S f̂(S | s_i = -1)²`. -/
theorem bias2Norm_eq_sum_fourierCoeff_sq (f : (ι → Bool) → ℝ) (i : ι) :
    bias2Norm f i =
      (∑ S : Finset ι, fourierCoeff (condBit f i false) S ^ 2) -
        (∑ S : Finset ι, fourierCoeff (condBit f i true) S ^ 2) := by
  rw [bias2Norm_apply, expect_sq_eq_sum_fourierCoeff_sq, expect_sq_eq_sum_fourierCoeff_sq]

/-- Explicit cross-term Fourier formula for `B_{2,i}`:
`B_{2,i}(f) = 4 ∑_{S : i ∉ S} f̂(S) f̂(insert i S)`. -/
theorem bias2Norm_eq_four_sum_fourierCoeff (f : (ι → Bool) → ℝ) (i : ι) :
    bias2Norm f i =
      4 * ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∉ S),
        fourierCoeff f S * fourierCoeff f (insert i S) := by
  rw [bias2Norm_eq_sum_fourierCoeff_sq, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ i ∈ S)]
  have hmem :
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
        (fourierCoeff (condBit f i false) S ^ 2 - fourierCoeff (condBit f i true) S ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have hi : i ∈ S := (Finset.mem_filter.mp hS).2
    simp [fourierCoeff_condBit, hi]
  rw [hmem, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hi : i ∉ S := (Finset.mem_filter.mp hS).2
  simp only [fourierCoeff_condBit, hi, ite_false, signVal_false, signVal_true]
  ring

/-- Normalization bridge between Euclidean and `L²`-normalized partition biases:
`bias2Eucl f i = 2^(|ι| - 1) * bias2Norm f i`. -/
theorem bias2Eucl_eq_pow_mul_bias2Norm (f : (ι → Bool) → ℝ) (i : ι) :
    bias2Eucl f i = (2 : ℝ) ^ (Fintype.card ι - 1) * bias2Norm f i := by
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hpow : (2 : ℝ) ^ Fintype.card ι = 2 * (2 : ℝ) ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  have hslice : ∀ b : Bool,
      𝔼 s : ι → Bool, condBit f i b s ^ 2 =
        (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s ^ 2) /
          (2 : ℝ) ^ (Fintype.card ι - 1) := by
    intro b
    rw [expect_eq_sum_div_card, card_univ, Fintype.card_fun, Fintype.card_bool]
    have hsq : (fun s : ι → Bool ↦ condBit f i b s ^ 2) = condBit (fun s ↦ f s ^ 2) i b := by
      funext s
      simp [condBit_apply]
    rw [hsq, sum_condBit_eq_two_mul_sum_filter]
    push_cast
    rw [hpow]
    have h2 : (2 : ℝ) ≠ 0 := by norm_num
    have hp : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
    field_simp [h2, hp]
  rw [bias2Norm_apply, hslice false, hslice true, bias2Eucl_apply]
  have hp : (2 : ℝ) ^ (Fintype.card ι - 1) ≠ 0 := by positivity
  field_simp [hp]

/-- `bias1` is positively homogeneous of degree `1` (`main.tex:141`). -/
theorem isPosHomogeneousBias_bias1 : IsPosHomogeneousBias (ι := ι) 1 bias1 := by
  rw [isPosHomogeneousBias_iff]
  intro c _ f i
  simp only [bias1_apply, pow_one, ← Finset.mul_sum, mul_sub]

/-- `bias2Norm` is positively homogeneous of degree `2` (`main.tex:141`). -/
theorem isPosHomogeneousBias_bias2Norm : IsPosHomogeneousBias (ι := ι) 2 bias2Norm := by
  rw [isPosHomogeneousBias_iff]
  intro c _ f i
  rw [bias2Norm_apply, bias2Norm_apply]
  have hrew : ∀ b : Bool,
      (𝔼 s : ι → Bool, condBit (fun x ↦ c * f x) i b s ^ 2) =
        c ^ 2 * 𝔼 s : ι → Bool, condBit f i b s ^ 2 := by
    intro b
    have hsq : (fun s : ι → Bool ↦ condBit (fun x ↦ c * f x) i b s ^ 2) =
        fun s ↦ c ^ 2 * condBit f i b s ^ 2 := by
      funext s
      simp [condBit_apply, mul_pow]
    rw [hsq, ← mul_expect]
  rw [hrew false, hrew true, mul_sub]

/-- `bias2Eucl` is positively homogeneous of degree `2` (`main.tex:141`). -/
theorem isPosHomogeneousBias_bias2Eucl : IsPosHomogeneousBias (ι := ι) 2 bias2Eucl := by
  rw [isPosHomogeneousBias_iff]
  intro c _ f i
  simp only [bias2Eucl_apply, mul_pow, ← Finset.mul_sum, mul_sub]

/-- `bias1` is mass-consistent on nonnegative functions. -/
theorem isMassConsistentBias_bias1 : IsMassConsistentBias (ι := ι) bias1 := by
  rw [isMassConsistentBias_iff]
  intro f hf hpos i
  have hsplit := sum_eq_sum_filter_false_add_true f i
  have h0f : 0 ≤ ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s :=
    Finset.sum_nonneg fun s _ ↦ hf s
  have h0t : 0 ≤ ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s :=
    Finset.sum_nonneg fun s _ ↦ hf s
  rw [bias1_apply]
  constructor <;> intro hb <;> linarith

private theorem sum_filter_pos_of_sum_sq_pos {f : (ι → Bool) → ℝ} (hf : ∀ s, 0 ≤ f s)
    {i : ι} {b : Bool}
    (hsq : 0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s ^ 2) :
    0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s := by
  by_contra hle
  push Not at hle
  have hzero : ∀ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s = 0 :=
    fun s hs ↦ le_antisymm (by
      have hsum_le : ∑ t ∈ Finset.univ.filter (fun t : ι → Bool ↦ t i = b), f t = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun t _ ↦ hf t)
      exact le_of_eq ((Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hf t).mp hsum_le s hs)) (hf s)
  have hsq0 : ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = b), f s ^ 2 = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by rw [hzero s hs]; ring
  linarith

/-- `bias2Eucl` is mass-consistent on nonnegative functions. -/
theorem isMassConsistentBias_bias2Eucl : IsMassConsistentBias (ι := ι) bias2Eucl := by
  rw [isMassConsistentBias_iff]
  intro f hf hpos i
  have hsq_pos : 0 < ∑ s : ι → Bool, f s ^ 2 := by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have h0 : 0 < f s₀ ^ 2 := sq_pos_of_ne_zero hs₀
    exact lt_of_lt_of_le h0
      (Finset.single_le_sum (f := fun s ↦ f s ^ 2) (fun s _ ↦ sq_nonneg (f s))
        (Finset.mem_univ s₀))
  have hsplit := sum_eq_sum_filter_false_add_true (fun s ↦ f s ^ 2) i
  have h0f : 0 ≤ ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ sq_nonneg (f s)
  have h0t : 0 ≤ ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ sq_nonneg (f s)
  rw [bias2Eucl_apply]
  constructor
  · intro hb
    exact sum_filter_pos_of_sum_sq_pos hf (by linarith)
  · intro hb
    exact sum_filter_pos_of_sum_sq_pos hf (by linarith)

/-- `bias2Norm` is mass-consistent on nonnegative functions. -/
theorem isMassConsistentBias_bias2Norm : IsMassConsistentBias (ι := ι) bias2Norm := by
  rw [isMassConsistentBias_iff]
  intro f hf hpos i
  have hscale : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card ι - 1) := by positivity
  have hbridge := bias2Eucl_eq_pow_mul_bias2Norm f i
  have heucl := (isMassConsistentBias_iff.mp isMassConsistentBias_bias2Eucl) f hf hpos i
  constructor
  · intro hb
    exact heucl.1 (by rw [hbridge]; exact mul_pos hscale hb)
  · intro hb
    exact heucl.2 (by rw [hbridge]; exact mul_nonpos_of_nonneg_of_nonpos hscale.le hb)

end BitBiases

section HadamardConvolution

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fourier expansion of a pointwise (Hadamard) product via XOR-convolution**
(exact repair of the informal notation `k̂_m(S) k̂_n(S)` at `main.tex:162`):
`(f ⊙ g)̂(S) = ∑_T f̂(T) ĝ(S ∆ T)`. -/
theorem fourierCoeff_hadamardProd (f g : (ι → Bool) → ℝ) (S : Finset ι) :
    fourierCoeff (hadamardProd f g) S =
      ∑ T : Finset ι, fourierCoeff f T * fourierCoeff g (symmDiff S T) := by
  have hrew : hadamardProd f g = fun x : ι → Bool ↦
      ∑ T : Finset ι, fourierCoeff f T * (chi ℝ T x * g x) := by
    funext x
    rw [hadamardProd_apply, ← sum_fourierCoeff_mul_chi f x, Finset.sum_mul]
    exact Finset.sum_congr rfl fun T _ ↦ mul_assoc _ _ _
  rw [hrew, fourierCoeff_sum_mul]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [fourierCoeff_chi_mul, symmDiff_comm]

/-- The Fourier support of `f ⊙ g` is contained in the symmetric-difference image of
`fourierSupport f × fourierSupport g`. -/
theorem fourierSupport_hadamardProd_subset (f g : (ι → Bool) → ℝ) :
    fourierSupport (hadamardProd f g) ⊆
      Finset.image₂ symmDiff (fourierSupport f) (fourierSupport g) := by
  intro S hS
  have hnz : fourierCoeff (hadamardProd f g) S ≠ 0 := mem_fourierSupport_iff.mp hS
  rw [fourierCoeff_hadamardProd] at hnz
  obtain ⟨T, _, hT⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hfT : T ∈ fourierSupport f := mem_fourierSupport_iff.mpr (left_ne_zero_of_mul hT)
  have hgU : symmDiff S T ∈ fourierSupport g :=
    mem_fourierSupport_iff.mpr (right_ne_zero_of_mul hT)
  refine Finset.mem_image₂.mpr ⟨T, hfT, symmDiff S T, hgU, ?_⟩
  rw [symmDiff_comm, symmDiff_symmDiff_cancel_right]

/-- Sparsity submultiplicativity under Hadamard products:
`|supp((f ⊙ g)̂)| ≤ |supp(f̂)| * |supp(ĝ)|`. -/
theorem card_fourierSupport_hadamardProd_le (f g : (ι → Bool) → ℝ) :
    (fourierSupport (hadamardProd f g)).card ≤
      (fourierSupport f).card * (fourierSupport g).card :=
  (Finset.card_le_card (fourierSupport_hadamardProd_subset f g)).trans
    (Finset.card_image₂_le symmDiff (fourierSupport f) (fourierSupport g))

/-- **Higher-order sparsity bound** (`main.tex:162`): the Hadamard product of `v = |I|`
proper `k`-CNF clause indicators has Fourier sparsity at most `2^(k * v)`. -/
theorem card_fourierSupport_clauseProd_le {k : ℕ} {φ : CNF ι} (hφ : IsProperKCNF k φ)
    (I : Finset (Fin φ.length)) :
    (fourierSupport (clauseProd k φ I)).card ≤ 2 ^ (k * I.card) := by
  induction I using Finset.induction_on with
  | empty =>
    have hone : fourierSupport (clauseProd k φ ∅) ⊆ {∅} := by
      intro S hS
      have hnz := mem_fourierSupport_iff.mp hS
      have hconst : clauseProd k φ ∅ = fun _ ↦ (1 : ℝ) := funext (clauseProd_empty k φ)
      rw [hconst, fourierCoeff_const] at hnz
      by_contra hne
      simp only [Finset.mem_singleton] at hne
      simp [hne] at hnz
    calc
      (fourierSupport (clauseProd k φ ∅)).card ≤ ({∅} : Finset (Finset ι)).card :=
        Finset.card_le_card hone
      _ = 1 := Finset.card_singleton ∅
      _ = 2 ^ (k * (∅ : Finset (Fin φ.length)).card) := by simp
  | @insert m J hm ih =>
    have hsplit : clauseProd k φ (insert m J) =
        hadamardProd (clauseIndicator k (φ.get m)) (clauseProd k φ J) := by
      funext s
      rw [clauseProd_apply, Finset.prod_insert hm, hadamardProd_apply, clauseProd_apply]
    rw [hsplit, Finset.card_insert_of_notMem hm, Nat.mul_add, Nat.mul_one, pow_add,
      mul_comm (2 ^ _)]
    calc
      (fourierSupport (hadamardProd (clauseIndicator k (φ.get m)) (clauseProd k φ J))).card
        ≤ (fourierSupport (clauseIndicator k (φ.get m))).card *
            (fourierSupport (clauseProd k φ J)).card :=
          card_fourierSupport_hadamardProd_le _ _
      _ = 2 ^ k * (fourierSupport (clauseProd k φ J)).card := by
          rw [card_fourierSupport_clauseIndicator (hφ.get m)]
      _ ≤ 2 ^ k * 2 ^ (k * J.card) := Nat.mul_le_mul_left _ ih

/-- Self-Hadamard product of a proper `k`-clause indicator equals itself: `k_c ⊙ k_c = k_c`. -/
theorem clauseIndicator_hadamard_self {k : ℕ} {c : Clause ι} (hc : IsProperKClause k c) :
    hadamardProd (clauseIndicator k c) (clauseIndicator k c) = clauseIndicator k c := by
  funext s
  rw [hadamardProd_apply]
  exact clauseIndicator_mul_self hc s

/-- If two clauses assign opposite signs to some shared variable, their Hadamard product
vanishes identically (`k_{c₁} ⊙ k_{c₂} = 0`). -/
theorem clauseIndicator_hadamard_eq_zero_of_conflict {k : ℕ} {c₁ c₂ : Clause ι}
    (hconf : ∃ i : ι, clauseSign c₁ i * clauseSign c₂ i = -1) :
    hadamardProd (clauseIndicator k c₁) (clauseIndicator k c₂) = 0 := by
  obtain ⟨i, hi⟩ := hconf
  funext s
  rw [hadamardProd_apply, Pi.zero_apply]
  have hci1 : i ∈ clauseVars c₁ := clauseSign_ne_zero_iff.mp fun h0 ↦ by
    rw [h0, zero_mul] at hi
    norm_num at hi
  have hci2 : i ∈ clauseVars c₂ := clauseSign_ne_zero_iff.mp fun h0 ↦ by
    rw [h0, mul_zero] at hi
    norm_num at hi
  have hpair :
      (1 - clauseSign c₁ i * signVal (s i)) * (1 - clauseSign c₂ i * signVal (s i)) = 0 := by
    have hsum : clauseSign c₁ i + clauseSign c₂ i = 0 := by
      rcases clauseSign_eq_one_or_neg_one_of_mem hci1 with h1 | h1 <;>
        rcases clauseSign_eq_one_or_neg_one_of_mem hci2 with h2 | h2
      · rw [h1, h2] at hi; norm_num at hi
      · rw [h1, h2]; norm_num
      · rw [h1, h2]; norm_num
      · rw [h1, h2] at hi; norm_num at hi
    have hsq : signVal (s i) * signVal (s i) = 1 := signVal_mul_self (s i)
    have hexpand :
        (1 - clauseSign c₁ i * signVal (s i)) * (1 - clauseSign c₂ i * signVal (s i)) =
          1 - (clauseSign c₁ i + clauseSign c₂ i) * signVal (s i) +
            (clauseSign c₁ i * clauseSign c₂ i) * (signVal (s i) * signVal (s i)) := by
      ring
    rw [hexpand, hsum, hi, hsq]
    norm_num
  have hzero : 1 - clauseSign c₁ i * signVal (s i) = 0 ∨
      1 - clauseSign c₂ i * signVal (s i) = 0 := mul_eq_zero.mp hpair
  rcases hzero with h1 | h2
  · rw [clauseIndicator_eq_prod_clauseVars, Finset.prod_eq_zero hci1 h1, mul_zero, zero_mul]
  · rw [clauseIndicator_eq_prod_clauseVars k c₂, Finset.prod_eq_zero hci2 h2,
      mul_zero, mul_zero]

private theorem subset_iff_mem_four_sets (T : Finset (Fin 4)) :
    (T ⊆ ({0, 1, 2} : Finset (Fin 4)) ∧ symmDiff ({0, 3} : Finset (Fin 4)) T ⊆ {1, 2, 3}) ↔
      T ∈ ({({0} : Finset (Fin 4)), {0, 1}, {0, 2}, {0, 1, 2}} : Finset (Finset (Fin 4))) := by
  constructor
  · rintro ⟨h0, h1⟩
    have h3 : (3 : Fin 4) ∉ T := fun h ↦ by
      have := h0 h
      revert this
      decide
    have h0mem : (0 : Fin 4) ∈ T := by
      by_contra h0n
      have h0in : (0 : Fin 4) ∈ symmDiff ({0, 3} : Finset (Fin 4)) T := by
        rw [Finset.mem_symmDiff]
        exact Or.inl ⟨by decide, h0n⟩
      have := h1 h0in
      revert this
      decide
    by_cases h1m : (1 : Fin 4) ∈ T <;> by_cases h2m : (2 : Fin 4) ∈ T
    · have hTeq : T = {0, 1, 2} := by
        ext x
        fin_cases x <;> simp [h0mem, h1m, h2m, h3]
      simp [hTeq]
    · have hTeq : T = {0, 1} := by
        ext x
        fin_cases x <;> simp [h0mem, h1m, h2m, h3]
      simp [hTeq]
    · have hTeq : T = {0, 2} := by
        ext x
        fin_cases x <;> simp [h0mem, h1m, h2m, h3]
      simp [hTeq]
    · have hTeq : T = {0} := by
        ext x
        fin_cases x <;> simp [h0mem, h1m, h2m, h3]
      simp [hTeq]
  · intro hmem
    rcases Finset.mem_insert.mp hmem with rfl | hmem1
    · exact ⟨by decide, by decide⟩
    · rcases Finset.mem_insert.mp hmem1 with rfl | hmem2
      · exact ⟨by decide, by decide⟩
      · rcases Finset.mem_insert.mp hmem2 with rfl | hmem3
        · exact ⟨by decide, by decide⟩
        · rw [Finset.mem_singleton.mp hmem3]
          exact ⟨by decide, by decide⟩

/-- **Counterexample to the pointwise Fourier product remark at `main.tex:162`**:
for two proper 3-CNF clauses `c₀ = (x₀ ∨ x₁ ∨ x₂)` and `c₁ = (x₁ ∨ x₂ ∨ x₃)` on `Fin 4`,
the Fourier coefficient of the Hadamard product `k_{c₀} ⊙ k_{c₁}` on `S = {0, 3}` is `1/16`,
whereas the pointwise product of Fourier coefficients `k̂_{c₀}({0, 3}) * k̂_{c₁}({0, 3})` is `0`. -/
theorem hadamard_fourierCoeff_ne_pointwise_mul :
    let c₀ : Clause (Fin 4) := [(0, true), (1, true), (2, true)]
    let c₁ : Clause (Fin 4) := [(1, true), (2, true), (3, true)]
    let S : Finset (Fin 4) := {0, 3}
    IsProperKClause 3 c₀ ∧ IsProperKClause 3 c₁ ∧
      fourierCoeff (hadamardProd (clauseIndicator 3 c₀) (clauseIndicator 3 c₁)) S = 1 / 16 ∧
      fourierCoeff (clauseIndicator 3 c₀) S * fourierCoeff (clauseIndicator 3 c₁) S = 0 ∧
      fourierCoeff (hadamardProd (clauseIndicator 3 c₀) (clauseIndicator 3 c₁)) S ≠
        fourierCoeff (clauseIndicator 3 c₀) S * fourierCoeff (clauseIndicator 3 c₁) S := by
  intro c₀ c₁ S
  have hc₀ : IsProperKClause 3 c₀ :=
    isProperKClause_iff.mpr ⟨isSimpleClause_iff.mpr (by decide), rfl⟩
  have hc₁ : IsProperKClause 3 c₁ :=
    isProperKClause_iff.mpr ⟨isSimpleClause_iff.mpr (by decide), rfl⟩
  have hvars0 : clauseVars c₀ = {0, 1, 2} := by
    ext x
    rw [mem_clauseVars_iff]
    fin_cases x <;> simp [c₀]
  have hvars1 : clauseVars c₁ = {1, 2, 3} := by
    ext x
    rw [mem_clauseVars_iff]
    fin_cases x <;> simp [c₁]
  have hS0 : ¬ S ⊆ clauseVars c₀ := by rw [hvars0]; decide
  have hpt : fourierCoeff (clauseIndicator 3 c₀) S * fourierCoeff (clauseIndicator 3 c₁) S = 0 := by
    rw [fourierCoeff_clauseIndicator]
    simp [hS0]
  have hconv :
      fourierCoeff (hadamardProd (clauseIndicator 3 c₀) (clauseIndicator 3 c₁)) S = 1 / 16 := by
    rw [fourierCoeff_hadamardProd]
    have hsign0 : ∀ i ∈ clauseVars c₀, clauseSign c₀ i = 1 := by
      intro i hi
      rw [hvars0] at hi
      fin_cases i
      · exact clauseSign_of_mem_true (by simp [c₀])
      · exact clauseSign_of_mem_true (by simp [c₀])
      · exact clauseSign_of_mem_true (by simp [c₀])
      · simp at hi
    have hsign1 : ∀ i ∈ clauseVars c₁, clauseSign c₁ i = 1 := by
      intro i hi
      rw [hvars1] at hi
      fin_cases i
      · simp at hi
      · exact clauseSign_of_mem_true (by simp [c₁])
      · exact clauseSign_of_mem_true (by simp [c₁])
      · exact clauseSign_of_mem_true (by simp [c₁])
    let W : Finset (Finset (Fin 4)) := {{0}, {0, 1}, {0, 2}, {0, 1, 2}}
    have hterms : ∀ T : Finset (Fin 4),
        fourierCoeff (clauseIndicator 3 c₀) T *
            fourierCoeff (clauseIndicator 3 c₁) (symmDiff S T) =
          if T ∈ W then (1 / 64 : ℝ) else 0 := by
      intro T
      rw [fourierCoeff_clauseIndicator, fourierCoeff_clauseIndicator]
      by_cases hboth : T ⊆ clauseVars c₀ ∧ symmDiff S T ⊆ clauseVars c₁
      · have hmem : T ∈ W := (subset_iff_mem_four_sets T).mp (by
          rwa [← hvars0, ← hvars1])
        simp only [hboth.1, hboth.2, hmem, ite_true]
        have hp0 : ∏ i ∈ T, (-clauseSign c₀ i) = (-1 : ℝ) ^ T.card := by
          rw [Finset.prod_congr rfl fun i hi ↦ by rw [hsign0 i (hboth.1 hi)], Finset.prod_const]
        have hp1 : ∏ i ∈ symmDiff S T, (-clauseSign c₁ i) = (-1 : ℝ) ^ (symmDiff S T).card := by
          rw [Finset.prod_congr rfl fun i hi ↦ by rw [hsign1 i (hboth.2 hi)], Finset.prod_const]
        rw [hp0, hp1]
        have heven : Even (T.card + (symmDiff S T).card) := by
          rcases Finset.mem_insert.mp hmem with rfl | h1
          · exact ⟨1, by decide⟩
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact ⟨2, by decide⟩
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact ⟨2, by decide⟩
              · rw [Finset.mem_singleton.mp h3]
                exact ⟨3, by decide⟩
        have hpow : (-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (symmDiff S T).card = 1 := by
          rw [← pow_add]
          exact heven.neg_one_pow
        calc
          (1 / (2 : ℝ) ^ 3 * (-1 : ℝ) ^ T.card) *
              (1 / (2 : ℝ) ^ 3 * (-1 : ℝ) ^ (symmDiff S T).card)
            = (1 / (2 : ℝ) ^ 3 * (1 / (2 : ℝ) ^ 3)) *
                ((-1 : ℝ) ^ T.card * (-1 : ℝ) ^ (symmDiff S T).card) := by ring
          _ = 1 / 64 := by rw [hpow]; norm_num
      · have hnmem : T ∉ W := fun hm ↦
          hboth (by simpa [hvars0, hvars1] using (subset_iff_mem_four_sets T).mpr hm)
        simp only [hnmem, ite_false]
        by_cases hT0 : T ⊆ clauseVars c₀
        · have hT1 : ¬ symmDiff S T ⊆ clauseVars c₁ := fun h ↦ hboth ⟨hT0, h⟩
          simp [hT0, hT1]
        · simp [hT0]
    simp_rw [hterms, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const]
    have hcard : W.card = 4 := by decide
    rw [hcard]
    norm_num
  refine ⟨hc₀, hc₁, hconv, hpt, ?_⟩
  rw [hconv, hpt]
  norm_num

end HadamardConvolution

end Papers.arxiv_2212_04016
