module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abel Jansma, "Higher-Order Interactions and
   Their Duals Reveal Synergy and Logical Dependence beyond Shannon-Information",
   arXiv:2205.04440 (v2), https://arxiv.org/abs/2205.04440, DOI:
   https://doi.org/10.3390/e25040648. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Polymatroid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2205_04440.DualLattices
public import Papers.arxiv_2205_04440.LogicGates
public import Papers.arxiv_2205_04440.MarkovBlankets
public import Papers.arxiv_2205_04440.MobiusEntropy
public import Papers.arxiv_2205_04440.ModelFreeInteractions

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Source Statement Discrepancies and Counterexamples (arXiv:2205.04440v2)

This module provides explicit compiling Lean 4 counterexamples on finite probability mass functions
and instantiations of the repaired identities for all five source statement discrepancies in
`infoPaper_for_arxiv.tex` (Abel Jansma, *"Higher-Order Interactions and Their Duals Reveal Synergy
and Logical Dependence beyond Shannon-Information"*, `arXiv:2205.04440v2`, *Entropy* 2023),
documented in `README.md#formalization-notes`.

## Main declarations

- **Erratum 1 (Entropy-from-MI Möbius inversion sign placement and three-variable expansion)**:
  - `Papers.«arxiv-2205.04440».errata1_two_var_counterexample`
  - `Papers.«arxiv-2205.04440».errata1_two_var_repaired`
  - `Papers.«arxiv-2205.04440».errata1ThreeVarPMF`,
    `Papers.«arxiv-2205.04440».errata1ThreeVarPMF_def`,
    `Papers.«arxiv-2205.04440».errata1ThreeVarPMF_apply_toReal`,
    `Papers.«arxiv-2205.04440».errata1ThreeVarPMF_pos`
  - `Papers.«arxiv-2205.04440».errata1_three_var_pos_counterexample`
  - `Papers.«arxiv-2205.04440».errata1_three_var_pos_repaired`
- **Erratum 2 (Marginal surprisal sum of logs vs. logarithm of marginal probability)**:
  - `Papers.«arxiv-2205.04440».paperMarginalLogSum`,
    `Papers.«arxiv-2205.04440».paperMarginalLogSum_def`,
    `Papers.«arxiv-2205.04440».paperMarginalLogSum_apply`
  - `Papers.«arxiv-2205.04440».paperPmiPair`,
    `Papers.«arxiv-2205.04440».paperPmiPair_def`,
    `Papers.«arxiv-2205.04440».paperPmiPair_apply`
  - `Papers.«arxiv-2205.04440».errata2_pmi_counterexample`
  - `Papers.«arxiv-2205.04440».errata2_pmi_repaired`
- **Erratum 3 (Dual outeraction domain and three-variable commutative diagram left column)**:
  - `Papers.«arxiv-2205.04440».errata3_commDiag_counterexample`
  - `Papers.«arxiv-2205.04440».errata3_commDiag_repaired`
- **Erratum 4 (Missing minus sign on output marginal entropy $H(C)$ in Table 2)**:
  - `Papers.«arxiv-2205.04440».errata4_table2_counterexample`
- **Erratum 5 (Strict positivity and conditioning denominator in Markov-blanket symmetry)**:
  - `Papers.«arxiv-2205.04440».IsInclusionMinimalMarkovBlanket`,
    `Papers.«arxiv-2205.04440».isInclusionMinimalMarkovBlanket_def`,
    `Papers.«arxiv-2205.04440».isInclusionMinimalMarkovBlanket_iff`,
    `Papers.«arxiv-2205.04440».isInclusionMinimalMarkovBlanket_iff_isMinimalMarkovBlanket`
  - `Papers.«arxiv-2205.04440».errata5_markovBlanket_counterexample`
  - `Papers.«arxiv-2205.04440».errata5_diagonal_markovBlanket_counterexample`
  - `Papers.«arxiv-2205.04440».not_exists_minimum_markovBlanket_asymm_fin3`
  - `Papers.«arxiv-2205.04440».errata5_markovBlanket_repaired`

## Source correspondence

In `infoPaper_for_arxiv.tex` (`arXiv:2205.04440v2`, *Entropy* 2023):
- Section 2.2 (entropy-from-MI Möbius inversion): `errata1_two_var_counterexample`,
  `errata1_two_var_repaired`, `errata1ThreeVarPMF`, `errata1_three_var_pos_counterexample`,
  `errata1_three_var_pos_repaired` (paired with `subsetEntropyReal_eq_sum_higherMutualInfo` and
  `subsetEntropyReal_triple_eq` in `MobiusEntropy.lean`).
- Section 2.2 (marginal surprisal notation): `paperMarginalLogSum`, `paperPmiPair`,
  `errata2_pmi_counterexample`, `errata2_pmi_repaired` (paired with `pointwiseMutualInfo_pair`
  and `expected_pointwiseMutualInfo_pair` in `MobiusEntropy.lean`).
- Section 3.3 (dual outeractions and 3-variable commutative diagram):
  `errata3_commDiag_counterexample`, `errata3_commDiag_repaired` (paired with `outeraction`,
  `outeraction_fin3_singleton`, `commDiag_fin3_cells`, and `dualLattices_non_product_fin3_witness`
  in `DualLattices.lean`).
- Section 4.1 (Table 2): `errata4_table2_counterexample` (paired with
  `subsetEntropyReal_noiselessGate_2_of_imbalanced` in `LogicGates.lean`).
- Appendix A.1 (Proposition 1): `IsInclusionMinimalMarkovBlanket`,
  `errata5_markovBlanket_counterexample`, `errata5_diagonal_markovBlanket_counterexample`,
  `not_exists_minimum_markovBlanket_asymm_fin3`, `errata5_markovBlanket_repaired` (paired with
  `minimalMarkovBlanket_symm` and `nonpos_nonunique_minimalMarkovBlanket_witness` in
  `MarkovBlankets.lean`).

## Formalization notes

1. **Entropy-from-MI Möbius inversion sign placement (`infoPaper_for_arxiv.tex`, Section 2.2)**:
   Placing $(-1)^{|\tau|-1}$ outside $\sum_{\eta \le \tau} MI(\eta)$ yields
   $-2 \log 2 \neq 2 \log 2$ on two fair bits, and the all-plus three-variable expansion strictly
   exceeds $H(X, Y, Z)$ on strictly positive positively correlated triples
   (`errata1_two_var_counterexample`, `errata1_three_var_pos_counterexample`). The repaired
   identities place $(-1)^{|\eta|-1}$ inside the sum
   (`subsetEntropyReal_eq_sum_higherMutualInfo`, `subsetEntropyReal_triple_eq`).
2. **Marginal surprisal sum vs. marginal probability (`infoPaper_for_arxiv.tex`, Section 2.2)**:
   Summing $\log p(x, y)$ over $y$ instead of taking $\log \sum_y p(x, y)$ yields $-2 \log 2 \neq 0$
   on the uniform distribution on `Fin 2 → Bool` (`errata2_pmi_counterexample`), whereas
   `pointwiseMutualInfo` uses `Real.log (marginalProb p η x)` (`pointwiseMutualInfo_pair`).
3. **Dual outeraction domain and three-variable diagram left column (`infoPaper_for_arxiv.tex`,
   Section 3.3)**:
   For any strictly positive `p : PMF (Fin 3 → Bool)`, the printed middle-left ratio
   $\log(p(1,1,1) / p(1,1))$ is strictly smaller than the printed bottom-left ratio
   $\log(p(1,1,1) / p(1,1,0))$, both printed expressions are the negations of the true
   $M_{P^{\mathrm{op}}}$ images, the printed top-left expression evaluates to $-H(X, Y, Z) - 1$, and
   the string-lattice formula `outeractionStringFormula` differs from `outeraction`
   (`errata3_commDiag_counterexample`).
4. **Missing minus sign on $H(C)$ in Table 2 (`infoPaper_for_arxiv.tex`, Section 4.1)**:
   Since $3^3 = 27 < 256 = 4^4$, $\log(3^{3/4} / 4) < 0$, whereas
   $H(\{2\}) = -\log(3^{3/4} / 4) > 0$ for noiseless `AND`, `OR`, `NAND`, and `NOR`
   (`errata4_table2_counterexample`).
5. **Strict positivity in Markov-blanket symmetry (`infoPaper_for_arxiv.tex`, Appendix A.1,
   Proposition 1)**:
   Without strict positivity, inclusion-minimal Markov blankets need not be symmetric across
   variables (`errata5_markovBlanket_counterexample`,
   `errata5_diagonal_markovBlanket_counterexample`), whereas `MarkovBlankets.IsMinimalMarkovBlanket`
   models minimum (least) Markov blankets (`not_exists_minimum_markovBlanket_asymm_fin3`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2205_04440

/-! ### Shared Finite-Product Summation Helpers -/

section Helpers

private def fin2BoolEquivLocal : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun ab := ![ab.1, ab.2]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv ab := by ext <;> rfl

private lemma sum_fin2_bool_local {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ x : Fin 2 → Bool, f x = ∑ a : Bool, ∑ b : Bool, f ![a, b] := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin2BoolEquivLocal f (fun ab ↦ f ![ab.1, ab.2])
    fun x ↦ congrArg f (fin2BoolEquivLocal.left_inv x).symm

private def fin3BoolEquivLocal : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun abc := ![abc.1, abc.2.1, abc.2.2]
  left_inv x := funext fun i ↦ by fin_cases i <;> rfl
  right_inv abc := by ext <;> rfl

private lemma sum_fin3_bool_local {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ x : Fin 3 → Bool, f x =
      ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv fin3BoolEquivLocal f (fun abc ↦ f ![abc.1, abc.2.1, abc.2.2])
    fun x ↦ congrArg f (fin3BoolEquivLocal.left_inv x).symm

private lemma negMulLog_half_local :
    Real.negMulLog (1 / 2 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
  rw [Real.negMulLog_def]
  dsimp only
  rw [one_div, Real.log_inv]
  ring

private lemma subsetEntropyReal_pmf_bool_local {n : ℕ} (p : PMF (Fin n → Bool))
    (S : Finset (Fin n)) :
    InformationTheory.subsetEntropyReal p.toMeasure S =
      ∑ z : S → Bool,
        Real.negMulLog
          (∑ x : Fin n → Bool, if (∀ i : S, x i.1 = z i) then (p x).toReal else 0) := by
  classical
  rw [InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
    PMF.toMeasure_map S.restrict p (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1),
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfShannonEntropyReal_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
    split_ifs <;> [exact p.apply_ne_top x; simp]]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : S.restrict x = z
  · have hx' : ∀ i : S, x i.1 = z i := fun i ↦ congr_fun hx i
    rw [ite_eq_left hx.symm, ite_eq_left hx']
  · have hx' : ¬ ∀ i : S, x i.1 = z i := fun h ↦ hx (funext h)
    rw [ite_eq_right (Ne.symm hx), ite_eq_right hx', ENNReal.toReal_zero]

private lemma subsetEntropyReal_pmf_singleton_local {n : ℕ} (p : PMF (Fin n → Bool))
    (i : Fin n) :
    InformationTheory.subsetEntropyReal p.toMeasure {i} =
      ∑ b : Bool, Real.negMulLog (∑ x : Fin n → Bool, if x i = b then (p x).toReal else 0) := by
  rw [subsetEntropyReal_pmf_bool_local]
  let e : (({i} : Finset (Fin n)) → Bool) ≃ Bool :=
    { toFun := fun z ↦ z ⟨i, Finset.mem_singleton_self i⟩
      invFun := fun b _ ↦ b
      left_inv := fun z ↦ funext fun ⟨k, hk⟩ ↦ by obtain rfl := Finset.mem_singleton.1 hk; rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hz : e z = z ⟨i, Finset.mem_singleton_self i⟩ := rfl
  congr 1
  rw [hz]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : (∀ m : ({i} : Finset (Fin n)), x m.1 = z m) ↔
      x i = z ⟨i, Finset.mem_singleton_self i⟩ :=
    ⟨fun h ↦ h ⟨i, Finset.mem_singleton_self i⟩, fun h ⟨m, hm⟩ ↦ by
      obtain rfl := Finset.mem_singleton.1 hm; exact h⟩
  by_cases hx : ∀ m : ({i} : Finset (Fin n)), x m.1 = z m
  · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hiff.2 hx)]

private lemma subsetEntropyReal_pmf_pair_local {n : ℕ} (p : PMF (Fin n → Bool)) {i j : Fin n}
    (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal p.toMeasure {i, j} =
      ∑ a : Bool, ∑ b : Bool,
        Real.negMulLog (∑ x : Fin n → Bool, if x i = a ∧ x j = b then (p x).toReal else 0) := by
  rw [subsetEntropyReal_pmf_bool_local, ← Fintype.sum_prod_type']
  let e : (({i, j} : Finset (Fin n)) → Bool) ≃ Bool × Bool :=
    { toFun := fun z ↦ (z ⟨i, Finset.mem_insert_self i _⟩,
        z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩)
      invFun := fun ab m ↦ if m.1 = i then ab.1 else ab.2
      left_inv := fun z ↦ funext fun ⟨m, hm⟩ ↦ by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · simp
        · obtain rfl := Finset.mem_singleton.1 hm; simp [hij.symm]
      right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp [hij.symm] }
  refine Fintype.sum_equiv e _ _ fun z ↦ ?_
  have hz1 : (e z).1 = z ⟨i, Finset.mem_insert_self i _⟩ := rfl
  have hz2 : (e z).2 = z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ := rfl
  congr 1
  rw [hz1, hz2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : (∀ m : ({i, j} : Finset (Fin n)), x m.1 = z m) ↔
      x i = z ⟨i, Finset.mem_insert_self i _⟩ ∧
        x j = z ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩ :=
    ⟨fun h ↦ ⟨h ⟨i, Finset.mem_insert_self i _⟩,
        h ⟨j, Finset.mem_insert_of_mem (Finset.mem_singleton_self j)⟩⟩,
      fun ⟨hi, hj⟩ ⟨m, hm⟩ ↦ by
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact hi
        · obtain rfl := Finset.mem_singleton.1 hm; exact hj⟩
  by_cases hx : ∀ m : ({i, j} : Finset (Fin n)), x m.1 = z m
  · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hiff.2 hx)]

end Helpers

/-! ### 1. Erratum 1: Entropy-from-MI Möbius Inversion Sign Placement -/

section Erratum1

private lemma uniform_fin2_toReal (x : Fin 2 → Bool) :
    ((PMF.uniformFintype (Fin 2 → Bool)) x).toReal = 1 / 4 := by
  rw [PMF.uniformFintype_apply]
  simp only [Fintype.card_fun, Fintype.card_bool]
  norm_num

private lemma uniform_fin2_singleton_entropy (i : Fin 2) :
    InformationTheory.subsetEntropyReal (PMF.uniformFintype (Fin 2 → Bool)).toMeasure {i} =
      Real.log 2 := by
  rw [subsetEntropyReal_pmf_singleton_local]
  simp_rw [sum_fin2_bool_local, uniform_fin2_toReal, Fintype.sum_bool]
  fin_cases i <;> norm_num <;> rw [negMulLog_half_local] <;> ring

private lemma uniform_fin2_pair_entropy :
    InformationTheory.subsetEntropyReal (PMF.uniformFintype (Fin 2 → Bool)).toMeasure {0, 1} =
      2 * Real.log 2 := by
  let p : PMF (Fin 2 → Bool) := PMF.uniformFintype (Fin 2 → Bool)
  have huniv : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
  rw [huniv, InformationTheory.subsetEntropyReal_univ,
    InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff p).mpr rfl]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [show ((2 ^ 2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
  norm_num

/-- Two-variable counterexample to placing `(-1) ^ (#τ - 1)` outside the Möbius inversion sum:
for two independent fair bits on `Fin 2 → Bool`, `subsetEntropyReal p.toMeasure {0, 1} = 2 * log 2`,
whereas `(-1 : ℝ) ^ (({0, 1} : Finset (Fin 2)).card - 1 : ℕ) * ∑ η ∈ {0, 1}.powerset, MI(η)`
evaluates to `-2 * log 2`. -/
theorem errata1_two_var_counterexample :
    let p : PMF (Fin 2 → Bool) := PMF.uniformFintype (Fin 2 → Bool)
    (∀ x : Fin 2 → Bool, 0 < (p x).toReal) ∧
      InformationTheory.subsetEntropyReal p.toMeasure {0, 1} = 2 * Real.log 2 ∧
      (-1 : ℝ) ^ (({0, 1} : Finset (Fin 2)).card - 1 : ℕ) *
        ∑ η ∈ ({0, 1} : Finset (Fin 2)).powerset, higherMutualInfo p.toMeasure η =
          -2 * Real.log 2 ∧
      InformationTheory.subsetEntropyReal p.toMeasure {0, 1} ≠
        (-1 : ℝ) ^ (({0, 1} : Finset (Fin 2)).card - 1 : ℕ) *
          ∑ η ∈ ({0, 1} : Finset (Fin 2)).powerset, higherMutualInfo p.toMeasure η := by
  intro p
  have hpos : ∀ x : Fin 2 → Bool, 0 < (p x).toReal := fun x ↦ by
    rw [uniform_fin2_toReal]
    norm_num
  have hH01 : InformationTheory.subsetEntropyReal p.toMeasure {0, 1} = 2 * Real.log 2 :=
    uniform_fin2_pair_entropy
  have hH0 : InformationTheory.subsetEntropyReal p.toMeasure {0} = Real.log 2 :=
    uniform_fin2_singleton_entropy 0
  have hH1 : InformationTheory.subsetEntropyReal p.toMeasure {1} = Real.log 2 :=
    uniform_fin2_singleton_entropy 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hMI01 : higherMutualInfo p.toMeasure {0, 1} = 0 := by
    rw [higherMutualInfo_pair p.toMeasure h01, hH0, hH1, hH01]
    ring
  have hpowset :
      ({0, 1} : Finset (Fin 2)).powerset = {∅, {1}, {0}, {0, 1}} := by
    decide
  have hsum :
      (-1 : ℝ) ^ (({0, 1} : Finset (Fin 2)).card - 1 : ℕ) *
        ∑ η ∈ ({0, 1} : Finset (Fin 2)).powerset, higherMutualInfo p.toMeasure η =
          -2 * Real.log 2 := by
    have hcard : ({0, 1} : Finset (Fin 2)).card - 1 = 1 := by decide
    rw [hcard, pow_one, neg_one_mul, hpowset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton,
      higherMutualInfo_empty, higherMutualInfo_singleton, higherMutualInfo_singleton,
      hH0, hH1, hMI01]
    ring
  refine ⟨hpos, hH01, hsum, ?_⟩
  rw [hH01, hsum]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Repaired two-variable entropy-from-MI Möbius inversion instantiated via
`subsetEntropyReal_eq_sum_higherMutualInfo` on two independent fair bits. -/
theorem errata1_two_var_repaired :
    let p : PMF (Fin 2 → Bool) := PMF.uniformFintype (Fin 2 → Bool)
    InformationTheory.subsetEntropyReal p.toMeasure {0, 1} =
      ∑ η ∈ ({0, 1} : Finset (Fin 2)).powerset,
        (-1 : ℝ) ^ ((#η : ℤ) - 1) * higherMutualInfo p.toMeasure η ∧
      ∑ η ∈ ({0, 1} : Finset (Fin 2)).powerset,
        (-1 : ℝ) ^ ((#η : ℤ) - 1) * higherMutualInfo p.toMeasure η = 2 * Real.log 2 := by
  intro p
  have hrep := subsetEntropyReal_eq_sum_higherMutualInfo p.toMeasure {0, 1}
  exact ⟨hrep, hrep.symm.trans uniform_fin2_pair_entropy⟩

private lemma errata1ThreeVarWeight_pos (x : Fin 3 → Bool) :
    (0 : ℝ) ≤ if (x 0 == x 1) && (x 1 == x 2) then 3 / 8 else 1 / 24 := by
  split_ifs <;> norm_num

private lemma errata1ThreeVarWeight_sum :
    ∑ x : Fin 3 → Bool, ENNReal.ofReal
      (if (x 0 == x 1) && (x 1 == x 2) then 3 / 8 else 1 / 24) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ errata1ThreeVarWeight_pos x)]
  have hsum :
      ∑ x : Fin 3 → Bool,
        (if (x 0 == x 1) && (x 1 == x 2) then (3 / 8 : ℝ) else 1 / 24) = 1 := by
    rw [sum_fin3_bool_local]
    simp only [Fintype.sum_bool]
    norm_num
  rw [hsum, ENNReal.ofReal_one]

/-- Strictly positive joint distribution on `Fin 3 → Bool` assigning probability `3 / 8` to
`![false, false, false]` and `![true, true, true]` and `1 / 24` to the remaining six states. -/
def errata1ThreeVarPMF : PMF (Fin 3 → Bool) :=
  PMF.ofFintype
    (fun x : Fin 3 → Bool ↦
      ENNReal.ofReal (if (x 0 == x 1) && (x 1 == x 2) then 3 / 8 else 1 / 24))
    (by exact errata1ThreeVarWeight_sum)

/-- Definitional unfolding of `errata1ThreeVarPMF`. -/
theorem errata1ThreeVarPMF_def :
    errata1ThreeVarPMF =
      PMF.ofFintype
        (fun x : Fin 3 → Bool ↦
          ENNReal.ofReal (if (x 0 == x 1) && (x 1 == x 2) then 3 / 8 else 1 / 24))
        (by exact errata1ThreeVarWeight_sum) := rfl

/-- Real-valued probability evaluation of `errata1ThreeVarPMF`. -/
@[simp, grind =]
theorem errata1ThreeVarPMF_apply_toReal (x : Fin 3 → Bool) :
    (errata1ThreeVarPMF x).toReal =
      if (x 0 == x 1) && (x 1 == x 2) then 3 / 8 else 1 / 24 := by
  dsimp only [errata1ThreeVarPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (errata1ThreeVarWeight_pos x)]

/-- Strict positivity of `errata1ThreeVarPMF` on all eight states of `Fin 3 → Bool`. -/
theorem errata1ThreeVarPMF_pos (x : Fin 3 → Bool) :
    0 < (errata1ThreeVarPMF x).toReal := by
  rw [errata1ThreeVarPMF_apply_toReal]
  split_ifs <;> norm_num

private lemma errata1ThreeVarPMF_singleton_entropy (i : Fin 3) :
    InformationTheory.subsetEntropyReal errata1ThreeVarPMF.toMeasure {i} = Real.log 2 := by
  rw [subsetEntropyReal_pmf_singleton_local]
  simp_rw [sum_fin3_bool_local, errata1ThreeVarPMF_apply_toReal, Fintype.sum_bool]
  fin_cases i <;> norm_num <;> rw [negMulLog_half_local] <;> ring

private lemma errata1ThreeVarPMF_pair_entropy {i j : Fin 3} (hij : i ≠ j) :
    InformationTheory.subsetEntropyReal errata1ThreeVarPMF.toMeasure {i, j} =
      2 * Real.negMulLog (5 / 12) + 2 * Real.negMulLog (1 / 12) := by
  rw [subsetEntropyReal_pmf_pair_local _ hij]
  simp_rw [sum_fin3_bool_local, errata1ThreeVarPMF_apply_toReal, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | (norm_num; ring)

private lemma errata1ThreeVarPMF_pair_mi_pos {i j : Fin 3} (hij : i ≠ j) :
    0 < higherMutualInfo errata1ThreeVarPMF.toMeasure {i, j} := by
  rw [higherMutualInfo_pair errata1ThreeVarPMF.toMeasure hij,
    errata1ThreeVarPMF_singleton_entropy i, errata1ThreeVarPMF_singleton_entropy j,
    errata1ThreeVarPMF_pair_entropy hij]
  have h5_12 :
      Real.negMulLog (5 / 12) = (5 / 12 : ℝ) * Real.log 12 - (5 / 12 : ℝ) * Real.log 5 := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring
  have h1_12 : Real.negMulLog (1 / 12) = (1 / 12 : ℝ) * Real.log 12 := by
    rw [Real.negMulLog_def]
    dsimp only
    rw [one_div, Real.log_inv]
    ring
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      Real.log_mul (pow_ne_zero 2 (by norm_num)) (by norm_num), Real.log_pow]
    norm_num
  have hmi :
      higherMutualInfo errata1ThreeVarPMF.toMeasure {i, j} =
        (5 / 6 : ℝ) * Real.log 5 - Real.log 3 := by
    rw [higherMutualInfo_pair errata1ThreeVarPMF.toMeasure hij,
      errata1ThreeVarPMF_singleton_entropy i, errata1ThreeVarPMF_singleton_entropy j,
      errata1ThreeVarPMF_pair_entropy hij, h5_12, h1_12, h12]
    ring
  have hpow : Real.log ((3 : ℝ) ^ 6) < Real.log ((5 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hpow
  norm_num at hpow
  linarith

/-- Strictly positive three-variable counterexample to the all-plus three-variable entropy
expansion: on `errata1ThreeVarPMF` (`3 / 8` on `![false, false, false]` and `![true, true, true]`,
`1 / 24` on the remaining six states), `subsetEntropyReal p.toMeasure {0, 1, 2}` is strictly less
than the all-plus sum of triple mutual information, pairwise mutual informations, and singleton
entropies. -/
theorem errata1_three_var_pos_counterexample :
    ∃ p : PMF (Fin 3 → Bool),
      (∀ x : Fin 3 → Bool, 0 < (p x).toReal) ∧
      (p ![false, false, false]).toReal = 3 / 8 ∧
      (p ![true, true, true]).toReal = 3 / 8 ∧
      (∀ x : Fin 3 → Bool, x ≠ ![false, false, false] → x ≠ ![true, true, true] →
        (p x).toReal = 1 / 24) ∧
      InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} <
        higherMutualInfo p.toMeasure {0, 1, 2} + higherMutualInfo p.toMeasure {0, 1} +
          higherMutualInfo p.toMeasure {0, 2} + higherMutualInfo p.toMeasure {1, 2} +
          InformationTheory.subsetEntropyReal p.toMeasure {0} +
          InformationTheory.subsetEntropyReal p.toMeasure {1} +
          InformationTheory.subsetEntropyReal p.toMeasure {2} := by
  refine ⟨errata1ThreeVarPMF, errata1ThreeVarPMF_pos, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · intro x hx0 hx1
    rw [errata1ThreeVarPMF_apply_toReal]
    rcases hb0 : x 0 with _ | _ <;> rcases hb1 : x 1 with _ | _ <;> rcases hb2 : x 2 with _ | _
    · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hx0
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact absurd (funext fun i ↦ by fin_cases i <;> assumption) hx1
  · have htrip := subsetEntropyReal_triple_eq errata1ThreeVarPMF.toMeasure
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have h01 := errata1ThreeVarPMF_pair_mi_pos (by decide : (0 : Fin 3) ≠ 1)
    have h02 := errata1ThreeVarPMF_pair_mi_pos (by decide : (0 : Fin 3) ≠ 2)
    have h12 := errata1ThreeVarPMF_pair_mi_pos (by decide : (1 : Fin 3) ≠ 2)
    linarith

/-- Repaired three-variable entropy identity instantiated via `subsetEntropyReal_triple_eq` on
`errata1ThreeVarPMF`. -/
theorem errata1_three_var_pos_repaired :
    InformationTheory.subsetEntropyReal errata1ThreeVarPMF.toMeasure {0, 1, 2} =
      higherMutualInfo errata1ThreeVarPMF.toMeasure {0, 1, 2} -
        higherMutualInfo errata1ThreeVarPMF.toMeasure {0, 1} -
        higherMutualInfo errata1ThreeVarPMF.toMeasure {0, 2} -
        higherMutualInfo errata1ThreeVarPMF.toMeasure {1, 2} +
        InformationTheory.subsetEntropyReal errata1ThreeVarPMF.toMeasure {0} +
        InformationTheory.subsetEntropyReal errata1ThreeVarPMF.toMeasure {1} +
        InformationTheory.subsetEntropyReal errata1ThreeVarPMF.toMeasure {2} :=
  subsetEntropyReal_triple_eq errata1ThreeVarPMF.toMeasure
    (by decide) (by decide) (by decide)

end Erratum1

/-! ### 2. Erratum 2: Marginal Surprisal Sum of Logs vs. Log of Marginal Probability -/

section Erratum2

/-- Unrepaired marginal surprisal log-sum `∑ y, if (∀ i ∈ η, y i = x i) then log p(y) else 0`
summing logarithms over marginalized coordinates instead of taking `log (marginalProb p η x)`. -/
def paperMarginalLogSum (p : PMF (Fin 2 → Bool)) (η : Finset (Fin 2))
    (x : Fin 2 → Bool) : ℝ :=
  ∑ y : Fin 2 → Bool, if (∀ i ∈ η, y i = x i) then Real.log (p y).toReal else 0

/-- Definitional unfolding of `paperMarginalLogSum`. -/
theorem paperMarginalLogSum_def (p : PMF (Fin 2 → Bool)) (η : Finset (Fin 2))
    (x : Fin 2 → Bool) :
    paperMarginalLogSum p η x =
      ∑ y : Fin 2 → Bool, if (∀ i ∈ η, y i = x i) then Real.log (p y).toReal else 0 := rfl

/-- Pointwise evaluation of `paperMarginalLogSum`. -/
@[simp, grind =]
theorem paperMarginalLogSum_apply (p : PMF (Fin 2 → Bool)) (η : Finset (Fin 2))
    (x : Fin 2 → Bool) :
    paperMarginalLogSum p η x =
      ∑ y : Fin 2 → Bool, if (∀ i ∈ η, y i = x i) then Real.log (p y).toReal else 0 := rfl

/-- Alternating sum for two-variable pointwise mutual information built from `paperMarginalLogSum`.
-/
def paperPmiPair (p : PMF (Fin 2 → Bool)) (x : Fin 2 → Bool) : ℝ :=
  paperMarginalLogSum p {0, 1} x - paperMarginalLogSum p {0} x -
    paperMarginalLogSum p {1} x + paperMarginalLogSum p ∅ x

/-- Definitional unfolding of `paperPmiPair`. -/
theorem paperPmiPair_def (p : PMF (Fin 2 → Bool)) (x : Fin 2 → Bool) :
    paperPmiPair p x =
      paperMarginalLogSum p {0, 1} x - paperMarginalLogSum p {0} x -
        paperMarginalLogSum p {1} x + paperMarginalLogSum p ∅ x := rfl

/-- Pointwise evaluation of `paperPmiPair`. -/
@[simp, grind =]
theorem paperPmiPair_apply (p : PMF (Fin 2 → Bool)) (x : Fin 2 → Bool) :
    paperPmiPair p x =
      paperMarginalLogSum p {0, 1} x - paperMarginalLogSum p {0} x -
        paperMarginalLogSum p {1} x + paperMarginalLogSum p ∅ x := rfl

private lemma paperMarginalLogSum_fin2_eq (p : PMF (Fin 2 → Bool)) (η : Finset (Fin 2))
    (x : Fin 2 → Bool) :
    paperMarginalLogSum p η x =
      ∑ a : Bool, ∑ b : Bool,
        if (∀ i ∈ η, (![a, b] : Fin 2 → Bool) i = x i)
        then Real.log (p ![a, b]).toReal else 0 := by
  rw [paperMarginalLogSum_def,
    ← sum_fin2_bool_local (fun y : Fin 2 → Bool ↦
      if (∀ i ∈ η, y i = x i) then Real.log (p y).toReal else 0)]

private lemma marginalProb_fin2_eq (p : PMF (Fin 2 → Bool)) (η : Finset (Fin 2))
    (x : Fin 2 → Bool) :
    marginalProb p η x =
      ∑ a : Bool, ∑ b : Bool,
        if (∀ i ∈ η, (![a, b] : Fin 2 → Bool) i = x i) then (p ![a, b]).toReal else 0 := by
  rw [marginalProb_def,
    ← sum_fin2_bool_local (fun y : Fin 2 → Bool ↦
      if (∀ i ∈ η, y i = x i) then (p y).toReal else 0)]
  refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun y _ ↦ ?_
  by_cases h : ∀ i ∈ η, y i = x i <;> simp [h]

/-- Counterexample showing that defining marginal surprisal by summing logarithms over marginalized
coordinates yields `paperPmiPair p x = -2 * Real.log 2` on the uniform distribution
`PMF.uniformFintype (Fin 2 → Bool)`, whereas `pointwiseMutualInfo p {0, 1} x = 0`. -/
theorem errata2_pmi_counterexample :
    let p : PMF (Fin 2 → Bool) := PMF.uniformFintype (Fin 2 → Bool)
    ∀ x : Fin 2 → Bool,
      paperPmiPair p x = -2 * Real.log 2 ∧
        pointwiseMutualInfo p {0, 1} x = 0 ∧
        paperPmiPair p x ≠ pointwiseMutualInfo p {0, 1} x := by
  intro p x
  have hlog_quarter : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    ring
  have hxvec : x = ![x 0, x 1] := funext fun i ↦ by fin_cases i <;> rfl
  have hpaper : paperPmiPair p x = -2 * Real.log 2 := by
    rw [hxvec, paperPmiPair_apply]
    dsimp only [p]
    simp_rw [paperMarginalLogSum_fin2_eq, uniform_fin2_toReal, Fintype.sum_bool]
    cases x 0 <;> cases x 1 <;> norm_num <;> rw [hlog_quarter] <;> ring
  have hm0 : marginalProb p {0} x = 1 / 2 := by
    rw [hxvec, marginalProb_fin2_eq]
    dsimp only [p]
    simp_rw [uniform_fin2_toReal, Fintype.sum_bool]
    cases x 0 <;> cases x 1 <;> norm_num
  have hm1 : marginalProb p {1} x = 1 / 2 := by
    rw [hxvec, marginalProb_fin2_eq]
    dsimp only [p]
    simp_rw [uniform_fin2_toReal, Fintype.sum_bool]
    cases x 0 <;> cases x 1 <;> norm_num
  have hm01 : marginalProb p {0, 1} x = 1 / 4 := by
    rw [hxvec, marginalProb_fin2_eq]
    dsimp only [p]
    simp_rw [uniform_fin2_toReal, Fintype.sum_bool]
    cases x 0 <;> cases x 1 <;> norm_num
  have hpmi : pointwiseMutualInfo p {0, 1} x = 0 := by
    rw [pointwiseMutualInfo_pair p (by decide : (0 : Fin 2) ≠ 1)
      (by rw [hm0]; norm_num) (by rw [hm1]; norm_num) (by rw [hm01]; norm_num),
      hm0, hm1, hm01]
    norm_num
  refine ⟨hpaper, hpmi, ?_⟩
  rw [hpaper, hpmi]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-- Repaired pairwise pointwise mutual information ratio identity instantiated via
`pointwiseMutualInfo_pair` on `PMF.uniformFintype (Fin 2 → Bool)`. -/
theorem errata2_pmi_repaired :
    let p : PMF (Fin 2 → Bool) := PMF.uniformFintype (Fin 2 → Bool)
    ∀ x : Fin 2 → Bool,
      pointwiseMutualInfo p {0, 1} x =
        Real.log (marginalProb p {0, 1} x / (marginalProb p {0} x * marginalProb p {1} x)) := by
  intro p x
  have hpos : ∀ y : Fin 2 → Bool, 0 < (p y).toReal := fun y ↦ by
    rw [uniform_fin2_toReal]
    norm_num
  exact pointwiseMutualInfo_pair p (by decide)
    (marginalProb_pos_of_pos (hpos x)) (marginalProb_pos_of_pos (hpos x))
    (marginalProb_pos_of_pos (hpos x))

end Erratum2

/-! ### 3. Erratum 3: Dual Outeraction Domain and 3-Variable Commutative Diagram -/

section Erratum3

private lemma marginalProb_fin3_pair01_ttt (p : PMF (Fin 3 → Bool)) :
    marginalProb p {0, 1} ![true, true, true] =
      (p ![true, true, false]).toReal + (p ![true, true, true]).toReal := by
  have hsum :
      marginalProb p {0, 1} ![true, true, true] =
        ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
          if (∀ i ∈ ({0, 1} : Finset (Fin 3)),
              (![a0, a1, a2] : Fin 3 → Bool) i = (![true, true, true] : Fin 3 → Bool) i)
          then (p ![a0, a1, a2]).toReal else 0 := by
    rw [marginalProb_def,
      ← sum_fin3_bool_local (fun y : Fin 3 → Bool ↦
        if (∀ i ∈ ({0, 1} : Finset (Fin 3)), y i = (![true, true, true] : Fin 3 → Bool) i)
        then (p y).toReal else 0)]
    refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun y _ ↦ ?_
    by_cases h : ∀ i ∈ ({0, 1} : Finset (Fin 3)), y i = (![true, true, true] : Fin 3 → Bool) i <;>
      simp [h]
  rw [hsum]
  simp only [Fintype.sum_bool]
  norm_num
  ring

private lemma sum_marginalProb_fin3_pair01_eq_one (p : PMF (Fin 3 → Bool)) :
    (∑ ab : Bool × Bool, marginalProb p {0, 1} ![ab.1, ab.2, false]) = 1 := by
  simp_rw [marginalProb_def]
  rw [Finset.sum_comm]
  have hfiber : ∀ y : Fin 3 → Bool,
      (∑ ab : Bool × Bool,
        if (∀ i ∈ ({0, 1} : Finset (Fin 3)),
            y i = (![ab.1, ab.2, false] : Fin 3 → Bool) i)
        then (p y).toReal else 0) = (p y).toReal := fun y ↦ by
    rw [Finset.sum_eq_single (y 0, y 1)]
    · have hcond : ∀ i ∈ ({0, 1} : Finset (Fin 3)),
          y i = (![y 0, y 1, false] : Fin 3 → Bool) i := by
        intro i hi
        fin_cases i <;> simp at hi ⊢
      exact ite_eq_left hcond
    · intro ab _ hab
      have hnot : ¬ (∀ i ∈ ({0, 1} : Finset (Fin 3)),
          y i = (![ab.1, ab.2, false] : Fin 3 → Bool) i) := by
        intro h
        apply hab
        ext
        · exact (h 0 (by decide)).symm
        · exact (h 1 (by decide)).symm
      exact ite_eq_right hnot
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  convert (Fintype.sum_congr _ _ hfiber).trans p.sum_toReal_eq_one

private lemma sum_toReal_mul_log_fin3_eq_neg_entropy (p : PMF (Fin 3 → Bool)) :
    (∑ y : Fin 3 → Bool, (p y).toReal * Real.log (p y).toReal) =
      -InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} := by
  have huniv : ({0, 1, 2} : Finset (Fin 3)) = Finset.univ := by decide
  rw [huniv, InformationTheory.subsetEntropyReal_univ,
    InformationTheory.shannonEntropyReal_toMeasure, InformationTheory.pmfShannonEntropyReal_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Real.negMulLog_def]
  ring

/-- Counterexample for the third source statement discrepancy (`dualLattices.tex` and
`Tikz/commDiag.tex`):
1. For any strictly positive `p : PMF (Fin 3 → Bool)`:
   - `marginalProb p {0, 1} ![true, true, true] = p(1,1,0) + p(1,1,1) > p(1,1,0) > 0`, so the
     printed middle-left ratio `log (p(1,1,1) / p(1,1))` is strictly smaller than (and hence unequal
     to) the printed bottom-left ratio `log (p(1,1,1) / p(1,1,0))`.
   - The printed middle-left formula equals
     `-pointwiseLogMap p x (mobiusPOpDualOp surprisalBasis ⟨{0, 1}, by decide⟩)` and the printed
     bottom-left formula equals `-outeraction p {0, 1, 2} {0, 1}`.
   - The printed top-left formula equals `-subsetEntropyReal p.toMeasure {0, 1, 2} - 1`.
2. On the strictly positive non-product witness from `dualLattices_non_product_fin3_witness`,
   `outeractionStringFormula p {0, 1, 2} {0} ≠ outeraction p {0, 1, 2} {0}` and the printed
   top-left value differs from `-subsetEntropyReal p.toMeasure {0, 1} +
   subsetEntropyReal p.toMeasure {0, 1, 2}`. -/
theorem errata3_commDiag_counterexample :
    (∀ (p : PMF (Fin 3 → Bool)), (∀ y : Fin 3 → Bool, 0 < (p y).toReal) →
      (marginalProb p {0, 1} ![true, true, true] =
          (p ![true, true, false]).toReal + (p ![true, true, true]).toReal ∧
        0 < (p ![true, true, false]).toReal ∧
        (p ![true, true, false]).toReal < marginalProb p {0, 1} ![true, true, true] ∧
        Real.log ((p ![true, true, true]).toReal / marginalProb p {0, 1} ![true, true, true]) <
          Real.log ((p ![true, true, true]).toReal / (p ![true, true, false]).toReal) ∧
        Real.log ((p ![true, true, true]).toReal / marginalProb p {0, 1} ![true, true, true]) ≠
          Real.log ((p ![true, true, true]).toReal / (p ![true, true, false]).toReal)) ∧
      ((∀ x : Fin 3 → Bool,
          Real.log ((p x).toReal / marginalProb p {0, 1} x) =
            -pointwiseLogMap p x
              (mobiusPOpDualOp surprisalBasis
                (⟨{0, 1}, by decide⟩ : ({0, 1, 2} : Finset (Fin 3)).powerset))) ∧
        Real.log ((p ![true, true, true]).toReal / (p ![true, true, false]).toReal) =
          -outeraction p {0, 1, 2} {0, 1}) ∧
      ((∑ y : Fin 3 → Bool, (p y).toReal * Real.log (p y).toReal) -
          (∑ ab : Bool × Bool, marginalProb p {0, 1} ![ab.1, ab.2, false]) =
        -InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} - 1)) ∧
    (∃ p : PMF (Fin 3 → Bool),
      (∀ y : Fin 3 → Bool, 0 < (p y).toReal) ∧
      outeractionStringFormula p {0, 1, 2} {0} ≠ outeraction p {0, 1, 2} {0} ∧
      (∑ y : Fin 3 → Bool, (p y).toReal * Real.log (p y).toReal) -
          (∑ ab : Bool × Bool, marginalProb p {0, 1} ![ab.1, ab.2, false]) ≠
        -InformationTheory.subsetEntropyReal p.toMeasure {0, 1} +
          InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2}) := by
  refine ⟨fun p hp ↦ ?_, ?_⟩
  · have hmarg_eq :
        marginalProb p {0, 1} ![true, true, true] =
          (p ![true, true, false]).toReal + (p ![true, true, true]).toReal :=
      marginalProb_fin3_pair01_ttt p
    have h110_pos : 0 < (p ![true, true, false]).toReal := hp ![true, true, false]
    have h111_pos : 0 < (p ![true, true, true]).toReal := hp ![true, true, true]
    have hden_lt : (p ![true, true, false]).toReal < marginalProb p {0, 1} ![true, true, true] := by
      linarith
    have hratio_pos :
        0 < (p ![true, true, true]).toReal / marginalProb p {0, 1} ![true, true, true] :=
      div_pos h111_pos (h110_pos.trans hden_lt)
    have hratio_lt :
        (p ![true, true, true]).toReal / marginalProb p {0, 1} ![true, true, true] <
          (p ![true, true, true]).toReal / (p ![true, true, false]).toReal :=
      div_lt_div_of_pos_left h111_pos h110_pos hden_lt
    have hlog_lt :
        Real.log ((p ![true, true, true]).toReal / marginalProb p {0, 1} ![true, true, true]) <
          Real.log ((p ![true, true, true]).toReal / (p ![true, true, false]).toReal) :=
      Real.log_lt_log hratio_pos hratio_lt
    have hmid :
        ∀ x : Fin 3 → Bool,
          Real.log ((p x).toReal / marginalProb p {0, 1} x) =
            -pointwiseLogMap p x
              (mobiusPOpDualOp surprisalBasis
                (⟨{0, 1}, by decide⟩ : ({0, 1, 2} : Finset (Fin 3)).powerset)) := fun x ↦ by
      have hcell := (commDiag_fin3_cells p hp x).2.2.2.2.2.1
      have huniv_prob : marginalProb p {0, 1, 2} x = (p x).toReal := by
        rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide, marginalProb_univ]
      rw [huniv_prob] at hcell
      rw [hcell, ← Real.log_inv (marginalProb p {0, 1} x / (p x).toReal), inv_div]
    have hbot :
        Real.log ((p ![true, true, true]).toReal / (p ![true, true, false]).toReal) =
          -outeraction p {0, 1, 2} {0, 1} := by
      have hcell := (commDiag_fin3_cells p hp ![true, true, true]).2.2.2.2.2.2.2.2
      have heval := congr_fun (evalMap_comp_mobiusPDual p {0, 1, 2}) ⟨{0, 1}, by decide⟩
      rw [Function.comp_apply] at heval
      change evalMap p {0, 1, 2} (mobiusPOpDualOp surprisalBasis ⟨{0, 1}, by decide⟩) =
        outeraction p {0, 1, 2} {0, 1} at heval
      rw [heval] at hcell
      rw [hcell, ← Real.log_inv ((p ![true, true, false]).toReal / (p ![true, true, true]).toReal),
        inv_div]
    have htop :
        (∑ y : Fin 3 → Bool, (p y).toReal * Real.log (p y).toReal) -
            (∑ ab : Bool × Bool, marginalProb p {0, 1} ![ab.1, ab.2, false]) =
          -InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} - 1 := by
      rw [sum_toReal_mul_log_fin3_eq_neg_entropy p, sum_marginalProb_fin3_pair01_eq_one p]
    exact ⟨⟨hmarg_eq, h110_pos, hden_lt, hlog_lt, ne_of_lt hlog_lt⟩, ⟨hmid, hbot⟩, htop⟩
  · obtain ⟨p, hp, _, _, _, _, _, _, hstr_ne, _⟩ := dualLattices_non_product_fin3_witness
    refine ⟨p, hp, hstr_ne, ?_⟩
    rw [sum_toReal_mul_log_fin3_eq_neg_entropy p, sum_marginalProb_fin3_pair01_eq_one p]
    have hmono :
        InformationTheory.subsetEntropyReal p.toMeasure {0, 1} ≤
          InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} :=
      InformationTheory.subsetEntropyReal_mono p.toMeasure (by decide)
    have hnn : 0 ≤ InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} :=
      (InformationTheory.isPolymatroidRank_subsetEntropyReal p.toMeasure).nonneg {0, 1, 2}
    linarith

/-- Repaired three-variable commutative diagram left-column identities instantiated via
`commDiag_fin3_cells` and `evalMap_comp_mobiusPDual` for any strictly positive
`p : PMF (Fin 3 → Bool)`. -/
theorem errata3_commDiag_repaired (p : PMF (Fin 3 → Bool))
    (hp : ∀ y : Fin 3 → Bool, 0 < (p y).toReal) (x : Fin 3 → Bool) :
    let T : Finset (Fin 3) := {0, 1, 2}
    let R : T.powerset := ⟨{0, 1}, by decide⟩
    expectationMap p (mobiusPOpDualOp surprisalBasis R) =
      -InformationTheory.subsetEntropyReal p.toMeasure {0, 1} +
        InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} ∧
    pointwiseLogMap p x (mobiusPOpDualOp surprisalBasis R) =
      Real.log (marginalProb p {0, 1} x / (p x).toReal) ∧
    outeraction p {0, 1, 2} {0, 1} =
      Real.log ((p ![true, true, false]).toReal / (p ![true, true, true]).toReal) := by
  intro T R
  have hcells := commDiag_fin3_cells p hp x
  have hexp :
      expectationMap p (mobiusPOpDualOp surprisalBasis R) =
        -InformationTheory.subsetEntropyReal p.toMeasure {0, 1} +
          InformationTheory.subsetEntropyReal p.toMeasure {0, 1, 2} := by
    rw [hcells.2.2.1]
    have hfilt :
        ({0, 1, 2} : Finset (Fin 3)).powerset.filter (({0, 1} : Finset (Fin 3)) ⊆ ·) =
          {{0, 1}, {0, 1, 2}} := by decide
    rw [dualHigherMutualInfo_def, hfilt, Finset.sum_pair (by decide)]
    have hc01 : (#({0, 1} : Finset (Fin 3))) = 2 := by decide
    have hc012 : (#({0, 1, 2} : Finset (Fin 3))) = 3 := by decide
    rw [hc01, hc012]
    norm_num
  have hmid :
      pointwiseLogMap p x (mobiusPOpDualOp surprisalBasis R) =
        Real.log (marginalProb p {0, 1} x / (p x).toReal) := by
    have huniv_prob : marginalProb p {0, 1, 2} x = (p x).toReal := by
      rw [show ({0, 1, 2} : Finset (Fin 3)) = Finset.univ by decide, marginalProb_univ]
    rw [hcells.2.2.2.2.2.1, huniv_prob]
  have hout :
      outeraction p {0, 1, 2} {0, 1} =
        Real.log ((p ![true, true, false]).toReal / (p ![true, true, true]).toReal) := by
    have heval := congr_fun (evalMap_comp_mobiusPDual p T) R
    rw [Function.comp_apply] at heval
    exact heval.symm.trans hcells.2.2.2.2.2.2.2.2
  exact ⟨hexp, hmid, hout⟩

end Erratum3

/-! ### 4. Erratum 4: Missing Minus Sign on Output Marginal Entropy $H(C)$ in Table 2 -/

section Erratum4

/-- Counterexample for the fourth source statement discrepancy (`logicGates.tex`, Table 2):
since `3 ^ 3 = 27 < 256 = 4 ^ 4`, `Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) < 0`, whereas for every
imbalanced noiseless two-input gate `g ∈ {.and, .or, .nand, .nor}`, the output marginal entropy
`subsetEntropyReal (noiselessGatePMF g).toMeasure {2}` is strictly positive and equals
`-Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4)`. -/
theorem errata4_table2_counterexample :
    Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) < 0 ∧
      ∀ g ∈ ({.and, .or, .nand, .nor} : Finset LogicGate2),
        0 < InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} ∧
          InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} =
            -Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) ∧
          InformationTheory.subsetEntropyReal (noiselessGatePMF g).toMeasure {2} ≠
            Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) := by
  have hpos : 0 < (3 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hpow : ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) < (4 : ℝ) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hlt4 : (3 : ℝ) ^ (3 / 4 : ℝ) < 4 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  have hneg : Real.log ((3 : ℝ) ^ (3 / 4 : ℝ) / 4) < 0 :=
    Real.log_neg (div_pos hpos (by norm_num)) ((div_lt_one (by norm_num)).2 hlt4)
  refine ⟨hneg, fun g hg ↦ ?_⟩
  obtain ⟨heq, _, hgt⟩ := subsetEntropyReal_noiselessGate_2_of_imbalanced hg
  refine ⟨hgt, heq, ?_⟩
  linarith

end Erratum4

/-! ### 5. Erratum 5: Strict Positivity and Denominator in Markov-Blanket Symmetry -/

section Erratum5

/-- A subset `M : Finset ι` is an inclusion-minimal Markov blanket of `i : ι` under `p` if `M` is
a Markov blanket of `i` and no proper subset of `M` is a Markov blanket of `i`. -/
def IsInclusionMinimalMarkovBlanket {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    [DecidableEq α] (p : PMF (ι → α)) (i : ι) (M : Finset ι) : Prop :=
  IsMarkovBlanket p i M ∧ ∀ B ⊂ M, ¬ IsMarkovBlanket p i B

/-- Definitional unfolding of `IsInclusionMinimalMarkovBlanket`. -/
theorem isInclusionMinimalMarkovBlanket_def {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (p : PMF (ι → α)) (i : ι) (M : Finset ι) :
    IsInclusionMinimalMarkovBlanket p i M =
      (IsMarkovBlanket p i M ∧ ∀ B ⊂ M, ¬ IsMarkovBlanket p i B) := rfl

/-- Characterization of `IsInclusionMinimalMarkovBlanket`. -/
@[simp, grind =]
theorem isInclusionMinimalMarkovBlanket_iff {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (p : PMF (ι → α)) (i : ι) (M : Finset ι) :
    IsInclusionMinimalMarkovBlanket p i M ↔
      IsMarkovBlanket p i M ∧ ∀ B ⊂ M, ¬ IsMarkovBlanket p i B := Iff.rfl

/-- Under strict positivity of `p`, inclusion-minimal Markov blankets coincide with minimum
Markov blankets `IsMinimalMarkovBlanket`. -/
theorem isInclusionMinimalMarkovBlanket_iff_isMinimalMarkovBlanket {ι α : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype α] [DecidableEq α] {p : PMF (ι → α)}
    (hp : ∀ y, 0 < (p y).toReal) (i : ι) (M : Finset ι) :
    IsInclusionMinimalMarkovBlanket p i M ↔ IsMinimalMarkovBlanket p i M := by
  constructor
  · rintro ⟨hMB, hmin⟩
    refine ⟨hMB, fun B hB ↦ ?_⟩
    by_contra hnot
    have hss : M ∩ B ⊂ M :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun h ↦ hnot (h ▸ Finset.inter_subset_right)⟩
    exact hmin (M ∩ B) hss (isMarkovBlanket_inter hp hMB hB)
  · rintro ⟨hMB, hmin⟩
    exact ⟨hMB, fun B hBM hB ↦
      (Finset.ssubset_iff_subset_ne.mp hBM).2 (Finset.Subset.antisymm hBM.subset (hmin B hB))⟩

/-- Counterexample for the fifth source statement discrepancy (`appendix.tex`, Proposition 1):
1. Without strict positivity, inclusion-minimal Markov blankets need not be symmetric across
   variables: on the degenerate distribution from `nonpos_nonunique_minimalMarkovBlanket_witness`,
   `M₀ = {1}` is an inclusion-minimal Markov blanket of `0` (while `0` has no minimum Markov
   blanket) and `M₁ = {2}` is the unique minimal Markov blanket of `1`, so `1 ∈ M₀` holds while
   `0 ∈ M₁` fails.
2. For any strictly positive `p : PMF (Fin 3 → Bool)`, `condSubsetProb p {1} Finset.univ x = 1`
   identically, whereas Bayes' rule writes
   `condSubsetProb p {0, 1} {2} x / condSubsetProb p {1} {2} x = condSubsetProb p {0} {1, 2} x`. -/
theorem errata5_markovBlanket_counterexample :
    (∃ (p : PMF (Fin 3 → Bool)) (M₀ M₁ : Finset (Fin 3)),
      IsInclusionMinimalMarkovBlanket p 0 M₀ ∧
      IsInclusionMinimalMarkovBlanket p 1 M₁ ∧
      IsMinimalMarkovBlanket p 1 M₁ ∧
      (¬ ∃ M, IsMinimalMarkovBlanket p 0 M) ∧
      (1 : Fin 3) ∈ M₀ ∧ ¬ ((0 : Fin 3) ∈ M₁)) ∧
    (∀ (p : PMF (Fin 3 → Bool)), (∀ x : Fin 3 → Bool, 0 < (p x).toReal) →
      ∀ x : Fin 3 → Bool,
        condSubsetProb p {1} Finset.univ x = 1 ∧
        condSubsetProb p {0, 1} {2} x / condSubsetProb p {1} {2} x =
          condSubsetProb p {0} {1, 2} x) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨p, hMB01, _, hnMB0, hnoMin0, hMin12⟩ :=
      nonpos_nonunique_minimalMarkovBlanket_witness
    have hInc01 : IsInclusionMinimalMarkovBlanket p 0 {1} := by
      refine ⟨hMB01, fun B hB hMB ↦ ?_⟩
      obtain rfl : B = ∅ := Finset.eq_empty_of_ssubset_singleton hB
      exact hnMB0 hMB
    have hInc12 : IsInclusionMinimalMarkovBlanket p 1 {2} :=
      ⟨hMin12.1, fun B hBM hB ↦
        (Finset.ssubset_iff_subset_ne.mp hBM).2
          (Finset.Subset.antisymm hBM.subset (hMin12.2 B hB))⟩
    exact ⟨p, {1}, {2}, hInc01, hInc12, hMin12, hnoMin0, by decide, by decide⟩
  · intro p hp x
    have huniv : ({1} : Finset (Fin 3)) ∪ Finset.univ = Finset.univ :=
      Finset.union_eq_right.mpr (Finset.subset_univ {1})
    have h1 : condSubsetProb p {1} Finset.univ x = 1 := by
      rw [condSubsetProb_def, huniv, div_self (subsetEventProb_pos hp Finset.univ x).ne']
    have h012 : ({0, 1} : Finset (Fin 3)) ∪ {2} = {0, 1, 2} := by decide
    have h12 : ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} := by decide
    have h0_12 : ({0} : Finset (Fin 3)) ∪ {1, 2} = {0, 1, 2} := by decide
    have hbayes :
        condSubsetProb p {0, 1} {2} x / condSubsetProb p {1} {2} x =
          condSubsetProb p {0} {1, 2} x := by
      rw [condSubsetProb_def, condSubsetProb_def, condSubsetProb_def, h012, h12, h0_12]
      field_simp [(subsetEventProb_pos hp {2} x).ne', (subsetEventProb_pos hp {1, 2} x).ne']
    exact ⟨h1, hbayes⟩

private lemma fin3_vec_eq_iff (a b c d e f : Bool) :
    (![a, b, c] : Fin 3 → Bool) = ![d, e, f] ↔ (a = d ∧ b = e ∧ c = f) :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
    fun ⟨h0, h1, h2⟩ ↦ by subst h0 h1 h2; rfl⟩

private lemma diag_fin3_toReal (x : Fin 3 → Bool) :
    (((PMF.uniformFintype Bool).map (fun b (_ : Fin 3) ↦ b)) x).toReal =
      if (x 0 == x 1) && (x 1 == x 2) then 1 / 2 else 0 := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
  have ht : (fun _ : Fin 3 ↦ true) = ![true, true, true] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have hf : (fun _ : Fin 3 ↦ false) = ![false, false, false] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [hx, ht, hf]
  simp only [fin3_vec_eq_iff, PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num

private lemma diag_fin3_subsetEventProb (S : Finset (Fin 3)) (b0 b1 b2 : Bool) :
    subsetEventProb ((PMF.uniformFintype Bool).map (fun b (_ : Fin 3) ↦ b)) S ![b0, b1, b2] =
      ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
        if (∀ i ∈ S, (![a0, a1, a2] : Fin 3 → Bool) i = (![b0, b1, b2] : Fin 3 → Bool) i)
        then (if (a0 == a1) && (a1 == a2) then (1 / 2 : ℝ) else 0) else 0 := by
  have h1 :
      (∑ y : Fin 3 → Bool,
          if (∀ i ∈ S, y i = (![b0, b1, b2] : Fin 3 → Bool) i)
          then (((PMF.uniformFintype Bool).map (fun b (_ : Fin 3) ↦ b)) y).toReal else 0) =
        ∑ a0 : Bool, ∑ a1 : Bool, ∑ a2 : Bool,
          if (∀ i ∈ S, (![a0, a1, a2] : Fin 3 → Bool) i = (![b0, b1, b2] : Fin 3 → Bool) i)
          then (if (a0 == a1) && (a1 == a2) then (1 / 2 : ℝ) else 0) else 0 := by
    rw [sum_fin3_bool_local]
    simp_rw [diag_fin3_toReal]
    rfl
  rw [subsetEventProb_def, ← h1]
  refine Finset.sum_congr (Finset.ext fun _ ↦ by simp) fun y _ ↦ ?_
  by_cases h : ∀ i ∈ S, y i = (![b0, b1, b2] : Fin 3 → Bool) i <;> simp [h]

/-- Three-bit diagonal distribution counterexample ($X_0 = X_1 = X_2 \sim \mathrm{Bernoulli}(1/2)$):
`{1}` is an inclusion-minimal Markov blanket of `0` and `{2}` is an inclusion-minimal Markov
blanket of `1`, so `1 ∈ {1}` holds while `0 ∈ {2}` fails. -/
theorem errata5_diagonal_markovBlanket_counterexample :
    let p : PMF (Fin 3 → Bool) := (PMF.uniformFintype Bool).map (fun b (_ : Fin 3) ↦ b)
    IsInclusionMinimalMarkovBlanket p 0 {1} ∧
      IsInclusionMinimalMarkovBlanket p 1 {2} ∧
      (1 : Fin 3) ∈ ({1} : Finset (Fin 3)) ∧
      ¬ ((0 : Fin 3) ∈ ({2} : Finset (Fin 3))) := by
  intro p
  have hMB01 : IsMarkovBlanket p 0 {1} := by
    refine ⟨by decide, fun S h0S hdisj x ↦ ?_⟩
    have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
    have hS : S ⊆ {2} := fun m hm ↦ by
      fin_cases m
      · exact absurd hm h0S
      · exact absurd (Finset.mem_singleton_self 1) (Finset.disjoint_left.mp hdisj hm)
      · exact Finset.mem_singleton_self 2
    rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
    · have hins : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := rfl
      dsimp only [p]
      simp only [hins, condSubsetProb_def, Finset.empty_union]
      rw [hx]
      simp_rw [diag_fin3_subsetEventProb, Fintype.sum_bool]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
    · have hu012 : ({0, 2} : Finset (Fin 3)) ∪ {1} = {0, 1, 2} := by decide
      have hu01 : ({0} : Finset (Fin 3)) ∪ {1} = {0, 1} := by decide
      have hu21 : ({2} : Finset (Fin 3)) ∪ {1} = {1, 2} := by decide
      dsimp only [p]
      simp only [condSubsetProb_def, hu012, hu01, hu21]
      rw [hx]
      simp_rw [diag_fin3_subsetEventProb, Fintype.sum_bool]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
  have hnMB0 : ¬ IsMarkovBlanket p 0 ∅ := by
    intro h
    have hspec := h.2 {1} (by decide) (Finset.disjoint_empty_right _) ![true, true, true]
    dsimp only [p] at hspec
    simp only [condSubsetProb_def, Finset.union_empty] at hspec
    simp_rw [diag_fin3_subsetEventProb, Fintype.sum_bool] at hspec
    norm_num at hspec
  have hMB12 : IsMarkovBlanket p 1 {2} := by
    refine ⟨by decide, fun S h1S hdisj x ↦ ?_⟩
    have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
    have hS : S ⊆ {0} := fun m hm ↦ by
      fin_cases m
      · exact Finset.mem_singleton_self 0
      · exact absurd hm h1S
      · exact absurd (Finset.mem_singleton_self 2) (Finset.disjoint_left.mp hdisj hm)
    rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
    · have hins : insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} := rfl
      dsimp only [p]
      simp only [hins, condSubsetProb_def, Finset.empty_union]
      rw [hx]
      simp_rw [diag_fin3_subsetEventProb, Fintype.sum_bool]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
    · have hins : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
      have hu012 : ({0, 1} : Finset (Fin 3)) ∪ {2} = {0, 1, 2} := by decide
      have hu12 : ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} := by decide
      have hu02 : ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} := by decide
      dsimp only [p]
      simp only [hins, condSubsetProb_def, hu012, hu12, hu02]
      rw [hx]
      simp_rw [diag_fin3_subsetEventProb, Fintype.sum_bool]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
  have hnMB1 : ¬ IsMarkovBlanket p 1 ∅ := by
    intro h
    have hspec := h.2 {2} (by decide) (Finset.disjoint_empty_right _) ![true, true, true]
    dsimp only [p] at hspec
    simp only [condSubsetProb_def, Finset.union_empty] at hspec
    simp_rw [diag_fin3_subsetEventProb, Fintype.sum_bool] at hspec
    norm_num at hspec
  refine ⟨⟨hMB01, fun B hB hMB ↦ ?_⟩, ⟨hMB12, fun B hB hMB ↦ ?_⟩, by decide, by decide⟩
  · obtain rfl : B = ∅ := Finset.eq_empty_of_ssubset_singleton hB
    exact hnMB0 hMB
  · obtain rfl : B = ∅ := Finset.eq_empty_of_ssubset_singleton hB
    exact hnMB1 hMB

/-- Because `IsMinimalMarkovBlanket` requires a *minimum* (least) Markov blanket contained in
every Markov blanket, any pair of variables on `Fin 3 → Bool` that both possess a minimum Markov
blanket automatically satisfy `1 ∈ M₀ → 0 ∈ M₁` even without strict positivity. -/
theorem not_exists_minimum_markovBlanket_asymm_fin3 :
    ¬ ∃ (p : PMF (Fin 3 → Bool)) (M₀ M₁ : Finset (Fin 3)),
      IsMinimalMarkovBlanket p 0 M₀ ∧ IsMinimalMarkovBlanket p 1 M₁ ∧
      (1 : Fin 3) ∈ M₀ ∧ ¬ ((0 : Fin 3) ∈ M₁) := by
  rintro ⟨p, M₀, M₁, hM₀, hM₁, h1M₀, h0M₁⟩
  have h1M₁ : (1 : Fin 3) ∉ M₁ := hM₁.1.notMem
  have hM₁_sub : M₁ ⊆ {2} := fun m hm ↦ by
    fin_cases m
    · exact absurd hm h0M₁
    · exact absurd hm h1M₁
    · exact Finset.mem_singleton_self 2
  have hMB12 : IsMarkovBlanket p 1 {2} := by
    rcases Finset.subset_singleton_iff.mp hM₁_sub with rfl | rfl
    · refine ⟨by decide, fun S h1S hdisj x ↦ ?_⟩
      have hS : S ⊆ {0} := fun m hm ↦ by
        fin_cases m
        · exact Finset.mem_singleton_self 0
        · exact absurd hm h1S
        · exact absurd (Finset.mem_singleton_self 2) (Finset.disjoint_left.mp hdisj hm)
      rcases Finset.subset_singleton_iff.mp hS with rfl | rfl
      · have hins : insert (1 : Fin 3) (∅ : Finset (Fin 3)) = {1} := rfl
        simp only [hins, condSubsetProb_def, Finset.empty_union]
        by_cases hz : subsetEventProb p {2} x = 0
        · have h12z : subsetEventProb p ({1} ∪ {2}) x = 0 :=
            le_antisymm ((subsetEventProb_mono p Finset.subset_union_right x).trans_eq hz)
              (subsetEventProb_nonneg p _ x)
          rw [hz, h12z, zero_div, zero_mul]
        · rw [div_self hz, mul_one]
      · have h102 := hM₁.1.2 {0, 2} (by decide) (Finset.disjoint_empty_right _) x
        have h12 := hM₁.1.2 {2} (by decide) (Finset.disjoint_empty_right _) x
        have hi102 : insert (1 : Fin 3) ({0, 2} : Finset (Fin 3)) = {0, 1, 2} := by decide
        simp only [hi102, condSubsetProb_def, Finset.union_empty, subsetEventProb_empty,
          div_one] at h102
        simp only [condSubsetProb_def, Finset.union_empty, subsetEventProb_empty,
          div_one] at h12
        have hi10 : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
        have hu012 : ({0, 1} : Finset (Fin 3)) ∪ {2} = {0, 1, 2} := by decide
        have hu12 : ({1} : Finset (Fin 3)) ∪ {2} = {1, 2} := by decide
        have hu02 : ({0} : Finset (Fin 3)) ∪ {2} = {0, 2} := by decide
        simp only [hi10, condSubsetProb_def, hu012, hu12, hu02]
        rw [h102, h12]
        by_cases hz : subsetEventProb p {2} x = 0
        · simp [hz]
        · field_simp [hz]
    · exact hM₁.1
  have hcompl : ({2} : Finset (Fin 3)) = Finset.univ \ {1, 0} := by decide
  have hMB02 : IsMarkovBlanket p 0 {2} := by
    rw [hcompl] at hMB12 ⊢
    exact (isMarkovBlanket_compl_pair_iff p (by decide : (1 : Fin 3) ≠ 0)).mp hMB12
  exact absurd (hM₀.2 {2} hMB02 h1M₀) (by decide)

/-- Repaired symmetry of minimal Markov blankets under strict positivity
(`minimalMarkovBlanket_symm`), stated for strictly positive distributions on `Fin 3 → Bool`. -/
theorem errata5_markovBlanket_repaired :
    ∀ (p : PMF (Fin 3 → Bool)), (∀ y : Fin 3 → Bool, 0 < (p y).toReal) →
      ∀ {i j : Fin 3}, i ≠ j → ∀ {M_i M_j : Finset (Fin 3)},
        IsMinimalMarkovBlanket p i M_i → IsMinimalMarkovBlanket p j M_j →
          (j ∈ M_i ↔ i ∈ M_j) :=
  fun _ hp _ _ hij _ _ hMi hMj ↦ minimalMarkovBlanket_symm hp hij hMi hMj

end Erratum5

end Papers.arxiv_2205_04440

end
