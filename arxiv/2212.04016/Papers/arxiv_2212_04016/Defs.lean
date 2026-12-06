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

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Core Definitions for Quantum-Inspired Approximations to CSPs (`arXiv:2212.04016`)

This module defines the pseudo-Boolean and propositional carriers for S. Andrew Lanham,
*Quantum-Inspired Approximations to Constraint Satisfaction Problems* (`arXiv:2212.04016`),
bridging `CslibFrontier.Foundations.BooleanAnalysis.Fourier` (`Cslib.BitString.signVal`,
`Cslib.BitString.chi`, `Cslib.BitString.fourierCoeff`) with
`CslibFrontier.Logics.Propositional.CNF` (`Cslib.Logic.PL.Clause`, `Cslib.Logic.PL.CNF`).

## Convention bridging `{-1, 1}^n` spins and Boolean truth values

In `Cslib.BitString`, `signVal false = 1` and `signVal true = -1` so that XOR maps to
multiplication and `chi ℝ S s = ∏ i ∈ S, signVal (s i)`. To match Section 2 of
`main.tex` (`eq:inv_ind`, `eq:bias1`, `eq:ell2bias`), a spin
configuration `s : ι → Bool` encodes the `±1` coordinate vector `i ↦ signVal (s i)`, while the
corresponding truth assignment in `Cslib.Logic.PL.CNF` is `truthOfSpin s := fun i ↦ !s i`
(so spin `+1` corresponds to `true` and spin `-1` corresponds to `false`).

## Main definitions

- `Papers.arxiv_2212_04016.truthOfSpin`, `Papers.arxiv_2212_04016.spinOfTruth`: involutive
  bijection between spin configurations and Boolean truth assignments.
- `Papers.arxiv_2212_04016.clauseVars`, `Papers.arxiv_2212_04016.clauseSign`,
  `Papers.arxiv_2212_04016.IsSimpleClause`, `Papers.arxiv_2212_04016.IsProperKClause`,
  `Papers.arxiv_2212_04016.IsProperKCNF`: proper `k`-CNF clauses and formulas.
- `Papers.arxiv_2212_04016.clauseIndicator`: clause complement indicator `k_m`
  (`main.tex:85`, Eq. `eq:inv_ind`).
- `Papers.arxiv_2212_04016.oracleFn`, `Papers.arxiv_2212_04016.solutionSet`,
  `Papers.arxiv_2212_04016.oraclePMF`: oracle function `ω` (`main.tex:92`) and its uniform PMF.
- `Papers.arxiv_2212_04016.fourierSupport`, `Papers.arxiv_2212_04016.hadamardProd`,
  `Papers.arxiv_2212_04016.clauseProd`, `Papers.arxiv_2212_04016.firstOrderCols`,
  `Papers.arxiv_2212_04016.pairOrderCols`: Fourier support, Hadamard products, and matrix columns.
- `Papers.arxiv_2212_04016.condBit`, `Papers.arxiv_2212_04016.singleBitFn`,
  `Papers.arxiv_2212_04016.bias1`, `Papers.arxiv_2212_04016.bias2Norm`,
  `Papers.arxiv_2212_04016.bias2Eucl`, `Papers.arxiv_2212_04016.IsPosHomogeneousBias`,
  `Papers.arxiv_2212_04016.IsMassConsistentBias`: bit conditioning and partition bias measures
  (`main.tex:109-125`, Eqs. `eq:bias1`, `eq:ell2bias`).
-/

public section

namespace Papers.arxiv_2212_04016

open Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

/-! ### Spin configurations and Boolean truth assignments -/

/-- Truth assignment induced by a spin configuration `s : ι → Bool`: spin `+1` (`s i = false`)
represents `true`, and spin `-1` (`s i = true`) represents `false`. -/
@[nolint defsWithUnderscore]
def truthOfSpin {ι : Type*} (s : ι → Bool) : ι → Bool :=
  fun i ↦ !s i

/-- Spin configuration induced by a Boolean truth assignment `σ : ι → Bool`: `true` maps to
spin `+1` (`false`) and `false` maps to spin `-1` (`true`). -/
@[nolint defsWithUnderscore]
def spinOfTruth {ι : Type*} (σ : ι → Bool) : ι → Bool :=
  fun i ↦ !σ i

/-- Evaluation of `truthOfSpin` at a coordinate `i`. -/
theorem truthOfSpin_apply {ι : Type*} (s : ι → Bool) (i : ι) :
    truthOfSpin s i = !s i := by
  rfl

/-- Evaluation of `spinOfTruth` at a coordinate `i`. -/
theorem spinOfTruth_apply {ι : Type*} (σ : ι → Bool) (i : ι) :
    spinOfTruth σ i = !σ i := by
  rfl

@[simp] theorem truthOfSpin_spinOfTruth {ι : Type*} (σ : ι → Bool) :
    truthOfSpin (spinOfTruth σ) = σ := by
  funext i
  simp [truthOfSpin_apply, spinOfTruth_apply]

@[simp] theorem spinOfTruth_truthOfSpin {ι : Type*} (s : ι → Bool) :
    spinOfTruth (truthOfSpin s) = s := by
  funext i
  simp [truthOfSpin_apply, spinOfTruth_apply]

/-- Spin `+1` (`signVal (s i) = 1`) corresponds to `truthOfSpin s i = true`. -/
theorem signVal_eq_one_iff_truthOfSpin {ι : Type*} (s : ι → Bool) (i : ι) :
    signVal (s i) = 1 ↔ truthOfSpin s i = true := by
  cases h : s i <;> simp [signVal, truthOfSpin_apply, h]
  norm_num

/-- Spin `-1` (`signVal (s i) = -1`) corresponds to `truthOfSpin s i = false`. -/
theorem signVal_eq_neg_one_iff_truthOfSpin {ι : Type*} (s : ι → Bool) (i : ι) :
    signVal (s i) = -1 ↔ truthOfSpin s i = false := by
  cases h : s i <;> simp [signVal, truthOfSpin_apply, h]
  norm_num

/-- Updating a spin coordinate updates the induced truth assignment to the negated bit. -/
theorem truthOfSpin_update {ι : Type*} [DecidableEq ι] (s : ι → Bool) (i : ι) (b : Bool) :
    truthOfSpin (Function.update s i b) = Function.update (truthOfSpin s) i (!b) := by
  funext j
  by_cases h : j = i
  · subst h
    simp [truthOfSpin_apply]
  · simp [truthOfSpin_apply, h]

/-- Flipping spins on a set `T` flips the induced truth assignment on `T`. -/
theorem truthOfSpin_flipOn {ι : Type*} [DecidableEq ι] (T : Finset ι) (s : ι → Bool) :
    truthOfSpin (flipOn T s) = flipOn T (truthOfSpin s) := by
  funext j
  by_cases h : j ∈ T
  · simp [truthOfSpin_apply, flipOn_apply_of_mem h]
  · simp [truthOfSpin_apply, flipOn_apply_of_notMem h]

/-! ### Clauses, literal signs, and proper `k`-CNF formulas -/

/-- The finite set of variables appearing in a propositional clause `c`. -/
@[nolint defsWithUnderscore]
def clauseVars {ι : Type*} [DecidableEq ι] (c : Clause ι) : Finset ι :=
  (c.map Prod.fst).toFinset

/-- Membership in `clauseVars c` means `i` appears with some polarity in `c`. -/
theorem mem_clauseVars_iff {ι : Type*} [DecidableEq ι] {c : Clause ι} {i : ι} :
    i ∈ clauseVars c ↔ ∃ b : Bool, (i, b) ∈ c := by
  simp [clauseVars]

/-- The clause sign coefficient `c_i ∈ {-1, 0, 1}` of `main.tex:86`:
`1` if `x_i` (`(i, true)`) appears in `c`, `-1` if `¬x_i` (`(i, false)`) appears in `c`,
and `0` if neither appears. -/
@[nolint defsWithUnderscore]
def clauseSign {ι : Type*} [DecidableEq ι] (c : Clause ι) (i : ι) : ℝ :=
  if (i, true) ∈ c then 1 else if (i, false) ∈ c then -1 else 0

/-- A clause is *simple* if no variable appears more than once (neither duplicated nor
paired with its negation), ensuring well-defined unique signs `c_i` in `main.tex:86`. -/
@[nolint defsWithUnderscore]
def IsSimpleClause {ι : Type*} (c : Clause ι) : Prop :=
  (c.map Prod.fst).Nodup

/-- A clause is a *proper `k`-clause* if it is simple and contains exactly `k` literals
(`main.tex:80-88`). -/
@[nolint defsWithUnderscore]
def IsProperKClause {ι : Type*} (k : ℕ) (c : Clause ι) : Prop :=
  IsSimpleClause c ∧ c.length = k

/-- A CNF formula is a *proper `k`-CNF formula* if every clause in it is a proper `k`-clause. -/
@[nolint defsWithUnderscore]
def IsProperKCNF {ι : Type*} (k : ℕ) (φ : CNF ι) : Prop :=
  ∀ c ∈ φ, IsProperKClause k c

/-- Characterization of `IsSimpleClause`. -/
theorem isSimpleClause_iff {ι : Type*} {c : Clause ι} :
    IsSimpleClause c ↔ (c.map Prod.fst).Nodup := by
  rfl

/-- Characterization of `IsProperKClause`. -/
theorem isProperKClause_iff {ι : Type*} {k : ℕ} {c : Clause ι} :
    IsProperKClause k c ↔ IsSimpleClause c ∧ c.length = k := by
  rfl

/-- A proper `k`-clause is simple. -/
theorem IsProperKClause.isSimple {ι : Type*} {k : ℕ} {c : Clause ι}
    (hc : IsProperKClause k c) : IsSimpleClause c := by
  exact hc.1

/-- A proper `k`-clause has length `k`. -/
theorem IsProperKClause.length_eq {ι : Type*} {k : ℕ} {c : Clause ι}
    (hc : IsProperKClause k c) : c.length = k := by
  exact hc.2

/-- Characterization of `IsProperKCNF`. -/
theorem isProperKCNF_iff {ι : Type*} {k : ℕ} {φ : CNF ι} :
    IsProperKCNF k φ ↔ ∀ c ∈ φ, IsProperKClause k c := by
  rfl

/-- Every indexed clause of a proper `k`-CNF formula is a proper `k`-clause. -/
theorem IsProperKCNF.get {ι : Type*} {k : ℕ} {φ : CNF ι}
    (hφ : IsProperKCNF k φ) (m : Fin φ.length) :
    IsProperKClause k (φ.get m) :=
  hφ (φ.get m) (List.get_mem φ m)

/-- A simple clause cannot contain both `(i, true)` and `(i, false)`. -/
theorem IsSimpleClause.not_mem_neg {ι : Type*} {c : Clause ι} (hc : IsSimpleClause c)
    {i : ι} {b : Bool} (hb : (i, b) ∈ c) : (i, !b) ∉ c := by
  intro hnb
  have hnd : (c.map Prod.fst).Nodup := hc
  rw [List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst hnd)] at hnd
  have heq := hnd (i, b) hb (i, !b) hnb rfl
  have : b = !b := congrArg Prod.snd heq
  cases b <;> simp at this

/-- For a clause containing `(i, true)`, `clauseSign c i = 1`. -/
theorem clauseSign_of_mem_true {ι : Type*} [DecidableEq ι] {c : Clause ι} {i : ι}
    (h : (i, true) ∈ c) : clauseSign c i = 1 := by
  simp [clauseSign, h]

/-- For a simple clause containing `(i, false)`, `clauseSign c i = -1`. -/
theorem clauseSign_of_mem_false {ι : Type*} [DecidableEq ι] {c : Clause ι}
    (hc : IsSimpleClause c) {i : ι} (h : (i, false) ∈ c) :
    clauseSign c i = -1 := by
  have hnt : (i, true) ∉ c := hc.not_mem_neg h
  simp [clauseSign, h, hnt]

/-- Outside `clauseVars c`, the sign coefficient `clauseSign c i` vanishes. -/
theorem clauseSign_of_notMem_clauseVars {ι : Type*} [DecidableEq ι] {c : Clause ι} {i : ι}
    (hi : i ∉ clauseVars c) : clauseSign c i = 0 := by
  have ht : (i, true) ∉ c := fun h ↦ hi (mem_clauseVars_iff.mpr ⟨true, h⟩)
  have hf : (i, false) ∉ c := fun h ↦ hi (mem_clauseVars_iff.mpr ⟨false, h⟩)
  simp [clauseSign, ht, hf]

/-- On `clauseVars c`, `clauseSign c i` equals `1` or `-1`. -/
theorem clauseSign_eq_one_or_neg_one_of_mem {ι : Type*} [DecidableEq ι] {c : Clause ι}
    {i : ι} (hi : i ∈ clauseVars c) : clauseSign c i = 1 ∨ clauseSign c i = -1 := by
  obtain ⟨b, hb⟩ := mem_clauseVars_iff.mp hi
  by_cases ht : (i, true) ∈ c
  · left
    simp [clauseSign, ht]
  · right
    cases b
    · simp [clauseSign, ht, hb]
    · exact absurd hb ht

/-- On `clauseVars c`, `clauseSign c i` is nonzero. -/
theorem clauseSign_ne_zero_of_mem {ι : Type*} [DecidableEq ι] {c : Clause ι}
    {i : ι} (hi : i ∈ clauseVars c) : clauseSign c i ≠ 0 := by
  rcases clauseSign_eq_one_or_neg_one_of_mem hi with h | h <;> simp [h]

/-- On `clauseVars c`, `clauseSign c i ^ 2 = 1`. -/
theorem clauseSign_sq_of_mem {ι : Type*} [DecidableEq ι] {c : Clause ι}
    {i : ι} (hi : i ∈ clauseVars c) : clauseSign c i ^ 2 = 1 := by
  rcases clauseSign_eq_one_or_neg_one_of_mem hi with h | h <;> simp [h]

/-- For any clause, `clauseSign c i ≠ 0 ↔ i ∈ clauseVars c`. -/
theorem clauseSign_ne_zero_iff {ι : Type*} [DecidableEq ι] {c : Clause ι} {i : ι} :
    clauseSign c i ≠ 0 ↔ i ∈ clauseVars c := by
  constructor
  · intro h
    by_contra hi
    exact h (clauseSign_of_notMem_clauseVars hi)
  · exact clauseSign_ne_zero_of_mem

/-- For a simple clause, `#(clauseVars c) = c.length`. -/
theorem card_clauseVars_of_isSimpleClause {ι : Type*} [DecidableEq ι] {c : Clause ι}
    (hc : IsSimpleClause c) : (clauseVars c).card = c.length := by
  rw [clauseVars, List.toFinset_card_of_nodup hc, List.length_map]

/-- For a proper `k`-clause, `#(clauseVars c) = k`. -/
theorem card_clauseVars_of_isProperKClause {ι : Type*} [DecidableEq ι] {k : ℕ} {c : Clause ι}
    (hc : IsProperKClause k c) : (clauseVars c).card = k := by
  rw [card_clauseVars_of_isSimpleClause hc.1, hc.2]

/-! ### Clause complement indicators and the oracle function -/

/-- Clause complement indicator function `k_m(s) = 2⁻ᵏ ∏_i (1 - c_i s_i)` from
`main.tex:85` (`eq:inv_ind`), returning `1` when clause `c`
is *not* satisfied by `truthOfSpin s` and `0` when it is satisfied (for proper `k`-clauses). -/
@[nolint defsWithUnderscore]
noncomputable def clauseIndicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (c : Clause ι) (s : ι → Bool) : ℝ :=
  (1 / (2 : ℝ) ^ k) * ∏ i : ι, (1 - clauseSign c i * signVal (s i))

/-- The product in `clauseIndicator` restricts to the variables `clauseVars c`. -/
theorem clauseIndicator_eq_prod_clauseVars {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (c : Clause ι) (s : ι → Bool) :
    clauseIndicator k c s =
      (1 / (2 : ℝ) ^ k) * ∏ i ∈ clauseVars c, (1 - clauseSign c i * signVal (s i)) := by
  unfold clauseIndicator
  congr 1
  symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [clauseSign_of_notMem_clauseVars hi, zero_mul, sub_zero]

/-- Oracle function `ω(s) = ∏_{m=0}^{M-1} (1 - k_m(s))` from
`main.tex:92`, which is `1` on satisfying spin configurations
and `0` elsewhere (for proper `k`-CNF formulas). -/
@[nolint defsWithUnderscore]
noncomputable def oracleFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (s : ι → Bool) : ℝ :=
  ∏ m : Fin φ.length, (1 - clauseIndicator k (φ.get m) s)

/-- Evaluation of `oracleFn` as the product of `1 - k_m(s)`. -/
theorem oracleFn_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (s : ι → Bool) :
    oracleFn k φ s = ∏ m : Fin φ.length, (1 - clauseIndicator k (φ.get m) s) := by
  rfl

/-- The finite set of spin configurations `s` whose truth assignment satisfies `φ`. -/
@[nolint defsWithUnderscore]
def solutionSet {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : CNF ι) : Finset (ι → Bool) :=
  Finset.univ.filter fun s ↦ φ.eval (truthOfSpin s) = true

/-- Membership in `solutionSet φ`. -/
@[simp] theorem mem_solutionSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : CNF ι} {s : ι → Bool} :
    s ∈ solutionSet φ ↔ φ.eval (truthOfSpin s) = true := by
  simp [solutionSet]

/-- `solutionSet φ` is nonempty if and only if `φ` is satisfiable. -/
theorem solutionSet_nonempty_iff_satisfiable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {φ : CNF ι} :
    (solutionSet φ).Nonempty ↔ φ.Satisfiable := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨truthOfSpin s, mem_solutionSet_iff.mp hs⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨spinOfTruth σ, mem_solutionSet_iff.mpr ?_⟩
    simpa using hσ

/-- The normalized oracle distribution `ω(s) / ∑_t ω(t)` from `main.tex:94`, equal to the
uniform probability mass function over satisfying assignments when `φ` is satisfiable. -/
@[nolint defsWithUnderscore]
noncomputable def oraclePMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (s : ι → Bool) : ℝ :=
  oracleFn k φ s / ∑ t : ι → Bool, oracleFn k φ t

/-- Evaluation of `oraclePMF` as `oracleFn` divided by total mass. -/
theorem oraclePMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (s : ι → Bool) :
    oraclePMF k φ s = oracleFn k φ s / ∑ t : ι → Bool, oracleFn k φ t := by
  rfl

/-- The Fourier support `{S ⊆ ι | f̂(S) ≠ 0}` of a pseudo-Boolean function `f`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierSupport {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) : Finset (Finset ι) := by
  classical
  exact Finset.univ.filter fun S ↦ fourierCoeff f S ≠ 0

/-- Membership in `fourierSupport f`. -/
@[simp] theorem mem_fourierSupport_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → ℝ} {S : Finset ι} :
    S ∈ fourierSupport f ↔ fourierCoeff f S ≠ 0 := by
  classical
  simp [fourierSupport]

/-! ### Hadamard products and approximation column families -/

/-- Pointwise (Hadamard) product `(f ⊙ g)(x) = f(x) g(x)` (`main.tex:162`). -/
@[nolint defsWithUnderscore]
def hadamardProd {α : Type*} (f g : α → ℝ) : α → ℝ :=
  fun x ↦ f x * g x

/-- Pointwise evaluation of `hadamardProd`. -/
theorem hadamardProd_apply {α : Type*} (f g : α → ℝ) (x : α) :
    hadamardProd f g x = f x * g x := by
  rfl

/-- Higher-order Hadamard product `∏_{m ∈ I} k_m` of clause indicators indexed by `I`. -/
@[nolint defsWithUnderscore]
noncomputable def clauseProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (I : Finset (Fin φ.length)) (s : ι → Bool) : ℝ :=
  ∏ m ∈ I, clauseIndicator k (φ.get m) s

/-- Evaluation of `clauseProd` as a product over `I`. -/
theorem clauseProd_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (I : Finset (Fin φ.length)) (s : ι → Bool) :
    clauseProd k φ I s = ∏ m ∈ I, clauseIndicator k (φ.get m) s := by
  rfl

@[simp] theorem clauseProd_empty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (s : ι → Bool) :
    clauseProd k φ ∅ s = 1 := by
  simp [clauseProd]

@[simp] theorem clauseProd_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (m : Fin φ.length) (s : ι → Bool) :
    clauseProd k φ {m} s = clauseIndicator k (φ.get m) s := by
  simp [clauseProd]

/-- First-order column family of the approximation matrix `A` (`main.tex:141, 157`):
column `0` is the all-`1`s constant function and column `m.succ` is `k_m`. -/
@[nolint defsWithUnderscore]
noncomputable def firstOrderCols {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) : Fin (φ.length + 1) → (ι → Bool) → ℝ :=
  Fin.cases (fun _ ↦ 1) (fun m ↦ clauseIndicator k (φ.get m))

@[simp] theorem firstOrderCols_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (s : ι → Bool) :
    firstOrderCols k φ 0 s = 1 := by
  rfl

@[simp] theorem firstOrderCols_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (m : Fin φ.length) (s : ι → Bool) :
    firstOrderCols k φ m.succ s = clauseIndicator k (φ.get m) s := by
  rfl

/-- Second-order refined column family extending `firstOrderCols` with Hadamard products
`k_i ⊙ k_j` for `(i, j) ∈ pairs` (`main.tex:162, 182-186`). -/
@[nolint defsWithUnderscore]
noncomputable def pairOrderCols {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (pairs : Finset (Fin φ.length × Fin φ.length)) :
    (Fin (φ.length + 1) ⊕ {p // p ∈ pairs}) → (ι → Bool) → ℝ :=
  Sum.elim (firstOrderCols k φ)
    (fun p ↦ hadamardProd (clauseIndicator k (φ.get p.1.1))
      (clauseIndicator k (φ.get p.1.2)))

@[simp] theorem pairOrderCols_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (pairs : Finset (Fin φ.length × Fin φ.length))
    (j : Fin (φ.length + 1)) :
    pairOrderCols k φ pairs (Sum.inl j) = firstOrderCols k φ j := by
  rfl

@[simp] theorem pairOrderCols_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (φ : CNF ι) (pairs : Finset (Fin φ.length × Fin φ.length))
    (p : {p // p ∈ pairs}) :
    pairOrderCols k φ pairs (Sum.inr p) =
      hadamardProd (clauseIndicator k (φ.get p.1.1)) (clauseIndicator k (φ.get p.1.2)) := by
  rfl

/-! ### Bit conditioning and partition bias measures -/

/-- Conditioning a pseudo-Boolean function `f` on coordinate `i` taking spin `signVal b`
(`b = false` for `s_i = +1`, `b = true` for `s_i = -1`), represented on `ι → Bool` by
fixing coordinate `i` to `b` (`main.tex:108, 225, 234`). -/
@[nolint defsWithUnderscore]
def condBit {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) (b : Bool) : (ι → Bool) → ℝ :=
  fun s ↦ f (Function.update s i b)

/-- Pointwise evaluation of `condBit`. -/
theorem condBit_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) (b : Bool) (s : ι → Bool) :
    condBit f i b s = f (Function.update s i b) := by
  rfl

/-- Conditioning commutes with scalar multiplication. -/
theorem condBit_const_mul {ι : Type*} [DecidableEq ι]
    (c : ℝ) (f : (ι → Bool) → ℝ) (i : ι) (b : Bool) :
    condBit (fun s ↦ c * f s) i b = fun s ↦ c * condBit f i b s := by
  rfl

/-- Conditioning preserves pointwise nonnegativity. -/
theorem condBit_nonneg {ι : Type*} [DecidableEq ι]
    {f : (ι → Bool) → ℝ} (hf : ∀ s, 0 ≤ f s) (i : ι) (b : Bool) (s : ι → Bool) :
    0 ≤ condBit f i b s :=
  hf (Function.update s i b)

/-- Single-bit linear function `e_i(s) = s_i` from `main.tex:114`. -/
@[nolint defsWithUnderscore]
def singleBitFn {ι : Type*} (i : ι) (s : ι → Bool) : ℝ :=
  signVal (s i)

/-- Pointwise evaluation of `singleBitFn`. -/
theorem singleBitFn_apply {ι : Type*} (i : ι) (s : ι → Bool) :
    singleBitFn i s = signVal (s i) := by
  rfl

/-- First-order bit bias `β_i(f) = ∑_{s : s_i = 1} f(s) - ∑_{s : s_i = -1} f(s)` from
`main.tex:111` (`eq:bias1`). -/
@[nolint defsWithUnderscore]
def bias1 {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s) -
    (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s)

/-- Evaluation of `bias1` as difference of slice sums. -/
theorem bias1_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) :
    bias1 f i =
      (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s) -
        (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s) := by
  rfl

/-- Normalized `L²` partition bias `B_{2,i}(f) = 𝔼[(f | s_i = 1)²] - 𝔼[(f | s_i = -1)²]`
matching `main.tex:121-125` (`eq:ell2bias` under the
Boolean-analysis `L²` norm so Parseval holds without an extra `2^{n-1}` factor). -/
@[nolint defsWithUnderscore]
noncomputable def bias2Norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  (𝔼 s : ι → Bool, condBit f i false s ^ 2) - (𝔼 s : ι → Bool, condBit f i true s ^ 2)

/-- Evaluation of `bias2Norm` as difference of conditional expectations. -/
theorem bias2Norm_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) :
    bias2Norm f i =
      (𝔼 s : ι → Bool, condBit f i false s ^ 2) - (𝔼 s : ι → Bool, condBit f i true s ^ 2) := by
  rfl

/-- Unnormalized Euclidean `ℓ₂²` partition bias
`∑_{s : s_i = 1} f(s)² - ∑_{s : s_i = -1} f(s)²` (`main.tex:124` under Euclidean sum-of-squares),
which equals `2^(|ι| - 1) * bias2Norm f i`. -/
@[nolint defsWithUnderscore]
def bias2Eucl {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) : ℝ :=
  (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s ^ 2) -
    (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s ^ 2)

/-- Evaluation of `bias2Eucl` as difference of squared slice sums. -/
theorem bias2Eucl_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) (i : ι) :
    bias2Eucl f i =
      (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s ^ 2) -
        (∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s ^ 2) := by
  rfl

/-- A bias functional `B` is positively homogeneous of degree `d` if scaling `f` by `c > 0`
scales `B f i` by `c ^ d` (holding with `d = 1` for `bias1` and `d = 2` for `bias2Norm` /
`bias2Eucl`). -/
@[nolint defsWithUnderscore]
def IsPosHomogeneousBias {ι : Type*} (d : ℕ) (B : ((ι → Bool) → ℝ) → ι → ℝ) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ (f : (ι → Bool) → ℝ) (i : ι),
    B (fun s ↦ c * f s) i = c ^ d * B f i

/-- Characterization of `IsPosHomogeneousBias`. -/
theorem isPosHomogeneousBias_iff {ι : Type*} {d : ℕ} {B : ((ι → Bool) → ℝ) → ι → ℝ} :
    IsPosHomogeneousBias d B ↔
      ∀ (c : ℝ), 0 < c → ∀ (f : (ι → Bool) → ℝ) (i : ι),
        B (fun s ↦ c * f s) i = c ^ d * B f i := by
  rfl

/-- A bias functional `B` is *mass-consistent* if, for every nonnegative function `f` with
positive total mass, `B f i > 0` guarantees positive mass on the `s_i = +1` slice and
`B f i ≤ 0` guarantees positive mass on the `s_i = -1` slice. -/
@[nolint defsWithUnderscore]
def IsMassConsistentBias {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ((ι → Bool) → ℝ) → ι → ℝ) : Prop :=
  ∀ (f : (ι → Bool) → ℝ), (∀ s, 0 ≤ f s) → 0 < ∑ s : ι → Bool, f s → ∀ i : ι,
    (0 < B f i → 0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s) ∧
    (B f i ≤ 0 → 0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s)

/-- Characterization of `IsMassConsistentBias`. -/
theorem isMassConsistentBias_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : ((ι → Bool) → ℝ) → ι → ℝ} :
    IsMassConsistentBias B ↔
      ∀ (f : (ι → Bool) → ℝ), (∀ s, 0 ≤ f s) → 0 < ∑ s : ι → Bool, f s → ∀ i : ι,
        (0 < B f i → 0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = false), f s) ∧
        (B f i ≤ 0 → 0 < ∑ s ∈ Finset.univ.filter (fun s : ι → Bool ↦ s i = true), f s) := by
  rfl

/-- Output of the incomplete **AmplificationSAT** solver (`main.tex:166-195, 282`):
either a verified satisfying spin configuration (`sat`) or the final candidate at timeout
(`timeout`). -/
inductive SolverResult (ι : Type*)
  | sat (config : ι → Bool) : SolverResult ι
  | timeout (lastConfig : ι → Bool) : SolverResult ι

end Papers.arxiv_2212_04016
