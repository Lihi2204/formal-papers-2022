module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jason P. Bell and Jeffrey Shallit, "Counterexamples to a Conjecture of Dombi in Additive Number
Theory", arXiv:2212.12473 (2022), https://arxiv.org/abs/2212.12473. Original paper copyright (c)
2022 Jason P. Bell and Jeffrey Shallit, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Computability.AutomaticSequence.RegularSequence
public import PaperLib.Computability.AutomaticSequence.SparseDichotomy
public import Papers.arxiv_2212_12473.GeneralConstruction

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Automatic Sets, Regular Composition Differences, and Census Dichotomy (arXiv:2212.12473)

This module formalizes the automatic-sequence and `b`-regularity theory for ordered
`k`-composition counts and their first differences from Section 3 of Jason P. Bell and Jeffrey
Shallit, *"Counterexamples to a Conjecture of Dombi in Additive Number Theory"*
(`arXiv:2212.12473`), inside `namespace Papers.arxiv_2212_12473`:

1. **`b`-regularity and logarithmic-time linear representations**: when `A ⊆ ℕ` is `b`-automatic
   (`2 ≤ b`), both the integer-valued `k`-composition sequence `n ↦ (Set.compCount k A n : ℤ)`
   and its first difference `compCountDiff k A` are `b`-regular (`TauCeti.IsRegularSeq`),
   admitting a linear representation `L : TauCeti.LinearRep b m ℤ` evaluating `compCountDiff`
   via the matrix product `(L.init ᵥ* (z.map L.step).prod) ⬝ᵥ L.out` on base-`b` digit words `z` of
   length at most `Nat.log b n + 1`.
2. **Semigroup-trick automaticity**: if `A` is `b`-automatic (`2 ≤ b`) and `compCountDiff k A`
   takes only finitely many values, then `compCountDiff k A` is `b`-automatic.
3. **Bell–Hare–Shallit census dichotomy and automatic forbidden sets**: every `b`-automatic set
   `F ⊆ ℕ` (`2 ≤ b`) satisfies either `F.natCount n = O((Real.log n) ^ c)` or
   `(n : ℝ) ^ d ≤ F.natCount n` infinitely often for some `d > 0`, and for a finite-state Boolean
   `DFAO` recognizing `F` MSD-first, the two mutually exclusive alternatives are characterized and
   computably decided by `TauCeti.DFAO.IsSparse`.
4. **Eventual strict monotonicity and refutation of Dombi's conjecture**: any set `F ⊆ ℕ` with
   `F.natCount n = O((Real.log n) ^ c)` satisfies `F.natCount n = o(n ^ (1 / 4))`, yielding
   eventual strict monotonicity of `Set.compCount k (Set.univ \ F)` for all `k ≥ 3` and refuting
   `DombiConjecture` whenever `F` is also infinite (in particular, when `F` is infinite and
   recognized by a sparse finite-state `DFAO`).
5. **Non-vacuity and separating witnesses**: concrete instantiations on `{2 ^ k | k : ℕ}` (sparse
   automatic counterexample) and `{n : ℕ | Even n}` (dense automatic witness).

## Main declarations

- `isRegularSeq_compCount`, `isRegularSeq_compCountDiff`,
  `exists_linearRep_compCountDiff_eval_digits`: `b`-regularity of composition counts and their
  differences, with explicit matrix-product evaluation on canonical digits of length
  `≤ Nat.log b n + 1`.
- `isAutomatic_compCountDiff_of_finite_range`: semigroup-trick automaticity of finite-range
  composition difference sequences.
- `natCount_dichotomy_of_isAutomatic`, `dfao_sparse_dichotomy`,
  `decidableNatCountIsBigOLogPow`, `decidableFrequentlyRpowLeNatCount`:
  Bell–Hare–Shallit census dichotomy and computable DFAO decision procedures.
- `eventually_strictMono_compCount_compl_of_isBigO_log_pow`,
  `eventually_strictMono_compCount_compl_of_isSparse_dfao`,
  `not_dombiConjecture_of_infinite_isBigO_log_pow`,
  `not_dombiConjecture_of_infinite_isSparse_dfao`: eventual strict monotonicity and
  automatic-set refutation criteria for `DombiConjecture`.
- `isRegularSeq_compCountDiff_compl_powTwoSet`,
  `eventually_strictMono_compCount_compl_powTwoSet`,
  `not_dombiConjecture_of_powTwoMsdDFAO`, `not_isBigO_log_natCount_evenSet`: non-vacuity
  and separating witnesses.

## Source correspondence

Corresponds to Section 3 (lines 214–276) of `main.tex`
(`arXiv:2212.12473`):

- Lines 216–240 (`b`-regularity and matrix-product evaluation in `O(log n)` steps):
  `isRegularSeq_compCount`, `isRegularSeq_compCountDiff`,
  `exists_linearRep_compCountDiff_eval_digits`
- Lines 262–265 (finite-range semigroup trick): `isAutomatic_compCountDiff_of_finite_range`
- Lines 267–272 (Bell–Hare–Shallit dichotomy and decidability):
  `natCount_dichotomy_of_isAutomatic`, `dfao_sparse_dichotomy`,
  `decidableNatCountIsBigOLogPow`, `decidableFrequentlyRpowLeNatCount`
- Lines 273–275 (polylogarithmic forbidden sets give eventual strict monotonicity for `k ≥ 3`):
  `eventually_strictMono_compCount_compl_of_isBigO_log_pow`,
  `eventually_strictMono_compCount_compl_of_isSparse_dfao`,
  `not_dombiConjecture_of_infinite_isBigO_log_pow`,
  `not_dombiConjecture_of_infinite_isSparse_dfao`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_12473

open Set Matrix TauCeti

/-! ### 1. Regularity and linear representations of composition difference sequences -/

section RegularComposition

/-- If `A ⊆ ℕ` is `b`-automatic (`2 ≤ b`), then for every `k : ℕ` the integer-valued
`k`-composition count `n ↦ (Set.compCount k A n : ℤ)` is `b`-regular. -/
theorem isRegularSeq_compCount {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ) {A : Set ℕ}
    [DecidablePred (· ∈ A)] (hA : TauCeti.IsAutomatic b fun n ↦ decide (n ∈ A)) :
    TauCeti.IsRegularSeq b fun n ↦ (compCount k A n : ℤ) := by
  let x : ℕ → ℤ := fun j ↦ if j ∈ A then 1 else 0
  have hx_auto : TauCeti.IsAutomatic b x := by
    simpa [x] using hA.map fun c : Bool ↦ if c then (1 : ℤ) else 0
  have hx_reg : TauCeti.IsRegularSeq b x := hx_auto.isRegularSeq hb
  have hiter_reg : TauCeti.IsRegularSeq b (TauCeti.iterCauchyConv x k) :=
    hx_reg.iterCauchyConv hb k
  have hiter_eq : ∀ m : ℕ,
      ((fun u ↦ TauCeti.cauchyConv x u)^[m] (fun n ↦ if n = 0 then (1 : ℤ) else 0)) =
        TauCeti.iterCauchyConv x m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, TauCeti.iterCauchyConv_succ, TauCeti.cauchyConv_comm]
  have heq : (fun n ↦ (compCount k A n : ℤ)) = TauCeti.iterCauchyConv x k := by
    funext n
    rw [compCount_cast_eq_iter_cauchyConv, hiter_eq k]
  rwa [heq]

/-- If `A ⊆ ℕ` is `b`-automatic (`2 ≤ b`), then for every `k : ℕ` the composition first-difference
sequence `compCountDiff k A` is `b`-regular. -/
theorem isRegularSeq_compCountDiff {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ) {A : Set ℕ}
    [DecidablePred (· ∈ A)] (hA : TauCeti.IsAutomatic b fun n ↦ decide (n ∈ A)) :
    TauCeti.IsRegularSeq b (compCountDiff k A) := by
  have heq : compCountDiff k A =
      fun n ↦ (compCount k A n : ℤ) - if n = 0 then 0 else (compCount k A (n - 1) : ℤ) := by
    funext n
    exact compCountDiff_def k A n
  rw [heq]
  exact (isRegularSeq_compCount hb k hA).sub_shiftRightOne hb

/-- Explicit linear representation and matrix-product formula for `compCountDiff k A` when
`A ⊆ ℕ` is `b`-automatic (`2 ≤ b`): there exists `L : TauCeti.LinearRep b m ℤ` computing
`compCountDiff k A` on all MSD-first words over `Fin b`, and in particular evaluating
`compCountDiff k A n` as a product of at most `Nat.log b n + 1` transition matrices. -/
theorem exists_linearRep_compCountDiff_eval_digits {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ)
    {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hA : TauCeti.IsAutomatic b fun n ↦ decide (n ∈ A)) :
    ∃ (m : ℕ) (L : TauCeti.LinearRep b m ℤ),
      L.Computes (compCountDiff k A) ∧
      (∀ n : ℕ,
        (L.init ᵥ* (((Nat.digits b n).map (Fin.ofNat b)).reverse.map L.step).prod) ⬝ᵥ L.out =
          compCountDiff k A n) ∧
      (∀ n : ℕ, ((Nat.digits b n).map (Fin.ofNat b)).reverse.length ≤ Nat.log b n + 1) := by
  obtain ⟨m, L, hL⟩ := isRegularSeq_compCountDiff hb k hA
  have hcomp : L.Computes (compCountDiff k A) := (TauCeti.LinearRep.computes_iff).mpr hL
  refine ⟨m, L, hcomp, fun n ↦ ?_, fun n ↦ TauCeti.length_digits_map_reverse_le hb n⟩
  rw [← TauCeti.LinearRep.eval_eq_init_vecMul_prod_dotProduct]
  exact hcomp.eval_digits_reverse hb n

/-- **Semigroup-trick finite-range automaticity**: if `A ⊆ ℕ` is `b`-automatic (`2 ≤ b`) and
`compCountDiff k A` takes only finitely many values, then `compCountDiff k A` is
`b`-automatic. -/
theorem isAutomatic_compCountDiff_of_finite_range {b : ℕ} [NeZero b] (hb : 2 ≤ b) (k : ℕ)
    {A : Set ℕ} [DecidablePred (· ∈ A)]
    (hA : TauCeti.IsAutomatic b fun n ↦ decide (n ∈ A))
    (hfin : (Set.range (compCountDiff k A)).Finite) :
    TauCeti.IsAutomatic b (compCountDiff k A) :=
  (isRegularSeq_compCountDiff hb k hA).isAutomatic_of_finite_range hb hfin

end RegularComposition

/-! ### 2. Bell–Hare–Shallit census dichotomy and decidability -/

section CensusDichotomy

private lemma natCount_isLittleO_rpow_of_isBigO_log_pow {F : Set ℕ} {c : ℕ} {d : ℝ} (hd : 0 < d)
    (hF : (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) :
    (fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d := by
  have hlog :
      (fun n : ℕ ↦ (Real.log n) ^ c) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ d := by
    have h := (isLittleO_log_rpow_rpow_atTop (c : ℝ) hd).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using h
  exact hF.trans_isLittleO hlog

private lemma not_isBigO_log_pow_of_frequently_rpow_le {F : Set ℕ} {d : ℝ} (hd : 0 < d)
    (hfreq : ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ d ≤ (F.natCount n : ℝ)) :
    ¬ ∃ c : ℕ,
      (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c := by
  rintro ⟨c, hc⟩
  have ho := natCount_isLittleO_rpow_of_isBigO_log_pow hd hc
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (F.natCount n : ℝ) < (n : ℝ) ^ d := by
    filter_upwards [ho.bound one_half_pos, Filter.eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hn1_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith
    have hrpow_pos : (0 : ℝ) < (n : ℝ) ^ d := Real.rpow_pos_of_pos hn_pos d
    rw [Real.norm_natCast, Real.norm_of_nonneg hrpow_pos.le] at hn
    linarith
  obtain ⟨n, _, h1, h2⟩ := Filter.frequently_atTop.mp (hfreq.and_eventually hev) 0
  exact (not_le_of_gt h2) h1

/-- **Bell–Hare–Shallit census dichotomy** for `b`-automatic subsets `F ⊆ ℕ` (`2 ≤ b`): either
`F.natCount n = O((Real.log n) ^ c)` for some `c : ℕ`, or `(n : ℝ) ^ d ≤ F.natCount n` infinitely
often for some `d > 0`. -/
theorem natCount_dichotomy_of_isAutomatic {b : ℕ} [NeZero b] (hb : 2 ≤ b) {F : Set ℕ}
    [DecidablePred (· ∈ F)] (hF : TauCeti.IsAutomatic b fun n ↦ decide (n ∈ F)) :
    (∃ c : ℕ, (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) ∨
    (∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ d ≤ (F.natCount n : ℝ)) :=
  hF.natCount_dichotomy hb

/-- Exact equivalence between `M.IsSparse` and the two mutually exclusive alternatives of the
Bell–Hare–Shallit census dichotomy for any set `F ⊆ ℕ` recognized MSD-first by a finite-state
Boolean `DFAO` `M` in base `b ≥ 2`. -/
theorem dfao_sparse_dichotomy {b : ℕ} [NeZero b] (hb : 2 ≤ b) {σ : Type*} [Fintype σ]
    (M : TauCeti.DFAO (Fin b) σ Bool) {F : Set ℕ}
    (hF : F = {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}) :
    (M.IsSparse ↔
      ∃ c : ℕ, (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) ∧
    (¬ M.IsSparse ↔
      ∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ d ≤ (F.natCount n : ℝ)) := by
  subst hF
  have h1 : M.IsSparse →
      ∃ c : ℕ,
        (fun n : ℕ ↦ ({n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) =
          true}.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c :=
    fun hsp ↦ hsp.isBigO_natCount hb
  have h2 : ¬ M.IsSparse →
      ∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop,
        (n : ℝ) ^ d ≤ ({n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) =
          true}.natCount n : ℝ) :=
    fun hnsp ↦ TauCeti.DFAO.frequently_rpow_le_natCount_of_not_isSparse hb hnsp
  refine ⟨⟨h1, fun hbigO ↦ ?_⟩, ⟨h2, fun ⟨d, hd, hfreq⟩ hsp ↦ ?_⟩⟩
  · by_contra hnsp
    obtain ⟨d, hd, hfreq⟩ := h2 hnsp
    exact not_isBigO_log_pow_of_frequently_rpow_le hd hfreq hbigO
  · exact not_isBigO_log_pow_of_frequently_rpow_le hd hfreq (h1 hsp)

/-- Computable decision procedure for the polylogarithmic census alternative `∃ c, F.natCount n =
O((Real.log n) ^ c)` given a finite-state Boolean `DFAO` recognizing `F` MSD-first (`2 ≤ b`). -/
def decidableNatCountIsBigOLogPow {b : ℕ} [NeZero b] (hb : 2 ≤ b) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (M : TauCeti.DFAO (Fin b) σ Bool) {F : Set ℕ}
    (hF : F = {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}) :
    Decidable
      (∃ c : ℕ,
        (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) :=
  decidable_of_iff M.IsSparse (dfao_sparse_dichotomy hb M hF).1

/-- Computable decision procedure for the frequent power-growth alternative `∃ d > 0, ∃ᶠ n, n ^ d ≤
F.natCount n` given a finite-state Boolean `DFAO` recognizing `F` MSD-first (`2 ≤ b`). -/
def decidableFrequentlyRpowLeNatCount {b : ℕ} [NeZero b] (hb : 2 ≤ b) {σ : Type*} [Fintype σ]
    [DecidableEq σ] (M : TauCeti.DFAO (Fin b) σ Bool) {F : Set ℕ}
    (hF : F = {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}) :
    Decidable
      (∃ d : ℝ, 0 < d ∧ ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ d ≤ (F.natCount n : ℝ)) :=
  decidable_of_iff (¬ M.IsSparse) (dfao_sparse_dichotomy hb M hF).2

end CensusDichotomy

/-! ### 3. Eventual strict monotonicity and refutation criteria for automatic sets -/

section AutomaticCounterexamples

/-- For `k ≥ 3`, if `F ⊆ ℕ` has polylogarithmic counting growth
`F.natCount n = O((Real.log n) ^ c)` for some `c : ℕ`, then `Set.compCount k (Set.univ \ F)` is
eventually strictly increasing. -/
theorem eventually_strictMono_compCount_compl_of_isBigO_log_pow {k : ℕ} (hk : 3 ≤ k)
    {F : Set ℕ}
    (hF : ∃ c : ℕ,
      (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) :
    ∃ N : ℕ, StrictMonoOn (compCount k (Set.univ \ F)) (Set.Ici N) := by
  obtain ⟨c, hc⟩ := hF
  have ho : (fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) :=
    natCount_isLittleO_rpow_of_isBigO_log_pow (by positivity) hc
  have halpha : (1 / 4 : ℝ) < ((k : ℝ) - 2) / k := by
    have hk_real : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith only [hk_real]
    rw [lt_div_iff₀ hk_pos]
    linarith only [hk_real]
  exact eventually_strictMono_compCount_compl_of_natCount_isLittleO hk halpha ho

/-- If `3 ≤ k`, `2 ≤ b`, and `F ⊆ ℕ` is recognized MSD-first by a sparse finite-state Boolean
`DFAO` `M` (`M.IsSparse`), then `Set.compCount k (Set.univ \ F)` is eventually strictly
increasing. -/
theorem eventually_strictMono_compCount_compl_of_isSparse_dfao {k b : ℕ} [NeZero b]
    (hk : 3 ≤ k) (hb : 2 ≤ b) {σ : Type*} [Fintype σ] (M : TauCeti.DFAO (Fin b) σ Bool)
    (hM : M.IsSparse) {F : Set ℕ}
    (hF : F = {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}) :
    ∃ N : ℕ, StrictMonoOn (compCount k (Set.univ \ F)) (Set.Ici N) :=
  eventually_strictMono_compCount_compl_of_isBigO_log_pow hk
    ((dfao_sparse_dichotomy hb M hF).1.mp hM)

/-- Any infinite set `F ⊆ ℕ` with polylogarithmic counting growth
`F.natCount n = O((Real.log n) ^ c)` refutes `DombiConjecture`. -/
theorem not_dombiConjecture_of_infinite_isBigO_log_pow {F : Set ℕ} (hFinf : F.Infinite)
    (hF : ∃ c : ℕ,
      (fun n : ℕ ↦ (F.natCount n : ℝ)) =O[Filter.atTop] fun n : ℕ ↦ (Real.log n) ^ c) :
    ¬ DombiConjecture := by
  obtain ⟨c, hc⟩ := hF
  have ho : (fun n : ℕ ↦ (F.natCount n : ℝ)) =o[Filter.atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 / 4 : ℝ) :=
    natCount_isLittleO_rpow_of_isBigO_log_pow (by positivity) hc
  exact not_dombiConjecture_of_infinite_natCount_isLittleO hFinf (by norm_num) ho

/-- Any infinite set `F ⊆ ℕ` recognized MSD-first by a sparse finite-state Boolean `DFAO` `M`
(`M.IsSparse`) in base `b ≥ 2` refutes `DombiConjecture`. -/
theorem not_dombiConjecture_of_infinite_isSparse_dfao {b : ℕ} [NeZero b] (hb : 2 ≤ b)
    {σ : Type*} [Fintype σ] (M : TauCeti.DFAO (Fin b) σ Bool) (hM : M.IsSparse) {F : Set ℕ}
    (hFinf : F.Infinite)
    (hF : F = {n | M.output (M.eval ((Nat.digits b n).map (Fin.ofNat b)).reverse) = true}) :
    ¬ DombiConjecture :=
  not_dombiConjecture_of_infinite_isBigO_log_pow hFinf ((dfao_sparse_dichotomy hb M hF).1.mp hM)

end AutomaticCounterexamples

/-! ### 4. Non-vacuity and separating witnesses -/

section Witnesses

private lemma powTwoSet_eq_dfao :
    {m : ℕ | ∃ j : ℕ, m = 2 ^ j} =
      {n | TauCeti.powTwoMsdDFAO.output
        (TauCeti.powTwoMsdDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) = true} := by
  ext n
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, TauCeti.powTwoMsdDFAO_eval_eq, decide_eq_true_eq]

private lemma infinite_powTwoSet : ({m : ℕ | ∃ j : ℕ, m = 2 ^ j} : Set ℕ).Infinite := by
  have hinj : Function.Injective (fun j : ℕ ↦ 2 ^ j) := by
    intro a b hab
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) hab
  simpa [Set.range, eq_comm] using Set.infinite_range_of_injective hinj

/-- Positive witness for `isRegularSeq_compCountDiff` on the automatic complement
`Set.univ \ {2 ^ j | j : ℕ}`. -/
theorem isRegularSeq_compCountDiff_compl_powTwoSet (k : ℕ) :
    TauCeti.IsRegularSeq 2 (compCountDiff k (Set.univ \ {m : ℕ | ∃ j : ℕ, m = 2 ^ j})) := by
  classical
  have hauto :
      TauCeti.IsAutomatic 2 fun n : ℕ ↦ decide (n ∈ Set.univ \ {m : ℕ | ∃ j : ℕ, m = 2 ^ j}) := by
    have heq :
        (fun n : ℕ ↦ decide (n ∈ Set.univ \ {m : ℕ | ∃ j : ℕ, m = 2 ^ j})) =
          fun n : ℕ ↦ !(decide (n ∈ {m : ℕ | ∃ j : ℕ, m = 2 ^ j})) := by
      funext n
      rw [Bool.eq_iff_iff]
      simp
    rw [heq]
    exact TauCeti.isAutomatic_powTwoSet.map (! ·)
  exact isRegularSeq_compCountDiff (by decide) k hauto

/-- Positive witness: `Set.compCount k (Set.univ \ {2 ^ j | j : ℕ})` is eventually strictly
increasing for every `k ≥ 3`. -/
theorem eventually_strictMono_compCount_compl_powTwoSet {k : ℕ} (hk : 3 ≤ k) :
    ∃ N : ℕ, StrictMonoOn (compCount k (Set.univ \ {m : ℕ | ∃ j : ℕ, m = 2 ^ j})) (Set.Ici N) :=
  eventually_strictMono_compCount_compl_of_isSparse_dfao hk (by decide)
    TauCeti.powTwoMsdDFAO TauCeti.isSparse_powTwoMsdDFAO powTwoSet_eq_dfao

/-- Concrete sparse-DFAO refutation of `DombiConjecture` via `TauCeti.powTwoMsdDFAO`. -/
theorem not_dombiConjecture_of_powTwoMsdDFAO : ¬ DombiConjecture :=
  not_dombiConjecture_of_infinite_isSparse_dfao (by decide) TauCeti.powTwoMsdDFAO
    TauCeti.isSparse_powTwoMsdDFAO infinite_powTwoSet powTwoSet_eq_dfao

/-- Negative / dense-side witness: `{n : ℕ | Even n}` is recognized by the non-sparse automaton
`TauCeti.evenMsdDFAO` and therefore does not satisfy `natCount n = O((Real.log n) ^ c)`. -/
theorem not_isBigO_log_natCount_evenSet :
    ¬ ∃ c : ℕ,
      (fun n : ℕ ↦ ({m : ℕ | Even m}.natCount n : ℝ)) =O[Filter.atTop]
        fun n : ℕ ↦ (Real.log n) ^ c := by
  have heq : {m : ℕ | Even m} =
      {n | TauCeti.evenMsdDFAO.output
        (TauCeti.evenMsdDFAO.eval ((Nat.digits 2 n).map (Fin.ofNat 2)).reverse) = true} := by
    ext n
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, TauCeti.evenMsdDFAO_eval_eq, decide_eq_true_eq]
  exact fun h ↦ TauCeti.not_isSparse_evenMsdDFAO
    ((dfao_sparse_dichotomy (by decide) TauCeti.evenMsdDFAO heq).1.mpr h)

end Witnesses

end Papers.arxiv_2212_12473

end
