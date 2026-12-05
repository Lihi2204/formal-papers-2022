module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chugh, Supartha Podder, Swagato
   Sanyal, "Decision Tree Complexity versus Block Sensitivity and Degree", arXiv:2209.08042,
   https://arxiv.org/abs/2209.08042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Tribes
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Threshold
import CslibFrontier.Computability.DecisionTree.Certificate
import CslibFrontier.Computability.DecisionTree.Restrict
import CslibFrontier.Computability.DecisionTree.Sensitivity
import CslibFrontier.Computability.QueryComplexity.Midrijanis
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
public import CslibFrontier.Computability.QueryComplexity.OneSided
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import Mathlib.Tactic.Linarith

/-!
# Core Boolean complexity measures and preliminary bounds

This module defines the additional Boolean function complexity measures and standard functions
used in "Decision Tree Complexity versus Block Sensitivity and Degree" (`arXiv:2209.08042`,
Appendix A, Definitions `def:subsube`, `def:tribes`, `def:ind`, `def:maj`, `def:funcomp`,
`def:fbs`, `def:certificate`, and Proposition `prop:basic_facts` parts (1)–(8)), building directly
on the canonical `Cslib` and `CslibFrontier` carriers (`BooleanFunction`, `BitString`,
`PartialAssignment`, `sensitivity`, `blockSensitivity`, `certificateComplexity`, `degree`,
and `DecisionTree.complexity`).

## Main definitions

* `tribesSquare`, `indexFunc`, `majorityOdd`, `compose`: standard Boolean functions and block
  composition.
* `IsFeasibleFbsWeight`, `fractionalBlockSensitivityAt`, `fractionalBlockSensitivity`: fractional
  block sensitivity `fbs(f, x)` and `fbs(f)`.
* `minCertificateComplexity`, `maximinCertificateComplexity`: minimum certificate complexity
  `C_min(f)` and maximin certificate complexity `C_min^*(f)`.
* `substInput`, `identifyVars`: simultaneous subcube restriction and variable identification.

## Main results

* `prop_basic_facts_chain`: `s(f, x) ≤ bs(f, x) ≤ fbs(f, x) ≤ C(f, x) ≤ D(f)`.
* `prop_basic_facts_poly`: classical polynomial relations (`C ≤ bs²`, `bs ≤ 2 deg²`,
  `D ≤ C · bs`, `D ≤ deg · bs`, `deg ≤ D`).
* `prop_basic_facts_restrict`: non-increase of `s, bs, fbs, C, C_min^*, deg, D` under subcube
  restrictions.
* `prop_basic_facts_identify`: non-increase of `bs, deg, C, D` under variable identification.
-/

public section

namespace Papers.arxiv_2209_08042

open Cslib Cslib.BitString Cslib.QueryComplexity Cslib.DecisionTree Finset

/-! ### Standard Boolean functions and composition -/

/-- The square Tribes function `TRIBES_{m × m}` on `m * m` bits (`def:tribes`). -/
abbrev tribesSquare (m : ℕ) : BooleanFunction (m * m) :=
  Cslib.BitString.tribes m m

/-- The indexing function `IND_{m + 2^m}` on `m + 2^m` bits (`def:ind`): the first `m` bits encode
an address `y ∈ Fin (2^m)` via `BitString.equivFin`, and the output is the addressed target bit. -/
def indexFunc (m : ℕ) : BooleanFunction (m + 2 ^ m) :=
  fun x ↦ BitString.sndBits x (BitString.equivFin m (BitString.fstBits x))

/-- Pointwise evaluation formula for `indexFunc`. -/
theorem indexFunc_apply (m : ℕ) (x : BitString (m + 2 ^ m)) :
    indexFunc m x = BitString.sndBits x (BitString.equivFin m (BitString.fstBits x)) := by
  rfl

/-- Evaluation of `indexFunc` on an appended address and target table. -/
@[simp]
theorem indexFunc_append (m : ℕ) (y : BitString m) (z : BitString (2 ^ m)) :
    indexFunc m (Fin.append y z) = z (BitString.equivFin m y) := by
  simp [indexFunc]

/-- The majority function `MAJ_n` on `n` bits (`def:maj`), returning `true` iff strictly more than
`n / 2` input bits are `true`. -/
abbrev majorityOdd (n : ℕ) : BooleanFunction n :=
  Cslib.strictMajority n

/-- Composition `f ∘ g` of Boolean functions `f : {0,1}^m → {0,1}` and `g : {0,1}^n → {0,1}`
on `m * n` bits (`def:funcomp`). -/
def compose {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    BooleanFunction (m * n) :=
  fun x ↦ f (fun i ↦ g (fun j ↦ x (finProdFinEquiv (i, j))))

/-- Evaluation formula for composed Boolean functions. -/
theorem compose_apply {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n)
    (x : BitString (m * n)) :
    compose f g x = f (fun i ↦ g (fun j ↦ x (finProdFinEquiv (i, j)))) := by
  rfl

/-! ### Partial assignment composition -/

/-- Composing two partial assignments: coordinates fixed by `ρ` retain their value in `ρ`, while
coordinates left free by `ρ` inherit `σ`. -/
def composePartial {n : ℕ} (ρ σ : BitString.PartialAssignment (Fin n)) :
    BitString.PartialAssignment (Fin n) :=
  fun i ↦ (ρ i).or (σ i)

/-- Filling a composed partial assignment equals iterated filling. -/
@[simp]
theorem fill_composePartial {n : ℕ} (ρ σ : BitString.PartialAssignment (Fin n))
    (x : BitString n) :
    (composePartial ρ σ).fill x = ρ.fill (σ.fill x) := by
  funext i
  cases hρ : ρ i with
  | none => cases hσ : σ i <;> simp [composePartial, PartialAssignment.fill, hρ, hσ]
  | some b => simp [composePartial, PartialAssignment.fill, hρ]

/-! ### Fractional block sensitivity (`def:fbs`) -/

/-- A weight assignment `w : Block n → ℝ` is feasible for the fractional block sensitivity linear
program of `f` at `x` if every weight lies in `[0, 1]`, non-sensitive blocks receive weight `0`,
and the total weight on sensitive blocks containing any coordinate `i` is at most `1`. -/
def IsFeasibleFbsWeight {n : ℕ} (f : BooleanFunction n) (x : BitString n)
    (w : Block n → ℝ) : Prop :=
  (∀ B, 0 ≤ w B ∧ w B ≤ 1) ∧
  (∀ B, ¬ IsSensitiveBlock f x B → w B = 0) ∧
  (∀ i : Fin n, ∑ B ∈ univ.filter (fun B : Block n ↦ i ∈ B), w B ≤ 1)

/-- Characterization of feasible fractional block sensitivity weight assignments. -/
theorem isFeasibleFbsWeight_iff {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} :
    IsFeasibleFbsWeight f x w ↔
      (∀ B, 0 ≤ w B ∧ w B ≤ 1) ∧
      (∀ B, ¬ IsSensitiveBlock f x B → w B = 0) ∧
      (∀ i : Fin n, ∑ B ∈ univ.filter (fun B : Block n ↦ i ∈ B), w B ≤ 1) := by
  rfl

/-- The zero weight assignment is always feasible for the fractional block sensitivity LP. -/
theorem isFeasibleFbsWeight_zero {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    IsFeasibleFbsWeight f x (fun _ ↦ 0) :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ ↦ rfl, fun _ ↦ by simp⟩

/-- Every feasible fractional block sensitivity weight sums to at most the size of any
certificate for `f` at `x`. -/
theorem sum_le_card_of_isFeasibleFbsWeight {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFeasibleFbsWeight f x w) {S : Finset (Fin n)}
    (hS : IsCertificate f x S) :
    ∑ B : Block n, w B ≤ (S.card : ℝ) := by
  have hle : ∀ B : Block n, w B ≤ ∑ i ∈ S, if i ∈ B then w B else 0 := by
    intro B
    by_cases hB : IsSensitiveBlock f x B
    · obtain ⟨i₀, hi₀⟩ := sensitiveBlock_inter_nonempty hB hS
      obtain ⟨hi₀B, hi₀S⟩ := mem_inter.1 hi₀
      calc w B = (if i₀ ∈ B then w B else 0) := by simp [hi₀B]
        _ ≤ ∑ i ∈ S, if i ∈ B then w B else 0 :=
          single_le_sum (f := fun i ↦ if i ∈ B then w B else 0)
            (fun i _ ↦ by split_ifs <;> linarith [(hw.1 B).1]) hi₀S
    · rw [hw.2.1 B hB]
      exact sum_nonneg fun i _ ↦ by split_ifs <;> linarith [(hw.1 B).1]
  calc ∑ B : Block n, w B
      ≤ ∑ B : Block n, ∑ i ∈ S, if i ∈ B then w B else 0 := sum_le_sum fun B _ ↦ hle B
    _ = ∑ i ∈ S, ∑ B : Block n, if i ∈ B then w B else 0 := sum_comm
    _ = ∑ i ∈ S, ∑ B ∈ univ.filter (fun B : Block n ↦ i ∈ B), w B := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_filter]
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := sum_le_sum fun i _ ↦ hw.2.2 i
    _ = (S.card : ℝ) := by simp

/-- The set of objective values of the fractional block sensitivity LP is nonempty and bounded
above. -/
private theorem fbsSet_bddAbove {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    BddAbove {v : ℝ | ∃ w, IsFeasibleFbsWeight f x w ∧ v = ∑ B : Block n, w B} :=
  ⟨(n : ℝ), by
    rintro v ⟨w, hw, rfl⟩
    simpa using sum_le_card_of_isFeasibleFbsWeight hw (isCertificate_univ f x)⟩

/-- Fractional block sensitivity `fbs(f, x)` of `f` on input `x` (`def:fbs`). -/
noncomputable def fractionalBlockSensitivityAt {n : ℕ} (f : BooleanFunction n)
    (x : BitString n) : ℝ :=
  sSup {v : ℝ | ∃ w, IsFeasibleFbsWeight f x w ∧ v = ∑ B : Block n, w B}

/-- Fractional block sensitivity `fbs(f) = max_x fbs(f, x)` (`def:fbs`). -/
noncomputable def fractionalBlockSensitivity {n : ℕ} (f : BooleanFunction n) : ℝ :=
  univ.sup' univ_nonempty (fractionalBlockSensitivityAt f)

/-- Lower-bound rule for `fbs(f, x)`: exhibit any feasible weight assignment. -/
theorem sum_le_fractionalBlockSensitivityAt {n : ℕ} {f : BooleanFunction n} {x : BitString n}
    {w : Block n → ℝ} (hw : IsFeasibleFbsWeight f x w) :
    ∑ B : Block n, w B ≤ fractionalBlockSensitivityAt f x :=
  le_csSup (fbsSet_bddAbove f x) ⟨w, hw, rfl⟩

/-- Upper-bound rule for `fbs(f, x)`: bound every feasible weight sum. -/
theorem fractionalBlockSensitivityAt_le_of_forall {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {c : ℝ}
    (hc : ∀ w, IsFeasibleFbsWeight f x w → ∑ B : Block n, w B ≤ c) :
    fractionalBlockSensitivityAt f x ≤ c :=
  csSup_le ⟨0, fun _ ↦ 0, isFeasibleFbsWeight_zero f x, by simp⟩
    (by rintro _ ⟨w, hw, rfl⟩; exact hc w hw)

/-- `0 ≤ fbs(f, x)`. -/
theorem fractionalBlockSensitivityAt_nonneg {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    0 ≤ fractionalBlockSensitivityAt f x := by
  simpa using sum_le_fractionalBlockSensitivityAt (isFeasibleFbsWeight_zero f x)

/-- `fbs(f, x) ≤ fbs(f)`. -/
theorem fractionalBlockSensitivityAt_le_fractionalBlockSensitivity {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ fractionalBlockSensitivity f :=
  le_sup' (fractionalBlockSensitivityAt f) (mem_univ x)

/-- `0 ≤ fbs(f)`. -/
theorem fractionalBlockSensitivity_nonneg {n : ℕ} (f : BooleanFunction n) :
    0 ≤ fractionalBlockSensitivity f :=
  (fractionalBlockSensitivityAt_nonneg f (fun _ ↦ false)).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f _)

/-- `bs(f, x) ≤ fbs(f, x)` (`prop:basic_facts` (1)). -/
theorem blockSensitivityAt_le_fractionalBlockSensitivityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x)
    ⟨∅, mem_sensitiveFamilies.2 ⟨by simp, by simp⟩⟩ card
  rw [mem_sensitiveFamilies] at hF
  rw [blockSensitivityAt, hcard]
  let w : Block n → ℝ := fun B ↦ if B ∈ F then 1 else 0
  have hw : IsFeasibleFbsWeight f x w := by
    refine ⟨fun B ↦ by simp only [w]; split_ifs <;> norm_num,
      fun B hB ↦ by simp only [w, ite_eq_right_iff]; exact fun hBF ↦ absurd (hF.1 B hBF) hB,
      fun i ↦ ?_⟩
    have hcard_le : #(F.filter (fun B : Block n ↦ i ∈ B)) ≤ 1 := by
      refine card_le_one.2 fun B₁ hB₁ B₂ hB₂ ↦ ?_
      obtain ⟨hB₁F, hi₁⟩ := mem_filter.1 hB₁
      obtain ⟨hB₂F, hi₂⟩ := mem_filter.1 hB₂
      by_contra hne
      exact disjoint_left.1 (hF.2 hB₁F hB₂F hne) hi₁ hi₂
    have hsum : ∑ B ∈ univ.filter (fun B : Block n ↦ i ∈ B), w B =
        (#(F.filter (fun B : Block n ↦ i ∈ B)) : ℝ) := by
      simp only [w, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one]
      congr 2
      ext B
      simp only [mem_filter, mem_univ, true_and, and_comm]
    rw [hsum]
    exact_mod_cast hcard_le
  have hsumF : ∑ B : Block n, w B = (F.card : ℝ) := by
    simp [w]
  rw [← hsumF]
  exact sum_le_fractionalBlockSensitivityAt hw

/-- `fbs(f, x) ≤ C(f, x)` (`prop:basic_facts` (1)). -/
theorem fractionalBlockSensitivityAt_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x ≤ (certificateComplexityAt f x : ℝ) := by
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
  rw [← hScard]
  exact fractionalBlockSensitivityAt_le_of_forall fun w hw ↦
    sum_le_card_of_isFeasibleFbsWeight hw hS

/-- `bs(f) ≤ fbs(f)`. -/
theorem blockSensitivity_le_fractionalBlockSensitivity {n : ℕ} (f : BooleanFunction n) :
    (blockSensitivity f : ℝ) ≤ fractionalBlockSensitivity f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  rw [blockSensitivity, hx]
  exact (blockSensitivityAt_le_fractionalBlockSensitivityAt f x).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f x)

/-- `fbs(f) ≤ C(f)`. -/
theorem fractionalBlockSensitivity_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    fractionalBlockSensitivity f ≤ (certificateComplexity f : ℝ) :=
  sup'_le _ _ fun x _ ↦ (fractionalBlockSensitivityAt_le_certificateComplexityAt f x).trans
    (by exact_mod_cast certificateComplexityAt_le_certificateComplexity f x)

/-- `fbs(f ∘ ρ.fill) ≤ fbs(f)` (`prop:basic_facts` (7)). -/
theorem fractionalBlockSensitivity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    fractionalBlockSensitivity (f ∘ ρ.fill) ≤ fractionalBlockSensitivity f := by
  classical
  refine sup'_le _ _ fun x _ ↦ ?_
  refine (fractionalBlockSensitivityAt_le_of_forall fun w hw ↦ ?_).trans
    (fractionalBlockSensitivityAt_le_fractionalBlockSensitivity f (ρ.fill x))
  have hfill_flip (B : Block n) :
      ρ.fill (flipBlock B x) = flipBlock (B ∩ ρ.free) (ρ.fill x) := by
    funext i
    by_cases hρ : ρ i = none
    · have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hρ
      by_cases hiB : i ∈ B <;> simp [hi, hiB, hρ]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hρ
      have hi : i ∉ ρ.free := by simp [hb]
      simp [hb, hi]
  let w' : Block n → ℝ := fun C ↦ ∑ B ∈ univ.filter (fun B : Block n ↦ B ∩ ρ.free = C), w B
  have hw'_nonneg (C : Block n) : 0 ≤ w' C :=
    sum_nonneg fun B _ ↦ (hw.1 B).1
  have hw'_unsens (C : Block n) (hC : ¬ IsSensitiveBlock f (ρ.fill x) C) : w' C = 0 := by
    refine sum_eq_zero fun B hB ↦ hw.2.1 B fun hBs ↦ hC ?_
    have hBC : B ∩ ρ.free = C := (mem_filter.1 hB).2
    rw [← hBC]
    change f (flipBlock (B ∩ ρ.free) (ρ.fill x)) ≠ f (ρ.fill x)
    rw [← hfill_flip]
    exact hBs
  have hw'_coord (i : Fin n) :
      ∑ C ∈ univ.filter (fun C : Block n ↦ i ∈ C), w' C ≤ 1 := by
    calc ∑ C ∈ univ.filter (fun C : Block n ↦ i ∈ C), w' C
        = ∑ C ∈ univ.filter (fun C : Block n ↦ i ∈ C),
            ∑ B ∈ univ.filter (fun B : Block n ↦ B ∩ ρ.free = C), w B := rfl
      _ ≤ ∑ B ∈ univ.filter (fun B : Block n ↦ i ∈ B), w B := by
          rw [← sum_biUnion]
          · refine sum_le_sum_of_subset_of_nonneg (fun B hB ↦ ?_) (fun B _ _ ↦ (hw.1 B).1)
            obtain ⟨C, hCi, hBC⟩ := mem_biUnion.1 hB
            have hiC : i ∈ C := (mem_filter.1 hCi).2
            have hEq : B ∩ ρ.free = C := (mem_filter.1 hBC).2
            exact mem_filter.2 ⟨mem_univ _, (mem_inter.1 (hEq.symm ▸ hiC)).1⟩
          · intro C₁ _ C₂ _ hne
            exact disjoint_left.2 fun B hB₁ hB₂ ↦
              hne ((mem_filter.1 hB₁).2.symm.trans (mem_filter.1 hB₂).2)
      _ ≤ 1 := hw.2.2 i
  have hw'_le_one (C : Block n) : w' C ≤ 1 := by
    by_cases hC : IsSensitiveBlock f (ρ.fill x) C
    · obtain ⟨i, hi⟩ := hC.nonempty
      exact (single_le_sum (fun D _ ↦ hw'_nonneg D)
        (mem_filter.2 ⟨mem_univ C, hi⟩)).trans (hw'_coord i)
    · rw [hw'_unsens C hC]
      exact zero_le_one
  have hsum : ∑ B : Block n, w B = ∑ C : Block n, w' C := by
    symm
    exact sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) w
  rw [hsum]
  exact sum_le_fractionalBlockSensitivityAt ⟨fun C ↦ ⟨hw'_nonneg C, hw'_le_one C⟩,
    hw'_unsens, hw'_coord⟩

/-! ### Minimum and maximin certificate complexity (`def:certificate`) -/

/-- Minimum certificate complexity `C_min(f) = min_x C(f, x)` (`def:certificate`). -/
def minCertificateComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  univ.inf' univ_nonempty (certificateComplexityAt f)

/-- Maximin certificate complexity `C_min^*(f) = max_ρ C_min(f|_ρ)` (`def:certificate`). -/
def maximinCertificateComplexity {n : ℕ} (f : BooleanFunction n) : ℕ :=
  univ.sup fun ρ : BitString.PartialAssignment (Fin n) ↦ minCertificateComplexity (f ∘ ρ.fill)

/-- `C_min(f) ≤ C(f, x)` for every input `x`. -/
theorem minCertificateComplexity_le_certificateComplexityAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    minCertificateComplexity f ≤ certificateComplexityAt f x :=
  inf'_le (certificateComplexityAt f) (mem_univ x)

/-- Upper-bound rule for `C_min(f)`: exhibit one certificate at some input. -/
theorem minCertificateComplexity_le_card {n : ℕ} {f : BooleanFunction n}
    {x : BitString n} {S : Finset (Fin n)} (hS : IsCertificate f x S) :
    minCertificateComplexity f ≤ S.card :=
  (minCertificateComplexity_le_certificateComplexityAt f x).trans (certificateComplexityAt_le hS)

/-- Some input and certificate attain `C_min(f)`. -/
theorem exists_isCertificate_card_eq_minCertificateComplexity {n : ℕ} (f : BooleanFunction n) :
    ∃ x : BitString n, ∃ S : Finset (Fin n),
      IsCertificate f x S ∧ S.card = minCertificateComplexity f := by
  obtain ⟨x, -, hx⟩ := exists_mem_eq_inf' univ_nonempty (certificateComplexityAt f)
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f x
  exact ⟨x, S, hS, hScard.trans hx.symm⟩

/-- `C_min(f ∘ ρ.fill) ≤ C_min^*(f)` for every partial assignment `ρ`. -/
theorem minCertificateComplexity_comp_fill_le_maximinCertificateComplexity {n : ℕ}
    (f : BooleanFunction n) (ρ : BitString.PartialAssignment (Fin n)) :
    minCertificateComplexity (f ∘ ρ.fill) ≤ maximinCertificateComplexity f :=
  le_sup (f := fun σ : BitString.PartialAssignment (Fin n) ↦
    minCertificateComplexity (f ∘ σ.fill)) (mem_univ ρ)

/-- Upper-bound rule for `C_min^*(f)`: bound `C_min(f|_ρ)` uniformly over all subcubes `ρ`. -/
theorem maximinCertificateComplexity_le_of_forall {n : ℕ} {f : BooleanFunction n} {k : ℕ}
    (h : ∀ ρ : BitString.PartialAssignment (Fin n), minCertificateComplexity (f ∘ ρ.fill) ≤ k) :
    maximinCertificateComplexity f ≤ k :=
  Finset.sup_le fun ρ _ ↦ h ρ

/-- `C_min(f) ≤ C_min^*(f)`. -/
theorem minCertificateComplexity_le_maximinCertificateComplexity {n : ℕ} (f : BooleanFunction n) :
    minCertificateComplexity f ≤ maximinCertificateComplexity f := by
  have h := minCertificateComplexity_comp_fill_le_maximinCertificateComplexity f
    PartialAssignment.empty
  simpa [Function.comp_def] using h

/-- `C_min^*(f ∘ ρ.fill) ≤ C_min^*(f)` (`prop:basic_facts` (7)). -/
theorem maximinCertificateComplexity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    maximinCertificateComplexity (f ∘ ρ.fill) ≤ maximinCertificateComplexity f := by
  refine Finset.sup_le fun σ _ ↦ ?_
  have hfun : (f ∘ ρ.fill) ∘ σ.fill = f ∘ (composePartial ρ σ).fill := by
    funext x
    simp [Function.comp_apply]
  rw [hfun]
  exact minCertificateComplexity_comp_fill_le_maximinCertificateComplexity f _

/-- `C_min(f) = 0` when `f` is constant. -/
theorem minCertificateComplexity_eq_zero_of_isConst {n : ℕ} {f : BooleanFunction n}
    (hf : Function.IsConst f) : minCertificateComplexity f = 0 :=
  Nat.eq_zero_of_le_zero <|
    (minCertificateComplexity_le_card (x := fun _ ↦ false) (S := ∅)
      fun y _ ↦ hf y _).trans_eq card_empty

/-- `C_min^*(f) = 0` when `f` is constant. -/
theorem maximinCertificateComplexity_eq_zero_of_isConst {n : ℕ} {f : BooleanFunction n}
    (hf : Function.IsConst f) : maximinCertificateComplexity f = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun ρ _ ↦
    (minCertificateComplexity_eq_zero_of_isConst fun x y ↦ hf (ρ.fill x) (ρ.fill y)).le

/-- `C_min(f) ≤ C(f)`. -/
theorem minCertificateComplexity_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    minCertificateComplexity f ≤ certificateComplexity f :=
  (minCertificateComplexity_le_certificateComplexityAt f (fun _ ↦ false)).trans
    (certificateComplexityAt_le_certificateComplexity f _)

/-- `C_min^*(f) ≤ C(f)`. -/
theorem maximinCertificateComplexity_le_certificateComplexity {n : ℕ} (f : BooleanFunction n) :
    maximinCertificateComplexity f ≤ certificateComplexity f := by
  refine Finset.sup_le fun ρ _ ↦ ?_
  refine (minCertificateComplexity_le_certificateComplexity (f ∘ ρ.fill)).trans ?_
  refine Finset.sup_le fun x _ ↦ ?_
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f (ρ.fill x)
  have hS' : IsCertificate (f ∘ ρ.fill) x S := fun y hy ↦ by
    refine hS (ρ.fill y) fun i hi ↦ ?_
    cases hρ : ρ i with
    | none => simp [hρ, hy i hi]
    | some b => simp [hρ]
  exact (certificateComplexityAt_le hS').trans
    (hScard.trans_le (certificateComplexityAt_le_certificateComplexity f _))

/-! ### Simultaneous restriction and variable identification (`prop:basic_facts` (7), (8)) -/

/-- Simultaneous restriction and identification of Boolean input variables: coordinate `i : Fin n`
is either fixed to a constant bit `b` (`Sum.inl b`) or identified with input variable `j : Fin m`
(`Sum.inr j`). -/
def substInput {m n : ℕ} (ψ : Fin n → Bool ⊕ Fin m) (x : BitString m) : BitString n :=
  fun i ↦ match ψ i with
    | .inl b => b
    | .inr j => x j

/-- Pointwise evaluation formula for `substInput`. -/
theorem substInput_apply {m n : ℕ} (ψ : Fin n → Bool ⊕ Fin m) (x : BitString m) (i : Fin n) :
    substInput ψ x i = match ψ i with | .inl b => b | .inr j => x j := by
  rfl

/-- Flipping a block `B` before applying `substInput ψ` flips the preimage block in `Fin n`. -/
theorem substInput_flipBlock {m n : ℕ} (ψ : Fin n → Bool ⊕ Fin m) (B : Block m)
    (x : BitString m) :
    substInput ψ (flipBlock B x) =
      flipBlock (univ.filter fun i : Fin n ↦ ∃ j ∈ B, ψ i = .inr j) (substInput ψ x) := by
  funext i
  cases hψ : ψ i with
  | inl b => simp [substInput, hψ]
  | inr j =>
    by_cases hj : j ∈ B <;> simp [substInput, hψ, hj]

/-- Block sensitivity does not increase under restriction and identification of variables. -/
theorem blockSensitivity_comp_substInput_le {m n : ℕ} (f : BooleanFunction n)
    (ψ : Fin n → Bool ⊕ Fin m) :
    blockSensitivity (f ∘ substInput ψ) ≤ blockSensitivity f := by
  classical
  refine Finset.sup_le fun x _ ↦ Finset.sup_le fun F hF ↦ ?_
  rw [mem_sensitiveFamilies] at hF
  let mapB : Block m → Block n := fun B ↦ univ.filter fun i : Fin n ↦ ∃ j ∈ B, ψ i = .inr j
  have hsens (B : Block m) (hB : B ∈ F) : IsSensitiveBlock f (substInput ψ x) (mapB B) := by
    change f (flipBlock (mapB B) (substInput ψ x)) ≠ f (substInput ψ x)
    rw [← substInput_flipBlock]
    exact hF.1 B hB
  have hdisj {B₁ B₂ : Block m} (h : Disjoint B₁ B₂) : Disjoint (mapB B₁) (mapB B₂) := by
    refine disjoint_left.2 fun i hi₁ hi₂ ↦ ?_
    obtain ⟨j₁, hj₁, hψ₁⟩ := (mem_filter.1 hi₁).2
    obtain ⟨j₂, hj₂, hψ₂⟩ := (mem_filter.1 hi₂).2
    have heq : j₁ = j₂ := Sum.inr.inj (hψ₁.symm.trans hψ₂)
    exact disjoint_left.1 h hj₁ (heq ▸ hj₂)
  have hinj : Set.InjOn mapB (F : Set (Block m)) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := (hsens B₁ hB₁).nonempty
    exact disjoint_left.1 (hdisj (hF.2 hB₁ hB₂ hne)) hi (heq ▸ hi)
  have hfam : IsSensitiveFamily f (substInput ψ x) (F.image mapB) := by
    refine ⟨fun C hC ↦ ?_, ?_⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 hC
      exact hsens B hB
    · intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨B₁, hB₁, rfl⟩ := mem_image.1 hC₁
      obtain ⟨B₂, hB₂, rfl⟩ := mem_image.1 hC₂
      exact hdisj (hF.2 hB₁ hB₂ fun h ↦ hne (congrArg mapB h))
  rw [← card_image_of_injOn hinj]
  exact card_le_blockSensitivity hfam

/-- Exact polynomial degree does not increase under restriction and identification of variables. -/
theorem degree_comp_substInput_le {m n : ℕ} (f : BooleanFunction n)
    (ψ : Fin n → Bool ⊕ Fin m) :
    degree (f ∘ substInput ψ) ≤ degree f := by
  refine degree_le_iff_mem_lowDegree.2 <|
    comp_mem_lowDegree (φ := substInput ψ) (fun i ↦ ?_) (mem_lowDegree_totalDegree _)
  cases hψ : ψ i with
  | inl b =>
    simpa [substInput, hψ] using const_mem_lowDegree (R := ℝ) (ι := Fin m) 1 (bitVal ℝ b)
  | inr j =>
    simpa [substInput, hψ] using bitVal_mem_lowDegree (R := ℝ) j

/-- Certificate complexity does not increase under restriction and identification of variables. -/
theorem certificateComplexity_comp_substInput_le {m n : ℕ} (f : BooleanFunction n)
    (ψ : Fin n → Bool ⊕ Fin m) :
    certificateComplexity (f ∘ substInput ψ) ≤ certificateComplexity f := by
  classical
  refine Finset.sup_le fun x _ ↦ ?_
  obtain ⟨S, hS, hScard⟩ := exists_isCertificate_card_eq f (substInput ψ x)
  let S' : Finset (Fin m) := S.biUnion fun i ↦ match ψ i with | .inl _ => ∅ | .inr j => {j}
  have hcert : IsCertificate (f ∘ substInput ψ) x S' := fun y hy ↦ by
    refine hS (substInput ψ y) fun i hi ↦ ?_
    cases hψ : ψ i with
    | inl b => simp [substInput, hψ]
    | inr j =>
      have hj : j ∈ S' := mem_biUnion.2 ⟨i, hi, by simp [hψ]⟩
      simpa [substInput, hψ] using hy j hj
  have hcard : S'.card ≤ S.card := by
    calc S'.card ≤ ∑ i ∈ S,
            (match ψ i with | .inl _ => (∅ : Finset (Fin m)) | .inr j => {j}).card :=
          card_biUnion_le
      _ ≤ ∑ _i ∈ S, 1 := sum_le_sum
            (f := fun i ↦ (match ψ i with | .inl _ => (∅ : Finset (Fin m)) | .inr j => {j}).card)
            fun i _ ↦ by cases ψ i <;> simp
      _ = S.card := by simp
  exact (certificateComplexityAt_le hcert).trans
    (hcard.trans (hScard.trans_le (certificateComplexityAt_le_certificateComplexity f _)))

/-- Transform a decision tree along a variable substitution map `ψ`. -/
private def substTree {m n : ℕ} (ψ : Fin n → Bool ⊕ Fin m) :
    DecisionTree (Fin n) Bool → DecisionTree (Fin m) Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ => match ψ i with
    | .inl b => cond b (substTree ψ t₁) (substTree ψ t₀)
    | .inr j => .node j (substTree ψ t₀) (substTree ψ t₁)

private theorem eval_substTree {m n : ℕ} (ψ : Fin n → Bool ⊕ Fin m)
    (t : DecisionTree (Fin n) Bool) (x : BitString m) :
    (substTree ψ t).eval x = t.eval (substInput ψ x) := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [substTree, eval_node, substInput]
    cases hψ : ψ i with
    | inl b => cases b <;> simp [ih₀, ih₁]
    | inr j => simp [eval_node, ih₀, ih₁]

private theorem depth_substTree_le {m n : ℕ} (ψ : Fin n → Bool ⊕ Fin m)
    (t : DecisionTree (Fin n) Bool) :
    (substTree ψ t).depth ≤ t.depth := by
  induction t with
  | leaf b => exact le_rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [substTree, depth_node]
    cases ψ i with
    | inl b => cases b <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    | inr j => simp only [depth_node]; omega

/-- Decision tree complexity does not increase under restriction and identification of variables. -/
theorem decisionTreeComplexity_comp_substInput_le {m n : ℕ} (f : BooleanFunction n)
    (ψ : Fin n → Bool ⊕ Fin m) :
    DecisionTree.complexity (f ∘ substInput ψ) ≤ DecisionTree.complexity f := by
  obtain ⟨t, ht, hd⟩ := exists_computes_depth_eq_complexity f
  refine (complexity_le_depth (t := substTree ψ t) fun x ↦ ?_).trans
    ((depth_substTree_le ψ t).trans hd.le)
  rw [eval_substTree, ht, Function.comp_apply]

/-- Filling a partial assignment is a special case of `substInput`. -/
theorem fill_eq_substInput {n : ℕ} (ρ : BitString.PartialAssignment (Fin n)) (x : BitString n) :
    ρ.fill x = substInput (fun i ↦ match ρ i with | some b => .inl b | none => .inr i) x := by
  funext i
  cases hρ : ρ i <;> simp [PartialAssignment.fill, substInput, hρ]

/-- Sensitivity does not increase under subcube restriction. -/
theorem sensitivity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    sensitivity (f ∘ ρ.fill) ≤ sensitivity f := by
  refine Finset.sup_le fun x _ ↦ ?_
  have hsub : sensitiveCoords (f ∘ ρ.fill) x ⊆ sensitiveCoords f (ρ.fill x) := by
    intro i hi
    have hsi : IsSensitiveCoord (f ∘ ρ.fill) x i := mem_sensitiveCoords.1 hi
    rw [mem_sensitiveCoords]
    cases hρ : ρ i with
    | none =>
      change f (Function.update (ρ.fill x) i (!(ρ.fill x i))) ≠ f (ρ.fill x)
      rw [PartialAssignment.fill_of_eq_none hρ, ← PartialAssignment.fill_update_of_eq_none hρ]
      exact hsi
    | some b =>
      exfalso
      apply hsi
      have hne : ρ i ≠ none := by simp [hρ]
      simp [Function.comp_apply, PartialAssignment.fill_update_of_ne_none hne]
  exact (card_le_card hsub).trans (sensitivityAt_le_sensitivity f _)

/-- Block sensitivity does not increase under subcube restriction. -/
theorem blockSensitivity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    blockSensitivity (f ∘ ρ.fill) ≤ blockSensitivity f := by
  have hfun : f ∘ ρ.fill = f ∘ substInput
      (fun i ↦ match ρ i with | some b => .inl b | none => .inr i) :=
    funext fun x ↦ congrArg f (fill_eq_substInput ρ x)
  rw [hfun]
  exact blockSensitivity_comp_substInput_le f _

/-- One-sided block sensitivity does not increase under subcube restriction. -/
theorem blockSensitivityFor_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) (b : Bool) :
    blockSensitivityFor (f ∘ ρ.fill) b ≤ blockSensitivityFor f b := by
  classical
  refine Finset.sup_le fun x hx ↦ ?_
  have hfx : f (ρ.fill x) = b := (mem_filter.1 hx).2
  refine (Finset.sup_le fun F hF ↦ ?_).trans (blockSensitivityAt_le_blockSensitivityFor hfx)
  rw [mem_sensitiveFamilies] at hF
  have hfill_flip (B : Block n) :
      ρ.fill (flipBlock B x) = flipBlock (B ∩ ρ.free) (ρ.fill x) := by
    funext i
    by_cases hρ : ρ i = none
    · have hi : i ∈ ρ.free := PartialAssignment.mem_free.2 hρ
      by_cases hiB : i ∈ B <;> simp [hi, hiB, hρ]
    · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hρ
      have hi : i ∉ ρ.free := by simp [hc]
      simp [hc, hi]
  have hsens (B : Block n) (hB : B ∈ F) :
      IsSensitiveBlock f (ρ.fill x) (B ∩ ρ.free) := by
    change f (flipBlock (B ∩ ρ.free) (ρ.fill x)) ≠ f (ρ.fill x)
    rw [← hfill_flip]
    exact hF.1 B hB
  have hinj : Set.InjOn (· ∩ ρ.free) (F : Set (Block n)) := fun B₁ hB₁ B₂ hB₂ heq ↦ by
    dsimp only at heq
    by_contra hne
    obtain ⟨i, hi⟩ := (hsens B₁ hB₁).nonempty
    exact disjoint_left.1 (hF.2 hB₁ hB₂ hne) (mem_inter.1 hi).1 (mem_inter.1 (heq ▸ hi)).1
  rw [← card_image_of_injOn hinj]
  refine card_le_blockSensitivityAt ⟨fun C hC ↦ ?_, ?_⟩
  · obtain ⟨B, hB, rfl⟩ := mem_image.1 hC
    exact hsens B hB
  · rw [coe_image]
    exact hF.2.image_of_le fun _ ↦ inter_subset_left

/-- Degree does not increase under subcube restriction. -/
theorem degree_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    degree (f ∘ ρ.fill) ≤ degree f := by
  have hfun : f ∘ ρ.fill = f ∘ substInput
      (fun i ↦ match ρ i with | some b => .inl b | none => .inr i) :=
    funext fun x ↦ congrArg f (fill_eq_substInput ρ x)
  rw [hfun]
  exact degree_comp_substInput_le f _

/-- Certificate complexity does not increase under subcube restriction. -/
theorem certificateComplexity_comp_fill_le {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    certificateComplexity (f ∘ ρ.fill) ≤ certificateComplexity f := by
  have hfun : f ∘ ρ.fill = f ∘ substInput
      (fun i ↦ match ρ i with | some b => .inl b | none => .inr i) :=
    funext fun x ↦ congrArg f (fill_eq_substInput ρ x)
  rw [hfun]
  exact certificateComplexity_comp_substInput_le f _

/-- Identification of variables `i` and `j` in `f`: sets coordinate `j` equal to coordinate `i`. -/
def identifyVars {n : ℕ} (i j : Fin n) (f : BooleanFunction n) : BooleanFunction n :=
  fun x ↦ f (Function.update x j (x i))

/-- Identification of variables is a special case of `substInput`. -/
theorem identifyVars_eq_comp_substInput {n : ℕ} (i j : Fin n) (f : BooleanFunction n) :
    identifyVars i j f =
      f ∘ substInput (fun k ↦ if k = j then .inr i else .inr k) := by
  funext x
  simp only [identifyVars, Function.comp_apply]
  congr 1
  funext k
  by_cases hk : k = j <;> simp [substInput, hk]

/-! ### Proposition `prop:basic_facts` parts (1)–(8) -/

/-- **Proposition `prop:basic_facts` (1)**: for every Boolean function `f` and input `x`,
`s(f, x) ≤ bs(f, x) ≤ fbs(f, x) ≤ C(f, x) ≤ D(f)`. -/
theorem prop_basic_facts_chain {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    (sensitivityAt f x : ℝ) ≤ (blockSensitivityAt f x : ℝ) ∧
    (blockSensitivityAt f x : ℝ) ≤ fractionalBlockSensitivityAt f x ∧
    fractionalBlockSensitivityAt f x ≤ (certificateComplexityAt f x : ℝ) ∧
    (certificateComplexityAt f x : ℝ) ≤ (DecisionTree.complexity f : ℝ) :=
  ⟨by exact_mod_cast sensitivityAt_le_blockSensitivityAt f x,
   blockSensitivityAt_le_fractionalBlockSensitivityAt f x,
   fractionalBlockSensitivityAt_le_certificateComplexityAt f x,
   by exact_mod_cast ((certificateComplexityAt_le_certificateComplexity f x).trans
     (certificateComplexity_le_complexity f))⟩

/-- **Proposition `prop:basic_facts` (2)–(6)**: classical polynomial inequalities among
`C`, `bs`, `deg`, and `D`, recalled directly from `CslibFrontier`. -/
theorem prop_basic_facts_poly {n : ℕ} (f : BooleanFunction n) :
    certificateComplexity f ≤ blockSensitivity f ^ 2 ∧
    blockSensitivity f ≤ 2 * degree f ^ 2 ∧
    DecisionTree.complexity f ≤ certificateComplexity f * blockSensitivity f ∧
    DecisionTree.complexity f ≤ degree f * blockSensitivity f ∧
    degree f ≤ DecisionTree.complexity f :=
  ⟨certificateComplexity_le_blockSensitivity_sq f,
   blockSensitivity_le_two_mul_degree_sq f,
   complexity_le_certificateComplexity_mul_blockSensitivity f,
   complexity_le_degree_mul_blockSensitivity f,
   degree_le_complexity f⟩

/-- **Proposition `prop:basic_facts` (7)**: `s, bs, fbs, C, C_min^*, deg, D` do not increase
under restriction to any subcube. -/
theorem prop_basic_facts_restrict {n : ℕ} (f : BooleanFunction n)
    (ρ : BitString.PartialAssignment (Fin n)) :
    sensitivity (f ∘ ρ.fill) ≤ sensitivity f ∧
    blockSensitivity (f ∘ ρ.fill) ≤ blockSensitivity f ∧
    fractionalBlockSensitivity (f ∘ ρ.fill) ≤ fractionalBlockSensitivity f ∧
    certificateComplexity (f ∘ ρ.fill) ≤ certificateComplexity f ∧
    maximinCertificateComplexity (f ∘ ρ.fill) ≤ maximinCertificateComplexity f ∧
    degree (f ∘ ρ.fill) ≤ degree f ∧
    DecisionTree.complexity (f ∘ ρ.fill) ≤ DecisionTree.complexity f :=
  ⟨sensitivity_comp_fill_le f ρ,
   blockSensitivity_comp_fill_le f ρ,
   fractionalBlockSensitivity_comp_fill_le f ρ,
   certificateComplexity_comp_fill_le f ρ,
   maximinCertificateComplexity_comp_fill_le f ρ,
   degree_comp_fill_le f ρ,
   complexity_comp_fill_le ρ f⟩

/-- **Proposition `prop:basic_facts` (8)**: `bs, deg, C, D` do not increase under identification
of variables. -/
theorem prop_basic_facts_identify {n : ℕ} (f : BooleanFunction n) (i j : Fin n) :
    blockSensitivity (identifyVars i j f) ≤ blockSensitivity f ∧
    degree (identifyVars i j f) ≤ degree f ∧
    certificateComplexity (identifyVars i j f) ≤ certificateComplexity f ∧
    DecisionTree.complexity (identifyVars i j f) ≤ DecisionTree.complexity f := by
  rw [identifyVars_eq_comp_substInput]
  exact ⟨blockSensitivity_comp_substInput_le f _,
    degree_comp_substInput_le f _,
    certificateComplexity_comp_substInput_le f _,
    decisionTreeComplexity_comp_substInput_le f _⟩

end Papers.arxiv_2209_08042
