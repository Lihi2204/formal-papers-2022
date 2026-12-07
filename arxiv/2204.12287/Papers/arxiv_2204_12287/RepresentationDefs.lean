module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Gao Chen, Yuchen Ding, "Quantitative
   results of the Romanov type representation functions", arXiv:2204.12287 (v4),
   https://arxiv.org/abs/2204.12287, DOI: https://doi.org/10.1093/qmath/haad022. Original paper
   copyright (c) 2022-2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.NormNum.Prime

/-!
# Romanov-Type Representation Functions and Counting Foundations

Foundational definitions, counting-function APIs, pair-set cardinality equivalences, concrete
de Polignac and Erdős benchmark evaluations, and higher-power upper-bound and density-zero theorems
for Yong-Gao Chen and Yuchen Ding, *Quantitative results of the Romanov type representation
functions* (`arXiv:2204.12287v4`), proved under standard Lean axioms.

## Main declarations

- **Subset and sequence counting functions**:
  - `Romanov.setCount`, `Romanov.setCount_def`, `Romanov.setCount_eq_card_filter`,
    `Romanov.setCount_eq_ncard`, `Romanov.setCount_empty`, `Romanov.setCount_zero`,
    `Romanov.setCount_eq_zero_of_lt_one`, `Romanov.setCount_mono_set`, `Romanov.setCount_mono`,
    `Romanov.setCount_le_floor`.
  - `Romanov.seqCount`, `Romanov.seqCount_def`, `Romanov.seqCount_eq_zero_of_lt_one`,
    `Romanov.seqCount_zero_of_pos`, `Romanov.seqCount_mono`, `Romanov.seqCount_eq_setCount_range`,
    `Romanov.filter_range_le_eq_range_seqCount`, `Romanov.lt_seqCount_iff`,
    `Romanov.lt_seqCount_natCast_iff`.
- **Romanov-type representation functions**:
  - `Romanov.erdosRepFun`, `Romanov.erdosRepFun_def`, `Romanov.erdosRepFun_eq_ncard`,
    `Romanov.erdosRepFun_eq_addRepFun`.
  - `Romanov.powTwoRepFun`, `Romanov.powTwoRepFun_def`, `Romanov.powTwoRepFun_eq_card_filter`,
    `Romanov.powTwoRepFun_eq_ncard`, `Romanov.powTwoRepFun_posNat`, `Romanov.powTwoRepFun_univ`,
    `Romanov.powTwoRepFun_eq_addSetRepFun_image`.
  - `Romanov.addSetRepFun`, `Romanov.addSetRepFun_def`, `Romanov.addSetRepFun_eq_card_filter`,
    `Romanov.addSetRepFun_eq_ncard`.
  - `Romanov.addRepFun`, `Romanov.addRepFun_def`, `Romanov.addRepFun_eq_ncard`,
    `Romanov.addRepFun_eq_ncard_pairs`, `Romanov.addRepFun_eq_addSetRepFun_range`.
  - `Romanov.extRepFun`, `Romanov.extRepFun_def`, `Romanov.extRepFun_eq_ncard`,
    `Romanov.extRepFun_eq_ncard_pairs`, `Romanov.extRepFun_const_one`,
    `Romanov.extRepFun_eq_addRepFun_of_forall_eq_one`.
  - `Romanov.powerTwoRepFun`, `Romanov.powerTwoRepFun_def`, `Romanov.powerTwoRepFun_eq_ncard`,
    `Romanov.powerTwoRepFun_one_eq_erdosRepFun`, `Romanov.powerTwoRepFun_eq_addRepFun`,
    `Romanov.powerTwoRepFunWithZero`, `Romanov.powerTwoRepFunWithZero_def`,
    `Romanov.powerTwoRepFunWithZero_eq_ncard`, `Romanov.powerTwoRepFunWithZero_eq_addRepFun`,
    `Romanov.powerTwoRepFun_le_powerTwoRepFunWithZero`,
    `Romanov.powerTwoRepFunWithZero_le_succ`.
- **Concrete benchmarks and higher-power asymptotic density zero**:
  - `Romanov.erdosRepFun_127_eq_zero`, `Romanov.not_exists_prime_add_two_pow_eq_127`,
    `Romanov.erdosRepFun_959_eq_zero`, `Romanov.not_exists_prime_add_two_pow_eq_959`,
    `Romanov.erdos_105_all_prime`, `Romanov.erdosRepFun_105_eq_six`.
  - `Romanov.exists_card_powerTwoRepFun_pos_le`,
    `Romanov.tendsto_card_powerTwoRepFun_pos_div_zero`,
    `Romanov.tendsto_card_powerTwoRepFun_pos_div_nat_zero`,
    `Romanov.exists_card_powerTwoRepFunWithZero_pos_le`,
    `Romanov.tendsto_card_powerTwoRepFunWithZero_pos_div_zero`.

## Source correspondence

- `main.tex`:
  - Section 1 counting function $\mathscr{A}(x) = |\mathscr{A} \cap [1, x]|$ (line 162):
    `Romanov.setCount`, `Romanov.seqCount`, `Romanov.seqCount_eq_setCount_range`,
    `Romanov.lt_seqCount_iff`.
  - Section 1 representation functions $f(n)$ (line 146), $f_{2^{\mathscr{A}}}(n)$ (line 158),
    $f_{\mathscr{A}}(n)$ (line 198), $f_{\mathscr{A}, \mathscr{L}}(n)$ (lines 235–236), and
    $f_\ell(n)$ (line 262): `Romanov.erdosRepFun`, `Romanov.powTwoRepFun`, `Romanov.addSetRepFun`,
    `Romanov.addRepFun`, `Romanov.extRepFun`, `Romanov.powerTwoRepFun`,
    `Romanov.powerTwoRepFunWithZero`.
  - Section 1 de Polignac counterexamples $127$ and $959$ (line 132) and Erdős exceptional
    integer $105$ (lines 172–174): `Romanov.erdosRepFun_127_eq_zero`,
    `Romanov.erdosRepFun_959_eq_zero`, `Romanov.erdos_105_all_prime`,
    `Romanov.erdosRepFun_105_eq_six`.
  - Section 1, Remark 1.2 (lines 271–278): `Romanov.exists_card_powerTwoRepFun_pos_le`,
    `Romanov.tendsto_card_powerTwoRepFun_pos_div_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12287

namespace Romanov

/-! ### Subset and sequence counting functions -/

/-- For a subset `A ⊆ ℕ` and a real cutoff `x`, `setCount A x` counts the positive integers in `A`
that do not exceed `x`, i.e., `|A ∩ [1, x]|`. -/
@[expose] noncomputable def setCount (A : Set ℕ) (x : ℝ) : ℕ := by
  classical exact ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card

/-- Unfolds `setCount` to the cardinality of `(Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)`. -/
theorem setCount_def (A : Set ℕ) (x : ℝ) :
    setCount A x = by classical exact ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card := rfl

/-- Evaluates `setCount A x` using any decidability instance on membership in `A`. -/
theorem setCount_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (x : ℝ) :
    setCount A x = ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)).card := by
  rw [setCount_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Expresses `setCount A x` as the `Set.ncard` of `{n : ℕ | n ∈ A ∧ 1 ≤ n ∧ (n : ℝ) ≤ x}`. -/
theorem setCount_eq_ncard (A : Set ℕ) (x : ℝ) :
    setCount A x = {n : ℕ | n ∈ A ∧ 1 ≤ n ∧ (n : ℝ) ≤ x}.ncard := by
  classical
  rw [setCount_eq_card_filter]
  have hEq : {n : ℕ | n ∈ A ∧ 1 ≤ n ∧ (n : ℝ) ≤ x} = ↑((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ A)) := by
    ext n
    simp only [Set.mem_ofPred, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hnA, h1, hnx⟩ ↦ ?_, fun ⟨⟨h1, hfl⟩, hnA⟩ ↦ ?_⟩
    · have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ (n : ℝ)) hnx
      exact ⟨⟨h1, (Nat.le_floor_iff hx0).mpr hnx⟩, hnA⟩
    · have hx0 : 0 ≤ x := by
        by_contra! hneg
        rw [Nat.floor_of_nonpos hneg.le] at hfl
        omega
      exact ⟨hnA, h1, (Nat.le_floor_iff hx0).mp hfl⟩
  rw [hEq, Set.ncard_coe_finset]

@[simp, grind =]
theorem setCount_empty (x : ℝ) : setCount ∅ x = 0 := by rw [setCount_eq_card_filter]; simp

@[simp, grind =]
theorem setCount_zero (A : Set ℕ) : setCount A 0 = 0 := by
  classical rw [setCount_eq_card_filter]; simp

/-- Whenever `x < 1`, `setCount A x` vanishes because `[1, x]` contains no positive integers. -/
theorem setCount_eq_zero_of_lt_one {A : Set ℕ} {x : ℝ} (hx : x < 1) : setCount A x = 0 := by
  classical
  rw [setCount_eq_card_filter]
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  simp [hfl]

/-- Inclusion monotonicity of `setCount` in the subset argument. -/
theorem setCount_mono_set {A B : Set ℕ} (hAB : A ⊆ B) (x : ℝ) :
    setCount A x ≤ setCount B x := by
  classical
  rw [setCount_eq_card_filter, setCount_eq_card_filter]
  refine Finset.card_le_card fun n hn ↦ ?_
  simp only [Finset.mem_filter] at hn ⊢
  exact ⟨hn.1, hAB hn.2⟩

/-- Cutoff monotonicity of `setCount A`. -/
theorem setCount_mono (A : Set ℕ) : Monotone (setCount A) := by
  intro x y hxy
  classical
  rw [setCount_eq_card_filter, setCount_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right
    (Nat.floor_mono hxy)))

/-- Upper bound `setCount A x ≤ ⌊x⌋₊`. -/
theorem setCount_le_floor (A : Set ℕ) (x : ℝ) : setCount A x ≤ ⌊x⌋₊ := by
  classical
  rw [setCount_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- For a sequence `a : ℕ → ℕ` and a real cutoff `x`, `seqCount a x` counts indices
`i ≤ ⌊x⌋₊` satisfying `(a i : ℝ) ≤ x`. -/
@[expose] noncomputable def seqCount (a : ℕ → ℕ) (x : ℝ) : ℕ :=
  ((Finset.range (⌊x⌋₊ + 1)).filter (fun i : ℕ ↦ (a i : ℝ) ≤ x)).card

/-- Unfolds `seqCount` to its filtered range cardinality. -/
theorem seqCount_def (a : ℕ → ℕ) (x : ℝ) :
    seqCount a x = ((Finset.range (⌊x⌋₊ + 1)).filter (fun i : ℕ ↦ (a i : ℝ) ≤ x)).card := rfl

/-- For a sequence of positive integers, `seqCount a x = 0` whenever `x < 1`. -/
theorem seqCount_eq_zero_of_lt_one {a : ℕ → ℕ} (hpos : ∀ i, 1 ≤ a i) {x : ℝ} (hx : x < 1) :
    seqCount a x = 0 := by
  rw [seqCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  have h1 : (1 : ℝ) ≤ (a i : ℝ) := Nat.one_le_cast.mpr (hpos i)
  linarith

/-- For a sequence of positive integers, `seqCount a 0 = 0`. -/
theorem seqCount_zero_of_pos {a : ℕ → ℕ} (hpos : ∀ i, 1 ≤ a i) : seqCount a 0 = 0 :=
  seqCount_eq_zero_of_lt_one hpos zero_lt_one

/-- Cutoff monotonicity of `seqCount a`. -/
theorem seqCount_mono (a : ℕ → ℕ) : Monotone (seqCount a) := by
  intro x y hxy
  rw [seqCount_def, seqCount_def]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 (Nat.add_le_add_right (Nat.floor_mono hxy) 1), hi.2.trans hxy⟩

private lemma index_succ_le_of_strictMono_pos {a : ℕ → ℕ} (ha : StrictMono a)
    (hpos : ∀ i, 1 ≤ a i) : ∀ i : ℕ, i + 1 ≤ a i
  | 0 => hpos 0
  | i + 1 => Nat.succ_le_of_lt
      (lt_of_le_of_lt (index_succ_le_of_strictMono_pos ha hpos i) (ha (Nat.lt_succ_self i)))

/-- When `a` is strictly increasing with positive values, `seqCount a x` coincides with
`setCount (Set.range a) x` for every real `x`. -/
@[simp]
theorem seqCount_eq_setCount_range {a : ℕ → ℕ} (ha : StrictMono a) (hpos : ∀ i, 1 ≤ a i)
    (x : ℝ) : seqCount a x = setCount (Set.range a) x := by
  classical
  rw [seqCount_def, setCount_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ a i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have h1 : (1 : ℝ) ≤ (a i : ℝ) := Nat.one_le_cast.mpr (hpos i)
    have hx0 : 0 ≤ x := le_trans zero_le_one (h1.trans hi.2)
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_range]
    exact ⟨⟨hpos i, (Nat.le_floor_iff hx0).mpr hi.2⟩, i, rfl⟩
  · intro i _ j _ hij
    exact ha.injective hij
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_range] at hm
    rcases hm with ⟨⟨hm1, hmfl⟩, i, rfl⟩
    have hx0 : 0 ≤ x := by
      by_contra! hneg
      rw [Nat.floor_of_nonpos hneg.le] at hmfl
      omega
    have hi_le : i + 1 ≤ ⌊x⌋₊ := (index_succ_le_of_strictMono_pos ha hpos i).trans hmfl
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      (Nat.le_floor_iff hx0).mp hmfl⟩, rfl⟩

/-- For a strictly increasing sequence, the filtered index set defining `seqCount a x`
is the contiguous initial segment `Finset.range (seqCount a x)`. -/
theorem filter_range_le_eq_range_seqCount {a : ℕ → ℕ} (ha : StrictMono a) (x : ℝ) :
    (Finset.range (⌊x⌋₊ + 1)).filter (fun i : ℕ ↦ (a i : ℝ) ≤ x) =
      Finset.range (seqCount a x) := by
  set s := (Finset.range (⌊x⌋₊ + 1)).filter (fun i : ℕ ↦ (a i : ℝ) ≤ x)
  have hsub : s ⊆ Finset.range s.card := by
    intro i hi
    simp only [s, Finset.mem_filter, Finset.mem_range] at hi
    have hinit : Finset.range (i + 1) ⊆ s := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hji : j ≤ i := by omega
      have haj : (a j : ℝ) ≤ (a i : ℝ) := Nat.cast_le.mpr (ha.monotone hji)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), haj.trans hi.2⟩
    have hcard : i + 1 ≤ s.card := by
      simpa only [Finset.card_range] using Finset.card_le_card hinit
    exact Finset.mem_range.mpr hcard
  exact Finset.eq_of_subset_of_card_le hsub (by simp [seqCount_def, s])

/-- For a strictly increasing sequence `a` of positive integers and `0 ≤ x`, an index `i` satisfies
`i < seqCount a x` if and only if `(a i : ℝ) ≤ x`. -/
theorem lt_seqCount_iff {a : ℕ → ℕ} (ha : StrictMono a) (hpos : ∀ i, 1 ≤ a i) {x : ℝ}
    (hx : 0 ≤ x) {i : ℕ} : i < seqCount a x ↔ (a i : ℝ) ≤ x := by
  rw [← Finset.mem_range, ← filter_range_le_eq_range_seqCount ha x, Finset.mem_filter,
    Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun hai ↦ ⟨?_, hai⟩⟩
  have hfl : a i ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx).mpr hai
  have hi_le : i + 1 ≤ a i := index_succ_le_of_strictMono_pos ha hpos i
  omega

/-- Natural-cutoff specialization of `lt_seqCount_iff`: `i < seqCount a n ↔ a i ≤ n`. -/
theorem lt_seqCount_natCast_iff {a : ℕ → ℕ} (ha : StrictMono a) (hpos : ∀ i, 1 ≤ a i) {n i : ℕ} :
    i < seqCount a (n : ℝ) ↔ a i ≤ n := by
  rw [lt_seqCount_iff ha hpos (Nat.cast_nonneg n), Nat.cast_le]

/-! ### Romanov-type representation functions -/

private lemma card_filter_eq_ncard_pairs (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (Q : ℕ → Prop) (f g : ℕ → ℕ)
    (hfwd : ∀ k ∈ s, P k → f k ≤ g k → (g k - f k).Prime → Q k)
    (hbwd : ∀ p k : ℕ, p.Prime → Q k → g k = p + f k → k ∈ s ∧ P k) :
    (s.filter (fun k : ℕ ↦ P k ∧ f k ≤ g k ∧ (g k - f k).Prime)).card =
      {(p, k) : ℕ × ℕ | p.Prime ∧ Q k ∧ g k = p + f k}.ncard := by
  set u := s.filter (fun k : ℕ ↦ P k ∧ f k ≤ g k ∧ (g k - f k).Prime)
  set T : Finset (ℕ × ℕ) := u.image (fun k : ℕ ↦ (g k - f k, k))
  have hEq : {(p, k) : ℕ × ℕ | p.Prime ∧ Q k ∧ g k = p + f k} = (T : Set (ℕ × ℕ)) := by
    ext ⟨p, k⟩
    simp only [Set.mem_ofPred, T, u, Finset.coe_image, Set.mem_image, Finset.mem_coe,
      Finset.mem_filter, Prod.mk.injEq]
    refine ⟨fun ⟨hp, hQ, hsum⟩ ↦ ?_, ?_⟩
    · obtain ⟨hks, hPk⟩ := hbwd p k hp hQ hsum
      exact ⟨k, ⟨hks, hPk, by omega, by rwa [show g k - f k = p by omega]⟩, by omega, rfl⟩
    · rintro ⟨k', ⟨hk's, hPk', hle, hpr⟩, hpEq, rfl⟩
      subst hpEq
      exact ⟨hpr, hfwd k' hk's hPk' hle hpr, by omega⟩
  rw [hEq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]

/-- Erdős–Romanov representation function counting pairs `(p, k)` with `p` prime, `1 ≤ k`,
and `n = p + 2 ^ k`. -/
@[expose] def erdosRepFun (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun k : ℕ ↦ 2 ^ k ≤ n ∧ (n - 2 ^ k).Prime)).card

/-- Unfolds `erdosRepFun` to its filtered interval cardinality. -/
theorem erdosRepFun_def (n : ℕ) :
    erdosRepFun n =
      ((Finset.Icc 1 n).filter (fun k : ℕ ↦ 2 ^ k ≤ n ∧ (n - 2 ^ k).Prime)).card := rfl

@[simp, grind =]
theorem erdosRepFun_zero : erdosRepFun 0 = 0 := rfl

/-- Pair-set cardinality formula `erdosRepFun n = #{(p, k) | p.Prime ∧ 1 ≤ k ∧ n = p + 2 ^ k}`. -/
theorem erdosRepFun_eq_ncard (n : ℕ) :
    erdosRepFun n = {(p, k) : ℕ × ℕ | p.Prime ∧ 1 ≤ k ∧ n = p + 2 ^ k}.ncard := by
  rw [erdosRepFun_def]
  have hrew :
      ((Finset.Icc 1 n).filter (fun k : ℕ ↦ 2 ^ k ≤ n ∧ (n - 2 ^ k).Prime)) =
        ((Finset.Icc 1 n).filter (fun k : ℕ ↦ True ∧ 2 ^ k ≤ n ∧ (n - 2 ^ k).Prime)) := by
    simp
  rw [hrew]
  refine card_filter_eq_ncard_pairs (Finset.Icc 1 n) (fun _ ↦ True) (1 ≤ ·) (2 ^ ·) (fun _ ↦ n)
    (fun k hk _ _ _ ↦ (Finset.mem_Icc.mp hk).1) (fun _ k _ hk hsum ↦ ?_)
  have hlt : k < 2 ^ k := k.lt_two_pow_self
  exact ⟨Finset.mem_Icc.mpr ⟨hk, by omega⟩, trivial⟩

/-- Subset-exponent power-of-two representation function counting pairs `(p, a)` with `p` prime,
`a ∈ A`, `1 ≤ a`, and `n = p + 2 ^ a`. -/
@[expose] noncomputable def powTwoRepFun (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ 2 ^ a ≤ n ∧ (n - 2 ^ a).Prime)).card

/-- Unfolds `powTwoRepFun` to its filtered interval cardinality. -/
theorem powTwoRepFun_def (A : Set ℕ) (n : ℕ) :
    powTwoRepFun A n = by
      classical
      exact ((Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ 2 ^ a ≤ n ∧ (n - 2 ^ a).Prime)).card :=
  rfl

/-- Evaluates `powTwoRepFun A n` using any decidability instance on membership in `A`. -/
theorem powTwoRepFun_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    powTwoRepFun A n =
      ((Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ 2 ^ a ≤ n ∧ (n - 2 ^ a).Prime)).card := by
  rw [powTwoRepFun_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

@[simp, grind =]
theorem powTwoRepFun_empty (n : ℕ) : powTwoRepFun ∅ n = 0 := by
  rw [powTwoRepFun_eq_card_filter]; simp

@[simp, grind =]
theorem powTwoRepFun_zero (A : Set ℕ) : powTwoRepFun A 0 = 0 := by
  classical rw [powTwoRepFun_eq_card_filter]; simp

/-- Monotonicity of `powTwoRepFun` in the exponent subset `A`. -/
theorem powTwoRepFun_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    powTwoRepFun A n ≤ powTwoRepFun B n := by
  classical
  rw [powTwoRepFun_eq_card_filter, powTwoRepFun_eq_card_filter]
  refine Finset.card_le_card fun a ha ↦ ?_
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, hAB ha.2.1, ha.2.2⟩

/-- Pair-set cardinality formula for `powTwoRepFun A n`. -/
theorem powTwoRepFun_eq_ncard (A : Set ℕ) (n : ℕ) :
    powTwoRepFun A n = {(p, a) : ℕ × ℕ | p.Prime ∧ a ∈ A ∧ 1 ≤ a ∧ n = p + 2 ^ a}.ncard := by
  classical
  rw [powTwoRepFun_eq_card_filter]
  have hEq :
      {(p, a) : ℕ × ℕ | p.Prime ∧ a ∈ A ∧ 1 ≤ a ∧ n = p + 2 ^ a} =
        {(p, a) : ℕ × ℕ | p.Prime ∧ (a ∈ A ∧ 1 ≤ a) ∧ n = p + 2 ^ a} := by
    ext ⟨p, a⟩
    simp only [Set.mem_ofPred, and_assoc]
  rw [hEq]
  refine card_filter_eq_ncard_pairs (Finset.Icc 1 n) (· ∈ A) (fun a ↦ a ∈ A ∧ 1 ≤ a)
    (2 ^ ·) (fun _ ↦ n)
    (fun a ha haA _ _ ↦ ⟨haA, (Finset.mem_Icc.mp ha).1⟩) (fun _ a _ ha hsum ↦ ?_)
  have hlt : a < 2 ^ a := a.lt_two_pow_self
  exact ⟨Finset.mem_Icc.mpr ⟨ha.2, by omega⟩, ha.1⟩

/-- Whenever `A` contains every positive integer, `powTwoRepFun A n = erdosRepFun n`. -/
theorem powTwoRepFun_eq_erdosRepFun_of_mem {A : Set ℕ} (hA : ∀ k, 1 ≤ k → k ∈ A) (n : ℕ) :
    powTwoRepFun A n = erdosRepFun n := by
  classical
  rw [powTwoRepFun_eq_card_filter, erdosRepFun_def]
  congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hA k hk1, h⟩⟩

/-- On the set `{k : ℕ | 1 ≤ k}` of positive integers, `powTwoRepFun` equals `erdosRepFun`. -/
@[simp]
theorem powTwoRepFun_posNat (n : ℕ) : powTwoRepFun {k : ℕ | 1 ≤ k} n = erdosRepFun n :=
  powTwoRepFun_eq_erdosRepFun_of_mem (fun _ hk ↦ hk) n

@[simp]
theorem powTwoRepFun_univ (n : ℕ) : powTwoRepFun Set.univ n = erdosRepFun n :=
  powTwoRepFun_eq_erdosRepFun_of_mem (fun _ _ ↦ trivial) n

/-- Additive representation function for a subset `A ⊆ ℕ`, counting pairs `(p, a)` with `p` prime,
`a ∈ A`, `1 ≤ a`, and `n = p + a`. -/
@[expose] noncomputable def addSetRepFun (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ (n - a).Prime)).card

/-- Unfolds `addSetRepFun` to its filtered interval cardinality. -/
theorem addSetRepFun_def (A : Set ℕ) (n : ℕ) :
    addSetRepFun A n = by
      classical exact ((Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ (n - a).Prime)).card :=
  rfl

/-- Evaluates `addSetRepFun A n` using any decidability instance on membership in `A`. -/
theorem addSetRepFun_eq_card_filter (A : Set ℕ) [DecidablePred (· ∈ A)] (n : ℕ) :
    addSetRepFun A n = ((Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ (n - a).Prime)).card := by
  rw [addSetRepFun_def]
  congr 1
  exact Finset.filter_congr_decidable _ _ _

@[simp, grind =]
theorem addSetRepFun_empty (n : ℕ) : addSetRepFun ∅ n = 0 := by
  rw [addSetRepFun_eq_card_filter]; simp

@[simp, grind =]
theorem addSetRepFun_zero (A : Set ℕ) : addSetRepFun A 0 = 0 := by
  classical rw [addSetRepFun_eq_card_filter]; simp

/-- Monotonicity of `addSetRepFun` in the summand subset `A`. -/
theorem addSetRepFun_mono {A B : Set ℕ} (hAB : A ⊆ B) (n : ℕ) :
    addSetRepFun A n ≤ addSetRepFun B n := by
  classical
  rw [addSetRepFun_eq_card_filter, addSetRepFun_eq_card_filter]
  refine Finset.card_le_card fun a ha ↦ ?_
  simp only [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, hAB ha.2.1, ha.2.2⟩

/-- Pair-set cardinality formula for `addSetRepFun A n`. -/
theorem addSetRepFun_eq_ncard (A : Set ℕ) (n : ℕ) :
    addSetRepFun A n = {(p, a) : ℕ × ℕ | p.Prime ∧ a ∈ A ∧ 1 ≤ a ∧ n = p + a}.ncard := by
  classical
  rw [addSetRepFun_eq_card_filter]
  have hfilt :
      (Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ (n - a).Prime) =
        (Finset.Icc 1 n).filter (fun a : ℕ ↦ a ∈ A ∧ a ≤ n ∧ (n - a).Prime) := by
    refine Finset.filter_congr fun a ha ↦ ?_
    have han : a ≤ n := (Finset.mem_Icc.mp ha).2
    exact ⟨fun ⟨hA, hp⟩ ↦ ⟨hA, han, hp⟩, fun ⟨hA, _, hp⟩ ↦ ⟨hA, hp⟩⟩
  have hEq :
      {(p, a) : ℕ × ℕ | p.Prime ∧ a ∈ A ∧ 1 ≤ a ∧ n = p + a} =
        {(p, a) : ℕ × ℕ | p.Prime ∧ (a ∈ A ∧ 1 ≤ a) ∧ n = p + a} := by
    ext ⟨p, a⟩
    simp only [Set.mem_ofPred, and_assoc]
  rw [hfilt, hEq]
  exact card_filter_eq_ncard_pairs (Finset.Icc 1 n) (· ∈ A) (fun a ↦ a ∈ A ∧ 1 ≤ a)
    (fun a ↦ a) (fun _ ↦ n)
    (fun a ha haA _ _ ↦ ⟨haA, (Finset.mem_Icc.mp ha).1⟩)
    (fun _ a _ ha hsum ↦ ⟨Finset.mem_Icc.mpr ⟨ha.2, by omega⟩, ha.1⟩)

/-- For a subset `A` of positive integers, `powTwoRepFun A n` equals
`addSetRepFun ((2 ^ ·) '' A) n`. -/
theorem powTwoRepFun_eq_addSetRepFun_image {A : Set ℕ} (hA : ∀ a ∈ A, 1 ≤ a) (n : ℕ) :
    powTwoRepFun A n = addSetRepFun ((2 ^ ·) '' A) n := by
  classical
  rw [powTwoRepFun_eq_card_filter, addSetRepFun_eq_card_filter]
  refine Finset.card_bij (fun a _ ↦ 2 ^ a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
    exact ⟨⟨Nat.one_le_two_pow, ha.2.2.1⟩, Set.mem_image_of_mem _ ha.2.1, ha.2.2.2⟩
  · intro a₁ _ a₂ _ hEq
    exact Nat.pow_right_injective (by decide : 1 < 2) hEq
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_image] at hb
    rcases hb with ⟨⟨_, hbn⟩, ⟨a, haA, rfl⟩, hpr⟩
    have ha1 : 1 ≤ a := hA a haA
    have halt : a < 2 ^ a := a.lt_two_pow_self
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by omega⟩, haA, hbn, hpr⟩, rfl⟩

/-- Sequence additive representation function counting indices `i < seqCount a n` such that
`a i ≤ n` and `n - a i` is prime. -/
@[expose] noncomputable def addRepFun (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (seqCount a (n : ℝ))).filter (fun i : ℕ ↦ a i ≤ n ∧ (n - a i).Prime)).card

/-- Unfolds `addRepFun` to its filtered range cardinality. -/
theorem addRepFun_def (a : ℕ → ℕ) (n : ℕ) :
    addRepFun a n = ((Finset.range (seqCount a (n : ℝ))).filter
      (fun i : ℕ ↦ a i ≤ n ∧ (n - a i).Prime)).card := rfl

/-- Index-set cardinality formula for `addRepFun a n`. -/
theorem addRepFun_eq_ncard (a : ℕ → ℕ) (n : ℕ) :
    addRepFun a n = {i : ℕ | i < seqCount a (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ n = p + a i}.ncard := by
  rw [addRepFun_def]
  set T := (Finset.range (seqCount a (n : ℝ))).filter (fun i : ℕ ↦ a i ≤ n ∧ (n - a i).Prime)
  have hEq : {i : ℕ | i < seqCount a (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ n = p + a i} = (T : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hi, p, hp, hsum⟩ ↦ ⟨hi, by omega, by rwa [show n - a i = p by omega]⟩, ?_⟩
    rintro ⟨hi, hle, hpr⟩
    exact ⟨hi, n - a i, hpr, by omega⟩
  rw [hEq, Set.ncard_coe_finset]

/-- Pair-set cardinality formula for `addRepFun a n`. -/
theorem addRepFun_eq_ncard_pairs (a : ℕ → ℕ) (n : ℕ) :
    addRepFun a n =
      {(p, i) : ℕ × ℕ | p.Prime ∧ i < seqCount a (n : ℝ) ∧ n = p + a i}.ncard := by
  rw [addRepFun_def]
  have hrew :
      (Finset.range (seqCount a (n : ℝ))).filter (fun i : ℕ ↦ a i ≤ n ∧ (n - a i).Prime) =
        (Finset.range (seqCount a (n : ℝ))).filter
          (fun i : ℕ ↦ True ∧ a i ≤ n ∧ (n - a i).Prime) := by
    simp
  rw [hrew]
  exact card_filter_eq_ncard_pairs (Finset.range (seqCount a (n : ℝ))) (fun _ ↦ True)
    (· < seqCount a (n : ℝ)) a (fun _ ↦ n)
    (fun _ hi _ _ _ ↦ Finset.mem_range.mp hi)
    (fun _ _ _ hi _ ↦ ⟨Finset.mem_range.mpr hi, trivial⟩)

/-- For a strictly increasing sequence `a` of positive integers, `addRepFun a n` coincides with
`addSetRepFun (Set.range a) n`. -/
@[simp]
theorem addRepFun_eq_addSetRepFun_range {a : ℕ → ℕ} (ha : StrictMono a) (hpos : ∀ i, 1 ≤ a i)
    (n : ℕ) : addRepFun a n = addSetRepFun (Set.range a) n := by
  classical
  rw [addRepFun_def, addSetRepFun_eq_card_filter]
  refine Finset.card_bij (fun i _ ↦ a i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_range]
    exact ⟨⟨hpos i, hi.2.1⟩, ⟨i, rfl⟩, hi.2.2⟩
  · intro i _ j _ hij
    exact ha.injective hij
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_range] at hm
    rcases hm with ⟨⟨_, hmn⟩, ⟨i, rfl⟩, hpr⟩
    have hi : i < seqCount a (n : ℝ) := (lt_seqCount_natCast_iff ha hpos).mpr hmn
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hmn, hpr⟩, rfl⟩

/-- Expresses `erdosRepFun n` as `addRepFun (fun i ↦ 2 ^ (i + 1)) n`. -/
theorem erdosRepFun_eq_addRepFun (n : ℕ) :
    erdosRepFun n = addRepFun (fun i : ℕ ↦ 2 ^ (i + 1)) n := by
  have ha : StrictMono (fun i : ℕ ↦ 2 ^ (i + 1)) := fun i j hij ↦
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.add_lt_add_right hij 1)
  have hpos : ∀ i : ℕ, 1 ≤ 2 ^ (i + 1) := fun _ ↦ Nat.one_le_two_pow
  rw [addRepFun_eq_addSetRepFun_range ha hpos, ← powTwoRepFun_posNat]
  have hrange : Set.range (fun i : ℕ ↦ 2 ^ (i + 1)) = (2 ^ ·) '' {k : ℕ | 1 ≤ k} := by
    ext m
    simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨i + 1, by omega, hi⟩, fun ⟨k, hk, hm⟩ ↦ ⟨k - 1, by
      rwa [Nat.sub_add_cancel hk]⟩⟩
  rw [hrange, powTwoRepFun_eq_addSetRepFun_image (fun _ hk ↦ hk)]

/-- Extended Romanov representation function counting indices `i < seqCount a n` such that
`ℓ i * n = p + a i` for a prime `p`. -/
@[expose] noncomputable def extRepFun (a ℓ : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range (seqCount a (n : ℝ))).filter
    (fun i : ℕ ↦ a i ≤ ℓ i * n ∧ (ℓ i * n - a i).Prime)).card

/-- Unfolds `extRepFun` to its filtered range cardinality. -/
theorem extRepFun_def (a ℓ : ℕ → ℕ) (n : ℕ) :
    extRepFun a ℓ n =
      ((Finset.range (seqCount a (n : ℝ))).filter
        (fun i : ℕ ↦ a i ≤ ℓ i * n ∧ (ℓ i * n - a i).Prime)).card := rfl

/-- Index-set cardinality formula for `extRepFun a ℓ n`. -/
theorem extRepFun_eq_ncard (a ℓ : ℕ → ℕ) (n : ℕ) :
    extRepFun a ℓ n =
      {i : ℕ | i < seqCount a (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ ℓ i * n = p + a i}.ncard := by
  rw [extRepFun_def]
  set T := (Finset.range (seqCount a (n : ℝ))).filter
    (fun i : ℕ ↦ a i ≤ ℓ i * n ∧ (ℓ i * n - a i).Prime)
  have hEq :
      {i : ℕ | i < seqCount a (n : ℝ) ∧ ∃ p : ℕ, p.Prime ∧ ℓ i * n = p + a i} = (T : Set ℕ) := by
    ext i
    simp only [Set.mem_ofPred, T, Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hi, p, hp, hsum⟩ ↦ ⟨hi, by omega, by rwa [show ℓ i * n - a i = p by omega]⟩, ?_⟩
    rintro ⟨hi, hle, hpr⟩
    exact ⟨hi, ℓ i * n - a i, hpr, by omega⟩
  rw [hEq, Set.ncard_coe_finset]

/-- Pair-set cardinality formula for `extRepFun a ℓ n`. -/
theorem extRepFun_eq_ncard_pairs (a ℓ : ℕ → ℕ) (n : ℕ) :
    extRepFun a ℓ n =
      {(p, i) : ℕ × ℕ | p.Prime ∧ i < seqCount a (n : ℝ) ∧ ℓ i * n = p + a i}.ncard := by
  rw [extRepFun_def]
  have hrew :
      (Finset.range (seqCount a (n : ℝ))).filter
          (fun i : ℕ ↦ a i ≤ ℓ i * n ∧ (ℓ i * n - a i).Prime) =
        (Finset.range (seqCount a (n : ℝ))).filter
          (fun i : ℕ ↦ True ∧ a i ≤ ℓ i * n ∧ (ℓ i * n - a i).Prime) := by
    simp
  rw [hrew]
  exact card_filter_eq_ncard_pairs (Finset.range (seqCount a (n : ℝ))) (fun _ ↦ True)
    (· < seqCount a (n : ℝ)) a (fun i ↦ ℓ i * n)
    (fun _ hi _ _ _ ↦ Finset.mem_range.mp hi)
    (fun _ _ _ hi _ ↦ ⟨Finset.mem_range.mpr hi, trivial⟩)

/-- Specializing `extRepFun` to the constant multiplier `ℓ i = 1` recovers `addRepFun`. -/
@[simp]
theorem extRepFun_const_one (a : ℕ → ℕ) (n : ℕ) :
    extRepFun a (fun _ ↦ 1) n = addRepFun a n := by
  simp [extRepFun_def, addRepFun_def]

/-- Whenever `ℓ i = 1` for every index `i`, `extRepFun a ℓ n = addRepFun a n`. -/
theorem extRepFun_eq_addRepFun_of_forall_eq_one {a ℓ : ℕ → ℕ} (hℓ : ∀ i, ℓ i = 1) (n : ℕ) :
    extRepFun a ℓ n = addRepFun a n := by
  have hEq : ℓ = fun _ ↦ 1 := funext hℓ
  rw [hEq, extRepFun_const_one]

/-- Higher-power-of-two representation function counting pairs `(p, m)` with `p` prime, `1 ≤ m`,
and `n = p + 2 ^ (m ^ ℓ)`. -/
@[expose] def powerTwoRepFun (ℓ n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun m : ℕ ↦ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime)).card

/-- Unfolds `powerTwoRepFun` to its filtered interval cardinality. -/
theorem powerTwoRepFun_def (ℓ n : ℕ) :
    powerTwoRepFun ℓ n =
      ((Finset.Icc 1 n).filter (fun m : ℕ ↦ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime)).card := rfl

@[simp, grind =]
theorem powerTwoRepFun_zero_right (ℓ : ℕ) : powerTwoRepFun ℓ 0 = 0 := rfl

private lemma self_lt_two_pow_pow {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) : m < 2 ^ (m ^ ℓ) := by
  rcases m.eq_zero_or_pos with rfl | hm
  · exact Nat.two_pow_pos _
  · have hmle : m ≤ m ^ ℓ := Nat.le_self_pow (by omega) m
    exact lt_of_le_of_lt hmle (m ^ ℓ).lt_two_pow_self

/-- Pair-set cardinality formula for `powerTwoRepFun ℓ n` when `1 ≤ ℓ`. -/
theorem powerTwoRepFun_eq_ncard {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    powerTwoRepFun ℓ n =
      {(p, m) : ℕ × ℕ | p.Prime ∧ 1 ≤ m ∧ n = p + 2 ^ (m ^ ℓ)}.ncard := by
  rw [powerTwoRepFun_def]
  have hrew :
      (Finset.Icc 1 n).filter (fun m : ℕ ↦ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime) =
        (Finset.Icc 1 n).filter
          (fun m : ℕ ↦ True ∧ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime) := by
    simp
  rw [hrew]
  refine card_filter_eq_ncard_pairs (Finset.Icc 1 n) (fun _ ↦ True) (1 ≤ ·)
    (fun m ↦ 2 ^ (m ^ ℓ)) (fun _ ↦ n)
    (fun m hm _ _ _ ↦ (Finset.mem_Icc.mp hm).1) (fun _ m _ hm hsum ↦ ?_)
  have hlt : m < 2 ^ (m ^ ℓ) := self_lt_two_pow_pow hℓ
  exact ⟨Finset.mem_Icc.mpr ⟨hm, by omega⟩, trivial⟩

/-- At exponent `ℓ = 1`, `powerTwoRepFun 1 n` equals `erdosRepFun n`. -/
@[simp]
theorem powerTwoRepFun_one_eq_erdosRepFun (n : ℕ) : powerTwoRepFun 1 n = erdosRepFun n := by
  simp [powerTwoRepFun_def, erdosRepFun_def]

/-- For `1 ≤ ℓ`, `powerTwoRepFun ℓ n` equals `addRepFun (fun i ↦ 2 ^ ((i + 1) ^ ℓ)) n`. -/
theorem powerTwoRepFun_eq_addRepFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    powerTwoRepFun ℓ n = addRepFun (fun i : ℕ ↦ 2 ^ ((i + 1) ^ ℓ)) n := by
  have ha : StrictMono (fun i : ℕ ↦ 2 ^ ((i + 1) ^ ℓ)) := fun i j hij ↦
    Nat.pow_lt_pow_right (by decide : 1 < 2)
      (Nat.pow_lt_pow_left (Nat.add_lt_add_right hij 1) (by omega))
  have hpos : ∀ i : ℕ, 1 ≤ 2 ^ ((i + 1) ^ ℓ) := fun _ ↦ Nat.one_le_two_pow
  rw [powerTwoRepFun_def, addRepFun_def]
  refine Finset.card_bij (fun m _ ↦ m - 1) ?_ ?_ ?_
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm.1.1
    have hlt : m - 1 < seqCount (fun i : ℕ ↦ 2 ^ ((i + 1) ^ ℓ)) (n : ℝ) := by
      rw [lt_seqCount_natCast_iff ha hpos, hm1]
      exact hm.2.1
    simp only [Finset.mem_filter, Finset.mem_range, hm1]
    exact ⟨hlt, hm.2.1, hm.2.2⟩
  · intro m₁ hm₁ m₂ hm₂ hEq
    have h1 : 1 ≤ m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
    have h2 : 1 ≤ m₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).1
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hlt : i + 1 < 2 ^ ((i + 1) ^ ℓ) := self_lt_two_pow_pow hℓ
    exact ⟨i + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hi.2⟩, by omega⟩

/-- Variant of `powerTwoRepFun` including `m = 0`, counting indices `0 ≤ m ≤ n` with
`2 ^ (m ^ ℓ) ≤ n` and `n - 2 ^ (m ^ ℓ)` prime. -/
@[expose] def powerTwoRepFunWithZero (ℓ n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun m : ℕ ↦ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime)).card

/-- Unfolds `powerTwoRepFunWithZero` to its filtered range cardinality. -/
theorem powerTwoRepFunWithZero_def (ℓ n : ℕ) :
    powerTwoRepFunWithZero ℓ n =
      ((Finset.range (n + 1)).filter
        (fun m : ℕ ↦ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime)).card := rfl

@[simp, grind =]
theorem powerTwoRepFunWithZero_zero_right (ℓ : ℕ) : powerTwoRepFunWithZero ℓ 0 = 0 := by
  simp [powerTwoRepFunWithZero_def]

/-- Pair-set cardinality formula for `powerTwoRepFunWithZero ℓ n` when `1 ≤ ℓ`. -/
theorem powerTwoRepFunWithZero_eq_ncard {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    powerTwoRepFunWithZero ℓ n =
      {(p, m) : ℕ × ℕ | p.Prime ∧ n = p + 2 ^ (m ^ ℓ)}.ncard := by
  rw [powerTwoRepFunWithZero_def]
  have hrew :
      (Finset.range (n + 1)).filter (fun m : ℕ ↦ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime) =
        (Finset.range (n + 1)).filter
          (fun m : ℕ ↦ True ∧ 2 ^ (m ^ ℓ) ≤ n ∧ (n - 2 ^ (m ^ ℓ)).Prime) := by
    simp
  have hEq :
      {(p, m) : ℕ × ℕ | p.Prime ∧ n = p + 2 ^ (m ^ ℓ)} =
        {(p, m) : ℕ × ℕ | p.Prime ∧ True ∧ n = p + 2 ^ (m ^ ℓ)} := by
    simp
  rw [hrew, hEq]
  refine card_filter_eq_ncard_pairs (Finset.range (n + 1)) (fun _ ↦ True) (fun _ ↦ True)
    (fun m ↦ 2 ^ (m ^ ℓ)) (fun _ ↦ n) (fun _ _ _ _ _ ↦ trivial) (fun _ m _ _ hsum ↦ ?_)
  have hlt : m < 2 ^ (m ^ ℓ) := self_lt_two_pow_pow hℓ
  exact ⟨Finset.mem_range.mpr (by omega), trivial⟩

/-- For `1 ≤ ℓ`, `powerTwoRepFunWithZero ℓ n` equals `addRepFun (fun i ↦ 2 ^ (i ^ ℓ)) n`. -/
theorem powerTwoRepFunWithZero_eq_addRepFun {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n : ℕ) :
    powerTwoRepFunWithZero ℓ n = addRepFun (fun i : ℕ ↦ 2 ^ (i ^ ℓ)) n := by
  have ha : StrictMono (fun i : ℕ ↦ 2 ^ (i ^ ℓ)) := fun i j hij ↦
    Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.pow_lt_pow_left hij (by omega))
  have hpos : ∀ i : ℕ, 1 ≤ 2 ^ (i ^ ℓ) := fun _ ↦ Nat.one_le_two_pow
  rw [powerTwoRepFunWithZero_def, addRepFun_def]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, lt_seqCount_natCast_iff ha hpos]
  refine ⟨fun ⟨_, hle, hpr⟩ ↦ ⟨hle, hle, hpr⟩, fun ⟨hle, _, hpr⟩ ↦ ?_⟩
  have hlt : m < 2 ^ (m ^ ℓ) := self_lt_two_pow_pow hℓ
  exact ⟨by omega, hle, hpr⟩

/-- Pointwise dominance `powerTwoRepFun ℓ n ≤ powerTwoRepFunWithZero ℓ n`. -/
theorem powerTwoRepFun_le_powerTwoRepFunWithZero (ℓ n : ℕ) :
    powerTwoRepFun ℓ n ≤ powerTwoRepFunWithZero ℓ n := by
  rw [powerTwoRepFun_def, powerTwoRepFunWithZero_def]
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun m hm ↦ ?_)
  rw [Finset.mem_Icc] at hm
  exact Finset.mem_range.mpr (by omega)

/-- Upper bound `powerTwoRepFunWithZero ℓ n ≤ powerTwoRepFun ℓ n + 1`, differing at most at
`m = 0`. -/
theorem powerTwoRepFunWithZero_le_succ (ℓ n : ℕ) :
    powerTwoRepFunWithZero ℓ n ≤ powerTwoRepFun ℓ n + 1 := by
  rw [powerTwoRepFunWithZero_def, powerTwoRepFun_def]
  have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.filter_insert]
  split_ifs with h0
  · exact (Finset.card_insert_le _ _).trans (Nat.le_refl _)
  · exact Nat.le_succ _

/-! ### Concrete de Polignac and Erdős benchmarks -/

/-- De Polignac's 1849 counterexample: `127` has no representation `127 = p + 2 ^ k` with `p` prime
and `1 ≤ k`, so `erdosRepFun 127 = 0`. -/
theorem erdosRepFun_127_eq_zero : erdosRepFun 127 = 0 := by
  rw [erdosRepFun_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rintro ⟨hle, hpr⟩
  have hk6 : k ≤ 6 := by
    by_contra! hk7
    have h128 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk7
    norm_num at h128
    omega
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  interval_cases k <;> norm_num at hpr

/-- Stronger form of de Polignac's counterexample: `127` is not of the form `p + 2 ^ k` for any
prime `p` and any natural number `k` (including `k = 0`). -/
theorem not_exists_prime_add_two_pow_eq_127 : ¬ ∃ p k : ℕ, p.Prime ∧ 127 = p + 2 ^ k := by
  rintro ⟨p, k, hp, hEq⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · have hp126 : p = 126 := by omega
    subst hp126
    norm_num at hp
  · have hmem : (p, k) ∈ {(p, k) : ℕ × ℕ | p.Prime ∧ 1 ≤ k ∧ 127 = p + 2 ^ k} := ⟨hp, hk, hEq⟩
    have hfin : {(p, k) : ℕ × ℕ | p.Prime ∧ 1 ≤ k ∧ 127 = p + 2 ^ k}.Finite := by
      refine ((Set.finite_Icc 0 127).prod (Set.finite_Icc 1 7)).subset ?_
      rintro ⟨p', k'⟩ ⟨_, hk', hsum⟩
      have hp'_le : p' ≤ 127 := le_of_add_le_left hsum.symm.le
      have hk7 : k' ≤ 7 := by
        by_contra! hk8
        have h256 : 2 ^ 8 ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide : 0 < 2) hk8
        norm_num at h256
        omega
      exact ⟨⟨Nat.zero_le _, hp'_le⟩, ⟨hk', hk7⟩⟩
    have hpos : 0 < erdosRepFun 127 := by
      rw [erdosRepFun_eq_ncard]
      exact (Set.ncard_pos hfin).mpr ⟨(p, k), hmem⟩
    rw [erdosRepFun_127_eq_zero] at hpos
    exact lt_irrefl 0 hpos

/-- De Polignac's second 1849 counterexample: `959` has no representation `959 = p + 2 ^ k` with
`p` prime and `1 ≤ k`, so `erdosRepFun 959 = 0`. -/
theorem erdosRepFun_959_eq_zero : erdosRepFun 959 = 0 := by
  rw [erdosRepFun_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk
  rintro ⟨hle, hpr⟩
  have hk9 : k ≤ 9 := by
    by_contra! hk10
    have h1024 : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk10
    norm_num at h1024
    omega
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  interval_cases k <;> norm_num at hpr

/-- Stronger form of de Polignac's second counterexample: `959` is not of the form `p + 2 ^ k`
for any prime `p` and any natural number `k` (including `k = 0`). -/
theorem not_exists_prime_add_two_pow_eq_959 : ¬ ∃ p k : ℕ, p.Prime ∧ 959 = p + 2 ^ k := by
  rintro ⟨p, k, hp, hEq⟩
  rcases k.eq_zero_or_pos with rfl | hk
  · have hp958 : p = 958 := by omega
    subst hp958
    norm_num at hp
  · have hmem : (p, k) ∈ {(p, k) : ℕ × ℕ | p.Prime ∧ 1 ≤ k ∧ 959 = p + 2 ^ k} := ⟨hp, hk, hEq⟩
    have hfin : {(p, k) : ℕ × ℕ | p.Prime ∧ 1 ≤ k ∧ 959 = p + 2 ^ k}.Finite := by
      refine ((Set.finite_Icc 0 959).prod (Set.finite_Icc 1 10)).subset ?_
      rintro ⟨p', k'⟩ ⟨_, hk', hsum⟩
      have hp'_le : p' ≤ 959 := le_of_add_le_left hsum.symm.le
      have hk10 : k' ≤ 10 := by
        by_contra! hk11
        have h2048 : 2 ^ 11 ≤ 2 ^ k' := Nat.pow_le_pow_right (by decide : 0 < 2) hk11
        norm_num at h2048
        omega
      exact ⟨⟨Nat.zero_le _, hp'_le⟩, ⟨hk', hk10⟩⟩
    have hpos : 0 < erdosRepFun 959 := by
      rw [erdosRepFun_eq_ncard]
      exact (Set.ncard_pos hfin).mpr ⟨(p, k), hmem⟩
    rw [erdosRepFun_959_eq_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Erdős's exceptional integer `105`: every integer `105 - 2 ^ k` with `1 ≤ k` and `2 ^ k < 105`
is prime (`103, 101, 97, 89, 73, 41`). -/
theorem erdos_105_all_prime : ∀ k : ℕ, 1 ≤ k → 2 ^ k < 105 → (105 - 2 ^ k).Prime := by
  intro k hk1 hlt
  have hk6 : k ≤ 6 := by
    by_contra! hk7
    have h128 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk7
    norm_num at h128
    omega
  interval_cases k <;> norm_num

/-- Evaluation `erdosRepFun 105 = 6` corresponding to `k ∈ {1, 2, 3, 4, 5, 6}`. -/
theorem erdosRepFun_105_eq_six : erdosRepFun 105 = 6 := by
  rw [erdosRepFun_def]
  have hEq :
      (Finset.Icc 1 105).filter (fun k : ℕ ↦ 2 ^ k ≤ 105 ∧ (105 - 2 ^ k).Prime) =
        Finset.Icc 1 6 := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hk1, _⟩, hle, _⟩ ↦ ⟨hk1, ?_⟩, fun ⟨hk1, hk6⟩ ↦ ?_⟩
    · by_contra! hk7
      have h128 : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk7
      norm_num at h128
      omega
    · have hk_le : 2 ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide : 0 < 2) hk6
      have hlt : 2 ^ k < 105 := by norm_num at hk_le; omega
      exact ⟨⟨hk1, by omega⟩, hlt.le, erdos_105_all_prime k hk1 hlt⟩
  rw [hEq]
  simp

/-! ### Upper bound and asymptotic density zero for higher-power representations -/

private lemma primeCounting_floor_le_mul_div_log {x : ℝ} (hx : 2 ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (2 * Real.log 4 + 2) * (x / Real.log x) := by
  have hx1 : 1 < x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div hx1
  rw [Real.log_sqrt hx0] at hpi
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt : Real.log (√x) ≤ √x :=
    (Real.log_le_sub_one_of_pos hsqrt_pos).trans (by linarith)
  have hlog_le : Real.log x ≤ 2 * √x := by
    rw [Real.log_sqrt hx0] at hlog_sqrt
    linarith
  have hmul : √x * Real.log x ≤ 2 * x := by
    calc
      √x * Real.log x ≤ √x * (2 * √x) :=
        mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg x)
      _ = 2 * (√x * √x) := by ring
      _ = 2 * x := by rw [Real.mul_self_sqrt hx0]
  have hsqrt_le : √x ≤ 2 * (x / Real.log x) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog_pos]
    exact hmul
  have hfirst : Real.log 4 * x / (Real.log x / 2) = 2 * Real.log 4 * (x / Real.log x) := by
    ring
  rw [hfirst] at hpi
  linarith

private lemma exp_bound_of_two_pow_pow_le {ℓ m : ℕ} {x : ℝ} (hℓ : 0 < ℓ) (hx : 2 ≤ x)
    (hle : (2 : ℝ) ^ (m ^ ℓ) ≤ x) :
    (m : ℝ) ≤ (Real.log x / Real.log 2) ^ (1 / (ℓ : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_le : Real.log ((2 : ℝ) ^ (m ^ ℓ)) ≤ Real.log x :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at hlog_le
  have hm_pow_le : ((m : ℝ) ^ ℓ) ≤ Real.log x / Real.log 2 := by
    rw [← Nat.cast_pow]
    exact (le_div_iff₀ hlog2).mpr hlog_le
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hnonneg : 0 ≤ Real.log x / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
  have hrpow := Real.rpow_le_rpow (by positivity) hm_pow_le (one_div_nonneg.mpr hℓ_pos.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
    mul_one_div_cancel hℓ_pos.ne', Real.rpow_one] at hrpow

private lemma div_log_mul_rpow_eq {ℓ : ℕ} {x : ℝ} (hx : 2 ≤ x) :
    (x / Real.log x) * (Real.log x) ^ (1 / (ℓ : ℝ)) =
      x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ)) := by
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hpow : (Real.log x) ^ (1 / (ℓ : ℝ)) / Real.log x =
      ((Real.log x) ^ (1 - 1 / (ℓ : ℝ)))⁻¹ := by
    nth_rw 2 [← Real.rpow_one (Real.log x)]
    rw [← Real.rpow_sub hlog_pos, ← Real.rpow_neg hlog_pos.le]
    exact congrArg (Real.log x ^ ·) (by ring)
  calc
    (x / Real.log x) * (Real.log x) ^ (1 / (ℓ : ℝ))
        = x * ((Real.log x) ^ (1 / (ℓ : ℝ)) / Real.log x) := by ring
    _ = x * ((Real.log x) ^ (1 - 1 / (ℓ : ℝ)))⁻¹ := by rw [hpow]
    _ = x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ)) := by rw [← div_eq_mul_inv]

private lemma tendsto_div_zero_of_exists_le_rpow_log {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {g : ℝ → ℕ}
    (hg : ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (g x : ℝ) ≤ C * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ)))) :
    Filter.Tendsto (fun x : ℝ ↦ (g x : ℝ) / x) Filter.atTop (nhds 0) := by
  obtain ⟨C, _, hC⟩ := hg
  have hℓ_gt : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hexp_pos : 0 < 1 - 1 / (ℓ : ℝ) := by
    have hdiv : 1 / (ℓ : ℝ) < 1 := (div_lt_one (by linarith)).mpr hℓ_gt
    linarith
  have htend_rpow : Filter.Tendsto (fun x : ℝ ↦ (Real.log x) ^ (1 - 1 / (ℓ : ℝ)))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hexp_pos).comp Real.tendsto_log_atTop
  have htend_upper : Filter.Tendsto
      (fun x : ℝ ↦ C * ((Real.log x) ^ (1 - 1 / (ℓ : ℝ)))⁻¹) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Pi.inv_apply] using
      tendsto_const_nhds.mul htend_rpow.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_upper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    positivity
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    calc
      (g x : ℝ) / x ≤ (C * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ)))) / x :=
        div_le_div_of_nonneg_right (hC x hx) hx_pos.le
      _ = C * ((Real.log x) ^ (1 - 1 / (ℓ : ℝ)))⁻¹ := by
        field_simp [hx_pos.ne']

/-- Upper bound for the counting function of integers `n ≤ x` admitting at least one representation
`n = p + 2 ^ (m ^ ℓ)` (`m ≥ 1`, `ℓ ≥ 2`): there exists `C > 0` depending only on `ℓ` such that for
all `x ≥ 2`, `|{1 ≤ n ≤ ⌊x⌋₊ : 0 < powerTwoRepFun ℓ n}| ≤ C * (x / (log x) ^ (1 - 1 / ℓ))`. -/
theorem exists_card_powerTwoRepFun_pos_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)).card : ℝ) ≤
        C * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) := by
  have hℓ0 : 0 < ℓ := Nat.zero_lt_of_lt hℓ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdenom : 0 < (Real.log 2) ^ (1 / (ℓ : ℝ)) := Real.rpow_pos_of_pos hlog2 _
  refine ⟨(2 * Real.log 4 + 2) / (Real.log 2) ^ (1 / (ℓ : ℝ)), by positivity, fun x hx ↦ ?_⟩
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  set M : ℕ := ⌊(Real.log x / Real.log 2) ^ (1 / (ℓ : ℝ))⌋₊
  set S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)
  have hsub : S ⊆ (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 1 M).image
      (fun pm : ℕ × ℕ ↦ pm.1 + 2 ^ (pm.2 ^ ℓ)) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hn_fl⟩, hpos⟩ := hn
    rw [powerTwoRepFun_def, Finset.card_pos] at hpos
    rcases hpos with ⟨m, hm⟩
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, _⟩, hpow_le, hpr⟩
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hn_fl
    have hpow_x : (2 : ℝ) ^ (m ^ ℓ) ≤ x := by
      exact_mod_cast (show (2 ^ (m ^ ℓ) : ℝ) ≤ (n : ℝ) by exact_mod_cast hpow_le).trans hnx
    have hm_le_M : m ≤ M := Nat.le_floor (exp_bound_of_two_pow_pow_le hℓ0 hx hpow_x)
    refine Finset.mem_image.mpr ⟨(n - 2 ^ (m ^ ℓ), m), ?_, by dsimp only; omega⟩
    exact Finset.mem_product.mpr
      ⟨Nat.mem_primesLE.mpr ⟨(Nat.sub_le _ _).trans hn_fl, hpr⟩,
        Finset.mem_Icc.mpr ⟨hm1, hm_le_M⟩⟩
  have hcard_nat : S.card ≤ Nat.primeCounting ⌊x⌋₊ * M := by
    calc
      S.card ≤ ((Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 1 M).image
          (fun pm : ℕ × ℕ ↦ pm.1 + 2 ^ (pm.2 ^ ℓ))).card := Finset.card_le_card hsub
      _ ≤ (Nat.primesLE ⌊x⌋₊ ×ˢ Finset.Icc 1 M).card := Finset.card_image_le
      _ = Nat.primeCounting ⌊x⌋₊ * M := by
          rw [Finset.card_product, Nat.primesLE_card_eq_primeCounting, Nat.card_Icc]
          simp
  have hM_real : (M : ℝ) ≤ (Real.log x) ^ (1 / (ℓ : ℝ)) / (Real.log 2) ^ (1 / (ℓ : ℝ)) := by
    calc
      (M : ℝ) ≤ (Real.log x / Real.log 2) ^ (1 / (ℓ : ℝ)) :=
        Nat.floor_le (by positivity)
      _ = (Real.log x) ^ (1 / (ℓ : ℝ)) / (Real.log 2) ^ (1 / (ℓ : ℝ)) :=
        Real.div_rpow hlog_pos.le hlog2.le _
  have hpi := primeCounting_floor_le_mul_div_log hx
  have hcard_real : (S.card : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * (M : ℝ) := by
    exact_mod_cast hcard_nat
  calc
    (S.card : ℝ) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) * (M : ℝ) := hcard_real
    _ ≤ ((2 * Real.log 4 + 2) * (x / Real.log x)) *
          ((Real.log x) ^ (1 / (ℓ : ℝ)) / (Real.log 2) ^ (1 / (ℓ : ℝ))) :=
        mul_le_mul hpi hM_real (Nat.cast_nonneg M) (by positivity)
    _ = ((2 * Real.log 4 + 2) / (Real.log 2) ^ (1 / (ℓ : ℝ))) *
          ((x / Real.log x) * (Real.log x) ^ (1 / (ℓ : ℝ))) := by ring
    _ = ((2 * Real.log 4 + 2) / (Real.log 2) ^ (1 / (ℓ : ℝ))) *
          (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) := by
        rw [div_log_mul_rpow_eq hx]

/-- For every `ℓ ≥ 2`, the set of positive integers `n` representable as `p + 2 ^ (m ^ ℓ)` (`p`
prime, `m ≥ 1`) has asymptotic density zero along real cutoffs `x → ∞`. -/
theorem tendsto_card_powerTwoRepFun_pos_div_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)).card : ℝ) / x)
      Filter.atTop (nhds 0) :=
  tendsto_div_zero_of_exists_le_rpow_log hℓ (exists_card_powerTwoRepFun_pos_le hℓ)

/-- Natural-number cutoff form of asymptotic density zero for `powerTwoRepFun ℓ` when `ℓ ≥ 2`. -/
theorem tendsto_card_powerTwoRepFun_pos_div_nat_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds 0) := by
  have hcomp := (tendsto_card_powerTwoRepFun_pos_div_zero hℓ).comp tendsto_natCast_atTop_atTop
  exact hcomp.congr fun N ↦ by simp

/-- Upper bound for the counting function of integers `n ≤ x` admitting a representation
`n = p + 2 ^ (m ^ ℓ)` including `m = 0` (`powerTwoRepFunWithZero ℓ n > 0`) when `ℓ ≥ 2`. -/
theorem exists_card_powerTwoRepFunWithZero_pos_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFunWithZero ℓ n)).card : ℝ) ≤
        C * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_card_powerTwoRepFun_pos_le hℓ
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hdenom : 0 < (Real.log 2) ^ (1 / (ℓ : ℝ)) := Real.rpow_pos_of_pos hlog2 _
  set C₂ : ℝ := (2 * Real.log 4 + 2) / (Real.log 2) ^ (1 / (ℓ : ℝ))
  refine ⟨C₁ + C₂, by positivity, fun x hx ↦ ?_⟩
  set S₀ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFunWithZero ℓ n)
  set S₁ := (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ 0 < powerTwoRepFun ℓ n)
  have hsub : S₀ ⊆ S₁ ∪ (Nat.primesLE ⌊x⌋₊).image (· + 1) := by
    intro n hn
    simp only [S₀, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hn_fl⟩, hpos0⟩ := hn
    by_cases hpos1 : 0 < powerTwoRepFun ℓ n
    · exact Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hn_fl⟩, hpos1⟩)
    · rw [powerTwoRepFunWithZero_def, Finset.card_pos] at hpos0
      rcases hpos0 with ⟨m, hm⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      rcases m.eq_zero_or_pos with rfl | hm_pos
      · rw [Nat.zero_pow (by omega), pow_zero] at hm
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨n - 1, ?_, by omega⟩)
        exact Nat.mem_primesLE.mpr ⟨(Nat.sub_le _ _).trans hn_fl, hm.2.2⟩
      · exfalso
        apply hpos1
        rw [powerTwoRepFun_def, Finset.card_pos]
        have hlt : m < 2 ^ (m ^ ℓ) := self_lt_two_pow_pow (by omega)
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, by omega⟩, hm.2⟩⟩
  have hcard_nat : S₀.card ≤ S₁.card + Nat.primeCounting ⌊x⌋₊ := by
    calc
      S₀.card ≤ (S₁ ∪ (Nat.primesLE ⌊x⌋₊).image (· + 1)).card := Finset.card_le_card hsub
      _ ≤ S₁.card + ((Nat.primesLE ⌊x⌋₊).image (· + 1)).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (Nat.primesLE ⌊x⌋₊).card := Nat.add_le_add_left Finset.card_image_le _
      _ = S₁.card + Nat.primeCounting ⌊x⌋₊ := by rw [Nat.primesLE_card_eq_primeCounting]
  have hcard_real : (S₀.card : ℝ) ≤ (S₁.card : ℝ) + (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    exact_mod_cast hcard_nat
  have hpi := primeCounting_floor_le_mul_div_log hx
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hℓ_nn : (0 : ℝ) ≤ 1 / (ℓ : ℝ) := by positivity
  have hrpow_ge : (Real.log 2) ^ (1 / (ℓ : ℝ)) ≤ (Real.log x) ^ (1 / (ℓ : ℝ)) :=
    Real.rpow_le_rpow hlog2.le (Real.log_le_log zero_lt_two hx) hℓ_nn
  have hone_le : 1 ≤ (Real.log x) ^ (1 / (ℓ : ℝ)) / (Real.log 2) ^ (1 / (ℓ : ℝ)) :=
    (one_le_div hdenom).mpr hrpow_ge
  have hpi_bound :
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ C₂ * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) := by
    calc
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (2 * Real.log 4 + 2) * (x / Real.log x) := hpi
      _ = ((2 * Real.log 4 + 2) * (x / Real.log x)) * 1 := by ring
      _ ≤ ((2 * Real.log 4 + 2) * (x / Real.log x)) *
            ((Real.log x) ^ (1 / (ℓ : ℝ)) / (Real.log 2) ^ (1 / (ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left hone_le (by positivity)
      _ = C₂ * ((x / Real.log x) * (Real.log x) ^ (1 / (ℓ : ℝ))) := by
          dsimp only [C₂]
          ring
      _ = C₂ * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) := by
          rw [div_log_mul_rpow_eq hx]
  calc
    (S₀.card : ℝ) ≤ (S₁.card : ℝ) + (Nat.primeCounting ⌊x⌋₊ : ℝ) := hcard_real
    _ ≤ C₁ * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) +
          C₂ * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) :=
        add_le_add (hC₁ x hx) hpi_bound
    _ = (C₁ + C₂) * (x / (Real.log x) ^ (1 - 1 / (ℓ : ℝ))) := by ring

/-- For every `ℓ ≥ 2`, the set of positive integers `n` with `0 < powerTwoRepFunWithZero ℓ n`
has asymptotic density zero along real cutoffs `x → ∞`. -/
theorem tendsto_card_powerTwoRepFunWithZero_pos_div_zero {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Filter.Tendsto
      (fun x : ℝ ↦
        (((Finset.Icc 1 ⌊x⌋₊).filter
          (fun n : ℕ ↦ 0 < powerTwoRepFunWithZero ℓ n)).card : ℝ) / x)
      Filter.atTop (nhds 0) :=
  tendsto_div_zero_of_exists_le_rpow_log hℓ (exists_card_powerTwoRepFunWithZero_pos_le hℓ)

end Romanov

end Papers.arxiv_2204_12287
