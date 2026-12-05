module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawoud Ahmadi Dastjerdi, Mahdi Aghaee,
   "Shift limits of a non-autonomous system", arXiv:2206.10511,
   https://arxiv.org/abs/2206.10511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2206_10511.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Defs

import PaperLib.Topology.Instances.AddCircle
import Mathlib.Data.Nat.Nth

/-!
# Thue–Morse Synchronized Non-Sofic Cover and Circle IFS Counterexample

This module formalizes the synchronized non-sofic cover subshift and irrational circle rotation
generalized IFS of Section 4 (`\label{ex Morse}`, `\label{Fig: Morse}`) in Dawoud Ahmadi
Dastjerdi and Mahdi Aghaee, *Shift limits of a non-autonomous system* (`arXiv:2206.10511`),
demonstrating that the periodic-point extension property for irreducible sofic subshifts fails for
irreducible synchronized non-sofic subshifts.

## Main declarations

* `Papers.arxiv_2206_10511.thueMorseSubst`, `Papers.arxiv_2206_10511.thueMorseSubstWord`,
  `Papers.arxiv_2206_10511.thueMorseWord`, `Papers.arxiv_2206_10511.thueMorseSubshift`:
  the Thue–Morse substitution $\varrho(0)=01, \varrho(1)=10$, its fixed point $m$, and its subshift
  hull $\Sigma_m = \overline{\mathcal{O}^+(m)}$.
* `Papers.arxiv_2206_10511.thueMorseWord_overlap_free`,
  `Papers.arxiv_2206_10511.no_periodicSeq_in_thueMorseSubshift`,
  `Papers.arxiv_2206_10511.thueMorseWord_ne_periodicSeq`,
  `Papers.arxiv_2206_10511.thueMorseEmbedded_ne_periodicSeq`: overlap-freeness of $m$ and
  aperiodicity of $\Sigma_m$ and $m$.
* `Papers.arxiv_2206_10511.morseGraphStep`, `Papers.arxiv_2206_10511.morseCoverSubshift`,
  `Papers.arxiv_2206_10511.isSynchronizingWord_two`,
  `Papers.arxiv_2206_10511.isSynchronizedSubshift_morseCoverSubshift`,
  `Papers.arxiv_2206_10511.not_isSofic_morseCoverSubshift`: the cover graph of Figure 1 and its
  synchronized, irreducible, non-sofic subshift $\Sigma$.
* `Papers.arxiv_2206_10511.morseCircleMaps`, `Papers.arxiv_2206_10511.morseCircleIFS`,
  `Papers.arxiv_2206_10511.forall_isPeriodicAlong_thueMorse`,
  `Papers.arxiv_2206_10511.no_periodicAlong_periodicSeq`,
  `Papers.arxiv_2206_10511.dense_range_trajectory_morseCircleMaps_of_frequently_two`,
  `Papers.arxiv_2206_10511.dense_range_trajectory_morseCircleMaps_of_periodicSeq`,
  `Papers.arxiv_2206_10511.example_morse_counterexample`: the irrational rotation IFS on
  `AddCircle (1 : ℝ)` having every point periodic of period `2` along `thueMorseEmbedded`, yet no
  periodic point along any periodic sequence in `morseCoverSubshift` and dense orbits along every
  sequence visiting `2` infinitely often (in particular every periodic point of
  `morseCoverSubshift`).

## Source correspondence

* `main.tex` (`arXiv:2206.10511`, Section 4):
  - `\label{ex Morse}` and `\label{Fig: Morse}`: `thueMorseSubst`, `thueMorseWord`,
    `thueMorseSubshift`, `thueMorseWord_ne_periodicSeq`, `thueMorseEmbedded_ne_periodicSeq`,
    `morseGraphStep`, `morseCoverSubshift`, `isSynchronizedSubshift_morseCoverSubshift`,
    `not_isSofic_morseCoverSubshift`, `morseCircleIFS`, `forall_isPeriodicAlong_thueMorse`,
    `no_periodicAlong_periodicSeq`, `dense_range_trajectory_morseCircleMaps_of_frequently_two`,
    `dense_range_trajectory_morseCircleMaps_of_periodicSeq`, `example_morse_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Topology

namespace Papers.arxiv_2206_10511

/-! ### 1. Thue–Morse substitution, fixed point, and aperiodicity -/

section ThueMorse

/-- The Thue–Morse substitution $\varrho(0) = 01$, $\varrho(1) = 10$ on `Bool`. -/
def thueMorseSubst : Bool → List Bool
  | false => [false, true]
  | true => [true, false]

/-- Evaluation of `thueMorseSubst` on `false`. -/
@[simp]
theorem thueMorseSubst_false : thueMorseSubst false = [false, true] := rfl

/-- Evaluation of `thueMorseSubst` on `true`. -/
@[simp]
theorem thueMorseSubst_true : thueMorseSubst true = [true, false] := rfl

/-- `thueMorseSubst` is injective on `Bool`. -/
theorem thueMorseSubst_injective : Injective thueMorseSubst := by
  rintro (_ | _) (_ | _) <;> simp

/-- Action of the Thue–Morse substitution on finite words `u : List Bool`. -/
def thueMorseSubstWord (u : List Bool) : List Bool :=
  u.flatMap thueMorseSubst

/-- `thueMorseSubstWord` on the empty word is empty. -/
@[simp]
theorem thueMorseSubstWord_nil : thueMorseSubstWord [] = [] := rfl

/-- `thueMorseSubstWord` distributes over `List.cons`. -/
@[simp]
theorem thueMorseSubstWord_cons (b : Bool) (u : List Bool) :
    thueMorseSubstWord (b :: u) = thueMorseSubst b ++ thueMorseSubstWord u := rfl

/-- `thueMorseSubstWord` distributes over word concatenation. -/
@[simp]
theorem thueMorseSubstWord_append (u v : List Bool) :
    thueMorseSubstWord (u ++ v) = thueMorseSubstWord u ++ thueMorseSubstWord v :=
  List.flatMap_append

/-- `thueMorseSubstWord` doubles the length of any word. -/
@[simp]
theorem length_thueMorseSubstWord (u : List Bool) :
    (thueMorseSubstWord u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons b u ih =>
    cases b <;> simp [ih] <;> omega

/-- `thueMorseSubstWord` is injective on `List Bool`. -/
theorem thueMorseSubstWord_injective : Injective thueMorseSubstWord := by
  intro u
  induction u with
  | nil =>
    intro v hv
    cases v with
    | nil => rfl
    | cons b v =>
      cases b <;>
        simp only [thueMorseSubstWord_nil, thueMorseSubstWord_cons, thueMorseSubst_false,
          thueMorseSubst_true, List.cons_append, List.nil_append, reduceCtorEq] at hv
  | cons a u ih =>
    intro v hv
    cases v with
    | nil =>
      cases a <;>
        simp only [thueMorseSubstWord_nil, thueMorseSubstWord_cons, thueMorseSubst_false,
          thueMorseSubst_true, List.cons_append, List.nil_append, reduceCtorEq] at hv
    | cons b v =>
      cases a <;> cases b <;>
        simp only [thueMorseSubstWord_cons, thueMorseSubst_false, thueMorseSubst_true,
          List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_and,
          and_false, true_and] at hv
      · exact congrArg (false :: ·) (ih hv)
      · exact congrArg (true :: ·) (ih hv)

/-- The canonical Thue–Morse fixed point $m = m_0 m_1 \cdots : \mathbb{N} \to \mathrm{Bool}$,
defined by $m_0 = 0$, $m_{2n} = m_n$, and $m_{2n+1} = \neg m_n$. -/
def thueMorseWord : ℕ → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorseWord ((n + 1) / 2)
    else !(thueMorseWord ((n + 1) / 2))
termination_by n => n

/-- Initial symbol `thueMorseWord 0 = false`. -/
@[simp]
theorem thueMorseWord_zero : thueMorseWord 0 = false := by
  rw [thueMorseWord]

/-- Even-index recurrence `thueMorseWord (2 * n) = thueMorseWord n`. -/
@[simp]
theorem thueMorseWord_two_mul (n : ℕ) : thueMorseWord (2 * n) = thueMorseWord n := by
  cases n with
  | zero => rfl
  | succ m =>
    have hpos : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [hpos, thueMorseWord]
    have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    simp [hmod, hdiv]

/-- Odd-index recurrence `thueMorseWord (2 * n + 1) = !(thueMorseWord n)`. -/
@[simp]
theorem thueMorseWord_two_mul_add_one (n : ℕ) :
    thueMorseWord (2 * n + 1) = !(thueMorseWord n) := by
  rw [thueMorseWord]
  have hmod : (2 * n + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hdiv]

/-- Pair-complementarity: adjacent symbols at `(2 * k, 2 * k + 1)` are complements. -/
theorem thueMorseWord_pair_complement (k : ℕ) :
    thueMorseWord (2 * k + 1) = !(thueMorseWord (2 * k)) := by
  simp

/-- Each `2`-block `[m_{2k}, m_{2k+1}]` equals `thueMorseSubst (m_k)`. -/
theorem thueMorseWord_two_block (k : ℕ) :
    [thueMorseWord (2 * k), thueMorseWord (2 * k + 1)] = thueMorseSubst (thueMorseWord k) := by
  rw [thueMorseWord_two_mul, thueMorseWord_two_mul_add_one]
  cases thueMorseWord k <;> rfl

/-- Fixed-point relation on finite prefixes: `prefixWord m (2 * k) = thueMorseSubstWord
(prefixWord m k)`. -/
theorem prefixWord_thueMorseWord_two_mul (k : ℕ) :
    prefixWord thueMorseWord (2 * k) = thueMorseSubstWord (prefixWord thueMorseWord k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [hsplit, prefixWord_succ, prefixWord_succ, List.append_assoc, ih, prefixWord_succ,
      thueMorseSubstWord_append]
    simp only [thueMorseWord_two_mul, thueMorseWord_two_mul_add_one]
    cases thueMorseWord k <;> rfl

/-- Binary-block decomposition: for `i < 2 ^ k`, `m (2 ^ k * q + i) = Bool.xor (m q) (m i)`. -/
theorem thueMorseWord_pow_two_mul_add {k q i : ℕ} (hi : i < 2 ^ k) :
    thueMorseWord (2 ^ k * q + i) = Bool.xor (thueMorseWord q) (thueMorseWord i) := by
  induction k generalizing i with
  | zero =>
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    simp
  | succ k ih =>
    have hq : 2 ^ (k + 1) * q + i = 2 * (2 ^ k * q + i / 2) + i % 2 := by
      rw [pow_succ', Nat.mul_assoc]
      omega
    have hidiv : i / 2 < 2 ^ k := by
      rw [pow_succ'] at hi
      omega
    have hipair : i = 2 * (i / 2) + i % 2 := by omega
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · rw [hq, hmod, add_zero, thueMorseWord_two_mul, ih hidiv]
      conv_rhs => rw [hipair, hmod, add_zero, thueMorseWord_two_mul]
    · rw [hq, hmod, thueMorseWord_two_mul_add_one, ih hidiv]
      conv_rhs => rw [hipair, hmod, thueMorseWord_two_mul_add_one]
      cases thueMorseWord q <;> cases thueMorseWord (i / 2) <;> rfl

private theorem not_three_equal_thueMorseWord (r : ℕ) :
    ¬ (thueMorseWord r = thueMorseWord (r + 1) ∧
      thueMorseWord (r + 1) = thueMorseWord (r + 2)) := by
  rintro ⟨h01, h12⟩
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · subst hk
    rw [show k + k = 2 * k by omega, thueMorseWord_two_mul, thueMorseWord_two_mul_add_one] at h01
    cases h : thueMorseWord k <;> simp [h] at h01
  · subst hk
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      thueMorseWord_two_mul, thueMorseWord_two_mul_add_one] at h12
    cases h : thueMorseWord (k + 1) <;> simp [h] at h12

/-- **Thue's overlap-freeness theorem**: `thueMorseWord` contains no overlap of period `p > 0`,
i.e. no index `n` with `m (n + i) = m (n + p + i)` for all `i < 2 * p + 1`. -/
theorem thueMorseWord_overlap_free :
    ∀ (p : ℕ), 0 < p → ∀ (n : ℕ),
      ¬ (∀ i < 2 * p + 1, thueMorseWord (n + i) = thueMorseWord (n + p + i)) := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro hp n hOv
    rcases Nat.even_or_odd p with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hq_eq : p = 2 * q := by omega
      have hq_pos : 0 < q := by omega
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk_eq : n = 2 * k := by omega
        refine ih q (by omega) hq_pos k fun j hj ↦ ?_
        have h2j : 2 * j < 2 * p + 1 := by omega
        have step := hOv (2 * j) h2j
        rw [hk_eq, hq_eq, show 2 * k + 2 * j = 2 * (k + j) by omega,
          show 2 * k + 2 * q + 2 * j = 2 * (k + q + j) by omega,
          thueMorseWord_two_mul, thueMorseWord_two_mul] at step
        exact step
      · have hk_eq : n = 2 * k + 1 := by omega
        refine ih q (by omega) hq_pos k fun j hj ↦ ?_
        have h2j : 2 * j < 2 * p + 1 := by omega
        have step := hOv (2 * j) h2j
        rw [hk_eq, hq_eq, show 2 * k + 1 + 2 * j = 2 * (k + j) + 1 by omega,
          show 2 * k + 1 + 2 * q + 2 * j = 2 * (k + q + j) + 1 by omega,
          thueMorseWord_two_mul_add_one, thueMorseWord_two_mul_add_one] at step
        exact Bool.not_inj step
    · by_cases hq0 : q = 0
      · subst hq0
        have hp1 : p = 1 := by omega
        subst hp1
        have h0 := hOv 0 (by omega)
        have h1 := hOv 1 (by omega)
        rw [add_zero] at h0
        rw [show n + 1 + 1 = n + 2 by omega] at h1
        exact not_three_equal_thueMorseWord n ⟨h0, h1⟩
      · have hp3 : 3 ≤ p := by omega
        have h_even_start : ∀ k : ℕ,
            (∀ i < 4, thueMorseWord (2 * k + i) = thueMorseWord (2 * k + p + i)) → False := by
          intro k hk4
          have e0 := hk4 0 (by omega)
          have e1 := hk4 1 (by omega)
          have e2 := hk4 2 (by omega)
          have e3 := hk4 3 (by omega)
          rw [add_zero, thueMorseWord_two_mul,
            show 2 * k + p + 0 = 2 * (k + q) + 1 by omega, thueMorseWord_two_mul_add_one] at e0
          rw [thueMorseWord_two_mul_add_one,
            show 2 * k + p + 1 = 2 * (k + q + 1) by omega, thueMorseWord_two_mul] at e1
          rw [show 2 * k + 2 = 2 * (k + 1) by omega, thueMorseWord_two_mul,
            show 2 * k + p + 2 = 2 * (k + q + 1) + 1 by omega, thueMorseWord_two_mul_add_one] at e2
          rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, thueMorseWord_two_mul_add_one,
            show 2 * k + p + 3 = 2 * (k + q + 2) by omega, thueMorseWord_two_mul] at e3
          have s01 : thueMorseWord (k + q) = thueMorseWord (k + q + 1) := by
            cases hA : thueMorseWord k <;> cases hB : thueMorseWord (k + q) <;>
              cases hC : thueMorseWord (k + q + 1) <;> simp_all
          have s12 : thueMorseWord (k + q + 1) = thueMorseWord (k + q + 2) := by
            cases hA : thueMorseWord (k + 1) <;> cases hB : thueMorseWord (k + q + 1) <;>
              cases hC : thueMorseWord (k + q + 2) <;> simp_all
          exact not_three_equal_thueMorseWord (k + q) ⟨s01, s12⟩
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact h_even_start k fun i hi ↦ by
            have heq : 2 * k = n := by omega
            rw [heq]
            exact hOv i (by omega)
        · exact h_even_start (k + 1) fun i hi ↦ by
            have heq1 : 2 * (k + 1) + i = n + (i + 1) := by omega
            have heq2 : 2 * (k + 1) + p + i = n + p + (i + 1) := by omega
            rw [heq1, heq2]
            exact hOv (i + 1) (by omega)

/-- The Thue–Morse subshift $\Sigma_m = \overline{\mathcal{O}^+(m)} \subseteq \mathbb{N} \to
\mathrm{Bool}$ generated by the shift-orbit closure of `thueMorseWord`. -/
def thueMorseSubshift : Subshift Bool ℕ :=
  Subshift.hull {thueMorseWord}

/-- Every finite prefix of a point in `thueMorseSubshift` occurs in `thueMorseWord`. -/
theorem exists_shift_thueMorseWord_eq_of_mem {x : ℕ → Bool} (hx : x ∈ thueMorseSubshift)
    (L : ℕ) : ∃ n : ℕ, prefixWord (shift n thueMorseWord) L = prefixWord x L := by
  rw [thueMorseSubshift, Subshift.mem_hull_iff, mem_closure_iff] at hx
  obtain ⟨y, hyU, _, ⟨n, rfl⟩, z, hz, rfl⟩ :=
    hx {y : ℕ → Bool | prefixWord y L = prefixWord x L}
      (isOpen_pi_iff.mpr fun z hz ↦ ⟨Finset.range L, fun i ↦ {z i},
        fun _ _ ↦ ⟨isOpen_discrete _, rfl⟩, fun w hw ↦ by
          refine prefixWord_eq_iff.mpr ⟨length_prefixWord x L, fun i hi ↦ ?_⟩
          have hwi := hw i (Finset.mem_range.mpr (by simpa using hi))
          simp only [mem_singleton_iff] at hwi
          have hzi := (prefixWord_eq_iff.mp hz).2 i hi
          exact hwi.trans hzi⟩) rfl
  simp only [mem_singleton_iff] at hz
  subst hz
  exact ⟨n, hyU⟩

/-- `thueMorseSubshift` contains no periodic sequence `periodicSeq u hu`. -/
theorem no_periodicSeq_in_thueMorseSubshift (u : List Bool) (hu : 0 < u.length) :
    periodicSeq u hu ∉ thueMorseSubshift := by
  intro hmem
  obtain ⟨n, hn⟩ := exists_shift_thueMorseWord_eq_of_mem hmem (3 * u.length + 1)
  refine thueMorseWord_overlap_free u.length hu n fun i hi ↦ ?_
  have h1 := congrArg (fun w : List Bool ↦ w[i]?) hn
  have h2 := congrArg (fun w : List Bool ↦ w[u.length + i]?) hn
  have hi1 : i < 3 * u.length + 1 := by omega
  have hi2 : u.length + i < 3 * u.length + 1 := by omega
  rw [List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hi1),
    List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hi1),
    getElem_prefixWord, getElem_prefixWord, shift_apply] at h1
  rw [List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hi2),
    List.getElem?_eq_getElem (by rw [length_prefixWord]; exact hi2),
    getElem_prefixWord, getElem_prefixWord, shift_apply] at h2
  have eq1 : thueMorseWord (n + i) = periodicSeq u hu i := Option.some.inj h1
  have eq2 : thueMorseWord (n + (u.length + i)) = periodicSeq u hu (u.length + i) :=
    Option.some.inj h2
  rw [← add_assoc] at eq2
  rw [eq1, eq2, periodicSeq_apply, periodicSeq_apply]
  congr 1
  exact (Nat.add_mod_left u.length i).symm

end ThueMorse

/-! ### 2. Cover graph of Figure 1 and synchronized non-sofic subshift -/

section MorseCover

/-- Map a Boolean symbol `0, 1` into the three-letter alphabet `Fin 3`. -/
def toFin3 : Bool → Fin 3
  | false => 0
  | true => 1

/-- `toFin3` is injective. -/
theorem toFin3_injective : Injective toFin3 := by
  rintro (_ | _) (_ | _) <;> simp [toFin3]

/-- `toFin3 b` is never `2 : Fin 3`. -/
@[simp]
theorem toFin3_ne_two (b : Bool) : toFin3 b ≠ 2 := by
  cases b <;> decide

/-- Embedding of the Thue–Morse sequence $m = m_0 m_1 \cdots$ into `ℕ → Fin 3`. -/
def thueMorseEmbedded : ℕ → Fin 3 :=
  fun n ↦ toFin3 (thueMorseWord n)

/-- The Thue–Morse fixed point `thueMorseWord` is not periodic. -/
theorem thueMorseWord_ne_periodicSeq (u : List Bool) (hu : 0 < u.length) :
    periodicSeq u hu ≠ thueMorseWord := by
  intro heq
  have hroot : thueMorseWord ∈ thueMorseSubshift := Subshift.subset_hull {thueMorseWord} rfl
  exact no_periodicSeq_in_thueMorseSubshift u hu (heq ▸ hroot)

/-- The embedded Thue–Morse sequence `thueMorseEmbedded` is not periodic. -/
theorem thueMorseEmbedded_ne_periodicSeq (u : List (Fin 3)) (hu : 0 < u.length) :
    periodicSeq u hu ≠ thueMorseEmbedded := by
  intro heq
  let ub : List Bool := u.map (fun a ↦ decide (a = 1))
  have hub : 0 < ub.length := by simpa [ub] using hu
  refine thueMorseWord_ne_periodicSeq ub hub (funext fun n ↦ toFin3_injective ?_)
  have hn := congrFun heq n
  simp only [periodicSeq_apply, ub, List.length_map, List.getElem_map] at hn ⊢
  match hval : u[n % u.length]'(Nat.mod_lt n hu) with
  | 0 => simpa [hval, toFin3, thueMorseEmbedded] using hn
  | 1 => simpa [hval, toFin3, thueMorseEmbedded] using hn
  | 2 =>
    rw [hval] at hn
    exact absurd hn.symm (toFin3_ne_two _)

/-- Directed labeled edges of the infinite cover graph in Figure 1 (`\label{Fig: Morse}`):
forward edges $v \xrightarrow{m_v} v + 1$ for all $v \in \mathbb{N}$ and return edges
$2(k+1) \xrightarrow{2} 0$ for all $k \in \mathbb{N}$. -/
def morseGraphStep (v w : ℕ) (a : Fin 3) : Prop :=
  (w = v + 1 ∧ a = toFin3 (thueMorseWord v)) ∨
    (∃ k : ℕ, v = 2 * (k + 1) ∧ w = 0 ∧ a = 2)

/-- An edge of `morseGraphStep` carries label `2` if and only if it jumps to vertex `0`. -/
theorem morseGraphStep_eq_two_iff {v w : ℕ} {a : Fin 3} (h : morseGraphStep v w a) :
    a = 2 ↔ w = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩
  · simp
  · simp

/-- `morseGraphStep` is right-resolving: a vertex `v` and label `a` uniquely determine `w`. -/
theorem morseGraphStep_right_resolving {v w₁ w₂ : ℕ} {a : Fin 3}
    (h₁ : morseGraphStep v w₁ a) (h₂ : morseGraphStep v w₂ a) : w₁ = w₂ := by
  by_cases ha : a = 2
  · rw [(morseGraphStep_eq_two_iff h₁).mp ha, (morseGraphStep_eq_two_iff h₂).mp ha]
  · rcases h₁ with ⟨rfl, _⟩ | ⟨_, _, _, rfl⟩
    · rcases h₂ with ⟨rfl, _⟩ | ⟨_, _, _, rfl⟩
      · rfl
      · exact absurd rfl ha
    · exact absurd rfl ha

/-- Infinite walks in the cover graph starting at an arbitrary vertex `v 0 : ℕ`. -/
def morseAnyWalkLabels : Set (ℕ → Fin 3) :=
  {σ : ℕ → Fin 3 | ∃ v : ℕ → ℕ, ∀ n : ℕ, morseGraphStep (v n) (v (n + 1)) (σ n)}

/-- Infinite walks in the cover graph starting at the root vertex `0`. -/
def morseRootWalkLabels : Set (ℕ → Fin 3) :=
  {σ : ℕ → Fin 3 | ∃ v : ℕ → ℕ, v 0 = 0 ∧ ∀ n : ℕ, morseGraphStep (v n) (v (n + 1)) (σ n)}

/-- The synchronized cover subshift $\Sigma \subseteq \mathbb{N} \to \mathrm{Fin}\,3$ generated by
infinite walks in Figure 1 (`\label{Fig: Morse}`). -/
def morseCoverSubshift : Subshift (Fin 3) ℕ :=
  Subshift.hull morseRootWalkLabels

private theorem mapsTo_shift_morseAnyWalkLabels (k : ℕ) :
    MapsTo (shift k) morseAnyWalkLabels morseAnyWalkLabels := by
  rintro σ ⟨v, hv⟩
  refine ⟨shift k v, fun n ↦ ?_⟩
  simpa [shift_apply, add_assoc] using hv (k + n)

private theorem iUnion_shift_morseRootWalkLabels :
    (⋃ k : ℕ, shift k '' morseRootWalkLabels) = morseAnyWalkLabels := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨k, rfl⟩, σ, ⟨v, _, hv⟩, rfl⟩
    exact mapsTo_shift_morseAnyWalkLabels k ⟨v, hv⟩
  · rintro σ ⟨v, hv⟩
    let v₀ : ℕ := v 0
    let w : List (Fin 3) := prefixWord thueMorseEmbedded v₀
    let σ' : ℕ → Fin 3 := PiNat.prependWord w σ
    let v' : ℕ → ℕ := fun n ↦ if n < v₀ then n else v (n - v₀)
    have hv' : v' 0 = 0 ∧ ∀ n : ℕ, morseGraphStep (v' n) (v' (n + 1)) (σ' n) := by
      refine ⟨?_, fun n ↦ ?_⟩
      · dsimp [v']
        split_ifs with h0
        · rfl
        · have hv0 : v₀ = 0 := by omega
          simp [hv0, v₀]
      · by_cases hn1 : n + 1 < v₀
        · have hn : n < v₀ := by omega
          have hlen : n < w.length := by simpa [w, v₀] using hn
          simp only [v', hn, hn1, ↓reduceIte, σ', PiNat.prependWord_apply_of_lt hlen,
            getElem_prefixWord, thueMorseEmbedded, w]
          exact Or.inl ⟨rfl, rfl⟩
        · by_cases hn : n < v₀
          · have hnv : n + 1 = v₀ := by omega
            have hlen : n < w.length := by simpa [w, v₀] using hn
            have hsub : v₀ - v₀ = 0 := Nat.sub_self v₀
            simp only [v', hn, hnv, lt_irrefl, ↓reduceIte, hsub, σ',
              PiNat.prependWord_apply_of_lt hlen, getElem_prefixWord, thueMorseEmbedded, w]
            exact Or.inl ⟨hnv.symm, rfl⟩
          · have hge : w.length ≤ n := by simpa [w, v₀] using hn
            have hsub : n + 1 - v₀ = (n - v₀) + 1 := by omega
            simp only [v', hn, hn1, ↓reduceIte, hsub, σ', PiNat.prependWord_apply_of_le hge]
            have hwlen : w.length = v₀ := by simp [w]
            rw [hwlen]
            exact hv (n - v₀)
    refine mem_iUnion.mpr ⟨v₀, σ', ⟨v', hv'⟩, funext fun n ↦ ?_⟩
    have hge : w.length ≤ v₀ + n := by simp [w]
    simp only [shift_apply, σ', PiNat.prependWord_apply_of_le hge, w, length_prefixWord,
      Nat.add_sub_cancel_left]

/-- The carrier of `morseCoverSubshift` is the topological closure of `morseAnyWalkLabels`. -/
theorem coe_morseCoverSubshift :
    (morseCoverSubshift : Set (ℕ → Fin 3)) = closure morseAnyWalkLabels := by
  rw [morseCoverSubshift, Subshift.coe_hull, iUnion_shift_morseRootWalkLabels]

/-- `thueMorseEmbedded` belongs to `morseCoverSubshift`. -/
theorem thueMorseEmbedded_mem_morseCoverSubshift :
    thueMorseEmbedded ∈ morseCoverSubshift := by
  refine Subshift.subset_hull morseRootWalkLabels ?_
  exact ⟨fun n ↦ n, rfl, fun _ ↦ Or.inl ⟨rfl, rfl⟩⟩

private def IsMorseFiniteWalk (vs : List ℕ) (u : List (Fin 3)) : Prop :=
  ∃ hlen : vs.length = u.length + 1,
    ∀ (i : ℕ) (hi : i < u.length),
      morseGraphStep (vs[i]'(by omega)) (vs[i + 1]'(by omega)) (u[i]'hi)

private theorem isMorseFiniteWalk_append {vs₁ vs₂ : List ℕ} {u₁ u₂ : List (Fin 3)}
    (hw₁ : IsMorseFiniteWalk vs₁ u₁) (hw₂ : IsMorseFiniteWalk vs₂ u₂)
    (hjoin : vs₁[u₁.length]'(by have := hw₁.1; omega) = vs₂[0]'(by have := hw₂.1; omega)) :
    IsMorseFiniteWalk (vs₁ ++ vs₂.tail) (u₁ ++ u₂) := by
  have hlen₁ := hw₁.1
  have hlen₂ := hw₂.1
  refine ⟨by simp [hlen₁, hlen₂]; omega, fun i hi ↦ ?_⟩
  simp only [List.length_append] at hi
  rcases lt_or_ge i u₁.length with hlt | hge
  · have hv1 : (vs₁ ++ vs₂.tail)[i]'(by simp [hlen₁, hlen₂]; omega) =
        vs₁[i]'(by omega) := List.getElem_append_left (by omega)
    have hv2 : (vs₁ ++ vs₂.tail)[i + 1]'(by simp [hlen₁, hlen₂]; omega) =
        vs₁[i + 1]'(by omega) := List.getElem_append_left (by omega)
    have hu : (u₁ ++ u₂)[i]'(by simp; omega) = u₁[i]'hlt := List.getElem_append_left hlt
    rw [hv1, hv2, hu]
    exact hw₁.2 i hlt
  · have hv2 : (vs₁ ++ vs₂.tail)[i + 1]'(by simp [hlen₁, hlen₂]; omega) =
        vs₂[i - u₁.length + 1]'(by omega) := by
      rw [List.getElem_append_right (by omega), List.getElem_tail]
      congr 1
      omega
    have hu : (u₁ ++ u₂)[i]'(by simp; omega) = u₂[i - u₁.length]'(by omega) :=
      List.getElem_append_right hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · have hv1 : (vs₁ ++ vs₂.tail)[u₁.length]'(by simp [hlen₁, hlen₂]; omega) =
          vs₂[0]'(by omega) := by
        rw [List.getElem_append_left (by omega)]
        exact hjoin
      rw [hv1, hv2, hu]
      simpa using hw₂.2 0 (by omega)
    · have hv1 : (vs₁ ++ vs₂.tail)[i]'(by simp [hlen₁, hlen₂]; omega) =
          vs₂[i - u₁.length]'(by omega) := by
        rw [List.getElem_append_right (by omega), List.getElem_tail]
        congr 1
        omega
      rw [hv1, hv2, hu]
      exact hw₂.2 (i - u₁.length) (by omega)

private theorem isMorseFiniteWalk_append_last {vs₁ vs₂ : List ℕ} {u₁ u₂ : List (Fin 3)}
    (hw₁ : IsMorseFiniteWalk vs₁ u₁) (hw₂ : IsMorseFiniteWalk vs₂ u₂)
    (hjoin : vs₁[u₁.length]'(by have := hw₁.1; omega) = vs₂[0]'(by have := hw₂.1; omega)) :
    (vs₁ ++ vs₂.tail)[(u₁ ++ u₂).length]'(by
      have h1 := hw₁.1; have h2 := hw₂.1; simp only [List.length_append, List.length_tail]; omega) =
      vs₂[u₂.length]'(by have h2 := hw₂.1; omega) := by
  have h1 := hw₁.1
  have h2 := hw₂.1
  rcases Nat.eq_zero_or_pos u₂.length with hu2 | hu2
  · have hnil : u₂ = [] := List.length_eq_zero_iff.mp hu2
    subst hnil
    simp only [List.append_nil, List.length_nil]
    rw [List.getElem_append_left (by omega)]
    exact hjoin
  · rw [List.getElem_append_right (by simp only [List.length_append]; omega), List.getElem_tail]
    congr 1
    simp only [List.length_append]
    omega

private theorem isMorseFiniteWalk_forward (v₀ k : ℕ) :
    IsMorseFiniteWalk (List.ofFn fun i : Fin (k + 1) ↦ v₀ + i.1)
      (prefixWord (shift v₀ thueMorseEmbedded) k) := by
  refine ⟨by simp, fun i hi ↦ ?_⟩
  simp only [List.getElem_ofFn, getElem_prefixWord, shift_apply, thueMorseEmbedded]
  exact Or.inl ⟨by omega, rfl⟩

private theorem mem_prefixLanguage_morseCoverSubshift_iff {u : List (Fin 3)} :
    u ∈ prefixLanguage (morseCoverSubshift : Set (ℕ → Fin 3)) ↔
      ∃ vs : List ℕ, IsMorseFiniteWalk vs u := by
  rw [mem_prefixLanguage_iff, coe_morseCoverSubshift]
  refine ⟨?_, ?_⟩
  · rintro ⟨σ, hσ, hpre⟩
    rw [mem_closure_iff] at hσ
    obtain ⟨τ, hτu, v, hv⟩ := hσ {τ : ℕ → Fin 3 | prefixWord τ u.length = u}
      (isOpen_pi_iff.mpr fun z hz ↦ ⟨Finset.range u.length, fun i ↦ {z i},
        fun _ _ ↦ ⟨isOpen_discrete _, rfl⟩, fun w hw ↦ by
          refine prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩
          have hwi := hw i (Finset.mem_range.mpr (by simpa using hi))
          simp only [mem_singleton_iff] at hwi
          have hzi := (prefixWord_eq_iff.mp hz).2 i hi
          exact hwi.trans hzi⟩) hpre
    refine ⟨List.ofFn fun i : Fin (u.length + 1) ↦ v i.1, by simp, fun i hi ↦ ?_⟩
    simp only [List.getElem_ofFn]
    have hget := (prefixWord_eq_iff.mp hτu).2 i hi
    rw [← hget]
    exact hv i
  · rintro ⟨vs, hlen, hstep⟩
    have hvs_ne : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
    let vend : ℕ := vs.getLast hvs_ne
    let tail : ℕ → Fin 3 := shift vend thueMorseEmbedded
    let vtail : ℕ → ℕ := fun n ↦ vend + n
    let σ : ℕ → Fin 3 := PiNat.prependWord u tail
    let v : ℕ → ℕ := fun n ↦ if h : n < vs.length then vs[n]'h else vtail (n - u.length)
    have hv : ∀ n : ℕ, morseGraphStep (v n) (v (n + 1)) (σ n) := fun n ↦ by
      by_cases hn : n < u.length
      · have h1 : n < vs.length := by omega
        have h2 : n + 1 < vs.length := by omega
        simp only [v, h1, h2, ↓reduceDIte, σ, PiNat.prependWord_apply_of_lt hn]
        exact hstep n hn
      · by_cases hneq : n = u.length
        · subst hneq
          have h1 : u.length < vs.length := by omega
          have h2 : ¬ u.length + 1 < vs.length := by omega
          have hlast : vs[u.length]'h1 = vend := by
            simp [vend, List.getLast_eq_getElem, hlen]
          simp only [v, h1, h2, ↓reduceDIte, σ, PiNat.prependWord_apply_of_le (le_refl _),
            Nat.sub_self, hlast, tail, shift_apply, thueMorseEmbedded]
          exact Or.inl ⟨by simp [vtail], rfl⟩
        · have h1 : ¬ n < vs.length := by omega
          have h2 : ¬ n + 1 < vs.length := by omega
          have hge : u.length ≤ n := by omega
          have hsub : n + 1 - u.length = (n - u.length) + 1 := by omega
          simp only [v, h1, h2, ↓reduceDIte, σ, PiNat.prependWord_apply_of_le hge, hsub, vtail,
            tail, shift_apply, thueMorseEmbedded]
          exact Or.inl ⟨by omega, rfl⟩
    exact ⟨σ, subset_closure ⟨v, hv⟩, prefixWord_prependWord u tail⟩

private theorem forward_walk_of_ne_two {vs : List ℕ} {u : List (Fin 3)}
    (hw : IsMorseFiniteWalk vs u) (hno2 : ∀ a ∈ u, a ≠ 2) :
    ∀ (i : ℕ) (hi : i ≤ u.length),
      vs[i]'(by have := hw.1; omega) = vs[0]'(by have := hw.1; omega) + i ∧
      ∀ (j : ℕ) (hj : j < i),
        u[j]'(by omega) = toFin3 (thueMorseWord (vs[0]'(by have := hw.1; omega) + j)) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨by simp, fun j hj ↦ (Nat.not_lt_zero j hj).elim⟩
  | succ i ih =>
    intro hi
    obtain ⟨hvi, hui⟩ := ih (by omega)
    have hstep := hw.2 i (by omega)
    have hne : u[i]'(by omega) ≠ 2 := hno2 _ (List.getElem_mem _)
    rcases hstep with ⟨hvsucc, hasucc⟩ | ⟨_, _, _, ha2⟩
    · refine ⟨by rw [hvsucc, hvi]; omega, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hui j hlt
      · rw [hasucc, hvi]
    · exact absurd ha2 hne

/-- The singleton word `[2]` is synchronizing for `morseCoverSubshift`. -/
theorem isSynchronizingWord_two : IsSynchronizingWord morseCoverSubshift [2] := by
  refine ⟨mem_prefixLanguage_morseCoverSubshift_iff.mpr
      ⟨[2, 0], rfl, fun i hi ↦ by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact Or.inr ⟨0, rfl, rfl, rfl⟩⟩, fun u w hu hw ↦ ?_⟩
  obtain ⟨vs₁, hw₁⟩ := mem_prefixLanguage_morseCoverSubshift_iff.mp hu
  obtain ⟨vs₂, hw₂⟩ := mem_prefixLanguage_morseCoverSubshift_iff.mp hw
  have hlast₁ : vs₁[u.length + 1]'(by have := hw₁.1; simp at *; omega) = 0 := by
    have hs := hw₁.2 u.length (by simp)
    rw [List.getElem_append_right (le_refl _)] at hs
    simp only [Nat.sub_self, List.getElem_singleton] at hs
    exact (morseGraphStep_eq_two_iff hs).mp rfl
  have hv₂1 : vs₂[1]'(by have := hw₂.1; simp at *; omega) = 0 := by
    have hs := hw₂.2 0 (by simp)
    have ha0 : ([2] ++ w)[0]'(by simp) = 2 := rfl
    rw [ha0] at hs
    exact (morseGraphStep_eq_two_iff hs).mp rfl
  let vs₂' : List ℕ := vs₂.tail
  have hlen₂ : vs₂.length = w.length + 2 := by
    have h := hw₂.1
    simp only [List.cons_append, List.nil_append, List.length_cons] at h
    omega
  have hw₂' : IsMorseFiniteWalk vs₂' w := by
    refine ⟨by simp [vs₂', hlen₂], fun i hi ↦ ?_⟩
    have hs := hw₂.2 (i + 1) (by simp; omega)
    have hai : ([2] ++ w)[i + 1]'(by simp; omega) = w[i] := rfl
    rw [hai] at hs
    simp only [vs₂', List.getElem_tail]
    exact hs
  refine mem_prefixLanguage_morseCoverSubshift_iff.mpr
    ⟨vs₁ ++ vs₂'.tail, isMorseFiniteWalk_append hw₁ hw₂' ?_⟩
  simp only [List.length_append, List.length_singleton, hlast₁, vs₂', List.getElem_tail, hv₂1]

/-- `morseCoverSubshift` is irreducible. -/
theorem isIrreducibleSubshift_morseCoverSubshift :
    IsIrreducibleSubshift morseCoverSubshift := by
  intro u hu w hw
  obtain ⟨vs₁, hw₁⟩ := mem_prefixLanguage_morseCoverSubshift_iff.mp hu
  obtain ⟨vs₂, hw₂⟩ := mem_prefixLanguage_morseCoverSubshift_iff.mp hw
  let vend : ℕ := vs₁[u.length]'(by have := hw₁.1; omega)
  let vstart : ℕ := vs₂[0]'(by have := hw₂.1; omega)
  let target : ℕ := 2 * (vend + 1)
  let b1 : List (Fin 3) := prefixWord (shift vend thueMorseEmbedded) (target - vend)
  let b2 : List (Fin 3) := prefixWord thueMorseEmbedded vstart
  let vsb1 : List ℕ := List.ofFn fun i : Fin (target - vend + 1) ↦ vend + i.1
  let vsb2 : List ℕ := List.ofFn fun i : Fin (vstart + 1) ↦ i.1
  have hb1 : IsMorseFiniteWalk vsb1 b1 := isMorseFiniteWalk_forward vend (target - vend)
  have hret : IsMorseFiniteWalk [target, 0] [2] :=
    ⟨rfl, fun i hi ↦ by
      have hi0 : i = 0 := by simp at hi; omega
      subst hi0; exact Or.inr ⟨vend, rfl, rfl, rfl⟩⟩
  have hb2 : IsMorseFiniteWalk vsb2 b2 := by
    simpa [vsb2, b2] using isMorseFiniteWalk_forward 0 vstart
  have hjoin1 : vs₁[u.length]'(by have := hw₁.1; omega) = vsb1[0]'(by simp [vsb1]) := by
    simp [vsb1, vend]
  have hwalk1 := isMorseFiniteWalk_append hw₁ hb1 hjoin1
  have hjoin2 : (vs₁ ++ vsb1.tail)[(u ++ b1).length]'(by
      have h1 := hw₁.1; have h2 := hb1.1; simp only [List.length_append, List.length_tail]; omega) =
      [target, 0][0]'(by simp) := by
    rw [isMorseFiniteWalk_append_last hw₁ hb1 hjoin1]
    simp only [vsb1, List.getElem_ofFn, b1, length_prefixWord]
    dsimp [target]
    omega
  have hwalk2 := isMorseFiniteWalk_append hwalk1 hret hjoin2
  have hjoin3 : ((vs₁ ++ vsb1.tail) ++ [target, 0].tail)[((u ++ b1) ++ [2]).length]'(by
      have h1 := hwalk1.1; have h2 := hret.1
      simp only [List.length_append, List.length_tail, List.length_singleton] at h1 h2 ⊢; omega) =
      vsb2[0]'(by simp [vsb2]) := by
    rw [isMorseFiniteWalk_append_last hwalk1 hret hjoin2]
    simp [vsb2]
  have hwalk3 := isMorseFiniteWalk_append hwalk2 hb2 hjoin3
  have hwalk4 := isMorseFiniteWalk_append hwalk3 hw₂ (by
    rw [isMorseFiniteWalk_append_last hwalk2 hb2 hjoin3]
    simp only [vsb2, List.getElem_ofFn, b2, length_prefixWord]
    rfl)
  have hwalk4_assoc : IsMorseFiniteWalk
      (vs₁ ++ vsb1.tail ++ [target, 0].tail ++ vsb2.tail ++ vs₂.tail)
      (u ++ (b1 ++ [2] ++ b2) ++ w) := by
    simpa only [List.append_assoc] using hwalk4
  exact ⟨b1 ++ [2] ++ b2, mem_prefixLanguage_morseCoverSubshift_iff.mpr ⟨_, hwalk4_assoc⟩⟩

/-- `morseCoverSubshift` is synchronized (irreducible with synchronizing word `[2]`). -/
theorem isSynchronizedSubshift_morseCoverSubshift :
    IsSynchronizedSubshift morseCoverSubshift :=
  ⟨isIrreducibleSubshift_morseCoverSubshift, [2], isSynchronizingWord_two⟩

private theorem two_dvd_of_four_match {v₀ : ℕ}
    (h4 : ∀ i < 4, thueMorseWord (v₀ + i) = thueMorseWord i) : 2 ∣ v₀ := by
  by_contra hnot
  obtain ⟨j, hj⟩ : ∃ j, v₀ = 2 * j + 1 := ⟨v₀ / 2, by omega⟩
  have h1 := h4 1 (by decide)
  have h2 := h4 2 (by decide)
  rw [hj, show 2 * j + 1 + 1 = 2 * (j + 1) by omega, thueMorseWord_two_mul,
    show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorseWord_two_mul_add_one, thueMorseWord_zero] at h1
  rw [hj, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, thueMorseWord_two_mul_add_one,
    show (2 : ℕ) = 2 * 1 by rfl, thueMorseWord_two_mul,
    show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorseWord_two_mul_add_one, thueMorseWord_zero] at h2
  simp only [Bool.not_false] at h1 h2
  rw [h1] at h2
  simp at h2

private theorem two_pow_dvd_of_prefix_thueMorse {k v₀ : ℕ} (hk : 1 ≤ k)
    (hmatch : ∀ i < 2 ^ (k + 1), thueMorseWord (v₀ + i) = thueMorseWord i) :
    2 ^ k ∣ v₀ := by
  induction k, hk using Nat.le_induction generalizing v₀ with
  | base =>
    simp only [pow_one]
    exact two_dvd_of_four_match fun i hi ↦ hmatch i hi
  | succ k hk ih =>
    have hle4 : 4 ≤ 2 ^ (k + 1 + 1) := by
      have h2 : (2 : ℕ) ^ 2 ≤ 2 ^ (k + 1 + 1) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
      omega
    have heven : 2 ∣ v₀ := two_dvd_of_four_match fun i hi ↦
      hmatch i (lt_of_lt_of_le hi hle4)
    obtain ⟨j, rfl⟩ : ∃ j, v₀ = 2 * j := ⟨v₀ / 2, by omega⟩
    have hdvd : 2 ^ k ∣ j := by
      refine ih fun i hi ↦ ?_
      have h2i : 2 * i < 2 ^ (k + 1 + 1) := by
        rw [pow_succ']
        omega
      have hm := hmatch (2 * i) h2i
      rw [← Nat.mul_add, thueMorseWord_two_mul, thueMorseWord_two_mul] at hm
      exact hm
    obtain ⟨q, rfl⟩ := hdvd
    refine ⟨q, ?_⟩
    rw [pow_succ']
    ring

private noncomputable def morseBlockPrefix (k : ℕ) : List (Fin 3) :=
  prefixWord thueMorseEmbedded (2 ^ (k + 1))

private noncomputable def morseBlockProbe (k : ℕ) : List (Fin 3) :=
  prefixWord thueMorseEmbedded (2 ^ k) ++ [toFin3 (!(thueMorseWord (2 ^ k)))]

private theorem thueMorseWord_two_pow {k : ℕ} (hk : 1 ≤ k) :
    thueMorseWord (2 ^ k) = true := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [pow_one, show (2 : ℕ) = 2 * 1 by rfl, thueMorseWord_two_mul,
      show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorseWord_two_mul_add_one, thueMorseWord_zero]
    rfl
  | succ k hk ih =>
    rw [pow_succ', thueMorseWord_two_mul, ih]

private theorem thueMorseWord_one_val : thueMorseWord 1 = true := by
  rw [show (1 : ℕ) = 2 * 0 + 1 by rfl, thueMorseWord_two_mul_add_one, thueMorseWord_zero]; rfl

private theorem thueMorseWord_three_val : thueMorseWord 3 = false := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by rfl, thueMorseWord_two_mul_add_one, thueMorseWord_one_val]; rfl

private theorem thueMorseWord_four_val : thueMorseWord 4 = true := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, thueMorseWord_two_mul,
    show (2 : ℕ) = 2 * 1 by rfl, thueMorseWord_two_mul, thueMorseWord_one_val]

private theorem thueMorseWord_five_val : thueMorseWord 5 = false := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, thueMorseWord_two_mul_add_one,
    show (2 : ℕ) = 2 * 1 by rfl, thueMorseWord_two_mul, thueMorseWord_one_val]; rfl

private theorem morseBlockProbe_mem_followerSet {k : ℕ} (hk : 1 ≤ k) :
    morseBlockProbe k ∈
      followerSet (morseCoverSubshift : Set (ℕ → Fin 3)) (morseBlockPrefix k) := by
  rw [mem_followerSet_iff, mem_prefixLanguage_morseCoverSubshift_iff]
  let len : ℕ := (morseBlockPrefix k ++ morseBlockProbe k).length
  have hlen_eq : len = 2 ^ (k + 1) + 2 ^ k + 1 := by
    simp only [len, morseBlockPrefix, morseBlockProbe, List.length_append, length_prefixWord,
      List.length_singleton]
    omega
  refine ⟨List.ofFn fun i : Fin (len + 1) ↦ 3 * 2 ^ k + i.1, by simp [len], fun i hi ↦ ?_⟩
  simp only [List.getElem_ofFn]
  refine Or.inl ⟨by omega, ?_⟩
  have hi' : i < 2 ^ (k + 1) + 2 ^ k + 1 := by omega
  rcases lt_or_ge i (2 ^ (k + 1)) with h1 | h1
  · rw [List.getElem_append_left (by simp only [morseBlockPrefix, length_prefixWord]; exact h1)]
    simp only [morseBlockPrefix, getElem_prefixWord, thueMorseEmbedded]
    congr 1
    rcases lt_or_ge i (2 ^ k) with h1a | h1b
    · have hidx : 3 * 2 ^ k + i = 2 ^ k * 3 + i := by ring
      rw [hidx, thueMorseWord_pow_two_mul_add h1a, thueMorseWord_three_val]
      simp
    · have hsub : i - 2 ^ k < 2 ^ k := by rw [pow_succ'] at h1; omega
      have hidx1 : 3 * 2 ^ k + i = 2 ^ k * 4 + (i - 2 ^ k) := by omega
      have hidx2 : i = 2 ^ k * 1 + (i - 2 ^ k) := by omega
      have hrhs : thueMorseWord i = Bool.xor (thueMorseWord 1) (thueMorseWord (i - 2 ^ k)) := by
        conv_lhs => rw [hidx2]
        exact thueMorseWord_pow_two_mul_add hsub
      rw [hidx1, thueMorseWord_pow_two_mul_add hsub, hrhs, thueMorseWord_four_val,
        thueMorseWord_one_val]
  · rw [List.getElem_append_right (by simp only [morseBlockPrefix, length_prefixWord]; exact h1)]
    simp only [morseBlockPrefix, length_prefixWord, morseBlockProbe]
    rcases lt_or_ge (i - 2 ^ (k + 1)) (2 ^ k) with h2 | h2
    · rw [List.getElem_append_left (by simp only [length_prefixWord]; exact h2)]
      simp only [getElem_prefixWord, thueMorseEmbedded]
      congr 1
      have hidx : 3 * 2 ^ k + i = 2 ^ k * 5 + (i - 2 ^ (k + 1)) := by
        rw [pow_succ'] at h1 ⊢
        omega
      rw [hidx, thueMorseWord_pow_two_mul_add h2, thueMorseWord_five_val]
      simp
    · have heq : i - 2 ^ (k + 1) = 2 ^ k := by omega
      rw [List.getElem_append_right (by simp only [length_prefixWord]; exact h2)]
      simp only [length_prefixWord, heq, Nat.sub_self, List.getElem_singleton,
        thueMorseWord_two_pow hk, Bool.not_true]
      have hidx : 3 * 2 ^ k + i = 2 ^ k * 6 := by
        rw [pow_succ'] at heq
        omega
      rw [hidx, show 2 ^ k * 6 = 2 * (2 ^ k * 3) by ring, thueMorseWord_two_mul]
      have h3 : 2 ^ k * 3 = 2 ^ k * 3 + 0 := by ring
      rw [h3, thueMorseWord_pow_two_mul_add (Nat.two_pow_pos k), thueMorseWord_three_val,
        thueMorseWord_zero]
      rfl

private theorem morseBlockProbe_notMem_followerSet {k k' : ℕ} (hk : 1 ≤ k) (hkk : k < k') :
    morseBlockProbe k ∉
      followerSet (morseCoverSubshift : Set (ℕ → Fin 3)) (morseBlockPrefix k') := by
  intro hmem
  rw [mem_followerSet_iff, mem_prefixLanguage_morseCoverSubshift_iff] at hmem
  obtain ⟨vs, hw⟩ := hmem
  have hno2 : ∀ a ∈ morseBlockPrefix k' ++ morseBlockProbe k, a ≠ 2 := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      simp [morseBlockPrefix, thueMorseEmbedded]
    · rw [morseBlockProbe, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        simp [thueMorseEmbedded]
      · exact toFin3_ne_two _
  have hwalk := (forward_walk_of_ne_two hw hno2 _ (le_refl _)).2
  let v₀ : ℕ := vs[0]'(by have := hw.1; omega)
  have hpre_match : ∀ i < 2 ^ (k' + 1), thueMorseWord (v₀ + i) = thueMorseWord i := by
    intro i hi
    have hstep := hwalk i (by
      simp only [morseBlockPrefix, morseBlockProbe, List.length_append, length_prefixWord,
        List.length_singleton]
      have := Nat.two_pow_pos k
      omega)
    rw [List.getElem_append_left (by simp only [morseBlockPrefix, length_prefixWord]; exact hi)]
      at hstep
    simp only [morseBlockPrefix, getElem_prefixWord, thueMorseEmbedded] at hstep
    exact (toFin3_injective hstep).symm
  obtain ⟨q, hq⟩ := two_pow_dvd_of_prefix_thueMorse (by omega : 1 ≤ k') hpre_match
  have h0_eq : thueMorseWord (v₀ + 2 ^ (k' + 1)) = false := by
    have hstep := hwalk (2 ^ (k' + 1)) (by
      simp only [morseBlockPrefix, morseBlockProbe, List.length_append, length_prefixWord,
        List.length_singleton]
      have := Nat.two_pow_pos k
      omega)
    rw [List.getElem_append_right
      (by simp only [morseBlockPrefix, length_prefixWord]; exact le_refl _)] at hstep
    simp only [morseBlockPrefix, length_prefixWord, Nat.sub_self, morseBlockProbe] at hstep
    rw [List.getElem_append_left (by simp only [length_prefixWord]; exact Nat.two_pow_pos k)]
      at hstep
    simp only [getElem_prefixWord, thueMorseEmbedded, thueMorseWord_zero] at hstep
    exact (toFin3_injective hstep).symm
  have hk_step := hwalk (2 ^ (k' + 1) + 2 ^ k) (by
    simp only [morseBlockPrefix, morseBlockProbe, List.length_append, length_prefixWord,
      List.length_singleton, ← add_assoc]
    exact Nat.lt_succ_self _)
  rw [List.getElem_append_right
    (by simp only [morseBlockPrefix, length_prefixWord]; exact Nat.le_add_right _ _)] at hk_step
  simp only [morseBlockPrefix, length_prefixWord, Nat.add_sub_cancel_left, morseBlockProbe]
    at hk_step
  rw [List.getElem_append_right (by simp only [length_prefixWord]; exact le_refl _)] at hk_step
  simp only [length_prefixWord, Nat.sub_self, List.getElem_singleton] at hk_step
  have hlast_eq : thueMorseWord (v₀ + (2 ^ (k' + 1) + 2 ^ k)) = !(thueMorseWord (2 ^ k)) :=
    (toFin3_injective hk_step).symm
  have hidx0 : v₀ + 2 ^ (k' + 1) = 2 ^ k' * (q + 2) + 0 := by
    rw [hq, pow_succ']
    ring
  rw [hidx0, thueMorseWord_pow_two_mul_add (Nat.two_pow_pos k'), thueMorseWord_zero,
    Bool.xor_false] at h0_eq
  have hlt : 2 ^ k < 2 ^ k' := Nat.pow_lt_pow_right (by decide : 1 < 2) hkk
  have hidxk : v₀ + (2 ^ (k' + 1) + 2 ^ k) = 2 ^ k' * (q + 2) + 2 ^ k := by
    rw [hq, pow_succ']
    ring
  rw [hidxk, thueMorseWord_pow_two_mul_add hlt, h0_eq, Bool.false_xor,
    thueMorseWord_two_pow hk] at hlast_eq
  simp at hlast_eq

/-- `morseCoverSubshift` is **not** sofic: its follower-set family is infinite. -/
theorem not_isSofic_morseCoverSubshift : ¬ morseCoverSubshift.IsSofic := by
  rw [Subshift.isSofic_iff_finite_followerSetFamily]
  intro hfin
  let F : ℕ → Set (List (Fin 3)) :=
    fun k ↦ followerSet (morseCoverSubshift : Set (ℕ → Fin 3)) (morseBlockPrefix (k + 1))
  have hinj : Injective F := by
    intro k₁ k₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · have h1 := morseBlockProbe_mem_followerSet (by omega : 1 ≤ k₁ + 1)
      have h2 := morseBlockProbe_notMem_followerSet
        (by omega : 1 ≤ k₁ + 1) (by omega : k₁ + 1 < k₂ + 1)
      change morseBlockProbe (k₁ + 1) ∈ F k₁ at h1
      rw [heq] at h1
      exact absurd h1 h2
    · rfl
    · have h1 := morseBlockProbe_mem_followerSet (by omega : 1 ≤ k₂ + 1)
      have h2 := morseBlockProbe_notMem_followerSet
        (by omega : 1 ≤ k₂ + 1) (by omega : k₂ + 1 < k₁ + 1)
      change morseBlockProbe (k₂ + 1) ∈ F k₂ at h1
      rw [← heq] at h1
      exact absurd h1 h2
  have hsub : range F ⊆ followerSetFamily (morseCoverSubshift : Set (ℕ → Fin 3)) := by
    rintro _ ⟨k, rfl⟩
    refine followerSet_mem_followerSetFamily ?_
    exact ⟨thueMorseEmbedded, thueMorseEmbedded_mem_morseCoverSubshift, by simp [morseBlockPrefix]⟩
  exact (Set.infinite_range_of_injective hinj) (hfin.subset hsub)

end MorseCover

/-! ### 3. Circle IFS of Example 4.8 -/

section MorseCircleIFS

/-- Integer rotation weights `0 ↦ 1`, `1 ↦ -1`, `2 ↦ 2` of the three generators on `AddCircle 1`. -/
def morseSymbolWeight : Fin 3 → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => 2

/-- Cumulative rotation weight of a finite word `u : List (Fin 3)`. -/
def morseWordWeight (u : List (Fin 3)) : ℤ :=
  (u.map morseSymbolWeight).sum

/-- `morseWordWeight` of the empty word is `0`. -/
@[simp]
theorem morseWordWeight_nil : morseWordWeight [] = 0 := rfl

/-- `morseWordWeight` distributes over `List.cons`. -/
@[simp]
theorem morseWordWeight_cons (a : Fin 3) (u : List (Fin 3)) :
    morseWordWeight (a :: u) = morseSymbolWeight a + morseWordWeight u := rfl

/-- `morseWordWeight` distributes over concatenation. -/
@[simp]
theorem morseWordWeight_append (u v : List (Fin 3)) :
    morseWordWeight (u ++ v) = morseWordWeight u + morseWordWeight v := by
  simp [morseWordWeight]

/-- The three circle rotations $f_0(s) = s + \alpha$, $f_1(s) = s - \alpha$, and
$f_2(s) = s + 2\alpha$ on `AddCircle (1 : ℝ)`. -/
def morseCircleMaps (α : ℝ) : Fin 3 → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)
  | 0, s => s + (α : AddCircle (1 : ℝ))
  | 1, s => s - (α : AddCircle (1 : ℝ))
  | 2, s => s + ((2 * α : ℝ) : AddCircle (1 : ℝ))

/-- The generalized IFS $\mathfrak{I} = (S^1, \{f_0, f_1, f_2\}, \Sigma)$ of Example 4.8. -/
def morseCircleIFS (α : ℝ) : GeneralizedIFS (AddCircle (1 : ℝ)) (Fin 3) where
  maps := morseCircleMaps α
  continuous_maps
    | 0 => continuous_id.add continuous_const
    | 1 => continuous_id.sub continuous_const
    | 2 => continuous_id.add continuous_const
  subshift := morseCoverSubshift

/-- Every generator of `morseCircleIFS α` is surjective. -/
theorem morseCircleIFS_isSurjective (α : ℝ) : (morseCircleIFS α).IsSurjective
  | 0 => fun s ↦ ⟨s - (α : AddCircle (1 : ℝ)), sub_add_cancel s _⟩
  | 1 => fun s ↦ ⟨s + (α : AddCircle (1 : ℝ)), add_sub_cancel_right s _⟩
  | 2 => fun s ↦ ⟨s - ((2 * α : ℝ) : AddCircle (1 : ℝ)), sub_add_cancel s _⟩

/-- Composition of `morseCircleMaps α` along `u` rotates by `(morseWordWeight u) • α`. -/
theorem wordMap_morseCircleMaps (α : ℝ) (u : List (Fin 3)) (s : AddCircle (1 : ℝ)) :
    wordMap (morseCircleMaps α) u s =
      s + (morseWordWeight u : ℤ) • (α : AddCircle (1 : ℝ)) := by
  induction u generalizing s with
  | nil => simp
  | cons a u ih =>
    rw [wordMap_cons, comp_apply, ih, morseWordWeight_cons, add_zsmul, ← add_assoc]
    congr 1
    fin_cases a
    · simp [morseCircleMaps, morseSymbolWeight]
    · simp [morseCircleMaps, morseSymbolWeight, sub_eq_add_neg]
    · have h2 : ((2 * α : ℝ) : AddCircle (1 : ℝ)) = (2 : ℤ) • (α : AddCircle (1 : ℝ)) := by
        rw [← AddCircle.coe_zsmul, two_zsmul, two_mul]
      simp [morseCircleMaps, morseSymbolWeight, h2]

private theorem morseWordWeight_thueMorse_even (l : ℕ) :
    morseWordWeight (prefixWord thueMorseEmbedded (l * 2)) = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have hsplit : (l + 1) * 2 = l * 2 + 1 + 1 := by omega
    rw [hsplit, prefixWord_succ, prefixWord_succ, morseWordWeight_append,
      morseWordWeight_append, ih]
    simp only [morseWordWeight_cons, morseWordWeight_nil, add_zero, zero_add, thueMorseEmbedded]
    rw [Nat.mul_comm l 2, thueMorseWord_two_mul, thueMorseWord_two_mul_add_one]
    cases thueMorseWord l <;> rfl

/-- Along `thueMorseEmbedded`, every point `s : AddCircle (1 : ℝ)` is periodic of period `2`. -/
theorem forall_isPeriodicAlong_thueMorse (α : ℝ) (s : AddCircle (1 : ℝ)) :
    IsPeriodicAlong (morseCircleMaps α) thueMorseEmbedded 2 s := by
  refine ⟨by decide, fun l _ ↦ ?_⟩
  rw [ndsBlock_eq_wordMap_prefixWord, wordMap_morseCircleMaps,
    morseWordWeight_thueMorse_even, zero_zsmul, add_zero]

private def morseVertexPotential (v : ℕ) : ℤ :=
  if v % 2 = 0 then 0 else morseSymbolWeight (toFin3 (thueMorseWord (v - 1)))

private theorem morseVertexPotential_bounds (v : ℕ) :
    -1 ≤ morseVertexPotential v ∧ morseVertexPotential v ≤ 1 := by
  dsimp [morseVertexPotential]
  split_ifs
  · omega
  · cases thueMorseWord (v - 1) <;> simp [toFin3, morseSymbolWeight]

private theorem morseGraphStep_potential {v w : ℕ} {a : Fin 3} (h : morseGraphStep v w a) :
    morseVertexPotential v + morseSymbolWeight a =
      morseVertexPotential w + (if a = 2 then 2 else 0) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl, rfl⟩
  · have hne : toFin3 (thueMorseWord v) ≠ 2 := toFin3_ne_two _
    simp only [hne, ↓reduceIte, add_zero, morseVertexPotential]
    rcases Nat.even_or_odd v with ⟨k, hk⟩ | ⟨k, hk⟩
    · subst hk
      have hev : (k + k) % 2 = 0 := by omega
      have hodd : (k + k + 1) % 2 ≠ 0 := by omega
      simp [hev, hodd]
    · subst hk
      have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
      have hev : (2 * k + 1 + 1) % 2 = 0 := by omega
      simp only [hodd, ↓reduceIte, hev, Nat.add_sub_cancel]
      rw [thueMorseWord_two_mul, thueMorseWord_two_mul_add_one]
      cases thueMorseWord k <;> rfl
  · simp [morseVertexPotential, morseSymbolWeight]

private theorem morseWordWeight_walk_ge {vs : List ℕ} {u : List (Fin 3)}
    (hw : IsMorseFiniteWalk vs u) :
    morseVertexPotential (vs[0]'(by have := hw.1; omega)) + morseWordWeight u =
      morseVertexPotential (vs[u.length]'(by have := hw.1; omega)) +
        2 * ((u.count 2 : ℕ) : ℤ) := by
  have hlen := hw.1
  have hind : ∀ (m : ℕ) (hm : m ≤ u.length),
      morseVertexPotential (vs[0]'(by omega)) + morseWordWeight (u.take m) =
        morseVertexPotential (vs[m]'(by omega)) + 2 * (((u.take m).count 2 : ℕ) : ℤ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have htake : u.take (m + 1) = u.take m ++ [u[m]'(by omega)] :=
        List.take_succ_eq_append_getElem _
      rw [htake, morseWordWeight_append, List.count_append, Nat.cast_add, mul_add, ← add_assoc,
        ih (by omega)]
      have hstep := morseGraphStep_potential (hw.2 m (by omega))
      have hsingle : morseWordWeight [u[m]'(by omega)] =
          morseSymbolWeight (u[m]'(by omega)) := add_zero _
      rw [hsingle, add_right_comm, hstep]
      have hcnt : (([u[m]'(by omega)].count 2 : ℕ) : ℤ) =
          if u[m]'(by omega) = 2 then 1 else 0 := by
        by_cases h2 : u[m]'(by omega) = 2
        · simp [h2]
        · simp [h2]
      rw [hcnt]
      split_ifs <;> ring
  simpa using hind u.length (le_refl _)

private theorem two_mem_of_periodicSeq_mem_morseCoverSubshift {u : List (Fin 3)}
    (hu : 0 < u.length) (hmem : periodicSeq u hu ∈ morseCoverSubshift) :
    (2 : Fin 3) ∈ u := by
  by_contra hno2
  let toBool : Fin 3 → Bool := fun a ↦ decide (a = 1)
  let ub : List Bool := u.map toBool
  have hub_len : 0 < ub.length := by simpa [ub] using hu
  have hseq_eq : ∀ n : ℕ, periodicSeq u hu n = toFin3 (periodicSeq ub hub_len n) := fun n ↦ by
    have ha_mem : u[n % u.length]'(Nat.mod_lt n hu) ∈ u := List.getElem_mem _
    have ha_ne2 : u[n % u.length]'(Nat.mod_lt n hu) ≠ 2 := fun h2 ↦ hno2 (h2 ▸ ha_mem)
    simp only [periodicSeq_apply, ub, List.length_map, List.getElem_map, toBool]
    match hval : u[n % u.length]'(Nat.mod_lt n hu) with
    | 0 => rfl
    | 1 => rfl
    | 2 => exact absurd hval ha_ne2
  have hb_in : periodicSeq ub hub_len ∈ thueMorseSubshift := by
    refine mem_of_isClosed_of_forall_prefixWord_mem thueMorseSubshift.isClosed fun L ↦ ?_
    have hpre_adm : prefixWord (periodicSeq u hu) L ∈
        prefixLanguage (morseCoverSubshift : Set (ℕ → Fin 3)) :=
      prefixWord_mem_prefixLanguage hmem L
    obtain ⟨vs, hw⟩ := mem_prefixLanguage_morseCoverSubshift_iff.mp hpre_adm
    have hpre_no2 : ∀ a ∈ prefixWord (periodicSeq u hu) L, a ≠ 2 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      rw [getElem_prefixWord, hseq_eq]
      exact toFin3_ne_two _
    have hmatch := (forward_walk_of_ne_two hw hpre_no2 L (by simp)).2
    let v₀ : ℕ := vs[0]'(by have := hw.1; omega)
    have hroot : thueMorseWord ∈ thueMorseSubshift :=
      Subshift.subset_hull {thueMorseWord} rfl
    refine ⟨shift v₀ thueMorseWord, thueMorseSubshift.mapsTo v₀ hroot,
      prefixWord_eq_iff.mpr ⟨rfl, fun i hi ↦ ?_⟩⟩
    rw [length_prefixWord] at hi
    have hm := hmatch i hi
    rw [getElem_prefixWord, hseq_eq] at hm
    rw [getElem_prefixWord, shift_apply]
    exact (toFin3_injective hm).symm
  exact no_periodicSeq_in_thueMorseSubshift ub hub_len hb_in

/-- For irrational `α`, no periodic sequence in `morseCoverSubshift` admits a periodic point
for `morseCircleIFS α`. -/
theorem no_periodicAlong_periodicSeq {α : ℝ} (hα : Irrational α) (u : List (Fin 3))
    (hu : 0 < u.length) (hmem : periodicSeq u hu ∈ morseCoverSubshift)
    (s : AddCircle (1 : ℝ)) (p : ℕ) :
    ¬ IsPeriodicAlong (morseCircleMaps α) (periodicSeq u hu) p s := by
  rintro ⟨hp, hper⟩
  have h2_mem : (2 : Fin 3) ∈ u := two_mem_of_periodicSeq_mem_morseCoverSubshift hu hmem
  have hcount_pos : 1 ≤ u.count 2 := List.count_pos_iff.mpr h2_mem
  have hweight_mul : ∀ m : ℕ,
      morseWordWeight (prefixWord (periodicSeq u hu) (m * u.length)) =
        (m : ℤ) * morseWordWeight u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, prefixWord_add, shift_mul_periodicSeq, prefixWord_periodicSeq,
        morseWordWeight_append, ih, Nat.cast_add, Nat.cast_one]
      ring
  have hcount_mul : ∀ m : ℕ,
      (prefixWord (periodicSeq u hu) (m * u.length)).count 2 = m * u.count 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, prefixWord_add, shift_mul_periodicSeq, prefixWord_periodicSeq,
        List.count_append, ih, Nat.succ_mul]
  let l : ℕ := 2 * u.length
  have hl_pos : 0 < l := by omega
  have hmul_eq : l * p = (2 * p) * u.length := by
    dsimp [l]
    ring
  let w : List (Fin 3) := prefixWord (periodicSeq u hu) ((2 * p) * u.length)
  have hw_adm : w ∈ prefixLanguage (morseCoverSubshift : Set (ℕ → Fin 3)) :=
    prefixWord_mem_prefixLanguage hmem ((2 * p) * u.length)
  obtain ⟨vs, hwalk⟩ := mem_prefixLanguage_morseCoverSubshift_iff.mp hw_adm
  have hpot := morseWordWeight_walk_ge hwalk
  have hpot0 := morseVertexPotential_bounds (vs[0]'(by have := hwalk.1; omega))
  have hpotL := morseVertexPotential_bounds (vs[w.length]'(by have := hwalk.1; omega))
  have hw_cnt : 2 ≤ w.count 2 := by
    rw [hcount_mul]
    nlinarith
  have hw_weight_pos : 0 < morseWordWeight w := by
    have hcnt_z : (2 : ℤ) ≤ ((w.count 2 : ℕ) : ℤ) := by exact_mod_cast hw_cnt
    linarith [hpot, hpot0.1, hpot0.2, hpotL.1, hpotL.2]
  have hper_l := hper l hl_pos
  rw [hmul_eq, ndsBlock_eq_wordMap_prefixWord, wordMap_morseCircleMaps] at hper_l
  have hzero : (morseWordWeight w : ℤ) • (α : AddCircle (1 : ℝ)) = 0 := by
    have hsub := congrArg (· - s) hper_l
    simpa [w] using hsub
  rw [← AddCircle.coe_zsmul, AddCircle.coe_eq_zero_iff] at hzero
  obtain ⟨n, hn⟩ := hzero
  rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hn
  have hw_ne : (morseWordWeight w : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hw_weight_pos)
  have hrat : α = (n : ℤ) / (morseWordWeight w : ℤ) := by
    rw [eq_div_iff hw_ne, mul_comm]
    exact hn.symm
  exact hα.ne_rational n (morseWordWeight w) hrat

private theorem count_two_prefixWord_eq_natCount (σ : ℕ → Fin 3) (N : ℕ) :
    (prefixWord σ N).count 2 = Nat.count (fun i ↦ σ i = 2) N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [prefixWord_succ, List.count_append, ih, Nat.count_succ]
    by_cases h : σ N = 2 <;> simp [h]

private theorem isMorseFiniteWalk_take {vs : List ℕ} {u : List (Fin 3)}
    (hw : IsMorseFiniteWalk vs u) {m : ℕ} (hm : m ≤ u.length) :
    IsMorseFiniteWalk (vs.take (m + 1)) (u.take m) := by
  have hlen := hw.1
  refine ⟨by simp [hlen, hm], fun i hi ↦ ?_⟩
  simp only [List.length_take, Nat.min_eq_left hm] at hi
  simp only [List.getElem_take]
  exact hw.2 i (lt_of_lt_of_le hi hm)

private theorem take_prefixWord {A : Type*} (σ : ℕ → A) {m n : ℕ} (hmn : m ≤ n) :
    (prefixWord σ n).take m = prefixWord σ m := by
  refine List.ext_getElem (by simp [hmn]) fun i _ _ ↦ ?_
  simp [getElem_prefixWord]

private theorem walk_vertex_succ_eq_zero_of_eq_two {vs : List ℕ} {σ : ℕ → Fin 3} {N j : ℕ}
    (hw : IsMorseFiniteWalk vs (prefixWord σ N)) (hj : j < N) (h2 : σ j = 2) :
    vs[j + 1]'(by have := hw.1; rw [length_prefixWord] at *; omega) = 0 := by
  have hs := hw.2 j (by rw [length_prefixWord]; exact hj)
  rw [getElem_prefixWord] at hs
  exact (morseGraphStep_eq_two_iff hs).mp h2

/-- For irrational `α`, along any sequence `σ ∈ morseCoverSubshift` visiting `2` infinitely often,
every point `s : AddCircle (1 : ℝ)` has a dense trajectory. -/
theorem dense_range_trajectory_morseCircleMaps_of_frequently_two
    {α : ℝ} (hα : Irrational α) {σ : ℕ → Fin 3} (hσ : σ ∈ morseCoverSubshift)
    (h2 : {i : ℕ | σ i = 2}.Infinite) (s : AddCircle (1 : ℝ)) :
    DenseRange (fun n : ℕ ↦ ndsBlock (morseCircleMaps α) σ n s) := by
  let P : ℕ → Prop := fun i ↦ σ i = 2
  have hP : (Set.ofPred P).Infinite := h2
  let n : ℕ → ℕ := fun k ↦ Nat.nth P k + 1
  have hweight : ∀ k : ℕ,
      morseWordWeight (prefixWord σ (n k)) =
        morseWordWeight (prefixWord σ (n 0)) + 2 * (k : ℤ) := by
    intro k
    have hn_le : n 0 ≤ n k :=
      Nat.add_le_add_right ((Nat.nth_strictMono hP).monotone (Nat.zero_le k)) 1
    obtain ⟨vs, hw⟩ :=
      mem_prefixLanguage_morseCoverSubshift_iff.mp (prefixWord_mem_prefixLanguage hσ (n k))
    have hlen := hw.1
    rw [length_prefixWord] at hlen
    have hv0_eq : vs[n 0]'(by omega) = 0 :=
      walk_vertex_succ_eq_zero_of_eq_two hw (by dsimp [n] at hn_le ⊢; omega)
        (Nat.nth_mem_of_infinite hP 0)
    have hvk_eq : vs[n k]'(by omega) = 0 :=
      walk_vertex_succ_eq_zero_of_eq_two hw (by dsimp [n]; omega) (Nat.nth_mem_of_infinite hP k)
    have hw0_raw :=
      isMorseFiniteWalk_take hw (m := n 0) (by rw [length_prefixWord]; exact hn_le)
    rw [take_prefixWord σ hn_le] at hw0_raw
    have hpot0 := morseWordWeight_walk_ge hw0_raw
    have hpotk := morseWordWeight_walk_ge hw
    have hv_take0 : (vs.take (n 0 + 1))[0]'(by simp [hlen]) = vs[0]'(by omega) := by simp
    have hv_take_end : (vs.take (n 0 + 1))[(prefixWord σ (n 0)).length]'(by
        have := hw0_raw.1; omega) = 0 := by
      simpa only [length_prefixWord, List.getElem_take] using hv0_eq
    have hv_end : vs[(prefixWord σ (n k)).length]'(by rw [length_prefixWord]; omega) = 0 := by
      simpa only [length_prefixWord] using hvk_eq
    rw [hv_take0, hv_take_end, count_two_prefixWord_eq_natCount] at hpot0
    rw [hv_end, count_two_prefixWord_eq_natCount] at hpotk
    have hc0 : Nat.count P (n 0) = 1 := Nat.count_nth_succ_of_infinite hP 0
    have hck : Nat.count P (n k) = k + 1 := Nat.count_nth_succ_of_infinite hP k
    change morseVertexPotential (vs[0]'(by omega)) + morseWordWeight (prefixWord σ (n 0)) =
      morseVertexPotential 0 + 2 * ((Nat.count P (n 0) : ℕ) : ℤ) at hpot0
    change morseVertexPotential (vs[0]'(by omega)) + morseWordWeight (prefixWord σ (n k)) =
      morseVertexPotential 0 + 2 * ((Nat.count P (n k) : ℕ) : ℤ) at hpotk
    rw [hc0] at hpot0
    rw [hck] at hpotk
    push_cast at hpot0 hpotk
    linarith
  let x₀ : AddCircle (1 : ℝ) :=
    s + (morseWordWeight (prefixWord σ (n 0)) : ℤ) • (α : AddCircle (1 : ℝ))
  let β : AddCircle (1 : ℝ) := ((2 * α : ℝ) : AddCircle (1 : ℝ))
  have hβ_two : β = (2 : ℤ) • (α : AddCircle (1 : ℝ)) := by
    dsimp [β]
    rw [← AddCircle.coe_zsmul, two_zsmul, two_mul]
  have hsub_eq : ∀ k : ℕ, ndsBlock (morseCircleMaps α) σ (n k) s = x₀ + k • β := by
    intro k
    rw [ndsBlock_eq_wordMap_prefixWord, wordMap_morseCircleMaps, hweight k, add_zsmul,
      ← add_assoc, mul_comm (2 : ℤ) (k : ℤ), mul_smul, ← hβ_two, natCast_zsmul]
  have hirr2 : Irrational ((2 * α) / 1) := by
    rintro ⟨q, hq⟩
    exact hα ⟨q / 2, by push_cast at hq ⊢; linarith⟩
  have hβ_ord : addOrderOf β = 0 :=
    AddCircle.denseRange_zsmul_iff.mp (AddCircle.denseRange_zsmul_coe_iff.mpr hirr2)
  refine ((AddCircle.denseRange_add_nsmul_iff_addOrderOf_eq_zero.mpr hβ_ord) x₀).mono ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨n k, hsub_eq k⟩

/-- For irrational `α`, along any periodic sequence in `morseCoverSubshift`, every point
`s : AddCircle (1 : ℝ)` has a dense trajectory. -/
theorem dense_range_trajectory_morseCircleMaps_of_periodicSeq
    {α : ℝ} (hα : Irrational α) {u : List (Fin 3)} (hu : 0 < u.length)
    (hmem : periodicSeq u hu ∈ morseCoverSubshift) (s : AddCircle (1 : ℝ)) :
    DenseRange (fun n : ℕ ↦ ndsBlock (morseCircleMaps α) (periodicSeq u hu) n s) := by
  obtain ⟨r, hr, hru⟩ :=
    List.mem_iff_getElem.mp (two_mem_of_periodicSeq_mem_morseCoverSubshift hu hmem)
  refine dense_range_trajectory_morseCircleMaps_of_frequently_two hα hmem ?_ s
  let f : ℕ → ℕ := fun k ↦ k * u.length + r
  have hf_inj : Injective f := fun k₁ k₂ heq ↦ by
    dsimp [f] at heq
    exact Nat.mul_right_cancel hu (by omega)
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  simp only [mem_ofPred_eq, periodicSeq_apply, f, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  exact hru

/-- **Example 4.8 (`\label{ex Morse}`)**: for any irrational $\alpha$, `morseCircleIFS α` is a
surjective generalized IFS over the irreducible, synchronized, non-sofic subshift
`morseCoverSubshift` whose points are all periodic of period `2` along `thueMorseEmbedded`, yet
none of its periodic sequences admits a periodic point. -/
theorem example_morse_counterexample {α : ℝ} (hα : Irrational α) :
    (morseCircleIFS α).IsSurjective ∧
      IsSynchronizedSubshift (morseCircleIFS α).subshift ∧
      ¬ (morseCircleIFS α).subshift.IsSofic ∧
      (∀ s : AddCircle (1 : ℝ), IsPeriodicAlong (morseCircleIFS α).maps thueMorseEmbedded 2 s) ∧
      (∀ (u : List (Fin 3)) (hu : 0 < u.length),
        periodicSeq u hu ∈ (morseCircleIFS α).subshift →
        ∀ (s : AddCircle (1 : ℝ)) (p : ℕ),
          ¬ IsPeriodicAlong (morseCircleIFS α).maps (periodicSeq u hu) p s) :=
  ⟨morseCircleIFS_isSurjective α, isSynchronizedSubshift_morseCoverSubshift,
    not_isSofic_morseCoverSubshift, forall_isPeriodicAlong_thueMorse α,
    no_periodicAlong_periodicSeq hα⟩

end MorseCircleIFS

end Papers.arxiv_2206_10511
