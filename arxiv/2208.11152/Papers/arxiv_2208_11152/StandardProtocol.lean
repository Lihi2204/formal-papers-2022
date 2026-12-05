module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, "Strong XOR Lemma for
   Communication with Bounded Rounds", arXiv:2208.11152, https://arxiv.org/abs/2208.11152.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11152.DetProtocol
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Standard Bounded-Round Communication Protocols

This module formalizes randomized (standard) $r$-round communication protocols with prefix-free
messages (`notations.tex:73-91`, `intro.tex:40-65`, `proof_disc.tex:29`):

* `StandardProtocol X Y r μ`: $r$-round standard protocols for input distribution `μ`
  (`def_standard`), per-round cost `HasRoundCost`, and success probability `sucProb`.
* `StandardProtocol.ofDet` and `StandardProtocol.exists_det_of_standardProtocol` (backward
  coin-fixing).
* `maxSuccessProb` ($\mathrm{suc}_\mu(f; C_A, C_B, r)$) and `commComplexity`
  ($\mathbf{R}^{(r)}_p(f)$).
* `half_add_discrepancy_div_two_le_maxSuccessProb`: Remark 3.12 of Viola–Wigderson (2008) used
  in Appendix A (`proof_disc.tex:29`).
-/

public section

namespace Papers.arxiv_2208_11152

open Finset Cslib.Probability InformationTheory
open scoped BigOperators ENNReal

/-! ### Randomized standard $r$-round protocols (`def_standard`) -/

/-- Standard $r$-round communication protocol for input distribution `μ`
(`notations.tex:73-81`): a finite-support joint distribution over `(X, Y, M_0, M_1, ..., M_r)`
where `(X, Y) ~ μ`, `M_0` is independent of `(X, Y)`, odd messages `M_i` are independent of `Y`
conditioned on `(X, M_{<i})`, even messages `M_i` are independent of `X` conditioned on
`(Y, M_{<i})`, each round's message is drawn from a prefix-free set of bitstrings depending only
on `M_{<i}`, and the output is a function of the transcript. -/
structure StandardProtocol (X Y : Type*) [Fintype X] [Fintype Y] (r : ℕ) (μ : PMF (X × Y)) where
  /-- Finite support of the public random string `M_0`. -/
  pubSupport : Finset ℕ
  /-- Finite set of possible binary strings in each round `1, ..., r`. -/
  msgSupport : Fin r → Finset (List Bool)
  /-- Joint distribution over `(X, Y, M_0, M_1, ..., M_r)`. -/
  dist : PMF (X × Y × {n : ℕ // n ∈ pubSupport} ×
    (∀ i : Fin r, {w : List Bool // w ∈ msgSupport i}))
  /-- Input marginal matches `μ`. -/
  input_marginal : dist.map (fun p => (p.1, p.2.1)) = μ
  /-- Prefix-free allowed message alphabet at round `i` given `M_{<i}`. -/
  alphabet : ∀ i : Fin r,
    {n : ℕ // n ∈ pubSupport} → (Fin i.val → List Bool) → Set (List Bool)
  /-- Each round's message alphabet is prefix-free. -/
  alphabet_isPrefixFree : ∀ i m₀ h, IsPrefixFree (alphabet i m₀ h)
  /-- Supported transcripts use messages from the prefix-free round alphabets. -/
  mem_alphabet : ∀ p ∈ dist.support, ∀ i : Fin r,
    (p.2.2.2 i).1 ∈ alphabet i p.2.2.1 (fun j => (p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).1)
  /-- Product factorization encoding independence of `M_0` from `(X, Y)`, odd `M_i` from `Y`
  given `(X, M_{<i})`, and even `M_i` from `X` given `(Y, M_{<i})`. -/
  factorize : ∀ (x : X) (y : Y) (m₀ : {n : ℕ // n ∈ pubSupport})
      (m : ∀ i : Fin r, {w : List Bool // w ∈ msgSupport i}),
    (dist (x, y, m₀, m)).toReal =
      (μ (x, y)).toReal * probEq dist (fun p => p.2.2.1) m₀ *
        ∏ i : Fin r,
          if i.val % 2 = 0 then
            condProbEq dist (fun p => p.2.2.2 i)
              (fun p => (p.1, p.2.2.1, fun j : Fin i.val =>
                p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
              (m i) (x, m₀, fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
          else
            condProbEq dist (fun p => p.2.2.2 i)
              (fun p => (p.2.1, p.2.2.1, fun j : Fin i.val =>
                p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
              (m i) (y, m₀, fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
  /-- Output bit determined by the transcript. -/
  output : {n : ℕ // n ∈ pubSupport} →
    (∀ i : Fin r, {w : List Bool // w ∈ msgSupport i}) → Bool

namespace StandardProtocol

variable {X Y : Type*} [Fintype X] [Fintype Y] {r : ℕ} {μ : PMF (X × Y)}

/-- Per-round communication budget of a standard protocol: Alice sends at most `C_A` bits in
every odd 1-based round and Bob sends at most `C_B` bits in every even 1-based round. -/
@[expose] def HasRoundCost (π : StandardProtocol X Y r μ) (C_A C_B : ℝ) : Prop :=
  (∀ p ∈ π.dist.support, ∀ i : Fin r, i.val % 2 = 0 → ((p.2.2.2 i).1.length : ℝ) ≤ C_A) ∧
  (∀ p ∈ π.dist.support, ∀ i : Fin r, i.val % 2 = 1 → ((p.2.2.2 i).1.length : ℝ) ≤ C_B)

/-- Success probability of a standard protocol computing `f` under `μ`. -/
@[expose] noncomputable def sucProb (π : StandardProtocol X Y r μ) (f : X → Y → Bool) : ℝ :=
  evProb π.dist {p | π.output p.2.2.1 p.2.2.2 = f p.1 p.2.1}

/-- Embed a deterministic $r$-round protocol as a standard protocol for `μ`. -/
@[expose] noncomputable def ofDet (p : DetRoundProtocol X Y r) (μ : PMF (X × Y)) :
    StandardProtocol X Y r μ where
  pubSupport := {0}
  msgSupport i := p.reachableMsg i
  dist := μ.map fun q =>
    (q.1, q.2, ⟨0, Finset.mem_singleton_self 0⟩, fun i =>
      ⟨p.transcript q.1 q.2 i, p.transcript_mem_reachableMsg q.1 q.2 i⟩)
  input_marginal := by
    rw [PMF.map_comp]
    change PMF.map id μ = μ
    exact PMF.map_id μ
  alphabet i _ h := p.alphabet i h
  alphabet_isPrefixFree i _ h := p.alphabet_isPrefixFree i h
  mem_alphabet q hq i := by
    obtain ⟨⟨x, y⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    exact p.transcript_mem_alphabet x y i
  factorize x y m₀ m := by
    classical
    let toTup : X × Y → X × Y × {n : ℕ // n ∈ ({0} : Finset ℕ)} ×
        (∀ i : Fin r, {w : List Bool // w ∈ p.reachableMsg i}) := fun q =>
      (q.1, q.2, ⟨0, Finset.mem_singleton_self 0⟩, fun i =>
        ⟨p.transcript q.1 q.2 i, p.transcript_mem_reachableMsg q.1 q.2 i⟩)
    have hm0 : m₀ = ⟨0, Finset.mem_singleton_self 0⟩ := Subtype.ext (Finset.mem_singleton.mp m₀.2)
    subst hm0
    have hpub : probEq (μ.map toTup) (fun q => q.2.2.1) ⟨0, Finset.mem_singleton_self 0⟩ = 1 := by
      rw [probEq_map, probEq_eq_evProb]
      have : ∀ q : X × Y, (toTup q).2.2.1 = ⟨0, Finset.mem_singleton_self 0⟩ := fun _ => rfl
      simpa [this] using evProb_univ μ
    have hmap : ((μ.map toTup) (x, y, ⟨0, Finset.mem_singleton_self 0⟩, m)).toReal =
        if (∀ i : Fin r, (m i).1 = p.transcript x y i) then (μ (x, y)).toReal else 0 := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (x, y)]
      · by_cases hm : ∀ i : Fin r, (m i).1 = p.transcript x y i
        · have heq : (x, y, ⟨0, Finset.mem_singleton_self 0⟩, m) = toTup (x, y) := by
            refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
            funext i; exact Subtype.ext (hm i)
          simp [hm, heq]
        · have hne : (x, y, ⟨0, Finset.mem_singleton_self 0⟩, m) ≠ toTup (x, y) := fun heq =>
            hm fun i => congrArg Subtype.val (congrFun (congrArg (fun z => z.2.2.2) heq) i)
          simp [hm, hne]
      · intro q _ hq
        have : (x, y, ⟨0, Finset.mem_singleton_self 0⟩, m) ≠ toTup q := fun heq =>
          hq (Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun z => z.2.1) heq).symm)
        simp [this]
      · simp
    rw [hpub, mul_one, hmap]
    by_cases hμ0 : (μ (x, y)).toReal = 0
    · simp [hμ0]
    have hμpos : 0 < (μ (x, y)).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
    by_cases hm : ∀ i : Fin r, (m i).1 = p.transcript x y i
    · rw [ite_eq_left hm]
      suffices hprod : ∀ i : Fin r,
          (if i.val % 2 = 0 then
            condProbEq (μ.map toTup) (fun q => q.2.2.2 i)
              (fun q => (q.1, q.2.2.1, fun j : Fin i.val =>
                q.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
              (m i) (x, ⟨0, Finset.mem_singleton_self 0⟩,
                fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
          else
            condProbEq (μ.map toTup) (fun q => q.2.2.2 i)
              (fun q => (q.2.1, q.2.2.1, fun j : Fin i.val =>
                q.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
              (m i) (y, ⟨0, Finset.mem_singleton_self 0⟩,
                fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) = 1 by
        rw [Finset.prod_eq_one fun i _ => hprod i, mul_one]
      intro i
      by_cases hodd : i.val % 2 = 0
      · rw [ite_eq_left hodd, condProbEq_eq_div, probEq_map, probEq_map]
        have hEqSet : {q : X × Y | ((toTup q).2.2.2 i, ((toTup q).1, (toTup q).2.2.1,
            fun j : Fin i.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) =
            (m i, (x, ⟨0, Finset.mem_singleton_self 0⟩,
              fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))} =
            {q : X × Y | ((toTup q).1, (toTup q).2.2.1,
              fun j : Fin i.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
              (x, ⟨0, Finset.mem_singleton_self 0⟩,
                fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)} := by
          ext ⟨x', y'⟩
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_iff_right_iff_imp]
          rintro ⟨rfl, -, hhist⟩
          apply Subtype.ext
          change p.transcript x' y' i = (m i).1
          rw [hm i, DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
            ite_eq_left hodd, ite_eq_left hodd]
          congr 1; funext j
          exact (congrArg Subtype.val (congrFun hhist j)).trans
            (hm ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
        have hpos : 0 < probEq μ (fun q : X × Y => ((toTup q).1, (toTup q).2.2.1,
            fun j : Fin i.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
            (x, ⟨0, Finset.mem_singleton_self 0⟩,
              fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
          refine lt_of_lt_of_le hμpos ?_
          rw [probEq_eq_evProb, ← evProb_singleton μ (x, y)]
          refine evProb_mono μ ?_
          rintro _ rfl
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext j; exact Subtype.ext (hm ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).symm
        rw [probEq_eq_evProb, probEq_eq_evProb]
        simp only [Function.comp_apply]
        rw [hEqSet, ← probEq_eq_evProb]
        exact div_self hpos.ne'
      · rw [ite_eq_right hodd, condProbEq_eq_div, probEq_map, probEq_map]
        have hEqSet : {q : X × Y | ((toTup q).2.2.2 i, ((toTup q).2.1, (toTup q).2.2.1,
            fun j : Fin i.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) =
            (m i, (y, ⟨0, Finset.mem_singleton_self 0⟩,
              fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))} =
            {q : X × Y | ((toTup q).2.1, (toTup q).2.2.1,
              fun j : Fin i.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
              (y, ⟨0, Finset.mem_singleton_self 0⟩,
                fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)} := by
          ext ⟨x', y'⟩
          simp only [Set.mem_ofPred_eq, Prod.mk.injEq, and_iff_right_iff_imp]
          rintro ⟨rfl, -, hhist⟩
          apply Subtype.ext
          change p.transcript x' y' i = (m i).1
          rw [hm i, DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
            ite_eq_right hodd, ite_eq_right hodd]
          congr 1; funext j
          exact (congrArg Subtype.val (congrFun hhist j)).trans
            (hm ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)
        have hpos : 0 < probEq μ (fun q : X × Y => ((toTup q).2.1, (toTup q).2.2.1,
            fun j : Fin i.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))
            (y, ⟨0, Finset.mem_singleton_self 0⟩,
              fun j : Fin i.val => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
          refine lt_of_lt_of_le hμpos ?_
          rw [probEq_eq_evProb, ← evProb_singleton μ (x, y)]
          refine evProb_mono μ ?_
          rintro _ rfl
          refine Prod.ext rfl (Prod.ext rfl ?_)
          funext j; exact Subtype.ext (hm ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩).symm
        rw [probEq_eq_evProb, probEq_eq_evProb]
        simp only [Function.comp_apply]
        rw [hEqSet, ← probEq_eq_evProb]
        exact div_self hpos.ne'
    · rw [ite_eq_right hm]
      push Not at hm
      have hex : ∃ n : ℕ, ∃ hn : n < r, (m ⟨n, hn⟩).1 ≠ p.transcript x y ⟨n, hn⟩ := by
        obtain ⟨i, hi⟩ := hm; exact ⟨i.val, i.isLt, hi⟩
      let n₀ := Nat.find hex
      obtain ⟨hn₀, hne₀⟩ := Nat.find_spec hex
      let i₀ : Fin r := ⟨n₀, hn₀⟩
      have hmin : ∀ j : Fin n₀, (m ⟨j.val, Nat.lt_trans j.isLt hn₀⟩).1 =
          p.transcript x y ⟨j.val, Nat.lt_trans j.isLt hn₀⟩ := by
        intro j
        by_contra h
        exact Nat.find_min hex j.isLt ⟨Nat.lt_trans j.isLt hn₀, h⟩
      suffices hzero :
          (if i₀.val % 2 = 0 then
            condProbEq (μ.map toTup) (fun q => q.2.2.2 i₀)
              (fun q => (q.1, q.2.2.1, fun j : Fin i₀.val =>
                q.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩))
              (m i₀) (x, ⟨0, Finset.mem_singleton_self 0⟩,
                fun j : Fin i₀.val => m ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩)
          else
            condProbEq (μ.map toTup) (fun q => q.2.2.2 i₀)
              (fun q => (q.2.1, q.2.2.1, fun j : Fin i₀.val =>
                q.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩))
              (m i₀) (y, ⟨0, Finset.mem_singleton_self 0⟩,
                fun j : Fin i₀.val => m ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩)) = 0 by
        rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero, mul_zero]
      by_cases hodd : i₀.val % 2 = 0
      · rw [ite_eq_left hodd, condProbEq_eq_div, probEq_map, probEq_eq_evProb]
        have hempty : {q : X × Y | ((toTup q).2.2.2 i₀, ((toTup q).1, (toTup q).2.2.1,
            fun j : Fin i₀.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩)) =
            (m i₀, (x, ⟨0, Finset.mem_singleton_self 0⟩,
              fun j : Fin i₀.val => m ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩))} = ∅ := by
          ext ⟨x', y'⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq]
          rintro ⟨hmi, rfl, -, hhist⟩
          apply hne₀
          have h1 : p.transcript x' y' i₀ = (m i₀).1 := congrArg Subtype.val hmi
          rw [← h1, DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
            ite_eq_left hodd, ite_eq_left hodd]
          congr 1; funext j
          exact (congrArg Subtype.val (congrFun hhist j)).trans (hmin j)
        simp only [Function.comp_apply]
        rw [hempty, evProb_empty, zero_div]
      · rw [ite_eq_right hodd, condProbEq_eq_div, probEq_map, probEq_eq_evProb]
        have hempty : {q : X × Y | ((toTup q).2.2.2 i₀, ((toTup q).2.1, (toTup q).2.2.1,
            fun j : Fin i₀.val => (toTup q).2.2.2 ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩)) =
            (m i₀, (y, ⟨0, Finset.mem_singleton_self 0⟩,
              fun j : Fin i₀.val => m ⟨j.val, Nat.lt_trans j.isLt i₀.isLt⟩))} = ∅ := by
          ext ⟨x', y'⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Prod.mk.injEq]
          rintro ⟨hmi, rfl, -, hhist⟩
          apply hne₀
          have h1 : p.transcript x' y' i₀ = (m i₀).1 := congrArg Subtype.val hmi
          rw [← h1, DetRoundProtocol.transcript_apply, DetRoundProtocol.transcript_apply,
            ite_eq_right hodd, ite_eq_right hodd]
          congr 1; funext j
          exact (congrArg Subtype.val (congrFun hhist j)).trans (hmin j)
        simp only [Function.comp_apply]
        rw [hempty, evProb_empty, zero_div]
  output _ m := p.output fun i => (m i).1

/-- Embedding a deterministic protocol preserves its success probability. -/
theorem sucProb_ofDet (p : DetRoundProtocol X Y r) (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (ofDet p μ).sucProb f = p.sucProb μ f := by
  unfold sucProb ofDet
  rw [DetRoundProtocol.sucProb_eq_evProb, evProb_map]
  rfl

/-- Embedding a deterministic protocol preserves its per-round cost bounds. -/
theorem hasRoundCost_ofDet {p : DetRoundProtocol X Y r} {C_A C_B : ℝ}
    (h : p.HasRoundCost C_A C_B) : (ofDet p μ).HasRoundCost C_A C_B := by
  constructor
  · intro q hq i hi
    obtain ⟨⟨x, y⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    change ((p.transcript x y i).length : ℝ) ≤ C_A
    rw [DetRoundProtocol.transcript_apply, ite_eq_left hi]
    exact h.1 i hi _ x
  · intro q hq i hi
    obtain ⟨⟨x, y⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hq
    change ((p.transcript x y i).length : ℝ) ≤ C_B
    rw [DetRoundProtocol.transcript_apply, ite_eq_right (by omega)]
    exact h.2 i hi _ y

/-- Auxiliary notation for the supported message type at round `i`. -/
private abbrev SuppMsg (π : StandardProtocol X Y r μ) (i : Fin r) : Type :=
  {w : List Bool // w ∈ π.msgSupport i}

/-- Auxiliary notation for the supported transcript history before round `i`. -/
private abbrev SuppHist (π : StandardProtocol X Y r μ) (i : Fin r) : Type :=
  ∀ j : Fin i.val, SuppMsg π ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩

/-- Auxiliary notation for a full supported transcript of `π`. -/
private abbrev SuppFull (π : StandardProtocol X Y r μ) : Type :=
  ∀ i : Fin r, SuppMsg π i

/-- Conditional probability of round `i` in `π` given `(x, y, m₀)` and prior messages. -/
private noncomputable def roundProb (π : StandardProtocol X Y r μ) (i : Fin r)
    (x : X) (y : Y) (m₀ : {n : ℕ // n ∈ π.pubSupport})
    (h : SuppHist π i) (w : SuppMsg π i) : ℝ :=
  if i.val % 2 = 0 then
    condProbEq π.dist (fun p => p.2.2.2 i)
      (fun p => (p.1, p.2.2.1, fun j : Fin i.val =>
        p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) w (x, m₀, h)
  else
    condProbEq π.dist (fun p => p.2.2.2 i)
      (fun p => (p.2.1, p.2.2.1, fun j : Fin i.val =>
        p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) w (y, m₀, h)

/-- One-step averaging bound: replacing a randomized choice `w ~ q(·)` with a deterministic
maximizer over its positive support cannot decrease a nonnegative expected score. -/
private lemma sum_mul_score_le_max {W : Type*} [Fintype W] (q score : W → ℝ)
    (hq_nn : ∀ w, 0 ≤ q w) (hq_sum : ∑ w, q w ≤ 1) (hscore_nn : ∀ w, 0 ≤ score w)
    (choice : Option W) [DecidablePred (fun w : W => choice = some w)]
    (hchoice : ∀ w, 0 < q w → ∃ wStar, choice = some wStar ∧ score w ≤ score wStar) :
    ∑ w, q w * score w ≤ ∑ w, (if choice = some w then (1 : ℝ) else 0) * score w := by
  rcases Option.eq_none_or_eq_some choice with hch | ⟨wStar, hch⟩
  · have hlhs : ∑ w, q w * score w = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      have h0 : q w = 0 := le_antisymm (not_lt.mp fun hp => by
        obtain ⟨wStar, hsome, -⟩ := hchoice w hp
        rw [hch] at hsome; cases hsome) (hq_nn w)
      simp [h0]
    simp [hlhs, hch]
  · have hrhs : ∑ w, (if choice = some w then (1 : ℝ) else 0) * score w = score wStar := by
      rw [Finset.sum_eq_single wStar]
      · simp [hch]
      · intro w _ hw; simp [hch, Ne.symm hw]
      · simp
    rw [hrhs]
    calc
      ∑ w, q w * score w
        ≤ ∑ w, q w * score wStar := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hw : 0 < q w
          · obtain ⟨w', hw', hle⟩ := hchoice w hw
            rw [hch] at hw'
            have heq : wStar = w' := Option.some.inj hw'
            exact mul_le_mul_of_nonneg_left (heq ▸ hle) hw.le
          · have h0 : q w = 0 := le_antisymm (not_lt.mp hw) (hq_nn w)
            simp [h0]
      _ = (∑ w, q w) * score wStar := by rw [Finset.sum_mul]
      _ ≤ 1 * score wStar := mul_le_mul_of_nonneg_right hq_sum (hscore_nn wStar)
      _ = score wStar := one_mul _

/-- Backward coin-fixing (`setup.tex:152`): for every standard protocol `π` with per-round cost
bounds `C_A, C_B ≥ 0`, there exists a deterministic $r$-round protocol `p` with the same per-round
cost bounds and success probability at least `π.sucProb f`. -/
theorem exists_det_of_standardProtocol (π : StandardProtocol X Y r μ) (f : X → Y → Bool)
    {C_A C_B : ℝ} (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) (hcost : π.HasRoundCost C_A C_B) :
    ∃ p : DetRoundProtocol X Y r, p.HasRoundCost C_A C_B ∧ π.sucProb f ≤ p.sucProb μ f := by
  classical
  -- Step 1: fix an optimal public random string `m₀`.
  let condSuc (m₀ : {n : ℕ // n ∈ π.pubSupport}) : ℝ :=
    ∑ x : X, ∑ y : Y, ∑ m : SuppFull π,
      (μ (x, y)).toReal *
        (∏ i : Fin r, roundProb π i x y m₀ (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (m i)) *
        if π.output m₀ m = f x y then 1 else 0
  have havg_m0 : π.sucProb f = ∑ m₀, probEq π.dist (fun p => p.2.2.1) m₀ * condSuc m₀ := by
    unfold sucProb
    rw [evProb_eq_sum]
    simp_rw [Fintype.sum_prod_type, Set.mem_ofPred_eq]
    have hswap : ∀ x : X,
        (∑ y : Y, ∑ m₀ : {n : ℕ // n ∈ π.pubSupport}, ∑ m : SuppFull π,
            if π.output m₀ m = f x y then (π.dist (x, y, m₀, m)).toReal else 0) =
        ∑ m₀ : {n : ℕ // n ∈ π.pubSupport}, ∑ y : Y, ∑ m : SuppFull π,
            if π.output m₀ m = f x y then (π.dist (x, y, m₀, m)).toReal else 0 :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₀ _ => ?_
    dsimp only [condSuc]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [π.factorize x y m₀ m]
    dsimp only [roundProb]
    split_ifs <;> ring
  have hne_pub : (Finset.univ.filter fun m₀ : {n : ℕ // n ∈ π.pubSupport} =>
      0 < probEq π.dist (fun p => p.2.2.1) m₀).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : ∑ m₀ : {n : ℕ // n ∈ π.pubSupport}, probEq π.dist (fun p => p.2.2.1) m₀ = 0 := by
      refine Finset.sum_eq_zero fun m₀ _ => ?_
      have hnot : ¬ (0 < probEq π.dist (fun p => p.2.2.1) m₀) := fun hp => by
        have : m₀ ∈ Finset.univ.filter fun m₀ => 0 < probEq π.dist (fun p => p.2.2.1) m₀ :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        rw [hempty] at this; exact Finset.notMem_empty _ this
      exact le_antisymm (not_lt.mp hnot) (probEq_nonneg ..)
    linarith [sum_probEq π.dist (fun p => p.2.2.1)]
  obtain ⟨m₀, -, hm₀_max⟩ := Finset.exists_max_image _ condSuc hne_pub
  have hsuc_le_m0 : π.sucProb f ≤ condSuc m₀ := by
    rw [havg_m0]
    calc
      ∑ m₀', probEq π.dist (fun p => p.2.2.1) m₀' * condSuc m₀'
        ≤ ∑ m₀', probEq π.dist (fun p => p.2.2.1) m₀' * condSuc m₀ := by
          refine Finset.sum_le_sum fun m₀' _ => ?_
          by_cases hp : 0 < probEq π.dist (fun p => p.2.2.1) m₀'
          · exact mul_le_mul_of_nonneg_left
              (hm₀_max m₀' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)) hp.le
          · have h0 : probEq π.dist (fun p => p.2.2.1) m₀' = 0 :=
              le_antisymm (not_lt.mp hp) (probEq_nonneg ..)
            simp [h0]
      _ = condSuc m₀ := by rw [← Finset.sum_mul, sum_probEq, one_mul]
  -- Step 2: backward induction fixing rounds `r - 1, ..., 0`.
  let AliceMap := ∀ i : Fin r, X → SuppHist π i → Option (SuppMsg π i)
  let BobMap := ∀ i : Fin r, Y → SuppHist π i → Option (SuppMsg π i)
  let detStep (i : Fin r) (aF : AliceMap) (bF : BobMap) (x : X) (y : Y)
      (h : SuppHist π i) : Option (SuppMsg π i) :=
    if i.val % 2 = 0 then aF i x h else bF i y h
  let weight (k : ℕ) (aF : AliceMap) (bF : BobMap) (x : X) (y : Y) (m : SuppFull π) : ℝ :=
    ∏ i : Fin r,
      if i.val < k then
        roundProb π i x y m₀ (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (m i)
      else
        if detStep i aF bF x y (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) = some (m i) then
          1
        else 0
  let hybridSuc (k : ℕ) (aF : AliceMap) (bF : BobMap) : ℝ :=
    ∑ x : X, ∑ y : Y, ∑ m : SuppFull π,
      (μ (x, y)).toReal * weight k aF bF x y m * if π.output m₀ m = f x y then 1 else 0
  let validF (aF : AliceMap) (bF : BobMap) : Prop :=
    (∀ i x h w, i.val % 2 = 0 → aF i x h = some w →
      w.1 ∈ π.alphabet i m₀ (fun j => (h j).1) ∧ (w.1.length : ℝ) ≤ C_A) ∧
    (∀ i y h w, i.val % 2 = 1 → bF i y h = some w →
      w.1 ∈ π.alphabet i m₀ (fun j => (h j).1) ∧ (w.1.length : ℝ) ≤ C_B)
  have hstep : ∀ d : ℕ, d ≤ r →
      ∃ (aF : AliceMap) (bF : BobMap), validF aF bF ∧ condSuc m₀ ≤ hybridSuc (r - d) aF bF := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun _ _ _ => none, fun _ _ _ => none, ⟨by simp, by simp⟩, ?_⟩
      apply le_of_eq
      dsimp only [condSuc, hybridSuc, weight]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
        Finset.sum_congr rfl fun m _ => ?_
      congr 2
      exact Finset.prod_congr rfl fun i _ => by simp [i.isLt]
    | succ d ih =>
      intro hd
      obtain ⟨aF, bF, hval, hge⟩ := ih (Nat.le_of_succ_le hd)
      let k : ℕ := r - (d + 1)
      have hk_lt : k < r := by omega
      have hsucc : r - d = k + 1 := by omega
      let ik : Fin r := ⟨k, hk_lt⟩
      rw [hsucc] at hge
      let prefRest (x : X) (y : Y) (m : SuppFull π) : ℝ :=
        (μ (x, y)).toReal *
          (∏ i ∈ Finset.univ.erase ik,
            if i.val < k + 1 then
              roundProb π i x y m₀ (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (m i)
            else
              if detStep i aF bF x y (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
                  some (m i) then 1 else 0) *
          if π.output m₀ m = f x y then 1 else 0
      have hprefRest_nn : ∀ x y m, 0 ≤ prefRest x y m := fun x y m => by
        refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun i _ => ?_))
          (by split_ifs <;> norm_num)
        dsimp only [roundProb]
        split_ifs <;> simp [condProbEq_nonneg]
      have hsplit_factor : ∀ (aF' : AliceMap) (bF' : BobMap)
          (hagree : ∀ i ≠ ik, ∀ x y h, detStep i aF' bF' x y h = detStep i aF bF x y h)
          (x : X) (y : Y) (m : SuppFull π),
          (μ (x, y)).toReal * weight k aF' bF' x y m * (if π.output m₀ m = f x y then 1 else 0) =
            (if detStep ik aF' bF' x y (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) =
                some (m ik) then (1 : ℝ) else 0) * prefRest x y m := by
        intro aF' bF' hagree x y m
        dsimp only [weight, prefRest]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ik)]
        have hnotlt : ¬ (ik.val < k) := by simp [ik]
        simp only [hnotlt, ↓reduceIte]
        have herase : (∏ i ∈ Finset.univ.erase ik,
            if i.val < k then
              roundProb π i x y m₀ (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (m i)
            else
              if detStep i aF' bF' x y (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
                  some (m i) then 1 else 0) =
            ∏ i ∈ Finset.univ.erase ik,
              if i.val < k + 1 then
                roundProb π i x y m₀ (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) (m i)
              else
                if detStep i aF bF x y (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
                    some (m i) then 1 else 0 := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ ik := (Finset.mem_erase.mp hi).1
          have hne_val : i.val ≠ k := fun h => hne (Fin.ext h)
          have hlt_iff : i.val < k ↔ i.val < k + 1 := by omega
          simp only [hlt_iff, hagree i hne]
        rw [herase]; ring
      have hsplit_lhs : ∀ (x : X) (y : Y) (m : SuppFull π),
          (μ (x, y)).toReal * weight (k + 1) aF bF x y m *
              (if π.output m₀ m = f x y then 1 else 0) =
            roundProb π ik x y m₀ (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) (m ik) *
              prefRest x y m := by
        intro x y m
        dsimp only [weight, prefRest]
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ik)]
        simp only [ik, Nat.lt_succ_self, ↓reduceIte]; ring
      by_cases hodd : k % 2 = 0
      · -- Alice's round `ik`.
        let qA (x : X) (h : SuppHist π ik) (w : SuppMsg π ik) : ℝ :=
          condProbEq π.dist (fun p => p.2.2.2 ik)
            (fun p => (p.1, p.2.2.1, fun j : Fin k =>
              p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩)) w (x, m₀, h)
        let scoreA (x : X) (h : SuppHist π ik) (w : SuppMsg π ik) : ℝ :=
          ∑ y : Y, ∑ m : SuppFull π,
            if (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) = h ∧ m ik = w then
              prefRest x y m
            else 0
        let bestA (x : X) (h : SuppHist π ik) : Option (SuppMsg π ik) :=
          let supp := Finset.univ.filter fun w => 0 < qA x h w
          if hne : supp.Nonempty then
            some (Classical.choose (Finset.exists_max_image supp (scoreA x h) hne))
          else none
        let aF' : AliceMap := fun i x h =>
          if heq : i = ik then heq ▸ bestA x (heq ▸ h) else aF i x h
        have hvalid' : validF aF' bF := by
          refine ⟨fun i x h w hi hsome => ?_, hval.2⟩
          by_cases heq : i = ik
          · subst heq
            simp only [aF', ↓reduceDIte] at hsome
            dsimp only [bestA] at hsome
            split_ifs at hsome with hne
            have hw_spec := Classical.choose_spec
              (Finset.exists_max_image (Finset.univ.filter fun w => 0 < qA x h w) (scoreA x h) hne)
            have hw_eq := Option.some.inj hsome
            rw [hw_eq] at hw_spec
            have hcpos : 0 < qA x h w := (Finset.mem_filter.mp hw_spec.1).2
            have hnum_pos : 0 < probEq π.dist (fun p => (p.2.2.2 ik,
                (p.1, p.2.2.1, fun j : Fin k =>
                  p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩))) (w, (x, m₀, h)) := by
              by_contra hle
              have h0 := le_antisymm (not_lt.mp hle) (probEq_nonneg ..)
              dsimp only [qA] at hcpos
              rw [condProbEq_eq_div, h0, zero_div] at hcpos
              exact lt_irrefl 0 hcpos
            obtain ⟨p, hp_mem, hp_supp⟩ :=
              (evProb_pos_iff π.dist _).mp (by rwa [← probEq_eq_evProb])
            simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hp_mem
            obtain ⟨hpw, -, hpm0, hph⟩ := hp_mem
            refine ⟨?_, by have := hcost.1 p hp_supp ik hi; rwa [hpw] at this⟩
            have hmem := π.mem_alphabet p hp_supp ik
            rw [hpw, hpm0] at hmem
            have hh : (fun j : Fin k => (p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩).1) =
                fun j : Fin k => (h j).1 := by
              funext j; exact congrArg Subtype.val (congrFun hph j)
            rwa [hh] at hmem
          · simp only [aF', heq, ↓reduceDIte] at hsome
            exact hval.1 i x h w hi hsome
        have hstep_le : hybridSuc (k + 1) aF bF ≤ hybridSuc k aF' bF := by
          have hdecomp : ∀ (wt : X → SuppHist π ik → SuppMsg π ik → ℝ),
              (∑ x : X, ∑ y : Y, ∑ m : SuppFull π,
                wt x (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) (m ik) * prefRest x y m) =
              ∑ x : X, ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik, wt x h w * scoreA x h w := by
            intro wt
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only [scoreA]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            have hswap_y : ∀ y : Y,
                (∑ m : SuppFull π, wt x (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩)
                  (m ik) * prefRest x y m) =
                ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik, ∑ m : SuppFull π,
                  wt x h w * if (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) = h ∧
                      m ik = w then prefRest x y m else 0 := by
              intro y
              have hinner : ∀ m : SuppFull π,
                  wt x (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) (m ik) * prefRest x y m =
                  ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik,
                    wt x h w * if (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) = h ∧
                        m ik = w then prefRest x y m else 0 := by
                intro m
                rw [Finset.sum_eq_single (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩)]
                · rw [Finset.sum_eq_single (m ik)]
                  · rw [ite_eq_left ⟨rfl, rfl⟩]
                  · intro w _ hw; simp [Ne.symm hw]
                  · simp
                · intro h _ hh; exact Finset.sum_eq_zero fun w _ => by simp [Ne.symm hh]
                · simp
              simp_rw [hinner]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            rw [Finset.sum_comm]
            simp_rw [hswap_y]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have hlhs : hybridSuc (k + 1) aF bF =
              ∑ x : X, ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik, qA x h w * scoreA x h w := by
            rw [← hdecomp qA]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun m _ => ?_
            rw [hsplit_lhs]
            simp only [roundProb, ik, hodd, ↓reduceIte, qA]
          have hrhs : hybridSuc k aF' bF =
              ∑ x : X, ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik,
                (if bestA x h = some w then (1 : ℝ) else 0) * scoreA x h w := by
            rw [← hdecomp (fun x h w => if bestA x h = some w then 1 else 0)]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun m _ => ?_
            rw [hsplit_factor aF' bF (fun i hi _ _ _ => by simp [detStep, aF', hi])]
            simp only [detStep, ik, hodd, ↓reduceIte, aF', ↓reduceDIte]
          rw [hlhs, hrhs]
          refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun h _ => ?_
          refine sum_mul_score_le_max (qA x h) (scoreA x h) (fun _ => condProbEq_nonneg ..)
            (sum_condProbEq_le_one ..)
            (fun w => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun m _ => by
              split_ifs; exacts [hprefRest_nn x y m, le_rfl])
            (bestA x h) fun w hw => ?_
          have hne : (Finset.univ.filter fun w' => 0 < qA x h w').Nonempty :=
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
          exact ⟨Classical.choose (Finset.exists_max_image _ (scoreA x h) hne),
            dite_eq_left hne,
            (Classical.choose_spec (Finset.exists_max_image _ (scoreA x h) hne)).2 w
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
        exact ⟨aF', bF, hvalid', hge.trans hstep_le⟩
      · -- Bob's round `ik` (`k % 2 = 1`).
        let qB (y : Y) (h : SuppHist π ik) (w : SuppMsg π ik) : ℝ :=
          condProbEq π.dist (fun p => p.2.2.2 ik)
            (fun p => (p.2.1, p.2.2.1, fun j : Fin k =>
              p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩)) w (y, m₀, h)
        let scoreB (y : Y) (h : SuppHist π ik) (w : SuppMsg π ik) : ℝ :=
          ∑ x : X, ∑ m : SuppFull π,
            if (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) = h ∧ m ik = w then
              prefRest x y m
            else 0
        let bestB (y : Y) (h : SuppHist π ik) : Option (SuppMsg π ik) :=
          let supp := Finset.univ.filter fun w => 0 < qB y h w
          if hne : supp.Nonempty then
            some (Classical.choose (Finset.exists_max_image supp (scoreB y h) hne))
          else none
        let bF' : BobMap := fun i y h =>
          if heq : i = ik then heq ▸ bestB y (heq ▸ h) else bF i y h
        have hvalid' : validF aF bF' := by
          refine ⟨hval.1, fun i y h w hi hsome => ?_⟩
          by_cases heq : i = ik
          · subst heq
            simp only [bF', ↓reduceDIte] at hsome
            dsimp only [bestB] at hsome
            split_ifs at hsome with hne
            have hw_spec := Classical.choose_spec
              (Finset.exists_max_image (Finset.univ.filter fun w => 0 < qB y h w) (scoreB y h) hne)
            have hw_eq := Option.some.inj hsome
            rw [hw_eq] at hw_spec
            have hcpos : 0 < qB y h w := (Finset.mem_filter.mp hw_spec.1).2
            have hnum_pos : 0 < probEq π.dist (fun p => (p.2.2.2 ik,
                (p.2.1, p.2.2.1, fun j : Fin k =>
                  p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩))) (w, (y, m₀, h)) := by
              by_contra hle
              have h0 := le_antisymm (not_lt.mp hle) (probEq_nonneg ..)
              dsimp only [qB] at hcpos
              rw [condProbEq_eq_div, h0, zero_div] at hcpos
              exact lt_irrefl 0 hcpos
            obtain ⟨p, hp_mem, hp_supp⟩ :=
              (evProb_pos_iff π.dist _).mp (by rwa [← probEq_eq_evProb])
            simp only [Set.mem_ofPred_eq, Prod.mk.injEq] at hp_mem
            obtain ⟨hpw, -, hpm0, hph⟩ := hp_mem
            refine ⟨?_, by have := hcost.2 p hp_supp ik hi; rwa [hpw] at this⟩
            have hmem := π.mem_alphabet p hp_supp ik
            rw [hpw, hpm0] at hmem
            have hh : (fun j : Fin k => (p.2.2.2 ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩).1) =
                fun j : Fin k => (h j).1 := by
              funext j; exact congrArg Subtype.val (congrFun hph j)
            rwa [hh] at hmem
          · simp only [bF', heq, ↓reduceDIte] at hsome
            exact hval.2 i y h w hi hsome
        have hstep_le : hybridSuc (k + 1) aF bF ≤ hybridSuc k aF bF' := by
          have hdecomp : ∀ (wt : Y → SuppHist π ik → SuppMsg π ik → ℝ),
              (∑ x : X, ∑ y : Y, ∑ m : SuppFull π,
                wt y (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) (m ik) * prefRest x y m) =
              ∑ y : Y, ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik, wt y h w * scoreB y h w := by
            intro wt
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp only [scoreB]
            simp_rw [Finset.mul_sum]
            have hswap_x : ∀ x : X,
                (∑ m : SuppFull π, wt y (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩)
                  (m ik) * prefRest x y m) =
                ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik, ∑ m : SuppFull π,
                  wt y h w * if (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) = h ∧
                      m ik = w then prefRest x y m else 0 := by
              intro x
              have hinner : ∀ m : SuppFull π,
                  wt y (fun j => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) (m ik) * prefRest x y m =
                  ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik,
                    wt y h w * if (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩) = h ∧
                        m ik = w then prefRest x y m else 0 := by
                intro m
                rw [Finset.sum_eq_single (fun j : Fin k => m ⟨j.val, Nat.lt_trans j.isLt hk_lt⟩)]
                · rw [Finset.sum_eq_single (m ik)]
                  · rw [ite_eq_left ⟨rfl, rfl⟩]
                  · intro w _ hw; simp [Ne.symm hw]
                  · simp
                · intro h _ hh; exact Finset.sum_eq_zero fun w _ => by simp [Ne.symm hh]
                · simp
              simp_rw [hinner]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            simp_rw [hswap_x]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          have hlhs : hybridSuc (k + 1) aF bF =
              ∑ y : Y, ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik, qB y h w * scoreB y h w := by
            rw [← hdecomp qB]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun m _ => ?_
            rw [hsplit_lhs]
            simp only [roundProb, ik, hodd, ↓reduceIte, qB]
          have hrhs : hybridSuc k aF bF' =
              ∑ y : Y, ∑ h : SuppHist π ik, ∑ w : SuppMsg π ik,
                (if bestB y h = some w then (1 : ℝ) else 0) * scoreB y h w := by
            rw [← hdecomp (fun y h w => if bestB y h = some w then 1 else 0)]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun m _ => ?_
            rw [hsplit_factor aF bF' (fun i hi _ _ _ => by simp [detStep, bF', hi])]
            simp only [detStep, ik, hodd, ↓reduceIte, bF', ↓reduceDIte]
          rw [hlhs, hrhs]
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun h _ => ?_
          refine sum_mul_score_le_max (qB y h) (scoreB y h) (fun _ => condProbEq_nonneg ..)
            (sum_condProbEq_le_one ..)
            (fun w => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun m _ => by
              split_ifs; exacts [hprefRest_nn x y m, le_rfl])
            (bestB y h) fun w hw => ?_
          have hne : (Finset.univ.filter fun w' => 0 < qB y h w').Nonempty :=
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
          exact ⟨Classical.choose (Finset.exists_max_image _ (scoreB y h) hne),
            dite_eq_left hne,
            (Classical.choose_spec (Finset.exists_max_image _ (scoreB y h) hne)).2 w
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩)⟩
        exact ⟨aF, bF', hvalid', hge.trans hstep_le⟩
  obtain ⟨aF, bF, hval, hge⟩ := hstep r le_rfl
  rw [Nat.sub_self] at hge
  -- Step 3: Turn `(aF, bF)` into a total `DetRoundProtocol`.
  let liftHist (i : Fin r) (h : Fin i.val → List Bool) : Option (SuppHist π i) :=
    if hall : ∀ j : Fin i.val, h j ∈ π.msgSupport ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ then
      some fun j => ⟨h j, hall j⟩
    else none
  let aSend : ∀ i : Fin r, X → (Fin i.val → List Bool) → List Bool := fun i x h =>
    match liftHist i h with
    | some ht =>
      match aF i x ht with
      | some w => w.1
      | none =>
        if hex : ∃ w ∈ π.alphabet i m₀ h, (w.length : ℝ) ≤ C_A then Classical.choose hex else []
    | none =>
      if hex : ∃ w ∈ π.alphabet i m₀ h, (w.length : ℝ) ≤ C_A then Classical.choose hex else []
  let bSend : ∀ i : Fin r, Y → (Fin i.val → List Bool) → List Bool := fun i y h =>
    match liftHist i h with
    | some ht =>
      match bF i y ht with
      | some w => w.1
      | none =>
        if hex : ∃ w ∈ π.alphabet i m₀ h, (w.length : ℝ) ≤ C_B then Classical.choose hex else []
    | none =>
      if hex : ∃ w ∈ π.alphabet i m₀ h, (w.length : ℝ) ≤ C_B then Classical.choose hex else []
  let alph : ∀ i : Fin r, (Fin i.val → List Bool) → Set (List Bool) := fun i h =>
    if i.val % 2 = 0 then
      if ∃ w ∈ π.alphabet i m₀ h, (w.length : ℝ) ≤ C_A then π.alphabet i m₀ h else {[]}
    else
      if ∃ w ∈ π.alphabet i m₀ h, (w.length : ℝ) ≤ C_B then π.alphabet i m₀ h else {[]}
  let pDet : DetRoundProtocol X Y r :=
    { aliceSend := aSend
      bobSend := bSend
      alphabet := alph
      alphabet_isPrefixFree := fun i h => by
        dsimp only [alph]
        split_ifs
        · exact π.alphabet_isPrefixFree i m₀ h
        · exact Cslib.BitString.isPrefixFree_of_length_eq (k := 0) fun w hw => by
            rw [Set.mem_singleton_iff.mp hw]; rfl
        · exact π.alphabet_isPrefixFree i m₀ h
        · exact Cslib.BitString.isPrefixFree_of_length_eq (k := 0) fun w hw => by
            rw [Set.mem_singleton_iff.mp hw]; rfl
      aliceSend_mem := fun i h x hi => by
        dsimp only [aSend, alph]
        rw [ite_eq_left hi]
        cases hl : liftHist i h with
        | none =>
          dsimp only
          split_ifs with hex
          · exact (Classical.choose_spec hex).1
          · rfl
        | some ht =>
          dsimp only
          cases ha : aF i x ht with
          | none =>
            dsimp only
            split_ifs with hex
            · exact (Classical.choose_spec hex).1
            · rfl
          | some w =>
            dsimp only
            have hht : (fun j => (ht j).1) = h := by
              dsimp only [liftHist] at hl
              split_ifs at hl with hall
              have := Option.some.inj hl; subst this; rfl
            have hw := hval.1 i x ht w hi ha
            rw [hht] at hw
            rw [ite_eq_left ⟨w.1, hw.1, hw.2⟩]
            exact hw.1
      bobSend_mem := fun i h y hi => by
        dsimp only [bSend, alph]
        rw [ite_eq_right (by omega)]
        cases hl : liftHist i h with
        | none =>
          dsimp only
          split_ifs with hex
          · exact (Classical.choose_spec hex).1
          · rfl
        | some ht =>
          dsimp only
          cases hb : bF i y ht with
          | none =>
            dsimp only
            split_ifs with hex
            · exact (Classical.choose_spec hex).1
            · rfl
          | some w =>
            dsimp only
            have hht : (fun j => (ht j).1) = h := by
              dsimp only [liftHist] at hl
              split_ifs at hl with hall
              have := Option.some.inj hl; subst this; rfl
            have hw := hval.2 i y ht w hi hb
            rw [hht] at hw
            rw [ite_eq_left ⟨w.1, hw.1, hw.2⟩]
            exact hw.1
      output := fun h =>
        if hall : ∀ i : Fin r, h i ∈ π.msgSupport i then
          π.output m₀ (fun i => ⟨h i, hall i⟩)
        else false }
  refine ⟨pDet, ⟨?_, ?_⟩, ?_⟩
  · intro i hi h x
    dsimp only [pDet, aSend]
    cases hl : liftHist i h with
    | none =>
      dsimp only
      split_ifs with hex
      · exact (Classical.choose_spec hex).2
      · simpa using hCA
    | some ht =>
      dsimp only
      cases ha : aF i x ht with
      | none =>
        dsimp only
        split_ifs with hex
        · exact (Classical.choose_spec hex).2
        · simpa using hCA
      | some w => exact (hval.1 i x ht w hi ha).2
  · intro i hi h y
    dsimp only [pDet, bSend]
    cases hl : liftHist i h with
    | none =>
      dsimp only
      split_ifs with hex
      · exact (Classical.choose_spec hex).2
      · simpa using hCB
    | some ht =>
      dsimp only
      cases hb : bF i y ht with
      | none =>
        dsimp only
        split_ifs with hex
        · exact (Classical.choose_spec hex).2
        · simpa using hCB
      | some w => exact (hval.2 i y ht w hi hb).2
  · refine (hsuc_le_m0.trans hge).trans ?_
    rw [DetRoundProtocol.sucProb_eq_evProb, evProb_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    by_cases hexm : ∃ m : SuppFull π,
        ∀ i : Fin r, detStep i aF bF x y (fun j => m ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
          some (m i)
    · obtain ⟨m, hm⟩ := hexm
      have huniq : ∀ m' : SuppFull π,
          (∀ i : Fin r, detStep i aF bF x y (fun j => m' ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) =
            some (m' i)) → m' = m := by
        intro m' hm'
        funext i
        obtain ⟨n, hn⟩ := i
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          have hprev : (fun j : Fin n => m' ⟨j.val, Nat.lt_trans j.isLt hn⟩) =
              fun j : Fin n => m ⟨j.val, Nat.lt_trans j.isLt hn⟩ := by
            funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)
          have h1 := hm' ⟨n, hn⟩
          have h2 := hm ⟨n, hn⟩
          rw [hprev, h2] at h1
          exact Option.some.inj h1.symm
      have htr : ∀ i : Fin r, pDet.transcript x y i = (m i).1 := by
        intro i
        obtain ⟨n, hn⟩ := i
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          rw [DetRoundProtocol.transcript_apply]
          have hprev : (fun j : Fin n => pDet.transcript x y ⟨j.val, Nat.lt_trans j.isLt hn⟩) =
              fun j : Fin n => (m ⟨j.val, Nat.lt_trans j.isLt hn⟩).1 := by
            funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hn)
          have hl : liftHist ⟨n, hn⟩ (fun j : Fin n => (m ⟨j.val, Nat.lt_trans j.isLt hn⟩).1) =
              some (fun j : Fin n => m ⟨j.val, Nat.lt_trans j.isLt hn⟩) := by
            dsimp only [liftHist]
            have hall : ∀ j : Fin n, (m ⟨j.val, Nat.lt_trans j.isLt hn⟩).1 ∈
                π.msgSupport ⟨j.val, Nat.lt_trans j.isLt hn⟩ :=
              fun j => (m ⟨j.val, Nat.lt_trans j.isLt hn⟩).2
            rw [dite_eq_left hall]
          by_cases hodd : n % 2 = 0
          · rw [ite_eq_left hodd, hprev]
            have hmi := hm ⟨n, hn⟩
            simp only [detStep, hodd, ↓reduceIte] at hmi
            simp only [pDet, aSend, hl, hmi]
          · rw [ite_eq_right hodd, hprev]
            have hmi := hm ⟨n, hn⟩
            simp only [detStep, hodd, ↓reduceIte] at hmi
            simp only [pDet, bSend, hl, hmi]
      have hrun : pDet.run x y = π.output m₀ m := by
        rw [DetRoundProtocol.run_eq]
        dsimp only [pDet]
        have hall : ∀ i : Fin r, pDet.transcript x y i ∈ π.msgSupport i := fun i => by
          rw [htr i]; exact (m i).2
        rw [dite_eq_left hall]
        congr 1; funext i; exact Subtype.ext (htr i)
      rw [Finset.sum_eq_single m]
      · have hw1 : weight 0 aF bF x y m = 1 := by
          dsimp only [weight]
          exact Finset.prod_eq_one fun i _ => by simp [hm i]
        rw [hw1, mul_one]
        by_cases hEq : π.output m₀ m = f x y <;> simp [hEq, hrun]
      · intro m' _ hne
        have hnot : ¬ ∀ i : Fin r,
            detStep i aF bF x y (fun j => m' ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) = some (m' i) :=
          fun h => hne (huniq m' h)
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        have hw0 : weight 0 aF bF x y m' = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hw0, mul_zero, zero_mul]
      · simp
    · push Not at hexm
      have hsum0 : ∑ m : SuppFull π,
          (μ (x, y)).toReal * weight 0 aF bF x y m *
            (if π.output m₀ m = f x y then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ => ?_
        obtain ⟨i, hi⟩ := hexm m
        have hw0 : weight 0 aF bF x y m = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        rw [hw0, mul_zero, zero_mul]
      rw [hsum0]
      split_ifs <;> simp [ENNReal.toReal_nonneg]

end StandardProtocol

/-! ### `maxSuccessProb` ($\mathrm{suc}_\mu$) and `commComplexity` ($\mathbf{R}^{(r)}_p$) -/

section ComplexityDefs

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Maximum success probability $\mathrm{suc}_\mu(f; C_A, C_B, r)$ over all $r$-round standard
protocols where Alice sends at most `C_A` bits in every odd round and Bob sends at most `C_B` bits
in every even round (`intro.tex:60-65`, `notations.tex:84-91`). -/
noncomputable def maxSuccessProb (μ : PMF (X × Y)) (f : X → Y → Bool) (C_A C_B : ℝ) (r : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ π : StandardProtocol X Y r μ, π.HasRoundCost C_A C_B ∧ π.sucProb f = s}

/-- Every standard protocol satisfying the cost budget has success probability at most
`maxSuccessProb`. -/
theorem sucProb_le_maxSuccessProb {μ : PMF (X × Y)} {f : X → Y → Bool} {C_A C_B : ℝ} {r : ℕ}
    (π : StandardProtocol X Y r μ) (hcost : π.HasRoundCost C_A C_B) :
    π.sucProb f ≤ maxSuccessProb μ f C_A C_B r := by
  refine le_csSup ⟨1, ?_⟩ ⟨π, hcost, rfl⟩
  rintro s ⟨π', -, rfl⟩
  exact evProb_le_one π'.dist _

/-- Every deterministic protocol satisfying the cost budget has success probability at most
`maxSuccessProb`. -/
theorem det_sucProb_le_maxSuccessProb {μ : PMF (X × Y)} {f : X → Y → Bool} {C_A C_B : ℝ} {r : ℕ}
    (p : DetRoundProtocol X Y r) (hcost : p.HasRoundCost C_A C_B) :
    p.sucProb μ f ≤ maxSuccessProb μ f C_A C_B r := by
  rw [← StandardProtocol.sucProb_ofDet p μ f]
  exact sucProb_le_maxSuccessProb (StandardProtocol.ofDet p μ)
    (StandardProtocol.hasRoundCost_ofDet hcost)

/-- Characterization of `maxSuccessProb ≤ t` via deterministic $r$-round protocols. -/
theorem maxSuccessProb_le_iff {μ : PMF (X × Y)} {f : X → Y → Bool} {C_A C_B : ℝ} {r : ℕ}
    (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B) {t : ℝ} :
    maxSuccessProb μ f C_A C_B r ≤ t ↔
      ∀ p : DetRoundProtocol X Y r, p.HasRoundCost C_A C_B → p.sucProb μ f ≤ t := by
  constructor
  · intro h p hp
    exact (det_sucProb_le_maxSuccessProb p hp).trans h
  · intro h
    have hne : {s : ℝ | ∃ π : StandardProtocol X Y r μ,
        π.HasRoundCost C_A C_B ∧ π.sucProb f = s}.Nonempty := by
      refine ⟨(DetRoundProtocol.const (X := X) (Y := Y) (r := r) false).sucProb μ f,
        StandardProtocol.ofDet (DetRoundProtocol.const false) μ,
        StandardProtocol.hasRoundCost_ofDet (DetRoundProtocol.const_hasRoundCost hCA hCB false),
        StandardProtocol.sucProb_ofDet _ _ _⟩
    refine csSup_le hne ?_
    rintro s ⟨π, hπ, rfl⟩
    obtain ⟨p, hp, hle⟩ := StandardProtocol.exists_det_of_standardProtocol π f hCA hCB hπ
    exact hle.trans (h p hp)

/-- Monotonicity of `maxSuccessProb` in the per-round communication budgets. -/
theorem maxSuccessProb_mono {μ : PMF (X × Y)} {f : X → Y → Bool} {C_A C_B C_A' C_B' : ℝ}
    {r : ℕ} (hCA0 : 0 ≤ C_A) (hCB0 : 0 ≤ C_B) (hCA : C_A ≤ C_A') (hCB : C_B ≤ C_B') :
    maxSuccessProb μ f C_A C_B r ≤ maxSuccessProb μ f C_A' C_B' r := by
  rw [maxSuccessProb_le_iff hCA0 hCB0]
  intro p hp
  exact det_sucProb_le_maxSuccessProb p
    ⟨fun i hi h x => (hp.1 i hi h x).trans hCA, fun i hi h y => (hp.2 i hi h y).trans hCB⟩

/-- Randomized $r$-round communication complexity $\mathbf{R}^{(r)}_p(f)$ (`intro.tex:40`):
the least worst-case total communication cost (in `ℕ∞`) of an $r$-round public-coin protocol
computing `f` with worst-case error at most `1 - p` (success probability at least `p`). -/
noncomputable def commComplexity (r : ℕ) (p : ℝ) (f : X → Y → Bool) : ℕ∞ :=
  (DetRoundProtocol.randomizedCost X Y r).ecomplexityFun (1 - p) (Function.uncurry f)

/-- Definitional expansion of `commComplexity`. -/
theorem commComplexity_eq (r : ℕ) (p : ℝ) (f : X → Y → Bool) :
    commComplexity r p f =
      (DetRoundProtocol.randomizedCost X Y r).ecomplexityFun (1 - p) (Function.uncurry f) := by
  rfl

/-- Remark 3.12 of Viola–Wigderson (2008) used in `proof_disc.tex:29`: a 2-round protocol sending
1 bit per round achieves success probability at least `1/2 + discrepancy μ f / 2` under `μ`. -/
theorem half_add_discrepancy_div_two_le_maxSuccessProb (μ : PMF (X × Y)) (f : X → Y → Bool) :
    1 / 2 + Cslib.Communication.discrepancy μ f / 2 ≤ maxSuccessProb μ f 1 1 2 := by
  classical
  obtain ⟨A, B, hAB⟩ := Cslib.Communication.exists_abs_sum_eq_discrepancy μ f
  set S : ℝ := ∑ x ∈ A, ∑ y ∈ B, (μ (x, y)).toReal * Cslib.BitString.signVal (f x y)
  let b₀ : Bool := decide (S < 0)
  have hS_sign : Cslib.BitString.signVal b₀ * S = Cslib.Communication.discrepancy μ f := by
    rw [← hAB]
    by_cases h : S < 0
    · simp [b₀, h, Cslib.BitString.signVal, abs_of_neg h]
    · simp [b₀, h, Cslib.BitString.signVal, abs_of_nonneg (not_lt.mp h)]
  let mkProt (fallback : Bool) : DetRoundProtocol X Y 2 :=
    { aliceSend := fun _ x _ => [decide (x ∈ A)]
      bobSend := fun i y h =>
        if hi : 0 < i.val then
          if h ⟨0, hi⟩ = [true] ∧ y ∈ B then [b₀] else [fallback]
        else [fallback]
      alphabet := fun _ _ => {[false], [true]}
      alphabet_isPrefixFree := fun _ _ =>
        Cslib.BitString.isPrefixFree_of_length_eq (k := 1) fun w hw => by
          rcases hw with rfl | rfl <;> rfl
      aliceSend_mem := fun _ _ x _ => by cases decide (x ∈ A) <;> simp
      bobSend_mem := fun _ _ y _ => by
        split_ifs
        · cases b₀ <;> simp
        · cases fallback <;> simp
        · cases fallback <;> simp
      output := fun h => h 1 == [true] }
  have hcost : ∀ fb, (mkProt fb).HasRoundCost 1 1 := fun fb =>
    ⟨fun _ _ _ _ => by simp [mkProt], fun _ _ _ _ => by dsimp only [mkProt]; split_ifs <;> simp⟩
  have hrun : ∀ fb x y, (mkProt fb).run x y = if x ∈ A ∧ y ∈ B then b₀ else fb := by
    intro fb x y
    have ht0 : (mkProt fb).transcript x y 0 = [decide (x ∈ A)] := by
      rw [DetRoundProtocol.transcript_apply]; simp [mkProt]
    have ht1 : (mkProt fb).transcript x y 1 =
        if x ∈ A ∧ y ∈ B then [b₀] else [fb] := by
      rw [DetRoundProtocol.transcript_apply]
      change (if (1 : ℕ) % 2 = 0 then _ else _) = _
      rw [ite_eq_right (by decide)]
      change (if hi : 0 < (1 : Fin 2).val then
        if (mkProt fb).transcript x y ⟨0, by decide⟩ = [true] ∧ y ∈ B then [b₀] else [fb]
        else [fb]) = _
      rw [dite_eq_left (by decide : 0 < (1 : Fin 2).val)]
      by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [ht0, hx, hy]
    rw [DetRoundProtocol.run_eq]
    change ((mkProt fb).transcript x y 1 == [true]) = _
    rw [ht1]
    split_ifs <;> cases b₀ <;> cases fb <;> rfl
  have havg : ((mkProt false).sucProb μ f + (mkProt true).sucProb μ f) / 2 =
      1 / 2 + Cslib.Communication.discrepancy μ f / 2 := by
    have hsum : (mkProt false).sucProb μ f + (mkProt true).sucProb μ f =
        1 + Cslib.Communication.discrepancy μ f := by
      rw [← hS_sign, DetRoundProtocol.sucProb_eq_evProb, DetRoundProtocol.sucProb_eq_evProb]
      rw [evProb_eq_sum, evProb_eq_sum, ← Finset.sum_add_distrib,
        ← Cslib.Probability.PMF.sum_toReal μ, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hS_all : Cslib.BitString.signVal b₀ * S =
          ∑ x : X, ∑ y : Y,
            if x ∈ A ∧ y ∈ B then
              (μ (x, y)).toReal * (Cslib.BitString.signVal b₀ * Cslib.BitString.signVal (f x y))
            else 0 := by
        dsimp only [S]
        rw [Finset.mul_sum]
        have h1 : ∀ x : X,
            (∑ y : Y, if x ∈ A ∧ y ∈ B then
              (μ (x, y)).toReal * (Cslib.BitString.signVal b₀ * Cslib.BitString.signVal (f x y))
              else 0) =
            if x ∈ A then
              Cslib.BitString.signVal b₀ *
                ∑ y ∈ B, (μ (x, y)).toReal * Cslib.BitString.signVal (f x y)
            else 0 := by
          intro x
          by_cases hx : x ∈ A
          · rw [ite_eq_left hx]
            simp only [hx, true_and]
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
          · simp [hx]
        simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
      rw [hS_all, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Set.mem_ofPred_eq, hrun]
      by_cases hABxy : x ∈ A ∧ y ∈ B
      · rw [ite_eq_left hABxy, ite_eq_left hABxy, ite_eq_left hABxy,
          Cslib.BitString.signVal_mul_signVal]
        by_cases hbf : b₀ = f x y
        · simp only [hbf, ↓reduceIte]; ring
        · simp only [hbf, ↓reduceIte]; ring
      · rw [ite_eq_right hABxy, ite_eq_right hABxy, ite_eq_right hABxy, add_zero]
        cases f x y <;> simp
    linarith
  have hle0 := det_sucProb_le_maxSuccessProb (μ := μ) (f := f) (mkProt false) (hcost false)
  have hle1 := det_sucProb_le_maxSuccessProb (μ := μ) (f := f) (mkProt true) (hcost true)
  linarith

end ComplexityDefs

end Papers.arxiv_2208_11152
