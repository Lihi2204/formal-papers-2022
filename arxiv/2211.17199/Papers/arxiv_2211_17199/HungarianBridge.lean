module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yohai Trabelsi, Abhijin Adiga, Sarit Kraus,
   S. S. Ravi, Daniel J. Rosenkrantz, "Resource Sharing Through Multi-Round Matchings",
   arXiv:2211.17199v1, https://arxiv.org/abs/2211.17199v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_17199.Defs
public import «Papers».arxiv_2211_17199.MaxTotalBenefit
public import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Word-RAM `O(k³(n + m)³)` Bridge for `AlgMaxTB-MRM` (Repaired Proposition 4.7)

Connects `AlgMaxTB-MRM` (`MaxTotalBenefit.lean`) to CslibFrontier's verified `O(N³)` Word-RAM
Hungarian algorithm (`Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram`). For any
`MRMInstance` and integer-scaled valid benefit family `δ_i(ℓ) = δInt(i, ℓ) / D`,
`maxTBHungarianInst` encodes `G'` as a balanced `N × N` minimum-cost assignment instance with
`N = (n + m) * k` and negated `D`-scaled weights.

This formalizes the repaired algorithmic runtime bound for Proposition 4.7 (`pro:time-algmaxtbmrm`,
`main.tex:1164-1170, 2116-2154`): `assignmentProgram` halts within
`hungarianTime ((n + m) * k) = 99 N³ + 91 N² + 58 N + 52 = O(k³(n + m)³)` Word-RAM instructions
and produces an exact optimal `MaxTB-MRM` solution.

## Main definitions

* `Papers.«arxiv-2211.17199».maxTBHungarianSize`: side length `N = (n + m) * k`.
* `Papers.«arxiv-2211.17199».embAuxLeft`, `Papers.«arxiv-2211.17199».embAuxRight`: injective
  embeddings of `AuxLeft inst` and `AuxRight inst` into `Fin ((n + m) * k)`.
* `Papers.«arxiv-2211.17199».maxTBHungarianInst`: `N × N` integer assignment instance for `G'`.
* `Papers.«arxiv-2211.17199».IsIntegerScaled`: exact integer-scaled benefit family witness.
* `Papers.«arxiv-2211.17199».hungarianToAuxMatching`: extracts a matching of `G'` from a balanced
  `N × N` matching.

## Main results

* `Papers.«arxiv-2211.17199».hungarianMaxTB_isMaxWeightMatching`: the Hungarian output restricts
  to a maximum-weight matching of `G'`.
* `Papers.«arxiv-2211.17199».hungarianMaxTB_extract_optimal`: decoding the Hungarian output yields
  an optimal `MaxTB-MRM` solution (`IsOptimalMaxTB`).
* `Papers.«arxiv-2211.17199».algMaxTBMRM_wordRAM_time` (repaired Proposition 4.7):
  `assignmentProgram` solves `MaxTB-MRM` in `≤ hungarianTime ((n + m) * k) = O(k³(n + m)³)`
  Word-RAM instructions.
-/

public section

namespace Papers.arxiv_2211_17199

open Finset
open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.WordRAM.Hungarian
open Cslib.WordRAM

private theorem mul_add_div_eq' {a b k : ℕ} (hb : b < k) : (a * k + b) / k = a := by
  have hk : 0 < k := Nat.zero_lt_of_lt hb
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem mul_add_mod_eq' {a b k : ℕ} (hb : b < k) : (a * k + b) % k = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem mul_add_lt_mul' {a b n k : ℕ} (ha : a < n) (hb : b < k) : a * k + b < n * k := by
  have h1 : a * k + b < (a + 1) * k := by
    have := Nat.add_lt_add_left hb (a * k); nlinarith
  exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right k (Nat.succ_le_of_lt ha))

/-- Side length `N = (n + m) * k` of the balanced Hungarian assignment matrix encoding `G'`. -/
@[expose] def maxTBHungarianSize (inst : MRMInstance) : ℕ :=
  (inst.n + inst.m) * inst.k

/-- Injective embedding of `AuxLeft inst` into `Fin ((n + m) * k)` via `x_i^r ↦ i * k + r`. -/
@[expose] def embAuxLeft (inst : MRMInstance) (u : AuxLeft inst) :
    Fin (maxTBHungarianSize inst) :=
  ⟨u.agent.val * inst.k + u.round.val, by
    have h1 := mul_add_lt_mul' u.agent.isLt u.round.isLt
    have h2 : maxTBHungarianSize inst = inst.n * inst.k + inst.m * inst.k := by
      simp only [maxTBHungarianSize, Nat.add_mul]
    omega⟩

/-- Injective embedding of `AuxRight inst` into `Fin ((n + m) * k)`:
- `type1 j r ↦ j * k + r`,
- `type2 i p ↦ m * k + i * k + p`,
- `type3 i q ↦ m * k + i * k + (ρ_i + q)`. -/
@[expose] def embAuxRight (inst : MRMInstance) : AuxRight inst → Fin (maxTBHungarianSize inst)
  | .type1 j r =>
    ⟨j.val * inst.k + r.val, by
      have h1 := mul_add_lt_mul' j.isLt r.isLt
      have h2 : maxTBHungarianSize inst = inst.n * inst.k + inst.m * inst.k := by
        simp only [maxTBHungarianSize, Nat.add_mul]
      omega⟩
  | .type2 i p =>
    ⟨inst.m * inst.k + i.val * inst.k + p.val, by
      have hρk : inst.req i ≤ inst.k :=
        (inst.req_le_card i).trans (by simpa using Finset.card_le_univ (inst.permRounds i))
      have hpk : p.val < inst.k := lt_of_lt_of_le p.isLt hρk
      have h1 := mul_add_lt_mul' i.isLt hpk
      have h2 : maxTBHungarianSize inst = inst.n * inst.k + inst.m * inst.k := by
        simp only [maxTBHungarianSize, Nat.add_mul]
      omega⟩
  | .type3 i q =>
    ⟨inst.m * inst.k + i.val * inst.k + (inst.req i + q.val), by
      have hcardk : (inst.permRounds i).card ≤ inst.k := by
        simpa using Finset.card_le_univ (inst.permRounds i)
      have hρc := inst.req_le_card i
      have hqk : inst.req i + q.val < inst.k := by omega
      have h1 := mul_add_lt_mul' i.isLt hqk
      have h2 : maxTBHungarianSize inst = inst.n * inst.k + inst.m * inst.k := by
        simp only [maxTBHungarianSize, Nat.add_mul]
      omega⟩

private theorem embAuxLeft_injective (inst : MRMInstance) :
    Function.Injective (embAuxLeft inst) := by
  intro u₁ u₂ heq
  have hkpos : 0 < inst.k := Nat.zero_lt_of_lt u₁.round.isLt
  have hval : u₁.agent.val * inst.k + u₁.round.val = u₂.agent.val * inst.k + u₂.round.val :=
    congrArg Fin.val heq
  have hr : u₁.round.val = u₂.round.val := by
    have h1 := congrArg (· % inst.k) hval
    rwa [mul_add_mod_eq' u₁.round.isLt, mul_add_mod_eq' u₂.round.isLt] at h1
  have hi : u₁.agent.val = u₂.agent.val :=
    Nat.eq_of_mul_eq_mul_right hkpos (by omega)
  exact AuxLeft.ext (Fin.ext hi) (Fin.ext hr)

private theorem embAuxRight_injective (inst : MRMInstance) :
    Function.Injective (embAuxRight inst) := by
  intro v₁ v₂ heq
  have hval := congrArg Fin.val heq
  cases v₁ with
  | type1 j₁ r₁ =>
    have hlt1 := mul_add_lt_mul' j₁.isLt r₁.isLt
    have hkpos : 0 < inst.k := Nat.zero_lt_of_lt r₁.isLt
    cases v₂ with
    | type1 j₂ r₂ =>
      simp only [embAuxRight] at hval
      have hr : r₁.val = r₂.val := by
        have h1 := congrArg (· % inst.k) hval
        rwa [mul_add_mod_eq' r₁.isLt, mul_add_mod_eq' r₂.isLt] at h1
      have hj : j₁.val = j₂.val := Nat.eq_of_mul_eq_mul_right hkpos (by omega)
      rw [Fin.ext hj, Fin.ext hr]
    | type2 i₂ p₂ => simp only [embAuxRight] at hval; omega
    | type3 i₂ q₂ => simp only [embAuxRight] at hval; omega
  | type2 i₁ p₁ =>
    have hρk₁ : inst.req i₁ ≤ inst.k :=
      (inst.req_le_card i₁).trans (by simpa using Finset.card_le_univ (inst.permRounds i₁))
    have hp₁k : p₁.val < inst.k := lt_of_lt_of_le p₁.isLt hρk₁
    have hkpos : 0 < inst.k := Nat.zero_lt_of_lt hp₁k
    cases v₂ with
    | type1 j₂ r₂ =>
      have hlt2 := mul_add_lt_mul' j₂.isLt r₂.isLt
      simp only [embAuxRight] at hval; omega
    | type2 i₂ p₂ =>
      have hρk₂ : inst.req i₂ ≤ inst.k :=
        (inst.req_le_card i₂).trans (by simpa using Finset.card_le_univ (inst.permRounds i₂))
      have hp₂k : p₂.val < inst.k := lt_of_lt_of_le p₂.isLt hρk₂
      simp only [embAuxRight] at hval
      have hsub : i₁.val * inst.k + p₁.val = i₂.val * inst.k + p₂.val := by omega
      have hp : p₁.val = p₂.val := by
        have h1 := congrArg (· % inst.k) hsub
        rwa [mul_add_mod_eq' hp₁k, mul_add_mod_eq' hp₂k] at h1
      have hi : i₁ = i₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
      subst hi; rw [Fin.ext hp]
    | type3 i₂ q₂ =>
      have hcardk₂ : (inst.permRounds i₂).card ≤ inst.k := by
        simpa using Finset.card_le_univ (inst.permRounds i₂)
      have hρc₂ := inst.req_le_card i₂
      have hqk₂ : inst.req i₂ + q₂.val < inst.k := by omega
      simp only [embAuxRight] at hval
      have hsub : i₁.val * inst.k + p₁.val = i₂.val * inst.k + (inst.req i₂ + q₂.val) := by omega
      have hp : p₁.val = inst.req i₂ + q₂.val := by
        have h1 := congrArg (· % inst.k) hsub
        rwa [mul_add_mod_eq' hp₁k, mul_add_mod_eq' hqk₂] at h1
      have hi : i₁ = i₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
      subst hi; have := p₁.isLt; omega
  | type3 i₁ q₁ =>
    have hcardk₁ : (inst.permRounds i₁).card ≤ inst.k := by
      simpa using Finset.card_le_univ (inst.permRounds i₁)
    have hρc₁ := inst.req_le_card i₁
    have hqk₁ : inst.req i₁ + q₁.val < inst.k := by omega
    have hkpos : 0 < inst.k := Nat.zero_lt_of_lt hqk₁
    cases v₂ with
    | type1 j₂ r₂ =>
      have hlt2 := mul_add_lt_mul' j₂.isLt r₂.isLt
      simp only [embAuxRight] at hval; omega
    | type2 i₂ p₂ =>
      have hρk₂ : inst.req i₂ ≤ inst.k :=
        (inst.req_le_card i₂).trans (by simpa using Finset.card_le_univ (inst.permRounds i₂))
      have hp₂k : p₂.val < inst.k := lt_of_lt_of_le p₂.isLt hρk₂
      simp only [embAuxRight] at hval
      have hsub : i₁.val * inst.k + (inst.req i₁ + q₁.val) = i₂.val * inst.k + p₂.val := by omega
      have hp : inst.req i₁ + q₁.val = p₂.val := by
        have h1 := congrArg (· % inst.k) hsub
        rwa [mul_add_mod_eq' hqk₁, mul_add_mod_eq' hp₂k] at h1
      have hi : i₁ = i₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
      subst hi; have := p₂.isLt; omega
    | type3 i₂ q₂ =>
      have hcardk₂ : (inst.permRounds i₂).card ≤ inst.k := by
        simpa using Finset.card_le_univ (inst.permRounds i₂)
      have hρc₂ := inst.req_le_card i₂
      have hqk₂ : inst.req i₂ + q₂.val < inst.k := by omega
      simp only [embAuxRight] at hval
      have hsub : i₁.val * inst.k + (inst.req i₁ + q₁.val) =
          i₂.val * inst.k + (inst.req i₂ + q₂.val) := by omega
      have hp : inst.req i₁ + q₁.val = inst.req i₂ + q₂.val := by
        have h1 := congrArg (· % inst.k) hsub
        rwa [mul_add_mod_eq' hqk₁, mul_add_mod_eq' hqk₂] at h1
      have hi : i₁ = i₂ := Fin.ext (Nat.eq_of_mul_eq_mul_right hkpos (by omega))
      subst hi; rw [Fin.ext (by omega : q₁.val = q₂.val)]

/-- Balanced `((n + m) * k) × ((n + m) * k)` integer assignment instance encoding `G'` with
negated `D`-scaled weights (edges of `G'` receive `-D * w(e) ≤ 0`; non-edges and padding rows/cols
receive `0`). -/
@[expose] def maxTBHungarianInst (inst : MRMInstance) (D : ℕ)
    (δInt : Fin inst.n → ℕ → ℕ) : Instance where
  n := maxTBHungarianSize inst
  cost := fun p =>
    if hk : inst.k = 0 then 0
    else
      have hkpos : 0 < inst.k := Nat.pos_of_ne_zero hk
      if hu : p.1.val < inst.n * inst.k then
        let i : Fin inst.n :=
          ⟨p.1.val / inst.k, Nat.div_lt_of_lt_mul (Nat.mul_comm inst.n inst.k ▸ hu)⟩
        let r : Fin inst.k := ⟨p.1.val % inst.k, Nat.mod_lt _ hkpos⟩
        if r ∈ inst.permRounds i then
          if hv : p.2.val < inst.m * inst.k then
            let j : Fin inst.m :=
              ⟨p.2.val / inst.k, Nat.div_lt_of_lt_mul (Nat.mul_comm inst.m inst.k ▸ hv)⟩
            let r' : Fin inst.k := ⟨p.2.val % inst.k, Nat.mod_lt _ hkpos⟩
            if r = r' ∧ inst.compat (i, j) = true then -(D : ℤ) else 0
          else
            let v' := p.2.val - inst.m * inst.k
            let i' := v' / inst.k
            let q := v' % inst.k
            if i.val = i' then
              if q < inst.req i then -((D - δInt i (q + 1) : ℕ) : ℤ)
              else if q < (inst.permRounds i).card then -(((inst.k + 1) * D : ℕ) : ℤ)
              else 0
            else 0
        else 0
      else 0

/-- Every cost entry of `maxTBHungarianInst` is nonpositive. -/
theorem maxTBHungarianInst_cost_nonpos (inst : MRMInstance) (D : ℕ)
    (δInt : Fin inst.n → ℕ → ℕ)
    (p : Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst)) :
    (maxTBHungarianInst inst D δInt).cost p ≤ 0 := by
  dsimp only [maxTBHungarianInst]
  split_ifs <;> omega

/-- Scaled integer representation of a benefit family `μ` with denominator `D > 0`. -/
structure IsIntegerScaled (inst : MRMInstance) (μ : BenefitFamily inst) (D : ℕ)
    (δInt : Fin inst.n → ℕ → ℕ) : Prop where
  /-- Positive common denominator `D`. -/
  pos : 0 < D
  /-- Numerator bounded by `D` on `1 ≤ ℓ ≤ ρ_i`. -/
  le_denom : ∀ (i : Fin inst.n) {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ inst.req i → δInt i ℓ ≤ D
  /-- Exact rational scaling `δ_i(ℓ) = δInt(i, ℓ) / D`. -/
  eq_div : ∀ (i : Fin inst.n) {ℓ : ℕ}, 1 ≤ ℓ → ℓ ≤ inst.req i →
    incrementalBenefit (μ i) ℓ = (δInt i ℓ : ℝ) / (D : ℝ)

private theorem maxTBHungarianInst_cost_emb {inst : MRMInstance} {μ : BenefitFamily inst}
    {D : ℕ} {δInt : Fin inst.n → ℕ → ℕ} (hS : IsIntegerScaled inst μ D δInt)
    (a : AuxLeft inst) (b : AuxRight inst) (he : auxEdge inst (a, b) = true) :
    (((maxTBHungarianInst inst D δInt).cost (embAuxLeft inst a, embAuxRight inst b) : ℤ) : ℝ) =
      -(D : ℝ) * auxWeight inst μ (a, b) := by
  have hkpos : 0 < inst.k := Nat.zero_lt_of_lt a.round.isLt
  have hk0 : inst.k ≠ 0 := hkpos.ne'
  have hu : (embAuxLeft inst a).val < inst.n * inst.k := mul_add_lt_mul' a.agent.isLt a.round.isLt
  have hi_div : (embAuxLeft inst a).val / inst.k = a.agent.val := mul_add_div_eq' a.round.isLt
  have hr_mod : (embAuxLeft inst a).val % inst.k = a.round.val := mul_add_mod_eq' a.round.isLt
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hS.pos.ne'
  dsimp only [maxTBHungarianInst]
  simp only [hk0, ↓reduceDIte, hu]
  have hi_eq : (⟨(embAuxLeft inst a).val / inst.k,
      Nat.div_lt_of_lt_mul (Nat.mul_comm inst.n inst.k ▸ hu)⟩ : Fin inst.n) = a.agent :=
    Fin.ext hi_div
  have hr_eq : (⟨(embAuxLeft inst a).val % inst.k, Nat.mod_lt _ hkpos⟩ : Fin inst.k) = a.round :=
    Fin.ext hr_mod
  simp only [hi_eq, hr_eq, a.mem, ↓reduceIte]
  cases b with
  | type1 j r =>
    have hv : (embAuxRight inst (.type1 j r)).val < inst.m * inst.k := mul_add_lt_mul' j.isLt r.isLt
    have hj_eq : (⟨(embAuxRight inst (.type1 j r)).val / inst.k,
        Nat.div_lt_of_lt_mul (Nat.mul_comm inst.m inst.k ▸ hv)⟩ : Fin inst.m) = j :=
      Fin.ext (mul_add_div_eq' r.isLt)
    have hr'_eq : (⟨(embAuxRight inst (.type1 j r)).val % inst.k, Nat.mod_lt _ hkpos⟩ :
        Fin inst.k) = r := Fin.ext (mul_add_mod_eq' r.isLt)
    simp only [auxEdge, Bool.and_eq_true, decide_eq_true_eq] at he
    simp only [hv, ↓reduceDIte, hj_eq, hr'_eq, he.1, he.2, and_self, ↓reduceIte, auxWeight_type1]
    push_cast; ring
  | type2 i p =>
    simp only [auxEdge, decide_eq_true_eq] at he
    have hρk : inst.req i ≤ inst.k :=
      (inst.req_le_card i).trans (by simpa using Finset.card_le_univ (inst.permRounds i))
    have hpk : p.val < inst.k := lt_of_lt_of_le p.isLt hρk
    have hnotv : ¬ (embAuxRight inst (.type2 i p)).val < inst.m * inst.k := by
      simp only [embAuxRight]; omega
    have hsub : (embAuxRight inst (.type2 i p)).val - inst.m * inst.k =
        i.val * inst.k + p.val := by simp only [embAuxRight]; omega
    simp only [hnotv, ↓reduceDIte, hsub, mul_add_div_eq' hpk, mul_add_mod_eq' hpk, hi_div,
      he, ↓reduceIte, p.isLt, auxWeight_type2]
    have hle := hS.le_denom i (by omega : 1 ≤ p.val + 1) (by have := p.isLt; omega)
    have hdiv := hS.eq_div i (by omega : 1 ≤ p.val + 1) (by have := p.isLt; omega)
    rw [hdiv]
    push_cast [Nat.cast_sub hle]
    field_simp [hDne]
  | type3 i q =>
    simp only [auxEdge, decide_eq_true_eq] at he
    have hcardk : (inst.permRounds i).card ≤ inst.k := by
      simpa using Finset.card_le_univ (inst.permRounds i)
    have hρc := inst.req_le_card i
    have hqk : inst.req i + q.val < inst.k := by omega
    have hnotv : ¬ (embAuxRight inst (.type3 i q)).val < inst.m * inst.k := by
      simp only [embAuxRight]; omega
    have hsub : (embAuxRight inst (.type3 i q)).val - inst.m * inst.k =
        i.val * inst.k + (inst.req i + q.val) := by simp only [embAuxRight]; omega
    have hnotρ : ¬ inst.req i + q.val < inst.req i := by omega
    have hltc : inst.req i + q.val < (inst.permRounds i).card := by omega
    simp only [hnotv, ↓reduceDIte, hsub, mul_add_div_eq' hqk, mul_add_mod_eq' hqk, hi_div, he,
      ↓reduceIte, hnotρ, hltc, auxWeight_type3]
    push_cast; ring

private theorem maxTBHungarianInst_cost_eq_zero_of_not_emb {inst : MRMInstance} {D : ℕ}
    {δInt : Fin inst.n → ℕ → ℕ} {u v : Fin (maxTBHungarianSize inst)}
    (h : ¬ ∃ a : AuxLeft inst, ∃ b : AuxRight inst,
      auxEdge inst (a, b) = true ∧ embAuxLeft inst a = u ∧ embAuxRight inst b = v) :
    (maxTBHungarianInst inst D δInt).cost (u, v) = 0 := by
  dsimp only [maxTBHungarianInst]
  split_ifs with hk hu hmem hv hcompat hi_eq hqρ hqc
  · rfl
  · exfalso
    have hkpos : 0 < inst.k := Nat.pos_of_ne_zero hk
    set i : Fin inst.n := ⟨u.val / inst.k, Nat.div_lt_of_lt_mul (Nat.mul_comm inst.n inst.k ▸ hu)⟩
    set r : Fin inst.k := ⟨u.val % inst.k, Nat.mod_lt _ hkpos⟩
    set j : Fin inst.m := ⟨v.val / inst.k, Nat.div_lt_of_lt_mul (Nat.mul_comm inst.m inst.k ▸ hv)⟩
    set r' : Fin inst.k := ⟨v.val % inst.k, Nat.mod_lt _ hkpos⟩
    refine h ⟨⟨i, r, hmem⟩, .type1 j r', ?_, Fin.ext ?_, Fin.ext ?_⟩
    · simp only [auxEdge, hcompat.1, decide_true, hcompat.2, Bool.and_self]
    · simp only [embAuxLeft, i, r]; rw [Nat.mul_comm, Nat.div_add_mod]
    · simp only [embAuxRight, j, r']; rw [Nat.mul_comm, Nat.div_add_mod]
  · rfl
  · exfalso
    have hkpos : 0 < inst.k := Nat.pos_of_ne_zero hk
    set i : Fin inst.n := ⟨u.val / inst.k, Nat.div_lt_of_lt_mul (Nat.mul_comm inst.n inst.k ▸ hu)⟩
    set r : Fin inst.k := ⟨u.val % inst.k, Nat.mod_lt _ hkpos⟩
    set q := (v.val - inst.m * inst.k) % inst.k
    refine h ⟨⟨i, r, hmem⟩, .type2 i ⟨q, hqρ⟩, by simp [auxEdge], Fin.ext ?_, Fin.ext ?_⟩
    · simp only [embAuxLeft, i, r]; rw [Nat.mul_comm, Nat.div_add_mod]
    · simp only [embAuxRight, q]
      have hge : inst.m * inst.k ≤ v.val := not_lt.1 hv
      have hdm : inst.k * ((v.val - inst.m * inst.k) / inst.k) +
          (v.val - inst.m * inst.k) % inst.k = v.val - inst.m * inst.k :=
        Nat.div_add_mod (v.val - inst.m * inst.k) inst.k
      have hmul : i.val * inst.k = inst.k * ((v.val - inst.m * inst.k) / inst.k) := by
        change (u.val / inst.k) * inst.k = _
        rw [hi_eq, Nat.mul_comm]
      omega
  · exfalso
    have hkpos : 0 < inst.k := Nat.pos_of_ne_zero hk
    set i : Fin inst.n := ⟨u.val / inst.k, Nat.div_lt_of_lt_mul (Nat.mul_comm inst.n inst.k ▸ hu)⟩
    set r : Fin inst.k := ⟨u.val % inst.k, Nat.mod_lt _ hkpos⟩
    set q := (v.val - inst.m * inst.k) % inst.k
    refine h ⟨⟨i, r, hmem⟩, .type3 i ⟨q - inst.req i, by omega⟩,
      by simp [auxEdge], Fin.ext ?_, Fin.ext ?_⟩
    · simp only [embAuxLeft, i, r]; rw [Nat.mul_comm, Nat.div_add_mod]
    · simp only [embAuxRight, q]
      have hge : inst.m * inst.k ≤ v.val := not_lt.1 hv
      have hdm : inst.k * ((v.val - inst.m * inst.k) / inst.k) +
          (v.val - inst.m * inst.k) % inst.k = v.val - inst.m * inst.k :=
        Nat.div_add_mod (v.val - inst.m * inst.k) inst.k
      have hmul : i.val * inst.k = inst.k * ((v.val - inst.m * inst.k) / inst.k) := by
        change (u.val / inst.k) * inst.k = _
        rw [hi_eq, Nat.mul_comm]
      omega
  · rfl
  · rfl
  · rfl
  · rfl

/-- Extract the subgraph matching in `G'` from any matching `P` of `Fin N × Fin N`. -/
def hungarianToAuxMatching (inst : MRMInstance)
    (P : Finset (Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst))) :
    Finset (AuxLeft inst × AuxRight inst) :=
  univ.filter fun e => auxEdge inst e = true ∧ (embAuxLeft inst e.1, embAuxRight inst e.2) ∈ P

/-- Membership characterization for `hungarianToAuxMatching`. -/
theorem mem_hungarianToAuxMatching_iff (inst : MRMInstance)
    (P : Finset (Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst)))
    (e : AuxLeft inst × AuxRight inst) :
    e ∈ hungarianToAuxMatching inst P ↔
      auxEdge inst e = true ∧ (embAuxLeft inst e.1, embAuxRight inst e.2) ∈ P := by
  rw [hungarianToAuxMatching, mem_filter]
  exact and_iff_right (mem_univ e)

/-- Extracting the subgraph edges from any matching of `Fin N × Fin N` gives a valid matching
of the auxiliary graph `G'`. -/
theorem hungarianToAuxMatching_isMatching (inst : MRMInstance)
    {P : Finset (Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst))}
    (hP : IsMatching (fun _ => true) P) :
    IsMatching (auxEdge inst) (hungarianToAuxMatching inst P) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he; exact (mem_filter.1 he).2.1
  · intro a b₁ b₂ h₁ h₂
    exact embAuxRight_injective inst (hP.2.1 _ _ _ (mem_filter.1 h₁).2.2 (mem_filter.1 h₂).2.2)
  · intro a₁ a₂ b h₁ h₂
    exact embAuxLeft_injective inst (hP.2.2 _ _ _ (mem_filter.1 h₁).2.2 (mem_filter.1 h₂).2.2)

private theorem matchingCost_eq_neg_mul_auxMatchingWeight {inst : MRMInstance}
    {μ : BenefitFamily inst} {D : ℕ} {δInt : Fin inst.n → ℕ → ℕ}
    (hS : IsIntegerScaled inst μ D δInt)
    (P : Finset (Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst))) :
    ((matchingCost (maxTBHungarianInst inst D δInt).cost P : ℤ) : ℝ) =
      -(D : ℝ) * auxMatchingWeight inst μ (hungarianToAuxMatching inst P) := by
  classical
  set c : Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst) → ℤ :=
    (maxTBHungarianInst inst D δInt).cost
  let emb : AuxLeft inst × AuxRight inst →
      Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst) :=
    fun e => (embAuxLeft inst e.1, embAuxRight inst e.2)
  have hemb_inj : Function.Injective emb := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
    Prod.ext (embAuxLeft_injective inst (Prod.mk.inj h).1)
      (embAuxRight_injective inst (Prod.mk.inj h).2)
  let Preal := (hungarianToAuxMatching inst P).image emb
  have hsub : Preal ⊆ P := by
    intro p hp
    obtain ⟨e, he, rfl⟩ := mem_image.1 hp
    exact (mem_filter.1 he).2.2
  have hsplit : matchingCost c P = matchingCost c Preal := by
    dsimp only [matchingCost]
    refine (Finset.sum_subset hsub ?_).symm
    rintro ⟨u, v⟩ hpP hpNot
    refine maxTBHungarianInst_cost_eq_zero_of_not_emb ?_
    rintro ⟨a, b, hedge, rfl, rfl⟩
    exact hpNot (mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hedge, hpP⟩, rfl⟩)
  change ((matchingCost c P : ℤ) : ℝ) = _
  rw [hsplit]
  dsimp only [matchingCost, auxMatchingWeight, Preal]
  rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h), Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  exact maxTBHungarianInst_cost_emb hS e.1 e.2 (mem_filter.1 he).2.1

/-- **Correctness of Hungarian-based `AlgMaxTB-MRM`**: extracting the auxiliary matching from
`Cslib.Algorithms.Lean.MaxFlow.hungarian (maxTBHungarianInst inst D δInt).cost` yields an exact
maximum-weight matching of `G'`. -/
theorem hungarianMaxTB_isMaxWeightMatching (inst : MRMInstance) (μ : BenefitFamily inst)
    (D : ℕ) (δInt : Fin inst.n → ℕ → ℕ) (hS : IsIntegerScaled inst μ D δInt) :
    IsMaxWeightMatching inst μ
      (hungarianToAuxMatching inst (hungarian (maxTBHungarianInst inst D δInt).cost).matching) := by
  classical
  set H := maxTBHungarianInst inst D δInt
  set Pstar := (hungarian H.cost).matching
  have hPstar := (hungarian_correct H.cost).1
  refine ⟨hungarianToAuxMatching_isMatching inst hPstar.1.1, fun M hM => ?_⟩
  let emb : AuxLeft inst × AuxRight inst →
      Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst) :=
    fun e => (embAuxLeft inst e.1, embAuxRight inst e.2)
  have hemb_inj : Function.Injective emb := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h =>
    Prod.ext (embAuxLeft_injective inst (Prod.mk.inj h).1)
      (embAuxRight_injective inst (Prod.mk.inj h).2)
  let Preal := M.image emb
  have hPreal_match : IsMatching (fun _ => true) Preal := by
    refine ⟨fun _ _ => rfl, ?_, ?_⟩
    · intro u v₁ v₂ h1 h2
      obtain ⟨⟨a₁, b₁⟩, hm₁, he₁⟩ := mem_image.1 h1
      obtain ⟨⟨a₂, b₂⟩, hm₂, he₂⟩ := mem_image.1 h2
      have ha : a₁ = a₂ := embAuxLeft_injective inst
        ((Prod.mk.inj he₁).1.trans (Prod.mk.inj he₂).1.symm)
      have hb : b₁ = b₂ := hM.2.1 a₁ b₁ b₂ hm₁ (ha ▸ hm₂)
      rw [← (Prod.mk.inj he₁).2, ← (Prod.mk.inj he₂).2, hb]
    · intro u₁ u₂ v h1 h2
      obtain ⟨⟨a₁, b₁⟩, hm₁, he₁⟩ := mem_image.1 h1
      obtain ⟨⟨a₂, b₂⟩, hm₂, he₂⟩ := mem_image.1 h2
      have hb : b₁ = b₂ := embAuxRight_injective inst
        ((Prod.mk.inj he₁).2.trans (Prod.mk.inj he₂).2.symm)
      have ha : a₁ = a₂ := hM.2.2 a₁ a₂ b₁ hm₁ (hb ▸ hm₂)
      rw [← (Prod.mk.inj he₁).1, ← (Prod.mk.inj he₂).1, ha]
  let remL := univ \ matchedLeft Preal
  let remR := univ \ matchedRight Preal
  have hcardLR : remL.card = remR.card := by
    rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_sdiff_of_subset (subset_univ _),
      card_matchedLeft hPreal_match, card_matchedRight hPreal_match]
  let epad : remL ≃ remR := Finset.equivOfCardEq hcardLR
  let Ppad := remL.attach.image fun u => (u.1, (epad u).1)
  have hdisj : Disjoint Preal Ppad := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨u, _, rfl⟩ := mem_image.1 h2
    exact (mem_sdiff.1 u.2).2 (mem_image.2 ⟨(u.1, (epad u).1), h1, rfl⟩)
  let P := Preal ∪ Ppad
  have hP_pm : IsPerfectMatching (fun _ => true) P := by
    refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_, ?_⟩
    · intro u v₁ v₂ h1 h2
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · exact hPreal_match.2.1 u v₁ v₂ h1 h2
      · obtain ⟨w, _, hw⟩ := mem_image.1 h2
        exact absurd (mem_image.2 ⟨(u, v₁), h1, rfl⟩) ((Prod.mk.inj hw).1 ▸ (mem_sdiff.1 w.2).2)
      · obtain ⟨w, _, hw⟩ := mem_image.1 h1
        exact absurd (mem_image.2 ⟨(u, v₂), h2, rfl⟩) ((Prod.mk.inj hw).1 ▸ (mem_sdiff.1 w.2).2)
      · obtain ⟨w₁, _, hw₁⟩ := mem_image.1 h1
        obtain ⟨w₂, _, hw₂⟩ := mem_image.1 h2
        have hw : w₁ = w₂ := Subtype.ext ((Prod.mk.inj hw₁).1.trans (Prod.mk.inj hw₂).1.symm)
        rw [← (Prod.mk.inj hw₁).2, ← (Prod.mk.inj hw₂).2, hw]
    · intro u₁ u₂ v h1 h2
      rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
      · exact hPreal_match.2.2 u₁ u₂ v h1 h2
      · obtain ⟨w, _, hw⟩ := mem_image.1 h2
        exact absurd (mem_image.2 ⟨(u₁, v), h1, rfl⟩)
          ((Prod.mk.inj hw).2 ▸ (mem_sdiff.1 (epad w).2).2)
      · obtain ⟨w, _, hw⟩ := mem_image.1 h1
        exact absurd (mem_image.2 ⟨(u₂, v), h2, rfl⟩)
          ((Prod.mk.inj hw).2 ▸ (mem_sdiff.1 (epad w).2).2)
      · obtain ⟨w₁, _, hw₁⟩ := mem_image.1 h1
        obtain ⟨w₂, _, hw₂⟩ := mem_image.1 h2
        have hw : w₁ = w₂ := epad.injective (Subtype.ext
          ((Prod.mk.inj hw₁).2.trans (Prod.mk.inj hw₂).2.symm))
        rw [← (Prod.mk.inj hw₁).1, ← (Prod.mk.inj hw₂).1, hw]
    · ext u
      simp only [matchedLeft, mem_image, Prod.exists, mem_univ, iff_true]
      by_cases hu : u ∈ matchedLeft Preal
      · obtain ⟨⟨u', v⟩, hv, rfl⟩ := mem_image.1 hu
        exact ⟨u', v, mem_union_left _ hv, rfl⟩
      · exact ⟨u, (epad ⟨u, mem_sdiff.2 ⟨mem_univ _, hu⟩⟩).1,
          mem_union_right _
            (mem_image.2 ⟨⟨u, mem_sdiff.2 ⟨mem_univ _, hu⟩⟩, mem_attach _ _, rfl⟩),
          rfl⟩
    · ext v
      simp only [matchedRight, mem_image, Prod.exists, mem_univ, iff_true]
      by_cases hv : v ∈ matchedRight Preal
      · obtain ⟨⟨u, v'⟩, hu, rfl⟩ := mem_image.1 hv
        exact ⟨u, v', mem_union_left _ hu, rfl⟩
      · set w := epad.symm ⟨v, mem_sdiff.2 ⟨mem_univ _, hv⟩⟩
        have hweq : (epad w).1 = v := congrArg Subtype.val (epad.apply_symm_apply _)
        exact ⟨w.1, v, mem_union_right _
          (mem_image.2 ⟨w, mem_attach _ _, Prod.ext rfl hweq⟩), rfl⟩
  have hmin : matchingCost H.cost Pstar ≤ matchingCost H.cost P := hPstar.2 P hP_pm
  have hminR : ((matchingCost H.cost Pstar : ℤ) : ℝ) ≤ ((matchingCost H.cost P : ℤ) : ℝ) := by
    exact_mod_cast hmin
  have hP_le : ((matchingCost H.cost P : ℤ) : ℝ) ≤ -(D : ℝ) * auxMatchingWeight inst μ M := by
    have hsum : matchingCost H.cost P = matchingCost H.cost Preal + matchingCost H.cost Ppad := by
      dsimp only [matchingCost, P]
      exact Finset.sum_union hdisj
    have hpad_nonpos : matchingCost H.cost Ppad ≤ 0 :=
      Finset.sum_nonpos fun e _ => maxTBHungarianInst_cost_nonpos inst D δInt e
    have hPreal_eq : ((matchingCost H.cost Preal : ℤ) : ℝ) =
        -(D : ℝ) * auxMatchingWeight inst μ M := by
      let c : Fin (maxTBHungarianSize inst) × Fin (maxTBHungarianSize inst) → ℤ := H.cost
      change ((∑ e ∈ M.image emb, c e : ℤ) : ℝ) = _
      rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h), Int.cast_sum, auxMatchingWeight]
      dsimp only [matchingCost]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e he => maxTBHungarianInst_cost_emb hS e.1 e.2 (hM.1 e he)
    have hpadR : ((matchingCost H.cost Ppad : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hpad_nonpos
    rw [hsum, Int.cast_add, hPreal_eq]
    linarith
  have hstar_eq := matchingCost_eq_neg_mul_auxMatchingWeight hS Pstar
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hS.pos
  nlinarith

/-- **End-to-end optimality of Hungarian-based `AlgMaxTB-MRM`**: for any integer-scaled valid
benefit family `μ`, extracting a `k`-round matching from the Hungarian solution of
`maxTBHungarianInst` yields an exact optimal `MaxTB-MRM` solution (`IsOptimalMaxTB`). -/
theorem hungarianMaxTB_extract_optimal (inst : MRMInstance) (μ : BenefitFamily inst)
    (hvalid : ∀ i : Fin inst.n, IsValidBenefit (inst.req i) (μ i))
    (D : ℕ) (δInt : Fin inst.n → ℕ → ℕ) (hS : IsIntegerScaled inst μ D δInt) :
    IsOptimalMaxTB μ
      (extractMatching
        (hungarianToAuxMatching inst
          (hungarian (maxTBHungarianInst inst D δInt).cost).matching)
        (hungarianToAuxMatching_isMatching inst
          (hungarian_correct (maxTBHungarianInst inst D δInt).cost).1.1.1)) :=
  algMaxTBMRM_correct hvalid (hungarianMaxTB_isMaxWeightMatching inst μ D δInt hS)

/-- **Repaired Proposition 4.7 (`pro:time-algmaxtbmrm`, `main.tex:1164-1170, 2116-2154`)**:
For any `MRMInstance` and integer-scaled valid benefit family `μ` (`δ_i(ℓ) = δInt(i, ℓ) / D`),
`Cslib.Algorithms.WordRAM.Hungarian.assignmentProgram` solves `maxTBHungarianInst` within
`hungarianTime ((inst.n + inst.m) * inst.k) = O(k³ (n + m)³)` Word-RAM instructions (for any
word width `w` satisfying `Fits w (maxTBHungarianInst inst D δInt).wordBound`), returning the
assignment list whose decoded `k`-round matching is optimal for `MaxTB-MRM`. -/
theorem algMaxTBMRM_wordRAM_time (inst : MRMInstance) (μ : BenefitFamily inst)
    (hvalid : ∀ i : Fin inst.n, IsValidBenefit (inst.req i) (μ i))
    (D : ℕ) (δInt : Fin inst.n → ℕ → ℕ) (hS : IsIntegerScaled inst μ D δInt)
    {w : ℕ} (hw : Fits w (maxTBHungarianInst inst D δInt).wordBound) :
    ∃ steps,
      ExecutesList w assignmentProgram (.init (maxTBHungarianInst inst D δInt).encode)
        (maxTBHungarianInst inst D δInt).assignment steps ∧
      steps ≤ hungarianTime ((inst.n + inst.m) * inst.k) ∧
      IsOptimalMaxTB μ
        (extractMatching
          (hungarianToAuxMatching inst
            (hungarian (maxTBHungarianInst inst D δInt).cost).matching)
          (hungarianToAuxMatching_isMatching inst
            (hungarian_correct (maxTBHungarianInst inst D δInt).cost).1.1.1)) := by
  obtain ⟨steps, hexec, hle⟩ := executesList_assignment (maxTBHungarianInst inst D δInt) hw
  exact ⟨steps, hexec, hle, hungarianMaxTB_extract_optimal inst μ hvalid D δInt hS⟩

end Papers.arxiv_2211_17199
