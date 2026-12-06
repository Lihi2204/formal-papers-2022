module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Lucía Gómez Álvarez,
   "Automating Reasoning with Standpoint Logic via Nested Sequents", arXiv:2205.02749 (v1),
   https://arxiv.org/abs/2205.02749. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.CoNP
public import PaperLib.Computability.Complexity.ThreeSAT
public import Papers.arxiv_2205_02749.Semantics

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Insert

/-!
# Prefix-Free Unary Encoding and $\mathrm{coNP}$-Hardness Reduction for Standpoint Logic

Prefix-free unary bit-string encoding `encodeStandpointImplication` of standpoint implications
`StandpointImplication ℕ S` over a fixed finite standpoint alphabet `S`, structural length and
subformula atom bounds, and the polynomial-time many-one (Karp) reduction `threeSATToStandpoint`
from unsatisfiable 3-SAT (`Computability.threeSATLanguageᶜ`) to standpoint logic validity
(`standpointLogic ℕ star`), establishing unconditional $\mathrm{coNP}$-hardness of
`standpointLogic ℕ star` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_02749.standpointEquivFin`: canonical enumeration
  `S ≃ Fin (Fintype.card S)` without requiring a linear order on `S`.
- `Papers.arxiv_2205_02749.Formula.preorderTokens`,
  `Papers.arxiv_2205_02749.StandpointImplication.encodingTokens`,
  `Papers.arxiv_2205_02749.encodeStandpointImplication`: prefix-free unary bit-string encoding,
  exact token recovery (`nthUnaryToken_encodeStandpointImplication`), injectivity
  (`encodeStandpointImplication_injective`), AST-size and atom bounds, and identity poly-time
  computability (`standpointImplication_encode_id`).
- `Papers.arxiv_2205_02749.threeSATLitNeg`, `Papers.arxiv_2205_02749.threeSATNegClause`,
  `Papers.arxiv_2205_02749.threeSATToStandpoint`: syntactic negation-normal-form translation of
  3-SAT instances into standpoint implications with empty sharpening antecedents.
- `Papers.arxiv_2205_02749.threeSATToStandpoint_mem_standpointLogic_iff`,
  `Papers.arxiv_2205_02749.computableInPolyTime_threeSATToStandpoint`,
  `Papers.arxiv_2205_02749.polyTimeManyOneReducible_compl_threeSAT_standpointLogic`,
  `Papers.arxiv_2205_02749.polyTimeManyOneReducible_threeSAT_compl_standpointLogic`,
  `Papers.arxiv_2205_02749.isCoNPHard_standpointLogic`: semantic faithfulness, polynomial-time
  computability, Karp reduction from `threeSATLanguageᶜ`, and unconditional $\mathrm{coNP}$-hardness
  of `standpointLogic ℕ star`.

## Source correspondence

- `proof-search.tex` (Corollary 1, items 3--4, lines 354--367): syntactic input encoding and
  polynomial-time reduction from classical propositional validity (unsatisfiable 3-SAT) to
  validity in $\mathrm{SL}_{\mathcal{V}}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

open Computability

/-! ### Section 1: Prefix-Free Unary Token Encoding -/

/-- Canonical noncomputable enumeration `S ≃ Fin (Fintype.card S)` for a finite standpoint
alphabet `S`. -/
noncomputable def standpointEquivFin (S : Type) [Fintype S] : S ≃ Fin (Fintype.card S) := by
  classical exact Fintype.equivFin S

lemma standpointEquivFin_def (S : Type) [Fintype S] :
    standpointEquivFin S = by classical exact Fintype.equivFin S := by
  rfl

namespace Formula

/-- Preorder token stream `(tag, payload)` of a formula `φ : Formula ℕ S` under enumeration
`eS : S ≃ Fin k`, emitting `2 * φ.astSize` natural numbers. -/
def preorderTokens {S : Type*} {k : ℕ} (eS : S ≃ Fin k) : Formula ℕ S → List ℕ
  | .atom p => [0, p]
  | .negAtom p => [1, p]
  | .or φ ψ => [2, 0] ++ φ.preorderTokens eS ++ ψ.preorderTokens eS
  | .and φ ψ => [3, 0] ++ φ.preorderTokens eS ++ ψ.preorderTokens eS
  | .box s φ => [4, (eS s).1] ++ φ.preorderTokens eS
  | .dia s φ => [5, (eS s).1] ++ φ.preorderTokens eS

lemma preorderTokens_def {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (φ : Formula ℕ S) :
    φ.preorderTokens eS = match φ with
      | .atom p => [0, p]
      | .negAtom p => [1, p]
      | .or a b => [2, 0] ++ a.preorderTokens eS ++ b.preorderTokens eS
      | .and a b => [3, 0] ++ a.preorderTokens eS ++ b.preorderTokens eS
      | .box s a => [4, (eS s).1] ++ a.preorderTokens eS
      | .dia s a => [5, (eS s).1] ++ a.preorderTokens eS := by
  cases φ <;> rfl

@[simp, grind =] lemma preorderTokens_atom {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (p : ℕ) :
    (atom p : Formula ℕ S).preorderTokens eS = [0, p] := by rfl
@[simp, grind =] lemma preorderTokens_negAtom {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (p : ℕ) :
    (negAtom p : Formula ℕ S).preorderTokens eS = [1, p] := by rfl
@[simp, grind =] lemma preorderTokens_or {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (φ ψ : Formula ℕ S) :
    (or φ ψ).preorderTokens eS = [2, 0] ++ φ.preorderTokens eS ++ ψ.preorderTokens eS := by rfl
@[simp, grind =] lemma preorderTokens_and {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (φ ψ : Formula ℕ S) :
    (and φ ψ).preorderTokens eS = [3, 0] ++ φ.preorderTokens eS ++ ψ.preorderTokens eS := by rfl
@[simp, grind =] lemma preorderTokens_box {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (s : S) (φ : Formula ℕ S) :
    (box s φ).preorderTokens eS = [4, (eS s).1] ++ φ.preorderTokens eS := by rfl
@[simp, grind =] lemma preorderTokens_dia {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (s : S) (φ : Formula ℕ S) :
    (dia s φ).preorderTokens eS = [5, (eS s).1] ++ φ.preorderTokens eS := by rfl

/-- `φ.preorderTokens eS` has exact length `2 * φ.astSize`. -/
@[simp, grind =]
theorem length_preorderTokens {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (φ : Formula ℕ S) :
    (φ.preorderTokens eS).length = 2 * φ.astSize := by
  induction φ with
  | atom _ | negAtom _ => simp
  | or _ _ ih₁ ih₂ => simp only [preorderTokens_or, List.length_append, List.length_cons,
      List.length_nil, astSize_or, ih₁, ih₂]; omega
  | and _ _ ih₁ ih₂ => simp only [preorderTokens_and, List.length_append, List.length_cons,
      List.length_nil, astSize_and, ih₁, ih₂]; omega
  | box _ _ ih => simp only [preorderTokens_box, List.length_append, List.length_cons,
      List.length_nil, astSize_box, ih]; omega
  | dia _ _ ih => simp only [preorderTokens_dia, List.length_append, List.length_cons,
      List.length_nil, astSize_dia, ih]; omega

private lemma preorderTokens_prefix_inj {S : Type*} {k : ℕ} (eS : S ≃ Fin k) :
    ∀ (φ₁ φ₂ : Formula ℕ S) (r₁ r₂ : List ℕ),
      φ₁.preorderTokens eS ++ r₁ = φ₂.preorderTokens eS ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | atom p₁ =>
    intro φ₂ r₁ r₂ h
    rcases φ₂ with p₂ | p₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨s₂, a₂⟩ | ⟨s₂, a₂⟩ <;>
      simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
        preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at h
    · exact ⟨congrArg atom h.2.1, h.2.2⟩
    all_goals exact absurd h.1 (by omega)
  | negAtom p₁ =>
    intro φ₂ r₁ r₂ h
    rcases φ₂ with p₂ | p₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨s₂, a₂⟩ | ⟨s₂, a₂⟩ <;>
      simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
        preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at h
    · exact absurd h.1 (by omega)
    · exact ⟨congrArg negAtom h.2.1, h.2.2⟩
    all_goals exact absurd h.1 (by omega)
  | or a₁ b₁ iha ihb =>
    intro φ₂ r₁ r₂ h
    rcases φ₂ with p₂ | p₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨s₂, a₂⟩ | ⟨s₂, a₂⟩ <;>
      simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
        preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at h
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · obtain ⟨rfl, h1⟩ := iha _ _ _ h.2.2
      obtain ⟨rfl, rfl⟩ := ihb _ _ _ h1
      exact ⟨rfl, rfl⟩
    all_goals exact absurd h.1 (by omega)
  | and a₁ b₁ iha ihb =>
    intro φ₂ r₁ r₂ h
    rcases φ₂ with p₂ | p₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨s₂, a₂⟩ | ⟨s₂, a₂⟩ <;>
      simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
        preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at h
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · obtain ⟨rfl, h1⟩ := iha _ _ _ h.2.2
      obtain ⟨rfl, rfl⟩ := ihb _ _ _ h1
      exact ⟨rfl, rfl⟩
    all_goals exact absurd h.1 (by omega)
  | box s₁ a₁ ih =>
    intro φ₂ r₁ r₂ h
    rcases φ₂ with p₂ | p₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨s₂, a₂⟩ | ⟨s₂, a₂⟩ <;>
      simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
        preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at h
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · obtain ⟨_, hs, ha⟩ := h
      have hs' : s₁ = s₂ := eS.injective (Fin.ext hs)
      obtain ⟨rfl, rfl⟩ := ih _ _ _ ha
      exact ⟨congrArg (fun s ↦ box s a₁) hs', rfl⟩
    · exact absurd h.1 (by omega)
  | dia s₁ a₁ ih =>
    intro φ₂ r₁ r₂ h
    rcases φ₂ with p₂ | p₂ | ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩ | ⟨s₂, a₂⟩ | ⟨s₂, a₂⟩ <;>
      simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
        preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
        List.nil_append, List.append_assoc, List.cons.injEq] at h
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · exact absurd h.1 (by omega)
    · obtain ⟨_, hs, ha⟩ := h
      have hs' : s₁ = s₂ := eS.injective (Fin.ext hs)
      obtain ⟨rfl, rfl⟩ := ih _ _ _ ha
      exact ⟨congrArg (fun s ↦ dia s a₁) hs', rfl⟩

private lemma mem_preorderTokens_of_isSubformula {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    {φ : Formula ℕ S} {p : ℕ}
    (hp : IsSubformula (.atom p) φ ∨ IsSubformula (.negAtom p) φ) :
    p ∈ φ.preorderTokens eS := by
  have haux : ∀ {ψ φ : Formula ℕ S}, IsSubformula ψ φ →
      (∀ t ∈ ψ.preorderTokens eS, t ∈ φ.preorderTokens eS) := by
    intro ψ φ hsub
    induction hsub with
    | refl => intro _ ht; exact ht
    | orLeft _ ih => intro t ht; simp [ih t ht]
    | orRight _ ih => intro t ht; simp [ih t ht]
    | andLeft _ ih => intro t ht; simp [ih t ht]
    | andRight _ ih => intro t ht; simp [ih t ht]
    | boxSub _ _ ih => intro t ht; simp [ih t ht]
    | diaSub _ _ ih => intro t ht; simp [ih t ht]
  rcases hp with h | h
  · exact haux h p (by simp)
  · exact haux h p (by simp)

end Formula

namespace StandpointImplication

/-- Incidence vector of length `Fintype.card S * Fintype.card S` (`0`/`1` entries) encoding the
antecedent sharpening set `Γ : Finset (Sharpening S)` under `standpointEquivFin S`. -/
noncomputable def antecedentTokens {S : Type} [Fintype S]
    (Γ : Finset (Sharpening S)) : List ℕ := by
  classical
  exact (List.range (Fintype.card S * Fintype.card S)).map fun idx ↦
    if h : idx / Fintype.card S < Fintype.card S then
      if h' : idx % Fintype.card S < Fintype.card S then
        if (⟨(standpointEquivFin S).symm ⟨idx / Fintype.card S, h⟩,
            (standpointEquivFin S).symm ⟨idx % Fintype.card S, h'⟩⟩ : Sharpening S) ∈ Γ
        then 1 else 0
      else 0
    else 0

lemma antecedentTokens_def {S : Type} [Fintype S] (Γ : Finset (Sharpening S)) :
    antecedentTokens Γ = by
      classical
      exact (List.range (Fintype.card S * Fintype.card S)).map fun idx ↦
        if h : idx / Fintype.card S < Fintype.card S then
          if h' : idx % Fintype.card S < Fintype.card S then
            if (⟨(standpointEquivFin S).symm ⟨idx / Fintype.card S, h⟩,
                (standpointEquivFin S).symm ⟨idx % Fintype.card S, h'⟩⟩ : Sharpening S) ∈ Γ
            then 1 else 0
          else 0
        else 0 := by
  rfl

@[simp, grind =]
lemma length_antecedentTokens {S : Type} [Fintype S] (Γ : Finset (Sharpening S)) :
    (antecedentTokens Γ).length = Fintype.card S * Fintype.card S := by
  rw [antecedentTokens_def, List.length_map, List.length_range]

/-- Flattened unary token list for `I : StandpointImplication ℕ S`: a `k × k` antecedent incidence
vector (`0`/`1`), followed by `I.succedent.astSize`, followed by `I.succedent.preorderTokens eS`.
-/
noncomputable def encodingTokens {S : Type} [Fintype S] (I : StandpointImplication ℕ S) : List ℕ :=
  antecedentTokens I.antecedent ++ [I.succedent.astSize] ++
    I.succedent.preorderTokens (standpointEquivFin S)

lemma encodingTokens_def {S : Type} [Fintype S] (I : StandpointImplication ℕ S) :
    I.encodingTokens =
      antecedentTokens I.antecedent ++ [I.succedent.astSize] ++
        I.succedent.preorderTokens (standpointEquivFin S) := by rfl

@[simp]
lemma length_encodingTokens {S : Type} [Fintype S] (I : StandpointImplication ℕ S) :
    I.encodingTokens.length = Fintype.card S * Fintype.card S + 1 + 2 * I.succedent.astSize := by
  simp only [encodingTokens_def, List.length_append, length_antecedentTokens,
    List.length_singleton, Formula.length_preorderTokens]

end StandpointImplication

/-- Canonical prefix-free unary bit-string encoding of `I : StandpointImplication ℕ S`. -/
@[expose] noncomputable def encodeStandpointImplication (S : Type) [Fintype S]
    (I : StandpointImplication ℕ S) : List Bool :=
  I.encodingTokens.flatMap encodeUnaryNat

lemma encodeStandpointImplication_def (S : Type) [Fintype S] (I : StandpointImplication ℕ S) :
    encodeStandpointImplication S I = I.encodingTokens.flatMap encodeUnaryNat := by rfl

/-- Exact recovery of the `r`-th unary token of `encodeStandpointImplication S I`. -/
@[simp, grind =]
theorem nthUnaryToken_encodeStandpointImplication (S : Type) [Fintype S]
    (I : StandpointImplication ℕ S) (r : ℕ) :
    nthUnaryToken (encodeStandpointImplication S I) r = I.encodingTokens.getD r 0 := by
  rw [encodeStandpointImplication_def S I, nthUnaryToken_flatMap_encodeUnaryNat]

private lemma flatMap_encodeUnaryNat_inj : Function.Injective (List.flatMap encodeUnaryNat) := by
  intro ts₁
  induction ts₁ with
  | nil =>
    intro ts₂ h
    cases ts₂ with
    | nil => rfl
    | cons k _ =>
      simp only [List.flatMap_nil, List.flatMap_cons] at h
      exact absurd h.symm (List.append_ne_nil_of_left_ne_nil (encodeUnaryNat_ne_nil k) _)
  | cons k₁ ts₁ ih =>
    intro ts₂ h
    cases ts₂ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil] at h
      exact absurd h (List.append_ne_nil_of_left_ne_nil (encodeUnaryNat_ne_nil k₁) _)
    | cons k₂ ts₂ =>
      simp only [List.flatMap_cons] at h
      have hd := congrArg decodeUnaryNat h
      simp only [decodeUnaryNat_encodeUnaryNat_append, Option.some.injEq, Prod.mk.injEq] at hd
      rw [hd.1, ih hd.2]

private lemma length_flatMap_encodeUnaryNat (ts : List ℕ) :
    (ts.flatMap encodeUnaryNat).length = ts.length + ts.sum := by
  induction ts with
  | nil => simp
  | cons k ts ih =>
    simp only [List.flatMap_cons, List.length_append, length_encodeUnaryNat, List.length_cons,
      List.sum_cons, ih]
    omega

private lemma le_sum_of_mem_nat {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

private lemma getD_antecedentTokens {S : Type} [Fintype S]
    (Γ : Finset (Sharpening S)) (γ : Sharpening S) :
    (StandpointImplication.antecedentTokens Γ).getD
      ((standpointEquivFin S γ.lhs).1 * Fintype.card S + (standpointEquivFin S γ.rhs).1) 0 =
      by classical exact if γ ∈ Γ then 1 else 0 := by
  classical
  let k := Fintype.card S
  let eS := standpointEquivFin S
  let i := (eS γ.lhs).1
  let j := (eS γ.rhs).1
  have hi : i < k := (eS γ.lhs).2
  have hj : j < k := (eS γ.rhs).2
  have hidx : i * k + j < k * k := by
    calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
      _ = (i + 1) * k := by rw [Nat.succ_mul]
      _ ≤ k * k := Nat.mul_le_mul_right k hi
  have hdiv : (i * k + j) / k = i := by
    rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * k + j) % k = j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  change (StandpointImplication.antecedentTokens Γ).getD (i * k + j) 0 = if γ ∈ Γ then 1 else 0
  rw [StandpointImplication.antecedentTokens_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hidx]
  simp only [Option.map_some, Option.getD_some, show Fintype.card S = k from rfl, hdiv, hmod,
    hi, hj, ↓reduceDIte]
  have hγ : (⟨eS.symm ⟨i, hi⟩, eS.symm ⟨j, hj⟩⟩ : Sharpening S) = γ := by
    ext <;> simp [eS, i, j]
  rw [hγ]

/-- `encodeStandpointImplication S` is injective on `StandpointImplication ℕ S`. -/
theorem encodeStandpointImplication_injective (S : Type) [Fintype S] :
    Function.Injective (encodeStandpointImplication S) := by
  intro I₁ I₂ heq
  have htok : I₁.encodingTokens = I₂.encodingTokens := flatMap_encodeUnaryNat_inj heq
  let k := Fintype.card S
  let eS := standpointEquivFin S
  have hant : I₁.antecedent = I₂.antecedent := by
    ext γ
    classical
    let idx := (eS γ.lhs).1 * k + (eS γ.rhs).1
    have hidx : idx < k * k := by
      have hi : (eS γ.lhs).1 < k := (eS γ.lhs).2
      have hj : (eS γ.rhs).1 < k := (eS γ.rhs).2
      calc (eS γ.lhs).1 * k + (eS γ.rhs).1 < (eS γ.lhs).1 * k + k := Nat.add_lt_add_left hj _
        _ = ((eS γ.lhs).1 + 1) * k := by rw [Nat.succ_mul]
        _ ≤ k * k := Nat.mul_le_mul_right k hi
    have hget := congrArg (fun l : List ℕ ↦ l.getD idx 0) htok
    have hget_eq : ∀ I : StandpointImplication ℕ S,
        I.encodingTokens.getD idx 0 = if γ ∈ I.antecedent then 1 else 0 := fun I ↦ by
      rw [StandpointImplication.encodingTokens_def, List.append_assoc,
        List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa [StandpointImplication.length_antecedentTokens]
          using hidx),
        ← List.getD_eq_getElem?_getD]
      exact getD_antecedentTokens I.antecedent γ
    rw [hget_eq I₁, hget_eq I₂] at hget
    simpa using congrArg (· = 1) hget
  have hsuc : I₁.succedent = I₂.succedent := by
    have hdrop := congrArg (List.drop (k * k + 1)) htok
    have hdrop_eq : ∀ I : StandpointImplication ℕ S,
        I.encodingTokens.drop (k * k + 1) = I.succedent.preorderTokens eS := fun I ↦ by
      rw [StandpointImplication.encodingTokens_def]
      have hlen :
          (StandpointImplication.antecedentTokens I.antecedent ++ [I.succedent.astSize]).length =
            k * k + 1 := by
        simp [k]
      rw [← hlen, List.drop_left]
    rw [hdrop_eq, hdrop_eq] at hdrop
    have hpre := Formula.preorderTokens_prefix_inj eS I₁.succedent I₂.succedent [] [] (by simpa)
    exact hpre.1
  exact StandpointImplication.ext hant hsuc

/-- Lower bound `k * k + 1 + 2 * astSize ≤ length` on `encodeStandpointImplication S I`. -/
theorem le_length_encodeStandpointImplication (S : Type) [Fintype S]
    (I : StandpointImplication ℕ S) :
    Fintype.card S * Fintype.card S + 1 + 2 * I.succedent.astSize ≤
      (encodeStandpointImplication S I).length := by
  rw [encodeStandpointImplication_def S I, length_flatMap_encodeUnaryNat,
    StandpointImplication.length_encodingTokens]
  omega

/-- Lower bound `I.succedent.astSize ≤ (encodeStandpointImplication S I).length`. -/
theorem astSize_le_length_encodeStandpointImplication (S : Type) [Fintype S]
    (I : StandpointImplication ℕ S) :
    I.succedent.astSize ≤ (encodeStandpointImplication S I).length := by
  exact (by omega : I.succedent.astSize ≤
    Fintype.card S * Fintype.card S + 1 + 2 * I.succedent.astSize).trans
    (le_length_encodeStandpointImplication S I)

/-- Every propositional atom `p` occurring in `I.succedent` satisfies
`p ≤ (encodeStandpointImplication S I).length`. -/
theorem atom_le_length_encodeStandpointImplication {S : Type} [Fintype S]
    {I : StandpointImplication ℕ S} {p : ℕ}
    (hp : Formula.IsSubformula (.atom p) I.succedent ∨
      Formula.IsSubformula (.negAtom p) I.succedent) :
    p ≤ (encodeStandpointImplication S I).length := by
  have hmem_pre : p ∈ I.succedent.preorderTokens (standpointEquivFin S) :=
    Formula.mem_preorderTokens_of_isSubformula (standpointEquivFin S) hp
  have hmem_enc : p ∈ I.encodingTokens := by
    rw [StandpointImplication.encodingTokens_def]
    exact List.mem_append_right _ hmem_pre
  rw [encodeStandpointImplication_def, length_flatMap_encodeUnaryNat]
  exact (le_sum_of_mem_nat hmem_enc).trans (Nat.le_add_left _ _)

/-- Viewing `encodeStandpointImplication S I` directly as a bit-string is computable in
polynomial time. -/
theorem standpointImplication_encode_id (S : Type) [Fintype S] :
    ComputableInPolyTime (encodeStandpointImplication S) (id : List Bool → List Bool)
      (encodeStandpointImplication S) := by
  exact (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

/-! ### Section 2: Polynomial-Time Karp Reduction from Unsatisfiable 3-SAT -/

/-- Negated literal formula in negation normal form corresponding to a 3-SAT literal `l`:
a positive literal `(v, true)` maps to `.negAtom v.1`, and `(v, false)` maps to `.atom v.1`. -/
def threeSATLitNeg {S : Type*} {n : ℕ} (l : ThreeSATLiteral n) : Formula ℕ S :=
  if l.2 then .negAtom l.1.1 else .atom l.1.1

lemma threeSATLitNeg_def {S : Type*} {n : ℕ} (l : ThreeSATLiteral n) :
    (threeSATLitNeg l : Formula ℕ S) = if l.2 then .negAtom l.1.1 else .atom l.1.1 := by
  rfl

/-- Negated 3-SAT clause in negation normal form: the conjunction of the negations of its three
literals. -/
def threeSATNegClause {S : Type*} {n : ℕ} (c : ThreeSATClause n) : Formula ℕ S :=
  .and (threeSATLitNeg c.1) (.and (threeSATLitNeg c.2.1) (threeSATLitNeg c.2.2))

lemma threeSATNegClause_def {S : Type*} {n : ℕ} (c : ThreeSATClause n) :
    (threeSATNegClause c : Formula ℕ S) =
      .and (threeSATLitNeg c.1) (.and (threeSATLitNeg c.2.1) (threeSATLitNeg c.2.2)) := by
  rfl

/-- Syntactic reduction mapping a 3-SAT instance `Φ` to the standpoint implication
`∅ ⊢ ⋁_{c ∈ Φ.clauses} ¬c` (with fallback `botOf 0` when `Φ.clauses = []`), valid in standpoint
logic if and only if `Φ` is unsatisfiable. -/
def threeSATToStandpoint {S : Type*} (Φ : ThreeSATInstance) : StandpointImplication ℕ S :=
  ⟨∅, Formula.disjListOf 0 (Φ.clauses.map threeSATNegClause)⟩

lemma threeSATToStandpoint_def {S : Type*} (Φ : ThreeSATInstance) :
    (threeSATToStandpoint Φ : StandpointImplication ℕ S) =
      ⟨∅, Formula.disjListOf 0 (Φ.clauses.map threeSATNegClause)⟩ := by
  rfl

@[simp, grind =]
lemma threeSATToStandpoint_antecedent {S : Type*} (Φ : ThreeSATInstance) :
    (threeSATToStandpoint (S := S) Φ).antecedent = ∅ := by
  rfl

@[simp, grind =]
lemma threeSATToStandpoint_succedent {S : Type*} (Φ : ThreeSATInstance) :
    (threeSATToStandpoint (S := S) Φ).succedent =
      Formula.disjListOf 0 (Φ.clauses.map threeSATNegClause) := by
  rfl

private lemma satisfies_threeSATLitNeg_iff {S : Type*} {star : S} {Ω : Type*} {n : ℕ}
    (l : ThreeSATLiteral n) (M : StandpointModel ℕ S star Ω) (π : Ω) :
    (threeSATLitNeg (S := S) l).Satisfies M π ↔
      (if l.2 then π ∉ M.val l.1.1 else π ∈ M.val l.1.1) := by
  rw [threeSATLitNeg_def]
  cases l.2 <;> simp

private lemma satisfies_threeSATNegClause_iff {S : Type*} {star : S} {Ω : Type*} {n : ℕ}
    (c : ThreeSATClause n) (M : StandpointModel ℕ S star Ω) (π : Ω)
    (τ : Fin n → Bool) (hτ : ∀ v : Fin n, τ v = true ↔ π ∈ M.val v.1) :
    (threeSATNegClause (S := S) c).Satisfies M π ↔ ¬ c.Satisfies τ := by
  have hlit : ∀ l : ThreeSATLiteral n,
      (threeSATLitNeg (S := S) l).Satisfies M π ↔ τ l.1 ≠ l.2 := by
    intro ⟨v, b⟩
    rw [satisfies_threeSATLitNeg_iff]
    dsimp only
    cases b
    · simp [← hτ v]
    · simp [← hτ v]
  rw [threeSATNegClause_def, Formula.satisfies_and, Formula.satisfies_and,
    hlit c.1, hlit c.2.1, hlit c.2.2, ThreeSATClause.satisfies_iff]
  tauto

/-- Semantic faithfulness of `threeSATToStandpoint`: for any standpoint alphabet `S` and universal
standpoint `star : S`, `threeSATToStandpoint Φ` is valid in `standpointLogic ℕ star` if and only if
`Φ` is unsatisfiable (`Φ ∈ threeSATLanguageᶜ`). -/
theorem threeSATToStandpoint_mem_standpointLogic_iff {S : Type*} (star : S)
    (Φ : ThreeSATInstance) :
    threeSATToStandpoint Φ ∈ standpointLogic ℕ star ↔ Φ ∈ threeSATLanguageᶜ := by
  rw [mem_standpointLogic_iff, StandpointImplication.valid_iff,
    StandpointImplication.validUniv_iff, Set.mem_compl_iff, mem_threeSATLanguage_iff,
    ThreeSATInstance.isSatisfiable_iff]
  constructor
  · intro hValid ⟨τ, hτ⟩
    let M : StandpointModel ℕ S star Unit :=
      { standpoints := fun _ ↦ Set.univ
        val := fun p ↦ {u | ∃ hp : p < Φ.numVars, τ ⟨p, hp⟩ = true}
        standpoints_nonempty := fun _ ↦ ⟨(), Set.mem_univ ()⟩
        universal_eq_univ := rfl }
    have hAnt : M.SatisfiesAntecedent (threeSATToStandpoint (S := S) Φ).antecedent := by
      intro γ hγ
      exact (Finset.notMem_empty γ hγ).elim
    have hSat := hValid Unit M () hAnt
    simp only [threeSATToStandpoint_succedent, Formula.satisfies_disjListOf, List.mem_map] at hSat
    rcases hSat with ⟨_, ⟨c, hc, rfl⟩, hcSat⟩
    have hval : ∀ v : Fin Φ.numVars, τ v = true ↔ () ∈ M.val v.1 := fun v ↦
      ⟨fun hv ↦ ⟨v.2, hv⟩, fun ⟨_, hv⟩ ↦ hv⟩
    exact (satisfies_threeSATNegClause_iff c M () τ hval).mp hcSat (hτ c hc)
  · intro hUnsat Ω M π _
    classical
    let τ : Fin Φ.numVars → Bool := fun v ↦ decide (π ∈ M.val v.1)
    have hval : ∀ v : Fin Φ.numVars, τ v = true ↔ π ∈ M.val v.1 := fun v ↦ by
      simp [τ]
    have hex : ∃ c ∈ Φ.clauses, ¬ c.Satisfies τ := by
      by_contra hall
      push Not at hall
      exact hUnsat ⟨τ, hall⟩
    rcases hex with ⟨c, hc, hnc⟩
    simp only [threeSATToStandpoint_succedent, Formula.satisfies_disjListOf, List.mem_map]
    exact ⟨threeSATNegClause c, ⟨c, hc, rfl⟩,
      (satisfies_threeSATNegClause_iff c M π τ hval).mpr hnc⟩

/-! ### Section 3: Polynomial-Time Computability and Unconditional $\mathrm{coNP}$-Hardness -/

private lemma astSize_threeSATNegClause {S : Type*} {n : ℕ} (c : ThreeSATClause n) :
    (threeSATNegClause (S := S) c).astSize = 5 := by
  have hlit : ∀ l : ThreeSATLiteral n, (threeSATLitNeg (S := S) l).astSize = 1 := fun l ↦ by
    rw [threeSATLitNeg_def]; cases l.2 <;> rfl
  simp [threeSATNegClause_def, hlit]

private lemma astSize_disjListOf_five {S : Type*} :
    ∀ {L : List (Formula ℕ S)}, L ≠ [] → (∀ φ ∈ L, φ.astSize = 5) →
      (Formula.disjListOf 0 L).astSize = 6 * L.length - 1
  | [], hne, _ => (hne rfl).elim
  | [φ], _, h5 => by
    simp [h5 φ (List.mem_cons_self ..)]
  | φ :: ψ :: rest, _, h5 => by
    have hrec := astSize_disjListOf_five (L := ψ :: rest) (List.cons_ne_nil _ _)
      (fun χ hχ ↦ h5 χ (List.mem_cons_of_mem _ hχ))
    have hφ : φ.astSize = 5 := h5 φ (List.mem_cons_self ..)
    have hlen : 1 ≤ (ψ :: rest).length := by simp
    simp only [Formula.disjListOf_cons_cons, Formula.astSize_or, hφ, hrec, List.length_cons]
    omega

private lemma preorderTokens_disjListOf_of_ne_nil {S : Type*} {k : ℕ} (eS : S ≃ Fin k) :
    ∀ {L : List (Formula ℕ S)}, L ≠ [] →
      (Formula.disjListOf 0 L).preorderTokens eS =
        (List.range L.length).flatMap fun j ↦
          (if j + 1 < L.length then [2, 0] else []) ++
            (L[j]?.map (Formula.preorderTokens eS)).getD []
  | [], hne => (hne rfl).elim
  | [φ], _ => by simp
  | φ :: ψ :: rest, _ => by
    have hrec := preorderTokens_disjListOf_of_ne_nil eS (L := ψ :: rest) (List.cons_ne_nil _ _)
    rw [Formula.disjListOf_cons_cons, Formula.preorderTokens_or, hrec]
    have hr : List.range ((φ :: ψ :: rest).length) =
        0 :: (List.range (ψ :: rest).length).map Nat.succ := by
      simp [List.range_succ_eq_map]
    rw [hr, List.flatMap_cons, List.flatMap_map]
    have h0 : 0 + 1 < (φ :: ψ :: rest).length := by simp
    simp only [h0, ↓reduceIte, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.append_assoc]
    congr 2
    refine List.flatMap_congr fun i _ ↦ ?_
    simp

private lemma preorderTokens_threeSATNegClause {S : Type*} {k : ℕ} (eS : S ≃ Fin k) {n : ℕ}
    (c : ThreeSATClause n) :
    (threeSATNegClause (S := S) c).preorderTokens eS =
      [3, 0, cond c.1.2 1 0, c.1.1.1,
       3, 0, cond c.2.1.2 1 0, c.2.1.1.1,
       cond c.2.2.2 1 0, c.2.2.1.1] := by
  have hlit : ∀ l : ThreeSATLiteral n,
      (threeSATLitNeg (S := S) l).preorderTokens eS = [cond l.2 1 0, l.1.1] := fun l ↦ by
    rw [threeSATLitNeg_def]; cases l.2 <;> rfl
  simp [threeSATNegClause_def, hlit]

private lemma flatMap_replicate_zero_encodeUnaryNat (m : ℕ) :
    (List.replicate m 0).flatMap encodeUnaryNat = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, List.replicate_succ]
    rfl

private lemma encodingTokens_empty_antecedent {S : Type} [Fintype S] (φ : Formula ℕ S) :
    (⟨∅, φ⟩ : StandpointImplication ℕ S).encodingTokens =
      List.replicate (Fintype.card S * Fintype.card S) 0 ++ [φ.astSize] ++
        φ.preorderTokens (standpointEquivFin S) := by
  rw [StandpointImplication.encodingTokens_def]
  have hant : StandpointImplication.antecedentTokens (∅ : Finset (Sharpening S)) =
      List.replicate (Fintype.card S * Fintype.card S) 0 := by
    rw [StandpointImplication.antecedentTokens_def]
    refine List.ext_getElem (by simp) fun idx hidx _ ↦ ?_
    simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
    split_ifs with h1 h2 h3
    · exact (Finset.notMem_empty _ h3).elim
    all_goals rfl
  rw [hant]

section PolyTimeHelpers
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end PolyTimeHelpers

/-- The syntactic reduction `threeSATToStandpoint` from `ThreeSATInstance` to
`StandpointImplication ℕ S` is computable in polynomial time for every finite standpoint alphabet
`S`. -/
theorem computableInPolyTime_threeSATToStandpoint (S : Type) [Fintype S] :
    ComputableInPolyTime encodeThreeSAT (encodeStandpointImplication S)
      (threeSATToStandpoint (S := S)) := by
  let eid := (id : List Bool → List Bool)
  let k := Fintype.card S
  let antBits : List Bool := List.replicate (k * k) false
  let emptyBits : List Bool := antBits ++ ([3, 3, 0, 0, 0, 1, 0].flatMap encodeUnaryNat)
  let orBits : List Bool := [2, 0].flatMap encodeUnaryNat
  let andBits : List Bool := [3, 0].flatMap encodeUnaryNat
  have hm := computableInPolyTime_numClauses_threeSAT
  have hsizeBits : ComputableInPolyTime encodeThreeSAT eid
      (fun Φ ↦ encodeUnaryNat (6 * Φ.clauses.length - 1)) :=
    (psub (pmul (pconst 6) hm) (pconst 1)).comp computableInPolyTime_encodeUnaryNat
  have horPre := ComputableInPolyTime.ite
    (plt (padd psnd (pconst 1)) (pfst.comp hm)) (pconst (eb := eid) orBits) (pconst (eb := eid) [])
  have hp1 := ComputableInPolyTime.ite computableInPolyTime_clauseLit1Pol
    (pconst (eb := eid) (encodeUnaryNat 1)) (pconst (eb := eid) (encodeUnaryNat 0))
  have hv1 := computableInPolyTime_clauseLit1Var.comp computableInPolyTime_encodeUnaryNat
  have hp2 := ComputableInPolyTime.ite computableInPolyTime_clauseLit2Pol
    (pconst (eb := eid) (encodeUnaryNat 1)) (pconst (eb := eid) (encodeUnaryNat 0))
  have hv2 := computableInPolyTime_clauseLit2Var.comp computableInPolyTime_encodeUnaryNat
  have hp3 := ComputableInPolyTime.ite computableInPolyTime_clauseLit3Pol
    (pconst (eb := eid) (encodeUnaryNat 1)) (pconst (eb := eid) (encodeUnaryNat 0))
  have hv3 := computableInPolyTime_clauseLit3Var.comp computableInPolyTime_encodeUnaryNat
  have hchunk := papp horPre (papp (pconst andBits) (papp hp1 (papp hv1
    (papp (pconst andBits) (papp hp2 (papp hv2 (papp hp3 hv3)))))))
  have hnonEmpty := papp (papp (pconst antBits) hsizeBits) (hm.build_flatMap_bool hchunk)
  refine (ComputableInPolyTime.ite (peq hm (pconst 0)) (pconst emptyBits) hnonEmpty).of_encode_eq
    fun Φ ↦ ?_
  rw [encodeStandpointImplication_def, threeSATToStandpoint_def,
    encodingTokens_empty_antecedent, List.flatMap_append, List.flatMap_append,
    flatMap_replicate_zero_encodeUnaryNat]
  have hcond : ∀ b : Bool,
      encodeUnaryNat (cond b 1 0) = if b then encodeUnaryNat 1 else encodeUnaryNat 0 :=
    fun b ↦ by cases b <;> rfl
  cases hcs : Φ.clauses with
  | nil =>
    simp [emptyBits, antBits, k, Formula.botOf_def, List.append_assoc]
  | cons c₀ cs =>
    have hne : (Φ.clauses.map (threeSATNegClause (S := S))) ≠ [] := by simp [hcs]
    have hlen_ne : ¬ (Φ.clauses.length = 0) := by simp [hcs]
    have hast : (Formula.disjListOf 0 (Φ.clauses.map (threeSATNegClause (S := S)))).astSize =
        6 * Φ.clauses.length - 1 := by
      rw [astSize_disjListOf_five hne (fun φ hφ ↦ by
        rcases List.mem_map.mp hφ with ⟨c, _, rfl⟩
        exact astSize_threeSATNegClause c), List.length_map]
    have hpre := preorderTokens_disjListOf_of_ne_nil (standpointEquivFin S) hne
    rw [← hcs]
    simp only [hlen_ne, decide_false, Bool.false_eq_true, ↓reduceIte, hast, hpre,
      List.length_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    dsimp only [Function.comp_apply, antBits, k]
    congr 1
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun j hj ↦ ?_
    have hjl : j < Φ.clauses.length := List.mem_range.mp hj
    have hmap_get : ((Φ.clauses.map (threeSATNegClause (S := S)))[j]?.map
        (Formula.preorderTokens (standpointEquivFin S))).getD [] =
        (threeSATNegClause (S := S) (Φ.clauses[j]'hjl)).preorderTokens (standpointEquivFin S) := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hjl]; rfl
    rw [hmap_get, preorderTokens_threeSATNegClause, List.flatMap_append]
    have hor_eq : ((if j + 1 < Φ.clauses.length then [2, 0] else []).flatMap encodeUnaryNat) =
        if decide (j + 1 < Φ.clauses.length) then orBits else [] := by
      by_cases hlt : j + 1 < Φ.clauses.length <;> simp [hlt, orBits]
    rw [hor_eq]
    simp only [clauseLit1Pol_of_lt hjl, clauseLit1Var_of_lt hjl,
      clauseLit2Pol_of_lt hjl, clauseLit2Var_of_lt hjl,
      clauseLit3Pol_of_lt hjl, clauseLit3Var_of_lt hjl, ← hcond]
    simp [andBits, List.append_assoc]

/-- Polynomial-time many-one (Karp) reduction from unsatisfiable 3-SAT (`threeSATLanguageᶜ`) to
standpoint logic validity (`standpointLogic ℕ star`) over any finite standpoint alphabet `S`. -/
theorem polyTimeManyOneReducible_compl_threeSAT_standpointLogic (S : Type) [Fintype S]
    (star : S) :
    PolyTimeManyOneReducible encodeThreeSAT (encodeStandpointImplication S)
      threeSATLanguageᶜ (standpointLogic ℕ star) := by
  exact polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToStandpoint, computableInPolyTime_threeSATToStandpoint S,
      fun Φ ↦ (threeSATToStandpoint_mem_standpointLogic_iff star Φ).symm⟩

/-- Polynomial-time many-one (Karp) reduction from `threeSATLanguage` to
`(standpointLogic ℕ star)ᶜ` over any finite standpoint alphabet `S`. -/
theorem polyTimeManyOneReducible_threeSAT_compl_standpointLogic (S : Type) [Fintype S]
    (star : S) :
    PolyTimeManyOneReducible encodeThreeSAT (encodeStandpointImplication S)
      threeSATLanguage (standpointLogic ℕ star)ᶜ := by
  exact polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToStandpoint, computableInPolyTime_threeSATToStandpoint S, fun Φ ↦
      ⟨fun hΦ hS ↦ ((threeSATToStandpoint_mem_standpointLogic_iff star Φ).mp hS) hΦ,
       fun hS ↦ Classical.byContradiction fun hΦ ↦
         hS ((threeSATToStandpoint_mem_standpointLogic_iff star Φ).mpr hΦ)⟩⟩

/-- Unconditional $\mathrm{coNP}$-hardness of the validity problem for propositional standpoint
logic (`standpointLogic ℕ star`) over any finite standpoint alphabet `S` with universal standpoint
`star : S`. -/
theorem isCoNPHard_standpointLogic (S : Type) [Fintype S] (star : S) :
    IsCoNPHard (encodeStandpointImplication S) (standpointLogic ℕ star) := by
  exact IsCoNPHard.of_compl_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_compl_standpointLogic S star)

/-- Concrete non-vacuity separation witness for `standpointLogic ℕ star`: the image of
`unsatWitnessThreeSAT` under `threeSATToStandpoint` is valid in `standpointLogic ℕ star`, whereas
the image of `satWitnessThreeSAT` is not. -/
theorem exists_mem_and_not_mem_standpointLogic {S : Type*} (star : S) :
    (threeSATToStandpoint unsatWitnessThreeSAT : StandpointImplication ℕ S) ∈
      standpointLogic ℕ star ∧
    (threeSATToStandpoint satWitnessThreeSAT : StandpointImplication ℕ S) ∉
      standpointLogic ℕ star := by
  rw [threeSATToStandpoint_mem_standpointLogic_iff, threeSATToStandpoint_mem_standpointLogic_iff]
  exact ⟨unsatWitnessThreeSAT_not_mem, fun h ↦ h satWitnessThreeSAT_mem⟩

end Papers.arxiv_2205_02749
