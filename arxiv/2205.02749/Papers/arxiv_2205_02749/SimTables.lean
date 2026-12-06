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

public import PaperLib.Computability.Complexity.PolynomialTime.Basic
public import Papers.arxiv_2205_02749.Encoding
public import Papers.arxiv_2205_02749.ProofSearch

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Static Preorder, Reachability, and AST Decoding Tables in Polynomial Time

Precomputes polynomial-time Boolean lookup tables `simTables` from the prefix-free unary encoding
`encodeStandpointImplication S I` of a standpoint implication `I : StandpointImplication ℕ S`,
together with AST preorder/subformula indexing lemmas, bounded first-witness search `firstLT`, and
exact correspondence specifications with `I.normalizeStar star` and `ReachInGamma`.

## Main declarations

- `Papers.arxiv_2205_02749.firstLT`: polynomial-time least-index bounded search combinator.
- `Papers.arxiv_2205_02749.SimTables`, `encodeSimTables`, `simTables`: static reachability,
  subtree-end, and subformula-equality lookup tables.
- `Papers.arxiv_2205_02749.computableInPolyTime_simTables`: proof that `simTables S star` is
  computable in polynomial time using `PaperLib` array-machine combinators.
- `Papers.arxiv_2205_02749.normReach_getD_iff`, `reachMat_getD_iff`, `isEndMat_getD_iff`,
  `eqMat_getD_iff`: exact bit-level correctness specifications.

## Source correspondence

- `proof-search.tex` (Theorem 4, lines 318--351, and
  Corollary 1, item 3, lines 354--366): polynomial-time representation of normalized
  sharpening reachability and succedent subformula structure.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_02749

open Computability

/-! ### Section 1: Polynomial-Time Combinator Helpers and Bounded First-Witness Search -/

section Combinators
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
private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary
private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary
private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary
private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary
private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end Combinators

/-- Least index `idx < bound x` satisfying `P (x, idx) = true`, returning `bound x` when no
index below `bound x` satisfies `P`. -/
def firstLT {α : Type*} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α) : ℕ :=
  ((List.range (bound x)).filter fun idx ↦
    (List.range (idx + 1)).all fun j ↦ !(P (x, j))).length

lemma firstLT_def {α : Type*} (bound : α → ℕ) (P : α × ℕ → Bool) (x : α) :
    firstLT bound P x = ((List.range (bound x)).filter fun idx ↦
      (List.range (idx + 1)).all fun j ↦ !(P (x, j))).length := by
  rfl

/-- `firstLT` is computable in polynomial time whenever `bound` and `P` are. -/
theorem ComputableInPolyTime.first_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : ComputableInPolyTime ea unaryUnit bound)
    (hP : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool P) :
    ComputableInPolyTime ea unaryUnit (firstLT bound P) := by
  rcases computableInPolyTime_iff.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  exact hbound.count_lt ((psnd.comp computableInPolyTime_succ_unary).forall_lt
    (((pfst.comp pfst).prodMk psnd).comp hP).not)

private lemma filter_range_all_not_eq (P : ℕ → Bool) (n : ℕ) :
    ∀ k ≤ n, (∀ j < k, P j = false) →
      ((List.range n).filter fun idx ↦ (List.range (idx + 1)).all fun j ↦ !(P j)).length =
        k + ((List.range (n - k)).filter fun t ↦
          (List.range (k + t + 1)).all fun j ↦ !(P j)).length := by
  intro k
  induction k with
  | zero => intro _ _; simp
  | succ k ih =>
    intro hkn hk
    have ih' := ih (Nat.le_of_succ_le hkn) fun j hj ↦ hk j (Nat.lt_succ_of_lt hj)
    have hsplit : n - k = (n - (k + 1)) + 1 := by omega
    have hr : List.range (n - k) = 0 :: (List.range (n - (k + 1))).map Nat.succ := by
      rw [hsplit, List.range_succ_eq_map]
    rw [hr, List.filter_cons, List.filter_map] at ih'
    have h0 : (List.range (k + 0 + 1)).all (fun j ↦ !(P j)) = true := by
      simp only [Nat.add_zero, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      intro j hj; exact hk j hj
    simp only [h0, ↓reduceIte, List.length_cons, List.length_map] at ih'
    have hcongr : (List.range (n - (k + 1))).filter
        ((fun idx ↦ (List.range (k + idx + 1)).all fun j ↦ !(P j)) ∘ Nat.succ) =
        (List.range (n - (k + 1))).filter
          fun t ↦ (List.range (k + 1 + t + 1)).all fun j ↦ !(P j) := by
      refine List.filter_congr fun t _ ↦ ?_
      simp only [Function.comp_apply, show k + t.succ + 1 = k + 1 + t + 1 by omega]
    rw [hcongr] at ih'
    omega

theorem firstLT_eq_bound_of_forall {α : Type*} {bound : α → ℕ} {P : α × ℕ → Bool} {x : α}
    (hall : ∀ j < bound x, P (x, j) = false) :
    firstLT bound P x = bound x := by
  rw [firstLT_def, List.filter_eq_self.mpr, List.length_range]
  intro idx hidx
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
  intro j hj
  exact hall j (by have := List.mem_range.mp hidx; omega)

theorem firstLT_spec {α : Type*} {bound : α → ℕ} {P : α × ℕ → Bool} {x : α}
    (hex : ∃ j < bound x, P (x, j) = true) :
    firstLT bound P x < bound x ∧
    P (x, firstLT bound P x) = true ∧
    ∀ j < firstLT bound P x, P (x, j) = false := by
  classical
  let k := Nat.find hex
  have hk_spec : k < bound x ∧ P (x, k) = true := Nat.find_spec hex
  have hk_min : ∀ j < k, P (x, j) = false := fun j hj ↦
    Bool.eq_false_iff.mpr fun ht ↦ Nat.find_min hex hj ⟨hj.trans hk_spec.1, ht⟩
  have hk_filt : firstLT bound P x = k := by
    rw [firstLT_def, filter_range_all_not_eq (fun j ↦ P (x, j)) (bound x) k hk_spec.1.le hk_min]
    have hnil : (List.range (bound x - k)).filter
        (fun t ↦ (List.range (k + t + 1)).all fun j ↦ !(P (x, j))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro t _
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', not_forall]
      exact ⟨k, by omega, by simp [hk_spec.2]⟩
    rw [hnil, List.length_nil, Nat.add_zero]
  rw [hk_filt]
  exact ⟨hk_spec.1, hk_spec.2, hk_min⟩

theorem firstLT_lt_iff_exists {α : Type*} {bound : α → ℕ} {P : α × ℕ → Bool} {x : α} :
    firstLT bound P x < bound x ↔ ∃ j < bound x, P (x, j) = true := by
  constructor
  · intro hlt
    by_contra hno
    push Not at hno
    have heq := firstLT_eq_bound_of_forall fun j hj ↦ Bool.eq_false_iff.mpr (hno j hj)
    omega
  · exact fun hex ↦ (firstLT_spec hex).1

/-! ### Section 2: AST Preorder Tokens and Subformula Indexing -/

namespace Formula

/-- Preorder tag of the root constructor of a formula (`0` atom, `1` negAtom, `2` or, `3` and,
`4` box, `5` dia). -/
def headTag {P : Type*} {S : Type*} : Formula P S → ℕ
  | .atom _ => 0
  | .negAtom _ => 1
  | .or _ _ => 2
  | .and _ _ => 3
  | .box _ _ => 4
  | .dia _ _ => 5

/-- Preorder payload of the root constructor of a formula (`p` for atoms, `0` for binary,
`(eS s).1` for modalities). -/
def headPayload {S : Type*} {k : ℕ} (eS : S ≃ Fin k) : Formula ℕ S → ℕ
  | .atom p => p
  | .negAtom p => p
  | .or _ _ => 0
  | .and _ _ => 0
  | .box s _ => (eS s).1
  | .dia s _ => (eS s).1

@[simp] lemma headTag_atom {P S : Type*} (p : P) : (atom p : Formula P S).headTag = 0 := by rfl
@[simp] lemma headTag_negAtom {P S : Type*} (p : P) :
    (negAtom p : Formula P S).headTag = 1 := by rfl
@[simp] lemma headTag_or {P S : Type*} (a b : Formula P S) : (or a b).headTag = 2 := by rfl
@[simp] lemma headTag_and {P S : Type*} (a b : Formula P S) : (and a b).headTag = 3 := by rfl
@[simp] lemma headTag_box {P S : Type*} (s : S) (a : Formula P S) :
    (box s a).headTag = 4 := by rfl
@[simp] lemma headTag_dia {P S : Type*} (s : S) (a : Formula P S) :
    (dia s a).headTag = 5 := by rfl

@[simp] lemma headPayload_atom {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (p : ℕ) :
    (atom p : Formula ℕ S).headPayload eS = p := by rfl
@[simp] lemma headPayload_negAtom {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (p : ℕ) :
    (negAtom p : Formula ℕ S).headPayload eS = p := by rfl
@[simp] lemma headPayload_or {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (a b : Formula ℕ S) :
    (or a b).headPayload eS = 0 := by rfl
@[simp] lemma headPayload_and {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (a b : Formula ℕ S) :
    (and a b).headPayload eS = 0 := by rfl
@[simp] lemma headPayload_box {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (s : S) (a : Formula ℕ S) :
    (box s a).headPayload eS = (eS s).1 := by rfl
@[simp] lemma headPayload_dia {S : Type*} {k : ℕ} (eS : S ≃ Fin k) (s : S) (a : Formula ℕ S) :
    (dia s a).headPayload eS = (eS s).1 := by rfl

private lemma preorderTokens_inj {S : Type*} {k : ℕ} (eS : S ≃ Fin k) :
    ∀ {φ₁ φ₂ : Formula ℕ S} {r₁ r₂ : List ℕ},
      φ₁.preorderTokens eS ++ r₁ = φ₂.preorderTokens eS ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | atom _ | negAtom _ =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
      preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
      List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first | exact absurd h.1 (by omega) | exact ⟨by rw [h.2.1], h.2.2⟩
  | or _ _ iha ihb | and _ _ iha ihb =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
      preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
      List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first
      | exact absurd h.1 (by omega)
      | (obtain ⟨rfl, h1⟩ := iha h.2.2; obtain ⟨rfl, rfl⟩ := ihb h1; exact ⟨rfl, rfl⟩)
  | box _ _ ih | dia _ _ ih =>
    intro φ₂ r₁ r₂ h
    cases φ₂ <;> simp only [preorderTokens_atom, preorderTokens_negAtom, preorderTokens_or,
      preorderTokens_and, preorderTokens_box, preorderTokens_dia, List.cons_append,
      List.nil_append, List.append_assoc, List.cons.injEq] at h <;>
      first
      | exact absurd h.1 (by omega)
      | (obtain ⟨_, hs, ha⟩ := h; obtain ⟨rfl, rfl⟩ := ih ha
         exact ⟨by rw [eS.injective (Fin.ext hs)], rfl⟩)

private lemma drop_two_cons_append (x y : ℕ) (xs : List ℕ) (n : ℕ) :
    ([x, y] ++ xs).drop (2 * (n + 1)) = xs.drop (2 * n) := by
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  change (x :: y :: xs).drop ((2 * n + 1) + 1) = xs.drop (2 * n)
  rw [List.drop_succ_cons, List.drop_succ_cons]

private lemma drop_prefix_append {L R : List ℕ} {k m : ℕ} (hk : L.length = k) :
    (L ++ R).drop (k + m) = R.drop m := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hk,
    Nat.add_sub_cancel_left]

private lemma slice_binary_succ {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (φ a b : Formula ℕ S) (t : ℕ)
    (hast : φ.astSize = 1 + a.astSize + b.astSize)
    (hsub_eq : φ.subformulaList = φ :: (a.subformulaList ++ b.subformulaList))
    (hpre_eq : φ.preorderTokens eS = [t, 0] ++ a.preorderTokens eS ++ b.preorderTokens eS)
    (iha : ∀ {u : ℕ} (hu : u < a.astSize),
      u + (a.subformulaList[u]'(by simp [hu])).astSize ≤ a.astSize ∧
      (∀ d < (a.subformulaList[u]'(by simp [hu])).astSize,
        a.subformulaList[u + d]? = (a.subformulaList[u]'(by simp [hu])).subformulaList[d]?) ∧
      ∃ rest : List ℕ, (a.preorderTokens eS).drop (2 * u) =
        (a.subformulaList[u]'(by simp [hu])).preorderTokens eS ++ rest)
    (ihb : ∀ {u : ℕ} (hu : u < b.astSize),
      u + (b.subformulaList[u]'(by simp [hu])).astSize ≤ b.astSize ∧
      (∀ d < (b.subformulaList[u]'(by simp [hu])).astSize,
        b.subformulaList[u + d]? = (b.subformulaList[u]'(by simp [hu])).subformulaList[d]?) ∧
      ∃ rest : List ℕ, (b.preorderTokens eS).drop (2 * u) =
        (b.subformulaList[u]'(by simp [hu])).preorderTokens eS ++ rest)
    {u : ℕ} (hu : u + 1 < φ.astSize) :
    (u + 1) + (φ.subformulaList[u + 1]'(by simp [hu])).astSize ≤ φ.astSize ∧
    (∀ d < (φ.subformulaList[u + 1]'(by simp [hu])).astSize,
      φ.subformulaList[u + 1 + d]? =
        (φ.subformulaList[u + 1]'(by simp [hu])).subformulaList[d]?) ∧
    ∃ rest : List ℕ, (φ.preorderTokens eS).drop (2 * (u + 1)) =
      (φ.subformulaList[u + 1]'(by simp [hu])).preorderTokens eS ++ rest := by
  by_cases hlt : u < a.astSize
  · obtain ⟨hle, hslice, rest, hdrop⟩ := iha hlt
    have hsub : φ.subformulaList[u + 1]'(by simp [hu]) = a.subformulaList[u]'(by simp [hlt]) := by
      simp only [hsub_eq, List.getElem_cons_succ]
      exact List.getElem_append_left (by simp [hlt])
    refine ⟨by rw [hsub, hast]; omega, fun d hd ↦ ?_, rest ++ b.preorderTokens eS, ?_⟩
    · rw [hsub] at hd ⊢
      simp only [hsub_eq, show u + 1 + d = (u + d) + 1 by omega, List.getElem?_cons_succ]
      rw [List.getElem?_append_left (by simp only [length_subformulaList]; omega)]
      exact hslice d hd
    · rw [hsub, hpre_eq, List.append_assoc, drop_two_cons_append,
        List.drop_append_of_le_length (by simp [hlt.le]), hdrop, List.append_assoc]
  · have hu' : u - a.astSize < b.astSize := by omega
    obtain ⟨hle, hslice, rest, hdrop⟩ := ihb hu'
    have hsub : (φ.subformulaList[u + 1]'(by simp [hu])) =
        b.subformulaList[u - a.astSize]'(by simp [hu']) := by
      simp only [hsub_eq, List.getElem_cons_succ]
      rw [List.getElem_append_right (by simp; omega)]
      simp [length_subformulaList]
    refine ⟨by rw [hsub, hast]; omega, fun d hd ↦ ?_, rest, ?_⟩
    · rw [hsub] at hd ⊢
      simp only [hsub_eq, show u + 1 + d = (u + d) + 1 by omega, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by simp only [length_subformulaList]; omega)]
      simpa [length_subformulaList, show u + d - a.astSize = (u - a.astSize) + d by omega]
        using hslice d hd
    · rw [hsub, hpre_eq, show 2 * (u + 1) = (2 + 2 * a.astSize) + 2 * (u - a.astSize) by omega]
      exact (drop_prefix_append (show ([t, 0] ++ a.preorderTokens eS).length =
        2 + 2 * a.astSize by simp; omega)).trans hdrop

private lemma slice_unary_succ {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (φ a : Formula ℕ S) (t c : ℕ)
    (hast : φ.astSize = 1 + a.astSize)
    (hsub_eq : φ.subformulaList = φ :: a.subformulaList)
    (hpre_eq : φ.preorderTokens eS = [t, c] ++ a.preorderTokens eS)
    (ih : ∀ {u : ℕ} (hu : u < a.astSize),
      u + (a.subformulaList[u]'(by simp [hu])).astSize ≤ a.astSize ∧
      (∀ d < (a.subformulaList[u]'(by simp [hu])).astSize,
        a.subformulaList[u + d]? = (a.subformulaList[u]'(by simp [hu])).subformulaList[d]?) ∧
      ∃ rest : List ℕ, (a.preorderTokens eS).drop (2 * u) =
        (a.subformulaList[u]'(by simp [hu])).preorderTokens eS ++ rest)
    {u : ℕ} (hu : u + 1 < φ.astSize) :
    (u + 1) + (φ.subformulaList[u + 1]'(by simp [hu])).astSize ≤ φ.astSize ∧
    (∀ d < (φ.subformulaList[u + 1]'(by simp [hu])).astSize,
      φ.subformulaList[u + 1 + d]? =
        (φ.subformulaList[u + 1]'(by simp [hu])).subformulaList[d]?) ∧
    ∃ rest : List ℕ, (φ.preorderTokens eS).drop (2 * (u + 1)) =
      (φ.subformulaList[u + 1]'(by simp [hu])).preorderTokens eS ++ rest := by
  have hlt : u < a.astSize := by omega
  obtain ⟨hle, hslice, rest, hdrop⟩ := ih hlt
  have hsub : (φ.subformulaList[u + 1]'(by simp [hu])) = a.subformulaList[u]'(by simp [hlt]) := by
    simp only [hsub_eq, List.getElem_cons_succ]
  refine ⟨by rw [hsub, hast]; omega, fun d hd ↦ ?_, rest, ?_⟩
  · rw [hsub] at hd ⊢
    simpa [hsub_eq, show u + 1 + d = (u + d) + 1 by omega] using hslice d hd
  · rw [hsub, hpre_eq, drop_two_cons_append]
    exact hdrop

/-- Every AST node `u < φ.astSize` sits at a contiguous subtree slice of `φ.subformulaList` and
`φ.preorderTokens eS`. -/
theorem subformulaList_slice_spec {S : Type*} {k : ℕ} (eS : S ≃ Fin k) :
    ∀ (φ : Formula ℕ S) {u : ℕ} (hu : u < φ.astSize),
      u + (φ.subformulaList[u]'(by simp [hu])).astSize ≤ φ.astSize ∧
      (∀ d < (φ.subformulaList[u]'(by simp [hu])).astSize,
        φ.subformulaList[u + d]? =
          (φ.subformulaList[u]'(by simp [hu])).subformulaList[d]?) ∧
      ∃ rest : List ℕ,
        (φ.preorderTokens eS).drop (2 * u) =
          (φ.subformulaList[u]'(by simp [hu])).preorderTokens eS ++ rest := by
  intro φ
  induction φ with
  | atom p =>
    intro u hu
    obtain rfl : u = 0 := by simp at hu; omega
    refine ⟨by simp [subformulaList_atom], fun d hd ↦ ?_, [], by simp [subformulaList_atom]⟩
    simp only [subformulaList_atom, List.getElem_cons_zero, astSize_atom] at hd
    obtain rfl : d = 0 := by omega
    simp [subformulaList_atom]
  | negAtom p =>
    intro u hu
    obtain rfl : u = 0 := by simp at hu; omega
    refine ⟨by simp [subformulaList_negAtom], fun d hd ↦ ?_, [], by simp [subformulaList_negAtom]⟩
    simp only [subformulaList_negAtom, List.getElem_cons_zero, astSize_negAtom] at hd
    obtain rfl : d = 0 := by omega
    simp [subformulaList_negAtom]
  | or a b iha ihb =>
    intro u hu
    cases u with
    | zero =>
      refine ⟨by simp [subformulaList_or], fun d _ ↦ by simp [subformulaList_or], [], by
        simp [subformulaList_or]⟩
    | succ u =>
      exact slice_binary_succ eS (or a b) a b 2 (astSize_or a b) (subformulaList_or a b)
        (preorderTokens_or eS a b) iha ihb hu
  | and a b iha ihb =>
    intro u hu
    cases u with
    | zero =>
      refine ⟨by simp [subformulaList_and], fun d _ ↦ by simp [subformulaList_and], [], by
        simp [subformulaList_and]⟩
    | succ u =>
      exact slice_binary_succ eS (and a b) a b 3 (astSize_and a b) (subformulaList_and a b)
        (preorderTokens_and eS a b) iha ihb hu
  | box s a ih =>
    intro u hu
    cases u with
    | zero =>
      refine ⟨by simp [subformulaList_box], fun d _ ↦ by simp [subformulaList_box], [], by
        simp [subformulaList_box]⟩
    | succ u =>
      exact slice_unary_succ eS (box s a) a 4 (eS s).1 (astSize_box s a) (subformulaList_box s a)
        (preorderTokens_box eS s a) ih hu
  | dia s a ih =>
    intro u hu
    cases u with
    | zero =>
      refine ⟨by simp [subformulaList_dia], fun d _ ↦ by simp [subformulaList_dia], [], by
        simp [subformulaList_dia]⟩
    | succ u =>
      exact slice_unary_succ eS (dia s a) a 5 (eS s).1 (astSize_dia s a) (subformulaList_dia s a)
        (preorderTokens_dia eS s a) ih hu

theorem getD_preorderTokens_subformulaList {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    (φ : Formula ℕ S) {u : ℕ} (hu : u < φ.astSize) :
    let ψ := φ.subformulaList[u]'(by simp [hu])
    (φ.preorderTokens eS).getD (2 * u) 0 = ψ.headTag ∧
    (φ.preorderTokens eS).getD (2 * u + 1) 0 = ψ.headPayload eS := by
  obtain ⟨_, _, rest, hdrop⟩ := subformulaList_slice_spec eS φ hu
  set ψ := φ.subformulaList[u]'(by simp [hu])
  have h0 : (φ.preorderTokens eS).getD (2 * u) 0 =
      ((φ.preorderTokens eS).drop (2 * u)).getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_zero]
  have h1 : (φ.preorderTokens eS).getD (2 * u + 1) 0 =
      ((φ.preorderTokens eS).drop (2 * u)).getD 1 0 := by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [h0, h1, hdrop]
  cases ψ <;> simp [headTag, headPayload]

theorem eq_of_preorderTokens_slice {S : Type*} {k : ℕ} (eS : S ≃ Fin k)
    {φ₁ φ₂ : Formula ℕ S} {u v : ℕ} (hu : u < φ₁.astSize) (hv : v < φ₂.astSize)
    (hsize : (φ₁.subformulaList[u]'(by simp [hu])).astSize =
      (φ₂.subformulaList[v]'(by simp [hv])).astSize)
    (htok : ∀ d < (φ₁.subformulaList[u]'(by simp [hu])).astSize,
      (φ₁.preorderTokens eS).getD (2 * (u + d)) 0 =
        (φ₂.preorderTokens eS).getD (2 * (v + d)) 0 ∧
      (φ₁.preorderTokens eS).getD (2 * (u + d) + 1) 0 =
        (φ₂.preorderTokens eS).getD (2 * (v + d) + 1) 0) :
    φ₁.subformulaList[u]'(by simp [hu]) = φ₂.subformulaList[v]'(by simp [hv]) := by
  set ψ₁ := φ₁.subformulaList[u]'(by simp [hu])
  set ψ₂ := φ₂.subformulaList[v]'(by simp [hv])
  obtain ⟨_, _, r₁, hr₁⟩ := subformulaList_slice_spec eS φ₁ hu
  obtain ⟨_, _, r₂, hr₂⟩ := subformulaList_slice_spec eS φ₂ hv
  have hget : ∀ (φ ψ : Formula ℕ S) (w : ℕ) (r : List ℕ)
      (hdrop : (φ.preorderTokens eS).drop (2 * w) = ψ.preorderTokens eS ++ r)
      (j : ℕ) (hj : j < 2 * ψ.astSize),
      (φ.preorderTokens eS).getD (2 * w + j) 0 = (ψ.preorderTokens eS).getD j 0 := by
    intro φ ψ w r hdrop j hj
    rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop, hdrop,
      List.getElem?_append_left (by simp [hj]), ← List.getD_eq_getElem?_getD]
  have hpre : ψ₁.preorderTokens eS = ψ₂.preorderTokens eS := by
    refine List.ext_getElem (by simp [hsize]) fun idx hidx₁ hidx₂ ↦ ?_
    simp only [length_preorderTokens] at hidx₁ hidx₂
    set d := idx / 2
    have hpair := htok d (by omega)
    have hg1 := hget φ₁ ψ₁ u r₁ hr₁ idx hidx₁
    have hg2 := hget φ₂ ψ₂ v r₂ hr₂ idx hidx₂
    have he1 : (ψ₁.preorderTokens eS).getD idx 0 = (ψ₁.preorderTokens eS)[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx₁])]
      rfl
    have he2 : (ψ₂.preorderTokens eS).getD idx 0 = (ψ₂.preorderTokens eS)[idx] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx₂])]
      rfl
    rw [← he1, ← he2, ← hg1, ← hg2]
    rcases Nat.mod_two_eq_zero_or_one idx with hmod | hmod
    · rw [show idx = 2 * d by omega]; simp only [← Nat.mul_add]; exact hpair.1
    · rw [show idx = 2 * d + 1 by omega]
      simp only [← Nat.add_assoc, ← Nat.mul_add]; exact hpair.2
  exact (preorderTokens_inj eS (congrArg (· ++ ([] : List ℕ)) hpre)).1

end Formula

/-! ### Section 3: Transitive Closure Matrix in Polynomial Time -/

/-- One step of Boolean transitive-closure expansion on a `k × k` adjacency matrix `adj`. -/
def tcStep (k : ℕ) (adj cur : List Bool) : List Bool :=
  (List.range (k * k)).map fun p ↦
    let a := p / k
    let b := p % k
    cur.getD (a * k + b) false ||
      (List.range k).any fun c ↦ cur.getD (a * k + c) false && adj.getD (c * k + b) false

lemma tcStep_def (k : ℕ) (adj cur : List Bool) :
    tcStep k adj cur = (List.range (k * k)).map fun p ↦
      let a := p / k
      let b := p % k
      cur.getD (a * k + b) false ||
        (List.range k).any fun c ↦ cur.getD (a * k + c) false && adj.getD (c * k + b) false := by
  rfl

/-- Reflexive transitive closure of a `k × k` Boolean adjacency matrix computed in `k` rounds. -/
def transClosureMat (k : ℕ) (adj : List Bool) : List Bool :=
  iterUnary (fun q ↦ tcStep k q.1.1 q.2)
    (fun _ ↦ (List.range (k * k)).map fun p ↦ decide (p / k = p % k)) adj k

lemma transClosureMat_def (k : ℕ) (adj : List Bool) :
    transClosureMat k adj =
      iterUnary (fun q ↦ tcStep k q.1.1 q.2)
        (fun _ ↦ (List.range (k * k)).map fun p ↦ decide (p / k = p % k)) adj k := by
  rfl

lemma length_tcStep (k : ℕ) (adj cur : List Bool) : (tcStep k adj cur).length = k * k := by
  rw [tcStep_def]; simp

lemma length_transClosureMat (k : ℕ) (adj : List Bool) :
    (transClosureMat k adj).length = k * k := by
  rw [transClosureMat_def]
  cases k with
  | zero => rw [iterUnary_zero]; simp
  | succ _ => rw [iterUnary_succ, length_tcStep]

theorem computableInPolyTime_transClosureMat {α αΓ : Type} {ea : α → List αΓ}
    (k : ℕ) {adj : α → List Bool} (hadj : ComputableInPolyTime ea id adj) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ transClosureMat k (adj x)) := by
  let encS := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  let encC := encodeProdList (encodeProdList encS unaryUnit) unaryUnit
  have hinit : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun _ ↦ (List.range (k * k)).map fun p ↦ decide (p / k = p % k)) :=
    computableInPolyTime_const _ _ _
  have ha : ComputableInPolyTime (encodeProdList encS unaryUnit) unaryUnit
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦ q.2 / k) := pdiv psnd (pconst k)
  have hb : ComputableInPolyTime (encodeProdList encS unaryUnit) unaryUnit
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦ q.2 % k) := pmod psnd (pconst k)
  have hcur : ComputableInPolyTime (encodeProdList encS unaryUnit) id
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hadj0 : ComputableInPolyTime (encodeProdList encS unaryUnit) id
      (fun q : ((List Bool × ℕ) × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hbase : ComputableInPolyTime (encodeProdList encS unaryUnit) encodeBool
      (fun q ↦ q.1.2.getD ((q.2 / k) * k + q.2 % k) false) :=
    pgetD hcur (padd (pmul ha (pconst k)) hb)
  have hpred : ComputableInPolyTime encC encodeBool
      (fun r : (((List Bool × ℕ) × List Bool) × ℕ) × ℕ ↦
        r.1.1.2.getD ((r.1.2 / k) * k + r.2) false &&
        r.1.1.1.1.getD (r.2 * k + r.1.2 % k) false) :=
    (pgetD (pfst.comp hcur) (padd (pmul (pfst.comp ha) (pconst k)) psnd)).and
      (pgetD (pfst.comp hadj0) (padd (pmul psnd (pconst k)) (pfst.comp hb)))
  have hstep : ComputableInPolyTime encS id
      (fun q : (List Bool × ℕ) × List Bool ↦ tcStep k q.1.1 q.2) :=
    ((pconst (ea := encS) (k * k)).build_bool_list
      (hbase.or ((pconst k).exists_lt hpred))).of_eq fun q ↦ by rw [tcStep_def]
  have hlen : ∀ (x : List Bool) (j : ℕ), j ≤ k →
      (iterUnary (fun q ↦ tcStep k q.1.1 q.2)
        (fun _ ↦ (List.range (k * k)).map fun p ↦ decide (p / k = p % k)) x j).length ≤
        (Polynomial.C (k * k)).eval x.length := fun x j _ ↦ by
    cases j <;> simp [iterUnary_zero, iterUnary_succ, length_tcStep]
  exact hadj.comp (((pconst k).iterate_unary hinit hstep (Polynomial.C (k * k)) hlen).of_eq
    fun x ↦ (transClosureMat_def k x).symm)

private lemma div_mod_mul_add {k a b : ℕ} (ha : a < k) (hb : b < k) :
    (a * k + b) < k * k ∧ (a * k + b) / k = a ∧ (a * k + b) % k = b := by
  have hk : 0 < k := Nat.zero_lt_of_lt hb
  refine ⟨by nlinarith, ?_, ?_⟩
  · rw [Nat.mul_comm a k, Nat.mul_add_div hk, Nat.div_eq_of_lt hb, Nat.add_zero]
  · rw [Nat.mul_comm a k, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

private lemma getD_tcStep_eq {k a b : ℕ} (ha : a < k) (hb : b < k) (adj cur : List Bool) :
    (tcStep k adj cur).getD (a * k + b) false =
      (cur.getD (a * k + b) false ||
        (List.range k).any fun c ↦ cur.getD (a * k + c) false && adj.getD (c * k + b) false) := by
  obtain ⟨hidx, hdiv, hmod⟩ := div_mod_mul_add ha hb
  rw [tcStep_def, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx]
  simp [hdiv, hmod]

theorem getD_transClosureMat_iff {S : Type} [Fintype S] (Γ : Finset (Sharpening S))
    (adj : List Bool)
    (hadj : ∀ a b (ha : a < Fintype.card S) (hb : b < Fintype.card S),
      adj.getD (a * Fintype.card S + b) false = true ↔
        (⟨(standpointEquivFin S).symm ⟨a, ha⟩,
          (standpointEquivFin S).symm ⟨b, hb⟩⟩ : Sharpening S) ∈ Γ)
    {a b : ℕ} (ha : a < Fintype.card S) (hb : b < Fintype.card S) :
    (transClosureMat (Fintype.card S) adj).getD (a * Fintype.card S + b) false = true ↔
      ReachInGamma Γ ((standpointEquivFin S).symm ⟨a, ha⟩)
        ((standpointEquivFin S).symm ⟨b, hb⟩) := by
  classical
  let k := Fintype.card S
  let eS := standpointEquivFin S
  let step : (List Bool × ℕ) × List Bool → List Bool := fun q ↦ tcStep k q.1.1 q.2
  let init : List Bool → List Bool :=
    fun _ ↦ (List.range (k * k)).map fun p ↦ decide (p / k = p % k)
  let M : ℕ → List Bool := fun t ↦ iterUnary step init adj t
  have hM_succ : ∀ t a' b', a' < k → b' < k →
      (M (t + 1)).getD (a' * k + b') false =
        ((M t).getD (a' * k + b') false ||
          (List.range k).any fun c ↦
            (M t).getD (a' * k + c) false && adj.getD (c * k + b') false) := by
    intro t a' b' ha' hb'
    dsimp only [M]; rw [iterUnary_succ]; exact getD_tcStep_eq ha' hb' adj (M t)
  have hsound : ∀ t a' b' (ha' : a' < k) (hb' : b' < k),
      (M t).getD (a' * k + b') false = true →
        ReachInGamma Γ (eS.symm ⟨a', ha'⟩) (eS.symm ⟨b', hb'⟩) := by
    intro t
    induction t with
    | zero =>
      intro a' b' ha' hb' h
      obtain ⟨hidx, hdiv, hmod⟩ := div_mod_mul_add ha' hb'
      simp only [M, iterUnary_zero, init, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hidx, Option.map_some, Option.getD_some, hdiv, hmod,
        decide_eq_true_eq] at h
      subst h; exact .refl _
    | succ t ih =>
      intro a' b' ha' hb' h
      rw [hM_succ t a' b' ha' hb'] at h
      simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
      rcases h with hold | ⟨c, hc, h1, h2⟩
      · exact ih a' b' ha' hb' hold
      · exact (ih a' c ha' hc h1).trans (.step ((hadj c b' hc hb').mp h2))
  have hmono : ∀ t a' b' (ha' : a' < k) (hb' : b' < k),
      (M t).getD (a' * k + b') false = true → (M (t + 1)).getD (a' * k + b') false = true := by
    intro t a' b' ha' hb' h
    rw [hM_succ t a' b' ha' hb', h, Bool.true_or]
  have hself : ∀ t a' (ha' : a' < k), (M t).getD (a' * k + a') false = true := by
    intro t a' ha'
    induction t with
    | zero =>
      obtain ⟨hidx, hdiv, hmod⟩ := div_mod_mul_add ha' ha'
      simp [M, iterUnary_zero, init, List.getD_eq_getElem?_getD, hidx, hdiv, hmod]
    | succ t ih => exact hmono t a' a' ha' ha' ih
  have hstep_edge : ∀ t a' c b' (ha' : a' < k) (hc : c < k) (hb' : b' < k),
      (M t).getD (a' * k + c) false = true → adj.getD (c * k + b') false = true →
        (M (t + 1)).getD (a' * k + b') false = true := by
    intro t a' c b' ha' hc hb' h1 h2
    rw [hM_succ t a' b' ha' hb']
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    exact Or.inr ⟨c, hc, h1, h2⟩
  constructor
  · exact hsound k a b ha hb
  · intro hr
    let rowSet : ℕ → Finset (Fin k) := fun t ↦
      Finset.univ.filter fun x : Fin k ↦ (M t).getD (a * k + x.1) false = true
    have hsub : ∀ t, rowSet t ⊆ rowSet (t + 1) := fun t x hx ↦ by
      simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hmono t a x.1 ha x.2 hx
    have hstab : ∃ t < k, rowSet t = rowSet (t + 1) := by
      by_contra hno
      push Not at hno
      have hcard : ∀ t ≤ k, t + 1 ≤ (rowSet t).card := by
        intro t
        induction t with
        | zero =>
          intro _
          refine Finset.card_pos.mpr ⟨⟨a, ha⟩, ?_⟩
          simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact hself 0 a ha
        | succ t ih =>
          intro ht
          have hlt := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hsub t, hno t (by omega)⟩)
          have := ih (Nat.le_of_succ_le ht)
          omega
      have hk1 := hcard k le_rfl
      have hle : (rowSet k).card ≤ k := (Finset.card_le_univ _).trans (by simp)
      omega
    rcases hstab with ⟨t₀, ht₀, heq⟩
    have hconst : ∀ d, rowSet (t₀ + d) = rowSet t₀ := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        apply Finset.ext; intro x; rw [← Nat.add_assoc]
        simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          rw [hM_succ (t₀ + d) a x.1 ha x.2] at hx
          simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hx
          rcases hx with hold | ⟨c, hc, h1, h2⟩
          · have hmem : x ∈ rowSet (t₀ + d) := by simpa [rowSet] using hold
            rw [ih] at hmem; simpa [rowSet] using hmem
          · have hc0 : (⟨c, hc⟩ : Fin k) ∈ rowSet t₀ := by
              rw [← ih]; simpa [rowSet] using h1
            have hx1 := hstep_edge t₀ a c x.1 ha hc x.2 (by simpa [rowSet] using hc0) h2
            have hx0 : x ∈ rowSet (t₀ + 1) := by simpa [rowSet] using hx1
            rw [← heq] at hx0; simpa [rowSet] using hx0
        · intro hx
          have hxd : x ∈ rowSet (t₀ + d) := by rw [ih]; simpa [rowSet] using hx
          exact hmono (t₀ + d) a x.1 ha x.2 (by simpa [rowSet] using hxd)
    have hclosed : ∀ x y (hx : x < k) (hy : y < k),
        (M t₀).getD (a * k + x) false = true → adj.getD (x * k + y) false = true →
          (M t₀).getD (a * k + y) false = true := by
      intro x y hx hy hmx had
      have hy1 : (⟨y, hy⟩ : Fin k) ∈ rowSet (t₀ + 1) := by
        simpa [rowSet] using hstep_edge t₀ a x y ha hx hy hmx had
      rw [← heq] at hy1; simpa [rowSet] using hy1
    have hreach : ∀ {u v : S}, ReachInGamma Γ u v →
        (M t₀).getD (a * k + (eS u).1) false = true →
          (M t₀).getD (a * k + (eS v).1) false = true := by
      intro u v huv
      induction huv with
      | refl _ => exact id
      | @step γ hγ =>
        intro hu
        have hlhs : (eS.symm ⟨(eS γ.lhs).1, (eS γ.lhs).2⟩) = γ.lhs := by simp
        have hrhs : (eS.symm ⟨(eS γ.rhs).1, (eS γ.rhs).2⟩) = γ.rhs := by simp
        have hγ' : (⟨eS.symm ⟨(eS γ.lhs).1, (eS γ.lhs).2⟩,
            eS.symm ⟨(eS γ.rhs).1, (eS γ.rhs).2⟩⟩ : Sharpening S) ∈ Γ := by
          simpa [hlhs, hrhs] using hγ
        exact hclosed _ _ (eS γ.lhs).2 (eS γ.rhs).2 hu
          ((hadj (eS γ.lhs).1 (eS γ.rhs).1 (eS γ.lhs).2 (eS γ.rhs).2).mpr hγ')
      | trans _ _ iha ihb => exact fun hu ↦ ihb (iha hu)
    have ht₀b : (M t₀).getD (a * k + b) false = true := by
      have ha_eq : (eS (eS.symm ⟨a, ha⟩)).1 = a := congrArg Fin.val (eS.apply_symm_apply ⟨a, ha⟩)
      have hb_eq : (eS (eS.symm ⟨b, hb⟩)).1 = b := congrArg Fin.val (eS.apply_symm_apply ⟨b, hb⟩)
      have ha_mem : (M t₀).getD (a * k + (eS (eS.symm ⟨a, ha⟩)).1) false = true := by
        rw [ha_eq]; exact hself t₀ a ha
      have hfin := hreach hr ha_mem
      rw [hb_eq] at hfin; exact hfin
    have hkb : (⟨b, hb⟩ : Fin k) ∈ rowSet k := by
      have hk_eq : k = t₀ + (k - t₀) := by omega
      have hrc := congrArg (fun n ↦ rowSet n) hk_eq
      rw [hrc, hconst (k - t₀)]; simpa [rowSet] using ht₀b
    simpa [rowSet, transClosureMat_def, M] using hkb

/-! ### Section 4: Static Simulation Tables (`SimTables`) -/

/-- Number of AST nodes `m = I.succedent.astSize` read from token `k * k` of `enc`. -/
def astLen (k : ℕ) (enc : List Bool) : ℕ := nthUnaryToken enc (k * k)

lemma astLen_def (k : ℕ) (enc : List Bool) : astLen k enc = nthUnaryToken enc (k * k) := by rfl

/-- AST preorder tag of node `u` read from `enc`. -/
def tagAt (k : ℕ) (enc : List Bool) (u : ℕ) : ℕ := nthUnaryToken enc (k * k + 1 + 2 * u)

lemma tagAt_def (k : ℕ) (enc : List Bool) (u : ℕ) :
    tagAt k enc u = nthUnaryToken enc (k * k + 1 + 2 * u) := by rfl

/-- AST preorder payload of node `u` read from `enc`. -/
def payloadAt (k : ℕ) (enc : List Bool) (u : ℕ) : ℕ := nthUnaryToken enc (k * k + 1 + 2 * u + 1)

lemma payloadAt_def (k : ℕ) (enc : List Bool) (u : ℕ) :
    payloadAt k enc u = nthUnaryToken enc (k * k + 1 + 2 * u + 1) := by rfl

/-- Star-normalized AST payload of node `u`: collapses modal standpoints reachable from `star`
(recorded in `normReach`) to `starIdx`. -/
def normPayloadAt (k starIdx : ℕ) (enc normReach : List Bool) (u : ℕ) : ℕ :=
  let tg := tagAt k enc u
  let pl := payloadAt k enc u
  if decide (tg = 4) || decide (tg = 5) then
    if normReach.getD pl false then starIdx else pl
  else pl

lemma normPayloadAt_def (k starIdx : ℕ) (enc normReach : List Bool) (u : ℕ) :
    normPayloadAt k starIdx enc normReach u =
      (let tg := tagAt k enc u
      let pl := payloadAt k enc u
      if decide (tg = 4) || decide (tg = 5) then
        if normReach.getD pl false then starIdx else pl
      else pl) := by rfl

private def antAdjMat (k : ℕ) (enc : List Bool) : List Bool :=
  (List.range (k * k)).map fun p ↦ decide (0 < nthUnaryToken enc p)

private def normReachOf (k starIdx : ℕ) (enc : List Bool) : List Bool :=
  let tc := transClosureMat k (antAdjMat k enc)
  (List.range k).map fun s ↦ tc.getD (starIdx * k + s) false

private def normAdjMat (k starIdx : ℕ) (antAdj normReach : List Bool) : List Bool :=
  (List.range (k * k)).map fun p ↦
    let a := p / k
    let b := p % k
    decide (b ≠ starIdx) &&
      (List.range k).any fun a₀ ↦
        (List.range k).any fun b₀ ↦
          antAdj.getD (a₀ * k + b₀) false &&
            decide ((if normReach.getD a₀ false then starIdx else a₀) = a) &&
            decide ((if normReach.getD b₀ false then starIdx else b₀) = b)

private def isEndStep (k : ℕ) (enc : List Bool) (t : ℕ) (cur : List Bool) : List Bool :=
  let m := astLen k enc
  let u := m - 1 - t
  (List.range (m * (m + 1))).map fun p ↦
    let r := p / (m + 1)
    let e := p % (m + 1)
    if decide (r = u) then
      let tg := tagAt k enc u
      if decide (tg = 0) || decide (tg = 1) then decide (e = u + 1)
      else if decide (tg = 4) || decide (tg = 5) then cur.getD ((u + 1) * (m + 1) + e) false
      else (List.range (m + 1)).any fun mid ↦
        cur.getD ((u + 1) * (m + 1) + mid) false && cur.getD (mid * (m + 1) + e) false
    else cur.getD p false

private def isEndMatOf (k : ℕ) (enc : List Bool) : List Bool :=
  iterUnary (fun q ↦ isEndStep k q.1.1 q.1.2 q.2)
    (fun e ↦ List.replicate (astLen k e * (astLen k e + 1)) false) enc (astLen k enc)

private def eqMatOf (k starIdx : ℕ) (enc normReach isEndMat : List Bool) : List Bool :=
  let m := astLen k enc
  (List.range (m * m)).map fun p ↦
    let u := p / m
    let v := p % m
    (List.range (m + 1)).any fun e ↦
      decide (u ≤ e) && decide (v + (e - u) ≤ m) &&
        isEndMat.getD (u * (m + 1) + e) false &&
        isEndMat.getD (v * (m + 1) + (v + (e - u))) false &&
        (List.range (e - u)).all fun d ↦
          decide (tagAt k enc (u + d) = tagAt k enc (v + d)) &&
            decide (normPayloadAt k starIdx enc normReach (u + d) =
              normPayloadAt k starIdx enc normReach (v + d))

/-- Precomputed static Boolean lookup tables derived from `encodeStandpointImplication S I` for
polynomial-time simulation of `proofSearch` on `I.normalizeStar star`. -/
structure SimTables where
  /-- Length-`k` bitvector recording standpoints reachable from `star` in `I.antecedent`. -/
  normReach : List Bool
  /-- Length-`k * k` matrix encoding `ReachInGamma (I.normalizeStar star).antecedent`. -/
  reachMat : List Bool
  /-- Length-`m * (m + 1)` matrix marking subtree spans `e = u + (subf u).astSize`. -/
  isEndMat : List Bool
  /-- Length-`m * m` matrix testing equality of normalized subformulas at AST nodes `u, v`. -/
  eqMat : List Bool

/-- Prefix-free bit-string encoding of `SimTables` as nested pairs of `List Bool`. -/
def encodeSimTables (t : SimTables) : List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) :=
  encodeProdList (encodeProdList (id : List Bool → List Bool) id)
    (encodeProdList (id : List Bool → List Bool) id)
    ((t.normReach, t.reachMat), (t.isEndMat, t.eqMat))

lemma encodeSimTables_def (t : SimTables) :
    encodeSimTables t =
      encodeProdList (encodeProdList (id : List Bool → List Bool) id)
        (encodeProdList (id : List Bool → List Bool) id)
        ((t.normReach, t.reachMat), (t.isEndMat, t.eqMat)) := by rfl

/-- Builds `SimTables` directly from the unary bit-string `enc`, parameters `k` and `starIdx`. -/
def simTablesOfBits (k starIdx : ℕ) (enc : List Bool) : SimTables :=
  let antAdj := antAdjMat k enc
  let normReach := normReachOf k starIdx enc
  let reachMat := transClosureMat k (normAdjMat k starIdx antAdj normReach)
  let isEndMat := isEndMatOf k enc
  let eqMat := eqMatOf k starIdx enc normReach isEndMat
  ⟨normReach, reachMat, isEndMat, eqMat⟩

private lemma simTablesOfBits_def (k starIdx : ℕ) (enc : List Bool) :
    simTablesOfBits k starIdx enc =
      (let antAdj := antAdjMat k enc
      let normReach := normReachOf k starIdx enc
      let reachMat := transClosureMat k (normAdjMat k starIdx antAdj normReach)
      let isEndMat := isEndMatOf k enc
      let eqMat := eqMatOf k starIdx enc normReach isEndMat
      ⟨normReach, reachMat, isEndMat, eqMat⟩) := by rfl

/-- Static simulation tables associated with `I : StandpointImplication ℕ S` and `star : S`. -/
noncomputable def simTables (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) : SimTables :=
  simTablesOfBits (Fintype.card S) (standpointEquivFin S star).1
    (encodeStandpointImplication S I)

lemma simTables_def (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S) :
    simTables S star I =
      simTablesOfBits (Fintype.card S) (standpointEquivFin S star).1
        (encodeStandpointImplication S I) := by rfl

private lemma poly_astLen {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} (hf : ComputableInPolyTime ea id f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ astLen k (f x)) :=
  ((hf.prodMk (pconst (k * k))).comp computableInPolyTime_nthUnaryToken).of_eq fun x ↦
    (astLen_def k (f x)).symm

private lemma poly_tagAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} {u : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ tagAt k (f x) (u x)) :=
  ((hf.prodMk (padd (pconst (k * k + 1)) (pmul (pconst 2) hu))).comp
    computableInPolyTime_nthUnaryToken).of_eq fun x ↦ (tagAt_def k (f x) (u x)).symm

private lemma poly_payloadAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (k : ℕ)
    {f : α → List Bool} {u : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ payloadAt k (f x) (u x)) :=
  ((hf.prodMk (padd (padd (pconst (k * k + 1)) (pmul (pconst 2) hu)) (pconst 1))).comp
    computableInPolyTime_nthUnaryToken).of_eq fun x ↦ (payloadAt_def k (f x) (u x)).symm

private lemma poly_normPayloadAt {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (k starIdx : ℕ) {f nr : α → List Bool} {u : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hnr : ComputableInPolyTime ea id nr)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ normPayloadAt k starIdx (f x) (nr x) (u x)) := by
  have htg := poly_tagAt k hf hu
  have hpl := poly_payloadAt k hf hu
  exact (ComputableInPolyTime.ite ((peq htg (pconst 4)).or (peq htg (pconst 5)))
    (ComputableInPolyTime.ite (pgetD hnr hpl) (pconst starIdx) hpl) hpl).of_eq fun x ↦
      (normPayloadAt_def k starIdx (f x) (nr x) (u x)).symm

private lemma poly_antAdjMat (k : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) id (antAdjMat k) :=
  ((pconst (ea := id) (k * k)).build_bool_list
    (plt (pconst 0) computableInPolyTime_nthUnaryToken)).of_eq fun _ ↦ rfl

private lemma poly_normReachOf (k starIdx : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) id (normReachOf k starIdx) :=
  ((computableInPolyTime_transClosureMat k (poly_antAdjMat k)).comp
    ((pconst (ea := id) k).build_bool_list
      (pgetD pfst (padd (pconst (starIdx * k)) psnd)))).of_eq fun _ ↦ rfl

private lemma poly_normAdjMat (k starIdx : ℕ) :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) id) id
      (fun q : List Bool × List Bool ↦ normAdjMat k starIdx q.1 q.2) := by
  let enc0 := encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool)
  let encP := encodeProdList enc0 unaryUnit
  let encB := encodeProdList (encodeProdList encP unaryUnit) unaryUnit
  have ha : ComputableInPolyTime encB unaryUnit (fun r ↦ r.1.1.2 / k) :=
    pdiv (pfst.comp (pfst.comp psnd)) (pconst k)
  have hb : ComputableInPolyTime encB unaryUnit (fun r ↦ r.1.1.2 % k) :=
    pmod (pfst.comp (pfst.comp psnd)) (pconst k)
  have ha0 : ComputableInPolyTime encB unaryUnit (fun r ↦ r.1.2) := pfst.comp psnd
  have hant : ComputableInPolyTime encB id (fun r ↦ r.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp pfst))
  have hnr : ComputableInPolyTime encB id (fun r ↦ r.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp psnd))
  have hinner : ComputableInPolyTime encB encodeBool
      (fun r ↦ r.1.1.1.1.getD (r.1.2 * k + r.2) false &&
        decide ((if r.1.1.1.2.getD r.1.2 false then starIdx else r.1.2) = r.1.1.2 / k) &&
        decide ((if r.1.1.1.2.getD r.2 false then starIdx else r.2) = r.1.1.2 % k)) :=
    ((pgetD hant (padd (pmul ha0 (pconst k)) psnd)).and
      (peq (ComputableInPolyTime.ite (pgetD hnr ha0) (pconst starIdx) ha0) ha)).and
      (peq (ComputableInPolyTime.ite (pgetD hnr psnd) (pconst starIdx) psnd) hb)
  have hbNe : ComputableInPolyTime encP encodeBool
      (fun q : (List Bool × List Bool) × ℕ ↦ decide (q.2 % k ≠ starIdx)) :=
    (peq (pmod psnd (pconst k)) (pconst starIdx)).not.of_eq fun _ ↦ by simp [decide_not]
  exact ((pconst (ea := enc0) (k * k)).build_bool_list
    (hbNe.and ((pconst k).exists_lt ((pconst k).exists_lt hinner)))).of_eq fun _ ↦ rfl

private lemma nthUnaryToken_le_length (L : List Bool) (r : ℕ) :
    nthUnaryToken L r ≤ L.length := by
  rw [nthUnaryToken_def]
  exact (List.length_filter_le _ _).trans (by simp)

private lemma poly_isEndMatOf (k : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) id (isEndMatOf k) := by
  let encS := encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
    (id : List Bool → List Bool)
  let encP := encodeProdList encS unaryUnit
  let encM := encodeProdList encP unaryUnit
  have hmS := poly_astLen k (pfst.comp pfst : ComputableInPolyTime encS id (fun q ↦ q.1.1))
  have hmP : ComputableInPolyTime encP unaryUnit (fun q ↦ astLen k q.1.1.1) := pfst.comp hmS
  have huP : ComputableInPolyTime encP unaryUnit (fun q ↦ astLen k q.1.1.1 - 1 - q.1.1.2) :=
    psub (psub hmP (pconst 1)) (pfst.comp (pfst.comp psnd))
  have hm1P := padd hmP (pconst 1)
  have hrP := pdiv psnd hm1P
  have heP := pmod psnd hm1P
  have hcurP : ComputableInPolyTime encP id (fun q ↦ q.1.2) := pfst.comp psnd
  have htgP := poly_tagAt k (pfst.comp (pfst.comp pfst)) huP
  have hmid : ComputableInPolyTime encM encodeBool
      (fun r ↦ r.1.1.2.getD ((astLen k r.1.1.1.1 - 1 - r.1.1.1.2 + 1) *
          (astLen k r.1.1.1.1 + 1) + r.2) false &&
        r.1.1.2.getD (r.2 * (astLen k r.1.1.1.1 + 1) + r.1.2 % (astLen k r.1.1.1.1 + 1)) false) :=
    (pgetD (pfst.comp hcurP)
      (padd (pmul (padd (pfst.comp huP) (pconst 1)) (pfst.comp hm1P)) psnd)).and
      (pgetD (pfst.comp hcurP) (padd (pmul psnd (pfst.comp hm1P)) (pfst.comp heP)))
  have hbody := ComputableInPolyTime.ite (peq hrP huP)
    (ComputableInPolyTime.ite ((peq htgP (pconst 0)).or (peq htgP (pconst 1)))
      (peq heP (padd huP (pconst 1)))
      (ComputableInPolyTime.ite ((peq htgP (pconst 4)).or (peq htgP (pconst 5)))
        (pgetD hcurP (padd (pmul (padd huP (pconst 1)) hm1P) heP))
        (hm1P.exists_lt hmid)))
    (pgetD hcurP psnd)
  have hstep : ComputableInPolyTime encS id
      (fun q : (List Bool × ℕ) × List Bool ↦ isEndStep k q.1.1 q.1.2 q.2) :=
    ((pmul hmS (padd hmS (pconst 1))).build_bool_list hbody).of_eq fun _ ↦ rfl
  have hm0 := poly_astLen k (computableInPolyTime_id id)
  have hinit : ComputableInPolyTime (id : List Bool → List Bool) id
      (fun e ↦ List.replicate (astLen k e * (astLen k e + 1)) false) :=
    ((pmul hm0 (padd hm0 (pconst 1))).prodMk (pconst false)).comp
      computableInPolyTime_list_replicate
  have hlen : ∀ (e : List Bool) (j : ℕ), j ≤ astLen k e →
      (iterUnary (fun q ↦ isEndStep k q.1.1 q.1.2 q.2)
        (fun e ↦ List.replicate (astLen k e * (astLen k e + 1)) false) e j).length ≤
        (Polynomial.X * (Polynomial.X + 1)).eval e.length := fun e j _ ↦ by
    have hmle : astLen k e ≤ e.length := nthUnaryToken_le_length e (k * k)
    cases j with
    | zero =>
      rw [iterUnary_zero]; simp only [List.length_replicate, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]; nlinarith
    | succ _ =>
      rw [iterUnary_succ]; dsimp only [isEndStep]; simp only [List.length_map, List.length_range,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add, Polynomial.eval_one]
      nlinarith
  exact (hm0.iterate_unary hinit hstep (Polynomial.X * (Polynomial.X + 1)) hlen).of_eq fun _ ↦ rfl

private lemma poly_eqMatOf (k starIdx : ℕ) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (id : List Bool → List Bool) id) id) id
      (fun q : (List Bool × List Bool) × List Bool ↦ eqMatOf k starIdx q.1.1 q.1.2 q.2) := by
  let enc0 := encodeProdList
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (id : List Bool → List Bool)
  let encP := encodeProdList enc0 unaryUnit
  let encE := encodeProdList encP unaryUnit
  let encD := encodeProdList encE unaryUnit
  have hm0 := poly_astLen k (pfst.comp pfst : ComputableInPolyTime enc0 id (fun q ↦ q.1.1))
  have hmE : ComputableInPolyTime encE unaryUnit (fun r ↦ astLen k r.1.1.1.1) :=
    pfst.comp (pfst.comp hm0)
  have huE := pdiv (pfst.comp psnd) hmE
  have hvE := pmod (pfst.comp psnd) hmE
  have hisEndE : ComputableInPolyTime encE id (fun r ↦ r.1.1.2) := pfst.comp (pfst.comp psnd)
  have hencD : ComputableInPolyTime encD id (fun s ↦ s.1.1.1.1.1) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp pfst)))
  have hnrD : ComputableInPolyTime encD id (fun s ↦ s.1.1.1.1.2) :=
    pfst.comp (pfst.comp (pfst.comp (pfst.comp psnd)))
  have huD : ComputableInPolyTime encD unaryUnit (fun s ↦ s.1.1.2 / astLen k s.1.1.1.1.1) :=
    pfst.comp huE
  have hvD : ComputableInPolyTime encD unaryUnit (fun s ↦ s.1.1.2 % astLen k s.1.1.1.1.1) :=
    pfst.comp hvE
  have hdPred :=
    (peq (poly_tagAt k hencD (padd huD psnd)) (poly_tagAt k hencD (padd hvD psnd))).and
      (peq (poly_normPayloadAt k starIdx hencD hnrD (padd huD psnd))
        (poly_normPayloadAt k starIdx hencD hnrD (padd hvD psnd)))
  have hePred :=
    ((((ple huE psnd).and (ple (padd hvE (psub psnd huE)) hmE)).and
      (pgetD hisEndE (padd (pmul huE (padd hmE (pconst 1))) psnd))).and
      (pgetD hisEndE (padd (pmul hvE (padd hmE (pconst 1)))
        (padd hvE (psub psnd huE))))).and
      ((psub psnd huE).forall_lt hdPred)
  exact ((pmul hm0 hm0).build_bool_list
    ((padd (pfst.comp hm0) (pconst 1)).exists_lt hePred)).of_eq fun _ ↦ rfl

theorem computableInPolyTime_simTablesOfBits (k starIdx : ℕ) :
    ComputableInPolyTime (id : List Bool → List Bool) encodeSimTables
      (simTablesOfBits k starIdx) := by
  have hant := poly_antAdjMat k
  have hnr := poly_normReachOf k starIdx
  have hrm := computableInPolyTime_transClosureMat k
    ((hant.prodMk hnr).comp (poly_normAdjMat k starIdx))
  have hem := poly_isEndMatOf k
  have heq := (((computableInPolyTime_id id).prodMk hnr).prodMk hem).comp (poly_eqMatOf k starIdx)
  let enc4 := encodeProdList
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
    (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
  let hid4 : ComputableInPolyTime enc4
      (id : List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) → List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool))) enc4 :=
    (computableInPolyTime_id (id : List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)) →
      List ((Bool ⊕ Bool) ⊕ (Bool ⊕ Bool)))).reencode fun _ ↦ rfl
  exact (((hnr.prodMk hrm).prodMk (hem.prodMk heq)).comp hid4).of_encode_eq fun enc ↦ by
    rw [encodeSimTables_def, simTablesOfBits_def]; rfl

theorem computableInPolyTime_simTables (S : Type) [Fintype S] (star : S) :
    ComputableInPolyTime (encodeStandpointImplication S) encodeSimTables (simTables S star) :=
  ((standpointImplication_encode_id S).comp
    (computableInPolyTime_simTablesOfBits (Fintype.card S) (standpointEquivFin S star).1)).of_eq
      fun I ↦ (simTables_def S star I).symm

lemma computableInPolyTime_simTables_normReach :
    ComputableInPolyTime encodeSimTables (id : List Bool → List Bool) SimTables.normReach :=
  (computableInPolyTime_filterMap fun c : (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool) ↦
    match c with | .inl (.inl b) => some b | _ => none).reencode fun t ↦ by
      simp [encodeSimTables_def, encodeProdList_def, Function.comp_def]

lemma computableInPolyTime_simTables_reachMat :
    ComputableInPolyTime encodeSimTables (id : List Bool → List Bool) SimTables.reachMat :=
  (computableInPolyTime_filterMap fun c : (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool) ↦
    match c with | .inl (.inr b) => some b | _ => none).reencode fun t ↦ by
      simp [encodeSimTables_def, encodeProdList_def, Function.comp_def]

lemma computableInPolyTime_simTables_isEndMat :
    ComputableInPolyTime encodeSimTables (id : List Bool → List Bool) SimTables.isEndMat :=
  (computableInPolyTime_filterMap fun c : (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool) ↦
    match c with | .inr (.inl b) => some b | _ => none).reencode fun t ↦ by
      simp [encodeSimTables_def, encodeProdList_def, Function.comp_def]

lemma computableInPolyTime_simTables_eqMat :
    ComputableInPolyTime encodeSimTables (id : List Bool → List Bool) SimTables.eqMat :=
  (computableInPolyTime_filterMap fun c : (Bool ⊕ Bool) ⊕ (Bool ⊕ Bool) ↦
    match c with | .inr (.inr b) => some b | _ => none).reencode fun t ↦ by
      simp [encodeSimTables_def, encodeProdList_def, Function.comp_def]

section SimTablesSpecs

private lemma preorderTokens_getD_encode {S : Type} [Fintype S]
    (I : StandpointImplication ℕ S) (idx : ℕ) :
    nthUnaryToken (encodeStandpointImplication S I) (Fintype.card S * Fintype.card S + 1 + idx) =
      (I.succedent.preorderTokens (standpointEquivFin S)).getD idx 0 := by
  rw [nthUnaryToken_encodeStandpointImplication, StandpointImplication.encodingTokens_def,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
  have hlen : (StandpointImplication.antecedentTokens I.antecedent ++
      [I.succedent.astSize]).length = Fintype.card S * Fintype.card S + 1 := by simp
  simp only [hlen, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

private lemma getElem_subformulaList_normalizeStar {S : Type} (star : S)
    (I : StandpointImplication ℕ S) {u : ℕ} (hu : u < I.succedent.astSize) :
    (I.normalizeStar star).succedent.subformulaList[u]'(by
        simp [StandpointImplication.astSize_normalizeStar, hu]) =
      (I.succedent.subformulaList[u]'(by simp [hu])).mapStandpoints (fun x ↦
        by classical exact if ReachInGamma I.antecedent star x then star else x) := by
  have hsub := congrArg StandpointImplication.succedent (I.normalizeStar_def star)
  dsimp only at hsub
  have heq : ∀ {φ₁ φ₂ : Formula ℕ S}, φ₁ = φ₂ → ∀ h₁ h₂,
      φ₁.subformulaList[u]'h₁ = φ₂.subformulaList[u]'h₂ := fun h _ _ ↦ by subst h; rfl
  rw [heq hsub _ (by simp [Formula.subformulaList_mapStandpoints, hu])]
  simp [Formula.subformulaList_mapStandpoints]

private lemma getD_antAdjMat_iff (S : Type) [Fintype S] (I : StandpointImplication ℕ S)
    {a b : ℕ} (ha : a < Fintype.card S) (hb : b < Fintype.card S) :
    (antAdjMat (Fintype.card S) (encodeStandpointImplication S I)).getD
        (a * Fintype.card S + b) false = true ↔
      (⟨(standpointEquivFin S).symm ⟨a, ha⟩,
        (standpointEquivFin S).symm ⟨b, hb⟩⟩ : Sharpening S) ∈ I.antecedent := by
  classical
  let k := Fintype.card S
  let eS := standpointEquivFin S
  let γ : Sharpening S := ⟨eS.symm ⟨a, ha⟩, eS.symm ⟨b, hb⟩⟩
  obtain ⟨hidx, _, _⟩ := div_mod_mul_add ha hb
  dsimp only [antAdjMat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, decide_eq_true_eq]
  rw [nthUnaryToken_encodeStandpointImplication]
  have hlen : a * k + b < (StandpointImplication.antecedentTokens I.antecedent).length := by
    simpa [StandpointImplication.length_antecedentTokens] using hidx
  rw [StandpointImplication.encodingTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hlen, ← List.getD_eq_getElem?_getD,
    StandpointImplication.antecedentTokens_def, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hidx, Option.map_some, Option.getD_some]
  obtain ⟨_, hdiv, hmod⟩ := div_mod_mul_add ha hb
  have hdivk : (a * k + b) / k = a := hdiv
  have hmodk : (a * k + b) % k = b := hmod
  have hak : a < k := ha
  have hbk : b < k := hb
  simp only [show Fintype.card S = k from rfl, hdivk, hmodk]
  by_cases hmem : γ ∈ I.antecedent <;> simp [hak, hbk, γ, eS, hmem]

lemma length_normReach (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S) :
    (simTables S star I).normReach.length = Fintype.card S := by
  rw [simTables_def S star I, simTablesOfBits_def]; dsimp only [normReachOf]; simp

theorem normReach_getD_iff (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S)
    {s : ℕ} (hs : s < Fintype.card S) :
    (simTables S star I).normReach.getD s false = true ↔
      ReachInGamma I.antecedent star ((standpointEquivFin S).symm ⟨s, hs⟩) := by
  rw [simTables_def, simTablesOfBits_def]
  dsimp only [normReachOf]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs, Option.map_some,
    Option.getD_some]
  have hstar : (standpointEquivFin S star).1 < Fintype.card S := (standpointEquivFin S star).2
  have htc := getD_transClosureMat_iff I.antecedent
    (antAdjMat (Fintype.card S) (encodeStandpointImplication S I))
    (fun a b ha hb ↦ getD_antAdjMat_iff S I ha hb) hstar hs
  simpa using htc

lemma length_reachMat (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S) :
    (simTables S star I).reachMat.length = Fintype.card S * Fintype.card S := by
  rw [simTables_def S star I, simTablesOfBits_def]; exact length_transClosureMat _ _

theorem reachMat_getD_iff (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S)
    {a b : ℕ} (ha : a < Fintype.card S) (hb : b < Fintype.card S) :
    (simTables S star I).reachMat.getD (a * Fintype.card S + b) false = true ↔
      ReachInGamma (I.normalizeStar star).antecedent ((standpointEquivFin S).symm ⟨a, ha⟩)
        ((standpointEquivFin S).symm ⟨b, hb⟩) := by
  classical
  let k := Fintype.card S
  let eS := standpointEquivFin S
  let starIdx := (eS star).1
  rw [simTables_def, simTablesOfBits_def]
  dsimp only
  refine getD_transClosureMat_iff (I.normalizeStar star).antecedent _
    (fun a' b' ha' hb' ↦ ?_) ha hb
  obtain ⟨hidx, hdiv, hmod⟩ := div_mod_mul_add ha' hb'
  dsimp only [normAdjMat]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
    Option.map_some, Option.getD_some, hdiv, hmod]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  rw [StandpointImplication.normalizeStar_def]
  dsimp only
  simp only [Finset.mem_filter, Finset.mem_image]
  have hnrMap : ∀ x (hx : x < k),
      (if (normReachOf k starIdx (encodeStandpointImplication S I)).getD x false = true
        then starIdx else x) =
      (eS (if ReachInGamma I.antecedent star (eS.symm ⟨x, hx⟩)
        then star else eS.symm ⟨x, hx⟩)).1 := by
    intro x hx
    have h := normReach_getD_iff S star I hx
    rw [simTables_def, simTablesOfBits_def] at h; dsimp only at h
    change (normReachOf k starIdx (encodeStandpointImplication S I)).getD x false = true ↔
      ReachInGamma I.antecedent star (eS.symm ⟨x, hx⟩) at h
    by_cases hxR : ReachInGamma I.antecedent star (eS.symm ⟨x, hx⟩)
    · simp only [hxR, ↓reduceIte, h.mpr hxR]; rfl
    · have hf : (normReachOf k starIdx (encodeStandpointImplication S I)).getD x false ≠ true :=
        mt h.mp hxR
      simp only [hxR, ↓reduceIte, Equiv.apply_symm_apply]
      split_ifs with hc
      · exact absurd hc hf
      · rfl
  constructor
  · rintro ⟨hb_ne, a₀, ha₀, b₀, hb₀, ⟨hant, hma⟩, hmb⟩
    have hγ₀ := (getD_antAdjMat_iff S I ha₀ hb₀).mp hant
    refine ⟨⟨⟨eS.symm ⟨a₀, ha₀⟩, eS.symm ⟨b₀, hb₀⟩⟩, hγ₀, ?_⟩, ?_⟩
    · ext
      · exact eS.injective (Fin.ext (by
          simpa [eS] using (hnrMap a₀ ha₀).symm.trans hma))
      · exact eS.injective (Fin.ext (by
          simpa [eS] using (hnrMap b₀ hb₀).symm.trans hmb))
    · exact fun heq ↦ hb_ne (by simpa [eS] using congrArg (fun s ↦ (eS s).1) heq)
  · rintro ⟨⟨γ₀, hγ₀, hmap⟩, hne⟩
    let a₀ := (eS γ₀.lhs).1
    let b₀ := (eS γ₀.rhs).1
    have ha₀ : a₀ < k := (eS γ₀.lhs).2
    have hb₀ : b₀ < k := (eS γ₀.rhs).2
    have ha₀_eq : eS.symm ⟨a₀, ha₀⟩ = γ₀.lhs := by simp [a₀]
    have hb₀_eq : eS.symm ⟨b₀, hb₀⟩ = γ₀.rhs := by simp [b₀]
    have hant := (getD_antAdjMat_iff S I ha₀ hb₀).mpr (by rw [ha₀_eq, hb₀_eq]; exact hγ₀)
    have hlhs : (eS (if ReachInGamma I.antecedent star γ₀.lhs then star else γ₀.lhs)).1 = a' := by
      simpa [eS] using congrArg (fun δ : Sharpening S ↦ (eS δ.lhs).1) hmap
    have hrhs : (eS (if ReachInGamma I.antecedent star γ₀.rhs then star else γ₀.rhs)).1 = b' := by
      simpa [eS] using congrArg (fun δ : Sharpening S ↦ (eS δ.rhs).1) hmap
    have hma : (if (normReachOf k starIdx (encodeStandpointImplication S I)).getD a₀ false
        then starIdx else a₀) = a' := by
      rw [hnrMap a₀ ha₀, ha₀_eq]; exact hlhs
    have hmb : (if (normReachOf k starIdx (encodeStandpointImplication S I)).getD b₀ false
        then starIdx else b₀) = b' := by
      rw [hnrMap b₀ hb₀, hb₀_eq]; exact hrhs
    exact ⟨fun heq ↦ hne (eS.injective (Fin.ext (by simpa [starIdx, eS] using heq))),
      a₀, ha₀, b₀, hb₀, ⟨⟨hant, hma⟩, hmb⟩⟩

theorem astLen_encodeStandpointImplication (S : Type) [Fintype S]
    (I : StandpointImplication ℕ S) :
    astLen (Fintype.card S) (encodeStandpointImplication S I) = I.succedent.astSize := by
  rw [astLen_def, nthUnaryToken_encodeStandpointImplication S I,
    StandpointImplication.encodingTokens_def, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

theorem tagAt_encodeStandpointImplication (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) {u : ℕ} (hu : u < I.succedent.astSize) :
    tagAt (Fintype.card S) (encodeStandpointImplication S I) u =
      ((I.normalizeStar star).succedent.subformulaList[u]'(by
        simp [StandpointImplication.astSize_normalizeStar, hu])).headTag := by
  rw [tagAt_def, preorderTokens_getD_encode I (2 * u),
    (Formula.getD_preorderTokens_subformulaList (standpointEquivFin S) I.succedent hu).1,
    getElem_subformulaList_normalizeStar star I hu]
  cases I.succedent.subformulaList[u]'(by simp [hu]) <;> rfl

theorem normPayloadAt_encodeStandpointImplication (S : Type) [Fintype S] (star : S)
    (I : StandpointImplication ℕ S) {u : ℕ} (hu : u < I.succedent.astSize) :
    normPayloadAt (Fintype.card S) (standpointEquivFin S star).1
        (encodeStandpointImplication S I) (simTables S star I).normReach u =
      ((I.normalizeStar star).succedent.subformulaList[u]'(by
        simp [StandpointImplication.astSize_normalizeStar, hu])).headPayload
          (standpointEquivFin S) := by
  let eS := standpointEquivFin S
  have hspec := Formula.getD_preorderTokens_subformulaList eS I.succedent hu
  rw [normPayloadAt_def]
  dsimp only
  rw [tagAt_def, payloadAt_def, show Fintype.card S * Fintype.card S + 1 + 2 * u + 1 =
      Fintype.card S * Fintype.card S + 1 + (2 * u + 1) by omega,
    preorderTokens_getD_encode I (2 * u), preorderTokens_getD_encode I (2 * u + 1),
    hspec.1, hspec.2, getElem_subformulaList_normalizeStar star I hu]
  cases hψ : I.succedent.subformulaList[u]'(by simp [hu]) with
  | atom _ | negAtom _ | or _ _ | and _ _ => rfl
  | box s a | dia s a =>
    have hs : (eS s).1 < Fintype.card S := (eS s).2
    have hnr := normReach_getD_iff S star I hs
    rw [eS.symm_apply_apply s] at hnr
    simp only [Formula.headTag, Formula.headPayload, Formula.mapStandpoints_box,
      Formula.mapStandpoints_dia, decide_true, Bool.true_or, Bool.or_true, ↓reduceIte]
    split_ifs with h1 <;> simp_all [eS]

lemma length_isEndMat (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S) :
    (simTables S star I).isEndMat.length =
      I.succedent.astSize * (I.succedent.astSize + 1) := by
  rw [simTables_def, simTablesOfBits_def]; dsimp only [isEndMatOf]
  rw [astLen_encodeStandpointImplication]
  cases h : I.succedent.astSize with
  | zero => exact absurd I.succedent.one_le_astSize (by omega)
  | succ _ =>
    rw [iterUnary_succ]; dsimp only [isEndStep]; simp [astLen_encodeStandpointImplication, h]

theorem isEndMat_getD_iff (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S)
    {u e : ℕ} (hu : u < I.succedent.astSize) (he : e ≤ I.succedent.astSize) :
    (simTables S star I).isEndMat.getD (u * (I.succedent.astSize + 1) + e) false = true ↔
      e = u + ((I.normalizeStar star).succedent.subformulaList[u]'(by
        simp [StandpointImplication.astSize_normalizeStar, hu])).astSize := by
  let k := Fintype.card S; let eS := standpointEquivFin S
  let enc := encodeStandpointImplication S I; let φ := I.succedent; let m := φ.astSize
  have hm_eq : astLen k enc = m := astLen_encodeStandpointImplication S I
  let step : (List Bool × ℕ) × List Bool → List Bool := fun q ↦ isEndStep k q.1.1 q.1.2 q.2
  let init : List Bool → List Bool := fun e ↦ List.replicate (astLen k e * (astLen k e + 1)) false
  let E : ℕ → List Bool := fun t ↦ iterUnary step init enc t
  let P (t : ℕ) : Prop := t ≤ m → ∀ r e' (hr : r < m) (he' : e' ≤ m), m - t ≤ r →
    ((E t).getD (r * (m + 1) + e') false = true ↔
      e' = r + (φ.subformulaList[r]'(by simpa [m] using hr)).astSize)
  have hsub_ast : ∀ {w : ℕ} {c : Formula ℕ S} (hw : w < m),
      φ.subformulaList[w]? = some c →
      (φ.subformulaList[w]'(by simpa [m] using hw)).astSize = c.astSize := by
    intro w c hw hget
    have h1 := List.getElem?_eq_getElem (by simpa [m] using hw : w < φ.subformulaList.length)
    rw [hget] at h1; rw [Option.some.inj h1]
  have hinv : ∀ t, P t := Nat.rec (by intro _ r e' hr _ hmr; omega : P 0)
      (fun t ih ↦ by
    intro htm r e' hr he' hmr
    let u₀ := m - 1 - t
    have hu₀ : u₀ < m := by omega
    have hu₀φ : u₀ < φ.astSize := by simpa [m] using hu₀
    obtain ⟨_, hdiv, hmod⟩ := div_mod_mul_add (by omega : r < m + 1) (by omega : e' < m + 1)
    have hidx : r * (m + 1) + e' < m * (m + 1) := by nlinarith
    have hsucc : E (t + 1) = isEndStep k enc t (E t) := iterUnary_succ _ _ _ _
    rw [hsucc]; dsimp only [isEndStep]
    rw [hm_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
      Option.map_some, Option.getD_some, hdiv, hmod]
    change (if decide (r = u₀) = true then _ else (E t).getD (r * (m + 1) + e') false) =
        true ↔ _
    by_cases hru : r = u₀
    · subst hru
      simp only [decide_true, ↓reduceIte]
      have htg : tagAt k enc u₀ = (φ.subformulaList[u₀]'(by simp [hu₀φ])).headTag := by
        have h1 := tagAt_encodeStandpointImplication S star I hu₀φ
        rw [getElem_subformulaList_normalizeStar star I hu₀φ] at h1
        cases hψ : φ.subformulaList[u₀]'(by simp [hu₀φ]) <;> rw [hψ] at h1 <;> exact h1
      rw [htg]
      have hbin : ∀ a b : Formula ℕ S,
          (φ.subformulaList[u₀]'(by simp [hu₀φ])).astSize = 1 + a.astSize + b.astSize →
          (φ.subformulaList[u₀]'(by simp [hu₀φ])).subformulaList =
            (φ.subformulaList[u₀]'(by simp [hu₀φ])) :: (a.subformulaList ++ b.subformulaList) →
          (((List.range (m + 1)).any fun mid ↦
            (E t).getD ((u₀ + 1) * (m + 1) + mid) false &&
            (E t).getD (mid * (m + 1) + e') false) = true ↔
            e' = u₀ + (φ.subformulaList[u₀]'(by simp [hu₀φ])).astSize) := by
        intro a b hast hsub_eq
        have ha_pos : 1 ≤ a.astSize := a.one_le_astSize
        have hb_pos : 1 ≤ b.astSize := b.one_le_astSize
        have hm_eq_φ : φ.astSize = m := rfl
        obtain ⟨hle, hslice, _⟩ := Formula.subformulaList_slice_spec eS φ hu₀φ
        rw [hast] at hle
        have h1 := hslice 1 (by rw [hast]; omega)
        have h2 := hslice (a.astSize + 1) (by rw [hast]; omega)
        simp only [hsub_eq, List.getElem?_cons_succ] at h1 h2
        rw [List.getElem?_append_left (by simp only [Formula.length_subformulaList]; omega)] at h1
        rw [List.getElem?_append_right (by simp),
          show a.astSize - a.subformulaList.length = 0 by simp] at h2
        have hha : a.subformulaList[0]? = some a := by cases a <;> simp
        have hhb : b.subformulaList[0]? = some b := by cases b <;> simp
        have hu1m : u₀ + 1 < m := by omega
        have hm2m : u₀ + 1 + a.astSize < m := by omega
        have ha_ast := hsub_ast hu1m (h1.trans hha)
        have hb_ast := hsub_ast hm2m (by
          rw [show u₀ + 1 + a.astSize = u₀ + (a.astSize + 1) by omega]; exact h2.trans hhb)
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
        constructor
        · rintro ⟨mid, hmid, hm1, hm2⟩
          have hleft := (ih (by omega) (u₀ + 1) mid hu1m (by omega) (by omega)).mp hm1
          rw [ha_ast] at hleft; subst hleft
          have hright := (ih (by omega) (u₀ + 1 + a.astSize) e' hm2m he' (by omega)).mp hm2
          rw [hb_ast] at hright; rw [hright, hast]; omega
        · intro heq
          refine ⟨u₀ + 1 + a.astSize, by omega, ?_, ?_⟩
          · rw [ih (by omega) (u₀ + 1) (u₀ + 1 + a.astSize) hu1m (by omega) (by omega), ha_ast]
          · rw [ih (by omega) (u₀ + 1 + a.astSize) e' hm2m he' (by omega), hb_ast]; omega
      have hun : ∀ a : Formula ℕ S,
          (φ.subformulaList[u₀]'(by simp [hu₀φ])).astSize = 1 + a.astSize →
          (φ.subformulaList[u₀]'(by simp [hu₀φ])).subformulaList =
            (φ.subformulaList[u₀]'(by simp [hu₀φ])) :: a.subformulaList →
          ((E t).getD ((u₀ + 1) * (m + 1) + e') false = true ↔
            e' = u₀ + (φ.subformulaList[u₀]'(by simp [hu₀φ])).astSize) := by
        intro a hast hsub_eq
        have ha_pos : 1 ≤ a.astSize := a.one_le_astSize
        have hm_eq_φ : φ.astSize = m := rfl
        obtain ⟨hle, hslice, _⟩ := Formula.subformulaList_slice_spec eS φ hu₀φ
        rw [hast] at hle
        have h1 := hslice 1 (by rw [hast]; omega)
        simp only [hsub_eq, List.getElem?_cons_succ] at h1
        have hha : a.subformulaList[0]? = some a := by cases a <;> simp
        have hu1m : u₀ + 1 < m := by omega
        have ha_ast := hsub_ast hu1m (h1.trans hha)
        rw [ih (by omega) (u₀ + 1) e' hu1m he' (by omega), ha_ast, hast]; omega
      cases hψ : φ.subformulaList[u₀]'(by simp [hu₀φ]) with
      | atom _ | negAtom _ => exact iff_of_eq decide_eq_true_eq
      | box s a =>
        change (E t).getD ((u₀ + 1) * (m + 1) + e') false = true ↔ _
        simpa [hψ] using hun a (by rw [hψ]; rfl) (by rw [hψ, Formula.subformulaList_box])
      | dia s a =>
        change (E t).getD ((u₀ + 1) * (m + 1) + e') false = true ↔ _
        simpa [hψ] using hun a (by rw [hψ]; rfl) (by rw [hψ, Formula.subformulaList_dia])
      | or a b =>
        change ((List.range (m + 1)).any fun mid ↦
          (E t).getD ((u₀ + 1) * (m + 1) + mid) false &&
          (E t).getD (mid * (m + 1) + e') false) = true ↔ _
        simpa [hψ] using hbin a b (by rw [hψ]; rfl) (by rw [hψ, Formula.subformulaList_or])
      | and a b =>
        change ((List.range (m + 1)).any fun mid ↦
          (E t).getD ((u₀ + 1) * (m + 1) + mid) false &&
          (E t).getD (mid * (m + 1) + e') false) = true ↔ _
        simpa [hψ] using hbin a b (by rw [hψ]; rfl) (by rw [hψ, Formula.subformulaList_and])
    · simp only [decide_eq_true_eq, hru, ↓reduceIte]
      exact ih (by omega) r e' hr he' (by omega) : ∀ t, P t → P (t + 1))
  have hnorm_ast : ((I.normalizeStar star).succedent.subformulaList[u]'(by
      simp [StandpointImplication.astSize_normalizeStar, hu])).astSize =
      (φ.subformulaList[u]'(by simp [φ, hu])).astSize := by
    rw [getElem_subformulaList_normalizeStar star I hu, Formula.astSize_mapStandpoints]
  rw [hnorm_ast, simTables_def, simTablesOfBits_def]; dsimp only [isEndMatOf]; rw [hm_eq]
  exact hinv m le_rfl u e hu he (by omega)

lemma length_eqMat (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S) :
    (simTables S star I).eqMat.length = I.succedent.astSize * I.succedent.astSize := by
  rw [simTables_def S star I, simTablesOfBits_def]; dsimp only [eqMatOf]
  simp [astLen_encodeStandpointImplication]

theorem eqMat_getD_iff (S : Type) [Fintype S] (star : S) (I : StandpointImplication ℕ S)
    {u v : ℕ} (hu : u < I.succedent.astSize) (hv : v < I.succedent.astSize) :
    (simTables S star I).eqMat.getD (u * I.succedent.astSize + v) false = true ↔
      (I.normalizeStar star).succedent.subformulaList[u]'(by
          simp [StandpointImplication.astSize_normalizeStar, hu]) =
        (I.normalizeStar star).succedent.subformulaList[v]'(by
          simp [StandpointImplication.astSize_normalizeStar, hv]) := by
  let eS := standpointEquivFin S; let m := I.succedent.astSize
  let ψ := (I.normalizeStar star).succedent
  have hmψ : ψ.astSize = m := StandpointImplication.astSize_normalizeStar star I
  have huψ : u < ψ.astSize := hmψ ▸ hu; have hvψ : v < ψ.astSize := hmψ ▸ hv
  obtain ⟨hidx, hdiv, hmod⟩ := div_mod_mul_add hu hv
  rw [simTables_def, simTablesOfBits_def]; dsimp only [eqMatOf]
  rw [astLen_encodeStandpointImplication, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hidx, Option.map_some, Option.getD_some, hdiv, hmod]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true]
  constructor
  · rintro ⟨e, he, ⟨⟨⟨hue, hvem⟩, hisU⟩, hisV⟩, hall⟩
    have hisU' := (isEndMat_getD_iff S star I hu (e := e) (by omega)).mp (by
      simpa [simTables_def, simTablesOfBits_def] using hisU)
    have hisV' := (isEndMat_getD_iff S star I hv (e := v + (e - u)) (by omega)).mp (by
      simpa [simTables_def, simTablesOfBits_def] using hisV)
    have hsize : (ψ.subformulaList[u]'(by simp [huψ])).astSize =
        (ψ.subformulaList[v]'(by simp [hvψ])).astSize := by dsimp only [ψ] at *; omega
    refine Formula.eq_of_preorderTokens_slice eS huψ hvψ hsize fun d hd ↦ ?_
    have hd' : d < e - u := by dsimp only [ψ] at hd; omega
    have hud : u + d < I.succedent.astSize := by dsimp only [ψ] at hd; omega
    have hvd : v + d < I.succedent.astSize := by dsimp only [ψ] at hd; omega
    obtain ⟨ht, hp⟩ := hall d hd'
    have hg1 := Formula.getD_preorderTokens_subformulaList eS ψ (by rw [hmψ]; exact hud)
    have hg2 := Formula.getD_preorderTokens_subformulaList eS ψ (by rw [hmψ]; exact hvd)
    dsimp only at hg1 hg2
    rw [← tagAt_encodeStandpointImplication S star I hud] at hg1
    rw [← tagAt_encodeStandpointImplication S star I hvd] at hg2
    have hnp1 := normPayloadAt_encodeStandpointImplication S star I hud
    have hnp2 := normPayloadAt_encodeStandpointImplication S star I hvd
    rw [simTables_def, simTablesOfBits_def] at hnp1 hnp2; dsimp only at hnp1 hnp2
    rw [← hnp1] at hg1; rw [← hnp2] at hg2; dsimp only [ψ, eS]
    rw [hg1.1, hg2.1, hg1.2, hg2.2]; exact ⟨ht, hp⟩
  · intro heq
    let s := (ψ.subformulaList[u]'(by simp [huψ])).astSize
    have hleU : u + s ≤ m := hmψ ▸ (Formula.subformulaList_slice_spec eS ψ huψ).1
    have hleV : v + (ψ.subformulaList[v]'(by simp [hvψ])).astSize ≤ m :=
      hmψ ▸ (Formula.subformulaList_slice_spec eS ψ hvψ).1
    have hsize : (ψ.subformulaList[v]'(by simp [hvψ])).astSize = s := by rw [← heq]
    refine ⟨u + s, by omega, ⟨⟨⟨by omega, by omega⟩, ?_⟩, ?_⟩, fun d hd ↦ ?_⟩
    · simpa [simTables_def, simTablesOfBits_def, s] using
        (isEndMat_getD_iff S star I hu (e := u + s) (by omega)).mpr rfl
    · simpa [simTables_def, simTablesOfBits_def, s, show u + s - u = s by omega] using
        (isEndMat_getD_iff S star I hv (e := v + s) (by omega)).mpr (by rw [hsize])
    · have hd' : d < s := by omega
      have hsliceU := (Formula.subformulaList_slice_spec eS ψ huψ).2.1 d hd'
      have hsliceV := (Formula.subformulaList_slice_spec eS ψ hvψ).2.1 d
        (by rw [hsize]; exact hd')
      have hud : u + d < I.succedent.astSize := by omega
      have hvd : v + d < I.succedent.astSize := by omega
      have huψd : u + d < ψ.astSize := by rw [hmψ]; exact hud
      have hvψd : v + d < ψ.astSize := by rw [hmψ]; exact hvd
      have hsub_eq : ψ.subformulaList[u + d]'(by simp [huψd]) =
          ψ.subformulaList[v + d]'(by simp [hvψd]) := Option.some.inj (by
        rw [← List.getElem?_eq_getElem (by simp [huψd] : u + d < ψ.subformulaList.length),
          hsliceU, heq, ← hsliceV,
          List.getElem?_eq_getElem (by simp [hvψd] : v + d < ψ.subformulaList.length)])
      have htg1 := tagAt_encodeStandpointImplication S star I hud
      have htg2 := tagAt_encodeStandpointImplication S star I hvd
      have hnp1 := normPayloadAt_encodeStandpointImplication S star I hud
      have hnp2 := normPayloadAt_encodeStandpointImplication S star I hvd
      rw [simTables_def, simTablesOfBits_def] at hnp1 hnp2; dsimp only at hnp1 hnp2
      exact ⟨by rw [htg1, htg2, hsub_eq], by rw [hnp1, hnp2, hsub_eq]⟩

end SimTablesSpecs

end Papers.arxiv_2205_02749
