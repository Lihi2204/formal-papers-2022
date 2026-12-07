module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2203_09361.HornALCHOIQRewritingSize
public import Papers.arxiv_2203_09361.HornSROIQCorShift
import Papers.arxiv_2203_09361.HornALCHOIQAPI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Encoding Helpers and TBox Signature Pruning for Horn-ALCHOIQ

Provides binary bit-length helpers (`encNat_bits_length`, `encNat_le_self`, `encNat_pair_le`,
`encDatalogProgram_length_le_of_bounds`), TBox signature pruning (`HornALCHOIQTBox.pruneForUCQs`),
and syntactic/bit-length bounds `pruneForUCQs_bounds`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private theorem HornALCHOIQTBox.size_def (T : HornALCHOIQTBox) :
    T.size = T.concepts.length + T.roles.length + T.inds.length +
      T.axioms.foldr (fun ax acc =>
        (match ax with | .conj lhs _ => lhs.length + 2 | _ => 4) + acc) 0 + 1 := rfl

private theorem UCQ.size_def (uq : UCQ) :
    uq.size =
      uq.foldr (fun cq acc => cq.atoms.length + cq.terms.length + cq.exVars.length + 1 + acc) 0 +
        1 := rfl

/-! ### Basic Bit-Encoding Length Helpers -/

theorem len_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    omega

theorem enc_mem_le_encList {α : Type} (e : α ↪ List Bool) {l : List α} {x : α} (hx : x ∈ l) :
    (e x).length ≤ (encList e l).length := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    have h1 : (encList e (a :: tl)).length = 2 * (e a).length + 1 + (encList e tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl; omega

theorem encList_length_le {α : Type} (e : α ↪ List Bool) (l : List α) (M : ℕ)
    (hM : ∀ x ∈ l, (e x).length ≤ M) :
    (encList e l).length ≤ l.length * (2 * M + 2) + 1 := by
  induction l with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    have h1 : (encList e (a :: tl)).length = 2 * (e a).length + 1 + (encList e tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    have ha := hM a List.mem_cons_self
    have htl := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons]
    nlinarith

theorem encNat_bits_length (n : ℕ) : (encNat n).length = n.bits.length := rfl

theorem encNat_le_self (n : ℕ) : (encNat n).length ≤ n := by
  rw [encNat_bits_length]
  exact bits_length_le_of_lt_two_pow Nat.lt_two_pow_self

theorem encNat_le_of_le {a b : ℕ} (h : a ≤ b) : (encNat a).length ≤ (encNat b).length := by
  rw [encNat_bits_length]
  apply bits_length_le_of_lt_two_pow
  have hb := nat_lt_two_pow_bits_length b
  rw [← encNat_bits_length b] at hb
  omega

theorem encNat_mul_le (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  rw [encNat_bits_length]
  apply bits_length_le_of_lt_two_pow
  have ha := nat_lt_two_pow_bits_length a
  have hb := nat_lt_two_pow_bits_length b
  rw [← encNat_bits_length a] at ha
  rw [← encNat_bits_length b] at hb
  rw [pow_add]
  exact Nat.mul_lt_mul_of_le_of_lt ha.le hb (by positivity)

theorem encNat_pair_le (a b : ℕ) :
    (encNat (Nat.pair a b)).length ≤ 2 * max (encNat a).length (encNat b).length := by
  rw [encNat_bits_length]
  apply bits_length_le_of_lt_two_pow
  set K := max (encNat a).length (encNat b).length
  have ha : a < 2 ^ K := by
    have ha0 := nat_lt_two_pow_bits_length a
    rw [← encNat_bits_length a] at ha0
    exact ha0.trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hb : b < 2 ^ K := by
    have hb0 := nat_lt_two_pow_bits_length b
    rw [← encNat_bits_length b] at hb0
    exact hb0.trans_le (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hpair_lt : Nat.pair a b < 2 ^ (2 * K) := by
    have hsq : (max a b + 1) * (max a b + 1) ≤ 2 ^ (2 * K) := by
      have hm : max a b + 1 ≤ 2 ^ K := by omega
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul hm hm
    rcases lt_or_ge a b with hlt | hge
    · have hp : Nat.pair a b = b * b + a := by unfold Nat.pair; simp [hlt]
      have hm : b ≤ max a b := le_max_right _ _
      nlinarith
    · have hp : Nat.pair a b = a * a + a + b := by
        unfold Nat.pair; simp [Nat.not_lt.mpr hge]
      have hm : a ≤ max a b := le_max_left _ _
      nlinarith
  exact hpair_lt

theorem foldr_max_mem_or_zero (l : List ℕ) :
    l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact Or.inl rfl
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases le_total hd (tl.foldr max 0) with h | h
    · rw [max_eq_right h]
      rcases ih with hz | hm
      · exact Or.inl hz
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · rw [max_eq_left h]
      exact Or.inr List.mem_cons_self

theorem encPredSym_length_eq (p : PredSym) :
    (encPredSym p).length = 2 * (encNat p.id).length + 1 + (encNat p.arity).length := by
  cases p; exact length_encPair _

theorem encTerm_length_le (t : Term) :
    (encTerm t).length ≤
      1 + (match t with | .var v => (encNat v).length | .const c => (encNat c).length) := by
  cases t <;> simp [encTerm_def, mkEnc_def]

theorem encNat_le_encTerm_var (v : ℕ) : (encNat v).length ≤ (encTerm (.var v)).length := by
  simp [encTerm_def, mkEnc_def]

theorem encNat_le_encTerm_const (c : ℕ) : (encNat c).length ≤ (encTerm (.const c)).length := by
  simp [encTerm_def, mkEnc_def]

theorem encTerm_le_encAtom {a : Atom} {t : Term} (ht : t ∈ a.args) :
    (encTerm t).length ≤ (encAtom a).length := by
  have h1 : (encAtom a).length =
      2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length :=
    length_encPair _
  have h2 := enc_mem_le_encList encTerm ht
  omega

theorem encPredSym_le_encAtom (a : Atom) :
    (encPredSym a.pred).length ≤ (encAtom a).length := by
  have h1 : (encAtom a).length =
      2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length :=
    length_encPair _
  omega

theorem encAtom_le_encDatalogRule_head (r : DatalogRule) :
    (encAtom r.head).length ≤ (encDatalogRule r).length := by
  have h1 : (encDatalogRule r).length =
      2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length :=
    length_encPair _
  omega

theorem encAtom_le_encDatalogRule_body {r : DatalogRule} {l : Literal} (hl : l ∈ r.body) :
    (encAtom l.atom).length ≤ (encDatalogRule r).length := by
  have h1 : (encDatalogRule r).length =
      2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length :=
    length_encPair _
  have h2 := enc_mem_le_encList encLiteral hl
  have h3 : (encLiteral l).length =
      2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length :=
    length_encPair _
  omega

theorem encDatalogProgram_length_le_of_bounds (R : DatalogProgram)
    (B_len B_body B_ar B_pred B_term : ℕ)
    (h_len : R.length ≤ B_len)
    (h_body : ∀ r ∈ R, r.body.length ≤ B_body)
    (h_ar : ∀ r ∈ R, r.head.args.length ≤ B_ar ∧ ∀ l ∈ r.body, l.atom.args.length ≤ B_ar)
    (h_pred : ∀ r ∈ R, (encPredSym r.head.pred).length ≤ B_pred ∧
      ∀ l ∈ r.body, (encPredSym l.atom.pred).length ≤ B_pred)
    (h_term : ∀ r ∈ R, (∀ t ∈ r.head.args, (encTerm t).length ≤ B_term) ∧
      ∀ l ∈ r.body, ∀ t ∈ l.atom.args, (encTerm t).length ≤ B_term) :
    (encDatalogProgram R).length ≤
      B_len * (2 * ((2 * B_body + 2) * (2 * B_pred + B_ar * (2 * B_term + 2) + 6)) + 2) + 1 := by
  set B_atom := 2 * B_pred + B_ar * (2 * B_term + 2) + 2
  set B_rule := (2 * B_body + 2) * (B_atom + 4)
  have hatom_le : ∀ (a : Atom), a.args.length ≤ B_ar → (encPredSym a.pred).length ≤ B_pred →
      (∀ t ∈ a.args, (encTerm t).length ≤ B_term) → (encAtom a).length ≤ B_atom := by
    intro a har hpr ht
    have h1 : (encAtom a).length =
        2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length :=
      length_encPair _
    have h2 : (encList encTerm a.args).length ≤ B_ar * (2 * B_term + 2) + 1 :=
      (encList_length_le encTerm a.args B_term ht).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ har) 1)
    omega
  have hrule_le : ∀ r ∈ R, (encDatalogRule r).length ≤ B_rule := by
    intro r hr
    have hhd : (encAtom r.head).length ≤ B_atom :=
      hatom_le r.head (h_ar r hr).1 (h_pred r hr).1 (h_term r hr).1
    have hlit : ∀ l ∈ r.body, (encLiteral l).length ≤ B_atom + 3 := by
      intro l hl
      have ha : (encAtom l.atom).length ≤ B_atom :=
        hatom_le l.atom ((h_ar r hr).2 l hl) ((h_pred r hr).2 l hl) ((h_term r hr).2 l hl)
      have h1 : (encLiteral l).length =
          2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length :=
        length_encPair _
      have hb : (Turing.MultiTapeTM.encBool l.pos).length = 1 := by cases l.pos <;> rfl
      omega
    have hbd : (encList encLiteral r.body).length ≤ B_body * (2 * (B_atom + 3) + 2) + 1 :=
      (encList_length_le encLiteral r.body (B_atom + 3) hlit).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (h_body r hr)) 1)
    have hr1 : (encDatalogRule r).length =
        2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length :=
      length_encPair _
    have hexp : 2 * B_atom + 1 + (B_body * (2 * (B_atom + 3) + 2) + 1) ≤ B_rule := by
      dsimp only [B_rule]; nlinarith
    omega
  change (encList encDatalogRule R).length ≤ _
  exact (encList_length_le encDatalogRule R B_rule hrule_le).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ h_len) 1)

private theorem mem_foldr_union_finset {α β : Type*} [DecidableEq β]
    (f : α → Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) (∅ : Finset β) ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => ⟨hd, Or.inl rfl, h1⟩) (fun ⟨a, ha, h2⟩ => ⟨a, Or.inr ha,
      h2⟩),
      fun ⟨a, ha, hx⟩ => ha.elim (fun heq => Or.inl (heq ▸ hx)) (fun htl => Or.inr ⟨a, htl, hx⟩)⟩

private theorem mem_foldr_insert_finset {α β : Type*} [DecidableEq β]
    (f : α → β) (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => insert (f a) acc) (∅ : Finset β) ↔ ∃ a ∈ l, f a = x := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_insert, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun h1 => ⟨hd, Or.inl rfl, h1.symm⟩)
      (fun ⟨a, ha, h2⟩ => ⟨a, Or.inr ha, h2⟩),
      fun ⟨a, ha, hx⟩ => ha.elim (fun heq => Or.inl (heq ▸ hx.symm))
        (fun htl => Or.inr ⟨a, htl, hx⟩)⟩

theorem encNat_const_le_encProg {R : DatalogProgram} {c : ℕ} (hc : c ∈ R.consts) :
    (encNat c).length ≤ (encDatalogProgram R).length := by
  rw [DatalogProgram.consts_def, mem_foldr_union_finset (fun r : DatalogRule => r.consts) R c] at hc
  obtain ⟨r, hr, hcr⟩ := hc
  have hrule := enc_mem_le_encList encDatalogRule hr
  rcases Finset.mem_union.mp hcr with hhd | hbd
  · have hct := (Atom.mem_consts_iff _ _).mp hhd
    exact (encNat_le_encTerm_const c).trans ((encTerm_le_encAtom hct).trans
      ((encAtom_le_encDatalogRule_head r).trans hrule))
  · rw [mem_foldr_union_finset (fun l : Literal => l.atom.consts) r.body c] at hbd
    obtain ⟨l, hl, hcl⟩ := hbd
    have hct := (Atom.mem_consts_iff _ _).mp hcl
    exact (encNat_le_encTerm_const c).trans ((encTerm_le_encAtom hct).trans
      ((encAtom_le_encDatalogRule_body hl).trans hrule))

theorem card_consts_le_encProg (R : DatalogProgram) :
    R.consts.card ≤ (encDatalogProgram R).length := by
  have hatom : ∀ a : Atom, a.consts.card ≤ (encAtom a).length := by
    intro a
    have hsub : a.consts.card ≤ a.args.length := by
      rw [Atom.consts_def]
      generalize a.args = ts
      induction ts with
      | nil => simp
      | cons t tl ih =>
        simp only [List.foldr_cons, List.length_cons]
        have hc : t.consts.card ≤ 1 := by cases t <;> simp [Term.consts_eq1, Term.consts_eq2]
        exact (Finset.card_union_le _ _).trans (by omega)
    have h1 : (encAtom a).length =
        2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length :=
      length_encPair _
    have h2 := len_le_encList encTerm a.args
    omega
  have hbound : ∀ r : DatalogRule, r.consts.card ≤ (encDatalogRule r).length := by
    intro r
    rw [DatalogRule.consts_def]
    have hbody : (r.body.foldr (fun l acc => l.atom.consts ∪ acc) (∅ : Finset ℕ)).card ≤
        (encList encLiteral r.body).length := by
      generalize r.body = bs
      induction bs with
      | nil => simp [encList_nil]
      | cons l tl ih =>
        simp only [encList_cons, List.length_append, length_frame]
        have h1 : (encLiteral l).length =
            2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length :=
          length_encPair _
        have h2 := hatom l.atom
        exact (Finset.card_union_le _ _).trans (by omega)
    have h1 : (encDatalogRule r).length =
        2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length :=
      length_encPair _
    have h2 := hatom r.head
    exact (Finset.card_union_le _ _).trans (by omega)
  rw [DatalogProgram.consts_def]
  change (R.foldr (fun r acc => r.consts ∪ acc) (∅ : Finset ℕ)).card ≤
    (encList encDatalogRule R).length
  induction R with
  | nil => simp [encList_nil]
  | cons r tl ih =>
    simp only [List.foldr_cons, encList_cons, List.length_append, length_frame]
    exact (Finset.card_union_le _ _).trans (by have := hbound r; omega)

theorem encPred_mem_preds_le_encProg {R : DatalogProgram} {p : PredSym} (hp : p ∈ R.preds) :
    (encPredSym p).length ≤ (encDatalogProgram R).length := by
  rw [DatalogProgram.preds_def,
    mem_foldr_union_finset (fun r : DatalogRule => r.preds) R p] at hp
  obtain ⟨r, hr, hpr⟩ := hp
  have hrule := enc_mem_le_encList encDatalogRule hr
  rcases Finset.mem_insert.mp hpr with rfl | hbd
  · exact (encPredSym_le_encAtom r.head).trans ((encAtom_le_encDatalogRule_head r).trans hrule)
  · rw [mem_foldr_insert_finset (fun l : Literal => l.atom.pred) r.body p] at hbd
    obtain ⟨l, hl, rfl⟩ := hbd
    exact (encPredSym_le_encAtom l.atom).trans ((encAtom_le_encDatalogRule_body hl).trans hrule)

theorem card_preds_le_encProg (R : DatalogProgram) :
    R.preds.card ≤ (encDatalogProgram R).length := by
  have hrule : ∀ r : DatalogRule,
      (insert r.head.pred
        (r.body.foldr (fun l acc => insert l.atom.pred acc) (∅ : Finset PredSym))).card ≤
        (encDatalogRule r).length := by
    intro r
    have hbody : (r.body.foldr (fun l acc => insert l.atom.pred acc)
        (∅ : Finset PredSym)).card ≤ r.body.length := by
      generalize r.body = bs
      induction bs with
      | nil => simp
      | cons l tl ih =>
        simp only [List.length_cons]
        exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ih)
    have hlen : r.body.length ≤ (encList encLiteral r.body).length :=
      len_le_encList encLiteral r.body
    have h1 : (encDatalogRule r).length =
        2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length :=
      length_encPair _
    exact (Finset.card_insert_le _ _).trans (by omega)
  rw [DatalogProgram.preds_def]
  change (R.foldr (fun r acc =>
    insert r.head.pred
      (r.body.foldr (fun l acc' => insert l.atom.pred acc') (∅ : Finset PredSym)) ∪ acc)
    (∅ : Finset PredSym)).card ≤ (encList encDatalogRule R).length
  induction R with
  | nil => simp [encList_nil]
  | cons r tl ih =>
    simp only [List.foldr_cons, encList_cons, List.length_append, length_frame]
    exact (Finset.card_union_le _ _).trans (by have := hrule r; omega)

/-! ### TBox Signature Pruning and Bit-Length Extraction -/

/-- Concepts explicitly mentioned in a normal-form Horn-$\mathcal{ALCHOIQ}$ axiom. -/
@[expose]
def HornALCHOIQAxiom.pruneConcepts : HornALCHOIQAxiom → List ℕ
  | .conj lhs (some d) => d :: lhs
  | .conj lhs none => lhs
  | .exR c _ d | .exL _ c d | .func c _ d => [c, d]
  | .nomR c _ | .nomL _ c => [c]
  | .roleSub _ _ => []

/-- Individuals (nominals) explicitly mentioned in a normal-form Horn-$\mathcal{ALCHOIQ}$ axiom. -/
@[expose]
def HornALCHOIQAxiom.pruneInds : HornALCHOIQAxiom → List ℕ
  | .nomR _ a | .nomL a _ => [a]
  | _ => []

theorem HornALCHOIQAxiom.pruneInds_eq1 (lhs : List ℕ) (rhs : Option ℕ) :
    (HornALCHOIQAxiom.conj lhs rhs).pruneInds = [] := rfl
theorem HornALCHOIQAxiom.pruneInds_eq2 (c r d : ℕ) :
    (HornALCHOIQAxiom.exR c r d).pruneInds = [] := rfl
theorem HornALCHOIQAxiom.pruneInds_eq3 (r c d : ℕ) :
    (HornALCHOIQAxiom.exL r c d).pruneInds = [] := rfl
theorem HornALCHOIQAxiom.pruneInds_eq4 (c r d : ℕ) :
    (HornALCHOIQAxiom.func c r d).pruneInds = [] := rfl
theorem HornALCHOIQAxiom.pruneInds_eq5 (c a : ℕ) :
    (HornALCHOIQAxiom.nomR c a).pruneInds = [a] := rfl
theorem HornALCHOIQAxiom.pruneInds_eq6 (r s : ℕ) :
    (HornALCHOIQAxiom.roleSub r s).pruneInds = [] := rfl
theorem HornALCHOIQAxiom.pruneInds_eq7 (a c : ℕ) :
    (HornALCHOIQAxiom.nomL a c).pruneInds = [a] := rfl

/-- Concepts explicitly mentioned in a CQ atom. -/
@[expose]
def CQAtom.concepts : CQAtom → List ℕ
  | .concept c _ => [c]
  | _ => []

/-- Concepts explicitly mentioned in a UCQ. -/
@[expose]
def UCQ.concepts (uq : UCQ) : List ℕ :=
  uq.flatMap (fun cq => cq.atoms.flatMap CQAtom.concepts)

/-- Prune unused concepts and duplicate/unused individuals from `T` relative to `uqs`, preserving
`toTBox`, `nominals`, `WellFormed`, and `OverTBox`. -/
@[expose]
def HornALCHOIQTBox.pruneForUCQs (T : HornALCHOIQTBox) (uqs : List UCQ) : HornALCHOIQTBox where
  concepts := T.concepts.filter (fun c =>
    c ∈ T.axioms.flatMap HornALCHOIQAxiom.pruneConcepts ++ uqs.flatMap UCQ.concepts)
  roles := T.roles
  inds := (T.inds.filter (fun a => a ∈ T.axioms.flatMap HornALCHOIQAxiom.pruneInds)).dedup
  axioms := T.axioms

theorem HornALCHOIQTBox.pruneForUCQs_toTBox (T : HornALCHOIQTBox) (uqs : List UCQ) :
    (T.pruneForUCQs uqs).toTBox = T.toTBox := rfl

theorem HornALCHOIQTBox.pruneForUCQs_nominals (T : HornALCHOIQTBox) (uqs : List UCQ) :
    (T.pruneForUCQs uqs).nominals = T.nominals := rfl

theorem HornALCHOIQTBox.pruneForUCQs_wellFormed {T : HornALCHOIQTBox} (hwf : T.WellFormed)
    (uqs : List UCQ) : (T.pruneForUCQs uqs).WellFormed := by
  rcases hwf with ⟨hcn, hrn, hrinv, hax⟩
  refine ⟨hcn.filter _, hrn, hrinv, ?_⟩
  intro ax haxm
  have ha := hax ax haxm
  have hmc : ∀ c ∈ ax.pruneConcepts,
      c ∈ T.concepts → c ∈ (T.pruneForUCQs uqs).concepts := by
    intro c hc htc
    simp only [HornALCHOIQTBox.pruneForUCQs, List.mem_filter, decide_eq_true_eq]
    exact ⟨htc, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ax, haxm, hc⟩)⟩
  have hmi : ∀ a ∈ ax.pruneInds, a ∈ T.inds → a ∈ (T.pruneForUCQs uqs).inds := by
    intro a ha' hti
    simp only [HornALCHOIQTBox.pruneForUCQs, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    exact ⟨hti, List.mem_flatMap.mpr ⟨ax, haxm, ha'⟩⟩
  cases ax with
  | conj lhs rhs =>
    cases rhs with
    | some d =>
      exact ⟨fun c hc => hmc c (by simp [HornALCHOIQAxiom.pruneConcepts, hc]) (ha.1 c hc),
        hmc d (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.2⟩
    | none =>
      exact fun c hc => hmc c (by simp [HornALCHOIQAxiom.pruneConcepts, hc]) (ha c hc)
  | exR c r d =>
    exact ⟨hmc c (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.1, ha.2.1,
      hmc d (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.2.2⟩
  | exL r c d =>
    exact ⟨ha.1, hmc c (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.2.1,
      hmc d (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.2.2⟩
  | func c r d =>
    exact ⟨hmc c (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.1, ha.2.1,
      hmc d (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.2.2⟩
  | nomR c a =>
    exact ⟨hmc c (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.1,
      hmi a (by simp [HornALCHOIQAxiom.pruneInds]) ha.2⟩
  | roleSub r s => exact ha
  | nomL a c =>
    exact ⟨hmi a (by simp [HornALCHOIQAxiom.pruneInds]) ha.1,
      hmc c (by simp [HornALCHOIQAxiom.pruneConcepts]) ha.2⟩

theorem HornALCHOIQTBox.pruneForUCQs_overTBox {T : HornALCHOIQTBox} {uqs : List UCQ}
    {uq : UCQ} (huq : uq ∈ uqs) (hover : uq.OverTBox T) :
    uq.OverTBox (T.pruneForUCQs uqs) := by
  intro cq hcq a ha
  have hoa := hover cq hcq a ha
  cases a with
  | top _ | bot _ => exact hoa
  | concept c t =>
    simp only [HornALCHOIQTBox.pruneForUCQs, List.mem_filter, decide_eq_true_eq]
    refine ⟨hoa, List.mem_append_right _ (List.mem_flatMap.mpr ⟨uq, huq, ?_⟩)⟩
    exact List.mem_flatMap.mpr ⟨cq, hcq, List.mem_flatMap.mpr ⟨.concept c t, ha,
      by simp [CQAtom.concepts]⟩⟩
  | role r _ _ => exact hoa

private theorem nodup_length_le_subset {α : Type*} {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  have h1 : l₁.length = l₁.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : l₂.toFinset.card ≤ l₂.length := List.toFinset_card_le l₂
  have h3 : l₁.toFinset ⊆ l₂.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  exact h1 ▸ (Finset.card_le_card h3).trans h2

theorem flatMap_length_sum_le {α β : Type*} (l : List α) (f : α → List β) (g : α → ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ g x) :
    (l.flatMap f).length ≤ l.foldr (fun x acc => g x + acc) 0 := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.foldr_cons]
    have h1 := h hd List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    omega

theorem sum_lengths_le_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    l.foldr (fun x acc => (e x).length + acc) 0 ≤ (encList e l).length := by
  induction l with
  | nil => simp [encList_nil]
  | cons hd tl ih =>
    simp only [List.foldr_cons, encList_cons, List.length_append, length_frame]
    omega

private theorem encFO_bigAnd_mem_le {fs : List FOFormula} {f : FOFormula} (hf : f ∈ fs) :
    (encFOFormula f).length ≤ (encFOFormula (FOFormula.bigAnd fs)).length := by
  induction fs with
  | nil => cases hf
  | cons hd tl ih =>
    have hstep : (encFOFormula (FOFormula.bigAnd (hd :: tl))).length =
        5 + 2 * (encFOFormula hd).length + (encFOFormula (FOFormula.bigAnd tl)).length := by
      change (serializeFO (FOFormula.and hd (FOFormula.bigAnd tl))).length = _
      rw [serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame]
      change 2 * (encFOFormula hd).length + 1 +
        (encFOFormula (FOFormula.bigAnd tl)).length + 1 + 1 + 1 + 1 = _
      omega
    rcases List.mem_cons.mp hf with rfl | htl
    · omega
    · have := ih htl; omega

private theorem encFO_bigAnd_length_ge (fs : List FOFormula) :
    fs.length ≤ (encFOFormula (FOFormula.bigAnd fs)).length := by
  induction fs with
  | nil => simp [FOFormula.bigAnd_def, encFOFormula_def, mkEnc_def, serializeFO_eq1]
  | cons hd tl ih =>
    have hstep : (encFOFormula (FOFormula.bigAnd (hd :: tl))).length =
        5 + 2 * (encFOFormula hd).length + (encFOFormula (FOFormula.bigAnd tl)).length := by
      change (serializeFO (FOFormula.and hd (FOFormula.bigAnd tl))).length = _
      rw [serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame]
      change 2 * (encFOFormula hd).length + 1 +
        (encFOFormula (FOFormula.bigAnd tl)).length + 1 + 1 + 1 + 1 = _
      omega
    simp only [List.length_cons]
    omega

private theorem axiom_toFO_bounds (ax : HornALCHOIQAxiom) :
    ax.pruneConcepts.length ≤ (encFOFormula ax.toFO).length ∧
    ax.pruneInds.length ≤ 1 ∧
    (∀ c ∈ ax.pruneConcepts, (encNat c).length ≤ (encFOFormula ax.toFO).length) ∧
    (∀ a ∈ ax.pruneInds, (encNat a).length ≤ (encFOFormula ax.toFO).length) ∧
    (match ax with | .conj lhs _ => lhs.length ≤ (encFOFormula ax.toFO).length | _ => True) := by
  have himp : ∀ φ ψ : FOFormula,
      (encFOFormula φ).length + (encFOFormula ψ).length ≤
        (encFOFormula (FOFormula.imp φ ψ)).length := by
    intro φ ψ
    change (serializeFO φ).length + (serializeFO ψ).length ≤
      (serializeFO (FOFormula.or (FOFormula.not φ) ψ)).length
    rw [serializeFO_eq7, serializeFO_eq5]
    simp only [List.length_cons, List.length_append, length_frame]
    omega
  have hall : ∀ v φ, (encFOFormula φ).length ≤ (encFOFormula (.all v φ)).length := by
    intro v φ
    change (serializeFO φ).length ≤ (serializeFO (.all v φ)).length
    rw [serializeFO_eq9]
    simp only [List.length_cons, List.length_append, length_frame]
    omega
  have hex : ∀ v φ, (encFOFormula φ).length ≤ (encFOFormula (.ex v φ)).length := by
    intro v φ
    change (serializeFO φ).length ≤ (serializeFO (.ex v φ)).length
    rw [serializeFO_eq8]
    simp only [List.length_cons, List.length_append, length_frame]
    omega
  have hand : ∀ φ ψ,
      (encFOFormula φ).length + (encFOFormula ψ).length ≤ (encFOFormula (.and φ ψ)).length := by
    intro φ ψ
    change (serializeFO φ).length + (serializeFO ψ).length ≤ (serializeFO (.and φ ψ)).length
    rw [serializeFO_eq6]
    simp only [List.length_cons, List.length_append, length_frame]
    omega
  have hcon_atom : ∀ c t, (encNat c).length ≤
      (encFOFormula (.atom ⟨conceptPred c, [t]⟩)).length := by
    intro c t
    change (encNat c).length ≤ (serializeFO (.atom ⟨conceptPred c, [t]⟩)).length
    rw [serializeFO_eq3]
    simp only [List.length_cons]
    have ha : (encAtom ⟨conceptPred c, [t]⟩).length =
        2 * (encPredSym (conceptPred c)).length + 1 + (encList encTerm [t]).length :=
      length_encPair _
    have hp : (encPredSym (conceptPred c)).length =
        2 * (encNat c).length + 1 + (encNat 1).length :=
      encPredSym_length_eq (conceptPred c)
    omega
  have hrol_atom : ∀ r t₁ t₂, (encNat r).length ≤
      (encFOFormula (.atom ⟨rolePred r, [t₁, t₂]⟩)).length := by
    intro r t₁ t₂
    change (encNat r).length ≤ (serializeFO (.atom ⟨rolePred r, [t₁, t₂]⟩)).length
    rw [serializeFO_eq3]
    simp only [List.length_cons]
    have ha : (encAtom ⟨rolePred r, [t₁, t₂]⟩).length =
        2 * (encPredSym (rolePred r)).length + 1 + (encList encTerm [t₁, t₂]).length :=
      length_encPair _
    have hp : (encPredSym (rolePred r)).length =
        2 * (encNat r).length + 1 + (encNat 2).length :=
      encPredSym_length_eq (rolePred r)
    omega
  cases ax with
  | conj lhs rhs =>
    set fs := lhs.map fun c => FOFormula.atom ⟨conceptPred c, [.var 0]⟩
    have hlen : lhs.length ≤ (encFOFormula (FOFormula.bigAnd fs)).length := by
      simpa [fs] using encFO_bigAnd_length_ge fs
    have hmem : ∀ c ∈ lhs, (encNat c).length ≤ (encFOFormula (FOFormula.bigAnd fs)).length := by
      intro c hc
      exact (hcon_atom c (.var 0)).trans (encFO_bigAnd_mem_le (List.mem_map.mpr ⟨c, hc, rfl⟩))
    cases rhs with
    | some d =>
      simp only [HornALCHOIQAxiom.toFO_eq1]
      have hat : 1 ≤ (encFOFormula (.atom ⟨conceptPred d, [.var 0]⟩)).length := by
        change 1 ≤ (serializeFO (.atom ⟨conceptPred d, [.var 0]⟩)).length
        rw [serializeFO_eq3]; simp
      have htot := (himp (FOFormula.bigAnd fs) (.atom ⟨conceptPred d, [.var 0]⟩)).trans
        (hall 0 _)
      dsimp only [fs] at htot hlen hmem
      refine ⟨?_, by simp [HornALCHOIQAxiom.pruneInds],
        ?_, by simp [HornALCHOIQAxiom.pruneInds], ?_⟩
      · simp only [HornALCHOIQAxiom.pruneConcepts, List.length_cons]; omega
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hcl
        · exact (hcon_atom c (.var 0)).trans (by omega)
        · exact (hmem c hcl).trans (by omega)
      · exact hlen.trans (by omega)
    | none =>
      simp only [HornALCHOIQAxiom.toFO_eq2]
      have hbot : 4 ≤ (encFOFormula FOFormula.bot).length := by
        change 4 ≤ (serializeFO FOFormula.bot).length; rw [serializeFO_eq2]; simp
      have htot := (himp (FOFormula.bigAnd fs) .bot).trans (hall 0 _)
      dsimp only [fs] at htot hlen hmem
      refine ⟨?_, by simp [HornALCHOIQAxiom.pruneInds],
        ?_, by simp [HornALCHOIQAxiom.pruneInds], ?_⟩
      · simp only [HornALCHOIQAxiom.pruneConcepts]; omega
      · intro c hc; exact (hmem c hc).trans (by omega)
      · exact hlen.trans (by omega)
  | exR c r d =>
    simp only [HornALCHOIQAxiom.toFO_eq3]
    have h1 := hand (.atom ⟨rolePred r, [.var 0, .var 1]⟩) (.atom ⟨conceptPred d, [.var 1]⟩)
    have h2 := (himp (.atom ⟨conceptPred c, [.var 0]⟩)
      (.ex 1 (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
        (.atom ⟨conceptPred d, [.var 1]⟩)))).trans (hall 0 _)
    have h3 := hex 1 (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
      (.atom ⟨conceptPred d, [.var 1]⟩))
    have h4 : 2 ≤ (encFOFormula (FOFormula.all 0
      ((FOFormula.atom ⟨conceptPred c, [.var 0]⟩).imp
        (.ex 1 (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
          (.atom ⟨conceptPred d, [.var 1]⟩)))))).length := by
      have hc0 := serializeFO_eq3 ⟨conceptPred c, [.var 0]⟩
      have hp : 2 ≤ (encFOFormula (.atom ⟨conceptPred c, [.var 0]⟩)).length := by
        change 2 ≤ (serializeFO _).length; rw [hc0]; simp
      omega
    refine ⟨by simpa [HornALCHOIQAxiom.pruneConcepts] using h4,
      by simp [HornALCHOIQAxiom.pruneInds], ?_, by simp [HornALCHOIQAxiom.pruneInds], trivial⟩
    intro x hx
    simp only [HornALCHOIQAxiom.pruneConcepts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hcon_atom x (.var 0)).trans (by omega)
    · exact (hcon_atom x (.var 1)).trans (by omega)
  | exL r c d =>
    simp only [HornALCHOIQAxiom.toFO_eq4]
    have h1 := hand (.atom ⟨rolePred r, [.var 0, .var 1]⟩) (.atom ⟨conceptPred c, [.var 1]⟩)
    have h2 := (himp (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
      (.atom ⟨conceptPred c, [.var 1]⟩)) (.atom ⟨conceptPred d, [.var 0]⟩)).trans
      ((hall 1 _).trans (hall 0 _))
    have h4 : 2 ≤ (encFOFormula (FOFormula.all 0 (.all 1 (.imp
      (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩) (.atom ⟨conceptPred c, [.var 1]⟩))
      (.atom ⟨conceptPred d, [.var 0]⟩))))).length := by
      have hc0 := serializeFO_eq3 ⟨conceptPred c, [.var 1]⟩
      have hp : 2 ≤ (encFOFormula (.atom ⟨conceptPred c, [.var 1]⟩)).length := by
        change 2 ≤ (serializeFO _).length; rw [hc0]; simp
      omega
    refine ⟨by simpa [HornALCHOIQAxiom.pruneConcepts] using h4,
      by simp [HornALCHOIQAxiom.pruneInds], ?_, by simp [HornALCHOIQAxiom.pruneInds], trivial⟩
    intro x hx
    simp only [HornALCHOIQAxiom.pruneConcepts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hcon_atom x (.var 1)).trans (by omega)
    · exact (hcon_atom x (.var 0)).trans (by omega)
  | func c r d =>
    simp only [HornALCHOIQAxiom.toFO_eq5]
    have h1 := hand (.atom ⟨conceptPred c, [.var 0]⟩)
      (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
        (.and (.atom ⟨conceptPred d, [.var 1]⟩)
          (.and (.atom ⟨rolePred r, [.var 0, .var 2]⟩)
            (.atom ⟨conceptPred d, [.var 2]⟩))))
    have h1b := hand (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
      (.and (.atom ⟨conceptPred d, [.var 1]⟩)
        (.and (.atom ⟨rolePred r, [.var 0, .var 2]⟩)
          (.atom ⟨conceptPred d, [.var 2]⟩)))
    have h1c := hand (.atom ⟨conceptPred d, [.var 1]⟩)
      (.and (.atom ⟨rolePred r, [.var 0, .var 2]⟩)
        (.atom ⟨conceptPred d, [.var 2]⟩))
    have h2 := (himp (.and (.atom ⟨conceptPred c, [.var 0]⟩)
      (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
        (.and (.atom ⟨conceptPred d, [.var 1]⟩)
          (.and (.atom ⟨rolePred r, [.var 0, .var 2]⟩)
            (.atom ⟨conceptPred d, [.var 2]⟩))))) (.eq (.var 1) (.var 2))).trans
      ((hall 2 _).trans ((hall 1 _).trans (hall 0 _)))
    have h4 : 2 ≤ (encFOFormula (FOFormula.all 0 (.all 1 (.all 2 (.imp
      (.and (.atom ⟨conceptPred c, [.var 0]⟩)
        (.and (.atom ⟨rolePred r, [.var 0, .var 1]⟩)
          (.and (.atom ⟨conceptPred d, [.var 1]⟩)
            (.and (.atom ⟨rolePred r, [.var 0, .var 2]⟩)
              (.atom ⟨conceptPred d, [.var 2]⟩)))))
      (.eq (.var 1) (.var 2))))))).length := by
      have hc0 := serializeFO_eq3 ⟨conceptPred c, [.var 0]⟩
      have hp : 2 ≤ (encFOFormula (.atom ⟨conceptPred c, [.var 0]⟩)).length := by
        change 2 ≤ (serializeFO _).length; rw [hc0]; simp
      omega
    refine ⟨by simpa [HornALCHOIQAxiom.pruneConcepts] using h4,
      by simp [HornALCHOIQAxiom.pruneInds], ?_, by simp [HornALCHOIQAxiom.pruneInds], trivial⟩
    intro x hx
    simp only [HornALCHOIQAxiom.pruneConcepts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact (hcon_atom x (.var 0)).trans (by omega)
    · exact (hcon_atom x (.var 1)).trans (by omega)
  | nomR c a =>
    simp only [HornALCHOIQAxiom.toFO_eq6]
    have h2 := (himp (.atom ⟨conceptPred c, [.var 0]⟩) (.eq (.var 0) (.const a))).trans (hall 0 _)
    have heq : (encNat a).length ≤ (encFOFormula (.eq (.var 0) (.const a))).length := by
      change (encNat a).length ≤ (serializeFO (.eq (.var 0) (.const a))).length
      rw [serializeFO_eq4]
      simp only [List.length_cons]
      have hp : (encPair encTerm encTerm (.var 0, .const a)).length =
          2 * (encTerm (.var 0)).length + 1 + (encTerm (.const a)).length := length_encPair _
      have ht := encNat_le_encTerm_const a
      omega
    have h4 : 1 ≤ (encFOFormula (FOFormula.all 0
        ((FOFormula.atom ⟨conceptPred c, [Term.var 0]⟩).imp
          (FOFormula.eq (Term.var 0) (Term.const a))))).length := by
      change 1 ≤ (serializeFO _).length; rw [serializeFO_eq9]; simp
    refine ⟨by simpa [HornALCHOIQAxiom.pruneConcepts] using h4,
      by simp [HornALCHOIQAxiom.pruneInds], ?_, ?_, trivial⟩
    · intro x hx
      simp only [HornALCHOIQAxiom.pruneConcepts, List.mem_singleton] at hx; subst hx
      exact (hcon_atom x (.var 0)).trans (by omega)
    · intro x hx
      simp only [HornALCHOIQAxiom.pruneInds, List.mem_singleton] at hx; subst hx
      exact heq.trans (by omega)
  | roleSub r s =>
    refine ⟨by simp [HornALCHOIQAxiom.pruneConcepts], by simp [HornALCHOIQAxiom.pruneInds],
      by simp [HornALCHOIQAxiom.pruneConcepts], by simp [HornALCHOIQAxiom.pruneInds], trivial⟩
  | nomL a c =>
    simp only [HornALCHOIQAxiom.toFO_eq8]
    have h4 : 1 ≤ (encFOFormula (.atom ⟨conceptPred c, [.const a]⟩)).length := by
      change 1 ≤ (serializeFO (.atom ⟨conceptPred c, [.const a]⟩)).length
      rw [serializeFO_eq3]; simp
    have ha : (encNat a).length ≤ (encFOFormula (.atom ⟨conceptPred c, [.const a]⟩)).length := by
      change (encNat a).length ≤ (serializeFO (.atom ⟨conceptPred c, [.const a]⟩)).length
      rw [serializeFO_eq3]
      simp only [List.length_cons]
      have h1 : (encAtom ⟨conceptPred c, [.const a]⟩).length =
          2 * (encPredSym (conceptPred c)).length + 1 + (encList encTerm [.const a]).length :=
        length_encPair _
      have h2 := enc_mem_le_encList encTerm (l := [.const a]) (x := .const a) List.mem_cons_self
      have h3 := encNat_le_encTerm_const a
      omega
    exact ⟨by simpa [HornALCHOIQAxiom.pruneConcepts] using h4,
      by simp [HornALCHOIQAxiom.pruneInds],
      fun x hx => by
        simp only [HornALCHOIQAxiom.pruneConcepts, List.mem_singleton] at hx
        subst hx; exact hcon_atom x (.const a),
      fun x hx => by
        simp only [HornALCHOIQAxiom.pruneInds, List.mem_singleton] at hx
        subst hx; exact ha, trivial⟩

private theorem invRoleFO_bound (r : ℕ) : (encNat r).length ≤
    (encFOFormula (invRoleFO r)).length := by
  rw [invRoleFO_def]
  change (encNat r).length ≤
    (serializeFO (.all 0 (.all 1 (.or (.not (.atom ⟨rolePred r, [.var 0, .var 1]⟩))
      (.atom ⟨rolePred (invRole r), [.var 1, .var 0]⟩))))).length
  rw [serializeFO_eq9, serializeFO_eq9, serializeFO_eq7, serializeFO_eq5, serializeFO_eq3]
  simp only [List.length_cons, List.length_append, length_frame]
  have ha : (encAtom ⟨rolePred r, [.var 0, .var 1]⟩).length =
      2 * (encPredSym (rolePred r)).length + 1 + (encList encTerm [.var 0, .var 1]).length :=
    length_encPair _
  have hp : (encPredSym (rolePred r)).length =
      2 * (encNat r).length + 1 + (encNat 2).length :=
    encPredSym_length_eq (rolePred r)
  omega

private theorem encCQ_atom_bounds (cq : CQ) :
    cq.atoms.length ≤ (encCQ cq).length ∧
    cq.terms.length ≤ 2 * (encCQ cq).length ∧
    cq.exVars.length ≤ (encCQ cq).length ∧
    (cq.atoms.flatMap CQAtom.concepts).length ≤ (encCQ cq).length ∧
    (∀ a ∈ cq.atoms, ∀ c ∈ a.concepts, (encNat c).length ≤ (encCQ cq).length) ∧
    (∀ t ∈ cq.terms, match t with
      | .var v => (encNat v).length ≤ (encCQ cq).length
      | .const c => (encNat c).length ≤ (encCQ cq).length) := by
  have hcq_eq : (encCQ cq).length =
      2 * (encList encNat cq.exVars).length + 1 + (encList encCQAtom cq.atoms).length :=
    length_encPair _
  have h1 : cq.atoms.length ≤ (encList encCQAtom cq.atoms).length :=
    len_le_encList encCQAtom cq.atoms
  have h2 : cq.exVars.length ≤ (encList encNat cq.exVars).length :=
    len_le_encList encNat cq.exVars
  have htm_atom : ∀ a : CQAtom, (match a with
      | .top t | .bot t | .concept _ t => [t]
      | .role _ t₁ t₂ => [t₁, t₂]).length ≤ 2 := by
    intro a; cases a <;> simp
  have hterms : cq.terms.length ≤ 2 * cq.atoms.length := by
    dsimp only [CQ.terms_def]
    have hfl := flatMap_length_sum_le cq.atoms
      (fun a => match a with | .top t | .bot t | .concept _ t => [t] | .role _ t₁ t₂ => [t₁, t₂])
      (fun _ => 2) (fun a _ => htm_atom a)
    have hfold : cq.atoms.foldr (fun _ acc => 2 + acc) 0 = 2 * cq.atoms.length := by
      generalize cq.atoms = xs; induction xs <;> simp [List.foldr_cons]; omega
    exact (List.Sublist.length_le (List.dedup_sublist _)).trans (hfl.trans (by omega))
  have hcon_len : (cq.atoms.flatMap CQAtom.concepts).length ≤ cq.atoms.length := by
    have hfl := flatMap_length_sum_le cq.atoms CQAtom.concepts (fun _ => 1)
      (fun a _ => by cases a <;> simp [CQAtom.concepts])
    have hfold : cq.atoms.foldr (fun _ acc => 1 + acc) 0 = cq.atoms.length := by
      generalize cq.atoms = xs; induction xs <;> simp [List.foldr_cons]; omega
    omega
  have ha_con : ∀ a : CQAtom, ∀ c ∈ a.concepts, (encNat c).length ≤ (encCQAtom a).length := by
    intro a c hc
    cases a with
    | top _ | bot _ => simp [CQAtom.concepts] at hc
    | concept d t =>
      simp only [CQAtom.concepts, List.mem_singleton] at hc; subst hc
      change (encNat c).length ≤ (serializeCQAtom (.concept c t)).length
      rw [serializeCQAtom_eq3]; simp only [List.length_cons]
      have hp : (encPair encNat encTerm (c, t)).length =
          2 * (encNat c).length + 1 + (encTerm t).length := length_encPair _
      omega
    | role _ _ _ => simp [CQAtom.concepts] at hc
  have ha_term : ∀ a : CQAtom, ∀ t ∈ (match a with
      | .top t | .bot t | .concept _ t => [t]
      | .role _ t₁ t₂ => [t₁, t₂]), (encTerm t).length ≤ (encCQAtom a).length := by
    intro a t ht
    cases a with
    | top u =>
      simp only [List.mem_singleton] at ht; subst ht
      change (encTerm t).length ≤ (serializeCQAtom (.top t)).length
      rw [serializeCQAtom_eq1]; simp; omega
    | bot u =>
      simp only [List.mem_singleton] at ht; subst ht
      change (encTerm t).length ≤ (serializeCQAtom (.bot t)).length
      rw [serializeCQAtom_eq2]; simp; omega
    | concept d u =>
      simp only [List.mem_singleton] at ht; subst ht
      change (encTerm t).length ≤ (serializeCQAtom (.concept d t)).length
      rw [serializeCQAtom_eq3]; simp only [List.length_cons]
      have hp : (encPair encNat encTerm (d, t)).length =
          2 * (encNat d).length + 1 + (encTerm t).length := length_encPair _
      omega
    | role r u₁ u₂ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      change (encTerm t).length ≤ (serializeCQAtom (.role r u₁ u₂)).length
      rw [serializeCQAtom_eq4]; simp only [List.length_cons]
      have h1 : (encPair encNat (encPair encTerm encTerm) (r, (u₁, u₂))).length =
          2 * (encNat r).length + 1 + (encPair encTerm encTerm (u₁, u₂)).length :=
        length_encPair _
      have h2 : (encPair encTerm encTerm (u₁, u₂)).length =
          2 * (encTerm u₁).length + 1 + (encTerm u₂).length := length_encPair _
      rcases ht with rfl | rfl <;> omega
  have hcon_encq : (cq.atoms.flatMap CQAtom.concepts).length ≤ (encCQ cq).length :=
    hcon_len.trans (by omega)
  refine ⟨by omega, by omega, by omega, hcon_encq, ?_, ?_⟩
  · intro a ha c hc
    exact (ha_con a c hc).trans ((enc_mem_le_encList encCQAtom ha).trans (by omega))
  · intro t ht
    dsimp only [CQ.terms_def] at ht
    rw [List.mem_dedup, List.mem_flatMap] at ht
    obtain ⟨a, ha, hta⟩ := ht
    have hte : (encTerm t).length ≤ (encCQ cq).length := by
      have ht1 := ha_term a t hta
      have ht2 := enc_mem_le_encList encCQAtom ha
      omega
    cases t with
    | var v => exact (encNat_le_encTerm_var v).trans hte
    | const c => exact (encNat_le_encTerm_const c).trans hte

theorem pruneForUCQs_bounds {T : HornALCHOIQTBox} (hwf : T.WellFormed) (uqs : List UCQ)
    (uq : UCQ) (_huq : uq ∈ uqs) :
    let T' := T.pruneForUCQs uqs
    let B_T := (encList encFOFormula T.toTBox).length
    let B_uqs := (encList encUCQ uqs).length
    let B_uq := (encUCQ uq).length
    let M := B_T + B_uqs + 1
    T'.concepts.length ≤ B_T + B_uqs ∧
    T'.roles.length ≤ B_T ∧
    T'.inds.length ≤ 2 * B_T ∧
    T'.axioms.length ≤ B_T ∧
    T'.nominals.card ≤ 2 * B_T ∧
    (∀ ax ∈ T'.axioms, match ax with | .conj lhs _ => lhs.length ≤ B_T | _ => True) ∧
    (∀ c ∈ T'.concepts, (encNat c).length ≤ B_T + B_uqs) ∧
    (∀ r ∈ T'.roles, (encNat r).length ≤ B_T) ∧
    (∀ a ∈ T'.nominals, (encNat a).length ≤ B_T) ∧
    uq.length ≤ B_uq ∧
    uq.consts.card ≤ 2 * B_uq ∧
    (∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ 3 * B_uq) ∧
    (∀ cq ∈ uq, ∀ a ∈ cq.terms, match a with
      | .var v => (encNat v).length ≤ B_uq
      | .const c => (encNat c).length ≤ B_uq) ∧
    (∀ c ∈ uq.consts, (encNat c).length ≤ B_uq) ∧
    T'.size ≤ 3 * M ^ 2 ∧
    uq.size ≤ 5 * B_uq ^ 2 + 2 := by
  intro T' B_T B_uqs B_uq M
  have hT_app : (encList encFOFormula T.toTBox).length =
      (encList encFOFormula (T.axioms.map HornALCHOIQAxiom.toFO)).length +
      (encList encFOFormula (T.roles.map invRoleFO)).length := by
    rw [HornALCHOIQTBox.toTBox_def, encList_append, List.length_append]
  have hax_len : T.axioms.length ≤ B_T := by
    have := len_le_encList encFOFormula (T.axioms.map HornALCHOIQAxiom.toFO)
    rw [List.length_map] at this; omega
  have hrol_len : T.roles.length ≤ B_T := by
    have := len_le_encList encFOFormula (T.roles.map invRoleFO)
    rw [List.length_map] at this; omega
  have hax_enc : ∀ ax ∈ T.axioms, (encFOFormula ax.toFO).length ≤ B_T := by
    intro ax hax
    have hmem : ax.toFO ∈ T.axioms.map HornALCHOIQAxiom.toFO := List.mem_map.mpr ⟨ax, hax, rfl⟩
    have h1 := enc_mem_le_encList encFOFormula hmem
    omega
  have hrol_enc : ∀ r ∈ T.roles, (encNat r).length ≤ B_T := by
    intro r hr
    have hmem : invRoleFO r ∈ T.roles.map invRoleFO := List.mem_map.mpr ⟨r, hr, rfl⟩
    have h1 := enc_mem_le_encList encFOFormula hmem
    exact (invRoleFO_bound r).trans (by omega)
  have hcon_flat_len : (T.axioms.flatMap HornALCHOIQAxiom.pruneConcepts).length ≤ B_T := by
    have hfl := flatMap_length_sum_le T.axioms HornALCHOIQAxiom.pruneConcepts
      (fun ax => (encFOFormula ax.toFO).length) (fun ax _ => (axiom_toFO_bounds ax).1)
    have hs := sum_lengths_le_encList encFOFormula (T.axioms.map HornALCHOIQAxiom.toFO)
    have hfold : (T.axioms.map HornALCHOIQAxiom.toFO).foldr
        (fun x acc => (encFOFormula x).length + acc) 0 =
        T.axioms.foldr (fun ax acc => (encFOFormula ax.toFO).length + acc) 0 := by
      generalize T.axioms = xs; induction xs <;> simp [*]
    rw [hfold] at hs; omega
  have huq_flat_len : (uqs.flatMap UCQ.concepts).length ≤ B_uqs := by
    have hucq_c : ∀ q : UCQ, (UCQ.concepts q).length ≤ (encUCQ q).length := by
      intro q
      dsimp only [UCQ.concepts]
      have hfl := flatMap_length_sum_le q (fun cq => cq.atoms.flatMap CQAtom.concepts)
        (fun cq => (encCQ cq).length) (fun cq _ => (encCQ_atom_bounds cq).2.2.2.1)
      have hs := sum_lengths_le_encList encCQ q
      exact hfl.trans hs
    have hfl := flatMap_length_sum_le uqs UCQ.concepts (fun q => (encUCQ q).length)
      (fun q _ => hucq_c q)
    exact hfl.trans (sum_lengths_le_encList encUCQ uqs)
  have hind_flat_len : (T.axioms.flatMap HornALCHOIQAxiom.pruneInds).length ≤ B_T := by
    have hfl := flatMap_length_sum_le T.axioms HornALCHOIQAxiom.pruneInds (fun _ => 1)
      (fun ax _ => (axiom_toFO_bounds ax).2.1)
    have hfold : T.axioms.foldr (fun _ acc => 1 + acc) 0 = T.axioms.length := by
      generalize T.axioms = xs; induction xs <;> simp [List.foldr_cons]; omega
    omega
  have hcon_nd : T'.concepts.Nodup := (HornALCHOIQTBox.pruneForUCQs_wellFormed hwf uqs).1
  have hT'con_len : T'.concepts.length ≤ B_T + B_uqs := by
    have hsub : T'.concepts.length ≤
        (T.axioms.flatMap HornALCHOIQAxiom.pruneConcepts ++ uqs.flatMap UCQ.concepts).length :=
      nodup_length_le_subset hcon_nd fun c hc => by
        simp only [T', HornALCHOIQTBox.pruneForUCQs, List.mem_filter, decide_eq_true_eq] at hc
        exact hc.2
    rw [List.length_append] at hsub; omega
  have hT'ind_bt : T'.inds.length ≤ B_T := by
    have hind_nd : T'.inds.Nodup := by
      simp only [T', HornALCHOIQTBox.pruneForUCQs]; exact List.nodup_dedup _
    have hsub : T'.inds.length ≤ (T.axioms.flatMap HornALCHOIQAxiom.pruneInds).length :=
      nodup_length_le_subset hind_nd fun a ha => by
        simp only [T', HornALCHOIQTBox.pruneForUCQs, List.mem_dedup, List.mem_filter,
          decide_eq_true_eq] at ha
        exact ha.2
    omega
  have hT'ind_len : T'.inds.length ≤ 2 * B_T := by omega
  have hT'nom : T'.nominals.card ≤ 2 * B_T ∧ ∀ a ∈ T'.nominals, (encNat a).length ≤ B_T := by
    have hcard : ∀ axs : List HornALCHOIQAxiom,
        (axs.foldr (fun ax acc => match ax with
          | .nomR _ a => insert a acc
          | .nomL a _ => insert a acc
          | _ => acc) ∅ : Finset ℕ).card ≤ axs.length := by
      intro axs; induction axs with
      | nil => simp
      | cons ax tl ih =>
        cases ax <;> simp only [List.foldr_cons, List.length_cons]
        all_goals first
          | exact ih.trans (by omega)
          | exact (Finset.card_insert_le _ _).trans (by omega)
    have hmem : ∀ a ∈ T'.nominals, (encNat a).length ≤ B_T := by
      intro a ha
      rw [HornALCHOIQTBox.nominals_def] at ha
      have h1 : ∃ ax ∈ T.axioms, a ∈ ax.pruneInds := by
        change a ∈ T.axioms.foldr _ ∅ at ha
        clear hcard
        generalize T.axioms = axs at ha
        induction axs with
        | nil => simp at ha
        | cons ax tl ih =>
          cases ax <;> simp only [List.foldr_cons] at ha
          · obtain ⟨ax', hx, hi⟩ := ih ha; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
          · obtain ⟨ax', hx, hi⟩ := ih ha; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
          · obtain ⟨ax', hx, hi⟩ := ih ha; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
          · obtain ⟨ax', hx, hi⟩ := ih ha; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
          · rcases Finset.mem_insert.mp ha with rfl | htl
            · exact ⟨_, List.mem_cons_self, by simp [HornALCHOIQAxiom.pruneInds]⟩
            · obtain ⟨ax', hx, hi⟩ := ih htl; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
          · obtain ⟨ax', hx, hi⟩ := ih ha; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
          · rcases Finset.mem_insert.mp ha with rfl | htl
            · exact ⟨_, List.mem_cons_self, by simp [HornALCHOIQAxiom.pruneInds]⟩
            · obtain ⟨ax', hx, hi⟩ := ih htl; exact ⟨ax', List.mem_cons_of_mem _ hx, hi⟩
      obtain ⟨ax, hax, hai⟩ := h1
      exact ((axiom_toFO_bounds ax).2.2.2.1 a hai).trans (hax_enc ax hax)
    refine ⟨?_, hmem⟩
    rw [HornALCHOIQTBox.nominals_def]
    exact (hcard T.axioms).trans (by omega)
  have hT'con_enc : ∀ c ∈ T'.concepts, (encNat c).length ≤ B_T + B_uqs := by
    intro c hc
    simp only [T', HornALCHOIQTBox.pruneForUCQs, List.mem_filter, decide_eq_true_eq,
      List.mem_append, List.mem_flatMap] at hc
    rcases hc.2 with ⟨ax, hax, hca⟩ | ⟨q, hqu, hcq⟩
    · exact ((axiom_toFO_bounds ax).2.2.1 c hca).trans ((hax_enc ax hax).trans (by omega))
    · simp only [UCQ.concepts, List.mem_flatMap] at hcq
      obtain ⟨cq, hcq', a, ha, hca⟩ := hcq
      have h1 := (encCQ_atom_bounds cq).2.2.2.2.1 a ha c hca
      have h2 : (encCQ cq).length ≤ (encUCQ q).length := enc_mem_le_encList encCQ hcq'
      have h3 := enc_mem_le_encList encUCQ hqu
      omega
  have huq_len : uq.length ≤ B_uq := len_le_encList encCQ uq
  have huq_cqs : ∀ cq ∈ uq, (encCQ cq).length ≤ B_uq := fun cq hcq => enc_mem_le_encList encCQ hcq
  have huq_consts_card : uq.consts.card ≤ 2 * B_uq := by
    have hc_ucq : ∀ q : UCQ, q.consts.card ≤ 2 * (encUCQ q).length := by
      intro q
      rw [UCQ.consts_def]
      induction q with
      | nil => simp [encUCQ_def, encList_nil]
      | cons cq tl ih =>
        have heq : (encUCQ (cq :: tl)).length =
            2 * (encCQ cq).length + 1 + (encUCQ tl).length := by
          change (encList encCQ (cq :: tl)).length = _
          simp only [encList_cons, List.length_append, length_frame]; rfl
        have h1 : cq.consts.card ≤ 2 * (encCQ cq).length := by
          have := (encCQ_atom_bounds cq).1
          have hsub : cq.consts.card ≤ 2 * cq.atoms.length := by
            rw [CQ.consts_def]; generalize cq.atoms = axs; induction axs with
            | nil => simp
            | cons a tl2 ih2 =>
              cases a with
              | top t | bot t | concept _ t =>
                simp only [List.foldr_cons, List.length_cons]
                have ht : t.consts.card ≤ 1 := by
                  cases t <;> simp [Term.consts_eq1, Term.consts_eq2]
                exact (Finset.card_union_le _ _).trans (by omega)
              | role _ t₁ t₂ =>
                simp only [List.foldr_cons, List.length_cons]
                have ht₁ : t₁.consts.card ≤ 1 := by
                  cases t₁ <;> simp [Term.consts_eq1, Term.consts_eq2]
                have ht₂ : t₂.consts.card ≤ 1 := by
                  cases t₂ <;> simp [Term.consts_eq1, Term.consts_eq2]
                have h12 : (t₁.consts ∪ t₂.consts).card ≤ 2 :=
                  (Finset.card_union_le _ _).trans (by omega)
                exact (Finset.card_union_le _ _).trans (by omega)
          omega
        simp only [List.foldr_cons]
        have hu := Finset.card_union_le cq.consts (tl.foldr (fun cq acc => cq.consts ∪ acc) ∅)
        omega
    exact (hc_ucq uq).trans (by omega)
  have huq_const_enc : ∀ c ∈ uq.consts, (encNat c).length ≤ B_uq := by
    intro c hc
    rw [UCQ.consts_def] at hc
    have hmem : ∃ cq ∈ uq, c ∈ cq.consts := by
      generalize uq = qs at hc
      induction qs with
      | nil => simp at hc
      | cons cq tl ih =>
        simp only [List.foldr_cons, Finset.mem_union] at hc
        rcases hc with h1 | h2
        · exact ⟨cq, List.mem_cons_self, h1⟩
        · obtain ⟨cq', hcq', hc'⟩ := ih h2; exact ⟨cq', List.mem_cons_of_mem _ hcq', hc'⟩
    obtain ⟨cq, hcq, hc_cq⟩ := hmem
    have ht_mem : Term.const c ∈ cq.terms := by
      rw [CQ.consts_def] at hc_cq
      dsimp only [CQ.terms_def]
      rw [List.mem_dedup, List.mem_flatMap]
      generalize cq.atoms = axs at hc_cq
      induction axs with
      | nil => simp at hc_cq
      | cons a tl ih =>
        simp only [List.foldr_cons] at hc_cq
        cases a with
        | top t | bot t | concept _ t =>
          rcases Finset.mem_union.mp hc_cq with h1 | h2
          · rcases t with v | d
            · simp [Term.consts_eq1] at h1
            · simp only [Term.consts_eq2, Finset.mem_singleton] at h1; subst h1
              exact ⟨_, List.mem_cons_self, List.mem_singleton_self _⟩
          · obtain ⟨a', ha', ht'⟩ := ih h2; exact ⟨a', List.mem_cons_of_mem _ ha', ht'⟩
        | role _ t₁ t₂ =>
          rcases Finset.mem_union.mp hc_cq with h1 | h2
          · rcases Finset.mem_union.mp h1 with h11 | h12
            · rcases t₁ with v | d
              · simp [Term.consts_eq1] at h11
              · simp only [Term.consts_eq2, Finset.mem_singleton] at h11; subst h11
                exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
            · rcases t₂ with v | d
              · simp [Term.consts_eq1] at h12
              · simp only [Term.consts_eq2, Finset.mem_singleton] at h12; subst h12
                exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
          · obtain ⟨a', ha', ht'⟩ := ih h2; exact ⟨a', List.mem_cons_of_mem _ ha', ht'⟩
    exact ((encCQ_atom_bounds cq).2.2.2.2.2 (.const c) ht_mem).trans (huq_cqs cq hcq)
  have hT'_size : T'.size ≤ 3 * M ^ 2 := by
    have h1 : ∀ ax ∈ T.axioms,
        (match ax with | .conj lhs _ => lhs.length + 2 | _ => 4) ≤ B_T + 4 := by
      intro ax hax
      have hb := (axiom_toFO_bounds ax).2.2.2.2
      have hle := hax_enc ax hax
      cases ax with
      | conj lhs rhs =>
        dsimp only at hb ⊢; omega
      | exR _ _ _ | exL _ _ _ | func _ _ _ | nomR _ _ | roleSub _ _ | nomL _ _ =>
        exact Nat.le_add_left 4 B_T
    have hfold_ax : T.axioms.foldr (fun ax acc =>
        (match ax with | .conj lhs _ => lhs.length + 2 | _ => 4) + acc) 0 ≤
        T.axioms.length * (B_T + 4) := by
      generalize T.axioms = axs at h1
      induction axs with
      | nil => simp
      | cons ax tl ih =>
        simp only [List.foldr_cons, List.length_cons]
        have ha1 := h1 ax List.mem_cons_self
        have ha2 := ih fun x hx => h1 x (List.mem_cons_of_mem _ hx)
        nlinarith
    rw [HornALCHOIQTBox.size_def]
    change T'.concepts.length + T'.roles.length + T'.inds.length + T.axioms.foldr _ 0 + 1 ≤
      3 * M ^ 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hfold_le : T.axioms.foldr (fun ax acc =>
        (match ax with | .conj lhs _ => lhs.length + 2 | _ => 4) + acc) 0 ≤
        (M - 1) * (M + 3) :=
      hfold_ax.trans (Nat.mul_le_mul (by dsimp [M]; omega) (by dsimp [M]; omega))
    have hcM : T'.concepts.length ≤ M - 1 := by dsimp [M]; omega
    have hrM : T'.roles.length ≤ M - 1 := by
      have : T'.roles = T.roles := rfl
      rw [this]; dsimp [M]; omega
    have hiM : T'.inds.length ≤ M - 1 := by dsimp [M]; omega
    have haxT : T'.axioms.length = T.axioms.length := rfl
    clear hT_app hax_len hrol_len hax_enc hrol_enc hcon_flat_len huq_flat_len hind_flat_len hcon_nd
      hT'con_len hT'ind_bt hT'ind_len hT'nom hT'con_enc huq_len huq_cqs huq_consts_card
      huq_const_enc h1 hfold_ax
    have hsum_le : T'.concepts.length + T'.roles.length + T'.inds.length +
        (M - 1) * (M + 3) + 1 ≤ 3 * M ^ 2 := by
      cases hM : M with
      | zero => omega
      | succ m =>
        have hcM' : T'.concepts.length ≤ m := by omega
        have hrM' : T'.roles.length ≤ m := by omega
        have hiM' : T'.inds.length ≤ m := by omega
        have hm2 : m ≤ m ^ 2 := Nat.le_self_pow (by decide) m
        have hmul : m * (m + 1 + 3) = m ^ 2 + 4 * m := by ring
        have hsq : 3 * (m + 1) ^ 2 = 3 * m ^ 2 + 6 * m + 3 := by ring
        simp only [Nat.add_sub_cancel]
        omega
    exact (Nat.add_le_add_right (Nat.add_le_add_left hfold_le _) 1).trans hsum_le
  have huq_size : uq.size ≤ 5 * B_uq ^ 2 + 2 := by
    have hfold_cq : uq.foldr (fun cq acc =>
        cq.atoms.length + cq.terms.length + cq.exVars.length + 1 + acc) 0 ≤
        uq.length * (4 * B_uq + 1) := by
      have h1 : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length + cq.exVars.length + 1 ≤
          4 * B_uq + 1 := by
        intro cq hcq
        have hb := encCQ_atom_bounds cq
        have hle := huq_cqs cq hcq
        omega
      generalize uq = qs at h1
      induction qs with
      | nil => simp
      | cons cq tl ih =>
        simp only [List.foldr_cons, List.length_cons]
        have ha1 := h1 cq List.mem_cons_self
        have ha2 := ih fun x hx => h1 x (List.mem_cons_of_mem _ hx)
        clear huq_cqs huq_consts_card huq_const_enc hT'_size hT_app hax_len hrol_len hax_enc
          hrol_enc hcon_flat_len huq_flat_len hind_flat_len hcon_nd hT'con_len hT'ind_bt
          hT'ind_len hT'nom hT'con_enc huq_len h1
        nlinarith
    rw [UCQ.size_def]
    have hm1 : uq.length * (4 * B_uq + 1) ≤ B_uq * (4 * B_uq + 1) :=
      Nat.mul_le_mul_right _ huq_len
    clear huq_cqs huq_consts_card huq_const_enc hT'_size hT_app hax_len hrol_len hax_enc
      hrol_enc hcon_flat_len huq_flat_len hind_flat_len hcon_nd hT'con_len hT'ind_bt
      hT'ind_len hT'nom hT'con_enc huq_len
    nlinarith
  refine ⟨hT'con_len, hrol_len, hT'ind_len, hax_len, hT'nom.1, ?_, hT'con_enc, hrol_enc,
    hT'nom.2, huq_len, huq_consts_card, ?_, ?_, huq_const_enc, hT'_size, huq_size⟩
  · intro ax hax
    have hb := (axiom_toFO_bounds ax).2.2.2.2
    have hle := hax_enc ax hax
    cases ax with
    | conj lhs _ => dsimp only at hb; omega
    | _ => trivial
  · intro cq hcq
    have hb := encCQ_atom_bounds cq
    have hle := huq_cqs cq hcq
    omega
  · intro cq hcq t ht
    have hle := huq_cqs cq hcq
    have hb := (encCQ_atom_bounds cq).2.2.2.2.2 t ht
    cases t <;> dsimp only at hb ⊢ <;> omega

/-! ### Constant Inclusion and Bit-Length Bound for `hornALCHOIQProgFast` -/

/-- Minimal Stratum-0 rules seeding `pActive` and `pNamed` for all domain elements `x ∈ O_dom`,
replacing `sigRules` in `indSeedRules` independently of arities `> 2` in `sigList`. -/
@[expose]
def extraSeedRules (T : HornALCHOIQTBox) (freshId : ℕ) : DatalogProgram :=
  let m := T.concepts.length
  [⟨⟨pActive freshId m, indVec (.var 0) m⟩, []⟩,
   ⟨⟨pNamed freshId m, indVec (.var 0) m⟩, []⟩]

theorem extraSeedRules_def (T : HornALCHOIQTBox) (freshId : ℕ) :
    extraSeedRules T freshId =
      [⟨⟨pActive freshId T.concepts.length, indVec (.var 0) T.concepts.length⟩, []⟩,
       ⟨⟨pNamed freshId T.concepts.length, indVec (.var 0) T.concepts.length⟩, []⟩] := rfl

/-- Maximal predicate ID in `sigList` (or `0` when empty). -/
@[expose]
def sigMaxId (sigList : List PredSym) : ℕ :=
  sigList.foldr (fun p acc => max p.id acc) 0

theorem rewFreshId_sigMax (T : HornALCHOIQTBox) (sigList : List PredSym) :
    rewFreshId T [⟨sigMaxId sigList, 0⟩] = rewFreshId T sigList :=
  (by simp [rewFreshId_def, sigMaxId] :
    rewFreshId T [⟨sigMaxId sigList, 0⟩] = rewFreshId T sigList)

theorem sigMaxId_mem_or_zero (sigList : List PredSym) :
    sigMaxId sigList = 0 ∨ ∃ p ∈ sigList, sigMaxId sigList = p.id := by
  dsimp only [sigMaxId]
  induction sigList with
  | nil => exact Or.inl rfl
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases le_total hd.id (tl.foldr (fun p acc => max p.id acc) 0) with h | h
    · rw [max_eq_right h]
      rcases ih with hz | ⟨p, hp, hpeq⟩
      · exact Or.inl hz
      · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩
    · rw [max_eq_left h]
      exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩

theorem rewFreshId_encNat_le (T : HornALCHOIQTBox) (sigList : List PredSym) (B : ℕ)
    (hsig : (encNat (sigMaxId sigList)).length ≤ B)
    (hc : ∀ c ∈ T.concepts, (encNat c).length ≤ B)
    (hr : ∀ r ∈ T.roles, (encNat r).length ≤ B) :
    (encNat (rewFreshId T [⟨sigMaxId sigList, 0⟩])).length ≤ B + 8 := by
  rw [rewFreshId_def]
  have hm1 : (encNat (([⟨sigMaxId sigList, 0⟩] : List PredSym).foldr
      (fun p acc => max p.id acc) 0)).length ≤ B := by
    simpa [sigMaxId] using hsig
  have hm2 : (encNat (T.concepts.foldr max 0)).length ≤ B := by
    rcases foldr_max_mem_or_zero T.concepts with h0 | hm
    · rw [h0]; simp
    · exact hc _ hm
  have hm3 : (encNat (T.roles.foldr max 0)).length ≤ B := by
    rcases foldr_max_mem_or_zero T.roles with h0 | hm
    · rw [h0]; simp
    · exact hr _ hm
  have h10 : (encNat 10).length ≤ 4 := by decide
  set s1 := ([⟨sigMaxId sigList, 0⟩] : List PredSym).foldr (fun p acc => max p.id acc) 0
  set s2 := T.concepts.foldr max 0
  set s3 := T.roles.foldr max 0
  have ha1 : (encNat (s1 + s2)).length ≤ B + 1 := by
    have := encNat_add_le s1 s2; omega
  have ha2 : (encNat (s1 + s2 + s3)).length ≤ B + 2 := by
    have := encNat_add_le (s1 + s2) s3; omega
  have ha3 : (encNat (s1 + s2 + s3 + 10)).length ≤ B + 8 := by
    have := encNat_add_le (s1 + s2 + s3) 10; omega
  exact ha3


end Papers.arxiv_2203_09361
