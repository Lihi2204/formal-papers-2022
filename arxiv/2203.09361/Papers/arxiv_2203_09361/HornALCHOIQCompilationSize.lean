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

public import Papers.arxiv_2203_09361.HornALCHOIQCompilationBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Encoding Size Helpers for Trimmed Horn-ALCHOIQ Compilation

Proves component-wise binary bit-encoding bounds (`encList_append_length`, `encList_flatMap_le`)
for `EKABDomain.allUCQs`, `EKABDomain.domPred`, `shiftBase`, `renameRewPred`, `rwDomPred`,
`guardRule`, `domRules`, `copyRulesTrim`, `compileECQ`, and `compileAction`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private lemma encFO_len (φ : FOFormula) : (encFOFormula φ).length = (serializeFO φ).length := rfl
private lemma encECQ_len (φ : ECQ) : (encECQ φ).length = (serializeECQ φ).length := rfl

theorem encList_append_length {α : Type} (e : α ↪ List Bool) (l₁ l₂ : List α) :
    (encList e (l₁ ++ l₂)).length = (encList e l₁).length + (encList e l₂).length := by
  rw [encList_append, List.length_append]

theorem encList_flatMap_le {α β : Type} (ea : α ↪ List Bool) (eb : β ↪ List Bool)
    (l : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ x ∈ l, (encList eb (f x)).length ≤ c * (ea x).length + 1) :
    (encList eb (l.flatMap f)).length ≤ (c + 1) * (encList ea l).length + 1 := by
  induction l with
  | nil => simp [encList_nil]
  | cons a tl ih =>
    simp only [List.flatMap_cons]
    have happ := encList_append_length eb (f a) (tl.flatMap f)
    have hfa := hf a List.mem_cons_self
    have htl := ih fun x hx => hf x (List.mem_cons_of_mem _ hx)
    have hcons : (encList ea (a :: tl)).length =
        2 * (ea a).length + 1 + (encList ea tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    nlinarith

theorem encECQ_ucqs_le (φ : ECQ) :
    (encList (encPair encUCQ (encList encNat)) φ.ucqs).length ≤ 3 * (encECQ φ).length + 1 := by
  induction φ with
  | atom a => simp [ECQ.ucqs_eq1, encList_nil]
  | ucq q fv =>
    simp only [ECQ.ucqs_eq2, encList_cons, encList_nil, List.length_append, length_frame,
      List.length_nil]
    have h1 : (encECQ (.ucq q fv)).length =
        3 + (encPair encUCQ (encList encNat) (q, fv)).length := by
      rw [encECQ_len, serializeECQ_eq2]; simp only [List.length_cons]; omega
    omega
  | not ψ ih =>
    simp only [ECQ.ucqs_eq3]
    have h1 : (encECQ ψ).length ≤ (encECQ ψ.not).length := by
      rw [encECQ_len, encECQ_len, serializeECQ_eq3]; simp only [List.length_cons]; omega
    omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [ECQ.ucqs_eq4]
    have happ := encList_append_length (encPair encUCQ (encList encNat)) ψ₁.ucqs ψ₂.ucqs
    have h1 : (encECQ (ψ₁.and ψ₂)).length =
        4 + 2 * (encECQ ψ₁).length + (encECQ ψ₂).length := by
      rw [encECQ_len, serializeECQ_eq4]
      simp only [List.length_cons, List.length_append, length_frame, ← encECQ_len]
      omega
    omega
  | ex v ψ ih =>
    simp only [ECQ.ucqs_eq5]
    have h1 : (encECQ ψ).length ≤ (encECQ (.ex v ψ)).length := by
      rw [encECQ_len (.ex v ψ), serializeECQ_eq5]
      simp only [List.length_cons, List.length_append, length_frame, ← encECQ_len]
      omega
    omega

theorem encEKABDomain_allUCQs_le (Δ : EKABDomain) :
    (encList (encPair encUCQ (encList encNat)) Δ.allUCQs).length ≤
      6 * (encEKABDomain Δ).length + 2 := by
  have hact_mem : ∀ a ∈ Δ.actions,
      (encList (encPair encUCQ (encList encNat))
        (a.pre.ucqs ++ a.effs.flatMap fun e => e.cond.ucqs)).length ≤
        4 * (encEKABAction a).length + 1 := by
    intro a _
    have happ := encList_append_length (encPair encUCQ (encList encNat)) a.pre.ucqs
      (a.effs.flatMap fun e => e.cond.ucqs)
    have hpre := encECQ_ucqs_le a.pre
    have heff : (encList (encPair encUCQ (encList encNat))
        (a.effs.flatMap fun e => e.cond.ucqs)).length ≤
        4 * (encList encEKABEffect a.effs).length + 1 := by
      apply encList_flatMap_le encEKABEffect (encPair encUCQ (encList encNat)) a.effs _ 3
      intro e _
      have he1 := encECQ_ucqs_le e.cond
      have he_len : (encECQ e.cond).length ≤ (encEKABEffect e).length := by
        change _ ≤ (encPair (encList encNat)
          (encPair encECQ (encPair (encList encAtom) (encList encAtom)))
          (e.vars, (e.cond, (e.add, e.del)))).length
        simp only [length_encPair]; omega
      omega
    have ha_len : 2 * (encECQ a.pre).length + (encList encEKABEffect a.effs).length + 2 ≤
        (encEKABAction a).length := by
      change _ ≤ (encPair (encList encNat) (encPair encECQ (encList encEKABEffect))
        (a.params, (a.pre, a.effs))).length
      simp only [length_encPair]; omega
    omega
  have hflat := encList_flatMap_le encEKABAction (encPair encUCQ (encList encNat))
    Δ.actions _ 4 hact_mem
  have hacts_len : (encList encEKABAction Δ.actions).length ≤ (encEKABDomain Δ).length := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length
    simp only [length_encPair]; omega
  rw [EKABDomain.allUCQs_def]
  omega

private theorem encPred_mem_FO_le (φ : FOFormula) {p : PredSym} (hp : p ∈ φ.preds) :
    (encPredSym p).length ≤ (encFOFormula φ).length := by
  induction φ with
  | top => simp [FOFormula.preds_eq1] at hp
  | bot => simp [FOFormula.preds_eq2] at hp
  | eq _ _ => simp [FOFormula.preds_eq4] at hp
  | atom a =>
    simp only [FOFormula.preds_eq3, Finset.mem_singleton] at hp; subst hp
    have h1 := encPredSym_le_encAtom a
    have h2 : (encAtom a).length ≤ (encFOFormula (.atom a)).length := by
      change _ ≤ (serializeFO (.atom a)).length
      rw [serializeFO_eq3]; simp only [List.length_cons]; omega
    omega
  | not ψ ih =>
    have h1 : (encFOFormula ψ).length ≤ (encFOFormula ψ.not).length := by
      change (serializeFO ψ).length ≤ (serializeFO ψ.not).length
      rw [serializeFO_eq5]; simp only [List.length_cons]; omega
    exact (ih hp).trans h1
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [FOFormula.preds_eq6, Finset.mem_union] at hp
    have h1 : (encFOFormula ψ₁).length + (encFOFormula ψ₂).length ≤
        (encFOFormula (ψ₁.and ψ₂)).length := by
      change (serializeFO ψ₁).length + (serializeFO ψ₂).length ≤ (serializeFO (ψ₁.and ψ₂)).length
      rw [serializeFO_eq6]; simp only [List.length_cons, List.length_append, length_frame]; omega
    rcases hp with h | h
    · exact (ih₁ h).trans (by omega)
    · exact (ih₂ h).trans (by omega)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [FOFormula.preds_eq7, Finset.mem_union] at hp
    have h1 : (encFOFormula ψ₁).length + (encFOFormula ψ₂).length ≤
        (encFOFormula (ψ₁.or ψ₂)).length := by
      change (serializeFO ψ₁).length + (serializeFO ψ₂).length ≤ (serializeFO (ψ₁.or ψ₂)).length
      rw [serializeFO_eq7]; simp only [List.length_cons, List.length_append, length_frame]; omega
    rcases hp with h | h
    · exact (ih₁ h).trans (by omega)
    · exact (ih₂ h).trans (by omega)
  | ex v ψ ih =>
    have h1 : (encFOFormula ψ).length ≤ (encFOFormula (.ex v ψ)).length := by
      change (serializeFO ψ).length ≤ (serializeFO (.ex v ψ)).length
      rw [serializeFO_eq8]; simp only [List.length_cons, List.length_append, length_frame]; omega
    exact (ih hp).trans h1
  | all v ψ ih =>
    have h1 : (encFOFormula ψ).length ≤ (encFOFormula (.all v ψ)).length := by
      change (serializeFO ψ).length ≤ (serializeFO (.all v ψ)).length
      rw [serializeFO_eq9]; simp only [List.length_cons, List.length_append, length_frame]; omega
    exact (ih hp).trans h1

private theorem encNat_sup_predId_le (S : Finset PredSym) (M : ℕ)
    (hM : ∀ p ∈ S, (encNat p.id).length ≤ M) :
    (encNat (S.sup PredSym.id)).length ≤ M := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S' hnot ih =>
    rw [Finset.sup_insert]
    rcases le_total p.id (S'.sup PredSym.id) with h | h
    · rw [sup_eq_right.mpr h]
      exact ih (fun q hq => hM q (Finset.mem_insert_of_mem hq))
    · rw [sup_eq_left.mpr h]
      exact hM p (Finset.mem_insert_self p S')

private theorem encPred_mem_CQAtom_le (a : CQAtom) {p : PredSym} (hp : p ∈ a.preds) :
    (encNat p.id).length ≤ (encCQAtom a).length := by
  cases a with
  | top _ | bot _ => simp [CQAtom.preds_eq1, CQAtom.preds_eq2] at hp
  | concept c t =>
    simp only [CQAtom.preds_eq3, Finset.mem_singleton] at hp; subst hp
    rw [conceptPred_def]
    change (encNat c).length ≤ (serializeCQAtom (.concept c t)).length
    rw [serializeCQAtom_eq3]; simp only [List.length_cons]
    have hp : (encPair encNat encTerm (c, t)).length =
        2 * (encNat c).length + 1 + (encTerm t).length := length_encPair _
    omega
  | role r t₁ t₂ =>
    simp only [CQAtom.preds_eq4, Finset.mem_singleton] at hp; subst hp
    rw [rolePred_def]
    change (encNat r).length ≤ (serializeCQAtom (.role r t₁ t₂)).length
    rw [serializeCQAtom_eq4]; simp only [List.length_cons]
    have hp : (encPair encNat (encPair encTerm encTerm) (r, t₁, t₂)).length =
        2 * (encNat r).length + 1 + (encPair encTerm encTerm (t₁, t₂)).length := length_encPair _
    omega

theorem encPredSym_domPred_le (Δ : EKABDomain) :
    (encPredSym Δ.domPred).length ≤ 14 * (encEKABDomain Δ).length + 10 := by
  set BΔ := (encEKABDomain Δ).length
  have hpreds_le : (encList encPredSym Δ.preds).length ≤ BΔ := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length
    simp only [length_encPair]; omega
  have htbox_le : (encList encFOFormula Δ.tbox).length ≤ BΔ := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length
    simp only [length_encPair]; omega
  have hall_le := encEKABDomain_allUCQs_le Δ
  have hm1 : (encNat (Δ.preds.foldr (fun p acc => max p.id acc) 0)).length ≤ BΔ := by
    have hmem : Δ.preds.foldr (fun p acc => max p.id acc) 0 = 0 ∨
        ∃ p ∈ Δ.preds, Δ.preds.foldr (fun q acc => max q.id acc) 0 = p.id := by
      suffices h : ∀ ps : List PredSym,
          ps.foldr (fun p acc => max p.id acc) 0 = 0 ∨
            ∃ p ∈ ps, ps.foldr (fun q acc => max q.id acc) 0 = p.id from h Δ.preds
      intro ps
      induction ps with
      | nil => exact Or.inl rfl
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        rcases le_total hd.id (tl.foldr (fun q acc => max q.id acc) 0) with h | h
        · rw [max_eq_right h]
          rcases ih with hz | ⟨q, hq, hqe⟩
          · exact Or.inl hz
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqe⟩
        · rw [max_eq_left h]
          exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
    rcases hmem with hz | ⟨p, hp, hpe⟩
    · rw [hz]; simp
    · rw [hpe]
      have h1 := enc_mem_le_encList encPredSym hp
      have h2 := encPredSym_length_eq p
      omega
  have hm2 : (encNat (Δ.tbox.preds.sup PredSym.id)).length ≤ BΔ := by
    apply encNat_sup_predId_le
    intro p hp
    simp only [TBox.preds_def] at hp
    have hex : ∃ φ ∈ Δ.tbox, p ∈ φ.preds := by
      suffices h : ∀ ts : List FOFormula,
          p ∈ ts.foldr (fun φ acc => φ.preds ∪ acc) ∅ → ∃ φ ∈ ts, p ∈ φ.preds from h Δ.tbox hp
      intro ts hts
      induction ts with
      | nil => simp at hts
      | cons φ tl ih =>
        simp only [List.foldr_cons, Finset.mem_union] at hts
        rcases hts with h | h
        · exact ⟨φ, List.mem_cons_self, h⟩
        · obtain ⟨ψ, hψ, hpψ⟩ := ih h; exact ⟨ψ, List.mem_cons_of_mem _ hψ, hpψ⟩
    obtain ⟨φ, hφ, hpφ⟩ := hex
    have h1 := encPred_mem_FO_le φ hpφ
    have h2 := enc_mem_le_encList encFOFormula hφ
    have h3 := encPredSym_length_eq p
    omega
  have hm3 : (encNat (Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc)
      0)).length ≤ 6 * BΔ + 2 := by
    have hmem : Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0 = 0 ∨
        ∃ u ∈ Δ.allUCQs,
          Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0 =
            u.1.preds.sup PredSym.id := by
      suffices h : ∀ us : List (UCQ × List ℕ),
          us.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0 = 0 ∨
            ∃ u ∈ us, us.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0 =
              u.1.preds.sup PredSym.id from h Δ.allUCQs
      intro us
      induction us with
      | nil => exact Or.inl rfl
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        rcases le_total (hd.1.preds.sup PredSym.id)
            (tl.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0) with h | h
        · rw [max_eq_right h]
          rcases ih with hz | ⟨q, hq, hqe⟩
          · exact Or.inl hz
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqe⟩
        · rw [max_eq_left h]
          exact Or.inr ⟨hd, List.mem_cons_self, rfl⟩
    rcases hmem with hz | ⟨u, hu, hue⟩
    · rw [hz]; simp
    · rw [hue]
      apply encNat_sup_predId_le
      intro p hp
      have hu1 := enc_mem_le_encList (encPair encUCQ (encList encNat)) hu
      have hu2 : (encUCQ u.1).length ≤
          (encPair encUCQ (encList encNat) u).length := by
        simp only [length_encPair]; omega
      simp only [UCQ.preds_def] at hp
      have hex_cq : ∃ cq ∈ u.1, p ∈ cq.preds := by
        suffices h : ∀ cqs : List CQ,
            p ∈ cqs.foldr (fun cq acc => cq.preds ∪ acc) ∅ → ∃ cq ∈ cqs, p ∈ cq.preds from
          h u.1 hp
        intro cqs hcqs
        induction cqs with
        | nil => simp at hcqs
        | cons cq tl ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hcqs
          rcases hcqs with h | h
          · exact ⟨cq, List.mem_cons_self, h⟩
          · obtain ⟨cq', h1, h2⟩ := ih h; exact ⟨cq', List.mem_cons_of_mem _ h1, h2⟩
      obtain ⟨cq, hcq, hpcq⟩ := hex_cq
      simp only [CQ.preds_def] at hpcq
      have hex_at : ∃ a ∈ cq.atoms, p ∈ a.preds := by
        suffices h : ∀ ats : List CQAtom,
            p ∈ ats.foldr (fun a acc => a.preds ∪ acc) ∅ → ∃ a ∈ ats, p ∈ a.preds from
          h cq.atoms hpcq
        intro ats hats
        induction ats with
        | nil => simp at hats
        | cons a tl ih =>
          simp only [List.foldr_cons, Finset.mem_union] at hats
          rcases hats with h | h
          · exact ⟨a, List.mem_cons_self, h⟩
          · obtain ⟨a', h1, h2⟩ := ih h; exact ⟨a', List.mem_cons_of_mem _ h1, h2⟩
      obtain ⟨a, ha, hpa⟩ := hex_at
      have ha1 := encPred_mem_CQAtom_le a hpa
      have ha2 := enc_mem_le_encList encCQAtom ha
      have ha3 : (encList encCQAtom cq.atoms).length ≤ (encCQ cq).length := by
        change _ ≤ (encPair (encList encNat) (encList encCQAtom) (cq.exVars, cq.atoms)).length
        simp only [length_encPair]; omega
      have ha4 := enc_mem_le_encList encCQ hcq
      change _ ≤ 6 * BΔ + 2
      have hu_eq : (encUCQ u.1).length = (encList encCQ u.1).length := rfl
      omega
  simp only [EKABDomain.domPred_def, encPredSym_length_eq]
  have h1 : (encNat 1).length = 1 := by decide
  have hid_add := encNat_add_le
    (max (Δ.preds.foldr (fun p acc => max p.id acc) 0)
      (max (Δ.tbox.preds.sup PredSym.id)
        (Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0))) 1
  rcases max_choice (Δ.preds.foldr (fun p acc => max p.id acc) 0)
      (max (Δ.tbox.preds.sup PredSym.id)
        (Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0)) with hm | hm
  · rw [hm] at hid_add ⊢; omega
  · rw [hm] at hid_add ⊢
    rcases max_choice (Δ.tbox.preds.sup PredSym.id)
        (Δ.allUCQs.foldr (fun u acc => max (u.1.preds.sup PredSym.id) acc) 0) with hm' | hm'
    · rw [hm'] at hid_add ⊢; omega
    · rw [hm'] at hid_add ⊢; omega

theorem encPredSym_shiftBase_le (p : PredSym) :
    (encPredSym (shiftBase p)).length ≤ 2 * (encPredSym p).length + 7 := by
  simp only [encPredSym_length_eq, shiftBase_def]
  have hadd := encNat_add_le (2 * p.id) 4
  have hmul := encNat_mul_le 2 p.id
  have h2 : (encNat 2).length = 2 := by decide
  have h4 : (encNat 4).length = 3 := by decide
  omega

theorem encPredSym_renameRewPred_le (k : ℕ) (p : PredSym) :
    (encPredSym (renameRewPred k p)).length ≤
      4 * (encNat k).length + 4 * (encPredSym p).length + 14 := by
  simp only [encPredSym_length_eq, renameRewPred_def]
  have h1 := encNat_add_le p.id 1
  have hpair := encNat_pair_le k (p.id + 1)
  have hmul := encNat_mul_le 2 (Nat.pair k (p.id + 1))
  have hadd := encNat_add_le (2 * Nat.pair k (p.id + 1)) 3
  have h2 : (encNat 2).length = 2 := by decide
  have h3 : (encNat 3).length = 2 := by decide
  have h1l : (encNat 1).length = 1 := by decide
  omega

theorem encPredSym_rwDomPred_le (k : ℕ) :
    (encPredSym (rwDomPred k)).length ≤ 4 * (encNat k).length + 13 := by
  simp only [encPredSym_length_eq, rwDomPred_def]
  have hpair := encNat_pair_le k 0
  have hmul := encNat_mul_le 2 (Nat.pair k 0)
  have hadd := encNat_add_le (2 * Nat.pair k 0) 3
  have h0 : (encNat 0).length = 0 := rfl
  have h1 : (encNat 1).length = 1 := by decide
  have h2 : (encNat 2).length = 2 := by decide
  have h3 : (encNat 3).length = 2 := by decide
  omega

private theorem vars_bound_of_atom (a : Atom) :
    a.vars.card ≤ (encAtom a).length ∧ ∀ v ∈ a.vars, (encNat v).length ≤ (encAtom a).length := by
  have ha_eq : (encAtom a).length =
      2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length := length_encPair _
  have hts : ∀ (ts : List Term),
      (ts.foldr (fun (t : Term) acc => t.vars ∪ acc) ∅).card ≤ (encList encTerm ts).length ∧
      ∀ v ∈ ts.foldr (fun (t : Term) acc => t.vars ∪ acc) ∅,
        (encNat v).length ≤ (encList encTerm ts).length := by
    intro ts
    induction ts with
    | nil => simp [encList_nil]
    | cons t tl ih =>
      have hcons : (encList encTerm (t :: tl)).length =
          2 * (encTerm t).length + 1 + (encList encTerm tl).length := by
        simp only [encList_cons, List.length_append, length_frame]
      simp only [List.foldr_cons, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · have hc := Finset.card_union_le t.vars (tl.foldr (fun (u : Term) acc => u.vars ∪ acc) ∅)
        have ht_card : t.vars.card ≤ 1 := by
          cases t <;> simp [Term.vars_eq1, Term.vars_eq2]
        omega
      · intro v hv
        rcases hv with h | h
        · cases t with
          | var w =>
            simp only [Term.vars_eq1, Finset.mem_singleton] at h; subst h
            have := encNat_le_encTerm_var v; omega
          | const _ => simp [Term.vars_eq2] at h
        · have := ih.2 v h; omega
  have h1 := hts a.args
  rw [Atom.vars_def]
  exact ⟨h1.1.trans (by omega), fun v hv => (h1.2 v hv).trans (by omega)⟩

private theorem vars_bound_of_rule (r : DatalogRule) :
    r.vars.toList.length ≤ (encDatalogRule r).length ∧
    ∀ v ∈ r.vars, (encNat v).length ≤ (encDatalogRule r).length := by
  set B_r := (encDatalogRule r).length
  have hr_eq : B_r = 2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length := by
    change (encPair encAtom (encList encLiteral) (r.head, r.body)).length = _
    exact length_encPair _
  have hbody_le : (encList encLiteral r.body).length ≤ B_r := by omega
  have hhead_le : (encAtom r.head).length ≤ B_r := encAtom_le_encDatalogRule_head r
  have hbs : ∀ (bs : List Literal),
      (bs.foldr (fun (l : Literal) acc => l.atom.vars ∪ acc) ∅).card ≤
        (encList encLiteral bs).length ∧
      ∀ v ∈ bs.foldr (fun (l : Literal) acc => l.atom.vars ∪ acc) ∅,
        (encNat v).length ≤ (encList encLiteral bs).length := by
    intro bs
    induction bs with
    | nil => simp [encList_nil]
    | cons l tl ih =>
      have hcons : (encList encLiteral (l :: tl)).length =
          2 * (encLiteral l).length + 1 + (encList encLiteral tl).length := by
        simp only [encList_cons, List.length_append, length_frame]
      have hl_eq : (encLiteral l).length =
          2 * (Turing.MultiTapeTM.encBool l.pos).length + 1 + (encAtom l.atom).length := by
        change (encPair Turing.MultiTapeTM.encBool encAtom (l.pos, l.atom)).length = _
        exact length_encPair _
      have hca := vars_bound_of_atom l.atom
      simp only [List.foldr_cons, Finset.mem_union]
      refine ⟨?_, ?_⟩
      · have hc := Finset.card_union_le l.atom.vars
          (tl.foldr (fun (x : Literal) acc => x.atom.vars ∪ acc) ∅)
        omega
      · intro v hv
        rcases hv with h | h
        · exact (hca.2 v h).trans (by omega)
        · exact (ih.2 v h).trans (by omega)
  have h1 := vars_bound_of_atom r.head
  have h2 := hbs r.body
  rw [DatalogRule.vars_def]
  refine ⟨?_, ?_⟩
  · rw [Finset.length_toList]
    exact (Finset.card_union_le _ _).trans (by omega)
  · intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact (h1.2 v h).trans hhead_le
    · exact (h2.2 v h).trans hbody_le

theorem enc_vars_guardRule_le (r : DatalogRule) (k : ℕ) :
    (encDatalogRule (guardRule k r)).length ≤
      70 * (encNat k).length * (encDatalogRule r).length +
        30 * (encDatalogRule r).length ^ 2 + 170 * (encDatalogRule r).length + 60 := by
  set B_k := (encNat k).length
  set B_r := (encDatalogRule r).length
  have hbody_le : (encList encLiteral r.body).length ≤ B_r := by
    change _ ≤ (encPair encAtom (encList encLiteral) (r.head, r.body)).length
    simp only [length_encPair]; omega
  have hhead_le : (encAtom r.head).length ≤ B_r := encAtom_le_encDatalogRule_head r
  have hpred_head : (encPredSym r.head.pred).length ≤ B_r :=
    (encPredSym_le_encAtom r.head).trans hhead_le
  have hmap_head : (encAtom (r.head.mapPred (renameRewPred k))).length ≤
      (encAtom r.head).length + 8 * B_k + 8 * B_r + 28 := by
    change (encPair encPredSym (encList encTerm) (renameRewPred k r.head.pred, r.head.args)).length
      ≤ _
    have h0 : (encAtom r.head).length =
        2 * (encPredSym r.head.pred).length + 1 + (encList encTerm r.head.args).length :=
      length_encPair _
    have hp := encPredSym_renameRewPred_le k r.head.pred
    simp only [length_encPair]
    omega
  have hmap_body : (encList encLiteral (r.body.map (Literal.mapPred (renameRewPred k)))).length ≤
      (4 * (4 * B_k + 4 * B_r + 14) + 1) * B_r := by
    have hel : ∀ l ∈ r.body,
        (encLiteral (l.mapPred (renameRewPred k))).length ≤
          (encLiteral l).length + (8 * B_k + 8 * B_r + 28) := by
      intro l hl
      have hp_l : (encPredSym l.atom.pred).length ≤ B_r :=
        (encPredSym_le_encAtom l.atom).trans (encAtom_le_encDatalogRule_body hl)
      have hp := encPredSym_renameRewPred_le k l.atom.pred
      change (encPair Turing.MultiTapeTM.encBool encAtom
        (l.pos, l.atom.mapPred (renameRewPred k))).length ≤
        (encPair Turing.MultiTapeTM.encBool encAtom (l.pos, l.atom)).length + _
      have ha1 : (encAtom (l.atom.mapPred (renameRewPred k))).length ≤
          (encAtom l.atom).length + 8 * B_k + 8 * B_r + 28 := by
        change (encPair encPredSym (encList encTerm)
          (renameRewPred k l.atom.pred, l.atom.args)).length ≤ _
        have heq : (encAtom l.atom).length =
            2 * (encPredSym l.atom.pred).length + 1 + (encList encTerm l.atom.args).length :=
          length_encPair _
        simp only [length_encPair]; omega
      simp only [length_encPair]; omega
    have hsub : ∀ bs : List Literal, (∀ l ∈ bs, l ∈ r.body) →
        (encList encLiteral (bs.map (Literal.mapPred (renameRewPred k)))).length ≤
        (encList encLiteral bs).length + bs.length * (16 * B_k + 16 * B_r + 56) := by
      intro bs hbs
      induction bs with
      | nil => simp [encList_nil]
      | cons l tl ih =>
        simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.length_cons]
        have hl1 := hel l (hbs l List.mem_cons_self)
        have htl := ih fun x hx => hbs x (List.mem_cons_of_mem _ hx)
        nlinarith
    have hlen_bs : r.body.length ≤ B_r := (len_le_encList encLiteral r.body).trans hbody_le
    have hmain := hsub r.body fun _ h => h
    nlinarith
  have hvars_bound := vars_bound_of_rule r
  have hdom_lits :
      (encList encLiteral (r.vars.toList.map fun v => ⟨true, ⟨rwDomPred k, [.var v]⟩⟩)).length ≤
        B_r * (2 * (16 * B_k + 4 * B_r + 40) + 2) + 1 := by
    have hel : ∀ v ∈ r.vars.toList,
        (encLiteral (⟨true, ⟨rwDomPred k, [.var v]⟩⟩ : Literal)).length ≤
          16 * B_k + 4 * B_r + 40 := by
      intro v hv
      have hvr := hvars_bound.2 v (Finset.mem_toList.mp hv)
      have hdom := encPredSym_rwDomPred_le k
      have hlit_len :
          (encLiteral (⟨true, ⟨rwDomPred k, [.var v]⟩⟩ : Literal)).length =
          2 * (Turing.MultiTapeTM.encBool true).length + 1 +
            (2 * (encPredSym (rwDomPred k)).length + 1 +
              (2 * (encTerm (.var v)).length + 1 + (encList encTerm []).length)) := by
        change (encPair Turing.MultiTapeTM.encBool encAtom _).length = _
        rw [length_encPair]
        have ha : (encAtom ⟨rwDomPred k, [.var v]⟩).length =
            2 * (encPredSym (rwDomPred k)).length + 1 + (encList encTerm [.var v]).length :=
          length_encPair _
        have hl : (encList encTerm [.var v]).length =
            2 * (encTerm (.var v)).length + 1 + (encList encTerm []).length := by
          simp only [encList_cons, List.length_append, length_frame]
        rw [ha, hl]
      have hbool : (Turing.MultiTapeTM.encBool true).length = 1 := rfl
      have hnil : (encList encTerm []).length = 0 := by simp [encList_nil]
      have htv : (encTerm (.var v)).length ≤ 1 + (encNat v).length := encTerm_length_le (.var v)
      rw [hlit_len, hbool, hnil]
      omega
    have henc := encList_length_le encLiteral
      (r.vars.toList.map fun v => (⟨true, ⟨rwDomPred k, [.var v]⟩⟩ : Literal))
      (16 * B_k + 4 * B_r + 40) (by
        intro l hl
        rw [List.mem_map] at hl
        obtain ⟨v, hv, rfl⟩ := hl
        exact hel v hv)
    rw [List.length_map] at henc
    nlinarith [hvars_bound.1]
  have happ_body := encList_append_length encLiteral
    (r.body.map (Literal.mapPred (renameRewPred k)))
    (r.vars.toList.map fun v => ⟨true, ⟨rwDomPred k, [.var v]⟩⟩)
  set headLen := (encAtom (r.head.mapPred (renameRewPred k))).length
  set bodyMapLen :=
    (encList encLiteral (r.body.map (Literal.mapPred (renameRewPred k)))).length
  set domLitsLen :=
    (encList encLiteral (r.vars.toList.map fun v => ⟨true, ⟨rwDomPred k, [.var v]⟩⟩)).length
  have hrule_len : (encDatalogRule (guardRule k r)).length =
      2 * headLen + 1 + (bodyMapLen + domLitsLen) := by
    change (encPair encAtom (encList encLiteral) _).length = _
    rw [guardRule_def, length_encPair]
    dsimp only
    rw [happ_body]
  have hBr1 : 1 ≤ B_r := by
    change 1 ≤ (encPair encAtom (encList encLiteral) (r.head, r.body)).length
    rw [length_encPair]; omega
  have hBr2 : B_r ≤ B_r ^ 2 := Nat.le_self_pow (by decide) B_r
  have hhead_bound : headLen ≤ 8 * B_k + 9 * B_r + 28 := by dsimp only [headLen]; omega
  have hbody_bound : bodyMapLen ≤ 16 * B_k * B_r + 16 * B_r ^ 2 + 57 * B_r := by
    dsimp only [bodyMapLen]; nlinarith
  have hdom_bound : domLitsLen ≤ 32 * B_k * B_r + 8 * B_r ^ 2 + 82 * B_r + 1 := by
    dsimp only [domLitsLen]; nlinarith
  nlinarith

theorem enc_domRules_le (k : ℕ) (cs : Finset ℕ) (B_k B_c C_len : ℕ)
    (hk : (encNat k).length ≤ B_k) (hcard : cs.card ≤ C_len)
    (hc : ∀ c ∈ cs, (encNat c).length ≤ B_c) :
    (encDatalogProgram (domRules k cs)).length ≤
      C_len * (32 * B_k + 8 * B_c + 124) + 32 * B_k + 202 := by
  have hdom := encPredSym_rwDomPred_le k
  have hpred0 : (encPredSym predOrig).length = 6 := by
    rw [encPredSym_length_eq]; decide
  have hnil_t : (encList encTerm []).length = 0 := by simp [encList_nil]
  have hnil_l : (encList encLiteral []).length = 0 := by simp [encList_nil]
  have h0_l : (encNat 0).length = 0 := rfl
  have hr1 : (encDatalogRule ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩).length ≤
      16 * B_k + 100 := by
    have hlen : (encDatalogRule
        ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩).length =
        2 * (2 * (encPredSym (rwDomPred k)).length + 1 +
          (2 * (encTerm (.var 0)).length + 1 + (encList encTerm []).length)) + 1 +
        (2 * (2 * (Turing.MultiTapeTM.encBool true).length + 1 +
          (2 * (encPredSym predOrig).length + 1 +
            (2 * (encTerm (.var 0)).length + 1 + (encList encTerm []).length))) + 1 +
          (encList encLiteral []).length) := by
      change (encPair encAtom (encList encLiteral) _).length = _
      rw [length_encPair]
      have ha1 : (encAtom ⟨rwDomPred k, [.var 0]⟩).length =
          2 * (encPredSym (rwDomPred k)).length + 1 + (encList encTerm [.var 0]).length :=
        length_encPair _
      have ha2 : (encAtom ⟨predOrig, [.var 0]⟩).length =
          2 * (encPredSym predOrig).length + 1 + (encList encTerm [.var 0]).length :=
        length_encPair _
      have hl1 : (encList encTerm [.var 0]).length =
          2 * (encTerm (.var 0)).length + 1 + (encList encTerm []).length := by
        simp only [encList_cons, List.length_append, length_frame]
      have hl2 : (encList encLiteral [⟨true, ⟨predOrig, [.var 0]⟩⟩]).length =
          2 * (encLiteral ⟨true, ⟨predOrig, [.var 0]⟩⟩).length + 1 +
            (encList encLiteral []).length := by
        simp only [encList_cons, List.length_append, length_frame]
      have hl3 : (encLiteral ⟨true, ⟨predOrig, [.var 0]⟩⟩).length =
          2 * (Turing.MultiTapeTM.encBool true).length + 1 +
            (encAtom ⟨predOrig, [.var 0]⟩).length := by
        change (encPair Turing.MultiTapeTM.encBool encAtom _).length = _
        exact length_encPair _
      rw [ha1, hl1, hl2, hl3, ha2, hl1]
    have htv0 : (encTerm (.var 0)).length = 1 := by simp [encTerm_def, mkEnc_def]
    have hbool : (Turing.MultiTapeTM.encBool true).length = 1 := rfl
    omega
  have hcs_rules : (encList encDatalogRule
      (cs.toList.map fun c => ⟨⟨rwDomPred k, [.const c]⟩, []⟩)).length ≤
      cs.toList.length * (32 * B_k + 8 * B_c + 124) + 1 := by
    have hmem : ∀ r ∈ cs.toList.map fun c => ⟨⟨rwDomPred k, [.const c]⟩, []⟩,
        (encDatalogRule r).length ≤ 16 * B_k + 4 * B_c + 61 := by
      intro r hr
      rw [List.mem_map] at hr
      obtain ⟨c, hcm, rfl⟩ := hr
      have hcc := hc c (Finset.mem_toList.mp hcm)
      have hlen : (encDatalogRule ⟨⟨rwDomPred k, [.const c]⟩, []⟩).length =
          2 * (2 * (encPredSym (rwDomPred k)).length + 1 +
            (2 * (encTerm (.const c)).length + 1 + (encList encTerm []).length)) + 1 +
          (encList encLiteral []).length := by
        change (encPair encAtom (encList encLiteral) _).length = _
        rw [length_encPair]
        have ha1 : (encAtom ⟨rwDomPred k, [.const c]⟩).length =
            2 * (encPredSym (rwDomPred k)).length + 1 + (encList encTerm [.const c]).length :=
          length_encPair _
        have hl1 : (encList encTerm [.const c]).length =
            2 * (encTerm (.const c)).length + 1 + (encList encTerm []).length := by
          simp only [encList_cons, List.length_append, length_frame]
        rw [ha1, hl1]
      have htc : (encTerm (.const c)).length ≤ 1 + (encNat c).length := encTerm_length_le (.const c)
      omega
    exact (encList_length_le encDatalogRule _ (16 * B_k + 4 * B_c + 61) hmem).trans (by
      rw [List.length_map]; nlinarith)
  have hcons : (encDatalogProgram (domRules k cs)).length =
      2 * (encDatalogRule ⟨⟨rwDomPred k, [.var 0]⟩, [⟨true, ⟨predOrig, [.var 0]⟩⟩]⟩).length + 1 +
      (encList encDatalogRule (cs.toList.map fun c => ⟨⟨rwDomPred k, [.const c]⟩, []⟩)).length := by
    change (encList encDatalogRule _).length = _
    simp only [domRules_def, encList_cons, List.length_append, length_frame]
  rw [hcons, Finset.length_toList] at *
  nlinarith

private theorem enc_copyRule_le (Δ : EKABDomain) (k : ℕ) (p : PredSym)
    (hp_len : (encPredSym p).length ≤ 14 * (encEKABDomain Δ).length + 10) (har : p.arity ≤ 2) :
    (encDatalogRule (copyRule Δ k p)).length ≤
      16 * (encNat k).length + 336 * (encEKABDomain Δ).length + 388 := by
  have hren := encPredSym_renameRewPred_le k p
  have hsrc : (encPredSym (Δ.srcPred p)).length ≤ 28 * (encEKABDomain Δ).length + 27 := by
    dsimp only [EKABDomain.srcPred_def]
    split_ifs
    · have hp0 : (encPredSym predOrig).length = 6 := by rw [encPredSym_length_eq]; decide
      omega
    · exact (encPredSym_shiftBase_le p).trans (by omega)
  have hv : (encList encTerm (varTerms p.arity)).length ≤ 13 := by
    have hlt : (varTerms p.arity).length ≤ 2 := by simp [varTerms_def, har]
    apply (encList_length_le encTerm _ 2 ?_).trans (by omega)
    intro t ht
    simp only [varTerms_def, List.mem_map, List.mem_range] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hti := encTerm_length_le (.var i)
    dsimp only at hti
    have hni : (encNat i).length ≤ 1 := by
      have : i ≤ 1 := by omega
      exact (encNat_le_self i).trans this
    omega
  have hrl : (encDatalogRule (copyRule Δ k p)).length =
      2 * (2 * (encPredSym (renameRewPred k p)).length + 1 +
        (encList encTerm (varTerms p.arity)).length) + 1 +
      (2 * (2 * (Turing.MultiTapeTM.encBool true).length + 1 +
        (2 * (encPredSym (Δ.srcPred p)).length + 1 +
          (encList encTerm (varTerms p.arity)).length)) + 1 +
        (encList encLiteral []).length) := by
    change (encPair encAtom (encList encLiteral) _).length = _
    rw [copyRule_def, length_encPair]
    have ha1 : (encAtom ⟨renameRewPred k p, varTerms p.arity⟩).length =
        2 * (encPredSym (renameRewPred k p)).length + 1 +
          (encList encTerm (varTerms p.arity)).length := length_encPair _
    have ha2 : (encAtom ⟨Δ.srcPred p, varTerms p.arity⟩).length =
        2 * (encPredSym (Δ.srcPred p)).length + 1 +
          (encList encTerm (varTerms p.arity)).length := length_encPair _
    have hl : (encList encLiteral [⟨true, ⟨Δ.srcPred p, varTerms p.arity⟩⟩]).length =
        2 * (encLiteral ⟨true, ⟨Δ.srcPred p, varTerms p.arity⟩⟩).length + 1 +
          (encList encLiteral []).length := by
      simp only [encList_cons, List.length_append, length_frame]
    have hl0 : (encLiteral ⟨true, ⟨Δ.srcPred p, varTerms p.arity⟩⟩).length =
        2 * (Turing.MultiTapeTM.encBool true).length + 1 +
          (encAtom ⟨Δ.srcPred p, varTerms p.arity⟩).length := by
      change (encPair Turing.MultiTapeTM.encBool encAtom _).length = _
      exact length_encPair _
    rw [ha1, hl, hl0, ha2]
  have hbool : (Turing.MultiTapeTM.encBool true).length = 1 := rfl
  have hnil : (encList encLiteral []).length = 0 := by simp [encList_nil]
  omega

theorem enc_copyRulesTrim_le (Δ : EKABDomain) (k : ℕ) :
    (encDatalogProgram (copyRulesTrim Δ k)).length ≤
      Δ.rewPreds.length *
        (32 * (encNat k).length + 672 * (encEKABDomain Δ).length + 778) + 1 := by
  have hBdom := encPredSym_domPred_le Δ
  have hpreds_le : (encList encPredSym Δ.preds).length ≤ (encEKABDomain Δ).length := by
    change _ ≤ (encPair (encList encPredSym)
      (encPair (encList encEKABAction) (encList encFOFormula))
      (Δ.preds, (Δ.actions, Δ.tbox))).length
    simp only [length_encPair]; omega
  have hmem : ∀ p ∈ Δ.rewPreds,
      (encPredSym p).length ≤ 14 * (encEKABDomain Δ).length + 10 := by
    intro p hp
    simp only [EKABDomain.rewPreds_def, List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact hBdom
    · exact (enc_mem_le_encList encPredSym hp).trans (by omega)
  have henc := encList_length_le encDatalogRule (copyRulesTrim Δ k)
    (16 * (encNat k).length + 336 * (encEKABDomain Δ).length + 388) (fun r hr => by
      rcases mem_copyRulesTrim_iff.mp hr with ⟨p, hp, har, rfl⟩
      exact enc_copyRule_le Δ k p (hmem p hp) har)
  have hlen : (copyRulesTrim Δ k).length ≤ Δ.rewPreds.length := by
    rw [copyRulesTrim_def, List.length_map]
    exact List.length_filter_le _ _
  set B_k := (encNat k).length
  set BΔ := (encEKABDomain Δ).length
  change (encList encDatalogRule (copyRulesTrim Δ k)).length ≤ _ at henc ⊢
  nlinarith

private theorem enc_origGuard_le (vs : List ℕ) :
    (encFOFormula (origGuard vs)).length ≤ 45 * (encList encNat vs).length + 5 := by
  induction vs with
  | nil =>
    rw [origGuard_def, FOFormula.bigAnd_def]
    simp only [List.map_nil, List.foldr_nil, encFO_len, serializeFO_eq1, encList_nil,
      List.length_nil, List.length_cons]
    omega
  | cons v tl ih =>
    have hstep : (encFOFormula (origGuard (v :: tl))).length =
        5 + 2 * (encFOFormula (.atom ⟨predOrig, [.var v]⟩)).length +
          (encFOFormula (origGuard tl)).length := by
      change (encFOFormula (.and (.atom ⟨predOrig, [.var v]⟩) (origGuard tl))).length = _
      rw [encFO_len, serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame, ← encFO_len]
      omega
    have hat : (encFOFormula (.atom ⟨predOrig, [.var v]⟩)).length ≤
        2 * (encNat v).length + 20 := by
      have hp0 : (encPredSym predOrig).length = 6 := by rw [encPredSym_length_eq]; decide
      have ha : (encAtom ⟨predOrig, [.var v]⟩).length =
          2 * (encPredSym predOrig).length + 1 +
            (2 * (encTerm (.var v)).length + 1 + (encList encTerm []).length) := by
        change (encPair encPredSym (encList encTerm) _).length = _
        rw [length_encPair]
        have hl : (encList encTerm [.var v]).length =
            2 * (encTerm (.var v)).length + 1 + (encList encTerm []).length := by
          simp only [encList_cons, List.length_append, length_frame]
        rw [hl]
      have htv : (encTerm (.var v)).length ≤ 1 + (encNat v).length := encTerm_length_le (.var v)
      have hnil : (encList encTerm []).length = 0 := by simp [encList_nil]
      have hf0 : (encFOFormula (.atom ⟨predOrig, [.var v]⟩)).length =
          4 + (encAtom ⟨predOrig, [.var v]⟩).length := by
        rw [encFO_len, serializeFO_eq3]; simp only [List.length_cons]; omega
      omega
    have hcons : (encList encNat (v :: tl)).length =
        2 * (encNat v).length + 1 + (encList encNat tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    omega

private theorem encList_termVar_le (fv : List ℕ) :
    (encList encTerm (fv.map Term.var)).length ≤ 3 * (encList encNat fv).length := by
  induction fv with
  | nil => simp [encList_nil]
  | cons v tl ih =>
    simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    have htv : (encTerm (.var v)).length ≤ 1 + (encNat v).length := encTerm_length_le (.var v)
    omega

private theorem enc_compileECQ_bound (ansOf : UCQ → List ℕ → PredSym) (K : ℕ) (hK : 1 ≤ K)
    (φ : ECQ) (hans : ∀ u ∈ φ.ucqs, (encPredSym (ansOf u.1 u.2)).length ≤ K) :
    (encFOFormula (compileECQ ansOf φ)).length ≤ (12 * K + 40) * (encECQ φ).length := by
  induction φ with
  | atom a =>
    have ha1 : (encAtom (a.mapPred shiftBase)).length ≤ 2 * (encAtom a).length + 14 := by
      have hs := encPredSym_shiftBase_le a.pred
      have ha0 : (encAtom a).length =
          2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length := length_encPair _
      have ha2 : (encAtom (a.mapPred shiftBase)).length =
          2 * (encPredSym (shiftBase a.pred)).length + 1 + (encList encTerm a.args).length :=
        length_encPair _
      omega
    have h0 : (encFOFormula (compileECQ ansOf (.atom a))).length =
        4 + (encAtom (a.mapPred shiftBase)).length := by
      rw [compileECQ_eq1, encFO_len, serializeFO_eq3]; simp only [List.length_cons]; omega
    have h1 : (encECQ (.atom a)).length = 3 + (encAtom a).length := by
      rw [encECQ_len, serializeECQ_eq1]; simp only [List.length_cons]; omega
    nlinarith
  | ucq q fv =>
    have ha : (encPredSym (ansOf q fv)).length ≤ K := hans (q, fv) (by simp [ECQ.ucqs_eq2])
    have ht := encList_termVar_le fv
    have h0 : (encFOFormula (compileECQ ansOf (.ucq q fv))).length =
        4 + (2 * (encPredSym (ansOf q fv)).length + 1 +
          (encList encTerm (fv.map Term.var)).length) := by
      rw [compileECQ_eq2, encFO_len, serializeFO_eq3]; simp only [List.length_cons]
      have ha0 : (encAtom ⟨ansOf q fv, fv.map Term.var⟩).length =
          2 * (encPredSym (ansOf q fv)).length + 1 +
            (encList encTerm (fv.map Term.var)).length := by
        change (encPair encPredSym (encList encTerm) _).length = _
        exact length_encPair _
      omega
    have h1 : (encECQ (.ucq q fv)).length =
        3 + (2 * (encUCQ q).length + 1 + (encList encNat fv).length) := by
      rw [encECQ_len, serializeECQ_eq2]; simp only [List.length_cons, length_encPair]; omega
    nlinarith
  | not ψ ih =>
    have hih := ih hans
    have h0 : (encFOFormula (compileECQ ansOf ψ.not)).length =
        4 + (encFOFormula (compileECQ ansOf ψ)).length := by
      rw [compileECQ_eq3, encFO_len, serializeFO_eq5]
      simp only [List.length_cons, ← encFO_len]; omega
    have h1 : (encECQ ψ.not).length = 3 + (encECQ ψ).length := by
      rw [encECQ_len, serializeECQ_eq3]
      simp only [List.length_cons, ← encECQ_len]; omega
    nlinarith
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have hih₁ := ih₁ fun u hu => hans u (by simp [ECQ.ucqs_eq4, hu])
    have hih₂ := ih₂ fun u hu => hans u (by simp [ECQ.ucqs_eq4, hu])
    have h0 : (encFOFormula (compileECQ ansOf (ψ₁.and ψ₂))).length =
        5 + 2 * (encFOFormula (compileECQ ansOf ψ₁)).length +
          (encFOFormula (compileECQ ansOf ψ₂)).length := by
      rw [compileECQ_eq4, encFO_len, serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame, ← encFO_len]; omega
    have h1 : (encECQ (ψ₁.and ψ₂)).length =
        4 + 2 * (encECQ ψ₁).length + (encECQ ψ₂).length := by
      rw [encECQ_len, serializeECQ_eq4]
      simp only [List.length_cons, List.length_append, length_frame, ← encECQ_len]; omega
    nlinarith
  | ex v ψ ih =>
    have hih := ih hans
    have hat : (encFOFormula (.atom ⟨predOrig, [.var v]⟩)).length ≤ 2 * (encNat v).length + 20 := by
      have hp0 : (encPredSym predOrig).length = 6 := by rw [encPredSym_length_eq]; decide
      have ha : (encAtom ⟨predOrig, [.var v]⟩).length =
          2 * (encPredSym predOrig).length + 1 +
            (2 * (encTerm (.var v)).length + 1 + (encList encTerm []).length) := by
        change (encPair encPredSym (encList encTerm) _).length = _
        rw [length_encPair]
        have hl : (encList encTerm [.var v]).length =
            2 * (encTerm (.var v)).length + 1 + (encList encTerm []).length := by
          simp only [encList_cons, List.length_append, length_frame]
        rw [hl]
      have htv : (encTerm (.var v)).length ≤ 1 + (encNat v).length := encTerm_length_le (.var v)
      have hnil : (encList encTerm []).length = 0 := by simp [encList_nil]
      have hf0 : (encFOFormula (.atom ⟨predOrig, [.var v]⟩)).length =
          4 + (encAtom ⟨predOrig, [.var v]⟩).length := by
        rw [encFO_len, serializeFO_eq3]; simp only [List.length_cons]; omega
      omega
    have h0 : (encFOFormula (compileECQ ansOf (.ex v ψ))).length =
        10 + 2 * (encNat v).length + 2 * (encFOFormula (.atom ⟨predOrig, [.var v]⟩)).length +
          (encFOFormula (compileECQ ansOf ψ)).length := by
      rw [compileECQ_eq5, encFO_len, serializeFO_eq8, serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame, ← encFO_len]; omega
    have h1 : (encECQ (.ex v ψ)).length = 4 + 2 * (encNat v).length + (encECQ ψ).length := by
      rw [encECQ_len, serializeECQ_eq5]
      simp only [List.length_cons, List.length_append, length_frame, ← encECQ_len]; omega
    nlinarith

private theorem encAtom_mapPred_shiftBase_le (a : Atom) :
    (encAtom (a.mapPred shiftBase)).length ≤ 2 * (encAtom a).length + 14 := by
  have hs := encPredSym_shiftBase_le a.pred
  have ha0 : (encAtom a).length =
      2 * (encPredSym a.pred).length + 1 + (encList encTerm a.args).length := length_encPair _
  have ha2 : (encAtom (a.mapPred shiftBase)).length =
      2 * (encPredSym (shiftBase a.pred)).length + 1 + (encList encTerm a.args).length :=
    length_encPair _
  omega

theorem enc_compileAction_le (ansOf : UCQ → List ℕ → PredSym) (K : ℕ) (hK : 1 ≤ K)
    (a : EKABAction)
    (hans_pre : ∀ u ∈ a.pre.ucqs, (encPredSym (ansOf u.1 u.2)).length ≤ K)
    (hans_eff : ∀ e ∈ a.effs, ∀ u ∈ e.cond.ucqs, (encPredSym (ansOf u.1 u.2)).length ≤ K) :
    (encPDDLAction (compileAction ansOf a)).length ≤ 400 * K * (encEKABAction a).length ^ 2 := by
  have ha_eq : (encEKABAction a).length =
      2 * (encList encNat a.params).length + 1 +
      (2 * (encECQ a.pre).length + 1 + (encList encEKABEffect a.effs).length) := by
    change (encPair (encList encNat) (encPair encECQ (encList encEKABEffect))
      (a.params, (a.pre, a.effs))).length = _
    simp only [length_encPair]
  have hBa : 2 ≤ (encEKABAction a).length := by omega
  have hpre_c := enc_compileECQ_bound ansOf K hK a.pre hans_pre
  have hog_a := enc_origGuard_le a.params
  have hS_len : (encFOFormula (.atom ⟨predS, []⟩)).length = 7 := by
    rw [encFO_len, serializeFO_eq3]; simp only [List.length_cons]
    have ha : (encAtom ⟨predS, []⟩).length = 2 * (encPredSym predS).length + 1 := by
      change (encPair encPredSym (encList encTerm) (predS, [])).length = _
      rw [length_encPair]; simp [encList_nil]
    have hp : (encPredSym predS).length = 1 := by rw [encPredSym_length_eq]; decide
    omega
  have hBot_len : (encFOFormula (.not (.atom ⟨predPBot, []⟩))).length = 15 := by
    rw [encFO_len, serializeFO_eq5, serializeFO_eq3]; simp only [List.length_cons]
    have ha : (encAtom ⟨predPBot, []⟩).length = 2 * (encPredSym predPBot).length + 1 := by
      change (encPair encPredSym (encList encTerm) (predPBot, [])).length = _
      rw [length_encPair]; simp [encList_nil]
    have hp : (encPredSym predPBot).length = 3 := by rw [encPredSym_length_eq]; decide
    omega
  have hpre_full :
      (encFOFormula (compileAction ansOf a).pre).length ≤
        (12 * K + 70) * (encEKABAction a).length + 100 := by
    have h0 : (encFOFormula (compileAction ansOf a).pre).length =
        5 + 2 * (encFOFormula (.atom ⟨predS, []⟩)).length +
        (5 + 2 * (encFOFormula (origGuard a.params)).length +
          (5 + 2 * (encFOFormula (.not (.atom ⟨predPBot, []⟩))).length +
            (encFOFormula (compileECQ ansOf a.pre)).length)) := by
      rw [compileAction_def, encFO_len, serializeFO_eq6, serializeFO_eq6, serializeFO_eq6]
      simp only [List.length_cons, List.length_append, length_frame, ← encFO_len]
      omega
    nlinarith
  have heff_mem : ∀ e ∈ a.effs,
      (encPDDLEffect (compileEffect ansOf e)).length ≤
        (30 * K + 120) * (encEKABEffect e).length := by
    intro e he
    have he_eq : (encEKABEffect e).length =
        2 * (encList encNat e.vars).length + 1 +
        (2 * (encECQ e.cond).length + 1 +
        (2 * (encList encAtom e.add).length + 1 + (encList encAtom e.del).length)) := by
      change (encPair (encList encNat)
        (encPair encECQ (encPair (encList encAtom) (encList encAtom)))
        (e.vars, (e.cond, (e.add, e.del)))).length = _
      simp only [length_encPair]
    have hog := enc_origGuard_le e.vars
    have hcond := enc_compileECQ_bound ansOf K hK e.cond (hans_eff e he)
    have hmap_at : ∀ ts : List Atom,
        (encList encAtom (ts.map (Atom.mapPred shiftBase))).length ≤
          2 * (encList encAtom ts).length + ts.length * 28 + 1 := by
      intro ts
      induction ts with
      | nil => simp [encList_nil]
      | cons at0 tl ih =>
        have hm := encAtom_mapPred_shiftBase_le at0
        simp only [List.map_cons, encList_cons, List.length_append, length_frame, List.length_cons]
        omega
    have hadd : (encList encAtom (e.add.map (Atom.mapPred shiftBase))).length ≤
        30 * (encList encAtom e.add).length + 1 := by
      have hm := hmap_at e.add
      have hl := len_le_encList encAtom e.add
      omega
    have hdel : (encList encAtom (e.del.map (Atom.mapPred shiftBase))).length ≤
        30 * (encList encAtom e.del).length + 1 := by
      have hm := hmap_at e.del
      have hl := len_le_encList encAtom e.del
      omega
    have hres : (encPDDLEffect (compileEffect ansOf e)).length =
        2 * (encList encNat e.vars).length + 1 +
        (2 * (5 + 2 * (encFOFormula (origGuard e.vars)).length +
          (encFOFormula (compileECQ ansOf e.cond)).length) + 1 +
        (2 * (encList encAtom (e.add.map (Atom.mapPred shiftBase))).length + 1 +
          (encList encAtom (e.del.map (Atom.mapPred shiftBase))).length)) := by
      change (encPair (encList encNat)
        (encPair encFOFormula (encPair (encList encAtom) (encList encAtom))) _).length = _
      simp only [compileEffect_def, length_encPair]
      have hf0 : (encFOFormula (.and (origGuard e.vars) (compileECQ ansOf e.cond))).length =
          5 + 2 * (encFOFormula (origGuard e.vars)).length +
            (encFOFormula (compileECQ ansOf e.cond)).length := by
        rw [encFO_len, serializeFO_eq6]
        simp only [List.length_cons, List.length_append, length_frame, ← encFO_len]; omega
      rw [hf0]
    have he1 : 1 ≤ (encEKABEffect e).length := by omega
    nlinarith
  have heffs_le : (encList encPDDLEffect (a.effs.map (compileEffect ansOf))).length ≤
      a.effs.length * (2 * ((30 * K + 120) * (encList encEKABEffect a.effs).length) + 2) + 1 := by
    apply (encList_length_le encPDDLEffect (a.effs.map (compileEffect ansOf))
      ((30 * K + 120) * (encList encEKABEffect a.effs).length)
      (fun eff' heff' => by
        rw [List.mem_map] at heff'
        obtain ⟨e, he, rfl⟩ := heff'
        have hm := enc_mem_le_encList encEKABEffect he
        exact (heff_mem e he).trans (Nat.mul_le_mul_left _ hm))).trans (by
      rw [List.length_map])
  have ha_effs_len : a.effs.length ≤ (encList encEKABEffect a.effs).length :=
    len_le_encList encEKABEffect a.effs
  have hact_res : (encPDDLAction (compileAction ansOf a)).length =
      2 * (encList encNat a.params).length + 1 +
      (2 * (encFOFormula (compileAction ansOf a).pre).length + 1 +
        (encList encPDDLEffect (a.effs.map (compileEffect ansOf))).length) := by
    change (encPair (encList encNat) (encPair encFOFormula (encList encPDDLEffect)) _).length = _
    simp only [compileAction_def, length_encPair]
  by_cases hB2 : (encEKABAction a).length = 2
  · have hE0 : (encList encEKABEffect a.effs).length = 0 := by omega
    have ha0 : a.effs.length = 0 := by omega
    rw [ha0, Nat.zero_mul, zero_add] at heffs_le
    rw [hB2] at hpre_full ⊢
    nlinarith
  · have hB3 : 3 ≤ (encEKABAction a).length := by omega
    have hE : (encList encEKABEffect a.effs).length ≤ (encEKABAction a).length := by omega
    have hK_eff : 30 * K + 120 ≤ 150 * K := by omega
    have hBa2 : 3 * (encEKABAction a).length ≤ (encEKABAction a).length ^ 2 := by nlinarith
    have hB9 : 9 ≤ (encEKABAction a).length ^ 2 := by nlinarith
    have hmul1 : a.effs.length * (encList encEKABEffect a.effs).length ≤
        (encEKABAction a).length ^ 2 := by nlinarith
    have heffs_sq : (encList encPDDLEffect (a.effs.map (compileEffect ansOf))).length ≤
        300 * K * (encEKABAction a).length ^ 2 + 2 * (encEKABAction a).length + 1 := by
      nlinarith
    nlinarith

end Papers.arxiv_2203_09361
