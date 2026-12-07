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

public import Papers.arxiv_2203_09361.Planning
import Mathlib.Tactic.Linarith

/-!
# Bit-Length and Predicate-Shifted Copy-Rule Helpers for Corollary 1

Helper lemmas supporting `Papers.arxiv_2203_09361.HornSROIQCor`:
- Binary bit-length bounds (`nat_lt_two_pow_bits_length`, `bits_length_le_of_lt_two_pow`,
  `encNat_add_le`) and predicate-renaming encoding bounds (`encProg_mapPred_le`);
- Semantic equivalence (`copyShiftedProg_model_iff`) for a Datalog¬ program whose predicates are
  shifted disjointly from `baseP` with explicit copy rules `shiftP(p)(x⃗) ← p(x⃗)`.
-/

public section

namespace Papers.arxiv_2203_09361

open Turing.MultiTapeTM

private theorem mem_foldr_union_iff {α β : Type*} [DecidableEq β] (f : α → Finset β)
    (l : List α) (x : β) :
    x ∈ l.foldr (fun a acc => f a ∪ acc) (∅ : Finset β) ↔ ∃ a ∈ l, x ∈ f a := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons, exists_eq_or_imp]

theorem nat_lt_two_pow_bits_length (m : ℕ) : m < 2 ^ m.bits.length := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    by_cases hbn : n = 0 ∧ b = false
    · rcases hbn with ⟨rfl, rfl⟩; simp
    · have hne : n = 0 → b = true := fun h => by
        cases b
        · exact absurd ⟨h, rfl⟩ hbn
        · rfl
      rw [Nat.bits_append_bit n b hne, List.length_cons, pow_succ', Nat.bit_val]
      cases b <;> simp <;> omega

theorem bits_length_le_of_lt_two_pow {m k : ℕ} (h : m < 2 ^ k) : m.bits.length ≤ k := by
  induction m using Nat.binaryRec generalizing k with
  | zero => simp
  | bit b n ih =>
    by_cases hbn : n = 0 ∧ b = false
    · rcases hbn with ⟨rfl, rfl⟩; simp
    · have hne : n = 0 → b = true := fun h1 => by
        cases b
        · exact absurd ⟨h1, rfl⟩ hbn
        · rfl
      rw [Nat.bits_append_bit n b hne, List.length_cons]
      have hk : 1 ≤ k := by
        rcases k with _ | k'
        · exfalso; rw [pow_zero, Nat.bit_val] at h
          cases b
          · simp at hbn h; omega
          · simp at h
        · omega
      have hsub : n < 2 ^ (k - 1) := by
        rw [Nat.bit_val] at h
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
        simp only [Nat.succ_sub_one, pow_succ'] at h ⊢
        cases b <;> simp at h <;> omega
      have := ih hsub
      omega

theorem encNat_add_le (a b : ℕ) :
    (encNat (a + b)).length ≤ max (encNat a).length (encNat b).length + 1 := by
  change (a + b).bits.length ≤ max a.bits.length b.bits.length + 1
  apply bits_length_le_of_lt_two_pow
  have ha := nat_lt_two_pow_bits_length a
  have hb := nat_lt_two_pow_bits_length b
  have ha1 : 2 ^ a.bits.length ≤ 2 ^ max a.bits.length b.bits.length :=
    Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have hb1 : 2 ^ b.bits.length ≤ 2 ^ max a.bits.length b.bits.length :=
    Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ']
  omega

private theorem encList_mapPred_literal_le (f : PredSym → PredSym) (bs : List Literal)
    (B : ℕ) (hf : ∀ p : PredSym, (encPredSym (f p)).length ≤ (encPredSym p).length + B) :
    (encList encLiteral (bs.map (Literal.mapPred f))).length ≤
      (4 * B + 1) * (encList encLiteral bs).length := by
  induction bs with
  | nil => simp [encList_nil]
  | cons l tl ih =>
    have hlen1 : (encList encLiteral ((l :: tl).map (Literal.mapPred f))).length =
        2 * (encLiteral (l.mapPred f)).length + 1 +
          (encList encLiteral (tl.map (Literal.mapPred f))).length := by
      simp only [List.map_cons, encList_cons, List.length_append, length_frame]
    have hlen2 : (encList encLiteral (l :: tl)).length =
        2 * (encLiteral l).length + 1 + (encList encLiteral tl).length := by
      simp only [encList_cons, List.length_append, length_frame]
    have hl : (encLiteral (l.mapPred f)).length ≤ (encLiteral l).length + 2 * B := by
      have h1 : (encLiteral (l.mapPred f)).length =
          2 * (encBool l.pos).length + 1 + (encAtom (l.atom.mapPred f)).length :=
        length_encPair _
      have h2 : (encLiteral l).length =
          2 * (encBool l.pos).length + 1 + (encAtom l.atom).length := length_encPair _
      have h3 : (encAtom (l.atom.mapPred f)).length =
          2 * (encPredSym (f l.atom.pred)).length + 1 + (encList encTerm l.atom.args).length :=
        length_encPair _
      have h4 : (encAtom l.atom).length =
          2 * (encPredSym l.atom.pred).length + 1 + (encList encTerm l.atom.args).length :=
        length_encPair _
      have hfp := hf l.atom.pred
      omega
    have hlpos : 1 ≤ (encLiteral l).length := by
      have h2 : (encLiteral l).length =
          2 * (encBool l.pos).length + 1 + (encAtom l.atom).length := length_encPair _
      omega
    rw [hlen1, hlen2]
    nlinarith

theorem encProg_mapPred_le (f : PredSym → PredSym) (R : DatalogProgram)
    (B : ℕ) (hf : ∀ p : PredSym, (encPredSym (f p)).length ≤ (encPredSym p).length + B) :
    (encDatalogProgram (R.mapPred f)).length ≤
      (8 * B + 1) * (encDatalogProgram R).length := by
  induction R with
  | nil => simp [DatalogProgram.mapPred_def, encDatalogProgram_def, encList_nil]
  | cons r tl ih =>
    have hlen1 : (encDatalogProgram (DatalogProgram.mapPred f (r :: tl))).length =
        2 * (encDatalogRule (r.mapPred f)).length + 1 +
          (encDatalogProgram (DatalogProgram.mapPred f tl)).length := by
      change (encList encDatalogRule
        (DatalogRule.mapPred f r :: List.map (DatalogRule.mapPred f) tl)).length = _
      simp only [encList_cons, List.length_append, length_frame]; rfl
    have hlen2 : (encDatalogProgram (r :: tl)).length =
        2 * (encDatalogRule r).length + 1 + (encDatalogProgram tl).length := by
      change (encList encDatalogRule (r :: tl)).length = _
      simp only [encList_cons, List.length_append, length_frame]; rfl
    have hr : (encDatalogRule (r.mapPred f)).length ≤ (4 * B + 1) * (encDatalogRule r).length := by
      have h1 : (encDatalogRule (r.mapPred f)).length =
          2 * (encAtom (r.head.mapPred f)).length + 1 +
            (encList encLiteral (r.body.map (Literal.mapPred f))).length :=
        length_encPair _
      have h2 : (encDatalogRule r).length =
          2 * (encAtom r.head).length + 1 + (encList encLiteral r.body).length :=
        length_encPair _
      have hhd : (encAtom (r.head.mapPred f)).length ≤ (encAtom r.head).length + 2 * B := by
        have ha1 : (encAtom (r.head.mapPred f)).length =
            2 * (encPredSym (f r.head.pred)).length + 1 + (encList encTerm r.head.args).length :=
          length_encPair _
        have ha2 : (encAtom r.head).length =
            2 * (encPredSym r.head.pred).length + 1 + (encList encTerm r.head.args).length :=
          length_encPair _
        have hfp := hf r.head.pred
        omega
      have hbd := encList_mapPred_literal_le f r.body B hf
      have hhdpos : 1 ≤ (encAtom r.head).length := by
        have ha2 : (encAtom r.head).length =
            2 * (encPredSym r.head.pred).length + 1 + (encList encTerm r.head.args).length :=
          length_encPair _
        omega
      rw [h1, h2]
      nlinarith
    have ih' : (encDatalogProgram (DatalogProgram.mapPred f tl)).length ≤
        (8 * B + 1) * (encDatalogProgram tl).length := ih
    rw [hlen1, hlen2]
    nlinarith

private theorem mem_lfp_of_prev {R : DatalogProgram} {stratum : PredSym → ℕ} {k : ℕ}
    {O : Finset ℕ} {M : Set GroundAtom} :
    M ⊆ OrderHom.lfp (stratumStep R stratum k O M) := fun _ hx => by
  rw [← OrderHom.map_lfp (stratumStep R stratum k O M)]
  exact Or.inl hx

theorem copyShiftedProg_model_iff (R : DatalogProgram) (S : Stratification R)
    (baseP : List PredSym) (M : ℕ) (hM : ∀ p ∈ baseP, p.id < M)
    (O : Finset ℕ) (init : State)
    (hinit_base : ∀ a ∈ init, a.pred ∈ baseP ∧ a.args.length = a.pred.arity)
    (hinit_O : init.adom ⊆ O) :
    let shiftP : PredSym → PredSym := fun p => ⟨p.id + M, p.arity⟩
    let copyRules : DatalogProgram := baseP.map fun p =>
      ⟨⟨shiftP p, (List.range p.arity).map Term.var⟩,
       [⟨true, ⟨p, (List.range p.arity).map Term.var⟩⟩]⟩
    let prog' : DatalogProgram := copyRules ++ R.mapPred shiftP
    let strat' : PredSym → ℕ := fun q => if q.id < M then 0 else S.stratum ⟨q.id - M, q.arity⟩
    ∀ k,
      (∀ a, a.pred ∈ baseP → (a ∈ prog'.evalStrata strat' O { a | a ∈ init } k ↔ a ∈ init)) ∧
      (∀ p args, S.stratum p < k →
        (⟨shiftP p, args⟩ ∈ prog'.evalStrata strat' O { a | a ∈ init } k ↔
          ⟨p, args⟩ ∈ R.evalStrata S.stratum O { a | a ∈ init } k)) ∧
      (∀ p args, k ≤ S.stratum p →
        ⟨shiftP p, args⟩ ∉ prog'.evalStrata strat' O { a | a ∈ init } k) := by
  intro shiftP copyRules prog' strat' k
  have hshift_inj : Function.Injective shiftP := fun p q h => by
    cases p; cases q
    simp only [shiftP, PredSym.mk.injEq] at h
    exact congrArg₂ PredSym.mk (by omega) h.2
  have hstrat_shift : ∀ p, strat' (shiftP p) = S.stratum p := fun p => by
    cases p
    simp only [strat', shiftP]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    simp
  have hinit_lt_stratum : ∀ k a, a ∈ R.evalStrata S.stratum O { a | a ∈ init } k →
      k ≤ S.stratum a.pred → a ∈ init := by
    intro m
    induction m with
    | zero => intro a ha _; exact ha
    | succ m ih =>
      intro a ha hge
      have hsub : R.evalStrata S.stratum O { a | a ∈ init } (m + 1) ⊆
          R.evalStrata S.stratum O { a | a ∈ init } m ∪ { b | S.stratum b.pred = m } := by
        apply OrderHom.lfp_le
        intro b hb
        rcases hb with hprev | ⟨r, hr, hstr, _, _, _, rfl⟩
        · exact Or.inl hprev
        · exact Or.inr hstr
      rcases hsub ha with hm | hstr
      · exact ih a hm (by omega)
      · exfalso; simp only [Set.mem_ofPred_eq] at hstr; omega
  induction k with
  | zero =>
    refine ⟨fun _ _ => Iff.rfl, fun _ _ h => False.elim (Nat.not_lt_zero _ h), ?_⟩
    intro p args _ h
    have hlt := hM _ (hinit_base _ h).1
    simp [shiftP] at hlt
  | succ k ih =>
    set M'_k := prog'.evalStrata strat' O { a | a ∈ init } k
    set M_k := R.evalStrata S.stratum O { a | a ∈ init } k
    set F'_k := OrderHom.lfp (stratumStep prog' strat' k O M'_k)
    set F_k := OrderHom.lfp (stratumStep R S.stratum k O M_k)
    have hbase' : ∀ a, a.pred ∈ baseP → (a ∈ F'_k ↔ a ∈ init) := by
      intro a ha
      have hsub : F'_k ⊆ M'_k ∪ { b | M ≤ b.pred.id } := by
        apply OrderHom.lfp_le
        intro b hb
        rcases hb with hprev | ⟨r, hr, _, _, _, _, rfl⟩
        · exact Or.inl hprev
        · right
          simp only [prog', copyRules, List.mem_append, List.mem_map,
            DatalogProgram.mapPred_def] at hr
          rcases hr with ⟨p, _, hreq⟩ | ⟨r0, _, hreq⟩
          · rw [← hreq]; simp [Atom.ground_def, shiftP]
          · rw [← hreq]; simp [Atom.ground_def, DatalogRule.mapPred_def, Atom.mapPred_def, shiftP]
      constructor
      · intro hb
        rcases hsub hb with hm | hge
        · exact (ih.1 a ha).mp hm
        · have hlt := hM a.pred ha; simp only [Set.mem_ofPred_eq] at hge; omega
      · intro hin
        exact mem_lfp_of_prev ((ih.1 a ha).mpr hin)
    have hge' : ∀ p args, k + 1 ≤ S.stratum p → ⟨shiftP p, args⟩ ∉ F'_k := by
      intro p args hle hmem
      have hsub : F'_k ⊆ M'_k ∪ { b | strat' b.pred = k } := by
        apply OrderHom.lfp_le
        intro b hb
        rcases hb with hprev | ⟨r, hr, hstr, _, _, _, rfl⟩
        · exact Or.inl hprev
        · exact Or.inr hstr
      rcases hsub hmem with hm | hstr
      · exact ih.2.2 p args (by omega) hm
      · simp only [Set.mem_ofPred_eq, hstrat_shift] at hstr; omega
    have hlt' : ∀ p args, S.stratum p < k → (⟨shiftP p, args⟩ ∈ F'_k ↔ ⟨p, args⟩ ∈ F_k) := by
      intro p args hlt
      have h1 : ⟨shiftP p, args⟩ ∈ F'_k ↔ ⟨shiftP p, args⟩ ∈ M'_k := by
        constructor
        · intro hm
          have hsub : F'_k ⊆ M'_k ∪ { b | strat' b.pred = k } := by
            apply OrderHom.lfp_le
            intro b hb
            rcases hb with hprev | ⟨r, hr, hstr, _, _, _, rfl⟩
            · exact Or.inl hprev
            · exact Or.inr hstr
          rcases hsub hm with hp | hstr
          · exact hp
          · simp only [Set.mem_ofPred_eq, hstrat_shift] at hstr; omega
        · intro hm
          exact mem_lfp_of_prev hm
      have h2 : ⟨p, args⟩ ∈ F_k ↔ ⟨p, args⟩ ∈ M_k := by
        constructor
        · intro hm
          have hsub : F_k ⊆ M_k ∪ { b | S.stratum b.pred = k } := by
            apply OrderHom.lfp_le
            intro b hb
            rcases hb with hprev | ⟨r, hr, hstr, _, _, _, rfl⟩
            · exact Or.inl hprev
            · exact Or.inr hstr
          rcases hsub hm with hp | hstr
          · exact hp
          · simp only [Set.mem_ofPred_eq] at hstr; omega
        · intro hm
          exact mem_lfp_of_prev hm
      rw [h1, h2]
      exact ih.2.1 p args hlt
    have heq' : ∀ p args, S.stratum p = k → (⟨shiftP p, args⟩ ∈ F'_k ↔ ⟨p, args⟩ ∈ F_k) := by
      intro p args hstrp
      constructor
      · intro hmem
        let T' : Set GroundAtom := M'_k ∪ { a | ∃ q args, S.stratum q = k ∧
          a = ⟨shiftP q, args⟩ ∧ ⟨q, args⟩ ∈ F_k }
        have hT'_sub : F'_k ⊆ T' := by
          apply OrderHom.lfp_le
          intro a ha
          rcases ha with hp | ⟨r, hr, hrstr, θ, hθO, hbody, rfl⟩
          · exact Or.inl hp
          · simp only [prog', copyRules, List.mem_append, List.mem_map,
              DatalogProgram.mapPred_def] at hr
            rcases hr with ⟨q, hq, hreq⟩ | ⟨r0, hr0, hreq⟩
            · subst hreq
              right
              refine ⟨q, _, ?_, rfl, ?_⟩
              · simpa [hstrat_shift] using hrstr
              · have hbody_mem :
                    (⟨true, ⟨q, (List.range q.arity).map Term.var⟩⟩ : Literal) ∈
                      ([⟨true, ⟨q, (List.range q.arity).map Term.var⟩⟩] : List Literal) :=
                  List.mem_cons_self
                have hqM := hbody _ hbody_mem
                simp only [Literal.holdsAt_def, ↓reduceIte] at hqM
                have hqPred : (⟨q, ((List.range q.arity).map Term.var).map (Term.eval θ)⟩ :
                    GroundAtom).pred ∈ baseP := hq
                have hqIn : ⟨q, ((List.range q.arity).map Term.var).map (Term.eval θ)⟩ ∈ init := by
                  rcases hqM with hp' | hT'
                  · exact (ih.1 _ hqPred).mp hp'
                  · exfalso
                    have hqMlt := hM q hq
                    rcases hT' with ⟨_, _, _, heq, _⟩
                    have hpid := congrArg (fun x : GroundAtom => x.pred.id) heq
                    simp [Atom.ground_def, shiftP] at hpid; omega
                have hMk : M_k ⊆ F_k := mem_lfp_of_prev
                exact hMk (base_subset_evalStrata R S.stratum O { a | a ∈ init } k hqIn)
            · subst hreq
              right
              refine ⟨r0.head.pred, r0.head.args.map (Term.eval θ), ?_, rfl, ?_⟩
              · simpa [DatalogRule.mapPred_def, Atom.mapPred_def, hstrat_shift] using hrstr
              · have hR_fix : stratumStep R S.stratum k O M_k F_k = F_k := OrderHom.map_lfp _
                rw [← hR_fix]
                right
                refine ⟨r0, hr0, by
                  simpa [DatalogRule.mapPred_def, Atom.mapPred_def, hstrat_shift] using hrstr,
                  θ, ?_, ?_, rfl⟩
                · intro v hv
                  apply hθO v
                  simp only [DatalogRule.mapPred_def, DatalogRule.vars_def, Atom.mapPred_def,
                    Atom.vars_def, Finset.mem_union] at hv ⊢
                  rcases hv with hv1 | hv2
                  · exact Or.inl hv1
                  · right
                    rw [mem_foldr_union_iff] at hv2 ⊢
                    obtain ⟨l, hl, hvl⟩ := hv2
                    refine ⟨l.mapPred shiftP, List.mem_map.mpr ⟨l, hl, rfl⟩, ?_⟩
                    simpa [Literal.mapPred_def, Atom.mapPred_def, Atom.vars_def] using hvl
                · intro l hl
                  have hl' : l.mapPred shiftP ∈ (r0.mapPred shiftP).body :=
                    List.mem_map.mpr ⟨l, hl, rfl⟩
                  have hbm := hbody (l.mapPred shiftP) hl'
                  have hground : (l.atom.mapPred shiftP).ground θ =
                      ⟨shiftP l.atom.pred, l.atom.args.map (Term.eval θ)⟩ := rfl
                  cases hpos_eq : l.pos
                  · simp only [Literal.holdsAt_def, Literal.mapPred_def, hpos_eq] at hbm ⊢
                    rw [hground] at hbm
                    have hlt0 : S.stratum l.atom.pred < k := by
                      have := S.neg_lt r0 hr0 l hl hpos_eq
                      have hstr0 : S.stratum r0.head.pred = k := by
                        simpa [DatalogRule.mapPred_def, Atom.mapPred_def, hstrat_shift] using hrstr
                      omega
                    intro hm
                    exact hbm ((ih.2.1 l.atom.pred _ hlt0).mpr hm)
                  · simp only [Literal.holdsAt_def, Literal.mapPred_def, hpos_eq,
                      ↓reduceIte] at hbm ⊢
                    rw [hground] at hbm
                    rcases hbm with hmprev | ⟨q, qargs, _, hqeq, hqF⟩
                    · have hlt0 : S.stratum l.atom.pred < k := by
                        by_contra hge
                        exact ih.2.2 l.atom.pred _ (by omega) hmprev
                      exact mem_lfp_of_prev ((ih.2.1 l.atom.pred _ hlt0).mp hmprev)
                    · have hqp : q = l.atom.pred := hshift_inj (congrArg GroundAtom.pred hqeq.symm)
                      have hqa : qargs = l.atom.args.map (Term.eval θ) :=
                        congrArg GroundAtom.args hqeq.symm
                      subst hqp hqa
                      exact hqF
        rcases hT'_sub hmem with hm | ⟨q, qargs, _, hqeq, hqF⟩
        · exfalso; exact ih.2.2 p args (by omega) hm
        · have hpq : p = q := hshift_inj (congrArg GroundAtom.pred hqeq)
          have harg : args = qargs := congrArg GroundAtom.args hqeq
          rw [hpq, harg]; exact hqF
      · intro hmem
        have hF_copy : ∀ (q : PredSym) (qargs : List ℕ),
            ⟨q, qargs⟩ ∈ init → S.stratum q = k → ⟨shiftP q, qargs⟩ ∈ F'_k := by
          intro q qargs hqIn hqk
          have hqBase := hinit_base _ hqIn
          dsimp only at hqBase
          have hrmem : ⟨⟨shiftP q, (List.range q.arity).map Term.var⟩,
              [⟨true, ⟨q, (List.range q.arity).map Term.var⟩⟩]⟩ ∈ prog' :=
            List.mem_append_left _ (List.mem_map.mpr ⟨q, hqBase.1, rfl⟩)
          have hF'_fix : stratumStep prog' strat' k O M'_k F'_k = F'_k := OrderHom.map_lfp _
          rw [← hF'_fix]
          right
          let θ : ℕ → ℕ := fun i => qargs.getD i 0
          refine ⟨_, hrmem, by simp [hstrat_shift, hqk], θ, ?_, ?_, ?_⟩
          · intro v hv
            simp only [DatalogRule.vars_def, Atom.vars_def, List.foldr_cons, List.foldr_nil,
              Finset.union_empty, Finset.mem_union] at hv
            have hvar : ∀ (n : ℕ) (w : ℕ),
                w ∈ ((List.range n).map Term.var).foldr (fun t acc => t.vars ∪ acc) ∅ →
                  w < n := by
              intro n w hw
              rw [mem_foldr_union_iff] at hw
              obtain ⟨t, ht, hwt⟩ := hw
              rcases List.mem_map.mp ht with ⟨i, hi, rfl⟩
              rw [Term.vars_eq1, Finset.mem_singleton] at hwt
              rw [hwt]; exact List.mem_range.mp hi
            have hvlt : v < q.arity := by
              rcases hv with h1 | h2
              · exact hvar _ _ h1
              · exact hvar _ _ h2
            have hmemq : θ v ∈ qargs := by
              simp only [θ, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : v < qargs.length), Option.getD_some]
              exact List.getElem_mem _
            apply hinit_O
            rw [State.adom_def, mem_foldr_union_iff]
            exact ⟨⟨q, qargs⟩, hqIn, List.mem_toFinset.mpr hmemq⟩
          · intro l hl
            rw [List.mem_singleton] at hl; subst hl
            simp only [Literal.holdsAt_def, ↓reduceIte]
            have hgr : (⟨q, (List.range q.arity).map Term.var⟩ : Atom).ground θ =
                ⟨q, qargs⟩ := by
              simp only [Atom.ground_def, List.map_map, GroundAtom.mk.injEq, true_and]
              apply List.ext_getElem
              · simp [hqBase.2]
              · intro i hi1 hi2
                simp [Term.eval_eq1, θ, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : i < qargs.length)]
            rw [hgr]
            exact (hbase' _ hqBase.1).mpr hqIn
          · simp only [Atom.ground_def, List.map_map, GroundAtom.mk.injEq, true_and]
            apply List.ext_getElem
            · simp [hqBase.2]
            · intro i hi1 hi2
              simp [Term.eval_eq1, θ, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : i < qargs.length)]
        let T : Set GroundAtom := M_k ∪ { a | S.stratum a.pred = k ∧
          ⟨shiftP a.pred, a.args⟩ ∈ F'_k }
        have hT_sub : F_k ⊆ T := by
          apply OrderHom.lfp_le
          intro a ha
          rcases ha with hp | ⟨r, hr, hrstr, θ, hθO, hbody, rfl⟩
          · exact Or.inl hp
          · right
            refine ⟨hrstr, ?_⟩
            have hF'_fix : stratumStep prog' strat' k O M'_k F'_k = F'_k := OrderHom.map_lfp _
            rw [← hF'_fix]
            right
            refine ⟨r.mapPred shiftP,
              List.mem_append_right _ (List.mem_map.mpr ⟨r, hr, rfl⟩),
              by simpa [DatalogRule.mapPred_def, Atom.mapPred_def, hstrat_shift] using hrstr,
              θ, ?_, ?_, rfl⟩
            · intro v hv
              apply hθO v
              simp only [DatalogRule.mapPred_def, DatalogRule.vars_def, Atom.mapPred_def,
                Atom.vars_def, Finset.mem_union] at hv ⊢
              rcases hv with hv1 | hv2
              · exact Or.inl hv1
              · right
                rw [mem_foldr_union_iff] at hv2 ⊢
                obtain ⟨l', hl', hvl'⟩ := hv2
                rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
                exact ⟨l, hl,
                  by simpa [Literal.mapPred_def, Atom.mapPred_def, Atom.vars_def] using hvl'⟩
            · intro l' hl'
              rcases List.mem_map.mp hl' with ⟨l, hl, rfl⟩
              have hground : (l.atom.mapPred shiftP).ground θ =
                  ⟨shiftP l.atom.pred, l.atom.args.map (Term.eval θ)⟩ := rfl
              have hbm := hbody l hl
              cases hpos_eq : l.pos
              · simp only [Literal.holdsAt_def, Literal.mapPred_def, hpos_eq] at hbm ⊢
                rw [hground]
                have hlt0 : S.stratum l.atom.pred < k := by
                  have := S.neg_lt r hr l hl hpos_eq; omega
                intro hm
                exact hbm ((ih.2.1 l.atom.pred _ hlt0).mp hm)
              · simp only [Literal.holdsAt_def, Literal.mapPred_def, hpos_eq,
                  ↓reduceIte] at hbm ⊢
                rw [hground]
                rcases hbm with hmMk | ⟨hlk, hF'⟩
                · by_cases hlt0 : S.stratum l.atom.pred < k
                  · exact mem_lfp_of_prev ((ih.2.1 l.atom.pred _ hlt0).mpr hmMk)
                  · have hinit_l := hinit_lt_stratum k _ hmMk (by
                      rw [Atom.ground_def]; dsimp only; omega)
                    have hltS := S.pos_le r hr l hl hpos_eq
                    have heqk : S.stratum l.atom.pred = k := by omega
                    exact hF_copy l.atom.pred _ hinit_l heqk
                · exact hF'
        rcases hT_sub hmem with hm | ⟨_, hF'⟩
        · exact hF_copy p args (hinit_lt_stratum k _ hm (by dsimp only; omega)) hstrp
        · exact hF'
    refine ⟨hbase', ?_, hge'⟩
    intro p args hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt0 | rfl
    · exact hlt' p args hlt0
    · exact heq' p args rfl

end Papers.arxiv_2203_09361
