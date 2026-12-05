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

public import Papers.arxiv_2203_09361.HornALCHOIQRewritingMeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Vector Datalog¬ Rewriting for Horn-ALCHOIQ: Explicit Polynomial Size Bound

Defines syntactic size metrics for atoms, rules, Datalog¬ programs, normal-form
Horn-$\mathcal{ALCHOIQ}$ TBoxes, UCQs, and predicate signature lists, and proves the explicit
polynomial upper bound `hornALCHOIQProg_size_poly` (`≤ 5000 * S ^ 7`) for `hornALCHOIQProg`.
-/

public section

namespace Papers.arxiv_2203_09361

/-! ### Syntactic Size Metrics -/

/-- Syntactic size of an atom (`1 + arity`). -/
@[expose]
def Atom.size (a : Atom) : ℕ := 1 + a.args.length

/-- Syntactic size of a Datalog¬ rule. -/
@[expose]
def DatalogRule.size (r : DatalogRule) : ℕ :=
  r.head.size + r.body.foldr (fun l acc => l.atom.size + acc) 0

/-- Syntactic size of a Datalog¬ program. -/
@[expose]
def DatalogProgram.size (R : DatalogProgram) : ℕ :=
  R.foldr (fun r acc => r.size + acc) 0

/-- Syntactic size of a normal-form Horn-$\mathcal{ALCHOIQ}$ TBox. -/
@[expose]
def HornALCHOIQTBox.size (T : HornALCHOIQTBox) : ℕ :=
  T.concepts.length + T.roles.length + T.inds.length +
    T.axioms.foldr (fun ax acc =>
      (match ax with | .conj lhs _ => lhs.length + 2 | _ => 4) + acc) 0 + 1

/-- Syntactic size of a UCQ. -/
@[expose]
def UCQ.size (uq : UCQ) : ℕ :=
  uq.foldr (fun cq acc => cq.atoms.length + cq.terms.length + cq.exVars.length + 1 + acc) 0 + 1

/-- Syntactic size of a predicate signature list. -/
@[expose]
def sigListSize (sigList : List PredSym) : ℕ :=
  sigList.foldr (fun p acc => p.arity + 1 + acc) 0 + 1

/-! ### Helper Size Lemmas -/

private theorem prog_size_append (R₁ R₂ : DatalogProgram) :
    DatalogProgram.size (R₁ ++ R₂) = R₁.size + R₂.size := by
  unfold DatalogProgram.size
  induction R₁ with
  | nil => simp
  | cons r rs ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

private theorem prog_size_le_of_bound (R : DatalogProgram) (B : ℕ)
    (h : ∀ r ∈ R, r.size ≤ B) : R.size ≤ R.length * B := by
  unfold DatalogProgram.size
  induction R with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h1 := h r List.mem_cons_self
    have h2 := ih (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem body_size_append (bs₁ bs₂ : List Literal) :
    (bs₁ ++ bs₂).foldr (fun l acc => l.atom.size + acc) 0 =
    bs₁.foldr (fun l acc => l.atom.size + acc) 0 +
    bs₂.foldr (fun l acc => l.atom.size + acc) 0 := by
  induction bs₁ with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, List.foldr_cons, ih]; omega

private theorem body_size_le_of_bound (bs : List Literal) (B : ℕ)
    (h : ∀ l ∈ bs, l.atom.size ≤ B) :
    bs.foldr (fun l acc => l.atom.size + acc) 0 ≤ bs.length * B := by
  induction bs with
  | nil => simp
  | cons l ls ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h1 := h l List.mem_cons_self
    have h2 := ih (fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem prog_size_flatMap_le {α : Type*} (l : List α) (f : α → DatalogProgram) (B : ℕ)
    (h : ∀ x ∈ l, (f x).size ≤ B) : DatalogProgram.size (l.flatMap f) ≤ l.length * B := by
  induction l with
  | nil => simp [DatalogProgram.size]
  | cons x xs ih =>
    simp only [List.flatMap_cons, prog_size_append, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (B : ℕ)
    (h : ∀ x ∈ l, (f x).length ≤ B) : (l.flatMap f).length ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [Nat.add_mul, Nat.one_mul]; omega

private theorem filterMap_length_le {α β : Type*} (l : List α) (f : α → Option β) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filterMap_cons, List.length_cons]
    cases f x <;> simp <;> omega

private theorem indVec_length (t : Term) (m : ℕ) : (indVec t m).length = nodeAr m := by
  simp [indVec_def, nodeAr_def]

private theorem anonVec_length (bits : List Term) : (anonVec bits).length = 2 + bits.length := by
  simp [anonVec_def]; omega

private theorem coNamedVec_length (u : List Term) (k : ℕ) :
    (coNamedVec u k).length = u.length + k + 2 := by
  simp [coNamedVec_def]; omega

private theorem coAnonVec_length (x r : List Term) (c : Term) :
    (coAnonVec x r c).length = 4 + x.length + r.length := by
  simp [coAnonVec_def]; omega

private theorem cqMatchSlot_length (cq : CQ) (m k freeBase : ℕ) (i : Fin cq.terms.length) :
    (cqMatchSlot cq m k freeBase i).length = coAr m k := by
  dsimp only [cqMatchSlot_def]
  generalize cq.terms.get i = t
  cases t with
  | const c => simp [coNamedVec_length, indVec_length, nodeAr_def, coAr_def]; omega
  | var v =>
    dsimp only
    split_ifs
    · simp [matchSlot_def, vBlock_def]
    · simp [coNamedVec_length, indVec_length, nodeAr_def, coAr_def]; omega

private theorem cqMatchTuple_length (cq : CQ) (m k freeBase : ℕ) :
    (cqMatchTuple cq m k freeBase).length = cq.terms.length * coAr m k := by
  dsimp only [cqMatchTuple_def]
  have hlen : ∀ (l : List (Fin cq.terms.length)),
      (l.flatMap (cqMatchSlot cq m k freeBase)).length = l.length * coAr m k := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.flatMap_cons, List.length_append, cqMatchSlot_length, ih, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega
  rw [hlen, List.length_finRange]

private theorem maxLits_size_le (freshId : ℕ) (a b c : List Term) :
    (maxLits freshId a b c).foldr (fun l acc => l.atom.size + acc) 0 ≤ c.length * 4 := by
  have h1 := body_size_le_of_bound (maxLits freshId a b c) 4 (by
    intro l hl; simp only [maxLits_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl
    simp [posLit_def, Atom.size])
  have h2 : (maxLits freshId a b c).length ≤ c.length := by simp [maxLits_def]
  exact h1.trans (Nat.mul_le_mul_right 4 h2)

private theorem bitGuards_size_le (freshId : ℕ) (ts : List Term) :
    (bitGuards freshId ts).foldr (fun l acc => l.atom.size + acc) 0 ≤ ts.length * 2 := by
  have h1 := body_size_le_of_bound (bitGuards freshId ts) 2 (by
    intro l hl; simp only [bitGuards_def, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl
    simp [posLit_def, Atom.size])
  simpa [bitGuards_def] using h1

private theorem rule_size_le_of_bound (r : DatalogRule) (B : ℕ)
    (hh : r.head.size ≤ B) (hb : ∀ l ∈ r.body, l.atom.size ≤ B) :
    r.size ≤ (1 + r.body.length) * B := by
  unfold DatalogRule.size
  have h1 := body_size_le_of_bound r.body B hb
  rw [Nat.add_mul, Nat.one_mul]; omega

/-! ### Per-Component Polynomial Size Bounds -/

private theorem primHelperRules_size_le {f m k S : ℕ} (hS1 : 1 ≤ S) (hmS : m ≤ S) (hkS : k ≤ S) :
    (primHelperRules f m k).size ≤ 200 * S ^ 2 := by
  have hlen : (primHelperRules f m k).length ≤ 12 * S := by
    simp only [primHelperRules_def, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_range]; omega
  have hrule : ∀ r ∈ primHelperRules f m k, r.size ≤ 15 * S := by
    intro r hr
    simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hr
    rcases hr with ((((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨pos, hpos, rfl⟩))
    all_goals try (simp [DatalogRule.size, Atom.size]; omega)
    · unfold DatalogRule.size
      have hb := bitGuards_size_le f (vBlock 0 (k + m))
      simp only [Atom.size, List.length_append, vBlock_def, List.length_map,
        List.length_range] at hb ⊢
      omega
    · unfold DatalogRule.size
      dsimp only
      rw [body_size_append, body_size_append]
      have hpos_lt := List.mem_range.mp hpos
      have hb1 := bitGuards_size_le f (vBlock 0 pos)
      have hb2 := bitGuards_size_le f (vBlock pos (k + m - pos - 1))
      have hb3 := bitGuards_size_le f (vBlock (pos + (k + m)) (k + m - pos - 1))
      simp only [Atom.size, List.length_append, List.length_cons, List.length_nil, vBlock_def,
        List.length_map, List.length_range] at hb1 hb2 hb3 ⊢
      omega
  calc (primHelperRules f m k).size
      ≤ (primHelperRules f m k).length * (15 * S) := prog_size_le_of_bound _ _ hrule
    _ ≤ (12 * S) * (15 * S) := Nat.mul_le_mul_right _ hlen
    _ = 180 * S ^ 2 := by ring
    _ ≤ 200 * S ^ 2 := by nlinarith

private theorem indSeedRules_size_le (T : HornALCHOIQTBox) (uq : UCQ) (sigList : List PredSym)
    {f S : ℕ} (hS1 : 1 ≤ S) (hmS : T.concepts.length ≤ S) (hsig_len : sigList.length ≤ S)
    (hsig_ar : ∀ p ∈ sigList, p.arity ≤ S) (hnom : T.nominals.card ≤ S)
    (hqconst : uq.consts.card ≤ 2 * S) :
    (indSeedRules T uq sigList f).size ≤ 100 * S ^ 3 := by
  set m := T.concepts.length
  dsimp only [indSeedRules_def]
  rw [prog_size_append]
  let constBody : ℕ → DatalogProgram := fun c =>
    [⟨⟨pActive f m, indVec (.const c) m⟩, []⟩, ⟨⟨pNamed f m, indVec (.const c) m⟩, []⟩]
  let sigBody : PredSym → DatalogProgram := fun p =>
    (List.range p.arity).flatMap fun pos =>
      ([⟨⟨pActive f m, indVec (.var pos) m⟩, [posLit p (vBlock 0 p.arity)]⟩,
        ⟨⟨pNamed f m, indVec (.var pos) m⟩, [posLit p (vBlock 0 p.arity)]⟩] : DatalogProgram)
  have hconst : DatalogProgram.size (([0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList).flatMap
      constBody) ≤ 50 * S ^ 2 := by
    have hlen : ([0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList).length ≤ 6 * S := by
      simp only [List.length_append, List.length_cons, List.length_nil, Finset.length_toList]
      omega
    have hsub := prog_size_flatMap_le ([0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList)
      constBody (8 * S) (by
        intro c _
        simp only [constBody, DatalogProgram.size, List.foldr_cons, List.foldr_nil,
          DatalogRule.size, Atom.size, indVec_length, nodeAr_def]; omega)
    calc _ ≤ _ := hsub
      _ ≤ (6 * S) * (8 * S) := Nat.mul_le_mul_right _ hlen
      _ = 48 * S ^ 2 := by ring
      _ ≤ 50 * S ^ 2 := by nlinarith
  have hsig : DatalogProgram.size (sigList.flatMap sigBody) ≤ 20 * S ^ 3 := by
    have hsub := prog_size_flatMap_le sigList sigBody (20 * S ^ 2) (by
      intro p hp
      have hpa := hsig_ar p hp
      have h2 := prog_size_flatMap_le (List.range p.arity) (fun pos =>
        ([⟨⟨pActive f m, indVec (.var pos) m⟩, [posLit p (vBlock 0 p.arity)]⟩,
          ⟨⟨pNamed f m, indVec (.var pos) m⟩, [posLit p (vBlock 0 p.arity)]⟩] : DatalogProgram))
        (12 * S) (by
          intro pos _
          simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, DatalogRule.size,
            Atom.size, indVec_length, nodeAr_def, posLit_def, vBlock_def, List.length_map,
              List.length_range]
          omega)
      calc _ ≤ _ := h2
        _ ≤ S * (12 * S) := Nat.mul_le_mul_right _ (by simp [hpa])
        _ ≤ 20 * S ^ 2 := by nlinarith)
    calc _ ≤ _ := hsub
      _ ≤ S * (20 * S ^ 2) := Nat.mul_le_mul_right _ hsig_len
      _ = 20 * S ^ 3 := by ring
  change DatalogProgram.size (([0, 1, 2] ++ T.nominals.toList ++ uq.consts.toList).flatMap
    constBody) + DatalogProgram.size (sigList.flatMap sigBody) ≤ 100 * S ^ 3
  have hS2 : S ^ 2 ≤ S ^ 3 := by nlinarith
  nlinarith

private theorem satCoreRules_size_le (T : HornALCHOIQTBox) {f S : ℕ}
    (hS1 : 1 ≤ S) (hmS : T.concepts.length ≤ S) (hkS : T.roles.length ≤ S) :
    (satCoreRules T f).size ≤ 600 * S ^ 3 := by
  have hlen : (satCoreRules T f).length ≤ 15 * S ^ 2 := by
    dsimp only [satCoreRules_def]
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_cons,
      List.length_nil]
    have hfl : ((List.finRange T.roles.length).flatMap fun jr =>
        (List.finRange T.concepts.length).map fun ic =>
          ({ head := ⟨pConcept f T.concepts.length ic.val,
               anonVec ((vBlock (nodeAr T.concepts.length) T.concepts.length).set
                 ic.val (.const 1))⟩,
             body := [posLit (pRole f T.concepts.length jr.val)
               (vBlock 0 (nodeAr T.concepts.length) ++
                 anonVec ((vBlock (nodeAr T.concepts.length) T.concepts.length).set
                   ic.val (.const 1)))] } : DatalogRule)).length ≤ S ^ 2 := by
      have h := flatMap_length_le (List.finRange T.roles.length)
        (fun jr => (List.finRange T.concepts.length).map fun ic =>
          ({ head := ⟨pConcept f T.concepts.length ic.val,
               anonVec ((vBlock (nodeAr T.concepts.length) T.concepts.length).set
                 ic.val (.const 1))⟩,
             body := [posLit (pRole f T.concepts.length jr.val)
               (vBlock 0 (nodeAr T.concepts.length) ++
                 anonVec ((vBlock (nodeAr T.concepts.length) T.concepts.length).set
                   ic.val (.const 1)))] } : DatalogRule))
        T.concepts.length (by intro _ _; simp)
      simp only [List.length_finRange] at h; nlinarith
    have hS2 : S ≤ S ^ 2 := by nlinarith
    nlinarith
  have hrule : ∀ r ∈ satCoreRules T f, r.size ≤ 40 * S := by
    intro r hr
    simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ((((((((((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      (rfl | rfl)) | ⟨_, _, _, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, rfl⟩) | (rfl | rfl))
    all_goals
      simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
        List.length_append, List.length_cons, List.length_nil, List.length_set, indVec_length,
        anonVec_length, nodeAr_def, vBlock_def, cList_def, invRoleVars_def, encRSet_length,
          List.length_map,
        List.length_range, List.length_finRange]
      omega
  calc (satCoreRules T f).size
      ≤ (satCoreRules T f).length * (40 * S) := prog_size_le_of_bound _ _ hrule
    _ ≤ (15 * S ^ 2) * (40 * S) := Nat.mul_le_mul_right _ hlen
    _ = 600 * S ^ 3 := by ring

private theorem satAxiomRules_size_le (T : HornALCHOIQTBox) {f S : ℕ}
    (hS1 : 1 ≤ S) (hmS : T.concepts.length ≤ S) (hkS : T.roles.length ≤ S)
    (hax_len : T.axioms.length ≤ S)
    (hlhs_le : ∀ ax ∈ T.axioms, match ax with | .conj lhs _ => lhs.length ≤ S | _ => True) :
    (satAxiomRules T f).size ≤ 700 * S ^ 3 := by
  set m := T.concepts.length
  set k := T.roles.length
  set N := nodeAr m
  dsimp only [satAxiomRules_def]
  apply Nat.le_trans (m := T.axioms.length * (700 * S ^ 2))
  · apply prog_size_flatMap_le
    intro ax hax
    have hlhs := hlhs_le ax hax
    cases ax with
    | conj lhs hd =>
      cases hd with
      | none =>
        simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, Nat.add_zero]
        apply Nat.le_trans
          (rule_size_le_of_bound _ (4 * S) (by simp [Atom.size]; omega) (by
            intro l hl
            simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
            rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;>
              (simp only [
                posLit_def, Atom.size, vBlock_def, List.length_map, List.length_range, nodeAr_def]
               omega)))
        have hbl : (posLit (pActive f T.concepts.length) (vBlock 0 (nodeAr T.concepts.length)) ::
            lhs.filterMap fun c => (T.cIdx c).map fun ic =>
              posLit (pConcept f T.concepts.length ic.val)
                (vBlock 0 (nodeAr T.concepts.length))).length ≤ S + 1 := by
          simp only [List.length_cons]
          have := filterMap_length_le lhs (fun c => (T.cIdx c).map fun ic =>
            posLit (pConcept f T.concepts.length ic.val) (vBlock 0 (nodeAr T.concepts.length)))
          omega
        dsimp only
        calc _ ≤ (1 + (S + 1)) * (4 * S) := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 700 * S ^ 2 := by nlinarith
      | some d =>
        dsimp only
        split
        · simp [DatalogProgram.size]
        · simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, Nat.add_zero]
          apply Nat.le_trans
            (rule_size_le_of_bound _ (4 * S) (by simp [
              Atom.size, vBlock_def, nodeAr_def]; omega) (by
              intro l hl
              simp only [List.mem_cons, List.mem_filterMap, Option.map_eq_some_iff] at hl
              rcases hl with rfl | ⟨_, _, _, _, rfl⟩ <;>
                (simp only [
                  posLit_def, Atom.size, vBlock_def, List.length_map, List.length_range, nodeAr_def]
                 omega)))
          have hbl : (posLit (pActive f T.concepts.length) (vBlock 0 (nodeAr T.concepts.length)) ::
              lhs.filterMap fun c => (T.cIdx c).map fun ic =>
                posLit (pConcept f T.concepts.length ic.val)
                  (vBlock 0 (nodeAr T.concepts.length))).length ≤ S + 1 := by
            simp only [List.length_cons]
            have := filterMap_length_le lhs (fun c => (T.cIdx c).map fun ic =>
              posLit (pConcept f T.concepts.length ic.val) (vBlock 0 (nodeAr T.concepts.length)))
            omega
          dsimp only
          calc _ ≤ (1 + (S + 1)) * (4 * S) := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 700 * S ^ 2 := by nlinarith
    | exR c r' d =>
      dsimp only
      split
      · simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, DatalogRule.size,
          Atom.size, posLit_def, List.length_append, anonVec_length, nodeAr_def, cList_def,
            encRSet_length,
          encCSet_length, vBlock_def, List.length_map, List.length_range]
        nlinarith
      · simp [DatalogProgram.size]
    | exL r' c d =>
      dsimp only
      split
      · simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, DatalogRule.size,
          Atom.size, posLit_def, List.length_append, List.length_set, anonVec_length, nodeAr_def,
            vBlock_def,
          List.length_map, List.length_range]
        nlinarith
      · simp [DatalogProgram.size]
    | func c r' d =>
      dsimp only
      split
      · rename_i _ _ _ ic jr id _ _ _
        rw [prog_size_append, prog_size_append, prog_size_append]
        have hS2 : S ≤ S ^ 2 := by nlinarith
        refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_)
          (show 400 * S + 80 * S ^ 2 + 80 * S ^ 2 + 80 * S ^ 2 ≤ 700 * S ^ 2 by nlinarith)
        · simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, DatalogRule.size,
            body_size_append]
          have hm1 := maxLits_size_le f
            ((vBlock (nodeAr T.concepts.length) T.roles.length).set jr.val (.const 1))
            ((vBlock (nodeAr T.concepts.length + T.roles.length + T.concepts.length)
              T.roles.length).set jr.val (.const 1))
            (vBlock (nodeAr T.concepts.length + 2 * T.roles.length + 2 * T.concepts.length)
              T.roles.length)
          have hm2 := maxLits_size_le f
            (vBlock (nodeAr T.concepts.length + T.roles.length) T.concepts.length)
            (vBlock (nodeAr T.concepts.length + 2 * T.roles.length + T.concepts.length)
              T.concepts.length)
            (vBlock (nodeAr T.concepts.length + 3 * T.roles.length + 2 * T.concepts.length)
              T.concepts.length)
          have hm3 := maxLits_size_le f
            ((vBlock (2 * nodeAr T.concepts.length) T.roles.length).set (T.invFin jr).val
              (.const 1))
            ((List.finRange T.roles.length).map fun j =>
              if T.invFin j = jr then Term.const 1
              else Term.var (2 * nodeAr T.concepts.length + T.roles.length + (T.invFin j).val))
            (vBlock (2 * nodeAr T.concepts.length + T.roles.length + T.roles.length +
              T.concepts.length) T.roles.length)
          simp only [Atom.size, posLit_def, List.length_append, List.length_set, anonVec_length,
            nodeAr_def, vBlock_def, List.length_map, List.length_range] at hm1 hm2 hm3 ⊢
          omega
        · refine (prog_size_le_of_bound _ (80 * S) (by
            intro r hr; simp only [List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr
            simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
              List.length_append, List.length_set, anonVec_length, nodeAr_def, vBlock_def,
                List.length_map,
              List.length_range]; omega)).trans ?_
          simp only [List.length_map, List.length_finRange]
          calc m * (80 * S) ≤ S * (80 * S) := Nat.mul_le_mul_right _ hmS
            _ = 80 * S ^ 2 := by ring
        · refine (prog_size_le_of_bound _ (80 * S) (by
            intro r hr; simp only [List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr
            simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
              List.length_append, List.length_set, anonVec_length, nodeAr_def, vBlock_def,
                List.length_map,
              List.length_range]; omega)).trans ?_
          simp only [List.length_map, List.length_finRange]
          calc k * (80 * S) ≤ S * (80 * S) := Nat.mul_le_mul_right _ hkS
            _ = 80 * S ^ 2 := by ring
        · refine (prog_size_le_of_bound _ (80 * S) (by
            intro r hr; simp only [List.mem_map] at hr; obtain ⟨_, _, rfl⟩ := hr
            simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
              List.length_append, List.length_set, anonVec_length, nodeAr_def, vBlock_def,
                List.length_map,
              List.length_range]; omega)).trans ?_
          simp only [List.length_map, List.length_finRange]
          calc m * (80 * S) ≤ S * (80 * S) := Nat.mul_le_mul_right _ hmS
            _ = 80 * S ^ 2 := by ring
      · simp [DatalogProgram.size]
    | nomR c a =>
      dsimp only
      split
      · simp [DatalogProgram.size]
      · simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, DatalogRule.size,
          Atom.size, posLit_def, List.length_append, indVec_length, nodeAr_def, vBlock_def,
            List.length_map,
          List.length_range]
        nlinarith
    | roleSub _ _ => simp [DatalogProgram.size]
    | nomL a c =>
      dsimp only
      split
      · simp [DatalogProgram.size]
      · simp only [DatalogProgram.size, List.foldr_cons, List.foldr_nil, DatalogRule.size,
          Atom.size, indVec_length, nodeAr_def]
        nlinarith
  · calc _ ≤ S * (700 * S ^ 2) := Nat.mul_le_mul_right _ hax_len
      _ = 700 * S ^ 3 := by ring

private theorem stratum1Rules_size_le (T : HornALCHOIQTBox) {f S : ℕ}
    (hS1 : 1 ≤ S) (hmS : T.concepts.length ≤ S) (hkS : T.roles.length ≤ S) :
    (stratum1Rules T f).size ≤ 1200 * S ^ 3 := by
  have hlen : (stratum1Rules T f).length ≤ 15 * S ^ 2 := by
    dsimp only [stratum1Rules_def]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange]
    have h1 : ∀ (a b c : Fin T.roles.length → DatalogRule)
        (g : Fin T.roles.length → Fin T.roles.length → List DatalogRule),
        (∀ jr r0, (g jr r0).length = 4) →
        ((List.finRange T.roles.length).flatMap fun jr =>
          [a jr, b jr, c jr] ++ (List.finRange T.roles.length).flatMap (g jr)).length
        ≤ 7 * S ^ 2 := by
      intro a b c g hg
      have h := flatMap_length_le (List.finRange T.roles.length)
        (fun jr => [a jr, b jr, c jr] ++ (List.finRange T.roles.length).flatMap (g jr))
        (3 + 4 * T.roles.length) (by
          intro jr _
          simp only [List.length_append, List.length_cons, List.length_nil]
          have h2 := flatMap_length_le (List.finRange T.roles.length) (g jr) 4
            (by intro r0 _; rw [hg])
          simp only [List.length_finRange] at h2; omega)
      simp only [List.length_finRange] at h
      calc _ ≤ T.roles.length * (3 + 4 * T.roles.length) := h
        _ ≤ S * (3 + 4 * S) := Nat.mul_le_mul hkS (by omega)
        _ ≤ 7 * S ^ 2 := by nlinarith
    have h2 : ∀ (hd : Fin T.concepts.length → DatalogRule)
        (tl : Fin T.concepts.length → Fin T.roles.length → DatalogRule),
        ((List.finRange T.concepts.length).flatMap fun ic =>
          hd ic :: (List.finRange T.roles.length).map (tl ic)).length ≤ 2 * S ^ 2 := by
      intro hd tl
      have h := flatMap_length_le (List.finRange T.concepts.length)
        (fun ic => hd ic :: (List.finRange T.roles.length).map (tl ic))
        (1 + T.roles.length) (by intro _ _; simp; omega)
      simp only [List.length_finRange] at h
      calc _ ≤ T.concepts.length * (1 + T.roles.length) := h
        _ ≤ S * (1 + S) := Nat.mul_le_mul hmS (by omega)
        _ ≤ 2 * S ^ 2 := by nlinarith
    have h3 : ∀ (a b : Fin T.roles.length → DatalogRule),
        ((List.finRange T.roles.length).flatMap fun jr => [a jr, b jr]).length ≤ 2 * S := by
      intro a b
      have h := flatMap_length_le (List.finRange T.roles.length)
        (fun jr => [a jr, b jr]) 2 (by intro _ _; simp)
      simp only [List.length_finRange] at h; omega
    have hS2 : S ≤ S ^ 2 := by nlinarith
    refine Nat.le_trans ?_
      (show 7 * S ^ 2 + 1 + T.roles.length + 2 * S ^ 2 + 2 * S + 2 ≤ 15 * S ^ 2 by nlinarith)
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_
      (le_refl 1)) (le_refl _)) ?_) ?_) (le_refl 2)
    · exact h1 _ _ _ _ (fun _ _ => rfl)
    · exact h2 _ _
    · exact h3 _ _
  have hrule : ∀ r ∈ stratum1Rules T f, r.size ≤ 80 * S := by
    intro r hr
    simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hr
    rcases hr with (((((⟨_, _, (rfl | rfl | rfl) | ⟨_, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
      ⟨_, _, rfl⟩) | ⟨_, _, rfl | ⟨_, _, rfl⟩⟩) | ⟨_, _, rfl | rfl⟩) | (rfl | rfl))
    all_goals
      simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
        negLit_def,
        List.length_append, List.length_cons, List.length_nil, List.length_set, coNamedVec_length,
        coAnonVec_length, anonVec_length, nodeAr_def, coAr_def, vBlock_def, List.length_map,
          List.length_range]
      omega
  calc (stratum1Rules T f).size
      ≤ (stratum1Rules T f).length * (80 * S) := prog_size_le_of_bound _ _ hrule
    _ ≤ (15 * S ^ 2) * (80 * S) := Nat.mul_le_mul_right _ hlen
    _ = 1200 * S ^ 3 := by ring

private theorem cqFiltRules_size_le (T : HornALCHOIQTBox) {f qIdx S : ℕ} (cq : CQ)
    (hS1 : 1 ≤ S) (hmS : T.concepts.length ≤ S) (hkS : T.roles.length ≤ S)
    (hcqS : cq.atoms.length + cq.terms.length ≤ S) :
    (cqFiltRules T f qIdx cq).size ≤ 1200 * S ^ 6 := by
  set m := T.concepts.length
  set k := T.roles.length
  set E := coAr m k
  set L := cq.terms.length
  have hLS : L ≤ S := by omega
  have hES : E ≤ 6 * S := by dsimp only [E, coAr_def]; omega
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have hS4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have hlen_cq : (cqFiltRules T f qIdx cq).length ≤ 15 * S ^ 4 := by
    dsimp only [cqFiltRules_def]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange]
    have hflat2 : ∀ (g : CQAtom → DatalogProgram),
        (∀ a, (g a).length ≤ 2) → (cq.atoms.flatMap g).length ≤ 2 * S := by
      intro g hg
      have h := flatMap_length_le cq.atoms g 2 (fun a _ => hg a)
      omega
    have hf2 : ∀ (g : Fin L → Fin L → DatalogRule),
        ((List.finRange L).flatMap fun i => (List.finRange L).map fun j => g i j).length
        ≤ S ^ 2 := by
      intro g
      have h := flatMap_length_le (List.finRange L)
        (fun i => (List.finRange L).map fun j => g i j) L (by intro _ _; simp)
      simp only [List.length_finRange] at h; nlinarith
    have hf3 : ∀ (g : Fin L → Fin L → Fin L → DatalogRule),
        ((List.finRange L).flatMap fun i => (List.finRange L).flatMap fun j =>
          (List.finRange L).map fun l => g i j l).length ≤ S ^ 3 := by
      intro g
      have h := flatMap_length_le (List.finRange L)
        (fun i => (List.finRange L).flatMap fun j => (List.finRange L).map fun l => g i j l)
        (S ^ 2) (by intro i _; exact hf2 (g i))
      simp only [List.length_finRange] at h; nlinarith
    have hf4 : ∀ (g : Fin L → Fin L → Fin L → Fin L → DatalogRule),
        ((List.finRange L).flatMap fun i => (List.finRange L).flatMap fun j =>
          (List.finRange L).flatMap fun l => (List.finRange L).map fun n => g i j l n).length
        ≤ S ^ 4 := by
      intro g
      have h := flatMap_length_le (List.finRange L)
        (fun i => (List.finRange L).flatMap fun j =>
          (List.finRange L).flatMap fun l => (List.finRange L).map fun n => g i j l n)
        (S ^ 3) (by intro i _; exact hf3 (g i))
      simp only [List.length_finRange] at h; nlinarith
    refine Nat.le_trans ?_ (show 1 + 2 * S + L + S ^ 2 + S ^ 3 + S ^ 3 + S ^ 4 +
      S ^ 2 + S ^ 3 + S ^ 3 + S ^ 3 + L + S ^ 2 + S ^ 4 ≤ 15 * S ^ 4 by nlinarith)
    refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl 1) ?_) (le_refl L)) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) (le_refl L)) ?_) ?_
    · exact hflat2 _ (fun a => by
        cases a with
        | role r t₁ t₂ => dsimp only; split <;> simp
        | _ => simp)
    · exact hf2 _
    · exact hf3 _
    · exact hf3 _
    · exact hf4 _
    · exact hf2 _
    · exact hf3 _
    · exact hf3 _
    · exact hf3 _
    · exact hf2 _
    · exact hf4 _
  have hrule_cq : ∀ r ∈ cqFiltRules T f qIdx cq, r.size ≤ 80 * S ^ 2 := by
    intro r hr
    simp only [cqFiltRules_def, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.not_mem_nil, or_false] at hr
    rcases hr with ((((((((((((rfl | ⟨a, _, ha⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩
    · unfold DatalogRule.size
      have hhead : (⟨pMatch f m k qIdx L, cqMatchTuple cq m k (L * E)⟩ : Atom).size
          ≤ 7 * S ^ 2 := by
        simp only [Atom.size, cqMatchTuple_length]; nlinarith
      refine (Nat.add_le_add hhead (body_size_le_of_bound _ (13 * S) ?_)).trans ?_
      · intro l hl
        simp only [List.mem_append, List.mem_map, List.mem_filterMap] at hl
        rcases hl with ⟨idx, _, rfl⟩ | ⟨a, _, ha⟩
        · simp only [posLit_def, Atom.size, cqMatchSlot_length, coAr_def]; omega
        · cases a with
          | top _ => cases ha
          | bot _ =>
            simp only [Option.some.injEq] at ha; subst ha
            simp only [posLit_def, Atom.size, List.length_nil]; omega
          | concept c t =>
            cases h1 : cq.terms.finIdxOf? t <;> cases h2 : T.cIdx c <;>
              simp only [h1, h2, Option.some.injEq, reduceCtorEq] at ha
            subst ha; simp only [posLit_def, Atom.size, cqMatchSlot_length, coAr_def]; omega
          | role r' t₁ t₂ =>
            cases h1 : cq.terms.finIdxOf? t₁ <;> cases h2 : cq.terms.finIdxOf? t₂ <;>
            cases h3 : T.rIdx r' <;>
              simp only [h1, h2, h3, Option.some.injEq, reduceCtorEq] at ha
            subst ha
            simp only [posLit_def, Atom.size, List.length_append, cqMatchSlot_length, coAr_def]
            omega
      · have hblen : (((List.finRange L).map
            (fun i => posLit (pCOActive f m k) (cqMatchSlot cq m k (L * E) i))) ++
            cq.atoms.filterMap (fun a => match a with
              | .top _ => none
              | .bot _ => some (posLit (pBot f) [])
              | .concept c t => match cq.terms.finIdxOf? t, T.cIdx c with
                | some idx, some ic =>
                  some (posLit (pConceptCO f m k ic.val) (cqMatchSlot cq m k (L * E) idx))
                | _, _ => none
              | .role r t₁ t₂ => match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
                | some i₁, some i₂, some jr =>
                  some (posLit (pRoleCO f m k jr.val)
                    (cqMatchSlot cq m k (L * E) i₁ ++ cqMatchSlot cq m k (L * E) i₂))
                | _, _, _ => none)).length ≤ S := by
          simp only [List.length_append, List.length_map, List.length_finRange]
          have := filterMap_length_le cq.atoms (fun a => match a with
            | .top _ => none
            | .bot _ => some (posLit (pBot f) [])
            | .concept c t => match cq.terms.finIdxOf? t, T.cIdx c with
              | some idx, some ic =>
                some (posLit (pConceptCO f m k ic.val) (cqMatchSlot cq m k (L * E) idx))
              | _, _ => none
            | .role r t₁ t₂ => match cq.terms.finIdxOf? t₁, cq.terms.finIdxOf? t₂, T.rIdx r with
              | some i₁, some i₂, some jr =>
                some (posLit (pRoleCO f m k jr.val)
                  (cqMatchSlot cq m k (L * E) i₁ ++ cqMatchSlot cq m k (L * E) i₂))
              | _, _, _ => none)
          omega
        calc _ ≤ 7 * S ^ 2 + S * (13 * S) :=
              Nat.add_le_add_left (Nat.mul_le_mul_right _ hblen) _
          _ ≤ 80 * S ^ 2 := by nlinarith
    · cases a with
      | top _ | bot _ | concept _ _ => cases ha
      | role r' t₁ t₂ =>
        cases h1 : cq.terms.finIdxOf? t₁ <;> cases h2 : cq.terms.finIdxOf? t₂ <;>
        cases h3 : T.rIdx r' <;>
          simp only [h1, h2, h3, List.not_mem_nil, List.mem_cons, or_false] at ha
        rcases ha with rfl | rfl <;>
        · simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
            negLit_def, List.length_append, matchAllVars_def, matchSlot_def, vBlock_def,
              List.length_map,
            List.length_range, coAr_def]
          nlinarith
    all_goals
      simp only [DatalogRule.size, List.foldr_cons, List.foldr_nil, Atom.size, posLit_def,
        negLit_def,
        List.length_append, matchAllVars_def, matchSlot_def, vBlock_def, List.length_map,
        List.length_range, coAr_def]
      nlinarith
  calc (cqFiltRules T f qIdx cq).size
      ≤ (cqFiltRules T f qIdx cq).length * (80 * S ^ 2) :=
        prog_size_le_of_bound _ _ hrule_cq
    _ ≤ (15 * S ^ 4) * (80 * S ^ 2) := Nat.mul_le_mul_right _ hlen_cq
    _ = 1200 * S ^ 6 := by ring

private theorem ansRules_size_le (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ) {f S : ℕ}
    (hS1 : 1 ≤ S) (hmS : T.concepts.length ≤ S) (hkS : T.roles.length ≤ S)
    (hfvS : freeVars.length ≤ S) (huq_len : uq.length ≤ S)
    (hcq_bound : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ S) :
    (ansRules T uq freeVars f).size ≤ 100 * S ^ 3 := by
  have hlen : (ansRules T uq freeVars f).length ≤ 2 * S := by
    simp only [ansRules_def, List.length_cons, List.length_map, List.length_finRange]; omega
  have hrule : ∀ r ∈ ansRules T uq freeVars f, r.size ≤ 30 * S ^ 2 := by
    intro r hr
    simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨qIdx, _, rfl⟩
    · unfold DatalogRule.size
      have hb := body_size_le_of_bound
        (freeVars.map fun v => posLit (pNamed f T.concepts.length)
          (indVec (.var v) T.concepts.length)) (4 * S) (by
            intro l hl; simp only [List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl
            simp only [posLit_def, Atom.size, indVec_length, nodeAr_def]; omega)
      simp only [List.foldr_cons, Atom.size, posLit_def, List.length_map, List.length_nil] at hb ⊢
      nlinarith
    · set cq := uq.get qIdx
      have hcqS : cq.atoms.length + cq.terms.length ≤ S := hcq_bound cq (List.get_mem uq qIdx)
      unfold DatalogRule.size
      dsimp only
      rw [body_size_append]
      have hb := body_size_le_of_bound
        (freeVars.map fun v => posLit (pNamed f T.concepts.length)
          (indVec (.var (cq.terms.length * coAr T.concepts.length T.roles.length + v))
            T.concepts.length))
        (4 * S) (by
          intro l hl; simp only [List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl
          simp only [posLit_def, Atom.size, indVec_length, nodeAr_def]; omega)
      simp only [List.foldr_cons, List.foldr_nil, Atom.size, posLit_def, negLit_def,
        List.length_map,
        cqMatchTuple_length, coAr_def] at hb ⊢
      nlinarith
  calc (ansRules T uq freeVars f).size
      ≤ (ansRules T uq freeVars f).length * (30 * S ^ 2) := prog_size_le_of_bound _ _ hrule
    _ ≤ (2 * S) * (30 * S ^ 2) := Nat.mul_le_mul_right _ hlen
    _ = 60 * S ^ 3 := by ring
    _ ≤ 100 * S ^ 3 := Nat.mul_le_mul_right _ (by decide)

/-! ### Explicit Polynomial Upper Bound -/

/-- Explicit polynomial upper bound on the syntactic size of `hornALCHOIQProg`:
`≤ 5000 * S ^ 7` where `S = T.size + uq.size + freeVars.length + sigListSize sigList`. -/
theorem hornALCHOIQProg_size_poly (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    let S := T.size + uq.size + freeVars.length + sigListSize sigList
    (hornALCHOIQProg T uq freeVars sigList).size ≤ 5000 * S ^ 7 := by
  intro S
  set f := rewFreshId T sigList
  have hmS : T.concepts.length ≤ S := by unfold S HornALCHOIQTBox.size; omega
  have hkS : T.roles.length ≤ S := by unfold S HornALCHOIQTBox.size; omega
  have hfvS : freeVars.length ≤ S := by unfold S; omega
  have hS1 : 1 ≤ S := by unfold S HornALCHOIQTBox.size; omega
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS3 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have hS4 : S ^ 3 ≤ S ^ 4 := by nlinarith
  have hS5 : S ^ 4 ≤ S ^ 5 := by nlinarith
  have hS6 : S ^ 5 ≤ S ^ 6 := by nlinarith
  have hS7 : S ^ 6 ≤ S ^ 7 := by nlinarith
  have hsig_len : sigList.length ≤ S := by
    have h1 : sigList.length ≤ sigList.foldr (fun p acc => p.arity + 1 + acc) 0 := by
      generalize sigList = ps
      induction ps with
      | nil => simp
      | cons hd tl ih => simp only [List.length_cons, List.foldr_cons]; omega
    unfold S sigListSize; omega
  have hsig_ar : ∀ p ∈ sigList, p.arity ≤ S := by
    intro p hp
    have h1 : ∀ ps : List PredSym, p ∈ ps →
        p.arity ≤ ps.foldr (fun q acc => q.arity + 1 + acc) 0 := by
      intro ps hps
      induction ps with
      | nil => cases hps
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hps with rfl | htl
        · omega
        · have := ih htl; omega
    have := h1 sigList hp; unfold S sigListSize; omega
  have hax_len : T.axioms.length ≤ S := by
    have hT : ∀ T' : HornALCHOIQTBox, T'.axioms.length ≤ T'.size := by
      rintro ⟨cs, rs, is, axs⟩
      unfold HornALCHOIQTBox.size
      induction axs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.length_cons, List.foldr_cons] at ih ⊢
        cases hd <;> dsimp only <;> omega
    have := hT T; unfold S; omega
  have hlhs_le : ∀ ax ∈ T.axioms,
      match ax with | .conj lhs _ => lhs.length ≤ S | _ => True := by
    intro ax hax
    have hT : ∀ (T' : HornALCHOIQTBox), ax ∈ T'.axioms →
        (match ax with | .conj lhs _ => lhs.length | _ => 0) ≤ T'.size := by
      rintro ⟨cs, rs, is, axs⟩ ha
      unfold HornALCHOIQTBox.size
      induction axs with
      | nil => cases ha
      | cons hd tl ih =>
        simp only [List.foldr_cons] at ih ⊢
        rcases List.mem_cons.mp ha with rfl | htl
        · cases ax <;> dsimp only <;> omega
        · have := ih htl; cases hd <;> dsimp only <;> omega
    have h2 := hT T hax
    cases ax <;> try trivial
    dsimp only at h2; unfold S; omega
  have huq_len : uq.length ≤ S := by
    have h1 : uq.length ≤ uq.foldr (fun cq acc =>
        cq.atoms.length + cq.terms.length + cq.exVars.length + 1 + acc) 0 := by
      generalize uq = qs
      induction qs with
      | nil => simp
      | cons hd tl ih => simp only [List.length_cons, List.foldr_cons]; omega
    unfold S UCQ.size; omega
  have hcq_bound : ∀ cq ∈ uq, cq.atoms.length + cq.terms.length ≤ S := by
    intro cq hcq
    have h1 : ∀ qs : UCQ, cq ∈ qs → cq.atoms.length + cq.terms.length ≤
        qs.foldr (fun q acc => q.atoms.length + q.terms.length + q.exVars.length + 1 + acc) 0 := by
      intro qs hq
      induction qs with
      | nil => cases hq
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hq with rfl | htl
        · omega
        · have := ih htl; omega
    have := h1 uq hcq; unfold S UCQ.size; omega
  have hnom_card : T.nominals.card ≤ S := by
    have hsub : T.nominals.card ≤ T.axioms.length := by
      dsimp only [HornALCHOIQTBox.nominals_def]
      generalize T.axioms = axs
      induction axs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldr_cons, List.length_cons]
        cases hd <;> try exact ih.trans (Nat.le_succ _)
        all_goals exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ih 1)
    omega
  have hqconst_card : uq.consts.card ≤ 2 * S := by
    have hcq_c : ∀ cq : CQ, cq.consts.card ≤ 2 * cq.atoms.length := by
      rintro ⟨evs, as⟩
      dsimp only [CQ.consts_def]
      induction as with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldr_cons, List.length_cons] at ih ⊢
        have htc : ∀ t : Term, t.consts.card ≤ 1 := fun t => by cases t <;> simp [Term.consts_eq1,
          Term.consts_eq2]
        cases hd with
        | top t | bot t | concept _ t =>
          dsimp only
          have h1 := htc t
          exact (Finset.card_union_le t.consts _).trans (by omega)
        | role _ t₁ t₂ =>
          dsimp only
          have h1 := htc t₁; have h2 := htc t₂
          have h3 := Finset.card_union_le t₁.consts t₂.consts
          exact (Finset.card_union_le (t₁.consts ∪ t₂.consts) _).trans (by omega)
    have hucq_c : uq.consts.card ≤ 2 * uq.foldr (fun cq acc =>
        cq.atoms.length + cq.terms.length + cq.exVars.length + 1 + acc) 0 := by
      dsimp only [UCQ.consts_def]
      generalize uq = qs
      induction qs with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.foldr_cons]
        have h1 := hcq_c hd
        have h2 := Finset.card_union_le hd.consts (tl.foldr (fun q acc => q.consts ∪ acc) ∅)
        omega
    unfold S UCQ.size; omega
  have h1 := primHelperRules_size_le (f := f) hS1 hmS hkS
  have h2 := indSeedRules_size_le T uq sigList (f := f) hS1 hmS hsig_len hsig_ar
    hnom_card hqconst_card
  have h3 := satCoreRules_size_le T (f := f) hS1 hmS hkS
  have h4 := satAxiomRules_size_le T (f := f) hS1 hmS hkS hax_len hlhs_le
  have h5 := stratum1Rules_size_le T (f := f) hS1 hmS hkS
  have h6 : DatalogProgram.size ((List.finRange uq.length).flatMap fun qIdx =>
      cqFiltRules T f qIdx.val (uq.get qIdx)) ≤ 1200 * S ^ 7 := by
    have hsub := prog_size_flatMap_le (List.finRange uq.length)
      (fun qIdx => cqFiltRules T f qIdx.val (uq.get qIdx)) (1200 * S ^ 6) (fun qIdx _ =>
        cqFiltRules_size_le T (uq.get qIdx) hS1 hmS hkS (hcq_bound _ (List.get_mem uq qIdx)))
    calc _ ≤ _ := hsub
      _ ≤ S * (1200 * S ^ 6) := Nat.mul_le_mul_right _ (by simp [huq_len])
      _ = 1200 * S ^ 7 := by ring
  have h7 := ansRules_size_le T uq freeVars (f := f) hS1 hmS hkS hfvS huq_len hcq_bound
  dsimp only [hornALCHOIQProg_def]
  repeat rw [prog_size_append]
  nlinarith

end Papers.arxiv_2203_09361
