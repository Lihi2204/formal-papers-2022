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


public import Papers.arxiv_2203_09361.HornALCHOIQRewritingBitPrune
import Papers.arxiv_2203_09361.HornALCHOIQRewritingDefAPI

/-!
# Constant Containment for `hornALCHOIQProg` and `extraSeedRules`

Proves `hornALCHOIQProg_consts_subset`, showing every constant appearing in
`hornALCHOIQProg T uq freeVars sigList ++ extraSeedRules T (rewFreshId T sigList)` belongs to
`{0, 1, 2} ∪ T.nominals ∪ uq.consts`.
-/

public section

namespace Papers.arxiv_2203_09361

private def TermConstsOk (S : Finset ℕ) : Term → Prop
  | .var _ => True
  | .const c => c ∈ S

private def ListConstsOk (S : Finset ℕ) (ts : List Term) : Prop :=
  ∀ c, Term.const c ∈ ts → c ∈ S

private def BodyConstsOk (S : Finset ℕ) (bs : List Literal) : Prop :=
  ∀ l ∈ bs, ListConstsOk S l.atom.args

private theorem termConstsOk_var {S : Finset ℕ} (v : ℕ) : TermConstsOk S (.var v) := trivial

private theorem termConstsOk_const {S : Finset ℕ} {c : ℕ} (hc : c ∈ S) :
    TermConstsOk S (.const c) := hc

private theorem listConstsOk_nil (S : Finset ℕ) : ListConstsOk S [] := by
  intro c hc; cases hc

private theorem listConstsOk_cons {S : Finset ℕ} {t : Term} {ts : List Term}
    (ht : TermConstsOk S t) (hts : ListConstsOk S ts) : ListConstsOk S (t :: ts) := by
  intro c hc
  rcases List.mem_cons.mp hc with h1 | h2
  · cases t with
    | var _ => cases h1
    | const d => cases h1; exact ht
  · exact hts c h2

private theorem listConstsOk_append {S : Finset ℕ} {a b : List Term}
    (ha : ListConstsOk S a) (hb : ListConstsOk S b) : ListConstsOk S (a ++ b) := by
  intro c hc
  rcases List.mem_append.mp hc with h | h
  · exact ha c h
  · exact hb c h

private theorem listConstsOk_vBlock (S : Finset ℕ) (base len : ℕ) :
    ListConstsOk S (vBlock base len) := by
  intro c hc
  simp only [vBlock_def, List.mem_map, List.mem_range] at hc
  obtain ⟨_, _, hne⟩ := hc; cases hne

private theorem listConstsOk_indVec {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S) {t : Term} {m : ℕ}
    (ht : TermConstsOk S t) : ListConstsOk S (indVec t m) := by
  intro c hc
  simp only [indVec_def, List.cons_append, List.nil_append, List.mem_cons] at hc
  rcases hc with hc1 | hc2 | hc3
  · cases hc1; exact h1
  · subst hc2; exact ht
  · rw [List.mem_replicate] at hc3; cases hc3.2; exact h0

private theorem listConstsOk_anonVec {S : Finset ℕ} (h0 : 0 ∈ S) {xs : List Term}
    (hxs : ListConstsOk S xs) : ListConstsOk S (anonVec xs) := by
  intro c hc
  simp only [anonVec_def, List.cons_append, List.nil_append, List.mem_cons] at hc
  rcases hc with hc1 | hc2 | hc3
  · cases hc1; exact h0
  · cases hc2; exact h0
  · exact hxs c hc3

private theorem listConstsOk_coNamedVec {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S) {u : List Term}
    {k : ℕ} (hu : ListConstsOk S u) : ListConstsOk S (coNamedVec u k) := by
  intro c hc
  simp only [coNamedVec_def, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.mem_append, List.mem_replicate] at hc
  rcases hc with hc1 | hcu | ⟨_, h0'⟩ | hc1
  · cases hc1; exact h1
  · exact hu c hcu
  · cases h0'; exact h0
  · rcases hc1 with h0' | hn
    · cases h0'; exact h0
    · cases hn

private theorem listConstsOk_coAnonVec {S : Finset ℕ} (h0 : 0 ∈ S) {x r : List Term} {ct : Term}
    (hx : ListConstsOk S x) (hr : ListConstsOk S r) (hct : TermConstsOk S ct) :
    ListConstsOk S (coAnonVec x r ct) := by
  intro c hc
  simp only [coAnonVec_def, List.cons_append, List.nil_append, List.append_assoc,
    List.mem_cons, List.mem_append] at hc
  rcases hc with hc1 | hc2 | hc3 | hcx | hcr | hcct
  · cases hc1; exact h0
  · cases hc2; exact h0
  · cases hc3; exact h0
  · exact hx c hcx
  · exact hr c hcr
  · rcases hcct with rfl | hn
    · exact hct
    · cases hn

private theorem listConstsOk_set {S : Finset ℕ} {ts : List Term} (hts : ListConstsOk S ts)
    (idx : ℕ) {d : ℕ} (hd : d ∈ S) : ListConstsOk S (ts.set idx (.const d)) := by
  intro c hc
  induction ts generalizing idx with
  | nil => simp at hc
  | cons a tl ih =>
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at hc
      rcases hc with h1 | h2
      · cases h1; exact hd
      · exact hts c (List.mem_cons_of_mem _ h2)
    | succ n =>
      simp only [List.set_cons_succ, List.mem_cons] at hc
      rcases hc with h1 | h2
      · exact hts c (h1 ▸ List.mem_cons_self)
      · exact ih (fun c' hc' => hts c' (List.mem_cons_of_mem _ hc')) n h2

private theorem listConstsOk_map {S : Finset ℕ} {α : Type*} {xs : List α} {f : α → Term}
    (h : ∀ x ∈ xs, TermConstsOk S (f x)) : ListConstsOk S (xs.map f) := by
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨x, hx, hfx⟩ := hc
  have hok := h x hx
  rw [hfx] at hok; exact hok

private theorem listConstsOk_cList_encCSet {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {m : ℕ} (X : Finset (Fin m)) : ListConstsOk S (cList (encCSet X)) := by
  intro c hc
  simp only [cList_def, encCSet_def, List.mem_map, encBool_def] at hc
  obtain ⟨_, ⟨_, _, rfl⟩, hcc⟩ := hc
  split_ifs at hcc <;> cases hcc <;> [exact h1; exact h0]

private theorem listConstsOk_invRoleVars (S : Finset ℕ) (T : HornALCHOIQTBox) (base : ℕ) :
    ListConstsOk S (invRoleVars T base) := by
  intro c hc
  simp only [invRoleVars_def, List.mem_map] at hc
  obtain ⟨_, _, hne⟩ := hc; cases hne

private theorem const_mem_cq_consts_of_term_mem {cq : CQ} {c : ℕ} (ht : Term.const c ∈ cq.terms) :
    c ∈ cq.consts := by
  dsimp only [CQ.terms_def] at ht
  rw [List.mem_dedup, List.mem_flatMap] at ht
  obtain ⟨a, ha, hmem⟩ := ht
  rw [CQ.consts_def]
  generalize cq.atoms = axs at ha
  induction axs with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp ha with rfl | htl
    · cases a with
      | top t | bot t | concept _ t =>
        simp only [List.mem_singleton] at hmem; subst hmem
        exact Finset.mem_union_left _ (Finset.mem_singleton_self c)
      | role _ t₁ t₂ =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self c))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self c))
    · cases hd <;> exact Finset.mem_union_right _ (ih htl)

private theorem const_mem_ucq_consts {uq : UCQ} {cq : CQ} (hcq : cq ∈ uq) {c : ℕ}
    (hc : c ∈ cq.consts) : c ∈ uq.consts := by
  rw [UCQ.consts_def]
  generalize uq = qs at hcq
  induction qs with
  | nil => cases hcq
  | cons q tl ih =>
    simp only [List.foldr_cons, Finset.mem_union]
    rcases List.mem_cons.mp hcq with rfl | htl
    · exact Or.inl hc
    · exact Or.inr (ih htl)

private theorem listConstsOk_cList_encRSet {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {k : ℕ} (R : Finset (Fin k)) : ListConstsOk S (cList (encRSet R)) :=
  listConstsOk_cList_encCSet h0 h1 R

private theorem listConstsOk_nil_eq (S : Finset ℕ) : ListConstsOk S [] = True :=
  eq_true (listConstsOk_nil S)

private theorem listConstsOk_cons_iff {S : Finset ℕ} {t : Term} {ts : List Term} :
    ListConstsOk S (t :: ts) ↔ TermConstsOk S t ∧ ListConstsOk S ts := by
  constructor
  · intro h
    refine ⟨?_, fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
    cases t with
    | var _ => exact trivial
    | const d => exact h d List.mem_cons_self
  · rintro ⟨ht, hts⟩; exact listConstsOk_cons ht hts

private theorem listConstsOk_append_iff {S : Finset ℕ} {a b : List Term} :
    ListConstsOk S (a ++ b) ↔ ListConstsOk S a ∧ ListConstsOk S b :=
  ⟨fun h => ⟨fun c hc => h c (List.mem_append_left _ hc),
    fun c hc => h c (List.mem_append_right _ hc)⟩,
   fun ⟨ha, hb⟩ => listConstsOk_append ha hb⟩

private theorem listConstsOk_vBlock_eq (S : Finset ℕ) (base len : ℕ) :
    ListConstsOk S (vBlock base len) = True :=
  eq_true (listConstsOk_vBlock S base len)

private theorem listConstsOk_set_one_iff {S : Finset ℕ} (h1 : 1 ∈ S)
    (ts : List Term) (idx : ℕ) :
    ListConstsOk S ts → ListConstsOk S (ts.set idx (.const 1)) = True :=
  fun h => eq_true (listConstsOk_set h idx h1)

private theorem listConstsOk_indVec_iff {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (t : Term) (m : ℕ) : ListConstsOk S (indVec t m) ↔ TermConstsOk S t := by
  cases t with
  | var _ => exact iff_of_true (listConstsOk_indVec h0 h1 trivial) trivial
  | const d => exact ⟨fun h => h d (by simp [indVec_def]), fun hd => listConstsOk_indVec h0 h1 hd⟩

private theorem listConstsOk_anonVec_iff {S : Finset ℕ} (h0 : 0 ∈ S) (xs : List Term) :
    ListConstsOk S (anonVec xs) ↔ ListConstsOk S xs :=
  ⟨fun h c hc => h c (by simp [anonVec_def, hc]), fun hxs => listConstsOk_anonVec h0 hxs⟩

private theorem listConstsOk_coNamedVec_iff {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    (u : List Term) (k : ℕ) : ListConstsOk S (coNamedVec u k) ↔ ListConstsOk S u :=
  ⟨fun h c hc => h c (by simp [coNamedVec_def, hc]), fun hu => listConstsOk_coNamedVec h0 h1 hu⟩

private theorem listConstsOk_coAnonVec_iff {S : Finset ℕ} (h0 : 0 ∈ S)
    (x r : List Term) (ct : Term) :
    ListConstsOk S (coAnonVec x r ct) ↔
      ListConstsOk S x ∧ ListConstsOk S r ∧ TermConstsOk S ct := by
  constructor
  · intro h
    refine ⟨fun c hc => h c (by simp [coAnonVec_def, hc]),
      fun c hc => h c (by simp [coAnonVec_def, hc]), ?_⟩
    cases ct with
    | var _ => exact trivial
    | const d => exact h d (by simp [coAnonVec_def])
  · rintro ⟨hx, hr, hct⟩; exact listConstsOk_coAnonVec h0 hx hr hct

private theorem listConstsOk_cList_encCSet_eq {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {m : ℕ} (X : Finset (Fin m)) : ListConstsOk S (cList (encCSet X)) = True :=
  eq_true (listConstsOk_cList_encCSet h0 h1 X)

private theorem listConstsOk_cList_encRSet_eq {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {k : ℕ} (R : Finset (Fin k)) : ListConstsOk S (cList (encRSet R)) = True :=
  eq_true (listConstsOk_cList_encRSet h0 h1 R)

private theorem listConstsOk_invRoleVars_eq (S : Finset ℕ) (T : HornALCHOIQTBox) (base : ℕ) :
    ListConstsOk S (invRoleVars T base) = True :=
  eq_true (listConstsOk_invRoleVars S T base)

private theorem termConstsOk_var_eq (S : Finset ℕ) (v : ℕ) :
    TermConstsOk S (.var v) = True := rfl

private theorem termConstsOk_const_eq (S : Finset ℕ) (c : ℕ) :
    TermConstsOk S (.const c) = (c ∈ S) := rfl

private theorem listConstsOk_matchAllVars (S : Finset ℕ) (E L : ℕ) :
    ListConstsOk S (matchAllVars E L) :=
  listConstsOk_vBlock S 0 (L * E)

private theorem listConstsOk_matchSlot (S : Finset ℕ) (E i : ℕ) :
    ListConstsOk S (matchSlot E i) :=
  listConstsOk_vBlock S (i * E) E

private theorem listConstsOk_matchAllVars_eq (S : Finset ℕ) (E L : ℕ) :
    ListConstsOk S (matchAllVars E L) = True :=
  eq_true (listConstsOk_matchAllVars S E L)

private theorem listConstsOk_matchSlot_eq (S : Finset ℕ) (E i : ℕ) :
    ListConstsOk S (matchSlot E i) = True :=
  eq_true (listConstsOk_matchSlot S E i)

private theorem listConstsOk_cqMatchSlot {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {cq : CQ} (hcq : ∀ c, Term.const c ∈ cq.terms → c ∈ S) (m k freeBase : ℕ)
    (i : Fin cq.terms.length) :
    ListConstsOk S (cqMatchSlot cq m k freeBase i) := by
  dsimp only [cqMatchSlot_def]
  cases hgi : cq.terms.get i with
  | const d =>
    apply listConstsOk_coNamedVec h0 h1
    apply listConstsOk_indVec h0 h1
    exact hcq d (hgi ▸ List.get_mem cq.terms i)
  | var v =>
    dsimp only
    by_cases hnex : v ∉ cq.exVars
    · simp only [hnex, not_false_eq_true, ↓reduceIte]
      apply listConstsOk_coNamedVec h0 h1
      apply listConstsOk_indVec h0 h1
      exact termConstsOk_var _
    · simp only [hnex, ↓reduceIte]
      exact listConstsOk_vBlock S _ _

private theorem listConstsOk_cqMatchTuple {S : Finset ℕ} (h0 : 0 ∈ S) (h1 : 1 ∈ S)
    {cq : CQ} (hcq : ∀ c, Term.const c ∈ cq.terms → c ∈ S) (m k freeBase : ℕ) :
    ListConstsOk S (cqMatchTuple cq m k freeBase) := by
  intro c hc
  simp only [cqMatchTuple_def, List.mem_flatMap] at hc
  obtain ⟨i, _, hi⟩ := hc
  exact listConstsOk_cqMatchSlot h0 h1 hcq m k freeBase i c hi

private theorem bodyConstsOk_nil (S : Finset ℕ) : BodyConstsOk S [] := by
  intro l hl; cases hl

private theorem bodyConstsOk_nil_eq (S : Finset ℕ) : BodyConstsOk S [] = True :=
  eq_true (bodyConstsOk_nil S)

private theorem bodyConstsOk_cons {S : Finset ℕ} {l : Literal} {bs : List Literal}
    (hl : ListConstsOk S l.atom.args) (hbs : BodyConstsOk S bs) :
    BodyConstsOk S (l :: bs) := by
  intro l' hl'
  rcases List.mem_cons.mp hl' with rfl | htl
  · exact hl
  · exact hbs l' htl

private theorem bodyConstsOk_cons_iff {S : Finset ℕ} {l : Literal} {bs : List Literal} :
    BodyConstsOk S (l :: bs) ↔ ListConstsOk S l.atom.args ∧ BodyConstsOk S bs :=
  ⟨fun h => ⟨h l List.mem_cons_self, fun l' hl' => h l' (List.mem_cons_of_mem _ hl')⟩,
   fun ⟨hl, hbs⟩ => bodyConstsOk_cons hl hbs⟩

private theorem bodyConstsOk_append {S : Finset ℕ} {b₁ b₂ : List Literal}
    (h1 : BodyConstsOk S b₁) (h2 : BodyConstsOk S b₂) : BodyConstsOk S (b₁ ++ b₂) := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact h1 l h
  · exact h2 l h

private theorem bodyConstsOk_append_iff {S : Finset ℕ} {b₁ b₂ : List Literal} :
    BodyConstsOk S (b₁ ++ b₂) ↔ BodyConstsOk S b₁ ∧ BodyConstsOk S b₂ :=
  ⟨fun h => ⟨fun l hl => h l (List.mem_append_left _ hl),
    fun l hl => h l (List.mem_append_right _ hl)⟩,
   fun ⟨h1, h2⟩ => bodyConstsOk_append h1 h2⟩

private theorem bodyConstsOk_bitGuards {S : Finset ℕ} (f : ℕ) {ts : List Term}
    (hts : ListConstsOk S ts) : BodyConstsOk S (bitGuards f ts) := by
  intro l hl c hc
  rw [bitGuards_def, List.mem_map] at hl
  obtain ⟨t, ht, rfl⟩ := hl
  simp only [posLit_def, List.mem_singleton] at hc
  exact hts c (hc ▸ ht)

private theorem bodyConstsOk_bitGuards_iff {S : Finset ℕ} (f : ℕ) (ts : List Term) :
    BodyConstsOk S (bitGuards f ts) ↔ ListConstsOk S ts := by
  refine ⟨fun h c hc => ?_, bodyConstsOk_bitGuards f⟩
  have hm : posLit (pBit f) [.const c] ∈ bitGuards f ts := by
    rw [bitGuards_def, List.mem_map]; exact ⟨.const c, hc, rfl⟩
  exact h _ hm c List.mem_cons_self

private theorem bodyConstsOk_maxLits {S : Finset ℕ} (f : ℕ) {a b d : List Term}
    (ha : ListConstsOk S a) (hb : ListConstsOk S b) (hd : ListConstsOk S d) :
    BodyConstsOk S (maxLits f a b d) := by
  intro l hl c hc
  rw [maxLits_def, List.mem_map] at hl
  obtain ⟨⟨⟨x, y⟩, z⟩, hxyz, rfl⟩ := hl
  have hz := List.of_mem_zip hxyz
  have hxy := List.of_mem_zip hz.1
  simp only [posLit_def, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact ha c hxy.1
  · exact hb c hxy.2
  · exact hd c hz.2

private theorem bodyConstsOk_maxLits_iff {S : Finset ℕ} (f : ℕ) (a b d : List Term) :
    ListConstsOk S a → ListConstsOk S b → ListConstsOk S d →
    BodyConstsOk S (maxLits f a b d) = True :=
  fun ha hb hd => eq_true (bodyConstsOk_maxLits f ha hb hd)

private theorem bodyConstsOk_map {S : Finset ℕ} {α : Type*} {xs : List α} {f : α → Literal}
    (h : ∀ x ∈ xs, ListConstsOk S (f x).atom.args) : BodyConstsOk S (xs.map f) := by
  intro l hl
  rw [List.mem_map] at hl
  obtain ⟨x, hx, rfl⟩ := hl
  exact h x hx

private theorem bodyConstsOk_filterMap {S : Finset ℕ} {α : Type*} {xs : List α}
    {f : α → Option Literal} (h : ∀ x l, f x = some l → ListConstsOk S l.atom.args) :
    BodyConstsOk S (xs.filterMap f) := by
  intro l hl
  rw [List.mem_filterMap] at hl
  obtain ⟨x, _, hfx⟩ := hl
  exact h x l hfx

private theorem rule_consts_subset_of_ok {r : DatalogRule} {S : Finset ℕ}
    (hh : ListConstsOk S r.head.args) (hb : BodyConstsOk S r.body) :
    r.consts ⊆ S := by
  intro c hc
  rw [DatalogRule.consts_def] at hc
  rcases Finset.mem_union.mp hc with h1 | h2
  · exact hh c ((Atom.mem_consts_iff r.head c).mp h1)
  · have hmem : ∃ l ∈ r.body, c ∈ l.atom.consts := by
      generalize r.body = bs at h2
      induction bs with
      | nil => simp at h2
      | cons l tl ih =>
        simp only [List.foldr_cons, Finset.mem_union] at h2
        rcases h2 with h1' | h2'
        · exact ⟨l, List.mem_cons_self, h1'⟩
        · obtain ⟨l', hl', hcl'⟩ := ih h2'; exact ⟨l', List.mem_cons_of_mem _ hl', hcl'⟩
    obtain ⟨l, hl, hcl⟩ := hmem
    exact hb l hl c ((Atom.mem_consts_iff l.atom c).mp hcl)

private theorem prog_consts_subset_of_rules {R : DatalogProgram} {S : Finset ℕ}
    (h : ∀ r ∈ R, r.consts ⊆ S) : R.consts ⊆ S := by
  intro c hc
  rw [DatalogProgram.consts_def] at hc
  have hmem : ∃ r ∈ R, c ∈ r.consts := by
    generalize R = rs at hc
    induction rs with
    | nil => simp at hc
    | cons r tl ih =>
      simp only [List.foldr_cons, Finset.mem_union] at hc
      rcases hc with h1 | h2
      · exact ⟨r, List.mem_cons_self, h1⟩
      · obtain ⟨r', hr', hcr'⟩ := ih h2; exact ⟨r', List.mem_cons_of_mem _ hr', hcr'⟩
  obtain ⟨r, hr, hcr⟩ := hmem
  exact h r hr hcr

private theorem mem_nom_of_ax {T : HornALCHOIQTBox} {ax : HornALCHOIQAxiom} (hax : ax ∈ T.axioms)
    {a : ℕ} (ha : a ∈ ax.pruneInds) : a ∈ T.nominals := by
  rw [HornALCHOIQTBox.nominals_def]
  generalize T.axioms = axs at hax
  induction axs with
  | nil => cases hax
  | cons hd tl ih =>
    rcases List.mem_cons.mp hax with rfl | htl
    · cases ax with
      | conj _ _ => simp [HornALCHOIQAxiom.pruneInds_eq1] at ha
      | exR _ _ _ => simp [HornALCHOIQAxiom.pruneInds_eq2] at ha
      | exL _ _ _ => simp [HornALCHOIQAxiom.pruneInds_eq3] at ha
      | func _ _ _ => simp [HornALCHOIQAxiom.pruneInds_eq4] at ha
      | nomR _ a0 =>
        simp only [HornALCHOIQAxiom.pruneInds_eq5, List.mem_singleton] at ha
        subst ha; exact Finset.mem_insert_self _ _
      | roleSub _ _ => simp [HornALCHOIQAxiom.pruneInds_eq6] at ha
      | nomL a0 _ =>
        simp only [HornALCHOIQAxiom.pruneInds_eq7, List.mem_singleton] at ha
        subst ha; exact Finset.mem_insert_self _ _
    · cases hd <;> simp only [List.foldr_cons]
      · exact ih htl
      · exact ih htl
      · exact ih htl
      · exact ih htl
      · exact Finset.mem_insert_of_mem (ih htl)
      · exact ih htl
      · exact Finset.mem_insert_of_mem (ih htl)

/-- Every constant occurring in `hornALCHOIQProg T uq freeVars sigList` or `extraSeedRules`
belongs to `{0, 1, 2} ∪ T.nominals ∪ uq.consts`. -/
theorem hornALCHOIQProg_consts_subset (T : HornALCHOIQTBox) (uq : UCQ) (freeVars : List ℕ)
    (sigList : List PredSym) :
    (hornALCHOIQProg T uq freeVars sigList ++ extraSeedRules T (rewFreshId T sigList)).consts ⊆
      ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts := by
  set S : Finset ℕ := ({0, 1, 2} : Finset ℕ) ∪ T.nominals ∪ uq.consts
  have h0S : 0 ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))
  have h1S : 1 ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))
  have h2S : 2 ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ (by decide))
  apply prog_consts_subset_of_rules
  intro r hr
  simp only [List.mem_append, hornALCHOIQProg_def] at hr
  rcases hr with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr) | hr
  · -- primHelperRules
    simp only [primHelperRules_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hr
    rcases hr with (((rfl | rfl) | (rfl | rfl | rfl | rfl)) | (rfl | rfl | rfl)) |
      (rfl | ⟨pos, _, rfl⟩)
    all_goals apply rule_consts_subset_of_ok
    all_goals simp only [bodyConstsOk_append_iff,
      bodyConstsOk_nil_eq, bodyConstsOk_bitGuards_iff, listConstsOk_cons_iff,
      listConstsOk_append_iff, listConstsOk_nil_eq, listConstsOk_vBlock_eq,
      termConstsOk_const_eq, h0S, h1S, h2S, and_self]
  · -- indSeedRules
    simp only [indSeedRules_def, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with ⟨c', hc', rfl | rfl⟩ | ⟨p, _, pos, _, rfl | rfl⟩
    · apply rule_consts_subset_of_ok
      · apply listConstsOk_indVec h0S h1S
        simp only [Finset.mem_toList] at hc'
        rcases hc' with ((rfl | rfl | rfl) | hm) | hm
        · exact h0S
        · exact h1S
        · exact h2S
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
        · exact Finset.mem_union_right _ hm
      · exact bodyConstsOk_nil S
    · apply rule_consts_subset_of_ok
      · apply listConstsOk_indVec h0S h1S
        simp only [Finset.mem_toList] at hc'
        rcases hc' with ((rfl | rfl | rfl) | hm) | hm
        · exact h0S
        · exact h1S
        · exact h2S
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hm)
        · exact Finset.mem_union_right _ hm
      · exact bodyConstsOk_nil S
    · apply rule_consts_subset_of_ok
      · exact listConstsOk_indVec h0S h1S (termConstsOk_var _)
      · exact bodyConstsOk_cons (listConstsOk_vBlock S _ _) (bodyConstsOk_nil S)
    · apply rule_consts_subset_of_ok
      · exact listConstsOk_indVec h0S h1S (termConstsOk_var _)
      · exact bodyConstsOk_cons (listConstsOk_vBlock S _ _) (bodyConstsOk_nil S)
  · -- satCoreRules
    simp only [satCoreRules_def, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with ((((((((((⟨ic, _, rfl⟩ | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) |
      (rfl | rfl)) | ⟨jr, _, ic, _, rfl⟩) | (rfl | rfl | rfl)) | ⟨ic, _, rfl⟩) |
      ⟨jr, _, rfl⟩) | ⟨jr, _, rfl⟩) | (rfl | rfl))
    all_goals apply rule_consts_subset_of_ok
    all_goals simp only [posLit_def, bodyConstsOk_cons_iff, bodyConstsOk_nil_eq,
      listConstsOk_cons_iff, listConstsOk_append_iff, listConstsOk_nil_eq, listConstsOk_vBlock_eq,
      listConstsOk_invRoleVars_eq, listConstsOk_cList_encRSet_eq h0S h1S,
      listConstsOk_indVec_iff h0S h1S, listConstsOk_anonVec_iff h0S,
      listConstsOk_set_one_iff h1S, termConstsOk_var_eq, and_self]
  · -- satAxiomRules
    simp only [satAxiomRules_def, List.mem_flatMap] at hr
    obtain ⟨ax, hax, hr⟩ := hr
    cases ax with
    | conj lhs rhs =>
      cases rhs with
      | some d =>
        dsimp only at hr; split at hr
        · simp at hr
        · simp only [List.mem_singleton] at hr; subst hr
          apply rule_consts_subset_of_ok
          · exact listConstsOk_vBlock S _ _
          · apply bodyConstsOk_cons (listConstsOk_vBlock S _ _)
            apply bodyConstsOk_filterMap
            intro x l hfx
            cases hci : T.cIdx x with
            | none => rw [hci] at hfx; cases hfx
            | some _ => rw [hci] at hfx; cases hfx; exact listConstsOk_vBlock S _ _
      | none =>
        simp only [List.mem_singleton] at hr; subst hr
        apply rule_consts_subset_of_ok
        · exact listConstsOk_nil S
        · apply bodyConstsOk_cons (listConstsOk_vBlock S _ _)
          apply bodyConstsOk_filterMap
          intro x l hfx
          cases hci : T.cIdx x with
          | none => rw [hci] at hfx; cases hfx
          | some _ => rw [hci] at hfx; cases hfx; exact listConstsOk_vBlock S _ _
    | exR c r0 d =>
      dsimp only at hr; split at hr
      · simp only [List.mem_singleton] at hr; subst hr
        apply rule_consts_subset_of_ok
        · exact listConstsOk_append (listConstsOk_append (listConstsOk_cList_encCSet h0S h1S _)
            (listConstsOk_vBlock S _ _))
            (listConstsOk_anonVec h0S (listConstsOk_cList_encCSet h0S h1S _))
        · exact bodyConstsOk_cons (listConstsOk_vBlock S _ _) (bodyConstsOk_nil S)
      · simp at hr
    | exL r0 c d =>
      dsimp only at hr; split at hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl <;> apply rule_consts_subset_of_ok
        · exact listConstsOk_vBlock S _ _
        · exact bodyConstsOk_cons (listConstsOk_append (listConstsOk_vBlock S _ _)
            (listConstsOk_vBlock S _ _)) (bodyConstsOk_cons (listConstsOk_vBlock S _ _)
            (bodyConstsOk_nil S))
        · exact listConstsOk_append
            (listConstsOk_append (listConstsOk_set (listConstsOk_vBlock S _ _) _ h1S)
              (listConstsOk_vBlock S _ _))
            (listConstsOk_anonVec h0S (listConstsOk_set (listConstsOk_vBlock S _ _) _ h1S))
        · exact bodyConstsOk_cons (listConstsOk_vBlock S _ _)
            (bodyConstsOk_cons (listConstsOk_append (listConstsOk_append
              (listConstsOk_set (listConstsOk_vBlock S _ _) _ h1S)
              (listConstsOk_vBlock S _ _)) (listConstsOk_anonVec h0S (listConstsOk_vBlock S _ _)))
            (bodyConstsOk_nil S))
      · simp at hr
    | func c r0 d =>
      dsimp only at hr; split at hr
      · next ic jr id _ _ _ =>
        have hspInv : ListConstsOk S ((List.finRange T.roles.length).map fun j =>
            if T.invFin j = jr then Term.const 1
            else Term.var (2 * nodeAr T.concepts.length + T.roles.length + (T.invFin j).val)) :=
          listConstsOk_map (fun _ _ => by split_ifs <;> [exact h1S; exact trivial])
        have hspInvEq : ListConstsOk S ((List.finRange T.roles.length).map fun j =>
            if T.invFin j = jr then Term.const 1
            else Term.var (2 * nodeAr T.concepts.length + T.roles.length +
              (T.invFin j).val)) = True := eq_true hspInv
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
          List.mem_map] at hr
        rcases hr with ((((rfl | rfl | rfl | rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
          ⟨_, _, rfl⟩)
        all_goals apply rule_consts_subset_of_ok
        all_goals simp only [posLit_def, bodyConstsOk_cons_iff, bodyConstsOk_append_iff,
          bodyConstsOk_nil_eq, bodyConstsOk_maxLits_iff,
          listConstsOk_append_iff, listConstsOk_vBlock_eq,
          listConstsOk_anonVec_iff h0S, listConstsOk_set_one_iff h1S, hspInvEq, and_self]
      · simp at hr
    | nomR c a =>
      dsimp only at hr; split at hr
      · simp at hr
      · simp only [List.mem_singleton] at hr; subst hr
        apply rule_consts_subset_of_ok
        · apply listConstsOk_append (listConstsOk_vBlock S _ _)
          apply listConstsOk_indVec h0S h1S
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_nom_of_ax hax (by simp [HornALCHOIQAxiom.pruneInds_eq5])))
        · exact bodyConstsOk_cons (listConstsOk_vBlock S _ _) (bodyConstsOk_nil S)
    | roleSub _ _ => simp at hr
    | nomL a c =>
      dsimp only at hr; split at hr
      · simp at hr
      · simp only [List.mem_singleton] at hr; subst hr
        apply rule_consts_subset_of_ok
        · apply listConstsOk_indVec h0S h1S
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (mem_nom_of_ax hax (by simp [HornALCHOIQAxiom.pruneInds_eq7])))
        · exact bodyConstsOk_nil S
  · -- stratum1Rules
    simp only [stratum1Rules_def, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false, List.mem_map] at hr
    rcases hr with (((((⟨jr, _, (rfl | rfl | rfl) | ⟨r0, _, rfl | rfl | rfl | rfl⟩⟩ | rfl) |
      ⟨r0, _, rfl⟩) | ⟨ic, _, rfl | ⟨r0, _, rfl⟩⟩) | ⟨jr, _, rfl | rfl⟩) | (rfl | rfl))
    all_goals apply rule_consts_subset_of_ok
    all_goals simp only [posLit_def, negLit_def, bodyConstsOk_cons_iff, bodyConstsOk_nil_eq,
      listConstsOk_cons_iff, listConstsOk_append_iff, listConstsOk_nil_eq, listConstsOk_vBlock_eq,
      listConstsOk_anonVec_iff h0S, listConstsOk_coNamedVec_iff h0S h1S,
      listConstsOk_coAnonVec_iff h0S, listConstsOk_set_one_iff h1S,
      termConstsOk_var_eq, termConstsOk_const_eq, h0S, and_self]
  · -- cqFiltRules
    simp only [List.mem_flatMap] at hr
    obtain ⟨qIdx, _, hr⟩ := hr
    set cq := uq.get qIdx
    have hcq : cq ∈ uq := List.get_mem uq qIdx
    have hcq_ok : ∀ c, Term.const c ∈ cq.terms → c ∈ S := fun c hc =>
      Finset.mem_union_right _ (const_mem_ucq_consts hcq (const_mem_cq_consts_of_term_mem hc))
    simp only [cqFiltRules_def, List.mem_append, List.mem_singleton, List.mem_flatMap,
      List.mem_map] at hr
    rcases hr with (((((((((((((rfl | ⟨a, _, hax⟩) | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) |
      ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, rfl⟩) | ⟨_, _, rfl⟩) |
      ⟨_, _, _, _, rfl⟩) | ⟨_, _, _, _, _, _, _, _, rfl⟩)
    · apply rule_consts_subset_of_ok
      · exact listConstsOk_cqMatchTuple h0S h1S hcq_ok _ _ _
      · apply bodyConstsOk_append
        · apply bodyConstsOk_map
          intro i _
          exact listConstsOk_cqMatchSlot h0S h1S hcq_ok _ _ _ i
        · apply bodyConstsOk_filterMap
          intro a l hfa
          cases a with
          | top _ => cases hfa
          | bot _ => cases hfa; exact listConstsOk_nil S
          | concept c t =>
            dsimp only at hfa
            cases hi : cq.terms.finIdxOf? t <;> cases hci : T.cIdx c <;>
              simp only [hi, hci] at hfa
            all_goals first
              | (cases hfa; done)
              | (cases hfa; exact listConstsOk_cqMatchSlot h0S h1S hcq_ok _ _ _ _)
          | role r0 t₁ t₂ =>
            dsimp only at hfa
            cases hi₁ : cq.terms.finIdxOf? t₁ <;> cases hi₂ : cq.terms.finIdxOf? t₂ <;>
              cases hrj : T.rIdx r0 <;> simp only [hi₁, hi₂, hrj] at hfa
            all_goals first
              | (cases hfa; done)
              | (cases hfa; exact listConstsOk_append
                  (listConstsOk_cqMatchSlot h0S h1S hcq_ok _ _ _ _)
                  (listConstsOk_cqMatchSlot h0S h1S hcq_ok _ _ _ _))
    · cases a with
      | top _ | bot _ | concept _ _ => simp at hax
      | role r0 t₁ t₂ =>
        dsimp only at hax; split at hax
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hax
          rcases hax with rfl | rfl <;> apply rule_consts_subset_of_ok <;>
            simp only [posLit_def, negLit_def, bodyConstsOk_cons_iff, bodyConstsOk_nil_eq,
              listConstsOk_append_iff, listConstsOk_matchAllVars_eq, listConstsOk_matchSlot_eq,
              and_self]
        · simp at hax
    all_goals apply rule_consts_subset_of_ok
    all_goals simp only [posLit_def, negLit_def, bodyConstsOk_cons_iff, bodyConstsOk_nil_eq,
      listConstsOk_append_iff, listConstsOk_matchAllVars_eq, listConstsOk_matchSlot_eq, and_self]
  · -- ansRules
    simp only [ansRules_def, List.mem_cons, List.mem_map] at hr
    rcases hr with rfl | ⟨qIdx, _, rfl⟩
    · apply rule_consts_subset_of_ok
      · exact listConstsOk_map (fun _ _ => termConstsOk_var _)
      · apply bodyConstsOk_cons (listConstsOk_nil S)
        exact bodyConstsOk_map (fun _ _ => listConstsOk_indVec h0S h1S (termConstsOk_var _))
    · set cq := uq.get qIdx
      have hcq : cq ∈ uq := List.get_mem uq qIdx
      have hcq_ok : ∀ c, Term.const c ∈ cq.terms → c ∈ S := fun c hc =>
        Finset.mem_union_right _ (const_mem_ucq_consts hcq (const_mem_cq_consts_of_term_mem hc))
      apply rule_consts_subset_of_ok
      · exact listConstsOk_map (fun _ _ => termConstsOk_var _)
      · apply bodyConstsOk_append
        · exact bodyConstsOk_cons (listConstsOk_cqMatchTuple h0S h1S hcq_ok _ _ _)
            (bodyConstsOk_cons (listConstsOk_cqMatchTuple h0S h1S hcq_ok _ _ _)
              (bodyConstsOk_nil S))
        · exact bodyConstsOk_map (fun _ _ => listConstsOk_indVec h0S h1S (termConstsOk_var _))
  · -- extraSeedRules
    simp only [extraSeedRules_def, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> apply rule_consts_subset_of_ok
    · exact listConstsOk_indVec h0S h1S (termConstsOk_var _)
    · exact bodyConstsOk_nil S
    · exact listConstsOk_indVec h0S h1S (termConstsOk_var _)
    · exact bodyConstsOk_nil S

end Papers.arxiv_2203_09361
