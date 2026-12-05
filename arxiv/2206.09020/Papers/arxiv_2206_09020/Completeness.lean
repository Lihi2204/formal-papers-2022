module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Lyon, Jonas Karge, "Uniform and Modular
   Sequent Systems for Description Logics", arXiv:2206.09020 (v1),
   https://arxiv.org/abs/2206.09020v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09020.Syntax
public import Papers.arxiv_2206_09020.Semantics
public import Papers.arxiv_2206_09020.Calculus
public import Papers.arxiv_2206_09020.Soundness
public import Papers.arxiv_2206_09020.ProofSearchCore
public import Papers.arxiv_2206_09020.ProofSearchTree

/-!
# Completeness of `G3ALC*` via Open-Branch Countermodels

Constructs the canonical quotient countermodel `counterModel` from any infinite open branch
`SearchBranch cfg s₀`, proves the simultaneous Truth Lemma by strong induction on formula weight,
establishes semantic completeness `derivable_complete`, packages the full characterization
`g3alc_sound_and_complete` (`thm:G3ALC*-sound-complete`), and records concrete non-vacuity
witnesses on `allExtCalcSpec`.

## Main declarations

- `branchEq`, `branchSetoid`, `BranchDom`, `counterModel`: quotient countermodel on occurring
  branch individuals modulo `≈`.
- `counterModel_atom_iff`, `counterModel_role_iff`, `counterModel_not_satisfies`: exact atomic and
  role satisfaction characterizations and root-sequent falsification.
- `derivable_complete`, `g3alc_sound_and_complete`: completeness and soundness-completeness
  equivalence for well-formed `G3ALC*` calculi (`body-2.tex`, `thm:G3ALC*-sound-complete`).

## Source correspondence

- `body-2.tex`:
  soundness and completeness theorem statement.
- `appendix.tex` (lines 73–95): countermodel construction, Truth
  Lemma by formula weight, and completeness proof.
-/

namespace Papers.arxiv_2206_09020

public section

universe u₁ u₂ u₃ u₄

/-! ### Branch Equivalence and Quotient Countermodel -/

section CounterModel

private lemma role_getD_allowedIn {RName : Type u₂} {RelSym : Type u₄} {cfg : CalcSpec RelSym}
    {roles : List (Role RName)} {l : ℕ} (hlen : roles.length = l)
    (hroles : ∀ r ∈ roles, r.AllowedIn cfg) (idx : Fin l) :
    (roles.getD idx.1 .univ).AllowedIn cfg := by
  have hlt : idx.1 < roles.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact hroles _ (List.getElem_mem hlt)

private lemma ddAtom_eq_hasEq {RelSym : Type u₄} {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {rel : RelSym} {sch : DDRSchema} (hsch : cfg.ddrSchema rel = some sch)
    {a b : Fin sch.varCount}
    (hA : DDAtom.eq (l := sch.roleArity) a b ∈ sch.ant ∨ DDAtom.eq a b ∈ sch.con) :
    cfg.hasEq = true := by
  refine hwf.ddr_eq rel sch hsch ?_; rw [DDRSchema.usesEq_def, Bool.or_eq_true]
  exact hA.elim (fun h => .inl (List.any_eq_true.mpr ⟨.eq a b, h, rfl⟩))
    (fun h => .inr (List.any_eq_true.mpr ⟨.eq a b, h, rfl⟩))

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable [Infinite Ind] {cfg : CalcSpec RelSym} {s₀ : ListSequent CName RName Ind RelSym}

/-- Equivalence relation induced on individuals by branch equality atoms when `cfg.hasEq = true`,
and syntactic equality otherwise. -/
def branchEq (cfg : CalcSpec RelSym) (B : SearchBranch cfg s₀) (a b : Ind) : Prop :=
  if cfg.hasEq = true then B.InAntEF (.eq a b) else a = b

lemma branchEq_iff (cfg : CalcSpec RelSym) (B : SearchBranch cfg s₀) (a b : Ind) :
    branchEq cfg B a b ↔ (if cfg.hasEq = true then B.InAntEF (.eq a b) else a = b) := by
  unfold branchEq; rfl

private lemma branchEq_of_hasEq (heq : cfg.hasEq = true) (B : SearchBranch cfg s₀) (a b : Ind) :
    branchEq cfg B a b ↔ B.InAntEF (.eq a b) := by
  rw [branchEq_iff]; exact iff_of_eq (ite_eq_left_iff.mpr fun h => absurd heq h)

private lemma branchEq_refl (B : SearchBranch cfg s₀) {a : Ind} (ha : B.InInd a) :
    branchEq cfg B a a := by
  rw [branchEq_iff]; split_ifs with heq
  · exact B.sat_eql heq ha
  · rfl

private lemma branchEq_symm (B : SearchBranch cfg s₀) {a b : Ind} (ha : B.InInd a)
    (hab : branchEq cfg B a b) : branchEq cfg B b a := by
  rw [branchEq_iff] at hab ⊢; split_ifs at hab ⊢ with heq
  · exact B.sat_eqeucl heq hab (B.sat_eql heq ha)
  · exact hab.symm

private lemma branchEq_trans (B : SearchBranch cfg s₀) {a b c : Ind} (ha : B.InInd a)
    (hab : branchEq cfg B a b) (hbc : branchEq cfg B b c) : branchEq cfg B a c := by
  have hba := branchEq_symm B ha hab
  rw [branchEq_iff] at hba hbc ⊢; split_ifs at hba hbc ⊢ with heq
  · exact B.sat_eqeucl heq hba hbc
  · exact hba.symm.trans hbc

/-- Equivalence setoid on individuals occurring along the open branch `B`. -/
def branchSetoid (cfg : CalcSpec RelSym) (B : SearchBranch cfg s₀) :
    Setoid {a : Ind // B.InInd a} where
  r x y := branchEq cfg B x.1 y.1
  iseqv :=
    { refl := fun x => branchEq_refl B x.2
      symm := fun {x _} h => branchEq_symm B x.2 h
      trans := fun {x _ _} h₁ h₂ => branchEq_trans B x.2 h₁ h₂ }

/-- Countermodel domain `Δ^I` formed as the quotient of branch individuals modulo `branchEq`. -/
abbrev BranchDom (cfg : CalcSpec RelSym) (B : SearchBranch cfg s₀) : Type u₃ :=
  Quotient (branchSetoid cfg B)

/-- Canonical countermodel `(Δ^I, (·)^I)` constructed from an infinite open search branch `B`. -/
@[expose] noncomputable def counterModel (cfg : CalcSpec RelSym) (B : SearchBranch cfg s₀) :
    Interpretation.{u₁, u₂, u₃, u₃} CName RName Ind where
  dom := BranchDom cfg B
  nonempty := ⟨⟦⟨Classical.choose B.inInd_nonempty, Classical.choose_spec B.inInd_nonempty⟩⟧⟩
  interpC C := {x | Quotient.lift (fun a : {a : Ind // B.InInd a} => B.InAntIF ⟨a.1, .atom C⟩)
    (fun {x y} hxy => propext (by
      have fwd : ∀ {u v : {a : Ind // B.InInd a}}, (branchSetoid cfg B).r u v →
          B.InAntIF ⟨u.1, .atom C⟩ → B.InAntIF ⟨v.1, .atom C⟩ := fun {u v} huv hu => by
        have h' : branchEq cfg B u.1 v.1 := huv
        rw [branchEq_iff] at h'; split_ifs at h' with heq
        · exact B.sat_eqrepli heq h' hu
        · exact h' ▸ hu
      exact ⟨fwd hxy, fwd ((branchSetoid cfg B).iseqv.symm hxy)⟩)) x}
  interpR r := {p | Quotient.lift₂
    (fun a b : {a : Ind // B.InInd a} => B.InAntEF (.role (.atom r) a.1 b.1))
    (fun {x₁ y₁ x₂ y₂} hx hy => propext (by
      have fwd : ∀ {u₁ u₂ v₁ v₂ : {a : Ind // B.InInd a}},
          (branchSetoid cfg B).r u₁ u₂ → (branchSetoid cfg B).r v₁ v₂ →
          B.InAntEF (.role (.atom r) u₁.1 v₁.1) → B.InAntEF (.role (.atom r) u₂.1 v₂.1) := by
        intro u₁ u₂ v₁ v₂ hu hv h
        have hu' : branchEq cfg B u₁.1 u₂.1 := hu
        have hv' : branchEq cfg B v₁.1 v₂.1 := hv
        rw [branchEq_iff] at hu' hv'; split_ifs at hu' hv' with heq
        · have h1 := B.sat_eqreplii heq hu' h
            (ReplaceAtomicEF.role (.atom r) ((optRepl_def _ _ _ _).mpr (.inr ⟨rfl, rfl⟩))
              (OptRepl.refl _ _ _))
          exact B.sat_eqreplii heq hv' h1
            (ReplaceAtomicEF.role (.atom r) (OptRepl.refl _ _ _)
              ((optRepl_def _ _ _ _).mpr (.inr ⟨rfl, rfl⟩)))
        · rw [← hu', ← hv']; exact h
      exact ⟨fwd hx hy,
        fwd ((branchSetoid cfg B).iseqv.symm hx) ((branchSetoid cfg B).iseqv.symm hy)⟩)) p.1 p.2}
  interpInd a :=
    let _ := Classical.propDecidable (B.InInd a)
    if ha : B.InInd a then ⟦⟨a, ha⟩⟧
    else ⟦⟨Classical.choose B.inInd_nonempty, Classical.choose_spec B.inInd_nonempty⟩⟧

lemma counterModel_interpInd_eq (B : SearchBranch cfg s₀) {a : Ind} (ha : B.InInd a) :
    (counterModel cfg B).interpInd a = ⟦⟨a, ha⟩⟧ := by
  unfold counterModel; dsimp only; split_ifs; rfl

private lemma counterModel_exists_rep (B : SearchBranch cfg s₀) (x : (counterModel cfg B).dom) :
    ∃ a, B.InInd a ∧ (counterModel cfg B).interpInd a = x :=
  ⟨(Quotient.out x).1, (Quotient.out x).2,
    (counterModel_interpInd_eq B (Quotient.out x).2).trans (Quotient.out_eq x)⟩

private lemma counterModel_lift_fin (B : SearchBranch cfg s₀) {m : ℕ}
    (g : Fin m → (counterModel cfg B).dom) :
    ∃ f : Fin m → Ind,
      (∀ i, B.InInd (f i)) ∧ ∀ i, (counterModel cfg B).interpInd (f i) = g i :=
  ⟨fun i => (Quotient.out (g i)).1, fun i => (Quotient.out (g i)).2,
    fun i => (counterModel_interpInd_eq B (Quotient.out (g i)).2).trans (Quotient.out_eq (g i))⟩

lemma counterModel_eq_iff (B : SearchBranch cfg s₀) {a b : Ind} (ha : B.InInd a)
    (hb : B.InInd b) :
    (counterModel cfg B).interpInd a = (counterModel cfg B).interpInd b ↔
      branchEq cfg B a b := by
  rw [counterModel_interpInd_eq B ha, counterModel_interpInd_eq B hb]
  exact Quotient.eq

private lemma counterModel_eq_antEF (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true)
    {a b : Ind} (hab : B.InAntEF (.eq a b)) :
    (counterModel cfg B).interpInd a = (counterModel cfg B).interpInd b := by
  have ha : B.InInd a := B.inInd_of_inAntEF hab (by simp)
  have hb : B.InInd b := B.inInd_of_inAntEF hab (by simp)
  rw [counterModel_eq_iff B ha hb, branchEq_of_hasEq heq]; exact hab

private lemma counterModel_eq_conEF (B : SearchBranch cfg s₀) (heq : cfg.hasEq = true)
    {a b : Ind} (hab : B.InConEF (.eq a b)) :
    (counterModel cfg B).interpInd a ≠ (counterModel cfg B).interpInd b := by
  have ha : B.InInd a := B.inInd_of_inConEF hab (by simp)
  have hb : B.InInd b := B.inInd_of_inConEF hab (by simp)
  rw [ne_eq, counterModel_eq_iff B ha hb, branchEq_of_hasEq heq]
  exact fun h => B.not_both_eq heq h hab

/-- An individual satisfies an atomic concept in `counterModel cfg B` iff `a : C` occurs in the
antecedent along `B`. -/
lemma counterModel_atom_iff (B : SearchBranch cfg s₀) {a : Ind} (ha : B.InInd a) (C : CName) :
    (counterModel cfg B).interpInd a ∈ (counterModel cfg B).interpC C ↔
      B.InAntIF ⟨a, .atom C⟩ := by
  rw [counterModel_interpInd_eq B ha]; rfl

/-- Two occurring individuals are related by an allowed role `r` in `counterModel cfg B` iff
`r(a, b)` occurs in the antecedent along `B`. -/
lemma counterModel_role_iff (B : SearchBranch cfg s₀) {r : Role RName} (hr : r.AllowedIn cfg)
    {a b : Ind} (ha : B.InInd a) (hb : B.InInd b) :
    ((counterModel cfg B).interpInd a, (counterModel cfg B).interpInd b) ∈
      Role.interp (counterModel cfg B) r ↔ B.InAntEF (.role r a b) := by
  induction r generalizing a b with
  | atom r₀ =>
    rw [Role.interp_atom, counterModel_interpInd_eq B ha, counterModel_interpInd_eq B hb]; rfl
  | inv r₀ ih =>
    simp only [Role.allowedIn_inv] at hr
    rw [Role.interp_inv, Set.mem_ofPred_eq, ih hr.2 hb ha]
    exact ⟨fun h => B.sat_invi hr.1 h, fun h => B.sat_invii hr.1 h⟩
  | univ =>
    simp only [Role.allowedIn_univ] at hr
    rw [Role.interp_univ]; exact ⟨fun _ => B.sat_univl hr ha hb, fun _ => Set.mem_univ _⟩

private lemma ddAtom_evalSem_iff_inAntEF (hwf : cfg.IsWellFormed) (B : SearchBranch cfg s₀)
    {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hroles : ∀ r ∈ roles, r.AllowedIn cfg) {f : Fin sch.varCount → Ind}
    (hf : ∀ i, B.InInd (f i)) {A : DDAtom sch.roleArity sch.varCount}
    (hA : A ∈ sch.ant ∨ A ∈ sch.con) :
    A.evalSem (counterModel cfg B) roles (fun i => (counterModel cfg B).interpInd (f i)) ↔
      B.InAntEF (A.evalSyntax roles f) := by
  cases A with
  | role idx a b =>
    rw [DDAtom.evalSem_role, DDAtom.evalSyntax_role]
    exact counterModel_role_iff B (role_getD_allowedIn hlen hroles idx) (hf a) (hf b)
  | eq a b =>
    have heq := ddAtom_eq_hasEq hwf hsch hA
    rw [DDAtom.evalSem_eq, DDAtom.evalSyntax_eq, counterModel_eq_iff B (hf a) (hf b),
      branchEq_of_hasEq heq]

private lemma ddAtom_not_evalSem_of_inConEF (hwf : cfg.IsWellFormed) (B : SearchBranch cfg s₀)
    {rel : RelSym} {roles : List (Role RName)} {sch : DDRSchema}
    (hsch : cfg.ddrSchema rel = some sch) (hlen : roles.length = sch.roleArity)
    (hroles : ∀ r ∈ roles, r.AllowedIn cfg) {f : Fin sch.varCount → Ind}
    (hf : ∀ i, B.InInd (f i)) {A : DDAtom sch.roleArity sch.varCount}
    (hA : A ∈ sch.ant ∨ A ∈ sch.con) (hcon : B.InConEF (A.evalSyntax roles f)) :
    ¬ A.evalSem (counterModel cfg B) roles (fun i => (counterModel cfg B).interpInd (f i)) := by
  rw [ddAtom_evalSem_iff_inAntEF hwf B hsch hlen hroles hf hA]
  intro hant
  cases A with
  | role idx a b =>
    rw [DDAtom.evalSyntax_role] at hant hcon
    exact B.not_both_role hant hcon
  | eq a b =>
    rw [DDAtom.evalSyntax_eq] at hant hcon
    exact B.not_both_eq (ddAtom_eq_hasEq hwf hsch hA) hant hcon

end CounterModel

/-! ### Truth Lemma and Completeness (`thm:G3ALC*-sound-complete`) -/

section CompletenessProof

variable {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
variable [DecidableEq CName] [DecidableEq RName] [DecidableEq Ind] [DecidableEq RelSym]
variable [Infinite Ind] {cfg : CalcSpec RelSym} {s₀ : ListSequent CName RName Ind RelSym}

private lemma truth_lemma_aux (hwf : cfg.IsWellFormed) (B : SearchBranch cfg s₀) :
    ∀ w : ℕ,
      (∀ X : IntFormula CName RName Ind,
        weightIF X ≤ w → B.InAntIF X → SatisfiesIF (counterModel cfg B) X) ∧
      (∀ X : IntFormula CName RName Ind,
        weightIF X ≤ w → B.InConIF X → ¬ SatisfiesIF (counterModel cfg B) X) ∧
      (∀ F : ExtFormula CName RName Ind RelSym,
        weightEF cfg.ddrSchema F ≤ w → B.InAntEF F →
        SatisfiesEF cfg.ddrSchema (counterModel cfg B) F) ∧
      (∀ F : ExtFormula CName RName Ind RelSym,
        weightEF cfg.ddrSchema F ≤ w → B.InConEF F →
        ¬ SatisfiesEF cfg.ddrSchema (counterModel cfg B) F) := by
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    let I := counterModel cfg B
    have ihAIF : ∀ {a : Ind} {P : Concept CName RName Ind},
        weightConcept P < w → B.InAntIF ⟨a, P⟩ → I.interpInd a ∈ Concept.interp I P :=
      fun {a P} hlt hY =>
        (satisfiesIF_def I ⟨a, P⟩).mp ((ih _ hlt).1 ⟨a, P⟩ (weightIF_def ⟨a, P⟩).le hY)
    have ihCIF : ∀ {a : Ind} {P : Concept CName RName Ind},
        weightConcept P < w → B.InConIF ⟨a, P⟩ → I.interpInd a ∉ Concept.interp I P :=
      fun {a P} hlt hY =>
        mt (satisfiesIF_def I ⟨a, P⟩).mpr ((ih _ hlt).2.1 ⟨a, P⟩ (weightIF_def ⟨a, P⟩).le hY)
    have ihAEF : ∀ {G : ExtFormula CName RName Ind RelSym},
        weightEF cfg.ddrSchema G < w → B.InAntEF G → SatisfiesEF cfg.ddrSchema I G :=
      fun {G} hlt hG => (ih _ hlt).2.2.1 G le_rfl hG
    have ihCEF : ∀ {G : ExtFormula CName RName Ind RelSym},
        weightEF cfg.ddrSchema G < w → B.InConEF G → ¬ SatisfiesEF cfg.ddrSchema I G :=
      fun {G} hlt hG => (ih _ hlt).2.2.2 G le_rfl hG
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨a, P⟩ hw hx
      have ha : B.InInd a := B.inInd_of_inAntIF hx (by simp)
      have hallow : P.AllowedIn cfg :=
        (IntFormula.allowedIn_def cfg _).mp (B.allowedIn_of_inAntIF hx)
      cases P with
      | atom C => rw [satisfiesIF_def, Concept.interp_atom, counterModel_atom_iff B ha]; exact hx
      | bot => exact (B.not_inAntIF_bot hx).elim
      | top => simp
      | neg P₁ =>
        have hc := ihCIF (by simp only [weightIF_def, weightConcept_neg] at hw; omega)
          (B.sat_negl hx)
        simpa [satisfiesIF_def] using hc
      | dis P₁ P₂ =>
        rcases B.sat_disl hx with h₁ | h₂
        · have h := ihAIF (by simp only [weightIF_def, weightConcept_dis] at hw; omega) h₁
          simp only [satisfiesIF_def, Concept.interp_dis, Set.mem_union]; exact .inl h
        · have h := ihAIF (by simp only [weightIF_def, weightConcept_dis] at hw; omega) h₂
          simp only [satisfiesIF_def, Concept.interp_dis, Set.mem_union]; exact .inr h
      | con P₁ P₂ =>
        rcases B.sat_conl hx with ⟨h₁, h₂⟩
        have s₁ := ihAIF (by simp only [weightIF_def, weightConcept_con] at hw; omega) h₁
        have s₂ := ihAIF (by simp only [weightIF_def, weightConcept_con] at hw; omega) h₂
        simp only [satisfiesIF_def, Concept.interp_con, Set.mem_inter_iff]; exact ⟨s₁, s₂⟩
      | ex r P₁ =>
        rcases B.sat_exl hx with ⟨b, hb, hr, hp⟩
        simp only [Concept.allowedIn_ex] at hallow
        have hrb := (counterModel_role_iff B hallow.1 ha hb).mpr hr
        have hpb := ihAIF (by simp only [weightIF_def, weightConcept_ex] at hw; omega) hp
        simp only [satisfiesIF_def, Concept.interp_ex, Set.mem_ofPred_eq]
        exact ⟨I.interpInd b, hrb, hpb⟩
      | all r P₁ =>
        simp only [Concept.allowedIn_all] at hallow
        simp only [satisfiesIF_def, Concept.interp_all, Set.mem_ofPred_eq]
        intro y hy
        obtain ⟨b, hb, rfl⟩ := counterModel_exists_rep B y
        have hrb := (counterModel_role_iff B hallow.1 ha hb).mp hy
        exact ihAIF (by simp only [weightIF_def, weightConcept_all] at hw; omega)
          (B.sat_alll hx hrb)
      | nominal b =>
        simp only [Concept.allowedIn_nominal] at hallow
        have heq := counterModel_eq_antEF B (hwf.nom_eq hallow) (B.sat_noml hallow hx)
        simpa using heq
      | atMost n r P₁ =>
        simp only [Concept.allowedIn_atMost] at hallow
        rw [satisfiesIF_def, mem_atMost_iff_not_injective]
        intro g hg hinj
        obtain ⟨bs, hbs_ind, hbs_eq⟩ := counterModel_lift_fin B g
        have hrole : ∀ i, B.InAntEF (.role r a (bs i)) := fun i =>
          (counterModel_role_iff B hallow.1 ha (hbs_ind i)).mp (by simpa [hbs_eq i] using (hg i).1)
        by_cases hq : cfg.hasQualNum = true
        · rcases B.sat_qAtMostL hq hx hrole with ⟨i, hi⟩ | ⟨i, j, hij, hab⟩
          · have hmem : I.interpInd (bs i) ∈ Concept.interp I P₁ := hbs_eq i ▸ (hg i).2
            exact ihCIF (by simp only [weightIF_def, weightConcept_atMost] at hw; omega) hi hmem
          · have heq := counterModel_eq_antEF B (hwf.qualNum_eq hq) hab
            exact hij.ne (hinj ((hbs_eq i).symm.trans (heq.trans (hbs_eq j))))
        · have hq' : cfg.hasQualNum = false := Bool.eq_false_iff.mpr hq
          rcases hallow.2 with ⟨hq1, _⟩ | ⟨hu, rfl⟩
          · exact absurd hq1 hq
          · obtain ⟨i, j, hij, hab⟩ := B.sat_uAtMostL hu hx hrole
            have heq := counterModel_eq_antEF B (hwf.unqualNum_eq hu) hab
            exact hij.ne (hinj ((hbs_eq i).symm.trans (heq.trans (hbs_eq j))))
      | atLeast n r P₁ =>
        simp only [Concept.allowedIn_atLeast] at hallow
        rw [satisfiesIF_def, mem_atLeast_iff_exists_injective]
        by_cases hq : cfg.hasQualNum = true
        · obtain ⟨bs, h1, h2⟩ := B.sat_qAtLeastL hq hx
          refine ⟨fun i => I.interpInd (bs i), fun i j hij => ?_, fun i => ?_⟩
          · rcases lt_trichotomy i j with h | rfl | h
            · exact (counterModel_eq_conEF B (hwf.qualNum_eq hq) (h2 i j h) hij).elim
            · rfl
            · exact (counterModel_eq_conEF B (hwf.qualNum_eq hq) (h2 j i h) hij.symm).elim
          · exact ⟨(counterModel_role_iff B hallow.1 ha (h1 i).1).mpr (h1 i).2.1,
              ihAIF (by simp only [weightIF_def, weightConcept_atLeast] at hw; omega) (h1 i).2.2⟩
        · have hq' : cfg.hasQualNum = false := Bool.eq_false_iff.mpr hq
          rcases hallow.2 with ⟨hq1, _⟩ | ⟨hu, rfl⟩
          · exact absurd hq1 hq
          · obtain ⟨bs, h1, h2⟩ := B.sat_uAtLeastL hu hq' hx
            refine ⟨fun i => I.interpInd (bs i), fun i j hij => ?_, fun i => ?_⟩
            · rcases lt_trichotomy i j with h | rfl | h
              · exact (counterModel_eq_conEF B (hwf.unqualNum_eq hu) (h2 i j h) hij).elim
              · rfl
              · exact (counterModel_eq_conEF B (hwf.unqualNum_eq hu) (h2 j i h) hij.symm).elim
            · exact ⟨(counterModel_role_iff B hallow.1 ha (h1 i).1).mpr (h1 i).2, by simp⟩
      | self r =>
        simp only [Concept.allowedIn_self] at hallow
        simpa [counterModel_role_iff B hallow.2 ha ha] using B.sat_selfl hallow.1 hx
    · rintro ⟨a, P⟩ hw hx
      have ha : B.InInd a := B.inInd_of_inConIF hx (by simp)
      have hallow : P.AllowedIn cfg :=
        (IntFormula.allowedIn_def cfg _).mp (B.allowedIn_of_inConIF hx)
      cases P with
      | atom C =>
        rw [satisfiesIF_def, Concept.interp_atom, counterModel_atom_iff B ha]
        exact fun h => B.not_both_atom h hx
      | bot => simp
      | top => exact (B.not_inConIF_top hx).elim
      | neg P₁ =>
        have ha' := ihAIF (by simp only [weightIF_def, weightConcept_neg] at hw; omega)
          (B.sat_negr hx)
        simpa [satisfiesIF_def] using ha'
      | dis P₁ P₂ =>
        rcases B.sat_disr hx with ⟨h₁, h₂⟩
        have s₁ := ihCIF (by simp only [weightIF_def, weightConcept_dis] at hw; omega) h₁
        have s₂ := ihCIF (by simp only [weightIF_def, weightConcept_dis] at hw; omega) h₂
        simp only [satisfiesIF_def, Concept.interp_dis, Set.mem_union]; rintro (h | h)
        · exact s₁ h
        · exact s₂ h
      | con P₁ P₂ =>
        rcases B.sat_conr hx with h₁ | h₂
        · have s := ihCIF (by simp only [weightIF_def, weightConcept_con] at hw; omega) h₁
          simp only [satisfiesIF_def, Concept.interp_con, Set.mem_inter_iff]; exact fun h => s h.1
        · have s := ihCIF (by simp only [weightIF_def, weightConcept_con] at hw; omega) h₂
          simp only [satisfiesIF_def, Concept.interp_con, Set.mem_inter_iff]; exact fun h => s h.2
      | ex r P₁ =>
        simp only [Concept.allowedIn_ex] at hallow
        simp only [satisfiesIF_def, Concept.interp_ex, Set.mem_ofPred_eq]
        rintro ⟨y, hyr, hyP⟩
        obtain ⟨b, hb, rfl⟩ := counterModel_exists_rep B y
        have hrb := (counterModel_role_iff B hallow.1 ha hb).mp hyr
        exact ihCIF (by simp only [weightIF_def, weightConcept_ex] at hw; omega)
          (B.sat_exr hx hrb) hyP
      | all r P₁ =>
        simp only [Concept.allowedIn_all] at hallow
        rcases B.sat_allr hx with ⟨b, hb, hr, hp⟩
        simp only [satisfiesIF_def, Concept.interp_all, Set.mem_ofPred_eq]
        intro h
        exact ihCIF (by simp only [weightIF_def, weightConcept_all] at hw; omega) hp
          (h _ ((counterModel_role_iff B hallow.1 ha hb).mpr hr))
      | nominal b =>
        simp only [Concept.allowedIn_nominal] at hallow
        have hne := counterModel_eq_conEF B (hwf.nom_eq hallow) (B.sat_nomr hallow hx)
        simpa using hne
      | atMost n r P₁ =>
        simp only [Concept.allowedIn_atMost] at hallow
        rw [satisfiesIF_def, mem_atMost_iff_not_injective]
        intro h
        by_cases hq : cfg.hasQualNum = true
        · obtain ⟨bs, h1, h2⟩ := B.sat_qAtMostR hq hx
          refine h (fun i => I.interpInd (bs i)) (fun i => ?_) (fun i j hij => ?_)
          · exact ⟨(counterModel_role_iff B hallow.1 ha (h1 i).1).mpr (h1 i).2.1,
              ihAIF (by simp only [weightIF_def, weightConcept_atMost] at hw; omega) (h1 i).2.2⟩
          · rcases lt_trichotomy i j with h' | rfl | h'
            · exact (counterModel_eq_conEF B (hwf.qualNum_eq hq) (h2 i j h') hij).elim
            · rfl
            · exact (counterModel_eq_conEF B (hwf.qualNum_eq hq) (h2 j i h') hij.symm).elim
        · have hq' : cfg.hasQualNum = false := Bool.eq_false_iff.mpr hq
          rcases hallow.2 with ⟨hq1, _⟩ | ⟨hu, rfl⟩
          · exact absurd hq1 hq
          · obtain ⟨bs, h1, h2⟩ := B.sat_uAtMostR hu hq' hx
            refine h (fun i => I.interpInd (bs i)) (fun i => ?_) (fun i j hij => ?_)
            · exact ⟨(counterModel_role_iff B hallow.1 ha (h1 i).1).mpr (h1 i).2, by simp⟩
            · rcases lt_trichotomy i j with h' | rfl | h'
              · exact (counterModel_eq_conEF B (hwf.unqualNum_eq hu) (h2 i j h') hij).elim
              · rfl
              · exact (counterModel_eq_conEF B (hwf.unqualNum_eq hu) (h2 j i h') hij.symm).elim
      | atLeast n r P₁ =>
        simp only [Concept.allowedIn_atLeast] at hallow
        rw [satisfiesIF_def, mem_atLeast_iff_exists_injective]
        rintro ⟨g, hinj, hg⟩
        obtain ⟨bs, hbs_ind, hbs_eq⟩ := counterModel_lift_fin B g
        have hrole : ∀ i, B.InAntEF (.role r a (bs i)) := fun i =>
          (counterModel_role_iff B hallow.1 ha (hbs_ind i)).mp (by simpa [hbs_eq i] using (hg i).1)
        by_cases hq : cfg.hasQualNum = true
        · rcases B.sat_qAtLeastR hq hx hrole with ⟨i, hi⟩ | ⟨i, j, hij, hab⟩
          · have hmem : I.interpInd (bs i) ∈ Concept.interp I P₁ := hbs_eq i ▸ (hg i).2
            exact ihCIF (by simp only [weightIF_def, weightConcept_atLeast] at hw; omega) hi hmem
          · have heq := counterModel_eq_antEF B (hwf.qualNum_eq hq) hab
            exact hij.ne (hinj ((hbs_eq i).symm.trans (heq.trans (hbs_eq j))))
        · rcases hallow.2 with ⟨hq1, _⟩ | ⟨hu, rfl⟩
          · exact absurd hq1 hq
          · obtain ⟨i, j, hij, hab⟩ := B.sat_uAtLeastR hu hx hrole
            have heq := counterModel_eq_antEF B (hwf.unqualNum_eq hu) hab
            exact hij.ne (hinj ((hbs_eq i).symm.trans (heq.trans (hbs_eq j))))
      | self r =>
        simp only [Concept.allowedIn_self] at hallow
        have hr := B.sat_selfr hallow.1 hx
        simp only [satisfiesIF_def, Concept.interp_self, Set.mem_ofPred_eq,
          counterModel_role_iff B hallow.2 ha ha]
        exact fun h => B.not_both_role h hr
    · intro F hw hF
      have hallow := B.allowedIn_of_inAntEF hF
      cases F with
      | gci P Q =>
        simp only [satisfiesEF_gci]
        intro y hy
        obtain ⟨a, ha, rfl⟩ := counterModel_exists_rep B y
        rcases B.sat_gcil hF ha with hp | hq
        · exact (ihCIF (by simp only [weightEF_gci] at hw; omega) hp hy).elim
        · exact ihAIF (by simp only [weightEF_gci] at hw; omega) hq
      | role r a b =>
        have ha : B.InInd a := B.inInd_of_inAntEF hF (by simp)
        have hb : B.InInd b := B.inInd_of_inAntEF hF (by simp)
        simp only [ExtFormula.allowedIn_role] at hallow
        simpa [counterModel_role_iff B hallow ha hb] using hF
      | negRole r a b =>
        have ha : B.InInd a := B.inInd_of_inAntEF hF (by simp)
        have hb : B.InInd b := B.inInd_of_inAntEF hF (by simp)
        simp only [ExtFormula.allowedIn_negRole] at hallow
        simp only [satisfiesEF_negRole, counterModel_role_iff B hallow.2 ha hb]
        exact fun h => B.not_both_role h (B.sat_rnegl hallow.1 hF)
      | comp r s a b =>
        simp only [ExtFormula.allowedIn_comp] at hallow
        rcases B.sat_compl hallow.1 hF with ⟨c, _, hr, hs⟩
        have hr_pos := weightRoleExpr_pos r; have hs_pos := weightRoleExpr_pos s
        have h1 := ihAEF (by simp only [weightEF_mkRoleAtom, weightEF_comp] at hw ⊢; omega) hr
        have h2 := ihAEF (by simp only [weightEF_mkRoleAtom, weightEF_comp] at hw ⊢; omega) hs
        rw [satisfiesEF_mkRoleAtom] at h1 h2
        simp only [satisfiesEF_comp]; exact ⟨I.interpInd c, h1, h2⟩
      | rra rel roles =>
        simp only [ExtFormula.allowedIn_rra] at hallow
        rcases hallow with ⟨sch, hsch, hlen, hroles⟩
        simp only [satisfiesEF_rra, hsch, hlen, true_and, ddrSchema_satisfies_iff]
        intro g hg
        obtain ⟨f, hf_ind, hf_eq⟩ := counterModel_lift_fin B g
        have hgf : g = fun i => I.interpInd (f i) := funext fun i => (hf_eq i).symm
        subst hgf
        have hant : ∀ x ∈ sch.ant, B.InAntEF (x.evalSyntax roles f) := fun x hx =>
          (ddAtom_evalSem_iff_inAntEF hwf B hsch hlen hroles hf_ind (.inl hx)).mp (hg x hx)
        obtain ⟨G, hG, hGB⟩ := B.sat_ddrl f hsch hlen hF hf_ind hant
        exact ⟨G, hG, (ddAtom_evalSem_iff_inAntEF hwf B hsch hlen hroles hf_ind (.inr hG)).mpr hGB⟩
      | cria lhs rhs =>
        simp only [ExtFormula.allowedIn_cria] at hallow
        simp only [satisfiesEF_cria]
        rintro ⟨x, y⟩ hxy
        obtain ⟨a, ha, rfl⟩ := counterModel_exists_rep B x
        obtain ⟨b, hb, rfl⟩ := counterModel_exists_rep B y
        rcases B.sat_crial hallow.1 hF ha hb with hlhs | hrhs
        · have hnot := ihCEF
            (by simp only [weightEF_mkRoleAtom, weightEF_cria] at hw ⊢; omega) hlhs
          rw [satisfiesEF_mkRoleAtom] at hnot; exact (hnot hxy).elim
        · exact (counterModel_role_iff B hallow.2.2 ha hb).mpr hrhs
      | eq a b =>
        simp only [ExtFormula.allowedIn_eq] at hallow
        simpa using counterModel_eq_antEF B hallow hF
      | ineq a b =>
        simp only [ExtFormula.allowedIn_ineq] at hallow
        simpa using counterModel_eq_conEF B (hwf.ineq_eq hallow) (B.sat_ineql hallow hF)
    · intro F hw hF
      have hallow := B.allowedIn_of_inConEF hF
      cases F with
      | gci P Q =>
        rcases B.sat_gcir hF with ⟨b, _, hp, hq⟩
        have s₁ := ihAIF (by simp only [weightEF_gci] at hw; omega) hp
        have s₂ := ihCIF (by simp only [weightEF_gci] at hw; omega) hq
        simp only [satisfiesEF_gci]; exact fun h => s₂ (h s₁)
      | role r a b =>
        have ha : B.InInd a := B.inInd_of_inConEF hF (by simp)
        have hb : B.InInd b := B.inInd_of_inConEF hF (by simp)
        simp only [ExtFormula.allowedIn_role] at hallow
        simp only [satisfiesEF_role, counterModel_role_iff B hallow ha hb]
        exact fun h => B.not_both_role h hF
      | negRole r a b =>
        have ha : B.InInd a := B.inInd_of_inConEF hF (by simp)
        have hb : B.InInd b := B.inInd_of_inConEF hF (by simp)
        simp only [ExtFormula.allowedIn_negRole] at hallow
        simp only [satisfiesEF_negRole, not_not, counterModel_role_iff B hallow.2 ha hb]
        exact B.sat_rnegr hallow.1 hF
      | comp r s a b =>
        simp only [ExtFormula.allowedIn_comp] at hallow
        simp only [satisfiesEF_comp]; rintro ⟨y, hyr, hys⟩
        obtain ⟨c, hc, rfl⟩ := counterModel_exists_rep B y
        have hr_pos := weightRoleExpr_pos r; have hs_pos := weightRoleExpr_pos s
        rcases B.sat_compr hallow.1 hF hc with h₁ | h₂
        · have hnot := ihCEF
            (by simp only [weightEF_mkRoleAtom, weightEF_comp] at hw ⊢; omega) h₁
          rw [satisfiesEF_mkRoleAtom] at hnot; exact hnot hyr
        · have hnot := ihCEF
            (by simp only [weightEF_mkRoleAtom, weightEF_comp] at hw ⊢; omega) h₂
          rw [satisfiesEF_mkRoleAtom] at hnot; exact hnot hys
      | rra rel roles =>
        simp only [ExtFormula.allowedIn_rra] at hallow
        rcases hallow with ⟨sch, hsch, hlen, hroles⟩
        simp only [satisfiesEF_rra, hsch, hlen, true_and, ddrSchema_satisfies_iff]
        rintro hsat
        obtain ⟨f, hf_ind, hant, hcon⟩ := B.sat_ddrr hsch hlen hF
        obtain ⟨G, hG, hGsem⟩ := hsat (fun i => I.interpInd (f i)) fun x hx =>
          (ddAtom_evalSem_iff_inAntEF hwf B hsch hlen hroles hf_ind (.inl hx)).mpr (hant x hx)
        exact ddAtom_not_evalSem_of_inConEF hwf B hsch hlen hroles hf_ind (.inr hG)
          (hcon G hG) hGsem
      | cria lhs rhs =>
        simp only [ExtFormula.allowedIn_cria] at hallow
        rcases B.sat_criar hallow.1 hF with ⟨a, b, ha, hb, hlhs, hrhs⟩
        have h1 := ihAEF
          (by simp only [weightEF_mkRoleAtom, weightEF_cria] at hw ⊢; omega) hlhs
        rw [satisfiesEF_mkRoleAtom] at h1
        simp only [satisfiesEF_cria]
        intro hsub
        exact B.not_both_role ((counterModel_role_iff B hallow.2.2 ha hb).mp (hsub h1)) hrhs
      | eq a b =>
        simp only [ExtFormula.allowedIn_eq] at hallow
        simpa using counterModel_eq_conEF B hallow hF
      | ineq a b =>
        simp only [ExtFormula.allowedIn_ineq] at hallow
        simpa using counterModel_eq_antEF B (hwf.ineq_eq hallow) (B.sat_ineqr hallow hF)

/-- The canonical countermodel `counterModel cfg B` falsifies the root sequent `s₀.toSequent`. -/
lemma counterModel_not_satisfies (hwf : cfg.IsWellFormed) (B : SearchBranch cfg s₀) :
    ¬ SatisfiesSequent cfg.ddrSchema (counterModel cfg B) s₀.toSequent := by
  rw [satisfiesSequent_iff, toSequent_eq]; intro h
  rcases h ⟨fun F hF => (truth_lemma_aux hwf B _).2.2.1 F le_rfl
      (B.inAntEF_of_mem_root (by simpa using hF)),
    fun X hX => (truth_lemma_aux hwf B _).1 X le_rfl
      (B.inAntIF_of_mem_root (by simpa using hX))⟩ with ⟨X, hX, hsat⟩ | ⟨F, hF, hsat⟩
  · exact (truth_lemma_aux hwf B _).2.1 X le_rfl (B.inConIF_of_mem_root (by simpa using hX)) hsat
  · exact (truth_lemma_aux hwf B _).2.2.2 F le_rfl (B.inConEF_of_mem_root (by simpa using hF)) hsat

end CompletenessProof

/-- Every semantically valid well-formed sequent is derivable in `G3ALC*` (`body-2.tex`,
backward direction of `thm:G3ALC*-sound-complete`). -/
theorem derivable_complete {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃} {RelSym : Type u₄}
    [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym} (hwf : cfg.IsWellFormed)
    {s : Sequent CName RName Ind RelSym} (hallow : s.AllowedIn cfg)
    (hval : ValidSequent cfg.ddrSchema s) : Derivable cfg s := by
  classical
  let _ : DecidableEq CName := Classical.decEq CName
  let _ : DecidableEq RName := Classical.decEq RName
  let _ : DecidableEq RelSym := Classical.decEq RelSym
  by_contra hnd
  let s₀ : ListSequent CName RName Ind RelSym :=
    ⟨s.antEF.toList, s.antIF.toList, s.conIF.toList, s.conEF.toList⟩
  have hs₀ : s₀.toSequent = s := by ext <;> simp [s₀]
  obtain ⟨B⟩ := exists_searchBranch hwf (hs₀ ▸ hallow) (hs₀ ▸ hnd)
  exact counterModel_not_satisfies hwf B (hs₀ ▸ hval.satisfies (counterModel cfg B))

/-- Soundness and completeness of `G3ALC*`: for any well-formed calculus profile `cfg` and
language-restricted sequent `s`, `s` is derivable iff `s` is semantically valid
(`body-2.tex`, `thm:G3ALC*-sound-complete`). -/
theorem g3alc_sound_and_complete {CName : Type u₁} {RName : Type u₂} {Ind : Type u₃}
    {RelSym : Type u₄} [DecidableEq Ind] [Infinite Ind] {cfg : CalcSpec RelSym}
    (hwf : cfg.IsWellFormed) {s : Sequent CName RName Ind RelSym} (hallow : s.AllowedIn cfg) :
    Derivable cfg s ↔ ValidSequent cfg.ddrSchema s :=
  ⟨derivable_sound, derivable_complete hwf hallow⟩

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private def counterWitnessInterp : Interpretation String String String where
  dom := Bool
  nonempty := ⟨false⟩
  interpC
    | "A" => {false}
    | _ => ∅
  interpR _ := ∅
  interpInd _ := false

/-- Completeness applied to `demoTransDeriv_valid` via `g3alc_sound_and_complete` recovers
derivability of the transitivity sequent, and an explicitly invalid atomic sequent is proved
underivable via `g3alc_sound_and_complete`. -/
theorem g3alc_sound_and_complete_nonvacuous :
    (Derivable allExtCalcSpec
      ⟨{.rra .trans [.atom "order"], .role (.atom "order") "a" "b",
        .role (.atom "order") "b" "c"},
       (0 : Multiset (IntFormula String String String)),
       (0 : Multiset (IntFormula String String String)),
       {.role (.atom "order") "a" "c"}⟩ ↔
      ValidSequent allExtCalcSpec.ddrSchema
      ⟨{.rra .trans [.atom "order"], .role (.atom "order") "a" "b",
        .role (.atom "order") "b" "c"},
       (0 : Multiset (IntFormula String String String)),
       (0 : Multiset (IntFormula String String String)),
       {.role (.atom "order") "a" "c"}⟩) ∧
    ¬ Derivable allExtCalcSpec
      ⟨(0 : Multiset (ExtFormula String String String DemoRel)),
       {⟨"a", .atom "A"⟩}, {⟨"a", .atom "B"⟩},
       (0 : Multiset (ExtFormula String String String DemoRel))⟩ := by
  have hallow₁ : Sequent.AllowedIn allExtCalcSpec
      ⟨{.rra .trans [.atom "order"], .role (.atom "order") "a" "b",
        .role (.atom "order") "b" "c"},
       (0 : Multiset (IntFormula String String String)),
       (0 : Multiset (IntFormula String String String)),
       {.role (.atom "order") "a" "c"}⟩ := by
    refine ⟨?_, by simp, by simp, ?_⟩
    · intro F hF
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl
      · rw [ExtFormula.allowedIn_rra]; exact ⟨transSchema, rfl, rfl, by simp⟩
      · simp
      · simp
    · intro F hF; simp only [Multiset.mem_singleton] at hF; subst hF; simp
  have hallow₂ : Sequent.AllowedIn allExtCalcSpec
      ⟨(0 : Multiset (ExtFormula String String String DemoRel)),
       {⟨"a", .atom "A"⟩}, {⟨"a", .atom "B"⟩},
       (0 : Multiset (ExtFormula String String String DemoRel))⟩ :=
    ⟨by simp, by simp, by simp, by simp⟩
  refine ⟨g3alc_sound_and_complete allExtCalcSpec_isWellFormed hallow₁, ?_⟩
  rw [g3alc_sound_and_complete allExtCalcSpec_isWellFormed hallow₂, validSequent_def]
  intro hval
  have hsat := (satisfiesSequent_iff _ _ _).mp (hval counterWitnessInterp)
    ⟨by simp, by simp [counterWitnessInterp]⟩
  simp [counterWitnessInterp] at hsat

end NonVacuity

end

end Papers.arxiv_2206_09020
