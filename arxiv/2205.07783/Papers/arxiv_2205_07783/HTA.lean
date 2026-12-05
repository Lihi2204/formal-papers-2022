module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Lifschitz, "Strong Equivalence of
   Logic Programs with Counting", arXiv:2205.07783, https://arxiv.org/abs/2205.07783. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07783.CountingDefs

/-!
# Logic of Here-and-There with Arithmetic (`HTA`) and Grounding Soundness (Lemma 5)

This module formalizes the two-sorted first-order deductive system `HTA` ("here-and-there with
arithmetic", Lifschitz 2021) over signature `σ₁` extended by an arbitrary set of axioms `Ax`
(in particular `HTA + Defs` as in Section 9 of Lifschitz, `arXiv:2205.07783`), and proves
Lemma 5 (`lemma-gr`): every sentence provable in `HTA + Defs` grounds to a theorem of
`HT∞ + gr(Defs)`.

## Main definitions

* `Papers.arxiv_2205_07783.ProvableHTA`: sequent derivability in `HTA + Ax` over `σ₁`
  (intuitionistic two-sorted natural deduction, equality, SQHT/HT axioms, precomputed total
  order, ordered integer ring arithmetic, and integer induction).
* `Papers.arxiv_2205_07783.EquivHTA`: equivalence `F ↔ G` in `HTA + Ax`.

## Main results

* `Papers.arxiv_2205_07783.provableHTA_ground`: soundness of grounding `grEnv₁` from
  `HTA + Ax` (for sentence axioms `Ax`) into `HT∞ + gr(Ax)`.
* `Papers.arxiv_2205_07783.lemma_gr`: Lemma 5 (`\label{lemma-gr}`, `main.tex:1094-1097`) —
  if a sentence `F` over `σ₁` is provable in `HTA + Defs`, then `gr(F)` is provable in
  `HT∞ + gr(Defs)`.
* `Papers.arxiv_2205_07783.equivHTA_imp_equivHTInf`: sentence equivalence in `HTA + Defs`
  implies grounded equivalence in `HT∞ + gr(Defs)`.
-/

public section

namespace Papers.arxiv_2205_07783

section DeductiveSystemHTA

variable {Sym : Type}

/-- Sequent derivability `Γ ⇒ F` in the two-sorted logic of here-and-there with arithmetic `HTA`
(Lifschitz 2021) over signature `σ₁`, extended by an axiom set `Ax` (e.g. `Defs ord`). -/
inductive ProvableHTA (ord : PrecomputedOrder Sym) (Ax : Set (Formula₁ Sym)) :
    List (Formula₁ Sym) → Formula₁ Sym → Prop
  | ax (F : Formula₁ Sym) :
      ProvableHTA ord Ax [F] F
  | extra {F : Formula₁ Sym} :
      F ∈ Ax → ProvableHTA ord Ax [] F
  | weaken {Γ Δ : List (Formula₁ Sym)} {F : Formula₁ Sym} :
      ProvableHTA ord Ax Γ F → (∀ G ∈ Γ, G ∈ Δ) → ProvableHTA ord Ax Δ F
  | topI (Γ : List (Formula₁ Sym)) :
      ProvableHTA ord Ax Γ .top
  | botE {Γ : List (Formula₁ Sym)} (F : Formula₁ Sym) :
      ProvableHTA ord Ax Γ .bot → ProvableHTA ord Ax Γ F
  | andI {Γ : List (Formula₁ Sym)} {F G : Formula₁ Sym} :
      ProvableHTA ord Ax Γ F → ProvableHTA ord Ax Γ G → ProvableHTA ord Ax Γ (.and F G)
  | andEL {Γ : List (Formula₁ Sym)} {F G : Formula₁ Sym} :
      ProvableHTA ord Ax Γ (.and F G) → ProvableHTA ord Ax Γ F
  | andER {Γ : List (Formula₁ Sym)} {F G : Formula₁ Sym} :
      ProvableHTA ord Ax Γ (.and F G) → ProvableHTA ord Ax Γ G
  | orIL {Γ : List (Formula₁ Sym)} {F : Formula₁ Sym} (G : Formula₁ Sym) :
      ProvableHTA ord Ax Γ F → ProvableHTA ord Ax Γ (.or F G)
  | orIR {Γ : List (Formula₁ Sym)} (F : Formula₁ Sym) {G : Formula₁ Sym} :
      ProvableHTA ord Ax Γ G → ProvableHTA ord Ax Γ (.or F G)
  | orE {Γ Δ : List (Formula₁ Sym)} {F G H : Formula₁ Sym} :
      ProvableHTA ord Ax Γ (.or F G) →
      ProvableHTA ord Ax (F :: Δ) H →
      ProvableHTA ord Ax (G :: Δ) H →
      ProvableHTA ord Ax (Γ ++ Δ) H
  | impI {Γ : List (Formula₁ Sym)} {F G : Formula₁ Sym} :
      ProvableHTA ord Ax (F :: Γ) G → ProvableHTA ord Ax Γ (.imp F G)
  | impE {Γ Δ : List (Formula₁ Sym)} {F G : Formula₁ Sym} :
      ProvableHTA ord Ax Γ F →
      ProvableHTA ord Ax Δ (.imp F G) →
      ProvableHTA ord Ax (Γ ++ Δ) G
  -- Two-sorted quantifier rules
  | forallGenI {Γ : List (Formula₁ Sym)} {x : GenVar} {F : Formula₁ Sym} :
      (∀ G ∈ Γ, x ∉ G.freeGenVars) →
      ProvableHTA ord Ax Γ F →
      ProvableHTA ord Ax Γ (.forallGen x F)
  | forallGenE {Γ : List (Formula₁ Sym)} {x : GenVar} {F : Formula₁ Sym} (s : GenTerm Sym) :
      F.SubstitutableGen x s →
      ProvableHTA ord Ax Γ (.forallGen x F) →
      ProvableHTA ord Ax Γ (F.substGen x s)
  | existsGenI {Γ : List (Formula₁ Sym)} {x : GenVar} {F : Formula₁ Sym} (s : GenTerm Sym) :
      F.SubstitutableGen x s →
      ProvableHTA ord Ax Γ (F.substGen x s) →
      ProvableHTA ord Ax Γ (.existsGen x F)
  | existsGenE {Γ Δ : List (Formula₁ Sym)} {x : GenVar} {F G : Formula₁ Sym} :
      (∀ H ∈ Δ, x ∉ H.freeGenVars) →
      x ∉ G.freeGenVars →
      ProvableHTA ord Ax Γ (.existsGen x F) →
      ProvableHTA ord Ax (F :: Δ) G →
      ProvableHTA ord Ax (Γ ++ Δ) G
  | forallIntI {Γ : List (Formula₁ Sym)} {i : IntVar} {F : Formula₁ Sym} :
      (∀ G ∈ Γ, i ∉ G.freeIntVars) →
      ProvableHTA ord Ax Γ F →
      ProvableHTA ord Ax Γ (.forallInt i F)
  | forallIntE {Γ : List (Formula₁ Sym)} {i : IntVar} {F : Formula₁ Sym} (s : IntTerm) :
      F.SubstitutableInt i s →
      ProvableHTA ord Ax Γ (.forallInt i F) →
      ProvableHTA ord Ax Γ (F.substInt i s)
  | existsIntI {Γ : List (Formula₁ Sym)} {i : IntVar} {F : Formula₁ Sym} (s : IntTerm) :
      F.SubstitutableInt i s →
      ProvableHTA ord Ax Γ (F.substInt i s) →
      ProvableHTA ord Ax Γ (.existsInt i F)
  | existsIntE {Γ Δ : List (Formula₁ Sym)} {i : IntVar} {F G : Formula₁ Sym} :
      (∀ H ∈ Δ, i ∉ H.freeIntVars) →
      i ∉ G.freeIntVars →
      ProvableHTA ord Ax Γ (.existsInt i F) →
      ProvableHTA ord Ax (F :: Δ) G →
      ProvableHTA ord Ax (Γ ++ Δ) G
  -- Here-and-there (SQHT) axioms
  | hosoi (F G : Formula₁ Sym) :
      ProvableHTA ord Ax [] (.or F (.or (.imp F G) (.neg G)))
  | sqhtGen (x : GenVar) (F G : Formula₁ Sym) :
      x ∉ G.freeGenVars →
      ProvableHTA ord Ax [] (.imp (.forallGen x (.or F G)) (.or (.forallGen x F) G))
  | sqhtInt (i : IntVar) (F G : Formula₁ Sym) :
      i ∉ G.freeIntVars →
      ProvableHTA ord Ax [] (.imp (.forallInt i (.or F G)) (.or (.forallInt i F) G))
  | decCmp (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.or (.cmp op t₁ t₂) (.neg (.cmp op t₁ t₂)))
  -- Equality axioms
  | eqRefl (t : GenTerm Sym) :
      ProvableHTA ord Ax [] (.cmp .eq t t)
  | eqSubstGen (x : GenVar) (t₁ t₂ : GenTerm Sym) (F : Formula₁ Sym) :
      F.SubstitutableGen x t₁ →
      F.SubstitutableGen x t₂ →
      ProvableHTA ord Ax [] (.imp (.cmp .eq t₁ t₂) (.imp (F.substGen x t₁) (F.substGen x t₂)))
  | eqSubstInt (i : IntVar) (s₁ s₂ : IntTerm) (F : Formula₁ Sym) :
      F.SubstitutableInt i s₁ →
      F.SubstitutableInt i s₂ →
      ProvableHTA ord Ax []
        (.imp (.cmp .eq (.ofInt s₁) (.ofInt s₂)) (.imp (F.substInt i s₁) (F.substInt i s₂)))
  -- Comparison definitions and precomputed-term total order axioms
  | cmpNeDef (t₁ t₂ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.iff (.cmp .ne t₁ t₂) (.neg (.cmp .eq t₁ t₂)))
  | cmpLeDef (t₁ t₂ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.iff (.cmp .le t₁ t₂) (.or (.cmp .lt t₁ t₂) (.cmp .eq t₁ t₂)))
  | cmpGtDef (t₁ t₂ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.iff (.cmp .gt t₁ t₂) (.cmp .lt t₂ t₁))
  | cmpGeDef (t₁ t₂ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.iff (.cmp .ge t₁ t₂) (.cmp .le t₂ t₁))
  | ltIrrefl (t : GenTerm Sym) :
      ProvableHTA ord Ax [] (.neg (.cmp .lt t t))
  | ltTrans (t₁ t₂ t₃ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.imp (.and (.cmp .lt t₁ t₂) (.cmp .lt t₂ t₃)) (.cmp .lt t₁ t₃))
  | ltTrichotomy (t₁ t₂ : GenTerm Sym) :
      ProvableHTA ord Ax [] (.or (.cmp .lt t₁ t₂) (.or (.cmp .eq t₁ t₂) (.cmp .lt t₂ t₁)))
  | infLe (t : GenTerm Sym) :
      ProvableHTA ord Ax [] (.cmp .le (.precomp .inf) t)
  | leSup (t : GenTerm Sym) :
      ProvableHTA ord Ax [] (.cmp .le t (.precomp .sup))
  | precompCmpTrue (op : CmpOp) (r₁ r₂ : PrecomputedTerm Sym) :
      evalCmp ord op r₁ r₂ →
      ProvableHTA ord Ax [] (.cmp op (.precomp r₁) (.precomp r₂))
  | precompCmpFalse (op : CmpOp) (r₁ r₂ : PrecomputedTerm Sym) :
      ¬ evalCmp ord op r₁ r₂ →
      ProvableHTA ord Ax [] (.neg (.cmp op (.precomp r₁) (.precomp r₂)))
  | numContiguous (s₁ s₂ : IntTerm) (t : GenTerm Sym) (k : IntVar) :
      k ∉ t.intVars →
      ProvableHTA ord Ax []
        (.imp (.and (.cmp .lt (.ofInt s₁) t) (.cmp .lt t (.ofInt s₂)))
          (.existsInt k (.cmp .eq t (.ofInt (.var k)))))
  -- Integer arithmetic axioms and induction schema (Lifschitz 2021)
  | intAddEval (m n : ℤ) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.add (.num m) (.num n))) (.ofInt (.num (m + n))))
  | intSubEval (m n : ℤ) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.sub (.num m) (.num n))) (.ofInt (.num (m - n))))
  | intMulEval (m n : ℤ) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.mul (.num m) (.num n))) (.ofInt (.num (m * n))))
  | intNumEqPrecomp (n : ℤ) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.num n)) (.precomp (.num n)))
  | intAddAssoc (a b c : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.add (.add a b) c)) (.ofInt (.add a (.add b c))))
  | intAddComm (a b : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.add a b)) (.ofInt (.add b a)))
  | intAddZero (a : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.add a (.num 0))) (.ofInt a))
  | intSubDef (a b : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.add (.sub a b) b)) (.ofInt a))
  | intMulAssoc (a b c : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.mul (.mul a b) c)) (.ofInt (.mul a (.mul b c))))
  | intMulComm (a b : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.mul a b)) (.ofInt (.mul b a)))
  | intMulOne (a : IntTerm) :
      ProvableHTA ord Ax [] (.cmp .eq (.ofInt (.mul a (.num 1))) (.ofInt a))
  | intLeftDistrib (a b c : IntTerm) :
      ProvableHTA ord Ax []
        (.cmp .eq (.ofInt (.mul a (.add b c))) (.ofInt (.add (.mul a b) (.mul a c))))
  | intAddLtAdd (a b c : IntTerm) :
      ProvableHTA ord Ax []
        (.imp (.cmp .lt (.ofInt a) (.ofInt b))
          (.cmp .lt (.ofInt (.add a c)) (.ofInt (.add b c))))
  | intMulPos (a b : IntTerm) :
      ProvableHTA ord Ax []
        (.imp (.and (.cmp .lt (.ofInt (.num 0)) (.ofInt a)) (.cmp .lt (.ofInt (.num 0)) (.ofInt b)))
          (.cmp .lt (.ofInt (.num 0)) (.ofInt (.mul a b))))
  | intDiscrete (a b : IntTerm) :
      ProvableHTA ord Ax []
        (.iff (.cmp .lt (.ofInt a) (.ofInt b))
          (.cmp .le (.ofInt (.add a (.num 1))) (.ofInt b)))
  | intInduction (i : IntVar) (F : Formula₁ Sym) :
      F.SubstitutableInt i (.num 0) →
      F.SubstitutableInt i (.add (.var i) (.num 1)) →
      ProvableHTA ord Ax []
        (.imp
          (.and (F.substInt i (.num 0))
            (.forallInt i
              (.imp (.and (.cmp .ge (.ofInt (.var i)) (.ofInt (.num 0))) F)
                (F.substInt i (.add (.var i) (.num 1))))))
          (.forallInt i (.imp (.cmp .ge (.ofInt (.var i)) (.ofInt (.num 0))) F)))

/-- Equivalence of `σ₁`-formulas in `HTA + Ax`. -/
def EquivHTA (ord : PrecomputedOrder Sym) (Ax : Set (Formula₁ Sym))
    (F G : Formula₁ Sym) : Prop :=
  ProvableHTA ord Ax [] (.iff F G)

namespace ProvableHTA

variable {ord : PrecomputedOrder Sym} {Ax : Set (Formula₁ Sym)}

/-- Assumption rule in `HTA + Ax`. -/
theorem mem {Γ : List (Formula₁ Sym)} {F : Formula₁ Sym} (hF : F ∈ Γ) :
    ProvableHTA ord Ax Γ F :=
  (ax F).weaken (fun _ hx ↦ List.mem_singleton.1 hx ▸ hF)

/-- Weakening from empty antecedent to any context `Γ`. -/
theorem weakenNil {Γ : List (Formula₁ Sym)} {F : Formula₁ Sym}
    (h : ProvableHTA ord Ax [] F) : ProvableHTA ord Ax Γ F :=
  h.weaken (fun _ hx ↦ False.elim (List.not_mem_nil hx))

/-- Modus ponens in a shared context `Γ`. -/
theorem mp {Γ : List (Formula₁ Sym)} {F G : Formula₁ Sym}
    (hFG : ProvableHTA ord Ax Γ (.imp F G)) (hF : ProvableHTA ord Ax Γ F) :
    ProvableHTA ord Ax Γ G :=
  (hF.impE hFG).weaken fun _ hx ↦ (List.mem_append.1 hx).elim id id

/-- Cut rule in `HTA + Ax`. -/
theorem cut {Γ : List (Formula₁ Sym)} {F G : Formula₁ Sym}
    (hF : ProvableHTA ord Ax Γ F) (hG : ProvableHTA ord Ax (F :: Γ) G) :
    ProvableHTA ord Ax Γ G :=
  mp (impI hG) hF

/-- Existential elimination in a shared context `Γ`. -/
theorem existsGenE' {Γ : List (Formula₁ Sym)} {x : GenVar} {F G : Formula₁ Sym}
    (hΓ : ∀ H ∈ Γ, x ∉ H.freeGenVars) (hG : x ∉ G.freeGenVars)
    (hex : ProvableHTA ord Ax Γ (.existsGen x F))
    (hbody : ProvableHTA ord Ax (F :: Γ) G) :
    ProvableHTA ord Ax Γ G :=
  (hex.existsGenE hΓ hG hbody).weaken fun _ hx ↦ (List.mem_append.1 hx).elim id id

/-- Symmetry of equality in `HTA + Ax`. -/
theorem eqSymm {Γ : List (Formula₁ Sym)} {t₁ t₂ : GenTerm Sym}
    (h : ProvableHTA ord Ax Γ (.cmp .eq t₁ t₂)) :
    ProvableHTA ord Ax Γ (.cmp .eq t₂ t₁) := by
  let x : GenVar := (t₁.genVars ∪ t₂.genVars).sup id + 1
  have h1 : ProvableHTA ord Ax Γ
      (.imp (.cmp .eq t₁ t₂)
        (.imp ((Formula₁.cmp .eq (.var x) t₁).substGen x t₁)
          ((Formula₁.cmp .eq (.var x) t₁).substGen x t₂))) :=
    (eqSubstGen x t₁ t₂ (.cmp .eq (.var x) t₁) trivial trivial).weakenNil
  have hnot1 : x ∉ t₁.genVars := by
    intro hm
    have hle : (t₁.genVars ∪ t₂.genVars).sup id + 1 ≤ (t₁.genVars ∪ t₂.genVars).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ hm)
    exact Nat.not_succ_le_self _ hle
  have ht1 : t₁.substGen x t₁ = t₁ := by
    cases t₁ with
    | ofInt _ => rfl
    | precomp _ => rfl
    | var y =>
      have hne : y ≠ x := fun heq ↦ hnot1 (heq ▸ Finset.mem_singleton_self y)
      exact GenTerm.substGen_var_ne hne (.var y)
  have ht2 : t₁.substGen x t₂ = t₁ := by
    cases t₁ with
    | ofInt _ => rfl
    | precomp _ => rfl
    | var y =>
      have hne : y ≠ x := fun heq ↦ hnot1 (heq ▸ Finset.mem_singleton_self y)
      exact GenTerm.substGen_var_ne hne t₂
  have hsub1 : (Formula₁.cmp .eq (.var x) t₁).substGen x t₁ = .cmp .eq t₁ t₁ := by
    change Formula₁.cmp .eq ((GenTerm.var x).substGen x t₁) (t₁.substGen x t₁) = _
    rw [ht1, GenTerm.substGen_var_self]
  have hsub2 : (Formula₁.cmp .eq (.var x) t₁).substGen x t₂ = .cmp .eq t₂ t₁ := by
    change Formula₁.cmp .eq ((GenTerm.var x).substGen x t₂) (t₁.substGen x t₂) = _
    rw [ht2, GenTerm.substGen_var_self]
  rw [hsub1, hsub2] at h1
  exact mp (mp h1 h) (eqRefl t₁).weakenNil

/-- Transitivity of equality in `HTA + Ax`. -/
theorem eqTrans {Γ : List (Formula₁ Sym)} {t₁ t₂ t₃ : GenTerm Sym}
    (h12 : ProvableHTA ord Ax Γ (.cmp .eq t₁ t₂))
    (h23 : ProvableHTA ord Ax Γ (.cmp .eq t₂ t₃)) :
    ProvableHTA ord Ax Γ (.cmp .eq t₁ t₃) := by
  let x : GenVar := (t₁.genVars ∪ t₂.genVars ∪ t₃.genVars).sup id + 1
  have hnot1 : x ∉ t₁.genVars := by
    intro hm
    have hle : (t₁.genVars ∪ t₂.genVars ∪ t₃.genVars).sup id + 1 ≤
        (t₁.genVars ∪ t₂.genVars ∪ t₃.genVars).sup id :=
      Finset.le_sup (f := id) (Finset.mem_union_left _ (Finset.mem_union_left _ hm))
    exact Nat.not_succ_le_self _ hle
  have ht1a : t₁.substGen x t₂ = t₁ := by
    cases t₁ with
    | ofInt _ | precomp _ => rfl
    | var y =>
      have hne : y ≠ x := fun heq ↦ hnot1 (heq ▸ Finset.mem_singleton_self y)
      exact GenTerm.substGen_var_ne hne t₂
  have ht1b : t₁.substGen x t₃ = t₁ := by
    cases t₁ with
    | ofInt _ | precomp _ => rfl
    | var y =>
      have hne : y ≠ x := fun heq ↦ hnot1 (heq ▸ Finset.mem_singleton_self y)
      exact GenTerm.substGen_var_ne hne t₃
  have hstep : ProvableHTA ord Ax Γ
      (.imp (.cmp .eq t₂ t₃)
        (.imp ((Formula₁.cmp .eq t₁ (.var x)).substGen x t₂)
          ((Formula₁.cmp .eq t₁ (.var x)).substGen x t₃))) :=
    (eqSubstGen x t₂ t₃ (.cmp .eq t₁ (.var x)) trivial trivial).weakenNil
  have hsub1 : (Formula₁.cmp .eq t₁ (.var x)).substGen x t₂ = .cmp .eq t₁ t₂ := by
    change Formula₁.cmp .eq (t₁.substGen x t₂) ((GenTerm.var x).substGen x t₂) = _
    rw [ht1a, GenTerm.substGen_var_self]
  have hsub2 : (Formula₁.cmp .eq t₁ (.var x)).substGen x t₃ = .cmp .eq t₁ t₃ := by
    change Formula₁.cmp .eq (t₁.substGen x t₃) ((GenTerm.var x).substGen x t₃) = _
    rw [ht1b, GenTerm.substGen_var_self]
  rw [hsub1, hsub2] at hstep
  exact mp (mp hstep h23) h12

end ProvableHTA

namespace EquivHTA

variable {ord : PrecomputedOrder Sym} {Ax : Set (Formula₁ Sym)}

theorem iff_provable {F G : Formula₁ Sym} :
    EquivHTA ord Ax F G ↔ ProvableHTA ord Ax [] (.iff F G) := Iff.rfl

theorem of_imps {F G : Formula₁ Sym}
    (h1 : ProvableHTA ord Ax [F] G) (h2 : ProvableHTA ord Ax [G] F) :
    EquivHTA ord Ax F G :=
  .andI (.impI h1) (.impI h2)

theorem refl (F : Formula₁ Sym) : EquivHTA ord Ax F F :=
  .andI (.impI (.ax F)) (.impI (.ax F))

theorem symm {F G : Formula₁ Sym} (h : EquivHTA ord Ax F G) : EquivHTA ord Ax G F :=
  .andI (ProvableHTA.andER h) (ProvableHTA.andEL h)

theorem trans {F G H : Formula₁ Sym}
    (h1 : EquivHTA ord Ax F G) (h2 : EquivHTA ord Ax G H) : EquivHTA ord Ax F H := by
  refine .andI (.impI ?_) (.impI ?_)
  · exact ProvableHTA.mp (ProvableHTA.andEL h2).weakenNil
      (ProvableHTA.mp (ProvableHTA.andEL h1).weakenNil (.ax F))
  · exact ProvableHTA.mp (ProvableHTA.andER h1).weakenNil
      (ProvableHTA.mp (ProvableHTA.andER h2).weakenNil (.ax H))

theorem imp_congr {F₁ F₂ G₁ G₂ : Formula₁ Sym}
    (hF : EquivHTA ord Ax F₁ F₂) (hG : EquivHTA ord Ax G₁ G₂) :
    EquivHTA ord Ax (.imp F₁ G₁) (.imp F₂ G₂) := by
  refine .andI (.impI (.impI ?_)) (.impI (.impI ?_))
  · have h1 := ProvableHTA.mp (ProvableHTA.andER hF).weakenNil
      (ProvableHTA.mem (Γ := [F₂, .imp F₁ G₁]) (F := F₂) (by simp))
    have h2 := ProvableHTA.mp
      (ProvableHTA.mem (Γ := [F₂, .imp F₁ G₁]) (F := .imp F₁ G₁) (by simp)) h1
    exact ProvableHTA.mp (ProvableHTA.andEL hG).weakenNil h2
  · have h1 := ProvableHTA.mp (ProvableHTA.andEL hF).weakenNil
      (ProvableHTA.mem (Γ := [F₁, .imp F₂ G₂]) (F := F₁) (by simp))
    have h2 := ProvableHTA.mp
      (ProvableHTA.mem (Γ := [F₁, .imp F₂ G₂]) (F := .imp F₂ G₂) (by simp)) h1
    exact ProvableHTA.mp (ProvableHTA.andER hG).weakenNil h2

theorem and_congr {F₁ F₂ G₁ G₂ : Formula₁ Sym}
    (hF : EquivHTA ord Ax F₁ F₂) (hG : EquivHTA ord Ax G₁ G₂) :
    EquivHTA ord Ax (.and F₁ G₁) (.and F₂ G₂) := by
  refine .andI (.impI (.andI ?_ ?_)) (.impI (.andI ?_ ?_))
  · exact ProvableHTA.mp (ProvableHTA.andEL hF).weakenNil (.andEL (.ax _))
  · exact ProvableHTA.mp (ProvableHTA.andEL hG).weakenNil (.andER (.ax _))
  · exact ProvableHTA.mp (ProvableHTA.andER hF).weakenNil (.andEL (.ax _))
  · exact ProvableHTA.mp (ProvableHTA.andER hG).weakenNil (.andER (.ax _))

end EquivHTA

end DeductiveSystemHTA

/-! ### Grounding Soundness of `HTA + Defs` (Lemma 5 / `\label{lemma-gr}`) -/

section GroundingSoundness

variable {Sym : Type} [DecidableEq Sym]

omit [DecidableEq Sym] in
private theorem provableHTInf_of_htValid {Ax : Set (InfFormula (ExtAtom Sym))}
    {F : InfFormula (ExtAtom Sym)}
    (h : ∀ H T : Set (ExtAtom Sym), H ⊆ T → HTSat H T F) :
    ProvableHTInf Ax [] F :=
  (provableHTInf_complete F h).mono_ax (Set.empty_subset Ax)

private theorem htSat_grEnv₁_cmp_iff (ord : PrecomputedOrder Sym)
    (H T : Set (ExtAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    HTSat H T (grEnv₁ ord ρg ρi (.cmp op t₁ t₂)) ↔
      evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) := by
  simp only [grEnv₁_cmp]
  split_ifs with h
  · simp [h]
  · simp [h]

private theorem classicalSat_grEnv₁_cmp_iff (ord : PrecomputedOrder Sym)
    (T : Set (ExtAtom Sym)) (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ)
    (op : CmpOp) (t₁ t₂ : GenTerm Sym) :
    ClassicalSat T (grEnv₁ ord ρg ρi (.cmp op t₁ t₂)) ↔
      evalCmp ord op (t₁.eval ρg ρi) (t₂.eval ρg ρi) := by
  rw [← htSat_self_iff_classicalSat]
  exact htSat_grEnv₁_cmp_iff ord T T ρg ρi op t₁ t₂

/-- Grounding soundness for `HTA + Ax`: if every axiom in `Ax` is a sentence over `σ₁` and
`Γ ⇒ F` is provable in `HTA + Ax`, then for every grounding assignment `(ρg, ρi)` the grounded
sequent `gr(Γ[ρ]) ⇒ gr(F[ρ])` is provable in `HT∞ + gr(Ax)`. -/
theorem provableHTA_ground (ord : PrecomputedOrder Sym) {Ax : Set (Formula₁ Sym)}
    (hAxSent : ∀ A ∈ Ax, A.IsSentence)
    {Γ : List (Formula₁ Sym)} {F : Formula₁ Sym}
    (h : ProvableHTA ord Ax Γ F) :
    ∀ (ρg : GenVar → PrecomputedTerm Sym) (ρi : IntVar → ℤ),
      ProvableHTInf (gr₁ ord '' Ax)
        (Γ.map (grEnv₁ ord ρg ρi)) (grEnv₁ ord ρg ρi F) := by
  induction h with
  | ax F =>
    intro ρg ρi
    exact .ax (grEnv₁ ord ρg ρi F)
  | extra hmem =>
    intro ρg ρi
    rw [List.map_nil, grEnv₁_eq_gr₁_of_isSentence ord ρg ρi (hAxSent _ hmem)]
    exact .extra ⟨_, hmem, rfl⟩
  | weaken _ hsub ih =>
    intro ρg ρi
    refine (ih ρg ρi).weaken fun G hG ↦ ?_
    obtain ⟨G₀, hG₀, rfl⟩ := List.mem_map.1 hG
    exact List.mem_map_of_mem (hsub G₀ hG₀)
  | topI Γ =>
    intro ρg ρi
    exact ProvableHTInf.topI _
  | botE F _ ih =>
    intro ρg ρi
    exact ProvableHTInf.botE _ (ih ρg ρi)
  | andI _ _ ih1 ih2 =>
    intro ρg ρi
    exact ProvableHTInf.binAndI (ih1 ρg ρi) (ih2 ρg ρi)
  | andEL _ ih =>
    intro ρg ρi
    exact ProvableHTInf.binAndEL (ih ρg ρi)
  | andER _ ih =>
    intro ρg ρi
    exact ProvableHTInf.binAndER (ih ρg ρi)
  | orIL G _ ih =>
    intro ρg ρi
    exact ProvableHTInf.binOrIL _ (ih ρg ρi)
  | orIR F _ ih =>
    intro ρg ρi
    exact ProvableHTInf.binOrIR _ (ih ρg ρi)
  | orE _ _ _ ih1 ih2 ih3 =>
    intro ρg ρi
    rw [List.map_append]
    exact ProvableHTInf.disjE (ih1 ρg ρi) fun ⟨b⟩ ↦ by
      cases b
      · exact ih2 ρg ρi
      · exact ih3 ρg ρi
  | impI _ ih =>
    intro ρg ρi
    exact .impI (ih ρg ρi)
  | impE _ _ ih1 ih2 =>
    intro ρg ρi
    rw [List.map_append]
    exact .impE (ih1 ρg ρi) (ih2 ρg ρi)
  | @forallGenI _ x _ hnot _ ih =>
    intro ρg ρi
    refine .conjI fun r ↦ ?_
    have hmap : List.map (grEnv₁ ord (Function.update ρg x r) ρi) _ =
        List.map (grEnv₁ ord ρg ρi) _ :=
      List.map_congr_left fun G hG ↦
        grEnv₁_congr ord
          (fun y hy ↦ Function.update_of_ne (fun (heq : y = x) ↦ hnot G hG (heq ▸ hy)) _ _)
          (fun _ _ ↦ rfl)
    have hstep := ih (Function.update ρg x r) ρi
    rwa [hmap] at hstep
  | forallGenE s hsub _ ih =>
    intro ρg ρi
    rw [grEnv₁_substGen ord ρg ρi _ s hsub]
    exact .conjE (s.eval ρg ρi) (ih ρg ρi)
  | existsGenI s hsub _ ih =>
    intro ρg ρi
    have hstep := ih ρg ρi
    rw [grEnv₁_substGen ord ρg ρi _ s hsub] at hstep
    exact .disjI (s.eval ρg ρi) hstep
  | @existsGenE _ _ x _ _ hΔ hG _ _ ih1 ih2 =>
    intro ρg ρi
    rw [List.map_append]
    refine .disjE (ih1 ρg ρi) fun r ↦ ?_
    have hstep := ih2 (Function.update ρg x r) ρi
    have hmapΔ : List.map (grEnv₁ ord (Function.update ρg x r) ρi) _ =
        List.map (grEnv₁ ord ρg ρi) _ :=
      List.map_congr_left fun H hH ↦
        grEnv₁_congr ord
          (fun y hy ↦ Function.update_of_ne (fun (heq : y = x) ↦ hΔ H hH (heq ▸ hy)) _ _)
          (fun _ _ ↦ rfl)
    have hmapG : grEnv₁ ord (Function.update ρg x r) ρi _ = grEnv₁ ord ρg ρi _ :=
      grEnv₁_congr ord
        (fun y hy ↦ Function.update_of_ne (fun (heq : y = x) ↦ hG (heq ▸ hy)) _ _)
        (fun _ _ ↦ rfl)
    rw [List.map_cons, hmapΔ, hmapG] at hstep
    exact hstep
  | @forallIntI _ i _ hnot _ ih =>
    intro ρg ρi
    refine .conjI fun n ↦ ?_
    have hmap : List.map (grEnv₁ ord ρg (Function.update ρi i n)) _ =
        List.map (grEnv₁ ord ρg ρi) _ :=
      List.map_congr_left fun G hG ↦
        grEnv₁_congr ord (fun _ _ ↦ rfl)
          (fun j hj ↦ Function.update_of_ne (fun (heq : j = i) ↦ hnot G hG (heq ▸ hj)) _ _)
    have hstep := ih ρg (Function.update ρi i n)
    rwa [hmap] at hstep
  | forallIntE s hsub _ ih =>
    intro ρg ρi
    rw [grEnv₁_substInt ord ρg ρi _ s hsub]
    exact .conjE (s.eval ρi) (ih ρg ρi)
  | existsIntI s hsub _ ih =>
    intro ρg ρi
    have hstep := ih ρg ρi
    rw [grEnv₁_substInt ord ρg ρi _ s hsub] at hstep
    exact .disjI (s.eval ρi) hstep
  | @existsIntE _ _ i _ _ hΔ hG _ _ ih1 ih2 =>
    intro ρg ρi
    rw [List.map_append]
    refine .disjE (ih1 ρg ρi) fun n ↦ ?_
    have hstep := ih2 ρg (Function.update ρi i n)
    have hmapΔ : List.map (grEnv₁ ord ρg (Function.update ρi i n)) _ =
        List.map (grEnv₁ ord ρg ρi) _ :=
      List.map_congr_left fun H hH ↦
        grEnv₁_congr ord (fun _ _ ↦ rfl)
          (fun j hj ↦ Function.update_of_ne (fun (heq : j = i) ↦ hΔ H hH (heq ▸ hj)) _ _)
    have hmapG : grEnv₁ ord ρg (Function.update ρi i n) _ = grEnv₁ ord ρg ρi _ :=
      grEnv₁_congr ord (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (heq : j = i) ↦ hG (heq ▸ hj)) _ _)
    rw [List.map_cons, hmapΔ, hmapG] at hstep
    exact hstep
  | hosoi F G =>
    intro ρg ρi
    exact .hosoi _ _
  | sqhtGen x F G hxG =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    classical
    have hGeq : ∀ r, grEnv₁ ord (Function.update ρg x r) ρi G = grEnv₁ ord ρg ρi G := fun r ↦
      grEnv₁_congr ord
        (fun y hy ↦ Function.update_of_ne (fun (heq : y = x) ↦ hxG (heq ▸ hy)) _ _)
        (fun _ _ ↦ rfl)
    simp only [grEnv₁_imp, grEnv₁_forallGen, grEnv₁_or, htSat_imp, htSat_conj, htSat_binOr,
      classicalSat_conj, classicalSat_binOr, hGeq]
    constructor
    · intro h
      by_cases hG : HTSat H T (grEnv₁ ord ρg ρi G)
      · exact Or.inr hG
      · exact Or.inl fun r ↦ (h r).resolve_right hG
    · intro h
      by_cases hG : ClassicalSat T (grEnv₁ ord ρg ρi G)
      · exact Or.inr hG
      · exact Or.inl fun r ↦ (h r).resolve_right hG
  | sqhtInt i F G hiG =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    classical
    have hGeq : ∀ n, grEnv₁ ord ρg (Function.update ρi i n) G = grEnv₁ ord ρg ρi G := fun n ↦
      grEnv₁_congr ord (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (heq : j = i) ↦ hiG (heq ▸ hj)) _ _)
    simp only [grEnv₁_imp, grEnv₁_forallInt, grEnv₁_or, htSat_imp, htSat_conj, htSat_binOr,
      classicalSat_conj, classicalSat_binOr, hGeq]
    constructor
    · intro h
      by_cases hG : HTSat H T (grEnv₁ ord ρg ρi G)
      · exact Or.inr hG
      · exact Or.inl fun n ↦ (h n).resolve_right hG
    · intro h
      by_cases hG : ClassicalSat T (grEnv₁ ord ρg ρi G)
      · exact Or.inr hG
      · exact Or.inl fun n ↦ (h n).resolve_right hG
  | decCmp op t₁ t₂ =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T hHT ↦ ?_
    simp only [grEnv₁_or, grEnv₁_neg, htSat_binOr, htSat_neg_iff hHT,
      htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff]
    exact em _
  | eqRefl t =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    rfl
  | eqSubstGen x t₁ t₂ F hsub1 hsub2 =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_imp, htSat_imp, classicalSat_imp, htSat_grEnv₁_cmp_iff,
      classicalSat_grEnv₁_cmp_iff, evalCmp_eq,
      grEnv₁_substGen ord ρg ρi x t₁ hsub1, grEnv₁_substGen ord ρg ρi x t₂ hsub2]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · rw [heq]; exact ⟨id, id⟩
    · rw [heq]; exact id
  | eqSubstInt i s₁ s₂ F hsub1 hsub2 =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_imp, htSat_imp, classicalSat_imp, htSat_grEnv₁_cmp_iff,
      classicalSat_grEnv₁_cmp_iff, evalCmp_eq,
      grEnv₁_substInt ord ρg ρi i s₁ hsub1, grEnv₁_substInt ord ρg ρi i s₂ hsub2,
      GenTerm.eval_ofInt]
    refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
    · have hinj : s₁.eval ρi = s₂.eval ρi := PrecomputedTerm.num.inj heq
      rw [hinj]; exact ⟨id, id⟩
    · have hinj : s₁.eval ρi = s₂.eval ρi := PrecomputedTerm.num.inj heq
      rw [hinj]; exact id
  | cmpNeDef t₁ t₂ =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T hHT ↦ ?_
    rw [grEnv₁_iff, htSat_iff_iff, grEnv₁_neg, htSat_neg_iff hHT, classicalSat_neg]
    simp only [htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff, evalCmp_ne, evalCmp_eq, and_self]
  | cmpLeDef t₁ t₂ =>
    intro ρg ρi
    let _ := ord.toLinearOrder
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [grEnv₁_iff, htSat_iff_iff, grEnv₁_or, htSat_binOr, classicalSat_binOr]
    simp only [htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff, evalCmp_le, evalCmp_lt,
      evalCmp_eq, and_self]
    exact le_iff_lt_or_eq
  | cmpGtDef t₁ t₂ =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [grEnv₁_iff, htSat_iff_iff]
    simp only [htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff, evalCmp_gt, evalCmp_lt, and_self]
  | cmpGeDef t₁ t₂ =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [grEnv₁_iff, htSat_iff_iff]
    simp only [htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff, evalCmp_ge, evalCmp_le, and_self]
  | ltIrrefl t =>
    intro ρg ρi
    let _ := ord.toLinearOrder
    refine provableHTInf_of_htValid fun H T hHT ↦ ?_
    rw [grEnv₁_neg, htSat_neg_iff hHT, classicalSat_grEnv₁_cmp_iff]
    exact lt_irrefl _
  | ltTrans t₁ t₂ t₃ =>
    intro ρg ρi
    let _ := ord.toLinearOrder
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_imp, grEnv₁_and, htSat_imp, htSat_binAnd, classicalSat_binAnd,
      htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff, evalCmp_lt, and_self]
    exact fun ⟨h1, h2⟩ ↦ lt_trans h1 h2
  | ltTrichotomy t₁ t₂ =>
    intro ρg ρi
    let _ := ord.toLinearOrder
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_or, htSat_binOr, htSat_grEnv₁_cmp_iff, evalCmp_lt, evalCmp_eq]
    exact lt_trichotomy _ _
  | infLe t =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact ord.inf_le _
  | leSup t =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact ord.le_sup _
  | precompCmpTrue op r₁ r₂ hcmp =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact hcmp
  | precompCmpFalse op r₁ r₂ hncmp =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T hHT ↦ ?_
    rw [grEnv₁_neg, htSat_neg_iff hHT, classicalSat_grEnv₁_cmp_iff]
    exact hncmp
  | numContiguous s₁ s₂ t k hk =>
    intro ρg ρi
    let _ := ord.toLinearOrder
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    have hteq : ∀ n : ℤ, t.eval ρg (Function.update ρi k n) = t.eval ρg ρi := fun n ↦
      GenTerm.eval_congr (fun _ _ ↦ rfl)
        (fun j hj ↦ Function.update_of_ne (fun (hjk : j = k) ↦ hk (hjk ▸ hj)) _ _)
    simp only [grEnv₁_imp, grEnv₁_and, grEnv₁_existsInt, htSat_imp, htSat_binAnd, htSat_disj,
      classicalSat_binAnd, classicalSat_disj, htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff,
      evalCmp_lt, evalCmp_eq, GenTerm.eval_ofInt, IntTerm.eval_var, Function.update_self, hteq,
      and_self]
    rintro ⟨h1, h2⟩
    exact ord.num_contiguous (s₁.eval ρi) (s₂.eval ρi) (t.eval ρg ρi) (le_of_lt h1) (le_of_lt h2)
  | intAddEval m n =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]; rfl
  | intSubEval m n =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]; rfl
  | intMulEval m n =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]; rfl
  | intNumEqPrecomp n =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]; rfl
  | intAddAssoc a b c =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (add_assoc _ _ _)
  | intAddComm a b =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (add_comm _ _)
  | intAddZero a =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (add_zero _)
  | intSubDef a b =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (sub_add_cancel _ _)
  | intMulAssoc a b c =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (mul_assoc _ _ _)
  | intMulComm a b =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (mul_comm _ _)
  | intMulOne a =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (mul_one _)
  | intLeftDistrib a b c =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    rw [htSat_grEnv₁_cmp_iff]
    exact congrArg PrecomputedTerm.num (mul_add _ _ _)
  | intAddLtAdd a b c =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_imp, htSat_imp, htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff,
      evalCmp_lt, GenTerm.eval_ofInt, IntTerm.eval_add, ord.num_lt_num_iff, and_self]
    exact fun h ↦ by omega
  | intMulPos a b =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_imp, grEnv₁_and, htSat_imp, htSat_binAnd, classicalSat_binAnd,
      htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff, evalCmp_lt, GenTerm.eval_ofInt,
      IntTerm.eval_num, IntTerm.eval_mul, ord.num_lt_num_iff, and_self]
    exact fun ⟨ha, hb⟩ ↦ Int.mul_pos ha hb
  | intDiscrete a b =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    simp only [grEnv₁_iff, htSat_iff_iff, htSat_grEnv₁_cmp_iff, classicalSat_grEnv₁_cmp_iff,
      evalCmp_lt, evalCmp_le, GenTerm.eval_ofInt, IntTerm.eval_add, IntTerm.eval_num,
      ord.num_lt_num_iff, ord.num_le_num_iff, and_self]
    omega
  | intInduction i F hsub0 hsub1 =>
    intro ρg ρi
    refine provableHTInf_of_htValid fun H T _ ↦ ?_
    have hstepEq : ∀ k : ℤ,
        grEnv₁ ord ρg (Function.update ρi i k) (F.substInt i (.add (.var i) (.num 1))) =
          grEnv₁ ord ρg (Function.update ρi i (k + 1)) F := by
      intro k
      rw [grEnv₁_substInt ord ρg (Function.update ρi i k) i (.add (.var i) (.num 1)) hsub1]
      simp only [IntTerm.eval_add, IntTerm.eval_var, IntTerm.eval_num, Function.update_self,
        Function.update_idem]
    have h0Eq : grEnv₁ ord ρg ρi (F.substInt i (.num 0)) =
        grEnv₁ ord ρg (Function.update ρi i 0) F := by
      rw [grEnv₁_substInt ord ρg ρi i (.num 0) hsub0]
      rfl
    simp only [grEnv₁_imp, grEnv₁_and, grEnv₁_forallInt, htSat_imp, htSat_binAnd, htSat_conj,
      classicalSat_binAnd, classicalSat_conj, classicalSat_imp, htSat_grEnv₁_cmp_iff,
      classicalSat_grEnv₁_cmp_iff, evalCmp_ge, GenTerm.eval_ofInt, IntTerm.eval_var,
      IntTerm.eval_num, Function.update_self, ord.num_le_num_iff, h0Eq, hstepEq]
    constructor
    · rintro ⟨hbase, hstep⟩ k
      have hclass : ∀ n : ℕ, ClassicalSat T (grEnv₁ ord ρg (Function.update ρi i n) F) := by
        intro n
        induction n with
        | zero => exact htSat_imp_classicalSat (by assumption) _ hbase
        | succ m ihm =>
          have hTstep := (hstep (m : ℤ)).2 ⟨Int.natCast_nonneg m, ihm⟩
          simpa only [Nat.cast_succ] using hTstep
      have hhere : ∀ n : ℕ, HTSat H T (grEnv₁ ord ρg (Function.update ρi i n) F) := by
        intro n
        induction n with
        | zero => exact hbase
        | succ m ihm =>
          have hHstep := (hstep (m : ℤ)).1 ⟨Int.natCast_nonneg m, ihm⟩
          simpa only [Nat.cast_succ] using hHstep
      refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
      · have heq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
        rw [← heq]; exact hhere k.toNat
      · have heq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
        rw [← heq]; exact hclass k.toNat
    · rintro ⟨hbase, hstep⟩ k hk
      have hclass : ∀ n : ℕ, ClassicalSat T (grEnv₁ ord ρg (Function.update ρi i n) F) := by
        intro n
        induction n with
        | zero => exact hbase
        | succ m ihm =>
          have hTstep := hstep (m : ℤ) ⟨Int.natCast_nonneg m, ihm⟩
          simpa only [Nat.cast_succ] using hTstep
      have heq : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
      rw [← heq]; exact hclass k.toNat

/-- Lemma 5 (`\label{lemma-gr}`, `main.tex:1094-1097`): if a formula (in particular, a sentence)
`F` over signature `σ₁` is provable in `HTA + Defs`, then `gr(F)` is provable in
`HT∞ + gr(Defs)`. -/
theorem lemma_gr (ord : PrecomputedOrder Sym) {F : Formula₁ Sym}
    (h : ProvableHTA ord (Defs ord) [] F) :
    ProvableHTInf (grDefs ord) [] (gr₁ ord F) := by
  exact provableHTA_ground ord (fun _ hA ↦ isSentence_of_mem_Defs ord hA) h
    (fun _ ↦ .inf) (fun _ ↦ 0)

/-- Grounding soundness for formula equivalence in `HTA + Defs`. -/
theorem equivHTA_imp_equivHTInf (ord : PrecomputedOrder Sym) {F₁ F₂ : Formula₁ Sym}
    (h : EquivHTA ord (Defs ord) F₁ F₂) :
    EquivHTInf (grDefs ord) (gr₁ ord F₁) (gr₁ ord F₂) :=
  EquivHTInf.of_provable (lemma_gr ord h)

end GroundingSoundness

end Papers.arxiv_2205_07783

end
