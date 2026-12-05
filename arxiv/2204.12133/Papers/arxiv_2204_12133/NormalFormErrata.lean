module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Răzvan Diaconescu, "Non-determinsitic
   algebraic rewriting as adjunction", arXiv:2204.12133v1, https://arxiv.org/abs/2204.12133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12133.Completeness

/-!
# Section 5 Counterexamples for Conditional Equations in `E₀` or `E₁`

Counterexamples showing that the normal-form quotient isomorphisms `N_E ≅ 0_E` and
`N_{E₁ / E₀} ≅ 0_{E₀ ∪ E₁}` and the operational–denotational `POA` isomorphism `\eqref{poa-comp}`
in Section 5 of Răzvan Diaconescu, *Non-deterministic Algebraic Rewriting as Adjunction*
(`arXiv:2204.12133v1`), fail under the paper's standing convention (`RewAdj.tex:546-548`) unless
equations in both `E₀` and `E₁` are explicitly restricted to be unconditional:

1. Conditional `E₁ = {a = b, (a = b) ⇒ (c = d)}` on `termAlgebra` (with `E₀ = ∅`): `eqStep E₁` is
   convergent, yet `N_{E₁}` has three elements and fails `(a = b) ⇒ (c = d)`, so `0_{E₁} ≇ N_{E₁}`.
2. Conditional `E₁ = {a = b, (a = b) ⇒ (c = d)}` with `E₀ = ∅`, `Γ = ∅`: all convergence,
   coherence, constant-premise, no-junk, and no-confusion hypotheses hold, yet
   `0_{∅ ∪ E₁} ≇ N_{E₁ / ∅}` as `MSA` algebras and as `POA` models.
3. Conditional `E₀ = {(a = b) ⇒ (c = d)}` with unconditional `E₁ = {a = b}` and `Γ = ∅`: all
   convergence, coherence, constant-premise, no-junk, and no-confusion hypotheses hold, yet
   `0_{E₀ ∪ E₁} ≇ N_{E₁ / E₀}` as `MSA` algebras and as `POA` models.

## Main declarations

- `Papers.arxiv_2204_12133.NfErrOp`, `Papers.arxiv_2204_12133.nfErrSig`,
  `Papers.arxiv_2204_12133.nfErrEqAB`, `Papers.arxiv_2204_12133.nfErrCondEq`,
  `Papers.arxiv_2204_12133.nfErrCondE1`, `Papers.arxiv_2204_12133.nfErrCondE0`,
  `Papers.arxiv_2204_12133.nfErrUncondE1`
- `Papers.arxiv_2204_12133.nfErrCondE1_term_isTerminating`,
  `Papers.arxiv_2204_12133.nfErrCondE1_term_isConfluent`,
  `Papers.arxiv_2204_12133.nfErrCondE1_term_not_models`,
  `Papers.arxiv_2204_12133.nfErrCondE1_term_isEmpty_msHom`,
  `Papers.arxiv_2204_12133.nfErrCondE1_term_isEmpty_msIso`
- `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_isTerminating`,
  `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_isConfluent`,
  `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_isCoherent`,
  `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_not_models`,
  `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_isEmpty_msHom`,
  `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_isEmpty_msIso`,
  `Papers.arxiv_2204_12133.nfErrCondE1_emptyE0_isEmpty_poaIso`
- `Papers.arxiv_2204_12133.nfErrUncondE1_isUnconditional`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_isTerminating`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_isConfluent`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_isCoherent`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_not_models`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_isEmpty_msHom`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_isEmpty_msIso`,
  `Papers.arxiv_2204_12133.nfErrUncondE1_condE0_isEmpty_poaIso`

## Source correspondence

- `RewAdj.tex` (`arXiv:2204.12133v1`), Section 2 (lines 546–548)
  and Section 5 (lines 1839–1844, 1916–1943, 2001–2025, 2391–2426).

## Formalization Notes

See `README.md#formalization-notes` item 6.
-/

@[expose] public section

namespace Papers.arxiv_2204_12133

open ManySortedAlgebra

/-! ### 1. Four-Constant Signature and Conditional vs Unconditional Equations -/

/-- Four constants `a, b, c, d` on a single system sort (`D = ∅`, `S = {()}`). -/
inductive NfErrOp : List (PEmpty ⊕ Unit) → PEmpty ⊕ Unit → Type where
  /-- Constant `a : → ()`. -/ | a : NfErrOp [] (.inr ())
  /-- Constant `b : → ()`. -/ | b : NfErrOp [] (.inr ())
  /-- Constant `c : → ()`. -/ | c : NfErrOp [] (.inr ())
  /-- Constant `d : → ()`. -/ | d : NfErrOp [] (.inr ())
  deriving DecidableEq

/-- Four-constant single-system-sort `POA` signature for Section 5 counterexamples. -/
@[reducible] def nfErrSig : POASignature.{0} := ⟨PEmpty, Unit, NfErrOp⟩

/-- Empty variable family over `nfErrSig`. -/
abbrev NfErrEmptyVars : PEmpty ⊕ Unit → Type := fun _ ↦ PEmpty

/-- Ground term `a` over `nfErrSig.toMS`. -/
abbrev nfErrA : GroundTerm nfErrSig.toMS (.inr ()) := .app NfErrOp.a .nil
/-- Ground term `b` over `nfErrSig.toMS`. -/
abbrev nfErrB : GroundTerm nfErrSig.toMS (.inr ()) := .app NfErrOp.b .nil
/-- Ground term `c` over `nfErrSig.toMS`. -/
abbrev nfErrC : GroundTerm nfErrSig.toMS (.inr ()) := .app NfErrOp.c .nil
/-- Ground term `d` over `nfErrSig.toMS`. -/
abbrev nfErrD : GroundTerm nfErrSig.toMS (.inr ()) := .app NfErrOp.d .nil

/-- Unconditional equation `a = b` over `nfErrSig.toMS`. -/
@[reducible] def nfErrEqAB : CondEq nfErrSig.toMS where
  vars := NfErrEmptyVars
  premises := []
  sort := .inr ()
  lhs := .app (nfErrSig.toMS.injOp NfErrOp.a) .nil
  rhs := .app (nfErrSig.toMS.injOp NfErrOp.b) .nil

/-- Conditional equation `(a = b) ⇒ (c = d)` over `nfErrSig.toMS`. -/
@[reducible] def nfErrCondEq : CondEq nfErrSig.toMS where
  vars := NfErrEmptyVars
  premises := [⟨.inr (),
    .app (nfErrSig.toMS.injOp NfErrOp.a) .nil,
    .app (nfErrSig.toMS.injOp NfErrOp.b) .nil⟩]
  sort := .inr ()
  lhs := .app (nfErrSig.toMS.injOp NfErrOp.c) .nil
  rhs := .app (nfErrSig.toMS.injOp NfErrOp.d) .nil

/-- Conditional equation set `E₁ = {a = b, (a = b) ⇒ (c = d)}`. -/
def nfErrCondE1 : Set (CondEq nfErrSig.toMS) := {nfErrEqAB, nfErrCondEq}

/-- Conditional base axiom set `E₀ = {(a = b) ⇒ (c = d)}`. -/
def nfErrCondE0 : Set (CondEq nfErrSig.toMS) := {nfErrCondEq}

/-- Unconditional rewrite set `E₁ = {a = b}`. -/
def nfErrUncondE1 : Set (CondEq nfErrSig.toMS) := {nfErrEqAB}

/-- Every equation in `nfErrUncondE1` is unconditional. -/
theorem nfErrUncondE1_isUnconditional : ∀ e ∈ nfErrUncondE1, e.IsUnconditional := by
  rintro e rfl; rfl

/-- Every equation in the empty set over `nfErrSig.toMS` is vacuously unconditional. -/
theorem nfErrEmptyE0_isUnconditional :
    ∀ e ∈ (∅ : Set (CondEq nfErrSig.toMS)), e.IsUnconditional :=
  fun _ h ↦ False.elim h

/-! ### 2. Distinguishing Four-Element Model and Generic Characterization on `B` -/

@[reducible] private def nfErrFourAlg : MSAlgebra.{0, 0} nfErrSig.toMS where
  carrier | .inl e => PEmpty.elim e | .inr () => Fin 4
  op {w s} f args := match w, s, f, args with
    | _, _, .a, .nil => 0
    | _, _, .b, .nil => 1
    | _, _, .c, .nil => 2
    | _, _, .d, .nil => 3

private lemma nfErrFourAlg_models_condEq : nfErrCondEq.HoldsIn nfErrFourAlg := by
  intro θ hprem
  have hab := hprem ⟨.inr (),
    .app (nfErrSig.toMS.injOp NfErrOp.a) .nil,
    .app (nfErrSig.toMS.injOp NfErrOp.b) .nil⟩ (List.mem_singleton.mpr rfl)
  change (0 : Fin 4) = 1 at hab
  exact absurd hab (by decide)

private lemma nfErr_algContext_heq {B : MSAlgebra.{0, 0} nfErrSig.toMS} {hole : PEmpty ⊕ Unit} :
    ∀ {out : PEmpty ⊕ Unit} (c : AlgContext nfErrSig.toMS B hole out) (b : B.carrier hole),
      hole = out ∧ HEq (c.eval b) b
  | _, .hole, _ => ⟨rfl, HEq.rfl⟩
  | _, .step (w₁ := w₁) f _ _ _, _ => by cases w₁ <;> cases f

private lemma nfErr_algContext_eval {B : MSAlgebra.{0, 0} nfErrSig.toMS}
    (c : AlgContext nfErrSig.toMS B (.inr ()) (.inr ())) (b : B.carrier (.inr ())) :
    c.eval b = b :=
  eq_of_heq (nfErr_algContext_heq c b).2

private lemma nfErr_op_inj_of_models {E₀ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg) {f₁ f₂ : NfErrOp [] (.inr ())}
    (h : (initialAlgebra E₀).op f₁ .nil = (initialAlgebra E₀).op f₂ .nil) : f₁ = f₂ := by
  have heq : EqCon E₀ (.inr ()) (.app f₁ .nil) (.app f₂ .nil) :=
    (initialAlgebra_mk_eq_iff E₀).mp h
  have hs := eqCon_sound hMod heq
  cases f₁ <;> cases f₂ <;> first | rfl | exact absurd hs (by decide)

private lemma nfErr_eqStep_iff {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg)
    (hE₁ : E₁ = nfErrCondE1 ∨ E₁ = nfErrUncondE1)
    {x y : (initialAlgebra E₀).carrier (.inr ())} :
    eqStep E₁ (initialAlgebra E₀) (.inr ()) x y ↔
      x = (initialAlgebra E₀).op NfErrOp.a .nil ∧
      y = (initialAlgebra E₀).op NfErrOp.b .nil := by
  let B := initialAlgebra E₀
  constructor
  · rintro ⟨e, he, θ, c, hprem, rfl, rfl⟩
    have hcases : e = nfErrEqAB ∨ e = nfErrCondEq := by
      rcases hE₁ with rfl | rfl
      · exact he
      · exact Or.inl he
    rcases hcases with rfl | rfl
    · exact ⟨nfErr_algContext_eval c _, nfErr_algContext_eval c _⟩
    · have hab := hprem ⟨.inr (),
        .app (nfErrSig.toMS.injOp NfErrOp.a) .nil,
        .app (nfErrSig.toMS.injOp NfErrOp.b) .nil⟩ (List.mem_singleton.mpr rfl)
      change B.op NfErrOp.a .nil = B.op NfErrOp.b .nil at hab
      exact absurd (nfErr_op_inj_of_models hMod hab) (by decide)
  · rintro ⟨rfl, rfl⟩
    have heab : nfErrEqAB ∈ E₁ := by
      rcases hE₁ with rfl | rfl
      · exact Or.inl rfl
      · exact rfl
    exact ⟨nfErrEqAB, heab, fun _ e ↦ PEmpty.elim e, .hole,
      fun _ ha ↦ False.elim (List.not_mem_nil ha), rfl, rfl⟩

private lemma nfErr_isTerminating {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg)
    (hE₁ : E₁ = nfErrCondE1 ∨ E₁ = nfErrUncondE1) :
    IsTerminating E₁ (initialAlgebra E₀) := by
  classical
  let B := initialAlgebra E₀
  intro u
  rcases u with e | ⟨⟩
  · exact PEmpty.elim e
  · let m : B.carrier (.inr ()) → ℕ := fun x ↦ if x = B.op NfErrOp.a .nil then 1 else 0
    refine Subrelation.wf (fun {y x} h ↦ ?_) (InvImage.wf m Nat.lt_wfRel.wf)
    obtain ⟨rfl, rfl⟩ := (nfErr_eqStep_iff hMod hE₁).mp h
    have hba : B.op NfErrOp.b .nil ≠ B.op NfErrOp.a .nil := fun hab ↦
      absurd (nfErr_op_inj_of_models hMod hab) (by decide)
    change m (B.op NfErrOp.b .nil) < m (B.op NfErrOp.a .nil)
    simp [m, hba]

private lemma nfErr_isConfluent {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg)
    (hE₁ : E₁ = nfErrCondE1 ∨ E₁ = nfErrUncondE1)
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    IsConfluent E₁ (initialAlgebra E₀) := by
  refine hTerm.isConfluent_of_isLocallyConfluent fun u a b c hab hac ↦ ?_
  rcases u with e | ⟨⟩
  · exact PEmpty.elim e
  · obtain ⟨_, rfl⟩ := (nfErr_eqStep_iff hMod hE₁).mp hab
    obtain ⟨_, rfl⟩ := (nfErr_eqStep_iff hMod hE₁).mp hac
    exact ⟨_, .refl, .refl⟩

private lemma nfErr_not_isNormalForm_eq {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg)
    (hE₁ : E₁ = nfErrCondE1 ∨ E₁ = nfErrUncondE1)
    {f : NfErrOp [] (.inr ())} (hf : f ≠ NfErrOp.a) :
    IsNormalForm E₁ (initialAlgebra E₀) (.inr ()) ((initialAlgebra E₀).op f .nil) := by
  intro y hy
  obtain ⟨hx, _⟩ := (nfErr_eqStep_iff hMod hE₁).mp hy
  exact hf (nfErr_op_inj_of_models hMod hx)

private lemma nfErr_not_models_condEq {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg)
    (hE₁ : E₁ = nfErrCondE1 ∨ E₁ = nfErrUncondE1)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    ¬ nfErrCondEq.HoldsIn (eqNFAlgebra E₁ hTerm).toMS := by
  let B := initialAlgebra E₀
  let N := eqNFAlgebra E₁ hTerm
  have hb_nf : IsNormalForm E₁ B (.inr ()) (B.op NfErrOp.b .nil) :=
    nfErr_not_isNormalForm_eq hMod hE₁ (by decide)
  have hc_nf : IsNormalForm E₁ B (.inr ()) (B.op NfErrOp.c .nil) :=
    nfErr_not_isNormalForm_eq hMod hE₁ (by decide)
  have hd_nf : IsNormalForm E₁ B (.inr ()) (B.op NfErrOp.d .nil) :=
    nfErr_not_isNormalForm_eq hMod hE₁ (by decide)
  have ha_step : eqRewRel E₁ B (.inr ()) (B.op NfErrOp.a .nil) (B.op NfErrOp.b .nil) :=
    .single ((nfErr_eqStep_iff hMod hE₁).mpr ⟨rfl, rfl⟩)
  have hNa : N.toMS.op NfErrOp.a .nil = ⟨B.op NfErrOp.b .nil, hb_nf⟩ := by
    change normalFormOf hTerm (.inr ()) (B.op NfErrOp.a .nil) = ⟨B.op NfErrOp.b .nil, hb_nf⟩
    exact normalFormOf_unique hConf hTerm ha_step hb_nf
  have hNb : N.toMS.op NfErrOp.b .nil = ⟨B.op NfErrOp.b .nil, hb_nf⟩ :=
    normalFormOf_eq_self hTerm hb_nf
  have hNc : N.toMS.op NfErrOp.c .nil = ⟨B.op NfErrOp.c .nil, hc_nf⟩ :=
    normalFormOf_eq_self hTerm hc_nf
  have hNd : N.toMS.op NfErrOp.d .nil = ⟨B.op NfErrOp.d .nil, hd_nf⟩ :=
    normalFormOf_eq_self hTerm hd_nf
  intro hholds
  have hconcl := hholds (fun _ e ↦ PEmpty.elim e) (fun a ha ↦ by
    cases List.mem_singleton.mp ha
    change N.toMS.op NfErrOp.a .nil = N.toMS.op NfErrOp.b .nil
    rw [hNa, hNb])
  change N.toMS.op NfErrOp.c .nil = N.toMS.op NfErrOp.d .nil at hconcl
  rw [hNc, hNd] at hconcl
  have hcd : B.op NfErrOp.c .nil = B.op NfErrOp.d .nil := congrArg Subtype.val hconcl
  exact absurd (nfErr_op_inj_of_models hMod hcd) (by decide)

private lemma nfErr_isEmpty_msHom {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hMod : ∀ e ∈ E₀, e.HoldsIn nfErrFourAlg)
    (hE₁ : E₁ = nfErrCondE1 ∨ E₁ = nfErrUncondE1)
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀))
    (hAB : nfErrEqAB ∈ E₀ ∪ E₁) (hCond : nfErrCondEq ∈ E₀ ∪ E₁) :
    IsEmpty (MSHom (initialAlgebra (E₀ ∪ E₁)) (eqNFAlgebra E₁ hTerm).toMS) := by
  let I := initialAlgebra (E₀ ∪ E₁)
  let N := eqNFAlgebra E₁ hTerm
  have hI_ab : I.op NfErrOp.a .nil = I.op NfErrOp.b .nil :=
    initialAlgebra_models_condEq (E₀ ∪ E₁) nfErrEqAB hAB (fun _ e ↦ PEmpty.elim e)
      (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hI_cd : I.op NfErrOp.c .nil = I.op NfErrOp.d .nil :=
    initialAlgebra_models_condEq (E₀ ∪ E₁) nfErrCondEq hCond (fun _ e ↦ PEmpty.elim e)
      (fun a ha ↦ by cases List.mem_singleton.mp ha; exact hI_ab)
  refine ⟨fun h ↦ ?_⟩
  have hN_cd : N.toMS.op NfErrOp.c .nil = N.toMS.op NfErrOp.d .nil := by
    have hc := h.map_op NfErrOp.c .nil
    have hd := h.map_op NfErrOp.d .nil
    change h (.inr ()) (I.op NfErrOp.c .nil) = N.toMS.op NfErrOp.c .nil at hc
    change h (.inr ()) (I.op NfErrOp.d .nil) = N.toMS.op NfErrOp.d .nil at hd
    rw [← hc, ← hd, hI_cd]
  apply nfErr_not_models_condEq hMod hE₁ hConf hTerm
  intro _ _
  exact hN_cd

private lemma nfErr_isEmpty_poaIso {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    {hConf : IsConfluent E₁ (initialAlgebra E₀)}
    {hTerm : IsTerminating E₁ (initialAlgebra E₀)}
    (hEmpty : IsEmpty (MSIso (initialAlgebra (E₀ ∪ E₁)) (eqNFAlgebra E₁ hTerm).toMS))
    (hCoh : IsCoherent (∅ : Set (CondTrans nfErrSig)) (eqNFHom hConf hTerm)) :
    IsEmpty (POAIso (rewPOA (∅ : Set (CondTrans nfErrSig)) (initialAlgebra (E₀ ∪ E₁)))
      (compRewPOA (∅ : Set (CondTrans nfErrSig)) hConf hTerm hCoh)) :=
  ⟨fun p ↦ hEmpty.false p.toMS⟩

private lemma nfErr_emptyGamma_props {E₀ E₁ : Set (CondEq nfErrSig.toMS)}
    (hConf : IsConfluent E₁ (initialAlgebra E₀))
    (hTerm : IsTerminating E₁ (initialAlgebra E₀)) :
    IsCoherent (∅ : Set (CondTrans nfErrSig)) (eqNFHom hConf hTerm) ∧
    HasConstPremises (∅ : Set (CondTrans nfErrSig)) (eqNFAlgebra E₁ hTerm) ∧
    HasNoJunk (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) ∅ ∧
    HasNoConfusion (initialAlgebra E₀) (eqNFAlgebra E₁ hTerm) ∅ :=
  ⟨fun _ _ _ h ↦ by rcases h with ⟨_, _, hγ, _⟩; exact False.elim hγ,
   fun _ hγ ↦ False.elim hγ,
   fun _ ⟨_, hγ, _⟩ ↦ False.elim hγ,
   fun _ ⟨_, hγ, _⟩ ↦ False.elim hγ⟩

/-! ### 3. Counterexample 1: Conditional `E₁` on `termAlgebra` -/

private lemma nfErr_termEqStep_iff {x y : (termAlgebra nfErrSig.toMS).carrier (.inr ())} :
    eqStep nfErrCondE1 (termAlgebra nfErrSig.toMS) (.inr ()) x y ↔ x = nfErrA ∧ y = nfErrB := by
  constructor
  · rintro ⟨e, he, θ, c, hprem, rfl, rfl⟩
    rcases he with rfl | rfl
    · exact ⟨nfErr_algContext_eval c _, nfErr_algContext_eval c _⟩
    · have hab := hprem ⟨.inr (),
        .app (nfErrSig.toMS.injOp NfErrOp.a) .nil,
        .app (nfErrSig.toMS.injOp NfErrOp.b) .nil⟩ (List.mem_singleton.mpr rfl)
      cases hab
  · rintro ⟨rfl, rfl⟩
    exact ⟨nfErrEqAB, Or.inl rfl, fun _ e ↦ PEmpty.elim e, .hole,
      fun _ ha ↦ False.elim (List.not_mem_nil ha), rfl, rfl⟩

/-- `nfErrCondE1` is strongly normalizing on `termAlgebra nfErrSig.toMS`. -/
theorem nfErrCondE1_term_isTerminating :
    IsTerminating nfErrCondE1 (termAlgebra nfErrSig.toMS) := by
  classical
  intro u
  rcases u with e | ⟨⟩
  · exact PEmpty.elim e
  · let m : GroundTerm nfErrSig.toMS (.inr ()) → ℕ := fun x ↦ if x = nfErrA then 1 else 0
    refine Subrelation.wf (fun {y x} h ↦ ?_) (InvImage.wf m Nat.lt_wfRel.wf)
    obtain ⟨rfl, rfl⟩ := nfErr_termEqStep_iff.mp h
    change m nfErrB < m nfErrA
    simp [m]

/-- `nfErrCondE1` is confluent on `termAlgebra nfErrSig.toMS`. -/
theorem nfErrCondE1_term_isConfluent :
    IsConfluent nfErrCondE1 (termAlgebra nfErrSig.toMS) := by
  refine nfErrCondE1_term_isTerminating.isConfluent_of_isLocallyConfluent fun u a b c hab hac ↦ ?_
  rcases u with e | ⟨⟩
  · exact PEmpty.elim e
  · obtain ⟨_, rfl⟩ := nfErr_termEqStep_iff.mp hab
    obtain ⟨_, rfl⟩ := nfErr_termEqStep_iff.mp hac
    exact ⟨_, .refl, .refl⟩

/-- The normal-form algebra `N_{nfErrCondE1}` on `termAlgebra nfErrSig.toMS` fails the
conditional equation `nfErrCondEq`. -/
theorem nfErrCondE1_term_not_models :
    ¬ nfErrCondEq.HoldsIn (eqNFAlgebra nfErrCondE1 nfErrCondE1_term_isTerminating).toMS := by
  let T := termAlgebra nfErrSig.toMS
  let N := eqNFAlgebra nfErrCondE1 nfErrCondE1_term_isTerminating
  have hnf : ∀ {t : GroundTerm nfErrSig.toMS (.inr ())}, t ≠ nfErrA →
      IsNormalForm nfErrCondE1 T (.inr ()) t := fun ht y hy ↦
    ht (nfErr_termEqStep_iff.mp hy).1
  have hb_nf : IsNormalForm nfErrCondE1 T (.inr ()) nfErrB := hnf (fun h ↦ by cases h)
  have hc_nf : IsNormalForm nfErrCondE1 T (.inr ()) nfErrC := hnf (fun h ↦ by cases h)
  have hd_nf : IsNormalForm nfErrCondE1 T (.inr ()) nfErrD := hnf (fun h ↦ by cases h)
  have ha_step : eqRewRel nfErrCondE1 T (.inr ()) nfErrA nfErrB :=
    .single (nfErr_termEqStep_iff.mpr ⟨rfl, rfl⟩)
  have hNa : N.toMS.op NfErrOp.a .nil = ⟨nfErrB, hb_nf⟩ :=
    normalFormOf_unique nfErrCondE1_term_isConfluent nfErrCondE1_term_isTerminating ha_step hb_nf
  have hNb : N.toMS.op NfErrOp.b .nil = ⟨nfErrB, hb_nf⟩ :=
    normalFormOf_eq_self nfErrCondE1_term_isTerminating hb_nf
  have hNc : N.toMS.op NfErrOp.c .nil = ⟨nfErrC, hc_nf⟩ :=
    normalFormOf_eq_self nfErrCondE1_term_isTerminating hc_nf
  have hNd : N.toMS.op NfErrOp.d .nil = ⟨nfErrD, hd_nf⟩ :=
    normalFormOf_eq_self nfErrCondE1_term_isTerminating hd_nf
  intro hholds
  have hconcl := hholds (fun _ e ↦ PEmpty.elim e) (fun a ha ↦ by
    cases List.mem_singleton.mp ha
    change N.toMS.op NfErrOp.a .nil = N.toMS.op NfErrOp.b .nil
    rw [hNa, hNb])
  change N.toMS.op NfErrOp.c .nil = N.toMS.op NfErrOp.d .nil at hconcl
  rw [hNc, hNd] at hconcl
  exact absurd (congrArg Subtype.val hconcl) (fun h ↦ by cases h)

/-- There is no many-sorted algebra homomorphism `0_{nfErrCondE1} → N_{nfErrCondE1}` when
`E = nfErrCondE1` contains a conditional equation. -/
theorem nfErrCondE1_term_isEmpty_msHom :
    IsEmpty (MSHom (initialAlgebra nfErrCondE1)
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_term_isTerminating).toMS) := by
  let I := initialAlgebra nfErrCondE1
  let N := eqNFAlgebra nfErrCondE1 nfErrCondE1_term_isTerminating
  have hI_ab : I.op NfErrOp.a .nil = I.op NfErrOp.b .nil :=
    initialAlgebra_models_condEq nfErrCondE1 nfErrEqAB (Or.inl rfl) (fun _ e ↦ PEmpty.elim e)
      (fun _ h ↦ False.elim (List.not_mem_nil h))
  have hI_cd : I.op NfErrOp.c .nil = I.op NfErrOp.d .nil :=
    initialAlgebra_models_condEq nfErrCondE1 nfErrCondEq (Or.inr rfl) (fun _ e ↦ PEmpty.elim e)
      (fun a ha ↦ by cases List.mem_singleton.mp ha; exact hI_ab)
  refine ⟨fun h ↦ ?_⟩
  have hN_cd : N.toMS.op NfErrOp.c .nil = N.toMS.op NfErrOp.d .nil := by
    have hc := h.map_op NfErrOp.c .nil
    have hd := h.map_op NfErrOp.d .nil
    change h (.inr ()) (I.op NfErrOp.c .nil) = N.toMS.op NfErrOp.c .nil at hc
    change h (.inr ()) (I.op NfErrOp.d .nil) = N.toMS.op NfErrOp.d .nil at hd
    rw [← hc, ← hd, hI_cd]
  exact nfErrCondE1_term_not_models fun _ _ ↦ hN_cd

/-- There is no many-sorted algebra isomorphism `0_{nfErrCondE1} ≅ N_{nfErrCondE1}` when
`E = nfErrCondE1` contains a conditional equation. -/
theorem nfErrCondE1_term_isEmpty_msIso :
    IsEmpty (MSIso (initialAlgebra nfErrCondE1)
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_term_isTerminating).toMS) :=
  ⟨fun iso ↦ nfErrCondE1_term_isEmpty_msHom.false iso.hom⟩

/-! ### 4. Counterexample 2: Conditional `E₁` Modulo `E₀ = ∅` -/

/-- `nfErrCondE1` is strongly normalizing on `initialAlgebra ∅`. -/
theorem nfErrCondE1_emptyE0_isTerminating :
    IsTerminating nfErrCondE1 (initialAlgebra (∅ : Set (CondEq nfErrSig.toMS))) :=
  nfErr_isTerminating (fun _ h ↦ False.elim h) (Or.inl rfl)

/-- `nfErrCondE1` is confluent on `initialAlgebra ∅`. -/
theorem nfErrCondE1_emptyE0_isConfluent :
    IsConfluent nfErrCondE1 (initialAlgebra (∅ : Set (CondEq nfErrSig.toMS))) :=
  nfErr_isConfluent (fun _ h ↦ False.elim h) (Or.inl rfl) nfErrCondE1_emptyE0_isTerminating

/-- `Γ = ∅` is coherent with respect to `eqNFHom` for `(E₀ = ∅, E₁ = nfErrCondE1)`. -/
theorem nfErrCondE1_emptyE0_isCoherent :
    IsCoherent (∅ : Set (CondTrans nfErrSig))
      (eqNFHom nfErrCondE1_emptyE0_isConfluent nfErrCondE1_emptyE0_isTerminating) :=
  (nfErr_emptyGamma_props nfErrCondE1_emptyE0_isConfluent nfErrCondE1_emptyE0_isTerminating).1

/-- `Γ = ∅` satisfies constant premises, no-junk, and no-confusion for `(∅, nfErrCondE1)`. -/
theorem nfErrCondE1_emptyE0_completeness_hyps :
    HasConstPremises (∅ : Set (CondTrans nfErrSig))
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_emptyE0_isTerminating) ∧
    HasNoJunk (initialAlgebra (∅ : Set (CondEq nfErrSig.toMS)))
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_emptyE0_isTerminating) ∅ ∧
    HasNoConfusion (initialAlgebra (∅ : Set (CondEq nfErrSig.toMS)))
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_emptyE0_isTerminating) ∅ :=
  (nfErr_emptyGamma_props nfErrCondE1_emptyE0_isConfluent nfErrCondE1_emptyE0_isTerminating).2

/-- `N_{nfErrCondE1 / ∅}` fails `nfErrCondEq`. -/
theorem nfErrCondE1_emptyE0_not_models :
    ¬ nfErrCondEq.HoldsIn
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_emptyE0_isTerminating).toMS :=
  nfErr_not_models_condEq (fun _ h ↦ False.elim h) (Or.inl rfl)
    nfErrCondE1_emptyE0_isConfluent nfErrCondE1_emptyE0_isTerminating

/-- There is no `MSA` homomorphism `0_{∅ ∪ nfErrCondE1} → N_{nfErrCondE1 / ∅}`. -/
theorem nfErrCondE1_emptyE0_isEmpty_msHom :
    IsEmpty (MSHom (initialAlgebra ((∅ : Set (CondEq nfErrSig.toMS)) ∪ nfErrCondE1))
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_emptyE0_isTerminating).toMS) :=
  nfErr_isEmpty_msHom (fun _ h ↦ False.elim h) (Or.inl rfl)
    nfErrCondE1_emptyE0_isConfluent nfErrCondE1_emptyE0_isTerminating
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))

/-- There is no `MSA` isomorphism `0_{∅ ∪ nfErrCondE1} ≅ N_{nfErrCondE1 / ∅}`. -/
theorem nfErrCondE1_emptyE0_isEmpty_msIso :
    IsEmpty (MSIso (initialAlgebra ((∅ : Set (CondEq nfErrSig.toMS)) ∪ nfErrCondE1))
      (eqNFAlgebra nfErrCondE1 nfErrCondE1_emptyE0_isTerminating).toMS) :=
  ⟨fun iso ↦ nfErrCondE1_emptyE0_isEmpty_msHom.false iso.hom⟩

/-- There is no `POA` isomorphism between the denotational and computational `POA`s for
`E₀ = ∅`, `E₁ = nfErrCondE1`, and `Γ = ∅`. -/
theorem nfErrCondE1_emptyE0_isEmpty_poaIso :
    IsEmpty (POAIso
      (rewPOA (∅ : Set (CondTrans nfErrSig))
        (initialAlgebra ((∅ : Set (CondEq nfErrSig.toMS)) ∪ nfErrCondE1)))
      (compRewPOA (∅ : Set (CondTrans nfErrSig))
        nfErrCondE1_emptyE0_isConfluent nfErrCondE1_emptyE0_isTerminating
        nfErrCondE1_emptyE0_isCoherent)) :=
  nfErr_isEmpty_poaIso nfErrCondE1_emptyE0_isEmpty_msIso nfErrCondE1_emptyE0_isCoherent

/-! ### 5. Counterexample 3: Conditional `E₀` with Unconditional `E₁` -/

/-- Unconditional `nfErrUncondE1` is strongly normalizing on `initialAlgebra nfErrCondE0`. -/
theorem nfErrUncondE1_condE0_isTerminating :
    IsTerminating nfErrUncondE1 (initialAlgebra nfErrCondE0) :=
  nfErr_isTerminating (by rintro e rfl; exact nfErrFourAlg_models_condEq) (Or.inr rfl)

/-- Unconditional `nfErrUncondE1` is confluent on `initialAlgebra nfErrCondE0`. -/
theorem nfErrUncondE1_condE0_isConfluent :
    IsConfluent nfErrUncondE1 (initialAlgebra nfErrCondE0) :=
  nfErr_isConfluent (by rintro e rfl; exact nfErrFourAlg_models_condEq) (Or.inr rfl)
    nfErrUncondE1_condE0_isTerminating

/-- `Γ = ∅` is coherent with respect to `eqNFHom` for `(E₀ = nfErrCondE0, E₁ = nfErrUncondE1)`. -/
theorem nfErrUncondE1_condE0_isCoherent :
    IsCoherent (∅ : Set (CondTrans nfErrSig))
      (eqNFHom nfErrUncondE1_condE0_isConfluent nfErrUncondE1_condE0_isTerminating) :=
  (nfErr_emptyGamma_props nfErrUncondE1_condE0_isConfluent nfErrUncondE1_condE0_isTerminating).1

/-- `Γ = ∅` satisfies constant premises, no-junk, and no-confusion for
`(nfErrCondE0, nfErrUncondE1)`. -/
theorem nfErrUncondE1_condE0_completeness_hyps :
    HasConstPremises (∅ : Set (CondTrans nfErrSig))
      (eqNFAlgebra nfErrUncondE1 nfErrUncondE1_condE0_isTerminating) ∧
    HasNoJunk (initialAlgebra nfErrCondE0)
      (eqNFAlgebra nfErrUncondE1 nfErrUncondE1_condE0_isTerminating) ∅ ∧
    HasNoConfusion (initialAlgebra nfErrCondE0)
      (eqNFAlgebra nfErrUncondE1 nfErrUncondE1_condE0_isTerminating) ∅ :=
  (nfErr_emptyGamma_props nfErrUncondE1_condE0_isConfluent nfErrUncondE1_condE0_isTerminating).2

/-- `N_{nfErrUncondE1 / nfErrCondE0}` fails `nfErrCondEq`. -/
theorem nfErrUncondE1_condE0_not_models :
    ¬ nfErrCondEq.HoldsIn
      (eqNFAlgebra nfErrUncondE1 nfErrUncondE1_condE0_isTerminating).toMS :=
  nfErr_not_models_condEq (by rintro e rfl; exact nfErrFourAlg_models_condEq) (Or.inr rfl)
    nfErrUncondE1_condE0_isConfluent nfErrUncondE1_condE0_isTerminating

/-- There is no `MSA` homomorphism
`0_{nfErrCondE0 ∪ nfErrUncondE1} → N_{nfErrUncondE1 / nfErrCondE0}`. -/
theorem nfErrUncondE1_condE0_isEmpty_msHom :
    IsEmpty (MSHom (initialAlgebra (nfErrCondE0 ∪ nfErrUncondE1))
      (eqNFAlgebra nfErrUncondE1 nfErrUncondE1_condE0_isTerminating).toMS) :=
  nfErr_isEmpty_msHom (by rintro e rfl; exact nfErrFourAlg_models_condEq) (Or.inr rfl)
    nfErrUncondE1_condE0_isConfluent nfErrUncondE1_condE0_isTerminating
    (Or.inr rfl) (Or.inl rfl)

/-- There is no `MSA` isomorphism
`0_{nfErrCondE0 ∪ nfErrUncondE1} ≅ N_{nfErrUncondE1 / nfErrCondE0}`. -/
theorem nfErrUncondE1_condE0_isEmpty_msIso :
    IsEmpty (MSIso (initialAlgebra (nfErrCondE0 ∪ nfErrUncondE1))
      (eqNFAlgebra nfErrUncondE1 nfErrUncondE1_condE0_isTerminating).toMS) :=
  ⟨fun iso ↦ nfErrUncondE1_condE0_isEmpty_msHom.false iso.hom⟩

/-- There is no `POA` isomorphism between the denotational and computational `POA`s for
`E₀ = nfErrCondE0`, `E₁ = nfErrUncondE1`, and `Γ = ∅`. -/
theorem nfErrUncondE1_condE0_isEmpty_poaIso :
    IsEmpty (POAIso
      (rewPOA (∅ : Set (CondTrans nfErrSig))
        (initialAlgebra (nfErrCondE0 ∪ nfErrUncondE1)))
      (compRewPOA (∅ : Set (CondTrans nfErrSig))
        nfErrUncondE1_condE0_isConfluent nfErrUncondE1_condE0_isTerminating
        nfErrUncondE1_condE0_isCoherent)) :=
  nfErr_isEmpty_poaIso nfErrUncondE1_condE0_isEmpty_msIso nfErrUncondE1_condE0_isCoherent

end Papers.arxiv_2204_12133
