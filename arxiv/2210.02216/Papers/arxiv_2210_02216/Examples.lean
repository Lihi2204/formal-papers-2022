module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhiguang Zhao, "Correspondence Theory for Modal Fairtlough-Mendler Semantics of Intuitionistic
Modal Logic", arXiv:2210.02216, https://arxiv.org/abs/2210.02216. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fintype.Order
public import Papers.arxiv_2210_02216.Success

/-!
# Intended-Domain Witnesses and Section 2.2 Nucleus Erratum Counterexample

This module provides:
- `Papers.arxiv_2210_02216.ThreeWorld` and `Papers.arxiv_2210_02216.threeWorldModalFrame`: a
  concrete non-degenerate intended-domain modal Fairtlough–Mendler frame where
  $\le_2 \subsetneq \le_1$, $\mathsf{RO}_{12} \subsetneq \tau_1 \subsetneq \mathcal{P}(X)$,
  $R$ is non-trivial, and $\mathbb{H}_{\mathsf{RO}_{12}}$ is a genuine non-Boolean locale
  (`Y ⊔ Yᶜ ≠ ⊤`), together with the dense nucleus `threeWorldRo12Nucleus`.
- Refutation of Axiom $\mathsf{T}$ ($\Box p \to p$) and its $\mathsf{ALBA}$ first-order
  correspondent on `threeWorldModalFrame` (`threeWorldModalFrame_axiomT_not_validOn`,
  `threeWorldModalFrame_axiomT_albaFO_false`).
- A concrete multi-variable $\Omega$-inductive formula `multiVarInductiveFormula` with non-trivial
  strict dependence order `0 < 1`, instantiating `alba_inductive_soundness` and verifying its
  validity on `threeWorldModalFrame`.
- `Papers.arxiv_2210_02216.erratum_meet_preserving_inflationary_not_idempotent_fin3`: an explicit
  counterexample on the three-element Heyting algebra `Fin 3` showing that meet-preservation and
  inflationarity do not imply idempotence $j(j(a)) = j(a)$ (or $j(j(\bot)) = j(\bot)$),
  documenting the Section 2.2 nucleus definition discrepancy.

## Main declarations

- `Papers.arxiv_2210_02216.ThreeWorld`, `Papers.arxiv_2210_02216.threeWorldFMFrame`,
  `Papers.arxiv_2210_02216.threeWorldModalFrame`,
  `Papers.arxiv_2210_02216.threeWorldRo12Nucleus`,
  `Papers.arxiv_2210_02216.threeWorldRo12Nucleus_isDense`: concrete three-world modal FM frame
  and dense nucleus on $\tau_1$-opens.
- `Papers.arxiv_2210_02216.threeWorldModalFrame_nondegenerate`,
  `Papers.arxiv_2210_02216.threeWorldModalFrame_ro12_nonBoolean`: strict inclusions
  $\le_2 \subsetneq \le_1$ and $\mathsf{RO}_{12} \subsetneq \tau_1$, and non-Boolean
  $\mathbb{H}_{\mathsf{RO}_{12}}$ / non-trivial `ComplexBAO.boxK`.
- `Papers.arxiv_2210_02216.threeWorldModalFrame_axiomT_not_validOn`,
  `Papers.arxiv_2210_02216.threeWorldModalFrame_axiomT_albaFO_false`: refutation of Axiom
  $\mathsf{T}$ and its $\mathsf{ALBA}$ first-order sentence on `threeWorldModalFrame`.
- `Papers.arxiv_2210_02216.multiVarInductiveFormula`,
  `Papers.arxiv_2210_02216.multiVarInductiveFormula_isInductive`,
  `Papers.arxiv_2210_02216.multiVarInductiveFormula_alba_soundness`,
  `Papers.arxiv_2210_02216.threeWorldModalFrame_multiVarInductiveFormula_validOn`: multi-variable
  $\Omega$-inductive witness and frame validation.
- `Papers.arxiv_2210_02216.erratum_meet_preserving_inflationary_not_idempotent_fin3`: `Fin 3`
  counterexample to the omission of idempotence in the Section 2.2 nucleus definition.

## Source correspondence

All references are to `Bi_Relational.tex`:
- Section 2.2 (lines 177–192): `threeWorldRo12Nucleus`, `threeWorldRo12Nucleus_isDense`,
  `erratum_meet_preserving_inflationary_not_idempotent_fin3`.
- Sections 2–5: `ThreeWorld`, `threeWorldFMFrame`, `threeWorldModalFrame`,
  `threeWorldModalFrame_nondegenerate`, `threeWorldModalFrame_ro12_nonBoolean`.
- Sections 6–9: `threeWorldModalFrame_axiomT_not_validOn`,
  `threeWorldModalFrame_axiomT_albaFO_false`, `multiVarInductiveFormula`,
  `multiVarInductiveFormula_isInductive`, `multiVarInductiveFormula_alba_soundness`,
  `threeWorldModalFrame_multiVarInductiveFormula_validOn`.

## Formalization Notes

See `README.md#formalization-notes` for details of the Section 2.2 nucleus definition
discrepancy witnessed by `erratum_meet_preserving_inflationary_not_idempotent_fin3`.
-/

public section

namespace Papers.arxiv_2210_02216

universe w

/-! ### Non-degenerate intended-domain witness -/

section Witness

/-- A three-world carrier `{w0, w1, w2}` witnessing a non-degenerate modal FM frame where
$\le_2 \subsetneq \le_1$, $\mathsf{RO}_{12} \subsetneq \tau_1 \subsetneq \mathcal{P}(X)$, and
$R$ is non-trivial. -/
inductive ThreeWorld : Type
  | w0
  | w1
  | w2
  deriving DecidableEq

/-- Coarser partial order $\le_1$: chain `w0 ≤₁ w1 ≤₁ w2`. -/
def ThreeWorld.le1 : ThreeWorld → ThreeWorld → Prop
  | .w0, _ => True
  | .w1, .w1 => True
  | .w1, .w2 => True
  | .w2, .w2 => True
  | _, _ => False

/-- Finer partial order $\le_2$: `w1 ≤₂ w2` only (plus reflexivity), strictly contained in $\le_1$.
-/
def ThreeWorld.le2 : ThreeWorld → ThreeWorld → Prop
  | .w0, .w0 => True
  | .w1, .w1 => True
  | .w1, .w2 => True
  | .w2, .w2 => True
  | _, _ => False

/-- Modal relation $R$: `w0 R w1`, `w1 R w2`, `w2 R w2` (so $\Box_R$ preserves
$\mathsf{RO}_{12}$). -/
def ThreeWorld.rel : SetRel ThreeWorld ThreeWorld :=
  {p | match p.1, p.2 with
    | .w0, .w1 | .w1, .w2 | .w2, .w2 => True
    | _, _ => False}

@[simp]
lemma ThreeWorld.mem_rel (x y : ThreeWorld) :
    (x, y) ∈ ThreeWorld.rel ↔
      match x, y with
      | .w0, .w1 | .w1, .w2 | .w2, .w2 => True
      | _, _ => False := Iff.rfl

/-- Partial order instance for `ThreeWorld.le1`. -/
@[instance_reducible]
def ThreeWorld.po1 : PartialOrder ThreeWorld where
  le := ThreeWorld.le1
  le_refl := by intro x; cases x <;> trivial
  le_trans := by intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp_all [ThreeWorld.le1]
  le_antisymm := by intro x y h1 h2; cases x <;> cases y <;> simp_all [ThreeWorld.le1]

/-- Partial order instance for `ThreeWorld.le2`. -/
@[instance_reducible]
def ThreeWorld.po2 : PartialOrder ThreeWorld where
  le := ThreeWorld.le2
  le_refl := by intro x; cases x <;> trivial
  le_trans := by intro x y z h1 h2; cases x <;> cases y <;> cases z <;> simp_all [ThreeWorld.le2]
  le_antisymm := by intro x y h1 h2; cases x <;> cases y <;> simp_all [ThreeWorld.le2]

/-- The underlying FM frame on `ThreeWorld`. -/
def threeWorldFMFrame : FMFrame ThreeWorld where
  po1 := ThreeWorld.po1
  po2 := ThreeWorld.po2
  le1_of_le2 := by
    intro x y h
    cases x <;> cases y <;> first | exact trivial | exact False.elim h

/-- A non-degenerate modal FM frame on `ThreeWorld`. -/
def threeWorldModalFrame : FMModalFrame ThreeWorld where
  toFMFrame := threeWorldFMFrame
  rel := ThreeWorld.rel
  box_mem_ro12 := by
    intro Y hY
    by_cases hw2 : ThreeWorld.w2 ∈ Y
    · have hw1 : ThreeWorld.w1 ∈ Y := by
        have hYeq := (RefinedBitopSpace.isRO12_iff _ _).mp hY
        rw [hYeq, threeWorldFMFrame.mem_ro12Op_iff]
        intro v hv
        rw [FMFrame.le1_iff] at hv
        simp only [FMFrame.le2_iff]
        cases v
        · exact False.elim hv
        · exact ⟨.w2, trivial, hw2⟩
        · exact ⟨.w2, trivial, hw2⟩
      have hcore : ThreeWorld.rel.core Y = Set.univ := by
        ext w
        simp only [SetRel.mem_core, Set.mem_univ, iff_true]
        intro u hwu
        cases w <;> cases u
        all_goals
          first
          | exact False.elim hwu
          | exact hw1
          | exact hw2
      rw [hcore]
      exact FMFrame.RO12.isRO12_univ threeWorldFMFrame
    · have hcore : ThreeWorld.rel.core Y = ∅ := by
        ext w
        simp only [SetRel.mem_core, Set.mem_empty_iff_false, iff_false, not_forall]
        cases w
        · refine ⟨.w1, trivial, fun hw1 ↦ hw2 ?_⟩
          exact threeWorldFMFrame.isUpper1_of_isRO12 hY (by rw [FMFrame.le1_iff]; trivial) hw1
        · exact ⟨.w2, trivial, hw2⟩
        · exact ⟨.w2, trivial, hw2⟩
      rw [hcore]
      exact FMFrame.RO12.isRO12_empty threeWorldFMFrame

/-- In `threeWorldModalFrame`, $\le_2$ is strictly contained in $\le_1$ (`w0 ≤₁ w1` but
`¬ w0 ≤₂ w1`), and the $\tau_1$-open set `{w2}` is not refined regular open
(its $\mathsf{I}_1 \mathsf{C}_2$-closure is `{w1, w2}`), witnessing strict inclusions
$\mathsf{RO}_{12} \subsetneq \tau_1 \subsetneq \mathcal{P}(X)$. -/
theorem threeWorldModalFrame_nondegenerate :
    (threeWorldModalFrame.le1 .w0 .w1 ∧ ¬ threeWorldModalFrame.le2 .w0 .w1) ∧
      (threeWorldModalFrame.toFMFrame.top1.IsOpen ({.w2} : Set ThreeWorld) ∧
        ¬ threeWorldModalFrame.toFMFrame.toRefinedBitopSpace.IsRO12
          ({.w2} : Set ThreeWorld)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [FMFrame.le1_iff]; trivial
  · rw [FMFrame.le2_iff]; exact fun h ↦ h
  · rw [FMFrame.isOpen_top1_iff]
    intro x y hxy hx
    cases hx
    rw [FMFrame.le1_iff] at hxy
    cases y
    · exact False.elim hxy
    · exact False.elim hxy
    · rfl
  · intro hro
    have hw1 : ThreeWorld.w1 ∈ threeWorldModalFrame.toFMFrame.toRefinedBitopSpace.ro12Op {.w2} := by
      rw [threeWorldModalFrame.toFMFrame.mem_ro12Op_iff]
      intro v hv
      rw [FMFrame.le1_iff] at hv
      simp only [FMFrame.le2_iff]
      cases v
      · exact False.elim hv
      · exact ⟨.w2, trivial, rfl⟩
      · exact ⟨.w2, trivial, rfl⟩
    rw [RefinedBitopSpace.isRO12_iff] at hro
    rw [← hro] at hw1
    cases hw1

/-- In `threeWorldModalFrame`, the nominal $c(\{\mathrm{w}_2\}) = \{\mathrm{w}_1, \mathrm{w}_2\}$
is non-complemented in $\mathbb{H}_{\mathsf{RO}_{12}}$ (witnessing that
$\mathbb{H}_{\mathsf{RO}_{12}}$ is a genuine non-Boolean locale), and `ComplexBAO.boxK` acts
nontrivially (`boxK {.w2} ≠ ⊤` and `boxK {.w2} ≠ {.w2}`). -/
theorem threeWorldModalFrame_ro12_nonBoolean :
    let Y := threeWorldModalFrame.ro12Closure {.w2}
    let A : threeWorldModalFrame.ComplexBAO :=
      FMModalFrame.ComplexBAO.ofSet threeWorldModalFrame {.w2}
    Y ⊔ Yᶜ ≠ ⊤ ∧ A.boxK ≠ ⊤ ∧ A.boxK ≠ A := by
  intro Y A
  have hY : Y.1 = {.w1, .w2} := by
    ext x
    rw [threeWorldModalFrame.mem_ro12Closure_singleton_iff]
    cases x
    · constructor
      · intro h
        obtain ⟨u, hu, h2u⟩ := h .w0 (threeWorldModalFrame.toFMFrame.le1_refl _)
        rw [FMFrame.le2_iff] at hu
        rw [FMFrame.le1_iff] at h2u
        cases u
        · exact False.elim h2u
        · exact False.elim hu
        · exact False.elim hu
      · rintro (h | h) <;> cases h
    · constructor
      · intro _; exact Or.inl rfl
      · rintro _ v hv
        rw [FMFrame.le1_iff] at hv
        simp only [FMFrame.le2_iff, FMFrame.le1_iff]
        cases v
        · exact absurd hv (by intro h'; cases h')
        · exact ⟨.w2, trivial, trivial⟩
        · exact ⟨.w2, trivial, trivial⟩
    · constructor
      · intro _; exact Or.inr rfl
      · rintro _ v hv
        rw [FMFrame.le1_iff] at hv
        simp only [FMFrame.le2_iff, FMFrame.le1_iff]
        cases v
        · exact absurd hv (by intro h'; cases h')
        · exact absurd hv (by intro h'; cases h')
        · exact ⟨.w2, trivial, trivial⟩
  have hc : Yᶜ = ⊥ := by
    apply FMFrame.RO12.ext
    ext x
    rw [FMFrame.RO12.bot_val, FMFrame.RO12.compl_val, FMFrame.RO12.mem_himpSet_iff]
    simp only [Set.mem_empty_iff_false, iff_false, not_forall]
    refine ⟨.w2, ?_, ?_, fun h ↦ h⟩
    · rw [FMFrame.le1_iff]; cases x <;> trivial
    · rw [hY]; exact Or.inr rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, sup_bot_eq]
    intro htop
    have hw0 : ThreeWorld.w0 ∈ (⊤ : threeWorldModalFrame.toFMFrame.RO12).1 := by
      rw [FMFrame.RO12.top_val]; trivial
    rw [← htop, hY] at hw0
    rcases hw0 with h | h <;> cases h
  · intro htop
    have hw0 : ThreeWorld.w0 ∈ (⊤ : threeWorldModalFrame.ComplexBAO) := by simp
    rw [← htop, FMModalFrame.ComplexBAO.mem_boxK] at hw0
    have hw1 : ThreeWorld.w1 ∈ A :=
      hw0 (show (ThreeWorld.w0, .w1) ∈ ThreeWorld.rel by simp)
    rw [FMModalFrame.ComplexBAO.mem_ofSet] at hw1
    cases hw1
  · intro heq
    have hw1 : ThreeWorld.w1 ∈ A.boxK := by
      rw [FMModalFrame.ComplexBAO.mem_boxK]
      intro v hv
      have hrel : (ThreeWorld.w1, v) ∈ ThreeWorld.rel := hv
      cases v <;> simp at hrel
      rw [FMModalFrame.ComplexBAO.mem_ofSet]
      rfl
    rw [heq, FMModalFrame.ComplexBAO.mem_ofSet] at hw1
    cases hw1

/-- Nuclear fixed-point nucleus $\mathsf{I}_1 \mathsf{C}_2$ on the $\tau_1$-opens of
`threeWorldFMFrame`. -/
def threeWorldRo12Nucleus :
    Nucleus (@TopologicalSpace.Opens ThreeWorld threeWorldFMFrame.top1) :=
  threeWorldFMFrame.ro12Nucleus

/-- `threeWorldRo12Nucleus` is a dense nucleus (`Nucleus.IsDense` and `IsDenseNucleus`). -/
theorem threeWorldRo12Nucleus_isDense :
    let _ := threeWorldFMFrame.top1
    IsDenseNucleus threeWorldRo12Nucleus ∧ threeWorldRo12Nucleus.IsDense :=
  ⟨(isDenseNucleus_iff_nucleus_isDense _).mpr threeWorldFMFrame.ro12Nucleus_isDense,
    threeWorldFMFrame.ro12Nucleus_isDense⟩

/-- Valuation on `threeWorldModalFrame` mapping every propositional variable to the singleton
closure $c(\{\mathrm{w}_2\}) = \{\mathrm{w}_1, \mathrm{w}_2\}$. -/
def threeWorldCounterVal : ℕ → threeWorldModalFrame.toFMFrame.RO12 :=
  fun _ ↦ threeWorldModalFrame.ro12Closure {.w2}

/-- The modal axiom $\mathsf{T}$ ($\Box p \to p$) is not valid on `threeWorldModalFrame`. -/
theorem threeWorldModalFrame_axiomT_not_validOn :
    ¬ (BasicFormula.imp (.box (.prop (0 : ℕ))) (.prop 0)).ValidOn threeWorldModalFrame := by
  intro hv
  simp only [BasicFormula.validOn_iff, BasicFormula.globallyTrue_iff] at hv
  have hsat := hv threeWorldCounterVal .w0
  rw [BasicFormula.satisfies_iff, BasicFormula.toFormula_imp, Formula.satisfies_imp] at hsat
  have hbox : ((BasicFormula.box (.prop (0 : ℕ))).toFormula (N := Empty)).Satisfies
      ⟨threeWorldModalFrame, ⟨threeWorldCounterVal, Empty.elim⟩⟩ .w0 := by
    rw [BasicFormula.toFormula_box, BasicFormula.toFormula_prop, Formula.satisfies_box]
    intro v hv0
    have hrel : (ThreeWorld.w0, v) ∈ ThreeWorld.rel := hv0
    cases v
    · exact False.elim hrel
    · rw [Formula.satisfies_prop]
      exact (threeWorldModalFrame.mem_ro12Closure_singleton_iff .w2 .w1).mpr fun u hu ↦ by
        rw [FMFrame.le1_iff] at hu
        simp only [FMFrame.le2_iff, FMFrame.le1_iff]
        cases u
        · exact False.elim hu
        · exact ⟨.w2, trivial, trivial⟩
        · exact ⟨.w2, trivial, trivial⟩
    · exact False.elim hrel
  have hp := hsat .w0 (threeWorldModalFrame.toFMFrame.le1_refl .w0) hbox
  rw [BasicFormula.toFormula_prop, Formula.satisfies_prop] at hp
  have hmem := (threeWorldModalFrame.mem_ro12Closure_singleton_iff .w2 .w0).mp hp
  obtain ⟨u, hu, h2u⟩ := hmem .w0 (threeWorldModalFrame.toFMFrame.le1_refl .w0)
  rw [FMFrame.le2_iff] at hu
  rw [FMFrame.le1_iff] at h2u
  cases u
  · exact False.elim h2u
  · exact False.elim hu
  · exact False.elim hu

/-- The first-order frame sentence output by $\mathsf{ALBA}$ on Axiom $\mathsf{T}$ is false on
`threeWorldModalFrame`. -/
theorem threeWorldModalFrame_axiomT_albaFO_false :
    ∃ fo : fmFrameLang.Sentence,
      albaFO (BasicFormula.imp (.box (.prop (0 : ℕ))) (.prop 0)) = some fo ∧
        ¬ @FirstOrder.Language.Sentence.Realize fmFrameLang ThreeWorld
            threeWorldModalFrame.toFirstOrderStructure fo := by
  refine ⟨pureQuasiListToFrameSentence
    [QuasiInequality.mk (P := ℕ) [] ⟨.nom 0, .blackDia (.nom 0)⟩], rfl, fun hreal ↦ ?_⟩
  exact threeWorldModalFrame_axiomT_not_validOn
    (((alba_soundness alba_axiomT_eq).2.2 threeWorldModalFrame).mpr hreal)

/-- Concrete multi-variable $\Omega$-inductive formula $(\Box p_0 \land (p_0 \to p_1)) \to
\Box p_1$ with strict dependence order `0 < 1`. -/
def multiVarInductiveFormula : BasicFormula ℕ :=
  .imp (.and (.box (.prop 0)) (.imp (.prop 0) (.prop 1))) (.box (.prop 1))

/-- The pure quasi-inequality produced by $\mathsf{ALBA}$ on `multiVarInductiveFormula`. -/
def multiVarInductiveOut : QuasiInequality ℕ ℕ :=
  ⟨[⟨.nom 1, .blackDia (.nom 0)⟩], ⟨.nom 1, .and (.nom 0) (.blackDia (.nom 0))⟩⟩

/-- `multiVarInductiveFormula` is $\Omega$-inductive with respect to `(<)` on `ℕ` (hence
inductive). -/
theorem multiVarInductiveFormula_isInductive :
    multiVarInductiveFormula.IsOmegaInductive (· < ·) ∧ multiVarInductiveFormula.IsInductive := by
  have hord : IsDependenceOrder (· < · : ℕ → ℕ → Prop) :=
    (isDependenceOrder_iff (· < · : ℕ → ℕ → Prop)).mpr inferInstance
  have homega : multiVarInductiveFormula.IsOmegaInductive (· < ·) := by
    rw [BasicFormula.isOmegaInductive_iff]
    refine ⟨hord, .and (.box (.prop 0)) (.imp (.prop 0) (.prop 1)), .box (.prop 1), rfl, ?_, ?_⟩
    · exact .and (.pia 0 (.box .prop)) (.pia 1 (.imp (.prop (show (0 : ℕ) < 1 by decide)) .prop))
    · exact .box (.pos (.prop trivial))
  exact ⟨homega, (BasicFormula.isInductive_iff _).mpr ⟨(· < ·), homega⟩⟩

/-- Instantiation of `alba`, `alba_soundness`, and `alba_inductive_soundness` on
`multiVarInductiveFormula`. -/
theorem multiVarInductiveFormula_alba_soundness :
    alba multiVarInductiveFormula =
        some ([multiVarInductiveOut], pureQuasiListToFrameSentence [multiVarInductiveOut]) ∧
      (∀ {X : Type w} (F : FMModalFrame X),
        multiVarInductiveFormula.ValidOn F ↔
          @FirstOrder.Language.Sentence.Realize fmFrameLang X F.toFirstOrderStructure
            (pureQuasiListToFrameSentence [multiVarInductiveOut])) := by
  obtain ⟨qs, fo, halba, _, _, hsnd⟩ :=
    alba_inductive_soundness.{0, w} multiVarInductiveFormula_isInductive.2
  have h1 : alba multiVarInductiveFormula =
      some ([multiVarInductiveOut], pureQuasiListToFrameSentence [multiVarInductiveOut]) := rfl
  rw [h1, Option.some.injEq, Prod.mk.injEq] at halba
  rcases halba with ⟨rfl, rfl⟩
  exact ⟨h1, hsnd⟩

/-- `threeWorldModalFrame` satisfies $\Diamondblack_{\mathsf{RO}_{12}}(c(\{x\})) \le c(\{x\})$
for every world `x`, hence validates `multiVarInductiveFormula` and its $\mathsf{ALBA}$
first-order correspondent sentence. -/
theorem threeWorldModalFrame_multiVarInductiveFormula_validOn :
    multiVarInductiveFormula.ValidOn threeWorldModalFrame ∧
      ∃ fo : fmFrameLang.Sentence,
        albaFO multiVarInductiveFormula = some fo ∧
          @FirstOrder.Language.Sentence.Realize fmFrameLang ThreeWorld
            threeWorldModalFrame.toFirstOrderStructure fo := by
  have hbd : ∀ x : ThreeWorld,
      threeWorldModalFrame.blackDiamondRO12 (threeWorldModalFrame.ro12Closure {x}) ≤
        threeWorldModalFrame.ro12Closure {x} := by
    intro x y hy
    rw [threeWorldModalFrame.mem_blackDiamondRO12_iff] at hy
    obtain ⟨u, hyu, t, htu, s, hst, _⟩ := hy y (threeWorldModalFrame.toFMFrame.le1_refl y)
    rw [FMFrame.le2_iff] at hyu
    rw [FMFrame.le1_iff] at htu
    have hst' : (s, t) ∈ ThreeWorld.rel := hst
    have hy0 : y ≠ .w0 := by
      intro rfl
      cases u
      · cases t with
        | w0 => cases s <;> simp at hst'
        | w1 | w2 => exact False.elim htu
      · exact False.elim hyu
      · exact False.elim hyu
    rw [threeWorldModalFrame.mem_ro12Closure_singleton_iff]
    intro v hyv
    rw [FMFrame.le1_iff] at hyv
    simp only [FMFrame.le2_iff, FMFrame.le1_iff]
    cases x <;> cases y <;> cases v
    all_goals
      first
      | exact False.elim (hy0 rfl)
      | exact False.elim hyv
      | exact ⟨.w2, trivial, trivial⟩
  have hq : albaQuasis multiVarInductiveFormula = some [multiVarInductiveOut] := rfl
  have hvalid : multiVarInductiveFormula.ValidOn threeWorldModalFrame := by
    rw [(albaQuasis_sound threeWorldModalFrame hq).2]
    intro q hqm
    simp only [List.mem_singleton] at hqm
    subst hqm
    rw [QuasiInequality.validOn_iff]
    intro V
    rw [QuasiInequality.globallyTrue_iff]
    intro hprem
    have h10 := (Inequality.globallyTrue_iff_evalRO12_le ⟨threeWorldModalFrame, V⟩ _).mp
      (hprem ⟨.nom 1, .blackDia (.nom 0)⟩ List.mem_cons_self)
    simp only [Formula.evalRO12_nom, Formula.evalRO12_blackDia, Valuation.nomVal_apply] at h10
    simp only [multiVarInductiveOut, Inequality.globallyTrue_iff_evalRO12_le,
      Formula.evalRO12_nom, Formula.evalRO12_and, Formula.evalRO12_blackDia,
      Valuation.nomVal_apply]
    refine le_inf (h10.trans ?_) h10
    exact hbd (V.nomPoint 0)
  refine ⟨hvalid, pureQuasiListToFrameSentence [multiVarInductiveOut], ?_, ?_⟩
  · rw [albaFO_def, hq]; rfl
  · exact (multiVarInductiveFormula_alba_soundness.{0}.2 threeWorldModalFrame).mp hvalid

end Witness

/-! ### Nucleus definition erratum counterexample -/

/-- Counterexample showing that binary meet-preservation $j(a \land b) = j(a) \land j(b)$ and
inflationarity $a \le j(a)$ on a Heyting algebra do not imply idempotence $j(j(a)) = j(a)$ (or
that $\{a \mid a = j(a)\}$ is closed under $j(\bot)$): on the three-element Heyting algebra
`Fin 3`, `j 0 = 1, j 1 = 2, j 2 = 2` satisfies both listed axioms yet fails `j (j 0) = j 0` and
`j ⊥ = j (j ⊥)`. -/
theorem erratum_meet_preserving_inflationary_not_idempotent_fin3 :
    ∃ j : Fin 3 → Fin 3,
      (∀ a b : Fin 3, j (a ⊓ b) = j a ⊓ j b) ∧
      (∀ a : Fin 3, a ≤ j a) ∧
      j (j 0) ≠ j 0 ∧
      j (j ⊥) ≠ j ⊥ := by
  let _ : HeytingAlgebra (Fin 3) := inferInstance
  refine ⟨fun x ↦ if x = 0 then 1 else 2, ?_⟩
  decide

end Papers.arxiv_2210_02216
