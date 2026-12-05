module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel W. van Wyk and Dana P. Williams,
"Properties preserved by groupoid equivalence", arXiv:2203.15620 (v1),
https://arxiv.org/abs/2203.15620. Original paper copyright (c) 2022 Daniel W. van Wyk and
Dana P. Williams, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2203_15620.Principal
public import Papers.arxiv_2203_15620.TwistEquivalence
public import Mathlib.Topology.Algebra.Group.Quotient
import Papers.arxiv_2203_15620.ProperGroupoids

/-!
# Imprimitivity Groupoid Twist Construction and Essentially Principal Twists

This module formalizes the second half of Section 6 (`\label{sec:t-groupoids}`,
`main.tex:1520–1620`) of van Wyk and Williams (*Properties preserved by groupoid equivalence*,
`arXiv:2203.15620v1`):

1. **Imprimitivity groupoid `(Z *_s Z) / E'` (`main.tex:1540–1562`)**: `ImpPair`, `impSetoid`, and
   `ImpGroupoid eqZ`, with object space `Z / E'`, canonical arrow homeomorphism
   `ImpGroupoid.toTotalEHomeomorph`, topological groupoid isomorphism
   `ImpGroupoid.topGroupoidIso : TopGroupoidIso (ImpGroupoid eqZ) E`, and
   `ImpGroupoid.instIsOpenGroupoid`.
2. **Induced `Circle`-action on the imprimitivity groupoid (`\eqref{eq:4}`–`\eqref{eq:12}`,
   `main.tex:1564–1597`)**: `ImpTwistGroupoid T' eqZ` equips `ImpGroupoid eqZ` with the free
   compatible continuous left `Circle`-action induced by `T' : GroupoidTwist G' E'`, yielding the
   open quotient groupoid `CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)` with unit space
   homeomorphic to `Z / E'` (`ImpTwistGroupoid.unitHomeomorph`).
3. **Converse twist equivalence theorem and essentially principal twists (`\label{thm-muhwil-3.5}`,
   `\eqref{eq:9b}`–`\eqref{eq:14}`, `main.tex:1523–1617`)**: `inducedTwist`,
   `inducedTwistEquivalence`, `exists_twist_of_equivalent_twist`, and
   `essentiallyPrincipal_twist_of_equivalence`.

## Main declarations

- `Papers.«arxiv-2203.15620».ImpPair`, `Papers.«arxiv-2203.15620».impSetoid`,
  `Papers.«arxiv-2203.15620».ImpGroupoid`, `Papers.«arxiv-2203.15620».ImpGroupoid.topGroupoidIso`,
  `Papers.«arxiv-2203.15620».ImpGroupoid.instIsOpenGroupoid`: the imprimitivity groupoid
  `(Z *_s Z) / E'` and its topological isomorphism to `E`.
- `Papers.«arxiv-2203.15620».ImpTwistGroupoid`,
  `Papers.«arxiv-2203.15620».ImpTwistGroupoid.instMulActionCircle`,
  `Papers.«arxiv-2203.15620».ImpTwistGroupoid.instCompatibleCircleAction`,
  `Papers.«arxiv-2203.15620».ImpTwistGroupoid.unitHomeomorph`: twist-equipped imprimitivity
  groupoid and unit-space identification with `Z / E'`.
- `Papers.«arxiv-2203.15620».inducedTwist`,
  `Papers.«arxiv-2203.15620».inducedTwistEquivalence`,
  `Papers.«arxiv-2203.15620».exists_twist_of_equivalent_twist`,
  `Papers.«arxiv-2203.15620».essentiallyPrincipal_twist_of_equivalence`: transfer of groupoid twist
  structures across groupoid equivalences and application to essentially principal groupoids.

## Source correspondence

- `\label{thm-muhwil-3.5}` (`\eqref{eq:9b}`–`\eqref{eq:14}`, `main.tex:1523–1608`):
  `Papers.«arxiv-2203.15620».ImpGroupoid`,
  `Papers.«arxiv-2203.15620».ImpTwistGroupoid`,
  `Papers.«arxiv-2203.15620».inducedTwist`,
  `Papers.«arxiv-2203.15620».inducedTwistEquivalence`,
  `Papers.«arxiv-2203.15620».exists_twist_of_equivalent_twist`.
- Section 6 Example (`main.tex:1613–1617`):
  `Papers.«arxiv-2203.15620».essentiallyPrincipal_twist_of_equivalence`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_15620

open CategoryTheory Filter Function Set Topology

private lemma total_comp_assoc {C : Type*} [Category C] (a b c : Quiver.Total C)
    (hab : a.right = b.left) (hbc : b.right = c.left) :
    (a.comp b hab).comp c ((Quiver.Total.comp_right a b hab).trans hbc) =
      a.comp (b.comp c hbc) (hab.trans (Quiver.Total.comp_left b c hbc).symm) := by
  rcases a with ⟨x, y, f⟩; rcases b with ⟨y', z, g⟩; rcases c with ⟨z', w, h⟩
  dsimp only at hab hbc; subst hab hbc
  simp only [Quiver.Total.comp_def, eqToHom_refl, Category.id_comp, Category.assoc]

private lemma total_comp_congr_left {C : Type*} [Category C] {a a' b : Quiver.Total C}
    (ha : a = a') (h : a.right = b.left) :
    a.comp b h = a'.comp b ((congrArg Quiver.Total.right ha).symm.trans h) :=
  Quiver.Total.comp_congr ha rfl h ((congrArg Quiver.Total.right ha).symm.trans h)

private lemma total_comp_congr_right {C : Type*} [Category C] {a b b' : Quiver.Total C}
    (hb : b = b') (h : a.right = b.left) :
    a.comp b h = a.comp b' (h.trans (congrArg Quiver.Total.left hb)) :=
  Quiver.Total.comp_congr rfl hb h (h.trans (congrArg Quiver.Total.left hb))

private lemma left_smul_congr {E E' Z : Type*}
    [Category E] [IsGroupoid E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)]
    [Category E'] [IsGroupoid E'] [TopologicalSpace E'] [TopologicalSpace (Quiver.Total E')]
    [TopologicalSpace Z] (eqZ : GroupoidEquivalence E E' Z)
    {a₁ a₂ : Quiver.Total E} {z₁ z₂ : Z} (ha : a₁ = a₂) (hz : z₁ = z₂)
    (h₁ : a₁.left = eqZ.left.anchor z₁) (h₂ : a₂.left = eqZ.left.anchor z₂) :
    eqZ.left.smul a₁ z₁ h₁ = eqZ.left.smul a₂ z₂ h₂ := by
  subst ha hz; rfl

private lemma right_smul_congr {E E' Z : Type*}
    [Category E] [IsGroupoid E] [TopologicalSpace E] [TopologicalSpace (Quiver.Total E)]
    [Category E'] [IsGroupoid E'] [TopologicalSpace E'] [TopologicalSpace (Quiver.Total E')]
    [TopologicalSpace Z] (eqZ : GroupoidEquivalence E E' Z)
    {z₁ z₂ : Z} {b₁ b₂ : Quiver.Total E'} (hz : z₁ = z₂) (hb : b₁ = b₂)
    (h₁ : eqZ.right.anchor z₁ = b₁.right) (h₂ : eqZ.right.anchor z₂ = b₂.right) :
    eqZ.right.smul z₁ b₁ h₁ = eqZ.right.smul z₂ b₂ h₂ := by
  subst hz hb; rfl

private lemma isTopologicalGroupoid_of_iso {G H : Type*} [Category G] [Category H]
    [IsGroupoid G] [IsGroupoid H] [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace (Quiver.Total G)] [TopologicalSpace (Quiver.Total H)]
    [TauCeti.IsTopologicalGroupoid H] (φ : TopGroupoidIso G H) :
    TauCeti.IsTopologicalGroupoid G := by
  have hs_cont : Continuous (Quiver.Total.left : Quiver.Total G → G) := by
    refine φ.objHomeomorph.isInducing.continuous_iff.mpr ?_
    have hcomm : ⇑φ.objHomeomorph ∘ (Quiver.Total.left : Quiver.Total G → G) =
        (Quiver.Total.left : Quiver.Total H → H) ∘ ⇑φ.totalHomeomorph :=
      funext fun a ↦ φ.objHomeomorph_left a
    rw [hcomm]
    exact TauCeti.IsTopologicalGroupoid.continuous_source.comp φ.totalHomeomorph.continuous
  have ht_cont : Continuous (Quiver.Total.right : Quiver.Total G → G) := by
    refine φ.objHomeomorph.isInducing.continuous_iff.mpr ?_
    have hcomm : ⇑φ.objHomeomorph ∘ (Quiver.Total.right : Quiver.Total G → G) =
        (Quiver.Total.right : Quiver.Total H → H) ∘ ⇑φ.totalHomeomorph :=
      funext fun a ↦ φ.objHomeomorph_right a
    rw [hcomm]
    exact TauCeti.IsTopologicalGroupoid.continuous_target.comp φ.totalHomeomorph.continuous
  have hu_cont : Continuous (fun x : G ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total G)) := by
    refine φ.totalHomeomorph.isInducing.continuous_iff.mpr ?_
    have hcomm : ⇑φ.totalHomeomorph ∘ (fun x : G ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total G)) =
        (fun y : H ↦ (⟨y, y, 𝟙 y⟩ : Quiver.Total H)) ∘ ⇑φ.objHomeomorph := by
      funext x; dsimp only [Function.comp_apply]
      rw [φ.totalHomeomorph_apply, φ.objHomeomorph_apply]
      exact Quiver.Total.ext rfl rfl (heq_of_eq (φ.toFun.map_id x))
    rw [hcomm]; exact TauCeti.IsTopologicalGroupoid.continuous_unit.comp φ.objHomeomorph.continuous
  have hinv_cont :
      Continuous (fun a : Quiver.Total G ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total G)) := by
    refine φ.totalHomeomorph.isInducing.continuous_iff.mpr ?_
    have hcomm : ⇑φ.totalHomeomorph ∘
        (fun a : Quiver.Total G ↦ (⟨a.right, a.left, inv a.hom⟩ : Quiver.Total G)) =
        (fun e : Quiver.Total H ↦ (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total H)) ∘
          ⇑φ.totalHomeomorph := by
      funext ⟨x, y, f⟩; dsimp only [Function.comp_apply]
      rw [φ.totalHomeomorph_apply, φ.totalHomeomorph_apply,
        Prefunctor.mapTotal_mk, Prefunctor.mapTotal_mk]
      exact Quiver.Total.ext rfl rfl (heq_of_eq (by dsimp only; exact φ.toFun.map_inv f))
    rw [hcomm]
    exact TauCeti.IsTopologicalGroupoid.continuous_inverse.comp φ.totalHomeomorph.continuous
  have hcomp_cont : Continuous (fun p :
      { p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left } ↦
      p.1.1.comp p.1.2 p.2) := by
    refine φ.totalHomeomorph.isInducing.continuous_iff.mpr ?_
    have hcomm : ⇑φ.totalHomeomorph ∘
        (fun p : { p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left } ↦
          p.1.1.comp p.1.2 p.2) =
        (fun q : { q : Quiver.Total H × Quiver.Total H // q.1.right = q.2.left } ↦
          q.1.1.comp q.1.2 q.2) ∘
        (fun p : { p : Quiver.Total G × Quiver.Total G // p.1.right = p.2.left } ↦
          ⟨(φ.totalHomeomorph p.1.1, φ.totalHomeomorph p.1.2),
            by rw [← φ.objHomeomorph_right, ← φ.objHomeomorph_left, p.2]⟩) := by
      funext ⟨⟨⟨x, y, f⟩, ⟨y', z, g⟩⟩, h⟩
      dsimp only at h; subst h; dsimp only [Function.comp_apply]
      have hlhs : (⟨x, y, f⟩ : Quiver.Total G).comp ⟨y, z, g⟩ rfl = ⟨x, z, f ≫ g⟩ := by
        rw [Quiver.Total.comp_def]; simp only [eqToHom_refl, Category.id_comp]
      rw [hlhs, φ.totalHomeomorph_apply]
      have hcomp_eq : ∀ (e₁ e₂ : Quiver.Total H) (he : e₁.right = e₂.left),
          e₁ = φ.toFun.toPrefunctor.mapTotal ⟨x, y, f⟩ →
          e₂ = φ.toFun.toPrefunctor.mapTotal ⟨y, z, g⟩ →
          φ.toFun.toPrefunctor.mapTotal ⟨x, z, f ≫ g⟩ = e₁.comp e₂ he := by
        rintro _ _ he rfl rfl
        refine (Prefunctor.mapTotal_mk _ _).trans ?_
        refine Eq.trans ?_ (Quiver.Total.comp_congr (Prefunctor.mapTotal_mk _ _).symm
          (Prefunctor.mapTotal_mk _ _).symm rfl he)
        rw [Quiver.Total.comp_def]
        exact Quiver.Total.ext rfl rfl (heq_of_eq (by
          simp only [eqToHom_refl, Category.id_comp]; exact φ.toFun.map_comp f g))
      exact hcomp_eq _ _ _ (φ.totalHomeomorph_apply _) (φ.totalHomeomorph_apply _)
    rw [hcomm]
    exact TauCeti.IsTopologicalGroupoid.continuous_comp.comp
      (((φ.totalHomeomorph.continuous.comp
        (continuous_fst.comp continuous_subtype_val)).prodMk
        (φ.totalHomeomorph.continuous.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  exact ⟨hs_cont, ht_cont, hu_cont, hinv_cont, hcomp_cont⟩

/-! ### 1. Imprimitivity Groupoid `(Z *_s Z) / E'` (`main.tex:1540–1562`) -/

section ImprimitivityGroupoid

variable {E E' Z : Type*} [Category E] [IsGroupoid E] [TopologicalSpace E]
  [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
  [Category E'] [IsGroupoid E'] [TopologicalSpace E']
  [TopologicalSpace (Quiver.Total E')] [IsOpenGroupoid E']
  [TopologicalSpace Z] (eqZ : GroupoidEquivalence E E' Z)

/-- Fiber product `Z *_s Z = { (z, w) ∈ Z × Z | s_Z(z) = s_Z(w) }` (`main.tex:1541`). -/
abbrev ImpPair : Type _ :=
  { p : Z × Z // eqZ.right.anchor p.1 = eqZ.right.anchor p.2 }

/-- Diagonal right `E'`-orbit equivalence relation `(z, w) ≈ (z · e', w · e')` on `Z *_s Z`. -/
def impSetoid : Setoid (ImpPair eqZ) where
  r p₁ p₂ :=
    ∃ (e' : Quiver.Total E') (h : eqZ.right.anchor p₁.1.1 = e'.right),
      eqZ.right.smul p₁.1.1 e' h = p₂.1.1 ∧
      eqZ.right.smul p₁.1.2 e' (p₁.2.symm.trans h) = p₂.1.2
  iseqv :=
    { refl p := ⟨⟨eqZ.right.anchor p.1.1, eqZ.right.anchor p.1.1, 𝟙 (eqZ.right.anchor p.1.1)⟩,
        rfl, eqZ.right.act_one p.1.1, by
          have hid : (⟨eqZ.right.anchor p.1.1, eqZ.right.anchor p.1.1,
              𝟙 (eqZ.right.anchor p.1.1)⟩ : Quiver.Total E') =
              ⟨eqZ.right.anchor p.1.2, eqZ.right.anchor p.1.2, 𝟙 (eqZ.right.anchor p.1.2)⟩ := by
            have h := p.2; generalize eqZ.right.anchor p.1.1 = u at h ⊢; subst h; rfl
          exact (right_smul_congr eqZ rfl hid (p.2.symm.trans rfl) rfl).trans
            (eqZ.right.act_one p.1.2)⟩
      symm := by
        rintro p₁ p₂ ⟨e', h, hw₁, hw₂⟩
        let einv : Quiver.Total E' := ⟨e'.right, e'.left, inv e'.hom⟩
        have hr : eqZ.right.anchor p₂.1.1 = einv.right :=
          hw₁ ▸ eqZ.right.anchor_smul p₁.1.1 e' h
        refine ⟨einv, hr, ?_, ?_⟩
        · exact (right_smul_congr eqZ hw₁.symm rfl hr (eqZ.right.anchor_smul p₁.1.1 e' h)).trans
            (eqZ.right.smul_inv_smul p₁.1.1 e' h)
        · exact (right_smul_congr eqZ hw₂.symm rfl (p₂.2.symm.trans hr)
            (eqZ.right.anchor_smul p₁.1.2 e' (p₁.2.symm.trans h))).trans
            (eqZ.right.smul_inv_smul p₁.1.2 e' (p₁.2.symm.trans h))
      trans := by
        rintro p₁ p₂ p₃ ⟨e₁, h₁, hw₁, hw₂⟩ ⟨e₂, h₂, hu₁, hu₂⟩
        have h21 : e₂.right = e₁.left := by
          rw [← h₂, ← hw₁]; exact eqZ.right.anchor_smul p₁.1.1 e₁ h₁
        refine ⟨e₂.comp e₁ h21, h₁.trans (Quiver.Total.comp_right e₂ e₁ h21).symm, ?_, ?_⟩
        · refine (eqZ.right.act_comp p₁.1.1 e₂ e₁ h21 h₁).trans ?_
          exact (right_smul_congr eqZ hw₁ rfl _ h₂).trans hu₁
        · refine (eqZ.right.act_comp p₁.1.2 e₂ e₁ h21 (p₁.2.symm.trans h₁)).trans ?_
          exact (right_smul_congr eqZ hw₂ rfl _ (p₂.2.symm.trans h₂)).trans hu₂ }

/-- The imprimitivity groupoid `(Z *_s Z) / E'` (`main.tex:1541`) with object space `Z / E'`. -/
structure ImpGroupoid : Type _ where
  /-- Underlying `E'`-orbit class in `Z / E'`. -/
  toQuot : Quotient eqZ.right.orbitSetoid

namespace ImpGroupoid

/-- Left object projection `s([z, w]) = z · E'`. -/
def impLeft : Quotient (impSetoid eqZ) → ImpGroupoid eqZ :=
  Quotient.lift (fun p ↦ ⟨Quotient.mk eqZ.right.orbitSetoid p.1.1⟩) fun _ _ ⟨e', h, hw₁, _⟩ ↦
    congrArg ImpGroupoid.mk (Quotient.sound ⟨e', h, hw₁⟩)

/-- Right object projection `r([z, w]) = w · E'`. -/
def impRight : Quotient (impSetoid eqZ) → ImpGroupoid eqZ :=
  Quotient.lift (fun p ↦ ⟨Quotient.mk eqZ.right.orbitSetoid p.1.2⟩) fun p₁ _ ⟨e', h, _, hw₂⟩ ↦
    congrArg ImpGroupoid.mk (Quotient.sound ⟨e', p₁.2.symm.trans h, hw₂⟩)

/-- Canonical map `(Z *_s Z) / E' → Quiver.Total E` sending `[z, w]` to the unique arrow `e` in `E`
with `e · z = w`. -/
noncomputable def toTotalE : Quotient (impSetoid eqZ) → Quiver.Total E :=
  Quotient.lift
    (fun p ↦ eqZ.left.trans ⟨(p.1.2, p.1.1), (eqZ.right_anchor_eq_iff p.1.2 p.1.1).mp p.2.symm⟩)
    fun p₁ p₂ ⟨e', h, hw₁, hw₂⟩ ↦ by
      let pair₁ : { pair : Z × Z // eqZ.left.orbitSetoid pair.1 pair.2 } :=
        ⟨(p₁.1.2, p₁.1.1), (eqZ.right_anchor_eq_iff p₁.1.2 p₁.1.1).mp p₁.2.symm⟩
      let pair₂ : { pair : Z × Z // eqZ.left.orbitSetoid pair.1 pair.2 } :=
        ⟨(p₂.1.2, p₂.1.1), (eqZ.right_anchor_eq_iff p₂.1.2 p₂.1.1).mp p₂.2.symm⟩
      have hleft : (eqZ.left.trans pair₁).left = eqZ.left.anchor p₂.1.1 :=
        (eqZ.left.trans_left pair₁).trans ((eqZ.left_anchor_eq_iff p₁.1.1 p₂.1.1).mpr ⟨e', h, hw₁⟩)
      refine eqZ.left.trans_unique eqZ.left_free pair₂ (eqZ.left.trans pair₁) hleft ?_
      have hcomm := eqZ.smul_comm (eqZ.left.trans pair₁) p₁.1.1 e' (eqZ.left.trans_left pair₁) h
      have hcomm_lhs : eqZ.right.smul
            (eqZ.left.smul (eqZ.left.trans pair₁) p₁.1.1 (eqZ.left.trans_left pair₁)) e'
            ((eqZ.right_anchor_left_smul _ _ _).trans h) =
          p₂.1.2 :=
        (right_smul_congr eqZ (eqZ.left.trans_smul pair₁) rfl _ (p₁.2.symm.trans h)).trans hw₂
      have hcomm_rhs : eqZ.left.smul (eqZ.left.trans pair₁)
            (eqZ.right.smul p₁.1.1 e' h)
            ((eqZ.left.trans_left pair₁).trans (eqZ.left_anchor_right_smul p₁.1.1 e' h).symm) =
          eqZ.left.smul (eqZ.left.trans pair₁) p₂.1.1 hleft :=
        left_smul_congr eqZ rfl hw₁ _ hleft
      exact hcomm_rhs.symm.trans (hcomm.symm.trans hcomm_lhs)

omit [IsOpenGroupoid E] [IsOpenGroupoid E'] in
/-- Source of `toTotalE eqZ a` agrees with `impLeft eqZ a` under `leftQuotientHomeomorph`. -/
theorem toTotalE_left (a : Quotient (impSetoid eqZ)) :
    (toTotalE eqZ a).left = eqZ.leftQuotientHomeomorph (impLeft eqZ a).toQuot := by
  induction a using Quotient.inductionOn with | h p => exact eqZ.left.trans_left _

omit [IsOpenGroupoid E] [IsOpenGroupoid E'] in
/-- Target of `toTotalE eqZ a` agrees with `impRight eqZ a` under `leftQuotientHomeomorph`. -/
theorem toTotalE_right (a : Quotient (impSetoid eqZ)) :
    (toTotalE eqZ a).right = eqZ.leftQuotientHomeomorph (impRight eqZ a).toQuot := by
  induction a using Quotient.inductionOn with | h p =>
  exact (eqZ.left.anchor_smul _ p.1.1 (eqZ.left.trans_left _)).symm.trans
    (congrArg eqZ.left.anchor (eqZ.left.trans_smul _))

omit [IsOpenGroupoid E] [IsOpenGroupoid E'] in
/-- Bijectivity of `toTotalE eqZ`. -/
theorem toTotalE_bijective : Function.Bijective (toTotalE eqZ) := by
  refine ⟨fun a₁ a₂ h ↦ ?_, fun e ↦ ?_⟩
  · induction a₁ using Quotient.inductionOn with | h p₁ =>
    induction a₂ using Quotient.inductionOn with | h p₂ =>
    have hl : eqZ.left.anchor p₁.1.1 = eqZ.left.anchor p₂.1.1 :=
      (eqZ.left.trans_left _).symm.trans
        ((congrArg Quiver.Total.left h).trans (eqZ.left.trans_left _))
    obtain ⟨e', he', hw₁⟩ := (eqZ.left_anchor_eq_iff p₁.1.1 p₂.1.1).mp hl
    have hcomm := eqZ.smul_comm (eqZ.left.trans ⟨(p₁.1.2, p₁.1.1),
        (eqZ.right_anchor_eq_iff p₁.1.2 p₁.1.1).mp p₁.2.symm⟩) p₁.1.1 e'
      (eqZ.left.trans_left _) he'
    have hcomm1 : eqZ.right.smul p₁.1.2 e' (p₁.2.symm.trans he') =
        eqZ.left.smul (eqZ.left.trans ⟨(p₁.1.2, p₁.1.1),
          (eqZ.right_anchor_eq_iff p₁.1.2 p₁.1.1).mp p₁.2.symm⟩) p₂.1.1
          ((eqZ.left.trans_left _).trans hl) :=
      (right_smul_congr eqZ (eqZ.left.trans_smul _).symm rfl (p₁.2.symm.trans he') _).trans
        (hcomm.trans (left_smul_congr eqZ rfl hw₁ _ ((eqZ.left.trans_left _).trans hl)))
    have hact2 : eqZ.left.smul (eqZ.left.trans ⟨(p₁.1.2, p₁.1.1),
          (eqZ.right_anchor_eq_iff p₁.1.2 p₁.1.1).mp p₁.2.symm⟩) p₂.1.1
        ((eqZ.left.trans_left _).trans hl) = p₂.1.2 :=
      (left_smul_congr eqZ h rfl ((eqZ.left.trans_left _).trans hl)
        (eqZ.left.trans_left _)).trans (eqZ.left.trans_smul _)
    exact Quotient.sound ⟨e', he', hw₁, hcomm1.trans hact2⟩
  · obtain ⟨z, hz⟩ := eqZ.surjective_left_anchor e.left
    let w := eqZ.left.smul e z hz.symm
    have hzw : eqZ.right.anchor z = eqZ.right.anchor w :=
      (eqZ.right_anchor_left_smul e z hz.symm).symm
    refine ⟨Quotient.mk _ ⟨(z, w), hzw⟩, ?_⟩
    exact (eqZ.left.trans_unique eqZ.left_free
      ⟨(w, z), (eqZ.right_anchor_eq_iff w z).mp hzw.symm⟩ e hz.symm rfl).symm

/-- Canonical homeomorphism `(Z *_s Z) / E' ≃ₜ Quiver.Total E`. -/
noncomputable def toTotalEHomeomorph : Quotient (impSetoid eqZ) ≃ₜ Quiver.Total E :=
  have := eqZ.locallyCompactSpace; have := eqZ.t2Space
  let eEquiv := Equiv.ofBijective (toTotalE eqZ) (toTotalE_bijective eqZ)
  have hcont : Continuous eEquiv :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      ((eqZ.left.continuous_trans eqZ.left_free eqZ.left_proper).comp
        (Continuous.subtype_mk
          ((continuous_snd.comp continuous_subtype_val).prodMk
            (continuous_fst.comp continuous_subtype_val))
          fun p : ImpPair eqZ ↦ (eqZ.right_anchor_eq_iff p.1.2 p.1.1).mp p.2.symm))
  have hinv_cont : Continuous eEquiv.symm := by
    rw [continuous_iff_continuousAt]; intro e₀
    obtain ⟨z₀, hz₀⟩ := eqZ.surjective_left_anchor e₀.left
    let w₀ := eqZ.left.smul e₀ z₀ hz₀.symm
    have hzw₀ : eqZ.right.anchor z₀ = eqZ.right.anchor w₀ :=
      (eqZ.right_anchor_left_smul e₀ z₀ hz₀.symm).symm
    have he₀ : eEquiv.symm e₀ = Quotient.mk (impSetoid eqZ) ⟨(z₀, w₀), hzw₀⟩ :=
      eEquiv.injective ((eEquiv.apply_symm_apply e₀).trans
        (eqZ.left.trans_unique eqZ.left_free
          ⟨(w₀, z₀), (eqZ.right_anchor_eq_iff w₀ z₀).mp hzw₀.symm⟩ e₀ hz₀.symm rfl))
    rw [ContinuousAt, he₀]; intro W hW; rw [Filter.mem_map]
    let mapPair : LeftActionPair E eqZ.left.anchor → Quotient (impSetoid eqZ) := fun q ↦
      Quotient.mk (impSetoid eqZ)
        ⟨(q.1.2, eqZ.left.act q), (eqZ.right_anchor_left_smul q.1.1 q.1.2 q.2).symm⟩
    have hmap_cont : Continuous mapPair :=
      continuous_quotient_mk'.comp
        (((continuous_snd.comp continuous_subtype_val).prodMk
          eqZ.left.continuous_act).subtype_mk _)
    let pair0 : LeftActionPair E eqZ.left.anchor := ⟨(e₀, z₀), hz₀.symm⟩
    obtain ⟨U₀, hU₀, hU₀W⟩ := Filter.mem_comap.mp
      (nhds_induced (Subtype.val : LeftActionPair E eqZ.left.anchor → _) pair0 ▸
        (hmap_cont.continuousAt (x := pair0)).preimage_mem_nhds hW)
    obtain ⟨U_E, hU_E, U_Z, hU_Z, hU_prod⟩ := mem_nhds_prod_iff.mp hU₀
    refine Filter.mem_of_superset (Filter.inter_mem hU_E
      (TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.preimage_mem_nhds
        (hz₀ ▸ eqZ.isOpenMap_left_anchor.image_mem_nhds hU_Z))) ?_
    rintro e ⟨heU, z, hzU, hze⟩
    have heq : eEquiv.symm e = mapPair ⟨(e, z), hze.symm⟩ :=
      eEquiv.injective ((eEquiv.apply_symm_apply e).trans
        (eqZ.left.trans_unique eqZ.left_free
          ⟨(eqZ.left.smul e z hze.symm, z),
            (eqZ.right_anchor_eq_iff (eqZ.left.smul e z hze.symm) z).mp
              (eqZ.right_anchor_left_smul e z hze.symm)⟩
          e hze.symm rfl))
    rw [Set.mem_preimage, heq]
    exact hU₀W (hU_prod (Set.mk_mem_prod heU hzU))
  { toEquiv := eEquiv
    continuous_toFun := hcont
    continuous_invFun := hinv_cont }

omit [IsOpenGroupoid E'] in
@[simp]
theorem toTotalEHomeomorph_apply (a : Quotient (impSetoid eqZ)) :
    toTotalEHomeomorph eqZ a = toTotalE eqZ a := by
  rfl

/-- Morphisms of `ImpGroupoid eqZ`: classes in `(Z *_s Z) / E'` with prescribed endpoints. -/
@[ext]
structure ImpHom (qx qy : ImpGroupoid eqZ) : Type _ where
  /-- Underlying equivalence class in `(Z *_s Z) / E'`. -/
  val : Quotient (impSetoid eqZ)
  /-- Source object `s(val) = qx`. -/
  left_eq : impLeft eqZ val = qx
  /-- Target object `r(val) = qy`. -/
  right_eq : impRight eqZ val = qy

/-- Category structure on `ImpGroupoid eqZ` (`\eqref{eq:13}`, `main.tex:1541–1557`). -/
noncomputable instance instCategory : Category (ImpGroupoid eqZ) where
  Hom qx qy := ImpHom eqZ qx qy
  id qx :=
    ⟨(toTotalEHomeomorph eqZ).symm ⟨eqZ.leftQuotientHomeomorph qx.toQuot,
        eqZ.leftQuotientHomeomorph qx.toQuot, 𝟙 (eqZ.leftQuotientHomeomorph qx.toQuot)⟩,
      congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
        ((toTotalE_left eqZ _).symm.trans (congrArg Quiver.Total.left
          ((toTotalEHomeomorph eqZ).apply_symm_apply _)))),
      congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
        ((toTotalE_right eqZ _).symm.trans (congrArg Quiver.Total.right
          ((toTotalEHomeomorph eqZ).apply_symm_apply _))))⟩
  comp {qx qy qz} f g :=
    ⟨(toTotalEHomeomorph eqZ).symm
        ((toTotalE eqZ f.val).comp (toTotalE eqZ g.val)
          ((toTotalE_right eqZ f.val).trans
            ((congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                (f.right_eq.trans g.left_eq.symm)).trans
              (toTotalE_left eqZ g.val).symm))),
      congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
        ((toTotalE_left eqZ _).symm.trans ((congrArg Quiver.Total.left
          ((toTotalEHomeomorph eqZ).apply_symm_apply _)).trans
            ((Quiver.Total.comp_left _ _ _).trans
              ((toTotalE_left eqZ f.val).trans
                (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                  f.left_eq)))))),
      congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
        ((toTotalE_right eqZ _).symm.trans ((congrArg Quiver.Total.right
          ((toTotalEHomeomorph eqZ).apply_symm_apply _)).trans
            ((Quiver.Total.comp_right _ _ _).trans
              ((toTotalE_right eqZ g.val).trans
                (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                  g.right_eq))))))⟩
  id_comp {qx qy} f := by
    refine ImpHom.ext ((toTotalE_bijective eqZ).injective ?_)
    have happly : ∀ c : Quiver.Total E,
        toTotalE eqZ ((toTotalEHomeomorph eqZ).symm c) = c := fun c ↦
      (toTotalEHomeomorph eqZ).apply_symm_apply c
    dsimp only; refine (happly _).trans ?_
    obtain ⟨u, v, φ, hf⟩ : ∃ u v φ, toTotalE eqZ f.val = ⟨u, v, φ⟩ := ⟨_, _, _, rfl⟩
    have hu : eqZ.leftQuotientHomeomorph qx.toQuot = u :=
      (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
          f.left_eq.symm).trans
        ((toTotalE_left eqZ f.val).symm.trans (congrArg Quiver.Total.left hf))
    subst hu
    refine (Quiver.Total.comp_congr (happly _) hf _ rfl).trans ?_
    rw [Quiver.Total.comp_def]
    refine Eq.trans ?_ hf.symm
    simp only [eqToHom_refl, Category.id_comp]
  comp_id {qx qy} f := by
    refine ImpHom.ext ((toTotalE_bijective eqZ).injective ?_)
    have happly : ∀ c : Quiver.Total E,
        toTotalE eqZ ((toTotalEHomeomorph eqZ).symm c) = c := fun c ↦
      (toTotalEHomeomorph eqZ).apply_symm_apply c
    dsimp only; refine (happly _).trans ?_
    obtain ⟨u, v, φ, hf⟩ : ∃ u v φ, toTotalE eqZ f.val = ⟨u, v, φ⟩ := ⟨_, _, _, rfl⟩
    have hv : eqZ.leftQuotientHomeomorph qy.toQuot = v :=
      (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
          f.right_eq.symm).trans
        ((toTotalE_right eqZ f.val).symm.trans (congrArg Quiver.Total.right hf))
    subst hv
    refine (Quiver.Total.comp_congr hf (happly _) _ rfl).trans ?_
    rw [Quiver.Total.comp_def]
    refine Eq.trans ?_ hf.symm
    simp only [eqToHom_refl, Category.comp_id]
  assoc f g h := ImpHom.ext ((toTotalE_bijective eqZ).injective (by
    have happly : ∀ c : Quiver.Total E,
        toTotalE eqZ ((toTotalEHomeomorph eqZ).symm c) = c := fun c ↦
      (toTotalEHomeomorph eqZ).apply_symm_apply c
    let hfg : (toTotalE eqZ f.val).right = (toTotalE eqZ g.val).left :=
      (toTotalE_right eqZ f.val).trans
        ((congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
          (f.right_eq.trans g.left_eq.symm)).trans (toTotalE_left eqZ g.val).symm)
    let hgh : (toTotalE eqZ g.val).right = (toTotalE eqZ h.val).left :=
      (toTotalE_right eqZ g.val).trans
        ((congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
          (g.right_eq.trans h.left_eq.symm)).trans (toTotalE_left eqZ h.val).symm)
    dsimp only
    refine (happly _).trans ((total_comp_congr_left (happly _) _).trans
      ((total_comp_assoc _ _ _ hfg hgh).trans ?_))
    exact (total_comp_congr_right (happly ((toTotalE eqZ g.val).comp (toTotalE eqZ h.val) hgh))
      _).symm.trans (happly _).symm))

/-- Groupoid structure on `ImpGroupoid eqZ` (`[z, w]⁻¹ = [w, z]`, `main.tex:1543`). -/
noncomputable instance instIsGroupoid : IsGroupoid (ImpGroupoid eqZ) where
  all_isIso {qx qy} (f : ImpHom eqZ qx qy) := by
    let finv : ImpHom eqZ qy qx :=
      ⟨(toTotalEHomeomorph eqZ).symm
          ⟨(toTotalE eqZ f.val).right, (toTotalE eqZ f.val).left, inv (toTotalE eqZ f.val).hom⟩,
        congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
          ((toTotalE_left eqZ _).symm.trans ((congrArg Quiver.Total.left
            ((toTotalEHomeomorph eqZ).apply_symm_apply _)).trans
              ((toTotalE_right eqZ f.val).trans
                (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                  f.right_eq))))),
        congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
          ((toTotalE_right eqZ _).symm.trans ((congrArg Quiver.Total.right
            ((toTotalEHomeomorph eqZ).apply_symm_apply _)).trans
              ((toTotalE_left eqZ f.val).trans
                (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                  f.left_eq)))))⟩
    have happly : ∀ c : Quiver.Total E,
        toTotalE eqZ ((toTotalEHomeomorph eqZ).symm c) = c := fun c ↦
      (toTotalEHomeomorph eqZ).apply_symm_apply c
    refine ⟨⟨finv, ImpHom.ext ((toTotalE_bijective eqZ).injective ?_),
        ImpHom.ext ((toTotalE_bijective eqZ).injective ?_)⟩⟩
    · dsimp only [CategoryStruct.comp, CategoryStruct.id]
      refine (happly _).trans (Eq.trans ?_ (happly (⟨eqZ.leftQuotientHomeomorph qx.toQuot,
        eqZ.leftQuotientHomeomorph qx.toQuot,
        𝟙 (eqZ.leftQuotientHomeomorph qx.toQuot)⟩ : Quiver.Total E)).symm)
      obtain ⟨u, v, φ, hf⟩ : ∃ u v φ, toTotalE eqZ f.val = ⟨u, v, φ⟩ := ⟨_, _, _, rfl⟩
      have hu : eqZ.leftQuotientHomeomorph qx.toQuot = u :=
        (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
            f.left_eq.symm).trans
          ((toTotalE_left eqZ f.val).symm.trans (congrArg Quiver.Total.left hf))
      have hfinv : (⟨(toTotalE eqZ f.val).right, (toTotalE eqZ f.val).left,
          inv (toTotalE eqZ f.val).hom⟩ : Quiver.Total E) = ⟨v, u, inv φ⟩ :=
        congrArg (fun e : Quiver.Total E ↦ (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total E)) hf
      subst hu
      refine (Quiver.Total.comp_congr hf ((happly _).trans hfinv) _ rfl).trans ?_
      rw [Quiver.Total.comp_def]; simp
    · dsimp only [CategoryStruct.comp, CategoryStruct.id]
      refine (happly _).trans (Eq.trans ?_ (happly (⟨eqZ.leftQuotientHomeomorph qy.toQuot,
        eqZ.leftQuotientHomeomorph qy.toQuot,
        𝟙 (eqZ.leftQuotientHomeomorph qy.toQuot)⟩ : Quiver.Total E)).symm)
      obtain ⟨u, v, φ, hf⟩ : ∃ u v φ, toTotalE eqZ f.val = ⟨u, v, φ⟩ := ⟨_, _, _, rfl⟩
      have hv : eqZ.leftQuotientHomeomorph qy.toQuot = v :=
        (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
            f.right_eq.symm).trans
          ((toTotalE_right eqZ f.val).symm.trans (congrArg Quiver.Total.right hf))
      have hfinv : (⟨(toTotalE eqZ f.val).right, (toTotalE eqZ f.val).left,
          inv (toTotalE eqZ f.val).hom⟩ : Quiver.Total E) = ⟨v, u, inv φ⟩ :=
        congrArg (fun e : Quiver.Total E ↦ (⟨e.right, e.left, inv e.hom⟩ : Quiver.Total E)) hf
      subst hv
      refine (Quiver.Total.comp_congr ((happly _).trans hfinv) hf _ rfl).trans ?_
      rw [Quiver.Total.comp_def]; simp

/-- Quotient topology on the unit space `Z / E'` of `ImpGroupoid eqZ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ImpGroupoid eqZ) :=
  TopologicalSpace.induced (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
    inferInstance

/-- Canonical equivalence `Quiver.Total (ImpGroupoid eqZ) ≃ Quotient (impSetoid eqZ)`. -/
def totalQuotEquiv : Quiver.Total (ImpGroupoid eqZ) ≃ Quotient (impSetoid eqZ) where
  toFun a := a.hom.val
  invFun q := ⟨impLeft eqZ q, impRight eqZ q, ⟨q, rfl, rfl⟩⟩
  left_inv := fun ⟨_, _, ⟨_, rfl, rfl⟩⟩ ↦ rfl
  right_inv _ := rfl

/-- Quotient topology on total arrows of `ImpGroupoid eqZ`. -/
noncomputable instance instTopologicalSpaceTotal :
    TopologicalSpace (Quiver.Total (ImpGroupoid eqZ)) :=
  TopologicalSpace.induced (totalQuotEquiv eqZ) inferInstance

/-- Canonical topological groupoid isomorphism `TopGroupoidIso (ImpGroupoid eqZ) E`. -/
noncomputable def topGroupoidIso : TopGroupoidIso (ImpGroupoid eqZ) E :=
  have := eqZ.locallyCompactSpace; have := eqZ.t2Space
  have happly : ∀ c : Quiver.Total E,
      toTotalE eqZ ((toTotalEHomeomorph eqZ).symm c) = c := fun c ↦
    (toTotalEHomeomorph eqZ).apply_symm_apply c
  let F : ImpGroupoid eqZ ⥤ E :=
    { obj := fun q ↦ eqZ.leftQuotientHomeomorph q.toQuot
      map := fun {qx qy} (f : ImpHom eqZ qx qy) ↦
        Quiver.homOfEq (toTotalE eqZ f.val).hom
          ((toTotalE_left eqZ f.val).trans
            (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.left_eq))
          ((toTotalE_right eqZ f.val).trans
            (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.right_eq))
      map_id := fun qx ↦ by
        dsimp only [CategoryStruct.id]
        have h1 : toTotalE eqZ ((toTotalEHomeomorph eqZ).symm
            ⟨eqZ.leftQuotientHomeomorph qx.toQuot, eqZ.leftQuotientHomeomorph qx.toQuot,
              𝟙 (eqZ.leftQuotientHomeomorph qx.toQuot)⟩) =
            ⟨eqZ.leftQuotientHomeomorph qx.toQuot, eqZ.leftQuotientHomeomorph qx.toQuot,
              𝟙 (eqZ.leftQuotientHomeomorph qx.toQuot)⟩ := happly _
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans (Quiver.Total.mk.inj h1).2.2)
      map_comp := fun {qx qy qz} (f : ImpHom eqZ qx qy) (g : ImpHom eqZ qy qz) ↦ by
        dsimp only [CategoryStruct.comp]
        have hfg : (toTotalE eqZ f.val).right = (toTotalE eqZ g.val).left :=
          (toTotalE_right eqZ f.val).trans
            ((congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                (f.right_eq.trans g.left_eq.symm)).trans
              (toTotalE_left eqZ g.val).symm)
        have h1 : toTotalE eqZ ((toTotalEHomeomorph eqZ).symm
            ((toTotalE eqZ f.val).comp (toTotalE eqZ g.val) hfg)) =
            (toTotalE eqZ f.val).comp (toTotalE eqZ g.val) hfg := happly _
        obtain ⟨u₁, v₁, φ₁, hf⟩ : ∃ u₁ v₁ φ₁, toTotalE eqZ f.val = ⟨u₁, v₁, φ₁⟩ := ⟨_, _, _, rfl⟩
        obtain ⟨u₂, v₂, φ₂, hg⟩ : ∃ u₂ v₂ φ₂, toTotalE eqZ g.val = ⟨u₂, v₂, φ₂⟩ := ⟨_, _, _, rfl⟩
        have hu₁ : u₁ = eqZ.leftQuotientHomeomorph qx.toQuot :=
          (congrArg Quiver.Total.left hf).symm.trans ((toTotalE_left eqZ f.val).trans
            (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.left_eq))
        have hv₁ : v₁ = eqZ.leftQuotientHomeomorph qy.toQuot :=
          (congrArg Quiver.Total.right hf).symm.trans ((toTotalE_right eqZ f.val).trans
            (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.right_eq))
        have hu₂ : u₂ = eqZ.leftQuotientHomeomorph qy.toQuot :=
          (congrArg Quiver.Total.left hg).symm.trans ((toTotalE_left eqZ g.val).trans
            (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) g.left_eq))
        have hv₂ : v₂ = eqZ.leftQuotientHomeomorph qz.toQuot :=
          (congrArg Quiver.Total.right hg).symm.trans ((toTotalE_right eqZ g.val).trans
            (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) g.right_eq))
        subst hu₁; subst hv₁; subst hu₂; subst hv₂
        have hf_hom : Quiver.homOfEq (toTotalE eqZ f.val).hom
            ((toTotalE_left eqZ f.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.left_eq))
            ((toTotalE_right eqZ f.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                f.right_eq)) = φ₁ :=
          eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans (Quiver.Total.mk.inj hf).2.2)
        have hg_hom : Quiver.homOfEq (toTotalE eqZ g.val).hom
            ((toTotalE_left eqZ g.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) g.left_eq))
            ((toTotalE_right eqZ g.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                g.right_eq)) = φ₂ :=
          eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans (Quiver.Total.mk.inj hg).2.2)
        have hc : ((toTotalE eqZ f.val).comp (toTotalE eqZ g.val) hfg).hom ≍ φ₁ ≫ φ₂ := by
          refine (Quiver.Total.mk.inj (Quiver.Total.comp_congr hf hg hfg rfl)).2.2.trans ?_
          rw [Quiver.Total.comp_def]; simp
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
          ((Quiver.Total.mk.inj h1).2.2.trans (by rw [hf_hom, hg_hom]; exact hc))) }
  let Finv : E ⥤ ImpGroupoid eqZ :=
    { obj := fun u ↦ ⟨eqZ.leftQuotientHomeomorph.symm u⟩
      map := fun {u v} φ ↦
        (⟨(toTotalEHomeomorph eqZ).symm ⟨u, v, φ⟩,
          congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
            ((toTotalE_left eqZ _).symm.trans ((congrArg Quiver.Total.left (happly ⟨u, v, φ⟩)).trans
              (eqZ.leftQuotientHomeomorph.apply_symm_apply u).symm))),
          congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.injective
            ((toTotalE_right eqZ _).symm.trans
              ((congrArg Quiver.Total.right (happly ⟨u, v, φ⟩)).trans
                (eqZ.leftQuotientHomeomorph.apply_symm_apply v).symm)))⟩ :
          ImpHom eqZ ⟨eqZ.leftQuotientHomeomorph.symm u⟩ ⟨eqZ.leftQuotientHomeomorph.symm v⟩)
      map_id := fun u ↦ ImpHom.ext (congrArg (toTotalEHomeomorph eqZ).symm (by
        have hid : ∀ {a b : E} (h : a = b),
            (⟨a, a, 𝟙 a⟩ : Quiver.Total E) = ⟨b, b, 𝟙 b⟩ := by rintro a _ rfl; rfl
        exact hid (eqZ.leftQuotientHomeomorph.apply_symm_apply u).symm))
      map_comp := fun {u v w} φ ψ ↦ ImpHom.ext (congrArg (toTotalEHomeomorph eqZ).symm (by
        change (⟨u, w, φ ≫ ψ⟩ : Quiver.Total E) =
          (toTotalE eqZ ((toTotalEHomeomorph eqZ).symm ⟨u, v, φ⟩)).comp
            (toTotalE eqZ ((toTotalEHomeomorph eqZ).symm ⟨v, w, ψ⟩)) _
        have hcomp := Quiver.Total.comp_congr (happly ⟨u, v, φ⟩) (happly ⟨v, w, ψ⟩)
          ((congrArg Quiver.Total.right (happly ⟨u, v, φ⟩)).trans
            (congrArg Quiver.Total.left (happly ⟨v, w, ψ⟩)).symm) rfl
        refine Eq.trans ?_ hcomp.symm
        rw [Quiver.Total.comp_def]; simp)) }
  have hF_mapTotal : F.toPrefunctor.mapTotal =
      ⇑(toTotalEHomeomorph eqZ) ∘ ⇑(totalQuotEquiv eqZ) := by
    funext ⟨qx, qy, (f : ImpHom eqZ qx qy)⟩
    rw [Prefunctor.mapTotal_mk]
    exact Quiver.Total.ext
      ((toTotalE_left eqZ f.val).trans
        (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.left_eq)).symm
      ((toTotalE_right eqZ f.val).trans
        (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot) f.right_eq)).symm
      (Quiver.homOfEq_heq _ _ _)
  have hFinv_mapTotal : Finv.toPrefunctor.mapTotal =
      ⇑(totalQuotEquiv eqZ).symm ∘ ⇑(toTotalEHomeomorph eqZ).symm := by
    funext ⟨u, v, φ⟩
    rw [Prefunctor.mapTotal_mk]
    let f : ImpHom eqZ ⟨eqZ.leftQuotientHomeomorph.symm u⟩
        ⟨eqZ.leftQuotientHomeomorph.symm v⟩ := Finv.map φ
    have himp_heq : ∀ {a b a' b' : ImpGroupoid eqZ} (_ : a = a') (_ : b = b')
        (val : Quotient (impSetoid eqZ))
        (hl₁ : impLeft eqZ val = a) (hr₁ : impRight eqZ val = b)
        (hl₂ : impLeft eqZ val = a') (hr₂ : impRight eqZ val = b'),
        (⟨val, hl₁, hr₁⟩ : ImpHom eqZ a b) ≍ (⟨val, hl₂, hr₂⟩ : ImpHom eqZ a' b') := by
      rintro _ _ _ _ rfl rfl _ _ _ _ _; rfl
    exact Quiver.Total.ext f.left_eq.symm f.right_eq.symm
      (himp_heq f.left_eq.symm f.right_eq.symm _ _ _ _ _)
  { toFun := F
    invFun := Finv
    left_inv := CategoryTheory.Functor.ext
      (fun q ↦ congrArg ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.symm_apply_apply q.toQuot))
      (fun {qx qy} (f : ImpHom eqZ qx qy) ↦ by
        refine ImpHom.ext ((toTotalE_bijective eqZ).injective ?_)
        have htot_comp : ∀ {a b c : ImpGroupoid eqZ}
            (g₁ : a ⟶ b) (g₂ : b ⟶ c),
            toTotalE eqZ (g₁ ≫ g₂).val = (toTotalE eqZ g₁.val).comp (toTotalE eqZ g₂.val)
              ((toTotalE_right eqZ g₁.val).trans
                ((congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                    (g₁.right_eq.trans g₂.left_eq.symm)).trans
                  (toTotalE_left eqZ g₂.val).symm)) := fun g₁ g₂ ↦ by
          change toTotalE eqZ ((toTotalEHomeomorph eqZ).symm _) = _; exact happly _
        have htot_eqToHom : ∀ {a b : ImpGroupoid eqZ} (h : a = b),
            toTotalE eqZ (eqToHom h : a ⟶ b).val =
              ⟨eqZ.leftQuotientHomeomorph a.toQuot, eqZ.leftQuotientHomeomorph b.toQuot,
                eqToHom (congrArg (fun q : ImpGroupoid eqZ ↦
                  eqZ.leftQuotientHomeomorph q.toQuot) h)⟩ := by
          rintro a _ rfl; simp only [eqToHom_refl]; exact happly _
        have hlhs : toTotalE eqZ (Finv.map (F.map f)).val = toTotalE eqZ f.val :=
          (happly _).trans (Quiver.Total.ext
            ((toTotalE_left eqZ f.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦
                eqZ.leftQuotientHomeomorph q.toQuot) f.left_eq)).symm
            ((toTotalE_right eqZ f.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦
                eqZ.leftQuotientHomeomorph q.toQuot) f.right_eq)).symm
            (Quiver.homOfEq_heq _ _ _))
        have hrhs : toTotalE eqZ
            (eqToHom (congrArg ImpGroupoid.mk
                (eqZ.leftQuotientHomeomorph.symm_apply_apply qx.toQuot)) ≫
              (𝟭 (ImpGroupoid eqZ)).map f ≫
              eqToHom (congrArg ImpGroupoid.mk
                (eqZ.leftQuotientHomeomorph.symm_apply_apply qy.toQuot)).symm).val =
            toTotalE eqZ f.val := by
          obtain ⟨u, v, φ, hf⟩ : ∃ u v φ, toTotalE eqZ f.val = ⟨u, v, φ⟩ := ⟨_, _, _, rfl⟩
          have h1 := htot_comp
            (eqToHom (congrArg ImpGroupoid.mk
              (eqZ.leftQuotientHomeomorph.symm_apply_apply qx.toQuot)))
            ((𝟭 (ImpGroupoid eqZ)).map f ≫
              eqToHom (congrArg ImpGroupoid.mk
                (eqZ.leftQuotientHomeomorph.symm_apply_apply qy.toQuot)).symm)
          have h2 := htot_comp ((𝟭 (ImpGroupoid eqZ)).map f)
            (eqToHom (congrArg ImpGroupoid.mk
              (eqZ.leftQuotientHomeomorph.symm_apply_apply qy.toQuot)).symm)
          have hL := htot_eqToHom (congrArg ImpGroupoid.mk
            (eqZ.leftQuotientHomeomorph.symm_apply_apply qx.toQuot))
          have hR := htot_eqToHom (congrArg ImpGroupoid.mk
            (eqZ.leftQuotientHomeomorph.symm_apply_apply qy.toQuot)).symm
          have hfu : u = eqZ.leftQuotientHomeomorph qx.toQuot :=
            (congrArg Quiver.Total.left hf).symm.trans ((toTotalE_left eqZ f.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                f.left_eq))
          have hfv : v = eqZ.leftQuotientHomeomorph qy.toQuot :=
            (congrArg Quiver.Total.right hf).symm.trans ((toTotalE_right eqZ f.val).trans
              (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                f.right_eq))
          subst hfu; subst hfv
          let mTot : Quiver.Total E :=
            ⟨eqZ.leftQuotientHomeomorph qx.toQuot, eqZ.leftQuotientHomeomorph qy.toQuot, φ⟩
          let rTot : Quiver.Total E :=
            ⟨eqZ.leftQuotientHomeomorph qy.toQuot,
              eqZ.leftQuotientHomeomorph
                (ImpGroupoid.mk (eqZ.leftQuotientHomeomorph.symm
                  (eqZ.leftQuotientHomeomorph qy.toQuot))).toQuot,
              eqToHom (congrArg (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)
                (congrArg ImpGroupoid.mk
                  (eqZ.leftQuotientHomeomorph.symm_apply_apply qy.toQuot)).symm)⟩
          have hsimp : ∀ {a' a b b' : E} (h1 : a' = a) (h2 : b = b') (ψ : a ⟶ b),
              (⟨a', a, eqToHom h1⟩ : Quiver.Total E).comp
                ((⟨a, b, ψ⟩ : Quiver.Total E).comp ⟨b, b', eqToHom h2⟩ rfl)
                (Quiver.Total.comp_left (⟨a, b, ψ⟩ : Quiver.Total E)
                  ⟨b, b', eqToHom h2⟩ rfl).symm = ⟨a, b, ψ⟩ := by
            rintro _ a b _ rfl rfl ψ; simp [Quiver.Total.comp_def]
          refine h1.trans ((Quiver.Total.comp_congr hL
            (h2.trans (Quiver.Total.comp_congr hf hR _ rfl)) _
            (Quiver.Total.comp_left mTot rTot rfl).symm).trans ?_)
          exact (hsimp _ _ φ).trans hf.symm
        exact hlhs.trans hrhs.symm)
    right_inv := CategoryTheory.Functor.ext (fun _ ↦ eqZ.leftQuotientHomeomorph.apply_symm_apply _)
      (fun {u v} φ ↦ by
        have hrhs : ∀ {u' v' : E} (h1 : u' = u) (h2 : v = v'),
            (eqToHom h1 ≫ (𝟭 E).map φ ≫ eqToHom h2 : u' ⟶ v') ≍ φ := by
          rintro _ _ rfl rfl; simp
        exact eq_of_heq ((Quiver.homOfEq_heq _ _ _).trans
          ((Quiver.Total.mk.inj (happly ⟨u, v, φ⟩)).2.2.trans (hrhs _ _).symm)))
    continuous_toFun :=
      ⟨continuous_induced_dom,
        by rw [hF_mapTotal]; exact (toTotalEHomeomorph eqZ).continuous.comp continuous_induced_dom⟩
    continuous_invFun :=
      ⟨continuous_induced_rng.mpr (by
          change Continuous (⇑eqZ.leftQuotientHomeomorph ∘ ⇑eqZ.leftQuotientHomeomorph.symm)
          rw [eqZ.leftQuotientHomeomorph.self_comp_symm]; exact continuous_id),
        by
          rw [hFinv_mapTotal]
          exact continuous_induced_rng.mpr
            (by simpa [Function.comp_def] using (toTotalEHomeomorph eqZ).symm.continuous)⟩ }

omit [IsOpenGroupoid E'] in
/-- `ImpGroupoid eqZ` is a locally compact Hausdorff open groupoid via `topGroupoidIso eqZ`. -/
instance instIsOpenGroupoid : IsOpenGroupoid (ImpGroupoid eqZ) :=
  let φ := topGroupoidIso eqZ
  have : TauCeti.IsTopologicalGroupoid (ImpGroupoid eqZ) := isTopologicalGroupoid_of_iso φ
  φ.symm.isOpenGroupoid_of_iso

omit [IsOpenGroupoid E'] in
/-- Named theorem alias for `ImpGroupoid.instIsOpenGroupoid`. -/
theorem isOpenGroupoid : IsOpenGroupoid (ImpGroupoid eqZ) := inferInstance

end ImpGroupoid

/-! ### 2. Induced `Circle`-Action on `ImpTwistGroupoid` (`\eqref{eq:4}`–`\eqref{eq:12}`) -/

/-- The imprimitivity groupoid `(Z *_s Z) / E'` equipped with the free compatible left
`Circle`-action induced by a groupoid twist `T' : GroupoidTwist G' E'`
(`\label{thm-muhwil-3.5}`, `main.tex:1564–1597`). -/
structure ImpTwistGroupoid {G' : Type*} [Category G'] [IsGroupoid G'] [TopologicalSpace G']
    [TopologicalSpace (Quiver.Total G')] (T' : GroupoidTwist G' E')
    (eqZ : GroupoidEquivalence E E' Z) : Type _ where
  /-- Underlying object in `ImpGroupoid eqZ = Z / E'`. -/
  toImp : ImpGroupoid eqZ

namespace ImpTwistGroupoid

section Instances

variable {G' : Type*} [Category G'] [IsGroupoid G'] [TopologicalSpace G']
  [TopologicalSpace (Quiver.Total G')] (T' : GroupoidTwist G' E')

/-- Category structure on `ImpTwistGroupoid T' eqZ` inherited from `ImpGroupoid eqZ`. -/
noncomputable instance instCategory : Category (ImpTwistGroupoid T' eqZ) where
  Hom qx qy := ImpGroupoid.ImpHom eqZ qx.toImp qy.toImp
  id qx := @CategoryStruct.id (ImpGroupoid eqZ) _ qx.toImp
  comp f g := @CategoryStruct.comp (ImpGroupoid eqZ) _ _ _ _ f g
  id_comp f := @Category.id_comp (ImpGroupoid eqZ) _ _ _ f
  comp_id f := @Category.comp_id (ImpGroupoid eqZ) _ _ _ f
  assoc f g h := @Category.assoc (ImpGroupoid eqZ) _ _ _ _ _ f g h

/-- Groupoid structure on `ImpTwistGroupoid T' eqZ` inherited from `ImpGroupoid eqZ`. -/
noncomputable instance instIsGroupoid : IsGroupoid (ImpTwistGroupoid T' eqZ) where
  all_isIso {qx qy} f :=
    let ⟨finv, h1, h2⟩ := @IsGroupoid.all_isIso (ImpGroupoid eqZ) _ _ qx.toImp qy.toImp f
    ⟨⟨finv, h1, h2⟩⟩

/-- Unit-space topology on `ImpTwistGroupoid T' eqZ` inherited from `ImpGroupoid eqZ`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ImpTwistGroupoid T' eqZ) :=
  TopologicalSpace.induced ImpTwistGroupoid.toImp inferInstance

/-- Canonical equivalence `Quiver.Total (ImpTwistGroupoid T' eqZ) ≃ Quotient (impSetoid eqZ)`. -/
def totalQuotEquiv : Quiver.Total (ImpTwistGroupoid T' eqZ) ≃ Quotient (impSetoid eqZ) where
  toFun a := a.hom.val
  invFun q := ⟨⟨ImpGroupoid.impLeft eqZ q⟩, ⟨ImpGroupoid.impRight eqZ q⟩, ⟨q, rfl, rfl⟩⟩
  left_inv := fun ⟨⟨_⟩, ⟨_⟩, ⟨_, rfl, rfl⟩⟩ ↦ rfl
  right_inv _ := rfl

/-- Total-arrow topology on `ImpTwistGroupoid T' eqZ` inherited from `ImpGroupoid eqZ`. -/
noncomputable instance instTopologicalSpaceTotal :
    TopologicalSpace (Quiver.Total (ImpTwistGroupoid T' eqZ)) :=
  TopologicalSpace.induced (totalQuotEquiv eqZ T') inferInstance

/-- Canonical isomorphism `ImpTwistGroupoid T' eqZ ≅ ImpGroupoid eqZ` of topological groupoids. -/
noncomputable def toImpIso : TopGroupoidIso (ImpTwistGroupoid T' eqZ) (ImpGroupoid eqZ) where
  toFun :=
    { obj := ImpTwistGroupoid.toImp
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  invFun :=
    { obj := ImpTwistGroupoid.mk
      map := fun f ↦ f
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  left_inv := CategoryTheory.Functor.ext (fun ⟨_⟩ ↦ rfl) (fun {qx qy} f ↦ by simp)
  right_inv := CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {qx qy} f ↦ by simp)
  continuous_toFun :=
    ⟨continuous_induced_dom,
      continuous_induced_rng.mpr (by
        change Continuous (⇑(ImpGroupoid.totalQuotEquiv eqZ) ∘
          (fun a : Quiver.Total (ImpTwistGroupoid T' eqZ) ↦
            (⟨a.left.toImp, a.right.toImp, a.hom⟩ : Quiver.Total (ImpGroupoid eqZ))))
        exact continuous_induced_dom)⟩
  continuous_invFun :=
    ⟨continuous_induced_rng.mpr continuous_id,
      continuous_induced_rng.mpr (by
        change Continuous (⇑(totalQuotEquiv eqZ T') ∘
          (fun a : Quiver.Total (ImpGroupoid eqZ) ↦
            (⟨⟨a.left⟩, ⟨a.right⟩, a.hom⟩ : Quiver.Total (ImpTwistGroupoid T' eqZ))))
        exact continuous_induced_dom)⟩

omit [IsOpenGroupoid E'] in
/-- Open groupoid structure on `ImpTwistGroupoid T' eqZ` inherited from `ImpGroupoid eqZ`. -/
instance instIsOpenGroupoid : IsOpenGroupoid (ImpTwistGroupoid T' eqZ) :=
  have : TauCeti.IsTopologicalGroupoid (ImpTwistGroupoid T' eqZ) :=
    isTopologicalGroupoid_of_iso (toImpIso eqZ T')
  (toImpIso eqZ T').symm.isOpenGroupoid_of_iso

/-- Canonical topological groupoid isomorphism `TopGroupoidIso (ImpTwistGroupoid T' eqZ) E`. -/
noncomputable def topGroupoidIso : TopGroupoidIso (ImpTwistGroupoid T' eqZ) E :=
  (toImpIso eqZ T').trans (ImpGroupoid.topGroupoidIso eqZ)

/-- Canonical homeomorphism identifying the unit space of
`CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)` with `Z / E'` (`main.tex:1534`). -/
noncomputable def unitHomeomorph :
    CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ) ≃ₜ Quotient eqZ.right.orbitSetoid where
  toFun u := u.toObj.toImp.toQuot
  invFun q := CircleGroupoidQuotient.ofObj ⟨⟨q⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    refine eqZ.leftQuotientHomeomorph.isInducing.continuous_iff.mpr ?_
    exact (continuous_induced_dom :
      Continuous (fun q : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph q.toQuot)).comp
      ((continuous_induced_dom :
        Continuous (ImpTwistGroupoid.toImp : ImpTwistGroupoid T' eqZ → ImpGroupoid eqZ)).comp
        (continuous_id :
          Continuous (fun u : CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ) ↦ u.toObj)))
  continuous_invFun :=
    continuous_induced_rng.mpr
      (continuous_induced_rng.mpr eqZ.leftQuotientHomeomorph.continuous)

/-- Auxiliary left `Circle`-action map on `Quiver.Total (ImpTwistGroupoid T' eqZ)`. -/
noncomputable def circleSMul (t : Circle)
    (a : Quiver.Total (ImpTwistGroupoid T' eqZ)) : Quiver.Total (ImpTwistGroupoid T' eqZ) :=
  (totalQuotEquiv eqZ T').symm
    (Quotient.liftOn (totalQuotEquiv eqZ T' a)
      (fun p ↦ Quotient.mk (impSetoid eqZ)
        ⟨(p.1.1, T'.rightCircleSMul eqZ.right p.1.2 t),
          p.2.trans (T'.anchor_rightCircleSMul eqZ.right p.1.2 t).symm⟩)
      fun p₁ p₂ ⟨e', h, hw₁, hw₂⟩ ↦ Quotient.sound ⟨e', h, hw₁, by
        dsimp only
        have hanc1 : eqZ.right.anchor p₁.1.2 = e'.right := p₁.2.symm.trans h
        have hcomp1 :=
          (eqZ.right.act_comp p₁.1.2 e' (T'.ι (T'.j.obj (eqZ.right.anchor p₁.1.2), t))
            (hanc1.symm.trans (T'.ι_left_j_obj (eqZ.right.anchor p₁.1.2) t).symm)
            (T'.ι_right_j_obj (eqZ.right.anchor p₁.1.2) t).symm).symm
        have hcomp2 :=
          (eqZ.right.act_comp p₁.1.2
            (T'.ι (T'.j.obj (eqZ.right.anchor (eqZ.right.smul p₁.1.2 e' hanc1)), t)) e'
            ((T'.ι_right_j_obj _ t).trans (eqZ.right.anchor_smul _ _ _)) hanc1).symm
        rw [← hw₂]; refine hcomp1.trans (Eq.trans ?_ hcomp2.symm)
        have hanc2 : eqZ.right.anchor (eqZ.right.smul p₁.1.2 e' hanc1) = e'.left :=
          eqZ.right.anchor_smul _ _ _
        have h1 : e'.comp (T'.ι (T'.j.obj (eqZ.right.anchor p₁.1.2), t))
              (hanc1.symm.trans (T'.ι_left_j_obj (eqZ.right.anchor p₁.1.2) t).symm) =
            e'.comp (T'.ι (T'.j.obj e'.right, t)) (T'.ι_left_j_obj e'.right t).symm :=
          Quiver.Total.comp_congr rfl (congrArg (fun x ↦ T'.ι (T'.j.obj x, t)) hanc1) _ _
        have h2 : (T'.ι (T'.j.obj (eqZ.right.anchor
              (eqZ.right.smul p₁.1.2 e' hanc1)), t)).comp e'
              ((T'.ι_right_j_obj _ t).trans hanc2) =
            (T'.ι (T'.j.obj e'.left, t)).comp e' (T'.ι_right_j_obj e'.left t) :=
          Quiver.Total.comp_congr (congrArg (fun x ↦ T'.ι (T'.j.obj x, t)) hanc2) rfl _ _
        exact right_smul_congr eqZ rfl (h1.trans ((T'.central e' t).symm.trans h2.symm)) _ _⟩)

/-- Left `Circle`-action on `Quiver.Total (ImpTwistGroupoid T' eqZ)`
(`\eqref{eq:8}`–`\eqref{eq:11}`, `main.tex:1564–1586`) induced by `T' : GroupoidTwist G' E'`:
`t • [z, w] = [z, w · t]`. -/
noncomputable instance instMulActionCircle :
    MulAction Circle (Quiver.Total (ImpTwistGroupoid T' eqZ)) where
  smul := circleSMul eqZ T'
  one_smul a := (totalQuotEquiv eqZ T').injective (by
    change totalQuotEquiv eqZ T' ((totalQuotEquiv eqZ T').symm _) = totalQuotEquiv eqZ T' a
    rw [(totalQuotEquiv eqZ T').apply_symm_apply]
    obtain ⟨p, hp⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' a)
    rw [← hp]
    exact Quotient.sound ⟨⟨eqZ.right.anchor p.1.1, eqZ.right.anchor p.1.1,
        𝟙 (eqZ.right.anchor p.1.1)⟩, rfl, eqZ.right.act_one p.1.1, by
      dsimp only
      have hid : (⟨eqZ.right.anchor p.1.1, eqZ.right.anchor p.1.1,
          𝟙 (eqZ.right.anchor p.1.1)⟩ : Quiver.Total E') =
          ⟨eqZ.right.anchor p.1.2, eqZ.right.anchor p.1.2, 𝟙 (eqZ.right.anchor p.1.2)⟩ := by
        have h := p.2; generalize eqZ.right.anchor p.1.1 = u at h ⊢; subst h; rfl
      exact (right_smul_congr eqZ (T'.rightCircleSMul_one eqZ.right p.1.2) hid _ rfl).trans
        (eqZ.right.act_one p.1.2)⟩)
  mul_smul t₁ t₂ a := (totalQuotEquiv eqZ T').injective (by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' a)
    have ht₂ : totalQuotEquiv eqZ T' (circleSMul eqZ T' t₂ a) = Quotient.mk (impSetoid eqZ)
        ⟨(p.1.1, T'.rightCircleSMul eqZ.right p.1.2 t₂),
          p.2.trans (T'.anchor_rightCircleSMul eqZ.right p.1.2 t₂).symm⟩ := by
      change totalQuotEquiv eqZ T' ((totalQuotEquiv eqZ T').symm _) = _
      rw [(totalQuotEquiv eqZ T').apply_symm_apply, ← hp]; rfl
    change totalQuotEquiv eqZ T'
        ((totalQuotEquiv eqZ T').symm (Quotient.liftOn (totalQuotEquiv eqZ T' a) _ _)) =
      totalQuotEquiv eqZ T'
        ((totalQuotEquiv eqZ T').symm
          (Quotient.liftOn (totalQuotEquiv eqZ T' (circleSMul eqZ T' t₂ a)) _ _))
    rw [(totalQuotEquiv eqZ T').apply_symm_apply, (totalQuotEquiv eqZ T').apply_symm_apply,
      ← hp, ht₂]
    dsimp only [Quotient.liftOn_mk]; congr 2
    exact Prod.ext rfl (by rw [mul_comm t₁ t₂, ← T'.rightCircleSMul_mul]))

/-- Compatibility of `ImpTwistGroupoid.instMulActionCircle` with endpoints and composition
(`\eqref{eq:12}`, `main.tex:1580–1596`). -/
instance instCompatibleCircleAction :
    CompatibleCircleAction (ImpTwistGroupoid T' eqZ) :=
  have := eqZ.locallyCompactSpace; have := eqZ.t2Space
  have hsmul_mk : ∀ (t : Circle) (a : Quiver.Total (ImpTwistGroupoid T' eqZ)) (p : ImpPair eqZ),
      totalQuotEquiv eqZ T' a = Quotient.mk (impSetoid eqZ) p →
      totalQuotEquiv eqZ T' (t • a) = Quotient.mk (impSetoid eqZ)
        ⟨(p.1.1, T'.rightCircleSMul eqZ.right p.1.2 t),
          p.2.trans (T'.anchor_rightCircleSMul eqZ.right p.1.2 t).symm⟩ := by
    intro t a p hp
    change totalQuotEquiv eqZ T' ((totalQuotEquiv eqZ T').symm _) = _
    rw [(totalQuotEquiv eqZ T').apply_symm_apply, hp]; rfl
  have hsmul_left : ∀ (t : Circle) (a : Quiver.Total (ImpTwistGroupoid T' eqZ)),
      (t • a).left = a.left := fun t a ↦ by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' a)
    have hl : ∀ b : Quiver.Total (ImpTwistGroupoid T' eqZ),
        b.left = ⟨ImpGroupoid.impLeft eqZ (totalQuotEquiv eqZ T' b)⟩ :=
      fun ⟨⟨_⟩, ⟨_⟩, (f : ImpGroupoid.ImpHom eqZ _ _)⟩ ↦ congrArg ImpTwistGroupoid.mk f.left_eq.symm
    rw [hl (t • a), hl a, hsmul_mk t a p hp.symm, hp.symm]; rfl
  have hsmul_right : ∀ (t : Circle) (a : Quiver.Total (ImpTwistGroupoid T' eqZ)),
      (t • a).right = a.right := fun t a ↦ by
    obtain ⟨p, hp⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' a)
    have hr : ∀ b : Quiver.Total (ImpTwistGroupoid T' eqZ),
        b.right = ⟨ImpGroupoid.impRight eqZ (totalQuotEquiv eqZ T' b)⟩ :=
      fun ⟨⟨_⟩, ⟨_⟩, (f : ImpGroupoid.ImpHom eqZ _ _)⟩ ↦
        congrArg ImpTwistGroupoid.mk f.right_eq.symm
    rw [hr (t • a), hr a, hsmul_mk t a p hp.symm, hp.symm]
    exact congrArg ImpTwistGroupoid.mk (congrArg ImpGroupoid.mk
      (Quotient.sound ⟨T'.ι (T'.j.obj (eqZ.right.anchor p.1.2), t),
        (T'.ι_right_j_obj (eqZ.right.anchor p.1.2) t).symm, rfl⟩)).symm
  have hshift_left : ∀ (t : Circle) (p : ImpPair eqZ),
      Quotient.mk (impSetoid eqZ)
        ⟨(T'.rightCircleSMul eqZ.right p.1.1 t, p.1.2),
          (T'.anchor_rightCircleSMul eqZ.right p.1.1 t).trans p.2⟩ =
      Quotient.mk (impSetoid eqZ)
        ⟨(p.1.1, T'.rightCircleSMul eqZ.right p.1.2 t⁻¹),
          p.2.trans (T'.anchor_rightCircleSMul eqZ.right p.1.2 t⁻¹).symm⟩ := fun t p ↦
    Quotient.sound ⟨T'.ι (T'.j.obj (eqZ.right.anchor p.1.2), t⁻¹),
      (T'.anchor_rightCircleSMul eqZ.right p.1.1 t).trans
        (p.2.trans (T'.ι_right_j_obj (eqZ.right.anchor p.1.2) t⁻¹).symm),
      by
        dsimp only
        rw [← T'.rightCircleSMul_eq_smul eqZ.right (T'.j.obj (eqZ.right.anchor p.1.2))
          (T'.rightCircleSMul eqZ.right p.1.1 t) t⁻¹
          ((congrArg T'.j.obj (T'.anchor_rightCircleSMul eqZ.right p.1.1 t)).trans
            (congrArg T'.j.obj p.2)),
          T'.rightCircleSMul_mul, mul_inv_cancel, T'.rightCircleSMul_one],
      rfl⟩
  have hcont : ContinuousSMul Circle (Quiver.Total (ImpTwistGroupoid T' eqZ)) := by
    refine ⟨continuous_induced_rng.mpr ?_⟩
    change Continuous (⇑(totalQuotEquiv eqZ T') ∘
      fun p : Circle × Quiver.Total (ImpTwistGroupoid T' eqZ) ↦ p.1 • p.2)
    refine (ImpGroupoid.toTotalEHomeomorph eqZ).isInducing.continuous_iff.mpr ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, a₀⟩
    let e₀ := ImpGroupoid.toTotalEHomeomorph eqZ (totalQuotEquiv eqZ T' a₀)
    obtain ⟨z₀, hz₀⟩ := eqZ.surjective_left_anchor e₀.left
    let w₀ := eqZ.left.smul e₀ z₀ hz₀.symm
    have hzw₀ : eqZ.right.anchor z₀ = eqZ.right.anchor w₀ :=
      (eqZ.right_anchor_left_smul e₀ z₀ hz₀.symm).symm
    have ha₀_q : totalQuotEquiv eqZ T' a₀ = Quotient.mk (impSetoid eqZ) ⟨(z₀, w₀), hzw₀⟩ :=
      (ImpGroupoid.toTotalEHomeomorph eqZ).injective
        (eqZ.left.trans_unique eqZ.left_free
          ⟨(w₀, z₀), (eqZ.right_anchor_eq_iff w₀ z₀).mp hzw₀.symm⟩ e₀ hz₀.symm rfl)
    let evalPair : Circle × LeftActionPair E eqZ.left.anchor → Quiver.Total E := fun q ↦
      eqZ.left.trans
        ⟨(T'.rightCircleSMul eqZ.right (eqZ.left.act q.2) q.1, q.2.1.2),
          (eqZ.right_anchor_eq_iff _ _).mp ((T'.anchor_rightCircleSMul eqZ.right _ q.1).trans
            (eqZ.right_anchor_left_smul q.2.1.1 q.2.1.2 q.2.2))⟩
    have heval_cont : Continuous evalPair :=
      (eqZ.left.continuous_trans eqZ.left_free eqZ.left_proper).comp
        ((((T'.continuous_rightCircleSMul eqZ.right).comp
          ((eqZ.left.continuous_act.comp continuous_snd).prodMk continuous_fst)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    intro W hW
    have hat0 : evalPair (t₀, ⟨(e₀, z₀), hz₀.symm⟩) =
        ImpGroupoid.toTotalEHomeomorph eqZ (totalQuotEquiv eqZ T' (t₀ • a₀)) := by
      dsimp only [evalPair]
      rw [hsmul_mk t₀ a₀ ⟨(z₀, w₀), hzw₀⟩ ha₀_q]; rfl
    change W ∈ 𝓝 (ImpGroupoid.toTotalEHomeomorph eqZ (totalQuotEquiv eqZ T' (t₀ • a₀))) at hW
    rw [← hat0] at hW
    let pair0 : LeftActionPair E eqZ.left.anchor := ⟨(e₀, z₀), hz₀.symm⟩
    obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := mem_nhds_prod_iff.mp
      (heval_cont.continuousAt.preimage_mem_nhds hW)
    obtain ⟨U_prod, hU_prod, hU₂_sub⟩ := Filter.mem_comap.mp
      (nhds_induced (Subtype.val : LeftActionPair E eqZ.left.anchor → _) pair0 ▸
        hU₂)
    obtain ⟨U_E, hU_E, U_Z, hU_Z, hEZ⟩ := mem_nhds_prod_iff.mp hU_prod
    let toE : Quiver.Total (ImpTwistGroupoid T' eqZ) → Quiver.Total E :=
      ImpGroupoid.toTotalEHomeomorph eqZ ∘ totalQuotEquiv eqZ T'
    have htoE_cont : Continuous toE :=
      (ImpGroupoid.toTotalEHomeomorph eqZ).continuous.comp continuous_induced_dom
    rw [Filter.mem_map, nhds_prod_eq]
    refine Filter.mem_of_superset (Filter.prod_mem_prod hU₁
      ((htoE_cont.continuousAt (x := a₀)).preimage_mem_nhds (Filter.inter_mem hU_E
        (TauCeti.IsTopologicalGroupoid.continuous_source.continuousAt.preimage_mem_nhds
          (hz₀ ▸ eqZ.isOpenMap_left_anchor.image_mem_nhds hU_Z))))) ?_
    rintro ⟨t, a⟩ ⟨htU, hea, z, hzU, hze⟩
    have ha_q : totalQuotEquiv eqZ T' a =
        Quotient.mk (impSetoid eqZ)
          ⟨(z, eqZ.left.smul (toE a) z hze.symm),
            (eqZ.right_anchor_left_smul (toE a) z hze.symm).symm⟩ :=
      (ImpGroupoid.toTotalEHomeomorph eqZ).injective
        (eqZ.left.trans_unique eqZ.left_free _ (toE a) hze.symm rfl)
    have heq_val : ImpGroupoid.toTotalEHomeomorph eqZ (totalQuotEquiv eqZ T' (t • a)) =
        evalPair (t, ⟨(toE a, z), hze.symm⟩) := by
      dsimp only [evalPair]
      rw [hsmul_mk t a _ ha_q]; rfl
    rw [Set.mem_preimage]; dsimp only [Function.comp_apply]; rw [heq_val]
    exact hU₁₂ (Set.mk_mem_prod htU (hU₂_sub (hEZ (Set.mk_mem_prod hea hzU))))
  { continuous_smul := hcont
    free := fun t a hta ↦ by
      obtain ⟨p, hp⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' a)
      have hq := (hsmul_mk t a p hp.symm).symm.trans
        ((congrArg (totalQuotEquiv eqZ T') hta).trans hp.symm)
      obtain ⟨e', h, hw₁, hw₂⟩ := Quotient.exact hq
      have he'1 : e' = ⟨eqZ.right.anchor p.1.1, eqZ.right.anchor p.1.1,
          𝟙 (eqZ.right.anchor p.1.1)⟩ := eqZ.right_free p.1.1 e' h hw₁
      have hw_fix : T'.rightCircleSMul eqZ.right p.1.2 t = p.1.2 := by
        have hid : (⟨eqZ.right.anchor p.1.1, eqZ.right.anchor p.1.1,
            𝟙 (eqZ.right.anchor p.1.1)⟩ : Quiver.Total E') =
            ⟨eqZ.right.anchor (T'.rightCircleSMul eqZ.right p.1.2 t),
              eqZ.right.anchor (T'.rightCircleSMul eqZ.right p.1.2 t),
              𝟙 (eqZ.right.anchor (T'.rightCircleSMul eqZ.right p.1.2 t))⟩ := by
          have hu : eqZ.right.anchor p.1.1 =
              eqZ.right.anchor (T'.rightCircleSMul eqZ.right p.1.2 t) :=
            p.2.trans (T'.anchor_rightCircleSMul eqZ.right p.1.2 t).symm
          rw [hu]
        have h2 : eqZ.right.smul (T'.rightCircleSMul eqZ.right p.1.2 t) e'
              ((T'.anchor_rightCircleSMul eqZ.right p.1.2 t).trans (p.2.symm.trans h)) =
            T'.rightCircleSMul eqZ.right p.1.2 t :=
          (right_smul_congr eqZ rfl (he'1.trans hid) _ rfl).trans
            (eqZ.right.act_one (T'.rightCircleSMul eqZ.right p.1.2 t))
        exact h2.symm.trans hw₂
      have hι1 := eqZ.right_free p.1.2 (T'.ι (T'.j.obj (eqZ.right.anchor p.1.2), t))
        (T'.ι_right_j_obj _ t).symm hw_fix
      exact congrArg Prod.snd (T'.isEmbedding_ι.injective
        (hι1.trans (T'.ι_j_obj_one _).symm))
    smul_left := hsmul_left
    smul_right := hsmul_right
    smul_comp := fun t₁ t₂ a b hab ↦ (totalQuotEquiv eqZ T').injective (by
      have hcomp_q : ∀ (u v : Quiver.Total (ImpTwistGroupoid T' eqZ)) (huv : u.right = v.left)
          (p q : ImpPair eqZ) (hp : totalQuotEquiv eqZ T' u = Quotient.mk (impSetoid eqZ) p)
          (hq : totalQuotEquiv eqZ T' v = Quotient.mk (impSetoid eqZ) q)
          (e' : Quiver.Total E') (he' : eqZ.right.anchor p.1.2 = e'.right)
          (hw : eqZ.right.smul p.1.2 e' he' = q.1.1),
          totalQuotEquiv eqZ T' (u.comp v huv) =
            Quotient.mk (impSetoid eqZ)
              ⟨(eqZ.right.smul p.1.1 e' (p.2.trans he'), q.1.2),
                (eqZ.right.anchor_smul _ _ _).trans
                  ((eqZ.right.anchor_smul _ _ _).symm.trans
                    ((congrArg eqZ.right.anchor hw).trans q.2))⟩ := by
        intro u v huv p q hp hq e' he' hw
        apply (ImpGroupoid.toTotalEHomeomorph eqZ).injective
        have huE : ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u) =
            eqZ.left.trans ⟨(p.1.2, p.1.1), (eqZ.right_anchor_eq_iff p.1.2 p.1.1).mp p.2.symm⟩ :=
          congrArg (ImpGroupoid.toTotalE eqZ) hp
        have hvE : ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v) =
            eqZ.left.trans ⟨(q.1.2, q.1.1), (eqZ.right_anchor_eq_iff q.1.2 q.1.1).mp q.2.symm⟩ :=
          congrArg (ImpGroupoid.toTotalE eqZ) hq
        let hcomp_lr : (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u)).right =
            (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v)).left :=
          (ImpGroupoid.toTotalE_right eqZ (totalQuotEquiv eqZ T' u)).trans
            ((congrArg (fun x : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph x.toQuot)
              ((u.hom : ImpGroupoid.ImpHom eqZ _ _).right_eq.trans
                ((congrArg ImpTwistGroupoid.toImp huv).trans
                  (v.hom : ImpGroupoid.ImpHom eqZ _ _).left_eq.symm))).trans
              (ImpGroupoid.toTotalE_left eqZ (totalQuotEquiv eqZ T' v)).symm)
        have hcomp_eq :
            ImpGroupoid.toTotalEHomeomorph eqZ (totalQuotEquiv eqZ T' (u.comp v huv)) =
              (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u)).comp
                (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v)) hcomp_lr := by
          rcases u with ⟨x₁, y₁, (f₁ : ImpGroupoid.ImpHom eqZ _ _)⟩
          rcases v with ⟨y₂, z₂, (f₂ : ImpGroupoid.ImpHom eqZ _ _)⟩
          dsimp only at huv; subst huv; rw [Quiver.Total.comp_def]
          simp only [eqToHom_refl, Category.id_comp]
          exact (ImpGroupoid.toTotalEHomeomorph eqZ).apply_symm_apply _
        rw [hcomp_eq]
        refine eqZ.left.trans_unique eqZ.left_free _ _ ?_ ?_
        · exact (Quiver.Total.comp_left (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u))
              (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v)) hcomp_lr).trans
            ((congrArg Quiver.Total.left huE).trans ((eqZ.left.trans_left _).trans
              ((eqZ.left_anchor_eq_iff _ _).mpr ⟨e', p.2.trans he', rfl⟩)))
        · have hanc_orb : eqZ.left.anchor p.1.1 =
              eqZ.left.anchor (eqZ.right.smul p.1.1 e' (p.2.trans he')) :=
            (eqZ.left_anchor_eq_iff p.1.1 (eqZ.right.smul p.1.1 e' (p.2.trans he'))).mpr
              (show eqZ.right.orbitSetoid.r p.1.1 (eqZ.right.smul p.1.1 e' (p.2.trans he')) from
                ⟨e', p.2.trans he', rfl⟩)
          have hleft_u : (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u)).left =
              eqZ.left.anchor (eqZ.right.smul p.1.1 e' (p.2.trans he')) :=
            (congrArg Quiver.Total.left huE).trans ((eqZ.left.trans_left _).trans hanc_orb)
          have h1 := eqZ.left.comp_act (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u))
            (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v))
            (eqZ.right.smul p.1.1 e' (p.2.trans he')) hcomp_lr hleft_u
          have hact1 : eqZ.left.smul (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u))
              (eqZ.right.smul p.1.1 e' (p.2.trans he')) hleft_u = q.1.1 := by
            have hu1 := left_smul_congr eqZ huE rfl hleft_u
              ((eqZ.left.trans_left _).trans hanc_orb)
            refine hu1.trans ?_
            rw [← eqZ.smul_comm]
            exact (right_smul_congr eqZ (eqZ.left.trans_smul _) rfl _ he').trans hw
          dsimp only
          change eqZ.left.act ⟨((ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' u)).comp
            (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v)) hcomp_lr,
            eqZ.right.smul p.1.1 e' (p.2.trans he')), _⟩ = q.1.2
          refine h1.trans ?_
          change eqZ.left.smul (ImpGroupoid.toTotalE eqZ (totalQuotEquiv eqZ T' v)) _ _ = q.1.2
          exact (left_smul_congr eqZ hvE hact1 _ (eqZ.left.trans_left _)).trans
            (eqZ.left.trans_smul _)
      obtain ⟨p, hp⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' a)
      obtain ⟨q, hq⟩ := Quotient.exists_rep (totalQuotEquiv eqZ T' b)
      have hab' : eqZ.right.orbitSetoid p.1.2 q.1.1 := Quotient.exact
        (congrArg ImpGroupoid.toQuot
          ((congrArg (ImpGroupoid.impRight eqZ) hp).trans
            (((a.hom : ImpGroupoid.ImpHom eqZ _ _).right_eq.trans
              ((congrArg ImpTwistGroupoid.toImp hab).trans
                (b.hom : ImpGroupoid.ImpHom eqZ _ _).left_eq.symm)).trans
              (congrArg (ImpGroupoid.impLeft eqZ) hq.symm))))
      obtain ⟨e', he', hw⟩ := hab'
      have ht1a : totalQuotEquiv eqZ T' (t₁ • a) =
          Quotient.mk (impSetoid eqZ)
            ⟨(T'.rightCircleSMul eqZ.right p.1.1 t₁⁻¹, p.1.2),
              (T'.anchor_rightCircleSMul eqZ.right p.1.1 t₁⁻¹).trans p.2⟩ :=
        (hsmul_mk t₁ a p hp.symm).trans
          (by rw [← inv_inv t₁, ← hshift_left t₁⁻¹ p, inv_inv])
      have ht2b : totalQuotEquiv eqZ T' (t₂ • b) =
          Quotient.mk (impSetoid eqZ)
            ⟨(q.1.1, T'.rightCircleSMul eqZ.right q.1.2 t₂),
              q.2.trans (T'.anchor_rightCircleSMul eqZ.right q.1.2 t₂).symm⟩ :=
        hsmul_mk t₂ b q hq.symm
      rw [hcomp_q (t₁ • a) (t₂ • b) _ _ _ ht1a ht2b e' he' hw]
      have hrhs : totalQuotEquiv eqZ T' ((t₁ * t₂) • (a.comp b hab)) =
          Quotient.mk (impSetoid eqZ)
            ⟨(eqZ.right.smul p.1.1 e' (p.2.trans he'),
              T'.rightCircleSMul eqZ.right q.1.2 (t₁ * t₂)), _⟩ :=
        hsmul_mk (t₁ * t₂) (a.comp b hab) _ (hcomp_q a b hab p q hp.symm hq.symm e' he' hw)
      rw [hrhs]
      dsimp only
      have hcomm_e' : eqZ.right.smul (T'.rightCircleSMul eqZ.right p.1.1 t₁⁻¹) e'
            ((T'.anchor_rightCircleSMul eqZ.right p.1.1 t₁⁻¹).trans (p.2.trans he')) =
          T'.rightCircleSMul eqZ.right (eqZ.right.smul p.1.1 e' (p.2.trans he')) t₁⁻¹ := by
        have hc1 :=
          (eqZ.right.act_comp p.1.1 e' (T'.ι (T'.j.obj (eqZ.right.anchor p.1.1), t₁⁻¹))
            ((p.2.trans he').symm.trans (T'.ι_left_j_obj _ t₁⁻¹).symm)
            (T'.ι_right_j_obj _ t₁⁻¹).symm).symm
        have hc2 :=
          (eqZ.right.act_comp p.1.1
            (T'.ι (T'.j.obj (eqZ.right.anchor (eqZ.right.smul p.1.1 e' (p.2.trans he'))), t₁⁻¹))
            e' ((T'.ι_right_j_obj _ t₁⁻¹).trans (eqZ.right.anchor_smul _ _ _))
            (p.2.trans he')).symm
        refine hc1.trans (Eq.trans ?_ hc2.symm)
        have hanc1 : eqZ.right.anchor p.1.1 = e'.right := p.2.trans he'
        have hanc2 : eqZ.right.anchor (eqZ.right.smul p.1.1 e' (p.2.trans he')) = e'.left :=
          eqZ.right.anchor_smul _ _ _
        have ha1 : e'.comp (T'.ι (T'.j.obj (eqZ.right.anchor p.1.1), t₁⁻¹))
              (hanc1.symm.trans (T'.ι_left_j_obj _ t₁⁻¹).symm) =
            e'.comp (T'.ι (T'.j.obj e'.right, t₁⁻¹)) (T'.ι_left_j_obj e'.right t₁⁻¹).symm :=
          Quiver.Total.comp_congr rfl (congrArg (fun x ↦ T'.ι (T'.j.obj x, t₁⁻¹)) hanc1) _ _
        have ha2 : (T'.ι (T'.j.obj (eqZ.right.anchor
              (eqZ.right.smul p.1.1 e' (p.2.trans he'))), t₁⁻¹)).comp e'
              ((T'.ι_right_j_obj _ t₁⁻¹).trans hanc2) =
            (T'.ι (T'.j.obj e'.left, t₁⁻¹)).comp e' (T'.ι_right_j_obj e'.left t₁⁻¹) :=
          Quiver.Total.comp_congr (congrArg (fun x ↦ T'.ι (T'.j.obj x, t₁⁻¹)) hanc2) rfl _ _
        exact right_smul_congr eqZ rfl (ha1.trans ((T'.central e' t₁⁻¹).symm.trans ha2.symm)) _ _
      refine Eq.trans ?_ ((hshift_left t₁⁻¹
        ⟨(eqZ.right.smul p.1.1 e' (p.2.trans he'), T'.rightCircleSMul eqZ.right q.1.2 t₂),
          (eqZ.right.anchor_smul _ _ _).trans
            ((eqZ.right.anchor_smul p.1.2 e' he').symm.trans
              ((congrArg eqZ.right.anchor hw).trans
                (q.2.trans (T'.anchor_rightCircleSMul eqZ.right q.1.2 t₂).symm)))⟩).trans ?_)
      · congr 1; apply Subtype.ext; exact Prod.ext hcomm_e' rfl
      · congr 1; apply Subtype.ext; refine Prod.ext rfl ?_
        dsimp only; rw [inv_inv, T'.rightCircleSMul_mul, mul_comm t₂ t₁]) }

end Instances

end ImpTwistGroupoid

end ImprimitivityGroupoid

/-! ### 3. Converse Twist Equivalence Theorem and Essentially Principal Twists -/

/-- Twist structure on `E` over `CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)` induced by a
twist `T' : GroupoidTwist G' E'` across an `(E, E')`-equivalence `eqZ`
(`\label{thm-muhwil-3.5}`, `main.tex:1523–1608`). -/
noncomputable def inducedTwist {E G' E' Z : Type*}
    [Category E] [IsGroupoid E] [TopologicalSpace E]
    [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [Category G'] [IsGroupoid G'] [TopologicalSpace G']
    [TopologicalSpace (Quiver.Total G')]
    [Category E'] [IsGroupoid E'] [TopologicalSpace E']
    [TopologicalSpace (Quiver.Total E')]
    (T' : GroupoidTwist G' E') [TopologicalSpace Z]
    (eqZ : GroupoidEquivalence E E' Z) :
    GroupoidTwist (CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)) E :=
  (GroupoidTwist.ofFreeCircleAction (ImpTwistGroupoid T' eqZ)).pullbackOfIso
    (ImpTwistGroupoid.topGroupoidIso eqZ T')

/-- `(E, E')`-twist equivalence structure on `Z` between `inducedTwist T' eqZ` and `T'`
(`\eqref{eq:14}`, `main.tex:1598–1607`). -/
noncomputable def inducedTwistEquivalence {E G' E' Z : Type*}
    [Category E] [IsGroupoid E] [TopologicalSpace E]
    [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [Category G'] [IsGroupoid G'] [TopologicalSpace G']
    [TopologicalSpace (Quiver.Total G')]
    [Category E'] [IsGroupoid E'] [TopologicalSpace E']
    [TopologicalSpace (Quiver.Total E')]
    (T' : GroupoidTwist G' E') [TopologicalSpace Z]
    (eqZ : GroupoidEquivalence E E' Z) :
    TwistEquivalence (inducedTwist T' eqZ) T' Z where
  toGroupoidEquivalence := eqZ
  circle_comm t z := by
    let T := inducedTwist T' eqZ
    have harrow : T.ι (T.j.obj (eqZ.left.anchor z), t) =
        eqZ.left.trans
          ⟨(T'.rightCircleSMul eqZ.right z t, z),
            (eqZ.right_anchor_eq_iff _ z).mp (T'.anchor_rightCircleSMul eqZ.right z t)⟩ := by
      refine eqZ.left.eq_of_smul_eq eqZ.left_free
        (T.ι_left_j_obj (eqZ.left.anchor z) t)
        (eqZ.left.trans_left
          ⟨(T'.rightCircleSMul eqZ.right z t, z),
            (eqZ.right_anchor_eq_iff _ z).mp (T'.anchor_rightCircleSMul eqZ.right z t)⟩) ?_
      have hι_eq : T.ι (T.j.obj (eqZ.left.anchor z), t) =
          ImpGroupoid.toTotalE eqZ (Quotient.mk (impSetoid eqZ)
            ⟨(z, T'.rightCircleSMul eqZ.right z t),
              (T'.anchor_rightCircleSMul eqZ.right z t).symm⟩) := by
        let qz : ImpTwistGroupoid T' eqZ :=
          (ImpTwistGroupoid.topGroupoidIso eqZ T').invFun.obj (eqZ.left.anchor z)
        have hι_simp : T.ι (T.j.obj (eqZ.left.anchor z), t) =
            (ImpTwistGroupoid.topGroupoidIso eqZ T').totalHomeomorph
              (t • (⟨qz, qz, 𝟙 qz⟩ : Quiver.Total (ImpTwistGroupoid T' eqZ))) := rfl
        rw [hι_simp]
        have hunit_q : ImpTwistGroupoid.totalQuotEquiv eqZ T'
            (⟨qz, qz, 𝟙 qz⟩ : Quiver.Total (ImpTwistGroupoid T' eqZ)) =
            Quotient.mk (impSetoid eqZ) ⟨(z, z), rfl⟩ := by
          apply (ImpGroupoid.toTotalEHomeomorph eqZ).injective
          have h1 : ImpGroupoid.toTotalEHomeomorph eqZ
              (ImpTwistGroupoid.totalQuotEquiv eqZ T'
                (⟨qz, qz, 𝟙 qz⟩ : Quiver.Total (ImpTwistGroupoid T' eqZ))) =
              ⟨eqZ.leftQuotientHomeomorph qz.toImp.toQuot,
                eqZ.leftQuotientHomeomorph qz.toImp.toQuot,
                𝟙 (eqZ.leftQuotientHomeomorph qz.toImp.toQuot)⟩ :=
            (ImpGroupoid.toTotalEHomeomorph eqZ).apply_symm_apply _
          have h2 : (⟨eqZ.leftQuotientHomeomorph qz.toImp.toQuot,
                eqZ.leftQuotientHomeomorph qz.toImp.toQuot,
                𝟙 (eqZ.leftQuotientHomeomorph qz.toImp.toQuot)⟩ : Quiver.Total E) =
              ⟨eqZ.left.anchor z, eqZ.left.anchor z, 𝟙 (eqZ.left.anchor z)⟩ := by
            have hu : eqZ.leftQuotientHomeomorph qz.toImp.toQuot = eqZ.left.anchor z :=
              eqZ.leftQuotientHomeomorph.apply_symm_apply (eqZ.left.anchor z)
            rw [hu]
          exact h1.trans (h2.trans (eqZ.left.trans_unique eqZ.left_free
            ⟨(z, z), (eqZ.right_anchor_eq_iff z z).mp rfl⟩
            ⟨eqZ.left.anchor z, eqZ.left.anchor z, 𝟙 (eqZ.left.anchor z)⟩ rfl
            (eqZ.left.one_act z)))
        have hsmul_q : ImpTwistGroupoid.totalQuotEquiv eqZ T'
            (t • (⟨qz, qz, 𝟙 qz⟩ : Quiver.Total (ImpTwistGroupoid T' eqZ))) =
            Quotient.mk (impSetoid eqZ)
              ⟨(z, T'.rightCircleSMul eqZ.right z t),
                (T'.anchor_rightCircleSMul eqZ.right z t).symm⟩ := by
          change ImpTwistGroupoid.totalQuotEquiv eqZ T'
            ((ImpTwistGroupoid.totalQuotEquiv eqZ T').symm _) = _
          rw [(ImpTwistGroupoid.totalQuotEquiv eqZ T').apply_symm_apply, hunit_q]; rfl
        have htop : ∀ a : Quiver.Total (ImpTwistGroupoid T' eqZ),
            (ImpTwistGroupoid.topGroupoidIso eqZ T').totalHomeomorph a =
              ImpGroupoid.toTotalE eqZ (ImpTwistGroupoid.totalQuotEquiv eqZ T' a) :=
          fun ⟨qx, qy, (f : ImpGroupoid.ImpHom eqZ qx.toImp qy.toImp)⟩ ↦ Quiver.Total.ext
            ((ImpGroupoid.toTotalE_left eqZ f.val).trans
              (congrArg (fun x : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph x.toQuot)
                f.left_eq)).symm
            ((ImpGroupoid.toTotalE_right eqZ f.val).trans
              (congrArg (fun x : ImpGroupoid eqZ ↦ eqZ.leftQuotientHomeomorph x.toQuot)
                f.right_eq)).symm
            (Quiver.homOfEq_heq _ _ _)
        rw [htop, hsmul_q]
      have hact_ι : eqZ.left.smul (T.ι (T.j.obj (eqZ.left.anchor z), t)) z
            (T.ι_left_j_obj _ t) = T'.rightCircleSMul eqZ.right z t :=
        (left_smul_congr eqZ hι_eq rfl (T.ι_left_j_obj _ t) (eqZ.left.trans_left _)).trans
          (eqZ.left.trans_smul _)
      exact hact_ι.trans
        (eqZ.left.trans_smul
          ⟨(T'.rightCircleSMul eqZ.right z t, z),
            (eqZ.right_anchor_eq_iff _ z).mp (T'.anchor_rightCircleSMul eqZ.right z t)⟩).symm
    exact (left_smul_congr eqZ harrow rfl (T.ι_left_j_obj (eqZ.left.anchor z) t)
      (eqZ.left.trans_left _)).trans (eqZ.left.trans_smul _)

/-- **Transfer of groupoid twists across equivalences (`\label{thm-muhwil-3.5}`,
`main.tex:1523–1608`)**: if `T' : GroupoidTwist G' E'` is a twist over `G'` and `Z` is an
`(E, E')`-equivalence, then `E` admits a twist structure `T` over the open groupoid
`G = CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)` (whose unit space is homeomorphic to
`Z / E'` via `ImpTwistGroupoid.unitHomeomorph`) such that `Z` is an `(E, E')`-twist equivalence
over `(G, G')`, and consequently `EquivalentGroupoids G G'`. -/
theorem exists_twist_of_equivalent_twist.{u, v, uE, uE'}
    {E : Type u} {G' : Type v} {E' : Type v}
    [Category.{uE, u} E] [IsGroupoid E] [TopologicalSpace E]
    [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [Category.{uE', v} G'] [IsGroupoid G'] [TopologicalSpace G']
    [TopologicalSpace (Quiver.Total G')] [IsOpenGroupoid G']
    [Category.{uE', v} E'] [IsGroupoid E'] [TopologicalSpace E']
    [TopologicalSpace (Quiver.Total E')] [IsOpenGroupoid E']
    (T' : GroupoidTwist G' E')
    {Z : Type (max u v uE uE')} [TopologicalSpace Z]
    (eqZ : GroupoidEquivalence E E' Z) :
    ∃ (T : GroupoidTwist (CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)) E),
      Nonempty (TwistEquivalence T T' Z) ∧
        EquivalentGroupoids (CircleGroupoidQuotient (ImpTwistGroupoid T' eqZ)) G' :=
  let TE := inducedTwistEquivalence T' eqZ
  ⟨inducedTwist T' eqZ, ⟨TE⟩, ⟨TE.OrbitSpace, inferInstance, ⟨TE.quotientEquivalence⟩⟩⟩

/-- **Example (`main.tex:1613–1617`)**: if `E` is a twist over an essentially principal groupoid
`G` and `E'` is equivalent to `E`, then `E'` is also a twist over an essentially principal groupoid
`G'`. -/
theorem essentiallyPrincipal_twist_of_equivalence.{u, v, uE, uE'}
    {G : Type u} {E : Type u} {E' : Type v}
    [Category.{uE, u} G] [IsGroupoid G] [TopologicalSpace G]
    [TopologicalSpace (Quiver.Total G)] [IsOpenGroupoid G]
    [Category.{uE, u} E] [IsGroupoid E] [TopologicalSpace E]
    [TopologicalSpace (Quiver.Total E)] [IsOpenGroupoid E]
    [Category.{uE', v} E'] [IsGroupoid E'] [TopologicalSpace E']
    [TopologicalSpace (Quiver.Total E')] [IsOpenGroupoid E']
    (T : GroupoidTwist G E) (hG : IsEssentiallyPrincipal G)
    (heq : EquivalentGroupoids E E') :
    ∃ (G' : Type (max u v uE uE')) (_ : Category.{max u v uE uE', max u v uE uE'} G')
      (_ : IsGroupoid G') (_ : TopologicalSpace G')
      (_ : TopologicalSpace (Quiver.Total G')) (_ : IsOpenGroupoid G')
      (_ : GroupoidTwist G' E'), IsEssentiallyPrincipal G' := by
  obtain ⟨Z, _, ⟨eqZ⟩⟩ := EquivalentGroupoids.symm heq
  obtain ⟨T', _, heqG⟩ := exists_twist_of_equivalent_twist.{v, u, uE', uE} T eqZ
  exact ⟨CircleGroupoidQuotient (ImpTwistGroupoid T eqZ), inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, T',
    (topologically_and_essentially_principal_of_equivalence heqG).2.mpr hG⟩

/-! ### 4. Concrete Non-Vacuity Witness for Twists and Twist Equivalence -/

/-- Non-vacuity witness jointly inhabiting `CompatibleCircleAction`, `CircleGroupoidQuotient`,
`GroupoidTwist`, `GroupoidEquivalence`, `ImpGroupoid`, `ImpTwistGroupoid`, `inducedTwist`,
`inducedTwistEquivalence`, and `TwistEquivalence` on `E₀ = ActionCategory Circle (Circle ⧸ ⊤)`
and its blow-up `BlowUp E₀ f` over `Circle`. -/
theorem exists_concrete_twistEquivalence :
    ∃ (G₀ : Type) (_ : Category.{0, 0} G₀) (_ : IsGroupoid G₀) (_ : TopologicalSpace G₀)
      (_ : TopologicalSpace (Quiver.Total G₀)) (_ : IsOpenGroupoid G₀)
      (T₀ : GroupoidTwist G₀ (ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))))
      (G₁ : Type) (_ : Category.{0, 0} G₁) (_ : IsGroupoid G₁) (_ : TopologicalSpace G₁)
      (_ : TopologicalSpace (Quiver.Total G₁)) (_ : IsOpenGroupoid G₁)
      (T₁ : GroupoidTwist G₁ (BlowUp (ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle)))
        (fun _ : Circle ↦ (TauCeti.ActionGroupoid.objectHomeomorph Circle
          (Circle ⧸ (⊤ : Subgroup Circle))).symm 1)))
      (Z : Type) (_ : TopologicalSpace Z), Nonempty (TwistEquivalence T₁ T₀ Z) := by
  have : IsClosed ((⊤ : Subgroup Circle) : Set Circle) := by
    rw [Subgroup.coe_top]; exact isClosed_univ
  have := actionGroupoid_isOpenGroupoid Circle (Circle ⧸ (⊤ : Subgroup Circle))
  let E₀ := ActionCategory Circle (Circle ⧸ (⊤ : Subgroup Circle))
  have : Subsingleton (Circle ⧸ (⊤ : Subgroup Circle)) := QuotientGroup.subsingleton_quotient_top
  have : Subsingleton E₀ := (TauCeti.ActionGroupoid.objectHomeomorph Circle _).toEquiv.subsingleton
  let lbl : Quiver.Total E₀ → Circle := fun a ↦ a.hom.hom
  let smulTot : Circle → Quiver.Total E₀ → Quiver.Total E₀ := fun t a ↦
    (TauCeti.ActionGroupoid.arrowHomeomorph Circle _).symm (t * lbl a, a.left.back)
  have hsmul_hom : ∀ t (a : Quiver.Total E₀), lbl (smulTot t a) = t * lbl a := fun t a ↦
    (congrArg Prod.fst (TauCeti.ActionGroupoid.arrowHomeomorph_apply Circle _ _).symm).trans
      (congrArg Prod.fst ((TauCeti.ActionGroupoid.arrowHomeomorph Circle _).apply_symm_apply _))
  have hsmul_back : ∀ t (a : Quiver.Total E₀), (smulTot t a).left.back = a.left.back := fun t a ↦
    (congrArg Prod.snd (TauCeti.ActionGroupoid.arrowHomeomorph_apply Circle _ _).symm).trans
      (congrArg Prod.snd ((TauCeti.ActionGroupoid.arrowHomeomorph Circle _).apply_symm_apply _))
  let : MulAction Circle (Quiver.Total E₀) :=
    { smul := smulTot
      one_smul := fun a ↦ (TauCeti.ActionGroupoid.arrowHomeomorph Circle _).injective (by
        simp only [TauCeti.ActionGroupoid.arrowHomeomorph_apply]
        exact Prod.ext (by change lbl (smulTot 1 a) = lbl a; rw [hsmul_hom, one_mul])
          (by change (smulTot 1 a).left.back = a.left.back; exact hsmul_back 1 a))
      mul_smul := fun t₁ t₂ a ↦ (TauCeti.ActionGroupoid.arrowHomeomorph Circle _).injective (by
        simp only [TauCeti.ActionGroupoid.arrowHomeomorph_apply]
        refine Prod.ext ?_ ?_
        · change lbl (smulTot (t₁ * t₂) a) = lbl (smulTot t₁ (smulTot t₂ a))
          rw [hsmul_hom, hsmul_hom, hsmul_hom, mul_assoc]
        · change (smulTot (t₁ * t₂) a).left.back = (smulTot t₁ (smulTot t₂ a)).left.back
          exact (hsmul_back _ a).trans ((hsmul_back _ _).trans (hsmul_back _ a)).symm) }
  have : ContinuousSMul Circle (Quiver.Total E₀) :=
    ⟨(TauCeti.ActionGroupoid.arrowHomeomorph Circle _).symm.continuous.comp
      ((continuous_fst.mul
        ((TauCeti.ActionGroupoid.continuous_label Circle _).comp continuous_snd)).prodMk
        ((continuous_const (X := Circle × Quiver.Total E₀)
          (y := (1 : Circle ⧸ (⊤ : Subgroup Circle)))).congr fun _ ↦ Subsingleton.elim _ _))⟩
  let : CompatibleCircleAction E₀ :=
    { continuous_smul := inferInstance
      free := fun t a h ↦ by
        have heq : t * lbl a = lbl a := (hsmul_hom t a).symm.trans (congrArg lbl h)
        exact (mul_inv_cancel_right t (lbl a)).symm.trans
          ((congrArg (· * (lbl a)⁻¹) heq).trans (mul_inv_cancel (lbl a)))
      smul_left := fun _ _ ↦ Subsingleton.elim _ _
      smul_right := fun _ _ ↦ Subsingleton.elim _ _
      smul_comp := fun t₁ t₂ a b hab ↦
        (TauCeti.ActionGroupoid.arrowHomeomorph Circle _).injective (by
          have hcomp_hom : ∀ (x y : Quiver.Total (ActionCategory Circle
              (Circle ⧸ (⊤ : Subgroup Circle)))) (hxy : x.right = y.left),
              lbl (x.comp y hxy) = lbl y * lbl x := by
            rintro ⟨u₁, v₁, φ₁⟩ ⟨v₂, w₂, φ₂⟩ hxy
            dsimp only at hxy; subst hxy; rw [Quiver.Total.comp_def]
            simp only [eqToHom_refl, Category.id_comp, lbl, ActionCategory.comp_hom]
          simp only [TauCeti.ActionGroupoid.arrowHomeomorph_apply]
          refine Prod.ext ?_ (Subsingleton.elim _ _)
          change lbl ((t₁ • a).comp (t₂ • b) _) = lbl ((t₁ * t₂) • (a.comp b hab))
          rw [hcomp_hom (t₁ • a) (t₂ • b) _]
          change lbl (smulTot t₂ b) * lbl (smulTot t₁ a) = lbl (smulTot (t₁ * t₂) (a.comp b hab))
          rw [hsmul_hom, hsmul_hom, hsmul_hom, hcomp_hom a b hab]
          exact (mul_mul_mul_comm t₂ (lbl b) t₁ (lbl a)).trans
            (congrArg (· * (lbl b * lbl a)) (mul_comm t₂ t₁))) }
  let T₀ := GroupoidTwist.ofFreeCircleAction E₀
  let f : Circle → E₀ := fun _ ↦ (TauCeti.ActionGroupoid.objectHomeomorph Circle _).symm 1
  have hf_cont : Continuous f := continuous_const
  have hf_open : IsOpenMap f := fun U _ ↦ by
    rcases (f '' U).eq_empty_or_nonempty with hemp | hne
    · rw [hemp]; exact isOpen_empty
    · have huniv : f '' U = Set.univ := Set.eq_univ_of_forall fun x ↦ by
        obtain ⟨y, hy⟩ := hne; rwa [Subsingleton.elim x y]
      rw [huniv]; exact isOpen_univ
  have := InducedCategory.isTopologicalGroupoid_of_continuous hf_cont
  have := BlowUp.isOpenGroupoid (G := E₀) hf_cont hf_open
  let eqZ :=
    BlowUp.equivalence (G := E₀) hf_cont hf_open fun x ↦ ⟨1, Subsingleton.elim _ x⟩
  exact ⟨CircleGroupoidQuotient E₀, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, T₀, CircleGroupoidQuotient (ImpTwistGroupoid T₀ eqZ), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inducedTwist T₀ eqZ,
    BlowUp.EquivSpace E₀ f, inferInstance, ⟨inducedTwistEquivalence T₀ eqZ⟩⟩

end Papers.arxiv_2203_15620
