module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Implication in weakly and dually weakly orthomodular lattices",
arXiv:2208.03759, https://arxiv.org/abs/2208.03759 (DOI: 10.1007/978-3-030-52163-9_4).
Original paper copyright (c) 2022 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.WeaklyOrthomodular.Basic
public import Mathlib.Order.LatticeIntervals

/-!
# D-Implications and Compatible Dually Weakly Orthomodular Sublattice Families

Formalization of the D-implication theory from Ivan Chajda and Helmut Länger, *Implication in
weakly and dually weakly orthomodular lattices* (`main.tex`),
covering:

- The equational definition of a D-implication (`IsDImplication`, `dImplication`, `negOfImp`) and
  the one-to-one correspondence between D-implications and dually weakly orthomodular operations on
  lattices with `0`, together with coincidence with classical implication in Boolean
  algebras.
- Families of compatible dually weakly orthomodular sublattices
  `(([x), \vee, \wedge, {}^x))_{x \in L}` (`CompatibleDWOFamily`) and their one-to-one
  correspondence with D-implications on arbitrary lattices.
- Elementary properties of D-implications on dually weakly orthomodular lattices (`x → 0 = x'`,
  `x → 1 = 1`, `1 → x = x`, and `x → y = 1 → x ≤ y`).

## Main declarations

- `Papers.arxiv_2208_03759.IsDImplication`, `Papers.arxiv_2208_03759.dImplication`,
  `Papers.arxiv_2208_03759.negOfImp`: D-implication axioms, canonical implication
  $x \to y = (x \sqcup y)' \sqcup y$, and induced negation $x' = x \to \bot$.
- `Papers.arxiv_2208_03759.IsDImplication.isDuallyWeaklyOrthomodular_negOfImp`,
  `Papers.arxiv_2208_03759.isDImplication_dImplication`,
  `Papers.arxiv_2208_03759.dImplicationEquivDuallyWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.isDImplication_iff_exists_isDuallyWeaklyOrthomodular`:
  one-to-one correspondence between D-implications and dually weakly orthomodular operations on a
  lattice with `⊥`.
- `Papers.arxiv_2208_03759.dImplication_eq_sup_compl_of_booleanAlgebra`: coincidence with
  classical implication $x^{\mathrm{c}} \sqcup y$ in Boolean algebras.
- `Papers.arxiv_2208_03759.CompatibleDWOFamily`,
  `Papers.arxiv_2208_03759.compatibleDWOFamilyOfDImplication`,
  `Papers.arxiv_2208_03759.dImplicationOfCompatibleDWOFamily`,
  `Papers.arxiv_2208_03759.dImplicationEquivCompatibleDWOFamily`: one-to-one correspondence
  between D-implications and families of compatible dually weakly orthomodular principal-filter
  sublattices.
- `Papers.arxiv_2208_03759.dImplication_eq_family_compl`,
  `Papers.arxiv_2208_03759.dImplication_botElem`,
  `Papers.arxiv_2208_03759.dImplication_bot`,
  `Papers.arxiv_2208_03759.dImplication_top`,
  `Papers.arxiv_2208_03759.top_dImplication`,
  `Papers.arxiv_2208_03759.le_of_dImplication_eq_top`: elementary D-implication identities
  and order-reflection.

## Source correspondence

References `main.tex`:
- D-implication identities (`\label{equ1}`, lines 98–103):
  `IsDImplication`, `IsDImplication.sup_imp_left`, `IsDImplication.sup_sup_imp`,
  `IsDImplication.sup_inf_imp`.
- Theorem (`\label{th2}`, lines 106–113): `IsDImplication.isDuallyWeaklyOrthomodular_negOfImp`,
  `isDImplication_dImplication`, `dImplicationEquivDuallyWeaklyOrthomodular`,
  `isDImplication_iff_exists_isDuallyWeaklyOrthomodular`.
- Remark (lines 142–147): `dImplication_eq_sup_compl_of_booleanAlgebra`.
- Definition (lines 151–153): `CompatibleDWOFamily`.
- Theorem (`\label{th1}`, lines 157–164): `compatibleDWOFamilyOfDImplication`,
  `isDImplication_dImplicationOfCompatibleDWOFamily`, `dImplicationEquivCompatibleDWOFamily`.
- Proposition (lines 292–300): `dImplication_eq_family_compl`, `dImplication_botElem`,
  `dImplication_bot`, `dImplication_top`, `top_dImplication`, `le_of_dImplication_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03759

open PaperLib

section DImplicationDefs

variable {L : Type*} [Lattice L]

/-- A binary operation `imp` on a lattice `L` is a *D-implication* if it satisfies
$(x \sqcup y) \to x = y \to x$, $x \sqcup y \sqcup ((x \sqcup z) \to y) = z \to (x \sqcup y)$,
and $(x \sqcup y) \sqcap (x \to y) = y$ for all $x, y, z \in L$. -/
@[expose] def IsDImplication (imp : L → L → L) : Prop :=
  (∀ x y : L, imp (x ⊔ y) x = imp y x) ∧
    (∀ x y z : L, (x ⊔ y) ⊔ imp (x ⊔ z) y = imp z (x ⊔ y)) ∧
    (∀ x y : L, (x ⊔ y) ⊓ imp x y = y)

/-- Definitional expansion of `IsDImplication`. -/
lemma isDImplication_def (imp : L → L → L) :
    IsDImplication imp =
      ((∀ x y : L, imp (x ⊔ y) x = imp y x) ∧
        (∀ x y z : L, (x ⊔ y) ⊔ imp (x ⊔ z) y = imp z (x ⊔ y)) ∧
        (∀ x y : L, (x ⊔ y) ⊓ imp x y = y)) :=
  rfl

/-- Logical equivalence unfolding `IsDImplication`. -/
@[simp, grind =]
lemma isDImplication_iff {imp : L → L → L} :
    IsDImplication imp ↔
      (∀ x y : L, imp (x ⊔ y) x = imp y x) ∧
        (∀ x y z : L, (x ⊔ y) ⊔ imp (x ⊔ z) y = imp z (x ⊔ y)) ∧
        (∀ x y : L, (x ⊔ y) ⊓ imp x y = y) :=
  Iff.rfl

/-- First D-implication identity: `(x ⊔ y) → x = y → x`. -/
lemma IsDImplication.sup_imp_left {imp : L → L → L} (h : IsDImplication imp) (x y : L) :
    imp (x ⊔ y) x = imp y x :=
  h.1 x y

/-- Second D-implication identity: `(x ⊔ y) ⊔ ((x ⊔ z) → y) = z → (x ⊔ y)`. -/
lemma IsDImplication.sup_sup_imp {imp : L → L → L} (h : IsDImplication imp) (x y z : L) :
    (x ⊔ y) ⊔ imp (x ⊔ z) y = imp z (x ⊔ y) :=
  h.2.1 x y z

/-- Third D-implication identity: `(x ⊔ y) ⊓ (x → y) = y`. -/
lemma IsDImplication.sup_inf_imp {imp : L → L → L} (h : IsDImplication imp) (x y : L) :
    (x ⊔ y) ⊓ imp x y = y :=
  h.2.2 x y

/-- Canonical D-implication $x \to y := c(x \sqcup y) \sqcup y$ induced by a unary operation
$c : L \to L$. -/
@[expose] def dImplication (c : L → L) (x y : L) : L :=
  c (x ⊔ y) ⊔ y

/-- Definitional expansion of `dImplication`. -/
lemma dImplication_def (c : L → L) (x y : L) :
    dImplication c x y = c (x ⊔ y) ⊔ y :=
  rfl

/-- Evaluation lemma for `dImplication`. -/
@[simp, grind =]
lemma dImplication_apply (c : L → L) (x y : L) :
    dImplication c x y = c (x ⊔ y) ⊔ y :=
  rfl

/-- Unary negation $x' := x \to \bot$ induced by an implication `imp` on a lattice with `⊥`. -/
@[expose] def negOfImp [OrderBot L] (imp : L → L → L) (x : L) : L :=
  imp x ⊥

/-- Definitional expansion of `negOfImp`. -/
lemma negOfImp_def [OrderBot L] (imp : L → L → L) (x : L) :
    negOfImp imp x = imp x ⊥ :=
  rfl

/-- Evaluation lemma for `negOfImp`. -/
@[simp, grind =]
lemma negOfImp_apply [OrderBot L] (imp : L → L → L) (x : L) :
    negOfImp imp x = imp x ⊥ :=
  rfl

end DImplicationDefs

section DImplicationCorrespondence

variable {L : Type*} [Lattice L]

/-- Part (i) of the D-implication correspondence: if `imp` is a D-implication on a lattice with
`⊥`, then $x \mapsto x \to \bot$ is dually weakly orthomodular. -/
theorem IsDImplication.isDuallyWeaklyOrthomodular_negOfImp [OrderBot L] {imp : L → L → L}
    (himp : IsDImplication imp) : IsDuallyWeaklyOrthomodular (negOfImp imp) := by
  rw [isDuallyWeaklyOrthomodular_iff_le_imp]
  intro a b hab
  symm
  calc
    b ⊓ (a ⊔ negOfImp imp b) = b ⊓ ((a ⊔ ⊥) ⊔ imp (a ⊔ b) ⊥) := by
      rw [negOfImp_apply, sup_bot_eq, sup_eq_right.mpr hab]
    _ = b ⊓ imp b (a ⊔ ⊥) := by rw [himp.sup_sup_imp a ⊥ b]
    _ = (b ⊔ a) ⊓ imp b a := by rw [sup_bot_eq, sup_eq_left.mpr hab]
    _ = a := himp.sup_inf_imp b a

/-- Part (ii) of the D-implication correspondence: if $c : L \to L$ is dually weakly
orthomodular, then `dImplication c` is a D-implication. -/
theorem isDImplication_dImplication {c : L → L} (hc : IsDuallyWeaklyOrthomodular c) :
    IsDImplication (dImplication c) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simp only [dImplication_apply]
    rw [sup_right_comm, sup_idem, sup_comm x y]
  · simp only [dImplication_apply]
    have harg : (x ⊔ z) ⊔ y = z ⊔ (x ⊔ y) := by ac_rfl
    have hsup : (x ⊔ y) ⊔ (c ((x ⊔ z) ⊔ y) ⊔ y) = c (z ⊔ (x ⊔ y)) ⊔ ((x ⊔ y) ⊔ y) := by
      rw [harg]
      ac_rfl
    rw [hsup, sup_assoc, sup_idem]
  · simp only [dImplication_apply]
    rw [sup_comm (c (x ⊔ y)) y]
    exact ((isDuallyWeaklyOrthomodular_iff_le_imp.mp hc) (le_sup_right : y ≤ x ⊔ y)).symm

/-- Round-trip identity from a D-implication `imp` on a lattice with `⊥`:
`dImplication (negOfImp imp) = imp`. -/
theorem dImplication_negOfImp_eq [OrderBot L] {imp : L → L → L} (himp : IsDImplication imp) :
    dImplication (negOfImp imp) = imp := by
  funext x y
  calc
    dImplication (negOfImp imp) x y = imp (x ⊔ y) ⊥ ⊔ y := rfl
    _ = (y ⊔ ⊥) ⊔ imp (y ⊔ x) ⊥ := by rw [sup_bot_eq, sup_comm x y, sup_comm]
    _ = imp x (y ⊔ ⊥) := himp.sup_sup_imp y ⊥ x
    _ = imp x y := by rw [sup_bot_eq]

/-- Round-trip identity from a dually weakly orthomodular operation `c` on a lattice with `⊥`:
`negOfImp (dImplication c) = c`. -/
theorem negOfImp_dImplication_eq [OrderBot L] (c : L → L) :
    negOfImp (dImplication c) = c := by
  funext x
  simp [negOfImp_apply, dImplication_apply]

variable (L) in
/-- Part (iii) of the D-implication correspondence: on any lattice `L` with `⊥`, D-implications
on `L` are in one-to-one correspondence with dually weakly orthomodular unary operations on `L`. -/
def dImplicationEquivDuallyWeaklyOrthomodular [OrderBot L] :
    { imp : L → L → L // IsDImplication imp } ≃ { c : L → L // IsDuallyWeaklyOrthomodular c } where
  toFun imp := ⟨negOfImp imp.1, imp.2.isDuallyWeaklyOrthomodular_negOfImp⟩
  invFun c := ⟨dImplication c.1, isDImplication_dImplication c.2⟩
  left_inv imp := Subtype.ext (dImplication_negOfImp_eq imp.2)
  right_inv c := Subtype.ext (negOfImp_dImplication_eq c.1)

variable (L) in
/-- Definitional expansion of `dImplicationEquivDuallyWeaklyOrthomodular`. -/
lemma dImplicationEquivDuallyWeaklyOrthomodular_def [OrderBot L] :
    dImplicationEquivDuallyWeaklyOrthomodular L =
      { toFun := fun imp ↦ ⟨negOfImp imp.1, imp.2.isDuallyWeaklyOrthomodular_negOfImp⟩
        invFun := fun c ↦ ⟨dImplication c.1, isDImplication_dImplication c.2⟩
        left_inv := fun imp ↦ Subtype.ext (dImplication_negOfImp_eq imp.2)
        right_inv := fun c ↦ Subtype.ext (negOfImp_dImplication_eq c.1) } := by
  rfl

/-- Evaluation of `dImplicationEquivDuallyWeaklyOrthomodular` on a D-implication. -/
@[simp, grind =]
lemma dImplicationEquivDuallyWeaklyOrthomodular_apply [OrderBot L]
    (imp : { imp : L → L → L // IsDImplication imp }) :
    (dImplicationEquivDuallyWeaklyOrthomodular L imp).1 = negOfImp imp.1 := by
  rfl

/-- Evaluation of the inverse of `dImplicationEquivDuallyWeaklyOrthomodular`. -/
@[simp, grind =]
lemma dImplicationEquivDuallyWeaklyOrthomodular_symm_apply [OrderBot L]
    (c : { c : L → L // IsDuallyWeaklyOrthomodular c }) :
    ((dImplicationEquivDuallyWeaklyOrthomodular L).symm c).1 = dImplication c.1 := by
  rfl

/-- Existential characterization of D-implications on a lattice with `⊥`: `imp` is a
D-implication if and only if there exists a dually weakly orthomodular operation $c$ with
$\mathrm{imp}(x, y) = c(x \sqcup y) \sqcup y$. -/
theorem isDImplication_iff_exists_isDuallyWeaklyOrthomodular [OrderBot L] {imp : L → L → L} :
    IsDImplication imp ↔
      ∃ c : L → L, IsDuallyWeaklyOrthomodular c ∧ ∀ x y : L, imp x y = c (x ⊔ y) ⊔ y := by
  refine ⟨fun himp ↦ ⟨negOfImp imp, himp.isDuallyWeaklyOrthomodular_negOfImp, fun x y ↦ ?_⟩, ?_⟩
  · exact congrFun (congrFun (dImplication_negOfImp_eq himp).symm x) y
  · rintro ⟨c, hc, hform⟩
    have himp : imp = dImplication c := funext₂ hform
    simpa [himp] using isDImplication_dImplication hc

/-- Remark: in every Boolean algebra, the D-implication $(x \sqcup y)^{\mathrm{c}} \sqcup y$
coincides with classical implication $x^{\mathrm{c}} \sqcup y$. -/
theorem dImplication_eq_sup_compl_of_booleanAlgebra {B : Type*} [BooleanAlgebra B] (x y : B) :
    dImplication Compl.compl x y = xᶜ ⊔ y := by
  calc
    dImplication Compl.compl x y = (x ⊔ y)ᶜ ⊔ y := rfl
    _ = (xᶜ ⊓ yᶜ) ⊔ y := by rw [compl_sup]
    _ = (xᶜ ⊔ y) ⊓ (yᶜ ⊔ y) := sup_inf_right xᶜ yᶜ y
    _ = (xᶜ ⊔ y) ⊓ ⊤ := by rw [compl_sup_eq_top]
    _ = xᶜ ⊔ y := inf_top_eq (xᶜ ⊔ y)

end DImplicationCorrespondence

section CompatibleDWOFamilies

/-- A *family of compatible dually weakly orthomodular sublattices* of a lattice `L` equips each
principal filter $[x) = \mathrm{Set.Ici}\;x$ with a dually weakly orthomodular unary operation
$(\cdot)^x$ satisfying the compatibility identity $z^x \sqcup y = z^y$ whenever $x \le y \le z$. -/
@[ext]
structure CompatibleDWOFamily (L : Type*) [Lattice L] where
  /-- The unary operation $(\cdot)^x$ on the principal filter $[x)$. -/
  compl : ∀ x : L, Set.Ici x → Set.Ici x
  /-- Each principal-filter sublattice $([x), \sqcup, \sqcap, (\cdot)^x)$ is dually weakly
  orthomodular. -/
  duallyWeaklyOrthomodular : ∀ x : L, IsDuallyWeaklyOrthomodular (compl x)
  /-- Compatibility condition across nested principal filters:
  $z^x \sqcup y = z^y$ whenever $x \le y \le z$. -/
  compatible : ∀ ⦃x y z : L⦄ (hxy : x ≤ y) (hyz : y ≤ z),
    (compl x ⟨z, hxy.trans hyz⟩ : L) ⊔ y = (compl y ⟨z, hyz⟩ : L)

variable {L : Type*} [Lattice L]

/-- Part (i) of the sublattice-family theorem: any D-implication `imp` on `L` induces a
`CompatibleDWOFamily L` with $y^x = y \to x$ for $x \le y$. -/
def compatibleDWOFamilyOfDImplication {imp : L → L → L} (himp : IsDImplication imp) :
    CompatibleDWOFamily L where
  compl x y := ⟨imp y.1 x, by
    calc
      x = (y.1 ⊔ x) ⊓ imp y.1 x := (himp.sup_inf_imp y.1 x).symm
      _ ≤ imp y.1 x := inf_le_right⟩
  duallyWeaklyOrthomodular x := by
    rw [isDuallyWeaklyOrthomodular_iff_le_imp]
    intro b c hbc
    apply Subtype.ext
    have hxb : x ≤ b.1 := b.2
    have hbc' : b.1 ≤ c.1 := hbc
    have h1 : (b.1 ⊔ x) ⊔ imp (b.1 ⊔ c.1) x = imp c.1 (b.1 ⊔ x) := himp.sup_sup_imp b.1 x c.1
    rw [sup_eq_left.mpr hxb, sup_eq_right.mpr hbc'] at h1
    change b.1 = c.1 ⊓ (b.1 ⊔ imp c.1 x)
    calc
      b.1 = (c.1 ⊔ b.1) ⊓ imp c.1 b.1 := (himp.sup_inf_imp c.1 b.1).symm
      _ = c.1 ⊓ (b.1 ⊔ imp c.1 x) := by rw [sup_eq_left.mpr hbc', h1]
  compatible x y z hxy hyz := by
    have h1 : (y ⊔ x) ⊔ imp (y ⊔ z) x = imp z (y ⊔ x) := himp.sup_sup_imp y x z
    rw [sup_eq_left.mpr hxy, sup_eq_right.mpr hyz] at h1
    change imp z x ⊔ y = imp z y
    rw [sup_comm]
    exact h1

/-- Evaluation of `compatibleDWOFamilyOfDImplication` on `y ∈ Set.Ici x`. -/
@[simp, grind =]
lemma compatibleDWOFamilyOfDImplication_compl_coe {imp : L → L → L} (himp : IsDImplication imp)
    (x : L) (y : Set.Ici x) :
    ((compatibleDWOFamilyOfDImplication himp).compl x y : L) = imp y.1 x := by
  rfl

/-- Part (ii) of the sublattice-family theorem: binary operation $x \to y := (x \sqcup y)^y$
induced by a `CompatibleDWOFamily L`. -/
@[expose] def dImplicationOfCompatibleDWOFamily (F : CompatibleDWOFamily L) (x y : L) : L :=
  (F.compl y ⟨x ⊔ y, le_sup_right⟩ : L)

/-- Definitional expansion of `dImplicationOfCompatibleDWOFamily`. -/
lemma dImplicationOfCompatibleDWOFamily_def (F : CompatibleDWOFamily L) (x y : L) :
    dImplicationOfCompatibleDWOFamily F x y = (F.compl y ⟨x ⊔ y, le_sup_right⟩ : L) :=
  rfl

/-- Evaluation lemma for `dImplicationOfCompatibleDWOFamily`. -/
@[simp, grind =]
lemma dImplicationOfCompatibleDWOFamily_apply (F : CompatibleDWOFamily L) (x y : L) :
    dImplicationOfCompatibleDWOFamily F x y = (F.compl y ⟨x ⊔ y, le_sup_right⟩ : L) :=
  rfl

/-- Every `CompatibleDWOFamily L` induces a D-implication via $x \to y := (x \sqcup y)^y$. -/
theorem isDImplication_dImplicationOfCompatibleDWOFamily (F : CompatibleDWOFamily L) :
    IsDImplication (dImplicationOfCompatibleDWOFamily F) := by
  refine ⟨fun x y ↦ ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
  · simp only [dImplicationOfCompatibleDWOFamily_apply]
    exact congrArg (fun z ↦ (F.compl x z : L))
      (Subtype.ext (by dsimp only; rw [sup_right_comm, sup_idem, sup_comm]))
  · simp only [dImplicationOfCompatibleDWOFamily_apply]
    have hxy : y ≤ x ⊔ y := le_sup_right
    have hyz : x ⊔ y ≤ (x ⊔ z) ⊔ y := sup_le_sup_right le_sup_left y
    have hcomp := F.compatible hxy hyz
    have h1 : (⟨(x ⊔ z) ⊔ y, hxy.trans hyz⟩ : Set.Ici y) =
        ⟨(x ⊔ z) ⊔ y, le_sup_right⟩ := rfl
    have h2 : (⟨(x ⊔ z) ⊔ y, hyz⟩ : Set.Ici (x ⊔ y)) =
        ⟨z ⊔ (x ⊔ y), le_sup_right⟩ := by
      apply Subtype.ext
      ac_rfl
    rw [sup_comm (x ⊔ y), ← h1, hcomp, h2]
  · simp only [dImplicationOfCompatibleDWOFamily_apply]
    have hbot : ∀ w : Set.Ici y, w ⊓ F.compl y w = (⊥ : Set.Ici y) :=
      (F.duallyWeaklyOrthomodular y).inf_compl_eq_bot
    have hw := congrArg Subtype.val (hbot ⟨x ⊔ y, le_sup_right⟩)
    simpa [Set.Ici.coe_inf, Set.Ici.coe_bot] using hw

/-- Round-trip identity from a D-implication to `CompatibleDWOFamily` and back. -/
theorem dImplicationOfCompatibleDWOFamily_ofDImplication {imp : L → L → L}
    (himp : IsDImplication imp) :
    dImplicationOfCompatibleDWOFamily (compatibleDWOFamilyOfDImplication himp) = imp := by
  funext x y
  simp only [dImplicationOfCompatibleDWOFamily_apply, compatibleDWOFamilyOfDImplication_compl_coe]
  rw [sup_comm x y]
  exact himp.sup_imp_left y x

/-- Round-trip identity from a `CompatibleDWOFamily` to a D-implication and back. -/
theorem compatibleDWOFamilyOfDImplication_ofFamily (F : CompatibleDWOFamily L) :
    compatibleDWOFamilyOfDImplication (isDImplication_dImplicationOfCompatibleDWOFamily F) = F := by
  ext x y
  simp only [compatibleDWOFamilyOfDImplication_compl_coe, dImplicationOfCompatibleDWOFamily_apply]
  exact congrArg (fun z ↦ (F.compl x z : L)) (Subtype.ext (sup_eq_left.mpr y.2))

variable (L) in
/-- Part (iii) of the sublattice-family theorem: on any lattice `L`, D-implications on `L` are in
one-to-one correspondence with families of compatible dually weakly orthomodular sublattices of
`L`. -/
def dImplicationEquivCompatibleDWOFamily :
    { imp : L → L → L // IsDImplication imp } ≃ CompatibleDWOFamily L where
  toFun imp := compatibleDWOFamilyOfDImplication imp.2
  invFun F := ⟨dImplicationOfCompatibleDWOFamily F,
    isDImplication_dImplicationOfCompatibleDWOFamily F⟩
  left_inv imp := Subtype.ext (dImplicationOfCompatibleDWOFamily_ofDImplication imp.2)
  right_inv F := compatibleDWOFamilyOfDImplication_ofFamily F

variable (L) in
/-- Definitional expansion of `dImplicationEquivCompatibleDWOFamily`. -/
lemma dImplicationEquivCompatibleDWOFamily_def :
    dImplicationEquivCompatibleDWOFamily L =
      { toFun := fun imp ↦ compatibleDWOFamilyOfDImplication imp.2
        invFun := fun F ↦ ⟨dImplicationOfCompatibleDWOFamily F,
          isDImplication_dImplicationOfCompatibleDWOFamily F⟩
        left_inv := fun imp ↦ Subtype.ext (dImplicationOfCompatibleDWOFamily_ofDImplication imp.2)
        right_inv := fun F ↦ compatibleDWOFamilyOfDImplication_ofFamily F } := by
  rfl

/-- Evaluation of `dImplicationEquivCompatibleDWOFamily` on a D-implication. -/
@[simp, grind =]
lemma dImplicationEquivCompatibleDWOFamily_apply
    (imp : { imp : L → L → L // IsDImplication imp }) :
    dImplicationEquivCompatibleDWOFamily L imp = compatibleDWOFamilyOfDImplication imp.2 := by
  rfl

/-- Evaluation of the inverse of `dImplicationEquivCompatibleDWOFamily`. -/
@[simp, grind =]
lemma dImplicationEquivCompatibleDWOFamily_symm_apply (F : CompatibleDWOFamily L) :
    ((dImplicationEquivCompatibleDWOFamily L).symm F).1 = dImplicationOfCompatibleDWOFamily F := by
  rfl

end CompatibleDWOFamilies

section DImplicationProperties

/-- For any dually weakly orthomodular operation `c`, recovering the D-implication
$x \to y = (x \sqcup y)^y$ from its induced compatible family of dually weakly orthomodular
principal-filter sublattices reproduces `dImplication c`. -/
theorem dImplication_eq_family_compl {L : Type*} [Lattice L] {c : L → L}
    (hc : IsDuallyWeaklyOrthomodular c) (x y : L) :
    dImplicationOfCompatibleDWOFamily
      (compatibleDWOFamilyOfDImplication (isDImplication_dImplication hc)) x y =
      dImplication c x y :=
  congrFun (congrFun (dImplicationOfCompatibleDWOFamily_ofDImplication
    (isDImplication_dImplication hc)) x) y

variable {L : Type*} [Lattice L] [Compl L] [IsDuallyWeaklyOrthomodularLattice L]

/-- Part (i) of the D-implication proposition (using the canonical smallest element `botElem L`
guaranteed on any nonempty dually weakly orthomodular lattice): $x \to 0 = x'$. -/
theorem dImplication_botElem [Nonempty L] (x : L) :
    dImplication (Compl.compl : L → L) x (IsDuallyWeaklyOrthomodularLattice.botElem L) = xᶜ := by
  have hbot : IsDuallyWeaklyOrthomodularLattice.botElem L ≤ x :=
    IsDuallyWeaklyOrthomodularLattice.botElem_le x
  have hbot' : IsDuallyWeaklyOrthomodularLattice.botElem L ≤ xᶜ :=
    IsDuallyWeaklyOrthomodularLattice.botElem_le xᶜ
  rw [dImplication_apply, sup_eq_left.mpr hbot, sup_eq_left.mpr hbot']

omit [IsDuallyWeaklyOrthomodularLattice L] in
/-- Part (i) of the D-implication proposition when `L` carries `OrderBot L`: $x \to \bot = x'$. -/
@[grind =]
theorem dImplication_bot [OrderBot L] (x : L) :
    dImplication (Compl.compl : L → L) x ⊥ = xᶜ := by
  simp [dImplication_apply]

omit [IsDuallyWeaklyOrthomodularLattice L] in
/-- Part (ii) of the D-implication proposition: if `L` has a greatest element $\top$, then
$x \to \top = \top$. -/
@[grind =]
theorem dImplication_top [OrderTop L] (x : L) :
    dImplication (Compl.compl : L → L) x ⊤ = ⊤ := by
  simp [dImplication_apply]

/-- Part (iii) of the D-implication proposition: if `L` has a greatest element $\top$, then
$\top \to x = x$. -/
@[grind =]
theorem top_dImplication [OrderTop L] (x : L) :
    dImplication (Compl.compl : L → L) ⊤ x = x := by
  have htop : (⊤ : L)ᶜ ≤ x := by
    calc
      (⊤ : L)ᶜ = ⊤ ⊓ (⊤ : L)ᶜ := (top_inf_eq (⊤ : L)ᶜ).symm
      _ ≤ x := IsDuallyWeaklyOrthomodularLattice.isDuallyWeaklyOrthomodular.inf_self_le ⊤ x
  rw [dImplication_apply, top_sup_eq, sup_eq_right.mpr htop]

/-- Part (iv) of the D-implication proposition: if `L` has a greatest element $\top$ and
$x \to y = \top$, then $x \le y$. -/
theorem le_of_dImplication_eq_top [OrderTop L] {x y : L}
    (h : dImplication (Compl.compl : L → L) x y = ⊤) : x ≤ y := by
  have himp := isDImplication_dImplication
    (IsDuallyWeaklyOrthomodularLattice.isDuallyWeaklyOrthomodular (L := L))
  have hinf : x ⊔ y = y := by
    calc
      x ⊔ y = (x ⊔ y) ⊓ ⊤ := (inf_top_eq (x ⊔ y)).symm
      _ = (x ⊔ y) ⊓ dImplication (Compl.compl : L → L) x y := by rw [h]
      _ = y := himp.sup_inf_imp x y
  exact le_sup_left.trans hinf.le

end DImplicationProperties

section Witness

/-- Concrete joint non-vacuity witness on the nontrivial lattice `Bool × Bool`: the canonical
D-implication `dImplication Compl.compl` satisfies `IsDImplication`, yields a `CompatibleDWOFamily`,
and evaluates cleanly on incomparable elements. -/
theorem boolProd_dImplication_witness :
    IsDImplication (dImplication (Compl.compl : Bool × Bool → Bool × Bool)) ∧
      dImplication (Compl.compl : Bool × Bool → Bool × Bool) (true, false) (false, true) =
        (false, true) := by
  refine ⟨isDImplication_dImplication
    IsDuallyWeaklyOrthomodularLattice.isDuallyWeaklyOrthomodular, ?_⟩
  decide

end Witness

end Papers.arxiv_2208_03759
