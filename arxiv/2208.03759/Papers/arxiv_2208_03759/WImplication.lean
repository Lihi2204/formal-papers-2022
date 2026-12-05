module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Chajda and Helmut Länger, "Implication in weakly and dually weakly orthomodular lattices",
arXiv:2208.03759, https://arxiv.org/abs/2208.03759 (DOI: 10.1007/978-3-030-52163-9_4).
Original paper copyright (c) 2022 Ivan Chajda and Helmut Länger, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.Lattice.WeaklyOrthomodular.OrthomodularBridge
public import Papers.arxiv_2208_03759.DImplication

/-!
# Sasaki Implication and W-Implications in Weakly Orthomodular Lattices

Formalization of the Sasaki implication and W-implication results from Ivan Chajda and Helmut
Länger, *Implication in weakly and dually weakly orthomodular lattices*
(`main.tex`), covering:

- Characterization of weak orthomodularity on bounded involutive lattices via the Sasaki
  implication $x \to y := (x' \sqcap y') \sqcup y$ and identities $0' = 1$ and
  $(x \to 0) \to (x \sqcap y) = x$, plus coincidence with classical implication
  in Boolean algebras.
- The equational definition of a W-implication (`IsWImplication`, `\label{equ4}`–`\label{equ6}`)
  and the one-to-one correspondence between W-implications and weakly orthomodular operations
  satisfying double negation on lattices with `0`.
- Identification of W-implication $x' \sqcup (x \sqcap y)$ with $(p_x(y'))'$ in orthomodular
  lattices and with $x' \sqcup y$ in Boolean algebras, and elementary properties of W-implications
  on weakly orthomodular lattices (`x → x = 1`, `x → 1 = 1`, `x ⊔ (x → y) = 1`,
  `x → (x ⊓ y) = x → y`, `x ≤ y → x → y = 1`, and `x → 0 = x'`).

## Main declarations

- `Papers.arxiv_2208_03759.sasakiImplication`,
  `Papers.arxiv_2208_03759.isWeaklyOrthomodular_iff_sasaki`,
  `Papers.arxiv_2208_03759.sasakiImplication_eq_compl_sasakiProj`,
  `Papers.arxiv_2208_03759.sasakiImplication_eq_sup_compl_of_booleanAlgebra`: Sasaki
  implication characterization of weak orthomodularity, ortholattice projection identity, and
  Boolean specialization.
- `Papers.arxiv_2208_03759.IsWImplication`, `Papers.arxiv_2208_03759.wImplication`,
  `Papers.arxiv_2208_03759.IsWImplication.isWeaklyOrthomodular_negOfImp`,
  `Papers.arxiv_2208_03759.IsWImplication.involutive_negOfImp`,
  `Papers.arxiv_2208_03759.isWImplication_wImplication`,
  `Papers.arxiv_2208_03759.wImplicationEquivWeaklyOrthomodular`,
  `Papers.arxiv_2208_03759.isWImplication_iff_exists_isWeaklyOrthomodular`: W-implication
  axioms and one-to-one correspondence with involutive weakly orthomodular operations.
- `Papers.arxiv_2208_03759.wImplication_eq_compl_sasakiProj_compl`,
  `Papers.arxiv_2208_03759.wImplication_eq_sup_compl_of_booleanAlgebra`: orthomodular
  Sasaki projection and Boolean specializations.
- `Papers.arxiv_2208_03759.wImplication_self_topElem`,
  `Papers.arxiv_2208_03759.wImplication_self_top`,
  `Papers.arxiv_2208_03759.wImplication_topElem`,
  `Papers.arxiv_2208_03759.wImplication_top`,
  `Papers.arxiv_2208_03759.sup_wImplication_topElem`,
  `Papers.arxiv_2208_03759.sup_wImplication_top`,
  `Papers.arxiv_2208_03759.wImplication_inf_left`,
  `Papers.arxiv_2208_03759.wImplication_eq_topElem_of_le`,
  `Papers.arxiv_2208_03759.wImplication_eq_top_of_le`,
  `Papers.arxiv_2208_03759.wImplication_bot`: elementary W-implication identities and
  properties on weakly orthomodular lattices (with `[OrderTop L]` counterparts).

## Source correspondence

References `main.tex`:
- Remark (lines 92–96): `sasakiImplication_eq_compl_sasakiProj`.
- Theorem (lines 203–214): `sasakiImplication`,
  `isWeaklyOrthomodular_iff_sasaki`.
- Remark (line 236): `sasakiImplication_eq_sup_compl_of_booleanAlgebra`.
- W-implication identities (`\label{equ4}`, lines 240–245):
  `IsWImplication`, `IsWImplication.neg_neg`, `IsWImplication.inf_neg_imp`,
  `IsWImplication.inf_sup_neg`.
- Theorem (`\label{th3}`, lines 248–255): `IsWImplication.isWeaklyOrthomodular_negOfImp`,
  `IsWImplication.involutive_negOfImp`, `isWImplication_wImplication`,
  `wImplicationEquivWeaklyOrthomodular`, `isWImplication_iff_exists_isWeaklyOrthomodular`.
- Remark (lines 283–288): `wImplication_eq_compl_sasakiProj_compl`,
  `wImplication_eq_sup_compl_of_booleanAlgebra`.
- Proposition (lines 320–330): `wImplication_self_topElem`, `wImplication_self_top`,
  `wImplication_topElem`, `wImplication_top`, `sup_wImplication_topElem`, `sup_wImplication_top`,
  `wImplication_inf_left`, `wImplication_eq_topElem_of_le`, `wImplication_eq_top_of_le`,
  `wImplication_bot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_03759

open PaperLib

section SasakiImplication

variable {L : Type*} [Lattice L]

/-- Sasaki implication $x \to y := (c(x) \sqcap c(y)) \sqcup y$ induced by a unary operation
$c : L \to L$. -/
@[expose] def sasakiImplication (c : L → L) (x y : L) : L :=
  (c x ⊓ c y) ⊔ y

/-- Definitional expansion of `sasakiImplication`. -/
lemma sasakiImplication_def (c : L → L) (x y : L) :
    sasakiImplication c x y = (c x ⊓ c y) ⊔ y :=
  rfl

/-- Evaluation lemma for `sasakiImplication`. -/
@[simp, grind =]
lemma sasakiImplication_apply (c : L → L) (x y : L) :
    sasakiImplication c x y = (c x ⊓ c y) ⊔ y :=
  rfl

/-- Characterization of weak orthomodularity via Sasaki implication: on a bounded lattice with an
involutive unary operation `c` and `imp x y = (c x ⊓ c y) ⊔ y`, `c` is weakly orthomodular if
and only if `c ⊥ = ⊤` and `(x → ⊥) → (x ⊓ y) = x` for all `x, y ∈ L`. -/
theorem isWeaklyOrthomodular_iff_sasaki [BoundedOrder L] {c : L → L} {imp : L → L → L}
    (himp : ∀ x y : L, imp x y = sasakiImplication c x y) (hinv : ∀ x : L, c (c x) = x) :
    IsWeaklyOrthomodular c ↔ c ⊥ = ⊤ ∧ ∀ x y : L, imp (imp x ⊥) (x ⊓ y) = x := by
  refine ⟨fun hc ↦ ⟨hc.compl_bot, fun x y ↦ ?_⟩, ?_⟩
  · have hbot : c ⊥ = ⊤ := hc.compl_bot
    simp only [himp, sasakiImplication_apply, hbot, inf_top_eq, sup_bot_eq, hinv]
    rw [sup_comm]
    exact hc x y
  · rintro ⟨hbot, hid⟩
    rw [isWeaklyOrthomodular_iff_le_imp]
    intro a b hab
    have hcalc : a ⊔ (b ⊓ c a) = imp (imp b ⊥) a := by
      simp only [himp, sasakiImplication_apply, hbot, inf_top_eq, sup_bot_eq, hinv]
      rw [sup_comm]
    rw [hcalc, ← inf_eq_right.mpr hab]
    exact (hid b a).symm

/-- In every ortholattice (in particular, every orthomodular lattice), the Sasaki implication
$x \to y := (x' \sqcap y') \sqcup y$ coincides with $(p_{y'}(x))'$, where
$p_b(a) = (a \sqcup b') \sqcap b$ is the Sasaki projection. -/
theorem sasakiImplication_eq_compl_sasakiProj {O : Type*} [Ortholattice O] (x y : O) :
    sasakiImplication Compl.compl x y = (Ortholattice.sasakiProj yᶜ x)ᶜ := by
  rw [sasakiImplication_apply, Ortholattice.sasakiProj_def, Ortholattice.compl_inf,
    Ortholattice.compl_sup, Ortholattice.compl_compl, sup_comm, inf_comm]

/-- Remark: in every Boolean algebra, the Sasaki implication $(x^{\mathrm{c}} \sqcap
y^{\mathrm{c}}) \sqcup y$ coincides with classical implication $x^{\mathrm{c}} \sqcup y$. -/
theorem sasakiImplication_eq_sup_compl_of_booleanAlgebra {B : Type*} [BooleanAlgebra B]
    (x y : B) : sasakiImplication Compl.compl x y = xᶜ ⊔ y := by
  calc
    sasakiImplication Compl.compl x y = (xᶜ ⊓ yᶜ) ⊔ y := rfl
    _ = (xᶜ ⊔ y) ⊓ (yᶜ ⊔ y) := sup_inf_right xᶜ yᶜ y
    _ = (xᶜ ⊔ y) ⊓ ⊤ := by rw [compl_sup_eq_top]
    _ = xᶜ ⊔ y := inf_top_eq (xᶜ ⊔ y)

end SasakiImplication

section WImplicationDefs

variable {L : Type*} [Lattice L]

/-- A binary operation `imp` on a lattice `L` with `⊥` is a *W-implication* if it satisfies
$(x \to \bot) \to \bot = x$, $((x \sqcap y) \to \bot) \to x = x$, and
$(x \sqcap y) \sqcup (x \to \bot) = x \to y$ for all $x, y \in L$. -/
@[expose] def IsWImplication [OrderBot L] (imp : L → L → L) : Prop :=
  (∀ x : L, imp (imp x ⊥) ⊥ = x) ∧
    (∀ x y : L, imp (imp (x ⊓ y) ⊥) x = x) ∧
    (∀ x y : L, (x ⊓ y) ⊔ imp x ⊥ = imp x y)

/-- Definitional expansion of `IsWImplication`. -/
lemma isWImplication_def [OrderBot L] (imp : L → L → L) :
    IsWImplication imp =
      ((∀ x : L, imp (imp x ⊥) ⊥ = x) ∧
        (∀ x y : L, imp (imp (x ⊓ y) ⊥) x = x) ∧
        (∀ x y : L, (x ⊓ y) ⊔ imp x ⊥ = imp x y)) :=
  rfl

/-- Logical equivalence unfolding `IsWImplication`. -/
@[simp, grind =]
lemma isWImplication_iff [OrderBot L] {imp : L → L → L} :
    IsWImplication imp ↔
      (∀ x : L, imp (imp x ⊥) ⊥ = x) ∧
        (∀ x y : L, imp (imp (x ⊓ y) ⊥) x = x) ∧
        (∀ x y : L, (x ⊓ y) ⊔ imp x ⊥ = imp x y) :=
  Iff.rfl

/-- First W-implication identity: `(x → ⊥) → ⊥ = x`. -/
lemma IsWImplication.neg_neg [OrderBot L] {imp : L → L → L} (h : IsWImplication imp) (x : L) :
    imp (imp x ⊥) ⊥ = x :=
  h.1 x

/-- Second W-implication identity: `((x ⊓ y) → ⊥) → x = x`. -/
lemma IsWImplication.inf_neg_imp [OrderBot L] {imp : L → L → L} (h : IsWImplication imp)
    (x y : L) : imp (imp (x ⊓ y) ⊥) x = x :=
  h.2.1 x y

/-- Third W-implication identity: `(x ⊓ y) ⊔ (x → ⊥) = x → y`. -/
lemma IsWImplication.inf_sup_neg [OrderBot L] {imp : L → L → L} (h : IsWImplication imp)
    (x y : L) : (x ⊓ y) ⊔ imp x ⊥ = imp x y :=
  h.2.2 x y

/-- Canonical W-implication $x \to y := c(x) \sqcup (x \sqcap y)$ induced by a unary operation
$c : L \to L$. -/
@[expose] def wImplication (c : L → L) (x y : L) : L :=
  c x ⊔ (x ⊓ y)

/-- Definitional expansion of `wImplication`. -/
lemma wImplication_def (c : L → L) (x y : L) :
    wImplication c x y = c x ⊔ (x ⊓ y) :=
  rfl

/-- Evaluation lemma for `wImplication`. -/
@[simp, grind =]
lemma wImplication_apply (c : L → L) (x y : L) :
    wImplication c x y = c x ⊔ (x ⊓ y) :=
  rfl

end WImplicationDefs

section WImplicationCorrespondence

variable {L : Type*} [Lattice L]

/-- Part (i) of the W-implication correspondence: if `imp` is a W-implication on a lattice with
`⊥`, then `negOfImp imp` is weakly orthomodular. -/
theorem IsWImplication.isWeaklyOrthomodular_negOfImp [OrderBot L] {imp : L → L → L}
    (himp : IsWImplication imp) : IsWeaklyOrthomodular (negOfImp imp) := by
  rw [isWeaklyOrthomodular_iff_le_imp]
  intro a b hab
  symm
  calc
    a ⊔ (b ⊓ negOfImp imp a) = (negOfImp imp a ⊓ b) ⊔ (imp (imp a ⊥) ⊥) := by
      rw [negOfImp_apply, inf_comm, himp.neg_neg a, sup_comm]
    _ = imp (imp a ⊥) b := himp.inf_sup_neg (imp a ⊥) b
    _ = imp (imp (b ⊓ a) ⊥) b := by rw [inf_eq_right.mpr hab]
    _ = b := himp.inf_neg_imp b a

/-- Part (i) of the W-implication correspondence (double negation): if `imp` is a W-implication on
a lattice with `⊥`, then `negOfImp imp` satisfies double negation. -/
theorem IsWImplication.involutive_negOfImp [OrderBot L] {imp : L → L → L}
    (himp : IsWImplication imp) : Function.Involutive (negOfImp imp) :=
  fun x ↦ himp.neg_neg x

/-- Part (ii) of the W-implication correspondence: if $c : L \to L$ is weakly orthomodular and
involutive ($c(c(x)) = x$), then `wImplication c` is a W-implication. -/
theorem isWImplication_wImplication [OrderBot L] {c : L → L} (hc : IsWeaklyOrthomodular c)
    (hinv : Function.Involutive c) : IsWImplication (wImplication c) := by
  have hbot : ∀ x : L, wImplication c x ⊥ = c x := fun x ↦ by
    simp [wImplication_apply]
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · rw [hbot, hbot, hinv x]
  · rw [hbot, wImplication_apply, hinv (x ⊓ y), inf_comm (c (x ⊓ y)) x]
    exact hc x y
  · rw [hbot, wImplication_apply, sup_comm]

/-- Round-trip identity from a W-implication `imp` on a lattice with `⊥`:
`wImplication (negOfImp imp) = imp`. -/
theorem wImplication_negOfImp_eq [OrderBot L] {imp : L → L → L} (himp : IsWImplication imp) :
    wImplication (negOfImp imp) = imp := by
  funext x y
  calc
    wImplication (negOfImp imp) x y = imp x ⊥ ⊔ (x ⊓ y) := rfl
    _ = (x ⊓ y) ⊔ imp x ⊥ := sup_comm _ _
    _ = imp x y := himp.inf_sup_neg x y

/-- Round-trip identity from a unary operation `c` on a lattice with `⊥`:
`negOfImp (wImplication c) = c`. -/
theorem negOfImp_wImplication_eq [OrderBot L] (c : L → L) :
    negOfImp (wImplication c) = c := by
  funext x
  simp [negOfImp_apply, wImplication_apply]

variable (L) in
/-- Part (iii) of the W-implication correspondence: on any lattice `L` with `⊥`, W-implications on
`L` are in one-to-one correspondence with weakly orthomodular unary operations satisfying the
double negation law. -/
def wImplicationEquivWeaklyOrthomodular [OrderBot L] :
    { imp : L → L → L // IsWImplication imp } ≃
      { c : L → L // IsWeaklyOrthomodular c ∧ Function.Involutive c } where
  toFun imp :=
    ⟨negOfImp imp.1, ⟨imp.2.isWeaklyOrthomodular_negOfImp, imp.2.involutive_negOfImp⟩⟩
  invFun c := ⟨wImplication c.1, isWImplication_wImplication c.2.1 c.2.2⟩
  left_inv imp := Subtype.ext (wImplication_negOfImp_eq imp.2)
  right_inv c := Subtype.ext (negOfImp_wImplication_eq c.1)

variable (L) in
/-- Definitional expansion of `wImplicationEquivWeaklyOrthomodular`. -/
lemma wImplicationEquivWeaklyOrthomodular_def [OrderBot L] :
    wImplicationEquivWeaklyOrthomodular L =
      { toFun := fun imp ↦
          ⟨negOfImp imp.1, ⟨imp.2.isWeaklyOrthomodular_negOfImp, imp.2.involutive_negOfImp⟩⟩
        invFun := fun c ↦ ⟨wImplication c.1, isWImplication_wImplication c.2.1 c.2.2⟩
        left_inv := fun imp ↦ Subtype.ext (wImplication_negOfImp_eq imp.2)
        right_inv := fun c ↦ Subtype.ext (negOfImp_wImplication_eq c.1) } := by
  rfl

/-- Evaluation of `wImplicationEquivWeaklyOrthomodular` on a W-implication. -/
@[simp, grind =]
lemma wImplicationEquivWeaklyOrthomodular_apply [OrderBot L]
    (imp : { imp : L → L → L // IsWImplication imp }) :
    (wImplicationEquivWeaklyOrthomodular L imp).1 = negOfImp imp.1 := by
  rfl

/-- Evaluation of the inverse of `wImplicationEquivWeaklyOrthomodular`. -/
@[simp, grind =]
lemma wImplicationEquivWeaklyOrthomodular_symm_apply [OrderBot L]
    (c : { c : L → L // IsWeaklyOrthomodular c ∧ Function.Involutive c }) :
    ((wImplicationEquivWeaklyOrthomodular L).symm c).1 = wImplication c.1 := by
  rfl

/-- Existential characterization of W-implications on a lattice with `⊥`: `imp` is a
W-implication if and only if there exists a weakly orthomodular operation $c$ satisfying the double
negation law with $\mathrm{imp}(x, y) = c(x) \sqcup (x \sqcap y)$. -/
theorem isWImplication_iff_exists_isWeaklyOrthomodular [OrderBot L] {imp : L → L → L} :
    IsWImplication imp ↔
      ∃ c : L → L, IsWeaklyOrthomodular c ∧ Function.Involutive c ∧
        ∀ x y : L, imp x y = c x ⊔ (x ⊓ y) := by
  refine ⟨fun himp ↦
    ⟨negOfImp imp, himp.isWeaklyOrthomodular_negOfImp, himp.involutive_negOfImp,
      fun x y ↦ congrFun (congrFun (wImplication_negOfImp_eq himp).symm x) y⟩, ?_⟩
  rintro ⟨c, hc, hinv, hform⟩
  have himp : imp = wImplication c := funext₂ hform
  simpa [himp] using isWImplication_wImplication hc hinv

/-- Remark: in an ortholattice, `wImplication Compl.compl x y` coincides with
`(Ortholattice.sasakiProj x yᶜ)ᶜ` (as well as with `Ortholattice.sasakiHook x y`). -/
theorem wImplication_eq_compl_sasakiProj_compl {O : Type*} [Ortholattice O] (x y : O) :
    wImplication Compl.compl x y = (Ortholattice.sasakiProj x yᶜ)ᶜ := by
  rw [wImplication_apply, Ortholattice.compl_sasakiProj_compl, Ortholattice.sasakiHook_def]

/-- Remark: in every Boolean algebra, the W-implication $x^{\mathrm{c}} \sqcup (x \sqcap y)$
coincides with classical implication $x^{\mathrm{c}} \sqcup y$. -/
theorem wImplication_eq_sup_compl_of_booleanAlgebra {B : Type*} [BooleanAlgebra B] (x y : B) :
    wImplication Compl.compl x y = xᶜ ⊔ y := by
  calc
    wImplication Compl.compl x y = xᶜ ⊔ (x ⊓ y) := rfl
    _ = (xᶜ ⊔ x) ⊓ (xᶜ ⊔ y) := sup_inf_left xᶜ x y
    _ = ⊤ ⊓ (xᶜ ⊔ y) := by rw [compl_sup_eq_top]
    _ = xᶜ ⊔ y := top_inf_eq (xᶜ ⊔ y)

end WImplicationCorrespondence

section WImplicationProperties

variable {L : Type*} [Lattice L] [Compl L] [IsWeaklyOrthomodularLattice L]

/-- Part (i) of the W-implication proposition (using the canonical greatest element `topElem L`):
$x \to x = 1$. -/
theorem wImplication_self_topElem [Nonempty L] (x : L) :
    wImplication (Compl.compl : L → L) x x = IsWeaklyOrthomodularLattice.topElem L := by
  rw [wImplication_apply, inf_idem, sup_comm, IsWeaklyOrthomodularLattice.sup_compl_eq_topElem]

/-- Part (i) of the W-implication proposition when `L` carries `OrderTop L`: $x \to x = \top$. -/
@[grind =]
theorem wImplication_self_top [OrderTop L] (x : L) :
    wImplication (Compl.compl : L → L) x x = ⊤ := by
  rw [wImplication_apply, inf_idem, sup_comm, IsWeaklyOrthomodularLattice.sup_compl_eq_top]

/-- Part (ii) of the W-implication proposition (using `topElem L`): $x \to 1 = 1$. -/
theorem wImplication_topElem [Nonempty L] (x : L) :
    wImplication (Compl.compl : L → L) x (IsWeaklyOrthomodularLattice.topElem L) =
      IsWeaklyOrthomodularLattice.topElem L := by
  rw [wImplication_apply, inf_eq_left.mpr (IsWeaklyOrthomodularLattice.le_topElem x), sup_comm,
    IsWeaklyOrthomodularLattice.sup_compl_eq_topElem]

/-- Part (ii) of the W-implication proposition when `L` carries `OrderTop L`:
$x \to \top = \top$. -/
@[grind =]
theorem wImplication_top [OrderTop L] (x : L) :
    wImplication (Compl.compl : L → L) x ⊤ = ⊤ := by
  rw [wImplication_apply, inf_top_eq, sup_comm, IsWeaklyOrthomodularLattice.sup_compl_eq_top]

/-- Part (iii) of the W-implication proposition (using `topElem L`): $x \sqcup (x \to y) = 1$. -/
theorem sup_wImplication_topElem [Nonempty L] (x y : L) :
    x ⊔ wImplication (Compl.compl : L → L) x y = IsWeaklyOrthomodularLattice.topElem L := by
  rw [wImplication_apply, ← sup_assoc, IsWeaklyOrthomodularLattice.sup_compl_eq_topElem]
  exact sup_eq_left.mpr (IsWeaklyOrthomodularLattice.le_topElem (x ⊓ y))

/-- Part (iii) of the W-implication proposition when `L` carries `OrderTop L`:
$x \sqcup (x \to y) = \top$. -/
@[grind =]
theorem sup_wImplication_top [OrderTop L] (x y : L) :
    x ⊔ wImplication (Compl.compl : L → L) x y = ⊤ := by
  rw [wImplication_apply, ← sup_assoc, IsWeaklyOrthomodularLattice.sup_compl_eq_top, top_sup_eq]

omit [IsWeaklyOrthomodularLattice L] in
/-- Absorption identity for W-implication: $x \to (x \sqcap y) = x \to y$. -/
@[grind =]
theorem wImplication_inf_left (x y : L) :
    wImplication (Compl.compl : L → L) x (x ⊓ y) = wImplication Compl.compl x y := by
  rw [wImplication_apply, wImplication_apply, ← inf_assoc, inf_idem]

/-- Part (v) of the W-implication proposition (using `topElem L`):
$x \le y \implies x \to y = 1$. -/
theorem wImplication_eq_topElem_of_le [Nonempty L] {x y : L} (h : x ≤ y) :
    wImplication (Compl.compl : L → L) x y = IsWeaklyOrthomodularLattice.topElem L := by
  rw [wImplication_apply, inf_eq_left.mpr h, sup_comm,
    IsWeaklyOrthomodularLattice.sup_compl_eq_topElem]

/-- Part (v) of the W-implication proposition when `L` carries `OrderTop L`:
$x \le y \implies x \to y = \top$. -/
theorem wImplication_eq_top_of_le [OrderTop L] {x y : L} (h : x ≤ y) :
    wImplication (Compl.compl : L → L) x y = ⊤ := by
  rw [wImplication_apply, inf_eq_left.mpr h, sup_comm,
    IsWeaklyOrthomodularLattice.sup_compl_eq_top]

omit [IsWeaklyOrthomodularLattice L] in
/-- W-implication into the smallest element `⊥`: $x \to \bot = x'$. -/
@[grind =]
theorem wImplication_bot [OrderBot L] (x : L) :
    wImplication (Compl.compl : L → L) x ⊥ = xᶜ := by
  simp [wImplication_apply]

end WImplicationProperties

section Witness

/-- Concrete non-vacuity witness on `Bool × Bool`: `wImplication Compl.compl` satisfies
`IsWImplication` and the W-implication laws. -/
theorem boolProd_wImplication_witness :
    IsWImplication (wImplication (Compl.compl : Bool × Bool → Bool × Bool)) ∧
      wImplication (Compl.compl : Bool × Bool → Bool × Bool) (true, false) (false, true) =
        (false, true) := by
  refine ⟨isWImplication_wImplication IsWeaklyOrthomodularLattice.isWeaklyOrthomodular
    compl_involutive, ?_⟩
  decide

/-- Concrete non-vacuity witness on `Bool × Bool`: `isWeaklyOrthomodular_iff_sasaki` applies to
componentwise Boolean negation and its Sasaki implication. -/
theorem boolProd_sasaki_witness :
    (Compl.compl (⊥ : Bool × Bool) = ⊤) ∧
      ∀ x y : Bool × Bool,
        sasakiImplication Compl.compl (sasakiImplication Compl.compl x ⊥) (x ⊓ y) = x :=
  (isWeaklyOrthomodular_iff_sasaki (c := (Compl.compl : Bool × Bool → Bool × Bool))
    (fun _ _ ↦ rfl) compl_involutive).mp
    IsWeaklyOrthomodularLattice.isWeaklyOrthomodular

end Witness

end Papers.arxiv_2208_03759
