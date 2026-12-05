module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Markhinina, T. Nasybullov, "Verbal
   quandles with one parameter", arXiv:2204.11308 (v1), https://arxiv.org/abs/2204.11308.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Constructions
public import PaperLib.Algebra.Quandle.RightAction
public import PaperLib.Algebra.Quandle.YangBaxter
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Foundations for Verbal Quandles with Parameters

This module develops the foundational definitions, convention bridges, Yang--Baxter solutions,
group quandle examples, free-group word evaluation operations, and sufficient word families for
verbal quandles with parameters, formalized in Lean with standard axioms.

In Markhinina--Nasybullov (`arXiv:2204.11308v1`), a quandle $(Q, *)$ is axiomatized using right
multiplication $S_x(y) = y * x$ and right self-distributivity $(x * y) * z = (x * z) * (y * z)$,
whereas `Mathlib.Algebra.Quandle` axiomatizes `Shelf.act` ($x \triangleright y$) using left
multiplication and left self-distributivity, and `PaperLib.Algebra.Quandle.RightAction`
axiomatizes `Quandle.RightQuandle` directly using right-action self-distributivity. Under the
canonical `RightAction` bridges (`rightQuandleOfIsQuandleOp`, `leftQuandleOfIsQuandleOp`) and the
transpose dictionary $x \triangleright y = y * x$, the axioms match identically, and the
set-theoretic Yang--Baxter braiding $r(x, y) = (y * x, x)$ coincides with `Shelf.braiding`.

## Main declarations

- `Papers.arxiv_2204_11308.IsQuandleOp`, `Papers.arxiv_2204_11308.isQuandleOp_of_quandle`,
  `Papers.arxiv_2204_11308.isQuandleOp_iff_exists_quandle`,
  `Papers.arxiv_2204_11308.isQuandleOp_of_rightQuandle`,
  `Papers.arxiv_2204_11308.isQuandleOp_iff_exists_rightQuandle`,
  `Papers.arxiv_2204_11308.rightQuandleOfIsQuandleOp`,
  `Papers.arxiv_2204_11308.leftQuandleOfIsQuandleOp`,
  `Papers.arxiv_2204_11308.isQuandleOp_congr_equiv`: right-distributive quandle predicate,
  bridges to `Quandle` and `Quandle.RightQuandle`, and transport across equivalences.
- `Papers.arxiv_2204_11308.quandleBraiding`,
  `Papers.arxiv_2204_11308.quandleBraiding_eq_crossingBraiding`,
  `Papers.arxiv_2204_11308.quandleBraiding_eq_shelf_braiding`,
  `Papers.arxiv_2204_11308.bijective_quandleBraiding_of_isQuandleOp`,
  `Papers.arxiv_2204_11308.isYBESolution_quandleBraiding_of_isQuandleOp`,
  `Papers.arxiv_2204_11308.isNondegenerateYBESolution_quandleBraiding_of_isQuandleOp`,
  `Papers.arxiv_2204_11308.quandleBraiding_braid_eq`: set-theoretic Yang--Baxter braiding
  $r(x, y) = (y * x, x)$ associated with a quandle operation.
- `Papers.arxiv_2204_11308.conjOp`, `Papers.arxiv_2204_11308.isQuandleOp_conjOp`,
  `Papers.arxiv_2204_11308.coreOp`, `Papers.arxiv_2204_11308.isQuandleOp_coreOp`,
  `Papers.arxiv_2204_11308.coreOp_eq_sq_mul_inv`, `Papers.arxiv_2204_11308.takasakiOp`,
  `Papers.arxiv_2204_11308.isQuandleOp_takasakiOp`,
  `Papers.arxiv_2204_11308.takasakiOp_eq_two_nsmul_sub`: conjugation, core, and Takasaki
  quandle operations on groups and links to `Quandle.ConjN (-1) G`, `Quandle.Core G`,
  `Quandle.AddCore A`, and their `Quandle.RightQuandle` counterparts.
- `Papers.arxiv_2204_11308.genX`, `Papers.arxiv_2204_11308.genY`,
  `Papers.arxiv_2204_11308.genZ`, `Papers.arxiv_2204_11308.yzEmbed`,
  `Papers.arxiv_2204_11308.paramEmbed`, `Papers.arxiv_2204_11308.paramToYZ`,
  `Papers.arxiv_2204_11308.verbalOpN`, `Papers.arxiv_2204_11308.verbalOp₀`,
  `Papers.arxiv_2204_11308.verbalOp₀_def`, `Papers.arxiv_2204_11308.verbalOp₁`,
  `Papers.arxiv_2204_11308.verbalOp₁_def`, `Papers.arxiv_2204_11308.map_verbalOpN`,
  `Papers.arxiv_2204_11308.map_verbalOp₀`, `Papers.arxiv_2204_11308.map_verbalOp₁`,
  `Papers.arxiv_2204_11308.isQuandleOp_verbalOpN_congr_mulEquiv`,
  `Papers.arxiv_2204_11308.generalWord`: free-group generators, canonical embeddings, verbal
  operations with $n$, $0$, and $1$ parameters, isomorphism invariance, and the reduced
  idempotent-invertible normal form word.
- `Papers.arxiv_2204_11308.coreWord`, `Papers.arxiv_2204_11308.conjPowerWord`,
  `Papers.arxiv_2204_11308.leftParamWord`, `Papers.arxiv_2204_11308.rightParamWord`,
  `Papers.arxiv_2204_11308.shiftedConjWord`,
  `Papers.arxiv_2204_11308.verbalOp₀_coreWord_eq_coreOp`,
  `Papers.arxiv_2204_11308.verbalOp₀_conjPowerWord_one_eq_conjOp`, and their unconditional
  `IsQuandleOp` theorems over arbitrary groups.

## Source correspondence

`main.tex`:
- Section 1 preliminaries (lines 41--46): quandle axioms `(q1)`, `(q2)`, `(q3)` (`IsQuandleOp`)
  and equivalence with `Mathlib.Algebra.Quandle` and `PaperLib.Algebra.Quandle.RightAction`.
- Section 1, Equation  (lines 52--59): bijective set-theoretic Yang--Baxter
  solution $r(x, y) = (y * x, x)$ (`quandleBraiding`, `quandleBraiding_braid_eq`).
- Section 1 group quandles and parameterized verbal operations (lines 65--77): conjugation, core,
  and Takasaki quandles (`conjOp`, `coreOp`, `coreOp_eq_sq_mul_inv`, `takasakiOp`,
  `takasakiOp_eq_two_nsmul_sub`), verbal operations (`verbalOp₀`, `verbalOp₁`, `verbalOpN`).
- Section 2, Equation  (lines 95--103), and Section 1 / Section 3 word
  families (lines 68--88, 336--347): `generalWord`, `coreWord`, `conjPowerWord`, `leftParamWord`,
  `rightParamWord`, `shiftedConjWord`, and sufficiency proofs.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_11308

open PaperLib
open scoped Quandles

/-! ### Section 1: Right-Quandle Axiomatization and Bridges to `Quandle` / `RightQuandle` -/

/-- Right-distributive quandle predicate on a binary operation $\mathrm{op} : Q \to Q \to Q$,
requiring idempotence $\mathrm{op}(x, x) = x$, bijectivity of every right translation
$y \mapsto \mathrm{op}(y, x)$, and right self-distributivity
$\mathrm{op}(\mathrm{op}(x, y), z) = \mathrm{op}(\mathrm{op}(x, z), \mathrm{op}(y, z))$. -/
@[expose] def IsQuandleOp {Q : Type*} (op : Q → Q → Q) : Prop :=
  (∀ x : Q, op x x = x) ∧
    (∀ x : Q, Function.Bijective (fun y ↦ op y x)) ∧
    (∀ x y z : Q, op (op x y) z = op (op x z) (op y z))

/-- Definitional equality for `IsQuandleOp`. -/
theorem isQuandleOp_def {Q : Type*} (op : Q → Q → Q) :
    IsQuandleOp op =
      ((∀ x : Q, op x x = x) ∧
        (∀ x : Q, Function.Bijective (fun y ↦ op y x)) ∧
        (∀ x y z : Q, op (op x y) z = op (op x z) (op y z))) := rfl
/-- Unfolding characterization of `IsQuandleOp`. -/
@[simp, grind =] theorem isQuandleOp_iff {Q : Type*} (op : Q → Q → Q) :
    IsQuandleOp op ↔
      (∀ x : Q, op x x = x) ∧
        (∀ x : Q, Function.Bijective (fun y ↦ op y x)) ∧
        (∀ x y z : Q, op (op x y) z = op (op x z) (op y z)) := Iff.rfl
/-- Idempotence $\mathrm{op}(x, x) = x$ of a right-quandle operation. -/
theorem IsQuandleOp.idem {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op) (x : Q) :
    op x x = x := h.1 x
/-- Bijectivity of right multiplication $y \mapsto \mathrm{op}(y, x)$ for a right-quandle
operation. -/
theorem IsQuandleOp.bijective_right {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op) (x : Q) :
    Function.Bijective (fun y ↦ op y x) := h.2.1 x
/-- Injectivity of right multiplication $y \mapsto \mathrm{op}(y, x)$ for a right-quandle
operation. -/
theorem IsQuandleOp.injective_right {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op) (x : Q) :
    Function.Injective (fun y ↦ op y x) := (h.bijective_right x).injective
/-- Surjectivity of right multiplication $y \mapsto \mathrm{op}(y, x)$ for a right-quandle
operation. -/
theorem IsQuandleOp.surjective_right {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op) (x : Q) :
    Function.Surjective (fun y ↦ op y x) := (h.bijective_right x).surjective
/-- Right self-distributivity $\mathrm{op}(\mathrm{op}(x, y), z) =
\mathrm{op}(\mathrm{op}(x, z), \mathrm{op}(y, z))$ of a right-quandle operation. -/
theorem IsQuandleOp.right_distrib {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op)
    (x y z : Q) : op (op x y) z = op (op x z) (op y z) := h.2.2 x y z
/-- Right multiplication $y \mapsto \mathrm{op}(y, x)$ packaged as a self-equivalence of $Q$. -/
@[expose] noncomputable def IsQuandleOp.rightEquiv {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) (x : Q) : Q ≃ Q :=
  Equiv.ofBijective (fun y ↦ op y x) (h.bijective_right x)
/-- Evaluation of `IsQuandleOp.rightEquiv`. -/
@[simp, grind =] theorem IsQuandleOp.rightEquiv_apply {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) (x y : Q) : h.rightEquiv x y = op y x := rfl
/-- Right multiplication cancels `(h.rightEquiv x).symm`. -/
theorem IsQuandleOp.op_rightEquiv_symm {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) (x y : Q) : op ((h.rightEquiv x).symm y) x = y :=
  (h.rightEquiv x).apply_symm_apply y
/-- `(h.rightEquiv x).symm` cancels right multiplication. -/
theorem IsQuandleOp.rightEquiv_symm_op {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) (x y : Q) : (h.rightEquiv x).symm (op y x) = y :=
  (h.rightEquiv x).symm_apply_apply y

/-- Every left-distributive `Quandle Q` induces a right-distributive quandle operation
$(x, y) \mapsto y \triangleright x$. -/
theorem isQuandleOp_of_quandle (Q : Type*) [Quandle Q] :
    IsQuandleOp (fun x y : Q ↦ y ◃ x) :=
  ⟨fun _ ↦ Quandle.fix, fun x ↦ (Rack.act' x).bijective, fun _ _ _ ↦ Shelf.self_distrib⟩

/-- A binary operation $\mathrm{op} : Q \to Q \to Q$ satisfies `IsQuandleOp op` if and only if $Q$
admits a `Quandle` structure whose left action is $x \triangleright y = \mathrm{op}(y, x)$. -/
theorem isQuandleOp_iff_exists_quandle {Q : Type*} (op : Q → Q → Q) :
    IsQuandleOp op ↔ ∃ inst : Quandle Q, ∀ x y : Q, @Shelf.act Q inst.toShelf x y = op y x := by
  constructor
  · intro h
    refine ⟨{
      act := fun x y ↦ op y x
      self_distrib := fun {x y z} ↦ h.right_distrib z y x
      invAct := fun x y ↦ (h.rightEquiv x).symm y
      left_inv := fun x y ↦ (h.rightEquiv x).symm_apply_apply y
      right_inv := fun x y ↦ (h.rightEquiv x).apply_symm_apply y
      fix := fun {x} ↦ h.idem x
    }, fun _ _ ↦ rfl⟩
  · rintro ⟨inst, hact⟩
    have hq := @isQuandleOp_of_quandle Q inst
    have heq : (fun x y : Q ↦ @Shelf.act Q inst.toShelf y x) = op :=
      funext fun x ↦ funext (hact · x)
    exact heq ▸ hq

/-- Every right-action `Quandle.RightQuandle Q` induces a right-distributive quandle operation
$(x, y) \mapsto x \triangleright y$. -/
theorem isQuandleOp_of_rightQuandle (Q : Type*) [Quandle.RightQuandle Q] :
    IsQuandleOp (fun x y : Q ↦ Quandle.RightShelf.actRight x y) :=
  ⟨fun _ ↦ Quandle.RightQuandle.fix_right,
    fun x ↦ ⟨fun _ _ h ↦ (Quandle.RightRack.right_cancel x).mp h,
      fun y ↦ ⟨Quandle.RightRack.invActRight y x, Quandle.RightRack.right_inv_right x y⟩⟩,
    fun _ _ _ ↦ Quandle.RightShelf.self_distrib_right⟩

/-- Explicit `Quandle.RightQuandle Q` structure constructed from a proof `h : IsQuandleOp op`,
with right action `actRight x y = op x y`. -/
@[expose, instance_reducible]
noncomputable def rightQuandleOfIsQuandleOp {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : Quandle.RightQuandle Q where
  actRight x y := op x y
  self_distrib_right {x y z} := h.right_distrib x y z
  invActRight x y := (h.rightEquiv y).symm x
  left_inv_right y x := h.rightEquiv_symm_op y x
  right_inv_right y x := h.op_rightEquiv_symm y x
  fix_right {x} := h.idem x

/-- Evaluation of the right-shelf action of `rightQuandleOfIsQuandleOp h`. -/
@[simp] theorem rightQuandleOfIsQuandleOp_actRight {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) (x y : Q) :
    @Quandle.RightShelf.actRight Q (rightQuandleOfIsQuandleOp h).toRightShelf x y = op x y := rfl

/-- A binary operation $\mathrm{op} : Q \to Q \to Q$ satisfies `IsQuandleOp op` if and only if $Q$
admits a `Quandle.RightQuandle` structure whose right action is
$x \triangleright y = \mathrm{op}(x, y)$. -/
theorem isQuandleOp_iff_exists_rightQuandle {Q : Type*} (op : Q → Q → Q) :
    IsQuandleOp op ↔
      ∃ inst : Quandle.RightQuandle Q,
        ∀ x y : Q, @Quandle.RightShelf.actRight Q inst.toRightShelf x y = op x y := by
  refine ⟨fun h ↦ ⟨rightQuandleOfIsQuandleOp h, fun _ _ ↦ rfl⟩, ?_⟩
  rintro ⟨inst, hact⟩
  have hq := @isQuandleOp_of_rightQuandle Q inst
  have heq : (fun x y : Q ↦ @Quandle.RightShelf.actRight Q inst.toRightShelf x y) = op :=
    funext fun x ↦ funext (hact x)
  exact heq ▸ hq

/-- Explicit left-distributive `Quandle` structure on `Quandle.RightShelf.Left Q` induced by
`rightQuandleOfIsQuandleOp h`, with left action `ofVal x ◃ ofVal y = ofVal (op y x)`. -/
@[expose, instance_reducible]
noncomputable def leftQuandleOfIsQuandleOp {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : Quandle (Quandle.RightShelf.Left Q) :=
  @Quandle.RightShelf.Left.instQuandle Q (rightQuandleOfIsQuandleOp h)

/-- Evaluation of the shelf action of `leftQuandleOfIsQuandleOp h`. -/
@[simp] theorem leftQuandleOfIsQuandleOp_act {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) (x y : Quandle.RightShelf.Left Q) :
    @Shelf.act (Quandle.RightShelf.Left Q) (leftQuandleOfIsQuandleOp h).toShelf x y =
      Quandle.RightShelf.Left.ofVal (op y.val x.val) := rfl

private theorem isQuandleOp_of_equiv {Q₁ Q₂ : Type*} {op₁ : Q₁ → Q₁ → Q₁} {op₂ : Q₂ → Q₂ → Q₂}
    (e : Q₁ ≃ Q₂) (he : ∀ x y : Q₁, e (op₁ x y) = op₂ (e x) (e y)) (h₁ : IsQuandleOp op₁) :
    IsQuandleOp op₂ := by
  have hop₂ : ∀ u v : Q₂, op₂ u v = e (op₁ (e.symm u) (e.symm v)) := fun u v ↦ by
    simpa only [e.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm
  refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u v w ↦ ?_⟩
  · rw [hop₂, h₁.idem, e.apply_symm_apply]
  · have hcomp : (fun v ↦ op₂ v u) = e ∘ (fun y ↦ op₁ y (e.symm u)) ∘ e.symm :=
      funext fun v ↦ hop₂ v u
    rw [hcomp]
    exact e.bijective.comp ((h₁.bijective_right (e.symm u)).comp e.symm.bijective)
  · obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    obtain ⟨z, rfl⟩ := e.surjective w
    rw [← he, ← he, h₁.right_distrib, he, he, he]

/-- Transport of `IsQuandleOp` across a bijection intertwining two binary operations. -/
theorem isQuandleOp_congr_equiv {Q₁ Q₂ : Type*} {op₁ : Q₁ → Q₁ → Q₁} {op₂ : Q₂ → Q₂ → Q₂}
    (e : Q₁ ≃ Q₂) (he : ∀ x y : Q₁, e (op₁ x y) = op₂ (e x) (e y)) :
    IsQuandleOp op₁ ↔ IsQuandleOp op₂ :=
  ⟨isQuandleOp_of_equiv e he,
    isQuandleOp_of_equiv e.symm fun u v ↦
      e.injective <| by simpa only [e.apply_symm_apply] using (he (e.symm u) (e.symm v)).symm⟩

/-! ### Section 2: Set-Theoretic Yang--Baxter Solution -/

/-- The set-theoretic braiding map $r(x, y) = (\mathrm{op}(y, x), x)$ on $Q \times Q$ associated
with a binary operation $\mathrm{op} : Q \to Q \to Q$. -/
@[expose] def quandleBraiding {Q : Type*} (op : Q → Q → Q) (p : Q × Q) : Q × Q :=
  (op p.2 p.1, p.1)
/-- Definitional equality for `quandleBraiding`. -/
theorem quandleBraiding_def {Q : Type*} (op : Q → Q → Q) (p : Q × Q) :
    quandleBraiding op p = (op p.2 p.1, p.1) := rfl
/-- Evaluation of `quandleBraiding` on a pair $(x, y) \in Q \times Q$. -/
@[simp, grind =] theorem quandleBraiding_apply {Q : Type*} (op : Q → Q → Q) (x y : Q) :
    quandleBraiding op (x, y) = (op y x, x) := rfl
/-- `quandleBraiding op` coincides with `YangBaxter.crossingBraiding` of the transposed operation
$(x, y) \mapsto \mathrm{op}(y, x)$. -/
theorem quandleBraiding_eq_crossingBraiding {Q : Type*} (op : Q → Q → Q) :
    quandleBraiding op = YangBaxter.crossingBraiding (fun x y ↦ op y x) := rfl
/-- For any `Quandle Q`, `quandleBraiding` of $(x, y) \mapsto y \triangleright x$ coincides with
`Shelf.braiding Q`. -/
theorem quandleBraiding_eq_shelf_braiding (Q : Type*) [Quandle Q] :
    quandleBraiding (fun x y : Q ↦ y ◃ x) = Shelf.braiding Q := rfl

/-- Equivalence $Q \times Q \simeq Q \times Q$ induced by `quandleBraiding op` when
`IsQuandleOp op` holds. -/
@[expose] noncomputable def quandleBraidingEquiv {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : Q × Q ≃ Q × Q where
  toFun := quandleBraiding op
  invFun p := (p.2, (h.rightEquiv p.2).symm p.1)
  left_inv p := by exact Prod.ext rfl (h.rightEquiv_symm_op p.1 p.2)
  right_inv p := by exact Prod.ext (h.op_rightEquiv_symm p.2 p.1) rfl
/-- Coercion of `quandleBraidingEquiv h` to a function equals `quandleBraiding op`. -/
@[simp, grind =] theorem coe_quandleBraidingEquiv {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : ⇑(quandleBraidingEquiv h) = quandleBraiding op := rfl
/-- If `IsQuandleOp op` holds, then `quandleBraiding op` is a bijection of $Q \times Q$. -/
theorem bijective_quandleBraiding_of_isQuandleOp {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : Function.Bijective (quandleBraiding op) :=
  (quandleBraidingEquiv h).bijective
/-- If `IsQuandleOp op` holds, then `quandleBraiding op` is a set-theoretic solution of the
Yang--Baxter equation. -/
theorem isYBESolution_quandleBraiding_of_isQuandleOp {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : YangBaxter.IsYBESolution (quandleBraiding op) := by
  rw [quandleBraiding_eq_crossingBraiding, YangBaxter.isYBESolution_crossingBraiding_iff]
  exact fun x y z ↦ h.right_distrib z y x
/-- If `IsQuandleOp op` holds, then `quandleBraiding op` is a non-degenerate set-theoretic
solution of the Yang--Baxter equation. -/
theorem isNondegenerateYBESolution_quandleBraiding_of_isQuandleOp {Q : Type*} {op : Q → Q → Q}
    (h : IsQuandleOp op) : YangBaxter.IsNondegenerateYBESolution (quandleBraiding op) := by
  rw [quandleBraiding_eq_crossingBraiding,
    YangBaxter.isNondegenerateYBESolution_crossingBraiding_iff]
  exact ⟨fun x y z ↦ h.right_distrib z y x, h.bijective_right⟩
/-- Explicit set-theoretic braid identity
$(r \times \mathrm{id}) \circ (\mathrm{id} \times r) \circ (r \times \mathrm{id}) =
(\mathrm{id} \times r) \circ (r \times \mathrm{id}) \circ (\mathrm{id} \times r)$ on
$Q \times Q \times Q$ for $r = \mathrm{quandleBraiding}(\mathrm{op})$. -/
theorem quandleBraiding_braid_eq {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op) :
    YangBaxter.map12 (quandleBraiding op) ∘ YangBaxter.map23 (quandleBraiding op) ∘
        YangBaxter.map12 (quandleBraiding op) =
      YangBaxter.map23 (quandleBraiding op) ∘ YangBaxter.map12 (quandleBraiding op) ∘
        YangBaxter.map23 (quandleBraiding op) :=
  isYBESolution_quandleBraiding_of_isQuandleOp h
/-- Diagonal fixed-point property $r(x, x) = (x, x)$ of `quandleBraiding op` for a quandle
operation. -/
theorem quandleBraiding_diag {Q : Type*} {op : Q → Q → Q} (h : IsQuandleOp op) (x : Q) :
    quandleBraiding op (x, x) = (x, x) := by simp [h.idem x]

/-! ### Section 3: Conjugation, Core, and Takasaki Group Quandles -/

/-- Right-conjugation binary operation $x * y = y^{-1} x y$ on a group $G$. -/
@[expose] def conjOp {G : Type*} [Group G] (x y : G) : G := y⁻¹ * x * y
/-- Function-level definitional equality for `conjOp`. -/
theorem conjOp_def {G : Type*} [Group G] : conjOp (G := G) = fun x y ↦ y⁻¹ * x * y := rfl
/-- Evaluation of `conjOp` on $x, y \in G$. -/
@[simp, grind =] theorem conjOp_apply {G : Type*} [Group G] (x y : G) :
    conjOp x y = y⁻¹ * x * y := rfl
/-- Compatibility between `conjOp` and `Quandle.ConjN (-1) G`. -/
theorem conjN_neg_one_act_val {G : Type*} [Group G] (x y : G) :
    ((Quandle.ConjN.ofVal y : Quandle.ConjN (-1) G) ◃
      (Quandle.ConjN.ofVal x : Quandle.ConjN (-1) G)).val = conjOp x y := by simp
/-- Compatibility between `conjOp` and `Quandle.RightQuandle.Conj G`. -/
theorem rightQuandle_conj_actRight_val {G : Type*} [Group G] (x y : G) :
    (Quandle.RightShelf.actRight (Quandle.RightQuandle.Conj.ofVal x)
      (Quandle.RightQuandle.Conj.ofVal y)).val = conjOp x y := rfl
/-- For every group $G$, the conjugation operation $x * y = y^{-1} x y$ forms a quandle. -/
theorem isQuandleOp_conjOp (G : Type*) [Group G] : IsQuandleOp (conjOp (G := G)) :=
  (isQuandleOp_congr_equiv (Quandle.ConjN.equiv (-1) G) fun x y ↦ by simp).mp
    (isQuandleOp_of_quandle (Quandle.ConjN (-1) G))

/-- Core binary operation $x * y = y x^{-1} y$ on a group $G$. -/
@[expose] def coreOp {G : Type*} [Group G] (x y : G) : G := y * x⁻¹ * y
/-- Function-level definitional equality for `coreOp`. -/
theorem coreOp_def {G : Type*} [Group G] : coreOp (G := G) = fun x y ↦ y * x⁻¹ * y := rfl
/-- Evaluation of `coreOp` on $x, y \in G$. -/
@[simp, grind =] theorem coreOp_apply {G : Type*} [Group G] (x y : G) :
    coreOp x y = y * x⁻¹ * y := rfl
/-- Compatibility between `coreOp` and `Quandle.Core G`. -/
theorem core_act_val {G : Type*} [Group G] (x y : G) :
    (Quandle.Core.ofVal y ◃ Quandle.Core.ofVal x).val = coreOp x y := rfl
/-- Compatibility between `coreOp` and `Quandle.RightQuandle.Core G`. -/
theorem rightQuandle_core_actRight_val {G : Type*} [Group G] (x y : G) :
    (Quandle.RightShelf.actRight (Quandle.RightQuandle.Core.ofVal x)
      (Quandle.RightQuandle.Core.ofVal y)).val = coreOp x y := rfl

/-- For every group $G$, the core operation $x * y = y x^{-1} y$ forms a quandle. -/
theorem isQuandleOp_coreOp (G : Type*) [Group G] : IsQuandleOp (coreOp (G := G)) :=
  (isQuandleOp_congr_equiv (Quandle.Core.equiv G) fun _ _ ↦ rfl).mp
    (isQuandleOp_of_quandle (Quandle.Core G))

/-- Over an abelian group $G$, the core (Takasaki) operation satisfies $x * y = y^2 x^{-1}$. -/
theorem coreOp_eq_sq_mul_inv {G : Type*} [CommGroup G] (x y : G) :
    coreOp x y = y ^ 2 * x⁻¹ := by simp only [coreOp_apply, sq, mul_right_comm]

/-- Additive Takasaki binary operation $x * y = y - x + y$ on an additive group $A$. -/
@[expose] def takasakiOp {A : Type*} [AddGroup A] (x y : A) : A := y - x + y
/-- Function-level definitional equality for `takasakiOp`. -/
theorem takasakiOp_def {A : Type*} [AddGroup A] :
    takasakiOp (A := A) = fun x y ↦ y - x + y := rfl
/-- Evaluation of `takasakiOp` on $x, y \in A$. -/
@[simp, grind =] theorem takasakiOp_apply {A : Type*} [AddGroup A] (x y : A) :
    takasakiOp x y = y - x + y := rfl
/-- Compatibility between `takasakiOp` and `Quandle.RightQuandle.AddCore A`. -/
theorem rightQuandle_addCore_actRight_val {A : Type*} [AddGroup A] (x y : A) :
    (Quandle.RightShelf.actRight (Quandle.RightQuandle.AddCore.ofVal x)
      (Quandle.RightQuandle.AddCore.ofVal y)).val = takasakiOp x y := rfl
/-- Compatibility between `takasakiOp` and `Quandle.AddCore A`. -/
theorem addCore_act_val {A : Type*} [AddGroup A] (x y : A) :
    (Quandle.AddCore.ofVal y ◃ Quandle.AddCore.ofVal x).val = takasakiOp x y := rfl
/-- For every additive group $A$, the Takasaki operation $x * y = y - x + y$ forms a quandle. -/
theorem isQuandleOp_takasakiOp (A : Type*) [AddGroup A] : IsQuandleOp (takasakiOp (A := A)) :=
  (isQuandleOp_congr_equiv (Quandle.AddCore.equiv A) fun _ _ ↦ rfl).mp
    (isQuandleOp_of_quandle (Quandle.AddCore A))
/-- Over an abelian additive group $A$, the Takasaki operation satisfies $x * y = 2 \cdot y - x$. -/
theorem takasakiOp_eq_two_nsmul_sub {A : Type*} [AddCommGroup A] (x y : A) :
    takasakiOp x y = 2 • y - x := by simp only [takasakiOp_apply, two_nsmul, sub_add_eq_add_sub]

/-! ### Section 4: Free-Group Generators, Embeddings, Verbal Operations, and `generalWord` -/

/-- First free generator $x = x_0$ of $\mathrm{FreeGroup}(\mathrm{Fin}(n + 2))$. -/
@[expose] def genX (n : ℕ) : FreeGroup (Fin (n + 2)) := FreeGroup.of 0
/-- Definitional equality for `genX`. -/
theorem genX_def (n : ℕ) : genX n = FreeGroup.of 0 := rfl
/-- Second free generator $y = x_1$ of $\mathrm{FreeGroup}(\mathrm{Fin}(n + 2))$. -/
@[expose] def genY (n : ℕ) : FreeGroup (Fin (n + 2)) := FreeGroup.of 1
/-- Definitional equality for `genY`. -/
theorem genY_def (n : ℕ) : genY n = FreeGroup.of 1 := rfl
/-- Parameter generator $z = x_2$ of $F(x, y, z) = \mathrm{FreeGroup}(\mathrm{Fin}\,3)$. -/
@[expose] def genZ : FreeGroup (Fin 3) := FreeGroup.of 2
/-- Definitional equality for `genZ`. -/
theorem genZ_def : genZ = FreeGroup.of 2 := rfl

/-- Canonical embedding $F(y, z_1, \dots, z_n) \hookrightarrow F(x, y, z_1, \dots, z_n)$ shifting
indices by `Fin.succ`. -/
@[expose] def yzEmbed (n : ℕ) : FreeGroup (Fin (n + 1)) →* FreeGroup (Fin (n + 2)) :=
  FreeGroup.map Fin.succ
/-- Definitional equality for `yzEmbed`. -/
theorem yzEmbed_def (n : ℕ) : yzEmbed n = FreeGroup.map Fin.succ := rfl
/-- Canonical embedding $F(z_1, \dots, z_n) \hookrightarrow F(x, y, z_1, \dots, z_n)$ shifting
indices twice via `i ↦ i.succ.succ`. -/
@[expose] def paramEmbed (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin (n + 2)) :=
  FreeGroup.map (fun i ↦ i.succ.succ)
/-- Definitional equality for `paramEmbed`. -/
theorem paramEmbed_def (n : ℕ) : paramEmbed n = FreeGroup.map (fun i ↦ i.succ.succ) := rfl
/-- Canonical embedding $F(z_1, \dots, z_n) \hookrightarrow F(y, z_1, \dots, z_n)$ shifting
parameter indices past $y$ via `Fin.succ`. -/
@[expose] def paramToYZ (n : ℕ) : FreeGroup (Fin n) →* FreeGroup (Fin (n + 1)) :=
  FreeGroup.map Fin.succ
/-- Definitional equality for `paramToYZ`. -/
theorem paramToYZ_def (n : ℕ) : paramToYZ n = FreeGroup.map Fin.succ := rfl

/-- `yzEmbed n` composed with `paramToYZ n` equals `paramEmbed n`. -/
@[simp, grind =] theorem yzEmbed_comp_paramToYZ (n : ℕ) :
    (yzEmbed n).comp (paramToYZ n) = paramEmbed n := by ext i; rfl
/-- Applying `yzEmbed n` to `paramToYZ n u` yields `paramEmbed n u`. -/
@[simp, grind =] theorem yzEmbed_paramToYZ (n : ℕ) (u : FreeGroup (Fin n)) :
    yzEmbed n (paramToYZ n u) = paramEmbed n u :=
  DFunLike.congr_fun (yzEmbed_comp_paramToYZ n) u
/-- `yzEmbed n` maps the first generator `0` of $F(y, z_1, \dots, z_n)$ to `genY n`. -/
@[simp, grind =] theorem yzEmbed_of_zero (n : ℕ) : yzEmbed n (FreeGroup.of 0) = genY n := rfl
/-- At $n = 1$, `yzEmbed 1` maps the second generator `1` of $F(y, z)$ to `genZ`. -/
@[simp, grind =] theorem yzEmbed_one_of_one : yzEmbed 1 (FreeGroup.of 1) = genZ := rfl
/-- At $n = 1$, `paramEmbed 1` maps the unique parameter generator `0` to `genZ`. -/
@[simp, grind =] theorem paramEmbed_one_of_zero : paramEmbed 1 (FreeGroup.of 0) = genZ := rfl
/-- At $n = 1$, `paramToYZ 1` maps the unique parameter generator `0` to `FreeGroup.of 1`. -/
@[simp, grind =] theorem paramToYZ_one_of_zero :
    paramToYZ 1 (FreeGroup.of 0) = FreeGroup.of 1 := rfl
/-- `yzEmbed n` is injective for every $n \in \mathbb{N}$. -/
theorem yzEmbed_injective (n : ℕ) : Function.Injective (yzEmbed n) :=
  FreeGroup.map_injective (Fin.succ_injective _)
/-- `paramEmbed n` is injective for every $n \in \mathbb{N}$. -/
theorem paramEmbed_injective (n : ℕ) : Function.Injective (paramEmbed n) :=
  FreeGroup.map_injective ((Fin.succ_injective _).comp (Fin.succ_injective _))
/-- `paramToYZ n` is injective for every $n \in \mathbb{N}$. -/
theorem paramToYZ_injective (n : ℕ) : Function.Injective (paramToYZ n) :=
  FreeGroup.map_injective (Fin.succ_injective _)

/-- Verbal binary operation $*_{W, c_1, \dots, c_n}$ on a group $G$ defined by a word
$W \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 2))$ and parameter tuple $c : \mathrm{Fin}\,n \to G$,
evaluating $W(a, b, c_1, \dots, c_n)$. -/
@[expose] def verbalOpN {n : ℕ} (W : FreeGroup (Fin (n + 2))) {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) : G :=
  FreeGroup.lift (Fin.cons a (Fin.cons b c)) W
/-- Definitional equality for `verbalOpN`. -/
theorem verbalOpN_def {n : ℕ} (W : FreeGroup (Fin (n + 2))) {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) :
    verbalOpN W c a b = FreeGroup.lift (Fin.cons a (Fin.cons b c)) W := rfl
/-- Parameter-free verbal binary operation $a *_w b = w(a, b)$ on a group $G$ defined by a word
$w \in \mathrm{FreeGroup}(\mathrm{Fin}\,2)$. -/
@[expose] def verbalOp₀ (w : FreeGroup (Fin 2)) {G : Type*} [Group G] (a b : G) : G :=
  FreeGroup.lift ![a, b] w
/-- Definitional equality for `verbalOp₀`. -/
theorem verbalOp₀_def (w : FreeGroup (Fin 2)) {G : Type*} [Group G] (a b : G) :
    verbalOp₀ w a b = FreeGroup.lift ![a, b] w := rfl
/-- One-parameter verbal binary operation $a *_{W, c} b = W(a, b, c)$ on a group $G$ defined by a
word $W \in \mathrm{FreeGroup}(\mathrm{Fin}\,3)$ and parameter $c \in G$. -/
@[expose] def verbalOp₁ (W : FreeGroup (Fin 3)) {G : Type*} [Group G] (c a b : G) : G :=
  FreeGroup.lift ![a, b, c] W
/-- Definitional equality for `verbalOp₁`. -/
theorem verbalOp₁_def (W : FreeGroup (Fin 3)) {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ W c a b = FreeGroup.lift ![a, b, c] W := rfl

/-- At $n = 0$ with `finZeroElim`, `verbalOpN` coincides with `verbalOp₀`. -/
@[simp, grind =] theorem verbalOpN_zero_eq_verbalOp₀ (w : FreeGroup (Fin 2)) {G : Type*} [Group G] :
    verbalOpN w (finZeroElim : Fin 0 → G) = verbalOp₀ w := by
  ext a b
  rw [verbalOpN_def, verbalOp₀_def, Matrix.empty_eq (finZeroElim : Fin 0 → G)]
  rfl
/-- At $n = 0$ for any parameter map $c : \mathrm{Fin}\,0 \to G$, `verbalOpN w c` coincides with
`verbalOp₀ w`. -/
theorem verbalOpN_zero_eq (w : FreeGroup (Fin 2)) {G : Type*} [Group G] (c : Fin 0 → G) :
    verbalOpN w c = verbalOp₀ w := by
  rw [Subsingleton.elim c finZeroElim, verbalOpN_zero_eq_verbalOp₀]
/-- At $n = 1$ with singleton tuple `![c]`, `verbalOpN` coincides with `verbalOp₁`. -/
@[simp, grind =] theorem verbalOpN_one_eq_verbalOp₁ (W : FreeGroup (Fin 3)) {G : Type*} [Group G]
    (c : G) : verbalOpN W ![c] = verbalOp₁ W c := rfl
/-- At $n = 1$ for any parameter map $c : \mathrm{Fin}\,1 \to G$, `verbalOpN W c` coincides with
`verbalOp₁ W (c 0)`. -/
theorem verbalOpN_fin_one (W : FreeGroup (Fin 3)) {G : Type*} [Group G] (c : Fin 1 → G) :
    verbalOpN W c = verbalOp₁ W (c 0) := by
  have hc : c = ![c 0] := funext fun i ↦ by fin_cases i; rfl
  conv_lhs => rw [hc]
  exact verbalOpN_one_eq_verbalOp₁ W (c 0)

/-- Evaluation of `verbalOpN` at the trivial word $1$. -/
@[simp, grind =] theorem verbalOpN_one {n : ℕ} {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (1 : FreeGroup (Fin (n + 2))) c a b = 1 := map_one _
/-- Multiplicativity of `verbalOpN` in the word $W$. -/
@[simp, grind =] theorem verbalOpN_mul {n : ℕ} (W₁ W₂ : FreeGroup (Fin (n + 2)))
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (W₁ * W₂) c a b = verbalOpN W₁ c a b * verbalOpN W₂ c a b := map_mul _ W₁ W₂
/-- Compatibility of `verbalOpN` with word inversion. -/
@[simp, grind =] theorem verbalOpN_inv {n : ℕ} (W : FreeGroup (Fin (n + 2))) {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) : verbalOpN W⁻¹ c a b = (verbalOpN W c a b)⁻¹ := map_inv _ W
/-- Compatibility of `verbalOpN` with natural powers of $W$. -/
@[simp, grind =] theorem verbalOpN_pow {n : ℕ} (W : FreeGroup (Fin (n + 2))) (m : ℕ)
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (W ^ m) c a b = (verbalOpN W c a b) ^ m := map_pow _ W m
/-- Compatibility of `verbalOpN` with integer powers of $W$. -/
@[simp, grind =] theorem verbalOpN_zpow {n : ℕ} (W : FreeGroup (Fin (n + 2))) (m : ℤ)
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (W ^ m) c a b = (verbalOpN W c a b) ^ m := map_zpow _ W m
/-- Evaluation of `verbalOpN` on `genX n`. -/
@[simp, grind =] theorem verbalOpN_genX {n : ℕ} {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (genX n) c a b = a := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOpN` on `genY n`. -/
@[simp, grind =] theorem verbalOpN_genY {n : ℕ} {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (genY n) c a b = b := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOpN` on `FreeGroup.of 0`. -/
@[simp, grind =] theorem verbalOpN_of_zero {n : ℕ} {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) : verbalOpN (FreeGroup.of 0) c a b = a := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOpN` on `FreeGroup.of 1`. -/
@[simp, grind =] theorem verbalOpN_of_one {n : ℕ} {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) : verbalOpN (FreeGroup.of 1) c a b = b := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOpN` on a word in the $(y, z_1, \dots, z_n)$-subgroup via `yzEmbed n`. -/
@[simp, grind =] theorem verbalOpN_yzEmbed {n : ℕ} (w : FreeGroup (Fin (n + 1)))
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (yzEmbed n w) c a b = FreeGroup.lift (Fin.cons b c) w := by
  have hhom : (FreeGroup.lift (Fin.cons a (Fin.cons b c))).comp (yzEmbed n) =
      FreeGroup.lift (Fin.cons b c) := by ext i; simp [yzEmbed_def]
  exact DFunLike.congr_fun hhom w
/-- Evaluation of `verbalOpN` on a pure parameter word via `paramEmbed n`. -/
@[simp, grind =] theorem verbalOpN_paramEmbed {n : ℕ} (u : FreeGroup (Fin n))
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (paramEmbed n u) c a b = FreeGroup.lift c u := by
  have hhom : (FreeGroup.lift (Fin.cons a (Fin.cons b c))).comp (paramEmbed n) =
      FreeGroup.lift c := by ext i; simp [paramEmbed_def]
  exact DFunLike.congr_fun hhom u
/-- Evaluating `verbalOpN` on the free generators recovers $W$. -/
@[simp, grind =] theorem verbalOpN_self {n : ℕ} (W : FreeGroup (Fin (n + 2))) :
    verbalOpN W (fun i ↦ FreeGroup.of i.succ.succ) (genX n) (genY n) = W := by
  have hcons : Fin.cons (genX n) (Fin.cons (genY n) (fun i : Fin n ↦ FreeGroup.of i.succ.succ)) =
      FreeGroup.of := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  rw [verbalOpN_def, hcons, FreeGroup.lift_of_apply]

/-- Evaluation of `verbalOp₀` at $1$. -/
@[simp, grind =] theorem verbalOp₀_one {G : Type*} [Group G] (a b : G) : verbalOp₀ 1 a b = 1 :=
  map_one _
/-- Multiplicativity of `verbalOp₀` in the word $w$. -/
@[simp, grind =] theorem verbalOp₀_mul (w₁ w₂ : FreeGroup (Fin 2)) {G : Type*} [Group G] (a b : G) :
    verbalOp₀ (w₁ * w₂) a b = verbalOp₀ w₁ a b * verbalOp₀ w₂ a b := map_mul _ w₁ w₂
/-- Compatibility of `verbalOp₀` with word inversion. -/
@[simp, grind =] theorem verbalOp₀_inv (w : FreeGroup (Fin 2)) {G : Type*} [Group G] (a b : G) :
    verbalOp₀ w⁻¹ a b = (verbalOp₀ w a b)⁻¹ := map_inv _ w
/-- Compatibility of `verbalOp₀` with natural powers of $w$. -/
@[simp, grind =] theorem verbalOp₀_pow (w : FreeGroup (Fin 2)) (m : ℕ) {G : Type*} [Group G]
    (a b : G) : verbalOp₀ (w ^ m) a b = (verbalOp₀ w a b) ^ m := map_pow _ w m
/-- Compatibility of `verbalOp₀` with integer powers of $w$. -/
@[simp, grind =] theorem verbalOp₀_zpow (w : FreeGroup (Fin 2)) (m : ℤ) {G : Type*} [Group G]
    (a b : G) : verbalOp₀ (w ^ m) a b = (verbalOp₀ w a b) ^ m := map_zpow _ w m
/-- Evaluation of `verbalOp₀` on `genX 0`. -/
@[simp, grind =] theorem verbalOp₀_genX {G : Type*} [Group G] (a b : G) :
    verbalOp₀ (genX 0) a b = a := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₀` on `genY 0`. -/
@[simp, grind =] theorem verbalOp₀_genY {G : Type*} [Group G] (a b : G) :
    verbalOp₀ (genY 0) a b = b := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₀` on `FreeGroup.of 0`. -/
@[simp, grind =] theorem verbalOp₀_of_zero {G : Type*} [Group G] (a b : G) :
    verbalOp₀ (FreeGroup.of 0) a b = a := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₀` on `FreeGroup.of 1`. -/
@[simp, grind =] theorem verbalOp₀_of_one {G : Type*} [Group G] (a b : G) :
    verbalOp₀ (FreeGroup.of 1) a b = b := FreeGroup.lift_apply_of
/-- Evaluating `verbalOp₀` on `(genX 0, genY 0)` recovers $w$. -/
@[simp, grind =] theorem verbalOp₀_self (w : FreeGroup (Fin 2)) :
    verbalOp₀ w (genX 0) (genY 0) = w := by
  rw [← verbalOpN_zero_eq_verbalOp₀]
  have hf : (finZeroElim : Fin 0 → FreeGroup (Fin 2)) = fun i ↦ FreeGroup.of i.succ.succ :=
    Subsingleton.elim _ _
  rw [hf, verbalOpN_self]

/-- Evaluation of `verbalOp₁` at $1$. -/
@[simp, grind =] theorem verbalOp₁_one {G : Type*} [Group G] (c a b : G) : verbalOp₁ 1 c a b = 1 :=
  map_one _
/-- Multiplicativity of `verbalOp₁` in the word $W$. -/
@[simp, grind =] theorem verbalOp₁_mul (W₁ W₂ : FreeGroup (Fin 3)) {G : Type*} [Group G]
    (c a b : G) : verbalOp₁ (W₁ * W₂) c a b = verbalOp₁ W₁ c a b * verbalOp₁ W₂ c a b :=
  map_mul _ W₁ W₂
/-- Compatibility of `verbalOp₁` with word inversion. -/
@[simp, grind =] theorem verbalOp₁_inv (W : FreeGroup (Fin 3)) {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ W⁻¹ c a b = (verbalOp₁ W c a b)⁻¹ := map_inv _ W
/-- Compatibility of `verbalOp₁` with natural powers of $W$. -/
@[simp, grind =] theorem verbalOp₁_pow (W : FreeGroup (Fin 3)) (m : ℕ) {G : Type*} [Group G]
    (c a b : G) : verbalOp₁ (W ^ m) c a b = (verbalOp₁ W c a b) ^ m := map_pow _ W m
/-- Compatibility of `verbalOp₁` with integer powers of $W$. -/
@[simp, grind =] theorem verbalOp₁_zpow (W : FreeGroup (Fin 3)) (m : ℤ) {G : Type*} [Group G]
    (c a b : G) : verbalOp₁ (W ^ m) c a b = (verbalOp₁ W c a b) ^ m := map_zpow _ W m
/-- Evaluation of `verbalOp₁` on `genX 1`. -/
@[simp, grind =] theorem verbalOp₁_genX {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ (genX 1) c a b = a := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₁` on `genY 1`. -/
@[simp, grind =] theorem verbalOp₁_genY {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ (genY 1) c a b = b := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₁` on `genZ`. -/
@[simp, grind =] theorem verbalOp₁_genZ {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ genZ c a b = c := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₁` on `FreeGroup.of 0`. -/
@[simp, grind =] theorem verbalOp₁_of_zero {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ (FreeGroup.of 0) c a b = a := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₁` on `FreeGroup.of 1`. -/
@[simp, grind =] theorem verbalOp₁_of_one {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ (FreeGroup.of 1) c a b = b := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₁` on `FreeGroup.of 2`. -/
@[simp, grind =] theorem verbalOp₁_of_two {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ (FreeGroup.of 2) c a b = c := FreeGroup.lift_apply_of
/-- Evaluation of `verbalOp₁` on an embedded $(y, z)$-word `yzEmbed 1 w` reduces to
`verbalOp₀ w b c`. -/
@[simp, grind =] theorem verbalOp₁_yzEmbed (w : FreeGroup (Fin 2)) {G : Type*} [Group G]
    (c a b : G) : verbalOp₁ (yzEmbed 1 w) c a b = verbalOp₀ w b c := by
  rw [← verbalOpN_one_eq_verbalOp₁, verbalOpN_yzEmbed]; rfl
/-- Evaluation of `verbalOp₁` on an embedded parameter word `paramEmbed 1 u`. -/
@[simp, grind =] theorem verbalOp₁_paramEmbed (u : FreeGroup (Fin 1)) {G : Type*} [Group G]
    (c a b : G) : verbalOp₁ (paramEmbed 1 u) c a b = FreeGroup.lift ![c] u := by
  rw [← verbalOpN_one_eq_verbalOp₁, verbalOpN_paramEmbed]
/-- Evaluating `verbalOp₁` on `(genZ, genX 1, genY 1)` recovers $W$. -/
@[simp, grind =] theorem verbalOp₁_self (W : FreeGroup (Fin 3)) :
    verbalOp₁ W genZ (genX 1) (genY 1) = W := by
  rw [← verbalOpN_one_eq_verbalOp₁]
  have hf : (![genZ] : Fin 1 → FreeGroup (Fin 3)) = fun i ↦ FreeGroup.of i.succ.succ :=
    funext fun i ↦ by fin_cases i; rfl
  rw [hf, verbalOpN_self]

/-- Group homomorphisms commute with `verbalOpN`. -/
theorem map_verbalOpN {n : ℕ} (W : FreeGroup (Fin (n + 2))) {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (f : G₁ →* G₂) (c : Fin n → G₁) (a b : G₁) :
    f (verbalOpN W c a b) = verbalOpN W (f ∘ c) (f a) (f b) := by
  have hhom : f.comp (FreeGroup.lift (Fin.cons a (Fin.cons b c))) =
      FreeGroup.lift (Fin.cons (f a) (Fin.cons (f b) (f ∘ c))) := by
    ext i; refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ ?_) j) i <;> simp
  exact DFunLike.congr_fun hhom W
/-- Group isomorphisms commute with `verbalOpN`. -/
theorem mulEquiv_verbalOpN {n : ℕ} (W : FreeGroup (Fin (n + 2))) {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (c : Fin n → G₁) (a b : G₁) :
    e (verbalOpN W c a b) = verbalOpN W (e ∘ c) (e a) (e b) :=
  map_verbalOpN W e.toMonoidHom c a b
/-- Invariance of `IsQuandleOp (verbalOpN W c)` along a group isomorphism $e : G_1 \simeq_* G_2$. -/
theorem isQuandleOp_verbalOpN_congr_mulEquiv {n : ℕ} (W : FreeGroup (Fin (n + 2)))
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (c : Fin n → G₁) :
    IsQuandleOp (verbalOpN W c) ↔ IsQuandleOp (verbalOpN W (e ∘ c)) :=
  isQuandleOp_congr_equiv e.toEquiv (mulEquiv_verbalOpN W e c)
/-- Group homomorphisms commute with `verbalOp₀`. -/
theorem map_verbalOp₀ (w : FreeGroup (Fin 2)) {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (a b : G₁) : f (verbalOp₀ w a b) = verbalOp₀ w (f a) (f b) := by
  simpa only [verbalOpN_zero_eq] using map_verbalOpN w f finZeroElim a b
/-- Invariance of `IsQuandleOp (verbalOp₀ w)` along a group isomorphism $e : G_1 \simeq_* G_2$. -/
theorem isQuandleOp_verbalOp₀_congr_mulEquiv (w : FreeGroup (Fin 2))
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    IsQuandleOp (verbalOp₀ w (G := G₁)) ↔ IsQuandleOp (verbalOp₀ w (G := G₂)) :=
  isQuandleOp_congr_equiv e.toEquiv (map_verbalOp₀ w e.toMonoidHom)
/-- Group homomorphisms commute with `verbalOp₁`. -/
theorem map_verbalOp₁ (W : FreeGroup (Fin 3)) {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (c a b : G₁) : f (verbalOp₁ W c a b) = verbalOp₁ W (f c) (f a) (f b) := by
  have hfc : f ∘ ![c] = ![f c] := funext fun i ↦ by fin_cases i; rfl
  simpa only [← verbalOpN_one_eq_verbalOp₁, hfc] using map_verbalOpN W f ![c] a b
/-- Invariance of `IsQuandleOp (verbalOp₁ W c)` along a group isomorphism $e : G_1 \simeq_* G_2$. -/
theorem isQuandleOp_verbalOp₁_congr_mulEquiv (W : FreeGroup (Fin 3))
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (c : G₁) :
    IsQuandleOp (verbalOp₁ W c) ↔ IsQuandleOp (verbalOp₁ W (e c)) :=
  isQuandleOp_congr_equiv e.toEquiv (map_verbalOp₁ W e.toMonoidHom c)

/-- Normal-form word $W_{\varepsilon, w} = y w^{-1} y^{-\varepsilon} x^\varepsilon w$ in
$\mathrm{FreeGroup}(\mathrm{Fin}(n + 2))$ determined by $\varepsilon \in \mathbb{Z}$ and
$w \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 1))$. -/
@[expose] def generalWord {n : ℕ} (ε : ℤ) (w : FreeGroup (Fin (n + 1))) :
    FreeGroup (Fin (n + 2)) :=
  genY n * (yzEmbed n w)⁻¹ * (genY n) ^ (-ε) * (genX n) ^ ε * yzEmbed n w
/-- Definitional equality for `generalWord`. -/
theorem generalWord_def {n : ℕ} (ε : ℤ) (w : FreeGroup (Fin (n + 1))) :
    generalWord ε w =
      genY n * (yzEmbed n w)⁻¹ * (genY n) ^ (-ε) * (genX n) ^ ε * yzEmbed n w := rfl
/-- Evaluation of `verbalOpN` on `generalWord ε w`. -/
@[simp, grind =] theorem verbalOpN_generalWord {n : ℕ} (ε : ℤ) (w : FreeGroup (Fin (n + 1)))
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (generalWord ε w) c a b =
      b * (FreeGroup.lift (Fin.cons b c) w)⁻¹ * b ^ (-ε) * a ^ ε *
        FreeGroup.lift (Fin.cons b c) w := by simp [generalWord_def, mul_assoc]
/-- Evaluation of `verbalOp₁` on `generalWord ε w`. -/
@[simp, grind =] theorem verbalOp₁_generalWord (ε : ℤ) (w : FreeGroup (Fin 2))
    {G : Type*} [Group G] (c a b : G) :
    verbalOp₁ (generalWord ε w) c a b =
      b * (verbalOp₀ w b c)⁻¹ * b ^ (-ε) * a ^ ε * verbalOp₀ w b c := by
  simp [generalWord_def, mul_assoc]
/-- For any $\varepsilon \in \mathbb{Z}$ and $w$, `verbalOpN (generalWord ε w) c` is idempotent. -/
theorem verbalOpN_generalWord_idem {n : ℕ} (ε : ℤ) (w : FreeGroup (Fin (n + 1)))
    {G : Type*} [Group G] (c : Fin n → G) (a : G) :
    verbalOpN (generalWord ε w) c a a = a := by simp only [verbalOpN_generalWord]; group

/-! ### Section 5: Canonical Verbal Quandle Word Constructors and Unconditional Sufficiency -/

/-- The core word $y x^{-1} y \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 2))$. -/
@[expose] def coreWord (n : ℕ) : FreeGroup (Fin (n + 2)) := genY n * (genX n)⁻¹ * genY n
/-- Definitional equality for `coreWord`. -/
theorem coreWord_def (n : ℕ) : coreWord n = genY n * (genX n)⁻¹ * genY n := rfl
/-- Evaluation of `verbalOpN (coreWord n)`. -/
@[simp, grind =] theorem verbalOpN_coreWord {n : ℕ} {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) : verbalOpN (coreWord n) c a b = b * a⁻¹ * b := by
  simp [coreWord_def]

/-- The $s$-power conjugation word $y^{-s} x y^s \in \mathrm{FreeGroup}(\mathrm{Fin}(n + 2))$. -/
@[expose] def conjPowerWord (n : ℕ) (s : ℤ) : FreeGroup (Fin (n + 2)) :=
  (genY n) ^ (-s) * genX n * (genY n) ^ s
/-- Definitional equality for `conjPowerWord`. -/
theorem conjPowerWord_def (n : ℕ) (s : ℤ) :
    conjPowerWord n s = (genY n) ^ (-s) * genX n * (genY n) ^ s := rfl
/-- Evaluation of `verbalOpN (conjPowerWord n s)`. -/
@[simp, grind =] theorem verbalOpN_conjPowerWord {n : ℕ} (s : ℤ) {G : Type*} [Group G]
    (c : Fin n → G) (a b : G) : verbalOpN (conjPowerWord n s) c a b = b ^ (-s) * a * b ^ s := by
  simp [conjPowerWord_def]

/-- Left-parameterized verbal quandle word $y u^{-1} y^{-1} x u$ for
$u \in \mathrm{FreeGroup}(\mathrm{Fin}\,n)$. -/
@[expose] def leftParamWord {n : ℕ} (u : FreeGroup (Fin n)) : FreeGroup (Fin (n + 2)) :=
  genY n * (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u
/-- Definitional equality for `leftParamWord`. -/
theorem leftParamWord_def {n : ℕ} (u : FreeGroup (Fin n)) :
    leftParamWord u = genY n * (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u := rfl
/-- Evaluation of `verbalOpN (leftParamWord u)`. -/
@[simp, grind =] theorem verbalOpN_leftParamWord {n : ℕ} (u : FreeGroup (Fin n))
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (leftParamWord u) c a b =
      b * (FreeGroup.lift c u)⁻¹ * b⁻¹ * a * FreeGroup.lift c u := by
  simp [leftParamWord_def, mul_assoc]

/-- Right-parameterized verbal quandle word $u^{-1} x y^{-1} u y$ for
$u \in \mathrm{FreeGroup}(\mathrm{Fin}\,n)$. -/
@[expose] def rightParamWord {n : ℕ} (u : FreeGroup (Fin n)) : FreeGroup (Fin (n + 2)) :=
  (paramEmbed n u)⁻¹ * genX n * (genY n)⁻¹ * paramEmbed n u * genY n
/-- Definitional equality for `rightParamWord`. -/
theorem rightParamWord_def {n : ℕ} (u : FreeGroup (Fin n)) :
    rightParamWord u = (paramEmbed n u)⁻¹ * genX n * (genY n)⁻¹ * paramEmbed n u * genY n := rfl
/-- Evaluation of `verbalOpN (rightParamWord u)`. -/
@[simp, grind =] theorem verbalOpN_rightParamWord {n : ℕ} (u : FreeGroup (Fin n))
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (rightParamWord u) c a b =
      (FreeGroup.lift c u)⁻¹ * a * b⁻¹ * FreeGroup.lift c u * b := by
  simp [rightParamWord_def, mul_assoc]

/-- Shifted $k$-power conjugation word $(y u^{-1})^k x (y^{-1} u)^k$ for
$u \in \mathrm{FreeGroup}(\mathrm{Fin}\,n)$ and $k \in \mathbb{Z}$. -/
@[expose] def shiftedConjWord {n : ℕ} (u : FreeGroup (Fin n)) (k : ℤ) : FreeGroup (Fin (n + 2)) :=
  (genY n * (paramEmbed n u)⁻¹) ^ k * genX n * ((genY n)⁻¹ * paramEmbed n u) ^ k
/-- Definitional equality for `shiftedConjWord`. -/
theorem shiftedConjWord_def {n : ℕ} (u : FreeGroup (Fin n)) (k : ℤ) :
    shiftedConjWord u k =
      (genY n * (paramEmbed n u)⁻¹) ^ k * genX n * ((genY n)⁻¹ * paramEmbed n u) ^ k := rfl
/-- Evaluation of `verbalOpN (shiftedConjWord u k)`. -/
@[simp, grind =] theorem verbalOpN_shiftedConjWord {n : ℕ} (u : FreeGroup (Fin n)) (k : ℤ)
    {G : Type*} [Group G] (c : Fin n → G) (a b : G) :
    verbalOpN (shiftedConjWord u k) c a b =
      (b * (FreeGroup.lift c u)⁻¹) ^ k * a * (b⁻¹ * FreeGroup.lift c u) ^ k := by
  simp [shiftedConjWord_def]

/-- At $k = 0$, `shiftedConjWord u 0` reduces to the trivial quandle word `genX n`. -/
@[simp, grind =] theorem shiftedConjWord_zero {n : ℕ} (u : FreeGroup (Fin n)) :
    shiftedConjWord u 0 = genX n := by simp [shiftedConjWord_def]
/-- At $k = 1$, `shiftedConjWord u 1` equals $y u^{-1} x y^{-1} u$. -/
theorem shiftedConjWord_one {n : ℕ} (u : FreeGroup (Fin n)) :
    shiftedConjWord u 1 =
      genY n * (paramEmbed n u)⁻¹ * genX n * (genY n)⁻¹ * paramEmbed n u := by
  simp [shiftedConjWord_def, mul_assoc]
/-- Inversion-duality identity rewriting `shiftedConjWord u⁻¹ (-k)` as
$(u^{-1} y^{-1})^k x (u y)^k$ for any $k \in \mathbb{Z}$. -/
theorem shiftedConjWord_neg {n : ℕ} (u : FreeGroup (Fin n)) (k : ℤ) :
    shiftedConjWord u⁻¹ (-k) =
      ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k := by
  have h1 : (genY n * (paramEmbed n u⁻¹)⁻¹) ^ (-k) = ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k := by
    rw [map_inv, inv_inv, ← inv_zpow', mul_inv_rev]
  have h2 : ((genY n)⁻¹ * paramEmbed n u⁻¹) ^ (-k) = (paramEmbed n u * genY n) ^ k := by
    rw [map_inv, ← inv_zpow', mul_inv_rev, inv_inv, inv_inv]
  rw [shiftedConjWord_def, h1, h2]
/-- Natural-exponent specialization of `shiftedConjWord_neg`:
`shiftedConjWord u⁻¹ (-(k : ℤ)) = (u⁻¹ y⁻¹)^k * x * (u y)^k`. -/
theorem shiftedConjWord_neg_nat {n : ℕ} (u : FreeGroup (Fin n)) (k : ℕ) :
    shiftedConjWord u⁻¹ (-(k : ℤ)) =
      ((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k := by
  simpa only [zpow_natCast] using shiftedConjWord_neg u (k : ℤ)
/-- At $k = -1$ and $u^{-1}$, `shiftedConjWord u⁻¹ (-1)` equals $u^{-1} y^{-1} x u y$. -/
theorem shiftedConjWord_neg_one {n : ℕ} (u : FreeGroup (Fin n)) :
    shiftedConjWord u⁻¹ (-1) =
      (paramEmbed n u)⁻¹ * (genY n)⁻¹ * genX n * paramEmbed n u * genY n := by
  simpa only [zpow_one, mul_assoc] using shiftedConjWord_neg u 1
/-- For the trivial parameter word $u = 1$, `shiftedConjWord 1 (-s)` equals `conjPowerWord n s`. -/
theorem shiftedConjWord_one_param (n : ℕ) (s : ℤ) :
    shiftedConjWord (1 : FreeGroup (Fin n)) (-s) = conjPowerWord n s := by
  simp [shiftedConjWord_def, conjPowerWord_def, inv_zpow']

/-- `coreWord n` defines a quandle operation on every group $G$ for any parameters $c$. -/
theorem isQuandleOp_verbalOpN_coreWord {n : ℕ} {G : Type*} [Group G] (c : Fin n → G) :
    IsQuandleOp (verbalOpN (coreWord n) c) := by
  have heq : verbalOpN (coreWord n) c = coreOp (G := G) := by ext a b; simp
  exact heq ▸ isQuandleOp_coreOp G
/-- `conjPowerWord n s` defines a quandle operation on every group $G$ for any parameters $c$. -/
theorem isQuandleOp_verbalOpN_conjPowerWord {n : ℕ} (s : ℤ) {G : Type*} [Group G]
    (c : Fin n → G) : IsQuandleOp (verbalOpN (conjPowerWord n s) c) := by
  refine (isQuandleOp_congr_equiv (Quandle.ConjN.equiv (-s) G) fun x y ↦ ?_).mp
    (isQuandleOp_of_quandle (Quandle.ConjN (-s) G))
  simp
/-- `leftParamWord u` defines a quandle operation on every group $G$ for any parameters $c$. -/
theorem isQuandleOp_verbalOpN_leftParamWord {n : ℕ} (u : FreeGroup (Fin n))
    {G : Type*} [Group G] (c : Fin n → G) :
    IsQuandleOp (verbalOpN (leftParamWord u) c) := by
  refine ⟨fun x ↦ by simp only [verbalOpN_leftParamWord]; group, fun x ↦ ?_,
    fun x y z ↦ by simp only [verbalOpN_leftParamWord]; group⟩
  refine ⟨fun y₁ y₂ h ↦ ?_,
    fun y ↦ ⟨x * FreeGroup.lift c u * x⁻¹ * y * (FreeGroup.lift c u)⁻¹,
      by simp only [verbalOpN_leftParamWord]; group⟩⟩
  simp only [verbalOpN_leftParamWord] at h; set g := FreeGroup.lift c u
  calc y₁ = x * g * x⁻¹ * (x * g⁻¹ * x⁻¹ * y₁ * g) * g⁻¹ := by group
    _ = x * g * x⁻¹ * (x * g⁻¹ * x⁻¹ * y₂ * g) * g⁻¹ := by rw [h]
    _ = y₂ := by group
/-- `rightParamWord u` defines a quandle operation on every group $G$ for any parameters $c$. -/
theorem isQuandleOp_verbalOpN_rightParamWord {n : ℕ} (u : FreeGroup (Fin n))
    {G : Type*} [Group G] (c : Fin n → G) :
    IsQuandleOp (verbalOpN (rightParamWord u) c) := by
  refine ⟨fun x ↦ by simp only [verbalOpN_rightParamWord]; group, fun x ↦ ?_,
    fun x y z ↦ by simp only [verbalOpN_rightParamWord]; group⟩
  refine ⟨fun y₁ y₂ h ↦ ?_,
    fun y ↦ ⟨FreeGroup.lift c u * y * x⁻¹ * (FreeGroup.lift c u)⁻¹ * x,
      by simp only [verbalOpN_rightParamWord]; group⟩⟩
  simp only [verbalOpN_rightParamWord] at h; set g := FreeGroup.lift c u
  calc y₁ = g * (g⁻¹ * y₁ * x⁻¹ * g * x) * x⁻¹ * g⁻¹ * x := by group
    _ = g * (g⁻¹ * y₂ * x⁻¹ * g * x) * x⁻¹ * g⁻¹ * x := by rw [h]
    _ = y₂ := by group
/-- `shiftedConjWord u k` defines a quandle operation on every group $G$ for any parameters $c$
and exponent $k \in \mathbb{Z}$. -/
theorem isQuandleOp_verbalOpN_shiftedConjWord {n : ℕ} (u : FreeGroup (Fin n)) (k : ℤ)
    {G : Type*} [Group G] (c : Fin n → G) :
    IsQuandleOp (verbalOpN (shiftedConjWord u k) c) := by
  refine (isQuandleOp_congr_equiv (Equiv.mulRight (FreeGroup.lift c u)⁻¹) fun a b ↦ ?_).mpr
    (isQuandleOp_verbalOpN_conjPowerWord (-k) c)
  change (verbalOpN (shiftedConjWord u k) c a b) * (FreeGroup.lift c u)⁻¹ =
    verbalOpN (conjPowerWord n (-k)) c (a * (FreeGroup.lift c u)⁻¹) (b * (FreeGroup.lift c u)⁻¹)
  simp only [verbalOpN_shiftedConjWord, verbalOpN_conjPowerWord, neg_neg]
  set g := FreeGroup.lift c u
  have hinv : MulAut.conj g⁻¹ ((b * g⁻¹)⁻¹) = b⁻¹ * g := by simp only [MulAut.conj_apply]; group
  have hzpow : (b⁻¹ * g) ^ k = g⁻¹ * (b * g⁻¹) ^ (-k) * g := by
    rw [← hinv, ← map_zpow, inv_zpow', MulAut.conj_apply, inv_inv]
  rw [hzpow]; group
/-- The alternating right-power word $(u^{-1} y^{-1})^k x (u y)^k$ defines a quandle operation on
every group $G$ for any parameters $c$ and integer exponent $k \in \mathbb{Z}$. -/
theorem isQuandleOp_verbalOpN_altRightPow {n : ℕ} (u : FreeGroup (Fin n)) (k : ℤ)
    {G : Type*} [Group G] (c : Fin n → G) :
    IsQuandleOp (verbalOpN
      (((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) c) :=
  shiftedConjWord_neg u k ▸ isQuandleOp_verbalOpN_shiftedConjWord u⁻¹ (-k) c
/-- Natural-exponent specialization of `isQuandleOp_verbalOpN_altRightPow`. -/
theorem isQuandleOp_verbalOpN_altRightNatPow {n : ℕ} (u : FreeGroup (Fin n)) (k : ℕ)
    {G : Type*} [Group G] (c : Fin n → G) :
    IsQuandleOp (verbalOpN
      (((paramEmbed n u)⁻¹ * (genY n)⁻¹) ^ k * genX n * (paramEmbed n u * genY n) ^ k) c) :=
  shiftedConjWord_neg_nat u k ▸ isQuandleOp_verbalOpN_shiftedConjWord u⁻¹ (-(k : ℤ)) c
/-- Zero-parameter specialization: `verbalOp₀ (coreWord 0)` is a quandle operation on every group
$G$. -/
theorem isQuandleOp_verbalOp₀_coreWord {G : Type*} [Group G] :
    IsQuandleOp (verbalOp₀ (coreWord 0) (G := G)) :=
  verbalOpN_zero_eq_verbalOp₀ (coreWord 0) (G := G) ▸
    isQuandleOp_verbalOpN_coreWord (finZeroElim : Fin 0 → G)
/-- `verbalOp₀ (coreWord 0)` coincides with `coreOp` on every group $G$. -/
theorem verbalOp₀_coreWord_eq_coreOp {G : Type*} [Group G] :
    verbalOp₀ (coreWord 0) = coreOp (G := G) := by
  ext a b
  rw [← verbalOpN_zero_eq_verbalOp₀, verbalOpN_coreWord, coreOp_apply]
/-- Zero-parameter specialization: `verbalOp₀ (conjPowerWord 0 s)` is a quandle operation on every
group $G$. -/
theorem isQuandleOp_verbalOp₀_conjPowerWord (s : ℤ) {G : Type*} [Group G] :
    IsQuandleOp (verbalOp₀ (conjPowerWord 0 s) (G := G)) :=
  verbalOpN_zero_eq_verbalOp₀ (conjPowerWord 0 s) (G := G) ▸
    isQuandleOp_verbalOpN_conjPowerWord s (finZeroElim : Fin 0 → G)
/-- `verbalOp₀ (conjPowerWord 0 1)` coincides with `conjOp` on every group $G$. -/
theorem verbalOp₀_conjPowerWord_one_eq_conjOp {G : Type*} [Group G] :
    verbalOp₀ (conjPowerWord 0 1) = conjOp (G := G) := by
  ext a b
  rw [← verbalOpN_zero_eq_verbalOp₀, verbalOpN_conjPowerWord, zpow_neg_one, zpow_one, conjOp_apply]

end Papers.arxiv_2204_11308
