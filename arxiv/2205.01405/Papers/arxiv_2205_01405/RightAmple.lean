module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Gould, Georgia Schneider,
   "Semigroups of straight left inverse quotients", arXiv:2205.01405,
   https://arxiv.org/abs/2205.01405. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.LeftAmple

/-!
# Preorder Quotients, Green's $\mathcal{L}^*$ Relation, and Right Ample Semigroups

Paper-local algebraic prerequisites for Sections 2–4 of Victoria Gould and Georgia Schneider,
*"Semigroups of straight left inverse quotients"* (`arXiv:2205.01405`), built on top of
`PaperLib.GroupTheory.Semigroup.LeftAmple`:

- **Preorder quotients and meet semilattices**: `PreorderQuot`, `preorderQuotMk`,
  `semilatticeInfOfExistsGLB`, `inf_eq_iff_isGLB`.
- **Green's $\le_{\mathcal{L}^*}$ and $\mathcal{L}^*$ relations and posets**: `GreenLStarLE`,
  `GreenLStar`, `GreenLStarPoset`, `IdempotentGreenLStarPoset`, and duality with
  `Semigroup.GreenRStar`.
- **Right ample and two-sided ample semigroups**: `IsRightAmple`, `IsRightAmple.starOp`,
  `IsRightAmpleUnaryOp`, `IsAmple`, duality with `Semigroup.IsLeftAmple`, and inverse semigroup
  specializations.
-/

@[expose] public section

namespace Papers.arxiv_2205_01405

/-! ### 1. Preorder Quotients and Meet Semilattices -/

section PreorderQuotient

/-- Equivalence relation induced by a reflexive transitive relation `r`. -/
def preorderSetoid {S : Type*} (r : S → S → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) : Setoid S where
  r a b := r a b ∧ r b a
  iseqv :=
    { refl := fun a ↦ ⟨hr a, hr a⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨ht h₁.1 h₂.1, ht h₂.2 h₁.2⟩ }

/-- Quotient partial order of a type `S` by the symmetric part of a preorder `r`. -/
def PreorderQuot {S : Type*} (r : S → S → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) : Type _ :=
  Quotient (preorderSetoid r hr ht)

/-- Canonical quotient map `S → PreorderQuot r hr ht`. -/
def preorderQuotMk {S : Type*} (r : S → S → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) (a : S) :
    PreorderQuot r hr ht :=
  Quotient.mk (preorderSetoid r hr ht) a

lemma preorderQuotMk_def {S : Type*} (r : S → S → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) (a : S) :
    preorderQuotMk r hr ht a = Quotient.mk (preorderSetoid r hr ht) a := rfl

/-- Surjectivity of `preorderQuotMk`. -/
theorem preorderQuotMk_surjective {S : Type*} (r : S → S → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) :
    Function.Surjective (preorderQuotMk r hr ht) :=
  Quotient.mk_surjective

/-- Partial order on `PreorderQuot r hr ht` induced by `r`. -/
instance instPartialOrderPreorderQuot {S : Type*} (r : S → S → Prop)
    (hr : ∀ a, r a a) (ht : ∀ ⦃a b c⦄, r a b → r b c → r a c) :
    PartialOrder (PreorderQuot r hr ht) where
  le := Quotient.lift₂ r fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ ht h₁.2 (ht h h₂.1), fun h ↦ ht h₁.1 (ht h h₂.2)⟩
  le_refl x := Quotient.inductionOn x hr
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ hab hbc ↦ ht hab hbc
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ hab hba ↦ Quotient.sound ⟨hab, hba⟩

@[simp, grind =]
theorem preorderQuotMk_le_iff {S : Type*} {r : S → S → Prop}
    {hr : ∀ a, r a a} {ht : ∀ ⦃a b c⦄, r a b → r b c → r a c} {a b : S} :
    preorderQuotMk r hr ht a ≤ preorderQuotMk r hr ht b ↔ r a b := Iff.rfl

@[simp, grind =]
theorem preorderQuotMk_eq_iff {S : Type*} {r : S → S → Prop}
    {hr : ∀ a, r a a} {ht : ∀ ⦃a b c⦄, r a b → r b c → r a c} {a b : S} :
    preorderQuotMk r hr ht a = preorderQuotMk r hr ht b ↔ r a b ∧ r b a :=
  Quotient.eq (r := preorderSetoid r hr ht)

/-- Greatest lower bound of two classes in `PreorderQuot r hr ht`. -/
theorem isGLB_preorderQuotMk_iff {S : Type*} {r : S → S → Prop}
    {hr : ∀ a, r a a} {ht : ∀ ⦃a b c⦄, r a b → r b c → r a c} {a b c : S} :
    IsGLB ({preorderQuotMk r hr ht a, preorderQuotMk r hr ht b} : Set (PreorderQuot r hr ht))
        (preorderQuotMk r hr ht c) ↔
      r c a ∧ r c b ∧ ∀ x : S, r x a → r x b → r x c := by
  rw [isGLB_iff_le_iff]
  constructor
  · intro h
    have hca : preorderQuotMk r hr ht c ≤ preorderQuotMk r hr ht a :=
      (h (preorderQuotMk r hr ht c)).mp le_rfl (by simp)
    have hcb : preorderQuotMk r hr ht c ≤ preorderQuotMk r hr ht b :=
      (h (preorderQuotMk r hr ht c)).mp le_rfl (by simp)
    refine ⟨preorderQuotMk_le_iff.mp hca, preorderQuotMk_le_iff.mp hcb, fun x hxa hxb ↦ ?_⟩
    refine preorderQuotMk_le_iff.mp ((h (preorderQuotMk r hr ht x)).mpr ?_)
    rintro y (rfl | rfl)
    · exact preorderQuotMk_le_iff.mpr hxa
    · exact preorderQuotMk_le_iff.mpr hxb
  · rintro ⟨hca, hcb, hglb⟩
    refine Quotient.ind fun x ↦ ⟨fun hx y hy ↦ ?_, fun hx ↦ ?_⟩
    · rcases hy with rfl | rfl
      · exact preorderQuotMk_le_iff.mpr (ht hx hca)
      · exact preorderQuotMk_le_iff.mpr (ht hx hcb)
    · exact preorderQuotMk_le_iff.mpr
        (hglb x (preorderQuotMk_le_iff.mp (hx (by simp)))
          (preorderQuotMk_le_iff.mp (hx (by simp))))

/-- Any `PartialOrder` in which every pair admits a greatest lower bound forms a
`SemilatticeInf`. -/
@[instance_reducible]
noncomputable def semilatticeInfOfExistsGLB {P : Type*} [PartialOrder P]
    (hmeet : ∀ x y : P, ∃ z : P, IsGLB ({x, y} : Set P) z) : SemilatticeInf P where
  inf x y := Classical.choose (hmeet x y)
  inf_le_left x y := ((Classical.choose_spec (hmeet x y)).1 (by simp) :
    Classical.choose (hmeet x y) ≤ x)
  inf_le_right x y := ((Classical.choose_spec (hmeet x y)).1 (by simp) :
    Classical.choose (hmeet x y) ≤ y)
  le_inf z x y hzx hzy := by
    have hmem : z ∈ lowerBounds ({x, y} : Set P) := fun w hw ↦ by
      rcases hw with rfl | rfl
      · exact hzx
      · exact hzy
    exact (Classical.choose_spec (hmeet x y)).2 hmem

/-- In any meet semilattice, `x ⊓ y = z` iff `z` is the greatest lower bound of `{x, y}`. -/
theorem inf_eq_iff_isGLB {P : Type*} [SemilatticeInf P] {x y z : P} :
    x ⊓ y = z ↔ IsGLB ({x, y} : Set P) z :=
  ⟨fun h ↦ h ▸ ⟨fun w hw ↦ by
        rcases hw with rfl | rfl
        · exact inf_le_left
        · exact inf_le_right,
      fun w hw ↦ le_inf (hw (by simp)) (hw (by simp))⟩,
    fun h ↦ by
      have hmem : x ⊓ y ∈ lowerBounds ({x, y} : Set P) := fun w hw ↦ by
        rcases hw with rfl | rfl
        · exact inf_le_left
        · exact inf_le_right
      exact le_antisymm (h.2 hmem) (le_inf (h.1 (by simp)) (h.1 (by simp)))⟩

end PreorderQuotient

/-! ### 2. Green's $\le_{\mathcal{L}^*}$ and $\mathcal{L}^*$ Relations -/

section WithOneOpHelpers

private def opWithOne {S : Type*} : WithOne S → WithOne Sᵐᵒᵖ :=
  WithOne.recOneCoe 1 fun s ↦ (MulOpposite.op s : WithOne Sᵐᵒᵖ)

private lemma opWithOne_coe {S : Type*} (s : S) :
    opWithOne (s : WithOne S) = (MulOpposite.op s : WithOne Sᵐᵒᵖ) := rfl

private lemma opWithOne_mul {S : Type*} [Mul S] (u v : WithOne S) :
    opWithOne (u * v) = opWithOne v * opWithOne u :=
  WithOne.cases_on u (by rw [one_mul]; exact (mul_one _).symm) fun _ ↦
    WithOne.cases_on v (by rw [mul_one]; exact (one_mul _).symm) fun _ ↦ by
      rw [← WithOne.coe_mul, opWithOne_coe, opWithOne_coe, opWithOne_coe, MulOpposite.op_mul,
        WithOne.coe_mul]

private def unopWithOne {S : Type*} : WithOne Sᵐᵒᵖ → WithOne S :=
  WithOne.recOneCoe 1 fun s ↦ (s.unop : WithOne S)

private lemma unopWithOne_coe {S : Type*} (s : Sᵐᵒᵖ) :
    unopWithOne (s : WithOne Sᵐᵒᵖ) = (s.unop : WithOne S) := rfl

private lemma unopWithOne_mul {S : Type*} [Mul S] (u v : WithOne Sᵐᵒᵖ) :
    unopWithOne (u * v) = unopWithOne v * unopWithOne u :=
  WithOne.cases_on u (by rw [one_mul]; exact (mul_one _).symm) fun _ ↦
    WithOne.cases_on v (by rw [mul_one]; exact (one_mul _).symm) fun _ ↦ by
      rw [← WithOne.coe_mul, unopWithOne_coe, unopWithOne_coe, unopWithOne_coe,
        MulOpposite.unop_mul, WithOne.coe_mul]

private lemma opWithOne_injective {S : Type*} : Function.Injective (opWithOne (S := S)) := by
  intro u v huv
  cases u with
  | one =>
    cases v with
    | one => rfl
    | coe s => exact False.elim (WithOne.one_ne_coe huv)
  | coe s =>
    cases v with
    | one => exact False.elim (WithOne.coe_ne_one huv)
    | coe t => exact congrArg WithOne.coe (MulOpposite.op_injective (WithOne.coe_inj.mp huv))

private lemma unopWithOne_injective {S : Type*} : Function.Injective (unopWithOne (S := S)) := by
  intro u v huv
  cases u with
  | one =>
    cases v with
    | one => rfl
    | coe s => exact False.elim (WithOne.one_ne_coe huv)
  | coe s =>
    cases v with
    | one => exact False.elim (WithOne.coe_ne_one huv)
    | coe t => exact congrArg WithOne.coe (MulOpposite.unop_injective (WithOne.coe_inj.mp huv))

private def mapWithOneMulHom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) :
    WithOne S →* WithOne T where
  toFun := WithOne.recOneCoe 1 fun s ↦ (f s : WithOne T)
  map_one' := rfl
  map_mul' u v := WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
    WithOne.cases_on v (by rw [mul_one]; exact (mul_one _).symm) fun y ↦ by
      rw [← WithOne.coe_mul]; exact (congrArg _ (map_mul f x y)).trans (WithOne.coe_mul _ _)

private lemma mapWithOneMulHom_coe {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (s : S) :
    mapWithOneMulHom f ↑s = ↑(f s) := rfl

private lemma mapWithOneMulHom_injective {S T : Type*} [Mul S] [Mul T] {f : S →ₙ* T}
    (hf : Function.Injective f) : Function.Injective (mapWithOneMulHom f) := fun u v huv ↦ by
  cases u <;> cases v
  · rfl
  · exact False.elim (WithOne.one_ne_coe huv)
  · exact False.elim (WithOne.coe_ne_one huv)
  · exact congrArg WithOne.coe (hf (WithOne.coe_inj.mp huv))

end WithOneOpHelpers

section GreenLStar

variable {S : Type*} [Semigroup S]

/-- Green's starred left preorder $a \le_{\mathcal{L}^*} b$ on a semigroup $S$:
for all $x, y \in S^1$, $b x = b y \implies a x = a y$. -/
def GreenLStarLE (a b : S) : Prop :=
  ∀ x y : WithOne S, (b : WithOne S) * x = (b : WithOne S) * y →
    (a : WithOne S) * x = (a : WithOne S) * y

lemma greenLStarLE_def (a b : S) :
    GreenLStarLE a b =
      (∀ x y : WithOne S, (b : WithOne S) * x = (b : WithOne S) * y →
        (a : WithOne S) * x = (a : WithOne S) * y) := rfl

@[simp, grind =]
theorem greenLStarLE_iff {a b : S} :
    GreenLStarLE a b ↔
      ∀ x y : WithOne S, (b : WithOne S) * x = (b : WithOne S) * y →
        (a : WithOne S) * x = (a : WithOne S) * y := Iff.rfl

/-- Reflexivity of `GreenLStarLE`. -/
@[refl]
theorem GreenLStarLE.refl (a : S) : GreenLStarLE a a := fun _ _ h ↦ h

/-- Transitivity of `GreenLStarLE`. -/
theorem GreenLStarLE.trans {a b c : S} (hab : GreenLStarLE a b) (hbc : GreenLStarLE b c) :
    GreenLStarLE a c := fun x y hxy ↦ hab x y (hbc x y hxy)

/-- Left multiplication decreases in `GreenLStarLE`: $x a \le_{\mathcal{L}^*} a$. -/
theorem greenLStarLE_mul_left (x a : S) : GreenLStarLE (x * a) a := fun u v huv ↦ by
  simp only [WithOne.coe_mul, mul_assoc, huv]

/-- Right multiplication preserves `GreenLStarLE`. -/
theorem GreenLStarLE.mul_right {a b : S} (h : GreenLStarLE a b) (c : S) :
    GreenLStarLE (a * c) (b * c) := fun x y hxy ↦ by
  simp only [WithOne.coe_mul, mul_assoc] at hxy ⊢
  exact h ((c : WithOne S) * x) ((c : WithOne S) * y) hxy

/-- Green's left preorder $\le_{\mathcal{L}}$ is contained in $\le_{\mathcal{L}^*}$. -/
theorem greenLStarLE_of_greenLLE {a b : S} (h : Semigroup.GreenLLE a b) : GreenLStarLE a b := by
  obtain ⟨u, hu⟩ := Semigroup.greenLLE_iff.mp h
  exact fun x y hxy ↦ by rw [← hu, mul_assoc, hxy, mul_assoc]

/-- Green's starred left relation $a \mathrel{\mathcal{L}^*} b$ on a semigroup $S$:
for all $x, y \in S^1$, $a x = a y \iff b x = b y$. -/
def GreenLStar (a b : S) : Prop :=
  ∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y ↔
    (b : WithOne S) * x = (b : WithOne S) * y

lemma greenLStar_def (a b : S) :
    GreenLStar a b =
      (∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y ↔
        (b : WithOne S) * x = (b : WithOne S) * y) := rfl

@[simp, grind =]
theorem greenLStar_iff {a b : S} :
    GreenLStar a b ↔
      ∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y ↔
        (b : WithOne S) * x = (b : WithOne S) * y := Iff.rfl

/-- `GreenLStar a b` is the mutual preorder `GreenLStarLE a b ∧ GreenLStarLE b a`. -/
theorem greenLStar_iff_greenLStarLE_and_greenLStarLE {a b : S} :
    GreenLStar a b ↔ GreenLStarLE a b ∧ GreenLStarLE b a :=
  ⟨fun h ↦ ⟨fun x y hxy ↦ (h x y).mpr hxy, fun x y hxy ↦ (h x y).mp hxy⟩,
    fun ⟨hab, hba⟩ x y ↦ ⟨hba x y, hab x y⟩⟩

/-- Reflexivity of `GreenLStar`. -/
@[refl]
theorem GreenLStar.refl (a : S) : GreenLStar a a := fun _ _ ↦ Iff.rfl

/-- Symmetry of `GreenLStar`. -/
@[symm]
theorem GreenLStar.symm {a b : S} (h : GreenLStar a b) : GreenLStar b a :=
  fun x y ↦ (h x y).symm

/-- Transitivity of `GreenLStar`. -/
theorem GreenLStar.trans {a b c : S} (hab : GreenLStar a b) (hbc : GreenLStar b c) :
    GreenLStar a c := fun x y ↦ (hab x y).trans (hbc x y)

/-- `GreenLStar` is a right congruence on $S$. -/
theorem GreenLStar.mul_right {a b : S} (h : GreenLStar a b) (c : S) :
    GreenLStar (a * c) (b * c) :=
  greenLStar_iff_greenLStarLE_and_greenLStarLE.mpr
    ⟨(greenLStar_iff_greenLStarLE_and_greenLStarLE.mp h).1.mul_right c,
      (greenLStar_iff_greenLStarLE_and_greenLStarLE.mp h).2.mul_right c⟩

/-- Green's $\mathcal{L}$ relation is contained in $\mathcal{L}^*$. -/
theorem greenLStar_of_greenL {a b : S} (h : Semigroup.GreenL a b) : GreenLStar a b :=
  greenLStar_iff_greenLStarLE_and_greenLStarLE.mpr
    ⟨greenLStarLE_of_greenLLE h.1, greenLStarLE_of_greenLLE h.2⟩

/-- Passing to `MulOpposite` swaps `GreenRStar` and `GreenLStar`. -/
theorem greenRStar_op_iff_greenLStar {a b : S} :
    Semigroup.GreenRStar (MulOpposite.op a) (MulOpposite.op b) ↔ GreenLStar a b := by
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rw [← opWithOne_injective.eq_iff (a := (a : WithOne S) * x),
      ← opWithOne_injective.eq_iff (a := (b : WithOne S) * x),
      opWithOne_mul, opWithOne_mul, opWithOne_mul, opWithOne_mul, opWithOne_coe, opWithOne_coe]
    exact h (opWithOne x) (opWithOne y)
  · rw [← unopWithOne_injective.eq_iff (a := x * (MulOpposite.op a : WithOne Sᵐᵒᵖ)),
      ← unopWithOne_injective.eq_iff (a := x * (MulOpposite.op b : WithOne Sᵐᵒᵖ)),
      unopWithOne_mul, unopWithOne_mul, unopWithOne_mul, unopWithOne_mul,
      unopWithOne_coe, unopWithOne_coe, MulOpposite.unop_op, MulOpposite.unop_op]
    exact h (unopWithOne x) (unopWithOne y)

/-- For $e \in E(S)$, $a \mathrel{\mathcal{L}^*} e$ iff $a e = a$ and
$a x = a y \implies e x = e y$ for all $x, y \in S^1$. -/
theorem greenLStar_idempotent_iff {a e : S} (he : IsIdempotentElem e) :
    GreenLStar a e ↔ a * e = a ∧ ∀ x y : WithOne S, (a : WithOne S) * x = (a : WithOne S) * y →
      (e : WithOne S) * x = (e : WithOne S) * y := by
  refine ⟨fun h ↦ ⟨?_, fun x y hxy ↦ (h x y).mp hxy⟩, fun ⟨hae, hcancel⟩ x y ↦ ⟨hcancel x y, ?_⟩⟩
  · have h1 := (h (e : WithOne S) 1).mpr (by rw [← WithOne.coe_mul, he.eq, mul_one])
    rw [← WithOne.coe_mul, mul_one] at h1
    exact WithOne.coe_inj.mp h1
  · intro hxy
    calc (a : WithOne S) * x = (a : WithOne S) * ((e : WithOne S) * x) := by
          rw [← mul_assoc, ← WithOne.coe_mul, hae]
      _ = (a : WithOne S) * y := by rw [hxy, ← mul_assoc, ← WithOne.coe_mul, hae]

/-- In a semigroup with commuting idempotents, each $\mathcal{L}^*$-class has at most one
idempotent. -/
theorem eq_of_greenLStar_of_isIdempotentElem
    (hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (h : GreenLStar e f) :
    e = f :=
  ((greenLStar_idempotent_iff hf).mp h).1.symm.trans <|
    (hComm he hf).trans ((greenLStar_idempotent_iff he).mp h.symm).1

/-- On idempotents $e, f \in E(S)$, $e \le_{\mathcal{L}} f \iff e \le_{\mathcal{L}^*} f$. -/
theorem greenLLE_iff_greenLStarLE_of_isIdempotentElem {e f : S}
    (hf : IsIdempotentElem f) : Semigroup.GreenLLE e f ↔ GreenLStarLE e f := by
  refine ⟨greenLStarLE_of_greenLLE, fun h ↦ ?_⟩
  have h1 := h 1 (f : WithOne S) (by rw [mul_one, ← WithOne.coe_mul, hf.eq])
  rw [mul_one, ← WithOne.coe_mul] at h1
  exact ⟨(e : WithOne S), by rw [← WithOne.coe_mul, (WithOne.coe_inj.mp h1).symm]⟩

/-- On idempotents $e, f \in E(S)$, $e \mathrel{\mathcal{L}} f \iff e \mathrel{\mathcal{L}^*} f$. -/
theorem greenL_iff_greenLStar_of_isIdempotentElem {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Semigroup.GreenL e f ↔ GreenLStar e f := by
  rw [Semigroup.greenL_iff, greenLStar_iff_greenLStarLE_and_greenLStarLE,
    greenLLE_iff_greenLStarLE_of_isIdempotentElem hf,
    greenLLE_iff_greenLStarLE_of_isIdempotentElem he]

/-- An injective semigroup homomorphism reflects `GreenLStar`. -/
theorem greenLStar_of_injective_map {T : Type*} [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f) {a b : S} (h : GreenLStar (f a) (f b)) :
    GreenLStar a b := fun x y ↦ by
  have hinj := mapWithOneMulHom_injective hf
  simpa only [← hinj.eq_iff, map_mul, mapWithOneMulHom_coe] using
    h (mapWithOneMulHom f x) (mapWithOneMulHom f y)

end GreenLStar

/-! ### 3. Quotient Poset $S / \mathcal{L}^*$ and Meet Semilattice of Idempotents -/

section GreenLStarPoset

/-- The quotient partial order $S / \mathcal{L}^*$ induced by `GreenLStarLE`. -/
abbrev GreenLStarPoset (S : Type*) [Semigroup S] : Type _ :=
  PreorderQuot (GreenLStarLE (S := S)) GreenLStarLE.refl (fun _ _ _ ↦ GreenLStarLE.trans)

/-- Canonical projection $a \mapsto L^*_a$ onto `GreenLStarPoset S`. -/
def greenLStarMk {S : Type*} [Semigroup S] (a : S) : GreenLStarPoset S :=
  preorderQuotMk GreenLStarLE GreenLStarLE.refl (fun _ _ _ ↦ GreenLStarLE.trans) a

/-- The subposet of $\mathcal{L}^*$-classes containing an idempotent. -/
def IdempotentGreenLStarPoset (S : Type*) [Semigroup S] : Type _ :=
  {c : GreenLStarPoset S // ∃ e : S, IsIdempotentElem e ∧ greenLStarMk e = c}

variable {S : Type*} [Semigroup S]

lemma greenLStarMk_def (a : S) :
    greenLStarMk a =
      preorderQuotMk GreenLStarLE GreenLStarLE.refl (fun _ _ _ ↦ GreenLStarLE.trans) a := rfl

/-- Surjectivity of `greenLStarMk`. -/
theorem greenLStarMk_surjective : Function.Surjective (greenLStarMk (S := S)) :=
  preorderQuotMk_surjective _ _ _

@[simp, grind =]
theorem greenLStarMk_le_iff {a b : S} :
    greenLStarMk a ≤ greenLStarMk b ↔ GreenLStarLE a b := Iff.rfl

@[simp, grind =]
theorem greenLStarMk_eq_iff {a b : S} :
    greenLStarMk a = greenLStarMk b ↔ GreenLStar a b :=
  preorderQuotMk_eq_iff.trans greenLStar_iff_greenLStarLE_and_greenLStarLE.symm

/-- For commuting idempotents $e, f \in E(S)$, $L^*_{e f}$ is the greatest lower bound of
$\{L^*_e, L^*_f\}$ in $S / \mathcal{L}^*$. -/
theorem isGLB_greenLStarMk_mul_of_isIdempotentElem {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hcomm : e * f = f * e) :
    IsGLB ({greenLStarMk e, greenLStarMk f} : Set (GreenLStarPoset S))
      (greenLStarMk (e * f)) := by
  rw [greenLStarMk_def, greenLStarMk_def, greenLStarMk_def, isGLB_preorderQuotMk_iff]
  refine ⟨?_, greenLStarLE_mul_left e f, fun h hhe hhf ↦ ?_⟩
  · exact (greenLLE_iff_greenLStarLE_of_isIdempotentElem he).mp
      ⟨f, by rw [← WithOne.coe_mul, hcomm]⟩
  · have h1 := hhe 1 (e : WithOne S) (by rw [mul_one, ← WithOne.coe_mul, he.eq])
    have h2 := hhf 1 (f : WithOne S) (by rw [mul_one, ← WithOne.coe_mul, hf.eq])
    rw [mul_one, ← WithOne.coe_mul] at h1 h2
    have heq : h = h * (e * f) := by
      rw [← mul_assoc, ← WithOne.coe_inj.mp h1, ← WithOne.coe_inj.mp h2]
    exact greenLStarLE_of_greenLLE ⟨(h : WithOne S), by rw [← WithOne.coe_mul, ← heq]⟩

/-- Partial order on `IdempotentGreenLStarPoset S` induced by `GreenLStarPoset S`. -/
instance instPartialOrderIdempotentGreenLStarPoset :
    PartialOrder (IdempotentGreenLStarPoset S) :=
  Subtype.partialOrder _

/-- When idempotents commute, `IdempotentGreenLStarPoset S` forms a meet semilattice under the
induced partial order on $S / \mathcal{L}^*$. -/
@[instance_reducible]
noncomputable def IdempotentGreenLStarPoset.semilatticeInf
    (hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) :
    SemilatticeInf (IdempotentGreenLStarPoset S) where
  inf x y :=
    ⟨greenLStarMk (Classical.choose x.2 * Classical.choose y.2),
      ⟨Classical.choose x.2 * Classical.choose y.2, by
        have hx := (Classical.choose_spec x.2).1
        have hy := (Classical.choose_spec y.2).1
        change (Classical.choose x.2 * Classical.choose y.2) *
            (Classical.choose x.2 * Classical.choose y.2) =
          Classical.choose x.2 * Classical.choose y.2
        calc (Classical.choose x.2 * Classical.choose y.2) *
              (Classical.choose x.2 * Classical.choose y.2) =
            Classical.choose x.2 * (Classical.choose y.2 * Classical.choose x.2) *
              Classical.choose y.2 := by simp only [mul_assoc]
          _ = (Classical.choose x.2 * Classical.choose x.2) *
              (Classical.choose y.2 * Classical.choose y.2) := by
            rw [← hComm hx hy]; simp only [mul_assoc]
          _ = Classical.choose x.2 * Classical.choose y.2 := by rw [hx.eq, hy.eq],
        rfl⟩⟩
  inf_le_left x y := Subtype.mk_le_mk.mpr <| by
    have hx := (Classical.choose_spec x.2).1
    have hy := (Classical.choose_spec y.2).1
    have hglb : greenLStarMk (Classical.choose x.2 * Classical.choose y.2) ≤
        greenLStarMk (Classical.choose x.2) :=
      (isGLB_greenLStarMk_mul_of_isIdempotentElem hx hy (hComm hx hy)).1 (by simp)
    exact hglb.trans (le_of_eq (Classical.choose_spec x.2).2)
  inf_le_right x y := Subtype.mk_le_mk.mpr <| by
    have hx := (Classical.choose_spec x.2).1
    have hy := (Classical.choose_spec y.2).1
    have hglb : greenLStarMk (Classical.choose x.2 * Classical.choose y.2) ≤
        greenLStarMk (Classical.choose y.2) :=
      (isGLB_greenLStarMk_mul_of_isIdempotentElem hx hy (hComm hx hy)).1 (by simp)
    exact hglb.trans (le_of_eq (Classical.choose_spec y.2).2)
  le_inf z x y hzx hzy := Subtype.mk_le_mk.mpr <| by
    have hmem : z.1 ∈ lowerBounds
        ({greenLStarMk (Classical.choose x.2), greenLStarMk (Classical.choose y.2)} :
          Set (GreenLStarPoset S)) := fun w hw ↦ by
      rcases hw with rfl | rfl
      · exact (Subtype.mk_le_mk.mp hzx).trans (le_of_eq (Classical.choose_spec x.2).2.symm)
      · exact (Subtype.mk_le_mk.mp hzy).trans (le_of_eq (Classical.choose_spec y.2).2.symm)
    exact (isGLB_greenLStarMk_mul_of_isIdempotentElem
      (Classical.choose_spec x.2).1 (Classical.choose_spec y.2).1
      (hComm (Classical.choose_spec x.2).1 (Classical.choose_spec y.2).1)).2 hmem

/-- In `IdempotentGreenLStarPoset S`, the meet of the classes of $e, f \in E(S)$ is the class
of $e f$. -/
theorem IdempotentGreenLStarPoset.inf_mk_eq
    (hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f)
    (hef : IsIdempotentElem (e * f)) :
    @Min.min (IdempotentGreenLStarPoset S) (IdempotentGreenLStarPoset.semilatticeInf hComm).toMin
        (⟨greenLStarMk e, ⟨e, he, rfl⟩⟩ : IdempotentGreenLStarPoset S)
        ⟨greenLStarMk f, ⟨f, hf, rfl⟩⟩ =
      ⟨greenLStarMk (e * f), ⟨e * f, hef, rfl⟩⟩ := by
  let inst := IdempotentGreenLStarPoset.semilatticeInf hComm
  let z : IdempotentGreenLStarPoset S := ⟨greenLStarMk (e * f), ⟨e * f, hef, rfl⟩⟩
  apply Subtype.ext
  have hglb := isGLB_greenLStarMk_mul_of_isIdempotentElem he hf (hComm he hf)
  have h1 : z ≤ @Min.min _ inst.toMin ⟨greenLStarMk e, ⟨e, he, rfl⟩⟩
      ⟨greenLStarMk f, ⟨f, hf, rfl⟩⟩ :=
    @le_inf _ inst z ⟨greenLStarMk e, ⟨e, he, rfl⟩⟩ ⟨greenLStarMk f, ⟨f, hf, rfl⟩⟩
      (Subtype.mk_le_mk.mpr (hglb.1 (by simp)))
      (Subtype.mk_le_mk.mpr (hglb.1 (by simp)))
  have hmem : (@Min.min _ inst.toMin ⟨greenLStarMk e, ⟨e, he, rfl⟩⟩
        ⟨greenLStarMk f, ⟨f, hf, rfl⟩⟩).1 ∈
      lowerBounds ({greenLStarMk e, greenLStarMk f} : Set (GreenLStarPoset S)) := fun w hw ↦ by
    rcases hw with rfl | rfl
    · exact Subtype.mk_le_mk.mp (@inf_le_left _ inst _ _)
    · exact Subtype.mk_le_mk.mp (@inf_le_right _ inst _ _)
  exact le_antisymm (hglb.2 hmem) (Subtype.mk_le_mk.mp h1)

end GreenLStarPoset

/-! ### 4. Right Ample and Two-Sided Ample Semigroups -/

section RightAmpleAndAmple

/-- A semigroup $S$ is *right ample* if its idempotents commute, every $\mathcal{L}^*$-class
contains an idempotent, and $e a = a (e a)^*$ holds for all $a \in S$ and $e \in E(S)$. -/
def IsRightAmple (S : Type*) [Semigroup S] : Prop :=
  (∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
    (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenLStar a e) ∧
    (∀ a e : S, IsIdempotentElem e → ∀ f : S, IsIdempotentElem f →
      GreenLStar (e * a) f → e * a = a * f)

lemma isRightAmple_def (S : Type*) [Semigroup S] :
    IsRightAmple S =
      ((∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
        (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenLStar a e) ∧
        (∀ a e : S, IsIdempotentElem e → ∀ f : S, IsIdempotentElem f →
          GreenLStar (e * a) f → e * a = a * f)) := rfl

@[simp, grind =]
theorem isRightAmple_iff {S : Type*} [Semigroup S] :
    IsRightAmple S ↔
      (∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e) ∧
        (∀ a : S, ∃ e : S, IsIdempotentElem e ∧ GreenLStar a e) ∧
        (∀ a e : S, IsIdempotentElem e → ∀ f : S, IsIdempotentElem f →
          GreenLStar (e * a) f → e * a = a * f) := Iff.rfl

private lemma isIdempotentElem_op_iff {S : Type*} [Semigroup S] {e : Sᵐᵒᵖ} :
    IsIdempotentElem e ↔ IsIdempotentElem e.unop := by
  simp only [IsIdempotentElem, ← MulOpposite.unop_inj, MulOpposite.unop_mul]

/-- Duality between right ample semigroups and left ample opposite semigroups. -/
theorem isRightAmple_iff_isLeftAmple_op {S : Type*} [Semigroup S] :
    IsRightAmple S ↔ Semigroup.IsLeftAmple Sᵐᵒᵖ := by
  rw [isRightAmple_iff, Semigroup.isLeftAmple_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun e f he hf ↦ MulOpposite.unop_injective
      (h1 (isIdempotentElem_op_iff.mp hf) (isIdempotentElem_op_iff.mp he)),
    fun a ↦ let ⟨e, he, hae⟩ := h2 a.unop
      ⟨MulOpposite.op e, isIdempotentElem_op_iff.mpr he, greenRStar_op_iff_greenLStar.mpr hae⟩,
    fun a e he f hf hR ↦ MulOpposite.unop_injective <|
      h3 a.unop e.unop (isIdempotentElem_op_iff.mp he) f.unop (isIdempotentElem_op_iff.mp hf)
        (greenRStar_op_iff_greenLStar.mp <| by
          rw [MulOpposite.op_mul, MulOpposite.op_unop, MulOpposite.op_unop, MulOpposite.op_unop]
          exact hR)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨fun e f he hf ↦ congrArg MulOpposite.unop
      (h1 (isIdempotentElem_op_iff.mpr hf) (isIdempotentElem_op_iff.mpr he)),
    fun a ↦ let ⟨e, he, hae⟩ := h2 (MulOpposite.op a)
      ⟨e.unop, isIdempotentElem_op_iff.mp he, greenRStar_op_iff_greenLStar.mp
        (by simpa only [MulOpposite.op_unop] using hae)⟩,
    fun a e he f hf hL ↦ congrArg MulOpposite.unop <|
      h3 (MulOpposite.op a) (MulOpposite.op e) (isIdempotentElem_op_iff.mpr he)
        (MulOpposite.op f) (isIdempotentElem_op_iff.mpr hf)
        (greenRStar_op_iff_greenLStar.mpr hL)⟩⟩

namespace IsRightAmple

section BasicAPI

variable {S : Type*} [Semigroup S]

/-- The canonical unary operation $a \mapsto a^*$ selecting the unique idempotent in the
$\mathcal{L}^*$-class of $a$. -/
noncomputable def starOp (hS : IsRightAmple S) (a : S) : S := Classical.choose (hS.2.1 a)

/-- For every $a \in S$, $a^*$ is an idempotent of $S$. -/
theorem starOp_isIdempotentElem (hS : IsRightAmple S) (a : S) :
    IsIdempotentElem (hS.starOp a) :=
  (Classical.choose_spec (hS.2.1 a)).1

/-- For every $a \in S$, $a \mathrel{\mathcal{L}^*} a^*$. -/
theorem starOp_greenLStar (hS : IsRightAmple S) (a : S) :
    GreenLStar a (hS.starOp a) :=
  (Classical.choose_spec (hS.2.1 a)).2

/-- Uniqueness of $a^*$: any idempotent $\mathcal{L}^*$-related to $a$ equals $a^*$. -/
theorem starOp_unique (hS : IsRightAmple S) {a e : S} (he : IsIdempotentElem e)
    (hae : GreenLStar a e) : hS.starOp a = e :=
  eq_of_greenLStar_of_isIdempotentElem hS.1 (hS.starOp_isIdempotentElem a) he
    ((hS.starOp_greenLStar a).symm.trans hae)

/-- The product of two idempotents in a right ample semigroup is idempotent. -/
theorem mul_isIdempotentElem (hS : IsRightAmple S) {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : IsIdempotentElem (e * f) := by
  change (e * f) * (e * f) = e * f
  calc (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
    _ = (e * e) * (f * f) := by rw [hS.1 hf he]; simp only [mul_assoc]
    _ = e * f := by rw [he.eq, hf.eq]

/-- In a right ample semigroup, $a a^* = a$ for every $a \in S$. -/
@[simp, grind =]
theorem mul_starOp_self (hS : IsRightAmple S) (a : S) : a * hS.starOp a = a :=
  ((greenLStar_idempotent_iff (hS.starOp_isIdempotentElem a)).mp (hS.starOp_greenLStar a)).1

/-- Every idempotent of a right ample semigroup is fixed by `starOp`: $e^* = e$. -/
theorem starOp_of_isIdempotentElem (hS : IsRightAmple S) {e : S} (he : IsIdempotentElem e) :
    hS.starOp e = e := hS.starOp_unique he (GreenLStar.refl e)

/-- Any two `starOp`-images commute: $a^* b^* = b^* a^*$. -/
theorem starOp_mul_starOp_comm (hS : IsRightAmple S) (a b : S) :
    hS.starOp a * hS.starOp b = hS.starOp b * hS.starOp a :=
  hS.1 (hS.starOp_isIdempotentElem a) (hS.starOp_isIdempotentElem b)

/-- The right ample identity: $e a = a (e a)^*$ for every $a \in S$ and $e \in E(S)$. -/
theorem ample_right (hS : IsRightAmple S) (a : S) {e : S} (he : IsIdempotentElem e) :
    e * a = a * hS.starOp (e * a) :=
  hS.2.2 a e he (hS.starOp (e * a)) (hS.starOp_isIdempotentElem (e * a))
    (hS.starOp_greenLStar (e * a))

/-- Right congruence identity for `starOp`: $(a b)^* = (a^* b)^*$. -/
theorem starOp_mul_right (hS : IsRightAmple S) (a b : S) :
    hS.starOp (a * b) = hS.starOp (hS.starOp a * b) :=
  hS.starOp_unique (hS.starOp_isIdempotentElem (hS.starOp a * b))
    (((hS.starOp_greenLStar a).mul_right b).trans (hS.starOp_greenLStar (hS.starOp a * b)))

/-- Equational right ample identity: $b^* a = a (b a)^*$ for all $a, b \in S$. -/
theorem ample_right_starOp (hS : IsRightAmple S) (a b : S) :
    hS.starOp b * a = a * hS.starOp (b * a) := by
  rw [hS.starOp_mul_right b a]
  exact hS.ample_right a (hS.starOp_isIdempotentElem b)

/-- In a right ample semigroup, $b^* = (a b)^*$ if and only if $b = a^* b$. -/
theorem starOp_eq_starOp_mul_iff (hS : IsRightAmple S) (a b : S) :
    hS.starOp b = hS.starOp (a * b) ↔ b = hS.starOp a * b := by
  constructor
  · intro h
    calc b = b * hS.starOp b := (hS.mul_starOp_self b).symm
      _ = b * hS.starOp (a * b) := by rw [h]
      _ = hS.starOp a * b := (hS.ample_right_starOp b a).symm
  · intro h
    conv_lhs => rw [h, ← hS.starOp_mul_right]

/-- Two elements are $\mathcal{L}^*$-related iff their `starOp`-images coincide. -/
theorem greenLStar_iff_starOp_eq (hS : IsRightAmple S) {a b : S} :
    GreenLStar a b ↔ hS.starOp a = hS.starOp b :=
  ⟨fun h ↦ hS.starOp_unique (hS.starOp_isIdempotentElem b) (h.trans (hS.starOp_greenLStar b)),
    fun h ↦ (hS.starOp_greenLStar a).trans (h ▸ (hS.starOp_greenLStar b).symm)⟩

/-- In a right ample semigroup, $a \le_{\mathcal{L}^*} b \iff a^* = a^* b^*$. -/
theorem greenLStarLE_iff_starOp_mul_eq (hS : IsRightAmple S) {a b : S} :
    GreenLStarLE a b ↔ hS.starOp a = hS.starOp a * hS.starOp b := by
  have ha : GreenLStar a (hS.starOp a) := hS.starOp_greenLStar a
  have hb : GreenLStar b (hS.starOp b) := hS.starOp_greenLStar b
  have hle : GreenLStarLE a b ↔ GreenLStarLE (hS.starOp a) (hS.starOp b) :=
    ⟨fun h x y hxy ↦ (ha x y).mp (h x y ((hb x y).mpr hxy)),
      fun h x y hxy ↦ (ha x y).mpr (h x y ((hb x y).mp hxy))⟩
  rw [hle, ← greenLLE_iff_greenLStarLE_of_isIdempotentElem (hS.starOp_isIdempotentElem b)]
  refine ⟨fun h ↦ ((hS.starOp_isIdempotentElem b).mul_eq_left_of_greenLLE h).symm,
    fun h ↦ ⟨(hS.starOp a : WithOne S), by rw [← WithOne.coe_mul, ← h]⟩⟩

/-- On a right ample semigroup, `GreenLStarPoset S` forms a meet semilattice. -/
@[instance_reducible]
noncomputable def semilatticeInfGreenLStarPoset (hS : IsRightAmple S) :
    SemilatticeInf (GreenLStarPoset S) :=
  semilatticeInfOfExistsGLB fun x y ↦ by
    obtain ⟨a, rfl⟩ := greenLStarMk_surjective x
    obtain ⟨b, rfl⟩ := greenLStarMk_surjective y
    refine ⟨greenLStarMk (hS.starOp a * hS.starOp b), ?_⟩
    have ha : greenLStarMk a = greenLStarMk (hS.starOp a) :=
      greenLStarMk_eq_iff.mpr (hS.starOp_greenLStar a)
    have hb : greenLStarMk b = greenLStarMk (hS.starOp b) :=
      greenLStarMk_eq_iff.mpr (hS.starOp_greenLStar b)
    rw [ha, hb]
    exact isGLB_greenLStarMk_mul_of_isIdempotentElem
      (hS.starOp_isIdempotentElem a) (hS.starOp_isIdempotentElem b)
      (hS.starOp_mul_starOp_comm a b)

/-- In a right ample semigroup, $L^*_a \wedge L^*_b = L^*_c \iff c^* = a^* b^*$. -/
theorem greenLStarMk_inf_eq_iff (hS : IsRightAmple S) {a b c : S} :
    @Min.min (GreenLStarPoset S) hS.semilatticeInfGreenLStarPoset.toMin
        (greenLStarMk a) (greenLStarMk b) = greenLStarMk c ↔
      hS.starOp c = hS.starOp a * hS.starOp b := by
  have ha : greenLStarMk a = greenLStarMk (hS.starOp a) :=
    greenLStarMk_eq_iff.mpr (hS.starOp_greenLStar a)
  have hb : greenLStarMk b = greenLStarMk (hS.starOp b) :=
    greenLStarMk_eq_iff.mpr (hS.starOp_greenLStar b)
  rw [@inf_eq_iff_isGLB (GreenLStarPoset S) hS.semilatticeInfGreenLStarPoset, ha, hb]
  have hglb := isGLB_greenLStarMk_mul_of_isIdempotentElem
    (hS.starOp_isIdempotentElem a) (hS.starOp_isIdempotentElem b)
    (hS.starOp_mul_starOp_comm a b)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have heq : greenLStarMk (hS.starOp a * hS.starOp b) = greenLStarMk c :=
      le_antisymm (h.2 hglb.1) (hglb.2 h.1)
    rw [greenLStarMk_eq_iff, hS.greenLStar_iff_starOp_eq,
      hS.starOp_of_isIdempotentElem (hS.mul_isIdempotentElem
        (hS.starOp_isIdempotentElem a) (hS.starOp_isIdempotentElem b))] at heq
    exact heq.symm
  · have heq : greenLStarMk (hS.starOp a * hS.starOp b) = greenLStarMk c := by
      rw [greenLStarMk_eq_iff, hS.greenLStar_iff_starOp_eq,
        hS.starOp_of_isIdempotentElem (hS.mul_isIdempotentElem
          (hS.starOp_isIdempotentElem a) (hS.starOp_isIdempotentElem b)), h]
    rw [← heq]
    exact hglb

end BasicAPI

end IsRightAmple

/-- Quasivariety axioms for a $(2, 1)$-algebra $(S, \cdot, v)$ to be right ample with unary
operation $v = (\cdot)^*$. -/
def IsRightAmpleUnaryOp (S : Type*) [Semigroup S] (v : S → S) : Prop :=
  (∀ a : S, IsIdempotentElem (v a)) ∧ (∀ a : S, a * v a = a) ∧
    (∀ a b : S, v a * v b = v b * v a) ∧ (∀ a b : S, v b * a = a * v (v b * a)) ∧
    (∀ a x y : S, a * x = a * y → v a * x = v a * y)

lemma isRightAmpleUnaryOp_def (S : Type*) [Semigroup S] (v : S → S) :
    IsRightAmpleUnaryOp S v =
      ((∀ a : S, IsIdempotentElem (v a)) ∧ (∀ a : S, a * v a = a) ∧
        (∀ a b : S, v a * v b = v b * v a) ∧ (∀ a b : S, v b * a = a * v (v b * a)) ∧
        (∀ a x y : S, a * x = a * y → v a * x = v a * y)) := rfl

section QuasivarietyAndAmple

variable {S : Type*} [Semigroup S]

@[simp, grind =]
theorem isRightAmpleUnaryOp_iff {v : S → S} :
    IsRightAmpleUnaryOp S v ↔
      (∀ a : S, IsIdempotentElem (v a)) ∧ (∀ a : S, a * v a = a) ∧
        (∀ a b : S, v a * v b = v b * v a) ∧ (∀ a b : S, v b * a = a * v (v b * a)) ∧
        (∀ a x y : S, a * x = a * y → v a * x = v a * y) := Iff.rfl

private lemma isRightAmpleUnaryOp_iff_op {v : S → S} :
    IsRightAmpleUnaryOp S v ↔
      Semigroup.IsLeftAmpleUnaryOp Sᵐᵒᵖ (fun x : Sᵐᵒᵖ ↦ MulOpposite.op (v x.unop)) := by
  simp only [isRightAmpleUnaryOp_iff, Semigroup.isLeftAmpleUnaryOp_iff, isIdempotentElem_op_iff,
    MulOpposite.unop_op]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun a ↦ h1 a.unop, fun a ↦ MulOpposite.unop_injective (h2 a.unop),
      fun a b ↦ MulOpposite.unop_injective (h3 b.unop a.unop),
      fun a b ↦ MulOpposite.unop_injective (h4 a.unop b.unop),
      fun a x y hxy ↦ MulOpposite.unop_injective (h5 a.unop x.unop y.unop
        (congrArg MulOpposite.unop hxy))⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun a ↦ h1 (MulOpposite.op a),
      fun a ↦ congrArg MulOpposite.unop (h2 (MulOpposite.op a)),
      fun a b ↦ congrArg MulOpposite.unop (h3 (MulOpposite.op b) (MulOpposite.op a)),
      fun a b ↦ congrArg MulOpposite.unop (h4 (MulOpposite.op a) (MulOpposite.op b)),
      fun a x y hxy ↦ congrArg MulOpposite.unop (h5 (MulOpposite.op a) (MulOpposite.op x)
        (MulOpposite.op y) (congrArg MulOpposite.op hxy))⟩

/-- Any unary operation satisfying `IsRightAmpleUnaryOp` witnesses `IsRightAmple`. -/
theorem IsRightAmpleUnaryOp.isRightAmple {v : S → S} (hv : IsRightAmpleUnaryOp S v) :
    IsRightAmple S :=
  isRightAmple_iff_isLeftAmple_op.mpr (isRightAmpleUnaryOp_iff_op.mp hv).isLeftAmple

/-- On a right ample semigroup, `hS.starOp` satisfies `IsRightAmpleUnaryOp`. -/
theorem IsRightAmple.isRightAmpleUnaryOp_starOp (hS : IsRightAmple S) :
    IsRightAmpleUnaryOp S hS.starOp :=
  ⟨hS.starOp_isIdempotentElem, hS.mul_starOp_self, hS.starOp_mul_starOp_comm,
    fun a b ↦ hS.ample_right a (hS.starOp_isIdempotentElem b),
    fun a x y hxy ↦ by
      have h2 := (hS.starOp_greenLStar a (x : WithOne S) (y : WithOne S)).mp
        (by rw [← WithOne.coe_mul, ← WithOne.coe_mul, hxy])
      rw [← WithOne.coe_mul, ← WithOne.coe_mul] at h2
      exact WithOne.coe_inj.mp h2⟩

/-- A unary operation satisfying `IsRightAmpleUnaryOp` coincides with `IsRightAmple.starOp`. -/
theorem IsRightAmpleUnaryOp.starOp_eq {v : S → S} (hv : IsRightAmpleUnaryOp S v) (a : S) :
    hv.isRightAmple.starOp a = v a := by
  have hop := isRightAmpleUnaryOp_iff_op.mp hv
  have h1 : Semigroup.GreenRStar (MulOpposite.op a) (hop.isLeftAmple.plus (MulOpposite.op a)) :=
    hop.isLeftAmple.plus_greenRStar (MulOpposite.op a)
  rw [hop.plus_eq (MulOpposite.op a)] at h1
  exact hv.isRightAmple.starOp_unique (hv.1 a) (greenRStar_op_iff_greenLStar.mp h1)

/-- Any subsemigroup of a right ample semigroup closed under `starOp` is right ample. -/
theorem isRightAmple_subsemigroup_of_starOp_mem (hS : IsRightAmple S) (T : Subsemigroup S)
    (hT : ∀ a ∈ T, hS.starOp a ∈ T) : IsRightAmple T :=
  let hU := hS.isRightAmpleUnaryOp_starOp
  IsRightAmpleUnaryOp.isRightAmple (v := fun x : T ↦ ⟨hS.starOp x.1, hT x.1 x.2⟩)
    ⟨fun a ↦ Subtype.ext (hU.1 a.1).eq, fun a ↦ Subtype.ext (hU.2.1 a.1),
      fun a b ↦ Subtype.ext (hU.2.2.1 a.1 b.1), fun a b ↦ Subtype.ext (hU.2.2.2.1 a.1 b.1),
      fun a x y hxy ↦ Subtype.ext (hU.2.2.2.2 a.1 x.1 y.1 (congrArg Subtype.val hxy))⟩

end QuasivarietyAndAmple

section AmpleAndInverse

/-- A semigroup $S$ is *ample* (two-sided ample) if it is both left ample and right ample. -/
def IsAmple (S : Type*) [Semigroup S] : Prop := Semigroup.IsLeftAmple S ∧ IsRightAmple S

lemma isAmple_def (S : Type*) [Semigroup S] :
    IsAmple S = (Semigroup.IsLeftAmple S ∧ IsRightAmple S) := rfl

@[simp, grind =]
theorem isAmple_iff {S : Type*} [Semigroup S] :
    IsAmple S ↔ Semigroup.IsLeftAmple S ∧ IsRightAmple S := Iff.rfl

private lemma isRightAmpleUnaryOp_star_mul (Q : Type*) [InverseSemigroup Q] :
    IsRightAmpleUnaryOp Q (fun a ↦ star a * a) := by
  refine ⟨fun a ↦ InverseSemigroup.star_mul_self_mem_idempotents a,
    fun a ↦ by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self],
    fun a b ↦ InverseSemigroup.comm_of_idempotent
      (InverseSemigroup.star_mul_self_mem_idempotents a)
      (InverseSemigroup.star_mul_self_mem_idempotents b),
    fun a b ↦ ?_, fun a x y hxy ↦ by rw [mul_assoc, hxy, ← mul_assoc]⟩
  have hb := InverseSemigroup.star_mul_self_mem_idempotents b
  calc (star b * b) * a = (star b * b) * (a * star a * a) := by
        rw [InverseSemigroup.mul_star_mul_self a]
    _ = ((star b * b) * (a * star a)) * a := by simp only [mul_assoc]
    _ = a * star a * ((star b * b) * (star b * b)) * a := by
        rw [InverseSemigroup.comm_of_idempotent hb
          (InverseSemigroup.mul_star_self_mem_idempotents a),
          InverseSemigroup.mem_idempotents_iff.mp hb]
    _ = a * (star ((star b * b) * a) * ((star b * b) * a)) := by
        rw [star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents hb]
        simp only [mul_assoc]

/-- Every inverse semigroup is right ample. -/
theorem isRightAmple_of_inverseSemigroup (Q : Type*) [InverseSemigroup Q] : IsRightAmple Q :=
  (isRightAmpleUnaryOp_star_mul Q).isRightAmple

/-- In an inverse semigroup, the canonical right ample unary operation is
$a^* = \mathrm{star}(a) a$. -/
@[simp, grind =]
theorem starOp_eq_star_mul_of_inverseSemigroup {Q : Type*} [InverseSemigroup Q] (a : Q) :
    (isRightAmple_of_inverseSemigroup Q).starOp a = star a * a :=
  (isRightAmpleUnaryOp_star_mul Q).starOp_eq a

/-- Any subsemigroup of an inverse semigroup closed under $a \mapsto a^* a$ is right ample. -/
theorem isRightAmple_subsemigroup_of_star_mul_mem {Q : Type*} [InverseSemigroup Q]
    (T : Subsemigroup Q) (hT : ∀ a ∈ T, star a * a ∈ T) : IsRightAmple T :=
  isRightAmple_subsemigroup_of_starOp_mem (isRightAmple_of_inverseSemigroup Q) T fun a ha ↦ by
    rw [starOp_eq_star_mul_of_inverseSemigroup]
    exact hT a ha

/-- Any subsemigroup of an inverse semigroup closed under $a \mapsto a a^*$ and $a \mapsto a^* a$
is ample. -/
theorem isAmple_subsemigroup_of_mul_star_mem_of_star_mul_mem {Q : Type*} [InverseSemigroup Q]
    (T : Subsemigroup Q) (hp : ∀ a ∈ T, a * star a ∈ T) (hs : ∀ a ∈ T, star a * a ∈ T) :
    IsAmple T :=
  ⟨InverseSemigroup.isLeftAmple_subsemigroup_of_mul_star_mem T hp,
    isRightAmple_subsemigroup_of_star_mul_mem T hs⟩

end AmpleAndInverse

end RightAmpleAndAmple

end Papers.arxiv_2205_01405
