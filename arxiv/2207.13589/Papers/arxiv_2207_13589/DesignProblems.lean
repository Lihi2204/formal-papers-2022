module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Censi, Emilio Frazzoli, Jonathan Lorand, and Gioele Zardini,
"Categorification of Negative Information using Enrichment",
arXiv:2207.13589 (EPTCS 380, 2023, pp. 22-40, doi:10.4204/EPTCS.380.2),
https://arxiv.org/abs/2207.13589.
Original paper copyright (c) 2022-2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Category.PartOrd
public import Papers.arxiv_2207_13589.Nategory

/-!
# The Nategory of Design Problems

This module formalizes the co-design category `DP` of design problems (feasibility relations /
Boolean profunctors between partially ordered sets), its exact and action-compatible nategory
structure `dpNategory` whose norphisms are nesign problems (infeasibility relations), the
concrete pears-CHF-raisins co-design example, and the conservation norphism schema inducing
opposite-direction impossibility relations from arbitrary design problems.

## Main declarations

- `Papers.arxiv_2207_13589.DesignProblems.DP`, `DP.of`: objects of the category of design
  problems (partially ordered sets wrapping `PartOrd`).
- `Papers.arxiv_2207_13589.DesignProblems.DesignProblem`, `idDP`, `compDP`, `instCategoryDP`:
  design problems `OrderDual F × R →o Bool`, identity and sequential composition, and the category
  structure on `DP`.
- `Papers.arxiv_2207_13589.DesignProblems.NesignProblem`, `dpIncompat`, `dpNcompLeft`,
  `dpNcompRight`, `dpIncompat_dpNcompLeft_iff`, `dpIncompat_dpNcompRight_iff`, `dpNategory`,
  `isExact_dpNategory`, `isActionCompatible_dpNategory`: nesign problems
  `F × OrderDual R →o Bool`, incompatibility, catalyst compositions, exactness of catalyst
  compositions, the nategory structure on `DP`, and proofs of exactness and action compatibility.
- `Papers.arxiv_2207_13589.DesignProblems.Pears`, `CHF`, `Raisins`, `raisinsDP`, `pearsNP`,
  `pears_raisins_infeasible_general`, `pears_raisins_eval`: the concrete pears-CHF-raisins
  catalyst composition example.
- `Papers.arxiv_2207_13589.DesignProblems.strictIncreaseNP`, `strictIncreaseNP_compatible_id`,
  `ncompRight_strictIncreaseNP_apply_eq_true`, `ncompLeft_strictIncreaseNP_apply_eq_true`: the
  strictly-more impossibility norphism schema and the two opposite-direction nesign problems
  induced by any design problem.

## Source correspondence

All references are to `arXiv:2207.13589`:

- `55-dp-example.tex`: , , ,
  , , ,
  , .

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_13589.DesignProblems

open CategoryTheory

universe u

section CategoryDP

/-- Objects of the category `DP` of design problems: partially ordered sets (`PartOrd.{u}`). -/
structure DP : Type (u + 1) where
  /-- The underlying `PartOrd` object. -/
  toPartOrd : PartOrd.{u}

namespace DP

/-- Constructs an object of `DP` from a type equipped with a `PartialOrder`. -/
abbrev of (α : Type u) [PartialOrder α] : DP.{u} := ⟨PartOrd.of α⟩

/-- Coercion from an object of `DP` to its underlying carrier type. -/
instance instCoeSort : CoeSort DP.{u} (Type u) := ⟨fun P ↦ P.toPartOrd.carrier⟩

/-- The partial order on the underlying carrier of an object of `DP`. -/
instance instPartialOrder (P : DP.{u}) : PartialOrder P := P.toPartOrd.str

theorem coe_of (α : Type u) [PartialOrder α] : (DP.of α : Type u) = α := rfl

end DP

/-- A *design problem* (feasibility relation / Boolean profunctor) from a functionality poset `F`
to a resource poset `R` is a monotone map `OrderDual F × R →o Bool`. -/
abbrev DesignProblem (F R : Type u) [PartialOrder F] [PartialOrder R] : Type u :=
  OrderDual F × R →o Bool

/-- The identity design problem on a poset `P`, where `(f*, r)` is feasible if and only if
`f ≤ r`. -/
noncomputable def idDP (P : Type u) [PartialOrder P] : DesignProblem P P where
  toFun x := by
    classical
    exact decide (OrderDual.ofDual x.1 ≤ x.2)
  monotone' := by
    rintro ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ ⟨hf, hr⟩
    classical
    change decide (OrderDual.ofDual f₁ ≤ r₁) ≤ decide (OrderDual.ofDual f₂ ≤ r₂)
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    intro h
    exact le_trans hf (le_trans h hr)

/-- Sequential composition of design problems `d : DesignProblem P Q` and `e : DesignProblem Q R`:
`(f*, r)` is feasible if and only if there exists `q : Q` such that `d (f*, q) = true` and
`e (q*, r) = true`. -/
noncomputable def compDP {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (d : DesignProblem P Q) (e : DesignProblem Q R) : DesignProblem P R where
  toFun x := by
    classical
    exact decide (∃ q : Q, d (x.1, q) = true ∧ e (OrderDual.toDual q, x.2) = true)
  monotone' := by
    rintro ⟨f₁, r₁⟩ ⟨f₂, r₂⟩ ⟨hf, hr⟩
    classical
    change decide (∃ q : Q, d (f₁, q) = true ∧ e (OrderDual.toDual q, r₁) = true) ≤
      decide (∃ q : Q, d (f₂, q) = true ∧ e (OrderDual.toDual q, r₂) = true)
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    rintro ⟨q, hd, he⟩
    refine ⟨q, ?_, ?_⟩
    · exact Bool.le_iff_imp.mp (d.monotone (Prod.mk_le_mk.mpr ⟨hf, le_rfl⟩)) hd
    · exact Bool.le_iff_imp.mp (e.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hr⟩)) he

@[simp]
theorem idDP_apply_eq_true {P : Type u} [PartialOrder P] (f : OrderDual P) (r : P) :
    idDP P (f, r) = true ↔ OrderDual.ofDual f ≤ r := by
  classical
  simp [idDP]

@[simp]
theorem compDP_apply_eq_true {P Q R : Type u} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
    (d : DesignProblem P Q) (e : DesignProblem Q R) (f : OrderDual P) (r : R) :
    compDP d e (f, r) = true ↔ ∃ q : Q, d (f, q) = true ∧ e (OrderDual.toDual q, r) = true := by
  classical
  simp [compDP]

/-- The category `DP` of design problems: objects are posets (`DP.{u}`), morphisms `P ⟶ Q` are
design problems `DesignProblem P Q`, identities are `idDP`, and composition is `compDP`. -/
noncomputable instance instCategoryDP : Category.{u, u + 1} DP.{u} where
  Hom P Q := DesignProblem P Q
  id P := idDP P
  comp d e := compDP d e
  id_comp d := by
    ext ⟨f, r⟩
    apply Bool.eq_iff_iff.mpr
    simp only [compDP_apply_eq_true, idDP_apply_eq_true]
    constructor
    · rintro ⟨q, hfq, hqr⟩
      exact Bool.le_iff_imp.mp (d.monotone (Prod.mk_le_mk.mpr ⟨hfq, le_rfl⟩)) hqr
    · intro hfr
      exact ⟨OrderDual.ofDual f, le_rfl, hfr⟩
  comp_id d := by
    ext ⟨f, r⟩
    apply Bool.eq_iff_iff.mpr
    simp only [compDP_apply_eq_true, idDP_apply_eq_true, OrderDual.ofDual_toDual]
    constructor
    · rintro ⟨q, hfq, hqr⟩
      exact Bool.le_iff_imp.mp (d.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hqr⟩)) hfq
    · intro hfr
      exact ⟨r, hfr, le_rfl⟩
  assoc d e g := by
    ext ⟨f, r⟩
    apply Bool.eq_iff_iff.mpr
    simp only [compDP_apply_eq_true]
    constructor
    · rintro ⟨s, ⟨q, hd, he⟩, hg⟩
      exact ⟨q, hd, s, he, hg⟩
    · rintro ⟨q, hd, s, he, hg⟩
      exact ⟨s, ⟨q, hd, he⟩, hg⟩

/-- `FunLike` instance enabling direct function application `d (f, r)` on morphisms `d : P ⟶ Q`
in `DP`. -/
instance instFunLikeHomDP {P Q : DP.{u}} : FunLike (P ⟶ Q) (OrderDual P × Q) Bool :=
  inferInstanceAs (FunLike (DesignProblem P Q) (OrderDual P × Q) Bool)

/-- `OrderHomClass` instance on morphisms `P ⟶ Q` in `DP`. -/
instance instOrderHomClassHomDP {P Q : DP.{u}} :
    OrderHomClass (P ⟶ Q) (OrderDual P × Q) Bool :=
  inferInstanceAs (OrderHomClass (DesignProblem P Q) (OrderDual P × Q) Bool)

@[simp]
theorem id_apply_eq_true {P : DP.{u}} (f : OrderDual P) (r : P) :
    (𝟙 P : P ⟶ P) (f, r) = true ↔ OrderDual.ofDual f ≤ r :=
  idDP_apply_eq_true f r

@[simp]
theorem comp_apply_eq_true {P Q R : DP.{u}} (d : P ⟶ Q) (e : Q ⟶ R)
    (f : OrderDual P) (r : R) :
    (d ≫ e) (f, r) = true ↔ ∃ q : Q, d (f, q) = true ∧ e (OrderDual.toDual q, r) = true :=
  compDP_apply_eq_true d e f r

/-- Extensionality for morphisms in `DP` in terms of pointwise Boolean equality. -/
@[ext]
theorem hom_ext_apply {P Q : DP.{u}} {d₁ d₂ : P ⟶ Q}
    (h : ∀ x : OrderDual P × Q, d₁ x = d₂ x) : d₁ = d₂ :=
  OrderHom.ext _ _ (funext h)

/-- Two morphisms in `DP` are equal if and only if they declare the same functionality-resource
pairs feasible. -/
theorem hom_ext_iff {P Q : DP.{u}} {d₁ d₂ : P ⟶ Q} :
    d₁ = d₂ ↔
      ∀ (f : P) (r : Q),
        d₁ (OrderDual.toDual f, r) = true ↔ d₂ (OrderDual.toDual f, r) = true := by
  constructor
  · rintro rfl f r
    rfl
  · intro h
    ext ⟨f, r⟩
    exact Bool.eq_iff_iff.mpr (h (OrderDual.ofDual f) r)

/-- Extensionality for morphisms in `DP` in terms of pointwise feasibility. -/
theorem hom_ext {P Q : DP.{u}} {d₁ d₂ : P ⟶ Q}
    (h : ∀ (f : P) (r : Q),
      d₁ (OrderDual.toDual f, r) = true ↔ d₂ (OrderDual.toDual f, r) = true) :
    d₁ = d₂ :=
  hom_ext_iff.mpr h

end CategoryDP

section NategoryDP

/-- A *nesign problem* (infeasibility relation) from a functionality poset `F` to a resource poset
`R` is a monotone map `F × OrderDual R →o Bool`, where `n (f, OrderDual.toDual r) = true` means
that it is infeasible to obtain functionality `f` from resources `r`. -/
abbrev NesignProblem (F R : Type u) [PartialOrder F] [PartialOrder R] : Type u :=
  F × OrderDual R →o Bool

/-- Incompatibility between a nesign problem `n` and a design problem `d` between the same posets:
there exists a pair `(f, r)` declared feasible by `d` and infeasible by `n`. -/
def dpIncompat {F R : Type u} [PartialOrder F] [PartialOrder R]
    (n : NesignProblem F R) (d : DesignProblem F R) : Prop :=
  ∃ (f : F) (r : R), d (OrderDual.toDual f, r) = true ∧ n (f, OrderDual.toDual r) = true

theorem dpIncompat_def {F R : Type u} [PartialOrder F] [PartialOrder R]
    (n : NesignProblem F R) (d : DesignProblem F R) :
    dpIncompat n d ↔
      ∃ (f : F) (r : R), d (OrderDual.toDual f, r) = true ∧ n (f, OrderDual.toDual r) = true :=
  Iff.rfl

/-- Same-source (left) catalyst composition of a design problem `d : DesignProblem A B` and a
nesign problem `n : NesignProblem A C`, yielding a nesign problem `NesignProblem B C`. -/
noncomputable def dpNcompLeft {A B C : Type u} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (d : DesignProblem A B) (n : NesignProblem A C) : NesignProblem B C where
  toFun x := by
    classical
    exact decide (∃ a : A, d (OrderDual.toDual a, x.1) = true ∧ n (a, x.2) = true)
  monotone' := by
    rintro ⟨b₁, c₁⟩ ⟨b₂, c₂⟩ ⟨hb, hc⟩
    classical
    change decide (∃ a : A, d (OrderDual.toDual a, b₁) = true ∧ n (a, c₁) = true) ≤
      decide (∃ a : A, d (OrderDual.toDual a, b₂) = true ∧ n (a, c₂) = true)
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    rintro ⟨a, hd, hn⟩
    refine ⟨a, ?_, ?_⟩
    · exact Bool.le_iff_imp.mp (d.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hb⟩)) hd
    · exact Bool.le_iff_imp.mp (n.monotone (Prod.mk_le_mk.mpr ⟨le_rfl, hc⟩)) hn

/-- Same-target (right) catalyst composition of a nesign problem `n : NesignProblem A C` and a
design problem `d : DesignProblem B C`, yielding a nesign problem `NesignProblem A B`. -/
noncomputable def dpNcompRight {A B C : Type u} [PartialOrder A] [PartialOrder B] [PartialOrder C]
    (n : NesignProblem A C) (d : DesignProblem B C) : NesignProblem A B where
  toFun x := by
    classical
    exact decide (∃ c : C, n (x.1, OrderDual.toDual c) = true ∧ d (x.2, c) = true)
  monotone' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨ha, hb⟩
    classical
    change decide (∃ c : C, n (a₁, OrderDual.toDual c) = true ∧ d (b₁, c) = true) ≤
      decide (∃ c : C, n (a₂, OrderDual.toDual c) = true ∧ d (b₂, c) = true)
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    rintro ⟨c, hn, hd⟩
    refine ⟨c, ?_, ?_⟩
    · exact Bool.le_iff_imp.mp (n.monotone (Prod.mk_le_mk.mpr ⟨ha, le_rfl⟩)) hn
    · exact Bool.le_iff_imp.mp (d.monotone (Prod.mk_le_mk.mpr ⟨hb, le_rfl⟩)) hd

@[simp]
theorem dpNcompLeft_apply_eq_true {A B C : Type u} [PartialOrder A] [PartialOrder B]
    [PartialOrder C] (d : DesignProblem A B) (n : NesignProblem A C)
    (b : B) (c : OrderDual C) :
    dpNcompLeft d n (b, c) = true ↔
      ∃ a : A, d (OrderDual.toDual a, b) = true ∧ n (a, c) = true := by
  classical
  simp [dpNcompLeft]

@[simp]
theorem dpNcompRight_apply_eq_true {A B C : Type u} [PartialOrder A] [PartialOrder B]
    [PartialOrder C] (n : NesignProblem A C) (d : DesignProblem B C)
    (a : A) (b : OrderDual B) :
    dpNcompRight n d (a, b) = true ↔
      ∃ c : C, n (a, OrderDual.toDual c) = true ∧ d (b, c) = true := by
  classical
  simp [dpNcompRight]

/-- Left catalyst composition of design and nesign problems is exact with respect to
`dpIncompat`. -/
theorem dpIncompat_dpNcompLeft_iff {A B C : DP.{u}} (d : A ⟶ B) (e : B ⟶ C)
    (n : NesignProblem A C) :
    dpIncompat (dpNcompLeft d n) e ↔ dpIncompat n (d ≫ e) := by
  constructor
  · rintro ⟨b, c, he, hleft⟩
    rw [dpNcompLeft_apply_eq_true] at hleft
    rcases hleft with ⟨a, hd, hn⟩
    refine ⟨a, c, ?_, hn⟩
    rw [comp_apply_eq_true]
    exact ⟨b, hd, he⟩
  · rintro ⟨a, c, hde, hn⟩
    rw [comp_apply_eq_true] at hde
    rcases hde with ⟨b, hd, he⟩
    refine ⟨b, c, he, ?_⟩
    rw [dpNcompLeft_apply_eq_true]
    exact ⟨a, hd, hn⟩

/-- Right catalyst composition of design and nesign problems is exact with respect to
`dpIncompat`. -/
theorem dpIncompat_dpNcompRight_iff {A B C : DP.{u}} (d : A ⟶ B) (e : B ⟶ C)
    (n : NesignProblem A C) :
    dpIncompat (dpNcompRight n e) d ↔ dpIncompat n (d ≫ e) := by
  constructor
  · rintro ⟨a, b, hd, hright⟩
    rw [dpNcompRight_apply_eq_true] at hright
    rcases hright with ⟨c, hn, he⟩
    refine ⟨a, c, ?_, hn⟩
    rw [comp_apply_eq_true]
    exact ⟨b, hd, he⟩
  · rintro ⟨a, c, hde, hn⟩
    rw [comp_apply_eq_true] at hde
    rcases hde with ⟨b, hd, he⟩
    refine ⟨a, b, hd, ?_⟩
    rw [dpNcompRight_apply_eq_true]
    exact ⟨c, hn, he⟩

/-- The nategory structure on `DP`: norphisms `P ↛ Q` are nesign problems `NesignProblem P Q`,
incompatibility is `dpIncompat`, and left/right catalyst compositions are `dpNcompLeft` and
`dpNcompRight`. -/
noncomputable def dpNategory : Nategory DP.{u} :=
  Nategory.ofProp
    (fun P Q : DP.{u} ↦ NesignProblem P Q)
    (fun {P Q : DP.{u}} (n : NesignProblem P Q) (d : P ⟶ Q) ↦ dpIncompat n d)
    (fun {A B C : DP.{u}} (d : A ⟶ B) (n : NesignProblem A C) ↦ dpNcompLeft d n)
    (fun {A B C : DP.{u}} (n : NesignProblem A C) (d : B ⟶ C) ↦ dpNcompRight n d)
    (fun d e n ↦ (dpIncompat_dpNcompLeft_iff d e n).mp)
    (fun d e n ↦ (dpIncompat_dpNcompRight_iff d e n).mp)

/-- `FunLike` instance enabling direct function application `n (f, r*)` on norphisms
`n : dpNategory.Nom P Q`. -/
instance instFunLikeNomDP {P Q : DP.{u}} :
    FunLike (dpNategory.Nom P Q) (P × OrderDual Q) Bool :=
  inferInstanceAs (FunLike (NesignProblem P Q) (P × OrderDual Q) Bool)

/-- `OrderHomClass` instance on norphisms `dpNategory.Nom P Q`. -/
instance instOrderHomClassNomDP {P Q : DP.{u}} :
    OrderHomClass (dpNategory.Nom P Q) (P × OrderDual Q) Bool :=
  inferInstanceAs (OrderHomClass (NesignProblem P Q) (P × OrderDual Q) Bool)

/-- Extensionality for norphisms in `dpNategory` in terms of pointwise Boolean equality. -/
@[ext]
theorem nom_ext_apply {P Q : DP.{u}} {n₁ n₂ : dpNategory.Nom P Q}
    (h : ∀ x : P × OrderDual Q, n₁ x = n₂ x) : n₁ = n₂ :=
  OrderHom.ext _ _ (funext h)

@[simp]
theorem dpNategory_Nom (P Q : DP.{u}) :
    dpNategory.Nom P Q = NesignProblem P Q := rfl

@[simp]
theorem dpNategory_incompat_eq_true {P Q : DP.{u}} (n : dpNategory.Nom P Q) (d : P ⟶ Q) :
    dpNategory.incompat n d = true ↔
      ∃ (f : P) (r : Q), d (OrderDual.toDual f, r) = true ∧ n (f, OrderDual.toDual r) = true :=
  Nategory.ofProp_incompat_eq_true
    (fun P Q : DP.{u} ↦ NesignProblem P Q)
    (fun {P Q : DP.{u}} (n : NesignProblem P Q) (d : P ⟶ Q) ↦ dpIncompat n d)
    (fun {A B C : DP.{u}} (d : A ⟶ B) (n : NesignProblem A C) ↦ dpNcompLeft d n)
    (fun {A B C : DP.{u}} (n : NesignProblem A C) (d : B ⟶ C) ↦ dpNcompRight n d)
    (fun d e n ↦ (dpIncompat_dpNcompLeft_iff d e n).mp)
    (fun d e n ↦ (dpIncompat_dpNcompRight_iff d e n).mp)
    n d

@[simp]
theorem dpNategory_ncompLeft_apply_eq_true {A B C : DP.{u}} (d : A ⟶ B) (n : dpNategory.Nom A C)
    (b : B) (c : OrderDual C) :
    (dpNategory.ncompLeft d n) (b, c) = true ↔
      ∃ a : A, d (OrderDual.toDual a, b) = true ∧ n (a, c) = true :=
  dpNcompLeft_apply_eq_true d n b c

@[simp]
theorem dpNategory_ncompRight_apply_eq_true {A B C : DP.{u}} (n : dpNategory.Nom A C) (d : B ⟶ C)
    (a : A) (b : OrderDual B) :
    (dpNategory.ncompRight n d) (a, b) = true ↔
      ∃ c : C, n (a, OrderDual.toDual c) = true ∧ d (b, c) = true :=
  dpNcompRight_apply_eq_true n d a b

/-- The design-problem nategory `dpNategory` is exact. -/
theorem isExact_dpNategory : dpNategory.{u}.IsExact := by
  rw [Nategory.isExact_iff]
  constructor
  · intro A B C d e n h
    rw [dpNategory_incompat_eq_true] at h ⊢
    rcases h with ⟨a, c, hde, hn⟩
    rw [comp_apply_eq_true] at hde
    rcases hde with ⟨b, hd, he⟩
    refine ⟨b, c, he, ?_⟩
    rw [dpNategory_ncompLeft_apply_eq_true]
    exact ⟨a, hd, hn⟩
  · intro A B C d e n h
    rw [dpNategory_incompat_eq_true] at h ⊢
    rcases h with ⟨a, c, hde, hn⟩
    rw [comp_apply_eq_true] at hde
    rcases hde with ⟨b, hd, he⟩
    refine ⟨a, b, hd, ?_⟩
    rw [dpNategory_ncompRight_apply_eq_true]
    exact ⟨c, hn, he⟩

/-- The design-problem nategory `dpNategory` satisfies all five action-compatibility laws. -/
theorem isActionCompatible_dpNategory : dpNategory.{u}.IsActionCompatible where
  ncompLeft_id n := by
    ext ⟨b, c⟩
    apply Bool.eq_iff_iff.mpr
    simp only [dpNategory_ncompLeft_apply_eq_true, id_apply_eq_true, OrderDual.ofDual_toDual]
    constructor
    · rintro ⟨a, hab, hn⟩
      exact Bool.le_iff_imp.mp (OrderHomClass.mono n (Prod.mk_le_mk.mpr ⟨hab, le_rfl⟩)) hn
    · intro hn
      exact ⟨b, le_rfl, hn⟩
  ncompRight_id n := by
    ext ⟨a, b⟩
    apply Bool.eq_iff_iff.mpr
    simp only [dpNategory_ncompRight_apply_eq_true, id_apply_eq_true]
    constructor
    · rintro ⟨c, hn, hbc⟩
      exact Bool.le_iff_imp.mp (OrderHomClass.mono n (Prod.mk_le_mk.mpr ⟨le_rfl, hbc⟩)) hn
    · intro hn
      exact ⟨OrderDual.ofDual b, hn, le_rfl⟩
  ncompLeft_comp f g n := by
    ext ⟨x, z⟩
    apply Bool.eq_iff_iff.mpr
    simp only [dpNategory_ncompLeft_apply_eq_true, comp_apply_eq_true]
    constructor
    · rintro ⟨a, ⟨b, hf, hg⟩, hn⟩
      exact ⟨b, hg, a, hf, hn⟩
    · rintro ⟨b, hg, a, hf, hn⟩
      exact ⟨a, ⟨b, hf, hg⟩, hn⟩
  ncompRight_comp g h n := by
    ext ⟨x, z⟩
    apply Bool.eq_iff_iff.mpr
    simp only [dpNategory_ncompRight_apply_eq_true, comp_apply_eq_true]
    constructor
    · rintro ⟨d, hn, c, hg, hh⟩
      exact ⟨c, ⟨d, hn, hh⟩, hg⟩
    · rintro ⟨c, ⟨d, hn, hh⟩, hg⟩
      exact ⟨d, hn, c, hg, hh⟩
  ncompLeft_ncompRight_comm f h n := by
    ext ⟨x, z⟩
    apply Bool.eq_iff_iff.mpr
    simp only [dpNategory_ncompLeft_apply_eq_true, dpNategory_ncompRight_apply_eq_true]
    constructor
    · rintro ⟨a, hf, d, hn, hh⟩
      exact ⟨d, ⟨a, hf, hn⟩, hh⟩
    · rintro ⟨d, ⟨a, hf, hn⟩, hh⟩
      exact ⟨a, hf, d, hn, hh⟩

end NategoryDP

section PearsRaisinsExample

/-- Poset of quantities of pears in kilograms (`⟨ℕ, ≤⟩`). -/
abbrev Pears : DP.{0} := DP.of ℕ

/-- Poset of monetary amounts in Swiss francs (`⟨ℝ≥0, ≤⟩`). -/
abbrev CHF : DP.{0} := DP.of NNReal

/-- Poset of quantities of raisins in kilograms (`⟨ℕ, ≤⟩`). -/
abbrev Raisins : DP.{0} := DP.of ℕ

/-- Design problem expressing that raisins can be bought at `10` CHF/kg or more:
`raisinsDP (r*, q) = true` iff `(r : ℝ) * 10 ≤ (q : ℝ)`. -/
noncomputable def raisinsDP : Raisins ⟶ CHF where
  toFun x := by
    classical
    exact decide (((OrderDual.ofDual x.1 : ℕ) : ℝ) * 10 ≤ ((x.2 : NNReal) : ℝ))
  monotone' := by
    rintro ⟨r₁, q₁⟩ ⟨r₂, q₂⟩ ⟨hr, hq⟩
    classical
    change decide (((OrderDual.ofDual r₁ : ℕ) : ℝ) * 10 ≤ ((q₁ : NNReal) : ℝ)) ≤
      decide (((OrderDual.ofDual r₂ : ℕ) : ℝ) * 10 ≤ ((q₂ : NNReal) : ℝ))
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    intro h
    have hr' : ((OrderDual.ofDual r₂ : ℕ) : ℝ) ≤ ((OrderDual.ofDual r₁ : ℕ) : ℝ) :=
      Nat.cast_le.mpr hr
    have hq' : ((q₁ : NNReal) : ℝ) ≤ ((q₂ : NNReal) : ℝ) := hq
    exact le_trans (mul_le_mul_of_nonneg_right hr' (by norm_num)) (le_trans h hq')

/-- Nesign problem expressing that pears can never be bought at less than `5` CHF/kg:
`pearsNP (p, q*) = true` iff `(p : ℝ) * 5 > (q : ℝ)`. -/
noncomputable def pearsNP : dpNategory.Nom Pears CHF where
  toFun x := by
    classical
    exact decide (((x.1 : ℕ) : ℝ) * 5 > ((OrderDual.ofDual x.2 : NNReal) : ℝ))
  monotone' := by
    rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ ⟨hp, hq⟩
    classical
    change decide (((p₁ : ℕ) : ℝ) * 5 > ((OrderDual.ofDual q₁ : NNReal) : ℝ)) ≤
      decide (((p₂ : ℕ) : ℝ) * 5 > ((OrderDual.ofDual q₂ : NNReal) : ℝ))
    rw [Bool.le_iff_imp]
    simp only [decide_eq_true_eq]
    intro h
    have hp' : ((p₁ : ℕ) : ℝ) ≤ ((p₂ : ℕ) : ℝ) := Nat.cast_le.mpr hp
    have hq' : ((OrderDual.ofDual q₂ : NNReal) : ℝ) ≤ ((OrderDual.ofDual q₁ : NNReal) : ℝ) := hq
    exact lt_of_le_of_lt hq' (lt_of_lt_of_le h (mul_le_mul_of_nonneg_right hp' (by norm_num)))

@[simp]
theorem raisinsDP_apply_eq_true (r : OrderDual Raisins) (q : CHF) :
    raisinsDP (r, q) = true ↔ ((OrderDual.ofDual r : ℕ) : ℝ) * 10 ≤ ((q : NNReal) : ℝ) := by
  classical
  change decide (((OrderDual.ofDual r : ℕ) : ℝ) * 10 ≤ ((q : NNReal) : ℝ)) = true ↔ _
  simp

@[simp]
theorem pearsNP_apply_eq_true (p : Pears) (q : OrderDual CHF) :
    pearsNP (p, q) = true ↔ ((OrderDual.ofDual q : NNReal) : ℝ) < ((p : ℕ) : ℝ) * 5 := by
  classical
  change decide (((p : ℕ) : ℝ) * 5 > ((OrderDual.ofDual q : NNReal) : ℝ)) = true ↔ _
  simp

/-- General infeasibility characterization for the right catalyst composition of `pearsNP` and
`raisinsDP`: obtaining `p` kg of pears from `r` kg of raisins is declared infeasible if and only
if `(r : ℝ) * 10 < (p : ℝ) * 5`. -/
theorem pears_raisins_infeasible_general (p r : ℕ) :
    (dpNategory.ncompRight pearsNP raisinsDP)
      ((p : Pears), OrderDual.toDual (r : Raisins)) = true ↔
      (r : ℝ) * 10 < (p : ℝ) * 5 := by
  rw [dpNategory_ncompRight_apply_eq_true]
  constructor
  · rintro ⟨q, hqp, hrq⟩
    rw [pearsNP_apply_eq_true, OrderDual.ofDual_toDual] at hqp
    rw [raisinsDP_apply_eq_true, OrderDual.ofDual_toDual] at hrq
    exact lt_of_le_of_lt hrq hqp
  · intro hrp
    refine ⟨((r : NNReal) * 10 : CHF), ?_, ?_⟩
    · rw [pearsNP_apply_eq_true, OrderDual.ofDual_toDual]
      simpa using hrp
    · rw [raisinsDP_apply_eq_true, OrderDual.ofDual_toDual]
      simp

/-- Point evaluation in the pears-CHF-raisins example: it is infeasible to obtain `10` kg of pears
from `4` kg of raisins (witnessed by `40` CHF). -/
theorem pears_raisins_eval :
    (dpNategory.ncompRight pearsNP raisinsDP)
      ((10 : Pears), OrderDual.toDual (4 : Raisins)) = true := by
  rw [dpNategory_ncompRight_apply_eq_true]
  refine ⟨((40 : NNReal) : CHF), ?_, ?_⟩
  · rw [pearsNP_apply_eq_true, OrderDual.ofDual_toDual]
    norm_num
  · rw [raisinsDP_apply_eq_true, OrderDual.ofDual_toDual]
    norm_num

end PearsRaisinsExample

section NorphismSchema

/-- The conservation (strictly-more impossibility) nesign problem on a poset `P`:
`strictIncreaseNP P (y, x*) = true` if and only if `x < y`, encoding that no design can produce
strictly more of the same resource than one started with. -/
noncomputable def strictIncreaseNP (P : DP.{u}) : dpNategory.Nom P P :=
  show NesignProblem P P from
  { toFun := fun z ↦ by
      classical
      exact decide (OrderDual.ofDual z.2 < z.1)
    monotone' := by
      rintro ⟨y₁, x₁⟩ ⟨y₂, x₂⟩ ⟨hy, hx⟩
      classical
      change decide (OrderDual.ofDual x₁ < y₁) ≤ decide (OrderDual.ofDual x₂ < y₂)
      rw [Bool.le_iff_imp]
      simp only [decide_eq_true_eq]
      intro h
      exact lt_of_le_of_lt hx (lt_of_lt_of_le h hy) }

@[simp]
theorem strictIncreaseNP_apply_eq_true (P : DP.{u}) (y : P) (x : OrderDual P) :
    strictIncreaseNP P (y, x) = true ↔ OrderDual.ofDual x < y := by
  classical
  change decide (OrderDual.ofDual x < y) = true ↔ _
  simp

/-- The conservation nesign problem `strictIncreaseNP P` is compatible with the identity design
problem `𝟙 P`. -/
theorem strictIncreaseNP_compatible_id (P : DP.{u}) :
    dpNategory.incompat (strictIncreaseNP P) (𝟙 P) = false := by
  rw [Bool.eq_false_iff]
  intro h
  rw [dpNategory_incompat_eq_true] at h
  rcases h with ⟨x, y, hle, hlt⟩
  rw [id_apply_eq_true (P := P), OrderDual.ofDual_toDual] at hle
  rw [strictIncreaseNP_apply_eq_true P, OrderDual.ofDual_toDual] at hlt
  exact not_lt_of_ge hle hlt

/-- Right catalyst composition of `strictIncreaseNP R` with a design problem `d : F ⟶ R` induces
an opposite-direction nesign problem `R ↛ F`: obtaining `r` from `f` is infeasible whenever `f`
can already be obtained from some strictly smaller resource `r' < r`. -/
theorem ncompRight_strictIncreaseNP_apply_eq_true {F R : DP.{u}} (d : F ⟶ R) (r : R) (f : F) :
    (dpNategory.ncompRight (strictIncreaseNP R) d) (r, OrderDual.toDual f) = true ↔
      ∃ r' : R, r' < r ∧ d (OrderDual.toDual f, r') = true := by
  simp only [dpNategory_ncompRight_apply_eq_true, strictIncreaseNP_apply_eq_true,
    OrderDual.ofDual_toDual]

/-- Left catalyst composition of a design problem `d : F ⟶ R` with `strictIncreaseNP F` induces
an opposite-direction nesign problem `R ↛ F`: obtaining `r` from `f` is infeasible whenever some
strictly greater functionality `f' > f` can be obtained from `r`. -/
theorem ncompLeft_strictIncreaseNP_apply_eq_true {F R : DP.{u}} (d : F ⟶ R) (r : R) (f : F) :
    (dpNategory.ncompLeft d (strictIncreaseNP F)) (r, OrderDual.toDual f) = true ↔
      ∃ f' : F, d (OrderDual.toDual f', r) = true ∧ f < f' := by
  simp only [dpNategory_ncompLeft_apply_eq_true, strictIncreaseNP_apply_eq_true,
    OrderDual.ofDual_toDual]

end NorphismSchema

end Papers.arxiv_2207_13589.DesignProblems
