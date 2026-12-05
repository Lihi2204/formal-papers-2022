module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Martín Escardó and Paulo Oliva, "Higher-order Games with Dependent Types", arXiv:2212.07735 (v1),
https://arxiv.org/abs/2212.07735. Original paper copyright (c) 2022–2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2212_07735.Games

/-!
# Selection Functions, Attainability, and Calculating Optimal Strategies

This module formalizes Section 4.1 (`\label{subsec:selection-functions}`) and Section 4.2 of
Martín Escardó and Paulo Oliva, *"Higher-order Games with Dependent Types"*
(`arXiv:2212.07735v1`), including the strong-monad remark unifying `K` and `J` and the Main
Lemma, Selection Strategy Lemma, and Selection Strategy Theorem.

## Main declarations

- `Papers.«arxiv-2212.07735».Selection`: selection functions `J X = (X → R) → X`.
- `Papers.«arxiv-2212.07735».Selection.Attains`,
  `Papers.«arxiv-2212.07735».Selection.toQuantifier`: single-node attainability and the induced
  quantifier `overline ε`.
- `Papers.«arxiv-2212.07735».SelectionTree`,
  `Papers.«arxiv-2212.07735».SelectionTree.Attains`,
  `Papers.«arxiv-2212.07735».SelectionTree.toQuantifierTree`: selection function trees `𝒥 Xt`,
  treewise attainability, induced quantifier tree `overline εt`, and the equivalence
  `SelectionTree.attains_iff_toQuantifierTree_eq`.
- `Papers.«arxiv-2212.07735».selProd`, `Papers.«arxiv-2212.07735».jSequence`: dependent product of
  selection functions `ε ⊗^J δ` and iterated selection product `J-sequence` along `Xt`.
- `Papers.«arxiv-2212.07735».quantifierMonad`, `Papers.«arxiv-2212.07735».selectionMonad`,
  `Papers.«arxiv-2212.07735».lawfulMonad_quantifierMonad`,
  `Papers.«arxiv-2212.07735».lawfulMonad_selectionMonad`,
  `Papers.«arxiv-2212.07735».monadProd`, `Papers.«arxiv-2212.07735».kleisliExt`,
  `Papers.«arxiv-2212.07735».monadProdKleisli`, `Papers.«arxiv-2212.07735».monadProdULift`,
  `Papers.«arxiv-2212.07735».monadSequence`: general monadic dependent product `t ⊗^T f`,
  Kleisli and heterogeneous-universe bridges, and sequence construction, proving that `quantProd` /
  `kSequence` and `selProd` / `jSequence` are instances of them.
- `Papers.«arxiv-2212.07735».SelectionTree.strategy`: strategy computed by backward induction from
  a selection function tree and outcome function.
- `Papers.«arxiv-2212.07735».spath_strategy_eq_jSequence`: **Main Lemma** (`\label{main-lemma}`).
- `Papers.«arxiv-2212.07735».isOptimalStrategy_strategy_toQuantifierTree`: **Selection Strategy
  Lemma** (`\label{sel-strat-lemma}`).
- `Papers.«arxiv-2212.07735».SelectionTree.Attains.isOptimalStrategy_strategy`,
  `Papers.«arxiv-2212.07735».Game.isOptimal_strategy_of_attains`: **Selection Strategy Theorem**.
- `Papers.«arxiv-2212.07735».twoLevelSelectionTree`,
  `Papers.«arxiv-2212.07735».badRootSelection`: concrete two-ply dependent selection-tree
  benchmarks.

## Source correspondence

- `DTT.tex`:
  - Section 4.1 (`\label{subsec:selection-functions}`):
    - Definition (`\label{def:selection}`, Selection functions):
      `Papers.«arxiv-2212.07735».Selection`, `Papers.«arxiv-2212.07735».Selection.Attains`,
      `Papers.«arxiv-2212.07735».Selection.toQuantifier`,
      `Papers.«arxiv-2212.07735».Selection.attains_toQuantifier`
    - Definition (Selection function tree): `Papers.«arxiv-2212.07735».SelectionTree`
    - Definition (Attainability on trees): `Papers.«arxiv-2212.07735».SelectionTree.Attains`
    - Definition (From selection trees to quantifier trees):
      `Papers.«arxiv-2212.07735».SelectionTree.toQuantifierTree`,
      `Papers.«arxiv-2212.07735».SelectionTree.attains_iff_toQuantifierTree_eq`
    - Definition (`\label{def-sel-fct-prod}`, Dependent product of selection functions):
      `Papers.«arxiv-2212.07735».selProd`
    - Definition (`\label{def-J-sequence}`, J-sequence):
      `Papers.«arxiv-2212.07735».jSequence`
    - Remark (Strong monads `K` and `J` and `t ⊗^T f`):
      `Papers.«arxiv-2212.07735».quantifierMonad`, `Papers.«arxiv-2212.07735».selectionMonad`,
      `Papers.«arxiv-2212.07735».monadProd`, `Papers.«arxiv-2212.07735».kleisliExt`,
      `Papers.«arxiv-2212.07735».monadProdKleisli`, `Papers.«arxiv-2212.07735».monadProdULift`,
      `Papers.«arxiv-2212.07735».monadSequence`
  - Section 4.2:
    - Definition (Strategy of selection tree):
      `Papers.«arxiv-2212.07735».SelectionTree.strategy`
    - Lemma (`\label{main-lemma}`, Main lemma):
      `Papers.«arxiv-2212.07735».spath_strategy_eq_jSequence`
    - Lemma (`\label{sel-strat-lemma}`, Selection strategy lemma):
      `Papers.«arxiv-2212.07735».isOptimalStrategy_strategy_toQuantifierTree`
    - Theorem (Selection strategy theorem):
      `Papers.«arxiv-2212.07735».SelectionTree.Attains.isOptimalStrategy_strategy`,
      `Papers.«arxiv-2212.07735».Game.isOptimal_strategy_of_attains`

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_07735

universe u v w r

/-- Selection functions over a move type `X : Type u` with outcomes in `R : Type r`
(`J X = (X → R) → X` in `arXiv:2212.07735v1`). -/
abbrev Selection (R : Type r) (X : Type u) : Type (max u r) :=
  (X → R) → X

namespace Selection

/-- A selection function `ε : Selection R X` attains a quantifier `φ : Quantifier R X` if
`p (ε p) = φ p` for every local outcome function `p : X → R`. -/
def Attains {R : Type r} {X : Type u} (ε : Selection R X) (φ : Quantifier R X) : Prop :=
  ∀ p : X → R, p (ε p) = φ p

/-- Unfolding equivalence for `Selection.Attains`. -/
theorem attains_def {R : Type r} {X : Type u} (ε : Selection R X) (φ : Quantifier R X) :
    Attains ε φ ↔ ∀ p : X → R, p (ε p) = φ p :=
  Iff.rfl

/-- Quantifier `overline ε : Quantifier R X` induced by a selection function `ε`, given by
`overline ε p = p (ε p)`. -/
def toQuantifier {R : Type r} {X : Type u} (ε : Selection R X) : Quantifier R X :=
  fun p ↦ p (ε p)

@[simp, grind =]
theorem toQuantifier_apply {R : Type r} {X : Type u} (ε : Selection R X) (p : X → R) :
    toQuantifier ε p = p (ε p) :=
  rfl

/-- Every selection function `ε` attains its induced quantifier `overline ε`. -/
theorem attains_toQuantifier {R : Type r} {X : Type u} (ε : Selection R X) :
    Attains ε (toQuantifier ε) :=
  fun _ ↦ rfl

/-- `ε` attains `φ` if and only if `overline ε = φ`. -/
theorem attains_iff_toQuantifier_eq {R : Type r} {X : Type u}
    (ε : Selection R X) (φ : Quantifier R X) :
    Attains ε φ ↔ toQuantifier ε = φ :=
  ⟨fun h ↦ funext h, fun h p ↦ by rw [← h, toQuantifier_apply]⟩

end Selection

/-- Selection function trees over a dependent type tree `Xt : TypeTree.{u}` (`𝒥 Xt` in
`arXiv:2212.07735v1`). -/
abbrev SelectionTree (R : Type r) (Xt : TypeTree.{u}) : Type (max u r) :=
  Structure (Selection R) Xt

namespace SelectionTree

/-- Treewise attainability (`εt attains φt` in `arXiv:2212.07735v1`): every node selection
function in `εt` attains the corresponding quantifier in `φt`. -/
def Attains {R : Type r} :
    ∀ {Xt : TypeTree.{u}}, SelectionTree R Xt → QuantifierTree R Xt → Prop
  | .empty, _, _ => True
  | .branch _ _, (ε, εf), (φ, φf) => Selection.Attains ε φ ∧ ∀ x, Attains (εf x) (φf x)

/-- Every selection function tree over the empty type tree attains any empty quantifier tree. -/
@[simp, grind =]
theorem attains_empty {R : Type r} (εt : SelectionTree R (.empty : TypeTree.{u}))
    (φt : QuantifierTree R (.empty : TypeTree.{u})) :
    Attains εt φt ↔ True :=
  Iff.rfl

/-- Characterization of `SelectionTree.Attains` on a branching selection function tree
`Structure.cons ε εf`. -/
theorem attains_cons_iff {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (ε : Selection R X) (εf : ∀ x : X, SelectionTree R (Xf x))
    (φ : Quantifier R X) (φf : ∀ x : X, QuantifierTree R (Xf x)) :
    Attains (Structure.cons ε εf) (Structure.cons φ φf) ↔
      Selection.Attains ε φ ∧ ∀ x : X, Attains (εf x) (φf x) :=
  Iff.rfl

/-- Convert a selection function tree `εt` to the quantifier tree `overline εt` by replacing
each node selection function `ε` with `Selection.toQuantifier ε`. -/
def toQuantifierTree {R : Type r} :
    ∀ {Xt : TypeTree.{u}}, SelectionTree R Xt → QuantifierTree R Xt
  | .empty, _ => Structure.empty (Quantifier R)
  | .branch _ _, (ε, εf) =>
    Structure.cons (Selection.toQuantifier ε) fun x ↦ toQuantifierTree (εf x)

/-- Evaluation of `SelectionTree.toQuantifierTree` on a selection function tree over the
empty type tree. -/
@[simp, grind =]
theorem toQuantifierTree_empty {R : Type r} (εt : SelectionTree R (.empty : TypeTree.{u})) :
    toQuantifierTree εt = Structure.empty (Quantifier R) :=
  rfl

/-- Recursive unfolding of `SelectionTree.toQuantifierTree` on a branching selection function
tree `Structure.cons ε εf`. -/
@[simp, grind =]
theorem toQuantifierTree_cons {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (ε : Selection R X) (εf : ∀ x : X, SelectionTree R (Xf x)) :
    toQuantifierTree (Structure.cons ε εf) =
      Structure.cons (Selection.toQuantifier ε) fun x ↦ toQuantifierTree (εf x) :=
  rfl

/-- `toQuantifierTree` is the `Structure.map` of `Selection.toQuantifier`. -/
theorem toQuantifierTree_eq_map {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt),
      toQuantifierTree εt =
        Structure.map (S := Selection R) (T := Quantifier R) (fun _ ↦ Selection.toQuantifier) εt
  | .empty, _ => rfl
  | .branch _ _, (ε, εf) => by
    change toQuantifierTree (Structure.cons ε εf) =
      Structure.map (S := Selection R) (T := Quantifier R) (fun _ ↦ Selection.toQuantifier)
        (Structure.cons ε εf)
    rw [toQuantifierTree_cons, Structure.map_cons]
    refine Structure.ext_branch rfl fun x ↦ ?_
    exact toQuantifierTree_eq_map (εf x)

/-- Every selection function tree `εt` attains its induced quantifier tree `overline εt`. -/
theorem attains_toQuantifierTree {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt), Attains εt (toQuantifierTree εt)
  | .empty, _ => trivial
  | .branch _ _, (ε, εf) => by
    change Attains (Structure.cons ε εf) (toQuantifierTree (Structure.cons ε εf))
    rw [toQuantifierTree_cons, attains_cons_iff]
    exact ⟨Selection.attains_toQuantifier ε, fun x ↦ attains_toQuantifierTree (εf x)⟩

/-- Treewise attainability equivalence (`arXiv:2212.07735v1`, Section 4.1): `εt` attains `φt`
if and only if `overline εt = φt`. -/
theorem attains_iff_toQuantifierTree_eq {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt) (φt : QuantifierTree R Xt),
      Attains εt φt ↔ toQuantifierTree εt = φt
  | .empty, _, _ =>
    ⟨fun _ ↦ (Structure.eq_empty _).symm, fun _ ↦ trivial⟩
  | .branch _ _, (ε, εf), (φ, φf) => by
    change Attains (Structure.cons ε εf) (Structure.cons φ φf) ↔
      toQuantifierTree (Structure.cons ε εf) = Structure.cons φ φf
    rw [attains_cons_iff, toQuantifierTree_cons]
    constructor
    · rintro ⟨hHead, hSub⟩
      refine Structure.ext_branch ((Selection.attains_iff_toQuantifier_eq ε φ).mp hHead)
        fun x ↦ ?_
      exact (attains_iff_toQuantifierTree_eq (εf x) (φf x)).mp (hSub x)
    · intro hEq
      have hHead : Selection.toQuantifier ε = φ := congrArg Structure.head hEq
      have hSub : ∀ x, toQuantifierTree (εf x) = φf x :=
        fun x ↦ congrFun (congrArg Structure.forest hEq) x
      exact ⟨(Selection.attains_iff_toQuantifier_eq ε φ).mpr hHead,
        fun x ↦ (attains_iff_toQuantifierTree_eq (εf x) (φf x)).mpr (hSub x)⟩

end SelectionTree

/-- Dependent product of selection functions (`ε ⊗^J δ` in `arXiv:2212.07735v1`,
Definition `\label{def-sel-fct-prod}`). -/
def selProd {R : Type r} {X : Type u} {Y : X → Type v}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) :
    Selection R (Σ x : X, Y x) :=
  fun q ↦
    let ν : ∀ x : X, Y x := fun x ↦ δ x fun y ↦ q ⟨x, y⟩
    let x₀ : X := ε fun x ↦ q ⟨x, ν x⟩
    ⟨x₀, ν x₀⟩

/-- Pointwise unfolding formula for the dependent selection product `selProd ε δ`. -/
theorem selProd_def {R : Type r} {X : Type u} {Y : X → Type v}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) (q : (Σ x : X, Y x) → R) :
    selProd ε δ q =
      ⟨ε fun x ↦ q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩,
        δ (ε fun x ↦ q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩) fun y ↦
          q ⟨ε fun x ↦ q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩, y⟩⟩ :=
  rfl

/-- First projection of the dependent selection product `(selProd ε δ q).1`. -/
@[simp, grind =]
theorem selProd_fst {R : Type r} {X : Type u} {Y : X → Type v}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) (q : (Σ x : X, Y x) → R) :
    (selProd ε δ q).1 = ε fun x ↦ q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩ :=
  rfl

/-- Second projection of the dependent selection product `(selProd ε δ q).2`. -/
@[simp, grind =]
theorem selProd_snd {R : Type r} {X : Type u} {Y : X → Type v}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) (q : (Σ x : X, Y x) → R) :
    (selProd ε δ q).2 = δ (selProd ε δ q).1 fun y ↦ q ⟨(selProd ε δ q).1, y⟩ :=
  rfl

/-- The quantifier induced by `selProd ε δ` is the quantifier product of the induced
quantifiers. -/
theorem selProd_toQuantifier {R : Type r} {X : Type u} {Y : X → Type v}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) :
    Selection.toQuantifier (selProd ε δ) =
      quantProd (Selection.toQuantifier ε) fun x ↦ Selection.toQuantifier (δ x) :=
  rfl

/-- If `ε` attains `φ` and each `δ x` attains `γ x`, then `selProd ε δ` attains
`quantProd φ γ`. -/
theorem selProd_attains_quantProd {R : Type r} {X : Type u} {Y : X → Type v}
    {ε : Selection R X} {δ : ∀ x : X, Selection R (Y x)}
    {φ : Quantifier R X} {γ : ∀ x : X, Quantifier R (Y x)}
    (hε : Selection.Attains ε φ) (hδ : ∀ x : X, Selection.Attains (δ x) (γ x)) :
    Selection.Attains (selProd ε δ) (quantProd φ γ) := by
  intro q
  change q (selProd ε δ q) = φ fun x ↦ γ x fun y ↦ q ⟨x, y⟩
  have hInner : ∀ x : X, q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩ = γ x fun y ↦ q ⟨x, y⟩ :=
    fun x ↦ hδ x fun y ↦ q ⟨x, y⟩
  calc
    q (selProd ε δ q)
        = q ⟨(selProd ε δ q).1, (selProd ε δ q).2⟩ := rfl
    _ = q ⟨(selProd ε δ q).1, δ (selProd ε δ q).1 fun y ↦ q ⟨(selProd ε δ q).1, y⟩⟩ := by
          rw [selProd_snd]
    _ = φ fun x ↦ q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩ := by
          rw [selProd_fst]
          exact hε fun x ↦ q ⟨x, δ x fun y ↦ q ⟨x, y⟩⟩
    _ = φ fun x ↦ γ x fun y ↦ q ⟨x, y⟩ :=
          congrArg φ (funext hInner)

/-- Iterated product of selection functions along a selection function tree (`J-sequence` in
`arXiv:2212.07735v1`, Definition `\label{def-J-sequence}`). -/
def jSequence {R : Type r} :
    ∀ {Xt : TypeTree.{u}}, SelectionTree R Xt → Selection R (Path Xt)
  | .empty, _ => fun _ ↦ Path.empty
  | .branch _ _, (ε, εf) => selProd ε fun x ↦ jSequence (εf x)

/-- Evaluation of `jSequence` on the canonical empty selection function tree. -/
@[simp, grind =]
theorem jSequence_empty {R : Type r} (q : Path (.empty : TypeTree.{u}) → R) :
    jSequence (Structure.empty (Selection R)) q = Path.empty :=
  rfl

/-- Evaluation of `jSequence` on any selection function tree over the empty type tree. -/
theorem jSequence_empty' {R : Type r} (εt : SelectionTree R (.empty : TypeTree.{u}))
    (q : Path (.empty : TypeTree.{u}) → R) :
    jSequence εt q = Path.empty :=
  rfl

/-- Recursive unfolding of `jSequence` on a branching selection function tree
`Structure.cons ε εf`. -/
@[simp, grind =]
theorem jSequence_cons {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (ε : Selection R X) (εf : ∀ x : X, SelectionTree R (Xf x)) :
    jSequence (Structure.cons ε εf) = selProd ε fun x ↦ jSequence (εf x) :=
  rfl

/-- Pointwise evaluation of `jSequence` on a branching selection function tree
`Structure.cons ε εf`. -/
theorem jSequence_cons_apply {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (ε : Selection R X) (εf : ∀ x : X, SelectionTree R (Xf x))
    (q : Path (.branch X Xf) → R) :
    jSequence (Structure.cons ε εf) q =
      Path.cons
        (ε fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys))))
        (jSequence
          (εf (ε fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys)))))
          fun ys ↦
            q (Path.cons
              (ε fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys))))
              ys)) :=
  rfl

/-- Taking the induced quantifier commutes with `jSequence` and `kSequence`. -/
theorem jSequence_toQuantifier {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt),
      Selection.toQuantifier (jSequence εt) = kSequence (SelectionTree.toQuantifierTree εt)
  | .empty, εt => by
    funext q
    simp only [Selection.toQuantifier_apply, jSequence_empty',
      SelectionTree.toQuantifierTree_empty, kSequence_empty]
  | .branch _ _, (ε, εf) => by
    funext q
    have hInner : ∀ x,
        q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys))) =
          kSequence (SelectionTree.toQuantifierTree (εf x)) fun ys ↦ q (Path.cons x ys) :=
      fun x ↦ congrFun (jSequence_toQuantifier (εf x)) fun ys ↦ q (Path.cons x ys)
    have hFun :
        (fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys)))) =
          fun x ↦ kSequence (SelectionTree.toQuantifierTree (εf x))
            fun ys ↦ q (Path.cons x ys) :=
      funext hInner
    change q (Path.cons
        (ε fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys))))
        (jSequence (εf (ε fun x ↦
          q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys))))) fun ys ↦
            q (Path.cons (ε fun x ↦
              q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys)))) ys))) =
      kSequence (SelectionTree.toQuantifierTree (εf (ε fun x ↦
        kSequence (SelectionTree.toQuantifierTree (εf x)) fun ys ↦ q (Path.cons x ys))))
        fun ys ↦ q (Path.cons (ε fun x ↦
          kSequence (SelectionTree.toQuantifierTree (εf x)) fun ys ↦ q (Path.cons x ys)) ys)
    rw [hFun]
    exact hInner _

/-- If `εt` attains `φt` nodewise, then `jSequence εt` attains `kSequence φt`. -/
theorem jSequence_attains_kSequence {R : Type r} {Xt : TypeTree.{u}}
    {εt : SelectionTree R Xt} {φt : QuantifierTree R Xt}
    (h : SelectionTree.Attains εt φt) :
    Selection.Attains (jSequence εt) (kSequence φt) := by
  rw [Selection.attains_iff_toQuantifier_eq, jSequence_toQuantifier,
    (SelectionTree.attains_iff_toQuantifierTree_eq εt φt).mp h]

section StrongMonadUnification

/-- Continuation monad structure on `Quantifier R`. -/
@[instance_reducible]
def quantifierMonad (R : Type r) : Monad (Quantifier R) where
  pure x := fun q ↦ q x
  bind φ f := fun q ↦ φ fun x ↦ f x q

/-- `quantifierMonad R` satisfies the monad laws. -/
theorem lawfulMonad_quantifierMonad (R : Type r) :
    @LawfulMonad (Quantifier R) (quantifierMonad R) := by
  let _ := quantifierMonad R
  refine LawfulMonad.mk' (Quantifier R) ?_ ?_ ?_
  · intro α x; rfl
  · intro α β x f; rfl
  · intro α β γ x f g; rfl

/-- Selection monad structure on `Selection R` (Escardó–Oliva selection monad). -/
@[instance_reducible]
def selectionMonad (R : Type r) : Monad (Selection R) where
  pure x := fun _ ↦ x
  bind ε f := fun q ↦ f (ε fun x ↦ q (f x q)) q

/-- `selectionMonad R` satisfies the monad laws. -/
theorem lawfulMonad_selectionMonad (R : Type r) :
    @LawfulMonad (Selection R) (selectionMonad R) := by
  let _ := selectionMonad R
  refine LawfulMonad.mk' (Selection R) ?_ ?_ ?_
  · intro α x; rfl
  · intro α β x f; rfl
  · intro α β γ ε f g
    funext q
    rfl

/-- General dependent product `t ⊗^T f` for any monad `T : Type u → Type v` (Remark in
`arXiv:2212.07735v1`, Section 4.1). -/
def monadProd {m : Type u → Type v} [Monad m] {X : Type u} {Y : X → Type u}
    (t : m X) (f : ∀ x : X, m (Y x)) : m (Σ x : X, Y x) :=
  t >>= fun x ↦ f x >>= fun y ↦ pure ⟨x, y⟩

/-- Unfolding formula for `monadProd`. -/
@[simp, grind =]
theorem monadProd_apply {m : Type u → Type v} [Monad m] {X : Type u} {Y : X → Type u}
    (t : m X) (f : ∀ x : X, m (Y x)) :
    monadProd t f = (t >>= fun x ↦ f x >>= fun y ↦ pure ⟨x, y⟩) :=
  rfl

/-- General iterated monadic product along a `Structure m Xt` tree. -/
def monadSequence {m : Type u → Type v} [Monad m] :
    ∀ {Xt : TypeTree.{u}}, Structure m Xt → m (Path Xt)
  | .empty, _ => pure Path.empty
  | .branch _ _, (t, tf) => monadProd t fun x ↦ monadSequence (tf x)

/-- Evaluation of `monadSequence` on a structured tree over `TypeTree.empty`. -/
@[simp, grind =]
theorem monadSequence_empty {m : Type u → Type v} [Monad m]
    (st : Structure m (.empty : TypeTree.{u})) :
    monadSequence st = pure Path.empty :=
  rfl

/-- Recursive unfolding of `monadSequence` on a branching structured tree `Structure.cons t tf`. -/
@[simp, grind =]
theorem monadSequence_cons {m : Type u → Type v} [Monad m]
    {X : Type u} {Xf : X → TypeTree.{u}}
    (t : m X) (tf : ∀ x : X, Structure m (Xf x)) :
    monadSequence (Structure.cons t tf) = monadProd t fun x ↦ monadSequence (tf x) :=
  rfl

/-- For the continuation monad `Quantifier R`, `monadProd` coincides with `quantProd`. -/
theorem monadProd_quantifier_eq_quantProd {R : Type r} {X : Type u} {Y : X → Type u}
    (φ : Quantifier R X) (γ : ∀ x : X, Quantifier R (Y x)) :
    @monadProd (Quantifier R) (quantifierMonad R) X Y φ γ = quantProd φ γ :=
  rfl

/-- For the selection monad `Selection R`, `monadProd` coincides with `selProd`. -/
theorem monadProd_selection_eq_selProd {R : Type r} {X : Type u} {Y : X → Type u}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) :
    @monadProd (Selection R) (selectionMonad R) X Y ε δ = selProd ε δ :=
  rfl

/-- `monadSequence` specialized to `Quantifier R` is `kSequence`. -/
theorem monadSequence_quantifier_eq_kSequence {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (φt : QuantifierTree R Xt),
      @monadSequence (Quantifier R) (quantifierMonad R) Xt φt = kSequence φt
  | .empty, _ => rfl
  | .branch _ _, (φ, φf) => by
    change @monadProd (Quantifier R) (quantifierMonad R) _ _ φ
        (fun x ↦ @monadSequence (Quantifier R) (quantifierMonad R) _ (φf x)) =
      quantProd φ fun x ↦ kSequence (φf x)
    rw [monadProd_quantifier_eq_quantProd]
    congr 1
    funext x
    exact monadSequence_quantifier_eq_kSequence (φf x)

/-- `monadSequence` specialized to `Selection R` is `jSequence`. -/
theorem monadSequence_selection_eq_jSequence {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt),
      @monadSequence (Selection R) (selectionMonad R) Xt εt = jSequence εt
  | .empty, _ => rfl
  | .branch _ _, (ε, εf) => by
    change @monadProd (Selection R) (selectionMonad R) _ _ ε
        (fun x ↦ @monadSequence (Selection R) (selectionMonad R) _ (εf x)) =
      selProd ε fun x ↦ jSequence (εf x)
    rw [monadProd_selection_eq_selProd]
    congr 1
    funext x
    exact monadSequence_selection_eq_jSequence (εf x)

/-- Kleisli extension operator `g†` sending `ma : m α` to `ma >>= g`. -/
def kleisliExt {m : Type u → Type v} [Monad m] {α β : Type u}
    (g : α → m β) (ma : m α) : m β :=
  ma >>= g

/-- Evaluation formula for `kleisliExt`. -/
@[simp, grind =]
theorem kleisliExt_apply {m : Type u → Type v} [Monad m] {α β : Type u}
    (g : α → m β) (ma : m α) :
    kleisliExt g ma = (ma >>= g) :=
  rfl

/-- Dependent monadic product `t ⊗^T f` written via `Functor.map` and Kleisli extension
`kleisliExt`. -/
def monadProdKleisli {m : Type u → Type v} [Monad m] {X : Type u} {Y : X → Type u}
    (t : m X) (f : ∀ x : X, m (Y x)) : m (Σ x : X, Y x) :=
  kleisliExt (fun x ↦ Functor.map (fun y ↦ (⟨x, y⟩ : Σ x, Y x)) (f x)) t

/-- Unfolding formula for `monadProdKleisli`. -/
theorem monadProdKleisli_apply {m : Type u → Type v} [Monad m] {X : Type u} {Y : X → Type u}
    (t : m X) (f : ∀ x : X, m (Y x)) :
    monadProdKleisli t f =
      kleisliExt (fun x ↦ Functor.map (fun y ↦ (⟨x, y⟩ : Σ x, Y x)) (f x)) t :=
  rfl

/-- Under `[LawfulMonad m]`, `monadProdKleisli` coincides with `monadProd`. -/
theorem monadProdKleisli_eq_monadProd {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {X : Type u} {Y : X → Type u} (t : m X) (f : ∀ x : X, m (Y x)) :
    monadProdKleisli t f = monadProd t f := by
  simp only [monadProdKleisli, kleisliExt, monadProd, ← bind_pure_comp]

/-- For `Quantifier R`, `monadProdKleisli` coincides with `quantProd`. -/
theorem monadProdKleisli_quantifier_eq_quantProd {R : Type r} {X : Type u} {Y : X → Type u}
    (φ : Quantifier R X) (γ : ∀ x : X, Quantifier R (Y x)) :
    @monadProdKleisli (Quantifier R) (quantifierMonad R) X Y φ γ = quantProd φ γ :=
  rfl

/-- For `Selection R`, `monadProdKleisli` coincides with `selProd`. -/
theorem monadProdKleisli_selection_eq_selProd {R : Type r} {X : Type u} {Y : X → Type u}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) :
    @monadProdKleisli (Selection R) (selectionMonad R) X Y ε δ = selProd ε δ :=
  rfl

/-- Heterogeneous-universe dependent product for `{X : Type u}`, `{Y : X → Type v}`, and a
monad `m : Type (max u v) → Type w` via `ULift`. -/
def monadProdULift {m : Type (max u v) → Type w} [Monad m] {X : Type u} {Y : X → Type v}
    (t : m (ULift.{v, u} X)) (f : ∀ x : X, m (ULift.{u, v} (Y x))) :
    m (Σ x : X, Y x) :=
  t >>= fun x ↦ f x.down >>= fun y ↦ pure ⟨x.down, y.down⟩

/-- Unfolding formula for `monadProdULift`. -/
theorem monadProdULift_apply {m : Type (max u v) → Type w} [Monad m]
    {X : Type u} {Y : X → Type v}
    (t : m (ULift.{v, u} X)) (f : ∀ x : X, m (ULift.{u, v} (Y x))) :
    monadProdULift t f =
      (t >>= fun x ↦ f x.down >>= fun y ↦ pure ⟨x.down, y.down⟩) :=
  rfl

/-- Heterogeneous-universe unification of `monadProdULift` with `quantProd` at independent
universes `(u, v)`. -/
theorem monadProdULift_quantifier_eq_quantProd {R : Type r} {X : Type u} {Y : X → Type v}
    (φ : Quantifier R X) (γ : ∀ x : X, Quantifier R (Y x)) :
    @monadProdULift (Quantifier R) (quantifierMonad R) X Y
        (fun q ↦ φ fun x ↦ q ⟨x⟩) (fun x q ↦ γ x fun y ↦ q ⟨y⟩) =
      quantProd φ γ :=
  rfl

/-- Heterogeneous-universe unification of `monadProdULift` with `selProd` at independent
universes `(u, v)`. -/
theorem monadProdULift_selection_eq_selProd {R : Type r} {X : Type u} {Y : X → Type v}
    (ε : Selection R X) (δ : ∀ x : X, Selection R (Y x)) :
    @monadProdULift (Selection R) (selectionMonad R) X Y
        (fun q ↦ ⟨ε fun x ↦ q ⟨x⟩⟩) (fun x q ↦ ⟨δ x fun y ↦ q ⟨y⟩⟩) =
      selProd ε δ :=
  rfl

end StrongMonadUnification

namespace SelectionTree

/-- Compute a strategy (`strategy (εt, q)` in `arXiv:2212.07735v1`, Section 4.2) from a
selection function tree `εt : SelectionTree R Xt` and an outcome function `q : Path Xt → R`. -/
def strategy {R : Type r} :
    ∀ {Xt : TypeTree.{u}}, SelectionTree R Xt → (Path Xt → R) → Strategy Xt
  | .empty, _, _ => Structure.empty fun X ↦ X
  | .branch _ _, (ε, εf), q =>
    let x₀ := (jSequence (Structure.cons ε εf) q).head
    Structure.cons x₀ fun x ↦ strategy (εf x) fun ys ↦ q (Path.cons x ys)

/-- Evaluation of `SelectionTree.strategy` on a selection function tree over `TypeTree.empty`. -/
@[simp, grind =]
theorem strategy_empty {R : Type r} (εt : SelectionTree R (.empty : TypeTree.{u}))
    (q : Path (.empty : TypeTree.{u}) → R) :
    strategy εt q = Structure.empty fun X ↦ X :=
  rfl

/-- Recursive unfolding of `SelectionTree.strategy` on `Structure.cons ε εf`. -/
@[simp, grind =]
theorem strategy_cons {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (ε : Selection R X) (εf : ∀ x : X, SelectionTree R (Xf x))
    (q : Path (.branch X Xf) → R) :
    strategy (Structure.cons ε εf) q =
      Structure.cons
        (ε fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys))))
        fun x ↦ strategy (εf x) fun ys ↦ q (Path.cons x ys) :=
  rfl

/-- At a branching node, the head move chosen by `strategy (ε :: εf) q` is the head of
`jSequence (ε :: εf) q`. -/
theorem strategy_cons_head_eq {R : Type r} {X : Type u} {Xf : X → TypeTree.{u}}
    (ε : Selection R X) (εf : ∀ x : X, SelectionTree R (Xf x))
    (q : Path (.branch X Xf) → R) :
    (strategy (Structure.cons ε εf) q).head =
      (jSequence (Structure.cons ε εf) q).head :=
  rfl

end SelectionTree

/-- **Main Lemma** (`\label{main-lemma}` in `arXiv:2212.07735v1`, Section 4.2): the strategic
path traced by `SelectionTree.strategy εt q` equals `jSequence εt q`. -/
theorem spath_strategy_eq_jSequence {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt) (q : Path Xt → R),
      Strategy.spath (SelectionTree.strategy εt q) = jSequence εt q
  | .empty, _, _ => rfl
  | .branch _ _, (ε, εf), q => by
    change Strategy.spath (SelectionTree.strategy (Structure.cons ε εf) q) =
      jSequence (Structure.cons ε εf) q
    rw [SelectionTree.strategy_cons, Strategy.spath_cons, jSequence_cons]
    let x₀ := ε fun x ↦ q (Path.cons x (jSequence (εf x) fun ys ↦ q (Path.cons x ys)))
    have hSub : Strategy.spath (SelectionTree.strategy (εf x₀) fun ys ↦ q (Path.cons x₀ ys)) =
        jSequence (εf x₀) fun ys ↦ q (Path.cons x₀ ys) :=
      spath_strategy_eq_jSequence (εf x₀) fun ys ↦ q (Path.cons x₀ ys)
    exact congrArg (Path.cons x₀) hSub

/-- **Selection Strategy Lemma** (`\label{sel-strat-lemma}` in `arXiv:2212.07735v1`, Section 4.2):
for any type tree `Xt`, outcome function `q : Path Xt → R`, and selection function tree `εt`,
`SelectionTree.strategy εt q` is optimal for the game `(Xt, R, q, overline εt)`. -/
theorem isOptimalStrategy_strategy_toQuantifierTree {R : Type r} :
    ∀ {Xt : TypeTree.{u}} (εt : SelectionTree R Xt) (q : Path Xt → R),
      IsOptimalStrategy q (SelectionTree.toQuantifierTree εt) (SelectionTree.strategy εt q)
  | .empty, _, _ => trivial
  | .branch _ _, (ε, εf), q => by
    change IsOptimalStrategy q (SelectionTree.toQuantifierTree (Structure.cons ε εf))
      (SelectionTree.strategy (Structure.cons ε εf) q)
    rw [SelectionTree.toQuantifierTree_cons, SelectionTree.strategy_cons,
      isOptimalStrategy_cons_iff]
    refine ⟨?_, fun x ↦ isOptimalStrategy_strategy_toQuantifierTree (εf x) _⟩
    have hMain : ∀ x,
        Strategy.spath (SelectionTree.strategy (εf x) fun ys ↦ q (Path.cons x ys)) =
          jSequence (εf x) fun ys ↦ q (Path.cons x ys) :=
      fun x ↦ spath_strategy_eq_jSequence (εf x) fun ys ↦ q (Path.cons x ys)
    simp only [Selection.toQuantifier_apply, hMain]

/-- **Selection Strategy Theorem** (`arXiv:2212.07735v1`, Section 4.2): if a selection function
tree `εt : SelectionTree R Xt` attains a quantifier tree `φt : QuantifierTree R Xt`, then for
any outcome function `q : Path Xt → R`, `SelectionTree.strategy εt q` is optimal for the game
`(Xt, R, q, φt)`. -/
theorem SelectionTree.Attains.isOptimalStrategy_strategy {R : Type r} {Xt : TypeTree.{u}}
    {εt : SelectionTree R Xt} {φt : QuantifierTree R Xt}
    (hAtt : SelectionTree.Attains εt φt) (q : Path Xt → R) :
    IsOptimalStrategy q φt (SelectionTree.strategy εt q) := by
  rw [← (SelectionTree.attains_iff_toQuantifierTree_eq εt φt).mp hAtt]
  exact isOptimalStrategy_strategy_toQuantifierTree εt q

/-- Bundled `Game` version of the Selection Strategy Theorem: if `εt` attains `g.quantifiers`,
then `SelectionTree.strategy εt g.outcome` is an optimal strategy for `g`. -/
theorem Game.isOptimal_strategy_of_attains {Xt : TypeTree.{u}} {R : Type r}
    {g : Game Xt R} {εt : SelectionTree R Xt} (hAtt : SelectionTree.Attains εt g.quantifiers) :
    g.IsOptimal (SelectionTree.strategy εt g.outcome) :=
  SelectionTree.Attains.isOptimalStrategy_strategy hAtt g.outcome

/-- Corollary combining the Selection Strategy Theorem and Optimality Theorem: if `εt` attains
`g.quantifiers`, then the outcome along `spath (strategy εt g.outcome)` equals
`g.optimalOutcome`. -/
theorem Game.outcome_spath_strategy_of_attains {Xt : TypeTree.{u}} {R : Type r}
    {g : Game Xt R} {εt : SelectionTree R Xt} (hAtt : SelectionTree.Attains εt g.quantifiers) :
    g.outcome (Strategy.spath (SelectionTree.strategy εt g.outcome)) = g.optimalOutcome :=
  (Game.isOptimal_strategy_of_attains hAtt).outcome_spath_eq_optimalOutcome

/-! ### Concrete two-level dependent selection-tree benchmarks -/

/-- Concrete two-ply dependent selection function tree over `twoLevelTree`, with root maximizer
selector on `Bool` and second-ply minimizer selectors on `Fin 2` and `Fin 3`. -/
def twoLevelSelectionTree : SelectionTree Int twoLevelTree :=
  Structure.cons (fun p : Bool → Int ↦ if p false ≤ p true then true else false) fun
    | false =>
      Structure.cons (fun p : Fin 2 → Int ↦ if p 0 ≤ p 1 then (0 : Fin 2) else (1 : Fin 2))
        fun _ ↦ Structure.empty (Selection Int)
    | true =>
      Structure.cons (fun p : Fin 3 → Int ↦ if p 0 ≤ min (p 1) (p 2) then (0 : Fin 3)
        else if p 1 ≤ p 2 then (1 : Fin 3) else (2 : Fin 3))
        fun _ ↦ Structure.empty (Selection Int)

/-- Unfolding lemma for `twoLevelSelectionTree`. -/
theorem twoLevelSelectionTree_def :
    twoLevelSelectionTree =
      Structure.cons (fun p : Bool → Int ↦ if p false ≤ p true then true else false) fun
        | false =>
          Structure.cons (fun p : Fin 2 → Int ↦ if p 0 ≤ p 1 then (0 : Fin 2) else (1 : Fin 2))
            fun _ ↦ Structure.empty (Selection Int)
        | true =>
          Structure.cons (fun p : Fin 3 → Int ↦ if p 0 ≤ min (p 1) (p 2) then (0 : Fin 3)
            else if p 1 ≤ p 2 then (1 : Fin 3) else (2 : Fin 3))
            fun _ ↦ Structure.empty (Selection Int) :=
  rfl

/-- Verification that `twoLevelSelectionTree` attains `twoLevelGame.quantifiers`. -/
theorem twoLevelSelectionTree_attains :
    SelectionTree.Attains twoLevelSelectionTree twoLevelGame.quantifiers := by
  rw [twoLevelSelectionTree_def, twoLevelGame_quantifiers]
  change SelectionTree.Attains (Xt := TypeTree.branch Bool fun b ↦
      TypeTree.branch (twoLevelSecondMove b) fun _ ↦ TypeTree.empty)
    (Structure.cons (fun p : Bool → Int ↦ if p false ≤ p true then true else false) fun
      | false =>
        Structure.cons (fun p : Fin 2 → Int ↦ if p 0 ≤ p 1 then (0 : Fin 2) else (1 : Fin 2))
          fun _ ↦ Structure.empty (Selection Int)
      | true =>
        Structure.cons (fun p : Fin 3 → Int ↦ if p 0 ≤ min (p 1) (p 2) then (0 : Fin 3)
          else if p 1 ≤ p 2 then (1 : Fin 3) else (2 : Fin 3))
          fun _ ↦ Structure.empty (Selection Int))
    (Structure.cons (fun p : Bool → Int ↦ max (p false) (p true)) fun
      | false =>
        Structure.cons (fun p : Fin 2 → Int ↦ min (p 0) (p 1)) fun _ ↦
          Structure.empty (Quantifier Int)
      | true =>
        Structure.cons (fun p : Fin 3 → Int ↦ min (p 0) (min (p 1) (p 2))) fun _ ↦
          Structure.empty (Quantifier Int))
  rw [SelectionTree.attains_cons_iff]
  refine ⟨fun p ↦ by dsimp only; split_ifs <;> omega, fun b ↦ ?_⟩
  cases b with
  | false =>
    change SelectionTree.Attains (Xt := TypeTree.branch (Fin 2) fun _ ↦ TypeTree.empty)
      (Structure.cons (fun p : Fin 2 → Int ↦ if p 0 ≤ p 1 then (0 : Fin 2) else (1 : Fin 2))
        fun _ ↦ Structure.empty (Selection Int))
      (Structure.cons (fun p : Fin 2 → Int ↦ min (p 0) (p 1)) fun _ ↦
        Structure.empty (Quantifier Int))
    rw [SelectionTree.attains_cons_iff]
    exact ⟨fun p ↦ by dsimp only; split_ifs <;> omega, fun _ ↦ trivial⟩
  | true =>
    change SelectionTree.Attains (Xt := TypeTree.branch (Fin 3) fun _ ↦ TypeTree.empty)
      (Structure.cons (fun p : Fin 3 → Int ↦ if p 0 ≤ min (p 1) (p 2) then (0 : Fin 3)
        else if p 1 ≤ p 2 then (1 : Fin 3) else (2 : Fin 3))
        fun _ ↦ Structure.empty (Selection Int))
      (Structure.cons (fun p : Fin 3 → Int ↦ min (p 0) (min (p 1) (p 2))) fun _ ↦
        Structure.empty (Quantifier Int))
    rw [SelectionTree.attains_cons_iff]
    exact ⟨fun p ↦ by dsimp only; split_ifs <;> omega, fun _ ↦ trivial⟩

/-- Non-vacuity witness verifying via `jSequence_attains_kSequence` that
`jSequence twoLevelSelectionTree` attains `kSequence twoLevelGame.quantifiers`. -/
theorem twoLevelSelectionTree_jSequence_attains :
    Selection.Attains (jSequence twoLevelSelectionTree) (kSequence twoLevelGame.quantifiers) :=
  jSequence_attains_kSequence twoLevelSelectionTree_attains

/-- Verification via the Selection Strategy Theorem that `SelectionTree.strategy
twoLevelSelectionTree twoLevelOutcome` is optimal for `twoLevelGame`. -/
theorem twoLevelSelectionTree_strategy_isOptimal :
    twoLevelGame.IsOptimal (SelectionTree.strategy twoLevelSelectionTree twoLevelOutcome) :=
  Game.isOptimal_strategy_of_attains twoLevelSelectionTree_attains

/-- Verification via `Game.outcome_spath_strategy_of_attains` that the strategic path outcome
of `SelectionTree.strategy twoLevelSelectionTree twoLevelOutcome` equals `3`. -/
theorem twoLevelSelectionTree_strategy_outcome :
    twoLevelGame.outcome
      (Strategy.spath (SelectionTree.strategy twoLevelSelectionTree twoLevelOutcome)) = 3 :=
  Game.outcome_spath_strategy_of_attains twoLevelSelectionTree_attains

/-- Perturbed root selection function on `Bool` that always picks `false`. -/
def badRootSelection : Selection Int Bool := fun _ ↦ false

/-- Evaluation of `badRootSelection`. -/
@[simp, grind =]
theorem badRootSelection_apply (p : Bool → Int) :
    badRootSelection p = false :=
  rfl

/-- Negative attainability benchmark proving `badRootSelection` fails to attain the root
maximizer of `twoLevelGame`. -/
theorem badRootSelection_not_attains :
    ¬ Selection.Attains badRootSelection twoLevelGame.quantifiers.head :=
  fun hAtt ↦ absurd (hAtt fun b ↦ if b then 1 else 0) (by decide)

end Papers.arxiv_2212_07735
