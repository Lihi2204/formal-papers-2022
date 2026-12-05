module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaiqiang Zhang, Xiankun Du,
   "Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets",
   arXiv:2212.00274 (v1), https://arxiv.org/abs/2212.00274. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.YangBaxter.LeftQuasigroup

/-!
# Core Definitions for `arxiv-2212.00274`

Core definitions, predicates, algebraic typeclasses, and morphism structures for Kaiqiang Zhang and
Xiankun Du, *Set-theoretical solutions to the Hom-Yang-Baxter equation and Hom-cycle sets*
(`arXiv:2212.00274v1`, `20221201.tex`), scoped strictly inside
`namespace Papers.«arxiv-2212.00274»` and built directly over `PaperLib.Algebra.YangBaxter`.
-/

public section

namespace Papers.arxiv_2212_00274

open YangBaxter

section HomQuadraticDefs
variable {X X' : Type*}

/-- A triple $(X, r, \alpha)$ with $r : X \times X \to X \times X$ and $\alpha : X \to X$ is a
Hom-quadratic set if $r \circ (\alpha \times \alpha) = (\alpha \times \alpha) \circ r$. -/
@[expose] def IsHomQuadratic (r : X × X → X × X) (α : X → X) : Prop :=
  r ∘ Prod.map α α = Prod.map α α ∘ r

lemma isHomQuadratic_def (r : X × X → X × X) (α : X → X) :
    IsHomQuadratic r α = (r ∘ Prod.map α α = Prod.map α α ∘ r) := rfl

@[simp, grind =] lemma isHomQuadratic_iff (r : X × X → X × X) (α : X → X) :
    IsHomQuadratic r α ↔ r ∘ Prod.map α α = Prod.map α α ∘ r := Iff.rfl

/-- A map $f : X \to X'$ is a morphism of Hom-quadratic sets from $(X, r, \alpha)$ to
$(X', r', \alpha')$ if $(f \times f) \circ r = r' \circ (f \times f)$ and
$f \circ \alpha = \alpha' \circ f$. -/
@[expose] def IsHomQuadraticHom (r : X × X → X × X) (α : X → X)
    (r' : X' × X' → X' × X') (α' : X' → X') (f : X → X') : Prop :=
  IsSolHom r r' f ∧ f ∘ α = α' ∘ f

lemma isHomQuadraticHom_def (r : X × X → X × X) (α : X → X)
    (r' : X' × X' → X' × X') (α' : X' → X') (f : X → X') :
    IsHomQuadraticHom r α r' α' f = (IsSolHom r r' f ∧ f ∘ α = α' ∘ f) := rfl

@[simp, grind =] lemma isHomQuadraticHom_iff (r : X × X → X × X) (α : X → X)
    (r' : X' × X' → X' × X') (α' : X' → X') (f : X → X') :
    IsHomQuadraticHom r α r' α' f ↔ IsSolHom r r' f ∧ f ∘ α = α' ∘ f := Iff.rfl

/-- An equivalence (isomorphism) between two Hom-quadratic triples $(X, r, \alpha)$ and
$(X', r', \alpha')$ is a quadratic-set equivalence `SolEquiv r r'` intertwining $\alpha$ and
$\alpha'$. -/
structure HomQuadraticEquiv (r : X × X → X × X) (α : X → X)
    (r' : X' × X' → X' × X') (α' : X' → X') extends SolEquiv r r' where
  /-- Intertwining of the unary maps $\alpha$ and $\alpha'$ by the equivalence. -/
  map_hom : ∀ x : X, toFun (α x) = α' (toFun x)

/-- Map $r \times \alpha : X \times X \times X \to X \times X \times X$ acting by $r$ on the first
two coordinates and by $\alpha$ on the third coordinate. -/
@[expose] def homMap12 (r : X × X → X × X) (α : X → X) (t : X × X × X) : X × X × X :=
  ((r (t.1, t.2.1)).1, (r (t.1, t.2.1)).2, α t.2.2)

lemma homMap12_def (r : X × X → X × X) (α : X → X) (t : X × X × X) :
    homMap12 r α t = ((r (t.1, t.2.1)).1, (r (t.1, t.2.1)).2, α t.2.2) := rfl

@[simp, grind =] lemma homMap12_apply (r : X × X → X × X) (α : X → X) (x y z : X) :
    homMap12 r α (x, y, z) = ((r (x, y)).1, (r (x, y)).2, α z) := rfl

@[simp] lemma homMap12_id (r : X × X → X × X) : homMap12 r id = map12 r :=
  funext fun ⟨_, _, _⟩ ↦ rfl

/-- Map $\alpha \times r : X \times X \times X \to X \times X \times X$ acting by $\alpha$ on the
first coordinate and by $r$ on the last two coordinates. -/
@[expose] def homMap23 (α : X → X) (r : X × X → X × X) (t : X × X × X) : X × X × X :=
  (α t.1, r t.2)

lemma homMap23_def (α : X → X) (r : X × X → X × X) (t : X × X × X) :
    homMap23 α r t = (α t.1, r t.2) := rfl

@[simp, grind =] lemma homMap23_apply (α : X → X) (r : X × X → X × X) (x y z : X) :
    homMap23 α r (x, y, z) = (α x, (r (y, z)).1, (r (y, z)).2) := rfl

@[simp] lemma homMap23_id (r : X × X → X × X) : homMap23 id r = map23 r :=
  funext fun ⟨_, _, _⟩ ↦ rfl

/-- A pair $(r, \alpha)$ on $X$ is a set-theoretic solution of the Hom-Yang--Baxter equation (HYBE)
if $(r, \alpha)$ is Hom-quadratic and
$(\alpha \times r) \circ (r \times \alpha) \circ (\alpha \times r) =
(r \times \alpha) \circ (\alpha \times r) \circ (r \times \alpha)$ on $X \times X \times X$. -/
@[expose] def IsHYBESolution (r : X × X → X × X) (α : X → X) : Prop :=
  IsHomQuadratic r α ∧
    homMap23 α r ∘ homMap12 r α ∘ homMap23 α r = homMap12 r α ∘ homMap23 α r ∘ homMap12 r α

lemma isHYBESolution_def (r : X × X → X × X) (α : X → X) :
    IsHYBESolution r α = (IsHomQuadratic r α ∧
      homMap23 α r ∘ homMap12 r α ∘ homMap23 α r =
        homMap12 r α ∘ homMap23 α r ∘ homMap12 r α) := rfl

@[simp, grind =] lemma isHYBESolution_iff (r : X × X → X × X) (α : X → X) :
    IsHYBESolution r α ↔ IsHomQuadratic r α ∧
      homMap23 α r ∘ homMap12 r α ∘ homMap23 α r =
        homMap12 r α ∘ homMap23 α r ∘ homMap12 r α := Iff.rfl

/-- A pair $(r, \alpha)$ on $X$ is a left non-degenerate involutive set-theoretic HYBE solution if
every $\lambda_x$ is bijective, $r$ is involutive, and `IsHYBESolution r α`. -/
@[expose] def IsLNDIHYBESolution (r : X × X → X × X) (α : X → X) : Prop :=
  (∀ x : X, Function.Bijective (ybeLeft r x)) ∧ Function.Involutive r ∧ IsHYBESolution r α

lemma isLNDIHYBESolution_def (r : X × X → X × X) (α : X → X) :
    IsLNDIHYBESolution r α = ((∀ x : X, Function.Bijective (ybeLeft r x)) ∧
      Function.Involutive r ∧ IsHYBESolution r α) := rfl

@[simp, grind =] lemma isLNDIHYBESolution_iff (r : X × X → X × X) (α : X → X) :
    IsLNDIHYBESolution r α ↔ (∀ x : X, Function.Bijective (ybeLeft r x)) ∧
      Function.Involutive r ∧ IsHYBESolution r α := Iff.rfl

/-- A pair $(r, \alpha)$ on $X$ is a two-sided non-degenerate involutive set-theoretic HYBE
solution if $r$ is left-right non-degenerate, involutive, and `IsHYBESolution r α`. -/
@[expose] def IsNDIHYBESolution (r : X × X → X × X) (α : X → X) : Prop :=
  IsLeftRightNondegenerate r ∧ Function.Involutive r ∧ IsHYBESolution r α

lemma isNDIHYBESolution_def (r : X × X → X × X) (α : X → X) :
    IsNDIHYBESolution r α =
      (IsLeftRightNondegenerate r ∧ Function.Involutive r ∧ IsHYBESolution r α) := rfl

@[simp, grind =] lemma isNDIHYBESolution_iff (r : X × X → X × X) (α : X → X) :
    IsNDIHYBESolution r α ↔
      IsLeftRightNondegenerate r ∧ Function.Involutive r ∧ IsHYBESolution r α := Iff.rfl

/-- Swap-conjugation $r^{\tau} = \tau \circ r \circ \tau$ on $X \times X$, sending $(x, y)$ to
$\mathrm{swap}(r(y, x)) = (\rho_x(y), \lambda_y(x))$. -/
@[expose] def swapConj (r : X × X → X × X) : X × X → X × X := Prod.swap ∘ r ∘ Prod.swap

lemma swapConj_def (r : X × X → X × X) : swapConj r = Prod.swap ∘ r ∘ Prod.swap := rfl

@[simp, grind =] lemma swapConj_apply (r : X × X → X × X) (x y : X) :
    swapConj r (x, y) = Prod.swap (r (y, x)) := rfl

/-- Permutation-type quadratic map $r(x, y) = (f(y), g(x))$ associated to $f, g : X \to X$. -/
@[expose] def permQuad (f g : X → X) (p : X × X) : X × X := (f p.2, g p.1)

lemma permQuad_def (f g : X → X) (p : X × X) : permQuad f g p = (f p.2, g p.1) := rfl

@[simp, grind =] lemma permQuad_apply (f g : X → X) (x y : X) :
    permQuad f g (x, y) = (f y, g x) := rfl

end HomQuadraticDefs

section HomCycleDefs

/-- A left Hom-quasigroup is a left quasigroup `(Q, *)` with a magma endomorphism `hom`. -/
class HomLeftQuasigroup (Q : Type*) extends LeftQuasigroup Q where
  /-- Endomorphism $\alpha : Q \to Q$ of the left quasigroup. -/
  hom : Q → Q
  /-- Multiplicativity of `hom`: $\alpha(x \cdot y) = \alpha(x) \cdot \alpha(y)$. -/
  hom_mul : ∀ x y : Q, hom (x * y) = hom x * hom y

scoped[Papers.arxiv_2212_00274] attribute [simp, grind =] HomLeftQuasigroup.hom_mul

/-- Product of two left Hom-quasigroups `Q₁` and `Q₂`. -/
instance HomLeftQuasigroup.instProd {Q₁ Q₂ : Type*}
    [HomLeftQuasigroup Q₁] [HomLeftQuasigroup Q₂] : HomLeftQuasigroup (Q₁ × Q₂) where
  hom p := (HomLeftQuasigroup.hom p.1, HomLeftQuasigroup.hom p.2)
  hom_mul x y := Prod.ext (HomLeftQuasigroup.hom_mul x.1 y.1) (HomLeftQuasigroup.hom_mul x.2 y.2)

/-- Predicate that `α : Q → Q` makes a left quasigroup `(Q, *)` a left Hom-quasigroup. -/
@[expose] def IsHomLeftQuasigroup (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) : Prop :=
  ∀ x y : Q, α (x * y) = α x * α y

lemma isHomLeftQuasigroup_def (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) :
    IsHomLeftQuasigroup Q α = ∀ x y : Q, α (x * y) = α x * α y := rfl

@[simp, grind =] lemma isHomLeftQuasigroup_iff (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) :
    IsHomLeftQuasigroup Q α ↔ ∀ x y : Q, α (x * y) = α x * α y := Iff.rfl

/-- Predicate that `(op, α)` forms a left Hom-quasigroup on `X`. -/
@[expose] def IsHomLeftQuasigroupMul {X : Type*} (op : X → X → X) (α : X → X) : Prop :=
  IsLeftQuasigroupMul op ∧ ∀ x y : X, α (op x y) = op (α x) (α y)

lemma isHomLeftQuasigroupMul_def {X : Type*} (op : X → X → X) (α : X → X) :
    IsHomLeftQuasigroupMul op α =
      (IsLeftQuasigroupMul op ∧ ∀ x y : X, α (op x y) = op (α x) (α y)) := rfl

@[simp, grind =] lemma isHomLeftQuasigroupMul_iff {X : Type*} (op : X → X → X) (α : X → X) :
    IsHomLeftQuasigroupMul op α ↔
      IsLeftQuasigroupMul op ∧ ∀ x y : X, α (op x y) = op (α x) (α y) := Iff.rfl

/-- A morphism of left Hom-quasigroups `A → B` is a magma homomorphism intertwining `hom`. -/
structure HomLeftQuasigroupHom (A B : Type*) [HomLeftQuasigroup A] [HomLeftQuasigroup B]
    extends A →ₙ* B where
  /-- Compatibility with `hom`: `toFun (hom x) = hom (toFun x)`. -/
  map_hom' : ∀ x : A, toFun (HomLeftQuasigroup.hom x) = HomLeftQuasigroup.hom (toFun x)

/-- Reinterpret a `HomLeftQuasigroupHom` as a magma homomorphism `A →ₙ* B`. -/
add_decl_doc HomLeftQuasigroupHom.toMulHom

/-- An isomorphism (equivalence) of left Hom-quasigroups `A ≃ B`. -/
structure HomLeftQuasigroupEquiv (A B : Type*) [HomLeftQuasigroup A] [HomLeftQuasigroup B]
    extends A ≃* B where
  /-- Compatibility with `hom`: `toFun (hom x) = hom (toFun x)`. -/
  map_hom' : ∀ x : A, toFun (HomLeftQuasigroup.hom x) = HomLeftQuasigroup.hom (toFun x)

/-- Reinterpret a `HomLeftQuasigroupEquiv` as a `MulEquiv` `A ≃* B`. -/
add_decl_doc HomLeftQuasigroupEquiv.toMulEquiv

/-- A left Hom-cycle set is a left Hom-quasigroup `(Q, *, hom)` satisfying the three Hom-cycle
equations. -/
class HomCycleSet (Q : Type*) extends HomLeftQuasigroup Q where
  /-- First Hom-cycle equation. -/
  hom_cycle_eq₁ : ∀ x y z : Q, hom ((x * y) * (hom x * z)) = (y * x) * (hom y * hom z)
  /-- Second Hom-cycle equation. -/
  hom_cycle_eq₂ : ∀ x y z : Q, hom ((hom x * y) * (x * z)) = (y * hom x) * (hom y * hom z)
  /-- Third Hom-cycle equation. -/
  hom_cycle_eq₃ : ∀ x y z : Q, hom ((hom x * hom y) * (x * z)) = (hom y * hom x) * (y * hom z)

/-- Product of two Hom-cycle sets `Q₁` and `Q₂`. -/
instance HomCycleSet.instProd {Q₁ Q₂ : Type*} [HomCycleSet Q₁] [HomCycleSet Q₂] :
    HomCycleSet (Q₁ × Q₂) where
  toHomLeftQuasigroup := HomLeftQuasigroup.instProd
  hom_cycle_eq₁ x y z :=
    Prod.ext (HomCycleSet.hom_cycle_eq₁ x.1 y.1 z.1) (HomCycleSet.hom_cycle_eq₁ x.2 y.2 z.2)
  hom_cycle_eq₂ x y z :=
    Prod.ext (HomCycleSet.hom_cycle_eq₂ x.1 y.1 z.1) (HomCycleSet.hom_cycle_eq₂ x.2 y.2 z.2)
  hom_cycle_eq₃ x y z :=
    Prod.ext (HomCycleSet.hom_cycle_eq₃ x.1 y.1 z.1) (HomCycleSet.hom_cycle_eq₃ x.2 y.2 z.2)

/-- Predicate that `α : Q → Q` makes a left quasigroup `(Q, *)` a Hom-cycle set. -/
@[expose] def IsHomCycleSet (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) : Prop :=
  IsHomLeftQuasigroup Q α ∧
    (∀ x y z : Q, α ((x * y) * (α x * z)) = (y * x) * (α y * α z)) ∧
    (∀ x y z : Q, α ((α x * y) * (x * z)) = (y * α x) * (α y * α z)) ∧
    (∀ x y z : Q, α ((α x * α y) * (x * z)) = (α y * α x) * (y * α z))

lemma isHomCycleSet_def (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) :
    IsHomCycleSet Q α = (IsHomLeftQuasigroup Q α ∧
      (∀ x y z : Q, α ((x * y) * (α x * z)) = (y * x) * (α y * α z)) ∧
      (∀ x y z : Q, α ((α x * y) * (x * z)) = (y * α x) * (α y * α z)) ∧
      (∀ x y z : Q, α ((α x * α y) * (x * z)) = (α y * α x) * (y * α z))) := rfl

@[simp, grind =] lemma isHomCycleSet_iff (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) :
    IsHomCycleSet Q α ↔ IsHomLeftQuasigroup Q α ∧
      (∀ x y z : Q, α ((x * y) * (α x * z)) = (y * x) * (α y * α z)) ∧
      (∀ x y z : Q, α ((α x * y) * (x * z)) = (y * α x) * (α y * α z)) ∧
      (∀ x y z : Q, α ((α x * α y) * (x * z)) = (α y * α x) * (y * α z)) := Iff.rfl

/-- Predicate that `(op, α)` forms a Hom-cycle set on `X`. -/
@[expose] def IsHomCycleSetMul {X : Type*} (op : X → X → X) (α : X → X) : Prop :=
  IsHomLeftQuasigroupMul op α ∧
    (∀ x y z : X, α (op (op x y) (op (α x) z)) = op (op y x) (op (α y) (α z))) ∧
    (∀ x y z : X, α (op (op (α x) y) (op x z)) = op (op y (α x)) (op (α y) (α z))) ∧
    (∀ x y z : X, α (op (op (α x) (α y)) (op x z)) = op (op (α y) (α x)) (op y (α z)))

lemma isHomCycleSetMul_def {X : Type*} (op : X → X → X) (α : X → X) :
    IsHomCycleSetMul op α = (IsHomLeftQuasigroupMul op α ∧
      (∀ x y z : X, α (op (op x y) (op (α x) z)) = op (op y x) (op (α y) (α z))) ∧
      (∀ x y z : X, α (op (op (α x) y) (op x z)) = op (op y (α x)) (op (α y) (α z))) ∧
      (∀ x y z : X, α (op (op (α x) (α y)) (op x z)) = op (op (α y) (α x)) (op y (α z)))) := rfl

@[simp, grind =] lemma isHomCycleSetMul_iff {X : Type*} (op : X → X → X) (α : X → X) :
    IsHomCycleSetMul op α ↔ IsHomLeftQuasigroupMul op α ∧
      (∀ x y z : X, α (op (op x y) (op (α x) z)) = op (op y x) (op (α y) (α z))) ∧
      (∀ x y z : X, α (op (op (α x) y) (op x z)) = op (op y (α x)) (op (α y) (α z))) ∧
      (∀ x y z : X, α (op (op (α x) (α y)) (op x z)) = op (op (α y) (α x)) (op y (α z))) :=
  Iff.rfl

/-- Unbundled twisted binary operation $x \cdot' y = \mathrm{op}(\alpha(x), y)$. -/
@[expose] def twistOp {X : Type*} (op : X → X → X) (α : X → X) (x y : X) : X := op (α x) y

lemma twistOp_def {X : Type*} (op : X → X → X) (α : X → X) :
    twistOp op α = fun x y : X ↦ op (α x) y := rfl

@[simp, grind =] lemma twistOp_apply {X : Type*} (op : X → X → X) (α : X → X) (x y : X) :
    twistOp op α x y = op (α x) y := rfl

/-- Predicate that `(Q, *, α)` is an im-cycle set: `α` is an endomorphism satisfying
$\alpha^3(x)\alpha(y) = \alpha(x)\alpha(y)$ and
$(\alpha(x)\alpha(y))(\alpha(x)\alpha(z)) = (\alpha(y)\alpha(x))(\alpha(y)\alpha(z))$. -/
@[expose] def IsImCycleSet (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) : Prop :=
  IsHomLeftQuasigroup Q α ∧
    (∀ x y : Q, α (α (α x)) * α y = α x * α y) ∧
    (∀ x y z : Q, (α x * α y) * (α x * α z) = (α y * α x) * (α y * α z))

lemma isImCycleSet_def (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) :
    IsImCycleSet Q α = (IsHomLeftQuasigroup Q α ∧
      (∀ x y : Q, α (α (α x)) * α y = α x * α y) ∧
      (∀ x y z : Q, (α x * α y) * (α x * α z) = (α y * α x) * (α y * α z))) := rfl

@[simp, grind =] lemma isImCycleSet_iff (Q : Type*) [LeftQuasigroup Q] (α : Q → Q) :
    IsImCycleSet Q α ↔ IsHomLeftQuasigroup Q α ∧
      (∀ x y : Q, α (α (α x)) * α y = α x * α y) ∧
      (∀ x y z : Q, (α x * α y) * (α x * α z) = (α y * α x) * (α y * α z)) := Iff.rfl

/-- Unbundled predicate that `(op, α)` forms an im-cycle set on `X`. -/
@[expose] def IsImCycleSetMul {X : Type*} (op : X → X → X) (α : X → X) : Prop :=
  IsHomLeftQuasigroupMul op α ∧
    (∀ x y : X, op (α (α (α x))) (α y) = op (α x) (α y)) ∧
    (∀ x y z : X, op (op (α x) (α y)) (op (α x) (α z)) = op (op (α y) (α x)) (op (α y) (α z)))

lemma isImCycleSetMul_def {X : Type*} (op : X → X → X) (α : X → X) :
    IsImCycleSetMul op α = (IsHomLeftQuasigroupMul op α ∧
      (∀ x y : X, op (α (α (α x))) (α y) = op (α x) (α y)) ∧
      (∀ x y z : X,
        op (op (α x) (α y)) (op (α x) (α z)) = op (op (α y) (α x)) (op (α y) (α z)))) := rfl

@[simp, grind =] lemma isImCycleSetMul_iff {X : Type*} (op : X → X → X) (α : X → X) :
    IsImCycleSetMul op α ↔ IsHomLeftQuasigroupMul op α ∧
      (∀ x y : X, op (α (α (α x))) (α y) = op (α x) (α y)) ∧
      (∀ x y z : X,
        op (op (α x) (α y)) (op (α x) (α z)) = op (op (α y) (α x)) (op (α y) (α z))) := Iff.rfl

end HomCycleDefs

end Papers.arxiv_2212_00274
