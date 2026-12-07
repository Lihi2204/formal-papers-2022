module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.Families
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Section 2.2: Construction of $\mathrm{EP}_R(G, \Lambda)$ and Spanning Set

This module formalizes Subsection 2.2 and Proposition 2.7 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v2`):

* Subsection 2.2 (`main.tex:175-186`): The formal symbol alphabet
  $S = \{S_\mu, S_\mu^*, U_{v, g}, U_{v, g}^*\}$, the free non-unital word semigroup $X = w(S)$,
  the free $*$-algebra $\mathbb{F}_R(X)$, the two-sided self-adjoint relation ideal $I$, and the
  quotient Exel-Pardo $*$-algebra $\mathrm{EP}_R(G, \Lambda) = \mathbb{F}_R(X) / I$ with its
  universal property (`ExelPardoAlgebra.lift`, `ExelPardoAlgebra.hom_ext`).
* Proposition 2.7 (`main.tex:209-229`, ):
  $$\mathrm{EP}_R(G, \Lambda) = \mathrm{span}_R \{s_\mu u_{s(\mu), g} s_\nu^* :
    g \in G,\, \mu, \nu \in \Lambda,\, s(\mu) = g \cdot s(\nu)\}.$$
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Section 2.2: Formal symbols $S$ and non-empty words $X = w(S)$ -/

/-- The formal generator symbols
$S = \{S_\mu, S_\mu^*, U_{v, g}, U_{v, g}^* : \mu \in \Lambda, v \in \Lambda^0, g \in G\}$
(`main.tex:178`). -/
inductive EPSymbol (Λ : Type u) (G : Type v) : Type (max u v)
  | s (μ : Λ) : EPSymbol Λ G
  | sStar (μ : Λ) : EPSymbol Λ G
  | u (v : Λ) (g : G) : EPSymbol Λ G
  | uStar (v : Λ) (g : G) : EPSymbol Λ G
  deriving DecidableEq

namespace EPSymbol

variable {k : ℕ} {Λ : Type u} {G : Type v}

/-- Formal involution on generator symbols $S_\mu \leftrightarrow S_\mu^*$ and
$U_{v, g} \leftrightarrow U_{v, g}^*$. -/
def inv : EPSymbol Λ G → EPSymbol Λ G
  | .s μ => .sStar μ
  | .sStar μ => .s μ
  | .u v g => .uStar v g
  | .uStar v g => .u v g

@[simp]
theorem inv_inv (a : EPSymbol Λ G) : a.inv.inv = a := by
  cases a <;> rfl

/-- The $\mathbb{Z}^k$-degree $\theta : S \to \mathbb{Z}^k$ on formal symbols (`main.tex:394`):
$\theta(S_\mu) = d(\mu)$, $\theta(S_\mu^*) = -d(\mu)$, $\theta(U_{v, g}) = \theta(U_{v, g}^*) = 0$.
-/
def deg [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) : EPSymbol Λ G → (Fin k → ℤ)
  | .s μ => degToInt (Γ.d μ)
  | .sStar μ => -degToInt (Γ.d μ)
  | .u _ _ => 0
  | .uStar _ _ => 0

@[simp]
theorem deg_inv [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) (a : EPSymbol Λ G) :
    a.inv.deg Γ = -a.deg Γ := by
  cases a <;> simp [inv, deg]

/-- Evaluation of a formal symbol in a non-unital $*$-algebra $A$ given $s : \Lambda \to A$ and
$u : \Lambda \to G \to A$. -/
def eval {A : Type*} [Star A] (s : Λ → A) (u : Λ → G → A) :
    EPSymbol Λ G → A
  | .s μ => s μ
  | .sStar μ => star (s μ)
  | .u v g => u v g
  | .uStar v g => star (u v g)

@[simp]
theorem eval_s {A : Type*} [Star A] (s : Λ → A) (u : Λ → G → A)
    (μ : Λ) :
    (EPSymbol.s μ : EPSymbol Λ G).eval s u = s μ := by rfl

@[simp]
theorem eval_sStar {A : Type*} [Star A] (s : Λ → A) (u : Λ → G → A)
    (μ : Λ) :
    (EPSymbol.sStar μ : EPSymbol Λ G).eval s u = star (s μ) := by rfl

@[simp]
theorem eval_u {A : Type*} [Star A] (s : Λ → A) (u : Λ → G → A)
    (v : Λ) (g : G) :
    (EPSymbol.u v g : EPSymbol Λ G).eval s u = u v g := by rfl

@[simp]
theorem eval_uStar {A : Type*} [Star A] (s : Λ → A) (u : Λ → G → A)
    (v : Λ) (g : G) :
    (EPSymbol.uStar v g : EPSymbol Λ G).eval s u = star (u v g) := by rfl

@[simp]
theorem eval_inv {A : Type*} [InvolutiveStar A] (s : Λ → A) (u : Λ → G → A)
    (a : EPSymbol Λ G) :
    a.inv.eval s u = star (a.eval s u) := by
  cases a <;> simp [inv, eval]

end EPSymbol

/-- Non-empty words $X = w(S)$ of length $l \ge 1$ in the formal symbols $S$ (`main.tex:179-185`).
-/
inductive EPWord (Λ : Type u) (G : Type v) : Type (max u v)
  | ofSym (a : EPSymbol Λ G) : EPWord Λ G
  | cons (a : EPSymbol Λ G) (w : EPWord Λ G) : EPWord Λ G
  deriving DecidableEq

namespace EPWord

variable {k : ℕ} {Λ : Type u} {G : Type v}

/-- Concatenation of non-empty words in $X = w(S)$. -/
def mul : EPWord Λ G → EPWord Λ G → EPWord Λ G
  | .ofSym a, w₂ => .cons a w₂
  | .cons a w₁, w₂ => .cons a (mul w₁ w₂)

instance : Mul (EPWord Λ G) where
  mul := mul

@[simp]
theorem ofSym_mul (a : EPSymbol Λ G) (w : EPWord Λ G) :
    EPWord.ofSym a * w = .cons a w := by rfl

@[simp]
theorem cons_mul (a : EPSymbol Λ G) (w₁ w₂ : EPWord Λ G) :
    EPWord.cons a w₁ * w₂ = .cons a (w₁ * w₂) := by rfl

instance : Semigroup (EPWord Λ G) where
  mul_assoc w₁ w₂ w₃ := by
    induction w₁ with
    | ofSym a => rfl
    | cons a w₁ ih => exact congrArg (EPWord.cons a) ih

/-- Word involution $(s_1 \dots s_l)^* = s_l^* \dots s_1^*$ (`main.tex:185`). -/
def wordStar : EPWord Λ G → EPWord Λ G
  | .ofSym a => .ofSym a.inv
  | .cons a w => wordStar w * .ofSym a.inv

instance : Star (EPWord Λ G) where
  star := wordStar

@[simp]
theorem star_ofSym (a : EPSymbol Λ G) :
    star (EPWord.ofSym a) = .ofSym a.inv := by rfl

@[simp]
theorem star_cons (a : EPSymbol Λ G) (w : EPWord Λ G) :
    star (EPWord.cons a w) = star w * .ofSym a.inv := by rfl

instance : StarMul (EPWord Λ G) where
  star_mul w₁ w₂ := by
    induction w₁ with
    | ofSym a => rfl
    | cons a w₁ ih =>
      rw [cons_mul, star_cons, ih, star_cons, mul_assoc]
  star_involutive w := by
    have hmul : ∀ w₁ w₂ : EPWord Λ G, star (w₁ * w₂) = star w₂ * star w₁ := by
      intro w₁ w₂
      induction w₁ with
      | ofSym a => rfl
      | cons a w₁ ih => rw [cons_mul, star_cons, ih, star_cons, mul_assoc]
    induction w with
    | ofSym a => simp
    | cons a w ih =>
      rw [star_cons, hmul, ih, star_ofSym, EPSymbol.inv_inv, ofSym_mul]

/-- The $\mathbb{Z}^k$-degree of a word $x = s_1 \dots s_l \in X$ (`main.tex:394`). -/
def deg [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) : EPWord Λ G → (Fin k → ℤ)
  | .ofSym a => a.deg Γ
  | .cons a w => a.deg Γ + w.deg Γ

@[simp]
theorem deg_ofSym [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) (a : EPSymbol Λ G) :
    (EPWord.ofSym a).deg Γ = a.deg Γ := by rfl

@[simp]
theorem deg_cons [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) (a : EPSymbol Λ G)
    (w : EPWord Λ G) :
    (EPWord.cons a w).deg Γ = a.deg Γ + w.deg Γ := by rfl

@[simp]
theorem deg_mul [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) (w₁ w₂ : EPWord Λ G) :
    (w₁ * w₂).deg Γ = w₁.deg Γ + w₂.deg Γ := by
  induction w₁ with
  | ofSym a => rfl
  | cons a w₁ ih => rw [cons_mul, deg_cons, ih, deg_cons, add_assoc]

@[simp]
theorem deg_star [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ) (w : EPWord Λ G) :
    (star w).deg Γ = -w.deg Γ := by
  induction w with
  | ofSym a => exact a.deg_inv Γ
  | cons a w ih =>
    rw [star_cons, deg_mul, ih, deg_ofSym, a.deg_inv Γ, deg_cons, neg_add_rev, add_comm]

/-- Evaluation of a word $w \in X$ in a non-unital $*$-algebra $A$. -/
def eval {A : Type*} [NonUnitalRing A] [StarRing A] (s : Λ → A) (u : Λ → G → A) :
    EPWord Λ G → A
  | .ofSym a => a.eval s u
  | .cons a w => a.eval s u * w.eval s u

@[simp]
theorem eval_ofSym {A : Type*} [NonUnitalRing A] [StarRing A] (s : Λ → A) (u : Λ → G → A)
    (a : EPSymbol Λ G) :
    (EPWord.ofSym a).eval s u = a.eval s u := by rfl

@[simp]
theorem eval_cons {A : Type*} [NonUnitalRing A] [StarRing A] (s : Λ → A) (u : Λ → G → A)
    (a : EPSymbol Λ G) (w : EPWord Λ G) :
    (EPWord.cons a w).eval s u = a.eval s u * w.eval s u := by rfl

@[simp]
theorem eval_mul {A : Type*} [NonUnitalRing A] [StarRing A] (s : Λ → A) (u : Λ → G → A)
    (w₁ w₂ : EPWord Λ G) :
    (w₁ * w₂).eval s u = w₁.eval s u * w₂.eval s u := by
  induction w₁ with
  | ofSym a => rfl
  | cons a w₁ ih => rw [cons_mul, eval_cons, ih, eval_cons, mul_assoc]

@[simp]
theorem eval_star {A : Type*} [NonUnitalRing A] [StarRing A] (s : Λ → A) (u : Λ → G → A)
    (w : EPWord Λ G) :
    (star w).eval s u = star (w.eval s u) := by
  induction w with
  | ofSym a => exact a.eval_inv s u
  | cons a w ih => rw [star_cons, eval_mul, ih, eval_ofSym, a.eval_inv, eval_cons, star_mul]

/-- `EPWord.eval` as a `MulHom`. -/
def evalMulHom {A : Type*} [NonUnitalRing A] [StarRing A] (s : Λ → A) (u : Λ → G → A) :
    EPWord Λ G →ₙ* A where
  toFun := eval s u
  map_mul' := eval_mul s u

end EPWord

/-! ## Section 2.2: The free $*$-algebra $\mathbb{F}_R(X)$ -/

/-- The free non-unital $*$-algebra $\mathbb{F}_R(X) := \mathrm{MonoidAlgebra}\, R\, (w(S))$
over a unital commutative $*$-ring $R$ (`main.tex:180-185`). -/
abbrev FreeEPAlgebra (R : Type w) [CommRing R] (Λ : Type u) (G : Type v) : Type (max u v w) :=
  MonoidAlgebra R (EPWord Λ G)

namespace FreeEPAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {Λ : Type u} {G : Type v}

/-- Involution $(\sum r_i x_i)^* := \sum r_i^* x_i^*$ on $\mathbb{F}_R(X)$ (`main.tex:184`). -/
noncomputable def starFree (x : FreeEPAlgebra R Λ G) : FreeEPAlgebra R Λ G :=
  x.coeff.sum fun w r ↦ MonoidAlgebra.single (star w) (star r)

noncomputable instance : Star (FreeEPAlgebra R Λ G) where
  star := starFree

theorem star_zero_free : star (0 : FreeEPAlgebra R Λ G) = 0 := by
  change starFree 0 = 0
  simp [starFree]

theorem star_add_free (x y : FreeEPAlgebra R Λ G) :
    star (x + y) = star x + star y := by
  change starFree (x + y) = starFree x + starFree y
  dsimp [starFree]
  rw [Finsupp.sum_add_index']
  · intro w; simp
  · intro w r₁ r₂; simp [star_add]

@[simp]
theorem star_single (w : EPWord Λ G) (r : R) :
    star (MonoidAlgebra.single w r : FreeEPAlgebra R Λ G) =
      MonoidAlgebra.single (star w) (star r) := by
  change starFree (MonoidAlgebra.single w r) = _
  simp [starFree]

noncomputable instance : StarRing (FreeEPAlgebra R Λ G) where
  star_involutive x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [star_zero_free]
    | add x y hx hy => rw [star_add_free, star_add_free, hx, hy]
    | single w r => simp
  star_mul x y := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp [star_zero_free]
    | add x₁ x₂ hx₁ hx₂ => rw [add_mul, star_add_free, hx₁, hx₂, star_add_free, mul_add]
    | single w₁ r₁ =>
      induction y using MonoidAlgebra.induction_linear with
      | zero => simp [star_zero_free]
      | add y₁ y₂ hy₁ hy₂ => rw [mul_add, star_add_free, hy₁, hy₂, star_add_free, add_mul]
      | single w₂ r₂ =>
        simp [MonoidAlgebra.single_mul_single, mul_comm r₁ r₂]
  star_add := star_add_free

noncomputable instance : StarModule R (FreeEPAlgebra R Λ G) where
  star_smul r x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [smul_add, star_add_free, hx, hy, star_add_free, smul_add]
    | single w s => simp [smul_eq_mul]

variable (R)

/-- Formal generator $S_\mu \in \mathbb{F}_R(X)$. -/
noncomputable def freeS (μ : Λ) : FreeEPAlgebra R Λ G :=
  MonoidAlgebra.single (.ofSym (.s μ)) 1

/-- Formal generator $U_{v, g} \in \mathbb{F}_R(X)$. -/
noncomputable def freeU (v : Λ) (g : G) : FreeEPAlgebra R Λ G :=
  MonoidAlgebra.single (.ofSym (.u v g)) 1

variable {R}

@[simp]
theorem star_freeS (μ : Λ) :
    star (freeS R μ : FreeEPAlgebra R Λ G) = MonoidAlgebra.single (.ofSym (.sStar μ)) 1 := by
  simp [freeS, EPSymbol.inv]

@[simp]
theorem star_freeU (v : Λ) (g : G) :
    star (freeU R v g : FreeEPAlgebra R Λ G) = MonoidAlgebra.single (.ofSym (.uStar v g)) 1 := by
  simp [freeU, EPSymbol.inv]

/-- Universal non-unital $*$-algebra homomorphism $\mathbb{F}_R(X) \to⋆ₙₐ[R] A$ evaluating
$S_\mu \mapsto s(\mu)$ and $U_{v, g} \mapsto u(v, g)$. -/
noncomputable def evalStarAlgHom {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (s : Λ → A) (u : Λ → G → A) :
    FreeEPAlgebra R Λ G →⋆ₙₐ[R] A where
  toNonUnitalAlgHom := MonoidAlgebra.liftMagma R (EPWord.evalMulHom s u)
  map_star' x := by
    change MonoidAlgebra.liftMagma R (EPWord.evalMulHom s u) (star x) =
      star (MonoidAlgebra.liftMagma R (EPWord.evalMulHom s u) x)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [star_add, map_add, map_add, star_add, hx, hy]
    | single w r =>
      simp [EPWord.evalMulHom, star_smul]

@[simp]
theorem evalStarAlgHom_single {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (s : Λ → A) (u : Λ → G → A) (w : EPWord Λ G) (r : R) :
    evalStarAlgHom s u (MonoidAlgebra.single w r) = r • w.eval s u := by
  change MonoidAlgebra.liftMagma R (EPWord.evalMulHom s u) (MonoidAlgebra.single w r) = _
  simp [EPWord.evalMulHom]

@[simp]
theorem evalStarAlgHom_freeS {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (s : Λ → A) (u : Λ → G → A) (μ : Λ) :
    evalStarAlgHom s u (freeS R μ) = s μ := by
  simp [freeS, EPSymbol.eval]

@[simp]
theorem evalStarAlgHom_freeU {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (s : Λ → A) (u : Λ → G → A) (v : Λ) (g : G) :
    evalStarAlgHom s u (freeU R v g) = u v g := by
  simp [freeU, EPSymbol.eval]

/-! ### Homogeneous degree projection on $\mathbb{F}_R(X)$ -/

variable [Countable Λ] [DecidableEq Λ] (Γ : KGraph k Λ)

omit [StarRing R] in
/-- Degree-$n$ homogeneous projection $\pi_n : \mathbb{F}_R(X) \toₗ[R] \mathbb{F}_R(X)$
filtering words $w \in X$ of degree $\theta(w) = n \in \mathbb{Z}^k$ (`main.tex:393-395`). -/
noncomputable def projDeg (n : Fin k → ℤ) :
    FreeEPAlgebra R Λ G →ₗ[R] FreeEPAlgebra R Λ G where
  toFun x := x.coeff.sum fun w r ↦
    if w.deg Γ = n then MonoidAlgebra.single w r else 0
  map_add' x y := by
    dsimp
    rw [Finsupp.sum_add_index']
    · intro w; split_ifs <;> simp
    · intro w r₁ r₂; split_ifs <;> simp
  map_smul' c x := by
    dsimp
    rw [Finsupp.sum_smul_index', Finsupp.smul_sum]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp
      split_ifs <;> simp [smul_eq_mul]
    · intro w; split_ifs <;> simp

omit [StarRing R] in
@[simp]
theorem projDeg_single (n : Fin k → ℤ) (w : EPWord Λ G) (r : R) :
    projDeg Γ n (MonoidAlgebra.single w r : FreeEPAlgebra R Λ G) =
      if w.deg Γ = n then MonoidAlgebra.single w r else 0 := by
  change (Finsupp.single w r).sum
    (fun w' r' ↦ if w'.deg Γ = n then MonoidAlgebra.single w' r' else 0) = _
  exact Finsupp.sum_single_index (by split_ifs <;> simp)

omit [StarRing R] in
theorem projDeg_single_of_deg_eq {n : Fin k → ℤ} {w : EPWord Λ G} (h : w.deg Γ = n) (r : R) :
    projDeg Γ n (MonoidAlgebra.single w r : FreeEPAlgebra R Λ G) = MonoidAlgebra.single w r := by
  rw [projDeg_single]
  simp only [h, ↓reduceIte]

omit [StarRing R] in
theorem projDeg_single_mul (n : Fin k → ℤ) (w : EPWord Λ G) (x : FreeEPAlgebra R Λ G) :
    projDeg Γ n (MonoidAlgebra.single w 1 * x) =
      MonoidAlgebra.single w 1 * projDeg Γ (n - w.deg Γ) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | single w' r' =>
    rw [MonoidAlgebra.single_mul_single, one_mul, projDeg_single, projDeg_single]
    have hdeg : (w * w').deg Γ = n ↔ w'.deg Γ = n - w.deg Γ := by
      rw [EPWord.deg_mul, add_comm, eq_sub_iff_add_eq]
    by_cases h : w'.deg Γ = n - w.deg Γ
    · have h' : (w * w').deg Γ = n := hdeg.mpr h
      simp only [h, h', ↓reduceIte, MonoidAlgebra.single_mul_single, one_mul]
    · have h' : (w * w').deg Γ ≠ n := fun hc ↦ h (hdeg.mp hc)
      simp only [h, h', ↓reduceIte, mul_zero]

omit [StarRing R] in
theorem projDeg_mul_single (n : Fin k → ℤ) (x : FreeEPAlgebra R Λ G) (w : EPWord Λ G) :
    projDeg Γ n (x * MonoidAlgebra.single w 1) =
      projDeg Γ (n - w.deg Γ) x * MonoidAlgebra.single w 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | single w' r' =>
    rw [MonoidAlgebra.single_mul_single, mul_one, projDeg_single, projDeg_single]
    have hdeg : (w' * w).deg Γ = n ↔ w'.deg Γ = n - w.deg Γ := by
      rw [EPWord.deg_mul, eq_sub_iff_add_eq]
    by_cases h : w'.deg Γ = n - w.deg Γ
    · have h' : (w' * w).deg Γ = n := hdeg.mpr h
      simp only [h, h', ↓reduceIte, MonoidAlgebra.single_mul_single, mul_one]
    · have h' : (w' * w).deg Γ ≠ n := fun hc ↦ h (hdeg.mp hc)
      simp only [h, h', ↓reduceIte, zero_mul]

theorem projDeg_star (n : Fin k → ℤ) (x : FreeEPAlgebra R Λ G) :
    projDeg Γ n (star x) = star (projDeg Γ (-n) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [star_add, map_add, hx, hy, map_add, star_add]
  | single w r =>
    rw [star_single, projDeg_single, projDeg_single]
    have hdeg : (star w).deg Γ = n ↔ w.deg Γ = -n := by
      rw [EPWord.deg_star, neg_eq_iff_eq_neg]
    by_cases h : w.deg Γ = -n
    · have h' : (star w).deg Γ = n := hdeg.mpr h
      simp only [h, h', ↓reduceIte, star_single]
    · have h' : (star w).deg Γ ≠ n := fun hc ↦ h (hdeg.mp hc)
      simp only [h, h', ↓reduceIte, star_zero]

end FreeEPAlgebra

/-! ## Section 2.2: The relation ideal $I$ and $\mathrm{EP}_R(G, \Lambda)$ -/

variable (R : Type w) [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} (S : SelfSimilarKGraph G Γ)

/-- Homogeneous generators of the relation ideal $I \subseteq \mathbb{F}_R(X)$ corresponding to
relations (1)–(5) of Definition 2.4 (`main.tex:161-186`), indexed by their $\mathbb{Z}^k$-degree. -/
inductive IsEPRelGen : (Fin k → ℤ) → FreeEPAlgebra R Λ G → Prop
  | partial_isometry (μ : Λ) :
      IsEPRelGen (degToInt (Γ.d μ))
        (FreeEPAlgebra.freeS R μ * star (FreeEPAlgebra.freeS R μ) * FreeEPAlgebra.freeS R μ -
          FreeEPAlgebra.freeS R μ)
  | ck1_idem {v : Λ} (hv : Γ.d v = 0) :
      IsEPRelGen 0 (FreeEPAlgebra.freeS R v * FreeEPAlgebra.freeS R v - FreeEPAlgebra.freeS R v)
  | ck1_star {v : Λ} (hv : Γ.d v = 0) :
      IsEPRelGen 0 (star (FreeEPAlgebra.freeS R v) - FreeEPAlgebra.freeS R v)
  | ck1_orth {v w : Λ} (hv : Γ.d v = 0) (hw : Γ.d w = 0) (hne : v ≠ w) :
      IsEPRelGen 0 (FreeEPAlgebra.freeS R v * FreeEPAlgebra.freeS R w)
  | ck2 {μ ν : Λ} (h : Γ.s μ = Γ.r ν) :
      IsEPRelGen (degToInt (Γ.d μ + Γ.d ν))
        (FreeEPAlgebra.freeS R (Γ.comp μ ν) -
          FreeEPAlgebra.freeS R μ * FreeEPAlgebra.freeS R ν)
  | ck3 (μ : Λ) :
      IsEPRelGen 0
        (star (FreeEPAlgebra.freeS R μ) * FreeEPAlgebra.freeS R μ -
          FreeEPAlgebra.freeS R (Γ.s μ))
  | ck3_orth {μ ν : Λ} (hd : Γ.d μ = Γ.d ν) (hne : μ ≠ ν) :
      IsEPRelGen 0 (star (FreeEPAlgebra.freeS R μ) * FreeEPAlgebra.freeS R ν)
  | ck4 {v : Λ} (hv : Γ.d v = 0) (n : Fin k → ℕ) :
      IsEPRelGen 0
        (FreeEPAlgebra.freeS R v -
          ∑ μ ∈ Γ.rowSlice v n, FreeEPAlgebra.freeS R μ * star (FreeEPAlgebra.freeS R μ))
  | u_of_d_ne_zero {v : Λ} (g : G) (hv : Γ.d v ≠ 0) :
      IsEPRelGen 0 (FreeEPAlgebra.freeU R v g)
  | u_one {v : Λ} (hv : Γ.d v = 0) :
      IsEPRelGen 0 (FreeEPAlgebra.freeU R v 1 - FreeEPAlgebra.freeS R v)
  | star_u {v : Λ} (hv : Γ.d v = 0) (g : G) :
      IsEPRelGen 0 (star (FreeEPAlgebra.freeU R v g) - FreeEPAlgebra.freeU R (S.act g⁻¹ v) g⁻¹)
  | u_mul_s {v : Λ} (hv : Γ.d v = 0) (g : G) (μ : Λ) :
      IsEPRelGen (degToInt (Γ.d μ))
        (FreeEPAlgebra.freeU R v g * FreeEPAlgebra.freeS R μ -
          if v = S.act g (Γ.r μ) then
            FreeEPAlgebra.freeS R (S.act g μ) *
              FreeEPAlgebra.freeU R (S.act g (Γ.s μ)) (S.phi g μ)
          else 0)
  | u_mul_u {v w : Λ} (hv : Γ.d v = 0) (hw : Γ.d w = 0) (g h : G) :
      IsEPRelGen 0
        (FreeEPAlgebra.freeU R v g * FreeEPAlgebra.freeU R w h -
          if v = S.act g w then FreeEPAlgebra.freeU R v (g * h) else 0)

variable {R S} in
/-- Every relation generator of degree $m$ is fixed by `projDeg Γ m` and annihilated by
`projDeg Γ n` for $n \neq m$. -/
theorem IsEPRelGen.projDeg_eq {m : Fin k → ℤ} {x : FreeEPAlgebra R Λ G}
    (h : IsEPRelGen R S m x) (n : Fin k → ℤ) :
    FreeEPAlgebra.projDeg Γ n x = if n = m then x else 0 := by
  by_cases hn : n = m
  · subst hn
    simp only [↓reduceIte]
    cases h with
    | partial_isometry μ =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg]
    | ck1_idem hv =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.deg, hv]
    | ck1_star hv =>
      simp [FreeEPAlgebra.freeS, EPSymbol.inv, EPSymbol.deg, hv]
    | ck1_orth hv hw hne =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.deg, hv, hw]
    | ck2 h =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.deg, Γ.d_comp h,
        degToInt_add]
    | ck3 μ =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg,
        Γ.d_s]
    | ck3_orth hd hne =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg, hd]
    | @ck4 v hv n_slice =>
      rw [map_sub, map_sum]
      have hv0 : FreeEPAlgebra.projDeg Γ 0 (FreeEPAlgebra.freeS R v : FreeEPAlgebra R Λ G) =
          FreeEPAlgebra.freeS R v := by
        simp [FreeEPAlgebra.freeS, EPSymbol.deg, hv]
      rw [hv0]
      refine congrArg (FreeEPAlgebra.freeS R v - ·) (Finset.sum_congr rfl fun μ _ ↦ ?_)
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg]
    | u_of_d_ne_zero g hv =>
      simp [FreeEPAlgebra.freeU, EPSymbol.deg]
    | u_one hv =>
      simp [FreeEPAlgebra.freeU, FreeEPAlgebra.freeS, EPSymbol.deg, hv]
    | star_u hv g =>
      simp [FreeEPAlgebra.freeU, EPSymbol.inv, EPSymbol.deg]
    | u_mul_s hv g μ =>
      rw [map_sub]
      split_ifs <;>
        simp [FreeEPAlgebra.freeU, FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single,
          EPSymbol.deg, S.d_act]
    | u_mul_u hv hw g h =>
      rw [map_sub]
      split_ifs <;>
        simp [FreeEPAlgebra.freeU, MonoidAlgebra.single_mul_single, EPSymbol.deg]
  · simp only [hn, ↓reduceIte]
    have hmn : m ≠ n := Ne.symm hn
    cases h with
    | partial_isometry μ =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg, hmn]
    | ck1_idem hv =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.deg, hv, hmn]
    | ck1_star hv =>
      simp [FreeEPAlgebra.freeS, EPSymbol.inv, EPSymbol.deg, hv, hmn]
    | ck1_orth hv hw hne =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.deg, hv, hw, hmn]
    | @ck2 μ ν h =>
      have hmn' : degToInt (Γ.d μ) + degToInt (Γ.d ν) ≠ n := by
        rwa [← degToInt_add]
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.deg, Γ.d_comp h,
        degToInt_add, hmn']
    | ck3 μ =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg,
        Γ.d_s, hmn]
    | ck3_orth hd hne =>
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg,
        hd, hmn]
    | @ck4 v hv n_slice =>
      rw [map_sub, map_sum]
      have hv0 : FreeEPAlgebra.projDeg Γ n (FreeEPAlgebra.freeS R v : FreeEPAlgebra R Λ G) = 0 := by
        simp [FreeEPAlgebra.freeS, EPSymbol.deg, hv, hmn]
      rw [hv0, sub_eq_zero, eq_comm]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      simp [FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single, EPSymbol.inv, EPSymbol.deg, hmn]
    | u_of_d_ne_zero g hv =>
      simp [FreeEPAlgebra.freeU, EPSymbol.deg, hmn]
    | u_one hv =>
      simp [FreeEPAlgebra.freeU, FreeEPAlgebra.freeS, EPSymbol.deg, hv, hmn]
    | star_u hv g =>
      simp [FreeEPAlgebra.freeU, EPSymbol.inv, EPSymbol.deg, hmn]
    | u_mul_s hv g μ =>
      rw [map_sub]
      split_ifs <;>
        simp [FreeEPAlgebra.freeU, FreeEPAlgebra.freeS, MonoidAlgebra.single_mul_single,
          EPSymbol.deg, S.d_act, hmn]
    | u_mul_u hv hw g h =>
      rw [map_sub]
      split_ifs <;>
        simp [FreeEPAlgebra.freeU, MonoidAlgebra.single_mul_single, EPSymbol.deg, hmn]

/-- The two-sided self-adjoint ideal $I$ of $\mathbb{F}_R(X)$ generated by `IsEPRelGen`
(`main.tex:185`). -/
inductive IsInEPRelIdeal : FreeEPAlgebra R Λ G → Prop
  | of_gen {m : Fin k → ℤ} {x : FreeEPAlgebra R Λ G} :
      IsEPRelGen R S m x → IsInEPRelIdeal x
  | zero : IsInEPRelIdeal 0
  | add {x y : FreeEPAlgebra R Λ G} :
      IsInEPRelIdeal x → IsInEPRelIdeal y → IsInEPRelIdeal (x + y)
  | smul (r : R) {x : FreeEPAlgebra R Λ G} :
      IsInEPRelIdeal x → IsInEPRelIdeal (r • x)
  | mul_left (w : EPWord Λ G) {x : FreeEPAlgebra R Λ G} :
      IsInEPRelIdeal x → IsInEPRelIdeal (MonoidAlgebra.single w 1 * x)
  | mul_right {x : FreeEPAlgebra R Λ G} (w : EPWord Λ G) :
      IsInEPRelIdeal x → IsInEPRelIdeal (x * MonoidAlgebra.single w 1)
  | star {x : FreeEPAlgebra R Λ G} :
      IsInEPRelIdeal x → IsInEPRelIdeal (star x)

/-- The relation ideal $I \subseteq \mathbb{F}_R(X)$ as an $R$-submodule. -/
noncomputable def epRelIdeal : Submodule R (FreeEPAlgebra R Λ G) where
  carrier := { x | IsInEPRelIdeal R S x }
  zero_mem' := .zero
  add_mem' := .add
  smul_mem' := .smul

variable {R S}

theorem mem_epRelIdeal_iff {x : FreeEPAlgebra R Λ G} :
    x ∈ epRelIdeal R S ↔ IsInEPRelIdeal R S x := Iff.rfl

theorem epRelIdeal_mul_left (a : FreeEPAlgebra R Λ G) {x : FreeEPAlgebra R Λ G}
    (hx : x ∈ epRelIdeal R S) :
    a * x ∈ epRelIdeal R S := by
  induction a using MonoidAlgebra.induction_linear with
  | zero =>
    rw [zero_mul]
    exact .zero
  | add a₁ a₂ ha₁ ha₂ =>
    rw [add_mul]
    exact .add ha₁ ha₂
  | single w r =>
    have h1 : MonoidAlgebra.single w r * x = r • (MonoidAlgebra.single w 1 * x) := by
      rw [← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact .smul r (.mul_left w hx)

theorem epRelIdeal_mul_right {x : FreeEPAlgebra R Λ G} (b : FreeEPAlgebra R Λ G)
    (hx : x ∈ epRelIdeal R S) :
    x * b ∈ epRelIdeal R S := by
  induction b using MonoidAlgebra.induction_linear with
  | zero =>
    rw [mul_zero]
    exact .zero
  | add b₁ b₂ hb₁ hb₂ =>
    rw [mul_add]
    exact .add hb₁ hb₂
  | single w r =>
    have h1 : x * MonoidAlgebra.single w r = r • (x * MonoidAlgebra.single w 1) := by
      rw [← mul_smul_comm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    exact .smul r (.mul_right w hx)

theorem epRelIdeal_star {x : FreeEPAlgebra R Λ G} (hx : x ∈ epRelIdeal R S) :
    star x ∈ epRelIdeal R S :=
  .star hx

/-- Because all generators of $I$ are homogeneous, $I$ is invariant under every homogeneous
projection `projDeg Γ n` (`main.tex:395`). -/
theorem epRelIdeal_projDeg (n : Fin k → ℤ) {x : FreeEPAlgebra R Λ G}
    (hx : x ∈ epRelIdeal R S) :
    FreeEPAlgebra.projDeg Γ n x ∈ epRelIdeal R S := by
  induction hx generalizing n with
  | of_gen hgen =>
    rw [hgen.projDeg_eq n]
    split_ifs
    · exact .of_gen hgen
    · exact .zero
  | zero =>
    rw [map_zero]
    exact .zero
  | add _ _ ih₁ ih₂ =>
    rw [map_add]
    exact .add (ih₁ n) (ih₂ n)
  | smul r _ ih =>
    rw [map_smul]
    exact .smul r (ih n)
  | mul_left w _ ih =>
    rw [FreeEPAlgebra.projDeg_single_mul]
    exact .mul_left w (ih (n - w.deg Γ))
  | mul_right w _ ih =>
    rw [FreeEPAlgebra.projDeg_mul_single]
    exact .mul_right w (ih (n - w.deg Γ))
  | star _ ih =>
    rw [FreeEPAlgebra.projDeg_star]
    exact .star (ih (-n))

variable (R S)

/-- The Exel-Pardo $*$-algebra $\mathrm{EP}_R(G, \Lambda) := \mathbb{F}_R(X) / I$ of a self-similar
$k$-graph $(G, \Lambda)$ over a unital commutative $*$-ring $R$
(Definition 2.4 & Subsection 2.2, `main.tex:172, 185`). -/
structure ExelPardoAlgebra : Type (max u v w) where
  /-- Constructor from a coset in $\mathbb{F}_R(X) / I$. -/
  ofQuot ::
  /-- The underlying coset in $\mathbb{F}_R(X) / I$. -/
  quot : FreeEPAlgebra R Λ G ⧸ epRelIdeal R S

namespace ExelPardoAlgebra

variable {R S}

@[ext]
theorem ext {a b : ExelPardoAlgebra R S} (h : a.quot = b.quot) : a = b := by
  cases a; cases b; congr

/-- Quotient projection $\mathbb{F}_R(X) \to \mathrm{EP}_R(G, \Lambda)$. -/
noncomputable def mk (x : FreeEPAlgebra R Λ G) : ExelPardoAlgebra R S :=
  ⟨Submodule.Quotient.mk x⟩

noncomputable instance : Zero (ExelPardoAlgebra R S) where
  zero := ⟨0⟩

noncomputable instance : Add (ExelPardoAlgebra R S) where
  add a b := ⟨a.quot + b.quot⟩

noncomputable instance : Neg (ExelPardoAlgebra R S) where
  neg a := ⟨-a.quot⟩

noncomputable instance : Sub (ExelPardoAlgebra R S) where
  sub a b := ⟨a.quot - b.quot⟩

noncomputable instance : SMul ℕ (ExelPardoAlgebra R S) where
  smul n a := ⟨n • a.quot⟩

noncomputable instance : SMul ℤ (ExelPardoAlgebra R S) where
  smul z a := ⟨z • a.quot⟩

noncomputable instance : SMul R (ExelPardoAlgebra R S) where
  smul r a := ⟨r • a.quot⟩

@[simp]
theorem mk_zero : mk (0 : FreeEPAlgebra R Λ G) = (0 : ExelPardoAlgebra R S) := by rfl

@[simp]
theorem mk_add (x y : FreeEPAlgebra R Λ G) :
    (mk (x + y) : ExelPardoAlgebra R S) = mk x + mk y := by rfl

@[simp]
theorem mk_neg (x : FreeEPAlgebra R Λ G) :
    (mk (-x) : ExelPardoAlgebra R S) = -mk x := by rfl

@[simp]
theorem mk_sub (x y : FreeEPAlgebra R Λ G) :
    (mk (x - y) : ExelPardoAlgebra R S) = mk x - mk y := by rfl

@[simp]
theorem mk_smul (r : R) (x : FreeEPAlgebra R Λ G) :
    (mk (r • x) : ExelPardoAlgebra R S) = r • mk x := by rfl

theorem mk_eq_zero_iff {x : FreeEPAlgebra R Λ G} :
    (mk x : ExelPardoAlgebra R S) = 0 ↔ x ∈ epRelIdeal R S := by
  rw [ExelPardoAlgebra.ext_iff]
  exact Submodule.Quotient.mk_eq_zero (epRelIdeal R S)

theorem mk_eq_mk_iff {x y : FreeEPAlgebra R Λ G} :
    (mk x : ExelPardoAlgebra R S) = mk y ↔ x - y ∈ epRelIdeal R S := by
  rw [ExelPardoAlgebra.ext_iff]
  exact Submodule.Quotient.eq (epRelIdeal R S)

@[elab_as_elim]
theorem induction_on {motive : ExelPardoAlgebra R S → Prop} (a : ExelPardoAlgebra R S)
    (h : ∀ x : FreeEPAlgebra R Λ G, motive (mk x)) : motive a := by
  rcases a with ⟨q⟩
  exact Quotient.inductionOn' q h

noncomputable instance : AddCommGroup (ExelPardoAlgebra R S) where
  add_assoc a b c := ext (add_assoc a.quot b.quot c.quot)
  zero_add a := ext (zero_add a.quot)
  add_zero a := ext (add_zero a.quot)
  nsmul n a := n • a
  nsmul_zero a := ext (zero_smul ℕ a.quot)
  nsmul_succ n a := ext (succ_nsmul a.quot n)
  zsmul z a := z • a
  zsmul_zero' a := ext (zero_smul ℤ a.quot)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.quot)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.quot)
  neg_add_cancel a := ext (neg_add_cancel a.quot)
  add_comm a b := ext (add_comm a.quot b.quot)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.quot b.quot)

noncomputable instance : Module R (ExelPardoAlgebra R S) where
  one_smul a := ext (one_smul R a.quot)
  mul_smul r s a := ext (mul_smul r s a.quot)
  smul_zero r := ext (smul_zero r)
  smul_add r a b := ext (smul_add r a.quot b.quot)
  add_smul r s a := ext (add_smul r s a.quot)
  zero_smul a := ext (zero_smul R a.quot)

/-- Multiplication on $\mathrm{EP}_R(G, \Lambda) = \mathbb{F}_R(X) / I$. -/
noncomputable def mulQuot (a b : ExelPardoAlgebra R S) : ExelPardoAlgebra R S :=
  Quotient.liftOn₂' a.quot b.quot (fun x y ↦ mk (x * y)) fun x₁ y₁ x₂ y₂ hx hy ↦ by
    rw [mk_eq_mk_iff]
    have hx' : x₁ - x₂ ∈ epRelIdeal R S := (Submodule.quotientRel_def (epRelIdeal R S)).mp hx
    have hy' : y₁ - y₂ ∈ epRelIdeal R S := (Submodule.quotientRel_def (epRelIdeal R S)).mp hy
    have hsplit : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by noncomm_ring
    rw [hsplit]
    exact (epRelIdeal R S).add_mem
      (epRelIdeal_mul_right y₁ hx')
      (epRelIdeal_mul_left x₂ hy')

noncomputable instance : Mul (ExelPardoAlgebra R S) where
  mul := mulQuot

@[simp]
theorem mk_mul (x y : FreeEPAlgebra R Λ G) :
    (mk (x * y) : ExelPardoAlgebra R S) = mk x * mk y := by rfl

@[simp]
theorem mk_sum {ι : Type*} (s : Finset ι) (f : ι → FreeEPAlgebra R Λ G) :
    (mk (∑ i ∈ s, f i) : ExelPardoAlgebra R S) = ∑ i ∈ s, mk (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, mk_add, ih, Finset.sum_insert ha]

/-- Involution on $\mathrm{EP}_R(G, \Lambda) = \mathbb{F}_R(X) / I$. -/
noncomputable def starQuot (a : ExelPardoAlgebra R S) : ExelPardoAlgebra R S :=
  Quotient.liftOn' a.quot (fun x ↦ mk (star x)) fun x y h ↦ by
    rw [mk_eq_mk_iff, ← star_sub]
    exact epRelIdeal_star ((Submodule.quotientRel_def (epRelIdeal R S)).mp h)

noncomputable instance : Star (ExelPardoAlgebra R S) where
  star := starQuot

@[simp]
theorem mk_star (x : FreeEPAlgebra R Λ G) :
    (mk (star x) : ExelPardoAlgebra R S) = star (mk x) := by rfl

noncomputable instance : NonUnitalRing (ExelPardoAlgebra R S) where
  zero_mul a := induction_on a fun x ↦ by rw [← mk_zero, ← mk_mul, zero_mul]
  mul_zero a := induction_on a fun x ↦ by rw [← mk_zero, ← mk_mul, mul_zero]
  left_distrib a b c :=
    induction_on a fun x ↦ induction_on b fun y ↦ induction_on c fun z ↦ by
      rw [← mk_add, ← mk_mul, mul_add, mk_add, mk_mul, mk_mul]
  right_distrib a b c :=
    induction_on a fun x ↦ induction_on b fun y ↦ induction_on c fun z ↦ by
      rw [← mk_add, ← mk_mul, add_mul, mk_add, mk_mul, mk_mul]
  mul_assoc a b c :=
    induction_on a fun x ↦ induction_on b fun y ↦ induction_on c fun z ↦ by
      rw [← mk_mul, ← mk_mul, mul_assoc, mk_mul, mk_mul]

noncomputable instance : StarRing (ExelPardoAlgebra R S) where
  star_involutive a := induction_on a fun x ↦ by rw [← mk_star, ← mk_star, star_star]
  star_mul a b :=
    induction_on a fun x ↦ induction_on b fun y ↦ by
      rw [← mk_mul, ← mk_star, star_mul, mk_mul, mk_star, mk_star]
  star_add a b :=
    induction_on a fun x ↦ induction_on b fun y ↦ by
      rw [← mk_add, ← mk_star, star_add, mk_add, mk_star, mk_star]

noncomputable instance : IsScalarTower R (ExelPardoAlgebra R S) (ExelPardoAlgebra R S) where
  smul_assoc r a b :=
    induction_on a fun x ↦ induction_on b fun y ↦ by
      change (r • mk x) * mk y = r • (mk x * mk y)
      rw [← mk_smul, ← mk_mul, smul_mul_assoc, mk_smul, mk_mul]

noncomputable instance : SMulCommClass R (ExelPardoAlgebra R S) (ExelPardoAlgebra R S) where
  smul_comm r a b :=
    induction_on a fun x ↦ induction_on b fun y ↦ by
      change r • (mk x * mk y) = mk x * (r • mk y)
      rw [← mk_mul, ← mk_smul, ← mk_smul, ← mk_mul, mul_smul_comm]

noncomputable instance : StarModule R (ExelPardoAlgebra R S) where
  star_smul r a :=
    induction_on a fun x ↦ by
      rw [← mk_smul, ← mk_star, star_smul, mk_smul, mk_star]

variable (R S)

/-- Generator $s_\mu := S_\mu + I \in \mathrm{EP}_R(G, \Lambda)$ (`main.tex:185`). -/
noncomputable def s (μ : Λ) : ExelPardoAlgebra R S :=
  mk (FreeEPAlgebra.freeS R μ)

/-- Generator $u_{v, g} := U_{v, g} + I \in \mathrm{EP}_R(G, \Lambda)$ (`main.tex:185`). -/
noncomputable def u (v : Λ) (g : G) : ExelPardoAlgebra R S :=
  mk (FreeEPAlgebra.freeU R v g)

/-- The generating family $\{s_\mu, u_{v, g}\}$ in $\mathrm{EP}_R(G, \Lambda)$ is a
$(G, \Lambda)$-family (Definition 2.4, `main.tex:172, 185`). -/
theorem isExelPardoFamily :
    IsExelPardoFamily S (s R S) (u R S) where
  kp := {
    partial_isometry := fun μ ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.partial_isometry (R := R) (S := S) μ))
      rw [mk_sub, mk_mul, mk_mul, mk_star, sub_eq_zero] at h
      exact h
    ck1_idem := fun hv ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck1_idem (R := R) (S := S) hv))
      rw [mk_sub, mk_mul, sub_eq_zero] at h
      exact h
    ck1_star := fun hv ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck1_star (R := R) (S := S) hv))
      rw [mk_sub, mk_star, sub_eq_zero] at h
      exact h
    ck1_orth := fun hv hw hne ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck1_orth (R := R) (S := S) hv hw hne))
      rw [mk_mul] at h
      exact h
    ck2 := fun hcomp ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck2 (R := R) (S := S) hcomp))
      rw [mk_sub, mk_mul, sub_eq_zero] at h
      exact h
    ck3 := fun μ ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck3 (R := R) (S := S) μ))
      rw [mk_sub, mk_mul, mk_star, sub_eq_zero] at h
      exact h
    ck3_orth := fun hd hne ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck3_orth (R := R) (S := S) hd hne))
      rw [mk_mul, mk_star] at h
      exact h
    ck4 := fun hv n ↦ by
      have h := mk_eq_zero_iff.mpr (.of_gen (.ck4 (R := R) (S := S) hv n))
      rw [mk_sub, mk_sum, sub_eq_zero] at h
      exact h.trans (Finset.sum_congr rfl fun μ _ ↦ by rw [mk_mul, mk_star]; rfl)
  }
  u_of_d_ne_zero := fun g hv ↦
    mk_eq_zero_iff.mpr (.of_gen (.u_of_d_ne_zero g hv))
  u_one := fun hv ↦ by
    have h := mk_eq_zero_iff.mpr (.of_gen (.u_one (R := R) (S := S) hv))
    rw [mk_sub, sub_eq_zero] at h
    exact h
  star_u := fun hv g ↦ by
    have h := mk_eq_zero_iff.mpr (.of_gen (.star_u (R := R) (S := S) hv g))
    rw [mk_sub, mk_star, sub_eq_zero] at h
    exact h
  u_mul_s := fun hv g μ ↦ by
    have h := mk_eq_zero_iff.mpr (.of_gen (.u_mul_s (R := R) (S := S) hv g μ))
    rw [mk_sub, mk_mul, sub_eq_zero] at h
    split_ifs at h ⊢
    · rw [mk_mul] at h; exact h
    · rw [mk_zero] at h; exact h
  u_mul_u := fun hv hw g h_grp ↦ by
    have h := mk_eq_zero_iff.mpr (.of_gen (.u_mul_u (R := R) (S := S) hv hw g h_grp))
    rw [mk_sub, mk_mul, sub_eq_zero] at h
    split_ifs at h ⊢
    · exact h
    · rw [mk_zero] at h; exact h

variable {R S}

private theorem evalStarAlgHom_eq_zero_of_mem {A : Type*} [NonUnitalRing A] [StarRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    {sA : Λ → A} {uA : Λ → G → A} (hEP : IsExelPardoFamily S sA uA)
    {x : FreeEPAlgebra R Λ G} (hx : x ∈ epRelIdeal R S) :
    FreeEPAlgebra.evalStarAlgHom sA uA x = 0 := by
  induction hx with
  | of_gen hgen =>
    cases hgen with
    | partial_isometry μ =>
      simp [hEP.kp.partial_isometry]
    | ck1_idem hv =>
      simp [hEP.kp.ck1_idem hv]
    | ck1_star hv =>
      simp [hEP.kp.ck1_star hv]
    | ck1_orth hv hw hne =>
      simp [hEP.kp.ck1_orth hv hw hne]
    | ck2 h =>
      simp [hEP.kp.ck2 h]
    | ck3 μ =>
      simp [hEP.kp.ck3 μ]
    | ck3_orth hd hne =>
      simp [hEP.kp.ck3_orth hd hne]
    | ck4 hv n =>
      simp [← hEP.kp.ck4 hv n]
    | u_of_d_ne_zero g hv =>
      simp [hEP.u_of_d_ne_zero g hv]
    | u_one hv =>
      simp [hEP.u_one hv]
    | star_u hv g =>
      simp [hEP.star_u hv g]
    | u_mul_s hv g μ =>
      rw [map_sub, map_mul, FreeEPAlgebra.evalStarAlgHom_freeU,
        FreeEPAlgebra.evalStarAlgHom_freeS, hEP.u_mul_s hv g μ]
      split_ifs <;> simp
    | u_mul_u hv hw g h =>
      rw [map_sub, map_mul, FreeEPAlgebra.evalStarAlgHom_freeU,
        FreeEPAlgebra.evalStarAlgHom_freeU, hEP.u_mul_u hv hw g h]
      split_ifs <;> simp
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]
  | smul r _ ih => rw [map_smul, ih, smul_zero]
  | mul_left w _ ih => rw [map_mul, ih, mul_zero]
  | mul_right w _ ih => rw [map_mul, ih, zero_mul]
  | star _ ih => rw [map_star, ih, star_zero]

/-- Universal property of $\mathrm{EP}_R(G, \Lambda)$ (Definition 2.4 & Subsection 2.2,
`main.tex:172, 185`): any Exel-Pardo $(G, \Lambda)$-family `(sA, uA)` in a $*$-algebra $A$ over $R$
induces a non-unital $*$-algebra homomorphism $\mathrm{EP}_R(G, \Lambda) \to⋆ₙₐ[R] A$. -/
noncomputable def lift {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (uA : Λ → G → A) (hEP : IsExelPardoFamily S sA uA) :
    ExelPardoAlgebra R S →⋆ₙₐ[R] A where
  toFun a := Quotient.liftOn' a.quot (FreeEPAlgebra.evalStarAlgHom sA uA) fun x y h ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact evalStarAlgHom_eq_zero_of_mem hEP ((Submodule.quotientRel_def (epRelIdeal R S)).mp h)
  map_smul' r a := induction_on a fun x ↦
    map_smul (FreeEPAlgebra.evalStarAlgHom sA uA) r x
  map_zero' := map_zero (FreeEPAlgebra.evalStarAlgHom sA uA)
  map_add' a b := induction_on a fun x ↦ induction_on b fun y ↦
    map_add (FreeEPAlgebra.evalStarAlgHom sA uA) x y
  map_mul' a b :=
    induction_on a fun x ↦ induction_on b fun y ↦
      map_mul (FreeEPAlgebra.evalStarAlgHom sA uA) x y
  map_star' a :=
    induction_on a fun x ↦
      map_star (FreeEPAlgebra.evalStarAlgHom sA uA) x

@[simp]
theorem lift_mk {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (uA : Λ → G → A) (hEP : IsExelPardoFamily S sA uA)
    (x : FreeEPAlgebra R Λ G) :
    lift sA uA hEP (mk x) = FreeEPAlgebra.evalStarAlgHom sA uA x := by rfl

@[simp]
theorem lift_s {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (uA : Λ → G → A) (hEP : IsExelPardoFamily S sA uA) (μ : Λ) :
    lift sA uA hEP (s R S μ) = sA μ := by
  simp [s]

@[simp]
theorem lift_u {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (uA : Λ → G → A) (hEP : IsExelPardoFamily S sA uA) (v : Λ) (g : G) :
    lift sA uA hEP (u R S v g) = uA v g := by
  simp [u]

/-- Two $*$-algebra homomorphisms out of $\mathrm{EP}_R(G, \Lambda)$ are equal if and only if they
agree on the generators $s_\mu$ ($\mu \in \Lambda$) and $u_{v, g}$ ($v \in \Lambda^0$, $g \in G$).
-/
theorem hom_ext {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    {f g : ExelPardoAlgebra R S →⋆ₙₐ[R] A}
    (hs : ∀ μ : Λ, f (s R S μ) = g (s R S μ))
    (hu : ∀ {v : Λ}, Γ.d v = 0 → ∀ h : G, f (u R S v h) = g (u R S v h)) :
    f = g := by
  have hu_all : ∀ (v : Λ) (h : G), f (u R S v h) = g (u R S v h) := by
    intro v h
    by_cases hv : Γ.d v = 0
    · exact hu hv h
    · rw [(isExelPardoFamily R S).u_of_d_ne_zero h hv, map_zero, map_zero]
  have hsym : ∀ a : EPSymbol Λ G,
      f (mk (MonoidAlgebra.single (.ofSym a) 1)) =
        g (mk (MonoidAlgebra.single (.ofSym a) 1)) := by
    intro a
    cases a with
    | s μ => exact hs μ
    | sStar μ =>
      have hstar : (mk (MonoidAlgebra.single (.ofSym (.sStar μ)) 1) : ExelPardoAlgebra R S) =
          star (s R S μ) := by
        rw [← FreeEPAlgebra.star_freeS, mk_star]; rfl
      rw [hstar, map_star, map_star, hs μ]
    | u v h => exact hu_all v h
    | uStar v h =>
      have hstar : (mk (MonoidAlgebra.single (.ofSym (.uStar v h)) 1) : ExelPardoAlgebra R S) =
          star (u R S v h) := by
        rw [← FreeEPAlgebra.star_freeU, mk_star]; rfl
      rw [hstar, map_star, map_star, hu_all v h]
  have hword : ∀ w : EPWord Λ G,
      f (mk (MonoidAlgebra.single w 1)) = g (mk (MonoidAlgebra.single w 1)) := by
    intro w
    induction w with
    | ofSym a => exact hsym a
    | cons a w ih =>
      have hmul : MonoidAlgebra.single (.cons a w) (1 : R) =
          MonoidAlgebra.single (.ofSym a) 1 * MonoidAlgebra.single w 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul, EPWord.ofSym_mul]
      rw [hmul, mk_mul, map_mul, map_mul, hsym a, ih]
  ext a
  refine induction_on a fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [mk_zero, map_zero, map_zero]
  | add x y hx hy => rw [mk_add, map_add, map_add, hx, hy]
  | single w r =>
    have hsmul : MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, mk_smul, map_smul, map_smul, hword w]

theorem lift_unique {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    (sA : Λ → A) (uA : Λ → G → A) (hEP : IsExelPardoFamily S sA uA)
    (f : ExelPardoAlgebra R S →⋆ₙₐ[R] A)
    (hs : ∀ μ : Λ, f (s R S μ) = sA μ)
    (hu : ∀ {v : Λ}, Γ.d v = 0 → ∀ g : G, f (u R S v g) = uA v g) :
    f = lift sA uA hEP :=
  hom_ext (fun μ ↦ (hs μ).trans (lift_s sA uA hEP μ).symm)
    (fun hv g ↦ (hu hv g).trans (lift_u sA uA hEP _ g).symm)

/-! ## Section 2.2: Spanning monomials and Proposition 2.7 -/

variable (R S)

/-- A spanning monomial $s_\mu u_{s(\mu), g} s_\nu^* \in \mathrm{EP}_R(G, \Lambda)$
(`main.tex:212`). -/
noncomputable def monomial (μ : Λ) (g : G) (ν : Λ) : ExelPardoAlgebra R S :=
  s R S μ * u R S (Γ.s μ) g * star (s R S ν)

theorem monomial_def (μ : Λ) (g : G) (ν : Λ) :
    monomial R S μ g ν = s R S μ * u R S (Γ.s μ) g * star (s R S ν) := by
  rfl

/-- The set of spanning monomials
$\{s_\mu u_{s(\mu), g} s_\nu^* : g \in G, \mu, \nu \in \Lambda, s(\mu) = g \cdot s(\nu)\}$
(`main.tex:212`, eq. `(2.1)`). -/
def spanningMonomialSet : Set (ExelPardoAlgebra R S) :=
  { a | ∃ (μ : Λ) (g : G) (ν : Λ), Γ.s μ = S.act g (Γ.s ν) ∧ a = monomial R S μ g ν }

/-- The $R$-submodule of $\mathrm{EP}_R(G, \Lambda)$ spanned by `spanningMonomialSet R S`. -/
noncomputable def spanMonomials : Submodule R (ExelPardoAlgebra R S) :=
  Submodule.span R (spanningMonomialSet R S)

/-- The $n$-th homogeneous component $\mathrm{EP}_R(G, \Lambda)_n$ (`main.tex:388`):
$$\mathrm{EP}_R(G, \Lambda)_n := \mathrm{span}_R \{s_\mu u_{s(\mu), g} s_\nu^* :
  g \in G,\, \mu, \nu \in \Lambda,\, s(\mu) = g \cdot s(\nu),\, d(\mu) - d(\nu) = n\}.$$ -/
noncomputable def homogeneousSubmodule (n : Fin k → ℤ) :
    Submodule R (ExelPardoAlgebra R S) :=
  Submodule.span R
    { a | ∃ (μ : Λ) (g : G) (ν : Λ),
        Γ.s μ = S.act g (Γ.s ν) ∧
          degToInt (Γ.d μ) - degToInt (Γ.d ν) = n ∧
          a = monomial R S μ g ν }

variable {R S}

theorem monomial_mem_spanningMonomialSet {μ : Λ} {g : G} {ν : Λ}
    (h : Γ.s μ = S.act g (Γ.s ν)) :
    monomial R S μ g ν ∈ spanningMonomialSet R S :=
  ⟨μ, g, ν, h, rfl⟩

theorem monomial_mem_spanMonomials {μ : Λ} {g : G} {ν : Λ}
    (h : Γ.s μ = S.act g (Γ.s ν)) :
    monomial R S μ g ν ∈ spanMonomials R S :=
  Submodule.subset_span (monomial_mem_spanningMonomialSet h)

theorem monomial_mem_homogeneousSubmodule {μ : Λ} {g : G} {ν : Λ} {n : Fin k → ℤ}
    (hs : Γ.s μ = S.act g (Γ.s ν)) (hd : degToInt (Γ.d μ) - degToInt (Γ.d ν) = n) :
    monomial R S μ g ν ∈ homogeneousSubmodule R S n :=
  Submodule.subset_span ⟨μ, g, ν, hs, hd, rfl⟩

theorem homogeneousSubmodule_le_spanMonomials (n : Fin k → ℤ) :
    homogeneousSubmodule R S n ≤ spanMonomials R S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨μ, g, ν, hs, _, rfl⟩
  exact monomial_mem_spanMonomials hs

/-- Multiplication of homogeneous components satisfies
$\mathrm{EP}_R(G, \Lambda)_{n_1} \cdot \mathrm{EP}_R(G, \Lambda)_{n_2} \subseteq
\mathrm{EP}_R(G, \Lambda)_{n_1 + n_2}$ (`main.tex:218-224, 382`). -/
theorem mul_mem_homogeneousSubmodule {n₁ n₂ : Fin k → ℤ}
    {a b : ExelPardoAlgebra R S}
    (ha : a ∈ homogeneousSubmodule R S n₁) (hb : b ∈ homogeneousSubmodule R S n₂) :
    a * b ∈ homogeneousSubmodule R S (n₁ + n₂) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, hμν, hd₁, rfl⟩
    induction hb using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨α, h, β, hαβ, hd₂, rfl⟩
      rw [monomial_def, monomial_def,
        (isExelPardoFamily R S).monomial_mul_monomial μ ν α β g h hμν hαβ]
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      rw [Γ.mem_minExtFinset, Γ.mem_minExt] at hp
      rcases hp with ⟨hr1, hr2, hcomp, _⟩
      have hs_comp : Γ.s (Γ.comp ν p.1) = Γ.s (Γ.comp α p.2) := congrArg Γ.s hcomp
      rw [Γ.s_comp hr1, Γ.s_comp hr2] at hs_comp
      have hs_μg : Γ.s μ = Γ.r (S.act g p.1) := by rw [S.r_act, hμν, hr1]
      have hs_βh : Γ.s β = Γ.r (S.act h⁻¹ p.2) := by
        rw [S.r_act, ← hr2, ← S.act_inv_act h (Γ.s β), ← hαβ]
      have hsource_new :
          Γ.s (Γ.comp μ (S.act g p.1)) =
            S.act (S.phi g p.1 * (S.phi h⁻¹ p.2)⁻¹)
              (Γ.s (Γ.comp β (S.act h⁻¹ p.2))) := by
        rw [Γ.s_comp hs_μg, Γ.s_comp hs_βh, S.s_act, S.s_act, ← S.mul_act, ← hs_comp]
        have hphi1 := S.phi_act_s h⁻¹ p.2
        have hphi2 : S.act ((S.phi h⁻¹ p.2)⁻¹ * h⁻¹) (Γ.s p.1) = Γ.s p.1 := by
          rw [S.mul_act, hs_comp, ← hphi1, S.act_inv_act]
        rw [mul_assoc, S.mul_act, hphi2, S.phi_act_s]
      have hd_comp : Γ.d (Γ.comp ν p.1) = Γ.d (Γ.comp α p.2) := congrArg Γ.d hcomp
      rw [Γ.d_comp hr1, Γ.d_comp hr2] at hd_comp
      have hdeg_new :
          degToInt (Γ.d (Γ.comp μ (S.act g p.1))) -
              degToInt (Γ.d (Γ.comp β (S.act h⁻¹ p.2))) = n₁ + n₂ := by
        rw [Γ.d_comp hs_μg, Γ.d_comp hs_βh, S.d_act, S.d_act, degToInt_add, degToInt_add, ← hd₁,
          ← hd₂]
        have hdeg_eq : degToInt (Γ.d ν) + degToInt (Γ.d p.1) =
            degToInt (Γ.d α) + degToInt (Γ.d p.2) := by
          rw [← degToInt_add, ← degToInt_add, hd_comp]
        ext i
        have hi := congrFun hdeg_eq i
        dsimp at hi ⊢
        omega
      exact monomial_mem_homogeneousSubmodule hsource_new hdeg_new
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add y₁ y₂ _ _ ih₁ ih₂ =>
      rw [mul_add]
      exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ c ih
  | zero =>
    rw [zero_mul]
    exact Submodule.zero_mem _
  | add x₁ x₂ _ _ ih₁ ih₂ =>
    rw [add_mul]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ c ih

theorem star_mem_homogeneousSubmodule {n : Fin k → ℤ} {a : ExelPardoAlgebra R S}
    (ha : a ∈ homogeneousSubmodule R S n) :
    star a ∈ homogeneousSubmodule R S (-n) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨μ, g, ν, hμν, hd, rfl⟩
    rw [monomial_def, (isExelPardoFamily R S).star_monomial]
    have hact : S.act g⁻¹ (Γ.s μ) = Γ.s ν := by
      rw [hμν, S.act_inv_act]
    rw [hact]
    have hdeg : degToInt (Γ.d ν) - degToInt (Γ.d μ) = -n := by
      rw [← hd, neg_sub]
    exact monomial_mem_homogeneousSubmodule hact.symm hdeg
  | zero =>
    rw [star_zero]
    exact Submodule.zero_mem _
  | add x y _ _ ih₁ ih₂ =>
    rw [star_add]
    exact Submodule.add_mem _ ih₁ ih₂
  | smul c x _ ih =>
    rw [star_smul]
    exact Submodule.smul_mem _ (star c) ih

theorem s_mem_homogeneousSubmodule (μ : Λ) :
    s R S μ ∈ homogeneousSubmodule R S (degToInt (Γ.d μ)) := by
  rw [(isExelPardoFamily R S).s_eq_monomial μ]
  have hs : Γ.s μ = S.act 1 (Γ.s (Γ.s μ)) := by
    rw [S.one_act, Γ.s_s]
  have hd : degToInt (Γ.d μ) - degToInt (Γ.d (Γ.s μ)) = degToInt (Γ.d μ) := by
    rw [Γ.d_s, degToInt_zero, sub_zero]
  exact monomial_mem_homogeneousSubmodule hs hd

theorem u_mem_homogeneousSubmodule (v : Λ) (g : G) :
    u R S v g ∈ homogeneousSubmodule R S 0 := by
  by_cases hv : Γ.d v = 0
  · have hsv : Γ.s v = v := Γ.s_of_d_eq_zero hv
    have hgv : Γ.d (S.act g⁻¹ v) = 0 := by rw [S.d_act]; exact hv
    have hsgv : Γ.s (S.act g⁻¹ v) = S.act g⁻¹ v := Γ.s_of_d_eq_zero hgv
    have hs : Γ.s v = S.act g (Γ.s (S.act g⁻¹ v)) := by
      rw [hsv, hsgv, S.act_act_inv]
    have hd : degToInt (Γ.d v) - degToInt (Γ.d (S.act g⁻¹ v)) = 0 := by
      rw [hv, hgv, sub_self]
    have heq : u R S v g = monomial R S v g (S.act g⁻¹ v) := by
      rw [monomial_def, hsv, ← (isExelPardoFamily R S).u_eq_monomial hv g]
    rw [heq]
    exact monomial_mem_homogeneousSubmodule hs hd
  · rw [(isExelPardoFamily R S).u_of_d_ne_zero g hv]
    exact Submodule.zero_mem _

private theorem ofSym_mem_homogeneousSubmodule (a : EPSymbol Λ G) :
    (mk (MonoidAlgebra.single (.ofSym a) 1) : ExelPardoAlgebra R S) ∈
      homogeneousSubmodule R S (a.deg Γ) := by
  cases a with
  | s μ => exact s_mem_homogeneousSubmodule μ
  | sStar μ =>
    have hstar : (mk (MonoidAlgebra.single (.ofSym (.sStar μ)) 1) : ExelPardoAlgebra R S) =
        star (s R S μ) := by
      rw [← FreeEPAlgebra.star_freeS, mk_star]; rfl
    rw [hstar]
    exact star_mem_homogeneousSubmodule (s_mem_homogeneousSubmodule μ)
  | u v g => exact u_mem_homogeneousSubmodule v g
  | uStar v g =>
    have hstar : (mk (MonoidAlgebra.single (.ofSym (.uStar v g)) 1) : ExelPardoAlgebra R S) =
        star (u R S v g) := by
      rw [← FreeEPAlgebra.star_freeU, mk_star]; rfl
    rw [hstar]
    simpa [EPSymbol.deg] using star_mem_homogeneousSubmodule (u_mem_homogeneousSubmodule v g)

/-- Every word $w \in X$ maps into the homogeneous submodule of degree $\theta(w)$
(`main.tex:226-228, 393-396`). -/
theorem word_mem_homogeneousSubmodule (w : EPWord Λ G) :
    (mk (MonoidAlgebra.single w 1) : ExelPardoAlgebra R S) ∈
      homogeneousSubmodule R S (w.deg Γ) := by
  induction w with
  | ofSym a => exact ofSym_mem_homogeneousSubmodule a
  | cons a w ih =>
    have hmul : MonoidAlgebra.single (.cons a w) (1 : R) =
        MonoidAlgebra.single (.ofSym a) 1 * MonoidAlgebra.single w 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul, EPWord.ofSym_mul]
    rw [hmul, mk_mul, EPWord.deg_cons]
    exact mul_mem_homogeneousSubmodule (ofSym_mem_homogeneousSubmodule a) ih

/-- Image of `projDeg Γ n x` in $\mathrm{EP}_R(G, \Lambda)$ lies in
`homogeneousSubmodule R S n`. -/
theorem mk_projDeg_mem_homogeneousSubmodule (n : Fin k → ℤ) (x : FreeEPAlgebra R Λ G) :
    (mk (FreeEPAlgebra.projDeg Γ n x) : ExelPardoAlgebra R S) ∈
      homogeneousSubmodule R S n := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, mk_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [map_add, mk_add]
    exact Submodule.add_mem _ hx hy
  | single w r =>
    rw [FreeEPAlgebra.projDeg_single]
    split_ifs with h
    · subst h
      have hsmul : MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : R) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsmul, mk_smul]
      exact Submodule.smul_mem _ r (word_mem_homogeneousSubmodule w)
    · rw [mk_zero]
      exact Submodule.zero_mem _

/-- Proposition 2.7 (`main.tex:209-229`, ):
$$\mathrm{EP}_R(G, \Lambda) = \mathrm{span}_R \{s_\mu u_{s(\mu), g} s_\nu^* :
  g \in G,\, \mu, \nu \in \Lambda,\, s(\mu) = g \cdot s(\nu)\}.$$ -/
theorem span_monomials_eq_top :
    spanMonomials R S = ⊤ := by
  rw [eq_top_iff]
  rintro a -
  refine induction_on a fun x ↦ ?_
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    rw [mk_zero]
    exact Submodule.zero_mem _
  | add x y hx hy =>
    rw [mk_add]
    exact Submodule.add_mem _ hx hy
  | single w r =>
    have hsmul : MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : R) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, mk_smul]
    exact Submodule.smul_mem _ r
      (homogeneousSubmodule_le_spanMonomials (w.deg Γ) (word_mem_homogeneousSubmodule w))


end ExelPardoAlgebra

end

end Papers.arxiv_2202_06906
