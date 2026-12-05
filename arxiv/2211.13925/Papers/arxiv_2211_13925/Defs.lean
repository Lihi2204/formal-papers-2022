module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shibsankar Das, Krishna Gopal Benerjee,
   Adrish Banerjee, "On DNA Codes Over the Non-Chain Ring
   $\mathbb{Z}_4+u\mathbb{Z}_4+u^2\mathbb{Z}_4$ with $u^3=1$", arXiv:2211.13925 (v1),
   https://arxiv.org/abs/2211.13925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.InformationTheory.Coding.Basic

/-!
# Definitions: The Ring $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$ and Linear Codes

This module defines the 64-element commutative non-chain ring
$R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$ with $u^3 = 1$ (`RingR`), its algebraic
operations and involutions (`u`, `ofZMod`, `rev`, `conj`, `twoAll`), and the row submodule
`rowCode` of a generator matrix over `R` using the canonical carrier `TauCeti.LinearCode`.

## Main declarations

* `Papers.arxiv_2211_13925.RingR`: the ring $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$
  ($u^3 = 1$), with `CommRing`, `Fintype`, and `DecidableEq` instances.
* `Papers.arxiv_2211_13925.RingR.u`, `Papers.arxiv_2211_13925.RingR.ofZMod`,
  `Papers.arxiv_2211_13925.RingR.rev`, `Papers.arxiv_2211_13925.RingR.conj`,
  `Papers.arxiv_2211_13925.RingR.twoAll`.
* `Papers.arxiv_2211_13925.rowCode`: the row submodule of a generator matrix over $R$ on
  `TauCeti.LinearCode RingR (Fin n)`.
-/

@[expose] public section

namespace Papers.arxiv_2211_13925

open Matrix Submodule

/-! ### 1. The finite non-chain ring $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$ -/

/-- An element $x = a + bu + cu^2$ of the ring $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$
with $u^3 = 1$, represented by its unique coefficients $a, b, c \in \mathbb{Z}_4$. -/
@[ext]
structure RingR where
  /-- The constant coefficient $a \in \mathbb{Z}_4$. -/
  a : ZMod 4
  /-- The $u$-coefficient $b \in \mathbb{Z}_4$. -/
  b : ZMod 4
  /-- The $u^2$-coefficient $c \in \mathbb{Z}_4$. -/
  c : ZMod 4
  deriving DecidableEq

namespace RingR

/-- Equivalence between `RingR` and `(ZMod 4 × ZMod 4) × ZMod 4` for finite enumeration. -/
def equivProd : RingR ≃ (ZMod 4 × ZMod 4) × ZMod 4 where
  toFun x := ((x.a, x.b), x.c)
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype RingR :=
  Fintype.ofEquiv ((ZMod 4 × ZMod 4) × ZMod 4) equivProd.symm

/-- Universal quantification over `RingR` reduces to the three coefficients in `ZMod 4`. -/
theorem forall_iff {P : RingR → Prop} :
    (∀ x : RingR, P x) ↔ ∀ a b c : ZMod 4, P ⟨a, b, c⟩ :=
  ⟨fun h a b c ↦ h ⟨a, b, c⟩, fun h ⟨a, b, c⟩ ↦ h a b c⟩

/-- Existential quantification over `RingR` reduces to the three coefficients in `ZMod 4`. -/
theorem exists_iff {P : RingR → Prop} :
    (∃ x : RingR, P x) ↔ ∃ a b c : ZMod 4, P ⟨a, b, c⟩ :=
  ⟨fun ⟨⟨a, b, c⟩, h⟩ ↦ ⟨a, b, c, h⟩, fun ⟨a, b, c, h⟩ ↦ ⟨⟨a, b, c⟩, h⟩⟩

/-- The cardinality of $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$ is $64$. -/
@[simp]
theorem card_eq : Fintype.card RingR = 64 := by
  rw [Fintype.card_congr equivProd]
  decide

instance instZero : Zero RingR := ⟨⟨0, 0, 0⟩⟩
instance instOne : One RingR := ⟨⟨1, 0, 0⟩⟩
instance instAdd : Add RingR := ⟨fun x y ↦ ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
instance instNeg : Neg RingR := ⟨fun x ↦ ⟨-x.a, -x.b, -x.c⟩⟩
instance instSub : Sub RingR := ⟨fun x y ↦ ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩

/-- Multiplication in $R = \mathbb{Z}_4[u]/\langle u^3 - 1\rangle$ given by cyclic convolution of
coefficients modulo $u^3 = 1$. -/
instance instMul : Mul RingR :=
  ⟨fun x y ↦
    ⟨x.a * y.a + x.b * y.c + x.c * y.b,
     x.a * y.b + x.b * y.a + x.c * y.c,
     x.a * y.c + x.b * y.b + x.c * y.a⟩⟩

@[simp] theorem zero_a : (0 : RingR).a = 0 := rfl
@[simp] theorem zero_b : (0 : RingR).b = 0 := rfl
@[simp] theorem zero_c : (0 : RingR).c = 0 := rfl

@[simp] theorem one_a : (1 : RingR).a = 1 := rfl
@[simp] theorem one_b : (1 : RingR).b = 0 := rfl
@[simp] theorem one_c : (1 : RingR).c = 0 := rfl

@[simp] theorem add_a (x y : RingR) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : RingR) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : RingR) : (x + y).c = x.c + y.c := rfl

@[simp] theorem neg_a (x : RingR) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : RingR) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : RingR) : (-x).c = -x.c := rfl

@[simp] theorem sub_a (x y : RingR) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : RingR) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : RingR) : (x - y).c = x.c - y.c := rfl

@[simp] theorem mul_a (x y : RingR) : (x * y).a = x.a * y.a + x.b * y.c + x.c * y.b := rfl
@[simp] theorem mul_b (x y : RingR) : (x * y).b = x.a * y.b + x.b * y.a + x.c * y.c := rfl
@[simp] theorem mul_c (x y : RingR) : (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a := rfl

instance instCommRing : CommRing RingR where
  add := (· + ·)
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero := 0
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := Sub.sub
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  mul := (· * ·)
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one := 1
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring

/-- The generator $u \in R$ satisfying $u^3 = 1$. -/
def u : RingR := ⟨0, 1, 0⟩

@[simp] theorem u_a : u.a = 0 := rfl
@[simp] theorem u_b : u.b = 1 := rfl
@[simp] theorem u_c : u.c = 0 := rfl

/-- In $R$, $u^2 = (0, 0, 1)$. -/
theorem u_sq : u ^ 2 = (⟨0, 0, 1⟩ : RingR) := by
  decide

/-- The defining relation $u^3 = 1$ of $R = \mathbb{Z}_4 + u\mathbb{Z}_4 + u^2\mathbb{Z}_4$. -/
@[simp]
theorem u_cube : u ^ 3 = 1 := by
  decide

/-- The canonical embedding $\mathbb{Z}_4 \hookrightarrow R$, $a \mapsto a + 0u + 0u^2$. -/
def ofZMod : ZMod 4 →+* RingR where
  toFun a := ⟨a, 0, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] theorem ofZMod_a (a : ZMod 4) : (ofZMod a).a = a := rfl
@[simp] theorem ofZMod_b (a : ZMod 4) : (ofZMod a).b = 0 := rfl
@[simp] theorem ofZMod_c (a : ZMod 4) : (ofZMod a).c = 0 := rfl

/-- Element reversal $x^r = c + bu + au^2$ for $x = a + bu + cu^2 \in R$
(Section III-A, line 197). -/
def rev (x : RingR) : RingR := ⟨x.c, x.b, x.a⟩

@[simp] theorem rev_a (x : RingR) : x.rev.a = x.c := rfl
@[simp] theorem rev_b (x : RingR) : x.rev.b = x.b := rfl
@[simp] theorem rev_c (x : RingR) : x.rev.c = x.a := rfl

@[simp]
theorem rev_rev (x : RingR) : x.rev.rev = x := by
  ext <;> rfl

@[simp]
theorem rev_zero : (0 : RingR).rev = 0 := rfl

@[simp]
theorem rev_add (x y : RingR) : (x + y).rev = x.rev + y.rev := by
  ext <;> rfl

@[simp]
theorem rev_neg (x : RingR) : (-x).rev = -x.rev := by
  ext <;> rfl

@[simp]
theorem rev_sub (x y : RingR) : (x - y).rev = x.rev - y.rev := by
  ext <;> rfl

/-- The ring automorphism $\bar{x} = a + cu + bu^2$ induced by $u \mapsto u^2, u^2 \mapsto u$,
satisfying $x^r = u^2 \bar{x}$ and $(a x)^r = \bar{a} x^r$. -/
def conj (x : RingR) : RingR := ⟨x.a, x.c, x.b⟩

@[simp] theorem conj_a (x : RingR) : x.conj.a = x.a := rfl
@[simp] theorem conj_b (x : RingR) : x.conj.b = x.c := rfl
@[simp] theorem conj_c (x : RingR) : x.conj.c = x.b := rfl

@[simp]
theorem conj_conj (x : RingR) : x.conj.conj = x := by
  ext <;> rfl

@[simp]
theorem conj_zero : (0 : RingR).conj = 0 := rfl

@[simp]
theorem conj_one : (1 : RingR).conj = 1 := rfl

@[simp]
theorem conj_add (x y : RingR) : (x + y).conj = x.conj + y.conj := by
  ext <;> rfl

@[simp]
theorem conj_mul (x y : RingR) : (x * y).conj = x.conj * y.conj := by
  ext <;> simp <;> ring

@[simp]
theorem conj_ofZMod (a : ZMod 4) : (ofZMod a).conj = ofZMod a := rfl

/-- The special complement-shift element $2 + 2u + 2u^2 \in R$ appearing in Equation (1) and
Theorem 1. -/
def twoAll : RingR := ⟨2, 2, 2⟩

@[simp]
theorem twoAll_add_twoAll : twoAll + twoAll = 0 := by
  decide

@[simp]
theorem twoAll_rev : twoAll.rev = twoAll := rfl

end RingR

/-- The row submodule $\langle G \rangle = \left\{\sum_{i=1}^k a_i \cdot \mathbf{g}_i :
a_i \in R\right\}$ of a $k \times n$ generator matrix $G$ over $R$, represented on the canonical
carrier `TauCeti.LinearCode RingR (Fin n)` (Section II, line 105). -/
def rowCode {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR) :
    TauCeti.LinearCode RingR (Fin n) :=
  LinearMap.range G.vecMulLinear

/-- Definitional expansion of `rowCode`. -/
theorem rowCode_def {k n : ℕ} (G : Matrix (Fin k) (Fin n) RingR) :
    rowCode G = LinearMap.range G.vecMulLinear := by
  rfl

end Papers.arxiv_2211_13925
