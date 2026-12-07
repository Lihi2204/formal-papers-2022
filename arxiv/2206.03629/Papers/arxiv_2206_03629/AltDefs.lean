module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Harrathi, S. Mabrouk, O. Ncib, S.
   Silvestrov, "Malcev Yang-Baxter equation, weighted $\mathcal{O}$-operators on Malcev algebras
   and post-Malcev algebras", arXiv:2206.03629v1, https://arxiv.org/abs/2206.03629. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.Malcev.Alternative
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Alternative Bimodules, Pre-Alternative Algebras, and Post-Alternative Algebras

Foundational definitions, algebraic typeclasses, carrier wrappers, and projection/unfolding APIs
under standard Lean axioms for alternative bimodules, $A$-bimodule alternative algebras,
pre-alternative algebras, post-alternative algebras, and $\lambda$-weighted alternative
$\mathcal{O}$-operators and Rota–Baxter operators in Harrathi, Mabrouk, Ncib, and Silvestrov
(`arXiv:2206.03629v1`):

1. **Alternative bimodules, module-algebras, and semidirect products**: Schafer's alternative
   bimodules (`IsAltBimodule`), $A$-bimodule alternative algebras (`IsAltBimoduleAlgebra`), and the
   alternative semidirect product (`AltSemidirect`).
2. **Pre-alternative algebras**: `PreAltRing`, `PreAltAlgebra`, the literal second-axiom predicate
   `SatisfiesLiteralPreAltTwo`, and the associated total-product wrapper `PreAltTotal`.
3. **Post-alternative algebras and $\lambda$-weighted $\mathcal{O}$-operators**: `PostAltRing`,
   `PostAltAlgebra`, the literal eighth-axiom predicate `SatisfiesLiteralPostAltEight`, the
   underlying alternative carrier `PostAltDot`, the associated total alternative carrier
   `PostAltAssoc`, left and right multiplication operators `leftMulEnd` and `rightMulEnd`,
   $\lambda$-weighted alternative $\mathcal{O}$-operators `IsWeightedAltOOp`, and
   $\lambda$-weighted alternative Rota–Baxter operators `IsAltRotaBaxterOp`.

## Main declarations

- `Papers.arxiv_2206_03629.IsAltBimodule`, `Papers.arxiv_2206_03629.IsAltBimoduleAlgebra`,
  `Papers.arxiv_2206_03629.AltSemidirect`
- `Papers.arxiv_2206_03629.PreAltRing`, `Papers.arxiv_2206_03629.PreAltAlgebra`,
  `Papers.arxiv_2206_03629.SatisfiesLiteralPreAltTwo`,
  `Papers.arxiv_2206_03629.PreAltTotal`
- `Papers.arxiv_2206_03629.PostAltRing`, `Papers.arxiv_2206_03629.PostAltAlgebra`,
  `Papers.arxiv_2206_03629.SatisfiesLiteralPostAltEight`,
  `Papers.arxiv_2206_03629.PostAltDot`, `Papers.arxiv_2206_03629.PostAltAssoc`,
  `Papers.arxiv_2206_03629.leftMulEnd`, `Papers.arxiv_2206_03629.rightMulEnd`,
  `Papers.arxiv_2206_03629.IsWeightedAltOOp`, `Papers.arxiv_2206_03629.IsAltRotaBaxterOp`

## Source correspondence

- `main.tex`:
  - Section 3.1, Definitions 3.2–3.3 — `IsAltBimodule`, `PreAltRing`, `PreAltAlgebra`,
    `SatisfiesLiteralPreAltTwo`, `PreAltTotal`
  - Section 3.2, Definitions 3.4–3.6 (Eqs. (3.12)–(3.15), Eqs. (3.17)–(3.26), Eqs. (3.28)–(3.29))
    and Proposition 3.3 — `IsAltBimoduleAlgebra`,
    `AltSemidirect`, `PostAltRing`, `PostAltAlgebra`, `SatisfiesLiteralPostAltEight`,
    `PostAltDot`, `PostAltAssoc`, `leftMulEnd`, `rightMulEnd`, `IsWeightedAltOOp`,
    `IsAltRotaBaxterOp`
-/

public section

namespace Papers.arxiv_2206_03629

universe u v

private lemma zero_op_of_biadd' {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op (x + y) z = op x z + op y z) (x : M) : op 0 x = 0 :=
  add_left_cancel (by rw [← h 0 0 x, zero_add, add_zero])

private lemma op_zero_of_biadd' {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op x (y + z) = op x y + op x z) (x : M) : op x 0 = 0 :=
  add_left_cancel (by rw [← h x 0 0, zero_add, add_zero])

private lemma neg_op_of_biadd' {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op (x + y) z = op x z + op y z) (x y : M) : op (-x) y = -op x y :=
  eq_neg_of_add_eq_zero_left (by rw [← h (-x) x y, neg_add_cancel, zero_op_of_biadd' op h])

private lemma op_neg_of_biadd' {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op x (y + z) = op x y + op x z) (x y : M) : op x (-y) = -op x y :=
  eq_neg_of_add_eq_zero_left (by rw [← h x (-y) y, neg_add_cancel, op_zero_of_biadd' op h])

private lemma sub_op_of_biadd' {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op (x + y) z = op x z + op y z) (x y z : M) :
    op (x - y) z = op x z - op y z := by
  rw [sub_eq_add_neg, h, neg_op_of_biadd' op h, ← sub_eq_add_neg]

private lemma op_sub_of_biadd' {M : Type*} [AddCommGroup M] (op : M → M → M)
    (h : ∀ x y z : M, op x (y + z) = op x y + op x z) (x y z : M) :
    op x (y - z) = op x y - op x z := by
  rw [sub_eq_add_neg, h, op_neg_of_biadd' op h, ← sub_eq_add_neg]

/-! ### 1. Alternative bimodules, module-algebras, and semidirect products -/

/-- An *alternative bimodule* (or *representation*) of a non-unital alternative `R`-algebra `A` on
an `R`-module `V` consists of `R`-linear maps `l, r : A →ₗ[R] Module.End R V` satisfying Schafer's
four bimodule identities. -/
structure IsAltBimodule (R : Type*) {A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [AddCommGroup V] [Module R V] (l r : A →ₗ[R] Module.End R V) : Prop where
  /-- Right alternativity identity `r x ∘ₗ r y + r y ∘ₗ r x - r (x * y) - r (y * x) = 0`. -/
  right_alt : ∀ x y : A, r x ∘ₗ r y + r y ∘ₗ r x - r (x * y) - r (y * x) = 0
  /-- Left alternativity identity `l (x * y) + l (y * x) - l x ∘ₗ l y - l y ∘ₗ l x = 0`. -/
  left_alt : ∀ x y : A, l (x * y) + l (y * x) - l x ∘ₗ l y - l y ∘ₗ l x = 0
  /-- First mixed identity `l (x * y) + r y ∘ₗ l x - l x ∘ₗ l y - l x ∘ₗ r y = 0`. -/
  left_right_one : ∀ x y : A, l (x * y) + r y ∘ₗ l x - l x ∘ₗ l y - l x ∘ₗ r y = 0
  /-- Second mixed identity `r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r y - r (x * y) = 0`. -/
  left_right_two : ∀ x y : A, r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r y - r (x * y) = 0

theorem isAltBimodule_iff {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [AddCommGroup V] [Module R V] {l r : A →ₗ[R] Module.End R V} :
    IsAltBimodule R l r ↔
      (∀ x y : A, r x ∘ₗ r y + r y ∘ₗ r x - r (x * y) - r (y * x) = 0) ∧
      (∀ x y : A, l (x * y) + l (y * x) - l x ∘ₗ l y - l y ∘ₗ l x = 0) ∧
      (∀ x y : A, l (x * y) + r y ∘ₗ l x - l x ∘ₗ l y - l x ∘ₗ r y = 0) ∧
      (∀ x y : A, r y ∘ₗ l x + r y ∘ₗ r x - l x ∘ₗ r y - r (x * y) = 0) :=
  ⟨fun h ↦ ⟨h.right_alt, h.left_alt, h.left_right_one, h.left_right_two⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

section IsAltBimoduleEval

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [AddCommGroup V] [Module R V] {l r : A →ₗ[R] Module.End R V}

/-- Pointwise evaluation of `IsAltBimodule.right_alt`. -/
theorem IsAltBimodule.right_alt_apply (h : IsAltBimodule R l r) (x y : A) (v : V) :
    r x (r y v) + r y (r x v) - r (x * y) v - r (y * x) v = 0 := by
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    using congrArg (fun f : Module.End R V ↦ f v) (h.right_alt x y)

/-- Pointwise evaluation of `IsAltBimodule.left_alt`. -/
theorem IsAltBimodule.left_alt_apply (h : IsAltBimodule R l r) (x y : A) (v : V) :
    l (x * y) v + l (y * x) v - l x (l y v) - l y (l x v) = 0 := by
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    using congrArg (fun f : Module.End R V ↦ f v) (h.left_alt x y)

/-- Pointwise evaluation of `IsAltBimodule.left_right_one`. -/
theorem IsAltBimodule.left_right_one_apply (h : IsAltBimodule R l r) (x y : A) (v : V) :
    l (x * y) v + r y (l x v) - l x (l y v) - l x (r y v) = 0 := by
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    using congrArg (fun f : Module.End R V ↦ f v) (h.left_right_one x y)

/-- Pointwise evaluation of `IsAltBimodule.left_right_two`. -/
theorem IsAltBimodule.left_right_two_apply (h : IsAltBimodule R l r) (x y : A) (v : V) :
    r y (l x v) + r y (r x v) - l x (r y v) - r (x * y) v = 0 := by
  simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply]
    using congrArg (fun f : Module.End R V ↦ f v) (h.left_right_two x y)

end IsAltBimoduleEval

/-- An *$A$-bimodule alternative algebra* over `R` consists of an alternative `R`-algebra `V`
equipped with an `A`-bimodule `(l, r)` satisfying the four compatibility conditions with
multiplication in `V`. -/
structure IsAltBimoduleAlgebra (R : Type*) {A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [NonUnitalNonAssocRing V] [Module R V] (l r : A →ₗ[R] Module.End R V) : Prop where
  /-- The pair `(l, r)` is an alternative bimodule of `A` on `V`. -/
  isAltBimodule : IsAltBimodule R l r
  /-- Symmetrized right-action associator compatibility on `V`. -/
  right_mul_comm_sum : ∀ (x : A) (a b : V),
    r x (a * b) - a * r x b + r x (b * a) - b * r x a = 0
  /-- Symmetrized left-action associator compatibility on `V`. -/
  left_mul_comm_sum : ∀ (x : A) (a b : V),
    l x a * b - l x (a * b) + l x b * a - l x (b * a) = 0
  /-- First mixed compatibility identity on `V`. -/
  mixed_mul_one : ∀ (x : A) (a b : V),
    l x a * b - a * l x b + r x a * b - l x (a * b) = 0
  /-- Second mixed compatibility identity on `V`. -/
  mixed_mul_two : ∀ (x : A) (a b : V),
    r x a * b - a * l x b + r x (a * b) - a * r x b = 0

theorem isAltBimoduleAlgebra_iff {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [NonUnitalNonAssocRing V] [Module R V] {l r : A →ₗ[R] Module.End R V} :
    IsAltBimoduleAlgebra R l r ↔
      IsAltBimodule R l r ∧
      (∀ (x : A) (a b : V), r x (a * b) - a * r x b + r x (b * a) - b * r x a = 0) ∧
      (∀ (x : A) (a b : V), l x a * b - l x (a * b) + l x b * a - l x (b * a) = 0) ∧
      (∀ (x : A) (a b : V), l x a * b - a * l x b + r x a * b - l x (a * b) = 0) ∧
      (∀ (x : A) (a b : V), r x a * b - a * l x b + r x (a * b) - a * r x b = 0) :=
  ⟨fun h ↦ ⟨h.isAltBimodule, h.right_mul_comm_sum, h.left_mul_comm_sum,
     h.mixed_mul_one, h.mixed_mul_two⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Underlying carrier of the alternative semidirect product `A ⋉_{l, r} V`, equipped with the
multiplication `⟨x, a⟩ * ⟨y, b⟩ = ⟨x * y, l x b + r y a + a * b⟩`. -/
@[ext] structure AltSemidirect {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [NonUnitalNonAssocRing V] [Module R V] (_l _r : A →ₗ[R] Module.End R V) where
  /-- First (`A`) component of an element of `AltSemidirect l r`. -/
  fst : A
  /-- Second (`V`) component of an element of `AltSemidirect l r`. -/
  snd : V

namespace AltSemidirect

section Ring

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
variable [NonUnitalNonAssocRing V] [Module R V] {l r : A →ₗ[R] Module.End R V}

/-- Zero element `⟨0, 0⟩` of `AltSemidirect l r`. -/
instance instZero : Zero (AltSemidirect l r) := ⟨⟨0, 0⟩⟩
/-- Componentwise addition on `AltSemidirect l r`. -/
instance instAdd : Add (AltSemidirect l r) := ⟨fun p q ↦ ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
/-- Componentwise negation on `AltSemidirect l r`. -/
instance instNeg : Neg (AltSemidirect l r) := ⟨fun p ↦ ⟨-p.fst, -p.snd⟩⟩
/-- Componentwise subtraction on `AltSemidirect l r`. -/
instance instSub : Sub (AltSemidirect l r) := ⟨fun p q ↦ ⟨p.fst - q.fst, p.snd - q.snd⟩⟩
/-- Componentwise scalar multiplication on `AltSemidirect l r`. -/
instance instSMul {S : Type*} [SMul S A] [SMul S V] : SMul S (AltSemidirect l r) :=
  ⟨fun s p ↦ ⟨s • p.fst, s • p.snd⟩⟩
/-- Semidirect multiplication `⟨x, a⟩ * ⟨y, b⟩ = ⟨x * y, l x b + r y a + a * b⟩`. -/
instance instMul : Mul (AltSemidirect l r) :=
  ⟨fun p q ↦ ⟨p.fst * q.fst, l p.fst q.snd + r q.fst p.snd + p.snd * q.snd⟩⟩

@[simp, grind =] theorem zero_fst : (0 : AltSemidirect l r).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : AltSemidirect l r).snd = 0 := rfl
@[simp, grind =] theorem add_fst (p q : AltSemidirect l r) : (p + q).fst = p.fst + q.fst := rfl
@[simp, grind =] theorem add_snd (p q : AltSemidirect l r) : (p + q).snd = p.snd + q.snd := rfl
@[simp, grind =] theorem neg_fst (p : AltSemidirect l r) : (-p).fst = -p.fst := rfl
@[simp, grind =] theorem neg_snd (p : AltSemidirect l r) : (-p).snd = -p.snd := rfl
@[simp, grind =] theorem sub_fst (p q : AltSemidirect l r) : (p - q).fst = p.fst - q.fst := rfl
@[simp, grind =] theorem sub_snd (p q : AltSemidirect l r) : (p - q).snd = p.snd - q.snd := rfl
@[simp, grind =] theorem smul_fst {S : Type*} [SMul S A] [SMul S V] (s : S)
    (p : AltSemidirect l r) : (s • p).fst = s • p.fst := rfl
@[simp, grind =] theorem smul_snd {S : Type*} [SMul S A] [SMul S V] (s : S)
    (p : AltSemidirect l r) : (s • p).snd = s • p.snd := rfl
@[simp, grind =] theorem mul_fst (p q : AltSemidirect l r) : (p * q).fst = p.fst * q.fst := rfl
@[simp, grind =] theorem mul_snd (p q : AltSemidirect l r) :
    (p * q).snd = l p.fst q.snd + r q.fst p.snd + p.snd * q.snd := rfl

/-- `Inhabited` instance on `AltSemidirect l r`. -/
instance instInhabited : Inhabited (AltSemidirect l r) := ⟨0⟩

/-- `NonUnitalNonAssocRing` structure on `AltSemidirect l r`. -/
instance instNonUnitalNonAssocRing : NonUnitalNonAssocRing (AltSemidirect l r) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n p := ⟨n • p.fst, n • p.snd⟩
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul z p := ⟨z • p.fst, z • p.snd⟩
  zsmul_zero' _ := by ext <;> exact zero_zsmul _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  left_distrib p q t := by
    ext
    · exact left_distrib p.fst q.fst t.fst
    · simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply, left_distrib]; abel
  right_distrib p q t := by
    ext
    · exact right_distrib p.fst q.fst t.fst
    · simp only [mul_snd, add_fst, add_snd, map_add, LinearMap.add_apply, right_distrib]; abel

/-- Componentwise `Module R` structure on `AltSemidirect l r`. -/
instance instModule : Module R (AltSemidirect l r) where
  one_smul _ := by ext <;> exact one_smul R _
  mul_smul s t _ := by ext <;> exact mul_smul s t _
  smul_zero s := by ext <;> exact smul_zero s
  smul_add s _ _ := by ext <;> exact smul_add s _ _
  add_smul s t _ := by ext <;> exact add_smul s t _
  zero_smul _ := by ext <;> exact zero_smul R _

/-- `IsScalarTower R` transfers to `AltSemidirect l r`. -/
instance instIsScalarTower [IsScalarTower R A A] [IsScalarTower R V V] :
    IsScalarTower R (AltSemidirect l r) (AltSemidirect l r) where
  smul_assoc s p q := by
    change (s • p) * q = s • (p * q)
    ext
    · exact smul_assoc s p.fst q.fst
    · simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]
      rw [smul_mul_assoc]

/-- `SMulCommClass R` transfers to `AltSemidirect l r`. -/
instance instSMulCommClass [SMulCommClass R A A] [SMulCommClass R V V] :
    SMulCommClass R (AltSemidirect l r) (AltSemidirect l r) where
  smul_comm s p q := by
    change s • (p * q) = p * (s • q)
    ext
    · exact smul_comm s p.fst q.fst
    · simp only [mul_snd, smul_fst, smul_snd, map_smul, LinearMap.smul_apply, smul_add]
      rw [mul_smul_comm]

variable (l r)

/-- Canonical `R`-linear inclusion `A →ₗ[R] AltSemidirect l r` (`x ↦ ⟨x, 0⟩`). -/
@[expose] def inl : A →ₗ[R] AltSemidirect l r :=
  ⟨⟨fun x ↦ ⟨x, 0⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

/-- Canonical `R`-linear inclusion `V →ₗ[R] AltSemidirect l r` (`a ↦ ⟨0, a⟩`). -/
@[expose] def inr : V →ₗ[R] AltSemidirect l r :=
  ⟨⟨fun a ↦ ⟨0, a⟩, fun _ _ ↦ by ext <;> simp⟩, fun _ _ ↦ by ext <;> simp⟩

variable {l r}

@[simp, grind =] theorem inl_fst (x : A) : (inl l r x).fst = x := rfl
@[simp, grind =] theorem inl_snd (x : A) : (inl l r x).snd = 0 := rfl
@[simp, grind =] theorem inr_fst (a : V) : (inr l r a).fst = 0 := rfl
@[simp, grind =] theorem inr_snd (a : V) : (inr l r a).snd = a := rfl

/-- Decomposition of any element of `AltSemidirect l r` as `inl p.fst + inr p.snd`. -/
theorem inl_fst_add_inr_snd (p : AltSemidirect l r) :
    inl l r p.fst + inr l r p.snd = p := by
  rcases p with ⟨x, a⟩
  ext <;> simp

end Ring

end AltSemidirect

/-! ### 2. Pre-alternative algebras -/

/-- A *pre-alternative ring* is an additive commutative group `A` equipped with two bi-additive
operations `prec` (`x ≺ y`) and `succ` (`x ≻ y`) satisfying the four pre-alternative identities
with respect to the total product `x · y := prec x y + succ x y`. -/
class PreAltRing (A : Type v) extends AddCommGroup A where
  /-- Left pre-alternative operation `x ≺ y`. -/
  prec : A → A → A
  /-- Right pre-alternative operation `x ≻ y`. -/
  succ : A → A → A
  /-- Left additivity of `prec`. -/
  protected add_prec : ∀ x y z : A, prec (x + y) z = prec x z + prec y z
  /-- Right additivity of `prec`. -/
  protected prec_add : ∀ x y z : A, prec x (y + z) = prec x y + prec x z
  /-- Left additivity of `succ`. -/
  protected add_succ : ∀ x y z : A, succ (x + y) z = succ x z + succ y z
  /-- Right additivity of `succ`. -/
  protected succ_add : ∀ x y z : A, succ x (y + z) = succ x y + succ x z
  /-- First pre-alternative identity. -/
  protected preAlt_one : ∀ x y z : A,
    let m := fun u v ↦ prec u v + succ u v
    prec (succ x y) z - succ x (prec y z) + prec (prec y x) z - prec y (m x z) = 0
  /-- Second pre-alternative identity. -/
  protected preAlt_two : ∀ x y z : A,
    let m := fun u v ↦ prec u v + succ u v
    prec (succ x y) z - succ x (prec y z) + succ (m x z) y - succ x (succ z y) = 0
  /-- Third pre-alternative identity. -/
  protected preAlt_three : ∀ x y z : A,
    let m := fun u v ↦ prec u v + succ u v
    succ (m x y) z - succ x (succ y z) + succ (m y x) z - succ y (succ x z) = 0
  /-- Fourth pre-alternative identity. -/
  protected preAlt_four : ∀ x y z : A,
    let m := fun u v ↦ prec u v + succ u v
    prec (prec z x) y - prec z (m x y) + prec (prec z y) x - prec z (m y x) = 0

/-- A *pre-alternative algebra* over a commutative ring `R` is a pre-alternative ring carrying an
`R`-module structure for which `prec` and `succ` are `R`-bilinear. -/
class PreAltAlgebra (R : Type u) (A : Type v) [CommRing R] [PreAltRing A] extends Module R A where
  /-- Left scalar compatibility of `PreAltRing.prec`. -/
  protected smul_prec : ∀ (r : R) (x y : A), PreAltRing.prec (r • x) y = r • PreAltRing.prec x y
  /-- Right scalar compatibility of `PreAltRing.prec`. -/
  protected prec_smul : ∀ (r : R) (x y : A), PreAltRing.prec x (r • y) = r • PreAltRing.prec x y
  /-- Left scalar compatibility of `PreAltRing.succ`. -/
  protected smul_succ : ∀ (r : R) (x y : A), PreAltRing.succ (r • x) y = r • PreAltRing.succ x y
  /-- Right scalar compatibility of `PreAltRing.succ`. -/
  protected succ_smul : ∀ (r : R) (x y : A), PreAltRing.succ x (r • y) = r • PreAltRing.succ x y

attribute [local simp] PreAltRing.add_prec PreAltRing.prec_add
attribute [local simp] PreAltRing.add_succ PreAltRing.succ_add
attribute [local simp] PreAltAlgebra.smul_prec PreAltAlgebra.prec_smul
attribute [local simp] PreAltAlgebra.smul_succ PreAltAlgebra.succ_smul

namespace PreAltRing

variable {A : Type v} [PreAltRing A]

@[simp, grind =] theorem zero_prec (x : A) : prec (0 : A) x = 0 :=
  zero_op_of_biadd' prec PreAltRing.add_prec x
@[simp, grind =] theorem prec_zero (x : A) : prec x (0 : A) = 0 :=
  op_zero_of_biadd' prec PreAltRing.prec_add x
@[simp, grind =] theorem neg_prec (x y : A) : prec (-x) y = -prec x y :=
  neg_op_of_biadd' prec PreAltRing.add_prec x y
@[simp, grind =] theorem prec_neg (x y : A) : prec x (-y) = -prec x y :=
  op_neg_of_biadd' prec PreAltRing.prec_add x y
@[simp, grind =] theorem sub_prec (x y z : A) : prec (x - y) z = prec x z - prec y z :=
  sub_op_of_biadd' prec PreAltRing.add_prec x y z
@[simp, grind =] theorem prec_sub (x y z : A) : prec x (y - z) = prec x y - prec x z :=
  op_sub_of_biadd' prec PreAltRing.prec_add x y z
@[simp, grind =] theorem zero_succ (x : A) : succ (0 : A) x = 0 :=
  zero_op_of_biadd' succ PreAltRing.add_succ x
@[simp, grind =] theorem succ_zero (x : A) : succ x (0 : A) = 0 :=
  op_zero_of_biadd' succ PreAltRing.succ_add x
@[simp, grind =] theorem neg_succ (x y : A) : succ (-x) y = -succ x y :=
  neg_op_of_biadd' succ PreAltRing.add_succ x y
@[simp, grind =] theorem succ_neg (x y : A) : succ x (-y) = -succ x y :=
  op_neg_of_biadd' succ PreAltRing.succ_add x y
@[simp, grind =] theorem sub_succ (x y z : A) : succ (x - y) z = succ x z - succ y z :=
  sub_op_of_biadd' succ PreAltRing.add_succ x y z
@[simp, grind =] theorem succ_sub (x y z : A) : succ x (y - z) = succ x y - succ x z :=
  op_sub_of_biadd' succ PreAltRing.succ_add x y z

/-- Total multiplication `totalMul x y = prec x y + succ x y` of a pre-alternative ring. -/
@[expose] def totalMul (x y : A) : A := prec x y + succ x y

theorem totalMul_def (x y : A) : totalMul x y = prec x y + succ x y := rfl
@[simp, grind =] theorem zero_totalMul (x : A) : totalMul (0 : A) x = 0 := by simp [totalMul]
@[simp, grind =] theorem totalMul_zero (x : A) : totalMul x (0 : A) = 0 := by simp [totalMul]
@[simp] theorem add_totalMul (x y z : A) :
    totalMul (x + y) z = totalMul x z + totalMul y z := by
  simp only [totalMul, PreAltRing.add_prec, PreAltRing.add_succ]; abel
@[simp] theorem totalMul_add (x y z : A) :
    totalMul x (y + z) = totalMul x y + totalMul x z := by
  simp only [totalMul, PreAltRing.prec_add, PreAltRing.succ_add]; abel
@[simp] theorem smul_totalMul {R : Type u} [CommRing R] [PreAltAlgebra R A] (r : R) (x y : A) :
    totalMul (r • x) y = r • totalMul x y := by simp [totalMul, smul_add]
@[simp] theorem totalMul_smul {R : Type u} [CommRing R] [PreAltAlgebra R A] (r : R) (x y : A) :
    totalMul x (r • y) = r • totalMul x y := by simp [totalMul, smul_add]

theorem preAlt_one_eq (x y z : A) :
    prec (succ x y) z - succ x (prec y z) + prec (prec y x) z - prec y (totalMul x z) = 0 :=
  PreAltRing.preAlt_one x y z

theorem preAlt_two_eq (x y z : A) :
    prec (succ x y) z - succ x (prec y z) + succ (totalMul x z) y - succ x (succ z y) = 0 :=
  PreAltRing.preAlt_two x y z

theorem preAlt_three_eq (x y z : A) :
    succ (totalMul x y) z - succ x (succ y z) + succ (totalMul y x) z - succ y (succ x z) = 0 :=
  PreAltRing.preAlt_three x y z

theorem preAlt_four_eq (x y z : A) :
    prec (prec z x) y - prec z (totalMul x y) + prec (prec z y) x - prec z (totalMul y x) = 0 :=
  PreAltRing.preAlt_four x y z

end PreAltRing

/-- Predicate recording the literal second pre-alternative equation from the compiled source
with `(z · x) ≻ y - z ≻ (x ≻ y)` in place of `(x · z) ≻ y - x ≻ (z ≻ y)`. -/
@[expose] def SatisfiesLiteralPreAltTwo {A : Type*} [AddCommGroup A] (prec succ : A → A → A) :
    Prop :=
  ∀ x y z : A,
    let m := fun u v ↦ prec u v + succ u v
    prec (succ x y) z - succ x (prec y z) + succ (m z x) y - succ z (succ x y) = 0

theorem satisfiesLiteralPreAltTwo_def {A : Type*} [AddCommGroup A] (prec succ : A → A → A) :
    SatisfiesLiteralPreAltTwo prec succ = ∀ x y z : A,
      let m := fun u v ↦ prec u v + succ u v
      prec (succ x y) z - succ x (prec y z) + succ (m z x) y - succ z (succ x y) = 0 := rfl

@[simp, grind =] theorem satisfiesLiteralPreAltTwo_iff {A : Type*} [AddCommGroup A]
    {prec succ : A → A → A} :
    SatisfiesLiteralPreAltTwo prec succ ↔ ∀ x y z : A,
      let m := fun u v ↦ prec u v + succ u v
      prec (succ x y) z - succ x (prec y z) + succ (m z x) y - succ z (succ x y) = 0 := Iff.rfl

/-- Type wrapper equipping a `PreAltRing A` with its total multiplication `PreAltRing.totalMul`. -/
@[expose] def PreAltTotal (A : Type v) : Type v := A

namespace PreAltTotal

/-- Wraps an element of `A` into `PreAltTotal A`. -/
@[expose] def of {A : Type v} (x : A) : PreAltTotal A := x
/-- Extracts the underlying element of `A` from `PreAltTotal A`. -/
@[expose] def toPreAlt {A : Type v} (x : PreAltTotal A) : A := x

@[simp] theorem toPreAlt_of {A : Type v} (x : A) : toPreAlt (of x) = x := rfl
@[simp] theorem of_toPreAlt {A : Type v} (x : PreAltTotal A) : of (toPreAlt x) = x := rfl

instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PreAltTotal A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PreAltTotal A) := inferInstanceAs (Module R A)

instance instMul {A : Type v} [PreAltRing A] : Mul (PreAltTotal A) :=
  ⟨fun x y ↦ of (PreAltRing.totalMul x.toPreAlt y.toPreAlt)⟩

@[simp, grind =] theorem mul_def {A : Type v} [PreAltRing A] (x y : PreAltTotal A) :
    x * y = of (PreAltRing.totalMul x.toPreAlt y.toPreAlt) := rfl

instance instNonUnitalNonAssocRing {A : Type v} [PreAltRing A] :
    NonUnitalNonAssocRing (PreAltTotal A) where
  zero_mul x := congrArg of (PreAltRing.zero_totalMul x.toPreAlt)
  mul_zero x := congrArg of (PreAltRing.totalMul_zero x.toPreAlt)
  left_distrib x y z := congrArg of (PreAltRing.totalMul_add x.toPreAlt y.toPreAlt z.toPreAlt)
  right_distrib x y z := congrArg of (PreAltRing.add_totalMul x.toPreAlt y.toPreAlt z.toPreAlt)

instance instIsScalarTower {R : Type u} {A : Type v} [CommRing R] [PreAltRing A]
    [PreAltAlgebra R A] : IsScalarTower R (PreAltTotal A) (PreAltTotal A) where
  smul_assoc r x y := congrArg of (PreAltRing.smul_totalMul r x.toPreAlt y.toPreAlt)

instance instSMulCommClass {R : Type u} {A : Type v} [CommRing R] [PreAltRing A]
    [PreAltAlgebra R A] : SMulCommClass R (PreAltTotal A) (PreAltTotal A) where
  smul_comm r x y := congrArg of (PreAltRing.totalMul_smul r x.toPreAlt y.toPreAlt).symm

end PreAltTotal

/-! ### 3. Post-alternative algebras and weighted $\mathcal{O}$-operators -/

/-- A *post-alternative ring* is an additive commutative group `A` equipped with three bi-additive
operations `prec` (`x ≺ y`), `succ` (`x ≻ y`), and `dot` (`x · y`) satisfying the ten
post-alternative identities with respect to `s u v := prec u v + succ u v + dot u v`. -/
class PostAltRing (A : Type v) extends AddCommGroup A where
  /-- Left post-alternative operation `x ≺ y`. -/
  prec : A → A → A
  /-- Right post-alternative operation `x ≻ y`. -/
  succ : A → A → A
  /-- Middle alternative operation `x · y`. -/
  dot : A → A → A
  /-- Left additivity of `prec`. -/
  protected add_prec : ∀ x y z : A, prec (x + y) z = prec x z + prec y z
  /-- Right additivity of `prec`. -/
  protected prec_add : ∀ x y z : A, prec x (y + z) = prec x y + prec x z
  /-- Left additivity of `succ`. -/
  protected add_succ : ∀ x y z : A, succ (x + y) z = succ x z + succ y z
  /-- Right additivity of `succ`. -/
  protected succ_add : ∀ x y z : A, succ x (y + z) = succ x y + succ x z
  /-- Left additivity of `dot`. -/
  protected add_dot : ∀ x y z : A, dot (x + y) z = dot x z + dot y z
  /-- Right additivity of `dot`. -/
  protected dot_add : ∀ x y z : A, dot x (y + z) = dot x y + dot x z
  /-- First post-alternative identity: left alternativity of `dot`. -/
  protected postAlt_one : ∀ x y z : A,
    dot (dot x y) z - dot x (dot y z) + dot (dot y x) z - dot y (dot x z) = 0
  /-- Second post-alternative identity: right alternativity of `dot`. -/
  protected postAlt_two : ∀ x y z : A,
    dot (dot z x) y - dot z (dot x y) + dot (dot z y) x - dot z (dot y x) = 0
  /-- Third post-alternative identity. -/
  protected postAlt_three : ∀ x y z : A,
    prec (dot x y) z - dot x (prec y z) + prec (dot y x) z - dot y (prec x z) = 0
  /-- Fourth post-alternative identity. -/
  protected postAlt_four : ∀ x y z : A,
    dot (succ x y) z - succ x (dot y z) + dot (succ x z) y - succ x (dot z y) = 0
  /-- Fifth post-alternative identity. -/
  protected postAlt_five : ∀ x y z : A,
    dot (succ y x) z - dot x (succ y z) + dot (prec x y) z - succ y (dot x z) = 0
  /-- Sixth post-alternative identity. -/
  protected postAlt_six : ∀ x y z : A,
    dot (prec z x) y - dot z (succ x y) + prec (dot z y) x - dot z (prec y x) = 0
  /-- Seventh post-alternative identity. -/
  protected postAlt_seven : ∀ x y z : A,
    let s := fun u v ↦ prec u v + succ u v + dot u v
    prec (succ x y) z - succ x (prec y z) + prec (prec y x) z - prec y (s x z) = 0
  /-- Eighth post-alternative identity. -/
  protected postAlt_eight : ∀ x y z : A,
    let s := fun u v ↦ prec u v + succ u v + dot u v
    prec (succ x y) z - succ x (prec y z) + succ (s x z) y - succ x (succ z y) = 0
  /-- Ninth post-alternative identity. -/
  protected postAlt_nine : ∀ x y z : A,
    let s := fun u v ↦ prec u v + succ u v + dot u v
    succ (s x y) z - succ x (succ y z) + succ (s y x) z - succ y (succ x z) = 0
  /-- Tenth post-alternative identity. -/
  protected postAlt_ten : ∀ x y z : A,
    let s := fun u v ↦ prec u v + succ u v + dot u v
    prec (prec z x) y - prec z (s x y) + prec (prec z y) x - prec z (s y x) = 0

/-- A *post-alternative algebra* over a commutative ring `R` is a post-alternative ring carrying an
`R`-module structure for which `prec`, `succ`, and `dot` are `R`-bilinear. -/
class PostAltAlgebra (R : Type u) (A : Type v) [CommRing R] [PostAltRing A] extends Module R A where
  /-- Left scalar compatibility of `PostAltRing.prec`. -/
  protected smul_prec : ∀ (r : R) (x y : A), PostAltRing.prec (r • x) y = r • PostAltRing.prec x y
  /-- Right scalar compatibility of `PostAltRing.prec`. -/
  protected prec_smul : ∀ (r : R) (x y : A), PostAltRing.prec x (r • y) = r • PostAltRing.prec x y
  /-- Left scalar compatibility of `PostAltRing.succ`. -/
  protected smul_succ : ∀ (r : R) (x y : A), PostAltRing.succ (r • x) y = r • PostAltRing.succ x y
  /-- Right scalar compatibility of `PostAltRing.succ`. -/
  protected succ_smul : ∀ (r : R) (x y : A), PostAltRing.succ x (r • y) = r • PostAltRing.succ x y
  /-- Left scalar compatibility of `PostAltRing.dot`. -/
  protected smul_dot : ∀ (r : R) (x y : A), PostAltRing.dot (r • x) y = r • PostAltRing.dot x y
  /-- Right scalar compatibility of `PostAltRing.dot`. -/
  protected dot_smul : ∀ (r : R) (x y : A), PostAltRing.dot x (r • y) = r • PostAltRing.dot x y

attribute [local simp] PostAltRing.add_prec PostAltRing.prec_add
attribute [local simp] PostAltRing.add_succ PostAltRing.succ_add
attribute [local simp] PostAltRing.add_dot PostAltRing.dot_add
attribute [local simp] PostAltAlgebra.smul_prec PostAltAlgebra.prec_smul
attribute [local simp] PostAltAlgebra.smul_succ PostAltAlgebra.succ_smul
attribute [local simp] PostAltAlgebra.smul_dot PostAltAlgebra.dot_smul

namespace PostAltRing

variable {A : Type v} [PostAltRing A]

@[simp, grind =] theorem zero_prec (x : A) : prec (0 : A) x = 0 :=
  zero_op_of_biadd' prec PostAltRing.add_prec x
@[simp, grind =] theorem prec_zero (x : A) : prec x (0 : A) = 0 :=
  op_zero_of_biadd' prec PostAltRing.prec_add x
@[simp, grind =] theorem neg_prec (x y : A) : prec (-x) y = -prec x y :=
  neg_op_of_biadd' prec PostAltRing.add_prec x y
@[simp, grind =] theorem prec_neg (x y : A) : prec x (-y) = -prec x y :=
  op_neg_of_biadd' prec PostAltRing.prec_add x y
@[simp, grind =] theorem sub_prec (x y z : A) : prec (x - y) z = prec x z - prec y z :=
  sub_op_of_biadd' prec PostAltRing.add_prec x y z
@[simp, grind =] theorem prec_sub (x y z : A) : prec x (y - z) = prec x y - prec x z :=
  op_sub_of_biadd' prec PostAltRing.prec_add x y z
@[simp, grind =] theorem zero_succ (x : A) : succ (0 : A) x = 0 :=
  zero_op_of_biadd' succ PostAltRing.add_succ x
@[simp, grind =] theorem succ_zero (x : A) : succ x (0 : A) = 0 :=
  op_zero_of_biadd' succ PostAltRing.succ_add x
@[simp, grind =] theorem neg_succ (x y : A) : succ (-x) y = -succ x y :=
  neg_op_of_biadd' succ PostAltRing.add_succ x y
@[simp, grind =] theorem succ_neg (x y : A) : succ x (-y) = -succ x y :=
  op_neg_of_biadd' succ PostAltRing.succ_add x y
@[simp, grind =] theorem sub_succ (x y z : A) : succ (x - y) z = succ x z - succ y z :=
  sub_op_of_biadd' succ PostAltRing.add_succ x y z
@[simp, grind =] theorem succ_sub (x y z : A) : succ x (y - z) = succ x y - succ x z :=
  op_sub_of_biadd' succ PostAltRing.succ_add x y z
@[simp, grind =] theorem zero_dot (x : A) : dot (0 : A) x = 0 :=
  zero_op_of_biadd' dot PostAltRing.add_dot x
@[simp, grind =] theorem dot_zero (x : A) : dot x (0 : A) = 0 :=
  op_zero_of_biadd' dot PostAltRing.dot_add x
@[simp, grind =] theorem neg_dot (x y : A) : dot (-x) y = -dot x y :=
  neg_op_of_biadd' dot PostAltRing.add_dot x y
@[simp, grind =] theorem dot_neg (x y : A) : dot x (-y) = -dot x y :=
  op_neg_of_biadd' dot PostAltRing.dot_add x y
@[simp, grind =] theorem sub_dot (x y z : A) : dot (x - y) z = dot x z - dot y z :=
  sub_op_of_biadd' dot PostAltRing.add_dot x y z
@[simp, grind =] theorem dot_sub (x y z : A) : dot x (y - z) = dot x y - dot x z :=
  op_sub_of_biadd' dot PostAltRing.dot_add x y z

/-- Associated total multiplication `assocMul x y = prec x y + succ x y + dot x y`. -/
@[expose] def assocMul (x y : A) : A := prec x y + succ x y + dot x y

theorem assocMul_def (x y : A) : assocMul x y = prec x y + succ x y + dot x y := rfl
@[simp, grind =] theorem zero_assocMul (x : A) : assocMul (0 : A) x = 0 := by simp [assocMul]
@[simp, grind =] theorem assocMul_zero (x : A) : assocMul x (0 : A) = 0 := by simp [assocMul]
@[simp] theorem add_assocMul (x y z : A) :
    assocMul (x + y) z = assocMul x z + assocMul y z := by
  simp only [assocMul, PostAltRing.add_prec, PostAltRing.add_succ, PostAltRing.add_dot]; abel
@[simp] theorem assocMul_add (x y z : A) :
    assocMul x (y + z) = assocMul x y + assocMul x z := by
  simp only [assocMul, PostAltRing.prec_add, PostAltRing.succ_add, PostAltRing.dot_add]; abel
@[simp] theorem smul_assocMul {R : Type u} [CommRing R] [PostAltAlgebra R A] (r : R) (x y : A) :
    assocMul (r • x) y = r • assocMul x y := by simp [assocMul, smul_add]
@[simp] theorem assocMul_smul {R : Type u} [CommRing R] [PostAltAlgebra R A] (r : R) (x y : A) :
    assocMul x (r • y) = r • assocMul x y := by simp [assocMul, smul_add]

theorem postAlt_one_eq (x y z : A) :
    dot (dot x y) z - dot x (dot y z) + dot (dot y x) z - dot y (dot x z) = 0 :=
  PostAltRing.postAlt_one x y z
theorem postAlt_two_eq (x y z : A) :
    dot (dot z x) y - dot z (dot x y) + dot (dot z y) x - dot z (dot y x) = 0 :=
  PostAltRing.postAlt_two x y z
theorem postAlt_three_eq (x y z : A) :
    prec (dot x y) z - dot x (prec y z) + prec (dot y x) z - dot y (prec x z) = 0 :=
  PostAltRing.postAlt_three x y z
theorem postAlt_four_eq (x y z : A) :
    dot (succ x y) z - succ x (dot y z) + dot (succ x z) y - succ x (dot z y) = 0 :=
  PostAltRing.postAlt_four x y z
theorem postAlt_five_eq (x y z : A) :
    dot (succ y x) z - dot x (succ y z) + dot (prec x y) z - succ y (dot x z) = 0 :=
  PostAltRing.postAlt_five x y z
theorem postAlt_six_eq (x y z : A) :
    dot (prec z x) y - dot z (succ x y) + prec (dot z y) x - dot z (prec y x) = 0 :=
  PostAltRing.postAlt_six x y z
theorem postAlt_seven_eq (x y z : A) :
    prec (succ x y) z - succ x (prec y z) + prec (prec y x) z - prec y (assocMul x z) = 0 :=
  PostAltRing.postAlt_seven x y z
theorem postAlt_eight_eq (x y z : A) :
    prec (succ x y) z - succ x (prec y z) + succ (assocMul x z) y - succ x (succ z y) = 0 :=
  PostAltRing.postAlt_eight x y z
theorem postAlt_nine_eq (x y z : A) :
    succ (assocMul x y) z - succ x (succ y z) + succ (assocMul y x) z - succ y (succ x z) = 0 :=
  PostAltRing.postAlt_nine x y z
theorem postAlt_ten_eq (x y z : A) :
    prec (prec z x) y - prec z (assocMul x y) + prec (prec z y) x - prec z (assocMul y x) = 0 :=
  PostAltRing.postAlt_ten x y z

end PostAltRing

/-- Predicate recording the literal eighth post-alternative equation from the compiled source with
`(z ⋆ x) ≻ y - z ≻ (x ≻ y)` in place of `(x ⋆ z) ≻ y - x ≻ (z ≻ y)`. -/
@[expose] def SatisfiesLiteralPostAltEight {A : Type*} [AddCommGroup A]
    (prec succ dot : A → A → A) : Prop :=
  ∀ x y z : A,
    let s := fun u v ↦ prec u v + succ u v + dot u v
    prec (succ x y) z - succ x (prec y z) + succ (s z x) y - succ z (succ x y) = 0

theorem satisfiesLiteralPostAltEight_def {A : Type*} [AddCommGroup A]
    (prec succ dot : A → A → A) :
    SatisfiesLiteralPostAltEight prec succ dot = ∀ x y z : A,
      let s := fun u v ↦ prec u v + succ u v + dot u v
      prec (succ x y) z - succ x (prec y z) + succ (s z x) y - succ z (succ x y) = 0 := rfl

@[simp, grind =] theorem satisfiesLiteralPostAltEight_iff {A : Type*} [AddCommGroup A]
    {prec succ dot : A → A → A} :
    SatisfiesLiteralPostAltEight prec succ dot ↔ ∀ x y z : A,
      let s := fun u v ↦ prec u v + succ u v + dot u v
      prec (succ x y) z - succ x (prec y z) + succ (s z x) y - succ z (succ x y) = 0 := Iff.rfl

/-- Type wrapper equipping a `PostAltRing A` with its underlying multiplication `dot`. -/
@[expose] def PostAltDot (A : Type v) : Type v := A

namespace PostAltDot

/-- Wraps an element of `A` into `PostAltDot A`. -/
@[expose] def of {A : Type v} (x : A) : PostAltDot A := x
/-- Extracts the underlying element of `A` from `PostAltDot A`. -/
@[expose] def toPostAlt {A : Type v} (x : PostAltDot A) : A := x

@[simp] theorem toPostAlt_of {A : Type v} (x : A) : toPostAlt (of x) = x := rfl
@[simp] theorem of_toPostAlt {A : Type v} (x : PostAltDot A) : of (toPostAlt x) = x := rfl

instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PostAltDot A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PostAltDot A) := inferInstanceAs (Module R A)

instance instMul {A : Type v} [PostAltRing A] : Mul (PostAltDot A) :=
  ⟨fun x y ↦ of (PostAltRing.dot x.toPostAlt y.toPostAlt)⟩

@[simp, grind =] theorem mul_def {A : Type v} [PostAltRing A] (x y : PostAltDot A) :
    x * y = of (PostAltRing.dot x.toPostAlt y.toPostAlt) := rfl

instance instNonUnitalNonAssocRing {A : Type v} [PostAltRing A] :
    NonUnitalNonAssocRing (PostAltDot A) where
  zero_mul x := congrArg of (PostAltRing.zero_dot x.toPostAlt)
  mul_zero x := congrArg of (PostAltRing.dot_zero x.toPostAlt)
  left_distrib x y z := congrArg of (PostAltRing.dot_add x.toPostAlt y.toPostAlt z.toPostAlt)
  right_distrib x y z := congrArg of (PostAltRing.add_dot x.toPostAlt y.toPostAlt z.toPostAlt)

instance instIsScalarTower {R : Type u} {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] : IsScalarTower R (PostAltDot A) (PostAltDot A) where
  smul_assoc r x y := congrArg of (PostAltAlgebra.smul_dot r x.toPostAlt y.toPostAlt)

instance instSMulCommClass {R : Type u} {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] : SMulCommClass R (PostAltDot A) (PostAltDot A) where
  smul_comm r x y := congrArg of (PostAltAlgebra.dot_smul r x.toPostAlt y.toPostAlt).symm

end PostAltDot

/-- Type wrapper equipping a `PostAltRing A` with its associated total multiplication
`PostAltRing.assocMul`. -/
@[expose] def PostAltAssoc (A : Type v) : Type v := A

namespace PostAltAssoc

/-- Wraps an element of `A` into `PostAltAssoc A`. -/
@[expose] def of {A : Type v} (x : A) : PostAltAssoc A := x
/-- Extracts the underlying element of `A` from `PostAltAssoc A`. -/
@[expose] def toPostAlt {A : Type v} (x : PostAltAssoc A) : A := x

@[simp] theorem toPostAlt_of {A : Type v} (x : A) : toPostAlt (of x) = x := rfl
@[simp] theorem of_toPostAlt {A : Type v} (x : PostAltAssoc A) : of (toPostAlt x) = x := rfl

instance instAddCommGroup {A : Type v} [AddCommGroup A] : AddCommGroup (PostAltAssoc A) :=
  inferInstanceAs (AddCommGroup A)
instance instModule {R : Type u} {A : Type v} [Semiring R] [AddCommGroup A] [Module R A] :
    Module R (PostAltAssoc A) := inferInstanceAs (Module R A)

instance instMul {A : Type v} [PostAltRing A] : Mul (PostAltAssoc A) :=
  ⟨fun x y ↦ of (PostAltRing.assocMul x.toPostAlt y.toPostAlt)⟩

@[simp, grind =] theorem mul_def {A : Type v} [PostAltRing A] (x y : PostAltAssoc A) :
    x * y = of (PostAltRing.assocMul x.toPostAlt y.toPostAlt) := rfl

instance instNonUnitalNonAssocRing {A : Type v} [PostAltRing A] :
    NonUnitalNonAssocRing (PostAltAssoc A) where
  zero_mul x := congrArg of (PostAltRing.zero_assocMul x.toPostAlt)
  mul_zero x := congrArg of (PostAltRing.assocMul_zero x.toPostAlt)
  left_distrib x y z := congrArg of (PostAltRing.assocMul_add x.toPostAlt y.toPostAlt z.toPostAlt)
  right_distrib x y z := congrArg of (PostAltRing.add_assocMul x.toPostAlt y.toPostAlt z.toPostAlt)

instance instIsScalarTower {R : Type u} {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] : IsScalarTower R (PostAltAssoc A) (PostAltAssoc A) where
  smul_assoc r x y := congrArg of (PostAltRing.smul_assocMul r x.toPostAlt y.toPostAlt)

instance instSMulCommClass {R : Type u} {A : Type v} [CommRing R] [PostAltRing A]
    [PostAltAlgebra R A] : SMulCommClass R (PostAltAssoc A) (PostAltAssoc A) where
  smul_comm r x y := congrArg of (PostAltRing.assocMul_smul r x.toPostAlt y.toPostAlt).symm

end PostAltAssoc

/-- Left multiplication operator `leftMulEnd R A : A →ₗ[R] Module.End R A` (`x ↦ (y ↦ x * y)`). -/
@[expose] def leftMulEnd (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] Module.End R A where
  toFun x := ⟨⟨fun y ↦ x * y, left_distrib x⟩, fun r y ↦ mul_smul_comm r x y⟩
  map_add' x y := LinearMap.ext fun z ↦ right_distrib x y z
  map_smul' r x := LinearMap.ext fun z ↦ smul_mul_assoc r x z

theorem leftMulEnd_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : A) :
    ⇑(leftMulEnd R A x) = fun y ↦ x * y := rfl

@[simp, grind =] theorem leftMulEnd_apply (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x y : A) :
    leftMulEnd R A x y = x * y := rfl

/-- Right multiplication operator `rightMulEnd R A : A →ₗ[R] Module.End R A` (`x ↦ (y ↦ y * x)`). -/
@[expose] def rightMulEnd (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : A →ₗ[R] Module.End R A where
  toFun x := ⟨⟨fun y ↦ y * x, fun y z ↦ right_distrib y z x⟩, fun r y ↦ smul_mul_assoc r y x⟩
  map_add' x y := LinearMap.ext fun z ↦ left_distrib z x y
  map_smul' r x := LinearMap.ext fun z ↦ mul_smul_comm r z x

theorem rightMulEnd_def (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (x : A) :
    ⇑(rightMulEnd R A x) = fun y ↦ y * x := rfl

@[simp, grind =] theorem rightMulEnd_apply (R A : Type*) [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (x y : A) :
    rightMulEnd R A x y = y * x := rfl

section AltOperators

variable {R A V : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- Predicate asserting that `T : V →ₗ[R] A` is a *`wt`-weighted $\mathcal{O}$-operator* on an
alternative algebra `A` associated to `(V, l, r)`:
`T a * T b = T (l (T a) b + r (T b) a + wt • (a * b))`. -/
@[expose] def IsWeightedAltOOp [NonUnitalNonAssocRing V] [Module R V]
    (l r : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A) : Prop :=
  ∀ a b : V, T a * T b = T (l (T a) b + r (T b) a + wt • (a * b))

theorem isWeightedAltOOp_def [NonUnitalNonAssocRing V] [Module R V]
    (l r : A →ₗ[R] Module.End R V) (wt : R) (T : V →ₗ[R] A) :
    IsWeightedAltOOp l r wt T =
      ∀ a b : V, T a * T b = T (l (T a) b + r (T b) a + wt • (a * b)) := rfl

@[simp, grind =] theorem isWeightedAltOOp_iff [NonUnitalNonAssocRing V] [Module R V]
    {l r : A →ₗ[R] Module.End R V} {wt : R} {T : V →ₗ[R] A} :
    IsWeightedAltOOp l r wt T ↔
      ∀ a b : V, T a * T b = T (l (T a) b + r (T b) a + wt • (a * b)) := Iff.rfl

/-- Predicate asserting that `P : A →ₗ[R] A` is a *`wt`-weighted Rota–Baxter operator* on an
alternative `R`-algebra `A`: `P x * P y = P (P x * y + x * P y + wt • (x * y))`. -/
@[expose] def IsAltRotaBaxterOp (wt : R) (P : A →ₗ[R] A) : Prop :=
  ∀ x y : A, P x * P y = P (P x * y + x * P y + wt • (x * y))

theorem isAltRotaBaxterOp_def (wt : R) (P : A →ₗ[R] A) :
    IsAltRotaBaxterOp wt P =
      ∀ x y : A, P x * P y = P (P x * y + x * P y + wt • (x * y)) := rfl

@[simp, grind =] theorem isAltRotaBaxterOp_iff {wt : R} {P : A →ₗ[R] A} :
    IsAltRotaBaxterOp wt P ↔ ∀ x y : A, P x * P y = P (P x * y + x * P y + wt • (x * y)) :=
  Iff.rfl

/-- A `wt`-weighted Rota–Baxter operator on `A` is equivalently a `wt`-weighted alternative
$\mathcal{O}$-operator associated to `(leftMulEnd R A, rightMulEnd R A)`. -/
theorem isAltRotaBaxterOp_iff_isWeightedAltOOp [IsScalarTower R A A] [SMulCommClass R A A]
    (wt : R) (P : A →ₗ[R] A) :
    IsAltRotaBaxterOp wt P ↔ IsWeightedAltOOp (leftMulEnd R A) (rightMulEnd R A) wt P := by
  simp only [IsAltRotaBaxterOp, IsWeightedAltOOp, leftMulEnd_apply, rightMulEnd_apply]

end AltOperators

end Papers.arxiv_2206_03629
