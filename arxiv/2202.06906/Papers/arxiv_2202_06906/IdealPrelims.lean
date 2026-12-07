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

public import Papers.arxiv_2202_06906.SteinbergAlgebra
import all Papers.arxiv_2202_06906.SteinbergGroupoid

/-!
# Section 6 (Preliminaries): Two-Sided $*$-Ideals, $\mathbb{Z}^k$-Graded Ideals, and Subgraphs

This module provides the foundational infrastructure for Section 6 (`main.tex:558-668`) of Hossein
Larki, *Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v2`):

* `StarTwoSidedIdeal`: two-sided self-adjoint ideals of a non-unital $*$-algebra over a unital
  commutative $*$-ring $R$ (`main.tex:560`), with lattice structure, generation
  (`StarTwoSidedIdeal.generate`), kernels (`StarTwoSidedIdeal.ker`), quotient $*$-algebra
  structure on `A ⧸ I.toSubmodule`, canonical quotient projection `StarTwoSidedIdeal.mkQ`, and
  universal factorization `StarTwoSidedIdeal.liftQ`.
* `IsGradedIdeal`: $\mathbb{Z}^k$-graded two-sided $*$-ideals of $\mathrm{EP}_R(G, \Lambda)$,
  equivalence with the internal direct sum of homogeneous pieces $I \cap \mathrm{EP}_n$, and the
  induced $\mathbb{Z}^k$-grading `DirectSum.Decomposition` on the quotient
  $\mathrm{EP}_R(G, \Lambda) / I$.
* Definition 6.2 (`SelfSimilarKGraph.IsGHereditary`, `SelfSimilarKGraph.IsGSaturated`,
  `main.tex:569-575`): $G$-hereditary and $G$-saturated vertex subsets $H \subseteq \Lambda^0$.
* Lemma 6.5 (`ComplPath`, `KGraph.complSubgraph`, `SelfSimilarKGraph.complSubgraph`,
  `SelfSimilarKGraph.IsPseudoFree.complSubgraph`, , `main.tex:605-613`):
  the complementary self-similar $k$-graph $(G, \Lambda \setminus \Lambda H)$ and preservation of
  pseudo-freeness.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators

universe u v w

public section

/-! ## Two-sided self-adjoint ideals of $*$-algebras (`main.tex:560`) -/

/-- A two-sided self-adjoint ideal of a non-unital $*$-algebra $A$ over a unital commutative
$*$-ring $R$ (`main.tex:560`). -/
structure StarTwoSidedIdeal (R : Type w) [CommRing R] [StarRing R]
    (A : Type*) [NonUnitalRing A] [StarRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]
    extends Submodule R A where
  /-- Closure under left multiplication by elements of $A$. -/
  mul_mem_left' : ∀ (a : A) {x : A}, x ∈ carrier → a * x ∈ carrier
  /-- Closure under right multiplication by elements of $A$. -/
  mul_mem_right' : ∀ {x : A} (b : A), x ∈ carrier → x * b ∈ carrier
  /-- Closure under the involution $x \mapsto x^*$. -/
  star_mem' : ∀ {x : A}, x ∈ carrier → star x ∈ carrier

namespace StarTwoSidedIdeal

section Basic

variable {R : Type w} [CommRing R] [StarRing R]
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A] [StarModule R A]

instance : SetLike (StarTwoSidedIdeal R A) A where
  coe I := I.carrier
  coe_injective I J h := by
    cases I
    cases J
    congr
    exact SetLike.coe_injective h

@[ext]
theorem ext {I J : StarTwoSidedIdeal R A} (h : ∀ x : A, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

@[simp]
theorem mem_toSubmodule {I : StarTwoSidedIdeal R A} {x : A} :
    x ∈ I.toSubmodule ↔ x ∈ I :=
  Iff.rfl

theorem zero_mem (I : StarTwoSidedIdeal R A) : (0 : A) ∈ I :=
  I.toSubmodule.zero_mem

theorem add_mem (I : StarTwoSidedIdeal R A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x + y ∈ I :=
  I.toSubmodule.add_mem hx hy

theorem neg_mem (I : StarTwoSidedIdeal R A) {x : A} (hx : x ∈ I) : -x ∈ I :=
  I.toSubmodule.neg_mem hx

theorem sub_mem (I : StarTwoSidedIdeal R A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x - y ∈ I :=
  I.toSubmodule.sub_mem hx hy

theorem smul_mem (I : StarTwoSidedIdeal R A) (r : R) {x : A} (hx : x ∈ I) :
    r • x ∈ I :=
  I.toSubmodule.smul_mem r hx

theorem sum_mem (I : StarTwoSidedIdeal R A) {ι : Type*} {s : Finset ι} {f : ι → A}
    (hf : ∀ i ∈ s, f i ∈ I) :
    ∑ i ∈ s, f i ∈ I :=
  I.toSubmodule.sum_mem hf

theorem mul_mem_left (I : StarTwoSidedIdeal R A) (a : A) {x : A} (hx : x ∈ I) :
    a * x ∈ I :=
  I.mul_mem_left' a hx

theorem mul_mem_right (I : StarTwoSidedIdeal R A) {x : A} (b : A) (hx : x ∈ I) :
    x * b ∈ I :=
  I.mul_mem_right' b hx

theorem star_mem (I : StarTwoSidedIdeal R A) {x : A} (hx : x ∈ I) : star x ∈ I :=
  I.star_mem' hx

/-- Infimum of a family of two-sided self-adjoint ideals. -/
instance : InfSet (StarTwoSidedIdeal R A) where
  sInf T :=
    { carrier := { x : A | ∀ I ∈ T, x ∈ I }
      zero_mem' := fun I _ ↦ I.zero_mem
      add_mem' := fun hx hy I hI ↦ I.add_mem (hx I hI) (hy I hI)
      smul_mem' := fun r _ hx I hI ↦ I.smul_mem r (hx I hI)
      mul_mem_left' := fun a {_} hx I hI ↦ I.mul_mem_left a (hx I hI)
      mul_mem_right' := fun {_} b hx I hI ↦ I.mul_mem_right b (hx I hI)
      star_mem' := fun {_} hx I hI ↦ I.star_mem (hx I hI) }

@[simp]
theorem mem_sInf {T : Set (StarTwoSidedIdeal R A)} {x : A} :
    x ∈ sInf T ↔ ∀ I ∈ T, x ∈ I :=
  Iff.rfl

instance : CompleteLattice (StarTwoSidedIdeal R A) :=
  let _ : PartialOrder (StarTwoSidedIdeal R A) :=
    PartialOrder.lift (fun I : StarTwoSidedIdeal R A ↦ (I : Set A)) SetLike.coe_injective
  completeLatticeOfInf (StarTwoSidedIdeal R A) fun _ ↦
    ⟨fun _ hI _ hx ↦ hx _ hI, fun _ hJ _ hx _ hI ↦ hJ hI hx⟩

@[simp]
theorem le_iff {I J : StarTwoSidedIdeal R A} :
    I ≤ J ↔ ∀ x : A, x ∈ I → x ∈ J :=
  Iff.rfl

@[simp]
theorem toSubmodule_le_toSubmodule {I J : StarTwoSidedIdeal R A} :
    I.toSubmodule ≤ J.toSubmodule ↔ I ≤ J :=
  Iff.rfl

theorem toSubmodule_injective :
    Function.Injective (StarTwoSidedIdeal.toSubmodule (R := R) (A := A)) := fun _ _ h ↦
  ext fun x ↦ by rw [← mem_toSubmodule, h, mem_toSubmodule]

/-- Construct a `StarTwoSidedIdeal` from an $R$-submodule closed under left/right multiplication
and `star`. -/
def ofSubmodule (M : Submodule R A)
    (hmul_left : ∀ (a : A) {x : A}, x ∈ M → a * x ∈ M)
    (hmul_right : ∀ {x : A} (b : A), x ∈ M → x * b ∈ M)
    (hstar : ∀ {x : A}, x ∈ M → star x ∈ M) :
    StarTwoSidedIdeal R A where
  toSubmodule := M
  mul_mem_left' a {_} hx := hmul_left a hx
  mul_mem_right' {_} b hx := hmul_right b hx
  star_mem' {_} hx := hstar hx

@[simp]
theorem mem_ofSubmodule (M : Submodule R A)
    (hmul_left : ∀ (a : A) {x : A}, x ∈ M → a * x ∈ M)
    (hmul_right : ∀ {x : A} (b : A), x ∈ M → x * b ∈ M)
    (hstar : ∀ {x : A}, x ∈ M → star x ∈ M) {x : A} :
    x ∈ ofSubmodule M hmul_left hmul_right hstar ↔ x ∈ M :=
  Iff.rfl

@[simp]
theorem toSubmodule_ofSubmodule (M : Submodule R A)
    (hmul_left : ∀ (a : A) {x : A}, x ∈ M → a * x ∈ M)
    (hmul_right : ∀ {x : A} (b : A), x ∈ M → x * b ∈ M)
    (hstar : ∀ {x : A}, x ∈ M → star x ∈ M) :
    (ofSubmodule M hmul_left hmul_right hstar).toSubmodule = M := by
  rfl

/-- The kernel of a non-unital $*$-algebra homomorphism is a two-sided self-adjoint ideal. -/
def ker {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (φ : A →⋆ₙₐ[R] B) : StarTwoSidedIdeal R A where
  carrier := { x : A | φ x = 0 }
  zero_mem' := map_zero φ
  add_mem' hx hy := by
    change φ (_ + _) = 0
    rw [map_add, hx, hy, add_zero]
  smul_mem' r _ hx := by
    change φ (r • _) = 0
    rw [map_smul, hx, smul_zero]
  mul_mem_left' a {_} hx := by
    change φ (a * _) = 0
    rw [map_mul, hx, mul_zero]
  mul_mem_right' {_} b hx := by
    change φ (_ * b) = 0
    rw [map_mul, hx, zero_mul]
  star_mem' {_} hx := by
    change φ (star _) = 0
    rw [map_star, hx, star_zero]

@[simp]
theorem mem_ker {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (φ : A →⋆ₙₐ[R] B) {x : A} :
    x ∈ ker φ ↔ φ x = 0 :=
  Iff.rfl

/-- The two-sided self-adjoint ideal generated by a subset $S \subseteq A$. -/
def generate (S : Set A) : StarTwoSidedIdeal R A :=
  sInf { I : StarTwoSidedIdeal R A | S ⊆ (I : Set A) }

theorem mem_generate_iff {S : Set A} {x : A} :
    x ∈ generate (R := R) S ↔ ∀ I : StarTwoSidedIdeal R A, S ⊆ (I : Set A) → x ∈ I :=
  Iff.rfl

theorem subset_generate (S : Set A) : S ⊆ (generate (R := R) S : Set A) :=
  fun _ hx _ hI ↦ hI hx

theorem generate_le_iff {S : Set A} {I : StarTwoSidedIdeal R A} :
    generate (R := R) S ≤ I ↔ S ⊆ (I : Set A) :=
  ⟨fun h ↦ Set.Subset.trans (subset_generate S) h, fun h _ hx ↦ hx I h⟩

theorem generate_mono {S T : Set A} (h : S ⊆ T) :
    generate (R := R) S ≤ generate (R := R) T :=
  generate_le_iff.mpr (Set.Subset.trans h (subset_generate T))

/-! ### Quotient $*$-algebra structure on $A / I$ -/

/-- Multiplication on the quotient $A / I$ by a two-sided self-adjoint ideal $I$. -/
def mulQuot (I : StarTwoSidedIdeal R A) (x y : A ⧸ I.toSubmodule) : A ⧸ I.toSubmodule :=
  Quotient.liftOn₂' x y (fun a b ↦ Submodule.Quotient.mk (p := I.toSubmodule) (a * b))
    fun a₁ b₁ a₂ b₂ ha hb ↦ by
      rw [Submodule.Quotient.eq]
      have ha' : a₁ - a₂ ∈ I := (Submodule.quotientRel_def I.toSubmodule).mp ha
      have hb' : b₁ - b₂ ∈ I := (Submodule.quotientRel_def I.toSubmodule).mp hb
      have hsplit : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by noncomm_ring
      rw [mem_toSubmodule, hsplit]
      exact I.add_mem (I.mul_mem_right b₁ ha') (I.mul_mem_left a₂ hb')

/-- Involution on the quotient $A / I$ by a two-sided self-adjoint ideal $I$. -/
def starQuot (I : StarTwoSidedIdeal R A) (x : A ⧸ I.toSubmodule) : A ⧸ I.toSubmodule :=
  Quotient.liftOn' x (fun a ↦ Submodule.Quotient.mk (p := I.toSubmodule) (star a)) fun a b h ↦ by
    rw [Submodule.Quotient.eq, ← star_sub]
    exact I.star_mem ((Submodule.quotientRel_def I.toSubmodule).mp h)

instance instMulQuotient (I : StarTwoSidedIdeal R A) : Mul (A ⧸ I.toSubmodule) where
  mul := mulQuot I

instance instStarQuotient (I : StarTwoSidedIdeal R A) : Star (A ⧸ I.toSubmodule) where
  star := starQuot I

@[simp]
theorem mk_mul_mk (I : StarTwoSidedIdeal R A) (a b : A) :
    (Submodule.Quotient.mk (p := I.toSubmodule) a) *
        (Submodule.Quotient.mk (p := I.toSubmodule) b) =
      Submodule.Quotient.mk (p := I.toSubmodule) (a * b) := by
  rfl

@[simp]
theorem star_mk (I : StarTwoSidedIdeal R A) (a : A) :
    star (Submodule.Quotient.mk (p := I.toSubmodule) a) =
      Submodule.Quotient.mk (p := I.toSubmodule) (star a) := by
  rfl

instance instNonUnitalRingQuotient (I : StarTwoSidedIdeal R A) :
    NonUnitalRing (A ⧸ I.toSubmodule) where
  __ := (inferInstance : AddCommGroup (A ⧸ I.toSubmodule))
  zero_mul x := Quotient.inductionOn' x fun a ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (0 * a) = 0
    rw [zero_mul]; rfl
  mul_zero x := Quotient.inductionOn' x fun a ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (a * 0) = 0
    rw [mul_zero]; rfl
  left_distrib x y z :=
    Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦
      Quotient.inductionOn' z fun c ↦ by
        change Submodule.Quotient.mk (p := I.toSubmodule) (a * (b + c)) =
          Submodule.Quotient.mk (p := I.toSubmodule) (a * b + a * c)
        rw [mul_add]
  right_distrib x y z :=
    Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦
      Quotient.inductionOn' z fun c ↦ by
        change Submodule.Quotient.mk (p := I.toSubmodule) ((a + b) * c) =
          Submodule.Quotient.mk (p := I.toSubmodule) (a * c + b * c)
        rw [add_mul]
  mul_assoc x y z :=
    Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦
      Quotient.inductionOn' z fun c ↦ by
        change Submodule.Quotient.mk (p := I.toSubmodule) (a * b * c) =
          Submodule.Quotient.mk (p := I.toSubmodule) (a * (b * c))
        rw [mul_assoc]

instance instStarRingQuotient (I : StarTwoSidedIdeal R A) :
    StarRing (A ⧸ I.toSubmodule) where
  star_involutive x := Quotient.inductionOn' x fun a ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (star (star a)) =
      Submodule.Quotient.mk (p := I.toSubmodule) a
    rw [star_star]
  star_mul x y := Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (star (a * b)) =
      Submodule.Quotient.mk (p := I.toSubmodule) (star b * star a)
    rw [star_mul]
  star_add x y := Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (star (a + b)) =
      Submodule.Quotient.mk (p := I.toSubmodule) (star a + star b)
    rw [star_add]

instance instIsScalarTowerQuotient (I : StarTwoSidedIdeal R A) :
    IsScalarTower R (A ⧸ I.toSubmodule) (A ⧸ I.toSubmodule) where
  smul_assoc r x y := Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) ((r • a) * b) =
      Submodule.Quotient.mk (p := I.toSubmodule) (r • (a * b))
    rw [smul_mul_assoc]

instance instSMulCommClassQuotient (I : StarTwoSidedIdeal R A) :
    SMulCommClass R (A ⧸ I.toSubmodule) (A ⧸ I.toSubmodule) where
  smul_comm r x y := Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (r • (a * b)) =
      Submodule.Quotient.mk (p := I.toSubmodule) (a * (r • b))
    rw [mul_smul_comm]

instance instStarModuleQuotient (I : StarTwoSidedIdeal R A) :
    StarModule R (A ⧸ I.toSubmodule) where
  star_smul r x := Quotient.inductionOn' x fun a ↦ by
    change Submodule.Quotient.mk (p := I.toSubmodule) (star (r • a)) =
      Submodule.Quotient.mk (p := I.toSubmodule) (star r • star a)
    rw [star_smul]

/-- The canonical quotient $*$-algebra homomorphism $A \to⋆ₙₐ[R] A / I$. -/
def mkQ (I : StarTwoSidedIdeal R A) : A →⋆ₙₐ[R] (A ⧸ I.toSubmodule) where
  toFun := Submodule.Quotient.mk (p := I.toSubmodule)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

theorem mkQ_apply (I : StarTwoSidedIdeal R A) (a : A) :
    I.mkQ a = Submodule.Quotient.mk (p := I.toSubmodule) a := by
  rfl

theorem mkQ_surjective (I : StarTwoSidedIdeal R A) : Function.Surjective I.mkQ :=
  Submodule.Quotient.mk_surjective I.toSubmodule

@[simp]
theorem mkQ_eq_zero_iff (I : StarTwoSidedIdeal R A) {a : A} :
    I.mkQ a = 0 ↔ a ∈ I :=
  Submodule.Quotient.mk_eq_zero I.toSubmodule

@[simp]
theorem ker_mkQ (I : StarTwoSidedIdeal R A) : ker I.mkQ = I :=
  ext fun _ ↦ mkQ_eq_zero_iff I

/-- Universal property of the quotient $*$-algebra $A / I$: any $*$-algebra homomorphism
$\varphi : A \to⋆ₙₐ[R] B$ vanishing on $I$ factors uniquely through $A / I$. -/
def liftQ {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (I : StarTwoSidedIdeal R A) (φ : A →⋆ₙₐ[R] B) (hI : I ≤ ker φ) :
    (A ⧸ I.toSubmodule) →⋆ₙₐ[R] B where
  toFun x := Quotient.liftOn' x φ fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub]
    exact hI ((Submodule.quotientRel_def I.toSubmodule).mp hab)
  map_zero' := map_zero φ
  map_add' x y := Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦ map_add φ a b
  map_smul' r x := Quotient.inductionOn' x fun a ↦ map_smul φ r a
  map_mul' x y := Quotient.inductionOn' x fun a ↦ Quotient.inductionOn' y fun b ↦ map_mul φ a b
  map_star' x := Quotient.inductionOn' x fun a ↦ map_star φ a

@[simp]
theorem liftQ_mkQ {B : Type*} [NonUnitalRing B] [StarRing B] [Module R B]
    (I : StarTwoSidedIdeal R A) (φ : A →⋆ₙₐ[R] B) (hI : I ≤ ker φ) (a : A) :
    liftQ I φ hI (I.mkQ a) = φ a := by
  rfl

/-- Natural quotient $*$-algebra homomorphism $A / I \to⋆ₙₐ[R] A / J$ induced by an inclusion
$I \le J$ of two-sided self-adjoint ideals. -/
def quotientMap (I J : StarTwoSidedIdeal R A) (hIJ : I ≤ J) :
    (A ⧸ I.toSubmodule) →⋆ₙₐ[R] (A ⧸ J.toSubmodule) :=
  liftQ I J.mkQ (by rwa [ker_mkQ])

@[simp]
theorem quotientMap_mkQ (I J : StarTwoSidedIdeal R A) (hIJ : I ≤ J) (a : A) :
    quotientMap I J hIJ (I.mkQ a) = J.mkQ a := by
  rfl

end Basic

end StarTwoSidedIdeal

/-! ## $\mathbb{Z}^k$-graded ideals of $\mathrm{EP}_R(G, \Lambda)$ and quotient grading -/

section GradedIdeals

variable {R : Type w} [CommRing R] [StarRing R]
variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ}

/-- A two-sided self-adjoint ideal $I$ of $\mathrm{EP}_R(G, \Lambda)$ is $\mathbb{Z}^k$-graded
(`main.tex:560, 594, 647`) if it is invariant under every homogeneous projection
$\pi_n : \mathrm{EP}_R(G, \Lambda) \to \mathrm{EP}_R(G, \Lambda)_n$. -/
def IsGradedIdeal (I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)) : Prop :=
  ∀ a ∈ I, ∀ n : Fin k → ℤ, ExelPardoAlgebra.homogProjLinear R S n a ∈ I

/-- If $I$ is $\mathbb{Z}^k$-graded, the canonical quotient map `I.mkQ` has $\mathbb{Z}^k$-graded
kernel, matching the grading hypothesis of `ExelPardoAlgebra.graded_uniqueness`. -/
theorem IsGradedIdeal.mkQ_graded {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) (a : ExelPardoAlgebra R S) (ha : I.mkQ a = 0) (n : Fin k → ℤ) :
    I.mkQ (ExelPardoAlgebra.homogProjLinear R S n a) = 0 :=
  (I.mkQ_eq_zero_iff).mpr (hI a ((I.mkQ_eq_zero_iff).mp ha) n)

/-- Any ideal whose underlying submodule is spanned by homogeneous elements is $\mathbb{Z}^k$-graded
(`main.tex:602`). -/
theorem IsGradedIdeal.of_span_homogeneous {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    {T : Set (ExelPardoAlgebra R S)}
    (hspan : I.toSubmodule = Submodule.span R T)
    (hhomog : ∀ t ∈ T, ∃ m : Fin k → ℤ, t ∈ ExelPardoAlgebra.homogeneousSubmodule R S m) :
    IsGradedIdeal I := by
  intro a ha n
  have ha' : a ∈ Submodule.span R T := by rwa [← hspan]
  clear ha
  induction ha' using Submodule.span_induction with
  | mem t ht =>
    rcases hhomog t ht with ⟨m, hm⟩
    rw [ExelPardoAlgebra.homogProjLinear_of_mem hm n]
    split_ifs
    · change t ∈ I.toSubmodule
      rw [hspan]
      exact Submodule.subset_span ht
    · exact I.zero_mem
  | zero =>
    rw [map_zero]
    exact I.zero_mem
  | add x y _ _ ihx ihy =>
    rw [map_add]
    exact I.add_mem ihx ihy
  | smul r x _ ih =>
    rw [map_smul]
    exact I.smul_mem r ih

/-- The degree-$n$ homogeneous piece $I \cap \mathrm{EP}_R(G, \Lambda)_n$ viewed as an
$R$-submodule of $I$. -/
noncomputable def gradedIdealPiece (I : StarTwoSidedIdeal R (ExelPardoAlgebra R S))
    (n : Fin k → ℤ) : Submodule R I.toSubmodule :=
  (ExelPardoAlgebra.homogeneousSubmodule R S n).comap I.toSubmodule.subtype

@[simp]
theorem mem_gradedIdealPiece {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)} {n : Fin k → ℤ}
    {x : I.toSubmodule} :
    x ∈ gradedIdealPiece I n ↔
      (x : ExelPardoAlgebra R S) ∈ ExelPardoAlgebra.homogeneousSubmodule R S n :=
  Iff.rfl

/-- A $\mathbb{Z}^k$-graded ideal $I$ decomposes as the internal direct sum
$I = \bigoplus_{n \in \mathbb{Z}^k} (I \cap \mathrm{EP}_R(G, \Lambda)_n)$. -/
@[instance_reducible]
noncomputable def IsGradedIdeal.directSumDecomposition
    {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)} (hI : IsGradedIdeal I) :
    DirectSum.Decomposition (gradedIdealPiece I) where
  decompose' x :=
    DFinsupp.mk (ExelPardoAlgebra.homogProjLinear_finite_support x.1).choose
      fun n ↦ ⟨⟨ExelPardoAlgebra.homogProjLinear R S n.1 x.1, hI x.1 x.2 n.1⟩,
        ExelPardoAlgebra.homogProjLinear_mem n.1 x.1⟩
  left_inv x := by
    classical
    apply Subtype.ext
    have hspec := (ExelPardoAlgebra.homogProjLinear_finite_support x.1).choose_spec
    let F := (ExelPardoAlgebra.homogProjLinear_finite_support x.1).choose
    let d : DirectSum (Fin k → ℤ) (fun n ↦ gradedIdealPiece I n) :=
      DFinsupp.mk F fun n ↦
        ⟨⟨ExelPardoAlgebra.homogProjLinear R S n.1 x.1, hI x.1 x.2 n.1⟩,
          ExelPardoAlgebra.homogProjLinear_mem n.1 x.1⟩
    have hd_apply : ∀ n : Fin k → ℤ,
        ((d n : I.toSubmodule) : ExelPardoAlgebra R S) =
          ExelPardoAlgebra.homogProjLinear R S n x.1 := by
      intro n
      dsimp [d]
      split_ifs with h
      · rfl
      · exact (hspec.1 n h).symm
    change ((DirectSum.coeAddMonoidHom (gradedIdealPiece I) d : I.toSubmodule) :
      ExelPardoAlgebra R S) = x.1
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    dsimp [DFinsupp.sum]
    have hsupp : d.support ⊆ F := fun n hn ↦ by
      rw [DFinsupp.mem_support_toFun] at hn
      by_contra hnot
      exact hn (Subtype.ext (Subtype.ext (by rw [hd_apply]; exact hspec.1 n hnot)))
    rw [Finset.sum_subset hsupp fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn]; rfl]
    change I.toSubmodule.subtype (∑ n ∈ F, (d n : I.toSubmodule)) = x.1
    rw [map_sum]
    change (∑ n ∈ F, ((d n : I.toSubmodule) : ExelPardoAlgebra R S)) = x.1
    rw [Finset.sum_congr rfl fun n _ ↦ hd_apply n]
    exact hspec.2.symm
  right_inv d := by
    classical
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    apply Subtype.ext
    let y : I.toSubmodule := DirectSum.coeAddMonoidHom (gradedIdealPiece I) d
    have hspec := (ExelPardoAlgebra.homogProjLinear_finite_support y.1).choose_spec
    have hproj : ExelPardoAlgebra.homogProjLinear R S n y.1 =
        ((d n : I.toSubmodule) : ExelPardoAlgebra R S) := by
      dsimp [y]
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      dsimp [DFinsupp.sum]
      rw [Submodule.coe_sum, map_sum]
      rw [Finset.sum_congr rfl fun m _ ↦
        ExelPardoAlgebra.homogProjLinear_of_mem (mem_gradedIdealPiece.mp (d m).2) n,
        Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [DFinsupp.notMem_support_iff.mp h]; rfl
    change (((DFinsupp.mk (ExelPardoAlgebra.homogProjLinear_finite_support y.1).choose
      (fun m ↦ (⟨⟨ExelPardoAlgebra.homogProjLinear R S m.1 y.1, hI y.1 y.2 m.1⟩,
        ExelPardoAlgebra.homogProjLinear_mem m.1 y.1⟩ : gradedIdealPiece I m.1)) :
        DirectSum (Fin k → ℤ) (fun m ↦ gradedIdealPiece I m)) n :
      I.toSubmodule) : ExelPardoAlgebra R S) = ((d n : I.toSubmodule) : ExelPardoAlgebra R S)
    dsimp [DFinsupp.mk]
    split_ifs with h
    · exact hproj
    · exact (hspec.1 n h).symm.trans hproj

/-- Characterization of $\mathbb{Z}^k$-graded ideals: $I$ is $\mathbb{Z}^k$-graded if and only if
$I = \bigvee_{n \in \mathbb{Z}^k} (I \cap \mathrm{EP}_R(G, \Lambda)_n)$. -/
theorem isGradedIdeal_iff_eq_iSup_inf {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)} :
    IsGradedIdeal I ↔
      I.toSubmodule = ⨆ n : Fin k → ℤ,
        I.toSubmodule ⊓ ExelPardoAlgebra.homogeneousSubmodule R S n := by
  constructor
  · intro hI
    apply le_antisymm
    · intro a ha
      obtain ⟨F, _, hF⟩ := ExelPardoAlgebra.homogProjLinear_finite_support a
      rw [hF]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      exact Submodule.mem_iSup_of_mem n ⟨hI a ha n, ExelPardoAlgebra.homogProjLinear_mem n a⟩
    · exact iSup_le fun _ ↦ inf_le_left
  · intro heq a ha n
    have ha' : a ∈ ⨆ m : Fin k → ℤ,
        I.toSubmodule ⊓ ExelPardoAlgebra.homogeneousSubmodule R S m := by
      rwa [← heq]
    clear ha
    induction ha' using Submodule.iSup_induction' with
    | mem m x hx =>
      rw [ExelPardoAlgebra.homogProjLinear_of_mem hx.2 n]
      split_ifs
      · exact hx.1
      · exact I.zero_mem
    | zero =>
      rw [map_zero]
      exact I.zero_mem
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact I.add_mem ihx ihy

/-- Characterization of $\mathbb{Z}^k$-graded ideals via `DirectSum.Decomposition`: $I$ is
$\mathbb{Z}^k$-graded if and only if $I$ admits a `DirectSum.Decomposition` into its homogeneous
pieces $I \cap \mathrm{EP}_R(G, \Lambda)_n$. -/
theorem isGradedIdeal_iff_nonempty_decomposition {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)} :
    IsGradedIdeal I ↔ Nonempty (DirectSum.Decomposition (gradedIdealPiece I)) := by
  constructor
  · exact fun hI ↦ ⟨hI.directSumDecomposition⟩
  · rintro ⟨hd⟩
    classical
    rw [isGradedIdeal_iff_eq_iSup_inf]
    apply le_antisymm
    · intro a ha
      have hleft : DirectSum.coeAddMonoidHom (gradedIdealPiece I) (hd.decompose' ⟨a, ha⟩) =
          ⟨a, ha⟩ := hd.left_inv ⟨a, ha⟩
      have hval := congrArg Subtype.val hleft
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum] at hval
      dsimp [DFinsupp.sum] at hval
      rw [Submodule.coe_sum] at hval
      rw [← hval]
      refine Submodule.sum_mem _ fun n _ ↦ ?_
      exact Submodule.mem_iSup_of_mem n ⟨(hd.decompose' ⟨a, ha⟩ n).1.2, (hd.decompose' ⟨a, ha⟩ n).2⟩
    · exact iSup_le fun _ ↦ inf_le_left

/-- The degree-$n$ homogeneous component of the quotient $\mathrm{EP}_R(G, \Lambda) / I$,
defined as the image of $\mathrm{EP}_R(G, \Lambda)_n$ under `I.toSubmodule.mkQ`
(`main.tex:647`). -/
noncomputable def quotientHomogSubmodule (I : StarTwoSidedIdeal R (ExelPardoAlgebra R S))
    (n : Fin k → ℤ) : Submodule R (ExelPardoAlgebra R S ⧸ I.toSubmodule) :=
  Submodule.map I.toSubmodule.mkQ (ExelPardoAlgebra.homogeneousSubmodule R S n)

@[simp]
theorem mem_quotientHomogSubmodule {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    {n : Fin k → ℤ} {q : ExelPardoAlgebra R S ⧸ I.toSubmodule} :
    q ∈ quotientHomogSubmodule I n ↔
      ∃ a ∈ ExelPardoAlgebra.homogeneousSubmodule R S n, I.mkQ a = q :=
  Iff.rfl

/-- The degree-$n$ homogeneous projection on the quotient $\mathrm{EP}_R(G, \Lambda) / I$
for a $\mathbb{Z}^k$-graded ideal $I$. -/
noncomputable def quotientHomogProj {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) (n : Fin k → ℤ) :
    (ExelPardoAlgebra R S ⧸ I.toSubmodule) →ₗ[R] (ExelPardoAlgebra R S ⧸ I.toSubmodule) :=
  I.toSubmodule.liftQ (I.toSubmodule.mkQ.comp (ExelPardoAlgebra.homogProjLinear R S n))
    fun a ha ↦ by
      change I.mkQ (ExelPardoAlgebra.homogProjLinear R S n a) = 0
      exact (I.mkQ_eq_zero_iff).mpr (hI a ha n)

@[simp]
theorem quotientHomogProj_mkQ {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) (n : Fin k → ℤ) (a : ExelPardoAlgebra R S) :
    quotientHomogProj hI n (I.mkQ a) = I.mkQ (ExelPardoAlgebra.homogProjLinear R S n a) := by
  rfl

theorem quotientHomogProj_mem {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) (n : Fin k → ℤ) (q : ExelPardoAlgebra R S ⧸ I.toSubmodule) :
    quotientHomogProj hI n q ∈ quotientHomogSubmodule I n := by
  rcases I.mkQ_surjective q with ⟨a, rfl⟩
  rw [quotientHomogProj_mkQ]
  exact ⟨ExelPardoAlgebra.homogProjLinear R S n a,
    ExelPardoAlgebra.homogProjLinear_mem n a, rfl⟩

theorem quotientHomogProj_of_mem {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) {m : Fin k → ℤ} {q : ExelPardoAlgebra R S ⧸ I.toSubmodule}
    (hq : q ∈ quotientHomogSubmodule I m) (n : Fin k → ℤ) :
    quotientHomogProj hI n q = if m = n then q else 0 := by
  rcases hq with ⟨a, ha, rfl⟩
  change quotientHomogProj hI n (I.mkQ a) = if m = n then I.mkQ a else 0
  rw [quotientHomogProj_mkQ, ExelPardoAlgebra.homogProjLinear_of_mem ha n]
  split_ifs <;> simp

theorem quotientHomogProj_finite_support {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) (q : ExelPardoAlgebra R S ⧸ I.toSubmodule) :
    ∃ F : Finset (Fin k → ℤ),
      (∀ n : Fin k → ℤ, n ∉ F → quotientHomogProj hI n q = 0) ∧
        q = ∑ n ∈ F, quotientHomogProj hI n q := by
  rcases I.mkQ_surjective q with ⟨a, rfl⟩
  obtain ⟨F, hF_out, hF_sum⟩ := ExelPardoAlgebra.homogProjLinear_finite_support a
  refine ⟨F, fun n hn ↦ ?_, ?_⟩
  · rw [quotientHomogProj_mkQ, hF_out n hn, map_zero]
  · conv_lhs => rw [hF_sum]
    rw [map_sum]
    rfl

/-- For any $\mathbb{Z}^k$-graded ideal $I$ of $\mathrm{EP}_R(G, \Lambda)$, the quotient
$\mathrm{EP}_R(G, \Lambda) / I$ carries a natural $\mathbb{Z}^k$-grading
(`DirectSum.Decomposition`) with homogeneous components `quotientHomogSubmodule I n`
(`main.tex:647`). -/
@[instance_reducible]
noncomputable def quotientDirectSumDecomposition {I : StarTwoSidedIdeal R (ExelPardoAlgebra R S)}
    (hI : IsGradedIdeal I) :
    DirectSum.Decomposition (quotientHomogSubmodule I) where
  decompose' q :=
    DFinsupp.mk (quotientHomogProj_finite_support hI q).choose
      fun n ↦ ⟨quotientHomogProj hI n.1 q, quotientHomogProj_mem hI n.1 q⟩
  left_inv q := by
    classical
    have hspec := (quotientHomogProj_finite_support hI q).choose_spec
    let F := (quotientHomogProj_finite_support hI q).choose
    let d : DirectSum (Fin k → ℤ) (fun n ↦ quotientHomogSubmodule I n) :=
      DFinsupp.mk F fun n ↦ ⟨quotientHomogProj hI n.1 q, quotientHomogProj_mem hI n.1 q⟩
    have hd_apply : ∀ n : Fin k → ℤ,
        (d n : ExelPardoAlgebra R S ⧸ I.toSubmodule) = quotientHomogProj hI n q := by
      intro n
      dsimp [d]
      split_ifs with h
      · rfl
      · exact (hspec.1 n h).symm
    change DirectSum.coeAddMonoidHom (quotientHomogSubmodule I) d = q
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
    dsimp [DFinsupp.sum]
    have hsupp : d.support ⊆ F := fun n hn ↦ by
      rw [DFinsupp.mem_support_toFun] at hn
      by_contra hnot
      exact hn (Subtype.ext (by rw [hd_apply]; exact hspec.1 n hnot))
    rw [Finset.sum_subset hsupp fun n _ hn ↦ by rw [DFinsupp.notMem_support_iff.mp hn]; rfl,
      Finset.sum_congr rfl fun n _ ↦ hd_apply n]
    exact hspec.2.symm
  right_inv d := by
    classical
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    let q : ExelPardoAlgebra R S ⧸ I.toSubmodule :=
      DirectSum.coeAddMonoidHom (quotientHomogSubmodule I) d
    have hspec := (quotientHomogProj_finite_support hI q).choose_spec
    have hproj : quotientHomogProj hI n q = (d n : ExelPardoAlgebra R S ⧸ I.toSubmodule) := by
      dsimp [q]
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum]
      dsimp [DFinsupp.sum]
      rw [map_sum, Finset.sum_congr rfl fun m _ ↦ quotientHomogProj_of_mem hI (d m).2 n,
        Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · rw [DFinsupp.notMem_support_iff.mp h]; rfl
    change ((DFinsupp.mk (quotientHomogProj_finite_support hI q).choose
      (fun m ↦ (⟨quotientHomogProj hI m.1 q, quotientHomogProj_mem hI m.1 q⟩ :
        quotientHomogSubmodule I m.1)) :
        DirectSum (Fin k → ℤ) (fun m ↦ quotientHomogSubmodule I m)) n :
      ExelPardoAlgebra R S ⧸ I.toSubmodule) =
      (d n : ExelPardoAlgebra R S ⧸ I.toSubmodule)
    dsimp [DFinsupp.mk]
    split_ifs with h
    · exact hproj
    · exact (hspec.1 n h).symm.trans hproj

end GradedIdeals

/-! ## Definition 6.2 & Lemma 6.5: $G$-hereditary, $G$-saturated subsets and
$\Lambda \setminus \Lambda H$ -/

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}

/-- Definition 6.2(1) (`main.tex:570-572`): a subset $H \subseteq \Lambda^0$ is
*$G$-hereditary* if $r(\mu) \in H \implies g \cdot s(\mu) \in H$ for all $g \in G$ and
$\mu \in \Lambda$. -/
def IsGHereditary (S : SelfSimilarKGraph G Γ) (H : Set Λ) : Prop :=
  H ⊆ Γ.vertices ∧ ∀ (g : G) (μ : Λ), Γ.r μ ∈ H → S.act g (Γ.s μ) ∈ H

theorem isGHereditary_iff (S : SelfSimilarKGraph G Γ) (H : Set Λ) :
    S.IsGHereditary H ↔
      H ⊆ Γ.vertices ∧ ∀ (g : G) (μ : Λ), Γ.r μ ∈ H → S.act g (Γ.s μ) ∈ H :=
  Iff.rfl

/-- Definition 6.2(2) (`main.tex:573`): a subset $H \subseteq \Lambda^0$ is
*$G$-saturated* if whenever $v \in \Lambda^0$ and $s(v\Lambda^n) \subseteq H$ for some
$n \in \mathbb{N}^k$, we have $v \in H$. -/
def IsGSaturated (_S : SelfSimilarKGraph G Γ) (H : Set Λ) : Prop :=
  ∀ v : Λ, Γ.d v = 0 → (∃ n : Fin k → ℕ, ∀ μ ∈ Γ.rowSlice v n, Γ.s μ ∈ H) → v ∈ H

theorem isGSaturated_iff (S : SelfSimilarKGraph G Γ) (H : Set Λ) :
    S.IsGSaturated H ↔
      ∀ v : Λ, Γ.d v = 0 → (∃ n : Fin k → ℕ, ∀ μ ∈ Γ.rowSlice v n, Γ.s μ ∈ H) → v ∈ H :=
  Iff.rfl

namespace IsGHereditary

variable {S : SelfSimilarKGraph G Γ} {H : Set Λ}

theorem subset_vertices (hH : S.IsGHereditary H) : H ⊆ Γ.vertices :=
  hH.1

theorem d_eq_zero (hH : S.IsGHereditary H) {v : Λ} (hv : v ∈ H) : Γ.d v = 0 :=
  Γ.mem_vertices.mp (hH.1 hv)

theorem hereditary (hH : S.IsGHereditary H) {μ : Λ} (hμ : Γ.r μ ∈ H) : Γ.s μ ∈ H := by
  simpa [S.one_act] using hH.2 1 μ hμ

theorem act_mem (hH : S.IsGHereditary H) (g : G) {v : Λ} (hv : v ∈ H) : S.act g v ∈ H := by
  have hdv : Γ.d v = 0 := hH.d_eq_zero hv
  have hrv : Γ.r v ∈ H := by rwa [Γ.r_of_d_eq_zero hdv]
  have h := hH.2 g v hrv
  rwa [Γ.s_of_d_eq_zero hdv] at h

theorem act_mem_iff (hH : S.IsGHereditary H) (g : G) {v : Λ} :
    S.act g v ∈ H ↔ v ∈ H :=
  ⟨fun h ↦ by simpa [S.act_inv_act] using hH.act_mem g⁻¹ h, hH.act_mem g⟩

theorem r_notMem_of_s_notMem (hH : S.IsGHereditary H) {μ : Λ} (hμ : Γ.s μ ∉ H) :
    Γ.r μ ∉ H :=
  fun hr ↦ hμ (hH.hereditary hr)

end IsGHereditary

end SelfSimilarKGraph

/-- The complementary path set $\Lambda \setminus \Lambda H = \{\mu \in \Lambda : s(\mu) \notin H\}$
(`main.tex:605`). -/
abbrev ComplPath {k : ℕ} {Λ : Type u} [Countable Λ] [DecidableEq Λ]
    (Γ : KGraph k Λ) (H : Set Λ) : Type u :=
  { μ : Λ // Γ.s μ ∉ H }

namespace KGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]

/-- The complementary $k$-subgraph $\Lambda \setminus \Lambda H$ associated to a $G$-hereditary,
$G$-saturated subset $H \subseteq \Lambda^0$ (`main.tex:605-609`). It is again a row-finite
$k$-graph without sources. -/
noncomputable def complSubgraph (Γ : KGraph k Λ) {S : SelfSimilarKGraph G Γ} (H : Set Λ)
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) :
    KGraph k (ComplPath Γ H) := by
  classical
  exact
    { r := fun μ ↦ ⟨Γ.r μ.1, by rw [Γ.s_r]; exact hH.r_notMem_of_s_notMem μ.2⟩
      s := fun μ ↦ ⟨Γ.s μ.1, by rw [Γ.s_s]; exact μ.2⟩
      d := fun μ ↦ Γ.d μ.1
      comp := fun μ ν ↦
        if h : Γ.s μ.1 = Γ.r ν.1 then
          ⟨Γ.comp μ.1 ν.1, by rw [Γ.s_comp h]; exact ν.2⟩
        else μ
      d_r := fun μ ↦ Γ.d_r μ.1
      d_s := fun μ ↦ Γ.d_s μ.1
      r_of_d_eq_zero := fun hv ↦ Subtype.ext (Γ.r_of_d_eq_zero hv)
      s_of_d_eq_zero := fun hv ↦ Subtype.ext (Γ.s_of_d_eq_zero hv)
      r_comp := fun {μ ν} h ↦ by
        have h' : Γ.s μ.1 = Γ.r ν.1 := congrArg Subtype.val h
        apply Subtype.ext
        simp only [h', ↓reduceDIte]
        exact Γ.r_comp h'
      s_comp := fun {μ ν} h ↦ by
        have h' : Γ.s μ.1 = Γ.r ν.1 := congrArg Subtype.val h
        apply Subtype.ext
        simp only [h', ↓reduceDIte]
        exact Γ.s_comp h'
      d_comp := fun {μ ν} h ↦ by
        have h' : Γ.s μ.1 = Γ.r ν.1 := congrArg Subtype.val h
        simp only [h', ↓reduceDIte]
        exact Γ.d_comp h'
      comp_assoc := fun {μ ν η} h1 h2 ↦ by
        have h1' : Γ.s μ.1 = Γ.r ν.1 := congrArg Subtype.val h1
        have h2' : Γ.s ν.1 = Γ.r η.1 := congrArg Subtype.val h2
        have h12 : Γ.s (Γ.comp μ.1 ν.1) = Γ.r η.1 := by rw [Γ.s_comp h1', h2']
        apply Subtype.ext
        simp only [h1', h2', h12, Γ.r_comp h2', ↓reduceDIte]
        exact Γ.comp_assoc h1' h2'
      r_comp_self := fun μ ↦ by
        apply Subtype.ext
        simp only [Γ.s_r, ↓reduceDIte]
        exact Γ.r_comp_self μ.1
      comp_s_self := fun μ ↦ by
        apply Subtype.ext
        simp only [Γ.r_s, ↓reduceDIte]
        exact Γ.comp_s_self μ.1
      unique_factorization := fun μ m n hd ↦ by
        obtain ⟨⟨α, β⟩, ⟨hs, hdα, hdβ, hcomp⟩, huniq⟩ := Γ.unique_factorization μ.1 m n hd
        have hβ : Γ.s β ∉ H := by
          have : Γ.s β = Γ.s μ.1 := by rw [← hcomp, Γ.s_comp hs]
          rw [this]; exact μ.2
        have hα : Γ.s α ∉ H := by
          rw [hs]; exact hH.r_notMem_of_s_notMem hβ
        refine ⟨(⟨α, hα⟩, ⟨β, hβ⟩), ⟨Subtype.ext hs, hdα, hdβ, ?_⟩, ?_⟩
        · apply Subtype.ext
          simp only [hs, ↓reduceDIte]
          exact hcomp
        · rintro ⟨α', β'⟩ ⟨hs', hdα', hdβ', hcomp'⟩
          have hs'' : Γ.s α'.1 = Γ.r β'.1 := congrArg Subtype.val hs'
          have hcomp'' : Γ.comp α'.1 β'.1 = μ.1 := by
            have := congrArg Subtype.val hcomp'
            simpa only [hs'', ↓reduceDIte] using this
          have hp := huniq (α'.1, β'.1) ⟨hs'', hdα', hdβ', hcomp''⟩
          exact Prod.ext (Subtype.ext (congrArg Prod.fst hp))
            (Subtype.ext (congrArg Prod.snd hp))
      rowSlice := fun v n ↦ (Γ.rowSlice v.1 n).subtype (fun μ ↦ Γ.s μ ∉ H)
      mem_rowSlice := fun {v n μ} ↦ by
        rw [Finset.mem_subtype, Γ.mem_rowSlice]
        constructor
        · rintro ⟨hdv, hr, hd⟩
          exact ⟨hdv, Subtype.ext hr, hd⟩
        · rintro ⟨hdv, hr, hd⟩
          exact ⟨hdv, congrArg Subtype.val hr, hd⟩
      rowSlice_nonempty := fun {v} hv n ↦ by
        by_contra hnot
        rw [Finset.not_nonempty_iff_eq_empty] at hnot
        have hall : ∀ μ ∈ Γ.rowSlice v.1 n, Γ.s μ ∈ H := by
          intro μ hμ
          by_contra hμ_not
          have hmem : (⟨μ, hμ_not⟩ : ComplPath Γ H) ∈
              (Γ.rowSlice v.1 n).subtype (fun x ↦ Γ.s x ∉ H) :=
            Finset.mem_subtype.mpr hμ
          rw [hnot] at hmem
          exact Finset.notMem_empty _ hmem
        have hvH : v.1 ∈ H := hS v.1 hv ⟨n, hall⟩
        exact v.2 (by rwa [Γ.s_of_d_eq_zero hv]) }

@[simp]
theorem complSubgraph_r_val {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {H : Set Λ}
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) (μ : ComplPath Γ H) :
    ((Γ.complSubgraph H hH hS).r μ).1 = Γ.r μ.1 := by
  rfl

@[simp]
theorem complSubgraph_s_val {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {H : Set Λ}
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) (μ : ComplPath Γ H) :
    ((Γ.complSubgraph H hH hS).s μ).1 = Γ.s μ.1 := by
  rfl

@[simp]
theorem complSubgraph_d {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {H : Set Λ}
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) (μ : ComplPath Γ H) :
    (Γ.complSubgraph H hH hS).d μ = Γ.d μ.1 := by
  rfl

theorem complSubgraph_comp_val {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {H : Set Λ}
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) {μ ν : ComplPath Γ H}
    (h : Γ.s μ.1 = Γ.r ν.1) :
    ((Γ.complSubgraph H hH hS).comp μ ν).1 = Γ.comp μ.1 ν.1 := by
  change (if h' : Γ.s μ.1 = Γ.r ν.1 then (⟨Γ.comp μ.1 ν.1, _⟩ : ComplPath Γ H) else μ).1 = _
  simp only [h, ↓reduceDIte]

theorem complSubgraph_rowSlice {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {H : Set Λ}
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) [DecidablePred (· ∈ H)]
    (v : ComplPath Γ H) (n : Fin k → ℕ) :
    (Γ.complSubgraph H hH hS).rowSlice v n =
      (Γ.rowSlice v.1 n).subtype (fun μ ↦ Γ.s μ ∉ H) := by
  ext μ
  rw [KGraph.mem_rowSlice, Finset.mem_subtype, Γ.mem_rowSlice]
  exact ⟨fun ⟨hdv, hr, hd⟩ ↦ ⟨hdv, congrArg Subtype.val hr, hd⟩,
    fun ⟨hdv, hr, hd⟩ ↦ ⟨hdv, Subtype.ext hr, hd⟩⟩

theorem sum_complSubgraph_rowSlice {M : Type*} [AddCommMonoid M]
    {Γ : KGraph k Λ} {S : SelfSimilarKGraph G Γ} {H : Set Λ}
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H)
    (v : ComplPath Γ H) (n : Fin k → ℕ) (f : Λ → M)
    (hf : ∀ μ ∈ Γ.rowSlice v.1 n, Γ.s μ ∈ H → f μ = 0) :
    ∑ μ ∈ (Γ.complSubgraph H hH hS).rowSlice v n, f μ.1 = ∑ μ ∈ Γ.rowSlice v.1 n, f μ := by
  classical
  rw [Γ.complSubgraph_rowSlice hH hS v n]
  trans ∑ μ ∈ (Γ.rowSlice v.1 n).filter (fun x ↦ Γ.s x ∉ H), f μ
  · refine Finset.sum_bij (fun μ _ ↦ μ.1) ?_ ?_ ?_ ?_
    · intro μ hμ
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hμ, μ.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro μ hμ
      rw [Finset.mem_filter] at hμ
      exact ⟨⟨μ, hμ.2⟩, Finset.mem_subtype.mpr hμ.1, rfl⟩
    · intro _ _; rfl
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun μ hμ ↦ ?_
    split_ifs with h
    · exact (hf μ hμ h).symm
    · rfl

end KGraph

namespace SelfSimilarKGraph

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}

/-- The restricted self-similar $k$-graph $(G, \Lambda \setminus \Lambda H,
\varphi|_{G \times (\Lambda \setminus \Lambda H)})$ (`main.tex:605-609`). -/
noncomputable def complSubgraph (S : SelfSimilarKGraph G Γ) (H : Set Λ)
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) :
    SelfSimilarKGraph G (Γ.complSubgraph H hH hS) where
  act g μ := ⟨S.act g μ.1, fun h ↦ μ.2 (by rw [S.s_act] at h; exact (hH.act_mem_iff g).mp h)⟩
  phi g μ := S.phi g μ.1
  one_act μ := Subtype.ext (S.one_act μ.1)
  mul_act g h μ := Subtype.ext (S.mul_act g h μ.1)
  d_act g μ := S.d_act g μ.1
  r_act g μ := Subtype.ext (S.r_act g μ.1)
  s_act g μ := Subtype.ext (S.s_act g μ.1)
  phi_mul g h μ := S.phi_mul g h μ.1
  act_comp g {μ ν} h := by
    have h' : Γ.s μ.1 = Γ.r ν.1 := congrArg Subtype.val h
    have hact : Γ.s (S.act g μ.1) = Γ.r (S.act (S.phi g μ.1) ν.1) := S.s_act_eq_r_phi_act g h'
    apply Subtype.ext
    change S.act g ((Γ.complSubgraph H hH hS).comp μ ν).1 =
      ((Γ.complSubgraph H hH hS).comp ⟨S.act g μ.1, _⟩ ⟨S.act (S.phi g μ.1) ν.1, _⟩).1
    rw [Γ.complSubgraph_comp_val hH hS h', Γ.complSubgraph_comp_val hH hS hact]
    exact S.act_comp g h'
  phi_act_s g μ := Subtype.ext (S.phi_act_s g μ.1)
  phi_comp g {μ ν} h := by
    have h' : Γ.s μ.1 = Γ.r ν.1 := congrArg Subtype.val h
    change S.phi g ((Γ.complSubgraph H hH hS).comp μ ν).1 = S.phi (S.phi g μ.1) ν.1
    rw [Γ.complSubgraph_comp_val hH hS h']
    exact S.phi_comp g h'
  phi_vertex g {_} hv := S.phi_vertex g hv

@[simp]
theorem complSubgraph_act_val (S : SelfSimilarKGraph G Γ) (H : Set Λ)
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) (g : G) (μ : ComplPath Γ H) :
    ((S.complSubgraph H hH hS).act g μ).1 = S.act g μ.1 := by
  rfl

@[simp]
theorem complSubgraph_phi (S : SelfSimilarKGraph G Γ) (H : Set Λ)
    (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) (g : G) (μ : ComplPath Γ H) :
    (S.complSubgraph H hH hS).phi g μ = S.phi g μ.1 := by
  rfl

/-- Lemma 6.5 (, `main.tex:607-613`):
If $(G, \Lambda)$ is a pseudo-free self-similar $k$-graph and $H \subseteq \Lambda^0$ is
$G$-hereditary and $G$-saturated, then $(G, \Lambda \setminus \Lambda H)$ is again pseudo-free. -/
theorem IsPseudoFree.complSubgraph {S : SelfSimilarKGraph G Γ} (hpf : S.IsPseudoFree)
    (H : Set Λ) (hH : S.IsGHereditary H) (hS : S.IsGSaturated H) :
    (S.complSubgraph H hH hS).IsPseudoFree := fun g μ hact hphi ↦
  hpf g μ.1 (congrArg Subtype.val hact) hphi

end SelfSimilarKGraph

end

end Papers.arxiv_2202_06906
