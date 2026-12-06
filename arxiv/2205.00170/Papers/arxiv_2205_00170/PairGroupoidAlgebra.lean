module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.CategoryTheory.Adjunction.Codiscrete
public import PaperLib.CategoryTheory.Groupoid.Basic
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.CategoryTheory.Category.QuiverTotal

/-!
# Pair Groupoid Convolution Algebra, States, and Global Bisections

Formalization of the pair groupoid convolution `*`-algebra, positive semidefinite groupoid
functions, normal states, and global bisections in Schwinger's picture of quantum mechanics on
finite sets:

1. **Pair groupoid convolution `*`-algebra, `L²` Hilbert space, and left regular representation**:
   we define `PairGroupoidAlgebra Ω` with convolution multiplication, identity, and
   conjugate-transpose involution, establish `pairGroupoidStarAlgEquiv Ω : PairGroupoidAlgebra Ω
   ≃⋆ₐ[ℂ] Matrix Ω Ω ℂ`, define `L2PairGroupoid Ω := EuclideanSpace ℂ (Ω × Ω)` with the
   Frobenius inner-product identity, and construct the faithful unital `*`-algebra representation
   `leftRegularRep : PairGroupoidAlgebra Ω →⋆ₐ[ℂ] (L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω)`.
2. **Tracial state, positive semidefinite groupoid functions, and normal states**:
   we define `tracialState Ω`, characterize `IsPosSemidefGroupoidFunc φ` via `Matrix.PosSemidef`,
   relate `normalFunctional φ` to the `L²` inner product and tracial product, and prove the state
   representation theorem for positive normalized linear functionals on `PairGroupoidAlgebra Ω`.
3. **Global bisections and isomorphism with the symmetric group**:
   for any groupoid `G`, we equip `GroupoidBisection G` with its canonical group law and
   homomorphism `toPermHom : GroupoidBisection G →* Equiv.Perm G`, and construct the explicit
   group isomorphism
   `pairGroupoidBisectionEquiv Ω : GroupoidBisection (Codiscrete Ω) ≃* Equiv.Perm Ω`.

## Main declarations

* `Papers.«arxiv-2205.00170».PairGroupoidAlgebra`,
  `Papers.«arxiv-2205.00170».pairGroupoidStarAlgEquiv`,
  `Papers.«arxiv-2205.00170».L2PairGroupoid`,
  `Papers.«arxiv-2205.00170».inner_eq_trace_conjTranspose_mul`,
  `Papers.«arxiv-2205.00170».leftRegularRep`,
  `Papers.«arxiv-2205.00170».leftRegularRep_injective`.
* `Papers.«arxiv-2205.00170».tracialState`,
  `Papers.«arxiv-2205.00170».IsPosSemidefGroupoidFunc`,
  `Papers.«arxiv-2205.00170».isPosSemidefGroupoidFunc_iff_posSemidef`,
  `Papers.«arxiv-2205.00170».normalFunctional`,
  `Papers.«arxiv-2205.00170».normalFunctional_pos_iff`,
  `Papers.«arxiv-2205.00170».existsUnique_normalFunctional_of_positive_normalized`.
* `Papers.«arxiv-2205.00170».GroupoidBisection`,
  `Papers.«arxiv-2205.00170».sourceSection`,
  `Papers.«arxiv-2205.00170».targetSection`,
  `Papers.«arxiv-2205.00170».toPermHom`,
  `Papers.«arxiv-2205.00170».permToBisection`,
  `Papers.«arxiv-2205.00170».pairGroupoidBisectionEquiv`.

## Source correspondence

* Source: `Tomography_koopman_revision_submitted.tex`,
  Section 4.2 (*Groupoid approach to Quantum Mechanics*, lines 373–435, and Frobenius inner
  product identity at line 480).

-/

public section

open CategoryTheory
open scoped Matrix ComplexOrder

namespace Papers.arxiv_2205_00170


section PairGroupoidAlgebraSection

/-- Convolution `*`-algebra `𝒱(𝒢(Ω))` of complex-valued functions on the pair groupoid `Ω × Ω`,
where `(k, j)` represents the arrow `j → k`. -/
structure PairGroupoidAlgebra (Ω : Type*) where
  /-- Underlying kernel function `(k, j) ↦ f (k, j)` on `Ω × Ω`. -/
  toFun : Ω × Ω → ℂ

namespace PairGroupoidAlgebra

section BasicOps

variable {Ω : Type*}

instance : DFunLike (PairGroupoidAlgebra Ω) (Ω × Ω) (fun _ ↦ ℂ) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; exact congrArg PairGroupoidAlgebra.mk h

@[ext] theorem ext {f g : PairGroupoidAlgebra Ω} (h : ∀ p : Ω × Ω, f p = g p) : f = g :=
  DFunLike.ext f g h

/-- Equivalence between functions `Ω × Ω → ℂ` and `PairGroupoidAlgebra Ω`. -/
def ofFun : (Ω × Ω → ℂ) ≃ PairGroupoidAlgebra Ω where
  toFun := PairGroupoidAlgebra.mk
  invFun := PairGroupoidAlgebra.toFun
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem ofFun_apply (f : Ω × Ω → ℂ) (p : Ω × Ω) : (ofFun f) p = f p := by rfl
@[simp, grind =] theorem ofFun_toFun (f : PairGroupoidAlgebra Ω) : ofFun f.toFun = f := by rfl

/-- Elementary basis element `δ_p` supported at a single pair `p : Ω × Ω` with value `c`. -/
def single [DecidableEq Ω] (p : Ω × Ω) (c : ℂ) : PairGroupoidAlgebra Ω :=
  ⟨fun q ↦ if q = p then c else 0⟩

theorem single_def [DecidableEq Ω] (p : Ω × Ω) (c : ℂ) :
    single p c = ⟨fun q ↦ if q = p then c else 0⟩ := by rfl

@[simp, grind =] theorem single_apply [DecidableEq Ω] (p q : Ω × Ω) (c : ℂ) :
    single p c q = if q = p then c else 0 := by rfl

theorem single_apply_self [DecidableEq Ω] (p : Ω × Ω) (c : ℂ) : single p c p = c := by simp

theorem single_apply_of_ne [DecidableEq Ω] {p q : Ω × Ω} (h : q ≠ p) (c : ℂ) :
    single p c q = 0 := by simp [h]

instance : Zero (PairGroupoidAlgebra Ω) := ⟨⟨0⟩⟩
instance : Add (PairGroupoidAlgebra Ω) := ⟨fun f g ↦ ⟨fun p ↦ f p + g p⟩⟩
instance : Neg (PairGroupoidAlgebra Ω) := ⟨fun f ↦ ⟨fun p ↦ -f p⟩⟩
instance : Sub (PairGroupoidAlgebra Ω) := ⟨fun f g ↦ ⟨fun p ↦ f p - g p⟩⟩
instance : SMul ℂ (PairGroupoidAlgebra Ω) := ⟨fun c f ↦ ⟨fun p ↦ c * f p⟩⟩
instance : SMul ℝ (PairGroupoidAlgebra Ω) := ⟨fun r f ↦ ⟨fun p ↦ (r : ℂ) * f p⟩⟩

@[simp, grind =] theorem zero_apply (p : Ω × Ω) : (0 : PairGroupoidAlgebra Ω) p = 0 := by rfl
@[simp, grind =] theorem add_apply (f g : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (f + g) p = f p + g p := by rfl
@[simp, grind =] theorem neg_apply (f : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (-f) p = -f p := by rfl
@[simp, grind =] theorem sub_apply (f g : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (f - g) p = f p - g p := by rfl
@[simp, grind =] theorem smul_apply (c : ℂ) (f : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (c • f) p = c * f p := by rfl
@[simp, grind =] theorem real_smul_apply (r : ℝ) (f : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (r • f) p = (r : ℂ) * f p := by rfl

instance instAddCommGroup : AddCommGroup (PairGroupoidAlgebra Ω) where
  add_assoc f g h := by ext p; exact add_assoc (f p) (g p) (h p)
  zero_add f := by ext p; exact zero_add (f p)
  add_zero f := by ext p; exact add_zero (f p)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext p; exact neg_add_cancel (f p)
  add_comm f g := by ext p; exact add_comm (f p) (g p)
  sub_eq_add_neg f g := by ext p; exact sub_eq_add_neg (f p) (g p)

instance instModuleComplex : Module ℂ (PairGroupoidAlgebra Ω) where
  one_smul f := by ext p; exact one_mul (f p)
  mul_smul a b f := by ext p; exact mul_assoc a b (f p)
  smul_zero a := by ext p; exact mul_zero a
  smul_add a f g := by ext p; exact mul_add a (f p) (g p)
  add_smul a b f := by ext p; exact add_mul a b (f p)
  zero_smul f := by ext p; exact zero_mul (f p)

instance instModuleReal : Module ℝ (PairGroupoidAlgebra Ω) where
  one_smul f := by ext p; simp
  mul_smul a b f := by ext p; simp [mul_assoc]
  smul_zero a := by ext p; simp
  smul_add a f g := by ext p; simp
  add_smul a b f := by ext p; simp [add_mul]
  zero_smul f := by ext p; simp

instance : IsScalarTower ℝ ℂ (PairGroupoidAlgebra Ω) where
  smul_assoc r c f := by ext p; simp [mul_assoc]

@[simp, grind =]
theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [ih]

/-- Any element `f : PairGroupoidAlgebra Ω` expands in the basis `single p 1`. -/
theorem eq_sum_single [Fintype Ω] [DecidableEq Ω] (f : PairGroupoidAlgebra Ω) :
    f = ∑ p : Ω × Ω, single p (f p) := by ext q; simp

/-- Any element `f : PairGroupoidAlgebra Ω` expands as `∑ p : Ω × Ω, f p • single p 1`. -/
theorem eq_sum_smul_single [Fintype Ω] [DecidableEq Ω] (f : PairGroupoidAlgebra Ω) :
    f = ∑ p : Ω × Ω, f p • single p 1 := by ext q; simp

end BasicOps

section RingStarAlgebra

variable {Ω : Type*}

instance instRing [Fintype Ω] [DecidableEq Ω] : Ring (PairGroupoidAlgebra Ω) where
  __ := instAddCommGroup
  one := ⟨fun p ↦ if p.1 = p.2 then 1 else 0⟩
  mul f g := ⟨fun p ↦ ∑ k : Ω, f (p.1, k) * g (k, p.2)⟩
  mul_assoc f g h := by
    ext ⟨i, j⟩
    change (∑ k : Ω, (∑ l : Ω, f (i, l) * g (l, k)) * h (k, j)) =
      ∑ l : Ω, f (i, l) * (∑ k : Ω, g (l, k) * h (k, j))
    simp only [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
  one_mul f := by
    ext ⟨i, j⟩; change (∑ k : Ω, (if i = k then (1 : ℂ) else 0) * f (k, j)) = f (i, j); simp
  mul_one f := by
    ext ⟨i, j⟩; change (∑ k : Ω, f (i, k) * (if k = j then (1 : ℂ) else 0)) = f (i, j); simp
  left_distrib f g h := by
    ext ⟨i, j⟩
    change (∑ k : Ω, f (i, k) * (g (k, j) + h (k, j))) =
      (∑ k : Ω, f (i, k) * g (k, j)) + ∑ k : Ω, f (i, k) * h (k, j)
    simp only [mul_add, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext ⟨i, j⟩
    change (∑ k : Ω, (f (i, k) + g (i, k)) * h (k, j)) =
      (∑ k : Ω, f (i, k) * h (k, j)) + ∑ k : Ω, g (i, k) * h (k, j)
    simp only [add_mul, Finset.sum_add_distrib]
  zero_mul f := by ext ⟨i, j⟩; change (∑ k : Ω, (0 : ℂ) * f (k, j)) = 0; simp
  mul_zero f := by ext ⟨i, j⟩; change (∑ k : Ω, f (i, k) * (0 : ℂ)) = 0; simp
  natCast n := ⟨fun p ↦ if p.1 = p.2 then (n : ℂ) else 0⟩
  natCast_zero := by ext p; simp; rfl
  natCast_succ n := by
    ext ⟨i, j⟩
    change (if i = j then ((n + 1 : ℕ) : ℂ) else 0) =
      (if i = j then (n : ℂ) else 0) + (if i = j then (1 : ℂ) else 0)
    split_ifs <;> simp
  intCast z := ⟨fun p ↦ if p.1 = p.2 then (z : ℂ) else 0⟩
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    ext ⟨i, j⟩
    change (if i = j then (Int.negSucc n : ℂ) else 0) =
      -(if i = j then ((n + 1 : ℕ) : ℂ) else 0)
    split_ifs <;> simp

instance : Star (PairGroupoidAlgebra Ω) :=
  ⟨fun f ↦ ⟨fun p ↦ star (f (p.2, p.1))⟩⟩

@[simp, grind =] theorem one_apply [Fintype Ω] [DecidableEq Ω] (p : Ω × Ω) :
    (1 : PairGroupoidAlgebra Ω) p = if p.1 = p.2 then 1 else 0 := by rfl

@[simp, grind =] theorem mul_apply [Fintype Ω] [DecidableEq Ω]
    (f g : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (f * g) p = ∑ k : Ω, f (p.1, k) * g (k, p.2) := by rfl

@[simp, grind =] theorem star_apply (f : PairGroupoidAlgebra Ω) (p : Ω × Ω) :
    (star f) p = star (f (p.2, p.1)) := by rfl

@[simp, grind =]
theorem star_single [DecidableEq Ω] (p : Ω × Ω) (c : ℂ) :
    star (single p c) = single (p.2, p.1) (star c) := by
  rcases p with ⟨p₁, p₂⟩; ext ⟨a, b⟩
  by_cases h1 : a = p₂ <;> by_cases h2 : b = p₁ <;> simp [h1, h2]

instance instAlgebraComplex [Fintype Ω] [DecidableEq Ω] :
    Algebra ℂ (PairGroupoidAlgebra Ω) :=
  Algebra.ofModule
    (fun c f g ↦ by ext ⟨i, j⟩; simp only [smul_apply, mul_apply, Finset.mul_sum, mul_assoc])
    (fun c f g ↦ by
      ext ⟨i, j⟩; simp only [mul_apply, smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; ring)

@[simp, grind =]
theorem algebraMap_apply [Fintype Ω] [DecidableEq Ω] (c : ℂ) (p : Ω × Ω) :
    algebraMap ℂ (PairGroupoidAlgebra Ω) c p = if p.1 = p.2 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  simp only [smul_apply, one_apply, mul_ite, mul_one, mul_zero]

instance instInvolutiveStar : InvolutiveStar (PairGroupoidAlgebra Ω) where
  star_involutive f := by ext p; simp

instance instStarAddMonoid : StarAddMonoid (PairGroupoidAlgebra Ω) where
  star_add f g := by ext p; simp

instance instStarRing [Fintype Ω] [DecidableEq Ω] : StarRing (PairGroupoidAlgebra Ω) where
  star_add f g := by ext p; simp
  star_mul f g := by
    ext ⟨i, j⟩
    simp only [star_apply, mul_apply, ← starRingEnd_apply, map_sum, map_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

instance instStarModuleComplex : StarModule ℂ (PairGroupoidAlgebra Ω) where
  star_smul c f := by ext ⟨i, j⟩; simp only [star_apply, smul_apply, ← starRingEnd_apply, map_mul]

/-- Convolution product of two basis elements `single (m, l) a * single (k, j) b`. -/
theorem single_mul_single [Fintype Ω] [DecidableEq Ω] (m l k j : Ω) (a b : ℂ) :
    single (m, l) a * single (k, j) b = if l = k then single (m, j) (a * b) else 0 := by
  ext ⟨u, v⟩; rw [mul_apply]; split_ifs with hlk
  · subst hlk; simp only [single_apply, Prod.mk.injEq]
    by_cases hum : u = m <;> by_cases hvj : v = j <;> simp [hum, hvj]
  · simp only [zero_apply, single_apply, Prod.mk.injEq]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxl : x = l <;> by_cases hxk : x = k <;> simp_all

end RingStarAlgebra

end PairGroupoidAlgebra

/-- Explicit `*`-algebra isomorphism `PairGroupoidAlgebra Ω ≃⋆ₐ[ℂ] Matrix Ω Ω ℂ` identifying
the pair groupoid convolution algebra with complex `Ω × Ω` matrices. -/
def pairGroupoidStarAlgEquiv (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    PairGroupoidAlgebra Ω ≃⋆ₐ[ℂ] Matrix Ω Ω ℂ where
  toFun f := Matrix.of (fun j k ↦ f (j, k))
  invFun M := ⟨fun p ↦ M p.1 p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := by ext j k; simp [Matrix.mul_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' f := by ext j k; simp

theorem pairGroupoidStarAlgEquiv_def (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    pairGroupoidStarAlgEquiv Ω =
      { toFun := fun f ↦ Matrix.of (fun j k ↦ f (j, k))
        invFun := fun M ↦ ⟨fun p ↦ M p.1 p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun f g ↦ by ext j k; simp [Matrix.mul_apply]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        map_star' := fun f ↦ by ext j k; simp } := by rfl

@[simp, grind =] theorem pairGroupoidStarAlgEquiv_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : PairGroupoidAlgebra Ω) (j k : Ω) :
    pairGroupoidStarAlgEquiv Ω f j k = f (j, k) := by rfl

@[simp, grind =] theorem pairGroupoidStarAlgEquiv_symm_apply {Ω : Type*} [Fintype Ω]
    [DecidableEq Ω] (M : Matrix Ω Ω ℂ) (p : Ω × Ω) :
    (pairGroupoidStarAlgEquiv Ω).symm M p = M p.1 p.2 := by rfl

/-- Hilbert space `ℒ²(𝒢(Ω)) = EuclideanSpace ℂ (Ω × Ω)` of square-integrable functions on the
pair groupoid with respect to the counting measure. -/
abbrev L2PairGroupoid (Ω : Type*) := EuclideanSpace ℂ (Ω × Ω)

/-- Matrix realization `Ψ` of `ψ : L2PairGroupoid Ω` given by `(toMatrix ψ) j k = ψ (j, k)`. -/
def toMatrix {Ω : Type*} (ψ : L2PairGroupoid Ω) : Matrix Ω Ω ℂ :=
  Matrix.of (fun j k ↦ ψ (j, k))

theorem toMatrix_def {Ω : Type*} (ψ : L2PairGroupoid Ω) :
    toMatrix ψ = Matrix.of (fun j k ↦ ψ (j, k)) := by rfl

@[simp, grind =] theorem toMatrix_apply {Ω : Type*}
    (ψ : L2PairGroupoid Ω) (j k : Ω) : toMatrix ψ j k = ψ (j, k) := by rfl

/-- Embeds a function `φ : Ω × Ω → ℂ` into the Hilbert space `L2PairGroupoid Ω`. -/
def ofFunL2 {Ω : Type*} (φ : Ω × Ω → ℂ) : L2PairGroupoid Ω :=
  WithLp.toLp 2 φ

theorem ofFunL2_def {Ω : Type*} (φ : Ω × Ω → ℂ) :
    ofFunL2 φ = WithLp.toLp 2 φ := by rfl

@[simp, grind =] theorem ofFunL2_apply {Ω : Type*}
    (φ : Ω × Ω → ℂ) (p : Ω × Ω) : ofFunL2 φ p = φ p := by rfl

@[grind =] theorem toMatrix_ofFunL2 {Ω : Type*}
    (φ : Ω × Ω → ℂ) (j k : Ω) : toMatrix (ofFunL2 φ) j k = φ (j, k) := by rfl

/-- Frobenius / Hilbert–Schmidt inner product identity on `L2PairGroupoid Ω`:
`⟪ψ₁, ψ₂⟫_ℂ = ((toMatrix ψ₁)ᴴ * toMatrix ψ₂).trace`. -/
theorem inner_eq_trace_conjTranspose_mul {Ω : Type*} [Fintype Ω]
    (ψ₁ ψ₂ : L2PairGroupoid Ω) :
    inner ℂ ψ₁ ψ₂ = ((toMatrix ψ₁)ᴴ * toMatrix ψ₂).trace := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    toMatrix_apply, RCLike.inner_apply, starRingEnd_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Left regular representation `π : PairGroupoidAlgebra Ω →⋆ₐ[ℂ] (L2PairGroupoid Ω →L[ℂ]
L2PairGroupoid Ω)` acting by convolution `(leftRegularRep Ω f ψ) (m, j) =
∑ k, f (m, k) * ψ (k, j)`. -/
noncomputable def leftRegularRep (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    PairGroupoidAlgebra Ω →⋆ₐ[ℂ] (L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω) where
  toFun f := LinearMap.toContinuousLinearMap
    { toFun := fun ψ ↦ WithLp.toLp 2 fun p : Ω × Ω ↦ ∑ k : Ω, f (p.1, k) * ψ (k, p.2)
      map_add' := fun ψ₁ ψ₂ ↦ by ext ⟨m, j⟩; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c ψ ↦ by ext ⟨m, j⟩; simp [Finset.mul_sum, mul_left_comm] }
  map_one' := by
    ext ψ ⟨m, j⟩
    change (∑ k : Ω, (1 : PairGroupoidAlgebra Ω) (m, k) * ψ (k, j)) = ψ (m, j); simp
  map_mul' f g := by
    ext ψ ⟨m, j⟩
    change (∑ k : Ω, (f * g) (m, k) * ψ (k, j)) =
      ∑ k : Ω, f (m, k) * (∑ l : Ω, g (k, l) * ψ (l, j))
    simp only [PairGroupoidAlgebra.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
  map_zero' := by
    ext ψ ⟨m, j⟩; change (∑ k : Ω, (0 : PairGroupoidAlgebra Ω) (m, k) * ψ (k, j)) = 0; simp
  map_add' f g := by
    ext ψ ⟨m, j⟩
    change (∑ k : Ω, (f + g) (m, k) * ψ (k, j)) =
      (∑ k : Ω, f (m, k) * ψ (k, j)) + ∑ k : Ω, g (m, k) * ψ (k, j)
    simp [add_mul, Finset.sum_add_distrib]
  commutes' c := by
    ext ψ ⟨m, j⟩
    change (∑ k : Ω, algebraMap ℂ (PairGroupoidAlgebra Ω) c (m, k) * ψ (k, j)) = c * ψ (m, j)
    simp
  map_star' f := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro ψ₁ ψ₂
    simp only [PiLp.inner_apply, Fintype.sum_prod_type, RCLike.inner_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      PairGroupoidAlgebra.star_apply, map_sum, map_mul, starRingEnd_apply, star_star]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    conv_lhs =>
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ by ring

@[simp, grind =] theorem leftRegularRep_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : PairGroupoidAlgebra Ω) (ψ : L2PairGroupoid Ω) (p : Ω × Ω) :
    leftRegularRep Ω f ψ p = ∑ k : Ω, f (p.1, k) * ψ (k, p.2) := by rfl

/-- The left regular representation `leftRegularRep Ω` is faithful (injective). -/
theorem leftRegularRep_injective (Ω : Type*) [Fintype Ω] [DecidableEq Ω] :
    Function.Injective (leftRegularRep Ω) := by
  intro f g hfg; ext ⟨m, k⟩
  let ψ₀ : L2PairGroupoid Ω := WithLp.toLp 2 fun p : Ω × Ω ↦ if p = (k, k) then (1 : ℂ) else 0
  have hval := congrArg (fun T : L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω ↦ T ψ₀ (m, k)) hfg
  simpa [ψ₀] using hval

/-- Matrix multiplication form of `leftRegularRep Ω f ψ`. -/
theorem leftRegularRep_eq_matrix_mul {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : PairGroupoidAlgebra Ω) (ψ : L2PairGroupoid Ω) (m j : Ω) :
    leftRegularRep Ω f ψ (m, j) =
      (pairGroupoidStarAlgEquiv Ω f * toMatrix ψ) m j := by
  simp [Matrix.mul_apply]

end PairGroupoidAlgebraSection

/-! ### 3. Tracial State, Positive Semidefinite Groupoid Functions, and Normal States -/

section StatesAndPositivity

/-- Normalized tracial state `τ(f) = (card Ω)⁻¹ ∑ k, f (k, k)` on `PairGroupoidAlgebra Ω`. -/
noncomputable def tracialState (Ω : Type*) [Fintype Ω] : PairGroupoidAlgebra Ω →ₗ[ℂ] ℂ where
  toFun f := ((Fintype.card Ω : ℂ)⁻¹) * ∑ k : Ω, f (k, k)
  map_add' f g := by simp [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by simp [Finset.mul_sum, mul_left_comm]

theorem tracialState_def (Ω : Type*) [Fintype Ω] :
    tracialState Ω =
      { toFun := fun f ↦ ((Fintype.card Ω : ℂ)⁻¹) * ∑ k : Ω, f (k, k)
        map_add' := fun f g ↦ by simp [Finset.sum_add_distrib, mul_add]
        map_smul' := fun c f ↦ by simp [Finset.mul_sum, mul_left_comm] } := by rfl

@[simp, grind =] theorem tracialState_apply {Ω : Type*} [Fintype Ω]
    (f : PairGroupoidAlgebra Ω) :
    tracialState Ω f = ((Fintype.card Ω : ℂ)⁻¹) * ∑ k : Ω, f (k, k) := by rfl

/-- `tracialState Ω` is tracial: `τ(f * g) = τ(g * f)`. -/
theorem tracialState_mul_comm {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f g : PairGroupoidAlgebra Ω) :
    tracialState Ω (f * g) = tracialState Ω (g * f) := by
  simp only [tracialState_apply, PairGroupoidAlgebra.mul_apply]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- `tracialState Ω` is positive on elements `star f * f` in `ComplexOrder`. -/
theorem tracialState_star_mul_self_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : PairGroupoidAlgebra Ω) :
    0 ≤ tracialState Ω (star f * f) := by
  rw [tracialState_apply]
  have hcast : ((Fintype.card Ω : ℂ)⁻¹) = (((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast]
  refine mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  rw [PairGroupoidAlgebra.mul_apply]
  exact Finset.sum_nonneg fun l _ ↦ star_mul_self_nonneg (f (l, k))

/-- Real-part nonnegativity of `tracialState Ω (star f * f)`. -/
theorem tracialState_star_mul_self_re_nonneg {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : PairGroupoidAlgebra Ω) :
    0 ≤ (tracialState Ω (star f * f)).re :=
  (Complex.nonneg_iff.mp (tracialState_star_mul_self_nonneg f)).1

/-- Normalization `τ(1) = 1` when `Ω` is nonempty. -/
theorem tracialState_one {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] :
    tracialState Ω 1 = 1 := by
  rw [tracialState_apply]
  simp only [PairGroupoidAlgebra.one_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- `tracialState Ω f` equals the normalized matrix trace `(card Ω)⁻¹ * Tr(M_f)`. -/
theorem tracialState_eq_trace {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (f : PairGroupoidAlgebra Ω) :
    tracialState Ω f = ((Fintype.card Ω : ℂ)⁻¹) * (pairGroupoidStarAlgEquiv Ω f).trace := by
  simp [Matrix.trace]

/-- A function `φ : Ω × Ω → ℂ` on the pair groupoid is positive semidefinite if for every finite
family of composable-target arrows `α : Fin N → Quiver.Total (Codiscrete Ω)` (sharing a common
target `(α r).right = (α q).right`) and complex weights `ξ : Fin N → ℂ`,
`0 ≤ ∑ r, ∑ q, star (ξ r) * ξ q * φ ((α q ≫ (α r)⁻¹).right, (α q ≫ (α r)⁻¹).left)`. -/
def IsPosSemidefGroupoidFunc {Ω : Type*} (φ : Ω × Ω → ℂ) : Prop :=
  ∀ (N : ℕ) (ξ : Fin N → ℂ) (α : Fin N → Quiver.Total (Codiscrete Ω))
    (h : ∀ r q : Fin N, (α r).right = (α q).right),
    0 ≤ ∑ r : Fin N, ∑ q : Fin N,
      star (ξ r) * ξ q *
        φ (((α q).comp ⟨(α r).right, (α r).left, inv (α r).hom⟩ (h q r)).right.as,
           ((α q).comp ⟨(α r).right, (α r).left, inv (α r).hom⟩ (h q r)).left.as)

theorem isPosSemidefGroupoidFunc_def {Ω : Type*} (φ : Ω × Ω → ℂ) :
    IsPosSemidefGroupoidFunc φ ↔
      ∀ (N : ℕ) (ξ : Fin N → ℂ) (α : Fin N → Quiver.Total (Codiscrete Ω))
        (h : ∀ r q : Fin N, (α r).right = (α q).right),
        0 ≤ ∑ r : Fin N, ∑ q : Fin N,
          star (ξ r) * ξ q *
            φ (((α q).comp ⟨(α r).right, (α r).left, inv (α r).hom⟩ (h q r)).right.as,
               ((α q).comp ⟨(α r).right, (α r).left, inv (α r).hom⟩ (h q r)).left.as) :=
  Iff.rfl

/-- Direct source-tuple characterization of `IsPosSemidefGroupoidFunc φ`: for all `N : ℕ`,
`ξ : Fin N → ℂ`, and `s : Fin N → Ω`, `0 ≤ ∑ r, ∑ q, star (ξ r) * ξ q * φ (s r, s q)`. -/
@[simp, grind =]
theorem isPosSemidefGroupoidFunc_iff {Ω : Type*} (φ : Ω × Ω → ℂ) :
    IsPosSemidefGroupoidFunc φ ↔
      ∀ (N : ℕ) (ξ : Fin N → ℂ) (s : Fin N → Ω),
        0 ≤ ∑ r : Fin N, ∑ q : Fin N, star (ξ r) * ξ q * φ (s r, s q) := by
  refine ⟨fun h N ξ s ↦ ?_, fun h N ξ α _ ↦ ?_⟩
  · cases N with
    | zero => simp
    | succ m =>
      let t₀ : Ω := s 0
      let α : Fin (m + 1) → Quiver.Total (Codiscrete Ω) := fun r ↦
        ⟨Codiscrete.mk (s r), Codiscrete.mk t₀, default⟩
      simpa only [Quiver.Total.comp_right, Quiver.Total.comp_left] using
        h (m + 1) ξ α (fun _ _ ↦ rfl)
  · simpa only [Quiver.Total.comp_right, Quiver.Total.comp_left] using
      h N ξ fun r ↦ (α r).left.as

private lemma isHermitian_of_quadForm_nonneg {Ω : Type*} [Fintype Ω] (M : Matrix Ω Ω ℂ)
    (hM : ∀ x : Ω → ℂ, 0 ≤ ∑ j : Ω, ∑ k : Ω, star (x j) * x k * M j k) :
    M.IsHermitian := by
  classical
  let e : Ω → ℂ → (Ω → ℂ) := fun u c ↦ Pi.single u c
  have he_diag : ∀ (u : Ω) (c : ℂ),
      (∑ a : Ω, ∑ b : Ω, star (e u c a) * e u c b * M a b) = (star c * c) * M u u := fun u c ↦ by
    rw [Finset.sum_eq_single u (fun a _ ha ↦ by simp [e, Pi.single_eq_of_ne ha])
          (fun h ↦ absurd (Finset.mem_univ u) h),
        Finset.sum_eq_single u (fun b _ hb ↦ by simp [e, Pi.single_eq_of_ne hb])
          (fun h ↦ absurd (Finset.mem_univ u) h)]
    simp [e, mul_assoc]
  have hdiag : ∀ u : Ω, (M u u).im = 0 := fun u ↦ by
    have hu := hM (e u 1); rw [he_diag u 1] at hu
    simp only [star_one, one_mul] at hu
    exact (Complex.nonneg_iff.mp hu).2.symm
  ext j k; rw [Matrix.conjTranspose_apply]
  by_cases hjk : j = k
  · subst hjk; exact Complex.ext rfl (by simp [hdiag j])
  · have hcross : ∀ c : ℂ,
        (∑ a : Ω, ∑ b : Ω, star (e j 1 a) * e k c b * M a b) = c * M j k := fun c ↦ by
      rw [Finset.sum_eq_single j (fun a _ ha ↦ by simp [e, Pi.single_eq_of_ne ha])
            (fun h ↦ absurd (Finset.mem_univ j) h),
          Finset.sum_eq_single k (fun b _ hb ↦ by simp [e, Pi.single_eq_of_ne hb])
            (fun h ↦ absurd (Finset.mem_univ k) h)]
      simp [e, mul_comm]
    have hcross' : ∀ c : ℂ,
        (∑ a : Ω, ∑ b : Ω, star (e k c a) * e j 1 b * M a b) = star c * M k j := fun c ↦ by
      rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp [e, Pi.single_eq_of_ne ha])
            (fun h ↦ absurd (Finset.mem_univ k) h),
          Finset.sum_eq_single j (fun b _ hb ↦ by simp [e, Pi.single_eq_of_ne hb])
            (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [e]
    have hsum_re_im : ∀ c : ℂ,
        (∑ a : Ω, ∑ b : Ω, star ((e j 1 + e k c) a) * (e j 1 + e k c) b * M a b) =
          M j j + c * M j k + star c * M k j + (star c * c) * M k k := fun c ↦ by
      simp only [Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
      have h1 := he_diag j 1; simp only [star_one, one_mul] at h1
      rw [h1, hcross c, hcross' c, he_diag k c]; ring
    have him1 : (star (M k j)).im = (M j k).im := by
      have hq := hM (e j 1 + e k 1); rw [hsum_re_im 1] at hq
      have him := (Complex.nonneg_iff.mp hq).2.symm
      simp [hdiag j, hdiag k] at him ⊢; linarith
    have hre1 : (star (M k j)).re = (M j k).re := by
      have hq := hM (e j 1 + e k Complex.I); rw [hsum_re_im Complex.I] at hq
      have him := (Complex.nonneg_iff.mp hq).2.symm
      simp [hdiag j, hdiag k] at him ⊢; linarith
    exact Complex.ext hre1 him1

/-- A function `φ : Ω × Ω → ℂ` is positive semidefinite on the pair groupoid if and only if
the matrix `Matrix.of (fun j k ↦ φ (j, k))` is positive semidefinite (`Matrix.PosSemidef`). -/
theorem isPosSemidefGroupoidFunc_iff_posSemidef {Ω : Type*} [Finite Ω] (φ : Ω × Ω → ℂ) :
    IsPosSemidefGroupoidFunc φ ↔ (Matrix.of (fun j k ↦ φ (j, k))).PosSemidef := by
  classical
  have := Fintype.ofFinite Ω
  let M : Matrix Ω Ω ℂ := Matrix.of (fun j k ↦ φ (j, k))
  rw [isPosSemidefGroupoidFunc_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hquad_eq : ∀ x : Ω → ℂ,
      star x ⬝ᵥ (M *ᵥ x) = ∑ j : Ω, ∑ k : Ω, star (x j) * x k * φ (j, k) := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨fun h ↦ ?_, fun ⟨_, hquad⟩ N ξ s ↦ ?_⟩
  · have hpos : ∀ x : Ω → ℂ, 0 ≤ ∑ j : Ω, ∑ k : Ω, star (x j) * x k * φ (j, k) := fun x ↦ by
      let e := Fintype.equivFin Ω
      have h0 := h (Fintype.card Ω) (fun r ↦ x (e.symm r)) (fun r ↦ e.symm r)
      have hsum : (∑ r : Fin (Fintype.card Ω), ∑ q : Fin (Fintype.card Ω),
          star (x (e.symm r)) * x (e.symm q) * φ (e.symm r, e.symm q)) =
          ∑ j : Ω, ∑ k : Ω, star (x j) * x k * φ (j, k) := by
        rw [Equiv.sum_comp e.symm fun j ↦
          ∑ q : Fin (Fintype.card Ω), star (x j) * x (e.symm q) * φ (j, e.symm q)]
        exact Finset.sum_congr rfl fun j _ ↦
          Equiv.sum_comp e.symm fun k ↦ star (x j) * x k * φ (j, k)
      exact hsum ▸ h0
    exact ⟨isHermitian_of_quadForm_nonneg M hpos, fun x ↦ (hquad_eq x).symm ▸ hpos x⟩
  · let x : Ω → ℂ := fun j ↦ ∑ r : Fin N, if s r = j then ξ r else 0
    have hx := hquad x; rw [hquad_eq x] at hx
    have hsum : (∑ j : Ω, ∑ k : Ω, star (x j) * x k * φ (j, k)) =
        ∑ r : Fin N, ∑ q : Fin N, star (ξ r) * ξ q * φ (s r, s q) := by
      simp only [x, ← starRingEnd_apply, map_sum, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        refine Finset.sum_congr rfl fun (j : Ω) _ ↦
          Finset.sum_congr rfl fun (k : Ω) _ ↦ Finset.sum_comm
      conv_lhs =>
        refine Finset.sum_congr rfl fun (j : Ω) _ ↦ Finset.sum_comm
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_lhs =>
        refine Finset.sum_congr rfl fun (j : Ω) _ ↦ Finset.sum_comm
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have h2 : (∑ j : Ω, ∑ k : Ω,
          starRingEnd ℂ (if s r = j then ξ r else 0) * (if s q = k then ξ q else 0) * φ (j, k)) =
          ∑ j : Ω, (if s r = j then starRingEnd ℂ (ξ r) else 0) *
            (∑ k : Ω, (if s q = k then ξ q else 0) * φ (j, k)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [mul_assoc]
      rw [h2]; simp [mul_assoc]
    exact hsum ▸ hx

/-- Positive semidefiniteness of `φ : Ω × Ω → ℂ` decomposed into Hermiticity of the associated
matrix and nonnegativity of real parts of all quadratic forms. -/
theorem isPosSemidefGroupoidFunc_iff_isHermitian_and_re_nonneg {Ω : Type*} [Finite Ω]
    (φ : Ω × Ω → ℂ) :
    IsPosSemidefGroupoidFunc φ ↔
      (Matrix.of (fun j k ↦ φ (j, k))).IsHermitian ∧
      ∀ (N : ℕ) (ξ : Fin N → ℂ) (s : Fin N → Ω),
        0 ≤ (∑ r : Fin N, ∑ q : Fin N, star (ξ r) * ξ q * φ (s r, s q)).re := by
  have := Fintype.ofFinite Ω
  refine ⟨fun h ↦ ⟨(isPosSemidefGroupoidFunc_iff_posSemidef φ).mp h |>.isHermitian,
    fun N ξ s ↦ (Complex.nonneg_iff.mp ((isPosSemidefGroupoidFunc_iff φ).mp h N ξ s)).1⟩,
    fun ⟨hherm, hre⟩ ↦ (isPosSemidefGroupoidFunc_iff φ).mpr fun N ξ s ↦ ?_⟩
  refine Complex.nonneg_iff.mpr ⟨hre N ξ s, ?_⟩
  set S := ∑ r : Fin N, ∑ q : Fin N, star (ξ r) * ξ q * φ (s r, s q)
  have hconj : star S = S := by
    dsimp only [S]
    rw [← starRingEnd_apply, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul, map_mul, starRingEnd_apply, star_star]
    have hjk : starRingEnd ℂ (φ (s r, s q)) = φ (s q, s r) := by
      simpa [Matrix.conjTranspose_apply] using
        congrArg (fun M : Matrix Ω Ω ℂ ↦ M (s q) (s r)) hherm.eq
    rw [hjk]
    change ξ r * star (ξ q) * φ (s q, s r) = star (ξ q) * ξ r * φ (s q, s r)
    ring
  have him : -S.im = S.im := by simpa using congrArg Complex.im hconj
  linarith

/-- Linear functional `ω_φ(f) = τ(φ* * f)` associated to a kernel function `φ : Ω × Ω → ℂ`. -/
noncomputable def normalFunctional {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (φ : Ω × Ω → ℂ) :
    PairGroupoidAlgebra Ω →ₗ[ℂ] ℂ where
  toFun f := tracialState Ω (star (PairGroupoidAlgebra.ofFun φ) * f)
  map_add' f g := by rw [mul_add, map_add]
  map_smul' c f := by rw [mul_smul_comm, map_smul]; rfl

theorem normalFunctional_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (φ : Ω × Ω → ℂ) :
    normalFunctional φ =
      { toFun := fun f ↦ tracialState Ω (star (PairGroupoidAlgebra.ofFun φ) * f)
        map_add' := fun f g ↦ by rw [mul_add, map_add]
        map_smul' := fun c f ↦ by rw [mul_smul_comm, map_smul]; rfl } := by rfl

@[simp, grind =] theorem normalFunctional_apply {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (φ : Ω × Ω → ℂ) (f : PairGroupoidAlgebra Ω) :
    normalFunctional φ f = tracialState Ω (star (PairGroupoidAlgebra.ofFun φ) * f) := by rfl

/-- Coordinate sum formula for `normalFunctional φ f`. -/
theorem normalFunctional_eq_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (φ : Ω × Ω → ℂ) (f : PairGroupoidAlgebra Ω) :
    normalFunctional φ f =
      ((Fintype.card Ω : ℂ)⁻¹) * ∑ j : Ω, ∑ k : Ω, star (φ (j, k)) * f (j, k) := by
  simp only [normalFunctional_apply, tracialState_apply, PairGroupoidAlgebra.mul_apply,
    PairGroupoidAlgebra.star_apply, PairGroupoidAlgebra.ofFun_apply]
  congr 1; exact Finset.sum_comm

/-- Hilbert-space inner product identity for `normalFunctional φ f`:
`normalFunctional φ f = (card Ω)⁻¹ * ⟪ofFunL2 φ, ofFunL2 f⟫_ℂ`. -/
theorem normalFunctional_eq_inner {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (φ : Ω × Ω → ℂ) (f : PairGroupoidAlgebra Ω) :
    normalFunctional φ f = ((Fintype.card Ω : ℂ)⁻¹) * inner ℂ (ofFunL2 φ) (ofFunL2 f) := by
  rw [normalFunctional_eq_sum, PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [RCLike.inner_apply, starRingEnd_apply, ofFunL2_apply]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- When `φ` is positive semidefinite on the pair groupoid, the matrix
`Matrix.of (fun j k ↦ φ (j, k))` is Hermitian. -/
theorem IsPosSemidefGroupoidFunc.isHermitian {Ω : Type*} [Finite Ω] {φ : Ω × Ω → ℂ}
    (hφ : IsPosSemidefGroupoidFunc φ) :
    (Matrix.of (fun j k ↦ φ (j, k))).IsHermitian :=
  (isPosSemidefGroupoidFunc_iff_posSemidef φ).mp hφ |>.isHermitian

/-- When `φ` is positive semidefinite on the pair groupoid, `star (ofFun φ) = ofFun φ`. -/
theorem IsPosSemidefGroupoidFunc.star_ofFun_eq {Ω : Type*} [Finite Ω] {φ : Ω × Ω → ℂ}
    (hφ : IsPosSemidefGroupoidFunc φ) :
    star (PairGroupoidAlgebra.ofFun φ) = PairGroupoidAlgebra.ofFun φ := by
  ext ⟨j, k⟩
  simpa [Matrix.conjTranspose_apply] using
    congrArg (fun M : Matrix Ω Ω ℂ ↦ M j k) hφ.isHermitian.eq

/-- When `φ` is positive semidefinite, `normalFunctional φ f = tracialState Ω (ofFun φ * f)`. -/
theorem IsPosSemidefGroupoidFunc.normalFunctional_eq_tracialState_mul {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] {φ : Ω × Ω → ℂ} (hφ : IsPosSemidefGroupoidFunc φ)
    (f : PairGroupoidAlgebra Ω) :
    normalFunctional φ f = tracialState Ω (PairGroupoidAlgebra.ofFun φ * f) := by
  rw [normalFunctional_apply, hφ.star_ofFun_eq]

/-- When `Ω` is nonempty, `normalFunctional φ` is positive (`∀ f, 0 ≤ normalFunctional φ
(star f * f)`) if and only if `IsPosSemidefGroupoidFunc φ`. -/
theorem normalFunctional_pos_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (φ : Ω × Ω → ℂ) :
    (∀ f : PairGroupoidAlgebra Ω, 0 ≤ normalFunctional φ (star f * f)) ↔
      IsPosSemidefGroupoidFunc φ := by
  let M : Matrix Ω Ω ℂ := Matrix.of (fun j k ↦ φ (j, k))
  let Nmat : Matrix Ω Ω ℂ := Matrix.of (fun j k ↦ star (φ (j, k)))
  have hN_eq : Nmat = (Mᴴ)ᵀ := by ext j k; simp [Nmat, M, Matrix.conjTranspose_apply]
  have hN_psd_iff : Nmat.PosSemidef ↔ IsPosSemidefGroupoidFunc φ := by
    rw [hN_eq, Matrix.posSemidef_transpose_iff, Matrix.posSemidef_conjTranspose_iff,
      isPosSemidefGroupoidFunc_iff_posSemidef]
  have hquad_eq : ∀ x : Ω → ℂ,
      star x ⬝ᵥ (Nmat *ᵥ x) = ∑ j : Ω, ∑ k : Ω, star (x j) * x k * star (φ (j, k)) := fun x ↦ by
    simp only [dotProduct, Matrix.mulVec, Nmat, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hnf_expand : ∀ f : PairGroupoidAlgebra Ω,
      normalFunctional φ (star f * f) =
        ((Fintype.card Ω : ℂ)⁻¹) *
          ∑ l : Ω, ∑ j : Ω, ∑ k : Ω, star (f (l, j)) * f (l, k) * star (φ (j, k)) := fun f ↦ by
    rw [normalFunctional_eq_sum]; congr 1
    simp only [PairGroupoidAlgebra.mul_apply, PairGroupoidAlgebra.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hcast : ((Fintype.card Ω : ℂ)⁻¹) = (((Fintype.card Ω : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  refine ⟨fun hpos ↦ hN_psd_iff.mp ?_, fun hpsd f ↦ ?_⟩
  · have hquad_nonneg : ∀ x : Ω → ℂ,
        0 ≤ ∑ j : Ω, ∑ k : Ω, star (x j) * x k * star (φ (j, k)) := fun x ↦ by
      obtain ⟨l₀⟩ := ‹Nonempty Ω›
      let f : PairGroupoidAlgebra Ω :=
        PairGroupoidAlgebra.ofFun fun p ↦ if p.1 = l₀ then x p.2 else 0
      have hf := hpos f; rw [hnf_expand f] at hf
      have hcollapse : (∑ l : Ω, ∑ j : Ω, ∑ k : Ω,
          star (f (l, j)) * f (l, k) * star (φ (j, k))) =
          ∑ j : Ω, ∑ k : Ω, star (x j) * x k * star (φ (j, k)) := by
        rw [Finset.sum_eq_single l₀ (fun l _ hl ↦ by simp [f, hl])
          (fun h ↦ absurd (Finset.mem_univ l₀) h)]
        simp [f]
      rw [hcollapse, hcast] at hf
      have hcard_nonneg : (0 : ℂ) ≤ ((Fintype.card Ω : ℝ) : ℂ) :=
        Complex.zero_le_real.mpr (Nat.cast_nonneg _)
      have hmul := mul_nonneg hcard_nonneg hf
      have hne : ((Fintype.card Ω : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      simpa [← mul_assoc, mul_inv_cancel₀ hne] using hmul
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    exact ⟨isHermitian_of_quadForm_nonneg Nmat hquad_nonneg,
      fun x ↦ (hquad_eq x).symm ▸ hquad_nonneg x⟩
  · have hN_psd := hN_psd_iff.mpr hpsd; rw [hnf_expand f, hcast]
    refine mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (Nat.cast_nonneg _))) ?_
    exact Finset.sum_nonneg fun l _ ↦
      (hquad_eq (fun j ↦ f (l, j))).symm ▸ hN_psd.dotProduct_mulVec_nonneg (fun j ↦ f (l, j))

/-- `normalFunctional φ 1 = 1` if and only if `tracialState Ω (ofFun φ) = 1`. -/
theorem normalFunctional_one_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (φ : Ω × Ω → ℂ) :
    normalFunctional φ 1 = 1 ↔ tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1 := by
  have hstar : normalFunctional φ 1 = star (tracialState Ω (PairGroupoidAlgebra.ofFun φ)) := by
    rw [normalFunctional_apply, mul_one, tracialState_apply, tracialState_apply]
    have hsc : star ((Fintype.card Ω : ℂ)⁻¹) = (Fintype.card Ω : ℂ)⁻¹ := by simp
    rw [← starRingEnd_apply, map_mul, starRingEnd_apply, hsc]
    congr 1; simp [map_sum]
  rw [hstar]
  exact ⟨fun h ↦ by simpa using congrArg star h, fun h ↦ by simp [h]⟩

/-- State representation theorem: every positive normalized linear functional
`ω : PairGroupoidAlgebra Ω →ₗ[ℂ] ℂ` is uniquely represented as `ω = normalFunctional φ` with
`IsPosSemidefGroupoidFunc φ` and `tracialState Ω (ofFun φ) = 1`, explicitly given by
`φ (k, j) = (Fintype.card Ω : ℂ) * star (ω (single (k, j) 1))`. -/
theorem existsUnique_normalFunctional_of_positive_normalized {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] (ω : PairGroupoidAlgebra Ω →ₗ[ℂ] ℂ)
    (hpos : ∀ f : PairGroupoidAlgebra Ω, 0 ≤ ω (star f * f)) (hnorm : ω 1 = 1) :
    ∃! φ : Ω × Ω → ℂ,
      ω = normalFunctional φ ∧
      IsPosSemidefGroupoidFunc φ ∧
      tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1 := by
  have hne : Nonempty Ω := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    have h10 : (1 : PairGroupoidAlgebra Ω) = 0 := by ext ⟨a, _⟩; exact IsEmpty.elim hemp a
    rw [h10, map_zero] at hnorm; exact zero_ne_one hnorm
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let φ : Ω × Ω → ℂ := fun p ↦ (Fintype.card Ω : ℂ) * star (ω (PairGroupoidAlgebra.single p 1))
  have hω_eq : ω = normalFunctional φ := by
    ext f; conv_lhs => rw [PairGroupoidAlgebra.eq_sum_smul_single f]
    rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
    rw [normalFunctional_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [φ, star_mul', star_star]
    have hstar_card : star (Fintype.card Ω : ℂ) = (Fintype.card Ω : ℂ) := by simp
    rw [hstar_card, mul_comm (f (j, k)), mul_assoc, ← mul_assoc ((Fintype.card Ω : ℂ)⁻¹),
      inv_mul_cancel₀ hcard, one_mul, mul_comm]
  have hφ_pos : IsPosSemidefGroupoidFunc φ :=
    (normalFunctional_pos_iff φ).mp (fun f ↦ hω_eq ▸ hpos f)
  have hφ_tr : tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1 :=
    (normalFunctional_one_iff φ).mp (hω_eq ▸ hnorm)
  refine ⟨φ, ⟨hω_eq, hφ_pos, hφ_tr⟩, fun ψ ⟨hω_ψ, _, _⟩ ↦ ?_⟩
  funext ⟨k, j⟩
  have heval := LinearMap.congr_fun (hω_eq.symm.trans hω_ψ) (PairGroupoidAlgebra.single (k, j) 1)
  rw [normalFunctional_eq_sum, normalFunctional_eq_sum] at heval
  have hsum_single : ∀ χ : Ω × Ω → ℂ,
      (∑ a : Ω, ∑ b : Ω, star (χ (a, b)) * PairGroupoidAlgebra.single (k, j) 1 (a, b)) =
        star (χ (k, j)) := fun χ ↦ by
    rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp [PairGroupoidAlgebra.single_apply, ha])
          (fun h ↦ absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [PairGroupoidAlgebra.single_apply, hb])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [hsum_single φ, hsum_single ψ] at heval
  exact (star_injective (mul_left_cancel₀ (inv_ne_zero hcard) heval)).symm

/-- Explicit representing kernel formula for a positive normalized linear functional `ω` on
`PairGroupoidAlgebra Ω`. -/
theorem normalFunctional_repr_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (ω : PairGroupoidAlgebra Ω →ₗ[ℂ] ℂ)
    (hpos : ∀ f : PairGroupoidAlgebra Ω, 0 ≤ ω (star f * f)) (hnorm : ω 1 = 1) :
    ω = normalFunctional (fun p ↦ (Fintype.card Ω : ℂ) * star (ω (PairGroupoidAlgebra.single p 1)))
    := by
  obtain ⟨φ, ⟨hω, _, _⟩, _⟩ := existsUnique_normalFunctional_of_positive_normalized ω hpos hnorm
  conv_lhs => rw [hω]
  congr 1; funext ⟨k, j⟩
  have hcard : (Fintype.card Ω : ℂ) ≠ 0 := by
    by_contra h0
    have hemp : IsEmpty Ω := Fintype.card_eq_zero_iff.mp (Nat.cast_eq_zero.mp h0)
    have h10 : (1 : PairGroupoidAlgebra Ω) = 0 := by ext ⟨a, _⟩; exact IsEmpty.elim hemp a
    rw [h10, map_zero] at hnorm; exact zero_ne_one hnorm
  have heval := LinearMap.congr_fun hω (PairGroupoidAlgebra.single (k, j) 1)
  rw [normalFunctional_eq_sum] at heval
  have hsum : (∑ a : Ω, ∑ b : Ω,
      star (φ (a, b)) * PairGroupoidAlgebra.single (k, j) 1 (a, b)) = star (φ (k, j)) := by
    rw [Finset.sum_eq_single k (fun a _ ha ↦ by simp [PairGroupoidAlgebra.single_apply, ha])
          (fun h ↦ absurd (Finset.mem_univ k) h),
        Finset.sum_eq_single j (fun b _ hb ↦ by simp [PairGroupoidAlgebra.single_apply, hb])
          (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp
  rw [hsum] at heval
  have hstar : star (φ (k, j)) =
      star ((Fintype.card Ω : ℂ) * star (ω (PairGroupoidAlgebra.single (k, j) 1))) := by
    rw [heval]
    simp only [star_mul', star_star]
    have hsc : star (Fintype.card Ω : ℂ) = (Fintype.card Ω : ℂ) := by simp
    rw [hsc, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
  exact star_injective hstar

end StatesAndPositivity

/-! ### 4. Global Bisections and Group Isomorphism with Permutations -/

section Bisections

universe v u

/-- A global bisection of a groupoid `G` is a subset `b` of total arrows `Quiver.Total G` such that
both the source projection `Quiver.Total.left` and target projection `Quiver.Total.right` restrict
to bijections from `b` onto `Set.univ`. -/
@[expose] def GroupoidBisection (G : Type u) [Groupoid.{v} G] : Type (max u v) :=
  { b : Set (Quiver.Total G) //
    Set.BijOn Quiver.Total.left b Set.univ ∧ Set.BijOn Quiver.Total.right b Set.univ }

namespace GroupoidBisection

variable {G : Type u} [Groupoid.{v} G]

instance : SetLike (GroupoidBisection G) (Quiver.Total G) where
  coe b := b.1
  coe_injective _ _ h := Subtype.ext h

@[ext] theorem ext {b₁ b₂ : GroupoidBisection G} (h : ∀ α : Quiver.Total G, α ∈ b₁ ↔ α ∈ b₂) :
    b₁ = b₂ := SetLike.ext h

/-- Source section `b_s : G → Quiver.Total G` of a bisection `b`, mapping `x` to the unique arrow
in `b` with source `x`. -/
noncomputable def sourceSection (b : GroupoidBisection G) (x : G) : Quiver.Total G :=
  (b.2.1.equiv.symm ⟨x, Set.mem_univ x⟩).1

/-- Target section `b_t : G → Quiver.Total G` of a bisection `b`, mapping `y` to the unique arrow
in `b` with target `y`. -/
noncomputable def targetSection (b : GroupoidBisection G) (y : G) : Quiver.Total G :=
  (b.2.2.equiv.symm ⟨y, Set.mem_univ y⟩).1

theorem sourceSection_mem (b : GroupoidBisection G) (x : G) : sourceSection b x ∈ b :=
  (b.2.1.equiv.symm ⟨x, Set.mem_univ x⟩).2

theorem targetSection_mem (b : GroupoidBisection G) (y : G) : targetSection b y ∈ b :=
  (b.2.2.equiv.symm ⟨y, Set.mem_univ y⟩).2

@[simp, grind =] theorem sourceSection_left (b : GroupoidBisection G) (x : G) :
    (sourceSection b x).left = x :=
  congrArg Subtype.val (b.2.1.equiv.apply_symm_apply ⟨x, Set.mem_univ x⟩)

@[simp, grind =] theorem targetSection_right (b : GroupoidBisection G) (y : G) :
    (targetSection b y).right = y :=
  congrArg Subtype.val (b.2.2.equiv.apply_symm_apply ⟨y, Set.mem_univ y⟩)

theorem eq_sourceSection_of_mem {b : GroupoidBisection G} {α : Quiver.Total G} (hα : α ∈ b) :
    α = sourceSection b α.left :=
  b.2.1.injOn hα (sourceSection_mem b α.left) (sourceSection_left b α.left).symm

theorem eq_targetSection_of_mem {b : GroupoidBisection G} {α : Quiver.Total G} (hα : α ∈ b) :
    α = targetSection b α.right :=
  b.2.2.injOn hα (targetSection_mem b α.right) (targetSection_right b α.right).symm

@[simp] theorem targetSection_sourceSection_right (b : GroupoidBisection G) (x : G) :
    targetSection b (sourceSection b x).right = sourceSection b x :=
  (eq_targetSection_of_mem (sourceSection_mem b x)).symm

@[simp] theorem sourceSection_targetSection_left (b : GroupoidBisection G) (y : G) :
    sourceSection b (targetSection b y).left = targetSection b y :=
  (eq_sourceSection_of_mem (targetSection_mem b y)).symm

/-- Induced permutation `σ_b : Equiv.Perm G` associated to a bisection `b`, sending `x` to the
target `(b_s x).right`. -/
noncomputable def toPerm (b : GroupoidBisection G) : Equiv.Perm G where
  toFun x := (sourceSection b x).right
  invFun y := (targetSection b y).left
  left_inv x := by
    dsimp only; rw [targetSection_sourceSection_right]; exact sourceSection_left b x
  right_inv y := by
    dsimp only; rw [sourceSection_targetSection_left]; exact targetSection_right b y

@[simp, grind =] theorem toPerm_apply (b : GroupoidBisection G) (x : G) :
    toPerm b x = (sourceSection b x).right := by rfl

@[simp, grind =] theorem toPerm_symm_apply (b : GroupoidBisection G) (y : G) :
    (toPerm b).symm y = (targetSection b y).left := by rfl

/-- Group instance on `GroupoidBisection G` with multiplication `(b' * b)` given by arrow
composition `(b' * b)_s(x) = b_s(x) ≫_tot b'_s(t(b_s(x)))`. -/
instance instGroup : Group (GroupoidBisection G) where
  one :=
    ⟨Set.range fun x : G ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total G),
      ⟨fun _ _ ↦ Set.mem_univ _,
       fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ h ↦ by subst hx hy; cases h; rfl,
       fun x _ ↦ ⟨⟨x, x, 𝟙 x⟩, ⟨x, rfl⟩, rfl⟩⟩,
      ⟨fun _ _ ↦ Set.mem_univ _,
       fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ h ↦ by subst hx hy; cases h; rfl,
       fun y _ ↦ ⟨⟨y, y, 𝟙 y⟩, ⟨y, rfl⟩, rfl⟩⟩⟩
  mul b' b :=
    ⟨{ γ : Quiver.Total G |
        ∃ α ∈ b, ∃ β ∈ b', ∃ h : α.right = β.left, γ = α.comp β h },
      ⟨fun _ _ ↦ Set.mem_univ _,
       fun _ ⟨α₁, hα₁, β₁, hβ₁, h₁, hγ₁⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h₂, hγ₂⟩ hleft ↦ by
         subst hγ₁ hγ₂; simp only [Quiver.Total.comp_left] at hleft
         have hα : α₁ = α₂ := b.2.1.injOn hα₁ hα₂ hleft; subst hα
         have hβ : β₁ = β₂ := b'.2.1.injOn hβ₁ hβ₂ (h₁.symm.trans h₂); subst hβ; rfl,
       fun x _ ↦ by
         let α := sourceSection b x; let β := sourceSection b' α.right
         have h : α.right = β.left := (sourceSection_left b' α.right).symm
         refine ⟨α.comp β h, ⟨α, sourceSection_mem b x, β, sourceSection_mem b' _, h, rfl⟩, ?_⟩
         rw [Quiver.Total.comp_left]; exact sourceSection_left b x⟩,
      ⟨fun _ _ ↦ Set.mem_univ _,
       fun _ ⟨α₁, hα₁, β₁, hβ₁, h₁, hγ₁⟩ _ ⟨α₂, hα₂, β₂, hβ₂, h₂, hγ₂⟩ hright ↦ by
         subst hγ₁ hγ₂; simp only [Quiver.Total.comp_right] at hright
         have hβ : β₁ = β₂ := b'.2.2.injOn hβ₁ hβ₂ hright; subst hβ
         have hα : α₁ = α₂ := b.2.2.injOn hα₁ hα₂ (h₁.trans h₂.symm); subst hα; rfl,
       fun z _ ↦ by
         let β := targetSection b' z; let α := targetSection b β.left
         have h : α.right = β.left := targetSection_right b β.left
         refine ⟨α.comp β h, ⟨α, targetSection_mem b _, β, targetSection_mem b' z, h, rfl⟩, ?_⟩
         rw [Quiver.Total.comp_right]; exact targetSection_right b' z⟩⟩
  inv b :=
    ⟨(fun α : Quiver.Total G ↦ (⟨α.right, α.left, Groupoid.inv α.hom⟩ : Quiver.Total G)) '' b.1,
      ⟨fun _ _ ↦ Set.mem_univ _,
       fun _ ⟨α₁, hα₁, hγ₁⟩ _ ⟨α₂, hα₂, hγ₂⟩ hleft ↦ by
         subst hγ₁ hγ₂; have hα : α₁ = α₂ := b.2.2.injOn hα₁ hα₂ hleft; subst hα; rfl,
       fun y _ ↦ ⟨⟨(targetSection b y).right, (targetSection b y).left,
         Groupoid.inv (targetSection b y).hom⟩, ⟨targetSection b y, targetSection_mem b y, rfl⟩,
         targetSection_right b y⟩⟩,
      ⟨fun _ _ ↦ Set.mem_univ _,
       fun _ ⟨α₁, hα₁, hγ₁⟩ _ ⟨α₂, hα₂, hγ₂⟩ hright ↦ by
         subst hγ₁ hγ₂; have hα : α₁ = α₂ := b.2.1.injOn hα₁ hα₂ hright; subst hα; rfl,
       fun x _ ↦ ⟨⟨(sourceSection b x).right, (sourceSection b x).left,
         Groupoid.inv (sourceSection b x).hom⟩, ⟨sourceSection b x, sourceSection_mem b x, rfl⟩,
         sourceSection_left b x⟩⟩⟩
  mul_assoc b'' b' b := by
    ext γ; constructor
    · rintro ⟨α, hα, δ, ⟨β, hβ, ε, hε, h₂, hδ⟩, h₁, hγ⟩; subst hδ hγ
      have h₁' : α.right = β.left := h₁.trans (Quiver.Total.comp_left β ε h₂)
      refine ⟨α.comp β h₁', ⟨α, hα, β, hβ, h₁', rfl⟩, ε, hε,
        (Quiver.Total.comp_right α β h₁').trans h₂, ?_⟩
      rcases α with ⟨x, y, f⟩; rcases β with ⟨y', z, g⟩; rcases ε with ⟨z', w, k⟩
      dsimp only at h₁' h₂; subst h₁' h₂; simp [Quiver.Total.comp_def]
    · rintro ⟨δ, ⟨α, hα, β, hβ, h₁, hδ⟩, ε, hε, h₂, hγ⟩; subst hδ hγ
      have h₂' : β.right = ε.left := (Quiver.Total.comp_right α β h₁).symm.trans h₂
      refine ⟨α, hα, β.comp ε h₂', ⟨β, hβ, ε, hε, h₂', rfl⟩,
        h₁.trans (Quiver.Total.comp_left β ε h₂').symm, ?_⟩
      rcases α with ⟨x, y, f⟩; rcases β with ⟨y', z, g⟩; rcases ε with ⟨z', w, k⟩
      dsimp only at h₁ h₂'; subst h₁ h₂'; simp [Quiver.Total.comp_def]
  one_mul b := by
    ext γ; constructor
    · rintro ⟨α, hα, β, ⟨y, hβ⟩, h, hγ⟩
      subst hβ hγ; rcases α with ⟨x, y', f⟩; dsimp only at h; subst h
      simpa [Quiver.Total.comp_def] using hα
    · intro hγ
      exact ⟨γ, hγ, ⟨γ.right, γ.right, 𝟙 γ.right⟩, ⟨γ.right, rfl⟩, rfl,
        by rcases γ with ⟨x, y, f⟩; simp [Quiver.Total.comp_def]⟩
  mul_one b := by
    ext γ; constructor
    · rintro ⟨α, ⟨x, hα⟩, β, hβ, h, hγ⟩
      subst hα hγ; rcases β with ⟨x', y, f⟩; dsimp only at h; subst h
      simpa [Quiver.Total.comp_def] using hβ
    · intro hγ
      exact ⟨⟨γ.left, γ.left, 𝟙 γ.left⟩, ⟨γ.left, rfl⟩, γ, hγ, rfl,
        by rcases γ with ⟨x, y, f⟩; simp [Quiver.Total.comp_def]⟩
  inv_mul_cancel b := by
    ext γ; constructor
    · rintro ⟨α, hα, β, ⟨α', hα', hβ⟩, h, hγ⟩; subst hβ hγ
      have heq : α' = α := b.2.2.injOn hα' hα h.symm
      subst heq; rcases α' with ⟨x, y, f⟩; exact ⟨x, by simp [Quiver.Total.comp_def]⟩
    · rintro ⟨x, hγ⟩; subst hγ
      obtain ⟨x', y, f, hsec⟩ : ∃ (x' y : G) (f : x' ⟶ y), sourceSection b x = ⟨x', y, f⟩ :=
        ⟨(sourceSection b x).left, (sourceSection b x).right, (sourceSection b x).hom, rfl⟩
      have hl : x' = x := by simpa [hsec] using sourceSection_left b x
      rcases hl with rfl
      exact ⟨⟨x', y, f⟩, hsec ▸ sourceSection_mem b x', ⟨y, x', Groupoid.inv f⟩,
        ⟨⟨x', y, f⟩, hsec ▸ sourceSection_mem b x', rfl⟩, rfl, by simp [Quiver.Total.comp_def]⟩

@[simp, grind =]
theorem sourceSection_mul (b' b : GroupoidBisection G) (x : G) :
    sourceSection (b' * b) x =
      (sourceSection b x).comp (sourceSection b' (sourceSection b x).right)
        (sourceSection_left b' (sourceSection b x).right).symm := by
  have h := (eq_sourceSection_of_mem (b := b' * b)
    ⟨sourceSection b x, sourceSection_mem b x, sourceSection b' (sourceSection b x).right,
      sourceSection_mem b' _, (sourceSection_left b' _).symm, rfl⟩).symm
  rwa [Quiver.Total.comp_left, sourceSection_left] at h

@[simp, grind =]
theorem targetSection_mul (b' b : GroupoidBisection G) (z : G) :
    targetSection (b' * b) z =
      (targetSection b (targetSection b' z).left).comp (targetSection b' z)
        (targetSection_right b (targetSection b' z).left) := by
  have h := (eq_targetSection_of_mem (b := b' * b)
    ⟨targetSection b (targetSection b' z).left, targetSection_mem b _, targetSection b' z,
      targetSection_mem b' z, targetSection_right b _, rfl⟩).symm
  rwa [Quiver.Total.comp_right, targetSection_right] at h

@[simp, grind =] theorem sourceSection_one (x : G) :
    sourceSection (1 : GroupoidBisection G) x = ⟨x, x, 𝟙 x⟩ :=
  (eq_sourceSection_of_mem (b := (1 : GroupoidBisection G)) ⟨x, rfl⟩).symm

@[simp, grind =] theorem targetSection_one (y : G) :
    targetSection (1 : GroupoidBisection G) y = ⟨y, y, 𝟙 y⟩ :=
  (eq_targetSection_of_mem (b := (1 : GroupoidBisection G)) ⟨y, rfl⟩).symm

@[simp, grind =]
theorem sourceSection_inv (b : GroupoidBisection G) (y : G) :
    sourceSection b⁻¹ y = ⟨(targetSection b y).right, (targetSection b y).left,
      Groupoid.inv (targetSection b y).hom⟩ := by
  have h :=
    (eq_sourceSection_of_mem (b := b⁻¹) ⟨targetSection b y, targetSection_mem b y, rfl⟩).symm
  simpa [targetSection_right] using h

@[simp, grind =]
theorem targetSection_inv (b : GroupoidBisection G) (x : G) :
    targetSection b⁻¹ x = ⟨(sourceSection b x).right, (sourceSection b x).left,
      Groupoid.inv (sourceSection b x).hom⟩ := by
  have h :=
    (eq_targetSection_of_mem (b := b⁻¹) ⟨sourceSection b x, sourceSection_mem b x, rfl⟩).symm
  simpa [sourceSection_left] using h

/-- Group homomorphism `GroupoidBisection G →* Equiv.Perm G` sending a bisection `b` to its
induced permutation `x ↦ (sourceSection b x).right`. -/
noncomputable def toPermHom : GroupoidBisection G →* Equiv.Perm G where
  toFun := toPerm
  map_one' := by ext x; simp
  map_mul' b' b := by ext x; simp [sourceSection_mul]

@[simp, grind =] theorem toPermHom_apply (b : GroupoidBisection G) : toPermHom b = toPerm b := by
  rfl

end GroupoidBisection

/-- Bisection of the pair groupoid `Codiscrete Ω` associated with a permutation
`σ : Equiv.Perm Ω`. -/
def permToBisection {Ω : Type u} (σ : Equiv.Perm Ω) :
    GroupoidBisection (Codiscrete Ω) :=
  ⟨{ α : Quiver.Total (Codiscrete Ω) | α.right.as = σ α.left.as },
    ⟨fun _ _ ↦ Set.mem_univ _,
     fun α₁ h₁ α₂ h₂ hleft ↦ by
       rcases α₁ with ⟨⟨x₁⟩, ⟨y₁⟩, f₁⟩; rcases α₂ with ⟨⟨x₂⟩, ⟨y₂⟩, f₂⟩
       dsimp only at h₁ h₂ hleft
       have hx : x₁ = x₂ := congrArg Codiscrete.as hleft; subst hx
       have hy : y₁ = y₂ := h₁.trans h₂.symm; subst hy; rfl,
     fun u _ ↦ ⟨⟨u, Codiscrete.mk (σ u.as), default⟩, rfl, rfl⟩⟩,
    ⟨fun _ _ ↦ Set.mem_univ _,
     fun α₁ h₁ α₂ h₂ hright ↦ by
       rcases α₁ with ⟨⟨x₁⟩, ⟨y₁⟩, f₁⟩; rcases α₂ with ⟨⟨x₂⟩, ⟨y₂⟩, f₂⟩
       dsimp only at h₁ h₂ hright
       have hy : y₁ = y₂ := congrArg Codiscrete.as hright; subst hy
       have hx : x₁ = x₂ := σ.injective (h₁.symm.trans h₂); subst hx; rfl,
     fun v _ ↦ ⟨⟨Codiscrete.mk (σ.symm v.as), v, default⟩, by simp, rfl⟩⟩⟩

/-- Explicit group isomorphism `GroupoidBisection (Codiscrete Ω) ≃* Equiv.Perm Ω` identifying the
group of global bisections of the pair groupoid on `Ω` with the symmetric group on `Ω`. -/
noncomputable def pairGroupoidBisectionEquiv (Ω : Type u) :
    GroupoidBisection (Codiscrete Ω) ≃* Equiv.Perm Ω where
  toFun b := Equiv.permCongr codiscreteEquiv (GroupoidBisection.toPermHom b)
  invFun := permToBisection
  left_inv b := by
    ext α
    change α.right.as = (GroupoidBisection.sourceSection b (Codiscrete.mk α.left.as)).right.as ↔
      α ∈ b
    have hmk : Codiscrete.mk α.left.as = α.left := rfl; rw [hmk]
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [← GroupoidBisection.eq_sourceSection_of_mem h]⟩
    have heq : α = GroupoidBisection.sourceSection b α.left := by
      rcases α with ⟨⟨x⟩, ⟨y⟩, f⟩
      rcases hsec : GroupoidBisection.sourceSection b (Codiscrete.mk x) with ⟨⟨x'⟩, ⟨y'⟩, f'⟩
      have hx : x = x' := by
        have hl := GroupoidBisection.sourceSection_left b (Codiscrete.mk x)
        rw [hsec] at hl; exact congrArg Codiscrete.as hl.symm
      have hy : y = y' := by dsimp only at h; rw [hsec] at h; exact h
      subst hx hy; rfl
    exact heq ▸ GroupoidBisection.sourceSection_mem b α.left
  right_inv σ := by
    ext x
    change (GroupoidBisection.sourceSection (permToBisection σ)
      (Codiscrete.mk x)).right.as = σ x
    have hmem : GroupoidBisection.sourceSection (permToBisection σ) (Codiscrete.mk x) ∈
        permToBisection σ := GroupoidBisection.sourceSection_mem _ _
    have hleft : (GroupoidBisection.sourceSection (permToBisection σ)
        (Codiscrete.mk x)).left = Codiscrete.mk x := GroupoidBisection.sourceSection_left _ _
    change _ = σ (GroupoidBisection.sourceSection (permToBisection σ)
      (Codiscrete.mk x)).left.as at hmem
    rw [hmem, hleft]
  map_mul' b' b := by
    ext x
    simp only [Equiv.permCongr_apply, codiscreteEquiv_apply, GroupoidBisection.toPermHom_apply,
      GroupoidBisection.toPerm_apply, GroupoidBisection.sourceSection_mul, Quiver.Total.comp_right]
    rfl

@[simp, grind =] theorem pairGroupoidBisectionEquiv_apply {Ω : Type u}
    (b : GroupoidBisection (Codiscrete Ω)) (x : Ω) :
    pairGroupoidBisectionEquiv Ω b x =
      (GroupoidBisection.sourceSection b (Codiscrete.mk x)).right.as := by rfl

@[simp, grind =] theorem mem_pairGroupoidBisectionEquiv_symm_iff {Ω : Type u}
    (σ : Equiv.Perm Ω) (α : Quiver.Total (Codiscrete Ω)) :
    α ∈ (pairGroupoidBisectionEquiv Ω).symm σ ↔ α.right.as = σ α.left.as := by rfl

@[simp, grind =]
theorem sourceSection_pairGroupoidBisectionEquiv_symm {Ω : Type u} (σ : Equiv.Perm Ω)
    (x : Codiscrete Ω) :
    GroupoidBisection.sourceSection ((pairGroupoidBisectionEquiv Ω).symm σ) x =
      ⟨x, Codiscrete.mk (σ x.as), default⟩ := by
  have hmem : (⟨x, Codiscrete.mk (σ x.as), default⟩ : Quiver.Total (Codiscrete Ω)) ∈
      (pairGroupoidBisectionEquiv Ω).symm σ := by simp
  exact (GroupoidBisection.eq_sourceSection_of_mem hmem).symm

@[simp, grind =]
theorem targetSection_pairGroupoidBisectionEquiv_symm {Ω : Type u} (σ : Equiv.Perm Ω)
    (y : Codiscrete Ω) :
    GroupoidBisection.targetSection ((pairGroupoidBisectionEquiv Ω).symm σ) y =
      ⟨Codiscrete.mk (σ.symm y.as), y, default⟩ := by
  have hmem : (⟨Codiscrete.mk (σ.symm y.as), y, default⟩ : Quiver.Total (Codiscrete Ω)) ∈
      (pairGroupoidBisectionEquiv Ω).symm σ := by simp
  exact (GroupoidBisection.eq_targetSection_of_mem hmem).symm

end Bisections

attribute [nolint defsWithUnderscore] GroupoidBisection GroupoidBisection.instGroup
  GroupoidBisection.instSetLikeTotal GroupoidBisection.sourceSection
  GroupoidBisection.targetSection GroupoidBisection.toPerm GroupoidBisection.toPermHom
  IsPosSemidefGroupoidFunc L2PairGroupoid PairGroupoidAlgebra.instAdd
  PairGroupoidAlgebra.instAddCommGroup PairGroupoidAlgebra.instAlgebraComplex
  PairGroupoidAlgebra.instDFunLikeProdComplex PairGroupoidAlgebra.instInvolutiveStar
  PairGroupoidAlgebra.instModuleComplex PairGroupoidAlgebra.instModuleReal
  PairGroupoidAlgebra.instNeg PairGroupoidAlgebra.instRing PairGroupoidAlgebra.instSMulComplex
  PairGroupoidAlgebra.instSMulReal PairGroupoidAlgebra.instStar
  PairGroupoidAlgebra.instStarAddMonoid PairGroupoidAlgebra.instStarRing
  PairGroupoidAlgebra.instSub PairGroupoidAlgebra.instZero PairGroupoidAlgebra.ofFun
  PairGroupoidAlgebra.single PairGroupoidAlgebra.toFun leftRegularRep normalFunctional ofFunL2
  pairGroupoidBisectionEquiv pairGroupoidStarAlgEquiv permToBisection toMatrix tracialState

end Papers.arxiv_2205_00170
