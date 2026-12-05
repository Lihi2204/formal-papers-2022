module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2203_14366.Harmonic

/-!
# Formal Subset-Union Algebra, Harmonic Shift Identities, and Ground-Set Labelings

This module formalizes the formal subset-union weight algebra, harmonic complement-shift
identities, and ground-set labeling transport lemmas under standard Lean axioms
(`arXiv:2203.14366`):

1. **Formal subset-union monoid and real monoid algebra**: the idempotent commutative union
   monoid `SubsetUnionMonoid Ω` (`1 = ∅`, `X * Y = X ∪ Y`), its real monoid algebra
   `SubsetUnionAlgebra Ω`, formal basis elements `SubsetUnionAlgebra.elem` representing subset
   symbols $[X]$, shifted weights `SubsetUnionAlgebra.shiftWeight`, and the `ℝ`-linear weight
   evaluation functional `SubsetUnionAlgebra.evalWeight` realizing the formal union product
   $\widetilde{f}(X) \circ \widetilde{f}(Y) = \widetilde{f}(X \cup Y)$.
2. **Univariate and multivariate polynomial coefficient lifts**: `SubsetUnionAlgebra.mapPoly`
   and `SubsetUnionAlgebra.mapMvPoly` lifting `evalWeight w` coefficientwise to `Polynomial` and
   `MvPolynomial`, together with shifted-weight multiplication rules and compatibility with
   polynomial evaluation and `MvPolynomial.aeval`.
3. **Harmonic complement-shift identities**: both parts of the complement-union duality for
   `f ∈ harmonicSpace Ω d` (`evalWeight_elem_mul_compl_sdiff_of_mem_harmonicSpace`,
   `evalWeight_elem_mul_compl_union_of_mem_harmonicSpace`,
   `upwardExt_compl_sdiff_eq_evalWeight_elem_mul_of_mem_harmonicSpace`, and
   `upwardExt_compl_union_eq_evalWeight_elem_mul_of_mem_harmonicSpace`).
4. **Ground-set labeling helper**: `labelImage` mapping subsets `A : Set β` into `Finset Ω`
   along a ground-set labeling `s : ↥S → Ω`, together with monotonicity, Boolean operations,
   restriction along `Set.inclusion`, permutation equivariance, and isomorphism transport along
   ground-set equivalences `e : ↥S₁ ≃ ↥S₂`.

## Main declarations

- `SubsetUnionMonoid`, `SubsetUnionAlgebra`, `SubsetUnionAlgebra.elem`,
  `SubsetUnionAlgebra.shiftWeight`, `SubsetUnionAlgebra.evalWeight`: formal subset-union algebra
  and linear evaluation of subset weights.
- `SubsetUnionAlgebra.mapPoly`, `SubsetUnionAlgebra.eval_mapPoly`,
  `SubsetUnionAlgebra.mapMvPoly`, `SubsetUnionAlgebra.eval_mapMvPoly`,
  `SubsetUnionAlgebra.aeval_poly_mapMvPoly`, `SubsetUnionAlgebra.aeval_mvPoly_mapMvPoly`:
  coefficientwise evaluation on univariate and multivariate polynomials.
- `SubsetUnionAlgebra.evalWeight_elem_mul_compl_sdiff_of_mem_harmonicSpace`,
  `SubsetUnionAlgebra.evalWeight_elem_mul_compl_union_of_mem_harmonicSpace`,
  `SubsetUnionAlgebra.upwardExt_compl_sdiff_eq_evalWeight_elem_mul_of_mem_harmonicSpace`,
  `SubsetUnionAlgebra.upwardExt_compl_union_eq_evalWeight_elem_mul_of_mem_harmonicSpace`:
  harmonic complement-shift identities.
- `labelImage`, `labelImage_subset_of_subset`, `labelImage_congr_equiv`,
  `labelImage_congr_trans_equiv`, `labelImage_image_subtype_map`,
  `labelImage_image_preimage_trans_equiv`, `labelImage_image_comp_equiv`: ground-set labeling
  image and isomorphism transport lemmas.

## Source correspondence

From `main.tex`:

- `\label{Rem:Himadri}`: `SubsetUnionMonoid`, `SubsetUnionAlgebra`, `SubsetUnionAlgebra.elem`,
  `SubsetUnionAlgebra.shiftWeight`, `SubsetUnionAlgebra.evalWeight`,
  `SubsetUnionAlgebra.mapPoly`, `SubsetUnionAlgebra.mapMvPoly`,
  `SubsetUnionAlgebra.evalWeight_elem_mul_compl_sdiff_of_mem_harmonicSpace`,
  `SubsetUnionAlgebra.evalWeight_elem_mul_compl_union_of_mem_harmonicSpace`,
  `SubsetUnionAlgebra.upwardExt_compl_sdiff_eq_evalWeight_elem_mul_of_mem_harmonicSpace`,
  `SubsetUnionAlgebra.upwardExt_compl_union_eq_evalWeight_elem_mul_of_mem_harmonicSpace`.
- `\label{Sec:WeightedChrom}`, `\label{Sec:WeightedTutte}`, `\label{Def:TGpoly}`,
  `\label{Thm:PhiInv}`, `\label{Thm:WeightedTutteInv}`: `labelImage`,
  `labelImage_subset_of_subset`, `labelImage_comp_inclusion`, `labelImage_sdiff_of_equiv`,
  `card_labelImage_of_equiv`, `labelImage_trans_perm`, `labelImage_congr_trans_equiv`,
  `labelImage_image_preimage_trans_equiv`, `labelImage_image_comp_equiv`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_14366

open Finset Johnson

/-! ### Formal subset-union monoid and real monoid algebra -/

/-- Multiplicative carrier wrapping `Finset Ω`, where `1 = ∅` and `X * Y = X ∪ Y`. -/
@[ext]
structure SubsetUnionMonoid (Ω : Type*) where
  /-- Underlying finite subset of `Ω`. -/
  toFinset : Finset Ω
  deriving DecidableEq

namespace SubsetUnionMonoid

/-- Identity element `⟨∅⟩` of `SubsetUnionMonoid Ω`. -/
instance instOne {Ω : Type*} : One (SubsetUnionMonoid Ω) where
  one := ⟨∅⟩

/-- Multiplication `(X, Y) ↦ ⟨X.toFinset ∪ Y.toFinset⟩` on `SubsetUnionMonoid Ω`. -/
instance instMul {Ω : Type*} [DecidableEq Ω] : Mul (SubsetUnionMonoid Ω) where
  mul X Y := ⟨X.toFinset ∪ Y.toFinset⟩

@[simp]
theorem toFinset_one {Ω : Type*} : (1 : SubsetUnionMonoid Ω).toFinset = ∅ := by rfl

@[simp]
theorem toFinset_mul {Ω : Type*} [DecidableEq Ω] (X Y : SubsetUnionMonoid Ω) :
    (X * Y).toFinset = X.toFinset ∪ Y.toFinset := by rfl

/-- Commutative monoid structure on `SubsetUnionMonoid Ω` given by finite-set union. -/
instance instCommMonoid {Ω : Type*} [DecidableEq Ω] : CommMonoid (SubsetUnionMonoid Ω) where
  one := 1
  mul := (· * ·)
  mul_assoc X Y Z := by exact SubsetUnionMonoid.ext (union_assoc X.toFinset Y.toFinset Z.toFinset)
  one_mul X := by exact SubsetUnionMonoid.ext (empty_union X.toFinset)
  mul_one X := by exact SubsetUnionMonoid.ext (union_empty X.toFinset)
  mul_comm X Y := by exact SubsetUnionMonoid.ext (union_comm X.toFinset Y.toFinset)

end SubsetUnionMonoid

/-- The formal real subset-union algebra $\mathbb{R}[(2^\Omega, \cup, \emptyset)]$. -/
abbrev SubsetUnionAlgebra (Ω : Type*) :=
  MonoidAlgebra ℝ (SubsetUnionMonoid Ω)

namespace SubsetUnionAlgebra

section AdditiveAPI

variable {Ω : Type*}

/-- Basis element $[X] \in \mathrm{SubsetUnionAlgebra}\ \Omega$ corresponding to `X : Finset Ω`. -/
noncomputable def elem (X : Finset Ω) : SubsetUnionAlgebra Ω :=
  MonoidAlgebra.single ⟨X⟩ 1

/-- Definitional expansion of `elem`. -/
theorem elem_def (X : Finset Ω) : elem X = MonoidAlgebra.single ⟨X⟩ 1 := by rfl

@[simp]
theorem elem_empty : elem (∅ : Finset Ω) = 1 := by
  exact MonoidAlgebra.one_def.symm

/-- `ℝ`-linear evaluation functional extending `w : Finset Ω → ℝ` linearly from basis elements
`elem X` to `SubsetUnionAlgebra Ω`. -/
noncomputable def evalWeight (w : Finset Ω → ℝ) : SubsetUnionAlgebra Ω →ₗ[ℝ] ℝ :=
  Finsupp.lift ℝ ℝ (SubsetUnionMonoid Ω) (fun m ↦ w m.toFinset) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- Definitional expansion of `evalWeight`. -/
theorem evalWeight_def (w : Finset Ω → ℝ) :
    evalWeight w = Finsupp.lift ℝ ℝ (SubsetUnionMonoid Ω) (fun m ↦ w m.toFinset) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap := by rfl

@[simp]
theorem evalWeight_single (w : Finset Ω → ℝ) (m : SubsetUnionMonoid Ω) (r : ℝ) :
    evalWeight w (MonoidAlgebra.single m r) = r * w m.toFinset := by
  simp [evalWeight_def]

@[simp]
theorem evalWeight_elem (w : Finset Ω → ℝ) (X : Finset Ω) :
    evalWeight w (elem X) = w X := by
  simp [elem_def]

@[simp]
theorem evalWeight_one (w : Finset Ω → ℝ) : evalWeight w 1 = w ∅ := by
  rw [← elem_empty, evalWeight_elem]

end AdditiveAPI

section AlgebraAPI

variable {Ω : Type*} [DecidableEq Ω]

@[simp]
theorem elem_mul (X Y : Finset Ω) : elem X * elem Y = elem (X ∪ Y) := by
  rw [elem_def, elem_def, elem_def, MonoidAlgebra.single_mul_single, one_mul]
  rfl

/-- Multiplying `elem {x}` with `elem Y` yields `elem (insert x Y)`. -/
theorem elem_singleton_mul_elem (x : Ω) (Y : Finset Ω) :
    elem {x} * elem Y = elem (insert x Y) := by
  rw [elem_mul, singleton_union]

/-- Shifted subset weight `X ↦ w (S ∪ X)` induced by union with a fixed `S : Finset Ω`. -/
def shiftWeight (S : Finset Ω) (w : Finset Ω → ℝ) : Finset Ω → ℝ :=
  fun X ↦ w (S ∪ X)

/-- Definitional expansion of `shiftWeight`. -/
theorem shiftWeight_def (S : Finset Ω) (w : Finset Ω → ℝ) :
    shiftWeight S w = fun X ↦ w (S ∪ X) := by rfl

@[simp]
theorem shiftWeight_apply (S : Finset Ω) (w : Finset Ω → ℝ) (X : Finset Ω) :
    shiftWeight S w X = w (S ∪ X) := by rfl

@[simp]
theorem shiftWeight_empty (w : Finset Ω → ℝ) : shiftWeight ∅ w = w := by
  ext X
  simp

@[simp]
theorem shiftWeight_shiftWeight (S T : Finset Ω) (w : Finset Ω → ℝ) :
    shiftWeight S (shiftWeight T w) = shiftWeight (T ∪ S) w := by
  ext X
  simp [union_assoc]

/-- Evaluating `algebraMap ℝ (SubsetUnionAlgebra Ω) r` at weight `w` gives `r * w ∅`. -/
theorem evalWeight_algebraMap (w : Finset Ω → ℝ) (r : ℝ) :
    evalWeight w (algebraMap ℝ (SubsetUnionAlgebra Ω) r) = r * w ∅ := by
  simp

/-- Evaluating a formal product `elem S * z` at weight `w` equals evaluating `z` at the shifted
weight `shiftWeight S w`. -/
theorem evalWeight_elem_mul (w : Finset Ω → ℝ) (S : Finset Ω) (z : SubsetUnionAlgebra Ω) :
    evalWeight w (elem S * z) = evalWeight (shiftWeight S w) z := by
  have hlin : (evalWeight w).comp (LinearMap.mulLeft ℝ (elem S)) =
      evalWeight (shiftWeight S w) := by
    ext ⟨X⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply,
      LinearMap.mulLeft_apply]
    change evalWeight w (elem S * elem X) = evalWeight (shiftWeight S w) (elem X)
    rw [elem_mul, evalWeight_elem, evalWeight_elem, shiftWeight_apply]
  exact DFunLike.congr_fun hlin z

/-! ### Polynomial coefficient lift maps -/

/-- Univariate polynomial coefficient lift applying `evalWeight w` to each coefficient of a
polynomial over `SubsetUnionAlgebra Ω`. -/
noncomputable def mapPoly (w : Finset Ω → ℝ) :
    Polynomial (SubsetUnionAlgebra Ω) →ₗ[ℝ] Polynomial ℝ :=
  Polynomial.lsum fun n ↦ (Polynomial.monomial n).comp (evalWeight w)

/-- Definitional expansion of `mapPoly`. -/
theorem mapPoly_def (w : Finset Ω → ℝ) :
    mapPoly w = Polynomial.lsum fun n ↦ (Polynomial.monomial n).comp (evalWeight w) := by rfl

/-- `mapPoly w` sends `0` to `0`. -/
theorem mapPoly_zero (w : Finset Ω → ℝ) : mapPoly w 0 = 0 := by
  exact map_zero (mapPoly w)

/-- `mapPoly w` preserves addition. -/
theorem mapPoly_add (w : Finset Ω → ℝ) (p q : Polynomial (SubsetUnionAlgebra Ω)) :
    mapPoly w (p + q) = mapPoly w p + mapPoly w q := by
  exact map_add (mapPoly w) p q

/-- `mapPoly w` preserves negation. -/
theorem mapPoly_neg (w : Finset Ω → ℝ) (p : Polynomial (SubsetUnionAlgebra Ω)) :
    mapPoly w (-p) = -mapPoly w p := by
  exact map_neg (mapPoly w) p

/-- `mapPoly w` preserves subtraction. -/
theorem mapPoly_sub (w : Finset Ω → ℝ) (p q : Polynomial (SubsetUnionAlgebra Ω)) :
    mapPoly w (p - q) = mapPoly w p - mapPoly w q := by
  exact map_sub (mapPoly w) p q

@[simp]
theorem coeff_mapPoly (w : Finset Ω → ℝ) (p : Polynomial (SubsetUnionAlgebra Ω)) (n : ℕ) :
    (mapPoly w p).coeff n = evalWeight w (p.coeff n) := by
  rw [mapPoly_def, Polynomial.lsum_apply, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  by_cases hn : n ∈ p.support
  · rw [sum_eq_single n
      (fun m _ hmn ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Polynomial.coeff_monomial_apply,
          hmn, ↓reduceIte])
      (fun h ↦ absurd hn h)]
    simp
  · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
    exact sum_eq_zero fun m hm ↦ by
      have hmn : m ≠ n := fun h ↦ hn (h ▸ hm)
      simp only [LinearMap.coe_comp, Function.comp_apply, Polynomial.coeff_monomial_apply,
        hmn, ↓reduceIte]

@[simp]
theorem mapPoly_monomial (w : Finset Ω → ℝ) (n : ℕ) (z : SubsetUnionAlgebra Ω) :
    mapPoly w (Polynomial.monomial n z) = Polynomial.monomial n (evalWeight w z) := by
  ext m
  rw [coeff_mapPoly, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
  split_ifs <;> simp

@[simp]
theorem mapPoly_C (w : Finset Ω → ℝ) (z : SubsetUnionAlgebra Ω) :
    mapPoly w (Polynomial.C z) = Polynomial.C (evalWeight w z) := by
  ext n
  rw [coeff_mapPoly, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

@[simp]
theorem mapPoly_one (w : Finset Ω → ℝ) : mapPoly w 1 = Polynomial.C (w ∅) := by
  rw [← Polynomial.C_1, mapPoly_C, evalWeight_one]

@[simp]
theorem mapPoly_X (w : Finset Ω → ℝ) :
    mapPoly w Polynomial.X = Polynomial.C (w ∅) * Polynomial.X := by
  ext n
  rw [coeff_mapPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X]
  split_ifs <;> simp

@[simp]
theorem mapPoly_X_pow (w : Finset Ω → ℝ) (n : ℕ) :
    mapPoly w (Polynomial.X ^ n) = Polynomial.C (w ∅) * Polynomial.X ^ n := by
  ext m
  rw [coeff_mapPoly, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> simp

/-- Action of `mapPoly w` on a formal subset-union monomial `C (elem S) * p`: shifts the weight
function to `shiftWeight S w`. -/
theorem mapPoly_C_elem_mul (w : Finset Ω → ℝ) (S : Finset Ω)
    (p : Polynomial (SubsetUnionAlgebra Ω)) :
    mapPoly w (Polynomial.C (elem S) * p) = mapPoly (shiftWeight S w) p := by
  ext n
  rw [coeff_mapPoly, coeff_mapPoly, Polynomial.coeff_C_mul, evalWeight_elem_mul]

@[simp]
theorem mapPoly_C_elem_mul_X_pow (w : Finset Ω → ℝ) (S : Finset Ω) (n : ℕ) :
    mapPoly w (Polynomial.C (elem S) * Polynomial.X ^ n) =
      Polynomial.C (w S) * Polynomial.X ^ n := by
  rw [mapPoly_C_elem_mul, mapPoly_X_pow, shiftWeight_apply, union_empty]

/-- Real-scalar linearity of `mapPoly w` with respect to multiplication by
`Polynomial.C (algebraMap ℝ (SubsetUnionAlgebra Ω) r)`. -/
theorem mapPoly_C_real_mul (w : Finset Ω → ℝ) (r : ℝ)
    (p : Polynomial (SubsetUnionAlgebra Ω)) :
    mapPoly w (Polynomial.C (algebraMap ℝ (SubsetUnionAlgebra Ω) r) * p) =
      Polynomial.C r * mapPoly w p := by
  ext n
  rw [coeff_mapPoly, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ← Algebra.smul_def,
    map_smul, coeff_mapPoly, smul_eq_mul]

/-- `Polynomial ℝ`-module linearity of `mapPoly w`: real polynomials mapped into
`Polynomial (SubsetUnionAlgebra Ω)` pull out of `mapPoly w`. -/
theorem mapPoly_mul_real_poly (w : Finset Ω → ℝ) (q : Polynomial ℝ)
    (p : Polynomial (SubsetUnionAlgebra Ω)) :
    mapPoly w (q.map (algebraMap ℝ (SubsetUnionAlgebra Ω)) * p) =
      q * mapPoly w p := by
  ext n
  rw [coeff_mapPoly, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine sum_congr rfl fun uv _ ↦ ?_
  rw [Polynomial.coeff_map, ← Algebra.smul_def, map_smul, coeff_mapPoly, smul_eq_mul]

/-- Compatibility of `mapPoly w` with univariate polynomial evaluation at `x : ℝ`. -/
theorem eval_mapPoly (w : Finset Ω → ℝ) (p : Polynomial (SubsetUnionAlgebra Ω)) (x : ℝ) :
    (mapPoly w p).eval x =
      evalWeight w (p.eval (algebraMap ℝ (SubsetUnionAlgebra Ω) x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, Polynomial.eval_add, map_add, hp, hq]
  | monomial n z =>
    rw [mapPoly_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial,
      ← map_pow, mul_comm z, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Multivariate polynomial coefficient lift applying `evalWeight w` to each coefficient of an
`MvPolynomial σ (SubsetUnionAlgebra Ω)`. -/
noncomputable def mapMvPoly {σ : Type*} (w : Finset Ω → ℝ) :
    MvPolynomial σ (SubsetUnionAlgebra Ω) →ₗ[ℝ] MvPolynomial σ ℝ :=
  (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (evalWeight w) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

/-- Definitional expansion of `mapMvPoly`. -/
theorem mapMvPoly_def {σ : Type*} (w : Finset Ω → ℝ) :
    mapMvPoly (σ := σ) w =
      (AddMonoidAlgebra.coeffLinearEquiv ℝ).symm.toLinearMap ∘ₗ
        Finsupp.mapRange.linearMap (evalWeight w) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap := by rfl

@[simp]
theorem coeff_mapMvPoly {σ : Type*} (w : Finset Ω → ℝ)
    (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) (m : σ →₀ ℕ) :
    (mapMvPoly w p).coeff m = evalWeight w (p.coeff m) := by rfl

@[simp]
theorem mapMvPoly_monomial {σ : Type*} (w : Finset Ω → ℝ) (m : σ →₀ ℕ)
    (z : SubsetUnionAlgebra Ω) :
    mapMvPoly w (MvPolynomial.monomial m z) = MvPolynomial.monomial m (evalWeight w z) := by
  classical
  ext n
  rw [coeff_mapMvPoly, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

@[simp]
theorem mapMvPoly_C {σ : Type*} (w : Finset Ω → ℝ) (z : SubsetUnionAlgebra Ω) :
    mapMvPoly w (MvPolynomial.C z : MvPolynomial σ (SubsetUnionAlgebra Ω)) =
      MvPolynomial.C (evalWeight w z) := by
  classical
  ext m
  rw [coeff_mapMvPoly, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

@[simp]
theorem mapMvPoly_one {σ : Type*} (w : Finset Ω → ℝ) :
    mapMvPoly w (1 : MvPolynomial σ (SubsetUnionAlgebra Ω)) = MvPolynomial.C (w ∅) := by
  rw [← MvPolynomial.C_1, mapMvPoly_C, evalWeight_one]

@[simp]
theorem mapMvPoly_X {σ : Type*} (w : Finset Ω → ℝ) (i : σ) :
    mapMvPoly w (MvPolynomial.X i : MvPolynomial σ (SubsetUnionAlgebra Ω)) =
      MvPolynomial.C (w ∅) * MvPolynomial.X i := by
  classical
  ext m
  rw [coeff_mapMvPoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  split_ifs <;> simp

/-- Action of `mapMvPoly w` on `MvPolynomial.C (elem S) * p`: shifts the weight function to
`shiftWeight S w`. -/
theorem mapMvPoly_C_elem_mul {σ : Type*} (w : Finset Ω → ℝ) (S : Finset Ω)
    (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) :
    mapMvPoly w (MvPolynomial.C (elem S) * p) = mapMvPoly (shiftWeight S w) p := by
  ext m
  rw [coeff_mapMvPoly, coeff_mapMvPoly, MvPolynomial.coeff_C_mul, evalWeight_elem_mul]

/-- Evaluating `mapMvPoly w` on `C (elem S) * monomial m (algebraMap ℝ _ r)` yields
`monomial m (r * w S)`. -/
theorem mapMvPoly_C_elem_mul_monomial {σ : Type*} (w : Finset Ω → ℝ) (S : Finset Ω)
    (m : σ →₀ ℕ) (r : ℝ) :
    mapMvPoly w
        (MvPolynomial.C (elem S) *
          MvPolynomial.monomial m (algebraMap ℝ (SubsetUnionAlgebra Ω) r)) =
      MvPolynomial.monomial m (r * w S) := by
  rw [mapMvPoly_C_elem_mul, mapMvPoly_monomial, evalWeight_algebraMap, shiftWeight_apply,
    union_empty]

/-- Real-scalar linearity of `mapMvPoly w` with respect to multiplication by
`MvPolynomial.C (algebraMap ℝ (SubsetUnionAlgebra Ω) r)`. -/
theorem mapMvPoly_C_real_mul {σ : Type*} (w : Finset Ω → ℝ) (r : ℝ)
    (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) :
    mapMvPoly w (MvPolynomial.C (algebraMap ℝ (SubsetUnionAlgebra Ω) r) * p) =
      MvPolynomial.C r * mapMvPoly w p := by
  ext m
  rw [coeff_mapMvPoly, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, ← Algebra.smul_def,
    map_smul, coeff_mapMvPoly, smul_eq_mul]

/-- `MvPolynomial ℝ`-module linearity of `mapMvPoly w`: real multivariate polynomials mapped into
`MvPolynomial σ (SubsetUnionAlgebra Ω)` pull out of `mapMvPoly w`. -/
theorem mapMvPoly_mul_real_poly {σ : Type*} (w : Finset Ω → ℝ) (q : MvPolynomial σ ℝ)
    (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) :
    mapMvPoly w (MvPolynomial.map (algebraMap ℝ (SubsetUnionAlgebra Ω)) q * p) =
      q * mapMvPoly w p := by
  classical
  ext m
  rw [coeff_mapMvPoly, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul, map_sum]
  refine sum_congr rfl fun uv _ ↦ ?_
  rw [MvPolynomial.coeff_map, ← Algebra.smul_def, map_smul, coeff_mapMvPoly, smul_eq_mul]

/-- Compatibility of `mapMvPoly w` with multivariate evaluation at `v : σ → ℝ`. -/
theorem eval_mapMvPoly {σ : Type*} (w : Finset Ω → ℝ)
    (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) (v : σ → ℝ) :
    MvPolynomial.eval v (mapMvPoly w p) =
      evalWeight w (MvPolynomial.eval (fun i ↦ algebraMap ℝ (SubsetUnionAlgebra Ω) (v i)) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial m z =>
    rw [mapMvPoly_monomial, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod : (m.prod fun i k ↦ (algebraMap ℝ (SubsetUnionAlgebra Ω) (v i)) ^ k) =
        algebraMap ℝ (SubsetUnionAlgebra Ω) (m.prod fun i k ↦ v i ^ k) := by
      simp [Finsupp.prod]
    rw [hprod, mul_comm z, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Compatibility of `mapMvPoly w` with `MvPolynomial.aeval` into `Polynomial ℝ`. -/
theorem aeval_poly_mapMvPoly {σ : Type*} (w : Finset Ω → ℝ) (v : σ → Polynomial ℝ)
    (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) :
    MvPolynomial.aeval v (mapMvPoly w p) =
      mapPoly w (MvPolynomial.eval₂ Polynomial.C
        (fun i ↦ (v i).map (algebraMap ℝ (SubsetUnionAlgebra Ω))) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hq]
  | monomial m z =>
    rw [mapMvPoly_monomial, MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial,
      Algebra.algebraMap_eq_smul_one]
    have hprod : (m.prod fun i k ↦ ((v i).map (algebraMap ℝ (SubsetUnionAlgebra Ω))) ^ k) =
        (m.prod fun i k ↦ v i ^ k).map (algebraMap ℝ (SubsetUnionAlgebra Ω)) := by
      simp [Finsupp.prod, Polynomial.map_prod]
    rw [hprod, mul_comm (Polynomial.C z), mapPoly_mul_real_poly, mapPoly_C,
      Polynomial.smul_eq_C_mul, mul_one, mul_comm]

/-- Compatibility of `mapMvPoly w` with `MvPolynomial.aeval` into `MvPolynomial τ ℝ`. -/
theorem aeval_mvPoly_mapMvPoly {σ τ : Type*} (w : Finset Ω → ℝ)
    (v : σ → MvPolynomial τ ℝ) (p : MvPolynomial σ (SubsetUnionAlgebra Ω)) :
    MvPolynomial.aeval v (mapMvPoly w p) =
      mapMvPoly w (MvPolynomial.eval₂ MvPolynomial.C
        (fun i ↦ MvPolynomial.map (algebraMap ℝ (SubsetUnionAlgebra Ω)) (v i)) p) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, MvPolynomial.eval₂_add, map_add, hp, hq]
  | monomial m z =>
    rw [mapMvPoly_monomial, MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial,
      Algebra.algebraMap_eq_smul_one]
    have hprod :
        (m.prod fun i k ↦
            (MvPolynomial.map (algebraMap ℝ (SubsetUnionAlgebra Ω)) (v i)) ^ k) =
          MvPolynomial.map (algebraMap ℝ (SubsetUnionAlgebra Ω))
            (m.prod fun i k ↦ v i ^ k) := by
      simp [Finsupp.prod]
    rw [hprod, mul_comm (MvPolynomial.C z), mapMvPoly_mul_real_poly, mapMvPoly_C,
      MvPolynomial.smul_eq_C_mul, mul_one, mul_comm]

end AlgebraAPI

/-! ### Harmonic complement-shift identities -/

section HarmonicShift

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {d : ℕ}

/-- First complement-shift identity in set-difference form: for `f ∈ harmonicSpace Ω d` and
disjoint subsets `I, J : Finset Ω`, evaluating `elem I * elem ((Finset.univ \ I) \ J)` at
`upwardExt f` gives `(-1) ^ d * upwardExt f J`. -/
theorem evalWeight_elem_mul_compl_sdiff_of_mem_harmonicSpace {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) {I J : Finset Ω} (hIJ : Disjoint I J) :
    evalWeight (upwardExt f) (elem I * elem ((univ \ I) \ J)) =
      (-1 : ℝ) ^ d * upwardExt f J := by
  have hunion : I ∪ ((univ \ I) \ J) = univ \ J := by
    ext x
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    refine ⟨?_, fun hxJ ↦ ?_⟩
    · rintro (hxI | ⟨_, hxJ⟩)
      · exact disjoint_left.mp hIJ hxI
      · exact hxJ
    · by_cases hxI : x ∈ I
      · exact Or.inl hxI
      · exact Or.inr ⟨hxI, hxJ⟩
  rw [elem_mul, hunion, evalWeight_elem, upwardExt_compl_of_mem_harmonicSpace hf J]

/-- First complement-shift identity in union-complement form: for `f ∈ harmonicSpace Ω d` and
disjoint subsets `I, J : Finset Ω`, evaluating `elem I * elem (Finset.univ \ (J ∪ I))` at
`upwardExt f` gives `(-1) ^ d * upwardExt f J`. -/
theorem evalWeight_elem_mul_compl_union_of_mem_harmonicSpace {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) {I J : Finset Ω} (hIJ : Disjoint I J) :
    evalWeight (upwardExt f) (elem I * elem (univ \ (J ∪ I))) =
      (-1 : ℝ) ^ d * upwardExt f J := by
  have hsdiff : univ \ (J ∪ I) = (univ \ I) \ J := by
    ext x
    simp only [mem_sdiff, mem_union, mem_univ, true_and, not_or]
    tauto
  rw [hsdiff, evalWeight_elem_mul_compl_sdiff_of_mem_harmonicSpace hf hIJ]

/-- Second complement-shift identity in set-difference form: for `f ∈ harmonicSpace Ω d` and any
subsets `I, J : Finset Ω`, `upwardExt f ((Finset.univ \ I) \ J)` equals
`(-1) ^ d * evalWeight (upwardExt f) (elem I * elem J)`. -/
theorem upwardExt_compl_sdiff_eq_evalWeight_elem_mul_of_mem_harmonicSpace {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (I J : Finset Ω) :
    upwardExt f ((univ \ I) \ J) =
      (-1 : ℝ) ^ d * evalWeight (upwardExt f) (elem I * elem J) := by
  have hsdiff : (univ \ I) \ J = univ \ (I ∪ J) := by
    ext x
    simp [not_or]
  rw [hsdiff, elem_mul, evalWeight_elem, upwardExt_compl_of_mem_harmonicSpace hf (I ∪ J)]

/-- Second complement-shift identity in union-complement form: for `f ∈ harmonicSpace Ω d` and
any subsets `I, J : Finset Ω`, `upwardExt f (Finset.univ \ (J ∪ I))` equals
`(-1) ^ d * evalWeight (upwardExt f) (elem I * elem J)`. -/
theorem upwardExt_compl_union_eq_evalWeight_elem_mul_of_mem_harmonicSpace {f : Space Ω d}
    (hf : f ∈ harmonicSpace Ω d) (I J : Finset Ω) :
    upwardExt f (univ \ (J ∪ I)) =
      (-1 : ℝ) ^ d * evalWeight (upwardExt f) (elem I * elem J) := by
  rw [union_comm J I, elem_mul, evalWeight_elem,
    upwardExt_compl_of_mem_harmonicSpace hf (I ∪ J)]

end HarmonicShift

end SubsetUnionAlgebra

/-! ### Ground-set labeling helper -/

section LabelImage

/-- Finite image of a subset `A : Set β` in `Ω` under a ground-set labeling `s : ↥S → Ω`. -/
noncomputable def labelImage {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S → Ω) (A : Set β) :
    Finset Ω := by
  classical
  exact {ω : Ω | ∃ x : ↥S, (x : β) ∈ A ∧ s x = ω}.toFinset

@[simp]
theorem mem_labelImage_iff {β Ω : Type*} [Fintype Ω] {S : Set β} {s : ↥S → Ω}
    {A : Set β} {ω : Ω} :
    ω ∈ labelImage s A ↔ ∃ x : ↥S, (x : β) ∈ A ∧ s x = ω := by
  unfold labelImage
  classical
  simp

@[simp]
theorem coe_labelImage {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S → Ω) (A : Set β) :
    (labelImage s A : Set Ω) = {ω : Ω | ∃ x : ↥S, (x : β) ∈ A ∧ s x = ω} := by
  ext ω
  simp

@[simp]
theorem labelImage_empty {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S → Ω) :
    labelImage s ∅ = ∅ := by
  ext ω
  simp

/-- `labelImage s` is monotone with respect to subset inclusion. -/
theorem labelImage_subset_of_subset {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S → Ω)
    {A B : Set β} (hAB : A ⊆ B) :
    labelImage s A ⊆ labelImage s B := by
  intro ω hω
  rcases mem_labelImage_iff.mp hω with ⟨x, hxA, rfl⟩
  exact mem_labelImage_iff.mpr ⟨x, hAB hxA, rfl⟩

@[simp]
theorem labelImage_inter_ground {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S → Ω)
    (A : Set β) :
    labelImage s (A ∩ S) = labelImage s A := by
  ext ω
  simp only [mem_labelImage_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨x, ⟨hxA, _⟩, hs⟩ ↦ ⟨x, hxA, hs⟩, fun ⟨x, hxA, hs⟩ ↦ ⟨x, ⟨hxA, x.2⟩, hs⟩⟩

/-- Image of a singleton `{e}` with `e ∈ S` under `labelImage s`. -/
theorem labelImage_singleton {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S → Ω)
    {e : β} (he : e ∈ S) :
    labelImage s {e} = {s ⟨e, he⟩} := by
  ext ω
  simp only [mem_labelImage_iff, Set.mem_singleton_iff, mem_singleton]
  exact ⟨by rintro ⟨⟨x, hx⟩, rfl, rfl⟩; rfl, by rintro rfl; exact ⟨⟨e, he⟩, rfl, rfl⟩⟩

/-- Image of `insert e A` (`e ∈ S`) under `labelImage s`. -/
theorem labelImage_insert {β Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : Set β} (s : ↥S → Ω)
    {e : β} (he : e ∈ S) (A : Set β) :
    labelImage s (insert e A) = insert (s ⟨e, he⟩) (labelImage s A) := by
  ext ω
  simp only [mem_labelImage_iff, Set.mem_insert_iff, mem_insert]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl | hxA, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx⟩, hxA, rfl⟩
  · rintro (rfl | ⟨x, hxA, rfl⟩)
    · exact ⟨⟨e, he⟩, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inr hxA, rfl⟩

/-- `labelImage s` commutes with binary set union. -/
theorem labelImage_union {β Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : Set β} (s : ↥S → Ω)
    (A B : Set β) :
    labelImage s (A ∪ B) = labelImage s A ∪ labelImage s B := by
  ext ω
  simp only [mem_labelImage_iff, Set.mem_union, mem_union]
  constructor
  · rintro ⟨x, hxA | hxB, rfl⟩
    · exact Or.inl ⟨x, hxA, rfl⟩
    · exact Or.inr ⟨x, hxB, rfl⟩
  · rintro (⟨x, hxA, rfl⟩ | ⟨x, hxB, rfl⟩)
    · exact ⟨x, Or.inl hxA, rfl⟩
    · exact ⟨x, Or.inr hxB, rfl⟩

/-- Restricting a labeling `s : ↥S → Ω` along `Set.inclusion h` (`S' ⊆ S`) leaves `labelImage`
unchanged on subsets `A ⊆ S'`. -/
theorem labelImage_comp_inclusion {β Ω : Type*} [Fintype Ω] {S S' : Set β} (s : ↥S → Ω)
    (h : S' ⊆ S) {A : Set β} (hA : A ⊆ S') :
    labelImage (s ∘ Set.inclusion h) A = labelImage s A := by
  ext ω
  simp only [mem_labelImage_iff, Function.comp_apply]
  constructor
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨Set.inclusion h x, hxA, rfl⟩
  · rintro ⟨⟨y, _⟩, hyA, rfl⟩
    exact ⟨⟨y, hA hyA⟩, hyA, rfl⟩

@[simp]
theorem labelImage_self_of_equiv {β Ω : Type*} [Fintype Ω] {S : Set β} (s : ↥S ≃ Ω) :
    labelImage (⇑s) S = univ := by
  ext ω
  simp only [mem_labelImage_iff, mem_univ, iff_true]
  exact ⟨s.symm ω, (s.symm ω).2, s.apply_symm_apply ω⟩

/-- Under a bijective labeling `s : ↥S ≃ Ω`, `labelImage` carries `S \ A` to the complement
`Finset.univ \ labelImage (⇑s) A`. -/
theorem labelImage_sdiff_of_equiv {β Ω : Type*} [Fintype Ω] [DecidableEq Ω] {S : Set β}
    (s : ↥S ≃ Ω) (A : Set β) :
    labelImage (⇑s) (S \ A) = univ \ labelImage (⇑s) A := by
  ext ω
  simp only [mem_labelImage_iff, Set.mem_sdiff, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨_, hxA⟩, rfl⟩ ⟨y, hyA, hsy⟩
    exact hxA (s.injective hsy ▸ hyA)
  · intro hnot
    exact ⟨s.symm ω, ⟨(s.symm ω).2, fun hA ↦ hnot ⟨s.symm ω, hA, s.apply_symm_apply ω⟩⟩,
      s.apply_symm_apply ω⟩

/-- Under a bijective labeling `s : ↥S ≃ Ω`, the cardinality of `labelImage (⇑s) A` for `A ⊆ S`
equals `A.ncard`. -/
theorem card_labelImage_of_equiv {β Ω : Type*} [Fintype Ω] {S : Set β}
    (s : ↥S ≃ Ω) {A : Set β} (hA : A ⊆ S) :
    #(labelImage (⇑s) A) = A.ncard := by
  let eqv : ↥(labelImage (⇑s) A) ≃ ↥A :=
    { toFun := fun ω ↦ ⟨(s.symm ω.1).1, by
        rcases mem_labelImage_iff.mp ω.2 with ⟨x, hxA, hsx⟩
        have hx : s.symm ω.1 = x := s.symm_apply_eq.mpr hsx.symm
        simpa [hx] using hxA⟩
      invFun := fun a ↦ ⟨s ⟨a.1, hA a.2⟩,
        mem_labelImage_iff.mpr ⟨⟨a.1, hA a.2⟩, a.2, rfl⟩⟩
      left_inv := fun ω ↦ by ext; exact s.apply_symm_apply ω.1
      right_inv := fun a ↦ by ext; simp }
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_finsetCard, Nat.card_congr eqv]

/-- Post-composing a bijective labeling `s : ↥S ≃ Ω` with a permutation `σ : Equiv.Perm Ω` maps
`labelImage (⇑s) A` by `σ.toEmbedding`. -/
theorem labelImage_trans_perm {β Ω : Type*} [Fintype Ω] {S : Set β}
    (s : ↥S ≃ Ω) (σ : Equiv.Perm Ω) (A : Set β) :
    labelImage (⇑(s.trans σ)) A = (labelImage (⇑s) A).map σ.toEmbedding := by
  ext ω
  simp only [mem_labelImage_iff, Equiv.trans_apply, mem_map, Equiv.toEmbedding_apply]
  exact ⟨by rintro ⟨x, hxA, rfl⟩; exact ⟨s x, ⟨x, hxA, rfl⟩, rfl⟩,
    by rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩; exact ⟨x, hxA, rfl⟩⟩

/-- Transporting `labelImage` along an equivalence `e : ↥S₁ ≃ ↥S₂` when membership of target
ground-set elements in `A₂` corresponds to inverse-image membership in `A₁`. -/
theorem labelImage_congr_equiv {β₁ β₂ Ω : Type*} [Fintype Ω] {S₁ : Set β₁} {S₂ : Set β₂}
    (e : ↥S₁ ≃ ↥S₂) (s : ↥S₂ → Ω) {A₁ : Set β₁} {A₂ : Set β₂}
    (h : ∀ y : ↥S₂, (y : β₂) ∈ A₂ ↔ (e.symm y : β₁) ∈ A₁) :
    labelImage s A₂ = labelImage (s ∘ ⇑e) A₁ := by
  ext ω
  simp only [mem_labelImage_iff, Function.comp_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, (h y).mp hy, by simp⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, (h (e x)).mpr (by simpa using hx), rfl⟩

/-- Transporting `labelImage` along `e : ↥S₁ ≃ ↥S₂` and a bijective labeling `s : ↥S₂ ≃ Ω` via
inverse-image membership equivalence. -/
theorem labelImage_congr_trans_equiv {β₁ β₂ Ω : Type*} [Fintype Ω] {S₁ : Set β₁} {S₂ : Set β₂}
    (e : ↥S₁ ≃ ↥S₂) (s : ↥S₂ ≃ Ω) {A₁ : Set β₁} {A₂ : Set β₂}
    (h : ∀ y : ↥S₂, (y : β₂) ∈ A₂ ↔ (e.symm y : β₁) ∈ A₁) :
    labelImage (⇑s) A₂ = labelImage (⇑(e.trans s)) A₁ := by
  exact labelImage_congr_equiv e (⇑s) h

/-- Compatibility of `labelImage` with pushing forward `{x : ↥S₁ | (x : β₁) ∈ A}` along any
ground-set map `f : ↥S₁ → ↥S₂`. -/
theorem labelImage_image_subtype_map {β₁ β₂ Ω : Type*} [Fintype Ω] {S₁ : Set β₁} {S₂ : Set β₂}
    (f : ↥S₁ → ↥S₂) (s : ↥S₂ → Ω) (A : Set β₁) :
    labelImage s ((Subtype.val ∘ f) '' {x : ↥S₁ | (x : β₁) ∈ A}) =
      labelImage (s ∘ f) A := by
  ext ω
  simp only [mem_labelImage_iff, Set.mem_image, Function.comp_apply, Set.mem_ofPred,
    Subtype.coe_inj]
  constructor
  · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
    exact ⟨x, hxA, rfl⟩
  · rintro ⟨x, hxA, rfl⟩
    exact ⟨f x, ⟨x, hxA, rfl⟩, rfl⟩

/-- Compatibility of `labelImage` with subtype-image transport `(↑) '' (⇑e '' (S₁ ↓∩ A))` along
`e : ↥S₁ ≃ ↥S₂` and `s : ↥S₂ ≃ Ω`. -/
theorem labelImage_image_preimage_trans_equiv {β₁ β₂ Ω : Type*} [Fintype Ω]
    {S₁ : Set β₁} {S₂ : Set β₂} (e : ↥S₁ ≃ ↥S₂) (s : ↥S₂ ≃ Ω) (A : Set β₁) :
    labelImage (⇑s) ((↑) '' (⇑e '' (Subtype.val ⁻¹' A))) =
      labelImage (⇑(e.trans s)) A := by
  rw [← Set.image_comp]
  exact labelImage_image_subtype_map (⇑e) (⇑s) A

/-- Compatibility of `labelImage` with `(Subtype.val ∘ ⇑e) '' {x : ↥S₁ | (x : β₁) ∈ A}` along
`e : ↥S₁ ≃ ↥S₂` and `s : ↥S₂ ≃ Ω`. -/
theorem labelImage_image_comp_equiv {β₁ β₂ Ω : Type*} [Fintype Ω]
    {S₁ : Set β₁} {S₂ : Set β₂} (e : ↥S₁ ≃ ↥S₂) (s : ↥S₂ ≃ Ω) (A : Set β₁) :
    labelImage (⇑s) ((Subtype.val ∘ ⇑e) '' {x : ↥S₁ | (x : β₁) ∈ A}) =
      labelImage (⇑(e.trans s)) A := by
  exact labelImage_image_subtype_map (⇑e) (⇑s) A

end LabelImage

end Papers.arxiv_2203_14366
