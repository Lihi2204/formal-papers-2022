module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. S. Panasenko, "On radicals of Novikov
   algebras", arXiv:2212.13358 (v1), https://arxiv.org/abs/2212.13358, DOI:
   https://doi.org/10.1080/00927872.2023.2235420. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssoc.AlbertXu
public import PaperLib.Algebra.NonAssoc.SimpleNovikov
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Papers.arxiv_2212_13358.Defs
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nine-Dimensional Simple Gel'fand–Dorfman Counterexample (`arXiv:2212.13358v1`)

This module formalizes a nine-dimensional bivariate Gel'fand–Dorfman left Novikov algebra over
`K = AlgebraicClosure (ZMod 3)` witnessing that not every finite-dimensional simple left Novikov
algebra over an algebraically closed field of odd characteristic `p > 2` is isomorphic to a
univariate Albert–Xu algebra `LeftNovikovRing.AlbertXu K (p ^ n) a b` (contrary to the cited
claim at `main.tex:296, 304`).

## Main declarations

- `truncIdeal`, `TruncBivar3`: the quotient
  `MvPolynomial (Fin 2) K ⧸ Ideal.span {X 0 ^ 3, X 1 ^ 3}`.
- `truncDeriv`: the `K`-derivation `∂_x + (x^2 + y) ∂_y` descended to `TruncBivar3 K` in
  characteristic `3`.
- `finrank_truncGD`, `isSimpleRing_truncGD`, `isSimple_truncGD`: `GelfandDorfman (truncDeriv K) 0`
  is a nine-dimensional simple left Novikov `K`-algebra over any field `K` of characteristic `3`.
- `not_nonempty_equiv_albertXu_truncGD`, `xu_multivariate_counterexample`: non-isomorphism with
  `LeftNovikovRing.AlbertXu K (3 ^ n) a b` for all `n : ℕ`, `a b : K`, instantiated on
  `AlgClosedF3 := AlgebraicClosure (ZMod 3)`.

## Source correspondence

- `main.tex` (`arXiv:2212.13358v1`): lines 296 and 304 (Section 4).

## Formalization Notes

Refutes the secondary classification remark at `main.tex:296, 304` (`arXiv:2212.13358v1`) claiming
that over an algebraically closed field of odd characteristic `p > 2` every finite-dimensional
simple Novikov algebra is isomorphic to some univariate `A_{p^n}(a, b)`; see
`README.md#formalization-notes`.
-/

public section


open scoped NonUnitalAlgEquiv
namespace Papers.arxiv_2212_13358

/-! ### 1. Bivariate Truncated Polynomial Ring and Characteristic-3 Derivation -/

/-- The defining ideal `(X₀ ^ 3, X₁ ^ 3)` of `K[x, y] / (x^3, y^3)`. -/
noncomputable def truncIdeal (K : Type*) [CommRing K] : Ideal (MvPolynomial (Fin 2) K) :=
  Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3}

/-- Bivariate truncated polynomial algebra `K[x, y] / (x^3, y^3)` as the canonical Mathlib
quotient `MvPolynomial (Fin 2) K ⧸ truncIdeal K`. -/
abbrev TruncBivar3 (K : Type*) [CommRing K] :=
  MvPolynomial (Fin 2) K ⧸ truncIdeal K

private noncomputable def gridExp (i j : Fin 3) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i.val + Finsupp.single 1 j.val

private theorem gridExp_zero (i j : Fin 3) : gridExp i j 0 = i.val := by
  simp [gridExp]

private theorem gridExp_one (i j : Fin 3) : gridExp i j 1 = j.val := by
  simp [gridExp]

private theorem gridExp_inj {i₁ j₁ i₂ j₂ : Fin 3} (h : gridExp i₁ j₁ = gridExp i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h0 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
  have h1 := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) h
  rw [gridExp_zero, gridExp_zero] at h0
  rw [gridExp_one, gridExp_one] at h1
  exact ⟨Fin.ext h0, Fin.ext h1⟩

private noncomputable def tpX (K : Type*) [CommRing K] : TruncBivar3 K :=
  Ideal.Quotient.mk (truncIdeal K) (MvPolynomial.X 0)

private noncomputable def tpY (K : Type*) [CommRing K] : TruncBivar3 K :=
  Ideal.Quotient.mk (truncIdeal K) (MvPolynomial.X 1)

private noncomputable def tpMonom (K : Type*) [CommRing K] (i j : Fin 3) : TruncBivar3 K :=
  Ideal.Quotient.mk (truncIdeal K) (MvPolynomial.X 0 ^ i.val * MvPolynomial.X 1 ^ j.val)

private theorem tpMonom_eq (K : Type*) [CommRing K] (i j : Fin 3) :
    tpMonom K i j = tpX K ^ i.val * tpY K ^ j.val := by
  simp [tpMonom, tpX, tpY, map_mul, map_pow]

private theorem tpX_pow_three (K : Type*) [CommRing K] : tpX K ^ 3 = 0 := by
  rw [tpX, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

private theorem tpY_pow_three (K : Type*) [CommRing K] : tpY K ^ 3 = 0 := by
  rw [tpY, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private noncomputable def evalTruncGrid (K : Type*) [CommRing K] :
    MvPolynomial (Fin 2) K →ₗ[K] (Fin 3 × Fin 3 → K) :=
  LinearMap.pi fun ij ↦ MvPolynomial.lcoeff K (gridExp ij.1 ij.2)

private theorem evalTruncGrid_apply {K : Type*} [CommRing K] (p : MvPolynomial (Fin 2) K)
    (ij : Fin 3 × Fin 3) :
    evalTruncGrid K p ij = p.coeff (gridExp ij.1 ij.2) :=
  rfl

private theorem evalTruncGrid_mul_X_pow_three {K : Type*} [CommRing K] (k : Fin 2)
    (q : MvPolynomial (Fin 2) K) :
    evalTruncGrid K (q * MvPolynomial.X k ^ 3) = 0 := by
  ext ⟨i, j⟩
  rw [evalTruncGrid_apply, Pi.zero_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = gridExp i j := Finset.mem_antidiagonal.mp hx
  have hne : Finsupp.single k 3 ≠ x.2 := by
    intro hxk
    have hk := congrArg (fun m : Fin 2 →₀ ℕ ↦ m k) hsum
    rw [Finsupp.coe_add, Pi.add_apply, ← hxk, Finsupp.single_eq_same] at hk
    fin_cases k <;> simp [gridExp] at hk <;> omega
  simp [MvPolynomial.coeff_monomial, hne]

private theorem truncIdeal_le_ker_evalTruncGrid (K : Type*) [CommRing K] :
    (truncIdeal K).restrictScalars K ≤ LinearMap.ker (evalTruncGrid K) := by
  intro p hp
  rw [LinearMap.mem_ker]
  have hp' : p ∈ Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3} := hp
  rw [Ideal.mem_span_pair] at hp'
  rcases hp' with ⟨a, b, rfl⟩
  rw [map_add, evalTruncGrid_mul_X_pow_three 0 a, evalTruncGrid_mul_X_pow_three 1 b, add_zero]

private noncomputable def truncToGrid (K : Type*) [CommRing K] :
    TruncBivar3 K →ₗ[K] (Fin 3 × Fin 3 → K) :=
  ((truncIdeal K).restrictScalars K).liftQ (evalTruncGrid K) (truncIdeal_le_ker_evalTruncGrid K)

private theorem truncToGrid_mk (K : Type*) [CommRing K] (p : MvPolynomial (Fin 2) K) :
    truncToGrid K (Ideal.Quotient.mk (truncIdeal K) p) = evalTruncGrid K p :=
  Submodule.liftQ_apply _ _ _

private theorem truncToGrid_tpMonom (K : Type*) [CommRing K] (i j : Fin 3) :
    truncToGrid K (tpMonom K i j) = fun p ↦ if p = (i, j) then 1 else 0 := by
  rw [tpMonom, truncToGrid_mk]
  ext ⟨a, b⟩
  rw [evalTruncGrid_apply, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, ← gridExp, MvPolynomial.coeff_monomial]
  by_cases h : (a, b) = (i, j)
  · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
    simp
  · have hne : gridExp i j ≠ gridExp a b := fun heq ↦
      h <| by rcases gridExp_inj heq with ⟨rfl, rfl⟩; rfl
    simp [h, hne]

private noncomputable def truncFromGrid (K : Type*) [CommRing K] :
    (Fin 3 × Fin 3 → K) →ₗ[K] TruncBivar3 K where
  toFun f := ∑ ij : Fin 3 × Fin 3, f ij • tpMonom K ij.1 ij.2
  map_add' _ _ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, ← smul_assoc, Finset.smul_sum, RingHom.id_apply]

private theorem truncFromGrid_truncToGrid (K : Type*) [CommRing K] (x : TruncBivar3 K) :
    truncFromGrid K (truncToGrid K x) = x := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [truncToGrid_mk]
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial s c =>
    have hs_eq : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
      ext k
      fin_cases k <;> simp
    have hX_pow : MvPolynomial.monomial s c =
        MvPolynomial.C c * (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
      conv_lhs => rw [hs_eq]
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.C_mul_monomial, mul_one]
    have hx0 : MvPolynomial.X (0 : Fin 2) ^ 3 ∈ truncIdeal K :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hx1 : MvPolynomial.X (1 : Fin 2) ^ 3 ∈ truncIdeal K :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    by_cases h0 : 3 ≤ s 0
    · have heval0 : evalTruncGrid K (MvPolynomial.monomial s c) = 0 := by
        ext ⟨i, j⟩
        rw [evalTruncGrid_apply, Pi.zero_apply, MvPolynomial.coeff_monomial]
        have hne : s ≠ gridExp i j := fun heq ↦ by
          have := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) heq
          rw [gridExp_zero] at this
          omega
        simp [hne]
      have hmem0 : MvPolynomial.monomial s c ∈ truncIdeal K := by
        rw [hX_pow, show s 0 = (s 0 - 3) + 3 by omega, pow_add]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hx0))
      rw [heval0, map_zero]
      exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem0).symm
    · by_cases h1 : 3 ≤ s 1
      · have heval1 : evalTruncGrid K (MvPolynomial.monomial s c) = 0 := by
          ext ⟨i, j⟩
          rw [evalTruncGrid_apply, Pi.zero_apply, MvPolynomial.coeff_monomial]
          have hne : s ≠ gridExp i j := fun heq ↦ by
            have := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 1) heq
            rw [gridExp_one] at this
            omega
          simp [hne]
        have hmem1 : MvPolynomial.monomial s c ∈ truncIdeal K := by
          rw [hX_pow, show s 1 = (s 1 - 3) + 3 by omega, pow_add]
          exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hx1))
        rw [heval1, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr hmem1).symm
      · let i₀ : Fin 3 := ⟨s 0, by omega⟩
        let j₀ : Fin 3 := ⟨s 1, by omega⟩
        have hs_grid : s = gridExp i₀ j₀ := hs_eq
        have heval : evalTruncGrid K (MvPolynomial.monomial s c) =
            fun ij ↦ if ij = (i₀, j₀) then c else 0 := by
          ext ⟨i, j⟩
          rw [evalTruncGrid_apply, hs_grid, MvPolynomial.coeff_monomial]
          by_cases hij : (i, j) = (i₀, j₀)
          · rcases Prod.ext_iff.mp hij with ⟨rfl, rfl⟩
            simp
          · have hne : gridExp i₀ j₀ ≠ gridExp i j := fun heq ↦
              hij <| by rcases gridExp_inj heq with ⟨rfl, rfl⟩; rfl
            simp [hij, hne]
        change truncFromGrid K (evalTruncGrid K (MvPolynomial.monomial s c)) =
          Ideal.Quotient.mk (truncIdeal K) (MvPolynomial.monomial s c)
        rw [heval]
        dsimp only [truncFromGrid, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single (i₀, j₀)]
        · simp only [↓reduceIte]
          rw [tpMonom, hX_pow, ← MvPolynomial.smul_eq_C_mul]
          exact (map_smul (Ideal.Quotient.mkₐ K (truncIdeal K)) c _).symm
        · intro ij _ hij
          simp [hij]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))

private theorem truncToGrid_truncFromGrid (K : Type*) [CommRing K] (f : Fin 3 × Fin 3 → K) :
    truncToGrid K (truncFromGrid K f) = f := by
  dsimp only [truncFromGrid, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  ext ij
  simp only [Finset.sum_apply, map_smul, truncToGrid_tpMonom, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ij]
  · simp
  · intro p _ hp
    simp [hp.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private noncomputable def truncLinearEquivGrid (K : Type*) [CommRing K] :
    TruncBivar3 K ≃ₗ[K] (Fin 3 × Fin 3 → K) :=
  LinearEquiv.ofLinearMap (truncToGrid K) (truncFromGrid K)
    (LinearMap.ext (truncToGrid_truncFromGrid K))
    (LinearMap.ext (truncFromGrid_truncToGrid K))

private theorem truncLinearEquivGrid_apply_tpMonom (K : Type*) [CommRing K] (i j p : Fin 3)
    (q : Fin 3) :
    truncLinearEquivGrid K (tpMonom K i j) (p, q) = if (p, q) = (i, j) then 1 else 0 := by
  change (truncToGrid K (tpMonom K i j)) (p, q) = _
  rw [truncToGrid_tpMonom]

private theorem truncLinearEquivGrid_one (K : Type*) [CommRing K] :
    truncLinearEquivGrid K 1 (0, 0) = 1 := by
  have hm00 : tpMonom K 0 0 = 1 := by simp [tpMonom]
  rw [← hm00, truncLinearEquivGrid_apply_tpMonom]
  simp

private theorem eq_sum_tpMonom (K : Type*) [CommRing K] (v : TruncBivar3 K) :
    v = ∑ ij : Fin 3 × Fin 3, truncLinearEquivGrid K v ij • tpMonom K ij.1 ij.2 :=
  (truncFromGrid_truncToGrid K v).symm

private noncomputable def rawTruncDeriv (K : Type*) [CommRing K] :
    Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K) :=
  MvPolynomial.mkDerivation K ![1, MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1]

private theorem rawTruncDeriv_mem_truncIdeal {K : Type*} [CommRing K] [CharP K 3]
    {x : MvPolynomial (Fin 2) K} (hx : x ∈ truncIdeal K) :
    rawTruncDeriv K x ∈ truncIdeal K := by
  have hx0 : MvPolynomial.X (0 : Fin 2) ^ 3 ∈ truncIdeal K :=
    Ideal.subset_span (Set.mem_insert _ _)
  have hx1 : MvPolynomial.X (1 : Fin 2) ^ 3 ∈ truncIdeal K :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have h3M : ((3 : ℕ) : MvPolynomial (Fin 2) K) = 0 := by
    change (MvPolynomial.C (3 : K) : MvPolynomial (Fin 2) K) = 0
    rw [h3, map_zero]
  have hd0 : rawTruncDeriv K (MvPolynomial.X 0 ^ 3) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, h3M, zero_mul]
  have hd1 : rawTruncDeriv K (MvPolynomial.X 1 ^ 3) = 0 := by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, h3M, zero_mul]
  have hx' : x ∈ Ideal.span {MvPolynomial.X 0 ^ 3, MvPolynomial.X 1 ^ 3} := hx
  rw [Ideal.mem_span_pair] at hx'
  rcases hx' with ⟨a, b, rfl⟩
  rw [Derivation.map_add, Derivation.leibniz, Derivation.leibniz, hd0, hd1,
    smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul, smul_eq_mul]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx0) (Ideal.mul_mem_right _ _ hx1)

/-- In characteristic `3`, the `K`-derivation `D = ∂_x + (x^2 + y) ∂_y` on
`TruncBivar3 K = MvPolynomial (Fin 2) K ⧸ truncIdeal K`, descended from
`MvPolynomial.mkDerivation` via `Derivation.liftOfSurjective`. -/
noncomputable def truncDeriv (K : Type*) [CommRing K] [CharP K 3] :
    Derivation K (TruncBivar3 K) (TruncBivar3 K) :=
  Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective K (truncIdeal K))
    (d := rawTruncDeriv K) fun x hx ↦ by
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
      exact rawTruncDeriv_mem_truncIdeal hx

private theorem truncDeriv_mk {K : Type*} [CommRing K] [CharP K 3]
    (p : MvPolynomial (Fin 2) K) :
    truncDeriv K (Ideal.Quotient.mk (truncIdeal K) p) =
      Ideal.Quotient.mk (truncIdeal K) (rawTruncDeriv K p) := by
  dsimp only [truncDeriv]
  rw [← Ideal.Quotient.mkₐ_eq_mk K (truncIdeal K)]
  exact Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective K (truncIdeal K)) _ p

private theorem truncDeriv_tpX (K : Type*) [CommRing K] [CharP K 3] :
    truncDeriv K (tpX K) = 1 := by
  rw [tpX, truncDeriv_mk, rawTruncDeriv, MvPolynomial.mkDerivation_X]
  simp [map_one]

private theorem truncDeriv_tpY (K : Type*) [CommRing K] [CharP K 3] :
    truncDeriv K (tpY K) = tpX K ^ 2 + tpY K := by
  rw [tpY, truncDeriv_mk, rawTruncDeriv, MvPolynomial.mkDerivation_X]
  simp [tpX, map_add, map_pow]

/-! ### 2. Simplicity and Non-Isomorphism with Albert–Xu Algebras -/

section Counterexample

/-- `GelfandDorfman (truncDeriv K) 0` is finite-dimensional of dimension `9` over any field `K` of
characteristic `3`. -/
instance instFiniteDimensionalTruncGD (K : Type*) [Field K] [CharP K 3] :
    FiniteDimensional K (GelfandDorfman (truncDeriv K) 0) :=
  Module.Finite.equiv ((truncLinearEquivGrid K).symm.trans GelfandDorfman.ofGelfandDorfman)

/-- `GelfandDorfman (truncDeriv K) 0` has `K`-dimension `9`. -/
theorem finrank_truncGD (K : Type*) [Field K] [CharP K 3] :
    Module.finrank K (GelfandDorfman (truncDeriv K) 0) = 9 := by
  rw [(GelfandDorfman.toGelfandDorfman.trans (truncLinearEquivGrid K)).finrank_eq,
    Module.finrank_pi]
  decide

private theorem tpMonom_mul_tpX {K : Type*} [CommRing K] (i j : Fin 3) :
    tpMonom K i j * tpX K =
      if h : i.val + 1 < 3 then tpMonom K ⟨i.val + 1, h⟩ j else 0 := by
  rw [tpMonom_eq]
  fin_cases i
  · simp [tpMonom_eq, pow_zero, one_mul, pow_one, mul_comm]
  · simp [tpMonom_eq, pow_one]
    ring
  · simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceDIte]
    calc (tpX K ^ 2 * tpY K ^ j.val) * tpX K = tpX K ^ 3 * tpY K ^ j.val := by ring
      _ = 0 := by rw [tpX_pow_three, zero_mul]

private theorem tpMonom_mul_tpY {K : Type*} [CommRing K] (i j : Fin 3) :
    tpMonom K i j * tpY K =
      if h : j.val + 1 < 3 then tpMonom K i ⟨j.val + 1, h⟩ else 0 := by
  rw [tpMonom_eq]
  fin_cases j
  · simp [tpMonom_eq, pow_zero, mul_one, pow_one]
  · simp [tpMonom_eq, pow_one]
    ring
  · simp only [Nat.reduceAdd, Nat.lt_irrefl, ↓reduceDIte]
    calc (tpX K ^ i.val * tpY K ^ 2) * tpY K = tpX K ^ i.val * tpY K ^ 3 := by ring
      _ = 0 := by rw [tpY_pow_three, mul_zero]

private theorem tpMonom_mul_tpX_pow_three {K : Type*} [CommRing K] (u : TruncBivar3 K) :
    u * tpX K * tpX K * tpX K = 0 := by
  calc u * tpX K * tpX K * tpX K = u * tpX K ^ 3 := by ring
    _ = 0 := by rw [tpX_pow_three, mul_zero]

private theorem tpMonom_mul_tpY_pow_three {K : Type*} [CommRing K] (u : TruncBivar3 K) :
    u * tpY K * tpY K * tpY K = 0 := by
  calc u * tpY K * tpY K * tpY K = u * tpY K ^ 3 := by ring
    _ = 0 := by rw [tpY_pow_three, mul_zero]

/-- Over any field `K` of characteristic `3`, the nine-dimensional Gel'fand–Dorfman left Novikov
algebra `GelfandDorfman (truncDeriv K) 0` is a simple ring. -/
theorem isSimpleRing_truncGD (K : Type*) [Field K] [CharP K 3] :
    IsSimpleRing (GelfandDorfman (truncDeriv K) 0) := by
  classical
  let D := truncDeriv K
  let M := GelfandDorfman D 0
  let wrap : TruncBivar3 K → M := GelfandDorfman.ofGelfandDorfman (D := D) (c := 0)
  have _ : Nontrivial M := ⟨⟨wrap 1, 0, fun h ↦ by
    have h00 := congrArg (fun z : M ↦
      truncLinearEquivGrid K (GelfandDorfman.toGelfandDorfman z) (0, 0)) h
    simp [wrap, truncLinearEquivGrid_one] at h00⟩⟩
  have h3 : (3 : K) = 0 := CharP.cast_eq_zero K 3
  have hwrap_mul : ∀ a b : TruncBivar3 K, wrap a * wrap b = wrap (a * D b) := fun a b ↦ by
    apply GelfandDorfman.toGelfandDorfman.injective
    rw [GelfandDorfman.toGelfandDorfman_mul]
    simp [wrap]
  have hDX : D (tpX K) = 1 := truncDeriv_tpX K
  have hDY : D (tpY K) = tpX K ^ 2 + tpY K := truncDeriv_tpY K
  have hD2X2 : D ((2 : K) • (tpX K * tpX K)) = tpX K := by
    rw [Derivation.map_smul, Derivation.leibniz, hDX, smul_eq_mul, mul_one, ← two_smul K]
    change (2 : K) • ((2 : K) • tpX K) = tpX K
    rw [smul_smul]
    calc ((2 : K) * 2) • tpX K = (1 : K) • tpX K := by
          congr 1; linear_combination h3
      _ = tpX K := one_smul _ _
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · right
    have hex : ∃ w ∈ I, w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hI <| by
        ext w
        simp only [TwoSidedIdeal.mem_bot]
        exact ⟨hall w, fun hw ↦ hw ▸ I.zero_mem⟩
    rcases hex with ⟨w, hwI, hw0⟩
    let u : TruncBivar3 K := GelfandDorfman.toGelfandDorfman w
    have huI : wrap u ∈ I := by simpa [wrap, u] using hwI
    have hu0 : u ≠ 0 := fun h0 ↦ hw0 (by
      simpa [wrap, u, h0] using (GelfandDorfman.ofGelfandDorfman_toGelfandDorfman w).symm)
    have hsmul : ∀ {a : TruncBivar3 K}, wrap a ∈ I → ∀ c : K, wrap (c • a) ∈ I :=
      fun {a} ha c ↦ by
        have hEq : wrap a * wrap (c • tpX K) = wrap (c • a) := by
          rw [hwrap_mul, Derivation.map_smul, hDX, mul_smul_comm, mul_one]
        exact hEq ▸ I.mul_mem_right (wrap a) (wrap (c • tpX K)) ha
    have hmulX : ∀ {a : TruncBivar3 K}, wrap a ∈ I → wrap (a * tpX K) ∈ I := fun {a} ha ↦ by
      have hEq : wrap a * wrap ((2 : K) • (tpX K * tpX K)) = wrap (a * tpX K) := by
        rw [hwrap_mul, hD2X2]
      exact hEq ▸ I.mul_mem_right (wrap a) _ ha
    have hmulY : ∀ {a : TruncBivar3 K}, wrap a ∈ I → wrap (a * tpY K) ∈ I := fun {a} ha ↦ by
      have haX2 : wrap (a * (tpX K ^ 2)) ∈ I := by
        rw [sq, ← mul_assoc]
        exact hmulX (hmulX ha)
      have hsum : wrap (a * tpX K ^ 2 + a * tpY K) ∈ I := by
        have hEq : wrap a * wrap (tpY K) = wrap (a * tpX K ^ 2 + a * tpY K) := by
          rw [hwrap_mul, hDY, mul_add]
        exact hEq ▸ I.mul_mem_right (wrap a) (wrap (tpY K)) ha
      simpa [wrap, ← map_sub] using I.sub_mem hsum haX2
    let stepX : TruncBivar3 K → TruncBivar3 K := fun v ↦ if v * tpX K = 0 then v else v * tpX K
    let stepY : TruncBivar3 K → TruncBivar3 K := fun v ↦ if v * tpY K = 0 then v else v * tpY K
    have hstepX : ∀ {v}, v ≠ 0 → wrap v ∈ I → stepX v ≠ 0 ∧ wrap (stepX v) ∈ I :=
      fun {v} hv0 hvI ↦ by
        by_cases h0 : v * tpX K = 0 <;> simp [stepX, h0, hv0, hvI, hmulX hvI]
    have hstepY : ∀ {v}, v ≠ 0 → wrap v ∈ I → v * tpX K = 0 →
        stepY v ≠ 0 ∧ wrap (stepY v) ∈ I ∧ stepY v * tpX K = 0 := fun {v} hv0 hvI hvX ↦ by
      by_cases h0 : v * tpY K = 0
      · simp [stepY, h0, hv0, hvI, hvX]
      · refine ⟨by simp [stepY, h0], by simp [stepY, h0, hmulY hvI], ?_⟩
        simp only [stepY, h0, ↓reduceIte]
        rw [mul_right_comm, hvX, zero_mul]
    obtain ⟨hv1a_ne, hv1a_I⟩ := hstepX hu0 huI
    let v1 := stepX (stepX u)
    obtain ⟨hv1_ne, hv1_I⟩ : v1 ≠ 0 ∧ wrap v1 ∈ I := hstepX hv1a_ne hv1a_I
    have hv1_X : v1 * tpX K = 0 := by
      have hX3 : u * tpX K * tpX K * tpX K = 0 := tpMonom_mul_tpX_pow_three u
      by_cases h1 : u * tpX K = 0
      · simp [v1, stepX, h1]
      · by_cases h2' : u * tpX K * tpX K = 0 <;> simp [v1, stepX, h1, h2', hX3]
    obtain ⟨hv2a_ne, hv2a_I, hv2a_X⟩ := hstepY hv1_ne hv1_I hv1_X
    let v2 := stepY (stepY v1)
    obtain ⟨hv2_ne, hv2_I, hv2_X⟩ : v2 ≠ 0 ∧ wrap v2 ∈ I ∧ v2 * tpX K = 0 :=
      hstepY hv2a_ne hv2a_I hv2a_X
    have hv2_Y : v2 * tpY K = 0 := by
      have hY3 : v1 * tpY K * tpY K * tpY K = 0 := tpMonom_mul_tpY_pow_three v1
      by_cases h1 : v1 * tpY K = 0
      · simp [v2, stepY, h1]
      · by_cases h2' : v1 * tpY K * tpY K = 0 <;> simp [v2, stepY, h1, h2', hY3]
    let c := truncLinearEquivGrid K v2
    have hv2_X_coord : ∀ (i j : Fin 3), i.val < 2 → c (i, j) = 0 := fun i j hi ↦ by
      have hmul : v2 * tpX K =
          ∑ ij : Fin 3 × Fin 3, c ij • (tpMonom K ij.1 ij.2 * tpX K) := by
        conv_lhs => rw [eq_sum_tpMonom K v2]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [smul_mul_assoc]
      have hzero := congrArg (fun z ↦ truncLinearEquivGrid K z (⟨i.val + 1, by omega⟩, j))
        (hv2_X.symm.trans hmul)
      rw [map_zero, Pi.zero_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single (i, j)]
        at hzero
      · have hlt : i.val + 1 < 3 := by omega
        rw [map_smul, Pi.smul_apply, smul_eq_mul, tpMonom_mul_tpX, dite_eq_left hlt,
          truncLinearEquivGrid_apply_tpMonom, ite_eq_left rfl, mul_one] at hzero
        exact hzero.symm
      · intro ij _ hij
        rw [map_smul, Pi.smul_apply, smul_eq_mul, tpMonom_mul_tpX]
        by_cases hlt : ij.1.val + 1 < 3
        · rw [dite_eq_left hlt, truncLinearEquivGrid_apply_tpMonom]
          have hne : ((⟨i.val + 1, by omega⟩ : Fin 3), j) ≠
              ((⟨ij.1.val + 1, hlt⟩ : Fin 3), ij.2) := fun h ↦ by
            simp only [Prod.mk.injEq, Fin.ext_iff] at h
            exact hij (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
          rw [ite_eq_right hne, mul_zero]
        · rw [dite_eq_right hlt, map_zero, Pi.zero_apply, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hv2_Y_coord : ∀ (j : Fin 3), j.val < 2 → c (2, j) = 0 := fun j hj ↦ by
      have hmul : v2 * tpY K =
          ∑ ij : Fin 3 × Fin 3, c ij • (tpMonom K ij.1 ij.2 * tpY K) := by
        conv_lhs => rw [eq_sum_tpMonom K v2]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ij _ ↦ ?_
        rw [smul_mul_assoc]
      have hzero := congrArg (fun z ↦ truncLinearEquivGrid K z (2, ⟨j.val + 1, by omega⟩))
        (hv2_Y.symm.trans hmul)
      rw [map_zero, Pi.zero_apply, map_sum, Finset.sum_apply, Finset.sum_eq_single (2, j)]
        at hzero
      · have hlt : j.val + 1 < 3 := by omega
        rw [map_smul, Pi.smul_apply, smul_eq_mul, tpMonom_mul_tpY, dite_eq_left hlt,
          truncLinearEquivGrid_apply_tpMonom, ite_eq_left rfl, mul_one] at hzero
        exact hzero.symm
      · intro ij _ hij
        rw [map_smul, Pi.smul_apply, smul_eq_mul, tpMonom_mul_tpY]
        by_cases hlt : ij.2.val + 1 < 3
        · rw [dite_eq_left hlt, truncLinearEquivGrid_apply_tpMonom]
          have hne : ((2 : Fin 3), (⟨j.val + 1, by omega⟩ : Fin 3)) ≠
              (ij.1, (⟨ij.2.val + 1, hlt⟩ : Fin 3)) := fun h ↦ by
            simp only [Prod.mk.injEq, Fin.ext_iff] at h
            exact hij (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
          rw [ite_eq_right hne, mul_zero]
        · rw [dite_eq_right hlt, map_zero, Pi.zero_apply, mul_zero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hv2_eq : v2 = c (2, 2) • tpMonom K 2 2 := by
      conv_lhs => rw [eq_sum_tpMonom K v2]
      refine Finset.sum_eq_single (2, 2) (fun ij _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
      have hcij : c ij = 0 := by
        rcases ij with ⟨i, j⟩
        fin_cases i
        · exact hv2_X_coord 0 j (by omega)
        · exact hv2_X_coord 1 j (by omega)
        · fin_cases j
          · exact hv2_Y_coord 0 (by omega)
          · exact hv2_Y_coord 1 (by omega)
          · exact absurd rfl hij
      change c ij • tpMonom K ij.1 ij.2 = 0
      rw [hcij, zero_smul]
    have hc_ne : c (2, 2) ≠ 0 := fun hc0 ↦ hv2_ne (by rw [hv2_eq, hc0, zero_smul])
    have hm22 : wrap (tpMonom K 2 2) ∈ I := by
      have hv2_m : wrap (c (2, 2) • tpMonom K 2 2) ∈ I := hv2_eq ▸ hv2_I
      simpa [inv_smul_smul₀ hc_ne] using hsmul hv2_m (c (2, 2))⁻¹
    have hlin : ∀ {a b : TruncBivar3 K} (α β : K),
        wrap a ∈ I → α • D a + β • a = b → wrap b ∈ I := fun {a b} α β ha hEq ↦ by
      have hDa : wrap (D a) ∈ I := by
        have h1 : wrap 1 * wrap a = wrap (D a) := by rw [hwrap_mul, one_mul]
        exact h1 ▸ I.mul_mem_left (wrap 1) (wrap a) ha
      have hsum := I.add_mem (hsmul hDa α) (hsmul ha β)
      rw [← hEq]
      simpa [wrap, map_add] using hsum
    have hx3 : tpX K ^ 3 = 0 := tpX_pow_three K
    have hx4 : tpX K ^ 4 = 0 := by rw [pow_succ, hx3, zero_mul]
    have hDX2 : D (tpX K ^ 2) = (2 : K) • tpX K := by
      rw [Derivation.leibniz_pow]
      simp [hDX, two_smul]
    have hDY2 : D (tpY K ^ 2) = (2 : K) • (tpY K * (tpX K ^ 2 + tpY K)) := by
      rw [Derivation.leibniz_pow]
      simp [hDY, two_smul, smul_eq_mul]
    have hthree : ∀ z : TruncBivar3 K, z + z + z = 0 := fun z ↦ by
      have hz : z + z + z = (3 : K) • z := by
        rw [show (3 : K) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
      rw [hz, h3, zero_smul]
    have hm12 : wrap (tpMonom K 1 2) ∈ I := hlin 2 2 hm22 <| by
      simp only [tpMonom_eq, Fin.val_two, Fin.val_one, pow_one, Derivation.leibniz, hDX2, hDY2,
        smul_eq_mul, two_smul]
      calc (tpX K ^ 2 * (tpY K * (tpX K ^ 2 + tpY K) + tpY K * (tpX K ^ 2 + tpY K)) +
              tpY K ^ 2 * (tpX K + tpX K)) +
            (tpX K ^ 2 * (tpY K * (tpX K ^ 2 + tpY K) + tpY K * (tpX K ^ 2 + tpY K)) +
              tpY K ^ 2 * (tpX K + tpX K)) +
            (tpX K ^ 2 * tpY K ^ 2 + tpX K ^ 2 * tpY K ^ 2)
          = 4 • (tpX K ^ 4 * tpY K) +
              (2 • (tpX K ^ 2 * tpY K ^ 2) + 2 • (tpX K ^ 2 * tpY K ^ 2) +
                2 • (tpX K ^ 2 * tpY K ^ 2)) +
              ((tpX K * tpY K ^ 2 + tpX K * tpY K ^ 2 + tpX K * tpY K ^ 2) +
                tpX K * tpY K ^ 2) := by
              simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
        _ = tpX K * tpY K ^ 2 := by
            rw [hx4, zero_mul, smul_zero, zero_add, hthree, hthree, zero_add, zero_add]
    have hm02 : wrap (tpMonom K 0 2) ∈ I := hlin 1 1 hm12 <| by
      simp only [tpMonom_eq, Fin.val_one, Fin.val_zero, Fin.val_two, pow_one, pow_zero, one_mul,
        Derivation.leibniz, hDX, hDY2, smul_eq_mul, one_smul, two_smul]
      calc tpX K * (tpY K * (tpX K ^ 2 + tpY K) + tpY K * (tpX K ^ 2 + tpY K)) +
              tpY K ^ 2 * 1 + tpX K * tpY K ^ 2
          = 2 • (tpX K ^ 3 * tpY K) +
              (tpX K * tpY K ^ 2 + tpX K * tpY K ^ 2 + tpX K * tpY K ^ 2) + tpY K ^ 2 := by
              simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
        _ = tpY K ^ 2 := by rw [hx3, zero_mul, smul_zero, hthree, zero_add, zero_add]
    have hm21 : wrap (tpMonom K 2 1) ∈ I := hlin 2 2 hm02 <| by
      simp only [tpMonom_eq, Fin.val_zero, Fin.val_two, Fin.val_one, pow_zero, one_mul, pow_one,
        hDY2, two_smul]
      calc (tpY K * (tpX K ^ 2 + tpY K) + tpY K * (tpX K ^ 2 + tpY K) +
              (tpY K * (tpX K ^ 2 + tpY K) + tpY K * (tpX K ^ 2 + tpY K))) +
            (tpY K ^ 2 + tpY K ^ 2)
          = ((tpX K ^ 2 * tpY K + tpX K ^ 2 * tpY K + tpX K ^ 2 * tpY K) + tpX K ^ 2 * tpY K) +
              (2 • (tpY K ^ 2) + 2 • (tpY K ^ 2) + 2 • (tpY K ^ 2)) := by
              simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
        _ = tpX K ^ 2 * tpY K := by rw [hthree, zero_add, hthree, add_zero]
    have hm11 : wrap (tpMonom K 1 1) ∈ I := hlin 2 1 hm21 <| by
      simp only [tpMonom_eq, Fin.val_two, Fin.val_one, pow_one, Derivation.leibniz, hDX2, hDY,
        smul_eq_mul, one_smul, two_smul]
      calc (tpX K ^ 2 * (tpX K ^ 2 + tpY K) + tpY K * (tpX K + tpX K)) +
              (tpX K ^ 2 * (tpX K ^ 2 + tpY K) + tpY K * (tpX K + tpX K)) +
            tpX K ^ 2 * tpY K
          = 2 • (tpX K ^ 4) + (tpX K ^ 2 * tpY K + tpX K ^ 2 * tpY K + tpX K ^ 2 * tpY K) +
              ((tpX K * tpY K + tpX K * tpY K + tpX K * tpY K) + tpX K * tpY K) := by
              simp only [nsmul_eq_mul, Nat.cast_ofNat]; ring
        _ = tpX K * tpY K := by rw [hx4, smul_zero, hthree, hthree, zero_add, zero_add, zero_add]
    have hm01 : wrap (tpMonom K 0 1) ∈ I := hlin 1 2 hm11 <| by
      simp only [tpMonom_eq, Fin.val_one, Fin.val_zero, pow_one, pow_zero, one_mul,
        Derivation.leibniz, hDX, hDY, smul_eq_mul, one_smul, two_smul]
      calc tpX K * (tpX K ^ 2 + tpY K) + tpY K * 1 + (tpX K * tpY K + tpX K * tpY K)
          = tpX K ^ 3 + (tpX K * tpY K + tpX K * tpY K + tpX K * tpY K) + tpY K := by ring
        _ = tpY K := by rw [hx3, hthree, zero_add, zero_add]
    have hm20 : wrap (tpMonom K 2 0) ∈ I := hlin 1 2 hm01 <| by
      simp only [tpMonom_eq, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, mul_one,
        pow_one, hDY, one_smul, two_smul]
      calc (tpX K ^ 2 + tpY K) + (tpY K + tpY K) = tpX K ^ 2 + (tpY K + tpY K + tpY K) := by ring
        _ = tpX K ^ 2 := by rw [hthree, add_zero]
    have hXI : wrap (tpX K) ∈ I := hlin 2 0 hm20 <| by
      simp only [tpMonom_eq, Fin.val_two, Fin.val_zero, pow_zero, mul_one, hDX2, zero_smul,
        add_zero, two_smul]
      calc (tpX K + tpX K) + (tpX K + tpX K) = (tpX K + tpX K + tpX K) + tpX K := by ring
        _ = tpX K := by rw [hthree, zero_add]
    ext z
    simp only [TwoSidedIdeal.mem_top, iff_true]
    have hz : z * wrap (tpX K) = z := by
      have hzw : wrap (GelfandDorfman.toGelfandDorfman z) = z :=
        GelfandDorfman.ofGelfandDorfman_toGelfandDorfman z
      rw [← hzw, hwrap_mul, hDX, mul_one]
    exact hz ▸ I.mul_mem_left z (wrap (tpX K)) hXI

private theorem basis_zero_mul_val_lt {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m) (a b : R)
    (z : LeftNovikovRing.AlbertXu R m a b) {i : Fin m} (hi : i.val + 1 < m) :
    (LeftNovikovRing.AlbertXu.basis R m a b ⟨0, by omega⟩ * z).val i =
      z.val ⟨i.val + 1, hi⟩ := by
  conv_lhs => rw [LeftNovikovRing.AlbertXu.eq_sum_basis z]
  rw [Finset.mul_sum, LeftNovikovRing.AlbertXu.sum_val_apply]
  rw [Finset.sum_eq_single ⟨i.val + 1, hi⟩]
  · rw [mul_smul_comm, LeftNovikovRing.AlbertXu.smul_val_apply, smul_eq_mul,
      LeftNovikovRing.AlbertXu.toVec_apply]
    by_cases hi0 : i.val = 0
    · have hs1 : (⟨i.val + 1, hi⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext (by simp; omega)
      have hi0' : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hs1, hi0', LeftNovikovRing.AlbertXu.basis_zero_mul_basis_one (by omega),
        LeftNovikovRing.AlbertXu.add_val_apply, LeftNovikovRing.AlbertXu.smul_val_apply,
        LeftNovikovRing.AlbertXu.val_basis_apply, LeftNovikovRing.AlbertXu.val_basis_apply]
      have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨m - 1, by omega⟩ :=
        fun h ↦ by have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · have hs2 : 2 ≤ (⟨i.val + 1, hi⟩ : Fin m).val := by simp; omega
      rw [LeftNovikovRing.AlbertXu.basis_zero_mul_basis_of_two_le hs2,
        LeftNovikovRing.AlbertXu.val_basis_apply]
      simp
  · intro s _ hs_ne
    rw [mul_smul_comm, LeftNovikovRing.AlbertXu.smul_val_apply, smul_eq_mul]
    have hi_ne_last : i ≠ ⟨m - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    by_cases hs0 : s.val = 0
    · have hs0' : s = ⟨0, by omega⟩ := Fin.ext hs0
      rw [hs0', LeftNovikovRing.AlbertXu.basis_zero_mul_basis_zero (by omega),
        LeftNovikovRing.AlbertXu.smul_val_apply, LeftNovikovRing.AlbertXu.val_basis_apply]
      simp [hi_ne_last]
    · by_cases hs1 : s.val = 1
      · have hs1' : s = ⟨1, by omega⟩ := Fin.ext hs1
        have hi_ne_zero : i ≠ ⟨0, by omega⟩ := fun h ↦ hs_ne (by
          apply Fin.ext
          have := congrArg Fin.val h
          simp at this ⊢
          omega)
        rw [hs1', LeftNovikovRing.AlbertXu.basis_zero_mul_basis_one (by omega),
          LeftNovikovRing.AlbertXu.add_val_apply, LeftNovikovRing.AlbertXu.smul_val_apply,
          LeftNovikovRing.AlbertXu.val_basis_apply, LeftNovikovRing.AlbertXu.val_basis_apply]
        simp [hi_ne_zero, hi_ne_last]
      · have hs2 : 2 ≤ s.val := by omega
        have hi_ne_pred : i ≠ ⟨s.val - 1, by omega⟩ := fun h ↦ hs_ne (by
          apply Fin.ext
          have := congrArg Fin.val h
          simp at this ⊢
          omega)
        rw [LeftNovikovRing.AlbertXu.basis_zero_mul_basis_of_two_le hs2,
          LeftNovikovRing.AlbertXu.val_basis_apply]
        simp [hi_ne_pred]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem basis_zero_mul_val_last {R : Type*} [CommRing R] {m : ℕ} (hm : 3 ≤ m) (a b : R)
    (z : LeftNovikovRing.AlbertXu R m a b) :
    (LeftNovikovRing.AlbertXu.basis R m a b ⟨0, by omega⟩ * z).val ⟨m - 1, by omega⟩ =
      z.val ⟨0, by omega⟩ * a + z.val ⟨1, by omega⟩ * b := by
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let ilast : Fin m := ⟨m - 1, by omega⟩
  have h01 : i1 ≠ i0 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  conv_lhs => rw [LeftNovikovRing.AlbertXu.eq_sum_basis z]
  rw [Finset.mul_sum, LeftNovikovRing.AlbertXu.sum_val_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01, Finset.mem_univ i1⟩)]
  have hrest : ∑ s ∈ (Finset.univ.erase i0).erase i1,
      (LeftNovikovRing.AlbertXu.basis R m a b i0 *
        (LeftNovikovRing.AlbertXu.toVec z s •
          LeftNovikovRing.AlbertXu.basis R m a b s)).val ilast = 0 := by
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs1 : s ≠ i1 := (Finset.mem_erase.mp hs).1
    have hs0 : s ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have hs2 : 2 ≤ s.val := by
      have h0 : s.val ≠ 0 := fun h ↦ hs0 (Fin.ext h)
      have h1 : s.val ≠ 1 := fun h ↦ hs1 (Fin.ext h)
      omega
    have hslt : s.val < m := s.isLt
    have hne : ilast ≠ ⟨s.val - 1, by omega⟩ :=
      fun h ↦ by have := congrArg Fin.val h; simp [ilast] at this; omega
    rw [mul_smul_comm, LeftNovikovRing.AlbertXu.smul_val_apply, smul_eq_mul,
      LeftNovikovRing.AlbertXu.basis_zero_mul_basis_of_two_le hs2,
      LeftNovikovRing.AlbertXu.val_basis_apply]
    simp [hne]
  rw [hrest, add_zero]
  have hlast_ne_0 : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ :=
    fun h ↦ by have := congrArg Fin.val h; simp at this; omega
  dsimp only [i0, i1, ilast]
  rw [mul_smul_comm, mul_smul_comm,
    LeftNovikovRing.AlbertXu.basis_zero_mul_basis_zero (by omega),
    LeftNovikovRing.AlbertXu.basis_zero_mul_basis_one (by omega)]
  simp [LeftNovikovRing.AlbertXu.smul_val_apply, LeftNovikovRing.AlbertXu.add_val_apply,
    LeftNovikovRing.AlbertXu.val_basis_apply, LeftNovikovRing.AlbertXu.toVec_apply,
    smul_eq_mul, hlast_ne_0]

/-- Over any field `K` of characteristic `3`, the nine-dimensional simple Gel'fand–Dorfman left
Novikov algebra `GelfandDorfman (truncDeriv K) 0` is not isomorphic as a non-unital `K`-algebra to
`LeftNovikovRing.AlbertXu K (3 ^ n) a b` for any `n : ℕ` and `a b : K`. -/
theorem not_nonempty_equiv_albertXu_truncGD (K : Type*) [Field K] [CharP K 3] (n : ℕ)
    (a b : K) :
    IsEmpty (GelfandDorfman (truncDeriv K) 0 ≃ₙₐ[K] LeftNovikovRing.AlbertXu K (3 ^ n) a b) := by
  refine ⟨fun e ↦ ?_⟩
  have hfin : 9 = 3 ^ n := by
    calc 9 = Module.finrank K (GelfandDorfman (truncDeriv K) 0) := (finrank_truncGD K).symm
      _ = Module.finrank K (LeftNovikovRing.AlbertXu K (3 ^ n) a b) :=
        (NonAssocAlgebra.toLinearEquiv e).finrank_eq
      _ = 3 ^ n := LeftNovikovRing.AlbertXu.finrank_eq (3 ^ n) a b
  have hn2 : n = 2 := by
    rcases n with _ | _ | _ | m
    · norm_num at hfin
    · norm_num at hfin
    · rfl
    · exfalso
      have h27 : 27 ≤ 3 ^ (m + 3) := by
        calc 27 = 3 ^ 3 := by norm_num
          _ ≤ 3 ^ (m + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  subst hn2
  change GelfandDorfman (truncDeriv K) 0 ≃ₙₐ[K] LeftNovikovRing.AlbertXu K 9 a b at e
  let D := truncDeriv K
  let M := GelfandDorfman D 0
  let wrap : TruncBivar3 K → M := GelfandDorfman.ofGelfandDorfman (D := D) (c := 0)
  let u0 : M := wrap 1
  have hu0_ne : u0 ≠ 0 := fun h ↦ by
    have hval := congrArg (fun z : M ↦
      truncLinearEquivGrid K (GelfandDorfman.toGelfandDorfman z) (0, 0)) h
    simp [u0, wrap, truncLinearEquivGrid_one] at hval
  have hu0_rann : ∀ z : M, z * u0 = 0 := fun z ↦ by
    apply GelfandDorfman.toGelfandDorfman.injective
    rw [GelfandDorfman.toGelfandDorfman_mul]
    simp [u0, wrap]
  let v0 : LeftNovikovRing.AlbertXu K 9 a b := e u0
  have hv0_ne : v0 ≠ 0 := fun h ↦ hu0_ne (e.injective (h.trans (map_zero e).symm))
  let b0 : LeftNovikovRing.AlbertXu K 9 a b :=
    LeftNovikovRing.AlbertXu.basis K 9 a b ⟨0, by decide⟩
  have hb0_v0 : b0 * v0 = 0 := by
    have hpre : e (e.symm b0 * u0) = b0 * v0 := by simp [v0, map_mul]
    rw [← hpre, hu0_rann, map_zero]
  have hv0_pos : ∀ k : Fin 9, 1 ≤ k.val → v0.val k = 0 := fun k hk ↦ by
    let j : Fin 9 := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hlt : j.val + 1 < 9 := by simp [j]; have := k.isLt; omega
    have hk_eq : (⟨j.val + 1, hlt⟩ : Fin 9) = k := Fin.ext (by simp [j]; omega)
    rw [← hk_eq, ← basis_zero_mul_val_lt (by decide : 3 ≤ 9) a b v0 (i := j) hlt, hb0_v0,
      LeftNovikovRing.AlbertXu.zero_val_apply]
  let α : K := v0.val ⟨0, by decide⟩
  have hv0_eq : v0 = α • b0 := by
    ext r
    rw [LeftNovikovRing.AlbertXu.smul_val_apply, LeftNovikovRing.AlbertXu.val_basis_apply,
      smul_eq_mul]
    by_cases hr0 : r.val = 0
    · have hr : r = ⟨0, by decide⟩ := Fin.ext hr0
      subst hr
      simp [α]
    · have hr_ne : r ≠ 0 := fun h ↦ hr0 (by simp [h])
      simp [hr_ne, hv0_pos r (by omega)]
  have hα_ne : α ≠ 0 := fun h0 ↦ hv0_ne (by simp [hv0_eq, h0])
  have ha0 : a = 0 := by
    have hlast := basis_zero_mul_val_last (by decide : 3 ≤ 9) a b v0
    rw [hb0_v0, LeftNovikovRing.AlbertXu.zero_val_apply, hv0_pos ⟨1, by decide⟩ (le_refl 1),
      zero_mul, add_zero] at hlast
    exact (mul_eq_zero.mp hlast.symm).resolve_left hα_ne
  subst ha0
  let xM : M := wrap (tpX K)
  have hu0_xM : u0 * xM = u0 := by
    apply GelfandDorfman.toGelfandDorfman.injective
    rw [GelfandDorfman.toGelfandDorfman_mul]
    simp [u0, xM, wrap, D, truncDeriv_tpX]
  have hb0_exM : b0 * e xM = b0 := by
    have hmap : v0 * e xM = v0 := by rw [← map_mul, hu0_xM]
    rw [hv0_eq, smul_mul_assoc] at hmap
    simpa [inv_smul_smul₀ hα_ne] using congrArg (α⁻¹ • ·) hmap
  have hb0_val : b = 0 := by
    have hcoord0 := basis_zero_mul_val_lt (by decide : 3 ≤ 9) 0 b (e xM) (i := ⟨0, by decide⟩)
      (by decide)
    rw [hb0_exM, LeftNovikovRing.AlbertXu.val_basis_apply] at hcoord0
    simp only [↓reduceIte] at hcoord0
    have hcoord8 := basis_zero_mul_val_last (by decide : 3 ≤ 9) 0 b (e xM)
    rw [hb0_exM, LeftNovikovRing.AlbertXu.val_basis_apply] at hcoord8
    have h80 : (⟨8, by decide⟩ : Fin 9) ≠ ⟨0, by decide⟩ := by decide
    simp only [h80, ↓reduceIte, mul_zero, zero_add] at hcoord8
    have h1 : (e xM).val ⟨1, by decide⟩ = 1 := hcoord0.symm
    rw [h1, one_mul] at hcoord8
    exact hcoord8.symm
  subst hb0_val
  let wPoly : TruncBivar3 K :=
    (2 : K) • 1 + (2 : K) • tpX K + tpX K ^ 2 + tpY K
  let wM : M := wrap wPoly
  have hwM_ne : wM ≠ 0 := fun h ↦ by
    have hval := congrArg (fun z : M ↦
      truncLinearEquivGrid K (GelfandDorfman.toGelfandDorfman z) (0, 1)) h
    have hw_coeff : truncLinearEquivGrid K wPoly (0, 1) = 1 := by
      have hm00 : (1 : TruncBivar3 K) = tpMonom K 0 0 := by simp [tpMonom]
      have hm10 : tpX K = tpMonom K 1 0 := by simp [tpMonom_eq]
      have hm20 : tpX K ^ 2 = tpMonom K 2 0 := by simp [tpMonom_eq]
      have hm01 : tpY K = tpMonom K 0 1 := by simp [tpMonom_eq]
      dsimp only [wPoly]
      rw [hm00, hm20, hm10, hm01]
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        truncLinearEquivGrid_apply_tpMonom]
      simp
    simp only [wM, wrap, GelfandDorfman.toGelfandDorfman_ofGelfandDorfman, hw_coeff, map_zero,
      Pi.zero_apply] at hval
    exact one_ne_zero hval
  have hu0_wM : u0 * wM = wM := by
    apply GelfandDorfman.toGelfandDorfman.injective
    have hDw : D wPoly = wPoly := by
      have hDX : D (tpX K) = 1 := truncDeriv_tpX K
      have hDY : D (tpY K) = tpX K ^ 2 + tpY K := truncDeriv_tpY K
      have hDX2 : D (tpX K ^ 2) = (2 : K) • tpX K := by
        rw [Derivation.leibniz_pow]
        simp [hDX, two_smul]
      simp only [wPoly, Derivation.map_add, Derivation.map_smul, D.map_one_eq_zero, smul_zero,
        zero_add, hDX, hDX2, hDY, add_assoc]
    rw [GelfandDorfman.toGelfandDorfman_mul]
    simp [u0, wM, wrap, hDw]
  let z : LeftNovikovRing.AlbertXu K 9 0 0 := e wM
  have hz_eig : b0 * z = α⁻¹ • z := by
    have hmap : v0 * z = z := by
      change e u0 * e wM = e wM
      rw [← map_mul, hu0_wM]
    rw [hv0_eq, smul_mul_assoc] at hmap
    simpa [inv_smul_smul₀ hα_ne] using congrArg (α⁻¹ • ·) hmap
  have hαinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα_ne
  have hz_down : ∀ d : ℕ, d ≤ 8 → z.val ⟨8 - d, by omega⟩ = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      have hlast := basis_zero_mul_val_last (by decide : 3 ≤ 9) 0 0 z
      rw [hz_eig, LeftNovikovRing.AlbertXu.smul_val_apply, smul_eq_mul, mul_zero, mul_zero,
        add_zero] at hlast
      exact (mul_eq_zero.mp hlast).resolve_left hαinv_ne
    | succ d ih =>
      intro hd
      have hlt : (8 - (d + 1)) + 1 < 9 := by omega
      have hstep := basis_zero_mul_val_lt (by decide : 3 ≤ 9) 0 0 z
        (i := ⟨8 - (d + 1), by omega⟩) hlt
      have hidx : (⟨(8 - (d + 1)) + 1, hlt⟩ : Fin 9) = ⟨8 - d, by omega⟩ := Fin.ext (by simp; omega)
      rw [hz_eig, LeftNovikovRing.AlbertXu.smul_val_apply, smul_eq_mul, hidx,
        ih (by omega)] at hstep
      exact (mul_eq_zero.mp hstep).resolve_left hαinv_ne
  have hz0 : z = 0 := by
    ext r
    have hrle : 8 - r.val ≤ 8 := by omega
    have hreq : (⟨8 - (8 - r.val), by omega⟩ : Fin 9) = r :=
      Fin.ext (by have := r.isLt; simp; omega)
    simpa [hreq] using hz_down (8 - r.val) hrle
  exact hwM_ne (e.injective (hz0.trans (map_zero e).symm))

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Concrete algebraically closed field `AlgebraicClosure (ZMod 3)` of odd prime characteristic
`3`. -/
def AlgClosedF3 : Type := AlgebraicClosure (ZMod 3)

/-- Field structure on `AlgClosedF3 = AlgebraicClosure (ZMod 3)`. -/
noncomputable instance instFieldAlgClosedF3 : Field AlgClosedF3 :=
  inferInstanceAs (Field (AlgebraicClosure (ZMod 3)))

/-- `AlgClosedF3 = AlgebraicClosure (ZMod 3)` is algebraically closed. -/
instance instIsAlgClosedAlgClosedF3 : IsAlgClosed AlgClosedF3 :=
  inferInstanceAs (IsAlgClosed (AlgebraicClosure (ZMod 3)))

/-- `AlgClosedF3 = AlgebraicClosure (ZMod 3)` has prime characteristic `3`. -/
instance instCharPAlgClosedF3 : CharP AlgClosedF3 3 :=
  charP_of_injective_algebraMap' (A := AlgebraicClosure (ZMod 3)) (ZMod 3) 3

/-- Over any field `K` of characteristic `3`, `GelfandDorfman (truncDeriv K) 0` is a simple
`K`-algebra (`NonAssocAlgebra.IsSimple`). -/
theorem isSimple_truncGD (K : Type*) [Field K] [CharP K 3] :
    NonAssocAlgebra.IsSimple K (GelfandDorfman (truncDeriv K) 0) := by
  refine AlgIdeal.isSimple_iff_isSimpleRing_and_nonZeroMul.mpr ⟨isSimpleRing_truncGD K, ?_⟩
  refine ⟨GelfandDorfman.ofGelfandDorfman 1, GelfandDorfman.ofGelfandDorfman (tpX K), fun h ↦ ?_⟩
  have hval := congrArg (fun z : GelfandDorfman (truncDeriv K) 0 ↦
    truncLinearEquivGrid K (GelfandDorfman.toGelfandDorfman z) (0, 0)) h
  simp only [GelfandDorfman.toGelfandDorfman_mul, GelfandDorfman.toGelfandDorfman_ofGelfandDorfman,
    truncDeriv_tpX, mul_one, zero_mul, add_zero, map_zero, Pi.zero_apply,
    truncLinearEquivGrid_one] at hval
  exact one_ne_zero hval

/-- **Counterexample to the univariate Albert–Xu isomorphism claim at `main.tex:296, 304`**: over
`K = AlgebraicClosure (ZMod 3)` (`AlgClosedF3`), `M = GelfandDorfman (truncDeriv AlgClosedF3) 0` is
a nine-dimensional simple left Novikov `K`-algebra with nonzero multiplication that is not
isomorphic to `LeftNovikovRing.AlbertXu K (3 ^ n) a b` for any `n : ℕ` and `a b : K`. -/
theorem xu_multivariate_counterexample :
    (2 : AlgClosedF3) ≠ 0 ∧
      FiniteDimensional AlgClosedF3 (GelfandDorfman (truncDeriv AlgClosedF3) 0) ∧
      Module.finrank AlgClosedF3 (GelfandDorfman (truncDeriv AlgClosedF3) 0) = 9 ∧
      NonAssocAlgebra.IsSimple AlgClosedF3 (GelfandDorfman (truncDeriv AlgClosedF3) 0) ∧
      IsSimpleRing (GelfandDorfman (truncDeriv AlgClosedF3) 0) ∧
      (∃ x y : GelfandDorfman (truncDeriv AlgClosedF3) 0, x * y ≠ 0) ∧
      ∀ (n : ℕ) (a b : AlgClosedF3),
        IsEmpty (GelfandDorfman (truncDeriv AlgClosedF3) 0 ≃ₙₐ[AlgClosedF3]
          LeftNovikovRing.AlbertXu AlgClosedF3 (3 ^ n) a b) := by
  have hchar : (2 : AlgClosedF3) ≠ 0 := by
    intro h2
    have h3 : (3 : AlgClosedF3) = 0 := CharP.cast_eq_zero AlgClosedF3 3
    have h1 : (1 : AlgClosedF3) = 0 := by linear_combination h3 - h2
    exact one_ne_zero h1
  refine ⟨hchar, inferInstance, finrank_truncGD AlgClosedF3, isSimple_truncGD AlgClosedF3,
    isSimpleRing_truncGD AlgClosedF3,
    (AlgIdeal.isSimple_iff_isSimpleRing_and_nonZeroMul.mp (isSimple_truncGD AlgClosedF3)).2,
    not_nonempty_equiv_albertXu_truncGD AlgClosedF3⟩

end Counterexample

end Papers.arxiv_2212_13358
