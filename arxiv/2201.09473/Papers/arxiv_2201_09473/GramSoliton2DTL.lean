module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aika Tsunematsu, Kenta Nakata, Yuta Tanaka,
   Ken-ichi Maruno, "Delay reductions of the two-dimensional Toda lattice equation",
   arXiv:2201.09473 (v1), https://arxiv.org/abs/2201.09473. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2201_09473.HirotaBilinear

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.LinearAlgebra.Determinant.Cauchy
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Gram Determinant Multi-Soliton Solutions of the Two-Dimensional Toda Lattice

This module formalizes the $N$-soliton Gram determinant solutions (eqs. (7) and (22)) of the
two-dimensional Toda lattice (2DTL) equation in both characteristic coordinates `(x, y)` (eq. (1))
and wave coordinates `(t, s)` (eq. (19)), following Section 2 of Tsunematsu–Nakata–Tanaka–Maruno,
*Delay reductions of the two-dimensional Toda lattice equation* (`arXiv:2201.09473v1`), together
with Hirota's direct-method determinant proof via Sylvester/Jacobi rank-1 and rank-2 determinant
perturbation identities and Cauchy-minor positivity.

## Main declarations

* `Papers.arxiv_2201_09473.det_add_vecMulVec`,
  `Papers.arxiv_2201_09473.det_rankTwo_jacobi`: algebraic rank-1 and rank-2 determinant
  identities `det(A + u vᵀ) = det A + vᵀ (adj A) u` and
  `det A · det(A + u₁ v₁ᵀ + u₂ v₂ᵀ) = det(A + u₁ v₁ᵀ) det(A + u₂ v₂ᵀ) -`
  `(det(A + u₁ v₂ᵀ) - det A)(det(A + u₂ v₁ᵀ) - det A)` over arbitrary commutative rings.
* `Papers.arxiv_2201_09473.SolitonParams`: $N$-soliton wave-number and phase parameters
  `(p, q, phi0, psi0)` with `0 < p_i`, `0 < q_i`, and `p_i ≠ q_j`.
* `Papers.arxiv_2201_09473.solitonPhi`, `Papers.arxiv_2201_09473.solitonPsi`,
  `Papers.arxiv_2201_09473.gramMatrixSym`, `Papers.arxiv_2201_09473.gramMatrixCol`,
  `Papers.arxiv_2201_09473.gramTau`: the exponential factors `ϕ_i`, `ψ_i`, the symmetric and
  column-factored Gram matrices `(δ_{ij} + ϕ_i ψ_j / (p_i - q_j))` and
  `(δ_{ij} + ϕ_j ψ_j / (p_i - q_j))`, and their shared determinant `τ_n(x, y)` (eq. (7)).
* `Papers.arxiv_2201_09473.det_gramMatrixSym_eq_det_gramMatrixCol`: proof of the diagonal
  conjugation identity in eq. (7) equating the two Gram determinant forms of `τ_n`.
* `Papers.arxiv_2201_09473.is2DTodaBilinear_gramTau`: proof that `gramTau P` satisfies Hirota's
  bilinear 2DTL equation (4) for all parameter configurations.
* `Papers.arxiv_2201_09473.SolitonParams.OrderedWaveNumbers`,
  `Papers.arxiv_2201_09473.gramTau_ge_one_of_orderedWaveNumbers`,
  `Papers.arxiv_2201_09473.gramTau_pos_of_orderedWaveNumbers`,
  `Papers.arxiv_2201_09473.is2DTodaV_gramSoliton`,
  `Papers.arxiv_2201_09473.is2DTodaV_gramSoliton_of_orderedWaveNumbers`: global lower bound
  `1 ≤ τ_n(x, y)` (hence `0 < τ_n(x, y)`) via principal-minor expansion and `det_cauchySubMatrix`
  whenever `StrictMono P.p`, `StrictAnti P.q`, and `∀ i j, P.q j < P.p i`, and proof that
  `V_n = ∂_x ∂_y log τ_n` in eq. (7) solves the nonlinear 2DTL equation (1).
* `Papers.arxiv_2201_09473.solitonWavePhi`, `Papers.arxiv_2201_09473.solitonWavePsi`,
  `Papers.arxiv_2201_09473.gramWaveMatrixSym`, `Papers.arxiv_2201_09473.gramWaveMatrixCol`,
  `Papers.arxiv_2201_09473.gramWaveTau`, `Papers.arxiv_2201_09473.gramWaveTau_eq_pullback`,
  `Papers.arxiv_2201_09473.is2DTodaWaveBilinear_gramWaveTau`,
  `Papers.arxiv_2201_09473.is2DTodaWaveV_gramWaveSoliton`: the `(t, s)`-coordinate $N$-soliton
  Gram determinant (eq. (22)), its equality with the light-cone pullback of `gramTau`, and
  verification that it solves the `(t, s)`-2DTL equation (19).

## Source correspondence

* `main.tex` (`arXiv:2201.09473v1`, Section 2, L131–L151,
  L242–L260):
  - Eq.  (eq. (7), L133–L150) -> `SolitonParams`, `solitonPhi`, `solitonPsi`,
    `gramMatrixSym`, `gramMatrixCol`, `gramTau`, `det_gramMatrixSym_eq_det_gramMatrixCol`,
    `is2DTodaBilinear_gramTau`, `gramTau_pos_of_orderedWaveNumbers`, `is2DTodaV_gramSoliton`,
    `is2DTodaV_gramSoliton_of_orderedWaveNumbers`
  - Eq.  (eq. (22), L244–L260) -> `solitonWavePhi`, `solitonWavePsi`,
    `gramWaveMatrixSym`, `gramWaveMatrixCol`, `gramWaveTau`,
    `det_gramWaveMatrixSym_eq_det_gramWaveMatrixCol`, `gramWaveTau_eq_pullback`,
    `is2DTodaWaveBilinear_gramWaveTau`, `is2DTodaWaveV_gramWaveSoliton`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_09473

open Matrix ContDiff
open scoped Matrix

/-! ### 1. Rank-1 and Rank-2 (Jacobi/Sylvester) Determinant Perturbation Identities -/

private lemma det_add_vecMulVec_field {m : Type*} [Fintype m] [DecidableEq m]
    {K : Type*} [Field K] {A : Matrix m m K} (hA : A.det ≠ 0) (u v : m → K) :
    (A + vecMulVec u v).det = A.det + dotProduct v (A.adjugate *ᵥ u) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let U : Matrix m Unit K := replicateCol Unit u
  let V : Matrix Unit m K := replicateRow Unit v
  have hUV : U * V = vecMulVec u v := by
    ext i j
    simp [U, V, Matrix.mul_apply, vecMulVec_apply]
  have hmul : A * (1 + A⁻¹ * U * V) = A + U * V := by
    rw [mul_add, mul_one, Matrix.mul_assoc A⁻¹ U V, ← Matrix.mul_assoc A A⁻¹ (U * V),
      Matrix.mul_nonsing_inv A hunit, Matrix.one_mul]
  have hadj : A.adjugate = A.det • A⁻¹ := by
    have h1 := congrArg (· * A⁻¹) (adjugate_mul A)
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hunit, smul_mul_assoc] using h1
  rw [← hUV, ← hmul, det_mul, det_one_add_mul_comm (A⁻¹ * U) V]
  have h1x1 : (1 + V * (A⁻¹ * U)).det = 1 + (V * (A⁻¹ * U)) () () := by
    rw [det_unique]
    simp
  rw [h1x1, mul_add, mul_one]
  congr 1
  have hentry : A.det * (V * (A⁻¹ * U)) () () = (V * (A.adjugate * U)) () () := by
    rw [hadj]
    simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  rw [hentry]
  simp [V, U, Matrix.mul_apply, dotProduct, mulVec, mul_comm]

/-- **Matrix determinant lemma (rank-1 perturbation)**: over any commutative ring `R`,
`det (A + vecMulVec u v) = det A + v ⬝ᵥ (adjugate A *ᵥ u)`. -/
theorem det_add_vecMulVec {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (A : Matrix m m R) (u v : m → R) :
    (A + vecMulVec u v).det = A.det + dotProduct v (Matrix.adjugate A *ᵥ u) := by
  let idx := (m × m) ⊕ (m ⊕ m)
  let P := MvPolynomial idx ℤ
  let A_gen : Matrix m m P := Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let u_gen : m → P := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inl i))
  let v_gen : m → P := fun j ↦ MvPolynomial.X (Sum.inr (Sum.inr j))
  have hA_gen_ne : A_gen.det ≠ 0 := by
    intro h0
    let ev1 : idx → ℤ := fun
      | Sum.inl (i, j) => if i = j then 1 else 0
      | Sum.inr _ => 0
    have hev : (MvPolynomial.eval ev1).mapMatrix A_gen = (1 : Matrix m m ℤ) := by
      ext i j
      simp [A_gen, ev1, Matrix.one_apply]
    have hdet := congrArg Matrix.det hev
    rw [det_one, ← RingHom.map_det, h0, map_zero] at hdet
    exact zero_ne_one hdet
  have hgen_eq : (A_gen + vecMulVec u_gen v_gen).det =
      A_gen.det + dotProduct v_gen (A_gen.adjugate *ᵥ u_gen) := by
    let K := FractionRing P
    let φ : P →+* K := algebraMap P K
    have hφ_inj : Function.Injective φ := IsFractionRing.injective P K
    apply hφ_inj
    have hAK_ne : (φ.mapMatrix A_gen).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact fun h ↦ hA_gen_ne (hφ_inj (h.trans φ.map_zero.symm))
    have hK := det_add_vecMulVec_field hAK_ne (φ ∘ u_gen) (φ ∘ v_gen)
    have hmap_lhs : φ ((A_gen + vecMulVec u_gen v_gen).det) =
        (φ.mapMatrix A_gen + vecMulVec (φ ∘ u_gen) (φ ∘ v_gen)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vecMulVec_apply]
    have hmap_rhs : φ (A_gen.det + dotProduct v_gen (A_gen.adjugate *ᵥ u_gen)) =
        (φ.mapMatrix A_gen).det +
          dotProduct (φ ∘ v_gen) ((φ.mapMatrix A_gen).adjugate *ᵥ (φ ∘ u_gen)) := by
      rw [map_add, RingHom.map_det, ← RingHom.map_adjugate]
      congr 1
      simp [dotProduct, mulVec, map_sum, Finset.mul_sum]
    rw [hmap_lhs, hmap_rhs]
    exact hK
  let ev : idx → R := fun
    | Sum.inl (i, j) => A i j
    | Sum.inr (Sum.inl i) => u i
    | Sum.inr (Sum.inr j) => v j
  let ψ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ev
  have hev_x : ∀ z : idx, ψ (MvPolynomial.X z) = ev z :=
    fun z ↦ MvPolynomial.eval₂Hom_X' (Int.castRingHom R) ev z
  have hψ_A : ψ.mapMatrix A_gen = A := by
    ext i j
    simp [A_gen, hev_x]
    rfl
  have hψ_lhs : ψ ((A_gen + vecMulVec u_gen v_gen).det) = (A + vecMulVec u v).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [A_gen, u_gen, v_gen, vecMulVec_apply, hev_x]
    rfl
  have hψ_rhs : ψ (A_gen.det + dotProduct v_gen (A_gen.adjugate *ᵥ u_gen)) =
      A.det + dotProduct v (A.adjugate *ᵥ u) := by
    rw [map_add, RingHom.map_det, hψ_A, ← hψ_A, ← RingHom.map_adjugate]
    congr 1
    simp [u_gen, v_gen, dotProduct, mulVec, map_sum, hev_x]
    rfl
  rw [← hψ_lhs, ← hψ_rhs, hgen_eq]

private lemma det_rankTwo_jacobi_field {m : Type*} [Fintype m] [DecidableEq m]
    {K : Type*} [Field K] {A : Matrix m m K} (hA : A.det ≠ 0) (u₁ u₂ v₁ v₂ : m → K) :
    A.det * (A + vecMulVec u₁ v₁ + vecMulVec u₂ v₂).det =
      (A + vecMulVec u₁ v₁).det * (A + vecMulVec u₂ v₂).det -
        ((A + vecMulVec u₁ v₂).det - A.det) * ((A + vecMulVec u₂ v₁).det - A.det) := by
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  let U : Matrix m (Fin 2) K := Matrix.of fun i a ↦ if a = 0 then u₁ i else u₂ i
  let V : Matrix (Fin 2) m K := Matrix.of fun b j ↦ if b = 0 then v₁ j else v₂ j
  have hUV : U * V = vecMulVec u₁ v₁ + vecMulVec u₂ v₂ := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [U, V, vecMulVec_apply]
  have hmul : A * (1 + A⁻¹ * U * V) = A + U * V := by
    rw [mul_add, mul_one, Matrix.mul_assoc A⁻¹ U V, ← Matrix.mul_assoc A A⁻¹ (U * V),
      Matrix.mul_nonsing_inv A hunit, Matrix.one_mul]
  have hadj : A.adjugate = A.det • A⁻¹ := by
    have h1 := congrArg (· * A⁻¹) (adjugate_mul A)
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hunit, smul_mul_assoc] using h1
  let M1 : Matrix (Fin 2) (Fin 2) K := 1 + V * (A⁻¹ * U)
  have h2x2 : A.det * (A + vecMulVec u₁ v₁ + vecMulVec u₂ v₂).det =
      A.det ^ 2 * M1.det := by
    rw [add_assoc, ← hUV, ← hmul, det_mul, det_one_add_mul_comm (A⁻¹ * U) V]
    dsimp only [M1]
    ring
  rw [h2x2, det_fin_two]
  let M2 : Matrix (Fin 2) (Fin 2) K := V * (A.adjugate * U)
  have hM2_entry : ∀ b a : Fin 2,
      A.det * M1 b a = (if b = a then A.det else 0) + M2 b a := by
    intro b a
    have hentry : A.det * (V * (A⁻¹ * U)) b a = M2 b a := by
      dsimp only [M2]
      rw [hadj]
      simp [Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
    dsimp only [M1]
    rw [Matrix.add_apply, mul_add, hentry, Matrix.one_apply]
    split_ifs <;> ring
  have hprod : A.det ^ 2 * (M1 0 0 * M1 1 1 - M1 0 1 * M1 1 0) =
      (A.det + M2 0 0) * (A.det + M2 1 1) - M2 0 1 * M2 1 0 := by
    calc
      A.det ^ 2 * (M1 0 0 * M1 1 1 - M1 0 1 * M1 1 0)
          = (A.det * M1 0 0) * (A.det * M1 1 1) -
              (A.det * M1 0 1) * (A.det * M1 1 0) := by ring
      _ = (A.det + M2 0 0) * (A.det + M2 1 1) - M2 0 1 * M2 1 0 := by
            rw [hM2_entry 0 0, hM2_entry 1 1, hM2_entry 0 1, hM2_entry 1 0]
            norm_num
  rw [hprod, det_add_vecMulVec A u₁ v₁, det_add_vecMulVec A u₂ v₂,
    det_add_vecMulVec A u₁ v₂, det_add_vecMulVec A u₂ v₁]
  have h00 : M2 0 0 = dotProduct v₁ (A.adjugate *ᵥ u₁) := by
    simp [M2, U, V, Matrix.mul_apply, dotProduct, mulVec]
  have h11 : M2 1 1 = dotProduct v₂ (A.adjugate *ᵥ u₂) := by
    simp [M2, U, V, Matrix.mul_apply, dotProduct, mulVec]
  have h01 : M2 0 1 = dotProduct v₁ (A.adjugate *ᵥ u₂) := by
    simp [M2, U, V, Matrix.mul_apply, dotProduct, mulVec]
  have h10 : M2 1 0 = dotProduct v₂ (A.adjugate *ᵥ u₁) := by
    simp [M2, U, V, Matrix.mul_apply, dotProduct, mulVec]
  rw [h00, h11, h01, h10]
  ring

/-- **Rank-2 determinant perturbation identity (Jacobi/Sylvester identity)**: over any commutative
ring `R`,
`det A · det(A + u₁ v₁ᵀ + u₂ v₂ᵀ) = det(A + u₁ v₁ᵀ) det(A + u₂ v₂ᵀ) -`
`(det(A + u₁ v₂ᵀ) - det A)(det(A + u₂ v₁ᵀ) - det A)`. -/
theorem det_rankTwo_jacobi {m : Type*} [Fintype m] [DecidableEq m] {R : Type*} [CommRing R]
    (A : Matrix m m R) (u₁ u₂ v₁ v₂ : m → R) :
    A.det * (A + vecMulVec u₁ v₁ + vecMulVec u₂ v₂).det =
      (A + vecMulVec u₁ v₁).det * (A + vecMulVec u₂ v₂).det -
        ((A + vecMulVec u₁ v₂).det - A.det) * ((A + vecMulVec u₂ v₁).det - A.det) := by
  let idx := (m × m) ⊕ ((m ⊕ m) ⊕ (m ⊕ m))
  let P := MvPolynomial idx ℤ
  let A_gen : Matrix m m P := Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let u₁_gen : m → P := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inl (Sum.inl i)))
  let u₂_gen : m → P := fun i ↦ MvPolynomial.X (Sum.inr (Sum.inl (Sum.inr i)))
  let v₁_gen : m → P := fun j ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))
  let v₂_gen : m → P := fun j ↦ MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr j)))
  have hA_gen_ne : A_gen.det ≠ 0 := by
    intro h0
    let ev1 : idx → ℤ := fun
      | Sum.inl (i, j) => if i = j then 1 else 0
      | Sum.inr _ => 0
    have hev : (MvPolynomial.eval ev1).mapMatrix A_gen = (1 : Matrix m m ℤ) := by
      ext i j
      simp [A_gen, ev1, Matrix.one_apply]
    have hdet := congrArg Matrix.det hev
    rw [det_one, ← RingHom.map_det, h0, map_zero] at hdet
    exact zero_ne_one hdet
  have hgen_eq : A_gen.det * (A_gen + vecMulVec u₁_gen v₁_gen + vecMulVec u₂_gen v₂_gen).det =
      (A_gen + vecMulVec u₁_gen v₁_gen).det * (A_gen + vecMulVec u₂_gen v₂_gen).det -
        ((A_gen + vecMulVec u₁_gen v₂_gen).det - A_gen.det) *
          ((A_gen + vecMulVec u₂_gen v₁_gen).det - A_gen.det) := by
    let K := FractionRing P
    let φ : P →+* K := algebraMap P K
    have hφ_inj : Function.Injective φ := IsFractionRing.injective P K
    apply hφ_inj
    have hAK_ne : (φ.mapMatrix A_gen).det ≠ 0 := by
      rw [← RingHom.map_det]
      exact fun h ↦ hA_gen_ne (hφ_inj (h.trans φ.map_zero.symm))
    have hK := det_rankTwo_jacobi_field hAK_ne (φ ∘ u₁_gen) (φ ∘ u₂_gen) (φ ∘ v₁_gen) (φ ∘ v₂_gen)
    have hmap1 : ∀ (u v : m → P),
        φ ((A_gen + vecMulVec u v).det) = (φ.mapMatrix A_gen + vecMulVec (φ ∘ u) (φ ∘ v)).det := by
      intro u v
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vecMulVec_apply]
    have hmap2 : φ ((A_gen + vecMulVec u₁_gen v₁_gen + vecMulVec u₂_gen v₂_gen).det) =
        (φ.mapMatrix A_gen + vecMulVec (φ ∘ u₁_gen) (φ ∘ v₁_gen) +
          vecMulVec (φ ∘ u₂_gen) (φ ∘ v₂_gen)).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [vecMulVec_apply]
    rw [map_mul, hmap2, map_sub, map_mul, map_mul, map_sub, map_sub,
      hmap1 u₁_gen v₁_gen, hmap1 u₂_gen v₂_gen,
      hmap1 u₁_gen v₂_gen, hmap1 u₂_gen v₁_gen, RingHom.map_det]
    exact hK
  let ev : idx → R := fun
    | Sum.inl (i, j) => A i j
    | Sum.inr (Sum.inl (Sum.inl i)) => u₁ i
    | Sum.inr (Sum.inl (Sum.inr i)) => u₂ i
    | Sum.inr (Sum.inr (Sum.inl j)) => v₁ j
    | Sum.inr (Sum.inr (Sum.inr j)) => v₂ j
  let ψ : P →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ev
  have hev_x : ∀ z : idx, ψ (MvPolynomial.X z) = ev z :=
    fun z ↦ MvPolynomial.eval₂Hom_X' (Int.castRingHom R) ev z
  have hψ1 : ∀ (ug vg : m → P) (u v : m → R),
      (∀ i, ψ (ug i) = u i) → (∀ j, ψ (vg j) = v j) →
      ψ ((A_gen + vecMulVec ug vg).det) = (A + vecMulVec u v).det := by
    intro ug vg u v hu hv
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [A_gen, vecMulVec_apply, hu i, hv j, hev_x]
    rfl
  have hψA : ψ A_gen.det = A.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [A_gen, hev_x]
    rfl
  have hψ2 : ψ ((A_gen + vecMulVec u₁_gen v₁_gen + vecMulVec u₂_gen v₂_gen).det) =
      (A + vecMulVec u₁ v₁ + vecMulVec u₂ v₂).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [A_gen, u₁_gen, u₂_gen, v₁_gen, v₂_gen, vecMulVec_apply, hev_x]
    rfl
  have hu₁_ev : ∀ i, ψ (u₁_gen i) = u₁ i := fun i ↦ by simp [u₁_gen, hev_x]; rfl
  have hu₂_ev : ∀ i, ψ (u₂_gen i) = u₂ i := fun i ↦ by simp [u₂_gen, hev_x]; rfl
  have hv₁_ev : ∀ j, ψ (v₁_gen j) = v₁ j := fun j ↦ by simp [v₁_gen, hev_x]; rfl
  have hv₂_ev : ∀ j, ψ (v₂_gen j) = v₂ j := fun j ↦ by simp [v₂_gen, hev_x]; rfl
  have h_eval := congrArg ψ hgen_eq
  rw [map_mul, hψA, hψ2, map_sub, map_mul, map_mul, map_sub, map_sub, hψA,
    hψ1 u₁_gen v₁_gen u₁ v₁ hu₁_ev hv₁_ev,
    hψ1 u₂_gen v₂_gen u₂ v₂ hu₂_ev hv₂_ev,
    hψ1 u₁_gen v₂_gen u₁ v₂ hu₁_ev hv₂_ev,
    hψ1 u₂_gen v₁_gen u₂ v₁ hu₂_ev hv₁_ev] at h_eval
  exact h_eval

/-! ### 2. $N$-Soliton Gram Determinant in `(x, y)` Coordinates (Equation (7)) -/

/-- Wave-number and phase parameters `(p, q, phi0, psi0)` for the $N$-soliton Gram determinant
solution (eq. (7) of `arXiv:2201.09473v1`): `p_i > 0`, `q_i > 0`, `p_i ≠ q_j` for all `i, j`,
and `phi0, psi0 : Fin N → ℝ` are real phase constants. -/
@[ext]
structure SolitonParams (N : ℕ) where
  /-- Positive soliton wave numbers `p_i > 0`. -/
  p : Fin N → ℝ
  /-- Positive soliton wave numbers `q_i > 0`. -/
  q : Fin N → ℝ
  /-- Real phase constants `ϕ_i^{(0)}`. -/
  phi0 : Fin N → ℝ
  /-- Real phase constants `ψ_i^{(0)}`. -/
  psi0 : Fin N → ℝ
  /-- Positivity `0 < p_i`. -/
  p_pos : ∀ i, 0 < p i
  /-- Positivity `0 < q_i`. -/
  q_pos : ∀ i, 0 < q i
  /-- Non-resonance `p_i ≠ q_j` so `p_i - q_j ≠ 0` in the Cauchy kernel. -/
  p_ne_q : ∀ i j, p i ≠ q j

/-- Exponential factor `ϕ_i(n, x, y) = p_i^n e^{p_i x - p_i⁻¹ y + ϕ_i^{(0)}}` in eq. (7). -/
noncomputable def solitonPhi {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (i : Fin N) : ℝ :=
  (P.p i) ^ n * Real.exp (P.p i * x - (P.p i)⁻¹ * y + P.phi0 i)

/-- Exponential factor `ψ_i(n, x, y) = q_i^{-n} e^{-q_i x + q_i⁻¹ y + ψ_i^{(0)}}` in eq. (7). -/
noncomputable def solitonPsi {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (i : Fin N) : ℝ :=
  (P.q i) ^ (-n) * Real.exp (-P.q i * x + (P.q i)⁻¹ * y + P.psi0 i)

theorem solitonPhi_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (i : Fin N) :
    solitonPhi P n x y i =
      (P.p i) ^ n * Real.exp (P.p i * x - (P.p i)⁻¹ * y + P.phi0 i) := by rfl

theorem solitonPsi_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (i : Fin N) :
    solitonPsi P n x y i =
      (P.q i) ^ (-n) * Real.exp (-P.q i * x + (P.q i)⁻¹ * y + P.psi0 i) := by rfl

theorem solitonPhi_pos {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (i : Fin N) :
    0 < solitonPhi P n x y i :=
  mul_pos (zpow_pos (P.p_pos i) n) (Real.exp_pos _)

theorem solitonPsi_pos {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (i : Fin N) :
    0 < solitonPsi P n x y i :=
  mul_pos (zpow_pos (P.q_pos i) (-n)) (Real.exp_pos _)

/-- Product identity
`ϕ_j ψ_j = e^{(p_j - q_j) x + n (log p_j - log q_j) - (p_j⁻¹ - q_j⁻¹) y + ϕ_j^{(0)} + ψ_j^{(0)}}`
(first three lines of eq. (14), `main.tex` L193–L196). -/
theorem solitonPhi_mul_solitonPsi {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) (j : Fin N) :
    solitonPhi P n x y j * solitonPsi P n x y j =
      Real.exp ((P.p j - P.q j) * x + (n : ℝ) * (Real.log (P.p j) - Real.log (P.q j)) -
        ((P.p j)⁻¹ - (P.q j)⁻¹) * y + P.phi0 j + P.psi0 j) := by
  have hp_zpow : (P.p j) ^ n = Real.exp ((n : ℝ) * Real.log (P.p j)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (P.p_pos j), mul_comm]
  have hq_zpow : (P.q j) ^ (-n) = Real.exp (-(n : ℝ) * Real.log (P.q j)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (P.q_pos j)]
    push_cast
    ring_nf
  rw [solitonPhi_def, solitonPsi_def, hp_zpow, hq_zpow,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- First Gram matrix `(δ_{ij} + ϕ_i ψ_j / (p_i - q_j))_{1 ≤ i, j ≤ N}` in eq. (7). -/
noncomputable def gramMatrixSym {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) + solitonPhi P n x y i * solitonPsi P n x y j / (P.p i - P.q j)

/-- Column-factored Gram matrix `(δ_{ij} + ϕ_j ψ_j / (p_i - q_j))_{1 ≤ i, j ≤ N}` in eq. (7). -/
noncomputable def gramMatrixCol {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) + solitonPhi P n x y j * solitonPsi P n x y j / (P.p i - P.q j)

theorem gramMatrixSym_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    gramMatrixSym P n x y = Matrix.of fun i j ↦
      (if i = j then 1 else 0) + solitonPhi P n x y i * solitonPsi P n x y j / (P.p i - P.q j) := by
  rfl

theorem gramMatrixCol_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    gramMatrixCol P n x y = Matrix.of fun i j ↦
      (if i = j then 1 else 0) + solitonPhi P n x y j * solitonPsi P n x y j / (P.p i - P.q j) := by
  rfl

/-- $N$-soliton `τ`-function `τ_n(x, y) = det (gramMatrixSym P n x y)` (eq. (7)). -/
noncomputable def gramTau {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) : ℝ :=
  (gramMatrixSym P n x y).det

theorem gramTau_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    gramTau P n x y = (gramMatrixSym P n x y).det := by rfl

/-- **Diagonal conjugation identity for the Gram matrix** (lines 2–4 of eq. (7), `main.tex`
L136–L142):
`det (δ_{ij} + ϕ_i ψ_j / (p_i - q_j)) = det (δ_{ij} + ϕ_j ψ_j / (p_i - q_j))`. -/
theorem det_gramMatrixSym_eq_det_gramMatrixCol {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    (gramMatrixSym P n x y).det = (gramMatrixCol P n x y).det := by
  let D : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (solitonPhi P n x y)
  let Dinv : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal (fun i ↦ (solitonPhi P n x y i)⁻¹)
  have hphi_ne : ∀ i, solitonPhi P n x y i ≠ 0 := fun i ↦ (solitonPhi_pos P n x y i).ne'
  have hconj : Dinv * gramMatrixSym P n x y * D = gramMatrixCol P n x y := by
    ext i j
    rw [Matrix.mul_assoc]
    simp only [D, Dinv, diagonal_mul, mul_diagonal, gramMatrixSym, gramMatrixCol, of_apply]
    have hi : solitonPhi P n x y i ≠ 0 := hphi_ne i
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      field_simp
    · simp only [hij, ↓reduceIte, zero_add]
      field_simp
  rw [← hconj, det_mul, det_mul, det_diagonal, det_diagonal]
  have hprod :
      (∏ i : Fin N, (solitonPhi P n x y i)⁻¹) * (∏ i : Fin N, solitonPhi P n x y i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hphi_ne i)
  calc
    (gramMatrixSym P n x y).det
        = ((∏ i : Fin N, (solitonPhi P n x y i)⁻¹) * (∏ i : Fin N, solitonPhi P n x y i)) *
            (gramMatrixSym P n x y).det := by rw [hprod, one_mul]
    _ = (∏ i : Fin N, (solitonPhi P n x y i)⁻¹) * (gramMatrixSym P n x y).det *
          (∏ i : Fin N, solitonPhi P n x y i) := by ring

theorem gramTau_eq_det_gramMatrixCol {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    gramTau P n x y = (gramMatrixCol P n x y).det := by
  rw [gramTau_def, det_gramMatrixSym_eq_det_gramMatrixCol]

/-- Every entry of `gramMatrixSym P n` is `C^∞` on `ℝ²`, hence `gramTau P n` is `Smooth2D`. -/
theorem smooth2D_gramTau {N : ℕ} (P : SolitonParams N) (n : ℤ) :
    Smooth2D (gramTau P n) := by
  rw [smooth2D_iff]
  have heq : Function.uncurry (gramTau P n) =
      fun z : ℝ × ℝ ↦ ∑ σ : Equiv.Perm (Fin N),
        Equiv.Perm.sign σ • ∏ i : Fin N, gramMatrixSym P n z.1 z.2 (σ i) i := by
    ext ⟨x, y⟩
    simp [gramTau_def, Matrix.det_apply]
  rw [heq]
  refine ContDiff.sum fun σ _ ↦ ?_
  have hentry : ∀ i : Fin N, ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ gramMatrixSym P n z.1 z.2 (σ i) i) := by
    intro i
    simp only [gramMatrixSym, of_apply]
    have hphi : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ solitonPhi P n z.1 z.2 (σ i)) := by
      simp only [solitonPhi]
      refine contDiff_const.mul (ContDiff.exp ?_)
      exact ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)).add
        contDiff_const
    have hpsi : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ solitonPsi P n z.1 z.2 i) := by
      simp only [solitonPsi]
      refine contDiff_const.mul (ContDiff.exp ?_)
      exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add
        contDiff_const
    exact contDiff_const.add ((hphi.mul hpsi).div_const (P.p (σ i) - P.q i))
  have hprod_cd : ∀ s : Finset (Fin N),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ ∏ i ∈ s, gramMatrixSym P n z.1 z.2 (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hentry a).mul ih
  exact (hprod_cd Finset.univ).const_smul (Equiv.Perm.sign σ)

private lemma hasDerivAt_gramMatrixSym_x {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ)
    (i j : Fin N) :
    HasDerivAt (fun x' ↦ gramMatrixSym P n x' y i j)
      (solitonPhi P n x y i * solitonPsi P n x y j) x := by
  have hsub_ne : P.p i - P.q j ≠ 0 := sub_ne_zero.mpr (P.p_ne_q i j)
  have hphi_d : HasDerivAt (fun x' ↦ solitonPhi P n x' y i)
      (P.p i * solitonPhi P n x y i) x := by
    simp only [solitonPhi]
    have hlin : HasDerivAt (fun x' ↦ P.p i * x' - (P.p i)⁻¹ * y + P.phi0 i) (P.p i) x := by
      have h1 : HasDerivAt (fun x' ↦ P.p i * x') (P.p i * 1) x :=
        (hasDerivAt_id x).const_mul (P.p i)
      rw [mul_one] at h1
      exact (h1.sub_const ((P.p i)⁻¹ * y)).add_const (P.phi0 i)
    have hexp := hlin.exp.const_mul ((P.p i) ^ n)
    convert hexp using 1
    ring
  have hpsi_d : HasDerivAt (fun x' ↦ solitonPsi P n x' y j)
      (-P.q j * solitonPsi P n x y j) x := by
    simp only [solitonPsi]
    have hlin : HasDerivAt (fun x' ↦ -P.q j * x' + (P.q j)⁻¹ * y + P.psi0 j) (-P.q j) x := by
      have h1 : HasDerivAt (fun x' ↦ -P.q j * x') (-P.q j * 1) x :=
        (hasDerivAt_id x).const_mul (-P.q j)
      rw [mul_one] at h1
      exact (h1.add_const ((P.q j)⁻¹ * y)).add_const (P.psi0 j)
    have hexp := hlin.exp.const_mul ((P.q j) ^ (-n))
    convert hexp using 1
    ring
  have hprod := (hphi_d.mul hpsi_d).div_const (P.p i - P.q j)
  have h0 := (hasDerivAt_const x (if i = j then (1 : ℝ) else 0)).add hprod
  simp only [gramMatrixSym, of_apply]
  convert h0 using 1
  field_simp
  ring

private lemma hasDerivAt_gramMatrixSym_y {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ)
    (i j : Fin N) :
    HasDerivAt (fun y' ↦ gramMatrixSym P n x y' i j)
      ((P.p i)⁻¹ * solitonPhi P n x y i * ((P.q j)⁻¹ * solitonPsi P n x y j)) y := by
  have hsub_ne : P.p i - P.q j ≠ 0 := sub_ne_zero.mpr (P.p_ne_q i j)
  have hpi_ne : P.p i ≠ 0 := (P.p_pos i).ne'
  have hqj_ne : P.q j ≠ 0 := (P.q_pos j).ne'
  have hphi_d : HasDerivAt (fun y' ↦ solitonPhi P n x y' i)
      (-(P.p i)⁻¹ * solitonPhi P n x y i) y := by
    simp only [solitonPhi]
    have hlin : HasDerivAt (fun y' ↦ P.p i * x - (P.p i)⁻¹ * y' + P.phi0 i) (-(P.p i)⁻¹) y := by
      have h1 : HasDerivAt (fun y' ↦ (P.p i)⁻¹ * y') ((P.p i)⁻¹ * 1) y :=
        (hasDerivAt_id y).const_mul (P.p i)⁻¹
      rw [mul_one] at h1
      have h2 := (hasDerivAt_const y (P.p i * x)).sub h1
      rw [zero_sub] at h2
      exact h2.add_const (P.phi0 i)
    have hexp := hlin.exp.const_mul ((P.p i) ^ n)
    convert hexp using 1
    ring
  have hpsi_d : HasDerivAt (fun y' ↦ solitonPsi P n x y' j)
      ((P.q j)⁻¹ * solitonPsi P n x y j) y := by
    simp only [solitonPsi]
    have hlin : HasDerivAt (fun y' ↦ -P.q j * x + (P.q j)⁻¹ * y' + P.psi0 j) ((P.q j)⁻¹) y := by
      have h1 : HasDerivAt (fun y' ↦ (P.q j)⁻¹ * y') ((P.q j)⁻¹ * 1) y :=
        (hasDerivAt_id y).const_mul (P.q j)⁻¹
      rw [mul_one] at h1
      exact (h1.const_add (-P.q j * x)).add_const (P.psi0 j)
    have hexp := hlin.exp.const_mul ((P.q j) ^ (-n))
    convert hexp using 1
    ring
  have hprod := (hphi_d.mul hpsi_d).div_const (P.p i - P.q j)
  have h0 := (hasDerivAt_const y (if i = j then (1 : ℝ) else 0)).add hprod
  simp only [gramMatrixSym, of_apply]
  convert h0 using 1
  field_simp
  ring

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_det_curve {N : ℕ} {M : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {M' : Matrix (Fin N) (Fin N) ℝ} {t₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀) :
    HasDerivAt (fun t ↦ (M t).det) (Matrix.trace ((M t₀).adjugate * M')) t₀ := by
  let rowsToMatrix : (Fin N → Fin N → ℝ) →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun A : Fin N → Fin N → ℝ ↦ A)).matrixOf }
  let D : ℝ →L[ℝ] Fin N → Fin N → ℝ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      (ContinuousLinearMap.id ℝ ℝ).smulRight (M' i j)
  have hrowsF : HasFDerivAt (fun t i j ↦ M t i j) D t₀ := by
    apply hasFDerivAt_pi.mpr
    intro i
    apply hasFDerivAt_pi.mpr
    intro j
    exact (hM i j).hasFDerivAt
  have hmatrixF := rowsToMatrix.hasFDerivAt.comp t₀ hrowsF
  have hdetF := (Matrix.differentiable_det (rowsToMatrix (fun i j ↦ M t₀ i j))).hasFDerivAt.comp
    t₀ hmatrixF
  have hfun : ((Matrix.det : Matrix (Fin N) (Fin N) ℝ → ℝ) ∘ rowsToMatrix ∘
      fun t i j ↦ M t i j) = fun t ↦ (M t).det := by
    ext t
    simp only [Function.comp_apply]
    congr 1
  rw [hfun] at hdetF
  have hderiv := hdetF.hasDerivAt
  have hval : ((fderiv ℝ Matrix.det (rowsToMatrix (fun i j ↦ M t₀ i j))).comp
      (rowsToMatrix.comp D)) 1 = Matrix.trace ((M t₀).adjugate * M') := by
    simp only [ContinuousLinearMap.comp_apply]
    have hrm0 : rowsToMatrix (fun i j ↦ M t₀ i j) = M t₀ := by
      ext i j
      simp [rowsToMatrix]
    have hD1 : rowsToMatrix (D 1) = M' := by
      ext i j
      simp [rowsToMatrix, D]
    rw [hrm0, hD1, Matrix.fderiv_det_apply_adjugate]
  exact hval ▸ hderiv

private lemma trace_mul_vecMulVec {N : ℕ} (M0 : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ) :
    Matrix.trace (M0 * vecMulVec a b) = dotProduct b (M0 *ᵥ a) := by
  rw [Matrix.trace]
  have hentry : ∀ i : Fin N, (M0 * vecMulVec a b).diag i = ∑ j : Fin N, M0 i j * (a j * b i) := by
    intro i
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vecMulVec_apply]
  simp only [hentry, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Shift-by-`+1` rank-1 identity on `gramTau`:
`τ_{n+1} = det(M_n + (ϕ_i)(q_j⁻¹ ψ_j)ᵀ)` from `p_i / (p_i - q_j) = 1 + q_j / (p_i - q_j)`. -/
private lemma gramTau_shift_add_one {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    gramTau P (n + 1) x y =
      (gramMatrixSym P n x y +
        vecMulVec (solitonPhi P n x y)
          (fun j ↦ (P.q j)⁻¹ * solitonPsi P n x y j)).det := by
  rw [gramTau_def]
  congr 1
  ext i j
  simp only [gramMatrixSym, of_apply, Matrix.add_apply, vecMulVec_apply]
  have hp_ne : P.p i ≠ 0 := (P.p_pos i).ne'
  have hq_ne : P.q j ≠ 0 := (P.q_pos j).ne'
  have hpq : P.p i - P.q j ≠ 0 := sub_ne_zero.mpr (P.p_ne_q i j)
  have hphi_s : solitonPhi P (n + 1) x y i = P.p i * solitonPhi P n x y i := by
    simp only [solitonPhi, zpow_add_one₀ hp_ne]
    ring
  have hpsi_s : solitonPsi P (n + 1) x y j = (P.q j)⁻¹ * solitonPsi P n x y j := by
    have hexp : -(n + 1) = -n - 1 := by omega
    simp only [solitonPsi, hexp, zpow_sub_one₀ hq_ne]
    ring
  rw [hphi_s, hpsi_s]
  field_simp
  ring

/-- Shift-by-`-1` rank-1 identity on `gramTau`:
`τ_{n-1} = det(M_n + (-p_i⁻¹ ϕ_i)(ψ_j)ᵀ)` from `q_j / (p_i - q_j) = p_i / (p_i - q_j) - 1`. -/
private lemma gramTau_shift_sub_one {N : ℕ} (P : SolitonParams N) (n : ℤ) (x y : ℝ) :
    gramTau P (n - 1) x y =
      (gramMatrixSym P n x y +
        vecMulVec (fun i ↦ -(P.p i)⁻¹ * solitonPhi P n x y i)
          (solitonPsi P n x y)).det := by
  rw [gramTau_def]
  congr 1
  ext i j
  simp only [gramMatrixSym, of_apply, Matrix.add_apply, vecMulVec_apply]
  have hpi : P.p i ≠ 0 := (P.p_pos i).ne'
  have hqj : P.q j ≠ 0 := (P.q_pos j).ne'
  have hpq : P.p i - P.q j ≠ 0 := sub_ne_zero.mpr (P.p_ne_q i j)
  have hphi_s : solitonPhi P (n - 1) x y i = (P.p i)⁻¹ * solitonPhi P n x y i := by
    simp only [solitonPhi, zpow_sub_one₀ hpi]
    ring
  have hpsi_s : solitonPsi P (n - 1) x y j = P.q j * solitonPsi P n x y j := by
    have hexp : -(n - 1) = -n + 1 := by omega
    simp only [solitonPsi, hexp, zpow_add_one₀ hqj]
    ring
  rw [hphi_s, hpsi_s]
  field_simp
  ring

/-- **Hirota bilinear 2DTL identity for the $N$-soliton Gram determinant** (eqs. (4) & (7)):
for every $N \in \mathbb{N}$ and every `P : SolitonParams N`, `τ_n = gramTau P n` satisfies
`D_x D_y τ_n · τ_n = 2 (τ_{n+1} τ_{n-1} - τ_n²)`. -/
theorem is2DTodaBilinear_gramTau {N : ℕ} (P : SolitonParams N) :
    Is2DTodaBilinear (gramTau P) := by
  rw [is2DTodaBilinear_iff]
  intro n x y
  have hsm : Smooth2D (gramTau P n) := smooth2D_gramTau P n
  rw [hirotaD_one_one_self hsm x y]
  have hpx_fn : ∀ x' y', partialX (gramTau P n) x' y' =
      dotProduct (solitonPsi P n x' y')
        ((gramMatrixSym P n x' y').adjugate *ᵥ solitonPhi P n x' y') := by
    intro x' y'
    have hd := hasDerivAt_det_curve (fun i j ↦ hasDerivAt_gramMatrixSym_x P n x' y' i j)
    rw [partialX_def]
    simp_rw [gramTau_def]
    rw [hd.deriv]
    exact trace_mul_vecMulVec _ _ _
  have hpy_fn : ∀ x' y', partialY (gramTau P n) x' y' =
      dotProduct (fun j ↦ (P.q j)⁻¹ * solitonPsi P n x' y' j)
        ((gramMatrixSym P n x' y').adjugate *ᵥ
          fun i ↦ (P.p i)⁻¹ * solitonPhi P n x' y' i) := by
    intro x' y'
    have hd := hasDerivAt_det_curve (fun i j ↦ hasDerivAt_gramMatrixSym_y P n x' y' i j)
    rw [partialY_def]
    simp_rw [gramTau_def]
    rw [hd.deriv]
    exact trace_mul_vecMulVec _ _ _
  have hpy_det : ∀ x' y', partialY (gramTau P n) x' y' =
      (gramMatrixSym P n x' y' +
        vecMulVec (fun i ↦ (P.p i)⁻¹ * solitonPhi P n x' y' i)
          (fun j ↦ (P.q j)⁻¹ * solitonPsi P n x' y' j)).det -
        gramTau P n x' y' := by
    intro x' y'
    rw [det_add_vecMulVec, gramTau_def, hpy_fn x' y', add_sub_cancel_left]
  let u₁ : ℝ → Fin N → ℝ := fun x' i ↦ solitonPhi P n x' y i
  let v₁ : ℝ → Fin N → ℝ := fun x' j ↦ solitonPsi P n x' y j
  let u₂ : ℝ → Fin N → ℝ := fun x' i ↦ (P.p i)⁻¹ * solitonPhi P n x' y i
  let v₂ : ℝ → Fin N → ℝ := fun x' j ↦ (P.q j)⁻¹ * solitonPsi P n x' y j
  let B : ℝ → Matrix (Fin N) (Fin N) ℝ := fun x' ↦
    gramMatrixSym P n x' y + vecMulVec (u₂ x') (v₂ x')
  have hB_deriv : ∀ i j, HasDerivAt (fun x' ↦ B x' i j)
      (u₁ x i * v₁ x j + u₁ x i * v₂ x j - u₂ x i * v₁ x j) x := by
    intro i j
    have hM := hasDerivAt_gramMatrixSym_x P n x y i j
    have hpi : P.p i ≠ 0 := (P.p_pos i).ne'
    have hqj : P.q j ≠ 0 := (P.q_pos j).ne'
    have hphi_d : HasDerivAt (fun x' ↦ solitonPhi P n x' y i)
        (P.p i * solitonPhi P n x y i) x := by
      simp only [solitonPhi]
      have hlin : HasDerivAt (fun x' ↦ P.p i * x' - (P.p i)⁻¹ * y + P.phi0 i) (P.p i) x := by
        have h1 : HasDerivAt (fun x' ↦ P.p i * x') (P.p i * 1) x :=
          (hasDerivAt_id x).const_mul (P.p i)
        rw [mul_one] at h1
        exact (h1.sub_const ((P.p i)⁻¹ * y)).add_const (P.phi0 i)
      convert hlin.exp.const_mul ((P.p i) ^ n) using 1
      ring
    have hpsi_d : HasDerivAt (fun x' ↦ solitonPsi P n x' y j)
        (-P.q j * solitonPsi P n x y j) x := by
      simp only [solitonPsi]
      have hlin : HasDerivAt (fun x' ↦ -P.q j * x' + (P.q j)⁻¹ * y + P.psi0 j) (-P.q j) x := by
        have h1 : HasDerivAt (fun x' ↦ -P.q j * x') (-P.q j * 1) x :=
          (hasDerivAt_id x).const_mul (-P.q j)
        rw [mul_one] at h1
        exact (h1.add_const ((P.q j)⁻¹ * y)).add_const (P.psi0 j)
      convert hlin.exp.const_mul ((P.q j) ^ (-n)) using 1
      ring
    have hu₂_d : HasDerivAt (fun x' ↦ u₂ x' i) (u₁ x i) x := by
      convert hphi_d.const_mul (P.p i)⁻¹ using 1
      dsimp only [u₁]
      field_simp
    have hv₂_d : HasDerivAt (fun x' ↦ v₂ x' j) (-v₁ x j) x := by
      convert hpsi_d.const_mul (P.q j)⁻¹ using 1
      dsimp only [v₁]
      field_simp
    have huv := hu₂_d.mul hv₂_d
    have hsum := hM.add huv
    dsimp only [B, Matrix.add_apply, vecMulVec_apply]
    convert hsum using 1
    dsimp only [u₁, v₁, u₂, v₂]
    ring
  have hdetB_deriv := hasDerivAt_det_curve hB_deriv
  have htau_x : HasDerivAt (fun x' ↦ gramTau P n x' y) (partialX (gramTau P n) x y) x :=
    hsm.hasDerivAt_x x y
  have hpxy_eq : partialXY (gramTau P n) x y =
      Matrix.trace ((B x).adjugate *
        (vecMulVec (u₁ x) (v₁ x) + vecMulVec (u₁ x) (v₂ x) - vecMulVec (u₂ x) (v₁ x))) -
        partialX (gramTau P n) x y := by
    rw [partialXY_def, partialX_def]
    have hfn : (fun x' ↦ partialY (gramTau P n) x' y) =
        fun x' ↦ (B x').det - gramTau P n x' y := by
      ext x'
      exact hpy_det x' y
    rw [hfn]
    have hsub := hdetB_deriv.sub htau_x
    have hd : deriv (fun x' ↦ (B x').det - gramTau P n x' y) x = _ := hsub.deriv
    rw [hd]
    congr 2
  have htr : Matrix.trace ((B x).adjugate *
      (vecMulVec (u₁ x) (v₁ x) + vecMulVec (u₁ x) (v₂ x) - vecMulVec (u₂ x) (v₁ x))) =
      dotProduct (v₁ x) ((B x).adjugate *ᵥ u₁ x) +
        dotProduct (v₂ x) ((B x).adjugate *ᵥ u₁ x) -
        dotProduct (v₁ x) ((B x).adjugate *ᵥ u₂ x) := by
    rw [Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      trace_mul_vecMulVec, trace_mul_vecMulVec, trace_mul_vecMulVec]
  let M := gramMatrixSym P n x y
  have hterm2 : dotProduct (v₂ x) ((B x).adjugate *ᵥ u₁ x) =
      dotProduct (v₂ x) (M.adjugate *ᵥ u₁ x) := by
    have h1 := det_add_vecMulVec (B x) (u₁ x) (v₂ x)
    have h2 : B x + vecMulVec (u₁ x) (v₂ x) = M + vecMulVec (u₁ x + u₂ x) (v₂ x) := by
      ext i j
      simp [B, M, vecMulVec_apply]
      ring
    rw [h2, det_add_vecMulVec M (u₁ x + u₂ x) (v₂ x),
      show B x = M + vecMulVec (u₂ x) (v₂ x) from rfl,
      det_add_vecMulVec M (u₂ x) (v₂ x)] at h1
    have hlin : dotProduct (v₂ x) (M.adjugate *ᵥ (u₁ x + u₂ x)) =
        dotProduct (v₂ x) (M.adjugate *ᵥ u₁ x) + dotProduct (v₂ x) (M.adjugate *ᵥ u₂ x) := by
      rw [mulVec_add, dotProduct_add]
    linarith
  have hterm3 : dotProduct (v₁ x) ((B x).adjugate *ᵥ u₂ x) =
      dotProduct (v₁ x) (M.adjugate *ᵥ u₂ x) := by
    have h1 := det_add_vecMulVec (B x) (u₂ x) (v₁ x)
    have h2 : B x + vecMulVec (u₂ x) (v₁ x) = M + vecMulVec (u₂ x) (v₂ x + v₁ x) := by
      ext i j
      simp [B, M, vecMulVec_apply]
      ring
    rw [h2, det_add_vecMulVec M (u₂ x) (v₂ x + v₁ x),
      show B x = M + vecMulVec (u₂ x) (v₂ x) from rfl,
      det_add_vecMulVec M (u₂ x) (v₂ x)] at h1
    have hlin : dotProduct (v₂ x + v₁ x) (M.adjugate *ᵥ u₂ x) =
        dotProduct (v₂ x) (M.adjugate *ᵥ u₂ x) + dotProduct (v₁ x) (M.adjugate *ᵥ u₂ x) := by
      rw [add_dotProduct]
    linarith
  have hterm1 : dotProduct (v₁ x) ((B x).adjugate *ᵥ u₁ x) =
      (M + vecMulVec (u₁ x) (v₁ x) + vecMulVec (u₂ x) (v₂ x)).det -
        (M + vecMulVec (u₂ x) (v₂ x)).det := by
    have h1 := det_add_vecMulVec (B x) (u₁ x) (v₁ x)
    have h2 : B x + vecMulVec (u₁ x) (v₁ x) =
        M + vecMulVec (u₁ x) (v₁ x) + vecMulVec (u₂ x) (v₂ x) := by
      ext i j
      simp [B, M, add_right_comm]
    rw [h2] at h1
    dsimp only [B] at h1
    linarith
  have hjac := det_rankTwo_jacobi M (u₁ x) (u₂ x) (v₁ x) (v₂ x)
  have hM_det : M.det = gramTau P n x y := rfl
  have h_u1v1 : (M + vecMulVec (u₁ x) (v₁ x)).det =
      gramTau P n x y + partialX (gramTau P n) x y := by
    rw [det_add_vecMulVec, hM_det, hpx_fn x y]
  have h_u2v2 : (M + vecMulVec (u₂ x) (v₂ x)).det =
      gramTau P n x y + partialY (gramTau P n) x y := by
    rw [det_add_vecMulVec, hM_det, hpy_fn x y]
  have h_u1v2 : gramTau P (n + 1) x y =
      gramTau P n x y + dotProduct (v₂ x) (M.adjugate *ᵥ u₁ x) := by
    rw [gramTau_shift_add_one P n x y, det_add_vecMulVec, hM_det]
  have h_u2v1 : gramTau P (n - 1) x y =
      gramTau P n x y - dotProduct (v₁ x) (M.adjugate *ᵥ u₂ x) := by
    rw [gramTau_shift_sub_one P n x y]
    have hdet := det_add_vecMulVec M (-u₂ x) (v₁ x)
    have hm : M + vecMulVec (fun i ↦ -(P.p i)⁻¹ * solitonPhi P n x y i) (v₁ x) =
        M + vecMulVec (-u₂ x) (v₁ x) := by
      ext i j
      simp [u₂, vecMulVec_apply]
    rw [hm, hdet, mulVec_neg, dotProduct_neg, hM_det]
    ring
  have h_cross1 : (M + vecMulVec (u₁ x) (v₂ x)).det =
      gramTau P n x y + dotProduct (v₂ x) (M.adjugate *ᵥ u₁ x) := by
    rw [det_add_vecMulVec, hM_det]
  have h_cross2 : (M + vecMulVec (u₂ x) (v₁ x)).det =
      gramTau P n x y + dotProduct (v₁ x) (M.adjugate *ᵥ u₂ x) := by
    rw [det_add_vecMulVec, hM_det]
  rw [hpxy_eq, htr, hterm1, hterm2, hterm3]
  rw [hM_det, h_u1v1, h_u2v2, h_cross1, h_cross2] at hjac
  rw [h_u1v2, h_u2v1, h_u2v2]
  linear_combination 2 * hjac

/-! ### 3. Global Strict Positivity of `gramTau` and Nonlinear 2DTL Soliton Theorem -/

/-- Ordered Cauchy wave-number condition ensuring every principal minor of `((p_i - q_j)⁻¹)` is
strictly positive (`1 ≤ gramTau P n x y` globally): `p` is strictly increasing, `q` is strictly
decreasing, and `q_j < p_i` for all `i, j`. -/
def SolitonParams.OrderedWaveNumbers {N : ℕ} (P : SolitonParams N) : Prop :=
  StrictMono P.p ∧ StrictAnti P.q ∧ ∀ i j, P.q j < P.p i

@[simp]
theorem SolitonParams.orderedWaveNumbers_iff {N : ℕ} (P : SolitonParams N) :
    P.OrderedWaveNumbers ↔ StrictMono P.p ∧ StrictAnti P.q ∧ ∀ i j, P.q j < P.p i := by rfl

private lemma principalMinor_cauchySubMatrix_pos {N : ℕ} {p q : Fin N → ℝ}
    (hp : StrictMono p) (hq : StrictAnti q) (hpq : ∀ i j, q j < p i)
    (s : Finset (Fin N)) :
    0 < (Matrix.cauchySubMatrix p q).principalMinor s := by
  rw [Matrix.principalMinor_def]
  let e : Fin s.card ≃o s := s.orderIsoOfFin rfl
  have hsub : (Matrix.cauchySubMatrix p q).submatrix (Subtype.val : s → Fin N) Subtype.val =
      Matrix.reindex e.toEquiv e.toEquiv
        (Matrix.cauchySubMatrix (fun k : Fin s.card ↦ p (e k).1)
          (fun l : Fin s.card ↦ q (e l).1)) := by
    ext i j
    simp [Matrix.reindex_apply, Matrix.cauchySubMatrix_apply]
  rw [hsub, Matrix.det_reindex_self]
  have hden_pos : ∀ k l : Fin s.card, 0 < p (e k).1 - q (e l).1 :=
    fun k l ↦ sub_pos.mpr (hpq (e k).1 (e l).1)
  have hne : ∀ k l : Fin s.card, p (e k).1 - q (e l).1 ≠ 0 :=
    fun k l ↦ (hden_pos k l).ne'
  rw [Matrix.det_cauchySubMatrix hne]
  refine div_pos ?_ ?_
  · refine Finset.prod_pos fun k _ ↦ Finset.prod_pos fun l hkl ↦ ?_
    have hlt : k < l := Finset.mem_Ioi.mp hkl
    have he_lt : (e k).1 < (e l).1 := e.strictMono hlt
    exact mul_pos (sub_pos.mpr (hp he_lt)) (sub_pos.mpr (hq he_lt))
  · exact Finset.prod_pos fun k _ ↦ Finset.prod_pos fun l _ ↦ hden_pos k l

/-- Global lower bound `1 ≤ gramTau P n x y` for ordered soliton wave numbers (`StrictMono P.p`,
`StrictAnti P.q`, and `∀ i j, P.q j < P.p i`). -/
theorem gramTau_ge_one_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (n : ℤ) (x y : ℝ) :
    1 ≤ gramTau P n x y := by
  rcases hord with ⟨hp, hq, hpq⟩
  rw [gramTau_eq_det_gramMatrixCol]
  let w : Fin N → ℝ := fun j ↦ solitonPhi P n x y j * solitonPsi P n x y j
  have hw_pos : ∀ j, 0 < w j :=
    fun j ↦ mul_pos (solitonPhi_pos P n x y j) (solitonPsi_pos P n x y j)
  let A : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ w j * Matrix.cauchySubMatrix P.p P.q i j
  have hcol_eq : gramMatrixCol P n x y = A + Matrix.diagonal (fun _ : Fin N ↦ (1 : ℝ)) := by
    ext i j
    simp [gramMatrixCol, A, w, Matrix.cauchySubMatrix_apply, Matrix.one_apply, div_eq_mul_inv,
      add_comm]
  rw [hcol_eq, Matrix.det_add_diagonal_eq_sum_principalMinor]
  have hterm_nonneg : ∀ s : Finset (Fin N),
      0 ≤ (∏ i ∈ sᶜ, (1 : ℝ)) * A.principalMinor s := by
    intro s
    rw [Finset.prod_const_one, one_mul]
    have hAT : Aᵀ = Matrix.of fun j i ↦ w j * (Matrix.cauchySubMatrix P.p P.q)ᵀ j i := by
      ext j i
      simp [A]
    rw [← Matrix.principalMinor_transpose, hAT, Matrix.principalMinor_mul_column,
      Matrix.principalMinor_transpose]
    exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hw_pos j).le)
      (principalMinor_cauchySubMatrix_pos hp hq hpq s).le
  have hempty : (∏ i ∈ (∅ : Finset (Fin N))ᶜ, (1 : ℝ)) * A.principalMinor ∅ = 1 := by
    rw [Finset.prod_const_one, Matrix.principalMinor_empty, mul_one]
  calc
    (1 : ℝ) = (∏ i ∈ (∅ : Finset (Fin N))ᶜ, (1 : ℝ)) * A.principalMinor ∅ := hempty.symm
    _ ≤ ∑ s : Finset (Fin N), (∏ i ∈ sᶜ, (1 : ℝ)) * A.principalMinor s :=
        Finset.single_le_sum (fun s _ ↦ hterm_nonneg s) (Finset.mem_univ ∅)

/-- Global strict positivity `0 < gramTau P n x y` for ordered soliton wave numbers. -/
theorem gramTau_pos_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (n : ℤ) (x y : ℝ) :
    0 < gramTau P n x y :=
  lt_of_lt_of_le zero_lt_one (gramTau_ge_one_of_orderedWaveNumbers hord n x y)

/-- **Main 2DTL $N$-soliton solution theorem in `(x, y)` coordinates** (eq. (7),
): whenever `gramTau P` is everywhere positive on `ℤ × ℝ × ℝ`, the potential
`V_n(x, y) = ∂²/(∂x ∂y) log τ_n(x, y)` satisfies both `V_n = τ_{n+1} τ_{n-1} / τ_n² - 1` and the
2DTL equation (1). -/
theorem is2DTodaV_gramSoliton {N : ℕ} (P : SolitonParams N)
    (hpos : ∀ n x y, 0 < gramTau P n x y) :
    (∀ n x y, todaPotentialFromTau (gramTau P) n x y =
        gramTau P (n + 1) x y * gramTau P (n - 1) x y / (gramTau P n x y) ^ 2 - 1) ∧
      Is2DTodaV (todaPotentialFromTau (gramTau P)) :=
  is2DTodaV_and_potential_eq_of_bilinear (smooth2D_gramTau P) hpos (is2DTodaBilinear_gramTau P)

/-- Unconditional 2DTL $N$-soliton solution theorem on `OrderedWaveNumbers` parameter families. -/
theorem is2DTodaV_gramSoliton_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) :
    (∀ n x y, todaPotentialFromTau (gramTau P) n x y =
        gramTau P (n + 1) x y * gramTau P (n - 1) x y / (gramTau P n x y) ^ 2 - 1) ∧
      Is2DTodaV (todaPotentialFromTau (gramTau P)) :=
  is2DTodaV_gramSoliton P (gramTau_pos_of_orderedWaveNumbers hord)

/-! ### 4. $N$-Soliton Gram Determinant in `(t, s)` Wave Coordinates (Equation (22)) -/

/-- Wave-coordinate exponential factor
`ϕ_i(n, t, s) = p_i^n e^{\frac{1}{2}(p_i - p_i⁻¹) t + \frac{1}{2}(p_i + p_i⁻¹) s + ϕ_i^{(0)}}`
in eq. (22) (, `main.tex` L252–L253). -/
noncomputable def solitonWavePhi {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) (i : Fin N) : ℝ :=
  (P.p i) ^ n * Real.exp ((1 / 2) * (P.p i - (P.p i)⁻¹) * t +
    (1 / 2) * (P.p i + (P.p i)⁻¹) * s + P.phi0 i)

/-- Wave-coordinate exponential factor
`ψ_i(n, t, s) = q_i^{-n} e^{-\frac{1}{2}(q_i - q_i⁻¹) t - \frac{1}{2}(q_i + q_i⁻¹) s + ψ_i^{(0)}}`
in eq. (22) (, `main.tex` L254–L255). -/
noncomputable def solitonWavePsi {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) (i : Fin N) : ℝ :=
  (P.q i) ^ (-n) * Real.exp (-(1 / 2) * (P.q i - (P.q i)⁻¹) * t -
    (1 / 2) * (P.q i + (P.q i)⁻¹) * s + P.psi0 i)

theorem solitonWavePhi_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) (i : Fin N) :
    solitonWavePhi P n t s i =
      (P.p i) ^ n * Real.exp ((1 / 2) * (P.p i - (P.p i)⁻¹) * t +
        (1 / 2) * (P.p i + (P.p i)⁻¹) * s + P.phi0 i) := by rfl

theorem solitonWavePsi_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) (i : Fin N) :
    solitonWavePsi P n t s i =
      (P.q i) ^ (-n) * Real.exp (-(1 / 2) * (P.q i - (P.q i)⁻¹) * t -
        (1 / 2) * (P.q i + (P.q i)⁻¹) * s + P.psi0 i) := by rfl

/-- `solitonWavePhi` coincides with the `(t, s)` light-cone pullback of `solitonPhi`. -/
theorem solitonWavePhi_eq_pullback {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) (i : Fin N) :
    solitonWavePhi P n t s i = solitonPhi P n (lightConeX t s) (lightConeY t s) i := by
  rw [solitonWavePhi_def, solitonPhi_def, lightConeX_def, lightConeY_def]
  congr 2
  ring

/-- `solitonWavePsi` coincides with the `(t, s)` light-cone pullback of `solitonPsi`. -/
theorem solitonWavePsi_eq_pullback {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) (i : Fin N) :
    solitonWavePsi P n t s i = solitonPsi P n (lightConeX t s) (lightConeY t s) i := by
  rw [solitonWavePsi_def, solitonPsi_def, lightConeX_def, lightConeY_def]
  congr 2
  ring

/-- Product identity in `(t, s)` coordinates (first two lines of eq. (29), `main.tex` L303–L307):
`ϕ_j ψ_j = exp((p_j - p_j⁻¹ - q_j + q_j⁻¹) t / 2 + n (log p_j - log q_j) +`
`(p_j + p_j⁻¹ - q_j - q_j⁻¹) s / 2 + ϕ_j^{(0)} + ψ_j^{(0)})`. -/
theorem solitonWavePhi_mul_solitonWavePsi {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ)
    (j : Fin N) :
    solitonWavePhi P n t s j * solitonWavePsi P n t s j =
      Real.exp ((1 / 2) * (P.p j - (P.p j)⁻¹ - P.q j + (P.q j)⁻¹) * t +
        (n : ℝ) * (Real.log (P.p j) - Real.log (P.q j)) +
        (1 / 2) * (P.p j + (P.p j)⁻¹ - P.q j - (P.q j)⁻¹) * s + P.phi0 j + P.psi0 j) := by
  rw [solitonWavePhi_eq_pullback, solitonWavePsi_eq_pullback, solitonPhi_mul_solitonPsi,
    lightConeX_def, lightConeY_def]
  congr 1
  ring

/-- First Gram matrix `(δ_{ij} + ϕ_i(t,s) ψ_j(t,s) / (p_i - q_j))` in eq. (22). -/
noncomputable def gramWaveMatrixSym {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) +
      solitonWavePhi P n t s i * solitonWavePsi P n t s j / (P.p i - P.q j)

/-- Column-factored Gram matrix `(δ_{ij} + ϕ_j(t,s) ψ_j(t,s) / (p_i - q_j))` in eq. (22). -/
noncomputable def gramWaveMatrixCol {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then 1 else 0) +
      solitonWavePhi P n t s j * solitonWavePsi P n t s j / (P.p i - P.q j)

/-- Wave-coordinate $N$-soliton `τ`-function `τ_n(t, s) = det (gramWaveMatrixSym P n t s)`
(eq. (22)). -/
noncomputable def gramWaveTau {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) : ℝ :=
  (gramWaveMatrixSym P n t s).det

theorem gramWaveTau_def {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) :
    gramWaveTau P n t s = (gramWaveMatrixSym P n t s).det := by rfl

/-- Equality of the two Gram determinant forms in eq. (22) (`main.tex` L248–L251). -/
theorem det_gramWaveMatrixSym_eq_det_gramWaveMatrixCol {N : ℕ} (P : SolitonParams N) (n : ℤ)
    (t s : ℝ) :
    (gramWaveMatrixSym P n t s).det = (gramWaveMatrixCol P n t s).det := by
  have h1 : gramWaveMatrixSym P n t s = gramMatrixSym P n (lightConeX t s) (lightConeY t s) := by
    ext i j
    simp [gramWaveMatrixSym, gramMatrixSym, solitonWavePhi_eq_pullback, solitonWavePsi_eq_pullback]
  have h2 : gramWaveMatrixCol P n t s = gramMatrixCol P n (lightConeX t s) (lightConeY t s) := by
    ext i j
    simp [gramWaveMatrixCol, gramMatrixCol, solitonWavePhi_eq_pullback, solitonWavePsi_eq_pullback]
  rw [h1, h2, det_gramMatrixSym_eq_det_gramMatrixCol]

/-- `gramWaveTau P n` is the pullback of `gramTau P n` along `x = (t + s)/2, y = (t - s)/2`. -/
theorem gramWaveTau_eq_pullback {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) :
    gramWaveTau P n t s = pullbackLightCone (gramTau P n) t s := by
  rw [gramWaveTau_def, pullbackLightCone_def, gramTau_def]
  congr 1
  ext i j
  simp [gramWaveMatrixSym, gramMatrixSym, solitonWavePhi_eq_pullback, solitonWavePsi_eq_pullback]

theorem gramWaveTau_eq_det_gramWaveMatrixCol {N : ℕ} (P : SolitonParams N) (n : ℤ) (t s : ℝ) :
    gramWaveTau P n t s = (gramWaveMatrixCol P n t s).det := by
  rw [gramWaveTau_def, det_gramWaveMatrixSym_eq_det_gramWaveMatrixCol]

theorem smooth2D_gramWaveTau {N : ℕ} (P : SolitonParams N) (n : ℤ) :
    Smooth2D (gramWaveTau P n) := by
  have heq : gramWaveTau P n = pullbackLightCone (gramTau P n) := by
    ext t s
    exact gramWaveTau_eq_pullback P n t s
  rw [heq]
  exact (smooth2D_gramTau P n).pullbackLightCone

theorem gramWaveTau_pos_of_orderedWaveNumbers {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) (n : ℤ) (t s : ℝ) :
    0 < gramWaveTau P n t s := by
  rw [gramWaveTau_eq_pullback, pullbackLightCone_def]
  exact gramTau_pos_of_orderedWaveNumbers hord n (lightConeX t s) (lightConeY t s)

/-- **Main 2DTL $N$-soliton solution theorem in `(t, s)` wave coordinates** (eq. (22),
): whenever `gramTau P` is everywhere positive (for example under
`P.OrderedWaveNumbers`), `gramWaveTau P` satisfies the Hirota bilinear wave 2DTL equation, and
`V_n(t, s) = (∂_t² - ∂_s²) log τ_n(t, s)` satisfies both `V_n = τ_{n+1} τ_{n-1} / τ_n² - 1` and
the `(t, s)`-2DTL equation (19). -/
theorem is2DTodaWaveBilinear_gramWaveTau {N : ℕ} (P : SolitonParams N)
    (hpos : ∀ n x y, 0 < gramTau P n x y) :
    Is2DTodaWaveBilinear (gramWaveTau P) ∧
      (∀ n t s, todaWavePotentialFromTau (gramWaveTau P) n t s =
        gramWaveTau P (n + 1) t s * gramWaveTau P (n - 1) t s /
          (gramWaveTau P n t s) ^ 2 - 1) ∧
      Is2DTodaWaveV (todaWavePotentialFromTau (gramWaveTau P)) := by
  have heq : gramWaveTau P = fun m ↦ pullbackLightCone (gramTau P m) := by
    ext m t s
    exact gramWaveTau_eq_pullback P m t s
  rw [heq]
  exact is2DTodaWaveBilinear_pullbackLightCone (smooth2D_gramTau P) hpos
    (is2DTodaBilinear_gramTau P)

/-- Unconditional `(t, s)`-2DTL $N$-soliton solution theorem on `OrderedWaveNumbers` parameter
families. -/
theorem is2DTodaWaveV_gramWaveSoliton {N : ℕ} {P : SolitonParams N}
    (hord : P.OrderedWaveNumbers) :
    Is2DTodaWaveBilinear (gramWaveTau P) ∧
      (∀ n t s, todaWavePotentialFromTau (gramWaveTau P) n t s =
        gramWaveTau P (n + 1) t s * gramWaveTau P (n - 1) t s /
          (gramWaveTau P n t s) ^ 2 - 1) ∧
      Is2DTodaWaveV (todaWavePotentialFromTau (gramWaveTau P)) :=
  is2DTodaWaveBilinear_gramWaveTau P (gramTau_pos_of_orderedWaveNumbers hord)

end Papers.arxiv_2201_09473
