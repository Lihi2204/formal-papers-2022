module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2202_11131.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# `σ`-Recognizable Twisted Series and Rationality (Section 3.1–3.2)

This module formalizes Section 3.1–3.2 of Masood Aryapoor's *"Rational twisted series"*
(`arXiv:2202.11131`), under standard Lean axioms:

- `SigmaLinearRep`, `sigmaProd`, `IsRep`, and `IsRecognizable` (`L214–220`), together with the
  matrix ring isomorphism
  `matrixEquivSkewFormalPowerSeries : Matrix ι ι (SkewSeries K σ) ≃+* SkewFormalPowerSeries ...`
  and the generating series identity `X (I_m - A T)⁻¹ Y = evalSeries`.
- Stability under the shift operator `shift` (`IsShiftStable`), the right vector subspace
  characterization `isRecognizable_iff_mem_finiteDimensional_stable`, closure under left/right
  `K`-linear combinations, the smallest shift-stable subspace `smallestStableSubspace`, and the
  forward recurrence characterization `isRecognizable_iff_forward_recurrence`.
- The shift product and inverse formulas (`shift_mul`, `shift_inv_of_unit`), noncommutative
  block-matrix inversion (`fromBlocks_isLeftInv_of_schur`, `isRational_entries_inv_one_sub`),
  closure of `σ`-recognizability under multiplication and inversion (`IsRecognizable.mul`,
  `IsRecognizable.inv_of_unit`), and the main equivalence `isRational_iff_isRecognizable`.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131`):
  - Section 3 (`L214–220`): `SigmaLinearRep`, `sigmaProd`, `IsRep`, `IsRecognizable`,
    `evalSeries_eq_inv_one_sub`.
  - Section 3.1 (`L236–295`): `IsShiftStable`, `sigmaLinearRep_of_basis`,
    `stableSubmodule_of_rep`, `isRecognizable_iff_mem_finiteDimensional_stable`,
    `smallestStableSubspace`, `isRecognizable_iff_shift_pow_mem_span`,
    `shift_pow_mem_span_iff_smallestStableSubspace_eq_span`,
    `isRecognizable_iff_smallestStableSubspace_eq_span`,
    `isRecognizable_iff_forward_recurrence`.
  - Section 3.2 (`L299–384`): `shift_mul`, `shift_inv_of_unit`, `isRational_entries_inv_one_sub`,
    `IsRecognizable.mul`, `IsRecognizable.inv_of_unit`, `isRational_iff_isRecognizable`.
-/

public section

namespace Papers.arxiv_2202_11131

open MulOpposite
open scoped Papers.arxiv_2202_11131

section SigmaLinearRepresentations

/-- A `σ`-linear representation `(X, A, Y)` of dimension `m` over `K` (`Section 3`). -/
@[ext]
structure SigmaLinearRep {K : Type*} [Semiring K] (σ : K →+* K) (m : ℕ) where
  /-- Initial row vector `X ∈ K^{1 × m}`. -/
  X : Matrix (Fin 1) (Fin m) K
  /-- Transition matrix `A ∈ K^{m × m}`. -/
  A : Matrix (Fin m) (Fin m) K
  /-- Terminal column vector `Y ∈ K^{m × 1}`. -/
  Y : Matrix (Fin m) (Fin 1) K

/-- The twisted matrix product `A * σ(A) * ⋯ * σ^{n-1}(A)` (`Section 3`). -/
def sigmaProd {K : Type*} [Ring K] (σ : K →+* K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) : ℕ → Matrix (Fin m) (Fin m) K
  | 0 => 1
  | n + 1 => sigmaProd σ A n * A.map (σ^[n])

@[simp]
theorem sigmaProd_zero {K : Type*} [Ring K] (σ : K →+* K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) : sigmaProd σ A 0 = 1 := by
  rfl

@[simp]
theorem sigmaProd_succ {K : Type*} [Ring K] (σ : K →+* K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (n : ℕ) :
    sigmaProd σ A (n + 1) = sigmaProd σ A n * A.map (σ^[n]) := by
  rfl

private lemma matrix_map_one_ringHom {K : Type*} [Semiring K] (σ : K →+* K) {m : ℕ} :
    (1 : Matrix (Fin m) (Fin m) K).map σ = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma matrix_map_mul_ringHom {K : Type*} [Semiring K] (σ : K →+* K) {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) :
    (A * B).map σ = A.map σ * B.map σ := by
  ext i j
  simp [Matrix.mul_apply, map_sum, map_mul]

private lemma ringHom_pow_apply {K : Type*} [Semiring K] (σ : K →+* K) (k : ℕ) (x : K) :
    (σ ^ k) x = (σ^[k]) x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, RingHom.coe_mul, Function.comp_apply, ih, Function.iterate_succ_apply]

/-- Alternative recurrence `sigmaProd σ A (n + 1) = A * (sigmaProd σ A n).map σ`. -/
theorem sigmaProd_succ' {K : Type*} [Ring K] (σ : K →+* K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (n : ℕ) :
    sigmaProd σ A (n + 1) = A * (sigmaProd σ A n).map σ := by
  induction n with
  | zero =>
    rw [sigmaProd_succ, sigmaProd_zero, Function.iterate_zero, Matrix.map_id, one_mul,
      matrix_map_one_ringHom, mul_one]
  | succ n ih =>
    have hmap : A.map (σ^[n + 1]) = (A.map (σ^[n])).map σ := by
      ext i j
      simp only [Matrix.map_apply]
      rw [Function.iterate_succ_apply']
    conv_lhs =>
      rw [sigmaProd_succ, ih, Matrix.mul_assoc, hmap, ← matrix_map_mul_ringHom, ← sigmaProd_succ]

/-- The `n`-th coefficient `X (A σ(A) ⋯ σ^{n-1}(A)) σ^n(Y)` of a `σ`-linear representation. -/
def SigmaLinearRep.evalCoeff {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (n : ℕ) : K :=
  (R.X * sigmaProd σ R.A n * R.Y.map (σ^[n])) 0 0

/-- Unfolding formula for `SigmaLinearRep.evalCoeff`. -/
theorem SigmaLinearRep.evalCoeff_def {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (n : ℕ) :
    R.evalCoeff n = (R.X * sigmaProd σ R.A n * R.Y.map (σ^[n])) 0 0 := by
  rfl

/-- The twisted formal power series represented by `R`. -/
def SigmaLinearRep.evalSeries {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) : SkewSeries K σ :=
  Ring.SkewFormalPowerSeries.ofSeq R.evalCoeff

/-- Unfolding formula for `SigmaLinearRep.evalSeries`. -/
theorem SigmaLinearRep.evalSeries_def {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) :
    R.evalSeries = Ring.SkewFormalPowerSeries.ofSeq R.evalCoeff := by
  rfl

@[simp, grind =]
theorem SigmaLinearRep.coeff_evalSeries {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (n : ℕ) : R.evalSeries.coeff n = R.evalCoeff n := by
  rfl

/-- Predicate saying `R` is a `σ`-linear representation of `f` (`L215–218`). -/
def IsRep {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (f : SkewSeries K σ) : Prop :=
  ∀ n : ℕ, f.coeff n = R.evalCoeff n

/-- Unfolding formula for `IsRep`. -/
theorem isRep_def {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (f : SkewSeries K σ) :
    IsRep R f = ∀ n : ℕ, f.coeff n = R.evalCoeff n := by
  rfl

/-- Characterization of `IsRep`. -/
@[grind =]
theorem isRep_iff {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} :
    IsRep R f ↔ ∀ n : ℕ, f.coeff n = R.evalCoeff n := by
  rfl

/-- `R` represents `f` if and only if `f = R.evalSeries`. -/
theorem isRep_iff_eq_evalSeries {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} :
    IsRep R f ↔ f = R.evalSeries := by
  rw [isRep_iff]
  refine ⟨fun h ↦ Ring.SkewFormalPowerSeries.coeff_injective (funext h), fun h n ↦ ?_⟩
  rw [h, SigmaLinearRep.coeff_evalSeries]

/-- A twisted series `f ∈ K[[T; σ]]` is `σ`-recognizable if it admits a `σ`-linear
representation (`L214`). -/
def IsRecognizable {K : Type*} [Ring K] {σ : K →+* K} (f : SkewSeries K σ) : Prop :=
  ∃ (m : ℕ) (R : SigmaLinearRep σ m), IsRep R f

/-- Unfolding formula for `IsRecognizable`. -/
theorem isRecognizable_def {K : Type*} [Ring K] {σ : K →+* K} (f : SkewSeries K σ) :
    IsRecognizable f = ∃ (m : ℕ) (R : SigmaLinearRep σ m), IsRep R f := by
  rfl

/-- Characterization of `IsRecognizable`. -/
@[grind =]
theorem isRecognizable_iff {K : Type*} [Ring K] {σ : K →+* K} {f : SkewSeries K σ} :
    IsRecognizable f ↔ ∃ (m : ℕ) (R : SigmaLinearRep σ m), IsRep R f := by
  rfl

private lemma iterate_mapMatrix_apply {K : Type*} [Semiring K] {σ : K →+* K}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (A : Matrix ι ι K) :
    ((σ.mapMatrix : Matrix ι ι K →+* Matrix ι ι K)^[n]) A = A.map (σ^[n]) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [← Function.iterate_succ_apply' σ n (A i j)]

/-- Ring isomorphism `M_ι(K[[T; σ]]) ≃+* M_ι(K)[[T; σ]]` (`L317`). -/
def matrixEquivSkewFormalPowerSeries {K : Type*} [Semiring K] {σ : K →+* K}
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι (SkewSeries K σ) ≃+*
      Ring.SkewFormalPowerSeries (Matrix ι ι K) (σ.mapMatrix) where
  toFun M := Ring.SkewFormalPowerSeries.ofSeq fun n ↦ Matrix.of fun i j ↦ (M i j).coeff n
  invFun F := Matrix.of fun i j ↦ Ring.SkewFormalPowerSeries.ofSeq fun n ↦ (F.coeff n) i j
  left_inv M := by ext i j n; simp
  right_inv F := by ext n i j; simp
  map_mul' M N := by
    ext n i j
    simp only [Ring.SkewFormalPowerSeries.coeff_ofSeq, Matrix.of_apply,
      Ring.SkewFormalPowerSeries.coeff_mul, Matrix.sum_apply, Matrix.mul_apply,
      iterate_mapMatrix_apply, Matrix.map_apply, coeff_sum]
    rw [Finset.sum_comm]
  map_add' M N := by ext n i j; simp

@[simp]
theorem coeff_matrixEquivSkewFormalPowerSeries {K : Type*} [Semiring K] {σ : K →+* K}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (SkewSeries K σ)) (n : ℕ)
    (i j : ι) :
    (matrixEquivSkewFormalPowerSeries M).coeff n i j = (M i j).coeff n := by
  rfl

@[simp]
theorem coeff_matrixEquivSkewFormalPowerSeries_symm {K : Type*} [Semiring K] {σ : K →+* K}
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Ring.SkewFormalPowerSeries (Matrix ι ι K) (σ.mapMatrix)) (i j : ι) (n : ℕ) :
    ((matrixEquivSkewFormalPowerSeries.symm F) i j).coeff n = F.coeff n i j := by
  rfl

/-- If every entry of `M` has zero constant term, then `1 - M` is a two-sided unit in
`Matrix ι ι (SkewSeries K σ)`. -/
theorem isUnit_one_sub_matrix_of_coeff_zero {K : Type*} [Ring K] {σ : K →+* K}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (SkewSeries K σ))
    (hM : ∀ i j, (M i j).coeff 0 = 0) :
    IsUnit (1 - M) := by
  let e := matrixEquivSkewFormalPowerSeries (K := K) (σ := σ) (ι := ι)
  have he : (e (1 - M)).coeff 0 = 1 := by
    ext i j
    change (matrixEquivSkewFormalPowerSeries (1 - M)).coeff 0 i j = (1 : Matrix ι ι K) i j
    rw [coeff_matrixEquivSkewFormalPowerSeries, Matrix.sub_apply, Matrix.one_apply,
      Ring.SkewFormalPowerSeries.coeff_sub]
    by_cases hij : i = j
    · subst hij; simp [hM i i]
    · simp [hij, hM i j]
  have hu : IsUnit (e (1 - M)) :=
    Ring.SkewFormalPowerSeries.isUnit_iff_constantCoeff.mpr (by rw [he]; exact isUnit_one)
  simpa [e] using RingHom.isUnit_map e.symm.toRingHom hu

private lemma matrixEquiv_A_mul_X {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) :
    matrixEquivSkewFormalPowerSeries
        (A.map (Ring.SkewFormalPowerSeries.C (σ := σ)) *
          Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X (σ := σ))) =
      (Ring.SkewFormalPowerSeries.C A * Ring.SkewFormalPowerSeries.X :
        Ring.SkewFormalPowerSeries (Matrix (Fin m) (Fin m) K) (σ.mapMatrix)) := by
  ext n i j
  rw [coeff_matrixEquivSkewFormalPowerSeries, Matrix.mul_apply, coeff_sum]
  have hterm : ∀ k : Fin m,
      (A.map (Ring.SkewFormalPowerSeries.C (σ := σ)) i k *
        Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X (σ := σ)) k j).coeff n =
      if k = j then (Ring.SkewFormalPowerSeries.C (σ := σ) (A i j) *
        Ring.SkewFormalPowerSeries.X).coeff n else 0 := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hkj]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Ring.SkewFormalPowerSeries.coeff_C_mul, Ring.SkewFormalPowerSeries.coeff_C_mul,
    Ring.SkewFormalPowerSeries.coeff_X]
  by_cases hn : n = 1
  · subst hn; simp
  · simp [hn]

private lemma C_mul_X_pow_eq_sigmaProd {K : Type*} [Ring K] (σ : K →+* K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (i : ℕ) :
    (Ring.SkewFormalPowerSeries.C A *
        (Ring.SkewFormalPowerSeries.X :
          Ring.SkewFormalPowerSeries (Matrix (Fin m) (Fin m) K) (σ.mapMatrix))) ^ i =
      Ring.SkewFormalPowerSeries.C (sigmaProd σ A i) * Ring.SkewFormalPowerSeries.X ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      (Ring.SkewFormalPowerSeries.C (sigmaProd σ A i) * Ring.SkewFormalPowerSeries.X ^ i) *
          (Ring.SkewFormalPowerSeries.C A * Ring.SkewFormalPowerSeries.X)
          = Ring.SkewFormalPowerSeries.C (sigmaProd σ A i) *
              (Ring.SkewFormalPowerSeries.X ^ i * Ring.SkewFormalPowerSeries.C A) *
              Ring.SkewFormalPowerSeries.X := by simp only [mul_assoc]
      _ = Ring.SkewFormalPowerSeries.C (sigmaProd σ A i) *
            (Ring.SkewFormalPowerSeries.C (((σ.mapMatrix)^[i]) A) *
              Ring.SkewFormalPowerSeries.X ^ i) *
            Ring.SkewFormalPowerSeries.X := by
            rw [Ring.SkewFormalPowerSeries.X_pow_mul_C]
      _ = Ring.SkewFormalPowerSeries.C (sigmaProd σ A (i + 1)) *
            (Ring.SkewFormalPowerSeries.X ^ i * Ring.SkewFormalPowerSeries.X) := by
            rw [iterate_mapMatrix_apply, sigmaProd_succ, map_mul]
            simp only [mul_assoc]

/-- Entries of `(1 - A * T)⁻¹` have `n`-th coefficient equal to `(sigmaProd σ A n) i j`. -/
theorem coeff_inv_one_sub_mul_X {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - A.map Ring.SkewFormalPowerSeries.C * Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X)
    (n : ℕ) (i j : Fin m) :
    ((↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) i j).coeff n = (sigmaProd σ A n) i j := by
  let e := matrixEquivSkewFormalPowerSeries (K := K) (σ := σ) (ι := Fin m)
  let eu : (Ring.SkewFormalPowerSeries (Matrix (Fin m) (Fin m) K) (σ.mapMatrix))ˣ :=
    Units.map e.toMonoidHom u
  let G : Ring.SkewFormalPowerSeries (Matrix (Fin m) (Fin m) K) (σ.mapMatrix) :=
    Ring.SkewFormalPowerSeries.C A * Ring.SkewFormalPowerSeries.X
  have hG0 : G.coeff 0 = 0 := by simp [G]
  have heu : (eu : Ring.SkewFormalPowerSeries (Matrix (Fin m) (Fin m) K) (σ.mapMatrix)) =
      1 - G := by
    change e (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) = 1 - G
    rw [hu, map_sub, map_one, matrixEquiv_A_mul_X]
  have hcoeff := coeff_inv_one_sub hG0 heu n
  have heinv : e (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) = ↑eu⁻¹ := rfl
  rw [← coeff_matrixEquivSkewFormalPowerSeries, heinv, hcoeff]
  simp only [Matrix.sum_apply]
  have hterm : ∀ k : ℕ, ((G ^ k).coeff n) i j = if k = n then (sigmaProd σ A n) i j else 0 := by
    intro k
    rw [C_mul_X_pow_eq_sigmaProd, Ring.SkewFormalPowerSeries.coeff_C_mul,
      Ring.SkewFormalPowerSeries.coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [Ne.symm hkn, hkn]
  simp_rw [hterm]
  simp [Finset.mem_range]

/-- Generating series identity `X (I_m - A T)⁻¹ Y = R.evalSeries` (`L219–220`). -/
theorem evalSeries_eq_inv_one_sub {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) :
    R.X.map Ring.SkewFormalPowerSeries.C * (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) *
        R.Y.map Ring.SkewFormalPowerSeries.C =
      fun _ _ ↦ R.evalSeries := by
  change R.X.map Ring.SkewFormalPowerSeries.C * (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) *
      R.Y.map Ring.SkewFormalPowerSeries.C =
    Matrix.of fun _ _ ↦ R.evalSeries
  refine Matrix.ext fun a b ↦ Ring.SkewFormalPowerSeries.coeff_injective <| funext fun n ↦ ?_
  have ha : a = 0 := Subsingleton.elim a 0
  have hb : b = 0 := Subsingleton.elim b 0
  subst ha hb
  rw [Matrix.of_apply, SigmaLinearRep.coeff_evalSeries, SigmaLinearRep.evalCoeff_def,
    Matrix.mul_apply, coeff_sum]
  simp only [Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_mul_C', coeff_C_mul']
  simp_rw [coeff_inv_one_sub_mul_X R.A hu n]

end SigmaLinearRepresentations

section StabilityAndRightSubspaces

/-- A subset `S ⊆ K[[T; σ]]` is *shift-stable* if `shift f ∈ S` for all `f ∈ S` (`L236`). -/
def IsShiftStable {K : Type*} [Semiring K] {σ : K →+* K} (S : Set (SkewSeries K σ)) : Prop :=
  ∀ f ∈ S, shift f ∈ S

/-- Unfolding formula for `IsShiftStable`. -/
theorem isShiftStable_def {K : Type*} [Semiring K] {σ : K →+* K} (S : Set (SkewSeries K σ)) :
    IsShiftStable S = ∀ f ∈ S, shift f ∈ S := by
  rfl

/-- Characterization of `IsShiftStable`. -/
@[grind =]
theorem isShiftStable_iff {K : Type*} [Semiring K] {σ : K →+* K} {S : Set (SkewSeries K σ)} :
    IsShiftStable S ↔ ∀ f ∈ S, shift f ∈ S := by
  rfl

/-- Proposition `(P)RightStableRecog` (i) (`L239–247`): given a basis `(f₁, …, fₘ)` of a
shift-stable right vector subspace `V` containing `f`, `(F(0), A, Y)` is a `σ`-linear
representation of `f`, where `f = F Y` and `s(F) = F A`. -/
theorem sigmaLinearRep_of_basis {K : Type*} [Ring K] {σ : K →+* K} {m : ℕ}
    {V : Submodule Kᵐᵒᵖ (SkewSeries K σ)} (hV : IsShiftStable (V : Set (SkewSeries K σ)))
    {f : SkewSeries K σ} (hf : f ∈ V) (b : Module.Basis (Fin m) Kᵐᵒᵖ V) :
    IsRep
      { X := Matrix.of fun _ j ↦ (b j).1.coeff 0
        A := Matrix.of fun i j ↦
          (b.repr ⟨shift (b j).1, isShiftStable_iff.mp hV _ (b j).2⟩ i).unop
        Y := Matrix.of fun i _ ↦ (b.repr ⟨f, hf⟩ i).unop }
      f := by
  let X0 : Matrix (Fin 1) (Fin m) K := Matrix.of fun _ j ↦ (b j).1.coeff 0
  let A : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j ↦ (b.repr ⟨shift (b j).1, isShiftStable_iff.mp hV _ (b j).2⟩ i).unop
  let Y : Matrix (Fin m) (Fin 1) K := Matrix.of fun i _ ↦ (b.repr ⟨f, hf⟩ i).unop
  have hb_shift : ∀ j : Fin m,
      shift (b j).1 = ∑ i : Fin m, (b i).1 * Ring.SkewFormalPowerSeries.C (A i j) := by
    intro j
    have hsum := congrArg Subtype.val
      (b.sum_repr ⟨shift (b j).1, isShiftStable_iff.mp hV _ (b j).2⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← op_unop (b.repr _ i), op_smul_def]
    rfl
  have hf_eq : f = ∑ i : Fin m, (b i).1 * Ring.SkewFormalPowerSeries.C (Y i 0) := by
    have hsum := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
    rw [← hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← op_unop (b.repr _ i), op_smul_def]
    rfl
  have hiter : ∀ n : ℕ, (shift^[n]) f =
      ∑ k : Fin m, (b k).1 *
        Ring.SkewFormalPowerSeries.C ((sigmaProd σ A n * Y.map (σ^[n])) k 0) := by
    intro n
    induction n with
    | zero =>
      have hY0 : Y.map (σ^[0]) = Y := by ext i j; simp
      rw [Function.iterate_zero_apply, sigmaProd_zero, hY0, Matrix.one_mul]
      exact hf_eq
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      have hshift_sum : ∀ (s : Finset (Fin m)) (g : Fin m → SkewSeries K σ),
          shift (∑ k ∈ s, g k) = ∑ k ∈ s, shift (g k) := by
        intro s g; classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs => simp [Finset.sum_insert ha, ihs]
      rw [hshift_sum]
      simp_rw [shift_mul_C, hb_shift, Finset.sum_mul, mul_assoc, ← map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [← Finset.mul_sum, ← map_sum]
      congr 2
      rw [sigmaProd_succ', Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, Function.iterate_succ_apply']
  intro n
  change f.coeff n = (X0 * sigmaProd σ A n * Y.map (σ^[n])) 0 0
  rw [← coeff_zero_iterate_shift, hiter n, coeff_sum, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, coeff_mul_C',
    Function.iterate_zero_apply, X0]

/-- Proposition `(P)RightStableRecog` (ii) (`L248`): given a `σ`-linear representation `R` of `f`,
the right vector subspace spanned by the entries of `R.X.map C * (1 - A * T)⁻¹` is
finite-dimensional, shift-stable, and contains `f`. -/
theorem stableSubmodule_of_rep {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsRep R f)
    {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
      1 - R.A.map Ring.SkewFormalPowerSeries.C *
        Matrix.scalar (Fin m) Ring.SkewFormalPowerSeries.X) :
    let F : Matrix (Fin 1) (Fin m) (SkewSeries K σ) :=
      R.X.map Ring.SkewFormalPowerSeries.C * (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ))
    let V : Submodule Kᵐᵒᵖ (SkewSeries K σ) := Submodule.span Kᵐᵒᵖ (Set.range fun j ↦ F 0 j)
    FiniteDimensional Kᵐᵒᵖ V ∧ IsShiftStable (V : Set (SkewSeries K σ)) ∧ f ∈ V := by
  intro F V
  have hF_shift : ∀ j : Fin m, shift (F 0 j) = ∑ k : Fin m, op (R.A k j) • F 0 k := by
    intro j
    ext n
    rw [coeff_shift, coeff_sum]
    simp only [F, Matrix.mul_apply, Matrix.map_apply, coeff_sum, coeff_C_mul']
    simp_rw [coeff_inv_one_sub_mul_X R.A hu (n + 1), sigmaProd_succ, Matrix.mul_apply,
      Matrix.map_apply, op_smul_def, coeff_mul_C', coeff_sum, coeff_C_mul',
      coeff_inv_one_sub_mul_X R.A hu n, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Finset.sum_mul, mul_assoc]
  have hfin : FiniteDimensional Kᵐᵒᵖ V :=
    Module.Finite.span_of_finite Kᵐᵒᵖ (Set.finite_range _)
  have hstable : IsShiftStable (V : Set (SkewSeries K σ)) := by
    intro g hg
    change g ∈ V at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      rw [hF_shift j]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    | zero => rw [shift_zero]; exact V.zero_mem
    | add x y _ _ hx hy => rw [shift_add]; exact V.add_mem hx hy
    | smul a x _ hx => rw [← op_unop a, shift_op_smul]; exact V.smul_mem _ hx
  have hfV : f ∈ V := by
    have heval := evalSeries_eq_inv_one_sub R hu
    have hf_eq : f = (F * R.Y.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ)) 0 0 := by
      rw [isRep_iff_eq_evalSeries.mp hR]
      exact (congrArg (fun M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ) ↦ M 0 0) heval).symm
    rw [hf_eq, Matrix.mul_apply]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    simp only [Matrix.map_apply, ← op_smul_def]
    exact V.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨hfin, hstable, hfV⟩

/-- Proposition `(P)RightStableRecog` (`L237–238`): a twisted series is `σ`-recognizable if and
only if it belongs to a finite-dimensional shift-stable right vector subspace of `K[[T; σ]]`. -/
theorem isRecognizable_iff_mem_finiteDimensional_stable {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} :
    IsRecognizable f ↔
      ∃ V : Submodule Kᵐᵒᵖ (SkewSeries K σ),
        FiniteDimensional Kᵐᵒᵖ V ∧ IsShiftStable (V : Set (SkewSeries K σ)) ∧ f ∈ V := by
  refine ⟨?_, ?_⟩
  · rintro ⟨m, R, hR⟩
    let M : Matrix (Fin m) (Fin m) (SkewSeries K σ) :=
      R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ)
    have hunit : IsUnit (1 - M) := by
      refine isUnit_one_sub_matrix_of_coeff_zero M fun i j ↦ ?_
      change ((R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) :
          Matrix (Fin m) (Fin m) (SkewSeries K σ)) i j).coeff 0 = 0
      rw [Matrix.mul_apply, coeff_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hkj]
    obtain ⟨u, hu⟩ := hunit
    have hu' : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
        1 - R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
          Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) := hu
    have h := stableSubmodule_of_rep hR hu'
    exact ⟨_, h.1, h.2.1, h.2.2⟩
  · rintro ⟨V, hfin, hV, hf⟩
    let b := Module.finBasis Kᵐᵒᵖ V
    exact ⟨Module.finrank Kᵐᵒᵖ V, _, sigmaLinearRep_of_basis hV hf b⟩

/-- Left `K`-scalar multiples of `σ`-recognizable series are `σ`-recognizable (`L268`). -/
theorem IsRecognizable.smul_left {K : Type*} [Ring K] {σ : K →+* K} (a : K)
    {f : SkewSeries K σ} (hf : IsRecognizable f) :
    IsRecognizable (Ring.SkewFormalPowerSeries.C a * f) := by
  obtain ⟨m, R, hR⟩ := hf
  refine ⟨m, { X := Matrix.of fun i j ↦ a * R.X i j, A := R.A, Y := R.Y }, fun n ↦ ?_⟩
  rw [coeff_C_mul', hR n, SigmaLinearRep.evalCoeff_def, SigmaLinearRep.evalCoeff_def]
  dsimp only
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]

/-- Right `K`-scalar multiples of `σ`-recognizable series are `σ`-recognizable (`L268`). -/
theorem IsRecognizable.smul_right {K : Type*} [Ring K] {σ : K →+* K} {f : SkewSeries K σ}
    (hf : IsRecognizable f) (a : K) :
    IsRecognizable (f * Ring.SkewFormalPowerSeries.C a) := by
  obtain ⟨m, R, hR⟩ := hf
  refine ⟨m, { X := R.X, A := R.A, Y := Matrix.of fun i j ↦ R.Y i j * a }, fun n ↦ ?_⟩
  rw [coeff_mul_C', hR n, SigmaLinearRep.evalCoeff_def, SigmaLinearRep.evalCoeff_def]
  dsimp only
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.map_apply, Matrix.map_apply, Matrix.of_apply, mul_assoc]
  congr 1
  rw [← ringHom_pow_apply σ n (R.Y j 0 * a), map_mul, ringHom_pow_apply, ringHom_pow_apply]

/-- Negatives of `σ`-recognizable series are `σ`-recognizable. -/
theorem IsRecognizable.neg {K : Type*} [Ring K] {σ : K →+* K} {f : SkewSeries K σ}
    (hf : IsRecognizable f) : IsRecognizable (-f) := by
  simpa using hf.smul_left (-1)

/-- Corollary `(C)Sumofrec` (`L269–271`): sums of `σ`-recognizable series are `σ`-recognizable. -/
theorem IsRecognizable.add {K : Type*} [Field K] {σ : K →+* K} {f g : SkewSeries K σ}
    (hf : IsRecognizable f) (hg : IsRecognizable g) : IsRecognizable (f + g) := by
  rw [isRecognizable_iff_mem_finiteDimensional_stable] at hf hg ⊢
  obtain ⟨V, hVfin, hV, hfV⟩ := hf
  obtain ⟨W, hWfin, hW, hgW⟩ := hg
  refine ⟨V ⊔ W, Submodule.finiteDimensional_sup V W, ?_,
    (V ⊔ W).add_mem (Submodule.mem_sup_left hfV) (Submodule.mem_sup_right hgW)⟩
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
  rw [shift_add]
  exact (V ⊔ W).add_mem (Submodule.mem_sup_left (hV v hv)) (Submodule.mem_sup_right (hW w hw))

/-- Differences of `σ`-recognizable series are `σ`-recognizable. -/
theorem IsRecognizable.sub {K : Type*} [Field K] {σ : K →+* K} {f g : SkewSeries K σ}
    (hf : IsRecognizable f) (hg : IsRecognizable g) : IsRecognizable (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `0` is `σ`-recognizable. -/
@[simp]
theorem isRecognizable_zero {K : Type*} [Ring K] {σ : K →+* K} :
    IsRecognizable (0 : SkewSeries K σ) :=
  ⟨0, { X := 0, A := 0, Y := 0 }, fun n ↦ by simp [SigmaLinearRep.evalCoeff_def]⟩

/-- Constant twisted series `C a` are `σ`-recognizable. -/
@[simp]
theorem isRecognizable_C {K : Type*} [Ring K] {σ : K →+* K} (a : K) :
    IsRecognizable (Ring.SkewFormalPowerSeries.C a : SkewSeries K σ) := by
  refine ⟨1, { X := 1, A := 0, Y := Matrix.of fun _ _ ↦ a }, fun n ↦ ?_⟩
  rw [SigmaLinearRep.evalCoeff_def]
  cases n with
  | zero => simp [Matrix.mul_apply]
  | succ n => simp [Matrix.mul_apply, Matrix.map_zero]

/-- `1` is `σ`-recognizable. -/
@[simp]
theorem isRecognizable_one {K : Type*} [Ring K] {σ : K →+* K} :
    IsRecognizable (1 : SkewSeries K σ) := by
  simpa using isRecognizable_C (K := K) (σ := σ) 1

/-- `X` is `σ`-recognizable. -/
@[simp]
theorem isRecognizable_X {K : Type*} [Field K] {σ : K →+* K} :
    IsRecognizable (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) := by
  rw [isRecognizable_iff_mem_finiteDimensional_stable]
  let S : Set (SkewSeries K σ) := {Ring.SkewFormalPowerSeries.X, 1}
  refine ⟨Submodule.span Kᵐᵒᵖ S, Module.Finite.span_of_finite Kᵐᵒᵖ (by simp [S]), ?_,
    Submodule.subset_span (by simp [S])⟩
  intro g hg
  change g ∈ Submodule.span Kᵐᵒᵖ S at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [shift_X]; exact Submodule.subset_span (by simp [S])
    · rw [shift_one]; exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [shift_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [← op_unop c, shift_op_smul]; exact Submodule.smul_mem _ _ hx

/-- The smallest shift-stable right vector subspace of `K[[T; σ]]` containing `f` (`L273–274`). -/
noncomputable def smallestStableSubspace {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) : Submodule Kᵐᵒᵖ (SkewSeries K σ) :=
  Submodule.span Kᵐᵒᵖ (Set.range fun i : ℕ ↦ (shift^[i]) f)

/-- Unfolding formula for `smallestStableSubspace`. -/
theorem smallestStableSubspace_def {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    smallestStableSubspace f = Submodule.span Kᵐᵒᵖ (Set.range fun i : ℕ ↦ (shift^[i]) f) := by
  rfl

/-- `f` belongs to `smallestStableSubspace f`. -/
theorem mem_smallestStableSubspace_self {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) : f ∈ smallestStableSubspace f :=
  Submodule.subset_span ⟨0, rfl⟩

/-- Every iterated shift `(shift^[n]) f` belongs to `smallestStableSubspace f`. -/
theorem iterate_shift_mem_smallestStableSubspace {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) (n : ℕ) : (shift^[n]) f ∈ smallestStableSubspace f :=
  Submodule.subset_span ⟨n, rfl⟩

/-- `smallestStableSubspace f` is shift-stable (`L274`). -/
theorem isShiftStable_smallestStableSubspace {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    IsShiftStable (smallestStableSubspace f : Set (SkewSeries K σ)) := by
  intro g hg
  change g ∈ smallestStableSubspace f at hg
  rw [smallestStableSubspace_def] at hg ⊢
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩
    rw [← Function.iterate_succ_apply' shift i f]
    exact Submodule.subset_span ⟨i + 1, rfl⟩
  | zero => rw [shift_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [shift_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [← op_unop c, shift_op_smul]; exact Submodule.smul_mem _ _ hx

/-- `smallestStableSubspace f` is contained in any shift-stable right subspace containing `f`. -/
theorem smallestStableSubspace_le_of_isShiftStable {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} {V : Submodule Kᵐᵒᵖ (SkewSeries K σ)}
    (hV : IsShiftStable (V : Set (SkewSeries K σ))) (hf : f ∈ V) :
    smallestStableSubspace f ≤ V := by
  rw [smallestStableSubspace_def, Submodule.span_le]
  rintro g ⟨i, rfl⟩
  induction i with
  | zero => exact hf
  | succ i ih =>
    change (shift^[i + 1]) f ∈ V
    rw [Function.iterate_succ_apply']
    exact hV _ ih

/-- `f` is `σ`-recognizable if and only if `smallestStableSubspace f` is finite-dimensional
(`L274`). -/
theorem isRecognizable_iff_finiteDimensional_smallestStableSubspace {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} :
    IsRecognizable f ↔ FiniteDimensional Kᵐᵒᵖ (smallestStableSubspace f) := by
  rw [isRecognizable_iff_mem_finiteDimensional_stable]
  refine ⟨?_, ?_⟩
  · rintro ⟨V, hfin, hV, hf⟩
    exact Submodule.finiteDimensional_of_le (smallestStableSubspace_le_of_isShiftStable hV hf)
  · intro hfin
    exact ⟨smallestStableSubspace f, hfin, isShiftStable_smallestStableSubspace f,
      mem_smallestStableSubspace_self f⟩

private lemma isShiftStable_span_of_mem {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} {n : ℕ}
    (hmem : (shift^[n]) f ∈
      Submodule.span Kᵐᵒᵖ ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ)) :
    IsShiftStable (Submodule.span Kᵐᵒᵖ
      ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ) : Set (SkewSeries K σ)) := by
  let S := Submodule.span Kᵐᵒᵖ ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ)
  intro g hg
  change g ∈ S at hg
  induction hg using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, _, rfl⟩
    dsimp only
    rw [← Function.iterate_succ_apply' shift i.1 f, Nat.succ_eq_add_one]
    by_cases hlt : i.1 + 1 < n
    · exact Submodule.subset_span ⟨⟨i.1 + 1, hlt⟩, trivial, rfl⟩
    · rw [show i.1 + 1 = n by omega]; exact hmem
  | zero => simp
  | add _ _ _ _ hx hy => rw [shift_add]; exact S.add_mem hx hy
  | smul c _ _ hx => rw [← op_unop c, shift_op_smul]; exact S.smul_mem _ hx

/-- Proposition `(P)smalleststable` (`L275–281`, generalized from the `K[T; σ]` typo in the
source text to all `f ∈ K[[T; σ]]`): `f` is `σ`-recognizable if and only if `s^n(f)` lies in the
right vector subspace spanned by `f, s(f), …, s^{n-1}(f)` for some `n > 0`. -/
theorem isRecognizable_iff_shift_pow_mem_span {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} :
    IsRecognizable f ↔
      ∃ n : ℕ, 0 < n ∧
        (shift^[n]) f ∈ Submodule.span Kᵐᵒᵖ ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ) := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hfin : FiniteDimensional Kᵐᵒᵖ (smallestStableSubspace f) :=
      isRecognizable_iff_finiteDimensional_smallestStableSubspace.mp hf
    let d := Module.finrank Kᵐᵒᵖ (smallestStableSubspace f)
    by_contra hnone; push Not at hnone
    let S : ℕ → Submodule Kᵐᵒᵖ (smallestStableSubspace f) := fun k ↦ Submodule.span Kᵐᵒᵖ
      ((fun i : Fin k ↦ (⟨(shift^[i.1]) f, iterate_shift_mem_smallestStableSubspace f i.1⟩ :
        smallestStableSubspace f)) '' Set.univ)
    have hmono : ∀ k : ℕ, S k ≤ S (k + 1) :=
      fun k ↦ Submodule.span_mono fun _ ⟨i, _, hi⟩ ↦ ⟨i.castSucc, trivial, hi⟩
    have hstrict : ∀ k : ℕ, 0 < k → S k < S (k + 1) := fun k hk ↦
      lt_of_le_of_ne (hmono k) fun heq ↦ by
        have hmem : (⟨(shift^[k]) f, iterate_shift_mem_smallestStableSubspace f k⟩ :
            smallestStableSubspace f) ∈ S k := by
          rw [heq]; exact Submodule.subset_span ⟨Fin.last k, trivial, rfl⟩
        have hsub : (Submodule.map (smallestStableSubspace f).subtype (S k)) =
            Submodule.span Kᵐᵒᵖ ((fun i : Fin k ↦ (shift^[i.1]) f) '' Set.univ) := by
          simp only [S, Submodule.map_span, Set.image_univ, ← Set.range_comp]; rfl
        exact hnone k hk (hsub ▸ ⟨_, hmem, rfl⟩)
    have hrank : ∀ k : ℕ, k ≤ Module.finrank Kᵐᵒᵖ (S (k + 1)) := fun k ↦ by
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
          (Submodule.finrank_lt_finrank_of_lt (hstrict (k + 1) (Nat.succ_pos k))))
    have hle : Module.finrank Kᵐᵒᵖ (S (d + 1 + 1)) ≤ d := Submodule.finrank_le _
    have hd := hrank (d + 1)
    omega
  · rintro ⟨n, hn, hmem⟩
    exact isRecognizable_iff_mem_finiteDimensional_stable.mpr
      ⟨_, Module.Finite.span_of_finite Kᵐᵒᵖ (Set.Finite.image _ Set.finite_univ),
        isShiftStable_span_of_mem hmem, Submodule.subset_span ⟨⟨0, hn⟩, trivial, rfl⟩⟩

/-- For `n > 0`, `s^n(f)` lies in the right subspace spanned by `f, s(f), …, s^{n-1}(f)` if and
only if `smallestStableSubspace f` equals that span (`Prop (P)smalleststable`, `L276–278`). -/
theorem shift_pow_mem_span_iff_smallestStableSubspace_eq_span {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} {n : ℕ} (hn : 0 < n) :
    (shift^[n]) f ∈ Submodule.span Kᵐᵒᵖ ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ) ↔
      smallestStableSubspace f =
        Submodule.span Kᵐᵒᵖ ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ) := by
  refine ⟨fun hmem ↦ le_antisymm
    (smallestStableSubspace_le_of_isShiftStable (isShiftStable_span_of_mem hmem)
      (Submodule.subset_span ⟨⟨0, hn⟩, trivial, rfl⟩))
    (Submodule.span_le.mpr ?_), fun heq ↦ heq ▸ iterate_shift_mem_smallestStableSubspace f n⟩
  rintro _ ⟨i, _, rfl⟩
  exact iterate_shift_mem_smallestStableSubspace f i.1

/-- Proposition `(P)smalleststable` (`L275–281`, generalized to `f ∈ K[[T; σ]]`): `f` is
`σ`-recognizable if and only if `V(f) = ∑_{i=0}^{n-1} s^i(f) K` for some `n > 0`. -/
theorem isRecognizable_iff_smallestStableSubspace_eq_span {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} :
    IsRecognizable f ↔
      ∃ n : ℕ, 0 < n ∧
        smallestStableSubspace f =
          Submodule.span Kᵐᵒᵖ ((fun i : Fin n ↦ (shift^[i.1]) f) '' Set.univ) := by
  rw [isRecognizable_iff_shift_pow_mem_span]
  exact exists_congr fun n ↦ and_congr_right fun hn ↦
    shift_pow_mem_span_iff_smallestStableSubspace_eq_span hn

/-- Every twisted polynomial `P ∈ K[T; σ]` defines a `σ`-recognizable series (`L378`). -/
theorem IsRecognizable.polyToSeries {K : Type*} [Field K] {σ : K →+* K} (P : SkewPoly K σ) :
    IsRecognizable (polyToSeries K σ P) := by
  rw [isRecognizable_iff_shift_pow_mem_span]
  refine ⟨P.natDegree + 1, Nat.succ_pos _, ?_⟩
  rw [iterate_shift_polyToSeries_eq_zero P (Nat.lt_succ_self _)]
  exact Submodule.zero_mem _

/-- Corollary `(C)recursiverecog` (`L289–292`, generalized to all `f ∈ K[[T; σ]]`): `f` is
`σ`-recognizable if and only if its coefficients satisfy a forward `σ`-linear recurrence
`a_{n+j} = ∑ i : Fin n, a_{i+j} * σ^j(c_i)` for all `j ≥ 0` and some `n > 0`. -/
theorem isRecognizable_iff_forward_recurrence {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} :
    IsRecognizable f ↔
      ∃ (n : ℕ) (c : Fin n → K), 0 < n ∧
        ∀ j : ℕ, f.coeff (n + j) = ∑ i : Fin n, f.coeff (i.1 + j) * (σ^[j]) (c i) := by
  rw [isRecognizable_iff_shift_pow_mem_span]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn, hmem⟩
    rw [Set.image_univ, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    refine ⟨n, fun i ↦ (c i).unop, hn, fun j ↦ ?_⟩
    have hcoeff := congrArg (fun g : SkewSeries K σ ↦ g.coeff j) hc.symm
    rw [coeff_iterate_shift, Nat.add_comm j n, coeff_sum] at hcoeff
    rw [hcoeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← op_unop (c i), op_smul_def, coeff_mul_C', coeff_iterate_shift, Nat.add_comm j i.1]
  · rintro ⟨n, c, hn, hrec⟩
    refine ⟨n, hn, ?_⟩
    rw [Set.image_univ, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun i ↦ op (c i), ?_⟩
    ext j
    rw [coeff_sum, coeff_iterate_shift, Nat.add_comm j n, hrec j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [op_smul_def, coeff_mul_C', coeff_iterate_shift, Nat.add_comm j i.1]

end StabilityAndRightSubspaces

section MainEquivalence

/-- Shift of a negation: `s(-f) = -s(f)`. -/
@[simp]
theorem shift_neg {K : Type*} [Ring K] {σ : K →+* K} (f : SkewSeries K σ) :
    shift (-f) = -shift f := by
  ext n; simp

/-- Shift of a difference: `s(f - g) = s(f) - s(g)`. -/
@[simp]
theorem shift_sub {K : Type*} [Ring K] {σ : K →+* K} (f g : SkewSeries K σ) :
    shift (f - g) = shift f - shift g := by
  ext n; simp

/-- Lemma `(L)sofproduct` (1) (`L300`): `s(f g) = f s(g) + s(f) σ(g(0))`. -/
theorem shift_mul {K : Type*} [Ring K] {σ : K →+* K} (f g : SkewSeries K σ) :
    shift (f * g) =
      f * shift g + shift f * Ring.SkewFormalPowerSeries.C (σ (g.coeff 0)) := by
  ext n
  rw [coeff_shift, Ring.SkewFormalPowerSeries.coeff_mul, Ring.SkewFormalPowerSeries.coeff_add,
    Ring.SkewFormalPowerSeries.coeff_mul, coeff_mul_C', coeff_shift,
    Finset.Nat.sum_antidiagonal_succ', add_comm]
  simp [coeff_shift]

/-- Lemma `(L)sofproduct` (2) (`L301–302`): if `u` is a unit with `↑u = f`, then
`s(u⁻¹) = -u⁻¹ s(f) σ(u⁻¹(0))`. -/
theorem shift_inv_of_unit {K : Type*} [Ring K] {σ : K →+* K} {f : SkewSeries K σ}
    {u : (SkewSeries K σ)ˣ} (hu : (u : SkewSeries K σ) = f) :
    shift (↑u⁻¹ : SkewSeries K σ) =
      -(↑u⁻¹ : SkewSeries K σ) * shift f *
        Ring.SkewFormalPowerSeries.C (σ ((↑u⁻¹ : SkewSeries K σ).coeff 0)) := by
  have h1 : shift (f * (↑u⁻¹ : SkewSeries K σ)) = 0 := by
    rw [← hu, Units.mul_inv, shift_one]
  rw [shift_mul] at h1
  have h2 : f * shift (↑u⁻¹ : SkewSeries K σ) =
      -(shift f * Ring.SkewFormalPowerSeries.C (σ ((↑u⁻¹ : SkewSeries K σ).coeff 0))) :=
    eq_neg_of_add_eq_zero_left h1
  calc
    shift (↑u⁻¹ : SkewSeries K σ)
        = (↑u⁻¹ : SkewSeries K σ) * (f * shift (↑u⁻¹ : SkewSeries K σ)) := by
          rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
    _ = -(↑u⁻¹ : SkewSeries K σ) * shift f *
          Ring.SkewFormalPowerSeries.C (σ ((↑u⁻¹ : SkewSeries K σ).coeff 0)) := by
          rw [h2, mul_neg, ← mul_assoc, ← neg_mul, ← neg_mul]

/-- Noncommutative 2×2 block-matrix left inverse formula via Schur complements over an arbitrary
ring `α` (`L328–358`). -/
theorem fromBlocks_isLeftInv_of_schur {n o α : Type*} [Fintype n] [Fintype o]
    [DecidableEq n] [DecidableEq o] [Ring α]
    {A : Matrix n n α} {B : Matrix n o α} {C : Matrix o n α} {D : Matrix o o α}
    {uA : (Matrix n n α)ˣ} (huA : (uA : Matrix n n α) = A)
    {uD : (Matrix o o α)ˣ} (huD : (uD : Matrix o o α) = D)
    {uS₁ : (Matrix n n α)ˣ}
    (huS₁ : (uS₁ : Matrix n n α) = A - B * (↑uD⁻¹ : Matrix o o α) * C)
    {uS₂ : (Matrix o o α)ˣ}
    (huS₂ : (uS₂ : Matrix o o α) = D - C * (↑uA⁻¹ : Matrix n n α) * B) :
    Matrix.fromBlocks (↑uS₁⁻¹ : Matrix n n α)
        (-((↑uS₁⁻¹ : Matrix n n α) * B * (↑uD⁻¹ : Matrix o o α)))
        (-((↑uS₂⁻¹ : Matrix o o α) * C * (↑uA⁻¹ : Matrix n n α)))
        (↑uS₂⁻¹ : Matrix o o α) *
      Matrix.fromBlocks A B C D = 1 := by
  rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1
  · calc
      (↑uS₁⁻¹ : Matrix n n α) * A +
          -((↑uS₁⁻¹ : Matrix n n α) * B * (↑uD⁻¹ : Matrix o o α)) * C
          = (↑uS₁⁻¹ : Matrix n n α) * (A - B * (↑uD⁻¹ : Matrix o o α) * C) := by
            rw [Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_assoc (↑uS₁⁻¹ : Matrix n n α) B,
              Matrix.mul_assoc (↑uS₁⁻¹ : Matrix n n α), ← Matrix.mul_sub]
      _ = 1 := by rw [← huS₁, Units.inv_mul]
  · calc
      (↑uS₁⁻¹ : Matrix n n α) * B +
          -((↑uS₁⁻¹ : Matrix n n α) * B * (↑uD⁻¹ : Matrix o o α)) * D
          = (↑uS₁⁻¹ : Matrix n n α) * B -
              ((↑uS₁⁻¹ : Matrix n n α) * B) * ((↑uD⁻¹ : Matrix o o α) * D) := by
            rw [Matrix.neg_mul, ← sub_eq_add_neg, Matrix.mul_assoc ((↑uS₁⁻¹ : Matrix n n α) * B)]
      _ = 0 := by rw [← huD, Units.inv_mul, Matrix.mul_one, sub_self]
  · calc
      -((↑uS₂⁻¹ : Matrix o o α) * C * (↑uA⁻¹ : Matrix n n α)) * A +
          (↑uS₂⁻¹ : Matrix o o α) * C
          = -((↑uS₂⁻¹ : Matrix o o α) * C * ((↑uA⁻¹ : Matrix n n α) * A)) +
              (↑uS₂⁻¹ : Matrix o o α) * C := by
            rw [Matrix.neg_mul, Matrix.mul_assoc ((↑uS₂⁻¹ : Matrix o o α) * C)]
      _ = 0 := by rw [← huA, Units.inv_mul, Matrix.mul_one, neg_add_cancel]
  · calc
      -((↑uS₂⁻¹ : Matrix o o α) * C * (↑uA⁻¹ : Matrix n n α)) * B +
          (↑uS₂⁻¹ : Matrix o o α) * D
          = (↑uS₂⁻¹ : Matrix o o α) * (D - C * (↑uA⁻¹ : Matrix n n α) * B) := by
            rw [Matrix.neg_mul, add_comm, ← sub_eq_add_neg,
              Matrix.mul_assoc (↑uS₂⁻¹ : Matrix o o α) C,
              Matrix.mul_assoc (↑uS₂⁻¹ : Matrix o o α), ← Matrix.mul_sub]
      _ = 1 := by rw [← huS₂, Units.inv_mul]

/-- If `u` is a block unit whose diagonal blocks and both Schur complements are units, then `↑u⁻¹`
equals the Schur-complement block inverse. -/
theorem fromBlocks_units_inv {n o α : Type*} [Fintype n] [Fintype o]
    [DecidableEq n] [DecidableEq o] [Ring α]
    {A : Matrix n n α} {B : Matrix n o α} {C : Matrix o n α} {D : Matrix o o α}
    {u : (Matrix (n ⊕ o) (n ⊕ o) α)ˣ}
    (hu : (u : Matrix (n ⊕ o) (n ⊕ o) α) = Matrix.fromBlocks A B C D)
    {uA : (Matrix n n α)ˣ} (huA : (uA : Matrix n n α) = A)
    {uD : (Matrix o o α)ˣ} (huD : (uD : Matrix o o α) = D)
    {uS₁ : (Matrix n n α)ˣ}
    (huS₁ : (uS₁ : Matrix n n α) = A - B * (↑uD⁻¹ : Matrix o o α) * C)
    {uS₂ : (Matrix o o α)ˣ}
    (huS₂ : (uS₂ : Matrix o o α) = D - C * (↑uA⁻¹ : Matrix n n α) * B) :
    (↑u⁻¹ : Matrix (n ⊕ o) (n ⊕ o) α) =
      Matrix.fromBlocks (↑uS₁⁻¹ : Matrix n n α)
        (-((↑uS₁⁻¹ : Matrix n n α) * B * (↑uD⁻¹ : Matrix o o α)))
        (-((↑uS₂⁻¹ : Matrix o o α) * C * (↑uA⁻¹ : Matrix n n α))) (↑uS₂⁻¹ : Matrix o o α) := by
  let W : Matrix (n ⊕ o) (n ⊕ o) α :=
    Matrix.fromBlocks (↑uS₁⁻¹ : Matrix n n α)
      (-((↑uS₁⁻¹ : Matrix n n α) * B * (↑uD⁻¹ : Matrix o o α)))
      (-((↑uS₂⁻¹ : Matrix o o α) * C * (↑uA⁻¹ : Matrix n n α))) (↑uS₂⁻¹ : Matrix o o α)
  calc
    (↑u⁻¹ : Matrix (n ⊕ o) (n ⊕ o) α) = 1 * ↑u⁻¹ := (one_mul _).symm
    _ = (W * Matrix.fromBlocks A B C D) * ↑u⁻¹ := by
          rw [fromBlocks_isLeftInv_of_schur huA huD huS₁ huS₂]
    _ = W * (↑u * ↑u⁻¹) := by rw [mul_assoc, ← hu]
    _ = W := by rw [Units.mul_inv, mul_one]

private lemma isRational_matrix_mul {K : Type*} [Field K] {σ : K →+* K}
    {l m n : ℕ} {A : Matrix (Fin l) (Fin m) (SkewSeries K σ)}
    {B : Matrix (Fin m) (Fin n) (SkewSeries K σ)}
    (hA : ∀ i j, IsRational (A i j)) (hB : ∀ i j, IsRational (B i j)) :
    ∀ i j, IsRational ((A * B) i j) := by
  intro i j
  rw [Matrix.mul_apply]
  refine Finset.sum_induction (fun k ↦ A i k * B k j) IsRational
    (fun _ _ ha hb ↦ ha.add hb) isRational_zero fun k _ ↦ (hA i k).mul (hB k j)

private lemma coeff_zero_matrix_mul_of_left {K : Type*} [Ring K] {σ : K →+* K}
    {l m n : Type*} [Fintype m]
    {A : Matrix l m (SkewSeries K σ)} (B : Matrix m n (SkewSeries K σ))
    (hA : ∀ i j, (A i j).coeff 0 = 0) :
    ∀ i j, ((A * B) i j).coeff 0 = 0 := by
  intro i j
  rw [Matrix.mul_apply, coeff_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Ring.SkewFormalPowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    hA i k, zero_mul]

private lemma isRational_inv_one_by_one {K : Type*} [Field K] {σ : K →+* K}
    {M : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)}
    (hM0 : ∀ i j, (M i j).coeff 0 = 0) (hMrat : ∀ i j, IsRational (M i j))
    {u : (Matrix (Fin 1) (Fin 1) (SkewSeries K σ))ˣ}
    (hu : (u : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) = 1 - M) :
    ∀ i j, IsRational ((↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) i j) := by
  intro i j
  have hi : i = 0 := Subsingleton.elim i 0
  have hj : j = 0 := Subsingleton.elim j 0
  subst hi hj
  have h10 : ((1 - M 0 0 : SkewSeries K σ)).coeff 0 ≠ 0 := by
    rw [Ring.SkewFormalPowerSeries.coeff_sub, Ring.SkewFormalPowerSeries.coeff_one]
    simp [hM0 0 0]
  obtain ⟨v, hv⟩ := Ring.SkewFormalPowerSeries.isUnit_iff_constantCoeff.mpr h10.isUnit
  have hinv_eq : (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) 0 0 = ↑v⁻¹ := by
    have hprod : (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) 0 0 *
        (↑v : SkewSeries K σ) = 1 := by
      have hu1 := congrFun (congrFun u.inv_mul 0) 0
      simpa [Matrix.mul_apply, hu, hv] using hu1
    calc
      (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) 0 0
          = (↑u⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) 0 0 * (↑v * ↑v⁻¹) := by
            rw [Units.mul_inv, mul_one]
      _ = ↑v⁻¹ := by rw [← mul_assoc, hprod, one_mul]
  rw [hinv_eq]
  exact (isRational_one.sub (hMrat 0 0)).inv_of_unit hv

/-- Lemma `rationalmatrix` (`L318–360`): if `M ∈ M_m(K[[T; σ]])` has `M(0) = 0` and rational
entries, then every entry of `(I_m - M)⁻¹` is rational (for all `m : ℕ`, including `m = 0, 1`). -/
theorem isRational_entries_inv_one_sub {K : Type*} [Field K] {σ : K →+* K} :
    ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) (SkewSeries K σ))
      (_ : ∀ i j, (M i j).coeff 0 = 0) (_ : ∀ i j, IsRational (M i j))
      {u : (Matrix (Fin m) (Fin m) (SkewSeries K σ))ˣ}
      (_ : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) = 1 - M),
      ∀ i j, IsRational ((↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) i j)
  | 0, _, _, _, _, _ => fun i _ ↦ Fin.elim0 i
  | k + 1, M, hM0, hMrat, u, hu => by
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    let M' : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) (SkewSeries K σ) := M.reindex e.symm e.symm
    let N := M'.toBlocks₁₁
    let X := M'.toBlocks₁₂
    let Y := M'.toBlocks₂₁
    let f := M'.toBlocks₂₂
    have hN0 : ∀ i j, (N i j).coeff 0 = 0 := fun i j ↦ hM0 _ _
    have hX0 : ∀ i j, (X i j).coeff 0 = 0 := fun i j ↦ hM0 _ _
    have hY0 : ∀ i j, (Y i j).coeff 0 = 0 := fun i j ↦ hM0 _ _
    have hf0 : ∀ i j, (f i j).coeff 0 = 0 := fun i j ↦ hM0 _ _
    have hNrat : ∀ i j, IsRational (N i j) := fun i j ↦ hMrat _ _
    have hXrat : ∀ i j, IsRational (X i j) := fun i j ↦ hMrat _ _
    have hYrat : ∀ i j, IsRational (Y i j) := fun i j ↦ hMrat _ _
    have hfrat : ∀ i j, IsRational (f i j) := fun i j ↦ hMrat _ _
    obtain ⟨uA, huA⟩ := isUnit_one_sub_matrix_of_coeff_zero N hN0
    obtain ⟨uD, huD⟩ := isUnit_one_sub_matrix_of_coeff_zero f hf0
    have hA_rat := isRational_entries_inv_one_sub k N hN0 hNrat huA
    have hD_rat := isRational_inv_one_by_one hf0 hfrat huD
    let N₁ := N + X * (↑uD⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) * Y
    let f₁ := f + Y * (↑uA⁻¹ : Matrix (Fin k) (Fin k) (SkewSeries K σ)) * X
    have hN₁0 : ∀ i j, (N₁ i j).coeff 0 = 0 := fun i j ↦ by
      dsimp only [N₁]
      rw [Matrix.add_apply, Ring.SkewFormalPowerSeries.coeff_add, hN0 i j, zero_add]
      exact coeff_zero_matrix_mul_of_left _ (coeff_zero_matrix_mul_of_left _ hX0) i j
    have hf₁0 : ∀ i j, (f₁ i j).coeff 0 = 0 := fun i j ↦ by
      dsimp only [f₁]
      rw [Matrix.add_apply, Ring.SkewFormalPowerSeries.coeff_add, hf0 i j, zero_add]
      exact coeff_zero_matrix_mul_of_left _ (coeff_zero_matrix_mul_of_left _ hY0) i j
    have hN₁rat : ∀ i j, IsRational (N₁ i j) := fun i j ↦
      (hNrat i j).add (isRational_matrix_mul (isRational_matrix_mul hXrat hD_rat) hYrat i j)
    have hf₁rat : ∀ i j, IsRational (f₁ i j) := fun i j ↦
      (hfrat i j).add (isRational_matrix_mul (isRational_matrix_mul hYrat hA_rat) hXrat i j)
    obtain ⟨uS₁, huS₁⟩ := isUnit_one_sub_matrix_of_coeff_zero N₁ hN₁0
    obtain ⟨uS₂, huS₂⟩ := isUnit_one_sub_matrix_of_coeff_zero f₁ hf₁0
    have hS₁_rat := isRational_entries_inv_one_sub k N₁ hN₁0 hN₁rat huS₁
    have hS₂_rat := isRational_inv_one_by_one hf₁0 hf₁rat huS₂
    let u' : (Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) (SkewSeries K σ))ˣ :=
      { val := (u : Matrix (Fin (k + 1)) (Fin (k + 1)) (SkewSeries K σ)).reindex e.symm e.symm
        inv := (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) (SkewSeries K σ)).reindex e.symm e.symm
        val_inv := by
          rw [Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.submatrix_mul_equiv, Units.mul_inv]
          ext i j
          simp [Matrix.one_apply, e.apply_eq_iff_eq]
        inv_val := by
          rw [Matrix.reindex_apply, Matrix.reindex_apply, Equiv.symm_symm,
            Matrix.submatrix_mul_equiv, Units.inv_mul]
          ext i j
          simp [Matrix.one_apply, e.apply_eq_iff_eq] }
    have hu' : (u' : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) (SkewSeries K σ)) =
        Matrix.fromBlocks (1 - N) (-X) (-Y) (1 - f) := by
      change (u : Matrix (Fin (k + 1)) (Fin (k + 1)) (SkewSeries K σ)).reindex e.symm e.symm =
        Matrix.fromBlocks (1 - N) (-X) (-Y) (1 - f)
      rw [hu]
      ext (i | i) (j | j) <;>
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
          Matrix.sub_apply, Matrix.one_apply, e.apply_eq_iff_eq, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.neg_apply, N, X, Y, f, M', Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
          Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq, ite_false, zero_sub]
    have huS₁' : (uS₁ : Matrix (Fin k) (Fin k) (SkewSeries K σ)) =
        (1 - N) - (-X) * (↑uD⁻¹ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) * (-Y) := by
      rw [huS₁]
      dsimp only [N₁]
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_add_eq_sub_sub]
    have huS₂' : (uS₂ : Matrix (Fin 1) (Fin 1) (SkewSeries K σ)) =
        (1 - f) - (-Y) * (↑uA⁻¹ : Matrix (Fin k) (Fin k) (SkewSeries K σ)) * (-X) := by
      rw [huS₂]
      dsimp only [f₁]
      rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg, sub_add_eq_sub_sub]
    have hinv := fromBlocks_units_inv hu' huA huD huS₁' huS₂'
    have hblock_rat : ∀ i j : Fin k ⊕ Fin 1,
        IsRational ((↑u'⁻¹ : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) (SkewSeries K σ)) i j) := by
      rw [hinv]
      rintro (i | i) (j | j)
      · exact hS₁_rat i j
      · simpa using isRational_matrix_mul (isRational_matrix_mul hS₁_rat hXrat) hD_rat i j
      · simpa using isRational_matrix_mul (isRational_matrix_mul hS₂_rat hYrat) hA_rat i j
      · exact hS₂_rat i j
    intro i j
    have heq : (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) (SkewSeries K σ)) i j =
        (↑u'⁻¹ : Matrix (Fin k ⊕ Fin 1) (Fin k ⊕ Fin 1) (SkewSeries K σ))
          (e.symm i) (e.symm j) := by
      change (↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) (SkewSeries K σ)) i j =
        ((↑u⁻¹ : Matrix (Fin (k + 1)) (Fin (k + 1)) (SkewSeries K σ)).reindex e.symm e.symm)
          (e.symm i) (e.symm j)
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Equiv.apply_symm_apply]
    rw [heq]
    exact hblock_rat (e.symm i) (e.symm j)

/-- Lemma `(L)Productandinverse` (1) (`L362–366`): products of `σ`-recognizable twisted series
are `σ`-recognizable. -/
theorem IsRecognizable.mul {K : Type*} [Field K] {σ : K →+* K} {f g : SkewSeries K σ}
    (hf : IsRecognizable f) (hg : IsRecognizable g) : IsRecognizable (f * g) := by
  rw [isRecognizable_iff_mem_finiteDimensional_stable] at hf hg ⊢
  obtain ⟨V, hVfin, hV, hfV⟩ := hf
  obtain ⟨W, hWfin, hW, hgW⟩ := hg
  let mulL : SkewSeries K σ →ₗ[Kᵐᵒᵖ] SkewSeries K σ :=
    { toFun := fun h ↦ f * h
      map_add' := fun x y ↦ mul_add f x y
      map_smul' := fun c h ↦ by
        rw [← op_unop c, RingHom.id_apply, op_smul_def, op_smul_def, mul_assoc] }
  let U : Submodule Kᵐᵒᵖ (SkewSeries K σ) := V ⊔ W.map mulL
  have hUfin : FiniteDimensional Kᵐᵒᵖ U :=
    @Submodule.finiteDimensional_sup Kᵐᵒᵖ (SkewSeries K σ) _ _ _ _ _
      hVfin (Module.Finite.map W mulL)
  have hUstable : IsShiftStable (U : Set (SkewSeries K σ)) := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, y, ⟨h, hh, rfl⟩, rfl⟩
    change shift (v + f * h) ∈ U
    rw [shift_add, shift_mul]
    refine U.add_mem (Submodule.mem_sup_left (hV v hv)) ?_
    refine U.add_mem (Submodule.mem_sup_right ⟨shift h, hW h hh, rfl⟩) ?_
    refine Submodule.mem_sup_left ?_
    rw [← op_smul_def]
    exact V.smul_mem _ (hV f hfV)
  exact ⟨U, hUfin, hUstable, Submodule.mem_sup_right ⟨g, hgW, rfl⟩⟩

/-- Lemma `(L)Productandinverse` (2) (`L363–372`): the inverse of an invertible
`σ`-recognizable twisted series is `σ`-recognizable. -/
theorem IsRecognizable.inv_of_unit {K : Type*} [Field K] {σ : K →+* K} {f : SkewSeries K σ}
    (hf : IsRecognizable f) {u : (SkewSeries K σ)ˣ} (hu : (u : SkewSeries K σ) = f) :
    IsRecognizable (↑u⁻¹ : SkewSeries K σ) := by
  have h1f : IsRecognizable (1 - f) := isRecognizable_one.sub hf
  rw [isRecognizable_iff_mem_finiteDimensional_stable] at h1f ⊢
  obtain ⟨V, hVfin, hV, h1fV⟩ := h1f
  let mulL : SkewSeries K σ →ₗ[Kᵐᵒᵖ] SkewSeries K σ :=
    { toFun := fun h ↦ (↑u⁻¹ : SkewSeries K σ) * h
      map_add' := fun x y ↦ mul_add (↑u⁻¹ : SkewSeries K σ) x y
      map_smul' := fun c h ↦ by
        rw [← op_unop c, RingHom.id_apply, op_smul_def, op_smul_def, mul_assoc] }
  let K1 : Submodule Kᵐᵒᵖ (SkewSeries K σ) := Submodule.span Kᵐᵒᵖ {(1 : SkewSeries K σ)}
  let U : Submodule Kᵐᵒᵖ (SkewSeries K σ) := K1 ⊔ V.map mulL
  have hK1fin : FiniteDimensional Kᵐᵒᵖ K1 :=
    Module.Finite.span_of_finite Kᵐᵒᵖ (Set.finite_singleton 1)
  have hUfin : FiniteDimensional Kᵐᵒᵖ U :=
    @Submodule.finiteDimensional_sup Kᵐᵒᵖ (SkewSeries K σ) _ _ _ _ _
      hK1fin (Module.Finite.map V mulL)
  have hUstable : IsShiftStable (U : Set (SkewSeries K σ)) := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, y, ⟨h, hh, rfl⟩, rfl⟩
    change shift (a + (↑u⁻¹ : SkewSeries K σ) * h) ∈ U
    rw [shift_add]
    have ha0 : shift a = 0 := by
      rw [Submodule.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [← op_unop c, shift_op_smul, shift_one, smul_zero]
    rw [ha0, zero_add, shift_mul]
    refine U.add_mem (Submodule.mem_sup_right ⟨shift h, hV h hh, rfl⟩) ?_
    have hshift_uinv : shift (↑u⁻¹ : SkewSeries K σ) =
        (↑u⁻¹ : SkewSeries K σ) * shift (1 - f) *
          Ring.SkewFormalPowerSeries.C (σ ((↑u⁻¹ : SkewSeries K σ).coeff 0)) := by
      rw [shift_inv_of_unit hu, shift_sub, shift_one, zero_sub, mul_neg, neg_mul]
    have hrew : shift (↑u⁻¹ : SkewSeries K σ) *
          Ring.SkewFormalPowerSeries.C (σ (h.coeff 0)) =
        op (σ ((↑u⁻¹ : SkewSeries K σ).coeff 0) * σ (h.coeff 0)) • mulL (shift (1 - f)) := by
      change shift (↑u⁻¹ : SkewSeries K σ) * Ring.SkewFormalPowerSeries.C (σ (h.coeff 0)) =
        ((↑u⁻¹ : SkewSeries K σ) * shift (1 - f)) *
          Ring.SkewFormalPowerSeries.C (σ ((↑u⁻¹ : SkewSeries K σ).coeff 0) * σ (h.coeff 0))
      rw [hshift_uinv, map_mul, mul_assoc]
    rw [hrew]
    exact U.smul_mem _ (Submodule.mem_sup_right ⟨shift (1 - f), hV _ h1fV, rfl⟩)
  have huinv_mem : (↑u⁻¹ : SkewSeries K σ) ∈ U := by
    have heq : (↑u⁻¹ : SkewSeries K σ) = 1 + (↑u⁻¹ : SkewSeries K σ) * (1 - f) := by
      rw [mul_sub, mul_one, ← hu, Units.inv_mul, add_sub_cancel]
    rw [heq]
    exact U.add_mem (Submodule.mem_sup_left (Submodule.subset_span rfl))
      (Submodule.mem_sup_right ⟨1 - f, h1fV, rfl⟩)
  exact ⟨U, hUfin, hUstable, huinv_mem⟩

private lemma fin_sum_split_equiv {n : ℕ} {M : Type*} [AddCommMonoid M]
    (i₀ : Fin (n + 1)) (e : Fin n ≃ {i : Fin (n + 1) // i ≠ i₀}) (F : Fin (n + 1) → M) :
    ∑ i : Fin (n + 1), F i = F i₀ + ∑ k : Fin n, F (e k).1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  refine (Finset.sum_bij (fun k _ ↦ (e k).1)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨(e k).2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.injective (Subtype.ext h))
    (fun i hi ↦ ⟨e.symm ⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _,
      congrArg Subtype.val (e.apply_symm_apply _)⟩)
    fun _ _ ↦ rfl).symm

private lemma linearIndependent_comp_ringHom {K L I : Type*} [Field K] [Field L]
    (φ : K →+* L) :
    ∀ (n : ℕ) (f : Fin n → I → K),
      LinearIndependent K f → LinearIndependent L (fun i x ↦ φ (f i x))
  | 0, _, _ => linearIndependent_empty_type
  | n + 1, f, hf => by
    rw [Fintype.linearIndependent_iff]
    intro d hd i₀
    by_contra hi₀
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, f i₀ x₀ ≠ 0 := by
      by_contra h; push Not at h; exact hf.ne_zero i₀ (funext h)
    let e : Fin n ≃ {i : Fin (n + 1) // i ≠ i₀} :=
      Equiv.ofBijective (fun j ↦ ⟨i₀.succAbove j, Fin.succAbove_ne i₀ j⟩)
        ⟨fun a b h ↦ Fin.succAbove_right_injective (congrArg Subtype.val h), fun ⟨i, hi⟩ ↦ by
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi; exact ⟨j, rfl⟩⟩
    let g : Fin n → I → K := fun j x ↦
      f (e j).1 x - (f (e j).1 x₀ / f i₀ x₀) * f i₀ x
    have hg_ind : LinearIndependent K g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      let c_full : Fin (n + 1) → K := fun i ↦
        if hi : i = i₀ then -(∑ k : Fin n, c k * (f (e k).1 x₀ / f i₀ x₀))
        else c (e.symm ⟨i, hi⟩)
      have hsum_full : ∑ i : Fin (n + 1), c_full i • f i = 0 := by
        ext x
        have hcx := congrFun hc x
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g] at hcx ⊢
        rw [fin_sum_split_equiv i₀ e (fun i ↦ c_full i * f i x)]
        have hsum_e : ∑ k : Fin n, c_full (e k).1 * f (e k).1 x =
            ∑ k : Fin n, c k * f (e k).1 x :=
          Finset.sum_congr rfl fun k _ ↦ by simp [c_full, (e k).2]
        rw [hsum_e]
        simp only [c_full, dite_true, neg_mul, Finset.sum_mul]
        calc
          -(∑ k : Fin n, c k * (f (e k).1 x₀ / f i₀ x₀) * f i₀ x) +
              ∑ k : Fin n, c k * f (e k).1 x
              = ∑ k : Fin n, c k * (f (e k).1 x - (f (e k).1 x₀ / f i₀ x₀) * f i₀ x) := by
                rw [add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = 0 := hcx
      simpa [c_full, (e j).2] using Fintype.linearIndependent_iff.mp hf c_full hsum_full (e j).1
    have hdx₀ : d i₀ * φ (f i₀ x₀) + ∑ k : Fin n, d (e k).1 * φ (f (e k).1 x₀) = 0 := by
      have hx := congrFun hd x₀
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
      rwa [fin_sum_split_equiv i₀ e (fun i ↦ d i * φ (f i x₀))] at hx
    have hdi₀_eq : d i₀ = -∑ k : Fin n, d (e k).1 * φ (f (e k).1 x₀ / f i₀ x₀) := by
      apply mul_right_cancel₀ ((map_ne_zero_iff φ φ.injective).mpr hx₀)
      rw [neg_mul, Finset.sum_mul]
      have hrew : ∑ k : Fin n, d (e k).1 * φ (f (e k).1 x₀ / f i₀ x₀) * φ (f i₀ x₀) =
          ∑ k : Fin n, d (e k).1 * φ (f (e k).1 x₀) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc, ← map_mul, div_mul_cancel₀ _ hx₀]
      rw [hrew]
      exact eq_neg_of_add_eq_zero_left hdx₀
    have hd_sub : ∑ k : Fin n, d (e k).1 • (fun x ↦ φ (g k x)) = 0 := by
      ext x
      have hx := congrFun hd x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, g, map_sub, map_mul]
        at hx ⊢
      rw [fin_sum_split_equiv i₀ e (fun i ↦ d i * φ (f i x)), hdi₀_eq, neg_mul, Finset.sum_mul,
        add_comm, ← sub_eq_add_neg] at hx
      calc
        ∑ k : Fin n, d (e k).1 * (φ (f (e k).1 x) - φ (f (e k).1 x₀ / f i₀ x₀) * φ (f i₀ x))
            = ∑ k : Fin n, d (e k).1 * φ (f (e k).1 x) -
                ∑ k : Fin n, d (e k).1 * φ (f (e k).1 x₀ / f i₀ x₀) * φ (f i₀ x) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ = 0 := hx
    have hIH := Fintype.linearIndependent_iff.mp
      (linearIndependent_comp_ringHom φ n g hg_ind) (fun k ↦ d (e k).1) hd_sub
    rw [hdi₀_eq] at hi₀
    simp [hIH] at hi₀

private lemma exists_min_poly_coeff_ne_zero {K : Type*} [Field K] {σ : K →+* K}
    {P : SkewPoly K σ} (hP : P ≠ 0) :
    ∃ k : ℕ, P.coeff k ≠ 0 ∧ ∀ j < k, P.coeff j = 0 := by
  classical
  have hex : ∃ k : ℕ, P.coeff k ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP (TauCeti.OreExtension.ext fun m ↦ by simp [hall m])
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj)⟩

private lemma exists_max_nat_le (P : ℕ → Prop) (n : ℕ) (h0 : P 0) :
    ∃ r ≤ n, P r ∧ ∀ m, r < m → m ≤ n → ¬ P m := by
  induction n with
  | zero => exact ⟨0, le_rfl, h0, fun m hm0 hmn ↦ by omega⟩
  | succ n ih =>
    by_cases hn : P (n + 1)
    · exact ⟨n + 1, le_rfl, hn, fun m hm1 hmn ↦ by omega⟩
    · obtain ⟨r, hrn, hrP, hrmax⟩ := ih
      refine ⟨r, Nat.le_succ_of_le hrn, hrP, fun m hrm hmn hmP ↦ ?_⟩
      by_cases hmeq : m = n + 1
      · exact hn (hmeq ▸ hmP)
      · exact hrmax m hrm (by omega) hmP

private def tailSeq {K : Type*} [Ring K] (σ : K →+* K) (f : SkewSeries K σ) (N₀ len : ℕ) :
    Fin len → ℕ → K :=
  fun j m ↦ (σ^[j.1]) (f.coeff (N₀ + (len - 1 - j.1) + m))

private lemma isRational_exists_coeff_zero_eq_one {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} (hf : IsRational f) :
    ∃ P Q : SkewPoly K σ, P.coeff 0 = 1 ∧ polyToSeries K σ P * f = polyToSeries K σ Q := by
  rw [isRational_iff] at hf
  obtain ⟨P, Q, hP, hPQ⟩ := hf
  obtain ⟨k, hk_ne, hk_min⟩ := exists_min_poly_coeff_ne_zero hP
  have hk_le : k ≤ P.natDegree := by
    by_contra hlt
    exact hk_ne (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hlt))
  let p := P.natDegree - k
  let N₀ := Q.natDegree + 1
  have hrel0 : ∀ m : ℕ,
      ∑ i : Fin (p + 1), P.coeff (k + i.1) * (σ ^ k) (tailSeq σ f N₀ (p + 1) i m) = 0 := by
    intro m
    let n := N₀ + k + p + m
    have hQ0 : (polyToSeries K σ Q).coeff n = 0 := by
      rw [coeff_polyToSeries]
      exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP0 := congrArg (fun g : SkewSeries K σ ↦ g.coeff n) hPQ
    rw [hQ0, Ring.SkewFormalPowerSeries.coeff_mul] at hP0
    let emb : Fin (p + 1) → ℕ × ℕ := fun i ↦ (k + i.1, n - (k + i.1))
    let S : Finset (ℕ × ℕ) := Finset.univ.image emb
    have hS_sub : S ⊆ Finset.antidiagonal n := by
      rintro ij hij
      rcases Finset.mem_image.mp hij with ⟨i, _, rfl⟩
      rw [Finset.mem_antidiagonal]
      dsimp only [emb]; omega
    have hS_zero : ∀ ij ∈ Finset.antidiagonal n, ij ∉ S →
        (polyToSeries K σ P).coeff ij.1 * (σ^[ij.1]) (f.coeff ij.2) = 0 := by
      intro ij hij hnot
      rw [Finset.mem_antidiagonal] at hij
      rw [coeff_polyToSeries]
      by_cases h1 : ij.1 < k
      · rw [hk_min ij.1 h1, zero_mul]
      · by_cases h2 : P.natDegree < ij.1
        · rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt h2, zero_mul]
        · exfalso
          refine hnot (Finset.mem_image.mpr ⟨⟨ij.1 - k, by omega⟩, Finset.mem_univ _, ?_⟩)
          ext <;> simp [emb] <;> omega
    rw [(Finset.sum_subset hS_sub hS_zero).symm, Finset.sum_image] at hP0
    · rw [← hP0]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [coeff_polyToSeries, ringHom_pow_apply]
      have hidx : n - (k + i.1) = N₀ + (p + 1 - 1 - i.1) + m := by omega
      simp only [emb, tailSeq, hidx, Function.iterate_add_apply]
    · intro i _ j _ hij
      exact Fin.ext (by have := congrArg Prod.fst hij; dsimp [emb] at this; omega)
  have htail0 : ¬ LinearIndependent K (tailSeq σ f N₀ (p + 1)) := by
    intro hind
    have hind' := linearIndependent_comp_ringHom (σ ^ k) (p + 1) (tailSeq σ f N₀ (p + 1)) hind
    have hzero := Fintype.linearIndependent_iff.mp hind' (fun i ↦ P.coeff (k + i.1))
      (funext fun m ↦ by simpa [Finset.sum_apply, smul_eq_mul] using hrel0 m) ⟨0, Nat.succ_pos p⟩
    exact hk_ne (by simpa using hzero)
  obtain ⟨r, hr_le, hr_dep, hr_max⟩ :=
    exists_max_nat_le (fun r ↦ ¬ LinearIndependent K (tailSeq σ f N₀ (p + 1 - r))) p htail0
  by_cases hrp : r = p
  · subst hrp
    have hlen1 : p + 1 - p = 1 := by omega
    have hf0 : ∀ m : ℕ, f.coeff (N₀ + m) = 0 := by
      intro m
      rw [Fintype.linearIndependent_iff] at hr_dep
      push Not at hr_dep
      obtain ⟨c, hc, j₀, hj₀⟩ := hr_dep
      have hj0 : j₀ = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj0
      have hcm := congrFun hc m
      have hsum : ∑ i : Fin (p + 1 - p), c i * tailSeq σ f N₀ (p + 1 - p) i m =
          c ⟨0, by omega⟩ * f.coeff (N₀ + m) := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp [tailSeq]
        · intro i _ hi; exfalso; exact hi (Fin.ext (by omega))
        · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcm
      rw [hsum] at hcm
      exact (mul_eq_zero.mp hcm).resolve_left hj₀
    have hpoly : polyToSeries K σ 1 * f ∈ Set.range (polyToSeries K σ) := by
      rw [mem_range_polyToSeries_iff]
      refine ⟨N₀, fun n hn ↦ ?_⟩
      rw [map_one, one_mul, show n = N₀ + (n - N₀) by omega]
      exact hf0 (n - N₀)
    obtain ⟨Q₁, hQ₁⟩ := hpoly
    exact ⟨1, Q₁, by simp [← coeff_polyToSeries (K := K) (σ := σ)], hQ₁.symm⟩
  · have hr_lt : r < p := lt_of_le_of_ne hr_le hrp
    obtain ⟨q, hq_pos, hlen_r, hlen_r1⟩ :
        ∃ q : ℕ, 0 < q ∧ p + 1 - r = q + 1 ∧ p + 1 - (r + 1) = q :=
      ⟨p - r, by omega, by omega, by omega⟩
    have hr1_ind : LinearIndependent K (tailSeq σ f N₀ q) := by
      rw [← hlen_r1]
      by_contra hdep1
      exact hr_max (r + 1) (Nat.lt_succ_self r) (by omega) hdep1
    have hr_dep' : ¬ LinearIndependent K (tailSeq σ f N₀ (q + 1)) := hlen_r ▸ hr_dep
    rw [Fintype.linearIndependent_iff] at hr_dep'
    push Not at hr_dep'
    obtain ⟨d, hd_sum, j₀, hj₀⟩ := hr_dep'
    have htail_succ : ∀ (j : Fin q) (m : ℕ),
        tailSeq σ f N₀ (q + 1) j.succ m = σ (tailSeq σ f N₀ q j m) := by
      intro j m
      simp only [tailSeq, Fin.val_succ, show q + 1 - 1 - (j.1 + 1) = q - 1 - j.1 by omega,
        Function.iterate_succ_apply']
    have hd0 : d 0 ≠ 0 := by
      intro hd0_zero
      let d' : Fin q → K := fun j ↦ d j.succ
      have hd'_sum : ∑ j : Fin q, d' j • (fun m ↦ σ (tailSeq σ f N₀ q j m)) = 0 := by
        ext m
        have hm := congrFun hd_sum m
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm ⊢
        rw [Fin.sum_univ_succ, hd0_zero, zero_mul, zero_add] at hm
        rw [← hm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [htail_succ j m]
      have hd'_zero := Fintype.linearIndependent_iff.mp
        (linearIndependent_comp_ringHom σ q (tailSeq σ f N₀ q) hr1_ind) d' hd'_sum
      apply hj₀
      refine Fin.cases hd0_zero (fun j ↦ hd'_zero j) j₀
    let P₁ : SkewPoly K σ := 1 + ∑ j : Fin q,
      TauCeti.OreExtension.monomial (j.1 + 1) (d j.succ / d 0)
    have hP₁s : polyToSeries K σ P₁ = 1 + ∑ j : Fin q,
        Ring.SkewFormalPowerSeries.C (d j.succ / d 0) *
          Ring.SkewFormalPowerSeries.X ^ (j.1 + 1) := by
      simp [P₁, map_add, map_sum, polyToSeries_monomial]
    have hP₁_coeff0 : P₁.coeff 0 = 1 := by
      rw [← coeff_polyToSeries (K := K) (σ := σ) P₁ 0, hP₁s,
        Ring.SkewFormalPowerSeries.coeff_add, Ring.SkewFormalPowerSeries.coeff_one, coeff_sum]
      simp
    have hP₁_mul : polyToSeries K σ P₁ * f ∈ Set.range (polyToSeries K σ) := by
      rw [mem_range_polyToSeries_iff]
      refine ⟨N₀ + q, fun n hn ↦ ?_⟩
      let m := n - (N₀ + q)
      rw [show n = N₀ + q + m by omega, hP₁s, add_mul, one_mul, Finset.sum_mul,
        Ring.SkewFormalPowerSeries.coeff_add, coeff_sum]
      have hterm0 : f.coeff (N₀ + q + m) = (d 0 / d 0) * tailSeq σ f N₀ (q + 1) 0 m := by
        rw [div_self hd0, one_mul]; simp [tailSeq]
      have htermj : ∀ j : Fin q,
          (Ring.SkewFormalPowerSeries.C (d j.succ / d 0) *
            Ring.SkewFormalPowerSeries.X ^ (j.1 + 1) * f).coeff (N₀ + q + m) =
          (d j.succ / d 0) * tailSeq σ f N₀ (q + 1) j.succ m := by
        intro j
        rw [mul_assoc, coeff_C_mul', coeff_X_pow_mul']
        have hle : j.1 + 1 ≤ N₀ + q + m := by omega
        rw [ite_eq_left_iff.mpr fun h ↦ (h hle).elim]
        have hidx : N₀ + q + m - (j.1 + 1) = N₀ + (q + 1 - 1 - (j.succ).1) + m := by
          simp; omega
        rw [hidx]; rfl
      rw [hterm0]
      simp_rw [htermj, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum, ← mul_add]
      have hm := congrFun hd_sum m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
      rw [Fin.sum_univ_succ] at hm
      rw [hm, mul_zero]
    obtain ⟨Q₁, hQ₁⟩ := hP₁_mul
    exact ⟨P₁, Q₁, hP₁_coeff0, hQ₁.symm⟩

/-- Theorem `(T)RecognizableRational` (`L374–384`): a twisted series `f ∈ K[[T; σ]]` is
rational if and only if it is `σ`-recognizable. -/
theorem isRational_iff_isRecognizable {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} : IsRational f ↔ IsRecognizable f := by
  refine ⟨?_, ?_⟩
  · intro hf
    obtain ⟨P, Q, hP0, hPQ⟩ := isRational_exists_coeff_zero_eq_one hf
    have hPu : IsUnit (polyToSeries K σ P) := by
      rw [Ring.SkewFormalPowerSeries.isUnit_iff_constantCoeff, coeff_polyToSeries, hP0]
      exact isUnit_one
    obtain ⟨u, hu⟩ := hPu
    have hf_eq : f = (↑u⁻¹ : SkewSeries K σ) * polyToSeries K σ Q := by
      calc
        f = (↑u⁻¹ : SkewSeries K σ) * (polyToSeries K σ P * f) := by
            rw [← mul_assoc, ← hu, Units.inv_mul, one_mul]
        _ = (↑u⁻¹ : SkewSeries K σ) * polyToSeries K σ Q := by rw [hPQ]
    rw [hf_eq]
    exact ((IsRecognizable.polyToSeries P).inv_of_unit hu).mul (IsRecognizable.polyToSeries Q)
  · rintro ⟨m, R, hR⟩
    let M : Matrix (Fin m) (Fin m) (SkewSeries K σ) :=
      R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ)
    have hM0 : ∀ i j, (M i j).coeff 0 = 0 := fun i j ↦ by
      change ((R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) :
          Matrix (Fin m) (Fin m) (SkewSeries K σ)) i j).coeff 0 = 0
      rw [Matrix.mul_apply, coeff_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [Matrix.scalar_apply]
      · simp [Matrix.scalar_apply, hkj]
    have hMrat : ∀ i j, IsRational (M i j) := fun i j ↦ by
      change IsRational ((R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) :
          Matrix (Fin m) (Fin m) (SkewSeries K σ)) i j)
      rw [Matrix.mul_apply]
      refine Finset.sum_induction _ IsRational (fun _ _ ha hb ↦ ha.add hb) isRational_zero
        fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simpa [Matrix.scalar_apply] using (isRational_C (R.A i k)).mul isRational_X
      · simp [Matrix.scalar_apply, hkj]
    obtain ⟨u, hu⟩ := isUnit_one_sub_matrix_of_coeff_zero M hM0
    have hinv_rat := isRational_entries_inv_one_sub m M hM0 hMrat hu
    have hu' : (u : Matrix (Fin m) (Fin m) (SkewSeries K σ)) =
        1 - R.A.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
          Matrix.scalar (Fin m) (Ring.SkewFormalPowerSeries.X : SkewSeries K σ) := hu
    have heval := evalSeries_eq_inv_one_sub R hu'
    have hf_eq : f = (R.X.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ) *
        (↑u⁻¹ : Matrix (Fin m) (Fin m) (SkewSeries K σ)) *
        R.Y.map (Ring.SkewFormalPowerSeries.C : K →+* SkewSeries K σ)) 0 0 := by
      rw [isRep_iff_eq_evalSeries.mp hR]
      exact (congrFun (congrFun heval 0) 0).symm
    rw [hf_eq, Matrix.mul_apply]
    refine Finset.sum_induction _ IsRational (fun _ _ ha hb ↦ ha.add hb) isRational_zero
      fun j _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_induction _ IsRational (fun _ _ ha hb ↦ ha.add hb) isRational_zero
      fun i _ ↦ ?_
    simp only [Matrix.map_apply]
    exact ((isRational_C (R.X 0 i)).mul (hinv_rat i j)).mul (isRational_C (R.Y j 0))

end MainEquivalence

end Papers.arxiv_2202_11131
