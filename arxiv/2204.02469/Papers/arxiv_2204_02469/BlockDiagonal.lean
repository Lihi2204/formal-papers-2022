module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Hamza, Hassan Issa, "Generalized
   Numerical Radius Inequalities for Schatten p-Norms", arXiv:2204.02469,
   https://arxiv.org/abs/2204.02469. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.PNumericalRadius
public import PaperLib.Analysis.Matrix.PartitionedSchatten

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Preliminaries and General 2×2 Block-Matrix Numerical Radius Inequalities (`arXiv:2204.02469`)

Formalization of Sections 1–2 of Jana Hamza and Hassan Issa, *"Generalized Numerical Radius
Inequalities for Schatten p-Norms"* (`arXiv:2204.02469`, 2022), inside `Papers.arxiv_2204_02469`.

## Main declarations

- **Section 1 — Unitarily invariant direct-sum, off-diagonal, and unitary-invariance identities**:
  `schattenNorm_unitary_mul_unitary`,
  `unitarilyInvariantSeminorm_fromBlocks_diag_conjTranspose`,
  `schattenNorm_fromBlocks_diag_conjTranspose`, `unitarilyInvariantSeminorm_fromBlocks_offDiag`,
  `schattenNorm_fromBlocks_offDiag`, `schattenNorm_fromBlocks_diag`,
  `schattenNorm_fromBlocks_diag_self`.
- **Section 1 — Seminorm and Schatten `p`-numerical radius properties & Bhatia–Kittaneh
  inequalities**:
  `seminormNumericalRadius_l2Op_eq_numericalRadius`, `pNumericalRadius_eq_seminormNumericalRadius`,
  `seminormNumericalRadius_eq_sSup_exp_angle`, `pNumericalRadius_eq_sSup_exp_angle`,
  `property_seminormNumericalRadius_selfAdjoint`, `property_pNumericalRadius_selfAdjoint`,
  `property_seminormNumericalRadius_weaklyUnitarilyInvariant`,
  `property_pNumericalRadius_weaklyUnitarilyInvariant`,
  `property_seminormNumericalRadius_eq_zero_iff`, `bhatia_kittaneh_block_two_le`,
  `bhatia_kittaneh_block_le_two`, `pNumericalRadius_fromBlocks_offDiag_self`.
- **Section 2 general `2 × 2` block inequalities**:
  `pNumericalRadius_fromBlocks_offDiag_eq_sSup`, `pNumericalRadius_fromBlocks_diag_le`,
  `pNumericalRadius_rpow_fromBlocks_le_two_le`, `pNumericalRadius_rpow_fromBlocks_le_one_to_two`.
- **Non-vacuity and sharpness witnesses**:
  `pNumericalRadius_rpow_fromBlocks_two_le_eq_witness`,
  `pNumericalRadius_fromBlocks_nontrivial_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2204.02469v1`, Sections 1–2):
- Section 1 preliminaries (Schatten unitary invariance and `ω_N` / `ω_p` characterizations):
  `schattenNorm_unitary_mul_unitary`, `seminormNumericalRadius_l2Op_eq_numericalRadius`,
  `pNumericalRadius_eq_seminormNumericalRadius`, `seminormNumericalRadius_eq_sSup_exp_angle`,
  `pNumericalRadius_eq_sSup_exp_angle`.
- Eq. (1.1): `unitarilyInvariantSeminorm_fromBlocks_diag_conjTranspose`,
  `schattenNorm_fromBlocks_diag_conjTranspose`.
- Eq. (1.2): `unitarilyInvariantSeminorm_fromBlocks_offDiag`, `schattenNorm_fromBlocks_offDiag`.
- Eqs. (1.3)–(1.4): `schattenNorm_fromBlocks_diag`,
  `schattenNorm_fromBlocks_diag_self`.
- Property 1.1: `property_seminormNumericalRadius_selfAdjoint`,
  `property_pNumericalRadius_selfAdjoint`,
  `property_seminormNumericalRadius_weaklyUnitarilyInvariant`,
  `property_pNumericalRadius_weaklyUnitarilyInvariant`,
  `property_seminormNumericalRadius_eq_zero_iff`.
- Theorem 1.2 (Eqs. (1.5)–(1.6)): `bhatia_kittaneh_block_two_le`,
  `bhatia_kittaneh_block_le_two`.
- Lemma 1.3: `pNumericalRadius_fromBlocks_offDiag_self`.
- Lemma 2.1: `pNumericalRadius_fromBlocks_offDiag_eq_sSup`.
- Proposition 2.2: `pNumericalRadius_fromBlocks_diag_le`.
- Theorem 2.3 (Eqs. (2.1)–(2.2)): `pNumericalRadius_rpow_fromBlocks_le_two_le`,
  `pNumericalRadius_rpow_fromBlocks_le_one_to_two`.

## Formalization notes

- In Theorem 2.3 (Eq. (2.1), `main.tex`, lines 284 and 322–343), the first
  factor for `2 ≤ p` is written `1 / 2^(p - 2)` instead of `2^(p - 2) = 1 / 2^(2 - p)`.
  `pNumericalRadius_rpow_fromBlocks_le_two_le` formalizes the corrected factor `2^(p - 2)` (see
  `README.md#formalization-notes` and `ErrataCounterexamples.lean` for the `Fin 2 ⊕ Fin 2`
  counterexample).
- In Lemma 1.3 (`main.tex`, line 179), `A` is listed in the binder `Let A, B ∈ M_n(ℂ)`
  though unused in the identity; `pNumericalRadius_fromBlocks_offDiag_self` omits the unused `A`.

## Axioms

Proved in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Matrix
open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder ComplexStarModule

namespace Papers.arxiv_2204_02469

private lemma mul_sSup_of_pos {S : Set ℝ} (hS : S.Nonempty) (hBdd : BddAbove S)
    {c : ℝ} (hc : 0 < c) :
    sSup { c * r | r ∈ S } = c * sSup S := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (let ⟨r, hr⟩ := hS; ⟨c * r, r, hr, rfl⟩) ?_
    rintro _ ⟨r, hr, rfl⟩
    exact mul_le_mul_of_nonneg_left (le_csSup hBdd hr) hc.le
  · refine (le_div_iff₀' hc).mp (csSup_le hS fun r hr ↦ ?_)
    refine (le_div_iff₀' hc).mpr (le_csSup ?_ ⟨r, hr, rfl⟩)
    rcases hBdd with ⟨M, hM⟩
    exact ⟨c * M, by rintro _ ⟨s, hs, rfl⟩; exact mul_le_mul_of_nonneg_left (hM hs) hc.le⟩

private lemma two_rpow_one_div_sub_one {p : ℝ} :
    (2 : ℝ) ^ (1 / p - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / p) := by
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

private lemma star_exp_ofReal_mul_I (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [neg_mul]

private lemma realPart_fromBlocks_offDiag {m₁ m₂ : Type*} (c : ℂ)
    (A : Matrix m₁ m₂ ℂ) (B : Matrix m₂ m₁ ℂ) :
    (1 / 2 : ℂ) • (c • Matrix.fromBlocks 0 A B 0 + (c • Matrix.fromBlocks 0 A B 0)ᴴ) =
      (1 / 2 : ℂ) • Matrix.fromBlocks 0 (c • A + star c • Bᴴ) (c • B + star c • Aᴴ) 0 := by
  rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
  ext (i | i) (j | j) <;> simp

/-! ### Section 1: Preliminaries, Property of `ω_N`, and Bhatia–Kittaneh Inequalities -/

section Section1

/-- Unitary invariance of the Schatten `p`-norm: `‖U A V‖_p = ‖A‖_p` for unitaries `U` and `V`. -/
theorem schattenNorm_unitary_mul_unitary
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (p : ℝ) (U : Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) (V : Matrix.unitaryGroup n ℂ) :
    Matrix.schattenNorm p ((U : Matrix m m ℂ) * A * (V : Matrix n n ℂ)) =
      Matrix.schattenNorm p A := by
  rw [Matrix.schattenNorm_mul_unitary, Matrix.schattenNorm_unitary_mul]

/-- Every unitarily invariant seminorm takes equal values on `A ⊕ Aᴴ` and `A ⊕ A`. -/
theorem unitarilyInvariantSeminorm_fromBlocks_diag_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n]
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (n ⊕ n)) (EuclideanSpace ℂ (n ⊕ n)))
    (A : Matrix n n ℂ) :
    N (Matrix.fromBlocks A 0 0 Aᴴ).toEuclideanLin =
      N (Matrix.fromBlocks A 0 0 A).toEuclideanLin :=
  N.map_fromBlocks_diag_conjTranspose A

/-- For `p > 0`, `‖A ⊕ Aᴴ‖_p = ‖A ⊕ A‖_p`. -/
theorem schattenNorm_fromBlocks_diag_conjTranspose
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix n n ℂ) :
    Matrix.schattenNorm p (Matrix.fromBlocks A 0 0 Aᴴ) =
      Matrix.schattenNorm p (Matrix.fromBlocks A 0 0 A) :=
  Matrix.schattenNorm_fromBlocks_diag_conjTranspose hp A

/-- Every unitarily invariant seminorm takes equal values on `A ⊕ B` and `[[0, A], [B, 0]]`. -/
theorem unitarilyInvariantSeminorm_fromBlocks_offDiag
    {n : Type*} [Fintype n] [DecidableEq n]
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ
      (EuclideanSpace ℂ (n ⊕ n)) (EuclideanSpace ℂ (n ⊕ n)))
    (A B : Matrix n n ℂ) :
    N (Matrix.fromBlocks A 0 0 B).toEuclideanLin =
      N (Matrix.fromBlocks 0 A B 0).toEuclideanLin :=
  (N.map_fromBlocks_offDiag A B).symm

/-- `‖A ⊕ B‖_p = ‖[[0, A], [B, 0]]‖_p`. -/
theorem schattenNorm_fromBlocks_offDiag
    {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (A B : Matrix n n ℂ) :
    Matrix.schattenNorm p (Matrix.fromBlocks A 0 0 B) =
      Matrix.schattenNorm p (Matrix.fromBlocks 0 A B 0) :=
  (Matrix.schattenNorm_fromBlocks_offDiag p A B).symm

/-- Direct-sum Schatten identity `‖A ⊕ B‖_p = (‖A‖_p^p + ‖B‖_p^p)^(1 / p)` for `p > 0`. -/
theorem schattenNorm_fromBlocks_diag
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A B : Matrix n n ℂ) :
    Matrix.schattenNorm p (Matrix.fromBlocks A 0 0 B) =
      (Matrix.schattenNorm p A ^ p + Matrix.schattenNorm p B ^ p) ^ (1 / p) :=
  Matrix.schattenNorm_fromBlocks_diag hp A B

/-- Doubled direct-sum Schatten identity `‖A ⊕ A‖_p = 2^(1 / p) * ‖A‖_p` for `p > 0`. -/
theorem schattenNorm_fromBlocks_diag_self
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (A : Matrix n n ℂ) :
    Matrix.schattenNorm p (Matrix.fromBlocks A 0 0 A) =
      (2 : ℝ) ^ (1 / p) * Matrix.schattenNorm p A :=
  Matrix.schattenNorm_fromBlocks_diag_self hp A

/-- When `N` agrees with the `ℓ²` operator norm, `ω_N(A)` equals the numerical radius `w(A)`. -/
theorem seminormNumericalRadius_l2Op_eq_numericalRadius
    {n : Type*} [Fintype n] [DecidableEq n]
    (N : Seminorm ℂ (Matrix n n ℂ)) (hN : ∀ X : Matrix n n ℂ, N X = ‖X‖) (A : Matrix n n ℂ) :
    Matrix.seminormNumericalRadius N A = A.numericalRadius := by
  rw [Matrix.seminormNumericalRadius_def, Matrix.numericalRadius_eq_sSup_l2_opNorm_realPart]
  simp only [hN]

/-- For `p ≥ 1`, the seminorm numerical radius of the Schatten `p`-seminorm equals `ω_p(A)`. -/
theorem pNumericalRadius_eq_seminormNumericalRadius
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 1 ≤ p) (A : Matrix n n ℂ) :
    Matrix.seminormNumericalRadius (Matrix.schattenSeminorm n p hp) A =
      Matrix.pNumericalRadius p A :=
  Matrix.seminormNumericalRadius_schattenSeminorm hp A

/-- Real-angle characterization `ω_N(A) = sup_{θ ∈ ℝ} N(ℜ(e^{iθ} A))`. -/
theorem seminormNumericalRadius_eq_sSup_exp_angle {n : Type*}
    (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    Matrix.seminormNumericalRadius N A =
      sSup { N (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) | θ : ℝ } :=
  Matrix.seminormNumericalRadius_eq_sSup_exp_angle N A

/-- Real-angle characterization `ω_p(A) = sup_{θ ∈ ℝ} ‖ℜ(e^{iθ} A)‖_p`. -/
theorem pNumericalRadius_eq_sSup_exp_angle
    {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (A : Matrix n n ℂ) :
    Matrix.pNumericalRadius p A =
      sSup { Matrix.schattenNorm p (ℜ (Complex.exp ((θ : ℂ) * Complex.I) • A) : Matrix n n ℂ) |
        θ : ℝ } :=
  Matrix.pNumericalRadius_eq_sSup_realPart_exp p A

/-- Self-adjointness of `ω_N`: `ω_N(Aᴴ) = ω_N(A)` for every seminorm `N`. -/
theorem property_seminormNumericalRadius_selfAdjoint {n : Type*}
    (N : Seminorm ℂ (Matrix n n ℂ)) (A : Matrix n n ℂ) :
    Matrix.seminormNumericalRadius N Aᴴ = Matrix.seminormNumericalRadius N A :=
  Matrix.seminormNumericalRadius_conjTranspose N A

/-- Self-adjointness of the `p`-numerical radius: `ω_p(Aᴴ) = ω_p(A)`. -/
theorem property_pNumericalRadius_selfAdjoint
    {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (A : Matrix n n ℂ) :
    Matrix.pNumericalRadius p Aᴴ = Matrix.pNumericalRadius p A :=
  Matrix.pNumericalRadius_conjTranspose p A

/-- Weak unitary invariance of `ω_N`: if `N` is weakly unitarily invariant, so is `ω_N`. -/
theorem property_seminormNumericalRadius_weaklyUnitarilyInvariant
    {n : Type*} [Fintype n] [DecidableEq n]
    (N : Seminorm ℂ (Matrix n n ℂ))
    (hU_inv : ∀ (U : Matrix.unitaryGroup n ℂ) (X : Matrix n n ℂ),
      N ((U : Matrix n n ℂ) * X * (U : Matrix n n ℂ)ᴴ) = N X)
    (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    Matrix.seminormNumericalRadius N ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) =
      Matrix.seminormNumericalRadius N A :=
  Matrix.seminormNumericalRadius_unitary_mul_unitary_conjTranspose N hU_inv U A

/-- Weak unitary invariance of the `p`-numerical radius: `ω_p(U A Uᴴ) = ω_p(A)`. -/
theorem property_pNumericalRadius_weaklyUnitarilyInvariant
    {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (U : Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    Matrix.pNumericalRadius p ((U : Matrix n n ℂ) * A * (U : Matrix n n ℂ)ᴴ) =
      Matrix.pNumericalRadius p A :=
  Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose p U A

/-- Definiteness of `ω_N`: whenever `N` is definite, `ω_N` is a definite norm. -/
theorem property_seminormNumericalRadius_eq_zero_iff {n : Type*}
    (N : Seminorm ℂ (Matrix n n ℂ)) (hdef : ∀ X : Matrix n n ℂ, N X = 0 → X = 0)
    (A : Matrix n n ℂ) :
    Matrix.seminormNumericalRadius N A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ hdef A ?_, fun h ↦ h ▸ Matrix.seminormNumericalRadius_zero N⟩
  have hle := Matrix.half_apply_le_seminormNumericalRadius N A
  rw [h] at hle
  exact le_antisymm (by linarith) (apply_nonneg N A)

/-- **Bhatia–Kittaneh partitioned Schatten inequality (`2 ≤ p`)**:
for an `r × r` block matrix `T`, `r^(2 - p) * ‖T‖_p^p ≤ ∑_{i,j} ‖T_{ij}‖_p^p ≤ ‖T‖_p^p`. -/
theorem bhatia_kittaneh_block_two_le {r : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {p : ℝ} (hp : 2 ≤ p) (T : Matrix (Fin r × m) (Fin r × m) ℂ) :
    (r : ℝ) ^ (2 - p) * Matrix.schattenNorm p T ^ p ≤
        ∑ i : Fin r, ∑ j : Fin r, Matrix.schattenNorm p (Matrix.partitionBlock T i j) ^ p ∧
      ∑ i : Fin r, ∑ j : Fin r, Matrix.schattenNorm p (Matrix.partitionBlock T i j) ^ p ≤
        Matrix.schattenNorm p T ^ p :=
  Matrix.schattenNorm_rpow_block_fin_two_le hp T

/-- **Bhatia–Kittaneh partitioned Schatten inequality (`1 ≤ p ≤ 2`)**:
for an `r × r` block matrix `T`, `‖T‖_p^p ≤ ∑_{i,j} ‖T_{ij}‖_p^p ≤ r^(2 - p) * ‖T‖_p^p`. -/
theorem bhatia_kittaneh_block_le_two {r : ℕ} {m : Type*} [Fintype m] [DecidableEq m]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (T : Matrix (Fin r × m) (Fin r × m) ℂ) :
    Matrix.schattenNorm p T ^ p ≤
        ∑ i : Fin r, ∑ j : Fin r, Matrix.schattenNorm p (Matrix.partitionBlock T i j) ^ p ∧
      ∑ i : Fin r, ∑ j : Fin r, Matrix.schattenNorm p (Matrix.partitionBlock T i j) ^ p ≤
        (r : ℝ) ^ (2 - p) * Matrix.schattenNorm p T ^ p :=
  Matrix.schattenNorm_rpow_block_fin_le_two hp1 hp2 T

/-- Exact `p`-numerical radius of a symmetric off-diagonal block matrix (`p > 0`):
`ω_p [[0, B], [B, 0]] = 2^(1 / p) * ω_p(B)`. -/
theorem pNumericalRadius_fromBlocks_offDiag_self
    {n : Type*} [Fintype n] [DecidableEq n] {p : ℝ} (hp : 0 < p) (B : Matrix n n ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 B B 0) =
      (2 : ℝ) ^ (1 / p) * Matrix.pNumericalRadius p B := by
  have hpoint (c : ℂ) :
      Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • Matrix.fromBlocks 0 B B 0 +
          (c • Matrix.fromBlocks 0 B B 0)ᴴ)) =
        (2 : ℝ) ^ (1 / p) * Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • B + (c • B)ᴴ)) := by
    let H := (1 / 2 : ℂ) • (c • B + (c • B)ᴴ)
    have hH : (1 / 2 : ℂ) • (c • Matrix.fromBlocks 0 B B 0 +
        (c • Matrix.fromBlocks 0 B B 0)ᴴ) = Matrix.fromBlocks 0 H H 0 := by
      rw [realPart_fromBlocks_offDiag]
      ext (i | i) (j | j) <;> simp [H, mul_add]
    rw [hH, Matrix.schattenNorm_fromBlocks_offDiag, Matrix.schattenNorm_fromBlocks_diag_self hp]
  have hS : { Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • Matrix.fromBlocks 0 B B 0 +
      (c • Matrix.fromBlocks 0 B B 0)ᴴ)) | (c : ℂ) (_ : ‖c‖ = 1) } =
      { (2 : ℝ) ^ (1 / p) * r | r ∈
        { Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • B + (c • B)ᴴ)) |
          (c : ℂ) (_ : ‖c‖ = 1) } } := by
    ext r
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, ⟨c, hc, rfl⟩, (hpoint c).symm⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      exact ⟨c, hc, hpoint c⟩
  have hne : { Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • B + (c • B)ᴴ)) |
      (c : ℂ) (_ : ‖c‖ = 1) }.Nonempty := ⟨_, 1, norm_one, rfl⟩
  have hbdd : BddAbove { Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • B + (c • B)ᴴ)) |
      (c : ℂ) (_ : ‖c‖ = 1) } := by
    refine ⟨Matrix.pNumericalRadius p B, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact Matrix.schattenNorm_realPart_le_pNumericalRadius hp B hc
  rw [Matrix.pNumericalRadius_def, Matrix.pNumericalRadius_def, hS]
  exact mul_sSup_of_pos hne hbdd (Real.rpow_pos_of_pos (by norm_num) _)

end Section1

/-! ### Section 2: General `2 × 2` Block Matrix Numerical Radius Inequalities -/

section Section2

/-- Exact `p`-numerical radius of an off-diagonal `2 × 2` block matrix (`p > 0`):
`ω_p [[0, A], [B, 0]] = 2^(1 / p - 1) * sup_{θ ∈ ℝ} ‖e^{iθ} A + e^{-iθ} Bᴴ‖_p`. -/
theorem pNumericalRadius_fromBlocks_offDiag_eq_sSup
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {p : ℝ} (hp : 0 < p) (A : Matrix m₁ m₂ ℂ) (B : Matrix m₂ m₁ ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks 0 A B 0) =
      (2 : ℝ) ^ (1 / p - 1) *
        sSup { Matrix.schattenNorm p
            (Complex.exp ((θ : ℂ) * Complex.I) • A +
              Complex.exp (-(θ : ℂ) * Complex.I) • Bᴴ) | θ : ℝ } := by
  have hexp_conj (w : ℂ) : starRingEnd ℂ (Complex.exp w) = Complex.exp (starRingEnd ℂ w) :=
    (Complex.exp_conj w).symm
  have hpoint (θ : ℝ) :
      Matrix.schattenNorm p ((1 / 2 : ℂ) •
          (Complex.exp ((θ : ℂ) * Complex.I) • Matrix.fromBlocks 0 A B 0 +
            (Complex.exp ((θ : ℂ) * Complex.I) • Matrix.fromBlocks 0 A B 0)ᴴ)) =
        (2 : ℝ) ^ (1 / p - 1) * Matrix.schattenNorm p
          (Complex.exp ((θ : ℂ) * Complex.I) • A + Complex.exp (-(θ : ℂ) * Complex.I) • Bᴴ) := by
    let M : Matrix m₁ m₂ ℂ :=
      Complex.exp ((θ : ℂ) * Complex.I) • A + Complex.exp (-(θ : ℂ) * Complex.I) • Bᴴ
    have hM : (1 / 2 : ℂ) • (Complex.exp ((θ : ℂ) * Complex.I) • Matrix.fromBlocks 0 A B 0 +
        (Complex.exp ((θ : ℂ) * Complex.I) • Matrix.fromBlocks 0 A B 0)ᴴ) =
        (1 / 2 : ℂ) • Matrix.fromBlocks 0 M Mᴴ 0 := by
      rw [realPart_fromBlocks_offDiag]
      congr 1
      ext (i | i) (j | j)
      · simp
      · simp [M, star_exp_ofReal_mul_I]
      · simp [M, hexp_conj, add_comm]
      · simp
    rw [hM, Matrix.schattenNorm_smul hp,
      show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      Matrix.schattenNorm_fromBlocks_offDiag, Matrix.schattenNorm_fromBlocks_diag_conjTranspose hp,
      Matrix.schattenNorm_fromBlocks_diag_self hp, ← mul_assoc, two_rpow_one_div_sub_one]
  let S := { Matrix.schattenNorm p
      (Complex.exp ((θ : ℂ) * Complex.I) • A +
        Complex.exp (-(θ : ℂ) * Complex.I) • Bᴴ) | θ : ℝ }
  have hS_set : { Matrix.schattenNorm p ((1 / 2 : ℂ) •
      (Complex.exp ((θ : ℂ) * Complex.I) • Matrix.fromBlocks 0 A B 0 +
        (Complex.exp ((θ : ℂ) * Complex.I) • Matrix.fromBlocks 0 A B 0)ᴴ)) | θ : ℝ } =
      { (2 : ℝ) ^ (1 / p - 1) * r | r ∈ S } := by
    ext r
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨_, ⟨θ, rfl⟩, (hpoint θ).symm⟩
    · rintro ⟨_, ⟨θ, rfl⟩, rfl⟩
      exact ⟨θ, hpoint θ⟩
  have hbdd : BddAbove S := by
    refine ⟨(Fintype.card m₂ : ℝ) ^ (1 / p) * (‖A‖ + ‖Bᴴ‖), ?_⟩
    rintro _ ⟨θ, rfl⟩
    calc Matrix.schattenNorm p (Complex.exp ((θ : ℂ) * Complex.I) • A +
          Complex.exp (-(θ : ℂ) * Complex.I) • Bᴴ)
        ≤ (Fintype.card m₂ : ℝ) ^ (1 / p) *
            ‖Complex.exp ((θ : ℂ) * Complex.I) • A +
              Complex.exp (-(θ : ℂ) * Complex.I) • Bᴴ‖ :=
          Matrix.schattenNorm_le_card_rpow_mul_l2_opNorm hp _
      _ ≤ (Fintype.card m₂ : ℝ) ^ (1 / p) * (‖A‖ + ‖Bᴴ‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I,
            show Complex.exp (-(θ : ℂ) * Complex.I) =
              Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by simp,
            Complex.norm_exp_ofReal_mul_I, one_mul, one_mul]
  rw [Matrix.pNumericalRadius_eq_sSup_exp_angle, hS_set]
  exact mul_sSup_of_pos (S := S) ⟨_, 0, rfl⟩ hbdd (Real.rpow_pos_of_pos (by norm_num) _)

/-- Block-diagonal `p`-numerical radius bound (`p > 0`):
`ω_p [[A, 0], [0, B]] ≤ (ω_p(A)^p + ω_p(B)^p)^(1 / p)`. -/
theorem pNumericalRadius_fromBlocks_diag_le
    {m₁ m₂ : Type*} [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {p : ℝ} (hp : 0 < p) (A : Matrix m₁ m₁ ℂ) (B : Matrix m₂ m₂ ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks A 0 0 B) ≤
      (Matrix.pNumericalRadius p A ^ p + Matrix.pNumericalRadius p B ^ p) ^ (1 / p) := by
  refine (Matrix.pNumericalRadius_le_iff hp).mpr fun c hc ↦ ?_
  have hblock : (1 / 2 : ℂ) • (c • Matrix.fromBlocks A 0 0 B +
      (c • Matrix.fromBlocks A 0 0 B)ᴴ) =
      Matrix.fromBlocks ((1 / 2 : ℂ) • (c • A + (c • A)ᴴ)) 0 0
        ((1 / 2 : ℂ) • (c • B + (c • B)ᴴ)) := by
    rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
    ext (i | i) (j | j) <;> simp [mul_add]
  rw [hblock, Matrix.schattenNorm_fromBlocks_diag hp]
  refine Real.rpow_le_rpow (add_nonneg (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)
      (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p))
    (add_le_add
      (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
        (Matrix.schattenNorm_realPart_le_pNumericalRadius hp A hc) hp.le)
      (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
        (Matrix.schattenNorm_realPart_le_pNumericalRadius hp B hc) hp.le))
    (one_div_pos.mpr hp).le

private lemma schattenNorm_realPart_offDiag_le_scaled {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {p : ℝ} (hp : 0 < p) (c : ℂ) (hc : ‖c‖ = 1)
    (A : Matrix m₁ m₂ ℂ) (B : Matrix m₂ m₁ ℂ) :
    Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • A + star c • Bᴴ)) ≤
      Matrix.pNumericalRadius p ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A B 0) := by
  let M : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ := Matrix.fromBlocks 0 A B 0
  let s : ℝ := (2 : ℝ) ^ (-1 / p)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hnorm_s : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
  have hrot : (1 / 2 : ℂ) • (c • ((s : ℂ) • M) + (c • ((s : ℂ) • M))ᴴ) =
      (s : ℂ) • ((1 / 2 : ℂ) • (c • M + (c • M)ᴴ)) := by
    ext i j
    simp
    ring
  let X := (1 / 2 : ℂ) • (c • A + star c • Bᴴ)
  have hM_re : (1 / 2 : ℂ) • (c • M + (c • M)ᴴ) = Matrix.fromBlocks 0 X Xᴴ 0 := by
    rw [realPart_fromBlocks_offDiag]
    ext (i | i) (j | j) <;> simp [X, mul_add, add_comm]
  have hle := Matrix.schattenNorm_realPart_le_pNumericalRadius hp ((s : ℂ) • M) hc
  rw [hrot, Matrix.schattenNorm_smul hp, hnorm_s, hM_re,
    Matrix.schattenNorm_fromBlocks_offDiag, Matrix.schattenNorm_fromBlocks_diag_conjTranspose hp,
    Matrix.schattenNorm_fromBlocks_diag_self hp, ← mul_assoc,
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (-1 / p) + (1 / p) = 0 by ring, Real.rpow_zero, one_mul] at hle
  simpa [s, M, X] using hle

private lemma pNumericalRadius_rpow_fromBlocks_aux {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {p : ℝ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (A₁₁ : Matrix m₁ m₁ ℂ) (A₁₂ : Matrix m₁ m₂ ℂ)
    (A₂₁ : Matrix m₂ m₁ ℂ) (A₂₂ : Matrix m₂ m₂ ℂ)
    (hpart : ∀ c : ℂ, ‖c‖ = 1 →
      Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
          (c • Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᴴ)) ^ p ≤
        C * (Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • A₁₁ + (c • A₁₁)ᴴ)) ^ p +
          Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • A₁₂ + star c • A₂₁ᴴ)) ^ p +
          Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • A₂₁ + star c • A₁₂ᴴ)) ^ p +
          Matrix.schattenNorm p ((1 / 2 : ℂ) • (c • A₂₂ + (c • A₂₂)ᴴ)) ^ p)) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ^ p ≤
      C * (Matrix.pNumericalRadius p A₁₁ ^ p +
        Matrix.pNumericalRadius p
          ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₁₂ A₂₁ 0) ^ p +
        Matrix.pNumericalRadius p
          ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₂₁ A₁₂ 0) ^ p +
        Matrix.pNumericalRadius p A₂₂ ^ p) := by
  let a₁₂ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℂ :=
    (((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₁₂ A₂₁ 0
  let a₂₁ : Matrix (m₂ ⊕ m₁) (m₂ ⊕ m₁) ℂ :=
    (((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₂₁ A₁₂ 0
  let S : ℝ :=
    Matrix.pNumericalRadius p A₁₁ ^ p + Matrix.pNumericalRadius p a₁₂ ^ p +
      Matrix.pNumericalRadius p a₂₁ ^ p + Matrix.pNumericalRadius p A₂₂ ^ p
  have hS_nn : 0 ≤ S := by
    have h1 := Real.rpow_nonneg (Matrix.pNumericalRadius_nonneg p A₁₁) p
    have h2 := Real.rpow_nonneg (Matrix.pNumericalRadius_nonneg p a₁₂) p
    have h3 := Real.rpow_nonneg (Matrix.pNumericalRadius_nonneg p a₂₁) p
    have h4 := Real.rpow_nonneg (Matrix.pNumericalRadius_nonneg p A₂₂) p
    linarith
  have hω_le : Matrix.pNumericalRadius p (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ≤
      (C * S) ^ (1 / p) := by
    refine (Matrix.pNumericalRadius_le_iff hp).mpr fun c hc ↦ ?_
    have hle_sum := (hpart c hc).trans (mul_le_mul_of_nonneg_left (add_le_add
      (add_le_add
        (add_le_add
          (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
            (Matrix.schattenNorm_realPart_le_pNumericalRadius hp A₁₁ hc) hp.le)
          (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
            (schattenNorm_realPart_offDiag_le_scaled hp c hc A₁₂ A₂₁) hp.le))
        (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
          (schattenNorm_realPart_offDiag_le_scaled hp c hc A₂₁ A₁₂) hp.le))
      (Real.rpow_le_rpow (Matrix.schattenNorm_nonneg p _)
        (Matrix.schattenNorm_realPart_le_pNumericalRadius hp A₂₂ hc) hp.le)) hC)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (Matrix.schattenNorm_nonneg p _) p)
      hle_sum (one_div_pos.mpr hp).le
    rwa [← Real.rpow_mul (Matrix.schattenNorm_nonneg p _), mul_one_div_cancel hp.ne',
      Real.rpow_one] at hr
  have hp_pow := Real.rpow_le_rpow (Matrix.pNumericalRadius_nonneg p _) hω_le hp.le
  rwa [← Real.rpow_mul (mul_nonneg hC hS_nn), one_div_mul_cancel hp.ne', Real.rpow_one] at hp_pow

/-- **General `2 × 2` block `p`-numerical radius inequality (`2 ≤ p`)**:
`ω_p(A)^p ≤ 2^(p - 2) * ∑_{i,j=1}^2 ω_p(a_{ij})^p`, repairing the `1 / 2^(p - 2)` factor in the
source statement. -/
theorem pNumericalRadius_rpow_fromBlocks_le_two_le {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {p : ℝ} (hp : 2 ≤ p)
    (A₁₁ : Matrix m₁ m₁ ℂ) (A₁₂ : Matrix m₁ m₂ ℂ)
    (A₂₁ : Matrix m₂ m₁ ℂ) (A₂₂ : Matrix m₂ m₂ ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ^ p ≤
      (2 : ℝ) ^ (p - 2) *
        (Matrix.pNumericalRadius p A₁₁ ^ p +
          Matrix.pNumericalRadius p
            ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₁₂ A₂₁ 0) ^ p +
          Matrix.pNumericalRadius p
            ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₂₁ A₁₂ 0) ^ p +
          Matrix.pNumericalRadius p A₂₂ ^ p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  refine pNumericalRadius_rpow_fromBlocks_aux hp0 (Real.rpow_nonneg (by norm_num) _)
    A₁₁ A₁₂ A₂₁ A₂₂ fun c _ ↦ ?_
  let B₁₁ := (1 / 2 : ℂ) • (c • A₁₁ + (c • A₁₁)ᴴ)
  let B₁₂ := (1 / 2 : ℂ) • (c • A₁₂ + star c • A₂₁ᴴ)
  let B₂₁ := (1 / 2 : ℂ) • (c • A₂₁ + star c • A₁₂ᴴ)
  let B₂₂ := (1 / 2 : ℂ) • (c • A₂₂ + (c • A₂₂)ᴴ)
  have hsplit : (1 / 2 : ℂ) • (c • Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
      (c • Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᴴ) =
      Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
    rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose]
    ext (i | i) (j | j) <;> simp [B₁₁, B₁₂, B₂₁, B₂₂, mul_add]
  have hbk := (Matrix.schattenNorm_rpow_fromBlocks_two_le hp B₁₁ B₁₂ B₂₁ B₂₂).1
  have hmul := mul_le_mul_of_nonneg_left hbk (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (p - 2))
  rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    show (p - 2) + (2 - p) = 0 by ring, Real.rpow_zero, one_mul] at hmul
  rwa [hsplit]

/-- **General `2 × 2` block `p`-numerical radius inequality (`1 ≤ p ≤ 2`)**:
`ω_p(A)^p ≤ ∑_{i,j=1}^2 ω_p(a_{ij})^p`. -/
theorem pNumericalRadius_rpow_fromBlocks_le_one_to_two {m₁ m₂ : Type*}
    [Fintype m₁] [DecidableEq m₁] [Fintype m₂] [DecidableEq m₂]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (A₁₁ : Matrix m₁ m₁ ℂ) (A₁₂ : Matrix m₁ m₂ ℂ)
    (A₂₁ : Matrix m₂ m₁ ℂ) (A₂₂ : Matrix m₂ m₂ ℂ) :
    Matrix.pNumericalRadius p (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) ^ p ≤
      Matrix.pNumericalRadius p A₁₁ ^ p +
        Matrix.pNumericalRadius p
          ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₁₂ A₂₁ 0) ^ p +
        Matrix.pNumericalRadius p
          ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 A₂₁ A₁₂ 0) ^ p +
        Matrix.pNumericalRadius p A₂₂ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  simpa only [one_mul] using
    pNumericalRadius_rpow_fromBlocks_aux hp0 zero_le_one A₁₁ A₁₂ A₂₁ A₂₂ fun c _ ↦ by
      let B₁₁ := (1 / 2 : ℂ) • (c • A₁₁ + (c • A₁₁)ᴴ)
      let B₁₂ := (1 / 2 : ℂ) • (c • A₁₂ + star c • A₂₁ᴴ)
      let B₂₁ := (1 / 2 : ℂ) • (c • A₂₁ + star c • A₁₂ᴴ)
      let B₂₂ := (1 / 2 : ℂ) • (c • A₂₂ + (c • A₂₂)ᴴ)
      have hsplit : (1 / 2 : ℂ) • (c • Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ +
          (c • Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᴴ) =
          Matrix.fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ := by
        rw [Matrix.conjTranspose_smul, Matrix.fromBlocks_conjTranspose]
        ext (i | i) (j | j) <;> simp [B₁₁, B₁₂, B₂₁, B₂₂, mul_add]
      rw [hsplit, one_mul]
      exact (Matrix.schattenNorm_rpow_fromBlocks_le_two hp1 hp2 B₁₁ B₁₂ B₂₁ B₂₂).1

end Section2

/-! ### Non-Vacuity and Sharpness Witnesses (`Fin 2` and `Fin 2 ⊕ Fin 2`) -/

section Witnesses

private lemma unitary_hadamard_fin_two {n : Type*} [Fintype n] [DecidableEq n] :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1) ∈
      Matrix.unitaryGroup (n ⊕ n) ℂ := by
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) 1 (-1) 1
  have h12 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hU_conj : Uᴴ =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks (1 : Matrix n n ℂ) (-1) 1 1 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one]
  have hmul : Uᴴ * U = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h12, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  have hmul' : U * Uᴴ = 1 := by
    rw [hU_conj, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h12, Matrix.fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply] <;> ring
  exact ⟨hmul, hmul'⟩

/-- **Equality and non-vacuity witness on `Fin 2 ⊕ Fin 2`**: for `A = [[I₂, I₂], [I₂, I₂]]`,
every `p ≥ 2` attains exact equality `ω_p(A)^p = 2^(p - 2) * ∑_{i,j} ω_p(a_{ij})^p = 2^(p + 1)`.
-/
theorem pNumericalRadius_rpow_fromBlocks_two_le_eq_witness {p : ℝ} (hp : 2 ≤ p) :
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A := Matrix.fromBlocks I2 I2 I2 I2
    Matrix.pNumericalRadius p A ^ p = (2 : ℝ) ^ (p + 1) ∧
      (2 : ℝ) ^ (p - 2) *
        (Matrix.pNumericalRadius p I2 ^ p +
          Matrix.pNumericalRadius p
            ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 I2 I2 0) ^ p +
          Matrix.pNumericalRadius p
            ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 I2 I2 0) ^ p +
          Matrix.pNumericalRadius p I2 ^ p) = (2 : ℝ) ^ (p + 1) := by
  intro I2 A
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hI2_sch : Matrix.schattenNorm p I2 = (2 : ℝ) ^ (1 / p) := Matrix.schattenNorm_one_fin_two p
  have hI2_ω : Matrix.pNumericalRadius p I2 ^ p = 2 := by
    rw [Matrix.pNumericalRadius_one_fin_two hp0,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hOff : Matrix.pNumericalRadius p
      ((((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ) • Matrix.fromBlocks 0 I2 I2 0) ^ p = 2 := by
    have hnorm : ‖(((2 : ℝ) ^ (-1 / p) : ℝ) : ℂ)‖ = (2 : ℝ) ^ (-1 / p) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    rw [Matrix.pNumericalRadius_smul hp0, hnorm,
      pNumericalRadius_fromBlocks_offDiag_self hp0 I2, ← mul_assoc,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show (-1 / p) + (1 / p) = 0 by ring, Real.rpow_zero, one_mul, hI2_ω]
  let U := ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks I2 I2 (-I2) I2
  have hU : U ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ := unitary_hadamard_fin_two
  have hconj : U * A * Uᴴ = Matrix.fromBlocks ((2 : ℂ) • I2) 0 0 0 := by
    have hU_conj : Uᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.fromBlocks I2 (-I2) I2 I2 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_neg,
        show I2ᴴ = I2 from Matrix.conjTranspose_one]
    have hmat : Matrix.fromBlocks I2 I2 (-I2) I2 * A * Matrix.fromBlocks I2 (-I2) I2 I2 =
        Matrix.fromBlocks ((4 : ℂ) • I2) 0 0 0 := by
      dsimp [A, I2]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      congr 1
      · ext i j
        simp only [Matrix.add_apply, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul]
        ring
      · simp
      · simp
      · simp
    have h12 : ((1 / Real.sqrt 2 * (1 / Real.sqrt 2) : ℝ) : ℂ) * 4 = 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      norm_num
    rw [hU_conj]
    dsimp [U]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hmat]
    ext (i | i) (j | j)
    · dsimp [I2]
      simp only [← mul_assoc, h12]
    · simp
    · simp
    · simp
  have hA_ω : Matrix.pNumericalRadius p A ^ p = (2 : ℝ) ^ (p + 1) := by
    rw [← Matrix.pNumericalRadius_unitary_mul_mul_conjTranspose_of_mem p hU A, hconj]
    have hH : (Matrix.fromBlocks ((2 : ℂ) • I2) 0 0
        (0 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        show ((2 : ℂ) • I2)ᴴ = (2 : ℂ) • I2 from by
          ext i j
          by_cases hij : i = j <;> simp [I2, hij, eq_comm]]
    rw [hH.pNumericalRadius_eq_schattenNorm hp0,
      Matrix.schattenNorm_rpow_fromBlocks_diag hp0, Matrix.schattenNorm_zero hp0,
      Real.zero_rpow hp0.ne', add_zero, Matrix.schattenNorm_smul hp0,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, hI2_sch,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hp0.ne', Real.rpow_one,
      ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨hA_ω, ?_⟩
  rw [hI2_ω, hOff]
  calc (2 : ℝ) ^ (p - 2) * (2 + 2 + 2 + 2)
      = (2 : ℝ) ^ (p - 2) * (2 : ℝ) ^ (3 : ℝ) := by norm_num
    _ = (2 : ℝ) ^ ((p - 2) + 3) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (p + 1) := by ring_nf

/-- **Non-Hermitian, non-commuting `Fin 2 ⊕ Fin 2` witness** checking joint consistency of
the partitioned `2 × 2` block inequalities on non-degenerate `Fin 2` blocks. -/
theorem pNumericalRadius_fromBlocks_nontrivial_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, Complex.I]
    let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks A B (-B) A
    ¬ A.IsHermitian ∧ ¬ B.IsHermitian ∧ A * B ≠ B * A ∧
      Matrix.pNumericalRadius 2 M ^ 2 ≤
        Matrix.pNumericalRadius 2 A ^ 2 +
          Matrix.pNumericalRadius 2 ((((2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) •
            Matrix.fromBlocks 0 B (-B) 0) ^ 2 +
          Matrix.pNumericalRadius 2 ((((2 : ℝ) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) •
            Matrix.fromBlocks 0 (-B) B 0) ^ 2 +
          Matrix.pNumericalRadius 2 A ^ 2 := by
  intro A B M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 1 0) h.eq
    simp [A] at h10
  · intro h
    have h11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ (X 1 1).im) h.eq
    simp [B] at h11
    linarith
  · intro h
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ ↦ X 0 1) h
    have hval : (A * B) 0 1 = Complex.I := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    have hval' : (B * A) 0 1 = 1 := by
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hval, hval'] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  · simpa using pNumericalRadius_rpow_fromBlocks_le_one_to_two
      (p := 2) (by norm_num) le_rfl A B (-B) A

end Witnesses

end Papers.arxiv_2204_02469
