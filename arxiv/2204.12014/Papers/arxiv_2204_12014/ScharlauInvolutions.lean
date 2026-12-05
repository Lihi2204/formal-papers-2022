module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chase Bender, Debraj Chakrabarti,
   "Polarization identities", arXiv:2204.12014, https://arxiv.org/abs/2204.12014, DOI:
   https://doi.org/10.1016/j.laa.2023.02.006. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_12014.Defs
public import PaperLib.Algebra.Star.MatrixInvolution.CongruenceNormalForm

import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.Real
import TauCeti.Algebra.CentralSimple.SkolemNoether

/-!
# Classification of Involutions on Matrix Algebras over Real Division Rings
Frobenius' theorem, the nonstandard quaternion involution (`\ref{eq-tilde}`, `\ref{eq-bartilde}`),
the seven involution rows (`\ref{prop-involution}`), first/second kind on `M_n(ℂ)`, and Scharlau's
classification (`\ref{lem-scharlau}`) from *Polarization identities* (`arXiv:2204.12014`).
-/
public section
open scoped Matrix Quaternion
namespace Papers.arxiv_2204_12014

/-! ### 1. Frobenius classification of finite-dimensional real division algebras -/
/-- **Frobenius' theorem**: every finite-dimensional real division algebra `D` is `ℝ`-algebra
isomorphic to `ℝ`, `ℂ`, or `ℍ[ℝ]`. -/
theorem divisionRing_exists_algEquiv_realDivAlgTag (D : Type*) [DivisionRing D] [Algebra ℝ D]
    [hfin : FiniteDimensional ℝ D] : ∃ d : RealDivAlgTag, Nonempty (D ≃ₐ[ℝ] d.Carrier) := by
  let K := Subalgebra.center ℝ D
  have _ : FiniteDimensional ℝ K := Submodule.finiteDimensional_of_le (le_top : K.toSubmodule ≤ ⊤)
  let _ : Field K := fieldOfFiniteDimensional ℝ K; have _ := Algebra.IsAlgebraic.of_finite ℝ K
  rcases Real.nonempty_algEquiv_or K with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have _ : Algebra.IsCentral ℝ D := ⟨fun x hx ↦ Algebra.mem_bot.mpr ⟨e ⟨x, hx⟩, by
      simpa using (congrArg Subtype.val (e.symm.commutes (e ⟨x, hx⟩))).symm⟩⟩
    exact (TauCeti.nonempty_algEquiv_real_or_quaternion D).elim (⟨.real, ·⟩) (⟨.quaternion, ·⟩)
  · let mRD : Module ℝ D := inferInstance
    let _ : Algebra ℂ D :=
      { algebraMap := K.val.toRingHom.comp e.symm.toRingHom, smul := fun z a ↦ (e.symm z : D) * a
        commutes' := fun z a ↦ (Subalgebra.mem_center_iff.mp (e.symm z).2 a).symm
        smul_def' := fun _ _ ↦ rfl }
    have htow : @IsScalarTower ℝ ℂ D _ _ mRD.toSMul := ⟨fun r z a ↦ by
      change ((e.symm (r • z) : K) : D) * a = r • (((e.symm z : K) : D) * a)
      simp only [map_smul, SetLike.val_smul, smul_mul_assoc]⟩
    have _ := @Module.Finite.of_restrictScalars_finite ℝ ℂ D _ _ _ mRD _ _ htow hfin
    exact ⟨.complex, ⟨(AlgEquiv.ofBijective (Algebra.ofId ℂ D)
      IsAlgClosed.algebraMap_bijective_of_isIntegral).symm.restrictScalars ℝ⟩⟩

/-! ### 2. Nonstandard quaternion involution (`\ref{eq-tilde}`, `\ref{eq-bartilde}`) -/
/-- Nonstandard quaternion involution `\widetilde{x} = x_0 - x_1 i + x_2 j + x_3 k`. -/
def nonstandardQuatStar (x : ℍ[ℝ]) : ℍ[ℝ] := ⟨x.re, -x.imI, x.imJ, x.imK⟩
theorem nonstandardQuatStar_def (x : ℍ[ℝ]) :
    nonstandardQuatStar x = ⟨x.re, -x.imI, x.imJ, x.imK⟩ := (rfl)
@[simp, grind =] theorem nonstandardQuatStar_re (x : ℍ[ℝ]) :
    (nonstandardQuatStar x).re = x.re := (rfl)
@[simp, grind =] theorem nonstandardQuatStar_imI (x : ℍ[ℝ]) :
    (nonstandardQuatStar x).imI = -x.imI := (rfl)
@[simp, grind =] theorem nonstandardQuatStar_imJ (x : ℍ[ℝ]) :
    (nonstandardQuatStar x).imJ = x.imJ := (rfl)
@[simp, grind =] theorem nonstandardQuatStar_imK (x : ℍ[ℝ]) :
    (nonstandardQuatStar x).imK = x.imK := (rfl)
@[simp] theorem nonstandardQuatStar_nonstandardQuatStar (x : ℍ[ℝ]) :
    nonstandardQuatStar (nonstandardQuatStar x) = x := by ext <;> simp
theorem nonstandardQuatStar_involutive : Function.Involutive nonstandardQuatStar :=
  nonstandardQuatStar_nonstandardQuatStar
/-- Relation `\widetilde{x} = -i \overline{x} i` (second equality of `\ref{eq-bartilde}`). -/
theorem nonstandardQuatStar_eq_neg_i_mul_star (x : ℍ[ℝ]) :
    nonstandardQuatStar x = -(⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star x * ⟨0, 1, 0, 0⟩ := by ext <;> simp
/-- Relation `\widetilde{x} = i \overline{x} i^{-1}` (first equality of `\ref{eq-bartilde}`). -/
theorem nonstandardQuatStar_eq_conj (x : ℍ[ℝ]) :
    nonstandardQuatStar x = ⟨0, 1, 0, 0⟩ * star x * (⟨0, 1, 0, 0⟩ : ℍ[ℝ])⁻¹ := by
  rw [inv_eq_of_mul_eq_one_right (by ext <;> simp : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * -⟨0, 1, 0, 0⟩ = 1),
    mul_neg, ← neg_mul, ← neg_mul, nonstandardQuatStar_eq_neg_i_mul_star]
/-- The nonstandard involution bundled as a `StarRing ℍ[ℝ]` (kept as a `def`, not an instance). -/
@[instance_reducible]
def nonstandardQuatStarRing : StarRing ℍ[ℝ] where
  star := nonstandardQuatStar; star_involutive := nonstandardQuatStar_involutive
  star_mul _ _ := by ext <;> simp <;> ring
  star_add _ _ := by ext <;> simp [add_comm]
theorem nonstandardQuatStarRing_star (x : ℍ[ℝ]) :
    @Star.star ℍ[ℝ] nonstandardQuatStarRing.toStar x = nonstandardQuatStar x := (rfl)
theorem nonstandardQuatStarModule : @StarModule ℝ ℍ[ℝ] _ nonstandardQuatStarRing.toStar _ :=
  @StarModule.mk ℝ ℍ[ℝ] _ nonstandardQuatStarRing.toStar _ fun _ _ ↦ by
    ext <;> simp [nonstandardQuatStarRing_star]

/-! ### 3. Matrix involution constructors and table (`\ref{prop-involution}`) -/
private lemma reindex_mul_reindex {R : Type*} [Ring R] {m n : ℕ} (e : Fin m ≃ Fin n)
    (A B : Matrix (Fin m) (Fin m) R) : A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ e.symm]
private def reindexUnit {R : Type*} [Ring R] {m n : ℕ} (e : Fin m ≃ Fin n)
    (U : (Matrix (Fin m) (Fin m) R)ˣ) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := U.1.reindex e e; inv := U⁻¹.1.reindex e e
  val_inv := by rw [reindex_mul_reindex, U.mul_inv, Matrix.reindex_apply]; simp
  inv_val := by rw [reindex_mul_reindex, U.inv_mul, Matrix.reindex_apply]; simp
/-- The transpose `StarRing` structure `A ↦ Aᵀ` on `Matrix (Fin n) (Fin n) R`. -/
@[instance_reducible]
def transposeMatrixStarRing (R : Type*) [CommRing R] (n : ℕ) :
    StarRing (Matrix (Fin n) (Fin n) R) where
  star := Matrix.transpose; star_involutive := Matrix.transpose_transpose
  star_mul := Matrix.transpose_mul; star_add := Matrix.transpose_add
theorem transposeMatrixStarRing_star (R : Type*) [CommRing R] (n : ℕ)
    (A : Matrix (Fin n) (Fin n) R) :
    @Star.star _ (transposeMatrixStarRing R n).toStar A = Aᵀ := (rfl)
theorem transposeMatrixStarModule (R : Type*) [CommRing R] [Algebra ℝ R] (n : ℕ) :
    @StarModule ℝ (Matrix (Fin n) (Fin n) R) _ (transposeMatrixStarRing R n).toStar _ :=
  @StarModule.mk ℝ _ _ (transposeMatrixStarRing R n).toStar _ fun r _ ↦ by
    rw [star_trivial r]; exact Matrix.transpose_smul r _
/-- The entrywise-nonstandard transpose involution `A ↦ \widetilde{A}^T` on `M_n(ℍ)`. -/
@[instance_reducible]
def nonstandardQuatMatrixStarRing (n : ℕ) : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ]) :=
  @Matrix.instStarRing (Fin n) ℍ[ℝ] _ _ nonstandardQuatStarRing
theorem nonstandardQuatMatrixStarRing_star (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (nonstandardQuatMatrixStarRing n).toStar A =
      (A.map nonstandardQuatStar)ᵀ := (rfl)
theorem nonstandardQuatMatrixStarModule (n : ℕ) :
    @StarModule ℝ (Matrix (Fin n) (Fin n) ℍ[ℝ]) _ (nonstandardQuatMatrixStarRing n).toStar _ :=
  @StarModule.mk ℝ _ _ (nonstandardQuatMatrixStarRing n).toStar _ fun r A ↦ by
    rw [star_trivial r]; exact Matrix.ext fun i j ↦ nonstandardQuatStarModule.star_smul r (A j i)
theorem nonstandardQuatMatrixStarRing_eq_unitConj (n : ℕ) (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (nonstandardQuatMatrixStarRing n).toStar A =
      Matrix.diagonal (fun _ : Fin n ↦ (⟨0, 1, 0, 0⟩ : ℍ[ℝ])) * Aᴴ *
        Matrix.diagonal (fun _ : Fin n ↦ -(⟨0, 1, 0, 0⟩ : ℍ[ℝ])) := by
  rw [nonstandardQuatMatrixStarRing_star]; refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.map_apply, nonstandardQuatStar_eq_neg_i_mul_star,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.conjTranspose_apply, mul_neg, neg_mul,
    mul_assoc]
/-- Conjugate an existing `StarRing A` involution `S₀` by `U : Aˣ` with `U^S = ± U`. -/
@[instance_reducible]
def unitConjStarRing {A : Type*} [Ring A] (S₀ : StarRing A) (U : Aˣ)
    (hU : @Star.star A S₀.toStar U.1 = U.1 ∨ @Star.star A S₀.toStar U.1 = -U.1) :
    StarRing A where
  star X := U.1 * (@Star.star A S₀.toStar X) * U⁻¹.1
  star_involutive X := by
    change U.1 * @Star.star A S₀.toStar (U.1 * @Star.star A S₀.toStar X * U⁻¹.1) * U⁻¹.1 = X
    have hsu : @Star.star A S₀.toStar U⁻¹.1 * @Star.star A S₀.toStar U.1 = 1 := by
      rw [← S₀.star_mul, U.mul_inv, @star_one A _ S₀.toStarMul]
    rcases hU with h1 | h1 <;> [have h2 := left_inv_eq_right_inv (h1 ▸ hsu) U.mul_inv;
      have h2 := left_inv_eq_right_inv (h1 ▸ hsu) ((neg_mul_neg U.1 U⁻¹.1).trans U.mul_inv)] <;>
      simp [S₀.star_mul, mul_assoc, h1, h2]
  star_mul _ _ := (congrArg (U.1 * · * U⁻¹.1) (S₀.star_mul _ _)).trans (by simp [mul_assoc])
  star_add _ _ := by
    change U.1 * @Star.star A S₀.toStar (_ + _) * U⁻¹.1 = _; rw [S₀.star_add, mul_add, add_mul]
theorem unitConjStarRing_star {A : Type*} [Ring A] (S₀ : StarRing A) (U : Aˣ)
    (hU : @Star.star A S₀.toStar U.1 = U.1 ∨ @Star.star A S₀.toStar U.1 = -U.1) (X : A) :
    @Star.star A (unitConjStarRing S₀ U hU).toStar X =
      U.1 * (@Star.star A S₀.toStar X) * U⁻¹.1 := (rfl)
theorem unitConjStarModule {A : Type*} [Ring A] [Algebra ℝ A] (S₀ : StarRing A)
    (hM₀ : @StarModule ℝ A _ S₀.toStar _) (U : Aˣ)
    (hU : @Star.star A S₀.toStar U.1 = U.1 ∨ @Star.star A S₀.toStar U.1 = -U.1) :
    @StarModule ℝ A _ (unitConjStarRing S₀ U hU).toStar _ :=
  @StarModule.mk ℝ A _ (unitConjStarRing S₀ U hU).toStar _ fun r _ ↦ by
    simp [unitConjStarRing_star, hM₀.star_smul]
/-- Signature diagonal matrix `I_{p,q}` reindexed to `Fin n` via `p + q = n` as a unit. -/
def signatureReindexUnit (R : Type*) [Ring R] {p q n : ℕ} (hpq : p + q = n) :
    (Matrix (Fin n) (Fin n) R)ˣ := reindexUnit (finCongr hpq) (Matrix.signatureUnit R p q)
@[simp] theorem val_signatureReindexUnit (R : Type*) [Ring R] {p q n : ℕ} (hpq : p + q = n) :
    (signatureReindexUnit R hpq).1 =
      (Matrix.signatureDiag R p q).reindex (finCongr hpq) (finCongr hpq) := (rfl)
@[simp] theorem val_inv_signatureReindexUnit (R : Type*) [Ring R] {p q n : ℕ} (hpq : p + q = n) :
    (signatureReindexUnit R hpq)⁻¹.1 =
      (Matrix.signatureDiag R p q).reindex (finCongr hpq) (finCongr hpq) := (rfl)
theorem transpose_signatureReindexUnit (R : Type*) [Ring R] {p q n : ℕ} (hpq : p + q = n) :
    (signatureReindexUnit R hpq).1ᵀ = (signatureReindexUnit R hpq).1 := by
  rw [val_signatureReindexUnit, Matrix.transpose_reindex, Matrix.transpose_signatureDiag]
theorem conjTranspose_signatureReindexUnit (R : Type*) [Ring R] [StarRing R] {p q n : ℕ}
    (hpq : p + q = n) : (signatureReindexUnit R hpq).1ᴴ = (signatureReindexUnit R hpq).1 := by
  rw [val_signatureReindexUnit, Matrix.conjTranspose_reindex, Matrix.conjTranspose_signatureDiag]
/-- Alternating block matrix `altBlockMatrix R m` reindexed to `Fin n` via `2 * m = n`. -/
def altBlockReindexUnit (R : Type*) [Ring R] {m n : ℕ} (hm : 2 * m = n) :
    (Matrix (Fin n) (Fin n) R)ˣ := reindexUnit (finCongr hm) (Matrix.altBlockMatrixUnit R m)
@[simp] theorem val_altBlockReindexUnit (R : Type*) [Ring R] {m n : ℕ} (hm : 2 * m = n) :
    (altBlockReindexUnit R hm).1 =
      (Matrix.altBlockMatrix R m).reindex (finCongr hm) (finCongr hm) := (rfl)
@[simp] theorem val_inv_altBlockReindexUnit (R : Type*) [Ring R] {m n : ℕ} (hm : 2 * m = n) :
    (altBlockReindexUnit R hm)⁻¹.1 =
      -((Matrix.altBlockMatrix R m).reindex (finCongr hm) (finCongr hm)) := (rfl)
theorem transpose_altBlockReindexUnit (R : Type*) [Ring R] {m n : ℕ} (hm : 2 * m = n) :
    (altBlockReindexUnit R hm).1ᵀ = -(altBlockReindexUnit R hm).1 := by
  rw [val_altBlockReindexUnit, Matrix.transpose_reindex, Matrix.altBlockMatrix_transpose]; rfl

/-- Index of the seven canonical involution families on `M_n(𝔻)` in `\ref{prop-involution}`. -/
inductive InvolutionRow (n : ℕ) : Type
  | realOrthogonal (p q : ℕ) (hpq : p + q = n) (hle : q ≤ p) : InvolutionRow n
  | realSymplectic (m : ℕ) (hm : 2 * m = n) (hm_pos : 1 ≤ m) : InvolutionRow n
  | complexUnitary (p q : ℕ) (hpq : p + q = n) (hle : q ≤ p) : InvolutionRow n
  | complexOrthogonal : InvolutionRow n
  | complexSymplectic (m : ℕ) (hm : 2 * m = n) (hm_pos : 1 ≤ m) : InvolutionRow n
  | quatSymplectic (p q : ℕ) (hpq : p + q = n) (hle : q ≤ p) : InvolutionRow n
  | quatNonstandard : InvolutionRow n

namespace InvolutionRow
/-- The underlying real division algebra tag `ℝ`, `ℂ`, or `ℍ` of a table row. -/
@[expose]
def tag {n : ℕ} : InvolutionRow n → RealDivAlgTag
  | .realOrthogonal _ _ _ _ | .realSymplectic _ _ _ => .real
  | .complexUnitary _ _ _ _ | .complexOrthogonal | .complexSymplectic _ _ _ => .complex
  | .quatSymplectic _ _ _ _ | .quatNonstandard => .quaternion
@[simp] theorem tag_realOrthogonal {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p) :
    (realOrthogonal p q hpq hle).tag = .real := (rfl)
@[simp] theorem tag_realSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m) :
    (realSymplectic m hm hm_pos).tag = .real := (rfl)
@[simp] theorem tag_complexUnitary {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p) :
    (complexUnitary p q hpq hle).tag = .complex := (rfl)
@[simp] theorem tag_complexOrthogonal {n : ℕ} : (complexOrthogonal (n := n)).tag = .complex := rfl
@[simp] theorem tag_complexSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m) :
    (complexSymplectic m hm hm_pos).tag = .complex := (rfl)
@[simp] theorem tag_quatSymplectic {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p) :
    (quatSymplectic p q hpq hle).tag = .quaternion := (rfl)
@[simp] theorem tag_quatNonstandard {n : ℕ} : (quatNonstandard (n := n)).tag = .quaternion := rfl
/-- The canonical matrix `StarRing` involution assigned to each row of `\ref{prop-involution}`. -/
@[instance_reducible]
noncomputable def starRing {n : ℕ} :
    (r : InvolutionRow n) → StarRing (Matrix (Fin n) (Fin n) r.tag.Carrier)
  | .realOrthogonal _ _ hpq _ => unitConjStarRing (transposeMatrixStarRing ℝ n)
    (signatureReindexUnit ℝ hpq) (Or.inl (transpose_signatureReindexUnit ℝ hpq))
  | .realSymplectic _ hm _ => unitConjStarRing (transposeMatrixStarRing ℝ n)
    (altBlockReindexUnit ℝ hm) (Or.inr (transpose_altBlockReindexUnit ℝ hm))
  | .complexUnitary _ _ hpq _ => unitConjStarRing Matrix.instStarRing
    (signatureReindexUnit ℂ hpq) (Or.inl (conjTranspose_signatureReindexUnit ℂ hpq))
  | .complexOrthogonal => transposeMatrixStarRing ℂ n
  | .complexSymplectic _ hm _ => unitConjStarRing (transposeMatrixStarRing ℂ n)
    (altBlockReindexUnit ℂ hm) (Or.inr (transpose_altBlockReindexUnit ℂ hm))
  | .quatSymplectic _ _ hpq _ => unitConjStarRing Matrix.instStarRing
    (signatureReindexUnit ℍ[ℝ] hpq) (Or.inl (conjTranspose_signatureReindexUnit ℍ[ℝ] hpq))
  | .quatNonstandard => nonstandardQuatMatrixStarRing n
theorem starRing_realOrthogonal {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) : @Star.star _ (realOrthogonal p q hpq hle).starRing.toStar A =
      (signatureReindexUnit ℝ hpq).1 * Aᵀ * (signatureReindexUnit ℝ hpq).1 := (rfl)
theorem starRing_realSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℝ) : @Star.star _ (realSymplectic m hm hm_pos).starRing.toStar A =
      -((altBlockReindexUnit ℝ hm).1 * Aᵀ * (altBlockReindexUnit ℝ hm).1) := mul_neg _ _
theorem starRing_complexUnitary {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) : @Star.star _ (complexUnitary p q hpq hle).starRing.toStar A =
      (signatureReindexUnit ℂ hpq).1 * Aᴴ * (signatureReindexUnit ℂ hpq).1 := (rfl)
theorem starRing_complexOrthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star _ (complexOrthogonal (n := n)).starRing.toStar A = Aᵀ := (rfl)
theorem starRing_complexSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    @Star.star _ (complexSymplectic m hm hm_pos).starRing.toStar A =
      -((altBlockReindexUnit ℂ hm).1 * Aᵀ * (altBlockReindexUnit ℂ hm).1) := mul_neg _ _
theorem starRing_quatSymplectic {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (quatSymplectic p q hpq hle).starRing.toStar A =
      (signatureReindexUnit ℍ[ℝ] hpq).1 * Aᴴ * (signatureReindexUnit ℍ[ℝ] hpq).1 := (rfl)
theorem starRing_quatNonstandard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    @Star.star _ (quatNonstandard (n := n)).starRing.toStar A =
      (A.map nonstandardQuatStar)ᵀ := (rfl)
private lemma smc {n : ℕ} {R : Type} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
    (b h : Bool) {s : Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin n) R}
    (J : Matrix (Fin n) (Fin n) R) (hs : ∀ A, s A = if b then
      -(J * (if h then Aᴴ else Aᵀ) * J) else J * (if h then Aᴴ else Aᵀ) * J)
    (c : ℝ) (A : Matrix (Fin n) (Fin n) R) : s (c • A) = c • s A := by
  cases b <;> cases h <;> simp [hs, Matrix.transpose_smul, Matrix.conjTranspose_smul]
/-- Every canonical table involution is `ℝ`-linear (`StarModule ℝ`). -/
theorem starModule {n : ℕ} (r : InvolutionRow n) :
    @StarModule ℝ (Matrix (Fin n) (Fin n) r.tag.Carrier) _ r.starRing.toStar _ := by
  refine @StarModule.mk ℝ _ _ r.starRing.toStar _ fun c A ↦ ?_; rw [star_trivial c]
  cases r with
  | realOrthogonal _ _ hpq hle => exact smc false false _ (starRing_realOrthogonal hpq hle) c A
  | realSymplectic _ hm h => exact smc true false _ (starRing_realSymplectic hm h) c A
  | complexUnitary _ _ hpq hle => exact smc false true _ (starRing_complexUnitary hpq hle) c A
  | complexOrthogonal => exact Matrix.transpose_smul c A
  | complexSymplectic _ hm h => exact smc true false _ (starRing_complexSymplectic hm h) c A
  | quatSymplectic _ _ hpq hle => exact smc false true _ (starRing_quatSymplectic hpq hle) c A
  | quatNonstandard => exact Matrix.ext fun i j ↦ nonstandardQuatStarModule.star_smul c (A j i)
/-- The defining unitary-group equation from the last column of `\ref{prop-involution}`. -/
def UnitaryMem {n : ℕ} : (r : InvolutionRow n) →
    Matrix (Fin n) (Fin n) r.tag.Carrier → Prop
  | .realOrthogonal _ _ hpq _, A => let A' : Matrix (Fin n) (Fin n) ℝ := A
    A'ᵀ * (signatureReindexUnit ℝ hpq).1 * A' = (signatureReindexUnit ℝ hpq).1
  | .realSymplectic _ hm _, A => let A' : Matrix (Fin n) (Fin n) ℝ := A
    A'ᵀ * (altBlockReindexUnit ℝ hm).1 * A' = (altBlockReindexUnit ℝ hm).1
  | .complexUnitary _ _ hpq _, A => let A' : Matrix (Fin n) (Fin n) ℂ := A
    A'ᴴ * (signatureReindexUnit ℂ hpq).1 * A' = (signatureReindexUnit ℂ hpq).1
  | .complexOrthogonal, A => let A' : Matrix (Fin n) (Fin n) ℂ := A; A'ᵀ * A' = 1
  | .complexSymplectic _ hm _, A => let A' : Matrix (Fin n) (Fin n) ℂ := A
    A'ᵀ * (altBlockReindexUnit ℂ hm).1 * A' = (altBlockReindexUnit ℂ hm).1
  | .quatSymplectic _ _ hpq _, A => let A' : Matrix (Fin n) (Fin n) ℍ[ℝ] := A
    A'ᴴ * (signatureReindexUnit ℍ[ℝ] hpq).1 * A' = (signatureReindexUnit ℍ[ℝ] hpq).1
  | .quatNonstandard, A => let A' : Matrix (Fin n) (Fin n) ℍ[ℝ] := A
    (A'.map nonstandardQuatStar)ᵀ * A' = 1
@[simp] theorem unitaryMem_realOrthogonal {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℝ) : (realOrthogonal p q hpq hle).UnitaryMem A ↔
      Aᵀ * (signatureReindexUnit ℝ hpq).1 * A = (signatureReindexUnit ℝ hpq).1 := Iff.rfl
@[simp] theorem unitaryMem_realSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℝ) : (realSymplectic m hm hm_pos).UnitaryMem A ↔
      Aᵀ * (altBlockReindexUnit ℝ hm).1 * A = (altBlockReindexUnit ℝ hm).1 := Iff.rfl
@[simp] theorem unitaryMem_complexUnitary {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℂ) : (complexUnitary p q hpq hle).UnitaryMem A ↔
      Aᴴ * (signatureReindexUnit ℂ hpq).1 * A = (signatureReindexUnit ℂ hpq).1 := Iff.rfl
@[simp] theorem unitaryMem_complexOrthogonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (complexOrthogonal (n := n)).UnitaryMem A ↔ Aᵀ * A = 1 := Iff.rfl
@[simp] theorem unitaryMem_complexSymplectic {n m : ℕ} (hm : 2 * m = n) (hm_pos : 1 ≤ m)
    (A : Matrix (Fin n) (Fin n) ℂ) : (complexSymplectic m hm hm_pos).UnitaryMem A ↔
      Aᵀ * (altBlockReindexUnit ℂ hm).1 * A = (altBlockReindexUnit ℂ hm).1 := Iff.rfl
@[simp] theorem unitaryMem_quatSymplectic {n p q : ℕ} (hpq : p + q = n) (hle : q ≤ p)
    (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) : (quatSymplectic p q hpq hle).UnitaryMem A ↔
      Aᴴ * (signatureReindexUnit ℍ[ℝ] hpq).1 * A = (signatureReindexUnit ℍ[ℝ] hpq).1 := Iff.rfl
@[simp] theorem unitaryMem_quatNonstandard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℍ[ℝ]) :
    (quatNonstandard (n := n)).UnitaryMem A ↔ (A.map nonstandardQuatStar)ᵀ * A = 1 := Iff.rfl
private lemma unitary_conj_iff {A : Type*} [Ring A] (J : Aˣ) (B X : A) :
    J.1 * B * J⁻¹.1 * X = 1 ↔ B * J⁻¹.1 * X = J⁻¹.1 :=
  ⟨fun h ↦ by simpa [← mul_assoc] using congrArg (J⁻¹.1 * ·) h,
   fun h ↦ by rw [mul_assoc, mul_assoc, ← mul_assoc B, h, J.mul_inv]⟩
private lemma unitary_neg_conj_iff {A : Type*} [Ring A] (J : Aˣ) (hJ : J⁻¹.1 = -J.1)
    (B X : A) : J.1 * B * J⁻¹.1 * X = 1 ↔ B * J.1 * X = J.1 := by
  rw [unitary_conj_iff, hJ, mul_neg, neg_mul, neg_inj]
/-- Unified unitary group characterization across all seven rows of `\ref{prop-involution}`. -/
theorem mem_unitary_iff {n : ℕ} (r : InvolutionRow n)
    (A : Matrix (Fin n) (Fin n) r.tag.Carrier) :
    A ∈ @unitary _ _ r.starRing.toStarMul ↔ r.UnitaryMem A := by
  rw [@mem_unitary_iff_star_mul_eq_one _ _ r.starRing _ _ A]
  cases r with
  | realOrthogonal _ _ hpq _ => exact unitary_conj_iff (signatureReindexUnit ℝ hpq) _ _
  | realSymplectic _ hm _ => exact unitary_neg_conj_iff (altBlockReindexUnit ℝ hm) rfl _ _
  | complexUnitary _ _ hpq _ => exact unitary_conj_iff (signatureReindexUnit ℂ hpq) _ _
  | complexOrthogonal => rfl
  | complexSymplectic _ hm _ => exact unitary_neg_conj_iff (altBlockReindexUnit ℂ hm) rfl _ _
  | quatSymplectic _ _ hpq _ => exact unitary_conj_iff (signatureReindexUnit ℍ[ℝ] hpq) _ _
  | quatNonstandard => rfl

end InvolutionRow

/-! ### 4. First-kind vs second-kind dichotomy on `M_n(ℂ)` -/
private abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev DMat (D : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) D
/-- An involution `R` on `M_n(ℂ)` is of the *first kind* if it restricts to `id` on `ℂ · 1`. -/
def IsFirstKind {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ c : ℂ, @Star.star _ R.toStar (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = c • 1
/-- An involution `R` on `M_n(ℂ)` is of the *second kind* if it restricts to `conj` on `ℂ · 1`. -/
def IsSecondKind {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℂ)) : Prop :=
  ∀ c : ℂ, @Star.star _ R.toStar (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = star c • 1
theorem isFirstKind_iff {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℂ)) :
    IsFirstKind R ↔
      ∀ c : ℂ, @Star.star _ R.toStar (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = c • 1 := Iff.rfl
theorem isSecondKind_iff {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℂ)) :
    IsSecondKind R ↔
      ∀ c : ℂ, @Star.star _ R.toStar (c • (1 : Matrix (Fin n) (Fin n) ℂ)) = star c • 1 := Iff.rfl
private lemma complex_smul_one_inj {n : ℕ} [NeZero n] {a b : ℂ} (h : a • (1 : CMat n) = b • 1) :
    a = b := by simpa using congrArg (fun M : CMat n ↦ M 0 0) h
private lemma complex_center_action_eq_id_or_conj {n : ℕ} [NeZero n] (f : ℂ → CMat n)
    (hf_add : ∀ a b, f (a + b) = f a + f b) (hf_smul : ∀ (r : ℝ) a, f (r • a) = r • f a)
    (hf_one : f 1 = 1) (hf_I_sq : f Complex.I * f Complex.I = -(1 : CMat n))
    (hf_comm : ∀ A, A * f Complex.I = f Complex.I * A) :
    (∀ c, f c = c • 1) ∨ (∀ c, f c = star c • 1) := by
  obtain ⟨w, hw⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.center_eq_bot ℂ (CMat n) ▸
    Subalgebra.mem_center_iff.mpr hf_comm)
  have hw' := hw.symm.trans (Algebra.algebraMap_eq_smul_one w)
  have hw_sq : w ^ 2 = -1 := complex_smul_one_inj (n := n) <| by
    simpa [sq, smul_mul_assoc, mul_smul_comm, smul_smul, hw', neg_one_smul] using hf_I_sq
  have hd (c : ℂ) : f c = (c.re + c.im * w) • (1 : CMat n) := by
    conv_lhs => rw [show c = c.re • (1 : ℂ) + c.im • Complex.I by simp]
    rw [hf_add, hf_smul, hf_smul, hf_one, hw']; ext i j; simp [Complex.real_smul]; ring_nf
  exact ((mul_eq_zero.mp (by linear_combination hw_sq - Complex.I_sq :
      (w - Complex.I) * (w + Complex.I) = 0)).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left).imp
    (fun h c ↦ by rw [hd c, h, Complex.re_add_im c])
    (fun h c ↦ by rw [hd c, h]; congr 1; apply Complex.ext <;> simp)
/-- Every `ℝ`-algebra involution on `M_n(ℂ)` is of the first or second kind. -/
theorem isFirstKind_or_isSecondKind {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℂ))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) ℂ) _ R.toStar _) :
    IsFirstKind R ∨ IsSecondKind R := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Or.inl fun _ ↦ Subsingleton.elim _ _
  · refine @complex_center_action_eq_id_or_conj n ⟨hn⟩ (fun c ↦ @Star.star _ R.toStar (c • 1))
      (fun a b ↦ by rw [add_smul, R.star_add])
      (fun r a ↦ by rw [smul_assoc, hM.star_smul, star_trivial r])
      (by rw [one_smul, @star_one _ _ R.toStarMul])
      (by rw [← R.star_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, Complex.I_mul_I,
        neg_one_smul, ← neg_one_smul ℝ, hM.star_smul, star_trivial, @star_one _ _ R.toStarMul,
        neg_one_smul])
      (fun A ↦ by conv_lhs => rw [← R.star_involutive A, ← R.star_mul, smul_mul_assoc, one_mul,
        ← mul_one (@Star.star _ R.toStar A), ← mul_smul_comm, R.star_mul, R.star_involutive])
/-- For `n ≥ 1`, an involution on `M_n(ℂ)` cannot be of both the first and second kind. -/
theorem not_isFirstKind_and_isSecondKind {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) ℂ)) : ¬ (IsFirstKind R ∧ IsSecondKind R) := by
  rintro ⟨h1, h2⟩
  have := congrArg Complex.im (complex_smul_one_inj ((h1 Complex.I).symm.trans (h2 Complex.I)))
  norm_num at this
theorem isFirstKind_transposeMatrixStarRing (n : ℕ) : IsFirstKind (transposeMatrixStarRing ℂ n) :=
  fun c ↦ by rw [transposeMatrixStarRing_star, Matrix.transpose_smul, Matrix.transpose_one]
theorem isSecondKind_matrixInstStarRing (n : ℕ) :
    IsSecondKind (Matrix.instStarRing : StarRing (Matrix (Fin n) (Fin n) ℂ)) := fun c ↦ by simp
private lemma sae_map_star {A : Type*} {instA : Add A} {instM : Mul A} {instS : SMul ℝ A}
    {S₁ S₂ : Star A} (φ : @StarAlgEquiv ℝ A A instA instA instM instM instS instS S₁ S₂)
    (x : A) : φ (@Star.star A S₁ x) = @Star.star A S₂ (φ x) :=
  @StarRingEquiv.map_star' A A instA instA instM instM S₁ S₂
    (@StarAlgEquiv.toStarRingEquiv ℝ A A instA instA instM instM instS instS S₁ S₂ φ) x
private lemma algEquiv_complex_matrix_smul_one {n : ℕ} [NeZero n] (φ : CMat n ≃ₐ[ℝ] CMat n) :
    (∀ c : ℂ, φ (c • 1) = c • 1) ∨ (∀ c : ℂ, φ (c • 1) = star c • 1) :=
  complex_center_action_eq_id_or_conj (fun c ↦ φ (c • (1 : CMat n)))
    (fun a b ↦ by rw [add_smul, map_add]) (fun r a ↦ by rw [smul_assoc, map_smul])
    (by rw [one_smul, map_one]) (by rw [← map_mul, smul_mul_assoc, mul_smul_comm, one_mul,
      smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, map_one])
    (fun A ↦ by obtain ⟨B, rfl⟩ := φ.surjective A
                rw [← map_mul, ← map_mul, mul_smul_comm, mul_one, smul_mul_assoc, one_mul])
/-- Any `ℝ`-algebra `*`-isomorphism between two involutions on `M_n(ℂ)` preserves their kind. -/
theorem isFirstKind_iff_of_starAlgEquiv {n : ℕ} {R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℂ)}
    (φ : @StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ)
      _ _ _ _ _ _ R₁.toStar R₂.toStar) : IsFirstKind R₁ ↔ IsFirstKind R₂ := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  · have aux {S₁ S₂ : StarRing (CMat n)}
        (ψ : @StarAlgEquiv ℝ (CMat n) (CMat n) _ _ _ _ _ _ S₁.toStar S₂.toStar)
        (hS₁ : IsFirstKind S₁) : IsFirstKind S₂ := fun c ↦ by
      obtain ⟨d, hd⟩ : ∃ d : ℂ, ψ (d • (1 : CMat n)) = c • 1 := (@algEquiv_complex_matrix_smul_one
        n ⟨hn⟩ (@StarAlgEquiv.toAlgEquiv ℝ _ _ _ _ _ _ _ S₁.toStar S₂.toStar ψ)).elim
        (fun h ↦ ⟨c, h c⟩) (fun h ↦ ⟨star c, by simpa [star_star] using h (star c)⟩)
      have h1 := (sae_map_star ψ (d • (1 : CMat n))).symm; rwa [hd, hS₁ d, hd] at h1
    exact ⟨aux φ, aux (@StarAlgEquiv.symm ℝ _ _ _ _ _ _ _ _ R₁.toStar R₂.toStar φ)⟩

/-! ### 5. Scharlau's classification (`\ref{lem-scharlau}`, `\ref{eq-SU}`, `\ref{eq-multcong}`) -/
/-- The canonical reference involution `S` on `M_n(𝔻)` in Scharlau's representation. -/
@[instance_reducible]
noncomputable def baseStarRing (d : RealDivAlgTag) (n : ℕ) (isFirst : Bool) :
    StarRing (Matrix (Fin n) (Fin n) d.Carrier) :=
  match d, isFirst with
  | .real, _ => transposeMatrixStarRing ℝ n | .complex, true => transposeMatrixStarRing ℂ n
  | .complex, false => Matrix.instStarRing | .quaternion, _ => Matrix.instStarRing
@[simp] theorem baseStarRing_real (n : ℕ) (b : Bool) :
    baseStarRing .real n b = transposeMatrixStarRing ℝ n := (rfl)
@[simp] theorem baseStarRing_complex_true (n : ℕ) :
    baseStarRing .complex n true = transposeMatrixStarRing ℂ n := (rfl)
@[simp] theorem baseStarRing_complex_false (n : ℕ) :
    baseStarRing .complex n false = Matrix.instStarRing := (rfl)
@[simp] theorem baseStarRing_quaternion (n : ℕ) (b : Bool) :
    baseStarRing .quaternion n b = Matrix.instStarRing := (rfl)
/-- Boolean selecting the reference involution `S` for an involution `R` on `M_n(𝔻)`. -/
noncomputable def involutionKindBool {n : ℕ} (d : RealDivAlgTag)
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier)) : Bool :=
  match d with
  | .real => true | .complex => by classical exact decide (IsFirstKind R) | .quaternion => false
@[simp] theorem involutionKindBool_real {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℝ)) :
    involutionKindBool .real R = true := (rfl)
@[simp] theorem involutionKindBool_quaternion {n : ℕ}
    (R : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    involutionKindBool .quaternion R = false := (rfl)
theorem involutionKindBool_complex_eq_true_iff {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℂ)) :
    involutionKindBool .complex R = true ↔ IsFirstKind R := by classical simp [involutionKindBool]
theorem involutionKindBool_complex_eq_false_iff {n : ℕ} [NeZero n]
    {R : StarRing (Matrix (Fin n) (Fin n) ℂ)}
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) ℂ) _ R.toStar _) :
    involutionKindBool .complex R = false ↔ IsSecondKind R := by
  classical simp only [involutionKindBool, decide_eq_false_iff_not]
  exact ⟨(isFirstKind_or_isSecondKind R hM).resolve_left,
    fun h2 h1 ↦ not_isFirstKind_and_isSecondKind R ⟨h1, h2⟩⟩
/-- The canonical reference involution `S` associated with `R` on `M_n(𝔻)`. -/
@[instance_reducible]
noncomputable def involutionBaseStar (d : RealDivAlgTag) {n : ℕ}
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier)) :
    StarRing (Matrix (Fin n) (Fin n) d.Carrier) := baseStarRing d n (involutionKindBool d R)
@[simp] theorem involutionBaseStar_real {n : ℕ} (R : StarRing (Matrix (Fin n) (Fin n) ℝ)) :
    involutionBaseStar .real R = transposeMatrixStarRing ℝ n := (rfl)
@[simp] theorem involutionBaseStar_quaternion {n : ℕ}
    (R : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    involutionBaseStar .quaternion R = Matrix.instStarRing := (rfl)
theorem involutionBaseStar_complex_of_first {n : ℕ} {R : StarRing (Matrix (Fin n) (Fin n) ℂ)}
    (h : IsFirstKind R) : involutionBaseStar .complex R = transposeMatrixStarRing ℂ n := by
  dsimp only [involutionBaseStar]; rw [(involutionKindBool_complex_eq_true_iff R).mpr h]; rfl
theorem involutionBaseStar_complex_of_not_first {n : ℕ}
    {R : StarRing (Matrix (Fin n) (Fin n) ℂ)} (h : ¬ IsFirstKind R) :
    involutionBaseStar .complex R = Matrix.instStarRing := by
  classical dsimp only [involutionBaseStar, involutionKindBool]; rw [decide_eq_false h]; rfl
theorem involutionBaseStar_complex_of_second {n : ℕ} [NeZero n]
    {R : StarRing (Matrix (Fin n) (Fin n) ℂ)} (h : IsSecondKind R) :
    involutionBaseStar .complex R = Matrix.instStarRing :=
  involutionBaseStar_complex_of_not_first fun h1 ↦ not_isFirstKind_and_isSecondKind R ⟨h1, h⟩
/-- Same-kind condition in `\ref{lem-scharlau}` on `M_n(ℂ)`. -/
def SameComplexKind {n : ℕ} : (d : RealDivAlgTag) →
    StarRing (Matrix (Fin n) (Fin n) d.Carrier) →
    StarRing (Matrix (Fin n) (Fin n) d.Carrier) → Prop
  | .real, _, _ => True | .complex, R₁, R₂ => IsFirstKind R₁ ↔ IsFirstKind R₂
  | .quaternion, _, _ => True
@[simp] theorem sameComplexKind_real {n : ℕ} (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℝ)) :
    SameComplexKind .real R₁ R₂ ↔ True := Iff.rfl
@[simp] theorem sameComplexKind_complex {n : ℕ} (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℂ)) :
    SameComplexKind .complex R₁ R₂ ↔ (IsFirstKind R₁ ↔ IsFirstKind R₂) := Iff.rfl
@[simp] theorem sameComplexKind_quaternion {n : ℕ}
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) ℍ[ℝ])) :
    SameComplexKind .quaternion R₁ R₂ ↔ True := Iff.rfl
private lemma star_unit_scale_rep {K D : Type*} [Field K] [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] {n : ℕ} [NeZero n]
    (R S : StarRing (DMat D n))
    (hcomm : ∀ r : K, @Star.star _ R.toStar (@Star.star _ S.toStar
      (algebraMap K (DMat D n) r)) = algebraMap K _ r) :
    ∃ (U : (DMat D n)ˣ) (c : K), (∀ A, @Star.star _ R.toStar A = U.1 * (@Star.star _ S.toStar A) *
      U⁻¹.1) ∧ U.1 = algebraMap K _ c * (@Star.star _ S.toStar U.1) := by
  have _ : Algebra.IsCentral K (DMat D n) := Algebra.IsCentral.matrix K D (Fin n)
  obtain ⟨U, hU⟩ := TauCeti.exists_unit_conj_of_algEquiv K ({
    toFun := fun A ↦ @Star.star (DMat D n) R.toStar (@Star.star (DMat D n) S.toStar A)
    invFun := fun A ↦ @Star.star (DMat D n) S.toStar (@Star.star (DMat D n) R.toStar A)
    left_inv := fun _ ↦ by dsimp; rw [R.star_involutive, S.star_involutive]
    right_inv := fun _ ↦ by dsimp; rw [S.star_involutive, R.star_involutive]
    map_mul' := fun _ _ ↦ by rw [S.star_mul, R.star_mul]
    map_add' := fun _ _ ↦ by rw [S.star_add, R.star_add], commutes' := hcomm })
  have hstar (A : DMat D n) : @Star.star _ R.toStar A = U.1 * (@Star.star _ S.toStar A) *
      U⁻¹.1 := by simpa using hU (@Star.star (DMat D n) S.toStar A)
  have hmem : U.1 * (@Star.star (DMat D n) S.toStar U⁻¹.1) ∈ Subalgebra.center K (DMat D n) :=
    Subalgebra.mem_center_iff.mpr fun X ↦ by
      have hss := R.star_involutive X
      rw [hstar X, hstar _, S.star_mul, S.star_mul, S.star_involutive] at hss
      simpa [mul_assoc, ← S.star_mul, U.inv_mul, @star_one _ _ S.toStarMul] using
        (congrArg (· * (U.1 * @Star.star (DMat D n) S.toStar U⁻¹.1)) hss).symm
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.center_eq_bot K (DMat D n) ▸ hmem)
  exact ⟨U, c, hstar, by
    rw [hc, mul_assoc, ← S.star_mul, U.mul_inv, @star_one (DMat D n) _ S.toStarMul, mul_one]⟩
private lemma star_unit_pm_rep {K D : Type*} [Field K] [Ring D] [Nontrivial D] [Algebra K D]
    [Algebra.IsCentral K D] [IsSimpleRing D] [FiniteDimensional K D] {n : ℕ} [NeZero n]
    (R S : StarRing (DMat D n))
    (hS : ∀ c : K, @Star.star _ S.toStar (algebraMap K (DMat D n) c) = algebraMap K _ c)
    (hR : ∀ c : K, @Star.star _ R.toStar (algebraMap K (DMat D n) c) = algebraMap K _ c) :
    ∃ U : (DMat D n)ˣ, (@Star.star _ S.toStar U.1 = U.1 ∨ @Star.star _ S.toStar U.1 = -U.1) ∧
      ∀ A, @Star.star _ R.toStar A = U.1 * (@Star.star _ S.toStar A) * U⁻¹.1 := by
  obtain ⟨U, c, hstar, hU⟩ := star_unit_scale_rep R S fun c ↦ by rw [hS c, hR c]
  have hUS : @Star.star _ S.toStar U.1 = algebraMap K _ c * U.1 := by
    conv_lhs => rw [hU]; rw [S.star_mul, S.star_involutive, hS, ← Algebra.commutes]
  have hcsq : c ^ 2 = 1 := RingHom.injective (algebraMap K (DMat D n)) <| by
    rw [map_pow, map_one, sq, ← mul_one (algebraMap K _ c * _), ← U.mul_inv, ← mul_assoc,
      mul_assoc (algebraMap K _ c), ← hUS, ← hU, U.mul_inv]
  rcases sq_eq_one_iff.mp hcsq with rfl | rfl <;>
    [exact ⟨U, Or.inl (by simpa using hUS), hstar⟩; exact ⟨U, Or.inr (by simpa using hUS), hstar⟩]
private lemma complex_secondKind_conj_rep {n : ℕ} [NeZero n] (R : StarRing (CMat n))
    (h2 : IsSecondKind R) : ∃ U : (CMat n)ˣ, (U.1ᴴ = U.1 ∨ U.1ᴴ = -U.1) ∧
      ∀ A : CMat n, @Star.star _ R.toStar A = U.1 * Aᴴ * U⁻¹.1 := by
  obtain ⟨U₀, c, hstar₀, hU₀⟩ := star_unit_scale_rep (K := ℂ) (D := ℂ) R Matrix.instStarRing
    fun z ↦ by simpa [Algebra.algebraMap_eq_smul_one,
      @star_one (CMat n) _ Matrix.instStarRing.toStarMul] using h2 (star z)
  have hU₀' : U₀.1 = c • U₀.1ᴴ := by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hU₀; exact hU₀
  have hUH : U₀.1ᴴ = star c • U₀.1 := by simpa using congrArg Matrix.conjTranspose hU₀'
  have hcc : c * star c = 1 := complex_smul_one_inj (n := n) <| by
    simpa [hUH, smul_mul_assoc, smul_smul, U₀.mul_inv] using (congrArg (· * U₀⁻¹.1) hU₀').symm
  let μ : ℂ := if c = -1 then Complex.I else 1 + star c
  have hμ_ne : μ ≠ 0 := by
    dsimp [μ]; split_ifs with h <;> [exact Complex.I_ne_zero;
      exact fun h0 ↦ h (by simpa using congrArg star (eq_neg_of_add_eq_zero_right h0))]
  have hμ_eq : μ * c = star μ := by
    dsimp [μ]; split_ifs with h; · simp [h]
    rw [add_mul, one_mul, show (starRingEnd ℂ) c * c = 1 from (mul_comm _ c).trans hcc,
      map_add, map_one, Complex.conj_conj, add_comm]
  refine ⟨Units.map (algebraMap ℂ (CMat n)).toMonoidHom (Units.mk0 μ hμ_ne) * U₀, Or.inl ?_,
    fun A ↦ ?_⟩
  · simp [Algebra.algebraMap_eq_smul_one, ← hμ_eq, mul_smul, ← hU₀']
  · rw [hstar₀ A]; simp [Algebra.algebraMap_eq_smul_one, smul_smul, hμ_ne, mul_assoc]; rfl
private lemma complex_firstKind_conj_rep {n : ℕ} [NeZero n] (R : StarRing (CMat n))
    (h1 : IsFirstKind R) : ∃ U : (CMat n)ˣ, (U.1ᵀ = U.1 ∨ U.1ᵀ = -U.1) ∧
      ∀ A : CMat n, @Star.star _ R.toStar A = U.1 * Aᵀ * U⁻¹.1 :=
  star_unit_pm_rep (K := ℂ) (D := ℂ) R (transposeMatrixStarRing ℂ n)
    (fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, transposeMatrixStarRing_star])
    (fun c ↦ by rw [Algebra.algebraMap_eq_smul_one, h1 c])
private lemma isCentral_real_quaternion : Algebra.IsCentral ℝ ℍ[ℝ] :=
  TauCeti.QuaternionAlgebra.isCentral_of_j_sq_ne_zero_or_discr_ne_zero
    (K := ℝ) (a := -1) (b := 0) (c := -1) (Or.inl (by norm_num))
private lemma quat_conj_rep {n : ℕ} [NeZero n] (R : StarRing (DMat ℍ[ℝ] n))
    (hM : @StarModule ℝ (DMat ℍ[ℝ] n) _ R.toStar _) :
    ∃ U : (DMat ℍ[ℝ] n)ˣ, (U.1ᴴ = U.1 ∨ U.1ᴴ = -U.1) ∧
      ∀ A : DMat ℍ[ℝ] n, @Star.star _ R.toStar A = U.1 * Aᴴ * U⁻¹.1 :=
  @star_unit_pm_rep ℝ ℍ[ℝ] _ _ _ _ isCentral_real_quaternion _ _ _ _ R Matrix.instStarRing
    (fun r ↦ by change (algebraMap ℝ (DMat ℍ[ℝ] n) r)ᴴ = _; simp [Algebra.algebraMap_eq_smul_one])
    (fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, hM.star_smul, star_trivial,
      @star_one _ _ R.toStarMul])

private lemma real_conj_rep {n : ℕ} [NeZero n] (R : StarRing (DMat ℝ n))
    (hM : @StarModule ℝ (DMat ℝ n) _ R.toStar _) :
    ∃ U : (DMat ℝ n)ˣ, (U.1ᵀ = U.1 ∨ U.1ᵀ = -U.1) ∧
      ∀ A : DMat ℝ n, @Star.star _ R.toStar A = U.1 * Aᵀ * U⁻¹.1 :=
  star_unit_pm_rep (K := ℝ) (D := ℝ) R (transposeMatrixStarRing ℝ n)
    (fun r ↦ by simp [Algebra.algebraMap_eq_smul_one, transposeMatrixStarRing_star])
    (fun r ↦ by rw [Algebra.algebraMap_eq_smul_one, hM.star_smul, star_trivial,
      @star_one _ _ R.toStarMul])

/-- **Scharlau's involution representation (`\ref{lem-scharlau}`, `\ref{eq-SU}`)**: every
`ℝ`-algebra involution `R` on `M_n(𝔻)` (`n ≥ 1`) has the form `A ↦ U * A^S * U⁻¹` with
`U ∈ GL_n(𝔻)` and `U^S = ± U`. -/
theorem exists_unit_conj_involution (d : RealDivAlgTag) {n : ℕ} [NeZero n]
    (R : StarRing (Matrix (Fin n) (Fin n) d.Carrier))
    (hM : @StarModule ℝ (Matrix (Fin n) (Fin n) d.Carrier) _ R.toStar _) :
    ∃ U : (Matrix (Fin n) (Fin n) d.Carrier)ˣ,
      (@Star.star _ (involutionBaseStar d R).toStar U.1 = U.1 ∨
        @Star.star _ (involutionBaseStar d R).toStar U.1 = -U.1) ∧
      ∀ A : Matrix (Fin n) (Fin n) d.Carrier,
        @Star.star _ R.toStar A =
          U.1 * (@Star.star _ (involutionBaseStar d R).toStar A) * U⁻¹.1 := by
  cases d with
  | real => exact real_conj_rep R hM
  | complex =>
    rcases isFirstKind_or_isSecondKind R hM with h1 | h2
    · rw [involutionBaseStar_complex_of_first h1]; exact complex_firstKind_conj_rep R h1
    · rw [involutionBaseStar_complex_of_second h2]; exact complex_secondKind_conj_rep R h2
  | quaternion => exact quat_conj_rep R hM

private def starUnit {A : Type*} [Ring A] (S : StarRing A) (W : Aˣ) : Aˣ where
  val := @Star.star A S.toStar W.1; inv := @Star.star A S.toStar W⁻¹.1
  val_inv := by rw [← S.star_mul, W.inv_mul, @star_one A _ S.toStarMul]
  inv_val := by rw [← S.star_mul, W.mul_inv, @star_one A _ S.toStarMul]
private lemma multCong_of_conj_fun {K D : Type*} [Field K] [Ring D] [Nontrivial D] [Algebra K D]
    [Algebra.IsCentral K D] {n : ℕ} [NeZero n] (R₂ S : StarRing (DMat D n))
    (f₁ : DMat D n → DMat D n) {U V : (DMat D n)ˣ}
    (hf₁ : ∀ A, f₁ A = U.1 * (@Star.star _ S.toStar A) * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * (@Star.star _ S.toStar A) * V⁻¹.1)
    (W₀ : (DMat D n)ˣ) (hstar : ∀ A, W₀.1 * f₁ A * W₀⁻¹.1 =
      @Star.star _ R₂.toStar (W₀.1 * A * W₀⁻¹.1)) : ∃ (lam : Kˣ) (W : (DMat D n)ˣ),
      V.1 = (algebraMap K D (lam : K)) • (W.1 * U.1 * (@Star.star _ S.toStar W.1)) := by
  let sW₀ := starUnit S W₀; let A₀ := W₀ * U; let B₀ := V * sW₀⁻¹
  have hconj (X : DMat D n) : A₀.1 * X * A₀⁻¹.1 = B₀.1 * X * B₀⁻¹.1 := by
    have h := hstar (@Star.star (DMat D n) S.toStar X); rw [hf₁, hV, S.star_involutive] at h
    simpa [A₀, B₀, sW₀, starUnit, S.star_mul, S.star_involutive, mul_assoc] using h
  have _ : Algebra.IsCentral K (DMat D n) := Algebra.IsCentral.matrix K D (Fin n)
  have hmem : (A₀⁻¹ * B₀).1 ∈ Subalgebra.center K (DMat D n) :=
    Subalgebra.mem_center_iff.mpr fun X ↦ by
      simpa [mul_assoc] using congrArg (fun Y ↦ A₀⁻¹.1 * Y * B₀.1) (hconj X)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.center_eq_bot K (DMat D n) ▸ hmem)
  have hc0 : c ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (· * (B₀⁻¹ * A₀).1) hc; simp [h0, mul_assoc] at h1
  refine ⟨Units.mk0 c hc0, W₀, ?_⟩
  have hB₀ : B₀.1 = (algebraMap K D c) • A₀.1 := by
    rw [show B₀.1 = algebraMap K (DMat D n) c * A₀.1 from by rw [Algebra.commutes, hc]; simp,
      ← Algebra.smul_def]; ext i j; simp [Algebra.smul_def]
  rw [show V.1 = B₀.1 * sW₀.1 from by simp [B₀, mul_assoc], hB₀, smul_mul_assoc]; rfl
private lemma multCong_imp_starAlgEquiv {D : Type*} [Ring D] [Algebra ℝ D] {n : ℕ}
    (R₁ R₂ S : StarRing (DMat D n)) {U V : (DMat D n)ˣ}
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * (@Star.star _ S.toStar A) * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * (@Star.star _ S.toStar A) * V⁻¹.1)
    {lam : Dˣ} {W : (DMat D n)ˣ} (hlam_mem : (lam : D) ∈ Subalgebra.center ℝ D)
    (hV_eq : V.1 = (lam : D) • (W.1 * U.1 * (@Star.star _ S.toStar W.1))) :
    Nonempty (@StarAlgEquiv ℝ (DMat D n) (DMat D n) _ _ _ _ _ _ R₁.toStar R₂.toStar) := by
  refine ⟨@StarAlgEquiv.ofAlgEquiv ℝ (DMat D n) (DMat D n) _ _ _ _ _ R₁.toStar R₂.toStar
    { toFun := fun A ↦ W.1 * A * W⁻¹.1, invFun := fun A ↦ W⁻¹.1 * A * W.1
      left_inv := fun _ ↦ by simp [mul_assoc], right_inv := fun _ ↦ by simp [mul_assoc]
      map_mul' := fun _ _ ↦ by simp [mul_assoc], map_add' := fun _ _ ↦ by simp [mul_add, add_mul]
      commutes' := fun _ ↦ by simp [Algebra.algebraMap_eq_smul_one] }
    fun A ↦ ?_⟩
  have hcs (X Y : DMat D n) : X * ((lam : D) • Y) = (lam : D) • (X * Y) := by
    ext i j; simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc, Subalgebra.mem_center_iff.mp hlam_mem (X i k), mul_assoc]
  change W.1 * (@Star.star _ R₁.toStar A) * W⁻¹.1 = @Star.star _ R₂.toStar (W.1 * A * W⁻¹.1)
  rw [hU A, hV _, S.star_mul, S.star_mul, ← mul_one (W.1 * _ * W⁻¹.1), ← V.mul_inv]
  rw [← mul_assoc]; congr 1; rw [hV_eq, hcs, smul_mul_assoc]
  simp only [mul_assoc, W.inv_mul_cancel_left, U.inv_mul_cancel_left]
  congr 3; rw [← mul_assoc _ (@Star.star _ S.toStar W⁻¹.1), ← S.star_mul W⁻¹.1 W.1, W.inv_mul,
    @star_one _ _ S.toStarMul, one_mul]
private noncomputable def cMapM (n : ℕ) : CMat n →+* CMat n := (starRingEnd ℂ).mapMatrix
private lemma cMapM_id {n : ℕ} (X : CMat n) : cMapM n (cMapM n X) = X := by ext i j; simp [cMapM]
private lemma cMapM_conjTranspose {n : ℕ} (X : CMat n) : cMapM n Xᴴ = (cMapM n X)ᴴ := by
  ext i j; simp [cMapM, Matrix.conjTranspose_apply]
private lemma multCong_of_conj_fixed {n : ℕ} (S : StarRing (CMat n)) {U W₁ : (CMat n)ˣ}
    {lam : ℂˣ} {M₀ : CMat n} (hmapS : ∀ X : CMat n, cMapM n (@Star.star _ S.toStar X) =
      @Star.star _ S.toStar (cMapM n X)) (hW₁ : W₁.1 * U.1 * @Star.star _ S.toStar W₁.1 = M₀)
    (hM₀ : cMapM n M₀ = (lam : ℂ) • M₀) :
    ∃ W : (CMat n)ˣ, cMapM n U.1 = (lam : ℂ) • (W.1 * U.1 * @Star.star _ S.toStar W.1) := by
  let Wc := Units.map (cMapM n).toMonoidHom W₁
  have hm : Wc.1 * cMapM n U.1 * @Star.star _ S.toStar Wc.1 =
      (lam : ℂ) • (W₁.1 * U.1 * @Star.star _ S.toStar W₁.1) := by
    have h := congrArg (cMapM n) hW₁; rwa [map_mul, map_mul, hmapS, hM₀, ← hW₁] at h
  have h2 := congrArg (fun X ↦ Wc⁻¹.1 * X * @Star.star _ S.toStar Wc⁻¹.1) hm
  simp only [← mul_assoc, Wc.inv_mul, one_mul] at h2
  rw [mul_assoc, ← S.star_mul, Wc.inv_mul, @star_one _ _ S.toStarMul, mul_one] at h2
  exact ⟨Wc⁻¹ * W₁, by
    simpa [Units.val_mul, S.star_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] using h2⟩
private lemma complex_map_star_multCong_transpose {n : ℕ} {U : (CMat n)ˣ}
    (hU : U.1ᵀ = U.1 ∨ U.1ᵀ = -U.1) : ∃ W : (CMat n)ˣ, cMapM n U.1 = W.1 * U.1 * W.1ᵀ := by
  rcases hU with hU | hU
  · obtain ⟨W₁, hW₁⟩ := Matrix.exists_unit_mul_mul_transpose_eq_one_complex hU
    simpa [transposeMatrixStarRing_star] using multCong_of_conj_fixed
      (transposeMatrixStarRing ℂ n) (fun _ ↦ rfl) (lam := 1) hW₁ (by simp)
  · obtain ⟨m, e, W₁, hW₁⟩ := Matrix.exists_even_unit_mul_reindex_mul_transpose_eq_altBlockMatrix
      (by norm_num : (2 : ℂ) ≠ 0) hU
    simpa [transposeMatrixStarRing_star] using multCong_of_conj_fixed
      (transposeMatrixStarRing ℂ n) (fun _ ↦ rfl) (lam := 1) (W₁ := reindexUnit e.symm W₁)
      (M₀ := (Matrix.altBlockMatrix ℂ m).reindex e.symm e.symm)
      (by have hr := congrArg (Matrix.reindex e.symm e.symm) hW₁
          rw [← reindex_mul_reindex, ← reindex_mul_reindex] at hr
          simpa [reindexUnit, Matrix.reindex_apply, Matrix.submatrix_submatrix,
            transposeMatrixStarRing_star] using hr)
      (by ext i j; simp [cMapM, Matrix.reindex_apply, Matrix.altBlockMatrix_apply]
          split_ifs <;> simp)
private lemma complex_map_star_multCong_conjTranspose {n : ℕ} {U : (CMat n)ˣ}
    (hU : U.1ᴴ = U.1 ∨ U.1ᴴ = -U.1) :
    ∃ (lam : ℂˣ) (W : (CMat n)ˣ), cMapM n U.1 = (lam : ℂ) • (W.1 * U.1 * W.1ᴴ) := by
  rcases hU with hU | hU
  · obtain ⟨p, q, h, W₁, hW₁⟩ := Matrix.exists_signatureDiag_congr_rclike (𝕜 := ℂ) hU
    exact ⟨1, multCong_of_conj_fixed Matrix.instStarRing cMapM_conjTranspose (lam := 1) hW₁
      (by ext i j; simp [cMapM, Matrix.reindex_apply, Matrix.signatureDiag_apply]
          split_ifs <;> simp)⟩
  · obtain ⟨p, q, h, lam₀, W₁, _, hW₁⟩ :=
      Matrix.exists_signatureDiag_mul_congr_le_skewHermitian_complex hU
    refine ⟨Units.map (starRingEnd ℂ).toMonoidHom lam₀ * lam₀⁻¹,
      multCong_of_conj_fixed Matrix.instStarRing cMapM_conjTranspose hW₁ ?_⟩
    ext i j; simp [cMapM, Matrix.reindex_apply, Matrix.signatureDiag_apply]
    split_ifs <;> simp
private lemma starAlgEquiv_iff_multCong_complex {n : ℕ} [NeZero n]
    (R₁ R₂ S₁ S₂ : StarRing (CMat n)) {U V : (CMat n)ˣ}
    (hS₁ : (IsFirstKind R₁ → S₁ = transposeMatrixStarRing ℂ n) ∧
      (¬ IsFirstKind R₁ → S₁ = Matrix.instStarRing))
    (hS₂ : (IsFirstKind R₂ → S₂ = transposeMatrixStarRing ℂ n) ∧
      (¬ IsFirstKind R₂ → S₂ = Matrix.instStarRing))
    (hU_sym : @Star.star _ S₁.toStar U.1 = U.1 ∨ @Star.star _ S₁.toStar U.1 = -U.1)
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * (@Star.star _ S₁.toStar A) * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * (@Star.star _ S₂.toStar A) * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (CMat n) (CMat n) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      (IsFirstKind R₁ ↔ IsFirstKind R₂) ∧ ∃ (lam : ℂˣ) (W : (CMat n)ˣ),
        (lam : ℂ) ∈ Subalgebra.center ℝ ℂ ∧
        V.1 = (lam : ℂ) • (W.1 * U.1 * (@Star.star _ S₁.toStar W.1)) := by
  have hS_eq : (IsFirstKind R₁ ↔ IsFirstKind R₂) → S₁ = S₂ := fun hk ↦ by
    by_cases h1 : IsFirstKind R₁ <;>
      [rw [hS₁.1 h1, hS₂.1 (hk.mp h1)]; rw [hS₁.2 h1, hS₂.2 (mt hk.mpr h1)]]
  refine ⟨fun ⟨φ⟩ ↦ ?_, fun ⟨hk, _, _, hlam, hV_eq⟩ ↦
    multCong_imp_starAlgEquiv R₁ R₂ S₁ hU (fun A ↦ by rw [hV A, hS_eq hk]) hlam hV_eq⟩
  have hk : IsFirstKind R₁ ↔ IsFirstKind R₂ := isFirstKind_iff_of_starAlgEquiv φ; refine ⟨hk, ?_⟩
  have hV' (A : CMat n) : @Star.star _ R₂.toStar A =
      V.1 * (@Star.star _ S₁.toStar A) * V⁻¹.1 := by rw [hV A, hS_eq hk]
  have _ : Algebra.IsCentral ℂ (CMat n) := Algebra.IsCentral.matrix ℂ ℂ (Fin n)
  let φAlg : CMat n ≃ₐ[ℝ] CMat n := @StarAlgEquiv.toAlgEquiv ℝ _ _ _ _ _ _ _ R₁.toStar R₂.toStar φ
  rcases algEquiv_complex_matrix_smul_one φAlg with hlin | hconj
  · obtain ⟨W₀, hW₀⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ ({ φAlg.toRingEquiv with
      commutes' := fun c ↦ by simp [Algebra.algebraMap_eq_smul_one, hlin c] })
    obtain ⟨lam, W, hV_eq⟩ := multCong_of_conj_fun (K := ℂ) R₂ S₁ (@Star.star _ R₁.toStar)
      hU hV' W₀ fun A ↦ by rw [← hW₀ A, ← hW₀]; exact sae_map_star φ A
    exact ⟨lam, W, Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _, hV_eq⟩
  · obtain ⟨W₀, hW₀⟩ := TauCeti.exists_unit_conj_of_algEquiv ℂ
      ({ toFun := fun A ↦ φAlg (cMapM n A), invFun := fun A ↦ cMapM n (φAlg.symm A)
         left_inv := fun _ ↦ by simp [cMapM_id], right_inv := fun _ ↦ by simp [cMapM_id]
         map_mul' := fun _ _ ↦ by simp, map_add' := fun _ _ ↦ by simp
         commutes' := fun c ↦ by
           have hc : cMapM n (c • (1 : CMat n)) = star c • 1 := by
             ext i j; simp [cMapM, Matrix.one_apply]; split_ifs <;> simp
           rw [Algebra.algebraMap_eq_smul_one, hc, hconj (star c), star_star] })
    have hφ (A : CMat n) : φ (cMapM n A) = W₀.1 * A * W₀⁻¹.1 := hW₀ A
    let Uconj := Units.map (cMapM n).toMonoidHom U
    have hf₁ (A : CMat n) : cMapM n (@Star.star _ R₁.toStar (cMapM n A)) =
        Uconj.1 * (@Star.star _ S₁.toStar A) * Uconj⁻¹.1 := by
      have hcS₁ : cMapM n (@Star.star _ S₁.toStar (cMapM n A)) = @Star.star _ S₁.toStar A := by
        by_cases h1 : IsFirstKind R₁ <;> [rw [hS₁.1 h1]; rw [hS₁.2 h1]] <;>
          ext i j <;> simp [cMapM, transposeMatrixStarRing_star]
      simpa [Uconj, hcS₁] using congrArg (cMapM n) (hU (cMapM n A))
    obtain ⟨lam₁, W₁, hV_eq⟩ := multCong_of_conj_fun (K := ℂ) R₂ S₁
      (fun A ↦ cMapM n (@Star.star _ R₁.toStar (cMapM n A))) (U := Uconj) hf₁ hV' W₀ fun A ↦ by
      rw [← hφ, cMapM_id, sae_map_star, hφ A]
    obtain ⟨lam₂, W₂, hU_eq⟩ : ∃ (lam₂ : ℂˣ) (W₂ : (CMat n)ˣ),
        Uconj.1 = (lam₂ : ℂ) • (W₂.1 * U.1 * (@Star.star _ S₁.toStar W₂.1)) := by
      by_cases h1 : IsFirstKind R₁
      · rw [hS₁.1 h1] at hU_sym ⊢; obtain ⟨W₂, hW₂⟩ := complex_map_star_multCong_transpose hU_sym
        exact ⟨1, W₂, by simpa [Uconj, transposeMatrixStarRing_star] using hW₂⟩
      · rw [hS₁.2 h1] at hU_sym ⊢; exact complex_map_star_multCong_conjTranspose hU_sym
    exact ⟨lam₁ * lam₂, W₁ * W₂, Subalgebra.mem_center_iff.mpr fun _ ↦ mul_comm _ _, by
      simpa [Units.val_mul, S₁.star_mul, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc,
        hU_eq] using hV_eq⟩
private lemma starAlgEquiv_iff_multCong_true (D : Type*) [Ring D] [Nontrivial D] [Algebra ℝ D]
    [Algebra.IsCentral ℝ D] [IsSimpleRing D] [FiniteDimensional ℝ D] {n : ℕ} [NeZero n]
    (S R₁ R₂ : StarRing (DMat D n)) {U V : (DMat D n)ˣ}
    (hU : ∀ A, @Star.star _ R₁.toStar A = U.1 * (@Star.star _ S.toStar A) * U⁻¹.1)
    (hV : ∀ A, @Star.star _ R₂.toStar A = V.1 * (@Star.star _ S.toStar A) * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (DMat D n) (DMat D n) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      True ∧ ∃ (lam : Dˣ) (W : (DMat D n)ˣ), (lam : D) ∈ Subalgebra.center ℝ D ∧
        V.1 = (lam : D) • (W.1 * U.1 * (@Star.star _ S.toStar W.1)) := by
  refine ⟨fun ⟨φ⟩ ↦ ⟨trivial, ?_⟩, fun ⟨_, _, _, hlam, hV_eq⟩ ↦
    multCong_imp_starAlgEquiv R₁ R₂ S hU hV hlam hV_eq⟩
  have _ : Algebra.IsCentral ℝ (DMat D n) := Algebra.IsCentral.matrix ℝ D (Fin n)
  obtain ⟨W₀, hW₀⟩ := TauCeti.exists_unit_conj_of_algEquiv ℝ
    (@StarAlgEquiv.toAlgEquiv ℝ _ _ _ _ _ _ _ R₁.toStar R₂.toStar φ)
  obtain ⟨lam, W, hV_eq⟩ := multCong_of_conj_fun (K := ℝ) R₂ S (@Star.star _ R₁.toStar) hU hV W₀
    fun A ↦ by rw [← hW₀ A, ← hW₀]; exact sae_map_star φ A
  exact ⟨Units.map (algebraMap ℝ D).toMonoidHom lam, W,
    Subalgebra.mem_center_iff.mpr fun y ↦ (Algebra.commutes _ y).symm, hV_eq⟩

/-- **Scharlau's isomorphism criterion (`\ref{lem-scharlau}`, `\ref{eq-multcong}`)**: two
involutions `R₁, R₂` on `M_n(𝔻)` (`n ≥ 1`) are `ℝ`-`*`-isomorphic iff they have the same kind
on `M_n(ℂ)` and their representing units satisfy `V = λ W U W^S` (`λ ∈ Z(𝔻)ˣ`, `W ∈ GL_n(𝔻)`). -/
theorem starAlgEquiv_iff_multCong (d : RealDivAlgTag) {n : ℕ} [NeZero n]
    (R₁ R₂ : StarRing (Matrix (Fin n) (Fin n) d.Carrier))
    {U V : (Matrix (Fin n) (Fin n) d.Carrier)ˣ}
    (hU_sym : @Star.star _ (involutionBaseStar d R₁).toStar U.1 = U.1 ∨
      @Star.star _ (involutionBaseStar d R₁).toStar U.1 = -U.1)
    (hU : ∀ A : Matrix (Fin n) (Fin n) d.Carrier,
      @Star.star _ R₁.toStar A = U.1 * (@Star.star _ (involutionBaseStar d R₁).toStar A) * U⁻¹.1)
    (hV : ∀ A : Matrix (Fin n) (Fin n) d.Carrier,
      @Star.star _ R₂.toStar A =
        V.1 * (@Star.star _ (involutionBaseStar d R₂).toStar A) * V⁻¹.1) :
    Nonempty (@StarAlgEquiv ℝ (Matrix (Fin n) (Fin n) d.Carrier)
      (Matrix (Fin n) (Fin n) d.Carrier) _ _ _ _ _ _ R₁.toStar R₂.toStar) ↔
      SameComplexKind d R₁ R₂ ∧
      ∃ (lam : d.Carrierˣ) (W : (Matrix (Fin n) (Fin n) d.Carrier)ˣ),
        (lam : d.Carrier) ∈ Subalgebra.center ℝ d.Carrier ∧
        V.1 = (lam : d.Carrier) •
          (W.1 * U.1 * (@Star.star _ (involutionBaseStar d R₁).toStar W.1)) := by
  cases d with
  | real => exact starAlgEquiv_iff_multCong_true ℝ (transposeMatrixStarRing ℝ n) R₁ R₂ hU hV
  | complex =>
    exact starAlgEquiv_iff_multCong_complex R₁ R₂ (involutionBaseStar .complex R₁)
      (involutionBaseStar .complex R₂)
      ⟨involutionBaseStar_complex_of_first, involutionBaseStar_complex_of_not_first⟩
      ⟨involutionBaseStar_complex_of_first, involutionBaseStar_complex_of_not_first⟩ hU_sym hU hV
  | quaternion =>
    have _ := isCentral_real_quaternion
    exact starAlgEquiv_iff_multCong_true ℍ[ℝ] Matrix.instStarRing R₁ R₂ hU hV
end Papers.arxiv_2204_12014
