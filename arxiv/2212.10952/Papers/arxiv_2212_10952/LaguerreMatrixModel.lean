module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Alexandrov, "On W-operators and
   superintegrability for dessins d'enfant", arXiv:2212.10952 (v1),
   https://arxiv.org/abs/2212.10952, DOI: https://doi.org/10.1140/epjc/s10052-023-11308-1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10952.ComplexWishartBartlett
public import Papers.arxiv_2212_10952.GaussianMatrixModel

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Papers.arxiv_2212_10952.DessinHurwitz
import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Density
import TauCeti.RepresentationTheory.CharacterTable.CentralCharacter
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RingTheory.MvPolynomial.Symmetric.PowerSum.Basic

/-!
# Ambjørn--Chekhov Laguerre Matrix Model, Miwa Parametrization & Erratum 2 (Eqs. (18)–(20))

Formalizes the Miwa parametrization `evalMiwa` (Eq. (18) of `MM.tex`), the complex Wishart Schur
superintegrability theorem `𝔼[s_μ(A * (Zᴴ * Z))] = [N]^μ · s_μ(A)` under
`stdComplexGaussianMatrix N M`, the repaired Ambjørn--Chekhov positive-definite Hermitian matrix
model Eqs. (19)–(20) for `M ≤ N` and positive diagonal `Λ = diag(λ₁, ..., λ_M)`, and the
Erratum 2 counterexamples for `arXiv:2212.10952v1`.

## Main declarations

* `Papers.arxiv_2212_10952.evalMiwa`, `Papers.arxiv_2212_10952.evalMiwa_timeSchur_eq_schurPoly`:
  Miwa substitution `t_k = (1/k) Tr(Λ^{-k})` (Eq. (18)) sending `timeSchur ℂ μ` to
  `Matrix.schurPoly M (ofPartition μ) Λ⁻¹`.
* `Papers.arxiv_2212_10952.integral_cycleTrace_mul_conjTranspose_mul_stdComplexGaussianMatrix`,
  `Papers.arxiv_2212_10952.integrable_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix`,
  `Papers.arxiv_2212_10952.integral_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix`:
  exact Wishart cycle-trace and Schur polynomial expectation
  `𝔼[s_μ(A * (Zᴴ * Z))] = [N]^μ · s_μ(A)`.
* `Papers.arxiv_2212_10952.laguerreNormConst`,
  `Papers.arxiv_2212_10952.integral_laguerreConeWeight`,
  `Papers.arxiv_2212_10952.integral_laguerreCone_schurPoly`,
  `Papers.arxiv_2212_10952.integral_laguerreCone_schurPoly_div`,
  `Papers.arxiv_2212_10952.integral_laguerreCone_expTimeCoeff_eq_coeff_zMiwaDeg`:
  repaired Laguerre partition normalization `(∏ i, λ_i)^N / Γ_M^ℂ(N)`, superintegrability
  identity (Eq. (20)), and generating-series `[t^α]` coefficient match with `Z(t, [Λ^{-1}])`
  (Eq. (19)) for `M ≤ N` and `0 < λ_i`.
* `Papers.arxiv_2212_10952.laguerre_sign_error_counterexample`,
  `Papers.arxiv_2212_10952.not_integrableOn_laguerreCone_of_lt`,
  `Papers.arxiv_2212_10952.not_integrableOn_laguerreCone_one_zero`,
  `Papers.arxiv_2212_10952.not_integrableOn_laguerreCone_two_one`:
  Erratum 2 counterexamples showing the `(-det Λ)^N` sign discrepancy (`-1 ≠ +1` at `M = N = 1`,
  `Λ = 1`, `λ = ⊥`) and divergence of the cone integral for `N < M` (`(1, 0)` and `(2, 1)`).

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 3: Eqs. (18)–(20).

## Formalization Notes

See `README.md#formalization-notes`, Erratum 2:
1. Eqs. (19) and (20) carry the prefactor `(-det Λ)^N` (omitting `Γ_M^ℂ(N)⁻¹` and introducing
   `(-1)^{MN}` sign errors, e.g. `-1 ≠ +1` at `M = N = 1, Λ = 1, λ = ⊥`).
2. `MM.tex:443` claims that `M` is independent of `N`, whereas Lebesgue integrability of
   `(det Φ)^{N-M} exp(-Tr(Λ Φ))` on `ℋ_M^+` holds if and only if `M ≤ N`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Complex Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti
  TauCeti.SymmetricFunction
open scoped BigOperators ComplexOrder ENNReal Matrix MonoidAlgebra Nat Real

/-! ### 1. Miwa parametrization (Eq. (18) of `MM.tex`) -/

section MiwaParametrization

/-- **Miwa parametrization (Eq. (18) of `MM.tex`)**: substitution
`t_k = (1 / k) Tr(Λ^{-k})` as an `R`-algebra homomorphism `R[t] →ₐ[R] R`. -/
def evalMiwa (R : Type*) [CommRing R] [Algebra ℚ R] {M : ℕ}
    (Λ : Matrix (Fin M) (Fin M) R) : MvPolynomial ℕ+ R →ₐ[R] R :=
  MvPolynomial.aeval fun k : ℕ+ ↦
    algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ * (Λ⁻¹ ^ (k : ℕ)).trace

lemma evalMiwa_def (R : Type*) [CommRing R] [Algebra ℚ R] {M : ℕ}
    (Λ : Matrix (Fin M) (Fin M) R) :
    evalMiwa R Λ = MvPolynomial.aeval fun k : ℕ+ ↦
      algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ * (Λ⁻¹ ^ (k : ℕ)).trace := by
  rfl

@[simp] theorem evalMiwa_X (R : Type*) [CommRing R] [Algebra ℚ R] {M : ℕ}
    (Λ : Matrix (Fin M) (Fin M) R) (k : ℕ+) :
    evalMiwa R Λ (MvPolynomial.X k) =
      algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ * (Λ⁻¹ ^ (k : ℕ)).trace :=
  MvPolynomial.aeval_X _ k

@[simp] theorem evalMiwa_timePsum (R : Type*) [CommRing R] [Algebra ℚ R] {M : ℕ}
    (Λ : Matrix (Fin M) (Fin M) R) (k : ℕ+) :
    evalMiwa R Λ (timePsum R k) = (Λ⁻¹ ^ (k : ℕ)).trace := by
  rw [timePsum_def, map_smul, evalMiwa_X, smul_eq_mul, ← mul_assoc]
  have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have h1 : ((k : ℕ) : R) * algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ = 1 := by
    rw [show ((k : ℕ) : R) = algebraMap ℚ R ((k : ℕ) : ℚ) by simp, ← map_mul,
      mul_inv_cancel₀ hk0, map_one]
  rw [h1, one_mul]

/-- On an invertible diagonal matrix over a characteristic-zero field,
`evalMiwa K (diagonal d)` evaluates `p_k = k t_k` to `∑ i, (d i)⁻¹ ^ k`. -/
theorem evalMiwa_diagonal_timePsum {K : Type*} [Field K] [CharZero K] {M : ℕ}
    (d : Fin M → K) (hd : ∀ i : Fin M, d i ≠ 0) (k : ℕ+) :
    evalMiwa K (Matrix.diagonal d) (timePsum K k) = ∑ i : Fin M, (d i)⁻¹ ^ (k : ℕ) := by
  rw [evalMiwa_timePsum, Matrix.inv_diagonal]
  let u : (Fin M → K)ˣ :=
    ⟨d, fun i ↦ (d i)⁻¹, funext fun i ↦ mul_inv_cancel₀ (hd i),
      funext fun i ↦ inv_mul_cancel₀ (hd i)⟩
  have hinv : Ring.inverse d = fun i ↦ (d i)⁻¹ := by
    simpa [u] using Ring.inverse_unit u
  rw [hinv, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private def toSymmSubalgebra (M : ℕ) :
    MvPolynomial ℕ+ ℂ →ₐ[ℂ] MvPolynomial.symmetricSubalgebra (Fin M) ℂ :=
  MvPolynomial.aeval fun k : ℕ+ ↦
    ((k : ℕ) : ℂ)⁻¹ • ⟨MvPolynomial.psum (Fin M) ℂ k, MvPolynomial.psum_isSymmetric _ _ _⟩

private lemma coe_toSymmSubalgebra_timeSchur {M d : ℕ} (lam : d.Partition) :
    (toSymmSubalgebra M (timeSchur ℂ lam) : MvPolynomial (Fin M) ℂ) =
      TauCeti.diagramSchurPoly M ℂ (YoungDiagram.ofPartition lam) := by
  have hcomp :
      (MvPolynomial.symmetricSubalgebra (Fin M) ℂ).val.comp (toSymmSubalgebra M) =
        MvPolynomial.aeval fun k : ℕ+ ↦
          algebraMap ℚ ℂ ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.psum (Fin M) ℂ k := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp [toSymmSubalgebra]
  have h1 := AlgHom.congr_fun hcomp (timeSchur ℂ lam)
  simp only [AlgHom.coe_comp, Function.comp_apply, Subalgebra.coe_val] at h1
  rw [h1, eval_timeSchur_eq_schurPoly (d := M) ℂ lam, TauCeti.schurPoly_eq_rename,
    TauCeti.rename_diagramSchurPoly]

/-- **Eq. (18) on Schur polynomials**: `evalMiwa ℂ Λ (timeSchur ℂ lam)` equals
`Matrix.schurPoly M (YoungDiagram.ofPartition lam) Λ⁻¹`. -/
theorem evalMiwa_timeSchur_eq_schurPoly {M d : ℕ} (Λ : Matrix (Fin M) (Fin M) ℂ)
    (lam : d.Partition) :
    evalMiwa ℂ Λ (timeSchur ℂ lam) =
      Matrix.schurPoly M (YoungDiagram.ofPartition lam) Λ⁻¹ := by
  have hcomp : (Matrix.symmetricEvalAlgHom M Λ⁻¹).comp (toSymmSubalgebra M) = evalMiwa ℂ Λ := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    simp only [AlgHom.comp_apply, toSymmSubalgebra, MvPolynomial.aeval_X, map_smul,
      Matrix.coe_symmetricEvalAlgHom, smul_eq_mul, evalMiwa_X]
    have hpsum :
        (⟨MvPolynomial.psum (Fin M) ℂ (k : ℕ), MvPolynomial.psum_isSymmetric _ _ _⟩ :
            MvPolynomial.symmetricSubalgebra (Fin M) ℂ) =
          MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin M) (Polynomial.X ^ (k : ℕ)) := by
      ext1
      rw [MvPolynomial.symmetricSubalgebra.coe_sumPolynomial]
      simp [MvPolynomial.psum]
    rw [hpsum, Matrix.symmetricEval_sumPolynomial_X_pow]
    simp
  have hev := AlgHom.congr_fun hcomp (timeSchur ℂ lam)
  simp only [AlgHom.comp_apply, Matrix.coe_symmetricEvalAlgHom] at hev
  rw [← hev, Matrix.schurPoly_def]
  congr 1
  exact Subtype.ext (coe_toSymmSubalgebra_timeSchur lam)

/-- On an invertible real diagonal `Λ = diag(λ₁, ..., λ_M)`, `evalMiwa ℂ Λ (timeSchur ℂ lam)`
evaluates `diagramSchurPoly M ℂ (ofPartition lam)` at `λ_i⁻¹`. -/
theorem evalMiwa_diagonal_timeSchur {M d : ℕ} (lamDiag : Fin M → ℝ)
    (hlam : ∀ i : Fin M, lamDiag i ≠ 0) (lam : d.Partition) :
    evalMiwa ℂ (Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) (timeSchur ℂ lam) =
      MvPolynomial.eval (fun i ↦ ((lamDiag i)⁻¹ : ℂ))
        (TauCeti.diagramSchurPoly M ℂ (YoungDiagram.ofPartition lam)) := by
  rw [evalMiwa_timeSchur_eq_schurPoly, Matrix.inv_diagonal]
  let u : (Fin M → ℂ)ˣ :=
    ⟨fun i ↦ (lamDiag i : ℂ), fun i ↦ ((lamDiag i)⁻¹ : ℂ),
      funext fun i ↦ by simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, hlam i],
      funext fun i ↦ by simp [← Complex.ofReal_inv, ← Complex.ofReal_mul, hlam i]⟩
  have hinv : Ring.inverse (fun i : Fin M ↦ (lamDiag i : ℂ)) =
      fun i ↦ ((lamDiag i)⁻¹ : ℂ) := by
    simpa [u] using Ring.inverse_unit u
  rw [hinv, Matrix.schurPoly_diagonal]

end MiwaParametrization

/-! ### 2. Complex Wishart Schur superintegrability -/

section WishartSuperintegrability

private lemma card_invariant_colourings_wishart {d N : ℕ} (p : Equiv.Perm (Fin d)) :
    (Finset.univ.filter fun i : Fin d → Fin N ↦ ∀ r : Fin d, i (p r) = i r).card =
      N ^ TauCeti.orbitCount p := by
  classical
  have hpow : ∀ (k : ℤ) (i : Fin d → Fin N),
      (∀ r : Fin d, i (p r) = i r) → ∀ a : Fin d, i ((p ^ k) a) = i a := by
    intro k i hi
    induction k using Int.induction_on with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [_root_.zpow_add, _root_.zpow_one, Equiv.Perm.mul_apply]
      exact (ih (p a)).trans (hi a)
    | pred k ih =>
      intro a
      have hinv : ∀ x : Fin d, i (p⁻¹ x) = i x := fun x ↦ by
        have := hi (p⁻¹ x)
        simpa using this.symm
      rw [sub_eq_add_neg, _root_.zpow_add, _root_.zpow_neg_one, Equiv.Perm.mul_apply]
      exact (ih (p⁻¹ a)).trans (hinv a)
  let e : {i : Fin d → Fin N // ∀ r : Fin d, i (p r) = i r} ≃
      (Quotient (Equiv.Perm.SameCycle.setoid p) → Fin N) :=
    { toFun := fun ⟨i, hi⟩ ↦ Quotient.lift i fun a b hab ↦ by
        obtain ⟨k, rfl⟩ := hab
        exact (hpow k i hi a).symm
      invFun := fun f ↦ ⟨fun r ↦ f ⟦r⟧, fun r ↦ by
        refine congrArg f (Quotient.sound ?_)
        exact ⟨-1, by simp⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ Subtype.ext (funext fun r ↦ rfl)
      right_inv := fun f ↦ funext fun q ↦ by
        induction q using Quotient.ind with
        | _ r => rfl }
  let _ : Fintype (Quotient (Equiv.Perm.SameCycle.setoid p)) := Fintype.ofFinite _
  have hcard := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_fun, Fintype.card_fin] at hcard
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card]
  exact hcard

private lemma sum_orbitCount_mul_spechtChar_left {N d : ℕ} (mu : d.Partition)
    (u : Equiv.Perm (Fin d)) :
    ∑ σ : Equiv.Perm (Fin d),
        (N : ℂ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar mu (u * σ) : ℂ) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
        (TauCeti.spechtChar mu u : ℂ) := by
  let z0 : MonoidAlgebra ℂ (Equiv.Perm (Fin d)) :=
    ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount σ • MonoidAlgebra.single σ (1 : ℂ)
  have hsingle_comm : ∀ g : Equiv.Perm (Fin d),
      MonoidAlgebra.single g (1 : ℂ) * z0 = z0 * MonoidAlgebra.single g (1 : ℂ) := fun g ↦ by
    simp only [z0, Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      MonoidAlgebra.single_mul_single, mul_one]
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun σ ↦ ?_
    have hconj : (MulAut.conj g).toEquiv σ = g * σ * g⁻¹ := rfl
    rw [hconj, TauCeti.orbitCount_conj]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  have hz0 : z0 ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) := by
    rw [Subalgebra.mem_center_iff]
    intro x
    have hx : x = ∑ g : Equiv.Perm (Fin d), x.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
      ext h
      rw [MonoidAlgebra.coeff_sum]
      simp [MonoidAlgebra.coeff_single]
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    exact Finset.sum_congr rfl fun g _ ↦ congrArg (x.coeff g • ·) (hsingle_comm g)
  let V := TauCeti.spechtModuleℂ mu
  let ρ : _root_.Representation ℂ (Equiv.Perm (Fin d)) V := V.ρ
  have : ρ.IsIrreducible := FDRep.isIrreducible_of_simple V
  let zc : Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin d))) := ⟨z0, hz0⟩
  have htrace_expand : ∀ w : Equiv.Perm (Fin d),
      LinearMap.trace ℂ V (ρ w * ρ.asAlgebraHom z0) =
        ∑ σ : Equiv.Perm (Fin d),
          (N : ℂ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar mu (w * σ) : ℂ) := fun w ↦ by
    have hz_act : ρ.asAlgebraHom z0 =
        ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount σ • ρ σ := by
      dsimp only [z0]
      rw [map_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [map_smul, Representation.asAlgebraHom_single, one_smul]
    rw [hz_act, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, ← map_mul, ← TauCeti.character_spechtModuleℂ_intCast]
    rfl
  have htrace_center : ∀ w : Equiv.Perm (Fin d),
      LinearMap.trace ℂ V (ρ w * ρ.asAlgebraHom z0) =
        TauCeti.Representation.centralCharacter ρ zc * (TauCeti.spechtChar mu w : ℂ) := fun w ↦ by
    change LinearMap.trace ℂ V (ρ w * ρ.asAlgebraHom (zc : MonoidAlgebra ℂ _)) = _
    rw [TauCeti.Representation.asAlgebraHom_center]
    change LinearMap.trace ℂ V (ρ w * (TauCeti.Representation.centralCharacter ρ zc •
      (1 : Module.End ℂ V))) = _
    rw [mul_smul_comm, mul_one, map_smul, smul_eq_mul]
    congr 1
    rw [← TauCeti.character_spechtModuleℂ_intCast]
    rfl
  have h1 := (htrace_center 1).symm.trans (htrace_expand 1)
  simp only [one_mul] at h1
  rw [sum_orbitCount_mul_spechtChar N d mu, TauCeti.spechtChar_one] at h1
  simp only [Int.cast_natCast] at h1
  have hdim_ne : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) mu) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) mu).ne'
  have hcc : TauCeti.Representation.centralCharacter ρ zc =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) :=
    mul_right_cancel₀ hdim_ne (by rw [h1, mul_comm])
  rw [← htrace_expand u, htrace_center u, hcc]

private lemma cycleTrace_mul_conjTranspose_mul_eq {M N d : ℕ} (ρ : Equiv.Perm (Fin d))
    (A : Matrix (Fin M) (Fin M) ℂ) (Z : Matrix (Fin N) (Fin M) ℂ) :
    cycleTrace ρ (A * (Zᴴ * Z)) =
      ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M, ∑ k : Fin d → Fin N,
        (∏ r : Fin d, A (a r) (b r)) *
          ((∏ r : Fin d, Z (k r) (a (ρ r))) * (∏ r : Fin d, star (Z (k r) (b r)))) := by
  rw [cycleTrace_def]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hent : ∀ r : Fin d, (A * (Zᴴ * Z)) (a r) (a (ρ r)) =
      ∑ p : Fin M × Fin N, A (a r) p.1 * (Z p.2 (a (ρ r)) * star (Z p.2 p.1)) := by
    intro r
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hprod : (∏ r : Fin d, (A * (Zᴴ * Z)) (a r) (a (ρ r))) =
      ∑ f : Fin d → Fin M × Fin N,
        ∏ r : Fin d, A (a r) (f r).1 * (Z (f r).2 (a (ρ r)) * star (Z (f r).2 (f r).1)) := by
    simp_rw [hent, Fintype.prod_sum]
  rw [hprod]
  let e : (Fin d → Fin M × Fin N) ≃ (Fin d → Fin M) × (Fin d → Fin N) :=
    Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ Fin M) (fun _ ↦ Fin N)
  rw [Fintype.sum_equiv e _ (fun p ↦ (∏ r : Fin d, A (a r) (p.1 r)) *
      ((∏ r : Fin d, Z (p.2 r) (a (ρ r))) * (∏ r : Fin d, star (Z (p.2 r) (p.1 r)))))
      fun f ↦ by
    dsimp [e, Equiv.arrowProdEquivProdArrow]
    simp only [Finset.prod_mul_distrib]]
  rw [Fintype.sum_prod_type]

/-- Integrability of `cycleTrace ρ (A * (Zᴴ * Z))` under `stdComplexGaussianMatrix N M`. -/
theorem integrable_cycleTrace_mul_conjTranspose_mul_stdComplexGaussianMatrix {M N d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (A : Matrix (Fin M) (Fin M) ℂ) :
    Integrable (fun Z : Matrix (Fin N) (Fin M) ℂ ↦ cycleTrace ρ (A * (Zᴴ * Z)))
      (stdComplexGaussianMatrix N M) := by
  have heq : (fun Z : Matrix (Fin N) (Fin M) ℂ ↦ cycleTrace ρ (A * (Zᴴ * Z))) =
      fun Z ↦ ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M, ∑ k : Fin d → Fin N,
        (∏ r : Fin d, A (a r) (b r)) *
          ((∏ r : Fin d, Z (k r) (a (ρ r))) * (∏ r : Fin d, star (Z (k r) (b r)))) :=
    funext fun Z ↦ cycleTrace_mul_conjTranspose_mul_eq ρ A Z
  rw [heq]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_prod_mul_prod_star_stdComplexGaussianMatrix
          k (fun r ↦ a (ρ r)) k b).const_mul _

/-- **Wishart cycle-trace expectation**:
`𝔼[cycleTrace ρ (A * (Zᴴ * Z))] = ∑ σ : S_d, N^{orbitCount σ} · cycleTrace (ρ * σ⁻¹) A`. -/
theorem integral_cycleTrace_mul_conjTranspose_mul_stdComplexGaussianMatrix {M N d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (A : Matrix (Fin M) (Fin M) ℂ) :
    ∫ Z : Matrix (Fin N) (Fin M) ℂ, cycleTrace ρ (A * (Zᴴ * Z))
        ∂(stdComplexGaussianMatrix N M) =
      ∑ σ : Equiv.Perm (Fin d),
        (N : ℂ) ^ TauCeti.orbitCount σ * cycleTrace (ρ * σ⁻¹) A := by
  have heq : (fun Z : Matrix (Fin N) (Fin M) ℂ ↦ cycleTrace ρ (A * (Zᴴ * Z))) =
      fun Z ↦ ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M, ∑ k : Fin d → Fin N,
        (∏ r : Fin d, A (a r) (b r)) *
          ((∏ r : Fin d, Z (k r) (a (ρ r))) * (∏ r : Fin d, star (Z (k r) (b r)))) :=
    funext fun Z ↦ cycleTrace_mul_conjTranspose_mul_eq ρ A Z
  rw [heq, integral_finsetSum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_prod_mul_prod_star_stdComplexGaussianMatrix
          k (fun r ↦ a (ρ r)) k b).const_mul _]
  have hinner : ∀ a b : Fin d → Fin M,
      (∫ Z : Matrix (Fin N) (Fin M) ℂ,
          ∑ k : Fin d → Fin N,
            (∏ r : Fin d, A (a r) (b r)) *
              ((∏ r : Fin d, Z (k r) (a (ρ r))) * (∏ r : Fin d, star (Z (k r) (b r))))
          ∂(stdComplexGaussianMatrix N M)) =
        ∑ σ : Equiv.Perm (Fin d),
          ((∏ r : Fin d, A (a r) (b r)) *
            (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0)) *
            ∑ k : Fin d → Fin N,
              ∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0 := fun a b ↦ by
    rw [integral_finsetSum Finset.univ fun k _ ↦
      (integrable_prod_mul_prod_star_stdComplexGaussianMatrix
        k (fun r ↦ a (ρ r)) k b).const_mul _]
    have hwick : ∀ k : Fin d → Fin N,
        (∫ Z : Matrix (Fin N) (Fin M) ℂ,
            (∏ r : Fin d, A (a r) (b r)) *
              ((∏ r : Fin d, Z (k r) (a (ρ r))) * (∏ r : Fin d, star (Z (k r) (b r))))
            ∂(stdComplexGaussianMatrix N M)) =
          ∑ σ : Equiv.Perm (Fin d),
            ((∏ r : Fin d, A (a r) (b r)) *
              (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0)) *
              (∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0) := fun k ↦ by
      rw [integral_const_mul,
        integral_prod_mul_prod_star_stdComplexGaussianMatrix k k (fun r ↦ a (ρ r)) b,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsplit : (∏ r : Fin d, if k r = k (σ r) ∧ a (ρ r) = b (σ r) then (1 : ℂ) else 0) =
          (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0) *
            (∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hk : k r = k (σ r) <;> by_cases hab : a (ρ r) = b (σ r) <;> simp [hk, hab]
      rw [hsplit, mul_assoc]
    simp_rw [hwick]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ (Finset.mul_sum _ _ _).symm
  have houter : ∀ a : Fin d → Fin M,
      (∫ Z : Matrix (Fin N) (Fin M) ℂ,
          ∑ b : Fin d → Fin M, ∑ k : Fin d → Fin N,
            (∏ r : Fin d, A (a r) (b r)) *
              ((∏ r : Fin d, Z (k r) (a (ρ r))) * (∏ r : Fin d, star (Z (k r) (b r))))
          ∂(stdComplexGaussianMatrix N M)) =
        ∑ b : Fin d → Fin M, ∑ σ : Equiv.Perm (Fin d),
          ((∏ r : Fin d, A (a r) (b r)) *
            (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0)) *
            ∑ k : Fin d → Fin N,
              ∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0 := fun a ↦ by
    rw [integral_finsetSum Finset.univ fun b _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        (integrable_prod_mul_prod_star_stdComplexGaussianMatrix
          k (fun r ↦ a (ρ r)) k b).const_mul _]
    exact Finset.sum_congr rfl fun b _ ↦ hinner a b
  simp_rw [houter]
  rw [Finset.sum_comm]
  have hswap : (∑ b : Fin d → Fin M, ∑ a : Fin d → Fin M, ∑ σ : Equiv.Perm (Fin d),
        ((∏ r : Fin d, A (a r) (b r)) *
          (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0)) *
          ∑ k : Fin d → Fin N, ∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0) =
      ∑ σ : Equiv.Perm (Fin d), ∑ a : Fin d → Fin M, ∑ b : Fin d → Fin M,
        ((∏ r : Fin d, A (a r) (b r)) *
          (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0)) *
          ∑ k : Fin d → Fin N, ∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0 := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hk_count : (∑ k : Fin d → Fin N, ∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0) =
      (N : ℂ) ^ TauCeti.orbitCount σ := by
    have hprod : ∀ k : Fin d → Fin N,
        (∏ r : Fin d, if k r = k (σ r) then (1 : ℂ) else 0) =
          if ∀ r : Fin d, k (σ r) = k r then (1 : ℂ) else 0 := fun k ↦ by
      by_cases hk : ∀ r : Fin d, k (σ r) = k r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        simp [(hk r).symm]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
        push Not at hk
        obtain ⟨r, hr⟩ := hk
        exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [Ne.symm hr])
    simp_rw [hprod, Finset.sum_boole, card_invariant_colourings_wishart, Nat.cast_pow]
  rw [hk_count, mul_comm ((N : ℂ) ^ TauCeti.orbitCount σ)]
  simp_rw [← Finset.sum_mul, cycleTrace_def]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hb_term : ∀ b : Fin d → Fin M,
      (∏ r : Fin d, A (a r) (b r)) *
          (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0) =
        if b = fun s ↦ a (ρ (σ⁻¹ s)) then ∏ r : Fin d, A (a r) (a ((ρ * σ⁻¹) r)) else 0 := by
    intro b
    have hiff : (∀ r : Fin d, a (ρ r) = b (σ r)) ↔ b = fun s ↦ a (ρ (σ⁻¹ s)) := by
      constructor
      · intro h; exact funext fun s ↦ by simpa using (h (σ⁻¹ s)).symm
      · rintro rfl r; simp
    by_cases hb : b = fun s ↦ a (ρ (σ⁻¹ s))
    · subst hb
      simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb]
      have hnot : ¬ ∀ r : Fin d, a (ρ r) = b (σ r) := fun h ↦ hb (hiff.mp h)
      push Not at hnot
      obtain ⟨r, hr⟩ := hnot
      have hzero : (∏ r : Fin d, if a (ρ r) = b (σ r) then (1 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])
      rw [hzero, mul_zero]
  simp_rw [hb_term, Finset.sum_ite_eq']
  simp

/-- Integrability of `Matrix.schurPoly M (ofPartition mu) (A * (Zᴴ * Z))` under
`stdComplexGaussianMatrix N M`. -/
theorem integrable_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix {M N d : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (mu : d.Partition) :
    Integrable
      (fun Z : Matrix (Fin N) (Fin M) ℂ ↦
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) (A * (Zᴴ * Z)))
      (stdComplexGaussianMatrix N M) := by
  have hfac : ((d ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  have heq :
      (fun Z : Matrix (Fin N) (Fin M) ℂ ↦
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) (A * (Zᴴ * Z))) =
      fun Z ↦ (((d ! : ℕ) : ℂ)⁻¹) *
        ∑ ρ : Equiv.Perm (Fin d),
          (TauCeti.spechtChar mu ρ : ℂ) * cycleTrace ρ (A * (Zᴴ * Z)) := by
    ext Z
    rw [← factorial_mul_schurPoly_eq_sum_cycleTrace mu (A * (Zᴴ * Z)), inv_mul_cancel_left₀ hfac]
  rw [heq]
  exact (integrable_finsetSum Finset.univ fun ρ _ ↦
    (integrable_cycleTrace_mul_conjTranspose_mul_stdComplexGaussianMatrix ρ A).const_mul _
      ).const_mul _

/-- **Complex Wishart Schur superintegrability**:
for any `M N d : ℕ`, `A : Matrix (Fin M) (Fin M) ℂ`, and `mu : d.Partition`,
`𝔼_{Z ~ CN(0,I_{N×M})}[s_μ(A · Zᴴ Z)] = [N]^μ · s_μ(A)`. -/
theorem integral_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix {M N d : ℕ}
    (A : Matrix (Fin M) (Fin M) ℂ) (mu : d.Partition) :
    ∫ Z : Matrix (Fin N) (Fin M) ℂ,
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) (A * (Zᴴ * Z))
        ∂(stdComplexGaussianMatrix N M) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) A := by
  have hfac : ((d ! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos d).ne'
  refine mul_left_cancel₀ hfac ?_
  calc ((d ! : ℕ) : ℂ) * ∫ Z : Matrix (Fin N) (Fin M) ℂ,
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) (A * (Zᴴ * Z))
        ∂(stdComplexGaussianMatrix N M)
      = ∫ Z : Matrix (Fin N) (Fin M) ℂ,
          ((d ! : ℕ) : ℂ) * Matrix.schurPoly M (YoungDiagram.ofPartition mu) (A * (Zᴴ * Z))
          ∂(stdComplexGaussianMatrix N M) := by
        rw [integral_const_mul]
    _ = ∫ Z : Matrix (Fin N) (Fin M) ℂ,
          (∑ ρ : Equiv.Perm (Fin d),
            (TauCeti.spechtChar mu ρ : ℂ) * cycleTrace ρ (A * (Zᴴ * Z)))
          ∂(stdComplexGaussianMatrix N M) := by
        refine integral_congr_ae (ae_of_all _ fun Z ↦
          factorial_mul_schurPoly_eq_sum_cycleTrace mu (A * (Zᴴ * Z)))
    _ = ∑ ρ : Equiv.Perm (Fin d), (TauCeti.spechtChar mu ρ : ℂ) *
          ∫ Z : Matrix (Fin N) (Fin M) ℂ,
            cycleTrace ρ (A * (Zᴴ * Z)) ∂(stdComplexGaussianMatrix N M) := by
        rw [integral_finsetSum _ fun ρ _ ↦
          (integrable_cycleTrace_mul_conjTranspose_mul_stdComplexGaussianMatrix ρ A).const_mul _]
        refine Finset.sum_congr rfl fun ρ _ ↦ integral_const_mul _ _
    _ = ∑ ρ : Equiv.Perm (Fin d), (TauCeti.spechtChar mu ρ : ℂ) *
          ∑ σ : Equiv.Perm (Fin d), (N : ℂ) ^ TauCeti.orbitCount σ * cycleTrace (ρ * σ⁻¹) A := by
        refine Finset.sum_congr rfl fun ρ _ ↦ ?_
        rw [integral_cycleTrace_mul_conjTranspose_mul_stdComplexGaussianMatrix]
    _ = ∑ σ : Equiv.Perm (Fin d), ∑ ρ : Equiv.Perm (Fin d),
          (TauCeti.spechtChar mu ρ : ℂ) *
            ((N : ℂ) ^ TauCeti.orbitCount σ * cycleTrace (ρ * σ⁻¹) A) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin d), ∑ u : Equiv.Perm (Fin d),
          (TauCeti.spechtChar mu (u * σ) : ℂ) *
            ((N : ℂ) ^ TauCeti.orbitCount σ * cycleTrace u A) := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.mulRight σ⁻¹) _ _ fun ρ ↦ ?_
        simp
    _ = ∑ u : Equiv.Perm (Fin d), cycleTrace u A *
          ∑ σ : Equiv.Perm (Fin d),
            (N : ℂ) ^ TauCeti.orbitCount σ * (TauCeti.spechtChar mu (u * σ) : ℂ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ by ring
    _ = ∑ u : Equiv.Perm (Fin d), cycleTrace u A *
          (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
            (TauCeti.spechtChar mu u : ℂ)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [sum_orbitCount_mul_spechtChar_left]
    _ = YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
          ∑ u : Equiv.Perm (Fin d), (TauCeti.spechtChar mu u : ℂ) * cycleTrace u A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
    _ = ((d ! : ℕ) : ℂ) *
          (YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
            Matrix.schurPoly M (YoungDiagram.ofPartition mu) A) := by
        rw [← factorial_mul_schurPoly_eq_sum_cycleTrace mu A]
        ring

private lemma schurPoly_mul_conj_eq_mul {M : ℕ} (lam : YoungDiagram)
    (C W : Matrix (Fin M) (Fin M) ℂ) :
    Matrix.schurPoly M lam (C * W * Cᴴ) = Matrix.schurPoly M lam ((Cᴴ * C) * W) := by
  rw [Matrix.schurPoly_def, Matrix.schurPoly_def, Matrix.symmetricEval_def,
    Matrix.symmetricEval_def, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]

/-- Cyclic conjugation form of Wishart Schur superintegrability:
`𝔼[s_μ(C * (Zᴴ * Z) * Cᴴ)] = [N]^μ · s_μ(Cᴴ * C)`. -/
theorem integral_schurPoly_conj_conjTranspose_mul_stdComplexGaussianMatrix {M N d : ℕ}
    (C : Matrix (Fin M) (Fin M) ℂ) (mu : d.Partition) :
    ∫ Z : Matrix (Fin N) (Fin M) ℂ,
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) (C * (Zᴴ * Z) * Cᴴ)
        ∂(stdComplexGaussianMatrix N M) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
        Matrix.schurPoly M (YoungDiagram.ofPartition mu) (Cᴴ * C) := by
  simp_rw [schurPoly_mul_conj_eq_mul]
  exact integral_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix (Cᴴ * C) mu

end WishartSuperintegrability

/-! ### 3. Repaired Laguerre positive-definite Hermitian model (Eqs. (19)–(20)) -/

section RepairedLaguerreModel

/-- Exact normalization constant `(∏ i, λ_i)^N / Γ_M^ℂ(N)` for the Laguerre Hermitian cone
measure `(det Φ)^{N-M} exp(-Tr(Λ Φ)) [dΦ]` (`M ≤ N`, `0 < λ_i`). -/
def laguerreNormConst (N M : ℕ) (lamDiag : Fin M → ℝ) : ℝ :=
  (∏ i : Fin M, lamDiag i) ^ N / complexMultivariateGamma M (N : ℝ)

theorem laguerreNormConst_def (N M : ℕ) (lamDiag : Fin M → ℝ) :
    laguerreNormConst N M lamDiag =
      (∏ i : Fin M, lamDiag i) ^ N / complexMultivariateGamma M (N : ℝ) := by
  rfl

/-- Laguerre cone weight `(det Φ)^{N-M} exp(-Tr(Λ Φ))` for `Λ = diag(λ₁, ..., λ_M)`. -/
def laguerreConeWeight (N M : ℕ) (lamDiag : Fin M → ℝ) (Φ : HermitianMat M) : ℝ :=
  (Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) *
    Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re)

theorem laguerreConeWeight_def (N M : ℕ) (lamDiag : Fin M → ℝ) (Φ : HermitianMat M) :
    laguerreConeWeight N M lamDiag Φ =
      (Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) *
        Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re) := by
  rfl

private lemma borelSpace_hermitianMat_lag (M : ℕ) : BorelSpace (HermitianMat M) :=
  Subtype.borelSpace _

private lemma pos_re_det_of_mem_posDefHermitianSet {M : ℕ} {Φ : HermitianMat M}
    (hΦ : Φ ∈ posDefHermitianSet M) : 0 < Φ.1.det.re := by
  have himg := hermTriGram_image_posDiagTriRegion M
  have hmem : Φ ∈ hermTriGram M '' posDiagTriRegion M := himg.symm ▸ hΦ
  obtain ⟨x, hx, rfl⟩ := hmem
  rw [re_det_hermTriGram]
  exact Finset.prod_pos fun i _ ↦ sq_pos_of_pos (mem_posDiagTriRegion.mp hx i)

private lemma laguerreConeWeight_nonneg_ae {N M : ℕ} (lamDiag : Fin M → ℝ) :
    0 ≤ᵐ[(hermitianLebesgue M).restrict (posDefHermitianSet M)]
      laguerreConeWeight N M lamDiag := by
  filter_upwards [ae_restrict_mem (measurableSet_posDefHermitianSet M)] with Φ hΦ
  have hdet := (pos_re_det_of_mem_posDefHermitianSet hΦ).le
  exact mul_nonneg (zpow_nonneg hdet _) (Real.exp_pos _).le

private lemma measurable_laguerreConeWeight (N M : ℕ) (lamDiag : Fin M → ℝ) :
    Measurable (laguerreConeWeight N M lamDiag) := by
  let : BorelSpace (HermitianMat M) := borelSpace_hermitianMat_lag M
  have hzpow : ∀ z : ℤ, Measurable fun r : ℝ ↦ r ^ z := fun z ↦ by
    cases z with
    | ofNat n => simpa using (measurable_id : Measurable fun r : ℝ ↦ r).pow_const n
    | negSucc n =>
      rw [show (fun r : ℝ ↦ r ^ Int.negSucc n) = fun r ↦ (r ^ (n + 1))⁻¹ from
        funext fun r ↦ zpow_negSucc r n]
      exact ((measurable_id : Measurable fun r : ℝ ↦ r).pow_const (n + 1)).inv
  have hdet : Measurable fun Φ : HermitianMat M ↦ (Φ.1.det.re) ^ ((N : ℤ) - (M : ℤ)) :=
    (hzpow ((N : ℤ) - (M : ℤ))).comp
      (Complex.continuous_re.comp continuous_subtype_val.matrix_det).measurable
  have htr : Measurable fun Φ : HermitianMat M ↦
      Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * Φ.1).trace.re) :=
    Real.continuous_exp.measurable.comp <| Continuous.measurable <| Continuous.neg <|
      Complex.continuous_re.comp <| continuous_id.matrix_trace.comp <|
        continuous_const.matrix_mul continuous_subtype_val
  exact hdet.mul htr

private lemma laguerreConeMeasure_eq_withDensity (N M : ℕ) (lamDiag : Fin M → ℝ) :
    laguerreConeMeasure N M lamDiag =
      ((hermitianLebesgue M).restrict (posDefHermitianSet M)).withDensity
        fun Φ ↦ ENNReal.ofReal (laguerreConeWeight N M lamDiag Φ) :=
  laguerreConeMeasure_def N M lamDiag

private lemma complexMultivariateGamma_pos_of_le {M N : ℕ} (hMN : M ≤ N) :
    0 < complexMultivariateGamma M (N : ℝ) :=
  complexMultivariateGamma_pos <| lt_of_lt_of_le (by linarith : (M : ℝ) - 1 < M)
    (by exact_mod_cast hMN)

private lemma measurable_scaleWishart (N M : ℕ) (lamDiag : Fin M → ℝ) :
    Measurable (fun Z : Matrix (Fin N) (Fin M) ℂ ↦
      scaleDiagMatrix lamDiag * (Zᴴ * Z) * (scaleDiagMatrix lamDiag)ᴴ) :=
  ((continuous_const.matrix_mul
    (continuous_id.matrix_conjTranspose.matrix_mul continuous_id)).matrix_mul
      continuous_const).measurable

private lemma laguerreConeMeasure_univ_eq {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    laguerreConeMeasure N M lamDiag Set.univ =
      ENNReal.ofReal (complexMultivariateGamma M (N : ℝ) *
        (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ))) := by
  have hmap := map_val_laguerreConeMeasure_eq_smul_map_wishart hMN hlam
  have := isProbabilityMeasure_stdComplexGaussianMatrix N M
  have hwish_meas := measurable_scaleWishart N M lamDiag
  have hprob_w : IsProbabilityMeasure ((stdComplexGaussianMatrix N M).map
      fun Z : Matrix (Fin N) (Fin M) ℂ ↦
        scaleDiagMatrix lamDiag * (Zᴴ * Z) * (scaleDiagMatrix lamDiag)ᴴ) :=
    inferInstance
  have hval : (laguerreConeMeasure N M lamDiag).map Subtype.val Set.univ =
      laguerreConeMeasure N M lamDiag Set.univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  rw [← hval, hmap, smul_apply, smul_eq_mul, measure_univ, mul_one]

private lemma isFiniteMeasure_laguerreConeMeasure {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    IsFiniteMeasure (laguerreConeMeasure N M lamDiag) :=
  ⟨by rw [laguerreConeMeasure_univ_eq hMN hlam]; exact ENNReal.ofReal_lt_top⟩

private lemma laguerreNormConst_mul_inv_eq {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    laguerreNormConst N M lamDiag *
        (complexMultivariateGamma M (N : ℝ) * (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ))) =
      1 := by
  have hgam : complexMultivariateGamma M (N : ℝ) ≠ 0 :=
    (complexMultivariateGamma_pos_of_le hMN).ne'
  have hlam_ne : (∏ i : Fin M, lamDiag i) ≠ 0 := (Finset.prod_pos fun i _ ↦ hlam i).ne'
  rw [laguerreNormConst_def, _root_.zpow_neg, zpow_natCast]
  field_simp [hgam, hlam_ne]

/-- Exact integrability of the Laguerre cone weight `(det Φ)^{N-M} exp(-Tr(Λ Φ))` on `ℋ_M^+`
for `M ≤ N` and `0 < λ_i`. -/
theorem integrableOn_laguerreConeWeight {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    IntegrableOn (laguerreConeWeight N M lamDiag) (posDefHermitianSet M)
      (hermitianLebesgue M) := by
  have := isFiniteMeasure_laguerreConeMeasure hMN hlam
  have h1 : Integrable (fun _ : HermitianMat M ↦ (1 : ℝ)) (laguerreConeMeasure N M lamDiag) :=
    integrable_const 1
  rw [laguerreConeMeasure_eq_withDensity] at h1
  have hwd := (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (measurable_laguerreConeWeight N M lamDiag))
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp h1
  refine hwd.congr ?_
  filter_upwards [laguerreConeWeight_nonneg_ae (N := N) lamDiag] with Φ hΦ
  simp only [Function.comp_apply, smul_eq_mul, mul_one]
  exact ENNReal.toReal_ofReal hΦ

/-- Exact partition normalization integral of the Laguerre cone weight on `ℋ_M^+`:
`∫_{Φ ∈ ℋ_M^+} (det Φ)^{N-M} exp(-Tr(Λ Φ)) [dΦ] = Γ_M^ℂ(N) · (∏ i, λ_i)^{-N}`. -/
theorem integral_laguerreConeWeight {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    ∫ Φ in posDefHermitianSet M, laguerreConeWeight N M lamDiag Φ ∂(hermitianLebesgue M) =
      complexMultivariateGamma M (N : ℝ) * (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) := by
  have hnn : 0 ≤ complexMultivariateGamma M (N : ℝ) * (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) :=
    mul_nonneg (complexMultivariateGamma_pos_of_le hMN).le
      (zpow_pos (Finset.prod_pos fun i _ ↦ hlam i) _).le
  have h1 : ∫ Φ : HermitianMat M, (1 : ℝ) ∂(laguerreConeMeasure N M lamDiag) =
      complexMultivariateGamma M (N : ℝ) * (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real_def,
      laguerreConeMeasure_univ_eq hMN hlam, ENNReal.toReal_ofReal hnn]
  rw [← h1, laguerreConeMeasure_eq_withDensity,
    TauCeti.Probability.integral_withDensity_ofReal
      (measurable_laguerreConeWeight N M lamDiag).aemeasurable
      (laguerreConeWeight_nonneg_ae lamDiag)]
  simp only [smul_eq_mul, mul_one]

/-- Normalized Laguerre partition integral equals `1` for `M ≤ N` and `0 < λ_i`. -/
theorem laguerreNormConst_mul_integral_laguerreConeWeight {N M : ℕ} (hMN : M ≤ N)
    {lamDiag : Fin M → ℝ} (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    laguerreNormConst N M lamDiag *
        ∫ Φ in posDefHermitianSet M, laguerreConeWeight N M lamDiag Φ ∂(hermitianLebesgue M) =
      1 := by
  rw [integral_laguerreConeWeight hMN hlam, laguerreNormConst_mul_inv_eq hMN hlam]

/-- Integrability of `laguerreConeWeight N M lamDiag Φ • Matrix.schurPoly M (ofPartition mu) Φ.1`
on `posDefHermitianSet M` under `hermitianLebesgue M`. -/
theorem integrableOn_laguerreCone_schurPoly {N M d : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) (mu : d.Partition) :
    IntegrableOn
      (fun Φ : HermitianMat M ↦
        (laguerreConeWeight N M lamDiag Φ : ℂ) *
          Matrix.schurPoly M (YoungDiagram.ofPartition mu) Φ.1)
      (posDefHermitianSet M) (hermitianLebesgue M) := by
  have hc_pos : 0 < complexMultivariateGamma M (N : ℝ) *
      (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) :=
    mul_pos (complexMultivariateGamma_pos_of_le hMN)
      (zpow_pos (Finset.prod_pos fun i _ ↦ hlam i) _)
  have hc_ne : ENNReal.ofReal (complexMultivariateGamma M (N : ℝ) *
      (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ))) ≠ 0 := by
    simpa [ENNReal.ofReal_eq_zero] using hc_pos
  have hwish_int :
      Integrable (fun Z : Matrix (Fin N) (Fin M) ℂ ↦
          Matrix.schurPoly M (YoungDiagram.ofPartition mu)
            (scaleDiagMatrix lamDiag * (Zᴴ * Z) * (scaleDiagMatrix lamDiag)ᴴ))
        (stdComplexGaussianMatrix N M) := by
    simp_rw [schurPoly_mul_conj_eq_mul]
    exact integrable_schurPoly_mul_conjTranspose_mul_stdComplexGaussianMatrix _ mu
  have hmeas_w := measurable_scaleWishart N M lamDiag
  have hschur_aes : AEStronglyMeasurable
      (fun W : Matrix (Fin M) (Fin M) ℂ ↦ Matrix.schurPoly M (YoungDiagram.ofPartition mu) W)
      ((stdComplexGaussianMatrix N M).map
        fun Z : Matrix (Fin N) (Fin M) ℂ ↦
          scaleDiagMatrix lamDiag * (Zᴴ * Z) * (scaleDiagMatrix lamDiag)ᴴ) :=
    (Matrix.continuous_schurPoly M _).aestronglyMeasurable
  have hmat_int : Integrable
      (fun W : Matrix (Fin M) (Fin M) ℂ ↦ Matrix.schurPoly M (YoungDiagram.ofPartition mu) W)
      ((laguerreConeMeasure N M lamDiag).map Subtype.val) := by
    rw [map_val_laguerreConeMeasure_eq_smul_map_wishart hMN hlam,
      integrable_smul_measure hc_ne ENNReal.ofReal_ne_top]
    exact (integrable_map_measure hschur_aes hmeas_w.aemeasurable).mpr hwish_int
  have hcone_int : Integrable
      (fun Φ : HermitianMat M ↦ Matrix.schurPoly M (YoungDiagram.ofPartition mu) Φ.1)
      (laguerreConeMeasure N M lamDiag) :=
    (integrable_map_measure (Matrix.continuous_schurPoly M _).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp hmat_int
  rw [laguerreConeMeasure_eq_withDensity] at hcone_int
  have hwd := (integrable_withDensity_iff_integrable_smul'
    (ENNReal.measurable_ofReal.comp (measurable_laguerreConeWeight N M lamDiag))
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hcone_int
  refine hwd.congr ?_
  filter_upwards [laguerreConeWeight_nonneg_ae (N := N) lamDiag] with Φ hΦ
  simp only [Function.comp_apply, Complex.real_smul]
  rw [ENNReal.toReal_ofReal hΦ]

/-- **Repaired Eq. (20) of `MM.tex` (Ambjørn--Chekhov Laguerre Superintegrability)**:
for `M ≤ N`, `Λ = diag(λ₁, ..., λ_M)` with `0 < λ_i`, and any partition `mu : d.Partition`,
`(∏ i, λ_i)^N / Γ_M^ℂ(N) · ∫_{ℋ_M^+} (det Φ)^{N-M} exp(-Tr(Λ Φ)) s_μ(Φ) [dΦ]`
equals `[N]^μ · s_μ([Λ^{-1}])`. -/
theorem integral_laguerreCone_schurPoly {N M d : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) (mu : d.Partition) :
    (laguerreNormConst N M lamDiag : ℂ) *
        ∫ Φ in posDefHermitianSet M,
          (laguerreConeWeight N M lamDiag Φ : ℂ) *
            Matrix.schurPoly M (YoungDiagram.ofPartition mu) Φ.1
          ∂(hermitianLebesgue M) =
      YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition mu) *
        evalMiwa ℂ (Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) (timeSchur ℂ mu) := by
  have hc_pos : 0 < complexMultivariateGamma M (N : ℝ) *
      (∏ i : Fin M, lamDiag i) ^ (-(N : ℤ)) :=
    mul_pos (complexMultivariateGamma_pos_of_le hMN)
      (zpow_pos (Finset.prod_pos fun i _ ↦ hlam i) _)
  have hmeas_w := measurable_scaleWishart N M lamDiag
  have hschur_aes : AEStronglyMeasurable
      (fun W : Matrix (Fin M) (Fin M) ℂ ↦ Matrix.schurPoly M (YoungDiagram.ofPartition mu) W)
      ((laguerreConeMeasure N M lamDiag).map Subtype.val) :=
    (Matrix.continuous_schurPoly M _).aestronglyMeasurable
  have hschur_aes_w : AEStronglyMeasurable
      (fun W : Matrix (Fin M) (Fin M) ℂ ↦ Matrix.schurPoly M (YoungDiagram.ofPartition mu) W)
      ((stdComplexGaussianMatrix N M).map
        fun Z : Matrix (Fin N) (Fin M) ℂ ↦
          scaleDiagMatrix lamDiag * (Zᴴ * Z) * (scaleDiagMatrix lamDiag)ᴴ) :=
    (Matrix.continuous_schurPoly M _).aestronglyMeasurable
  have hcone_eq :
      ∫ Φ in posDefHermitianSet M,
          (laguerreConeWeight N M lamDiag Φ : ℂ) *
            Matrix.schurPoly M (YoungDiagram.ofPartition mu) Φ.1
          ∂(hermitianLebesgue M) =
        ∫ Φ : HermitianMat M,
          Matrix.schurPoly M (YoungDiagram.ofPartition mu) Φ.1
          ∂(laguerreConeMeasure N M lamDiag) := by
    rw [laguerreConeMeasure_eq_withDensity,
      TauCeti.Probability.integral_withDensity_ofReal
        (measurable_laguerreConeWeight N M lamDiag).aemeasurable
        (laguerreConeWeight_nonneg_ae lamDiag)]
    simp only [Complex.real_smul]
  rw [hcone_eq,
    ← integral_map measurable_subtype_coe.aemeasurable hschur_aes,
    map_val_laguerreConeMeasure_eq_smul_map_wishart hMN hlam,
    integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le,
    integral_map hmeas_w.aemeasurable hschur_aes_w,
    integral_schurPoly_conj_conjTranspose_mul_stdComplexGaussianMatrix,
    scaleDiagMatrix_conjTranspose_mul_self hlam, ← evalMiwa_timeSchur_eq_schurPoly,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    laguerreNormConst_mul_inv_eq hMN hlam, Complex.ofReal_one, one_mul]

/-- **Repaired Eq. (20) in ratio form**:
`(∫_{ℋ_M^+} weight · s_μ(Φ) [dΦ]) / (∫_{ℋ_M^+} weight [dΦ]) =`
`(s_μ(1) / s_μ(δ_{k,1})) · s_μ([Λ^{-1}])`. -/
theorem integral_laguerreCone_schurPoly_div {N M d : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) (mu : d.Partition) :
    (∫ Φ in posDefHermitianSet M,
        (laguerreConeWeight N M lamDiag Φ : ℂ) *
          Matrix.schurPoly M (YoungDiagram.ofPartition mu) Φ.1
        ∂(hermitianLebesgue M)) /
      ((∫ Φ in posDefHermitianSet M,
          laguerreConeWeight N M lamDiag Φ ∂(hermitianLebesgue M) : ℝ) : ℂ) =
      (evalOnes ℂ (N : ℂ) (timeSchur ℂ mu) / evalDelta ℂ 1 (timeSchur ℂ mu)) *
        evalMiwa ℂ (Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) (timeSchur ℂ mu) := by
  have hpart :
      ((∫ Φ in posDefHermitianSet M,
          laguerreConeWeight N M lamDiag Φ ∂(hermitianLebesgue M) : ℝ) : ℂ) =
        (laguerreNormConst N M lamDiag : ℂ)⁻¹ := by
    have h1 := laguerreNormConst_mul_integral_laguerreConeWeight hMN hlam
    have h1c := congrArg Complex.ofRealHom h1
    simp only [Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_one] at h1c
    exact eq_inv_of_mul_eq_one_right h1c
  rw [hpart, div_inv_eq_mul, mul_comm _ (laguerreNormConst N M lamDiag : ℂ),
    integral_laguerreCone_schurPoly hMN hlam mu, evalOnes_div_evalDelta_one]

/-- Degree-`d` specialization of `zTwoComponent ℂ N` at Miwa parameters `s_k = (1/k) Tr(Λ^{-k})`. -/
def zMiwaDeg (M N d : ℕ) (Λ : Matrix (Fin M) (Fin M) ℂ) : MvPolynomial ℕ+ ℂ :=
  MvPolynomial.aeval
    (Sum.elim MvPolynomial.X fun k : ℕ+ ↦ MvPolynomial.C (evalMiwa ℂ Λ (MvPolynomial.X k)))
    (zTwoComponentDeg ℂ N d)

lemma coeff_zMiwaDeg (M N : ℕ) (Λ : Matrix (Fin M) (Fin M) ℂ) (α : ℕ+ →₀ ℕ) :
    (zMiwaDeg M N (Finsupp.weight PNat.val α) Λ).coeff α =
      ∑ lam : (Finsupp.weight PNat.val α).Partition,
        YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) *
          evalMiwa ℂ Λ (timeSchur ℂ lam) * (timeSchur ℂ lam).coeff α := by
  let psi : MvPolynomial (ℕ+ ⊕ ℕ+) ℂ →ₐ[ℂ] MvPolynomial ℕ+ ℂ :=
    MvPolynomial.aeval
      (Sum.elim MvPolynomial.X fun k : ℕ+ ↦ MvPolynomial.C (evalMiwa ℂ Λ (MvPolynomial.X k)))
  have hinl : psi.comp (MvPolynomial.rename Sum.inl) = AlgHom.id ℂ (MvPolynomial ℕ+ ℂ) :=
    MvPolynomial.algHom_ext fun k ↦ by simp [psi]
  have hinr : psi.comp (MvPolynomial.rename Sum.inr) =
      (Algebra.ofId ℂ (MvPolynomial ℕ+ ℂ)).comp (evalMiwa ℂ Λ) :=
    MvPolynomial.algHom_ext fun k ↦ by simp [psi, MvPolynomial.algebraMap_eq]
  rw [zMiwaDeg, zTwoComponentDeg_def]
  change (psi (∑ lam : (Finsupp.weight PNat.val α).Partition,
    YoungDiagram.diagramRisingFactorial (N : ℂ) (YoungDiagram.ofPartition lam) •
      (MvPolynomial.rename Sum.inl (timeSchur ℂ lam) *
        MvPolynomial.rename Sum.inr (timeSchur ℂ lam)))).coeff α = _
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  have h1 : psi (MvPolynomial.rename Sum.inl (timeSchur ℂ lam)) = timeSchur ℂ lam :=
    AlgHom.congr_fun hinl (timeSchur ℂ lam)
  have h2 : psi (MvPolynomial.rename Sum.inr (timeSchur ℂ lam)) =
      MvPolynomial.C (evalMiwa ℂ Λ (timeSchur ℂ lam)) := by
    simpa [MvPolynomial.algebraMap_eq] using AlgHom.congr_fun hinr (timeSchur ℂ lam)
  rw [map_smul, map_mul, h1, h2, mul_comm (timeSchur ℂ lam), MvPolynomial.coeff_smul,
    MvPolynomial.coeff_C_mul, smul_eq_mul, mul_assoc, mul_left_comm]

private lemma psumPart_partitionOfFinsupp (M : ℕ) (α : ℕ+ →₀ ℕ) :
    MvPolynomial.psumPart (Fin M) ℂ (partitionOfFinsupp α) =
      ∏ k ∈ α.support, MvPolynomial.psum (Fin M) ℂ (k : ℕ) ^ α k := by
  classical
  have hparts : (partitionOfFinsupp α).parts =
      ∑ k ∈ α.support, Multiset.replicate (α k) (k : ℕ) := by
    ext m
    rw [Multiset.count_sum']
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have h0 : (partitionOfFinsupp α).parts.count 0 = 0 :=
        Multiset.count_eq_zero.mpr fun h ↦
          (Nat.lt_irrefl 0) ((partitionOfFinsupp α).parts_pos h)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [Multiset.count_replicate, Nat.ne_of_gt k.pos]
    · let k₀ : ℕ+ := ⟨m, hm⟩
      have hc := DFunLike.congr_fun (partitionToFinsupp_partitionOfFinsupp α) k₀
      rw [partitionToFinsupp_apply] at hc
      change (partitionOfFinsupp α).parts.count m = α k₀ at hc
      rw [hc]
      symm
      have hterm : ∀ k ∈ α.support,
          (Multiset.replicate (α k) (k : ℕ)).count m = if k = k₀ then α k else 0 := by
        intro k _
        rw [Multiset.count_replicate]
        by_cases h : k = k₀
        · subst h; split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
        · have hval : (k : ℕ) ≠ m := fun hv ↦ h (Subtype.ext hv)
          simp [h, hval]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hmem : k₀ ∈ α.support
      · simp [hmem]
      · simp [hmem, Finsupp.notMem_support_iff.mp hmem]
  have hsum_prod : ∀ s : Finset ℕ+,
      (Multiset.map (MvPolynomial.psum (Fin M) ℂ)
        (∑ k ∈ s, Multiset.replicate (α k) (k : ℕ))).prod =
        ∏ k ∈ s, MvPolynomial.psum (Fin M) ℂ (k : ℕ) ^ α k := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.prod_insert has, Multiset.map_add, Multiset.prod_add,
        Multiset.map_replicate, Multiset.prod_replicate, ih]
  rw [MvPolynomial.psumPart, hparts, hsum_prod]

private lemma zPart_partitionOfFinsupp_lag (α : ℕ+ →₀ ℕ) :
    TauCeti.zPart (partitionOfFinsupp α) =
      ∏ k ∈ α.support, (k : ℕ) ^ α k * (α k).factorial := by
  have hsub : (partitionOfFinsupp α).parts.toFinset ⊆ α.support.image PNat.val := by
    intro m hm
    rw [Multiset.mem_toFinset] at hm
    have hm0 : 0 < m := (partitionOfFinsupp α).parts_pos hm
    let k : ℕ+ := ⟨m, hm0⟩
    have hc : α k ≠ 0 := by
      rw [← partitionToFinsupp_partitionOfFinsupp α,
        TauCeti.SymmetricFunction.partitionToFinsupp_apply]
      exact (Multiset.count_pos.mpr hm).ne'
    exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hc, rfl⟩
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub,
    Finset.prod_image (fun a _ b _ h ↦ PNat.coe_injective h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hc := DFunLike.congr_fun (partitionToFinsupp_partitionOfFinsupp α) k
  rw [TauCeti.SymmetricFunction.partitionToFinsupp_apply] at hc
  rw [hc]

private lemma coeff_timeSchur_eq_spechtChar_div_lag (α : ℕ+ →₀ ℕ)
    (lam : (Finsupp.weight PNat.val α).Partition) :
    (timeSchur ℂ lam).coeff α =
      ((∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k) *
        (TauCeti.zPart (partitionOfFinsupp α) : ℂ)⁻¹) *
        (TauCeti.spechtCharValue lam (partitionOfFinsupp α) : ℂ) := by
  classical
  rw [timeSchur_eq_sum_partition, MvPolynomial.coeff_sum]
  let μ₀ := partitionOfFinsupp α
  have hsingle : ∀ ρ : (Finsupp.weight PNat.val α).Partition,
      ((algebraMap ℚ ℂ (TauCeti.zPart ρ : ℚ)⁻¹ *
          (TauCeti.spechtCharValue lam ρ : ℂ)) • timePsumPart ℂ ρ).coeff α =
        if ρ = μ₀ then
          ((∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k) * (TauCeti.zPart μ₀ : ℂ)⁻¹) *
            (TauCeti.spechtCharValue lam μ₀ : ℂ)
        else 0 := fun ρ ↦ by
    rw [MvPolynomial.coeff_smul, smul_eq_mul, timePsumPart_eq_monomial, MvPolynomial.aeval_monomial,
      map_one, one_mul, Finsupp.prod]
    have hprod : (∏ k ∈ (partitionToFinsupp ρ).support,
        (((k : ℕ) : ℂ) • (MvPolynomial.X k : MvPolynomial ℕ+ ℂ)) ^ (partitionToFinsupp ρ) k) =
        MvPolynomial.monomial (partitionToFinsupp ρ)
          (∏ k ∈ (partitionToFinsupp ρ).support,
            ((k : ℕ) : ℂ) ^ (partitionToFinsupp ρ) k) := by
      have hsmul : ∀ k : ℕ+,
          (((k : ℕ) : ℂ) • (MvPolynomial.X k : MvPolynomial ℕ+ ℂ)) ^ (partitionToFinsupp ρ) k =
            MvPolynomial.C (((k : ℕ) : ℂ) ^ (partitionToFinsupp ρ) k) *
              (MvPolynomial.X k : MvPolynomial ℕ+ ℂ) ^ (partitionToFinsupp ρ) k := fun k ↦ by
        rw [smul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      simp_rw [hsmul, Finset.prod_mul_distrib, ← map_prod]
      have hp : (∏ k ∈ (partitionToFinsupp ρ).support,
            (MvPolynomial.X k : MvPolynomial ℕ+ ℂ) ^ (partitionToFinsupp ρ) k) =
            MvPolynomial.monomial (partitionToFinsupp ρ) (1 : ℂ) := by
        simp [MvPolynomial.monomial_eq, Finsupp.prod]
      rw [hp, MvPolynomial.C_mul_monomial, mul_one]
    rw [hprod, MvPolynomial.coeff_monomial]
    have hiff : partitionToFinsupp ρ = α ↔ ρ = μ₀ :=
      partitionToFinsupp_eq_iff ρ rfl
    split_ifs with h1 h2 h2
    · rw [hiff.mp h1, partitionToFinsupp_partitionOfFinsupp, map_inv₀, map_natCast]
      ring
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [mul_zero]
  rw [Finset.sum_congr rfl fun ρ _ ↦ hsingle ρ, Finset.sum_ite_eq']
  simp [μ₀]

private lemma sum_schurPoly_mul_coeff_timeSchur {M : ℕ} (Φ : Matrix (Fin M) (Fin M) ℂ)
    (α : ℕ+ →₀ ℕ) :
    ∑ lam : (Finsupp.weight PNat.val α).Partition,
        Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ * (timeSchur ℂ lam).coeff α =
      ∏ k ∈ α.support, ((α k)! : ℂ)⁻¹ * ((Φ ^ (k : ℕ)).trace) ^ α k := by
  let μ₀ := partitionOfFinsupp α
  have hsym :
      (⟨MvPolynomial.psumPart (Fin M) ℂ μ₀, TauCeti.psumPart_isSymmetric ℂ μ₀⟩ :
          MvPolynomial.symmetricSubalgebra (Fin M) ℂ) =
        ∑ lam : (Finsupp.weight PNat.val α).Partition,
          TauCeti.spechtCharValue lam μ₀ •
            ⟨TauCeti.diagramSchurPoly M ℂ (YoungDiagram.ofPartition lam),
              TauCeti.isSymmetric_diagramSchurPoly M ℂ (YoungDiagram.ofPartition lam)⟩ := by
    ext1
    push_cast
    rw [TauCeti.psumPart_eq_sum_spechtCharValue_smul_schurPoly (σ := Fin M) ℂ μ₀]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]
  have hev_lhs :
      Matrix.symmetricEval M
          ⟨MvPolynomial.psumPart (Fin M) ℂ μ₀, TauCeti.psumPart_isSymmetric ℂ μ₀⟩ Φ =
        ∏ k ∈ α.support, ((Φ ^ (k : ℕ)).trace) ^ α k := by
    have hpart_prod :
        (⟨MvPolynomial.psumPart (Fin M) ℂ μ₀, TauCeti.psumPart_isSymmetric ℂ μ₀⟩ :
            MvPolynomial.symmetricSubalgebra (Fin M) ℂ) =
          ∏ k ∈ α.support,
            (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin M)
              (Polynomial.X ^ (k : ℕ))) ^ α k := by
      ext1
      push_cast
      rw [psumPart_partitionOfFinsupp]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1
      rw [MvPolynomial.symmetricSubalgebra.coe_sumPolynomial]
      simp [MvPolynomial.psum]
    rw [hpart_prod, Matrix.symmetricEval_def, map_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [map_pow, ← Matrix.symmetricEval_def, Matrix.symmetricEval_sumPolynomial_X_pow]
  have hev_rhs :
      Matrix.symmetricEval M
          ⟨MvPolynomial.psumPart (Fin M) ℂ μ₀, TauCeti.psumPart_isSymmetric ℂ μ₀⟩ Φ =
        ∑ lam : (Finsupp.weight PNat.val α).Partition,
          (TauCeti.spechtCharValue lam μ₀ : ℂ) *
            Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ := by
    rw [hsym, Matrix.symmetricEval_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Matrix.symmetricEval_zsmul, ← Matrix.schurPoly_def]
  have hev : ∑ lam : (Finsupp.weight PNat.val α).Partition,
      (TauCeti.spechtCharValue lam μ₀ : ℂ) *
        Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ =
      ∏ k ∈ α.support, ((Φ ^ (k : ℕ)).trace) ^ α k := hev_rhs.symm.trans hev_lhs
  simp_rw [coeff_timeSchur_eq_spechtChar_div_lag]
  have hpull :
      (∑ lam : (Finsupp.weight PNat.val α).Partition,
          Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ *
            (((∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k) * (TauCeti.zPart μ₀ : ℂ)⁻¹) *
              (TauCeti.spechtCharValue lam μ₀ : ℂ))) =
        ((∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k) * (TauCeti.zPart μ₀ : ℂ)⁻¹) *
          ∑ lam : (Finsupp.weight PNat.val α).Partition,
            (TauCeti.spechtCharValue lam μ₀ : ℂ) *
              Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ by ring
  rw [hpull, hev, show (TauCeti.zPart μ₀ : ℂ) =
      ∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k * ((α k)! : ℂ) from by
    dsimp only [μ₀]; rw [zPart_partitionOfFinsupp_lag]; push_cast; rfl]
  have hprod_split :
      (∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k * ((α k)! : ℂ)) =
        (∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k) * ∏ k ∈ α.support, ((α k)! : ℂ) :=
    Finset.prod_mul_distrib
  have hk_ne : (∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr k.ne_zero)
  rw [hprod_split, mul_inv, ← mul_assoc (∏ k ∈ α.support, ((k : ℕ) : ℂ) ^ α k),
    mul_inv_cancel₀ hk_ne, one_mul, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]

/-- **Repaired Eq. (19) of `MM.tex` (generating-series `[t^α]` coefficient identity)**:
for `M ≤ N`, `Λ = diag(λ₁, ..., λ_M)` with `0 < λ_i`, and any time monomial `α : ℕ+ →₀ ℕ`,
the normalized Laguerre cone integral of the exact `t^α` Taylor monomial
`∏ k ∈ α.support, (Tr(Φ^k))^{α k} / (α k)!` of `exp(∑_{k ≥ 1} t_k Tr(Φ^k))` is integrable and
equals the `[t^α]` coefficient of `Z(t, [Λ^{-1}])` (matching `zMiwaDeg` and `zTwoComponent`). -/
theorem integrableOn_laguerreCone_expTimeCoeff {N M : ℕ} (hMN : M ≤ N) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) (α : ℕ+ →₀ ℕ) :
    IntegrableOn
      (fun Φ : HermitianMat M ↦
        (laguerreConeWeight N M lamDiag Φ : ℂ) *
          ∏ k ∈ α.support, ((α k)! : ℂ)⁻¹ * ((Φ.1 ^ (k : ℕ)).trace) ^ α k)
      (posDefHermitianSet M) (hermitianLebesgue M) := by
  have hrew : (fun Φ : HermitianMat M ↦
      (laguerreConeWeight N M lamDiag Φ : ℂ) *
        ∏ k ∈ α.support, ((α k)! : ℂ)⁻¹ * ((Φ.1 ^ (k : ℕ)).trace) ^ α k) =
      fun Φ ↦ ∑ lam : (Finsupp.weight PNat.val α).Partition,
        ((laguerreConeWeight N M lamDiag Φ : ℂ) *
          Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ.1) *
          (timeSchur ℂ lam).coeff α := by
    ext Φ
    rw [← sum_schurPoly_mul_coeff_timeSchur Φ.1 α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ by ring
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun lam _ ↦
    (integrableOn_laguerreCone_schurPoly hMN hlam lam).mul_const _

/-- **Repaired Eq. (19) of `MM.tex`**: normalized Laguerre cone expectation of the `[t^α]`
coefficient of `exp(∑ t_k Tr(Φ^k))` equals `[t^α] Z(t, [Λ^{-1}])`. -/
theorem integral_laguerreCone_expTimeCoeff_eq_coeff_zMiwaDeg {N M : ℕ} (hMN : M ≤ N)
    {lamDiag : Fin M → ℝ} (hlam : ∀ i : Fin M, 0 < lamDiag i) (α : ℕ+ →₀ ℕ) :
    (laguerreNormConst N M lamDiag : ℂ) *
        ∫ Φ in posDefHermitianSet M,
          (laguerreConeWeight N M lamDiag Φ : ℂ) *
            ∏ k ∈ α.support, ((α k)! : ℂ)⁻¹ * ((Φ.1 ^ (k : ℕ)).trace) ^ α k
          ∂(hermitianLebesgue M) =
      (zMiwaDeg M N (Finsupp.weight PNat.val α)
        (Matrix.diagonal fun i ↦ (lamDiag i : ℂ))).coeff α := by
  have hrew : (fun Φ : HermitianMat M ↦
      (laguerreConeWeight N M lamDiag Φ : ℂ) *
        ∏ k ∈ α.support, ((α k)! : ℂ)⁻¹ * ((Φ.1 ^ (k : ℕ)).trace) ^ α k) =
      fun Φ ↦ ∑ lam : (Finsupp.weight PNat.val α).Partition,
        (timeSchur ℂ lam).coeff α *
          ((laguerreConeWeight N M lamDiag Φ : ℂ) *
            Matrix.schurPoly M (YoungDiagram.ofPartition lam) Φ.1) := by
    ext Φ
    rw [← sum_schurPoly_mul_coeff_timeSchur Φ.1 α, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ by ring
  rw [hrew, integral_finsetSum _ fun lam _ ↦
    (integrableOn_laguerreCone_schurPoly hMN hlam lam).const_mul _]
  simp_rw [integral_const_mul, Finset.mul_sum]
  rw [coeff_zMiwaDeg]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [mul_left_comm, integral_laguerreCone_schurPoly hMN hlam lam]
  ring

end RepairedLaguerreModel

/-! ### 4. Erratum 2 counterexamples and non-vacuity witness (`arXiv:2212.10952v1`) -/

section ErratumTwoCounterexamples

/-- **Non-vacuity witness** for the repaired Laguerre model Eqs. (19)–(20): `M = 2 ≤ N = 3`,
`Λ = diag(2, 3)` satisfies all hypotheses (`M ≤ N` and `0 < λ_i`) and evaluates explicitly to
`laguerreNormConst 3 2 ![2, 3] = 216 / (2 * π)` and `𝔼[s_{(1)}(Φ)] = 3 · (1/2 + 1/3) = 5/2`. -/
theorem laguerre_nonvacuity_witness_two_three :
    2 ≤ 3 ∧ (∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) i) ∧
      laguerreNormConst 3 2 ![2, 3] = 216 / (2 * Real.pi) ∧
      (laguerreNormConst 3 2 ![2, 3] : ℂ) *
        ∫ Φ in posDefHermitianSet 2,
          (laguerreConeWeight 3 2 ![2, 3] Φ : ℂ) *
            Matrix.schurPoly 2 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) Φ.1
          ∂(hermitianLebesgue 2) = (5 / 2 : ℂ) := by
  have hMN : 2 ≤ 3 := by omega
  have hlam : ∀ i : Fin 2, 0 < (![2, 3] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  refine ⟨hMN, hlam, ?_, ?_⟩
  · rw [laguerreNormConst_def, Fin.prod_univ_two, complexMultivariateGamma_two]
    have hg3 : Real.Gamma (3 : ℝ) = 2 := by
      rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    have hg2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num
    norm_num only [Nat.cast_ofNat]
    rw [hg3, hg2]
    norm_num
    ring
  · rw [integral_laguerreCone_schurPoly hMN hlam (Nat.Partition.indiscrete 1)]
    have hdiag_rf : YoungDiagram.diagramRisingFactorial (3 : ℂ)
        (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) = 3 := by
      let D := YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)
      have hrow0 : D.rowLen 0 = 1 := by
        rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by norm_num),
          Multiset.sort_singleton]
        rfl
      have hrowS : ∀ k : ℕ, D.rowLen (k + 1) = 0 := fun k ↦ by
        rw [YoungDiagram.rowLen_ofPartition, Nat.Partition.indiscrete_parts (by norm_num),
          Multiset.sort_singleton]
        rfl
      have hcells : D.cells = {(0, 0)} := by
        ext ⟨i, j⟩
        simp only [Finset.mem_singleton, Prod.ext_iff, YoungDiagram.mem_cells,
          YoungDiagram.mem_iff_lt_rowLen]
        rcases i with _ | i
        · rw [hrow0]; omega
        · rw [hrowS i]; omega
      rw [YoungDiagram.diagramRisingFactorial_def, hcells, Finset.prod_singleton]
      simp
    have hev : evalMiwa ℂ (Matrix.diagonal fun i : Fin 2 ↦ ((![2, 3] : Fin 2 → ℝ) i : ℂ))
        (timeSchur ℂ (Nat.Partition.indiscrete 1)) = (5 / 6 : ℂ) := by
      have hts : timeSchur ℂ (Nat.Partition.indiscrete 1) = timePsum ℂ 1 := by
        rw [timeSchur_eq_sum_partition]
        have huniv : (Finset.univ : Finset (Nat.Partition 1)) = {Nat.Partition.indiscrete 1} := by
          ext p
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          refine Nat.Partition.ext ?_
          rw [Nat.Partition.indiscrete_parts (by norm_num)]
          have hcard : p.parts.card = 1 := by
            have h1 : 1 ≤ p.parts.card := Nat.pos_of_ne_zero fun h0 ↦ by
              have hs := p.parts_sum
              rw [Multiset.card_eq_zero.mp h0, Multiset.sum_zero] at hs
              omega
            have h2 := Multiset.card_nsmul_le_sum (s := p.parts)
              fun x hx ↦ (p.parts_pos hx : 1 ≤ x)
            have hs := p.parts_sum
            simp only [smul_eq_mul] at h2
            omega
          obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard
          have hs := p.parts_sum
          rw [ha, Multiset.sum_singleton] at hs
          subst hs
          exact ha
        rw [huniv, Finset.sum_singleton]
        have hz : TauCeti.zPart (Nat.Partition.indiscrete 1) = 1 := by
          have hsub : (Nat.Partition.indiscrete 1).parts.toFinset ⊆ {1} := by
            rw [Nat.Partition.indiscrete_parts (by norm_num)]; simp
          rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_singleton,
            Nat.Partition.indiscrete_parts (by norm_num), Multiset.count_singleton]
          simp
        have hchi : TauCeti.spechtCharValue (Nat.Partition.indiscrete 1)
            (Nat.Partition.indiscrete 1) = 1 :=
          TauCeti.spechtCharValue_indiscrete 1 (Nat.Partition.indiscrete 1)
        have htp : timePsumPart ℂ (Nat.Partition.indiscrete 1) = timePsum ℂ 1 := by
          have hpt :
              partitionToFinsupp (Nat.Partition.indiscrete 1) = Finsupp.single (1 : ℕ+) 1 := by
            ext k
            rw [partitionToFinsupp_apply, Nat.Partition.indiscrete_parts (by norm_num)]
            by_cases hk : k = (1 : ℕ+)
            · subst hk; simp
            · have hk' : (k : ℕ) ≠ 1 := fun h ↦ hk (Subtype.ext h)
              rw [Multiset.count_eq_zero.mpr (by simp [hk']),
                Finsupp.single_eq_of_ne hk]
          rw [timePsumPart_eq_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, hpt,
            Finsupp.prod_single_index (by simp), pow_one, timePsum_def]
        rw [hz, hchi, htp]
        simp
      rw [hts, evalMiwa_diagonal_timePsum _ fun i ↦ by fin_cases i <;> norm_num]
      norm_num
    rw [show ((3 : ℕ) : ℂ) = 3 by norm_num, hdiag_rf, hev]
    norm_num

/-- **Erratum 2 (sign discrepancy at `M = N = 1`, `Λ = 1`, `λ = ⊥`)**:
literal Eq. (20) of `arXiv:2212.10952v1` (`MM.tex:447`) includes the prefactor `(-det Λ)^N`,
which at `M = N = 1`, `Λ = 1`, `λ = ⊥` produces `(-1)^1 · 1 = -1 ≠ +1`. -/
theorem laguerre_sign_error_counterexample :
    (((-((Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℂ)).det)) ^ (1 : ℕ)) *
        ∫ Φ in posDefHermitianSet 1,
          (laguerreConeWeight 1 1 (fun _ ↦ 1) Φ : ℂ) *
            Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 0)) Φ.1
          ∂(hermitianLebesgue 1)) ≠
      (evalOnes ℂ (1 : ℂ) (timeSchur ℂ (Nat.Partition.indiscrete 0)) /
          evalDelta ℂ 1 (timeSchur ℂ (Nat.Partition.indiscrete 0))) *
        evalMiwa ℂ (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℂ))
          (timeSchur ℂ (Nat.Partition.indiscrete 0)) := by
  have hLHS :
      (((-((Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℂ)).det)) ^ (1 : ℕ)) *
          ∫ Φ in posDefHermitianSet 1,
            (laguerreConeWeight 1 1 (fun _ ↦ 1) Φ : ℂ) *
              Matrix.schurPoly 1 (YoungDiagram.ofPartition (Nat.Partition.indiscrete 0)) Φ.1
            ∂(hermitianLebesgue 1)) = -1 := by
    have hnorm1 : laguerreNormConst 1 1 (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
      rw [laguerreNormConst_def, Fin.prod_univ_one, one_pow, complexMultivariateGamma_one,
        Nat.cast_one, Real.Gamma_one, div_one]
    have hschur_bot : YoungDiagram.ofPartition (Nat.Partition.indiscrete 0) = ⊥ :=
      YoungDiagram.ext (Finset.card_eq_zero.mp (YoungDiagram.card_ofPartition _))
    have hint := integral_laguerreCone_schurPoly (N := 1) (M := 1) (le_refl 1)
      (lamDiag := fun _ ↦ 1) (fun _ ↦ zero_lt_one) (Nat.Partition.indiscrete 0)
    rw [hnorm1, Complex.ofReal_one, one_mul, hschur_bot, YoungDiagram.diagramRisingFactorial_bot,
      one_mul, ← hschur_bot, timeSchur_zero, map_one] at hint
    rw [Matrix.det_diagonal, Finset.prod_const_one, pow_one, hint]
    norm_num
  have hRHS :
      (evalOnes ℂ (1 : ℂ) (timeSchur ℂ (Nat.Partition.indiscrete 0)) /
          evalDelta ℂ 1 (timeSchur ℂ (Nat.Partition.indiscrete 0))) *
        evalMiwa ℂ (Matrix.diagonal fun _ : Fin 1 ↦ (1 : ℂ))
          (timeSchur ℂ (Nat.Partition.indiscrete 0)) = 1 := by
    rw [timeSchur_zero, map_one, map_one, map_one, div_one, one_mul]
  rw [hLHS, hRHS]
  norm_num

/-- **Erratum 2 (divergence for `N < M`)**:
contrary to the claim at `MM.tex:443` that `M` is independent of `N`, whenever `N < M` and
`0 < λ_i`, the Laguerre cone weight `(det Φ)^{N-M} exp(-Tr(Λ Φ))` is NOT Lebesgue integrable on
`posDefHermitianSet M` under `hermitianLebesgue M` (the integral diverges at the rank-deficient
boundary of `ℋ_M^+`). -/
theorem not_integrableOn_laguerreCone_of_lt {N M : ℕ} (hNM : N < M) {lamDiag : Fin M → ℝ}
    (hlam : ∀ i : Fin M, 0 < lamDiag i) :
    ¬ IntegrableOn (laguerreConeWeight N M lamDiag) (posDefHermitianSet M)
      (hermitianLebesgue M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  intro hint
  have hmeas_w : AEStronglyMeasurable (laguerreConeWeight N (m + 1) lamDiag)
      ((hermitianLebesgue (m + 1)).restrict (posDefHermitianSet (m + 1))) :=
    (measurable_laguerreConeWeight N (m + 1) lamDiag).aestronglyMeasurable
  rw [integrableOn_posDef_hermitianLebesgue_iff hmeas_w] at hint
  let f : HermTriCoord (m + 1) → ℝ := fun x ↦
    ((2 : ℝ) ^ (m + 1) * ∏ i : Fin (m + 1), (x.1 i) ^ (2 * (m + 1 - 1 - (i : ℕ)) + 1)) *
      laguerreConeWeight N (m + 1) lamDiag (hermTriGram (m + 1) x)
  change IntegrableOn f (posDiagTriRegion (m + 1)) volume at hint
  let eFin := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  let eCoord : HermTriCoord (m + 1) ≃ᵐ ℝ × ((Fin m → ℝ) × (StrictLowerIdx (m + 1) → ℂ)) :=
    (eFin.prodCongr (MeasurableEquiv.refl (StrictLowerIdx (m + 1) → ℂ))).trans
      MeasurableEquiv.prodAssoc
  have hmp_fin : MeasurePreserving eFin volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hmp_prod : MeasurePreserving
      (eFin.prodCongr (MeasurableEquiv.refl (StrictLowerIdx (m + 1) → ℂ))) volume volume := by
    change MeasurePreserving (Prod.map eFin id) volume volume
    simpa only [Measure.volume_eq_prod] using hmp_fin.prod (MeasurePreserving.id volume)
  have hmp_assoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (ℝ × (Fin m → ℝ)) × (StrictLowerIdx (m + 1) → ℂ) ≃ᵐ _) volume volume := by
    simpa only [Measure.volume_eq_prod] using
      MeasureTheory.measurePreserving_prodAssoc (volume : Measure ℝ)
        (volume : Measure (Fin m → ℝ)) (volume : Measure (StrictLowerIdx (m + 1) → ℂ))
  have hmp : MeasurePreserving eCoord volume volume := hmp_assoc.comp hmp_prod
  let A : Set ℝ := Set.Ioc (0 : ℝ) 1
  let B1 : Set (Fin m → ℝ) := Set.pi Set.univ fun _ : Fin m ↦ Set.Ioo (1 : ℝ) 2
  let B2 : Set (StrictLowerIdx (m + 1) → ℂ) :=
    Set.pi Set.univ fun _ : StrictLowerIdx (m + 1) ↦ Metric.ball (0 : ℂ) 1
  let B : Set ((Fin m → ℝ) × (StrictLowerIdx (m + 1) → ℂ)) := B1 ×ˢ B2
  let S₀ : Set (HermTriCoord (m + 1)) := eCoord.symm '' (A ×ˢ B)
  have hS₀_sub : S₀ ⊆ posDiagTriRegion (m + 1) := by
    rintro x ⟨⟨r, ⟨v', w⟩⟩, ⟨hr, ⟨hv', hw⟩⟩, rfl⟩
    rw [mem_posDiagTriRegion]
    intro i
    change 0 < (eFin.symm (r, v')) i
    rw [show eFin.symm (r, v') = (Fin.last m).insertNth r v' from rfl]
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.insertNth_apply_same]
      exact hr.1
    | cast j =>
      have hj : ((Fin.last m).succAbove j) = j.castSucc := congrFun Fin.succAbove_last j
      rw [← hj, Fin.insertNth_apply_succAbove]
      exact lt_trans zero_lt_one (hv' j trivial).1
  have hint_S₀ : IntegrableOn f S₀ volume := hint.mono_set hS₀_sub
  have hS₀_pre : eCoord.symm ⁻¹' S₀ = A ×ˢ B :=
    Set.preimage_image_eq _ eCoord.symm.injective
  have hint_prod : Integrable (fun p : ℝ × ((Fin m → ℝ) × (StrictLowerIdx (m + 1) → ℂ)) ↦
      f (eCoord.symm p)) ((volume.restrict A).prod (volume.restrict B)) := by
    have hmap_res := hmp.symm.integrableOn_comp_preimage eCoord.symm.measurableEmbedding
      (s := S₀) (f := f)
    have hint_pre : IntegrableOn (f ∘ eCoord.symm) (A ×ˢ B) volume := by
      rw [← hS₀_pre]
      exact hmap_res.mpr hint_S₀
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_pre
    exact hint_pre
  have hfst : ∀ᵐ y ∂(volume.restrict B),
      Integrable (fun r : ℝ ↦ f (eCoord.symm (r, y))) (volume.restrict A) :=
    (integrable_prod_iff' hint_prod.aestronglyMeasurable).mp hint_prod |>.1
  have hB1_pos : (0 : ℝ≥0∞) < volume B1 := by
    rw [volume_pi, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro _ _
    rw [Real.volume_Ioo]
    norm_num
  have hB2_pos : (0 : ℝ≥0∞) < volume B2 := by
    rw [volume_pi, Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro _ _
    exact (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
  have hB_pos : (0 : ℝ≥0∞) < volume B := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos hB1_pos.ne' hB2_pos.ne'
  have hB_ne : (volume.restrict B) ≠ 0 := by
    intro h0
    have h1 : volume B = 0 := by
      have hu := congrArg (· Set.univ) h0
      simpa [Measure.restrict_apply_univ] using hu
    exact hB_pos.ne' h1
  have : Filter.NeBot (ae (volume.restrict B)) := ae_neBot.mpr hB_ne
  have hB_meas : MeasurableSet B :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).prod
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_ball)
  obtain ⟨⟨v', w⟩, hy_int, hy_mem⟩ := (hfst.and (ae_restrict_mem hB_meas)).exists
  obtain ⟨hv', hw⟩ := hy_mem
  have hv'_pos : ∀ j : Fin m, 0 < v' j := fun j ↦ lt_trans zero_lt_one (hv' j trivial).1
  let cDiag : ℝ := ∏ j : Fin m, v' j ^ (2 * (m + 1 - 1 - (j : ℕ)) + 1)
  have hcDiag_pos : 0 < cDiag := Finset.prod_pos fun j _ ↦ pow_pos (hv'_pos j) _
  let cDet : ℝ := (∏ j : Fin m, v' j ^ 2) ^ ((N : ℤ) - (m + 1 : ℤ))
  have hcDet_pos : 0 < cDet :=
    zpow_pos (Finset.prod_pos fun j _ ↦ sq_pos_of_pos (hv'_pos j)) _
  let cExp : ℝ := Real.exp (-((∑ j : Fin m, lamDiag j.castSucc * v' j ^ 2) +
    lamDiag (Fin.last m) * 1 + ∑ p : StrictLowerIdx (m + 1), lamDiag p.1.1 * ‖w p‖ ^ 2))
  have hcExp_pos : 0 < cExp := Real.exp_pos _
  let c₀ : ℝ := (2 : ℝ) ^ (m + 1) * cDiag * cDet * cExp
  have hc₀_pos : 0 < c₀ := by positivity
  have hdom : IntegrableOn (fun r : ℝ ↦ c₀ * r⁻¹) A volume := by
    refine hy_int.mono' (measurable_const.mul measurable_inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    obtain ⟨hr0, hr1⟩ := hr
    let x := eCoord.symm (r, (v', w))
    have hx_diag_last : x.1 (Fin.last m) = r := by
      change (eFin.symm (r, v')) (Fin.last m) = r
      rw [show eFin.symm (r, v') = (Fin.last m).insertNth r v' from rfl,
        Fin.insertNth_apply_same]
    have hx_diag_cast : ∀ j : Fin m, x.1 j.castSucc = v' j := fun j ↦ by
      change (eFin.symm (r, v')) j.castSucc = v' j
      have hj : ((Fin.last m).succAbove j) = j.castSucc := congrFun Fin.succAbove_last j
      rw [show eFin.symm (r, v') = (Fin.last m).insertNth r v' from rfl, ← hj,
        Fin.insertNth_apply_succAbove]
    have hx_off : x.2 = w := rfl
    have hprod_jac : (∏ i : Fin (m + 1), x.1 i ^ (2 * (m + 1 - 1 - (i : ℕ)) + 1)) =
        cDiag * r := by
      rw [Fin.prod_univ_castSucc, hx_diag_last]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, mul_zero,
        zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hx_diag_cast j]
      simp only [Nat.add_sub_cancel]
    have hdet_eq : ((hermTriGram (m + 1) x).1.det.re) ^ ((N : ℤ) - (m + 1 : ℤ)) =
        cDet * r ^ (2 * ((N : ℤ) - (m + 1 : ℤ))) := by
      rw [re_det_hermTriGram, Fin.prod_univ_castSucc, hx_diag_last]
      simp_rw [hx_diag_cast]
      rw [mul_zpow, show (r ^ 2) ^ ((N : ℤ) - (m + 1 : ℤ)) =
        r ^ (2 * ((N : ℤ) - (m + 1 : ℤ))) by
        rw [← zpow_natCast r 2, ← _root_.zpow_mul]; ring_nf]
    have htr_le : ((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) * (hermTriGram (m + 1) x).1).trace.re ≤
        (∑ j : Fin m, lamDiag j.castSucc * v' j ^ 2) + lamDiag (Fin.last m) * 1 +
          ∑ p : StrictLowerIdx (m + 1), lamDiag p.1.1 * ‖w p‖ ^ 2 := by
      rw [trace_diagonal_mul_hermTriGram, Fin.sum_univ_castSucc, hx_diag_last, hx_off]
      simp_rw [hx_diag_cast]
      have hr_sq : r ^ 2 ≤ 1 := by nlinarith
      gcongr
      exact (hlam (Fin.last m)).le
    have hexp_ge : cExp ≤
        Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) *
          (hermTriGram (m + 1) x).1).trace.re) :=
      Real.exp_le_exp.mpr (neg_le_neg htr_le)
    have hr_zpow : r⁻¹ ≤ r ^ (2 * ((N : ℤ) - (m + 1 : ℤ)) + 1) := by
      rw [← _root_.zpow_neg_one]
      exact zpow_le_zpow_right_of_le_one₀ hr0 hr1 (by omega)
    have hf_val : f x = (2 : ℝ) ^ (m + 1) * cDiag * cDet *
        r ^ (2 * ((N : ℤ) - (m + 1 : ℤ)) + 1) *
        Real.exp (-((Matrix.diagonal fun i ↦ (lamDiag i : ℂ)) *
          (hermTriGram (m + 1) x).1).trace.re) := by
      dsimp only [f, laguerreConeWeight]
      simp only [Nat.cast_add, Nat.cast_one]
      rw [hprod_jac, hdet_eq, zpow_add₀ hr0.ne', zpow_one]
      ring
    change ‖c₀ * r⁻¹‖ ≤ f x
    rw [Real.norm_of_nonneg (mul_nonneg hc₀_pos.le (inv_nonneg.mpr hr0.le)), hf_val]
    have h1 : c₀ * r⁻¹ = ((2 : ℝ) ^ (m + 1) * cDiag * cDet * r⁻¹) * cExp := by
      dsimp only [c₀]; ring
    rw [h1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hr_zpow (by positivity))
      hexp_ge hcExp_pos.le (by positivity)
  have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc 0 1) volume :=
    IntegrableOn.congr_fun (hdom.const_mul c₀⁻¹)
      (fun r _ ↦ by simp [inv_mul_cancel_left₀ hc₀_pos.ne']) measurableSet_Ioc
  have hitv := (intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mpr
    hinv_int
  rw [intervalIntegrable_inv_iff] at hitv
  norm_num at hitv

/-- **Erratum 2 witness (`M = 1, N = 0`)**: `(Φ 0 0)^{-1} exp(-Φ 0 0)` diverges on `ℋ_1^+`. -/
theorem not_integrableOn_laguerreCone_one_zero :
    ¬ IntegrableOn (laguerreConeWeight 0 1 (fun _ ↦ 1)) (posDefHermitianSet 1)
      (hermitianLebesgue 1) :=
  not_integrableOn_laguerreCone_of_lt (by norm_num) fun _ ↦ zero_lt_one

/-- **Erratum 2 witness (`M = 2, N = 1`)**: `(det Φ)^{-1} exp(-Tr Φ)` diverges on `ℋ_2^+`. -/
theorem not_integrableOn_laguerreCone_two_one :
    ¬ IntegrableOn (laguerreConeWeight 1 2 (fun _ ↦ 1)) (posDefHermitianSet 2)
      (hermitianLebesgue 2) :=
  not_integrableOn_laguerreCone_of_lt (by norm_num) fun _ ↦ zero_lt_one

end ErratumTwoCounterexamples

end Papers.arxiv_2212_10952
