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

public import PaperLib.Combinatorics.SymmetricFunction.HookContent
public import PaperLib.Probability.RandomMatrix.LaguerreSelberg
public import PaperLib.RepresentationTheory.Symmetric.PlethysmHeisenberg
public import Mathlib.RingTheory.MvPowerSeries.Basic

import Mathlib.Algebra.Polynomial.Roots
import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import TauCeti.RepresentationTheory.Symmetric.ClassSize
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic
import TauCeti.RepresentationTheory.Symmetric.Specht.Orthogonality

/-!
# Time Variables, Schur Expansions, Specializations, and Partition Series

Establishes the time-variable polynomial ring $R[{\bf t}] = R[t_1, t_2, \dots]$ via
`MvPolynomial ℕ+ R` ($p_k = k t_k$), the Schur basis `timeSchur`, the specializations
$s_\lambda(\delta_{k,n}) = s_\lambda({\bf t})|_{t_k = \delta_{k,n}/n}$ and
$s_\lambda({\bf 1}) = s_\lambda({\bf t})|_{t_k = N/k}$, the content-product formula (Eq. (8)),
the formal power-series rings `TimeSeries` and `TwoTimeSeries`, and the two-component
hypergeometric tau-function $Z({\bf t}, {\bf s})$ together with its specialization
$Z({\bf t}, {\bf s})|_{s_k = \delta_{k,n}/n}$ (Eqs. (9)–(10)).

## Main declarations

* `Papers.arxiv_2212_10952.timeToSymmEquiv`: $R$-algebra isomorphism
  $R[{\bf t}] \simeq_R \Lambda_R$ sending $t_k \mapsto p_k / k$.
* `Papers.arxiv_2212_10952.timeSchur`, `Papers.arxiv_2212_10952.timePsum`,
  `Papers.arxiv_2212_10952.timePsumPart`: time-variable Schur and power-sum symmetric functions.
* `Papers.arxiv_2212_10952.evalDelta`, `Papers.arxiv_2212_10952.evalOnes`: specializations at
  $t_k = \delta_{k,n}/n$ and $t_k = N/k$.
* `Papers.arxiv_2212_10952.evalOnes_timeSchur_eq_mul`,
  `Papers.arxiv_2212_10952.evalOnes_div_evalDelta_one`: content-product identity
  $s_\lambda({\bf 1}) / s_\lambda(\delta_{k,1}) = \prod_{(i,j)\in\lambda}(N + j - i)$ (Eq. (8)).
* `Papers.arxiv_2212_10952.TimeSeries`, `Papers.arxiv_2212_10952.TwoTimeSeries`,
  `Papers.arxiv_2212_10952.zTwoComponent`, `Papers.arxiv_2212_10952.zPartFun`,
  `Papers.arxiv_2212_10952.evalRightDelta_zTwoComponent`:
  two-component tau-function $Z({\bf t}, {\bf s})$ (Eq. (9)) and its specialization at
  $s_k = \delta_{k,n}/n$ (Eq. (10)).

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Sections 2–3: Eqs. (8), (9), (10).

## Formalization Notes

None in this module. (Note: in Lean `YoungDiagram`, a cell `(i, j)` has `0`-indexed row `i` and
column `j`, so the cell content `j - i` matches Alexandrov's `i - j` where `i` indexes columns.)
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open DirectSum Finset MvPolynomial
open TauCeti.SymmetricFunction
open YoungDiagram (ofPartition)

/-! ### 1. Time-variable algebra and Schur polynomials -/

section TimeAlgebra

section TimePsumDef

variable (R : Type*) [CommRing R]

/-- Power-sum element $p_k = k t_k \in R[{\bf t}]$. -/
def timePsum (k : ℕ+) : MvPolynomial ℕ+ R :=
  ((k : ℕ) : R) • MvPolynomial.X k

lemma timePsum_def (k : ℕ+) : timePsum R k = ((k : ℕ) : R) • MvPolynomial.X k := by rfl

end TimePsumDef

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private def scaleTimeHom : MvPolynomial ℕ+ R →ₐ[R] MvPolynomial ℕ+ R :=
  MvPolynomial.aeval fun k : ℕ+ ↦ algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.X k

private def unscaleTimeHom : MvPolynomial ℕ+ R →ₐ[R] MvPolynomial ℕ+ R :=
  MvPolynomial.aeval fun k : ℕ+ ↦ ((k : ℕ) : R) • MvPolynomial.X k

private theorem scaleTimeHom_comp_unscaleTimeHom :
    (scaleTimeHom R).comp (unscaleTimeHom R) = AlgHom.id R (MvPolynomial ℕ+ R) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply, scaleTimeHom, unscaleTimeHom, aeval_X, map_smul,
    smul_smul]
  have hk : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have h1 : ((k : ℕ) : R) * algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ = 1 := by
    rw [show ((k : ℕ) : R) = algebraMap ℚ R ((k : ℕ) : ℚ) by simp, ← map_mul,
      mul_inv_cancel₀ hk, map_one]
  rw [h1, one_smul]

private theorem unscaleTimeHom_comp_scaleTimeHom :
    (unscaleTimeHom R).comp (scaleTimeHom R) = AlgHom.id R (MvPolynomial ℕ+ R) := by
  refine MvPolynomial.algHom_ext fun k ↦ ?_
  simp only [AlgHom.comp_apply, AlgHom.id_apply, scaleTimeHom, unscaleTimeHom, aeval_X, map_smul,
    smul_smul]
  have hk : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  have h1 : algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ * ((k : ℕ) : R) = 1 := by
    rw [show ((k : ℕ) : R) = algebraMap ℚ R ((k : ℕ) : ℚ) by simp, ← map_mul,
      inv_mul_cancel₀ hk, map_one]
  rw [h1, one_smul]

/-- Scaling equivalence $R[{\bf t}] \simeq_R R[{\bf t}]$ sending $t_k \mapsto t_k / k$ with inverse
$t_k \mapsto k t_k$. -/
def scaleTimeEquiv : MvPolynomial ℕ+ R ≃ₐ[R] MvPolynomial ℕ+ R :=
  AlgEquiv.ofAlgHom (scaleTimeHom R) (unscaleTimeHom R)
    (scaleTimeHom_comp_unscaleTimeHom R) (unscaleTimeHom_comp_scaleTimeHom R)

theorem scaleTimeEquiv_apply (p : MvPolynomial ℕ+ R) :
    scaleTimeEquiv R p =
      MvPolynomial.aeval
        (fun k : ℕ+ ↦ algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.X k) p := by
  rfl

theorem scaleTimeEquiv_symm_apply (p : MvPolynomial ℕ+ R) :
    (scaleTimeEquiv R).symm p =
      MvPolynomial.aeval (fun k : ℕ+ ↦ ((k : ℕ) : R) • MvPolynomial.X k) p := by
  rfl

@[simp] theorem scaleTimeEquiv_X (k : ℕ+) :
    scaleTimeEquiv R (MvPolynomial.X k) =
      algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.X k :=
  MvPolynomial.aeval_X _ k

@[simp] theorem scaleTimeEquiv_symm_X (k : ℕ+) :
    (scaleTimeEquiv R).symm (MvPolynomial.X k) = ((k : ℕ) : R) • MvPolynomial.X k :=
  MvPolynomial.aeval_X _ k

/-- Canonical $R$-algebra isomorphism $R[{\bf t}] \simeq_R \Lambda_R$ sending $t_k \mapsto p_k / k$,
so that $p_k = k t_k$. -/
def timeToSymmEquiv : MvPolynomial ℕ+ R ≃ₐ[R] TauCeti.SymmetricFunction R :=
  (scaleTimeEquiv R).trans (psumAlgEquiv R)

lemma timeToSymmEquiv_def :
    timeToSymmEquiv R = (scaleTimeEquiv R).trans (psumAlgEquiv R) := by rfl

theorem timeToSymmEquiv_apply (p : MvPolynomial ℕ+ R) :
    timeToSymmEquiv R p = psumAlgEquiv R (scaleTimeEquiv R p) := by rfl

theorem timeToSymmEquiv_symm_apply (x : TauCeti.SymmetricFunction R) :
    (timeToSymmEquiv R).symm x = (scaleTimeEquiv R).symm ((psumAlgEquiv R).symm x) := by rfl

@[simp] theorem timeToSymmEquiv_X (k : ℕ+) :
    timeToSymmEquiv R (MvPolynomial.X k) =
      algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ •
        DirectSum.of _ (k : ℕ) (TauCeti.stablePsum R k.ne_zero) := by
  rw [timeToSymmEquiv_apply, scaleTimeEquiv_X, map_smul, psumAlgEquiv_X]

@[simp] theorem timeToSymmEquiv_symm_of_stablePsum (k : ℕ+) :
    (timeToSymmEquiv R).symm (DirectSum.of _ (k : ℕ) (TauCeti.stablePsum R k.ne_zero)) =
      ((k : ℕ) : R) • MvPolynomial.X k := by
  rw [timeToSymmEquiv_symm_apply, psumAlgEquiv_symm_of_stablePsum, scaleTimeEquiv_symm_X]

@[simp] theorem timeToSymmEquiv_timePsum (k : ℕ+) :
    timeToSymmEquiv R (timePsum R k) =
      DirectSum.of _ (k : ℕ) (TauCeti.stablePsum R k.ne_zero) := by
  rw [timePsum_def, ← timeToSymmEquiv_symm_of_stablePsum R k, AlgEquiv.apply_symm_apply]

/-- Partition-indexed power-sum product
$p_\mu({\bf t}) = \prod_{k \in \mu} k t_k \in R[{\bf t}]$. -/
def timePsumPart {n : ℕ} (μ : n.Partition) : MvPolynomial ℕ+ R :=
  (timeToSymmEquiv R).symm (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ))

lemma timePsumPart_def {n : ℕ} (μ : n.Partition) :
    timePsumPart R μ =
      (timeToSymmEquiv R).symm (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ)) := by
  rfl

@[simp] theorem timeToSymmEquiv_timePsumPart {n : ℕ} (μ : n.Partition) :
    timeToSymmEquiv R (timePsumPart R μ) = DirectSum.of _ n (TauCeti.stablePsumPartBases R μ) :=
  (timeToSymmEquiv R).apply_symm_apply _

theorem timePsumPart_eq_monomial {n : ℕ} (μ : n.Partition) :
    timePsumPart R μ =
      (MvPolynomial.aeval (R := R) fun k : ℕ+ ↦
          ((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R))
        (MvPolynomial.monomial (partitionToFinsupp μ) (1 : R)) := by
  rw [timePsumPart_def, timeToSymmEquiv_symm_apply, psumAlgEquiv_symm_of_stablePsumPart,
    scaleTimeEquiv_symm_apply]

theorem isWeightedHomogeneous_timePsumPart {n : ℕ} (μ : n.Partition) :
    (timePsumPart R μ).IsWeightedHomogeneous PNat.val n := by
  rw [timePsumPart_eq_monomial, MvPolynomial.aeval_monomial]
  simp only [map_one, one_mul, Finsupp.prod]
  have hwt : ∑ x ∈ (partitionToFinsupp μ).support,
      (x : ℕ) * (partitionToFinsupp μ) x = n := by
    simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_comm] using
      weight_partitionToFinsupp μ
  have hprod : (∏ k ∈ (partitionToFinsupp μ).support,
      (((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R)) ^
        (partitionToFinsupp μ) k).IsWeightedHomogeneous PNat.val
          (∑ x ∈ (partitionToFinsupp μ).support, (x : ℕ) * (partitionToFinsupp μ) x) := by
    refine MvPolynomial.IsWeightedHomogeneous.prod (R := R) (partitionToFinsupp μ).support
      (fun k ↦ (((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R)) ^
        (partitionToFinsupp μ) k)
      (fun k ↦ (k : ℕ) * (partitionToFinsupp μ) k) (w := PNat.val) fun k _ ↦ ?_
    have hX : (((k : ℕ) : R) • (MvPolynomial.X k : MvPolynomial ℕ+ R)).IsWeightedHomogeneous
        PNat.val (k : ℕ) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hC := (MvPolynomial.isWeightedHomogeneous_C (R := R) (w := PNat.val) ((k : ℕ) : R)).mul
        (MvPolynomial.isWeightedHomogeneous_X R PNat.val k)
      simpa only [zero_add] using hC
    simpa [mul_comm] using hX.pow ((partitionToFinsupp μ) k)
  rwa [hwt] at hprod

/-- Schur polynomial $s_\lambda({\bf t}) \in R[{\bf t}]$ for a partition $\lambda \vdash n$. -/
def timeSchur {n : ℕ} (lam : n.Partition) : MvPolynomial ℕ+ R :=
  (timeToSymmEquiv R).symm (DirectSum.of _ n (TauCeti.stableSchur R lam))

lemma timeSchur_def {n : ℕ} (lam : n.Partition) :
    timeSchur R lam =
      (timeToSymmEquiv R).symm (DirectSum.of _ n (TauCeti.stableSchur R lam)) := by
  rfl

@[simp] theorem timeToSymmEquiv_timeSchur {n : ℕ} (lam : n.Partition) :
    timeToSymmEquiv R (timeSchur R lam) = DirectSum.of _ n (TauCeti.stableSchur R lam) :=
  (timeToSymmEquiv R).apply_symm_apply _

@[simp] theorem timeSchur_zero (lam : Nat.Partition 0) : timeSchur R lam = 1 := by
  refine (timeToSymmEquiv R).injective (ext_specialization fun d ↦ ?_)
  rw [timeToSymmEquiv_timeSchur, specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
    map_one, map_one, TauCeti.schurPoly_partition_zero]

/-- Inverse Frobenius formula in time variables:
$s_\lambda({\bf t}) = \frac{1}{n!} \sum_{\pi \in \mathfrak{S}_n}
\chi^\lambda(\pi) p_{\pi}({\bf t})$. -/
theorem timeSchur_eq_sum_perm {n : ℕ} (lam : n.Partition) :
    timeSchur R lam = (algebraMap ℚ R (n.factorial : ℚ)⁻¹) •
      ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar lam π : R) •
        timePsumPart R ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π)) := by
  have hsym : (n.factorial : R) • DirectSum.of _ n (TauCeti.stableSchur R lam) =
      ∑ π : Equiv.Perm (Fin n), (TauCeti.spechtChar lam π : R) • DirectSum.of _ n
        (TauCeti.stablePsumPartBases R ((TauCeti.partitionEquivConjClasses n).symm
          (ConjClasses.mk π))) :=
    ext_specialization fun d ↦ by
      rw [map_smul, specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur, map_sum,
        Nat.cast_smul_eq_nsmul R]
      have hconv : ∑ π : Equiv.Perm (Fin n),
          specialization R d ((TauCeti.spechtChar lam π : R) •
            DirectSum.of _ n (TauCeti.stablePsumPartBases R
              ((TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π)))) =
          ∑ π : Equiv.Perm (Fin n), TauCeti.spechtChar lam π •
            MvPolynomial.psumPart (Fin d) R π.partition := by
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [map_smul, specialization_of, TauCeti.coe_stableSymmetricProj_stablePsumPart_bases,
          Int.cast_smul_eq_zsmul]
        congr 1
        simp only [MvPolynomial.psumPart, TauCeti.parts_partitionEquivConjClasses_symm_mk]
      rw [hconv, TauCeti.sum_spechtChar_smul_psumPart]
  have hinv := congrArg ((algebraMap ℚ R (n.factorial : ℚ)⁻¹) • ·)
    (congrArg (timeToSymmEquiv R).symm hsym)
  simp only [map_smul, map_sum, ← timeSchur_def, ← timePsumPart_def] at hinv
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [smul_smul] at hinv
  have h1 : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
    rw [show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← map_mul,
      inv_mul_cancel₀ hfac, map_one]
  rw [h1, one_smul] at hinv
  exact hinv

/-- Frobenius's power-sum expansion in time variables:
$s_\lambda({\bf t}) = \sum_{\rho \vdash n} z_\rho^{-1} \chi^\lambda(\rho) p_\rho({\bf t})$. -/
theorem timeSchur_eq_sum_partition {n : ℕ} (lam : n.Partition) :
    timeSchur R lam = ∑ ρ : n.Partition,
      (algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R)) •
        timePsumPart R ρ := by
  rw [timeSchur_eq_sum_perm]
  classical
  let f : Equiv.Perm (Fin n) → n.Partition := fun π ↦
    (TauCeti.partitionEquivConjClasses n).symm (ConjClasses.mk π)
  have hfib : (∑ π : Equiv.Perm (Fin n),
      (TauCeti.spechtChar lam π : R) • timePsumPart R (f π)) =
      ∑ ρ : n.Partition, ∑ π : Equiv.Perm (Fin n) with f π = ρ,
        (TauCeti.spechtChar lam π : R) • timePsumPart R (f π) :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset n.Partition)) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  have hterm : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ f π = ρ),
      (TauCeti.spechtChar lam π : R) • timePsumPart R (f π) =
        (TauCeti.spechtCharValue lam ρ : R) • timePsumPart R ρ := fun π hπ ↦ by
    have hp : f π = ρ := (Finset.mem_filter.mp hπ).2
    have hconj : ConjClasses.mk π = TauCeti.partitionEquivConjClasses n ρ :=
      (TauCeti.partitionEquivConjClasses n).symm_apply_eq.mp hp
    rw [hp, TauCeti.spechtCharValue_eq_spechtChar lam ρ hconj]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul R]
  have hcard_mul := TauCeti.card_partition_parts_mul_zPart_fin n ρ
  have heqv : ∀ π : Equiv.Perm (Fin n), f π = ρ ↔ π.partition.parts = ρ.parts := fun π ↦ by
    constructor
    · intro hp
      rw [← hp, TauCeti.parts_partitionEquivConjClasses_symm_mk]
    · intro hp
      exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk n π).trans hp)
  have hcard : #(Finset.univ.filter (fun π : Equiv.Perm (Fin n) ↦ f π = ρ)) =
      Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = ρ.parts} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext π
    simp [heqv π]
  rw [hcard]
  have hz : (TauCeti.zPart ρ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos ρ).ne'
  have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hq : (n.factorial : ℚ)⁻¹ *
      (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = ρ.parts} : ℚ) =
      (TauCeti.zPart ρ : ℚ)⁻¹ := by
    have hcm : (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = ρ.parts} : ℚ) *
        (TauCeti.zPart ρ : ℚ) = (n.factorial : ℚ) := by exact_mod_cast hcard_mul
    field_simp
    linarith
  rw [smul_smul, smul_smul]
  congr 1
  have hr : algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
      (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = ρ.parts} : R) =
      algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ := by
    rw [show (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = ρ.parts} : R) =
      algebraMap ℚ R
        (Nat.card {π : Equiv.Perm (Fin n) // π.partition.parts = ρ.parts} : ℚ) by simp,
      ← map_mul, hq]
  rw [hr]

theorem isWeightedHomogeneous_timeSchur {n : ℕ} (lam : n.Partition) :
    (timeSchur R lam).IsWeightedHomogeneous PNat.val n := by
  rw [timeSchur_eq_sum_partition]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun ρ _ ↦ ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simpa only [zero_add] using
    (MvPolynomial.isWeightedHomogeneous_C _ _).mul (isWeightedHomogeneous_timePsumPart R ρ)

theorem timePsumPart_eq_sum_spechtCharValue_smul_timeSchur {n : ℕ} (ρ : n.Partition) :
    timePsumPart R ρ =
      ∑ lam : n.Partition, (TauCeti.spechtCharValue lam ρ : R) • timeSchur R lam := by
  have hsym := TauCeti.stablePsumPart_eq_sum_spechtCharValue_smul_stableSchur R ρ
  have hof := congrArg (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n) hsym
  rw [map_sum] at hof
  have hres := congrArg (timeToSymmEquiv R).symm hof
  simpa only [timePsumPart_def, timeSchur_def, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
    using hres

/-- Linear independence of the time-variable Schur basis `(timeSchur R lam)` in degree `n`. -/
theorem linearIndependent_timeSchur (n : ℕ) :
    LinearIndependent R (fun lam : n.Partition ↦ timeSchur R lam) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg lam
  have hsym : ∑ μ : n.Partition, g μ •
      DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n
        (TauCeti.stableSchur R μ) = 0 := by
    have h1 := congrArg (timeToSymmEquiv R) hg
    simpa only [map_sum, map_smul, timeToSymmEquiv_timeSchur, map_zero] using h1
  have hdeg : ∑ μ : n.Partition, g μ • TauCeti.stableSchur R μ = 0 := by
    have h2 := congrArg (fun f : TauCeti.SymmetricFunction R ↦ f n) hsym
    simpa only [DirectSum.sum_apply, DirectSum.smul_apply, DirectSum.of_eq_same,
      DirectSum.zero_apply] using h2
  exact Fintype.linearIndependent_iff.mp (TauCeti.stableSchurBasis R n).linearIndependent g
    (by simpa only [TauCeti.stableSchurBasis_apply] using hdeg) lam

private lemma isWeightedHomogeneous_scaleTimeEquiv {n : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val n) :
    (scaleTimeEquiv R p).IsWeightedHomogeneous PNat.val n := by
  rw [scaleTimeEquiv_apply]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hwt : Finsupp.weight PNat.val s = n := hp (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  simp_rw [map_pow]
  have hc : (algebraMap R (MvPolynomial ℕ+ R) (p.coeff s)).IsWeightedHomogeneous PNat.val 0 :=
    MvPolynomial.isWeightedHomogeneous_C _ _
  have hprod : (s.prod fun k e ↦
      (MvPolynomial.aeval (R := R) fun j : ℕ+ ↦
        algebraMap ℚ R ((j : ℕ) : ℚ)⁻¹ • (MvPolynomial.X j : MvPolynomial ℕ+ R))
        (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ e).IsWeightedHomogeneous PNat.val n := by
    rw [← hwt, Finsupp.weight_apply, Finsupp.sum]
    refine MvPolynomial.IsWeightedHomogeneous.prod (R := R) s.support
      (fun k ↦ (MvPolynomial.aeval (R := R) fun j : ℕ+ ↦
        algebraMap ℚ R ((j : ℕ) : ℚ)⁻¹ • (MvPolynomial.X j : MvPolynomial ℕ+ R))
          (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ s k)
      (fun k ↦ s k * (k : ℕ)) (w := PNat.val) fun k _ ↦ ?_
    rw [MvPolynomial.aeval_X, smul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have h1 := (MvPolynomial.isWeightedHomogeneous_C (R := R) (w := PNat.val)
      (algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ ^ s k)).mul
      ((MvPolynomial.isWeightedHomogeneous_X R PNat.val k).pow (s k))
    simpa only [zero_add, smul_eq_mul, mul_comm] using h1
  simpa only [zero_add] using hc.mul hprod

/-- Every weighted-homogeneous polynomial of weight `n` in `R[t]` is uniquely a linear combination
of `timeSchur R lam` for `lam : n.Partition`. -/
theorem eq_sum_timeSchur_of_isWeightedHomogeneous {n : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val n) :
    ∃ c : n.Partition → R, p = ∑ lam : n.Partition, c lam • timeSchur R lam := by
  have hsym : timeToSymmEquiv R p =
      DirectSum.of _ n ((psumAlgHom R (scaleTimeEquiv R p)) n) := by
    rw [timeToSymmEquiv_apply, psumAlgEquiv_apply]
    exact psumAlgHom_of_isWeightedHomogeneous R (isWeightedHomogeneous_scaleTimeEquiv R hp)
  let f : TauCeti.stableSymmetricSubmodule R n := (psumAlgHom R (scaleTimeEquiv R p)) n
  refine ⟨fun lam ↦ (TauCeti.stableSchurBasis R n).repr f lam, ?_⟩
  have hf : f = ∑ lam : n.Partition,
      (TauCeti.stableSchurBasis R n).repr f lam • TauCeti.stableSchur R lam := by
    simpa only [TauCeti.stableSchurBasis_apply] using
      ((TauCeti.stableSchurBasis R n).sum_repr f).symm
  have hof := congrArg
    (DirectSum.lof R ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule R m) n) hf
  rw [map_sum, DirectSum.lof_eq_of] at hof
  simp_rw [map_smul, DirectSum.lof_eq_of] at hof
  have hp_eq := congrArg (timeToSymmEquiv R).symm (hsym.trans hof)
  rw [AlgEquiv.symm_apply_apply] at hp_eq
  refine hp_eq.trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_
  rw [map_smul, ← timeSchur_def]

/-- Projection of `timeSchur R lam` to `d` symmetric variables `Fin d` recovers
`TauCeti.schurPoly (Fin d) R lam`. -/
theorem eval_timeSchur_eq_schurPoly {d n : ℕ} (lam : n.Partition) :
    MvPolynomial.aeval
        (fun k : ℕ+ ↦ algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.psum (Fin d) R k)
        (timeSchur R lam) =
      TauCeti.schurPoly (Fin d) R lam := by
  have hspec := congrArg (specialization R d) (timeToSymmEquiv_timeSchur R lam)
  rw [specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur] at hspec
  rw [← hspec, timeToSymmEquiv_apply, scaleTimeEquiv_apply, psumAlgEquiv_apply,
    specialization_psumAlgHom]
  have hcomp : ((MvPolynomial.aeval fun k : ℕ+ ↦ MvPolynomial.psum (Fin d) R k).comp
      (MvPolynomial.aeval (R := R) fun k : ℕ+ ↦
        algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • (MvPolynomial.X k : MvPolynomial ℕ+ R))) =
      MvPolynomial.aeval fun k : ℕ+ ↦
        algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.psum (Fin d) R k := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    rw [AlgHom.comp_apply, aeval_X, aeval_X, map_smul, aeval_X]
  exact (congrArg (· (timeSchur R lam)) hcomp).symm

/-- Base change of `timeSchur`: mapping coefficients from `ℚ` to `R` sends `timeSchur ℚ lam` to
`timeSchur R lam`. -/
theorem map_algebraMap_timeSchur {n : ℕ} (lam : n.Partition) :
    MvPolynomial.map (algebraMap ℚ R) (timeSchur ℚ lam) = timeSchur R lam := by
  rw [timeSchur_eq_sum_partition, timeSchur_eq_sum_partition, map_sum]
  refine Finset.sum_congr rfl fun ρ _ ↦ ?_
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.map_C,
    map_inv₀, map_natCast, map_intCast]
  congr 1
  rw [timePsumPart_eq_monomial, timePsumPart_eq_monomial, MvPolynomial.aeval_monomial,
    MvPolynomial.aeval_monomial]
  simp only [map_one, one_mul, Finsupp.prod, map_prod, map_pow, smul_eq_C_mul, map_mul,
    MvPolynomial.map_X, map_natCast]

end TimeAlgebra

/-! ### 2. Specializations `s_λ(δ_{k,n})`, `s_λ(1)`, and Eq. (8) -/

section Specializations

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Specialization `f(t)|_{t_k = δ_{k,n}/n}` as an $R$-algebra homomorphism $R[{\bf t}] \to_R R$. -/
def evalDelta (n : ℕ) : MvPolynomial ℕ+ R →ₐ[R] R :=
  MvPolynomial.aeval fun k : ℕ+ ↦ if (k : ℕ) = n then algebraMap ℚ R (n : ℚ)⁻¹ else 0

lemma evalDelta_def (n : ℕ) :
    evalDelta R n =
      MvPolynomial.aeval fun k : ℕ+ ↦ if (k : ℕ) = n then algebraMap ℚ R (n : ℚ)⁻¹ else 0 := by
  rfl

@[simp] theorem evalDelta_X (n : ℕ) (k : ℕ+) :
    evalDelta R n (MvPolynomial.X k) = if (k : ℕ) = n then algebraMap ℚ R (n : ℚ)⁻¹ else 0 :=
  MvPolynomial.aeval_X _ k

@[simp] theorem evalDelta_timePsum (n : ℕ) (k : ℕ+) :
    evalDelta R n (timePsum R k) = if (k : ℕ) = n then 1 else 0 := by
  rw [timePsum_def, map_smul, evalDelta_X, smul_eq_mul]
  split_ifs with hk
  · subst hk
    have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
    rw [show ((k : ℕ) : R) = algebraMap ℚ R ((k : ℕ) : ℚ) by simp, ← map_mul,
      mul_inv_cancel₀ hk0, map_one]
  · simp

theorem evalDelta_timePsumPart {d : ℕ} (n : ℕ) (ρ : d.Partition) :
    evalDelta R n (timePsumPart R ρ) = if ∀ i ∈ ρ.parts, i = n then 1 else 0 := by
  rw [timePsumPart_eq_monomial, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod, map_prod]
  have hterm : ∀ k ∈ (partitionToFinsupp ρ).support,
      evalDelta R n (((k : ℕ) : R) • MvPolynomial.X k) ^ (partitionToFinsupp ρ) k =
        if (k : ℕ) = n then 1 else 0 := fun k hk ↦ by
    rw [← timePsum_def, evalDelta_timePsum]
    split_ifs with hkn
    · exact one_pow _
    · exact zero_pow (Finsupp.mem_support_iff.mp hk)
  have hterm' : ∀ k ∈ (partitionToFinsupp ρ).support,
      evalDelta R n ((((k : ℕ) : R) • MvPolynomial.X k) ^ (partitionToFinsupp ρ) k) =
        if (k : ℕ) = n then 1 else 0 := fun k hk ↦ by
    rw [map_pow]
    exact hterm k hk
  rw [Finset.prod_congr rfl hterm']
  by_cases hall : ∀ i ∈ ρ.parts, i = n
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hall h]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkmem : (k : ℕ) ∈ ρ.parts := Multiset.count_pos.mp
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
    exact ite_eq_left_iff.mpr fun h ↦ absurd (hall (k : ℕ) hkmem) h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hall]
    push Not at hall
    rcases hall with ⟨i, hi, hin⟩
    have hipos : 0 < i := ρ.parts_pos hi
    let k : ℕ+ := Nat.toPNat i hipos
    have hksupp : k ∈ (partitionToFinsupp ρ).support := by
      rw [Finsupp.mem_support_iff, partitionToFinsupp_apply]
      exact (Multiset.count_pos.mpr hi).ne'
    exact Finset.prod_eq_zero hksupp (ite_eq_right_iff.mpr fun h ↦ absurd h hin)

/-- Plancherel specialization: $s_\lambda(\delta_{k,1}) = \dim S^\lambda / |\lambda|!$. -/
theorem evalDelta_one_timeSchur {d : ℕ} (lam : d.Partition) :
    evalDelta R 1 (timeSchur R lam) =
      algebraMap ℚ R ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) /
        (d.factorial : ℚ)) := by
  rw [timeSchur_eq_sum_partition, map_sum]
  have hiff : ∀ ρ : d.Partition, (∀ i ∈ ρ.parts, i = 1) ↔ ρ = TauCeti.Nat.Partition.ones d := by
    intro ρ
    constructor
    · intro h
      have hparts : ρ.parts = Multiset.replicate ρ.parts.card 1 := Multiset.eq_replicate_card.mpr h
      have hcard : ρ.parts.card = d := by
        have hs := congrArg Multiset.sum hparts
        rw [ρ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
        exact hs.symm
      exact Nat.Partition.ext (hparts.trans (by rw [hcard, TauCeti.Nat.Partition.ones_parts]))
    · rintro rfl i hi
      rw [TauCeti.Nat.Partition.ones_parts] at hi
      exact Multiset.eq_of_mem_replicate hi
  have hsingle : ∀ ρ : d.Partition,
      evalDelta R 1 ((algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ *
        (TauCeti.spechtCharValue lam ρ : R)) • timePsumPart R ρ) =
        if ρ = TauCeti.Nat.Partition.ones d then
          algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R)
        else 0 := fun ρ ↦ by
    rw [map_smul, evalDelta_timePsumPart, smul_eq_mul]
    by_cases hρ : ρ = TauCeti.Nat.Partition.ones d
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hρ hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd ((hiff ρ).mpr hρ) hc, mul_one]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hρ,
        ite_eq_right_iff.mpr fun hc ↦ absurd ((hiff ρ).mp hc) hρ, mul_zero]
  rw [Finset.sum_congr rfl fun ρ _ ↦ hsingle ρ, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  have h1parts : (1 : Equiv.Perm (Fin d)).partition.parts =
      (TauCeti.Nat.Partition.ones d).parts := by
    rw [Equiv.Perm.parts_partition, Equiv.Perm.cycleType_one, zero_add,
      Equiv.Perm.support_one, Finset.card_empty, Nat.sub_zero, Fintype.card_fin,
      TauCeti.Nat.Partition.ones_parts]
  have hz : TauCeti.zPart (TauCeti.Nat.Partition.ones d) = d.factorial := by
    rw [TauCeti.zPart_congr h1parts.symm, TauCeti.zPart_partition_one, Fintype.card_fin]
  have hconj : ConjClasses.mk (1 : Equiv.Perm (Fin d)) =
      TauCeti.partitionEquivConjClasses d (TauCeti.Nat.Partition.ones d) := by
    refine (TauCeti.partitionEquivConjClasses d).symm_apply_eq.mp ?_
    exact Nat.Partition.ext ((TauCeti.parts_partitionEquivConjClasses_symm_mk d 1).trans h1parts)
  have hchi : TauCeti.spechtCharValue lam (TauCeti.Nat.Partition.ones d) =
      Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) := by
    rw [TauCeti.spechtCharValue_eq_spechtChar lam _ hconj, TauCeti.spechtChar_one]
  rw [hz, hchi, div_eq_inv_mul, map_mul]
  congr 1
  simp

theorem evalDelta_one_timeSchur_ne_zero [Nontrivial R] {d : ℕ} (lam : d.Partition) :
    evalDelta R 1 (timeSchur R lam) ≠ 0 := by
  rw [evalDelta_one_timeSchur]
  have hq : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) /
      (d.factorial : ℚ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (TauCeti.finrank_spechtModule_pos (R := ℚ) lam).ne')
      (Nat.cast_ne_zero.mpr d.factorial_ne_zero)
  exact (map_ne_zero (algebraMap ℚ R)).mpr hq

/-- Rectangular partition $(n, \dots, n) = (n^m) \vdash n m$ ($n \ge 1$). -/
def replicatePartition (n m : ℕ) (hn : 0 < n) : (n * m).Partition where
  parts := Multiset.replicate m n
  parts_pos hi := (Multiset.eq_of_mem_replicate hi).symm ▸ hn
  parts_sum := by simp [mul_comm]

@[simp] theorem replicatePartition_parts (n m : ℕ) (hn : 0 < n) :
    (replicatePartition n m hn).parts = Multiset.replicate m n := by
  rfl

private lemma zPart_replicatePartition (n m : ℕ) (hn : 0 < n) :
    TauCeti.zPart (replicatePartition n m hn) = n ^ m * m.factorial := by
  have hsub : (replicatePartition n m hn).parts.toFinset ⊆ {n} := fun x hx ↦ by
    rw [Multiset.mem_toFinset, replicatePartition_parts] at hx
    exact Finset.mem_singleton.mpr (Multiset.eq_of_mem_replicate hx)
  rw [TauCeti.zPart_eq_prod_of_subset _ hsub, Finset.prod_singleton, replicatePartition_parts,
    Multiset.count_replicate_self]

private lemma parts_equivCast_partition {a b : ℕ} (h : a = b) (p : a.Partition) :
    (Equiv.cast (congrArg Nat.Partition h) p).parts = p.parts := by
  subst h
  rfl

/-- General specialization $s_\lambda(\delta_{k,n})$ at $t_k = \delta_{k,n}/n$ ($n \ge 1$). -/
theorem evalDelta_timeSchur_eq {n : ℕ} (hn : 0 < n) {d : ℕ} (lam : d.Partition) :
    evalDelta R n (timeSchur R lam) =
      if h : n ∣ d then
        algebraMap ℚ R (n ^ (d / n) * (d / n).factorial : ℚ)⁻¹ *
          (TauCeti.spechtCharValue lam
            (Equiv.cast (congrArg Nat.Partition (Nat.mul_div_cancel' h))
              (replicatePartition n (d / n) hn)) : R)
      else 0 := by
  rw [timeSchur_eq_sum_partition, map_sum]
  split_ifs with h
  · let ρ₀ : d.Partition :=
      Equiv.cast (congrArg Nat.Partition (Nat.mul_div_cancel' h)) (replicatePartition n (d / n) hn)
    have hρ₀_parts : ρ₀.parts = Multiset.replicate (d / n) n := by
      dsimp only [ρ₀]
      rw [parts_equivCast_partition (Nat.mul_div_cancel' h), replicatePartition_parts]
    have hiff : ∀ ρ : d.Partition, (∀ i ∈ ρ.parts, i = n) ↔ ρ = ρ₀ := fun ρ ↦ by
      constructor
      · intro hall
        have hparts : ρ.parts = Multiset.replicate ρ.parts.card n :=
          Multiset.eq_replicate_card.mpr hall
        have hsum := congrArg Multiset.sum hparts
        rw [ρ.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hsum
        have hcard : ρ.parts.card = d / n := by
          have hn0 : n ≠ 0 := hn.ne'
          exact Nat.eq_div_of_mul_eq_right hn0 (by rw [mul_comm]; exact hsum.symm)
        exact Nat.Partition.ext (hparts.trans (by rw [hcard, hρ₀_parts]))
      · rintro rfl i hi
        rw [hρ₀_parts] at hi
        exact Multiset.eq_of_mem_replicate hi
    have hsingle : ∀ ρ : d.Partition,
        evalDelta R n ((algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ *
          (TauCeti.spechtCharValue lam ρ : R)) • timePsumPart R ρ) =
          if ρ = ρ₀ then
            algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R)
          else 0 := fun ρ ↦ by
      rw [map_smul, evalDelta_timePsumPart, smul_eq_mul]
      by_cases hρ : ρ = ρ₀
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hρ hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd ((hiff ρ).mpr hρ) hc, mul_one]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hρ,
          ite_eq_right_iff.mpr fun hc ↦ absurd ((hiff ρ).mp hc) hρ, mul_zero]
    rw [Finset.sum_congr rfl fun ρ _ ↦ hsingle ρ, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hz : TauCeti.zPart ρ₀ = n ^ (d / n) * (d / n).factorial := by
      rw [TauCeti.zPart_congr (hρ₀_parts.trans (replicatePartition_parts n (d / n) hn).symm),
        zPart_replicatePartition]
    rw [hz]
    simp only [Nat.cast_mul, Nat.cast_pow]
    rfl
  · refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    rw [map_smul, evalDelta_timePsumPart, smul_eq_mul]
    split_ifs with hall
    · exfalso
      have hparts : ρ.parts = Multiset.replicate ρ.parts.card n :=
        Multiset.eq_replicate_card.mpr hall
      have hsum := congrArg Multiset.sum hparts
      rw [ρ.parts_sum, Multiset.sum_replicate, smul_eq_mul] at hsum
      exact h ⟨ρ.parts.card, by rw [mul_comm]; exact hsum⟩
    · exact mul_zero _

/-- Cauchy specialization at `t_k = δ_{k,n}/n`:
$\sum_{\lambda \vdash nm} s_\lambda(\delta_{k,n}) s_\lambda({\bf t}) = t_n^m / m!$. -/
theorem sum_evalDelta_smul_timeSchur {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∑ lam : (n * m).Partition,
        evalDelta R n (timeSchur R lam) • timeSchur R lam =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ • MvPolynomial.X (Nat.toPNat n hn) ^ m := by
  let ρ : (n * m).Partition := replicatePartition n m hn
  have hsingle : ∀ lam : (n * m).Partition,
      evalDelta R n (timeSchur R lam) =
        algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R) :=
    fun lam ↦ by
      rw [evalDelta_timeSchur_eq R hn lam]
      split_ifs with hdiv'
      · rw [zPart_replicatePartition]
        have hdiv : n * m / n = m := Nat.mul_div_cancel_left m hn
        have hcast : Equiv.cast (congrArg Nat.Partition (Nat.mul_div_cancel' hdiv'))
            (replicatePartition n (n * m / n) hn) = ρ :=
          Nat.Partition.ext (by
            rw [parts_equivCast_partition (Nat.mul_div_cancel' hdiv'),
              replicatePartition_parts, hdiv, replicatePartition_parts])
        rw [hcast, hdiv]
        simp only [Nat.cast_mul, Nat.cast_pow]
      · exact absurd ⟨m, rfl⟩ hdiv'
  simp_rw [hsingle, timeSchur_eq_sum_partition, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ μ : (n * m).Partition,
      (∑ lam : (n * m).Partition,
        ((algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R)) *
          (algebraMap ℚ R (TauCeti.zPart μ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam μ : R))) •
          timePsumPart R μ) =
        if ρ = μ then algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ • timePsumPart R ρ else 0 :=
    fun μ ↦ by
      rw [← Finset.sum_smul]
      have hcol : ∑ lam : (n * m).Partition,
          (TauCeti.spechtCharValue lam ρ : R) * (TauCeti.spechtCharValue lam μ : R) =
          if ρ = μ then (TauCeti.zPart ρ : R) else 0 := by
        have hz := congrArg (Int.cast (R := R))
          (TauCeti.symmetricCharacterTable_column_orthogonality ρ μ)
        simp only [TauCeti.symmetricCharacterTable_apply, Int.cast_sum, Int.cast_mul] at hz
        rw [hz]
        split_ifs <;> simp
      have hsum : ∑ lam : (n * m).Partition,
          (algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam ρ : R)) *
            (algebraMap ℚ R (TauCeti.zPart μ : ℚ)⁻¹ * (TauCeti.spechtCharValue lam μ : R)) =
          algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * algebraMap ℚ R (TauCeti.zPart μ : ℚ)⁻¹ *
            ∑ lam : (n * m).Partition,
              (TauCeti.spechtCharValue lam ρ : R) * (TauCeti.spechtCharValue lam μ : R) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ ↦ by ring
      rw [hsum, hcol]
      split_ifs with hρμ
      · subst hρμ
        have hz0 : (TauCeti.zPart ρ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (TauCeti.zPart_pos ρ).ne'
        have h1 : algebraMap ℚ R (TauCeti.zPart ρ : ℚ)⁻¹ * (TauCeti.zPart ρ : R) = 1 := by
          rw [show (TauCeti.zPart ρ : R) = algebraMap ℚ R (TauCeti.zPart ρ : ℚ) by simp,
            ← map_mul, inv_mul_cancel₀ hz0, map_one]
        rw [mul_assoc, h1, mul_one]
      · simp
  rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rw [zPart_replicatePartition, timePsumPart_eq_monomial, MvPolynomial.aeval_monomial,
    map_one, one_mul]
  have hpart : partitionToFinsupp ρ = Finsupp.single (Nat.toPNat n hn) m := by
    ext k
    rw [partitionToFinsupp_apply, replicatePartition_parts, Multiset.count_replicate,
      Finsupp.single_apply]
    split_ifs with hk1 hk2 hk2
    · rfl
    · exact absurd (PNat.coe_injective (show (Nat.toPNat n hn : ℕ) = (k : ℕ) from hk1)) hk2
    · exact absurd (show n = (k : ℕ) from congrArg PNat.val hk2) hk1
    · rfl
  rw [hpart, Finsupp.prod_single_index (by simp), smul_pow, smul_smul]
  have hnp : ((n : R) ^ m) * algebraMap ℚ R (n ^ m * m.factorial : ℚ)⁻¹ =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ := by
    have hn0 : ((n : ℕ) : ℚ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hn.ne')
    have hm0 : ((m.factorial : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    rw [show (n : R) ^ m = algebraMap ℚ R ((n : ℚ) ^ m) by simp, ← map_mul]
    congr 1
    field_simp [hn0, hm0]
  rw [show (Nat.toPNat n hn : ℕ) = n by rfl]
  rw [show ((n ^ m * m.factorial : ℕ) : ℚ) = (n : ℚ) ^ m * (m.factorial : ℚ) by
    push_cast; rfl, mul_comm _ ((n : R) ^ m), hnp]

/-- Specialization `f(t)|_{t_k = N/k}` as an $R$-algebra homomorphism $R[{\bf t}] \to_R R$. -/
def evalOnes (N : R) : MvPolynomial ℕ+ R →ₐ[R] R :=
  MvPolynomial.aeval fun k : ℕ+ ↦ N * algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹

lemma evalOnes_def (N : R) :
    evalOnes R N = MvPolynomial.aeval fun k : ℕ+ ↦ N * algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ := by
  rfl

@[simp] theorem evalOnes_X (N : R) (k : ℕ+) :
    evalOnes R N (MvPolynomial.X k) = N * algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ :=
  MvPolynomial.aeval_X _ k

@[simp] theorem evalOnes_timePsum (N : R) (k : ℕ+) :
    evalOnes R N (timePsum R k) = N := by
  rw [timePsum_def, map_smul, evalOnes_X, smul_eq_mul]
  have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  rw [mul_left_comm, show ((k : ℕ) : R) = algebraMap ℚ R ((k : ℕ) : ℚ) by simp, ← map_mul,
    mul_inv_cancel₀ hk0, map_one, mul_one]

/-- Natural-number evaluation of `evalOnes` on `timeSchur` equals `s_λ(1, ..., 1)` in `n`
variables. -/
theorem evalOnes_natCast_timeSchur (n : ℕ) {d : ℕ} (lam : d.Partition) :
    evalOnes R (n : R) (timeSchur R lam) =
      MvPolynomial.eval (1 : Fin n → R) (TauCeti.schurPoly (Fin n) R lam) := by
  rw [← eval_timeSchur_eq_schurPoly (d := n) R lam]
  have hhom : (MvPolynomial.aeval (1 : Fin n → R)).comp
      (MvPolynomial.aeval fun k : ℕ+ ↦
        algebraMap ℚ R ((k : ℕ) : ℚ)⁻¹ • MvPolynomial.psum (Fin n) R k) =
      evalOnes R (n : R) := by
    refine MvPolynomial.algHom_ext fun k ↦ ?_
    have hpsum : MvPolynomial.aeval (1 : Fin n → R) (MvPolynomial.psum (Fin n) R k) = (n : R) := by
      simp [MvPolynomial.psum]
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, evalOnes_X, map_smul, hpsum, smul_eq_mul,
      mul_comm]
  rw [← MvPolynomial.coe_aeval_eq_eval]
  exact (congrArg (· (timeSchur R lam)) hhom).symm

/-- All-ones specialization of `timeSchur R lam` at $t_k = N/k$ for arbitrary $N \in R$:
$s_\lambda({\bf 1}) = \frac{\dim S^\lambda}{|\lambda|!} \prod_{(i,j)\in\lambda}(N + j - i)$. -/
theorem evalOnes_timeSchur_eq_mul {m : ℕ} (lam : m.Partition) (N : R) :
    evalOnes R N (timeSchur R lam) =
      algebraMap ℚ R ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) /
          (m.factorial : ℚ)) *
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) := by
  let P : Polynomial ℚ :=
    MvPolynomial.aeval (fun k : ℕ+ ↦ Polynomial.C ((k : ℕ) : ℚ)⁻¹ * Polynomial.X)
      (timeSchur ℚ lam)
  let Q : Polynomial ℚ :=
    Polynomial.C ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) /
        (m.factorial : ℚ)) *
      ∏ c ∈ (ofPartition lam).cells, (Polynomial.X + Polynomial.C ((c.2 : ℚ) - (c.1 : ℚ)))
  have hPQ_nat : ∀ n : ℕ, Polynomial.eval (n : ℚ) P = Polynomial.eval (n : ℚ) Q := fun n ↦ by
    have h1 : Polynomial.eval (n : ℚ) P = evalOnes ℚ (n : ℚ) (timeSchur ℚ lam) := by
      dsimp only [P]
      rw [← Polynomial.coe_aeval_eq_eval]
      have hhom : (Polynomial.aeval (n : ℚ)).comp
          (MvPolynomial.aeval (fun k : ℕ+ ↦ Polynomial.C ((k : ℕ) : ℚ)⁻¹ * Polynomial.X)) =
          evalOnes ℚ (n : ℚ) := by
        refine MvPolynomial.algHom_ext fun k ↦ ?_
        rw [AlgHom.comp_apply, MvPolynomial.aeval_X, evalOnes_X, map_mul, Polynomial.aeval_C,
          Polynomial.aeval_X, mul_comm]
      exact congrArg (· (timeSchur ℚ lam)) hhom
    have h2 : Polynomial.eval (n : ℚ) Q =
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) / (m.factorial : ℚ)) *
          YoungDiagram.diagramRisingFactorial (n : ℚ) (ofPartition lam) := by
      dsimp only [Q]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_X, YoungDiagram.diagramRisingFactorial_def]
      congr 1
      refine Finset.prod_congr rfl fun c _ ↦ by ring
    rw [h1, h2, evalOnes_natCast_timeSchur]
    exact YoungDiagram.eval_one_diagramSchurPoly_eq_finrank_mul_diagramRisingFactorial lam
  have hinf : Set.Infinite {x : ℚ | Polynomial.eval x P = Polynomial.eval x Q} := by
    refine Set.Infinite.mono (fun x hx ↦ ?_) (Set.infinite_range_of_injective Nat.cast_injective)
    rcases hx with ⟨n, rfl⟩
    exact hPQ_nat n
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q hinf
  have hR := congrArg (Polynomial.aeval N : Polynomial ℚ →ₐ[ℚ] R) hPQ
  have hL : Polynomial.aeval N P = evalOnes R N (timeSchur R lam) := by
    dsimp only [P]
    rw [← map_algebraMap_timeSchur R lam]
    have hhom : ((Polynomial.aeval N).toRingHom.comp
        ((MvPolynomial.aeval (fun k : ℕ+ ↦
          Polynomial.C ((k : ℕ) : ℚ)⁻¹ * Polynomial.X)).toRingHom)) =
        ((evalOnes R N).toRingHom.comp (MvPolynomial.map (algebraMap ℚ R))) := by
      refine MvPolynomial.ringHom_ext (fun q ↦ ?_) (fun k ↦ ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          evalOnes_def, MvPolynomial.map_C, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          MvPolynomial.map_X, evalOnes_X]
        rw [mul_comm]
    exact RingHom.congr_fun hhom (timeSchur ℚ lam)
  have hRR : Polynomial.aeval N Q =
      algebraMap ℚ R ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) lam) : ℚ) /
          (m.factorial : ℚ)) *
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) := by
    dsimp only [Q]
    simp only [map_mul, Polynomial.aeval_C, map_prod, map_add, map_sub, Polynomial.aeval_X,
      map_natCast, YoungDiagram.diagramRisingFactorial_def]
    congr 1
    refine Finset.prod_congr rfl fun c _ ↦ by ring
  rw [← hL, ← hRR, hR]

theorem evalOnes_timeSchur_eq_evalDelta_one_mul {m : ℕ} (lam : m.Partition) (N : R) :
    evalOnes R N (timeSchur R lam) =
      evalDelta R 1 (timeSchur R lam) *
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) := by
  rw [evalOnes_timeSchur_eq_mul, evalDelta_one_timeSchur]

/-- **Eq. (8)** of `MM.tex`: $s_\lambda({\bf 1}) / s_\lambda(\delta_{k,1}) =
\prod_{(i,j)\in\lambda}(N + j - i)$ over any characteristic-zero field `R`. -/
theorem evalOnes_div_evalDelta_one {K : Type*} [Field K] [CharZero K] {m : ℕ} (lam : m.Partition)
    (N : K) :
    evalOnes K N (timeSchur K lam) / evalDelta K 1 (timeSchur K lam) =
      YoungDiagram.diagramRisingFactorial N (ofPartition lam) := by
  rw [evalOnes_timeSchur_eq_evalDelta_one_mul, mul_div_cancel_left₀ _
    (evalDelta_one_timeSchur_ne_zero K lam)]

end Specializations

/-! ### 3. Formal power series, `Z(t, s)` (Eq. (9)), and specialization Eq. (10) -/

section PowerSeries

/-- Formal power series ring $R\llbracket t_1, t_2, \dots\rrbracket$ in one infinite family of
time variables. -/
abbrev TimeSeries (R : Type*) := MvPowerSeries ℕ+ R

/-- Formal power series ring $R\llbracket {\bf t}, {\bf s}\rrbracket$ in two infinite families of
time variables. -/
abbrev TwoTimeSeries (R : Type*) := MvPowerSeries (ℕ+ ⊕ ℕ+) R

/-- Left restriction of a two-time multi-index `α : ℕ+ ⊕ ℕ+ →₀ ℕ` to the `t`-variables. -/
def leftIndex (α : ℕ+ ⊕ ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  α.comapDomain Sum.inl Sum.inl_injective.injOn

/-- Right restriction of a two-time multi-index `α : ℕ+ ⊕ ℕ+ →₀ ℕ` to the `s`-variables. -/
def rightIndex (α : ℕ+ ⊕ ℕ+ →₀ ℕ) : ℕ+ →₀ ℕ :=
  α.comapDomain Sum.inr Sum.inr_injective.injOn

@[simp] lemma leftIndex_apply (α : ℕ+ ⊕ ℕ+ →₀ ℕ) (k : ℕ+) :
    leftIndex α k = α (Sum.inl k) := by
  rfl

@[simp] lemma rightIndex_apply (α : ℕ+ ⊕ ℕ+ →₀ ℕ) (k : ℕ+) :
    rightIndex α k = α (Sum.inr k) := by
  rfl

variable (R : Type*) [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma coeff_rename_inl_mul_rename_inr (p q : MvPolynomial ℕ+ R)
    (α : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q).coeff α =
      p.coeff (leftIndex α) * q.coeff (rightIndex α) := by
  classical
  have hind : ∀ p' : MvPolynomial ℕ+ R,
      (MvPolynomial.rename Sum.inl p' * MvPolynomial.rename Sum.inr q).coeff α =
        p'.coeff (leftIndex α) * q.coeff (rightIndex α) := by
    intro p'
    induction p' using MvPolynomial.induction_on' with
    | add a b ha hb =>
      rw [map_add, add_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, add_mul]
      exact congrArg₂ (· + ·) ha hb
    | monomial u a =>
      induction q using MvPolynomial.induction_on' with
      | add c d hc hd =>
        rw [map_add, mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, mul_add]
        exact congrArg₂ (· + ·) hc hd
      | monomial v b =>
        simp only [rename_monomial, MvPolynomial.monomial_mul_monomial, coeff_monomial]
        have hcomb : Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain Sum.inr v = α ↔
            u = leftIndex α ∧ v = rightIndex α := by
          constructor
          · intro h
            constructor <;> ext k
            · have hk := DFunLike.congr_fun h (Sum.inl k)
              simpa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
                Finsupp.mapDomain_of_notMem_range] using hk
            · have hk := DFunLike.congr_fun h (Sum.inr k)
              simpa [Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
                Finsupp.mapDomain_of_notMem_range] using hk
          · rintro ⟨hu, hv⟩
            ext x
            rcases x with k | k
            · simp [hu, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
                Finsupp.mapDomain_of_notMem_range]
            · simp [hv, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
                Finsupp.mapDomain_of_notMem_range]
        by_cases h : Finsupp.mapDomain Sum.inl u + Finsupp.mapDomain Sum.inr v = α
        · obtain ⟨rfl, rfl⟩ := hcomb.mp h
          simp [h]
        · have hnot : ¬ (u = leftIndex α ∧ v = rightIndex α) := mt hcomb.mpr h
          rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h]
          by_cases hu : u = leftIndex α
          · have hv : v ≠ rightIndex α := fun h' ↦ hnot ⟨hu, h'⟩
            simp [hv]
          · simp [hu]
  exact hind p

private lemma weight_eq_of_coeff_timeSchur_ne_zero {n : ℕ} {lam : n.Partition}
    {β : ℕ+ →₀ ℕ} (h : (timeSchur R lam).coeff β ≠ 0) :
    Finsupp.weight PNat.val β = n := by
  have hhom := isWeightedHomogeneous_timeSchur R lam
  exact hhom h

/-- Formal power series built from a degree-indexed Schur expansion
$\sum_{n \ge 0} \sum_{\lambda \vdash n} c_\lambda s_\lambda({\bf t})
\in R\llbracket {\bf t}\rrbracket$. -/
def timeSchurSeries (c : ∀ {n : ℕ}, n.Partition → R) : TimeSeries R :=
  fun α ↦ ∑ lam : (Finsupp.weight PNat.val α).Partition, c lam * (timeSchur R lam).coeff α

@[simp] lemma coeff_timeSchurSeries (c : ∀ {n : ℕ}, n.Partition → R) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (timeSchurSeries R c) =
      ∑ lam : (Finsupp.weight PNat.val α).Partition, c lam * (timeSchur R lam).coeff α := by
  rfl

/-- Partition function $Z_{-n}({\bf t}) = \sum_\lambda
\frac{s_\lambda({\bf 1})}{s_\lambda(\delta_{k,1})} s_\lambda(\delta_{k,n}) s_\lambda({\bf t})$
(Eqs. (6)–(7) of `MM.tex`). -/
def zPartFun (N : R) (n : ℕ) : TimeSeries R :=
  timeSchurSeries R fun {_} lam ↦
    YoungDiagram.diagramRisingFactorial N (ofPartition lam) * evalDelta R n (timeSchur R lam)

@[simp] lemma coeff_zPartFun (N : R) (n : ℕ) (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (zPartFun R N n) =
      ∑ lam : (Finsupp.weight PNat.val α).Partition,
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          evalDelta R n (timeSchur R lam) * (timeSchur R lam).coeff α := by
  simp [zPartFun, coeff_timeSchurSeries]

/-- Two-component hypergeometric tau-function (Eq. (9) of `MM.tex`):
$Z({\bf t}, {\bf s}) = \sum_\lambda \frac{s_\lambda({\bf 1})}{s_\lambda(\delta_{k,1})}
s_\lambda({\bf s}) s_\lambda({\bf t}) \in R\llbracket {\bf t}, {\bf s}\rrbracket$. -/
def zTwoComponent (N : R) : TwoTimeSeries R :=
  fun α ↦
    if Finsupp.weight PNat.val (leftIndex α) = Finsupp.weight PNat.val (rightIndex α) then
      ∑ lam : (Finsupp.weight PNat.val (leftIndex α)).Partition,
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
          (timeSchur R lam).coeff (leftIndex α) * (timeSchur R lam).coeff (rightIndex α)
    else 0

@[simp] lemma coeff_zTwoComponent (N : R) (α : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (zTwoComponent R N) =
      if Finsupp.weight PNat.val (leftIndex α) = Finsupp.weight PNat.val (rightIndex α) then
        ∑ lam : (Finsupp.weight PNat.val (leftIndex α)).Partition,
          YoungDiagram.diagramRisingFactorial N (ofPartition lam) *
            (timeSchur R lam).coeff (leftIndex α) * (timeSchur R lam).coeff (rightIndex α)
      else 0 := by
  rfl

/-- Degree-`d` homogeneous bidegree part of `zTwoComponent R N` in `MvPolynomial (ℕ+ ⊕ ℕ+) R`. -/
def zTwoComponentDeg (N : R) (d : ℕ) : MvPolynomial (ℕ+ ⊕ ℕ+) R :=
  ∑ lam : d.Partition,
    YoungDiagram.diagramRisingFactorial N (ofPartition lam) •
      (MvPolynomial.rename Sum.inl (timeSchur R lam) *
        MvPolynomial.rename Sum.inr (timeSchur R lam))

theorem zTwoComponentDeg_def (N : R) (d : ℕ) :
    zTwoComponentDeg R N d =
      ∑ lam : d.Partition,
        YoungDiagram.diagramRisingFactorial N (ofPartition lam) •
          (MvPolynomial.rename Sum.inl (timeSchur R lam) *
            MvPolynomial.rename Sum.inr (timeSchur R lam)) := by
  rfl

theorem coeff_zTwoComponent_eq_zTwoComponentDeg (N : R) (α : ℕ+ ⊕ ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (zTwoComponent R N) =
      if Finsupp.weight PNat.val (leftIndex α) = Finsupp.weight PNat.val (rightIndex α) then
        (zTwoComponentDeg R N (Finsupp.weight PNat.val (leftIndex α))).coeff α
      else 0 := by
  rw [coeff_zTwoComponent]
  split_ifs with h
  · rw [zTwoComponentDeg, coeff_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [coeff_smul, coeff_rename_inl_mul_rename_inr, smul_eq_mul, mul_assoc]
  · rfl

/-- Specialization of a diagonal-weighted two-time series $F({\bf t}, {\bf s})$ at
$s_k = \delta_{k,n}/n$ ($n \ge 1$): for each $t$-monomial $\alpha$ of weight $d$, only the
unique $s$-monomial $s_n^m$ with $n m = d$ contributes. -/
def evalRightDelta (n : ℕ) (hn : 0 < n) (F : TwoTimeSeries R) : TimeSeries R :=
  fun α ↦
    if n ∣ Finsupp.weight PNat.val α then
      algebraMap ℚ R (n : ℚ)⁻¹ ^ (Finsupp.weight PNat.val α / n) *
        MvPowerSeries.coeff
          (Finsupp.mapDomain Sum.inl α +
            Finsupp.mapDomain Sum.inr
              (Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val α / n)))
          F
    else 0

@[simp] lemma coeff_evalRightDelta (n : ℕ) (hn : 0 < n) (F : TwoTimeSeries R)
    (α : ℕ+ →₀ ℕ) :
    MvPowerSeries.coeff α (evalRightDelta R n hn F) =
      if n ∣ Finsupp.weight PNat.val α then
        algebraMap ℚ R (n : ℚ)⁻¹ ^ (Finsupp.weight PNat.val α / n) *
          MvPowerSeries.coeff
            (Finsupp.mapDomain Sum.inl α +
              Finsupp.mapDomain Sum.inr
                (Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val α / n)))
            F
      else 0 := by
  rfl

private lemma leftIndex_combine (α β : ℕ+ →₀ ℕ) :
    leftIndex (Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β) = α := by
  ext k
  simp [leftIndex_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range]

private lemma rightIndex_combine (α β : ℕ+ →₀ ℕ) :
    rightIndex (Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β) = β := by
  ext k
  simp [rightIndex_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
    Finsupp.mapDomain_of_notMem_range]

private lemma evalDelta_coeff_sum {d n : ℕ} (hn : 0 < n) (p : MvPolynomial ℕ+ R)
    (hp : p.IsWeightedHomogeneous PNat.val d) :
    evalDelta R n p =
      if n ∣ d then
        algebraMap ℚ R (n : ℚ)⁻¹ ^ (d / n) * p.coeff (Finsupp.single (Nat.toPNat n hn) (d / n))
      else 0 := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  have hterm : ∀ β ∈ p.support,
      evalDelta R n (MvPolynomial.monomial β (p.coeff β)) =
        if β = Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val β / n) ∧
            n ∣ Finsupp.weight PNat.val β
        then algebraMap ℚ R (n : ℚ)⁻¹ ^ (Finsupp.weight PNat.val β / n) * p.coeff β else 0 := by
    intro β hβ
    rw [MvPolynomial.monomial_eq, map_mul, evalDelta_def, MvPolynomial.aeval_C, ← evalDelta_def,
      map_finsuppProd, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one]
    simp_rw [map_pow]
    by_cases honly : ∀ k ∈ β.support, k = Nat.toPNat n hn
    · have hβ_single : β = Finsupp.single (Nat.toPNat n hn) (β (Nat.toPNat n hn)) := by
        ext k
        by_cases hk : k = Nat.toPNat n hn
        · subst hk; simp
        · rw [Finsupp.single_eq_of_ne hk]
          exact Finsupp.notMem_support_iff.mp fun hc ↦ hk (honly k hc)
      have hwt_val : Finsupp.weight PNat.val β = n * β (Nat.toPNat n hn) := by
        conv_lhs => rw [hβ_single]
        rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, mul_comm]
        rfl
      have hdiv : n ∣ Finsupp.weight PNat.val β := ⟨β (Nat.toPNat n hn), hwt_val⟩
      have hq : Finsupp.weight PNat.val β / n = β (Nat.toPNat n hn) := by
        rw [hwt_val, Nat.mul_div_cancel_left _ hn]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨by rw [hq]; exact hβ_single, hdiv⟩ hc, hq]
      conv_lhs => rw [hβ_single]
      rw [Finsupp.prod_single_index (by simp)]
      simp only [evalDelta_X]
      rw [show (Nat.toPNat n hn : ℕ) = n from rfl, ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
      rw [← hβ_single]
      ring
    · push Not at honly
      rcases honly with ⟨k, hk, hkn⟩
      have hk0 : (k : ℕ) ≠ n := fun heq ↦ hkn (PNat.coe_injective heq)
      have hprod0 : (β.prod fun x e ↦ evalDelta R n (MvPolynomial.X x) ^ e) = 0 :=
        Finset.prod_eq_zero hk (by simp [hk0, zero_pow (Finsupp.mem_support_iff.mp hk)])
      rw [hprod0, mul_zero, ite_eq_right_iff.mpr]
      rintro ⟨hβs, _⟩
      have : k ∈ (Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val β / n)).support := by
        rwa [← hβs]
      exact absurd (Finset.mem_singleton.mp (Finsupp.support_single_subset this)) hkn
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hd
  · have hsum_eq :
        (∑ β ∈ p.support,
          if β = Finsupp.single (Nat.toPNat n hn) (Finsupp.weight PNat.val β / n) ∧
              n ∣ Finsupp.weight PNat.val β
          then algebraMap ℚ R (n : ℚ)⁻¹ ^ (Finsupp.weight PNat.val β / n) * p.coeff β
          else 0) =
          ∑ β ∈ p.support,
            if β = Finsupp.single (Nat.toPNat n hn) (d / n) then
              algebraMap ℚ R (n : ℚ)⁻¹ ^ (d / n) * p.coeff β
            else 0 := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hwt : Finsupp.weight PNat.val β = d := hp (MvPolynomial.mem_support_iff.mp hβ)
      rw [hwt]
      simp [hd]
    rw [hsum_eq]
    by_cases hs : Finsupp.single (Nat.toPNat n hn) (d / n) ∈ p.support
    · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hc ↦ absurd hs hc]
    · rw [Finset.sum_ite_eq', ite_eq_right_iff.mpr fun hc ↦ absurd hc hs,
        Finsupp.notMem_support_iff.mp hs, mul_zero]
  · refine Finset.sum_eq_zero fun β hβ ↦ ?_
    have hwt : Finsupp.weight PNat.val β = d := hp (MvPolynomial.mem_support_iff.mp hβ)
    simp [hwt, hd]

/-- **Eq. (10)** of `MM.tex`: specializing the two-component tau-function $Z({\bf t}, {\bf s})$ at
$s_k = \delta_{k,n}/n$ ($n \ge 1$) yields $Z_{-n}({\bf t})$. -/
theorem evalRightDelta_zTwoComponent (N : R) {n : ℕ} (hn : 0 < n) :
    evalRightDelta R n hn (zTwoComponent R N) = zPartFun R N n := by
  ext α
  rw [coeff_evalRightDelta, coeff_zPartFun]
  set d := Finsupp.weight PNat.val α
  have hwt_single (m : ℕ) :
      Finsupp.weight PNat.val (Finsupp.single (Nat.toPNat n hn) m) = n * m := by
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), smul_eq_mul, mul_comm]
    rfl
  split_ifs with hd
  · rw [coeff_zTwoComponent, leftIndex_combine, rightIndex_combine, hwt_single,
      Nat.mul_div_cancel' hd, ite_eq_left_iff.mpr (fun hc ↦ absurd rfl hc), Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [evalDelta_coeff_sum R hn (timeSchur R lam) (isWeightedHomogeneous_timeSchur R lam),
      ite_eq_left_iff.mpr (fun hc ↦ absurd hd hc)]
    ring
  · symm
    refine Finset.sum_eq_zero fun lam _ ↦ ?_
    rw [evalDelta_coeff_sum R hn (timeSchur R lam) (isWeightedHomogeneous_timeSchur R lam),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc hd), mul_zero, zero_mul]

end PowerSeries

end Papers.arxiv_2212_10952
