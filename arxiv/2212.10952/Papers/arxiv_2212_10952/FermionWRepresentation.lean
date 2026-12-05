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

public import PaperLib.AlgebraicGeometry.Enumerative.SchubertDegree
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import PaperLib.RingTheory.LaurentSeries.SatoGrassmannian.FermionFock
public import Papers.arxiv_2212_10952.CutJoinEigenvalue

import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.MurnaghanNakayama

/-!
# Fermionic W-Representation, Operator Actions on Schur Functions, and W-Expansions

Establishes:
1. The action of $\widehat{E}_1$ (Eq. (2)) on Schur polynomials `timeSchur R lam`:
   $\widehat{E}_1(s_\lambda({\bf t})) = \sum_{\mu \triangleright \lambda}
   (N + c(\mu) - c(\lambda)) s_\mu({\bf t})$ using $\widehat{E}_1 = [\widehat{W}_0, t_1]$
   and the unit-step Pieri rule.
2. The canonical boson-fermion $R$-linear map `bosonToFermion` from `MvPolynomial ℕ+ R` into
   `LaurentSeries.FermionFock R` sending $s_\lambda({\bf t}) \mapsto \lvert \lambda \rangle$,
   with left inverse `fermionChargeZeroToBoson`, intertwining `timePsumMul k` with
   `fermJ R (-k)` via Murnaghan--Nakayama (`TauCeti.psum_mul_schurPoly`) and
   `LaurentSeries.fermJ_neg_mayaOfYoungDiagram`, and intertwining $k \partial/\partial t_k$ with
   `fermJ R k` via the Heisenberg algebra.
3. The $\mathfrak{gl}(\infty)$ fermion operators `fermWZero` (via `LaurentSeries.fermNormalPair`),
   `fermEOne`, and `fermWNeg`, intertwining with `wZero`, `eOne`, and `wNeg` under
   `bosonToFermion`.

## Main declarations

* `Papers.arxiv_2212_10952.eOne_timeSchur`: action of $\widehat{E}_1$ on `timeSchur R lam`.
* `Papers.arxiv_2212_10952.bosonToFermion`,
  `Papers.arxiv_2212_10952.fermionChargeZeroToBoson`: canonical boson-fermion correspondence.
* `Papers.arxiv_2212_10952.fermJ_neg_bosonToFermion`,
  `Papers.arxiv_2212_10952.fermJ_pos_bosonToFermion`,
  `Papers.arxiv_2212_10952.fermJ_zero_bosonToFermion`: Heisenberg current intertwining.
* `Papers.arxiv_2212_10952.fermWZero`, `Papers.arxiv_2212_10952.fermWZero_single`,
  `Papers.arxiv_2212_10952.fermWZero_single_mayaOfYoungDiagram`,
  `Papers.arxiv_2212_10952.fermEOne`, `Papers.arxiv_2212_10952.fermWNeg`:
  $\mathfrak{gl}(\infty)$ fermion operators and intertwining with `wZero`, `eOne`, `wNeg`.

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 2: Eqs. (1)–(5) and the
$\mathfrak{gl}(\infty)$ remark after Eq. (5).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open DirectSum Finset LaurentSeries MvPolynomial TauCeti TauCeti.SymmetricFunction
open YoungDiagram (ofPartition)

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Basis utilities and action of $\widehat{E}_1$ on `timeSchur` -/

section EOneAction

variable (R : Type*) [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma stableHsymm_one_eq_stablePsum_one :
    stableHsymm R 1 = stablePsum R (by decide : (1 : ℕ) ≠ 0) :=
  stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
    rw [coe_stableSymmetricProj_stableHsymm, coe_stableSymmetricProj_stablePsum,
      MvPolynomial.hsymm_one, MvPolynomial.psum_one]

/-- Multiplying `timeSchur R lam` by `t_1` expands over all partitions `μ ⊢ d + 1` interlaced by
`lam` (adding one cell). -/
theorem timeMul_one_timeSchur {d : ℕ} (lam : d.Partition) :
    timeMul R 1 (timeSchur R lam) =
      ∑ μ ∈ {μ : (d + 1).Partition | (ofPartition μ).InterlacedBy (ofPartition lam)},
        timeSchur R μ := by
  rw [timeMul_apply]
  refine (timeToSymmEquiv R).injective ?_
  rw [map_mul, map_sum, timeToSymmEquiv_X]
  simp only [PNat.one_coe, Nat.cast_one, inv_one, map_one, one_smul, timeToSymmEquiv_timeSchur,
    ← stableHsymm_one_eq_stablePsum_one]
  have hp := TauCeti.SymmetricFunction.of_stableHsymm_mul_of_stableSchur (R := R) 1 lam
  refine hp.trans ?_
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext μ
  simp

theorem contentSum_sub_of_interlaced {d : ℕ} {μ : (d + 1).Partition} {lam : d.Partition}
    (h : (ofPartition μ).InterlacedBy (ofPartition lam)) :
    ∃ c, (ofPartition μ).IsCorner c ∧ (ofPartition μ).erase c = ofPartition lam ∧
      (ofPartition μ).contentSum - (ofPartition lam).contentSum = YoungDiagram.cellContent c := by
  have hcard : (ofPartition μ).card = (ofPartition lam).card + 1 := by
    simp only [YoungDiagram.card_ofPartition]
  obtain ⟨c, hc, herase⟩ := YoungDiagram.card_eq_succ_and_interlacedBy_iff.mp ⟨hcard, h⟩
  refine ⟨c, hc, herase, ?_⟩
  rw [YoungDiagram.contentSum_def, YoungDiagram.contentSum_def, ← herase, hc.cells_erase,
    ← Finset.add_sum_erase _ YoungDiagram.cellContent hc.mem]
  ring

omit [Algebra ℚ R] in
private lemma wZero_eig_sub_of_interlaced {d : ℕ} {μ : (d + 1).Partition} {lam : d.Partition}
    (_ : (ofPartition μ).InterlacedBy (ofPartition lam)) (N : R) :
    ((((ofPartition μ).contentSum : ℤ) : R) + N * ((d + 1 : ℕ) : R)) -
        ((((ofPartition lam).contentSum : ℤ) : R) + N * (d : R)) =
      N + ((ofPartition μ).contentSum - (ofPartition lam).contentSum : ℤ) := by
  push_cast
  ring

/-- Action of $\widehat{E}_1$ (Eq. (2) of `MM.tex`) on time-variable Schur polynomials:
$\widehat{E}_1(s_\lambda({\bf t})) = \sum_{\mu \triangleright \lambda}
(N + c(\mu) - c(\lambda)) s_\mu({\bf t})$, where $c(\mu) - c(\lambda) = j - i$ is the
content of the unique added cell $(i, j) = \mu / \lambda$. -/
theorem eOne_timeSchur (N : R) {d : ℕ} (lam : d.Partition) :
    eOne R N (timeSchur R lam) =
      ∑ μ ∈ {μ : (d + 1).Partition | (ofPartition μ).InterlacedBy (ofPartition lam)},
        (N + (((ofPartition μ).contentSum - (ofPartition lam).contentSum : ℤ) : R)) •
          timeSchur R μ := by
  rw [eOne_eq_lie_wZero_timeMul, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, timeMul_one_timeSchur, wZero_timeSchur, map_sum, map_smul,
    timeMul_one_timeSchur, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  rw [wZero_timeSchur, ← sub_smul, wZero_eig_sub_of_interlaced R (Finset.mem_filter.mp hμ).2 N]

end EOneAction

/-! ### 2. Orthogonal Schur decomposition in `R[t]` -/

section SchurDecomp

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Unique Schur coefficient of `p : MvPolynomial ℕ+ R` at partition `lam : d.Partition`,
extracted via `TauCeti.SymmetricFunction.hallInner` and `timeToSymmEquiv`. -/
def timeSchurCoeff {d : ℕ} (lam : d.Partition) (p : MvPolynomial ℕ+ R) : R :=
  TauCeti.SymmetricFunction.hallInner R
    (DirectSum.of _ d (TauCeti.stableSchur R lam)) (timeToSymmEquiv R p)

lemma timeSchurCoeff_def {d : ℕ} (lam : d.Partition) (p : MvPolynomial ℕ+ R) :
    timeSchurCoeff R lam p =
      TauCeti.SymmetricFunction.hallInner R
        (DirectSum.of _ d (TauCeti.stableSchur R lam)) (timeToSymmEquiv R p) := by
  rfl

/-- `timeSchurCoeff R lam` as an `R`-linear form on `R[t]`. -/
def timeSchurCoeffLM {d : ℕ} (lam : d.Partition) : MvPolynomial ℕ+ R →ₗ[R] R where
  toFun p := timeSchurCoeff R lam p
  map_add' p q := by simp [timeSchurCoeff_def]
  map_smul' c p := by simp [timeSchurCoeff_def]

@[simp] lemma timeSchurCoeffLM_apply {d : ℕ} (lam : d.Partition) (p : MvPolynomial ℕ+ R) :
    timeSchurCoeffLM R lam p = timeSchurCoeff R lam p := by
  rfl

@[simp] theorem timeSchurCoeff_timeSchur {d₁ d₂ : ℕ} (lam : d₁.Partition) (μ : d₂.Partition) :
    timeSchurCoeff R lam (timeSchur R μ) =
      if h : d₁ = d₂ then if h ▸ lam = μ then 1 else 0 else 0 := by
  rw [timeSchurCoeff_def, timeToSymmEquiv_timeSchur, hallInner_of_of]
  split_ifs with h1 h2
  · subst h1
    rw [stableHallInner_stableSchur, ite_eq_left h2]
  · subst h1
    rw [stableHallInner_stableSchur, ite_eq_right h2]
  · rfl

theorem timeSchurCoeff_timeSchur_same {d : ℕ} (lam μ : d.Partition) :
    timeSchurCoeff R lam (timeSchur R μ) = if lam = μ then 1 else 0 := by
  rw [timeSchurCoeff_timeSchur]
  simp only [↓reduceDIte]

private lemma eq_zero_of_forall_timeSchurCoeff_eq_zero (p : MvPolynomial ℕ+ R)
    (hp : ∀ (d : ℕ) (lam : d.Partition), timeSchurCoeff R lam p = 0) : p = 0 := by
  refine (timeToSymmEquiv R).injective ?_
  rw [map_zero]
  refine DirectSum.ext fun d ↦ ?_
  rw [DirectSum.zero_apply]
  refine (stableSchurBasis R d).repr.injective ?_
  rw [map_zero]
  ext lam
  rw [Finsupp.zero_apply, ← stableHallInner_stableSchur_left, ← hallInner_of_left,
    ← timeSchurCoeff_def]
  exact hp d lam

theorem timePoly_ext_timeSchurCoeff {p q : MvPolynomial ℕ+ R}
    (h : ∀ (d : ℕ) (lam : d.Partition), timeSchurCoeff R lam p = timeSchurCoeff R lam q) :
    p = q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_timeSchurCoeff_eq_zero R (p - q) fun d lam ↦ ?_
  have h1 := (timeSchurCoeffLM R lam).map_sub p q
  simpa only [timeSchurCoeffLM_apply, sub_eq_zero.mpr (h d lam)] using h1

private lemma scaleTimeEquiv_isWeightedHomogeneous {m : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) :
    (scaleTimeEquiv R p).IsWeightedHomogeneous PNat.val m := by
  rw [scaleTimeEquiv_apply]
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hwt : Finsupp.weight PNat.val s = m := hp (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd]
  simp_rw [map_pow]
  have hc : (algebraMap R (MvPolynomial ℕ+ R) (p.coeff s)).IsWeightedHomogeneous PNat.val 0 :=
    MvPolynomial.isWeightedHomogeneous_C _ _
  have hprod : (s.prod fun k e ↦
      (MvPolynomial.aeval (R := R) fun j : ℕ+ ↦
        algebraMap ℚ R ((j : ℕ) : ℚ)⁻¹ • (MvPolynomial.X j : MvPolynomial ℕ+ R))
        (MvPolynomial.X k : MvPolynomial ℕ+ R) ^ e).IsWeightedHomogeneous PNat.val m := by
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

omit [Algebra ℚ R] in
private lemma eq_sum_range_weightedHomogeneousComponent (p : MvPolynomial ℕ+ R) {D : ℕ}
    (hD : p.weightedTotalDegree PNat.val ≤ D) :
    p = ∑ n ∈ Finset.range (D + 1),
      MvPolynomial.weightedHomogeneousComponent PNat.val n p := by
  classical
  have hsum := (MvPolynomial.sum_weightedHomogeneousComponent PNat.val p).symm
  rw [finsum_eq_sum_of_support_subset _ (f := fun n ↦
    MvPolynomial.weightedHomogeneousComponent PNat.val n p)
    (s := Finset.range (D + 1))] at hsum
  · exact hsum
  · intro n hn
    rw [Function.mem_support, ne_eq] at hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp fun hlt ↦
      hn (MvPolynomial.weightedHomogeneousComponent_eq_zero (w := PNat.val) n p
        (lt_of_le_of_lt hD hlt))))

theorem timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt {p : MvPolynomial ℕ+ R} {D d : ℕ}
    (hD : p.weightedTotalDegree PNat.val ≤ D) (hd : D < d) (lam : d.Partition) :
    timeSchurCoeff R lam p = 0 := by
  classical
  have hp_sum := eq_sum_range_weightedHomogeneousComponent R p hD
  have hcomp_hom : ∀ n ∈ Finset.range (D + 1),
      (timeToSymmEquiv R (MvPolynomial.weightedHomogeneousComponent PNat.val n p)) d = 0 := by
    intro n hn
    have hn_ne : d ≠ n := by have := Finset.mem_range.mp hn; omega
    have hsym := psumAlgHom_of_isWeightedHomogeneous R (scaleTimeEquiv_isWeightedHomogeneous R
      (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous n p))
    rw [timeToSymmEquiv_apply, psumAlgEquiv_apply, hsym, DirectSum.of_eq_of_ne]
    exact hn_ne
  have hzero : (timeToSymmEquiv R p) d = 0 := by
    conv_lhs => rw [hp_sum, map_sum, DirectSum.sum_apply]
    exact Finset.sum_eq_zero fun n hn ↦ hcomp_hom n hn
  rw [timeSchurCoeff_def, hallInner_of_left, hzero, map_zero]

theorem eq_sum_timeSchurCoeff_smul_timeSchur (p : MvPolynomial ℕ+ R) {D : ℕ}
    (hD : p.weightedTotalDegree PNat.val ≤ D) :
    p = ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
      timeSchurCoeff R lam p • timeSchur R lam := by
  refine timePoly_ext_timeSchurCoeff R fun d₀ lam₀ ↦ ?_
  change timeSchurCoeff R lam₀ p =
    timeSchurCoeffLM R lam₀ (∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
      timeSchurCoeff R lam p • timeSchur R lam)
  simp_rw [map_sum, map_smul, timeSchurCoeffLM_apply, timeSchurCoeff_timeSchur]
  by_cases hd₀ : d₀ ≤ D
  · rw [Finset.sum_eq_single d₀
      (fun d _ hne ↦ Finset.sum_eq_zero fun μ _ ↦ by
        rw [dite_eq_right (Ne.symm hne), smul_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd₀)) hnot)]
    simp only [↓reduceDIte, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single lam₀ (fun μ _ hne ↦ ite_eq_right (Ne.symm hne))
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot), ite_eq_left rfl]
  · rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R hD (not_le.mp hd₀) lam₀]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ Finset.sum_eq_zero fun μ _ ↦ ?_
    have hdlt : d₀ ≠ d := by have := Finset.mem_range.mp hd; omega
    rw [dite_eq_right hdlt, smul_zero]

theorem timeSchurCoeff_timeSchur_basis_eq {d : ℕ} (p : MvPolynomial ℕ+ R)
    (lam : d.Partition) :
    timeSchurCoeff R lam p =
      (TauCeti.stableSchurBasis R d).repr ((timeToSymmEquiv R p) d) lam := by
  rw [timeSchurCoeff_def, hallInner_of_left, stableHallInner_stableSchur_left]

end SchurDecomp

/-! ### 3. Boson-fermion correspondence (`bosonToFermion` and Heisenberg intertwining) -/

section BosonFermion

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Canonical boson-fermion $R$-linear map sending $p \in R[{\bf t}]$ to the charge-zero
fermionic Fock state $\sum_\lambda \langle p, s_\lambda \rangle \lvert \lambda \rangle$
(with $\lvert \lambda \rangle = \mathrm{single}(\mathrm{mayaOfYoungDiagram}\, \lambda, 1)$). -/
def bosonToFermion : MvPolynomial ℕ+ R →ₗ[R] LaurentSeries.FermionFock R where
  toFun p := ∑ d ∈ Finset.range (p.weightedTotalDegree PNat.val + 1),
    ∑ lam : d.Partition,
      Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) (timeSchurCoeff R lam p)
  map_add' p q := by
    let D := max (p.weightedTotalDegree PNat.val) (q.weightedTotalDegree PNat.val)
    have hsum (r : MvPolynomial ℕ+ R) (hr : r.weightedTotalDegree PNat.val ≤ D) :
        (∑ d ∈ Finset.range (r.weightedTotalDegree PNat.val + 1),
          ∑ lam : d.Partition,
            Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) (timeSchurCoeff R lam r)) =
        ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
          Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) (timeSchurCoeff R lam r) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun d _ hnot ↦ ?_
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      have hdlt : r.weightedTotalDegree PNat.val < d := by
        simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R le_rfl hdlt lam, Finsupp.single_zero]
    have hpq : (p + q).weightedTotalDegree PNat.val ≤ D := by
      rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro s hs
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with h | h
      · exact (MvPolynomial.le_weightedTotalDegree PNat.val h).trans (le_max_left _ _)
      · exact (MvPolynomial.le_weightedTotalDegree PNat.val h).trans (le_max_right _ _)
    rw [hsum (p + q) hpq, hsum p (le_max_left _ _), hsum q (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [← Finsupp.single_add, ← timeSchurCoeffLM_apply R lam (p + q),
      (timeSchurCoeffLM R lam).map_add]
    rfl
  map_smul' c p := by
    let D := p.weightedTotalDegree PNat.val
    have hcp : (c • p).weightedTotalDegree PNat.val ≤ D := by
      rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
      intro s hs
      refine MvPolynomial.le_weightedTotalDegree PNat.val ?_
      rw [MvPolynomial.mem_support_iff] at hs ⊢
      intro h0
      apply hs
      rw [MvPolynomial.coeff_smul, h0, smul_zero]
    have hsum : (∑ d ∈ Finset.range ((c • p).weightedTotalDegree PNat.val + 1),
        ∑ lam : d.Partition,
          Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) (timeSchurCoeff R lam (c • p))) =
        ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
          Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) (timeSchurCoeff R lam (c • p)) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hcp)) fun d _ hnot ↦ ?_
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      have hdlt : (c • p).weightedTotalDegree PNat.val < d := by
        simp only [Finset.mem_range, not_lt] at hnot; omega
      rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R le_rfl hdlt lam, Finsupp.single_zero]
    rw [RingHom.id_apply, hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finsupp.smul_single, smul_eq_mul, ← smul_eq_mul, ← timeSchurCoeffLM_apply R lam (c • p),
      (timeSchurCoeffLM R lam).map_smul, smul_eq_mul]
    rfl

theorem bosonToFermion_eq_sum (p : MvPolynomial ℕ+ R) {D : ℕ}
    (hD : p.weightedTotalDegree PNat.val ≤ D) :
    bosonToFermion R p =
      ∑ d ∈ Finset.range (D + 1), ∑ lam : d.Partition,
        Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) (timeSchurCoeff R lam p) := by
  change (∑ d ∈ Finset.range (p.weightedTotalDegree PNat.val + 1), _) = _
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hD)) fun d _ hnot ↦ ?_
  refine Finset.sum_eq_zero fun lam _ ↦ ?_
  have hdlt : p.weightedTotalDegree PNat.val < d := by
    simp only [Finset.mem_range, not_lt] at hnot; omega
  rw [timeSchurCoeff_eq_zero_of_weightedTotalDegree_lt R le_rfl hdlt lam, Finsupp.single_zero]

@[simp] theorem bosonToFermion_timeSchur {d : ℕ} (lam : d.Partition) :
    bosonToFermion R (timeSchur R lam) =
      Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) 1 := by
  have hD : (timeSchur R lam).weightedTotalDegree PNat.val ≤ d := by
    rw [MvPolynomial.weightedTotalDegree, Finset.sup_le_iff]
    intro s hs
    exact le_of_eq ((isWeightedHomogeneous_timeSchur R lam) (MvPolynomial.mem_support_iff.mp hs))
  rw [bosonToFermion_eq_sum R (timeSchur R lam) hD,
    Finset.sum_eq_single d
      (fun d' _ hne ↦ Finset.sum_eq_zero fun μ _ ↦ by
        rw [timeSchurCoeff_timeSchur, dite_eq_right hne, Finsupp.single_zero])
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le le_rfl)) hnot),
    Finset.sum_eq_single lam
      (fun μ _ hne ↦ by
        rw [timeSchurCoeff_timeSchur_same, ite_eq_right hne, Finsupp.single_zero])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot),
    timeSchurCoeff_timeSchur_same, ite_eq_left rfl]

@[simp] theorem bosonToFermion_one :
    bosonToFermion R 1 = LaurentSeries.fermVacuum R := by
  have h1 : (1 : MvPolynomial ℕ+ R) = timeSchur R (Nat.Partition.indiscrete 0) :=
    (timeSchur_zero R _).symm
  have hbot : ofPartition (Nat.Partition.indiscrete 0) = ⊥ :=
    YoungDiagram.ext (Finset.card_eq_zero.mp (by simp) |>.trans YoungDiagram.cells_bot.symm)
  rw [h1, bosonToFermion_timeSchur, hbot, LaurentSeries.mayaOfYoungDiagram_bot]
  rfl

/-- Left inverse from `FermionFock R` back to `R[t]`, mapping charge-zero Maya states
`M(λ)` to `timeSchur R (shapePartition λ)` and nonzero-charge states to `0`. -/
def fermionChargeZeroToBoson : LaurentSeries.FermionFock R →ₗ[R] MvPolynomial ℕ+ R :=
  Finsupp.linearCombination R fun S : MayaState ↦
    if hS : S.charge = 0 then
      timeSchur R (TauCeti.shapePartition (LaurentSeries.youngDiagramOfChargeZeroMaya S hS))
    else 0

private lemma timeSchur_shapePartition {d : ℕ} (lam : d.Partition) :
    timeSchur R (TauCeti.shapePartition (ofPartition lam)) = timeSchur R lam := by
  refine (timeToSymmEquiv R).injective ?_
  rw [timeToSymmEquiv_timeSchur, timeToSymmEquiv_timeSchur]
  refine ext_specialization fun N ↦ ?_
  rw [specialization_of, specialization_of, TauCeti.coe_stableSymmetricProj_stableSchur,
    TauCeti.coe_stableSymmetricProj_stableSchur, TauCeti.schurPoly_fin_shapePartition]
  exact ((TauCeti.schurPoly_eq_rename (σ := Fin N) (R := R) lam).trans
    (by simp)).symm

@[simp] theorem fermionChargeZeroToBoson_single_mayaOfYoungDiagram {d : ℕ} (lam : d.Partition) :
    fermionChargeZeroToBoson R (Finsupp.single (mayaOfYoungDiagram (ofPartition lam)) 1) =
      timeSchur R lam := by
  rw [fermionChargeZeroToBoson, Finsupp.linearCombination_single, one_smul,
    dite_eq_left (mayaOfYoungDiagram_charge (ofPartition lam)),
    youngDiagramOfChargeZeroMaya_mayaOfYoungDiagram, timeSchur_shapePartition]

theorem fermionChargeZeroToBoson_bosonToFermion (p : MvPolynomial ℕ+ R) :
    fermionChargeZeroToBoson R (bosonToFermion R p) = p := by
  conv_lhs =>
    rw [eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
    simp only [map_sum, map_smul, bosonToFermion_timeSchur,
      fermionChargeZeroToBoson_single_mayaOfYoungDiagram]
  exact (eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl).symm

theorem bosonToFermion_injective : Function.Injective (bosonToFermion R) := by
  intro p q hpq
  have h := congrArg (fermionChargeZeroToBoson R) hpq
  rwa [fermionChargeZeroToBoson_bosonToFermion, fermionChargeZeroToBoson_bosonToFermion] at h

theorem bosonToFermion_eq_zero_iff (p : MvPolynomial ℕ+ R) :
    bosonToFermion R p = 0 ↔ p = 0 :=
  ⟨fun h ↦ bosonToFermion_injective R (h.trans (map_zero _).symm), fun h ↦ h ▸ map_zero _⟩

/-- Boson-fermion intertwining of creation current modes `fermJ R (-k)` with `timePsumMul R k`
(i.e. $J_{-k}$ acts as $p_k = k t_k$). -/
theorem fermJ_neg_bosonToFermion (k : ℕ+) (p : MvPolynomial ℕ+ R) :
    LaurentSeries.fermJ R (-(k : ℤ)) (bosonToFermion R p) =
      bosonToFermion R (timePsumMul R k p) := by
  suffices hschur : ∀ (d : ℕ) (lam : d.Partition),
      LaurentSeries.fermJ R (-(k : ℤ)) (bosonToFermion R (timeSchur R lam)) =
        bosonToFermion R (timePsumMul R k (timeSchur R lam)) by
    conv_lhs =>
      rw [eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul, hschur]
    conv_rhs =>
      rw [eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul]
  intro d lam
  classical
  rw [bosonToFermion_timeSchur,
    LaurentSeries.fermJ_neg_mayaOfYoungDiagram R (ofPartition lam) k.pos,
    timePsumMul_apply]
  have hp_mn : timePsum R k * timeSchur R lam =
      ∑ μ ∈ {μ : (d + (k : ℕ)).Partition | (ofPartition μ).IsRimHook (ofPartition lam)},
        ((-1 : R) ^ ((ofPartition μ).rimHookHeight (ofPartition lam))) • timeSchur R μ := by
    refine (timeToSymmEquiv R).injective ?_
    rw [map_mul, timeToSymmEquiv_timePsum, timeToSymmEquiv_timeSchur, map_sum]
    refine ext_specialization fun N ↦ ?_
    rw [map_mul, specialization_of, specialization_of, coe_stableSymmetricProj_stablePsum,
      coe_stableSymmetricProj_stableSchur,
      TauCeti.psum_mul_schurPoly (σ := Fin N) (R := R) lam k.pos, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [map_smul, timeToSymmEquiv_timeSchur, map_smul, specialization_of,
      coe_stableSymmetricProj_stableSchur, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    simp
  rw [hp_mn, map_sum]
  simp_rw [map_smul, bosonToFermion_timeSchur]
  let S : Finset (d + (k : ℕ)).Partition :=
    {μ : (d + (k : ℕ)).Partition | (ofPartition μ).IsRimHook (ofPartition lam)}
  let e : S ≃
      {μ : YoungDiagram //
        μ.IsRimHook (ofPartition lam) ∧ μ.card = (ofPartition lam).card + (k : ℕ)} :=
    { toFun := fun μ ↦ ⟨ofPartition μ.1, (Finset.mem_filter.mp μ.2).2, by simp⟩
      invFun := fun μ ↦ ⟨μ.1.toPartition (by rw [μ.2.2, YoungDiagram.card_ofPartition]),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [YoungDiagram.ofPartition_toPartition]; exact μ.2.1⟩⟩
      left_inv := fun μ ↦ Subtype.ext (YoungDiagram.ofPartition_injective (by simp))
      right_inv := fun μ ↦ Subtype.ext (by simp) }
  have hs := @Fintype.sum_equiv _ _ (FermionFock R) _ _ _ e
    (fun μ ↦ ((-1 : R) ^ ((ofPartition μ.1).rimHookHeight (ofPartition lam))) •
      Finsupp.single (mayaOfYoungDiagram (ofPartition μ.1)) 1)
    (fun μ ↦ ((-1 : R) ^ (μ.1.rimHookHeight (ofPartition lam))) •
      Finsupp.single (mayaOfYoungDiagram μ.1) 1)
    fun μ ↦ rfl
  rw [← Finset.sum_coe_sort S]
  exact hs.symm

/-- Fermionic annihilation current intertwining: for every $k \in \mathbb{N}_+$,
`fermJ R k` intertwines under `bosonToFermion R` with `timeDeriv R k` ($J_k \leftrightarrow
\partial/\partial t_k$). -/
theorem fermJ_pos_bosonToFermion (k : ℕ+) (p : MvPolynomial ℕ+ R) :
    LaurentSeries.fermJ R (k : ℤ) (bosonToFermion R p) =
      bosonToFermion R (timeDeriv R k p) := by
  have hvac : LaurentSeries.fermJ R (k : ℤ) (LaurentSeries.fermVacuum R) = 0 := by
    rw [LaurentSeries.fermVacuum_def,
      LaurentSeries.fermJ_single_eq_sum_Ico R (k : ℤ) MayaState.vacuum 1
        (a := -(k : ℤ)) (b := 0) (by simp) (by simp) (by simp)]
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_neg : n < 0 := (Finset.mem_Ico.mp hn).2
    rw [LaurentSeries.fermNormalPair_def,
      ite_eq_right (fun hc ↦ (show (0 : ℤ) ≤ n from hc.2).not_gt hn_neg),
      mul_apply_eq_comp, LaurentSeries.fermAnnih_single, MayaState.vacuum_occ,
      ite_eq_right (by simp [hn_neg.not_ge]), map_zero]
  have hlie_deriv (j m : ℕ+) :
      ⁅timeDeriv R j, timePsumMul R m⁆ =
        if j = m then (j : R) • (1 : Module.End R (MvPolynomial ℕ+ R)) else 0 := by
    refine LinearMap.ext fun q ↦ ?_
    rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, timeDeriv_apply,
      timePsumMul_apply, timePsumMul_apply, timeDeriv_apply, MvPolynomial.pderiv_mul,
      pderiv_timePsum]
    by_cases hjm : j = m
    · subst hjm
      simp only [↓reduceIte, LinearMap.smul_apply, one_apply_eq_self]
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      ring
    · simp only [hjm, ↓reduceIte, zero_mul, zero_add, LinearMap.zero_apply]
      ring
  induction p using MvPolynomial.induction_on with
  | C a =>
    have ha : MvPolynomial.C a = a • (1 : MvPolynomial ℕ+ R) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
    simp only [ha, map_smul, bosonToFermion_one, hvac, smul_zero, timeDeriv_apply,
      MvPolynomial.pderiv_one, map_zero]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p m hp =>
    have hm0 : ((m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.ne_zero
    have hmulX : p * MvPolynomial.X m =
        algebraMap ℚ R ((m : ℕ) : ℚ)⁻¹ • timePsumMul R m p := by
      rw [timePsumMul_apply, timePsum_def, smul_mul_assoc, mul_comm (MvPolynomial.X m) p, smul_smul,
        show ((m : ℕ) : R) = algebraMap ℚ R ((m : ℕ) : ℚ) by simp, ← map_mul,
        inv_mul_cancel₀ hm0, map_one, one_smul]
    rw [hmulX, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hcommF : LaurentSeries.fermJ R (k : ℤ) (LaurentSeries.fermJ R (-(m : ℤ))
        (bosonToFermion R p)) =
        LaurentSeries.fermJ R (-(m : ℤ)) (LaurentSeries.fermJ R (k : ℤ) (bosonToFermion R p)) +
          (if k = m then (k : R) • bosonToFermion R p else 0) := by
      have hlie := LinearMap.congr_fun (LaurentSeries.lie_fermJ R (k : ℤ) (-(m : ℤ)))
        (bosonToFermion R p)
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hlie
      have hkm : ((k : ℤ) + -(m : ℤ) = 0) ↔ k = m := by
        constructor <;> intro h
        · exact PNat.coe_injective (by omega)
        · subst h; omega
      by_cases hk : k = m
      · rw [ite_eq_left (hkm.mpr hk), LinearMap.smul_apply, one_apply_eq_self,
          Int.cast_natCast] at hlie
        rw [ite_eq_left hk]
        exact sub_eq_iff_eq_add'.mp hlie
      · rw [ite_eq_right (mt hkm.mp hk), LinearMap.zero_apply] at hlie
        rw [ite_eq_right hk, add_zero]
        exact sub_eq_zero.mp hlie
    have hcommB : timeDeriv R k (timePsumMul R m p) =
        timePsumMul R m (timeDeriv R k p) + (if k = m then (k : R) • p else 0) := by
      have hlie := LinearMap.congr_fun (hlie_deriv k m) p
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp] at hlie
      by_cases hk : k = m
      · rw [ite_eq_left hk, LinearMap.smul_apply, one_apply_eq_self] at hlie
        rw [ite_eq_left hk]
        exact sub_eq_iff_eq_add'.mp hlie
      · rw [ite_eq_right hk, LinearMap.zero_apply] at hlie
        rw [ite_eq_right hk, add_zero]
        exact sub_eq_zero.mp hlie
    rw [← fermJ_neg_bosonToFermion R m p, hcommF, hp, hcommB]
    by_cases hk : k = m
    · subst hk
      rw [ite_eq_left rfl, ite_eq_left rfl, map_add, map_smul, fermJ_neg_bosonToFermion,
        Nat.cast_smul_eq_nsmul]
    · rw [ite_eq_right hk, ite_eq_right hk, add_zero, add_zero, fermJ_neg_bosonToFermion]

omit [Algebra ℚ R] in
private lemma fermNormalPair_diag_single (S : MayaState) (c : R) (n : ℤ) :
    LaurentSeries.fermNormalPair R n n (Finsupp.single S c) =
      ((if n < 0 ∧ n ∈ S.neg then (1 : R) else 0) -
        (if 0 ≤ n ∧ n ∈ S.holes then (1 : R) else 0)) • Finsupp.single S c := by
  rw [LaurentSeries.fermNormalPair_def]
  by_cases hn0 : 0 ≤ n
  · rw [ite_eq_left ⟨rfl, hn0⟩, LinearMap.neg_apply, mul_apply_eq_comp,
      LaurentSeries.fermCreate_single]
    by_cases hmem : n ∈ S.holes
    · have hocc : S.occ n = false := (S.occ_eq_false_iff n).mpr (Or.inr ⟨hn0, hmem⟩)
      rw [ite_eq_left hocc, map_smul, LaurentSeries.fermAnnih_single,
        MayaState.occ_insertSite_self, ite_eq_left rfl,
        MayaState.eraseSite_insertSite_of_occ_eq_false _ hocc,
        MayaState.countLt_insertSite_of_le _ le_rfl, smul_smul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul, ite_eq_right (by omega),
        ite_eq_left ⟨hn0, hmem⟩, zero_sub, neg_smul, one_smul]
    · have hocc : S.occ n = true := (S.occ_iff n).mpr (Or.inr ⟨hn0, hmem⟩)
      rw [ite_eq_right (by simp [hocc]), map_zero, neg_zero, ite_eq_right (by omega),
        ite_eq_right (by simp [hmem]), sub_self, zero_smul]
  · rw [ite_eq_right (by omega), mul_apply_eq_comp, LaurentSeries.fermAnnih_single]
    have hnlt : n < 0 := not_le.mp hn0
    by_cases hmem : n ∈ S.neg
    · have hocc : S.occ n = true := (S.occ_iff n).mpr (Or.inl ⟨hnlt, hmem⟩)
      rw [ite_eq_left hocc, map_smul, LaurentSeries.fermCreate_single,
        MayaState.occ_eraseSite_self, ite_eq_left rfl,
        MayaState.insertSite_eraseSite_of_occ _ hocc,
        MayaState.countLt_eraseSite_of_le _ le_rfl, smul_smul, ← pow_add, ← two_mul,
        pow_mul, neg_one_sq, one_pow, one_smul, ite_eq_left ⟨hnlt, hmem⟩,
        ite_eq_right (by omega), sub_zero, one_smul]
    · have hocc : S.occ n = false := (S.occ_eq_false_iff n).mpr (Or.inl ⟨hnlt, hmem⟩)
      rw [ite_eq_right (by simp [hocc]), map_zero, ite_eq_right (by simp [hmem]),
        ite_eq_right (by omega), sub_self, zero_smul]

/-- Zero-mode annihilation on `R[t]`: $J_0$ acts trivially on the charge-zero image of
`bosonToFermion`. -/
theorem fermJ_zero_bosonToFermion (p : MvPolynomial ℕ+ R) :
    LaurentSeries.fermJ R 0 (bosonToFermion R p) = 0 := by
  suffices hschur : ∀ (d : ℕ) (lam : d.Partition),
      LaurentSeries.fermJ R 0 (bosonToFermion R (timeSchur R lam)) = 0 by
    conv_lhs =>
      rw [eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul, hschur]
    simp
  intro d lam
  rw [bosonToFermion_timeSchur]
  let S := mayaOfYoungDiagram (ofPartition lam)
  rw [LaurentSeries.fermJ_single_eq_sum_Ico R 0 S 1 le_rfl le_rfl (by omega)]
  have hchg : (S.neg.card : R) - (S.holes.card : R) = 0 := by
    have hc := congrArg (Int.cast (R := R)) (mayaOfYoungDiagram_charge (ofPartition lam))
    rw [MayaState.charge_def, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_zero]
      at hc
    exact hc
  have hterm : ∀ n ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      LaurentSeries.fermNormalPair R (n + 0) n (Finsupp.single S (1 : R)) =
        ((if n < 0 ∧ n ∈ S.neg then (1 : R) else 0) -
          (if 0 ≤ n ∧ n ∈ S.holes then (1 : R) else 0)) • Finsupp.single S 1 := fun n _ ↦ by
    rw [add_zero]
    exact fermNormalPair_diag_single R S 1 n
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_sub_distrib]
  have hneg_sum : (∑ n ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      if n < 0 ∧ n ∈ S.neg then (1 : R) else 0) = (S.neg.card : R) := by
    have hsub : S.neg ⊆ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ) := fun x hx ↦
      Finset.mem_Ico.mpr ⟨neg_ge_neg_mayaBound S hx, by have := S.neg_lt x hx; omega⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2.2, fun hx ↦ ⟨Finset.mem_Ico.mp (hsub hx), S.neg_lt x hx, hx⟩⟩
  have hholes_sum : (∑ n ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      if 0 ≤ n ∧ n ∈ S.holes then (1 : R) else 0) = (S.holes.card : R) := by
    have hsub : S.holes ⊆ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ) := fun x hx ↦
      Finset.mem_Ico.mpr ⟨by have := S.holes_nonneg x hx; omega, holes_lt_mayaBound S hx⟩
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext x; simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2.2, fun hx ↦ ⟨Finset.mem_Ico.mp (hsub hx), S.holes_nonneg x hx, hx⟩⟩
  rw [hneg_sum, hholes_sum, hchg, zero_smul]

end BosonFermion

/-! ### 4. $\mathfrak{gl}(\infty)$ fermionic W-operators and `phiContent` diagonal action -/

section FermionWAndPhi

variable (R : Type*) [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
/-- Fermionic realization of $\widehat{W}_0$ in $\mathfrak{gl}(\infty)$ acting on `FermionFock R`:
$\widehat{W}_0^{\mathrm{ferm}} = \sum_{m \in \mathbb{Z}} \bigl(\frac{m(m+1)}{2} - N m\bigr)
:\!\psi_m \psi_m^*\!:$, evaluated on each basis state `|S⟩` via its supporting finite window
`[-(mayaBound S), mayaBound S)`. -/
def fermWZero (N : R) : Module.End R (LaurentSeries.FermionFock R) :=
  Finsupp.linearCombination R fun S : MayaState ↦
    ∑ m ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      (((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)) •
        LaurentSeries.fermNormalPair R m m (Finsupp.single S 1)

omit [Algebra ℚ R] in
lemma fermWZero_def (N : R) :
    fermWZero R N = Finsupp.linearCombination R fun S : MayaState ↦
      ∑ m ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
        (((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)) •
          LaurentSeries.fermNormalPair R m m (Finsupp.single S 1) := by
  rfl

omit [Algebra ℚ R] in
private lemma fermNormalPair_diag_single_eq_zero_of_outside (S : MayaState) (c : R) {m : ℤ}
    (hm : m ∉ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ)) :
    LaurentSeries.fermNormalPair R m m (Finsupp.single S c) = 0 := by
  rw [fermNormalPair_diag_single]
  rw [Finset.mem_Ico, not_and_or, not_le, not_lt] at hm
  rcases hm with hlt | hge
  · have hnot : m ∉ S.neg := fun h ↦ absurd (neg_ge_neg_mayaBound S h) (not_le.mpr hlt)
    rw [ite_eq_right (fun h ↦ hnot h.2), ite_eq_right (fun h ↦ by omega), sub_self, zero_smul]
  · have hnot : m ∉ S.holes := fun h ↦ absurd (holes_lt_mayaBound S h) (not_lt.mpr hge)
    rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ hnot h.2), sub_self, zero_smul]

omit [Algebra ℚ R] in
/-- Window independence of `fermWZero`: for every `a ≤ -(mayaBound S : ℤ)` and
`(mayaBound S : ℤ) ≤ b`, `fermWZero R N (Finsupp.single S c)` equals the bilinear sum over
`Finset.Ico a b`. -/
theorem fermWZero_single_eq_sum_Ico (N : R) (S : MayaState) (c : R) {a b : ℤ}
    (ha : a ≤ -(mayaBound S : ℤ)) (hb : (mayaBound S : ℤ) ≤ b) :
    fermWZero R N (Finsupp.single S c) =
      ∑ m ∈ Finset.Ico a b,
        (((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)) •
          LaurentSeries.fermNormalPair R m m (Finsupp.single S c) := by
  rw [fermWZero_def, Finsupp.linearCombination_single, Finset.smul_sum]
  have hsmul : ∀ m : ℤ,
      c • ((((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)) •
        LaurentSeries.fermNormalPair R m m (Finsupp.single S 1)) =
      (((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)) •
        LaurentSeries.fermNormalPair R m m (Finsupp.single S c) := fun m ↦ by
    rw [smul_comm, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp_rw [hsmul]
  refine Finset.sum_subset (Finset.Ico_subset_Ico ha hb) fun m _ hm_not ↦ ?_
  rw [fermNormalPair_diag_single_eq_zero_of_outside R S c hm_not, smul_zero]

omit [Algebra ℚ R] in
/-- Action of the $\mathfrak{gl}(\infty)$ operator `fermWZero R N` on an arbitrary Maya basis
state `|S⟩` (of any charge): normal-ordered particle energy minus hole energy. -/
theorem fermWZero_single (N : R) (S : MayaState) (c : R) :
    fermWZero R N (Finsupp.single S c) =
      ((∑ m ∈ S.neg, (((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R))) -
        (∑ m ∈ S.holes, (((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)))) •
          Finsupp.single S c := by
  rw [fermWZero_single_eq_sum_Ico R N S c le_rfl le_rfl]
  let w : ℤ → R := fun m ↦ ((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)
  have hterm : ∀ m ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      w m • LaurentSeries.fermNormalPair R m m (Finsupp.single S c) =
        ((if m < 0 ∧ m ∈ S.neg then w m else 0) -
          (if 0 ≤ m ∧ m ∈ S.holes then w m else 0)) • Finsupp.single S c := fun m _ ↦ by
    rw [fermNormalPair_diag_single, smul_smul, mul_sub]
    congr 1
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_sub_distrib]
  have hneg_sum : (∑ m ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      if m < 0 ∧ m ∈ S.neg then w m else 0) = ∑ m ∈ S.neg, w m := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2.2, fun hm ↦
      ⟨⟨neg_ge_neg_mayaBound S hm, by have := S.neg_lt m hm; omega⟩, S.neg_lt m hm, hm⟩⟩
  have hholes_sum : (∑ m ∈ Finset.Ico (-(mayaBound S : ℤ)) (mayaBound S : ℤ),
      if 0 ≤ m ∧ m ∈ S.holes then w m else 0) = ∑ m ∈ S.holes, w m := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨fun h ↦ h.2.2, fun hm ↦
      ⟨⟨by have := S.holes_nonneg m hm; omega, holes_lt_mayaBound S hm⟩, S.holes_nonneg m hm, hm⟩⟩
  rw [hneg_sum, hholes_sum]

omit [Algebra ℚ R] in
@[simp] theorem fermWZero_vacuum (N : R) :
    fermWZero R N (LaurentSeries.fermVacuum R) = 0 := by
  rw [LaurentSeries.fermVacuum_def, fermWZero_single, MayaState.vacuum_neg,
    MayaState.vacuum_holes, Finset.sum_empty, sub_self, zero_smul]

omit [Algebra ℚ R] in
private lemma two_mul_ediv_mul_succ (m : ℤ) :
    2 * Int.ediv (m * (m + 1)) 2 = m * (m + 1) := by
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact Int.mul_ediv_cancel' ⟨k * (2 * k + 1), by ring⟩
  · exact Int.mul_ediv_cancel' ⟨(k + 1) * (2 * k + 1), by ring⟩

omit [Algebra ℚ R] in
private lemma ediv_mayaSeq_sub_ediv_self (j r : ℕ) :
    Int.ediv (((j : ℤ) - r) * ((j : ℤ) - r + 1)) 2 - Int.ediv ((j : ℤ) * (j + 1)) 2 =
      ∑ c ∈ Finset.range r, ((c : ℤ) - (j : ℤ)) := by
  have hsum : ∀ n : ℕ, 2 * (∑ c ∈ Finset.range n, ((c : ℤ) - (j : ℤ))) =
      (n : ℤ) * ((n : ℤ) - 1) - 2 * (n : ℤ) * (j : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h1 := two_mul_ediv_mul_succ ((j : ℤ) - r)
  have h2 := two_mul_ediv_mul_succ (j : ℤ)
  have h3 := hsum r
  have h4 : 2 * (Int.ediv (((j : ℤ) - r) * ((j : ℤ) - r + 1)) 2 -
      Int.ediv ((j : ℤ) * (j + 1)) 2) =
      2 * (∑ c ∈ Finset.range r, ((c : ℤ) - (j : ℤ))) := by
    rw [mul_sub, h1, h2, h3]
    ring
  exact Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0) h4

omit [Algebra ℚ R] in
/-- Eigenvalue action of the $\mathfrak{gl}(\infty)$ operator `fermWZero R N` on Young-diagram Fock
basis vectors `|μ⟩`: `fermWZero R N |μ⟩ = (c(μ) + N |μ|) |μ⟩`. -/
theorem fermWZero_single_mayaOfYoungDiagram (N : R) (μ : YoungDiagram) (c : R) :
    fermWZero R N (Finsupp.single (mayaOfYoungDiagram μ) c) =
      (((μ.contentSum : ℤ) : R) + N * (μ.card : R)) •
        Finsupp.single (mayaOfYoungDiagram μ) c := by
  rw [fermWZero_single]
  congr 1
  let R₀ := μ.colLen 0
  let f : ℕ → ℤ := fun j ↦ (j : ℤ) - (μ.rowLen j : ℤ)
  let img := (Finset.range R₀).image f
  let w : ℤ → R := fun m ↦ ((Int.ediv (m * (m + 1)) 2 : ℤ) : R) - N * (m : R)
  have hf_strict : StrictMono f := fun i j hij ↦ by
    have hanti := μ.rowLen_anti i j hij.le
    dsimp only [f]
    omega
  have hneg_eq : (mayaOfYoungDiagram μ).neg = img \ Finset.Ico (0 : ℤ) R₀ := by
    rw [mayaOfYoungDiagram_def]
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico, img, Finset.mem_image,
      Finset.mem_range, f, R₀]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hx⟩
      exact ⟨⟨j, hj, rfl⟩, fun h ↦ by omega⟩
    · rintro ⟨⟨j, hj, rfl⟩, hnot⟩
      exact ⟨⟨j, hj, rfl⟩, by omega⟩
  have hholes_eq : (mayaOfYoungDiagram μ).holes = Finset.Ico (0 : ℤ) R₀ \ img := by
    rw [mayaOfYoungDiagram_def]
  have hpart_neg : (mayaOfYoungDiagram μ).neg ∪ (img ∩ Finset.Ico (0 : ℤ) R₀) = img := by
    rw [hneg_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj_neg : Disjoint (mayaOfYoungDiagram μ).neg (img ∩ Finset.Ico (0 : ℤ) R₀) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [hneg_eq, Finset.mem_sdiff] at h1
      exact h1.2 (Finset.mem_inter.mp h2).2
  have hsum_neg : (∑ m ∈ (mayaOfYoungDiagram μ).neg, w m) + ∑ m ∈ img ∩ Finset.Ico (0 : ℤ) R₀,
      w m = ∑ m ∈ img, w m := by
    rw [← Finset.sum_union hdisj_neg, hpart_neg]
  have hpart_holes : (mayaOfYoungDiagram μ).holes ∪ (Finset.Ico (0 : ℤ) R₀ ∩ img) =
      Finset.Ico (0 : ℤ) R₀ := by
    rw [hholes_eq]
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj_holes : Disjoint (mayaOfYoungDiagram μ).holes (Finset.Ico (0 : ℤ) R₀ ∩ img) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      rw [hholes_eq, Finset.mem_sdiff] at h1
      exact h1.2 (Finset.mem_inter.mp h2).2
  have hsum_holes : (∑ m ∈ (mayaOfYoungDiagram μ).holes, w m) +
      ∑ m ∈ Finset.Ico (0 : ℤ) R₀ ∩ img, w m = ∑ m ∈ Finset.Ico (0 : ℤ) R₀, w m := by
    rw [← Finset.sum_union hdisj_holes, hpart_holes]
  have hdiff : (∑ m ∈ (mayaOfYoungDiagram μ).neg, w m) -
      (∑ m ∈ (mayaOfYoungDiagram μ).holes, w m) =
      (∑ m ∈ img, w m) - (∑ m ∈ Finset.Ico (0 : ℤ) R₀, w m) := by
    rw [← hsum_neg, ← hsum_holes, Finset.inter_comm (Finset.Ico (0 : ℤ) R₀) img]
    ring
  have himg_sum : ∑ m ∈ img, w m = ∑ j ∈ Finset.range R₀, w (f j) := by
    dsimp only [img]
    exact Finset.sum_image fun a _ b _ h ↦ hf_strict.injective h
  have hico_sum : ∑ m ∈ Finset.Ico (0 : ℤ) R₀, w m = ∑ j ∈ Finset.range R₀, w (j : ℤ) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ (j : ℤ))
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨Int.natCast_nonneg j, by
        have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h)
      (fun m hm ↦ ⟨m.toNat, Finset.mem_range.mpr (by
        have := Finset.mem_Ico.mp hm; omega), by
        have := (Finset.mem_Ico.mp hm).1; omega⟩)
      (fun _ _ ↦ rfl)
  have htele : (∑ j ∈ Finset.range R₀, w (f j)) - ∑ j ∈ Finset.range R₀, w (j : ℤ) =
      ∑ j ∈ Finset.range R₀,
        (((∑ c ∈ Finset.range (μ.rowLen j), ((c : ℤ) - (j : ℤ)) : ℤ) : R) +
          N * (μ.rowLen j : R)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [w, f]
    have hed := congrArg (Int.cast (R := R)) (ediv_mayaSeq_sub_ediv_self j (μ.rowLen j))
    rw [Int.cast_sub] at hed
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    calc ((Int.ediv (((j : ℤ) - μ.rowLen j) * ((j : ℤ) - μ.rowLen j + 1)) 2 : ℤ) : R) -
          N * ((j : R) - (μ.rowLen j : R)) -
          (((Int.ediv ((j : ℤ) * (j + 1)) 2 : ℤ) : R) - N * (j : R))
        = (((Int.ediv (((j : ℤ) - μ.rowLen j) * ((j : ℤ) - μ.rowLen j + 1)) 2 : ℤ) : R) -
            ((Int.ediv ((j : ℤ) * (j + 1)) 2 : ℤ) : R)) + N * (μ.rowLen j : R) := by ring
      _ = ((∑ c ∈ Finset.range (μ.rowLen j), ((c : ℤ) - (j : ℤ)) : ℤ) : R) +
            N * (μ.rowLen j : R) := by
          rw [hed]
  have hmaps : ∀ p ∈ μ.cells, p.1 ∈ Finset.range R₀ := fun p hp ↦ by
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le _) hp
  have hcontent : (∑ j ∈ Finset.range R₀, ∑ c ∈ Finset.range (μ.rowLen j), ((c : ℤ) - (j : ℤ))) =
      μ.contentSum := by
    rw [YoungDiagram.contentSum_def, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrow : {p ∈ μ.cells | p.1 = j} = {j} ×ˢ Finset.range (μ.rowLen j) := by
      rw [← μ.row_eq_prod]; rfl
    rw [hrow, Finset.sum_product, Finset.sum_singleton]
    simp only [YoungDiagram.cellContent_def]
  have hcard : ∑ j ∈ Finset.range R₀, μ.rowLen j = μ.card := by
    rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [μ.rowLen_eq_card, YoungDiagram.row]
  rw [hdiff, himg_sum, hico_sum, htele, Finset.sum_add_distrib, ← Int.cast_sum, hcontent,
    ← Finset.mul_sum, ← Nat.cast_sum, hcard]

/-- Fermionic realization of $\widehat{E}_1 = [\widehat{W}_0, J_{-1}]$ in $\mathfrak{gl}(\infty)$:
$\widehat{E}_1^{\mathrm{ferm}} = [\widehat{W}_0^{\mathrm{ferm}}, J_{-1}]$. -/
def fermEOne (N : R) : Module.End R (LaurentSeries.FermionFock R) :=
  ⁅fermWZero R N, LaurentSeries.fermJ R (-1)⁆

/-- Fermionic realization of $\widehat{W}_{-1} = [\widehat{W}_0, \widehat{E}_1]$ in
$\mathfrak{gl}(\infty)$. -/
def fermWNegOne (N : R) : Module.End R (LaurentSeries.FermionFock R) :=
  ⁅fermWZero R N, fermEOne R N⁆

/-- Fermionic realization of $\widehat{W}_{-2} = [\widehat{W}_{-1}, \widehat{E}_1]$ in
$\mathfrak{gl}(\infty)$. -/
def fermWNegTwo (N : R) : Module.End R (LaurentSeries.FermionFock R) :=
  ⁅fermWNegOne R N, fermEOne R N⁆

/-- Fermionic realization of the hierarchy $\widehat{W}_{-n}$ in $\mathfrak{gl}(\infty)$
(Eq. (5)). -/
def fermWNeg (N : R) : ℕ → Module.End R (LaurentSeries.FermionFock R)
  | 0 => fermWZero R N
  | 1 => fermWNegOne R N
  | 2 => fermWNegTwo R N
  | n + 3 => algebraMap ℚ R ((n + 2 : ℕ) : ℚ)⁻¹ • ⁅fermWNegOne R N, fermWNeg N (n + 2)⁆

@[simp] lemma fermWNeg_zero (N : R) : fermWNeg R N 0 = fermWZero R N := by rfl

@[simp] lemma fermWNeg_one (N : R) : fermWNeg R N 1 = fermWNegOne R N := by rfl

@[simp] lemma fermWNeg_two (N : R) : fermWNeg R N 2 = fermWNegTwo R N := by rfl

lemma fermWNeg_succ (N : R) {n : ℕ} (hn : 2 ≤ n) :
    fermWNeg R N (n + 1) =
      algebraMap ℚ R (n : ℚ)⁻¹ • ⁅fermWNegOne R N, fermWNeg R N n⁆ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_assoc k 2 1, fermWNeg]

theorem fermWZero_bosonToFermion (N : R) (p : MvPolynomial ℕ+ R) :
    fermWZero R N (bosonToFermion R p) = bosonToFermion R (wZero R N p) := by
  suffices hschur : ∀ (d : ℕ) (lam : d.Partition),
      fermWZero R N (bosonToFermion R (timeSchur R lam)) =
        bosonToFermion R (wZero R N (timeSchur R lam)) by
    conv_lhs =>
      rw [eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul, hschur]
    conv_rhs =>
      rw [eq_sum_timeSchurCoeff_smul_timeSchur R p le_rfl]
      simp only [map_sum, map_smul]
  intro d lam
  rw [bosonToFermion_timeSchur, fermWZero_single_mayaOfYoungDiagram, YoungDiagram.card_ofPartition,
    wZero_timeSchur, map_smul, bosonToFermion_timeSchur]

theorem fermEOne_bosonToFermion (N : R) (p : MvPolynomial ℕ+ R) :
    fermEOne R N (bosonToFermion R p) = bosonToFermion R (eOne R N p) := by
  rw [fermEOne, eOne_eq_lie_wZero_timeMul]
  change (fermWZero R N * LaurentSeries.fermJ R (-1) -
      LaurentSeries.fermJ R (-1) * fermWZero R N) (bosonToFermion R p) =
    bosonToFermion R ((wZero R N * timeMul R 1 - timeMul R 1 * wZero R N) p)
  rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    mul_apply_eq_comp, mul_apply_eq_comp, map_sub]
  have hJ : ∀ q, LaurentSeries.fermJ R (-1) (bosonToFermion R q) =
      bosonToFermion R (timeMul R 1 q) := fun q ↦ by
    have h1 : timeMul R 1 q = timePsumMul R 1 q := by
      simp [timeMul_apply, timePsumMul_apply, timePsum_def]
    rw [h1]
    simpa only [PNat.one_coe, Nat.cast_one] using fermJ_neg_bosonToFermion R 1 q
  rw [hJ, fermWZero_bosonToFermion, fermWZero_bosonToFermion, hJ]

theorem fermWNeg_bosonToFermion (N : R) (n : ℕ) (p : MvPolynomial ℕ+ R) :
    fermWNeg R N n (bosonToFermion R p) = bosonToFermion R (wNeg R N n p) := by
  have hlie_int : ∀ (F₁ F₂ : Module.End R (FermionFock R))
      (B₁ B₂ : Module.End R (MvPolynomial ℕ+ R)),
      (∀ q, F₁ (bosonToFermion R q) = bosonToFermion R (B₁ q)) →
      (∀ q, F₂ (bosonToFermion R q) = bosonToFermion R (B₂ q)) →
      ∀ q, ⁅F₁, F₂⁆ (bosonToFermion R q) = bosonToFermion R (⁅B₁, B₂⁆ q) := by
    intro F₁ F₂ B₁ B₂ h1 h2 q
    change (F₁ * F₂ - F₂ * F₁) (bosonToFermion R q) =
      bosonToFermion R ((B₁ * B₂ - B₂ * B₁) q)
    rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, mul_apply_eq_comp, h2, h1, h1, h2, map_sub]
  have h1 : ∀ q, fermWNegOne R N (bosonToFermion R q) = bosonToFermion R (wNegOne R N q) :=
    fun q ↦ by
      rw [fermWNegOne, wNegOne_def]
      exact hlie_int (fermWZero R N) (fermEOne R N) (wZero R N) (eOne R N)
        (fermWZero_bosonToFermion R N) (fermEOne_bosonToFermion R N) q
  match n with
  | 0 => rw [fermWNeg_zero, wNeg_zero]; exact fermWZero_bosonToFermion R N p
  | 1 => rw [fermWNeg_one, wNeg_one]; exact h1 p
  | 2 =>
    rw [fermWNeg_two, wNeg_two, fermWNegTwo, wNegTwo_def]
    exact hlie_int (fermWNegOne R N) (fermEOne R N) (wNegOne R N) (eOne R N) h1
      (fermEOne_bosonToFermion R N) p
  | k + 3 =>
    have ih := fun q ↦ fermWNeg_bosonToFermion N (k + 2) q
    rw [fermWNeg_succ R N (by omega : 2 ≤ k + 2), wNeg_succ R N (by omega : 2 ≤ k + 2),
      LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
      hlie_int (fermWNegOne R N) (fermWNeg R N (k + 2)) (wNegOne R N) (wNeg R N (k + 2)) h1 ih p]

end FermionWAndPhi

end Papers.arxiv_2212_10952
