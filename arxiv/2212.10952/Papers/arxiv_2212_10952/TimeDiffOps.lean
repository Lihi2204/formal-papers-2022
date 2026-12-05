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

public import Mathlib.Algebra.Lie.OfAssociative
public import Papers.arxiv_2212_10952.SymmetricTime

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Time-Variable Differential Operators and Weighted Homogeneity

Establishes the elementary differential and multiplication operators on $R[{\bf t}] = R[t_1,
t_2, \dots]$, the finite variable-support cutoff machinery `polyMaxVar` / `pnatIcc`, the
building-block operators `cutJoinA`, `cutJoinB`, `eulerOp`, and `shiftDerivOp`, their basic
commutators, and weighted homogeneity degree accounting (`OpWeightedDeg` with $\deg t_k =
-\deg \partial_k = k$).

## Source correspondence

`MM.tex` (`arXiv:2212.10952v1`), Section 2: building blocks of
Eqs. (1)–(3) and homogeneity degree rule ($\deg t_k = -\deg \partial/\partial t_k = k$).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10952

open Finset MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Basic differential and multiplication operators on `R[t]` -/

section BasicTimeOps

variable (R : Type*) [CommRing R]

/-- Partial derivative $\partial/\partial t_k$ as an `R`-linear endomorphism of `R[t]`. -/
def timeDeriv (k : ℕ+) : Module.End R (MvPolynomial ℕ+ R) :=
  (MvPolynomial.pderiv k).toLinearMap

lemma timeDeriv_def (k : ℕ+) : timeDeriv R k = (MvPolynomial.pderiv k).toLinearMap := by rfl

@[simp] theorem timeDeriv_apply (k : ℕ+) (p : MvPolynomial ℕ+ R) :
    timeDeriv R k p = MvPolynomial.pderiv k p := by rfl

/-- Left multiplication by $t_k$ as an `R`-linear endomorphism of `R[t]`. -/
def timeMul (k : ℕ+) : Module.End R (MvPolynomial ℕ+ R) :=
  LinearMap.mulLeft R (MvPolynomial.X k)

lemma timeMul_def (k : ℕ+) : timeMul R k = LinearMap.mulLeft R (MvPolynomial.X k) := by rfl

@[simp] theorem timeMul_apply (k : ℕ+) (p : MvPolynomial ℕ+ R) :
    timeMul R k p = MvPolynomial.X k * p := by rfl

/-- Left multiplication by $p_k = k t_k$ as an `R`-linear endomorphism of `R[t]`. -/
def timePsumMul (k : ℕ+) : Module.End R (MvPolynomial ℕ+ R) :=
  LinearMap.mulLeft R (timePsum R k)

lemma timePsumMul_def (k : ℕ+) : timePsumMul R k = LinearMap.mulLeft R (timePsum R k) := by rfl

@[simp] theorem timePsumMul_apply (k : ℕ+) (p : MvPolynomial ℕ+ R) :
    timePsumMul R k p = timePsum R k * p := by rfl

@[simp] theorem pderiv_timePsum (r s : ℕ+) :
    MvPolynomial.pderiv r (timePsum R s) =
      if r = s then MvPolynomial.C ((s : ℕ) : R) else 0 := by
  rw [timePsum_def, Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_X, Pi.single_apply]
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs, Ne.symm hrs]

end BasicTimeOps

/-! ### 2. Finite variable-index cutoffs and `polyMaxVar` -/

section CutoffHelpers

/-- Finset of positive integers `{1, ..., B}`. -/
def pnatIcc (B : ℕ) : Finset ℕ+ :=
  (Finset.range B).image Nat.succPNat

lemma mem_pnatIcc_iff {B : ℕ} {k : ℕ+} : k ∈ pnatIcc B ↔ (k : ℕ) ≤ B := by
  simp only [pnatIcc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact hr
  · intro hk
    refine ⟨(k : ℕ) - 1, ?_, ?_⟩
    · have := k.pos; omega
    · exact PNat.coe_injective (by simp [Nat.succPNat]; have := k.pos; omega)

lemma mem_pnatIcc_of_le {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) {k : ℕ+} (hk : k ∈ pnatIcc B₁) :
    k ∈ pnatIcc B₂ :=
  mem_pnatIcc_iff.mpr ((mem_pnatIcc_iff.mp hk).trans h)

lemma pnatIcc_succ (B : ℕ) :
    pnatIcc (B + 1) = insert 1 ((pnatIcc B).image (· + 1)) := by
  ext a
  simp only [mem_pnatIcc_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro ha
    by_cases ha1 : a = 1
    · exact Or.inl ha1
    · refine Or.inr ⟨Nat.succPNat ((a : ℕ) - 2), ?_, ?_⟩
      · have := a.pos
        have h1 : (a : ℕ) ≠ 1 := fun h ↦ ha1 (PNat.coe_injective h)
        simp [Nat.succPNat]; omega
      · apply PNat.coe_injective
        have := a.pos
        have h1 : (a : ℕ) ≠ 1 := fun h ↦ ha1 (PNat.coe_injective h)
        simp only [PNat.add_coe, PNat.one_coe, Nat.succPNat_coe]
        omega
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · simp
    · simp only [PNat.add_coe, PNat.one_coe]; omega

lemma one_notMem_image_add_one (s : Finset ℕ+) : 1 ∉ s.image (· + 1) := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
  have h1 := congrArg PNat.val hk
  simp only [PNat.add_coe, PNat.one_coe] at h1
  have := k.pos; omega

lemma add_one_injective : Function.Injective (fun k : ℕ+ ↦ k + 1) := by
  intro a b h
  exact PNat.coe_injective (by
    have := congrArg PNat.val h
    simp only [PNat.add_coe, PNat.one_coe] at this; omega)

/-- Positive integer `k + m - 1`. -/
def pnatAddSubOne (k m : ℕ+) : ℕ+ :=
  Nat.succPNat ((k : ℕ) + (m : ℕ) - 2)

@[simp] lemma pnatAddSubOne_val (k m : ℕ+) :
    ((pnatAddSubOne k m : ℕ+) : ℕ) = (k : ℕ) + (m : ℕ) - 1 := by
  have hk := k.pos
  have hm := m.pos
  simp [pnatAddSubOne, Nat.succPNat]
  omega

lemma pnatAddSubOne_one_left (m : ℕ+) : pnatAddSubOne 1 m = m :=
  PNat.coe_injective (by simp)

lemma pnatAddSubOne_one_right (k : ℕ+) : pnatAddSubOne k 1 = k :=
  PNat.coe_injective (by simp)

lemma pnatAddSubOne_eq_iff (k m r : ℕ+) :
    pnatAddSubOne k m = r ↔ (k : ℕ) + (m : ℕ) = (r : ℕ) + 1 := by
  have hk := k.pos
  have hm := m.pos
  have hr := r.pos
  rw [← PNat.coe_inj, pnatAddSubOne_val]
  omega

/-- Largest variable index appearing in monomial `α`. -/
def monMaxVar (α : ℕ+ →₀ ℕ) : ℕ :=
  α.support.sup PNat.val

/-- Largest variable index appearing in polynomial `p`. -/
def polyMaxVar (R : Type*) [CommRing R] (p : MvPolynomial ℕ+ R) : ℕ :=
  p.support.sup (fun α ↦ monMaxVar α)

lemma le_monMaxVar {α : ℕ+ →₀ ℕ} {k : ℕ+} (hk : k ∈ α.support) :
    (k : ℕ) ≤ monMaxVar α :=
  Finset.le_sup (f := PNat.val) hk

lemma monMaxVar_le_polyMaxVar {R : Type*} [CommRing R] {p : MvPolynomial ℕ+ R}
    {α : ℕ+ →₀ ℕ} (hα : α ∈ p.support) : monMaxVar α ≤ polyMaxVar R p :=
  Finset.le_sup (f := fun β ↦ monMaxVar β) hα

private lemma monMaxVar_add_le (α β : ℕ+ →₀ ℕ) :
    monMaxVar (α + β) ≤ max (monMaxVar α) (monMaxVar β) := by
  refine Finset.sup_le fun k hk ↦ ?_
  rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
  · exact (le_monMaxVar h).trans (le_max_left _ _)
  · exact (le_monMaxVar h).trans (le_max_right _ _)

private lemma monMaxVar_single (k : ℕ+) (n : ℕ) : monMaxVar (Finsupp.single k n) ≤ (k : ℕ) := by
  refine Finset.sup_le fun j hj ↦ ?_
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hj)]

private lemma monMaxVar_tsub_le (α : ℕ+ →₀ ℕ) (k : ℕ+) :
    monMaxVar (α - Finsupp.single k 1) ≤ monMaxVar α := by
  refine Finset.sup_le fun j hj ↦ le_monMaxVar ?_
  rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hj
  rw [Finsupp.mem_support_iff]
  omega

lemma polyMaxVar_add_le (R : Type*) [CommRing R] (p q : MvPolynomial ℕ+ R) :
    polyMaxVar R (p + q) ≤ max (polyMaxVar R p) (polyMaxVar R q) := by
  refine Finset.sup_le fun α hα ↦ ?_
  rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h | h
  · exact (monMaxVar_le_polyMaxVar h).trans (le_max_left _ _)
  · exact (monMaxVar_le_polyMaxVar h).trans (le_max_right _ _)

lemma polyMaxVar_sum_le {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial ℕ+ R) {B : ℕ} (h : ∀ i ∈ s, polyMaxVar R (f i) ≤ B) :
    polyMaxVar R (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polyMaxVar]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (polyMaxVar_add_le R _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)

private lemma mem_support_of_mem_support_smul {R : Type*} [CommRing R] {c : R}
    {p : MvPolynomial ℕ+ R} {α : ℕ+ →₀ ℕ} (hα : α ∈ (c • p).support) : α ∈ p.support := by
  rw [MvPolynomial.mem_support_iff] at hα ⊢
  intro h0
  apply hα
  rw [MvPolynomial.coeff_smul, h0, smul_zero]

lemma polyMaxVar_smul_le (R : Type*) [CommRing R] (c : R) (p : MvPolynomial ℕ+ R) :
    polyMaxVar R (c • p) ≤ polyMaxVar R p :=
  Finset.sup_le fun _ hα ↦ monMaxVar_le_polyMaxVar (mem_support_of_mem_support_smul hα)

lemma polyMaxVar_C (R : Type*) [CommRing R] (c : R) :
    polyMaxVar R (MvPolynomial.C c) = 0 := by
  classical
  refine le_antisymm ?_ (Nat.zero_le _)
  refine Finset.sup_le fun α hα ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hα
  split_ifs at hα with h
  · subst h; simp [monMaxVar]
  · exact absurd rfl hα

lemma polyMaxVar_X (R : Type*) [CommRing R] (k : ℕ+) :
    polyMaxVar R (MvPolynomial.X k) ≤ (k : ℕ) := by
  classical
  refine Finset.sup_le fun α hα ↦ ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hα
  split_ifs at hα with h
  · rw [← h]; exact monMaxVar_single k 1
  · exact absurd rfl hα

lemma polyMaxVar_timePsum (R : Type*) [CommRing R] (k : ℕ+) :
    polyMaxVar R (timePsum R k) ≤ (k : ℕ) := by
  rw [timePsum_def]
  exact (polyMaxVar_smul_le R _ _).trans (polyMaxVar_X R k)

lemma polyMaxVar_mul_le (R : Type*) [CommRing R] (p q : MvPolynomial ℕ+ R) :
    polyMaxVar R (p * q) ≤ max (polyMaxVar R p) (polyMaxVar R q) := by
  classical
  refine Finset.sup_le fun β hβ ↦ ?_
  have hmem := Finset.mem_of_subset (MvPolynomial.support_mul p q) hβ
  rcases Finset.mem_add.mp hmem with ⟨α₁, hα₁, α₂, hα₂, rfl⟩
  exact (monMaxVar_add_le α₁ α₂).trans
    (max_le ((monMaxVar_le_polyMaxVar hα₁).trans (le_max_left _ _))
      ((monMaxVar_le_polyMaxVar hα₂).trans (le_max_right _ _)))

lemma polyMaxVar_pderiv_le (R : Type*) [CommRing R] (k : ℕ+)
    (p : MvPolynomial ℕ+ R) :
    polyMaxVar R (MvPolynomial.pderiv k p) ≤ polyMaxVar R p := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine polyMaxVar_sum_le p.support _ fun α hα ↦ ?_
  rw [MvPolynomial.pderiv_monomial]
  refine Finset.sup_le fun β hβ ↦ ?_
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hβ)]
  exact (monMaxVar_tsub_le α k).trans (monMaxVar_le_polyMaxVar hα)

lemma pderiv_monomial_eq_zero_of_lt {R : Type*} [CommRing R] {α : ℕ+ →₀ ℕ} {k : ℕ+}
    (hk : monMaxVar α < (k : ℕ)) (c : R) :
    MvPolynomial.pderiv k (MvPolynomial.monomial α c) = 0 := by
  rw [MvPolynomial.pderiv_monomial]
  by_cases hmem : k ∈ α.support
  · exfalso; have := le_monMaxVar hmem; omega
  · rw [Finsupp.notMem_support_iff.mp hmem, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero]

lemma pderiv_eq_zero_of_lt {R : Type*} [CommRing R] {p : MvPolynomial ℕ+ R} {k : ℕ+}
    (hk : polyMaxVar R p < (k : ℕ)) : MvPolynomial.pderiv k p = 0 := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_eq_zero fun α hα ↦ pderiv_monomial_eq_zero_of_lt ?_ _
  have hle := monMaxVar_le_polyMaxVar hα
  omega

end CutoffHelpers

/-! ### 3. Cut, join, Euler, and shift-derivative operators -/

section BuildingBlocks

private def mkMonomialEnd (R : Type*) [CommRing R]
    (f : (ℕ+ →₀ ℕ) → MvPolynomial ℕ+ R) : Module.End R (MvPolynomial ℕ+ R) where
  toFun p := ∑ α ∈ p.support, p.coeff α • f α
  map_add' p q := by
    classical
    have hp : ∑ α ∈ p.support, p.coeff α • f α =
        ∑ α ∈ p.support ∪ q.support, p.coeff α • f α :=
      Finset.sum_subset Finset.subset_union_left fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    have hq : ∑ α ∈ q.support, q.coeff α • f α =
        ∑ α ∈ p.support ∪ q.support, q.coeff α • f α :=
      Finset.sum_subset Finset.subset_union_right fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    have hpq : ∑ α ∈ (p + q).support, (p + q).coeff α • f α =
        ∑ α ∈ p.support ∪ q.support, (p + q).coeff α • f α :=
      Finset.sum_subset MvPolynomial.support_add fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [hp, hq, hpq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← add_smul]
    simp [AddMonoidAlgebra.coeff_add]
  map_smul' c p := by
    classical
    have hcp : ∑ α ∈ (c • p).support, (c • p).coeff α • f α =
        ∑ α ∈ p.support, (c • p).coeff α • f α :=
      Finset.sum_subset (fun _ hα ↦ mem_support_of_mem_support_smul hα) fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hα, zero_smul]
    rw [hcp, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

private lemma mkMonomialEnd_apply (R : Type*) [CommRing R]
    (f : (ℕ+ →₀ ℕ) → MvPolynomial ℕ+ R) (p : MvPolynomial ℕ+ R) :
    mkMonomialEnd R f p = ∑ α ∈ p.support, p.coeff α • f α := by
  rfl

section EulerShiftBlocks

variable (R : Type*) [CommRing R]

private lemma sum_coeff_smul_mul_pderiv (p a : MvPolynomial ℕ+ R) (j : ℕ+) :
    ∑ α ∈ p.support, p.coeff α • (a * MvPolynomial.pderiv j (monomial α (1 : R))) =
      a * MvPolynomial.pderiv j p := by
  simp_rw [← mul_smul_comm, ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [p.as_sum, map_sum]
  have hs : ∀ α : ℕ+ →₀ ℕ,
      MvPolynomial.monomial α (p.coeff α) = p.coeff α • MvPolynomial.monomial α (1 : R) :=
    fun α ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hs α, Derivation.map_smul]

/-- Weighted Euler operator $\sum_{k \ge 1} p_k \partial_k = \sum_{k \ge 1} k t_k \partial_k$. -/
def eulerOp : Module.End R (MvPolynomial ℕ+ R) :=
  mkMonomialEnd R fun α : ℕ+ →₀ ℕ ↦
    ∑ k ∈ pnatIcc (monMaxVar α), timePsum R k * MvPolynomial.pderiv k (monomial α (1 : R))

/-- Shift-derivative operator $\sum_{k \ge 1} p_{k+1} \partial_k = \sum_{k \ge 1} (k+1) t_{k+1}
\partial_k$. -/
def shiftDerivOp : Module.End R (MvPolynomial ℕ+ R) :=
  mkMonomialEnd R fun α : ℕ+ →₀ ℕ ↦
    ∑ k ∈ pnatIcc (monMaxVar α), timePsum R (k + 1) * MvPolynomial.pderiv k (monomial α (1 : R))

lemma eulerOp_apply_eq_sum (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    eulerOp R p = ∑ k ∈ pnatIcc B, timePsum R k * MvPolynomial.pderiv k p := by
  have hmon : ∀ α ∈ p.support,
      (∑ k ∈ pnatIcc (monMaxVar α), timePsum R k * MvPolynomial.pderiv k (monomial α (1 : R))) =
        ∑ k ∈ pnatIcc B, timePsum R k * MvPolynomial.pderiv k (monomial α (1 : R)) := by
    intro α hα
    refine Finset.sum_subset
      (fun k hk ↦ mem_pnatIcc_of_le ((monMaxVar_le_polyMaxVar hα).trans hB) hk)
      fun k _ hknot ↦ ?_
    have hkgt : monMaxVar α < (k : ℕ) :=
      not_le.mp fun hle ↦ hknot (mem_pnatIcc_iff.mpr hle)
    rw [pderiv_monomial_eq_zero_of_lt hkgt, mul_zero]
  have hp_sum : eulerOp R p = ∑ α ∈ p.support, p.coeff α •
      ∑ k ∈ pnatIcc B, timePsum R k * MvPolynomial.pderiv k (monomial α (1 : R)) := by
    rw [eulerOp, mkMonomialEnd_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hmon α hα]
  rw [hp_sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ sum_coeff_smul_mul_pderiv R p (timePsum R k) k

lemma shiftDerivOp_apply_eq_sum (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    shiftDerivOp R p = ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k p := by
  have hmon : ∀ α ∈ p.support,
      (∑ k ∈ pnatIcc (monMaxVar α),
        timePsum R (k + 1) * MvPolynomial.pderiv k (monomial α (1 : R))) =
        ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k (monomial α (1 : R)) := by
    intro α hα
    refine Finset.sum_subset
      (fun k hk ↦ mem_pnatIcc_of_le ((monMaxVar_le_polyMaxVar hα).trans hB) hk)
      fun k _ hknot ↦ ?_
    have hkgt : monMaxVar α < (k : ℕ) :=
      not_le.mp fun hle ↦ hknot (mem_pnatIcc_iff.mpr hle)
    rw [pderiv_monomial_eq_zero_of_lt hkgt, mul_zero]
  have hp_sum : shiftDerivOp R p = ∑ α ∈ p.support, p.coeff α •
      ∑ k ∈ pnatIcc B, timePsum R (k + 1) * MvPolynomial.pderiv k (monomial α (1 : R)) := by
    rw [shiftDerivOp, mkMonomialEnd_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hmon α hα]
  rw [hp_sum]
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ sum_coeff_smul_mul_pderiv R p (timePsum R (k + 1)) k

lemma lie_eulerOp_timeMul_one : ⁅eulerOp R, timeMul R 1⁆ = timeMul R 1 := by
  refine LinearMap.ext fun p ↦ ?_
  let B := polyMaxVar R p + 1
  have hpB : polyMaxVar R p ≤ B := by omega
  have hx1 : polyMaxVar R (MvPolynomial.X 1) ≤ 1 := by
    simpa using (polyMaxVar_X R 1)
  have hxpB : polyMaxVar R (MvPolynomial.X 1 * p) ≤ B :=
    (polyMaxVar_mul_le R _ _).trans (max_le (hx1.trans (by omega)) hpB)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, timeMul_apply,
    eulerOp_apply_eq_sum R _ hxpB, eulerOp_apply_eq_sum R _ hpB, timeMul_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  have h1mem : (1 : ℕ+) ∈ pnatIcc B := mem_pnatIcc_iff.mpr (by simp [B])
  have hterm : ∀ k ∈ pnatIcc B,
      timePsum R k * MvPolynomial.pderiv k (MvPolynomial.X 1 * p) -
        MvPolynomial.X 1 * (timePsum R k * MvPolynomial.pderiv k p) =
        if k = 1 then MvPolynomial.X 1 * p else 0 := fun k _ ↦ by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply]
    by_cases hk : k = 1
    · subst hk; simp [timePsum_def]; ring
    · simp [hk, Ne.symm hk]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left h1mem]

lemma lie_eulerOp_shiftDerivOp : ⁅eulerOp R, shiftDerivOp R⁆ = shiftDerivOp R := by
  refine LinearMap.ext fun p ↦ ?_
  let B := polyMaxVar R p + 1
  have hpB : polyMaxVar R p ≤ B := by omega
  have hspB : polyMaxVar R (shiftDerivOp R p) ≤ B := by
    rw [shiftDerivOp_apply_eq_sum R p (le_rfl : polyMaxVar R p ≤ polyMaxVar R p)]
    refine polyMaxVar_sum_le _ _ fun k hk ↦ (polyMaxVar_mul_le R _ _).trans ?_
    exact max_le ((polyMaxVar_timePsum R (k + 1)).trans (by
      have := mem_pnatIcc_iff.mp hk; simp only [PNat.add_coe, PNat.one_coe]; omega))
      ((polyMaxVar_pderiv_le R k p).trans hpB)
  have hepB : polyMaxVar R (eulerOp R p) ≤ B := by
    rw [eulerOp_apply_eq_sum R p hpB]
    refine polyMaxVar_sum_le _ _ fun k hk ↦ (polyMaxVar_mul_le R _ _).trans ?_
    exact max_le ((polyMaxVar_timePsum R k).trans (mem_pnatIcc_iff.mp hk))
      ((polyMaxVar_pderiv_le R k p).trans hpB)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    eulerOp_apply_eq_sum R _ hspB, shiftDerivOp_apply_eq_sum R _ hpB,
    shiftDerivOp_apply_eq_sum R _ hepB, eulerOp_apply_eq_sum R _ hpB]
  simp_rw [map_sum, MvPolynomial.pderiv_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B, timePsum R k *
      (MvPolynomial.pderiv k (timePsum R (r + 1)) * MvPolynomial.pderiv r p +
        timePsum R (r + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv r p))) =
      (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
        timePsum R k * MvPolynomial.pderiv k (timePsum R (r + 1)) * MvPolynomial.pderiv r p) +
      ∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
        timePsum R k * timePsum R (r + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv r p) := by
    simp_rw [mul_add, mul_assoc, Finset.sum_add_distrib]
  have h2 : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B, timePsum R (r + 1) *
      (MvPolynomial.pderiv r (timePsum R k) * MvPolynomial.pderiv k p +
        timePsum R k * MvPolynomial.pderiv r (MvPolynomial.pderiv k p))) =
      (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
        timePsum R (r + 1) * MvPolynomial.pderiv r (timePsum R k) * MvPolynomial.pderiv k p) +
      ∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
        timePsum R (r + 1) * timePsum R k * MvPolynomial.pderiv r (MvPolynomial.pderiv k p) := by
    simp_rw [mul_add, mul_assoc, Finset.sum_add_distrib]
  rw [h1, h2]
  have hcancel : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
      timePsum R k * timePsum R (r + 1) * MvPolynomial.pderiv k (MvPolynomial.pderiv r p)) =
      ∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
        timePsum R (r + 1) * timePsum R k * MvPolynomial.pderiv r (MvPolynomial.pderiv k p) :=
    Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [MvPolynomial.pderiv_comm k r, mul_comm (timePsum R k)]
  rw [hcancel, add_sub_add_right_eq_sub]
  have hL : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
      timePsum R k * MvPolynomial.pderiv k (timePsum R (r + 1)) * MvPolynomial.pderiv r p) =
      ∑ r ∈ pnatIcc B, ((r + 1 : ℕ) : R) • (timePsum R (r + 1) * MvPolynomial.pderiv r p) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    by_cases hrp : r + 1 ∈ pnatIcc B
    · have hterm : ∀ k ∈ pnatIcc B,
          timePsum R k * MvPolynomial.pderiv k (timePsum R (r + 1)) * MvPolynomial.pderiv r p =
            if k = r + 1 then
              ((r + 1 : ℕ) : R) • (timePsum R (r + 1) * MvPolynomial.pderiv r p)
            else 0 := fun k _ ↦ by
        rw [pderiv_timePsum]
        split_ifs with hk
        · subst hk
          simp only [PNat.add_coe, PNat.one_coe, smul_eq_C_mul]
          ring
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hrp]
    · have hrB : (r : ℕ) = B := by
        have h1 := mem_pnatIcc_iff.mp hr
        have h2 : ¬ ((r + 1 : ℕ+) : ℕ) ≤ B := fun h ↦ hrp (mem_pnatIcc_iff.mpr h)
        simp only [PNat.add_coe, PNat.one_coe] at h2; omega
      rw [pderiv_eq_zero_of_lt (by omega : polyMaxVar R p < (r : ℕ))]; simp
  have hR : (∑ r ∈ pnatIcc B, ∑ k ∈ pnatIcc B,
      timePsum R (r + 1) * MvPolynomial.pderiv r (timePsum R k) * MvPolynomial.pderiv k p) =
      ∑ r ∈ pnatIcc B, ((r : ℕ) : R) • (timePsum R (r + 1) * MvPolynomial.pderiv r p) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hterm : ∀ k ∈ pnatIcc B,
        timePsum R (r + 1) * MvPolynomial.pderiv r (timePsum R k) * MvPolynomial.pderiv k p =
          if k = r then
            ((r : ℕ) : R) • (timePsum R (r + 1) * MvPolynomial.pderiv r p)
          else 0 := fun k _ ↦ by
      rw [pderiv_timePsum]
      by_cases hk : k = r
      · subst hk
        simp only [ite_true, smul_eq_C_mul]
        ring
      · simp [hk, Ne.symm hk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hr]
  rw [hL, hR, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [← sub_smul, Nat.cast_add, Nat.cast_one, add_sub_cancel_left, one_smul]

end EulerShiftBlocks

section CutJoinBlocks

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Joining term $\frac{1}{2} \sum_{k,m \ge 1} p_k p_m \partial_{k+m}$ of $\widehat{W}_0$. -/
def cutJoinA : Module.End R (MvPolynomial ℕ+ R) :=
  mkMonomialEnd R fun α : ℕ+ →₀ ℕ ↦
    algebraMap ℚ R (2 : ℚ)⁻¹ •
      ∑ k ∈ pnatIcc (monMaxVar α), ∑ m ∈ pnatIcc (monMaxVar α),
        timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) (monomial α (1 : R))

/-- Cutting term $\frac{1}{2} \sum_{k,m \ge 1} p_{k+m} \partial_k \partial_m$ of
$\widehat{W}_0$. -/
def cutJoinB : Module.End R (MvPolynomial ℕ+ R) :=
  mkMonomialEnd R fun α : ℕ+ →₀ ℕ ↦
    algebraMap ℚ R (2 : ℚ)⁻¹ •
      ∑ k ∈ pnatIcc (monMaxVar α), ∑ m ∈ pnatIcc (monMaxVar α),
        timePsum R (k + m) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (monomial α (1 : R)))

lemma cutJoinA_apply_eq_sum (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    cutJoinA R p =
      algebraMap ℚ R (2 : ℚ)⁻¹ •
        ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
          timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) p := by
  have hmon : ∀ α ∈ p.support,
      (∑ k ∈ pnatIcc (monMaxVar α), ∑ m ∈ pnatIcc (monMaxVar α),
        timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) (monomial α (1 : R))) =
      ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) (monomial α (1 : R)) := by
    intro α hα
    have hαB := (monMaxVar_le_polyMaxVar hα).trans hB
    refine Finset.sum_subset (fun k hk ↦ mem_pnatIcc_of_le hαB hk) (fun k _ hk ↦ ?_) |>.trans ?_
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hkgt : monMaxVar α < (k : ℕ) :=
        not_le.mp fun hle ↦ hk (mem_pnatIcc_iff.mpr hle)
      have hkm : monMaxVar α < ((k + m : ℕ+) : ℕ) := by
        simp only [PNat.add_coe]; have := m.pos; omega
      rw [pderiv_monomial_eq_zero_of_lt hkm, mul_zero]
    · refine Finset.sum_congr rfl fun k _ ↦
        Finset.sum_subset (fun m hm ↦ mem_pnatIcc_of_le hαB hm) fun m _ hm ↦ ?_
      have hmgt : monMaxVar α < (m : ℕ) :=
        not_le.mp fun hle ↦ hm (mem_pnatIcc_iff.mpr hle)
      have hkm : monMaxVar α < ((k + m : ℕ+) : ℕ) := by
        simp only [PNat.add_coe]; have := k.pos; omega
      rw [pderiv_monomial_eq_zero_of_lt hkm, mul_zero]
  have hp_sum : cutJoinA R p = ∑ α ∈ p.support, p.coeff α •
      (algebraMap ℚ R (2 : ℚ)⁻¹ • ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R k * timePsum R m * MvPolynomial.pderiv (k + m) (monomial α (1 : R))) := by
    rw [cutJoinA, mkMonomialEnd_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hmon α hα]
  rw [hp_sum]
  simp_rw [smul_comm _ (algebraMap ℚ R (2 : ℚ)⁻¹), ← Finset.smul_sum]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦
    sum_coeff_smul_mul_pderiv R p (timePsum R k * timePsum R m) (k + m)

lemma cutJoinB_apply_eq_sum (p : MvPolynomial ℕ+ R) {B : ℕ} (hB : polyMaxVar R p ≤ B) :
    cutJoinB R p =
      algebraMap ℚ R (2 : ℚ)⁻¹ •
        ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
          timePsum R (k + m) * MvPolynomial.pderiv k (MvPolynomial.pderiv m p) := by
  have hmon : ∀ α ∈ p.support,
      (∑ k ∈ pnatIcc (monMaxVar α), ∑ m ∈ pnatIcc (monMaxVar α),
        timePsum R (k + m) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (monomial α (1 : R)))) =
      ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R (k + m) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (monomial α (1 : R))) := by
    intro α hα
    have hαB := (monMaxVar_le_polyMaxVar hα).trans hB
    refine Finset.sum_subset (fun k hk ↦ mem_pnatIcc_of_le hαB hk) (fun k _ hk ↦ ?_) |>.trans ?_
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hkgt : monMaxVar α < (k : ℕ) :=
        not_le.mp fun hle ↦ hk (mem_pnatIcc_iff.mpr hle)
      rw [MvPolynomial.pderiv_comm k m, pderiv_monomial_eq_zero_of_lt hkgt, map_zero, mul_zero]
    · refine Finset.sum_congr rfl fun k _ ↦
        Finset.sum_subset (fun m hm ↦ mem_pnatIcc_of_le hαB hm) fun m _ hm ↦ ?_
      have hmgt : monMaxVar α < (m : ℕ) :=
        not_le.mp fun hle ↦ hm (mem_pnatIcc_iff.mpr hle)
      rw [pderiv_monomial_eq_zero_of_lt hmgt, map_zero, mul_zero]
  have hp_sum : cutJoinB R p = ∑ α ∈ p.support, p.coeff α •
      (algebraMap ℚ R (2 : ℚ)⁻¹ • ∑ k ∈ pnatIcc B, ∑ m ∈ pnatIcc B,
        timePsum R (k + m) *
          MvPolynomial.pderiv k (MvPolynomial.pderiv m (monomial α (1 : R)))) := by
    rw [cutJoinB, mkMonomialEnd_apply]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [hmon α hα]
  rw [hp_sum]
  simp_rw [smul_comm _ (algebraMap ℚ R (2 : ℚ)⁻¹), ← Finset.smul_sum]
  congr 1
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp_rw [← mul_smul_comm, ← Finset.mul_sum]
  congr 1
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  have hs : ∀ α : ℕ+ →₀ ℕ,
      MvPolynomial.monomial α (p.coeff α) = p.coeff α • MvPolynomial.monomial α (1 : R) :=
    fun α ↦ by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hs α, Derivation.map_smul, Derivation.map_smul]

end CutJoinBlocks

end BuildingBlocks

/-! ### 4. Weighted homogeneity of operators ($\deg t_k = -\deg \partial_k = k$) -/

section WeightedHomogeneity

variable (R : Type*) [CommRing R]

private lemma isWeightedHomogeneous_smul {m : ℕ} (c : R) {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) :
    (c • p).IsWeightedHomogeneous PNat.val m := by
  intro α hα
  apply hp
  intro h0
  apply hα
  rw [MvPolynomial.coeff_smul, h0, smul_zero]

/-- An `R`-linear endomorphism `T` of $R[{\bf t}]$ has weighted operator degree `d : ℕ` (with
$\deg t_k = -\deg \partial_k = k$) if it maps weight-`m` polynomials to weight-`(m + d)`
polynomials for every `m : ℕ`. -/
def OpWeightedDeg (d : ℕ) (T : Module.End R (MvPolynomial ℕ+ R)) : Prop :=
  ∀ ⦃m : ℕ⦄ ⦃p : MvPolynomial ℕ+ R⦄,
    p.IsWeightedHomogeneous PNat.val m → (T p).IsWeightedHomogeneous PNat.val (m + d)

lemma opWeightedDeg_def (d : ℕ) (T : Module.End R (MvPolynomial ℕ+ R)) :
    OpWeightedDeg R d T ↔ ∀ ⦃m : ℕ⦄ ⦃p : MvPolynomial ℕ+ R⦄,
      p.IsWeightedHomogeneous PNat.val m → (T p).IsWeightedHomogeneous PNat.val (m + d) := by
  rfl

lemma opWeightedDeg_add {d : ℕ} {T₁ T₂ : Module.End R (MvPolynomial ℕ+ R)}
    (h₁ : OpWeightedDeg R d T₁) (h₂ : OpWeightedDeg R d T₂) :
    OpWeightedDeg R d (T₁ + T₂) := fun _ _ hp ↦
  (h₁ hp).add (h₂ hp)

lemma opWeightedDeg_smul {d : ℕ} (c : R) {T : Module.End R (MvPolynomial ℕ+ R)}
    (h : OpWeightedDeg R d T) :
    OpWeightedDeg R d (c • T) := fun _ _ hp ↦
  isWeightedHomogeneous_smul R c (h hp)

lemma opWeightedDeg_lie {d₁ d₂ : ℕ} {T₁ T₂ : Module.End R (MvPolynomial ℕ+ R)}
    (h₁ : OpWeightedDeg R d₁ T₁) (h₂ : OpWeightedDeg R d₂ T₂) :
    OpWeightedDeg R (d₁ + d₂) ⁅T₁, T₂⁆ := by
  intro m p hp
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
  have h12 : (T₁ (T₂ p)).IsWeightedHomogeneous PNat.val (m + (d₁ + d₂)) := by
    rw [add_comm d₁ d₂, ← add_assoc]
    exact h₁ (h₂ hp)
  have h21 : (T₂ (T₁ p)).IsWeightedHomogeneous PNat.val (m + (d₁ + d₂)) := by
    rw [← add_assoc]
    exact h₂ (h₁ hp)
  exact h12.sub h21

lemma isWeightedHomogeneous_timePsum (k : ℕ+) :
    (timePsum R k).IsWeightedHomogeneous PNat.val (k : ℕ) := by
  rw [timePsum_def]
  exact isWeightedHomogeneous_smul R _ (MvPolynomial.isWeightedHomogeneous_X R PNat.val k)

lemma isWeightedHomogeneous_pderiv {m : ℕ} {p : MvPolynomial ℕ+ R}
    (hp : p.IsWeightedHomogeneous PNat.val m) (k : ℕ+) :
    (MvPolynomial.pderiv k p).IsWeightedHomogeneous PNat.val (m - (k : ℕ)) ∧
      ((m : ℕ) < (k : ℕ) → MvPolynomial.pderiv k p = 0) := by
  by_cases hkm : (k : ℕ) ≤ m
  · refine ⟨hp.pderiv (by omega), fun hlt ↦ absurd hkm (not_le.mpr hlt)⟩
  · have hzero : MvPolynomial.pderiv k p = 0 := by
      conv_lhs => rw [p.as_sum]
      rw [map_sum]
      refine Finset.sum_eq_zero fun α hα ↦ ?_
      have hwt : Finsupp.weight PNat.val α = m := hp (MvPolynomial.mem_support_iff.mp hα)
      rw [MvPolynomial.pderiv_monomial]
      by_cases hkα : k ∈ α.support
      · exfalso
        have hkwt : (k : ℕ) ≤ Finsupp.weight PNat.val α := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          have hkpos : 0 < α k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hkα)
          calc (k : ℕ) ≤ α k • (k : ℕ) := by rw [smul_eq_mul]; exact Nat.le_mul_of_pos_left _ hkpos
            _ ≤ ∑ i ∈ α.support, α i • (i : ℕ) :=
              Finset.single_le_sum (f := fun i ↦ α i • (i : ℕ)) (fun _ _ ↦ Nat.zero_le _) hkα
        omega
      · rw [Finsupp.notMem_support_iff.mp hkα, Nat.cast_zero, mul_zero, MvPolynomial.monomial_zero]
    exact ⟨by rw [hzero]; exact MvPolynomial.isWeightedHomogeneous_zero R PNat.val _, fun _ ↦ hzero⟩

lemma opWeightedDeg_timeMul (k : ℕ+) : OpWeightedDeg R (k : ℕ) (timeMul R k) := by
  intro m p hp
  rw [timeMul_apply, add_comm m (k : ℕ)]
  exact (MvPolynomial.isWeightedHomogeneous_X R PNat.val k).mul hp

lemma opWeightedDeg_cutJoinA [Algebra ℚ R] : OpWeightedDeg R 0 (cutJoinA R) := by
  intro m p hp
  rw [add_zero, cutJoinA_apply_eq_sum R p le_rfl]
  refine isWeightedHomogeneous_smul R _ (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ ↦
    MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun r _ ↦ ?_)
  rcases isWeightedHomogeneous_pderiv R hp (k + r) with ⟨hpd, hzero⟩
  by_cases hle : ((k + r : ℕ+) : ℕ) ≤ m
  · have hm : (k : ℕ) + (r : ℕ) + (m - ((k + r : ℕ+) : ℕ)) = m := by
      simp only [PNat.add_coe] at hle ⊢; omega
    rw [← hm]
    exact ((isWeightedHomogeneous_timePsum R k).mul (isWeightedHomogeneous_timePsum R r)).mul hpd
  · rw [hzero (not_le.mp hle), mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero R PNat.val _

lemma opWeightedDeg_cutJoinB [Algebra ℚ R] : OpWeightedDeg R 0 (cutJoinB R) := by
  intro m p hp
  rw [add_zero, cutJoinB_apply_eq_sum R p le_rfl]
  refine isWeightedHomogeneous_smul R _ (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ ↦
    MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun r _ ↦ ?_)
  rcases isWeightedHomogeneous_pderiv R hp r with ⟨hpdr, hzr⟩
  rcases isWeightedHomogeneous_pderiv R hpdr k with ⟨hpdkr, hzk⟩
  by_cases hle : (k : ℕ) + (r : ℕ) ≤ m
  · have hm : ((k + r : ℕ+) : ℕ) + (m - (r : ℕ) - (k : ℕ)) = m := by
      simp only [PNat.add_coe]; omega
    rw [← hm]
    exact (isWeightedHomogeneous_timePsum R (k + r)).mul hpdkr
  · by_cases hrm : (r : ℕ) ≤ m
    · rw [hzk (by omega), mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero R PNat.val _
    · rw [hzr (not_le.mp hrm), map_zero, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero R PNat.val _

lemma opWeightedDeg_eulerOp : OpWeightedDeg R 0 (eulerOp R) := by
  intro m p hp
  rw [add_zero, eulerOp_apply_eq_sum R p le_rfl]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ ↦ ?_
  rcases isWeightedHomogeneous_pderiv R hp k with ⟨hpd, hzero⟩
  by_cases hle : (k : ℕ) ≤ m
  · have hm : (k : ℕ) + (m - (k : ℕ)) = m := by omega
    rw [← hm]
    exact (isWeightedHomogeneous_timePsum R k).mul hpd
  · rw [hzero (not_le.mp hle), mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero R PNat.val _

lemma opWeightedDeg_shiftDerivOp : OpWeightedDeg R 1 (shiftDerivOp R) := by
  intro m p hp
  rw [shiftDerivOp_apply_eq_sum R p le_rfl]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun k _ ↦ ?_
  rcases isWeightedHomogeneous_pderiv R hp k with ⟨hpd, hzero⟩
  by_cases hle : (k : ℕ) ≤ m
  · have hm : ((k + 1 : ℕ+) : ℕ) + (m - (k : ℕ)) = m + 1 := by
      simp only [PNat.add_coe, PNat.one_coe]; omega
    rw [← hm]
    exact (isWeightedHomogeneous_timePsum R (k + 1)).mul hpd
  · rw [hzero (not_le.mp hle), mul_zero]
    exact MvPolynomial.isWeightedHomogeneous_zero R PNat.val _

end WeightedHomogeneity

end Papers.arxiv_2212_10952
