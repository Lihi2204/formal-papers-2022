module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dibyendu Roy, Divij Mishra, Tomaž Prosen,
   "Spectral form factor in a minimal bosonic model of many-body quantum chaos",
   arXiv:2203.05439 (v1), https://arxiv.org/abs/2203.05439, DOI:
   https://doi.org/10.1103/PhysRevE.106.024208. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05439.HadamardTrotter
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Non-Abelian $\mathfrak{su}(1,1)$ Symmetry and Degenerate Multiplets

This module formalizes the local and global $\mathfrak{su}(1,1)$ generators
$\hat{K}_i^0 = -(\hat{n}_i + 1/2)$, $\hat{K}_i^+ = \hat{a}_i \sqrt{\hat{n}_i}$,
$\hat{K}_i^- = \sqrt{\hat{n}_i}\hat{a}_i^\dagger$, their canonical commutation relations,
the `IsSl2Triple` realization on bosonic Fock space, the $\mathfrak{su}(1,1)$ rewrite of the
particle-number-conserving ($\Delta = 0$) Trotter Markov generator, commutation of all global
generators $\hat{K}^\alpha$ with $\mathcal{M}_{\mathrm{Trotter}}(\Delta = 0)$, symmetry breaking
for $\Delta \ne 0$, and the exact transfer of eigenvalues across all boson-number sectors $N$
via the injective raising operator $\hat{K}^-$.

## Main declarations

* `su11K0Op`, `su11KPlusOp`, `su11KMinusOp`: local site $\mathfrak{su}(1,1)$ generators (Eq. 18).
* `su11KPlusOp_mul_su11KMinusOp_sub`, `su11K0Op_mul_su11KPlusOp_sub`,
  `su11K0Op_mul_su11KMinusOp_sub`: on-site and off-site $\mathfrak{su}(1,1)$ commutation
  relations (Eq. 19).
* `globalK0Op`, `globalKPlusOp`, `globalKMinusOp`, `globalK_isSl2Triple`: global
  $\mathfrak{su}(1,1)$ generators and `IsSl2Triple` witness.
* `trotterMarkovOp_zero_delta_eq_su11`: $\mathfrak{su}(1,1)$ representation of the $\Delta = 0$
  Trotter generator (Eq. 20).
* `commute_globalK0Op_trotterMarkovOp_zero`, `commute_globalKPlusOp_trotterMarkovOp_zero`,
  `commute_globalKMinusOp_trotterMarkovOp_zero`, `commute_globalK0Op_trotterMarkovOp_iff`:
  non-abelian $\mathfrak{su}(1,1)$ symmetry for $\Delta = 0$ and symmetry breaking for
  $\Delta \ne 0$.
* `globalKMinusOp_injective`, `trotterMarkovOp_zero_delta_eigenstate_descendant`:
  descendant multiplet construction showing every sector-$N$ eigenvalue of
  $\mathcal{M}_{\mathrm{Trotter}}(\Delta = 0)$ persists into all higher sectors $N + k$.

## Source correspondence

`ChaosJClat9.tex` (`arXiv:2203.05439v1`, lines 214–233):
Eqs. (18)–(20) and multiplet descendant argument.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05439

open scoped BigOperators

/-! ### Local $\mathfrak{su}(1,1)$ generators and Fock-basis actions (Eq. 18) -/

/-- Local Cartan generator $\hat{K}_i^0 = -(\hat{n}_i + \frac{1}{2})$ at site `i`. -/
noncomputable def su11K0Op (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  -(numberOp L i + ((1 / 2 : ℂ) • 1))

theorem su11K0Op_def (L : ℕ) (i : Fin L) :
    su11K0Op L i = -(numberOp L i + ((1 / 2 : ℂ) • 1)) := by rfl

/-- Local raising/lowering generator $\hat{K}_i^+ = \hat{a}_i \sqrt{\hat{n}_i}$ at site `i`. -/
noncomputable def su11KPlusOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  annihilOp L i * sqrtNumberOp L i

theorem su11KPlusOp_def (L : ℕ) (i : Fin L) :
    su11KPlusOp L i = annihilOp L i * sqrtNumberOp L i := by rfl

/-- Local lowering/raising generator $\hat{K}_i^- = \sqrt{\hat{n}_i}\hat{a}_i^\dagger$ at site
`i`. -/
noncomputable def su11KMinusOp (L : ℕ) (i : Fin L) : Module.End ℂ (FockSpace L) :=
  sqrtNumberOp L i * createOp L i

theorem su11KMinusOp_def (L : ℕ) (i : Fin L) :
    su11KMinusOp L i = sqrtNumberOp L i * createOp L i := by rfl

section LocalSU11

variable {L : ℕ} (i j : Fin L) (n : FockConfig L)

@[simp]
theorem su11K0Op_fockKet :
    su11K0Op L i (fockKet n) = (-((n i : ℂ) + 1 / 2)) • fockKet n := by
  simp only [su11K0Op_def, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
    numberOp_fockKet, one_apply_eq_self, ← add_smul, neg_smul]

@[simp]
theorem su11KPlusOp_fockKet :
    su11KPlusOp L i (fockKet n) = (n i : ℂ) • fockKet (siteSub n i) := by
  simp only [su11KPlusOp_def, mul_apply_eq_comp, sqrtNumberOp_fockKet, map_smul,
    annihilOp_fockKet]
  by_cases h0 : n i = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, smul_smul]
    congr 1
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

@[simp]
theorem su11KMinusOp_fockKet :
    su11KMinusOp L i (fockKet n) = ((n i : ℂ) + 1) • fockKet (siteAdd n i) := by
  simp only [su11KMinusOp_def, mul_apply_eq_comp, createOp_fockKet, map_smul,
    sqrtNumberOp_fockKet, siteAdd_apply_self, smul_smul]
  congr 1
  push_cast
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]

/-! ### Local $\mathfrak{su}(1,1)$ commutation relations (Eq. 19) -/

theorem commute_su11K0Op : Commute (su11K0Op L i) (su11K0Op L j) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, su11K0Op_fockKet, map_smul, smul_smul, mul_comm]

theorem commute_su11KPlusOp : Commute (su11KPlusOp L i) (su11KPlusOp L j) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  by_cases hij : i = j
  · subst hij; rfl
  · have hne : j ≠ i := Ne.symm hij
    simp only [mul_apply_eq_comp, su11KPlusOp_fockKet, map_smul,
      siteSub_apply_of_ne n j i hij, siteSub_apply_of_ne n i j hne, smul_smul,
      siteSub_comm n j i, mul_comm]

theorem commute_su11KMinusOp : Commute (su11KMinusOp L i) (su11KMinusOp L j) := by
  rw [commute_iff_eq]
  apply fockEnd_ext
  intro n
  by_cases hij : i = j
  · subst hij; rfl
  · have hne : j ≠ i := Ne.symm hij
    simp only [mul_apply_eq_comp, su11KMinusOp_fockKet, map_smul,
      siteAdd_apply_of_ne n j i hij, siteAdd_apply_of_ne n i j hne, smul_smul,
      siteAdd_comm n j i, mul_comm]

/-- $[\hat{K}_i^+, \hat{K}_j^-] = -2\hat{K}_i^0 \delta_{ij}$ (Eq. 19). -/
theorem su11KPlusOp_mul_su11KMinusOp_sub :
    su11KPlusOp L i * su11KMinusOp L j - su11KMinusOp L j * su11KPlusOp L i =
      if i = j then (-2 : ℂ) • su11K0Op L i else 0 := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, LinearMap.smul_apply, su11KMinusOp_fockKet, map_smul,
      su11KPlusOp_fockKet, siteAdd_apply_self, siteSub_siteAdd_self, smul_smul,
      su11K0Op_fockKet]
    by_cases h0 : n i = 0
    · simp [h0]
    · have h1 : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr h0
      simp only [siteSub_apply_self, siteAdd_siteSub_self n i h1, ← sub_smul]
      congr 1
      have hcast : ((n i - 1 : ℕ) : ℂ) + 1 = (n i : ℂ) := by
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [hcast]
      push_cast
      ring
  · have hne : j ≠ i := Ne.symm hij
    simp only [hij, ↓reduceIte, LinearMap.zero_apply, su11KMinusOp_fockKet, map_smul,
      su11KPlusOp_fockKet, siteAdd_apply_of_ne n j i hij, siteSub_apply_of_ne n i j hne,
      smul_smul, siteAdd_siteSub_comm n j i hne, mul_comm]
    exact sub_self _

/-- $[\hat{K}_i^0, \hat{K}_j^+] = \hat{K}_i^+ \delta_{ij}$ (Eq. 19). -/
theorem su11K0Op_mul_su11KPlusOp_sub :
    su11K0Op L i * su11KPlusOp L j - su11KPlusOp L j * su11K0Op L i =
      if i = j then su11KPlusOp L i else 0 := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, su11KPlusOp_fockKet, map_smul, su11K0Op_fockKet, smul_smul, ← sub_smul]
    by_cases h0 : n i = 0
    · simp [h0]
    · have h1 : 1 ≤ n i := Nat.one_le_iff_ne_zero.mpr h0
      simp only [siteSub_apply_self]
      congr 1
      have hcast : ((n i - 1 : ℕ) : ℂ) + 1 = (n i : ℂ) := by
        rw [Nat.cast_sub h1]; push_cast; ring
      linear_combination -(n i : ℂ) * hcast
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, su11KPlusOp_fockKet, map_smul,
      su11K0Op_fockKet, siteSub_apply_of_ne n j i hij, smul_smul, mul_comm]
    exact sub_self _

/-- $[\hat{K}_i^0, \hat{K}_j^-] = -\hat{K}_i^- \delta_{ij}$ (Eq. 19). -/
theorem su11K0Op_mul_su11KMinusOp_sub :
    su11K0Op L i * su11KMinusOp L j - su11KMinusOp L j * su11K0Op L i =
      if i = j then -su11KMinusOp L i else 0 := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, mul_apply_eq_comp]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, LinearMap.neg_apply, map_smul, su11KMinusOp_fockKet,
      su11K0Op_fockKet, siteAdd_apply_self, smul_smul, ← neg_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  · simp only [hij, ↓reduceIte, LinearMap.zero_apply, su11KMinusOp_fockKet, map_smul,
      su11K0Op_fockKet, siteAdd_apply_of_ne n j i hij, smul_smul, mul_comm]
    exact sub_self _

end LocalSU11

/-! ### Global $\mathfrak{su}(1,1)$ generators and `IsSl2Triple` realization -/

/-- Global Cartan generator $\hat{K}^0 = \sum_{i=1}^L \hat{K}_i^0$. -/
noncomputable def globalK0Op (L : ℕ) : Module.End ℂ (FockSpace L) :=
  ∑ i : Fin L, su11K0Op L i

theorem globalK0Op_def (L : ℕ) : globalK0Op L = ∑ i : Fin L, su11K0Op L i := by rfl

/-- Global raising generator $\hat{K}^+ = \sum_{i=1}^L \hat{K}_i^+$. -/
noncomputable def globalKPlusOp (L : ℕ) : Module.End ℂ (FockSpace L) :=
  ∑ i : Fin L, su11KPlusOp L i

theorem globalKPlusOp_def (L : ℕ) : globalKPlusOp L = ∑ i : Fin L, su11KPlusOp L i := by rfl

/-- Global lowering generator $\hat{K}^- = \sum_{i=1}^L \hat{K}_i^-$. -/
noncomputable def globalKMinusOp (L : ℕ) : Module.End ℂ (FockSpace L) :=
  ∑ i : Fin L, su11KMinusOp L i

theorem globalKMinusOp_def (L : ℕ) : globalKMinusOp L = ∑ i : Fin L, su11KMinusOp L i := by rfl

theorem globalK0Op_eq_totalNumberOp (L : ℕ) :
    globalK0Op L = -(totalNumberOp L + ((L : ℂ) / 2) • 1) := by
  apply fockEnd_ext
  intro n
  simp only [globalK0Op_def, LinearMap.sum_apply, su11K0Op_fockKet, LinearMap.neg_apply,
    LinearMap.add_apply, LinearMap.smul_apply, totalNumberOp_fockKet, one_apply_eq_self,
    ← Finset.sum_smul, totalNumber_def, Nat.cast_sum]
  rw [← add_smul, ← neg_smul]
  refine congrArg (· • fockKet n) ?_
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Global commutator $[\hat{K}^+, \hat{K}^-] = -2\hat{K}^0$. -/
theorem globalKPlusOp_mul_globalKMinusOp_sub (L : ℕ) :
    globalKPlusOp L * globalKMinusOp L - globalKMinusOp L * globalKPlusOp L =
      (-2 : ℂ) • globalK0Op L := by
  rw [globalKPlusOp_def, globalKMinusOp_def, globalK0Op_def, Finset.sum_mul_sum,
    Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [su11KPlusOp_mul_su11KMinusOp_sub]
  simp

/-- Global commutator $[\hat{K}^0, \hat{K}^+] = \hat{K}^+$. -/
theorem globalK0Op_mul_globalKPlusOp_sub (L : ℕ) :
    globalK0Op L * globalKPlusOp L - globalKPlusOp L * globalK0Op L = globalKPlusOp L := by
  rw [globalK0Op_def, globalKPlusOp_def, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [su11K0Op_mul_su11KPlusOp_sub]
  simp

/-- Global commutator $[\hat{K}^0, \hat{K}^-] = -\hat{K}^-$. -/
theorem globalK0Op_mul_globalKMinusOp_sub (L : ℕ) :
    globalK0Op L * globalKMinusOp L - globalKMinusOp L * globalK0Op L = -globalKMinusOp L := by
  rw [globalK0Op_def, globalKMinusOp_def, Finset.sum_mul_sum, Finset.sum_mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  simp_rw [su11K0Op_mul_su11KMinusOp_sub]
  simp

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The global $\mathfrak{su}(1,1)$ generators $(2\hat{K}^0, \hat{K}^+, -\hat{K}^-)$ form an
`IsSl2Triple` in `Module.End ℂ (FockSpace L)` whenever $1 \le L$. -/
theorem globalK_isSl2Triple {L : ℕ} (hL : 1 ≤ L) :
    IsSl2Triple ((2 : ℂ) • globalK0Op L) (globalKPlusOp L) (-globalKMinusOp L) where
  h_ne_zero := by
    intro h0
    have hv := congrFun (congrArg DFunLike.coe h0) (fockKet (0 : FockConfig L))
    rw [globalK0Op_eq_totalNumberOp] at hv
    simp only [LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.add_apply,
      totalNumberOp_fockKet, totalNumber_zero, Nat.cast_zero, zero_smul, zero_add,
      one_apply_eq_self, LinearMap.zero_apply] at hv
    have hv0 := congrArg (fun ψ : FockSpace L ↦ ψ 0) hv
    simp only [Finsupp.smul_apply, Finsupp.neg_apply, fockKet_apply, ↓reduceIte, smul_eq_mul,
      mul_one, Finsupp.zero_apply] at hv0
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply hLne
    linear_combination -hv0
  lie_e_f := by
    change globalKPlusOp L * (-globalKMinusOp L) - (-globalKMinusOp L) * globalKPlusOp L =
      (2 : ℂ) • globalK0Op L
    have hcomm := globalKPlusOp_mul_globalKMinusOp_sub L
    calc globalKPlusOp L * (-globalKMinusOp L) - (-globalKMinusOp L) * globalKPlusOp L
        = -(globalKPlusOp L * globalKMinusOp L - globalKMinusOp L * globalKPlusOp L) := by
          simp only [mul_neg, neg_mul]; abel
      _ = -((-2 : ℂ) • globalK0Op L) := by rw [hcomm]
      _ = (2 : ℂ) • globalK0Op L := by rw [← neg_smul]; norm_num
  lie_h_e_nsmul := by
    change ((2 : ℂ) • globalK0Op L) * globalKPlusOp L -
      globalKPlusOp L * ((2 : ℂ) • globalK0Op L) = 2 • globalKPlusOp L
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub,
      globalK0Op_mul_globalKPlusOp_sub, two_smul, two_smul]
  lie_h_f_nsmul := by
    change ((2 : ℂ) • globalK0Op L) * (-globalKMinusOp L) -
      (-globalKMinusOp L) * ((2 : ℂ) • globalK0Op L) = -(2 • (-globalKMinusOp L))
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← smul_sub]
    have hsub : globalK0Op L * (-globalKMinusOp L) - (-globalKMinusOp L) * globalK0Op L =
        -(globalK0Op L * globalKMinusOp L - globalKMinusOp L * globalK0Op L) := by
      simp only [mul_neg, neg_mul]; abel
    rw [hsub, globalK0Op_mul_globalKMinusOp_sub, neg_neg, smul_neg, neg_neg, two_smul, two_smul]

/-! ### $\mathfrak{su}(1,1)$ form of $\mathcal{M}_{\mathrm{Trotter}}(\Delta = 0)$ (Eq. 20) -/

private lemma su11_hop_bond_eq {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    su11KMinusOp L i * su11KPlusOp L j =
      sqrtNumberOp L i * createOp L i * annihilOp L j * sqrtNumberOp L j := by
  apply fockEnd_ext
  intro n
  simp only [mul_apply_eq_comp, su11KPlusOp_fockKet, map_smul, su11KMinusOp_fockKet,
    sqrtNumberOp_fockKet, annihilOp_fockKet, siteSub_apply_of_ne n j i hij, smul_smul]
  by_cases hj : n j = 0
  · simp [hj]
  · simp only [hj, ↓reduceIte, map_smul, createOp_fockKet, siteSub_apply_of_ne n j i hij,
      sqrtNumberOp_fockKet, siteAdd_apply_self, smul_smul]
    have hcast_i : (n i : ℝ) + 1 = ((n i + 1 : ℕ) : ℝ) := by push_cast; ring
    have hcast_c : (n i : ℂ) + 1 = ((n i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hcast_i, hcast_c]
    congr 1
    calc (n j : ℂ) * ((n i + 1 : ℕ) : ℂ)
        = ((Real.sqrt (n j) : ℂ) * (Real.sqrt (n j) : ℂ)) *
            ((Real.sqrt ((n i + 1 : ℕ)) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ)) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
            Complex.ofReal_natCast, Complex.ofReal_natCast]
      _ = (Real.sqrt (n j) : ℂ) *
            ((Real.sqrt (n j) : ℂ) * (Real.sqrt ((n i + 1 : ℕ)) : ℂ) *
              (Real.sqrt ((n i + 1 : ℕ)) : ℂ)) := by ring

private lemma su11_cartan_bond_eq {L : ℕ} (i j : Fin L) :
    su11K0Op L i * su11K0Op L j - ((1 / 4 : ℂ) • 1) =
      numberOp L i * numberOp L j + ((1 / 2 : ℂ) • (numberOp L i + numberOp L j)) := by
  apply fockEnd_ext
  intro n
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, su11K0Op_fockKet, map_smul, smul_smul,
    LinearMap.smul_apply, one_apply_eq_self, LinearMap.add_apply, numberOp_fockKet, ← add_smul,
    ← sub_smul]
  congr 1
  ring

private lemma fin_succ_ne_self_su11 {L : ℕ} [NeZero L] (hL : 3 ≤ L) (i : Fin L) : i ≠ i + 1 := by
  intro h
  have h10 : (1 : Fin L) = 0 := by simpa using congrArg (fun x : Fin L ↦ x - i) h
  have hv := congrArg Fin.val h10
  simp [Nat.mod_eq_of_lt (by omega : 1 < L)] at hv

private lemma totalNumberOp_eq_sum (L : ℕ) : totalNumberOp L = ∑ i : Fin L, numberOp L i := by
  apply fockEnd_ext
  intro n
  simp [LinearMap.sum_apply, totalNumber_def, Finset.sum_smul]

/-- In the particle-number-conserving case $\Delta = 0$, the Trotter Markov generator
$\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ takes the $\mathfrak{su}(1,1)$-invariant Heisenberg form
(Eq. 20). -/
theorem trotterMarkovOp_zero_delta_eq_su11 {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) :
    trotterMarkovOp J 0 L =
      1 + ∑ i : Fin L,
        ((J : ℂ) ^ 2 • (su11KMinusOp L i * su11KPlusOp L (i + 1) +
            su11KMinusOp L (i + 1) * su11KPlusOp L i) -
          (2 * (J : ℂ) ^ 2) • (su11K0Op L i * su11K0Op L (i + 1) - ((1 / 4 : ℂ) • 1))) := by
  rw [trotterMarkovOp_def]
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, zero_mul, zero_smul, sub_zero]
  have hshift : ∑ i : Fin L, numberOp L (i + 1) = totalNumberOp L := by
    rw [totalNumberOp_eq_sum]
    exact Equiv.sum_comp (Equiv.addRight (1 : Fin L)) fun i ↦ numberOp L i
  have hsum_cartan :
      ∑ i : Fin L, (2 * (J : ℂ) ^ 2) • (su11K0Op L i * su11K0Op L (i + 1) - ((1 / 4 : ℂ) • 1)) =
        (2 * (J : ℂ) ^ 2) • totalNumberOp L +
          ∑ i : Fin L, (2 * (J : ℂ) ^ 2) • (numberOp L i * numberOp L (i + 1)) := by
    simp only [su11_cartan_bond_eq, smul_add, Finset.sum_add_distrib, ← Finset.smul_sum, hshift,
      totalNumberOp_eq_sum]
    rw [smul_smul, mul_comm (2 * (J : ℂ) ^ 2) (1 / 2 : ℂ), ← mul_assoc, one_div,
      inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul, ← add_smul]
    abel_nf
    rw [zsmul_eq_mul, Int.cast_ofNat, add_comm]
    abel_nf
  rw [Finset.sum_sub_distrib, hsum_cartan]
  simp only [su11_hop_bond_eq (fin_succ_ne_self_su11 hL _),
    su11_hop_bond_eq (fin_succ_ne_self_su11 hL _).symm, Finset.sum_add_distrib]
  rw [sub_eq_add_neg, add_assoc]
  refine congrArg ((1 : Module.End ℂ (FockSpace L)) + ·) ?_
  rw [sub_add_eq_sub_sub, sub_eq_add_neg, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [add_assoc, add_comm, neg_mul, neg_smul]

private lemma commute_su11_bond_site_sum {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    let bond : Module.End ℂ (FockSpace L) :=
      (su11KMinusOp L i * su11KPlusOp L j + su11KMinusOp L j * su11KPlusOp L i) -
        (2 : ℂ) • (su11K0Op L i * su11K0Op L j - ((1 / 4 : ℂ) • 1))
    Commute (su11K0Op L i + su11K0Op L j) bond ∧
      Commute (su11KPlusOp L i + su11KPlusOp L j) bond ∧
      Commute (su11KMinusOp L i + su11KMinusOp L j) bond := by
  intro bond
  have hne : j ≠ i := hij.symm
  have h0P_i : su11K0Op L i * su11KPlusOp L i =
      su11KPlusOp L i * su11K0Op L i + su11KPlusOp L i := by
    have h := su11K0Op_mul_su11KPlusOp_sub i i
    simp only [↓reduceIte] at h
    exact sub_eq_iff_eq_add'.mp h
  have h0P_j : su11K0Op L j * su11KPlusOp L j =
      su11KPlusOp L j * su11K0Op L j + su11KPlusOp L j := by
    have h := su11K0Op_mul_su11KPlusOp_sub j j
    simp only [↓reduceIte] at h
    exact sub_eq_iff_eq_add'.mp h
  have h0M_i : su11K0Op L i * su11KMinusOp L i =
      su11KMinusOp L i * su11K0Op L i - su11KMinusOp L i := by
    have h := su11K0Op_mul_su11KMinusOp_sub i i
    simp only [↓reduceIte] at h
    simpa only [← sub_eq_add_neg] using sub_eq_iff_eq_add'.mp h
  have h0M_j : su11K0Op L j * su11KMinusOp L j =
      su11KMinusOp L j * su11K0Op L j - su11KMinusOp L j := by
    have h := su11K0Op_mul_su11KMinusOp_sub j j
    simp only [↓reduceIte] at h
    simpa only [← sub_eq_add_neg] using sub_eq_iff_eq_add'.mp h
  have hPM_i : su11KPlusOp L i * su11KMinusOp L i =
      su11KMinusOp L i * su11KPlusOp L i - (2 : ℂ) • su11K0Op L i := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub i i
    simp only [↓reduceIte] at h
    rw [neg_smul] at h
    simpa only [← sub_eq_add_neg] using sub_eq_iff_eq_add'.mp h
  have hPM_j : su11KPlusOp L j * su11KMinusOp L j =
      su11KMinusOp L j * su11KPlusOp L j - (2 : ℂ) • su11K0Op L j := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub j j
    simp only [↓reduceIte] at h
    rw [neg_smul] at h
    simpa only [← sub_eq_add_neg] using sub_eq_iff_eq_add'.mp h
  have hc0P_ji : su11KPlusOp L j * su11K0Op L i = su11K0Op L i * su11KPlusOp L j := by
    have h := su11K0Op_mul_su11KPlusOp_sub i j
    simp only [hij, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcP0_ji : su11K0Op L j * su11KPlusOp L i = su11KPlusOp L i * su11K0Op L j := by
    have h := su11K0Op_mul_su11KPlusOp_sub j i
    simp only [hne, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hc0M_ji : su11KMinusOp L j * su11K0Op L i = su11K0Op L i * su11KMinusOp L j := by
    have h := su11K0Op_mul_su11KMinusOp_sub i j
    simp only [hij, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcM0_ji : su11K0Op L j * su11KMinusOp L i = su11KMinusOp L i * su11K0Op L j := by
    have h := su11K0Op_mul_su11KMinusOp_sub j i
    simp only [hne, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hcPM_ji : su11KMinusOp L j * su11KPlusOp L i = su11KPlusOp L i * su11KMinusOp L j := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub i j
    simp only [hij, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcMP_ji : su11KPlusOp L j * su11KMinusOp L i = su11KMinusOp L i * su11KPlusOp L j := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub j i
    simp only [hne, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hc00 : su11K0Op L j * su11K0Op L i = su11K0Op L i * su11K0Op L j :=
    (commute_su11K0Op j i).eq
  have hcPP : su11KPlusOp L j * su11KPlusOp L i = su11KPlusOp L i * su11KPlusOp L j :=
    (commute_su11KPlusOp j i).eq
  have hcMM : su11KMinusOp L j * su11KMinusOp L i = su11KMinusOp L i * su11KMinusOp L j :=
    (commute_su11KMinusOp j i).eq
  refine ⟨?_, ?_, ?_⟩
  · rw [commute_iff_eq]; dsimp only [bond]
    have h0_ij : su11K0Op L j * (su11KMinusOp L i * su11KPlusOp L j) =
        su11KMinusOp L i * su11KPlusOp L j * su11K0Op L j +
          su11KMinusOp L i * su11KPlusOp L j := by
      rw [← mul_assoc, hcM0_ji, mul_assoc, h0P_j, mul_add, ← mul_assoc]
    have h0_ji : su11K0Op L i * (su11KMinusOp L j * su11KPlusOp L i) =
        su11KMinusOp L j * su11KPlusOp L i * su11K0Op L i +
          su11KMinusOp L j * su11KPlusOp L i := by
      rw [← mul_assoc, ← hc0M_ji, mul_assoc, h0P_i, mul_add, ← mul_assoc]
    have h0_ri : su11KMinusOp L i * su11KPlusOp L j * su11K0Op L i =
        su11KMinusOp L i * su11K0Op L i * su11KPlusOp L j := by
      rw [mul_assoc, hc0P_ji, ← mul_assoc]
    have h0_rj : su11KMinusOp L j * su11KPlusOp L i * su11K0Op L j =
        su11KMinusOp L j * su11K0Op L j * su11KPlusOp L i := by
      rw [mul_assoc, ← hcP0_ji, ← mul_assoc]
    have h0_ci : su11K0Op L i * su11K0Op L j * su11K0Op L i =
        su11K0Op L i * su11K0Op L i * su11K0Op L j := by
      rw [mul_assoc, hc00, ← mul_assoc]
    have h0_cj : su11K0Op L j * (su11K0Op L i * su11K0Op L j) =
        su11K0Op L i * su11K0Op L j * su11K0Op L j := by
      rw [← mul_assoc, hc00]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_add, smul_sub,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, h0_ij, h0_ji, h0_ri, h0_rj, h0_ci, h0_cj]
    simp only [← mul_assoc, h0M_i, h0M_j, sub_mul]
    abel_nf
  · rw [commute_iff_eq]; dsimp only [bond]
    have hP_ij : su11KPlusOp L j * (su11KMinusOp L i * su11KPlusOp L j) =
        su11KMinusOp L i * su11KPlusOp L j * su11KPlusOp L j := by
      rw [← mul_assoc, hcMP_ji]
    have hP_ji : su11KPlusOp L i * (su11KMinusOp L j * su11KPlusOp L i) =
        su11KMinusOp L j * su11KPlusOp L i * su11KPlusOp L i := by
      rw [← mul_assoc, hcPM_ji]
    have hP_ri : su11KMinusOp L i * su11KPlusOp L j * su11KPlusOp L i =
        su11KMinusOp L i * su11KPlusOp L i * su11KPlusOp L j := by
      rw [mul_assoc, hcPP, ← mul_assoc]
    have hP_rj : su11KMinusOp L j * su11KPlusOp L i * su11KPlusOp L j =
        su11KMinusOp L j * su11KPlusOp L j * su11KPlusOp L i := by
      rw [mul_assoc, ← hcPP, ← mul_assoc]
    have hP_ci1 : su11KPlusOp L i * (su11K0Op L i * su11K0Op L j) =
        su11K0Op L i * su11K0Op L j * su11KPlusOp L i - su11KPlusOp L i * su11K0Op L j := by
      have hi : su11KPlusOp L i * su11K0Op L i = su11K0Op L i * su11KPlusOp L i - su11KPlusOp L i :=
        eq_sub_of_add_eq h0P_i.symm
      rw [← mul_assoc, hi, sub_mul, mul_assoc, ← hcP0_ji, ← mul_assoc]
    have hP_cj2 : su11KPlusOp L j * (su11K0Op L i * su11K0Op L j) =
        su11K0Op L i * su11K0Op L j * su11KPlusOp L j - su11K0Op L i * su11KPlusOp L j := by
      have hj : su11KPlusOp L j * su11K0Op L j = su11K0Op L j * su11KPlusOp L j - su11KPlusOp L j :=
        eq_sub_of_add_eq h0P_j.symm
      rw [← mul_assoc, hc0P_ji, mul_assoc, hj, mul_sub, ← mul_assoc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_add, smul_sub,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, hP_ij, hP_ji, hP_ri, hP_rj, hP_ci1, hP_cj2]
    simp only [← mul_assoc, hPM_i, hPM_j, sub_mul, Algebra.smul_mul_assoc]
    simp only [hcP0_ji]
    abel_nf
  · rw [commute_iff_eq]; dsimp only [bond]
    have hM_ij : su11KMinusOp L j * (su11KMinusOp L i * su11KPlusOp L j) =
        su11KMinusOp L i * su11KPlusOp L j * su11KMinusOp L j +
          (2 : ℂ) • (su11KMinusOp L i * su11K0Op L j) := by
      have hplus : su11KMinusOp L j * su11KPlusOp L j =
          su11KPlusOp L j * su11KMinusOp L j + (2 : ℂ) • su11K0Op L j :=
        eq_add_of_sub_eq hPM_j.symm
      rw [← mul_assoc, hcMM, mul_assoc, hplus, mul_add, ← mul_assoc, Algebra.mul_smul_comm]
    have hM_ji : su11KMinusOp L i * (su11KMinusOp L j * su11KPlusOp L i) =
        su11KMinusOp L j * su11KPlusOp L i * su11KMinusOp L i +
          (2 : ℂ) • (su11K0Op L i * su11KMinusOp L j) := by
      have hplus : su11KMinusOp L i * su11KPlusOp L i =
          su11KPlusOp L i * su11KMinusOp L i + (2 : ℂ) • su11K0Op L i :=
        eq_add_of_sub_eq hPM_i.symm
      rw [← mul_assoc, ← hcMM, mul_assoc, hplus, mul_add, ← mul_assoc, Algebra.mul_smul_comm,
        ← hc0M_ji]
    have hM_ri : su11KMinusOp L i * su11KPlusOp L j * su11KMinusOp L i =
        su11KMinusOp L i * su11KMinusOp L i * su11KPlusOp L j := by
      rw [mul_assoc, hcMP_ji, ← mul_assoc]
    have hM_rj : su11KMinusOp L j * su11KPlusOp L i * su11KMinusOp L j =
        su11KMinusOp L j * su11KMinusOp L j * su11KPlusOp L i := by
      rw [mul_assoc, ← hcPM_ji, ← mul_assoc]
    have hM_ci1 : su11KMinusOp L i * (su11K0Op L i * su11K0Op L j) =
        su11K0Op L i * su11K0Op L j * su11KMinusOp L i + su11KMinusOp L i * su11K0Op L j := by
      have hi : su11KMinusOp L i * su11K0Op L i =
          su11K0Op L i * su11KMinusOp L i + su11KMinusOp L i :=
        eq_add_of_sub_eq h0M_i.symm
      rw [← mul_assoc, hi, add_mul, mul_assoc, ← hcM0_ji, ← mul_assoc]
    have hM_cj2 : su11KMinusOp L j * (su11K0Op L i * su11K0Op L j) =
        su11K0Op L i * su11K0Op L j * su11KMinusOp L j + su11K0Op L i * su11KMinusOp L j := by
      have hj : su11KMinusOp L j * su11K0Op L j =
          su11K0Op L j * su11KMinusOp L j + su11KMinusOp L j :=
        eq_add_of_sub_eq h0M_j.symm
      rw [← mul_assoc, hc0M_ji, mul_assoc, hj, mul_add, ← mul_assoc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, smul_add, smul_sub,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, hM_ij, hM_ji, hM_ri, hM_rj, hM_ci1, hM_cj2]
    simp only [← mul_assoc]
    abel_nf

private lemma commute_su11_bond_off_site {L : ℕ} {i j k : Fin L} (hki : k ≠ i) (hkj : k ≠ j) :
    let bond : Module.End ℂ (FockSpace L) :=
      (su11KMinusOp L i * su11KPlusOp L j + su11KMinusOp L j * su11KPlusOp L i) -
        (2 : ℂ) • (su11K0Op L i * su11K0Op L j - ((1 / 4 : ℂ) • 1))
    Commute (su11K0Op L k) bond ∧
      Commute (su11KPlusOp L k) bond ∧
      Commute (su11KMinusOp L k) bond := by
  intro bond
  have hc00_i : su11K0Op L k * su11K0Op L i = su11K0Op L i * su11K0Op L k :=
    (commute_su11K0Op k i).eq
  have hc00_j : su11K0Op L k * su11K0Op L j = su11K0Op L j * su11K0Op L k :=
    (commute_su11K0Op k j).eq
  have hcPP_i : su11KPlusOp L k * su11KPlusOp L i = su11KPlusOp L i * su11KPlusOp L k :=
    (commute_su11KPlusOp k i).eq
  have hcPP_j : su11KPlusOp L k * su11KPlusOp L j = su11KPlusOp L j * su11KPlusOp L k :=
    (commute_su11KPlusOp k j).eq
  have hcMM_i : su11KMinusOp L k * su11KMinusOp L i = su11KMinusOp L i * su11KMinusOp L k :=
    (commute_su11KMinusOp k i).eq
  have hcMM_j : su11KMinusOp L k * su11KMinusOp L j = su11KMinusOp L j * su11KMinusOp L k :=
    (commute_su11KMinusOp k j).eq
  have hc0P_i : su11K0Op L k * su11KPlusOp L i = su11KPlusOp L i * su11K0Op L k := by
    have h := su11K0Op_mul_su11KPlusOp_sub k i
    simp only [hki, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hc0P_j : su11K0Op L k * su11KPlusOp L j = su11KPlusOp L j * su11K0Op L k := by
    have h := su11K0Op_mul_su11KPlusOp_sub k j
    simp only [hkj, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hcP0_i : su11KPlusOp L k * su11K0Op L i = su11K0Op L i * su11KPlusOp L k := by
    have h := su11K0Op_mul_su11KPlusOp_sub i k
    simp only [hki.symm, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcP0_j : su11KPlusOp L k * su11K0Op L j = su11K0Op L j * su11KPlusOp L k := by
    have h := su11K0Op_mul_su11KPlusOp_sub j k
    simp only [hkj.symm, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hc0M_i : su11K0Op L k * su11KMinusOp L i = su11KMinusOp L i * su11K0Op L k := by
    have h := su11K0Op_mul_su11KMinusOp_sub k i
    simp only [hki, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hc0M_j : su11K0Op L k * su11KMinusOp L j = su11KMinusOp L j * su11K0Op L k := by
    have h := su11K0Op_mul_su11KMinusOp_sub k j
    simp only [hkj, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hcM0_i : su11KMinusOp L k * su11K0Op L i = su11K0Op L i * su11KMinusOp L k := by
    have h := su11K0Op_mul_su11KMinusOp_sub i k
    simp only [hki.symm, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcM0_j : su11KMinusOp L k * su11K0Op L j = su11K0Op L j * su11KMinusOp L k := by
    have h := su11K0Op_mul_su11KMinusOp_sub j k
    simp only [hkj.symm, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcPM_i : su11KPlusOp L k * su11KMinusOp L i = su11KMinusOp L i * su11KPlusOp L k := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub k i
    simp only [hki, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hcPM_j : su11KPlusOp L k * su11KMinusOp L j = su11KMinusOp L j * su11KPlusOp L k := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub k j
    simp only [hkj, ↓reduceIte] at h
    exact sub_eq_zero.mp h
  have hcMP_i : su11KMinusOp L k * su11KPlusOp L i = su11KPlusOp L i * su11KMinusOp L k := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub i k
    simp only [hki.symm, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  have hcMP_j : su11KMinusOp L k * su11KPlusOp L j = su11KPlusOp L j * su11KMinusOp L k := by
    have h := su11KPlusOp_mul_su11KMinusOp_sub j k
    simp only [hkj.symm, ↓reduceIte] at h
    exact (sub_eq_zero.mp h).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [commute_iff_eq]; dsimp only [bond]
    have h1 : su11K0Op L k * (su11KMinusOp L i * su11KPlusOp L j) =
        (su11KMinusOp L i * su11KPlusOp L j) * su11K0Op L k := by
      rw [← mul_assoc, hc0M_i, mul_assoc, hc0P_j, ← mul_assoc]
    have h2 : su11K0Op L k * (su11KMinusOp L j * su11KPlusOp L i) =
        (su11KMinusOp L j * su11KPlusOp L i) * su11K0Op L k := by
      rw [← mul_assoc, hc0M_j, mul_assoc, hc0P_i, ← mul_assoc]
    have h3 : su11K0Op L k * (su11K0Op L i * su11K0Op L j) =
        (su11K0Op L i * su11K0Op L j) * su11K0Op L k := by
      rw [← mul_assoc, hc00_i, mul_assoc, hc00_j, ← mul_assoc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, h1, h2, h3]
  · rw [commute_iff_eq]; dsimp only [bond]
    have h1 : su11KPlusOp L k * (su11KMinusOp L i * su11KPlusOp L j) =
        (su11KMinusOp L i * su11KPlusOp L j) * su11KPlusOp L k := by
      rw [← mul_assoc, hcPM_i, mul_assoc, hcPP_j, ← mul_assoc]
    have h2 : su11KPlusOp L k * (su11KMinusOp L j * su11KPlusOp L i) =
        (su11KMinusOp L j * su11KPlusOp L i) * su11KPlusOp L k := by
      rw [← mul_assoc, hcPM_j, mul_assoc, hcPP_i, ← mul_assoc]
    have h3 : su11KPlusOp L k * (su11K0Op L i * su11K0Op L j) =
        (su11K0Op L i * su11K0Op L j) * su11KPlusOp L k := by
      rw [← mul_assoc, hcP0_i, mul_assoc, hcP0_j, ← mul_assoc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, h1, h2, h3]
  · rw [commute_iff_eq]; dsimp only [bond]
    have h1 : su11KMinusOp L k * (su11KMinusOp L i * su11KPlusOp L j) =
        (su11KMinusOp L i * su11KPlusOp L j) * su11KMinusOp L k := by
      rw [← mul_assoc, hcMM_i, mul_assoc, hcMP_j, ← mul_assoc]
    have h2 : su11KMinusOp L k * (su11KMinusOp L j * su11KPlusOp L i) =
        (su11KMinusOp L j * su11KPlusOp L i) * su11KMinusOp L k := by
      rw [← mul_assoc, hcMM_j, mul_assoc, hcMP_i, ← mul_assoc]
    have h3 : su11KMinusOp L k * (su11K0Op L i * su11K0Op L j) =
        (su11K0Op L i * su11K0Op L j) * su11KMinusOp L k := by
      rw [← mul_assoc, hcM0_i, mul_assoc, hcM0_j, ← mul_assoc]
    simp only [sub_mul, mul_sub, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      one_mul, mul_one, h1, h2, h3]

private lemma commute_globalK_su11_bond {L : ℕ} {i j : Fin L} (hij : i ≠ j) :
    let bond : Module.End ℂ (FockSpace L) :=
      (su11KMinusOp L i * su11KPlusOp L j + su11KMinusOp L j * su11KPlusOp L i) -
        (2 : ℂ) • (su11K0Op L i * su11K0Op L j - ((1 / 4 : ℂ) • 1))
    Commute (globalK0Op L) bond ∧
      Commute (globalKPlusOp L) bond ∧
      Commute (globalKMinusOp L) bond := by
  intro bond
  have hsplit : ∀ (f : Fin L → Module.End ℂ (FockSpace L)),
      ∑ k : Fin L, f k = (f i + f j) + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
    abel
  obtain ⟨hs0, hsP, hsM⟩ := commute_su11_bond_site_sum hij
  refine ⟨?_, ?_, ?_⟩
  · rw [globalK0Op_def, hsplit]
    refine hs0.add_left (Commute.sum_left _ _ _ fun k hk ↦ ?_)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact (commute_su11_bond_off_site hki hkj).1
  · rw [globalKPlusOp_def, hsplit]
    refine hsP.add_left (Commute.sum_left _ _ _ fun k hk ↦ ?_)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact (commute_su11_bond_off_site hki hkj).2.1
  · rw [globalKMinusOp_def, hsplit]
    refine hsM.add_left (Commute.sum_left _ _ _ fun k hk ↦ ?_)
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact (commute_su11_bond_off_site hki hkj).2.2

private lemma commute_trotterMarkovOp_zero_of_commute_bond {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ)
    (X : Module.End ℂ (FockSpace L))
    (hbond : ∀ i : Fin L, Commute X
      ((su11KMinusOp L i * su11KPlusOp L (i + 1) + su11KMinusOp L (i + 1) * su11KPlusOp L i) -
        (2 : ℂ) • (su11K0Op L i * su11K0Op L (i + 1) - ((1 / 4 : ℂ) • 1)))) :
    Commute X (trotterMarkovOp J 0 L) := by
  rw [trotterMarkovOp_zero_delta_eq_su11 hL J]
  refine (Commute.one_right _).add_right (Commute.sum_right _ _ _ fun i _ ↦ ?_)
  have hb' : Commute X
      ((J : ℂ) ^ 2 • ((su11KMinusOp L i * su11KPlusOp L (i + 1) +
        su11KMinusOp L (i + 1) * su11KPlusOp L i) -
        (2 : ℂ) • (su11K0Op L i * su11K0Op L (i + 1) - ((1 / 4 : ℂ) • 1)))) :=
    (hbond i).smul_right ((J : ℂ) ^ 2)
  simpa only [smul_sub, smul_smul, mul_left_comm ((J : ℂ) ^ 2) (2 : ℂ) (1 / 4 : ℂ),
    mul_comm ((J : ℂ) ^ 2) (2 : ℂ), mul_assoc] using hb'

/-- $[\hat{K}^0, \mathcal{M}_{\mathrm{Trotter}}(J, 0)] = 0$ for periodic chains of length
$L \ge 3$. -/
theorem commute_globalK0Op_trotterMarkovOp_zero {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) :
    Commute (globalK0Op L) (trotterMarkovOp J 0 L) :=
  commute_trotterMarkovOp_zero_of_commute_bond hL J (globalK0Op L) fun i ↦
    (commute_globalK_su11_bond (fin_succ_ne_self_su11 hL i)).1

/-- $[\hat{K}^+, \mathcal{M}_{\mathrm{Trotter}}(J, 0)] = 0$ for periodic chains of length
$L \ge 3$. -/
theorem commute_globalKPlusOp_trotterMarkovOp_zero {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) :
    Commute (globalKPlusOp L) (trotterMarkovOp J 0 L) :=
  commute_trotterMarkovOp_zero_of_commute_bond hL J (globalKPlusOp L) fun i ↦
    (commute_globalK_su11_bond (fin_succ_ne_self_su11 hL i)).2.1

/-- $[\hat{K}^-, \mathcal{M}_{\mathrm{Trotter}}(J, 0)] = 0$ for periodic chains of length
$L \ge 3$. -/
theorem commute_globalKMinusOp_trotterMarkovOp_zero {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J : ℝ) :
    Commute (globalKMinusOp L) (trotterMarkovOp J 0 L) :=
  commute_trotterMarkovOp_zero_of_commute_bond hL J (globalKMinusOp L) fun i ↦
    (commute_globalK_su11_bond (fin_succ_ne_self_su11 hL i)).2.2

/-- For periodic chains of length $L \ge 3$, $\mathcal{M}_{\mathrm{Trotter}}(J, \Delta)$ commutes
with $\hat{K}^0$ (and hence enjoys $\mathfrak{su}(1,1)$ symmetry) if and only if $\Delta = 0$. -/
theorem commute_globalK0Op_trotterMarkovOp_iff {L : ℕ} [NeZero L] (hL : 3 ≤ L) (J Δ : ℝ) :
    Commute (globalK0Op L) (trotterMarkovOp J Δ L) ↔ Δ = 0 := by
  constructor
  · intro hcomm
    let c₀ : FockConfig L := siteAdd (siteAdd (0 : FockConfig L) ((0 : Fin L) + 1)) 0
    have hzero_eq : (0 : FockConfig L) ≠ c₀ := by
      intro h0
      have htot := congrArg totalNumber h0
      simp only [c₀, totalNumber_zero, totalNumber_siteAdd] at htot
      omega
    have hv : (globalK0Op L * trotterMarkovOp J Δ L) (fockKet (0 : FockConfig L)) =
        (trotterMarkovOp J Δ L * globalK0Op L) (fockKet (0 : FockConfig L)) :=
      congrFun (congrArg DFunLike.coe hcomm.eq) (fockKet 0)
    rw [globalK0Op_eq_totalNumberOp] at hv
    have heval := congrArg (fun ψ : FockSpace L ↦ ψ c₀) hv
    rw [trotterMarkovOp_def] at heval
    simp only [mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, totalNumberOp_fockKet, totalNumber_zero,
      Nat.cast_zero, zero_smul, zero_add, one_apply_eq_self, numberOp_fockKet,
      sqrtNumberOp_fockKet, Pi.zero_apply, Real.sqrt_zero, Complex.ofReal_zero, map_zero,
      map_neg, map_add, map_sum, add_zero, sqrtNumberSuccOp_fockKet, Real.sqrt_one,
      Complex.ofReal_one, one_smul, createOp_fockKet, siteAdd_apply_self,
      map_smul, totalNumber_siteAdd, smul_smul, Finsupp.neg_apply, Finsupp.add_apply,
      Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.zero_apply, fockKet_apply, hzero_eq,
      ↓reduceIte, smul_eq_mul, mul_zero, sub_zero] at heval
    have hsum_pos : (0 : ℝ) <
        ∑ i : Fin L, (fockKet (siteAdd (siteAdd 0 (i + 1)) i) c₀).re := by
      refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨0, Finset.mem_univ 0, ?_⟩
      · simp only [fockKet_apply]; split_ifs <;> norm_num
      · simp [c₀]
    have hre := congrArg Complex.re heval
    have hsum_re : ∀ (s : Finset (Fin L)) (f : Fin L → FockSpace L) (c : FockConfig L),
        (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := by
      intro s f c
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha => simp [Finset.sum_insert ha]
    rw [hsum_re, hsum_re] at hre
    have hsq_re : ((Δ : ℂ) ^ 2).re = Δ ^ 2 := by
      simp [sq, Complex.mul_re]
    have hsq_im : ((Δ : ℂ) ^ 2).im = 0 := by
      simp [sq, Complex.mul_im]
    simp only [Finsupp.coe_smul, Finsupp.coe_neg, Finsupp.coe_add, Pi.smul_apply, Pi.neg_apply,
      Pi.add_apply, smul_eq_mul, Complex.re_sum, Complex.neg_re, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Finsupp.zero_apply, hsq_re, hsq_im, zero_mul, mul_zero, sub_zero,
      zero_div, add_zero, zero_add, mul_assoc] at hre
    have htot0 : (((totalNumberOp L) (fockKet 0 - ((Δ : ℂ) ^ 2 * L) • fockKet 0 -
        (2 * ((J : ℂ) ^ 2 + (Δ : ℂ) ^ 2)) • 0)) c₀).re = 0 := by
      simp [map_sub, map_smul, totalNumberOp_fockKet]
    have hsqrt1 : ∀ (i : Fin L) (x : ℝ),
        Real.sqrt (((siteAdd (0 : FockConfig L) (i + 1) i : ℕ) : ℝ) + 1) *
          (Real.sqrt ((((siteAdd (0 : FockConfig L) (i + 1) i + 1 : ℕ)) : ℝ)) * x) = x := by
      intro i x
      have hne : i ≠ i + 1 := fin_succ_ne_self_su11 hL i
      simp [siteAdd_apply_of_ne (0 : FockConfig L) (i + 1) i hne]
    simp only [htot0, hsqrt1, neg_zero, zero_add] at hre
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hre
    have hD2 : Δ ^ 2 = 0 := by nlinarith [sq_nonneg Δ]
    exact sq_eq_zero_iff.mp hD2
  · rintro rfl
    exact commute_globalK0Op_trotterMarkovOp_zero hL J

/-! ### Injectivity of $\hat{K}^-$ and descendant eigenvalue transfer across sectors $N$ -/

private lemma fockSpace_eq_sum_support {L : ℕ} (ψ : FockSpace L) :
    ψ = ∑ n ∈ ψ.support, ψ n • fockKet n := by
  ext m
  have hsum : (∑ n ∈ ψ.support, ψ n • fockKet n) m =
      ∑ n ∈ ψ.support, (ψ n • fockKet n) m := by
    classical
    induction ψ.support using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  rw [hsum]
  simp only [Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hm : m ∈ ψ.support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hbm; simp [hbm]
    · intro hnot; exact absurd hm hnot
  · rw [Finset.sum_eq_zero]
    · exact Finsupp.notMem_support_iff.mp hm
    · intro b hb
      have hbm : b ≠ m := fun h ↦ hm (h ▸ hb)
      simp [hbm]

private lemma fockInner_add_left {L : ℕ} (ψ₁ ψ₂ φ : FockSpace L) :
    fockInner (ψ₁ + ψ₂) φ = fockInner ψ₁ φ + fockInner ψ₂ φ := by
  simp only [fockInner_def]
  exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [star_add, add_mul])

private lemma fockInner_smul_left {L : ℕ} (c : ℂ) (ψ φ : FockSpace L) :
    fockInner (c • ψ) φ = star c * fockInner ψ φ := by
  simp only [fockInner_def, Finsupp.sum, Finsupp.smul_apply, smul_eq_mul, star_mul, mul_assoc,
    Finset.mul_sum]
  refine (Finset.sum_subset (Finsupp.support_smul (b := c) (g := ψ)) fun n _ hn ↦ ?_).trans
    (Finset.sum_congr rfl fun n _ ↦ mul_left_comm _ _ _)
  have hzero : c * ψ n = 0 := by
    simpa [Finsupp.smul_apply, smul_eq_mul] using Finsupp.notMem_support_iff.mp hn
  rcases mul_eq_zero.mp hzero with hc | hψn
  · simp [hc]
  · simp [hψn]

private lemma fockInner_sum_left {L : ℕ} {α : Type*} (s : Finset α)
    (f : α → FockSpace L) (φ : FockSpace L) :
    fockInner (∑ a ∈ s, f a) φ = ∑ a ∈ s, fockInner (f a) φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockInner_def]
  | insert a s ha ih => simp [Finset.sum_insert ha, fockInner_add_left, ih]

private lemma fockInner_add_right {L : ℕ} (ψ φ₁ φ₂ : FockSpace L) :
    fockInner ψ (φ₁ + φ₂) = fockInner ψ φ₁ + fockInner ψ φ₂ := by
  simp only [fockInner_def, Finsupp.add_apply, mul_add]
  exact Finset.sum_add_distrib

private lemma fockInner_neg_right {L : ℕ} (ψ φ : FockSpace L) :
    fockInner ψ (-φ) = -fockInner ψ φ := by
  simp only [fockInner_def, Finsupp.neg_apply, mul_neg, Finsupp.sum, Finset.sum_neg_distrib]

private lemma fockInner_smul_right {L : ℕ} (c : ℂ) (ψ φ : FockSpace L) :
    fockInner ψ (c • φ) = c * fockInner ψ φ := by
  simp only [fockInner_def, Finsupp.smul_apply, smul_eq_mul, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

private lemma fockInner_sum_right {L : ℕ} {α : Type*} (s : Finset α)
    (ψ : FockSpace L) (f : α → FockSpace L) :
    fockInner ψ (∑ a ∈ s, f a) = ∑ a ∈ s, fockInner ψ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fockInner_def]
  | insert a s ha ih => simp [Finset.sum_insert ha, fockInner_add_right, ih]

private lemma fockInner_fockKet_right {L : ℕ} (ψ : FockSpace L) (n : FockConfig L) :
    fockInner ψ (fockKet n) = star (ψ n) := by
  rw [fockSpace_eq_sum_support ψ, fockInner_sum_left]
  simp only [fockInner_smul_left, fockInner_fockKet, mul_ite, mul_one, mul_zero]
  by_cases hn : n ∈ ψ.support
  · rw [Finset.sum_eq_single n]
    · simp [Finsupp.mem_support_iff.mp hn]
    · intro b _ hbn; simp [hbn]
    · intro hnot; exact absurd hn hnot
  · rw [Finset.sum_eq_zero]
    · simp [Finsupp.notMem_support_iff.mp hn]
    · intro b hb
      have hbn : b ≠ n := fun h ↦ hn (h ▸ hb)
      simp [hbn]

private lemma fockInner_fockKet_left {L : ℕ} (n : FockConfig L) (ψ : FockSpace L) :
    fockInner (fockKet n) ψ = ψ n := by
  rw [fockInner_def, fockKet_def, Finsupp.sum_single_index (by simp)]
  simp

private lemma fockInner_su11KPlus_eq_su11KMinus {L : ℕ} (i : Fin L) (φ ψ : FockSpace L) :
    fockInner φ (su11KPlusOp L i ψ) = fockInner (su11KMinusOp L i φ) ψ := by
  have hbasis : ∀ m n : FockConfig L,
      fockInner (fockKet m) (su11KPlusOp L i (fockKet n)) =
        fockInner (su11KMinusOp L i (fockKet m)) (fockKet n) := by
    intro m n
    simp only [su11KPlusOp_fockKet, su11KMinusOp_fockKet, fockInner_smul_right,
      fockInner_smul_left, fockInner_fockKet, star_add, star_one, Complex.star_def,
      Complex.conj_natCast]
    by_cases hn0 : n i = 0
    · simp only [hn0, Nat.cast_zero, zero_mul]
      have hne : siteAdd m i ≠ n := by
        intro h
        have := congrFun h i
        simp [hn0] at this
      simp [hne]
    · by_cases h : siteAdd m i = n
      · subst h
        simp
      · have h' : m ≠ siteSub n i := by
          intro hsub
          apply h
          rw [hsub, siteAdd_siteSub_self n i (Nat.one_le_iff_ne_zero.mpr hn0)]
        simp [h, h']
  conv_lhs => rw [fockSpace_eq_sum_support φ, fockSpace_eq_sum_support ψ]
  conv_rhs => rw [fockSpace_eq_sum_support φ, fockSpace_eq_sum_support ψ]
  simp only [map_sum, map_smul, fockInner_sum_left, fockInner_sum_right, fockInner_smul_left,
    fockInner_smul_right, hbasis]

private lemma fockInner_su11KMinus_eq_su11KPlus {L : ℕ} (i : Fin L) (φ ψ : FockSpace L) :
    fockInner φ (su11KMinusOp L i ψ) = fockInner (su11KPlusOp L i φ) ψ := by
  have hbasis : ∀ m n : FockConfig L,
      fockInner (fockKet m) (su11KMinusOp L i (fockKet n)) =
        fockInner (su11KPlusOp L i (fockKet m)) (fockKet n) := by
    intro m n
    simp only [su11KPlusOp_fockKet, su11KMinusOp_fockKet, fockInner_smul_right,
      fockInner_smul_left, fockInner_fockKet, Complex.star_def, Complex.conj_natCast]
    by_cases hm0 : m i = 0
    · simp only [hm0, Nat.cast_zero, zero_mul]
      have hne : m ≠ siteAdd n i := by
        intro h
        have := congrFun h i
        simp [hm0] at this
      simp [hne]
    · by_cases h : m = siteAdd n i
      · subst h
        simp
      · have h' : siteSub m i ≠ n := by
          intro hsub
          apply h
          rw [← hsub, siteAdd_siteSub_self m i (Nat.one_le_iff_ne_zero.mpr hm0)]
        simp [h, h']
  conv_lhs => rw [fockSpace_eq_sum_support φ, fockSpace_eq_sum_support ψ]
  conv_rhs => rw [fockSpace_eq_sum_support φ, fockSpace_eq_sum_support ψ]
  simp only [map_sum, map_smul, fockInner_sum_left, fockInner_sum_right, fockInner_smul_left,
    fockInner_smul_right, hbasis]

private lemma fockInner_globalKPlus_eq_globalKMinus {L : ℕ} (φ ψ : FockSpace L) :
    fockInner φ (globalKPlusOp L ψ) = fockInner (globalKMinusOp L φ) ψ := by
  simp only [globalKPlusOp_def, globalKMinusOp_def, LinearMap.sum_apply, fockInner_sum_right,
    fockInner_sum_left, fockInner_su11KPlus_eq_su11KMinus]

private lemma fockInner_globalKMinus_eq_globalKPlus {L : ℕ} (φ ψ : FockSpace L) :
    fockInner φ (globalKMinusOp L ψ) = fockInner (globalKPlusOp L φ) ψ := by
  simp only [globalKPlusOp_def, globalKMinusOp_def, LinearMap.sum_apply, fockInner_sum_right,
    fockInner_sum_left, fockInner_su11KMinus_eq_su11KPlus]

private lemma fockInner_self_re_nonneg {L : ℕ} (ψ : FockSpace L) :
    0 ≤ (fockInner ψ ψ).re := by
  simp only [fockInner_def, Finsupp.sum, Complex.re_sum]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  have hmul : star (ψ n) * ψ n = (Complex.normSq (ψ n) : ℂ) := by
    rw [← Complex.mul_conj, mul_comm]; rfl
  rw [hmul, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private lemma fockInner_self_re_pos {L : ℕ} {ψ : FockSpace L} (hψ : ψ ≠ 0) :
    0 < (fockInner ψ ψ).re := by
  obtain ⟨n₀, hn₀⟩ := Finsupp.support_nonempty_iff.mpr hψ
  simp only [fockInner_def, Finsupp.sum, Complex.re_sum]
  refine Finset.sum_pos' (fun n _ ↦ ?_) ⟨n₀, hn₀, ?_⟩
  · have hmul : star (ψ n) * ψ n = (Complex.normSq (ψ n) : ℂ) := by
      rw [← Complex.mul_conj, mul_comm]; rfl
    rw [hmul, Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  · have hmul : star (ψ n₀) * ψ n₀ = (Complex.normSq (ψ n₀) : ℂ) := by
      rw [← Complex.mul_conj, mul_comm]; rfl
    rw [hmul, Complex.ofReal_re]
    exact Complex.normSq_pos.mpr (Finsupp.mem_support_iff.mp hn₀)

private lemma fockInner_totalNumberOp_re_nonneg {L : ℕ} (ψ : FockSpace L) :
    0 ≤ (fockInner ψ (totalNumberOp L ψ)).re := by
  have hψ := fockSpace_eq_sum_support ψ
  calc (0 : ℝ) ≤ (fockInner (∑ m ∈ ψ.support, ψ m • fockKet m)
      (totalNumberOp L (∑ n ∈ ψ.support, ψ n • fockKet n))).re := by
        simp only [map_sum, map_smul, totalNumberOp_fockKet, fockInner_sum_left,
          fockInner_sum_right, fockInner_smul_left, fockInner_smul_right, fockInner_fockKet,
          Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ ?_
        by_cases hmn : m = n
        · subst hmn
          simp only [↓reduceIte, mul_one]
          have hmul : ψ m * ((totalNumber m : ℂ) * star (ψ m)) =
              (Complex.normSq (ψ m) : ℂ) * (totalNumber m : ℂ) := by
            calc ψ m * ((totalNumber m : ℂ) * star (ψ m))
                = (ψ m * star (ψ m)) * (totalNumber m : ℂ) := by ring
              _ = (Complex.normSq (ψ m) : ℂ) * (totalNumber m : ℂ) := by
                rw [Complex.star_def, Complex.mul_conj]
          rw [hmul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
          exact mul_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)
        · simp [Ne.symm hmn]
    _ = (fockInner ψ (totalNumberOp L ψ)).re := by rw [← hψ]

/-- For every chain of length $L \ge 1$, the global $\mathfrak{su}(1,1)$ raising/lowering
operator $\hat{K}^- = \sum_{i=1}^L \sqrt{\hat{n}_i}\hat{a}_i^\dagger$ is injective on
`FockSpace L`, since $\|\hat{K}^- \psi\|^2 = \|\hat{K}^+ \psi\|^2 + 2\langle \psi | \hat{N} |
\psi \rangle + L \|\psi\|^2 \ge L \|\psi\|^2 > 0$ for $\psi \ne 0$. -/
theorem globalKMinusOp_injective {L : ℕ} (hL : 1 ≤ L) :
    Function.Injective (globalKMinusOp L) := by
  rw [injective_iff_map_eq_zero]
  intro ψ hψ
  by_contra hne
  have hcomm := congrFun (congrArg DFunLike.coe (globalKPlusOp_mul_globalKMinusOp_sub L)) ψ
  rw [globalK0Op_eq_totalNumberOp] at hcomm
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hψ, map_zero, zero_sub, LinearMap.smul_apply,
    LinearMap.neg_apply, LinearMap.add_apply, one_apply_eq_self] at hcomm
  have hneg : globalKMinusOp L (globalKPlusOp L ψ) =
      -((2 : ℂ) • totalNumberOp L ψ + (L : ℂ) • ψ) := by
    have h2L : (2 : ℂ) * ((L : ℂ) / 2) = (L : ℂ) := by ring
    have hmod : -(-(2 : ℂ) • -((totalNumberOp L) ψ + ((L : ℂ) / 2) • ψ)) =
        -((2 : ℂ) • ((totalNumberOp L) ψ + ((L : ℂ) / 2) • ψ)) := by module
    calc globalKMinusOp L (globalKPlusOp L ψ)
        = -(-(globalKMinusOp L (globalKPlusOp L ψ))) := (neg_neg _).symm
      _ = -(-(2 : ℂ) • -((totalNumberOp L) ψ + ((L : ℂ) / 2) • ψ)) := congrArg Neg.neg hcomm
      _ = -((2 : ℂ) • totalNumberOp L ψ + (L : ℂ) • ψ) :=
          hmod.trans (by rw [smul_add, smul_smul, h2L])
  have hinner : fockInner (globalKMinusOp L ψ) (globalKMinusOp L ψ) =
      fockInner (globalKPlusOp L ψ) (globalKPlusOp L ψ) +
        2 * fockInner ψ (totalNumberOp L ψ) + (L : ℂ) * fockInner ψ ψ := by
    have h0 : fockInner ψ (globalKMinusOp L (globalKPlusOp L ψ)) =
        fockInner (globalKPlusOp L ψ) (globalKPlusOp L ψ) :=
      fockInner_globalKMinus_eq_globalKPlus ψ (globalKPlusOp L ψ)
    rw [hneg, fockInner_neg_right, fockInner_add_right, fockInner_smul_right,
      fockInner_smul_right] at h0
    rw [← fockInner_globalKPlus_eq_globalKMinus, hψ, map_zero]
    have hzero : fockInner ψ (0 : FockSpace L) = 0 := by simp [fockInner_def]
    rw [hzero]
    linear_combination h0
  have hre := congrArg Complex.re hinner
  rw [hψ, fockInner_def] at hre
  simp only [Finsupp.sum_zero_index, Complex.zero_re, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero] at hre
  have h1 := fockInner_self_re_nonneg (globalKPlusOp L ψ)
  have h2 := fockInner_totalNumberOp_re_nonneg ψ
  have h3 := fockInner_self_re_pos hne
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- $\hat{K}^-$ maps any state supported in the $N$-boson sector to a state supported in the
$(N + 1)$-boson sector. -/
theorem totalNumber_support_globalKMinusOp {L N : ℕ} {ψ : FockSpace L}
    (hsupp : ∀ m : FockConfig L, ψ m ≠ 0 → totalNumber m = N) :
    ∀ m : FockConfig L, globalKMinusOp L ψ m ≠ 0 → totalNumber m = N + 1 := by
  intro m hm
  have hsum_apply : ∀ {α : Type} (s : Finset α) (f : α → FockSpace L) (c : FockConfig L),
      (∑ a ∈ s, f a) c = ∑ a ∈ s, f a c := by
    intro α s f c
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  rw [fockSpace_eq_sum_support ψ] at hm
  simp only [globalKMinusOp_def, LinearMap.sum_apply, map_sum, map_smul, su11KMinusOp_fockKet] at hm
  have hsum1 : (∑ x ∈ ψ.support, ψ x • ∑ x_1 : Fin L,
      ((x x_1 : ℂ) + 1) • fockKet (siteAdd x x_1)) m =
      ∑ x ∈ ψ.support, (ψ x • ∑ x_1 : Fin L,
        ((x x_1 : ℂ) + 1) • fockKet (siteAdd x x_1)) m :=
    hsum_apply ψ.support _ m
  rw [hsum1] at hm
  obtain ⟨i, hi_mem, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  simp only [Finsupp.smul_apply, smul_eq_mul] at hi
  have hi' := right_ne_zero_of_mul hi
  have hsum2 : (∑ x_1 : Fin L, ((i x_1 : ℂ) + 1) • fockKet (siteAdd i x_1)) m =
      ∑ x_1 : Fin L, (((i x_1 : ℂ) + 1) • fockKet (siteAdd i x_1)) m :=
    hsum_apply Finset.univ _ m
  rw [hsum2] at hi'
  obtain ⟨n, _, hni⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
  simp only [Finsupp.smul_apply, fockKet_apply, smul_eq_mul, mul_ite, mul_zero, ne_eq,
    ite_eq_right_iff, Classical.not_imp] at hni
  rw [← hni.1, totalNumber_siteAdd, hsupp i (Finsupp.mem_support_iff.mp hi_mem)]

/-- **Degenerate $\mathfrak{su}(1,1)$ descendant multiplet theorem**: for periodic chains of
length $L \ge 3$ and $\Delta = 0$, if $\psi \ne 0$ is an eigenstate of
$\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ with eigenvalue $\mu$ supported in the $N$-boson
sector, then for every $k \in \mathbb{N}$ the descendant state $(\hat{K}^-)^k \psi$ is nonzero,
supported in the $(N + k)$-boson sector, and an eigenstate of
$\mathcal{M}_{\mathrm{Trotter}}(J, 0)$ with the exact same eigenvalue $\mu$. -/
theorem trotterMarkovOp_zero_delta_eigenstate_descendant {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (J : ℝ) {N : ℕ} {ψ : FockSpace L} (hψ : ψ ≠ 0)
    (hsupp : ∀ m : FockConfig L, ψ m ≠ 0 → totalNumber m = N)
    {ev : ℂ} (heig : trotterMarkovOp J 0 L ψ = ev • ψ) (k : ℕ) :
    ((globalKMinusOp L ^ k) ψ ≠ 0) ∧
      (∀ m : FockConfig L, (globalKMinusOp L ^ k) ψ m ≠ 0 → totalNumber m = N + k) ∧
      (trotterMarkovOp J 0 L ((globalKMinusOp L ^ k) ψ) = ev • ((globalKMinusOp L ^ k) ψ)) := by
  have hL1 : 1 ≤ L := by omega
  have hinj : Function.Injective (globalKMinusOp L) := globalKMinusOp_injective hL1
  have hcomm : Commute (globalKMinusOp L) (trotterMarkovOp J 0 L) :=
    commute_globalKMinusOp_trotterMarkovOp_zero hL J
  induction k with
  | zero =>
    refine ⟨hψ, ?_, heig⟩
    simpa using hsupp
  | succ k ih =>
    rcases ih with ⟨ih_ne, ih_supp, ih_eig⟩
    have hpow : (globalKMinusOp L ^ (k + 1)) ψ = globalKMinusOp L ((globalKMinusOp L ^ k) ψ) := by
      rw [pow_succ', mul_apply_eq_comp]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpow]
      intro h0
      exact ih_ne (hinj (h0.trans (map_zero (globalKMinusOp L)).symm))
    · rw [hpow]
      intro m hm
      have h1 := totalNumber_support_globalKMinusOp ih_supp m hm
      omega
    · rw [hpow]
      have hcomm_apply : globalKMinusOp L (trotterMarkovOp J 0 L ((globalKMinusOp L ^ k) ψ)) =
          trotterMarkovOp J 0 L (globalKMinusOp L ((globalKMinusOp L ^ k) ψ)) :=
        congrFun (congrArg DFunLike.coe hcomm.eq) ((globalKMinusOp L ^ k) ψ)
      rw [← hcomm_apply, ih_eig, map_smul]

end Papers.arxiv_2203_05439
