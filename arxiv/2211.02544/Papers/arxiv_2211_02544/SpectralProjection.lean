module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v2),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02544.CenterGeneration
public import Papers.arxiv_2211_02544.FourierBasis
public import Papers.arxiv_2211_02544.ReconnectionMatrices
public import Papers.arxiv_2211_02544.RibbonAlgebra
public import Mathlib.Order.Disjoint
public import Mathlib.Order.SupIndep

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Data.Fintype.EquivFin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Spectral Projections, Stacked Integer Matrix, $S$-Eigenspaces, and Singlet Identity

This module formalizes the spectral block projections on the bi-partite ribbon graph algebra
$\mathcal{K}(n)$, the stacked integer matrix $\mathcal{L}_{R_1, R_2, R_3}$, the involution $S$
and its $\pm 1$ eigenspaces, and the singlet/pair decomposition (`arXiv:2211.02544v2`, end of
Section 3 and Section 4, under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2211_02544.fourierBlock`, `blockProj`, `range_blockProj`,
  `iSupIndep_fourierBlock`, `iSup_fourierBlock_eq_top`: the Fourier block subspaces
  $V^{\mathrm{Rib}(n) : R_1, R_2, R_3}$ of dimension $g(R_1, R_2, R_3)^2$ and their orthogonal
  central projectors $P^{R_1, R_2, R_3}$.
* `CycleLengthIndex`, `fourierBlock_eq_iInf_ker_tOp`, `stackedMatrixInt`,
  `mem_fourierBlock_iff_stackedMatrixInt_mulVec`, `fourierBlockEquivKerStacked`,
  `finrank_ker_stackedMatrixInt_complex`: common eigenspace characterization via $T_k^{(i)}$ and
  coordinate kernel identification with the stacked integer matrix $\mathcal{L}_{R_1, R_2, R_3}$.
* `SInvK`, `sEigSpacePlus`, `sEigSpaceMinus`, `fourierBlockPlus`, `fourierBlockMinus`,
  `finrank_fourierBlockMinus`, `finrank_fourierBlockPlus`: restriction of the inversion $S$ to
  $\mathcal{K}(n)$, its $\pm 1$ eigenspace decompositions, and block dimensions.
* `singletsSubspace`, `pairsPlusSubspace`, `pairsMinusSubspace`,
  `map_blockProj_pairsMinusSubspace`, `map_blockProj_pairsPlus_sup_singlets`,
  `finrank_fourierBlockPlus_add_inf`, `finrank_singletsSubspace_eq_sum_kronecker`,
  `card_singletRibbonGraphs_eq_sum_kronecker`: singlet and pair subspaces, sharp Grassmann
  relation for projected $+1$ subspaces, and global singlet counting identity.

## Source correspondence

* Equations `VR1R2R3`, `stack`, `Xv`, `dim-`, `dim+sing`, and `sumsinglets` in
  `arXiv:2211.02544v2` (Section 3.3 and Section 4).

## Formalization Notes

* Equation `dim+sing` in `arXiv:2211.02544v2` omits the intersection dimension term when
  projecting `pairsPlusSubspace` and `singletsSubspace` by $P^{R_1, R_2, R_3}$; the sharp identity
  is formalized via Grassmann's formula in `finrank_fourierBlockPlus_add_inf`.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped Matrix RibbonAlgebra TensorProduct
open TauCeti

noncomputable section

private theorem fourierBasis_repr_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → KAlgebra n) :
    (fourierBasis n).repr (∑ i ∈ s, f i) = ∑ i ∈ s, (fourierBasis n).repr (f i) :=
  map_sum (fourierBasis n).repr.toLinearMap f s

private theorem orbitBasis_repr_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → KAlgebra n) :
    (orbitBasis n).repr (∑ i ∈ s, f i) = ∑ i ∈ s, (orbitBasis n).repr (f i) :=
  map_sum (orbitBasis n).repr.toLinearMap f s

private theorem fourierBasis_repr_fourierElemK {n : ℕ} (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
    (fourierBasis n).repr (fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂) =
      Finsupp.single ⟨R, (τ₁, τ₂)⟩ 1 := by
  rw [← fourierBasis_apply n ⟨R, (τ₁, τ₂)⟩, Module.Basis.repr_self]

private theorem fourierBasis_repr_sub {n : ℕ} (x y : KAlgebra n) :
    (fourierBasis n).repr (x - y) = (fourierBasis n).repr x - (fourierBasis n).repr y :=
  map_sub (fourierBasis n).repr.toLinearMap x y

/-! ### 1. Fourier block subspaces and central block projectors -/

/-- The Fourier block subspace $V^{\mathrm{Rib}(n) : R_0, R_1, R_2}$ of $\mathcal{K}(n)$
spanned by the matrix-unit elements $Q^{R_0, R_1, R_2}_{\tau_1, \tau_2}$ (`VR1R2R3`). -/
def fourierBlock (n : ℕ) (R : Fin 3 → n.Partition) : Submodule ℂ (KAlgebra n) :=
  Submodule.span ℂ
    (Set.range fun p :
        Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ×
          Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ↦
      fourierElemK (R 0) (R 1) (R 2) p.1 p.2)

theorem fourierBlock_def (n : ℕ) (R : Fin 3 → n.Partition) :
    fourierBlock n R =
      Submodule.span ℂ
        (Set.range fun p :
            Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ×
              Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ↦
          fourierElemK (R 0) (R 1) (R 2) p.1 p.2) := by
  rfl

theorem fourierElemK_mem_fourierBlock {n : ℕ} (R : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))) :
    fourierElemK (R 0) (R 1) (R 2) τ₁ τ₂ ∈ fourierBlock n R := by
  rw [fourierBlock_def]
  exact Submodule.subset_span ⟨(τ₁, τ₂), rfl⟩

/-- The spectral block projector $P^{R_0, R_1, R_2} : \mathcal{K}(n) \to \mathcal{K}(n)$
given by left multiplication by the central block idempotent `centralBlockIdem R`. -/
def blockProj (n : ℕ) (R : Fin 3 → n.Partition) : KAlgebra n →ₗ[ℂ] KAlgebra n :=
  Algebra.lmul ℂ (KAlgebra n) (centralBlockIdem R)

theorem blockProj_def (n : ℕ) (R : Fin 3 → n.Partition) :
    blockProj n R = Algebra.lmul ℂ (KAlgebra n) (centralBlockIdem R) := by
  rfl

@[simp]
theorem blockProj_apply (n : ℕ) (R : Fin 3 → n.Partition) (x : KAlgebra n) :
    blockProj n R x = centralBlockIdem R * x := by
  rfl

theorem blockProj_fourierElemK {n : ℕ} (R R' : Fin 3 → n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff (R' 0) (R' 1) (R' 2))) :
    blockProj n R (fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂) =
      if R = R' then fourierElemK (R' 0) (R' 1) (R' 2) τ₁ τ₂ else 0 := by
  rw [blockProj_apply, centralBlockIdem_mul_fourierElemK]

theorem blockProj_comp_self (n : ℕ) (R : Fin 3 → n.Partition) :
    (blockProj n R).comp (blockProj n R) = blockProj n R := by
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, blockProj_apply, blockProj_apply, ← mul_assoc,
    centralBlockIdem_mul_self]

theorem blockProj_comp_of_ne {n : ℕ} {R R' : Fin 3 → n.Partition} (h : R ≠ R') :
    (blockProj n R).comp (blockProj n R') = 0 := by
  apply LinearMap.ext; intro x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, blockProj_apply, blockProj_apply, ← mul_assoc,
    centralBlockIdem_mul_of_ne h, zero_mul]

theorem sum_blockProj_eq_id (n : ℕ) :
    ∑ R : Fin 3 → n.Partition, blockProj n R = LinearMap.id := by
  apply LinearMap.ext; intro x
  rw [LinearMap.sum_apply, LinearMap.id_apply]
  simp_rw [blockProj_apply]
  rw [← Finset.sum_mul, sum_centralBlockIdem_eq_one, one_mul]

private theorem blockProj_mem_fourierBlock {n : ℕ} (R : Fin 3 → n.Partition) (x : KAlgebra n) :
    blockProj n R x ∈ fourierBlock n R := by
  rw [← (fourierBasis n).sum_repr x, map_sum]
  refine Submodule.sum_mem _ fun idx _ ↦ ?_
  rw [map_smul, fourierBasis_apply, blockProj_fourierElemK]
  split_ifs with hR
  · subst hR
    exact Submodule.smul_mem _ _ (fourierElemK_mem_fourierBlock idx.1 idx.2.1 idx.2.2)
  · simp

private theorem blockProj_eq_self_of_mem_fourierBlock {n : ℕ} {R : Fin 3 → n.Partition}
    {x : KAlgebra n} (hx : x ∈ fourierBlock n R) :
    blockProj n R x = x := by
  rw [fourierBlock_def] at hx
  refine Submodule.span_induction ?_ (map_zero _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb])
    (fun c _ _ ha ↦ by rw [map_smul, ha]) hx
  rintro y ⟨p, rfl⟩
  rw [blockProj_fourierElemK, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

theorem range_blockProj (n : ℕ) (R : Fin 3 → n.Partition) :
    LinearMap.range (blockProj n R) = fourierBlock n R := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact blockProj_mem_fourierBlock R x
  · intro x hx
    exact ⟨x, blockProj_eq_self_of_mem_fourierBlock hx⟩

theorem mem_fourierBlock_iff {n : ℕ} {R : Fin 3 → n.Partition} {x : KAlgebra n} :
    x ∈ fourierBlock n R ↔ blockProj n R x = x := by
  constructor
  · exact blockProj_eq_self_of_mem_fourierBlock
  · intro h
    rw [← h]
    exact blockProj_mem_fourierBlock R x

/-- The dimension of $V^{\mathrm{Rib}(n) : R_0, R_1, R_2}$ equals $g(R_0, R_1, R_2)^2$. -/
theorem finrank_fourierBlock (n : ℕ) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ (fourierBlock n R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 := by
  rw [fourierBlock_def]
  have hli : LinearIndependent ℂ
      (fun p : Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ×
          Fin (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)) ↦
        fourierElemK (R 0) (R 1) (R 2) p.1 p.2) :=
    (fourierElemK_linearIndependent n).comp (fun p ↦ ⟨R, p⟩) fun p q hpq ↦ by
      cases hpq; rfl
  rw [finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin, sq]

theorem iSupIndep_fourierBlock (n : ℕ) : iSupIndep (fourierBlock n) := by
  rw [iSupIndep_def]
  intro R
  have hker :
      (⨆ (R' : Fin 3 → n.Partition) (_ : R' ≠ R), fourierBlock n R') ≤
        LinearMap.ker (blockProj n R) := by
    refine iSup_le fun R' ↦ iSup_le fun hne ↦ ?_
    intro x hx
    rw [LinearMap.mem_ker, ← blockProj_eq_self_of_mem_fourierBlock hx, ← LinearMap.comp_apply,
      blockProj_comp_of_ne hne.symm, LinearMap.zero_apply]
  rw [disjoint_iff_inf_le]
  intro x ⟨hxR, hxrest⟩
  have hx0 : blockProj n R x = 0 := LinearMap.mem_ker.mp (hker hxrest)
  rw [← blockProj_eq_self_of_mem_fourierBlock hxR, hx0]
  rfl

/-- Direct-sum decomposition $V^{\mathrm{Rib}(n)} = \bigoplus_{R} V^{\mathrm{Rib}(n) : R}$
(`VR1R2R3`). -/
theorem iSup_fourierBlock_eq_top (n : ℕ) :
    (⨆ R : Fin 3 → n.Partition, fourierBlock n R) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ R : Fin 3 → n.Partition, blockProj n R x := by
    have hid := LinearMap.congr_fun (sum_blockProj_eq_id n) x
    rw [LinearMap.sum_apply, LinearMap.id_apply] at hid
    exact hid.symm
  rw [hx]
  exact Submodule.sum_mem _ fun R _ ↦ Submodule.mem_iSup_of_mem R (blockProj_mem_fourierBlock R x)

/-! ### 2. Common eigenspace and stacked integer matrix $\mathcal{L}_{R_1, R_2, R_3}$ -/

/-- Valid single-cycle lengths $k \in \{2, \dots, \min(n, \widetilde{k}_*)\}$ indexing the blocks
of the stacked matrix $\mathcal{L}_{R_1, R_2, R_3}$. -/
abbrev CycleLengthIndex (n kTil : ℕ) : Type :=
  { k : Fin (n + 1) // 2 ≤ k.1 ∧ k.1 ≤ kTil }

/-- **Common Eigenspace Theorem**: for $\widetilde{k}_* \ge k_*(n)$, the Fourier block
$V^{\mathrm{Rib}(n) : R}$ equals the joint eigenspace of all reconnection operators $T_k^{(i)}$
($i \in \{0, 1, 2\}$, $2 \le k \le \min(n, \widetilde{k}_*)$) with eigenvalues
$\chi_{R_i}(T_k) / d(R_i)$. -/
theorem fourierBlock_eq_iInf_ker_tOp {n kTil : ℕ} (hkTil : kStar n ≤ kTil)
    (R : Fin 3 → n.Partition) :
    fourierBlock n R =
      ⨅ (b : Fin 3 × CycleLengthIndex n kTil),
        LinearMap.ker
          (Algebra.lmul ℂ (KAlgebra n)
            (tOpK (n := n) (k := b.2.1.1) b.1 (by have := b.2.2.1; omega)
              (Nat.lt_succ_iff.mp b.2.1.2)) -
            (normSingleCycleChar (R b.1) b.2.1.1 (by have := b.2.2.1; omega)
              (Nat.lt_succ_iff.mp b.2.1.2) : ℂ) • LinearMap.id) := by
  apply le_antisymm
  · refine le_iInf fun b ↦ ?_
    rw [fourierBlock_def, Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, tOpK_mul_fourierElemK,
      sub_self]
  · intro x hx
    rw [Submodule.mem_iInf] at hx
    have hcoeff_zero : ∀ idx : FourierIndex n, idx.1 ≠ R → (fourierBasis n).repr x idx = 0 := by
      intro idx hne
      have hsep : ∃ (i : Fin 3) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k ≤ n), k ≤ kTil ∧
          normSingleCycleChar (idx.1 i) k (by omega) hkn ≠
            normSingleCycleChar (R i) k (by omega) hkn := by
        by_contra hnot
        push Not at hnot
        exact hne (partitionTriple_eq_of_normSingleCycleChar_eq hkTil hnot)
      obtain ⟨i, k, hk2, hkn, hkTil', hlam⟩ := hsep
      let b : Fin 3 × CycleLengthIndex n kTil :=
        (i, ⟨⟨k, Nat.lt_succ_of_le hkn⟩, hk2, hkTil'⟩)
      have hker := LinearMap.mem_ker.mp (hx b)
      let L : KAlgebra n →ₗ[ℂ] KAlgebra n :=
        Algebra.lmul ℂ (KAlgebra n)
          (tOpK (n := n) (k := b.2.1.1) b.1 (by have := b.2.2.1; omega)
            (Nat.lt_succ_iff.mp b.2.1.2)) -
          (normSingleCycleChar (R b.1) b.2.1.1 (by have := b.2.2.1; omega)
            (Nat.lt_succ_iff.mp b.2.1.2) : ℂ) • LinearMap.id
      have hL_basis (idx' : FourierIndex n) :
          L (fourierBasis n idx') =
            ((normSingleCycleChar (idx'.1 i) k (by omega) hkn : ℂ) -
              (normSingleCycleChar (R i) k (by omega) hkn : ℂ)) •
                fourierBasis n idx' := by
        dsimp only [L, b]
        rw [LinearMap.sub_apply, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
          LinearMap.smul_apply, LinearMap.id_apply, fourierBasis_apply, tOpK_mul_fourierElemK,
          ← sub_smul]
      have hLx : L x = ∑ idx' : FourierIndex n, (fourierBasis n).repr x idx' •
          L (fourierBasis n idx') := by
        conv_lhs => rw [← (fourierBasis n).sum_repr x]
        simp only [map_sum, map_smul]
      have hrepr := congrArg (fun y ↦ (fourierBasis n).repr y idx) hker
      change (fourierBasis n).repr (L x) idx = (fourierBasis n).repr 0 idx at hrepr
      rw [hLx, fourierBasis_repr_sum, LinearEquiv.map_zero, Finsupp.coe_zero,
        Pi.zero_apply] at hrepr
      simp_rw [LinearEquiv.map_smul, hL_basis, LinearEquiv.map_smul, smul_smul,
        Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul,
        Module.Basis.repr_self_apply] at hrepr
      rw [Finset.sum_eq_single idx] at hrepr
      · simp only [↓reduceIte, mul_one, mul_eq_zero] at hrepr
        have hdiff_ne :
            ((normSingleCycleChar (idx.1 i) k (by omega) hkn : ℂ) -
              (normSingleCycleChar (R i) k (by omega) hkn : ℂ)) ≠ 0 :=
          sub_ne_zero.mpr (by exact_mod_cast hlam)
        exact hrepr.resolve_right hdiff_ne
      · intro idx' _ hidx'
        simp [hidx']
      · intro hnot
        exact (hnot (Finset.mem_univ idx)).elim
    have hproj : blockProj n R x = x := by
      conv_lhs => rw [← (fourierBasis n).sum_repr x, map_sum]
      conv_rhs => rw [← (fourierBasis n).sum_repr x]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [map_smul, fourierBasis_apply, blockProj_fourierElemK]
      by_cases hR : R = idx.1
      · subst hR; simp
      · simp [hR, hcoeff_zero idx (Ne.symm hR)]
    exact mem_fourierBlock_iff.mpr hproj

/-- The stacked integer matrix $\mathcal{L}_{R_0, R_1, R_2}$ (`stack`, `Xv`) obtained by
vertically stacking the integer shifted matrices
$\mathcal{M}_k^{(i)} - (\chi_{R_i}(T_k) / d(R_i)) I$ for $i \in \{0, 1, 2\}$ and
$2 \le k \le \min(n, \widetilde{k}_*)$. -/
def stackedMatrixInt (n kTil : ℕ) (R : Fin 3 → n.Partition) :
    Matrix ((Fin 3 × CycleLengthIndex n kTil) × TauCeti.PermutationTriple.IsoClass n)
      (TauCeti.PermutationTriple.IsoClass n) ℤ :=
  fun ⟨⟨i, k⟩, s⟩ r ↦
    tOpMatrixInt n k.1.1 i (by have := k.2.1; omega) (Nat.lt_succ_iff.mp k.1.2) s r -
      if s = r then
        normSingleCycleChar (R i) k.1.1 (by have := k.2.1; omega) (Nat.lt_succ_iff.mp k.1.2)
      else 0

theorem stackedMatrixInt_def (n kTil : ℕ) (R : Fin 3 → n.Partition) :
    stackedMatrixInt n kTil R =
      fun ⟨⟨i, k⟩, s⟩ r ↦
        tOpMatrixInt n k.1.1 i (by have := k.2.1; omega) (Nat.lt_succ_iff.mp k.1.2) s r -
          if s = r then
            normSingleCycleChar (R i) k.1.1 (by have := k.2.1; omega) (Nat.lt_succ_iff.mp k.1.2)
          else 0 := by
  rfl

@[simp]
theorem stackedMatrixInt_apply (n kTil : ℕ) (R : Fin 3 → n.Partition)
    (i : Fin 3) (k : CycleLengthIndex n kTil) (s r : TauCeti.PermutationTriple.IsoClass n) :
    stackedMatrixInt n kTil R ((i, k), s) r =
      tOpMatrixInt n k.1.1 i (by have := k.2.1; omega) (Nat.lt_succ_iff.mp k.1.2) s r -
        if s = r then
          normSingleCycleChar (R i) k.1.1 (by have := k.2.1; omega) (Nat.lt_succ_iff.mp k.1.2)
        else 0 := by
  rfl

private theorem stackedMatrixInt_mulVec_eq_repr {n kTil : ℕ}
    (R : Fin 3 → n.Partition) (x : KAlgebra n)
    (b : Fin 3 × CycleLengthIndex n kTil) (s : TauCeti.PermutationTriple.IsoClass n) :
    ((stackedMatrixInt n kTil R).map (Int.cast (R := ℂ)) *ᵥ
        fun r ↦ (orbitBasis n).repr x r) (b, s) =
      (orbitBasis n).repr
        ((Algebra.lmul ℂ (KAlgebra n)
            (tOpK (n := n) (k := b.2.1.1) b.1 (by have := b.2.2.1; omega)
              (Nat.lt_succ_iff.mp b.2.1.2)) -
            (normSingleCycleChar (R b.1) b.2.1.1 (by have := b.2.2.1; omega)
              (Nat.lt_succ_iff.mp b.2.1.2) : ℂ) •
              (LinearMap.id : KAlgebra n →ₗ[ℂ] KAlgebra n)) x) s := by
  rcases b with ⟨i, k⟩
  let hk1 : 1 ≤ k.1.1 := by have := k.2.1; omega
  let hkn : k.1.1 ≤ n := Nat.lt_succ_iff.mp k.1.2
  let f : KAlgebra n →ₗ[ℂ] KAlgebra n :=
    Algebra.lmul ℂ (KAlgebra n) (tOpK (n := n) (k := k.1.1) i hk1 hkn) -
      (normSingleCycleChar (R i) k.1.1 hk1 hkn : ℂ) • LinearMap.id
  have hsub :
      LinearMap.toMatrix (orbitBasis n) (orbitBasis n) f =
        LinearMap.toMatrix (orbitBasis n) (orbitBasis n)
            (Algebra.lmul ℂ (KAlgebra n) (tOpK (n := n) (k := k.1.1) i hk1 hkn)) -
          LinearMap.toMatrix (orbitBasis n) (orbitBasis n)
            ((normSingleCycleChar (R i) k.1.1 hk1 hkn : ℂ) •
              (LinearMap.id : KAlgebra n →ₗ[ℂ] KAlgebra n)) :=
    map_sub (LinearMap.toMatrix (orbitBasis n) (orbitBasis n)).toLinearMap _ _
  have hmat :
      LinearMap.toMatrix (orbitBasis n) (orbitBasis n) f =
        (tOpMatrixInt n k.1.1 i hk1 hkn).map Int.cast -
          (normSingleCycleChar (R i) k.1.1 hk1 hkn : ℂ) • (1 : Matrix _ _ ℂ) := by
    rw [hsub, LinearEquiv.map_smul, LinearMap.toMatrix_id, tOpK_def, toMatrix_orbitBasis_lmul_tOp]
  have hmulVec := congrFun
    (LinearMap.toMatrix_mulVec_repr (orbitBasis n) (orbitBasis n) f x) s
  rw [← hmulVec, hmat]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [stackedMatrixInt_apply, Int.cast_sub]
  by_cases hsr : s = r <;> simp [hsr]

/-- Coordinate kernel identification: an element `x : KAlgebra n` lies in `fourierBlock n R`
if and only if its coordinate vector in `orbitBasis n` lies in the null space of the stacked
integer matrix $\mathcal{L}_{R_0, R_1, R_2}$. -/
theorem mem_fourierBlock_iff_stackedMatrixInt_mulVec {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) (x : KAlgebra n) :
    x ∈ fourierBlock n R ↔
      (stackedMatrixInt n kTil R).map (Int.cast (R := ℂ)) *ᵥ
        (fun r ↦ (orbitBasis n).repr x r) = 0 := by
  rw [fourierBlock_eq_iInf_ker_tOp hkTil R, Submodule.mem_iInf]
  constructor
  · intro hx
    ext ⟨b, s⟩
    rw [Pi.zero_apply, stackedMatrixInt_mulVec_eq_repr R x b s]
    have hxb := LinearMap.mem_ker.mp (hx b)
    rw [hxb, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · intro hmul b
    rw [LinearMap.mem_ker]
    apply (orbitBasis n).repr.injective
    ext s
    rw [LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply,
      ← stackedMatrixInt_mulVec_eq_repr R x b s, hmul, Pi.zero_apply]

/-- Linear isomorphism between the Fourier block `fourierBlock n R` and the complex kernel of
the stacked integer matrix `stackedMatrixInt n kTil R`. -/
def fourierBlockEquivKerStacked {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    fourierBlock n R ≃ₗ[ℂ]
      LinearMap.ker ((stackedMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin :=
  ((orbitBasis n).equivFun).ofSubmodules (fourierBlock n R)
    (LinearMap.ker ((stackedMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin)
    (by
      ext v
      rw [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hfun (u : KAlgebra n) :
          (orbitBasis n).equivFun.toLinearMap u = fun r ↦ (orbitBasis n).repr u r :=
        funext fun r ↦ congrFun ((orbitBasis n).equivFun_apply u) r
      constructor
      · rintro ⟨x, hx, rfl⟩
        change _ *ᵥ ((orbitBasis n).equivFun.toLinearMap x) = 0
        rw [hfun x]
        exact (mem_fourierBlock_iff_stackedMatrixInt_mulVec hkTil R x).mp hx
      · intro hv
        refine ⟨(orbitBasis n).equivFun.symm v, ?_, (orbitBasis n).equivFun.apply_symm_apply v⟩
        rw [mem_fourierBlock_iff_stackedMatrixInt_mulVec hkTil R, ← hfun,
          LinearEquiv.coe_toLinearMap, (orbitBasis n).equivFun.apply_symm_apply v]
        exact hv)

/-- The complex null space of the stacked integer matrix $\mathcal{L}_{R_0, R_1, R_2}$ has
dimension $g(R_0, R_1, R_2)^2$. -/
theorem finrank_ker_stackedMatrixInt_complex {n kTil : ℕ}
    (hkTil : kStar n ≤ kTil) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ
        (LinearMap.ker ((stackedMatrixInt n kTil R).map (Int.cast (R := ℂ))).mulVecLin) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) ^ 2 := by
  rw [← (fourierBlockEquivKerStacked hkTil R).finrank_eq, finrank_fourierBlock]

/-! ### 3. Involution $S$ on $\mathcal{K}(n)$ and spectral eigenspace decomposition -/

/-- Restriction of the permutation-inversion involution $S$ to $\mathcal{K}(n)$. -/
def SInvK (n : ℕ) : KAlgebra n →ₗ[ℂ] KAlgebra n where
  toFun x := ⟨SInv n x.1, SInv_mem_KAlgebra x.2⟩
  map_add' x y := Subtype.ext (map_add (SInv n) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (SInv n) c x.1)

theorem SInvK_def (n : ℕ) :
    SInvK n =
      { toFun := fun x ↦ ⟨SInv n x.1, SInv_mem_KAlgebra x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add (SInv n) x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul (SInv n) c x.1) } := by
  rfl

@[simp]
theorem SInvK_apply (n : ℕ) (x : KAlgebra n) :
    (SInvK n x : PermTensorAlgebra n) = SInv n (x : PermTensorAlgebra n) := by
  rfl

@[simp]
theorem SInvK_SInvK (n : ℕ) (x : KAlgebra n) : SInvK n (SInvK n x) = x :=
  Subtype.ext (SInv_SInv n x.1)

@[simp]
theorem SInvK_orbitBasis (n : ℕ) (r : TauCeti.PermutationTriple.IsoClass n) :
    SInvK n (orbitBasis n r) = orbitBasis n (orbitConj r) :=
  Subtype.ext (by simp [orbitBasis_apply])

@[simp]
theorem SInvK_fourierElemK {n : ℕ} (R₁ R₂ R₃ : n.Partition)
    (τ₁ τ₂ : Fin (TauCeti.spechtKroneckerCoeff R₁ R₂ R₃)) :
    SInvK n (fourierElemK R₁ R₂ R₃ τ₁ τ₂) = fourierElemK R₁ R₂ R₃ τ₂ τ₁ :=
  Subtype.ext (by rw [SInvK_apply, coe_fourierElemK, coe_fourierElemK, SInv_fourierElem])

theorem SInvK_comm_blockProj (n : ℕ) (R : Fin 3 → n.Partition) :
    (SInvK n).comp (blockProj n R) = (blockProj n R).comp (SInvK n) := by
  apply (fourierBasis n).ext
  rintro ⟨R', τ₁, τ₂⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, fourierBasis_apply, blockProj_fourierElemK,
    SInvK_fourierElemK, blockProj_fourierElemK]
  split_ifs with hR
  · rw [SInvK_fourierElemK]
  · rw [map_zero]

/-- The $+1$ eigenspace $V^{\mathrm{Rib}(n)}_{S = +1}$ of the involution $S$ on $\mathcal{K}(n)$. -/
def sEigSpacePlus (n : ℕ) : Submodule ℂ (KAlgebra n) :=
  LinearMap.ker (SInvK n - LinearMap.id)

theorem sEigSpacePlus_def (n : ℕ) :
    sEigSpacePlus n = LinearMap.ker (SInvK n - LinearMap.id) := by
  rfl

@[simp]
theorem mem_sEigSpacePlus_iff {n : ℕ} {x : KAlgebra n} :
    x ∈ sEigSpacePlus n ↔ SInvK n x = x := by
  rw [sEigSpacePlus_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- The $-1$ eigenspace $V^{\mathrm{Rib}(n)}_{S = -1}$ of the involution $S$ on $\mathcal{K}(n)$. -/
def sEigSpaceMinus (n : ℕ) : Submodule ℂ (KAlgebra n) :=
  LinearMap.ker (SInvK n + LinearMap.id)

theorem sEigSpaceMinus_def (n : ℕ) :
    sEigSpaceMinus n = LinearMap.ker (SInvK n + LinearMap.id) := by
  rfl

@[simp]
theorem mem_sEigSpaceMinus_iff {n : ℕ} {x : KAlgebra n} :
    x ∈ sEigSpaceMinus n ↔ SInvK n x = -x := by
  rw [sEigSpaceMinus_def, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]

/-- The $S = +1$ eigenspace within the Fourier block $R$,
$V^{\mathrm{Rib}(n) : R_0, R_1, R_2}_{S = +1}$. -/
def fourierBlockPlus (n : ℕ) (R : Fin 3 → n.Partition) : Submodule ℂ (KAlgebra n) :=
  fourierBlock n R ⊓ sEigSpacePlus n

theorem fourierBlockPlus_def (n : ℕ) (R : Fin 3 → n.Partition) :
    fourierBlockPlus n R = fourierBlock n R ⊓ sEigSpacePlus n := by
  rfl

@[simp]
theorem mem_fourierBlockPlus_iff {n : ℕ} {R : Fin 3 → n.Partition} {x : KAlgebra n} :
    x ∈ fourierBlockPlus n R ↔ x ∈ fourierBlock n R ∧ SInvK n x = x := by
  rw [fourierBlockPlus_def, Submodule.mem_inf, mem_sEigSpacePlus_iff]

/-- The $S = -1$ eigenspace within the Fourier block $R$,
$V^{\mathrm{Rib}(n) : R_0, R_1, R_2}_{S = -1}$. -/
def fourierBlockMinus (n : ℕ) (R : Fin 3 → n.Partition) : Submodule ℂ (KAlgebra n) :=
  fourierBlock n R ⊓ sEigSpaceMinus n

theorem fourierBlockMinus_def (n : ℕ) (R : Fin 3 → n.Partition) :
    fourierBlockMinus n R = fourierBlock n R ⊓ sEigSpaceMinus n := by
  rfl

@[simp]
theorem mem_fourierBlockMinus_iff {n : ℕ} {R : Fin 3 → n.Partition} {x : KAlgebra n} :
    x ∈ fourierBlockMinus n R ↔ x ∈ fourierBlock n R ∧ SInvK n x = -x := by
  rw [fourierBlockMinus_def, Submodule.mem_inf, mem_sEigSpaceMinus_iff]

private theorem two_smul_eq_zero_iff_complex {n : ℕ} {x : KAlgebra n} :
    (2 : ℂ) • x = 0 ↔ x = 0 := by
  constructor
  · intro h
    simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h
  · rintro rfl; exact smul_zero _

private theorem inv_two_smul_add_mem_sEigSpacePlus (n : ℕ) (x : KAlgebra n) :
    ((2 : ℂ)⁻¹ • (x + SInvK n x)) ∈ sEigSpacePlus n := by
  rw [mem_sEigSpacePlus_iff, map_smul, map_add, SInvK_SInvK, add_comm]

private theorem inv_two_smul_sub_mem_sEigSpaceMinus (n : ℕ) (x : KAlgebra n) :
    ((2 : ℂ)⁻¹ • (x - SInvK n x)) ∈ sEigSpaceMinus n := by
  rw [mem_sEigSpaceMinus_iff, map_smul, map_sub, SInvK_SInvK, ← neg_sub, smul_neg]

private theorem inv_two_smul_add_sub_eq (n : ℕ) (x : KAlgebra n) :
    (2 : ℂ)⁻¹ • (x + SInvK n x) + (2 : ℂ)⁻¹ • (x - SInvK n x) = x := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
  norm_num

theorem isCompl_sEigSpacePlus_sEigSpaceMinus (n : ℕ) :
    IsCompl (sEigSpacePlus n) (sEigSpaceMinus n) := by
  refine IsCompl.of_le ?_ ?_
  · intro x ⟨hxP, hxM⟩
    change x ∈ sEigSpacePlus n at hxP
    change x ∈ sEigSpaceMinus n at hxM
    rw [Submodule.mem_bot]
    rw [mem_sEigSpacePlus_iff] at hxP
    rw [mem_sEigSpaceMinus_iff] at hxM
    have hneg : x = -x := hxP.symm.trans hxM
    have h2 : (2 : ℂ) • x = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      exact add_neg_cancel x
    exact two_smul_eq_zero_iff_complex.mp h2
  · intro x _
    rw [← inv_two_smul_add_sub_eq n x]
    exact Submodule.add_mem_sup (inv_two_smul_add_mem_sEigSpacePlus n x)
      (inv_two_smul_sub_mem_sEigSpaceMinus n x)

theorem disjoint_fourierBlockPlus_fourierBlockMinus (n : ℕ) (R : Fin 3 → n.Partition) :
    Disjoint (fourierBlockPlus n R) (fourierBlockMinus n R) :=
  (isCompl_sEigSpacePlus_sEigSpaceMinus n).disjoint.mono inf_le_right inf_le_right

theorem sup_fourierBlockPlus_fourierBlockMinus (n : ℕ) (R : Fin 3 → n.Partition) :
    fourierBlockPlus n R ⊔ fourierBlockMinus n R = fourierBlock n R := by
  apply le_antisymm
  · exact sup_le inf_le_left inf_le_left
  · intro x hx
    have hS : SInvK n x ∈ fourierBlock n R := by
      rw [mem_fourierBlock_iff] at hx ⊢
      calc blockProj n R (SInvK n x) = ((blockProj n R).comp (SInvK n)) x := rfl
        _ = ((SInvK n).comp (blockProj n R)) x := by rw [SInvK_comm_blockProj]
        _ = SInvK n (blockProj n R x) := rfl
        _ = SInvK n x := by rw [hx]
    have hxP : (2 : ℂ)⁻¹ • (x + SInvK n x) ∈ fourierBlockPlus n R := by
      rw [fourierBlockPlus_def, Submodule.mem_inf]
      exact ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ hx hS),
        inv_two_smul_add_mem_sEigSpacePlus n x⟩
    have hxM : (2 : ℂ)⁻¹ • (x - SInvK n x) ∈ fourierBlockMinus n R := by
      rw [fourierBlockMinus_def, Submodule.mem_inf]
      exact ⟨Submodule.smul_mem _ _ (Submodule.sub_mem _ hx hS),
        inv_two_smul_sub_mem_sEigSpaceMinus n x⟩
    rw [← inv_two_smul_add_sub_eq n x]
    exact Submodule.add_mem_sup hxP hxM

theorem iSupIndep_fourierBlockPlus (n : ℕ) : iSupIndep (fourierBlockPlus n) :=
  (iSupIndep_fourierBlock n).mono fun _ ↦ inf_le_left

theorem iSup_fourierBlockPlus_eq (n : ℕ) :
    (⨆ R : Fin 3 → n.Partition, fourierBlockPlus n R) = sEigSpacePlus n := by
  apply le_antisymm
  · exact iSup_le fun _ ↦ inf_le_right
  · intro x hx
    have hsum : x = ∑ R : Fin 3 → n.Partition, blockProj n R x := by
      have hid := LinearMap.congr_fun (sum_blockProj_eq_id n) x
      rw [LinearMap.sum_apply, LinearMap.id_apply] at hid
      exact hid.symm
    rw [hsum]
    refine Submodule.sum_mem _ fun R _ ↦ Submodule.mem_iSup_of_mem R ?_
    rw [mem_fourierBlockPlus_iff]
    refine ⟨blockProj_mem_fourierBlock R x, ?_⟩
    calc SInvK n (blockProj n R x) = ((SInvK n).comp (blockProj n R)) x := rfl
      _ = ((blockProj n R).comp (SInvK n)) x := by rw [SInvK_comm_blockProj]
      _ = blockProj n R (SInvK n x) := rfl
      _ = blockProj n R x := by rw [mem_sEigSpacePlus_iff.mp hx]

theorem iSupIndep_fourierBlockMinus (n : ℕ) : iSupIndep (fourierBlockMinus n) :=
  (iSupIndep_fourierBlock n).mono fun _ ↦ inf_le_left

theorem iSup_fourierBlockMinus_eq (n : ℕ) :
    (⨆ R : Fin 3 → n.Partition, fourierBlockMinus n R) = sEigSpaceMinus n := by
  apply le_antisymm
  · exact iSup_le fun _ ↦ inf_le_right
  · intro x hx
    have hsum : x = ∑ R : Fin 3 → n.Partition, blockProj n R x := by
      have hid := LinearMap.congr_fun (sum_blockProj_eq_id n) x
      rw [LinearMap.sum_apply, LinearMap.id_apply] at hid
      exact hid.symm
    rw [hsum]
    refine Submodule.sum_mem _ fun R _ ↦ Submodule.mem_iSup_of_mem R ?_
    rw [mem_fourierBlockMinus_iff]
    refine ⟨blockProj_mem_fourierBlock R x, ?_⟩
    calc SInvK n (blockProj n R x) = ((SInvK n).comp (blockProj n R)) x := rfl
      _ = ((blockProj n R).comp (SInvK n)) x := by rw [SInvK_comm_blockProj]
      _ = blockProj n R (SInvK n x) := rfl
      _ = blockProj n R (-x) := by rw [mem_sEigSpaceMinus_iff.mp hx]
      _ = -blockProj n R x := map_neg _ _

private theorem card_lt_fin_pair (C : ℕ) :
    Fintype.card { p : Fin C × Fin C // p.1 < p.2 } = C * (C - 1) / 2 := by
  let sLT := Finset.univ.filter fun p : Fin C × Fin C ↦ p.1 < p.2
  let sEQ := Finset.univ.filter fun p : Fin C × Fin C ↦ p.1 = p.2
  let sGT := Finset.univ.filter fun p : Fin C × Fin C ↦ p.2 < p.1
  have h12 : Disjoint sLT sEQ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact (ne_of_lt h1.2) h2.2
  have h12_3 : Disjoint (sLT ∪ sEQ) sGT := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    rw [Finset.mem_filter] at h3
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rw [Finset.mem_filter] at h1
      exact lt_asymm h1.2 h3.2
    · rw [Finset.mem_filter] at h2
      exact (ne_of_lt h3.2).symm h2.2
  have hunion : (sLT ∪ sEQ) ∪ sGT = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, sLT,
      sEQ, sGT]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin] at hcard
  have hswap : sGT.card = sLT.card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr
      { toFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
        invFun := fun p ↦ ⟨(p.1.2, p.1.1), p.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have heq_card : sEQ.card = C := by
    rw [← Fintype.card_subtype]
    have hbij : Fintype.card { p : Fin C × Fin C // p.1 = p.2 } = Fintype.card (Fin C) :=
      Fintype.card_congr
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by cases hab; rfl
          right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_fin] using hbij
  rw [hswap, heq_card] at hcard
  have hlt_eq : Fintype.card { p : Fin C × Fin C // p.1 < p.2 } = sLT.card :=
    Fintype.card_subtype _
  rw [hlt_eq]
  have h2 : 2 * sLT.card = C * (C - 1) := by
    cases C with
    | zero => omega
    | succ k =>
      have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
      rw [Nat.add_sub_cancel]
      omega
  rw [← h2, Nat.mul_div_right _ (by decide)]

private theorem card_le_fin_pair (C : ℕ) :
    Fintype.card { p : Fin C × Fin C // p.1 ≤ p.2 } = C * (C + 1) / 2 := by
  let sLE := Finset.univ.filter fun p : Fin C × Fin C ↦ p.1 ≤ p.2
  let sLT := Finset.univ.filter fun p : Fin C × Fin C ↦ p.1 < p.2
  let sEQ := Finset.univ.filter fun p : Fin C × Fin C ↦ p.1 = p.2
  have hdisj : Disjoint sLT sEQ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact (ne_of_lt h1.2) h2.2
  have hunion : sLT ∪ sEQ = sLE := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, sLT, sEQ, sLE]
    exact le_iff_lt_or_eq.symm
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  have heq_card : sEQ.card = C := by
    rw [← Fintype.card_subtype]
    have hbij : Fintype.card { p : Fin C × Fin C // p.1 = p.2 } = Fintype.card (Fin C) :=
      Fintype.card_congr
        { toFun := fun p ↦ p.1.1
          invFun := fun i ↦ ⟨(i, i), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, hab⟩ ↦ by cases hab; rfl
          right_inv := fun _ ↦ rfl }
    simpa [Fintype.card_fin] using hbij
  have hlt_card : sLT.card = C * (C - 1) / 2 := by
    rw [← Fintype.card_subtype]
    exact card_lt_fin_pair C
  have hle_card : Fintype.card { p : Fin C × Fin C // p.1 ≤ p.2 } = C * (C - 1) / 2 + C := by
    rw [Fintype.card_subtype, ← hcard, hlt_card, heq_card]
  rw [hle_card]
  cases C with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide)]

/-- Dimension formula for the $S = -1$ Fourier block subspace (`dim-`). -/
theorem finrank_fourierBlockMinus (n : ℕ) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ (fourierBlockMinus n R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  let C := TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)
  let v : { p : Fin C × Fin C // p.1 < p.2 } → KAlgebra n :=
    fun p ↦ fourierElemK (R 0) (R 1) (R 2) p.1.1 p.1.2 -
      fourierElemK (R 0) (R 1) (R 2) p.1.2 p.1.1
  have hv_mem : ∀ p, v p ∈ fourierBlockMinus n R := by
    intro p
    rw [mem_fourierBlockMinus_iff]
    refine ⟨Submodule.sub_mem _ (fourierElemK_mem_fourierBlock R p.1.1 p.1.2)
      (fourierElemK_mem_fourierBlock R p.1.2 p.1.1), ?_⟩
    simp only [v, map_sub, SInvK_fourierElemK, neg_sub]
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p₀
    have hrepr := congrArg (fun y ↦ (fourierBasis n).repr y ⟨R, p₀.1⟩) hc
    rw [fourierBasis_repr_sum, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.finsetSum_apply] at hrepr
    simp_rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, v,
      fourierBasis_repr_sub, fourierBasis_repr_fourierElemK,
      Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply] at hrepr
    simp only [Sigma.mk.inj_iff, heq_eq_eq, eq_self, true_and, Prod.mk.eta] at hrepr
    rw [Finset.sum_eq_single p₀] at hrepr
    · have hne : (p₀.1.2, p₀.1.1) ≠ p₀.1 :=
        fun h ↦ (ne_of_lt p₀.2) (congrArg Prod.fst h).symm
      simpa [hne] using hrepr
    · intro p _ hp
      have h1 : p.1 ≠ p₀.1 := fun h ↦ hp (Subtype.ext h)
      have h2 : (p.1.2, p.1.1) ≠ p₀.1 := fun h ↦ by
        have hfst : p.1.2 = p₀.1.1 := congrArg Prod.fst h
        have hsnd : p.1.1 = p₀.1.2 := congrArg Prod.snd h
        exact lt_asymm p.2 (hfst ▸ hsnd ▸ p₀.2)
      simp [h1, h2]
    · intro hnot
      exact (hnot (Finset.mem_univ p₀)).elim
  have hspan_eq : fourierBlockMinus n R = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · intro x hx
      rw [mem_fourierBlockMinus_iff] at hx
      have hdiff : ∀ z ∈ fourierBlock n R, z - SInvK n z ∈ Submodule.span ℂ (Set.range v) := by
        intro z hz
        rw [fourierBlock_def] at hz
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            rw [map_add, add_sub_add_comm]
            exact Submodule.add_mem _ ha hb)
          (fun c a _ ha ↦ by
            rw [map_smul, ← smul_sub]
            exact Submodule.smul_mem _ _ ha) hz
        rintro y ⟨⟨τ₁, τ₂⟩, rfl⟩
        rw [SInvK_fourierElemK]
        rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
        · exact Submodule.subset_span ⟨⟨(τ₁, τ₂), hlt⟩, rfl⟩
        · rw [sub_self]
          exact Submodule.zero_mem _
        · rw [← neg_sub (fourierElemK (R 0) (R 1) (R 2) τ₂ τ₁)]
          exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨(τ₂, τ₁), hgt⟩, rfl⟩)
      have hx_eq : x = (2 : ℂ)⁻¹ • (x - SInvK n x) := by
        rw [hx.2, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
        norm_num
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (hdiff x hx.1)
    · rw [Submodule.span_le]
      rintro y ⟨p, rfl⟩
      exact hv_mem p
  rw [hspan_eq, finrank_span_eq_card hv_li, card_lt_fin_pair C]

/-- Dimension formula for the $S = +1$ Fourier block subspace (`dim+sing`). -/
theorem finrank_fourierBlockPlus (n : ℕ) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ (fourierBlockPlus n R) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 := by
  let C := TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2)
  let v : { p : Fin C × Fin C // p.1 ≤ p.2 } → KAlgebra n :=
    fun p ↦ fourierElemK (R 0) (R 1) (R 2) p.1.1 p.1.2 +
      fourierElemK (R 0) (R 1) (R 2) p.1.2 p.1.1
  have hv_mem : ∀ p, v p ∈ fourierBlockPlus n R := by
    intro p
    rw [mem_fourierBlockPlus_iff]
    refine ⟨Submodule.add_mem _ (fourierElemK_mem_fourierBlock R p.1.1 p.1.2)
      (fourierElemK_mem_fourierBlock R p.1.2 p.1.1), ?_⟩
    simp only [v, map_add, SInvK_fourierElemK, add_comm]
  have hv_li : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p₀
    have hrepr := congrArg (fun y ↦ (fourierBasis n).repr y ⟨R, p₀.1⟩) hc
    rw [fourierBasis_repr_sum, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply,
      Finsupp.finsetSum_apply] at hrepr
    simp_rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, v, LinearEquiv.map_add,
      fourierBasis_repr_fourierElemK, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at hrepr
    simp only [Sigma.mk.inj_iff, heq_eq_eq, eq_self, true_and, Prod.mk.eta] at hrepr
    rw [Finset.sum_eq_single p₀] at hrepr
    · by_cases heq : p₀.1.1 = p₀.1.2
      · have hidx : (p₀.1.2, p₀.1.1) = p₀.1 := Prod.ext heq.symm heq
        simp only [hidx, ↓reduceIte] at hrepr
        have h2 : c p₀ * 2 = 0 := by
          calc c p₀ * 2 = c p₀ * (1 + 1) := by ring
            _ = 0 := hrepr
        exact (mul_eq_zero.mp h2).resolve_right (by norm_num)
      · have hne : (p₀.1.2, p₀.1.1) ≠ p₀.1 := fun h ↦ heq (congrArg Prod.fst h).symm
        simpa [hne] using hrepr
    · intro p _ hp
      have h1 : p.1 ≠ p₀.1 := fun h ↦ hp (Subtype.ext h)
      have h2 : (p.1.2, p.1.1) ≠ p₀.1 := fun h ↦ by
        have hfst : p.1.2 = p₀.1.1 := congrArg Prod.fst h
        have hsnd : p.1.1 = p₀.1.2 := congrArg Prod.snd h
        have heq_lt : p.1.1 = p.1.2 := le_antisymm p.2 (hfst ▸ hsnd ▸ p₀.2)
        exact hp (Subtype.ext (Prod.ext (heq_lt.trans hfst) (heq_lt.symm.trans hsnd)))
      simp [h1, h2]
    · intro hnot
      exact (hnot (Finset.mem_univ p₀)).elim
  have hspan_eq : fourierBlockPlus n R = Submodule.span ℂ (Set.range v) := by
    apply le_antisymm
    · intro x hx
      rw [mem_fourierBlockPlus_iff] at hx
      have hsum : ∀ z ∈ fourierBlock n R, z + SInvK n z ∈ Submodule.span ℂ (Set.range v) := by
        intro z hz
        rw [fourierBlock_def] at hz
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by
            rw [map_add, add_add_add_comm]
            exact Submodule.add_mem _ ha hb)
          (fun c a _ ha ↦ by
            rw [map_smul, ← smul_add]
            exact Submodule.smul_mem _ _ ha) hz
        rintro y ⟨⟨τ₁, τ₂⟩, rfl⟩
        rw [SInvK_fourierElemK]
        rcases le_total τ₁ τ₂ with hle | hge
        · exact Submodule.subset_span ⟨⟨(τ₁, τ₂), hle⟩, rfl⟩
        · rw [add_comm]
          exact Submodule.subset_span ⟨⟨(τ₂, τ₁), hge⟩, rfl⟩
      have hx_eq : x = (2 : ℂ)⁻¹ • (x + SInvK n x) := by
        rw [hx.2, ← two_smul ℂ x, smul_smul]
        norm_num
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (hsum x hx.1)
    · rw [Submodule.span_le]
      rintro y ⟨p, rfl⟩
      exact hv_mem p
  rw [hspan_eq, finrank_span_eq_card hv_li, card_le_fin_pair C]

theorem finrank_sEigSpacePlus (n : ℕ) :
    Module.finrank ℂ (sEigSpacePlus n) =
      ∑ R : Fin 3 → n.Partition,
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
          (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 := by
  have _ : Module.Finite ℂ (KAlgebra n) := Module.Finite.of_basis (orbitBasis n)
  calc Module.finrank ℂ (sEigSpacePlus n)
      = Module.finrank ℂ ↥(⨆ R : Fin 3 → n.Partition, fourierBlockPlus n R) := by
          rw [iSup_fourierBlockPlus_eq n]
    _ = ∑ R : Fin 3 → n.Partition, Module.finrank ℂ (fourierBlockPlus n R) :=
          TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (iSupIndep_fourierBlockPlus n)
    _ = ∑ R : Fin 3 → n.Partition,
          TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
            (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) + 1) / 2 :=
          Finset.sum_congr rfl fun R _ ↦ finrank_fourierBlockPlus n R

theorem finrank_sEigSpaceMinus (n : ℕ) :
    Module.finrank ℂ (sEigSpaceMinus n) =
      ∑ R : Fin 3 → n.Partition,
        TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
          (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  have _ : Module.Finite ℂ (KAlgebra n) := Module.Finite.of_basis (orbitBasis n)
  calc Module.finrank ℂ (sEigSpaceMinus n)
      = Module.finrank ℂ ↥(⨆ R : Fin 3 → n.Partition, fourierBlockMinus n R) := by
          rw [iSup_fourierBlockMinus_eq n]
    _ = ∑ R : Fin 3 → n.Partition, Module.finrank ℂ (fourierBlockMinus n R) :=
          TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (iSupIndep_fourierBlockMinus n)
    _ = ∑ R : Fin 3 → n.Partition,
          TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
            (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 :=
          Finset.sum_congr rfl fun R _ ↦ finrank_fourierBlockMinus n R

/-! ### 4. Singlets, pairs, projector equations, and global singlet identity -/

/-- The singlet subspace $V^{\mathrm{Rib}(n)}_{\mathrm{singlets}}$ spanned by orbit basis
elements $E_r$ fixed by the inversion $S$. -/
def singletsSubspace (n : ℕ) : Submodule ℂ (KAlgebra n) :=
  Submodule.span ℂ
    { x | ∃ r : TauCeti.PermutationTriple.IsoClass n, orbitConj r = r ∧ x = orbitBasis n r }

theorem singletsSubspace_def (n : ℕ) :
    singletsSubspace n =
      Submodule.span ℂ
        { x | ∃ r : TauCeti.PermutationTriple.IsoClass n,
            orbitConj r = r ∧ x = orbitBasis n r } := by
  rfl

/-- The symmetric pair subspace $V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^+}$ spanned by
$E_r + E_{\bar r}$ for non-singlet orbits (`orbitConj r ≠ r`). -/
def pairsPlusSubspace (n : ℕ) : Submodule ℂ (KAlgebra n) :=
  Submodule.span ℂ
    { x | ∃ r : TauCeti.PermutationTriple.IsoClass n,
        orbitConj r ≠ r ∧ x = orbitBasis n r + orbitBasis n (orbitConj r) }

theorem pairsPlusSubspace_def (n : ℕ) :
    pairsPlusSubspace n =
      Submodule.span ℂ
        { x | ∃ r : TauCeti.PermutationTriple.IsoClass n,
            orbitConj r ≠ r ∧ x = orbitBasis n r + orbitBasis n (orbitConj r) } := by
  rfl

/-- The antisymmetric pair subspace $V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^-}$ spanned by
$E_r - E_{\bar r}$ for non-singlet orbits (`orbitConj r ≠ r`). -/
def pairsMinusSubspace (n : ℕ) : Submodule ℂ (KAlgebra n) :=
  Submodule.span ℂ
    { x | ∃ r : TauCeti.PermutationTriple.IsoClass n,
        orbitConj r ≠ r ∧ x = orbitBasis n r - orbitBasis n (orbitConj r) }

theorem pairsMinusSubspace_def (n : ℕ) :
    pairsMinusSubspace n =
      Submodule.span ℂ
        { x | ∃ r : TauCeti.PermutationTriple.IsoClass n,
            orbitConj r ≠ r ∧ x = orbitBasis n r - orbitBasis n (orbitConj r) } := by
  rfl

theorem sEigSpaceMinus_eq_pairsMinusSubspace (n : ℕ) :
    sEigSpaceMinus n = pairsMinusSubspace n := by
  apply le_antisymm
  · intro x hx
    rw [mem_sEigSpaceMinus_iff] at hx
    have hx_eq : x = (2 : ℂ)⁻¹ • (x - SInvK n x) := by
      rw [hx, sub_neg_eq_add, ← two_smul ℂ x, smul_smul]
      norm_num
    have hexp : x - SInvK n x =
        ∑ r : TauCeti.PermutationTriple.IsoClass n,
          (orbitBasis n).repr x r • (orbitBasis n r - orbitBasis n (orbitConj r)) := by
      conv_lhs => rw [← (orbitBasis n).sum_repr x]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, SInvK_orbitBasis, ← smul_sub]
    rw [hx_eq, hexp]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_)
    by_cases hconj : orbitConj r = r
    · rw [hconj, sub_self]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨r, hconj, rfl⟩
  · rw [pairsMinusSubspace_def, Submodule.span_le]
    rintro _ ⟨r, _, rfl⟩
    rw [SetLike.mem_coe, mem_sEigSpaceMinus_iff, map_sub, SInvK_orbitBasis, SInvK_orbitBasis,
      orbitConj_orbitConj, neg_sub]

private theorem repr_singletsSubspace_eq_zero {n : ℕ} {x : KAlgebra n}
    (hx : x ∈ singletsSubspace n) {r : TauCeti.PermutationTriple.IsoClass n}
    (hr : orbitConj r ≠ r) :
    (orbitBasis n).repr x r = 0 := by
  classical
  rw [singletsSubspace_def] at hx
  refine Submodule.span_induction ?_ (by rw [LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply])
    (fun a b _ _ ha hb ↦ by rw [LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply, ha, hb,
      add_zero])
    (fun c a _ ha ↦ by rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ha, mul_zero]) hx
  rintro _ ⟨s, hs, rfl⟩
  rw [Module.Basis.repr_self_apply]
  have hne : s ≠ r := fun heq ↦ hr (heq ▸ hs)
  simp [hne]

private theorem repr_pairsPlusSubspace_eq_zero {n : ℕ} {x : KAlgebra n}
    (hx : x ∈ pairsPlusSubspace n) {r : TauCeti.PermutationTriple.IsoClass n}
    (hr : orbitConj r = r) :
    (orbitBasis n).repr x r = 0 := by
  classical
  rw [pairsPlusSubspace_def] at hx
  refine Submodule.span_induction ?_ (by rw [LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply])
    (fun a b _ _ ha hb ↦ by rw [LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply, ha, hb,
      add_zero])
    (fun c a _ ha ↦ by rw [LinearEquiv.map_smul, Finsupp.smul_apply, smul_eq_mul, ha, mul_zero]) hx
  rintro _ ⟨s, hs, rfl⟩
  rw [LinearEquiv.map_add, Finsupp.coe_add, Pi.add_apply, Module.Basis.repr_self_apply,
    Module.Basis.repr_self_apply]
  have hne1 : s ≠ r := fun heq ↦ hs (by rw [heq, hr])
  have hne2 : orbitConj s ≠ r := fun heq ↦ hs <|
    heq.trans (hr.symm.trans ((congrArg orbitConj heq).symm.trans (orbitConj_orbitConj s)))
  simp [hne1, hne2]

theorem disjoint_pairsPlusSubspace_singletsSubspace (n : ℕ) :
    Disjoint (pairsPlusSubspace n) (singletsSubspace n) := by
  rw [disjoint_iff_inf_le]
  intro x ⟨hxP, hxS⟩
  rw [Submodule.mem_bot]
  apply (orbitBasis n).repr.injective
  ext r
  rw [LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
  by_cases hconj : orbitConj r = r
  · exact repr_pairsPlusSubspace_eq_zero hxP hconj
  · exact repr_singletsSubspace_eq_zero hxS hconj

theorem sup_pairsPlusSubspace_singletsSubspace (n : ℕ) :
    pairsPlusSubspace n ⊔ singletsSubspace n = sEigSpacePlus n := by
  apply le_antisymm
  · refine sup_le ?_ ?_
    · rw [pairsPlusSubspace_def, Submodule.span_le]
      rintro _ ⟨r, _, rfl⟩
      rw [SetLike.mem_coe, mem_sEigSpacePlus_iff, map_add, SInvK_orbitBasis, SInvK_orbitBasis,
        orbitConj_orbitConj, add_comm]
    · rw [singletsSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, mem_sEigSpacePlus_iff, SInvK_orbitBasis, hr]
  · intro x hx
    rw [mem_sEigSpacePlus_iff] at hx
    have hx_eq : x = (2 : ℂ)⁻¹ • (x + SInvK n x) := by
      rw [hx, ← two_smul ℂ x, smul_smul]
      norm_num
    have hexp : x + SInvK n x =
        ∑ r : TauCeti.PermutationTriple.IsoClass n,
          (orbitBasis n).repr x r • (orbitBasis n r + orbitBasis n (orbitConj r)) := by
      conv_lhs => rw [← (orbitBasis n).sum_repr x]
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, SInvK_orbitBasis, ← smul_add]
    rw [hx_eq, hexp]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ ?_)
    by_cases hconj : orbitConj r = r
    · rw [hconj, ← two_smul ℂ (orbitBasis n r)]
      exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hconj, rfl⟩))
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨r, hconj, rfl⟩)

theorem finrank_pairsPlusSubspace_eq_finrank_pairsMinusSubspace (n : ℕ) :
    Module.finrank ℂ (pairsPlusSubspace n) = Module.finrank ℂ (pairsMinusSubspace n) := by
  let idx : TauCeti.PermutationTriple.IsoClass n ≃
      Fin (Fintype.card (TauCeti.PermutationTriple.IsoClass n)) :=
    Fintype.equivFin (TauCeti.PermutationTriple.IsoClass n)
  let sgn : TauCeti.PermutationTriple.IsoClass n → ℂ :=
    fun r ↦ if idx r < idx (orbitConj r) then 1 else -1
  have hsgn_sq : ∀ r, sgn r * sgn r = 1 := fun r ↦ by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_ne : ∀ r, orbitConj r ≠ r → sgn (orbitConj r) = -sgn r := by
    intro r hr
    have hneq : idx r ≠ idx (orbitConj r) := fun h ↦ hr (idx.injective h).symm
    dsimp only [sgn]
    rw [orbitConj_orbitConj]
    rcases lt_or_gt_of_ne hneq with hlt | hgt
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hlt).elim),
        ite_eq_right_iff.mpr (fun hnot ↦ absurd (lt_trans hlt hnot) (lt_irrefl _))]
    · rw [ite_eq_right_iff.mpr (fun hnot ↦ absurd (lt_trans hnot hgt) (lt_irrefl _)),
        ite_eq_left_iff.mpr (fun hnot ↦ (hnot hgt).elim), neg_neg]
  let φ : KAlgebra n →ₗ[ℂ] KAlgebra n :=
    (orbitBasis n).constr ℂ fun r ↦ sgn r • orbitBasis n r
  have hφ_inv : ∀ x, φ (φ x) = x := by
    intro x
    have hcomp : φ.comp φ = LinearMap.id := (orbitBasis n).ext fun r ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_smul,
        Module.Basis.constr_basis, smul_smul, hsgn_sq, one_smul]
    exact LinearMap.congr_fun hcomp x
  let e : KAlgebra n ≃ₗ[ℂ] KAlgebra n :=
    LinearEquiv.ofLinearMap φ φ (LinearMap.ext hφ_inv) (LinearMap.ext hφ_inv)
  have hmap : (pairsPlusSubspace n).map e.toLinearMap = pairsMinusSubspace n := by
    apply le_antisymm
    · rw [pairsPlusSubspace_def, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      change φ (orbitBasis n r + orbitBasis n (orbitConj r)) ∈ pairsMinusSubspace n
      rw [map_add, Module.Basis.constr_basis, Module.Basis.constr_basis, hsgn_ne r hr]
      have heq : sgn r • orbitBasis n r + (-sgn r) • orbitBasis n (orbitConj r) =
          sgn r • (orbitBasis n r - orbitBasis n (orbitConj r)) := by
        rw [neg_smul, smul_sub]; rfl
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩)
    · rw [pairsMinusSubspace_def, Submodule.span_le]
      rintro _ ⟨r, hr, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_map]
      refine ⟨sgn r • (orbitBasis n r + orbitBasis n (orbitConj r)),
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, rfl⟩), ?_⟩
      change φ (sgn r • (orbitBasis n r + orbitBasis n (orbitConj r))) = _
      rw [map_smul, map_add, Module.Basis.constr_basis, Module.Basis.constr_basis,
        hsgn_ne r hr, smul_add, smul_smul, hsgn_sq, one_smul, neg_smul, smul_neg, smul_smul,
        hsgn_sq, one_smul, ← sub_eq_add_neg]
  exact (e.ofSubmodules (pairsPlusSubspace n) (pairsMinusSubspace n) hmap).finrank_eq

theorem finrank_singletsSubspace_eq_card (n : ℕ) :
    Module.finrank ℂ (singletsSubspace n) =
      Nat.card { r : TauCeti.PermutationTriple.IsoClass n // orbitConj r = r } := by
  let v : { r : TauCeti.PermutationTriple.IsoClass n // orbitConj r = r } → KAlgebra n :=
    fun r ↦ orbitBasis n r.1
  have hv_li : LinearIndependent ℂ v :=
    (orbitBasis n).linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange :
      Set.range v =
        { x | ∃ r : TauCeti.PermutationTriple.IsoClass n,
            orbitConj r = r ∧ x = orbitBasis n r } := by
    ext x
    rw [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨⟨r, hr⟩, h⟩ ↦ ⟨r, hr, h.symm⟩, fun ⟨r, hr, h⟩ ↦ ⟨⟨r, hr⟩, h.symm⟩⟩
  rw [singletsSubspace_def, ← hrange, finrank_span_eq_card hv_li, Nat.card_eq_fintype_card]

theorem map_blockProj_pairsMinusSubspace (n : ℕ) (R : Fin 3 → n.Partition) :
    Submodule.map (blockProj n R) (pairsMinusSubspace n) = fourierBlockMinus n R := by
  rw [← sEigSpaceMinus_eq_pairsMinusSubspace n]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_fourierBlockMinus_iff]
    refine ⟨blockProj_mem_fourierBlock R x, ?_⟩
    calc SInvK n (blockProj n R x) = ((SInvK n).comp (blockProj n R)) x := rfl
      _ = ((blockProj n R).comp (SInvK n)) x := by rw [SInvK_comm_blockProj]
      _ = blockProj n R (SInvK n x) := rfl
      _ = blockProj n R (-x) := by rw [mem_sEigSpaceMinus_iff.mp hx]
      _ = -blockProj n R x := map_neg _ _
  · intro x hx
    rw [mem_fourierBlockMinus_iff] at hx
    refine ⟨x, mem_sEigSpaceMinus_iff.mpr hx.2, ?_⟩
    exact blockProj_eq_self_of_mem_fourierBlock hx.1

/-- Second equality of (`dim-`): $P^R(V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^-})$ has dimension
$g(R_0, R_1, R_2)(g(R_0, R_1, R_2) - 1)/2$. -/
theorem finrank_map_blockProj_pairsMinusSubspace (n : ℕ) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ (Submodule.map (blockProj n R) (pairsMinusSubspace n)) =
      TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) *
        (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) - 1) / 2 := by
  rw [map_blockProj_pairsMinusSubspace, finrank_fourierBlockMinus]

theorem map_blockProj_pairsPlus_sup_singlets (n : ℕ) (R : Fin 3 → n.Partition) :
    Submodule.map (blockProj n R) (pairsPlusSubspace n) ⊔
        Submodule.map (blockProj n R) (singletsSubspace n) =
      fourierBlockPlus n R := by
  rw [← Submodule.map_sup, sup_pairsPlusSubspace_singletsSubspace]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_fourierBlockPlus_iff]
    refine ⟨blockProj_mem_fourierBlock R x, ?_⟩
    calc SInvK n (blockProj n R x) = ((SInvK n).comp (blockProj n R)) x := rfl
      _ = ((blockProj n R).comp (SInvK n)) x := by rw [SInvK_comm_blockProj]
      _ = blockProj n R (SInvK n x) := rfl
      _ = blockProj n R x := by rw [mem_sEigSpacePlus_iff.mp hx]
  · intro x hx
    rw [mem_fourierBlockPlus_iff] at hx
    refine ⟨x, mem_sEigSpacePlus_iff.mpr hx.2, ?_⟩
    exact blockProj_eq_self_of_mem_fourierBlock hx.1

/-- Sharp Grassmann correction to (`dim+sing`): the dimensions of the projected pair and singlet
subspaces sum to $\dim V^{\mathrm{Rib}(n) : R}_{S = +1}$ plus the dimension of their intersection.
-/
theorem finrank_fourierBlockPlus_add_inf (n : ℕ) (R : Fin 3 → n.Partition) :
    Module.finrank ℂ (fourierBlockPlus n R) +
        Module.finrank ℂ
          (Submodule.map (blockProj n R) (pairsPlusSubspace n) ⊓
            Submodule.map (blockProj n R) (singletsSubspace n) : Submodule ℂ (KAlgebra n)) =
      Module.finrank ℂ (Submodule.map (blockProj n R) (pairsPlusSubspace n)) +
        Module.finrank ℂ (Submodule.map (blockProj n R) (singletsSubspace n)) := by
  rw [← map_blockProj_pairsPlus_sup_singlets n R]
  exact Submodule.finrank_sup_add_finrank_inf_eq _ _

private theorem nat_mul_succ_div_two_eq (m : ℕ) :
    m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
  cases m with
  | zero => simp
  | succ k =>
    have hmul : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
    rw [Nat.add_sub_cancel, hmul, Nat.add_mul_div_left _ _ (by decide)]

/-- Global singlet dimension identity (`sumsinglets`):
$\dim V^{\mathrm{Rib}(n)}_{\mathrm{singlets}} = \sum_{R_0, R_1, R_2 \vdash n} g(R_0, R_1, R_2)$. -/
theorem finrank_singletsSubspace_eq_sum_kronecker (n : ℕ) :
    Module.finrank ℂ (singletsSubspace n) =
      ∑ R : Fin 3 → n.Partition, TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) := by
  have hplus_eq :
      Module.finrank ℂ (sEigSpacePlus n) =
        Module.finrank ℂ (pairsPlusSubspace n) + Module.finrank ℂ (singletsSubspace n) := by
    have hgr := Submodule.finrank_sup_add_finrank_inf_eq
      (pairsPlusSubspace n) (singletsSubspace n)
    rw [sup_pairsPlusSubspace_singletsSubspace,
      (disjoint_pairsPlusSubspace_singletsSubspace n).eq_bot, finrank_bot, add_zero] at hgr
    exact hgr
  have hminus_eq :
      Module.finrank ℂ (sEigSpaceMinus n) = Module.finrank ℂ (pairsPlusSubspace n) := by
    rw [sEigSpaceMinus_eq_pairsMinusSubspace,
      finrank_pairsPlusSubspace_eq_finrank_pairsMinusSubspace]
  have hsum_rel :
      Module.finrank ℂ (sEigSpacePlus n) =
        Module.finrank ℂ (sEigSpaceMinus n) +
          ∑ R : Fin 3 → n.Partition, TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) := by
    rw [finrank_sEigSpacePlus, finrank_sEigSpaceMinus, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun R _ ↦ ?_
    exact nat_mul_succ_div_two_eq (TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2))
  omega

/-- Global singlet counting identity (`sumsinglets`): the number of $S$-invariant bi-partite
ribbon graphs with $n$ edges equals $\sum_{R_0, R_1, R_2 \vdash n} g(R_0, R_1, R_2)$. -/
theorem card_singletRibbonGraphs_eq_sum_kronecker (n : ℕ) :
    Nat.card { r : TauCeti.PermutationTriple.IsoClass n // orbitConj r = r } =
      ∑ R : Fin 3 → n.Partition, TauCeti.spechtKroneckerCoeff (R 0) (R 1) (R 2) := by
  rw [← finrank_singletsSubspace_eq_card n, finrank_singletsSubspace_eq_sum_kronecker n]

end

end Papers.arxiv_2211_02544
