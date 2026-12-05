module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Kronecker coefficients from algebras of bi-partite ribbon graphs", arXiv:2211.02544 (v1),
   https://arxiv.org/abs/2211.02544, DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02544.RibbonAlgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basic
public import TauCeti.RepresentationTheory.CharacterTable.ClassSum.Basis
public import TauCeti.RepresentationTheory.Symmetric.Partitions

import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Group.Stone.Basic
import TauCeti.GroupTheory.Perm.Partition

/-!
# Central Reconnection Operators and Unitary Time Evolution

This module formalizes the central reconnection (Hamiltonian) operators $T_k^{(i)}$ on the
bi-partite ribbon graph algebra $\mathcal{K}(n)$ and their Hilbert-space unitary time evolution
(`arXiv:2211.02544v1`, Section 3.3).

## Main declarations

* `Papers.arxiv_2211_02544.singleCyclePartition`, `singleCycleClass`, `singleCycleSum`,
  `singleCycleCenter`: the single-cycle partition $[k, 1^{n-k}]$, conjugacy class $\mathcal{C}_k$,
  and central element $T_k$.
* `tOp`, `tOp_mem_KAlgebra`, `tOp_comm_of_mem_KAlgebra`, `tOp_mem_center_KAlgebra`, `tOp_mul_comm`,
  `tensorStar_tOp`, `gInner_orbitElem_tOp`: the commuting Hermitian reconnection operators
  $T_k^{(i)}$ ($i \in \{0, 1, 2\}$) in $\mathcal{Z}(\mathcal{K}(n))$.
* `kAlgebraToHilbert`, `inner_kAlgebraToHilbert`, `tOpCLM`, `isSelfAdjoint_tOpCLM`,
  `evolveRibbonState`, `evolveOrbitElem`, `gInner_evolveRibbonState`: Hilbert-space isometry,
  self-adjointness, and unitary time evolution $E_r(t) = e^{-i t T_k^{(i)}} E_r$.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped TensorProduct RibbonAlgebra InnerProductSpace
open TauCeti

noncomputable section

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

/-! ### 1. Single-cycle partitions, conjugacy classes, and central sums -/

/-- The single-cycle partition $[k, 1^{n-k}] \vdash n$ for `1 ≤ k ≤ n`. When `k = 1`, this
coincides with `TauCeti.Nat.Partition.ones n`. -/
def singleCyclePartition (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) : n.Partition where
  parts := k ::ₘ Multiset.replicate (n - k) 1
  parts_pos {i} hi := by
    rw [Multiset.mem_cons] at hi
    rcases hi with rfl | hi
    · exact hk
    · rw [Multiset.eq_of_mem_replicate hi]
      exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    omega

theorem singleCyclePartition_parts (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (singleCyclePartition n k hk hkn).parts = k ::ₘ Multiset.replicate (n - k) 1 := by
  rfl

theorem singleCyclePartition_parts_of_two_le (n k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) :
    (singleCyclePartition n k (by omega) hkn).parts = k ::ₘ Multiset.replicate (n - k) 1 := by
  rfl

@[simp]
theorem singleCyclePartition_one (n : ℕ) (hk : 1 ≤ 1) (h1n : 1 ≤ n) :
    singleCyclePartition n 1 hk h1n = TauCeti.Nat.Partition.ones n := by
  ext1
  rw [singleCyclePartition_parts, TauCeti.Nat.Partition.ones_parts]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h1n
  subst hm
  simp [Multiset.replicate_succ]

/-- The conjugacy class $\mathcal{C}_k \subset S_n$ of permutations of cycle shape
`[k, 1^{n-k}]`. -/
def singleCycleClass (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ConjClasses (Equiv.Perm (Fin n)) :=
  TauCeti.partitionEquivConjClasses n (singleCyclePartition n k hk hkn)

theorem singleCycleClass_def (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    singleCycleClass n k hk hkn =
      TauCeti.partitionEquivConjClasses n (singleCyclePartition n k hk hkn) := by
  rfl

@[simp]
theorem singleCycleClass_one (n : ℕ) (hk : 1 ≤ 1) (h1n : 1 ≤ n) :
    singleCycleClass n 1 hk h1n = ConjClasses.mk 1 := by
  rw [singleCycleClass_def]
  apply (TauCeti.partitionEquivConjClasses n).symm.injective
  rw [Equiv.symm_apply_apply]
  ext1
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition_one,
    Fintype.card_fin, singleCyclePartition_one, TauCeti.Nat.Partition.ones_parts]

theorem mk_eq_singleCycleClass_iff {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : Equiv.Perm (Fin n)} :
    ConjClasses.mk σ = singleCycleClass n k (by omega) hkn ↔
      σ.IsCycle ∧ σ.support.card = k := by
  rw [singleCycleClass_def, ← Equiv.symm_apply_eq, Nat.Partition.ext_iff,
    TauCeti.parts_partitionEquivConjClasses_symm_mk, singleCyclePartition_parts]
  constructor
  · intro h
    have hfilt := congrArg (Multiset.filter (fun m : ℕ ↦ 2 ≤ m)) h
    have hlhs :
        (σ.partition.parts.filter (fun m : ℕ ↦ 2 ≤ m)) = σ.cycleType := by
      rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.filter_fullCycleType_eq_cycleType]
    have hrhs :
        ((k ::ₘ Multiset.replicate (n - k) 1).filter (fun m : ℕ ↦ 2 ≤ m)) = {k} := by
      rw [Multiset.filter_cons, ite_eq_left_iff.mpr (fun hnot ↦ (hnot hk).elim),
        Multiset.filter_eq_nil.mpr]
      · simp
      · intro a ha
        rw [Multiset.eq_of_mem_replicate ha]
        omega
    rw [hlhs, hrhs] at hfilt
    exact Equiv.Perm.cycleType_eq_singleton_iff.mp hfilt
  · rintro ⟨hcyc, hcard⟩
    rw [Equiv.Perm.parts_partition_of_isCycle hcyc, Fintype.card_fin, hcard]

theorem mem_singleCycleClass_carrier_iff {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {σ : Equiv.Perm (Fin n)} :
    σ ∈ (singleCycleClass n k (by omega) hkn).carrier ↔
      σ.IsCycle ∧ σ.support.card = k := by
  rw [ConjClasses.mem_carrier_iff_mk_eq]
  exact mk_eq_singleCycleClass_iff hk hkn

/-- The central conjugacy-class sum $T_k = \sum_{\sigma \in \mathcal{C}_k} \sigma \in F[S_n]$. -/
def singleCycleSum (F : Type*) [Semiring F] (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    MonoidAlgebra F (Equiv.Perm (Fin n)) :=
  TauCeti.classSum F (singleCycleClass n k hk hkn)

theorem singleCycleSum_def (F : Type*) [Semiring F] (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    singleCycleSum F n k hk hkn = TauCeti.classSum F (singleCycleClass n k hk hkn) := by
  rfl

@[simp]
theorem singleCycleSum_coeff (F : Type*) [Semiring F] (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (singleCycleSum F n k hk hkn).coeff σ =
      if ConjClasses.mk σ = singleCycleClass n k hk hkn then 1 else 0 := by
  rw [singleCycleSum_def, TauCeti.classSum_coeff]

@[simp]
theorem singleCycleSum_one (F : Type*) [Semiring F] (n : ℕ) (hk : 1 ≤ 1) (h1n : 1 ≤ n) :
    singleCycleSum F n 1 hk h1n = 1 := by
  rw [singleCycleSum_def, singleCycleClass_one, TauCeti.classSum_mk_one]

theorem singleCycleSum_mem_center (F : Type*) [CommSemiring F] (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    singleCycleSum F n k hk hkn ∈
      Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin n))) := by
  rw [singleCycleSum_def]
  exact TauCeti.classSum_mem_center F (singleCycleClass n k hk hkn)

/-- The single-cycle class sum $T_k$ as an element of $\mathcal{Z}(F[S_n])$. -/
def singleCycleCenter (F : Type*) [CommSemiring F] (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin n))) :=
  TauCeti.classSumCenter (singleCycleClass n k hk hkn)

theorem singleCycleCenter_def (F : Type*) [CommSemiring F] (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    singleCycleCenter F n k hk hkn = TauCeti.classSumCenter (singleCycleClass n k hk hkn) := by
  rfl

@[simp]
theorem singleCycleCenter_coe (F : Type*) [CommSemiring F] (n k : ℕ) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    ((singleCycleCenter F n k hk hkn :
        Subalgebra.center F (MonoidAlgebra F (Equiv.Perm (Fin n)))) :
      MonoidAlgebra F (Equiv.Perm (Fin n))) = singleCycleSum F n k hk hkn := by
  rw [singleCycleCenter_def, TauCeti.classSumCenter_coe, singleCycleSum_def]

@[simp]
theorem singleCycleCenter_one (F : Type*) [CommSemiring F] (n : ℕ) (hk : 1 ≤ 1) (h1n : 1 ≤ n) :
    singleCycleCenter F n 1 hk h1n = 1 := by
  rw [singleCycleCenter_def, singleCycleClass_one, TauCeti.classSumCenter_mk_one]

/-! ### 2. Reconnection / Hamiltonian operators $T_k^{(i)}$ on $\mathcal{K}(n)$ -/

/-- The reconnection / Hamiltonian operators $T_k^{(i)} \in \mathbb{C}(S_n) \otimes \mathbb{C}(S_n)$
for $i \in \{0, 1, 2\}$ (corresponding to $T_k^{(1)}, T_k^{(2)}, T_k^{(3)}$ in equation `tki`):
$T_k^{(1)} = T_k \otimes 1$, $T_k^{(2)} = 1 \otimes T_k$, and
$T_k^{(3)} = \sum_{\sigma \in \mathcal{C}_k} \sigma \otimes \sigma$. -/
def tOp (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) : PermTensorAlgebra n :=
  match i with
  | 0 => singleCycleSum ℂ n k hk hkn ⊗ₜ[ℂ] 1
  | 1 => 1 ⊗ₜ[ℂ] singleCycleSum ℂ n k hk hkn
  | 2 => ∑ σ : (singleCycleClass n k hk hkn).carrier,
      MonoidAlgebra.single (σ : Equiv.Perm (Fin n)) 1 ⊗ₜ[ℂ]
        MonoidAlgebra.single (σ : Equiv.Perm (Fin n)) 1

theorem tOp_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOp n k i hk hkn =
      match i with
      | 0 => singleCycleSum ℂ n k hk hkn ⊗ₜ[ℂ] 1
      | 1 => 1 ⊗ₜ[ℂ] singleCycleSum ℂ n k hk hkn
      | 2 => ∑ σ : (singleCycleClass n k hk hkn).carrier,
          MonoidAlgebra.single (σ : Equiv.Perm (Fin n)) 1 ⊗ₜ[ℂ]
            MonoidAlgebra.single (σ : Equiv.Perm (Fin n)) 1 := by
  rfl

@[simp]
theorem tOp_zero_apply (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOp n k 0 hk hkn = singleCycleSum ℂ n k hk hkn ⊗ₜ[ℂ] 1 := by
  rfl

@[simp]
theorem tOp_one_apply (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOp n k 1 hk hkn = 1 ⊗ₜ[ℂ] singleCycleSum ℂ n k hk hkn := by
  rfl

@[simp]
theorem tOp_two_apply (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOp n k 2 hk hkn =
      ∑ σ : (singleCycleClass n k hk hkn).carrier,
        MonoidAlgebra.single (σ : Equiv.Perm (Fin n)) 1 ⊗ₜ[ℂ]
          MonoidAlgebra.single (σ : Equiv.Perm (Fin n)) 1 := by
  rfl

@[simp]
theorem tOp_one (n : ℕ) (i : Fin 3) (hk : 1 ≤ 1) (h1n : 1 ≤ n) :
    tOp n 1 i hk h1n = 1 := by
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [tOp_zero_apply, singleCycleSum_one]; rfl
  · rw [tOp_one_apply, singleCycleSum_one]; rfl
  · rw [tOp_two_apply]
    have hcarrier :
        (singleCycleClass n 1 hk h1n).carrier = {(1 : Equiv.Perm (Fin n))} := by
      rw [singleCycleClass_one, ConjClasses.carrier_mk_one]
    have hsub : Subsingleton (singleCycleClass n 1 hk h1n).carrier := by
      rw [hcarrier]; infer_instance
    let u : (singleCycleClass n 1 hk h1n).carrier :=
      ⟨1, ConjClasses.mem_carrier_iff_mk_eq.mpr (singleCycleClass_one n hk h1n).symm⟩
    have huniv : (Finset.univ : Finset (singleCycleClass n 1 hk h1n).carrier) = {u} := by
      ext x
      simp [Subsingleton.elim x u]
    rw [huniv, Finset.sum_singleton]
    rfl

private theorem permPairBasis_repr_tOp_two (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (tOp n k 2 hk hkn) p =
      if ConjClasses.mk p.1 = singleCycleClass n k hk hkn ∧ p.1 = p.2 then 1 else 0 := by
  classical
  rw [tOp_two_apply, map_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hpt (τ : Equiv.Perm (Fin n)) :
      (MonoidAlgebra.single τ (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single τ 1 :
        PermTensorAlgebra n) = permPairBasis n (τ, τ) :=
    (permPairBasis_apply n (τ, τ)).symm
  simp_rw [hpt, Module.Basis.repr_self_apply]
  by_cases hp : ConjClasses.mk p.1 = singleCycleClass n k hk hkn ∧ p.1 = p.2
  · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hp).elim)]
    let σ₀ : (singleCycleClass n k hk hkn).carrier :=
      ⟨p.1, ConjClasses.mem_carrier_iff_mk_eq.mpr hp.1⟩
    rw [Finset.sum_eq_single σ₀]
    · exact ite_eq_left_iff.mpr fun hne ↦ (hne (Prod.ext rfl hp.2)).elim
    · intro σ _ hσ
      exact ite_eq_right_iff.mpr fun heq ↦ (hσ (Subtype.ext (congrArg Prod.fst heq))).elim
    · intro hnot; exact (hnot (Finset.mem_univ σ₀)).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hp h).elim)]
    refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun heq ↦ (hp ?_).elim
    have h1 : p.1 = σ := (congrArg Prod.fst heq).symm
    have h2 : p.2 = σ := (congrArg Prod.snd heq).symm
    exact ⟨h1.symm ▸ ConjClasses.mem_carrier_iff_mk_eq.mp σ.property, h1.trans h2.symm⟩

theorem permPairBasis_repr_tOp (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (tOp n k i hk hkn) p =
      match i with
      | 0 => if ConjClasses.mk p.1 = singleCycleClass n k hk hkn ∧ p.2 = 1 then 1 else 0
      | 1 => if p.1 = 1 ∧ ConjClasses.mk p.2 = singleCycleClass n k hk hkn then 1 else 0
      | 2 => if ConjClasses.mk p.1 = singleCycleClass n k hk hkn ∧ p.1 = p.2 then 1 else 0 := by
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [tOp_zero_apply, permPairBasis_repr_tmul, singleCycleSum_coeff, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h1 : ConjClasses.mk p.1 = singleCycleClass n k hk hkn
    · by_cases h2 : p.2 = 1
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
    · simp [h1]
  · rw [tOp_one_apply, permPairBasis_repr_tmul, singleCycleSum_coeff, MonoidAlgebra.one_def,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h1 : p.1 = 1
    · by_cases h2 : ConjClasses.mk p.2 = singleCycleClass n k hk hkn
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1, Ne.symm h1]
  · exact permPairBasis_repr_tOp_two n k hk hkn p

private theorem conjClasses_mk_conj {n : ℕ} (μ σ : Equiv.Perm (Fin n)) :
    ConjClasses.mk (μ * σ * μ⁻¹) = ConjClasses.mk σ :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨μ⁻¹, by group⟩)

private theorem conjClasses_mk_inv_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ConjClasses.mk σ⁻¹ = ConjClasses.mk σ := by
  rw [ConjClasses.mk_eq_mk_iff_isConj]
  exact Equiv.Perm.partition_eq_of_isConj.mpr
    (Nat.Partition.ext (Equiv.Perm.parts_partition_inv σ))

theorem tOp_mem_KAlgebra (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOp n k i hk hkn ∈ KAlgebra n := by
  rw [mem_KAlgebra_iff_repr_conj]
  intro μ p
  rw [permPairBasis_repr_tOp, permPairBasis_repr_tOp]
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [conjClasses_mk_conj, conj_eq_one_iff]
  · simp only [conjClasses_mk_conj, conj_eq_one_iff]
  · simp only [conjClasses_mk_conj, mul_left_inj, mul_right_inj]

private theorem center_tmul_one_comm {n : ℕ}
    {z : MonoidAlgebra ℂ (Equiv.Perm (Fin n))}
    (hz : z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))))
    (x : PermTensorAlgebra n) :
    (z ⊗ₜ[ℂ] (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n)))) * x =
      x * (z ⊗ₜ[ℂ] (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n)))) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Subalgebra.mem_center_iff.mp hz a]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

private theorem one_tmul_center_comm {n : ℕ}
    {z : MonoidAlgebra ℂ (Equiv.Perm (Fin n))}
    (hz : z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin n))))
    (x : PermTensorAlgebra n) :
    ((1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) ⊗ₜ[ℂ] z) * x =
      x * ((1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) ⊗ₜ[ℂ] z) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Subalgebra.mem_center_iff.mp hz b]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

theorem tOp_comm_of_mem_KAlgebra {n k : ℕ} (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    {x : PermTensorAlgebra n} (hx : x ∈ KAlgebra n) :
    tOp n k i hk hkn * x = x * tOp n k i hk hkn := by
  rcases fin3_cases i with rfl | rfl | rfl
  · exact center_tmul_one_comm (singleCycleSum_mem_center ℂ n k hk hkn) x
  · exact one_tmul_center_comm (singleCycleSum_mem_center ℂ n k hk hkn) x
  · rw [tOp_two_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← permPairBasis_apply n ((σ : Equiv.Perm (Fin n)), (σ : Equiv.Perm (Fin n)))]
    exact mem_KAlgebra_iff.mp hx σ

theorem tOp_mem_center_KAlgebra (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩ : KAlgebra n) ∈
      Subalgebra.center ℂ (KAlgebra n) := by
  rw [Subalgebra.mem_center_iff]
  intro y
  exact Subtype.ext (tOp_comm_of_mem_KAlgebra i hk hkn y.2).symm

theorem tOp_mul_comm (n k₁ k₂ : ℕ) (i₁ i₂ : Fin 3)
    (hk₁ : 1 ≤ k₁) (h₁n : k₁ ≤ n) (hk₂ : 1 ≤ k₂) (h₂n : k₂ ≤ n) :
    tOp n k₁ i₁ hk₁ h₁n * tOp n k₂ i₂ hk₂ h₂n =
      tOp n k₂ i₂ hk₂ h₂n * tOp n k₁ i₁ hk₁ h₁n :=
  tOp_comm_of_mem_KAlgebra i₁ hk₁ h₁n (tOp_mem_KAlgebra n k₂ i₂ hk₂ h₂n)

@[simp]
theorem tensorStar_tOp (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tensorStar n (tOp n k i hk hkn) = tOp n k i hk hkn := by
  apply (permPairBasis n).repr.injective
  ext p
  rw [repr_tensorStar, permPairBasis_repr_tOp, permPairBasis_repr_tOp]
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [conjClasses_mk_inv_perm, inv_eq_one]
    split_ifs <;> simp
  · simp only [conjClasses_mk_inv_perm, inv_eq_one]
    split_ifs <;> simp
  · simp only [conjClasses_mk_inv_perm, inv_inj]
    split_ifs <;> simp

theorem gInner_tOp_left (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x y : PermTensorAlgebra n) :
    gInner (tOp n k i hk hkn * x) y = gInner x (tOp n k i hk hkn * y) := by
  rw [gInner_mul_left, tensorStar_tOp]

theorem gInner_tOp_right (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x y : PermTensorAlgebra n) :
    gInner (x * tOp n k i hk hkn) y = gInner x (y * tOp n k i hk hkn) := by
  rw [gInner_mul_right, tensorStar_tOp]

theorem gInner_orbitElem_tOp (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    gInner (orbitElem n s) (tOp n k i hk hkn * orbitElem n r) =
      gInner (tOp n k i hk hkn * orbitElem n s) (orbitElem n r) :=
  (gInner_tOp_left n k i hk hkn (orbitElem n s) (orbitElem n r)).symm

/-! ### 3. Hilbert-space unitary time evolution $E_r(t) = e^{-i t T_k^{(i)}} E_r$ -/

/-- The canonical Hilbert-space isomorphism from $\mathcal{K}(n)$ (equipped with `gInner`) onto
`EuclideanSpace ℂ (TauCeti.PermutationTriple.IsoClass n)`, mapping $E_r$ to
$|Orb(r)|^{-1/2} e_r$. -/
def kAlgebraToHilbert (n : ℕ) :
    KAlgebra n ≃ₗ[ℂ] EuclideanSpace ℂ (TauCeti.PermutationTriple.IsoClass n) :=
  LinearEquiv.ofLinearMap
    ((orbitBasis n).constr ℂ fun r ↦
      (((orbitCard r : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • EuclideanSpace.single r 1)
    ((EuclideanSpace.basisFun (TauCeti.PermutationTriple.IsoClass n) ℂ).toBasis.constr ℂ fun r ↦
      (((orbitCard r : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • orbitBasis n r)
    (by
      apply (EuclideanSpace.basisFun (TauCeti.PermutationTriple.IsoClass n) ℂ).toBasis.ext
      intro r
      rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_smul,
        Module.Basis.constr_basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr (orbitCard_pos r))]
      norm_num)
    (by
      apply (orbitBasis n).ext
      intro r
      rw [LinearMap.comp_apply, LinearMap.id_apply, Module.Basis.constr_basis, map_smul,
        ← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis,
        smul_smul, ← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr (orbitCard_pos r))]
      norm_num)

theorem kAlgebraToHilbert_def (n : ℕ) :
    (kAlgebraToHilbert n : KAlgebra n →ₗ[ℂ]
        EuclideanSpace ℂ (TauCeti.PermutationTriple.IsoClass n)) =
      (orbitBasis n).constr ℂ fun r ↦
        (((orbitCard r : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • EuclideanSpace.single r 1 := by
  rfl

@[simp]
theorem kAlgebraToHilbert_orbitBasis (n : ℕ) (r : TauCeti.PermutationTriple.IsoClass n) :
    kAlgebraToHilbert n (orbitBasis n r) =
      (((orbitCard r : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • EuclideanSpace.single r 1 := by
  change (kAlgebraToHilbert n).toLinearMap (orbitBasis n r) = _
  rw [kAlgebraToHilbert_def, Module.Basis.constr_basis]

private theorem inner_kAlgebraToHilbert_basis (n : ℕ)
    (r s : TauCeti.PermutationTriple.IsoClass n) :
    ⟪kAlgebraToHilbert n (orbitBasis n r), kAlgebraToHilbert n (orbitBasis n s)⟫_ℂ =
      gInner (orbitElem n r) (orbitElem n s) := by
  rw [kAlgebraToHilbert_orbitBasis, kAlgebraToHilbert_orbitBasis, inner_smul_left,
    inner_smul_right, EuclideanSpace.inner_single_left, gInner_orbitElem]
  have hsingle : (EuclideanSpace.single s (1 : ℂ)) r = if r = s then 1 else 0 := by
    rw [PiLp.single_apply]
  change _ * (_ * (_ * (EuclideanSpace.single s (1 : ℂ)) r)) = _
  rw [hsingle]
  simp only [Complex.conj_ofReal, map_one, mul_ite, mul_one, mul_zero]
  split_ifs with hrs
  · subst hrs
    rw [← Complex.ofReal_mul, ← Real.rpow_add (Nat.cast_pos.mpr (orbitCard_pos r))]
    norm_num [Real.rpow_neg_one]
  · simp

theorem inner_kAlgebraToHilbert {n : ℕ} (x y : KAlgebra n) :
    ⟪kAlgebraToHilbert n x, kAlgebraToHilbert n y⟫_ℂ = gInner (x : PermTensorAlgebra n) y := by
  have hmap (z : KAlgebra n) :
      kAlgebraToHilbert n z =
        ∑ r : TauCeti.PermutationTriple.IsoClass n,
          (orbitBasis n).repr z r • kAlgebraToHilbert n (orbitBasis n r) := by
    conv_lhs => rw [← (orbitBasis n).sum_repr z]
    rw [← LinearEquiv.coe_toLinearMap, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, LinearEquiv.coe_toLinearMap]
  have hx : (x : PermTensorAlgebra n) =
      ∑ r : TauCeti.PermutationTriple.IsoClass n, (orbitBasis n).repr x r • orbitElem n r := by
    have hval := congrArg (fun z : KAlgebra n ↦ (z : PermTensorAlgebra n))
      ((orbitBasis n).sum_repr x)
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    simp only [SetLike.val_smul, orbitBasis_apply] at hval
    exact hval.symm
  have hy : (y : PermTensorAlgebra n) =
      ∑ s : TauCeti.PermutationTriple.IsoClass n, (orbitBasis n).repr y s • orbitElem n s := by
    have hval := congrArg (fun z : KAlgebra n ↦ (z : PermTensorAlgebra n))
      ((orbitBasis n).sum_repr y)
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    simp only [SetLike.val_smul, orbitBasis_apply] at hval
    exact hval.symm
  conv_lhs => rw [hmap x, hmap y]
  conv_rhs => rw [hx, hy]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    gInner_sum_left, gInner_sum_right, gInner_smul_left, gInner_smul_right, starRingEnd_apply]
  simp_rw [inner_kAlgebraToHilbert_basis]

/-- Left multiplication by $T_k^{(i)}$ transferred to the Hilbert space
`EuclideanSpace ℂ (TauCeti.PermutationTriple.IsoClass n)` as a continuous linear map. -/
def tOpCLM (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    EuclideanSpace ℂ (TauCeti.PermutationTriple.IsoClass n) →L[ℂ]
      EuclideanSpace ℂ (TauCeti.PermutationTriple.IsoClass n) :=
  LinearMap.toContinuousLinearMap
    ((kAlgebraToHilbert n).toLinearMap.comp
      ((Algebra.lmul ℂ (KAlgebra n) ⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩).comp
        (kAlgebraToHilbert n).symm.toLinearMap))

theorem tOpCLM_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOpCLM n k i hk hkn =
      LinearMap.toContinuousLinearMap
        ((kAlgebraToHilbert n).toLinearMap.comp
          ((Algebra.lmul ℂ (KAlgebra n) ⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩).comp
            (kAlgebraToHilbert n).symm.toLinearMap)) := by
  rfl

@[simp]
theorem tOpCLM_kAlgebraToHilbert (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : KAlgebra n) :
    tOpCLM n k i hk hkn (kAlgebraToHilbert n x) =
      kAlgebraToHilbert n (⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩ * x) := by
  rw [tOpCLM_def]
  simp [Algebra.coe_lmul_eq_mul]

theorem isSelfAdjoint_tOpCLM (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    IsSelfAdjoint (tOpCLM n k i hk hkn) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ ?_
  change ⟪tOpCLM n k i hk hkn u, v⟫_ℂ = ⟪u, tOpCLM n k i hk hkn v⟫_ℂ
  let x := (kAlgebraToHilbert n).symm u
  let y := (kAlgebraToHilbert n).symm v
  have hu : u = kAlgebraToHilbert n x := ((kAlgebraToHilbert n).apply_symm_apply u).symm
  have hv : v = kAlgebraToHilbert n y := ((kAlgebraToHilbert n).apply_symm_apply v).symm
  rw [hu, hv, tOpCLM_kAlgebraToHilbert, tOpCLM_kAlgebraToHilbert, inner_kAlgebraToHilbert,
    inner_kAlgebraToHilbert]
  exact gInner_tOp_left n k i hk hkn (x : PermTensorAlgebra n) y

/-- Quantum-mechanical time evolution $x(t) = e^{-i t T_k^{(i)}} x$ in $\mathcal{K}(n)$. -/
def evolveRibbonState (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : ℝ) (x : KAlgebra n) : KAlgebra n :=
  (kAlgebraToHilbert n).symm
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • tOpCLM n k i hk hkn)
      (kAlgebraToHilbert n x))

theorem evolveRibbonState_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : ℝ) (x : KAlgebra n) :
    evolveRibbonState n k i hk hkn t x =
      (kAlgebraToHilbert n).symm
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • tOpCLM n k i hk hkn)
          (kAlgebraToHilbert n x)) := by
  rfl

/-- Time evolution $E_r(t) = e^{-i t T_k^{(i)}} E_r$ of an orbit basis element in $\mathcal{K}(n)$.
-/
def evolveOrbitElem (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : ℝ) (r : TauCeti.PermutationTriple.IsoClass n) : KAlgebra n :=
  evolveRibbonState n k i hk hkn t (orbitBasis n r)

theorem evolveOrbitElem_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : ℝ) (r : TauCeti.PermutationTriple.IsoClass n) :
    evolveOrbitElem n k i hk hkn t r = evolveRibbonState n k i hk hkn t (orbitBasis n r) := by
  rfl

@[simp]
theorem evolveRibbonState_zero (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (x : KAlgebra n) :
    evolveRibbonState n k i hk hkn 0 x = x := by
  rw [evolveRibbonState_def]
  simp

theorem evolveRibbonState_add (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t₁ t₂ : ℝ) (x : KAlgebra n) :
    evolveRibbonState n k i hk hkn (t₁ + t₂) x =
      evolveRibbonState n k i hk hkn t₁ (evolveRibbonState n k i hk hkn t₂ x) := by
  rw [evolveRibbonState_def, evolveRibbonState_def, evolveRibbonState_def,
    (kAlgebraToHilbert n).apply_symm_apply]
  have hsmul :
      (-Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) • tOpCLM n k i hk hkn =
        ((t₁ : ℂ) + (t₂ : ℂ)) • ((-Complex.I) • tOpCLM n k i hk hkn) := by
    rw [Complex.ofReal_add, smul_smul]; ring_nf
  have h1 : (-Complex.I * (t₁ : ℂ)) • tOpCLM n k i hk hkn =
      (t₁ : ℂ) • ((-Complex.I) • tOpCLM n k i hk hkn) := by
    rw [smul_smul]; ring_nf
  have h2 : (-Complex.I * (t₂ : ℂ)) • tOpCLM n k i hk hkn =
      (t₂ : ℂ) • ((-Complex.I) • tOpCLM n k i hk hkn) := by
    rw [smul_smul]; ring_nf
  have hexp := NormedSpace.exp_add_smul ((-Complex.I) • tOpCLM n k i hk hkn) (t₁ : ℂ) (t₂ : ℂ)
  rw [hsmul, h1, h2, hexp]
  rfl

theorem gInner_evolveRibbonState (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (t : ℝ) (x y : KAlgebra n) :
    gInner (evolveRibbonState n k i hk hkn t x : PermTensorAlgebra n)
        (evolveRibbonState n k i hk hkn t y) =
      gInner (x : PermTensorAlgebra n) y := by
  have hU := TauCeti.Semigroups.StronglyContinuousGroup.isUnitary_ofBoundedExp
    (tOpCLM n k i hk hkn) (isSelfAdjoint_tOpCLM n k i hk hkn)
  have hstep := hU.inner_map_map (-t) (kAlgebraToHilbert n x) (kAlgebraToHilbert n y)
  rw [TauCeti.Semigroups.StronglyContinuousGroup.ofBoundedExp_apply] at hstep
  have hcoe :
      ((-t : ℝ) : ℂ) • (Complex.I • tOpCLM n k i hk hkn) =
        (-Complex.I * (t : ℂ)) • tOpCLM n k i hk hkn := by
    rw [Complex.ofReal_neg, smul_smul]
    congr 1
    ring
  change ⟪(NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • tOpCLM n k i hk hkn)))
      (kAlgebraToHilbert n x),
    (NormedSpace.exp (((-t : ℝ) : ℂ) • (Complex.I • tOpCLM n k i hk hkn)))
      (kAlgebraToHilbert n y)⟫_ℂ = ⟪kAlgebraToHilbert n x, kAlgebraToHilbert n y⟫_ℂ at hstep
  rw [hcoe] at hstep
  rw [← inner_kAlgebraToHilbert, evolveRibbonState_def, evolveRibbonState_def,
    (kAlgebraToHilbert n).apply_symm_apply, (kAlgebraToHilbert n).apply_symm_apply, hstep,
    inner_kAlgebraToHilbert]

end

end Papers.arxiv_2211_02544
