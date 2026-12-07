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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Combinatorics.PermutationTriple.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.RingTheory.Artinian.Module
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RingTheory.Semisimple.Star

/-!
# The Bi-partite Ribbon Graph Algebra $\mathcal{K}(n)$

This module formalizes the core algebraic and Hilbert-space structure of the permutation
centralizer algebra $\mathcal{K}(n) \subset \mathbb{C}(S_n) \otimes_{\mathbb{C}} \mathbb{C}(S_n)$
introduced in Section 3.2–3.3 of Ben Geloun and Ramgoolam (2022).

## Main declarations

* `Papers.arxiv_2211_02544.PermTensorAlgebra`, `permPairBasis`, `finrank_permTensorAlgebra`:
  the ambient algebra $\mathbb{C}(S_n) \otimes_{\mathbb{C}} \mathbb{C}(S_n)$, its product basis
  indexed by `Equiv.Perm (Fin n) × Equiv.Perm (Fin n)`, and its dimension $(n!)^2$.
* `orbitFinset`, `orbitCard`, `orbitElem`, `orbitElem_eq_orbitSum`,
  `permPairBasis_repr_orbitElem`:
  the diagonal conjugacy orbit sums $E_r$ indexed by `TauCeti.PermutationTriple.IsoClass n`.
* `KAlgebra`, `mem_KAlgebra_iff`, `mem_KAlgebra_iff_repr_conj`, `orbitBasis`,
  `finrank_KAlgebra`:
  the permutation centralizer subalgebra $\mathcal{K}(n)$, its orbit basis $\{E_r\}$, and
  its dimension.
* `gInner`, `gInner_permPairBasis`, `gInner_orbitElem`:
  the sesquilinear inner product $g$ on $\mathbb{C}(S_n) \otimes_{\mathbb{C}} \mathbb{C}(S_n)$
  for which `{E_r}` is orthogonal.
* `SInv`, `orbitConj`, `SInv_orbitElem`, `entrywiseConj`, `tensorStar`:
  the linear inversion involution $S$ and the group-algebra $*$-involution.
* `bdel2`, `bdel2_symm`, `bdel2_mul_left`, `bdel2_nondegenerate`,
  `bdel2_nondegenerate_KAlgebra`, `isSemisimpleRing_KAlgebra`:
  the invariant symmetric non-degenerate bilinear pairing $\boldsymbol{\delta}_2$ and
  semisimplicity of $\mathcal{K}(n)$ under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped TensorProduct
open TauCeti

noncomputable section

/-! ### Ambient tensor algebra and product permutation basis -/

/-- The ambient tensor square $\mathbb{C}(S_n) \otimes_{\mathbb{C}} \mathbb{C}(S_n)$
of the symmetric group algebra. -/
abbrev PermTensorAlgebra (n : ℕ) : Type :=
  MonoidAlgebra ℂ (Equiv.Perm (Fin n)) ⊗[ℂ] MonoidAlgebra ℂ (Equiv.Perm (Fin n))

/-- The product basis of `PermTensorAlgebra n` indexed by permutation pairs
`(α, β) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)`. -/
def permPairBasis (n : ℕ) :
    Module.Basis (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ℂ (PermTensorAlgebra n) :=
  (MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ).tensorProduct
    (MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ)

/-- Unfolding definition of `permPairBasis`. -/
theorem permPairBasis_def (n : ℕ) :
    permPairBasis n =
      (MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ).tensorProduct
        (MonoidAlgebra.basis (Equiv.Perm (Fin n)) ℂ) := by rfl

@[simp]
theorem permPairBasis_apply (n : ℕ) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    permPairBasis n p = MonoidAlgebra.single p.1 1 ⊗ₜ[ℂ] MonoidAlgebra.single p.2 1 := by
  simp [permPairBasis_def, Module.Basis.tensorProduct_apply', MonoidAlgebra.basis_apply]

@[simp]
theorem permPairBasis_repr_tmul (n : ℕ)
    (a b : MonoidAlgebra ℂ (Equiv.Perm (Fin n)))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (a ⊗ₜ[ℂ] b) p = a.coeff p.1 * b.coeff p.2 := by
  rw [permPairBasis_def, Module.Basis.tensorProduct_repr_tmul_apply]
  simp [MonoidAlgebra.basis_repr, smul_eq_mul, mul_comm]

theorem permPairBasis_mul (n : ℕ) (p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    permPairBasis n p * permPairBasis n q = permPairBasis n (p.1 * q.1, p.2 * q.2) := by
  simp [Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single]

theorem permPairBasis_one (n : ℕ) :
    (1 : PermTensorAlgebra n) = permPairBasis n (1, 1) := by
  rw [permPairBasis_apply]; rfl

@[simp]
theorem permPairBasis_repr_one (n : ℕ) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (1 : PermTensorAlgebra n) p = if p = (1, 1) then 1 else 0 := by
  classical
  rw [permPairBasis_one, Module.Basis.repr_self_apply]
  simp [eq_comm]

theorem permPairBasis_repr_mul (n : ℕ) (x y : PermTensorAlgebra n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (x * y) p =
      ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (permPairBasis n).repr x q * (permPairBasis n).repr y (q.1⁻¹ * p.1, q.2⁻¹ * p.2) := by
  classical
  conv_lhs => rw [← (permPairBasis n).sum_repr x, ← (permPairBasis n).sum_repr y]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, permPairBasis_mul,
    map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have huniq :
      ∀ b : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ((a.1 * b.1, a.2 * b.2) = p) ↔ b = (a.1⁻¹ * p.1, a.2⁻¹ * p.2) := by
    intro b; simp [Prod.ext_iff, eq_inv_mul_iff_mul_eq]
  simp only [huniq]
  rw [Finset.sum_eq_single (a.1⁻¹ * p.1, a.2⁻¹ * p.2)]
  · simp [mul_comm]
  · intro b _ hb; simp [hb]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem permPairBasis_repr_conj_basis (n : ℕ) (μ ν : Equiv.Perm (Fin n))
    (x : PermTensorAlgebra n) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr
      (permPairBasis n (μ, ν) * x * permPairBasis n (μ⁻¹, ν⁻¹)) p =
      (permPairBasis n).repr x (μ⁻¹ * p.1 * μ, ν⁻¹ * p.2 * ν) := by
  classical
  conv_lhs => rw [← (permPairBasis n).sum_repr x]
  simp only [Finset.mul_sum, Finset.sum_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    permPairBasis_mul, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
  have huniq :
      ∀ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ((μ * q.1 * μ⁻¹, ν * q.2 * ν⁻¹) = p) ↔
          q = (μ⁻¹ * p.1 * μ, ν⁻¹ * p.2 * ν) := by
    intro q
    simp only [Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1]; group, by rw [← h2]; group⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; group, by rw [h2]; group⟩⟩
  simp only [huniq]
  rw [Finset.sum_eq_single (μ⁻¹ * p.1 * μ, ν⁻¹ * p.2 * ν)]
  · simp
  · intro q _ hq; simp [hq]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem finrank_permTensorAlgebra (n : ℕ) :
    Module.finrank ℂ (PermTensorAlgebra n) = (n.factorial) ^ 2 := by
  rw [Module.finrank_eq_card_basis (permPairBasis n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fin, sq]

/-! ### Diagonal conjugacy orbits and orbit-average elements $E_r$ -/

/-- Decidable equality on `TauCeti.PermutationTriple.IsoClass n`, scoped to `RibbonAlgebra`. -/
@[expose, instance_reducible]
def instDecidableEqIsoClass (n : ℕ) :
    DecidableEq (PermutationTriple.IsoClass n) := fun r s ↦
  Quotient.recOnSubsingleton₂ r s fun t t' ↦
    decidable_of_iff (PermutationTriple.Equivalent t t')
      (by
        simpa only [PermutationTriple.IsoClass.quotient_mk] using
          PermutationTriple.IsoClass.mk_eq_mk_iff.symm)

scoped[Papers.arxiv_2211_02544.RibbonAlgebra]
  attribute [instance] instDecidableEqIsoClass

open scoped RibbonAlgebra

/-- Finiteness of `TauCeti.PermutationTriple.IsoClass n`, scoped to `RibbonAlgebra`. -/
@[expose, instance_reducible]
def instFintypeIsoClass (n : ℕ) : Fintype (PermutationTriple.IsoClass n) :=
  Fintype.ofSurjective PermutationTriple.IsoClass.mk
    PermutationTriple.IsoClass.mk_surjective

scoped[Papers.arxiv_2211_02544.RibbonAlgebra]
  attribute [instance] instFintypeIsoClass

/-- The finset of permutation pairs `(α, β) : Perm (Fin n) × Perm (Fin n)` belonging to the
diagonal conjugacy class `r : PermutationTriple.IsoClass n`. -/
def orbitFinset {n : ℕ} (r : PermutationTriple.IsoClass n) :
    Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦
    PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r

theorem orbitFinset_def {n : ℕ} (r : PermutationTriple.IsoClass n) :
    orbitFinset r =
      Finset.univ.filter fun p ↦
        PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r := by rfl

@[simp]
theorem mem_orbitFinset {n : ℕ} {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    {r : PermutationTriple.IsoClass n} :
    p ∈ orbitFinset r ↔
      PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r := by
  rw [orbitFinset_def, Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ p)

@[simp]
theorem orbitFinset_mk {n : ℕ} (t : PermutationTriple n) :
    orbitFinset (PermutationTriple.IsoClass.mk t) =
      (Finset.univ : Finset (Equiv.Perm (Fin n))).image
        fun μ ↦ (μ * t.σ0 * μ⁻¹, μ * t.σ1 * μ⁻¹) := by
  ext p
  rw [mem_orbitFinset, Finset.mem_image, PermutationTriple.IsoClass.mk_eq_mk_iff,
    PermutationTriple.equivalent_iff_exists_smul_eq]
  constructor
  · rintro ⟨μ, hμ⟩
    refine ⟨μ⁻¹, Finset.mem_univ _, ?_⟩
    have h0 : (μ • PermutationTriple.ofTwo p.1 p.2).σ0 = t.σ0 := by rw [hμ]
    have h1 : (μ • PermutationTriple.ofTwo p.1 p.2).σ1 = t.σ1 := by rw [hμ]
    rw [PermutationTriple.smul_σ0, PermutationTriple.ofTwo_σ0] at h0
    rw [PermutationTriple.smul_σ1, PermutationTriple.ofTwo_σ1] at h1
    ext <;> [rw [← h0]; rw [← h1]] <;> group
  · rintro ⟨μ, _, hμ⟩
    refine ⟨μ⁻¹, PermutationTriple.ext_of_two ?_ ?_⟩
    · have h0 := congrArg Prod.fst hμ
      rw [PermutationTriple.smul_σ0, PermutationTriple.ofTwo_σ0, ← h0]; group
    · have h1 := congrArg Prod.snd hμ
      rw [PermutationTriple.smul_σ1, PermutationTriple.ofTwo_σ1, ← h1]; group

theorem orbitFinset_nonempty {n : ℕ} (r : PermutationTriple.IsoClass n) :
    (orbitFinset r).Nonempty := by
  obtain ⟨t, rfl⟩ := PermutationTriple.IsoClass.mk_surjective r
  refine ⟨(t.σ0, t.σ1), mem_orbitFinset.mpr ?_⟩
  congr 1; exact PermutationTriple.ext_of_two rfl rfl

theorem orbitFinset_disjoint {n : ℕ} {r s : PermutationTriple.IsoClass n} (hrs : r ≠ s) :
    Disjoint (orbitFinset r) (orbitFinset s) := by
  rw [Finset.disjoint_left]
  intro p hpr hps
  rw [mem_orbitFinset] at hpr hps
  exact hrs (hpr.symm.trans hps)

/-- The cardinality of the diagonal conjugacy orbit `r`. -/
def orbitCard {n : ℕ} (r : PermutationTriple.IsoClass n) : ℕ :=
  (orbitFinset r).card

theorem orbitCard_def {n : ℕ} (r : PermutationTriple.IsoClass n) :
    orbitCard r = (orbitFinset r).card := by rfl

theorem orbitCard_pos {n : ℕ} (r : PermutationTriple.IsoClass n) : 0 < orbitCard r :=
  Finset.card_pos.mpr (orbitFinset_nonempty r)

theorem orbitCard_ne_zero_complex {n : ℕ} (r : PermutationTriple.IsoClass n) :
    (orbitCard r : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (orbitCard_pos r).ne'

/-- The orbit-averaged basis element
$E_r = \frac{1}{n!} \sum_{\mu \in S_n} (\mu \tau_1^{(r)} \mu^{-1}) \otimes
(\mu \tau_2^{(r)} \mu^{-1})$ in `PermTensorAlgebra n` (equation `classr`). -/
def orbitElem (n : ℕ) (r : PermutationTriple.IsoClass n) : PermTensorAlgebra n :=
  PermutationTriple.IsoClass.lift
    (fun t ↦ (n.factorial : ℂ)⁻¹ •
      ∑ μ : Equiv.Perm (Fin n), permPairBasis n (μ * t.σ0 * μ⁻¹, μ * t.σ1 * μ⁻¹))
    (fun t t' htt' ↦ by
      obtain ⟨τ, hτ⟩ := PermutationTriple.equivalent_iff_exists_smul_eq.mp htt'
      have h0 : τ * t.σ0 * τ⁻¹ = t'.σ0 := by rw [← PermutationTriple.smul_σ0 τ t, hτ]
      have h1 : τ * t.σ1 * τ⁻¹ = t'.σ1 := by rw [← PermutationTriple.smul_σ1 τ t, hτ]
      congr 1
      refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun μ ↦ ?_
      congr 1
      ext <;> simp only [Equiv.coe_mulRight, ← h0, ← h1] <;> group)
    r

theorem orbitElem_def (n : ℕ) (r : PermutationTriple.IsoClass n) :
    orbitElem n r =
      PermutationTriple.IsoClass.lift
        (fun t ↦ (n.factorial : ℂ)⁻¹ •
          ∑ μ : Equiv.Perm (Fin n), permPairBasis n (μ * t.σ0 * μ⁻¹, μ * t.σ1 * μ⁻¹))
        (fun t t' htt' ↦ by
          obtain ⟨τ, hτ⟩ := PermutationTriple.equivalent_iff_exists_smul_eq.mp htt'
          have h0 : τ * t.σ0 * τ⁻¹ = t'.σ0 := by rw [← PermutationTriple.smul_σ0 τ t, hτ]
          have h1 : τ * t.σ1 * τ⁻¹ = t'.σ1 := by rw [← PermutationTriple.smul_σ1 τ t, hτ]
          congr 1
          refine Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun μ ↦ ?_
          congr 1
          ext <;> simp only [Equiv.coe_mulRight, ← h0, ← h1] <;> group)
        r := by rfl

@[simp]
theorem orbitElem_mk (n : ℕ) (t : PermutationTriple n) :
    orbitElem n (PermutationTriple.IsoClass.mk t) =
      (n.factorial : ℂ)⁻¹ •
        ∑ μ : Equiv.Perm (Fin n), permPairBasis n (μ * t.σ0 * μ⁻¹, μ * t.σ1 * μ⁻¹) := by
  rw [orbitElem_def, PermutationTriple.IsoClass.lift_mk]

theorem orbitElem_eq_orbitSum (n : ℕ) (r : PermutationTriple.IsoClass n) :
    orbitElem n r =
      (orbitCard r : ℂ)⁻¹ • ∑ p ∈ orbitFinset r, permPairBasis n p := by
  classical
  obtain ⟨t, rfl⟩ := PermutationTriple.IsoClass.mk_surjective r
  let f : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
    fun μ ↦ (μ * t.σ0 * μ⁻¹, μ * t.σ1 * μ⁻¹)
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun ν ↦ f ν = (t.σ0, t.σ1))
  have hS_pos : 0 < S.card :=
    Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp [f]⟩⟩
  have hfiber_card :
      ∀ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t),
        (Finset.univ.filter (fun μ ↦ f μ = p)).card = S.card := by
    intro p hp
    rw [orbitFinset_mk, Finset.mem_image] at hp
    obtain ⟨μ₀, _, rfl⟩ := hp
    refine Finset.card_bij (fun μ _ ↦ μ₀⁻¹ * μ) ?_ ?_ ?_
    · intro μ hμ
      rw [Finset.mem_filter] at hμ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hμ' := hμ.2
      simp only [f, Prod.ext_iff] at hμ' ⊢
      exact ⟨by calc (μ₀⁻¹ * μ) * t.σ0 * (μ₀⁻¹ * μ)⁻¹
          = μ₀⁻¹ * (μ * t.σ0 * μ⁻¹) * μ₀ := by group
        _ = μ₀⁻¹ * (μ₀ * t.σ0 * μ₀⁻¹) * μ₀ := by rw [hμ'.1]
        _ = t.σ0 := by group,
        by calc (μ₀⁻¹ * μ) * t.σ1 * (μ₀⁻¹ * μ)⁻¹
          = μ₀⁻¹ * (μ * t.σ1 * μ⁻¹) * μ₀ := by group
        _ = μ₀⁻¹ * (μ₀ * t.σ1 * μ₀⁻¹) * μ₀ := by rw [hμ'.2]
        _ = t.σ1 := by group⟩
    · intro μ₁ _ μ₂ _ h
      simpa [mul_assoc] using congrArg (μ₀ * ·) h
    · intro ν hν
      rw [Finset.mem_filter] at hν
      refine ⟨μ₀ * ν, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, inv_mul_cancel_left μ₀ ν⟩
      have hν' := hν.2
      simp only [f, Prod.ext_iff] at hν' ⊢
      exact ⟨by calc (μ₀ * ν) * t.σ0 * (μ₀ * ν)⁻¹
          = μ₀ * (ν * t.σ0 * ν⁻¹) * μ₀⁻¹ := by group
        _ = μ₀ * t.σ0 * μ₀⁻¹ := by rw [hν'.1],
        by calc (μ₀ * ν) * t.σ1 * (μ₀ * ν)⁻¹
          = μ₀ * (ν * t.σ1 * ν⁻¹) * μ₀⁻¹ := by group
        _ = μ₀ * t.σ1 * μ₀⁻¹ := by rw [hν'.2]⟩
  have hmaps :
      ∀ μ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
        f μ ∈ orbitFinset (PermutationTriple.IsoClass.mk t) := fun μ _ ↦ by
    rw [orbitFinset_mk]; exact Finset.mem_image_of_mem f (Finset.mem_univ μ)
  have hfact : n.factorial = orbitCard (PermutationTriple.IsoClass.mk t) * S.card := by
    calc n.factorial
        = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
            rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      _ = ∑ _μ : Equiv.Perm (Fin n), 1 := by simp
      _ = ∑ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t),
            ∑ _μ ∈ Finset.univ.filter (fun μ ↦ f μ = p), 1 :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t), S.card := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            simp [hfiber_card p hp]
      _ = orbitCard (PermutationTriple.IsoClass.mk t) * S.card := by
            rw [Finset.sum_const, smul_eq_mul, orbitCard_def]
  have hsum :
      (∑ μ : Equiv.Perm (Fin n), permPairBasis n (f μ)) =
        (S.card : ℂ) • ∑ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t),
          permPairBasis n p := by
    calc (∑ μ : Equiv.Perm (Fin n), permPairBasis n (f μ))
        = ∑ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t),
            ∑ μ ∈ Finset.univ.filter (fun μ ↦ f μ = p), permPairBasis n (f μ) :=
            (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ = ∑ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t),
            (S.card : ℂ) • permPairBasis n p := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hcongr :
                ∑ μ ∈ Finset.univ.filter (fun μ ↦ f μ = p), permPairBasis n (f μ) =
                  ∑ _μ ∈ Finset.univ.filter (fun μ ↦ f μ = p), permPairBasis n p :=
              Finset.sum_congr rfl fun μ hμ ↦ by rw [(Finset.mem_filter.mp hμ).2]
            rw [hcongr, Finset.sum_const, hfiber_card p hp, Nat.cast_smul_eq_nsmul]
      _ = (S.card : ℂ) • ∑ p ∈ orbitFinset (PermutationTriple.IsoClass.mk t),
            permPairBasis n p := (Finset.smul_sum).symm
  rw [orbitElem_mk]
  change (n.factorial : ℂ)⁻¹ • (∑ μ : Equiv.Perm (Fin n), permPairBasis n (f μ)) = _
  rw [hsum, hfact, Nat.cast_mul, smul_smul]
  have hS_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  have hcard_ne : (orbitCard (PermutationTriple.IsoClass.mk t) : ℂ) ≠ 0 :=
    orbitCard_ne_zero_complex _
  congr 1; field_simp [hS_ne, hcard_ne]

theorem permPairBasis_repr_orbitElem {n : ℕ}
    (r : PermutationTriple.IsoClass n) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (orbitElem n r) p =
      if PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r then
        (orbitCard r : ℂ)⁻¹
      else 0 := by
  classical
  rw [orbitElem_eq_orbitSum, map_smul, map_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, smul_eq_mul]
  simp only [Module.Basis.repr_self_apply]
  by_cases hp : p ∈ orbitFinset r
  · have hsum : (∑ q ∈ orbitFinset r, if q = p then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single p] <;> simp_all
    simp [hsum, mem_orbitFinset.mp hp]
  · have hsum : (∑ q ∈ orbitFinset r, if q = p then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun q hq ↦ by simp [show q ≠ p from fun h ↦ hp (h ▸ hq)]
    simp [hsum, mt mem_orbitFinset.mpr hp]

theorem permPairBasis_repr_orbitElem_of_eq {n : ℕ} {r : PermutationTriple.IsoClass n}
    {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hp : PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r) :
    (permPairBasis n).repr (orbitElem n r) p = (orbitCard r : ℂ)⁻¹ := by
  classical
  rw [permPairBasis_repr_orbitElem]; simp [hp]

theorem permPairBasis_repr_orbitElem_of_ne {n : ℕ} {r : PermutationTriple.IsoClass n}
    {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    (hp : PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) ≠ r) :
    (permPairBasis n).repr (orbitElem n r) p = 0 := by
  classical
  rw [permPairBasis_repr_orbitElem]; simp [hp]

theorem orbitElem_ne_zero (n : ℕ) (r : PermutationTriple.IsoClass n) :
    orbitElem n r ≠ 0 := by
  obtain ⟨p, hp⟩ := orbitFinset_nonempty r
  rw [mem_orbitFinset] at hp
  intro hzero
  have hrepr := congrArg (fun x ↦ (permPairBasis n).repr x p) hzero
  rw [permPairBasis_repr_orbitElem_of_eq hp, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
  exact inv_ne_zero (orbitCard_ne_zero_complex r) hrepr

theorem orbitElem_injective (n : ℕ) : Function.Injective (orbitElem n) := by
  intro r s hrs
  obtain ⟨p, hp⟩ := orbitFinset_nonempty r
  rw [mem_orbitFinset] at hp
  have h1 := permPairBasis_repr_orbitElem_of_eq hp
  rw [hrs] at h1
  by_contra hne
  have hne' : PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) ≠ s := by
    rwa [hp]
  rw [permPairBasis_repr_orbitElem_of_ne hne'] at h1
  exact inv_ne_zero (orbitCard_ne_zero_complex r) h1.symm

theorem orbitElem_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (orbitElem n) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  obtain ⟨p, hp⟩ := orbitFinset_nonempty r
  rw [mem_orbitFinset] at hp
  have hcoeff := congrArg (fun x ↦ (permPairBasis n).repr x p) hc
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hcoeff
  have hsingle :
      ∑ s : PermutationTriple.IsoClass n,
        c s * (permPairBasis n).repr (orbitElem n s) p = c r * (orbitCard r : ℂ)⁻¹ := by
    rw [Finset.sum_eq_single r]
    · rw [permPairBasis_repr_orbitElem_of_eq hp]
    · intro s _ hsr
      rw [permPairBasis_repr_orbitElem_of_ne (hp.symm ▸ hsr.symm : _ ≠ s), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ r)).elim
  rw [hsingle, mul_eq_zero] at hcoeff
  exact hcoeff.resolve_right (inv_ne_zero (orbitCard_ne_zero_complex r))

/-! ### The permutation centralizer algebra $\mathcal{K}(n)$ and its orbit basis -/

/-- The bi-partite ribbon graph permutation centralizer algebra $\mathcal{K}(n)$
as the diagonal $S_n$-centralizer subalgebra of `PermTensorAlgebra n` (equation `graphbasis`). -/
def KAlgebra (n : ℕ) : Subalgebra ℂ (PermTensorAlgebra n) where
  carrier :=
    { x | ∀ μ : Equiv.Perm (Fin n),
        permPairBasis n (μ, μ) * x = x * permPairBasis n (μ, μ) }
  mul_mem' {x y} hx hy μ := by
    calc permPairBasis n (μ, μ) * (x * y)
        = (permPairBasis n (μ, μ) * x) * y := by rw [mul_assoc]
      _ = (x * permPairBasis n (μ, μ)) * y := by rw [hx μ]
      _ = x * (permPairBasis n (μ, μ) * y) := by rw [mul_assoc]
      _ = x * (y * permPairBasis n (μ, μ)) := by rw [hy μ]
      _ = (x * y) * permPairBasis n (μ, μ) := by rw [mul_assoc]
  one_mem' _ := by rw [mul_one, one_mul]
  add_mem' {x y} hx hy μ := by rw [mul_add, add_mul, hx μ, hy μ]
  zero_mem' _ := by rw [mul_zero, zero_mul]
  algebraMap_mem' c μ := by rw [Algebra.commutes]

theorem KAlgebra_def (n : ℕ) :
    (KAlgebra n : Set (PermTensorAlgebra n)) =
      { x | ∀ μ : Equiv.Perm (Fin n),
          permPairBasis n (μ, μ) * x = x * permPairBasis n (μ, μ) } := by rfl

@[simp]
theorem mem_KAlgebra_iff {n : ℕ} {x : PermTensorAlgebra n} :
    x ∈ KAlgebra n ↔
      ∀ μ : Equiv.Perm (Fin n), permPairBasis n (μ, μ) * x = x * permPairBasis n (μ, μ) :=
  Iff.rfl

theorem mem_KAlgebra_iff_repr_conj {n : ℕ} {x : PermTensorAlgebra n} :
    x ∈ KAlgebra n ↔
      ∀ (μ : Equiv.Perm (Fin n)) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
        (permPairBasis n).repr x (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹) =
          (permPairBasis n).repr x p := by
  rw [mem_KAlgebra_iff]
  constructor
  · intro hx μ p
    have hconj :
        permPairBasis n (μ⁻¹, μ⁻¹) * x * permPairBasis n ((μ⁻¹)⁻¹, (μ⁻¹)⁻¹) = x := by
      rw [inv_inv, hx μ⁻¹, mul_assoc, permPairBasis_mul, inv_mul_cancel, ← permPairBasis_one,
        mul_one]
    have hrepr := congrArg (fun y ↦ (permPairBasis n).repr y p) hconj
    rwa [permPairBasis_repr_conj_basis, inv_inv] at hrepr
  · intro h μ
    have hconj : permPairBasis n (μ, μ) * x * permPairBasis n (μ⁻¹, μ⁻¹) = x := by
      apply (permPairBasis n).repr.injective
      ext p; rw [permPairBasis_repr_conj_basis]; exact h μ⁻¹ p
    calc permPairBasis n (μ, μ) * x
        = (permPairBasis n (μ, μ) * x * permPairBasis n (μ⁻¹, μ⁻¹)) *
            permPairBasis n (μ, μ) := by
            rw [mul_assoc, mul_assoc, permPairBasis_mul, inv_mul_cancel, ← permPairBasis_one,
              mul_one]
      _ = x * permPairBasis n (μ, μ) := by rw [hconj]

theorem orbitElem_mem_KAlgebra {n : ℕ} (r : PermutationTriple.IsoClass n) :
    orbitElem n r ∈ KAlgebra n := by
  rw [mem_KAlgebra_iff_repr_conj]
  intro μ p
  classical
  rw [permPairBasis_repr_orbitElem, permPairBasis_repr_orbitElem]
  have heq :
      PermutationTriple.IsoClass.mk
          (PermutationTriple.ofTwo (μ * p.1 * μ⁻¹) (μ * p.2 * μ⁻¹)) =
        PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) := by
    rw [← PermutationTriple.smul_ofTwo, PermutationTriple.IsoClass.mk_eq_mk_iff]
    exact PermutationTriple.equivalent_smul μ (PermutationTriple.ofTwo p.1 p.2)
  rw [heq]

/-! ### Sesquilinear inner product $g$ on $\mathbb{C}(S_n) \otimes \mathbb{C}(S_n)$ -/

/-- The canonical sesquilinear inner product $g$ on `PermTensorAlgebra n`
for which the permutation-pair basis is orthonormal (equation `def:innerprod`). -/
def gInner {n : ℕ} (x y : PermTensorAlgebra n) : ℂ :=
  ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
    star ((permPairBasis n).repr x p) * (permPairBasis n).repr y p

theorem gInner_def {n : ℕ} (x y : PermTensorAlgebra n) :
    gInner x y =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        star ((permPairBasis n).repr x p) * (permPairBasis n).repr y p := by rfl

@[simp]
theorem gInner_zero_left {n : ℕ} (y : PermTensorAlgebra n) : gInner 0 y = 0 := by
  simp [gInner_def]

@[simp]
theorem gInner_zero_right {n : ℕ} (x : PermTensorAlgebra n) : gInner x 0 = 0 := by
  simp [gInner_def]

theorem gInner_add_left {n : ℕ} (x₁ x₂ y : PermTensorAlgebra n) :
    gInner (x₁ + x₂) y = gInner x₁ y + gInner x₂ y := by
  simp [gInner_def, add_mul, Finset.sum_add_distrib]

theorem gInner_add_right {n : ℕ} (x y₁ y₂ : PermTensorAlgebra n) :
    gInner x (y₁ + y₂) = gInner x y₁ + gInner x y₂ := by
  simp [gInner_def, mul_add, Finset.sum_add_distrib]

theorem gInner_smul_left {n : ℕ} (c : ℂ) (x y : PermTensorAlgebra n) :
    gInner (c • x) y = star c * gInner x y := by
  simp [gInner_def, Finset.mul_sum, mul_assoc]

theorem gInner_smul_right {n : ℕ} (c : ℂ) (x y : PermTensorAlgebra n) :
    gInner x (c • y) = c * gInner x y := by
  simp only [gInner_def, map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

theorem gInner_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → PermTensorAlgebra n) (y : PermTensorAlgebra n) :
    gInner (∑ i ∈ s, f i) y = ∑ i ∈ s, gInner (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, gInner_add_left, ih]

theorem gInner_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (x : PermTensorAlgebra n) (f : ι → PermTensorAlgebra n) :
    gInner x (∑ i ∈ s, f i) = ∑ i ∈ s, gInner x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, gInner_add_right, ih]

theorem star_gInner {n : ℕ} (x y : PermTensorAlgebra n) :
    star (gInner x y) = gInner y x := by
  simp only [gInner_def, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ _

theorem gInner_self_re_eq_sum_normSq {n : ℕ} (x : PermTensorAlgebra n) :
    (gInner x x).re =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        Complex.normSq ((permPairBasis n).repr x p) := by
  simp only [gInner_def, Complex.re_sum, Complex.star_def]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]

theorem gInner_self_im {n : ℕ} (x : PermTensorAlgebra n) :
    (gInner x x).im = 0 := by
  simp only [gInner_def, Complex.im_sum, Complex.star_def]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]

theorem gInner_self_re_nonneg {n : ℕ} (x : PermTensorAlgebra n) :
    0 ≤ (gInner x x).re := by
  rw [gInner_self_re_eq_sum_normSq]
  exact Finset.sum_nonneg fun p _ ↦ Complex.normSq_nonneg _

theorem gInner_self_eq_zero_iff {n : ℕ} (x : PermTensorAlgebra n) :
    gInner x x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hre : (gInner x x).re = 0 := by rw [h]; simp
    rw [gInner_self_re_eq_sum_normSq,
      Finset.sum_eq_zero_iff_of_nonneg (fun p _ ↦ Complex.normSq_nonneg _)] at hre
    apply (permPairBasis n).repr.injective; ext p
    exact Complex.normSq_eq_zero.mp (hre p (Finset.mem_univ p))
  · rintro rfl; exact gInner_zero_left 0

theorem gInner_permPairBasis {n : ℕ} (p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    gInner (permPairBasis n p) (permPairBasis n q) = if p = q then 1 else 0 := by
  classical
  simp only [gInner_def, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single p]
  · by_cases hpq : p = q <;> simp [hpq, eq_comm]
  · intro r _ hrp; simp [Ne.symm hrp]
  · intro hnot; exact (hnot (Finset.mem_univ p)).elim

theorem gInner_single_tmul_single {n : ℕ} (α₁ α₂ β₁ β₂ : Equiv.Perm (Fin n)) :
    gInner
        (MonoidAlgebra.single α₁ 1 ⊗ₜ[ℂ] MonoidAlgebra.single α₂ 1 : PermTensorAlgebra n)
        (MonoidAlgebra.single β₁ 1 ⊗ₜ[ℂ] MonoidAlgebra.single β₂ 1 : PermTensorAlgebra n) =
      if α₁⁻¹ * β₁ = 1 ∧ α₂⁻¹ * β₂ = 1 then 1 else 0 := by
  rw [← permPairBasis_apply n (α₁, α₂), ← permPairBasis_apply n (β₁, β₂), gInner_permPairBasis]
  simp only [Prod.ext_iff, inv_mul_eq_one]

theorem repr_eq_gInner_permPairBasis {n : ℕ} (x : PermTensorAlgebra n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr x p = gInner (permPairBasis n p) x := by
  classical
  simp only [gInner_def, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp; simp [Ne.symm hqp]
  · intro hnot; exact (hnot (Finset.mem_univ p)).elim

theorem gInner_orbitElem_self (n : ℕ) (r : PermutationTriple.IsoClass n) :
    gInner (orbitElem n r) (orbitElem n r) = (orbitCard r : ℂ)⁻¹ := by
  classical
  simp only [gInner_def]
  calc ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        star ((permPairBasis n).repr (orbitElem n r) p) *
          (permPairBasis n).repr (orbitElem n r) p
      = ∑ p ∈ orbitFinset r,
          star ((permPairBasis n).repr (orbitElem n r) p) *
            (permPairBasis n).repr (orbitElem n r) p := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
          rw [permPairBasis_repr_orbitElem_of_ne (mem_orbitFinset.not.mp hp), mul_zero]
    _ = ∑ _p ∈ orbitFinset r, star ((orbitCard r : ℂ)⁻¹) * (orbitCard r : ℂ)⁻¹ := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [permPairBasis_repr_orbitElem_of_eq (mem_orbitFinset.mp hp)]
    _ = (orbitCard r : ℂ) * ((orbitCard r : ℂ)⁻¹ * (orbitCard r : ℂ)⁻¹) := by
          have hstar : star ((orbitCard r : ℂ)⁻¹) = (orbitCard r : ℂ)⁻¹ := by simp
          rw [hstar, Finset.sum_const, nsmul_eq_mul, orbitCard_def]
    _ = (orbitCard r : ℂ)⁻¹ := by
          have hne := orbitCard_ne_zero_complex r; field_simp [hne]

theorem gInner_orbitElem_of_ne (n : ℕ) {r s : PermutationTriple.IsoClass n} (hrs : r ≠ s) :
    gInner (orbitElem n r) (orbitElem n s) = 0 := by
  simp only [gInner_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  by_cases hp : PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r
  · rw [permPairBasis_repr_orbitElem_of_ne (by rwa [hp] : _ ≠ s), mul_zero]
  · rw [permPairBasis_repr_orbitElem_of_ne hp, star_zero, zero_mul]

theorem gInner_orbitElem {n : ℕ}
    (r s : PermutationTriple.IsoClass n) :
    gInner (orbitElem n r) (orbitElem n s) =
      if r = s then (orbitCard r : ℂ)⁻¹ else 0 := by
  split_ifs with hrs
  · subst hrs; exact gInner_orbitElem_self n r
  · exact gInner_orbitElem_of_ne n hrs

theorem eq_sum_orbitElem_of_mem_KAlgebra {n : ℕ} {x : PermTensorAlgebra n}
    (hx : x ∈ KAlgebra n) :
    x = ∑ r : PermutationTriple.IsoClass n,
      ((orbitCard r : ℂ) * gInner (orbitElem n r) x) • orbitElem n r := by
  classical
  apply (permPairBasis n).repr.injective
  ext p
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  let r₀ := PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2)
  have hconst :
      ∀ q ∈ orbitFinset r₀, (permPairBasis n).repr x q = (permPairBasis n).repr x p := by
    intro q hq
    rw [mem_orbitFinset, PermutationTriple.IsoClass.mk_eq_mk_iff,
      PermutationTriple.equivalent_iff_exists_smul_eq] at hq
    obtain ⟨μ, hμ⟩ := hq
    have h0 : μ * q.1 * μ⁻¹ = p.1 := by
      have h := congrArg PermutationTriple.σ0 hμ
      simpa [PermutationTriple.smul_σ0] using h
    have h1 : μ * q.2 * μ⁻¹ = p.2 := by
      have h := congrArg PermutationTriple.σ1 hμ
      simpa [PermutationTriple.smul_σ1] using h
    rw [show p = (μ * q.1 * μ⁻¹, μ * q.2 * μ⁻¹) from Prod.ext h0.symm h1.symm]
    exact ((mem_KAlgebra_iff_repr_conj.mp hx) μ q).symm
  have hinner : gInner (orbitElem n r₀) x = (permPairBasis n).repr x p := by
    calc gInner (orbitElem n r₀) x
        = ∑ q ∈ orbitFinset r₀,
            star ((permPairBasis n).repr (orbitElem n r₀) q) * (permPairBasis n).repr x q := by
          rw [gInner_def]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun q _ hq ↦ ?_
          rw [permPairBasis_repr_orbitElem_of_ne (mem_orbitFinset.not.mp hq), star_zero, zero_mul]
      _ = ∑ _q ∈ orbitFinset r₀, (orbitCard r₀ : ℂ)⁻¹ * (permPairBasis n).repr x p := by
          refine Finset.sum_congr rfl fun q hq ↦ ?_
          rw [permPairBasis_repr_orbitElem_of_eq (mem_orbitFinset.mp hq), hconst q hq]
          simp
      _ = (orbitCard r₀ : ℂ) * ((orbitCard r₀ : ℂ)⁻¹ * (permPairBasis n).repr x p) := by
          rw [Finset.sum_const, nsmul_eq_mul, orbitCard_def]
      _ = (permPairBasis n).repr x p := by
          have hne := orbitCard_ne_zero_complex r₀; field_simp [hne]
  rw [Finset.sum_eq_single r₀]
  · rw [permPairBasis_repr_orbitElem_of_eq rfl, hinner]
    have hne := orbitCard_ne_zero_complex r₀
    dsimp only [r₀] at hne ⊢
    field_simp [hne]
  · intro r _ hr
    rw [permPairBasis_repr_orbitElem_of_ne hr.symm, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim

theorem mem_KAlgebra_iff_mem_span_orbitElem {n : ℕ} {x : PermTensorAlgebra n} :
    x ∈ KAlgebra n ↔ x ∈ Submodule.span ℂ (Set.range (orbitElem n)) := by
  constructor
  · intro hx
    rw [eq_sum_orbitElem_of_mem_KAlgebra hx]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro hx
    refine Submodule.span_induction ?_ (KAlgebra n).zero_mem
      (fun _ _ _ _ ha hb ↦ (KAlgebra n).add_mem ha hb)
      (fun c _ _ ha ↦ (KAlgebra n).smul_mem ha c) hx
    rintro y ⟨r, rfl⟩; exact orbitElem_mem_KAlgebra r

theorem KAlgebra_toSubmodule_eq_span_orbitElem (n : ℕ) :
    (KAlgebra n).toSubmodule = Submodule.span ℂ (Set.range (orbitElem n)) := by
  ext x; exact mem_KAlgebra_iff_mem_span_orbitElem

/-- The orbit-average basis $\{E_r\}$ of $\mathcal{K}(n)$ indexed by
`TauCeti.PermutationTriple.IsoClass n`. -/
def orbitBasis (n : ℕ) :
    Module.Basis (PermutationTriple.IsoClass n) ℂ (KAlgebra n) :=
  Module.Basis.mk
    (v := fun r ↦ ⟨orbitElem n r, orbitElem_mem_KAlgebra r⟩)
    ((orbitElem_linearIndependent n).of_comp (KAlgebra n).val.toLinearMap)
    (by
      intro x _
      have hx : (x : PermTensorAlgebra n) ∈ Submodule.span ℂ (Set.range (orbitElem n)) :=
        mem_KAlgebra_iff_mem_span_orbitElem.mp x.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx ⊢
      obtain ⟨c, hc⟩ := hx
      refine ⟨c, Subtype.ext ?_⟩
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hc ⊢
      rw [AddSubmonoidClass.coe_finsetSum]
      simpa only [SetLike.val_smul] using hc)

@[simp]
theorem orbitBasis_apply (n : ℕ) (r : PermutationTriple.IsoClass n) :
    ((orbitBasis n r : KAlgebra n) : PermTensorAlgebra n) = orbitElem n r := by
  simp [orbitBasis]

theorem finrank_KAlgebra (n : ℕ) :
    Module.finrank ℂ (KAlgebra n) = Nat.card (PermutationTriple.IsoClass n) := by
  rw [Module.finrank_eq_card_basis (orbitBasis n), Nat.card_eq_fintype_card]

theorem orbitBasis_repr_apply {n : ℕ} (x : KAlgebra n) (r : PermutationTriple.IsoClass n) :
    (orbitBasis n).repr x r =
      (orbitCard r : ℂ) * gInner (orbitElem n r) (x : PermTensorAlgebra n) := by
  classical
  have hx :
      (x : PermTensorAlgebra n) =
        ∑ s : PermutationTriple.IsoClass n, ((orbitBasis n).repr x s) • orbitElem n s := by
    have hval := congrArg (fun y : KAlgebra n ↦ (y : PermTensorAlgebra n))
      ((orbitBasis n).sum_repr x)
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    simp only [SetLike.val_smul, orbitBasis_apply] at hval
    exact hval.symm
  conv_rhs => rw [hx]
  rw [gInner_sum_right]
  simp only [gInner_smul_right]
  rw [Finset.sum_eq_single r]
  · rw [gInner_orbitElem_self]
    have hne := orbitCard_ne_zero_complex r; field_simp [hne]
  · intro s _ hsr; rw [gInner_orbitElem_of_ne n hsr.symm, mul_zero]
  · intro hnot; exact (hnot (Finset.mem_univ r)).elim

/-! ### Linear inversion involution $S$, conjugate orbits, and group-algebra $*$ -/

/-- The linear involution $S$ on `PermTensorAlgebra n` inverting each permutation factor:
$S(\sigma_1 \otimes \sigma_2) = \sigma_1^{-1} \otimes \sigma_2^{-1}$. -/
def SInv (n : ℕ) : PermTensorAlgebra n →ₗ[ℂ] PermTensorAlgebra n :=
  (permPairBasis n).constr ℂ fun p ↦ permPairBasis n (p.1⁻¹, p.2⁻¹)

theorem SInv_def (n : ℕ) :
    SInv n = (permPairBasis n).constr ℂ fun p ↦ permPairBasis n (p.1⁻¹, p.2⁻¹) := by rfl

theorem SInv_apply_basis (n : ℕ) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    SInv n (permPairBasis n p) = permPairBasis n (p.1⁻¹, p.2⁻¹) := by
  rw [SInv_def, Module.Basis.constr_basis]

@[simp]
theorem SInv_tmul (n : ℕ) (a b : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) :
    SInv n (a ⊗ₜ[ℂ] b) =
      MonoidAlgebra.mapDomain (·⁻¹) a ⊗ₜ[ℂ] MonoidAlgebra.mapDomain (·⁻¹) b := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a₁ a₂ ha₁ ha₂ =>
    simp [TensorProduct.add_tmul, map_add, MonoidAlgebra.mapDomain_add, ha₁, ha₂]
  | single α c =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b₁ b₂ hb₁ hb₂ =>
      simp [TensorProduct.tmul_add, map_add, MonoidAlgebra.mapDomain_add, hb₁, hb₂]
    | single β d =>
      have h1 :
          (MonoidAlgebra.single α c ⊗ₜ[ℂ] MonoidAlgebra.single β d : PermTensorAlgebra n) =
            (c * d) • permPairBasis n (α, β) := by
        have ha : MonoidAlgebra.single α c = c • MonoidAlgebra.single α (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have hb : MonoidAlgebra.single β d = d • MonoidAlgebra.single β (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [ha, hb, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
          permPairBasis_apply]
      have h2 :
          (MonoidAlgebra.single α⁻¹ c ⊗ₜ[ℂ] MonoidAlgebra.single β⁻¹ d : PermTensorAlgebra n) =
            (c * d) • permPairBasis n (α⁻¹, β⁻¹) := by
        have ha' : MonoidAlgebra.single α⁻¹ c = c • MonoidAlgebra.single α⁻¹ (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        have hb' : MonoidAlgebra.single β⁻¹ d = d • MonoidAlgebra.single β⁻¹ (1 : ℂ) := by
          rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
        rw [ha', hb', ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul,
          permPairBasis_apply]
      rw [h1, map_smul, SInv_apply_basis, MonoidAlgebra.mapDomain_single,
        MonoidAlgebra.mapDomain_single, h2]

@[simp]
theorem repr_SInv (n : ℕ) (x : PermTensorAlgebra n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (SInv n x) p = (permPairBasis n).repr x (p.1⁻¹, p.2⁻¹) := by
  classical
  conv_lhs => rw [← (permPairBasis n).sum_repr x]
  simp only [map_sum, map_smul, SInv_apply_basis, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self_apply]
  have huniq :
      ∀ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ((q.1⁻¹, q.2⁻¹) = p) ↔ q = (p.1⁻¹, p.2⁻¹) := by
    intro q; simp only [Prod.ext_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by rw [h1]; simp, by rw [h2]; simp⟩⟩
  simp only [huniq]
  rw [Finset.sum_eq_single (p.1⁻¹, p.2⁻¹)]
  · simp
  · intro q _ hq; simp [hq]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

@[simp]
theorem SInv_SInv (n : ℕ) (x : PermTensorAlgebra n) : SInv n (SInv n x) = x := by
  apply (permPairBasis n).repr.injective; ext p; simp

theorem SInv_involutive (n : ℕ) : Function.Involutive (SInv n) := SInv_SInv n

@[simp]
theorem SInv_one (n : ℕ) : SInv n 1 = 1 := by
  apply (permPairBasis n).repr.injective; ext p; simp [Prod.ext_iff]

theorem SInv_mul (n : ℕ) (x y : PermTensorAlgebra n) :
    SInv n (x * y) = SInv n y * SInv n x := by
  apply (permPairBasis n).repr.injective; ext p
  rw [repr_SInv, permPairBasis_repr_mul, permPairBasis_repr_mul]
  let e : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃
      (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    { toFun := fun r ↦ (p.1 * r.1, p.2 * r.2)
      invFun := fun q ↦ (p.1⁻¹ * q.1, p.2⁻¹ * q.2)
      left_inv := fun r ↦ by ext <;> simp
      right_inv := fun q ↦ by ext <;> simp }
  refine Fintype.sum_equiv e _ _ fun r ↦ ?_
  dsimp only [e]
  simp only [Equiv.coe_fn_mk, repr_SInv, mul_inv_rev, inv_inv, inv_mul_cancel_left]
  ring

theorem gInner_SInv (n : ℕ) (x y : PermTensorAlgebra n) :
    gInner (SInv n x) (SInv n y) = gInner x y := by
  simp only [gInner_def, repr_SInv]
  let e := Equiv.prodCongr (Equiv.inv (Equiv.Perm (Fin n))) (Equiv.inv (Equiv.Perm (Fin n)))
  exact Fintype.sum_equiv e _ _ fun p ↦ rfl

theorem gInner_SInv_left (n : ℕ) (x y : PermTensorAlgebra n) :
    gInner (SInv n x) y = gInner x (SInv n y) := by
  rw [← gInner_SInv n (SInv n x) y, SInv_SInv]

/-- The inversion involution on isomorphism classes of permutation triples sending
`[(σ₀, σ₁)]` to `[(σ₀⁻¹, σ₁⁻¹)]`. -/
def orbitConj {n : ℕ} (r : PermutationTriple.IsoClass n) : PermutationTriple.IsoClass n :=
  PermutationTriple.IsoClass.lift
    (fun t ↦ PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo t.σ0⁻¹ t.σ1⁻¹))
    (fun t t' htt' ↦ by
      obtain ⟨τ, hτ⟩ := PermutationTriple.equivalent_iff_exists_smul_eq.mp htt'
      have h0 : τ * t.σ0 * τ⁻¹ = t'.σ0 := by rw [← PermutationTriple.smul_σ0 τ t, hτ]
      have h1 : τ * t.σ1 * τ⁻¹ = t'.σ1 := by rw [← PermutationTriple.smul_σ1 τ t, hτ]
      rw [PermutationTriple.IsoClass.mk_eq_mk_iff,
        PermutationTriple.equivalent_iff_exists_smul_eq]
      refine ⟨τ, PermutationTriple.ext_of_two ?_ ?_⟩
      · rw [PermutationTriple.smul_σ0, PermutationTriple.ofTwo_σ0, PermutationTriple.ofTwo_σ0,
          ← h0]; group
      · rw [PermutationTriple.smul_σ1, PermutationTriple.ofTwo_σ1, PermutationTriple.ofTwo_σ1,
          ← h1]; group)
    r

theorem orbitConj_def {n : ℕ} (r : PermutationTriple.IsoClass n) :
    orbitConj r =
      PermutationTriple.IsoClass.lift
        (fun t ↦ PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo t.σ0⁻¹ t.σ1⁻¹))
        (fun t t' htt' ↦ by
          obtain ⟨τ, hτ⟩ := PermutationTriple.equivalent_iff_exists_smul_eq.mp htt'
          have h0 : τ * t.σ0 * τ⁻¹ = t'.σ0 := by rw [← PermutationTriple.smul_σ0 τ t, hτ]
          have h1 : τ * t.σ1 * τ⁻¹ = t'.σ1 := by rw [← PermutationTriple.smul_σ1 τ t, hτ]
          rw [PermutationTriple.IsoClass.mk_eq_mk_iff,
            PermutationTriple.equivalent_iff_exists_smul_eq]
          refine ⟨τ, PermutationTriple.ext_of_two ?_ ?_⟩
          · rw [PermutationTriple.smul_σ0, PermutationTriple.ofTwo_σ0,
              PermutationTriple.ofTwo_σ0, ← h0]; group
          · rw [PermutationTriple.smul_σ1, PermutationTriple.ofTwo_σ1,
              PermutationTriple.ofTwo_σ1, ← h1]; group)
        r := by rfl

@[simp]
theorem orbitConj_mk {n : ℕ} (t : PermutationTriple n) :
    orbitConj (PermutationTriple.IsoClass.mk t) =
      PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo t.σ0⁻¹ t.σ1⁻¹) := by
  rw [orbitConj_def, PermutationTriple.IsoClass.lift_mk]

@[simp]
theorem orbitConj_orbitConj {n : ℕ} (r : PermutationTriple.IsoClass n) :
    orbitConj (orbitConj r) = r := by
  obtain ⟨t, rfl⟩ := PermutationTriple.IsoClass.mk_surjective r
  rw [orbitConj_mk, orbitConj_mk]
  congr 1; exact PermutationTriple.ext_of_two (by simp) (by simp)

theorem orbitConj_involutive (n : ℕ) : Function.Involutive (@orbitConj n) :=
  orbitConj_orbitConj

theorem mem_orbitFinset_orbitConj {n : ℕ}
    {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)}
    {r : PermutationTriple.IsoClass n} :
    p ∈ orbitFinset (orbitConj r) ↔ (p.1⁻¹, p.2⁻¹) ∈ orbitFinset r := by
  obtain ⟨t, rfl⟩ := PermutationTriple.IsoClass.mk_surjective r
  simp only [mem_orbitFinset, orbitConj_mk, PermutationTriple.IsoClass.mk_eq_mk_iff,
    PermutationTriple.equivalent_iff_exists_smul_eq]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, PermutationTriple.ext_of_two ?_ ?_⟩
    · have h0 := congrArg (·⁻¹) (congrArg PermutationTriple.σ0 hτ)
      simpa [PermutationTriple.smul_σ0, mul_assoc] using h0
    · have h1 := congrArg (·⁻¹) (congrArg PermutationTriple.σ1 hτ)
      simpa [PermutationTriple.smul_σ1, mul_assoc] using h1
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, PermutationTriple.ext_of_two ?_ ?_⟩
    · have h0 := congrArg (·⁻¹) (congrArg PermutationTriple.σ0 hτ)
      simpa [PermutationTriple.smul_σ0, mul_assoc] using h0
    · have h1 := congrArg (·⁻¹) (congrArg PermutationTriple.σ1 hτ)
      simpa [PermutationTriple.smul_σ1, mul_assoc] using h1

@[simp]
theorem orbitCard_orbitConj {n : ℕ} (r : PermutationTriple.IsoClass n) :
    orbitCard (orbitConj r) = orbitCard r := by
  simp only [orbitCard_def]
  refine Finset.card_bij (fun p _ ↦ (p.1⁻¹, p.2⁻¹))
    (fun p hp ↦ mem_orbitFinset_orbitConj.mp hp)
    (fun p q _ _ hpq ↦ by ext <;> simp_all)
    (fun p hp ↦ ⟨(p.1⁻¹, p.2⁻¹), mem_orbitFinset_orbitConj.mpr (by simpa using hp),
      by ext <;> simp⟩)

@[simp]
theorem SInv_orbitElem (n : ℕ) (r : PermutationTriple.IsoClass n) :
    SInv n (orbitElem n r) = orbitElem n (orbitConj r) := by
  classical
  apply (permPairBasis n).repr.injective; ext p
  rw [repr_SInv, permPairBasis_repr_orbitElem, permPairBasis_repr_orbitElem, orbitCard_orbitConj]
  have heq :
      PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1⁻¹ p.2⁻¹) = r ↔
        PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = orbitConj r :=
    (mem_orbitFinset (p := (p.1⁻¹, p.2⁻¹))).symm.trans
      (mem_orbitFinset_orbitConj.symm.trans mem_orbitFinset)
  simp only [heq]

theorem SInv_mem_KAlgebra {n : ℕ} {x : PermTensorAlgebra n} (hx : x ∈ KAlgebra n) :
    SInv n x ∈ KAlgebra n := by
  rw [mem_KAlgebra_iff_repr_conj] at hx ⊢
  intro μ p
  rw [repr_SInv, repr_SInv]
  have h1 : (μ * p.1 * μ⁻¹)⁻¹ = μ * p.1⁻¹ * μ⁻¹ := by group
  have h2 : (μ * p.2 * μ⁻¹)⁻¹ = μ * p.2⁻¹ * μ⁻¹ := by group
  rw [h1, h2]; exact hx μ (p.1⁻¹, p.2⁻¹)

/-- Entrywise complex conjugation of coefficients in the product permutation basis on
`PermTensorAlgebra n`. -/
def entrywiseConj (n : ℕ) : PermTensorAlgebra n →+* PermTensorAlgebra n where
  toFun x :=
    ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      star ((permPairBasis n).repr x p) • permPairBasis n p
  map_one' := by
    classical
    simp only [permPairBasis_repr_one, apply_ite star, star_one, star_zero]
    rw [Finset.sum_eq_single (1, 1)]
    · simp [permPairBasis_one]
    · intro p _ hp; simp [hp]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  map_mul' x y := by
    classical
    apply (permPairBasis n).repr.injective; ext p
    rw [permPairBasis_repr_mul]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul, Module.Basis.repr_self_apply]
    have hlhs :
        (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          star ((permPairBasis n).repr (x * y) q) * (if q = p then 1 else 0)) =
          star ((permPairBasis n).repr (x * y) p) := by
      rw [Finset.sum_eq_single p] <;> simp_all
    rw [hlhs, permPairBasis_repr_mul, star_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [star_mul']
    have hq1 :
        (∑ a : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          star ((permPairBasis n).repr x a) * (if a = q then 1 else 0)) =
          star ((permPairBasis n).repr x q) := by
      rw [Finset.sum_eq_single q] <;> simp_all
    have hq2 :
        (∑ b : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          star ((permPairBasis n).repr y b) *
            (if b = (q.1⁻¹ * p.1, q.2⁻¹ * p.2) then 1 else 0)) =
          star ((permPairBasis n).repr y (q.1⁻¹ * p.1, q.2⁻¹ * p.2)) := by
      rw [Finset.sum_eq_single (q.1⁻¹ * p.1, q.2⁻¹ * p.2)] <;> simp_all
    rw [hq1, hq2]
  map_zero' := by simp
  map_add' x y := by simp [map_add, star_add, add_smul, Finset.sum_add_distrib]

theorem entrywiseConj_def (n : ℕ) (x : PermTensorAlgebra n) :
    entrywiseConj n x =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        star ((permPairBasis n).repr x p) • permPairBasis n p := by rfl

@[simp]
theorem repr_entrywiseConj (n : ℕ) (x : PermTensorAlgebra n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (entrywiseConj n x) p = star ((permPairBasis n).repr x p) := by
  classical
  rw [entrywiseConj_def]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single p] <;> simp_all

@[simp]
theorem entrywiseConj_smul (n : ℕ) (c : ℂ) (x : PermTensorAlgebra n) :
    entrywiseConj n (c • x) = star c • entrywiseConj n x := by
  apply (permPairBasis n).repr.injective; ext p; simp [star_mul']

@[simp]
theorem entrywiseConj_involutive (n : ℕ) (x : PermTensorAlgebra n) :
    entrywiseConj n (entrywiseConj n x) = x := by
  apply (permPairBasis n).repr.injective; ext p; simp

theorem entrywiseConj_mem_KAlgebra {n : ℕ} {x : PermTensorAlgebra n}
    (hx : x ∈ KAlgebra n) :
    entrywiseConj n x ∈ KAlgebra n := by
  rw [mem_KAlgebra_iff_repr_conj] at hx ⊢
  intro μ p; simp only [repr_entrywiseConj]; rw [hx μ p]

@[simp]
theorem entrywiseConj_SInv (n : ℕ) (x : PermTensorAlgebra n) :
    entrywiseConj n (SInv n x) = SInv n (entrywiseConj n x) := by
  apply (permPairBasis n).repr.injective; ext p; simp

/-- The group-algebra $*$-involution on `PermTensorAlgebra n` combining `SInv` and
entrywise conjugation:
$(c\, \alpha \otimes \beta)^* = \bar{c}\, \alpha^{-1} \otimes \beta^{-1}$. -/
def tensorStar (n : ℕ) (x : PermTensorAlgebra n) : PermTensorAlgebra n :=
  SInv n (entrywiseConj n x)

theorem tensorStar_def (n : ℕ) (x : PermTensorAlgebra n) :
    tensorStar n x = SInv n (entrywiseConj n x) := by rfl

@[simp]
theorem repr_tensorStar (n : ℕ) (x : PermTensorAlgebra n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (tensorStar n x) p =
      star ((permPairBasis n).repr x (p.1⁻¹, p.2⁻¹)) := by
  rw [tensorStar_def, repr_SInv, repr_entrywiseConj]

@[simp]
theorem tensorStar_tensorStar (n : ℕ) (x : PermTensorAlgebra n) :
    tensorStar n (tensorStar n x) = x := by
  apply (permPairBasis n).repr.injective; ext p; simp

theorem tensorStar_mul (n : ℕ) (x y : PermTensorAlgebra n) :
    tensorStar n (x * y) = tensorStar n y * tensorStar n x := by
  rw [tensorStar_def, map_mul, SInv_mul, tensorStar_def, tensorStar_def]

theorem tensorStar_add (n : ℕ) (x y : PermTensorAlgebra n) :
    tensorStar n (x + y) = tensorStar n x + tensorStar n y := by
  simp [tensorStar_def, map_add]

theorem tensorStar_smul (n : ℕ) (c : ℂ) (x : PermTensorAlgebra n) :
    tensorStar n (c • x) = star c • tensorStar n x := by
  simp [tensorStar_def, entrywiseConj_smul, map_smul]

@[simp]
theorem tensorStar_one (n : ℕ) : tensorStar n 1 = 1 := by
  simp [tensorStar_def]

theorem tensorStar_mem_KAlgebra {n : ℕ} {x : PermTensorAlgebra n} (hx : x ∈ KAlgebra n) :
    tensorStar n x ∈ KAlgebra n :=
  SInv_mem_KAlgebra (entrywiseConj_mem_KAlgebra hx)

theorem gInner_mul_left {n : ℕ} (a x y : PermTensorAlgebra n) :
    gInner (a * x) y = gInner x (tensorStar n a * y) := by
  simp only [gInner_def, permPairBasis_repr_mul, repr_tensorStar, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  calc ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ∑ r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          star ((permPairBasis n).repr a r) *
            star ((permPairBasis n).repr x (r.1⁻¹ * p.1, r.2⁻¹ * p.2)) *
            (permPairBasis n).repr y p
      = ∑ r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            star ((permPairBasis n).repr a r) *
              star ((permPairBasis n).repr x (r.1⁻¹ * p.1, r.2⁻¹ * p.2)) *
              (permPairBasis n).repr y p := Finset.sum_comm
    _ = ∑ r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            star ((permPairBasis n).repr a r) * star ((permPairBasis n).repr x q) *
              (permPairBasis n).repr y (r.1 * q.1, r.2 * q.2) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          let e₁ : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃
              (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
            { toFun := fun q ↦ (r.1 * q.1, r.2 * q.2)
              invFun := fun p ↦ (r.1⁻¹ * p.1, r.2⁻¹ * p.2)
              left_inv := fun q ↦ by ext <;> simp
              right_inv := fun p ↦ by ext <;> simp }
          exact (Fintype.sum_equiv e₁ _ _ fun q ↦ by simp [e₁]).symm
    _ = ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ r : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            star ((permPairBasis n).repr x q) *
              (star ((permPairBasis n).repr a r) *
                (permPairBasis n).repr y (r.1 * q.1, r.2 * q.2)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    _ = ∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            star ((permPairBasis n).repr x q) *
              (star ((permPairBasis n).repr a (u.1⁻¹, u.2⁻¹)) *
                (permPairBasis n).repr y (u.1⁻¹ * q.1, u.2⁻¹ * q.2)) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          let e₂ := Equiv.prodCongr
            (Equiv.inv (Equiv.Perm (Fin n))) (Equiv.inv (Equiv.Perm (Fin n)))
          exact Fintype.sum_equiv e₂ _ _ fun r ↦ by simp [e₂]

theorem gInner_mul_right {n : ℕ} (a x y : PermTensorAlgebra n) :
    gInner (x * a) y = gInner x (y * tensorStar n a) := by
  have h4 : SInv n (tensorStar n a) = entrywiseConj n a := by rw [tensorStar_def, SInv_SInv]
  have h5 : tensorStar n (SInv n a) = entrywiseConj n a := by
    rw [tensorStar_def, ← entrywiseConj_SInv, SInv_SInv]
  calc gInner (x * a) y
      = gInner (SInv n (x * a)) (SInv n y) := (gInner_SInv n (x * a) y).symm
    _ = gInner (SInv n a * SInv n x) (SInv n y) := by rw [SInv_mul]
    _ = gInner (SInv n x) (tensorStar n (SInv n a) * SInv n y) := gInner_mul_left _ _ _
    _ = gInner (SInv n x) (SInv n (y * tensorStar n a)) := by rw [SInv_mul, h4, h5]
    _ = gInner x (y * tensorStar n a) := gInner_SInv n _ _

/-! ### Non-degenerate symmetric bilinear pairing $\boldsymbol{\delta}_2$ and semisimplicity -/

/-- The invariant symmetric bilinear pairing $\boldsymbol{\delta}_2$ on
`PermTensorAlgebra n` defined on permutation pairs by
$\boldsymbol{\delta}_2(\sigma_1 \otimes \sigma_2, \sigma'_1 \otimes \sigma'_2) =
\delta(\sigma_1 \sigma'_1) \delta(\sigma_2 \sigma'_2)$ (equation `Wpairing`). -/
def bdel2 (n : ℕ) : LinearMap.BilinForm ℂ (PermTensorAlgebra n) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (permPairBasis n).repr x p * (permPairBasis n).repr y (p.1⁻¹, p.2⁻¹))
    (fun x₁ x₂ y ↦ by simp [map_add, add_mul, Finset.sum_add_distrib])
    (fun c x y ↦ by simp [Finset.mul_sum, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib])
    (fun c x y ↦ by
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring)

theorem bdel2_def (n : ℕ) :
    bdel2 n =
      LinearMap.mk₂ ℂ
        (fun x y ↦ ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (permPairBasis n).repr x p * (permPairBasis n).repr y (p.1⁻¹, p.2⁻¹))
        (fun x₁ x₂ y ↦ by simp [map_add, add_mul, Finset.sum_add_distrib])
        (fun c x y ↦ by simp [Finset.mul_sum, mul_assoc])
        (fun x y₁ y₂ ↦ by simp [map_add, mul_add, Finset.sum_add_distrib])
        (fun c x y ↦ by
          simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ ↦ by ring) := by rfl

@[simp]
theorem bdel2_apply (n : ℕ) (x y : PermTensorAlgebra n) :
    bdel2 n x y =
      ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (permPairBasis n).repr x p * (permPairBasis n).repr y (p.1⁻¹, p.2⁻¹) := by rfl

theorem bdel2_apply_basis (n : ℕ) (p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    bdel2 n (permPairBasis n p) (permPairBasis n q) =
      if p.1 * q.1 = 1 ∧ p.2 * q.2 = 1 then 1 else 0 := by
  classical
  simp only [bdel2_apply, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single p]
  · simp [Prod.ext_iff, mul_eq_one_iff_eq_inv']
  · intro r _ hrp; simp [Ne.symm hrp]
  · intro hnot; exact (hnot (Finset.mem_univ p)).elim

theorem bdel2_eq_repr_mul_one (n : ℕ) (x y : PermTensorAlgebra n) :
    bdel2 n x y = (permPairBasis n).repr (x * y) (1, 1) := by
  rw [bdel2_apply, permPairBasis_repr_mul]; simp

theorem bdel2_symm (n : ℕ) : (bdel2 n).IsSymm := by
  rw [LinearMap.BilinForm.isSymm_def]
  intro x y
  simp only [bdel2_apply]
  let e := Equiv.prodCongr (Equiv.inv (Equiv.Perm (Fin n))) (Equiv.inv (Equiv.Perm (Fin n)))
  exact Fintype.sum_equiv e _ _ fun p ↦ by simp [e, Prod.map, mul_comm]

theorem bdel2_mul_left (n : ℕ) (x y z : PermTensorAlgebra n) :
    bdel2 n (x * y) z = bdel2 n x (y * z) := by
  rw [bdel2_eq_repr_mul_one, bdel2_eq_repr_mul_one, mul_assoc]

theorem bdel2_SInv (n : ℕ) (x y : PermTensorAlgebra n) :
    bdel2 n (SInv n x) (SInv n y) = bdel2 n x y := by
  simp only [bdel2_apply, repr_SInv, inv_inv]
  let e := Equiv.prodCongr (Equiv.inv (Equiv.Perm (Fin n))) (Equiv.inv (Equiv.Perm (Fin n)))
  exact Fintype.sum_equiv e _ _ fun p ↦ by simp [e, Prod.map]

theorem bdel2_tensorStar_self (n : ℕ) (x : PermTensorAlgebra n) :
    bdel2 n (tensorStar n x) x = gInner x x := by
  simp only [bdel2_apply, repr_tensorStar, gInner_def]
  let e := Equiv.prodCongr (Equiv.inv (Equiv.Perm (Fin n))) (Equiv.inv (Equiv.Perm (Fin n)))
  exact Fintype.sum_equiv e _ _ fun p ↦ by simp [e, Prod.map]

theorem bdel2_nondegenerate (n : ℕ) : (bdel2 n).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · have hxx : gInner x x = 0 := by
      rw [← bdel2_tensorStar_self, LinearMap.BilinForm.isSymm_def.mp (bdel2_symm n)]
      exact hx (tensorStar n x)
    exact (gInner_self_eq_zero_iff x).mp hxx
  · have hyy : gInner y y = 0 := by
      rw [← bdel2_tensorStar_self]; exact hy (tensorStar n y)
    exact (gInner_self_eq_zero_iff y).mp hyy

theorem eq_zero_of_forall_mem_KAlgebra_bdel2_eq_zero (n : ℕ) {x : PermTensorAlgebra n}
    (hx : x ∈ KAlgebra n) (h : ∀ y ∈ KAlgebra n, bdel2 n x y = 0) : x = 0 := by
  have hstar : tensorStar n x ∈ KAlgebra n := tensorStar_mem_KAlgebra hx
  have hxx : gInner x x = 0 := by
    rw [← bdel2_tensorStar_self, LinearMap.BilinForm.isSymm_def.mp (bdel2_symm n)]
    exact h (tensorStar n x) hstar
  exact (gInner_self_eq_zero_iff x).mp hxx

theorem bdel2_nondegenerate_KAlgebra (n : ℕ) :
    ((bdel2 n).restrict (KAlgebra n).toSubmodule).Nondegenerate := by
  refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · ext1; exact eq_zero_of_forall_mem_KAlgebra_bdel2_eq_zero n x.2 fun z hz ↦ hx ⟨z, hz⟩
  · ext1
    exact eq_zero_of_forall_mem_KAlgebra_bdel2_eq_zero n y.2 fun z hz ↦ by
      rw [LinearMap.BilinForm.isSymm_def.mp (bdel2_symm n)]; exact hy ⟨z, hz⟩

theorem bdel2_orbitElem {n : ℕ}
    (r s : PermutationTriple.IsoClass n) :
    bdel2 n (orbitElem n r) (orbitElem n s) =
      if s = orbitConj r then (orbitCard r : ℂ)⁻¹ else 0 := by
  rw [bdel2_apply]
  split_ifs with hrs
  · subst hrs
    calc ∑ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (permPairBasis n).repr (orbitElem n r) p *
            (permPairBasis n).repr (orbitElem n (orbitConj r)) (p.1⁻¹, p.2⁻¹)
        = ∑ p ∈ orbitFinset r,
            (permPairBasis n).repr (orbitElem n r) p *
              (permPairBasis n).repr (orbitElem n (orbitConj r)) (p.1⁻¹, p.2⁻¹) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_
            rw [permPairBasis_repr_orbitElem_of_ne (mem_orbitFinset.not.mp hp), zero_mul]
      _ = ∑ _p ∈ orbitFinset r, (orbitCard r : ℂ)⁻¹ * (orbitCard r : ℂ)⁻¹ := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hconj : (p.1⁻¹, p.2⁻¹) ∈ orbitFinset (orbitConj r) := by
              rw [mem_orbitFinset_orbitConj, inv_inv, inv_inv]; exact hp
            rw [permPairBasis_repr_orbitElem_of_eq (mem_orbitFinset.mp hp),
              permPairBasis_repr_orbitElem_of_eq (mem_orbitFinset.mp hconj), orbitCard_orbitConj]
      _ = (orbitCard r : ℂ) * ((orbitCard r : ℂ)⁻¹ * (orbitCard r : ℂ)⁻¹) := by
            rw [Finset.sum_const, nsmul_eq_mul, orbitCard_def]
      _ = (orbitCard r : ℂ)⁻¹ := by
            have hne := orbitCard_ne_zero_complex r; field_simp [hne]
  · refine Finset.sum_eq_zero fun p _ ↦ ?_
    by_cases hpr : PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1 p.2) = r
    · have hnot :
          PermutationTriple.IsoClass.mk (PermutationTriple.ofTwo p.1⁻¹ p.2⁻¹) ≠ s := by
        intro heq; apply hrs
        have hmem_conj : (p.1⁻¹, p.2⁻¹) ∈ orbitFinset (orbitConj r) := by
          rw [mem_orbitFinset_orbitConj, inv_inv, inv_inv]; exact mem_orbitFinset.mpr hpr
        exact heq.symm.trans (by simpa using mem_orbitFinset.mp hmem_conj)
      rw [permPairBasis_repr_orbitElem_of_ne (r := s) hnot, mul_zero]
    · rw [permPairBasis_repr_orbitElem_of_ne (r := r) hpr, zero_mul]

theorem star_mul_self_eq_zero_iff (n : ℕ) (x : PermTensorAlgebra n) :
    tensorStar n x * x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hcoeff := congrArg (fun z ↦ (permPairBasis n).repr z (1, 1)) h
    rw [← bdel2_eq_repr_mul_one, bdel2_tensorStar_self, map_zero, Finsupp.coe_zero,
      Pi.zero_apply] at hcoeff
    exact (gInner_self_eq_zero_iff x).mp hcoeff
  · rintro rfl; simp [tensorStar_def]

/-- The bi-partite ribbon graph algebra $\mathcal{K}(n)$ is a semisimple ring. -/
theorem isSemisimpleRing_KAlgebra (n : ℕ) : IsSemisimpleRing (KAlgebra n) := by
  let _instStar : Star (KAlgebra n) :=
    ⟨fun x ↦ ⟨tensorStar n x.1, tensorStar_mem_KAlgebra x.2⟩⟩
  let _instStarRing : StarRing (KAlgebra n) :=
    { star := star
      star_involutive := fun x ↦ Subtype.ext (tensorStar_tensorStar n x.1)
      star_mul := fun x y ↦ Subtype.ext (tensorStar_mul n x.1 y.1)
      star_add := fun x y ↦ Subtype.ext (tensorStar_add n x.1 y.1) }
  have _instProper : IsProperStar (KAlgebra n) :=
    ⟨fun {x} hx ↦ Subtype.ext
      ((star_mul_self_eq_zero_iff n x.1).mp (congrArg Subtype.val hx))⟩
  have _instFinite : Module.Finite ℂ (KAlgebra n) := Module.Finite.of_basis (orbitBasis n)
  have _instArtinian : IsArtinianRing (KAlgebra n) := IsArtinianRing.of_finite ℂ (KAlgebra n)
  exact TauCeti.isSemisimpleRing_of_isProperStar (KAlgebra n)

end

end Papers.arxiv_2211_02544
