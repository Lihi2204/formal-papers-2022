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

public import Papers.arxiv_2211_02544.SpectralProjection
public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Erratum Counterexample and Non-Vacuity Witnesses

This module constructs an explicit counterexample to the additive projected dimension formula
`dim+sing` of `arXiv:2211.02544v2` (Section 4) and establishes non-vacuity witnesses for the
main theorems on the bi-partite ribbon graph algebra $\mathcal{K}(n)$, under standard Lean axioms.

At $n = 5$ and for the trivial partition triple $R = ((5), (5), (5))$, the Kronecker coefficient
equals $1$, the central block idempotent $P^R$ averages uniformly over $S_5 \times S_5$, and
every orbit basis element $E_r$ projects to $P^R \neq 0$. Exhibiting both an explicit singlet
and an explicit non-singlet in $S_5$ shows that both $P^R(V^{\mathrm{Rib}(5)}_{\mathrm{pairs}^+})$
and $P^R(V^{\mathrm{Rib}(5)}_{\mathrm{singlets}})$ equal the full $1$-dimensional subspace
$V^{\mathrm{Rib}(5) : R}_{S = +1}$, so their intersection has dimension $1$ rather than $0$.

## Main declarations

* `Papers.arxiv_2211_02544.trivTriple`, `spechtKroneckerCoeff_trivTriple`,
  `coe_centralBlockIdem_trivTriple`, `blockProj_trivTriple_orbitBasis`:
  explicit formula for the trivial-triple central block idempotent and its action on orbit basis
  elements for all $n$.
* `Papers.arxiv_2211_02544.trivIsoClass`, `counterexampleSigma1`, `counterexampleSigma2`,
  `nonSingletIsoClass5`, `orbitConj_nonSingletIsoClass5_ne`:
  explicit singlet and non-singlet bi-partite ribbon graphs in $S_5$.
* `Papers.arxiv_2211_02544.erratum_dimPlusSing_counterexample`:
  concrete disproof showing
  $\dim V^{\mathrm{Rib}(5) : R}_{S = +1} = 1 \neq 1 + 1 =
   \dim P^R(V^{\mathrm{Rib}(5)}_{\mathrm{pairs}^+}) +
   \dim P^R(V^{\mathrm{Rib}(5)}_{\mathrm{singlets}})$.
* `Papers.arxiv_2211_02544.witness_trivTriple_five`, `witness_nonSinglet_five`:
  concrete non-vacuity witnesses on $S_5$.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped RibbonAlgebra TensorProduct
open TauCeti

noncomputable section

/-! ### 1. Trivial partition triple and its central block idempotent -/

/-- The trivial partition triple $((n), (n), (n))$ for $S_n$. -/
def trivTriple (n : ℕ) : Fin 3 → n.Partition :=
  fun _ ↦ Nat.Partition.indiscrete n

theorem trivTriple_def (n : ℕ) :
    trivTriple n = fun _ ↦ Nat.Partition.indiscrete n := by
  rfl

@[simp]
theorem trivTriple_apply (n : ℕ) (i : Fin 3) :
    trivTriple n i = Nat.Partition.indiscrete n := by
  rfl

theorem spechtDim_indiscrete (n : ℕ) :
    spechtDim (Nat.Partition.indiscrete n) = 1 :=
  TauCeti.finrank_spechtModule_indiscrete n

theorem spechtKroneckerCoeff_trivTriple (n : ℕ) :
    TauCeti.spechtKroneckerCoeff (trivTriple n 0) (trivTriple n 1) (trivTriple n 2) = 1 := by
  simp [TauCeti.spechtKroneckerCoeff_indiscrete_left]

private lemma fin_indiscrete_eq {n : ℕ}
    (i j : Fin (spechtDim (Nat.Partition.indiscrete n))) : i = j := by
  have hdim := spechtDim_indiscrete n
  have hi : i.1 < 1 := hdim ▸ i.isLt
  have hj : j.1 < 1 := hdim ▸ j.isLt
  exact Fin.ext (by omega)

private lemma spechtMat_indiscrete (n : ℕ) (σ : Equiv.Perm (Fin n))
    (i j : Fin (spechtDim (Nat.Partition.indiscrete n))) :
    spechtMat (Nat.Partition.indiscrete n) σ i j = 1 := by
  have hij : i = j := fin_indiscrete_eq i j
  subst hij
  have htr := trace_spechtMat (Nat.Partition.indiscrete n) σ
  rw [TauCeti.spechtChar_indiscrete, Int.cast_one] at htr
  rw [Finset.sum_eq_single i] at htr
  · exact htr
  · intro k _ hki
    exact (hki (fin_indiscrete_eq k i)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ i)).elim

private lemma cgCoeff_indiscrete_mul_self (n : ℕ)
    (τ : Fin (TauCeti.spechtKroneckerCoeff (Nat.Partition.indiscrete n)
      (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n)))
    (i₁ i₂ i₃ : Fin (spechtDim (Nat.Partition.indiscrete n))) :
    cgCoeff (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n)
        (Nat.Partition.indiscrete n) τ i₁ i₂ i₃ *
      cgCoeff (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n)
        (Nat.Partition.indiscrete n) τ i₁ i₂ i₃ = 1 := by
  have horth := cgCoeff_orthog (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n)
    (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n) τ τ i₃ i₃
  simp only [↓reduceDIte, and_self, ↓reduceIte] at horth
  rw [Finset.sum_eq_single i₁] at horth
  · rw [Finset.sum_eq_single i₂] at horth
    · exact horth
    · intro k _ hk
      exact (hk (fin_indiscrete_eq k i₂)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ i₂)).elim
  · intro k _ hk
    exact (hk (fin_indiscrete_eq k i₁)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ i₁)).elim

private lemma fourierCoeff_trivTriple (n : ℕ)
    (τ : Fin (TauCeti.spechtKroneckerCoeff (Nat.Partition.indiscrete n)
      (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n)))
    (σ₁ σ₂ : Equiv.Perm (Fin n)) :
    fourierCoeff (Nat.Partition.indiscrete n) (Nat.Partition.indiscrete n)
        (Nat.Partition.indiscrete n) τ τ σ₁ σ₂ =
      ((n.factorial : ℝ) ^ 2)⁻¹ := by
  let i₀ : Fin (spechtDim (Nat.Partition.indiscrete n)) :=
    ⟨0, spechtDim_pos (Nat.Partition.indiscrete n)⟩
  have hsum_collapse :
      ∀ (f : Fin (spechtDim (Nat.Partition.indiscrete n)) → ℝ),
        (∑ i : Fin (spechtDim (Nat.Partition.indiscrete n)), f i) = f i₀ := by
    intro f
    rw [Finset.sum_eq_single i₀]
    · intro k _ hk
      exact (hk (fin_indiscrete_eq k i₀)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ i₀)).elim
  rw [fourierCoeff_def, hsum_collapse, hsum_collapse, hsum_collapse, hsum_collapse, hsum_collapse,
    spechtDim_indiscrete n, spechtMat_indiscrete n σ₁ i₀ i₀,
    spechtMat_indiscrete n σ₂ i₀ i₀, cgCoeff_indiscrete_mul_self n τ i₀ i₀ i₀]
  ring

theorem permPairBasis_repr_centralBlockIdem_trivTriple (n : ℕ)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (permPairBasis n).repr (centralBlockIdem (trivTriple n) : PermTensorAlgebra n) p =
      ((n.factorial : ℂ) ^ 2)⁻¹ := by
  have hk : TauCeti.spechtKroneckerCoeff (trivTriple n 0) (trivTriple n 1) (trivTriple n 2) = 1 :=
    spechtKroneckerCoeff_trivTriple n
  let τ₀ : Fin (TauCeti.spechtKroneckerCoeff (trivTriple n 0) (trivTriple n 1)
      (trivTriple n 2)) := ⟨0, hk ▸ Nat.zero_lt_one⟩
  have hτ_eq : ∀ τ : Fin (TauCeti.spechtKroneckerCoeff (trivTriple n 0) (trivTriple n 1)
      (trivTriple n 2)), τ = τ₀ := fun τ ↦ by
    have hlt : τ.1 < 1 := hk ▸ τ.isLt
    exact Fin.ext (by omega)
  rw [centralBlockIdem_def, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single τ₀]
  · rw [coe_fourierElemK, permPairBasis_repr_fourierElem]
    have hcoeff : fourierCoeff (trivTriple n 0) (trivTriple n 1) (trivTriple n 2)
        τ₀ τ₀ p.1 p.2 = ((n.factorial : ℝ) ^ 2)⁻¹ :=
      fourierCoeff_trivTriple n τ₀ p.1 p.2
    rw [hcoeff]
    push_cast
    rfl
  · intro τ _ hτ
    exact (hτ (hτ_eq τ)).elim
  · intro hnot
    exact (hnot (Finset.mem_univ τ₀)).elim

/-- Explicit uniform average formula for the trivial-triple central block idempotent. -/
theorem coe_centralBlockIdem_trivTriple (n : ℕ) :
    (centralBlockIdem (trivTriple n) : PermTensorAlgebra n) =
      ((n.factorial : ℂ) ^ 2)⁻¹ •
        ∑ σ₁ : Equiv.Perm (Fin n), ∑ σ₂ : Equiv.Perm (Fin n),
          permPairBasis n (σ₁, σ₂) := by
  classical
  apply (permPairBasis n).repr.injective
  ext ⟨α₁, α₂⟩
  rw [permPairBasis_repr_centralBlockIdem_trivTriple, map_smul, map_sum]
  simp only [map_sum, Finsupp.smul_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
    smul_eq_mul, Module.Basis.repr_self_apply]
  rw [Finset.sum_eq_single α₁]
  · rw [Finset.sum_eq_single α₂]
    · simp
    · intro σ₂ _ hσ₂
      simp [Prod.ext_iff, hσ₂]
    · intro hnot
      exact (hnot (Finset.mem_univ α₂)).elim
  · intro σ₁ _ hσ₁
    refine Finset.sum_eq_zero fun σ₂ _ ↦ ?_
    simp [Prod.ext_iff, hσ₁]
  · intro hnot
    exact (hnot (Finset.mem_univ α₁)).elim

theorem centralBlockIdem_trivTriple_ne_zero (n : ℕ) :
    centralBlockIdem (trivTriple n) ≠ 0 := by
  intro h0
  have hrepr := congrArg (fun x : KAlgebra n ↦
    (permPairBasis n).repr (x : PermTensorAlgebra n) (1, 1)) h0
  rw [permPairBasis_repr_centralBlockIdem_trivTriple, Subalgebra.coe_zero, map_zero,
    Finsupp.coe_zero, Pi.zero_apply] at hrepr
  have hne : ((n.factorial : ℂ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  exact inv_ne_zero hne hrepr

theorem blockProj_trivTriple_ne_zero (n : ℕ) :
    blockProj n (trivTriple n) ≠ 0 := by
  intro h0
  have h1 := LinearMap.congr_fun h0 1
  rw [blockProj_apply, mul_one, LinearMap.zero_apply] at h1
  exact centralBlockIdem_trivTriple_ne_zero n h1

/-- Every orbit basis element $E_r$ projects to the trivial-triple central block idempotent under
$P^{((n), (n), (n))}$. -/
theorem blockProj_trivTriple_orbitBasis (n : ℕ) (r : TauCeti.PermutationTriple.IsoClass n) :
    blockProj n (trivTriple n) (orbitBasis n r) = centralBlockIdem (trivTriple n) := by
  classical
  ext1
  apply (permPairBasis n).repr.injective
  ext p
  rw [blockProj_apply, Subalgebra.coe_mul, orbitBasis_apply, permPairBasis_repr_mul,
    permPairBasis_repr_centralBlockIdem_trivTriple]
  simp_rw [permPairBasis_repr_centralBlockIdem_trivTriple]
  rw [← Finset.mul_sum]
  let e : (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) ≃
      (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
    { toFun := fun q ↦ (q.1⁻¹ * p.1, q.2⁻¹ * p.2)
      invFun := fun u ↦ (p.1 * u.1⁻¹, p.2 * u.2⁻¹)
      left_inv := fun q ↦ by ext <;> simp
      right_inv := fun u ↦ by ext <;> simp }
  have hreindex :
      (∑ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (permPairBasis n).repr (orbitElem n r) (q.1⁻¹ * p.1, q.2⁻¹ * p.2)) =
      ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (permPairBasis n).repr (orbitElem n r) u :=
    Fintype.sum_equiv e _ _ fun _ ↦ rfl
  have hsum_one :
      (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (permPairBasis n).repr (orbitElem n r) u) = 1 := by
    calc (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (permPairBasis n).repr (orbitElem n r) u)
        = ∑ u ∈ orbitFinset r, (permPairBasis n).repr (orbitElem n r) u := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
            exact permPairBasis_repr_orbitElem_of_ne (mem_orbitFinset.not.mp hu)
      _ = ∑ _u ∈ orbitFinset r, (orbitCard r : ℂ)⁻¹ := by
            refine Finset.sum_congr rfl fun u hu ↦ ?_
            exact permPairBasis_repr_orbitElem_of_eq (mem_orbitFinset.mp hu)
      _ = (orbitCard r : ℂ) * (orbitCard r : ℂ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul, orbitCard_def]
      _ = 1 := mul_inv_cancel₀ (orbitCard_ne_zero_complex r)
  rw [hreindex, hsum_one, mul_one]

/-! ### 2. Explicit singlet and non-singlet ribbon graphs in $S_5$ -/

/-- The identity bi-partite ribbon graph isomorphism class `[(1, 1)]` in $S_n$. -/
def trivIsoClass (n : ℕ) : TauCeti.PermutationTriple.IsoClass n :=
  TauCeti.PermutationTriple.IsoClass.mk (TauCeti.PermutationTriple.ofTwo 1 1)

theorem trivIsoClass_def (n : ℕ) :
    trivIsoClass n =
      TauCeti.PermutationTriple.IsoClass.mk (TauCeti.PermutationTriple.ofTwo 1 1) := by
  rfl

@[simp]
theorem orbitConj_trivIsoClass (n : ℕ) :
    orbitConj (trivIsoClass n) = trivIsoClass n := by
  rw [trivIsoClass_def, orbitConj_mk]
  simp

theorem orbitBasis_trivIsoClass_mem_singletsSubspace (n : ℕ) :
    orbitBasis n (trivIsoClass n) ∈ singletsSubspace n := by
  rw [singletsSubspace_def]
  exact Submodule.subset_span ⟨trivIsoClass n, orbitConj_trivIsoClass n, rfl⟩

/-- The involution $(1\,2)(3\,4) \in S_5$ fixing $0$. -/
def counterexampleSigma1 : Equiv.Perm (Fin 5) :=
  Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4

theorem counterexampleSigma1_def :
    counterexampleSigma1 = Equiv.swap (1 : Fin 5) 2 * Equiv.swap (3 : Fin 5) 4 := by
  rfl

/-- The $4$-cycle $(0\,1\,2\,3) \in S_5$ fixing $4$. -/
def counterexampleSigma2 : Equiv.Perm (Fin 5) :=
  Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1

theorem counterexampleSigma2_def :
    counterexampleSigma2 =
      Equiv.swap (0 : Fin 5) 3 * Equiv.swap (0 : Fin 5) 2 * Equiv.swap (0 : Fin 5) 1 := by
  rfl

/-- An explicit non-singlet bi-partite ribbon graph isomorphism class in $S_5$. -/
def nonSingletIsoClass5 : TauCeti.PermutationTriple.IsoClass 5 :=
  TauCeti.PermutationTriple.IsoClass.mk
    (TauCeti.PermutationTriple.ofTwo counterexampleSigma1 counterexampleSigma2)

theorem nonSingletIsoClass5_def :
    nonSingletIsoClass5 =
      TauCeti.PermutationTriple.IsoClass.mk
        (TauCeti.PermutationTriple.ofTwo counterexampleSigma1 counterexampleSigma2) := by
  rfl

private lemma counterexampleSigma1_inv :
    counterexampleSigma1⁻¹ = counterexampleSigma1 := by
  ext x
  rw [counterexampleSigma1_def]
  fin_cases x <;> decide

private lemma counterexampleSigma1_fix_iff (x : Fin 5) :
    counterexampleSigma1 x = x ↔ x = 0 := by
  rw [counterexampleSigma1_def]
  fin_cases x <;> decide

/-- The explicit class `nonSingletIsoClass5` in $S_5$ is not fixed by the inversion involution
`orbitConj`. -/
theorem orbitConj_nonSingletIsoClass5_ne :
    orbitConj nonSingletIsoClass5 ≠ nonSingletIsoClass5 := by
  intro heq
  rw [nonSingletIsoClass5_def, orbitConj_mk, PermutationTriple.ofTwo_σ0,
    PermutationTriple.ofTwo_σ1, PermutationTriple.IsoClass.mk_eq_mk_iff,
    PermutationTriple.equivalent_iff_exists_smul_eq] at heq
  obtain ⟨g, hg⟩ := heq
  have h1 : g * counterexampleSigma1⁻¹ * g⁻¹ = counterexampleSigma1 := by
    have h0 := congrArg PermutationTriple.σ0 hg
    simpa [PermutationTriple.smul_σ0] using h0
  have h2 : g * counterexampleSigma2⁻¹ * g⁻¹ = counterexampleSigma2 := by
    have h0 := congrArg PermutationTriple.σ1 hg
    simpa [PermutationTriple.smul_σ1] using h0
  have h1_act : ∀ x : Fin 5, g (counterexampleSigma1 x) = counterexampleSigma1 (g x) := by
    intro x
    have hmul : g * counterexampleSigma1 = counterexampleSigma1 * g := by
      calc g * counterexampleSigma1
          = (g * counterexampleSigma1⁻¹ * g⁻¹) * g := by rw [counterexampleSigma1_inv]; group
        _ = counterexampleSigma1 * g := by rw [h1]
    exact congrArg (fun π : Equiv.Perm (Fin 5) ↦ π x) hmul
  have h2_act : ∀ x : Fin 5, g (counterexampleSigma2⁻¹ x) = counterexampleSigma2 (g x) := by
    intro x
    have hmul : g * counterexampleSigma2⁻¹ = counterexampleSigma2 * g := by
      calc g * counterexampleSigma2⁻¹
          = (g * counterexampleSigma2⁻¹ * g⁻¹) * g := by group
        _ = counterexampleSigma2 * g := by rw [h2]
    exact congrArg (fun π : Equiv.Perm (Fin 5) ↦ π x) hmul
  have hg0 : g 0 = 0 := by
    apply (counterexampleSigma1_fix_iff (g 0)).mp
    rw [← h1_act 0]
    have hs0 : counterexampleSigma1 0 = 0 := (counterexampleSigma1_fix_iff 0).mpr rfl
    rw [hs0]
  have hs2_0 : counterexampleSigma2 0 = 1 := by rw [counterexampleSigma2_def]; decide
  have hs2_1 : counterexampleSigma2 1 = 2 := by rw [counterexampleSigma2_def]; decide
  have hs2_2 : counterexampleSigma2 2 = 3 := by rw [counterexampleSigma2_def]; decide
  have hs2_3 : counterexampleSigma2 3 = 0 := by rw [counterexampleSigma2_def]; decide
  have hs2i_0 : counterexampleSigma2⁻¹ 0 = 3 :=
    (Equiv.Perm.inv_eq_iff_eq.mpr hs2_3.symm)
  have hs2i_3 : counterexampleSigma2⁻¹ 3 = 2 :=
    (Equiv.Perm.inv_eq_iff_eq.mpr hs2_2.symm)
  have hs2i_2 : counterexampleSigma2⁻¹ 2 = 1 :=
    (Equiv.Perm.inv_eq_iff_eq.mpr hs2_1.symm)
  have hg3 : g 3 = 1 := by
    have h := h2_act 0
    rw [hs2i_0, hg0, hs2_0] at h
    exact h
  have hg2 : g 2 = 2 := by
    have h := h2_act 3
    rw [hs2i_3, hg3, hs2_1] at h
    exact h
  have hg1 : g 1 = 3 := by
    have h := h2_act 2
    rw [hs2i_2, hg2, hs2_2] at h
    exact h
  have hs1_1 : counterexampleSigma1 1 = 2 := by rw [counterexampleSigma1_def]; decide
  have hs1_3 : counterexampleSigma1 3 = 4 := by rw [counterexampleSigma1_def]; decide
  have hcontra := h1_act 1
  rw [hs1_1, hg2, hg1, hs1_3] at hcontra
  exact absurd hcontra (by decide)

theorem pairPlus_nonSingletIsoClass5_mem_pairsPlusSubspace :
    orbitBasis 5 nonSingletIsoClass5 + orbitBasis 5 (orbitConj nonSingletIsoClass5) ∈
      pairsPlusSubspace 5 := by
  rw [pairsPlusSubspace_def]
  exact Submodule.subset_span ⟨nonSingletIsoClass5, orbitConj_nonSingletIsoClass5_ne, rfl⟩

/-! ### 3. Disproof of the additive projected dimension formula at $n = 5$ -/

private lemma eq_of_le_of_finrank_eq_one {n : ℕ} {N M : Submodule ℂ (KAlgebra n)}
    (hNM : N ≤ M) (hM : Module.finrank ℂ M = 1) {x : KAlgebra n} (hxN : x ∈ N) (hx0 : x ≠ 0) :
    N = M := by
  have _ : Module.Finite ℂ (KAlgebra n) := Module.Finite.of_basis (orbitBasis n)
  have hle : Module.finrank ℂ N ≤ 1 := hM ▸ Submodule.finrank_mono hNM
  have hne0 : Module.finrank ℂ N ≠ 0 := by
    intro h0
    have hbot : N = ⊥ := Submodule.finrank_eq_zero.mp h0
    rw [hbot, Submodule.mem_bot] at hxN
    exact hx0 hxN
  have hfin : Module.finrank ℂ N = Module.finrank ℂ M := by omega
  exact Submodule.eq_of_le_of_finrank_eq hNM hfin

theorem finrank_fourierBlockPlus_trivTriple (n : ℕ) :
    Module.finrank ℂ (fourierBlockPlus n (trivTriple n)) = 1 := by
  rw [finrank_fourierBlockPlus, spechtKroneckerCoeff_trivTriple]

theorem map_blockProj_trivTriple_singletsSubspace (n : ℕ) :
    Submodule.map (blockProj n (trivTriple n)) (singletsSubspace n) =
      fourierBlockPlus n (trivTriple n) := by
  have hle : Submodule.map (blockProj n (trivTriple n)) (singletsSubspace n) ≤
      fourierBlockPlus n (trivTriple n) := by
    rw [← map_blockProj_pairsPlus_sup_singlets n (trivTriple n)]
    exact le_sup_right
  have hmem : centralBlockIdem (trivTriple n) ∈
      Submodule.map (blockProj n (trivTriple n)) (singletsSubspace n) :=
    ⟨orbitBasis n (trivIsoClass n), orbitBasis_trivIsoClass_mem_singletsSubspace n,
      blockProj_trivTriple_orbitBasis n (trivIsoClass n)⟩
  exact eq_of_le_of_finrank_eq_one hle (finrank_fourierBlockPlus_trivTriple n) hmem
    (centralBlockIdem_trivTriple_ne_zero n)

theorem map_blockProj_trivTriple_pairsPlusSubspace_five :
    Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5) =
      fourierBlockPlus 5 (trivTriple 5) := by
  have hle : Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5) ≤
      fourierBlockPlus 5 (trivTriple 5) := by
    rw [← map_blockProj_pairsPlus_sup_singlets 5 (trivTriple 5)]
    exact le_sup_left
  have himg :
      blockProj 5 (trivTriple 5)
          (orbitBasis 5 nonSingletIsoClass5 + orbitBasis 5 (orbitConj nonSingletIsoClass5)) =
        (2 : ℂ) • centralBlockIdem (trivTriple 5) := by
    rw [map_add, blockProj_trivTriple_orbitBasis, blockProj_trivTriple_orbitBasis, two_smul]
  have hmem : (2 : ℂ) • centralBlockIdem (trivTriple 5) ∈
      Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5) :=
    ⟨orbitBasis 5 nonSingletIsoClass5 + orbitBasis 5 (orbitConj nonSingletIsoClass5),
      pairPlus_nonSingletIsoClass5_mem_pairsPlusSubspace, himg⟩
  have hne : (2 : ℂ) • centralBlockIdem (trivTriple 5) ≠ 0 :=
    smul_ne_zero (by norm_num) (centralBlockIdem_trivTriple_ne_zero 5)
  exact eq_of_le_of_finrank_eq_one hle (finrank_fourierBlockPlus_trivTriple 5) hmem hne

/-- Concrete counterexample at $n = 5$ and $R = ((5), (5), (5))$ disproving the additive projected
dimension formula `dim+sing` of `arXiv:2211.02544v2`: both projected subspaces equal the full
$1$-dimensional block $V^{\mathrm{Rib}(5) : R}_{S = +1}$, so their intersection has dimension $1$
and $1 \neq 1 + 1$. -/
theorem erratum_dimPlusSing_counterexample :
    Module.finrank ℂ (fourierBlockPlus 5 (trivTriple 5)) = 1 ∧
    Module.finrank ℂ (Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5)) = 1 ∧
    Module.finrank ℂ (Submodule.map (blockProj 5 (trivTriple 5)) (singletsSubspace 5)) = 1 ∧
    Module.finrank ℂ
      (Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5) ⊓
        Submodule.map (blockProj 5 (trivTriple 5)) (singletsSubspace 5) :
        Submodule ℂ (KAlgebra 5)) = 1 ∧
    Module.finrank ℂ (fourierBlockPlus 5 (trivTriple 5)) ≠
      Module.finrank ℂ (Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5)) +
        Module.finrank ℂ (Submodule.map (blockProj 5 (trivTriple 5)) (singletsSubspace 5)) := by
  have hplus := finrank_fourierBlockPlus_trivTriple 5
  have hpairs : Module.finrank ℂ
      (Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5)) = 1 := by
    rw [map_blockProj_trivTriple_pairsPlusSubspace_five, hplus]
  have hsing : Module.finrank ℂ
      (Submodule.map (blockProj 5 (trivTriple 5)) (singletsSubspace 5)) = 1 := by
    rw [map_blockProj_trivTriple_singletsSubspace 5, hplus]
  have hinf : Module.finrank ℂ
      (Submodule.map (blockProj 5 (trivTriple 5)) (pairsPlusSubspace 5) ⊓
        Submodule.map (blockProj 5 (trivTriple 5)) (singletsSubspace 5) :
        Submodule ℂ (KAlgebra 5)) = 1 := by
    rw [map_blockProj_trivTriple_pairsPlusSubspace_five,
      map_blockProj_trivTriple_singletsSubspace 5, inf_idem, hplus]
  refine ⟨hplus, hpairs, hsing, hinf, ?_⟩
  omega

/-! ### 4. Concrete non-vacuity witnesses -/

/-- Non-vacuity witness at $n = 5$ and $R = ((5), (5), (5))$ verifying simultaneous satisfaction
of the cutoff bound, unit Kronecker coefficient, Fourier block dimensions, and nontriviality of
the spectral block projector. -/
theorem witness_trivTriple_five :
    kStar 5 ≤ 5 ∧
    TauCeti.spechtKroneckerCoeff (trivTriple 5 0) (trivTriple 5 1) (trivTriple 5 2) = 1 ∧
    Module.finrank ℂ (fourierBlock 5 (trivTriple 5)) = 1 ∧
    Module.finrank ℂ (fourierBlockPlus 5 (trivTriple 5)) = 1 ∧
    Module.finrank ℂ (fourierBlockMinus 5 (trivTriple 5)) = 0 ∧
    blockProj 5 (trivTriple 5) ≠ 0 := by
  refine ⟨kStar_le 5, spechtKroneckerCoeff_trivTriple 5, ?_,
    finrank_fourierBlockPlus_trivTriple 5, ?_, blockProj_trivTriple_ne_zero 5⟩
  · rw [finrank_fourierBlock, spechtKroneckerCoeff_trivTriple]
    norm_num
  · rw [finrank_fourierBlockMinus, spechtKroneckerCoeff_trivTriple]

/-- Non-vacuity witness showing the existence of a non-singlet bi-partite ribbon graph in $S_5$,
confirming that the pair subspaces `pairsPlusSubspace 5` and `pairsMinusSubspace 5` are
nontrivial. -/
theorem witness_nonSinglet_five :
    ∃ r : TauCeti.PermutationTriple.IsoClass 5, orbitConj r ≠ r :=
  ⟨nonSingletIsoClass5, orbitConj_nonSingletIsoClass5_ne⟩

theorem pairsPlusSubspace_five_ne_bot : pairsPlusSubspace 5 ≠ ⊥ := by
  intro hbot
  have hmem := pairPlus_nonSingletIsoClass5_mem_pairsPlusSubspace
  rw [hbot, Submodule.mem_bot] at hmem
  have himg := congrArg (blockProj 5 (trivTriple 5)) hmem
  rw [map_add, map_zero, blockProj_trivTriple_orbitBasis, blockProj_trivTriple_orbitBasis,
    ← two_smul ℂ] at himg
  exact smul_ne_zero (by norm_num) (centralBlockIdem_trivTriple_ne_zero 5) himg

theorem pairsMinusSubspace_five_ne_bot : pairsMinusSubspace 5 ≠ ⊥ := by
  intro hbot
  have hmem :
      orbitBasis 5 nonSingletIsoClass5 - orbitBasis 5 (orbitConj nonSingletIsoClass5) ∈
        pairsMinusSubspace 5 := by
    rw [pairsMinusSubspace_def]
    exact Submodule.subset_span ⟨nonSingletIsoClass5, orbitConj_nonSingletIsoClass5_ne, rfl⟩
  rw [hbot, Submodule.mem_bot, sub_eq_zero] at hmem
  exact orbitConj_nonSingletIsoClass5_ne ((orbitBasis 5).injective hmem).symm

end

end Papers.arxiv_2211_02544
