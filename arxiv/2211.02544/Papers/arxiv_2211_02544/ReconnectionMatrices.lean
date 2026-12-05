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

public import Papers.arxiv_2211_02544.CenterOperators
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Non-Negative Integer Reconnection Matrices in the Orbit Basis

This module formalizes the non-negative integer matrices $(\mathcal{M}_k^{(i)})_r^s$ giving
the action of the central reconnection operators $T_k^{(i)}$ on the geometric orbit basis
$\{E_r\}$ of $\mathcal{K}(n)$ (`arXiv:2211.02544v1`, Section 3.3, `eq. Ter`).

## Main declarations

* `Papers.arxiv_2211_02544.tOpPermAction`: left-multiplication action of a permutation $\sigma$
  on pairs $(p_1, p_2) \in S_n \times S_n$ corresponding to $T_k^{(i)}$ ($i \in \{0, 1, 2\}$).
* `tOpOrbitCount`, `tOpOrbitCount_conj`: conjugacy-invariant orbit count of cycles
  $\sigma \in \mathcal{C}_k$ mapping $(p_1, p_2)$ into the diagonal orbit $s$.
* `tOpMatrixNat`, `tOpMatrixInt`, `tOpMatrixInt_nonneg`: the non-negative integer matrices
  $(\mathcal{M}_k^{(i)})_r^s$.
* `tOp_mul_orbitElem`, `toMatrix_orbitBasis_lmul_tOp`: the basis expansion
  $T_k^{(i)} E_r = \sum_s (\mathcal{M}_k^{(i)})_r^s E_s$ and matrix identification in
  `orbitBasis n`.
-/

public section

namespace Papers.arxiv_2211_02544

open scoped TensorProduct RibbonAlgebra
open TauCeti

noncomputable section

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem conjClasses_mk_conj {n : ℕ} (μ σ : Equiv.Perm (Fin n)) :
    ConjClasses.mk (μ * σ * μ⁻¹) = ConjClasses.mk σ :=
  ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨μ⁻¹, by group⟩)

/-! ### 4. Non-negative integer matrices $(\mathcal{M}_k^{(i)})_r^s$ -/

/-- Action of a single cycle $\sigma \in S_n$ on a permutation pair $(p_1, p_2) \in S_n \times S_n$
corresponding to $T_k^{(i)}$ ($i = 0, 1, 2$). -/
def tOpPermAction (n : ℕ) (i : Fin 3) (σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  match i with
  | 0 => (σ * p.1, p.2)
  | 1 => (p.1, σ * p.2)
  | 2 => (σ * p.1, σ * p.2)

theorem tOpPermAction_def (n : ℕ) (i : Fin 3) (σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpPermAction n i σ p =
      match i with
      | 0 => (σ * p.1, p.2)
      | 1 => (p.1, σ * p.2)
      | 2 => (σ * p.1, σ * p.2) := by
  rfl

@[simp]
theorem tOpPermAction_zero (n : ℕ) (σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpPermAction n 0 σ p = (σ * p.1, p.2) := by
  rfl

@[simp]
theorem tOpPermAction_one (n : ℕ) (σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpPermAction n 1 σ p = (p.1, σ * p.2) := by
  rfl

@[simp]
theorem tOpPermAction_two (n : ℕ) (σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpPermAction n 2 σ p = (σ * p.1, σ * p.2) := by
  rfl

private theorem tOpPermAction_conj (n : ℕ) (i : Fin 3) (μ σ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpPermAction n i (μ * σ * μ⁻¹) (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹) =
      (μ * (tOpPermAction n i σ p).1 * μ⁻¹, μ * (tOpPermAction n i σ p).2 * μ⁻¹) := by
  rcases fin3_cases i with rfl | rfl | rfl <;> simp

/-- Number of $\sigma \in \mathcal{C}_k$ carrying the pair `p` into the diagonal conjugacy orbit `s`
under `tOpPermAction`. -/
def tOpOrbitCount (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s : TauCeti.PermutationTriple.IsoClass n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
    ConjClasses.mk σ = singleCycleClass n k hk hkn ∧
      TauCeti.PermutationTriple.IsoClass.mk
        (TauCeti.PermutationTriple.ofTwo
          (tOpPermAction n i σ p).1 (tOpPermAction n i σ p).2) = s).card

theorem tOpOrbitCount_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s : TauCeti.PermutationTriple.IsoClass n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpOrbitCount n k i hk hkn s p =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦
        ConjClasses.mk σ = singleCycleClass n k hk hkn ∧
          TauCeti.PermutationTriple.IsoClass.mk
            (TauCeti.PermutationTriple.ofTwo
              (tOpPermAction n i σ p).1 (tOpPermAction n i σ p).2) = s).card := by
  rfl

theorem tOpOrbitCount_conj (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s : TauCeti.PermutationTriple.IsoClass n) (μ : Equiv.Perm (Fin n))
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpOrbitCount n k i hk hkn s (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹) =
      tOpOrbitCount n k i hk hkn s p := by
  rw [tOpOrbitCount_def, tOpOrbitCount_def]
  refine Finset.card_bij (fun σ _ ↦ μ⁻¹ * σ * μ) ?_ ?_ ?_
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [← hσ.2.1]
      simpa using conjClasses_mk_conj μ⁻¹ σ
    · have heq :
          (μ⁻¹ * (tOpPermAction n i σ (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹)).1 * μ,
            μ⁻¹ * (tOpPermAction n i σ (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹)).2 * μ) =
            tOpPermAction n i (μ⁻¹ * σ * μ) p := by
        have hconj := tOpPermAction_conj n i μ⁻¹ σ (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹)
        simpa [mul_assoc] using hconj.symm
      have hfst : (tOpPermAction n i (μ⁻¹ * σ * μ) p).1 =
          μ⁻¹ * (tOpPermAction n i σ (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹)).1 * (μ⁻¹)⁻¹ := by
        simpa [inv_inv] using congrArg Prod.fst heq.symm
      have hsnd : (tOpPermAction n i (μ⁻¹ * σ * μ) p).2 =
          μ⁻¹ * (tOpPermAction n i σ (μ * p.1 * μ⁻¹, μ * p.2 * μ⁻¹)).2 * (μ⁻¹)⁻¹ := by
        simpa [inv_inv] using congrArg Prod.snd heq.symm
      rw [hfst, hsnd, ← TauCeti.PermutationTriple.smul_ofTwo, ← hσ.2.2]
      exact TauCeti.PermutationTriple.IsoClass.mk_eq_mk_iff.mpr
        (TauCeti.PermutationTriple.equivalent_smul μ⁻¹ _)
  · intro σ₁ _ σ₂ _ h
    calc σ₁ = μ * (μ⁻¹ * σ₁ * μ) * μ⁻¹ := by group
      _ = μ * (μ⁻¹ * σ₂ * μ) * μ⁻¹ := by rw [h]
      _ = σ₂ := by group
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine ⟨μ * σ * μ⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by group⟩
    · rw [← hσ.2.1]; exact conjClasses_mk_conj μ σ
    · rw [tOpPermAction_conj, ← TauCeti.PermutationTriple.smul_ofTwo, ← hσ.2.2]
      exact TauCeti.PermutationTriple.IsoClass.mk_eq_mk_iff.mpr
        (TauCeti.PermutationTriple.equivalent_smul μ _)

/-- Non-negative integer matrix $(\mathcal{M}_k^{(i)})_r^s$ giving the action of $T_k^{(i)}$
in the orbit basis $\{E_r\}$ (`eq. Ter`). -/
def tOpMatrixNat (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s r : TauCeti.PermutationTriple.IsoClass n) : ℕ :=
  TauCeti.PermutationTriple.IsoClass.lift
    (fun t ↦ tOpOrbitCount n k i hk hkn s (t.σ0, t.σ1))
    (fun t t' htt' ↦ by
      obtain ⟨μ, rfl⟩ := TauCeti.PermutationTriple.equivalent_iff_exists_smul_eq.mp htt'
      rw [TauCeti.PermutationTriple.smul_σ0, TauCeti.PermutationTriple.smul_σ1]
      exact (tOpOrbitCount_conj n k i hk hkn s μ (t.σ0, t.σ1)).symm)
    r

theorem tOpMatrixNat_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    tOpMatrixNat n k i hk hkn s r =
      TauCeti.PermutationTriple.IsoClass.lift
        (fun t ↦ tOpOrbitCount n k i hk hkn s (t.σ0, t.σ1))
        (fun t t' htt' ↦ by
          obtain ⟨μ, rfl⟩ := TauCeti.PermutationTriple.equivalent_iff_exists_smul_eq.mp htt'
          rw [TauCeti.PermutationTriple.smul_σ0, TauCeti.PermutationTriple.smul_σ1]
          exact (tOpOrbitCount_conj n k i hk hkn s μ (t.σ0, t.σ1)).symm)
        r := by
  rfl

@[simp]
theorem tOpMatrixNat_mk_ofTwo (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s : TauCeti.PermutationTriple.IsoClass n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOpMatrixNat n k i hk hkn s
        (TauCeti.PermutationTriple.IsoClass.mk (TauCeti.PermutationTriple.ofTwo p.1 p.2)) =
      tOpOrbitCount n k i hk hkn s p := by
  rw [tOpMatrixNat_def, TauCeti.PermutationTriple.IsoClass.lift_mk]
  rfl

/-- Integer-valued matrix $(\mathcal{M}_k^{(i)})_r^s$ of $T_k^{(i)}$ in the orbit basis
$\{E_r\}$. -/
def tOpMatrixInt (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    Matrix (TauCeti.PermutationTriple.IsoClass n) (TauCeti.PermutationTriple.IsoClass n) ℤ :=
  fun s r ↦ (tOpMatrixNat n k i hk hkn s r : ℤ)

theorem tOpMatrixInt_def (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOpMatrixInt n k i hk hkn =
      fun s r ↦ (tOpMatrixNat n k i hk hkn s r : ℤ) := by
  rfl

@[simp]
theorem tOpMatrixInt_apply (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    tOpMatrixInt n k i hk hkn s r = (tOpMatrixNat n k i hk hkn s r : ℤ) := by
  rfl

theorem tOpMatrixInt_nonneg (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    0 ≤ tOpMatrixInt n k i hk hkn s r :=
  Int.natCast_nonneg _

private theorem tOp_eq_sum_classFinset (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    tOp n k i hk hkn =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ConjClasses.mk σ = singleCycleClass n k hk hkn),
        match i with
        | 0 => MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] 1
        | 1 => 1 ⊗ₜ[ℂ] MonoidAlgebra.single σ 1
        | 2 => MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] MonoidAlgebra.single σ 1 := by
  let S : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      ConjClasses.mk σ = singleCycleClass n k hk hkn)
  have hcarrier :
      ∀ f : Equiv.Perm (Fin n) → PermTensorAlgebra n,
        (∑ σ : (singleCycleClass n k hk hkn).carrier, f σ) = ∑ σ ∈ S, f σ := by
    intro f
    refine Finset.sum_bij (fun σ _ ↦ (σ : Equiv.Perm (Fin n))) ?_ ?_ ?_ ?_
    · intro σ _
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ConjClasses.mem_carrier_iff_mk_eq.mp σ.property⟩
    · intro σ₁ _ σ₂ _ h; exact Subtype.ext h
    · intro σ hσ
      rw [Finset.mem_filter] at hσ
      exact ⟨⟨σ, ConjClasses.mem_carrier_iff_mk_eq.mpr hσ.2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [tOp_zero_apply, singleCycleSum_def, TauCeti.classSum_eq_sum,
      TensorProduct.sum_tmul,
      hcarrier (fun σ ↦ MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ ⊗ₜ[ℂ] 1)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MonoidAlgebra.of_apply]
  · rw [tOp_one_apply, singleCycleSum_def, TauCeti.classSum_eq_sum,
      TensorProduct.tmul_sum,
      hcarrier (fun σ ↦ 1 ⊗ₜ[ℂ] MonoidAlgebra.of ℂ (Equiv.Perm (Fin n)) σ)]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [MonoidAlgebra.of_apply]
  · rw [tOp_two_apply,
      hcarrier (fun σ ↦ MonoidAlgebra.single σ 1 ⊗ₜ[ℂ] MonoidAlgebra.single σ 1)]

private theorem tOp_mul_permPairBasis (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    tOp n k i hk hkn * permPairBasis n p =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
          ConjClasses.mk σ = singleCycleClass n k hk hkn),
        permPairBasis n (tOpPermAction n i σ p) := by
  rw [tOp_eq_sum_classFinset, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rcases fin3_cases i with rfl | rfl | rfl
  · rw [show (MonoidAlgebra.single σ (1 : ℂ) ⊗ₜ[ℂ] (1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n)))) =
        permPairBasis n (σ, 1) from by rw [permPairBasis_apply]; rfl,
      permPairBasis_mul, one_mul, tOpPermAction_zero]
  · rw [show ((1 : MonoidAlgebra ℂ (Equiv.Perm (Fin n))) ⊗ₜ[ℂ] MonoidAlgebra.single σ (1 : ℂ)) =
        permPairBasis n (1, σ) from by rw [permPairBasis_apply]; rfl,
      permPairBasis_mul, one_mul, tOpPermAction_one]
  · rw [show (MonoidAlgebra.single σ (1 : ℂ) ⊗ₜ[ℂ] MonoidAlgebra.single σ (1 : ℂ)) =
        permPairBasis n (σ, σ) from (permPairBasis_apply n (σ, σ)).symm,
      permPairBasis_mul, tOpPermAction_two]

private theorem gInner_orbitElem_tOp_orbitElem (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (s r : TauCeti.PermutationTriple.IsoClass n) :
    (orbitCard s : ℂ) * gInner (orbitElem n s) (tOp n k i hk hkn * orbitElem n r) =
      (tOpMatrixNat n k i hk hkn s r : ℂ) := by
  rw [orbitElem_eq_orbitSum n s, orbitElem_eq_orbitSum n r, mul_smul_comm, gInner_smul_left,
    gInner_smul_right, star_inv₀, star_natCast]
  have hcards : (orbitCard s : ℂ) * (orbitCard s : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (orbitCard_ne_zero_complex s)
  rw [← mul_assoc, hcards, one_mul, gInner_sum_left]
  have hinner_p : ∀ p ∈ orbitFinset r,
      ∑ q ∈ orbitFinset s, gInner (permPairBasis n q) (tOp n k i hk hkn * permPairBasis n p) =
        (tOpMatrixNat n k i hk hkn s r : ℂ) := by
    intro p hp
    rw [tOp_mul_permPairBasis]
    simp_rw [gInner_sum_right, gInner_permPairBasis]
    rw [Finset.sum_comm]
    have hstep : ∀ σ : Equiv.Perm (Fin n),
        (∑ q ∈ orbitFinset s, if q = tOpPermAction n i σ p then (1 : ℂ) else 0) =
          if TauCeti.PermutationTriple.IsoClass.mk
              (TauCeti.PermutationTriple.ofTwo
                (tOpPermAction n i σ p).1 (tOpPermAction n i σ p).2) = s then 1 else 0 := by
      intro σ
      by_cases hmem : tOpPermAction n i σ p ∈ orbitFinset s
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot (mem_orbitFinset.mp hmem)).elim),
          Finset.sum_eq_single (tOpPermAction n i σ p)]
        · simp
        · intro q _ hq; simp [hq]
        · intro hnot; exact (hnot hmem).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hmem (mem_orbitFinset.mpr h)).elim)]
        exact Finset.sum_eq_zero fun q hq ↦
          ite_eq_right_iff.mpr fun h ↦ (hmem (h ▸ hq)).elim
    simp_rw [hstep]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]
    rw [← mem_orbitFinset.mp hp, tOpMatrixNat_mk_ofTwo, tOpOrbitCount_def]
  conv_lhs => arg 2; arg 2; intro q; rw [Finset.mul_sum, gInner_sum_right]
  rw [Finset.sum_comm]
  calc (orbitCard r : ℂ)⁻¹ * ∑ p ∈ orbitFinset r,
        ∑ q ∈ orbitFinset s, gInner (permPairBasis n q) (tOp n k i hk hkn * permPairBasis n p)
      = (orbitCard r : ℂ)⁻¹ * ∑ _p ∈ orbitFinset r, (tOpMatrixNat n k i hk hkn s r : ℂ) := by
        congr 1; exact Finset.sum_congr rfl hinner_p
    _ = (orbitCard r : ℂ)⁻¹ * ((orbitCard r : ℂ) * (tOpMatrixNat n k i hk hkn s r : ℂ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, orbitCard_def]
    _ = (tOpMatrixNat n k i hk hkn s r : ℂ) := by
        have hr := orbitCard_ne_zero_complex r
        field_simp [hr]

theorem tOp_mul_orbitElem (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n)
    (r : TauCeti.PermutationTriple.IsoClass n) :
    tOp n k i hk hkn * orbitElem n r =
      ∑ s : TauCeti.PermutationTriple.IsoClass n,
        (tOpMatrixNat n k i hk hkn s r : ℂ) • orbitElem n s := by
  have hmem : tOp n k i hk hkn * orbitElem n r ∈ KAlgebra n :=
    (KAlgebra n).mul_mem (tOp_mem_KAlgebra n k i hk hkn) (orbitElem_mem_KAlgebra r)
  conv_lhs => rw [eq_sum_orbitElem_of_mem_KAlgebra hmem]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [gInner_orbitElem_tOp_orbitElem]

theorem toMatrix_orbitBasis_lmul_tOp (n k : ℕ) (i : Fin 3) (hk : 1 ≤ k) (hkn : k ≤ n) :
    LinearMap.toMatrix (orbitBasis n) (orbitBasis n)
        (Algebra.lmul ℂ (KAlgebra n) ⟨tOp n k i hk hkn, tOp_mem_KAlgebra n k i hk hkn⟩) =
      (tOpMatrixInt n k i hk hkn).map Int.cast := by
  ext s r
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, tOpMatrixInt_apply, Int.cast_natCast]
  simp only [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply']
  rw [orbitBasis_repr_apply, Subalgebra.coe_mul, orbitBasis_apply]
  exact gInner_orbitElem_tOp_orbitElem n k i hk hkn s r

end

end Papers.arxiv_2211_02544
