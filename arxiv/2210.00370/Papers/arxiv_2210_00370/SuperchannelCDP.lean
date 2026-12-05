module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pádraig Daly, "Axiomatic Approach to
   Quantum Superchannels", arXiv:2210.00370 (v1), https://arxiv.org/abs/2210.00370. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2210_00370.Defs

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Flattened Choi Representation and Pre-Processing Channel Equation for Superchannels

Formalization of the flattened Choi-picture representation of quantum superchannels, the
Chiribella–D'Ariano–Perinotti partial-trace intertwining lemma (primal and Hilbert–Schmidt dual
forms), and the double partial trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ from
Section 4 of Pádraig C. Daly, *Axiomatic Approach to Quantum Superchannels*
(`arXiv:2210.00370v1`), under standard Lean axioms.

## Main declarations

- `flatChoiLift`: linear equivalence between supermaps
  $S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$ and flattened Choi maps
  $\widetilde{S} : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$.
- `isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel` and
  `flatChoiLift_tp_preserving_of_isQuantumSuperchannel`: complete positivity and partial-trace
  unit preservation of $\widetilde{S}$ for any quantum superchannel $S$.
- `exists_unital_cp_partialTrace_eq`,
  `exists_unital_cp_partialTrace_eq_of_isQuantumSuperchannel`,
  `partialTraceRight_intertwiner_apply_eq`, and `partialTraceRight_intertwiner_unique`: existence,
  uniqueness, and explicit formula for the unital completely positive map
  $\mathcal{N} : M_{d_1} \to M_{d_2}$ satisfying
  $\mathrm{Tr}_{r_2}\widetilde{S}(C) = \mathcal{N}(\mathrm{Tr}_{r_1} C)$.
- `hsAdjoint_kronecker_one_eq` and `isCPTP_hsAdjoint_of_unital_cp`: dual factorization
  $\widetilde{S}^*(\rho \otimes I_{r_2}) = \mathcal{N}^*(\rho) \otimes I_{r_1}$ with CPTP dual
  channel $\mathcal{N}^* : M_{d_2} \to M_{d_1}$.
- `superchannelPreChoi`, `superchannelPreChoi_eq_of_partialTraceRight_eq`, and
  `rank_superchannelPreChoi_le_card_mul`: the double partial trace
  $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}} \in M_{d_1 \times d_2}$, its relation to
  $\mathcal{N}$, and its rank bound $d_1 d_2$.

## Source correspondence

Formalizes `main.tex` (`arXiv:2210.00370v1`), Section 4,
Eq. `(1)` (`\label{1}`), lines 328–340 and lines 455–457 (citing Chiribella–D'Ariano–Perinotti
2008, Lemma 2).

-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ComplexStarModule Kronecker Matrix MatrixOrder TensorProduct

namespace Papers.arxiv_2210_00370

/-! ### Flattened Choi Representation of Supermaps -/

section FlattenedChoi

/-- Flattened Choi-picture linear equivalence sending a linear supermap
$S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$ to
$\widetilde{S} : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$. -/
def flatChoiLift (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] :
    ((CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) ≃ₗ[ℂ]
    (CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) where
  toFun S :=
    { toFun := fun C ↦ CStarMatrix.blockNonUnitalStarAlgEquiv
        (choiLift d₁ r₁ d₂ r₂ S (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C))
      map_add' := fun C₁ C₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun c C ↦ by rw [RingHom.id_apply, map_smul, map_smul, map_smul] }
  invFun S_tilde :=
    (choiLift d₁ r₁ d₂ r₂).symm
      { toFun := fun C ↦ CStarMatrix.blockNonUnitalStarAlgEquiv.symm
          (S_tilde (CStarMatrix.blockNonUnitalStarAlgEquiv C))
        map_add' := fun C₁ C₂ ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun c C ↦ by rw [RingHom.id_apply, map_smul, map_smul, map_smul] }
  left_inv S := by
    apply (choiLift d₁ r₁ d₂ r₂).injective
    rw [LinearEquiv.apply_symm_apply]
    ext C i j a b
    change CStarMatrix.blockNonUnitalStarAlgEquiv.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv
        (choiLift d₁ r₁ d₂ r₂ S (CStarMatrix.blockNonUnitalStarAlgEquiv.symm
          (CStarMatrix.blockNonUnitalStarAlgEquiv C)))) i j a b =
      choiLift d₁ r₁ d₂ r₂ S C i j a b
    rw [StarAlgEquiv.symm_apply_apply, StarAlgEquiv.symm_apply_apply]
  right_inv S_tilde := by
    ext C p q
    change CStarMatrix.blockNonUnitalStarAlgEquiv
      (choiLift d₁ r₁ d₂ r₂ ((choiLift d₁ r₁ d₂ r₂).symm _)
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) p q = S_tilde C p q
    rw [LinearEquiv.apply_symm_apply]
    change CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.blockNonUnitalStarAlgEquiv.symm
        (S_tilde (CStarMatrix.blockNonUnitalStarAlgEquiv
          (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)))) p q = S_tilde C p q
    rw [StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  map_add' S₁ S₂ := by
    ext C p q
    change CStarMatrix.blockNonUnitalStarAlgEquiv
      (choiLift d₁ r₁ d₂ r₂ (S₁ + S₂) (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) p q =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (choiLift d₁ r₁ d₂ r₂ S₁ (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) p q +
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (choiLift d₁ r₁ d₂ r₂ S₂ (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) p q
    rw [map_add, LinearMap.add_apply, map_add, CStarMatrix.add_apply]
  map_smul' c S := by
    ext C p q
    change CStarMatrix.blockNonUnitalStarAlgEquiv
      (choiLift d₁ r₁ d₂ r₂ (c • S) (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) p q =
      c • CStarMatrix.blockNonUnitalStarAlgEquiv
        (choiLift d₁ r₁ d₂ r₂ S (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) p q
    rw [map_smul, LinearMap.smul_apply, map_smul, CStarMatrix.smul_apply]

theorem flatChoiLift_def (d₁ r₁ d₂ r₂ : Type*) [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)) :
    flatChoiLift d₁ r₁ d₂ r₂ S =
      { toFun := fun C ↦ CStarMatrix.blockNonUnitalStarAlgEquiv
          (choiLift d₁ r₁ d₂ r₂ S (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C))
        map_add' := fun C₁ C₂ ↦ by rw [map_add, map_add, map_add]
        map_smul' := fun c C ↦ by rw [RingHom.id_apply, map_smul, map_smul, map_smul] } := by
  rfl

@[simp, grind =]
theorem flatChoiLift_apply {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ) :
    flatChoiLift d₁ r₁ d₂ r₂ S C =
      CStarMatrix.blockNonUnitalStarAlgEquiv
        (choiLift d₁ r₁ d₂ r₂ S (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)) := by rfl

theorem flatChoiLift_choiMatrix {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ))
    (φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :
    flatChoiLift d₁ r₁ d₂ r₂ S
        (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ)) =
      CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix (S φ)) := by
  rw [flatChoiLift_apply, StarAlgEquiv.symm_apply_apply, choiLift_apply]

theorem choiMatrix_flatChoiLift_symm {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) :
    CStarMatrix.choiMatrix ((flatChoiLift d₁ r₁ d₂ r₂).symm S_tilde φ) =
      CStarMatrix.blockNonUnitalStarAlgEquiv.symm
        (S_tilde (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix φ))) := by
  have h := flatChoiLift_choiMatrix ((flatChoiLift d₁ r₁ d₂ r₂).symm S_tilde) φ
  rw [LinearEquiv.apply_symm_apply] at h
  rw [h, StarAlgEquiv.symm_apply_apply]

private lemma cstarMatrix_nonneg_reindex {m n : Type*} [Fintype m] [Fintype n] (e : m ≃ n)
    (A : CStarMatrix m m ℂ) :
    0 ≤ CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm A).submatrix e.symm e.symm) ↔
      0 ≤ A := by
  rw [CStarMatrix.nonneg_iff_posSemidef, CStarMatrix.nonneg_iff_posSemidef]
  constructor
  · intro h
    have h2 := h.submatrix e
    convert h2 using 1
    ext i j
    simp
  · intro h
    exact h.submatrix e.symm

/-- For every quantum superchannel $S$, its flattened Choi-picture map
$\widetilde{S} : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$ is completely positive. -/
theorem isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : IsQuantumSuperchannel S) :
    IsLinearMapCP (flatChoiLift d₁ r₁ d₂ r₂ S) := by
  classical
  rw [isQuantumSuperchannel_iff] at hS
  rw [isLinearMapCP_iff]
  intro k M hM
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hzero : M.map (flatChoiLift d₁ r₁ d₂ r₂ S) = 0 := by
      ext p; exact Fin.elim0 p
    rw [hzero]
  · let e₁ : Fin k × (d₁ × r₁) ≃ (d₁ × Fin k) × (r₁ × Fin 1) :=
      { toFun := fun ⟨p, ⟨i₁, a₁⟩⟩ ↦ ⟨⟨i₁, p⟩, ⟨a₁, 0⟩⟩
        invFun := fun ⟨⟨i₁, p⟩, ⟨a₁, _⟩⟩ ↦ ⟨p, ⟨i₁, a₁⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, u⟩⟩ ↦ by fin_cases u; rfl }
    let e₂ : Fin k × (d₂ × r₂) ≃ (d₂ × Fin k) × (r₂ × Fin 1) :=
      { toFun := fun ⟨p, ⟨i₂, a₂⟩⟩ ↦ ⟨⟨i₂, p⟩, ⟨a₂, 0⟩⟩
        invFun := fun ⟨⟨i₂, p⟩, ⟨a₂, _⟩⟩ ↦ ⟨p, ⟨i₂, a₂⟩⟩
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, u⟩⟩ ↦ by fin_cases u; rfl }
    let φ : Fin k → Fin k → (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) := fun p q ↦
      (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm
        (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (M p q))
    let ψ : Fin k → Fin k →
        (CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ) := fun p q ↦
      { toFun := fun X ↦ X p q • 1
        map_add' := fun X Y ↦ by simp [add_smul]
        map_smul' := fun c X ↦ by simp [smul_smul] }
    let Φ : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) ⊗[ℂ]
        (CStarMatrix (Fin k) (Fin k) ℂ →ₗ[ℂ] CStarMatrix (Fin 1) (Fin 1) ℂ) :=
      ∑ p : Fin k, ∑ q : Fin k, φ p q ⊗ₜ[ℂ] ψ p q
    have hφ_choi (p q : Fin k) :
        CStarMatrix.choiMatrix (φ p q) = CStarMatrix.blockNonUnitalStarAlgEquiv.symm (M p q) := by
      rw [← CStarMatrix.choiEquiv_apply, LinearEquiv.apply_symm_apply]
    have hψ_choi (p q p' q' : Fin k) :
        CStarMatrix.choiMatrix (ψ p q) p' q' 0 0 = if p' = p ∧ q' = q then 1 else 0 := by
      rw [CStarMatrix.choiMatrix_apply]
      change (CStarMatrix.stdBasis p' q' p q • (1 : CStarMatrix (Fin 1) (Fin 1) ℂ)) 0 0 = _
      simp [CStarMatrix.stdBasis_apply]
    have hchoi_in : CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin k) (Fin 1) Φ)) =
        CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)).submatrix
            e₁.symm e₁.symm) := by
      ext ⟨⟨i₁, p'⟩, ⟨a₁, u⟩⟩ ⟨⟨j₁, q'⟩, ⟨b₁, v⟩⟩
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
      have hLHS :
          CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.choiMatrix (linearMapTensorEmbed d₁ r₁ (Fin k) (Fin 1) Φ))
            ((i₁, p'), (a₁, 0)) ((j₁, q'), (b₁, 0)) =
          ∑ p : Fin k, ∑ q : Fin k,
            CStarMatrix.choiMatrix (φ p q) i₁ j₁ a₁ b₁ *
              CStarMatrix.choiMatrix (ψ p q) p' q' 0 0 := by
        simp only [Φ, map_sum, linearMapTensorEmbed_tmul,
          CStarMatrix.blockNonUnitalStarAlgEquiv_apply, CStarMatrix.choiMatrix_apply,
          CStarMatrix.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have h1 := congrArg (fun Z : CStarMatrix (r₁ × Fin 1) (r₁ × Fin 1) ℂ ↦ Z (a₁, 0) (b₁, 0))
          (choiMatrix_linearMapTensor (φ p q) (ψ p q) (i₁, p') (j₁, q'))
        simpa [CStarMatrix.choiMatrix_apply] using h1
      rw [hLHS]
      simp_rw [hψ_choi]
      rw [Finset.sum_eq_single p']
      · rw [Finset.sum_eq_single q']
        · rw [hφ_choi p' q']
          simp [e₁]
        · intro q _ hq
          simp [Ne.symm hq]
        · intro hq; exact False.elim (hq (Finset.mem_univ q'))
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [Ne.symm hp]
      · intro hp; exact False.elim (hp (Finset.mem_univ p'))
    have hΦ_cp : IsLinearMapCP (linearMapTensorEmbed d₁ r₁ (Fin k) (Fin 1) Φ) := by
      rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
        hchoi_in, cstarMatrix_nonneg_reindex, CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff]
      exact hM
    have hSΦ_cp := hS.2.1 k 1 hk Nat.one_pos Φ hΦ_cp
    rw [isLinearMapCP_iff_choiMatrix_nonneg,
      ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff] at hSΦ_cp
    have hchoi_out : CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix
          (linearMapTensorEmbed d₂ r₂ (Fin k) (Fin 1) (TensorProduct.map S LinearMap.id Φ))) =
        CStarMatrix.ofMatrix
          ((CStarMatrix.ofMatrix.symm
            (CStarMatrix.blockNonUnitalStarAlgEquiv
              (M.map (flatChoiLift d₁ r₁ d₂ r₂ S)))).submatrix e₂.symm e₂.symm) := by
      ext ⟨⟨i₂, p'⟩, ⟨a₂, u⟩⟩ ⟨⟨j₂, q'⟩, ⟨b₂, v⟩⟩
      rw [Subsingleton.elim u 0, Subsingleton.elim v 0]
      have hLHS :
          CStarMatrix.blockNonUnitalStarAlgEquiv
            (CStarMatrix.choiMatrix
              (linearMapTensorEmbed d₂ r₂ (Fin k) (Fin 1) (TensorProduct.map S LinearMap.id Φ)))
            ((i₂, p'), (a₂, 0)) ((j₂, q'), (b₂, 0)) =
          ∑ p : Fin k, ∑ q : Fin k,
            CStarMatrix.choiMatrix (S (φ p q)) i₂ j₂ a₂ b₂ *
              CStarMatrix.choiMatrix (ψ p q) p' q' 0 0 := by
        simp only [Φ, map_sum, TensorProduct.map_tmul, LinearMap.id_apply,
          linearMapTensorEmbed_tmul, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
          CStarMatrix.choiMatrix_apply, CStarMatrix.sum_apply, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        have h1 := congrArg (fun Z : CStarMatrix (r₂ × Fin 1) (r₂ × Fin 1) ℂ ↦ Z (a₂, 0) (b₂, 0))
          (choiMatrix_linearMapTensor (S (φ p q)) (ψ p q) (i₂, p') (j₂, q'))
        simpa [CStarMatrix.choiMatrix_apply] using h1
      rw [hLHS]
      simp_rw [hψ_choi]
      rw [Finset.sum_eq_single p']
      · rw [Finset.sum_eq_single q']
        · have hS_entry : CStarMatrix.choiMatrix (S (φ p' q')) i₂ j₂ a₂ b₂ =
              flatChoiLift d₁ r₁ d₂ r₂ S (M p' q') (i₂, a₂) (j₂, b₂) := by
            rw [flatChoiLift_apply, ← hφ_choi p' q', choiLift_apply,
              CStarMatrix.blockNonUnitalStarAlgEquiv_apply]
          rw [hS_entry]
          simp [e₂]
        · intro q _ hq
          simp [Ne.symm hq]
        · intro hq; exact False.elim (hq (Finset.mem_univ q'))
      · intro p _ hp
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        simp [Ne.symm hp]
      · intro hp; exact False.elim (hp (Finset.mem_univ p'))
    rw [hchoi_out, cstarMatrix_nonneg_reindex,
      CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff] at hSΦ_cp
    exact hSΦ_cp

/-- If $S$ is a quantum superchannel, its flattened Choi-picture map $\widetilde{S}$ is completely
positive and sends every matrix with $\mathrm{Tr}_{r_1}(C) = I_{d_1}$ to a matrix with
$\mathrm{Tr}_{r_2}(\widetilde{S}(C)) = I_{d_2}$. -/
theorem flatChoiLift_tp_preserving_of_isQuantumSuperchannel
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂]
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : IsQuantumSuperchannel S) :
    IsLinearMapCP (flatChoiLift d₁ r₁ d₂ r₂ S) ∧
      ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
        cstarPartialTraceRight C = 1 →
        cstarPartialTraceRight (flatChoiLift d₁ r₁ d₂ r₂ S C) = 1 := by
  refine ⟨isLinearMapCP_flatChoiLift_of_isQuantumSuperchannel hS, fun C hC ↦ ?_⟩
  rw [isQuantumSuperchannel_iff] at hS
  let φ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ :=
    (CStarMatrix.choiEquiv (n := d₁) (A := CStarMatrix r₁ r₁ ℂ)).symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv.symm C)
  have hchoi : CStarMatrix.choiMatrix φ = CStarMatrix.blockNonUnitalStarAlgEquiv.symm C := by
    rw [← CStarMatrix.choiEquiv_apply, LinearEquiv.apply_symm_apply]
  have htp : QuantumInformation.IsTracePreserving φ := by
    rw [isTracePreserving_iff_choiMatrix, hchoi, ← cstarPartialTraceRight_blockEquiv,
      StarAlgEquiv.apply_symm_apply]
    exact hC
  have hStp := (isTracePreserving_iff_choiMatrix (S φ)).mp (hS.2.2 φ htp)
  rw [flatChoiLift_apply, ← hchoi, choiLift_apply, cstarPartialTraceRight_blockEquiv]
  exact hStp

end FlattenedChoi

/-! ### Partial-Trace Intertwining Map and Hilbert–Schmidt Dual Factorization

Formalizes Chiribella–D'Ariano–Perinotti (2008) Lemma 2 in primal (`main.tex` Eq. `(1)`,
lines 329–333) and Hilbert–Schmidt dual (`main.tex` lines 455–457) forms. -/

section CDP08Lemma2

private lemma isLinearMapCP_kroneckerRight {d r : Type*} [Fintype d] [Fintype r]
    (B : CStarMatrix r r ℂ) (hB : 0 ≤ B) :
    IsLinearMapCP ((cstarKroneckerBilinear d d r r).flip B) := by
  classical
  rw [isLinearMapCP_iff_choiMatrix_nonneg, ← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff,
    CStarMatrix.nonneg_iff_posSemidef]
  have hB_psd : (CStarMatrix.ofMatrix.symm B).PosSemidef :=
    CStarMatrix.nonneg_iff_posSemidef.mp hB
  let v : d × d → ℂ := fun p ↦ if p.1 = p.2 then 1 else 0
  let e : d × (d × r) ≃ (d × d) × r :=
    { toFun := fun ⟨i, ⟨j, a⟩⟩ ↦ ⟨⟨i, j⟩, a⟩
      invFun := fun ⟨⟨i, j⟩, a⟩ ↦ ⟨i, ⟨j, a⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hmat : CStarMatrix.ofMatrix.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv
        (CStarMatrix.choiMatrix ((cstarKroneckerBilinear d d r r).flip B))) =
      ((Matrix.vecMulVec v (star v)) ⊗ₖ (CStarMatrix.ofMatrix.symm B)).submatrix e e := by
    ext ⟨i, ⟨i', a⟩⟩ ⟨j, ⟨j', b⟩⟩
    simp only [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.choiMatrix_apply, LinearMap.flip_apply, cstarKroneckerBilinear_apply,
      cstarKronecker_apply, CStarMatrix.stdBasis_apply, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply, v, e]
    by_cases hi : i = i' <;> by_cases hj : j = j' <;> simp [hi, hj]
  rw [hmat]
  exact ((Matrix.posSemidef_vecMulVec_self_star v).kronecker hB_psd).submatrix e

private lemma isLinearMapCP_cstarPartialTraceRight {d r : Type*} [Fintype d] [Fintype r] :
    IsLinearMapCP (cstarPartialTraceRight :
      CStarMatrix (d × r) (d × r) ℂ →ₗ[ℂ] CStarMatrix d d ℂ) := by
  rw [isLinearMapCP_iff]
  intro k M hM
  let e : (Fin k × d) × r ≃ Fin k × (d × r) :=
    { toFun := fun ⟨⟨p, i⟩, a⟩ ↦ ⟨p, ⟨i, a⟩⟩
      invFun := fun ⟨p, ⟨i, a⟩⟩ ↦ ⟨⟨p, i⟩, a⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let M_big : Matrix ((Fin k × d) × r) ((Fin k × d) × r) ℂ :=
    (CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)).submatrix e e
  have hM_psd : M_big.PosSemidef := by
    have h1 := CStarMatrix.nonneg_iff_posSemidef.mp
      ((CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM)
    exact h1.submatrix e
  have hpt : CStarMatrix.ofMatrix.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv (M.map cstarPartialTraceRight)) =
      Matrix.partialTraceRight M_big := by
    ext ⟨p, i⟩ ⟨q, j⟩
    simp [M_big, e, Matrix.partialTraceRight_apply, cstarPartialTraceRight_apply]
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef,
    hpt]
  exact hM_psd.partialTraceRight

/-- Explicit formula for any linear map $\mathcal{N} : M_{d_1} \to M_{d_2}$ intertwining partial
traces via $\mathrm{Tr}_{r_2}(\widetilde{S}(C)) = \mathcal{N}(\mathrm{Tr}_{r_1} C)$ when $r_1$ is
nonempty: $\mathcal{N}(X) = \frac{1}{|r_1|} \mathrm{Tr}_{r_2}(\widetilde{S}(X \otimes I_{r_1}))$. -/
theorem partialTraceRight_intertwiner_apply_eq
    {d₁ r₁ d₂ r₂ : Type*} [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [Nonempty r₁]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hN : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C))
    (X : CStarMatrix d₁ d₁ ℂ) :
    N X = (Fintype.card r₁ : ℂ)⁻¹ •
      cstarPartialTraceRight (S_tilde (cstarKronecker X (1 : CStarMatrix r₁ r₁ ℂ))) := by
  have hr₁ : (Fintype.card r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 := hN (cstarKronecker X (1 : CStarMatrix r₁ r₁ ℂ))
  rw [cstarPartialTraceRight_cstarKronecker, CStarMatrix.trace_one, map_smul] at h1
  rw [h1, smul_smul, inv_mul_cancel₀ hr₁, one_smul]

/-- Uniqueness of the linear map $\mathcal{N} : M_{d_1} \to M_{d_2}$ satisfying
$\mathrm{Tr}_{r_2}(\widetilde{S}(C)) = \mathcal{N}(\mathrm{Tr}_{r_1} C)$ when $r_1$ is nonempty. -/
theorem partialTraceRight_intertwiner_unique
    {d₁ r₁ d₂ r₂ : Type*} [Fintype r₁] [Fintype r₂] [Nonempty r₁]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    {N₁ N₂ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ}
    (hN₁ : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N₁ (cstarPartialTraceRight C))
    (hN₂ : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N₂ (cstarPartialTraceRight C)) :
    N₁ = N₂ := by
  classical
  ext X i j
  rw [partialTraceRight_intertwiner_apply_eq S_tilde N₁ hN₁ X,
    partialTraceRight_intertwiner_apply_eq S_tilde N₂ hN₂ X]

/-- Any completely positive map $\widetilde{S} : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$
preserving the partial-trace identity condition
$\mathrm{Tr}_{r_1}(C) = I_{d_1} \implies \mathrm{Tr}_{r_2}(\widetilde{S}(C)) = I_{d_2}$ induces a
unital completely positive map $\mathcal{N} : M_{d_1} \to M_{d_2}$ satisfying
$\mathrm{Tr}_{r_2}\widetilde{S}(C) = \mathcal{N}(\mathrm{Tr}_{r_1} C)$ for all $C$. -/
theorem exists_unital_cp_partialTrace_eq
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Nonempty r₁]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (hCP : IsLinearMapCP S_tilde)
    (hTP : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight C = 1 → cstarPartialTraceRight (S_tilde C) = 1) :
    ∃ N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ,
      IsLinearMapCP N ∧ N 1 = 1 ∧
      ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
        cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C) := by
  classical
  have hr₁ : (Fintype.card r₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let maxMix : CStarMatrix r₁ r₁ ℂ :=
    ((Fintype.card r₁ : ℂ)⁻¹) • (1 : CStarMatrix r₁ r₁ ℂ)
  have hmaxMix_nonneg : 0 ≤ maxMix := by
    have h0 : (0 : ℝ) ≤ (Fintype.card r₁ : ℝ)⁻¹ := by positivity
    have heq : maxMix = ((Fintype.card r₁ : ℝ)⁻¹ : ℝ) • (1 : CStarMatrix r₁ r₁ ℂ) := by
      ext a b
      simp [maxMix, Complex.real_smul]
    rw [heq]
    exact smul_nonneg h0 zero_le_one
  let ι₁ : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ :=
    (cstarKroneckerBilinear d₁ d₁ r₁ r₁).flip maxMix
  have hι₁_pt (X : CStarMatrix d₁ d₁ ℂ) : cstarPartialTraceRight (ι₁ X) = X := by
    have hι₁_eq : ι₁ X = cstarKronecker X maxMix := by simp [ι₁]
    rw [hι₁_eq, cstarPartialTraceRight_cstarKronecker, CStarMatrix.trace_smul,
      CStarMatrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hr₁, one_smul]
  let N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ :=
    cstarPartialTraceRight.comp (S_tilde.comp ι₁)
  have hN_cp : IsLinearMapCP N :=
    isLinearMapCP_cstarPartialTraceRight.comp
      (hCP.comp (isLinearMapCP_kroneckerRight maxMix hmaxMix_nonneg))
  have hN_one : N 1 = 1 := hTP (ι₁ 1) (hι₁_pt 1)
  have hzero (Z : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ) (hZ : cstarPartialTraceRight Z = 0) :
      cstarPartialTraceRight (S_tilde Z) = 0 := by
    have h1 : cstarPartialTraceRight (ι₁ 1 + Z) = 1 := by
      rw [map_add, hι₁_pt 1, hZ, add_zero]
    have h2 := hTP (ι₁ 1 + Z) h1
    rw [map_add, map_add] at h2
    change N 1 + cstarPartialTraceRight (S_tilde Z) = 1 at h2
    rw [hN_one] at h2
    exact add_left_cancel (h2.trans (add_zero 1).symm)
  refine ⟨N, hN_cp, hN_one, fun C ↦ ?_⟩
  have hZ : cstarPartialTraceRight (C - ι₁ (cstarPartialTraceRight C)) = 0 := by
    rw [map_sub, hι₁_pt, sub_self]
  have hSZ := hzero _ hZ
  rw [map_sub, map_sub, sub_eq_zero] at hSZ
  exact hSZ

/-- Every quantum superchannel $S : \mathcal{L}(M_{d_1}, M_{r_1}) \to \mathcal{L}(M_{d_2}, M_{r_2})$
with nonempty $r_1$ induces a unital completely positive map $\mathcal{N} : M_{d_1} \to M_{d_2}$
satisfying $\mathrm{Tr}_{r_2}(\widetilde{S}(C)) = \mathcal{N}(\mathrm{Tr}_{r_1} C)$ for all
$C \in M_{d_1 \times r_1}$. -/
theorem exists_unital_cp_partialTrace_eq_of_isQuantumSuperchannel
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁]
    [Fintype d₂] [DecidableEq d₂] [Fintype r₂] [Nonempty r₁]
    {S : (CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix r₁ r₁ ℂ) →ₗ[ℂ]
      (CStarMatrix d₂ d₂ ℂ →ₗ[ℂ] CStarMatrix r₂ r₂ ℂ)}
    (hS : IsQuantumSuperchannel S) :
    ∃ N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ,
      IsLinearMapCP N ∧ N 1 = 1 ∧
      ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
        cstarPartialTraceRight (flatChoiLift d₁ r₁ d₂ r₂ S C) = N (cstarPartialTraceRight C) := by
  have hflat := flatChoiLift_tp_preserving_of_isQuantumSuperchannel hS
  exact exists_unital_cp_partialTrace_eq (flatChoiLift d₁ r₁ d₂ r₂ S) hflat.1 hflat.2

private lemma cstarTrace_star_mul_cstarKronecker_one
    {d r : Type*} [Fintype d] [Fintype r] [DecidableEq r]
    (C : CStarMatrix (d × r) (d × r) ℂ) (ρ : CStarMatrix d d ℂ) :
    CStarMatrix.trace (star C * cstarKronecker ρ (1 : CStarMatrix r r ℂ)) =
      CStarMatrix.trace (star (cstarPartialTraceRight C) * ρ) := by
  let Cm : Matrix (d × r) (d × r) ℂ := CStarMatrix.ofMatrix.symm C
  let ρm : Matrix d d ℂ := CStarMatrix.ofMatrix.symm ρ
  have hL : CStarMatrix.trace (star C * cstarKronecker ρ (1 : CStarMatrix r r ℂ)) =
      ∑ i : d, ∑ k : r, ∑ j : d, star (Cm (j, k) (i, k)) * ρm j i := by
    rw [cstarTrace_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [CStarMatrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp [Cm, ρm, CStarMatrix.star_apply, cstarKronecker_apply]
    · intro l _ hlk
      simp [cstarKronecker_apply, hlk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hR : CStarMatrix.trace (star (cstarPartialTraceRight C) * ρ) =
      ∑ i : d, ∑ k : r, ∑ j : d, star (Cm (j, k) (i, k)) * ρm j i := by
    rw [cstarTrace_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [CStarMatrix.mul_apply]
    simp only [CStarMatrix.star_apply, cstarPartialTraceRight_apply, star_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    rfl
  exact hL.trans hR.symm

/-- Under the partial-trace intertwining identity
$\mathrm{Tr}_{r_2}\widetilde{S}(C) = \mathcal{N}(\mathrm{Tr}_{r_1} C)$, the Hilbert–Schmidt dual
$\widetilde{S}^*$ satisfies $\widetilde{S}^*(\rho \otimes I_{r_2}) =
\mathcal{N}^*(\rho) \otimes I_{r_1}$ for all $\rho \in M_{d_2}$. -/
theorem hsAdjoint_kronecker_one_eq
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype r₁] [DecidableEq r₁]
    [Fintype d₂] [Fintype r₂] [DecidableEq r₂]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hN : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C))
    (ρ : CStarMatrix d₂ d₂ ℂ) :
    hsAdjoint S_tilde (cstarKronecker ρ (1 : CStarMatrix r₂ r₂ ℂ)) =
      cstarKronecker (hsAdjoint N ρ) (1 : CStarMatrix r₁ r₁ ℂ) := by
  ext p q
  have h1 := cstarTrace_star_mul_hsAdjoint S_tilde (CStarMatrix.stdBasis p q)
    (cstarKronecker ρ (1 : CStarMatrix r₂ r₂ ℂ))
  rw [trace_star_stdBasis_mul] at h1
  rw [h1, cstarTrace_star_mul_cstarKronecker_one, hN,
    ← cstarTrace_star_mul_hsAdjoint N (cstarPartialTraceRight (CStarMatrix.stdBasis p q)) ρ,
    ← cstarTrace_star_mul_cstarKronecker_one (CStarMatrix.stdBasis p q) (hsAdjoint N ρ),
    trace_star_stdBasis_mul]

/-- If $\mathcal{N} : M_{d_1} \to M_{d_2}$ is unital and completely positive, its Hilbert–Schmidt
dual $\mathcal{N}^* : M_{d_2} \to M_{d_1}$ is a CPTP quantum channel. -/
theorem isCPTP_hsAdjoint_of_unital_cp
    {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hCP : IsLinearMapCP N) (h1 : N 1 = 1) :
    IsCPTP (hsAdjoint N) := by
  rw [isCPTP_iff]
  refine ⟨(isLinearMapCP_hsAdjoint_iff N).mpr hCP, ?_⟩
  rw [isTracePreserving_iff_hsAdjoint_one, hsAdjoint_hsAdjoint]
  exact h1

end CDP08Lemma2

/-! ### Double Partial Trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ -/

section SuperchannelPreChoi

/-- The double partial trace $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_\Phi \in M_{d_1 \times d_2}$
of the Choi matrix of a superchannel map
$\Phi : M_{d_1 \times r_1} \to M_{d_2 \times r_2}$. -/
def superchannelPreChoi {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (Φ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  Matrix.of fun p q ↦
    ∑ k₁ : r₁, ∑ k₂ : r₂,
      Φ (CStarMatrix.stdBasis (p.1, k₁) (q.1, k₁)) (p.2, k₂) (q.2, k₂)

theorem superchannelPreChoi_def {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (Φ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    superchannelPreChoi Φ =
      Matrix.of fun p q ↦
        ∑ k₁ : r₁, ∑ k₂ : r₂,
          Φ (CStarMatrix.stdBasis (p.1, k₁) (q.1, k₁)) (p.2, k₂) (q.2, k₂) := by rfl

@[simp, grind =]
theorem superchannelPreChoi_apply {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (Φ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (p q : d₁ × d₂) :
    superchannelPreChoi Φ p q =
      ∑ k₁ : r₁, ∑ k₂ : r₂,
        Φ (CStarMatrix.stdBasis (p.1, k₁) (q.1, k₁)) (p.2, k₂) (q.2, k₂) := by rfl

@[simp]
theorem superchannelPreChoi_zero {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] :
    superchannelPreChoi
      (0 : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ] CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) = 0 := by
  ext p q; simp

@[simp]
theorem superchannelPreChoi_add {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (Φ Ψ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    superchannelPreChoi (Φ + Ψ) = superchannelPreChoi Φ + superchannelPreChoi Ψ := by
  ext p q
  simp [Finset.sum_add_distrib]

@[simp]
theorem superchannelPreChoi_smul {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (c : ℂ)
    (Φ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    superchannelPreChoi (c • Φ) = c • superchannelPreChoi Φ := by
  ext p q
  simp [Finset.mul_sum]

@[simp]
theorem superchannelPreChoi_real_smul {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (t : ℝ)
    (Φ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    superchannelPreChoi (t • Φ) = t • superchannelPreChoi Φ := by
  ext p q
  simp [Complex.real_smul, Finset.mul_sum]

/-- Entrywise identity relating $\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_{\widetilde{S}}$ to the
partial-trace intertwiner $\mathcal{N}$: the $(p, q)$-entry equals
$|r_1| \cdot \mathcal{N}(E_{p_1, q_1})_{p_2, q_2}$. -/
theorem superchannelPreChoi_eq_of_partialTraceRight_eq
    {d₁ r₁ d₂ r₂ : Type*} [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂]
    (S_tilde : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ)
    (N : CStarMatrix d₁ d₁ ℂ →ₗ[ℂ] CStarMatrix d₂ d₂ ℂ)
    (hN : ∀ C : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ,
      cstarPartialTraceRight (S_tilde C) = N (cstarPartialTraceRight C))
    (p q : d₁ × d₂) :
    superchannelPreChoi S_tilde p q =
      (Fintype.card r₁ : ℂ) * N (CStarMatrix.stdBasis p.1 q.1) p.2 q.2 := by
  have hkron : ∑ k₁ : r₁, CStarMatrix.stdBasis (p.1, k₁) (q.1, k₁) =
      cstarKronecker (CStarMatrix.stdBasis p.1 q.1) (1 : CStarMatrix r₁ r₁ ℂ) := by
    ext ⟨i₁, a₁⟩ ⟨j₁, b₁⟩
    simp only [CStarMatrix.sum_apply, CStarMatrix.stdBasis_apply, cstarKronecker_apply,
      CStarMatrix.one_apply, Prod.mk.injEq]
    by_cases hab : a₁ = b₁
    · subst hab
      rw [Finset.sum_eq_single a₁]
      · by_cases hi : p.1 = i₁ <;> by_cases hj : q.1 = j₁ <;> simp [hi, hj]
      · intro k _ hk; simp [hk]
      · intro ha; exact False.elim (ha (Finset.mem_univ a₁))
    · simp only [hab, ite_false, mul_zero]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : ¬ ((p.1 = i₁ ∧ k = a₁) ∧ q.1 = j₁ ∧ k = b₁) :=
        fun ⟨⟨_, h1⟩, _, h2⟩ ↦ hab (h1.symm.trans h2)
      simp [hne]
  have hsum : superchannelPreChoi S_tilde p q =
      cstarPartialTraceRight
        (S_tilde (cstarKronecker (CStarMatrix.stdBasis p.1 q.1) (1 : CStarMatrix r₁ r₁ ℂ)))
        p.2 q.2 := by
    rw [← hkron, map_sum, map_sum, CStarMatrix.sum_apply, superchannelPreChoi_apply]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [cstarPartialTraceRight_apply]
  rw [hsum, hN, cstarPartialTraceRight_cstarKronecker, CStarMatrix.trace_one, map_smul,
    CStarMatrix.smul_apply, smul_eq_mul]

/-- The auxiliary dimension $e = \mathrm{rank}(\mathrm{Tr}_{r_1}\mathrm{Tr}_{r_2} C_\Phi)$ is at
most $|d_1| \cdot |d_2|$. -/
theorem rank_superchannelPreChoi_le_card_mul
    {d₁ r₁ d₂ r₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype r₁] [DecidableEq r₁] [Fintype d₂] [Fintype r₂]
    (Φ : CStarMatrix (d₁ × r₁) (d₁ × r₁) ℂ →ₗ[ℂ]
      CStarMatrix (d₂ × r₂) (d₂ × r₂) ℂ) :
    (superchannelPreChoi Φ).rank ≤ Fintype.card d₁ * Fintype.card d₂ := by
  classical
  calc (superchannelPreChoi Φ).rank
      ≤ Fintype.card (d₁ × d₂) := Matrix.rank_le_card_width (superchannelPreChoi Φ)
    _ = Fintype.card d₁ * Fintype.card d₂ := Fintype.card_prod d₁ d₂

end SuperchannelPreChoi

end Papers.arxiv_2210_00370
