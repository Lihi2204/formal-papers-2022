module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00170.BisectionFrame

import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Trace
import Papers.arxiv_2205_00170.WeylMUBs

/-!
# Dual Bisection Frame, Tomographic Reconstruction, and Realizability

Formalization of Section 4.3 (part 1, continued) of Ciaglia, Di Cosmo, Ibort, and Marmo
(`arXiv:2205.00170v1`, lines 520–566 and 637–641), together with explicit counterexamples and
repaired theorems for Errata 3 and 6:

1. **Pseudoinverse, dual frame, repaired reconstruction & Erratum 3**:
   we construct the Moore–Penrose pseudoinverse `bisectionFramePinv Ω`, dual bisection vectors
   `permDualChi Ω σ` and `bisectionDualChi Ω b`, and the Radon transform `radonMap φ b`, prove
   repaired tomographic reconstruction, and refute the paper's formula for `S` and `ω(A_f)`.
2. **Eigenbasis tomogram PMF, repaired realizability & Erratum 6**:
   we express `radonMap φ b` via eigenbases of `permUnitary (pairGroupoidBisectionEquiv Ω b)`,
   prove `eigenbasisTomogram` defines a probability distribution for states, refute both the
   unnormalized and normalized positive-definite realizability claims, and prove the repaired
   realizability characterization `tomogram_realizable_iff`.

## Main declarations

* `Papers.arxiv_2205_00170.bisectionFramePinv`,
  `Papers.arxiv_2205_00170.permDualChi`, `Papers.arxiv_2205_00170.bisectionDualChi`,
  `Papers.arxiv_2205_00170.radonMap`, `Papers.arxiv_2205_00170.radon_reconstruction_eq`,
  `Papers.arxiv_2205_00170.exists_frameOp_ne_paperFormula`,
  `Papers.arxiv_2205_00170.exists_reconstruction_ne_normalFunctional`.
* `Papers.arxiv_2205_00170.eigenbasisTomogram`,
  `Papers.arxiv_2205_00170.eigenbasisTomogram_isProbability`,
  `Papers.arxiv_2205_00170.exists_paperTomogramReconstruction_trace_ne_one`,
  `Papers.arxiv_2205_00170.exists_normalizedTomogramReconstruction_posDef_unrealizable`,
  `Papers.arxiv_2205_00170.tomogram_realizable_iff`.

## Source correspondence

* Source: `Tomography_koopman_revision_submitted.tex`,
  Section 4.3 (*Spin Tomography and frames on `𝒢(Ω)`*, lines 520–566 and 637–641).
-/

public section

open CategoryTheory
open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2205_00170

/-! ### 4. Pseudoinverse, Dual Frame, Repaired Reconstruction & Erratum 3 -/

section DualFrameAndReconstruction

/-- Moore–Penrose pseudoinverse `S⁺ = blockProj00 Ω + (Fintype.card Ω - 1) • blockProj11 Ω`
of the bisection frame operator on `L2PairGroupoid Ω`. -/
noncomputable def bisectionFramePinv (Ω : Type*) [Fintype Ω] :
    L2PairGroupoid Ω →L[ℂ] L2PairGroupoid Ω :=
  blockProj00 Ω + (((Fintype.card Ω : ℕ) - 1 : ℝ) : ℂ) • blockProj11 Ω

/-- Definitional equation for `bisectionFramePinv`. -/
theorem bisectionFramePinv_def (Ω : Type*) [Fintype Ω] :
    bisectionFramePinv Ω =
      blockProj00 Ω + (((Fintype.card Ω : ℕ) - 1 : ℝ) : ℂ) • blockProj11 Ω := by rfl

/-- Evaluation of `bisectionFramePinv Ω` on `ψ`. -/
@[simp, grind =]
theorem bisectionFramePinv_apply (Ω : Type*) [Fintype Ω] (ψ : L2PairGroupoid Ω) :
    bisectionFramePinv Ω ψ =
      blockProj00 Ω ψ + (((Fintype.card Ω : ℕ) - 1 : ℝ) : ℂ) • blockProj11 Ω ψ := by rfl

/-- `bisectionFramePinv Ω` is self-adjoint. -/
theorem isSelfAdjoint_bisectionFramePinv (Ω : Type*) [Fintype Ω] :
    IsSelfAdjoint (bisectionFramePinv Ω) := by
  rw [IsSelfAdjoint, bisectionFramePinv_def, star_add, star_smul,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
    blockProj00_adjoint, blockProj11_adjoint]
  simp

@[simp]
private lemma bisectionFramePinv_adjoint (Ω : Type*) [Fintype Ω] :
    (bisectionFramePinv Ω).adjoint = bisectionFramePinv Ω :=
  (isSelfAdjoint_bisectionFramePinv Ω).adjoint_eq

/-- Canonical dual vector `χ^σ = S⁺ χ_σ` associated to a permutation `σ : Equiv.Perm Ω`. -/
noncomputable def permDualChi (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    L2PairGroupoid Ω :=
  bisectionFramePinv Ω (permChi σ)

/-- Definitional equation for `permDualChi`. -/
theorem permDualChi_def (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    permDualChi Ω σ = bisectionFramePinv Ω (permChi σ) := by rfl

/-- Expansion of `permDualChi Ω σ` in terms of `permChi σ` and `avgProj Ω`. -/
theorem permDualChi_apply (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    permDualChi Ω σ =
      (((Fintype.card Ω : ℝ) - 1 : ℝ) : ℂ) • permChi σ -
        (((Fintype.card Ω : ℝ) - 2 : ℝ) : ℂ) •
          ofFunL2 (fun p : Ω × Ω ↦ avgProj Ω p.1 p.2) := by
  have h00 : blockProj00 Ω (permChi σ) = ofFunL2 (fun p : Ω × Ω ↦ avgProj Ω p.1 p.2) := by
    apply toMatrix_injective
    rw [toMatrix_blockProj00, toMatrix_permChi, avgProj_mul_permMatrix, avgProj_mul_self]
    ext j k; simp
  have h01 : blockProj01 Ω (permChi σ) = 0 :=
    ((mem_balancedSubspace_iff_blockProj_eq_zero (permChi σ)).mp
      (permChi_mem_balancedSubspace σ)).1
  have h10 : blockProj10 Ω (permChi σ) = 0 :=
    ((mem_balancedSubspace_iff_blockProj_eq_zero (permChi σ)).mp
      (permChi_mem_balancedSubspace σ)).2
  have h11 : blockProj11 Ω (permChi σ) =
      permChi σ - ofFunL2 (fun p : Ω × Ω ↦ avgProj Ω p.1 p.2) := by
    have hsum : permChi σ =
        blockProj00 Ω (permChi σ) + blockProj01 Ω (permChi σ) +
          blockProj10 Ω (permChi σ) + blockProj11 Ω (permChi σ) :=
      (DFunLike.congr_fun (blockProj_sum_eq_one Ω) (permChi σ)).symm
    rw [h00, h01, h10] at hsum
    calc blockProj11 Ω (permChi σ)
        = (ofFunL2 (fun p : Ω × Ω ↦ avgProj Ω p.1 p.2) + 0 + 0 + blockProj11 Ω (permChi σ)) -
            ofFunL2 (fun p : Ω × Ω ↦ avgProj Ω p.1 p.2) := by abel
      _ = permChi σ - ofFunL2 (fun p : Ω × Ω ↦ avgProj Ω p.1 p.2) := by rw [← hsum]
  rw [permDualChi_def, bisectionFramePinv_apply, h00, h11]
  ext ⟨k, j⟩
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Canonical dual vector `χ^b = S⁺ χ_b` associated to a bisection
`b : GroupoidBisection (Codiscrete Ω)`. -/
noncomputable def bisectionDualChi (Ω : Type*) [Fintype Ω]
    (b : GroupoidBisection (Codiscrete Ω)) : L2PairGroupoid Ω :=
  bisectionFramePinv Ω (bisectionChi b)

/-- Definitional equation for `bisectionDualChi`. -/
theorem bisectionDualChi_def (Ω : Type*) [Fintype Ω]
    (b : GroupoidBisection (Codiscrete Ω)) :
    bisectionDualChi Ω b = bisectionFramePinv Ω (bisectionChi b) := by rfl

/-- `bisectionDualChi Ω b` equals `permDualChi Ω (pairGroupoidBisectionEquiv Ω b)`. -/
theorem bisectionDualChi_eq_permDualChi (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (b : GroupoidBisection (Codiscrete Ω)) :
    bisectionDualChi Ω b = permDualChi Ω (pairGroupoidBisectionEquiv Ω b) := by
  rw [bisectionDualChi_def, bisectionChi_eq_permChi, permDualChi_def]

/-- `bisectionDualChi Ω` applied to `(pairGroupoidBisectionEquiv Ω).symm σ` equals
`permDualChi Ω σ`. -/
@[simp]
theorem bisectionDualChi_symm (Ω : Type*) [Fintype Ω] [DecidableEq Ω] (σ : Equiv.Perm Ω) :
    bisectionDualChi Ω ((pairGroupoidBisectionEquiv Ω).symm σ) = permDualChi Ω σ := by
  rw [bisectionDualChi_eq_permDualChi, (pairGroupoidBisectionEquiv Ω).apply_symm_apply]

/-- Discrete Radon transform `F_φ(b) = (Fintype.card Ω)⁻¹ ⟪φ, χ_b⟫_ℂ` on `L2PairGroupoid Ω`. -/
noncomputable def radonMap {Ω : Type*} [Fintype Ω]
    (φ : L2PairGroupoid Ω) (b : GroupoidBisection (Codiscrete Ω)) : ℂ :=
  ((Fintype.card Ω : ℂ)⁻¹) * ⟪φ, bisectionChi b⟫_ℂ

/-- Definitional equation for `radonMap`. -/
theorem radonMap_def {Ω : Type*} [Fintype Ω]
    (φ : L2PairGroupoid Ω) (b : GroupoidBisection (Codiscrete Ω)) :
    radonMap φ b = ((Fintype.card Ω : ℂ)⁻¹) * ⟪φ, bisectionChi b⟫_ℂ := by rfl

/-- Evaluation of `radonMap φ b`. -/
@[simp, grind =]
theorem radonMap_apply {Ω : Type*} [Fintype Ω]
    (φ : L2PairGroupoid Ω) (b : GroupoidBisection (Codiscrete Ω)) :
    radonMap φ b = ((Fintype.card Ω : ℂ)⁻¹) * ⟪φ, bisectionChi b⟫_ℂ := by rfl

private lemma card_sub_one_ne_zero {Ω : Type*} [Fintype Ω] (hΩ : 2 ≤ Fintype.card Ω) :
    ((Fintype.card Ω : ℂ) - 1) ≠ 0 :=
  sub_ne_zero.mpr (by exact_mod_cast (by omega : Fintype.card Ω ≠ 1))

/-- Pseudoinverse identity `bisectionFramePinv Ω ∘L bisectionFrameOp G =
blockProj00 Ω + blockProj11 Ω`. -/
theorem bisectionFramePinv_comp_bisectionFrameOp {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    bisectionFramePinv Ω ∘L bisectionFrameOp G = blockProj00 Ω + blockProj11 Ω := by
  rw [bisectionFramePinv_def, bisectionFrameOp_eq G hΩ]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
    blockProj00_comp_self, blockProj00_comp_blockProj11, blockProj11_comp_blockProj00,
    blockProj11_comp_self, smul_zero, add_zero, zero_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card Ω)]
  rw [inv_mul_cancel₀ (card_sub_one_ne_zero hΩ), one_smul]

/-- Commuted pseudoinverse identity `bisectionFrameOp G ∘L bisectionFramePinv Ω =
blockProj00 Ω + blockProj11 Ω`. -/
theorem bisectionFrameOp_comp_bisectionFramePinv {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) :
    bisectionFrameOp G ∘L bisectionFramePinv Ω = blockProj00 Ω + blockProj11 Ω := by
  rw [bisectionFramePinv_def, bisectionFrameOp_eq G hΩ]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
    blockProj00_comp_self, blockProj00_comp_blockProj11, blockProj11_comp_blockProj00,
    blockProj11_comp_self, smul_zero, add_zero, zero_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ Fintype.card Ω)]
  rw [mul_inv_cancel₀ (card_sub_one_ne_zero hΩ), one_smul]

/-- Repaired Radon reconstruction formula: for any `2`-pretransitive subgroup
`G ≤ Equiv.Perm Ω`, averaging `radonMap φ b_g * ⟪permDualChi Ω g, f⟫_ℂ` over `g ∈ G`
recovers `(Fintype.card Ω)⁻¹ ⟪(blockProj00 Ω + blockProj11 Ω) φ, f⟫_ℂ`. -/
theorem radon_reconstruction_eq {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) (φ f : L2PairGroupoid Ω) :
    ((Fintype.card G : ℂ)⁻¹) *
        ∑ g : G, radonMap φ ((pairGroupoidBisectionEquiv Ω).symm g.1) *
          ⟪permDualChi Ω g.1, f⟫_ℂ =
      ((Fintype.card Ω : ℂ)⁻¹) * ⟪(blockProj00 Ω + blockProj11 Ω) φ, f⟫_ℂ := by
  have hterm : ∀ g : G,
      radonMap φ ((pairGroupoidBisectionEquiv Ω).symm g.1) * ⟪permDualChi Ω g.1, f⟫_ℂ =
        ((Fintype.card Ω : ℂ)⁻¹) *
          (⟪permChi g.1, bisectionFramePinv Ω f⟫_ℂ * ⟪φ, permChi g.1⟫_ℂ) := fun g ↦ by
    rw [radonMap_apply, bisectionChi_symm, permDualChi_def,
      ← ContinuousLinearMap.adjoint_inner_right, bisectionFramePinv_adjoint]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_left_comm]
  congr 1
  have hframe :
      ((Fintype.card G : ℂ)⁻¹) *
          ∑ g : G, ⟪permChi g.1, bisectionFramePinv Ω f⟫_ℂ * ⟪φ, permChi g.1⟫_ℂ =
        ⟪φ, (bisectionFrameOp G ∘L bisectionFramePinv Ω) f⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, bisectionFrameOp_apply, inner_smul_right, inner_sum]
    exact congrArg _ (Finset.sum_congr rfl fun g _ ↦ (inner_smul_right _ _ _).symm)
  rw [hframe, bisectionFrameOp_comp_bisectionFramePinv G hΩ, add_apply, inner_add_right,
    ← ContinuousLinearMap.adjoint_inner_left, blockProj00_adjoint,
    ← ContinuousLinearMap.adjoint_inner_left, blockProj11_adjoint, ← inner_add_left, add_apply]

/-- On `balancedSubspace Ω` (when either `φ` or `f` lies in `balancedSubspace Ω`), Radon
reconstruction recovers `normalFunctional φ (PairGroupoidAlgebra.ofFun f)`. -/
theorem radon_reconstruction_eq_of_mem_balanced {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (G : Subgroup (Equiv.Perm Ω)) [Fintype G] [MulAction.IsMultiplyPretransitive G Ω 2]
    (hΩ : 2 ≤ Fintype.card Ω) {φ f : L2PairGroupoid Ω}
    (hmem : φ ∈ balancedSubspace Ω ∨ f ∈ balancedSubspace Ω) :
    ((Fintype.card G : ℂ)⁻¹) *
        ∑ g : G, radonMap φ ((pairGroupoidBisectionEquiv Ω).symm g.1) *
          ⟪permDualChi Ω g.1, f⟫_ℂ =
      normalFunctional φ (PairGroupoidAlgebra.ofFun f) := by
  rw [radon_reconstruction_eq G hΩ φ f, normalFunctional_eq_inner]
  have hφ_l2 : ofFunL2 (φ : Ω × Ω → ℂ) = φ := by ext p; simp
  have hf_l2 : ofFunL2 (PairGroupoidAlgebra.ofFun (f : Ω × Ω → ℂ)) = f := by ext p; simp
  rw [hφ_l2, hf_l2]
  congr 1
  rcases hmem with hφ | hf
  · rw [(mem_balancedSubspace_iff φ).mp hφ]
  · rw [add_apply, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right, blockProj00_adjoint,
      ← ContinuousLinearMap.adjoint_inner_right, blockProj11_adjoint, ← inner_add_right,
      ← add_apply, (mem_balancedSubspace_iff f).mp hf]

/-- Erratum 3 (part 1): on `Ω = Fin 3`, the bisection frame operator `bisectionFrameOp ⊤`
does not equal the paper's formula `(2 : ℂ)⁻¹ • (1 + blockProj00 (Fin 3))`. -/
theorem exists_frameOp_ne_paperFormula :
    bisectionFrameOp (⊤ : Subgroup (Equiv.Perm (Fin 3))) ≠
      ((2 : ℂ)⁻¹) • (1 + blockProj00 (Fin 3)) := by
  classical
  intro heq
  let ψ₀ : L2PairGroupoid (Fin 3) :=
    ofFunL2 fun p : Fin 3 × Fin 3 ↦ if p.1 = 0 then 1 else if p.1 = 1 then -1 else 0
  have heval := congrArg (fun T : L2PairGroupoid (Fin 3) →L[ℂ] L2PairGroupoid (Fin 3) ↦
    T ψ₀ (0, 0)) heq
  have horth : ∀ σ : Equiv.Perm (Fin 3), ⟪permChi σ, ψ₀⟫_ℂ = 0 := fun σ ↦ by
    rw [inner_permChi_left_eq_sum]
    simp only [ψ₀, ofFunL2_apply]
    rw [Equiv.sum_comp σ fun k : Fin 3 ↦ if k = 0 then (1 : ℂ) else if k = 1 then -1 else 0,
      Fin.sum_univ_three]
    norm_num
  have hL : bisectionFrameOp (⊤ : Subgroup (Equiv.Perm (Fin 3))) ψ₀ (0, 0) = 0 := by
    rw [bisectionFrameOp_apply]; simp [horth]
  have h00 : blockProj00 (Fin 3) ψ₀ (0, 0) = 0 := by
    rw [blockProj00_apply]; simp only [ψ₀, ofFunL2_apply, Fin.sum_univ_three]; norm_num
  have hR : (((2 : ℂ)⁻¹) • (1 + blockProj00 (Fin 3))) ψ₀ (0, 0) = (1 / 2 : ℂ) := by
    simp only [smul_apply, add_apply, one_apply_eq_self, PiLp.smul_apply, PiLp.add_apply,
      smul_eq_mul, h00, ψ₀, ofFunL2_apply, ↓reduceIte]
    norm_num
  rw [hL, hR] at heval
  norm_num at heval

/-- Erratum 3 (part 2): on `Ω = Fin 3`, for `φ = f = δ_{(0, 0)}`, `normalFunctional φ
(PairGroupoidAlgebra.ofFun f) = 1 / 3` whereas the bisection Radon reconstruction yields
`5 / 27 ≠ 1 / 3`. -/
theorem exists_reconstruction_ne_normalFunctional :
    let φ : L2PairGroupoid (Fin 3) :=
      ofFunL2 fun p : Fin 3 × Fin 3 ↦ if p = (0, 0) then 1 else 0
    normalFunctional φ (PairGroupoidAlgebra.ofFun φ) = 1 / 3 ∧
      ((6 : ℂ)⁻¹) * ∑ b : GroupoidBisection (Codiscrete (Fin 3)),
        radonMap φ b * ⟪bisectionDualChi (Fin 3) b, φ⟫_ℂ = 5 / 27 ∧
      (5 / 27 : ℂ) ≠ 1 / 3 := by
  classical
  intro φ
  have hnorm : normalFunctional φ (PairGroupoidAlgebra.ofFun φ) = 1 / 3 := by
    rw [normalFunctional_eq_sum]
    simp only [Fintype.card_fin, PairGroupoidAlgebra.ofFun_apply, φ, ofFunL2_apply]
    rw [Finset.sum_eq_single (0 : Fin 3) (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single (0 : Fin 3) (fun k _ hk ↦ by simp [hk])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    norm_num
  have hrec :
      ((6 : ℂ)⁻¹) * ∑ b : GroupoidBisection (Codiscrete (Fin 3)),
        radonMap φ b * ⟪bisectionDualChi (Fin 3) b, φ⟫_ℂ = 5 / 27 := by
    have hreindex :
        (∑ b : GroupoidBisection (Codiscrete (Fin 3)),
          radonMap φ b * ⟪bisectionDualChi (Fin 3) b, φ⟫_ℂ) =
          ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))),
            radonMap φ ((pairGroupoidBisectionEquiv (Fin 3)).symm g.1) *
              ⟪permDualChi (Fin 3) g.1, φ⟫_ℂ := by
      rw [Fintype.sum_equiv (pairGroupoidBisectionEquiv (Fin 3)).toEquiv
        (fun b ↦ radonMap φ b * ⟪bisectionDualChi (Fin 3) b, φ⟫_ℂ)
        (fun σ ↦ radonMap φ ((pairGroupoidBisectionEquiv (Fin 3)).symm σ) *
          ⟪permDualChi (Fin 3) σ, φ⟫_ℂ)
        (fun b ↦ by
          rw [bisectionDualChi_eq_permDualChi]
          change radonMap φ b * ⟪permDualChi (Fin 3) (pairGroupoidBisectionEquiv (Fin 3) b), φ⟫_ℂ =
            radonMap φ ((pairGroupoidBisectionEquiv (Fin 3)).symm
              (pairGroupoidBisectionEquiv (Fin 3) b)) *
              ⟪permDualChi (Fin 3) (pairGroupoidBisectionEquiv (Fin 3) b), φ⟫_ℂ
          rw [(pairGroupoidBisectionEquiv (Fin 3)).symm_apply_apply b])]
      exact (Fintype.sum_equiv (Subgroup.topEquiv (G := Equiv.Perm (Fin 3))).toEquiv
        (fun g ↦ radonMap φ ((pairGroupoidBisectionEquiv (Fin 3)).symm g.1) *
          ⟪permDualChi (Fin 3) g.1, φ⟫_ℂ)
        (fun σ ↦ radonMap φ ((pairGroupoidBisectionEquiv (Fin 3)).symm σ) *
          ⟪permDualChi (Fin 3) σ, φ⟫_ℂ)
        (fun _ ↦ rfl)).symm
    have hcardG : (Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) : ℂ) = 6 := by
      have h : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
        rw [Fintype.card_congr (Subgroup.topEquiv (G := Equiv.Perm (Fin 3))).toEquiv,
          Fintype.card_perm, Fintype.card_fin]
        decide
      exact_mod_cast h
    rw [hreindex, ← hcardG,
      radon_reconstruction_eq (⊤ : Subgroup (Equiv.Perm (Fin 3)))
        (by simp : 2 ≤ Fintype.card (Fin 3)) φ φ]
    have hinner : ⟪(blockProj00 (Fin 3) + blockProj11 (Fin 3)) φ, φ⟫_ℂ = 5 / 9 := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (0 : Fin 3)
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [φ, ha])
        (fun h ↦ absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (0 : Fin 3)
        (fun b _ hb ↦ by simp [φ, hb])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [add_apply, PiLp.add_apply, RCLike.inner_apply, starRingEnd_apply,
        φ, ofFunL2_apply, ↓reduceIte]
      rw [blockProj00_apply, blockProj11_apply]
      simp only [Fintype.card_fin, ofFunL2_apply, ↓reduceIte, Fin.sum_univ_three]
      norm_num
    rw [hinner]; norm_num
  exact ⟨hnorm, hrec, by norm_num⟩

end DualFrameAndReconstruction

/-! ### 5. Eigenbasis Tomogram PMF, Repaired Realizability & Erratum 6 -/

section EigenbasisTomogramsAndRealizability

/-- Trace formula for `radonMap φ b`:
`radonMap φ b = (Fintype.card Ω)⁻¹ Tr((toMatrix φ)ᴴ * permMatrix (pairGroupoidBisectionEquiv Ω b))`.
-/
theorem radonMap_eq_trace_conjTranspose {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (φ : L2PairGroupoid Ω) (b : GroupoidBisection (Codiscrete Ω)) :
    radonMap φ b =
      ((Fintype.card Ω : ℂ)⁻¹) *
        ((toMatrix φ)ᴴ * permMatrix (pairGroupoidBisectionEquiv Ω b)).trace := by
  rw [radonMap_apply, bisectionChi_eq_permChi, inner_permChi_right]

/-- Trace formula for `radonMap φ b` when `toMatrix φ` is Hermitian:
`radonMap φ b = (Fintype.card Ω)⁻¹ Tr(toMatrix φ * permMatrix (pairGroupoidBisectionEquiv Ω b))`.
-/
theorem radonMap_eq_trace_of_isHermitian {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {φ : L2PairGroupoid Ω} (hφ : (toMatrix φ).IsHermitian)
    (b : GroupoidBisection (Codiscrete Ω)) :
    radonMap φ b =
      ((Fintype.card Ω : ℂ)⁻¹) *
        (toMatrix φ * permMatrix (pairGroupoidBisectionEquiv Ω b)).trace := by
  rw [radonMap_eq_trace_conjTranspose, hφ.eq]

/-- Eigenbasis expansion of `radonMap φ b`: if `toMatrix φ` is Hermitian and `e` is an
orthonormal basis of eigenvectors of `permUnitary (pairGroupoidBisectionEquiv Ω b)` with
eigenvalues `μ`, then
`radonMap φ b = (card Ω)⁻¹ ∑ m, μ m * ⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ`.
-/
theorem radonMap_eq_sum_eigenbasis {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {φ : L2PairGroupoid Ω} (hφ : (toMatrix φ).IsHermitian)
    (b : GroupoidBisection (Codiscrete Ω))
    (e : OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω)) (μ : Ω → ℂ)
    (he : ∀ m : Ω, permUnitary (pairGroupoidBisectionEquiv Ω b) (e m) = μ m • e m) :
    radonMap φ b =
      ((Fintype.card Ω : ℂ)⁻¹) *
        ∑ m : Ω, μ m * ⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ := by
  rw [radonMap_eq_trace_of_isHermitian hφ b]
  congr 1
  let σ := pairGroupoidBisectionEquiv Ω b
  have hcomp :
      (toMatrix φ).toEuclideanLin ∘ₗ (permMatrix σ).toEuclideanLin =
        (toMatrix φ * permMatrix σ).toEuclideanLin := by
    ext x
    simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have htr :
      (toMatrix φ * permMatrix σ).trace =
        LinearMap.trace ℂ (EuclideanSpace ℂ Ω)
          ((toMatrix φ).toEuclideanLin ∘ₗ (permMatrix σ).toEuclideanLin) := by
    rw [hcomp, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq (toMatrix φ * permMatrix σ) (EuclideanSpace.basisFun Ω ℂ).toBasis]
  rw [htr, LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [LinearMap.comp_apply, toEuclideanLin_permMatrix, he m, map_smul, inner_smul_right]

/-- Born-rule eigenbasis tomogram `p_m = (Fintype.card Ω)⁻¹ Re ⟪e m, Φ e m⟫_ℂ` associated to
a kernel `φ : L2PairGroupoid Ω` and orthonormal basis `e`. -/
noncomputable def eigenbasisTomogram (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (φ : L2PairGroupoid Ω)
    (e : OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω)) (m : Ω) : ℝ :=
  ((Fintype.card Ω : ℝ)⁻¹) * (⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ).re

/-- Definitional equation for `eigenbasisTomogram`. -/
theorem eigenbasisTomogram_def (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (φ : L2PairGroupoid Ω)
    (e : OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω)) :
    eigenbasisTomogram Ω φ e =
      fun m ↦ ((Fintype.card Ω : ℝ)⁻¹) * (⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ).re := by rfl

/-- Evaluation of `eigenbasisTomogram Ω φ e` at `m : Ω`. -/
@[simp, grind =]
theorem eigenbasisTomogram_apply (Ω : Type*) [Fintype Ω] [DecidableEq Ω]
    (φ : L2PairGroupoid Ω)
    (e : OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω)) (m : Ω) :
    eigenbasisTomogram Ω φ e m =
      ((Fintype.card Ω : ℝ)⁻¹) * (⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ).re := by rfl

/-- When `toMatrix φ` is positive semidefinite and
`tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1`,
`eigenbasisTomogram Ω φ e` is a probability distribution (`0 ≤ p m` and `∑ m, p m = 1`). -/
theorem eigenbasisTomogram_isProbability {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {φ : L2PairGroupoid Ω} (hpsd : (toMatrix φ).PosSemidef)
    (htr : tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1)
    (e : OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω)) :
    (∀ m : Ω, 0 ≤ eigenbasisTomogram Ω φ e m) ∧
      ∑ m : Ω, eigenbasisTomogram Ω φ e m = 1 := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [eigenbasisTomogram_apply]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    have hdot : ⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ =
        star (e m).ofLp ⬝ᵥ ((toMatrix φ) *ᵥ (e m).ofLp) := by
      rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hdot]
    exact hpsd.re_dotProduct_nonneg _
  · apply Complex.ofReal_injective
    simp only [eigenbasisTomogram_apply]
    push_cast
    rw [← Finset.mul_sum (s := Finset.univ)
      (f := fun m ↦ ((⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ).re : ℂ))
      (a := ((Fintype.card Ω : ℂ)⁻¹))]
    have hsym : (toMatrix φ).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian
    have hre : ∀ m : Ω, ((⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ).re : ℂ) =
        ⟪e m, (toMatrix φ).toEuclideanLin (e m)⟫_ℂ := fun m ↦
      Complex.ext rfl (hsym.im_inner_self_apply (e m)).symm
    simp_rw [hre]
    rw [← LinearMap.trace_eq_sum_inner _ e, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.trace_toLin_eq (toMatrix φ) (EuclideanSpace.basisFun Ω ℂ).toBasis]
    have hmat : pairGroupoidStarAlgEquiv Ω (PairGroupoidAlgebra.ofFun φ) = toMatrix φ := by
      ext j k; simp
    rw [tracialState_eq_trace, hmat] at htr
    exact htr

/-- Trace-normalized tomographic reconstruction operator mapping eigenbasis eigenvalues `μ b m`
and probabilities `p b m` to `(card Ω / (card Ω)!) ∑_b star (∑_m p b m * μ b m) • χ^b`. -/
noncomputable def tomogramReconstruct {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : GroupoidBisection (Codiscrete Ω) → Ω → ℂ)
    (p : GroupoidBisection (Codiscrete Ω) → Ω → ℝ) : L2PairGroupoid Ω :=
  ((Fintype.card Ω : ℂ) * ((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹)) •
    ∑ b : GroupoidBisection (Codiscrete Ω),
      star (∑ m : Ω, (p b m : ℂ) * μ b m) • bisectionDualChi Ω b

/-- Definitional equation for `tomogramReconstruct`. -/
theorem tomogramReconstruct_def {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : GroupoidBisection (Codiscrete Ω) → Ω → ℂ)
    (p : GroupoidBisection (Codiscrete Ω) → Ω → ℝ) :
    tomogramReconstruct μ p =
      ((Fintype.card Ω : ℂ) * ((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹)) •
        ∑ b : GroupoidBisection (Codiscrete Ω),
          star (∑ m : Ω, (p b m : ℂ) * μ b m) • bisectionDualChi Ω b := by rfl

private lemma bisectionDualChi_mem_balancedSubspace {Ω : Type*} [Fintype Ω]
    (b : GroupoidBisection (Codiscrete Ω)) :
    bisectionDualChi Ω b ∈ balancedSubspace Ω := by
  rw [bisectionDualChi_def, bisectionFramePinv_apply, mem_balancedSubspace_iff]
  simp only [add_apply, map_add, map_smul, ← ContinuousLinearMap.comp_apply,
    blockProj00_comp_self, blockProj00_comp_blockProj11, blockProj11_comp_blockProj00,
    blockProj11_comp_self, zero_apply, add_zero, zero_add]

/-- Every reconstructed vector `tomogramReconstruct μ p` belongs to `balancedSubspace Ω`. -/
theorem tomogramReconstruct_mem_balancedSubspace {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : GroupoidBisection (Codiscrete Ω) → Ω → ℂ)
    (p : GroupoidBisection (Codiscrete Ω) → Ω → ℝ) :
    tomogramReconstruct μ p ∈ balancedSubspace Ω := by
  rw [tomogramReconstruct_def]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun b _ ↦
    Submodule.smul_mem _ _ (bisectionDualChi_mem_balancedSubspace b))

/-- Erratum 6 (part 1): on `Ω = Fin 3` with maximally mixed state `Φ = 1`, the literal
unnormalized reconstruction `(6 : ℂ)⁻¹ • ∑ b, c b • bisectionDualChi (Fin 3) b` has
`tracialState (Fin 3) ... = 1 / 3 ≠ 1`. -/
theorem exists_paperTomogramReconstruction_trace_ne_one :
    let φ : L2PairGroupoid (Fin 3) :=
      ofFunL2 fun p : Fin 3 × Fin 3 ↦ if p.1 = p.2 then 1 else 0
    let c : GroupoidBisection (Codiscrete (Fin 3)) → ℂ := fun b ↦
      ((3 : ℂ)⁻¹) * ⟪bisectionChi b, φ⟫_ℂ
    let φ_paper : L2PairGroupoid (Fin 3) :=
      ((6 : ℂ)⁻¹) • ∑ b : GroupoidBisection (Codiscrete (Fin 3)), c b • bisectionDualChi (Fin 3) b
    (toMatrix φ).PosSemidef ∧
      tracialState (Fin 3) (PairGroupoidAlgebra.ofFun φ) = 1 ∧
      tracialState (Fin 3) (PairGroupoidAlgebra.ofFun φ_paper) = 1 / 3 ∧
      (1 / 3 : ℂ) ≠ 1 := by
  classical
  intro φ c φ_paper
  have hmat : toMatrix φ = 1 := by ext k j; simp [φ, Matrix.one_apply]
  have hpsd : (toMatrix φ).PosSemidef := by rw [hmat]; exact Matrix.PosSemidef.one
  have htr : tracialState (Fin 3) (PairGroupoidAlgebra.ofFun φ) = 1 := by
    rw [tracialState_apply]; simp [φ]
  have hbal : φ ∈ balancedSubspace (Fin 3) := by
    rw [mem_balancedSubspace_iff_blockProj_eq_zero]
    refine ⟨toMatrix_injective ?_, toMatrix_injective ?_⟩
    · rw [toMatrix_blockProj01, hmat, Matrix.mul_one, avgProj_mul_orthAvgProj, toMatrix_zero]
    · rw [toMatrix_blockProj10, hmat, Matrix.mul_one, orthAvgProj_mul_avgProj, toMatrix_zero]
  have hpaper_eq : φ_paper = (1 / 3 : ℂ) • φ := by
    have hreindex :
        (∑ b : GroupoidBisection (Codiscrete (Fin 3)), c b • bisectionDualChi (Fin 3) b) =
          (2 : ℂ) • (((6 : ℂ)⁻¹) • ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))),
            ⟪permChi g.1, φ⟫_ℂ • permDualChi (Fin 3) g.1) := by
      rw [Fintype.sum_equiv (pairGroupoidBisectionEquiv (Fin 3)).toEquiv
        (fun b ↦ c b • bisectionDualChi (Fin 3) b)
        (fun σ ↦ (((3 : ℂ)⁻¹) * ⟪permChi σ, φ⟫_ℂ) • permDualChi (Fin 3) σ)
        (fun b ↦ by
          dsimp only [c]
          rw [bisectionChi_eq_permChi, bisectionDualChi_eq_permDualChi]
          rfl)]
      have htop := Fintype.sum_equiv (Subgroup.topEquiv (G := Equiv.Perm (Fin 3))).toEquiv
        (fun g : (⊤ : Subgroup (Equiv.Perm (Fin 3))) ↦
          (((3 : ℂ)⁻¹) * ⟪permChi g.1, φ⟫_ℂ) • permDualChi (Fin 3) g.1)
        (fun σ : Equiv.Perm (Fin 3) ↦
          (((3 : ℂ)⁻¹) * ⟪permChi σ, φ⟫_ℂ) • permDualChi (Fin 3) σ)
        (fun _ ↦ rfl)
      rw [← htop, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      norm_num
    have hcardG : (Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) : ℂ) = 6 := by
      have h : Fintype.card (⊤ : Subgroup (Equiv.Perm (Fin 3))) = 6 := by
        rw [Fintype.card_congr (Subgroup.topEquiv (G := Equiv.Perm (Fin 3))).toEquiv,
          Fintype.card_perm, Fintype.card_fin]
        decide
      exact_mod_cast h
    have hframe :
        ((6 : ℂ)⁻¹) • ∑ g : (⊤ : Subgroup (Equiv.Perm (Fin 3))),
            ⟪permChi g.1, φ⟫_ℂ • permDualChi (Fin 3) g.1 =
          (bisectionFramePinv (Fin 3) ∘L bisectionFrameOp ⊤) φ := by
      rw [ContinuousLinearMap.comp_apply, bisectionFrameOp_apply, map_smul, map_sum, hcardG]
      refine congrArg _ (Finset.sum_congr rfl fun g _ ↦ ?_)
      rw [map_smul, permDualChi_def]
    rw [show φ_paper = ((6 : ℂ)⁻¹) • _ from rfl, hreindex, hframe,
      bisectionFramePinv_comp_bisectionFrameOp ⊤ (by simp : 2 ≤ Fintype.card (Fin 3)),
      (mem_balancedSubspace_iff φ).mp hbal, smul_smul]
    congr 1; norm_num
  refine ⟨hpsd, htr, ?_, by norm_num⟩
  rw [hpaper_eq]
  have hsmul : PairGroupoidAlgebra.ofFun ((1 / 3 : ℂ) • φ : L2PairGroupoid (Fin 3)) =
      (1 / 3 : ℂ) • PairGroupoidAlgebra.ofFun φ := by ext p; simp
  rw [hsmul, map_smul, htr, smul_eq_mul, mul_one]

private lemma perm_fin3_eq_cases (σ : Equiv.Perm (Fin 3)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 ∨ σ = Equiv.swap 0 2 ∨ σ = Equiv.swap 1 2 ∨
      σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by
  have h : ∀ τ : Equiv.Perm (Fin 3),
      τ = 1 ∨ τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2 ∨ τ = Equiv.swap 1 2 ∨
        τ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ τ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
  exact h σ

private def permFin3Equiv : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun := ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1]
  invFun σ :=
    if σ = 1 then 0
    else if σ = Equiv.swap 0 1 then 1
    else if σ = Equiv.swap 0 2 then 2
    else if σ = Equiv.swap 1 2 then 3
    else if σ = Equiv.swap 0 1 * Equiv.swap 1 2 then 4
    else 5
  left_inv i := by fin_cases i <;> decide
  right_inv σ := by
    rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma sum_perm_fin3 {M : Type*} [AddCommMonoid M] (f : Equiv.Perm (Fin 3) → M) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      f 1 + f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2) +
        f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1) := by
  rw [← Fintype.sum_equiv permFin3Equiv (f ∘ permFin3Equiv) f (fun _ ↦ rfl)]
  simp [Fin.sum_univ_six, permFin3Equiv]

private noncomputable def swap01Vecs : Fin 3 → EuclideanSpace ℂ (Fin 3)
  | 0 => WithLp.toLp 2 ![((Real.sqrt 2 : ℂ)⁻¹), ((Real.sqrt 2 : ℂ)⁻¹), 0]
  | 1 => WithLp.toLp 2 ![((Real.sqrt 2 : ℂ)⁻¹), -((Real.sqrt 2 : ℂ)⁻¹), 0]
  | 2 => EuclideanSpace.basisFun (Fin 3) ℂ 2

private lemma vecCons3_two {α : Type*} (a b c : α) : (![a, b, c] : Fin 3 → α) 2 = c := rfl

private lemma orthonormal_swap01Vecs : Orthonormal ℂ swap01Vecs := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
      rw [inv_pow, hsq2]; norm_num
    have hstar_sqrt2 : star (Real.sqrt 2 : ℂ) = Real.sqrt 2 := Complex.conj_ofReal _
    fin_cases i
    · simp only [swap01Vecs, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, vecCons3_two,
        starRingEnd_apply, star_zero, star_inv₀, hstar_sqrt2, zero_mul, add_zero]
      linear_combination 2 * hinv2
    · simp only [swap01Vecs, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, vecCons3_two,
        starRingEnd_apply, star_zero, star_neg, star_inv₀, hstar_sqrt2,
        zero_mul, neg_mul, mul_neg, neg_neg, add_zero]
      linear_combination 2 * hinv2
    · simp [swap01Vecs, EuclideanSpace.basisFun_apply]
  · simp only [hij, ↓reduceIte]
    fin_cases i <;> fin_cases j <;>
      simp_all [swap01Vecs, PiLp.inner_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply]

private noncomputable def basisSwap01Fin3 :
    OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  mkOrthonormalBasisOfCard orthonormal_swap01Vecs (by simp)

@[simp]
private lemma basisSwap01Fin3_apply (m : Fin 3) :
    basisSwap01Fin3 m = swap01Vecs m :=
  mkOrthonormalBasisOfCard_apply orthonormal_swap01Vecs (by simp) m

private lemma basisSwap01Fin3_two :
    basisSwap01Fin3 2 = EuclideanSpace.basisFun (Fin 3) ℂ 2 := by
  simp [swap01Vecs]

private lemma permUnitary_swap01_basis (m : Fin 3) :
    permUnitary (Equiv.swap 0 1) (basisSwap01Fin3 m) =
      (![1, -1, 1] : Fin 3 → ℂ) m • basisSwap01Fin3 m := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  fin_cases m <;> ext k <;> fin_cases k <;>
    simp [swap01Vecs, permUnitary_apply, EuclideanSpace.basisFun_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, h02, h12]

private noncomputable def ωFin3 : ℂ :=
  (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

private lemma omegaFin3_cube : ωFin3 ^ 3 = 1 := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hpow3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by
    linear_combination (Real.sqrt 3 : ℂ) * hsq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -1 * Complex.I := by rw [Complex.I_sq]
      _ = -Complex.I := by ring
  simp only [ωFin3, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf
  simp only [hI3, Complex.I_sq, hpow3, hsq]
  ring

private lemma omegaFin3_sum : 1 + ωFin3 + ωFin3 ^ 2 = 0 := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp only [ωFin3, Complex.ofReal_div, Complex.ofReal_ofNat]
  ring_nf
  simp only [Complex.I_sq, hsq]
  ring

private lemma star_omegaFin3 : star ωFin3 = ωFin3 ^ 2 := by
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  simp only [ωFin3, Complex.ofReal_div, Complex.ofReal_ofNat, star_add, star_mul',
    star_div₀, star_neg, star_one, star_ofNat, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq, hsq]
  ring

private lemma omegaFin3_pow_four : ωFin3 ^ 4 = ωFin3 := by
  calc ωFin3 ^ 4 = ωFin3 ^ 3 * ωFin3 := by ring
    _ = 1 * ωFin3 := by rw [omegaFin3_cube]
    _ = ωFin3 := one_mul _

private noncomputable def dftVecs : Fin 3 → EuclideanSpace ℂ (Fin 3) :=
  fun m ↦ WithLp.toLp 2 fun k : Fin 3 ↦ ((Real.sqrt 3 : ℂ)⁻¹) * ωFin3 ^ (m.1 * k.1)

private lemma orthonormal_dftVecs : Orthonormal ℂ dftVecs := by
  rw [orthonormal_iff_ite]
  intro i j
  have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hinv3 : ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = 1 / 3 := by
    rw [inv_pow, hsq3]; norm_num
  have hω4 : ωFin3 ^ 4 = ωFin3 := omegaFin3_pow_four
  have hω5 : ωFin3 ^ 5 = ωFin3 ^ 2 := by
    calc ωFin3 ^ 5 = ωFin3 ^ 3 * ωFin3 ^ 2 := by ring
      _ = 1 * ωFin3 ^ 2 := by rw [omegaFin3_cube]
      _ = ωFin3 ^ 2 := one_mul _
  have hω6 : ωFin3 ^ 6 = 1 := by
    calc ωFin3 ^ 6 = (ωFin3 ^ 3) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [omegaFin3_cube]
      _ = 1 := one_pow _
  have hω8 : ωFin3 ^ 8 = ωFin3 ^ 2 := by
    calc ωFin3 ^ 8 = (ωFin3 ^ 3) ^ 2 * ωFin3 ^ 2 := by ring
      _ = 1 ^ 2 * ωFin3 ^ 2 := by rw [omegaFin3_cube]
      _ = ωFin3 ^ 2 := by ring
  have hω10 : ωFin3 ^ 10 = ωFin3 := by
    calc ωFin3 ^ 10 = (ωFin3 ^ 3) ^ 3 * ωFin3 := by ring
      _ = 1 ^ 3 * ωFin3 := by rw [omegaFin3_cube]
      _ = ωFin3 := by ring
  have hω12 : ωFin3 ^ 12 = 1 := by
    calc ωFin3 ^ 12 = (ωFin3 ^ 3) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [omegaFin3_cube]
      _ = 1 := one_pow _
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    fin_cases i <;>
      (simp only [dftVecs, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two]
       norm_num
       try simp only [starRingEnd_apply, star_omegaFin3]
       ring_nf
       simp only [hinv3]
       try simp only [hω6, hω12]
       try simp only [omegaFin3_cube]
       ring)
  · simp only [hij, ↓reduceIte]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp only [dftVecs, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
      try simp only [starRingEnd_apply, star_omegaFin3]
      ring_nf
      simp only [hinv3]
      try simp only [hω4, hω5, hω8, hω10]
      linear_combination (1 / 3 : ℂ) * omegaFin3_sum

private noncomputable def basisDftFin3 :
    OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
  mkOrthonormalBasisOfCard orthonormal_dftVecs (by simp)

@[simp]
private lemma basisDftFin3_apply (m : Fin 3) :
    basisDftFin3 m = dftVecs m :=
  mkOrthonormalBasisOfCard_apply orthonormal_dftVecs (by simp) m

private def c3Fin3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

private def c3'Fin3 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1

private lemma permUnitary_c3Fin3_basis (m : Fin 3) :
    permUnitary c3Fin3 (basisDftFin3 m) = (ωFin3 ^ (2 * m.1)) • basisDftFin3 m := by
  ext k
  simp only [basisDftFin3_apply, dftVecs, permUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (ωFin3 ^ (2 * m.1)), mul_assoc, ← pow_add]
  congr 1
  have hc0 : (c3Fin3⁻¹ ⟨0, by decide⟩).1 = 2 := by decide
  have hc1 : (c3Fin3⁻¹ ⟨1, by decide⟩).1 = 0 := by decide
  have hc2 : (c3Fin3⁻¹ ⟨2, by decide⟩).1 = 1 := by decide
  fin_cases k
  · dsimp only; rw [hc0]; ring_nf
  · dsimp only; rw [hc1, mul_zero, pow_zero,
      show 2 * m.1 + m.1 * 1 = 3 * m.1 by ring, pow_mul, omegaFin3_cube, one_pow]
  · dsimp only; rw [hc2, mul_one,
      show 2 * m.1 + m.1 * 2 = 3 * m.1 + m.1 by ring, pow_add, pow_mul, omegaFin3_cube,
      one_pow, one_mul]

private lemma permUnitary_c3'Fin3_basis (m : Fin 3) :
    permUnitary c3'Fin3 (basisDftFin3 m) = (ωFin3 ^ m.1) • basisDftFin3 m := by
  ext k
  simp only [basisDftFin3_apply, dftVecs, permUnitary_apply, PiLp.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_comm (ωFin3 ^ m.1), mul_assoc, ← pow_add]
  congr 1
  have hc0 : (c3'Fin3⁻¹ ⟨0, by decide⟩).1 = 1 := by decide
  have hc1 : (c3'Fin3⁻¹ ⟨1, by decide⟩).1 = 2 := by decide
  have hc2 : (c3'Fin3⁻¹ ⟨2, by decide⟩).1 = 0 := by decide
  fin_cases k
  · dsimp only; rw [hc0]; ring_nf
  · dsimp only; rw [hc1]; ring_nf
  · dsimp only; rw [hc2, mul_zero, pow_zero,
      show m.1 + m.1 * 2 = 3 * m.1 by ring, pow_mul, omegaFin3_cube, one_pow]

/-- Erratum 6 (part 2): on `Ω = Fin 3`, there exist strictly positive probability distributions
`p : Equiv.Perm (Fin 3) → Fin 3 → ℝ` and orthonormal eigenbases `e σ` of `permUnitary σ` whose
trace-normalized reconstruction `Φ_rec` is strictly positive definite with
`(3 : ℂ)⁻¹ * Φ_rec.trace = 1`,
yet no matrix `Φ : Matrix (Fin 3) (Fin 3) ℂ` realizes `p`. -/
theorem exists_normalizedTomogramReconstruction_posDef_unrealizable :
    ∃ (p : Equiv.Perm (Fin 3) → Fin 3 → ℝ)
      (e : Equiv.Perm (Fin 3) → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)))
      (μ : Equiv.Perm (Fin 3) → Fin 3 → ℂ),
      (∀ σ m, 0 < p σ m) ∧
      (∀ σ, ∑ m : Fin 3, p σ m = 1) ∧
      (∀ σ m, permUnitary σ (e σ m) = μ σ m • e σ m) ∧
      (let φ_rec := tomogramReconstruct
        (fun b m ↦ μ (pairGroupoidBisectionEquiv (Fin 3) b) m)
        (fun b m ↦ p (pairGroupoidBisectionEquiv (Fin 3) b) m)
       let Φ_rec := toMatrix φ_rec
       Φ_rec = 1 + (1 / 3 : ℂ) • permMatrix (Equiv.swap 0 1) -
         (1 / 6 : ℂ) • permMatrix (Equiv.swap 0 2) -
         (1 / 6 : ℂ) • permMatrix (Equiv.swap 1 2) ∧
       Φ_rec.PosSemidef ∧
       Φ_rec.PosDef ∧
       ((3 : ℂ)⁻¹) * Φ_rec.trace = 1) ∧
      ¬ ∃ Φ : Matrix (Fin 3) (Fin 3) ℂ,
        ∀ σ m, ((3 : ℝ)⁻¹) * (⟪e σ m, Φ.toEuclideanLin (e σ m)⟫_ℂ).re = p σ m := by
  let e : Equiv.Perm (Fin 3) → OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) := fun σ ↦
    if σ = 1 then EuclideanSpace.basisFun (Fin 3) ℂ
    else if σ = Equiv.swap 0 1 then basisSwap01Fin3
    else if σ = Equiv.swap 0 2 then basisSwap01Fin3.map (permUnitary (Equiv.swap 1 2))
    else if σ = Equiv.swap 1 2 then basisSwap01Fin3.map (permUnitary (Equiv.swap 0 2))
    else basisDftFin3
  let μ : Equiv.Perm (Fin 3) → Fin 3 → ℂ := fun σ ↦
    if σ = 1 then ![1, 1, 1]
    else if σ = Equiv.swap 0 1 then ![1, -1, 1]
    else if σ = Equiv.swap 0 2 then ![1, -1, 1]
    else if σ = Equiv.swap 1 2 then ![1, -1, 1]
    else if σ = c3Fin3 then fun m ↦ ωFin3 ^ (2 * m.1)
    else fun m ↦ ωFin3 ^ m.1
  let p : Equiv.Perm (Fin 3) → Fin 3 → ℝ := fun σ ↦
    if σ = 1 then ![1 / 3, 1 / 3, 1 / 3]
    else if σ = Equiv.swap 0 1 then ![5 / 12, 1 / 6, 5 / 12]
    else if σ = Equiv.swap 0 2 then ![11 / 36, 5 / 12, 10 / 36]
    else if σ = Equiv.swap 1 2 then ![11 / 36, 5 / 12, 10 / 36]
    else ![1 / 3, 1 / 3, 1 / 3]
  have hswap01_ne1 : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have hswap02_ne1 : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
  have hswap02_ne01 : Equiv.swap (0 : Fin 3) 2 ≠ Equiv.swap 0 1 := by decide
  have hswap12_ne1 : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
  have hswap12_ne01 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 1 := by decide
  have hswap12_ne02 : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap 0 2 := by decide
  have hc3_ne1 : c3Fin3 ≠ 1 := by decide
  have hc3_ne01 : c3Fin3 ≠ Equiv.swap 0 1 := by decide
  have hc3_ne02 : c3Fin3 ≠ Equiv.swap 0 2 := by decide
  have hc3_ne12 : c3Fin3 ≠ Equiv.swap 1 2 := by decide
  have hc3'_ne1 : c3'Fin3 ≠ 1 := by decide
  have hc3'_ne01 : c3'Fin3 ≠ Equiv.swap 0 1 := by decide
  have hc3'_ne02 : c3'Fin3 ≠ Equiv.swap 0 2 := by decide
  have hc3'_ne12 : c3'Fin3 ≠ Equiv.swap 1 2 := by decide
  have hc3'_nec3 : c3'Fin3 ≠ c3Fin3 := by decide
  have hc3_eq : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = c3Fin3 := rfl
  have hc3'_eq : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 = c3'Fin3 := rfl
  refine ⟨p, e, μ, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ m
    rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · fin_cases m <;> norm_num [p]
    · fin_cases m <;> norm_num [p, hswap01_ne1]
    · fin_cases m <;> norm_num [p, hswap02_ne1, hswap02_ne01]
    · fin_cases m <;> norm_num [p, hswap12_ne1, hswap12_ne01, hswap12_ne02]
    · rw [hc3_eq]
      fin_cases m <;> norm_num [p, hc3_ne1, hc3_ne01, hc3_ne02, hc3_ne12]
    · rw [hc3'_eq]
      fin_cases m <;> norm_num [p, hc3'_ne1, hc3'_ne01, hc3'_ne02, hc3'_ne12]
  · intro σ
    rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [p, Fin.sum_univ_three]; norm_num
    · simp [p, Fin.sum_univ_three, hswap01_ne1]; norm_num
    · simp [p, Fin.sum_univ_three, hswap02_ne1, hswap02_ne01]; norm_num
    · simp [p, Fin.sum_univ_three, hswap12_ne1, hswap12_ne01, hswap12_ne02]; norm_num
    · rw [hc3_eq]
      simp [p, Fin.sum_univ_three, hc3_ne1, hc3_ne01, hc3_ne02, hc3_ne12]; norm_num
    · rw [hc3'_eq]
      simp [p, Fin.sum_univ_three, hc3'_ne1, hc3'_ne01, hc3'_ne02, hc3'_ne12]; norm_num
  · intro σ m
    rcases perm_fin3_eq_cases σ with rfl | rfl | rfl | rfl | rfl | rfl
    · fin_cases m <;> simp [e, μ]
    · simp only [e, μ, hswap01_ne1, ↓reduceIte]
      exact permUnitary_swap01_basis m
    · simp only [e, μ, hswap02_ne1, hswap02_ne01, ↓reduceIte, OrthonormalBasis.map_apply]
      have hconj : Equiv.swap (0 : Fin 3) 2 =
          Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
      have hsq : Equiv.swap (1 : Fin 3) 2 * Equiv.swap 1 2 = (1 : Equiv.Perm (Fin 3)) := by decide
      rw [hconj, map_mul, map_mul]
      change permUnitary (Equiv.swap (1 : Fin 3) 2) (permUnitary (Equiv.swap (0 : Fin 3) 1)
        ((permUnitary (Equiv.swap (1 : Fin 3) 2) * permUnitary (Equiv.swap (1 : Fin 3) 2))
          (basisSwap01Fin3 m))) = _
      rw [← map_mul, hsq, map_one, LinearIsometryEquiv.coe_one, id_eq,
        permUnitary_swap01_basis m, map_smul]
    · simp only [e, μ, hswap12_ne1, hswap12_ne01, hswap12_ne02, ↓reduceIte,
        OrthonormalBasis.map_apply]
      have hconj : Equiv.swap (1 : Fin 3) 2 =
          Equiv.swap 0 2 * Equiv.swap 0 1 * Equiv.swap 0 2 := by decide
      have hsq : Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 2 = (1 : Equiv.Perm (Fin 3)) := by decide
      rw [hconj, map_mul, map_mul]
      change permUnitary (Equiv.swap (0 : Fin 3) 2) (permUnitary (Equiv.swap (0 : Fin 3) 1)
        ((permUnitary (Equiv.swap (0 : Fin 3) 2) * permUnitary (Equiv.swap (0 : Fin 3) 2))
          (basisSwap01Fin3 m))) = _
      rw [← map_mul, hsq, map_one, LinearIsometryEquiv.coe_one, id_eq,
        permUnitary_swap01_basis m, map_smul]
    · rw [hc3_eq]
      simp only [e, μ, hc3_ne1, hc3_ne01, hc3_ne02, hc3_ne12, ↓reduceIte]
      exact permUnitary_c3Fin3_basis m
    · rw [hc3'_eq]
      simp only [e, μ, hc3'_ne1, hc3'_ne01, hc3'_ne02, hc3'_ne12, hc3'_nec3, ↓reduceIte]
      exact permUnitary_c3'Fin3_basis m
  · dsimp only
    let Φ_rec : Matrix (Fin 3) (Fin 3) ℂ :=
      1 + (1 / 3 : ℂ) • permMatrix (Equiv.swap 0 1) -
        (1 / 6 : ℂ) • permMatrix (Equiv.swap 0 2) -
        (1 / 6 : ℂ) • permMatrix (Equiv.swap 1 2)
    have h01_2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have h02_1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have h12_0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have hΦ_eq :
        toMatrix (tomogramReconstruct
          (fun b m ↦ μ (pairGroupoidBisectionEquiv (Fin 3) b) m)
          (fun b m ↦ p (pairGroupoidBisectionEquiv (Fin 3) b) m)) = Φ_rec := by
      rw [tomogramReconstruct_def]
      have hsum_eq :
          (∑ b : GroupoidBisection (Codiscrete (Fin 3)),
            star (∑ m : Fin 3, (p (pairGroupoidBisectionEquiv (Fin 3) b) m : ℂ) *
              μ (pairGroupoidBisectionEquiv (Fin 3) b) m) • bisectionDualChi (Fin 3) b) =
            ∑ σ : Equiv.Perm (Fin 3),
              star (∑ m : Fin 3, (p σ m : ℂ) * μ σ m) • permDualChi (Fin 3) σ := by
        refine Fintype.sum_equiv (pairGroupoidBisectionEquiv (Fin 3)).toEquiv _ _ fun b ↦ ?_
        rw [bisectionDualChi_eq_permDualChi]
        rfl
      rw [hsum_eq, sum_perm_fin3, hc3_eq, hc3'_eq]
      have hc1 : (∑ m : Fin 3, (p 1 m : ℂ) * μ 1 m) = 1 := by
        simp [p, μ, Fin.sum_univ_three]; norm_num
      have hc01 : (∑ m : Fin 3, (p (Equiv.swap 0 1) m : ℂ) * μ (Equiv.swap 0 1) m) = 2 / 3 := by
        simp [p, μ, hswap01_ne1, Fin.sum_univ_three]; norm_num
      have hc02 : (∑ m : Fin 3, (p (Equiv.swap 0 2) m : ℂ) * μ (Equiv.swap 0 2) m) = 1 / 6 := by
        simp [p, μ, hswap02_ne1, hswap02_ne01, Fin.sum_univ_three]; norm_num
      have hc12 : (∑ m : Fin 3, (p (Equiv.swap 1 2) m : ℂ) * μ (Equiv.swap 1 2) m) = 1 / 6 := by
        simp [p, μ, hswap12_ne1, hswap12_ne01, hswap12_ne02, Fin.sum_univ_three]; norm_num
      have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hpow3 : (Real.sqrt 3 : ℂ) ^ 3 = 3 * Real.sqrt 3 := by
        linear_combination (Real.sqrt 3 : ℂ) * hsq3
      have hpow4 : (Real.sqrt 3 : ℂ) ^ 4 = 9 := by
        linear_combination ((Real.sqrt 3 : ℂ) ^ 2 + 3) * hsq3
      have hI3 : Complex.I ^ 3 = -Complex.I := by
        calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
          _ = -1 * Complex.I := by rw [Complex.I_sq]
          _ = -Complex.I := by ring
      have hI4 : Complex.I ^ 4 = 1 := by
        calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [Complex.I_sq]
          _ = 1 := by norm_num
      have hp0 : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) 0 = 1 / 3 := rfl
      have hp1 : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) 1 = 1 / 3 := rfl
      have hp2 : (![1 / 3, 1 / 3, 1 / 3] : Fin 3 → ℝ) 2 = 1 / 3 := rfl
      have hcc3 : (∑ m : Fin 3, (p c3Fin3 m : ℂ) * μ c3Fin3 m) = 0 := by
        simp only [p, μ, hc3_ne1, hc3_ne01, hc3_ne02, hc3_ne12, ↓reduceIte, Fin.sum_univ_three,
          Fin.val_zero, Fin.val_one, Fin.val_two, hp0, hp1, hp2, ωFin3]
        push_cast
        ring_nf
        simp only [hI4, hI3, Complex.I_sq, hpow4, hpow3, hsq3]
        ring
      have hcc3' : (∑ m : Fin 3, (p c3'Fin3 m : ℂ) * μ c3'Fin3 m) = 0 := by
        simp only [p, μ, hc3'_ne1, hc3'_ne01, hc3'_ne02, hc3'_ne12, hc3'_nec3, ↓reduceIte,
          Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hp0, hp1, hp2, ωFin3]
        push_cast
        ring_nf
        simp only [Complex.I_sq, hsq3]
        ring
      change toMatrix (((3 : ℂ) * ((Nat.factorial 3 : ℂ)⁻¹)) •
        (star (∑ m : Fin 3, (p 1 m : ℂ) * μ 1 m) • permDualChi (Fin 3) 1 +
         star (∑ m : Fin 3, (p (Equiv.swap 0 1) m : ℂ) * μ (Equiv.swap 0 1) m) •
           permDualChi (Fin 3) (Equiv.swap 0 1) +
         star (∑ m : Fin 3, (p (Equiv.swap 0 2) m : ℂ) * μ (Equiv.swap 0 2) m) •
           permDualChi (Fin 3) (Equiv.swap 0 2) +
         star (∑ m : Fin 3, (p (Equiv.swap 1 2) m : ℂ) * μ (Equiv.swap 1 2) m) •
           permDualChi (Fin 3) (Equiv.swap 1 2) +
         star (∑ m : Fin 3, (p c3Fin3 m : ℂ) * μ c3Fin3 m) • permDualChi (Fin 3) c3Fin3 +
         star (∑ m : Fin 3, (p c3'Fin3 m : ℂ) * μ c3'Fin3 m) • permDualChi (Fin 3) c3'Fin3)) = Φ_rec
      rw [hc1, hc01, hc02, hc12, hcc3, hcc3']
      ext k j
      fin_cases k <;> fin_cases j <;>
        simp [Φ_rec, permDualChi_apply, permMatrix_apply, avgProj_apply,
          Equiv.swap_apply_left, Equiv.swap_apply_right, h01_2, h02_1, h12_0] <;>
        norm_num
    rw [hΦ_eq]
    have hHerm : Φ_rec.IsHermitian := by
      rw [Matrix.IsHermitian]
      simp only [Φ_rec, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, permMatrix_conjTranspose,
        Equiv.swap_inv]
      norm_num
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    have h20 : (2 : Fin 3) ≠ 0 := by decide
    have h21 : (2 : Fin 3) ≠ 1 := by decide
    have hquad : ∀ x : Fin 3 → ℂ,
        star x ⬝ᵥ (Φ_rec *ᵥ x) =
          (((1 / 3 : ℝ) * ‖x 0 + x 1 + x 2‖ ^ 2 +
            (1 / 4 : ℝ) * ‖x 0 - x 1‖ ^ 2 +
            (1 / 4 : ℝ) * ‖x 0 + x 1 - 2 * x 2‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
        Complex.normSq_eq_conj_mul_self]
      simp only [Φ_rec, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.sub_apply,
        Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, permMatrix_apply, smul_eq_mul,
        Pi.star_apply, starRingEnd_apply, star_add, star_sub, star_mul',
        Equiv.swap_apply_left, Equiv.swap_apply_right, h01_2, h02_1, h12_0]
      have hstar2 : star (2 : ℂ) = 2 := by norm_num
      simp only [↓reduceIte, zero_ne_one, one_ne_zero, h02, h12, h20, h21]
      rw [hstar2]
      ring
    have hpsd : Φ_rec.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun x ↦ ?_⟩
      rw [hquad x, Complex.zero_le_real]
      positivity
    have hpos : Φ_rec.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hHerm, fun x hx ↦ ?_⟩
      rw [hquad x, Complex.zero_lt_real]
      by_contra hle
      push Not at hle
      have hn1 : ‖x 0 + x 1 + x 2‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖x 0 - x 1‖, sq_nonneg ‖x 0 + x 1 - 2 * x 2‖]
      have hn2 : ‖x 0 - x 1‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖x 0 + x 1 + x 2‖, sq_nonneg ‖x 0 + x 1 - 2 * x 2‖]
      have hn3 : ‖x 0 + x 1 - 2 * x 2‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖x 0 + x 1 + x 2‖, sq_nonneg ‖x 0 - x 1‖]
      have hz1 : x 0 + x 1 + x 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn1)
      have hz2 : x 0 - x 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn2)
      have hz3 : x 0 + x 1 - 2 * x 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn3)
      apply hx; ext i; fin_cases i
      · simp only [Fin.zero_eta, Pi.zero_apply]
        linear_combination (2 * hz1 + 3 * hz2 + hz3) / 6
      · simp only [Fin.mk_one, Pi.zero_apply]
        linear_combination (2 * hz1 - 3 * hz2 + hz3) / 6
      · change x 2 = 0
        linear_combination (hz1 - hz3) / 3
    have htr : ((3 : ℂ)⁻¹) * Φ_rec.trace = 1 := by
      simp [Φ_rec, Matrix.trace, Fin.sum_univ_three, permMatrix_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right, h01_2, h02_1, h12_0]
      norm_num
    exact ⟨rfl, hpsd, hpos, htr⟩
  · rintro ⟨Φ, hΦ⟩
    have h1 := hΦ 1 2
    have h01 := hΦ (Equiv.swap 0 1) 2
    have he_eq : e 1 2 = e (Equiv.swap 0 1) 2 := by
      have hneq : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
      simp only [e, ↓reduceIte, hneq]
      exact basisSwap01Fin3_two.symm
    have hp1 : p 1 2 = 1 / 3 := by simp [p]
    have hp01 : p (Equiv.swap 0 1) 2 = 5 / 12 := by
      have hneq : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
      simp [p, hneq]
    rw [he_eq, h01, hp1] at h1
    norm_num [hp01] at h1

private lemma eq_tomogramReconstruct_of_realizes {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 2 ≤ Fintype.card Ω)
    (e : GroupoidBisection (Codiscrete Ω) → OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω))
    (μ : GroupoidBisection (Codiscrete Ω) → Ω → ℂ)
    (he : ∀ b m, permUnitary (pairGroupoidBisectionEquiv Ω b) (e b m) = μ b m • e b m)
    (p : GroupoidBisection (Codiscrete Ω) → Ω → ℝ)
    {φ : L2PairGroupoid Ω} (hpsd : (toMatrix φ).PosSemidef)
    (hp : ∀ b m, eigenbasisTomogram Ω φ (e b) m = p b m) :
    (blockProj00 Ω + blockProj11 Ω) φ = tomogramReconstruct μ p := by
  classical
  have hradon : ∀ b, radonMap φ b = ∑ m : Ω, (p b m : ℂ) * μ b m := fun b ↦ by
    rw [radonMap_eq_sum_eigenbasis hpsd.isHermitian b (e b) (μ b) (he b), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hsym : (toMatrix φ).toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hpsd.isHermitian
    have hre : ((⟪e b m, (toMatrix φ).toEuclideanLin (e b m)⟫_ℂ).re : ℂ) =
        ⟪e b m, (toMatrix φ).toEuclideanLin (e b m)⟫_ℂ :=
      Complex.ext rfl (hsym.im_inner_self_apply (e b m)).symm
    have hpm : ((p b m : ℝ) : ℂ) =
        ((Fintype.card Ω : ℂ)⁻¹) * ⟪e b m, (toMatrix φ).toEuclideanLin (e b m)⟫_ℂ := by
      rw [← hp b m, eigenbasisTomogram_apply]
      push_cast
      rw [hre]
    rw [hpm]
    ring
  refine ext_inner_right ℂ fun f ↦ ?_
  have hrec := radon_reconstruction_eq (⊤ : Subgroup (Equiv.Perm Ω)) hΩ φ f
  have hreindex :
      (∑ g : (⊤ : Subgroup (Equiv.Perm Ω)),
        radonMap φ ((pairGroupoidBisectionEquiv Ω).symm g.1) *
          ⟪permDualChi Ω g.1, f⟫_ℂ) =
        ∑ b : GroupoidBisection (Codiscrete Ω),
          radonMap φ b * ⟪bisectionDualChi Ω b, f⟫_ℂ := by
    rw [Fintype.sum_equiv (Subgroup.topEquiv (G := Equiv.Perm Ω)).toEquiv
      (fun g ↦ radonMap φ ((pairGroupoidBisectionEquiv Ω).symm g.1) *
        ⟪permDualChi Ω g.1, f⟫_ℂ)
      (fun σ ↦ radonMap φ ((pairGroupoidBisectionEquiv Ω).symm σ) *
        ⟪permDualChi Ω σ, f⟫_ℂ)
      (fun _ ↦ rfl)]
    exact (Fintype.sum_equiv (pairGroupoidBisectionEquiv Ω).toEquiv
      (fun b ↦ radonMap φ b * ⟪bisectionDualChi Ω b, f⟫_ℂ)
      (fun σ ↦ radonMap φ ((pairGroupoidBisectionEquiv Ω).symm σ) *
        ⟪permDualChi Ω σ, f⟫_ℂ)
      (fun b ↦ by
        rw [bisectionDualChi_eq_permDualChi]
        change radonMap φ b * ⟪permDualChi Ω (pairGroupoidBisectionEquiv Ω b), f⟫_ℂ =
          radonMap φ ((pairGroupoidBisectionEquiv Ω).symm (pairGroupoidBisectionEquiv Ω b)) *
            ⟪permDualChi Ω (pairGroupoidBisectionEquiv Ω b), f⟫_ℂ
        rw [(pairGroupoidBisectionEquiv Ω).symm_apply_apply b])).symm
  have hcardG : Fintype.card (⊤ : Subgroup (Equiv.Perm Ω)) = Nat.factorial (Fintype.card Ω) := by
    rw [Fintype.card_congr (Subgroup.topEquiv (G := Equiv.Perm Ω)).toEquiv, Fintype.card_perm]
  rw [hreindex, hcardG] at hrec
  have hn : (Fintype.card Ω : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner :
      ⟪(blockProj00 Ω + blockProj11 Ω) φ, f⟫_ℂ =
        ((Fintype.card Ω : ℂ) * ((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹)) *
          ∑ b : GroupoidBisection (Codiscrete Ω), radonMap φ b * ⟪bisectionDualChi Ω b, f⟫_ℂ := by
    calc ⟪(blockProj00 Ω + blockProj11 Ω) φ, f⟫_ℂ
        = (Fintype.card Ω : ℂ) *
            (((Fintype.card Ω : ℂ)⁻¹) * ⟪(blockProj00 Ω + blockProj11 Ω) φ, f⟫_ℂ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      _ = (Fintype.card Ω : ℂ) *
            (((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹) *
              ∑ b : GroupoidBisection (Codiscrete Ω),
                radonMap φ b * ⟪bisectionDualChi Ω b, f⟫_ℂ) := by rw [hrec]
      _ = ((Fintype.card Ω : ℂ) * ((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹)) *
            ∑ b : GroupoidBisection (Codiscrete Ω),
              radonMap φ b * ⟪bisectionDualChi Ω b, f⟫_ℂ := by ring
  rw [hinner, tomogramReconstruct_def, inner_smul_left, sum_inner]
  have hstar_sc :
      starRingEnd ℂ ((Fintype.card Ω : ℂ) * ((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹)) =
        (Fintype.card Ω : ℂ) * ((Nat.factorial (Fintype.card Ω) : ℂ)⁻¹) := by simp
  rw [hstar_sc]
  refine congrArg _ (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [inner_smul_left, starRingEnd_apply, star_star, hradon b]

private lemma tracialState_of_balancedProj_eq_zero {Ω : Type*} [Fintype Ω]
    {ψ : L2PairGroupoid Ω} (hψ : (blockProj00 Ω + blockProj11 Ω) ψ = 0) :
    tracialState Ω (PairGroupoidAlgebra.ofFun ψ) = 0 := by
  classical
  have hψ' : blockProj00 Ω ψ + blockProj11 Ω ψ = 0 := hψ
  have hsum : ψ = blockProj01 Ω ψ + blockProj10 Ω ψ := by
    have htot : blockProj00 Ω ψ + blockProj01 Ω ψ + blockProj10 Ω ψ + blockProj11 Ω ψ = ψ :=
      DFunLike.congr_fun (blockProj_sum_eq_one Ω) ψ
    calc ψ = (blockProj00 Ω ψ + blockProj11 Ω ψ) + (blockProj01 Ω ψ + blockProj10 Ω ψ) := by
          conv_lhs => rw [← htot]
          abel
      _ = blockProj01 Ω ψ + blockProj10 Ω ψ := by rw [hψ', zero_add]
  have htr01 : tracialState Ω (PairGroupoidAlgebra.ofFun (blockProj01 Ω ψ)) = 0 := by
    rw [tracialState_eq_trace]
    have hmat : pairGroupoidStarAlgEquiv Ω (PairGroupoidAlgebra.ofFun (blockProj01 Ω ψ)) =
        toMatrix (blockProj01 Ω ψ) := by ext j k; simp
    rw [hmat, toMatrix_blockProj01, Matrix.trace_mul_cycle, orthAvgProj_mul_avgProj,
      Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  have htr10 : tracialState Ω (PairGroupoidAlgebra.ofFun (blockProj10 Ω ψ)) = 0 := by
    rw [tracialState_eq_trace]
    have hmat : pairGroupoidStarAlgEquiv Ω (PairGroupoidAlgebra.ofFun (blockProj10 Ω ψ)) =
        toMatrix (blockProj10 Ω ψ) := by ext j k; simp
    rw [hmat, toMatrix_blockProj10, Matrix.trace_mul_cycle, avgProj_mul_orthAvgProj,
      Matrix.zero_mul, Matrix.trace_zero, mul_zero]
  have hof : PairGroupoidAlgebra.ofFun (ψ : Ω × Ω → ℂ) =
      PairGroupoidAlgebra.ofFun (blockProj01 Ω ψ : Ω × Ω → ℂ) +
        PairGroupoidAlgebra.ofFun (blockProj10 Ω ψ : Ω × Ω → ℂ) := by
    ext p; simp [congrArg (fun x : L2PairGroupoid Ω ↦ x p) hsum]
  rw [hof, map_add, htr01, htr10, add_zero]

/-- Repaired tomogram realizability characterization on `balancedSubspace Ω`: a family `p`
is realized by a balanced quantum state `φ ∈ balancedSubspace Ω` if and only if
`φ₀ = tomogramReconstruct μ p` is positive semidefinite, has unit normalized trace, and
reproduces `p`. -/
theorem balanced_tomogram_realizable_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 2 ≤ Fintype.card Ω)
    (e : GroupoidBisection (Codiscrete Ω) → OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω))
    (μ : GroupoidBisection (Codiscrete Ω) → Ω → ℂ)
    (he : ∀ b m, permUnitary (pairGroupoidBisectionEquiv Ω b) (e b m) = μ b m • e b m)
    (p : GroupoidBisection (Codiscrete Ω) → Ω → ℝ) :
    (∃ φ ∈ balancedSubspace Ω,
      (toMatrix φ).PosSemidef ∧
      tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1 ∧
      ∀ b m, eigenbasisTomogram Ω φ (e b) m = p b m) ↔
    let φ₀ := tomogramReconstruct μ p
    (toMatrix φ₀).PosSemidef ∧
      tracialState Ω (PairGroupoidAlgebra.ofFun φ₀) = 1 ∧
      ∀ b m, eigenbasisTomogram Ω φ₀ (e b) m = p b m := by
  refine ⟨?_, fun h ↦ ⟨tomogramReconstruct μ p, tomogramReconstruct_mem_balancedSubspace μ p, h⟩⟩
  rintro ⟨φ, hbal, hpsd, htr, hp⟩
  have heq : φ = tomogramReconstruct μ p :=
    ((mem_balancedSubspace_iff φ).mp hbal).symm.trans
      (eq_tomogramReconstruct_of_realizes hΩ e μ he p hpsd hp)
  subst heq
  exact ⟨hpsd, htr, hp⟩

/-- Repaired general tomogram realizability characterization: a family `p` is realized by a
quantum state `φ : L2PairGroupoid Ω` if and only if `φ₀ = tomogramReconstruct μ p` has unit
normalized trace and there exists an unbalanced trace-zero Hermitian perturbation
`φ_unbal` (`(blockProj00 Ω + blockProj11 Ω) φ_unbal = 0`) such that `φ₀ + φ_unbal` is
positive semidefinite and reproduces `p`. -/
theorem tomogram_realizable_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (hΩ : 2 ≤ Fintype.card Ω)
    (e : GroupoidBisection (Codiscrete Ω) → OrthonormalBasis Ω ℂ (EuclideanSpace ℂ Ω))
    (μ : GroupoidBisection (Codiscrete Ω) → Ω → ℂ)
    (he : ∀ b m, permUnitary (pairGroupoidBisectionEquiv Ω b) (e b m) = μ b m • e b m)
    (p : GroupoidBisection (Codiscrete Ω) → Ω → ℝ) :
    (∃ φ : L2PairGroupoid Ω,
      (toMatrix φ).PosSemidef ∧
      tracialState Ω (PairGroupoidAlgebra.ofFun φ) = 1 ∧
      ∀ b m, eigenbasisTomogram Ω φ (e b) m = p b m) ↔
    let φ₀ := tomogramReconstruct μ p
    ∃ φ_unbal : L2PairGroupoid Ω,
      (blockProj00 Ω + blockProj11 Ω) φ_unbal = 0 ∧
      (toMatrix (φ₀ + φ_unbal)).PosSemidef ∧
      tracialState Ω (PairGroupoidAlgebra.ofFun φ₀) = 1 ∧
      ∀ b m, eigenbasisTomogram Ω (φ₀ + φ_unbal) (e b) m = p b m := by
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hpsd, htr, hp⟩
    let φ_unbal : L2PairGroupoid Ω := blockProj01 Ω φ + blockProj10 Ω φ
    have hunbal : (blockProj00 Ω + blockProj11 Ω) φ_unbal = 0 := by
      simp only [φ_unbal, add_apply, map_add, ← ContinuousLinearMap.comp_apply,
        blockProj00_comp_blockProj01, blockProj00_comp_blockProj10, blockProj11_comp_blockProj01,
        blockProj11_comp_blockProj10, zero_apply, add_zero]
    have hsum : φ = tomogramReconstruct μ p + φ_unbal := by
      have hbal : blockProj00 Ω φ + blockProj11 Ω φ = tomogramReconstruct μ p :=
        eq_tomogramReconstruct_of_realizes hΩ e μ he p hpsd hp
      have htot : blockProj00 Ω φ + blockProj01 Ω φ + blockProj10 Ω φ + blockProj11 Ω φ = φ :=
        DFunLike.congr_fun (blockProj_sum_eq_one Ω) φ
      calc φ = (blockProj00 Ω φ + blockProj11 Ω φ) + φ_unbal := by
            conv_lhs => rw [← htot]
            dsimp only [φ_unbal]
            abel
        _ = tomogramReconstruct μ p + φ_unbal := by rw [hbal]
    have htr_unbal : tracialState Ω (PairGroupoidAlgebra.ofFun φ_unbal) = 0 :=
      tracialState_of_balancedProj_eq_zero hunbal
    have hof : PairGroupoidAlgebra.ofFun (φ : Ω × Ω → ℂ) =
        PairGroupoidAlgebra.ofFun (tomogramReconstruct μ p : Ω × Ω → ℂ) +
          PairGroupoidAlgebra.ofFun (φ_unbal : Ω × Ω → ℂ) := by
      ext q; simp [congrArg (fun x : L2PairGroupoid Ω ↦ x q) hsum]
    have htr0 : tracialState Ω (PairGroupoidAlgebra.ofFun (tomogramReconstruct μ p)) = 1 := by
      rw [hof, map_add, htr_unbal, add_zero] at htr
      exact htr
    exact ⟨φ_unbal, hunbal, hsum ▸ hpsd, htr0, fun b m ↦ hsum ▸ hp b m⟩
  · rintro ⟨φ_unbal, hunbal, hpsd, htr0, hp⟩
    refine ⟨tomogramReconstruct μ p + φ_unbal, hpsd, ?_, hp⟩
    have hof :
        PairGroupoidAlgebra.ofFun ((tomogramReconstruct μ p + φ_unbal : L2PairGroupoid Ω) :
          Ω × Ω → ℂ) =
          PairGroupoidAlgebra.ofFun (tomogramReconstruct μ p : Ω × Ω → ℂ) +
            PairGroupoidAlgebra.ofFun (φ_unbal : Ω × Ω → ℂ) := by
      ext q; simp
    rw [hof, map_add, htr0, tracialState_of_balancedProj_eq_zero hunbal, add_zero]

end EigenbasisTomogramsAndRealizability

attribute [nolint defsWithUnderscore] bisectionDualChi bisectionFramePinv eigenbasisTomogram
  permDualChi radonMap tomogramReconstruct

end Papers.arxiv_2205_00170
