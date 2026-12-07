module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Tóth, Zsombor Molnár, Róbert Kovács,
   "Two-field mixed hp-finite elements for time-dependent problems in the refined theories of
   thermodynamics", arXiv:2209.08525 (v2), https://arxiv.org/abs/2209.08525. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2209_08525.PureNeumannFormulation

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2209_08525.SemidiscreteBlocks
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Pure-Neumann Semidiscrete Block Systems, Boundary Lifts, and Energy Dissipation (Section 3)

Formalizes under standard Lean axioms the pure-Neumann semidiscrete ODE block systems, boundary
heat-flux load vectors, GK essential-flux boundary-lift loads, variational equivalences, and
semidiscrete energy balance/dissipation identities for Section 3 ("Numerical experiments",
`q(t, 0) = \tilde{q}_0(t)` and `q(t, \ell) = \tilde{q}_\ell(t)`) of Balázs Tóth, Zsombor Molnár,
and Róbert Kovács, *Two-field mixed hp-finite elements for time-dependent problems in the refined
theories of thermodynamics* (`arXiv:2209.08525v2`).

## Main declarations

* Pure-Neumann load and GK boundary-lift vectors: `neumannLoadVec`, `dotProduct_neumannLoadVec`,
  `gkBcLoad1Vec`, `dotProduct_gkBcLoad1Vec`, `gkBcLoad2TimeVec`, `gkBcLoad2SpaceVec`,
  `gkBcLoad2Vec`.
* Pure-Neumann block matrices: `mcvNeumannBlockMatrixA`, `mcvNeumannBlockMatrixB`,
  `mcvNeumannPosBlockMatrixA`, `mcvNeumannDissBlockMatrixB`, `gkNeumannBlockMatrixA`,
  `gkNeumannBlockMatrixB`, `gkNeumannPosBlockMatrixA`, `gkNeumannDissBlockMatrixB`, symmetry and
  positive-definiteness (`posDef_mcvNeumannPosBlockMatrixA`, `posDef_gkNeumannPosBlockMatrixA`).
* Variational equivalences & semidiscrete energy balance/dissipation:
  `mcv_neumann_block_matrix_eq_iff_variational`, `gk_neumann_block_matrix_eq_iff_variational`,
  `gk_neumann_block_matrix_eq_homog_iff_variational`, `mcv_neumann_semidiscrete_energy_balance`,
  `mcv_neumann_semidiscrete_energy_dissipation`, `gk_neumann_semidiscrete_energy_balance`,
  `gk_neumann_semidiscrete_energy_dissipation`.

## Source correspondence

* Section 2.2 (Eqs. (11)--(12)) & Section 3 (pure-Neumann BCs `q(t, 0) = \tilde{q}_0(t)`,
  `q(t, \ell) = \tilde{q}_\ell(t)`): `neumannLoadVec`, `gkBcLoad1Vec`, `gkBcLoad2Vec`,
  `mcvNeumannBlockMatrixA` .. `gkNeumannDissBlockMatrixB`,
  `mcv_neumann_block_matrix_eq_iff_variational`, `gk_neumann_block_matrix_eq_iff_variational`,
  `mcv_neumann_semidiscrete_energy_balance`, `gk_neumann_semidiscrete_energy_balance`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08525

open Finset MeasureTheory Set
open scoped InnerProductSpace Matrix

section PureNeumannBlockSystems

variable {n : ℕ} {nodes : Fin (n + 1) → ℝ} {ℓ : ℝ}

private lemma sumElim_dot_sumElim' {α β : Type*} [Fintype α] [Fintype β]
    (a₁ a₂ : α → ℝ) (b₁ b₂ : β → ℝ) :
    Sum.elim a₁ b₁ ⬝ᵥ Sum.elim a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma sumElim_add_eq_iff' {α β γ : Type*} [Add γ]
    (a₁ a₂ : α → γ) (b₁ b₂ : β → γ) (c : α → γ) (d : β → γ) :
    Sum.elim a₁ b₁ + Sum.elim a₂ b₂ = Sum.elim c d ↔ a₁ + a₂ = c ∧ b₁ + b₂ = d :=
  ⟨fun h ↦ ⟨funext fun x ↦ by simpa using congrFun h (Sum.inl x),
    funext fun y ↦ by simpa using congrFun h (Sum.inr y)⟩,
    fun ⟨ha, hb⟩ ↦ by ext x; rcases x with i | j <;> simp [← ha, ← hb]⟩

private lemma posDef_of_symm_pos'' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hs : M.IsSymm) (hp : ∀ w : ι → ℝ, w ≠ 0 → 0 < w ⬝ᵥ (M *ᵥ w)) : M.PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hs) fun w hw ↦ by
    rw [star_trivial]; exact hp w hw

private lemma posDef_fromBlocks_diag' {ι κ : Type*} [Finite ι] [Finite κ]
    {A : Matrix ι ι ℝ} {D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  refine posDef_of_symm_pos'' (Matrix.isSymm_fromBlocks_iff.mpr
    ⟨Matrix.isHermitian_iff_isSymm.mp hA.isHermitian, Matrix.transpose_zero, Matrix.transpose_zero,
      Matrix.isHermitian_iff_isSymm.mp hD.isHermitian⟩) fun z hz ↦ ?_
  rw [show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from by ext i; rcases i with i | j <;> rfl]
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dot_sumElim']
  have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) := by
    simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
  have h2 : 0 ≤ (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) := by
    simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
  by_cases hnl : (z ∘ Sum.inl) ≠ 0
  · linarith [show 0 < (z ∘ Sum.inl) ⬝ᵥ (A *ᵥ (z ∘ Sum.inl)) from
      by simpa only [star_trivial] using hA.dotProduct_mulVec_pos hnl]
  · have hnr : (z ∘ Sum.inr) ≠ 0 := fun h ↦ hz (funext fun x ↦ by
      cases x with | inl i => exact congrFun (not_not.mp hnl) i | inr j => exact congrFun h j)
    linarith [show 0 < (z ∘ Sum.inr) ⬝ᵥ (D *ᵥ (z ∘ Sum.inr)) from
      by simpa only [star_trivial] using hD.dotProduct_mulVec_pos hnr]

private lemma omegaL2Inner_sum_left'' {ι : Type*} (s : Finset ι) (f : ι → LebesgueL2 ℓ)
    (g : LebesgueL2 ℓ) : omegaL2Inner (∑ i ∈ s, f i) g = ∑ i ∈ s, omegaL2Inner (f i) g := by
  simp only [omegaL2Inner_eq_inner, sum_inner]

private lemma omegaL2Inner_sum_right'' {ι : Type*} (s : Finset ι) (f : LebesgueL2 ℓ)
    (g : ι → LebesgueL2 ℓ) : omegaL2Inner f (∑ i ∈ s, g i) = ∑ i ∈ s, omegaL2Inner f (g i) := by
  simp only [omegaL2Inner_eq_inner, inner_sum]

private lemma phiNeumannBasis_eq_psiGKBasis (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (j : HpConformingDOF n (fun _ ↦ p + 1)) :
    phiNeumannBasis hn hmesh p j = psiGKBasis hn hmesh p j :=
  (phiNeumannBasis_def hn hmesh p j).trans (psiGKBasis_def hn hmesh p j).symm

private lemma value_phiNeumann_sum' (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ j, w j • TauCeti.W1p.value (phiNeumannBasis hn hmesh p j) := by
  rw [hpConformingToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul, phiNeumannBasis_eq_psiGKBasis]

private lemma gradient_phiNeumann_sum' (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ j, w j • TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j) := by
  rw [hpConformingToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul, phiNeumannBasis_eq_psiGKBasis]

private lemma value_psiGKHomog_sum' (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ k, w k • TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k) := by
  rw [hpHomogBothToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.valueL_apply, map_sum, map_smul]

private lemma gradient_psiGKHomog_sum' (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (w : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) w) =
      ∑ k, w k • TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k) := by
  rw [hpHomogBothToSobolevH1_eq_sum_basis]
  simp only [← TauCeti.W1p.gradientL_apply, map_sum, map_smul]

/-! ### Pure-Neumann Load Vectors and GK Boundary-Lift Loads -/

/-- Consistent pure-Neumann boundary heat-flux load vector
`d_i = \lambda (\tilde{q}_\ell \phi_i(\ell) - \tilde{q}_0 \phi_i(0))`. -/
@[expose] def neumannLoadVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) :
    HpConformingDOF n (fun _ ↦ p + 1) → ℝ :=
  fun i ↦ lam * (q_ℓ * rightTraceL (hmesh.lt_of_pos hn) (phiNeumannBasis hn hmesh p i) -
    q₀ * leftTraceL (hmesh.lt_of_pos hn) (phiNeumannBasis hn hmesh p i))

@[simp] theorem neumannLoadVec_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (i : HpConformingDOF n (fun _ ↦ p + 1)) :
    neumannLoadVec lam hn hmesh p q₀ q_ℓ i =
      lam * (q_ℓ * rightTraceL (hmesh.lt_of_pos hn) (phiNeumannBasis hn hmesh p i) -
        q₀ * leftTraceL (hmesh.lt_of_pos hn) (phiNeumannBasis hn hmesh p i)) := rfl

@[simp] theorem neumannLoadVec_zero (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    neumannLoadVec lam hn hmesh p 0 0 = 0 := by
  ext i; simp [neumannLoadVec]

theorem neumannLoadVec_add (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ q₀' q_ℓ' : ℝ) :
    neumannLoadVec lam hn hmesh p (q₀ + q₀') (q_ℓ + q_ℓ') =
      neumannLoadVec lam hn hmesh p q₀ q_ℓ + neumannLoadVec lam hn hmesh p q₀' q_ℓ' := by
  ext i; simp only [neumannLoadVec_apply, Pi.add_apply]; ring

theorem neumannLoadVec_smul (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (c q₀ q_ℓ : ℝ) :
    neumannLoadVec lam hn hmesh p (c * q₀) (c * q_ℓ) =
      c • neumannLoadVec lam hn hmesh p q₀ q_ℓ := by
  ext i; simp only [neumannLoadVec_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Boundary power pairing
`t_vec ⬝ᵥ neumannLoadVec = \lambda (\tilde{q}_\ell T_h(\ell) - \tilde{q}_0 T_h(0))`. -/
theorem dotProduct_neumannLoadVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    t_vec ⬝ᵥ neumannLoadVec lam hn hmesh p q₀ q_ℓ =
      lam * (q_ℓ * rightTraceL (hmesh.lt_of_pos hn)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec) -
        q₀ * leftTraceL (hmesh.lt_of_pos hn)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)) := by
  rw [hpConformingToSobolevH1_eq_sum_basis]
  simp only [dotProduct, neumannLoadVec_apply, map_sum, map_smul, smul_eq_mul,
    phiNeumannBasis_eq_psiGKBasis, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;> ring

/-- GK first-row boundary-lift coupling vector
`\lambda \langle q_{\mathrm{bc}}, \phi_i' \rangle_\Omega`. -/
@[expose] def gkBcLoad1Vec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) :
    HpConformingDOF n (fun _ ↦ p + 1) → ℝ :=
  fun i ↦ lam * omegaL2Inner
    (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
    (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p i))

@[simp] theorem gkBcLoad1Vec_apply (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (i : HpConformingDOF n (fun _ ↦ p + 1)) :
    gkBcLoad1Vec lam hn hmesh p q₀ q_ℓ i = lam * omegaL2Inner
      (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
      (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p i)) := rfl

@[simp] theorem gkBcLoad1Vec_zero (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBcLoad1Vec lam hn hmesh p 0 0 = 0 := by
  ext i
  rw [gkBcLoad1Vec_apply, gkBoundaryLiftSobolevH1_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  simp [omegaL2Inner_eq_inner]

theorem gkBcLoad1Vec_add (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ q₀' q_ℓ' : ℝ) :
    gkBcLoad1Vec lam hn hmesh p (q₀ + q₀') (q_ℓ + q_ℓ') =
      gkBcLoad1Vec lam hn hmesh p q₀ q_ℓ + gkBcLoad1Vec lam hn hmesh p q₀' q_ℓ' := by
  ext i
  simp only [gkBcLoad1Vec_apply, gkBoundaryLiftSobolevH1_add, Pi.add_apply]
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
    omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, inner_add_left]
  ring

theorem gkBcLoad1Vec_smul (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (c q₀ q_ℓ : ℝ) :
    gkBcLoad1Vec lam hn hmesh p (c * q₀) (c * q_ℓ) =
      c • gkBcLoad1Vec lam hn hmesh p q₀ q_ℓ := by
  ext i
  simp only [gkBcLoad1Vec_apply, gkBoundaryLiftSobolevH1_smul, Pi.smul_apply, smul_eq_mul]
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
    omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, inner_smul_left, RCLike.conj_to_real]
  ring

theorem dotProduct_gkBcLoad1Vec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) :
    t_vec ⬝ᵥ gkBcLoad1Vec lam hn hmesh p q₀ q_ℓ =
      lam * omegaL2Inner (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
        (TauCeti.W1p.gradient (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)) := by
  rw [dotProduct, gradient_phiNeumann_sum', omegaL2Inner_sum_right'', Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [gkBcLoad1Vec_apply, omegaL2Inner_smul_right]; ring

/-- GK second-row time-derivative boundary-lift vector
`\tau \langle \dot{q}_{\mathrm{bc}}, \psi_k \rangle_\Omega`. -/
@[expose] def gkBcLoad2TimeVec (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀_dot q_ℓ_dot : ℝ) :
    HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
  fun k ↦ τ * omegaL2Inner
    (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀_dot q_ℓ_dot))
    (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))

@[simp] theorem gkBcLoad2TimeVec_apply (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀_dot q_ℓ_dot : ℝ)
    (k : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    gkBcLoad2TimeVec τ hn hmesh p q₀_dot q_ℓ_dot k = τ * omegaL2Inner
      (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀_dot q_ℓ_dot))
      (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k)) := rfl

@[simp] theorem gkBcLoad2TimeVec_zero (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBcLoad2TimeVec τ hn hmesh p 0 0 = 0 := by
  ext k
  rw [gkBcLoad2TimeVec_apply, gkBoundaryLiftSobolevH1_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  simp [omegaL2Inner_eq_inner]

theorem gkBcLoad2TimeVec_add (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ q₀' q_ℓ' : ℝ) :
    gkBcLoad2TimeVec τ hn hmesh p (q₀ + q₀') (q_ℓ + q_ℓ') =
      gkBcLoad2TimeVec τ hn hmesh p q₀ q_ℓ + gkBcLoad2TimeVec τ hn hmesh p q₀' q_ℓ' := by
  ext k
  simp only [gkBcLoad2TimeVec_apply, gkBoundaryLiftSobolevH1_add, Pi.add_apply]
  rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply,
    omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, inner_add_left]
  ring

theorem gkBcLoad2TimeVec_smul (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (c q₀ q_ℓ : ℝ) :
    gkBcLoad2TimeVec τ hn hmesh p (c * q₀) (c * q_ℓ) =
      c • gkBcLoad2TimeVec τ hn hmesh p q₀ q_ℓ := by
  ext k
  simp only [gkBcLoad2TimeVec_apply, gkBoundaryLiftSobolevH1_smul, Pi.smul_apply, smul_eq_mul]
  rw [← TauCeti.W1p.valueL_apply, map_smul, TauCeti.W1p.valueL_apply,
    omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, inner_smul_left, RCLike.conj_to_real]
  ring

theorem dotProduct_gkBcLoad2TimeVec (τ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀_dot q_ℓ_dot : ℝ)
    (q_int : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    q_int ⬝ᵥ gkBcLoad2TimeVec τ hn hmesh p q₀_dot q_ℓ_dot =
      τ * omegaL2Inner (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀_dot q_ℓ_dot))
        (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int)) := by
  rw [dotProduct, value_psiGKHomog_sum', omegaL2Inner_sum_right'', Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [gkBcLoad2TimeVec_apply, omegaL2Inner_smul_right]; ring

/-- GK second-row spatial boundary-lift vector
`\langle q_{\mathrm{bc}}, \psi_k \rangle_\Omega + \kappa^2 \langle q_{\mathrm{bc}}',
\psi_k' \rangle_\Omega`. -/
@[expose] def gkBcLoad2SpaceVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ) :
    HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
  fun k ↦
    omegaL2Inner (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
      (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k)) +
    κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
      (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k))

@[simp] theorem gkBcLoad2SpaceVec_apply (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (k : HpHomogBothDOF n (fun _ ↦ p + 1)) :
    gkBcLoad2SpaceVec κ hn hmesh p q₀ q_ℓ k =
      omegaL2Inner (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
        (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k)) +
      κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
        (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k)) := rfl

@[simp] theorem gkBcLoad2SpaceVec_zero (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBcLoad2SpaceVec κ hn hmesh p 0 0 = 0 := by
  ext k
  rw [gkBcLoad2SpaceVec_apply, gkBoundaryLiftSobolevH1_zero, ← TauCeti.W1p.valueL_apply,
    ← TauCeti.W1p.gradientL_apply, map_zero, map_zero]
  simp [omegaL2Inner_eq_inner]

theorem gkBcLoad2SpaceVec_add (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ q₀' q_ℓ' : ℝ) :
    gkBcLoad2SpaceVec κ hn hmesh p (q₀ + q₀') (q_ℓ + q_ℓ') =
      gkBcLoad2SpaceVec κ hn hmesh p q₀ q_ℓ + gkBcLoad2SpaceVec κ hn hmesh p q₀' q_ℓ' := by
  ext k
  simp only [gkBcLoad2SpaceVec_apply, gkBoundaryLiftSobolevH1_add, Pi.add_apply]
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_add, map_add,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply,
    TauCeti.W1p.gradientL_apply, omegaL2Inner_eq_inner, omegaL2Inner_eq_inner,
    omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, omegaL2Inner_eq_inner,
    inner_add_left, inner_add_left]
  ring

theorem gkBcLoad2SpaceVec_smul (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (c q₀ q_ℓ : ℝ) :
    gkBcLoad2SpaceVec κ hn hmesh p (c * q₀) (c * q_ℓ) =
      c • gkBcLoad2SpaceVec κ hn hmesh p q₀ q_ℓ := by
  ext k
  simp only [gkBcLoad2SpaceVec_apply, gkBoundaryLiftSobolevH1_smul, Pi.smul_apply, smul_eq_mul]
  rw [← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_smul, map_smul,
    TauCeti.W1p.valueL_apply, TauCeti.W1p.gradientL_apply, omegaL2Inner_eq_inner,
    omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, omegaL2Inner_eq_inner, inner_smul_left,
    inner_smul_left, RCLike.conj_to_real]
  ring

theorem dotProduct_gkBcLoad2SpaceVec (κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) (q₀ q_ℓ : ℝ)
    (q_int : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    q_int ⬝ᵥ gkBcLoad2SpaceVec κ hn hmesh p q₀ q_ℓ =
      omegaL2Inner (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
          (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int)) +
        κ ^ 2 * omegaL2Inner (TauCeti.W1p.gradient (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
          (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int)) := by
  simp only [dotProduct, gkBcLoad2SpaceVec_apply, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [value_psiGKHomog_sum', omegaL2Inner_sum_right'']
    exact Finset.sum_congr rfl fun k _ ↦ by rw [omegaL2Inner_smul_right]
  · rw [gradient_psiGKHomog_sum', omegaL2Inner_sum_right'', Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [omegaL2Inner_smul_right]; ring

/-- Total GK second-row boundary-lift RHS vector
`-(gkBcLoad2TimeVec + gkBcLoad2SpaceVec)`. -/
@[expose] def gkBcLoad2Vec (τ κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_dot q_ℓ_dot q₀ q_ℓ : ℝ) : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ :=
  -(gkBcLoad2TimeVec τ hn hmesh p q₀_dot q_ℓ_dot + gkBcLoad2SpaceVec κ hn hmesh p q₀ q_ℓ)

theorem gkBcLoad2Vec_def (τ κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (q₀_dot q_ℓ_dot q₀ q_ℓ : ℝ) :
    gkBcLoad2Vec τ κ hn hmesh p q₀_dot q_ℓ_dot q₀ q_ℓ =
      -(gkBcLoad2TimeVec τ hn hmesh p q₀_dot q_ℓ_dot + gkBcLoad2SpaceVec κ hn hmesh p q₀ q_ℓ) :=
  rfl

@[simp] theorem gkBcLoad2Vec_zero (τ κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkBcLoad2Vec τ κ hn hmesh p 0 0 0 0 = 0 := by
  simp [gkBcLoad2Vec_def]

/-! ### Pure-Neumann Block Matrices and Positivity -/

/-- Semidiscrete pure-Neumann MCV time-derivative block matrix. -/
@[expose] def mcvNeumannBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p) 0 0
    (mcvRelaxationMatrix τ hmesh p)

theorem mcvNeumannBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p) 0 0 (mcvRelaxationMatrix τ hmesh p) := rfl

/-- Semidiscrete pure-Neumann MCV spatial block matrix. -/
@[expose] def mcvNeumannBlockMatrixB (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks 0 (mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ
    (mcvNeumannCouplingMatrix lam hn hmesh p) (mcvConductivityMatrix hmesh p)

theorem mcvNeumannBlockMatrixB_def (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvNeumannBlockMatrixB lam hn hmesh p = Matrix.fromBlocks 0
      (mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ (mcvNeumannCouplingMatrix lam hn hmesh p)
      (mcvConductivityMatrix hmesh p) := rfl

/-- Sign-flipped positive-definite pure-Neumann MCV energy matrix. -/
@[expose] def mcvNeumannPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks (lam • specificHeatNeumannMatrix ρ cV hn hmesh p) 0 0
    (mcvRelaxationMatrix τ hmesh p)

theorem mcvNeumannPosBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (lam • specificHeatNeumannMatrix ρ cV hn hmesh p) 0 0 (mcvRelaxationMatrix τ hmesh p) := rfl

/-- Sign-flipped dissipative pure-Neumann MCV block matrix. -/
@[expose] def mcvNeumannDissBlockMatrixB (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p)) ℝ :=
  Matrix.fromBlocks 0 (-(mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ)
    (mcvNeumannCouplingMatrix lam hn hmesh p) (mcvConductivityMatrix hmesh p)

theorem mcvNeumannDissBlockMatrixB_def (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    mcvNeumannDissBlockMatrixB lam hn hmesh p = Matrix.fromBlocks 0
      (-(mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ) (mcvNeumannCouplingMatrix lam hn hmesh p)
      (mcvConductivityMatrix hmesh p) := rfl

/-- Semidiscrete pure-Neumann GK time-derivative block matrix on
`HpConformingDOF ⊕ HpHomogBothDOF`. -/
@[expose] def gkNeumannBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p) 0 0
    (gkNeumannRelaxationMatrix τ hn hmesh p)

theorem gkNeumannBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p) 0 0
      (gkNeumannRelaxationMatrix τ hn hmesh p) := rfl

/-- Semidiscrete pure-Neumann GK spatial block matrix on `HpConformingDOF ⊕ HpHomogBothDOF`. -/
@[expose] def gkNeumannBlockMatrixB (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks 0 (gkNeumannCouplingMatrix lam hn hmesh p)ᵀ
    (gkNeumannCouplingMatrix lam hn hmesh p) (gkNeumannConductivityMatrix κ hn hmesh p)

theorem gkNeumannBlockMatrixB_def (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkNeumannBlockMatrixB lam κ hn hmesh p = Matrix.fromBlocks 0
      (gkNeumannCouplingMatrix lam hn hmesh p)ᵀ (gkNeumannCouplingMatrix lam hn hmesh p)
      (gkNeumannConductivityMatrix κ hn hmesh p) := rfl

/-- Sign-flipped positive-definite pure-Neumann GK energy matrix. -/
@[expose] def gkNeumannPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks (lam • specificHeatNeumannMatrix ρ cV hn hmesh p) 0 0
    (gkNeumannRelaxationMatrix τ hn hmesh p)

theorem gkNeumannPosBlockMatrixA_def (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p = Matrix.fromBlocks
      (lam • specificHeatNeumannMatrix ρ cV hn hmesh p) 0 0
      (gkNeumannRelaxationMatrix τ hn hmesh p) := rfl

/-- Sign-flipped dissipative pure-Neumann GK block matrix. -/
@[expose] def gkNeumannDissBlockMatrixB (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) : Matrix
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1))
      (HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1)) ℝ :=
  Matrix.fromBlocks 0 (-(gkNeumannCouplingMatrix lam hn hmesh p)ᵀ)
    (gkNeumannCouplingMatrix lam hn hmesh p) (gkNeumannConductivityMatrix κ hn hmesh p)

theorem gkNeumannDissBlockMatrixB_def (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    gkNeumannDissBlockMatrixB lam κ hn hmesh p = Matrix.fromBlocks 0
      (-(gkNeumannCouplingMatrix lam hn hmesh p)ᵀ) (gkNeumannCouplingMatrix lam hn hmesh p)
      (gkNeumannConductivityMatrix κ hn hmesh p) := rfl

theorem isSymm_mcvNeumannBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  Matrix.isSymm_fromBlocks_iff.mpr
    ⟨isSymm_negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p, Matrix.transpose_zero,
      Matrix.transpose_zero, isSymm_mcvRelaxationMatrix τ hmesh p⟩

theorem isSymm_mcvNeumannBlockMatrixB (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvNeumannBlockMatrixB lam hn hmesh p).IsSymm :=
  Matrix.isSymm_fromBlocks_iff.mpr
    ⟨Matrix.transpose_zero, rfl, Matrix.transpose_transpose _, isSymm_mcvConductivityMatrix hmesh p⟩

theorem isSymm_gkNeumannBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  Matrix.isSymm_fromBlocks_iff.mpr
    ⟨isSymm_negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p, Matrix.transpose_zero,
      Matrix.transpose_zero, isSymm_gkNeumannRelaxationMatrix τ hn hmesh p⟩

theorem isSymm_gkNeumannBlockMatrixB (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannBlockMatrixB lam κ hn hmesh p).IsSymm :=
  Matrix.isSymm_fromBlocks_iff.mpr
    ⟨Matrix.transpose_zero, rfl, Matrix.transpose_transpose _,
      isSymm_gkNeumannConductivityMatrix κ hn hmesh p⟩

theorem isSymm_mcvNeumannPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  Matrix.isSymm_fromBlocks_iff.mpr
    ⟨(isSymm_specificHeatNeumannMatrix ρ cV hn hmesh p).smul lam, Matrix.transpose_zero,
      Matrix.transpose_zero, isSymm_mcvRelaxationMatrix τ hmesh p⟩

theorem isSymm_gkNeumannPosBlockMatrixA (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p).IsSymm :=
  Matrix.isSymm_fromBlocks_iff.mpr
    ⟨(isSymm_specificHeatNeumannMatrix ρ cV hn hmesh p).smul lam, Matrix.transpose_zero,
      Matrix.transpose_zero, isSymm_gkNeumannRelaxationMatrix τ hn hmesh p⟩

private lemma posDef_lam_smul_specificHeatNeumannMatrix {ρ cV lam : ℝ} (hρ : 0 < ρ)
    (hcV : 0 < cV) (hlam : 0 < lam) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (lam • specificHeatNeumannMatrix ρ cV hn hmesh p).PosDef :=
  posDef_of_symm_pos'' ((isSymm_specificHeatNeumannMatrix ρ cV hn hmesh p).smul lam) fun w hw ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos hlam (by simpa only [star_trivial] using
      (posDef_specificHeatNeumannMatrix hρ hcV hn hmesh p).dotProduct_mulVec_pos hw)

/-- Positive definiteness of `mcvNeumannPosBlockMatrixA` for `0 < ρ, cV, τ, λ`. -/
theorem posDef_mcvNeumannPosBlockMatrixA {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV)
    (hτ : 0 < τ) (hlam : 0 < lam) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p).PosDef :=
  posDef_fromBlocks_diag' (posDef_lam_smul_specificHeatNeumannMatrix hρ hcV hlam hn hmesh p)
    (posDef_mcvRelaxationMatrix hτ hmesh p)

/-- Positive definiteness of `gkNeumannPosBlockMatrixA` for `0 < ρ, cV, τ, λ`. -/
theorem posDef_gkNeumannPosBlockMatrixA {ρ cV τ lam : ℝ} (hρ : 0 < ρ) (hcV : 0 < cV)
    (hτ : 0 < τ) (hlam : 0 < lam) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ) :
    (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p).PosDef :=
  posDef_fromBlocks_diag' (posDef_lam_smul_specificHeatNeumannMatrix hρ hcV hlam hn hmesh p)
    (posDef_gkNeumannRelaxationMatrix hτ hn hmesh p)

theorem dotProduct_mcvNeumannPosBlockMatrixA_mulVec (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t₁ t₂ : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q₁ q₂ : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Sum.elim t₁ q₁ ⬝ᵥ (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t₂ q₂) =
      lam * (ρ * cV) * omegaL2Inner
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₁))
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₂)) +
        τ * omegaL2Inner (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q₁)
          (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q₂) := by
  simp only [mcvNeumannPosBlockMatrixA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dot_sumElim',
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_specificHeatNeumannMatrix_mulVec,
    dotProduct_mcvRelaxationMatrix_mulVec, mul_assoc]

theorem dotProduct_gkNeumannPosBlockMatrixA_mulVec (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t₁ t₂ : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q₁ q₂ : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    Sum.elim t₁ q₁ ⬝ᵥ (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t₂ q₂) =
      lam * (ρ * cV) * omegaL2Inner
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₁))
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t₂)) +
        τ * omegaL2Inner
          (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q₁))
          (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q₂)) := by
  simp only [gkNeumannPosBlockMatrixA_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dot_sumElim',
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_specificHeatNeumannMatrix_mulVec,
    dotProduct_gkNeumannRelaxationMatrix_mulVec, mul_assoc]

private lemma dotProduct_dissBlock_mulVec' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : Matrix κ ι ℝ) (K : Matrix κ κ ℝ) (t_vec : ι → ℝ) (q_vec : κ → ℝ) :
    Sum.elim t_vec q_vec ⬝ᵥ (Matrix.fromBlocks 0 (-Qᵀ) Q K *ᵥ Sum.elim t_vec q_vec) =
      q_vec ⬝ᵥ (K *ᵥ q_vec) := by
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add, Matrix.neg_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dot_sumElim', dotProduct_neg, dotProduct_add]
  rw [show t_vec ⬝ᵥ (Qᵀ *ᵥ q_vec) = q_vec ⬝ᵥ (Q *ᵥ t_vec) from
    by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring

theorem dotProduct_mcvNeumannDissBlockMatrixB_mulVec (lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (mcvNeumannDissBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec) =
      q_vec ⬝ᵥ (mcvConductivityMatrix hmesh p *ᵥ q_vec) :=
  dotProduct_dissBlock_mulVec' _ _ t_vec q_vec

theorem dotProduct_gkNeumannDissBlockMatrixB_mulVec (lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q_vec : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (gkNeumannDissBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_vec) =
      q_vec ⬝ᵥ (gkNeumannConductivityMatrix κ hn hmesh p *ᵥ q_vec) :=
  dotProduct_dissBlock_mulVec' _ _ t_vec q_vec

/-! ### Row-wise Decompositions and Variational Equivalences -/

theorem mcv_neumann_block_matrix_eq_iff_general (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ)
    (d : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d d_q ↔
      (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
          (mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        mcvRelaxationMatrix τ hmesh p *ᵥ q_dot + mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          mcvConductivityMatrix hmesh p *ᵥ q_vec = d_q) := by
  simp only [mcvNeumannBlockMatrixA_def, mcvNeumannBlockMatrixB_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_add_eq_iff', add_assoc]

theorem gk_neumann_block_matrix_eq_iff (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ)
    (d : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (d_q : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_vec = Sum.elim d d_q ↔
      (negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
          (gkNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d ∧
        gkNeumannRelaxationMatrix τ hn hmesh p *ᵥ q_dot +
          gkNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec +
          gkNeumannConductivityMatrix κ hn hmesh p *ᵥ q_vec = d_q) := by
  simp only [gkNeumannBlockMatrixA_def, gkNeumannBlockMatrixB_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, zero_add, add_zero, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sumElim_add_eq_iff', add_assoc]

private lemma row1_neumann_variational_iff {κ : Type*} [Fintype κ] (ρ cV : ℝ) {lam : ℝ}
    (hlam : lam ≠ 0) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (Q : Matrix κ (HpConformingDOF n (fun _ ↦ p + 1)) ℝ) (q_L2 : LebesgueL2 ℓ)
    (q_vec : κ → ℝ)
    (hQ : ∀ j, (Qᵀ *ᵥ q_vec) j = lam * omegaL2Inner
      (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p j)) q_L2)
    (t_dot : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (q₀ q_ℓ : ℝ) :
    negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot + Qᵀ *ᵥ q_vec =
        neumannLoadVec lam hn hmesh p q₀ q_ℓ ↔
      ∀ i, mcvNeumannVarEq1 ρ cV (hmesh.lt_of_pos hn)
        (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
        q_L2 q₀ q_ℓ (phiNeumannBasis hn hmesh p i) := by
  simp only [funext_iff, Pi.add_apply, negSpecificHeatNeumannMatrix_mulVec, hQ,
    neumannLoadVec_apply, mcvNeumannVarEq1_eq_omegaL2Inner]
  refine forall_congr' fun i ↦ ?_
  rw [omegaL2Inner_symm (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i)),
    omegaL2Inner_symm (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p i))]
  exact ⟨fun hi ↦ mul_left_cancel₀ hlam (by linarith), fun hi ↦ by linarith [congrArg (lam * ·) hi]⟩

/-- Equivalence between the pure-Neumann MCV block matrix system and the continuous pure-Neumann
variational equations `mcvNeumannVarEq1` / `mcvVarEq2` tested on the conforming/broken FE bases. -/
theorem mcv_neumann_block_matrix_eq_iff_variational {ρ cV τ lam : ℝ} (hlam : lam ≠ 0) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ) (q₀ q_ℓ : ℝ) :
    (mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot +
        mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ Sum.elim t_vec q_vec =
          Sum.elim (neumannLoadVec lam hn hmesh p q₀ q_ℓ) 0) ↔
      ((∀ i, mcvNeumannVarEq1 ρ cV (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
          (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec) q₀ q_ℓ (phiNeumannBasis hn hmesh p i)) ∧
       (∀ k, mcvVarEq2 τ lam (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_dot)
          (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec) (psiMCVBasis hmesh p k))) := by
  rw [mcv_neumann_block_matrix_eq_iff_general]
  refine and_congr (row1_neumann_variational_iff ρ cV hlam hn hmesh p
      (mcvNeumannCouplingMatrix lam hn hmesh p) (hpBrokenToLebesgueL2 hmesh (fun _ ↦ p) q_vec)
      q_vec (mcvNeumannCouplingMatrix_transpose_mulVec lam hn hmesh p q_vec) t_dot q₀ q_ℓ) ?_
  simp only [funext_iff, Pi.add_apply, Pi.zero_apply, mcvRelaxationMatrix_mulVec,
    mcvNeumannCouplingMatrix_mulVec, mcvConductivityMatrix_mulVec, mcvVarEq2_eq_omegaL2Inner]
  refine forall_congr' fun k ↦ ?_
  rw [omegaL2Inner_symm (psiMCVBasis hmesh p k) (hpBrokenToLebesgueL2 hmesh _ q_dot),
    omegaL2Inner_symm (psiMCVBasis hmesh p k) (hpBrokenToLebesgueL2 hmesh _ q_vec)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between the pure-Neumann GK lifted block system on
`HpConformingDOF ⊕ HpHomogBothDOF` and the pure-Neumann GK variational equations
`gkNeumannVarEq1` / `gkVarEq2` for `q_H1 = q_int + q_bc` and `q_dot = q_dot_int + q_dot_bc`. Note
that testing `gkVarEq2` on `psiGKHomogBasis ∈ H^1_0` annihilates the boundary terms `q'_0, q'_ℓ`
identically. -/
theorem gk_neumann_block_matrix_eq_iff_variational {ρ cV τ lam : ℝ} (κ : ℝ) (hlam : lam ≠ 0)
    (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot_int q_int : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ)
    (q₀_dot q_ℓ_dot q₀ q_ℓ q'_zero q'_ell : ℝ) :
    let T_H1 := hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec
    let T_dot_L2 := TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot)
    let q_H1 := hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int +
      gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ
    let q_dot_L2 := TauCeti.W1p.value
      (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_dot_int +
        gkBoundaryLiftSobolevH1 hn hmesh p q₀_dot q_ℓ_dot)
    (gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot_int +
        gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_int =
          Sum.elim (neumannLoadVec lam hn hmesh p q₀ q_ℓ - gkBcLoad1Vec lam hn hmesh p q₀ q_ℓ)
            (gkBcLoad2Vec τ κ hn hmesh p q₀_dot q_ℓ_dot q₀ q_ℓ)) ↔
      ((∀ i, gkNeumannVarEq1 ρ cV (hmesh.lt_of_pos hn) T_dot_L2 q_H1 q₀ q_ℓ
          (phiNeumannBasis hn hmesh p i)) ∧
       (∀ k, gkVarEq2 τ lam κ (hmesh.lt_of_pos hn) q_dot_L2 T_H1 q_H1 q'_zero q'_ell
          (psiGKHomogBasis hn hmesh p k))) := by
  intro T_H1 T_dot_L2 q_H1 q_dot_L2
  rw [gk_neumann_block_matrix_eq_iff]
  refine and_congr ?_ ?_
  · simp only [funext_iff, Pi.add_apply, Pi.sub_apply, negSpecificHeatNeumannMatrix_mulVec,
      gkNeumannCouplingMatrix_transpose_mulVec, neumannLoadVec_apply, gkBcLoad1Vec_apply,
      gkNeumannVarEq1_iff_mcvNeumannVarEq1, mcvNeumannVarEq1_eq_omegaL2Inner]
    refine forall_congr' fun i ↦ ?_
    have hqval : TauCeti.W1p.value q_H1 =
        TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int) +
        TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ) := by
      simp only [q_H1, ← TauCeti.W1p.valueL_apply, map_add]
    rw [hqval, omegaL2Inner_add_left,
      omegaL2Inner_symm (TauCeti.W1p.value (phiNeumannBasis hn hmesh p i)),
      omegaL2Inner_symm (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p i))
        (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int)),
      omegaL2Inner_symm (TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ))
        (TauCeti.W1p.gradient (phiNeumannBasis hn hmesh p i))]
    exact ⟨fun hi ↦ mul_left_cancel₀ hlam (by linarith),
      fun hi ↦ by linarith [congrArg (lam * ·) hi]⟩
  · simp only [funext_iff, Pi.add_apply, gkBcLoad2Vec_def, Pi.neg_apply, gkBcLoad2TimeVec_apply,
      gkBcLoad2SpaceVec_apply, gkNeumannRelaxationMatrix_mulVec, gkNeumannCouplingMatrix_mulVec,
      gkNeumannConductivityMatrix_mulVec, gkVarEq2_eq_omegaL2Inner]
    refine forall_congr' fun k ↦ ?_
    have hqval : TauCeti.W1p.value q_H1 =
        TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int) +
        TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ) := by
      simp only [q_H1, ← TauCeti.W1p.valueL_apply, map_add]
    have hqgrad : TauCeti.W1p.gradient q_H1 =
        TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int) +
        TauCeti.W1p.gradient (gkBoundaryLiftSobolevH1 hn hmesh p q₀ q_ℓ) := by
      simp only [q_H1, ← TauCeti.W1p.gradientL_apply, map_add]
    have hqdotval : q_dot_L2 =
        TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_dot_int) +
        TauCeti.W1p.value (gkBoundaryLiftSobolevH1 hn hmesh p q₀_dot q_ℓ_dot) := by
      simp only [q_dot_L2, ← TauCeti.W1p.valueL_apply, map_add]
    have htr0 : leftTraceL (hmesh.lt_of_pos hn) (psiGKHomogBasis hn hmesh p k) = 0 := by
      rw [psiGKHomogBasis_def]; exact leftTraceL_hpHomogBothToSobolevH1 hn hmesh _ _
    have htrL : rightTraceL (hmesh.lt_of_pos hn) (psiGKHomogBasis hn hmesh p k) = 0 := by
      rw [psiGKHomogBasis_def]; exact rightTraceL_hpHomogBothToSobolevH1 hn hmesh _ _
    rw [hqval, hqgrad, hqdotval, htr0, htrL,
      omegaL2Inner_add_left, omegaL2Inner_add_left, omegaL2Inner_add_left,
      omegaL2Inner_symm (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
        (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh _ q_dot_int)),
      omegaL2Inner_symm (TauCeti.W1p.value (psiGKHomogBasis hn hmesh p k))
        (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh _ q_int)),
      omegaL2Inner_symm (TauCeti.W1p.gradient (psiGKHomogBasis hn hmesh p k))
        (TauCeti.W1p.gradient (hpHomogBothToSobolevH1 hn hmesh _ q_int))]
    simp only [mul_zero, sub_self]
    exact ⟨fun hk ↦ by linarith, fun hk ↦ by linarith⟩

/-- Homogeneous (`q₀ = q_ℓ = q₀_dot = q_ℓ_dot = 0`) specialization of
`gk_neumann_block_matrix_eq_iff_variational`. -/
theorem gk_neumann_block_matrix_eq_homog_iff_variational {ρ cV τ lam : ℝ} (κ : ℝ)
    (hlam : lam ≠ 0) (hn : 0 < n) (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ)
    (p : ℕ) (t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (q_dot_int q_int : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) (q'_zero q'_ell : ℝ) :
    (gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot_int +
        gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ Sum.elim t_vec q_int = 0) ↔
      ((∀ i, gkNeumannVarEq1 ρ cV (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_dot))
          (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int) 0 0
          (phiNeumannBasis hn hmesh p i)) ∧
       (∀ k, gkVarEq2 τ lam κ (hmesh.lt_of_pos hn)
          (TauCeti.W1p.value (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_dot_int))
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)
          (hpHomogBothToSobolevH1 hn hmesh (fun _ ↦ p + 1) q_int) q'_zero q'_ell
          (psiGKHomogBasis hn hmesh p k))) := by
  have h := gk_neumann_block_matrix_eq_iff_variational (ρ := ρ) (cV := cV) (τ := τ) κ hlam hn
    hmesh p t_dot t_vec q_dot_int q_int 0 0 0 0 q'_zero q'_ell
  simpa only [neumannLoadVec_zero, gkBcLoad1Vec_zero, sub_self, gkBcLoad2Vec_zero,
    Sum.elim_zero_zero, gkBoundaryLiftSobolevH1_zero, add_zero] using h

/-! ### Row-wise Sign Flip Equivalence and Semidiscrete Energy Balance/Dissipation -/

private lemma row1_sign_flip_iff' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lam : ℝ) (C : Matrix ι ι ℝ) (Q : Matrix κ ι ℝ) (t_dot : ι → ℝ) (q_vec : κ → ℝ) (d : ι → ℝ) :
    (lam • C) *ᵥ t_dot - Qᵀ *ᵥ q_vec = -d ↔ ((-lam) • C) *ᵥ t_dot + Qᵀ *ᵥ q_vec = d := by
  simp only [funext_iff, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, neg_mul]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem mcv_neumann_pos_block_matrix_eq_iff_block (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z_dot z : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpBrokenDOF n (fun _ ↦ p) → ℝ)
    (d : HpConformingDOF n (fun _ ↦ p + 1) → ℝ) (d_q : HpBrokenDOF n (fun _ ↦ p) → ℝ) :
    mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        mcvNeumannDissBlockMatrixB lam hn hmesh p *ᵥ z = Sum.elim (-d) d_q ↔
      mcvNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        mcvNeumannBlockMatrixB lam hn hmesh p *ᵥ z = Sum.elim d d_q := by
  rw [show z_dot = Sum.elim (z_dot ∘ Sum.inl) (z_dot ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    mcv_neumann_block_matrix_eq_iff_general]
  simp only [mcvNeumannPosBlockMatrixA_def, mcvNeumannDissBlockMatrixB_def,
    Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.neg_mulVec, zero_add, add_zero, zero_sub,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_add_eq_iff', add_assoc, ← sub_eq_add_neg]
  rw [negSpecificHeatNeumannMatrix_def, row1_sign_flip_iff']

theorem gk_neumann_pos_block_matrix_eq_iff_block (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    (z_dot z : HpConformingDOF n (fun _ ↦ p + 1) ⊕ HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ)
    (d : HpConformingDOF n (fun _ ↦ p + 1) → ℝ)
    (d_q : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ) :
    gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        gkNeumannDissBlockMatrixB lam κ hn hmesh p *ᵥ z = Sum.elim (-d) d_q ↔
      gkNeumannBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ z_dot +
        gkNeumannBlockMatrixB lam κ hn hmesh p *ᵥ z = Sum.elim d d_q := by
  rw [show z_dot = Sum.elim (z_dot ∘ Sum.inl) (z_dot ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    show z = Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) from
      by ext x; rcases x with i | j <;> rfl,
    gk_neumann_block_matrix_eq_iff]
  simp only [gkNeumannPosBlockMatrixA_def, gkNeumannDissBlockMatrixB_def, Matrix.fromBlocks_mulVec,
    Matrix.zero_mulVec, Matrix.neg_mulVec, zero_add, add_zero, zero_sub, Sum.elim_comp_inl,
    Sum.elim_comp_inr, sumElim_add_eq_iff', add_assoc, ← sub_eq_add_neg]
  rw [negSpecificHeatNeumannMatrix_def, row1_sign_flip_iff']

private lemma block_energy_balance' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (lam : ℝ) (Cpos : Matrix ι ι ℝ) (T K : Matrix κ κ ℝ) (Q : Matrix κ ι ℝ)
    {t_dot t_vec : ι → ℝ} {q_dot q_vec : κ → ℝ} {d : ι → ℝ}
    (hrow1 : ((-lam) • Cpos) *ᵥ t_dot + Qᵀ *ᵥ q_vec = d)
    (hrow2 : T *ᵥ q_dot + Q *ᵥ t_vec + K *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ (Matrix.fromBlocks (lam • Cpos) 0 0 T *ᵥ Sum.elim t_dot q_dot) +
      q_vec ⬝ᵥ (K *ᵥ q_vec) = t_vec ⬝ᵥ (-d) := by
  have h1 : (lam • Cpos) *ᵥ t_dot = Qᵀ *ᵥ q_vec - d := by
    ext i; have hi := congrFun hrow1 i
    simp only [Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul] at hi
    simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; linarith
  have h2 : T *ᵥ q_dot = -(Q *ᵥ t_vec) - K *ᵥ q_vec := by
    ext k; have hk := congrFun hrow2 k; simp only [Pi.add_apply, Pi.zero_apply] at hk
    simp only [Pi.sub_apply, Pi.neg_apply]; linarith
  simp only [Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    Sum.elim_comp_inl, Sum.elim_comp_inr, sumElim_dot_sumElim', h1, h2, dotProduct_sub,
    dotProduct_neg]
  rw [show t_vec ⬝ᵥ (Qᵀ *ᵥ q_vec) = q_vec ⬝ᵥ (Q *ᵥ t_vec) from
    by rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]]; ring

private lemma energy_dissipation_of_balance' {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Apos : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) (K : Matrix κ κ ℝ) (hK : K.PosDef)
    {t_dot t_vec : ι → ℝ} {q_dot q_vec : κ → ℝ} {d : ι → ℝ} {rhs : ℝ}
    (hbal : Sum.elim t_vec q_vec ⬝ᵥ (Apos *ᵥ Sum.elim t_dot q_dot) + q_vec ⬝ᵥ (K *ᵥ q_vec) =
      t_vec ⬝ᵥ (-d)) (hd : t_vec ⬝ᵥ (-d) = rhs) :
    Sum.elim t_vec q_vec ⬝ᵥ (Apos *ᵥ Sum.elim t_dot q_dot) ≤ rhs := by
  have hnn : 0 ≤ q_vec ⬝ᵥ (K *ᵥ q_vec) := by
    simpa only [star_trivial] using hK.posSemidef.dotProduct_mulVec_nonneg q_vec
  linarith

/-- Semidiscrete energy balance for the pure-Neumann MCV matrix system. -/
theorem mcv_neumann_semidiscrete_energy_balance (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ}
    {d : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hrow1 : negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d)
    (hrow2 : mcvRelaxationMatrix τ hmesh p *ᵥ q_dot +
      mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      mcvConductivityMatrix hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) +
      q_vec ⬝ᵥ (mcvConductivityMatrix hmesh p *ᵥ q_vec) = t_vec ⬝ᵥ (-d) :=
  block_energy_balance' lam (specificHeatNeumannMatrix ρ cV hn hmesh p)
    (mcvRelaxationMatrix τ hmesh p) (mcvConductivityMatrix hmesh p)
    (mcvNeumannCouplingMatrix lam hn hmesh p)
    (by simpa only [negSpecificHeatNeumannMatrix_def] using hrow1) hrow2

/-- Semidiscrete energy dissipation inequality for the pure-Neumann MCV matrix system with boundary
heat fluxes `q₀` at `x = 0` and `q_ℓ` at `x = ℓ`. -/
theorem mcv_neumann_semidiscrete_energy_dissipation (ρ cV τ lam : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpBrokenDOF n (fun _ ↦ p) → ℝ} {q₀ q_ℓ : ℝ}
    (hrow1 : negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (mcvNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec =
      neumannLoadVec lam hn hmesh p q₀ q_ℓ)
    (hrow2 : mcvRelaxationMatrix τ hmesh p *ᵥ q_dot +
      mcvNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      mcvConductivityMatrix hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (mcvNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) ≤
      lam * (q₀ * leftTraceL (hmesh.lt_of_pos hn)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec) -
        q_ℓ * rightTraceL (hmesh.lt_of_pos hn)
          (hpConformingToSobolevH1 hn hmesh (fun _ ↦ p + 1) t_vec)) :=
  energy_dissipation_of_balance' _ _ (posDef_mcvConductivityMatrix hmesh p)
    (mcv_neumann_semidiscrete_energy_balance ρ cV τ lam hn hmesh p hrow1 hrow2)
    (by rw [dotProduct_neg, dotProduct_neumannLoadVec]; ring)

/-- Semidiscrete energy balance for the pure-Neumann GK matrix system on `HpConformingDOF ⊕
HpHomogBothDOF`. -/
theorem gk_neumann_semidiscrete_energy_balance (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    {d : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    (hrow1 : negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (gkNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = d)
    (hrow2 : gkNeumannRelaxationMatrix τ hn hmesh p *ᵥ q_dot +
      gkNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      gkNeumannConductivityMatrix κ hn hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) +
      q_vec ⬝ᵥ (gkNeumannConductivityMatrix κ hn hmesh p *ᵥ q_vec) = t_vec ⬝ᵥ (-d) :=
  block_energy_balance' lam (specificHeatNeumannMatrix ρ cV hn hmesh p)
    (gkNeumannRelaxationMatrix τ hn hmesh p) (gkNeumannConductivityMatrix κ hn hmesh p)
    (gkNeumannCouplingMatrix lam hn hmesh p)
    (by simpa only [negSpecificHeatNeumannMatrix_def] using hrow1) hrow2

/-- Semidiscrete energy dissipation inequality for the homogeneous (`q₀ = q_ℓ = 0`) pure-Neumann GK
matrix system. -/
theorem gk_neumann_semidiscrete_energy_dissipation (ρ cV τ lam κ : ℝ) (hn : 0 < n)
    (hmesh : Order.IsStrictIntervalSubdivision nodes 0 ℓ) (p : ℕ)
    {t_dot t_vec : HpConformingDOF n (fun _ ↦ p + 1) → ℝ}
    {q_dot q_vec : HpHomogBothDOF n (fun _ ↦ p + 1) → ℝ}
    (hrow1 : negSpecificHeatNeumannMatrix ρ cV lam hn hmesh p *ᵥ t_dot +
      (gkNeumannCouplingMatrix lam hn hmesh p)ᵀ *ᵥ q_vec = 0)
    (hrow2 : gkNeumannRelaxationMatrix τ hn hmesh p *ᵥ q_dot +
      gkNeumannCouplingMatrix lam hn hmesh p *ᵥ t_vec +
      gkNeumannConductivityMatrix κ hn hmesh p *ᵥ q_vec = 0) :
    Sum.elim t_vec q_vec ⬝ᵥ
        (gkNeumannPosBlockMatrixA ρ cV τ lam hn hmesh p *ᵥ Sum.elim t_dot q_dot) ≤ 0 :=
  energy_dissipation_of_balance' _ _ (posDef_gkNeumannConductivityMatrix κ hn hmesh p)
    (gk_neumann_semidiscrete_energy_balance ρ cV τ lam κ hn hmesh p hrow1 hrow2)
    (by simp)

end PureNeumannBlockSystems

end Papers.arxiv_2209_08525
end
