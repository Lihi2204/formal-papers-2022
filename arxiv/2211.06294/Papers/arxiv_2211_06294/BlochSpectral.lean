module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.BlochPropagators

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Bloch Spectral Decomposition and Exact Characteristic Polynomial Factorization

This module formalizes the phase-shift propagator intertwining, the unit-cell Bloch eigenspace
equivalence, simultaneous eigenvector correspondence, the discrete Bloch direct-sum isomorphism,
the characteristic polynomial factorization over `c`-th roots of unity, and the exact spectral
equivalence between the full `2(Z * c) × 2(Z * c)` chain and the family of `2Z × 2Z` unit-cell
Bloch shifted reduced monodromy matrices from Section 3.5 (lines 467--509) of Nassar, Norris,
and Huang (`arXiv:2211.06294v1`) under standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable section

private theorem matrix_map_ofReal_mul' {m n p : Type*} [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private theorem matrix_map_ofReal_fromBlocks' {m n p q : Type*}
    (A : Matrix m p ℝ) (B : Matrix m q ℝ) (C : Matrix n p ℝ) (D : Matrix n q ℝ) :
    (Matrix.fromBlocks A B C D).map Complex.ofReal =
      Matrix.fromBlocks (A.map Complex.ofReal) (B.map Complex.ofReal)
        (C.map Complex.ofReal) (D.map Complex.ofReal) :=
  Matrix.fromBlocks_map A B C D Complex.ofReal

private theorem fin_mul_step_induction {Z c : ℕ} [NeZero Z] [NeZero c] {α : Type*}
    (f : Fin (Z * c) → α) (step : α → α)
    (hstep : ∀ n : Fin (Z * c), f (n + unitCellOffset Z c) = step (f n)) (n : Fin (Z * c)) :
    f n = step^[((n : ℕ) / Z)] (f ⟨(n : ℕ) % Z, Nat.mod_lt _ (NeZero.pos Z) |>.trans_le
      (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩) := by
  have hZ : 0 < Z := NeZero.pos Z
  have hZle : Z ≤ Z * c := Nat.le_mul_of_pos_right Z (NeZero.pos c)
  have hrec : ∀ k r (hr : r < Z) (hkr : Z * k + r < Z * c),
      f ⟨Z * k + r, hkr⟩ = step^[k] (f ⟨r, lt_of_lt_of_le hr hZle⟩) := by
    intro k; induction k with
    | zero => intro r _ _; simp
    | succ k ih =>
        intro r hr hkr
        have hc2 : 1 < c := by nlinarith
        have hZlt : Z < Z * c := by nlinarith
        have hkr0 : Z * k + r < Z * c := by nlinarith
        have hadd : (⟨Z * k + r, hkr0⟩ : Fin (Z * c)) + unitCellOffset Z c =
            ⟨Z * (k + 1) + r, hkr⟩ := by
          ext; rw [Fin.val_add, val_unitCellOffset, Nat.mod_eq_of_lt hZlt]
          change (Z * k + r + Z) % (Z * c) = Z * (k + 1) + r
          rw [show Z * k + r + Z = Z * (k + 1) + r by ring, Nat.mod_eq_of_lt hkr]
        rw [← hadd, hstep _, ih r hr hkr0, Function.iterate_succ_apply']
  have hdiv : Z * ((n : ℕ) / Z) + (n : ℕ) % Z = (n : ℕ) := Nat.div_add_mod (n : ℕ) Z
  have hlt : Z * ((n : ℕ) / Z) + (n : ℕ) % Z < Z * c := by omega
  have h := hrec ((n : ℕ) / Z) ((n : ℕ) % Z) (Nat.mod_lt _ hZ) hlt
  rwa [show (⟨Z * ((n : ℕ) / Z) + (n : ℕ) % Z, hlt⟩ : Fin (Z * c)) = n from Fin.ext hdiv] at h

/-! ### Propagator Intertwining, Bloch Eigenspaces, and Spectral Decomposition -/

section BlochSpectral

theorem phaseShift_transpose_map_ofReal_mulVec_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c]
    {Q : ℂ} (hQc : Q ^ c = 1) (ψ : Fin Z ⊕ Fin Z → ℂ) :
    ((phaseShift (Z * c))ᵀ).map Complex.ofReal *ᵥ blochPhaseEmbed Z c Q ψ =
      blochPhaseEmbed Z c Q ((blochPhaseShift Z Q)ᴴ *ᵥ ψ) := by
  rw [phaseShift_def, Matrix.fromBlocks_transpose, Matrix.transpose_zero,
    matrix_map_ofReal_fromBlocks', blochPhaseShift_def, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, blochPhaseEmbed_def, Matrix.fromBlocks_mulVec,
    Matrix.fromBlocks_mulVec]
  ext x; rcases x with n | n <;>
    simp [shiftMatrix_transpose_map_ofReal_mulVec_blochEmbed Z c hQc]

theorem phaseShift_transpose_pow_mulVec_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) (ψ : Fin Z ⊕ Fin Z → ℂ) :
    (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ blochPhaseEmbed Z c Q ψ =
      Q • blochPhaseEmbed Z c Q ψ := by
  have hiter : ∀ r : ℕ,
      (((phaseShift (Z * c))ᵀ ^ r).map Complex.ofReal) *ᵥ blochPhaseEmbed Z c Q ψ =
        blochPhaseEmbed Z c Q (((blochPhaseShift Z Q)ᴴ ^ r) *ᵥ ψ) := fun r ↦ by
    induction r with
    | zero => simp [Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]
    | succ r ih =>
        rw [pow_succ', matrix_map_ofReal_mul', ← Matrix.mulVec_mulVec, ih,
          phaseShift_transpose_map_ofReal_mulVec_blochPhaseEmbed Z c hQc,
          pow_succ', ← Matrix.mulVec_mulVec]
  rw [hiter Z, blochPhaseShift_conjTranspose_pow_self, Matrix.smul_mulVec, Matrix.one_mulVec,
    map_smul]

/-- **Exact propagator intertwining**: for `Q ^ c = 1` and unit-cell periodic `(m, k)`,
`(chainFund m k t)_ℂ *ᵥ blochPhaseEmbed Z c Q ψ₀ = blochPhaseEmbed Z c Q (blochChainFund ... t *ᵥ
ψ₀)`. -/
theorem chainFund_map_ofReal_mulVec_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (t : ℝ) (ψ₀ : Fin Z ⊕ Fin Z → ℂ) :
    (chainFund m k t).map Complex.ofReal *ᵥ blochPhaseEmbed Z c Q ψ₀ =
      blochPhaseEmbed Z c Q
        (blochChainFund Z Q (cellProfile Z c m) (cellProfile Z c k) t *ᵥ ψ₀) := by
  let mC := cellProfile Z c m
  let kC := cellProfile Z c k
  have hmC : Continuous mC := continuous_cellProfile Z c hm
  have hkC : Continuous kC := continuous_cellProfile Z c hk
  have hmC0 : ∀ s i, mC s i ≠ 0 := fun s i ↦ by
    dsimp only [mC]; rw [cellProfile_apply]; exact hm0 s _
  let F : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ →L[ℝ] (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) :=
    ({ toFun := fun M ↦ blochPhaseEmbed Z c Q (M *ᵥ ψ₀)
       map_add' := fun A B ↦ by rw [Matrix.add_mulVec, map_add]
       map_smul' := fun r A ↦ by
         change blochPhaseEmbed Z c Q ((r • A) *ᵥ ψ₀) = r • blochPhaseEmbed Z c Q (A *ᵥ ψ₀)
         rw [Matrix.smul_mulVec, ← Complex.coe_smul, map_smul, Complex.coe_smul] } :
        Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ →ₗ[ℝ]
          (Fin (Z * c) ⊕ Fin (Z * c) → ℂ)).toContinuousLinearMap
  let φ : ℝ → Fin (Z * c) ⊕ Fin (Z * c) → ℂ :=
    fun s ↦ blochPhaseEmbed Z c Q (blochChainFund Z Q mC kC s *ᵥ ψ₀)
  have hφ : ∀ s, HasDerivAt φ ((chainMatrix (m s) (k s)).map Complex.ofReal *ᵥ φ s) s := fun s ↦ by
    refine (F.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_blochChainFund Z Q hmC hkC hmC0 s)).congr_deriv ?_
    change blochPhaseEmbed Z c Q ((blochChainMatrix Z Q (mC s) (kC s) *
      blochChainFund Z Q mC kC s) *ᵥ ψ₀) = _
    rw [← Matrix.mulVec_mulVec, ← chainMatrix_map_ofReal_mulVec_blochPhaseEmbed Z c hQc hmc hkc hm0]
  let u : ℝ → Fin (Z * c) → ℂ := fun s n ↦ φ s (Sum.inl n)
  let p : ℝ → Fin (Z * c) → ℂ := fun s n ↦ φ s (Sum.inr n)
  have hsol : IsComplexChainSol m k u p := by
    rw [isComplexChainSol_iff]; intro s n
    let evL : (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) →L[ℝ] ℂ :=
      ({ toFun := fun w ↦ w (Sum.inl n), map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℝ] ℂ).toContinuousLinearMap
    let evR : (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) →L[ℝ] ℂ :=
      ({ toFun := fun w ↦ w (Sum.inr n), map_add' := fun _ _ ↦ rfl,
         map_smul' := fun _ _ ↦ rfl } : _ →ₗ[ℝ] ℂ).toContinuousLinearMap
    have hblocks : (chainMatrix (m s) (k s)).map Complex.ofReal =
        Matrix.fromBlocks 0 (Matrix.diagonal fun j ↦ ((m s j : ℂ))⁻¹)
          (-((stiffMatrix (k s)).map Complex.ofReal)) 0 := by
      rw [chainMatrix_eq_fromBlocks, matrix_map_ofReal_fromBlocks',
        massMatrix_inv_eq_diagonal (hm0 s)]
      ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.diagonal_apply]
    have hstiff : ((stiffMatrix (k s)).map Complex.ofReal *ᵥ u s) n =
        (k s (n - 1) : ℂ) * (u s n - u s (n - 1)) - (k s n : ℂ) * (u s (n + 1) - u s n) := by
      apply Complex.ext
      · simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using
          stiffMatrix_mulVec_apply (k s) (fun j ↦ (u s j).re) n
      · simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using
          stiffMatrix_mulVec_apply (k s) (fun j ↦ (u s j).im) n
    have hφ_eq : φ s = Sum.elim (u s) (p s) := by ext x; rcases x with i | i <;> rfl
    constructor
    · refine (evL.hasFDerivAt.comp_hasDerivAt s (hφ s)).congr_deriv ?_
      change ((chainMatrix (m s) (k s)).map Complex.ofReal *ᵥ φ s) (Sum.inl n) = _
      rw [hφ_eq, hblocks, Matrix.fromBlocks_mulVec]
      simp [Matrix.mulVec_diagonal, div_eq_inv_mul]
    · refine (evR.hasFDerivAt.comp_hasDerivAt s (hφ s)).congr_deriv ?_
      change ((chainMatrix (m s) (k s)).map Complex.ofReal *ᵥ φ s) (Sum.inr n) = _
      rw [hφ_eq, hblocks, Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_inr, Matrix.zero_mulVec, add_zero, Matrix.neg_mulVec, Pi.neg_apply]
      change -((stiffMatrix (k s)).map Complex.ofReal *ᵥ u s) n = _
      rw [hstiff]; ring
  have hprop := complexChainStateVec_eq_chainFund_mulVec hm hk hm0 hsol t
  have h0 : complexChainStateVec u p 0 = blochPhaseEmbed Z c Q ψ₀ := by
    ext x; rcases x with n | n <;> simp [complexChainStateVec_apply, u, p, φ, blochChainFund_zero]
  have ht : complexChainStateVec u p t = φ t := by
    ext x; rcases x with n | n <;> simp [complexChainStateVec_apply, u, p]
  rw [ht, h0] at hprop; exact hprop.symm

theorem shiftedReducedMonodromy_map_ofReal_mulVec_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c]
    {Q : ℂ} (hQc : Q ^ c = 1) {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m)
    (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m)
    (hkc : IsCellPeriodic Z c k) (τ : ℝ) (ψ : Fin Z ⊕ Fin Z → ℂ) :
    (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ blochPhaseEmbed Z c Q ψ =
      blochPhaseEmbed Z c Q
        (blochShiftedReducedMonodromy Z Q (cellProfile Z c m) (cellProfile Z c k) τ *ᵥ ψ) := by
  rw [shiftedReducedMonodromy_def, reducedMonodromy_def, matrix_map_ofReal_mul',
    ← Matrix.mulVec_mulVec, chainFund_map_ofReal_mulVec_blochPhaseEmbed Z c hQc hm hk hm0 hmc hkc,
    phaseShift_transpose_map_ofReal_mulVec_blochPhaseEmbed Z c hQc,
    ← blochReducedMonodromy_def, Matrix.mulVec_mulVec, ← blochShiftedReducedMonodromy_def]

private theorem eq_blochEmbed_of_shift (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ)
    {u : Fin (Z * c) → ℂ} (hu : ∀ n : Fin (Z * c), u (n + unitCellOffset Z c) = Q * u n) :
    u = blochEmbed Z c Q (blochRestrict Z c u) := by
  have hpow : ∀ k (x : ℂ), (Q * ·)^[k] x = Q ^ k * x := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; simp [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
  ext n
  have h := fin_mul_step_induction u (Q * ·) hu n
  rw [hpow] at h
  simpa [blochEmbed_apply, blochRestrict_apply] using h

private theorem bloch_ker_mem_iff_eq_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) (φ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) :
    (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ = Q • φ ↔
      φ = blochPhaseEmbed Z c Q (blochPhaseRestrict Z c φ) := by
  constructor
  · intro heig
    have hblk : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) =
        Matrix.fromBlocks (((shiftMatrix (Z * c))ᵀ ^ Z).map Complex.ofReal) 0 0
          (((shiftMatrix (Z * c))ᵀ ^ Z).map Complex.ofReal) := by
      rw [phaseShift_transpose_pow_eq_fromBlocks, Matrix.fromBlocks_map]; simp
    have hl : ∀ n, (φ ∘ Sum.inl) (n + unitCellOffset Z c) = Q * (φ ∘ Sum.inl) n := fun n ↦ by
      have h := congrFun heig (Sum.inl n); rw [hblk] at h
      simpa [Matrix.fromBlocks_mulVec, shiftMatrix_transpose_pow_map_ofReal_mulVec_apply,
        natCast_eq_unitCellOffset] using h
    have hr : ∀ n, (φ ∘ Sum.inr) (n + unitCellOffset Z c) = Q * (φ ∘ Sum.inr) n := fun n ↦ by
      have h := congrFun heig (Sum.inr n); rw [hblk] at h
      simpa [Matrix.fromBlocks_mulVec, shiftMatrix_transpose_pow_map_ofReal_mulVec_apply,
        natCast_eq_unitCellOffset] using h
    have hL : (blochPhaseRestrict Z c φ) ∘ Sum.inl = blochRestrict Z c (φ ∘ Sum.inl) := by
      ext i; exact blochPhaseRestrict_apply_inl Z c φ i
    have hR : (blochPhaseRestrict Z c φ) ∘ Sum.inr = blochRestrict Z c (φ ∘ Sum.inr) := by
      ext i; exact blochPhaseRestrict_apply_inr Z c φ i
    ext x; rcases x with n | n
    · rw [blochPhaseEmbed_apply_inl, hL]
      exact congrFun (eq_blochEmbed_of_shift Z c Q hl) n
    · rw [blochPhaseEmbed_apply_inr, hR]
      exact congrFun (eq_blochEmbed_of_shift Z c Q hr) n
  · intro h; rw [h]; exact phaseShift_transpose_pow_mulVec_blochPhaseEmbed Z c hQc _

/-- Linear isomorphism from unit-cell phase space `(Fin Z ⊕ Fin Z → ℂ)` onto the `Q`-eigenspace
`ker (((phaseShift (Z * c))ᵀ ^ Z)_ℂ - Q • 1)` when `Q ^ c = 1`. -/
def blochEigenspaceEquiv (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ} (hQc : Q ^ c = 1) :
    (Fin Z ⊕ Fin Z → ℂ) ≃ₗ[ℂ]
      LinearMap.ker (Matrix.mulVecLin (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) -
        Q • LinearMap.id) where
  toFun ψ := ⟨blochPhaseEmbed Z c Q ψ, by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact phaseShift_transpose_pow_mulVec_blochPhaseEmbed Z c hQc ψ⟩
  invFun φ := blochPhaseRestrict Z c φ.1
  left_inv ψ := blochPhaseRestrict_blochPhaseEmbed Z c Q ψ
  right_inv φ := by
    ext x
    have hker : (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ.1 = Q • φ.1 := by
      have h := φ.2
      rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at h
    exact congrFun ((bloch_ker_mem_iff_eq_blochPhaseEmbed Z c hQc φ.1).1 hker).symm x
  map_add' ψ₁ ψ₂ := by ext x; simp
  map_smul' a ψ := by ext x; simp

/-- **Exact correspondence of simultaneous eigenvectors**: for `Q ^ c = 1`, `φ₀` is a
simultaneous `(Q, μ)`-eigenvector of `((phaseShift (Z * c))ᵀ ^ Z)_ℂ` and `(shiftedReducedMonodromy
m k τ)_ℂ` iff `φ₀ = blochPhaseEmbed Z c Q ψ₀` for a nonzero `μ`-eigenvector `ψ₀` of
`blochShiftedReducedMonodromy Z Q (cellProfile Z c m) (cellProfile Z c k) τ`. -/
theorem simultaneous_eigenvector_iff_bloch (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) (φ₀ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) (μ : ℂ) :
    (φ₀ ≠ 0 ∧
      (((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal) *ᵥ φ₀ = Q • φ₀ ∧
      (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ φ₀ = μ • φ₀) ↔
      ∃ ψ₀ : Fin Z ⊕ Fin Z → ℂ, ψ₀ ≠ 0 ∧ φ₀ = blochPhaseEmbed Z c Q ψ₀ ∧
        blochShiftedReducedMonodromy Z Q (cellProfile Z c m) (cellProfile Z c k) τ *ᵥ ψ₀ =
          μ • ψ₀ := by
  constructor
  · rintro ⟨hφ₀, hX, hY⟩
    have hmem := (bloch_ker_mem_iff_eq_blochPhaseEmbed Z c hQc φ₀).1 hX
    refine ⟨blochPhaseRestrict Z c φ₀, fun h0 ↦ hφ₀ (by rw [hmem, h0, map_zero]), hmem, ?_⟩
    apply blochPhaseEmbed_injective Z c Q
    rw [← shiftedReducedMonodromy_map_ofReal_mulVec_blochPhaseEmbed Z c hQc hm hk hm0 hmc hkc τ,
      ← hmem, hY, map_smul, ← hmem]
  · rintro ⟨ψ₀, hψ₀, rfl, hY⟩
    refine ⟨fun h0 ↦ hψ₀ (blochPhaseEmbed_injective Z c Q (h0.trans (map_zero _).symm)),
      phaseShift_transpose_pow_mulVec_blochPhaseEmbed Z c hQc ψ₀, ?_⟩
    rw [shiftedReducedMonodromy_map_ofReal_mulVec_blochPhaseEmbed Z c hQc hm hk hm0 hmc hkc τ ψ₀,
      hY, map_smul]

/-- The `c`-th roots of unity `Q_ℓ = exp (2π i ℓ / c)` indexing Bloch branches (`ℓ : Fin c`). -/
def blochRoot (c : ℕ) (ℓ : Fin c) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ))

theorem blochRoot_def (c : ℕ) (ℓ : Fin c) :
    blochRoot c ℓ = Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ)) := by rfl

@[simp, grind =] theorem blochRoot_apply (c : ℕ) (ℓ : Fin c) :
    blochRoot c ℓ = Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ)) := by rfl

theorem blochRoot_pow_eq_one (c : ℕ) [NeZero c] (ℓ : Fin c) : blochRoot c ℓ ^ c = 1 := by
  have hc : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
  rw [blochRoot_def, ← Complex.exp_nat_mul,
    show (c : ℂ) * (2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ)) =
      0 + (((ℓ : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hc]; ring]
  simp

theorem blochRoot_injective (c : ℕ) [NeZero c] : Function.Injective (blochRoot c) := by
  intro ℓ₁ ℓ₂ h
  rw [blochRoot_def, blochRoot_def, Complex.exp_eq_exp_iff_exists_int] at h
  obtain ⟨k, hk⟩ := h
  have hc : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne c)
  have heq : ∀ ℓ : Fin c, 2 * Real.pi * Complex.I * (ℓ : ℕ) / (c : ℕ) =
      ((2 * Real.pi * ((ℓ : ℕ) : ℝ) / (c : ℝ) : ℝ) : ℂ) * Complex.I := fun ℓ ↦ by push_cast; ring
  rw [heq ℓ₁, heq ℓ₂] at hk
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one, Complex.intCast_re,
    Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
  have hpi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hdiv : ((ℓ₁ : ℕ) : ℝ) / (c : ℝ) = ((ℓ₂ : ℕ) : ℝ) / (c : ℝ) + k := by
    field_simp [hc, hpi] at him ⊢; linarith
  have h1 : 0 ≤ ((ℓ₁ : ℕ) : ℝ) / c ∧ ((ℓ₁ : ℕ) : ℝ) / c < 1 :=
    ⟨by positivity, (div_lt_one (Nat.cast_pos.2 (NeZero.pos c))).2 (Nat.cast_lt.2 ℓ₁.isLt)⟩
  have h2 : 0 ≤ ((ℓ₂ : ℕ) : ℝ) / c ∧ ((ℓ₂ : ℕ) : ℝ) / c < 1 :=
    ⟨by positivity, (div_lt_one (Nat.cast_pos.2 (NeZero.pos c))).2 (Nat.cast_lt.2 ℓ₂.isLt)⟩
  have hk0 : k = 0 := by
    have : -1 < k ∧ k < 1 := ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < k),
      by exact_mod_cast (by linarith : (k : ℝ) < 1)⟩
    omega
  rw [hk0, Int.cast_zero, add_zero] at hdiv
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ hc).1 hdiv)

/-- Direct-sum Bloch isomorphism `(Fin c → (Fin Z ⊕ Fin Z → ℂ)) ≃ₗ[ℂ] (Fin (Z * c) ⊕ Fin (Z * c)
→ ℂ)`. -/
def blochDirectSumEquiv (Z c : ℕ) [NeZero Z] [NeZero c] :
    (Fin c → (Fin Z ⊕ Fin Z → ℂ)) ≃ₗ[ℂ] (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) := by
  let f : (Fin c → (Fin Z ⊕ Fin Z → ℂ)) →ₗ[ℂ] (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) :=
    { toFun := fun ψ ↦ ∑ ℓ : Fin c, blochPhaseEmbed Z c (blochRoot c ℓ) (ψ ℓ)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  let X : Matrix (Fin (Z * c) ⊕ Fin (Z * c)) (Fin (Z * c) ⊕ Fin (Z * c)) ℂ :=
    ((phaseShift (Z * c))ᵀ ^ Z).map Complex.ofReal
  let g : (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) → (Fin c → (Fin Z ⊕ Fin Z → ℂ)) :=
    fun φ ℓ ↦ (c : ℂ)⁻¹ • ∑ r : Fin c, (blochRoot c ℓ)⁻¹ ^ (r : ℕ) •
      blochPhaseRestrict Z c (X ^ (r : ℕ) *ᵥ φ)
  have hleft : Function.LeftInverse g f := fun ψ ↦ by
    ext ℓ idx
    have hpow : ∀ (m : Fin c) (r : ℕ) (v : Fin Z ⊕ Fin Z → ℂ),
        X ^ r *ᵥ blochPhaseEmbed Z c (blochRoot c m) v =
          blochRoot c m ^ r • blochPhaseEmbed Z c (blochRoot c m) v := fun m r v ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
            phaseShift_transpose_pow_mulVec_blochPhaseEmbed Z c (blochRoot_pow_eq_one c m),
            smul_smul, ← pow_succ]
    have hg : g (f ψ) ℓ = (c : ℂ)⁻¹ • ∑ m : Fin c,
        (∑ r : Fin c, ((blochRoot c ℓ)⁻¹ * blochRoot c m) ^ (r : ℕ)) • ψ m := by
      simp only [g, f, LinearMap.coe_mk, AddHom.coe_mk]
      simp_rw [Matrix.mulVec_sum, hpow, map_sum, map_smul, blochPhaseRestrict_blochPhaseEmbed,
        Finset.smul_sum, smul_smul, ← mul_pow]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, ← Finset.mul_sum]
    have hsum : ∀ m : Fin c,
        (∑ r : Fin c, ((blochRoot c ℓ)⁻¹ * blochRoot c m) ^ (r : ℕ)) =
          if m = ℓ then (c : ℂ) else 0 := fun m ↦ by
      set z := (blochRoot c ℓ)⁻¹ * blochRoot c m
      have hzc : z ^ c = 1 := by
        rw [mul_pow, inv_pow, blochRoot_pow_eq_one c ℓ, blochRoot_pow_eq_one c m, inv_one, one_mul]
      have hz1 : z = 1 ↔ m = ℓ := by
        have hne : blochRoot c ℓ ≠ 0 := by rw [blochRoot_def]; exact Complex.exp_ne_zero _
        refine ⟨fun hz ↦ blochRoot_injective c (by
          calc blochRoot c m = blochRoot c ℓ * z := by simp only [z]; field_simp [hne]
            _ = blochRoot c ℓ := by rw [hz, mul_one]),
          fun hm ↦ by subst hm; exact inv_mul_cancel₀ hne⟩
      by_cases hm : m = ℓ
      · simp [ite_eq_left_iff.mpr (fun h ↦ absurd hm h), hz1.2 hm]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm), Fin.sum_univ_eq_sum_range,
          geom_sum_eq (mt hz1.1 hm), hzc, sub_self, zero_div]
    rw [hg]
    simp_rw [hsum, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ]
    simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero (R := ℂ).2 (NeZero.ne c))]
  have hfin : Module.finrank ℂ (Fin c → (Fin Z ⊕ Fin Z → ℂ)) =
      Module.finrank ℂ (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) := by
    simp only [Module.finrank_pi_fintype, Fintype.card_sum, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul]; ring
  exact LinearEquiv.ofBijective f
    ⟨hleft.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1
      hleft.injective⟩

private theorem charpoly_blockDiagonal_local {m o R : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] [CommRing R] (M : o → Matrix m m R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k : o, (M k).charpoly := by
  have hch : (Matrix.blockDiagonal M).charmatrix =
      Matrix.blockDiagonal (fun k ↦ (M k).charmatrix) := by
    ext ⟨i, k₁⟩ ⟨j, k₂⟩
    by_cases hk : k₁ = k₂
    · subst hk; by_cases hij : i = j <;> simp [Matrix.blockDiagonal_apply, hij]
    · simp [Matrix.blockDiagonal_apply, hk]
  rw [Matrix.charpoly, hch, Matrix.det_blockDiagonal]; rfl

/-- **Full Bloch spectral factorization of the characteristic polynomial**: for any unit-cell
periodic `(m, k)`, the `2(Z*c) × 2(Z*c)` shifted reduced monodromy polynomial factors as the
product over all `c`-th roots of unity `blochRoot c ℓ` of the `2Z × 2Z` Bloch polynomials. -/
theorem charpoly_shiftedReducedMonodromy_eq_prod (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) :
    ((shiftedReducedMonodromy m k τ).map Complex.ofReal).charpoly =
      ∏ ℓ : Fin c,
        (blochShiftedReducedMonodromy Z (blochRoot c ℓ) (cellProfile Z c m)
          (cellProfile Z c k) τ).charpoly := by
  let Mblk : Fin c → Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
    fun ℓ ↦ blochShiftedReducedMonodromy Z (blochRoot c ℓ) (cellProfile Z c m)
      (cellProfile Z c k) τ
  let e1 : ((Fin Z ⊕ Fin Z) × Fin c → ℂ) ≃ₗ[ℂ] (Fin c → (Fin Z ⊕ Fin Z → ℂ)) :=
    { toFun := fun f ℓ x ↦ f (x, ℓ), invFun := fun g p ↦ g p.2 p.1,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let e := e1.trans (blochDirectSumEquiv Z c)
  have hinter : e.conj (Matrix.toLin' (Matrix.blockDiagonal Mblk)) =
      Matrix.toLin' ((shiftedReducedMonodromy m k τ).map Complex.ofReal) := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Matrix.toLin'_apply]
    have hmul : ∀ φ : (Fin Z ⊕ Fin Z) × Fin c → ℂ,
        e (Matrix.blockDiagonal Mblk *ᵥ φ) =
          (shiftedReducedMonodromy m k τ).map Complex.ofReal *ᵥ e φ := fun φ ↦ by
      have he_eq : e φ = ∑ ℓ : Fin c, blochPhaseEmbed Z c (blochRoot c ℓ) (fun x ↦ φ (x, ℓ)) :=
        rfl
      have hblk : Matrix.blockDiagonal Mblk *ᵥ φ =
          fun p ↦ (Mblk p.2 *ᵥ fun x ↦ φ (x, p.2)) p.1 := by
        ext ⟨i, ℓ⟩
        simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
      rw [he_eq, Matrix.mulVec_sum]
      simp_rw [fun ℓ ↦ shiftedReducedMonodromy_map_ofReal_mulVec_blochPhaseEmbed Z c
        (blochRoot_pow_eq_one c ℓ) hm hk hm0 hmc hkc τ (fun x ↦ φ (x, ℓ))]
      rw [show e (Matrix.blockDiagonal Mblk *ᵥ φ) =
        ∑ ℓ : Fin c, blochPhaseEmbed Z c (blochRoot c ℓ)
          (fun x ↦ (Matrix.blockDiagonal Mblk *ᵥ φ) (x, ℓ)) from rfl, hblk]
    rw [hmul (e.symm w), e.apply_symm_apply]
  have hchar := congrArg LinearMap.charpoly hinter
  rw [LinearEquiv.charpoly_conj, Matrix.charpoly_toLin', Matrix.charpoly_toLin',
    charpoly_blockDiagonal_local] at hchar
  exact hchar.symm

/-- **Exact spectral equivalence**: `μ` belongs to the spectrum of `(shiftedReducedMonodromy m k
τ)_ℂ` if and only if `μ` belongs to the spectrum of `blochShiftedReducedMonodromy Z (blochRoot c ℓ)
(cellProfile Z c m) (cellProfile Z c k) τ` for some `ℓ : Fin c`. -/
theorem mem_spectrum_shiftedReducedMonodromy_iff (Z c : ℕ) [NeZero Z] [NeZero c]
    {m k : ℝ → Fin (Z * c) → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) (hmc : IsCellPeriodic Z c m) (hkc : IsCellPeriodic Z c k)
    (τ : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ ((shiftedReducedMonodromy m k τ).map Complex.ofReal) ↔
      ∃ ℓ : Fin c, μ ∈ spectrum ℂ (blochShiftedReducedMonodromy Z (blochRoot c ℓ)
        (cellProfile Z c m) (cellProfile Z c k) τ) := by
  simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [charpoly_shiftedReducedMonodromy_eq_prod Z c hm hk hm0 hmc hkc τ,
    Polynomial.IsRoot.def, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp [Polynomial.IsRoot.def]

end BlochSpectral

end

end Papers.arxiv_2211_06294
