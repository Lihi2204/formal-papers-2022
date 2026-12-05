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

public import Papers.arxiv_2211_06294.BlochMatrices

/-!
# Unit-Cell Bloch Propagators, Monodromies, and Spatial Embedding Intertwining

This module formalizes the unit-cell Bloch fundamental propagator, full and reduced monodromy
matrices, `J`-unitarity and determinant preservation along trajectories, the reduced monodromy
power factorization, and the Bloch spatial embedding intertwining identities for unit-cell periodic
chains from Section 3.5 (lines 467--509) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`) under
standard Lean axioms.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex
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

private theorem val_fin_add_one {N : ℕ} [NeZero N] (i : Fin N) :
    ((i + 1 : Fin N) : ℕ) = if (i : ℕ) + 1 = N then 0 else (i : ℕ) + 1 := by
  have hN : 0 < N := NeZero.pos N
  by_cases h1 : N = 1
  · subst h1; have : (i : ℕ) = 0 := by omega
    simp
  · have hv1 : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rw [Fin.val_add, hv1]
    split_ifs with heq
    · rw [heq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)

private theorem val_fin_sub_one {N : ℕ} [NeZero N] (i : Fin N) :
    ((i - 1 : Fin N) : ℕ) = if (i : ℕ) = 0 then N - 1 else (i : ℕ) - 1 := by
  have hN : 0 < N := NeZero.pos N
  by_cases h1 : N = 1
  · subst h1; have : (i : ℕ) = 0 := by omega
    simp
  · have hv1 : ((1 : Fin N) : ℕ) = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    split_ifs with h0
    · rw [Fin.val_sub, h0, hv1, add_zero, Nat.mod_eq_of_lt (by omega)]
    · rw [Fin.coe_sub_iff_le.2 (by rw [Fin.le_def, hv1]; omega), hv1]

private theorem fin_add_one_eq_zero_iff {Z : ℕ} [NeZero Z] (i : Fin Z) :
    i + 1 = 0 ↔ (i : ℕ) + 1 = Z := by
  rw [Fin.ext_iff, Fin.val_zero, val_fin_add_one]
  split_ifs with h <;> simp [h]

private theorem norm_eq_one_of_pow_eq_one {c : ℕ} [NeZero c] {Q : ℂ} (hQc : Q ^ c = 1) :
    ‖Q‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg Q) (NeZero.ne c)).1
    (by simpa only [norm_pow, norm_one] using congrArg norm hQc)

private def matConjCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ({ toFun := fun A ↦ A.map (starRingEnd ℂ)
     map_add' := fun _ _ ↦ by ext i j; simp
     map_smul' := fun r A ↦ by
       ext i j; change starRingEnd ℂ (r • A i j) = r • starRingEnd ℂ (A i j)
       simp [Algebra.smul_def] } : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap

private def matConjTransCLM (n : Type*) [Fintype n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  ({ toFun := Matrix.conjTranspose
     map_add' := Matrix.conjTranspose_add
     map_smul' := fun c A ↦ by
       change (c • A)ᴴ = c • Aᴴ; rw [Matrix.conjTranspose_smul, star_trivial] } :
    Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap

private theorem continuous_finset_sum_op {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Unit-Cell Propagators and Reduced Monodromy Factorization -/

section UnitCellPropagators

/-- Unit-cell fundamental transition matrix `Φ_Q(t)` solving
`Φ̇_Q(t) = blochChainMatrix Z Q (m t) (k t) * Φ_Q(t)` with `Φ_Q(0) = 1`. -/
def blochChainFund (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (t : ℝ) :
    Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  TauCeti.dysonSeriesLeft (fun s ↦ blochChainMatrix Z Q (m s) (k s)) t

theorem blochChainFund_def (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (t : ℝ) :
    blochChainFund Z Q m k t =
      TauCeti.dysonSeriesLeft (fun s ↦ blochChainMatrix Z Q (m s) (k s)) t := by rfl

@[simp, grind =] theorem blochChainFund_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ)
    (t : ℝ) (i j : Fin Z ⊕ Fin Z) :
    blochChainFund Z Q m k t i j =
      TauCeti.dysonSeriesLeft (fun s ↦ blochChainMatrix Z Q (m s) (k s)) t i j := by rfl

@[simp] theorem blochChainFund_zero (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) :
    blochChainFund Z Q m k 0 = 1 := by
  rw [blochChainFund_def, TauCeti.dysonSeriesLeft_zero]

/-- Unit-cell full monodromy matrix `M_Q(T) = Φ_Q(T)`. -/
def blochMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (T : ℝ) :
    Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  blochChainFund Z Q m k T

theorem blochMonodromy_def (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (T : ℝ) :
    blochMonodromy Z Q m k T = blochChainFund Z Q m k T := by rfl

@[simp, grind =] theorem blochMonodromy_apply (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ)
    (T : ℝ) (i j : Fin Z ⊕ Fin Z) :
    blochMonodromy Z Q m k T i j = blochChainFund Z Q m k T i j := by rfl

/-- Unit-cell reduced monodromy matrix `𝐦_Q(τ) = Φ_Q(τ)`. -/
def blochReducedMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (τ : ℝ) :
    Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  blochChainFund Z Q m k τ

theorem blochReducedMonodromy_def (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (τ : ℝ) :
    blochReducedMonodromy Z Q m k τ = blochChainFund Z Q m k τ := by rfl

@[simp, grind =] theorem blochReducedMonodromy_apply (Z : ℕ) [NeZero Z] (Q : ℂ)
    (m k : ℝ → Fin Z → ℝ) (τ : ℝ) (i j : Fin Z ⊕ Fin Z) :
    blochReducedMonodromy Z Q m k τ i j = blochChainFund Z Q m k τ i j := by rfl

/-- Unit-cell shifted reduced monodromy matrix `𝐒(Q)ᴴ * 𝐦_Q(τ)`. -/
def blochShiftedReducedMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ) (τ : ℝ) :
    Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  (blochPhaseShift Z Q)ᴴ * blochReducedMonodromy Z Q m k τ

theorem blochShiftedReducedMonodromy_def (Z : ℕ) [NeZero Z] (Q : ℂ) (m k : ℝ → Fin Z → ℝ)
    (τ : ℝ) :
    blochShiftedReducedMonodromy Z Q m k τ =
      (blochPhaseShift Z Q)ᴴ * blochReducedMonodromy Z Q m k τ := by rfl

@[simp, grind =] theorem blochShiftedReducedMonodromy_apply (Z : ℕ) [NeZero Z] (Q : ℂ)
    (m k : ℝ → Fin Z → ℝ) (τ : ℝ) (i j : Fin Z ⊕ Fin Z) :
    blochShiftedReducedMonodromy Z Q m k τ i j =
      ((blochPhaseShift Z Q)ᴴ * blochReducedMonodromy Z Q m k τ) i j := by rfl

theorem continuous_blochChainMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) :
    Continuous (fun t ↦ blochChainMatrix Z Q (m t) (k t)) := by
  refine continuous_matrix fun i j ↦ ?_
  rcases i with i | i <;> rcases j with j | j
  · simp only [blochChainMatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.zero_apply]
    exact continuous_const
  · rw [show (fun t ↦ blochChainMatrix Z Q (m t) (k t) (Sum.inl i) (Sum.inr j)) =
        fun t ↦ if i = j then ((m t i : ℂ))⁻¹ else 0 from funext fun t ↦ by
      simp only [blochChainMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.map_apply,
        massMatrix_inv_eq_diagonal (hm0 t), Matrix.diagonal_apply]
      split_ifs <;> simp]
    split_ifs
    · exact (Complex.continuous_ofReal.comp ((continuous_apply i).comp hm)).inv₀
        fun t ↦ Complex.ofReal_ne_zero.2 (hm0 t i)
    · exact continuous_const
  · rw [show (fun t ↦ blochChainMatrix Z Q (m t) (k t) (Sum.inr i) (Sum.inl j)) =
        fun t ↦ -∑ r : Fin Z, (blochCompatMatrix Z Q)ᴴ i r * (k t r : ℂ) *
          blochCompatMatrix Z Q r j from funext fun t ↦ by
      rw [blochChainMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
        blochStiffMatrix_def, Matrix.mul_assoc]
      simp [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, mul_assoc]]
    exact (continuous_finset_sum_op Finset.univ fun r _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_apply r).comp hk))).mul continuous_const).neg
  · simp only [blochChainMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    exact continuous_const

theorem hasDerivAt_blochChainFund (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    HasDerivAt (blochChainFund Z Q m k)
      (blochChainMatrix Z Q (m t) (k t) * blochChainFund Z Q m k t) t := by
  rw [blochChainFund_def]
  exact TauCeti.hasDerivAt_dysonSeriesLeft (continuous_blochChainMatrix Z Q hm hk hm0) t

theorem continuous_blochChainFund (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) :
    Continuous (blochChainFund Z Q m k) :=
  continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_blochChainFund Z Q hm hk hm0 t).continuousAt

theorem blochChainFund_conj (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    blochChainFund Z (starRingEnd ℂ Q) m k t = (blochChainFund Z Q m k t).map (starRingEnd ℂ) := by
  let f : ℝ → Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
    fun s ↦ (blochChainFund Z Q m k s).map (starRingEnd ℂ)
  have hf : ∀ s, HasDerivAt f
      (blochChainMatrix Z (starRingEnd ℂ Q) (m s) (k s) * f s) s := fun s ↦ by
    refine ((matConjCLM _).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_blochChainFund Z Q hm hk hm0 s)).congr_deriv ?_
    change (blochChainMatrix Z Q (m s) (k s) * blochChainFund Z Q m k s).map (starRingEnd ℂ) = _
    rw [Matrix.map_mul (f := starRingEnd ℂ), blochChainMatrix_conj]
  have hf0 : f 0 = 1 := by
    change (blochChainFund Z Q m k 0).map (starRingEnd ℂ) = 1
    rw [blochChainFund_zero]; exact Matrix.map_one _ (map_zero _) (map_one _)
  have huniq := TauCeti.eq_dysonSeriesLeft_mul
    (continuous_blochChainMatrix Z (starRingEnd ℂ Q) hm hk hm0) hf t
  rw [hf0, Matrix.mul_one] at huniq
  exact huniq.symm

theorem blochShiftedReducedMonodromy_conj (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    blochShiftedReducedMonodromy Z (starRingEnd ℂ Q) m k τ =
      (blochShiftedReducedMonodromy Z Q m k τ).map (starRingEnd ℂ) := by
  rw [blochShiftedReducedMonodromy_def, blochShiftedReducedMonodromy_def,
    blochReducedMonodromy_def, blochReducedMonodromy_def, blochChainFund_conj Z Q hm hk hm0 τ,
    blochPhaseShift_conj,
    show ((blochPhaseShift Z Q).map (starRingEnd ℂ))ᴴ =
      ((blochPhaseShift Z Q)ᴴ).map (starRingEnd ℂ) by ext i j; simp,
    ← Matrix.map_mul (f := starRingEnd ℂ)]

theorem det_blochChainFund (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    (blochChainFund Z Q m k t).det = 1 := by
  have hd : ∀ s, HasDerivAt (fun r ↦ (blochChainFund Z Q m k r).det) 0 s := fun s ↦ by
    have hdet := Matrix.hasDerivAt_det_of_mul_left
      (A := fun r ↦ blochChainMatrix Z Q (m r) (k r)) (X := blochChainFund Z Q m k)
      (hasDerivAt_blochChainFund Z Q hm hk hm0 s)
    rwa [trace_blochChainMatrix, zero_mul] at hdet
  simpa only [blochChainFund_zero, Matrix.det_one] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

theorem det_blochReducedMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    (blochReducedMonodromy Z Q m k τ).det = 1 :=
  det_blochChainFund Z Q hm hk hm0 τ

theorem det_blochMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (T : ℝ) :
    (blochMonodromy Z Q m k T).det = 1 :=
  det_blochChainFund Z Q hm hk hm0 T

theorem det_blochShiftedReducedMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    (blochShiftedReducedMonodromy Z Q m k τ).det = Q ^ 2 := by
  rw [blochShiftedReducedMonodromy_def, Matrix.det_mul, det_blochPhaseShift_conjTranspose,
    det_blochReducedMonodromy Z Q hm hk hm0 τ, mul_one]

theorem isJUnitary_blochChainFund (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) :
    IsJUnitary (blochChainFund Z Q m k t) := by
  rw [isJUnitary_iff]
  have hd : ∀ s, HasDerivAt
      (fun r ↦ (blochChainFund Z Q m k r)ᴴ * Matrix.J (Fin Z) ℂ * blochChainFund Z Q m k r) 0 s :=
    fun s ↦ by
      have hΦ := hasDerivAt_blochChainFund Z Q hm hk hm0 s
      have hΦH := (matConjTransCLM _).hasFDerivAt.comp_hasDerivAt s hΦ
      refine ((hΦH.mul_const (Matrix.J (Fin Z) ℂ)).mul hΦ).congr_deriv ?_
      calc (blochChainMatrix Z Q (m s) (k s) * blochChainFund Z Q m k s)ᴴ *
              Matrix.J (Fin Z) ℂ * blochChainFund Z Q m k s +
            (blochChainFund Z Q m k s)ᴴ * Matrix.J (Fin Z) ℂ *
              (blochChainMatrix Z Q (m s) (k s) * blochChainFund Z Q m k s)
          = (blochChainFund Z Q m k s)ᴴ *
              ((blochChainMatrix Z Q (m s) (k s))ᴴ * Matrix.J (Fin Z) ℂ +
                Matrix.J (Fin Z) ℂ * blochChainMatrix Z Q (m s) (k s)) *
              blochChainFund Z Q m k s := by
                rw [Matrix.conjTranspose_mul, Matrix.mul_add, Matrix.add_mul]
                simp only [Matrix.mul_assoc]
        _ = 0 := by rw [blochChainMatrix_J_antiHermitian, Matrix.mul_zero, Matrix.zero_mul]
  simpa only [blochChainFund_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] using
    is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

theorem isJUnitary_blochReducedMonodromy (Z : ℕ) [NeZero Z] (Q : ℂ) {m k : ℝ → Fin Z → ℝ}
    (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0) (τ : ℝ) :
    IsJUnitary (blochReducedMonodromy Z Q m k τ) :=
  isJUnitary_blochChainFund Z Q hm hk hm0 τ

theorem isJUnitary_blochShiftedReducedMonodromy (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1)
    {m k : ℝ → Fin Z → ℝ} (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0)
    (τ : ℝ) :
    IsJUnitary (blochShiftedReducedMonodromy Z Q m k τ) := by
  rw [blochShiftedReducedMonodromy_def]
  have hSH : IsJUnitary (blochPhaseShift Z Q)ᴴ := by
    rw [isJUnitary_iff, Matrix.conjTranspose_conjTranspose]
    calc blochPhaseShift Z Q * Matrix.J (Fin Z) ℂ * (blochPhaseShift Z Q)ᴴ
        = blochPhaseShift Z Q *
            ((blochPhaseShift Z Q)ᴴ * Matrix.J (Fin Z) ℂ * blochPhaseShift Z Q) *
            (blochPhaseShift Z Q)ᴴ := by
              rw [(isJUnitary_iff (blochPhaseShift Z Q)).1 (isJUnitary_blochPhaseShift Z hQ)]
      _ = (blochPhaseShift Z Q * (blochPhaseShift Z Q)ᴴ) * Matrix.J (Fin Z) ℂ *
            (blochPhaseShift Z Q * (blochPhaseShift Z Q)ᴴ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.J (Fin Z) ℂ := by
            rw [blochPhaseShift_mul_conjTranspose Z hQ, Matrix.one_mul, Matrix.mul_one]
  exact hSH.mul (isJUnitary_blochReducedMonodromy Z Q hm hk hm0 τ)

/-- Unit-cell propagator shift law under progressive covariance (`‖Q‖ = 1`). -/
theorem blochChainFund_add_of_isProgCovariant (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1)
    {m k : ℝ → Fin Z → ℝ} (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0)
    {τ : ℝ} (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ) (t : ℝ) :
    blochChainFund Z Q m k (t + τ) =
      blochPhaseShift Z Q * blochChainFund Z Q m k t * (blochPhaseShift Z Q)ᴴ *
        blochReducedMonodromy Z Q m k τ := by
  let p := fun s ↦ blochChainMatrix Z Q (m (s + τ)) (k (s + τ))
  have hp : Continuous p :=
    (continuous_blochChainMatrix Z Q hm hk hm0).comp (continuous_id.add continuous_const)
  let f₁ := fun s ↦ blochChainFund Z Q m k (s + τ)
  let f₂ := fun s ↦ blochPhaseShift Z Q * blochChainFund Z Q m k s * (blochPhaseShift Z Q)ᴴ *
    blochReducedMonodromy Z Q m k τ
  have hf₁ : ∀ s, HasDerivAt f₁ (p s * f₁ s) s := fun s ↦
    (hasDerivAt_blochChainFund Z Q hm hk hm0 (s + τ)).comp_add_const s τ
  have hf₂ : ∀ s, HasDerivAt f₂ (p s * f₂ s) s := fun s ↦ by
    refine ((((hasDerivAt_blochChainFund Z Q hm hk hm0 s).const_mul
      (blochPhaseShift Z Q)).mul_const ((blochPhaseShift Z Q)ᴴ)).mul_const
      (blochReducedMonodromy Z Q m k τ)).congr_deriv ?_
    calc blochPhaseShift Z Q * (blochChainMatrix Z Q (m s) (k s) * blochChainFund Z Q m k s) *
            (blochPhaseShift Z Q)ᴴ * blochReducedMonodromy Z Q m k τ
        = (blochPhaseShift Z Q * blochChainMatrix Z Q (m s) (k s) *
              ((blochPhaseShift Z Q)ᴴ * blochPhaseShift Z Q)) *
            blochChainFund Z Q m k s * (blochPhaseShift Z Q)ᴴ *
            blochReducedMonodromy Z Q m k τ := by
              rw [blochPhaseShift_conjTranspose_mul Z hQ, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = (blochPhaseShift Z Q * blochChainMatrix Z Q (m s) (k s) * (blochPhaseShift Z Q)ᴴ) *
            (blochPhaseShift Z Q * blochChainFund Z Q m k s * (blochPhaseShift Z Q)ᴴ *
              blochReducedMonodromy Z Q m k τ) := by simp only [Matrix.mul_assoc]
      _ = p s * f₂ s := by
            dsimp only [p, f₂]
            rw [← blochChainMatrix_add_of_isProgCovariant Z hQ hmc hkc hm0 s]
  have h1 := TauCeti.eq_dysonSeriesLeft_mul hp hf₁ t
  have h2 := TauCeti.eq_dysonSeriesLeft_mul hp hf₂ t
  rw [show f₁ 0 = f₂ 0 by
    simp [f₁, f₂, blochReducedMonodromy_def, blochChainFund_zero,
      blochPhaseShift_mul_conjTranspose Z hQ]] at h1
  exact h1.trans h2.symm

theorem blochChainFund_natCast_mul_of_isProgCovariant (Z : ℕ) [NeZero Z] {Q : ℂ} (hQ : ‖Q‖ = 1)
    {m k : ℝ → Fin Z → ℝ} (hm : Continuous m) (hk : Continuous k) (hm0 : ∀ t i, m t i ≠ 0)
    {τ : ℝ} (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ) (r : ℕ) :
    blochChainFund Z Q m k ((r : ℝ) * τ) =
      blochPhaseShift Z Q ^ r * blochShiftedReducedMonodromy Z Q m k τ ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        blochChainFund_add_of_isProgCovariant Z hQ hm hk hm0 hmc hkc, ih,
        pow_succ' (blochPhaseShift Z Q), pow_succ (blochShiftedReducedMonodromy Z Q m k τ),
        blochShiftedReducedMonodromy_def]
      simp only [Matrix.mul_assoc]

/-- **Unit-cell reduced monodromy factorization**: when `‖Q‖ = 1` and `(m, k)` is progressively
covariant with step `τ`, `blochMonodromy Z Q m k (Z * τ) = Q⁻¹ • (blochShiftedReducedMonodromy Z Q
m k τ) ^ Z`. -/
theorem blochMonodromy_eq_smul_shiftedReducedMonodromy_pow (Z : ℕ) [NeZero Z] {Q : ℂ}
    (hQ : ‖Q‖ = 1) {m k : ℝ → Fin Z → ℝ} (hm : Continuous m) (hk : Continuous k)
    (hm0 : ∀ t i, m t i ≠ 0) {τ : ℝ} (hmc : IsProgCovariant m τ) (hkc : IsProgCovariant k τ) :
    blochMonodromy Z Q m k ((Z : ℝ) * τ) =
      Q⁻¹ • blochShiftedReducedMonodromy Z Q m k τ ^ Z := by
  rw [blochMonodromy_def, blochChainFund_natCast_mul_of_isProgCovariant Z hQ hm hk hm0 hmc hkc Z,
    blochPhaseShift_pow_self Z hQ, Matrix.smul_mul, Matrix.one_mul]

end UnitCellPropagators

/-! ### Bloch Embedding and Exact Spatial Intertwining -/

section BlochEmbedding

/-- Bloch spatial embedding `(Fin Z → ℂ) →ₗ[ℂ] (Fin (Z * c) → ℂ)` mapping `v` to
`n ↦ Q ^ (n / Z) * v (n % Z)`. -/
def blochEmbed (Z c : ℕ) [NeZero Z] (Q : ℂ) :
    (Fin Z → ℂ) →ₗ[ℂ] (Fin (Z * c) → ℂ) where
  toFun v n := Q ^ ((n : ℕ) / Z) * v ⟨(n : ℕ) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩
  map_add' _ _ := by ext n; simp [mul_add]
  map_smul' a v := by ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem blochEmbed_def (Z c : ℕ) [NeZero Z] (Q : ℂ) (v : Fin Z → ℂ) :
    blochEmbed Z c Q v = fun n : Fin (Z * c) ↦
      Q ^ ((n : ℕ) / Z) * v ⟨(n : ℕ) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by rfl

@[simp, grind =] theorem blochEmbed_apply (Z c : ℕ) [NeZero Z] (Q : ℂ)
    (v : Fin Z → ℂ) (n : Fin (Z * c)) :
    blochEmbed Z c Q v n =
      Q ^ ((n : ℕ) / Z) * v ⟨(n : ℕ) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by rfl

/-- Restriction of a `Z * c`-node vector to the first unit cell `Fin Z`. -/
def blochRestrict (Z c : ℕ) [NeZero c] :
    (Fin (Z * c) → ℂ) →ₗ[ℂ] (Fin Z → ℂ) where
  toFun u i := u ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem blochRestrict_def (Z c : ℕ) [NeZero c] (u : Fin (Z * c) → ℂ) :
    blochRestrict Z c u = fun i : Fin Z ↦
      u ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩ := by rfl

@[simp, grind =] theorem blochRestrict_apply (Z c : ℕ) [NeZero c]
    (u : Fin (Z * c) → ℂ) (i : Fin Z) :
    blochRestrict Z c u i =
      u ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩ := by rfl

@[simp] theorem blochRestrict_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ)
    (v : Fin Z → ℂ) : blochRestrict Z c (blochEmbed Z c Q v) = v := by
  ext i; simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]

theorem blochEmbed_injective (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ) :
    Function.Injective (blochEmbed Z c Q) :=
  Function.LeftInverse.injective (blochRestrict_blochEmbed Z c Q)

/-- Phase-space Bloch embedding `(Fin Z ⊕ Fin Z → ℂ) →ₗ[ℂ] (Fin (Z * c) ⊕ Fin (Z * c) → ℂ)`. -/
def blochPhaseEmbed (Z c : ℕ) [NeZero Z] (Q : ℂ) :
    (Fin Z ⊕ Fin Z → ℂ) →ₗ[ℂ] (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) where
  toFun ψ := Sum.elim (blochEmbed Z c Q (ψ ∘ Sum.inl)) (blochEmbed Z c Q (ψ ∘ Sum.inr))
  map_add' ψ₁ ψ₂ := by
    ext x; rcases x with n | n <;>
      simp [blochEmbed_apply, show ∀ z : Fin Z, (ψ₁ + ψ₂) (Sum.inl z) = ψ₁ (Sum.inl z) +
        ψ₂ (Sum.inl z) from fun _ ↦ rfl, show ∀ z : Fin Z, (ψ₁ + ψ₂) (Sum.inr z) =
        ψ₁ (Sum.inr z) + ψ₂ (Sum.inr z) from fun _ ↦ rfl, mul_add]
  map_smul' a ψ := by
    ext x; rcases x with n | n <;>
      simp [blochEmbed_apply, show ∀ z : Fin Z, (a • ψ) (Sum.inl z) = a * ψ (Sum.inl z) from
        fun _ ↦ rfl, show ∀ z : Fin Z, (a • ψ) (Sum.inr z) = a * ψ (Sum.inr z) from
        fun _ ↦ rfl, mul_left_comm]

theorem blochPhaseEmbed_def (Z c : ℕ) [NeZero Z] (Q : ℂ) (ψ : Fin Z ⊕ Fin Z → ℂ) :
    blochPhaseEmbed Z c Q ψ =
      Sum.elim (blochEmbed Z c Q (ψ ∘ Sum.inl)) (blochEmbed Z c Q (ψ ∘ Sum.inr)) := by rfl

@[simp, grind =] theorem blochPhaseEmbed_apply_inl (Z c : ℕ) [NeZero Z] (Q : ℂ)
    (ψ : Fin Z ⊕ Fin Z → ℂ) (n : Fin (Z * c)) :
    blochPhaseEmbed Z c Q ψ (Sum.inl n) = blochEmbed Z c Q (ψ ∘ Sum.inl) n := by rfl

@[simp, grind =] theorem blochPhaseEmbed_apply_inr (Z c : ℕ) [NeZero Z] (Q : ℂ)
    (ψ : Fin Z ⊕ Fin Z → ℂ) (n : Fin (Z * c)) :
    blochPhaseEmbed Z c Q ψ (Sum.inr n) = blochEmbed Z c Q (ψ ∘ Sum.inr) n := by rfl

/-- Phase-space restriction to the first unit cell `Fin Z ⊕ Fin Z`. -/
def blochPhaseRestrict (Z c : ℕ) [NeZero c] :
    (Fin (Z * c) ⊕ Fin (Z * c) → ℂ) →ₗ[ℂ] (Fin Z ⊕ Fin Z → ℂ) where
  toFun φ := Sum.elim (blochRestrict Z c (φ ∘ Sum.inl)) (blochRestrict Z c (φ ∘ Sum.inr))
  map_add' _ _ := by ext x; rcases x with i | i <;> rfl
  map_smul' _ _ := by ext x; rcases x with i | i <;> rfl

theorem blochPhaseRestrict_def (Z c : ℕ) [NeZero c]
    (φ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) :
    blochPhaseRestrict Z c φ =
      Sum.elim (blochRestrict Z c (φ ∘ Sum.inl)) (blochRestrict Z c (φ ∘ Sum.inr)) := by rfl

@[simp, grind =] theorem blochPhaseRestrict_apply_inl (Z c : ℕ) [NeZero c]
    (φ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) (i : Fin Z) :
    blochPhaseRestrict Z c φ (Sum.inl i) = blochRestrict Z c (φ ∘ Sum.inl) i := by rfl

@[simp, grind =] theorem blochPhaseRestrict_apply_inr (Z c : ℕ) [NeZero c]
    (φ : Fin (Z * c) ⊕ Fin (Z * c) → ℂ) (i : Fin Z) :
    blochPhaseRestrict Z c φ (Sum.inr i) = blochRestrict Z c (φ ∘ Sum.inr) i := by rfl

@[simp] theorem blochPhaseRestrict_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ)
    (ψ : Fin Z ⊕ Fin Z → ℂ) : blochPhaseRestrict Z c (blochPhaseEmbed Z c Q ψ) = ψ := by
  ext x; rcases x with i | i
  · simp [blochPhaseRestrict_apply_inl, blochRestrict_apply, Nat.div_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt i.isLt]
  · simp [blochPhaseRestrict_apply_inr, blochRestrict_apply, Nat.div_eq_of_lt i.isLt,
      Nat.mod_eq_of_lt i.isLt]

theorem blochPhaseEmbed_injective (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ) :
    Function.Injective (blochPhaseEmbed Z c Q) :=
  Function.LeftInverse.injective (blochPhaseRestrict_blochPhaseEmbed Z c Q)

/-- Restriction of a `Z * c`-node profile `a` to the unit cell `Fin Z`. -/
def cellProfile (Z c : ℕ) [NeZero c] (a : ℝ → Fin (Z * c) → ℝ) (t : ℝ)
    (i : Fin Z) : ℝ :=
  a t ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩

theorem cellProfile_def (Z c : ℕ) [NeZero c] (a : ℝ → Fin (Z * c) → ℝ) :
    cellProfile Z c a = fun t (i : Fin Z) ↦
      a t ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩ := by rfl

@[simp, grind =] theorem cellProfile_apply (Z c : ℕ) [NeZero c]
    (a : ℝ → Fin (Z * c) → ℝ) (t : ℝ) (i : Fin Z) :
    cellProfile Z c a t i =
      a t ⟨(i : ℕ), lt_of_lt_of_le i.isLt (Nat.le_mul_of_pos_right Z (NeZero.pos c))⟩ := by rfl

theorem continuous_cellProfile (Z c : ℕ) [NeZero c] {a : ℝ → Fin (Z * c) → ℝ}
    (ha : Continuous a) : Continuous (cellProfile Z c a) :=
  continuous_pi fun _i ↦ (continuous_apply _).comp ha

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

private theorem cellProfile_eq_of_isCellPeriodic (Z c : ℕ) [NeZero Z] [NeZero c]
    {a : ℝ → Fin (Z * c) → ℝ} (ha : IsCellPeriodic Z c a) (t : ℝ) (n : Fin (Z * c)) :
    a t n = cellProfile Z c a t ⟨(n : ℕ) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ := by
  have h := fin_mul_step_induction (a t) id (fun m ↦ (isCellPeriodic_iff Z c a).1 ha t m) n
  rw [cellProfile_apply]
  simpa only [Function.iterate_id, id_eq] using h

theorem isProgCovariant_cellProfile (Z c : ℕ) [NeZero Z] [NeZero c] {a : ℝ → Fin (Z * c) → ℝ}
    {τ : ℝ} (hp : IsProgCovariant a τ) (hc : IsCellPeriodic Z c a) :
    IsProgCovariant (cellProfile Z c a) τ := by
  rw [isProgCovariant_iff]; intro t i
  have hZ : 0 < Z := NeZero.pos Z
  have hZle : Z ≤ Z * c := Nat.le_mul_of_pos_right Z (NeZero.pos c)
  rw [cellProfile_apply, (isProgCovariant_iff a τ).1 hp t _,
    cellProfile_eq_of_isCellPeriodic Z c hc t _, cellProfile_apply]
  congr 1; ext
  rw [val_fin_sub_one, val_fin_sub_one]
  by_cases hi0 : (i : ℕ) = 0
  · rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne c) with ⟨c', hc'⟩
    have hZc1 : Z * c - 1 = Z * c' + (Z - 1) := by rw [hc', Nat.mul_succ]; omega
    simp [hi0, hZc1, Nat.mod_eq_of_lt (show Z - 1 < Z by omega)]
  · simp [hi0, Nat.mod_eq_of_lt (show (i : ℕ) - 1 < Z by omega)]

private theorem blochEmbed_apply_add_one (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) (v : Fin Z → ℂ) (n : Fin (Z * c)) :
    blochEmbed Z c Q v (n + 1) =
      Q ^ ((n : ℕ) / Z) *
        ((if (n : ℕ) % Z + 1 = Z then Q else 1) *
          v (⟨(n : ℕ) % Z, Nat.mod_lt _ (NeZero.pos Z)⟩ + 1)) := by
  have hZ : 0 < Z := NeZero.pos Z
  let r : Fin Z := ⟨(n : ℕ) % Z, Nat.mod_lt _ hZ⟩
  have hq_lt : (n : ℕ) / Z < c := (Nat.div_lt_iff_lt_mul hZ).2 (mul_comm Z c ▸ n.isLt)
  have hn_dec : Z * ((n : ℕ) / Z) + (r : ℕ) = (n : ℕ) := Nat.div_add_mod (n : ℕ) Z
  rw [blochEmbed_apply, val_fin_add_one]
  by_cases hr : (r : ℕ) + 1 = Z
  · have hr1 : r + 1 = 0 := (fin_add_one_eq_zero_iff (Z := Z) r).2 hr
    have hn1 : (n : ℕ) + 1 = Z * ((n : ℕ) / Z + 1) := by nlinarith
    have hZ0 : (⟨0, hZ⟩ : Fin Z) = 0 := rfl
    have hrmod : (n : ℕ) % Z + 1 = Z := hr
    by_cases hqc : (n : ℕ) / Z + 1 < c
    · have hne : (n : ℕ) + 1 ≠ Z * c := by nlinarith
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      simp only [hn1, Nat.mul_div_right _ hZ, Nat.mul_mod_right, hZ0, hrmod, ↓reduceIte]
      change Q ^ ((n : ℕ) / Z + 1) * v 0 = Q ^ ((n : ℕ) / Z) * (Q * v (r + 1))
      rw [hr1, pow_succ']; ring
    · have hqc_eq : (n : ℕ) / Z + 1 = c := by omega
      have hn_eq : (n : ℕ) + 1 = Z * c := by rw [hn1, hqc_eq]
      simp only [hn_eq, ↓reduceIte, Nat.zero_div, pow_zero, Nat.zero_mod, hZ0, hrmod]
      rw [hr1, ← mul_assoc, ← pow_succ, hqc_eq, hQc, one_mul]
  · have hr_lt : (r : ℕ) + 1 < Z := Nat.lt_of_le_of_ne r.isLt hr
    have hlt : (n : ℕ) + 1 < Z * c := by nlinarith
    have hne : (n : ℕ) + 1 ≠ Z * c := hlt.ne
    have hn_eq2 : (n : ℕ) + 1 = Z * ((n : ℕ) / Z) + ((r : ℕ) + 1) := by omega
    have hdiv : ((n : ℕ) + 1) / Z = (n : ℕ) / Z := by
      rw [hn_eq2, Nat.mul_add_div hZ, Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : ((n : ℕ) + 1) % Z = (r : ℕ) + 1 := by
      rw [hn_eq2, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    have hrval : ((r + 1 : Fin Z) : ℕ) = (r : ℕ) + 1 := by
      rw [val_fin_add_one]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hr
    have hrmod : (n : ℕ) % Z + 1 ≠ Z := hr
    simp only [hne, ↓reduceIte, hdiv, hmod, hrmod, one_mul]
    congr 2; exact Fin.ext hrval.symm

theorem compatMatrix_map_ofReal_mulVec_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) (v : Fin Z → ℂ) :
    (compatMatrix (Z * c)).map Complex.ofReal *ᵥ blochEmbed Z c Q v =
      blochEmbed Z c Q (blochCompatMatrix Z Q *ᵥ v) := by
  ext n
  have hcomp : ∀ (N : ℕ) [NeZero N] (w : Fin N → ℂ) (i : Fin N),
      ((compatMatrix N).map Complex.ofReal *ᵥ w) i = w (i + 1) - w i := fun N _ w i ↦ by
    simp [Matrix.mulVec, dotProduct, compatMatrix_apply, sub_mul, apply_ite Complex.ofReal]
  rw [hcomp (Z * c), blochEmbed_apply_add_one Z c hQc, blochEmbed_apply,
    blochEmbed_apply, blochCompatMatrix_mulVec_apply]
  ring

theorem shiftMatrix_transpose_map_ofReal_mulVec_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c]
    {Q : ℂ} (hQc : Q ^ c = 1) (v : Fin Z → ℂ) :
    ((shiftMatrix (Z * c))ᵀ).map Complex.ofReal *ᵥ blochEmbed Z c Q v =
      blochEmbed Z c Q ((blochShiftMatrix Z Q)ᴴ *ᵥ v) := by
  have hS1 : ((shiftMatrix (Z * c))ᵀ).map Complex.ofReal =
      (compatMatrix (Z * c)).map Complex.ofReal + 1 := by
    ext i j
    simp [compatMatrix_eq_shiftMatrix_transpose_sub_one, Matrix.one_apply, apply_ite Complex.ofReal]
  have hS2 : (blochShiftMatrix Z Q)ᴴ = blochCompatMatrix Z Q + 1 := by
    rw [blochCompatMatrix_eq_conjTranspose_sub_one, sub_add_cancel]
  rw [hS1, hS2, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    compatMatrix_map_ofReal_mulVec_blochEmbed Z c hQc, map_add]

theorem shiftMatrix_map_ofReal_mulVec_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) (v : Fin Z → ℂ) :
    (shiftMatrix (Z * c)).map Complex.ofReal *ᵥ blochEmbed Z c Q v =
      blochEmbed Z c Q (blochShiftMatrix Z Q *ᵥ v) := by
  have hQ := norm_eq_one_of_pow_eq_one hQc
  have h1 := congrArg (fun w ↦ (shiftMatrix (Z * c)).map Complex.ofReal *ᵥ w)
    (shiftMatrix_transpose_map_ofReal_mulVec_blochEmbed Z c hQc (blochShiftMatrix Z Q *ᵥ v))
  rw [Matrix.mulVec_mulVec, ← matrix_map_ofReal_mul', shiftMatrix_mul_transpose,
    Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec,
    Matrix.mulVec_mulVec, blochShiftMatrix_conjTranspose_mul Z hQ, Matrix.one_mulVec] at h1
  exact h1.symm

theorem compatMatrix_transpose_map_ofReal_mulVec_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c]
    {Q : ℂ} (hQc : Q ^ c = 1) (v : Fin Z → ℂ) :
    ((compatMatrix (Z * c))ᵀ).map Complex.ofReal *ᵥ blochEmbed Z c Q v =
      blochEmbed Z c Q ((blochCompatMatrix Z Q)ᴴ *ᵥ v) := by
  have h1 : ((compatMatrix (Z * c))ᵀ).map Complex.ofReal =
      (shiftMatrix (Z * c)).map Complex.ofReal - 1 := by
    ext i j
    have ht := congrArg Matrix.transpose (compatMatrix_eq_shiftMatrix_transpose_sub_one (Z * c))
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, Matrix.transpose_one] at ht
    simp [ht, Matrix.one_apply, apply_ite Complex.ofReal]
  have h2 : (blochCompatMatrix Z Q)ᴴ = blochShiftMatrix Z Q - 1 := by
    simpa only [Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_one] using
      congrArg Matrix.conjTranspose (blochCompatMatrix_eq_conjTranspose_sub_one Z Q)
  rw [h1, h2, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
    shiftMatrix_map_ofReal_mulVec_blochEmbed Z c hQc, map_sub]

private theorem diagonal_map_ofReal_mulVec_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c] (Q : ℂ)
    {a : ℝ → Fin (Z * c) → ℝ} (ha : IsCellPeriodic Z c a) (t : ℝ) (v : Fin Z → ℂ) :
    (Matrix.diagonal (a t)).map Complex.ofReal *ᵥ blochEmbed Z c Q v =
      blochEmbed Z c Q (Matrix.diagonal (fun i ↦ (cellProfile Z c a t i : ℂ)) *ᵥ v) := by
  ext n
  have hD : (Matrix.diagonal (a t)).map Complex.ofReal = Matrix.diagonal (fun m ↦ (a t m : ℂ)) := by
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> rfl
  rw [hD, Matrix.mulVec_diagonal, blochEmbed_apply, blochEmbed_apply, Matrix.mulVec_diagonal,
    cellProfile_eq_of_isCellPeriodic Z c ha t n]
  ring

theorem stiffMatrix_map_ofReal_mulVec_blochEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) {k : ℝ → Fin (Z * c) → ℝ} (hkc : IsCellPeriodic Z c k) (t : ℝ)
    (v : Fin Z → ℂ) :
    (stiffMatrix (k t)).map Complex.ofReal *ᵥ blochEmbed Z c Q v =
      blochEmbed Z c Q (blochStiffMatrix Z Q (cellProfile Z c k t) *ᵥ v) := by
  rw [stiffMatrix_def, blochStiffMatrix_def, matrix_map_ofReal_mul', matrix_map_ofReal_mul',
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, compatMatrix_map_ofReal_mulVec_blochEmbed Z c hQc,
    diagonal_map_ofReal_mulVec_blochEmbed Z c Q hkc t,
    compatMatrix_transpose_map_ofReal_mulVec_blochEmbed Z c hQc]

theorem chainMatrix_map_ofReal_mulVec_blochPhaseEmbed (Z c : ℕ) [NeZero Z] [NeZero c] {Q : ℂ}
    (hQc : Q ^ c = 1) {m k : ℝ → Fin (Z * c) → ℝ} (hmc : IsCellPeriodic Z c m)
    (hkc : IsCellPeriodic Z c k) (hm0 : ∀ t i, m t i ≠ 0) (t : ℝ) (ψ : Fin Z ⊕ Fin Z → ℂ) :
    (chainMatrix (m t) (k t)).map Complex.ofReal *ᵥ blochPhaseEmbed Z c Q ψ =
      blochPhaseEmbed Z c Q
        (blochChainMatrix Z Q (cellProfile Z c m t) (cellProfile Z c k t) *ᵥ ψ) := by
  have hm_inv : IsCellPeriodic Z c (fun s n ↦ (m s n)⁻¹) :=
    (isCellPeriodic_iff _ _ _).2 fun s n ↦ congrArg Inv.inv ((isCellPeriodic_iff Z c m).1 hmc s n)
  have hmc0 : ∀ i : Fin Z, cellProfile Z c m t i ≠ 0 := fun i ↦ hm0 t _
  have hcell_inv : (massMatrix (cellProfile Z c m t))⁻¹.map Complex.ofReal =
      Matrix.diagonal (fun i ↦ (cellProfile Z c (fun s n ↦ (m s n)⁻¹) t i : ℂ)) := by
    rw [massMatrix_inv_eq_diagonal hmc0]
    ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> simp
  have hfull_inv : (massMatrix (m t))⁻¹.map Complex.ofReal =
      (Matrix.diagonal (fun n ↦ (m t n)⁻¹)).map Complex.ofReal := by
    rw [massMatrix_inv_eq_diagonal (hm0 t)]
  have h0m : (0 : Matrix (Fin (Z * c)) (Fin (Z * c)) ℝ).map Complex.ofReal = 0 := by
    ext i j; simp
  have h_l : (blochEmbed Z c Q (ψ ∘ Sum.inl) ⊕ᵥ blochEmbed Z c Q (ψ ∘ Sum.inr)) ∘ Sum.inl =
      blochEmbed Z c Q (ψ ∘ Sum.inl) := rfl
  have h_r : (blochEmbed Z c Q (ψ ∘ Sum.inl) ⊕ᵥ blochEmbed Z c Q (ψ ∘ Sum.inr)) ∘ Sum.inr =
      blochEmbed Z c Q (ψ ∘ Sum.inr) := rfl
  rw [chainMatrix_eq_fromBlocks, blochChainMatrix_def, matrix_map_ofReal_fromBlocks',
    blochPhaseEmbed_def, Matrix.fromBlocks_mulVec, Matrix.fromBlocks_mulVec]
  ext x; rcases x with n | n
  · simp only [Sum.elim_inl, h0m, Matrix.zero_mulVec, zero_add, blochPhaseEmbed_apply_inl,
      hfull_inv, hcell_inv, h_r]
    change ((Matrix.diagonal fun n ↦ (m t n)⁻¹).map Complex.ofReal *ᵥ
      blochEmbed Z c Q (ψ ∘ Sum.inr)) n = blochEmbed Z c Q ((Matrix.diagonal fun i ↦
        (cellProfile Z c (fun s n ↦ (m s n)⁻¹) t i : ℂ)) *ᵥ ψ ∘ Sum.inr) n
    exact congrFun (diagonal_map_ofReal_mulVec_blochEmbed Z c Q hm_inv t (ψ ∘ Sum.inr)) n
  · simp only [Sum.elim_inr, h0m, Matrix.zero_mulVec, add_zero, blochPhaseEmbed_apply_inr, h_l,
      show (-stiffMatrix (k t)).map Complex.ofReal = -((stiffMatrix (k t)).map Complex.ofReal) by
        ext i j; simp, Matrix.neg_mulVec]
    change (-((stiffMatrix (k t)).map Complex.ofReal *ᵥ blochEmbed Z c Q (ψ ∘ Sum.inl))) n =
      blochEmbed Z c Q (-(blochStiffMatrix Z Q (cellProfile Z c k t) *ᵥ ψ ∘ Sum.inl)) n
    rw [map_neg]
    exact congrFun (congrArg Neg.neg
      (stiffMatrix_map_ofReal_mulVec_blochEmbed Z c hQc hkc t (ψ ∘ Sum.inl))) n

end BlochEmbedding

end

end Papers.arxiv_2211_06294
