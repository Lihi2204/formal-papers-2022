module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, Uttam Kumar
   Sinha, "Matrix-Valued Gabor Frames over LCA Groups for Operators", arXiv:2209.08551,
   https://arxiv.org/abs/2209.08551. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08551.TorusBenchmark

/-!
# Operator Images and Synthesis Characterization of $(\Theta, \Theta^*)$-Gabor Frames

Formalization of Section 3.B of `arXiv:2209.08551`: preservation and failure of the matrix-valued
$(\Theta, \Theta^*)$-Gabor frame property under bounded linear operators $\Xi$, and the synthesis
operator characterization of $(\Theta, \Theta^*)$-Gabor frames together with hyponormality of
$\Theta$ in the Parseval case.

## Main declarations

- Example 3.11: `swapMat2CLM`, `torusSwapOp`, `torusCol2ProjOp`,
  `adjoint_torusSwapOp`, `isMatrixThetaTightGaborFrame_torusAntidiag_swap`,
  `adjoint_torusCol2ProjOp`, `isMatrixInnerAdjointable_torusCol2ProjOp`,
  `not_exists_isMatrixThetaFrame_torusCol2ProjOp_comp_swap`.
- Proposition 3.12: `IsMatrixThetaGaborFrame.comp_of_adjointable_hyponormal`,
  `IsMatrixThetaGaborFrame.comp_of_adjointable_hyponormal_gabor`.
- Remark 3.13: `remark_3_13_commutativity_necessary`.
- Theorem 3.14 & Parseval corollary: `IsMatrixThetaFrame.isMatrixBesselFamily`,
  `theorem_3_14_thetaGaborFrame_iff_synthesis`,
  `theorem_3_14_literal_counterexample`,
  `isHyponormal_of_isMatrixThetaTightGaborFrame_one`.

## Source correspondence

Formalizes Example 3.11, Proposition 3.12, Remark 3.13, and
Theorem 3.14 in Section 3.B of `arXiv:2209.08551`.

## Formalization Notes

- In Theorem 3.14, the paper requires only bounded $\mathbb{C}$-linearity of
  $\Omega : \ell^2(\Lambda_0 \times \Lambda \times \Lambda', \mathcal{M}_n(\mathbb{C})) \to
  L^2(G, \mathbb{C}^{n\times n})$ and calls $\{\chi_{l,k,m}\}$ an "orthonormal basis" of
  $\ell^2(\dots, \mathcal{M}_n(\mathbb{C}))$, while using left $\mathcal{M}_n(\mathbb{C})$-module
  linearity $\Omega(\mathbf{M} \chi_{l,k,m}) = \mathbf{M} \Omega(\chi_{l,k,m})$ in the proof.
  Because $\dim_{\mathbb{C}} \mathcal{M}_n(\mathbb{C}) = n^2 > 1$ for $n \ge 2$, any
  $\mathcal{M}_n(\mathbb{C})$-equivariant basis indexed by $\Lambda_0 \times \Lambda \times
  \Lambda'$ requires left $\mathcal{M}_n(\mathbb{C})$-module generators, and dropping left
  $\mathcal{M}_n(\mathbb{C})$-equivariance makes the converse false even when $\{\chi_{l,k,m}\}$
  is an orthonormal basis of $\ell^2(\Lambda_0 \times \Lambda \times \Lambda',
  \mathcal{M}_n(\mathbb{C}))$ (`theorem_3_14_literal_counterexample`). Including left
  $\mathcal{M}_n(\mathbb{C})$-equivariance on generators `lp.single 2 p M` restores the full
  equivalence (`theorem_3_14_thetaGaborFrame_iff_synthesis`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal lp
open scoped Papers.arxiv_2209_08551.FrobeniusScope

namespace Papers.arxiv_2209_08551

/-! ### Example 3.11: Failure of $(\Xi \Theta, (\Xi \Theta)^*)$-Frames Without Commutation -/

section Example311

/-- Antidiagonal entry-swap continuous linear map
`[[a₁₁, a₁₂], [a₂₁, a₂₂]] ↦ [[a₂₂, a₂₁], [a₁₂, a₁₁]]` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def swapMat2CLM : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Matrix.of fun i j ↦ A (1 - i) (1 - j)
      map_add' := fun A B ↦ by ext i j; simp
      map_smul' := fun c A ↦ by ext i j; simp }
    1 (fun A ↦ by
      rw [one_mul, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
      refine le_of_eq (congrArg (fun r : ℝ ↦ r ^ (1 / 2 : ℝ)) ?_)
      simp only [Fin.sum_univ_two, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
        sub_self, sub_zero]
      ring)

/-- Antidiagonal-swap operator `Θ` from Example 3.11 sending
`[[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦ [[f₂₂, f₂₁], [f₁₂, f₁₁]]` on `L²(Circle, ℂ^{2×2})`. -/
def torusSwapOp :
    Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) →L[ℂ]
      Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  swapMat2CLM.compLpL 2 (TauCeti.haarProb Circle)

theorem entryLp_torusSwapOp
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) (i j : Fin 2) :
    entryLp (torusSwapOp f) i j = entryLp f (1 - i) (1 - j) := by
  ext1
  have hdef : torusSwapOp f = swapMat2CLM.compLpL 2 (TauCeti.haarProb Circle) f := rfl
  filter_upwards [coeFn_entryLp (torusSwapOp f) i j,
    swapMat2CLM.coeFn_compLpL f, coeFn_entryLp f (1 - i) (1 - j)] with x h1 h2 h3
  rw [h1, hdef, h2, h3]; rfl

theorem torusSwapOp_torusSwapOp
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    torusSwapOp (torusSwapOp f) = f := by
  rw [← ofEntryLp_entryLp (torusSwapOp (torusSwapOp f)), ← ofEntryLp_entryLp f]
  congr 1; ext i j
  simp only [Matrix.of_apply, entryLp_torusSwapOp]
  fin_cases i <;> fin_cases j <;> simp

@[simp]
theorem adjoint_torusSwapOp : torusSwapOp.adjoint = torusSwapOp := by
  refine ((ContinuousLinearMap.eq_adjoint_iff torusSwapOp torusSwapOp).2 fun f g ↦ ?_).symm
  simp only [inner_eq_sum_inner_entryLp, entryLp_torusSwapOp, Fin.sum_univ_two,
    sub_self, sub_zero]
  ring

@[simp]
theorem norm_torusSwapOp
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) :
    ‖torusSwapOp f‖ = ‖f‖ := by
  have hsq : ‖torusSwapOp f‖ ^ 2 = ‖f‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h1 : ((‖torusSwapOp f‖ ^ 2 : ℝ) : ℂ) = ⟪torusSwapOp f, torusSwapOp f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have h2 : ((‖f‖ ^ 2 : ℝ) : ℂ) = ⟪f, f⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [h1, h2, ← ContinuousLinearMap.adjoint_inner_right, adjoint_torusSwapOp,
      torusSwapOp_torusSwapOp]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The antidiagonal torus Gabor system is a `10`-tight `(torusSwapOp, torusSwapOp^*)`-Gabor frame
for `L²(Circle, ℂ^{2×2})` (Example 3.11). -/
theorem isMatrixThetaTightGaborFrame_torusAntidiag_swap :
    IsMatrixThetaTightGaborFrame (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
      (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
      torusSwapOp torusAntidiagWindows 10 := by
  rw [isMatrixThetaTightGaborFrame_iff, isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff]
  have h10 := isMatrixTightGaborFrame_torusAntidiag
  rw [isMatrixTightFrame_iff, isMatrixFrame_iff] at h10
  refine ⟨by norm_num, by norm_num, fun f ↦ ?_⟩
  rw [adjoint_torusSwapOp, norm_torusSwapOp]
  exact h10.2.2 f

/-- Second-column projection operator `Ξ : [[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦ [[0, f₁₂], [0, f₂₂]]`
from Example 3.11 on `L²(Circle, ℂ^{2×2})`. -/
def torusCol2ProjOp :
    Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) →L[ℂ]
      Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
  rightMulCLM (TauCeti.haarProb Circle) !![0, 0; 0, 1]

theorem entryLp_torusCol2ProjOp
    (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) (i j : Fin 2) :
    entryLp (torusCol2ProjOp f) i j = if j = 0 then 0 else entryLp f i 1 := by
  ext1
  have hdef : torusCol2ProjOp f = rightMulCLM (TauCeti.haarProb Circle) !![0, 0; 0, 1] f := rfl
  filter_upwards [coeFn_entryLp (torusCol2ProjOp f) i j,
    coeFn_rightMulCLM !![(0 : ℂ), 0; 0, 1] f,
    coeFn_entryLp f i 1] with x h1 h2 h3
  rw [h1, hdef, h2]
  fin_cases i <;> fin_cases j <;> simp at h3 ⊢
  all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, h3]

@[simp]
theorem adjoint_torusCol2ProjOp : torusCol2ProjOp.adjoint = torusCol2ProjOp := by
  have hdef : torusCol2ProjOp = rightMulCLM (TauCeti.haarProb Circle) !![0, 0; 0, 1] := rfl
  rw [hdef, adjoint_rightMulCLM]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem isMatrixInnerAdjointable_torusCol2ProjOp :
    IsMatrixInnerAdjointable torusCol2ProjOp :=
  isMatrixInnerAdjointable_rightMulCLM _

private lemma torusWindow1_ne_zero : torusWindow1 ≠ 0 := by
  intro hzero
  let b := PontryaginDual.hilbertBasis (G := Circle)
  have hinner : ⟪PontryaginDual.toLp (PontryaginDual.zpowHom 0), torusWindow1⟫_ℂ = 1 := by
    rw [torusWindow1_def, inner_sum, Finset.sum_eq_single 0]
    · have hb0 : PontryaginDual.toLp (PontryaginDual.zpowHom 0) = b (PontryaginDual.zpowHom 0) :=
        (PontryaginDual.coe_hilbertBasis _).symm
      simp only [Nat.cast_zero, hb0, inner_self_eq_norm_sq_to_K, b.orthonormal.1]
      norm_num
    · intro r _ hr
      have hb0 : PontryaginDual.toLp (PontryaginDual.zpowHom 0) = b (PontryaginDual.zpowHom 0) :=
        (PontryaginDual.coe_hilbertBasis _).symm
      have hbr : PontryaginDual.toLp (PontryaginDual.zpowHom (r : ℤ)) =
          b (PontryaginDual.zpowHom (r : ℤ)) := (PontryaginDual.coe_hilbertBasis _).symm
      rw [hb0, hbr]
      exact b.orthonormal.2 fun heq ↦
        hr (Int.natCast_eq_zero.mp (PontryaginDual.zpowHom_injective heq).symm)
    · intro hmem; exact (hmem (by simp)).elim
  rw [hzero, inner_zero_right] at hinner
  exact zero_ne_one hinner

/-- Counterexample in Example 3.11: although `torusCol2ProjOp` is bounded and
matrix-inner-product adjointable, its image of the `10`-tight `(torusSwapOp, torusSwapOp^*)`-Gabor
frame is not a `(torusCol2ProjOp ∘L torusSwapOp, (torusCol2ProjOp ∘L torusSwapOp)^*)`-frame. -/
theorem not_exists_isMatrixThetaFrame_torusCol2ProjOp_comp_swap :
    ¬ ∃ γ δ : ℝ,
      IsMatrixThetaFrame (TauCeti.haarProb Circle) (torusCol2ProjOp ∘L torusSwapOp)
        (fun p ↦ torusCol2ProjOp (matrixGaborAtom (TauCeti.haarProb Circle)
          torusLattice8 torusDualLattice8 (ContinuousMulEquiv.refl Circle)
          (ContinuousMulEquiv.refl (PontryaginDual Circle)) torusAntidiagWindows p)) γ δ := by
  rintro ⟨γ, δ, hFrame⟩
  let f₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
    ofEntryLp !![0, torusWindow1; 0, torusWindow1]
  have hcomp_zero : (torusCol2ProjOp ∘L torusSwapOp) f₀ = 0 := by
    rw [← ofEntryLp_entryLp ((torusCol2ProjOp ∘L torusSwapOp) f₀)]
    have hzero_mat :
        (Matrix.of fun i j ↦ entryLp ((torusCol2ProjOp ∘L torusSwapOp) f₀) i j) = 0 := by
      ext i j
      simp only [ContinuousLinearMap.comp_apply, entryLp_torusCol2ProjOp, entryLp_torusSwapOp,
        Matrix.of_apply, Matrix.zero_apply]
      fin_cases i <;> fin_cases j <;> simp [f₀]
    rw [hzero_mat, ofEntryLp_zero]
  have hproj_f₀ : torusCol2ProjOp f₀ = f₀ := by
    rw [← ofEntryLp_entryLp (torusCol2ProjOp f₀)]
    have hmat : (Matrix.of fun i j ↦ entryLp (torusCol2ProjOp f₀) i j) =
        !![0, torusWindow1; 0, torusWindow1] := by
      ext i j
      simp only [entryLp_torusCol2ProjOp, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> simp [f₀]
    rw [hmat]
  have hf₀_norm : ‖f₀‖ ^ 2 = 2 * ‖torusWindow1‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq_entryLp f₀, Fin.sum_univ_two]
    simp [f₀]
    ring
  have hsum_eq :
      (∑' p, ‖matrixInner (torusCol2ProjOp (matrixGaborAtom (TauCeti.haarProb Circle)
          torusLattice8 torusDualLattice8 (ContinuousMulEquiv.refl Circle)
          (ContinuousMulEquiv.refl (PontryaginDual Circle)) torusAntidiagWindows p)) f₀‖ ^ 2) =
        20 * ‖torusWindow1‖ ^ 2 := by
    have hterm : ∀ p,
        ‖matrixInner (torusCol2ProjOp (matrixGaborAtom (TauCeti.haarProb Circle)
            torusLattice8 torusDualLattice8 (ContinuousMulEquiv.refl Circle)
            (ContinuousMulEquiv.refl (PontryaginDual Circle)) torusAntidiagWindows p)) f₀‖ ^ 2 =
          ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle)
            torusLattice8 torusDualLattice8 (ContinuousMulEquiv.refl Circle)
            (ContinuousMulEquiv.refl (PontryaginDual Circle)) torusAntidiagWindows p) f₀‖ ^ 2 := by
      intro p
      rw [isMatrixInnerAdjointable_torusCol2ProjOp _ f₀, adjoint_torusCol2ProjOp, hproj_f₀]
    simp_rw [hterm]
    have h10 := isMatrixTightGaborFrame_torusAntidiag
    rw [isMatrixTightFrame_iff, isMatrixFrame_iff] at h10
    have htsum10 :
        (∑' p, ‖matrixInner (matrixGaborAtom (TauCeti.haarProb Circle)
            torusLattice8 torusDualLattice8 (ContinuousMulEquiv.refl Circle)
            (ContinuousMulEquiv.refl (PontryaginDual Circle)) torusAntidiagWindows p) f₀‖ ^ 2) =
          10 * ‖f₀‖ ^ 2 := le_antisymm (h10.2.2 f₀).2.2 (h10.2.2 f₀).2.1
    rw [htsum10, hf₀_norm]
    ring
  have hub := (hFrame.2.2 f₀).2.2
  rw [hsum_eq, hcomp_zero, norm_zero] at hub
  have hpos : 0 < 20 * ‖torusWindow1‖ ^ 2 := by
    have hw : 0 < ‖torusWindow1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr torusWindow1_ne_zero)
    linarith
  linarith

end Example311

/-! ### Proposition 3.12 and Remark 3.13: Operator Images of $(\Theta, \Theta^*)$-Gabor Frames -/

section Proposition312AndRemark313

/-- Proposition 3.12: if `{E_{C m} T_{B k} Φ_l}` is a matrix-valued
`(Θ, Θ^*)`-Gabor frame with bounds `γ, δ` and `Ξ` is matrix-inner-product adjointable,
hyponormal on `Ran(Θ)`, and satisfies `Θ ∘L Ξ^* = Ξ^* ∘L Θ`, then `{Ξ (E_{C m} T_{B k} Φ_l)}`
is a matrix-valued `(Ξ Θ, (Ξ Θ)^*)`-frame with the same bounds `γ, δ`. -/
theorem IsMatrixThetaGaborFrame.comp_of_adjointable_hyponormal
    {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G} [μ.IsMulRightInvariant]
    {n : ℕ} {ι₀ : Type*} {Λ : Subgroup G} {Λ' : Subgroup (PontryaginDual G)}
    {B : G ≃ₜ* G} {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ : ℝ}
    (hFrame : IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ γ δ)
    {Ξ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    (hAdj : IsMatrixInnerAdjointable Ξ)
    (hHypo : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, ‖Ξ.adjoint (Θ f)‖ ≤ ‖Ξ (Θ f)‖)
    (hComm : Θ ∘L Ξ.adjoint = Ξ.adjoint ∘L Θ) :
    IsMatrixThetaFrame μ (Ξ ∘L Θ)
      (fun p ↦ Ξ (matrixGaborAtom μ Λ Λ' B C Φ p)) γ δ := by
  rw [isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff] at hFrame
  rw [isMatrixThetaFrame_iff]
  refine ⟨hFrame.1, hFrame.2.1, fun f ↦ ?_⟩
  have hterm : ∀ p,
      ‖matrixInner (Ξ (matrixGaborAtom μ Λ Λ' B C Φ p)) f‖ ^ 2 =
        ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) (Ξ.adjoint f)‖ ^ 2 := fun p ↦ by
    rw [hAdj _ f]
  simp_rw [hterm]
  refine ⟨(hFrame.2.2 (Ξ.adjoint f)).1, ?_, ?_⟩
  · calc γ * ‖(Ξ ∘L Θ).adjoint f‖ ^ 2
        = γ * ‖Θ.adjoint (Ξ.adjoint f)‖ ^ 2 := by
            rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
      _ ≤ ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) (Ξ.adjoint f)‖ ^ 2 :=
            (hFrame.2.2 (Ξ.adjoint f)).2.1
  · calc ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) (Ξ.adjoint f)‖ ^ 2
        ≤ δ * ‖Θ (Ξ.adjoint f)‖ ^ 2 := (hFrame.2.2 (Ξ.adjoint f)).2.2
      _ = δ * ‖Ξ.adjoint (Θ f)‖ ^ 2 := by
            have hc : Θ (Ξ.adjoint f) = Ξ.adjoint (Θ f) :=
              DFunLike.congr_fun hComm f
            rw [hc]
      _ ≤ δ * ‖Ξ (Θ f)‖ ^ 2 := by
            have hδ : 0 ≤ δ := hFrame.2.1.le
            have hle : ‖Ξ.adjoint (Θ f)‖ ≤ ‖Ξ (Θ f)‖ := hHypo f
            gcongr
      _ = δ * ‖(Ξ ∘L Θ) f‖ ^ 2 := rfl

/-- Gabor-system specialization of Proposition 3.12 when `Ξ` also commutes with the LCA
translation and modulation operators. -/
theorem IsMatrixThetaGaborFrame.comp_of_adjointable_hyponormal_gabor
    {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G} [μ.IsMulRightInvariant]
    {n : ℕ} {ι₀ : Type*} {Λ : Subgroup G} {Λ' : Subgroup (PontryaginDual G)}
    {B : G ≃ₜ* G} {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ : ℝ}
    (hFrame : IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ γ δ)
    {Ξ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    (hAdj : IsMatrixInnerAdjointable Ξ)
    (hHypo : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, ‖Ξ.adjoint (Θ f)‖ ≤ ‖Ξ (Θ f)‖)
    (hComm : Θ ∘L Ξ.adjoint = Ξ.adjoint ∘L Θ)
    (hTrans : ∀ (a : G) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ),
      Ξ (lcaTranslate μ a f) = lcaTranslate μ a (Ξ f))
    (hMod : ∀ (η : PontryaginDual G) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ),
      Ξ (lcaModulate μ η f) = lcaModulate μ η (Ξ f)) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C (Ξ ∘L Θ) (fun l ↦ Ξ (Φ l)) γ δ := by
  rw [isMatrixThetaGaborFrame_iff]
  have hθ := hFrame.comp_of_adjointable_hyponormal hAdj hHypo hComm
  have hatom : (fun p ↦ Ξ (matrixGaborAtom μ Λ Λ' B C Φ p)) =
      matrixGaborAtom μ Λ Λ' B C (fun l ↦ Ξ (Φ l)) := by
    ext ⟨l, k, m⟩ : 1
    simp only [matrixGaborAtom_apply]
    rw [hMod, hTrans]
  rwa [← hatom]

/-- Remark 3.13: the commutation condition `Θ ∘L Ξ^* = Ξ^* ∘L Θ` in Proposition 3.12 cannot be
dropped; `torusSwapOp` and `torusCol2ProjOp` from Example 3.11 satisfy `(i)` and hyponormality on
`Ran(Θ)` yet fail `torusSwapOp ∘L torusCol2ProjOp^* = torusCol2ProjOp^* ∘L torusSwapOp`. -/
theorem remark_3_13_commutativity_necessary :
    IsMatrixInnerAdjointable torusCol2ProjOp ∧
      (∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle),
        ‖torusCol2ProjOp.adjoint (torusSwapOp f)‖ ≤ ‖torusCol2ProjOp (torusSwapOp f)‖) ∧
      torusSwapOp ∘L torusCol2ProjOp.adjoint ≠ torusCol2ProjOp.adjoint ∘L torusSwapOp := by
  refine ⟨isMatrixInnerAdjointable_torusCol2ProjOp, fun f ↦ ?_, fun hcomm ↦ ?_⟩
  · rw [adjoint_torusCol2ProjOp]
  · let g₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
      ofEntryLp !![torusWindow1, 0; 0, 0]
    have hL : (torusSwapOp ∘L torusCol2ProjOp.adjoint) g₀ = 0 := by
      have hproj : torusCol2ProjOp g₀ = 0 := by
        rw [← ofEntryLp_entryLp (torusCol2ProjOp g₀)]
        have hmat : (Matrix.of fun i j ↦ entryLp (torusCol2ProjOp g₀) i j) = 0 := by
          ext i j
          simp only [entryLp_torusCol2ProjOp, Matrix.of_apply, Matrix.zero_apply]
          fin_cases i <;> fin_cases j <;> simp [g₀]
        rw [hmat, ofEntryLp_zero]
      simp only [ContinuousLinearMap.comp_apply, adjoint_torusCol2ProjOp, hproj, map_zero]
    have hR : entryLp ((torusCol2ProjOp.adjoint ∘L torusSwapOp) g₀) 1 1 = torusWindow1 := by
      simp only [ContinuousLinearMap.comp_apply, adjoint_torusCol2ProjOp, entryLp_torusCol2ProjOp,
        entryLp_torusSwapOp]
      simp [g₀]
    have heq := congrArg (fun u ↦ entryLp u 1 1) (DFunLike.congr_fun hcomm g₀)
    rw [hL, entryLp_zero, hR] at heq
    exact torusWindow1_ne_zero heq.symm

end Proposition312AndRemark313

/-! ### Theorem 3.14: Synthesis Characterization and Hyponormality of Parseval Frames -/

section Theorem314

/-- Every matrix-valued `(Θ, Θ^*)`-frame with upper bound `β₀` is a matrix-valued Bessel family
with bound `β₀ * ‖Θ‖^2`. -/
theorem IsMatrixThetaFrame.isMatrixBesselFamily
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ} {ι : Type*}
    {Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    {Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {α₀ β₀ : ℝ}
    (h : IsMatrixThetaFrame μ Θ Ψ α₀ β₀) :
    IsMatrixBesselFamily μ Ψ (β₀ * ‖Θ‖ ^ 2) := by
  refine ⟨mul_nonneg h.2.1.le (sq_nonneg _), fun f ↦ ⟨(h.2.2 f).1, ?_⟩⟩
  calc ∑' p, ‖matrixInner (Ψ p) f‖ ^ 2
      ≤ β₀ * ‖Θ f‖ ^ 2 := (h.2.2 f).2.2
    _ ≤ β₀ * (‖Θ‖ * ‖f‖) ^ 2 := by
        have hβ : 0 ≤ β₀ := h.2.1.le
        have hΘf : ‖Θ f‖ ≤ ‖Θ‖ * ‖f‖ := Θ.le_opNorm f
        gcongr
    _ = β₀ * ‖Θ‖ ^ 2 * ‖f‖ ^ 2 := by ring

private lemma re_trace_matrixInner_comp_adjoint_self
    {G H₁ : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    (Ω : H₁ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace = ‖Ω.adjoint f‖ ^ 2 := by
  rw [trace_matrixInner, ← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K,
    RCLike.re_ofReal_pow]

private lemma re_trace_matrixInner_adjoint_comp_self
    {G : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ}
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    RCLike.re (matrixInner (Θ.adjoint (Θ f)) f).trace = ‖Θ f‖ ^ 2 := by
  rw [trace_matrixInner, ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.re_ofReal_pow]

private lemma lp_summable_norm_sq {ι E : Type*} [NormedAddCommGroup E]
    (y : lp (fun _ : ι ↦ E) 2) :
    Summable (fun p ↦ ‖y p‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := (memℓp_gen_iff (by rw [h2]; positivity)).mp y.2
  rw [h2] at h
  simpa only [Real.rpow_two] using h

private lemma lp_norm_sq_eq_tsum {ι E : Type*} [NormedAddCommGroup E]
    (y : lp (fun _ : ι ↦ E) 2) :
    ‖y‖ ^ 2 = ∑' p, ‖y p‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) y
  rw [h2] at h
  simpa only [Real.rpow_two] using h

/-- Theorem 3.14: a matrix-valued Gabor system `{E_{C m} T_{B k} Φ_l}` is a
`(Θ, Θ^*)`-Gabor frame for `L²(G, ℂ^{n×n})` with bounds `α, β > 0` iff there exists a bounded
left-`M_n(ℂ)`-equivariant synthesis operator `Ω : ℓ²(ι₀ × Λ × Λ', M_n(ℂ)) →L[ℂ] L²(G, ℂ^{n×n})`
mapping `lp.single 2 (l, k, m) 1 ↦ E_{C m} T_{B k} Φ_l` and satisfying
`α * Re tr ⟨Θ Θ^* f, f⟩ ≤ Re tr ⟨Ω Ω^* f, f⟩ ≤ β * Re tr ⟨Θ^* Θ f, f⟩` for all `f`. -/
theorem theorem_3_14_thetaGaborFrame_iff_synthesis
    {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    [DecidableEq (ι₀ × Λ × Λ')]
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α β : ℝ) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ α β ↔
      0 < α ∧ 0 < β ∧
      ∃ Ω : lp (fun _ : ι₀ × Λ × Λ' ↦ Matrix (Fin n) (Fin n) ℂ) 2 →L[ℂ]
          Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        (∀ p : ι₀ × Λ × Λ',
          matrixGaborAtom μ Λ Λ' B C Φ p =
            Ω (lp.single 2 p (1 : Matrix (Fin n) (Fin n) ℂ))) ∧
        (∀ (p : ι₀ × Λ × Λ') (M : Matrix (Fin n) (Fin n) ℂ),
          Ω (lp.single 2 p M) =
            leftMulCLM μ M (Ω (lp.single 2 p (1 : Matrix (Fin n) (Fin n) ℂ)))) ∧
        ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
          α * RCLike.re (matrixInner (Θ (Θ.adjoint f)) f).trace ≤
            RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace ∧
          RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace ≤
            β * RCLike.re (matrixInner (Θ.adjoint (Θ f)) f).trace := by
  constructor
  · intro hFrame
    have hFrame' := hFrame
    rw [isMatrixThetaGaborFrame_iff] at hFrame'
    have hBessel := hFrame'.isMatrixBesselFamily
    refine ⟨hFrame.1, hFrame.2.1, matrixSynthesisCLM hBessel, fun p ↦ ?_, fun p M ↦ ?_, fun f ↦ ?_⟩
    · rw [matrixSynthesisCLM_single hBessel p 1, leftMulCLM_one, ContinuousLinearMap.id_apply]
    · rw [matrixSynthesisCLM_single hBessel p M, matrixSynthesisCLM_single hBessel p 1,
        leftMulCLM_one, ContinuousLinearMap.id_apply]
    · rw [re_trace_matrixInner_comp_adjoint_self, re_trace_matrixInner_comp_adjoint_self,
        re_trace_matrixInner_adjoint_comp_self, adjoint_matrixSynthesisCLM,
        norm_matrixAnalysisCLM_apply_sq]
      exact ⟨(hFrame.2.2 f).2.1, (hFrame.2.2 f).2.2⟩
  · rintro ⟨hα, hβ, Ω, hAtom, hEquiv, hBound⟩
    rw [isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff]
    refine ⟨hα, hβ, fun f ↦ ?_⟩
    have hcoeff : ∀ p : ι₀ × Λ × Λ',
        (Ω.adjoint f) p = matrixInner f (matrixGaborAtom μ Λ Λ' B C Φ p) := by
      intro p
      refine ext_inner_left ℂ fun M ↦ ?_
      calc ⟪M, (Ω.adjoint f) p⟫_ℂ
          = ⟪lp.single 2 p M, Ω.adjoint f⟫_ℂ := (lp.inner_single_left p M (Ω.adjoint f)).symm
        _ = ⟪Ω (lp.single 2 p M), f⟫_ℂ :=
              ContinuousLinearMap.adjoint_inner_right Ω (lp.single 2 p M) f
        _ = ⟪leftMulCLM μ M (matrixGaborAtom μ Λ Λ' B C Φ p), f⟫_ℂ := by
              rw [hEquiv p M, ← hAtom p]
        _ = (matrixInner f (leftMulCLM μ M (matrixGaborAtom μ Λ Λ' B C Φ p))).trace :=
              inner_eq_trace_matrixInner _ _
        _ = (matrixInner (leftMulCLM μ M (matrixGaborAtom μ Λ Λ' B C Φ p)) f)ᴴ.trace := by
              rw [matrixInner_conjTranspose]
        _ = ((M * matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f)ᴴ).trace := by
              rw [matrixInner_leftMulCLM_left]
        _ = (matrixInner f (matrixGaborAtom μ Λ Λ' B C Φ p) * Mᴴ).trace := by
              rw [Matrix.conjTranspose_mul, matrixInner_conjTranspose]
        _ = (Mᴴ * matrixInner f (matrixGaborAtom μ Λ Λ' B C Φ p)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ⟪M, matrixInner f (matrixGaborAtom μ Λ Λ' B C Φ p)⟫_ℂ :=
              (frobenius_inner_eq_trace_conjTranspose_mul_eq _ _).symm
    have hsum_raw : Summable (fun p ↦ ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2) := by
      refine (lp_summable_norm_sq (Ω.adjoint f)).congr fun p ↦ ?_
      rw [hcoeff p, frobenius_norm_matrixInner_comm]
    have hnorm_sq : ‖Ω.adjoint f‖ ^ 2 =
        ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2 := by
      rw [lp_norm_sq_eq_tsum (Ω.adjoint f)]
      refine tsum_congr fun p ↦ ?_
      rw [hcoeff p, frobenius_norm_matrixInner_comm]
    obtain ⟨hl, hu⟩ := hBound f
    have hΘ_adj : RCLike.re (matrixInner (Θ (Θ.adjoint f)) f).trace = ‖Θ.adjoint f‖ ^ 2 :=
      re_trace_matrixInner_comp_adjoint_self Θ f
    have hΘ_self : RCLike.re (matrixInner (Θ.adjoint (Θ f)) f).trace = ‖Θ f‖ ^ 2 :=
      re_trace_matrixInner_adjoint_comp_self Θ f
    have hΩ : RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace = ‖Ω.adjoint f‖ ^ 2 :=
      re_trace_matrixInner_comp_adjoint_self Ω f
    refine ⟨hsum_raw, ?_, ?_⟩
    · calc α * ‖Θ.adjoint f‖ ^ 2
          = α * RCLike.re (matrixInner (Θ (Θ.adjoint f)) f).trace := by rw [hΘ_adj]
        _ ≤ RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace := hl
        _ = ‖Ω.adjoint f‖ ^ 2 := hΩ
        _ = ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2 := hnorm_sq
    · calc ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2
          = ‖Ω.adjoint f‖ ^ 2 := hnorm_sq.symm
        _ = RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace := hΩ.symm
        _ ≤ β * RCLike.re (matrixInner (Θ.adjoint (Θ f)) f).trace := hu
        _ = β * ‖Θ f‖ ^ 2 := by rw [hΘ_self]

/-- Parseval corollary before Theorem 3.14 (`main.tex` line 572): if `{E_{C m} T_{B k} Φ_l}` is a
Parseval (`1`-tight) `(Θ, Θ^*)`-Gabor frame for `L²(G, ℂ^{n×n})`, then `Θ` is hyponormal. -/
theorem isHyponormal_of_isMatrixThetaTightGaborFrame_one
    {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hParseval : IsMatrixThetaTightGaborFrame μ Λ Λ' B C Θ Φ 1) :
    Θ.IsHyponormal := by
  rw [isMatrixThetaTightGaborFrame_iff, isMatrixThetaGaborFrame_iff,
    isMatrixThetaFrame_iff] at hParseval
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
  intro f
  have h1 := (hParseval.2.2 f).2.1
  have h2 := (hParseval.2.2 f).2.2
  simp only [one_mul] at h1 h2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1.trans h2)

private lemma entryLp_singleMat (i j : Fin 2) (g : Lp ℂ 2 (TauCeti.haarProb Circle))
    (i' j' : Fin 2) :
    entryLp (ofEntryLp (Matrix.of fun a b ↦ if a = i ∧ b = j then g else 0)) i' j' =
      if i' = i ∧ j' = j then g else 0 := by
  rw [entryLp_ofEntryLp, Matrix.of_apply]

private def circleMatrixHilbertBasis :
    HilbertBasis ((Fin 2 × Fin 2) × PontryaginDual Circle) ℂ
      (Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle)) := by
  let b := PontryaginDual.hilbertBasis (G := Circle)
  let v : (Fin 2 × Fin 2) × PontryaginDual Circle →
      Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 (TauCeti.haarProb Circle) :=
    fun ⟨⟨i, j⟩, γ⟩ ↦ ofEntryLp (Matrix.of fun i' j' ↦ if i' = i ∧ j' = j then b γ else 0)
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨fun ⟨⟨i, j⟩, γ⟩ ↦ ?_, fun ⟨⟨i₁, j₁⟩, γ₁⟩ ⟨⟨i₂, j₂⟩, γ₂⟩ hne ↦ ?_⟩
    · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [one_pow, norm_sq_eq_sum_norm_sq_entryLp]
      simp_rw [v, entryLp_singleMat]
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp only [hi', false_and, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
        simp only [hj', and_false, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
      simp only [and_self, ↓reduceIte, b.orthonormal.1 γ, one_pow]
    · change ⟪v ((i₁, j₁), γ₁), v ((i₂, j₂), γ₂)⟫_ℂ = 0
      rw [inner_eq_sum_inner_entryLp]
      simp_rw [v, entryLp_singleMat]
      refine Finset.sum_eq_zero fun i' _ ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
      split_ifs with h1 h2 h2
      · have hij : (i₁, j₁) = (i₂, j₂) := Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
        have hγ : γ₁ ≠ γ₂ := fun hg ↦ hne (Prod.ext hij hg)
        exact b.orthonormal.2 hγ
      · exact inner_zero_right _
      · exact inner_zero_left _
      · exact inner_zero_left _
  refine HilbertBasis.mkOfOrthogonalEqBot hv_ortho ?_
  rw [Submodule.eq_bot_iff]
  intro f hf
  rw [← ofEntryLp_entryLp f]
  have hfij : ∀ i j : Fin 2, entryLp f i j = 0 := fun i j ↦ by
    have hperp : ∀ γ : PontryaginDual Circle, ⟪b γ, entryLp f i j⟫_ℂ = 0 := fun γ ↦ by
      have hv_in : v ((i, j), γ) ∈ Submodule.span ℂ (Set.range v) :=
        Submodule.subset_span ⟨((i, j), γ), rfl⟩
      have h0 : ⟪v ((i, j), γ), f⟫_ℂ = 0 := ((Submodule.mem_orthogonal _ _).mp hf) _ hv_in
      rw [inner_eq_sum_inner_entryLp] at h0
      simp_rw [v, entryLp_singleMat] at h0
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
        simp only [hi', false_and, ↓reduceIte, inner_zero_left])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at h0
      rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
        simp only [hj', and_false, ↓reduceIte, inner_zero_left])
        (fun hj ↦ (hj (Finset.mem_univ j)).elim)] at h0
      simpa only [and_self, ↓reduceIte] using h0
    have hb_span : (Submodule.span ℂ (Set.range b))ᗮ = ⊥ :=
      Submodule.topologicalClosure_eq_top_iff.mp b.dense_span
    rw [← Submodule.mem_bot ℂ, ← hb_span, Submodule.mem_orthogonal]
    intro x hx
    refine Submodule.span_induction (fun y hy ↦ ?_) (inner_zero_left _)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hx
    rcases hy with ⟨γ, rfl⟩
    exact hperp γ
  have hmat : (Matrix.of fun i j ↦ entryLp f i j) = 0 := by ext i j; simp [hfij i j]
  rw [hmat, ofEntryLp_zero]

private def matrixEll2HilbertBasis (ι : Type*) :
    HilbertBasis ((Fin 2 × Fin 2) × ι) ℂ (lp (fun _ : ι ↦ Matrix (Fin 2) (Fin 2) ℂ) 2) := by
  classical
  let v : (Fin 2 × Fin 2) × ι → lp (fun _ : ι ↦ Matrix (Fin 2) (Fin 2) ℂ) 2 :=
    fun ⟨⟨i, j⟩, p⟩ ↦ lp.single 2 p (singleMatCLM 2 i j 1)
  have hv_ortho : Orthonormal ℂ v := by
    refine ⟨fun ⟨⟨i, j⟩, p⟩ ↦ ?_, fun ⟨⟨i₁, j₁⟩, p₁⟩ ⟨⟨i₂, j₂⟩, p₂⟩ hne ↦ ?_⟩
    · have hnorm : ‖singleMatCLM 2 i j 1‖ = 1 := by
        rw [Matrix.frobenius_norm_def]
        have hsum : (∑ i' : Fin 2, ∑ j' : Fin 2,
            ‖(singleMatCLM 2 i j (1 : ℂ)) i' j'‖ ^ (2 : ℝ)) = 1 := by
          simp only [singleMatCLM_apply]
          rw [Finset.sum_eq_single i (fun i' _ hi' ↦ Finset.sum_eq_zero fun j' _ ↦ by
            simp only [hi', false_and, ↓reduceIte, norm_zero, Real.zero_rpow (by norm_num :
              (2 : ℝ) ≠ 0)]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
          rw [Finset.sum_eq_single j (fun j' _ hj' ↦ by
            simp only [hj', and_false, ↓reduceIte, norm_zero, Real.zero_rpow (by norm_num :
              (2 : ℝ) ≠ 0)]) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
          simp only [and_self, ↓reduceIte, norm_one, Real.one_rpow]
        rw [hsum, Real.one_rpow]
      dsimp only [v]
      rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), hnorm]
    · dsimp only [v]
      rw [lp.inner_single_left]
      by_cases hp : p₁ = p₂
      · subst hp
        rw [lp.single_apply_self, frobenius_inner_eq_trace_conjTranspose_mul_eq]
        have hij : (i₁, j₁) ≠ (i₂, j₂) := fun h ↦ hne (Prod.ext h rfl)
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, RCLike.star_def, singleMatCLM_apply]
        refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
        split_ifs with h1 h2
        · exfalso; apply hij; exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
        · simp
        · simp
        · simp
      · simp [Pi.single_eq_of_ne hp]
  refine HilbertBasis.mkOfOrthogonalEqBot hv_ortho ?_
  rw [Submodule.eq_bot_iff]
  intro y hy
  ext p i j
  have hv_in : v ((i, j), p) ∈ Submodule.span ℂ (Set.range v) :=
    Submodule.subset_span ⟨((i, j), p), rfl⟩
  have h0 : ⟪v ((i, j), p), y⟫_ℂ = 0 := ((Submodule.mem_orthogonal _ _).mp hy) _ hv_in
  simp only [v, lp.inner_single_left, frobenius_inner_eq_trace_conjTranspose_mul_eq] at h0
  have htr : ((singleMatCLM 2 i j 1)ᴴ * y p).trace = y p i j := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      RCLike.star_def, singleMatCLM_apply]
    rw [Finset.sum_eq_single j (fun c _ hcj ↦ Finset.sum_eq_zero fun r _ ↦ by
      simp only [hcj, and_false, ↓reduceIte, map_zero, zero_mul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
    rw [Finset.sum_eq_single i (fun r _ hri ↦ by
      simp only [hri, false_and, ↓reduceIte, map_zero, zero_mul])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [and_self, ↓reduceIte, map_one, one_mul]
  rw [htr] at h0
  exact h0

private def fin4ProdIntEquivInt : (Fin 4 × ℤ) ≃ ℤ where
  toFun p := 4 * p.2 + (p.1 : ℤ)
  invFun z := (⟨(z % 4).toNat, by omega⟩, z / 4)
  left_inv := fun ⟨⟨a, ha⟩, z⟩ ↦ by
    ext
    · change ((4 * z + (a : ℤ)) % 4).toNat = a
      omega
    · change (4 * z + (a : ℤ)) / 4 = z
      omega
  right_inv z := by
    dsimp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg z (by norm_num))]
    omega

private def singleMat01CLM (μ : Measure Circle) :
    Lp ℂ 2 μ →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
  (singleMatCLM 2 0 1).compLpL 2 μ

private lemma entryLp_singleMat01CLM (μ : Measure Circle) (g : Lp ℂ 2 μ) (i j : Fin 2) :
    entryLp (singleMat01CLM μ g) i j = if i = 0 ∧ j = 1 then g else 0 := by
  ext1
  have hdef : singleMat01CLM μ g = (singleMatCLM 2 0 1).compLpL 2 μ g := rfl
  filter_upwards [coeFn_entryLp (singleMat01CLM μ g) i j,
    (singleMatCLM 2 0 1).coeFn_compLpL g, Lp.coeFn_zero ℂ 2 μ] with x hx1 hx2 hx0
  rw [hx1, hdef, hx2]
  erw [singleMatCLM_apply]
  split_ifs with h
  · rfl
  · rw [hx0, Pi.zero_apply]

/-- Literal-statement counterexample for `Theorem 3.14` on `Circle`: even when
`χ` is a genuine **orthonormal basis** (`HilbertBasis`) of
`ℓ²(Unit × torusLattice8 × torusDualLattice8, M₂(ℂ))` and `Φ` is a nonzero window, requiring
only bounded `ℂ`-linearity of `Ω` (without left `M₂(ℂ)`-equivariance on generators) fails the
converse: there exist `Θ`, `Φ`, an ONB `χ`, and a bounded `ℂ`-linear `Ω` satisfying both
`Ω (χ p) = E_{8m} T_k Φ_l` and `Re tr ⟨Θ Θ^* f, f⟩ = Re tr ⟨Ω Ω^* f, f⟩ = Re tr ⟨Θ^* Θ f, f⟩`
for all `f`, while `{E_{8m} T_k Φ_l}` is not a `(Θ, Θ^*)`-Gabor frame for any bounds `α, β`. -/
theorem theorem_3_14_literal_counterexample :
    let μ := TauCeti.haarProb Circle
    let Θ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      (singleMatCLM 2 0 1).compLpL 2 μ ∘L entryLpCLM μ 2 0 1
    let Φ : Unit → Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      fun _ ↦ ofEntryLp !![0, (1 / (Real.sqrt 8 : ℂ)) • torusWindow1; 0, 0]
    ∃ (χ : HilbertBasis (Unit × torusLattice8 × torusDualLattice8) ℂ
        (lp (fun _ : Unit × torusLattice8 × torusDualLattice8 ↦ Matrix (Fin 2) (Fin 2) ℂ) 2))
      (Ω : lp (fun _ : Unit × torusLattice8 × torusDualLattice8 ↦
          Matrix (Fin 2) (Fin 2) ℂ) 2 →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ),
      (∀ p, matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        Φ p = Ω (χ p)) ∧
      (∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ,
        1 * RCLike.re (matrixInner (Θ (Θ.adjoint f)) f).trace ≤
          RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace ∧
        RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace ≤
          1 * RCLike.re (matrixInner (Θ.adjoint (Θ f)) f).trace) ∧
      (¬ ∃ α β : ℝ, IsMatrixThetaGaborFrame μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        Θ Φ α β) := by
  classical
  intro μ Θ Φ
  let eIdx : (Unit × torusLattice8 × torusDualLattice8) ≃ (Fin 8 × ℤ) :=
    (Equiv.punitProd _).trans (Equiv.prodCongr torusLattice8EquivFin8.symm
      (torusDualLattice8EquivInt.toEquiv.trans Multiplicative.toAdd))
  let eFin : (Fin 2 × Fin 2) ≃ Fin 4 :=
    { toFun := fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨2 * i + j, by omega⟩
      invFun := fun ⟨k, hk⟩ ↦ (⟨k / 2, by omega⟩, ⟨k % 2, by omega⟩)
      left_inv := fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> rfl
      right_inv := fun k ↦ by fin_cases k <;> rfl }
  let eBasis : ((Fin 2 × Fin 2) × (Unit × torusLattice8 × torusDualLattice8)) ≃
      (Unit × torusLattice8 × torusDualLattice8) :=
    ((Equiv.prodCongr eFin eIdx).trans
      ((Equiv.prodComm (Fin 4) (Fin 8 × ℤ)).trans
        ((Equiv.prodAssoc (Fin 8) ℤ (Fin 4)).trans
          (Equiv.prodCongr (Equiv.refl (Fin 8))
            ((Equiv.prodComm ℤ (Fin 4)).trans fin4ProdIntEquivInt))))).trans eIdx.symm
  let bL := matrixEll2HilbertBasis (Unit × torusLattice8 × torusDualLattice8)
  have hχ_ortho : Orthonormal ℂ (fun p ↦ bL (eBasis.symm p)) :=
    bL.orthonormal.comp _ eBasis.symm.injective
  have hχ_span : (Submodule.span ℂ (Set.range (fun p ↦ bL (eBasis.symm p))))ᗮ = ⊥ := by
    have hr : Set.range (fun p ↦ bL (eBasis.symm p)) = Set.range bL :=
      eBasis.symm.surjective.range_comp bL
    rw [hr]
    exact Submodule.topologicalClosure_eq_top_iff.mp bL.dense_span
  let χ : HilbertBasis (Unit × torusLattice8 × torusDualLattice8) ℂ
      (lp (fun _ : Unit × torusLattice8 × torusDualLattice8 ↦ Matrix (Fin 2) (Fin 2) ℂ) 2) :=
    HilbertBasis.mkOfOrthogonalEqBot hχ_ortho hχ_span
  let ψ : (Unit × torusLattice8 × torusDualLattice8) → Lp ℂ 2 μ :=
    fun p ↦ lcaModulate μ p.2.2.1
      (lcaTranslate μ p.2.1.1 ((1 / (Real.sqrt 8 : ℂ)) • torusWindow1))
  have hψ_frame : ∀ g : Lp ℂ 2 μ,
      Summable (fun p : Unit × torusLattice8 × torusDualLattice8 ↦ ‖⟪ψ p, g⟫_ℂ‖ ^ 2) ∧
      (∑' p : Unit × torusLattice8 × torusDualLattice8, ‖⟪ψ p, g⟫_ℂ‖ ^ 2) = ‖g‖ ^ 2 := by
    intro g
    have h8 := (InnerProductSpace.isHilbertFrame_iff.mp
      (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow1)).2.2 g
    have hterm : ∀ p : Unit × torusLattice8 × torusDualLattice8,
        ‖⟪ψ p, g⟫_ℂ‖ ^ 2 = (1 / 8 : ℝ) *
          ‖⟪lcaModulate μ p.2.2.1 (lcaTranslate μ p.2.1.1 torusWindow1), g⟫_ℂ‖ ^ 2 := fun p ↦ by
      dsimp only [ψ]
      rw [map_smul, map_smul, inner_smul_left, norm_mul, mul_pow]
      have hnorm : ‖starRingEnd ℂ (1 / (Real.sqrt 8 : ℂ))‖ ^ 2 = (1 / 8 : ℝ) := by
        rw [RCLike.norm_conj, one_div, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 8), inv_pow, Real.sq_sqrt (by positivity)]
        norm_num
      rw [hnorm]
    simp_rw [hterm]
    let eUnit : (torusLattice8 × torusDualLattice8) ≃
        (Unit × torusLattice8 × torusDualLattice8) := (Equiv.punitProd _).symm
    have hs : Summable (fun q : torusLattice8 × torusDualLattice8 ↦
        (1 / 8 : ℝ) * ‖⟪lcaModulate μ q.2.1 (lcaTranslate μ q.1.1 torusWindow1), g⟫_ℂ‖ ^ 2) :=
      h8.1.mul_left (1 / 8)
    refine ⟨eUnit.summable_iff.mp hs, ?_⟩
    rw [← eUnit.tsum_eq, tsum_mul_left]
    change (1 / 8 : ℝ) * (∑' q : torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate μ q.2.1 (lcaTranslate μ q.1.1 torusWindow1), g⟫_ℂ‖ ^ 2) = ‖g‖ ^ 2
    rw [le_antisymm h8.2.2 h8.2.1]
    ring
  have h2r : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  let W₀ : Lp ℂ 2 μ →L[ℂ] lp (fun _ : Unit × torusLattice8 × torusDualLattice8 ↦ ℂ) 2 :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ ⟨fun p ↦ ⟪ψ p, g⟫_ℂ, by
          refine memℓp_gen ?_
          rw [h2r]; simp_rw [Real.rpow_two]; exact (hψ_frame g).1⟩
        map_add' := fun g₁ g₂ ↦ by ext p; exact inner_add_right _ _ _
        map_smul' := fun c g ↦ by ext p; exact inner_smul_right _ _ _ }
      1 fun g ↦ by
        rw [one_mul]
        refine lp.norm_le_of_tsum_le (by norm_num) (norm_nonneg g) ?_
        change (∑' p : Unit × torusLattice8 × torusDualLattice8,
          ‖⟪ψ p, g⟫_ℂ‖ ^ (2 : ℝ≥0∞).toReal) ≤ ‖g‖ ^ (2 : ℝ≥0∞).toReal
        have hle : (∑' p : Unit × torusLattice8 × torusDualLattice8, ‖⟪ψ p, g⟫_ℂ‖ ^ 2) ≤ ‖g‖ ^ 2 :=
          ((hψ_frame g).2).le
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hle
  have hW₀_norm : ∀ g : Lp ℂ 2 μ, ‖W₀ g‖ = ‖g‖ := fun g ↦ by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hL := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (W₀ g)
    rw [h2r] at hL; simp_rw [Real.rpow_two] at hL
    exact hL.trans (hψ_frame g).2
  let J₀ : Lp ℂ 2 μ →L[ℂ]
      lp (fun _ : Unit × torusLattice8 × torusDualLattice8 ↦ Matrix (Fin 2) (Fin 2) ℂ) 2 :=
    (χ.repr.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp W₀
  let Ω : lp (fun _ : Unit × torusLattice8 × torusDualLattice8 ↦
        Matrix (Fin 2) (Fin 2) ℂ) 2 →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
    (singleMat01CLM μ).comp J₀.adjoint
  have hΘ_entry : ∀ (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ) (i j : Fin 2),
      entryLp (Θ f) i j = if i = 0 ∧ j = 1 then entryLp f 0 1 else 0 := fun f i j ↦
    entryLp_singleMat01CLM μ (entryLp f 0 1) i j
  have hΘ_adj : Θ.adjoint = Θ := by
    refine ((ContinuousLinearMap.eq_adjoint_iff Θ Θ).2 fun f g ↦ ?_).symm
    rw [inner_eq_sum_inner_entryLp, inner_eq_sum_inner_entryLp]
    simp_rw [hΘ_entry, Fin.sum_univ_two]
    simp
  have hΘ_norm : ∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ,
      ‖Θ f‖ ^ 2 = ‖entryLp f 0 1‖ ^ 2 := fun f ↦ by
    rw [norm_sq_eq_sum_norm_sq_entryLp, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, hΘ_entry]
  have hJ₀_norm : ∀ g : Lp ℂ 2 μ, ‖J₀ g‖ = ‖g‖ := fun g ↦ by
    change ‖χ.repr.symm (W₀ g)‖ = ‖g‖
    rw [LinearIsometryEquiv.norm_map, hW₀_norm]
  refine ⟨χ, Ω, fun p ↦ ?_, fun f ↦ ?_, ?_⟩
  · have hJ_adj_χ : J₀.adjoint (χ p) = ψ p := by
      refine ext_inner_right ℂ fun g ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_left]
      change ⟪χ p, χ.repr.symm (W₀ g)⟫_ℂ = ⟪ψ p, g⟫_ℂ
      rw [← χ.repr_apply_apply (χ.repr.symm (W₀ g)) p, χ.repr.apply_symm_apply]
      rfl
    have hatom_eq : matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle)) Φ p =
        singleMat01CLM μ (ψ p) := by
      rw [← ofEntryLp_entryLp (matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle)) Φ p),
        ← ofEntryLp_entryLp (singleMat01CLM μ (ψ p))]
      congr 1; ext i j
      simp only [Matrix.of_apply, matrixGaborAtom_def, ContinuousMulEquiv.refl_apply,
        entryLp_lcaModulate, entryLp_lcaTranslate, Φ, entryLp_ofEntryLp,
        entryLp_singleMat01CLM]
      fin_cases i <;> fin_cases j <;> simp [ψ]
    rw [hatom_eq]; change _ = singleMat01CLM μ (J₀.adjoint (χ p)); rw [hJ_adj_χ]
  · have hS_adj : (singleMat01CLM μ).adjoint = entryLpCLM μ 2 0 1 := by
      refine ((ContinuousLinearMap.eq_adjoint_iff (entryLpCLM μ 2 0 1)
        (singleMat01CLM μ)).2 fun u g ↦ ?_).symm
      rw [inner_eq_sum_inner_entryLp]
      simp_rw [entryLp_singleMat01CLM, Fin.sum_univ_two]
      simp [entryLp_def]
    have hΩ_adj : Ω.adjoint f = J₀ (entryLp f 0 1) := by
      dsimp only [Ω]
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, hS_adj]
      rfl
    have hreΩ : RCLike.re (matrixInner (Ω (Ω.adjoint f)) f).trace = ‖entryLp f 0 1‖ ^ 2 := by
      rw [re_trace_matrixInner_comp_adjoint_self, hΩ_adj, hJ₀_norm]
    rw [hreΩ, re_trace_matrixInner_comp_adjoint_self, re_trace_matrixInner_adjoint_comp_self,
      hΘ_adj, hΘ_norm, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨α, β, hFrame⟩
    let f₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ := ofEntryLp !![0, 0; 0, torusWindow1]
    have hΦ_entry : ∀ (p : Unit × torusLattice8 × torusDualLattice8) (i j : Fin 2),
        entryLp (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          Φ p) i j = if i = 0 ∧ j = 1 then ψ p else 0 := fun p i j ↦ by
      simp only [matrixGaborAtom_def, ContinuousMulEquiv.refl_apply, entryLp_lcaModulate,
        entryLp_lcaTranslate, Φ, entryLp_ofEntryLp, ψ]
      fin_cases i <;> fin_cases j <;> simp
    have htsum_eq : (∑' p, ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        Φ p) f₀‖ ^ 2) = ‖torusWindow1‖ ^ 2 := by
      have hterm : ∀ p : Unit × torusLattice8 × torusDualLattice8,
          ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
            (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
            Φ p) f₀‖ ^ 2 = ‖⟪ψ p, torusWindow1⟫_ℂ‖ ^ 2 := fun p ↦ by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
        simp only [Fin.sum_univ_two, Complex.normSq_eq_norm_sq, matrixInner_apply, hΦ_entry,
          f₀, entryLp_ofEntryLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
          inner_zero_left, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
          zero_add, add_zero, norm_inner_symm]
        simp
      simp_rw [hterm]
      exact (hψ_frame torusWindow1).2
    have hΘf₀ : Θ f₀ = 0 := by
      rw [← ofEntryLp_entryLp (Θ f₀)]
      have hmat : (Matrix.of fun i j ↦ entryLp (Θ f₀) i j) = 0 := by
        ext i j
        simp only [Matrix.of_apply, Matrix.zero_apply, hΘ_entry]
        fin_cases i <;> fin_cases j <;> simp [f₀]
      rw [hmat, ofEntryLp_zero]
    have hub := (hFrame.2.2 f₀).2.2
    rw [htsum_eq, hΘf₀, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at hub
    have hpos : 0 < ‖torusWindow1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr torusWindow1_ne_zero)
    linarith

end Theorem314

end Papers.arxiv_2209_08551

end
