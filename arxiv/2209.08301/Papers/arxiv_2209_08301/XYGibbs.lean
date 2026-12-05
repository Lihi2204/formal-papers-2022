module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2209_08301.CorollariesX

import TauCeti.LinearAlgebra.Matrix.Vec

/-!
# XY State Space Embedding and 3-Variable XY Gibbs Kernel

Constructs the state-space embedding, volume-preserving coordinate equivalences, block-diagonal
matrix helpers, and shared 3-variable deterministic scan Gibbs transition kernel for the two
Bayesian multivariate EIV regression models with errors in both features `X` and responses `Y`
(`Section 2.2`, `main.tex:839–1030`), and conjugates `xyGibbsKernel` to `gibbsKernel`.

## Main declarations

* `Papers.arxiv_2209_08301.XYThetaBetaIndex`, `Papers.arxiv_2209_08301.XYFirstCoord`,
  `Papers.arxiv_2209_08301.XYSpace`, `Papers.arxiv_2209_08301.xyRefMeasure`,
  `Papers.arxiv_2209_08301.xyRefMeasure_def`: product state space and reference measure.
* `Papers.arxiv_2209_08301.xyIndexEquiv`, `Papers.arxiv_2209_08301.xyPairToRaw`,
  `Papers.arxiv_2209_08301.xyRawToGen`, `Papers.arxiv_2209_08301.xyFirstCoordEquiv`,
  `Papers.arxiv_2209_08301.xyFirstCoordEquiv_apply`,
  `Papers.arxiv_2209_08301.measurePreserving_xySpaceEquiv`: volume-preserving coordinate
  reindexing from `(V_lat, θβ)` to `ThetaBetaIndex m (n + q) p`.
* `Papers.arxiv_2209_08301.posDef_blockDiagonal`,
  `Papers.arxiv_2209_08301.inv_blockDiagonal`,
  `Papers.arxiv_2209_08301.posDef_fromBlocks_diag`,
  `Papers.arxiv_2209_08301.inv_fromBlocks_diag`,
  `Papers.arxiv_2209_08301.xy_residual_eq`,
  `Papers.arxiv_2209_08301.xy_prior_quadForm_eq`: block covariance and quadratic-form identities.
* `Papers.arxiv_2209_08301.xyStep1Scale`, `Papers.arxiv_2209_08301.xyStep2Gram`,
  `Papers.arxiv_2209_08301.xyStep2Cov`, `Papers.arxiv_2209_08301.xyStep2Mean`,
  `Papers.arxiv_2209_08301.xyGibbsKernel`,
  `Papers.arxiv_2209_08301.xy_gibbs_conjugation`: shared 3-step XY Gibbs transition kernel and
  its exact conjugation to `gibbsKernel`.

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2.2 (`main.tex:839–1025`).

## Formalization notes

Step 2 uses the true stacked dimension `m * (n + q + p)` on `XYThetaBetaIndex m n q p` and
Kronecker permutation `xyStackEquiv m n q p` rather than `N_{p+q}` (`Erratum 3`); see
`Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

/-! ### 1. XY State Space, Volume-Preserving Embedding, and Matrix Block Helpers -/

section XYEmbedding

/-- Combined parameter index `(ν, (θ, β))` of dimension `m * n + (m * q + m * p)` for the
feature-and-response EIV models (`main.tex:843–875`). -/
abbrev XYThetaBetaIndex (m n q p : ℕ) : Type :=
  (Fin m × Fin n) ⊕ ThetaBetaIndex m q p

/-- First coordinate `(A, (V_lat, θβ))` of the 3-block XY Gibbs state space. -/
abbrev XYFirstCoord (n p m q : ℕ) : Type :=
  Matrix (Fin n) (Fin p) ℝ ×
    (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))

/-- Full 4-block state space `((A, (V_lat, θβ)), Σ)` for Bayesian EIV regression with errors in
both features and responses. -/
abbrev XYSpace (n p m q : ℕ) : Type :=
  XYFirstCoord n p m q × SymMat m

/-- Product Lebesgue × symmetric-Lebesgue reference measure on `XYSpace n p m q`. -/
def xyRefMeasure (m n p q : ℕ) : Measure (XYSpace n p m q) :=
  ((volume : Measure (Matrix (Fin n) (Fin p) ℝ)).prod
    ((volume : Measure (Matrix (Fin n) (Fin m) ℝ)).prod
      (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))))).prod
    (symmetricLebesgue m)

theorem xyRefMeasure_def (m n p q : ℕ) :
    xyRefMeasure m n p q =
      ((volume : Measure (Matrix (Fin n) (Fin p) ℝ)).prod
        ((volume : Measure (Matrix (Fin n) (Fin m) ℝ)).prod
          (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))))).prod
        (symmetricLebesgue m) := rfl

instance sigmaFinite_xyRefMeasure (m n p q : ℕ) :
    SigmaFinite (xyRefMeasure m n p q) := by
  rw [xyRefMeasure_def]
  infer_instance

/-- Canonical index equivalence identifying `(ν, (θ, β))` with `ThetaBetaIndex m (n + q) p`. -/
def xyIndexEquiv (m n q p : ℕ) :
    XYThetaBetaIndex m n q p ≃ ThetaBetaIndex m (n + q) p where
  toFun
    | Sum.inl (k, i) => Sum.inl (k, finSumFinEquiv (Sum.inl i))
    | Sum.inr (Sum.inl (k, j)) => Sum.inl (k, finSumFinEquiv (Sum.inr j))
    | Sum.inr (Sum.inr (k, l)) => Sum.inr (k, l)
  invFun
    | Sum.inl (k, r) =>
        match finSumFinEquiv.symm r with
        | Sum.inl i => Sum.inl (k, i)
        | Sum.inr j => Sum.inr (Sum.inl (k, j))
    | Sum.inr (k, l) => Sum.inr (Sum.inr (k, l))
  left_inv x := by
    rcases x with ⟨k, i⟩ | ⟨⟨k, j⟩ | ⟨k, l⟩⟩ <;> simp
  right_inv y := by
    rcases y with ⟨k, r⟩ | ⟨k, l⟩
    · cases h : finSumFinEquiv.symm r with
      | inl i =>
        have hr : r = finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hr
        simp
      | inr j =>
        have hr : r = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq finSumFinEquiv).mp h
        subst hr
        simp
    · rfl

@[simp]
lemma xyIndexEquiv_inl (k : Fin m) (i : Fin n) :
    xyIndexEquiv m n q p (Sum.inl (k, i)) = Sum.inl (k, finSumFinEquiv (Sum.inl i)) := rfl

@[simp]
lemma xyIndexEquiv_inr_inl (k : Fin m) (j : Fin q) :
    xyIndexEquiv m n q p (Sum.inr (Sum.inl (k, j))) =
      Sum.inl (k, finSumFinEquiv (Sum.inr j)) := rfl

@[simp]
lemma xyIndexEquiv_inr_inr (k : Fin m) (l : Fin p) :
    xyIndexEquiv m n q p (Sum.inr (Sum.inr (k, l))) = Sum.inr (k, l) := rfl

@[simp]
lemma xyIndexEquiv_symm_inr (k : Fin m) (l : Fin p) :
    (xyIndexEquiv m n q p).symm (Sum.inr (k, l)) = Sum.inr (Sum.inr (k, l)) := rfl

/-- Measurable equivalence packaging `(V_lat, θβ)` into `EuclideanSpace ℝ (XYThetaBetaIndex)`. -/
def xyPairToRaw (m n q p : ℕ) :
    (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) ≃ᵐ
      EuclideanSpace ℝ (XYThetaBetaIndex m n q p) :=
  let eMat : Matrix (Fin n) (Fin m) ℝ ≃ᵐ (Fin m × Fin n → ℝ) :=
    (TauCeti.matrixVecMeasurableEquiv (m := Fin n) (n := Fin m) (α := ℝ) 2).trans
      (MeasurableEquiv.toLp 2 _).symm
  let eVec : EuclideanSpace ℝ (ThetaBetaIndex m q p) ≃ᵐ (ThetaBetaIndex m q p → ℝ) :=
    (MeasurableEquiv.toLp 2 _).symm
  (eMat.prodCongr eVec).trans
    ((MeasurableEquiv.sumPiEquivProdPi (fun _ : XYThetaBetaIndex m n q p ↦ ℝ)).symm.trans
      (MeasurableEquiv.toLp 2 _))

@[simp]
lemma xyPairToRaw_apply_inl (V_lat : Matrix (Fin n) (Fin m) ℝ)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (k : Fin m) (i : Fin n) :
    xyPairToRaw m n q p (V_lat, θβ) (Sum.inl (k, i)) = V_lat i k := by
  dsimp only [xyPairToRaw, MeasurableEquiv.prodCongr, Equiv.prodCongr]
  simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi,
    TauCeti.matrixVecMeasurableEquiv_apply, Matrix.vec]

@[simp]
lemma xyPairToRaw_apply_inr (V_lat : Matrix (Fin n) (Fin m) ℝ)
    (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (u : ThetaBetaIndex m q p) :
    xyPairToRaw m n q p (V_lat, θβ) (Sum.inr u) = θβ u := by
  dsimp only [xyPairToRaw, MeasurableEquiv.prodCongr, Equiv.prodCongr]
  simp [MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.sumPiEquivProdPi]

lemma volume_preserving_xyPairToRaw (m n q p : ℕ) :
    MeasurePreserving (xyPairToRaw m n q p) volume volume := by
  have h1 : MeasurePreserving
      ((TauCeti.matrixVecMeasurableEquiv (m := Fin n) (n := Fin m) (α := ℝ) 2).trans
        (MeasurableEquiv.toLp 2 _).symm) volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m × Fin n)).comp
      TauCeti.volume_preserving_matrixVecMeasurableEquiv
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (ThetaBetaIndex m q p → ℝ)).symm
      volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ThetaBetaIndex m q p)
  have h3 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : XYThetaBetaIndex m n q p ↦ ℝ)).symm
      volume volume := by
    simpa only [volume_pi] using
      volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : XYThetaBetaIndex m n q p ↦ ℝ)
  have h4 : MeasurePreserving (MeasurableEquiv.toLp 2 (XYThetaBetaIndex m n q p → ℝ))
      volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (XYThetaBetaIndex m n q p)).symm _
  exact h4.comp (h3.comp (h1.prod h2))

/-- Coordinate-reindexing equivalence between `EuclideanSpace ℝ (XYThetaBetaIndex m n q p)`
and `EuclideanSpace ℝ (ThetaBetaIndex m (n + q) p)`. -/
def xyRawToGen (m n q p : ℕ) :
    EuclideanSpace ℝ (XYThetaBetaIndex m n q p) ≃ᵐ
      EuclideanSpace ℝ (ThetaBetaIndex m (n + q) p) :=
  (MeasurableEquiv.toLp 2 _).symm.trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (xyIndexEquiv m n q p)).trans
      (MeasurableEquiv.toLp 2 _))

@[simp]
lemma xyRawToGen_apply (w : EuclideanSpace ℝ (XYThetaBetaIndex m n q p))
    (u : ThetaBetaIndex m (n + q) p) :
    xyRawToGen m n q p w u = w ((xyIndexEquiv m n q p).symm u) := by
  dsimp only [xyRawToGen]
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply, MeasurableEquiv.toLp_apply,
    PiLp.toLp_apply, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq,
    MeasurableEquiv.toLp_symm_apply]

@[simp]
lemma xyRawToGen_symm_apply (w : EuclideanSpace ℝ (ThetaBetaIndex m (n + q) p))
    (v : XYThetaBetaIndex m n q p) :
    (xyRawToGen m n q p).symm w v = w (xyIndexEquiv m n q p v) := by
  dsimp only [xyRawToGen]
  rw [MeasurableEquiv.trans_symm, MeasurableEquiv.trans_symm, MeasurableEquiv.trans_apply,
    MeasurableEquiv.trans_apply, MeasurableEquiv.symm_symm, MeasurableEquiv.toLp_apply,
    PiLp.toLp_apply, MeasurableEquiv.toLp_symm_apply]
  change ((Equiv.piCongrLeft (fun _ ↦ ℝ) (xyIndexEquiv m n q p)).symm w.ofLp) v = _
  rw [Equiv.piCongrLeft_symm_apply]

lemma volume_preserving_xyRawToGen (m n q p : ℕ) :
    MeasurePreserving (xyRawToGen m n q p) volume volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (XYThetaBetaIndex m n q p → ℝ)).symm
      volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (XYThetaBetaIndex m n q p)
  have h2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (xyIndexEquiv m n q p)) volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) (xyIndexEquiv m n q p)
  have h3 : MeasurePreserving (MeasurableEquiv.toLp 2 (ThetaBetaIndex m (n + q) p → ℝ))
      volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp
      (ThetaBetaIndex m (n + q) p)).symm _
  exact h3.comp (h2.comp h1)

/-- Canonical first-coordinate embedding `XYFirstCoord n p m q ≃ᵐ EIVFirstCoord n p m (n + q)`. -/
def xyFirstCoordEquiv (n p m q : ℕ) :
    XYFirstCoord n p m q ≃ᵐ EIVFirstCoord n p m (n + q) :=
  (MeasurableEquiv.refl (Matrix (Fin n) (Fin p) ℝ)).prodCongr
    ((xyPairToRaw m n q p).trans (xyRawToGen m n q p))

@[simp]
lemma xyFirstCoordEquiv_apply (x : XYFirstCoord n p m q) :
    xyFirstCoordEquiv n p m q x =
      (x.1, xyRawToGen m n q p (xyPairToRaw m n q p x.2)) := rfl

lemma volume_preserving_xyFirstCoordEquiv (n p m q : ℕ) :
    MeasurePreserving (xyFirstCoordEquiv n p m q) volume volume :=
  (MeasurePreserving.id _).prod
    ((volume_preserving_xyRawToGen m n q p).comp (volume_preserving_xyPairToRaw m n q p))

lemma measurePreserving_xySpaceEquiv (n p m q : ℕ) :
    MeasurePreserving ((xyFirstCoordEquiv n p m q).prodCongr (MeasurableEquiv.refl (SymMat m)))
      (xyRefMeasure m n p q) (generalRefMeasure m n p (n + q)) := by
  rw [xyRefMeasure_def, generalRefMeasure_def]
  exact (volume_preserving_xyFirstCoordEquiv n p m q).prod (MeasurePreserving.id _)

/-- Column-index equivalence identifying `(Fin n ⊕ Fin q) ⊕ Fin p` with
`Fin (n + q) ⊕ Fin p`. -/
def xyColEquiv (n q p : ℕ) : (Fin n ⊕ Fin q) ⊕ Fin p ≃ Fin (n + q) ⊕ Fin p :=
  Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin p))

@[simp]
lemma xyColEquiv_inl_inl (r : Fin n) :
    xyColEquiv n q p (Sum.inl (Sum.inl r)) = Sum.inl (finSumFinEquiv (Sum.inl r)) := rfl

@[simp]
lemma xyColEquiv_inl_inr (j : Fin q) :
    xyColEquiv n q p (Sum.inl (Sum.inr j)) = Sum.inl (finSumFinEquiv (Sum.inr j)) := rfl

@[simp]
lemma xyColEquiv_inr (l : Fin p) :
    xyColEquiv n q p (Sum.inr l) = Sum.inr l := rfl

/-- Kronecker stack equivalence between `XYThetaBetaIndex m n q p` and
`Fin m × ((Fin n ⊕ Fin q) ⊕ Fin p)`. -/
def xyStackEquiv (m n q p : ℕ) :
    XYThetaBetaIndex m n q p ≃ Fin m × ((Fin n ⊕ Fin q) ⊕ Fin p) where
  toFun
    | Sum.inl (k, i) => (k, Sum.inl (Sum.inl i))
    | Sum.inr (Sum.inl (k, j)) => (k, Sum.inl (Sum.inr j))
    | Sum.inr (Sum.inr (k, l)) => (k, Sum.inr l)
  invFun
    | (k, Sum.inl (Sum.inl i)) => Sum.inl (k, i)
    | (k, Sum.inl (Sum.inr j)) => Sum.inr (Sum.inl (k, j))
    | (k, Sum.inr l) => Sum.inr (Sum.inr (k, l))
  left_inv x := by rcases x with ⟨k, i⟩ | ⟨⟨k, j⟩ | ⟨k, l⟩⟩ <;> rfl
  right_inv y := by rcases y with ⟨k, (i | j) | l⟩ <;> rfl

lemma xyIndexEquiv_vecStackEquiv (v : XYThetaBetaIndex m n q p) :
    vecStackEquiv m (n + q) p (xyIndexEquiv m n q p v) =
      Prod.map id (xyColEquiv n q p) (xyStackEquiv m n q p v) := by
  rcases v with ⟨k, i⟩ | ⟨⟨k, j⟩ | ⟨k, l⟩⟩ <;> rfl

/-- A block-diagonal real matrix with positive-definite diagonal blocks is positive definite. -/
lemma posDef_blockDiagonal {o r : ℕ} {U : Fin o → Matrix (Fin r) (Fin r) ℝ}
    (hU : ∀ i, (U i).PosDef) : (Matrix.blockDiagonal U).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.blockDiagonal_transpose]
    congr 1
    ext i a b
    exact (hU i).isHermitian.isSymm.apply a b
  · have hv_ne : ∃ i : Fin o, (fun k ↦ v (k, i)) ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun ⟨k, i⟩ ↦ congrFun (h i) k)
    obtain ⟨i₀, hi₀⟩ := hv_ne
    have hsum : v ⬝ᵥ (Matrix.blockDiagonal U) *ᵥ v =
        ∑ i : Fin o, (fun k ↦ v (k, i)) ⬝ᵥ (U i) *ᵥ (fun k ↦ v (k, i)) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      have hin : (∑ k' : Fin r, ∑ i' : Fin o, (if i = i' then U i k k' else 0) * v (k', i')) =
          ∑ k' : Fin r, U i k k' * v (k', i) := by
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        simp
      rw [hin, Finset.mul_sum]
    simp only [star_trivial]
    rw [hsum]
    exact Finset.sum_pos' (fun i _ ↦ by
        simpa only [star_trivial] using (hU i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, by
        simpa only [star_trivial] using (hU i₀).dotProduct_mulVec_pos hi₀⟩

/-- Inversion distributes entrywise over positive-definite block-diagonal matrices. -/
lemma inv_blockDiagonal {o r : ℕ} {U : Fin o → Matrix (Fin r) (Fin r) ℝ}
    (hU : ∀ i, (U i).PosDef) :
    (Matrix.blockDiagonal U)⁻¹ = Matrix.blockDiagonal (fun i ↦ (U i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal_mul]
  have h1 : (fun i : Fin o ↦ U i * (U i)⁻¹) = 1 := funext fun i ↦ by
    let _ : Invertible (U i) := (hU i).isUnit.invertible
    exact Matrix.mul_inv_of_invertible (U i)
  rw [h1, Matrix.blockDiagonal_one]

/-- A `2 × 2` block-diagonal matrix with positive-definite blocks is positive definite. -/
lemma posDef_fromBlocks_diag {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.PosDef) (hB : B.PosDef) : (Matrix.fromBlocks A 0 0 B).PosDef := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]
    simp only [Matrix.conjTranspose_zero, show Aᴴ = A from hA.isHermitian.eq,
      show Bᴴ = B from hB.isHermitian.eq]
  · simp only [star_trivial, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block,
      Matrix.zero_mulVec, add_zero, zero_add, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
    have h1 : 0 ≤ (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) := by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inl)
    have h2 : 0 ≤ (v ∘ Sum.inr) ⬝ᵥ B *ᵥ (v ∘ Sum.inr) := by
      simpa only [star_trivial] using hB.posSemidef.dotProduct_mulVec_nonneg (v ∘ Sum.inr)
    by_cases hl : v ∘ Sum.inl = 0
    · have hr : v ∘ Sum.inr ≠ 0 := fun hr ↦ hv (funext fun x ↦ by
        rcases x with a | b
        · exact congrFun hl a
        · exact congrFun hr b)
      have hpos : 0 < (v ∘ Sum.inr) ⬝ᵥ B *ᵥ (v ∘ Sum.inr) := by
        simpa only [star_trivial] using hB.dotProduct_mulVec_pos hr
      exact add_pos_of_nonneg_of_pos h1 hpos
    · have hpos : 0 < (v ∘ Sum.inl) ⬝ᵥ A *ᵥ (v ∘ Sum.inl) := by
        simpa only [star_trivial] using hA.dotProduct_mulVec_pos hl
      exact add_pos_of_pos_of_nonneg hpos h2

/-- Inversion distributes across `2 × 2` block-diagonal positive-definite matrices. -/
lemma inv_fromBlocks_diag {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {A : Matrix α α ℝ} {B : Matrix β β ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (Matrix.fromBlocks A 0 0 B)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 B⁻¹ := by
  let _ : Invertible A := hA.isUnit.invertible
  let _ : Invertible B := hB.isUnit.invertible
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_inv_of_invertible, Matrix.fromBlocks_one]

private lemma xy_inner_toLp_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma map_xyRawToGen_multivariateGaussian
    (μ : EuclideanSpace ℝ (XYThetaBetaIndex m n q p))
    {S : Matrix (XYThetaBetaIndex m n q p) (XYThetaBetaIndex m n q p) ℝ}
    (hS : S.PosDef) :
    (multivariateGaussian μ S).map (xyRawToGen m n q p) =
      multivariateGaussian (xyRawToGen m n q p μ)
        (S.submatrix (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm) := by
  have hmp := volume_preserving_xyRawToGen m n q p
  have hS' : (S.submatrix (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm).PosDef :=
    hS.submatrix (xyIndexEquiv m n q p).symm.injective
  rw [multivariateGaussian_eq_withDensity hS, multivariateGaussian_eq_withDensity hS',
    (xyRawToGen m n q p).map_withDensity, hmp.map_eq]
  congr 1 with y
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  have hcard : Fintype.card (XYThetaBetaIndex m n q p) =
      Fintype.card (ThetaBetaIndex m (n + q) p) :=
    Fintype.card_congr (xyIndexEquiv m n q p)
  have hdet : (S.submatrix (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm).det =
      S.det :=
    Matrix.det_submatrix_equiv_self (xyIndexEquiv m n q p).symm S
  have hinv : (S.submatrix (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm)⁻¹ =
      S⁻¹.submatrix (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm :=
    inv_submatrix_equiv (xyIndexEquiv m n q p).symm hS
  have hquad : ⟪(xyRawToGen m n q p).symm y - μ,
        S⁻¹.toEuclideanLin ((xyRawToGen m n q p).symm y - μ)⟫_ℝ =
      ⟪y - xyRawToGen m n q p μ,
        (S.submatrix (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm)⁻¹.toEuclideanLin
          (y - xyRawToGen m n q p μ)⟫_ℝ := by
    rw [hinv]
    symm
    refine quadForm_submatrix_equiv (xyIndexEquiv m n q p).symm S⁻¹
      (y - xyRawToGen m n q p μ) ((xyRawToGen m n q p).symm y - μ) fun u ↦ ?_
    simp
  dsimp only
  rw [hcard, hdet, hquad]

/-- Row `i` of `generalResidual` under the XY reindexing reduces to
`V_lat i - Θᵀ Z_i - Bᵀ A_i`. -/
lemma xy_residual_eq (Z : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin p) ℝ)
    (V_lat : Matrix (Fin n) (Fin m) ℝ) (θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (P₁ : GeneralEIVRegression m n p (n + q))
    (hR : P₁.R = 0)
    (hM : P₁.M = (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z).submatrix
      id finSumFinEquiv.symm)
    (i : Fin n) :
    P₁.R i - (extractTheta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ P₁.M i -
        (extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ A i =
      V_lat i - (extractTheta θβ)ᵀ *ᵥ Z i - (extractBeta θβ)ᵀ *ᵥ A i := by
  have hθ : (extractTheta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))))ᵀ *ᵥ P₁.M i =
      -V_lat i + (extractTheta θβ)ᵀ *ᵥ Z i := by
    ext k'
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hM, Matrix.submatrix_apply,
      id_eq, extractTheta_apply, xyRawToGen_apply]
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply, Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr,
      Matrix.neg_apply, Matrix.one_apply]
    have hV : ∑ x : Fin n,
        (xyPairToRaw m n q p (V_lat, θβ))
            ((xyIndexEquiv m n q p).symm (Sum.inl (k', finSumFinEquiv (Sum.inl x)))) *
          -(if i = x then (1 : ℝ) else 0) =
        -V_lat i k' := by
      have hterm : ∀ x : Fin n,
          (xyPairToRaw m n q p (V_lat, θβ))
              ((xyIndexEquiv m n q p).symm (Sum.inl (k', finSumFinEquiv (Sum.inl x)))) *
            -(if i = x then (1 : ℝ) else 0) =
          if x = i then -V_lat i k' else 0 := fun x ↦ by
        by_cases hx : i = x
        · subst hx
          have heq : (xyIndexEquiv m n q p).symm (Sum.inl (k', finSumFinEquiv (Sum.inl i))) =
              Sum.inl (k', i) := by
            rw [← xyIndexEquiv_inl, Equiv.symm_apply_apply]
          rw [ite_eq_left rfl, ite_eq_left rfl, heq, xyPairToRaw_apply_inl]
          ring
        · have hx' : x ≠ i := Ne.symm hx
          rw [ite_eq_right hx, ite_eq_right hx']
          simp
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hZ : ∑ j : Fin q,
        (xyPairToRaw m n q p (V_lat, θβ))
          ((xyIndexEquiv m n q p).symm (Sum.inl (k', finSumFinEquiv (Sum.inr j)))) * Z i j =
        ∑ j : Fin q, extractTheta θβ j k' * Z i j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : (xyIndexEquiv m n q p).symm (Sum.inl (k', finSumFinEquiv (Sum.inr j))) =
          Sum.inr (Sum.inl (k', j)) := by
        rw [← xyIndexEquiv_inr_inl, Equiv.symm_apply_apply]
      rw [heq, xyPairToRaw_apply_inr, extractTheta_apply]
    rw [hV, hZ]
    simp [Matrix.mulVec, dotProduct]
  have hB : extractBeta (xyRawToGen m n q p (xyPairToRaw m n q p (V_lat, θβ))) =
      extractBeta θβ := by
    ext l k'
    simp only [extractBeta_apply, xyRawToGen_apply, xyIndexEquiv_symm_inr, xyPairToRaw_apply_inr]
  have hR0 : P₁.R i = 0 := by rw [hR]; rfl
  rw [hR0, zero_sub, hθ, hB]
  ext k
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply]
  ring

/-- Prior quadratic-form decomposition across the block covariance `diag(blockDiagonal U, J₀)`. -/
lemma xy_prior_quadForm_eq
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ)
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (hU : ∀ i, (U i).PosDef) (hJ₀ : J₀.PosDef)
    (Y V_lat : Matrix (Fin n) (Fin m) ℝ)
    (j₀ θβ : EuclideanSpace ℝ (ThetaBetaIndex m q p)) :
    let e := xyRawToGen m n q p
    let C₀ := (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).submatrix
      (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm
    let w := e (xyPairToRaw m n q p (V_lat, θβ))
    let c₀ := e (xyPairToRaw m n q p (Y, j₀))
    ⟪w - c₀, C₀⁻¹.toEuclideanLin (w - c₀)⟫_ℝ =
      (∑ i : Fin n, (V_lat i - Y i) ⬝ᵥ (U i)⁻¹ *ᵥ (V_lat i - Y i)) +
        ⟪θβ - j₀, J₀⁻¹.toEuclideanLin (θβ - j₀)⟫_ℝ := by
  intro e C₀ w c₀
  have hC_big : (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).PosDef :=
    posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀
  have hinv_C₀ : C₀⁻¹ =
      (Matrix.fromBlocks (Matrix.blockDiagonal (fun i ↦ (U i)⁻¹)) 0 0 J₀⁻¹).submatrix
        (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm := by
    rw [inv_submatrix_equiv (xyIndexEquiv m n q p).symm hC_big,
      inv_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀, inv_blockDiagonal hU]
  have hw_eq : ⟪w - c₀, C₀⁻¹.toEuclideanLin (w - c₀)⟫_ℝ =
      ⟪xyPairToRaw m n q p (V_lat, θβ) - xyPairToRaw m n q p (Y, j₀),
        (Matrix.fromBlocks (Matrix.blockDiagonal (fun i ↦ (U i)⁻¹)) 0 0 J₀⁻¹).toEuclideanLin
          (xyPairToRaw m n q p (V_lat, θβ) - xyPairToRaw m n q p (Y, j₀))⟫_ℝ := by
    rw [hinv_C₀]
    refine quadForm_submatrix_equiv (xyIndexEquiv m n q p).symm _ _ _ fun u ↦ ?_
    simp only [PiLp.sub_apply, w, c₀, e, xyRawToGen_apply]
  rw [hw_eq, xy_inner_toLp_eq_dotProduct]
  set diff : XYThetaBetaIndex m n q p → ℝ :=
    (xyPairToRaw m n q p (V_lat, θβ) - xyPairToRaw m n q p (Y, j₀)).ofLp
  rw [Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  have h1_eq : (Matrix.blockDiagonal (fun i ↦ (U i)⁻¹) *ᵥ (diff ∘ Sum.inl) +
      (0 : Matrix (Fin m × Fin n) (ThetaBetaIndex m q p) ℝ) *ᵥ (diff ∘ Sum.inr) ⊕ᵥ
      ((0 : Matrix (ThetaBetaIndex m q p) (Fin m × Fin n) ℝ) *ᵥ (diff ∘ Sum.inl) +
        J₀⁻¹ *ᵥ (diff ∘ Sum.inr))) ∘ Sum.inl =
      (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) *ᵥ (diff ∘ Sum.inl) := by
    ext x
    simp [Matrix.zero_mulVec]
  have h2_eq : (Matrix.blockDiagonal (fun i ↦ (U i)⁻¹) *ᵥ (diff ∘ Sum.inl) +
      (0 : Matrix (Fin m × Fin n) (ThetaBetaIndex m q p) ℝ) *ᵥ (diff ∘ Sum.inr) ⊕ᵥ
      ((0 : Matrix (ThetaBetaIndex m q p) (Fin m × Fin n) ℝ) *ᵥ (diff ∘ Sum.inl) +
        J₀⁻¹ *ᵥ (diff ∘ Sum.inr))) ∘ Sum.inr =
      J₀⁻¹ *ᵥ (diff ∘ Sum.inr) := by
    ext x
    simp [Matrix.zero_mulVec]
  rw [h1_eq, h2_eq]
  have hU_term : (diff ∘ Sum.inl) ⬝ᵥ
      (Matrix.blockDiagonal (fun i ↦ (U i)⁻¹)) *ᵥ (diff ∘ Sum.inl) =
      ∑ i : Fin n, (V_lat i - Y i) ⬝ᵥ (U i)⁻¹ *ᵥ (V_lat i - Y i) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.blockDiagonal_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiff_ik : (diff ∘ Sum.inl) (k, i) = V_lat i k - Y i k := by
      simp [diff]
    have hin : (∑ k' : Fin m, ∑ i' : Fin n,
          (if i = i' then (U i)⁻¹ k k' else 0) * (diff ∘ Sum.inl) (k', i')) =
        ∑ k' : Fin m, (U i)⁻¹ k k' * (V_lat i k' - Y i k') := by
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      simp [diff]
    rw [hdiff_ik, hin]
    rfl
  have hJ_term : (diff ∘ Sum.inr) ⬝ᵥ J₀⁻¹ *ᵥ (diff ∘ Sum.inr) =
      ⟪θβ - j₀, J₀⁻¹.toEuclideanLin (θβ - j₀)⟫_ℝ := by
    rw [xy_inner_toLp_eq_dotProduct]
    rfl
  rw [hU_term, hJ_term]

/-- Coordinate swap isolating `(A, Σ)` as first block and `(ν, θβ)` as second block. -/
def xySwap2 (n p m q : ℕ) :
    XYSpace n p m q ≃ᵐ
      (Matrix (Fin n) (Fin p) ℝ × SymMat m) ×
        (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

@[simp]
lemma xySwap2_symm_apply
    (w : (Matrix (Fin n) (Fin p) ℝ × SymMat m) ×
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))) :
    (xySwap2 n p m q).symm w = ((w.1.1, w.2), w.1.2) := rfl

/-- Coordinate swap isolating `((ν, θβ), Σ)` as first block and `A` as second block. -/
def xySwap3 (n p m q : ℕ) :
    XYSpace n p m q ≃ᵐ
      ((Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m) ×
        Matrix (Fin n) (Fin p) ℝ :=
  (MeasurableEquiv.prodCongr MeasurableEquiv.prodComm (MeasurableEquiv.refl _)).trans
    (MeasurableEquiv.prodAssoc.trans
      (((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm).trans
        MeasurableEquiv.prodAssoc.symm))

@[simp]
lemma xySwap3_symm_apply
    (w : ((Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m) ×
      Matrix (Fin n) (Fin p) ℝ) :
    (xySwap3 n p m q).symm w = ((w.2, w.1.1), w.1.2) := rfl

end XYEmbedding

/-! ### 2. Shared XY Gibbs Transition Kernel and Conjugation (`main.tex:880–1025`) -/

section XYGibbs

/-- Shared Step 1 scale `B'_{n, t} = (V_lat - Z Θ - A B)ᵀ (V_lat - Z Θ - A B) + B₀`
(`main.tex:892–894`, `main.tex:994`). -/
def xyStep1Scale (B₀ : Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin q) ℝ)
    (x : XYFirstCoord n p m q) : Matrix (Fin m) (Fin m) ℝ :=
  (x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2)ᵀ *
    (x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2) + B₀

lemma measurable_xyStep1Scale (p : ℕ) (B₀ : Matrix (Fin m) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) :
    Measurable (xyStep1Scale (p := p) B₀ Z) := by
  have hΘ : Measurable fun x : XYFirstCoord n p m q ↦ Z * extractTheta x.2.2 := by
    rw [Matrix.measurable_iff]
    intro i k
    simp only [Matrix.mul_apply]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
    exact (measurable_extractTheta.comp (measurable_snd.comp measurable_snd)).eval_matrix
  have hA : Measurable fun x : XYFirstCoord n p m q ↦ x.1 * extractBeta x.2.2 := by
    rw [Matrix.measurable_iff]
    intro i k
    simp only [Matrix.mul_apply]
    refine Finset.measurable_sum _ fun l _ ↦ ?_
    exact (measurable_fst.eval_matrix).mul
      ((measurable_extractBeta.comp (measurable_snd.comp measurable_snd)).eval_matrix)
  have hres : Measurable fun x : XYFirstCoord n p m q ↦
      x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2 := by
    rw [Matrix.measurable_iff]
    intro i k
    exact (((measurable_fst.comp measurable_snd).eval_matrix (i := i) (j := k)).sub
      (hΘ.eval_matrix (i := i) (j := k))).sub (hA.eval_matrix (i := i) (j := k))
  have hgram : Measurable fun x : XYFirstCoord n p m q ↦
      (x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2)ᵀ *
        (x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2) := by
    rw [Matrix.measurable_iff]
    intro k₁ k₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    exact (hres.eval_matrix (i := i) (j := k₁)).mul (hres.eval_matrix (i := i) (j := k₂))
  rw [Matrix.measurable_iff]
  intro k₁ k₂
  exact (hgram.eval_matrix (i := k₁) (j := k₂)).add measurable_const

/-- Shared Step 2 precision Gram term `Σ⁻¹ ⊗ [-I, Z, A]ᵀ [-I, Z, A]` reindexed to
`XYThetaBetaIndex m n q p`. -/
def xyStep2Gram (Z : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin p) ℝ)
    (cov : SymMat m) : Matrix (XYThetaBetaIndex m n q p) (XYThetaBetaIndex m n q p) ℝ :=
  let X_des := Matrix.fromCols (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z) A
  (((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ (X_desᵀ * X_des))).submatrix
    (xyStackEquiv m n q p) (xyStackEquiv m n q p)

lemma measurable_xyStep2Gram (p : ℕ) (Z : Matrix (Fin n) (Fin q) ℝ) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ xyStep2Gram Z y.1 y.2 := by
  rw [Matrix.measurable_iff]
  intro u v
  simp only [xyStep2Gram, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hinv : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      (y.2 : Matrix (Fin m) (Fin m) ℝ)⁻¹ :=
    measurable_matrix_inv.comp (measurable_subtype_coe.comp measurable_snd)
  have hdes : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      Matrix.fromCols (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z) y.1 := by
    rw [Matrix.measurable_iff]
    intro i s
    rcases s with (r | j) | l
    · exact measurable_const
    · exact measurable_const
    · exact measurable_fst.eval_matrix
  refine (hinv.eval_matrix (i := (xyStackEquiv m n q p u).1)
    (j := (xyStackEquiv m n q p v).1)).mul ?_
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact (hdes.eval_matrix (i := i) (j := (xyStackEquiv m n q p u).2)).mul
    (hdes.eval_matrix (i := i) (j := (xyStackEquiv m n q p v).2))

/-- Shared Step 2 covariance `J'_{n, t}` on `XYThetaBetaIndex m n q p` (dimension `m * (n + q + p)`,
`main.tex:906–914`, `main.tex:1003`). -/
def xyStep2Cov (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin q) ℝ)
    (A : Matrix (Fin n) (Fin p) ℝ) (cov : SymMat m) :
    Matrix (XYThetaBetaIndex m n q p) (XYThetaBetaIndex m n q p) ℝ :=
  let C₀_inv := Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹
  (xyStep2Gram Z A cov + C₀_inv)⁻¹

lemma measurable_xyStep2Cov (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin q) ℝ) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦ xyStep2Cov J₀ U Z y.1 y.2 := by
  have hgr := measurable_xyStep2Gram (m := m) p Z
  have hsum : Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      xyStep2Gram Z y.1 y.2 +
        Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹ := by
    rw [Matrix.measurable_iff]
    intro a b
    exact (hgr.eval_matrix (i := a) (j := b)).add measurable_const
  exact measurable_matrix_inv.comp hsum

/-- Shared Step 2 mean `j'_{n, t}` on `EuclideanSpace ℝ (XYThetaBetaIndex m n q p)`
(`main.tex:916–922`, `main.tex:1002`). -/
def xyStep2Mean (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) (A : Matrix (Fin n) (Fin p) ℝ) (cov : SymMat m) :
    EuclideanSpace ℝ (XYThetaBetaIndex m n q p) :=
  let C₀_inv := Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹
  (xyStep2Cov J₀ U Z A cov).toEuclideanLin
    (C₀_inv.toEuclideanLin (xyPairToRaw m n q p (Y, j₀)))

lemma measurable_xyStep2Mean (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) :
    Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
      xyStep2Mean j₀ J₀ U Y Z y.1 y.2 := by
  have hmat := measurable_xyStep2Cov J₀ U Z
  refine (MeasurableEquiv.toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun u ↦ ?_)
  change Measurable fun y : Matrix (Fin n) (Fin p) ℝ × SymMat m ↦
    (xyStep2Cov J₀ U Z y.1 y.2 *ᵥ
      ((Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹).toEuclideanLin
        (xyPairToRaw m n q p (Y, j₀))).ofLp) u
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.measurable_sum _ fun v _ ↦ (hmat.eval_matrix).mul measurable_const

private lemma xyStep2Cov_eq (P₁ : GeneralEIVRegression m n p (n + q))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin q) ℝ)
    (hU : ∀ i, (U i).PosDef) (hJ₀ : J₀.PosDef)
    (hC₀_eq : P₁.C₀ = (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).submatrix
      (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm)
    (hM_eq : P₁.M = (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z).submatrix
      id finSumFinEquiv.symm)
    (A : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    xyStep2Cov J₀ U Z A cov =
      (step2Cov P₁ A cov).submatrix (xyIndexEquiv m n q p) (xyIndexEquiv m n q p) := by
  have hC₀ : P₁.C₀.PosDef := by
    rw [hC₀_eq]
    exact (posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀).submatrix
      (xyIndexEquiv m n q p).symm.injective
  have hS2 : (step2Cov P₁ A cov).PosDef := posDef_step2Cov P₁ hC₀ A hcov
  have hS2_inv : (step2Gram P₁ A cov + P₁.C₀⁻¹).PosDef := by
    rw [step2Cov_def] at hS2
    exact Matrix.posDef_inv_iff.mp hS2
  rw [step2Cov_def, ← inv_submatrix_equiv (xyIndexEquiv m n q p) hS2_inv,
    Matrix.submatrix_add, xyStep2Cov]
  congr 1
  congr 1
  · ext u v
    rw [Matrix.submatrix_apply, step2Gram_def, Matrix.submatrix_apply]
    simp only [xyStep2Gram, Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
      Matrix.transpose_apply, designMat_def, hM_eq]
    rw [xyIndexEquiv_vecStackEquiv, xyIndexEquiv_vecStackEquiv]
    have hfst : ∀ x : Fin m × ((Fin n ⊕ Fin q) ⊕ Fin p),
        (Prod.map (id : Fin m → Fin m) (xyColEquiv n q p) x).1 = x.1 := fun _ ↦ rfl
    have hsnd : ∀ x : Fin m × ((Fin n ⊕ Fin q) ⊕ Fin p),
        (Prod.map (id : Fin m → Fin m) (xyColEquiv n q p) x).2 =
          xyColEquiv n q p x.2 := fun _ ↦ rfl
    rw [hfst, hfst, hsnd, hsnd]
    have hdes : ∀ (i : Fin n) (s : (Fin n ⊕ Fin q) ⊕ Fin p),
        Matrix.fromCols
          ((Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z).submatrix id
            finSumFinEquiv.symm) A i (xyColEquiv n q p s) =
          Matrix.fromCols (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z) A i s := by
      intro i s
      rcases s with (r | j) | l <;> simp
    simp_rw [hdes]
  · have hC₀_big : (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).PosDef :=
      posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀
    have hinv : P₁.C₀⁻¹ =
        (Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹).submatrix
          (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm := by
      rw [hC₀_eq, inv_submatrix_equiv (xyIndexEquiv m n q p).symm hC₀_big,
        inv_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀, inv_blockDiagonal hU]
    rw [hinv, Matrix.submatrix_submatrix]
    simp

private lemma posDef_xyStep2Cov (P₁ : GeneralEIVRegression m n p (n + q))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Z : Matrix (Fin n) (Fin q) ℝ)
    (hU : ∀ i, (U i).PosDef) (hJ₀ : J₀.PosDef)
    (hC₀_eq : P₁.C₀ = (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).submatrix
      (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm)
    (hM_eq : P₁.M = (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z).submatrix
      id finSumFinEquiv.symm)
    (A : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    (xyStep2Cov J₀ U Z A cov).PosDef := by
  have hC₀ : P₁.C₀.PosDef := by
    rw [hC₀_eq]
    exact (posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀).submatrix
      (xyIndexEquiv m n q p).symm.injective
  rw [xyStep2Cov_eq P₁ J₀ U Z hU hJ₀ hC₀_eq hM_eq A hcov]
  exact (posDef_step2Cov P₁ hC₀ A hcov).submatrix (xyIndexEquiv m n q p).injective

private lemma xyStep2Mean_eq (P₁ : GeneralEIVRegression m n p (n + q))
    (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ)
    (hU : ∀ i, (U i).PosDef) (hJ₀ : J₀.PosDef)
    (hc₀_eq : P₁.c₀ = xyRawToGen m n q p (xyPairToRaw m n q p (Y, j₀)))
    (hC₀_eq : P₁.C₀ = (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).submatrix
      (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm)
    (hR_eq : P₁.R = 0)
    (hM_eq : P₁.M = (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z).submatrix
      id finSumFinEquiv.symm)
    (A : Matrix (Fin n) (Fin p) ℝ) {cov : SymMat m}
    (hcov : (cov : Matrix (Fin m) (Fin m) ℝ).PosDef) :
    xyRawToGen m n q p (xyStep2Mean j₀ J₀ U Y Z A cov) = step2Mean P₁ A cov := by
  have hcov_eq := xyStep2Cov_eq P₁ J₀ U Z hU hJ₀ hC₀_eq hM_eq A hcov
  have hC₀_big : (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).PosDef :=
    posDef_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀
  have hinv_C₀ : P₁.C₀⁻¹ =
      (Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹).submatrix
        (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm := by
    rw [hC₀_eq, inv_submatrix_equiv (xyIndexEquiv m n q p).symm hC₀_big,
      inv_fromBlocks_diag (posDef_blockDiagonal hU) hJ₀, inv_blockDiagonal hU]
  have hrhs_eq : step2Rhs P₁ A cov =
      xyRawToGen m n q p
        ((Matrix.fromBlocks (Matrix.blockDiagonal fun i ↦ (U i)⁻¹) 0 0 J₀⁻¹).toEuclideanLin
          (xyPairToRaw m n q p (Y, j₀))) := by
    rw [step2Rhs_def, hR_eq, Matrix.vec_zero, Matrix.mulVec_zero]
    have hzero : WithLp.toLp 2 ((0 : Fin m × (Fin (n + q) ⊕ Fin p) → ℝ) ∘
        vecStackEquiv m (n + q) p) = 0 := by ext; rfl
    rw [hzero, zero_add, hinv_C₀, hc₀_eq]
    ext u
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply,
      xyRawToGen_apply]
    rw [← Equiv.sum_comp (xyIndexEquiv m n q p).symm]
  rw [step2Mean_def, hrhs_eq, xyStep2Mean, hcov_eq]
  ext u
  simp only [xyRawToGen_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  rw [← Equiv.sum_comp (xyIndexEquiv m n q p)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Step 1 conditional kernel `Σ | A, ν, θ, β`. -/
def xyStep1Kernel (a₀ : ℝ) (B₀ : Matrix (Fin m) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) :
    Kernel (XYFirstCoord n p m q) (SymMat m) where
  toFun x := inverseWishartMeasure ((n : ℝ) + a₀) (xyStep1Scale B₀ Z x)
  measurable' := (measurable_inverseWishartMeasure m).comp
    (measurable_const.prodMk (measurable_xyStep1Scale p B₀ Z))

/-- Step 2 conditional kernel `(ν, θ, β)ᵀ | A, Σ`. -/
def xyStep2Kernel (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) :
    Kernel (Matrix (Fin n) (Fin p) ℝ × SymMat m)
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) :=
  ({ toFun := fun y ↦ multivariateGaussian (xyStep2Mean j₀ J₀ U Y Z y.1 y.2)
       (xyStep2Cov J₀ U Z y.1 y.2)
     measurable' := measurable_multivariateGaussian.comp
       ((measurable_xyStep2Mean j₀ J₀ U Y Z).prodMk (measurable_xyStep2Cov J₀ U Z)) } :
    Kernel (Matrix (Fin n) (Fin p) ℝ × SymMat m)
      (EuclideanSpace ℝ (XYThetaBetaIndex m n q p))).map (xyPairToRaw m n q p).symm

/-- Row-wise Step 3 product kernel for `(A_1, …, A_n) | ν, θ, β, Σ`. -/
def xyStep3PiKernel
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i) :
    Kernel ((Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m)
      (Fin n → EuclideanSpace ℝ (Fin p)) where
  toFun y := Measure.pi fun i : Fin n ↦
    multivariateGaussian (step3MeanFn y.1 y.2 i) (step3CovFn y.1 y.2 i)
  measurable' := by
    let ν : Fin n →
        ((Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m) →
        ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) := fun i y ↦
      ⟨multivariateGaussian (step3MeanFn y.1 y.2 i) (step3CovFn y.1 y.2 i), inferInstance⟩
    have hν : ∀ i, Measurable (ν i) := fun i ↦
      (measurable_multivariateGaussian.comp ((hmean i).prodMk (hcov i))).subtype_mk
    exact TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_toMeasure ν hν

/-- Step 3 conditional kernel assembling independent rows into `Matrix (Fin n) (Fin p) ℝ`. -/
def xyStep3Kernel
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i) :
    Kernel ((Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m)
      (Matrix (Fin n) (Fin p) ℝ) :=
  (xyStep3PiKernel step3MeanFn step3CovFn hmean hcov).map (rowsEquiv n p)

/-- De-initialized Step 1 update kernel on `XYFirstCoord → XYSpace`. -/
def xyUpdateCovKernel0 (a₀ : ℝ) (B₀ : Matrix (Fin m) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) : Kernel (XYFirstCoord n p m q) (XYSpace n p m q) :=
  Kernel.id ×ₖ xyStep1Kernel a₀ B₀ Z

/-- Full-state Step 2 update kernel `(ν, θ, β) | A, Σ`. -/
def xyUpdateNuThetaBetaKernel (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) : Kernel (XYSpace n p m q) (XYSpace n p m q) :=
  ((Kernel.id ×ₖ xyStep2Kernel j₀ J₀ U Y Z).comap (fun z : XYSpace n p m q ↦ (z.1.1, z.2))
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).map (xySwap2 n p m q).symm

/-- Full-state Step 3 update kernel `A | ν, θ, β, Σ`. -/
def xyUpdateAKernel
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i) :
    Kernel (XYSpace n p m q) (XYSpace n p m q) :=
  ((Kernel.id ×ₖ xyStep3Kernel step3MeanFn step3CovFn hmean hcov).comap
    (fun z : XYSpace n p m q ↦ (z.1.2, z.2))
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).map (xySwap3 n p m q).symm

/-- Shared 3-variable deterministic scan Gibbs transition kernel for feature-and-response EIV
models (`main.tex:880–943`, `main.tex:987–1025`). -/
def xyGibbsKernel (a₀ : ℝ) (B₀ : Matrix (Fin m) (Fin m) ℝ)
    (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ)
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i) :
    Kernel (XYSpace n p m q) (XYSpace n p m q) :=
  (xyUpdateAKernel step3MeanFn step3CovFn hmean hcov ∘ₖ
    xyUpdateNuThetaBetaKernel j₀ J₀ U Y Z ∘ₖ
    xyUpdateCovKernel0 a₀ B₀ Z).comap Prod.fst measurable_fst

private lemma isMarkovKernel_xyStep2Kernel (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) :
    IsMarkovKernel (xyStep2Kernel j₀ J₀ U Y Z) := by
  dsimp only [xyStep2Kernel]
  have : IsMarkovKernel
      ({ toFun := fun y ↦ multivariateGaussian (xyStep2Mean j₀ J₀ U Y Z y.1 y.2)
           (xyStep2Cov J₀ U Z y.1 y.2)
         measurable' := measurable_multivariateGaussian.comp
           ((measurable_xyStep2Mean j₀ J₀ U Y Z).prodMk (measurable_xyStep2Cov J₀ U Z)) } :
        Kernel (Matrix (Fin n) (Fin p) ℝ × SymMat m)
          (EuclideanSpace ℝ (XYThetaBetaIndex m n q p))) :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure
      (multivariateGaussian (xyStep2Mean j₀ J₀ U Y Z y.1 y.2) (xyStep2Cov J₀ U Z y.1 y.2)))⟩
  exact Kernel.IsMarkovKernel.map _ (xyPairToRaw m n q p).symm.measurable

private lemma isMarkovKernel_xyStep3Kernel
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i) :
    IsMarkovKernel (xyStep3Kernel step3MeanFn step3CovFn hmean hcov) := by
  have : IsMarkovKernel (xyStep3PiKernel step3MeanFn step3CovFn hmean hcov) :=
    ⟨fun _ ↦ by
      change IsProbabilityMeasure (Measure.pi fun _ ↦ multivariateGaussian _ _)
      infer_instance⟩
  exact Kernel.IsMarkovKernel.map _ (rowsEquiv n p).measurable

private lemma lintegral_xyUpdateNuThetaBetaKernel
    (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ) (z : XYSpace n p m q)
    {f : XYSpace n p m q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z', f z' ∂(xyUpdateNuThetaBetaKernel j₀ J₀ U Y Z z) =
      ∫⁻ νθβ', f ((z.1.1, νθβ'), z.2) ∂(xyStep2Kernel j₀ J₀ U Y Z (z.1.1, z.2)) := by
  have := isMarkovKernel_xyStep2Kernel j₀ J₀ U Y Z
  rw [xyUpdateNuThetaBetaKernel, Kernel.map_apply _ (xySwap2 n p m q).symm.measurable,
    lintegral_map hf (xySwap2 n p m q).symm.measurable, Kernel.comap_apply]
  change ∫⁻ a, (f ∘ (xySwap2 n p m q).symm) a
      ∂((Kernel.id ×ₖ xyStep2Kernel j₀ J₀ U Y Z) (z.1.1, z.2)) = _
  rw [Kernel.lintegral_id_prod (hf.comp (xySwap2 n p m q).symm.measurable)]
  simp only [Function.comp_apply, xySwap2_symm_apply]

private lemma lintegral_xyUpdateAKernel
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i)
    (z : XYSpace n p m q) {f : XYSpace n p m q → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z', f z' ∂(xyUpdateAKernel step3MeanFn step3CovFn hmean hcov z) =
      ∫⁻ A', f ((A', z.1.2), z.2)
        ∂(xyStep3Kernel step3MeanFn step3CovFn hmean hcov (z.1.2, z.2)) := by
  have := isMarkovKernel_xyStep3Kernel step3MeanFn step3CovFn hmean hcov
  rw [xyUpdateAKernel, Kernel.map_apply _ (xySwap3 n p m q).symm.measurable,
    lintegral_map hf (xySwap3 n p m q).symm.measurable, Kernel.comap_apply]
  change ∫⁻ a, (f ∘ (xySwap3 n p m q).symm) a
      ∂((Kernel.id ×ₖ xyStep3Kernel step3MeanFn step3CovFn hmean hcov) (z.1.2, z.2)) = _
  rw [Kernel.lintegral_id_prod (hf.comp (xySwap3 n p m q).symm.measurable)]
  simp only [Function.comp_apply, xySwap3_symm_apply]

/-- Conjugates `xyGibbsKernel` to `gibbsKernel P₁` across `xyFirstCoordEquiv`. -/
lemma xy_gibbs_conjugation
    (P₁ : GeneralEIVRegression m n p (n + q))
    (a₀ : ℝ) (B₀ : Matrix (Fin m) (Fin m) ℝ)
    (j₀ : EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (J₀ : Matrix (ThetaBetaIndex m q p) (ThetaBetaIndex m q p) ℝ)
    (U : Fin n → Matrix (Fin m) (Fin m) ℝ) (Y : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin q) ℝ)
    (hB₀ : P₁.B₀.PosDef) (ha₀_lt : (m : ℝ) - 1 < (n : ℝ) + P₁.a₀)
    (hU : ∀ i, (U i).PosDef) (hJ₀ : J₀.PosDef)
    (ha₀_eq : P₁.a₀ = a₀) (hB₀_eq : P₁.B₀ = B₀)
    (hc₀_eq : P₁.c₀ = xyRawToGen m n q p (xyPairToRaw m n q p (Y, j₀)))
    (hC₀_eq : P₁.C₀ = (Matrix.fromBlocks (Matrix.blockDiagonal U) 0 0 J₀).submatrix
      (xyIndexEquiv m n q p).symm (xyIndexEquiv m n q p).symm)
    (hR_eq : P₁.R = 0)
    (hM_eq : P₁.M = (Matrix.fromCols (-1 : Matrix (Fin n) (Fin n) ℝ) Z).submatrix
      id finSumFinEquiv.symm)
    (step3MeanFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → EuclideanSpace ℝ (Fin p))
    (step3CovFn : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) →
      SymMat m → Fin n → Matrix (Fin p) (Fin p) ℝ)
    (hmean : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3MeanFn y.1 y.2 i)
    (hcov : ∀ i, Measurable fun y :
      (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) × SymMat m ↦
      step3CovFn y.1 y.2 i)
    (h3Cov : ∀ νθβ (cov : SymMat m) i, (cov : Matrix (Fin m) (Fin m) ℝ).PosDef →
      step3CovFn νθβ cov i =
        step3Cov P₁ (xyRawToGen m n q p (xyPairToRaw m n q p νθβ)) cov i)
    (h3Mean : ∀ νθβ (cov : SymMat m) i, (cov : Matrix (Fin m) (Fin m) ℝ).PosDef →
      step3MeanFn νθβ cov i =
        step3Mean P₁ (xyRawToGen m n q p (xyPairToRaw m n q p νθβ)) cov i)
    (z : XYSpace n p m q) :
    xyGibbsKernel a₀ B₀ j₀ J₀ U Y Z step3MeanFn step3CovFn hmean hcov z =
      (gibbsKernel P₁ (xyFirstCoordEquiv n p m q z.1, z.2)).map
        ((xyFirstCoordEquiv n p m q).symm.prodCongr (MeasurableEquiv.refl (SymMat m))) := by
  let e₁ := xyFirstCoordEquiv n p m q
  let e₂ : (Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p)) ≃ᵐ
      EuclideanSpace ℝ (ThetaBetaIndex m (n + q) p) :=
    (xyPairToRaw m n q p).trans (xyRawToGen m n q p)
  let e : XYSpace n p m q ≃ᵐ EIVSpace n p m (n + q) :=
    e₁.prodCongr (MeasurableEquiv.refl (SymMat m))
  have he_symm : (e₁.symm.prodCongr (MeasurableEquiv.refl (SymMat m)) :
      EIVSpace n p m (n + q) → XYSpace n p m q) = e.symm := funext fun _ ↦ rfl
  rw [he_symm]
  have hscale_eq : ∀ x : XYFirstCoord n p m q,
      xyStep1Scale B₀ Z x = step1Scale P₁ (e₁ x) := fun x ↦ by
    have hres_mat : x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2 =
        generalResidual P₁ (e₁ x).1 (e₁ x).2 := by
      ext i k
      have hr := congrFun (xy_residual_eq Z x.1 x.2.1 x.2.2 P₁ hR_eq hM_eq i) k
      have hrow := congrFun (generalResidual_row P₁ (e₁ x).1 (e₁ x).2 i) k
      calc (x.2.1 - Z * extractTheta x.2.2 - x.1 * extractBeta x.2.2) i k
          = (x.2.1 i - (extractTheta x.2.2)ᵀ *ᵥ Z i - (extractBeta x.2.2)ᵀ *ᵥ x.1 i) k := by
            simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
        _ = generalResidual P₁ (e₁ x).1 (e₁ x).2 i k := hr.symm.trans hrow.symm
    rw [step1Scale_def, xyStep1Scale, hB₀_eq, hres_mat]
  have h1_meas : xyStep1Kernel a₀ B₀ Z z.1 = step1Kernel P₁ (e₁ z.1) := by
    change inverseWishartMeasure ((n : ℝ) + a₀) (xyStep1Scale B₀ Z z.1) =
      inverseWishartMeasure ((n : ℝ) + P₁.a₀) (step1Scale P₁ (e₁ z.1))
    rw [← ha₀_eq, hscale_eq z.1]
  have h_mk1_xy : IsMarkovKernel (xyStep1Kernel a₀ B₀ Z) := ⟨fun x ↦ by
    change IsProbabilityMeasure (inverseWishartMeasure ((n : ℝ) + a₀) (xyStep1Scale B₀ Z x))
    rw [← ha₀_eq, hscale_eq x]
    exact isProbabilityMeasure_inverseWishartMeasure (posDef_step1Scale P₁ hB₀ (e₁ x)) ha₀_lt⟩
  have := isMarkovKernel_step1Kernel P₁ hB₀ ha₀_lt
  have := isMarkovKernel_xyStep2Kernel j₀ J₀ U Y Z
  have := isMarkovKernel_xyStep3Kernel step3MeanFn step3CovFn hmean hcov
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs, xyGibbsKernel, Kernel.comap_apply,
    gibbsKernel_def, Kernel.comap_apply, gibbsKernel0_def]
  rw [Kernel.comp_apply' _ _ _ hs, Kernel.comp_apply' _ _ _ (e.symm.measurable hs)]
  change ∫⁻ a, ((xyUpdateAKernel step3MeanFn step3CovFn hmean hcov ∘ₖ
      xyUpdateNuThetaBetaKernel j₀ J₀ U Y Z) a) s
      ∂((Kernel.id ×ₖ xyStep1Kernel a₀ B₀ Z) z.1) =
    ∫⁻ a, ((updateAKernel P₁ ∘ₖ updateThetaBetaKernel P₁) a) (e.symm ⁻¹' s)
      ∂((Kernel.id ×ₖ step1Kernel P₁) (e₁ z.1))
  rw [Kernel.lintegral_id_prod (Kernel.measurable_coe _ hs),
    Kernel.lintegral_id_prod (Kernel.measurable_coe _ (e.symm.measurable hs)), h1_meas]
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ cov' : SymMat m ∂(step1Kernel P₁ (e₁ z.1)),
      (cov' : Matrix (Fin m) (Fin m) ℝ).PosDef := by
    rw [step1Kernel_apply]
    exact ae_posDef_inverseWishartMeasure ((n : ℝ) + P₁.a₀) (step1Scale P₁ (e₁ z.1))
  filter_upwards [hae] with cov' hcov'
  rw [Kernel.comp_apply' _ _ _ hs,
    Kernel.comp_apply' _ _ _ (e.symm.measurable hs),
    lintegral_xyUpdateNuThetaBetaKernel j₀ J₀ U Y Z (z.1, cov') (Kernel.measurable_coe _ hs),
    lintegral_updateThetaBetaKernel P₁ (e₁ z.1, cov')
      (Kernel.measurable_coe _ (e.symm.measurable hs))]
  have h2_map : (xyStep2Kernel j₀ J₀ U Y Z (z.1.1, cov')).map e₂ =
      step2Kernel P₁ ((e₁ z.1).1, cov') := by
    have he2_eq : (e₂ : _ → _) = xyRawToGen m n q p ∘ xyPairToRaw m n q p := rfl
    have he1_fst : (e₁ z.1).1 = z.1.1 := rfl
    rw [he1_fst, xyStep2Kernel, Kernel.map_apply _ (xyPairToRaw m n q p).symm.measurable,
      Measure.map_map e₂.measurable (xyPairToRaw m n q p).symm.measurable, he2_eq]
    have hcomp : (xyRawToGen m n q p ∘ xyPairToRaw m n q p) ∘ (xyPairToRaw m n q p).symm =
        xyRawToGen m n q p := by
      ext y; simp
    rw [hcomp]
    change (multivariateGaussian (xyStep2Mean j₀ J₀ U Y Z z.1.1 cov')
        (xyStep2Cov J₀ U Z z.1.1 cov')).map (xyRawToGen m n q p) =
      step2Kernel P₁ (z.1.1, cov')
    have hpd2 : (xyStep2Cov J₀ U Z z.1.1 cov').PosDef :=
      posDef_xyStep2Cov P₁ J₀ U Z hU hJ₀ hC₀_eq hM_eq z.1.1 hcov'
    rw [map_xyRawToGen_multivariateGaussian _ hpd2, step2Kernel_apply,
      xyStep2Mean_eq P₁ j₀ J₀ U Y Z hU hJ₀ hc₀_eq hC₀_eq hR_eq hM_eq z.1.1 hcov',
      xyStep2Cov_eq P₁ J₀ U Z hU hJ₀ hC₀_eq hM_eq z.1.1 hcov']
    simp
  have hm_upd : Measurable fun θβ' : EuclideanSpace ℝ (ThetaBetaIndex m (n + q) p) ↦
      updateAKernel P₁ ((z.1.1, θβ'), cov') (e.symm ⁻¹' s) :=
    (Kernel.measurable_coe (updateAKernel P₁) (e.symm.measurable hs)).comp
      ((measurable_const.prodMk measurable_id).prodMk measurable_const)
  rw [← h2_map]
  change ∫⁻ νθβ', xyUpdateAKernel step3MeanFn step3CovFn hmean hcov ((z.1.1, νθβ'), cov') s
      ∂(xyStep2Kernel j₀ J₀ U Y Z (z.1.1, cov')) =
    ∫⁻ θβ', updateAKernel P₁ ((z.1.1, θβ'), cov') (e.symm ⁻¹' s)
      ∂((xyStep2Kernel j₀ J₀ U Y Z (z.1.1, cov')).map e₂)
  rw [lintegral_map hm_upd e₂.measurable]
  refine lintegral_congr fun νθβ' ↦ ?_
  have hind_s : Measurable (s.indicator (1 : XYSpace n p m q → ℝ≥0∞)) :=
    measurable_const.indicator hs
  have hind_pre : Measurable ((e.symm ⁻¹' s).indicator (1 : EIVSpace n p m (n + q) → ℝ≥0∞)) :=
    measurable_const.indicator (e.symm.measurable hs)
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one (e.symm.measurable hs),
    lintegral_xyUpdateAKernel step3MeanFn step3CovFn hmean hcov ((z.1.1, νθβ'), cov') hind_s,
    lintegral_updateAKernel P₁ ((z.1.1, e₂ νθβ'), cov') hind_pre]
  have h3_meas : xyStep3Kernel step3MeanFn step3CovFn hmean hcov (νθβ', cov') =
      step3Kernel P₁ (e₂ νθβ', cov') := by
    rw [xyStep3Kernel, Kernel.map_apply _ (rowsEquiv n p).measurable, step3Kernel_apply]
    congr 1
    change Measure.pi (fun i : Fin n ↦
      multivariateGaussian (step3MeanFn νθβ' cov' i) (step3CovFn νθβ' cov' i)) = _
    congr 1
    funext i
    rw [h3Mean νθβ' cov' i hcov', h3Cov νθβ' cov' i hcov']
    rfl
  rw [h3_meas]
  refine lintegral_congr fun A' ↦ ?_
  have he_inv : e.symm ((A', e₂ νθβ'), cov') = ((A', νθβ'), cov') := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact (xyPairToRaw m n q p).trans (xyRawToGen m n q p) |>.symm_apply_apply νθβ'
    · rfl
  rw [← he_inv]
  by_cases hmem : e.symm ((A', e₂ νθβ'), cov') ∈ s <;> simp [hmem]

end XYGibbs

end Papers.arxiv_2209_08301
