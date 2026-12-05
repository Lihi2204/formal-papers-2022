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

import Mathlib.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Matrix-Valued $(\Theta, \Theta^*)$-Gabor Frames: Fundamental Properties and Existence

Formalization of Section 3.A (`Definition 3.1` through `Remark 3.10`) of `arXiv:2209.08551`:
comparison with standard matrix-valued Gabor frames (`Remark 3.2`, `Remark 3.3`), preservation
under bounded-below operators (`Proposition 3.4`), hyponormality necessity for tight
$(\Theta, \Theta^*)$-Gabor frames, preservation under hyponormal operators in the scalar and
adjointable matrix-valued settings (`Proposition 3.5`, `Remark 3.6`, `Proposition 3.7`), existence
of $\lambda_0$-$(\Theta, \Theta^*)$-tight matrix-valued Gabor frames (`Theorem 3.8`), the
$L^2(\mathbb{R}, \mathbb{C}^{3\times 3})$ indicator-window illustration (`Example 3.9`), and
non-necessity of adjointability (`Remark 3.10`).

## Main declarations

- Remark 3.2: `isMatrixThetaGaborFrame_id_iff_of_le`, `isMatrixThetaGaborFrame_id_iff`,
  `remark_3_2_non_standard_gabor_frame`.
- Remark 3.3: `remark_3_3_gabor_frame_not_theta_frame`.
- Proposition 3.4 & hyponormality: `IsMatrixGaborFrame.isMatrixThetaGaborFrame_of_boundedBelow`,
  `IsMatrixThetaFrame.isHyponormal`, `IsMatrixThetaTightGaborFrame.isHyponormal`.
- Proposition 3.5, Remark 3.6 & Proposition 3.7: `isThetaFrame_map_hyponormal_scalar`,
  `remark_3_6_non_adjointable_hyponormal_counterexample`,
  `IsMatrixFrame.map_hyponormal_of_adjointable`, `IsMatrixGaborFrame.map_hyponormal_of_adjointable`,
  `IsMatrixGaborFrame.isMatrixThetaGaborFrame_map_of_comm`,
  `IsMatrixGaborFrame.isMatrixThetaGaborFrame_rightMulCLM`.
- Theorem 3.8: `exists_matrixTightGaborFrame_of_parseval`,
  `exists_matrixThetaTightGaborFrame_of_parseval`, `exists_matrixThetaTightGaborFrame_circle`,
  `exists_matrixThetaTightFrame_of_hilbertBasis`, `exists_matrixThetaTightFrame`.
- Example 3.9 & Remark 3.10: `realHaarMeasure`, `realIntLattice`, `realDualIntLattice`,
  `realIndicatorWindow`, `isParsevalFrame_realIndicatorWindow`,
  `example_3_9_real_theta_gabor_frame`, `remark_3_10_non_adjointable_converse_fails`.

## Source correspondence

Formalizes Section 3.A (`\label{SecIII}` up to `\label{rm7}`, lines 225–485) of `arXiv:2209.08551`.
In Theorem 3.8, the paper's Gabor-based proof requires a scalar Parseval Gabor
frame for $L^2(G)$ (`exists_matrixThetaTightGaborFrame_of_parseval`, proved unconditionally on
$\mathbb{T}$ in `exists_matrixThetaTightGaborFrame_circle`), while the unconditional non-Gabor
statement (`\lambda_0$-$(\Theta, \Theta^*)$-tight frame for $L^2(G, \mathbb{C}^{n\times n})$`)
holds on any measure space using an abstract Hilbert basis of $L^2(G)$
(`exists_matrixThetaTightFrame_of_hilbertBasis`, `exists_matrixThetaTightFrame`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal lp
open scoped Papers.arxiv_2209_08551.FrobeniusScope

namespace Papers.arxiv_2209_08551

/-! ### Commutation Helpers and Torus Non-Vanishing -/

section OperatorHelpers

theorem rightMulCLM_lcaTranslate_comm {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (a : G)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    rightMulCLM μ A (lcaTranslate μ a f) = lcaTranslate μ a (rightMulCLM μ A f) := by
  ext1
  filter_upwards [coeFn_rightMulCLM A (lcaTranslate μ a f), coeFn_lcaTranslate μ a f,
    coeFn_lcaTranslate μ a (rightMulCLM μ A f),
    (measurePreserving_mul_right μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_rightMulCLM A f)] with x h1 h2 h3 h4
  rw [h1, h2, h3]; exact h4.symm

theorem rightMulCLM_lcaModulate_comm {G : Type*} [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] [Monoid G] (μ : Measure G) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (η : PontryaginDual G) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    rightMulCLM μ A (lcaModulate μ η f) = lcaModulate μ η (rightMulCLM μ A f) := by
  ext1
  filter_upwards [coeFn_rightMulCLM A (lcaModulate μ η f), coeFn_lcaModulate μ η f,
    coeFn_lcaModulate μ η (rightMulCLM μ A f), coeFn_rightMulCLM A f] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, Matrix.smul_mul]

private lemma adjoint_sandwichMulCLM {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : Aᴴ = A) :
    (leftMulCLM μ A ∘L rightMulCLM μ A).adjoint = leftMulCLM μ A ∘L rightMulCLM μ A := by
  have hcomm : leftMulCLM μ A ∘L rightMulCLM μ A = rightMulCLM μ A ∘L leftMulCLM μ A := by
    ext1 f; ext1
    filter_upwards [coeFn_leftMulCLM A (rightMulCLM μ A f), coeFn_rightMulCLM A f,
      coeFn_rightMulCLM A (leftMulCLM μ A f), coeFn_leftMulCLM A f] with x h1 h2 h3 h4
    change (leftMulCLM μ A (rightMulCLM μ A f)) x = (rightMulCLM μ A (leftMulCLM μ A f)) x
    rw [h1, h2, h3, h4, Matrix.mul_assoc]
  rw [ContinuousLinearMap.adjoint_comp, adjoint_leftMulCLM, adjoint_rightMulCLM, hA, ← hcomm]

private lemma torusWindow1_ne_zero : torusWindow1 ≠ 0 := by
  intro h0
  have hm : MemLp (fun _ : Circle ↦ (1 : ℂ)) 2 (TauCeti.haarProb Circle) := memLp_const (1 : ℂ)
  let f₁ : Lp ℂ 2 (TauCeti.haarProb Circle) := hm.toLp _
  have hf₁ : ‖f₁‖ ^ 2 = 1 := by
    apply Complex.ofReal_injective
    have hL : ((‖f₁‖ ^ 2 : ℝ) : ℂ) = ⟪f₁, f₁⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hL, MeasureTheory.L2.inner_def]
    have hae : (fun x : Circle ↦ ⟪f₁ x, f₁ x⟫_ℂ) =ᵐ[TauCeti.haarProb Circle] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hm.coeFn_toLp] with x hx
      dsimp only [f₁]; rw [hx]; simp
    rw [integral_congr_ae hae, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul]
    norm_num
  have ht := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow1)).2.2 f₁
  have hzero : (∑' p : torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.1.1 torusWindow1), f₁⟫_ℂ‖ ^ 2) = 0 := by
    simp [h0]
  have hle := ht.2.1
  rw [hf₁, hzero] at hle
  linarith

private lemma torusWindow1_norm_sq_pos : 0 < ‖torusWindow1‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr torusWindow1_ne_zero)

end OperatorHelpers

/-! ### Remarks 3.2–3.3, Proposition 3.4, and Hyponormality Necessity -/

section Section3ABasics

/-- For `α₀ ≤ β₀`, a matrix-valued `(I, I^*)`-Gabor frame is identical to a standard
matrix-valued Gabor frame (`Remark 3.2`). -/
theorem isMatrixThetaGaborFrame_id_iff_of_le {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G)
    (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) {α₀ β₀ : ℝ} (hαβ : α₀ ≤ β₀) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C
        (ContinuousLinearMap.id ℂ (Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)) Φ α₀ β₀ ↔
      IsMatrixGaborFrame μ Λ Λ' B C Φ α₀ β₀ := by
  rw [isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff, isMatrixGaborFrame_iff,
    isMatrixFrame_iff]
  refine ⟨fun h ↦ ⟨h.1, hαβ, fun f ↦ ?_⟩, fun h ↦ ⟨h.1, h.1.trans_le h.2.1, fun f ↦ ?_⟩⟩ <;>
    simpa [ContinuousLinearMap.adjoint_id] using h.2.2 f

/-- On any nontrivial `L²(G, ℂ^{n×n})`, a matrix-valued `(I, I^*)`-Gabor frame is equivalent to a
standard matrix-valued Gabor frame (`Remark 3.2`). -/
theorem isMatrixThetaGaborFrame_id_iff {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} [Nontrivial (Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)]
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G)
    (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C
        (ContinuousLinearMap.id ℂ (Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)) Φ α₀ β₀ ↔
      IsMatrixGaborFrame μ Λ Λ' B C Φ α₀ β₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (isMatrixThetaGaborFrame_id_iff_of_le μ Λ Λ' B C Φ h.2.1).mpr h⟩
  obtain ⟨f, hf⟩ := exists_ne (0 : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
  have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hl := (h.2.2 f).2.1
  have hu := (h.2.2 f).2.2
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply] at hl hu
  exact (isMatrixThetaGaborFrame_id_iff_of_le μ Λ Λ' B C Φ
    (le_of_mul_le_mul_right (hl.trans hu) hf_pos)).mp h

/-- `Remark 3.2`: For `Θ₀ : [[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦ [[0, f₁₂], [0, f₂₂]]` and windows
`Φ₀ = [[0, φ₁], [0, φ₁]]`, `Φ₁ = [[0, φ₂], [0, φ₂]]` on `Circle`, we have `Θ₀^* = Θ₀` and the
generated Gabor system is a `20`-`(Θ₀, Θ₀^*)`-tight matrix-valued Gabor frame, yet is NOT a
standard matrix-valued Gabor frame for any bounds `a₀, b₀`. -/
theorem remark_3_2_non_standard_gabor_frame :
    let μ := TauCeti.haarProb Circle
    let Φ₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      ofEntryLp !![0, torusWindow1; 0, torusWindow1]
    let Φ₁ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      ofEntryLp !![0, torusWindow2; 0, torusWindow2]
    let Θ₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      rightMulCLM μ !![(0 : ℂ), 0; 0, 1]
    Θ₀.adjoint = Θ₀ ∧
      IsMatrixThetaTightGaborFrame μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        Θ₀ ![Φ₀, Φ₁] 20 ∧
      ¬ ∃ a₀ b₀ : ℝ, IsMatrixGaborFrame μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        ![Φ₀, Φ₁] a₀ b₀ := by
  intro μ Φ₀ Φ₁ Θ₀
  have hadj : Θ₀.adjoint = Θ₀ := by
    dsimp only [Θ₀]; rw [adjoint_rightMulCLM]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hΘ_entry : ∀ (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ) (i j : Fin 2),
      entryLp (Θ₀ f) i j = if j = 1 then entryLp f i 1 else 0 := fun f i j ↦ by
    ext1
    filter_upwards [coeFn_entryLp (Θ₀ f) i j, coeFn_rightMulCLM !![(0 : ℂ), 0; 0, 1] f,
      coeFn_entryLp f i 1] with x h1 h2 h3
    rw [h1, h2]
    have h3' : entryLp f i 1 x = f x i 1 := h3
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one]
      exact h3'.symm
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_add, mul_one]
      exact h3'.symm
  have hΘ_norm : ∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ,
      ‖Θ₀ f‖ ^ 2 = ‖entryLp f 0 1‖ ^ 2 + ‖entryLp f 1 1‖ ^ 2 := fun f ↦ by
    rw [norm_sq_eq_sum_norm_sq_entryLp, Fin.sum_univ_two]; simp [Fin.sum_univ_two, hΘ_entry]
  have hatom_norm : ∀ (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ)
      (p : Fin 2 × torusLattice8 × torusDualLattice8),
      ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          ![Φ₀, Φ₁] p) f‖ ^ 2 =
        2 * ‖⟪lcaModulate μ p.2.2.1 (lcaTranslate μ p.2.1.1 (torusWindowPair p.1)),
          entryLp f 0 1⟫_ℂ‖ ^ 2 +
        2 * ‖⟪lcaModulate μ p.2.2.1 (lcaTranslate μ p.2.1.1 (torusWindowPair p.1)),
          entryLp f 1 1⟫_ℂ‖ ^ 2 := fun f p ↦ by
    rcases p with ⟨l, k, m⟩
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, matrixGaborAtom_apply, ContinuousMulEquiv.refl_apply,
      matrixInner_apply, entryLp_lcaModulate, entryLp_lcaTranslate, Complex.normSq_eq_norm_sq]
    fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Φ₀, Φ₁, torusWindowPair_zero, torusWindowPair_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, entryLp_ofEntryLp, Matrix.of_apply,
        map_zero, inner_zero_right, zero_add, norm_inner_symm] <;> ring
  have hsum_all : ∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ,
      Summable (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
        ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          ![Φ₀, Φ₁] p) f‖ ^ 2) ∧
      (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
        ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          ![Φ₀, Φ₁] p) f‖ ^ 2) = 20 * ‖Θ₀ f‖ ^ 2 := fun f ↦ by
    have h01 := sum_torusWindow12_inner_sq (entryLp f 0 1)
    have h11 := sum_torusWindow12_inner_sq (entryLp f 1 1)
    simp_rw [hatom_norm f]
    refine ⟨(h01.1.mul_left 2).add (h11.1.mul_left 2), ?_⟩
    rw [(h01.1.mul_left 2).tsum_add (h11.1.mul_left 2), tsum_mul_left, tsum_mul_left,
      h01.2, h11.2, hΘ_norm f]
    ring
  refine ⟨hadj, ?_, ?_⟩
  · rw [isMatrixThetaTightGaborFrame_iff, isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff]
    refine ⟨by norm_num, by norm_num, fun f ↦ ?_⟩
    obtain ⟨hs, heq⟩ := hsum_all f; rw [hadj]; exact ⟨hs, heq.ge, heq.le⟩
  · rintro ⟨a₀, b₀, hg⟩
    let f₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      ofEntryLp !![torusWindow1, 0; torusWindow1, 0]
    have hf₀_norm : ‖f₀‖ ^ 2 = 2 * ‖torusWindow1‖ ^ 2 := by
      rw [norm_sq_eq_sum_norm_sq_entryLp, Fin.sum_univ_two]; simp [f₀, Fin.sum_univ_two]; ring
    have hΘf₀ : ‖Θ₀ f₀‖ ^ 2 = 0 := by rw [hΘ_norm]; simp [f₀]
    have hle := (hg.2.2 f₀).2.1
    rw [(hsum_all f₀).2, hΘf₀, hf₀_norm] at hle
    nlinarith [hg.1, torusWindow1_norm_sq_pos]

/-- `Remark 3.3`: A standard matrix-valued Gabor frame need not be a
matrix-valued `(Θ, Θ^*)`-Gabor frame. Specifically, `torusAntidiagWindows` is a `10`-tight
matrix-valued Gabor frame on `Circle`, yet is not a `(Θ, Θ^*)`-Gabor frame for
`Θ : [[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦ [[f₁₁, 0], [0, 0]]` for any bounds `a, b`. -/
theorem remark_3_3_gabor_frame_not_theta_frame :
    let μ := TauCeti.haarProb Circle
    let Θ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      (singleMatCLM 2 0 0).compLpL 2 μ ∘L entryLpCLM μ 2 0 0
    IsMatrixTightFrame μ
        (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          torusAntidiagWindows) 10 ∧
      ¬ ∃ a b : ℝ, IsMatrixThetaGaborFrame μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        Θ torusAntidiagWindows a b := by
  intro μ Θ
  refine ⟨isMatrixTightGaborFrame_torusAntidiag, ?_⟩
  rintro ⟨a, b, hΘ⟩
  let f₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
    ofEntryLp !![0, torusWindow1; torusWindow1, torusWindow1]
  have hf₀_norm : ‖f₀‖ ^ 2 = 3 * ‖torusWindow1‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq_entryLp, Fin.sum_univ_two]; simp [f₀, Fin.sum_univ_two]; ring
  have hΘf₀ : Θ f₀ = 0 := by
    change (singleMatCLM 2 0 0).compLpL 2 μ (entryLp f₀ 0 0) = 0
    have h00 : entryLp f₀ 0 0 = 0 := by simp [f₀]
    rw [h00, map_zero]
  have htight := (isMatrixTightGaborFrame_torusAntidiag.2.2 f₀).2.1
  have hub := (hΘ.2.2 f₀).2.2
  rw [hΘf₀, norm_zero, sq, mul_zero, mul_zero] at hub
  nlinarith [torusWindow1_norm_sq_pos]

/-- `Proposition 3.4`: If `{E_{Cm} T_{Bk} Φ_l}` is a matrix-valued
`(γ, δ)`-Gabor frame on nontrivial `L²(G, ℂ^{n×n})` and `Θ` is bounded below by `α > 0`, then
`{E_{Cm} T_{Bk} Φ_l}` is a matrix-valued `(Θ, Θ^*)`-Gabor frame with bounds `γ / ‖Θ^*‖^2` and
`δ / α^2`. -/
theorem IsMatrixGaborFrame.isMatrixThetaGaborFrame_of_boundedBelow {G : Type*} [MeasurableSpace G]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] {n : ℕ} (hnt : Nontrivial (Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ))
    {ι₀ : Type*} {Λ : Subgroup G} {Λ' : Subgroup (PontryaginDual G)} {B : G ≃ₜ* G}
    {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ α : ℝ}
    (hΦ : IsMatrixGaborFrame μ Λ Λ' B C Φ γ δ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hα : 0 < α) (hlow : ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ, α * ‖f‖ ≤ ‖Θ f‖) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ (γ / ‖Θ.adjoint‖ ^ 2) (δ / α ^ 2) := by
  have := hnt
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
  have hΘ_ne : Θ ≠ 0 := by
    intro h0; have hle := hlow f₀; rw [h0, zero_apply, norm_zero] at hle
    linarith [mul_pos hα (norm_pos_iff.mpr hf₀)]
  have hadj_pos : 0 < ‖Θ.adjoint‖ := by
    rw [LinearIsometryEquiv.norm_map]; exact norm_pos_iff.mpr hΘ_ne
  have hadj_sq_pos : 0 < ‖Θ.adjoint‖ ^ 2 := sq_pos_of_pos hadj_pos
  have hα_sq_pos : 0 < α ^ 2 := sq_pos_of_pos hα
  have hγ : 0 < γ := hΦ.1
  have hδ : 0 < δ := hΦ.1.trans_le hΦ.2.1
  refine ⟨div_pos hγ hadj_sq_pos, div_pos hδ hα_sq_pos, fun f ↦ ⟨(hΦ.2.2 f).1, ?_, ?_⟩⟩
  · have hadj_le : ‖Θ.adjoint f‖ ^ 2 ≤ ‖Θ.adjoint‖ ^ 2 * ‖f‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (Θ.adjoint.le_opNorm f) 2
    calc γ / ‖Θ.adjoint‖ ^ 2 * ‖Θ.adjoint f‖ ^ 2
        ≤ γ / ‖Θ.adjoint‖ ^ 2 * (‖Θ.adjoint‖ ^ 2 * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hadj_le (div_nonneg hγ.le hadj_sq_pos.le)
      _ = γ * (‖Θ.adjoint‖ ^ 2 * ‖f‖ ^ 2 / ‖Θ.adjoint‖ ^ 2) := by ring
      _ = γ * ‖f‖ ^ 2 := by rw [mul_div_cancel_left₀ _ hadj_sq_pos.ne']
      _ ≤ ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2 := (hΦ.2.2 f).2.1
  · have hlow_sq : α ^ 2 * ‖f‖ ^ 2 ≤ ‖Θ f‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg hα.le (norm_nonneg f)) (hlow f) 2
    calc ∑' p, ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2
        ≤ δ * ‖f‖ ^ 2 := (hΦ.2.2 f).2.2
      _ = δ * (α ^ 2 * ‖f‖ ^ 2 / α ^ 2) := by rw [mul_div_cancel_left₀ _ hα_sq_pos.ne']
      _ = δ / α ^ 2 * (α ^ 2 * ‖f‖ ^ 2) := by ring
      _ ≤ δ / α ^ 2 * ‖Θ f‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlow_sq (div_nonneg hδ.le hα_sq_pos.le)

/-- Hyponormality necessity (`Section 3.A`): if `Ψ` is a matrix-valued `lam`-`(Θ, Θ^*)`-tight
frame, then `Θ` is hyponormal. -/
theorem IsMatrixThetaFrame.isHyponormal {G : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ}
    {ι : Type*}
    {Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    {Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {lam : ℝ}
    (h : IsMatrixThetaFrame μ Θ Ψ lam lam) : Θ.IsHyponormal := by
  rw [ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le]
  intro f
  have hsq : lam * ‖Θ.adjoint f‖ ^ 2 ≤ lam * ‖Θ f‖ ^ 2 := (h.2.2 f).2.1.trans (h.2.2 f).2.2
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (le_of_mul_le_mul_left hsq h.1)

/-- Hyponormality necessity (`Section 3.A`): if `Φ` generates a matrix-valued
`lam`-`(Θ, Θ^*)`-tight Gabor frame, then `Θ` is hyponormal. -/
theorem IsMatrixThetaTightGaborFrame.isHyponormal {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} {Λ : Subgroup G}
    {Λ' : Subgroup (PontryaginDual G)} {B : G ≃ₜ* G}
    {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {lam : ℝ}
    (h : IsMatrixThetaTightGaborFrame μ Λ Λ' B C Θ Φ lam) : Θ.IsHyponormal :=
  IsMatrixThetaFrame.isHyponormal h

end Section3ABasics

/-! ### Hyponormal Preservation and Existence (`Propositions 3.5–3.7`, `Theorem 3.8`) -/

section Section3APreservationAndExistence

/-- `Proposition 3.5`: In the scalar space `L²(G)`, if `{E_{Cm} T_{Bk} φ_l}` is a
Gabor frame with bounds `lam, μ₀` and `Θ` is hyponormal, then `{Θ E_{Cm} T_{Bk} φ_l}` is a
`(Θ, Θ^*)`-frame for `L²(G)` with bounds `lam` and `μ₀`. -/
theorem isThetaFrame_map_hyponormal_scalar {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G) (φ : ι₀ → Lp ℂ 2 μ)
    {lam μ₀ : ℝ}
    (hφ : InnerProductSpace.IsHilbertFrame ℂ
      (fun p : ι₀ × Λ × Λ' ↦ lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1)))
      lam μ₀)
    (Θ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (hΘ : Θ.IsHyponormal) :
    IsThetaFrame ℂ Θ
      (fun p : ι₀ × Λ × Λ' ↦ Θ (lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1))))
      lam μ₀ := by
  rw [InnerProductSpace.isHilbertFrame_iff] at hφ
  have hμ₀ : 0 < μ₀ := hφ.1.trans_le hφ.2.1
  rw [isThetaFrame_iff]
  refine ⟨hφ.1, hμ₀, fun f ↦ ?_⟩
  have hadj : ∀ p : ι₀ × Λ × Λ',
      ‖⟪Θ (lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1))), f⟫_ℂ‖ ^ 2 =
        ‖⟪lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1)),
          Θ.adjoint f⟫_ℂ‖ ^ 2 := fun p ↦ by rw [ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hadj]
  obtain ⟨hs, hlow, hup⟩ := hφ.2.2 (Θ.adjoint f)
  refine ⟨hs, hlow, hup.trans ?_⟩
  have hnorm_le : ‖Θ.adjoint f‖ ^ 2 ≤ ‖Θ f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le Θ).mp hΘ f) 2
  exact mul_le_mul_of_nonneg_left hnorm_le hμ₀.le

/-- `Remark 3.6`: Proposition 3.5 fails in `L²(G, ℂ^{n×n})` without matrix-inner-product
adjointability. For `Θ : [[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦ [[f₁₁, 0], [0, 0]]` on `Circle`, we have
`Θ^* = Θ` and `Θ` is hyponormal, yet `Θ` is not matrix-inner-product adjointable,
`Θ (E_{8m} T_k Φ_l) = 0` for the `10`-tight frame `torusAntidiagWindows`, and the image family
is not a `(Θ, Θ^*)`-frame for any bounds `a, b`. -/
theorem remark_3_6_non_adjointable_hyponormal_counterexample :
    let μ := TauCeti.haarProb Circle
    let E00 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let Θ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      leftMulCLM μ E00 ∘L rightMulCLM μ E00
    Θ.adjoint = Θ ∧ Θ.IsHyponormal ∧ ¬ IsMatrixInnerAdjointable Θ ∧
      (∀ p : Fin 2 × torusLattice8 × torusDualLattice8,
        Θ (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          torusAntidiagWindows p) = 0) ∧
      ¬ ∃ a b : ℝ, IsMatrixThetaFrame μ Θ
        (fun p : Fin 2 × torusLattice8 × torusDualLattice8 ↦
          Θ (matrixGaborAtom μ torusLattice8 torusDualLattice8
            (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
            torusAntidiagWindows p)) a b := by
  intro μ E00 Θ
  have hadj : Θ.adjoint = Θ := adjoint_sandwichMulCLM μ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00])
  have hhypo : Θ.IsHyponormal :=
    (ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le Θ).mpr fun f ↦ by rw [hadj]
  have hΘ_entry : ∀ (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ) (i j : Fin 2),
      entryLp (Θ f) i j = if i = 0 ∧ j = 0 then entryLp f 0 0 else 0 := fun f i j ↦ by
    ext1
    filter_upwards [coeFn_entryLp (Θ f) i j,
      coeFn_leftMulCLM E00 (rightMulCLM μ E00 f), coeFn_rightMulCLM E00 f,
      coeFn_entryLp f 0 0] with x h1 h2 h3 h4
    rw [h1]; change (leftMulCLM μ E00 (rightMulCLM μ E00 f)) x i j = _; rw [h2, h3]
    fin_cases i <;> fin_cases j
    · simp only [E00, Fin.zero_eta, Fin.isValue, and_self, ↓reduceIte, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, mul_one,
        one_mul]
      exact h4.symm
    · simp [E00, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [E00, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [E00, Matrix.mul_apply, Fin.sum_univ_two]
  have hΘ_eq_of_entry : ∀ (f g : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ),
      (∀ i j : Fin 2, (if i = 0 ∧ j = 0 then entryLp f 0 0 else 0) = entryLp g i j) →
        Θ f = g := fun f g hij ↦ by
    rw [← ofEntryLp_entryLp (Θ f), ← ofEntryLp_entryLp g]
    congr 1; exact Matrix.ext fun i j ↦ by simp only [Matrix.of_apply, hΘ_entry, hij i j]
  have hnot_adj : ¬ IsMatrixInnerAdjointable Θ := by
    intro h
    let f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ := ofEntryLp !![torusWindow1, 0; 0, 0]
    let g : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ := ofEntryLp !![0, 0; torusWindow1, 0]
    have hΘf : Θ f = f := hΘ_eq_of_entry f f fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [f]
    have hΘg : Θ g = 0 := hΘ_eq_of_entry g 0 fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [g]
    have heq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) (h f g)
    rw [hadj, hΘf, hΘg, matrixInner_zero_right] at heq
    simp only [matrixInner_apply, Fin.sum_univ_two, f, g, entryLp_ofEntryLp, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_right, add_zero,
      Matrix.zero_apply] at heq
    exact torusWindow1_ne_zero (inner_self_eq_zero.mp heq)
  have hvanish : ∀ p : Fin 2 × torusLattice8 × torusDualLattice8,
      Θ (matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        torusAntidiagWindows p) = 0 := fun ⟨l, k, m⟩ ↦
    hΘ_eq_of_entry _ 0 fun i j ↦ by
      have h00 : entryLp (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          torusAntidiagWindows (l, k, m)) 0 0 = 0 := by
        simp only [matrixGaborAtom_apply, entryLp_lcaModulate, entryLp_lcaTranslate]
        fin_cases l <;> simp [torusAntidiagWindows_zero, torusAntidiagWindows_one]
      rw [h00, entryLp_zero, ite_self]
  refine ⟨hadj, hhypo, hnot_adj, hvanish, ?_⟩
  rintro ⟨a, b, hfr⟩
  let f₀ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ := ofEntryLp !![torusWindow1, 0; 0, 0]
  have hΘf₀ : Θ.adjoint f₀ = f₀ := by
    rw [hadj]; exact hΘ_eq_of_entry f₀ f₀ fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [f₀]
  have hle := (hfr.2.2 f₀).2.1
  simp_rw [hvanish] at hle
  rw [hΘf₀] at hle
  simp only [matrixInner_zero_left, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero] at hle
  have hf₀_norm : ‖f₀‖ ^ 2 = ‖torusWindow1‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq_entryLp, Fin.sum_univ_two]; simp [f₀, Fin.sum_univ_two]
  rw [hf₀_norm] at hle
  nlinarith [hfr.1, torusWindow1_norm_sq_pos]

/-- General `Proposition 3.7`: if `Ψ` is a matrix-valued `(γ, δ)`-frame, `Θ` is hyponormal, and
`Θ` is matrix-inner-product adjointable, then `{Θ Ψ_p}` is a matrix-valued `(Θ, Θ^*)`-frame
with bounds `γ` and `δ`. -/
theorem IsMatrixFrame.map_hyponormal_of_adjointable {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {n : ℕ} {ι : Type*}
    {Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ : ℝ}
    (hΨ : IsMatrixFrame μ Ψ γ δ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ) :
    IsMatrixThetaFrame μ Θ (fun p ↦ Θ (Ψ p)) γ δ := by
  have hδ : 0 < δ := hΨ.1.trans_le hΨ.2.1
  refine ⟨hΨ.1, hδ, fun f ↦ ?_⟩
  have hadj : ∀ p : ι, ‖matrixInner (Θ (Ψ p)) f‖ ^ 2 = ‖matrixInner (Ψ p) (Θ.adjoint f)‖ ^ 2 :=
    fun p ↦ by rw [hΘ_adj (Ψ p) f]
  simp_rw [hadj]
  obtain ⟨hs, hlow, hup⟩ := hΨ.2.2 (Θ.adjoint f)
  refine ⟨hs, hlow, hup.trans ?_⟩
  have hnorm_le : ‖Θ.adjoint f‖ ^ 2 ≤ ‖Θ f‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      ((ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le Θ).mp hΘ_hypo f) 2
  exact mul_le_mul_of_nonneg_left hnorm_le hδ.le

/-- `Proposition 3.7`: if `{E_{Cm} T_{Bk} Φ_l}` is a matrix-valued `(γ, δ)`-Gabor
frame, `Θ` is hyponormal, and `Θ` is matrix-inner-product adjointable, then
`{Θ E_{Cm} T_{Bk} Φ_l}` is a matrix-valued `(Θ, Θ^*)`-frame with bounds `γ` and `δ`. -/
theorem IsMatrixGaborFrame.map_hyponormal_of_adjointable {G : Type*} [MeasurableSpace G]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} {Λ : Subgroup G}
    {Λ' : Subgroup (PontryaginDual G)} {B : G ≃ₜ* G}
    {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ : ℝ}
    (hΦ : IsMatrixGaborFrame μ Λ Λ' B C Φ γ δ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ) :
    IsMatrixThetaFrame μ Θ (fun p ↦ Θ (matrixGaborAtom μ Λ Λ' B C Φ p)) γ δ :=
  IsMatrixFrame.map_hyponormal_of_adjointable hΦ Θ hΘ_hypo hΘ_adj

/-- Corollary of `Proposition 3.7`: when `Θ` additionally commutes with translation and modulation,
`{E_{Cm} T_{Bk} (Θ Φ_l)}` is a matrix-valued `(Θ, Θ^*)`-Gabor frame with bounds `γ` and `δ`. -/
theorem IsMatrixGaborFrame.isMatrixThetaGaborFrame_map_of_comm {G : Type*} [MeasurableSpace G]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} {Λ : Subgroup G}
    {Λ' : Subgroup (PontryaginDual G)} {B : G ≃ₜ* G}
    {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ : ℝ}
    (hΦ : IsMatrixGaborFrame μ Λ Λ' B C Φ γ δ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ)
    (hT : ∀ (a : G) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ),
      Θ (lcaTranslate μ a f) = lcaTranslate μ a (Θ f))
    (hM : ∀ (η : PontryaginDual G) (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ),
      Θ (lcaModulate μ η f) = lcaModulate μ η (Θ f)) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ (fun l ↦ Θ (Φ l)) γ δ := by
  have hfr := hΦ.map_hyponormal_of_adjointable Θ hΘ_hypo hΘ_adj
  rw [isMatrixThetaGaborFrame_iff]
  have hatom : matrixGaborAtom μ Λ Λ' B C (fun l ↦ Θ (Φ l)) =
      fun p ↦ Θ (matrixGaborAtom μ Λ Λ' B C Φ p) := by
    funext p
    simp only [matrixGaborAtom_def, hM, hT]
  rwa [hatom]

/-- Specialization of `Proposition 3.7` to constant-matrix right multiplication `rightMulCLM μ A`:
when `rightMulCLM μ A` is hyponormal, `{E_{Cm} T_{Bk} (Φ_l A)}` is a matrix-valued
`(Θ, Θ^*)`-Gabor frame. -/
theorem IsMatrixGaborFrame.isMatrixThetaGaborFrame_rightMulCLM {G : Type*} [MeasurableSpace G]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G}
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*} {Λ : Subgroup G}
    {Λ' : Subgroup (PontryaginDual G)} {B : G ≃ₜ* G}
    {C : PontryaginDual G ≃ₜ* PontryaginDual G}
    {Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {γ δ : ℝ}
    (hΦ : IsMatrixGaborFrame μ Λ Λ' B C Φ γ δ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : (rightMulCLM μ A).IsHyponormal) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C (rightMulCLM μ A)
      (fun l ↦ rightMulCLM μ A (Φ l)) γ δ :=
  hΦ.isMatrixThetaGaborFrame_map_of_comm (rightMulCLM μ A) hA
    (isMatrixInnerAdjointable_rightMulCLM A)
    (rightMulCLM_lcaTranslate_comm μ A) (rightMulCLM_lcaModulate_comm μ A)

/-- First stage of `Theorem 3.8`: given a scalar Parseval Gabor frame
`{E_{Cm} T_{Bk} φ_l}` for `L²(G)` and `lam > 0`, the diagonal matrix windows
`Φ_l = diag(√lam φ_l, ..., √lam φ_l)` generate a `lam`-tight matrix-valued Gabor frame for
`L²(G, ℂ^{n×n})`. -/
theorem exists_matrixTightGaborFrame_of_parseval {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] (n : ℕ) {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G)
    (C : PontryaginDual G ≃ₜ* PontryaginDual G) (φ : ι₀ → Lp ℂ 2 μ)
    (hφ : InnerProductSpace.IsParsevalFrame ℂ
      (fun p : ι₀ × Λ × Λ' ↦ lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1))))
    {lam : ℝ} (hlam : 0 < lam) :
    let Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
      fun l ↦ ofEntryLp (Matrix.diagonal fun _ : Fin n ↦ (Real.sqrt lam : ℂ) • φ l)
    IsMatrixTightFrame μ (matrixGaborAtom μ Λ Λ' B C Φ) lam := by
  intro Φ
  rw [InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isHilbertFrame_iff] at hφ
  rw [isMatrixTightFrame_iff, isMatrixFrame_iff]
  refine ⟨hlam, le_rfl, fun f ↦ ?_⟩
  let ψ : ι₀ × Λ × Λ' → Lp ℂ 2 μ :=
    fun p ↦ lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1))
  have hatom_entry : ∀ (p : ι₀ × Λ × Λ') (i j : Fin n),
      entryLp (matrixGaborAtom μ Λ Λ' B C Φ p) i j =
        if i = j then (Real.sqrt lam : ℂ) • ψ p else 0 := fun ⟨l, k, m⟩ i j ↦ by
    simp only [matrixGaborAtom_apply, entryLp_lcaModulate, entryLp_lcaTranslate, Φ,
      entryLp_ofEntryLp, Matrix.diagonal_apply, ψ]
    split_ifs with hij
    · rw [map_smul, map_smul]
    · simp
  have hatom_sq : ∀ p : ι₀ × Λ × Λ',
      ‖matrixInner (matrixGaborAtom μ Λ Λ' B C Φ p) f‖ ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, lam * ‖⟪ψ p, entryLp f k i⟫_ℂ‖ ^ 2 := fun p ↦ by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.normSq_eq_norm_sq, matrixInner_apply]
    simp_rw [hatom_entry]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp only [↓reduceIte, inner_smul_right, norm_mul, mul_pow]
    have hsqrt : ‖(Real.sqrt lam : ℂ)‖ ^ 2 = lam := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg lam), Real.sq_sqrt hlam.le]
    rw [hsqrt, norm_inner_symm]
  simp_rw [hatom_sq]
  have hsum_ik : ∀ i k : Fin n,
      Summable (fun p : ι₀ × Λ × Λ' ↦ lam * ‖⟪ψ p, entryLp f k i⟫_ℂ‖ ^ 2) := fun i k ↦
    (hφ.2.2 (entryLp f k i)).1.mul_left lam
  have htsum_ik : ∀ i k : Fin n,
      (∑' p : ι₀ × Λ × Λ', lam * ‖⟪ψ p, entryLp f k i⟫_ℂ‖ ^ 2) = lam * ‖entryLp f k i‖ ^ 2 :=
    fun i k ↦ by
      rw [tsum_mul_left]
      have h1 := (hφ.2.2 (entryLp f k i)).2.1
      have h2 := (hφ.2.2 (entryLp f k i)).2.2
      simp only [one_mul] at h1 h2
      rw [le_antisymm h2 h1]
  have hsum_all : Summable (fun p : ι₀ × Λ × Λ' ↦
      ∑ i : Fin n, ∑ k : Fin n, lam * ‖⟪ψ p, entryLp f k i⟫_ℂ‖ ^ 2) :=
    summable_sum fun i _ ↦ summable_sum fun k _ ↦ hsum_ik i k
  have heq_all : (∑' p : ι₀ × Λ × Λ',
      ∑ i : Fin n, ∑ k : Fin n, lam * ‖⟪ψ p, entryLp f k i⟫_ℂ‖ ^ 2) = lam * ‖f‖ ^ 2 := by
    rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun k _ ↦ hsum_ik i k]
    simp_rw [Summable.tsum_finsetSum fun k _ ↦ hsum_ik _ k, htsum_ik, ← Finset.mul_sum]
    rw [norm_sq_eq_sum_norm_sq_entryLp f, Finset.sum_comm]
  exact ⟨hsum_all, heq_all.ge, heq_all.le⟩

/-- `Theorem 3.8`: given a scalar Parseval Gabor frame for `L²(G)`, for any
hyponormal matrix-inner-product adjointable operator `Θ` on `L²(G, ℂ^{n×n})` and any `lam > 0`,
there exists a matrix-valued `lam`-`(Θ, Θ^*)`-tight frame for `L²(G, ℂ^{n×n})`. -/
theorem exists_matrixThetaTightGaborFrame_of_parseval {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] (n : ℕ) {ι₀ : Type*} (Λ : Subgroup G)
    (Λ' : Subgroup (PontryaginDual G)) (B : G ≃ₜ* G)
    (C : PontryaginDual G ≃ₜ* PontryaginDual G) (φ : ι₀ → Lp ℂ 2 μ)
    (hφ : InnerProductSpace.IsParsevalFrame ℂ
      (fun p : ι₀ × Λ × Λ' ↦ lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (φ p.1))))
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ)
    {lam : ℝ} (hlam : 0 < lam) :
    let Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
      fun l ↦ ofEntryLp (Matrix.diagonal fun _ : Fin n ↦ (Real.sqrt lam : ℂ) • φ l)
    IsMatrixThetaFrame μ Θ (fun p ↦ Θ (matrixGaborAtom μ Λ Λ' B C Φ p)) lam lam :=
  IsMatrixGaborFrame.map_hyponormal_of_adjointable
    (exists_matrixTightGaborFrame_of_parseval μ n Λ Λ' B C φ hφ hlam) Θ hΘ_hypo hΘ_adj

/-- Normalized torus window `(1 / √8) • torusWindow1` generates a scalar Parseval Gabor frame
for `L²(Circle)`. -/
theorem isParsevalFrame_torusWindow1_scaled :
    InnerProductSpace.IsParsevalFrame ℂ
      (fun p : Unit × torusLattice8 × torusDualLattice8 ↦
        lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1
            ((fun _ : Unit ↦ (1 / (Real.sqrt 8 : ℂ)) • torusWindow1) p.1))) := by
  rw [InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun f ↦ ?_⟩
  have h1 := (InnerProductSpace.isHilbertFrame_iff.mp
    (InnerProductSpace.isTightFrame_iff.mp isTightFrame_torusWindow1)).2.2 f
  have hterm : ∀ p : Unit × torusLattice8 × torusDualLattice8,
      ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
          (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1
            ((1 / (Real.sqrt 8 : ℂ)) • torusWindow1)), f⟫_ℂ‖ ^ 2 =
        (1 / 8 : ℝ) *
          ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
              (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 torusWindow1), f⟫_ℂ‖ ^ 2 := fun p ↦ by
    rw [map_smul, map_smul, inner_smul_left, norm_mul, mul_pow]
    have hnorm : ‖starRingEnd ℂ (1 / (Real.sqrt 8 : ℂ))‖ ^ 2 = (1 / 8 : ℝ) := by
      rw [RCLike.norm_conj, one_div, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 8), inv_pow, Real.sq_sqrt (by positivity)]
      norm_num
    rw [hnorm]
  simp_rw [hterm]
  let e : (torusLattice8 × torusDualLattice8) ≃ (Unit × torusLattice8 × torusDualLattice8) :=
    (Equiv.punitProd _).symm
  have hs : Summable (fun q : torusLattice8 × torusDualLattice8 ↦
      (1 / 8 : ℝ) * ‖⟪lcaModulate (TauCeti.haarProb Circle) q.2.1
        (lcaTranslate (TauCeti.haarProb Circle) q.1.1 torusWindow1), f⟫_ℂ‖ ^ 2) :=
    h1.1.mul_left (1 / 8)
  have heq_tsum : (∑' p : Unit × torusLattice8 × torusDualLattice8,
      (1 / 8 : ℝ) * ‖⟪lcaModulate (TauCeti.haarProb Circle) p.2.2.1
        (lcaTranslate (TauCeti.haarProb Circle) p.2.1.1 torusWindow1), f⟫_ℂ‖ ^ 2) =
      (1 / 8 : ℝ) * ∑' q : torusLattice8 × torusDualLattice8,
        ‖⟪lcaModulate (TauCeti.haarProb Circle) q.2.1
          (lcaTranslate (TauCeti.haarProb Circle) q.1.1 torusWindow1), f⟫_ℂ‖ ^ 2 := by
    rw [← e.tsum_eq, tsum_mul_left]; rfl
  refine ⟨e.summable_iff.mp hs, ?_, ?_⟩
  · rw [heq_tsum]; linarith [h1.2.1]
  · rw [heq_tsum]; linarith [h1.2.2]

/-- Unconditional instantiation of `Theorem 3.8` on `Circle`: for every `n : ℕ`, every hyponormal
matrix-inner-product adjointable operator `Θ` on `L²(Circle, ℂ^{n×n})`, and every `lam > 0`,
there exists a matrix-valued `lam`-`(Θ, Θ^*)`-tight frame for `L²(Circle, ℂ^{n×n})`. -/
theorem exists_matrixThetaTightGaborFrame_circle (n : ℕ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 (TauCeti.haarProb Circle) →L[ℂ]
      Lp (Matrix (Fin n) (Fin n) ℂ) 2 (TauCeti.haarProb Circle))
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ (ι₀ : Type) (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 (TauCeti.haarProb Circle)),
      IsMatrixThetaFrame (TauCeti.haarProb Circle) Θ
        (fun p ↦ Θ (matrixGaborAtom (TauCeti.haarProb Circle) torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          Φ p)) lam lam :=
  ⟨Unit, _, exists_matrixThetaTightGaborFrame_of_parseval (TauCeti.haarProb Circle) n
    torusLattice8 torusDualLattice8 (ContinuousMulEquiv.refl Circle)
    (ContinuousMulEquiv.refl (PontryaginDual Circle))
    (fun _ : Unit ↦ (1 / (Real.sqrt 8 : ℂ)) • torusWindow1)
    isParsevalFrame_torusWindow1_scaled Θ hΘ_hypo hΘ_adj hlam⟩

/-- Unconditional form of `Theorem 3.8` for an arbitrary measure space `(G, μ)`:
using any Hilbert basis of `Lp ℂ 2 μ` (available in the same universe via
`TauCeti.exists_hilbertBasis_of_small`), for every `n : ℕ`, every hyponormal matrix-inner-product
adjointable operator `Θ` on `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`, and every `lam > 0`, there
exists a matrix-valued `lam`-`(Θ, Θ^*)`-tight frame for `Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
theorem exists_matrixThetaTightFrame_of_hilbertBasis {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (n : ℕ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ)
    {lam : ℝ} (hlam : 0 < lam)
    {ι : Type*} (b : HilbertBasis ι ℂ (Lp ℂ 2 μ)) :
    let Φ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
      fun p ↦ ofEntryLp (Matrix.diagonal fun _ : Fin n ↦ (Real.sqrt lam : ℂ) • b p)
    IsMatrixThetaFrame μ Θ (fun p ↦ Θ (Φ p)) lam lam := by
  intro Φ
  have hb := b.isParsevalFrame
  rw [InnerProductSpace.isParsevalFrame_iff, InnerProductSpace.isHilbertFrame_iff] at hb
  have htight : IsMatrixTightFrame μ Φ lam := by
    rw [isMatrixTightFrame_iff, isMatrixFrame_iff]
    refine ⟨hlam, le_rfl, fun f ↦ ?_⟩
    have hatom_sq : ∀ p : ι, ‖matrixInner (Φ p) f‖ ^ 2 =
        ∑ i : Fin n, ∑ k : Fin n, lam * ‖⟪b p, entryLp f k i⟫_ℂ‖ ^ 2 := fun p ↦ by
      rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.normSq_eq_norm_sq, matrixInner_apply]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Φ, Ne.symm hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
      simp only [Φ, entryLp_ofEntryLp, Matrix.diagonal_apply, ↓reduceIte, inner_smul_right,
        norm_mul, mul_pow]
      have hsqrt : ‖(Real.sqrt lam : ℂ)‖ ^ 2 = lam := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg lam), Real.sq_sqrt hlam.le]
      rw [hsqrt, norm_inner_symm]
    simp_rw [hatom_sq]
    have hsum_ik : ∀ i k : Fin n, Summable (fun p : ι ↦ lam * ‖⟪b p, entryLp f k i⟫_ℂ‖ ^ 2) :=
      fun i k ↦ (hb.2.2 (entryLp f k i)).1.mul_left lam
    have htsum_ik : ∀ i k : Fin n,
        (∑' p : ι, lam * ‖⟪b p, entryLp f k i⟫_ℂ‖ ^ 2) = lam * ‖entryLp f k i‖ ^ 2 := fun i k ↦ by
      rw [tsum_mul_left]
      have h1 := (hb.2.2 (entryLp f k i)).2.1
      have h2 := (hb.2.2 (entryLp f k i)).2.2
      simp only [one_mul] at h1 h2
      rw [le_antisymm h2 h1]
    have hsum_all : Summable (fun p : ι ↦
        ∑ i : Fin n, ∑ k : Fin n, lam * ‖⟪b p, entryLp f k i⟫_ℂ‖ ^ 2) :=
      summable_sum fun i _ ↦ summable_sum fun k _ ↦ hsum_ik i k
    have heq_all : (∑' p : ι,
        ∑ i : Fin n, ∑ k : Fin n, lam * ‖⟪b p, entryLp f k i⟫_ℂ‖ ^ 2) = lam * ‖f‖ ^ 2 := by
      rw [Summable.tsum_finsetSum fun i _ ↦ summable_sum fun k _ ↦ hsum_ik i k]
      simp_rw [Summable.tsum_finsetSum fun k _ ↦ hsum_ik _ k, htsum_ik, ← Finset.mul_sum]
      rw [norm_sq_eq_sum_norm_sq_entryLp f, Finset.sum_comm]
    exact ⟨hsum_all, heq_all.ge, heq_all.le⟩
  exact IsMatrixFrame.map_hyponormal_of_adjointable htight Θ hΘ_hypo hΘ_adj

/-- Unconditional existence form of `Theorem 3.8`: for any measure space
`(G, μ)`, `n : ℕ`, hyponormal matrix-inner-product adjointable operator `Θ`, and `lam > 0`,
there exists an indexed family forming a matrix-valued `lam`-`(Θ, Θ^*)`-tight frame for
`Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
theorem exists_matrixThetaTightFrame.{u} {G : Type u} [MeasurableSpace G]
    (μ : Measure G) (n : ℕ)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (hΘ_hypo : Θ.IsHyponormal) (hΘ_adj : IsMatrixInnerAdjointable Θ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (ι : Type u) (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ),
      IsMatrixThetaFrame μ Θ Ψ lam lam := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 μ)
  exact ⟨w, _, exists_matrixThetaTightFrame_of_hilbertBasis μ n Θ hΘ_hypo hΘ_adj hlam b⟩

end Section3APreservationAndExistence

/-! ### Example 3.9 and Remark 3.10 -/

section Section3AExamplesAndRemarks

/-- Local Borel measurable space instance on `Multiplicative ℝ`. -/
local instance instMeasurableSpaceMultiplicativeReal :
    MeasurableSpace (Multiplicative ℝ) :=
  borel (Multiplicative ℝ)

/-- Local Borel space instance on `Multiplicative ℝ`. -/
local instance instBorelSpaceMultiplicativeReal :
    BorelSpace (Multiplicative ℝ) :=
  ⟨rfl⟩

/-- Haar measure on `Multiplicative ℝ` obtained by pushing forward Lebesgue measure on `ℝ`. -/
def realHaarMeasure : Measure (Multiplicative ℝ) :=
  Measure.map (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) (volume : Measure ℝ)

/-- Right-invariance of `realHaarMeasure`. -/
instance instIsMulRightInvariantRealHaarMeasure : realHaarMeasure.IsMulRightInvariant where
  map_mul_right_eq_self a := by
    dsimp only [realHaarMeasure]
    have hmul : Measurable (fun x : Multiplicative ℝ ↦ x * a) :=
      (Homeomorph.mulRight a).continuous.measurable
    have hof : Measurable (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) :=
      continuous_ofAdd.measurable
    rw [Measure.map_map hmul hof]
    have hcomp : ((fun x : Multiplicative ℝ ↦ x * a) ∘
        (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)) =
        (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) ∘
          (fun t : ℝ ↦ t + Multiplicative.toAdd a) := by
      ext t; rfl
    rw [hcomp, ← Measure.map_map hof (measurable_add_const _), map_add_right_eq_self]

/-- Integer lattice `Λ = {ofAdd(k) : k ∈ ℤ}` inside `Multiplicative ℝ`. -/
def realIntLattice : Subgroup (Multiplicative ℝ) :=
  Subgroup.zpowers (Multiplicative.ofAdd (1 : ℝ))

theorem mem_realIntLattice_iff (x : Multiplicative ℝ) :
    x ∈ realIntLattice ↔ ∃ k : ℤ, Multiplicative.ofAdd (k : ℝ) = x := by
  simp only [realIntLattice, Subgroup.mem_zpowers_iff, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]

/-- Integer dual lattice `Λ' = {realMulEquiv(ofAdd(m)) : m ∈ ℤ}` inside
`PontryaginDual (Multiplicative ℝ)`. -/
def realDualIntLattice : Subgroup (PontryaginDual (Multiplicative ℝ)) :=
  realIntLattice.map PontryaginDual.realMulEquiv.toMonoidHom

theorem mem_realDualIntLattice_iff (χ : PontryaginDual (Multiplicative ℝ)) :
    χ ∈ realDualIntLattice ↔
      ∃ m : ℤ, PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)) = χ := by
  simp only [realDualIntLattice, Subgroup.mem_map, mem_realIntLattice_iff]
  constructor
  · rintro ⟨x, ⟨m, rfl⟩, rfl⟩; exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩; exact ⟨Multiplicative.ofAdd (m : ℝ), ⟨m, rfl⟩, rfl⟩

theorem measurableSet_ofAdd_Ico :
    MeasurableSet ((Multiplicative.ofAdd : ℝ → Multiplicative ℝ) '' Set.Ico (0 : ℝ) 1) := by
  have heq : ((Multiplicative.ofAdd : ℝ → Multiplicative ℝ) '' Set.Ico (0 : ℝ) 1) =
      (Multiplicative.toAdd : Multiplicative ℝ → ℝ) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext x; simp
  rw [heq]
  exact measurableSet_Ico.preimage (continuous_toAdd (X := ℝ)).measurable

theorem realHaarMeasure_ofAdd_Ico_lt_top :
    realHaarMeasure ((Multiplicative.ofAdd : ℝ → Multiplicative ℝ) '' Set.Ico (0 : ℝ) 1) < ∞ := by
  rw [realHaarMeasure, Measure.map_apply (continuous_ofAdd (X := ℝ)).measurable
      measurableSet_ofAdd_Ico,
    Set.preimage_image_eq _ Multiplicative.ofAdd.injective, Real.volume_Ico]
  norm_num

/-- Characteristic window `φ = χ_{[0, 1)} ∈ L²(Multiplicative ℝ)` (`Example 3.9`). -/
def realIndicatorWindow : Lp ℂ 2 realHaarMeasure :=
  indicatorConstLp 2 measurableSet_ofAdd_Ico realHaarMeasure_ofAdd_Ico_lt_top.ne (1 : ℂ)

private lemma mpOfAdd :
    MeasurePreserving (Multiplicative.ofAdd : ℝ → Multiplicative ℝ)
      (volume : Measure ℝ) realHaarMeasure :=
  ⟨(continuous_ofAdd (X := ℝ)).measurable, rfl⟩

private lemma mpToAdd :
    MeasurePreserving (Multiplicative.toAdd : Multiplicative ℝ → ℝ)
      realHaarMeasure (volume : Measure ℝ) :=
  ⟨(continuous_toAdd (X := ℝ)).measurable, by
    dsimp only [realHaarMeasure]
    rw [Measure.map_map (continuous_toAdd (X := ℝ)).measurable
      (continuous_ofAdd (X := ℝ)).measurable]
    exact Measure.map_id⟩

private def realToAddEquiv :
    Lp ℂ 2 realHaarMeasure ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ mpOfAdd mpToAdd
    (Eventually.of_forall fun _ ↦ rfl)

private lemma coeFn_realToAddEquiv (g : Lp ℂ 2 realHaarMeasure) :
    realToAddEquiv g =ᵐ[volume] fun t : ℝ ↦ g (Multiplicative.ofAdd t) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ mpOfAdd mpToAdd
    (Eventually.of_forall fun _ ↦ rfl) g

private lemma realToAddEquiv_atom (k m : ℤ) :
    realToAddEquiv
      (lcaModulate realHaarMeasure
        (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
        (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ))
          realIndicatorWindow)) =ᵐ[volume]
      fun t : ℝ ↦
        if t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) then
          (AddCircle.toCircle (((m : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) : ℂ)
        else 0 := by
  filter_upwards [coeFn_realToAddEquiv _,
    mpOfAdd.quasiMeasurePreserving.ae_eq_comp
      (coeFn_lcaModulate realHaarMeasure
        (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
        (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ)) realIndicatorWindow)),
    ((measurePreserving_mul_right realHaarMeasure
      (Multiplicative.ofAdd (k : ℝ))⁻¹).comp mpOfAdd).quasiMeasurePreserving.ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (μ := realHaarMeasure)
        (hs := measurableSet_ofAdd_Ico) (hμs := realHaarMeasure_ofAdd_Ico_lt_top.ne)
        (c := (1 : ℂ))),
    mpOfAdd.quasiMeasurePreserving.ae_eq_comp
      (coeFn_lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ))
        realIndicatorWindow)] with t h1 h2 h3 h4
  have h2' : lcaModulate realHaarMeasure
      (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
      (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ)) realIndicatorWindow)
      (Multiplicative.ofAdd t) =
      ((PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ))
        (Multiplicative.ofAdd t) : Circle) : ℂ) •
        lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ)) realIndicatorWindow
          (Multiplicative.ofAdd t) := h2
  have h4' : lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ)) realIndicatorWindow
      (Multiplicative.ofAdd t) =
      realIndicatorWindow (Multiplicative.ofAdd t * (Multiplicative.ofAdd (k : ℝ))⁻¹) := h4
  have h3' : realIndicatorWindow (Multiplicative.ofAdd t * (Multiplicative.ofAdd (k : ℝ))⁻¹) =
      ((Multiplicative.ofAdd : ℝ → Multiplicative ℝ) '' Set.Ico (0 : ℝ) 1).indicator
        (fun _ ↦ (1 : ℂ)) (Multiplicative.ofAdd t * (Multiplicative.ofAdd (k : ℝ))⁻¹) := h3
  rw [h1, h2', h4', h3']
  simp only [PontryaginDual.realMulEquiv_apply, toAdd_ofAdd, smul_eq_mul]
  have hmem : (Multiplicative.ofAdd t * (Multiplicative.ofAdd (k : ℝ))⁻¹ ∈
      (Multiplicative.ofAdd : ℝ → Multiplicative ℝ) '' Set.Ico (0 : ℝ) 1) ↔
      t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) := by
    rw [← ofAdd_neg, ← ofAdd_add, Multiplicative.ofAdd.injective.mem_set_image, Set.mem_Ico,
      Set.mem_Ico]
    constructor <;> intro ⟨hlo, hhi⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases ht : t ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1)
  · simp only [Set.indicator, hmem.mpr ht, ht, ↓reduceIte, mul_one]
  · simp only [Set.indicator, mt hmem.mp ht, ht, ↓reduceIte, mul_zero]

private lemma parseval_slice_Ico_coeff (g : Lp ℂ 2 (volume : Measure ℝ)) (k m : ℤ)
    (gk : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))))
    (hgk : gk =ᵐ[AddCircle.haarAddCircle]
      fun θ : AddCircle (1 : ℝ) ↦ g (AddCircle.equivIco (1 : ℝ) (k : ℝ) θ : ℝ)) :
    fourierCoeff gk m =
      ⟪realToAddEquiv
          (lcaModulate realHaarMeasure
            (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
            (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ))
              realIndicatorWindow)),
        g⟫_ℂ := by
  let φk : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (AddCircle.equivIco (1 : ℝ) (k : ℝ) θ : ℝ)
  have hhaar1 : (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hemb : MeasurableEmbedding φk :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).comp
      (AddCircle.measurableEquivIco (1 : ℝ) (k : ℝ)).measurableEmbedding
  have hmp : MeasurePreserving φk (AddCircle.haarAddCircle (T := (1 : ℝ)))
      (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by
    refine ⟨hemb.measurable, ?_⟩
    rw [hhaar1]; exact AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) (k : ℝ)
  change (∫ θ : AddCircle (1 : ℝ), fourier (-m) θ * gk θ ∂AddCircle.haarAddCircle) = _
  rw [MeasureTheory.L2.inner_def]
  let g' : ℝ → ℂ := fun x : ℝ ↦
    starRingEnd ℂ (AddCircle.toCircle (((m : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) : ℂ) * g x
  have h1 : (fun θ : AddCircle (1 : ℝ) ↦ fourier (-m) θ * gk θ) =ᵐ[AddCircle.haarAddCircle]
      fun θ : AddCircle (1 : ℝ) ↦ g' (φk θ) := by
    filter_upwards [hgk] with θ hθ
    have hθ_coe : ((φk θ : ℝ) : AddCircle (1 : ℝ)) = θ :=
      AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (k : ℝ)) (y := θ)
    have hcoe : (m • θ : AddCircle (1 : ℝ)) = (((m : ℝ) * φk θ : ℝ) : AddCircle (1 : ℝ)) := by
      have hm1 : (m • θ : AddCircle (1 : ℝ)) = m • ((φk θ : ℝ) : AddCircle (1 : ℝ)) := by
        rw [hθ_coe]
      rw [hm1, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    have hθ' : gk θ = g (φk θ) := hθ
    rw [hθ', fourier_neg, fourier_apply, hcoe]
  have h2 : (∫ x : ℝ, (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator g' x) =
      ∫ x : ℝ,
        ⟪realToAddEquiv
            (lcaModulate realHaarMeasure
              (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
              (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ))
                realIndicatorWindow)) x,
          g x⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [realToAddEquiv_atom k m] with x hx
    rw [hx, RCLike.inner_apply']
    by_cases hxk : x ∈ Set.Ico (k : ℝ) ((k : ℝ) + 1) <;>
      simp only [Set.indicator, hxk, ↓reduceIte, g', map_zero, zero_mul]
  calc ∫ θ : AddCircle (1 : ℝ), fourier (-m) θ * gk θ ∂AddCircle.haarAddCircle
      = ∫ θ : AddCircle (1 : ℝ), g' (φk θ) ∂AddCircle.haarAddCircle := integral_congr_ae h1
    _ = ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), g' x := hmp.integral_comp hemb g'
    _ = ∫ x : ℝ, (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator g' x :=
        (integral_indicator measurableSet_Ico).symm
    _ = ∫ x : ℝ,
          ⟪realToAddEquiv
              (lcaModulate realHaarMeasure
                (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
                (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ))
                  realIndicatorWindow)) x,
            g x⟫_ℂ := h2

private lemma parseval_slice_Ico (g : Lp ℂ 2 (volume : Measure ℝ)) (k : ℤ) :
    HasSum (fun m : ℤ ↦
      ‖⟪realToAddEquiv
          (lcaModulate realHaarMeasure
            (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (m : ℝ)))
            (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (k : ℝ))
              realIndicatorWindow)),
        g⟫_ℂ‖ ^ 2)
      (∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let φk : AddCircle (1 : ℝ) → ℝ := fun θ ↦ (AddCircle.equivIco (1 : ℝ) (k : ℝ) θ : ℝ)
  have hhaar1 : (AddCircle.haarAddCircle (T := (1 : ℝ))) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hemb : MeasurableEmbedding φk :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ico).comp
      (AddCircle.measurableEquivIco (1 : ℝ) (k : ℝ)).measurableEmbedding
  have hmp : MeasurePreserving φk (AddCircle.haarAddCircle (T := (1 : ℝ)))
      (volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) := by
    refine ⟨hemb.measurable, ?_⟩
    rw [hhaar1]; exact AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) (k : ℝ)
  have hmemLp : MemLp (fun θ : AddCircle (1 : ℝ) ↦ g (φk θ)) 2
      (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    (Lp.memLp g).restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1)) |>.comp_measurePreserving hmp
  obtain ⟨gk, hgk⟩ : ∃ gk : Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))),
      gk =ᵐ[AddCircle.haarAddCircle] fun θ ↦ g (φk θ) :=
    ⟨hmemLp.toLp _, hmemLp.coeFn_toLp⟩
  have hnorm_gk : (∫ θ : AddCircle (1 : ℝ), ‖gk θ‖ ^ 2 ∂AddCircle.haarAddCircle) =
      ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2 := by
    have h1 : (fun θ : AddCircle (1 : ℝ) ↦ ‖gk θ‖ ^ 2) =ᵐ[AddCircle.haarAddCircle]
        fun θ : AddCircle (1 : ℝ) ↦ ‖g (φk θ)‖ ^ 2 := by
      filter_upwards [hgk] with θ hθ; rw [hθ]
    calc ∫ θ : AddCircle (1 : ℝ), ‖gk θ‖ ^ 2 ∂AddCircle.haarAddCircle
        = ∫ θ : AddCircle (1 : ℝ), ‖g (φk θ)‖ ^ 2 ∂AddCircle.haarAddCircle := integral_congr_ae h1
      _ = ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2 :=
          hmp.integral_comp hemb (fun x : ℝ ↦ ‖g x‖ ^ 2)
  have hp := hasSum_sq_fourierCoeff gk
  simp_rw [fun m ↦ parseval_slice_Ico_coeff g k m gk hgk] at hp
  rwa [hnorm_gk] at hp

private lemma hasSum_integral_Ico_norm_sq (g : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k : ℤ ↦ ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2) (‖g‖ ^ 2) := by
  have hint : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) volume := by
    simpa using (Lp.memLp g).integrable_norm_rpow (by norm_num) (by norm_num)
  have huniv : (⋃ k : ℤ, Set.Ico (k : ℝ) ((k : ℝ) + 1)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_univ, iff_true]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Disjoint on fun k : ℤ ↦ Set.Ico (k : ℝ) ((k : ℝ) + 1)) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    have hk₁ : k₁ < k₂ + 1 := by
      exact_mod_cast (show (k₁ : ℝ) < (k₂ + 1 : ℤ) by push_cast; linarith [hx₁.1, hx₂.2])
    have hk₂ : k₂ < k₁ + 1 := by
      exact_mod_cast (show (k₂ : ℝ) < (k₁ + 1 : ℤ) by push_cast; linarith [hx₂.1, hx₁.2])
    omega
  have hs := hasSum_integral_iUnion (fun _ : ℤ ↦ measurableSet_Ico) hdisj
    (by rw [huniv]; exact hint.integrableOn)
  rw [huniv, setIntegral_univ] at hs
  have hnorm : (∫ x : ℝ, ‖g x‖ ^ 2) = ‖g‖ ^ 2 := by
    apply Complex.ofReal_injective
    have hL : ((∫ x : ℝ, ‖g x‖ ^ 2 : ℝ) : ℂ) = ∫ x : ℝ, ⟪g x, g x⟫_ℂ := by
      have hof : ∀ r : ℝ, (r : ℂ) = RCLike.ofReal r := fun _ ↦ rfl
      rw [hof, ← integral_ofReal]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [hL, ← MeasureTheory.L2.inner_def, inner_self_eq_norm_sq_to_K]; norm_cast
  rwa [hnorm] at hs

private def intOfRealIntLattice (x : realIntLattice) : ℤ :=
  ((mem_realIntLattice_iff x.1).mp x.2).choose

private lemma ofAdd_intOfRealIntLattice (x : realIntLattice) :
    Multiplicative.ofAdd (intOfRealIntLattice x : ℝ) = x.1 :=
  ((mem_realIntLattice_iff x.1).mp x.2).choose_spec

private def intOfRealDualIntLattice (χ : realDualIntLattice) : ℤ :=
  ((mem_realDualIntLattice_iff χ.1).mp χ.2).choose

private lemma realMulEquiv_intOfRealDualIntLattice (χ : realDualIntLattice) :
    PontryaginDual.realMulEquiv (Multiplicative.ofAdd (intOfRealDualIntLattice χ : ℝ)) = χ.1 :=
  ((mem_realDualIntLattice_iff χ.1).mp χ.2).choose_spec

/-- `{E_m T_k χ_{[0, 1)}}_{k ∈ ℤ, m ∈ ℤ}` is a Parseval Gabor frame for `L²(Multiplicative ℝ)`
(`Example 3.9`). -/
theorem isParsevalFrame_realIndicatorWindow :
    InnerProductSpace.IsParsevalFrame ℂ
      (fun p : Unit × realIntLattice × realDualIntLattice ↦
        lcaModulate realHaarMeasure p.2.2.1
          (lcaTranslate realHaarMeasure p.2.1.1
            ((fun _ : Unit ↦ realIndicatorWindow) p.1))) := by
  let eIdx : (ℤ × ℤ) ≃ (Unit × realIntLattice × realDualIntLattice) :=
    { toFun := fun q ↦
        ((),
          ⟨Multiplicative.ofAdd (q.1 : ℝ), (mem_realIntLattice_iff _).mpr ⟨q.1, rfl⟩⟩,
          ⟨PontryaginDual.realMulEquiv (Multiplicative.ofAdd (q.2 : ℝ)),
            (mem_realDualIntLattice_iff _).mpr ⟨q.2, rfl⟩⟩)
      invFun := fun p ↦ (intOfRealIntLattice p.2.1, intOfRealDualIntLattice p.2.2)
      left_inv := fun q ↦ by
        ext
        · exact Int.cast_injective (Multiplicative.ofAdd.injective (ofAdd_intOfRealIntLattice _))
        · exact Int.cast_injective (Multiplicative.ofAdd.injective
            (PontryaginDual.realMulEquiv.injective (realMulEquiv_intOfRealDualIntLattice _)))
      right_inv := fun ⟨⟨⟩, x, χ⟩ ↦
        Prod.ext rfl (Prod.ext (Subtype.ext (ofAdd_intOfRealIntLattice x))
          (Subtype.ext (realMulEquiv_intOfRealDualIntLattice χ))) }
  rw [InnerProductSpace.isParsevalFrame_iff,
    ← InnerProductSpace.isHilbertFrame_comp_equiv_iff (𝕜 := ℂ) eIdx,
    ← InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff realToAddEquiv,
    InnerProductSpace.isHilbertFrame_iff]
  refine ⟨zero_lt_one, le_rfl, fun g ↦ ?_⟩
  let s : ℤ × ℤ → ℝ := fun q ↦
    ‖⟪realToAddEquiv
        (lcaModulate realHaarMeasure
          (PontryaginDual.realMulEquiv (Multiplicative.ofAdd (q.2 : ℝ)))
          (lcaTranslate realHaarMeasure (Multiplicative.ofAdd (q.1 : ℝ)) realIndicatorWindow)),
      g⟫_ℂ‖ ^ 2
  have hslice : ∀ k : ℤ, HasSum (fun m : ℤ ↦ s (k, m))
      (∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2) := parseval_slice_Ico g
  have houter := hasSum_integral_Ico_norm_sq g
  have hsumm : Summable s := by
    refine (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨fun k ↦ (hslice k).summable, ?_⟩
    have heq : (fun k : ℤ ↦ ∑' m : ℤ, s (k, m)) =
        fun k : ℤ ↦ ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2 :=
      funext fun k ↦ (hslice k).tsum_eq
    rw [heq]; exact houter.summable
  have htsum : (∑' q : ℤ × ℤ, s q) = 1 * ‖g‖ ^ 2 := by
    rw [hsumm.tsum_prod' (fun k ↦ (hslice k).summable)]
    have heq : (fun k : ℤ ↦ ∑' m : ℤ, s (k, m)) =
        fun k : ℤ ↦ ∫ x in Set.Ico (k : ℝ) ((k : ℝ) + 1), ‖g x‖ ^ 2 :=
      funext fun k ↦ (hslice k).tsum_eq
    rw [heq, houter.tsum_eq, one_mul]
  dsimp only [Function.comp_def, eIdx]
  exact ⟨hsumm, htsum.ge, htsum.le⟩

/-- `Example 3.9`: On `L²(ℝ, ℂ^{3×3})` (realized via `Multiplicative ℝ`), with `φ = χ_{[0, 1)}`,
`Φ = diag(√3 φ, √3 φ, √3 φ)`, and `Θ : [[fᵢⱼ]] ↦ [[f₁₁, 0, f₁₃], [f₂₁, 0, f₂₃], [f₃₁, 0, f₃₃]]`,
`Θ` is self-adjoint and matrix-inner-product adjointable, `{E_m T_k Φ}` is a `3`-tight
matrix-valued Gabor frame, and `{E_m T_k (Θ Φ)}` is a `3`-`(Θ, Θ^*)`-tight matrix-valued
Gabor frame. -/
theorem example_3_9_real_theta_gabor_frame :
    let Φ : Unit → Lp (Matrix (Fin 3) (Fin 3) ℂ) 2 realHaarMeasure :=
      fun _ ↦ ofEntryLp (Matrix.diagonal fun _ : Fin 3 ↦ (Real.sqrt 3 : ℂ) • realIndicatorWindow)
    let D : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, 1]
    let Θ : Lp (Matrix (Fin 3) (Fin 3) ℂ) 2 realHaarMeasure →L[ℂ]
        Lp (Matrix (Fin 3) (Fin 3) ℂ) 2 realHaarMeasure :=
      rightMulCLM realHaarMeasure D
    Θ.adjoint = Θ ∧ IsMatrixInnerAdjointable Θ ∧
      IsMatrixTightFrame realHaarMeasure
        (matrixGaborAtom realHaarMeasure realIntLattice realDualIntLattice
          (ContinuousMulEquiv.refl (Multiplicative ℝ))
          (ContinuousMulEquiv.refl (PontryaginDual (Multiplicative ℝ))) Φ) 3 ∧
      IsMatrixThetaTightGaborFrame realHaarMeasure realIntLattice realDualIntLattice
        (ContinuousMulEquiv.refl (Multiplicative ℝ))
        (ContinuousMulEquiv.refl (PontryaginDual (Multiplicative ℝ)))
        Θ (fun l ↦ Θ (Φ l)) 3 := by
  intro Φ D Θ
  have hadj : Θ.adjoint = Θ := by
    dsimp only [Θ, D]; rw [adjoint_rightMulCLM]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hhypo : Θ.IsHyponormal :=
    (ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le Θ).mpr fun f ↦ by rw [hadj]
  have hmadj : IsMatrixInnerAdjointable Θ := isMatrixInnerAdjointable_rightMulCLM D
  have htight : IsMatrixTightFrame realHaarMeasure
      (matrixGaborAtom realHaarMeasure realIntLattice realDualIntLattice
        (ContinuousMulEquiv.refl (Multiplicative ℝ))
        (ContinuousMulEquiv.refl (PontryaginDual (Multiplicative ℝ))) Φ) 3 :=
    exists_matrixTightGaborFrame_of_parseval realHaarMeasure 3 realIntLattice realDualIntLattice
      (ContinuousMulEquiv.refl (Multiplicative ℝ))
      (ContinuousMulEquiv.refl (PontryaginDual (Multiplicative ℝ)))
      (fun _ : Unit ↦ realIndicatorWindow) isParsevalFrame_realIndicatorWindow (by norm_num)
  refine ⟨hadj, hmadj, htight, ?_⟩
  rw [isMatrixThetaTightGaborFrame_iff]
  exact IsMatrixGaborFrame.isMatrixThetaGaborFrame_rightMulCLM htight D hhypo

/-- `Remark 3.10`: Matrix-inner-product adjointability of `Θ` in Theorem 3.8 is
not necessary. On `Circle`, the swap operator `Θ : [[f₁₁, f₁₂], [f₂₁, f₂₂]] ↦
[[f₂₂, f₂₁], [f₁₂, f₁₁]]` satisfies `Θ^* = Θ` and `Θ` is hyponormal, `Θ` is NOT
matrix-inner-product adjointable, and for every `lam > 0`, scaling `torusAntidiagWindows` by
`√(lam / 10)` yields a `lam`-`(Θ, Θ^*)`-tight matrix-valued Gabor frame for `L²(Circle, ℂ^{2×2})`.
-/
theorem remark_3_10_non_adjointable_converse_fails :
    let μ := TauCeti.haarProb Circle
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
    let Θ : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ :=
      leftMulCLM μ J ∘L rightMulCLM μ J
    Θ.adjoint = Θ ∧ Θ.IsHyponormal ∧ ¬ IsMatrixInnerAdjointable Θ ∧
      ∀ lam : ℝ, 0 < lam →
        IsMatrixThetaTightGaborFrame μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          Θ (fun l ↦ (Real.sqrt (lam / 10) : ℂ) • torusAntidiagWindows l) lam := by
  intro μ J Θ
  have hadj : Θ.adjoint = Θ := adjoint_sandwichMulCLM μ (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J])
  have hhypo : Θ.IsHyponormal :=
    (ContinuousLinearMap.isHyponormal_iff_norm_adjoint_le Θ).mpr fun f ↦ by rw [hadj]
  have hΘ_entry : ∀ (f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ) (i j : Fin 2),
      entryLp (Θ f) i j = entryLp f (1 - i) (1 - j) := fun f i j ↦ by
    ext1
    filter_upwards [coeFn_entryLp (Θ f) i j,
      coeFn_leftMulCLM J (rightMulCLM μ J f), coeFn_rightMulCLM J f,
      coeFn_entryLp f (1 - i) (1 - j)] with x h1 h2 h3 h4
    rw [h1]; change (leftMulCLM μ J (rightMulCLM μ J f)) x i j = _; rw [h2, h3]
    fin_cases i <;> fin_cases j <;>
    · simp only [J, Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_self, sub_zero,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, mul_one, zero_mul, one_mul, zero_add, add_zero]
      exact h4.symm
  have hΘ_eq_of_entry : ∀ (f g : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ),
      (∀ i j : Fin 2, entryLp f (1 - i) (1 - j) = entryLp g i j) → Θ f = g := fun f g hij ↦ by
    rw [← ofEntryLp_entryLp (Θ f), ← ofEntryLp_entryLp g]
    congr 1; exact Matrix.ext fun i j ↦ by simp only [Matrix.of_apply, hΘ_entry, hij i j]
  have hnot_adj : ¬ IsMatrixInnerAdjointable Θ := by
    intro h
    let f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ := ofEntryLp !![torusWindow1, 0; 0, 0]
    let g : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ := ofEntryLp !![0, 0; 0, torusWindow1]
    have hΘf : Θ f = g := hΘ_eq_of_entry f g fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [f, g]
    have hΘg : Θ g = f := hΘ_eq_of_entry g f fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [f, g]
    have heq := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) (h f g)
    rw [hadj, hΘf, hΘg] at heq
    simp only [matrixInner_apply, Fin.sum_univ_two, f, g, entryLp_ofEntryLp, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, inner_zero_right, zero_add, add_zero] at heq
    exact torusWindow1_ne_zero (inner_self_eq_zero.mp heq)
  have hΘ_norm : ∀ f : Lp (Matrix (Fin 2) (Fin 2) ℂ) 2 μ, ‖Θ f‖ ^ 2 = ‖f‖ ^ 2 := fun f ↦ by
    rw [norm_sq_eq_sum_norm_sq_entryLp, norm_sq_eq_sum_norm_sq_entryLp, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, hΘ_entry]; ring
  refine ⟨hadj, hhypo, hnot_adj, fun lam hlam ↦ ?_⟩
  rw [isMatrixThetaTightGaborFrame_iff, isMatrixThetaGaborFrame_iff, isMatrixThetaFrame_iff]
  refine ⟨hlam, hlam, fun f ↦ ?_⟩
  have ht := (isMatrixTightGaborFrame_torusAntidiag.2.2 f).2.1
  have hu := (isMatrixTightGaborFrame_torusAntidiag.2.2 f).2.2
  have hsumm := (isMatrixTightGaborFrame_torusAntidiag.2.2 f).1
  have hterm : ∀ p : Fin 2 × torusLattice8 × torusDualLattice8,
      ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        (fun l ↦ (Real.sqrt (lam / 10) : ℂ) • torusAntidiagWindows l) p) f‖ ^ 2 =
        (lam / 10) * ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
          (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
          torusAntidiagWindows p) f‖ ^ 2 := fun ⟨l, k, m⟩ ↦ by
    simp only [matrixGaborAtom_apply, map_smul, matrixInner_smul_left, norm_smul, mul_pow]
    have hnorm : ‖(Real.sqrt (lam / 10) : ℂ)‖ ^ 2 = lam / 10 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    rw [hnorm]
  simp_rw [hterm]
  have heq : (∑' p : Fin 2 × torusLattice8 × torusDualLattice8,
      (lam / 10) * ‖matrixInner (matrixGaborAtom μ torusLattice8 torusDualLattice8
        (ContinuousMulEquiv.refl Circle) (ContinuousMulEquiv.refl (PontryaginDual Circle))
        torusAntidiagWindows p) f‖ ^ 2) = lam * ‖f‖ ^ 2 := by
    rw [tsum_mul_left, le_antisymm hu ht]; ring
  refine ⟨hsumm.mul_left (lam / 10), ?_, ?_⟩
  · rw [hadj, hΘ_norm f]; exact heq.ge
  · rw [hΘ_norm f]; exact heq.le

end Section3AExamplesAndRemarks

end Papers.arxiv_2209_08551

end
