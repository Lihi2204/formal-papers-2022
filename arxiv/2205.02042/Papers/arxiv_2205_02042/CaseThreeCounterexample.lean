module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Dutta, Bharat Kumar, Deepmala, A. K.
   Das, "Solution of Tensor Complementarity Problem Using Homotopy Function", arXiv:2205.02042,
   https://arxiv.org/abs/2205.02042. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02042.PathClassification

/-!
# Full Counterexample to Unguarded Case (iii) of Theorem 3.4

Strengthening of the Case (iii) counterexample from `PathClassification.lean` showing that even
when all standing regularity and global boundedness conditions hold simultaneously (`A` is an
`R₀`-tensor, `v₀ ∈ interiorDomain (Fin 1)`, `homotopyZeroSet A 0 v₀` is bounded, and `0` is a
regular value of `H_{v₀}` on `homotopyOpenDomain (Fin 1)`), the connected homotopy path
`homotopyCurve A 0 v₀` still admits the boundary limit point `(counterexampleLimit, 1 / 2)` in
`frontierDomain (Fin 1) × (0, 1)` without a uniform positive lower bound on `z₂`.

## Main declarations

- `Papers.arxiv_2205_02042.isBounded_homotopyZeroSet_counterexampleCaseThree`
- `Papers.arxiv_2205_02042.isRegularValue_counterexampleCaseThree`
- `Papers.arxiv_2205_02042.counterexampleLimit_mem_closure_homotopyCurve`
- `Papers.arxiv_2205_02042.exists_regular_bounded_frontier_limitPoint_in_homotopyCurve`

## Source correspondence

Anchored to `output.tex`, Section 3, Theorem `\label{3.7}`, Case
(iii) (lines 364–388).
-/

public section

open Filter Matrix Set Topology
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2205_02042

private lemma partialSymmetrize_counterexampleTensor :
    Complementarity.partialSymmetrize counterexampleTensor = counterexampleTensor := by
  ext α
  simp [counterexampleTensor_def]

private lemma tensorMulVec_counterexampleTensor (u : Fin 1 → ℝ) (i : Fin 1) :
    Complementarity.tensorMulVec counterexampleTensor u i = u 0 := by
  rw [Complementarity.tensorMulVec_apply (by omega : 1 ≤ 2), Fintype.sum_unique]
  simp [counterexampleTensor_def]

private lemma tensorMulMat_counterexampleTensor (u : Fin 1 → ℝ) (i j : Fin 1) :
    Complementarity.tensorMulMat
      (Complementarity.partialSymmetrize counterexampleTensor) u i j = 1 := by
  rw [partialSymmetrize_counterexampleTensor,
    Complementarity.tensorMulMat_apply (by omega : 2 ≤ 2), Fintype.sum_unique]
  simp [counterexampleTensor_def]

private lemma sqrt_five_gt_two : (2 : ℝ) < Real.sqrt 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma homotopyZeroSet_counterexample_eqs {p : StateSpace (Fin 1) × ℝ}
    (hp : p ∈ homotopyZeroSet counterexampleTensor 0 counterexampleInit) :
    let x := p.1.1 0
    let w := p.1.2.1 0
    let z₁ := p.1.2.2.1 0
    let z₂ := p.1.2.2.2 0
    let μ := p.2
    let x₀ := 2 * (Real.sqrt 5 - 1)
    (0 < x ∧ 0 < w ∧ 0 < z₁ ∧ 0 < z₂ ∧ 0 < μ ∧ μ ≤ 1) ∧
      ((1 - μ) * (w - z₁ + (x - z₂)) + μ * (x - x₀) = 0) ∧
      (z₁ * x = 4 * μ) ∧
      (z₂ * w + (1 - μ) * (x * w) = 2 * μ) ∧
      (w = (1 - μ) * x + 2 * μ) := by
  obtain ⟨hv_int, hμ_Ioc, hzero⟩ :=
    (mem_homotopyZeroSet counterexampleTensor 0 counterexampleInit p).mp hp
  rcases mem_interiorDomain.mp hv_int with ⟨hx_p, hw_p, hz₁_p, hz₂_p⟩
  have h0 := (homotopyFun_eq_zero_iff 2 counterexampleTensor 0 p.1 counterexampleInit p.2).mp hzero
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨hx_p 0, hw_p 0, hz₁_p 0, hz₂_p 0, hμ_Ioc.1, hμ_Ioc.2⟩, ?_, ?_, ?_, ?_⟩
  · have hc := congrFun h0.1 0
    simp only [homotopyFun₁_apply, mulVec, dotProduct, Matrix.transpose_apply,
      tensorMulMat_counterexampleTensor, Fin.sum_univ_one, Pi.sub_apply,
      one_mul, Nat.cast_ofNat, Pi.zero_apply, counterexampleInit_def] at hc
    linarith
  · have hc := congrFun h0.2.1 0
    simp only [homotopyFun₂_apply, counterexampleInit_def, Pi.zero_apply] at hc
    linear_combination hc + p.2 * hsq5
  · have hc := congrFun h0.2.2.1 0
    simp only [homotopyFun₃_apply, counterexampleInit_def, Pi.zero_apply] at hc
    linarith
  · have hc := congrFun h0.2.2.2 0
    simp only [homotopyFun₄_apply, tensorMulVec_counterexampleTensor, Pi.zero_apply, add_zero,
      counterexampleInit_def] at hc
    linarith

/-- The zero locus `homotopyZeroSet counterexampleTensor 0 counterexampleInit` is bounded. -/
theorem isBounded_homotopyZeroSet_counterexampleCaseThree :
    Bornology.IsBounded
      (homotopyZeroSet counterexampleTensor 0 counterexampleInit) := by
  let x₀ : ℝ := 2 * (Real.sqrt 5 - 1)
  have hx₀_gt2 : 2 < x₀ := by dsimp [x₀]; linarith [sqrt_five_gt_two]
  let B : ℝ := max (max x₀ (max (x₀ + 2) (max (max (4 * x₀ + 4) 8) 1))) 1
  rw [isBounded_iff_forall_norm_le]
  refine ⟨B, fun p hp ↦ ?_⟩
  rcases homotopyZeroSet_counterexample_eqs hp with
    ⟨⟨hx_pos, hw_pos, hz₁_pos, hz₂_pos, hμ_pos, hμ_le1⟩, h1, h2, h3, h4⟩
  set x : ℝ := p.1.1 0
  set w : ℝ := p.1.2.1 0
  set z₁ : ℝ := p.1.2.2.1 0
  set z₂ : ℝ := p.1.2.2.2 0
  set μ : ℝ := p.2
  have hw_ge_2μ : 2 * μ ≤ w := by
    have hnn : 0 ≤ (1 - μ) * x := mul_nonneg (by linarith) (le_of_lt hx_pos)
    linarith
  have hz₂_le1 : z₂ ≤ 1 := by
    have hnn : 0 ≤ (1 - μ) * (x * w) :=
      mul_nonneg (by linarith) (mul_nonneg (le_of_lt hx_pos) (le_of_lt hw_pos))
    have hzw : z₂ * w ≤ 2 * μ := by linarith
    have hz₂_le_w : z₂ * w ≤ 1 * w := by linarith
    nlinarith [hw_pos]
  have hx_le_x₀ : x ≤ x₀ := by
    by_contra hgt
    push Not at hgt
    have hx_gt2 : 2 < x := lt_trans hx₀_gt2 hgt
    have hw_gt2 : 2 < w := by nlinarith
    have hz₂_lt_μ : z₂ < μ := by
      have hnn : 0 ≤ (1 - μ) * (x * w) :=
        mul_nonneg (by linarith) (mul_nonneg (le_of_lt hx_pos) (le_of_lt hw_pos))
      have hzw : z₂ * w ≤ 2 * μ := by linarith
      nlinarith
    have hz₁_lt_2μ : z₁ < 2 * μ := by nlinarith
    have hpos_br : 0 < w - z₁ + (x - z₂) := by linarith
    have hnn1 : 0 ≤ (1 - μ) * (w - z₁ + (x - z₂)) :=
      mul_nonneg (by linarith) (le_of_lt hpos_br)
    have hpos2 : 0 < μ * (x - x₀) := mul_pos hμ_pos (by linarith)
    linarith
  have hw_le : w ≤ x₀ + 2 := by nlinarith
  have hz₁_le : z₁ ≤ max (4 * x₀ + 4) 8 := by
    by_cases hμ_half : μ ≤ 1 / 2
    · have h1μ_ge : 1 / 2 ≤ 1 - μ := by linarith
      have hmul_le : (1 - μ) * z₁ ≤ 2 * x₀ + 2 := by
        have hmx : μ * (x - x₀) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (le_of_lt hμ_pos) (by linarith)
        have hbr : (1 - μ) * (w + x - z₂) ≤ (1 - μ) * (x₀ + 2 + x₀) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have hbr2 : (1 - μ) * (x₀ + 2 + x₀) ≤ 1 * (x₀ + 2 + x₀) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have hz₁_bound : z₁ ≤ 4 * x₀ + 4 := by nlinarith
      exact hz₁_bound.trans (le_max_left _ _)
    · push Not at hμ_half
      have hx_ge_half : 1 / 2 ≤ x := by
        by_contra hx_lt
        push Not at hx_lt
        have hz₁_gt4 : 4 < z₁ := by nlinarith
        have hw_lt2 : w < 2 := by nlinarith
        have hneg_br : w - z₁ + (x - z₂) < 0 := by linarith
        have hnp1 : (1 - μ) * (w - z₁ + (x - z₂)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hneg_br)
        have hneg2 : μ * (x - x₀) < 0 :=
          mul_neg_of_pos_of_neg hμ_pos (by linarith)
        linarith
      have hz₁_le8 : z₁ ≤ 8 := by nlinarith
      exact hz₁_le8.trans (le_max_right _ _)
  have hpi_norm : ∀ (u : Fin 1 → ℝ) (C : ℝ), (0 < u 0) → (u 0 ≤ C) → ‖u‖ ≤ C := by
    intro u C hu0 huC
    rw [pi_norm_le_iff_of_nonneg (le_trans (le_of_lt hu0) huC)]
    intro i
    rw [Subsingleton.elim i 0, Real.norm_of_nonneg (le_of_lt hu0)]
    exact huC
  have h1n : ‖p.1.1‖ ≤ B :=
    (hpi_norm p.1.1 x₀ hx_pos hx_le_x₀).trans (le_max_of_le_left (le_max_left _ _))
  have h2n : ‖p.1.2.1‖ ≤ B :=
    (hpi_norm p.1.2.1 (x₀ + 2) hw_pos hw_le).trans
      (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))
  have h3n : ‖p.1.2.2.1‖ ≤ B :=
    (hpi_norm p.1.2.2.1 (max (4 * x₀ + 4) 8) hz₁_pos hz₁_le).trans
      (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  have h4n : ‖p.1.2.2.2‖ ≤ B :=
    (hpi_norm p.1.2.2.2 1 hz₂_pos hz₂_le1).trans
      (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
  have h5n : ‖p.2‖ ≤ B := by
    rw [Real.norm_of_nonneg (le_of_lt hμ_pos)]
    exact hμ_le1.trans (le_max_right _ _)
  simp only [Prod.norm_def, max_le_iff]
  exact ⟨⟨h1n, h2n, h3n, h4n⟩, h5n⟩

/-- Regularity in the `μ̄ = 1 / 2` boundary-limit counterexample: `0` is a regular value of
`H_{counterexampleInit}` on `homotopyOpenDomain (Fin 1) = interiorDomain (Fin 1) ×ˢ (0, 2)`. -/
theorem isRegularValue_counterexampleCaseThree :
    TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
      (fun p : homotopyOpenDomain (Fin 1) ↦
        homotopyFun 2 counterexampleTensor 0 p.1.1 counterexampleInit p.1.2) 0 := by
  rw [TauCeti.isRegularValue_iff]
  rintro ⟨⟨v, μ⟩, hv_int, hμ_Ioo⟩ hzero
  change homotopyFun 2 counterexampleTensor 0 v counterexampleInit μ = 0 at hzero
  let H₀ : StateSpace (Fin 1) × ℝ → StateSpace (Fin 1) :=
    fun p ↦ homotopyFun 2 counterexampleTensor 0 p.1 counterexampleInit p.2
  let x₀ : ℝ := 2 * (Real.sqrt 5 - 1)
  let x : ℝ := v.1 0
  let w : ℝ := v.2.1 0
  let z₁ : ℝ := v.2.2.1 0
  let z₂ : ℝ := v.2.2.2 0
  rcases mem_interiorDomain.mp hv_int with ⟨hx_all, hw_all, hz₁_all, hz₂_all⟩
  have hx_pos : 0 < x := hx_all 0
  have hw_pos : 0 < w := hw_all 0
  have hμ_pos : 0 < μ := hμ_Ioo.1
  have hμ_lt2 : μ < 2 := hμ_Ioo.2
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hH₀_eq : ∀ u : StateSpace (Fin 1), ∀ t : ℝ,
      H₀ (u, t) =
        (fun _ : Fin 1 ↦ (1 - t) * (u.2.1 0 - u.2.2.1 0 + u.1 0 - u.2.2.2 0) + t * (u.1 0 - x₀),
          fun _ : Fin 1 ↦ u.2.2.1 0 * u.1 0 - 4 * t,
          fun _ : Fin 1 ↦ u.2.2.2 0 * u.2.1 0 - 2 * t + (1 - t) * (u.1 0 * u.2.1 0),
          fun _ : Fin 1 ↦ u.2.1 0 - (1 - t) * u.1 0 - 2 * t) := by
    intro u t
    rw [show H₀ (u, t) = homotopyFun 2 counterexampleTensor 0 u counterexampleInit t from rfl,
      homotopyFun_def]
    refine Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))) <;>
      rw [Subsingleton.elim i 0]
    · simp only [homotopyFun₁_apply, mulVec, dotProduct, Matrix.transpose_apply,
        tensorMulMat_counterexampleTensor, Fin.sum_univ_one, Pi.sub_apply,
        one_mul, Nat.cast_ofNat, counterexampleInit_def]
      ring
    · simp only [homotopyFun₂_apply, counterexampleInit_def]
      linear_combination -t * hsq5
    · simp [homotopyFun₃_apply, counterexampleInit_def]; ring
    · simp [homotopyFun₄_apply, tensorMulVec_counterexampleTensor, counterexampleInit_def]
      ring
  have hzero_eqs :
      ((1 - μ) * (w - z₁ + (x - z₂)) + μ * (x - x₀) = 0) ∧
        (z₁ * x = 4 * μ) ∧
        (z₂ * w + (1 - μ) * (x * w) = 2 * μ) ∧
        (w = (1 - μ) * x + 2 * μ) := by
    have h0 := (homotopyFun_eq_zero_iff 2 counterexampleTensor 0 v counterexampleInit μ).mp hzero
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc := congrFun h0.1 0
      simp only [homotopyFun₁_apply, mulVec, dotProduct, Matrix.transpose_apply,
        tensorMulMat_counterexampleTensor, Fin.sum_univ_one, Pi.sub_apply,
        one_mul, Nat.cast_ofNat, Pi.zero_apply, counterexampleInit_def] at hc
      linarith
    · have hc := congrFun h0.2.1 0
      simp only [homotopyFun₂_apply, counterexampleInit_def, Pi.zero_apply] at hc
      linear_combination hc + μ * hsq5
    · have hc := congrFun h0.2.2.1 0
      simp only [homotopyFun₃_apply, counterexampleInit_def, Pi.zero_apply] at hc
      linarith
    · have hc := congrFun h0.2.2.2 0
      simp only [homotopyFun₄_apply, tensorMulVec_counterexampleTensor, Pi.zero_apply, add_zero,
        counterexampleInit_def] at hc
      linarith
  let cX : StateSpace (Fin 1) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
        (ContinuousLinearMap.fst ℝ (StateSpace (Fin 1)) ℝ))
  let cW : StateSpace (Fin 1) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          (ContinuousLinearMap.fst ℝ (StateSpace (Fin 1)) ℝ)))
  let cZ₁ : StateSpace (Fin 1) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
            (ContinuousLinearMap.fst ℝ (StateSpace (Fin 1)) ℝ))))
  let cZ₂ : StateSpace (Fin 1) × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
            (ContinuousLinearMap.fst ℝ (StateSpace (Fin 1)) ℝ))))
  let cMu : StateSpace (Fin 1) × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (StateSpace (Fin 1)) ℝ
  let L : StateSpace (Fin 1) × ℝ →L[ℝ] StateSpace (Fin 1) :=
    (ContinuousLinearMap.pi fun _ ↦
        cX + (1 - μ) • (cW - cZ₁ - cZ₂) + (z₁ + z₂ - w - x₀) • cMu).prod
      ((ContinuousLinearMap.pi fun _ ↦ z₁ • cX + x • cZ₁ + (-4 : ℝ) • cMu).prod
        ((ContinuousLinearMap.pi fun _ ↦
            ((1 - μ) * w) • cX + (z₂ + (1 - μ) * x) • cW + w • cZ₂ +
              (-(2 + x * w)) • cMu).prod
          (ContinuousLinearMap.pi fun _ ↦ (-(1 - μ)) • cX + cW + (x - 2) • cMu)))
  have hL_fderiv : HasFDerivAt H₀ L (v, μ) := by
    have h1mu : HasFDerivAt (fun p : StateSpace (Fin 1) × ℝ ↦ 1 - cMu p) (-cMu) (v, μ) :=
      cMu.hasFDerivAt.const_sub 1
    have h1 : HasFDerivAt (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).1)
        (ContinuousLinearMap.pi fun _ ↦
          cX + (1 - μ) • (cW - cZ₁ - cZ₂) + (z₁ + z₂ - w - x₀) • cMu) (v, μ) := by
      change HasFDerivAt (fun p i ↦ (H₀ p).1 i) _ (v, μ)
      rw [hasFDerivAt_pi]; intro i
      rw [Subsingleton.elim i 0]
      have heq : (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).1 0) =
          fun p ↦ (1 - cMu p) * (cW p - cZ₁ p + cX p - cZ₂ p) + cMu p * (cX p - x₀) := by
        ext ⟨u, t⟩; rw [hH₀_eq u t]; rfl
      rw [heq]
      convert (h1mu.mul (((cW.hasFDerivAt.sub cZ₁.hasFDerivAt).add cX.hasFDerivAt).sub
        cZ₂.hasFDerivAt)).add (cMu.hasFDerivAt.mul (cX.hasFDerivAt.sub_const x₀)) using 1
      refine ContinuousLinearMap.ext fun ⟨du, dt⟩ ↦ ?_
      simp [cX, cW, cZ₁, cZ₂, cMu, w, z₁, z₂]; ring
    have h2 : HasFDerivAt (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).2.1)
        (ContinuousLinearMap.pi fun _ ↦ z₁ • cX + x • cZ₁ + (-4 : ℝ) • cMu) (v, μ) := by
      change HasFDerivAt (fun p i ↦ (H₀ p).2.1 i) _ (v, μ)
      rw [hasFDerivAt_pi]; intro i
      rw [Subsingleton.elim i 0]
      have heq : (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).2.1 0) =
          fun p ↦ cZ₁ p * cX p - 4 * cMu p := by
        ext ⟨u, t⟩; rw [hH₀_eq u t]; rfl
      rw [heq]
      convert (cZ₁.hasFDerivAt.mul cX.hasFDerivAt).sub (cMu.hasFDerivAt.const_mul 4) using 1
      refine ContinuousLinearMap.ext fun ⟨du, dt⟩ ↦ ?_
      simp [cX, cZ₁, cMu, x, z₁]; ring
    have h3 : HasFDerivAt (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).2.2.1)
        (ContinuousLinearMap.pi fun _ ↦
          ((1 - μ) * w) • cX + (z₂ + (1 - μ) * x) • cW + w • cZ₂ +
            (-(2 + x * w)) • cMu) (v, μ) := by
      change HasFDerivAt (fun p i ↦ (H₀ p).2.2.1 i) _ (v, μ)
      rw [hasFDerivAt_pi]; intro i
      rw [Subsingleton.elim i 0]
      have heq : (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).2.2.1 0) =
          fun p ↦ cZ₂ p * cW p - 2 * cMu p + (1 - cMu p) * (cX p * cW p) := by
        ext ⟨u, t⟩; rw [hH₀_eq u t]; rfl
      rw [heq]
      convert ((cZ₂.hasFDerivAt.mul cW.hasFDerivAt).sub (cMu.hasFDerivAt.const_mul 2)).add
        (h1mu.mul (cX.hasFDerivAt.mul cW.hasFDerivAt)) using 1
      refine ContinuousLinearMap.ext fun ⟨du, dt⟩ ↦ ?_
      simp [cX, cW, cZ₂, cMu, x, w, z₂]; ring
    have h4 : HasFDerivAt (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).2.2.2)
        (ContinuousLinearMap.pi fun _ ↦ (-(1 - μ)) • cX + cW + (x - 2) • cMu) (v, μ) := by
      change HasFDerivAt (fun p i ↦ (H₀ p).2.2.2 i) _ (v, μ)
      rw [hasFDerivAt_pi]; intro i
      rw [Subsingleton.elim i 0]
      have heq : (fun p : StateSpace (Fin 1) × ℝ ↦ (H₀ p).2.2.2 0) =
          fun p ↦ cW p - (1 - cMu p) * cX p - 2 * cMu p := by
        ext ⟨u, t⟩; rw [hH₀_eq u t]; rfl
      rw [heq]
      convert (cW.hasFDerivAt.sub (h1mu.mul cX.hasFDerivAt)).sub
        (cMu.hasFDerivAt.const_mul 2) using 1
      refine ContinuousLinearMap.ext fun ⟨du, dt⟩ ↦ ?_
      simp [cX, cW, cMu, x]; ring
    exact h1.prodMk (h2.prodMk (h3.prodMk h4))
  have hL_surj : Function.Surjective L := by
    intro y
    let y₁ : ℝ := y.1 0
    let y₂ : ℝ := y.2.1 0
    let y₃ : ℝ := y.2.2.1 0
    let y₄ : ℝ := y.2.2.2 0
    let dwFn (dx dt : ℝ) : ℝ := y₄ + (1 - μ) * dx - (x - 2) * dt
    let dz₁Fn (dx dt : ℝ) : ℝ := (y₂ - z₁ * dx + 4 * dt) / x
    let dz₂Fn (dx dt : ℝ) : ℝ :=
      (y₃ - (1 - μ) * w * dx - (z₂ + (1 - μ) * x) * dwFn dx dt + (2 + x * w) * dt) / w
    let lhsFn (dx dt : ℝ) : ℝ :=
      dx + (1 - μ) * (dwFn dx dt - dz₁Fn dx dt - dz₂Fn dx dt) + (z₁ + z₂ - w - x₀) * dt
    let df_dx : ℝ :=
      1 + 2 * (1 - μ) ^ 2 + (1 - μ) * (4 * μ / x ^ 2) + (1 - μ) ^ 2 * (2 * μ / w ^ 2)
    let df_dmu : ℝ :=
      (z₁ + z₂ - w - x₀) - (1 - μ) * (x - 2) - (1 - μ) * (4 / x) -
        (1 - μ) * (((z₂ + (1 - μ) * x) * (x - 2) + (2 + x * w)) / w)
    have hlhs_decomp : ∀ dx dt, lhsFn dx dt = df_dx * dx + df_dmu * dt + lhsFn 0 0 := by
      intro dx dt
      rcases hzero_eqs with ⟨_, hz₁x, hz₂w, _⟩
      dsimp [lhsFn, dz₁Fn, dz₂Fn, dwFn, df_dx, df_dmu]
      field_simp [hx_ne, hw_ne]
      have hsub1 : z₁ * x = 4 * μ := hz₁x
      have hsub2 : z₂ * w + (1 - μ) * (x * w) = 2 * μ := hz₂w
      linear_combination (1 - μ) * w ^ 2 * dx * hsub1 + (1 - μ) ^ 2 * x ^ 2 * dx * hsub2
    have hnondeg : df_dx ≠ 0 ∨ df_dmu ≠ 0 := by
      rcases hzero_eqs with ⟨hf1, hz₁x, hz₂w, hw_eq⟩
      by_cases hdf_dx : df_dx > 0
      · exact Or.inl (ne_of_gt hdf_dx)
      · push Not at hdf_dx
        have hμ_gt1 : 1 < μ := by
          by_contra hμ_le1
          push Not at hμ_le1
          have h1 : 0 ≤ (1 - μ) * (4 * μ / x ^ 2) :=
            mul_nonneg (by linarith) (div_nonneg (by positivity) (sq_nonneg x))
          have h2 : 0 ≤ (1 - μ) ^ 2 * (2 * μ / w ^ 2) :=
            mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (sq_nonneg w))
          have hpos : 0 < df_dx := by dsimp [df_dx]; linarith [sq_nonneg (1 - μ)]
          linarith
        let α : ℝ := μ - 1
        have hα_pos : 0 < α := by dsimp [α]; linarith
        have hα_lt1 : α < 1 := by dsimp [α]; linarith
        have hdenα_pos : 0 < 1 + 2 * α ^ 2 := by positivity
        have hx2_lt : x ^ 2 < 4 * α * μ / (1 + 2 * α ^ 2) := by
          have h2 : 0 ≤ (1 - μ) ^ 2 * (2 * μ / w ^ 2) :=
            mul_nonneg (sq_nonneg _) (div_nonneg (by positivity) (sq_nonneg w))
          have hdf_rew : df_dx = 1 + 2 * α ^ 2 - α * (4 * μ / x ^ 2) +
              (1 - μ) ^ 2 * (2 * μ / w ^ 2) := by
            dsimp [df_dx, α]; ring
          have hbound : 1 + 2 * α ^ 2 < α * (4 * μ / x ^ 2) := by
            have hposw : 0 < (1 - μ) ^ 2 * (2 * μ / w ^ 2) :=
              mul_pos (sq_pos_of_ne_zero (by linarith))
                (div_pos (by positivity) (sq_pos_of_ne_zero hw_ne))
            linarith
          have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx_pos
          rw [lt_div_iff₀ hdenα_pos]
          have hmul := (mul_lt_mul_iff_left₀ hx2_pos).mpr hbound
          have heq_r : α * (4 * μ / x ^ 2) * x ^ 2 = 4 * α * μ := by
            field_simp [hx_ne]
          linarith
        have hx2_lt4 : x ^ 2 < 4 := by
          have hdiff : 4 * (1 + 2 * α ^ 2) - 4 * α * μ = (2 * α - 1) ^ 2 + 3 := by
            dsimp [α]; ring
          have h4lt : 4 * α * μ < 4 * (1 + 2 * α ^ 2) := by
            linarith [sq_nonneg (2 * α - 1)]
          have hdiv_lt : 4 * α * μ / (1 + 2 * α ^ 2) < 4 := by
            rw [div_lt_iff₀ hdenα_pos]
            exact h4lt
          exact lt_trans hx2_lt hdiv_lt
        have hx_lt2 : x < 2 := by nlinarith only [hx2_lt4, sq_nonneg (x - 2)]
        have hμ_id : μ * df_dmu =
            (2 * α ^ 2 + 4 * α - 1) * x - 2 * μ ^ 2 + 4 * μ ^ 2 / x + 4 * μ ^ 2 / w ^ 2 := by
          have hsub_z1 : z₁ = 4 * μ / x := by field_simp [hx_ne]; exact hz₁x
          have hsub_z2 : z₂ = 2 * μ / w - (1 - μ) * x := by field_simp [hw_ne]; linarith
          have hid : μ * df_dmu = μ * df_dmu - ((1 - μ) * (w - z₁ + (x - z₂)) + μ * (x - x₀)) := by
            linarith only [hf1]
          dsimp [df_dmu] at hid ⊢
          rw [hid, hsub_z1, hsub_z2]
          field_simp [hx_ne, hw_ne]
          rw [hw_eq]
          dsimp [α]
          ring
        have htail_pos : 0 < -2 * μ ^ 2 + 4 * μ ^ 2 / x := by
          have heq : -2 * μ ^ 2 + 4 * μ ^ 2 / x = 2 * μ ^ 2 * (2 - x) / x := by
            field_simp [hx_ne]; ring
          rw [heq]
          exact div_pos
            (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hμ_pos)) (by linarith)) hx_pos
        have hwsq_pos : 0 < 4 * μ ^ 2 / w ^ 2 :=
          div_pos (mul_pos (by norm_num) (sq_pos_of_pos hμ_pos)) (sq_pos_of_pos hw_pos)
        have hμ_df_pos : 0 < μ * df_dmu := by
          by_cases hquad_α : 0 ≤ 2 * α ^ 2 + 4 * α - 1
          · have h1 : 0 ≤ (2 * α ^ 2 + 4 * α - 1) * x :=
              mul_nonneg hquad_α (le_of_lt hx_pos)
            linarith only [hμ_id, h1, htail_pos, hwsq_pos]
          · push Not at hquad_α
            have hα_lt_q : α < 1 / 4 := by
              nlinarith only [hquad_α, hα_pos]
            have hμ_lt_54 : μ < 5 / 4 := by dsimp [α] at hα_lt_q; linarith only [hα_lt_q]
            have hx2_lt_54 : x ^ 2 < 5 / 4 := by
              have hnum_lt : 4 * α * μ < 5 / 4 := by
                nlinarith only [hα_pos, hα_lt_q, hμ_gt1, hμ_lt_54]
              have h1_le : 1 ≤ 1 + 2 * α ^ 2 := by nlinarith only [sq_nonneg α]
              have hdiv_le : 4 * α * μ / (1 + 2 * α ^ 2) ≤ 4 * α * μ :=
                div_le_self (by positivity) h1_le
              linarith only [hx2_lt, hnum_lt, hdiv_le]
            have hx_lt_76 : x < 7 / 6 := by nlinarith only [hx2_lt_54, hx_pos]
            have hμ2_gt1 : 1 < μ ^ 2 := by nlinarith only [hμ_gt1]
            have htail_ge : (4 - 2 * x) / x < -2 * μ ^ 2 + 4 * μ ^ 2 / x := by
              have heq : -2 * μ ^ 2 + 4 * μ ^ 2 / x - (4 - 2 * x) / x =
                  2 * (μ ^ 2 - 1) * (2 - x) / x := by
                field_simp [hx_ne]; ring
              have hpos_diff : 0 < 2 * (μ ^ 2 - 1) * (2 - x) / x :=
                div_pos (mul_pos (mul_pos (by norm_num) (by linarith only [hμ2_gt1]))
                  (by linarith only [hx_lt2])) hx_pos
              linarith only [heq, hpos_diff]
            have hlead_gt : -x < (2 * α ^ 2 + 4 * α - 1) * x := by
              have hcoeff : -1 < 2 * α ^ 2 + 4 * α - 1 := by
                nlinarith only [hα_pos]
              nlinarith only [hcoeff, hx_pos]
            have hpoly_pos : 0 < -x + (4 - 2 * x) / x := by
              have heq : -x + (4 - 2 * x) / x = (4 - 2 * x - x ^ 2) / x := by
                field_simp [hx_ne]; ring
              rw [heq]
              have hnum : 0 < 4 - 2 * x - x ^ 2 := by linarith only [hx2_lt_54, hx_lt_76]
              exact div_pos hnum hx_pos
            linarith only [hμ_id, htail_ge, hlead_gt, hpoly_pos, hwsq_pos]
        exact Or.inr (right_ne_zero_of_mul (ne_of_gt hμ_df_pos))
    let dx₀ : ℝ := if df_dx ≠ 0 then (y₁ - lhsFn 0 0) / df_dx else 0
    let dt₀ : ℝ := if df_dx ≠ 0 then 0 else (y₁ - lhsFn 0 0) / df_dmu
    let du₀ : StateSpace (Fin 1) :=
      (fun _ ↦ dx₀, fun _ ↦ dwFn dx₀ dt₀, fun _ ↦ dz₁Fn dx₀ dt₀, fun _ ↦ dz₂Fn dx₀ dt₀)
    refine ⟨(du₀, dt₀), ?_⟩
    refine Prod.ext (funext fun i ↦ ?_)
      (Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)))
    · rw [Subsingleton.elim i 0]
      change lhsFn dx₀ dt₀ = y₁
      rw [hlhs_decomp]
      by_cases h1 : df_dx ≠ 0
      · have hdx : dx₀ = (y₁ - lhsFn 0 0) / df_dx := by dsimp [dx₀]; simp [h1]
        have hdt : dt₀ = 0 := by dsimp [dt₀]; simp [h1]
        rw [hdx, hdt]
        field_simp [h1]
        ring
      · have h2 : df_dmu ≠ 0 := hnondeg.resolve_left h1
        have hdx : dx₀ = 0 := by dsimp [dx₀]; simp [h1]
        have hdt : dt₀ = (y₁ - lhsFn 0 0) / df_dmu := by dsimp [dt₀]; simp [h1]
        rw [hdx, hdt]
        field_simp [h2]
        ring
    · rw [Subsingleton.elim i 0]
      change z₁ * dx₀ + x * dz₁Fn dx₀ dt₀ + (-4 : ℝ) * dt₀ = y₂
      dsimp [dz₁Fn]
      field_simp [hx_ne]
      ring
    · rw [Subsingleton.elim i 0]
      change (1 - μ) * w * dx₀ + (z₂ + (1 - μ) * x) * dwFn dx₀ dt₀ + w * dz₂Fn dx₀ dt₀ +
          (-(2 + x * w)) * dt₀ = y₃
      dsimp [dz₂Fn]
      field_simp [hw_ne]
      ring
    · rw [Subsingleton.elim i 0]
      change -(1 - μ) * dx₀ + dwFn dx₀ dt₀ + (x - 2) * dt₀ = y₄
      dsimp [dwFn]
      ring
  have hH_reg : TauCeti.IsRegularPoint 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
      H₀ (v, μ) := by
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, hL_fderiv.fderiv]
    exact hL_surj
  let pt : homotopyOpenDomain (Fin 1) := ⟨(v, μ), hv_int, hμ_Ioo⟩
  change TauCeti.IsRegularPoint 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
    (H₀ ∘ Subtype.val) pt
  exact hH_reg.comp (g := Subtype.val) (TauCeti.isRegularPoint_subtype_val pt)

private noncomputable def caseThreeF (μ x : ℝ) : ℝ :=
  let x₀ := 2 * (Real.sqrt 5 - 1)
  (1 - μ) * ((3 - 2 * μ) * x + 2 * μ - 4 * μ / x - 2 * μ / ((1 - μ) * x + 2 * μ)) +
    μ * (x - x₀)

private lemma caseThreeF_strictMonoOn {μ : ℝ} (hμ : μ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    StrictMonoOn (caseThreeF μ) (Set.Ioi (0 : ℝ)) := by
  intro x₁ hx₁ x₂ hx₂ hx_lt
  have hμ_pos : 0 < μ := by linarith [hμ.1]
  have h1μ_nn : 0 ≤ 1 - μ := by linarith [hμ.2]
  have h32μ_nn : 0 ≤ 3 - 2 * μ := by linarith [hμ.2]
  have hw₁_pos : 0 < (1 - μ) * x₁ + 2 * μ := by
    have hnn : 0 ≤ (1 - μ) * x₁ := mul_nonneg h1μ_nn (le_of_lt hx₁)
    linarith
  have hw_le : (1 - μ) * x₁ + 2 * μ ≤ (1 - μ) * x₂ + 2 * μ := by nlinarith
  have ht1 : (1 - μ) * ((3 - 2 * μ) * x₁) ≤ (1 - μ) * ((3 - 2 * μ) * x₂) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_lt hx_lt) h32μ_nn) h1μ_nn
  have ht2 : 4 * μ / x₂ ≤ 4 * μ / x₁ :=
    div_le_div_of_nonneg_left (by positivity) hx₁ (le_of_lt hx_lt)
  have ht3 : 2 * μ / ((1 - μ) * x₂ + 2 * μ) ≤ 2 * μ / ((1 - μ) * x₁ + 2 * μ) :=
    div_le_div_of_nonneg_left (by positivity) hw₁_pos hw_le
  have ht4 : μ * (x₁ - 2 * (Real.sqrt 5 - 1)) < μ * (x₂ - 2 * (Real.sqrt 5 - 1)) :=
    mul_lt_mul_of_pos_left (by linarith) hμ_pos
  have hbr : (1 - μ) * ((3 - 2 * μ) * x₁ + 2 * μ - 4 * μ / x₁ -
        2 * μ / ((1 - μ) * x₁ + 2 * μ)) ≤
      (1 - μ) * ((3 - 2 * μ) * x₂ + 2 * μ - 4 * μ / x₂ - 2 * μ / ((1 - μ) * x₂ + 2 * μ)) := by
    have hsum : (3 - 2 * μ) * x₁ + 2 * μ - 4 * μ / x₁ - 2 * μ / ((1 - μ) * x₁ + 2 * μ) ≤
        (3 - 2 * μ) * x₂ + 2 * μ - 4 * μ / x₂ - 2 * μ / ((1 - μ) * x₂ + 2 * μ) := by
      have ht1' : (3 - 2 * μ) * x₁ ≤ (3 - 2 * μ) * x₂ :=
        mul_le_mul_of_nonneg_left (le_of_lt hx_lt) h32μ_nn
      linarith
    exact mul_le_mul_of_nonneg_left hsum h1μ_nn
  dsimp [caseThreeF]
  linarith

private lemma caseThreeF_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ ↦ caseThreeF p.1 p.2)
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Ici (1 / 2 : ℝ)) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ (1 - p.1) * ((3 - 2 * p.1) * p.2 + 2 * p.1)) :=
    (continuous_const.sub continuous_fst).mul
      ((((continuous_const.sub (continuous_const.mul continuous_fst)).mul continuous_snd)).add
        (continuous_const.mul continuous_fst))
  have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ 4 * p.1 / p.2)
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Ici (1 / 2 : ℝ)) := by
    refine ContinuousOn.div (continuous_const.mul continuous_fst).continuousOn
      continuous_snd.continuousOn ?_
    intro p hp
    have hp2 : (1 / 2 : ℝ) ≤ p.2 := hp.2
    linarith
  have hw_cont : Continuous (fun p : ℝ × ℝ ↦ (1 - p.1) * p.2 + 2 * p.1) :=
    ((continuous_const.sub continuous_fst).mul continuous_snd).add
      (continuous_const.mul continuous_fst)
  have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ 2 * p.1 / ((1 - p.1) * p.2 + 2 * p.1))
      (Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Ici (1 / 2 : ℝ)) := by
    refine ContinuousOn.div (continuous_const.mul continuous_fst).continuousOn
      hw_cont.continuousOn ?_
    intro p hp
    have hp11 : (1 / 2 : ℝ) ≤ p.1 := hp.1.1
    have hp12 : p.1 ≤ 1 := hp.1.2
    have hp2 : (1 / 2 : ℝ) ≤ p.2 := hp.2
    have hnn : 0 ≤ (1 - p.1) * p.2 := mul_nonneg (by linarith) (by linarith)
    linarith
  have h4 : Continuous (fun p : ℝ × ℝ ↦ p.1 * (p.2 - 2 * (Real.sqrt 5 - 1))) :=
    continuous_fst.mul (continuous_snd.sub continuous_const)
  have heq : (fun p : ℝ × ℝ ↦ caseThreeF p.1 p.2) =
      fun p ↦ (1 - p.1) * ((3 - 2 * p.1) * p.2 + 2 * p.1) -
        (1 - p.1) * (4 * p.1 / p.2) -
        (1 - p.1) * (2 * p.1 / ((1 - p.1) * p.2 + 2 * p.1)) +
        p.1 * (p.2 - 2 * (Real.sqrt 5 - 1)) := by
    ext p; dsimp [caseThreeF]; ring
  rw [heq]
  exact (((h1.continuousOn.sub ((continuous_const.sub continuous_fst).continuousOn.mul h2)).sub
    ((continuous_const.sub continuous_fst).continuousOn.mul h3)).add h4.continuousOn)

private lemma caseThreeF_half_neg {μ : ℝ} (hμ : μ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    caseThreeF μ (1 / 2) < 0 := by
  have hx₀_gt2 : 2 < 2 * (Real.sqrt 5 - 1) := by linarith [sqrt_five_gt_two]
  have hw_pos : 0 < (1 - μ) * (1 / 2) + 2 * μ := by linarith [hμ.1, hμ.2]
  have hdiv_nn : 0 ≤ 2 * μ / ((1 - μ) * (1 / 2) + 2 * μ) :=
    div_nonneg (by linarith [hμ.1]) (le_of_lt hw_pos)
  have hbr_np : (3 - 2 * μ) * (1 / 2) + 2 * μ - 4 * μ / (1 / 2) -
      2 * μ / ((1 - μ) * (1 / 2) + 2 * μ) ≤ 0 := by
    linarith [hμ.1]
  have ht1 : (1 - μ) * ((3 - 2 * μ) * (1 / 2) + 2 * μ - 4 * μ / (1 / 2) -
      2 * μ / ((1 - μ) * (1 / 2) + 2 * μ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hμ.2]) hbr_np
  have ht2 : μ * (1 / 2 - 2 * (Real.sqrt 5 - 1)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hμ.1]) (by linarith)
  dsimp [caseThreeF]
  linarith

private lemma caseThreeF_x₀_nonneg {μ : ℝ} (hμ : μ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    0 ≤ caseThreeF μ (2 * (Real.sqrt 5 - 1)) := by
  have hμ1 : (1 / 2 : ℝ) ≤ μ := hμ.1
  have hμ2 : μ ≤ 1 := hμ.2
  let x₀ : ℝ := 2 * (Real.sqrt 5 - 1)
  have hx₀_gt2 : 2 < x₀ := by dsimp [x₀]; linarith [sqrt_five_gt_two]
  have hdiv1 : 4 * μ / x₀ ≤ 2 * μ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hw_ge2 : 2 ≤ (1 - μ) * x₀ + 2 * μ := by nlinarith
  have hdiv2 : 2 * μ / ((1 - μ) * x₀ + 2 * μ) ≤ μ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hlin : 4 ≤ (3 - 2 * μ) * x₀ + 2 * μ := by nlinarith
  have hbr : 0 ≤ (3 - 2 * μ) * x₀ + 2 * μ - 4 * μ / x₀ -
      2 * μ / ((1 - μ) * x₀ + 2 * μ) := by
    linarith
  dsimp [caseThreeF]
  change 0 ≤ (1 - μ) * ((3 - 2 * μ) * x₀ + 2 * μ - 4 * μ / x₀ -
      2 * μ / ((1 - μ) * x₀ + 2 * μ)) + μ * (x₀ - x₀)
  have hm : 0 ≤ (1 - μ) * ((3 - 2 * μ) * x₀ + 2 * μ - 4 * μ / x₀ -
      2 * μ / ((1 - μ) * x₀ + 2 * μ)) :=
    mul_nonneg (by linarith) hbr
  linarith

private lemma exists_root_caseThreeF {μ : ℝ} (hμ : μ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    ∃ x ∈ Set.Icc (1 / 2 : ℝ) (2 * (Real.sqrt 5 - 1)), caseThreeF μ x = 0 := by
  have hx₀_gt2 : 2 < 2 * (Real.sqrt 5 - 1) := by linarith [sqrt_five_gt_two]
  have hcont : ContinuousOn (caseThreeF μ) (Set.Icc (1 / 2 : ℝ) (2 * (Real.sqrt 5 - 1))) :=
    caseThreeF_continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨hμ, hx.1⟩
  exact intermediate_value_Icc (by linarith) hcont
    ⟨le_of_lt (caseThreeF_half_neg hμ), caseThreeF_x₀_nonneg hμ⟩

private noncomputable def caseThreeRootX (μ : ℝ) : ℝ :=
  if h : μ ∈ Set.Icc (1 / 2 : ℝ) 1 then Classical.choose (exists_root_caseThreeF h) else 0

private lemma caseThreeRootX_spec {μ : ℝ} (hμ : μ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    caseThreeRootX μ ∈ Set.Icc (1 / 2 : ℝ) (2 * (Real.sqrt 5 - 1)) ∧
      caseThreeF μ (caseThreeRootX μ) = 0 := by
  simp only [caseThreeRootX, hμ, ↓reduceDIte]
  exact Classical.choose_spec (exists_root_caseThreeF hμ)

private lemma caseThreeRootX_eq_of_eq_zero {μ x : ℝ} (hμ : μ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hx : x ∈ Set.Icc (1 / 2 : ℝ) (2 * (Real.sqrt 5 - 1))) (hfx : caseThreeF μ x = 0) :
    caseThreeRootX μ = x := by
  rcases caseThreeRootX_spec hμ with ⟨hr_mem, hfr⟩
  have h1 : (1 / 2 : ℝ) ≤ caseThreeRootX μ := hr_mem.1
  have h2 : (1 / 2 : ℝ) ≤ x := hx.1
  have hmono := caseThreeF_strictMonoOn hμ
  rcases lt_trichotomy (caseThreeRootX μ) x with hlt | heq | hgt
  · have hstrict := hmono (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hlt
    linarith
  · exact heq
  · have hstrict := hmono (Set.mem_Ioi.mpr (by linarith)) (Set.mem_Ioi.mpr (by linarith)) hgt
    linarith

private lemma caseThreeRootX_one : caseThreeRootX 1 = 2 * (Real.sqrt 5 - 1) := by
  have hx₀_gt2 : 2 < 2 * (Real.sqrt 5 - 1) := by linarith [sqrt_five_gt_two]
  refine caseThreeRootX_eq_of_eq_zero ⟨by norm_num, le_rfl⟩ ⟨by linarith, le_rfl⟩ ?_
  simp [caseThreeF]

private lemma caseThreeRootX_half : caseThreeRootX (1 / 2) = Real.sqrt 5 - 1 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt2 : 2 < Real.sqrt 5 := sqrt_five_gt_two
  refine caseThreeRootX_eq_of_eq_zero ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ ?_
  dsimp [caseThreeF]
  have h1 : Real.sqrt 5 - 1 ≠ 0 := by linarith
  have h2 : 1 + Real.sqrt 5 ≠ 0 := by linarith
  rw [show (1 - (1 / 2 : ℝ)) * (Real.sqrt 5 - 1) + 2 * (1 / 2) = (1 + Real.sqrt 5) / 2 by ring]
  field_simp [h1, h2]
  linear_combination (2 * Real.sqrt 5) * hsq5

private lemma continuousOn_caseThreeRootX :
    ContinuousOn caseThreeRootX (Set.Icc (1 / 2 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_seqContinuous.mpr fun u μ hlim ↦ ?_
  by_contra hnot
  rcases not_tendsto_iff_exists_frequently_notMem.mp hnot with ⟨U, hU_nhds, hfreq⟩
  rcases mem_nhds_iff.mp hU_nhds with ⟨V, hV_sub, hV_open, hμ_memV⟩
  have hfreqV : ∃ᶠ n in atTop, caseThreeRootX (u n).1 ∉ V :=
    hfreq.mono fun _ h hn ↦ h (hV_sub hn)
  obtain ⟨φ, hφ_mono, hφ_out⟩ := extraction_of_frequently_atTop hfreqV
  let K : Set ℝ := Set.Icc (1 / 2 : ℝ) (2 * (Real.sqrt 5 - 1))
  have hK_mem : ∀ k, caseThreeRootX (u (φ k)).1 ∈ K := fun k ↦
    (caseThreeRootX_spec (u (φ k)).2).1
  obtain ⟨xbar, hxbar_mem, ψ, hψ_mono, hx_lim⟩ := isCompact_Icc.tendsto_subseq hK_mem
  have hu_lim : Tendsto (fun k ↦ (u (φ (ψ k))).1) atTop (𝓝 μ.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (hlim.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop))
  have hxbar_ge : (1 / 2 : ℝ) ≤ xbar := hxbar_mem.1
  have hμ1 : (1 / 2 : ℝ) ≤ μ.1 := μ.2.1
  have hμ2 : μ.1 ≤ 1 := μ.2.2
  have hf_lim : Tendsto (fun k ↦ caseThreeF (u (φ (ψ k))).1 (caseThreeRootX (u (φ (ψ k))).1))
      atTop (𝓝 (caseThreeF μ.1 xbar)) := by
    have hmem_pt : (μ.1, xbar) ∈ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Ici (1 / 2 : ℝ) :=
      Set.mem_prod.mpr ⟨Set.mem_Icc.mpr ⟨hμ1, hμ2⟩, Set.mem_Ici.mpr hxbar_ge⟩
    have ht_within : Tendsto (fun k ↦ ((u (φ (ψ k))).1, caseThreeRootX (u (φ (ψ k))).1))
        atTop (𝓝[Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Ici (1 / 2 : ℝ)] (μ.1, xbar)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hu_lim.prodMk_nhds hx_lim)
        (Eventually.of_forall fun k ↦
          ⟨(u (φ (ψ k))).2, (caseThreeRootX_spec (u (φ (ψ k))).2).1.1⟩)
    exact (caseThreeF_continuousOn.continuousWithinAt hmem_pt).tendsto.comp ht_within
  have hf_zero : caseThreeF μ.1 xbar = 0 :=
    tendsto_nhds_unique hf_lim
      (tendsto_const_nhds.congr fun k ↦ (caseThreeRootX_spec (u (φ (ψ k))).2).2.symm)
  have hxbar_eq : caseThreeRootX μ.1 = xbar := caseThreeRootX_eq_of_eq_zero μ.2 hxbar_mem hf_zero
  have hx_lim' : Tendsto (fun k ↦ caseThreeRootX (u (φ (ψ k))).1) atTop
      (𝓝 (caseThreeRootX μ.1)) := hxbar_eq ▸ hx_lim
  rcases (hx_lim'.eventually (hV_open.mem_nhds hμ_memV)).exists with ⟨k, hk⟩
  exact hφ_out (ψ k) hk

private lemma caseThreeRootZ2_pos {μ : ℝ} (hμ : μ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    let x := caseThreeRootX μ
    let w := (1 - μ) * x + 2 * μ
    0 < 2 * μ / w - (1 - μ) * x := by
  intro x w
  have hμ_Icc : μ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hμ.1, le_of_lt hμ.2⟩
  have h1μ_pos : 0 < 1 - μ := sub_pos.mpr hμ.2
  have hμ_pos : 0 < μ := by linarith [hμ.1]
  let u : ℝ := Real.sqrt (μ ^ 2 + 2 * μ) - μ
  have hrad_nn : 0 ≤ μ ^ 2 + 2 * μ := by positivity
  have husq : u ^ 2 + 2 * μ * u = 2 * μ := by
    have hsq : Real.sqrt (μ ^ 2 + 2 * μ) ^ 2 = μ ^ 2 + 2 * μ := Real.sq_sqrt hrad_nn
    dsimp [u]; linear_combination hsq
  have hu_pos : 0 < u := by
    have hlt : μ < Real.sqrt (μ ^ 2 + 2 * μ) := by
      conv_lhs => rw [← Real.sqrt_sq (le_of_lt hμ_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith)
    dsimp [u]; linarith
  have hu_gt : (Real.sqrt 5 - 1) / 2 < u := by
    let u₀ : ℝ := (Real.sqrt 5 - 1) / 2
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_lt3 : Real.sqrt 5 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hu₀_sq : u₀ ^ 2 = 1 - u₀ := by dsimp [u₀]; linear_combination (1 / 4 : ℝ) * hsq5
    have hu₀_lt1 : u₀ < 1 := by dsimp [u₀]; linarith
    have hquad_neg : u₀ ^ 2 + 2 * μ * u₀ - 2 * μ < 0 := by
      have hid : u₀ ^ 2 + 2 * μ * u₀ - 2 * μ = (1 - 2 * μ) * (1 - u₀) := by linarith
      rw [hid]
      exact mul_neg_of_neg_of_pos (by linarith [hμ.1]) (by linarith)
    have hrad_gt : (u₀ + μ) ^ 2 < μ ^ 2 + 2 * μ := by linarith
    have hlt_sqrt : u₀ + μ < Real.sqrt (μ ^ 2 + 2 * μ) := by
      have hnn : 0 ≤ u₀ + μ := by
        have hs1 : (1 : ℝ) ≤ Real.sqrt 5 := by linarith [sqrt_five_gt_two]
        dsimp [u₀]; linarith
      conv_lhs => rw [← Real.sqrt_sq hnn]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hrad_gt
    dsimp [u, u₀] at *; linarith
  let y : ℝ := u / (1 - μ)
  have hy_pos : 0 < y := div_pos hu_pos h1μ_pos
  have hf_y_pos : 0 < (1 - μ) * caseThreeF μ y := by
    let t : ℝ := 1 - μ
    let x₀ : ℝ := 2 * (Real.sqrt 5 - 1)
    have ht_pos : 0 < t := h1μ_pos
    have ht_half : t < 1 / 2 := by dsimp [t]; linarith [hμ.1]
    have hx₀_eq : x₀ = 4 * ((Real.sqrt 5 - 1) / 2) := by dsimp [x₀]; ring
    have hx₀_pos : 0 < x₀ := by dsimp [x₀]; linarith [sqrt_five_gt_two]
    have h4μ_y : 4 * μ / y = 2 * (1 - μ) * (2 * μ + u) := by
      have hy_ne : y ≠ 0 := ne_of_gt hy_pos
      have hu_ne : u ≠ 0 := ne_of_gt hu_pos
      have h1μ_ne : 1 - μ ≠ 0 := ne_of_gt h1μ_pos
      dsimp [y]
      field_simp [hu_ne, h1μ_ne]
      linarith [husq]
    have h2μ_w : 2 * μ / ((1 - μ) * y + 2 * μ) = u := by
      have h1μ_ne : 1 - μ ≠ 0 := ne_of_gt h1μ_pos
      have hw_ne : (1 - μ) * y + 2 * μ ≠ 0 := by
        have : (1 - μ) * y = u := mul_div_cancel₀ u h1μ_ne
        linarith
      rw [div_eq_iff hw_ne]
      have : (1 - μ) * y = u := mul_div_cancel₀ u h1μ_ne
      rw [this]
      linarith [husq]
    have h1μ_ne : 1 - μ ≠ 0 := ne_of_gt h1μ_pos
    have hid_exact : (1 - μ) * caseThreeF μ y =
        (1 + t ^ 2 - 2 * t ^ 3) * u + 2 * t ^ 2 * μ * (1 - 2 * t) - μ * t * x₀ := by
      dsimp [caseThreeF]
      change (1 - μ) * ((1 - μ) * ((3 - 2 * μ) * y + 2 * μ - 4 * μ / y -
          2 * μ / ((1 - μ) * y + 2 * μ)) + μ * (y - x₀)) = _
      rw [h4μ_y, h2μ_w]
      have hyu : (1 - μ) * y = u := mul_div_cancel₀ u h1μ_ne
      have hμ_t : μ = 1 - t := by dsimp [t]; ring
      have h1μ_t : 1 - μ = t := rfl
      calc (1 - μ) * ((1 - μ) * ((3 - 2 * μ) * y + 2 * μ - 2 * (1 - μ) * (2 * μ + u) - u) +
              μ * (y - x₀))
          = (1 - μ) * (3 - 2 * μ) * ((1 - μ) * y) + (1 - μ) ^ 2 * (2 * μ) -
              (1 - μ) ^ 2 * (2 * (1 - μ) * (2 * μ + u)) - (1 - μ) ^ 2 * u +
              μ * ((1 - μ) * y) - μ * (1 - μ) * x₀ := by ring
        _ = (1 - μ) * (3 - 2 * μ) * u + (1 - μ) ^ 2 * (2 * μ) -
              (1 - μ) ^ 2 * (2 * (1 - μ) * (2 * μ + u)) - (1 - μ) ^ 2 * u +
              μ * u - μ * (1 - μ) * x₀ := by rw [hyu]
        _ = (1 + t ^ 2 - 2 * t ^ 3) * u + 2 * t ^ 2 * μ * (1 - 2 * t) - μ * t * x₀ := by
              rw [h1μ_t, hμ_t]; ring
    have hcoeff_pos : 0 < 1 + t ^ 2 - 2 * t ^ 3 := by
      have : 2 * t ^ 3 < 1 := by nlinarith
      linarith [sq_nonneg t]
    have hrem_pos : 0 < 2 * t ^ 2 * μ * (1 - 2 * t) := by
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have h12t_pos : 0 < 1 - 2 * t := by linarith
      positivity
    have hcore_nn : 0 ≤ (1 + t ^ 2 - 2 * t ^ 3) * u - μ * t * x₀ := by
      have hu_ge : x₀ / 4 < u := by rw [hx₀_eq]; linarith
      have hid2 : (1 + t ^ 2 - 2 * t ^ 3) * (x₀ / 4) - μ * t * x₀ =
          (1 - 2 * t) * (1 - t) ^ 2 * (x₀ / 4) := by
        have hμ_t : μ = 1 - t := by dsimp [t]; ring
        rw [hμ_t]; ring
      have hprod_nn : 0 ≤ (1 - 2 * t) * (1 - t) ^ 2 * (x₀ / 4) := by
        have h1 : 0 ≤ 1 - 2 * t := by linarith
        have h2 : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
        have h3 : 0 ≤ x₀ / 4 := by linarith
        positivity
      nlinarith
    linarith
  have hfy_pos : 0 < caseThreeF μ y := pos_of_mul_pos_right hf_y_pos (le_of_lt h1μ_pos)
  have hx_lt_y : x < y := by
    by_contra hle
    have hle' : y ≤ x := not_lt.mp hle
    rcases lt_or_eq_of_le hle' with hlt | heq
    · have hx_pos' : 0 < x := by linarith [(caseThreeRootX_spec hμ_Icc).1.1]
      have hst := caseThreeF_strictMonoOn hμ_Icc (Set.mem_Ioi.mpr hy_pos)
        (Set.mem_Ioi.mpr hx_pos') hlt
      linarith [(caseThreeRootX_spec hμ_Icc).2]
    · have hfx : caseThreeF μ x = 0 := (caseThreeRootX_spec hμ_Icc).2
      change caseThreeF μ (caseThreeRootX μ) = 0 at hfx
      have heq' : y = caseThreeRootX μ := heq
      rw [← heq'] at hfx
      linarith
  have hw_pos : 0 < w := by
    have hnn : 0 ≤ (1 - μ) * x :=
      mul_nonneg (le_of_lt h1μ_pos) (by linarith [(caseThreeRootX_spec hμ_Icc).1.1])
    dsimp [w]; linarith
  have h1μx_lt : (1 - μ) * x < u := by
    have h1 : (1 - μ) * x < (1 - μ) * y := mul_lt_mul_of_pos_left hx_lt_y h1μ_pos
    have h2 : (1 - μ) * y = u := mul_div_cancel₀ u (ne_of_gt h1μ_pos)
    linarith
  have h1μx_nn : 0 ≤ (1 - μ) * x :=
    mul_nonneg (le_of_lt h1μ_pos) (by linarith [(caseThreeRootX_spec hμ_Icc).1.1])
  have hquad_lt : ((1 - μ) * x) ^ 2 + 2 * μ * ((1 - μ) * x) < 2 * μ := by
    nlinarith [husq]
  have hnum_pos : 0 < 2 * μ - (1 - μ) * x * w := by
    dsimp [w]
    linarith
  have heq_div : 2 * μ / w - (1 - μ) * x = (2 * μ - (1 - μ) * x * w) / w := by
    field_simp [ne_of_gt hw_pos]
  rw [heq_div]
  exact div_pos hnum_pos hw_pos

/-- `(counterexampleLimit, 1 / 2)` lies in the topological closure of the connected homotopy path
`homotopyCurve counterexampleTensor 0 counterexampleInit`. -/
theorem counterexampleLimit_mem_closure_homotopyCurve :
    (counterexampleLimit, (1 / 2 : ℝ)) ∈
      closure (homotopyCurve counterexampleTensor 0 counterexampleInit) := by
  let xFn : ℝ → ℝ := caseThreeRootX
  let wFn : ℝ → ℝ := fun μ ↦ (1 - μ) * xFn μ + 2 * μ
  let z1Fn : ℝ → ℝ := fun μ ↦ 4 * μ / xFn μ
  let z2Fn : ℝ → ℝ := fun μ ↦ 2 * μ / wFn μ - (1 - μ) * xFn μ
  let γ : ℝ → StateSpace (Fin 1) × ℝ := fun μ ↦
    ((fun _ ↦ xFn μ, fun _ ↦ wFn μ, fun _ ↦ z1Fn μ, fun _ ↦ z2Fn μ), μ)
  have hx_cont : ContinuousOn xFn (Set.Icc (1 / 2 : ℝ) 1) := continuousOn_caseThreeRootX
  have hw_cont : ContinuousOn wFn (Set.Icc (1 / 2 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).continuousOn.mul hx_cont).add
      (continuous_const.mul continuous_id).continuousOn
  have hz1_cont : ContinuousOn z1Fn (Set.Icc (1 / 2 : ℝ) 1) := by
    refine (continuous_const.mul continuous_id).continuousOn.div hx_cont fun μ hμ ↦ ?_
    linarith [(caseThreeRootX_spec hμ).1.1]
  have hz2_cont : ContinuousOn z2Fn (Set.Icc (1 / 2 : ℝ) 1) := by
    refine ((continuous_const.mul continuous_id).continuousOn.div hw_cont fun μ hμ ↦ ?_).sub
      ((continuous_const.sub continuous_id).continuousOn.mul hx_cont)
    have hnn : 0 ≤ (1 - μ) * xFn μ :=
      mul_nonneg (by linarith [hμ.2]) (by linarith [(caseThreeRootX_spec hμ).1.1])
    linarith [hμ.1]
  have hpi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Set.Icc (1 / 2 : ℝ) 1) →
      ContinuousOn (fun μ ↦ fun _ : Fin 1 ↦ f μ) (Set.Icc (1 / 2 : ℝ) 1) := fun hf ↦
    continuousOn_pi.mpr fun _ ↦ hf
  have hγ_cont : ContinuousOn γ (Set.Icc (1 / 2 : ℝ) 1) :=
    ((hpi hx_cont).prodMk ((hpi hw_cont).prodMk
      ((hpi hz1_cont).prodMk (hpi hz2_cont)))).prodMk continuous_id.continuousOn
  have hγ_one : γ 1 = (counterexampleInit, (1 : ℝ)) := by
    dsimp [γ, xFn, wFn, z1Fn, z2Fn]
    rw [counterexampleInit_def, caseThreeRootX_one]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h1' : 2 * (Real.sqrt 5 - 1) ≠ 0 := by linarith [sqrt_five_gt_two]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl
    · exact funext fun _ ↦ rfl
    · exact funext fun _ ↦ by ring
    · exact funext fun _ ↦ by
        rw [div_eq_div_iff h1' (by norm_num)]
        linear_combination -2 * hsq5
    · exact funext fun _ ↦ by norm_num
  have hγ_half : γ (1 / 2) = (counterexampleLimit, (1 / 2 : ℝ)) := by
    dsimp [γ, xFn, wFn, z1Fn, z2Fn]
    rw [counterexampleLimit_def, caseThreeRootX_half]
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h1 : Real.sqrt 5 - 1 ≠ 0 := by linarith [sqrt_five_gt_two]
    have h2 : 1 + Real.sqrt 5 ≠ 0 := by linarith [sqrt_five_gt_two]
    refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) rfl
    · exact funext fun _ ↦ rfl
    · exact funext fun _ ↦ by ring
    · exact funext fun _ ↦ by
        rw [div_eq_div_iff h1 (by norm_num)]
        linear_combination -hsq5
    · exact funext fun _ ↦ by
        rw [show (1 - (1 / 2 : ℝ)) * (Real.sqrt 5 - 1) + 2 * (1 / 2) =
            (1 + Real.sqrt 5) / 2 by ring]
        have hdiv : 2 * (1 / 2 : ℝ) / ((1 + Real.sqrt 5) / 2) = (Real.sqrt 5 - 1) / 2 := by
          rw [div_eq_div_iff (by positivity) (by norm_num)]
          linear_combination -(1 / 2 : ℝ) * hsq5
        rw [hdiv]
        ring
  have hγ_zero : ∀ μ ∈ Set.Ioc (1 / 2 : ℝ) 1,
      γ μ ∈ homotopyZeroSet counterexampleTensor 0 counterexampleInit := by
    intro μ hμ
    have hμ_Icc : μ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hμ.1, hμ.2⟩
    have hx_pos : 0 < xFn μ := by linarith [(caseThreeRootX_spec hμ_Icc).1.1]
    have hw_pos : 0 < wFn μ := by
      have hnn : 0 ≤ (1 - μ) * xFn μ := mul_nonneg (by linarith [hμ.2]) (le_of_lt hx_pos)
      dsimp [wFn]; linarith [hμ.1]
    have hz1_pos : 0 < z1Fn μ := div_pos (by linarith [hμ.1]) hx_pos
    have hz2_pos : 0 < z2Fn μ := by
      by_cases hμ_lt : μ < 1
      · exact caseThreeRootZ2_pos ⟨hμ.1, hμ_lt⟩
      · have hμ1 : μ = 1 := le_antisymm hμ.2 (not_lt.mp hμ_lt)
        subst hμ1
        have hw1 : wFn 1 = 2 := by dsimp [wFn]; ring
        dsimp [z2Fn]
        rw [hw1]
        norm_num
    have hint : (γ μ).1 ∈ interiorDomain (Fin 1) :=
      mem_interiorDomain.mpr
        ⟨fun _ ↦ hx_pos, fun _ ↦ hw_pos, fun _ ↦ hz1_pos, fun _ ↦ hz2_pos⟩
    have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hfun : homotopyFun 2 counterexampleTensor 0 (γ μ).1 counterexampleInit μ = 0 := by
      rw [homotopyFun_eq_zero_iff]
      refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;>
        rw [Subsingleton.elim i 0]
      · simp only [homotopyFun₁_apply, mulVec, dotProduct, Matrix.transpose_apply,
          tensorMulMat_counterexampleTensor, Fin.sum_univ_one, Pi.sub_apply,
          one_mul, Nat.cast_ofNat, Pi.zero_apply, counterexampleInit_def, γ]
        have hf := (caseThreeRootX_spec hμ_Icc).2
        dsimp [caseThreeF, xFn] at hf
        have h1 : (1 - μ) * (wFn μ - z1Fn μ + (xFn μ - z2Fn μ)) +
            μ * (xFn μ - 2 * (Real.sqrt 5 - 1)) = caseThreeF μ (xFn μ) := by
          dsimp [caseThreeF, wFn, z1Fn, z2Fn]
          ring
        linarith
      · simp only [homotopyFun₂_apply, counterexampleInit_def, Pi.zero_apply, γ, z1Fn]
        have hx_ne : xFn μ ≠ 0 := ne_of_gt hx_pos
        field_simp [hx_ne]
        linear_combination -μ * hsq5
      · simp only [homotopyFun₃_apply, counterexampleInit_def, Pi.zero_apply, γ, z2Fn]
        have hw_ne : wFn μ ≠ 0 := ne_of_gt hw_pos
        field_simp [hw_ne]
        dsimp [wFn]
        ring
      · simp only [homotopyFun₄_apply, tensorMulVec_counterexampleTensor, Pi.zero_apply, add_zero,
          counterexampleInit_def, γ, wFn]
        ring
    exact (mem_homotopyZeroSet counterexampleTensor 0 counterexampleInit (γ μ)).mpr
      ⟨hint, ⟨by linarith [hμ.1], hμ.2⟩, hfun⟩
  have hγ_curve : γ '' Set.Ioc (1 / 2 : ℝ) 1 ⊆
      homotopyCurve counterexampleTensor 0 counterexampleInit := by
    have hconn_Ioc : IsConnected (Set.Ioc (1 / 2 : ℝ) 1) :=
      (convex_Ioc (1 / 2 : ℝ) 1).isConnected ⟨1, by norm_num, le_rfl⟩
    have hconn : IsConnected (γ '' Set.Ioc (1 / 2 : ℝ) 1) :=
      hconn_Ioc.image γ (hγ_cont.mono Ioc_subset_Icc_self)
    refine hconn.isPreconnected.subset_connectedComponentIn
      ⟨1, ⟨by norm_num, le_rfl⟩, hγ_one⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hγ_zero μ hμ
  have hlim_cl : (1 / 2 : ℝ) ∈ closure (Set.Ioc (1 / 2 : ℝ) 1) := by
    rw [closure_Ioc (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    exact Set.left_mem_Icc.mpr (by norm_num)
  have hcont_within : ContinuousWithinAt γ (Set.Ioc (1 / 2 : ℝ) 1) (1 / 2) :=
    (hγ_cont.continuousWithinAt (Set.left_mem_Icc.mpr (by norm_num))).mono Ioc_subset_Icc_self
  have hmem_cl : γ (1 / 2) ∈ closure (γ '' Set.Ioc (1 / 2 : ℝ) 1) :=
    hcont_within.mem_closure_image hlim_cl
  rw [← hγ_half]
  exact closure_mono hγ_curve hmem_cl

/-- **Complete counterexample to unguarded boundary exclusion at interior `μ ∈ (0, 1)`**:
even when `A` is an `R₀`-tensor, `v₀ ∈ interiorDomain (Fin 1)`, `homotopyZeroSet A 0 v₀` is
bounded, and `0` is a regular value of `H_{v₀}` on `homotopyOpenDomain (Fin 1)`, the connected
homotopy path `homotopyCurve A 0 v₀` admits a limit point
`(v̄, μ̄) ∈ frontierDomain (Fin 1) × (0, 1)` with `z̄₂ = 0`. -/
theorem exists_regular_bounded_frontier_limitPoint_in_homotopyCurve :
    ∃ (A : (Fin 2 → Fin 1) → ℝ) (q : Fin 1 → ℝ) (v₀ vBar : StateSpace (Fin 1)) (muBar : ℝ),
      Complementarity.IsR0Tensor A ∧
        v₀ ∈ interiorDomain (Fin 1) ∧
        Bornology.IsBounded (homotopyZeroSet A q v₀) ∧
        TauCeti.IsRegularValue 𝓘(ℝ, StateSpace (Fin 1) × ℝ) 𝓘(ℝ, StateSpace (Fin 1))
          (fun p : homotopyOpenDomain (Fin 1) ↦ homotopyFun 2 A q p.1.1 v₀ p.1.2) 0 ∧
        vBar ∈ frontierDomain (Fin 1) ∧
        muBar ∈ Set.Ioo (0 : ℝ) 1 ∧
        (vBar, muBar) ∈ closure (homotopyCurve A q v₀) :=
  ⟨counterexampleTensor, 0, counterexampleInit, counterexampleLimit, 1 / 2,
    isR0Tensor_counterexampleTensor, counterexampleInit_mem_interiorDomain,
    isBounded_homotopyZeroSet_counterexampleCaseThree, isRegularValue_counterexampleCaseThree,
    counterexampleLimit_mem_frontierDomain, by norm_num,
    counterexampleLimit_mem_closure_homotopyCurve⟩

end Papers.arxiv_2205_02042
