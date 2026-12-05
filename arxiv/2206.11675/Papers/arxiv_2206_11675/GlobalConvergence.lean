module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_11675.Convexification
public import Papers.arxiv_2206_11675.CoeffReconstruction

/-!
# Global Uniqueness, Accuracy, and Gradient-Descent Convergence (Theorems 4.3, 4.4, and 4.5)

This module formalizes **Theorem 4.3**, **Theorem 4.4**, and **Theorem 4.5** for
`arXiv:2206.11675v1` (`TRv4.tex`, Section 4), proved under standard Lean axioms:

1. **Theorem 4.3 (`theorem4_3`, `theorem4_3_h0`)**: uniqueness of the semi-discrete solution pair
   `(W^h, a^h)` satisfying `(3.42)`--`(3.43)` and `(3.48)` when `a ≥ a₀`.
2. **Theorem 4.4 (`rteConvexityThreshold2`, `theorem4_4_at_threshold2`, `theorem4_4`,
   `theorem4_4_ball`, `theorem4_4_third`)**: global noise-level accuracy `(4.16)`--`(4.17)` for
   `W_{min, λ₂}^h` and `a_{min}^h`.
3. **Theorem 4.5 (`theorem4_5`, `theorem4_5_third_margin`)**: global geometric convergence of
   fixed-step gradient descent `(4.18)`--`(4.22)` from any `W₀^h ∈ B(R/3, P^h)`.

Counterexamples to boundaryless uniqueness and unscaled `(4.22)`, together with a joint
intended-domain non-vacuity realization, are formalized in
`Papers.«arxiv-2206.11675».GlobalConvergenceCounterexamples`.

## Source correspondence & errata

* `arXiv:2206.11675v1`, Section 4 (`(4.100)`--`(4.22)`).
* Both Theorem 4.3 and `(4.22)` print `L_N^{2,h}` for scalar `a^h` (here
  `SemiDiscreteL2 1 n m a b`), the paper reuses `C_3` for the accuracy constant `C_acc ≥ 1`, and
  `(4.22)` omits the Lipschitz factor `C_a` multiplying `θ^k ‖W₀ - W_min‖`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Metric Set
open scoped Topology Interval InnerProductSpace ENNReal

namespace Papers.arxiv_2206_11675

open TauCeti

/-! ### Section 1: Theorem 4.3 (Uniqueness of Semi-Discrete CIP Solution) -/

section Theorem43

/-- **Theorem 4.3** (`TRv4.tex:1378-1382`, `(3.42)`--`(3.43)` + `(3.48)`):
for `a ≥ rteInvertibilityThreshold A d N`, there exists at most one pair `(W, a)` with
`IsSemiDiscreteRTESolution ... P W` and `a = rteReconstructCoeff ... W`. -/
theorem theorem4_3 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A)
    (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    {h : ℝ} (hh : 0 < h) (P : SemiDiscreteBoundaryTrace N n m a b)
    {W₁ W₂ : SemiDiscreteH1 N n m a b} {a₁ a₂ : SemiDiscreteL2 1 n m a b}
    (hW₁ : IsSemiDiscreteRTESolution hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h P W₁)
    (hW₂ : IsSemiDiscreteRTESolution hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h P W₂)
    (ha₁ : a₁ = rteReconstructCoeff n m A a b d N hm hn hA.le
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h W₁)
    (ha₂ : a₂ = rteReconstructCoeff n m A a b d N hm hn hA.le
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h W₂) :
    W₁ = W₂ ∧ a₁ = a₂ := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  let R : ℝ := max (semiDiscreteH1Norm hm h W₁) (semiDiscreteH1Norm hm h W₂)
  have hR : 0 ≤ R := (semiDiscreteH1Norm_nonneg hm h W₁).trans (le_max_left _ _)
  let lam : ℝ := rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h h R hh
    le_rfl hR
  have hres₁ : rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h W₁ = 0 :=
    (isSemiDiscreteRTESolution_iff hm hn hA ha_pos hab hd μs hμ K hK h P W₁).mp hW₁ |>.1
  have htr₁ : semiDiscreteTrace hm hab W₁ = P :=
    (isSemiDiscreteRTESolution_iff hm hn hA ha_pos hab hd μs hμ K hK h P W₁).mp hW₁ |>.2
  have hres₂ : rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h W₂ = 0 :=
    (isSemiDiscreteRTESolution_iff hm hn hA ha_pos hab hd μs hμ K hK h P W₂).mp hW₂ |>.1
  have htr₂ : semiDiscreteTrace hm hab W₂ = P :=
    (isSemiDiscreteRTESolution_iff hm hn hA ha_pos hab hd μs hμ K hK h P W₂).mp hW₂ |>.2
  have hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂ := htr₁.trans htr₂.symm
  have hJ₁ : rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam W₁ = 0 :=
    (rteCostFunctional_eq_zero_iff hm hn hA ha_pos hab hd μs hμ K hK h lam W₁).mpr hres₁
  have hJ₂ : rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam W₂ = 0 :=
    (rteCostFunctional_eq_zero_iff hm hn hA ha_pos hab hd μs hμ K hK h lam W₂).mpr hres₂
  have hg₁ : rteCostGrad n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam W₁ = 0 := by
    rw [rteCostGrad_def, hres₁, map_zero, map_zero, smul_zero]
  have hconv := rteCostFunctional_stronglyConvex_of_norm_le hm hn hA hab hd ha hμ hK hh le_rfl
    hR (le_rfl : lam ≤ lam) (le_max_left _ _) (le_max_right _ _) hP
  rw [hJ₁, hJ₂, hg₁, inner_zero_left, sub_zero, sub_zero] at hconv
  have hκ : 0 < rteStrongConvexityConst A d N * Real.exp (2 * lam * a) :=
    mul_pos (rteStrongConvexityConst_pos A d N) (Real.exp_pos _)
  have hnorm0 : semiDiscreteH1Norm hm h (W₂ - W₁) = 0 := by
    have hsq0 : semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hconv hκ
    exact sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
  have hu0 : semiDiscreteDiffToH10 hm hab h hP = 0 := by
    apply norm_eq_zero.mp
    rw [norm_semiDiscreteDiffToH10 hm hab h hP, hnorm0]
  have hW_sub : W₂ - W₁ = 0 := by
    rw [← semiDiscreteDiffToH10_toH1 hm hab h hP, hu0, map_zero]
  have hW_eq : W₁ = W₂ := (sub_eq_zero.mp hW_sub).symm
  exact ⟨hW_eq, by rw [ha₁, ha₂, hW_eq]⟩

/-- Variant of `theorem4_3` taking `0 < h0 ≤ h`. -/
theorem theorem4_3_h0 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A)
    (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (P : SemiDiscreteBoundaryTrace N n m a b)
    {W₁ W₂ : SemiDiscreteH1 N n m a b} {a₁ a₂ : SemiDiscreteL2 1 n m a b}
    (hW₁ : IsSemiDiscreteRTESolution hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h P W₁)
    (hW₂ : IsSemiDiscreteRTESolution hm hn hA
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h P W₂)
    (ha₁ : a₁ = rteReconstructCoeff n m A a b d N hm hn hA.le
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h W₁)
    (ha₂ : a₂ = rteReconstructCoeff n m A a b d N hm hn hA.le
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h W₂) :
    W₁ = W₂ ∧ a₁ = a₂ :=
  theorem4_3 hm hn hA hab hd ha hμ hK (hh0.trans_le hh) P hW₁ hW₂ ha₁ ha₂

end Theorem43

/-! ### Section 2: `rteConvexityThreshold2` and Theorem 4.4 (Global Accuracy Estimate) -/

section Theorem44

/-- Larger Carleman convexity threshold `λ₂ = max (λ₁(R)) (λ₁(2R))` ensuring strong convexity
on both `R` and `2R` balls (`(4.160)`). -/
def rteConvexityThreshold2 (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) : ℝ :=
  max (rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR)
    (rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h (2 * R) hh0 hh
      (by linarith))

theorem rteConvexityThreshold2_def (n m : ℕ) (A a b d : ℝ) (N : ℕ) (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    (μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    (K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ)
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) :
    rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR =
      max (rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR)
        (rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h (2 * R) hh0 hh
          (by linarith)) := by
  unfold rteConvexityThreshold2; rfl

theorem rteConvexityThreshold_le_rteConvexityThreshold2 {n m : ℕ} {A a b d : ℝ} {N : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A) (hab : a < b) (hd : 0 < d)
    (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) :
    rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR ≤
      rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR := by
  rw [rteConvexityThreshold2_def]; exact le_max_left _ _

theorem one_le_rteConvexityThreshold2 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 ≤ R) :
    1 ≤ rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR :=
  (one_le_rteConvexityThreshold hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR).trans
    (rteConvexityThreshold_le_rteConvexityThreshold2 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR)

/-- Shared Theorem 4.4 accuracy conclusion for a fixed threshold `lam₂ ≥ λ₁(R)` and radius `r`. -/
abbrev Theorem44Conclusion {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R)
    (lam₂ : ℝ)
    (hlam₂ : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
      hR.le ≤ lam₂)
    (C_acc r δ : ℝ) (P : SemiDiscreteBoundaryTrace N n m a b)
    (Wstar : SemiDiscreteH1 N n m a b) : Prop :=
  ∃ hne : (semiDiscreteClosedBall hm hab h R P).Nonempty,
    let W_min := rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
      hR.le P hne lam₂ hlam₂
    let a_min := rteReconstructCoeff n m A a b d N hm hn hA.le
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
      W_min
    let astar := rteReconstructCoeff n m A a b d N hm hn hA.le
      ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
      Wstar
    W_min ∈ semiDiscreteBall hm hab h r P ∧
    semiDiscreteH1Norm hm h (W_min - Wstar) ≤ C_acc * δ ∧
    ‖a_min - astar‖ ≤ C_acc * δ

/-- **Theorem 4.4 at `lam₂ = rteConvexityThreshold2 ...`** (`TRv4.tex:1423-1446`,
`(4.16)`--`(4.17)`): for fixed `R > 0`, there exist explicit constants `C_acc ≥ 1` and `C_a > 0`
(with `C_acc` dominating `C_a * (√(C_p/κ) + 1)`) such that for every `r ≤ R`, `α > 0`, `δ ≥ 0`,
exact/noisy boundary extensions `Sstar, S`, and exact solution `Wstar` with `‖Wstar‖ ≤ r - α` and
`C_acc * δ < α`, `semiDiscreteClosedBall hm hab h R P` is nonempty, its minimizer `W_min` lies in
`semiDiscreteBall hm hab h r P`, and both `‖W_min - Wstar‖ ≤ C_acc * δ` and
`‖a_min - a*‖ ≤ C_acc * δ`. -/
theorem theorem4_4_at_threshold2 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R) :
    let lam₂ := rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
      hR.le
    let hlam₂ := rteConvexityThreshold_le_rteConvexityThreshold2 hm hn hA hab hd ha hμ hK h0 h R hh0
      hh hR.le
    ∃ C_acc ≥ (1 : ℝ), ∃ Ca > (0 : ℝ),
      ∀ {r α δ : ℝ}, r ≤ R → 0 < α → 0 ≤ δ →
      ∀ (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
        (S Sstar Wstar : SemiDiscreteH1 N n m a b),
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar →
      semiDiscreteH1Norm hm h Wstar ≤ r - α →
      semiDiscreteTrace hm hab S = P →
      semiDiscreteTrace hm hab Sstar = Pstar →
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ →
      C_acc * δ < α →
      ∃ hne : (semiDiscreteClosedBall hm hab h R P).Nonempty,
        let W_min := rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
          hR.le P hne lam₂ hlam₂
        let a_min := rteReconstructCoeff n m A a b d N hm hn hA.le
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
          W_min
        let astar := rteReconstructCoeff n m A a b d N hm hn hA.le
          ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
          Wstar
        W_min ∈ semiDiscreteBall hm hab h r P ∧
        semiDiscreteH1Norm hm h (W_min - Wstar) ≤ C_acc * δ ∧
        ‖a_min - astar‖ ≤ C_acc * δ ∧
        (∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
          semiDiscreteH1Norm hm h W₁ ≤ R → semiDiscreteH1Norm hm h W₂ ≤ R →
          ‖rteReconstructCoeff n m A a b d N hm hn hA.le
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
              W₁ -
            rteReconstructCoeff n m A a b d N hm hn hA.le
              ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
              W₂‖ ≤ Ca * semiDiscreteH1Norm hm h (W₁ - W₂)) := by
  intro lam₂ hlam₂
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  have hlam₂_nn : 0 ≤ lam₂ :=
    (rteConvexityThreshold_pos hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR.le).le.trans hlam₂
  obtain ⟨Cp, hCp_pos, hCp⟩ :=
    exists_rteCostFunctional_perturbation_bound_fixed hm hn hA ha_pos hab hd hμ hK h lam₂
      hlam₂_nn hR.le
  obtain ⟨Ca, hCa_pos, hCa⟩ :=
    exists_lip_rteReconstructCoeff hn hA.le ha_pos hab hd hμ hK.continuousOn R
  let κ : ℝ := rteStrongConvexityConst A d N * Real.exp (2 * lam₂ * a)
  have hκ_pos : 0 < κ := mul_pos (rteStrongConvexityConst_pos A d N) (Real.exp_pos _)
  let c₁ : ℝ := Real.sqrt (Cp / κ) + 1
  have hc₁_ge : 1 ≤ c₁ := by dsimp [c₁]; linarith [Real.sqrt_nonneg (Cp / κ)]
  let C_acc : ℝ := max 1 Ca * c₁
  have hC_acc_ge : 1 ≤ C_acc := by
    dsimp [C_acc]; exact one_le_mul_of_one_le_of_one_le (le_max_left 1 Ca) hc₁_ge
  have hc₁_le_C : c₁ ≤ C_acc := by
    dsimp [C_acc]; exact le_mul_of_one_le_left (by positivity) (le_max_left 1 Ca)
  have hCa_c₁_le : Ca * c₁ ≤ C_acc := by
    dsimp [C_acc]; exact mul_le_mul_of_nonneg_right (le_max_right 1 Ca) (by positivity)
  refine ⟨C_acc, hC_acc_ge, Ca, hCa_pos,
    fun {r α δ} hr hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt ↦ ?_⟩
  have hres_star :
      rteSemiDiscreteResidual n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h Wstar = 0 :=
    (isSemiDiscreteRTESolution_iff hm hn hA ha_pos hab hd μs hμ K hK h Pstar Wstar).mp hSol |>.1
  have htr_star : semiDiscreteTrace hm hab Wstar = Pstar :=
    (isSemiDiscreteRTESolution_iff hm hn hA ha_pos hab hd μs hμ K hK h Pstar Wstar).mp hSol |>.2
  have hδ_lt_α : δ < α := (le_mul_of_one_le_left hδ hC_acc_ge).trans_lt hδ_lt
  let v : SemiDiscreteH1 N n m a b := S - Sstar
  let W_tilde : SemiDiscreteH1 N n m a b := Wstar + v
  have htr_tilde : semiDiscreteTrace hm hab W_tilde = P := by
    dsimp only [W_tilde, v]
    rw [map_add, map_sub, htr_star, hS, hSstar]; abel
  have hnorm_tilde_lt : semiDiscreteH1Norm hm h W_tilde < r := by
    dsimp only [W_tilde]
    exact (semiDiscreteH1Norm_add_le hm h Wstar v).trans_lt (by linarith [hWstar, hdiff, hδ_lt_α])
  have hnorm_tilde_le : semiDiscreteH1Norm hm h W_tilde ≤ R := hnorm_tilde_lt.le.trans hr
  have hW_tilde_mem : W_tilde ∈ semiDiscreteClosedBall hm hab h R P :=
    ⟨htr_tilde, hnorm_tilde_le⟩
  have hne : (semiDiscreteClosedBall hm hab h R P).Nonempty := ⟨W_tilde, hW_tilde_mem⟩
  refine ⟨hne, ?_⟩
  intro W_min a_min astar
  have hWstar_R : semiDiscreteH1Norm hm h Wstar ≤ R := by linarith [hWstar, hr, hα]
  have hqg := rteCostMinimizer_quadratic_growth hm hn hA hab hd ha hμ hK hh0 hh hR.le P hne
    hlam₂ hW_tilde_mem
  have hJ_min_nn : 0 ≤ rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam₂
      W_min := rteCostFunctional_nonneg hm hn hA ha_pos hab hd μs hμ K hK h lam₂ W_min
  have hJ_tilde_le : rteCostFunctional n m A a b d N hm hn hA ha_pos hab hd μs hμ K hK h lam₂
      W_tilde ≤ Cp * δ ^ 2 := by
    refine (hCp Wstar v hres_star hWstar_R hnorm_tilde_le).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (semiDiscreteH1Norm_nonneg hm h v) hdiff 2)
      hCp_pos.le
  have hsq_le : semiDiscreteH1Norm hm h (W_tilde - W_min) ^ 2 ≤ (Cp / κ) * δ ^ 2 := by
    have hmul : κ * semiDiscreteH1Norm hm h (W_tilde - W_min) ^ 2 ≤ Cp * δ ^ 2 := by
      dsimp only [κ]; linarith [hqg, hJ_min_nn, hJ_tilde_le]
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ_pos]; linarith
  have hdist_tilde : semiDiscreteH1Norm hm h (W_tilde - W_min) ≤ Real.sqrt (Cp / κ) * δ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hδ)
    rwa [mul_pow, Real.sq_sqrt (div_nonneg hCp_pos.le hκ_pos.le)]
  have hsub_decomp : W_min - Wstar = v - (W_tilde - W_min) := by dsimp only [W_tilde]; abel
  have hdist_star_c1 : semiDiscreteH1Norm hm h (W_min - Wstar) ≤ c₁ * δ := by
    rw [hsub_decomp, sub_eq_add_neg]
    calc semiDiscreteH1Norm hm h (v + -(W_tilde - W_min))
        ≤ semiDiscreteH1Norm hm h v + semiDiscreteH1Norm hm h (-(W_tilde - W_min)) :=
          semiDiscreteH1Norm_add_le hm h _ _
      _ = semiDiscreteH1Norm hm h v + semiDiscreteH1Norm hm h (W_tilde - W_min) := by
          rw [semiDiscreteH1Norm_neg]
      _ ≤ δ + Real.sqrt (Cp / κ) * δ := add_le_add hdiff hdist_tilde
      _ = c₁ * δ := by dsimp [c₁]; ring
  have hdist_star : semiDiscreteH1Norm hm h (W_min - Wstar) ≤ C_acc * δ :=
    hdist_star_c1.trans (mul_le_mul_of_nonneg_right hc₁_le_C hδ)
  have hW_min_mem := rteCostMinimizer_mem hm hn hA hab hd ha hμ hK hh0 hh hR.le P hne hlam₂
  have hW_min_ball : W_min ∈ semiDiscreteBall hm hab h r P := by
    refine ⟨hW_min_mem.1, ?_⟩
    rw [show W_min = Wstar + (W_min - Wstar) from by abel]
    exact (semiDiscreteH1Norm_add_le hm h Wstar (W_min - Wstar)).trans_lt
      (by linarith [hWstar, hdist_star, hδ_lt])
  have ha_dist : ‖a_min - astar‖ ≤ C_acc * δ := by
    have hlip := hCa m hm h W_min Wstar hW_min_mem.2 hWstar_R
    exact hlip.trans ((mul_le_mul_of_nonneg_left hdist_star_c1 hCa_pos.le).trans
      ((by ring : Ca * (c₁ * δ) = (Ca * c₁) * δ).trans_le
        (mul_le_mul_of_nonneg_right hCa_c₁_le hδ)))
  exact ⟨hW_min_ball, hdist_star, ha_dist, hCa m hm h⟩

/-- **Theorem 4.4** (`TRv4.tex:1423-1446`, `(4.16)`--`(4.17)`):
existential version over `lam₂ ≥ rteConvexityThreshold ... R` and `C_acc ≥ 1`. -/
theorem theorem4_4 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A)
    (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R) :
    ∃ (lam₂ : ℝ)
      (hlam₂ : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
        hR.le ≤ lam₂)
      (C_acc : ℝ), 1 ≤ C_acc ∧
      ∀ {r α δ : ℝ}, r ≤ R → 0 < α → 0 ≤ δ →
      ∀ (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
        (S Sstar Wstar : SemiDiscreteH1 N n m a b),
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar →
      semiDiscreteH1Norm hm h Wstar ≤ r - α →
      semiDiscreteTrace hm hab S = P →
      semiDiscreteTrace hm hab Sstar = Pstar →
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ →
      C_acc * δ < α →
      Theorem44Conclusion hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR lam₂ hlam₂ C_acc r δ P
        Wstar := by
  obtain ⟨C_acc, hC_acc, _, _, hmain⟩ :=
    theorem4_4_at_threshold2 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR
  refine ⟨rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR.le,
    rteConvexityThreshold_le_rteConvexityThreshold2 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR.le,
    C_acc, hC_acc, fun hr hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt ↦ ?_⟩
  obtain ⟨hne, h1, h2, h3, _⟩ :=
    hmain hr hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt
  exact ⟨hne, h1, h2, h3⟩

/-- Specialization of `theorem4_4_at_threshold2` to `r = R` (`Wstar ∈ B(R - α, P*)`). -/
theorem theorem4_4_ball {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A)
    (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R) :
    let lam₂ := rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
      hR.le
    let hlam₂ := rteConvexityThreshold_le_rteConvexityThreshold2 hm hn hA hab hd ha hμ hK h0 h R hh0
      hh hR.le
    ∃ C_acc ≥ (1 : ℝ), ∀ {α δ : ℝ}, 0 < α → 0 ≤ δ →
      ∀ (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
        (S Sstar Wstar : SemiDiscreteH1 N n m a b),
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar →
      semiDiscreteH1Norm hm h Wstar ≤ R - α →
      semiDiscreteTrace hm hab S = P →
      semiDiscreteTrace hm hab Sstar = Pstar →
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ →
      C_acc * δ < α →
      Theorem44Conclusion hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR lam₂ hlam₂ C_acc R δ P
        Wstar := by
  obtain ⟨C_acc, hC_acc, _, _, hmain⟩ :=
    theorem4_4_at_threshold2 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR
  refine ⟨C_acc, hC_acc, fun hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt ↦ ?_⟩
  obtain ⟨hne, h1, h2, h3, _⟩ :=
    hmain le_rfl hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt
  exact ⟨hne, h1, h2, h3⟩

/-- Specialization of `theorem4_4_at_threshold2` to `r = R / 3` (`Wstar ∈ B(R / 3 - α, P*)`). -/
theorem theorem4_4_third {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A)
    (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R) :
    let lam₂ := rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
      hR.le
    let hlam₂ := rteConvexityThreshold_le_rteConvexityThreshold2 hm hn hA hab hd ha hμ hK h0 h R hh0
      hh hR.le
    ∃ C_acc ≥ (1 : ℝ), ∀ {α δ : ℝ}, 0 < α → 0 ≤ δ →
      ∀ (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
        (S Sstar Wstar : SemiDiscreteH1 N n m a b),
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar →
      semiDiscreteH1Norm hm h Wstar ≤ R / 3 - α →
      semiDiscreteTrace hm hab S = P →
      semiDiscreteTrace hm hab Sstar = Pstar →
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ →
      C_acc * δ < α →
      Theorem44Conclusion hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR lam₂ hlam₂ C_acc (R / 3) δ P
        Wstar := by
  obtain ⟨C_acc, hC_acc, _, _, hmain⟩ :=
    theorem4_4_at_threshold2 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR
  refine ⟨C_acc, hC_acc, fun hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt ↦ ?_⟩
  obtain ⟨hne, h1, h2, h3, _⟩ :=
    hmain (by linarith) hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt
  exact ⟨hne, h1, h2, h3⟩

end Theorem44

/-! ### Section 3: Theorem 4.5 (Global Geometric Convergence of Gradient Descent) -/

section Theorem45

private lemma semiDiscreteGradIter_converges_with_canonical_params
    {N n m : ℕ} {a b h R κ L : ℝ} (hm : 2 ≤ m) (hab : a < b) (hR : 0 < R)
    {P : SemiDiscreteBoundaryTrace N n m a b} {J : SemiDiscreteH1 N n m a b → ℝ}
    {gradJ : SemiDiscreteH1 N n m a b → SemiDiscreteH10 N n m a b h}
    (hκ : 0 < κ) (hL : 0 < L)
    (hdir : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, ∀ u : SemiDiscreteH10 N n m a b h,
      W + u.toH1 hm ∈ semiDiscreteClosedBall hm hab h R P →
      Tendsto (fun t : ℝ ↦ (J (W + t • u.toH1 hm) - J W) / t) (𝓝[>] 0) (𝓝 ⟪gradJ W, u⟫_ℝ))
    (hlip : ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
      semiDiscreteH1Norm hm h W₁ ≤ R → semiDiscreteH1Norm hm h W₂ ≤ R →
      ‖gradJ W₁ - gradJ W₂‖ ≤ L * semiDiscreteH1Norm hm h (W₁ - W₂))
    (hconv : ∀ W₁ W₂ : SemiDiscreteH1 N n m a b,
      semiDiscreteH1Norm hm h W₁ ≤ R → semiDiscreteH1Norm hm h W₂ ≤ R →
      ∀ hP : semiDiscreteTrace hm hab W₁ = semiDiscreteTrace hm hab W₂,
        κ * semiDiscreteH1Norm hm h (W₂ - W₁) ^ 2 ≤
          J W₂ - J W₁ - ⟪gradJ W₁, semiDiscreteDiffToH10 hm hab h hP⟫_ℝ)
    {W_min : SemiDiscreteH1 N n m a b}
    (hW_min_third : W_min ∈ semiDiscreteBall hm hab h (R / 3) P)
    (hW_min_isMin : ∀ W ∈ semiDiscreteClosedBall hm hab h R P, J W_min ≤ J W) :
    let γ := canonicalGradStepSize κ L
    let θ := max (gradStepContractionFactor κ L γ) (1 / 2)
    ∀ W₀ ∈ semiDiscreteBall hm hab h (R / 3) P, ∀ k : ℕ,
      semiDiscreteGradIter hm gradJ γ W₀ k ∈ semiDiscreteBall hm hab h R P ∧
      semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ k - W_min) ≤
        θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) := by
  intro γ θ W₀ hW₀ k
  let S : SemiDiscreteH1 N n m a b := semiDiscreteBoundaryLift hm a b P
  have hSP : semiDiscreteTrace hm hab S = P := semiDiscreteTrace_semiDiscreteBoundaryLift hm hab P
  let U : Set (SemiDiscreteH10 N n m a b h) := shiftedOpenBall hm h R S
  let gU : SemiDiscreteH10 N n m a b h → SemiDiscreteH10 N n m a b h :=
    fun u ↦ gradJ (S + u.toH1 hm)
  have hlipU : ∀ u ∈ U, ∀ v ∈ U, ‖gU u - gU v‖ ≤ L * ‖u - v‖ := fun u hu v hv ↦ by
    have huB := (add_toH1_mem_semiDiscreteBall_iff hm hab hSP).mpr hu
    have hvB := (add_toH1_mem_semiDiscreteBall_iff hm hab hSP).mpr hv
    have hsub : (S + u.toH1 hm) - (S + v.toH1 hm) = (u - v).toH1 hm := by rw [map_sub]; abel
    simpa only [gU, hsub, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm] using
      hlip (S + u.toH1 hm) (S + v.toH1 hm) huB.2.le hvB.2.le
  have hmonoU : ∀ u ∈ U, ∀ v ∈ U, 2 * κ * ‖u - v‖ ^ 2 ≤ ⟪gU u - gU v, u - v⟫_ℝ := by
    let Kset := shiftedClosedBall hm h R S
    let I : SemiDiscreteH10 N n m a b h → ℝ := fun u ↦ J (S + u.toH1 hm)
    have hconvK : ∀ u ∈ Kset, ∀ v ∈ Kset, κ * ‖v - u‖ ^ 2 ≤ I v - I u - ⟪gU u, v - u⟫_ℝ := by
      intro u hu v hv
      have huW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hu
      have hvW := (add_toH1_mem_semiDiscreteClosedBall_iff hm hab hSP).mpr hv
      have hPuv := huW.1.trans hvW.1.symm
      have hdiff_eq : semiDiscreteDiffToH10 hm hab h hPuv = v - u := by
        apply SemiDiscreteH10.toH1_injective hm; rw [semiDiscreteDiffToH10_toH1, map_sub]; abel
      have hnorm_eq : semiDiscreteH1Norm hm h ((S + v.toH1 hm) - (S + u.toH1 hm)) = ‖v - u‖ := by
        rw [show (S + v.toH1 hm) - (S + u.toH1 hm) = (v - u).toH1 hm from by rw [map_sub]; abel,
          SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]
      have hsc := hconv (S + u.toH1 hm) (S + v.toH1 hm) huW.2 hvW.2 hPuv
      rwa [hdiff_eq, hnorm_eq] at hsc
    intro u hu v hv
    exact strong_monotone_of_stronglyConvexOn hconvK
      (shiftedOpenBall_subset_shiftedClosedBall hm h R S hu)
      (shiftedOpenBall_subset_shiftedClosedBall hm h R S hv)
  have hγ_Ioo := canonicalGradStepSize_mem_Ioo hκ hL
  have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt (gradStepContractionFactor_lt_one hL hγ_Ioo) (by norm_num)⟩
  have hcontr : ∀ u ∈ U, ∀ v ∈ U, ‖(u - γ • gU u) - (v - γ • gU v)‖ ≤ θ * ‖u - v‖ :=
    fun u hu v hv ↦ (norm_gradStep_sub_le hγ_Ioo.1.le hlipU hmonoU hu hv).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hW_min_R : W_min ∈ semiDiscreteBall hm hab h R P :=
    ⟨hW_min_third.1, hW_min_third.2.trans (by linarith)⟩
  have hgrad_min : gradJ W_min = 0 :=
    grad_eq_zero_of_minimizer_mem_semiDiscreteBall hm hab hdir hW_min_R hW_min_isMin
  let u_min := semiDiscreteDiffToH10 hm hab h (hSP.trans hW_min_R.1.symm)
  have hu_min_U : u_min ∈ U := semiDiscreteDiffToH10_mem_shiftedOpenBall hm hab hSP hW_min_R
  have hu_min_eq : S + u_min.toH1 hm = W_min := add_semiDiscreteDiffToH10_toH1 hm hab h _
  have hgU_min : gU u_min = 0 := by dsimp only [gU]; rw [hu_min_eq, hgrad_min]
  have hinit_dist : semiDiscreteH1Norm hm h (W₀ - W_min) < 2 * R / 3 := by
    rw [sub_eq_add_neg]
    calc semiDiscreteH1Norm hm h (W₀ + -W_min)
        ≤ semiDiscreteH1Norm hm h W₀ + semiDiscreteH1Norm hm h (-W_min) :=
          semiDiscreteH1Norm_add_le hm h _ _
      _ = semiDiscreteH1Norm hm h W₀ + semiDiscreteH1Norm hm h W_min := by
          rw [semiDiscreteH1Norm_neg]
      _ < R / 3 + R / 3 := add_lt_add hW₀.2 hW_min_third.2
      _ = 2 * R / 3 := by ring
  induction k with
  | zero => exact ⟨⟨hW₀.1, hW₀.2.trans (by linarith)⟩, by simp⟩
  | succ k ih =>
      obtain ⟨hk_ball, hk_err⟩ := ih
      let uk := semiDiscreteDiffToH10 hm hab h (hSP.trans hk_ball.1.symm)
      have huk_U : uk ∈ U := semiDiscreteDiffToH10_mem_shiftedOpenBall hm hab hSP hk_ball
      have huk_eq : S + uk.toH1 hm = semiDiscreteGradIter hm gradJ γ W₀ k :=
        add_semiDiscreteDiffToH10_toH1 hm hab h _
      have hstep_sub : semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min =
          ((uk - γ • gU uk) - (u_min - γ • gU u_min)).toH1 hm := by
        rw [semiDiscreteGradIter_succ, hgU_min, smul_zero, sub_zero, map_sub, map_sub, map_smul]
        dsimp only [gU]; rw [huk_eq, ← huk_eq, ← hu_min_eq]; abel
      have hstep_norm :
          semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) ≤
            θ ^ (k + 1) * semiDiscreteH1Norm hm h (W₀ - W_min) := by
        rw [hstep_sub, SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm]
        have hc := hcontr uk huk_U u_min hu_min_U
        have hnorm_uk : ‖uk - u_min‖ =
            semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ k - W_min) := by
          rw [← SemiDiscreteH10.semiDiscreteH1Norm_toH1 hm, map_sub, ← huk_eq, ← hu_min_eq]
          congr 1; abel
        rw [hnorm_uk] at hc
        calc ‖(uk - γ • gU uk) - (u_min - γ • gU u_min)‖
            ≤ θ * semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ k - W_min) := hc
          _ ≤ θ * (θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min)) :=
              mul_le_mul_of_nonneg_left hk_err hθ_mem.1.le
          _ = θ ^ (k + 1) * semiDiscreteH1Norm hm h (W₀ - W_min) := by rw [pow_succ']; ring
      refine ⟨⟨by rw [semiDiscreteTrace_semiDiscreteGradIter hm hab, hW₀.1], ?_⟩, hstep_norm⟩
      have herr_lt :
          semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) <
            2 * R / 3 := by
        calc semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min)
            ≤ θ ^ (k + 1) * semiDiscreteH1Norm hm h (W₀ - W_min) := hstep_norm
          _ ≤ 1 * semiDiscreteH1Norm hm h (W₀ - W_min) :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ hθ_mem.1.le hθ_mem.2.le)
                (semiDiscreteH1Norm_nonneg hm h _)
          _ < 2 * R / 3 := by rw [one_mul]; exact hinit_dist
      calc semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1))
          = semiDiscreteH1Norm hm h
              ((semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) + W_min) := by
            rw [sub_add_cancel]
        _ ≤ semiDiscreteH1Norm hm h (semiDiscreteGradIter hm gradJ γ W₀ (k + 1) - W_min) +
              semiDiscreteH1Norm hm h W_min :=
            semiDiscreteH1Norm_add_le hm h _ _
        _ < 2 * R / 3 + R / 3 := add_lt_add herr_lt hW_min_third.2
        _ = R := by ring

/-- **Theorem 4.5** (`TRv4.tex:1463-1495`, `(4.18)`--`(4.22)`):
for fixed `R > 0`, there exist `lam₂ ≥ rteConvexityThreshold ... R`, `C_acc ≥ 1`, `Ca > 0`,
`γ > 0`, and `θ ∈ (0, 1)` (all independent of `α, δ, P, P*, S, S*, W*, W₀, k`) such that
for any solution `W* ∈ B(R / 3 - α, P*)` with `C_acc * δ < α` and any starting guess
`W₀ ∈ B(R / 3, P)`, the gradient descent iterates `W_k` remain in `B(R, P)` and satisfy
`(4.20)`, `(4.21)`, and the Lipschitz-corrected coefficient estimate `(4.22)`. -/
theorem theorem4_5 {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hA : 0 < A)
    (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R) :
    ∃ (lam₂ : ℝ)
      (hlam₂ : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
        hR.le ≤ lam₂)
      (C_acc : ℝ) (_ : 1 ≤ C_acc) (Ca : ℝ) (_ : 0 < Ca) (γ : ℝ) (_ : 0 < γ)
      (θ : ℝ) (_ : θ ∈ Ioo (0 : ℝ) 1),
      ∀ {α δ : ℝ}, 0 < α → 0 ≤ δ →
      ∀ (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
        (S Sstar Wstar : SemiDiscreteH1 N n m a b),
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar →
      semiDiscreteH1Norm hm h Wstar ≤ R / 3 - α →
      semiDiscreteTrace hm hab S = P →
      semiDiscreteTrace hm hab Sstar = Pstar →
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ →
      C_acc * δ < α →
      ∃ hne : (semiDiscreteClosedBall hm hab h R P).Nonempty,
        let W_min := rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
          hR.le P hne lam₂ hlam₂
        W_min ∈ semiDiscreteBall hm hab h (R / 3) P ∧
        ∀ W₀ ∈ semiDiscreteBall hm hab h (R / 3) P, ∀ k : ℕ,
          let gradJ := rteCostGrad n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam₂
          let W_k := semiDiscreteGradIter hm gradJ γ W₀ k
          let a_k := rteReconstructCoeff n m A a b d N hm hn hA.le
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
            W_k
          let astar := rteReconstructCoeff n m A a b d N hm hn hA.le
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
            Wstar
          W_k ∈ semiDiscreteBall hm hab h R P ∧
          semiDiscreteH1Norm hm h (W_k - W_min) ≤ θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) ∧
          semiDiscreteH1Norm hm h (W_k - Wstar) ≤
            C_acc * δ + θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) ∧
          ‖a_k - astar‖ ≤ C_acc * δ + Ca * (θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min)) := by
  have ha_pos : 0 < a := (rteInvertibilityThreshold_pos A d N).trans_le ha
  let lam₂ := rteConvexityThreshold2 n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
    hR.le
  have hlam₂ := rteConvexityThreshold_le_rteConvexityThreshold2 hm hn hA hab hd ha hμ hK h0 h R hh0
    hh hR.le
  obtain ⟨C_acc, hC_acc, Ca, hCa_pos, hmain44⟩ :=
    theorem4_4_at_threshold2 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR
  obtain ⟨L, hL_pos, hL⟩ :=
    exists_lipschitz_rteCostGrad_of_norm_le hm hn hA ha_pos hab hd hμ hK h lam₂ hR.le
  let κ : ℝ := rteStrongConvexityConst A d N * Real.exp (2 * lam₂ * a)
  have hκ_pos : 0 < κ := mul_pos (rteStrongConvexityConst_pos A d N) (Real.exp_pos _)
  let γ : ℝ := canonicalGradStepSize κ L
  have hγ_Ioo := canonicalGradStepSize_mem_Ioo hκ_pos hL_pos
  let θ : ℝ := max (gradStepContractionFactor κ L γ) (1 / 2)
  have hθ_mem : θ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt (gradStepContractionFactor_lt_one hL_pos hγ_Ioo) (by norm_num)⟩
  refine ⟨lam₂, hlam₂, C_acc, hC_acc, Ca, hCa_pos, γ, hγ_Ioo.1, θ, hθ_mem,
    fun {α δ} hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt ↦ ?_⟩
  obtain ⟨hne, hW_min_third, hW_min_dist, ha_min_dist, hCa_lip⟩ :=
    hmain44 (by linarith) hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt
  refine ⟨hne, hW_min_third, fun W₀ hW₀ k ↦ ?_⟩
  intro gradJ W_k a_k astar
  have hconv_iter := semiDiscreteGradIter_converges_with_canonical_params hm hab hR hκ_pos hL_pos
    (fun W _ u _ ↦ tendsto_lineDeriv_rteCostFunctional hm hn hA ha_pos hab hd hμ hK h lam₂ W u)
    hL (fun W₁ W₂ hW₁ hW₂ hP ↦
      rteCostFunctional_stronglyConvex_of_norm_le hm hn hA hab hd ha hμ hK hh0 hh hR.le hlam₂
        hW₁ hW₂ hP)
    hW_min_third
    (fun W hW ↦ rteCostMinimizer_isMin hm hn hA hab hd ha hμ hK hh0 hh hR.le P hne hlam₂ hW)
    W₀ hW₀ k
  have hk_ball : W_k ∈ semiDiscreteBall hm hab h R P := hconv_iter.1
  have hk_err : semiDiscreteH1Norm hm h (W_k - rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs
      hμ K hK h0 h R hh0 hh hR.le P hne lam₂ hlam₂) ≤
      θ ^ k * semiDiscreteH1Norm hm h (W₀ - rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs
        hμ K hK h0 h R hh0 hh hR.le P hne lam₂ hlam₂) :=
    hconv_iter.2
  have hW_min_mem := rteCostMinimizer_mem hm hn hA hab hd ha hμ hK hh0 hh hR.le P hne hlam₂
  have hk_star : semiDiscreteH1Norm hm h (W_k - Wstar) ≤
      C_acc * δ + θ ^ k * semiDiscreteH1Norm hm h (W₀ - rteCostMinimizer n m A a b d N hm hn hA hab
        hd ha μs hμ K hK h0 h R hh0 hh hR.le P hne lam₂ hlam₂) := by
    rw [show W_k - Wstar = (W_k - rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0
        h R hh0 hh hR.le P hne lam₂ hlam₂) + (rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs
        hμ K hK h0 h R hh0 hh hR.le P hne lam₂ hlam₂ - Wstar) from by abel]
    exact (semiDiscreteH1Norm_add_le hm h _ _).trans (by linarith [hk_err, hW_min_dist])
  have ha_k_star : ‖a_k - astar‖ ≤ C_acc * δ + Ca * (θ ^ k * semiDiscreteH1Norm hm h
      (W₀ - rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR.le P hne
        lam₂ hlam₂)) := by
    let a_min := rteReconstructCoeff n m A a b d N hm hn hA.le ha_pos hab hd μs hμ K
      hK.continuousOn h (rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0
        hh hR.le P hne lam₂ hlam₂)
    have ha_k_min : ‖a_k - a_min‖ ≤ Ca * semiDiscreteH1Norm hm h (W_k -
        rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh hR.le P hne lam₂
          hlam₂) := hCa_lip W_k _ hk_ball.2.le hW_min_mem.2
    rw [show a_k - astar = (a_k - a_min) + (a_min - astar) from by abel]
    exact (norm_add_le _ _).trans
      (by linarith [ha_k_min, ha_min_dist, mul_le_mul_of_nonneg_left hk_err hCa_pos.le])
  exact ⟨hk_ball, hk_err, hk_star, ha_k_star⟩

/-- Variant of `theorem4_5` matching `TRv4.tex` `(4.19)` literally (`‖W*‖ ≤ (R - α) / 3` and
`C_acc * δ < α / 3`). -/
theorem theorem4_5_third_margin {n m : ℕ} {A a b d : ℝ} {N : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (hA : 0 < A) (hab : a < b) (hd : 0 < d) (ha : rteInvertibilityThreshold A d N ≤ a)
    {μs : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hμ : ContinuousOn μs (rteClosedPrism n A a b))
    {K : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ → ℝ}
    (hK : ContDiffOn ℝ 2 (fun p : EuclideanSpace ℝ (Fin (n + 1)) × ℝ × ℝ ↦ K p.1 p.2.1 p.2.2)
      (rteClosedPrism n A a b ×ˢ (Icc (-d) d ×ˢ Icc (-d) d)))
    (h0 h R : ℝ) (hh0 : 0 < h0) (hh : h0 ≤ h) (hR : 0 < R) :
    ∃ (lam₂ : ℝ)
      (hlam₂ : rteConvexityThreshold n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
        hR.le ≤ lam₂)
      (C_acc : ℝ) (_ : 1 ≤ C_acc) (Ca : ℝ) (_ : 0 < Ca) (γ : ℝ) (_ : 0 < γ)
      (θ : ℝ) (_ : θ ∈ Ioo (0 : ℝ) 1),
      ∀ {α δ : ℝ}, 0 < α → 0 ≤ δ →
      ∀ (P Pstar : SemiDiscreteBoundaryTrace N n m a b)
        (S Sstar Wstar : SemiDiscreteH1 N n m a b),
      IsSemiDiscreteRTESolution hm hn hA ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab
        hd μs hμ K hK h Pstar Wstar →
      semiDiscreteH1Norm hm h Wstar ≤ (R - α) / 3 →
      semiDiscreteTrace hm hab S = P →
      semiDiscreteTrace hm hab Sstar = Pstar →
      semiDiscreteH1Norm hm h (S - Sstar) ≤ δ →
      C_acc * δ < α / 3 →
      ∃ hne : (semiDiscreteClosedBall hm hab h R P).Nonempty,
        let W_min := rteCostMinimizer n m A a b d N hm hn hA hab hd ha μs hμ K hK h0 h R hh0 hh
          hR.le P hne lam₂ hlam₂
        W_min ∈ semiDiscreteBall hm hab h (R / 3) P ∧
        ∀ W₀ ∈ semiDiscreteBall hm hab h (R / 3) P, ∀ k : ℕ,
          let gradJ := rteCostGrad n m A a b d N hm hn hA
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK h lam₂
          let W_k := semiDiscreteGradIter hm gradJ γ W₀ k
          let a_k := rteReconstructCoeff n m A a b d N hm hn hA.le
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
            W_k
          let astar := rteReconstructCoeff n m A a b d N hm hn hA.le
            ((rteInvertibilityThreshold_pos A d N).trans_le ha) hab hd μs hμ K hK.continuousOn h
            Wstar
          W_k ∈ semiDiscreteBall hm hab h R P ∧
          semiDiscreteH1Norm hm h (W_k - W_min) ≤ θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) ∧
          semiDiscreteH1Norm hm h (W_k - Wstar) ≤
            C_acc * δ + θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min) ∧
          ‖a_k - astar‖ ≤ C_acc * δ + Ca * (θ ^ k * semiDiscreteH1Norm hm h (W₀ - W_min)) := by
  obtain ⟨lam₂, hlam₂, C_acc, hC_acc, Ca, hCa, γ, hγ, θ, hθ, hmain⟩ :=
    theorem4_5 hm hn hA hab hd ha hμ hK h0 h R hh0 hh hR
  refine ⟨lam₂, hlam₂, C_acc, hC_acc, Ca, hCa, γ, hγ, θ, hθ,
    fun {α δ} hα hδ P Pstar S Sstar Wstar hSol hWstar hS hSstar hdiff hδ_lt ↦ ?_⟩
  exact hmain (by positivity : 0 < α / 3) hδ P Pstar S Sstar Wstar hSol
    (hWstar.trans_eq (by ring)) hS hSstar hdiff hδ_lt

end Theorem45

end Papers.arxiv_2206_11675

end
