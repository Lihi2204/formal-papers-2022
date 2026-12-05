module

public import Papers.arxiv_2206_08314.VanishingSpaces

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Topology.MetricSpace.Holder

/-!
# Iteration Procedure and Nonlinear Jet Composition Estimates (`arXiv:2206.08314v1`)

This module formalizes Section 4 (Lemmas 4.1–4.3 and the nonlinear composition Hölder norm
estimates of Sections 4.2.1–4.2.2) of Yifei Pan's paper *On local existence of solutions for
nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`):

- **Lemma 4.1**: Parameterized Banach contraction and Picard iteration on closed balls
  `A(R, γ₀) = {Ω ∈ B(R) | ‖Ω‖ ≤ γ₀}`.
- **Lemma 4.2**: Range estimates for jets `jetEval` and convex combinations of jets
  `jetConvexComb` in `A(R, γ)` using the lower-order derivative bounds of Lemma 2.4.
- **Lemma 4.3**: Lipschitz continuity of lower-order Wirtinger derivatives `∂^i ∂̄^j f`
  (`i + j = l ≤ m - 1`) for `f ∈ C_0^{m+α}(D_R)`, proved by integrating along line segments.
- **Sections 4.2.1–4.2.2**: Integral Wirtinger decomposition of nonlinear compositions
  `rhsEval m n a R f`, explicit `C^α` Hölder norm estimates for the integrated Wirtinger
  coefficients (`rhsJetCoeff`, `rhsJetConjCoeff`, `rhsBaseCoeff`, `rhsBaseConjCoeff`),
  regularity of `rhsEval`, contraction estimate for `rhsEval f - rhsEval g` with factor
  `δ(R) → 0` as `R → 0⁺`, and boundedness estimate `‖rhsEval f‖ ≤ |a(0, 0)| + ρ(R)` with
  `ρ(R) → 0` as `R → 0⁺`.

All results are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 4 (lines 560–769).
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate

/-! ### 1. Parameterized Contraction and Picard Iteration (Lemma 4.1) -/

section IterationProcedure

/-- Fixed-Banach-space contraction and Picard iteration on the closed ball `{Ω | ‖Ω‖ ≤ γ₀}`. -/
theorem banach_contraction_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (Θ : E → E) {δ η γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hLip : ∀ Ω Ω' : E, ‖Ω‖ ≤ γ₀ → ‖Ω'‖ ≤ γ₀ → ‖Θ Ω' - Θ Ω‖ ≤ δ * ‖Ω' - Ω‖)
    (hBd : ∀ Ω : E, ‖Ω‖ ≤ γ₀ → ‖Θ Ω‖ ≤ η)
    (hδ : δ ≤ 3 / 4) (hη : η ≤ γ₀ / 2) {ψ : E} (hψ : ‖ψ‖ ≤ γ₀ / 2) :
    ∃ Ω : E,
      (‖Ω‖ ≤ γ₀ ∧ Ω = ψ + Θ Ω) ∧
      (∀ Ω' : E, ‖Ω'‖ ≤ γ₀ → Ω' = ψ + Θ Ω' → Ω' = Ω) ∧
      ∀ Ω₁ : E, ‖Ω₁‖ ≤ γ₀ →
        (∀ N : ℕ, ‖Nat.rec (motive := fun _ ↦ E) Ω₁ (fun _ x ↦ ψ + Θ x) N‖ ≤ γ₀) ∧
        Tendsto (fun N ↦ Nat.rec (motive := fun _ ↦ E) Ω₁ (fun _ x ↦ ψ + Θ x) N)
          atTop (𝓝 Ω) := by
  set A : Set E := closedBall (0 : E) γ₀
  have : CompleteSpace A := (isClosed_closedBall (x := (0 : E)) (ε := γ₀)).completeSpace_coe
  have : Nonempty A := ⟨⟨0, mem_closedBall_self hγ₀.le⟩⟩
  have hmaps : ∀ x : A, ψ + Θ x.1 ∈ A := fun x ↦ by
    rw [mem_closedBall_zero_iff]
    have h1 := norm_add_le ψ (Θ x.1)
    have h2 := hBd x.1 (mem_closedBall_zero_iff.mp x.2)
    linarith
  let T : A → A := fun x ↦ ⟨ψ + Θ x.1, hmaps x⟩
  let K : ℝ≥0 := ⟨3 / 4, by norm_num⟩
  have hK : K < 1 := by change (3 / 4 : ℝ) < 1; norm_num
  have hT : ContractingWith K T := ⟨hK,
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change dist (ψ + Θ x.1) (ψ + Θ y.1) ≤ (3 / 4 : ℝ) * dist x.1 y.1
      rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub]
      exact (hLip y.1 x.1 (mem_closedBall_zero_iff.mp y.2) (mem_closedBall_zero_iff.mp x.2)).trans
        (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩
  let ΩA : A := hT.fixedPoint T
  refine ⟨ΩA.1,
    ⟨mem_closedBall_zero_iff.mp ΩA.2, congrArg Subtype.val hT.fixedPoint_isFixedPt.symm⟩,
    fun Ω' hΩ' heq ↦ congrArg Subtype.val
      (hT.fixedPoint_unique (x := ⟨Ω', mem_closedBall_zero_iff.mpr hΩ'⟩) (Subtype.ext heq.symm)),
    fun Ω₁ hΩ₁ ↦ ?_⟩
  let x₁ : A := ⟨Ω₁, mem_closedBall_zero_iff.mpr hΩ₁⟩
  have hiter : ∀ N : ℕ, Nat.rec (motive := fun _ ↦ E) Ω₁ (fun _ x ↦ ψ + Θ x) N =
      (T^[N] x₁).1 := by
    intro N; induction N with
    | zero => rfl
    | succ N ih => rw [Function.iterate_succ_apply']; exact congrArg (fun u ↦ ψ + Θ u) ih
  exact ⟨fun N ↦ hiter N ▸ mem_closedBall_zero_iff.mp (T^[N] x₁).2,
    ((continuous_subtype_val.tendsto ΩA).comp
      (hT.tendsto_iterate_fixedPoint x₁)).congr fun N ↦ (hiter N).symm⟩

/-- Parameterized Banach contraction and Picard iteration on a family of Banach spaces
`B(R)` for `0 < R ≤ R₀` (Lemma 4.1). -/
theorem lemma_4_1_iteration {B : ℝ → Type*} [∀ R, NormedAddCommGroup (B R)]
    [∀ R, CompleteSpace (B R)] (Θ : (R : ℝ) → B R → B R) (δ η : ℝ → ℝ → ℝ)
    {R₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hLip : ∀ R, 0 < R → R ≤ R₀ → ∀ Ω Ω' : B R, ‖Ω‖ ≤ γ₀ → ‖Ω'‖ ≤ γ₀ →
      ‖Θ R Ω' - Θ R Ω‖ ≤ δ R γ₀ * ‖Ω' - Ω‖)
    (hBd : ∀ R, 0 < R → R ≤ R₀ → ∀ Ω : B R, ‖Ω‖ ≤ γ₀ → ‖Θ R Ω‖ ≤ η R γ₀)
    (hδ : ∀ R, 0 < R → R ≤ R₀ → δ R γ₀ ≤ 3 / 4)
    (hη : ∀ R, 0 < R → R ≤ R₀ → η R γ₀ ≤ γ₀ / 2)
    {R : ℝ} (hR : 0 < R) (hRR₀ : R ≤ R₀) {ψ : B R} (hψ : ‖ψ‖ ≤ γ₀ / 2) :
    ∃ Ω : B R,
      (‖Ω‖ ≤ γ₀ ∧ Ω = ψ + Θ R Ω) ∧
      (∀ Ω' : B R, ‖Ω'‖ ≤ γ₀ → Ω' = ψ + Θ R Ω' → Ω' = Ω) ∧
      ∀ Ω₁ : B R, ‖Ω₁‖ ≤ γ₀ →
        (∀ N : ℕ, ‖Nat.rec (motive := fun _ ↦ B R) Ω₁ (fun _ x ↦ ψ + Θ R x) N‖ ≤ γ₀) ∧
        Tendsto (fun N ↦ Nat.rec (motive := fun _ ↦ B R) Ω₁ (fun _ x ↦ ψ + Θ R x) N)
          atTop (𝓝 Ω) :=
  banach_contraction_ball (Θ R) hγ₀ (hLip R hR hRR₀) (hBd R hR hRR₀)
    (hδ R hR hRR₀) (hη R hR hRR₀) hψ

/-- Unique-existence form of the parameterized Banach contraction theorem (Lemma 4.1). -/
theorem lemma_4_1_existsUnique {B : ℝ → Type*} [∀ R, NormedAddCommGroup (B R)]
    [∀ R, CompleteSpace (B R)] (Θ : (R : ℝ) → B R → B R) (δ η : ℝ → ℝ → ℝ)
    {R₀ γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hLip : ∀ R, 0 < R → R ≤ R₀ → ∀ Ω Ω' : B R, ‖Ω‖ ≤ γ₀ → ‖Ω'‖ ≤ γ₀ →
      ‖Θ R Ω' - Θ R Ω‖ ≤ δ R γ₀ * ‖Ω' - Ω‖)
    (hBd : ∀ R, 0 < R → R ≤ R₀ → ∀ Ω : B R, ‖Ω‖ ≤ γ₀ → ‖Θ R Ω‖ ≤ η R γ₀)
    (hδ : ∀ R, 0 < R → R ≤ R₀ → δ R γ₀ ≤ 3 / 4)
    (hη : ∀ R, 0 < R → R ≤ R₀ → η R γ₀ ≤ γ₀ / 2)
    {R : ℝ} (hR : 0 < R) (hRR₀ : R ≤ R₀) {ψ : B R} (hψ : ‖ψ‖ ≤ γ₀ / 2) :
    ∃! Ω : B R, ‖Ω‖ ≤ γ₀ ∧ Ω = ψ + Θ R Ω := by
  obtain ⟨Ω, hΩ, huniq, _⟩ := lemma_4_1_iteration Θ δ η hγ₀ hLip hBd hδ hη hR hRR₀ hψ
  exact ⟨Ω, hΩ, fun Ω' hΩ' ↦ huniq Ω' hΩ'.1 hΩ'.2⟩

end IterationProcedure

/-! ### 2. Range Estimate for Convex Combination of Jets (Lemma 4.2) -/

section JetRangeEstimates

/-- Convex combination `t • jetEval s m n f z + (1 - t) • jetEval s m n g z` of `(m - 1)`-jets
at `z : ℂ`. -/
noncomputable def jetConvexComb (s : Set ℂ) (m n : ℕ) (f g : ℂ → (Fin n → ℂ))
    (t : ℝ) (z : ℂ) : JetSpace m n :=
  fun p j i ↦ (t : ℂ) * wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ f w j) z +
    ((1 - t : ℝ) : ℂ) * wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ g w j) z

/-- Unapplied defining equation for `jetConvexComb`. -/
theorem jetConvexComb_def (s : Set ℂ) (m n : ℕ) (f g : ℂ → (Fin n → ℂ)) :
    jetConvexComb s m n f g = fun (t : ℝ) (z : ℂ) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) ↦
      (t : ℂ) * wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ f w j) z +
        ((1 - t : ℝ) : ℂ) * wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ g w j) z := by
  rfl

/-- Evaluation formula for `jetConvexComb`. -/
@[simp]
theorem jetConvexComb_apply (s : Set ℂ) (m n : ℕ) (f g : ℂ → (Fin n → ℂ))
    (t : ℝ) (z : ℂ) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) :
    jetConvexComb s m n f g t z p j i =
      (t : ℂ) * wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ f w j) z +
        ((1 - t : ℝ) : ℂ) * wirtingerIter s i.1 (p.1 - i.1) (fun w ↦ g w j) z := by
  rfl

/-- `jetConvexComb` is the real convex combination `t • jetEval f z + (1 - t) • jetEval g z`. -/
theorem jetConvexComb_eq_smul_add (s : Set ℂ) (m n : ℕ) (f g : ℂ → (Fin n → ℂ))
    (t : ℝ) (z : ℂ) :
    jetConvexComb s m n f g t z = t • jetEval s m n f z + (1 - t) • jetEval s m n g z := by
  ext p j i
  simp only [jetConvexComb_apply, Pi.add_apply, Pi.smul_apply, jetEval_apply, Complex.real_smul]

/-- Elementary bound `6^k / k! ≤ 6^m` for `k ≤ m`. -/
private lemma six_pow_div_factorial_le (k m : ℕ) (hkm : k ≤ m) :
    (6 : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ (6 : ℝ) ^ m :=
  (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k)).trans
    (pow_le_pow_right₀ (by norm_num) hkm)

/-- Sharp order-`p` range estimate for `jetEval` of `f ∈ [C_0^{m+α}(D_R)]^n` with `‖f‖ ≤ γ`. -/
theorem norm_jetEval_order_le_sharp {m n : ℕ} {α : ℝ≥0} {R γ : ℝ}
    (hR : 0 < R) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (p : Fin m) :
    ‖jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) z p‖ ≤
      ((6 : ℝ) ^ (m - p.1) / (Nat.factorial (m - p.1) : ℝ)) * R ^ (m - p.1) * γ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i
  simp only [jetEval_apply]
  have hcd := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp (f j).mem).1).1
  have hc := (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := m)
    (i := i.1) (j := p.1 - i.1) hcd (by omega)).continuousOn
  exact ((norm_le_diskSupNorm hc hz).trans ((diskSupNorm_le_diskHolderNorm hR.le _).trans
    (diskHolderNorm_wirtingerIter_le_diskCkNorm (Nat.lt_succ_iff.mp i.2) (f j).toFun))).trans
    ((diskCkNorm_le_of_isDiskCkAlphaZero hR hα (Nat.le_of_lt p.2) (f j).mem).trans
      (mul_le_mul_of_nonneg_left ((norm_le_pi_norm f j).trans hf) (by positivity)))

/-- Uniform order-`p` range estimate for `jetEval` with `R`-independent constant `6^m`. -/
theorem norm_jetEval_order_le {m n : ℕ} {α : ℝ≥0} {R γ : ℝ}
    (hR : 0 < R) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (p : Fin m) :
    ‖jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) z p‖ ≤
      (6 : ℝ) ^ m * R ^ (m - p.1) * γ :=
  (norm_jetEval_order_le_sharp hR hα hγ hf hz p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (six_pow_div_factorial_le (m - p.1) m (Nat.sub_le m p.1)) (pow_nonneg hR.le _)) hγ)

/-- Sharp order-`p` range estimate for the convex combination `jetConvexComb` (Lemma 4.2). -/
theorem norm_jetConvexComb_order_le_sharp {m n : ℕ} {α : ℝ≥0} {R γ : ℝ}
    (hR : 0 < R) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f g : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (hg : ‖g‖ ≤ γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (p : Fin m) :
    ‖jetConvexComb (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w)
        (fun w j ↦ (g j).toFun w) t z p‖ ≤
      ((6 : ℝ) ^ (m - p.1) / (Nat.factorial (m - p.1) : ℝ)) * R ^ (m - p.1) * γ := by
  rw [jetConvexComb_eq_smul_add, Pi.add_apply, Pi.smul_apply, Pi.smul_apply]
  have hf_bd := norm_jetEval_order_le_sharp hR hα hγ hf hz p
  have hg_bd := norm_jetEval_order_le_sharp hR hα hγ hg hz p
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [ht.1, ht.2]

/-- Uniform order-`p` range estimate for `jetConvexComb` with `R`-independent constant `6^m`
(Lemma 4.2). -/
theorem norm_jetConvexComb_order_le {m n : ℕ} {α : ℝ≥0} {R γ : ℝ}
    (hR : 0 < R) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f g : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (hg : ‖g‖ ≤ γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) (p : Fin m) :
    ‖jetConvexComb (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w)
        (fun w j ↦ (g j).toFun w) t z p‖ ≤ (6 : ℝ) ^ m * R ^ (m - p.1) * γ :=
  (norm_jetConvexComb_order_le_sharp hR hα hγ hf hg ht hz p).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (six_pow_div_factorial_le (m - p.1) m (Nat.sub_le m p.1)) (pow_nonneg hR.le _)) hγ)

/-- Existential `R`-independent range estimate for convex combinations of jets (Lemma 4.2). -/
theorem lemma_4_2_jetConvexComb_range (m n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (α : ℝ≥0), (α : ℝ) ≤ 1 →
      ∀ (γ : ℝ), 0 ≤ γ →
      ∀ (f g : Fin n → DiskCkAlphaZeroSpace m α R), ‖f‖ ≤ γ → ‖g‖ ≤ γ →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) R, ∀ p : Fin m,
        ‖jetConvexComb (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w)
            (fun w j ↦ (g j).toFun w) t z p‖ ≤ C * R ^ (m - p.1) * γ :=
  ⟨(6 : ℝ) ^ m, by positivity,
    fun _ hR _ hα _ hγ _ _ hf hg _ ht _ hz p ↦
      norm_jetConvexComb_order_le hR hα hγ hf hg ht hz p⟩

/-- Total `JetSpace m n` norm bound for `jetConvexComb` uniformly over `0 < R ≤ R₀`. -/
theorem norm_jetConvexComb_le {m n : ℕ} {α : ℝ≥0} {R₀ R γ : ℝ}
    (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f g : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (hg : ‖g‖ ≤ γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖jetConvexComb (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w)
        (fun w j ↦ (g j).toFun w) t z‖ ≤ (6 : ℝ) ^ m * (max 1 R₀) ^ m * γ := by
  have hmax : (0 : ℝ) ≤ max 1 R₀ := le_trans zero_le_one (le_max_left _ _)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro p
  refine (norm_jetConvexComb_order_le hR hα hγ hf hg ht hz p).trans ?_
  have h1 : R ^ (m - p.1) ≤ (max 1 R₀) ^ m :=
    (pow_le_pow_left₀ hR.le (hRR₀.trans (le_max_right 1 R₀)) _).trans
      (pow_le_pow_right₀ (le_max_left 1 R₀) (Nat.sub_le m p.1))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) hγ

/-- Total `JetSpace m n` norm bound for `jetEval` uniformly over `0 < R ≤ R₀`. -/
theorem norm_jetEval_le {m n : ℕ} {α : ℝ≥0} {R₀ R γ : ℝ}
    (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ)
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) z‖ ≤
      (6 : ℝ) ^ m * (max 1 R₀) ^ m * γ := by
  simpa [jetConvexComb_eq_smul_add] using
    norm_jetConvexComb_le hR hRR₀ hα hγ hf hf (right_mem_Icc.mpr zero_le_one) hz

end JetRangeEstimates

/-! ### 3. Lipschitz Property of Lower-Order Derivatives (Lemma 4.3) -/

section LowerOrderLipschitz

/-- Fundamental theorem of calculus on `[0, 1]` from `HasDerivWithinAt` on `Icc 0 1` and
continuity of the derivative. -/
private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ φ' : ℝ → E}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t)
    (hφ' : ContinuousOn φ' (Icc (0 : ℝ) 1)) :
    ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one]))

/-- Lipschitz bound for lower-order Wirtinger derivatives `∂^i ∂̄^j f` (`i + j = l ≤ m - 1`)
of `f ∈ C_0^{m+α}(D_R)` with explicit `R`-independent constant (Lemma 4.3). -/
theorem wirtingerIter_lipschitz_of_isDiskCkAlphaZero {α : ℝ≥0} {R : ℝ}
    (hR : 0 < R) (hα : (α : ℝ) ≤ 1) {m l i j : ℕ} (hij : i + j = l) (hlm : l + 1 ≤ m)
    {f : ℂ → ℂ} (hf : IsDiskCkAlphaZero m α R f)
    {ζ ζ' : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) R) (hζ' : ζ' ∈ closedBall (0 : ℂ) R) :
    ‖wirtingerIter (closedBall (0 : ℂ) R) i j f ζ' -
        wirtingerIter (closedBall (0 : ℂ) R) i j f ζ‖ ≤
      2 * ((6 : ℝ) ^ (m - l - 1) / (Nat.factorial (m - l - 1) : ℝ)) * R ^ (m - l - 1) *
        diskCkNorm m α R f * ‖ζ' - ζ‖ := by
  have huD := uniqueDiffOn_closedBall_zero hR
  have hcd : ContDiffOn ℝ m f (closedBall (0 : ℂ) R) :=
    (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp hf).1).1
  have hg_diff := differentiableOn_wirtingerIter_of_succ huD (i := i) (j := j) hcd (by omega)
  let seg : ℝ → ℂ := fun t ↦ ζ + (t : ℂ) * (ζ' - ζ)
  have hmaps := segment_mapsTo_closedBall hζ hζ'
  have hseg_c : ContinuousOn seg (Icc (0 : ℝ) 1) :=
    continuousOn_const.add (Complex.ofRealCLM.continuous.continuousOn.mul continuousOn_const)
  let φ : ℝ → ℂ := fun t ↦ wirtingerIter (closedBall (0 : ℂ) R) i j f (seg t)
  let φ' : ℝ → ℂ := fun t ↦
    (ζ' - ζ) * wirtingerIter (closedBall (0 : ℂ) R) (i + 1) j f (seg t) +
      conj (ζ' - ζ) * wirtingerIter (closedBall (0 : ℂ) R) i (j + 1) f (seg t)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc (0 : ℝ) 1) t := fun t ht ↦ by
    have h1 := hasDerivWithinAt_comp_segment hζ hζ' hg_diff ht
    have hconj := conjWirtingerDerivOn_wirtingerIter_eq hR (i := i) (j := j)
      (hcd.of_le (by norm_cast; omega)) (hmaps ht)
    dsimp only [φ, φ', seg] at hconj ⊢
    rwa [← wirtingerIter_succ_left, hconj] at h1
  have hc1 :=
    (contDiffOn_wirtingerIter huD (m := m) (i := i + 1) (j := j) hcd (by omega)).continuousOn
  have hc2 :=
    (contDiffOn_wirtingerIter huD (m := m) (i := i) (j := j + 1) hcd (by omega)).continuousOn
  have hftc : wirtingerIter (closedBall (0 : ℂ) R) i j f ζ' -
      wirtingerIter (closedBall (0 : ℂ) R) i j f ζ = ∫ t in (0 : ℝ)..1, φ' t := by
    simpa [φ, seg] using (integral_eq_sub_of_hasDerivWithinAt_Icc hd
      ((continuousOn_const.mul (hc1.comp hseg_c hmaps)).add
        (continuousOn_const.mul (hc2.comp hseg_c hmaps)))).symm
  have hint_bd : ‖wirtingerIter (closedBall (0 : ℂ) R) i j f ζ' -
      wirtingerIter (closedBall (0 : ℂ) R) i j f ζ‖ ≤
      2 * diskCkNorm (l + 1) α R f * ‖ζ' - ζ‖ := by
    rw [hftc]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (f := φ') (a := (0 : ℝ)) (b := 1)
      (C := 2 * diskCkNorm (l + 1) α R f * ‖ζ' - ζ‖) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        have h1 : ‖wirtingerIter (closedBall (0 : ℂ) R) (i + 1) j f (seg t)‖ ≤
            diskCkNorm (l + 1) α R f := by
          have hj : j = (l + 1) - (i + 1) := by omega
          rw [hj]
          exact (norm_le_diskSupNorm (hj ▸ hc1) (hmaps ht')).trans
            ((diskSupNorm_le_diskHolderNorm hR.le _).trans
              (diskHolderNorm_wirtingerIter_le_diskCkNorm (by omega) f))
        have h2 : ‖wirtingerIter (closedBall (0 : ℂ) R) i (j + 1) f (seg t)‖ ≤
            diskCkNorm (l + 1) α R f := by
          have hj : j + 1 = (l + 1) - i := by omega
          rw [hj]
          exact (norm_le_diskSupNorm (hj ▸ hc2) (hmaps ht')).trans
            ((diskSupNorm_le_diskHolderNorm hR.le _).trans
              (diskHolderNorm_wirtingerIter_le_diskCkNorm (by omega) f))
        refine (norm_add_le _ _).trans ?_
        simp only [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg (ζ' - ζ)]
    simpa only [sub_zero, abs_one, mul_one] using hle
  have h24 := diskCkNorm_le_of_isDiskCkAlphaZero hR hα hlm hf
  rw [show m - (l + 1) = m - l - 1 by omega] at h24
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h24 (by norm_num : (0 : ℝ) ≤ 2))
    (norm_nonneg (ζ' - ζ))
  linarith

/-- Existential `R`-independent Lipschitz property of lower-order derivatives (Lemma 4.3). -/
theorem lemma_4_3_wirtingerIter_lipschitz {m l : ℕ} (hlm : l + 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (α : ℝ≥0), (α : ℝ) ≤ 1 →
      ∀ (f : ℂ → ℂ), IsDiskCkAlphaZero m α R f →
      ∀ (i j : ℕ), i + j = l →
      ∀ ζ ∈ closedBall (0 : ℂ) R, ∀ ζ' ∈ closedBall (0 : ℂ) R,
        ‖wirtingerIter (closedBall (0 : ℂ) R) i j f ζ' -
            wirtingerIter (closedBall (0 : ℂ) R) i j f ζ‖ ≤
          C * R ^ (m - l - 1) * diskCkNorm m α R f * ‖ζ' - ζ‖ :=
  ⟨2 * ((6 : ℝ) ^ (m - l - 1) / (Nat.factorial (m - l - 1) : ℝ)), by positivity,
    fun _ hR _ hα _ hf _ _ hij _ hζ _ hζ' ↦
      wirtingerIter_lipschitz_of_isDiskCkAlphaZero hR hα hij hlm hf hζ hζ'⟩

/-- Every lower-order Wirtinger derivative `∂^i ∂̄^j f` (`i + j < m`) of `f ∈ C_0^{m+α}(D_R)`
is `α`-Hölder on `closedBall 0 R`. -/
theorem memHolder_wirtingerIter_of_lt {α : ℝ≥0} {R : ℝ} (hR : 0 < R) (hα : (α : ℝ) ≤ 1)
    {m i j : ℕ} (hij : i + j < m) {f : ℂ → ℂ} (hf : IsDiskCkAlphaZero m α R f) :
    MemHolder α ((closedBall (0 : ℂ) R).domRestrict
      (wirtingerIter (closedBall (0 : ℂ) R) i j f)) := by
  set K : ℝ := 2 * ((6 : ℝ) ^ (m - (i + j) - 1) / (Nat.factorial (m - (i + j) - 1) : ℝ)) *
    R ^ (m - (i + j) - 1) * diskCkNorm m α R f
  have hKnn : 0 ≤ K :=
    mul_nonneg (by positivity) (DiskCkAlphaZeroSpace.diskCkNorm_nonneg_of_mem hf)
  set C : ℝ≥0 := ⟨K * (2 * R) ^ (1 - (α : ℝ)), mul_nonneg hKnn (Real.rpow_nonneg (by linarith) _)⟩
  have hhw : HolderOnWith C α (wirtingerIter (closedBall (0 : ℂ) R) i j f)
      (closedBall (0 : ℂ) R) := HolderOnWith.of_dist_le fun ζ' hζ' ζ hζ ↦ by
    rw [dist_eq_norm]
    have hlip := wirtingerIter_lipschitz_of_isDiskCkAlphaZero hR hα
      (m := m) (l := i + j) (i := i) (j := j) rfl (by omega) hf hζ hζ'
    have hid : dist ζ' ζ ≤ (2 * R) ^ (1 - (α : ℝ)) * dist ζ' ζ ^ (α : ℝ) :=
      (holderOnWith_id_closedBall hR.le hα).dist_le hζ' hζ
    exact ((by simpa only [dist_eq_norm] using hlip : _ ≤ K * dist ζ' ζ).trans
      (mul_le_mul_of_nonneg_left hid hKnn)).trans_eq
      (by change _ = (K * (2 * R) ^ (1 - (α : ℝ))) * dist ζ' ζ ^ (α : ℝ); ring)
  exact (HolderWith.restrict_iff.mpr hhw).memHolder

/-- Lipschitz estimate for the convex jet curve `ζ ↦ jetConvexComb D m n f g t ζ` on `D_R`. -/
theorem norm_jetConvexComb_sub_le {m n : ℕ} {α : ℝ≥0} {R γ : ℝ}
    (hR : 0 < R) (hα : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {f g : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (hg : ‖g‖ ≤ γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {ζ ζ' : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) R) (hζ' : ζ' ∈ closedBall (0 : ℂ) R) :
    ‖jetConvexComb (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w)
        (fun w j ↦ (g j).toFun w) t ζ' -
      jetConvexComb (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w)
        (fun w j ↦ (g j).toFun w) t ζ‖ ≤
      (2 * (6 : ℝ) ^ m * (∑ p : Fin m, R ^ (m - p.1 - 1)) * γ) * ‖ζ' - ζ‖ := by
  have hsum_nn : 0 ≤ ∑ p : Fin m, R ^ (m - p.1 - 1) :=
    Finset.sum_nonneg fun p _ ↦ pow_nonneg hR.le _
  set B : ℝ := (2 * (6 : ℝ) ^ m * (∑ p : Fin m, R ^ (m - p.1 - 1)) * γ) * ‖ζ' - ζ‖
  have hBnn : 0 ≤ B := by positivity
  rw [pi_norm_le_iff_of_nonneg hBnn]; intro p
  rw [pi_norm_le_iff_of_nonneg hBnn]; intro j
  rw [pi_norm_le_iff_of_nonneg hBnn]; intro i
  simp only [Pi.sub_apply, jetConvexComb_apply]
  have hstep : 2 * ((6 : ℝ) ^ (m - p.1 - 1) / (Nat.factorial (m - p.1 - 1) : ℝ)) *
      R ^ (m - p.1 - 1) ≤ 2 * (6 : ℝ) ^ m * ∑ q : Fin m, R ^ (m - q.1 - 1) := by
    have := mul_le_mul (six_pow_div_factorial_le (m - p.1 - 1) m (by omega))
      (Finset.single_le_sum (f := fun q : Fin m ↦ R ^ (m - q.1 - 1))
        (fun q _ ↦ pow_nonneg hR.le _) (Finset.mem_univ p)) (pow_nonneg hR.le _) (by positivity)
    linarith
  have hlip : ∀ u : Fin n → DiskCkAlphaZeroSpace m α R, ‖u‖ ≤ γ →
      ‖wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (u j).toFun ζ' -
        wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (u j).toFun ζ‖ ≤ B := fun u hu ↦
    (wirtingerIter_lipschitz_of_isDiskCkAlphaZero hR hα (i := i.1) (j := p.1 - i.1) (by omega)
      p.2 (u j).mem hζ hζ').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hstep ((norm_le_pi_norm u j).trans hu)
          (DiskCkAlphaZeroSpace.diskCkNorm_nonneg_of_mem (u j).mem) (by positivity))
        (norm_nonneg _))
  rw [show ((t : ℂ) * wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j).toFun ζ' +
        ((1 - t : ℝ) : ℂ) * wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (g j).toFun ζ') -
      ((t : ℂ) * wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j).toFun ζ +
        ((1 - t : ℝ) : ℂ) * wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (g j).toFun ζ) =
      (t : ℂ) * (wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j).toFun ζ' -
        wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j).toFun ζ) +
      ((1 - t : ℝ) : ℂ) * (wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (g j).toFun ζ' -
        wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (g j).toFun ζ) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [hlip f hf, hlip g hg, ht.1, ht.2]

end LowerOrderLipschitz

/-! ### 4. Nonlinear Composition Estimates (Sections 4.2.1–4.2.2) -/

section NonlinearComposition

/-- Composition of the nonlinear right-hand side `a` with the `(m - 1)`-jet of
`f ∈ [C_0^{m+α}(D_R)]^n`. -/
noncomputable def rhsEval (m n : ℕ) {α : ℝ≥0} (a : JetInput m n → (Fin n → ℂ)) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (z : ℂ) : Fin n → ℂ :=
  a (z, jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) z)

/-- Unapplied defining equation for `rhsEval`. -/
theorem rhsEval_def (m n : ℕ) {α : ℝ≥0} (a : JetInput m n → (Fin n → ℂ)) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) :
    rhsEval m n a R f =
      fun z ↦ a (z, jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) z) := by rfl

/-- Evaluation formula for `rhsEval`. -/
@[simp]
theorem rhsEval_apply (m n : ℕ) {α : ℝ≥0} (a : JetInput m n → (Fin n → ℂ)) (R : ℝ)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (z : ℂ) :
    rhsEval m n a R f z =
      a (z, jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) z) := by rfl

/-- Single-coordinate embedding `ℂ → JetSpace m n` placing `c` at `(p, j, i)` and `0` elsewhere. -/
noncomputable def jetUnit (m n : ℕ) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (c : ℂ) :
    JetSpace m n :=
  Pi.single p (Pi.single j (Pi.single i c))

/-- Unapplied defining equation for `jetUnit`. -/
theorem jetUnit_def (m n : ℕ) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) :
    jetUnit m n p j i =
      fun c : ℂ ↦ (Pi.single p (Pi.single j (Pi.single i c)) : JetSpace m n) := by rfl

/-- Norm preservation for `jetUnit`. -/
@[simp]
theorem norm_jetUnit (m n : ℕ) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (c : ℂ) :
    ‖jetUnit m n p j i c‖ = ‖c‖ := by
  classical
  simp [jetUnit_def, Pi.norm_single]

/-- Decomposition of any jet vector into single-coordinate embeddings `jetUnit`. -/
private lemma jetSpace_eq_sum_jetUnit {m n : ℕ} (v : JetSpace m n) :
    v = ∑ p : Fin m, ∑ j : Fin n, ∑ i : Fin (p.1 + 1), jetUnit m n p j i (v p j i) := by
  classical
  ext p' j' i'
  simp only [jetUnit_def, Finset.sum_apply]
  rw [Finset.sum_eq_single p' (fun p _ hp ↦ by simp [Pi.single_eq_of_ne (Ne.symm hp)]) (by simp)]
  simp_rw [Pi.single_eq_same]
  rw [Finset.sum_eq_single j' (fun j _ hj ↦ by simp [Pi.single_eq_of_ne (Ne.symm hj)]) (by simp)]
  simp_rw [Pi.single_eq_same]
  rw [Finset.sum_eq_single i' (fun i _ hi ↦ by simp [Pi.single_eq_of_ne (Ne.symm hi)]) (by simp)]
  simp [Pi.single_eq_same]

/-- Every `ℝ`-linear map `T : ℂ →ₗ[ℝ] ℂ` decomposes into `w` and `conj w` components. -/
private lemma realLinear_wirtinger_decomp (T : ℂ →ₗ[ℝ] ℂ) (w : ℂ) :
    T w = (2 : ℂ)⁻¹ * (T 1 + -Complex.I * T Complex.I) * w +
      (2 : ℂ)⁻¹ * (T 1 + Complex.I * T Complex.I) * conj w := by
  set a : ℂ := (w.re : ℂ)
  set b : ℂ := (w.im : ℂ)
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  have hTw : T w = a * T 1 + b * T Complex.I := by
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hcw : conj w = a - b * Complex.I := by apply Complex.ext <;> simp [a, b]
  have hw' : w = a + b * Complex.I := (Complex.re_add_im w).symm
  rw [hTw, hcw, hw']
  linear_combination b * T Complex.I * Complex.I_sq

/-- Integrated Wirtinger directional derivative `(1/2) ∫₀¹ (L(q t) u₁ r + s · L(q t) u₂ r) dt`
of `a` along a curve `q : ℝ → JetInput m n`. -/
noncomputable def rhsWirtingerIntegral {m n : ℕ} (R₀ : ℝ) (a : JetInput m n → (Fin n → ℂ))
    (q : ℝ → JetInput m n) (u₁ u₂ : JetInput m n) (s : ℂ) (r : Fin n) : ℂ :=
  ∫ t in (0 : ℝ)..1, (2 : ℂ)⁻¹ *
    (fderivWithin ℝ a (jetDomain m n R₀) (q t) u₁ r +
      s * fderivWithin ℝ a (jetDomain m n R₀) (q t) u₂ r)

/-- Defining equation for `rhsWirtingerIntegral`. -/
theorem rhsWirtingerIntegral_def {m n : ℕ} (R₀ : ℝ) (a : JetInput m n → (Fin n → ℂ))
    (q : ℝ → JetInput m n) (u₁ u₂ : JetInput m n) (s : ℂ) (r : Fin n) :
    rhsWirtingerIntegral R₀ a q u₁ u₂ s r =
      ∫ t in (0 : ℝ)..1, (2 : ℂ)⁻¹ *
        (fderivWithin ℝ a (jetDomain m n R₀) (q t) u₁ r +
          s * fderivWithin ℝ a (jetDomain m n R₀) (q t) u₂ r) := by rfl

/-- Integrated holomorphic Wirtinger jet coefficient `A^{p,j}_{i,p-i}` for `rhsEval f - rhsEval g`
in component `r`. -/
noncomputable def rhsJetCoeff (m n : ℕ) {α : ℝ≥0} (R₀ R : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (f g : Fin n → DiskCkAlphaZeroSpace m α R)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (ζ : ℂ) : ℂ :=
  rhsWirtingerIntegral R₀ a
    (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
      (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
    (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) (-Complex.I) r

/-- Unapplied defining equation for `rhsJetCoeff`. -/
theorem rhsJetCoeff_def (m n : ℕ) {α : ℝ≥0} (R₀ R : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (f g : Fin n → DiskCkAlphaZeroSpace m α R)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) :
    rhsJetCoeff m n R₀ R a f g r p j i = fun ζ ↦
      rhsWirtingerIntegral R₀ a
        (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
          (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
        (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) (-Complex.I) r := by rfl

/-- Evaluation formula for `rhsJetCoeff`. -/
@[simp]
theorem rhsJetCoeff_apply (m n : ℕ) {α : ℝ≥0} (R₀ R : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (f g : Fin n → DiskCkAlphaZeroSpace m α R)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (ζ : ℂ) :
    rhsJetCoeff m n R₀ R a f g r p j i ζ =
      rhsWirtingerIntegral R₀ a
        (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
          (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
        (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) (-Complex.I) r := by rfl

/-- Integrated conjugate Wirtinger jet coefficient `Ā^{p,j}_{i,p-i}` for `rhsEval f - rhsEval g`
in component `r`. -/
noncomputable def rhsJetConjCoeff (m n : ℕ) {α : ℝ≥0} (R₀ R : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (f g : Fin n → DiskCkAlphaZeroSpace m α R)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (ζ : ℂ) : ℂ :=
  rhsWirtingerIntegral R₀ a
    (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
      (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
    (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) Complex.I r

/-- Unapplied defining equation for `rhsJetConjCoeff`. -/
theorem rhsJetConjCoeff_def (m n : ℕ) {α : ℝ≥0} (R₀ R : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (f g : Fin n → DiskCkAlphaZeroSpace m α R)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) :
    rhsJetConjCoeff m n R₀ R a f g r p j i = fun ζ ↦
      rhsWirtingerIntegral R₀ a
        (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
          (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
        (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) Complex.I r := by rfl

/-- Evaluation formula for `rhsJetConjCoeff`. -/
@[simp]
theorem rhsJetConjCoeff_apply (m n : ℕ) {α : ℝ≥0} (R₀ R : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (f g : Fin n → DiskCkAlphaZeroSpace m α R)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (ζ : ℂ) :
    rhsJetConjCoeff m n R₀ R a f g r p j i ζ =
      rhsWirtingerIntegral R₀ a
        (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
          (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
        (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) Complex.I r := by rfl

/-- Integrated holomorphic base-variable Wirtinger coefficient `B^r` along `t ↦ (t ζ, 0)`. -/
noncomputable def rhsBaseCoeff (m n : ℕ) (R₀ : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (r : Fin n) (ζ : ℂ) : ℂ :=
  rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0)) (1, 0) (Complex.I, 0) (-Complex.I) r

/-- Unapplied defining equation for `rhsBaseCoeff`. -/
theorem rhsBaseCoeff_def (m n : ℕ) (R₀ : ℝ) (a : JetInput m n → (Fin n → ℂ)) (r : Fin n) :
    rhsBaseCoeff m n R₀ a r = fun ζ ↦
      rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0))
        (1, 0) (Complex.I, 0) (-Complex.I) r := by rfl

/-- Evaluation formula for `rhsBaseCoeff`. -/
@[simp]
theorem rhsBaseCoeff_apply (m n : ℕ) (R₀ : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (r : Fin n) (ζ : ℂ) :
    rhsBaseCoeff m n R₀ a r ζ =
      rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0))
        (1, 0) (Complex.I, 0) (-Complex.I) r := by rfl

/-- Integrated conjugate base-variable Wirtinger coefficient `B̄^r` along `t ↦ (t ζ, 0)`. -/
noncomputable def rhsBaseConjCoeff (m n : ℕ) (R₀ : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (r : Fin n) (ζ : ℂ) : ℂ :=
  rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0)) (1, 0) (Complex.I, 0) Complex.I r

/-- Unapplied defining equation for `rhsBaseConjCoeff`. -/
theorem rhsBaseConjCoeff_def (m n : ℕ) (R₀ : ℝ) (a : JetInput m n → (Fin n → ℂ)) (r : Fin n) :
    rhsBaseConjCoeff m n R₀ a r = fun ζ ↦
      rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0)) (1, 0) (Complex.I, 0) Complex.I r := by
  rfl

/-- Evaluation formula for `rhsBaseConjCoeff`. -/
@[simp]
theorem rhsBaseConjCoeff_apply (m n : ℕ) (R₀ : ℝ)
    (a : JetInput m n → (Fin n → ℂ)) (r : Fin n) (ζ : ℂ) :
    rhsBaseConjCoeff m n R₀ a r ζ =
      rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0)) (1, 0) (Complex.I, 0) Complex.I r := by
  rfl

/-- `jetDomain m n R₀` has unique derivatives over `ℝ` whenever `0 < R₀`. -/
theorem uniqueDiffOn_jetDomain {m n : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) :
    UniqueDiffOn ℝ (jetDomain m n R₀) := by
  rw [jetDomain_def]; exact (uniqueDiffOn_closedBall_zero hR₀).prod uniqueDiffOn_univ

/-- Helper: `fderivWithin ℝ a (jetDomain m n R₀)` is continuous on `jetDomain m n R₀`. -/
private lemma continuousOn_fderivWithin_rhs {m n : ℕ} {α : ℝ≥0} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a) :
    ContinuousOn (fderivWithin ℝ a (jetDomain m n R₀)) (jetDomain m n R₀) :=
  ((contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_jetDomain hR₀)).mp
    (by simpa using (isRhsC1Alpha_iff.mp ha).1 :
      ContDiffOn ℝ ((0 : ℕ) + 1 : WithTop ℕ∞) a (jetDomain m n R₀))).2.2.continuousOn

/-- A `C^{1+α}` right-hand side `a` has bounded and `α`-Hölder Fréchet derivative on every compact
box `closedBall 0 R₀ ×ˢ closedBall 0 M`. -/
theorem isRhsC1Alpha_fderivWithin_bounds {m n : ℕ} {α : ℝ≥0} {R₀ M : ℝ}
    (hR₀ : 0 < R₀) (hM : 0 ≤ M) {a : JetInput m n → (Fin n → ℂ)}
    (ha : IsRhsC1Alpha m n α R₀ a) :
    ∃ M₁ H₁ : ℝ, 0 ≤ M₁ ∧ 0 ≤ H₁ ∧
      (∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M,
        ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁) ∧
      (∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M,
        ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M,
        ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
          H₁ * ‖q₁ - q₂‖ ^ (α : ℝ)) := by
  set K : Set (JetInput m n) := closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M
  obtain ⟨M₀, hM₀⟩ := ((isCompact_closedBall (0 : ℂ) R₀).prod
    (isCompact_closedBall (0 : JetSpace m n) M)).exists_bound_of_continuousOn
      ((continuousOn_fderivWithin_rhs hR₀ ha).mono fun q hq ↦ mem_jetDomain_iff.mpr hq.1)
  set H₁ : ℝ := (nnHolderNorm α (K.domRestrict (fderivWithin ℝ a (jetDomain m n R₀))) : ℝ)
  refine ⟨max M₀ 0, H₁, le_max_right _ _, NNReal.coe_nonneg _,
    fun q hq ↦ (hM₀ q hq).trans (le_max_left _ _), fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
  simpa only [domRestrict_apply, dist_eq_norm, Subtype.dist_eq, H₁] using
    ((isRhsC1Alpha_iff.mp ha).2 M hM).holderWith.dist_le (⟨q₁, hq₁⟩ : K) (⟨q₂, hq₂⟩ : K)

/-- Helper: `ℝ`-linear map `c ↦ L (0, jetUnit m n p j i c) r`. -/
private noncomputable def jetCoordLinearMap {m n : ℕ}
    (L : JetInput m n →L[ℝ] (Fin n → ℂ)) (r : Fin n)
    (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) : ℂ →ₗ[ℝ] ℂ where
  toFun c := L (0, jetUnit m n p j i c) r
  map_add' c₁ c₂ := by
    rw [show ((0 : ℂ), jetUnit m n p j i (c₁ + c₂)) =
        ((0 : ℂ), jetUnit m n p j i c₁) + ((0 : ℂ), jetUnit m n p j i c₂) from
      Prod.ext (by simp) (by simp [jetUnit_def, Pi.single_add]), map_add, Pi.add_apply]
  map_smul' s c := by
    have hju : jetUnit m n p j i (s • c) = s • jetUnit m n p j i c := by
      rw [jetUnit_def]; dsimp only; rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_smul]
    rw [show ((0 : ℂ), jetUnit m n p j i (s • c)) = s • ((0 : ℂ), jetUnit m n p j i c) from
      Prod.ext (by simp) hju, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Helper: `ℝ`-linear map `c ↦ L (c, 0) r`. -/
private noncomputable def baseCoordLinearMap {m n : ℕ}
    (L : JetInput m n →L[ℝ] (Fin n → ℂ)) (r : Fin n) : ℂ →ₗ[ℝ] ℂ where
  toFun c := L (c, 0) r
  map_add' c₁ c₂ := by
    rw [show (c₁ + c₂, (0 : JetSpace m n)) = (c₁, 0) + (c₂, 0) from Prod.ext rfl (by simp),
      map_add, Pi.add_apply]
  map_smul' s c := by
    rw [show (s • c, (0 : JetSpace m n)) = s • (c, (0 : JetSpace m n)) from Prod.ext rfl (by simp),
      map_smul, Pi.smul_apply, RingHom.id_apply]

/-- Linearity of `wirtingerIter` for differences in `DiskCkAlphaZeroSpace`. -/
private lemma wirtingerIter_sub_toFun {m : ℕ} {α : ℝ≥0} {R : ℝ} (hR : 0 < R)
    (f g : DiskCkAlphaZeroSpace m α R) {i j : ℕ} (hij : i + j ≤ m) :
    EqOn (wirtingerIter (closedBall (0 : ℂ) R) i j (f - g).toFun)
      (wirtingerIter (closedBall (0 : ℂ) R) i j f.toFun -
        wirtingerIter (closedBall (0 : ℂ) R) i j g.toFun) (closedBall (0 : ℂ) R) := by
  have huD := uniqueDiffOn_closedBall_zero hR
  have hcdf := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp f.mem).1).1
  have hcdg := (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp g.mem).1).1
  intro z hz
  have hsub : (f - g).toFun = f.toFun + fun w ↦ (-1 : ℂ) • g.toFun w := by
    ext w; simp [sub_eq_add_neg]
  have hadd := wirtingerIter_add huD (i := i) (j := j)
    (hcdf.of_le (by exact_mod_cast hij)) ((hcdg.const_smul (-1 : ℂ)).of_le (by exact_mod_cast hij))
  have hneg := wirtingerIter_smul_complex huD (-1 : ℂ) (i := i) (j := j)
    (hcdg.of_le (by exact_mod_cast hij))
  rw [hsub, hadd hz, Pi.add_apply,
    show wirtingerIter (closedBall (0 : ℂ) R) i j (fun w ↦ (-1 : ℂ) • g.toFun w) z =
      wirtingerIter (closedBall (0 : ℂ) R) i j ((-1 : ℂ) • g.toFun) z from rfl,
    hneg hz, Pi.smul_apply, smul_eq_mul, neg_one_mul, Pi.sub_apply, sub_eq_add_neg]

/-- Helper: `IntervalIntegrable` of a finite sum `fun t ↦ ∑ i ∈ s, F i t`. -/
private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, F i t) volume 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Helper: directional derivative `t ↦ D a(q t)(u) r` is continuous on `[0, 1]`. -/
private lemma continuousOn_fderiv_eval_curve {m n : ℕ} {α : ℝ≥0} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    {q : ℝ → JetInput m n} (hq_cont : ContinuousOn q (Icc (0 : ℝ) 1))
    (hq_mem : MapsTo q (Icc (0 : ℝ) 1) (jetDomain m n R₀)) (u : JetInput m n) (r : Fin n) :
    ContinuousOn (fun t : ℝ ↦ fderivWithin ℝ a (jetDomain m n R₀) (q t) u r) (Icc (0 : ℝ) 1) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℂ) r).continuous.comp_continuousOn
    ((ContinuousLinearMap.apply ℝ (Fin n → ℂ) u).continuous.comp_continuousOn
      ((continuousOn_fderivWithin_rhs hR₀ ha).comp hq_cont hq_mem))

/-- Helper: FTC for `a (q 1) r - a (q 0) r` along a constant-velocity curve `q` in `jetDomain`. -/
private lemma rhs_ftc_along_curve {m n : ℕ} {α : ℝ≥0} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    {q : ℝ → JetInput m n} {v : JetInput m n}
    (hq_cont : ContinuousOn q (Icc (0 : ℝ) 1))
    (hq_mem : MapsTo q (Icc (0 : ℝ) 1) (jetDomain m n R₀))
    (hq_deriv : ∀ t : ℝ, HasDerivAt q v t) (r : Fin n) :
    a (q 1) r - a (q 0) r =
      ∫ t in (0 : ℝ)..1, fderivWithin ℝ a (jetDomain m n R₀) (q t) v r := by
  have hdiff : DifferentiableOn ℝ a (jetDomain m n R₀) :=
    (isRhsC1Alpha_iff.mp ha).1.differentiableOn one_ne_zero
  exact (integral_eq_sub_of_hasDerivWithinAt_Icc
    (fun t ht ↦ hasDerivWithinAt_pi.mp
      ((hdiff (q t) (hq_mem ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
        (hq_deriv t).hasDerivWithinAt hq_mem) r)
    (continuousOn_fderiv_eval_curve hR₀ ha hq_cont hq_mem v r)).symm

/-- Helper: `IntervalIntegrable` on `[0, 1]` for the integrand of `rhsWirtingerIntegral`. -/
private lemma intervalIntegrable_wirtinger_part {m n : ℕ} {α : ℝ≥0} {R₀ : ℝ} (hR₀ : 0 < R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    {q : ℝ → JetInput m n} (hq_cont : ContinuousOn q (Icc (0 : ℝ) 1))
    (hq_mem : MapsTo q (Icc (0 : ℝ) 1) (jetDomain m n R₀))
    (u₁ u₂ : JetInput m n) (s : ℂ) (r : Fin n) :
    IntervalIntegrable (fun t : ℝ ↦ (2 : ℂ)⁻¹ *
      (fderivWithin ℝ a (jetDomain m n R₀) (q t) u₁ r +
        s * fderivWithin ℝ a (jetDomain m n R₀) (q t) u₂ r)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le zero_le_one]
  exact continuousOn_const.mul ((continuousOn_fderiv_eval_curve hR₀ ha hq_cont hq_mem u₁ r).add
    (continuousOn_const.mul (continuousOn_fderiv_eval_curve hR₀ ha hq_cont hq_mem u₂ r)))

/-- Integral Wirtinger decomposition of `rhsEval f - rhsEval g` in component `r`. -/
theorem rhsEval_sub_eq_sum_wirtinger {m n : ℕ} {α : ℝ≥0} {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f g : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n)
    {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) R) :
    rhsEval m n a R f ζ r - rhsEval m n a R g ζ r =
      ∑ p : Fin m, ∑ j : Fin n, ∑ i : Fin (p.1 + 1),
        (rhsJetCoeff m n R₀ R a f g r p j i ζ *
            wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j - g j).toFun ζ +
          rhsJetConjCoeff m n R₀ R a f g r p j i ζ *
            conj (wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j - g j).toFun ζ)) := by
  set wf : JetSpace m n := jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (f j).toFun w) ζ
  set wg : JetSpace m n := jetEval (closedBall (0 : ℂ) R) m n (fun w j ↦ (g j).toFun w) ζ
  set v : JetSpace m n := wf - wg
  let q : ℝ → JetInput m n := fun t ↦
    (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
      (fun w j ↦ (f j).toFun w) (fun w j ↦ (g j).toFun w) t ζ)
  have hq_eq : ∀ t : ℝ, q t = (ζ, wg) + t • (0, v) := fun t ↦
    Prod.ext (by simp [q]) (by
      simp only [q, jetConvexComb_eq_smul_add, Prod.snd_add, Prod.smul_snd, wf, wg, v,
        smul_sub, sub_smul, one_smul]; abel)
  have hq_mem : MapsTo q (Icc (0 : ℝ) 1) (jetDomain m n R₀) :=
    fun _ _ ↦ mem_jetDomain_iff.mpr (closedBall_subset_closedBall hRR₀ hζ)
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) := by
    rw [show q = fun t : ℝ ↦ (ζ, wg) + t • (0, v) from funext hq_eq]; fun_prop
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (0, v) t := fun t ↦ by
    rw [show q = fun s : ℝ ↦ (ζ, wg) + s • (0, v) from funext hq_eq]
    simpa using (hasDerivAt_id t |>.smul_const ((0 : ℂ), v)).const_add (ζ, wg)
  have hftc : rhsEval m n a R f ζ r - rhsEval m n a R g ζ r =
      ∫ t in (0 : ℝ)..1, fderivWithin ℝ a (jetDomain m n R₀) (q t) (0, v) r := by
    have h := rhs_ftc_along_curve hR₀ ha hq_cont hq_mem hq_deriv r
    simpa [q, jetConvexComb_eq_smul_add, rhsEval_apply] using h
  rw [hftc]
  have hpt : ∀ t : ℝ, fderivWithin ℝ a (jetDomain m n R₀) (q t) (0, v) r =
      ∑ p : Fin m, ∑ j : Fin n, ∑ i : Fin (p.1 + 1),
        let L := fderivWithin ℝ a (jetDomain m n R₀) (q t)
        ((2 : ℂ)⁻¹ * (L (0, jetUnit m n p j i 1) r +
              -Complex.I * L (0, jetUnit m n p j i Complex.I) r) * v p j i +
          (2 : ℂ)⁻¹ * (L (0, jetUnit m n p j i 1) r +
              Complex.I * L (0, jetUnit m n p j i Complex.I) r) * conj (v p j i)) := fun t ↦ by
    set L := fderivWithin ℝ a (jetDomain m n R₀) (q t)
    have hv : ((0 : ℂ), v) = ∑ p : Fin m, ∑ j : Fin n, ∑ i : Fin (p.1 + 1),
        ((0 : ℂ), jetUnit m n p j i (v p j i)) :=
      Prod.ext (by simp [Prod.fst_sum])
        (by simp only [Prod.snd_sum]; exact jetSpace_eq_sum_jetUnit v)
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, Finset.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦
      realLinear_wirtinger_decomp (jetCoordLinearMap L r p j i) (v p j i)
  have hint_t : ∀ (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) (s : ℂ),
      IntervalIntegrable (fun t : ℝ ↦ (2 : ℂ)⁻¹ *
        (fderivWithin ℝ a (jetDomain m n R₀) (q t) (0, jetUnit m n p j i 1) r +
          s * fderivWithin ℝ a (jetDomain m n R₀) (q t) (0, jetUnit m n p j i Complex.I) r))
        volume 0 1 := fun p j i s ↦
    intervalIntegrable_wirtinger_part hR₀ ha hq_cont hq_mem _ _ s r
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral.integral_add ((hint_t p j i (-Complex.I)).mul_const _)
          ((hint_t p j i Complex.I).mul_const _),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
        have hv_eq : v p j i =
            wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j - g j).toFun ζ := by
          have hv0 : v p j i = (wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (f j).toFun -
              wirtingerIter (closedBall (0 : ℂ) R) i.1 (p.1 - i.1) (g j).toFun) ζ := by
            simp [v, wf, wg, jetEval_apply]
          rw [hv0]
          exact (wirtingerIter_sub_toFun hR (f j) (g j)
            (i := i.1) (j := p.1 - i.1) (by omega) hζ).symm
        rw [hv_eq, rhsJetCoeff_apply, rhsJetConjCoeff_apply, rhsWirtingerIntegral_def,
          rhsWirtingerIntegral_def]
      · exact fun i _ ↦ ((hint_t p j i (-Complex.I)).mul_const _).add
          ((hint_t p j i Complex.I).mul_const _)
    · exact fun j _ ↦ intervalIntegrable_finset_sum_fun Finset.univ _ fun i _ ↦
        ((hint_t p j i (-Complex.I)).mul_const _).add ((hint_t p j i Complex.I).mul_const _)
  · exact fun p _ ↦ intervalIntegrable_finset_sum_fun Finset.univ _ fun j _ ↦
      intervalIntegrable_finset_sum_fun Finset.univ _ fun i _ ↦
        ((hint_t p j i (-Complex.I)).mul_const _).add ((hint_t p j i Complex.I).mul_const _)

/-- Integral Wirtinger decomposition of `rhsEval 0 ζ r - a (0, 0) r`. -/
theorem rhsEval_zero_sub_origin_eq {m n : ℕ} {α : ℝ≥0} {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hRR₀ : R ≤ R₀)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (r : Fin n) {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) R) :
    rhsEval m n a R (0 : Fin n → DiskCkAlphaZeroSpace m α R) ζ r - a (0, 0) r =
      rhsBaseCoeff m n R₀ a r ζ * ζ + rhsBaseConjCoeff m n R₀ a r ζ * conj ζ := by
  let q : ℝ → JetInput m n := fun t ↦ ((t : ℂ) * ζ, 0)
  have hq_mem : MapsTo q (Icc (0 : ℝ) 1) (jetDomain m n R₀) := fun t ht ↦ by
    rw [mem_jetDomain_iff]
    simpa only [q, zero_add, sub_zero] using segment_mapsTo_closedBall
      (mem_closedBall_self hR₀.le) (closedBall_subset_closedBall hRR₀ hζ) ht
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) :=
    ((Complex.ofRealCLM.continuous.mul continuous_const).prodMk continuous_const).continuousOn
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (ζ, 0) t := fun t ↦
    ((by simpa [one_mul] using Complex.ofRealCLM.hasDerivAt.mul_const ζ :
      HasDerivAt (fun s : ℝ ↦ (s : ℂ) * ζ) ζ t)).prodMk (hasDerivAt_const t (0 : JetSpace m n))
  have hftc : rhsEval m n a R (0 : Fin n → DiskCkAlphaZeroSpace m α R) ζ r - a (0, 0) r =
      ∫ t in (0 : ℝ)..1, fderivWithin ℝ a (jetDomain m n R₀) (q t) (ζ, 0) r := by
    have h := rhs_ftc_along_curve hR₀ ha hq_cont hq_mem hq_deriv r
    have hjet0 : jetEval (closedBall (0 : ℂ) R) m n
        (fun w j ↦ ((0 : Fin n → DiskCkAlphaZeroSpace m α R) j).toFun w) ζ = 0 := by
      ext p j i
      rw [jetEval_apply,
        show (fun w : ℂ ↦ ((0 : Fin n → DiskCkAlphaZeroSpace m α R) j).toFun w) = 0 from rfl,
        wirtingerIter_zero]; rfl
    rw [rhsEval_apply, hjet0]; simpa [q] using h
  rw [hftc]
  have hpt : ∀ t : ℝ, fderivWithin ℝ a (jetDomain m n R₀) (q t) (ζ, 0) r =
      let L := fderivWithin ℝ a (jetDomain m n R₀) (q t)
      (2 : ℂ)⁻¹ * (L (1, 0) r + -Complex.I * L (Complex.I, 0) r) * ζ +
        (2 : ℂ)⁻¹ * (L (1, 0) r + Complex.I * L (Complex.I, 0) r) * conj ζ := fun t ↦
    realLinear_wirtinger_decomp (baseCoordLinearMap (fderivWithin ℝ a (jetDomain m n R₀) (q t)) r) ζ
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_wirtinger_part hR₀ ha hq_cont hq_mem _ _ (-Complex.I) r).mul_const _)
      ((intervalIntegrable_wirtinger_part hR₀ ha hq_cont hq_mem _ _ Complex.I r).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
    rhsBaseCoeff_apply, rhsBaseConjCoeff_apply, rhsWirtingerIntegral_def, rhsWirtingerIntegral_def]

/-- Unified `C^α` Hölder bound for `rhsWirtingerIntegral` along any Lipschitz family of curves
`q : ℝ → ℂ → JetInput m n` in `closedBall 0 R₀ ×ˢ closedBall 0 M`. -/
private lemma integral_wirtinger_coeff_holder_bound {m n : ℕ} {α : ℝ≥0}
    {R₀ R M M₁ H₁ : ℝ} (L_lip : ℝ) (hR₀ : 0 < R₀) (hR : 0 < R) (hα₀ : 0 < (α : ℝ))
    (hH₁ : 0 ≤ H₁) (hL : 0 ≤ L_lip)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (hbd : ∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M,
      ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁)
    (hhol : ∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M,
      ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M,
      ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
        H₁ * ‖q₁ - q₂‖ ^ (α : ℝ))
    {q : ℝ → ℂ → JetInput m n}
    (hq_cont : ∀ ζ ∈ closedBall (0 : ℂ) R, ContinuousOn (fun t ↦ q t ζ) (Icc (0 : ℝ) 1))
    (hq_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) R,
      q t ζ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) M)
    (hq_lip : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ζ ∈ closedBall (0 : ℂ) R, ∀ ζ' ∈ closedBall (0 : ℂ) R,
      ‖q t ζ' - q t ζ‖ ≤ L_lip * ‖ζ' - ζ‖)
    {u₁ u₂ : JetInput m n} (hu₁ : ‖u₁‖ ≤ 1) (hu₂ : ‖u₂‖ ≤ 1)
    {s : ℂ} (hs : ‖s‖ = 1) (r : Fin n) :
    let G : ℂ → ℂ := fun ζ ↦ rhsWirtingerIntegral R₀ a (fun t ↦ q t ζ) u₁ u₂ s r
    ContinuousOn G (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict G) ∧
      diskHolderNorm α R G ≤ M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ)) := by
  intro G
  set D := closedBall (0 : ℂ) R
  have hlin_bd : ∀ L : JetInput m n →L[ℝ] (Fin n → ℂ),
      ‖(2 : ℂ)⁻¹ * (L u₁ r + s * L u₂ r)‖ ≤ ‖L‖ := fun L ↦ by
    have h1 := (norm_le_pi_norm (L u₁) r).trans ((L.le_opNorm u₁).trans
      (mul_le_of_le_one_right (norm_nonneg L) hu₁))
    have h2 := (norm_le_pi_norm (L u₂) r).trans ((L.le_opNorm u₂).trans
      (mul_le_of_le_one_right (norm_nonneg L) hu₂))
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have h3 : ‖L u₁ r + s * L u₂ r‖ ≤ ‖L u₁ r‖ + ‖s‖ * ‖L u₂ r‖ :=
      (norm_add_le _ _).trans (by rw [norm_mul])
    rw [hs, one_mul] at h3; linarith
  have hint : ∀ ζ ∈ D, IntervalIntegrable (fun t : ℝ ↦ (2 : ℂ)⁻¹ *
      (fderivWithin ℝ a (jetDomain m n R₀) (q t ζ) u₁ r +
        s * fderivWithin ℝ a (jetDomain m n R₀) (q t ζ) u₂ r)) volume 0 1 := fun ζ hζ ↦
    intervalIntegrable_wirtinger_part hR₀ ha (hq_cont ζ hζ)
      (fun t ht ↦ mem_jetDomain_iff.mpr (hq_mem t ht ζ hζ).1) u₁ u₂ s r
  set C : ℝ≥0 := ⟨H₁ * L_lip ^ (α : ℝ), mul_nonneg hH₁ (Real.rpow_nonneg hL _)⟩
  have hhw : HolderOnWith C α G D := HolderOnWith.of_dist_le fun ζ' hζ' ζ hζ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : G ζ' - G ζ = ∫ t in (0 : ℝ)..1,
        let L := fderivWithin ℝ a (jetDomain m n R₀) (q t ζ') -
          fderivWithin ℝ a (jetDomain m n R₀) (q t ζ)
        (2 : ℂ)⁻¹ * (L u₁ r + s * L u₂ r) := by
      simp only [G, rhsWirtingerIntegral_def]
      rw [← intervalIntegral.integral_sub (hint ζ' hζ') (hint ζ hζ)]
      exact intervalIntegral.integral_congr fun t _ ↦ by simp only [sub_apply, Pi.sub_apply]; ring
    rw [hsub]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (C : ℝ) * ‖ζ' - ζ‖ ^ (α : ℝ)) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
        refine (hlin_bd (fderivWithin ℝ a (jetDomain m n R₀) (q t ζ') -
          fderivWithin ℝ a (jetDomain m n R₀) (q t ζ))).trans ?_
        have hh := hhol (q t ζ') (hq_mem t ht' ζ' hζ') (q t ζ) (hq_mem t ht' ζ hζ)
        have hl := Real.rpow_le_rpow (norm_nonneg _) (hq_lip t ht' ζ hζ ζ' hζ')
          (NNReal.coe_nonneg α)
        rw [Real.mul_rpow hL (norm_nonneg _)] at hl
        exact hh.trans ((mul_le_mul_of_nonneg_left hl hH₁).trans_eq
          (by change _ = (H₁ * L_lip ^ (α : ℝ)) * _; ring))
    simpa only [sub_zero, abs_one, mul_one] using hle
  have hsup : diskSupNorm R G ≤ M₁ := diskSupNorm_le hR.le fun ζ hζ ↦ by
    simp only [G, rhsWirtingerIntegral_def]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M₁) fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        exact (hlin_bd _).trans (hbd (q t ζ) (hq_mem t ⟨ht.1.le, ht.2⟩ ζ hζ))
    simpa only [sub_zero, abs_one, mul_one] using hle
  refine ⟨hhw.continuousOn (NNReal.coe_pos.mp hα₀), (HolderWith.restrict_iff.mpr hhw).memHolder, ?_⟩
  rw [diskHolderNorm_def]
  exact add_le_add hsup (mul_le_mul_of_nonneg_left (holderSeminorm_le_of_holderOnWith hhw)
    (Real.rpow_nonneg (by linarith) _))

/-- Hölder regularity and norm bounds for `rhsJetCoeff` (`A^{p,j}_{i,p-i}`) and
`rhsJetConjCoeff` (`Ā^{p,j}_{i,p-i}`). -/
theorem rhsJetCoeff_holder_bound {m n : ℕ} {α : ℝ≥0} {R₀ R γ M₁ H₁ : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    (hγ : 0 ≤ γ) (hH₁ : 0 ≤ H₁)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (hbd : ∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁)
    (hhol : ∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
        H₁ * ‖q₁ - q₂‖ ^ (α : ℝ))
    {f g : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (hg : ‖g‖ ≤ γ)
    (r : Fin n) (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)) :
    let L_lip : ℝ := 1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ
    (ContinuousOn (rhsJetCoeff m n R₀ R a f g r p j i) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (rhsJetCoeff m n R₀ R a f g r p j i)) ∧
      diskHolderNorm α R (rhsJetCoeff m n R₀ R a f g r p j i) ≤
        M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ))) ∧
    (ContinuousOn (rhsJetConjCoeff m n R₀ R a f g r p j i) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (rhsJetConjCoeff m n R₀ R a f g r p j i)) ∧
      diskHolderNorm α R (rhsJetConjCoeff m n R₀ R a f g r p j i) ≤
        M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ))) := by
  intro L_lip
  have hsum_nn : 0 ≤ ∑ q : Fin m, R ^ (m - q.1 - 1) :=
    Finset.sum_nonneg fun q _ ↦ pow_nonneg hR.le _
  have hL_ge1 : 1 ≤ L_lip := by
    have : 0 ≤ 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ := by positivity
    linarith
  have haux : ∀ s : ℂ, ‖s‖ = 1 →
      let G : ℂ → ℂ := fun ζ ↦ rhsWirtingerIntegral R₀ a
        (fun t ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
          (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
        (0, jetUnit m n p j i 1) (0, jetUnit m n p j i Complex.I) s r
      ContinuousOn G (closedBall (0 : ℂ) R) ∧
        MemHolder α ((closedBall (0 : ℂ) R).domRestrict G) ∧
        diskHolderNorm α R G ≤ M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ)) := fun s hs ↦
    integral_wirtinger_coeff_holder_bound L_lip hR₀ hR hα₀ hH₁ (by linarith) ha hbd hhol
      (q := fun t ζ ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
        (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ))
      (fun ζ _ ↦ by
        rw [show (fun t : ℝ ↦ (ζ, jetConvexComb (closedBall (0 : ℂ) R) m n
              (fun w j' ↦ (f j').toFun w) (fun w j' ↦ (g j').toFun w) t ζ)) =
            fun t : ℝ ↦ (ζ, t • jetEval (closedBall (0 : ℂ) R) m n (fun w j' ↦ (f j').toFun w) ζ +
              (1 - t) • jetEval (closedBall (0 : ℂ) R) m n (fun w j' ↦ (g j').toFun w) ζ) from
          funext fun t ↦ Prod.ext rfl (jetConvexComb_eq_smul_add _ _ _ _ _ _ _)]
        fun_prop)
      (fun t ht ζ hζ ↦ ⟨closedBall_subset_closedBall hRR₀ hζ,
        mem_closedBall_zero_iff.mpr (norm_jetConvexComb_le hR hRR₀ hα₁ hγ hf hg ht hζ)⟩)
      (fun t ht ζ hζ ζ' hζ' ↦ by
        rw [Prod.norm_def]
        exact max_le (le_mul_of_one_le_left (norm_nonneg _) hL_ge1)
          ((norm_jetConvexComb_sub_le hR hα₁ hγ hf hg ht hζ hζ').trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))))
      (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hs r
  exact ⟨by simpa only [← rhsJetCoeff_def] using haux (-Complex.I) (by simp),
    by simpa only [← rhsJetConjCoeff_def] using haux Complex.I (by simp)⟩

/-- Hölder regularity and norm bounds for `rhsBaseCoeff` (`B^r`) and
`rhsBaseConjCoeff` (`B̄^r`). -/
private theorem rhsBaseCoeff_holder_bound {m n : ℕ} {α : ℝ≥0} {R₀ R M₁ H₁ : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα₀ : 0 < (α : ℝ)) (hH₁ : 0 ≤ H₁)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (hbd : ∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0,
      ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁)
    (hhol : ∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0,
      ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0,
      ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
        H₁ * ‖q₁ - q₂‖ ^ (α : ℝ))
    (r : Fin n) :
    (ContinuousOn (rhsBaseCoeff m n R₀ a r) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (rhsBaseCoeff m n R₀ a r)) ∧
      diskHolderNorm α R (rhsBaseCoeff m n R₀ a r) ≤ M₁ + (2 * R) ^ (α : ℝ) * H₁) ∧
    (ContinuousOn (rhsBaseConjCoeff m n R₀ a r) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (rhsBaseConjCoeff m n R₀ a r)) ∧
      diskHolderNorm α R (rhsBaseConjCoeff m n R₀ a r) ≤ M₁ + (2 * R) ^ (α : ℝ) * H₁) := by
  have haux : ∀ s : ℂ, ‖s‖ = 1 →
      let G : ℂ → ℂ :=
        fun ζ ↦ rhsWirtingerIntegral R₀ a (fun t ↦ ((t : ℂ) * ζ, 0)) (1, 0) (Complex.I, 0) s r
      ContinuousOn G (closedBall (0 : ℂ) R) ∧
        MemHolder α ((closedBall (0 : ℂ) R).domRestrict G) ∧
        diskHolderNorm α R G ≤ M₁ + (2 * R) ^ (α : ℝ) * H₁ := fun s hs ↦ by
    simpa only [Real.one_rpow, mul_one] using
      integral_wirtinger_coeff_holder_bound 1 hR₀ hR hα₀ hH₁ zero_le_one ha hbd hhol
        (q := fun t ζ ↦ ((t : ℂ) * ζ, (0 : JetSpace m n)))
        (fun ζ _ ↦ ((Complex.ofRealCLM.continuous.mul continuous_const).prodMk
          continuous_const).continuousOn)
        (fun t ht ζ hζ ↦ ⟨by
          simpa only [zero_add, sub_zero] using segment_mapsTo_closedBall
            (mem_closedBall_self hR₀.le) (closedBall_subset_closedBall hRR₀ hζ) ht,
          mem_closedBall_self le_rfl⟩)
        (fun t ht ζ _ ζ' _ ↦ by
          rw [Prod.norm_def, one_mul]
          refine max_le ?_ (by simp)
          simp only [Prod.fst_sub]
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2)
        (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) hs r
  exact ⟨by simpa only [← rhsBaseCoeff_def] using haux (-Complex.I) (by simp),
    by simpa only [← rhsBaseConjCoeff_def] using haux Complex.I (by simp)⟩

/-- Helper: finite sums preserve `ContinuousOn`, `MemHolder`, and sum `diskHolderNorm` bounds. -/
private lemma diskHolderNorm_finset_sum_props {ι : Type*} {α : ℝ≥0} {R : ℝ} (hR : 0 ≤ R)
    (s : Finset ι) (F : ι → ℂ → ℂ) (B : ι → ℝ)
    (h : ∀ i ∈ s, ContinuousOn (F i) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (F i)) ∧
      diskHolderNorm α R (F i) ≤ B i) :
    ContinuousOn (∑ i ∈ s, F i) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (∑ i ∈ s, F i)) ∧
      diskHolderNorm α R (∑ i ∈ s, F i) ≤ ∑ i ∈ s, B i := by
  classical
  have hcm : ContinuousOn (∑ i ∈ s, F i) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (∑ i ∈ s, F i)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact ⟨continuousOn_const, memHolder_zero⟩
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      obtain ⟨hct, hmt⟩ := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
      exact ⟨(h a (Finset.mem_insert_self a t)).1.add hct,
        (h a (Finset.mem_insert_self a t)).2.1.add hmt⟩
  exact ⟨hcm.1, hcm.2, (diskHolderNorm_sum_le hR s F (fun i hi ↦ (h i hi).1)
    (fun i hi ↦ (h i hi).2.1)).trans (Finset.sum_le_sum fun i hi ↦ (h i hi).2.2)⟩

/-- Helper: explicit `C^α` regularity and contraction estimate for `rhsEval f - rhsEval g`. -/
private lemma rhsEval_sub_holder_explicit {m n : ℕ} {α : ℝ≥0} {R₀ R γ M₁ H₁ : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    (hγ : 0 ≤ γ) (hM₁ : 0 ≤ M₁) (hH₁ : 0 ≤ H₁)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (hbd : ∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁)
    (hhol : ∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
        H₁ * ‖q₁ - q₂‖ ^ (α : ℝ))
    {f g : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (hg : ‖g‖ ≤ γ) (r : Fin n) :
    let L_lip : ℝ := 1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ
    let diff : ℂ → ℂ := fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r
    ContinuousOn diff (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict diff) ∧
      diskHolderNorm α R diff ≤
        (∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) *
          (M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ))) * ‖f - g‖ := by
  intro L_lip diff
  set D := closedBall (0 : ℂ) R
  set K_coeff : ℝ := M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ))
  have hsum_nn : 0 ≤ ∑ q : Fin m, R ^ (m - q.1 - 1) :=
    Finset.sum_nonneg fun q _ ↦ pow_nonneg hR.le _
  have hK_nn : 0 ≤ K_coeff := by
    have hLnn : 0 ≤ L_lip := by positivity
    exact add_nonneg hM₁ (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg hH₁ (Real.rpow_nonneg hLnn _)))
  let term : (p : Fin m) → Fin n → Fin (p.1 + 1) → ℂ → ℂ := fun p j i ζ ↦
    rhsJetCoeff m n R₀ R a f g r p j i ζ *
      wirtingerIter D i.1 (p.1 - i.1) (f j - g j).toFun ζ +
    rhsJetConjCoeff m n R₀ R a f g r p j i ζ *
      conj (wirtingerIter D i.1 (p.1 - i.1) (f j - g j).toFun ζ)
  have heq : EqOn diff (∑ p : Fin m, ∑ j : Fin n, ∑ i : Fin (p.1 + 1), term p j i) D :=
    fun ζ hζ ↦ by
      simpa only [Finset.sum_apply, term] using
        rhsEval_sub_eq_sum_wirtinger hR₀ hR hRR₀ ha f g r hζ
  have hterm : ∀ (p : Fin m) (j : Fin n) (i : Fin (p.1 + 1)),
      ContinuousOn (term p j i) D ∧ MemHolder α (D.domRestrict (term p j i)) ∧
      diskHolderNorm α R (term p j i) ≤
        2 * (6 : ℝ) ^ m * R ^ (m - p.1) * K_coeff * ‖f - g‖ := fun p j i ↦ by
    obtain ⟨⟨hcA, hmA, hbdA⟩, ⟨hcAb, hmAb, hbdAb⟩⟩ :=
      rhsJetCoeff_holder_bound hR₀ hR hRR₀ hα₀ hα₁ hγ hH₁ ha hbd hhol hf hg r p j i
    set d : ℂ → ℂ := wirtingerIter D i.1 (p.1 - i.1) (f j - g j).toFun
    have hcd_d : ContinuousOn d D :=
      (contDiffOn_wirtingerIter (uniqueDiffOn_closedBall_zero hR) (m := m)
        (i := i.1) (j := p.1 - i.1)
        (isDiskCkAlpha_iff.mp (isDiskCkAlphaZero_iff.mp (f j - g j).mem).1).1
        (by omega)).continuousOn
    have hm_d := memHolder_wirtingerIter_of_lt hR hα₁ (i := i.1) (j := p.1 - i.1) (by omega)
      (f j - g j).mem
    have hcd_dc : ContinuousOn (fun z ↦ conj (d z)) D :=
      Complex.continuous_conj.comp_continuousOn hcd_d
    have hm_dc := memHolder_conj_closedBall hm_d
    have hd_bd : diskHolderNorm α R d ≤ (6 : ℝ) ^ m * R ^ (m - p.1) * ‖f - g‖ :=
      (diskHolderNorm_wirtingerIter_le_diskCkNorm (Nat.lt_succ_iff.mp i.2) (f j - g j).toFun).trans
        ((diskCkNorm_le_of_isDiskCkAlphaZero hR hα₁ (Nat.le_of_lt p.2) (f j - g j).mem).trans
          (mul_le_mul (mul_le_mul_of_nonneg_right
              (six_pow_div_factorial_le (m - p.1) m (Nat.sub_le m p.1)) (pow_nonneg hR.le _))
            (norm_le_pi_norm (f - g) j)
            (DiskCkAlphaZeroSpace.diskCkNorm_nonneg_of_mem (f j - g j).mem) (by positivity)))
    have h1c := hcA.mul hcd_d; have h2c := hcAb.mul hcd_dc
    have h1m := memHolder_mul_closedBall hcA hcd_d hmA hm_d
    have h2m := memHolder_mul_closedBall hcAb hcd_dc hmAb hm_dc
    refine ⟨h1c.add h2c, h1m.add h2m, ?_⟩
    have hadd := diskHolderNorm_add_le hR.le h1c h2c h1m h2m
    have hmul1 := diskHolderNorm_mul_le hR.le hcA hcd_d hmA hm_d
    have hmul2 := diskHolderNorm_mul_le hR.le hcAb hcd_dc hmAb hm_dc
    rw [diskHolderNorm_conj] at hmul2
    have hprod1 := mul_le_mul hbdA hd_bd (diskHolderNorm_nonneg hR.le hcd_d) hK_nn
    have hprod2 := mul_le_mul hbdAb hd_bd (diskHolderNorm_nonneg hR.le hcd_d) hK_nn
    have hterm_eq : term p j i =
        rhsJetCoeff m n R₀ R a f g r p j i * d +
          rhsJetConjCoeff m n R₀ R a f g r p j i * fun z ↦ conj (d z) := rfl
    rw [hterm_eq]; linarith
  have hsum_p := diskHolderNorm_finset_sum_props hR.le Finset.univ
    (fun p : Fin m ↦ ∑ j : Fin n, ∑ i : Fin (p.1 + 1), term p j i)
    (fun p : Fin m ↦ (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1) *
      K_coeff * ‖f - g‖)
    fun p _ ↦ by
      have hj := diskHolderNorm_finset_sum_props hR.le Finset.univ
        (fun j : Fin n ↦ ∑ i : Fin (p.1 + 1), term p j i)
        (fun _ ↦ ((p.1 + 1 : ℕ) : ℝ) * (2 * (6 : ℝ) ^ m * R ^ (m - p.1) * K_coeff * ‖f - g‖))
        fun j _ ↦ by
          have hi := diskHolderNorm_finset_sum_props hR.le Finset.univ (fun i ↦ term p j i)
            (fun _ ↦ 2 * (6 : ℝ) ^ m * R ^ (m - p.1) * K_coeff * ‖f - g‖)
            fun i _ ↦ hterm p j i
          exact ⟨hi.1, hi.2.1, hi.2.2.trans (by simp)⟩
      refine ⟨hj.1, hj.2.1, hj.2.2.trans (le_of_eq ?_)⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine ⟨hsum_p.1.congr heq, (memHolder_domRestrict_congr heq).mpr hsum_p.2.1, ?_⟩
  rw [diskHolderNorm_congr heq]
  exact hsum_p.2.2.trans (le_of_eq (by rw [← Finset.sum_mul, ← Finset.sum_mul]))

/-- Helper: continuity, `MemHolder α`, and `diskHolderNorm` bound for `rhsEval 0 - a (0, 0)`. -/
private lemma rhsEval_zero_sub_origin_holder_explicit {m n : ℕ} {α : ℝ≥0} {R₀ R M₁ H₁ : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    (hH₁ : 0 ≤ H₁)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (hbd : ∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0,
      ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁)
    (hhol : ∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0,
      ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0,
      ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
        H₁ * ‖q₁ - q₂‖ ^ (α : ℝ))
    (r : Fin n) :
    let diff0 : ℂ → ℂ := fun z ↦
      rhsEval m n a R (0 : Fin n → DiskCkAlphaZeroSpace m α R) z r - a (0, 0) r
    ContinuousOn diff0 (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict diff0) ∧
      diskHolderNorm α R diff0 ≤ 6 * R * (M₁ + (2 * R) ^ (α : ℝ) * H₁) := by
  intro diff0
  set D := closedBall (0 : ℂ) R
  obtain ⟨⟨hcB, hmB, hbdB⟩, ⟨hcBb, hmBb, hbdBb⟩⟩ :=
    rhsBaseCoeff_holder_bound hR₀ hR hRR₀ hα₀ hH₁ ha hbd hhol r
  have hid_c : ContinuousOn (fun z : ℂ ↦ z) D := continuousOn_id
  have hconj_c : ContinuousOn (fun z : ℂ ↦ conj z) D := Complex.continuous_conj.continuousOn
  have hid_m : MemHolder α (D.domRestrict (fun z : ℂ ↦ z)) :=
    (HolderWith.restrict_iff.mpr (holderOnWith_id_closedBall hR.le hα₁)).memHolder
  have hconj_m := memHolder_conj_closedBall hid_m
  let repr : ℂ → ℂ :=
    rhsBaseCoeff m n R₀ a r * (fun z : ℂ ↦ z) +
      rhsBaseConjCoeff m n R₀ a r * (fun z : ℂ ↦ conj z)
  have heq : EqOn diff0 repr D := fun ζ hζ ↦ rhsEval_zero_sub_origin_eq hR₀ hRR₀ ha r hζ
  have hc1 := hcB.mul hid_c; have hc2 := hcBb.mul hconj_c
  have hm1 := memHolder_mul_closedBall hcB hid_c hmB hid_m
  have hm2 := memHolder_mul_closedBall hcBb hconj_c hmBb hconj_m
  refine ⟨(hc1.add hc2).congr heq, (memHolder_domRestrict_congr heq).mpr (hm1.add hm2), ?_⟩
  rw [diskHolderNorm_congr heq]
  have hadd := diskHolderNorm_add_le hR.le hc1 hc2 hm1 hm2
  have hm1_bd := diskHolderNorm_mul_le hR.le hcB hid_c hmB hid_m
  have hm2_bd := diskHolderNorm_mul_le hR.le hcBb hconj_c hmBb hconj_m
  rw [diskHolderNorm_id_eq hR hα₁] at hm1_bd
  rw [diskHolderNorm_conj, diskHolderNorm_id_eq hR hα₁] at hm2_bd
  have h1 := mul_le_mul_of_nonneg_right hbdB (by linarith : 0 ≤ 3 * R)
  have h2 := mul_le_mul_of_nonneg_right hbdBb (by linarith : 0 ≤ 3 * R)
  dsimp only [repr]; linarith

/-- Helper: unified `ContinuousOn`, `MemHolder α`, and explicit `diskHolderNorm` bound for
`rhsEval m n a R f`. -/
private lemma rhsEval_holder_explicit {m n : ℕ} {α : ℝ≥0} {R₀ R γ M₁ H₁ : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    (hγ : 0 ≤ γ) (hM₁ : 0 ≤ M₁) (hH₁ : 0 ≤ H₁)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (hbd : ∀ q ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ‖fderivWithin ℝ a (jetDomain m n R₀) q‖ ≤ M₁)
    (hhol : ∀ q₁ ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ∀ q₂ ∈ closedBall (0 : ℂ) R₀ ×ˢ
        closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ),
      ‖fderivWithin ℝ a (jetDomain m n R₀) q₁ - fderivWithin ℝ a (jetDomain m n R₀) q₂‖ ≤
        H₁ * ‖q₁ - q₂‖ ^ (α : ℝ))
    {f : Fin n → DiskCkAlphaZeroSpace m α R} (hf : ‖f‖ ≤ γ) (r : Fin n) :
    let L_lip : ℝ := 1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ
    ContinuousOn (fun z ↦ rhsEval m n a R f z r) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ rhsEval m n a R f z r)) ∧
      diskHolderNorm α R (fun z ↦ rhsEval m n a R f z r) ≤
        ‖a (0, 0) r‖ + (6 * R * (M₁ + (2 * R) ^ (α : ℝ) * H₁) +
          (∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) *
            (M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ))) * γ) := by
  intro L_lip
  have hmax : (0 : ℝ) ≤ max 1 R₀ := le_trans zero_le_one (le_max_left _ _)
  have h0_sub : closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) 0 ⊆
      closedBall (0 : ℂ) R₀ ×ˢ closedBall (0 : JetSpace m n) ((6 : ℝ) ^ m * (max 1 R₀) ^ m * γ) :=
    Set.prod_mono Subset.rfl (closedBall_subset_closedBall (by positivity))
  obtain ⟨hc0, hm0, hbd0⟩ := rhsEval_zero_sub_origin_holder_explicit hR₀ hR hRR₀ hα₀ hα₁ hH₁ ha
    (fun q hq ↦ hbd q (h0_sub hq)) (fun q₁ hq₁ q₂ hq₂ ↦ hhol q₁ (h0_sub hq₁) q₂ (h0_sub hq₂)) r
  obtain ⟨hc1, hm1, hbd1⟩ := rhsEval_sub_holder_explicit hR₀ hR hRR₀ hα₀ hα₁ hγ hM₁ hH₁ ha hbd hhol
    (f := f) (g := 0) hf (by simp [hγ]) r
  have hdecomp : (fun z ↦ rhsEval m n a R f z r) = (fun _ : ℂ ↦ a (0, 0) r) +
      ((fun z ↦ rhsEval m n a R (0 : Fin n → DiskCkAlphaZeroSpace m α R) z r - a (0, 0) r) +
        (fun z ↦ rhsEval m n a R f z r -
          rhsEval m n a R (0 : Fin n → DiskCkAlphaZeroSpace m α R) z r)) := by ext z; simp
  rw [hdecomp]
  refine ⟨continuousOn_const.add (hc0.add hc1),
    (memHolder_const' (r := α) (c := a (0, 0) r)).add (hm0.add hm1), ?_⟩
  have h1 := diskHolderNorm_add_le hR.le continuousOn_const (hc0.add hc1)
    (memHolder_const' (r := α) (c := a (0, 0) r)) (hm0.add hm1)
  have h2 := diskHolderNorm_add_le hR.le hc0 hc1 hm0 hm1
  have hconst := diskHolderNorm_const (α := α) hR.le (a (0, 0) r)
  rw [sub_zero] at hbd1
  have hδ_nn : 0 ≤
      (∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) *
        (M₁ + (2 * R) ^ (α : ℝ) * (H₁ * L_lip ^ (α : ℝ))) := by
    have hs1 : 0 ≤ ∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) *
        R ^ (m - p.1) := Finset.sum_nonneg fun p _ ↦ by positivity
    have hs2 : 0 ≤ ∑ q : Fin m, R ^ (m - q.1 - 1) :=
      Finset.sum_nonneg fun q _ ↦ pow_nonneg hR.le _
    have hLnn : 0 ≤ L_lip := by positivity
    exact mul_nonneg hs1 (add_nonneg hM₁ (mul_nonneg (Real.rpow_nonneg (by linarith) _)
      (mul_nonneg hH₁ (Real.rpow_nonneg hLnn _))))
  have h3 := mul_le_mul_of_nonneg_left hf hδ_nn
  linarith

/-- Regularity (`ContinuousOn` and `MemHolder α`) of the nonlinear composition `rhsEval m n a R f`
on `closedBall 0 R`. -/
theorem rhsEval_continuousOn_and_memHolder {m n : ℕ} {α : ℝ≥0} {R₀ R : ℝ}
    (hR₀ : 0 < R₀) (hR : 0 < R) (hRR₀ : R ≤ R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a)
    (f : Fin n → DiskCkAlphaZeroSpace m α R) (r : Fin n) :
    ContinuousOn (fun z ↦ rhsEval m n a R f z r) (closedBall (0 : ℂ) R) ∧
      MemHolder α ((closedBall (0 : ℂ) R).domRestrict (fun z ↦ rhsEval m n a R f z r)) := by
  have hmax : (0 : ℝ) ≤ max 1 R₀ := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨M₁, H₁, hM₁, hH₁, hbd, hhol⟩ :=
    isRhsC1Alpha_fderivWithin_bounds hR₀ (by positivity : 0 ≤ (6 : ℝ) ^ m * (max 1 R₀) ^ m * ‖f‖) ha
  obtain ⟨hc, hm, _⟩ :=
    rhsEval_holder_explicit hR₀ hR hRR₀ hα₀ hα₁ (norm_nonneg f) hM₁ hH₁ ha hbd hhol le_rfl r
  exact ⟨hc, hm⟩

/-- Helper: continuity at `0` and vanishing at `0` of the explicit contraction factor `δ(R)`. -/
private lemma tendsto_contraction_factor {m n : ℕ} {α : ℝ≥0} {γ M₁ H₁ : ℝ} :
    Tendsto (fun R : ℝ ↦
      (∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) *
        (M₁ + (2 * R) ^ (α : ℝ) *
          (H₁ * (1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ) ^ (α : ℝ))))
      (𝓝[Ioi 0] 0) (𝓝 0) := by
  let δ : ℝ → ℝ := fun R ↦
    (∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) *
      (M₁ + (2 * R) ^ (α : ℝ) *
        (H₁ * (1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ) ^ (α : ℝ)))
  have hcont_L : Continuous (fun R : ℝ ↦
      1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ) := by fun_prop
  have hcont_sum1 : Continuous (fun R : ℝ ↦
      ∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) := by
    fun_prop
  have hcont_δ : Continuous δ :=
    hcont_sum1.mul (continuous_const.add
      (((continuous_const.mul continuous_id).rpow_const
        fun _ ↦ Or.inr (NNReal.coe_nonneg α)).mul
        (continuous_const.mul (hcont_L.rpow_const fun _ ↦ Or.inr (NNReal.coe_nonneg α)))))
  have hsum0 : ∑ p : Fin m,
      (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * (0 : ℝ) ^ (m - p.1) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [zero_pow (by omega : m - p.1 ≠ 0), mul_zero]
  have hδ0 : δ 0 = 0 := by dsimp only [δ]; rw [hsum0, zero_mul]
  have ht : Tendsto δ (𝓝 0) (𝓝 (δ 0)) := (hcont_δ.continuousAt (x := 0)).tendsto
  rw [hδ0] at ht
  exact ht.mono_left nhdsWithin_le_nhds

/-- Contraction estimate for the nonlinear composition `rhsEval f - rhsEval g` on `D_R`:
for every `γ ≥ 0`, there is `δ : ℝ → ℝ` tending to `0` as `R → 0⁺` such that
`‖rhsEval f - rhsEval g‖ ≤ δ(R) ‖f - g‖` for all `0 < R ≤ R₀` and `‖f‖, ‖g‖ ≤ γ`. -/
theorem rhsEval_sub_diskHolderNorm_le {m n : ℕ} {α : ℝ≥0} {R₀ γ : ℝ}
    (hR₀ : 0 < R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a) :
    ∃ δ : ℝ → ℝ, Tendsto δ (𝓝[Ioi 0] 0) (𝓝 0) ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ f g : Fin n → DiskCkAlphaZeroSpace m α R, ‖f‖ ≤ γ → ‖g‖ ≤ γ →
      ∀ r : Fin n,
        diskHolderNorm α R (fun z ↦ rhsEval m n a R f z r - rhsEval m n a R g z r) ≤
          δ R * ‖f - g‖ := by
  have hmax : (0 : ℝ) ≤ max 1 R₀ := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨M₁, H₁, hM₁, hH₁, hbd, hhol⟩ :=
    isRhsC1Alpha_fderivWithin_bounds hR₀ (by positivity : 0 ≤ (6 : ℝ) ^ m * (max 1 R₀) ^ m * γ) ha
  exact ⟨_, tendsto_contraction_factor, fun R hR hRR₀ f g hf hg r ↦
    (rhsEval_sub_holder_explicit hR₀ hR hRR₀ hα₀ hα₁ hγ hM₁ hH₁ ha hbd hhol hf hg r).2.2⟩

/-- Boundedness estimate for the nonlinear composition `rhsEval m n a R f` on `D_R`:
for every `γ ≥ 0`, there is `ρ : ℝ → ℝ` tending to `0` as `R → 0⁺` such that
`‖rhsEval f‖ ≤ ‖a (0, 0) r‖ + ρ(R)` for all `0 < R ≤ R₀` and `‖f‖ ≤ γ`. -/
theorem rhsEval_diskHolderNorm_le {m n : ℕ} {α : ℝ≥0} {R₀ γ : ℝ}
    (hR₀ : 0 < R₀) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) ≤ 1) (hγ : 0 ≤ γ)
    {a : JetInput m n → (Fin n → ℂ)} (ha : IsRhsC1Alpha m n α R₀ a) :
    ∃ ρ : ℝ → ℝ, Tendsto ρ (𝓝[Ioi 0] 0) (𝓝 0) ∧
      ∀ R : ℝ, 0 < R → R ≤ R₀ →
      ∀ f : Fin n → DiskCkAlphaZeroSpace m α R, ‖f‖ ≤ γ →
      ∀ r : Fin n,
        diskHolderNorm α R (fun z ↦ rhsEval m n a R f z r) ≤ ‖a (0, 0) r‖ + ρ R := by
  have hmax : (0 : ℝ) ≤ max 1 R₀ := le_trans zero_le_one (le_max_left _ _)
  obtain ⟨M₁, H₁, hM₁, hH₁, hbd, hhol⟩ :=
    isRhsC1Alpha_fderivWithin_bounds hR₀ (by positivity : 0 ≤ (6 : ℝ) ^ m * (max 1 R₀) ^ m * γ) ha
  let g₁ : ℝ → ℝ := fun R ↦ 6 * R * (M₁ + (2 * R) ^ (α : ℝ) * H₁)
  refine ⟨fun R ↦ g₁ R +
      (∑ p : Fin m, (2 * (n : ℝ) * ((p.1 + 1 : ℕ) : ℝ) * (6 : ℝ) ^ m) * R ^ (m - p.1)) *
        (M₁ + (2 * R) ^ (α : ℝ) *
          (H₁ * (1 + 2 * (6 : ℝ) ^ m * (∑ q : Fin m, R ^ (m - q.1 - 1)) * γ) ^ (α : ℝ))) * γ,
    ?_, fun R hR hRR₀ f hf r ↦
      (rhsEval_holder_explicit hR₀ hR hRR₀ hα₀ hα₁ hγ hM₁ hH₁ ha hbd hhol hf r).2.2⟩
  have hcont1 : Continuous g₁ :=
    (continuous_const.mul continuous_id).mul (continuous_const.add
      (((continuous_const.mul continuous_id).rpow_const
        fun _ ↦ Or.inr (NNReal.coe_nonneg α)).mul continuous_const))
  have ht1 : Tendsto g₁ (𝓝[Ioi 0] 0) (𝓝 0) := by
    have ht := (hcont1.continuousAt (x := 0)).tendsto
    rw [show g₁ 0 = 0 by simp [g₁]] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have ht2 := (tendsto_contraction_factor (m := m) (n := n) (α := α) (γ := γ) (M₁ := M₁)
    (H₁ := H₁)).mul_const γ
  rw [zero_mul] at ht2
  simpa only [add_zero] using ht1.add ht2

end NonlinearComposition

end Papers.arxiv_2206_08314
