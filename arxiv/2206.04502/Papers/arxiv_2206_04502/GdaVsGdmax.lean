module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04502.Defs
public import Papers.arxiv_2206_04502.ProjectedAscent
public import Papers.arxiv_2206_04502.PrimalGapBounds
public import Papers.arxiv_2206_04502.NonconvexNonconcave

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Comparison of GDA and GDMax: Theory and Generalization Bounds

Formalizes Algorithms 1–2 (`GDA` and `GDMax`), `Assumption \ref{convergence_GDA}`,
`Theorem \ref{populated_primal_gap}`, `Lemma \ref{lemma:gda_stab}`,
`Proposition \ref{eq:primal_risk_GDA}`, and `Lemma \ref{gda_bounded}` from Section 4
(`Comparison_GDA_GDMax.tex`) and Appendix D.4 (`Appendix.tex:435-509`) of Ozdaglar, Pattathil,
Zhang, and Zhang, *What is a Good Metric to Study Generalization of Minimax Learners?*
(`arXiv:2206.04502v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Counterexamples to literal bounds and concrete instantiations (`Example 2` and `Example 1`) are
split across this module (`not_*`) and `GdaVsGdmaxExamples.lean`.

## Main declarations

* `gdaStep`, `gdaIter`, `gdaDiminishingIter`, `IsGDMaxIter`: Algorithms 1 and 2 (`GDA`, `GDMax`).
* `HasEmpiricalConvRate`, `populated_primal_gap`: `Assumption \ref{convergence_GDA}` and
  `Theorem \ref{populated_primal_gap}` (with repaired `+ 2 * δ` tail bound), plus
  `not_populated_primal_gap_one_delta`.
* `lemma_gda_stab`, `isStableAlg_gdaDiminishingIter`, `prop_primal_risk_GDA`:
  `Lemma \ref{lemma:gda_stab}` and `Proposition \ref{eq:primal_risk_GDA}` (with repaired
  `exp (c₀ * ℓ)` factor and `L_Θ` cancellation), plus `not_lemma_gda_stab_without_exp` and
  `not_primal_risk_GDA_without_exp`.
* `lemma_gda_bounded`: `Lemma \ref{gda_bounded}` (with repaired `exp (c₀ * ℓ)` factor), plus
  `not_gda_bounded_without_exp_T1` and `not_gda_bounded_without_exp_T100`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric
open scoped RealInnerProductSpace Topology ENNReal

namespace Papers.arxiv_2206_04502

section LocalHelpers

private lemma isConvexProj_Icc_real {a b : ℝ} (hab : a ≤ b) :
    TauCeti.IsConvexProj (Set.Icc a b) (fun x : ℝ ↦ max a (min b x)) := by
  rw [TauCeti.isConvexProj_iff]; intro z
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]; rcases lt_or_ge z a with h | h
  · rw [min_eq_right (h.le.trans hab), max_eq_left h.le]; nlinarith [hy.1]
  rcases le_or_gt z b with h' | h'
  · rw [min_eq_right h', max_eq_right h, sub_self, mul_zero]
  · rw [min_eq_left h'.le, max_eq_right hab]; nlinarith [hy.2]

private lemma isConvexProj_univ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    TauCeti.IsConvexProj (Set.univ : Set H) id := by
  rw [TauCeti.isConvexProj_iff]; intro _; simp

private def boolVal2 (b : Bool) : ℝ := if b then 1 else -1

private def uniformBool2 : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

private lemma isProb_uniformBool2 : IsProbabilityMeasure uniformBool2 :=
  ⟨by simp [uniformBool2, ENNReal.inv_two_add_inv_two]⟩

private lemma uniformBool2_singleton (b : Bool) : uniformBool2 {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniformBool2]

private lemma integral_uniformBool2 (g : Bool → ℝ) :
    ∫ z, g z ∂uniformBool2 = (g true + g false) / 2 := by
  have := isProb_uniformBool2; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real_def, uniformBool2_singleton]; ring

private lemma integral_pi_uniformBool2 {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∫ S, g S ∂(Measure.pi fun _ : Fin n ↦ uniformBool2) = (∑ S, g S) / (2 : ℝ) ^ n := by
  have := isProb_uniformBool2; rw [integral_fintype Integrable.of_finite]
  simp_rw [Measure.real_def, show ∀ S : Fin n → Bool, ({S} : Set (Fin n → Bool)) =
    univ.pi fun i ↦ {S i} from fun S ↦ by ext T; simp [funext_iff], Measure.pi_pi,
    uniformBool2_singleton]; simp [div_eq_inv_mul, Finset.mul_sum]

private lemma norm_toLp2_scale_pair_le {Hw Hθ : Type*} [NormedAddCommGroup Hw] [NormedSpace ℝ Hw]
    [NormedAddCommGroup Hθ] [NormedSpace ℝ Hθ] {α β c : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hαc : α ≤ c) (hβc : β ≤ c) (a : Hw) (b : Hθ) :
    ‖WithLp.toLp 2 (α • a, β • b)‖ ≤ c * ‖WithLp.toLp 2 (a, b)‖ := by
  have hc : 0 ≤ c := hα.trans hαc
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  simp only [← sq, mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
  nlinarith [mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hαc) (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_right (sq_le_sq' (by linarith) hβc) (sq_nonneg ‖b‖)]

private lemma norm_toLp2_neg_fst {Hw Hθ : Type*} [NormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
    (a : Hw) (b : Hθ) : ‖WithLp.toLp 2 (-a, b)‖ = ‖WithLp.toLp 2 (a, b)‖ := by
  refine le_antisymm ?_ ?_ <;> refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_ <;>
    simp only [← sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg,
      le_rfl]

end LocalHelpers

/-! ### Algorithms 1 and 2: GDA and GDMax -/

section Algorithms

section GDA
variable {Hw Hθ : Type*}

/-- One simultaneous projected gradient descent–ascent (`GDA`) step (`Appendix.tex:440-441`). -/
def gdaStep [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℝ) (u : Hw × Hθ) : Hw × Hθ :=
  (Pw (u.1 - α • gw u.1 u.2), Pθ (u.2 + β • gθ u.1 u.2))

theorem gdaStep_def [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℝ) (u : Hw × Hθ) :
    gdaStep Pw Pθ gw gθ α β u = (Pw (u.1 - α • gw u.1 u.2), Pθ (u.2 + β • gθ u.1 u.2)) := by
  unfold gdaStep; rfl

@[simp, grind =]
theorem gdaStep_fst [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℝ) (u : Hw × Hθ) :
    (gdaStep Pw Pθ gw gθ α β u).1 = Pw (u.1 - α • gw u.1 u.2) := by
  unfold gdaStep; rfl

@[simp, grind =]
theorem gdaStep_snd [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℝ) (u : Hw × Hθ) :
    (gdaStep Pw Pθ gw gθ α β u).2 = Pθ (u.2 + β • gθ u.1 u.2) := by
  unfold gdaStep; rfl

theorem gdaStep_mem [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw] [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ}
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ) (α β : ℝ) (u : Hw × Hθ) :
    (gdaStep Pw Pθ gw gθ α β u).1 ∈ W ∧ (gdaStep Pw Pθ gw gθ α β u).2 ∈ Θ :=
  ⟨hPw.mem _, hPθ.mem _⟩

/-- `T`-step projected GDA sequence with stepsize schedules `α, β : ℕ → ℝ` (`Algorithm 1`). -/
def gdaIter [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℕ → ℝ) (u₀ : Hw × Hθ) : ℕ → Hw × Hθ
  | 0 => u₀
  | t + 1 => gdaStep Pw Pθ gw gθ (α t) (β t) (gdaIter Pw Pθ gw gθ α β u₀ t)

@[simp, grind =]
theorem gdaIter_zero [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℕ → ℝ) (u₀ : Hw × Hθ) :
    gdaIter Pw Pθ gw gθ α β u₀ 0 = u₀ := by
  unfold gdaIter; rfl

@[simp, grind =]
theorem gdaIter_succ [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α β : ℕ → ℝ) (u₀ : Hw × Hθ) (t : ℕ) :
    gdaIter Pw Pθ gw gθ α β u₀ (t + 1) =
      gdaStep Pw Pθ gw gθ (α t) (β t) (gdaIter Pw Pθ gw gθ α β u₀ t) := by
  rw [gdaIter.eq_2]

theorem gdaIter_mem [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw] [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ}
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ) (α β : ℕ → ℝ) {u₀ : Hw × Hθ}
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (t : ℕ) :
    (gdaIter Pw Pθ gw gθ α β u₀ t).1 ∈ W ∧ (gdaIter Pw Pθ gw gθ α β u₀ t).2 ∈ Θ := by
  induction t with
  | zero => simpa using hu₀
  | succ t _ => exact gdaStep_mem hPw hPθ gw gθ _ _ _

/-- GDA with diminishing stepsizes `α_t = α₀ / (t + 1)` and `β_t = β₀ / (t + 1)`. -/
def gdaDiminishingIter [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α₀ β₀ : ℝ) (u₀ : Hw × Hθ) (t : ℕ) : Hw × Hθ :=
  gdaIter Pw Pθ gw gθ (fun k ↦ α₀ / ((k : ℝ) + 1)) (fun k ↦ β₀ / ((k : ℝ) + 1)) u₀ t

theorem gdaDiminishingIter_def [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α₀ β₀ : ℝ) (u₀ : Hw × Hθ) (t : ℕ) :
    gdaDiminishingIter Pw Pθ gw gθ α₀ β₀ u₀ t =
      gdaIter Pw Pθ gw gθ (fun k ↦ α₀ / ((k : ℝ) + 1)) (fun k ↦ β₀ / ((k : ℝ) + 1)) u₀ t := by
  unfold gdaDiminishingIter; rfl

@[simp, grind =]
theorem gdaDiminishingIter_zero [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α₀ β₀ : ℝ) (u₀ : Hw × Hθ) :
    gdaDiminishingIter Pw Pθ gw gθ α₀ β₀ u₀ 0 = u₀ := by
  rw [gdaDiminishingIter_def, gdaIter_zero]

@[simp, grind =]
theorem gdaDiminishingIter_succ [Sub Hw] [SMul ℝ Hw] [Add Hθ] [SMul ℝ Hθ]
    (Pw : Hw → Hw) (Pθ : Hθ → Hθ) (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ)
    (α₀ β₀ : ℝ) (u₀ : Hw × Hθ) (t : ℕ) :
    gdaDiminishingIter Pw Pθ gw gθ α₀ β₀ u₀ (t + 1) =
      gdaStep Pw Pθ gw gθ (α₀ / ((t : ℝ) + 1)) (β₀ / ((t : ℝ) + 1))
        (gdaDiminishingIter Pw Pθ gw gθ α₀ β₀ u₀ t) := by
  rw [gdaDiminishingIter_def, gdaDiminishingIter_def, gdaIter_succ]

theorem gdaDiminishingIter_mem [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
    [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw}
    {Pθ : Hθ → Hθ} (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (gw : Hw → Hθ → Hw) (gθ : Hw → Hθ → Hθ) (α₀ β₀ : ℝ) {u₀ : Hw × Hθ}
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (t : ℕ) :
    (gdaDiminishingIter Pw Pθ gw gθ α₀ β₀ u₀ t).1 ∈ W ∧
      (gdaDiminishingIter Pw Pθ gw gθ α₀ β₀ u₀ t).2 ∈ Θ := by
  rw [gdaDiminishingIter_def]; exact gdaIter_mem hPw hPθ gw gθ _ _ hu₀ t

end GDA

section GDMax
variable {Hw Hθ Z : Type*} [AddCommMonoid Hw] [Module ℝ Hw] [Sub Hw]

/-- Predicate characterizing an iterate sequence `u : ℕ → Hw × Hθ` of `GDMax` (`Algorithm 2`,
`Appendix.tex:448-456`): primal projected gradient descent followed by exact inner maximization
`θ_S^{t+1} ∈ argmax_{θ ∈ Θ} r_S(w_S^{t+1}, θ)`. -/
def IsGDMaxIter (f : Hw → Hθ → Z → ℝ) (Pw : Hw → Hw) (Θ : Set Hθ) (gw : Hw → Hθ → Z → Hw)
    {n : ℕ} (S : Fin n → Z) (α : ℕ → ℝ) (u₀ : Hw × Hθ) (u : ℕ → Hw × Hθ) : Prop :=
  u 0 = u₀ ∧ ∀ t : ℕ, (u (t + 1)).1 = Pw ((u t).1 - α t • empGradW gw S (u t).1 (u t).2) ∧
    (u (t + 1)).2 ∈ empMaxSet f Θ S (u (t + 1)).1

theorem isGDMaxIter_def (f : Hw → Hθ → Z → ℝ) (Pw : Hw → Hw) (Θ : Set Hθ) (gw : Hw → Hθ → Z → Hw)
    {n : ℕ} (S : Fin n → Z) (α : ℕ → ℝ) (u₀ : Hw × Hθ) (u : ℕ → Hw × Hθ) :
    IsGDMaxIter f Pw Θ gw S α u₀ u = (u 0 = u₀ ∧ ∀ t : ℕ, (u (t + 1)).1 = Pw ((u t).1 - α t •
      empGradW gw S (u t).1 (u t).2) ∧ (u (t + 1)).2 ∈ empMaxSet f Θ S (u (t + 1)).1) := by
  unfold IsGDMaxIter; rfl

@[simp]
theorem isGDMaxIter_iff {f : Hw → Hθ → Z → ℝ} {Pw : Hw → Hw} {Θ : Set Hθ} {gw : Hw → Hθ → Z → Hw}
    {n : ℕ} {S : Fin n → Z} {α : ℕ → ℝ} {u₀ : Hw × Hθ} {u : ℕ → Hw × Hθ} :
    IsGDMaxIter f Pw Θ gw S α u₀ u ↔ u 0 = u₀ ∧ ∀ t : ℕ, (u (t + 1)).1 = Pw ((u t).1 - α t •
      empGradW gw S (u t).1 (u t).2) ∧ (u (t + 1)).2 ∈ empMaxSet f Θ S (u (t + 1)).1 := by
  unfold IsGDMaxIter; exact Iff.rfl

end GDMax

end Algorithms

/-! ### Empirical convergence assumption and `Theorem \ref{populated_primal_gap}` -/

section PopulatedPrimalGap

private lemma isClosed_of_isConvexProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} {P : E → E} (hP : TauCeti.IsConvexProj C P) : IsClosed C :=
  (show C = (fun x ↦ P x - x) ⁻¹' {0} from Set.ext fun x ↦ ⟨fun hx ↦ by simp [hP.eq_of_mem hx],
    fun h ↦ (sub_eq_zero.mp (mem_singleton_iff.mp h)) ▸ hP.mem x⟩) ▸
    isClosed_singleton.preimage (hP.continuous.sub continuous_id)

/-- Empirical optimization convergence assumption (`Assumption \ref{convergence_GDA}`,
`Comparison_GDA_GDMax.tex:11-14`) for a randomized minimax learner `alg` on `(W, Θ₀)`:
`‖w‖ ≤ M_W` on `W`, `C_e(Θ₀) ≤ Ce₀`, and
`E_A[r_S(w_S^A) - inf_{w ∈ W} r_S(w)] ≤ (φ_A(M_W) + φ_A(C_e(Θ₀))) / ψ_A(T)`, where `φ_A, ψ_A`
are nonnegative, monotone, and diverge to `+∞`. -/
def HasEmpiricalConvRate {Hw Hθ Z ΩA : Type*} [SeminormedAddCommGroup Hw] [PseudoMetricSpace Hθ]
    [Zero Hθ] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ) (W : Set Hw) (Θ₀ : Set Hθ)
    (PA : Measure ΩA) {n : ℕ} (alg : (Fin n → Z) → ΩA → Hw × Hθ) (Mw Ce₀ : ℝ)
    (φA ψA : ℝ → ℝ) (T : ℕ) : Prop :=
  (∀ w ∈ W, ‖w‖ ≤ Mw) ∧
  BddAbove ((fun p : (Fin n → Z) × Hw ↦ infDist 0 (empMaxSet f Θ₀ p.1 p.2)) '' (univ ×ˢ W)) ∧
  empThetaCapacity f W Θ₀ n ≤ Ce₀ ∧
  (∀ x, 0 ≤ φA x) ∧ Monotone φA ∧ Tendsto φA atTop atTop ∧
  (∀ x, 0 ≤ ψA x) ∧ Monotone ψA ∧ Tendsto ψA atTop atTop ∧ 0 < ψA (T : ℝ) ∧
  ∀ S : Fin n → Z,
    ∫ ω, (primalEmpRisk f Θ₀ S (alg S ω).1 - sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA ≤
      (φA Mw + φA Ce₀) / ψA (T : ℝ)

theorem hasEmpiricalConvRate_def {Hw Hθ Z ΩA : Type*} [SeminormedAddCommGroup Hw]
    [PseudoMetricSpace Hθ] [Zero Hθ] [MeasurableSpace ΩA] (f : Hw → Hθ → Z → ℝ) (W : Set Hw)
    (Θ₀ : Set Hθ) (PA : Measure ΩA) {n : ℕ} (alg : (Fin n → Z) → ΩA → Hw × Hθ) (Mw Ce₀ : ℝ)
    (φA ψA : ℝ → ℝ) (T : ℕ) :
    HasEmpiricalConvRate f W Θ₀ PA alg Mw Ce₀ φA ψA T = (
      (∀ w ∈ W, ‖w‖ ≤ Mw) ∧
      BddAbove ((fun p : (Fin n → Z) × Hw ↦ infDist 0 (empMaxSet f Θ₀ p.1 p.2)) '' (univ ×ˢ W)) ∧
      empThetaCapacity f W Θ₀ n ≤ Ce₀ ∧
      (∀ x, 0 ≤ φA x) ∧ Monotone φA ∧ Tendsto φA atTop atTop ∧
      (∀ x, 0 ≤ ψA x) ∧ Monotone ψA ∧ Tendsto ψA atTop atTop ∧ 0 < ψA (T : ℝ) ∧
      ∀ S : Fin n → Z,
        ∫ ω, (primalEmpRisk f Θ₀ S (alg S ω).1 - sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA ≤
          (φA Mw + φA Ce₀) / ψA (T : ℝ)) := by
  unfold HasEmpiricalConvRate; rfl

private lemma primalPopRisk_eq_of_ball_subset {Hw Hθ Z : Type*} [NormedAddCommGroup Hθ]
    [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ] [MeasurableSpace Z] {Pz : Measure Z}
    {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {Θ Θ₀ : Set Hθ} {P : Hθ → Hθ}
    {Cp : ℝ} (hP : TauCeti.IsConvexProj Θ P) (hΘ₀ : Θ₀ ⊆ Θ) (hBall : closedBall (0 : Hθ) Cp ⊆ Θ₀)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hCont : ∀ w ∈ W, Continuous (popRisk f Pz w))
    {w : Hw} (hw : w ∈ W) :
    primalPopRisk f Pz Θ₀ w = primalPopRisk f Pz Θ w := by
  have hBdd : BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ) := by
    obtain ⟨θs, hθs⟩ := hPopNe w hw
    exact ⟨popRisk f Pz w θs, by rintro _ ⟨θ, hθ, rfl⟩; exact hθs.2 hθ⟩
  have h0 : (0 : Hθ) ∈ Θ₀ := hBall (mem_closedBall_self (infDist_nonneg.trans
    ((le_csSup hbddCp ⟨w, hw, rfl⟩).trans hCp)))
  have hle : primalPopRisk f Pz Θ₀ w ≤ primalPopRisk f Pz Θ w := by
    rw [primalPopRisk_def, primalPopRisk_def]
    exact csSup_le ⟨popRisk f Pz w 0, 0, h0, rfl⟩ fun _ ⟨θ, hθ, hy⟩ ↦
      hy ▸ le_csSup hBdd ⟨θ, hΘ₀ hθ, rfl⟩
  refine le_antisymm hle ?_
  let K := popMaxSet f Pz Θ w
  have hKne : K.Nonempty := hPopNe w hw
  have hKeq : K = Θ ∩ {θ | primalPopRisk f Pz Θ w ≤ popRisk f Pz w θ} := by
    ext θ
    simp only [K, mem_popMaxSet_iff, isMaxOn_iff, mem_inter_iff, Set.mem_ofPred_eq,
      primalPopRisk_def]
    exact ⟨fun ⟨hθ, hmax⟩ ↦ ⟨hθ, csSup_le ⟨popRisk f Pz w θ, θ, hθ, rfl⟩ fun _ ⟨θ', hθ', h'⟩ ↦
      h' ▸ hmax θ' hθ'⟩, fun ⟨hθ, hge⟩ ↦ ⟨hθ, fun θ' hθ' ↦
      (le_csSup hBdd ⟨θ', hθ', rfl⟩).trans hge⟩⟩
  have hKclosed : IsClosed K := by
    rw [hKeq]; exact (isClosed_of_isConvexProj hP).inter (isClosed_Ici.preimage (hCont w hw))
  have hKconv : Convex ℝ K := by
    rw [hKeq]
    refine (convex_of_isConvexProj hP).inter fun x hx y hy a b ha hb hab ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have hconc := (hConc w hw).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hconc
    have hge : primalPopRisk f Pz Θ w ≤
        a * primalPopRisk f Pz Θ w + b * primalPopRisk f Pz Θ w := by
      rw [← add_mul, hab, one_mul]
    nlinarith [hx, hy]
  let p := GameTheory.hilbertProjection K hKne hKclosed.isComplete hKconv 0
  have hpK : p ∈ K := GameTheory.hilbertProjection_mem K hKne hKclosed.isComplete hKconv 0
  have hp_norm : ‖p‖ ≤ Cp := by
    have hnorm := GameTheory.norm_sub_hilbertProjection_eq_iInf K hKne hKclosed.isComplete hKconv 0
    rw [zero_sub, norm_neg] at hnorm
    have hinf : (⨅ q : ↥K, ‖0 - q.1‖) = infDist 0 K := by
      rw [infDist_eq_iInf]; simp only [dist_eq_norm]
    rw [hnorm, hinf]; exact (le_csSup hbddCp ⟨w, hw, rfl⟩).trans hCp
  have hpΘ₀ : p ∈ Θ₀ := hBall (by simpa [mem_closedBall, dist_zero_right] using hp_norm)
  rw [primalPopRisk_eq_of_mem_popMaxSet hpK, primalPopRisk_def]
  exact le_csSup (hBdd.mono (Set.image_mono hΘ₀)) ⟨p, hpΘ₀, rfl⟩

/-- **Theorem `populated_primal_gap`** (`Comparison_GDA_GDMax.tex:20-30`, `Appendix.tex:465-479`),
with the repaired `+ 2 * δ` tail bound (since `|f| ≤ 1` only implies `|r(w) - r(w')| ≤ 2`):
under `HasEmpiricalConvRate` on `Θ₀ = Θ_θ^A ⊆ Θ` containing `B(0, C_p)`, if `alg` and `alg₀`
agree on primal outputs with probability at least `1 - δ`, then
`E_S E_A [r(w_S^A) - inf_W r] ≤ (φ_{A₀}(M_W) + φ_{A₀}(C_e(Θ₀))) / ψ_{A₀}(T) + ζ_{gen}^P(A₀) +`
`4 * L_θ^* * C_e(Θ₀) / √n + 2 * δ`. -/
theorem populated_primal_gap {Hw Hθ Z ΩA : Type*} [SeminormedAddCommGroup Hw]
    [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ] [CompleteSpace Hθ] [MeasurableSpace Z]
    [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz] {PA : Measure ΩA}
    [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {gθ : Hw → Hθ → Z → Hθ} {W : Set Hw}
    {Θ Θ₀ : Set Hθ} {P P₀ : Hθ → Hθ} {n T : ℕ} {alg alg₀ : (Fin n → Z) → ΩA → Hw × Hθ}
    {wStar : Hw} {Mw Cp Ce₀ ℓθθ LθStar δ : ℝ} {φA ψA : ℝ → ℝ}
    (hn : 1 ≤ n) (hP : TauCeti.IsConvexProj Θ P) (hP₀ : TauCeti.IsConvexProj Θ₀ P₀)
    (hΘ₀ : Θ₀ ⊆ Θ) (hBall : closedBall (0 : Hθ) Cp ⊆ Θ₀)
    (hfBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z, |f w θ z| ≤ 1)
    (hfMeas : ∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz)
    (hW : ∀ S ω, (alg S ω).1 ∈ W) (hW₀ : ∀ S ω, (alg₀ S ω).1 ∈ W)
    {E : Set ((Fin n → Z) × ΩA)} (hE_meas : MeasurableSet E)
    (hE_prob : 1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ Pz).prod PA).real E)
    (hE_eq : ∀ p ∈ E, (alg p.1 p.2).1 = (alg₀ p.1 p.2).1)
    (hConvRate : HasEmpiricalConvRate f W Θ₀ PA alg₀ Mw Ce₀ φA ψA T)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hConcPop : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hContPop : ∀ w ∈ W, Continuous (popRisk f Pz w))
    (hwStar : wStar ∈ W) (hwStarMin : IsMinOn (primalPopRisk f Pz Θ) W wStar)
    (hConcStar : ∀ z : Z, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z))
    (hSmoothStar : ∀ z : Z,
      TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z))
    (hgMeasStar : ∀ θ ∈ Θ₀, AEStronglyMeasurable (fun z ↦ gθ wStar θ z) Pz)
    (hLipθStar : ∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, ∀ z : Z, |f wStar θ₁ z - f wStar θ₂ z| ≤ LθStar * ‖θ₁ - θ₂‖)
    (hGradθStar : ∀ θ ∈ Θ₀, ∀ z : Z, ‖gθ wStar θ z‖ ≤ LθStar)
    (hPopBddStar₀ : BddAbove ((fun θ ↦ popRisk f Pz wStar θ) '' Θ₀))
    (hEmpNeStar₀ : ∀ S : Fin n → Z, (empMaxSet f Θ₀ S wStar).Nonempty)
    (hbddCe₀ : BddAbove ((fun p : (Fin n → Z) × Hw ↦
      infDist 0 (empMaxSet f Θ₀ p.1 p.2)) '' (univ ×ˢ W)))
    (hCe₀ : empThetaCapacity f W Θ₀ n ≤ Ce₀)
    (hBddW₀ : ∀ S : Fin n → Z, BddBelow (primalEmpRisk f Θ₀ S '' W))
    (hIntPopAlg : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntPopAlg₀ : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ (alg₀ p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntEmpAlg₀ : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ₀ p.1 (alg₀ p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA))
    (hIntInfEmp₀ : Integrable (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ₀ S '' W))
      (Measure.pi fun _ ↦ Pz))
    (hAlg₀IntEmp : ∀ S : Fin n → Z, Integrable (fun ω ↦ primalEmpRisk f Θ₀ S (alg₀ S ω).1) PA)
    (hAlg₀IntRisk : ∀ S : Fin n → Z,
      Integrable (fun ω ↦ primalPopRisk f Pz Θ₀ (alg₀ S ω).1 - primalEmpRisk f Θ₀ S (alg₀ S ω).1)
        PA) :
    ∫ S : Fin n → Z, ∫ ω : ΩA,
        (primalPopRisk f Pz Θ (alg S ω).1 - sInf (primalPopRisk f Pz Θ '' W)) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) ≤
      (φA Mw + φA Ce₀) / ψA (T : ℝ) + genErrPrimalRisk f Pz Θ₀ PA alg₀ +
        4 * LθStar * Ce₀ / Real.sqrt (n : ℝ) + 2 * δ := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  have hPopEq : ∀ w ∈ W, primalPopRisk f Pz Θ₀ w = primalPopRisk f Pz Θ w := fun w hw ↦
    primalPopRisk_eq_of_ball_subset hP hΘ₀ hBall hPopNe hbddCp hCp hConcPop hContPop hw
  have hInfEq : sInf (primalPopRisk f Pz Θ₀ '' W) = sInf (primalPopRisk f Pz Θ '' W) := by
    congr 1; exact Set.image_congr hPopEq
  have hwStarMin₀ : IsMinOn (primalPopRisk f Pz Θ₀) W wStar := by
    intro w hw; simp only [Set.mem_ofPred_eq]
    rw [hPopEq w hw, hPopEq wStar hwStar]; exact hwStarMin hw
  have hfIntStar : ∀ θ ∈ Θ₀, Integrable (f wStar θ) Pz := fun θ hθ ↦
    (integrable_const (1 : ℝ)).mono' (hfMeas wStar hwStar θ (hΘ₀ hθ))
      (Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using hfBound wStar hwStar θ (hΘ₀ hθ) z)
  have hℓ₀ : 0 ≤ ℓθθ := (hSmoothStar (nonempty_of_isProbabilityMeasure Pz).some).nonneg
  have hmin := lemma_min_gap hn hwStar hwStarMin₀ hP₀ hℓ₀ hConcStar hSmoothStar hgMeasStar
    hLipθStar hGradθStar hfIntStar hPopBddStar₀ hEmpNeStar₀ hbddCe₀ hCe₀ hBddW₀ hIntInfEmp₀
  have hDiff₀ : ∫ S : Fin n → Z, ∫ ω : ΩA,
        (primalPopRisk f Pz Θ (alg₀ S ω).1 - sInf (primalPopRisk f Pz Θ '' W)) ∂PA ∂PS ≤
      (φA Mw + φA Ce₀) / ψA (T : ℝ) + genErrPrimalRisk f Pz Θ₀ PA alg₀ +
        4 * LθStar * Ce₀ / Real.sqrt (n : ℝ) := by
    have hIntPop₀ : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ₀ (alg₀ p.1 p.2).1)
        (PS.prod PA) :=
      hIntPopAlg₀.congr (Eventually.of_forall fun p ↦ (hPopEq _ (hW₀ p.1 p.2)).symm)
    have hsplit : ∀ S, ∫ ω : ΩA,
          (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 - sInf (primalPopRisk f Pz Θ₀ '' W)) ∂PA =
        ∫ ω : ΩA, (primalEmpRisk f Θ₀ S (alg₀ S ω).1 - sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA +
          ∫ ω : ΩA, (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 - primalEmpRisk f Θ₀ S (alg₀ S ω).1) ∂PA +
          (sInf (primalEmpRisk f Θ₀ S '' W) - sInf (primalPopRisk f Pz Θ₀ '' W)) := fun S ↦ by
      have hAlg₀IntPop : Integrable (fun ω ↦ primalPopRisk f Pz Θ₀ (alg₀ S ω).1) PA :=
        ((hAlg₀IntRisk S).add (hAlg₀IntEmp S)).congr (Eventually.of_forall fun ω ↦ by simp)
      have h1 := integral_sub (hAlg₀IntEmp S) (integrable_const (sInf (primalEmpRisk f Θ₀ S '' W)))
      have h2 := integral_sub hAlg₀IntPop (integrable_const (sInf (primalPopRisk f Pz Θ₀ '' W)))
      have h3 := integral_sub hAlg₀IntPop (hAlg₀IntEmp S)
      simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at h1 h2
      linarith
    have hI1 : Integrable (fun S : Fin n → Z ↦
        ∫ ω, (primalEmpRisk f Θ₀ S (alg₀ S ω).1 - sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA) PS :=
      (hIntEmpAlg₀.integral_prod_left.sub hIntInfEmp₀).congr (Eventually.of_forall fun S ↦ by
        dsimp only [Pi.sub_apply]
        rw [integral_sub (hAlg₀IntEmp S) (integrable_const _), integral_const, smul_eq_mul,
          probReal_univ, one_mul])
    have hI2 : Integrable (fun S : Fin n → Z ↦
        ∫ ω, (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 - primalEmpRisk f Θ₀ S (alg₀ S ω).1) ∂PA) PS :=
      (hIntPop₀.sub hIntEmpAlg₀).integral_prod_left
    have hI3 : Integrable (fun S : Fin n → Z ↦
        sInf (primalEmpRisk f Θ₀ S '' W) - sInf (primalPopRisk f Pz Θ₀ '' W)) PS :=
      hIntInfEmp₀.sub (integrable_const _)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hConvBound⟩ := hConvRate
    have hconv := integral_mono hI1 (integrable_const ((φA Mw + φA Ce₀) / ψA (T : ℝ))) hConvBound
    simp only [integral_const, smul_eq_mul, probReal_univ, one_mul] at hconv
    have hsum_add : ∫ S : Fin n → Z,
        (∫ ω, (primalEmpRisk f Θ₀ S (alg₀ S ω).1 - sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA +
          ∫ ω, (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 - primalEmpRisk f Θ₀ S (alg₀ S ω).1) ∂PA +
          (sInf (primalEmpRisk f Θ₀ S '' W) - sInf (primalPopRisk f Pz Θ₀ '' W))) ∂PS =
        ∫ S, ∫ ω, (primalEmpRisk f Θ₀ S (alg₀ S ω).1 -
          sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA ∂PS +
        ∫ S, ∫ ω, (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 -
          primalEmpRisk f Θ₀ S (alg₀ S ω).1) ∂PA ∂PS +
        ∫ S, (sInf (primalEmpRisk f Θ₀ S '' W) - sInf (primalPopRisk f Pz Θ₀ '' W)) ∂PS := by
      have hadd := integral_add (hI1.add hI2) hI3
      simp only [Pi.add_apply] at hadd
      rw [integral_add hI1 hI2] at hadd
      exact hadd
    calc ∫ S, ∫ ω, (primalPopRisk f Pz Θ (alg₀ S ω).1 - sInf (primalPopRisk f Pz Θ '' W)) ∂PA ∂PS
        = ∫ S, ∫ ω, (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 -
            sInf (primalPopRisk f Pz Θ₀ '' W)) ∂PA ∂PS :=
          integral_congr_ae (Eventually.of_forall fun S ↦ integral_congr_ae
            (Eventually.of_forall fun ω ↦ by dsimp only; rw [hPopEq _ (hW₀ S ω), hInfEq]))
      _ = (∫ S, ∫ ω, (primalEmpRisk f Θ₀ S (alg₀ S ω).1 -
              sInf (primalEmpRisk f Θ₀ S '' W)) ∂PA ∂PS +
            ∫ S, ∫ ω, (primalPopRisk f Pz Θ₀ (alg₀ S ω).1 -
              primalEmpRisk f Θ₀ S (alg₀ S ω).1) ∂PA ∂PS) +
            ∫ S, (sInf (primalEmpRisk f Θ₀ S '' W) - sInf (primalPopRisk f Pz Θ₀ '' W)) ∂PS := by
          rw [integral_congr_ae (Eventually.of_forall hsplit), hsum_add]
      _ ≤ (φA Mw + φA Ce₀) / ψA (T : ℝ) + genErrPrimalRisk f Pz Θ₀ PA alg₀ +
            4 * LθStar * Ce₀ / Real.sqrt (n : ℝ) := by
          rw [genErrPrimalRisk_def]; linarith
  have hr_bd : ∀ w ∈ W, |primalPopRisk f Pz Θ w| ≤ 1 := fun w hw ↦ by
    obtain ⟨θ, hθ⟩ := hPopNe w hw
    rw [primalPopRisk_eq_of_mem_popMaxSet hθ, popRisk_def, ← Real.norm_eq_abs]
    have hInt : Integrable (f w θ) Pz := (integrable_const (1 : ℝ)).mono'
      (hfMeas w hw θ hθ.1) (Eventually.of_forall fun z ↦ by
        simpa only [Real.norm_eq_abs] using hfBound w hw θ hθ.1 z)
    refine (norm_integral_le_integral_norm _).trans ?_
    have hm := integral_mono hInt.norm (integrable_const (1 : ℝ)) fun z ↦ by
      simpa only [Real.norm_eq_abs] using hfBound w hw θ hθ.1 z
    simpa only [integral_const, smul_eq_mul, probReal_univ, one_mul] using hm
  have hTail : ∫ p : (Fin n → Z) × ΩA,
        (primalPopRisk f Pz Θ (alg p.1 p.2).1 - primalPopRisk f Pz Θ (alg₀ p.1 p.2).1)
        ∂(PS.prod PA) ≤ 2 * δ := by
    have hm := integral_mono (hIntPopAlg.sub hIntPopAlg₀)
      ((integrable_const (2 : ℝ)).indicator hE_meas.compl) fun p ↦ by
        by_cases hp : p ∈ E
        · simp [hE_eq p hp, Set.indicator_of_notMem (notMem_compl_iff.mpr hp)]
        · rw [Set.indicator_of_mem (mem_compl hp)]
          dsimp only [Pi.sub_apply]
          have hA := abs_le.mp (hr_bd _ (hW p.1 p.2))
          have hB := abs_le.mp (hr_bd _ (hW₀ p.1 p.2))
          linarith
    dsimp only [Pi.sub_apply] at hm
    rw [integral_indicator hE_meas.compl, setIntegral_const, smul_eq_mul] at hm
    have hEc : (PS.prod PA).real Eᶜ = 1 - (PS.prod PA).real E := by
      rw [measureReal_compl hE_meas, probReal_univ]
    nlinarith
  have hProd : ∫ S : Fin n → Z, ∫ ω : ΩA,
        (primalPopRisk f Pz Θ (alg S ω).1 - sInf (primalPopRisk f Pz Θ '' W)) ∂PA ∂PS -
      ∫ S : Fin n → Z, ∫ ω : ΩA,
        (primalPopRisk f Pz Θ (alg₀ S ω).1 - sInf (primalPopRisk f Pz Θ '' W)) ∂PA ∂PS =
      ∫ p : (Fin n → Z) × ΩA,
        (primalPopRisk f Pz Θ (alg p.1 p.2).1 - primalPopRisk f Pz Θ (alg₀ p.1 p.2).1)
        ∂(PS.prod PA) := by
    have hA1 : Integrable (fun p : (Fin n → Z) × ΩA ↦
        primalPopRisk f Pz Θ (alg p.1 p.2).1 - sInf (primalPopRisk f Pz Θ '' W)) (PS.prod PA) :=
      hIntPopAlg.sub (integrable_const _)
    have hA0 : Integrable (fun p : (Fin n → Z) × ΩA ↦
        primalPopRisk f Pz Θ (alg₀ p.1 p.2).1 - sInf (primalPopRisk f Pz Θ '' W)) (PS.prod PA) :=
      hIntPopAlg₀.sub (integrable_const _)
    rw [← integral_prod _ hA1, ← integral_prod _ hA0, ← integral_sub hA1 hA0]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ by ring)
  linarith

/-- **Errata witness for `Theorem \ref{populated_primal_gap}`** (`Comparison_GDA_GDMax.tex:28`,
`Appendix.tex:477`): replacing `+ 2 * δ` by `+ δ` fails when `f` takes values in `[-1, 1]`,
even under every hypothesis of `populated_primal_gap`. -/
theorem not_populated_primal_gap_one_delta : ∃ (Pz : Measure Bool)
    (_ : IsProbabilityMeasure Pz) (PA : Measure Unit) (_ : IsProbabilityMeasure PA)
    (n T : ℕ) (f : ℝ → ℝ → Bool → ℝ) (gθ : ℝ → ℝ → Bool → ℝ) (W Θ Θ₀ : Set ℝ) (P P₀ : ℝ → ℝ)
    (alg alg₀ : (Fin n → Bool) → Unit → ℝ × ℝ) (wStar Mw Cp Ce₀ ℓθθ LθStar δ : ℝ)
    (φA ψA : ℝ → ℝ) (E : Set ((Fin n → Bool) × Unit)),
    1 ≤ n ∧ TauCeti.IsConvexProj Θ P ∧ TauCeti.IsConvexProj Θ₀ P₀ ∧ Θ₀ ⊆ Θ ∧
    closedBall (0 : ℝ) Cp ⊆ Θ₀ ∧ (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z, |f w θ z| ≤ 1) ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz) ∧
    (∀ S ω, (alg S ω).1 ∈ W) ∧ (∀ S ω, (alg₀ S ω).1 ∈ W) ∧ MeasurableSet E ∧
    1 - δ ≤ ((Measure.pi fun _ : Fin n ↦ Pz).prod PA).real E ∧
    (∀ p ∈ E, (alg p.1 p.2).1 = (alg₀ p.1 p.2).1) ∧
    (∀ w ∈ W, ‖w‖ ≤ Mw) ∧ HasEmpiricalConvRate f W Θ₀ PA alg₀ Mw Ce₀ φA ψA T ∧
    (∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty) ∧
    BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W) ∧
    popThetaCapacity f Pz W Θ ≤ Cp ∧
    (∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w)) ∧
    (∀ w ∈ W, Continuous (popRisk f Pz w)) ∧
    wStar ∈ W ∧ IsMinOn (primalPopRisk f Pz Θ) W wStar ∧
    (∀ z : Bool, ConcaveOn ℝ univ (fun θ ↦ f wStar θ z)) ∧
    (∀ z : Bool, TauCeti.HasLipschitzGrad ℓθθ (fun θ ↦ f wStar θ z) (fun θ ↦ gθ wStar θ z)) ∧
    (∀ θ ∈ Θ₀, AEStronglyMeasurable (fun z ↦ gθ wStar θ z) Pz) ∧
    (∀ θ₁ ∈ Θ₀, ∀ θ₂ ∈ Θ₀, ∀ z : Bool, |f wStar θ₁ z - f wStar θ₂ z| ≤ LθStar * ‖θ₁ - θ₂‖) ∧
    (∀ θ ∈ Θ₀, ∀ z : Bool, ‖gθ wStar θ z‖ ≤ LθStar) ∧
    BddAbove ((fun θ ↦ popRisk f Pz wStar θ) '' Θ₀) ∧
    (∀ S : Fin n → Bool, (empMaxSet f Θ₀ S wStar).Nonempty) ∧
    BddAbove ((fun p : (Fin n → Bool) × ℝ ↦
      infDist 0 (empMaxSet f Θ₀ p.1 p.2)) '' (univ ×ˢ W)) ∧
    empThetaCapacity f W Θ₀ n ≤ Ce₀ ∧
    (∀ S : Fin n → Bool, BddBelow (primalEmpRisk f Θ₀ S '' W)) ∧
    Integrable (fun p : (Fin n → Bool) × Unit ↦ primalPopRisk f Pz Θ (alg p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA) ∧
    Integrable (fun p : (Fin n → Bool) × Unit ↦ primalPopRisk f Pz Θ (alg₀ p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA) ∧
    Integrable (fun p : (Fin n → Bool) × Unit ↦ primalEmpRisk f Θ₀ p.1 (alg₀ p.1 p.2).1)
      ((Measure.pi fun _ ↦ Pz).prod PA) ∧
    Integrable (fun S : Fin n → Bool ↦ sInf (primalEmpRisk f Θ₀ S '' W))
      (Measure.pi fun _ ↦ Pz) ∧
    (∀ S : Fin n → Bool, Integrable (fun ω ↦ primalEmpRisk f Θ₀ S (alg₀ S ω).1) PA) ∧
    (∀ S : Fin n → Bool,
      Integrable (fun ω ↦ primalPopRisk f Pz Θ₀ (alg₀ S ω).1 - primalEmpRisk f Θ₀ S (alg₀ S ω).1)
        PA) ∧
    LθStar = 0 ∧ Ce₀ = 0 ∧
    (φA Mw + φA Ce₀) / ψA (T : ℝ) + genErrPrimalRisk f Pz Θ₀ PA alg₀ +
      4 * LθStar * Ce₀ / Real.sqrt (n : ℝ) + δ <
      ∫ S : Fin n → Bool, ∫ ω : Unit,
        (primalPopRisk f Pz Θ (alg S ω).1 - sInf (primalPopRisk f Pz Θ '' W)) ∂PA
        ∂(Measure.pi fun _ : Fin n ↦ Pz) := by
  have := isProb_uniformBool2
  let f : ℝ → ℝ → Bool → ℝ := fun w _ _ ↦ 2 * w - 1
  let gθ : ℝ → ℝ → Bool → ℝ := fun _ _ _ ↦ 0
  let W : Set ℝ := Set.Icc 0 1; let Θ : Set ℝ := Set.Icc 0 0
  let P : ℝ → ℝ := fun x ↦ max 0 (min 0 x)
  let alg : (Fin 1 → Bool) → Unit → ℝ × ℝ := fun S _ ↦ (if S 0 then 1 else 0, 0)
  let alg₀ : (Fin 1 → Bool) → Unit → ℝ × ℝ := fun _ _ ↦ (0, 0)
  let φA : ℝ → ℝ := fun x ↦ max 0 (x - 1); let ψA : ℝ → ℝ := fun x ↦ max 1 x
  let E : Set ((Fin 1 → Bool) × Unit) := {p | p.1 0 = false}
  have hP := isConvexProj_Icc_real (le_refl (0 : ℝ))
  have hpop (w θ : ℝ) : popRisk f uniformBool2 w θ = 2 * w - 1 := by
    rw [popRisk_def, integral_uniformBool2]; simp [f]
  have hprimalPop (w : ℝ) : primalPopRisk f uniformBool2 Θ w = 2 * w - 1 := by
    rw [primalPopRisk_def]; simp_rw [hpop]
    exact IsGreatest.csSup_eq ⟨⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hemp (S : Fin 1 → Bool) (w θ : ℝ) : empRisk f S w θ = 2 * w - 1 := by
    simp [empRisk_def, f]
  have hprimalEmp (S : Fin 1 → Bool) (w : ℝ) : primalEmpRisk f Θ S w = 2 * w - 1 := by
    rw [primalEmpRisk_def]; simp_rw [hemp]
    exact IsGreatest.csSup_eq ⟨⟨0, ⟨le_rfl, le_rfl⟩, rfl⟩, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hInfPop : sInf (primalPopRisk f uniformBool2 Θ '' W) = -1 := by
    refine IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hprimalPop]; norm_num⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩; rw [hprimalPop]; linarith [hw.1]
  have hInfEmp (S : Fin 1 → Bool) : sInf (primalEmpRisk f Θ S '' W) = -1 := by
    refine IsLeast.csInf_eq ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by rw [hprimalEmp]; norm_num⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩; rw [hprimalEmp]; linarith [hw.1]
  have hMw : ∀ w ∈ W, ‖w‖ ≤ (1 : ℝ) := fun w hw ↦ by
    rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨by linarith [hw.1], hw.2⟩
  have hpopMax (w : ℝ) : popMaxSet f uniformBool2 Θ w = {0} := by
    ext θ; simp [mem_popMaxSet_iff, isMaxOn_iff, Θ, hpop]
  have hempMax (S : Fin 1 → Bool) (w : ℝ) : empMaxSet f Θ S w = {0} := by
    ext θ; simp [mem_empMaxSet_iff, isMaxOn_iff, Θ, hemp]
  have hbddCe : BddAbove ((fun p : (Fin 1 → Bool) × ℝ ↦
      infDist 0 (empMaxSet f Θ p.1 p.2)) '' (univ ×ˢ W)) :=
    ⟨0, by rintro _ ⟨⟨S, w⟩, _, rfl⟩; simp [hempMax]⟩
  have hCeLe : empThetaCapacity f W Θ 1 ≤ 0 :=
    csSup_le ⟨0, (fun _ ↦ true, 0), ⟨mem_univ _, ⟨le_rfl, zero_le_one⟩⟩, by simp [hempMax]⟩
      (by rintro _ ⟨⟨S, w⟩, _, rfl⟩; simp [hempMax])
  refine ⟨uniformBool2, isProb_uniformBool2, Measure.dirac (), inferInstance, 1, 1, f, gθ,
    W, Θ, Θ, P, P, alg, alg₀, 0, 1, 0, 0, 1, 0, 1 / 2, φA, ψA, E, le_rfl, hP, hP, Subset.rfl,
    by simp [Θ], fun w hw _ _ _ ↦ abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩,
    fun _ _ _ _ ↦ aestronglyMeasurable_const,
    fun S _ ↦ by dsimp [alg]; split_ifs <;> norm_num [W], fun _ _ ↦ ⟨le_rfl, zero_le_one⟩,
    MeasurableSet.of_discrete, ?_, fun p hp ↦ ?_, hMw, ?_, fun w _ ↦ ?_,
    ⟨0, by rintro _ ⟨w, _, rfl⟩; simp [hpopMax]⟩,
    csSup_le ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simp [hpopMax]⟩
      (by rintro _ ⟨w, _, rfl⟩; simp [hpopMax]),
    fun w _ ↦ by simp_rw [show popRisk f uniformBool2 w = fun _ ↦ 2 * w - 1 from funext (hpop w)]
                 exact concaveOn_const _ convex_univ,
    fun w _ ↦ by simp_rw [show popRisk f uniformBool2 w = fun _ ↦ 2 * w - 1 from funext (hpop w)]
                 exact continuous_const,
    ⟨le_rfl, zero_le_one⟩, fun w hw ↦ ?_, fun _ ↦ concaveOn_const _ convex_univ,
    fun _ ↦ ⟨zero_le_one, fun (θ : ℝ) ↦ (hasFDerivAt_const (2 * (0 : ℝ) - 1) θ).congr_fderiv
      (ContinuousLinearMap.ext fun (x : ℝ) ↦ by simp [gθ]),
      fun _ _ ↦ by simp [gθ]⟩,
    fun _ _ ↦ aestronglyMeasurable_const,
    fun _ _ _ _ _ ↦ by simp [f], fun _ _ _ ↦ by simp [gθ],
    ⟨-1, by rintro _ ⟨θ, _, rfl⟩; dsimp only; rw [hpop]; norm_num⟩,
    fun S ↦ ⟨0, ⟨⟨le_rfl, le_rfl⟩, fun θ _ ↦ by simp [hemp]⟩⟩,
    hbddCe, hCeLe,
    fun S ↦ ⟨-1, by rintro _ ⟨w, hw, rfl⟩; rw [hprimalEmp]; linarith [hw.1]⟩,
    Integrable.of_finite, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, fun _ ↦ Integrable.of_finite, rfl, rfl, ?_⟩
  · have hEeq : E = ({S : Fin 1 → Bool | S 0 = false} : Set (Fin 1 → Bool)) ×ˢ univ := by
      ext p; simp [E]
    rw [hEeq, measureReal_def, Measure.prod_prod]
    have hPi : (Measure.pi fun _ : Fin 1 ↦ uniformBool2) {S | S 0 = false} = (2 : ℝ≥0∞)⁻¹ := by
      have hset : {S : Fin 1 → Bool | S 0 = false} = (univ : Set (Fin 1)).pi fun _ ↦ {false} := by
        ext S; simp [Fin.forall_fin_one]
      rw [hset, Measure.pi_pi]; simp [uniformBool2_singleton]
    simp [hPi]; norm_num
  · simp only [E, Set.mem_ofPred_eq] at hp; simp [alg, alg₀, hp]
  · refine ⟨hMw, hbddCe, hCeLe, fun _ ↦ le_max_left _ _,
      fun _ _ h ↦ max_le_max_left _ (sub_le_sub_right h 1),
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun x hx ↦ le_trans (by linarith)
        (le_max_right _ _)⟩,
      fun _ ↦ (zero_le_one.trans (le_max_left _ _)), fun _ _ h ↦ max_le_max_left _ h,
      tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun x hx ↦ hx.trans (le_max_right _ _)⟩,
      by norm_num [ψA], fun S ↦ by rw [hInfEmp]; simp [alg₀, hprimalEmp, φA]⟩
  · exact ⟨0, ⟨⟨le_rfl, le_rfl⟩, fun θ _ ↦ by simp [hpop]⟩⟩
  · simp only [Set.mem_ofPred_eq]; rw [hprimalPop, hprimalPop]; linarith [hw.1]
  · have hgen0 : genErrPrimalRisk f uniformBool2 Θ (Measure.dirac ()) alg₀ = 0 := by
      rw [genErrPrimalRisk_def]; simp [alg₀, hprimalPop, hprimalEmp]
    have hint_alg : ∫ S : Fin 1 → Bool, ∫ ω : Unit,
          (primalPopRisk f uniformBool2 Θ (alg S ω).1 -
            sInf (primalPopRisk f uniformBool2 Θ '' W)) ∂(Measure.dirac ())
          ∂(Measure.pi fun _ : Fin 1 ↦ uniformBool2) = 1 := by
      simp_rw [integral_dirac, hInfPop, hprimalPop, integral_pi_uniformBool2]
      have hsum : ∑ S : Fin 1 → Bool, (2 * (alg S ()).1 - 1 - -1) = 2 := by
        rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _
          (fun b ↦ 2 * (if b then (1 : ℝ) else 0) - 1 - -1) fun S ↦ by simp [alg],
          Fintype.sum_bool]; norm_num
      rw [hsum]; norm_num
    rw [hgen0, hint_alg]; norm_num [φA, ψA]

end PopulatedPrimalGap

/-! ### GDA stability (`Lemma \ref{lemma:gda_stab}`) and primal risk -/

section GDAStabilityAndPrimalRisk

section GDAStab
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
  [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]

private lemma norm_gdaStep_sub_le {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ}
    (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    {gw₁ gw₂ : Hw → Hθ → Hw} {gθ₁ gθ₂ : Hw → Hθ → Hθ} {α β c ℓ δ_g : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαc : α ≤ c) (hβc : β ≤ c)
    (hSmooth₁ : ∀ u ∈ W ×ˢ Θ, ∀ v ∈ W ×ˢ Θ,
      ‖WithLp.toLp 2 (gw₁ u.1 u.2 - gw₁ v.1 v.2, gθ₁ u.1 u.2 - gθ₁ v.1 v.2)‖ ≤
        ℓ * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖)
    (hDiff : ∀ u ∈ W ×ˢ Θ, ‖WithLp.toLp 2 (gw₁ u.1 u.2 - gw₂ u.1 u.2, gθ₁ u.1 u.2 - gθ₂ u.1 u.2)‖ ≤
      δ_g)
    {u v : Hw × Hθ} (hu : u ∈ W ×ˢ Θ) (hv : v ∈ W ×ˢ Θ) :
    ‖WithLp.toLp 2 (gdaStep Pw Pθ gw₁ gθ₁ α β u) - WithLp.toLp 2 (gdaStep Pw Pθ gw₂ gθ₂ α β v)‖ ≤
      (1 + c * ℓ) * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ + c * δ_g := by
  have hPw_lip : ∀ x y, ‖Pw x - Pw y‖ ≤ ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hPw.lipschitzWith.dist_le_mul x y
  have hPθ_lip : ∀ x y, ‖Pθ x - Pθ y‖ ≤ ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hPθ.lipschitzWith.dist_le_mul x y
  let x := WithLp.toLp 2 (u.1 - α • gw₁ u.1 u.2, u.2 + β • gθ₁ u.1 u.2)
  let y := WithLp.toLp 2 (v.1 - α • gw₂ v.1 v.2, v.2 + β • gθ₂ v.1 v.2)
  have hP_le : ‖WithLp.toLp 2 (gdaStep Pw Pθ gw₁ gθ₁ α β u) -
      WithLp.toLp 2 (gdaStep Pw Pθ gw₂ gθ₂ α β v)‖ ≤ ‖x - y‖ := by
    refine nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) ?_
    simp only [← sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
      WithLp.toLp_fst, WithLp.toLp_snd, gdaStep_fst, gdaStep_snd, x, y]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hPw_lip _ _) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hPθ_lip _ _) 2)
  let s1 := WithLp.toLp 2 (-(α • (gw₁ u.1 u.2 - gw₁ v.1 v.2)), β • (gθ₁ u.1 u.2 - gθ₁ v.1 v.2))
  let s2 := WithLp.toLp 2 (-(α • (gw₁ v.1 v.2 - gw₂ v.1 v.2)), β • (gθ₁ v.1 v.2 - gθ₂ v.1 v.2))
  have hxy : x - y = (WithLp.toLp 2 u - WithLp.toLp 2 v) + s1 + s2 := by
    apply WithLp.ofLp_injective; ext <;>
      simp only [x, y, s1, s2, WithLp.ofLp_add, WithLp.ofLp_sub, Prod.fst_add,
        Prod.snd_add, Prod.fst_sub, Prod.snd_sub, smul_sub] <;> abel
  have hs1 : ‖s1‖ ≤ c * ℓ * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := by
    calc ‖s1‖ = ‖WithLp.toLp 2 (α • (gw₁ u.1 u.2 - gw₁ v.1 v.2),
            β • (gθ₁ u.1 u.2 - gθ₁ v.1 v.2))‖ := norm_toLp2_neg_fst _ _
      _ ≤ c * ‖WithLp.toLp 2 (gw₁ u.1 u.2 - gw₁ v.1 v.2, gθ₁ u.1 u.2 - gθ₁ v.1 v.2)‖ :=
          norm_toLp2_scale_pair_le hα hβ hαc hβc _ _
      _ ≤ c * (ℓ * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖) :=
          mul_le_mul_of_nonneg_left (hSmooth₁ u hu v hv) (hα.trans hαc)
      _ = c * ℓ * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := by ring
  have hs2 : ‖s2‖ ≤ c * δ_g := by
    calc ‖s2‖ = ‖WithLp.toLp 2 (α • (gw₁ v.1 v.2 - gw₂ v.1 v.2),
            β • (gθ₁ v.1 v.2 - gθ₂ v.1 v.2))‖ := norm_toLp2_neg_fst _ _
      _ ≤ c * ‖WithLp.toLp 2 (gw₁ v.1 v.2 - gw₂ v.1 v.2, gθ₁ v.1 v.2 - gθ₂ v.1 v.2)‖ :=
          norm_toLp2_scale_pair_le hα hβ hαc hβc _ _
      _ ≤ c * δ_g := mul_le_mul_of_nonneg_left (hDiff v hv) (hα.trans hαc)
  have htri : ‖x - y‖ ≤ ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ + ‖s1‖ + ‖s2‖ := by
    rw [hxy]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- **Lemma `lemma:gda_stab`** (`Comparison_GDA_GDMax.tex:45-48`, `Appendix.tex:483-493`),
including the missing `Real.exp (c₀ * ℓ)` factor from discrete Gronwall:
for diminishing GDA stepsizes `α_t = α₀ / (t + 1)` and `β_t = β₀ / (t + 1)` with `c₀ = max α₀ β₀`,
neighboring datasets `S, S'`, and `u₀ ∈ W × Θ`,
`‖toLp 2 (u_S T) - toLp 2 (u_{S'} T)‖ ≤ 2 * Real.exp (c₀ * ℓ) * L_Θ * T ^ (c₀ * ℓ) / (n * ℓ)`. -/
theorem lemma_gda_stab {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ}
    {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} {n : ℕ}
    {α₀ β₀ ℓ LΘ : ℝ} {u₀ : Hw × Hθ}
    (hn : 1 ≤ n) (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (hℓ : 0 < ℓ)
    (hGradSmooth : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖)
    (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ LΘ)
    {S S' : Fin n → Z} (hnb : Neighboring S S') (T : ℕ) :
    let c₀ := max α₀ β₀
    let uS := gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ u₀ T
    let uS' := gdaDiminishingIter Pw Pθ (empGradW gw S') (empGradθ gθ S') α₀ β₀ u₀ T
    ‖WithLp.toLp 2 uS - WithLp.toLp 2 uS'‖ ≤
      2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) := by
  intro c₀ uS uS'
  have hc₀ : 0 ≤ c₀ := hα₀.trans (le_max_left α₀ β₀)
  have hLΘ : 0 ≤ LΘ := (norm_nonneg _).trans (hGradBound u₀.1 hu₀.1 u₀.2 hu₀.2 (S ⟨0, hn⟩))
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp only [uS, uS', gdaDiminishingIter_zero, sub_self, norm_zero]
    positivity
  rcases hc₀.eq_or_lt with hc0 | hc_pos
  · have hα0 : α₀ = 0 := le_antisymm ((le_max_left α₀ β₀).trans_eq hc0.symm) hα₀
    have hβ0 : β₀ = 0 := le_antisymm ((le_max_right α₀ β₀).trans_eq hc0.symm) hβ₀
    have hstat (R : Fin n → Z) (k : ℕ) :
        gdaDiminishingIter Pw Pθ (empGradW gw R) (empGradθ gθ R) α₀ β₀ u₀ k = u₀ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [gdaDiminishingIter_succ, ih, hα0, hβ0, gdaStep_def]
        simp only [zero_div, zero_smul, sub_zero, add_zero]
        exact Prod.ext (hPw.eq_of_mem hu₀.1) (hPθ.eq_of_mem hu₀.2)
    simp only [uS, uS', hstat S T, hstat S' T, sub_self, norm_zero]
    positivity
  let δ (t : ℕ) : ℝ := ‖WithLp.toLp 2 (gdaDiminishingIter Pw Pθ (empGradW gw S)
      (empGradθ gθ S) α₀ β₀ u₀ t) -
    WithLp.toLp 2 (gdaDiminishingIter Pw Pθ (empGradW gw S') (empGradθ gθ S') α₀ β₀ u₀ t)‖
  have hEmpSmooth (R : Fin n → Z) : ∀ u ∈ W ×ˢ Θ, ∀ v ∈ W ×ˢ Θ,
      ‖WithLp.toLp 2 (empGradW gw R u.1 u.2 - empGradW gw R v.1 v.2,
        empGradθ gθ R u.1 u.2 - empGradθ gθ R v.1 v.2)‖ ≤
        ℓ * ‖WithLp.toLp 2 u - WithLp.toLp 2 v‖ := fun u hu v hv ↦ by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : WithLp.toLp 2 (empGradW gw R u.1 u.2 - empGradW gw R v.1 v.2,
          empGradθ gθ R u.1 u.2 - empGradθ gθ R v.1 v.2) =
        (n : ℝ)⁻¹ • ∑ i : Fin n,
          WithLp.toLp 2 (gw u.1 u.2 (R i) - gw v.1 v.2 (R i),
            gθ u.1 u.2 (R i) - gθ v.1 v.2 (R i)) := by
      apply WithLp.ofLp_injective; ext <;>
        simp [empGradW_apply, empGradθ_apply, WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum,
          Finset.smul_sum, ← Finset.sum_sub_distrib, ← smul_sub]
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
      hGradSmooth u.1 hu.1 v.1 hv.1 u.2 hu.2 v.2 hv.2 (R i)))
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by
        simp [Finset.sum_const, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne'])
  have hEmpDiff : ∀ u ∈ W ×ˢ Θ,
      ‖WithLp.toLp 2 (empGradW gw S u.1 u.2 - empGradW gw S' u.1 u.2,
        empGradθ gθ S u.1 u.2 - empGradθ gθ S' u.1 u.2)‖ ≤ 2 * LΘ / (n : ℝ) := fun u hu ↦ by
    obtain ⟨i₀, hi₀⟩ := hnb
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have heq : WithLp.toLp 2 (empGradW gw S u.1 u.2 - empGradW gw S' u.1 u.2,
          empGradθ gθ S u.1 u.2 - empGradθ gθ S' u.1 u.2) =
        (n : ℝ)⁻¹ • (WithLp.toLp 2 (gw u.1 u.2 (S i₀), gθ u.1 u.2 (S i₀)) -
          WithLp.toLp 2 (gw u.1 u.2 (S' i₀), gθ u.1 u.2 (S' i₀))) := by
      apply WithLp.ofLp_injective; ext <;>
      · simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
          Prod.smul_snd, empGradW_apply, empGradθ_apply, ← smul_sub]
        congr 1; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hi₀ j hj, sub_self])
          (fun hm ↦ absurd (Finset.mem_univ i₀) hm)
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
      (hGradBound u.1 hu.1 u.2 hu.2 (S i₀)) (hGradBound u.1 hu.1 u.2 hu.2 (S' i₀))))
      (inv_nonneg.mpr hn_pos.le)).trans_eq (by ring)
  have hrec (t : ℕ) :
      δ (t + 1) ≤ (1 + (c₀ * ℓ) / ((t : ℝ) + 1)) * δ t +
        (c₀ * (2 * LΘ / (n : ℝ))) / ((t : ℝ) + 1) := by
    have hden : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have ht := norm_gdaStep_sub_le hPw hPθ
      (α := α₀ / ((t : ℝ) + 1)) (β := β₀ / ((t : ℝ) + 1)) (c := c₀ / ((t : ℝ) + 1))
      (div_nonneg hα₀ hden.le) (div_nonneg hβ₀ hden.le)
      (div_le_div_of_nonneg_right (le_max_left _ _) hden.le)
      (div_le_div_of_nonneg_right (le_max_right _ _) hden.le)
      (hEmpSmooth S) hEmpDiff
      (gdaDiminishingIter_mem hPw hPθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ hu₀ t)
      (gdaDiminishingIter_mem hPw hPθ (empGradW gw S') (empGradθ gθ S') α₀ β₀ hu₀ t)
    simpa only [δ, gdaDiminishingIter_succ, div_mul_eq_mul_div, mul_div_assoc', div_right_comm]
      using ht
  have hgr := discrete_gronwall_harmonic (mul_pos hc_pos hℓ)
    (mul_nonneg hc₀ (div_nonneg (mul_nonneg zero_le_two hLΘ) (Nat.cast_nonneg n)))
    (by simp [δ]) hrec hT
  have hle : (Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) - 1) *
        (c₀ * (2 * LΘ / (n : ℝ)) / (c₀ * ℓ)) ≤
      2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) := by
    have hdiv : c₀ * (2 * LΘ / (n : ℝ)) / (c₀ * ℓ) = 2 * LΘ / ((n : ℝ) * ℓ) := by
      field_simp [hc_pos.ne', hℓ.ne']
    rw [hdiv]
    have hnn : 0 ≤ 2 * LΘ / ((n : ℝ) * ℓ) := by positivity
    have hmul : Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) * (2 * LΘ / ((n : ℝ) * ℓ)) =
        2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) := by ring
    linarith [mul_le_mul_of_nonneg_right
      (sub_le_self (Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ)) zero_le_one) hnn]
  exact hgr.trans hle

/-- Algorithmic `ε`-stability (`IsStableAlg`) of `T`-step diminishing-stepsize GDA. -/
theorem isStableAlg_gdaDiminishingIter {ΩA : Type*} [MeasurableSpace ΩA]
    {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ}
    {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} {n : ℕ}
    (PA : Measure ΩA) [IsProbabilityMeasure PA] {α₀ β₀ ℓ LΘ : ℝ} {u₀ : Hw × Hθ}
    (hn : 1 ≤ n) (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (hℓ : 0 < ℓ) (hLΘ : 0 ≤ LΘ)
    (hGradSmooth : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖)
    (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ LΘ)
    (T : ℕ) :
    let c₀ := max α₀ β₀
    IsStableAlg (2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ)) PA
      (fun (S : Fin n → Z) (_ : ΩA) ↦
        gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ u₀ T) := by
  intro c₀; refine isStableAlg_iff.mpr ⟨by positivity, fun S S' hnb ↦ ?_⟩
  have hst := lemma_gda_stab hn hPw hPθ hu₀ hα₀ hβ₀ hℓ hGradSmooth hGradBound hnb T
  simp only [integral_const, smul_eq_mul, probReal_univ, one_mul]
  exact ⟨((WithLp.norm_fst_le Hw _).trans hst), ((WithLp.norm_snd_le Hw _).trans hst)⟩

/-- **Proposition `eq:primal_risk_GDA`** (`Comparison_GDA_GDMax.tex:54-59`), substituting the
repaired `lemma_gda_stab` bound into `lemma_main1` and cancelling `ℓ`:
`ζ_{gen}^P(GDA_T) ≤ L_Θ * √(8 * C_p^2) * √(exp(c₀ * ℓ) * T^(c₀ * ℓ) / n) +`
`2 * exp(c₀ * ℓ) * L_Θ^2 * T^(c₀ * ℓ) / (n * ℓ)`. -/
theorem prop_primal_risk_GDA [MeasurableSpace Z] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {f : Hw → Hθ → Z → ℝ} {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ}
    {gθPop : Hw → Hθ → Hθ} {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} {n : ℕ}
    {α₀ β₀ ℓ ℓθθ Cp LΘ : ℝ} {u₀ : Hw × Hθ} (T : ℕ)
    (hn : 1 ≤ n) (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (hℓ : 0 < ℓ) (hLΘ : 0 ≤ LΘ)
    (hGradSmooth : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖)
    (hGradBound : ∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ LΘ)
    (hPopConc : ∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w))
    (hPopSmooth : ∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w))
    (hPopGradW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hPopNe : ∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty)
    (hbddCp : BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W))
    (hCp : popThetaCapacity f Pz W Θ ≤ Cp)
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ,
      ∀ θ₂ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ LΘ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hfInt : ∀ w ∈ W, ∀ θ ∈ closedBall (0 : Hθ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz)
    (hBddEmp : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ))
    (hAlgMeasProd : AEStronglyMeasurable
      (fun p : (Fin n → Z) × Unit ↦
        (gdaDiminishingIter Pw Pθ (empGradW gw p.1) (empGradθ gθ p.1) α₀ β₀ u₀ T).1)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod (Measure.dirac ())))
    (hAlgBound : Integrable
      (fun p : (Fin n → Z) × Unit ↦
        ‖(gdaDiminishingIter Pw Pθ (empGradW gw p.1) (empGradθ gθ p.1) α₀ β₀ u₀ T).1‖)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod (Measure.dirac ())))
    (hIntEmpRisk : Integrable
      (fun p : (Fin n → Z) × Unit ↦
        primalEmpRisk f Θ p.1
          (gdaDiminishingIter Pw Pθ (empGradW gw p.1) (empGradθ gθ p.1) α₀ β₀ u₀ T).1)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod (Measure.dirac ()))) :
    let c₀ := max α₀ β₀
    genErrPrimalRisk f Pz Θ (Measure.dirac ())
      (fun (S : Fin n → Z) _ ↦
        gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ u₀ T) ≤
      LΘ * Real.sqrt (8 * Cp ^ 2) *
          Real.sqrt (Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) / (n : ℝ)) +
        2 * Real.exp (c₀ * ℓ) * LΘ ^ 2 * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) := by
  intro c₀
  have hStab := isStableAlg_gdaDiminishingIter (Measure.dirac ()) hn hPw hPθ hu₀ hα₀ hβ₀
    hℓ hLΘ hGradSmooth hGradBound T
  have hmain := lemma_main1 hn hPθ hℓ.le hLΘ
    (fun S _ ↦ (gdaDiminishingIter_mem hPw hPθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ hu₀ T).1)
    hPopConc hPopSmooth hPopGradW hPopNe hbddCp hCp hLip hStab hfInt hBddEmp hAlgMeasProd
    hAlgBound (fun _ _ _ ↦ integrable_const _) hIntEmpRisk
  have hCp_nn : 0 ≤ Cp := infDist_nonneg.trans
    ((le_csSup hbddCp ⟨u₀.1, hu₀.1, rfl⟩).trans hCp)
  refine hmain.trans_eq ?_
  have h1 : Real.sqrt (4 * LΘ * ℓ * Cp ^ 2) *
      Real.sqrt (2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ)) =
      LΘ * Real.sqrt (8 * Cp ^ 2) *
        Real.sqrt (Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) / (n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity),
      show 4 * LΘ * ℓ * Cp ^ 2 * (2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) /
          ((n : ℝ) * ℓ)) =
        (LΘ ^ 2 * (8 * Cp ^ 2)) * (Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) / (n : ℝ)) by
      field_simp [hℓ.ne']; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg LΘ), Real.sqrt_sq hLΘ]
  have h2 : 2 * Real.exp (c₀ * ℓ) * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) * LΘ =
      2 * Real.exp (c₀ * ℓ) * LΘ ^ 2 * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) := by ring
  rw [h1, h2]

end GDAStab

section GDASharpness

/-- **Errata witness for `Lemma \ref{lemma:gda_stab}`** (`Comparison_GDA_GDMax.tex:47`,
`Appendix.tex:491`): omitting `Real.exp (c₀ * ℓ)` fails even for the `[-1, 1]`-bounded linear
objective `f(w, θ; z) = boolVal2 z * w` at `n = 1, T = 1, c₀ = 3, ℓ = 2, L_Θ = 1`. -/
theorem not_lemma_gda_stab_without_exp : ∃ (f : ℝ → ℝ → Bool → ℝ) (gw gθ : ℝ → ℝ → Bool → ℝ)
    (W Θ : Set ℝ) (Pw Pθ : ℝ → ℝ) (n T : ℕ) (α₀ β₀ ℓ LΘ : ℝ) (u₀ : ℝ × ℝ) (S S' : Fin n → Bool),
    1 ≤ n ∧ TauCeti.IsConvexProj W Pw ∧ TauCeti.IsConvexProj Θ Pθ ∧ u₀.1 ∈ W ∧ u₀.2 ∈ Θ ∧
    0 ≤ α₀ ∧ 0 ≤ β₀ ∧ 0 < ℓ ∧ 0 ≤ LΘ ∧ Neighboring S S' ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Bool, |f w θ z| ≤ 1) ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Bool,
      HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w ∧
      HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Bool,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖) ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Bool, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ LΘ) ∧
    let c₀ := max α₀ β₀
    let uS := gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ u₀ T
    let uS' := gdaDiminishingIter Pw Pθ (empGradW gw S') (empGradθ gθ S') α₀ β₀ u₀ T
    2 * LΘ * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ) < ‖WithLp.toLp 2 uS - WithLp.toLp 2 uS'‖ := by
  let f : ℝ → ℝ → Bool → ℝ := fun w _ z ↦ boolVal2 z * w
  let gw : ℝ → ℝ → Bool → ℝ := fun _ _ z ↦ boolVal2 z
  let gθ : ℝ → ℝ → Bool → ℝ := fun _ _ _ ↦ 0
  let W : Set ℝ := Set.Icc (-1) 1; let Θ : Set ℝ := Set.Icc (-1) 1
  let Pw : ℝ → ℝ := fun x ↦ max (-1) (min 1 x); let Pθ : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  let S : Fin 1 → Bool := fun _ ↦ true; let S' : Fin 1 → Bool := fun _ ↦ false
  refine ⟨f, gw, gθ, W, Θ, Pw, Pθ, 1, 1, 3, 3, 2, 1, (0, 0), S, S', le_rfl,
    isConvexProj_Icc_real (by norm_num), isConvexProj_Icc_real (by norm_num),
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, ⟨0, fun j hj ↦ absurd (Fin.eq_zero j) hj⟩, fun w hw _ _ z ↦ ?_,
    fun w _ θ _ z ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h1 : |boolVal2 z| = 1 := by cases z <;> norm_num [boolVal2]
    have h2 : |w| ≤ 1 := abs_le.mpr ⟨hw.1, hw.2⟩
    simpa [f, abs_mul, h1] using h2
  · exact ((hasFDerivAt_id w).const_mul (boolVal2 z)).congr_fderiv
      (ContinuousLinearMap.ext fun (y : ℝ) ↦ by simp [gw, innerSL_apply_apply]; ring)
  · exact (hasFDerivAt_const (boolVal2 z * w) θ).congr_fderiv
      (ContinuousLinearMap.ext fun (y : ℝ) ↦ by simp [gθ])
  · intro _ _ _ _ _ _ _ _ z
    have hzero : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by simp
    simp only [gw, gθ, sub_self, hzero]; positivity
  · intro _ _ _ _ z; simp only [gw, gθ]
    refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_
    simp only [← sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
    cases z <;> norm_num [boolVal2]
  · dsimp only
    have huS : gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) 3 3 (0, 0) 1 =
        (-1, 0) := by
      simp [gdaDiminishingIter_succ, gdaStep_def, empGradW_apply, empGradθ_apply, gw, gθ, S,
        boolVal2, Pw, Pθ]
    have huS' : gdaDiminishingIter Pw Pθ (empGradW gw S') (empGradθ gθ S') 3 3 (0, 0) 1 =
        (1, 0) := by
      simp [gdaDiminishingIter_succ, gdaStep_def, empGradW_apply, empGradθ_apply, gw, gθ, S',
        boolVal2, Pw, Pθ]
    rw [huS, huS', show max (3 : ℝ) 3 * 2 = 6 by norm_num, Nat.cast_one, Real.one_rpow]
    have hnorm : ‖WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) - WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))‖ = 2 := by
      have hsq : ‖WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) - WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))‖ ^ 2 =
          4 := by
        simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
          WithLp.toLp_snd, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)) - WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))]
    rw [hnorm]; norm_num

/-- **Errata witness for `Proposition \ref{eq:primal_risk_GDA}`** (`Comparison_GDA_GDMax.tex:58`):
without `Real.exp (c₀ * ℓ)`, `ζ_{gen}^P(GDA_T)` exceeds the literal bound even when every
hypothesis of `prop_primal_risk_GDA` (including `|f| ≤ 1`, `BddAbove`, `Integrable`) holds. -/
theorem not_primal_risk_GDA_without_exp : ∃ (Z : Type) (_ : MeasurableSpace Z) (Pz : Measure Z)
    (_ : IsProbabilityMeasure Pz) (f : ℝ → ℝ → Z → ℝ) (gw gθ : ℝ → ℝ → Z → ℝ)
    (gθPop : ℝ → ℝ → ℝ) (W Θ : Set ℝ) (Pw Pθ : ℝ → ℝ) (n T : ℕ) (α₀ β₀ ℓ ℓθθ Cp LΘ : ℝ)
    (u₀ : ℝ × ℝ),
    1 ≤ n ∧ TauCeti.IsConvexProj W Pw ∧ TauCeti.IsConvexProj Θ Pθ ∧ u₀.1 ∈ W ∧ u₀.2 ∈ Θ ∧
    0 ≤ α₀ ∧ 0 ≤ β₀ ∧ 0 < ℓ ∧ 0 ≤ LΘ ∧ (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z, |f w θ z| ≤ 1) ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z,
      HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w ∧
      HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖) ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Z, ‖WithLp.toLp 2 (gw w θ z, gθ w θ z)‖ ≤ LΘ) ∧
    (∀ w ∈ W, ConcaveOn ℝ univ (popRisk f Pz w)) ∧
    (∀ w ∈ W, TauCeti.HasLipschitzGrad ℓθθ (popRisk f Pz w) (gθPop w)) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖gθPop w₁ θ - gθPop w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖) ∧
    (∀ w ∈ W, (popMaxSet f Pz Θ w).Nonempty) ∧
    BddAbove ((fun w ↦ infDist 0 (popMaxSet f Pz Θ w)) '' W) ∧
    popThetaCapacity f Pz W Θ ≤ Cp ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      |f w₁ θ₁ z - f w₂ θ₂ z| ≤ LΘ * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) ∧
    (∀ w ∈ W, ∀ θ ∈ closedBall (0 : ℝ) (2 * Cp + 1) ∩ Θ, Integrable (f w θ) Pz) ∧
    (∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ)) ∧
    AEStronglyMeasurable
      (fun p : (Fin n → Z) × Unit ↦
        (gdaDiminishingIter Pw Pθ (empGradW gw p.1) (empGradθ gθ p.1) α₀ β₀ u₀ T).1)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod (Measure.dirac ())) ∧
    Integrable
      (fun p : (Fin n → Z) × Unit ↦
        ‖(gdaDiminishingIter Pw Pθ (empGradW gw p.1) (empGradθ gθ p.1) α₀ β₀ u₀ T).1‖)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod (Measure.dirac ())) ∧
    Integrable
      (fun p : (Fin n → Z) × Unit ↦
        primalEmpRisk f Θ p.1
          (gdaDiminishingIter Pw Pθ (empGradW gw p.1) (empGradθ gθ p.1) α₀ β₀ u₀ T).1)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod (Measure.dirac ())) ∧
    let c₀ := max α₀ β₀
    (LΘ ^ ((3 : ℝ) / 2) * Real.sqrt (8 * Cp ^ 2 / ℓ) *
        Real.sqrt ((T : ℝ) ^ (c₀ * ℓ) / (n : ℝ)) +
      2 * LΘ ^ 2 * (T : ℝ) ^ (c₀ * ℓ) / ((n : ℝ) * ℓ)) <
      genErrPrimalRisk f Pz Θ (Measure.dirac ())
        (fun (S : Fin n → Z) _ ↦
          gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ u₀ T) := by
  have := isProb_uniformBool2
  let f : ℝ → ℝ → Bool → ℝ := fun w _ z ↦ boolVal2 z * w
  let gw : ℝ → ℝ → Bool → ℝ := fun _ _ z ↦ boolVal2 z
  let gθ : ℝ → ℝ → Bool → ℝ := fun _ _ _ ↦ 0
  let gθPop : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let W : Set ℝ := Set.Icc (-1) 1; let Θ : Set ℝ := Set.Icc (-1) 1
  let Pw : ℝ → ℝ := fun x ↦ max (-1) (min 1 x); let Pθ : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hpop (w θ : ℝ) : popRisk f uniformBool2 w θ = 0 := by
    rw [popRisk_def, integral_uniformBool2]; simp [f, boolVal2]
  have hprimalPop (w : ℝ) : primalPopRisk f uniformBool2 Θ w = 0 := by
    rw [primalPopRisk_def]; simp_rw [hpop]
    exact IsGreatest.csSup_eq ⟨⟨0, ⟨by norm_num [Θ], by norm_num [Θ]⟩, rfl⟩,
      by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hemp (S : Fin 1 → Bool) (w θ : ℝ) : empRisk f S w θ = boolVal2 (S 0) * w := by
    simp [empRisk_def, f]
  have hprimalEmp (S : Fin 1 → Bool) (w : ℝ) : primalEmpRisk f Θ S w = boolVal2 (S 0) * w := by
    rw [primalEmpRisk_def]; simp_rw [hemp]
    exact IsGreatest.csSup_eq ⟨⟨0, ⟨by norm_num [Θ], by norm_num [Θ]⟩, rfl⟩,
      by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hpopMax (w : ℝ) : popMaxSet f uniformBool2 Θ w = Θ := by
    ext θ; simp [mem_popMaxSet_iff, isMaxOn_iff, hpop]
  refine ⟨Bool, inferInstance, uniformBool2, isProb_uniformBool2, f, gw, gθ, gθPop, W, Θ, Pw, Pθ,
    1, 1, 3, 3, 4, 1, 0, 1, (0, 0), le_rfl, isConvexProj_Icc_real (by norm_num),
    isConvexProj_Icc_real (by norm_num), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    by norm_num, by norm_num, by norm_num, by norm_num, fun w hw _ _ z ↦ ?_,
    fun w _ θ _ z ↦ ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ ↦ by simp [gθPop],
    fun w _ ↦ ?_,
    ⟨0, by rintro _ ⟨w, _, rfl⟩; dsimp only; rw [hpopMax]
           exact le_of_eq (infDist_zero_of_mem ⟨by norm_num [Θ], by norm_num [Θ]⟩)⟩,
    ?_, ?_,
    fun _ _ _ _ ↦ Integrable.of_finite,
    fun S w _ ↦ ⟨boolVal2 (S 0) * w, by rintro _ ⟨θ, _, rfl⟩; simp [hemp]⟩,
    (Integrable.of_finite (μ := (Measure.pi fun _ : Fin 1 ↦ uniformBool2).prod
      (Measure.dirac ()))).aestronglyMeasurable,
    Integrable.of_finite, Integrable.of_finite, ?_⟩
  · have h1 : |boolVal2 z| = 1 := by cases z <;> norm_num [boolVal2]
    simpa [f, abs_mul, h1] using abs_le.mpr ⟨hw.1, hw.2⟩
  · exact ((hasFDerivAt_id w).const_mul (boolVal2 z)).congr_fderiv
      (ContinuousLinearMap.ext fun (y : ℝ) ↦ by simp [gw, innerSL_apply_apply]; ring)
  · exact (hasFDerivAt_const (boolVal2 z * w) θ).congr_fderiv
      (ContinuousLinearMap.ext fun (y : ℝ) ↦ by simp [gθ])
  · intro _ _ _ _ _ _ _ _ z
    have hzero : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by simp
    simp only [gw, gθ, sub_self, hzero]; positivity
  · intro _ _ _ _ z; simp only [gw, gθ]
    refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_
    simp only [← sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
    cases z <;> norm_num [boolVal2]
  · intro w _; simp_rw [show popRisk f uniformBool2 w = fun _ ↦ 0 from funext (hpop w)]
    exact concaveOn_const 0 convex_univ
  · intro w _; simp_rw [show popRisk f uniformBool2 w = fun _ ↦ 0 from funext (hpop w)]
    exact ⟨zero_le_one, fun (θ : ℝ) ↦ (hasFDerivAt_const (0 : ℝ) θ).congr_fderiv
      (ContinuousLinearMap.ext fun (y : ℝ) ↦ by simp [gθPop]),
      fun _ _ ↦ by simp [gθPop]⟩
  · exact ⟨0, ⟨⟨by norm_num [Θ], by norm_num [Θ]⟩, fun θ _ ↦ by simp [hpop]⟩⟩
  · rw [popThetaCapacity_def]
    refine csSup_le ⟨0, 0, ⟨by norm_num [W], by norm_num [W]⟩, by
      dsimp only; rw [hpopMax]; exact infDist_zero_of_mem ⟨by norm_num [Θ], by norm_num [Θ]⟩⟩ ?_
    rintro _ ⟨w, _, rfl⟩
    dsimp only; rw [hpopMax]
    exact le_of_eq (infDist_zero_of_mem ⟨by norm_num [Θ], by norm_num [Θ]⟩)
  · intro w₁ _ w₂ _ _ _ _ _ z; dsimp only [f]
    rw [show boolVal2 z * w₁ - boolVal2 z * w₂ = boolVal2 z * (w₁ - w₂) by ring,
      abs_mul, show |boolVal2 z| = 1 by cases z <;> norm_num [boolVal2], one_mul, one_mul]
    exact le_add_of_nonneg_right (norm_nonneg _)
  · dsimp only
    have hit (S : Fin 1 → Bool) :
        (gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) 3 3 (0, 0) 1).1 =
          -boolVal2 (S 0) := by
      cases h : S 0 <;> simp [gdaDiminishingIter_succ, gdaStep_def, empGradW_apply, gw, h,
        boolVal2, Pw]
    have hgen : genErrPrimalRisk f uniformBool2 Θ (Measure.dirac ())
        (fun (S : Fin 1 → Bool) _ ↦
          gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) 3 3 (0, 0) 1) = 1 := by
      rw [genErrPrimalRisk_def]; simp_rw [integral_dirac, hprimalPop, hprimalEmp, hit,
        integral_pi_uniformBool2]
      have hsum : ∑ S : Fin 1 → Bool, ((0 : ℝ) - boolVal2 (S 0) * (-boolVal2 (S 0))) = 2 := by
        rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool)
          (fun S : Fin 1 → Bool ↦ (0 : ℝ) - boolVal2 (S 0) * (-boolVal2 (S 0)))
          (fun b ↦ 0 - boolVal2 b * (-boolVal2 b)) fun S ↦ rfl, Fintype.sum_bool]
        norm_num [boolVal2]
      rw [hsum]; norm_num
    rw [hgen]; norm_num

end GDASharpness

end GDAStabilityAndPrimalRisk

/-! ### Boundedness of GDA iterates (`Lemma \ref{gda_bounded}`) and sharpness witnesses -/

section GDABounded

section LemmaBounded
variable {Hw Hθ Z : Type*} [NormedAddCommGroup Hw] [InnerProductSpace ℝ Hw]
  [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]

/-- **Lemma `gda_bounded`** (`Comparison_GDA_GDMax.tex:92-94`, `Appendix.tex:497-509`), with the
missing `Real.exp (c₀ * ℓ)` factor restored: for GDA with diminishing stepsizes `α₀ / (t + 1)`,
`β₀ / (t + 1)` from `u₀ = (w₀, θ₀) ∈ W × Θ`, `‖(u t).2 - θ₀‖ ≤ exp(c₀ * ℓ) * T^(c₀ * ℓ) * L₀ / ℓ`
for all `t ≤ T` (hence `‖(u t).2‖ ≤ exp(c₀ * ℓ) * T^(c₀ * ℓ) * L₀ / ℓ` when `θ₀ = 0`). -/
theorem lemma_gda_bounded {gw : Hw → Hθ → Z → Hw} {gθ : Hw → Hθ → Z → Hθ}
    {W : Set Hw} {Θ : Set Hθ} {Pw : Hw → Hw} {Pθ : Hθ → Hθ} {n : ℕ} (S : Fin n → Z)
    {α₀ β₀ ℓ L₀ : ℝ} {u₀ : Hw × Hθ}
    (hn : 1 ≤ n) (hPw : TauCeti.IsConvexProj W Pw) (hPθ : TauCeti.IsConvexProj Θ Pθ)
    (hu₀ : u₀.1 ∈ W ∧ u₀.2 ∈ Θ) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀) (hℓ : 0 < ℓ) (hL₀ : 0 ≤ L₀)
    (hGradSmooth : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖)
    (hGrad0 : ∀ z : Z, ‖WithLp.toLp 2 (gw u₀.1 u₀.2 z, gθ u₀.1 u₀.2 z)‖ ≤ L₀)
    {T t : ℕ} (ht : t ≤ T) :
    let c₀ := max α₀ β₀
    let u := gdaDiminishingIter Pw Pθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ u₀
    ‖(u t).2 - u₀.2‖ ≤ Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) * L₀ / ℓ := by
  intro c₀ u
  have hc₀ : 0 ≤ c₀ := hα₀.trans (le_max_left α₀ β₀)
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [u, gdaDiminishingIter_zero, sub_self, norm_zero]; positivity
  have hT_pos : 1 ≤ T := ht_pos.trans_le ht
  rcases hc₀.eq_or_lt with hc0 | hc_pos
  · have hα0 : α₀ = 0 := le_antisymm ((le_max_left α₀ β₀).trans_eq hc0.symm) hα₀
    have hβ0 : β₀ = 0 := le_antisymm ((le_max_right α₀ β₀).trans_eq hc0.symm) hβ₀
    have hstat (k : ℕ) : u k = u₀ := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [show u (k + 1) = gdaStep Pw Pθ (empGradW gw S) (empGradθ gθ S) (α₀ / ((k : ℝ) + 1))
          (β₀ / ((k : ℝ) + 1)) (u k) from gdaDiminishingIter_succ _ _ _ _ _ _ _ _, ih, hα0, hβ0,
          gdaStep_def]
        simp only [zero_div, zero_smul, sub_zero, add_zero]
        exact Prod.ext (hPw.eq_of_mem hu₀.1) (hPθ.eq_of_mem hu₀.2)
    rw [hstat t, sub_self, norm_zero]; positivity
  let d (k : ℕ) : ℝ := ‖WithLp.toLp 2 (u k) - WithLp.toLp 2 u₀‖
  have hPw_lip : ∀ x y, ‖Pw x - Pw y‖ ≤ ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hPw.lipschitzWith.dist_le_mul x y
  have hPθ_lip : ∀ x y, ‖Pθ x - Pθ y‖ ≤ ‖x - y‖ := fun x y ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hPθ.lipschitzWith.dist_le_mul x y
  have hrec (k : ℕ) :
      d (k + 1) ≤ (1 + (c₀ * ℓ) / ((k : ℝ) + 1)) * d k + (c₀ * L₀) / ((k : ℝ) + 1) := by
    have hmem := gdaDiminishingIter_mem hPw hPθ (empGradW gw S) (empGradθ gθ S) α₀ β₀ hu₀ k
    let uk := u k
    have hPw0 : Pw u₀.1 = u₀.1 := hPw.eq_of_mem hu₀.1
    have hPθ0 : Pθ u₀.2 = u₀.2 := hPθ.eq_of_mem hu₀.2
    have hP_le : d (k + 1) ≤
        ‖WithLp.toLp 2 (uk.1 - (α₀ / ((k : ℝ) + 1)) • empGradW gw S uk.1 uk.2,
            uk.2 + (β₀ / ((k : ℝ) + 1)) • empGradθ gθ S uk.1 uk.2) -
          WithLp.toLp 2 u₀‖ := by
      refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
      simp only [d, ← sq, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
        WithLp.toLp_fst, WithLp.toLp_snd]
      rw [show u (k + 1) = gdaStep Pw Pθ (empGradW gw S) (empGradθ gθ S)
          (α₀ / ((k : ℝ) + 1)) (β₀ / ((k : ℝ) + 1)) uk from rfl, gdaStep_fst, gdaStep_snd]
      nth_rw 1 [← hPw0]; nth_rw 1 [← hPθ0]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hPw_lip _ _) 2)
        (pow_le_pow_left₀ (norm_nonneg _) (hPθ_lip _ _) 2)
    let g := WithLp.toLp 2 (-((α₀ / ((k : ℝ) + 1)) • empGradW gw S uk.1 uk.2),
      (β₀ / ((k : ℝ) + 1)) • empGradθ gθ S uk.1 uk.2)
    have hsub : WithLp.toLp 2 (uk.1 - (α₀ / ((k : ℝ) + 1)) • empGradW gw S uk.1 uk.2,
          uk.2 + (β₀ / ((k : ℝ) + 1)) • empGradθ gθ S uk.1 uk.2) - WithLp.toLp 2 u₀ =
        (WithLp.toLp 2 uk - WithLp.toLp 2 u₀) + g := by
      apply WithLp.ofLp_injective; ext <;>
        simp only [g, WithLp.ofLp_add, WithLp.ofLp_sub, Prod.fst_add,
          Prod.snd_add, Prod.fst_sub, Prod.snd_sub] <;> abel
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hgk (i : Fin n) : ‖WithLp.toLp 2 (gw uk.1 uk.2 (S i), gθ uk.1 uk.2 (S i))‖ ≤
        ℓ * d k + L₀ := by
      have htri := norm_add_le
        (WithLp.toLp 2 (gw uk.1 uk.2 (S i) - gw u₀.1 u₀.2 (S i),
          gθ uk.1 uk.2 (S i) - gθ u₀.1 u₀.2 (S i)))
        (WithLp.toLp 2 (gw u₀.1 u₀.2 (S i), gθ u₀.1 u₀.2 (S i)))
      have hadd : WithLp.toLp 2 (gw uk.1 uk.2 (S i) - gw u₀.1 u₀.2 (S i),
            gθ uk.1 uk.2 (S i) - gθ u₀.1 u₀.2 (S i)) +
          WithLp.toLp 2 (gw u₀.1 u₀.2 (S i), gθ u₀.1 u₀.2 (S i)) =
          WithLp.toLp 2 (gw uk.1 uk.2 (S i), gθ uk.1 uk.2 (S i)) := by
        apply WithLp.ofLp_injective; ext <;> simp
      rw [hadd] at htri
      have h1 := hGradSmooth uk.1 hmem.1 u₀.1 hu₀.1 uk.2 hmem.2 u₀.2 hu₀.2 (S i)
      have h2 := hGrad0 (S i)
      linarith
    have hgEmp : ‖WithLp.toLp 2 (empGradW gw S uk.1 uk.2, empGradθ gθ S uk.1 uk.2)‖ ≤
        ℓ * d k + L₀ := by
      have heq : WithLp.toLp 2 (empGradW gw S uk.1 uk.2, empGradθ gθ S uk.1 uk.2) =
          (n : ℝ)⁻¹ • ∑ i : Fin n, WithLp.toLp 2 (gw uk.1 uk.2 (S i), gθ uk.1 uk.2 (S i)) := by
        apply WithLp.ofLp_injective; ext <;>
          simp [empGradW_apply, empGradθ_apply, WithLp.ofLp_sum, Prod.fst_sum, Prod.snd_sum,
            Finset.smul_sum]
      rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        hgk i)) (inv_nonneg.mpr hn_pos.le)).trans_eq (by
          simp [Finset.sum_const]; field_simp [hn_pos.ne'])
    have hg : ‖g‖ ≤ (c₀ / ((k : ℝ) + 1)) * (ℓ * d k + L₀) := by
      calc ‖g‖ = ‖WithLp.toLp 2 ((α₀ / ((k : ℝ) + 1)) • empGradW gw S uk.1 uk.2,
              (β₀ / ((k : ℝ) + 1)) • empGradθ gθ S uk.1 uk.2)‖ := norm_toLp2_neg_fst _ _
        _ ≤ (c₀ / ((k : ℝ) + 1)) *
              ‖WithLp.toLp 2 (empGradW gw S uk.1 uk.2, empGradθ gθ S uk.1 uk.2)‖ :=
            norm_toLp2_scale_pair_le (div_nonneg hα₀ (by positivity))
              (div_nonneg hβ₀ (by positivity))
              (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
              (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)) _ _
        _ ≤ (c₀ / ((k : ℝ) + 1)) * (ℓ * d k + L₀) :=
            mul_le_mul_of_nonneg_left hgEmp (div_nonneg hc₀ (by positivity))
    have htri := hP_le.trans (hsub ▸ norm_add_le _ _)
    linarith [show (c₀ / ((k : ℝ) + 1)) * (ℓ * d k + L₀) =
      (c₀ * ℓ) / ((k : ℝ) + 1) * d k + (c₀ * L₀) / ((k : ℝ) + 1) by ring]
  have hgr := discrete_gronwall_harmonic (mul_pos hc_pos hℓ) (mul_nonneg hc₀ hL₀) (by simp [d, u])
    hrec ht_pos
  have hdiv : c₀ * L₀ / (c₀ * ℓ) = L₀ / ℓ := by field_simp [hc_pos.ne', hℓ.ne']
  rw [hdiv] at hgr
  have hrpow : (t : ℝ) ^ (c₀ * ℓ) ≤ (T : ℝ) ^ (c₀ * ℓ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg t) (Nat.cast_le.mpr ht) (mul_nonneg hc₀ hℓ.le)
  have hdt : d t ≤ Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) * L₀ / ℓ := by
    have h1 : (Real.exp (c₀ * ℓ) * (t : ℝ) ^ (c₀ * ℓ) - 1) * (L₀ / ℓ) ≤
        Real.exp (c₀ * ℓ) * (t : ℝ) ^ (c₀ * ℓ) * (L₀ / ℓ) :=
      mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (div_nonneg hL₀ hℓ.le)
    have h2 : Real.exp (c₀ * ℓ) * (t : ℝ) ^ (c₀ * ℓ) * (L₀ / ℓ) ≤
        Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) * (L₀ / ℓ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le)
        (div_nonneg hL₀ hℓ.le)
    linarith [show Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) * (L₀ / ℓ) =
      Real.exp (c₀ * ℓ) * (T : ℝ) ^ (c₀ * ℓ) * L₀ / ℓ by ring]
  exact ((WithLp.norm_snd_le Hw (WithLp.toLp 2 (u t) - WithLp.toLp 2 u₀)).trans hdt)

end LemmaBounded

section BoundedSharpness

/-- **Errata witness for `Lemma \ref{gda_bounded}` (`T = 1`)** (`Comparison_GDA_GDMax.tex:93`):
even for `f(w, θ; z) = θ` starting from `u₀ = (0, 0)` with `c₀ = 2, ℓ = 1, L₀ = 1`,
`‖θ¹‖ = 2 > 1 = T^(c₀ ℓ) L₀ / ℓ`. -/
theorem not_gda_bounded_without_exp_T1 : ∃ (f : ℝ → ℝ → Unit → ℝ) (gw gθ : ℝ → ℝ → Unit → ℝ)
    (W Θ : Set ℝ) (Pw Pθ : ℝ → ℝ) (α₀ β₀ ℓ L₀ : ℝ) (u₀ : ℝ × ℝ),
    TauCeti.IsConvexProj W Pw ∧ TauCeti.IsConvexProj Θ Pθ ∧ u₀ = (0, 0) ∧ u₀.1 ∈ W ∧ u₀.2 ∈ Θ ∧
    0 ≤ α₀ ∧ 0 ≤ β₀ ∧ 0 < ℓ ∧ 0 ≤ L₀ ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Unit,
      HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w ∧
      HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Unit,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖) ∧
    (∀ z : Unit, ‖WithLp.toLp 2 (gw u₀.1 u₀.2 z, gθ u₀.1 u₀.2 z)‖ ≤ L₀) ∧
    let c₀ := max α₀ β₀
    let u := gdaDiminishingIter Pw Pθ (empGradW gw (fun _ : Fin 1 ↦ ()))
      (empGradθ gθ (fun _ : Fin 1 ↦ ())) α₀ β₀ u₀
    (1 : ℝ) ^ (c₀ * ℓ) * L₀ / ℓ < ‖(u 1).2‖ := by
  refine ⟨fun _ θ _ ↦ θ, fun _ _ _ ↦ 0, fun _ _ _ ↦ 1, Set.univ, Set.univ, id, id, 2, 2, 1, 1,
    (0, 0), isConvexProj_univ, isConvexProj_univ, rfl, trivial, trivial, by norm_num, by norm_num,
    by norm_num, by norm_num, fun w _ θ _ _ ↦ ⟨?_, ?_⟩, fun _ _ _ _ _ _ _ _ _ ↦ ?_,
    fun _ ↦ by refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_; simp, ?_⟩
  · exact (hasFDerivAt_const θ w).congr_fderiv
      (ContinuousLinearMap.ext fun (x : ℝ) ↦ by simp)
  · exact (hasFDerivAt_id θ).congr_fderiv
      (ContinuousLinearMap.ext fun (x : ℝ) ↦ by simp [innerSL_apply_apply])
  · have hzero : ‖WithLp.toLp 2 ((0 : ℝ), (0 : ℝ))‖ = 0 := by simp
    simp only [sub_self, hzero]; positivity
  · dsimp only
    have hu1 : (gdaDiminishingIter id id (empGradW (fun (_ _ : ℝ) (_ : Unit) ↦ (0 : ℝ))
          (fun _ : Fin 1 ↦ ())) (empGradθ (fun (_ _ : ℝ) (_ : Unit) ↦ (1 : ℝ))
          (fun _ : Fin 1 ↦ ())) 2 2 (0, 0) 1).2 = 2 := by
      simp [gdaDiminishingIter_succ, gdaStep_snd, empGradθ_apply]
    rw [hu1]; norm_num

/-- **Errata witness for `Lemma \ref{gda_bounded}` (`T = 100`)** (`Comparison_GDA_GDMax.tex:93`):
even for small `c₀ * ℓ = 1 / 2` (`c₀ = 1/2, ℓ = 1`) starting from `u₀ = (0, 0)`, after `T = 100`
steps of diminishing GDA on `f(w, θ; z) = θ² / 2 + θ`, `‖θ^{100}‖ > 10 = 100^(1/2) * L₀ / ℓ`. -/
theorem not_gda_bounded_without_exp_T100 : ∃ (f : ℝ → ℝ → Unit → ℝ) (gw gθ : ℝ → ℝ → Unit → ℝ)
    (W Θ : Set ℝ) (Pw Pθ : ℝ → ℝ) (α₀ β₀ ℓ L₀ : ℝ) (u₀ : ℝ × ℝ),
    TauCeti.IsConvexProj W Pw ∧ TauCeti.IsConvexProj Θ Pθ ∧ u₀ = (0, 0) ∧ u₀.1 ∈ W ∧ u₀.2 ∈ Θ ∧
    0 ≤ α₀ ∧ 0 ≤ β₀ ∧ 0 < ℓ ∧ 0 ≤ L₀ ∧
    (∀ w ∈ W, ∀ θ ∈ Θ, ∀ z : Unit,
      HasFDerivAt (fun w' ↦ f w' θ z) (innerSL ℝ (gw w θ z)) w ∧
      HasFDerivAt (fun θ' ↦ f w θ' z) (innerSL ℝ (gθ w θ z)) θ) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Unit,
      ‖WithLp.toLp 2 (gw w₁ θ₁ z - gw w₂ θ₂ z, gθ w₁ θ₁ z - gθ w₂ θ₂ z)‖ ≤
        ℓ * ‖WithLp.toLp 2 (w₁, θ₁) - WithLp.toLp 2 (w₂, θ₂)‖) ∧
    (∀ z : Unit, ‖WithLp.toLp 2 (gw u₀.1 u₀.2 z, gθ u₀.1 u₀.2 z)‖ ≤ L₀) ∧
    let c₀ := max α₀ β₀
    let u := gdaDiminishingIter Pw Pθ (empGradW gw (fun _ : Fin 1 ↦ ()))
      (empGradθ gθ (fun _ : Fin 1 ↦ ())) α₀ β₀ u₀
    (100 : ℝ) ^ (c₀ * ℓ) * L₀ / ℓ < ‖(u 100).2‖ := by
  let f : ℝ → ℝ → Unit → ℝ := fun _ θ _ ↦ θ ^ 2 / 2 + θ
  let gw : ℝ → ℝ → Unit → ℝ := fun _ _ _ ↦ 0
  let gθ : ℝ → ℝ → Unit → ℝ := fun _ θ _ ↦ θ + 1
  refine ⟨f, gw, gθ, Set.univ, Set.univ, id, id, 1 / 2, 1 / 2, 1, 1, (0, 0),
    isConvexProj_univ, isConvexProj_univ, rfl, trivial, trivial, by norm_num, by norm_num,
    by norm_num, by norm_num, fun w _ θ _ _ ↦ ⟨?_, ?_⟩, fun w₁ _ w₂ _ θ₁ _ θ₂ _ _ ↦ ?_,
    fun _ ↦ by refine nonneg_le_nonneg_of_sq_le_sq zero_le_one ?_; simp [gw, gθ], ?_⟩
  · exact (hasFDerivAt_const (θ ^ 2 / 2 + θ) w).congr_fderiv
      (ContinuousLinearMap.ext fun (x : ℝ) ↦ by simp [gw])
  · have hadd := (((hasFDerivAt_id (𝕜 := ℝ) θ).mul (hasFDerivAt_id (𝕜 := ℝ) θ)).mul_const
      (2 : ℝ)⁻¹).add (hasFDerivAt_id (𝕜 := ℝ) θ)
    exact (hadd.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [f]; ring)).congr_fderiv
      (ContinuousLinearMap.ext fun (x : ℝ) ↦ by simp [gθ, innerSL_apply_apply]; ring)
  · refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    simp only [← sq, one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst,
      WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, gw, gθ, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have hsub : ‖(θ₁ + 1) - (θ₂ + 1)‖ = ‖θ₁ - θ₂‖ := by
      simp [show θ₁ + 1 - (θ₂ + 1) = θ₁ - θ₂ by ring]
    rw [hsub]; nlinarith [sq_nonneg ‖w₁ - w₂‖]
  · dsimp only
    let u := gdaDiminishingIter id id (empGradW gw (fun _ : Fin 1 ↦ ()))
      (empGradθ gθ (fun _ : Fin 1 ↦ ())) (1 / 2) (1 / 2) (0, 0)
    have hu_prod (t : ℕ) : (u t).2 + 1 = ∏ k ∈ Finset.range t, (1 + 1 / (2 * ((k : ℝ) + 1))) := by
      induction t with
      | zero => simp [u]
      | succ t ih =>
        have hs : (u (t + 1)).2 =
            (u t).2 + ((1 / 2 : ℝ) / ((t : ℝ) + 1)) * ((u t).2 + 1) := by
          simp [u, gdaDiminishingIter_succ, gdaStep_snd, empGradθ_apply, gθ]
        have hk : ((t : ℝ) + 1) ≠ 0 := by positivity
        rw [Finset.prod_range_succ, ← ih, hs]; field_simp [hk]; ring
    have hsplit : ∏ k ∈ Finset.range 100, (1 + 1 / (2 * ((k : ℝ) + 1))) =
        (∏ k ∈ Finset.range 4, (1 + 1 / (2 * ((k : ℝ) + 1)))) *
          ∏ k ∈ Finset.Ico (4 : ℕ) 100, (1 + 1 / (2 * ((k : ℝ) + 1))) := by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
      exact (Finset.prod_Ico_consecutive (fun k : ℕ ↦ 1 + 1 / (2 * ((k : ℝ) + 1)))
        (by norm_num : 0 ≤ 4) (by norm_num : 4 ≤ 100)).symm
    have hsq_step (k : ℕ) :
        ((k : ℝ) + 2) / ((k : ℝ) + 1) ≤ (1 + 1 / (2 * ((k : ℝ) + 1))) ^ 2 := by
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [one_add_div (by positivity : 2 * ((k : ℝ) + 1) ≠ 0), div_pow,
        div_le_div_iff₀ hk (by positivity)]
      nlinarith
    have htele_ind (m : ℕ) :
        ∏ k ∈ Finset.Ico 4 (4 + m), (((k : ℝ) + 2) / ((k : ℝ) + 1)) = ((m : ℝ) + 5) / 5 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.add_succ, Finset.prod_Ico_succ_top (by omega), ih]
        push_cast; have : (4 + (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp [this]; ring
    have htail : (101 : ℝ) / 5 ≤
        (∏ k ∈ Finset.Ico (4 : ℕ) 100, (1 + 1 / (2 * ((k : ℝ) + 1)))) ^ 2 := by
      rw [← Finset.prod_pow]
      have htele : ∏ k ∈ Finset.Ico (4 : ℕ) 100, (((k : ℝ) + 2) / ((k : ℝ) + 1)) =
          (101 : ℝ) / 5 := by
        simpa [show (4 : ℕ) + 96 = 100 by norm_num] using
          (htele_ind 96).trans (by norm_num : ((96 : ℝ) + 5) / 5 = 101 / 5)
      rw [← htele]
      exact Finset.prod_le_prod₀ (fun k _ ↦ by positivity) (fun k _ ↦ hsq_step k)
    have h4 : ∏ k ∈ Finset.range 4, (1 + 1 / (2 * ((k : ℝ) + 1))) = 315 / 128 := by
      simp [Finset.prod_range_succ]; norm_num
    have h11 : (11 : ℝ) < ∏ k ∈ Finset.range 100, (1 + 1 / (2 * ((k : ℝ) + 1))) := by
      have hpos : 0 ≤ ∏ k ∈ Finset.range 100, (1 + 1 / (2 * ((k : ℝ) + 1))) :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      refine lt_of_pow_lt_pow_left₀ 2 hpos ?_
      rw [hsplit, h4, mul_pow]
      nlinarith [show (11 : ℝ) ^ 2 < (315 / 128 : ℝ) ^ 2 * (101 / 5) by norm_num]
    have hθ_gt : (10 : ℝ) < (u 100).2 := by linarith [hu_prod 100]
    calc (100 : ℝ) ^ (max (1 / 2 : ℝ) (1 / 2) * 1) * 1 / 1 = 10 := by
          rw [show max (1 / 2 : ℝ) (1 / 2) * 1 = 1 / 2 by norm_num, mul_one, div_one,
            ← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < ‖(u 100).2‖ := by rw [Real.norm_eq_abs]; exact hθ_gt.trans_le (le_abs_self _)

end BoundedSharpness

end GDABounded

end Papers.arxiv_2206_04502

end
