module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jader E. Brasil, Elismar R. Oliveira,
   Rafael Rigão Souza, "Thermodynamic formalism for general iterated function systems with
   measures", arXiv:2211.04919, https://arxiv.org/abs/2211.04919. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Title: "Thermodynamic formalism for general iterated function systems with measures",
arXiv:2211.04919 (arXiv:2211.04919v1), https://arxiv.org/abs/2211.04919.
Copyright © 2022 Jader E. Brasil, Elismar R. Oliveira, Rafael Rigão Souza.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties; see Section 5 (Disclaimer of Warranties and Limitation of
Liability) of CC BY 4.0. This Lean 4 module is an AI-generated formalization adapted from
the source preprint. No endorsement by the original authors is implied.
-/

public import Mathlib.Topology.ContinuousMap.Ordered
public import Papers.arxiv_2211_04919.IFSm

/-!
# Transfer Operators for Iterated Function Systems with Measures

Formalization of Definition 2.1 and positive-operator norm properties from Section 2 of Jader E.
Brasil, Elismar R. Oliveira, and Rafael Rigão Souza, *Thermodynamic
formalism for general iterated function systems with measures* (`arXiv:2211.04919v1`,
https://arxiv.org/abs/2211.04919).

## Main declarations

- `norm_eq_norm_one_of_nonneg`: operator norm identity $\|T\| = \|T(1)\|_\infty$ for positive
  operators on $C(X, \mathbb{R})$.
- `ifsTransferOp`, `ifsTransferOp_nonneg`, `ifsTransferOp_mono`, `ifsTransferOp_pos`,
  `ifsTransferOp_pow_pos`, `norm_ifsTransferOp`, `norm_ifsTransferOp_pow`: the bounded linear
  transfer operator $B_q : C(X, \mathbb{R}) \to_L C(X, \mathbb{R})$.
- `ifsConstTransferOp`: the constant-measure specialization $B_\mu$.

## Source correspondence

- `arXiv:2211.04919v1`, Section 2, Definition 2.1:
  `ifsTransferOp`, `ifsConstTransferOp`, `norm_eq_norm_one_of_nonneg`, `norm_ifsTransferOp`,
  `norm_ifsTransferOp_pow`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2211_04919

/-! ### 4. Transfer Operator $B_q$, Positive-Operator Norm, and Constant-Measure $B_\mu$ -/

section PositiveOperatorNorm

/-- For any positive continuous linear operator $T : C(X, \mathbb{R}) \to_L C(X, \mathbb{R})$ on a
compact space $X$, its operator norm equals $\|T(1)\|_\infty$. -/
theorem norm_eq_norm_one_of_nonneg {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : C(X, ℝ) →L[ℝ] C(X, ℝ)) (hpos : ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ T f) :
    ‖T‖ = ‖T 1‖ := by
  refine le_antisymm ?_ ?_
  · refine T.opNorm_le_bound (norm_nonneg (T 1)) fun f ↦ ?_
    have hlow : 0 ≤ f + ‖f‖ • (1 : C(X, ℝ)) := ContinuousMap.le_def.mpr fun x ↦ by
      have hx : -‖f‖ ≤ f x := neg_le_of_abs_le (ContinuousMap.norm_coe_le_norm f x)
      simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      linarith
    have hupp : 0 ≤ ‖f‖ • (1 : C(X, ℝ)) - f := ContinuousMap.le_def.mpr fun x ↦ by
      have hx : f x ≤ ‖f‖ := le_of_abs_le (ContinuousMap.norm_coe_le_norm f x)
      simp only [ContinuousMap.zero_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      linarith
    have hTlow := hpos _ hlow
    have hTupp := hpos _ hupp
    rw [map_add, map_smul] at hTlow
    rw [map_sub, map_smul] at hTupp
    refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg (T 1)) (norm_nonneg f))).mpr fun x ↦ ?_
    have h1 : -(‖f‖ * (T 1) x) ≤ (T f) x := by
      have h1' := ContinuousMap.le_def.mp hTlow x
      simp only [ContinuousMap.zero_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul] at h1'
      linarith
    have h2 : (T f) x ≤ ‖f‖ * (T 1) x := by
      have h2' := ContinuousMap.le_def.mp hTupp x
      simp only [ContinuousMap.zero_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        smul_eq_mul] at h2'
      linarith
    have hbd : ‖f‖ * (T 1) x ≤ ‖f‖ * |(T 1) x| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) (norm_nonneg f)
    have habs : |(T f) x| ≤ ‖f‖ * |(T 1) x| :=
      abs_le.mpr ⟨(neg_le_neg hbd).trans h1, h2.trans hbd⟩
    exact habs.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm (T 1) x) (norm_nonneg f))
  · by_cases hX : Nonempty X
    · simpa [norm_one] using T.le_opNorm (1 : C(X, ℝ))
    · have : IsEmpty X := not_nonempty_iff.mp hX
      have hT1 : T 1 = 0 := Subsingleton.elim _ _
      simp [hT1]

end PositiveOperatorNorm

section TransferOperator

variable {Θ X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
  [MetricSpace Θ] [CompactSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]

omit [CompactSpace X] in
private lemma integrable_comp_ifs {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (f : C(X, ℝ)) (x : X) :
    Integrable (fun θ ↦ f (τ θ x)) (q x) := by
  have := hR.isFiniteMeasure x
  let g : Θ →ᵇ ℝ := ContinuousMap.equivBoundedOfCompact Θ ℝ
    ⟨fun θ ↦ f (τ θ x), f.continuous.comp (hR.isContinuousIFS.continuous_eval x)⟩
  exact g.integrable (q x)

private lemma continuous_ifsTransferFun {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (f : C(X, ℝ)) :
    Continuous (fun x : X ↦ ∫ θ, f (τ θ x) ∂q x) := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  have huc : UniformContinuous (fun p : Θ × X ↦ f (τ p.1 p.2)) :=
    CompactSpace.uniformContinuous_of_continuous
      (f.continuous.comp hR.isContinuousIFS.continuous_uncurry)
  have hsup : 0 < supMass q := hR.supMass_pos
  have hη : 0 < (ε / 2) / supMass q := div_pos (half_pos hε) hsup
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp huc ((ε / 2) / supMass q) hη
  let g₀ : C(Θ, ℝ) :=
    ⟨fun θ ↦ f (τ θ x₀), f.continuous.comp (hR.isContinuousIFS.continuous_eval x₀)⟩
  have hg₀_cont : ContinuousAt (fun x : X ↦ ∫ θ, g₀ θ ∂q x) x₀ :=
    (hR.continuous_integral_continuousMap g₀).continuousAt
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hg₀_cont (ε / 2) (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx ↦ ?_⟩
  have hx₁ : dist x x₀ < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : dist x x₀ < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hfin : IsFiniteMeasure (q x) := hR.isFiniteMeasure x
  have hint_x := integrable_comp_ifs hR f x
  have hint_x₀_qx : Integrable (fun θ ↦ f (τ θ x₀)) (q x) :=
    (ContinuousMap.equivBoundedOfCompact Θ ℝ g₀).integrable (q x)
  have hdiff_le : ∀ θ : Θ, ‖f (τ θ x) - f (τ θ x₀)‖ ≤ (ε / 2) / supMass q := fun θ ↦ by
    have hd : dist (θ, x) (θ, x₀) < δ₁ := by
      simpa [Prod.dist_eq] using hx₁
    rw [Real.norm_eq_abs, ← Real.dist_eq]
    exact (hδ₁ hd).le
  have hterm1 : ‖(∫ θ, f (τ θ x) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x‖ ≤ ε / 2 := by
    rw [← integral_sub hint_x hint_x₀_qx]
    calc
      ‖∫ θ, (f (τ θ x) - f (τ θ x₀)) ∂q x‖
        ≤ ∫ θ, ‖f (τ θ x) - f (τ θ x₀)‖ ∂q x := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((ε / 2) / supMass q) ∂q x :=
          integral_mono (hint_x.sub hint_x₀_qx).norm (integrable_const _) hdiff_le
      _ = (q x).real Set.univ * ((ε / 2) / supMass q) := by
          rw [integral_const, smul_eq_mul]
      _ ≤ supMass q * ((ε / 2) / supMass q) :=
          mul_le_mul_of_nonneg_right (hR.mass_le_supMass x) hη.le
      _ = ε / 2 := mul_div_cancel₀ (ε / 2) hsup.ne'
  have hterm2 : ‖(∫ θ, f (τ θ x₀) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x₀‖ < ε / 2 := by
    simpa [Real.dist_eq, g₀] using hδ₂ hx₂
  rw [Real.dist_eq, ← Real.norm_eq_abs]
  calc
    ‖(∫ θ, f (τ θ x) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x₀‖
      = ‖((∫ θ, f (τ θ x) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x) +
          ((∫ θ, f (τ θ x₀) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x₀)‖ := by ring_nf
    _ ≤ ‖(∫ θ, f (τ θ x) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x‖ +
          ‖(∫ θ, f (τ θ x₀) ∂q x) - ∫ θ, f (τ θ x₀) ∂q x₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
    _ = ε := add_halves ε

/-- The bounded linear transfer operator $B_q : C(X, \mathbb{R}) \to_L C(X, \mathbb{R})$ associated
to an `IFSm` $(\tau, q)$, acting by $(B_q f)(x) = \int_\Theta f(\tau_\theta(x)) \, dq_x(\theta)$. -/
noncomputable def ifsTransferOp {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun x ↦ ∫ θ, f (τ θ x) ∂q x, continuous_ifsTransferFun hR f⟩
      map_add' := fun f g ↦ by
        ext x
        exact integral_add (integrable_comp_ifs hR f x) (integrable_comp_ifs hR g x)
      map_smul' := fun c f ↦ by
        ext x
        simpa [ContinuousMap.smul_apply, smul_eq_mul] using
          integral_const_mul c (fun θ ↦ f (τ θ x)) }
    (supMass q)
    (fun f ↦ by
      refine (ContinuousMap.norm_le _ (mul_nonneg hR.supMass_nonneg (norm_nonneg f))).mpr fun x ↦ ?_
      have hfin : IsFiniteMeasure (q x) := hR.isFiniteMeasure x
      calc
        ‖∫ θ, f (τ θ x) ∂q x‖
          ≤ ∫ θ, ‖f (τ θ x)‖ ∂q x := norm_integral_le_integral_norm _
        _ ≤ ∫ _, ‖f‖ ∂q x := integral_mono (integrable_comp_ifs hR f x).norm
            (integrable_const _) fun θ ↦ ContinuousMap.norm_coe_le_norm f (τ θ x)
        _ = (q x).real Set.univ * ‖f‖ := by rw [integral_const, smul_eq_mul]
        _ ≤ supMass q * ‖f‖ :=
            mul_le_mul_of_nonneg_right (hR.mass_le_supMass x) (norm_nonneg f))

@[simp, grind =]
theorem ifsTransferOp_apply {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (f : C(X, ℝ)) (x : X) :
    ifsTransferOp hR f x = ∫ θ, f (τ θ x) ∂q x := by
  simp [ifsTransferOp]

/-- Positivity of the transfer operator: if $0 \le f$, then $0 \le B_q f$. -/
theorem ifsTransferOp_nonneg {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    0 ≤ ifsTransferOp hR f := by
  rw [ContinuousMap.le_def] at hf ⊢
  intro x
  rw [ContinuousMap.zero_apply, ifsTransferOp_apply]
  exact integral_nonneg fun θ ↦ hf (τ θ x)

/-- Monotonicity of the transfer operator: $f \le g$ implies $B_q f \le B_q g$. -/
theorem ifsTransferOp_mono {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {f g : C(X, ℝ)} (hfg : f ≤ g) :
    ifsTransferOp hR f ≤ ifsTransferOp hR g := by
  rw [ContinuousMap.le_def] at hfg ⊢
  intro x
  rw [ifsTransferOp_apply, ifsTransferOp_apply]
  exact integral_mono (integrable_comp_ifs hR f x) (integrable_comp_ifs hR g x)
    fun θ ↦ hfg (τ θ x)

/-- Positivity of every iterate $B_q^N$ of the transfer operator. -/
theorem ifsTransferOp_pow_nonneg {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    0 ≤ (ifsTransferOp hR ^ N) f := by
  induction N with
  | zero => simpa using hf
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ifsTransferOp_nonneg hR ih

/-- Monotonicity of every iterate $B_q^N$ of the transfer operator. -/
theorem ifsTransferOp_pow_mono {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) {f g : C(X, ℝ)} (hfg : f ≤ g) :
    (ifsTransferOp hR ^ N) f ≤ (ifsTransferOp hR ^ N) g := by
  induction N with
  | zero => simpa using hfg
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact ifsTransferOp_mono hR ih

/-- Evaluation of $B_q$ at a constant continuous function $c$ equals $q_x(\Theta) \cdot c$. -/
theorem ifsTransferOp_const_apply {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (c : ℝ) (x : X) :
    ifsTransferOp hR (ContinuousMap.const X c) x = (q x).real Set.univ * c := by
  rw [ifsTransferOp_apply]
  simp [smul_eq_mul]

/-- Evaluation of $B_q$ at $1 \in C(X, \mathbb{R})$ gives $(B_q 1)(x) = q_x(\Theta)$. -/
theorem ifsTransferOp_one_apply {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (x : X) :
    ifsTransferOp hR 1 x = (q x).real Set.univ := by
  rw [ifsTransferOp_apply]
  simp

/-- Pointwise lower bound on $(B_q f)(x)$ when $f$ is bounded below by $c \in \mathbb{R}$. -/
theorem mul_le_ifsTransferOp_apply {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {f : C(X, ℝ)} {c : ℝ} (hc : ∀ y : X, c ≤ f y) (x : X) :
    (q x).real Set.univ * c ≤ ifsTransferOp hR f x := by
  rw [← ifsTransferOp_const_apply hR c x]
  exact ContinuousMap.le_def.mp (ifsTransferOp_mono hR (ContinuousMap.le_def.mpr fun y ↦ hc y)) x

/-- Strict positivity preservation: if $f(x) > 0$ for all $x \in X$, then $(B_q f)(x) > 0$ for all
$x \in X$. -/
theorem ifsTransferOp_pos {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) {f : C(X, ℝ)} (hf : ∀ x : X, 0 < f x) (x : X) :
    0 < ifsTransferOp hR f x := by
  obtain ⟨x_min, -, hx_min⟩ :=
    isCompact_univ.exists_isMinOn hR.univ_nonempty f.continuous.continuousOn
  have hm_pos : 0 < f x_min := hf x_min
  have hle : ∀ y : X, f x_min ≤ f y := fun y ↦ hx_min (Set.mem_univ y)
  exact (mul_pos (hR.mass_pos x) hm_pos).trans_le (mul_le_ifsTransferOp_apply hR hle x)

/-- Every iterate $B_q^N$ preserves strict positivity on $C(X, \mathbb{R})$. -/
theorem ifsTransferOp_pow_pos {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) {f : C(X, ℝ)} (hf : ∀ x : X, 0 < f x) (x : X) :
    0 < ((ifsTransferOp hR ^ N) f) x := by
  induction N generalizing x with
  | zero => simpa using hf x
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact ifsTransferOp_pos hR ih x

/-- For a normalized `IFSm`, the transfer operator fixes the constant function $1$. -/
@[grind =]
theorem ifsTransferOp_one_of_normalized {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsNormalizedMeasuredIFS τ q) :
    ifsTransferOp hR.isMeasuredIFS 1 = 1 := by
  ext x
  rw [ifsTransferOp_one_apply, hR.mass_eq_one]
  rfl

/-- For a normalized `IFSm`, every iterate $B_q^N$ fixes the constant function $1$. -/
@[grind =]
theorem ifsTransferOp_pow_one_of_normalized {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsNormalizedMeasuredIFS τ q) (N : ℕ) :
    (ifsTransferOp hR.isMeasuredIFS ^ N) 1 = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, ifsTransferOp_one_of_normalized hR]

/-- The operator norm of the transfer operator $B_q$ equals $\sup_{x \in X} q_x(\Theta)$. -/
theorem norm_ifsTransferOp {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) :
    ‖ifsTransferOp hR‖ = supMass q := by
  rw [norm_eq_norm_one_of_nonneg (ifsTransferOp hR) (fun _ hf ↦ ifsTransferOp_nonneg hR hf)]
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ hR.supMass_nonneg).mpr fun x ↦ ?_
    rw [ifsTransferOp_one_apply, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact hR.mass_le_supMass x
  · rw [supMass_def]
    refine csSup_le (hR.univ_nonempty.image _) ?_
    rintro _ ⟨x, -, rfl⟩
    calc
      (q x).real Set.univ = ‖ifsTransferOp hR 1 x‖ := by
        rw [ifsTransferOp_one_apply, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      _ ≤ ‖ifsTransferOp hR 1‖ := ContinuousMap.norm_coe_le_norm _ x

/-- For a normalized `IFSm`, $\|B_q\| = 1$. -/
@[grind =]
theorem norm_ifsTransferOp_of_normalized {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsNormalizedMeasuredIFS τ q) :
    ‖ifsTransferOp hR.isMeasuredIFS‖ = 1 := by
  rw [norm_ifsTransferOp, hR.supMass_eq_one]

/-- Operator norm identity for iterates of $B_q$: $\|B_q^N\| = \|B_q^N(1)\|_\infty$. -/
theorem norm_ifsTransferOp_pow {τ : Θ → X → X} {q : X → Measure Θ}
    (hR : IsMeasuredIFS τ q) (N : ℕ) :
    ‖ifsTransferOp hR ^ N‖ = ‖(ifsTransferOp hR ^ N) 1‖ :=
  norm_eq_norm_one_of_nonneg (ifsTransferOp hR ^ N)
    (fun f hf ↦ ifsTransferOp_pow_nonneg hR N (f := f) hf)

/-- Constant-measure transfer operator $B_\mu : C(X, \mathbb{R}) \to_L C(X, \mathbb{R})$ associated
to a continuous IFS $\tau$ and an *a priori* Borel probability measure $\mu$ on $\Theta$. -/
noncomputable def ifsConstTransferOp [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  ifsTransferOp (isNormalizedMeasuredIFS_const hτ μ).isMeasuredIFS

theorem ifsConstTransferOp_def [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) :
    ifsConstTransferOp hτ μ = ifsTransferOp (isNormalizedMeasuredIFS_const hτ μ).isMeasuredIFS := by
  rfl

@[simp, grind =]
theorem ifsConstTransferOp_apply [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) (f : C(X, ℝ)) (x : X) :
    ifsConstTransferOp hτ μ f x = ∫ θ, f (τ θ x) ∂(μ : Measure Θ) := by
  rw [ifsConstTransferOp_def, ifsTransferOp_apply]

@[simp, grind =]
theorem ifsConstTransferOp_one [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) :
    ifsConstTransferOp hτ μ 1 = 1 :=
  ifsTransferOp_one_of_normalized (isNormalizedMeasuredIFS_const hτ μ)

/-- Positivity of $B_\mu$: $0 \le f \implies 0 \le B_\mu f$. -/
theorem ifsConstTransferOp_nonneg [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {f : C(X, ℝ)} (hf : 0 ≤ f) :
    0 ≤ ifsConstTransferOp hτ μ f :=
  ifsTransferOp_nonneg _ hf

/-- Monotonicity of $B_\mu$: $f \le g \implies B_\mu f \le B_\mu g$. -/
theorem ifsConstTransferOp_mono [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {f g : C(X, ℝ)} (hfg : f ≤ g) :
    ifsConstTransferOp hτ μ f ≤ ifsConstTransferOp hτ μ g :=
  ifsTransferOp_mono _ hfg

/-- Strict positivity preservation of $B_\mu$: if $f > 0$ everywhere on $X$, then $B_\mu f > 0$
everywhere on $X$. -/
theorem ifsConstTransferOp_pos [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) {f : C(X, ℝ)}
    (hf : ∀ x : X, 0 < f x) (x : X) :
    0 < ifsConstTransferOp hτ μ f x :=
  ifsTransferOp_pos _ hf x

/-- The operator norm of $B_\mu$ equals $1$. -/
@[simp, grind =]
theorem norm_ifsConstTransferOp [Nonempty X] {τ : Θ → X → X}
    (hτ : IsContinuousIFS τ) (μ : ProbabilityMeasure Θ) :
    ‖ifsConstTransferOp hτ μ‖ = 1 :=
  norm_ifsTransferOp_of_normalized (isNormalizedMeasuredIFS_const hτ μ)

end TransferOperator

end Papers.arxiv_2211_04919
