module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal and Constantin P. Niculescu,
   "Korovkin type theorems for weakly nonlinear and monotone operators", arXiv:2206.14102 (v1),
   https://arxiv.org/abs/2206.14102. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2206_14102.AlmostEverywhereKorovkin

/-!
# Pointwise, Uniform-on-Compacts, and Functional Korovkin Theorems

Formalization of Remarks `\label{rem0}` and `\label{rem1}` and Theorem `\label{thmAltomare}` of
Sorin G. Gal and Constantin P. Niculescu, *Korovkin type theorems for weakly nonlinear and monotone
operators* (`arXiv:2206.14102v1`).

## Main declarations

- **Non-necessity example (Section 3, Remark `\label{rem0}`)**:
  `unitIntervalBox`, `quadPerturbOp`, `tendstoUniformly_quadPerturbOp`,
  `tendsto_ae_quadPerturbOp`, `not_isSublinearOperator_quadPerturbOp`,
  `not_monotone_quadPerturbOp`, `not_isTranslatable_quadPerturbOp`.
- **Pointwise and uniform-on-compacts variants on `C_b(X)` (Section 3, Remark `\label{rem1}`)**:
  `boundedContinuousSublattice`, `tendsto_pointwise_cb_of_isSublinear_of_monotone`,
  `tendsto_pointwise_cb_of_isWeaklyNonlinear_of_monotone`,
  `tendstoUniformlyOn_isCompact_cb_of_isSublinear_of_monotone`,
  `tendstoUniformlyOn_isCompact_cb_of_isWeaklyNonlinear_of_monotone`.
- **Altomare's functional Korovkin theorem (Section 3, Theorem `\label{thmAltomare}`)**:
  `tendsto_functional_of_isSublinear_of_monotone`,
  `tendsto_functional_of_isWeaklyNonlinear_of_monotone`.

## Source correspondence

- `main.tex` (`arXiv:2206.14102v1`), Section 3 (lines 566–631):
  Remark `\label{rem0}`, Remark `\label{rem1}`, and Theorem `\label{thmAltomare}`.

## Formalization Notes

- In Theorem `\label{thmAltomare}` (lines 614–627), the equations contain spurious spatial
  evaluation notation `(x)` / `for x ∈ X` on scalar functionals `T_n : E → ℝ`, and `f ∈ E` is
  implicit in `T_n(f)`; formalized cleanly on `T_n : E → ℝ` and `f : E`.
-/

@[expose] public section

open BanachLattice
open Filter MeasureTheory Set Topology Metric
open scoped BoundedContinuousFunction ENNReal NNReal

namespace Papers.arxiv_2206_14102

/-! ### 1. Section 3 — Non-Necessity Example (Remark `\label{rem0}`) -/

section RemarkZero

/-- The one-dimensional unit interval box `[0, 1]` in `Fin 1 → ℝ`. -/
def unitIntervalBox : BoxIntegral.Box (Fin 1) :=
  TauCeti.BoxIntegral.intervalBox 0 1 zero_lt_one

/-- The quadratic perturbation operator `S_n(f)(x) = f(x) + f(x)^2 / n` on `ℛ([0, 1])`. -/
noncomputable def quadPerturbOp (n : ℕ)
    (f : BoxIntegral.euclidRiemannSublattice unitIntervalBox) :
    BoxIntegral.euclidRiemannSublattice unitIntervalBox :=
  ⟨fun x ↦ f.1 x + (f.1 x) ^ 2 / (n : ℝ), by
    rw [BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous]
    obtain ⟨⟨M, hM⟩, hcont⟩ :=
      BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp f.2
    have hM0 : 0 ≤ max M 0 := le_max_right M 0
    refine ⟨⟨max M 0 + (max M 0) ^ 2 / max (n : ℝ) 1, fun x ↦ ?_⟩, ?_⟩
    · have hfx : |f.1 x| ≤ max M 0 := (hM x).trans (le_max_left M 0)
      have hsq : |(f.1 x) ^ 2 / (n : ℝ)| ≤ (max M 0) ^ 2 / max (n : ℝ) 1 := by
        rw [abs_div, abs_pow, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
        by_cases hn : n = 0
        · subst hn; simp
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          rw [max_eq_left hn1]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hfx 2) (by linarith)
      exact (abs_add_le _ _).trans (add_le_add hfx hsq)
    · filter_upwards [hcont] with x hx
      exact hx.add ((hx.pow 2).div_const _)⟩

/-- Pointwise evaluation of `quadPerturbOp`. -/
@[simp, grind =]
theorem quadPerturbOp_apply (n : ℕ)
    (f : BoxIntegral.euclidRiemannSublattice unitIntervalBox)
    (x : BoxIntegral.euclidBoxSet unitIntervalBox) :
    (quadPerturbOp n f).1 x = f.1 x + (f.1 x) ^ 2 / (n : ℝ) := rfl

private def unitBoxZero : BoxIntegral.euclidBoxSet unitIntervalBox :=
  ⟨0, by
    rw [BoxIntegral.mem_euclidBoxSet_iff, BoxIntegral.Box.Icc_eq_pi]
    intro i _
    change (0 : ℝ) ∈ Set.Icc (unitIntervalBox.lower i) (unitIntervalBox.upper i)
    simp [unitIntervalBox, TauCeti.BoxIntegral.intervalBox_lower,
      TauCeti.BoxIntegral.intervalBox_upper]⟩

/-- `quadPerturbOp n f` converges uniformly on `[0, 1]` to `f` as `n → ∞`. -/
theorem tendstoUniformly_quadPerturbOp
    (f : BoxIntegral.euclidRiemannSublattice unitIntervalBox) :
    TendstoUniformly (fun n x ↦ (quadPerturbOp n f).1 x) f.1 atTop := by
  obtain ⟨⟨M, hM⟩, _⟩ :=
    BoxIntegral.mem_euclidRiemannSublattice_iff_isBoundedAEContinuous.mp f.2
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((max M 0) ^ 2 / ε)
  refine eventually_atTop.mpr ⟨max N₀ 1, fun n hn x ↦ ?_⟩
  rw [Real.dist_eq, quadPerturbOp_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N₀ 1).trans hn)
  have hN_lt : (max M 0) ^ 2 / ε < (n : ℝ) :=
    hN₀.trans_le (by exact_mod_cast (le_max_left N₀ 1).trans hn)
  have hfx : |f.1 x| ≤ max M 0 := (hM x).trans (le_max_left M 0)
  have hdiff : |f.1 x - (f.1 x + (f.1 x) ^ 2 / (n : ℝ))| = (f.1 x) ^ 2 / (n : ℝ) := by
    rw [show f.1 x - (f.1 x + (f.1 x) ^ 2 / (n : ℝ)) = -((f.1 x) ^ 2 / (n : ℝ)) by ring,
      abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg _) hn_pos.le)]
  rw [hdiff, div_lt_iff₀ hn_pos]
  calc
    (f.1 x) ^ 2 = |f.1 x| ^ 2 := (sq_abs _).symm
    _ ≤ (max M 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfx 2
    _ < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hN_lt
    _ = ε * (n : ℝ) := mul_comm _ _

/-- `quadPerturbOp n f` converges everywhere (hence almost everywhere) to `f` as `n → ∞`. -/
theorem tendsto_ae_quadPerturbOp
    (f : BoxIntegral.euclidRiemannSublattice unitIntervalBox) :
    ∀ᵐ x ∂(volume.comap
      (Subtype.val : BoxIntegral.euclidBoxSet unitIntervalBox → EuclideanSpace ℝ (Fin 1))),
      Tendsto (fun n ↦ (quadPerturbOp n f).1 x) atTop (𝓝 (f.1 x)) :=
  Eventually.of_forall fun x ↦ (tendstoUniformly_quadPerturbOp f).tendsto_at x

/-- For every `n ≥ 1`, `quadPerturbOp n` fails sublinearity (subadditivity at `1 + 1`). -/
theorem not_isSublinearOperator_quadPerturbOp {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSublinearOperator (quadPerturbOp n) := by
  intro hsub
  let u1 : BoxIntegral.euclidRiemannSublattice unitIntervalBox :=
    ⟨1, one_mem_euclidRiemannSublattice unitIntervalBox⟩
  have hle : (quadPerturbOp n (u1 + u1)).1 unitBoxZero ≤
      (quadPerturbOp n u1).1 unitBoxZero + (quadPerturbOp n u1).1 unitBoxZero :=
    hsub.map_add_le u1 u1 unitBoxZero
  have h1 : (u1 + u1).1 unitBoxZero = 2 := by change (1 : ℝ) + 1 = 2; norm_num
  have h2 : u1.1 unitBoxZero = 1 := rfl
  rw [quadPerturbOp_apply, quadPerturbOp_apply, h1, h2] at hle
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiff : (2 : ℝ) + 2 ^ 2 / (n : ℝ) - (1 + 1 ^ 2 / (n : ℝ) + (1 + 1 ^ 2 / (n : ℝ))) =
      2 / (n : ℝ) := by ring
  linarith [show (0 : ℝ) < 2 / (n : ℝ) by positivity]

/-- For every `n ≥ 1`, `quadPerturbOp n` fails monotonicity (comparing constant `-2n` and `0`). -/
theorem not_monotone_quadPerturbOp {n : ℕ} (hn : 1 ≤ n) :
    ¬ Monotone (quadPerturbOp n) := by
  intro hmono
  let u1 : BoxIntegral.euclidRiemannSublattice unitIntervalBox :=
    ⟨1, one_mem_euclidRiemannSublattice unitIntervalBox⟩
  let f : BoxIntegral.euclidRiemannSublattice unitIntervalBox := (-(2 * (n : ℝ))) • u1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : f ≤ 0 := fun _ ↦ by change -(2 * (n : ℝ)) * 1 ≤ 0; linarith
  have hEval : (quadPerturbOp n f).1 unitBoxZero ≤ (quadPerturbOp n 0).1 unitBoxZero :=
    hmono hle unitBoxZero
  have hf0 : f.1 unitBoxZero = -(2 * (n : ℝ)) := by change -(2 * (n : ℝ)) * 1 = _; ring
  have h00 : (0 : BoxIntegral.euclidRiemannSublattice unitIntervalBox).1 unitBoxZero = 0 := rfl
  rw [quadPerturbOp_apply, quadPerturbOp_apply, hf0, h00] at hEval
  have hcalc : -(2 * (n : ℝ)) + (-(2 * (n : ℝ))) ^ 2 / (n : ℝ) = 2 * (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  have hzero : (0 : ℝ) + 0 ^ 2 / (n : ℝ) = 0 := by norm_num
  rw [hcalc, hzero] at hEval; linarith

/-- For every `n ≥ 1`, `quadPerturbOp n` fails translatability along `1`. -/
theorem not_isTranslatable_quadPerturbOp {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsTranslatable
      (⟨1, one_mem_euclidRiemannSublattice unitIntervalBox⟩ :
        BoxIntegral.euclidRiemannSublattice unitIntervalBox)
      (quadPerturbOp n) := by
  intro htr
  let u1 : BoxIntegral.euclidRiemannSublattice unitIntervalBox :=
    ⟨1, one_mem_euclidRiemannSublattice unitIntervalBox⟩
  have heq : (quadPerturbOp n (u1 + (1 : ℝ) • u1)).1 unitBoxZero =
      (quadPerturbOp n u1).1 unitBoxZero + 1 * (quadPerturbOp n u1).1 unitBoxZero :=
    congr_fun (congr_arg Subtype.val (htr u1 1 zero_le_one)) unitBoxZero
  have h1 : (u1 + (1 : ℝ) • u1).1 unitBoxZero = 2 := by change (1 : ℝ) + 1 * 1 = 2; norm_num
  have h2 : u1.1 unitBoxZero = 1 := rfl
  rw [quadPerturbOp_apply, quadPerturbOp_apply, h1, h2] at heq
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdiff : (2 : ℝ) + 2 ^ 2 / (n : ℝ) - (1 + 1 ^ 2 / (n : ℝ) + 1 * (1 + 1 ^ 2 / (n : ℝ))) =
      2 / (n : ℝ) := by ring
  linarith [show (0 : ℝ) < 2 / (n : ℝ) by positivity]

end RemarkZero

/-! ### 2. Section 3 — Pointwise & Uniform-on-Compacts Variants (Remark `\label{rem1}`) -/

section BoundedContinuousVariants

variable {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))}

/-- The vector sublattice `C_b(X)` of bounded continuous functions `X → ℝ` inside `X → ℝ`. -/
def boundedContinuousSublattice (X : Type*) [TopologicalSpace X] : VectorSublattice (X → ℝ) where
  carrier := {f : X → ℝ | Continuous f ∧ ∃ M : ℝ, ∀ x : X, |f x| ≤ M}
  zero_mem' := ⟨continuous_const, ⟨0, fun _ ↦ by simp⟩⟩
  add_mem' := by
    rintro f g ⟨hcf, Mf, hMf⟩ ⟨hcg, Mg, hMg⟩
    exact ⟨hcf.add hcg, ⟨Mf + Mg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hMf x) (hMg x))⟩⟩
  smul_mem' := by
    rintro c f ⟨hcf, Mf, hMf⟩
    refine ⟨continuous_const.mul hcf, ⟨|c| * Mf, fun x ↦ ?_⟩⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hMf x) (abs_nonneg c)
  sup_mem' := by
    rintro f g ⟨hcf, Mf, hMf⟩ ⟨hcg, Mg, hMg⟩
    refine ⟨hcf.max hcg, ⟨max Mf Mg, fun x ↦ ?_⟩⟩
    rw [Pi.sup_apply]
    rcases le_total (f x) (g x) with hfg | hfg
    · rw [sup_eq_right.mpr hfg]; exact (hMg x).trans (le_max_right _ _)
    · rw [sup_eq_left.mpr hfg]; exact (hMf x).trans (le_max_left _ _)
  inf_mem' := by
    rintro f g ⟨hcf, Mf, hMf⟩ ⟨hcg, Mg, hMg⟩
    refine ⟨hcf.min hcg, ⟨max Mf Mg, fun x ↦ ?_⟩⟩
    rw [Pi.inf_apply]
    rcases le_total (f x) (g x) with hfg | hfg
    · rw [inf_eq_left.mpr hfg]; exact (hMf x).trans (le_max_left _ _)
    · rw [inf_eq_right.mpr hfg]; exact (hMg x).trans (le_max_right _ _)

@[simp, grind =]
theorem mem_boundedContinuousSublattice_iff {Y : Type*} [TopologicalSpace Y] {f : Y → ℝ} :
    f ∈ boundedContinuousSublattice Y ↔ Continuous f ∧ ∃ M : ℝ, ∀ x : Y, |f x| ≤ M := Iff.rfl

/-- **Pointwise Korovkin theorem on `C_b(X)` for sublinear monotone operators** (nonnegative
case). -/
theorem tendsto_pointwise_cb_of_isSublinear_of_monotone
    {E : VectorSublattice (X → ℝ)} (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ x : X, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf0 : 0 ≤ f) (hf : f.1 ∈ boundedContinuousSublattice X) :
    ∀ x : X, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := fun x ↦
  tendsto_apply_of_isSublinear_of_monotone_of_continuousAt h1 hpr hsq hsub hmono
    (fun h hh ↦ htest h hh x) hf0 hf.2 hf.1.continuousAt

/-- **Pointwise Korovkin theorem on `C_b(X)` for weakly nonlinear monotone operators**. -/
theorem tendsto_pointwise_cb_of_isWeaklyNonlinear_of_monotone
    {E : VectorSublattice (X → ℝ)} (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      ∀ x : X, Tendsto (fun n ↦ (T n h).1 x) atTop (𝓝 (h.1 x)))
    {f : E} (hf : f.1 ∈ boundedContinuousSublattice X) :
    ∀ x : X, Tendsto (fun n ↦ (T n f).1 x) atTop (𝓝 (f.1 x)) := fun x ↦
  tendsto_apply_of_isWeaklyNonlinear_of_monotone_of_continuousAt h1 hpr hsq hwnl hmono
    (fun h hh ↦ htest h hh x) hf.2 hf.1.continuousAt

private lemma exists_delta_compact_continuous {Y : Type*} [PseudoMetricSpace Y]
    {f : Y → ℝ} (hf : Continuous f) {K : Set Y} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ω ∈ K, ∀ x : Y, dist x ω < δ → |f x - f ω| < ε := by
  have hopen : ∀ ω ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ x : Y, dist x ω < 2 * r → |f x - f ω| < ε / 2 := by
    intro ω _
    obtain ⟨r, hrpos, hr⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
    refine ⟨r / 2, half_pos hrpos, fun x hx ↦ ?_⟩
    simpa only [Real.dist_eq] using hr (show dist x ω < r by linarith)
  choose r hrpos hr using fun ω : K ↦ hopen ω.1 ω.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun ω : K ↦ Metric.ball ω.1 (r ω))
    (fun _ ↦ Metric.isOpen_ball)
    (fun ω hω ↦ Set.mem_iUnion.mpr ⟨⟨ω, hω⟩, Metric.mem_ball_self (hrpos ⟨ω, hω⟩)⟩)
  by_cases hse : s.Nonempty
  · let δ : ℝ := s.inf' hse r
    refine ⟨δ, (Finset.lt_inf'_iff hse).mpr fun ω _ ↦ hrpos ω, fun ω hω x hx ↦ ?_⟩
    have hωs := hs hω; simp only [Set.mem_iUnion, exists_prop] at hωs
    obtain ⟨ω₀, hω₀s, hω_ball⟩ := hωs
    have hδle : δ ≤ r ω₀ := Finset.inf'_le r hω₀s
    have hball := Metric.mem_ball.mp hω_ball
    have hf1 : |f ω - f ω₀.1| < ε / 2 := hr ω₀ ω (by linarith [hrpos ω₀])
    have hf2 : |f x - f ω₀.1| < ε / 2 := hr ω₀ x (by linarith [dist_triangle x ω ω₀.1])
    calc
      |f x - f ω| = |(f x - f ω₀.1) - (f ω - f ω₀.1)| := by ring_nf
      _ ≤ |f x - f ω₀.1| + |f ω - f ω₀.1| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add hf2 hf1
      _ = ε := add_halves ε
  · rw [Finset.not_nonempty_iff_eq_empty] at hse
    exact ⟨1, zero_lt_one, fun ω hω _ _ ↦ by have hωs := hs hω; simp [hse] at hωs⟩

private lemma isSublinear_eval_cb {E : VectorSublattice (X → ℝ)} {T : E → E}
    (hT : IsSublinearOperator T) (ω : X) :
    IsSublinearOperator (fun f : E ↦ (T f).1 ω) :=
  ⟨fun f g ↦ hT.map_add_le f g ω, fun _ hα f ↦ congr_fun (congr_arg Subtype.val
    (hT.map_smul_of_nonneg hα f)) ω⟩

private lemma monotone_eval_cb {E : VectorSublattice (X → ℝ)} {T : E → E}
    (hT : Monotone T) (ω : X) :
    Monotone (fun f : E ↦ (T f).1 ω) := fun _ _ hfg ↦ hT hfg ω

/-- **Uniform-on-compacts Korovkin theorem on `C_b(X)` for sublinear monotone operators**
(nonnegative case). -/
theorem tendstoUniformlyOn_isCompact_cb_of_isSublinear_of_monotone
    {E : VectorSublattice (X → ℝ)} (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    {K : Set X} (hK : IsCompact K)
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      TendstoUniformlyOn (fun n x ↦ (T n h).1 x) h.1 atTop K)
    {f : E} (hf0 : 0 ≤ f) (hf : f.1 ∈ boundedContinuousSublattice X) :
    TendstoUniformlyOn (fun n x ↦ (T n f).1 x) f.1 atTop K := by
  obtain ⟨hcf, B, hB⟩ := hf
  obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn
    (f := fun ω : X ↦ ∑ k : Fin N, |EuclideanSpace.coordProj X k ω|)
    (Continuous.continuousOn (continuous_finsetSum _ fun k _ ↦
      (EuclideanSpace.continuous_coordProj X k).abs))
  set M_K : ℝ := max R₀ 0
  have hMK0 : 0 ≤ M_K := le_max_right R₀ 0
  have hMK_ge : ∀ ω ∈ K, ∀ k : Fin N, |EuclideanSpace.coordProj X k ω| ≤ M_K := fun ω hω k ↦ by
    have h1' : |EuclideanSpace.coordProj X k ω| ≤ ∑ j : Fin N, |EuclideanSpace.coordProj X j ω| :=
      Finset.single_le_sum (f := fun j ↦ |EuclideanSpace.coordProj X j ω|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have h2' : ∑ j : Fin N, |EuclideanSpace.coordProj X j ω| ≤ R₀ := by
      have := hR₀ ω hω
      rwa [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at this
    exact (h1'.trans h2').trans (le_max_left R₀ 0)
  have hnorm_K : ∀ ω ∈ K, ‖ω.1‖ ^ 2 ≤ (N : ℝ) * M_K ^ 2 := fun ω hω ↦ by
    rw [← EuclideanSpace.sumSqNorm_eq_norm_sq, EuclideanSpace.sumSqNorm_apply]
    calc
      ∑ k : Fin N, (ω.1.ofLp k) ^ 2 ≤ ∑ _k : Fin N, M_K ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMK_ge ω hω k) 2
      _ = (N : ℝ) * M_K ^ 2 := by simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_compact_continuous hcf hK (half_pos hε)
  set B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  set C : ℝ := 2 * B₀ / δ ^ 2
  have hC0 : 0 ≤ C := by positivity
  set W : ℝ := ε / 2 + C * (1 + 2 * (N : ℝ) * (2 * M_K) + 2 * M_K * (N : ℝ) + (N : ℝ) * M_K ^ 2) +
    B₀
  have hWpos : 0 < W := by positivity
  set η : ℝ := (ε / 2) / (2 * W)
  have hηpos : 0 < η := by positivity
  have hev1 : ∀ᶠ n in atTop, ∀ ω ∈ K, |(T n ⟨1, h1⟩).1 ω - 1| < η := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (htest ⟨1, h1⟩ (Or.inl rfl)) η hηpos] with
      n hn ω hω
    have h' := hn ω hω; rw [Real.dist_eq, abs_sub_comm] at h'; exact h'
  have hevsq : ∀ᶠ n in atTop, ∀ ω ∈ K,
      |(T n ⟨EuclideanSpace.sumSqNorm X, hsq⟩).1 ω - EuclideanSpace.sumSqNorm X ω| < η := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (htest ⟨EuclideanSpace.sumSqNorm X, hsq⟩ (Or.inr (Or.inr (Or.inr rfl)))) η hηpos] with
      n hn ω hω
    have h' := hn ω hω; rw [Real.dist_eq, abs_sub_comm] at h'; exact h'
  have hevpr : ∀ᶠ n in atTop, ∀ k : Fin N, ∀ ω ∈ K,
      |(T n ⟨EuclideanSpace.coordProj X k, hpr k⟩).1 ω - EuclideanSpace.coordProj X k ω| < η := by
    rw [eventually_all]; intro k
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (htest ⟨EuclideanSpace.coordProj X k, hpr k⟩ (Or.inr (Or.inl ⟨k, rfl⟩))) η hηpos] with
      n hn ω hω
    have h' := hn ω hω; rw [Real.dist_eq, abs_sub_comm] at h'; exact h'
  have hevnpr : ∀ᶠ n in atTop, ∀ k : Fin N, ∀ ω ∈ K,
      |(T n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩).1 ω -
        (-EuclideanSpace.coordProj X k ω)| < η := by
    rw [eventually_all]; intro k
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (htest ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩ (Or.inr (Or.inr (Or.inl ⟨k, rfl⟩)))) η
      hηpos] with n hn ω hω
    have h' := hn ω hω; rw [Real.dist_eq, abs_sub_comm] at h'; exact h'
  filter_upwards [hev1, hevsq, hevpr, hevnpr] with n hn1 hnsq hnpr hnnpr ω hω
  rw [Real.dist_eq, abs_sub_comm]
  have hmain := scalar_abs_sub_le_test_comb h1 hpr hsq (isSublinear_eval_cb (hsub n) ω)
    (monotone_eval_cb (hmono n) ω) hf0 hB (half_pos hε).le hδpos (hδ ω hω)
    (fun k ↦ (le_abs_self _).trans (hMK_ge ω hω k)) hMK0
  have hquad_zero : EuclideanSpace.sumSqNorm X ω +
      2 * (∑ k : Fin N, (M_K - EuclideanSpace.coordProj X k ω) * EuclideanSpace.coordProj X k ω) +
      (2 * M_K) * (∑ k : Fin N, (-EuclideanSpace.coordProj X k ω)) + ‖ω.1‖ ^ 2 * 1 = 0 := by
    have hcomb := EuclideanSpace.norm_sub_sq_eq_test_combination ω ω M_K
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Pi.one_apply] at hcomb
    linarith
  have h1_lt : (T n ⟨1, h1⟩).1 ω - 1 ≤ η := (le_abs_self _).trans (hn1 ω hω).le
  have hsq_lt : (T n ⟨EuclideanSpace.sumSqNorm X, hsq⟩).1 ω - EuclideanSpace.sumSqNorm X ω ≤ η :=
    (le_abs_self _).trans (hnsq ω hω).le
  have hpr_sum_le : ∑ k : Fin N, (M_K - EuclideanSpace.coordProj X k ω) *
      ((T n ⟨EuclideanSpace.coordProj X k, hpr k⟩).1 ω - EuclideanSpace.coordProj X k ω) ≤
      (N : ℝ) * (2 * M_K) * η :=
    (Finset.sum_le_sum fun k _ ↦ by
      have hc_le : M_K - EuclideanSpace.coordProj X k ω ≤ 2 * M_K := by
        linarith [(abs_le.mp (hMK_ge ω hω k)).1]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hnpr k ω hω).le)
        (sub_nonneg.mpr ((le_abs_self _).trans (hMK_ge ω hω k)))).trans
          (mul_le_mul_of_nonneg_right hc_le hηpos.le)).trans_eq (by simp [mul_assoc])
  have hnpr_sum_le : ∑ k : Fin N,
      ((T n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩).1 ω -
        (-EuclideanSpace.coordProj X k ω)) ≤ (N : ℝ) * η :=
    (Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans (hnnpr k ω hω).le).trans_eq (by simp)
  have hquad_le : (T n ⟨EuclideanSpace.sumSqNorm X, hsq⟩).1 ω +
      2 * (∑ k : Fin N, (M_K - EuclideanSpace.coordProj X k ω) *
        (T n ⟨EuclideanSpace.coordProj X k, hpr k⟩).1 ω) +
      (2 * M_K) * (∑ k : Fin N, (T n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩).1 ω) +
      ‖ω.1‖ ^ 2 * (T n ⟨1, h1⟩).1 ω ≤
      (1 + 2 * (N : ℝ) * (2 * M_K) + 2 * M_K * (N : ℝ) + (N : ℝ) * M_K ^ 2) * η := by
    have hs1 : ∑ k : Fin N, (M_K - EuclideanSpace.coordProj X k ω) *
          ((T n ⟨EuclideanSpace.coordProj X k, hpr k⟩).1 ω - EuclideanSpace.coordProj X k ω) =
        (∑ k : Fin N, (M_K - EuclideanSpace.coordProj X k ω) *
          (T n ⟨EuclideanSpace.coordProj X k, hpr k⟩).1 ω) -
        (∑ k : Fin N, (M_K - EuclideanSpace.coordProj X k ω) * EuclideanSpace.coordProj X k ω) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hs2 := Finset.sum_sub_distrib
      (fun k : Fin N ↦ (T n ⟨-EuclideanSpace.coordProj X k, neg_mem (hpr k)⟩).1 ω)
      (fun k : Fin N ↦ -EuclideanSpace.coordProj X k ω) (s := Finset.univ)
    have hnorm_term : ‖ω.1‖ ^ 2 * ((T n ⟨1, h1⟩).1 ω - 1) ≤ (N : ℝ) * M_K ^ 2 * η :=
      (mul_le_mul_of_nonneg_left h1_lt (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (hnorm_K ω hω) hηpos.le)
    nlinarith [hquad_zero, hs1, hs2, hsq_lt, hpr_sum_le, hnpr_sum_le, hnorm_term, hMK0]
  have hfω_le : f.1 ω * |(T n ⟨1, h1⟩).1 ω - 1| ≤ B₀ * η :=
    (mul_le_mul_of_nonneg_left (hn1 ω hω).le (hf0 ω)).trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hB ω).trans (le_max_left B 0))) hηpos.le)
  have hWη : W * η = ε / 4 := by simp only [η]; field_simp [hWpos.ne']; ring
  have heps_term : (ε / 2) * (T n ⟨1, h1⟩).1 ω ≤ ε / 2 + (ε / 2) * η := by nlinarith [h1_lt]
  have hC_term := mul_le_mul_of_nonneg_left hquad_le hC0
  have hW_expand : W * η = (ε / 2) * η +
      C * (1 + 2 * (N : ℝ) * (2 * M_K) + 2 * M_K * (N : ℝ) + (N : ℝ) * M_K ^ 2) * η +
      B₀ * η := by simp only [W]; ring
  linarith

/-- **Uniform-on-compacts Korovkin theorem on `C_b(X)` for weakly nonlinear monotone operators**. -/
theorem tendstoUniformlyOn_isCompact_cb_of_isWeaklyNonlinear_of_monotone
    {E : VectorSublattice (X → ℝ)} (h1 : (1 : X → ℝ) ∈ E)
    (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E) (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → E}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    {K : Set X} (hK : IsCompact K)
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      TendstoUniformlyOn (fun n x ↦ (T n h).1 x) h.1 atTop K)
    {f : E} (hf : f.1 ∈ boundedContinuousSublattice X) :
    TendstoUniformlyOn (fun n x ↦ (T n f).1 x) f.1 atTop K := by
  obtain ⟨hcf, B, hB⟩ := hf
  let u1 : E := ⟨1, h1⟩
  let M : ℝ := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  let g : E := f + M • u1
  have hg0 : 0 ≤ g := fun x ↦ by
    change 0 ≤ f.1 x + M * 1; linarith [(abs_le.mp ((hB x).trans (le_max_left B 0))).1]
  have hg : g.1 ∈ boundedContinuousSublattice X :=
    ⟨hcf.add (continuous_const.mul continuous_const), ⟨M + M, fun x ↦ by
      change |f.1 x + M * 1| ≤ M + M; rw [mul_one]
      exact (abs_add_le _ _).trans (add_le_add ((hB x).trans (le_max_left B 0))
        (by rw [abs_of_nonneg hM0]))⟩⟩
  have hlim_g := tendstoUniformlyOn_isCompact_cb_of_isSublinear_of_monotone
    h1 hpr hsq (fun n ↦ (hwnl n).1) hmono hK htest hg0 hg
  have ht1 := htest u1 (Or.inl rfl)
  rw [Metric.tendstoUniformlyOn_iff] at hlim_g ht1 ⊢
  intro ε hε
  by_cases hM_zero : M = 0
  · filter_upwards [hlim_g ε hε] with n hn ω hω
    have htr_val : (T n g).1 ω = (T n f).1 ω + M * (T n u1).1 ω :=
      congr_fun (congr_arg Subtype.val ((hwnl n).2 f M hM0)) ω
    have hg_val : g.1 ω = f.1 ω + M * 1 := rfl
    simpa [hM_zero, htr_val, hg_val] using hn ω hω
  · have hMpos : 0 < M := hM0.lt_of_ne' hM_zero
    filter_upwards [hlim_g (ε / 2) (half_pos hε),
      ht1 (ε / (2 * M)) (by positivity)] with n hng hn1 ω hω
    have htr_val : (T n g).1 ω = (T n f).1 ω + M * (T n u1).1 ω :=
      congr_fun (congr_arg Subtype.val ((hwnl n).2 f M hM0)) ω
    have hg_val : g.1 ω = f.1 ω + M * 1 := rfl
    have hng' : |g.1 ω - (T n g).1 ω| < ε / 2 := by simpa only [Real.dist_eq] using hng ω hω
    have hn1' : |u1.1 ω - (T n u1).1 ω| < ε / (2 * M) := by simpa only [Real.dist_eq] using hn1 ω hω
    rw [Real.dist_eq]
    have hdiff : f.1 ω - (T n f).1 ω =
        (g.1 ω - (T n g).1 ω) - M * (u1.1 ω - (T n u1).1 ω) := by
      rw [hg_val, htr_val]; change _ = _ - M * (1 - _); ring
    rw [hdiff]
    calc
      |(g.1 ω - (T n g).1 ω) - M * (u1.1 ω - (T n u1).1 ω)|
        ≤ |g.1 ω - (T n g).1 ω| + |M * (u1.1 ω - (T n u1).1 ω)| := abs_sub _ _
      _ = |g.1 ω - (T n g).1 ω| + M * |u1.1 ω - (T n u1).1 ω| := by
        rw [abs_mul, abs_of_pos hMpos]
      _ < ε / 2 + M * (ε / (2 * M)) :=
        add_lt_add hng' (mul_lt_mul_of_pos_left hn1' hMpos)
      _ = ε := by field_simp [hMpos.ne']; ring

end BoundedContinuousVariants

/-! ### 3. Section 3 — Altomare's Theorem for Functionals (Theorem `\label{thmAltomare}`) -/

section AltomareFunctionals

variable {N : ℕ} {X : Set (EuclideanSpace ℝ (Fin N))} {E : VectorSublattice (X → ℝ)}

/-- **Altomare's nonlinear Korovkin theorem for sublinear monotone functionals** (nonnegative
case). -/
theorem tendsto_functional_of_isSublinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → ℝ} (hsub : ∀ n, IsSublinearOperator (T n)) (hmono : ∀ n, Monotone (T n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ T n h) atTop (𝓝 (h.1 ω)))
    {f : E} (hf0 : 0 ≤ f) (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 (f.1 ω)) :=
  tendsto_scalar_of_isSublinear_of_monotone h1 hpr hsq hsub hmono htest hf0 hbdd hcont

/-- **Altomare's nonlinear Korovkin theorem for weakly nonlinear monotone functionals**. -/
theorem tendsto_functional_of_isWeaklyNonlinear_of_monotone
    (h1 : (1 : X → ℝ) ∈ E) (hpr : ∀ k : Fin N, EuclideanSpace.coordProj X k ∈ E)
    (hsq : EuclideanSpace.sumSqNorm X ∈ E)
    {T : ℕ → E → ℝ}
    (hwnl : ∀ n, IsWeaklyNonlinear (⟨1, h1⟩ : E) (T n)) (hmono : ∀ n, Monotone (T n))
    {ω : X}
    (htest : ∀ h : E, EuclideanSpace.MemKorovkinTestSet X h.1 →
      Tendsto (fun n ↦ T n h) atTop (𝓝 (h.1 ω)))
    {f : E} (hbdd : ∃ B : ℝ, ∀ x : X, |f.1 x| ≤ B) (hcont : ContinuousAt f.1 ω) :
    Tendsto (fun n ↦ T n f) atTop (𝓝 (f.1 ω)) :=
  tendsto_scalar_of_isTranslatable_shift h1 (fun n ↦ (hwnl n).2)
    (by simpa using htest ⟨1, h1⟩ (Or.inl rfl))
    (fun _ hg0 hgbdd hgcont ↦ tendsto_functional_of_isSublinear_of_monotone
      h1 hpr hsq (fun n ↦ (hwnl n).1) hmono htest hg0 hgbdd hgcont)
    hbdd hcont

end AltomareFunctionals

end arxiv_2206_14102

end Papers
