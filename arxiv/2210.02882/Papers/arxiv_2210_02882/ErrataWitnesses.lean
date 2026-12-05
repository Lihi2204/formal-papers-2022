module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Mohamad, Hamad Alamri, Abdelhamid
   Bouchachia, "Scaling up Stochastic Gradient Descent for Non-convex Optimisation",
   arXiv:2210.02882 (v1), https://arxiv.org/abs/2210.02882. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02882.ConvergenceRate
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Counterexamples for Source Statement Discrepancies

Genuine-carrier counterexamples on `EuclideanSpace ℝ (Fin d)` documenting the mathematical
statement discrepancies recorded in `README.md#formalization-notes` for Mohamad, Alamri, and
Bouchachia
(`arXiv:2210.02882v1`, `DPSGD_main.tex`, Sections 3 and 6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_02882.errata_lemma1_strict_lt_counterexample`,
  `Papers.arxiv_2210_02882.errata_lemma1_neg_denom_counterexample`,
  `Papers.arxiv_2210_02882.errata_lemma1_avg_smooth_only_counterexample`: Lemma 1 witnesses.
- `Papers.arxiv_2210_02882.errata_thm1_proof3_anisotropic_counterexample`,
  `Papers.arxiv_2210_02882.errata_thm1_literal_bound_counterexample`,
  `Papers.arxiv_2210_02882.errata_thm1_random_mask_variance_pos`: Theorem 1 witnesses.
- `Papers.arxiv_2210_02882.errata_cor1_mu_lt_one_impossible`,
  `Papers.arxiv_2210_02882.errata_cor1_literal_bound_counterexample`,
  `Papers.arxiv_2210_02882.errata_cor1_small_A_counterexample`,
  `Papers.arxiv_2210_02882.errata_sec34_T_eq_one_counterexample`: Corollary 1 and Section 3.4.

## Source correspondence

- `DPSGD_main.tex`, Lemma 1, Eqs. `\label{proof_55}`–`\label{proof_6}` (lines 609–618):
  `errata_lemma1_strict_lt_counterexample`, `errata_lemma1_neg_denom_counterexample`,
  `errata_lemma1_avg_smooth_only_counterexample`.
- `DPSGD_main.tex`, Theorem 1 and Eqs. `\label{proof_3}`, `\label{proof_10}` (lines 324–339,
  633–635, 665): `errata_thm1_proof3_anisotropic_counterexample`,
  `errata_thm1_literal_bound_counterexample`, `errata_thm1_random_mask_variance_pos`.
- `DPSGD_main.tex`, Corollary 1, Eqs. `\label{proof_188}`–`\label{proof_200}` (lines 345–358),
  line 717 (Eq. `\label{proof_20}`), and Section 3.4 (line 365):
  `errata_cor1_mu_lt_one_impossible`, `errata_cor1_literal_bound_counterexample`,
  `errata_cor1_small_A_counterexample`, `errata_sec34_T_eq_one_counterexample`.

## Formalization Notes

Documents the statement discrepancies summarized in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2210_02882

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped RealInnerProductSpace ENNReal

/-! ### Smooth 1D cosine objective and probability space helpers -/

private lemma fin2_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 :=
  Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩

private noncomputable def e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
private noncomputable def v₀Pi : EuclideanSpace ℝ (Fin 1) := (Real.pi / 2) • e₀
private lemma e₀_ofLp : e₀.ofLp 0 = 1 := by simp [e₀]
private lemma norm_e₀ : ‖e₀‖ = 1 := by simp [e₀]

private lemma inner_e₀_eq (x : EuclideanSpace ℝ (Fin 1)) : ⟪e₀, x⟫ = x.ofLp 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one, e₀_ofLp]; simp

private lemma toEuclideanLin_one (v : EuclideanSpace ℝ (Fin 1)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v := by
  ext k; rw [toEuclideanLin_apply_of_isDiag Matrix.isDiag_one]; simp

private noncomputable def cosObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 - Real.cos (x.ofLp 0)
private noncomputable def cosComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ cosObj

private lemma hasFDerivAt_ofLp0 (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) (innerSL ℝ e₀) x := by
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) = fun y ↦ innerSL ℝ e₀ y :=
    funext fun y ↦ (inner_e₀_eq y).symm
  rw [heq]; exact (innerSL ℝ e₀).hasFDerivAt

private lemma hasFDerivAt_cosObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt cosObj (innerSL ℝ (Real.sin (x.ofLp 0) • e₀)) x := by
  have h1d : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (0 - -Real.sin (x.ofLp 0)) (x.ofLp 0) :=
    (hasDerivAt_const (x.ofLp 0) (1 : ℝ)).sub (Real.hasDerivAt_cos (x.ofLp 0))
  rw [sub_neg_eq_add, zero_add] at h1d
  have hcomp := h1d.comp_hasFDerivAt x (hasFDerivAt_ofLp0 x)
  rw [map_smul]; exact hcomp

private lemma gradient_cosObj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient cosObj x = Real.sin (x.ofLp 0) • e₀ :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_cosObj x)).gradient

private lemma hasLipschitzGrad_cosObj : TauCeti.HasLipschitzGrad 1 cosObj (gradient cosObj) := by
  refine ⟨zero_le_one, fun x ↦ gradient_cosObj x ▸ hasFDerivAt_cosObj x, fun x y ↦ ?_⟩
  rw [gradient_cosObj, gradient_cosObj, ← sub_smul, norm_smul, norm_e₀, mul_one, one_mul,
    Real.norm_eq_abs]
  have hsq : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
  exact (Real.abs_sin_sub_sin_le _ _).trans_eq
    (by rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg _)])

private lemma empiricalObj_cosComp : empiricalObj cosComp = cosObj := by ext x; simp [cosComp]

private lemma isMinOn_cosObj_zero : IsMinOn (empiricalObj cosComp) Set.univ 0 := by
  intro x _; change empiricalObj cosComp 0 ≤ empiricalObj cosComp x; rw [empiricalObj_cosComp]
  simp only [cosObj, PiLp.zero_apply, Real.cos_zero, sub_self, sub_nonneg]; exact Real.cos_le_one _

private lemma cosComp_v₀Pi_vals :
    empiricalObj cosComp v₀Pi - empiricalObj cosComp 0 = 1 ∧
      gradient cosObj v₀Pi = e₀ ∧ ‖gradient (empiricalObj cosComp) v₀Pi‖ ^ 2 = 1 :=
  ⟨by rw [empiricalObj_cosComp]; simp [cosObj, v₀Pi, e₀_ofLp],
    by rw [gradient_cosObj]; simp [v₀Pi, e₀_ofLp],
    by rw [empiricalObj_cosComp, gradient_cosObj]; simp [v₀Pi, e₀_ofLp, norm_e₀]⟩

private lemma cosComp_assumptions14 :
    Assumption1Smooth 1 (empiricalObj cosComp) ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj cosComp) cosComp 1 0 ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (cosComp i) (gradient (cosComp i))) := by
  refine ⟨?_, ?_, fun _ ↦ hasLipschitzGrad_cosObj⟩
  · rw [assumption1Smooth_iff, empiricalObj_cosComp]; exact ⟨zero_lt_one, hasLipschitzGrad_cosObj⟩
  · rw [assumption4UnbiasedBoundedGrad_iff]
    refine ⟨Nat.zero_lt_one, zero_le_one, le_rfl,
      fun _ ↦ ⟨fun y ↦ (hasFDerivAt_cosObj y).differentiableAt,
        hasLipschitzGrad_cosObj.continuous_grad⟩,
      fun x ↦ by simp [empiricalObj_cosComp, cosComp], fun _ x ↦ ?_,
      fun x ↦ by simp [empiricalObj_cosComp, cosComp]⟩
    change ‖gradient cosObj x‖ ≤ 1
    rw [gradient_cosObj, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]; exact Real.abs_sin_le_one _

private def constFiltration : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩

private lemma comap_const_eq_bot {α β : Type*} (m : MeasurableSpace β) (c : β) :
    MeasurableSpace.comap (fun _ : α ↦ c) m = ⊥ := by
  ext s; rw [MeasurableSpace.measurableSet_bot_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨t, _, rfl⟩; by_cases hc : c ∈ t
    · exact Or.inr (Set.eq_univ_of_forall fun _ ↦ hc)
    · exact Or.inl (Set.eq_empty_of_forall_notMem fun _ ↦ hc)
  · rintro (rfl | rfl); exacts [⟨∅, .empty, rfl⟩, ⟨Set.univ, .univ, rfl⟩]

private lemma iIndep_dirac_unit {ι : Type*} (m : ι → MeasurableSpace Unit) :
    ProbabilityTheory.iIndep m (Measure.dirac () : Measure Unit) := by
  rw [ProbabilityTheory.iIndep_iff]; intro s f _
  by_cases hall : ∀ i ∈ s, () ∈ f i
  · have hprod : (∏ x ∈ s, (f x).indicator (1 : Unit → ℝ≥0∞) ()) = 1 :=
      Finset.prod_eq_one fun x hx ↦ Set.indicator_of_mem (hall x hx) _
    simp [Set.mem_iInter₂.mpr hall, hprod]
  · push Not at hall; rcases hall with ⟨i₀, hi₀, hni₀⟩
    have hinter : () ∉ ⋂ i ∈ s, f i := fun h ↦ hni₀ (Set.mem_iInter₂.mp h i₀ hi₀)
    have hprod : (∏ x ∈ s, (f x).indicator (1 : Unit → ℝ≥0∞) ()) = 0 :=
      Finset.prod_eq_zero hi₀ (Set.indicator_of_notMem hni₀ _)
    simp [hinter, hprod]

private lemma dirac_assumptions2356 (M tildeB D D' : ℕ) :
    Assumption2MaskSampleIndep (Measure.dirac ()) constFiltration M tildeB
        (fun _ (_ : Fin M) _ (_ : Unit) ↦ (0 : Fin 1))
        (fun _ _ _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Assumption3MaskCondPosDef (Measure.dirac ()) constFiltration M tildeB
        (fun _ _ _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ∧
      Assumption5BoundedDelays constFiltration M tildeB D D' id (fun _ _ ↦ 0)
        (fun _ _ _ _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Assumption6SamplesIndepUniform (Measure.dirac ()) constFiltration M tildeB
        (fun _ (_ : Fin M) _ (_ : Unit) ↦ (0 : Fin 1)) := by
  let μ0 : Measure Unit := Measure.dirac ()
  have hindep_bot : ∀ (m2 : MeasurableSpace Unit),
      ProbabilityTheory.Indep
        (MeasurableSpace.comap (fun _ : Unit ↦ (0 : Fin 1)) ⊤) m2 μ0 := by
    intro m2
    rw [comap_const_eq_bot, ProbabilityTheory.Indep_iff]; intro t₁ _ ht₁ _
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht₁ with rfl | rfl <;> simp
  refine ⟨assumption2MaskSampleIndep_iff.mpr
      ⟨fun _ _ _ _ _ _ ↦ ProbabilityTheory.indepFun_const_left (1 : Matrix (Fin 1) (Fin 1) ℝ) _,
        fun _ _ _ _ ↦ hindep_bot _⟩,
    assumption3MaskCondPosDef_iff.mpr ⟨fun _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ ↦ measurable_const, Matrix.isDiag_one, Matrix.PosDef.one, zero_lt_one,
      fun _ ↦ by simp,
      fun _ _ _ _ _ _ ↦ EventuallyEq.of_eq (condExp_const (constFiltration.le _) _)⟩,
    assumption5BoundedDelays_iff.mpr ⟨fun _ ↦ ⟨le_rfl, by simp⟩,
      fun _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ _ ↦ measurable_const⟩, ?_⟩
  rw [assumption6SamplesIndepUniform_iff]
  refine ⟨iIndep_dirac_unit _, fun _ _ _ i₀ ↦ ?_, fun _ _ _ _ ↦ measurable_const,
    fun _ _ _ _ ↦ hindep_bot _⟩
  obtain rfl : i₀ = 0 := Subsingleton.elim _ _; simp [Measure.real]

private lemma workerRead_step01 {Ω : Type*} {n : ℕ}
    (fComp : Fin n → EuclideanSpace ℝ (Fin 1) → ℝ) (η : ℝ)
    (idx : ℕ → Fin 1 → ℕ → Ω → Fin n) (v₀ : EuclideanSpace ℝ (Fin 1)) (ω : Ω) :
    dpsgdWorkerRead fComp (fun _ ↦ 1) η 2 id (fun _ _ ↦ 0)
        (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) idx v₀ 0 0 0 ω = v₀ ∧
      dpsgdWorkerRead fComp (fun _ ↦ 1) η 2 id (fun _ _ ↦ 0)
        (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) idx v₀ 0 0 1 ω =
        v₀ - η • gradient (fComp (idx 0 0 0 ω)) v₀ := by
  have hu0 : dpsgdWorkerRead fComp (fun _ ↦ 1) η 2 id (fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) idx v₀ 0 0 0 ω = v₀ := by
    rw [dpsgdWorkerRead_zero, dpsgdWorkerWrite_zero _ _ _ _ _ _ _ _ _ (Nat.zero_le _) ω,
      dpsgdMasterSeq_zero]
  refine ⟨hu0, ?_⟩
  rw [dpsgdWorkerRead_eq _ _ _ _ _ _ _ _ _ 0 0 (le_rfl : id 1 ≤ 1) ω, id_eq, Finset.Ico_self,
    Finset.sum_empty, smul_zero, sub_zero, dpsgdWorkerWrite_succ,
    dpsgdWorkerWrite_zero _ _ _ _ _ _ _ _ _ (Nat.zero_le _) ω, dpsgdMasterSeq_zero,
    hu0, toEuclideanLin_one]

/-! ### Infinite product uniform-`Fin 2` probability space -/

private noncomputable def unifFin2 : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private instance instIsProbabilityMeasureUnifFin2 : IsProbabilityMeasure unifFin2 :=
  ⟨by simp [unifFin2, ENNReal.inv_two_add_inv_two]⟩

private noncomputable def stepProdMeas (M : ℕ) : Measure ((ℕ × Fin M × ℕ) → Fin 2) :=
  Measure.infinitePi fun _ : ℕ × Fin M × ℕ ↦ unifFin2

private instance instIsProbabilityMeasureStepProd (M : ℕ) :
    IsProbabilityMeasure (stepProdMeas M) := by dsimp only [stepProdMeas]; infer_instance

@[instance_reducible]
private def coordMeas (M : ℕ) (p : ℕ × Fin M × ℕ) : MeasurableSpace ((ℕ × Fin M × ℕ) → Fin 2) :=
  MeasurableSpace.comap (fun ω : (ℕ × Fin M × ℕ) → Fin 2 ↦ ω p) ⊤

private lemma coordMeas_le (M : ℕ) (p : ℕ × Fin M × ℕ) :
    coordMeas M p ≤ (inferInstance : MeasurableSpace ((ℕ × Fin M × ℕ) → Fin 2)) :=
  (measurable_pi_apply p).comap_le

private def stepFiltration (M tildeB : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace ((ℕ × Fin M × ℕ) → Fin 2)) :=
  ⟨fun k ↦ ⨆ p ∈ {p : ℕ × Fin M × ℕ | p.2.2 < tildeB ∧
      dpsgdStepIdx M tildeB p.1 p.2.1 p.2.2 < k}, coordMeas M p,
    fun _ _ hij ↦ iSup₂_mono' fun p hp ↦ ⟨p, ⟨hp.1, lt_of_lt_of_le hp.2 hij⟩, le_rfl⟩,
    fun _ ↦ iSup₂_le fun p _ ↦ coordMeas_le M p⟩

private lemma coordMeas_le_stepFiltration_succ {M tildeB : ℕ} (t : ℕ) (m : Fin M)
    {b : ℕ} (hb : b < tildeB) :
    coordMeas M (t, m, b) ≤ stepFiltration M tildeB (dpsgdStepIdx M tildeB t m b + 1) := by
  let S : Set (ℕ × Fin M × ℕ) :=
    {p | p.2.2 < tildeB ∧ dpsgdStepIdx M tildeB p.1 p.2.1 p.2.2 < dpsgdStepIdx M tildeB t m b + 1}
  exact le_iSup₂_of_le (t, m, b) (⟨hb, Nat.lt_succ_self _⟩ : (t, m, b) ∈ S) le_rfl

private lemma iIndepFun_stepProd (M : ℕ) :
    ProbabilityTheory.iIndepFun (fun (p : ℕ × Fin M × ℕ) (ω : (ℕ × Fin M × ℕ) → Fin 2) ↦ ω p)
      (stepProdMeas M) :=
  ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × Fin M × ℕ ↦ unifFin2)
    (X := fun _ (x : Fin 2) ↦ x) fun _ ↦ measurable_id

private lemma indep_coord_stepFiltration {M tildeB : ℕ} (t : ℕ) (m : Fin M) {b : ℕ} :
    ProbabilityTheory.Indep (coordMeas M (t, m, b))
      (stepFiltration M tildeB (dpsgdStepIdx M tildeB t m b)) (stepProdMeas M) := by
  let S : Set (ℕ × Fin M × ℕ) := {(t, m, b)}
  let T : Set (ℕ × Fin M × ℕ) :=
    {p | p.2.2 < tildeB ∧ dpsgdStepIdx M tildeB p.1 p.2.1 p.2.2 < dpsgdStepIdx M tildeB t m b}
  have hdisj : Disjoint S T := Set.disjoint_singleton_left.mpr fun hmem ↦ lt_irrefl _ hmem.2
  simpa [S, T, stepFiltration] using
    ProbabilityTheory.indep_iSup_of_disjoint (coordMeas_le M) (iIndepFun_stepProd M) hdisj

private lemma stepProdMeas_real_eq_half (M : ℕ) (p : ℕ × Fin M × ℕ) (i₀ : Fin 2) :
    (stepProdMeas M).real {ω : (ℕ × Fin M × ℕ) → Fin 2 | ω p = i₀} = (2 : ℝ)⁻¹ := by
  have heval : (stepProdMeas M).map (fun ω : (ℕ × Fin M × ℕ) → Fin 2 ↦ ω p) = unifFin2 :=
    Measure.infinitePi_map_eval (fun _ : ℕ × Fin M × ℕ ↦ unifFin2) p
  have hmeas : (stepProdMeas M) {ω : (ℕ × Fin M × ℕ) → Fin 2 | ω p = i₀} = unifFin2 {i₀} := by
    change (stepProdMeas M) ((fun ω ↦ ω p) ⁻¹' {i₀}) = unifFin2 {i₀}
    rw [← Measure.map_apply (measurable_pi_apply p) (measurableSet_singleton i₀), heval]
  rw [Measure.real, hmeas]; rcases fin2_eq_zero_or_one i₀ with rfl | rfl <;> simp [unifFin2]

/-! ### Lemma 1 counterexamples (`DPSGD_main.tex`, Eqs. `\label{proof_55}`–`\label{proof_6}`) -/

/-- **Counterexample to strict `<` in Lemma 1** (`DPSGD_main.tex`, Eq. `\label{proof_55}`, line
611): on $f(x) = 1 - \cos(x_0)$ initialized at $v_0 = 0$, Assumptions 1–6, componentwise
$1$-smoothness, and Eq. `\label{proof_6}` with positive denominator hold, yet
$\mathbb{E}[q(\hat u_0)] = \mathbb{E}[q(\hat u_1)] = 0$. -/
theorem errata_lemma1_strict_lt_counterexample :
    ∃ (fComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (ρ : ℕ → ℝ) (η μRate : ℝ) (a : ℕ → ℕ) (τ : ℕ → Fin 1 → ℕ)
      (rM : ℕ → Fin 1 → ℕ → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ) (idx : ℕ → Fin 1 → ℕ → Unit → Fin 1)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ : EuclideanSpace ℝ (Fin 1)),
      (∃ x₁ x₂, empiricalObj fComp x₁ ≠ empiricalObj fComp x₂) ∧
      Assumption1Smooth 1 (empiricalObj fComp) ∧ Assumption2MaskSampleIndep μ ℱ 1 2 idx wM ∧
      Assumption3MaskCondPosDef μ ℱ 1 2 wM S 1 ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp 1 0 ∧
      Assumption5BoundedDelays ℱ 1 2 0 0 a τ rM ∧ Assumption6SamplesIndepUniform μ ℱ 1 2 idx ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (fComp i) (gradient (fComp i))) ∧
      0 < η ∧ 1 < μRate ∧
      0 < 1 - η - 9 * η * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 * (μRate ^ (0 + 1) - 1) / (μRate - 1) ∧
      (1 - η - 9 * η * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 * (μRate ^ (0 + 1) - 1) / (μRate - 1))⁻¹ ≤
        μRate ∧
      ∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 0 ω) ∂μ = 0 ∧
      ∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 1 ω) ∂μ = 0 ∧
      ¬ (∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 0 ω) ∂μ <
        μRate * ∫ ω, meanGradNormSq fComp
          (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 1 ω) ∂μ) := by
  obtain ⟨h1, h4, hcomp⟩ := cosComp_assumptions14
  obtain ⟨h2, h3, h5, h6⟩ := dirac_assumptions2356 1 2 0 0
  refine ⟨cosComp, Measure.dirac (), inferInstance, constFiltration, fun _ ↦ 1, 1 / 20, 2,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 0, 1, 0,
    ⟨0, v₀Pi, by rw [empiricalObj_cosComp]; simp [cosObj, v₀Pi, e₀_ofLp]⟩,
    h1, h2, h3, h4, h5, h6, hcomp, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hg0 : gradient (cosComp 0) 0 = 0 := by change gradient cosObj 0 = 0; simp [gradient_cosObj]
  simp_rw [(fun ω : Unit ↦ (workerRead_step01 cosComp (1 / 20) (fun _ _ _ _ ↦ 0) 0 ω).1),
    (fun ω : Unit ↦ (workerRead_step01 cosComp (1 / 20) (fun _ _ _ _ ↦ 0) 0 ω).2),
    hg0, smul_zero, sub_zero, meanGradNormSq_apply, Fin.sum_univ_one, hg0]
  simp

/-- **Counterexample to Lemma 1 under negative denominator** (`DPSGD_main.tex`,
Eq. `\label{proof_6}`, line 615): with $f(x) = 1 - \cos(x_0)$, $v_0 = (\pi/2) e_0$, $\eta = \pi/2$,
and $\mu = 2$, the denominator $1 - 5\pi < 0$ satisfies $(1 - 5\pi)^{-1} < 0 \le 2$, yet
$q(\hat u_0) = 1$ and $q(\hat u_1) = 0$. -/
theorem errata_lemma1_neg_denom_counterexample :
    ∃ (fComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (ρ : ℕ → ℝ) (η μRate : ℝ) (a : ℕ → ℕ) (τ : ℕ → Fin 1 → ℕ)
      (rM : ℕ → Fin 1 → ℕ → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ) (idx : ℕ → Fin 1 → ℕ → Unit → Fin 1)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ : EuclideanSpace ℝ (Fin 1)),
      Assumption1Smooth 1 (empiricalObj fComp) ∧ Assumption2MaskSampleIndep μ ℱ 1 2 idx wM ∧
      Assumption3MaskCondPosDef μ ℱ 1 2 wM S 1 ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp 1 0 ∧
      Assumption5BoundedDelays ℱ 1 2 0 0 a τ rM ∧ Assumption6SamplesIndepUniform μ ℱ 1 2 idx ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (fComp i) (gradient (fComp i))) ∧
      0 < η ∧ 1 < μRate ∧
      1 - η - 9 * η * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 * (μRate ^ (0 + 1) - 1) / (μRate - 1) < 0 ∧
      (1 - η - 9 * η * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 * (μRate ^ (0 + 1) - 1) / (μRate - 1))⁻¹ ≤
        μRate ∧
      ∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 0 ω) ∂μ = 1 ∧
      ∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 1 ω) ∂μ = 0 ∧
      ¬ (∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 0 ω) ∂μ ≤
        μRate * ∫ ω, meanGradNormSq fComp
          (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 1 ω) ∂μ) := by
  obtain ⟨h1, h4, hcomp⟩ := cosComp_assumptions14
  obtain ⟨h2, h3, h5, h6⟩ := dirac_assumptions2356 1 2 0 0
  have hneg : 1 - Real.pi / 2 - 9 * (Real.pi / 2) * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 *
      ((2 : ℝ) ^ (0 + 1) - 1) / (2 - 1) < 0 := by linarith [Real.two_le_pi]
  refine ⟨cosComp, Measure.dirac (), inferInstance, constFiltration, fun _ ↦ 1, Real.pi / 2, 2,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 0, 1, v₀Pi,
    h1, h2, h3, h4, h5, h6, hcomp, by positivity, by norm_num, hneg,
    (inv_lt_zero.mpr hneg).le.trans (by norm_num), ?_⟩
  have hgv0 : gradient (cosComp 0) v₀Pi = e₀ := cosComp_v₀Pi_vals.2.1
  have hg0 : gradient (cosComp 0) 0 = 0 := by change gradient cosObj 0 = 0; simp [gradient_cosObj]
  have hu1 : ∀ ω : Unit, dpsgdWorkerRead cosComp (fun _ ↦ 1) (Real.pi / 2) 2 id (fun _ _ ↦ 0)
      (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 0) v₀Pi 0 0 1 ω = 0 := fun ω ↦ by
    rw [(workerRead_step01 cosComp (Real.pi / 2) (fun _ _ _ _ ↦ 0) v₀Pi ω).2, hgv0]
    exact sub_self _
  simp_rw [(fun ω : Unit ↦ (workerRead_step01 cosComp (Real.pi / 2) (fun _ _ _ _ ↦ 0) v₀Pi ω).1),
    hu1, meanGradNormSq_apply, Fin.sum_univ_one, hgv0, hg0, norm_e₀]
  simp

private noncomputable def oscBase (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (10 * Real.pi)⁻¹ * Real.sin (10 * Real.pi * x.ofLp 0)

private noncomputable def oscLoss (i : Fin 2) : EuclideanSpace ℝ (Fin 1) → ℝ :=
  if i = 0 then oscBase else -oscBase

private lemma hasFDerivAt_oscBase (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt oscBase (innerSL ℝ (Real.cos (10 * Real.pi * x.ofLp 0) • e₀)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 10 * Real.pi * t) (10 * Real.pi) (x.ofLp 0) := by
    simpa using (hasDerivAt_id (x.ofLp 0)).const_mul (10 * Real.pi)
  have h1d : HasDerivAt (fun t : ℝ ↦ (10 * Real.pi)⁻¹ * Real.sin (10 * Real.pi * t))
      ((10 * Real.pi)⁻¹ * (Real.cos (10 * Real.pi * x.ofLp 0) * (10 * Real.pi))) (x.ofLp 0) :=
    ((Real.hasDerivAt_sin (10 * Real.pi * x.ofLp 0)).comp (x.ofLp 0) hlin).const_mul _
  have hne : (10 : ℝ) * Real.pi ≠ 0 := by positivity
  rw [show (10 * Real.pi)⁻¹ * (Real.cos (10 * Real.pi * x.ofLp 0) * (10 * Real.pi)) =
    Real.cos (10 * Real.pi * x.ofLp 0) by field_simp [hne]] at h1d
  have hcomp := h1d.comp_hasFDerivAt x (hasFDerivAt_ofLp0 x)
  rw [map_smul]; exact hcomp

private lemma gradient_oscLoss0 (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (oscLoss 0) x = Real.cos (10 * Real.pi * x.ofLp 0) • e₀ :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_oscBase x)).gradient

private lemma gradient_oscLoss1 (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (oscLoss 1) x = -Real.cos (10 * Real.pi * x.ofLp 0) • e₀ := by
  have hf1 : HasFDerivAt (oscLoss 1) (innerSL ℝ (-Real.cos (10 * Real.pi * x.ofLp 0) • e₀)) x := by
    change HasFDerivAt (-oscBase) _ x; rw [neg_smul, map_neg]; exact (hasFDerivAt_oscBase x).neg
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf1).gradient

/-- **Counterexample to Lemma 1 under average smoothness alone** (`DPSGD_main.tex`, Assumption 1
line 285 vs Lemma 1 line 617): with $n = 2$ and oscillatory $f_0 = -f_1$ whose empirical average
$f = 0$ is $1$-smooth, Assumptions 1–6 and Eq. `\label{proof_6}` with positive denominator hold,
yet at $v_0 = 0$ we have $\mathbb{E}[q(\hat u_0)] = 1$ and $\mathbb{E}[q(\hat u_1)] = 0$. -/
theorem errata_lemma1_avg_smooth_only_counterexample :
    ∃ (fComp : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (μ : Measure ((ℕ × Fin 1 × ℕ) → Fin 2)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (ρ : ℕ → ℝ) (η μRate : ℝ) (a : ℕ → ℕ) (τ : ℕ → Fin 1 → ℕ)
      (rM : ℕ → Fin 1 → ℕ → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (idx : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Fin 2)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ : EuclideanSpace ℝ (Fin 1)),
      Assumption1Smooth 1 (empiricalObj fComp) ∧ Assumption2MaskSampleIndep μ ℱ 1 2 idx wM ∧
      Assumption3MaskCondPosDef μ ℱ 1 2 wM S 1 ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp 1 1 ∧
      Assumption5BoundedDelays ℱ 1 2 0 0 a τ rM ∧ Assumption6SamplesIndepUniform μ ℱ 1 2 idx ∧
      0 < η ∧ 1 < μRate ∧
      0 < 1 - η - 9 * η * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 * (μRate ^ (0 + 1) - 1) / (μRate - 1) ∧
      (1 - η - 9 * η * ((0 + 1 : ℕ) : ℝ) * 1 ^ 2 * (μRate ^ (0 + 1) - 1) / (μRate - 1))⁻¹ ≤
        μRate ∧
      ∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 0 ω) ∂μ = 1 ∧
      ∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 1 ω) ∂μ = 0 ∧
      ¬ (∫ ω, meanGradNormSq fComp (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 0 ω) ∂μ ≤
        μRate * ∫ ω, meanGradNormSq fComp
          (dpsgdWorkerRead fComp ρ η 2 a τ rM wM idx v₀ 0 0 1 ω) ∂μ) := by
  let idx : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Fin 2 := fun t m b ω ↦ ω (t, m, b)
  have hf_zero : empiricalObj oscLoss = fun _ ↦ 0 := by
    ext x; rw [empiricalObj_apply, Fin.sum_univ_two]; simp [oscLoss]
  have hdiff : ∀ i : Fin 2, Differentiable ℝ (oscLoss i) := fun i ↦ by
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · exact fun x ↦ (hasFDerivAt_oscBase x).differentiableAt
    · exact fun x ↦ (hasFDerivAt_oscBase x).neg.differentiableAt
  have hnorm_le : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)), ‖gradient (oscLoss i) x‖ ≤ 1 := by
    intro i x; rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [gradient_oscLoss0, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    · rw [gradient_oscLoss1, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_neg]
      exact Real.abs_cos_le_one _
  refine ⟨oscLoss, stepProdMeas 1, inferInstance, stepFiltration 1 2, fun _ ↦ 1, 1 / 20, 2,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1, idx, 1, 0,
    ?_, assumption2MaskSampleIndep_iff.mpr
      ⟨fun _ _ _ _ _ _ ↦ ProbabilityTheory.indepFun_const_left (1 : Matrix (Fin 1) (Fin 1) ℝ) _,
        fun t m _ _ ↦ by
          rw [comap_const_eq_bot, sup_bot_eq]; exact indep_coord_stepFiltration t m⟩,
    assumption3MaskCondPosDef_iff.mpr ⟨fun _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ ↦ measurable_const, Matrix.isDiag_one, Matrix.PosDef.one, zero_lt_one,
      fun _ ↦ by simp,
      fun _ _ _ _ _ _ ↦ EventuallyEq.of_eq (condExp_const ((stepFiltration 1 2).le _) _)⟩,
    ?_, assumption5BoundedDelays_iff.mpr ⟨fun _ ↦ ⟨le_rfl, by simp⟩,
      fun _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ _ ↦ measurable_const⟩, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · rw [assumption1Smooth_iff, hf_zero]
    have hf0 : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt (fun _ ↦ (0 : ℝ)) (innerSL ℝ 0) x := by
      intro x; rw [map_zero]; exact hasFDerivAt_const (0 : ℝ) x
    have hg0 : ∀ x : EuclideanSpace ℝ (Fin 1), gradient (fun _ ↦ (0 : ℝ)) x = 0 := fun x ↦
      (hasGradientAt_iff_hasFDerivAt.mpr (hf0 x)).gradient
    exact ⟨zero_lt_one, zero_le_one, fun x ↦ by rw [hg0 x]; exact hf0 x,
      fun x y ↦ by simp [hg0 x, hg0 y]⟩
  · rw [assumption4UnbiasedBoundedGrad_iff]
    have hcont0 : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
      (funext fun x ↦ (inner_e₀_eq x).symm) ▸ (innerSL ℝ e₀).continuous
    refine ⟨by omega, zero_le_one, zero_le_one, fun i ↦ ⟨hdiff i, ?_⟩,
      fun x ↦ gradient_empiricalObj fun i ↦ (hdiff i) x, hnorm_le, fun x ↦
        empirical_grad_variance_le_sq (by omega) x
          (gradient_empiricalObj fun i ↦ (hdiff i) x) (fun i ↦ hnorm_le i x) zero_le_one⟩
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [funext gradient_oscLoss0]
      exact (Real.continuous_cos.comp (continuous_const.mul hcont0)).smul continuous_const
    · rw [funext gradient_oscLoss1]
      exact (Real.continuous_cos.comp (continuous_const.mul hcont0)).neg.smul continuous_const
  · rw [assumption6SamplesIndepUniform_iff]
    refine ⟨iIndepFun_stepProd 1, fun t m b i₀ ↦ stepProdMeas_real_eq_half 1 (t, m, b) i₀,
      fun t m _ hb ↦ (Measurable.of_comap_le le_rfl).mono
        (coordMeas_le_stepFiltration_succ t m hb) le_rfl,
      fun t m _ _ ↦ indep_coord_stepFiltration t m⟩
  · have hq0 : meanGradNormSq oscLoss 0 = 1 := by
      rw [meanGradNormSq_apply, Fin.sum_univ_two, gradient_oscLoss0, gradient_oscLoss1]
      simp [norm_e₀]; norm_num
    have hq1 : ∀ ω, meanGradNormSq oscLoss
        (dpsgdWorkerRead oscLoss (fun _ ↦ 1) (1 / 20) 2 id (fun _ _ ↦ 0)
          (fun _ _ _ _ _ ↦ 1) (fun _ _ _ _ ↦ 1) idx 0 0 0 1 ω) = 0 := fun ω ↦ by
      rw [(workerRead_step01 oscLoss (1 / 20) idx 0 ω).2, zero_sub, meanGradNormSq_apply,
        Fin.sum_univ_two, gradient_oscLoss0, gradient_oscLoss1]
      rcases fin2_eq_zero_or_one (idx 0 0 0 ω) with h | h <;> rw [h]
      · rw [gradient_oscLoss0]; simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, one_smul,
          PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, e₀_ofLp, mul_one, norm_smul, norm_e₀,
          Real.norm_eq_abs, sq_abs]
        rw [show (10 : ℝ) * Real.pi * -(1 / 20) = -(Real.pi / 2) by ring, Real.cos_neg,
          Real.cos_pi_div_two]; norm_num
      · rw [gradient_oscLoss1]; simp only [PiLp.zero_apply, mul_zero, Real.cos_zero, neg_one_smul,
          smul_neg, neg_neg, PiLp.smul_apply, smul_eq_mul, e₀_ofLp, mul_one, norm_smul, norm_e₀,
          Real.norm_eq_abs, sq_abs]
        rw [show (10 : ℝ) * Real.pi * (1 / 20) = Real.pi / 2 by ring, Real.cos_pi_div_two]; norm_num
    simp_rw [(fun ω ↦ (workerRead_step01 oscLoss (1 / 20) idx 0 ω).1), hq0, hq1,
      integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero]
    norm_num

/-! ### Theorem 1 counterexamples (`DPSGD_main.tex`, lines 324–339, 633–635, 665) -/

/-- **Counterexample to the anisotropic diagonal step in Eq. `\label{proof_3}`**
(`DPSGD_main.tex`, lines 633–635): for $S = \mathrm{diag}(1/2, 1) \succ 0$ with eigenvalues in
$[\alpha, 1]$ ($\alpha = 1/2$), $a = (0, 1)$, and $g = (0, -1)$, we have
$-\langle a, S g\rangle = 1$ whereas $-\frac{\alpha}{2}(\|a\|^2 + \|g\|^2 - \|a - g\|^2) = 1/2$. -/
theorem errata_thm1_proof3_anisotropic_counterexample :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (α : ℝ) (a g : EuclideanSpace ℝ (Fin 2)),
      S.IsDiag ∧ S.PosDef ∧ 0 < α ∧ (∀ k : Fin 2, α ≤ S k k ∧ S k k ≤ 1) ∧
      -⟪a, Matrix.toEuclideanLin S g⟫ = 1 ∧
      -(α / 2) * (‖a‖ ^ 2 + ‖g‖ ^ 2 - ‖a - g‖ ^ 2) = 1 / 2 ∧
      ¬ (-⟪a, Matrix.toEuclideanLin S g⟫ ≤ -(α / 2) * (‖a‖ ^ 2 + ‖g‖ ^ 2 - ‖a - g‖ ^ 2)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1 / 2, 1]
  let a : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (-1)
  have h1 : -⟪a, Matrix.toEuclideanLin S g⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two,
      toEuclideanLin_apply_of_isDiag (Matrix.isDiag_diagonal _),
      toEuclideanLin_apply_of_isDiag (Matrix.isDiag_diagonal _)]; simp [a, g]
  have h2 : -((1 / 2 : ℝ) / 2) * (‖a‖ ^ 2 + ‖g‖ ^ 2 - ‖a - g‖ ^ 2) = 1 / 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp [a, g, Real.norm_eq_abs]; norm_num
  exact ⟨S, 1 / 2, a, g, Matrix.isDiag_diagonal _,
    Matrix.PosDef.diagonal (Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩), by norm_num,
    Fin.forall_fin_two.mpr ⟨by simp [S]; norm_num, by simp [S]; norm_num⟩,
    h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Counterexample to the literal ergodic bound of Theorem 1** (`DPSGD_main.tex`, lines 324–339):
for $f(x) = 1 - \cos(x_0)$ with $v_0 = (\pi/2)e_0$, $v_* = 0$, $M = 100$, $\tilde B = 1$, $T = 1$,
$D = 0$, $D' = 1$, $\eta = 1/20$, $\mu = 2$, and $\rho_0 = 2$, $\rho_{t \ge 1} = 1/100$,
Assumptions 1–6, componentwise $1$-smoothness, Eq. `\label{proof_133}`, and Eq. `\label{proof_66}`
with positive denominator hold, yet the left-hand side is $1$ and the right-hand side is $3/10$. -/
theorem errata_thm1_literal_bound_counterexample :
    ∃ (fComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (M tildeB T D D' : ℕ) (ρ : ℕ → ℝ) (η μRate L V σ α : ℝ)
      (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
      (rM : ℕ → Fin M → ℕ → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin M → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ) (idx : ℕ → Fin M → ℕ → Unit → Fin 1)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin 1)),
      0 < M ∧ 0 < tildeB ∧ 0 < T ∧ 0 < D' ∧ (∀ t, 0 < ρ t) ∧ 0 < η ∧ 1 < μRate ∧
      IsMinOn (empiricalObj fComp) Set.univ vStar ∧ Assumption1Smooth L (empiricalObj fComp) ∧
      Assumption2MaskSampleIndep μ ℱ M tildeB idx wM ∧
      Assumption3MaskCondPosDef μ ℱ M tildeB wM S α ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp V σ ∧
      Assumption5BoundedDelays ℱ M tildeB D D' a τ rM ∧
      Assumption6SamplesIndepUniform μ ℱ M tildeB idx ∧
      (∀ i : Fin 1, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i))) ∧
      (∀ t : ℕ, (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
        (∑ k ∈ Finset.Icc 1 D', ρ (t + k)) ≤ 1 ∧
        (M : ℝ) ^ 2 * (tildeB : ℝ) ^ 2 * η ^ 2 * L ^ 2 * ρ t * (D' : ℝ) *
        (∑ k ∈ Finset.Icc 1 D', ρ (t + 1 + k)) ≤ 1) ∧
      0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1) ∧
      (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ ≤
        μRate ∧
      ¬ ((∑ t ∈ Finset.range T, ρ t)⁻¹ * ∑ t ∈ Finset.range T, ρ t * ∫ ω,
            ‖gradient (empiricalObj fComp)
              (dpsgdMasterSeq fComp ρ η tildeB a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ ≤
        2 * (empiricalObj fComp v₀ - empiricalObj fComp vStar) /
            ((M : ℝ) * tildeB * η * α * ∑ t ∈ Finset.range T, ρ t) +
          (η ^ 2 * L ^ 2 / ((tildeB : ℝ) * ∑ t ∈ Finset.range T, ρ t)) *
            ∑ t ∈ Finset.range T, ρ t *
              (V ^ 2 * ((∑ b ∈ Finset.range tildeB, μRate * (μRate ^ b - 1) / (μRate - 1)) +
                  (tildeB : ℝ) * (μRate * (μRate ^ D - 1) / (μRate - 1))) +
                (M : ℝ) * (tildeB : ℝ) ^ 2 * σ ^ 2 * ∑ j ∈ Finset.Ico (t - D') t, (ρ j) ^ 2) +
          (L * η * V ^ 2 / (α * ∑ t ∈ Finset.range T, ρ t)) *
            ∑ t ∈ Finset.range T, (ρ t) ^ 2) := by
  obtain ⟨h1, h4, hcomp⟩ := cosComp_assumptions14
  obtain ⟨h2, h3, h5, h6⟩ := dirac_assumptions2356 100 1 0 1
  obtain ⟨hfv0, _, hgv0⟩ := cosComp_v₀Pi_vals
  let ρ : ℕ → ℝ := fun t ↦ if t = 0 then 2 else 1 / 100
  refine ⟨cosComp, Measure.dirac (), inferInstance, constFiltration,
    100, 1, 1, 0, 1, ρ, 1 / 20, 2, 1, 1, 0, 1,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 0, 1, v₀Pi, 0,
    by omega, by omega, by omega, by omega, fun t ↦ by by_cases ht : t = 0 <;> simp [ρ, ht],
    by norm_num, by norm_num, isMinOn_cosObj_zero, h1, h2, h3, h4, h5, h6, hcomp,
    ?_, by norm_num, by norm_num, ?_⟩
  · intro t; rw [show Finset.Icc 1 1 = ({1} : Finset ℕ) from rfl, Finset.sum_singleton]
    by_cases ht : t = 0 <;> simp [ρ, ht] <;> norm_num
  · rw [hfv0]
    simp only [Finset.sum_range_one, dpsgdMasterSeq_zero, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hgv0, ρ, ↓reduceIte]
    norm_num

/-- **Positive random-mask variance at $\sigma = 0$** (`DPSGD_main.tex`, Eq. `\label{proof_10}`,
line 665): under Assumptions 1–6 with $\sigma = 0$ ($n = 1$, $f(x) = 1 - \cos(x_0)$) and
independent Bernoulli($1/2$) write masks $S_{t,m,b} \in \{0, I_1\}$ ($S = \frac{1}{2} I_1$,
$\alpha = 1/2$), at $v_0 = (\pi/2)e_0$ we have $\|\nabla f(v_0)\|^2 = 1$ and
$\mathbb{E}\|S_{0,0,0}\nabla f_0(v_0) - S\nabla f(v_0)\|^2 = \frac{1}{4}\|\nabla f(v_0)\|^2 > 0$. -/
theorem errata_thm1_random_mask_variance_pos :
    ∃ (fComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (μ : Measure ((ℕ × Fin 1 × ℕ) → Fin 2)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (a : ℕ → ℕ) (τ : ℕ → Fin 1 → ℕ)
      (rM : ℕ → Fin 1 → ℕ → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (idx : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Fin 1)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ : EuclideanSpace ℝ (Fin 1)),
      Assumption1Smooth 1 (empiricalObj fComp) ∧ Assumption2MaskSampleIndep μ ℱ 1 1 idx wM ∧
      Assumption3MaskCondPosDef μ ℱ 1 1 wM S (1 / 2) ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp 1 0 ∧
      Assumption5BoundedDelays ℱ 1 1 0 0 a τ rM ∧ Assumption6SamplesIndepUniform μ ℱ 1 1 idx ∧
      ‖gradient (empiricalObj fComp) v₀‖ ^ 2 = 1 ∧
      ∫ ω, ‖Matrix.toEuclideanLin (wM 0 0 0 ω) (gradient (fComp 0) v₀) -
          Matrix.toEuclideanLin S (gradient (empiricalObj fComp) v₀)‖ ^ 2 ∂μ =
        (1 / 4) * ‖gradient (empiricalObj fComp) v₀‖ ^ 2 := by
  obtain ⟨h1, h4, _⟩ := cosComp_assumptions14
  obtain ⟨_, hge0, hgv0⟩ := cosComp_v₀Pi_vals
  let wMask : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun t m b ω ↦ if ω (t, m, b) = 0 then 0 else 1
  let idx : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Fin 1 := fun _ _ _ _ ↦ 0
  let S : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have hindep_bot : ∀ (t : ℕ) (m : Fin 1) (b : ℕ)
      (m2 : MeasurableSpace ((ℕ × Fin 1 × ℕ) → Fin 2)),
      ProbabilityTheory.Indep (MeasurableSpace.comap (idx t m b) ⊤) m2 (stepProdMeas 1) := by
    intro _ _ _ m2
    rw [comap_const_eq_bot, ProbabilityTheory.Indep_iff]; intro t₁ _ ht₁ _
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht₁ with rfl | rfl <;> simp
  refine ⟨cosComp, stepProdMeas 1, inferInstance, stepFiltration 1 1,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, wMask, idx, S, v₀Pi, h1,
    assumption2MaskSampleIndep_iff.mpr
      ⟨fun _ _ _ _ _ _ ↦ ProbabilityTheory.indepFun_const_right _ (0 : Fin 1),
        fun t m b _ ↦ hindep_bot t m b _⟩,
    ?_, h4, assumption5BoundedDelays_iff.mpr ⟨fun _ ↦ ⟨le_rfl, by simp⟩,
      fun _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ _ ↦ measurable_const⟩, ?_, hgv0, ?_⟩
  · rw [assumption3MaskCondPosDef_iff]
    refine ⟨fun t m b ω ↦ by dsimp only [wMask]; split_ifs; exacts [isBinaryDiag_zero,
      isBinaryDiag_one], fun t m b hb ↦ ((measurable_of_finite (fun c : Fin 2 ↦
        (if c = 0 then 0 else 1 : Matrix (Fin 1) (Fin 1) ℝ))).comp
        (Measurable.of_comap_le le_rfl)).mono (coordMeas_le_stepFiltration_succ t m hb) le_rfl,
      Matrix.isDiag_one.smul _, Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2),
      by norm_num, fun _ ↦ by simp [S]; norm_num, fun t m b _ k l ↦ ?_⟩
    rw [Fin.eq_zero k, Fin.eq_zero l]
    have hcoord : Measurable[coordMeas 1 (t, m, b)]
        (fun ω : (ℕ × Fin 1 × ℕ) → Fin 2 ↦ ω (t, m, b)) := Measurable.of_comap_le le_rfl
    have hsm : StronglyMeasurable[coordMeas 1 (t, m, b)]
        (fun ω : (ℕ × Fin 1 × ℕ) → Fin 2 ↦ wMask t m b ω 0 0) :=
      ((measurable_of_finite (fun c : Fin 2 ↦
        ((if c = 0 then 0 else 1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0))).comp hcoord).stronglyMeasurable
    have heq : (fun ω : (ℕ × Fin 1 × ℕ) → Fin 2 ↦ wMask t m b ω 0 0) =
        Set.indicator {ω | ω (t, m, b) = 1} (fun _ ↦ (1 : ℝ)) := by
      ext ω; dsimp only [wMask]; rcases fin2_eq_zero_or_one (ω (t, m, b)) with h | h <;> simp [h]
    have hms : MeasurableSet {ω : (ℕ × Fin 1 × ℕ) → Fin 2 | ω (t, m, b) = 1} :=
      (measurableSet_singleton (1 : Fin 2)).preimage (measurable_pi_apply (t, m, b))
    have hint : ∫ ω, wMask t m b ω 0 0 ∂(stepProdMeas 1) = S 0 0 := by
      rw [heq, integral_indicator hms, setIntegral_const, smul_eq_mul, mul_one,
        stepProdMeas_real_eq_half]; simp [S]
    exact (condExp_indep_eq (coordMeas_le 1 (t, m, b))
      ((stepFiltration 1 1).le (dpsgdStepIdx 1 1 t m b)) hsm
      (indep_coord_stepFiltration t m)).trans (EventuallyEq.of_eq (funext fun _ ↦ hint))
  · rw [assumption6SamplesIndepUniform_iff]
    refine ⟨ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ × Fin 1 × ℕ ↦ unifFin2)
        (X := fun _ _ ↦ (0 : Fin 1)) (fun _ ↦ measurable_const),
      fun _ _ _ i₀ ↦ ?_, fun _ _ _ _ ↦ measurable_const, fun t m b _ ↦ hindep_bot t m b _⟩
    obtain rfl : i₀ = 0 := Subsingleton.elim _ _; simp [idx, Measure.real]
  · have hgf : gradient (empiricalObj cosComp) v₀Pi = e₀ := by rw [empiricalObj_cosComp]; exact hge0
    have hSe : Matrix.toEuclideanLin S e₀ = (1 / 2 : ℝ) • e₀ := by
      ext k; rw [toEuclideanLin_apply_of_isDiag (Matrix.isDiag_one.smul _)]; dsimp only [S]; simp
    have hpt : ∀ ω, ‖Matrix.toEuclideanLin (wMask 0 0 0 ω) e₀ - (1 / 2 : ℝ) • e₀‖ ^ 2 = 1 / 4 := by
      intro ω; dsimp only [wMask]
      rcases fin2_eq_zero_or_one (ω (0, 0, 0)) with h | h <;> rw [h]
      · simp [norm_smul, norm_e₀]; norm_num
      · have hsub : e₀ - (1 / 2 : ℝ) • e₀ = (1 / 2 : ℝ) • e₀ := by ext k; simp; ring
        have hite : (if (1 : Fin 2) = 0 then (0 : Matrix (Fin 1) (Fin 1) ℝ) else 1) = 1 :=
          ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)
        rw [hite, toEuclideanLin_one, hsub, norm_smul, norm_e₀]; norm_num
    change ∫ ω, ‖Matrix.toEuclideanLin (wMask 0 0 0 ω) (gradient cosObj v₀Pi) -
      Matrix.toEuclideanLin S (gradient (empiricalObj cosComp) v₀Pi)‖ ^ 2 ∂stepProdMeas 1 = _
    rw [hge0, hgf, hSe]
    simp_rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul, norm_e₀]; norm_num

/-! ### Corollary 1 and Section 3.4 counterexamples (`DPSGD_main.tex`, lines 345–365) -/

/-- **Impossibility of Eq. `\label{proof_66}` with positive denominator for $0 < \mu < 1$**
(`DPSGD_main.tex`, Corollary 1, line 350 vs Eq. `\label{proof_66}`, line 330): whenever $0 < \mu <
1$, $\eta \ge 0$, $L > 0$, and the denominator in Eq. `\label{proof_66}` is positive, its
reciprocal is at least $1 > \mu$. -/
theorem errata_cor1_mu_lt_one_impossible {μRate η L : ℝ} {D : ℕ}
    (hμ0 : 0 < μRate) (hμ1 : μRate < 1) (hη : 0 ≤ η) (hL : 0 < L)
    (hden : 0 < 1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1)) :
    μRate <
      (1 - η - 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1))⁻¹ := by
  have hpow : μRate ^ (D + 1) ≤ 1 := pow_le_one₀ hμ0.le hμ1.le
  have hdiv_nn : 0 ≤ (μRate ^ (D + 1) - 1) / (μRate - 1) :=
    div_nonneg_of_nonpos (by linarith) (by linarith)
  have hterm_nn : 0 ≤ 9 * η * ((D + 1 : ℕ) : ℝ) * L ^ 2 * (μRate ^ (D + 1) - 1) / (μRate - 1) := by
    rw [mul_div_assoc]; exact mul_nonneg (by positivity) hdiv_nn
  exact hμ1.trans_le ((one_le_inv₀ hden).mpr (by linarith))

/-- **Counterexample to the literal rate bound of Corollary 1** (`DPSGD_main.tex`,
Eqs. `\label{proof_188}`–`\label{proof_200}`, lines 345–358): on $f(x) = 1 - \cos(x_0)$ with
$v_0 = (\pi/2)e_0$, $v_* = 0$, $L = 1$, $V = 1$, $\sigma = 0$, $\alpha = 1$, $\mu = 1/2$,
$D = D' = 0$, $M = 1$, $\tilde B = 1000$, and $T = 1$, all hypotheses of Corollary 1 hold, yet
the left-hand side of Eq. `\label{proof_200}` is $1 > 12 / \sqrt{1000}$. -/
theorem errata_cor1_literal_bound_counterexample :
    ∃ (fComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (M tildeB T D D' : ℕ) (ρ : ℕ → ℝ) (η μRate L V σ α A : ℝ)
      (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
      (rM : ℕ → Fin M → ℕ → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin M → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ) (idx : ℕ → Fin M → ℕ → Unit → Fin 1)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin 1)),
      0 < M ∧ 0 < tildeB ∧ 0 < T ∧ 0 < V ∧ 0 < μRate ∧ μRate < 1 ∧ 0 < η ∧ (∀ t, ρ t = η) ∧
      A = L * V ^ 2 * (1 / α + 1 / α ^ 2 + 2 * L * μRate / ((1 - μRate) * α)) ∧
      η ^ 2 = Real.sqrt (empiricalObj fComp v₀ - empiricalObj fComp vStar) /
        (A * α * Real.sqrt ((T : ℝ) * M * tildeB)) ∧
      IsMinOn (empiricalObj fComp) Set.univ vStar ∧ Assumption1Smooth L (empiricalObj fComp) ∧
      Assumption2MaskSampleIndep μ ℱ M tildeB idx wM ∧
      Assumption3MaskCondPosDef μ ℱ M tildeB wM S α ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp V σ ∧
      Assumption5BoundedDelays ℱ M tildeB D D' a τ rM ∧
      Assumption6SamplesIndepUniform μ ℱ M tildeB idx ∧
      max ((M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 *
          (empiricalObj fComp v₀ - empiricalObj fComp vStar) / (A ^ 2 * α ^ 2))
        ((empiricalObj fComp v₀ - empiricalObj fComp vStar) *
          (μRate * (μRate - 1) +
            9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
          ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8)) ≤ (T : ℝ) ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
            ‖gradient (empiricalObj fComp)
              (dpsgdMasterSeq fComp ρ η tildeB a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ ≤
        3 * A * Real.sqrt ((empiricalObj fComp v₀ - empiricalObj fComp vStar) /
          ((T : ℝ) * M * tildeB))) := by
  obtain ⟨h1, h4, _⟩ := cosComp_assumptions14
  obtain ⟨h2, h3, h5, h6⟩ := dirac_assumptions2356 1 1000 0 0
  obtain ⟨hfv0, _, hgv0⟩ := cosComp_v₀Pi_vals
  let η : ℝ := Real.sqrt (1 / (4 * Real.sqrt 1000))
  refine ⟨cosComp, Measure.dirac (), inferInstance, constFiltration,
    1, 1000, 1, 0, 0, fun _ ↦ η, η, 1 / 2, 1, 1, 0, 1, 4,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 0, 1, v₀Pi, 0,
    by omega, by omega, by omega, zero_lt_one, by norm_num, by norm_num, by dsimp [η]; positivity,
    fun _ ↦ rfl, by norm_num, ?_, isMinOn_cosObj_zero, h1, h2, h3, h4, h5, h6,
    by rw [hfv0]; norm_num, ?_⟩
  · rw [hfv0, Real.sqrt_one]
    simpa [η] using Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (4 * Real.sqrt 1000))
  · rw [hfv0]
    simp only [Finset.sum_range_one, dpsgdMasterSeq_zero, integral_const, probReal_univ,
      smul_eq_mul, one_mul, hgv0, Nat.cast_one, inv_one, Nat.cast_ofNat]
    intro hle
    have hsq : (12 * Real.sqrt (1 / 1000 : ℝ)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq]

/-- **Counterexample to the $T = 1$ specialization remark in Section 3.4** (`DPSGD_main.tex`,
line 365): on $f(x) = 1 - \cos(x_0)$ at $v_0 = (\pi/2)e_0$ with $M = 1$, $D' = 0$, and $T = 1$,
for every $C > 0$, every $p, B$ with $C^2 < p B$, and every step size $\eta, \rho$, the outer
ergodic average equals $\|\nabla f(v_0)\|^2 = 1 > C / \sqrt{p B}$. -/
theorem errata_sec34_T_eq_one_counterexample :
    ∃ (fComp : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (μ : Measure Unit) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (a : ℕ → ℕ) (τ : ℕ → Fin 1 → ℕ)
      (rM : ℕ → Fin 1 → ℕ → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin 1 → ℕ → Unit → Matrix (Fin 1) (Fin 1) ℝ) (idx : ℕ → Fin 1 → ℕ → Unit → Fin 1)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin 1)),
      IsMinOn (empiricalObj fComp) Set.univ vStar ∧ Assumption1Smooth 1 (empiricalObj fComp) ∧
      (∀ C : ℝ, 0 < C → ∃ p B : ℕ, 0 < p ∧ 0 < B ∧ C ^ 2 < (p : ℝ) * B) ∧
      ∀ (C : ℝ), 0 < C → ∀ (p B : ℕ), C ^ 2 < (p : ℝ) * B →
        Assumption2MaskSampleIndep μ ℱ 1 (p * B) idx wM ∧
        Assumption3MaskCondPosDef μ ℱ 1 (p * B) wM S 1 ∧
        Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp 1 0 ∧
        Assumption5BoundedDelays ℱ 1 (p * B) 0 0 a τ rM ∧
        Assumption6SamplesIndepUniform μ ℱ 1 (p * B) idx ∧
        ∀ (ρ : ℕ → ℝ) (η : ℝ),
          (1 : ℝ)⁻¹ * ∑ t ∈ Finset.range 1, ∫ ω,
              ‖gradient (empiricalObj fComp)
                (dpsgdMasterSeq fComp ρ η (p * B) a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ = 1 ∧
          C / Real.sqrt ((p : ℝ) * B) <
            (1 : ℝ)⁻¹ * ∑ t ∈ Finset.range 1, ∫ ω,
              ‖gradient (empiricalObj fComp)
                (dpsgdMasterSeq fComp ρ η (p * B) a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ := by
  obtain ⟨h1, h4, _⟩ := cosComp_assumptions14
  obtain ⟨_, _, hgv0⟩ := cosComp_v₀Pi_vals
  refine ⟨cosComp, Measure.dirac (), inferInstance, constFiltration,
    id, fun _ _ ↦ 0, fun _ _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 1, fun _ _ _ _ ↦ 0, 1, v₀Pi, 0,
    isMinOn_cosObj_zero, h1, fun C _ ↦ ⟨1, Nat.floor (C ^ 2) + 1, zero_lt_one, Nat.succ_pos _,
      by simp only [Nat.cast_one, one_mul, Nat.cast_add]; exact Nat.lt_floor_add_one (C ^ 2)⟩, ?_⟩
  intro C hC p B hpB
  obtain ⟨h2, h3, h5, h6⟩ := dirac_assumptions2356 1 (p * B) 0 0
  refine ⟨h2, h3, h4, h5, h6, fun ρ η ↦ ?_⟩
  simp only [Finset.sum_range_one, dpsgdMasterSeq_zero, integral_const, probReal_univ,
    smul_eq_mul, one_mul, hgv0, inv_one, true_and]
  have hpB_pos : 0 < (p : ℝ) * B := lt_trans (sq_pos_of_pos hC) hpB
  rw [div_lt_one (Real.sqrt_pos.mpr hpB_pos), ← Real.sqrt_sq hC.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg C) hpB

private noncomputable def scaledCosObj (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 1000 : ℝ) * cosObj x

private noncomputable def scaledCosComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if i = 0 then scaledCosObj x + (1 / 1000 : ℝ) * Real.sin (x.ofLp 0)
  else scaledCosObj x - (1 / 1000 : ℝ) * Real.sin (x.ofLp 0)

private lemma hasFDerivAt_scaledCosObj (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt scaledCosObj (innerSL ℝ (((1 / 1000 : ℝ) * Real.sin (x.ofLp 0)) • e₀)) x := by
  have hm := (hasFDerivAt_cosObj x).const_mul (1 / 1000 : ℝ)
  change HasFDerivAt scaledCosObj _ x at hm
  rwa [← map_smul, smul_smul] at hm

private lemma gradient_scaledCosObj (x : EuclideanSpace ℝ (Fin 1)) :
    gradient scaledCosObj x = ((1 / 1000 : ℝ) * Real.sin (x.ofLp 0)) • e₀ :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_scaledCosObj x)).gradient

private lemma hasFDerivAt_scaledCosComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (scaledCosComp i)
      (innerSL ℝ (((1 / 1000 : ℝ) *
        (Real.sin (x.ofLp 0) + (if i = 0 then (1 : ℝ) else -1) * Real.cos (x.ofLp 0))) • e₀))
      x := by
  have hs : HasDerivAt (fun t : ℝ ↦ (1 / 1000 : ℝ) * Real.sin t)
      ((1 / 1000 : ℝ) * Real.cos (x.ofLp 0)) (x.ofLp 0) :=
    (Real.hasDerivAt_sin (x.ofLp 0)).const_mul (1 / 1000 : ℝ)
  have hds := hs.comp_hasFDerivAt x (hasFDerivAt_ofLp0 x)
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · have hcomp : scaledCosComp 0 =
        fun y ↦ scaledCosObj y + ((fun t : ℝ ↦ (1 / 1000 : ℝ) * Real.sin t) ∘ fun y ↦ y.ofLp 0) y :=
      funext fun y ↦ by simp [scaledCosComp]
    have hadd := (hasFDerivAt_scaledCosObj x).fun_add hds
    rw [← hcomp, ← map_smul, ← map_add] at hadd
    have heq : ((1 / 1000 : ℝ) * Real.sin (x.ofLp 0)) • e₀ +
          ((1 / 1000 : ℝ) * Real.cos (x.ofLp 0)) • e₀ =
        ((1 / 1000 : ℝ) * (Real.sin (x.ofLp 0) +
          (if (0 : Fin 2) = 0 then (1 : ℝ) else -1) * Real.cos (x.ofLp 0))) • e₀ := by
      simp only [↓reduceIte, one_mul, ← add_smul, mul_add]
    rwa [heq] at hadd
  · have hcomp : scaledCosComp 1 =
        fun y ↦ scaledCosObj y - ((fun t : ℝ ↦ (1 / 1000 : ℝ) * Real.sin t) ∘ fun y ↦ y.ofLp 0) y :=
      funext fun y ↦ by simp [scaledCosComp]
    have hsub := (hasFDerivAt_scaledCosObj x).fun_sub hds
    rw [← hcomp, ← map_smul, ← map_sub] at hsub
    have heq : ((1 / 1000 : ℝ) * Real.sin (x.ofLp 0)) • e₀ -
          ((1 / 1000 : ℝ) * Real.cos (x.ofLp 0)) • e₀ =
        ((1 / 1000 : ℝ) * (Real.sin (x.ofLp 0) +
          (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) * Real.cos (x.ofLp 0))) • e₀ := by
      simp only [Fin.reduceEq, ↓reduceIte, neg_one_mul]
      rw [← sub_smul, ← mul_sub, sub_eq_add_neg]
    rwa [heq] at hsub

private lemma gradient_scaledCosComp (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (scaledCosComp i) x =
      ((1 / 1000 : ℝ) * (Real.sin (x.ofLp 0) +
        (if i = 0 then (1 : ℝ) else -1) * Real.cos (x.ofLp 0))) • e₀ :=
  (hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_scaledCosComp i x)).gradient

private lemma empiricalObj_scaledCosComp : empiricalObj scaledCosComp = scaledCosObj := by
  ext x; rw [empiricalObj_apply, Fin.sum_univ_two]; simp [scaledCosComp]; ring

private lemma hasLipschitzGrad_scaledCosObj :
    TauCeti.HasLipschitzGrad (1 / 500) scaledCosObj (gradient scaledCosObj) := by
  refine ⟨by norm_num, fun x ↦ gradient_scaledCosObj x ▸ hasFDerivAt_scaledCosObj x, fun x y ↦ ?_⟩
  rw [gradient_scaledCosObj, gradient_scaledCosObj, ← sub_smul, norm_smul, norm_e₀, mul_one,
    Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
  have hsq : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
  have hxy : |x.ofLp 0 - y.ofLp 0| = ‖x - y‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsin : |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ ‖x - y‖ :=
    (Real.abs_sin_sub_sin_le _ _).trans_eq hxy
  linarith [norm_nonneg (x - y)]

private lemma hasLipschitzGrad_scaledCosComp (i : Fin 2) :
    TauCeti.HasLipschitzGrad (1 / 500) (scaledCosComp i) (gradient (scaledCosComp i)) := by
  refine ⟨by norm_num, fun x ↦ gradient_scaledCosComp i x ▸ hasFDerivAt_scaledCosComp i x,
    fun x y ↦ ?_⟩
  rw [gradient_scaledCosComp, gradient_scaledCosComp, ← sub_smul, norm_smul, norm_e₀, mul_one,
    Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
  let sgn : ℝ := if i = 0 then (1 : ℝ) else -1
  have hsgn : |sgn| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
  have hsq : ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs, sq_abs]
  have hxy : |x.ofLp 0 - y.ofLp 0| = ‖x - y‖ := by
    rw [← Real.sqrt_sq_eq_abs, ← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff : |(Real.sin (x.ofLp 0) + sgn * Real.cos (x.ofLp 0)) -
      (Real.sin (y.ofLp 0) + sgn * Real.cos (y.ofLp 0))| ≤ 2 * ‖x - y‖ := by
    rw [show (Real.sin (x.ofLp 0) + sgn * Real.cos (x.ofLp 0)) -
        (Real.sin (y.ofLp 0) + sgn * Real.cos (y.ofLp 0)) =
        (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) +
          sgn * (Real.cos (x.ofLp 0) - Real.cos (y.ofLp 0)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hsgn, one_mul]
    linarith [Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0),
      Real.abs_cos_sub_cos_le (x.ofLp 0) (y.ofLp 0), hxy]
  linarith

/-- **Counterexample to `3 A √(Δ / (T M tildeB))` when `A < 1`** (`DPSGD_main.tex`, Corollary 1,
Eq. `\label{proof_200}` line 357 and Eq. `\label{proof_20}` line 717): even when $\mu = 2 > 1$,
componentwise smoothness holds ($L = V = 1/500$, $\sigma = 1/1000$), `A = dpsgdEqualLrConst` holds
($A = 2 \times 10^{-8} < 1$), and all repaired $T$ thresholds hold ($T = 2$), the ergodic bound
with constant $3A$ fails while the repaired constant $(2A + 1)$ succeeds. -/
theorem errata_cor1_small_A_counterexample :
    ∃ (fComp : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (μ : Measure ((ℕ × Fin 1 × ℕ) → Fin 2)) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ inferInstance) (M tildeB T D D' : ℕ) (η μRate L V σ α A : ℝ)
      (a : ℕ → ℕ) (τ : ℕ → Fin M → ℕ)
      (rM : ℕ → Fin M → ℕ → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (wM : ℕ → Fin M → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ)
      (idx : ℕ → Fin M → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Fin 2)
      (S : Matrix (Fin 1) (Fin 1) ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin 1)),
      0 < M ∧ 0 < tildeB ∧ 0 < T ∧ 0 < V ∧ α ≤ 1 ∧ 1 < μRate ∧ A < 1 ∧
      A = dpsgdEqualLrConst tildeB α V σ L μRate ∧
      η = Real.sqrt (Real.sqrt (empiricalObj fComp v₀ - empiricalObj fComp vStar) /
        (A * α * Real.sqrt ((T : ℝ) * M * tildeB))) ∧
      IsMinOn (empiricalObj fComp) Set.univ vStar ∧ Assumption1Smooth L (empiricalObj fComp) ∧
      Assumption2MaskSampleIndep μ ℱ M tildeB idx wM ∧
      Assumption3MaskCondPosDef μ ℱ M tildeB wM S α ∧
      Assumption4UnbiasedBoundedGrad (empiricalObj fComp) fComp V σ ∧
      Assumption5BoundedDelays ℱ M tildeB D D' a τ rM ∧
      Assumption6SamplesIndepUniform μ ℱ M tildeB idx ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad L (fComp i) (gradient (fComp i))) ∧
      16 * (M : ℝ) * tildeB * L ^ 2 * (empiricalObj fComp v₀ - empiricalObj fComp vStar) /
        (A ^ 2 * α ^ 2) ≤ T ∧
      8 * (M : ℝ) * tildeB * L ^ 2 * (D' : ℝ) ^ 2 *
        (empiricalObj fComp v₀ - empiricalObj fComp vStar) / (A ^ 2 * α ^ 2) ≤ T ∧
      (empiricalObj fComp v₀ - empiricalObj fComp vStar) * (μRate * (μRate - 1) +
        9 * L ^ 2 * μRate * ((D + 1 : ℕ) : ℝ) * (μRate ^ (D + 1) - 1)) ^ 4 /
        ((M : ℝ) * tildeB * A ^ 2 * α ^ 2 * (μRate - 1) ^ 8) ≤ T ∧
      ¬ ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω,
            ‖gradient (empiricalObj fComp)
              (dpsgdMasterSeq fComp (fun _ ↦ η) η tildeB a τ rM wM idx v₀ t ω)‖ ^ 2 ∂μ ≤
        3 * A * Real.sqrt ((empiricalObj fComp v₀ - empiricalObj fComp vStar) /
          ((T : ℝ) * M * tildeB))) := by
  let idx : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Fin 2 := fun t m b ω ↦ ω (t, m, b)
  let rM : ℕ → Fin 1 → ℕ → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ _ _ _ ↦ 1
  let wM : ℕ → Fin 1 → ℕ → ((ℕ × Fin 1 × ℕ) → Fin 2) → Matrix (Fin 1) (Fin 1) ℝ :=
    fun _ _ _ _ ↦ 1
  let v₀ : EuclideanSpace ℝ (Fin 1) := (2 / 10 ^ 7 : ℝ) • e₀
  have hv0 : v₀.ofLp 0 = 2 / 10 ^ 7 := by simp [v₀, e₀_ofLp]
  have hmin : IsMinOn (empiricalObj scaledCosComp) Set.univ 0 := by
    intro x _; change empiricalObj scaledCosComp 0 ≤ empiricalObj scaledCosComp x
    rw [empiricalObj_scaledCosComp, scaledCosObj, scaledCosObj]
    simp only [cosObj, PiLp.zero_apply, Real.cos_zero, sub_self, mul_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _))
  have h1 : Assumption1Smooth (1 / 500) (empiricalObj scaledCosComp) := by
    rw [assumption1Smooth_iff, empiricalObj_scaledCosComp]
    exact ⟨by norm_num, hasLipschitzGrad_scaledCosObj⟩
  have h4 : Assumption4UnbiasedBoundedGrad (empiricalObj scaledCosComp) scaledCosComp
      (1 / 500) (1 / 1000) := by
    rw [assumption4UnbiasedBoundedGrad_iff]
    refine ⟨by omega, by norm_num, by norm_num,
      fun i ↦ ⟨fun x ↦ (hasFDerivAt_scaledCosComp i x).differentiableAt,
        (hasLipschitzGrad_scaledCosComp i).continuous_grad⟩,
      fun x ↦ gradient_empiricalObj fun i ↦ (hasFDerivAt_scaledCosComp i x).differentiableAt,
      fun i x ↦ ?_, fun x ↦ ?_⟩
    · rw [gradient_scaledCosComp, norm_smul, norm_e₀, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
      have hbd : |Real.sin (x.ofLp 0) + (if i = 0 then (1 : ℝ) else -1) * Real.cos (x.ofLp 0)| ≤
          2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, show |(if i = 0 then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num, one_mul]
        linarith [Real.abs_sin_le_one (x.ofLp 0), Real.abs_cos_le_one (x.ofLp 0)]
      linarith
    · rw [empiricalObj_scaledCosComp, Fin.sum_univ_two]
      have hterm : ∀ i : Fin 2,
          ‖gradient (scaledCosComp i) x - gradient scaledCosObj x‖ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
        fun i ↦ by
          rw [gradient_scaledCosComp, gradient_scaledCosObj, ← sub_smul, norm_smul, norm_e₀,
            mul_one, Real.norm_eq_abs]
          have heq : (1 / 1000 : ℝ) * (Real.sin (x.ofLp 0) +
              (if i = 0 then (1 : ℝ) else -1) * Real.cos (x.ofLp 0)) -
              (1 / 1000 : ℝ) * Real.sin (x.ofLp 0) =
              ((1 / 1000 : ℝ) * (if i = 0 then (1 : ℝ) else -1)) * Real.cos (x.ofLp 0) := by ring
          rw [heq, abs_mul, abs_mul,
            show |(if i = 0 then (1 : ℝ) else -1)| = 1 by split_ifs <;> norm_num,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000), mul_one, mul_pow, sq_abs]
          nlinarith [Real.cos_sq_le_one (x.ofLp 0)]
      linarith [hterm 0, hterm 1]
  have h2 : Assumption2MaskSampleIndep (stepProdMeas 1) (stepFiltration 1 1) 1 1 idx wM :=
    assumption2MaskSampleIndep_iff.mpr
      ⟨fun _ _ _ _ _ _ ↦ ProbabilityTheory.indepFun_const_left (1 : Matrix (Fin 1) (Fin 1) ℝ) _,
        fun t m _ _ ↦ by
          rw [comap_const_eq_bot, sup_bot_eq]; exact indep_coord_stepFiltration t m⟩
  have h3 : Assumption3MaskCondPosDef (stepProdMeas 1) (stepFiltration 1 1) 1 1 wM 1 1 :=
    assumption3MaskCondPosDef_iff.mpr ⟨fun _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ ↦ measurable_const, Matrix.isDiag_one, Matrix.PosDef.one, zero_lt_one,
      fun _ ↦ by simp,
      fun _ _ _ _ _ _ ↦ EventuallyEq.of_eq (condExp_const ((stepFiltration 1 1).le _) _)⟩
  have h5 : Assumption5BoundedDelays (stepFiltration 1 1) 1 1 0 0 id (fun _ _ ↦ 0) rM :=
    assumption5BoundedDelays_iff.mpr ⟨fun _ ↦ ⟨le_rfl, by simp⟩,
      fun _ _ ↦ ⟨Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ _ _ ↦ isBinaryDiag_one,
      fun _ _ _ _ _ ↦ measurable_const⟩
  have h6 : Assumption6SamplesIndepUniform (stepProdMeas 1) (stepFiltration 1 1) 1 1 idx := by
    rw [assumption6SamplesIndepUniform_iff]
    refine ⟨iIndepFun_stepProd 1, fun t m b i₀ ↦ stepProdMeas_real_eq_half 1 (t, m, b) i₀,
      fun t m _ hb ↦ (Measurable.of_comap_le le_rfl).mono
        (coordMeas_le_stepFiltration_succ t m hb) le_rfl,
      fun t m _ _ ↦ indep_coord_stepFiltration t m⟩
  have hAeq : dpsgdEqualLrConst 1 1 (1 / 500) (1 / 1000) (1 / 500) 2 = 2 / 10 ^ 8 := by
    simp [dpsgdEqualLrConst_apply]; norm_num
  set A : ℝ := 2 / 10 ^ 8
  set Δ : ℝ := empiricalObj scaledCosComp v₀ - empiricalObj scaledCosComp 0
  have hcos_eq : 1 - Real.cos (2 / 10 ^ 7 : ℝ) = 2 * Real.sin (1 / 10 ^ 7 : ℝ) ^ 2 := by
    rw [show (2 / 10 ^ 7 : ℝ) = 1 / 10 ^ 7 + 1 / 10 ^ 7 by norm_num, Real.cos_add]
    linarith [Real.sin_sq_add_cos_sq (1 / 10 ^ 7 : ℝ)]
  have hΔ_eq : Δ = (2 / 1000 : ℝ) * Real.sin (1 / 10 ^ 7 : ℝ) ^ 2 := by
    dsimp only [Δ]
    rw [empiricalObj_scaledCosComp, scaledCosObj, scaledCosObj]
    simp only [cosObj, hv0, PiLp.zero_apply, Real.cos_zero, sub_self, mul_zero, sub_zero]
    rw [hcos_eq]; ring
  have hsin_hi : Real.sin (1 / 10 ^ 7 : ℝ) ≤ 1 / 10 ^ 7 := Real.sin_le (by norm_num)
  have hsin_lo : (9 / 10 : ℝ) * (1 / 10 ^ 7) ≤ Real.sin (1 / 10 ^ 7 : ℝ) := by
    have hs := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1 / 10 ^ 7)
    linarith
  have hsin_sq_lo : (81 / 10 ^ 16 : ℝ) ≤ Real.sin (1 / 10 ^ 7 : ℝ) ^ 2 := by
    have heq : (81 / 10 ^ 16 : ℝ) = ((9 / 10 : ℝ) * (1 / 10 ^ 7)) ^ 2 := by norm_num
    rw [heq]; exact pow_le_pow_left₀ (by norm_num) hsin_lo 2
  have hsin_sq_hi : Real.sin (1 / 10 ^ 7 : ℝ) ^ 2 ≤ (1 / 10 ^ 7 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hsin_hi 2
  have hΔ_lo : 162 / 10 ^ 19 ≤ Δ := by rw [hΔ_eq]; linarith
  have hΔ_hi : Δ ≤ 2 / 10 ^ 17 := by rw [hΔ_eq]; norm_num at hsin_sq_hi; linarith
  have hΔ_pos : 0 < Δ := by linarith
  set η : ℝ := Real.sqrt (Real.sqrt Δ / (A * 1 * Real.sqrt ((2 : ℝ) * 1 * 1)))
  have hη_pos : 0 < η := by dsimp only [η, A]; positivity
  have hη4_eq : η ^ 4 = Δ / (A ^ 2 * 2) := by
    dsimp only [η]
    rw [show (Real.sqrt (Real.sqrt Δ / (A * 1 * Real.sqrt ((2 : ℝ) * 1 * 1)))) ^ 4 =
        ((Real.sqrt (Real.sqrt Δ / (A * 1 * Real.sqrt ((2 : ℝ) * 1 * 1)))) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hΔ_pos.le, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hη_sq_lo : 1 / 8 ≤ η * η := by
    have h4 : (1 / 8 : ℝ) ^ 2 ≤ (η * η) ^ 2 := by
      rw [show (η * η) ^ 2 = η ^ 4 by ring, hη4_eq]
      dsimp only [A]; norm_num; linarith
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  have hη_sq_hi : η * η ≤ 1 / 4 := by
    have h4 : (η * η) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [show (η * η) ^ 2 = η ^ 4 by ring, hη4_eq]
      dsimp only [A]; norm_num; linarith
    exact (abs_le_of_sq_le_sq' h4 (by positivity)).2
  have hT1 : 16 * (1 : ℝ) * 1 * (1 / 500 : ℝ) ^ 2 * Δ / (A ^ 2 * 1 ^ 2) ≤ (2 : ℕ) := by
    dsimp only [A]; norm_num; linarith
  have hT3 : Δ * ((2 : ℝ) * (2 - 1) + 9 * (1 / 500 : ℝ) ^ 2 * 2 * ((0 + 1 : ℕ) : ℝ) *
      ((2 : ℝ) ^ (0 + 1) - 1)) ^ 4 /
      ((1 : ℝ) * 1 * A ^ 2 * 1 ^ 2 * (2 - 1) ^ 8) ≤ (2 : ℕ) := by
    dsimp only [A]; norm_num; linarith
  refine ⟨scaledCosComp, stepProdMeas 1, inferInstance, stepFiltration 1 1,
    1, 1, 2, 0, 0, η, 2, 1 / 500, 1 / 500, 1 / 1000, 1, A,
    id, fun _ _ ↦ 0, rM, wM, idx, 1, v₀, 0,
    by omega, by omega, by omega, by norm_num, le_rfl, by norm_num, by dsimp only [A]; norm_num,
    hAeq.symm, by dsimp only [η, Δ]; simp, hmin, h1, h2, h3, h4, h5, h6,
    hasLipschitzGrad_scaledCosComp, by simpa [Δ] using hT1, by simp,
    by simpa [Δ] using hT3, ?_⟩
  let vA : EuclideanSpace ℝ (Fin 1) := v₀ - (η * η) • gradient (scaledCosComp 0) v₀
  let vB : EuclideanSpace ℝ (Fin 1) := v₀ - (η * η) • gradient (scaledCosComp 1) v₀
  have hv1 : ∀ ω, dpsgdMasterSeq scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0)
      rM wM idx v₀ 1 ω = if ω (0, 0, 0) = 0 then vA else vB := fun ω ↦ by
    have hsub := dpsgdMasterSeq_succ_sub scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0)
      rM wM idx v₀ 0 ω
    rw [dpsgdMasterSeq_zero, Fin.sum_univ_one, Finset.sum_range_one] at hsub
    have hr0 : dpsgdWorkerRead scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0)
        rM wM idx v₀ 0 0 0 ω = v₀ := by
      rw [dpsgdWorkerRead_zero, dpsgdWorkerWrite_zero _ _ _ _ _ _ _ _ _ (Nat.zero_le _) ω,
        dpsgdMasterSeq_zero]
    rw [hr0, show wM 0 0 0 ω = (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      toEuclideanLin_one] at hsub
    have hv1_eq : dpsgdMasterSeq scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0)
        rM wM idx v₀ 1 ω = v₀ - (η * η) • gradient (scaledCosComp (idx 0 0 0 ω)) v₀ := by
      rw [sub_eq_iff_eq_add.mp hsub, neg_smul, sub_eq_add_neg]; abel
    rw [hv1_eq]
    rcases fin2_eq_zero_or_one (idx 0 0 0 ω) with h | h <;> simp [idx, h, vA, vB]
  have hcos_v0 : 999 / 1000 ≤ Real.cos (2 / 10 ^ 7 : ℝ) ∧ Real.cos (2 / 10 ^ 7 : ℝ) ≤ 1 := by
    refine ⟨?_, Real.cos_le_one _⟩
    rw [show Real.cos (2 / 10 ^ 7 : ℝ) = 1 - 2 * Real.sin (1 / 10 ^ 7 : ℝ) ^ 2 by linarith]
    norm_num at hsin_sq_hi; linarith
  have hsin_v0 : 0 ≤ Real.sin (2 / 10 ^ 7 : ℝ) ∧ Real.sin (2 / 10 ^ 7 : ℝ) ≤ 1 :=
    ⟨Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.two_le_pi]),
      Real.sin_le_one _⟩
  have hg0_bd : 999 / 10 ^ 6 ≤ (gradient (scaledCosComp 0) v₀).ofLp 0 ∧
      (gradient (scaledCosComp 0) v₀).ofLp 0 ≤ 1 / 500 := by
    rw [gradient_scaledCosComp]; simp only [PiLp.smul_apply, smul_eq_mul, e₀_ofLp, mul_one,
      ↓reduceIte, one_mul, hv0]
    exact ⟨by linarith, by linarith⟩
  let y : ℝ := -(vA.ofLp 0)
  have hy_bd : 1 / 10 ^ 4 ≤ y ∧ y ≤ 1 / 2000 := by
    have hvA0 : y = (η * η) * (gradient (scaledCosComp 0) v₀).ofLp 0 - 2 / 10 ^ 7 := by
      dsimp only [y, vA]; simp [hv0]
    rw [hvA0]
    exact ⟨by nlinarith [hg0_bd.1, hη_sq_lo], by nlinarith [hg0_bd.2, hη_sq_hi]⟩
  have hy_sin : 9 / 10 ^ 5 ≤ Real.sin y := by
    have hs := Real.sin_gt_sub_cube (by linarith : 0 < y)
    have hy3 : y ^ 3 ≤ (1 / 2000) ^ 2 * y := by
      have hy2 : y ^ 2 ≤ (1 / 2000 : ℝ) ^ 2 := by nlinarith [hy_bd.1, hy_bd.2]
      nlinarith [hy_bd.1]
    linarith
  have hvA_grad : 81 / 10 ^ 16 ≤ ‖gradient (empiricalObj scaledCosComp) vA‖ ^ 2 := by
    rw [empiricalObj_scaledCosComp, gradient_scaledCosObj, norm_smul, norm_e₀, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 1000)]
    have heq_sin : |Real.sin (vA.ofLp 0)| = Real.sin y := by
      rw [show vA.ofLp 0 = -y from by dsimp only [y]; ring, Real.sin_neg, abs_neg,
        abs_of_nonneg (by linarith)]
    rw [heq_sin]
    have hprod : (9 / 10 ^ 8 : ℝ) ≤ (1 / 1000 : ℝ) * Real.sin y := by linarith
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10 ^ 8) hprod 2
    norm_num at hsq ⊢
    exact hsq
  let E₀ : Set ((ℕ × Fin 1 × ℕ) → Fin 2) := {ω | ω (0, 0, 0) = 0}
  let E₁ : Set ((ℕ × Fin 1 × ℕ) → Fin 2) := {ω | ω (0, 0, 0) = 1}
  have hE₀ : MeasurableSet E₀ :=
    (measurableSet_singleton (0 : Fin 2)).preimage (measurable_pi_apply (0, 0, 0))
  have hE₁ : MeasurableSet E₁ :=
    (measurableSet_singleton (1 : Fin 2)).preimage (measurable_pi_apply (0, 0, 0))
  have hint_eq : (fun ω ↦ ‖gradient (empiricalObj scaledCosComp)
      (dpsgdMasterSeq scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0) rM wM idx v₀ 1 ω)‖ ^ 2) =
      fun ω ↦ E₀.indicator (fun _ ↦ ‖gradient (empiricalObj scaledCosComp) vA‖ ^ 2) ω +
        E₁.indicator (fun _ ↦ ‖gradient (empiricalObj scaledCosComp) vB‖ ^ 2) ω := by
    ext ω; rw [hv1 ω]
    rcases fin2_eq_zero_or_one (ω (0, 0, 0)) with h | h <;> simp [E₀, E₁, h]
  have hint1 : ∫ ω, ‖gradient (empiricalObj scaledCosComp)
      (dpsgdMasterSeq scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0) rM wM idx v₀ 1 ω)‖ ^ 2
      ∂stepProdMeas 1 =
      (2 : ℝ)⁻¹ * ‖gradient (empiricalObj scaledCosComp) vA‖ ^ 2 +
        (2 : ℝ)⁻¹ * ‖gradient (empiricalObj scaledCosComp) vB‖ ^ 2 := by
    rw [hint_eq, integral_add ((integrable_const _).indicator hE₀)
      ((integrable_const _).indicator hE₁), integral_indicator hE₀, integral_indicator hE₁,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
      stepProdMeas_real_eq_half 1 (0, 0, 0) 0, stepProdMeas_real_eq_half 1 (0, 0, 0) 1]
  have hlhs_lo : 2 / 10 ^ 15 ≤ ((2 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω,
      ‖gradient (empiricalObj scaledCosComp)
        (dpsgdMasterSeq scaledCosComp (fun _ ↦ η) η 1 id (fun _ _ ↦ 0) rM wM idx v₀ t ω)‖ ^ 2
      ∂stepProdMeas 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, hint1]
    simp only [dpsgdMasterSeq_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have h0_nn : 0 ≤ ‖gradient (empiricalObj scaledCosComp) v₀‖ ^ 2 := sq_nonneg _
    have hB_nn : 0 ≤ ‖gradient (empiricalObj scaledCosComp) vB‖ ^ 2 := sq_nonneg _
    have hvA' := hvA_grad
    norm_num at hvA' ⊢
    linarith only [h0_nn, hvA', hB_nn]
  intro hle
  have hrhs_nn : 0 ≤ 3 * A * Real.sqrt (Δ / ((2 : ℝ) * 1 * 1)) := by
    dsimp only [A]; positivity
  have hsq_le : (2 / 10 ^ 15 : ℝ) ^ 2 ≤ (3 * A * Real.sqrt (Δ / ((2 : ℝ) * 1 * 1))) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) (hlhs_lo.trans (by simpa [Δ] using hle)) 2
  have hrhs_sq : (3 * A * Real.sqrt (Δ / ((2 : ℝ) * 1 * 1))) ^ 2 =
      9 * A ^ 2 * (Δ / 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hrhs_sq] at hsq_le
  dsimp only [A] at hsq_le
  norm_num at hsq_le
  linarith only [hsq_le, hΔ_hi]

end Papers.arxiv_2210_02882
