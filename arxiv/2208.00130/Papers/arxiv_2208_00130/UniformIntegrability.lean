module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lê Văn Thành, "On weak laws of large
   numbers for maximal partial sums of pairwise independent random variables", arXiv:2208.00130,
   https://arxiv.org/abs/2208.00130, DOI: https://doi.org/10.5802/crmath.387. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Independence.InfinitePi
public import Papers.arxiv_2208_00130.Defs
public import Papers.arxiv_2208_00130.RioMaximalWLLN
public import Papers.arxiv_2208_00130.StochasticDomination

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Uniform Integrability WLLN (Theorem 4 of Thành 2023)

This module formalizes Section 1 (Theorem 4) of Lê Văn Thành, *On weak laws of large numbers for
maximal partial sums of pairwise independent random variables* (`arXiv:2208.00130`):

1. Equivalence between Mathlib's `MeasureTheory.UniformIntegrable` and the classical
   tail-expectation uniform integrability condition `IsTailUniformIntegrable`.
2. De Bruijn conjugate composition asymptotics (Equation (1.12)) and regularity
   of `x ↦ (Ltilde x) ^ (1 / p)` (`isRegularSlowlyVarying_rpow_inv`).
3. Theorem 4:
   - Unconditional proof of `thm_sufficiency_for_stochastic_domination_5` wired directly through
     Rosalsky–Thành Theorem 2.5(i) (`exists_stochasticDomination_of_tendsto_tail`), `thm_main`,
     and `ui_eq06`, plus the `UniformIntegrable` wrapper
     `thm_sufficiency_for_stochastic_domination_5_of_uniformIntegrable`.
   - `thm_sufficiency_for_stochastic_domination_5_of_one_lt`: for `1 < p < 2`, deriving both
     strict monotonicity of `x ^ p * L (x ^ p)` and monotonicity of `x ^ (p - 1) * L (x ^ p)` from
     `IsRegularSlowlyVarying L ((p - 1) / p)` alone.
   - `thm_sufficiency_for_stochastic_domination_5_of_p_eq_one`: sharp repair at `p = 1` assuming
     `MonotoneOn L (Set.Ioi 0)`.
-/

public section

namespace Papers.arxiv_2208_00130

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped ENNReal NNReal

/-! ## Section 1: Tail-expectation uniform integrability and equivalence with `UniformIntegrable` -/

/-- Classical tail-expectation uniform integrability of a sequence `{Z_n, n ≥ 1}` on `(Ω, P)`
(Section 1, lines 252 and 325–326): each `Z_n` (`n ≥ 1`) is integrable, the `L¹` norms
`sup_{n ≥ 1} E[|Z_n|]` are bounded above, and `sup_{n ≥ 1} E[|Z_n| 1(|Z_n| > a)] → 0` as
`a → ∞`. -/
def IsTailUniformIntegrable {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  (∀ n ≥ 1, Integrable (Z n) P) ∧
  BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |Z n.1 ω| ∂P) ∧
  Tendsto (fun a : ℝ ↦ ⨆ n : {k : ℕ // 1 ≤ k},
    ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P) atTop (𝓝 0)

theorem isTailUniformIntegrable_def {Ω : Type*} [MeasurableSpace Ω]
    (Z : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsTailUniformIntegrable Z P =
      ((∀ n ≥ 1, Integrable (Z n) P) ∧
       BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |Z n.1 ω| ∂P) ∧
       Tendsto (fun a : ℝ ↦ ⨆ n : {k : ℕ // 1 ≤ k},
         ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P) atTop (𝓝 0)) := by rfl

@[simp]
theorem isTailUniformIntegrable_iff {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsTailUniformIntegrable Z P ↔
      (∀ n ≥ 1, Integrable (Z n) P) ∧
      BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |Z n.1 ω| ∂P) ∧
      Tendsto (fun a : ℝ ↦ ⨆ n : {k : ℕ // 1 ≤ k},
        ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P) atTop (𝓝 0) := by rfl

private lemma bddAbove_tail_integral_of_bddAbove {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℝ} {P : Measure Ω}
    (hint : ∀ n ≥ 1, Integrable (Z n) P)
    (hbdd : BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |Z n.1 ω| ∂P)) (a : ℝ) :
    BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦
      ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P) := by
  rcases hbdd with ⟨M, hM⟩
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P ≤ ∫ ω, |Z n.1 ω| ∂P :=
    setIntegral_le_integral (hint n.1 n.2).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
  exact hle.trans (hM ⟨n, rfl⟩)

private lemma eLpNorm_one_indicator_eq_ofReal_setIntegral_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → ℝ} (hf : Integrable f P) {s : Set Ω} (hs : NullMeasurableSet s P) :
    eLpNorm (s.indicator f) 1 P = ENNReal.ofReal (∫ ω in s, |f ω| ∂P) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs,
    eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable.restrict,
    ← ofReal_integral_norm_eq_lintegral_eNorm hf.integrableOn]
  simp only [Real.norm_eq_abs]

/-- Equivalence between Mathlib's `MeasureTheory.UniformIntegrable` (with `p = 1`) and
`IsTailUniformIntegrable` on a finite measure space. -/
theorem uniformIntegrable_iff_isTailUniformIntegrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (Z : ℕ → Ω → ℝ) :
    UniformIntegrable (fun n : {k : ℕ // 1 ≤ k} ↦ Z n.1) 1 P ↔
      IsTailUniformIntegrable Z P := by
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  constructor
  · intro hui
    have hint : ∀ n ≥ 1, Integrable (Z n) P := fun n hn ↦
      (memLp_one_iff_integrable.mp (hui.memLp ⟨n, hn⟩))
    have hbdd : BddAbove (Set.range fun n : {k : ℕ // 1 ≤ k} ↦ ∫ ω, |Z n.1 ω| ∂P) := by
      refine ⟨(⨆ n : {k : ℕ // 1 ≤ k}, eLpNorm (Z n.1) 1 P).toReal, ?_⟩
      rintro _ ⟨n, rfl⟩
      have heq : ENNReal.ofReal (∫ ω, |Z n.1 ω| ∂P) = eLpNorm (Z n.1) 1 P := by
        rw [eLpNorm_one_eq_lintegral_eNorm (hint n.1 n.2).aestronglyMeasurable,
          ← ofReal_integral_norm_eq_lintegral_eNorm (hint n.1 n.2)]
        simp only [Real.norm_eq_abs]
      have hle : eLpNorm (Z n.1) 1 P ≤ ⨆ k : {k : ℕ // 1 ≤ k}, eLpNorm (Z k.1) 1 P :=
        le_iSup (fun k : {k : ℕ // 1 ≤ k} ↦ eLpNorm (Z k.1) 1 P) n
      calc ∫ ω, |Z n.1 ω| ∂P
          = (ENNReal.ofReal (∫ ω, |Z n.1 ω| ∂P)).toReal :=
            (ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)).symm
        _ = (eLpNorm (Z n.1) 1 P).toReal := by rw [heq]
        _ ≤ (⨆ k : {k : ℕ // 1 ≤ k}, eLpNorm (Z k.1) 1 P).toReal :=
          ENNReal.toReal_mono hui.iSup_eLpNorm_lt.ne hle
    refine ⟨hint, hbdd, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨C, hC⟩ := hui.spec one_ne_zero ENNReal.one_ne_top hε2
    refine ⟨(C : ℝ), fun a ha ↦ ?_⟩
    have hsup_nonneg : 0 ≤ ⨆ n : {k : ℕ // 1 ≤ k},
        ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P := by
      refine le_ciSup_of_le (bddAbove_tail_integral_of_bddAbove hint hbdd a) ⟨1, le_rfl⟩ ?_
      exact setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ ↦ abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
    have hle : (⨆ n : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P) ≤ ε / 2 := by
      refine ciSup_le fun n ↦ ?_
      have hsub : {ω | a < |Z n.1 ω|} ⊆ {ω | C ≤ ‖Z n.1 ω‖₊} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at hω ⊢
        exact ha.trans hω.le
      have hsC : NullMeasurableSet {ω | C ≤ ‖Z n.1 ω‖₊} P :=
        nullMeasurableSet_le aemeasurable_const
          (hint n.1 n.2).aestronglyMeasurable.nnNorm.aemeasurable
      have hle_int : ∫ ω in {ω | a < |Z n.1 ω|}, |Z n.1 ω| ∂P ≤
          ∫ ω in {ω | C ≤ ‖Z n.1 ω‖₊}, |Z n.1 ω| ∂P :=
        setIntegral_mono_set (hint n.1 n.2).abs.integrableOn
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Eventually.of_forall fun ω hω ↦ hsub hω)
      have hC_real : ∫ ω in {ω | C ≤ ‖Z n.1 ω‖₊}, |Z n.1 ω| ∂P ≤ ε / 2 := by
        have h1 := hC n
        rw [eLpNorm_one_indicator_eq_ofReal_setIntegral_abs (hint n.1 n.2) hsC] at h1
        exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp h1
      exact hle_int.trans hC_real
    linarith
  · rintro ⟨hint, hbdd, htend⟩
    rw [uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
    refine ⟨fun n ↦ (hint n.1 n.2).aestronglyMeasurable, fun ε hε ↦ ?_⟩
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ⟨0, fun _ ↦ le_top⟩
    let δ : ℝ := ε.toReal / 2
    have hδ_pos : 0 < δ := half_pos (ENNReal.toReal_pos hε.ne' hε_top)
    obtain ⟨A, hA⟩ := (Metric.tendsto_atTop.mp htend) δ hδ_pos
    let C : ℝ≥0 := ⟨max A 0 + 1, by positivity⟩
    refine ⟨C, fun n ↦ ?_⟩
    have ha : A ≤ max A 0 := le_max_left A 0
    have hlt_C : max A 0 < (C : ℝ) := by
      change max A 0 < max A 0 + 1
      linarith
    have hsub : {ω | C ≤ ‖Z n.1 ω‖₊} ⊆ {ω | max A 0 < |Z n.1 ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at hω ⊢
      exact lt_of_lt_of_le hlt_C hω
    have hsC : NullMeasurableSet {ω | C ≤ ‖Z n.1 ω‖₊} P :=
      nullMeasurableSet_le aemeasurable_const
        (hint n.1 n.2).aestronglyMeasurable.nnNorm.aemeasurable
    rw [eLpNorm_one_indicator_eq_ofReal_setIntegral_abs (hint n.1 n.2) hsC]
    have hle_int : ∫ ω in {ω | C ≤ ‖Z n.1 ω‖₊}, |Z n.1 ω| ∂P ≤
        ∫ ω in {ω | max A 0 < |Z n.1 ω|}, |Z n.1 ω| ∂P :=
      setIntegral_mono_set (hint n.1 n.2).abs.integrableOn
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall fun ω hω ↦ hsub hω)
    have hle_sup : ∫ ω in {ω | max A 0 < |Z n.1 ω|}, |Z n.1 ω| ∂P ≤
        ⨆ k : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | max A 0 < |Z k.1 ω|}, |Z k.1 ω| ∂P :=
      le_ciSup (bddAbove_tail_integral_of_bddAbove hint hbdd (max A 0)) n
    have hsup_lt : ⨆ k : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | max A 0 < |Z k.1 ω|}, |Z k.1 ω| ∂P < δ := by
      have hdist := hA (max A 0) ha
      rw [Real.dist_eq, sub_zero] at hdist
      exact (le_abs_self _).trans_lt hdist
    have hint_le_δ : ∫ ω in {ω | C ≤ ‖Z n.1 ω‖₊}, |Z n.1 ω| ∂P ≤ δ :=
      (hle_int.trans hle_sup).trans hsup_lt.le
    have hδ_le : δ ≤ ε.toReal := half_le_self ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_toReal hε_top]
    exact ENNReal.ofReal_le_ofReal (hint_le_δ.trans hδ_le)

/-! ## Section 2: De Bruijn conjugate composition asymptotics (Equation (1.12)) -/

/-- For `0 < p`, `f(x) = x ^ p * L (x ^ p)`, and `g(x) = x ^ (1 / p) * (Ltilde x) ^ (1 / p)`,
if `Ltilde` is a de Bruijn conjugate of `L` and `Ltilde` is positive on `(0, ∞)`, then
`f(g(x)) / x → 1` as `x → ∞` (Section 1, lines 263–266). -/
theorem tendsto_deBruijn_comp_div {p : ℝ} (hp : 0 < p) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde) (hLtilde_pos : ∀ x > 0, 0 < Ltilde x) :
    Tendsto (fun x : ℝ ↦
      ((x ^ (1 / p) * (Ltilde x) ^ (1 / p)) ^ p *
        L ((x ^ (1 / p) * (Ltilde x) ^ (1 / p)) ^ p)) / x)
      atTop (𝓝 1) := by
  refine (isDeBruijnConjugate_iff.mp hconj).2.2.2.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hLt : 0 < Ltilde x := hLtilde_pos x hx
  have hpow : (x ^ (1 / p) * (Ltilde x) ^ (1 / p)) ^ p = x * Ltilde x := by
    rw [← Real.mul_rpow hx.le hLt.le, ← Real.rpow_mul (mul_pos hx hLt).le,
      one_div_mul_cancel hp.ne', Real.rpow_one]
  rw [hpow]
  field_simp [hx.ne']

/-- **Equation (1.12) (`\label{ui.eq07}`, Section 1, lines 268–270)**:
for `f(x) = x ^ p * L (x ^ p)` and `g(x) = x ^ (1 / p) * (Ltilde x) ^ (1 / p)` with `0 < p`,
`f(g(n)) > n / 2` for all sufficiently large `n`. -/
theorem ui_eq07 {p : ℝ} (hp : 0 < p) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde) (hLtilde_pos : ∀ x > 0, 0 < Ltilde x) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) / 2 <
        ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)) ^ p *
          L (((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)) ^ p) := by
  have hlim := (tendsto_deBruijn_comp_div hp hconj hLtilde_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1,
    hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with n hn hgt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  dsimp [Function.comp_def] at hgt
  have hmul := mul_lt_mul_of_pos_right hgt hn_pos
  rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
  linarith

/-! ## Section 3: Theorem 4 reductions (`ui_tail_prob_tendsto`, `ui_eq06`, and `ui_eq03`) -/

private lemma mul_measureReal_lt_le_setIntegral_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ} (hg : Integrable g P) (c : ℝ) :
    c * P.real {ω | c < |g ω|} ≤ ∫ ω in {ω | c < |g ω|}, |g ω| ∂P := by
  let s : Set Ω := {ω | c < |g ω|}
  have hs : NullMeasurableSet s P :=
    nullMeasurableSet_lt aemeasurable_const hg.abs.aemeasurable
  have hpt : ∀ ω : Ω, s.indicator (fun _ ↦ c) ω ≤ s.indicator (fun ω ↦ |g ω|) ω := by
    intro ω
    by_cases hω : ω ∈ s
    · simp only [Set.indicator_of_mem hω]
      exact (hω : c < |g ω|).le
    · simp [Set.indicator_of_notMem hω]
  have hint1 : Integrable (s.indicator (fun _ ↦ c)) P := (integrable_const c).indicator₀ hs
  have hint2 : Integrable (s.indicator (fun ω ↦ |g ω|)) P := hg.abs.indicator₀ hs
  have hmono := integral_mono hint1 hint2 hpt
  rw [integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_comm,
    integral_indicator₀ hs] at hmono
  exact hmono

/-- **Tail probability decay in the proof of Theorem 4 (Section 1, lines 285–295)**:
if `{|X_n| ^ p * L (|X_n| ^ p), n ≥ 1}` is tail uniformly integrable, `Ltilde` is a de Bruijn
conjugate of `L`, and `x ↦ x ^ p * L (x ^ p)` is strictly increasing on `[0, ∞)`, then for
`b_n = n ^ (1 / p) * (Ltilde n) ^ (1 / p)` we have
`n * sup_{i ≥ 1} P(|X_i| > b_n) → 0` as `n → ∞`. -/
theorem ui_tail_prob_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 0 < p) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde)
    (hLtilde_pos : ∀ x > 0, 0 < Ltilde x)
    (hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0))
    {X : ℕ → Ω → ℝ}
    (hui : IsTailUniformIntegrable (fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)) P) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ⨆ i : {k : ℕ // 1 ≤ k},
        P.real {ω | (n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p) < |X i.1 ω|})
      atTop (𝓝 0) := by
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  let Z : ℕ → Ω → ℝ := fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)
  let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)
  have hhalf_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have htail_lim : Tendsto (fun n : ℕ ↦
      2 * ⨆ i : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z i.1 ω|}, |Z i.1 ω| ∂P)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hui.2.2.comp hhalf_top).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim
    (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n)
      (le_ciSup_of_le ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one⟩
        ⟨1, le_rfl⟩ measureReal_nonneg)) ?_
  filter_upwards [eventually_ge_atTop 1, ui_eq07 hp hconj hLtilde_pos] with n hn hfg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb_nonneg : 0 ≤ b n :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (hLtilde_pos _ hn_pos).le _)
  have hsup_le : (⨆ i : {k : ℕ // 1 ≤ k}, P.real {ω | b n < |X i.1 ω|}) ≤
      (2 / (n : ℝ)) *
        ⨆ i : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z i.1 ω|}, |Z i.1 ω| ∂P := by
    refine ciSup_le fun i ↦ ?_
    have hsub : {ω | b n < |X i.1 ω|} ⊆ {ω | (n : ℝ) / 2 < |Z i.1 ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have h1 : (b n) ^ p * L ((b n) ^ p) < Z i.1 ω :=
        hf_mono hb_nonneg (abs_nonneg _) hω
      exact (hfg.trans h1).trans_le (le_abs_self _)
    have hmeas_le : P.real {ω | b n < |X i.1 ω|} ≤ P.real {ω | (n : ℝ) / 2 < |Z i.1 ω|} :=
      measureReal_mono hsub
    have hmarkov := mul_measureReal_lt_le_setIntegral_abs (hui.1 i.1 i.2) ((n : ℝ) / 2)
    have hle_sup : ∫ ω in {ω | (n : ℝ) / 2 < |Z i.1 ω|}, |Z i.1 ω| ∂P ≤
        ⨆ k : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z k.1 ω|}, |Z k.1 ω| ∂P :=
      le_ciSup (bddAbove_tail_integral_of_bddAbove hui.1 hui.2.1 ((n : ℝ) / 2)) i
    have hcomb : ((n : ℝ) / 2) * P.real {ω | b n < |X i.1 ω|} ≤
        ⨆ k : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z k.1 ω|}, |Z k.1 ω| ∂P :=
      (mul_le_mul_of_nonneg_left hmeas_le (half_pos hn_pos).le).trans (hmarkov.trans hle_sup)
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / (n : ℝ))
    have hcancel : (2 / (n : ℝ)) * (((n : ℝ) / 2) * P.real {ω | b n < |X i.1 ω|}) =
        P.real {ω | b n < |X i.1 ω|} := by
      field_simp [hn_pos.ne']
    rwa [hcancel] at hmul
  calc (n : ℝ) * ⨆ i : {k : ℕ // 1 ≤ k}, P.real {ω | b n < |X i.1 ω|}
      ≤ (n : ℝ) * ((2 / (n : ℝ)) *
          ⨆ i : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z i.1 ω|}, |Z i.1 ω| ∂P) :=
        mul_le_mul_of_nonneg_left hsup_le hn_pos.le
    _ = 2 * ⨆ i : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z i.1 ω|}, |Z i.1 ω| ∂P := by
        field_simp [hn_pos.ne']

/-- When `1 < p` and `IsRegularSlowlyVarying L ((p - 1) / p)` holds, the quotient function
`x ↦ x ^ (p - 1) * L (x ^ p)` is automatically nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_rpow_sub_one_mul_of_isRegularSlowlyVarying {p : ℝ} (hp : 1 < p) {L : ℝ → ℝ}
    (hL : IsRegularSlowlyVarying L ((p - 1) / p)) :
    MonotoneOn (fun x : ℝ ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx.le p
  have hyp : 0 ≤ y ^ p := Real.rpow_nonneg hy.le p
  have hxyp : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx.le hxy hp_pos.le
  have hmono := hL.strictMonoOn.monotoneOn hxp hyp hxyp
  have hpow_x : (x ^ p) ^ ((p - 1) / p) = x ^ (p - 1) := by
    rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hp_pos.ne']
  have hpow_y : (y ^ p) ^ ((p - 1) / p) = y ^ (p - 1) := by
    rw [← Real.rpow_mul hy.le, mul_div_cancel₀ _ hp_pos.ne']
  simpa [hpow_x, hpow_y] using hmono

/-- When `p = 1` and `L` is nondecreasing on `(0, ∞)`, `x ↦ x ^ (p - 1) * L (x ^ p)` is
nondecreasing on `(0, ∞)`. -/
theorem monotoneOn_rpow_sub_one_mul_of_p_eq_one {L : ℝ → ℝ} (hL : MonotoneOn L (Set.Ioi 0)) :
    MonotoneOn (fun x : ℝ ↦ x ^ ((1 : ℝ) - 1) * L (x ^ (1 : ℝ))) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simpa using hL hx hy hxy

/-- Under `MonotoneOn (fun x : ℝ ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0)` and integrability of
`|X_n| ^ p * L (|X_n| ^ p)`, each `X_n` (`n ≥ 1`) is integrable. -/
theorem integrable_of_integrable_rpow_mul_slowlyVarying {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ} {L : ℝ → ℝ}
    (hL1 : 0 < L 1)
    (hquot_mono : MonotoneOn (fun x : ℝ ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0))
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n ≥ 1, AEStronglyMeasurable (X n) P)
    (hint : ∀ n ≥ 1, Integrable (fun ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)) P)
    {n : ℕ} (hn : 1 ≤ n) :
    Integrable (X n) P := by
  let Z : Ω → ℝ := fun ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)
  have hdom : Integrable (fun ω ↦ (1 : ℝ) + (L 1)⁻¹ * |Z ω|) P :=
    (integrable_const (1 : ℝ)).add ((hint n hn).abs.const_mul (L 1)⁻¹)
  refine hdom.mono' (hX_meas n hn) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hnonneg : 0 ≤ (L 1)⁻¹ * |Z ω| := mul_nonneg (inv_nonneg.mpr hL1.le) (abs_nonneg _)
  by_cases hle : |X n ω| ≤ 1
  · linarith
  · have hgt : 1 < |X n ω| := not_le.mp hle
    have hpos : 0 < |X n ω| := zero_lt_one.trans hgt
    have hq := hquot_mono (show (1 : ℝ) ∈ Set.Ioi 0 from zero_lt_one)
      (show |X n ω| ∈ Set.Ioi 0 from hpos) hgt.le
    simp only [Real.one_rpow, one_mul] at hq
    have hmul := mul_le_mul_of_nonneg_left hq hpos.le
    have hrpow : |X n ω| * (|X n ω| ^ (p - 1) * L (|X n ω| ^ p)) = Z ω := by
      dsimp [Z]
      have hr : |X n ω| * |X n ω| ^ (p - 1) = |X n ω| ^ p := by
        conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hpos, Real.rpow_one]
      rw [← mul_assoc, hr]
    rw [hrpow] at hmul
    have hbound : |X n ω| ≤ (L 1)⁻¹ * |Z ω| := by
      have h1 : |X n ω| ≤ (L 1)⁻¹ * Z ω := by
        rw [inv_mul_eq_div, le_div_iff₀ hL1]
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hL1.le))
    linarith

/-- **Equation (1.16) (`\label{ui.eq06}`, Section 1, lines 302–307)**:
under uniform integrability of `{|X_n| ^ p * L (|X_n| ^ p), n ≥ 1}`, strict monotonicity of
`x ↦ x ^ p * L (x ^ p)` on `[0, ∞)`, and monotonicity of `x ↦ x ^ (p - 1) * L (x ^ p)` on
`(0, ∞)`, for `b_n = n ^ (1 / p) * (Ltilde n) ^ (1 / p)` we have
`max_{1 ≤ j ≤ n} |∑_{i=1}^j E[X_i 1(|X_i| > b_n)]| / b_n → 0` as `n → ∞`. -/
theorem ui_eq06 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 0 < p) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde)
    (hL_pos : ∀ x > 0, 0 < L x)
    (hLtilde_pos : ∀ x > 0, 0 < Ltilde x)
    (hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0))
    (hquot_mono : MonotoneOn (fun x : ℝ ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0))
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ n ≥ 1, AEStronglyMeasurable (X n) P)
    (hui : IsTailUniformIntegrable (fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)) P) :
    let b : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)
    Tendsto (fun n : ℕ ↦
      finsetMaxAbs (Finset.Icc 1 n)
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j, ∫ ω in {ω | b n < |X i ω|}, X i ω ∂P) / b n)
      atTop (𝓝 0) := by
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  intro b
  let Z : ℕ → Ω → ℝ := fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)
  have hX_int : ∀ i ≥ 1, Integrable (X i) P := fun i hi ↦
    integrable_of_integrable_rpow_mul_slowlyVarying (hL_pos 1 zero_lt_one) hquot_mono
      hX_meas hui.1 hi
  have hhalf_top : Tendsto (fun n : ℕ ↦ (n : ℝ) / 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  have htail_lim : Tendsto (fun n : ℕ ↦
      2 * ⨆ i : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z i.1 ω|}, |Z i.1 ω| ∂P)
      atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using (hui.2.2.comp hhalf_top).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_lim
    (Eventually.of_forall fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hb_pos : 0 < b n :=
          mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (hLtilde_pos _ hn_pos) _)
        exact div_nonneg (finsetMaxAbs_nonneg _ _) hb_pos.le) ?_
  filter_upwards [eventually_ge_atTop 1, ui_eq07 hp hconj hLtilde_pos] with n hn hfg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hb_pos : 0 < b n :=
    mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (hLtilde_pos _ hn_pos) _)
  let S : ℝ := ⨆ k : {k : ℕ // 1 ≤ k}, ∫ ω in {ω | (n : ℝ) / 2 < |Z k.1 ω|}, |Z k.1 ω| ∂P
  have hS_nonneg : 0 ≤ S := by
    refine le_ciSup_of_le (bddAbove_tail_integral_of_bddAbove hui.1 hui.2.1 ((n : ℝ) / 2))
      ⟨1, le_rfl⟩ ?_
    exact setIntegral_nonneg_of_ae_restrict (Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      |∫ ω in {ω | b n < |X i ω|}, X i ω ∂P| ≤ (2 * b n / (n : ℝ)) * S := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    let s : Set Ω := {ω | b n < |X i ω|}
    let t : Set Ω := {ω | (n : ℝ) / 2 < |Z i ω|}
    have hs : NullMeasurableSet s P :=
      nullMeasurableSet_lt aemeasurable_const (hX_int i hi1).abs.aemeasurable
    have ht : NullMeasurableSet t P :=
      nullMeasurableSet_lt aemeasurable_const (hui.1 i hi1).abs.aemeasurable
    have hpt : ∀ ω : Ω,
        s.indicator (fun ω ↦ |X i ω|) ω ≤
          (2 * b n / (n : ℝ)) * t.indicator (fun ω ↦ |Z i ω|) ω := by
      intro ω
      by_cases hω : ω ∈ s
      · have hgt : b n < |X i ω| := hω
        have hX_pos : 0 < |X i ω| := hb_pos.trans hgt
        have hf_lt : (b n) ^ p * L ((b n) ^ p) < Z i ω :=
          hf_mono hb_pos.le hX_pos.le hgt
        have hωt : ω ∈ t := (hfg.trans hf_lt).trans_le (le_abs_self _)
        rw [Set.indicator_of_mem hω, Set.indicator_of_mem hωt]
        have hq := hquot_mono (show b n ∈ Set.Ioi 0 from hb_pos)
          (show |X i ω| ∈ Set.Ioi 0 from hX_pos) hgt.le
        have hmul := mul_le_mul_of_nonneg_left hq (mul_pos hb_pos hX_pos).le
        have hlhs : b n * |X i ω| * ((b n) ^ (p - 1) * L ((b n) ^ p)) =
            |X i ω| * ((b n) ^ p * L ((b n) ^ p)) := by
          have hr : b n * (b n) ^ (p - 1) = (b n) ^ p := by
            conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hb_pos, Real.rpow_one]
          calc b n * |X i ω| * ((b n) ^ (p - 1) * L ((b n) ^ p))
              = |X i ω| * ((b n * (b n) ^ (p - 1)) * L ((b n) ^ p)) := by ring
            _ = |X i ω| * ((b n) ^ p * L ((b n) ^ p)) := by rw [hr]
        have hrhs : b n * |X i ω| * (|X i ω| ^ (p - 1) * L (|X i ω| ^ p)) =
            b n * Z i ω := by
          dsimp [Z]
          have hr : |X i ω| * |X i ω| ^ (p - 1) = |X i ω| ^ p := by
            conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hX_pos, Real.rpow_one]
          calc b n * |X i ω| * (|X i ω| ^ (p - 1) * L (|X i ω| ^ p))
              = b n * ((|X i ω| * |X i ω| ^ (p - 1)) * L (|X i ω| ^ p)) := by ring
            _ = b n * (|X i ω| ^ p * L (|X i ω| ^ p)) := by rw [hr]
        rw [hlhs, hrhs] at hmul
        have hhalf_le : |X i ω| * ((n : ℝ) / 2) ≤ b n * |Z i ω| := by
          calc |X i ω| * ((n : ℝ) / 2)
              ≤ |X i ω| * ((b n) ^ p * L ((b n) ^ p)) :=
                mul_le_mul_of_nonneg_left hfg.le hX_pos.le
            _ ≤ b n * Z i ω := hmul
            _ ≤ b n * |Z i ω| := mul_le_mul_of_nonneg_left (le_abs_self _) hb_pos.le
        rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos]
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) ω)
    have hint_s : Integrable (s.indicator (fun ω ↦ |X i ω|)) P :=
      (hX_int i hi1).abs.indicator₀ hs
    have hint_t : Integrable (fun ω ↦ (2 * b n / (n : ℝ)) * t.indicator (fun ω ↦ |Z i ω|) ω) P :=
      ((hui.1 i hi1).abs.indicator₀ ht).const_mul (2 * b n / (n : ℝ))
    have hmono := integral_mono hint_s hint_t hpt
    rw [integral_indicator₀ hs, integral_const_mul, integral_indicator₀ ht] at hmono
    have hle_sup : ∫ ω in t, |Z i ω| ∂P ≤ S :=
      le_ciSup (bddAbove_tail_integral_of_bddAbove hui.1 hui.2.1 ((n : ℝ) / 2)) ⟨i, hi1⟩
    calc |∫ ω in s, X i ω ∂P|
        ≤ ∫ ω in s, |X i ω| ∂P := abs_integral_le_integral_abs
      _ ≤ (2 * b n / (n : ℝ)) * ∫ ω in t, |Z i ω| ∂P := hmono
      _ ≤ (2 * b n / (n : ℝ)) * S := mul_le_mul_of_nonneg_left hle_sup (by positivity)
  have hmax_le : finsetMaxAbs (Finset.Icc 1 n)
      (fun j ↦ ∑ i ∈ Finset.Icc 1 j, ∫ ω in {ω | b n < |X i ω|}, X i ω ∂P) ≤
      (2 * b n) * S := by
    rw [finsetMaxAbs_le_iff (mul_nonneg (by positivity) hS_nonneg)]
    intro j hj
    have hj_le : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hsub : Finset.Icc 1 j ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hj_le
    calc |∑ i ∈ Finset.Icc 1 j, ∫ ω in {ω | b n < |X i ω|}, X i ω ∂P|
        ≤ ∑ i ∈ Finset.Icc 1 j, |∫ ω in {ω | b n < |X i ω|}, X i ω ∂P| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.Icc 1 j, (2 * b n / (n : ℝ)) * S :=
          Finset.sum_le_sum fun i hi ↦ hterm i (hsub hi)
      _ ≤ ∑ _i ∈ Finset.Icc 1 n, (2 * b n / (n : ℝ)) * S :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (by positivity) hS_nonneg
      _ = (n : ℝ) * ((2 * b n / (n : ℝ)) * S) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ = (2 * b n) * S := by
          field_simp [hn_pos.ne']
  rw [div_le_iff₀ hb_pos]
  linarith

/-- **Reduction from truncated to full-mean maximal partial sums (Equation (1.11), Section 1,
lines 297–308)**: if the truncated maximal partial sums `(1.15)` converge in probability to `0`
and the tail expectations `(1.16)` converge to `0`, then the full-mean maximal partial sums
`(1.11)` converge in probability to `0`. -/
theorem ui_eq03_of_ui_eq05_and_ui_eq06 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {b : ℕ → ℝ}
    (hX_int : ∀ i ≥ 1, Integrable (X i) P)
    (hb_pos : ∀ n ≥ 1, 0 < b n)
    (hui_eq05 : TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P b n ω / b n) atTop (fun _ ↦ (0 : ℝ)))
    (hui_eq06 : Tendsto (fun n : ℕ ↦
      finsetMaxAbs (Finset.Icc 1 n)
        (fun j ↦ ∑ i ∈ Finset.Icc 1 j, ∫ ω in {ω | b n < |X i ω|}, X i ω ∂P) / b n)
      atTop (𝓝 0)) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredMeanPartialSum X P n ω / b n) atTop (fun _ ↦ (0 : ℝ)) := by
  rw [tendstoInMeasure_zero_iff_measureReal_lt] at hui_eq05 ⊢
  intro ε hε
  have h1 := hui_eq05 (ε / 2) (half_pos hε)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    hui_eq06.eventually (Iio_mem_nhds (half_pos hε))] with n hn htail_lt
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω htail_lt ⊢
  have hbn : 0 < b n := hb_pos n hn
  have hdiff : ∀ j ∈ Finset.Icc 1 n,
      centeredMeanPartialSum X P j ω =
        centeredTruncPartialSum X P b n j ω -
          ∑ i ∈ Finset.Icc 1 j, ∫ ω' in {ω' | b n < |X i ω'|}, X i ω' ∂P := by
    intro j hj
    simp only [centeredMeanPartialSum_apply, centeredTruncPartialSum_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hs : NullMeasurableSet {ω' | b n < |X i ω'|} P :=
      nullMeasurableSet_lt aemeasurable_const (hX_int i hi1).abs.aemeasurable
    have hpt : (fun ω' ↦ X i ω' - truncInd X b i n ω') =
        {ω' | b n < |X i ω'|}.indicator (X i) := by
      ext ω'
      simp only [truncInd_apply]
      split_ifs with hle
      · rw [sub_self, Set.indicator_of_notMem]
        simp [not_lt.mpr hle]
      · rw [sub_zero, Set.indicator_of_mem]
        exact not_le.mp hle
    have hint_diff : ∫ ω', X i ω' ∂P - ∫ ω', truncInd X b i n ω' ∂P =
        ∫ ω' in {ω' | b n < |X i ω'|}, X i ω' ∂P := by
      rw [← integral_sub (hX_int i hi1) (integrable_truncInd b (hX_int i hi1).aemeasurable n),
        hpt, integral_indicator₀ hs]
    linarith
  have hmax_le : maximalCenteredMeanPartialSum X P n ω ≤
      maximalCenteredTruncPartialSum X P b n ω +
        finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j, ∫ ω' in {ω' | b n < |X i ω'|}, X i ω' ∂P) := by
    simp only [maximalCenteredMeanPartialSum_apply, maximalCenteredTruncPartialSum_apply]
    have hcongr : finsetMaxAbs (Finset.Icc 1 n) (fun j ↦ centeredMeanPartialSum X P j ω) =
        finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ centeredTruncPartialSum X P b n j ω -
            ∑ i ∈ Finset.Icc 1 j, ∫ ω' in {ω' | b n < |X i ω'|}, X i ω' ∂P) := by
      refine le_antisymm
        (finsetMaxAbs_mono_fun fun j hj ↦ by rw [hdiff j hj])
        (finsetMaxAbs_mono_fun fun j hj ↦ by rw [hdiff j hj])
    rw [hcongr]
    exact finsetMaxAbs_sub_le _ _ _
  have hmean_nonneg : 0 ≤ maximalCenteredMeanPartialSum X P n ω := by
    rw [maximalCenteredMeanPartialSum_apply]
    exact finsetMaxAbs_nonneg _ _
  have htrunc_nonneg : 0 ≤ maximalCenteredTruncPartialSum X P b n ω := by
    rw [maximalCenteredTruncPartialSum_apply]
    exact finsetMaxAbs_nonneg _ _
  have hdiv_le : |maximalCenteredMeanPartialSum X P n ω / b n| ≤
      |maximalCenteredTruncPartialSum X P b n ω / b n| +
        finsetMaxAbs (Finset.Icc 1 n)
          (fun j ↦ ∑ i ∈ Finset.Icc 1 j, ∫ ω' in {ω' | b n < |X i ω'|}, X i ω' ∂P) / b n := by
    rw [abs_div, abs_div, abs_of_pos hbn,
      abs_of_nonneg hmean_nonneg,
      abs_of_nonneg htrunc_nonneg, ← add_div]
    exact div_le_div_of_nonneg_right hmax_le hbn.le
  linarith

/-- If `0 < p` and `Ltilde` satisfies `IsRegularSlowlyVarying Ltilde 1`, then
`x ↦ (Ltilde x) ^ (1 / p)` satisfies
`IsRegularSlowlyVarying (fun x ↦ (Ltilde x) ^ (1 / p)) (1 / p)`. -/
theorem isRegularSlowlyVarying_rpow_inv {p : ℝ} (hp : 0 < p) {Ltilde : ℝ → ℝ}
    (hLtilde : IsRegularSlowlyVarying Ltilde 1) :
    IsRegularSlowlyVarying (fun x : ℝ ↦ (Ltilde x) ^ (1 / p)) (1 / p) := by
  have hp_inv_pos : 0 < 1 / p := one_div_pos.mpr hp
  rw [isRegularSlowlyVarying_iff]
  refine ⟨hLtilde.isSlowlyVarying.rpow_const (1 / p),
    hLtilde.continuousOn.rpow_const fun _ _ ↦ Or.inr hp_inv_pos.le,
    fun x hx ↦ Real.rpow_pos_of_pos (hLtilde.pos hx) _, ?_, ?_⟩
  · rcases (isRegularSlowlyVarying_iff.mp hLtilde).2.2.2.1 with ⟨a, ha, hdiff⟩
    refine ⟨max a 1, le_max_of_le_left ha, ?_⟩
    refine (hdiff.mono (Set.Ici_subset_Ici.mpr (le_max_left a 1))).rpow_const fun x hx ↦
      Or.inl (hLtilde.pos (zero_lt_one.trans_le ((le_max_right a 1).trans hx))).ne'
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    have hL_nonneg_x : 0 ≤ Ltilde x := by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · have hlim : ContinuousWithinAt Ltilde (Set.Ici 0) 0 := hLtilde.continuousOn 0 hx
        refine ge_of_tendsto (hlim.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)) ?_
        filter_upwards [eventually_mem_nhdsWithin] with w (hw : 0 < w)
        exact (hLtilde.pos hw).le
      · exact (hLtilde.pos hx_pos).le
    have hL_nonneg_y : 0 ≤ Ltilde y := (hLtilde.pos (hx0.trans_lt hxy)).le
    have h1 : x ^ (1 : ℝ) * Ltilde x < y ^ (1 : ℝ) * Ltilde y := hLtilde.strictMonoOn hx hy hxy
    simp only [Real.rpow_one] at h1
    have hmul_x : x ^ (1 / p) * (Ltilde x) ^ (1 / p) = (x * Ltilde x) ^ (1 / p) :=
      (Real.mul_rpow hx0 hL_nonneg_x).symm
    have hmul_y : y ^ (1 / p) * (Ltilde y) ^ (1 / p) = (y * Ltilde y) ^ (1 / p) :=
      (Real.mul_rpow hy0 hL_nonneg_y).symm
    dsimp only
    rw [hmul_x, hmul_y]
    exact Real.rpow_lt_rpow (mul_nonneg hx0 hL_nonneg_x) h1 hp_inv_pos

private lemma tendsto_rpow_mul_slowlyVarying_atTop {p : ℝ} (hp : 0 < p) {L : ℝ → ℝ}
    (hL : IsSlowlyVarying L) (hL_pos : ∀ x > 0, 0 < L x)
    (hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0)) :
    Tendsto (fun t : ℝ ↦ t ^ p * L (t ^ p)) atTop atTop := by
  let f : ℝ → ℝ := fun x ↦ x ^ p * L (x ^ p)
  have h2p : 1 < (2 : ℝ) ^ p := Real.one_lt_rpow one_lt_two hp
  let q : ℝ := (1 + (2 : ℝ) ^ p) / 2
  have hq : 1 < q := by dsimp [q]; linarith
  have hq_lt : q < (2 : ℝ) ^ p := by dsimp [q]; linarith
  have hpow2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hpow2p : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ k) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp hpow2
  have hL_ratio : Tendsto (fun k : ℕ ↦ L ((2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p) / L (((2 : ℝ) ^ k) ^ p))
      atTop (𝓝 1) :=
    (hL.tendsto_div (Real.rpow_pos_of_pos zero_lt_two p)).comp hpow2p
  have hf_ratio : Tendsto (fun k : ℕ ↦ f ((2 : ℝ) ^ (k + 1)) / f ((2 : ℝ) ^ k))
      atTop (𝓝 ((2 : ℝ) ^ p)) := by
    have hmul : Tendsto (fun k : ℕ ↦
        (2 : ℝ) ^ p * (L ((2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p) / L (((2 : ℝ) ^ k) ^ p)))
        atTop (𝓝 ((2 : ℝ) ^ p * 1)) :=
      tendsto_const_nhds.mul hL_ratio
    rw [mul_one] at hmul
    refine hmul.congr fun k ↦ ?_
    have hk_pos : 0 < (2 : ℝ) ^ k := pow_pos zero_lt_two k
    have h2p_pos : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos zero_lt_two p
    have hL_k_pos : 0 < L (((2 : ℝ) ^ k) ^ p) := hL_pos _ (Real.rpow_pos_of_pos hk_pos p)
    have h2k1 : ((2 : ℝ) ^ (k + 1)) ^ p = (2 : ℝ) ^ p * ((2 : ℝ) ^ k) ^ p := by
      rw [pow_succ', Real.mul_rpow zero_le_two hk_pos.le]
    dsimp [f]
    rw [h2k1]
    field_simp [Real.rpow_pos_of_pos hk_pos p |>.ne', h2p_pos.ne', hL_k_pos.ne']
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hf_ratio.eventually (lt_mem_nhds hq_lt))
  have hgeom : ∀ m : ℕ, q ^ m * f ((2 : ℝ) ^ K) ≤ f ((2 : ℝ) ^ (K + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hk_pos : 0 < (2 : ℝ) ^ (K + m) := pow_pos zero_lt_two _
      have hf_k_pos : 0 < f ((2 : ℝ) ^ (K + m)) :=
        mul_pos (Real.rpow_pos_of_pos hk_pos p) (hL_pos _ (Real.rpow_pos_of_pos hk_pos p))
      have hstep : q * f ((2 : ℝ) ^ (K + m)) ≤ f ((2 : ℝ) ^ (K + m + 1)) := by
        have hlt := hK (K + m) (Nat.le_add_right K m)
        exact (le_div_iff₀ hf_k_pos).mp hlt.le
      calc q ^ (m + 1) * f ((2 : ℝ) ^ K)
          = q * (q ^ m * f ((2 : ℝ) ^ K)) := by ring
        _ ≤ q * f ((2 : ℝ) ^ (K + m)) := mul_le_mul_of_nonneg_left ih (zero_lt_one.trans hq).le
        _ ≤ f ((2 : ℝ) ^ (K + m + 1)) := hstep
  have hf_K_pos : 0 < f ((2 : ℝ) ^ K) :=
    mul_pos (Real.rpow_pos_of_pos (pow_pos zero_lt_two K) p)
      (hL_pos _ (Real.rpow_pos_of_pos (pow_pos zero_lt_two K) p))
  have hseq_top : Tendsto (fun m : ℕ ↦ f ((2 : ℝ) ^ (K + m))) atTop atTop :=
    tendsto_atTop_mono hgeom ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const hf_K_pos)
  rw [tendsto_atTop_atTop] at hseq_top ⊢
  intro b
  obtain ⟨M, hM⟩ := hseq_top b
  refine ⟨(2 : ℝ) ^ (K + M), fun t ht ↦ ?_⟩
  have h2KM_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (K + M) := pow_nonneg zero_le_two _
  exact (hM M le_rfl).trans (hf_mono.monotoneOn h2KM_nn (h2KM_nn.trans ht) ht)

private lemma tight_of_isTailUniformIntegrable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp : 0 < p) {L : ℝ → ℝ} (hL : IsSlowlyVarying L) (hL_pos : ∀ x > 0, 0 < L x)
    (hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0))
    {X : ℕ → Ω → ℝ}
    (hui : IsTailUniformIntegrable (fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)) P) :
    Tendsto (fun t : ℝ ↦ ⨆ i : {k : ℕ // 1 ≤ k}, P.real {ω | t < |X i.1 ω|}) atTop (𝓝 0) := by
  have : Nonempty {k : ℕ // 1 ≤ k} := ⟨⟨1, le_rfl⟩⟩
  let Z : ℕ → Ω → ℝ := fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)
  let f : ℝ → ℝ := fun x ↦ x ^ p * L (x ^ p)
  rcases hui.2.1 with ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M :=
    (integral_nonneg fun _ ↦ abs_nonneg _).trans (hM ⟨⟨1, le_rfl⟩, rfl⟩)
  have hf_top : Tendsto f atTop atTop := tendsto_rpow_mul_slowlyVarying_atTop hp hL hL_pos hf_mono
  have hmarkov : ∀ t : ℝ, 0 < t → 0 < f t →
      ⨆ i : {k : ℕ // 1 ≤ k}, P.real {ω | t < |X i.1 ω|} ≤ M / f t := by
    intro t ht hft
    refine ciSup_le fun i ↦ ?_
    have hsub : {ω | t < |X i.1 ω|} ⊆ {ω | f t < |Z i.1 ω|} := by
      intro ω (hω : t < |X i.1 ω|)
      exact (hf_mono ht.le (abs_nonneg _) hω).trans_le (le_abs_self _)
    have h1 : P.real {ω | f t < |Z i.1 ω|} ≤
        (∫ ω in {ω | f t < |Z i.1 ω|}, |Z i.1 ω| ∂P) / f t := by
      rw [le_div_iff₀ hft, mul_comm]
      exact mul_measureReal_lt_le_setIntegral_abs (hui.1 i.1 i.2) (f t)
    have h2 : ∫ ω in {ω | f t < |Z i.1 ω|}, |Z i.1 ω| ∂P ≤ M := by
      have hle := setIntegral_le_integral (s := {ω | f t < |Z i.1 ω|})
        (hui.1 i.1 i.2).abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      exact hle.trans (hM ⟨i, rfl⟩)
    exact (measureReal_mono hsub).trans (h1.trans (div_le_div_of_nonneg_right h2 hft.le))
  have hlim_div : Tendsto (fun t : ℝ ↦ M / f t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hf_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_div
    (Eventually.of_forall fun t ↦ le_ciSup_of_le ⟨1, by rintro _ ⟨i, rfl⟩; exact measureReal_le_one⟩
      ⟨1, le_rfl⟩ measureReal_nonneg) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hf_top.eventually_gt_atTop (0 : ℝ)] with t ht hft
  exact hmarkov t ht hft

/-- **Theorem 4 (`\label{thm.sufficiency.for.stochastic.domination.5}`, Section 1, lines 249–309)**:
for `1 ≤ p < 2`, pairwise independent random variables `{X_n, n ≥ 1}`, and a de Bruijn conjugate
pair `(L, Ltilde)` with `Ltilde` regularly slowly varying of index `1`, if
`{|X_n| ^ p * L (|X_n| ^ p)}` is tail uniformly integrable, `x ↦ x ^ p * L (x ^ p)` is strictly
increasing on `[0, ∞)`, and `x ↦ x ^ (p - 1) * L (x ^ p)` is nondecreasing on `(0, ∞)`, then the
normalized maximal centered partial sums converge in probability to `0`. -/
theorem thm_sufficiency_for_stochastic_domination_5 {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde)
    (hL_pos : ∀ x > 0, 0 < L x)
    (hLtilde : IsRegularSlowlyVarying Ltilde 1)
    (hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0))
    (hquot_mono : MonotoneOn (fun x : ℝ ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0))
    {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hui : IsTailUniformIntegrable (fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)) P) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredMeanPartialSum X P n ω /
        ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hLtilde_pos : ∀ x > 0, 0 < Ltilde x := fun _ hx ↦ hLtilde.pos hx
  have hL_sv : IsSlowlyVarying L := (isDeBruijnConjugate_iff.mp hconj).1
  have htight : Tendsto (fun t : ℝ ↦ ⨆ i : {k : ℕ // 1 ≤ k}, P.real {ω | t < |X i.1 ω|})
      atTop (𝓝 0) :=
    tight_of_isTailUniformIntegrable hp_pos hL_sv hL_pos hf_mono hui
  obtain ⟨μ, hprob, _, hdom_sub, htail_eq⟩ :=
    exists_stochasticDomination_of_tendsto_tail htight
  let X' : ℕ → Ω → ℝ := fun i ω ↦ if i = 0 then 0 else X i ω
  have hX'_meas : ∀ i, Measurable (X' i) := fun i ↦ by
    by_cases hi : i = 0
    · simp [X', hi, measurable_const]
    · simp [X', hi, hX_meas i]
  have hX'_ind : Pairwise fun i j ↦ IndepFun (X' i) (X' j) P := by
    intro i j hij
    by_cases hi : i = 0
    · simp only [X', hi, ↓reduceIte]
      exact indepFun_const_left 0 _
    · by_cases hj : j = 0
      · simp only [X', hj, ↓reduceIte]
        exact indepFun_const_right _ 0
      · simp only [X', hi, hj, ↓reduceIte]
        exact hind hij
  have hX'_dom : IsStochasticallyDominated X' P id μ := by
    rw [isStochasticallyDominated_iff]
    intro i t ht
    by_cases hi : i = 0
    · simp only [X', hi, ↓reduceIte, abs_zero]
      have hemp : {_ω : Ω | t < (0 : ℝ)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact ht
      rw [hemp, measureReal_empty]
      exact measureReal_nonneg
    · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
      have heq : X' i = X i := by ext ω; simp [X', hi]
      rw [heq]
      exact (isStochasticallyDominated_iff.mp hdom_sub) ⟨i, hi1⟩ t ht
  let L_norm : ℝ → ℝ := fun x ↦ (Ltilde x) ^ (1 / p)
  have hL_norm : IsRegularSlowlyVarying L_norm (1 / p) :=
    isRegularSlowlyVarying_rpow_inv hp_pos hLtilde
  have htail_norm : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * μ.real {ω' | normalizer p L_norm n < |id ω'|}) atTop (𝓝 0) := by
    have ht := ui_tail_prob_tendsto hp_pos hconj hLtilde_pos hf_mono hui
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hbn_nonneg : 0 ≤ (n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p) :=
      mul_nonneg (Real.rpow_nonneg hn_pos.le _) (Real.rpow_nonneg (hLtilde_pos _ hn_pos).le _)
    have hmu := htail_eq ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)) hbn_nonneg
    simp only [normalizer_apply, L_norm, id_eq]
    rw [hmu]
  have hui_eq05_X' := thm_main hp1 hp2 hL_norm hX'_ind hX'_meas hX'_dom htail_norm
  have hmax_eq : ∀ n ω,
      maximalCenteredTruncPartialSum X' P (normalizer p L_norm) n ω =
        maximalCenteredTruncPartialSum X P (normalizer p L_norm) n ω := by
    intro n ω
    simp only [maximalCenteredTruncPartialSum_apply]
    refine le_antisymm (finsetMaxAbs_mono_fun fun j _ ↦ ?_) (finsetMaxAbs_mono_fun fun j _ ↦ ?_)
    all_goals
      simp only [centeredTruncPartialSum_apply]
      have hsum :
          ∑ i ∈ Finset.Icc 1 j, (X' i ω - ∫ ω', truncInd X' (normalizer p L_norm) i n ω' ∂P) =
          ∑ i ∈ Finset.Icc 1 j, (X i ω - ∫ ω', truncInd X (normalizer p L_norm) i n ω' ∂P) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
        have heq_i : X' i = X i := by ext ω₁; simp [X', hi0]
        have htr_i : truncInd X' (normalizer p L_norm) i n =
            truncInd X (normalizer p L_norm) i n := by
          ext ω₁
          simp [truncInd_apply, heq_i]
        rw [heq_i, htr_i]
      rw [hsum]
  have hui_eq05 : TendstoInMeasure P
      (fun n ω ↦ maximalCenteredTruncPartialSum X P
        (fun k ↦ (k : ℝ) ^ (1 / p) * (Ltilde (k : ℝ)) ^ (1 / p)) n ω /
        ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)))
      atTop (fun _ ↦ (0 : ℝ)) := by
    have hnorm_eq : normalizer p L_norm =
        fun k : ℕ ↦ (k : ℝ) ^ (1 / p) * (Ltilde (k : ℝ)) ^ (1 / p) :=
      funext fun k ↦ by simp only [normalizer_apply, L_norm]
    have heq :
        (fun n ω ↦ maximalCenteredTruncPartialSum X' P (normalizer p L_norm) n ω /
          normalizer p L_norm n) =
        (fun n ω ↦ maximalCenteredTruncPartialSum X P
          (fun k ↦ (k : ℝ) ^ (1 / p) * (Ltilde (k : ℝ)) ^ (1 / p)) n ω /
          ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p))) := by
      funext n ω
      rw [hmax_eq n ω, hnorm_eq]
    exact heq ▸ hui_eq05_X'
  have hX_int : ∀ i ≥ 1, Integrable (X i) P := fun i hi ↦
    integrable_of_integrable_rpow_mul_slowlyVarying (hL_pos 1 zero_lt_one) hquot_mono
      (fun k _ ↦ (hX_meas k).aestronglyMeasurable) hui.1 hi
  have hb_pos : ∀ n : ℕ, n ≥ 1 → 0 < (n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    exact mul_pos (Real.rpow_pos_of_pos hn_pos _) (Real.rpow_pos_of_pos (hLtilde_pos _ hn_pos) _)
  exact ui_eq03_of_ui_eq05_and_ui_eq06 hX_int hb_pos hui_eq05
    (ui_eq06 hp_pos hconj hL_pos hLtilde_pos hf_mono hquot_mono
      (fun k _ ↦ (hX_meas k).aestronglyMeasurable) hui)

/-- Formulation of `thm_sufficiency_for_stochastic_domination_5` accepting Mathlib's
`MeasureTheory.UniformIntegrable` directly. -/
theorem thm_sufficiency_for_stochastic_domination_5_of_uniformIntegrable {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde)
    (hL_pos : ∀ x > 0, 0 < L x)
    (hLtilde : IsRegularSlowlyVarying Ltilde 1)
    (hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0))
    (hquot_mono : MonotoneOn (fun x : ℝ ↦ x ^ (p - 1) * L (x ^ p)) (Set.Ioi 0))
    {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hui : UniformIntegrable (fun n : {k : ℕ // 1 ≤ k} ↦ fun ω ↦
      |X n.1 ω| ^ p * L (|X n.1 ω| ^ p)) 1 P) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredMeanPartialSum X P n ω /
        ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)))
      atTop (fun _ ↦ (0 : ℝ)) :=
  thm_sufficiency_for_stochastic_domination_5 hp1 hp2 hconj hL_pos hLtilde hf_mono hquot_mono
    hind hX_meas ((uniformIntegrable_iff_isTailUniformIntegrable
      (fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p))).mp hui)

/-- **Theorem 4 (`1 < p < 2`)**: for `1 < p < 2`, `IsRegularSlowlyVarying L ((p - 1) / p)`
automatically implies both strict monotonicity of `x ↦ x ^ p * L (x ^ p)` on `[0, ∞)` and
monotonicity of `x ↦ x ^ (p - 1) * L (x ^ p)` on `(0, ∞)`, yielding the maximal WLLN without any
auxiliary monotonicity hypotheses. -/
theorem thm_sufficiency_for_stochastic_domination_5_of_one_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde)
    (hL : IsRegularSlowlyVarying L ((p - 1) / p))
    (hLtilde : IsRegularSlowlyVarying Ltilde 1)
    {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hui : IsTailUniformIntegrable (fun n ω ↦ |X n ω| ^ p * L (|X n ω| ^ p)) P) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredMeanPartialSum X P n ω /
        ((n : ℝ) ^ (1 / p) * (Ltilde (n : ℝ)) ^ (1 / p)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hL_pos : ∀ x > 0, 0 < L x := fun _ hx ↦ hL.pos hx
  have hquot_mono := monotoneOn_rpow_sub_one_mul_of_isRegularSlowlyVarying hp1 hL
  have hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ p * L (x ^ p)) (Set.Ici 0) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (hx : 0 ≤ x) with rfl | hx_pos
    · have hy_pos : 0 < y := hxy
      have h0 : (0 : ℝ) ^ p * L ((0 : ℝ) ^ p) = 0 := by simp [Real.zero_rpow hp_pos.ne']
      dsimp only
      rw [h0]
      exact mul_pos (Real.rpow_pos_of_pos hy_pos p) (hL_pos _ (Real.rpow_pos_of_pos hy_pos p))
    · have hy_pos : 0 < y := hx_pos.trans hxy
      have hq : x ^ (p - 1) * L (x ^ p) ≤ y ^ (p - 1) * L (y ^ p) :=
        hquot_mono hx_pos hy_pos hxy.le
      have hx_q_pos : 0 < x ^ (p - 1) * L (x ^ p) :=
        mul_pos (Real.rpow_pos_of_pos hx_pos _) (hL_pos _ (Real.rpow_pos_of_pos hx_pos p))
      have hmul : x * (x ^ (p - 1) * L (x ^ p)) < y * (y ^ (p - 1) * L (y ^ p)) :=
        calc x * (x ^ (p - 1) * L (x ^ p))
            < y * (x ^ (p - 1) * L (x ^ p)) := mul_lt_mul_of_pos_right hxy hx_q_pos
          _ ≤ y * (y ^ (p - 1) * L (y ^ p)) := mul_le_mul_of_nonneg_left hq hy_pos.le
      have hx_id : x * (x ^ (p - 1) * L (x ^ p)) = x ^ p * L (x ^ p) := by
        have hr : x * x ^ (p - 1) = x ^ p := by
          conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hx_pos, Real.rpow_one]
        rw [← mul_assoc, hr]
      have hy_id : y * (y ^ (p - 1) * L (y ^ p)) = y ^ p * L (y ^ p) := by
        have hr : y * y ^ (p - 1) = y ^ p := by
          conv_rhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hy_pos, Real.rpow_one]
        rw [← mul_assoc, hr]
      rwa [hx_id, hy_id] at hmul
  exact thm_sufficiency_for_stochastic_domination_5 hp1.le hp2 hconj hL_pos hLtilde
    hf_mono hquot_mono hind hX_meas hui

/-- **Sharp repair of Theorem 4 at `p = 1`**: when `p = 1`, assuming `IsRegularSlowlyVarying L 1`,
`IsRegularSlowlyVarying Ltilde 1`, `IsDeBruijnConjugate L Ltilde`, and that `L` is nondecreasing on
`(0, ∞)` (`MonotoneOn L (Set.Ioi 0)`), the maximal WLLN holds with normalizer `n * Ltilde n`. -/
theorem thm_sufficiency_for_stochastic_domination_5_of_p_eq_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {L Ltilde : ℝ → ℝ}
    (hconj : IsDeBruijnConjugate L Ltilde)
    (hL : IsRegularSlowlyVarying L 1)
    (hLtilde : IsRegularSlowlyVarying Ltilde 1)
    (hL_mono : MonotoneOn L (Set.Ioi 0))
    {X : ℕ → Ω → ℝ}
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hX_meas : ∀ i, Measurable (X i))
    (hui : IsTailUniformIntegrable (fun n ω ↦ |X n ω| * L |X n ω|) P) :
    TendstoInMeasure P
      (fun n ω ↦ maximalCenteredMeanPartialSum X P n ω / ((n : ℝ) * Ltilde (n : ℝ)))
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hf_mono : StrictMonoOn (fun x : ℝ ↦ x ^ (1 : ℝ) * L (x ^ (1 : ℝ))) (Set.Ici 0) := by
    simpa only [Real.rpow_one] using hL.strictMonoOn
  have hui' : IsTailUniformIntegrable (fun n ω ↦ |X n ω| ^ (1 : ℝ) * L (|X n ω| ^ (1 : ℝ))) P := by
    simpa only [Real.rpow_one] using hui
  have hmain := thm_sufficiency_for_stochastic_domination_5 le_rfl one_lt_two hconj
    (fun _ hx ↦ hL.pos hx) hLtilde hf_mono (monotoneOn_rpow_sub_one_mul_of_p_eq_one hL_mono)
    hind hX_meas hui'
  simpa only [div_self one_ne_zero, Real.rpow_one] using hmain

end Papers.arxiv_2208_00130
