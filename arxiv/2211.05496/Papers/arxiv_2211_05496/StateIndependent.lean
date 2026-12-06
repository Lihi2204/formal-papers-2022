module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamran Pentland, Massimiliano Tamborrino,
   T. J. Sullivan, "Error bound analysis of the stochastic parareal algorithm",
   arXiv:2211.05496, https://arxiv.org/abs/2211.05496. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05496.Recurrences
public import Papers.arxiv_2211_05496.Schemes

/-!
# Error Bounds for State-Independent Stochastic Parareal

This module derives superlinear and linear mean-square error bounds for the state-independent
stochastic parareal (SParareal) algorithm `Papers.arxiv_2211_05496.spararealIter` of Pentland,
Tamborrino, and Sullivan (arXiv:2211.05496).

## Main declarations

- `Papers.arxiv_2211_05496.spararealConstA`, `Papers.arxiv_2211_05496.spararealConstB`,
  `Papers.arxiv_2211_05496.spararealConstLambda`: Peter–Paul error-recurrence constants $A$, $B$,
  $\Lambda$.
- `Papers.arxiv_2211_05496.spararealInnerConstA`,
  `Papers.arxiv_2211_05496.spararealInnerConstB`,
  `Papers.arxiv_2211_05496.spararealInnerConstLambda`: sharpened inner-product constants $A'$,
  $B'$, $\Lambda'$ for centered independent perturbations.
- `Papers.arxiv_2211_05496.aestronglyMeasurable_spararealIter`,
  `Papers.arxiv_2211_05496.integrable_norm_sq_spararealIter`,
  `Papers.arxiv_2211_05496.integrable_norm_sub_sq_spararealIter`: automatic strong measurability
  and $L^2$ error integrability of `spararealIter` under probability measures.
- `Papers.arxiv_2211_05496.mse_spararealIter_succ_succ_le`,
  `Papers.arxiv_2211_05496.mse_spararealIter_one_succ_le`,
  `Papers.arxiv_2211_05496.mse_spararealIter_one_le`: double recurrence and first-sweep error
  bounds.
- `Papers.arxiv_2211_05496.mse_spararealIter_le_doubleRecBound`,
  `Papers.arxiv_2211_05496.superlinear_bound`: superlinear mean-square error bounds for
  state-independent SParareal.
- `Papers.arxiv_2211_05496.maxMse_spararealIter_one_le`,
  `Papers.arxiv_2211_05496.maxMse_spararealIter_succ_le`,
  `Papers.arxiv_2211_05496.linear_bound`, `Papers.arxiv_2211_05496.linear_bound_of_init`:
  linear maximal mean-square error bounds when $B < 1$.

## Source correspondence

- Eqs. (4.9)–(4.13) (`4_Convergence.tex:110–130`): `mse_spararealIter_succ_succ_le`,
  `mse_spararealIter_one_succ_le`.
- Theorem 4.6 (`4_Convergence.tex:89–96`):
  `mse_spararealIter_le_doubleRecBound`, `superlinear_bound`.
- Corollary 4.7 and Eq. (4.14) (`4_Convergence.tex:137–155`):
  `maxMse_spararealIter_one_le`, `maxMse_spararealIter_succ_le`, `linear_bound`,
  `linear_bound_of_init`.
- Remark 4.8 (`4_Convergence.tex:158–165`): `mse_spararealIter_one_le`.

## Formalization notes

- **Moment-order guard (Assumption 4.4, Theorem 4.6, Corollary 4.7,
  `4_Convergence.tex:68–71, 89–96, 122, 137–144`)**: allowing `rMax = 1` leaves second moments
  unguarded; repaired here by requiring `(2 : ℕ∞) ≤ rMax`. See `StateIndependentRefinements.lean`
  and `Papers/arxiv_2211_05496/README.md`.
-/

public section

noncomputable section

open MeasureTheory Filter

namespace Papers.arxiv_2211_05496

/-! ### 1. Convergence Constants -/

section Constants

/-- Predictor–corrector contraction-coupling constant
$A = C_1^2 \Delta T^{2p + 2} (2 + \Delta T^{-1})$ in the uncentered SParareal mean-square error
recurrence. -/
def spararealConstA (C₁ ΔT : ℝ) (p : ℕ) : ℝ :=
  C₁ ^ 2 * ΔT ^ (2 * p + 2) * (2 + ΔT⁻¹)

lemma spararealConstA_def (C₁ ΔT : ℝ) (p : ℕ) :
    spararealConstA C₁ ΔT p = C₁ ^ 2 * ΔT ^ (2 * p + 2) * (2 + ΔT⁻¹) := by rfl

/-- Coarse-propagator amplification constant $B = L_G^2 (1 + 2 \Delta T)$ in the uncentered
SParareal mean-square error recurrence. -/
def spararealConstB (L_G ΔT : ℝ) : ℝ :=
  L_G ^ 2 * (1 + 2 * ΔT)

lemma spararealConstB_def (L_G ΔT : ℝ) :
    spararealConstB L_G ΔT = L_G ^ 2 * (1 + 2 * ΔT) := by rfl

/-- Additive perturbation constant $\Lambda = C_2^2 \Delta T^{2q + 1} (2 + \Delta T^{-1})$ in the
uncentered state-independent SParareal mean-square error recurrence. -/
def spararealConstLambda (C₂ ΔT q : ℝ) : ℝ :=
  C₂ ^ 2 * ΔT ^ (2 * q + 1) * (2 + ΔT⁻¹)

lemma spararealConstLambda_def (C₂ ΔT q : ℝ) :
    spararealConstLambda C₂ ΔT q = C₂ ^ 2 * ΔT ^ (2 * q + 1) * (2 + ΔT⁻¹) := by rfl

lemma spararealConstA_nonneg (C₁ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) (p : ℕ) :
    0 ≤ spararealConstA C₁ ΔT p := by
  rw [spararealConstA_def]
  positivity

lemma spararealConstA_pos {C₁ ΔT : ℝ} (hC₁ : 0 < C₁) (hΔT : 0 < ΔT) (p : ℕ) :
    0 < spararealConstA C₁ ΔT p := by
  rw [spararealConstA_def]
  positivity

lemma spararealConstB_nonneg (L_G : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) :
    0 ≤ spararealConstB L_G ΔT := by
  rw [spararealConstB_def]
  positivity

lemma spararealConstB_pos {L_G ΔT : ℝ} (hL_G : 0 < L_G) (hΔT : 0 < ΔT) :
    0 < spararealConstB L_G ΔT := by
  rw [spararealConstB_def]
  positivity

lemma spararealConstLambda_nonneg (C₂ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) (q : ℝ) :
    0 ≤ spararealConstLambda C₂ ΔT q := by
  rw [spararealConstLambda_def]
  have hpow : 0 ≤ ΔT ^ (2 * q + 1) := Real.rpow_nonneg hΔT.le _
  positivity

lemma spararealConstLambda_pos {C₂ ΔT : ℝ} (hC₂ : 0 < C₂) (hΔT : 0 < ΔT) (q : ℝ) :
    0 < spararealConstLambda C₂ ΔT q := by
  rw [spararealConstLambda_def]
  have hpow : 0 < ΔT ^ (2 * q + 1) := Real.rpow_pos_of_pos hΔT _
  positivity

/-- Sharpened constant $A' = C_1^2 \Delta T^{2p + 2} (1 + \Delta T^{-1})$ for centered independent
perturbations in an inner product space. -/
def spararealInnerConstA (C₁ ΔT : ℝ) (p : ℕ) : ℝ :=
  C₁ ^ 2 * ΔT ^ (2 * p + 2) * (1 + ΔT⁻¹)

lemma spararealInnerConstA_def (C₁ ΔT : ℝ) (p : ℕ) :
    spararealInnerConstA C₁ ΔT p = C₁ ^ 2 * ΔT ^ (2 * p + 2) * (1 + ΔT⁻¹) := by rfl

/-- Sharpened constant $B' = L_G^2 (1 + \Delta T)$ for centered independent perturbations in an
inner product space. -/
def spararealInnerConstB (L_G ΔT : ℝ) : ℝ :=
  L_G ^ 2 * (1 + ΔT)

lemma spararealInnerConstB_def (L_G ΔT : ℝ) :
    spararealInnerConstB L_G ΔT = L_G ^ 2 * (1 + ΔT) := by rfl

/-- Sharpened perturbation constant $\Lambda' = C_2^2 \Delta T^{2q + 1}$ for centered independent
perturbations in an inner product space. -/
def spararealInnerConstLambda (C₂ ΔT q : ℝ) : ℝ :=
  C₂ ^ 2 * ΔT ^ (2 * q + 1)

lemma spararealInnerConstLambda_def (C₂ ΔT q : ℝ) :
    spararealInnerConstLambda C₂ ΔT q = C₂ ^ 2 * ΔT ^ (2 * q + 1) := by rfl

lemma spararealInnerConstA_nonneg (C₁ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) (p : ℕ) :
    0 ≤ spararealInnerConstA C₁ ΔT p := by
  rw [spararealInnerConstA_def]
  positivity

lemma spararealInnerConstB_nonneg (L_G : ℝ) {ΔT : ℝ} (hΔT : 0 ≤ ΔT) :
    0 ≤ spararealInnerConstB L_G ΔT := by
  rw [spararealInnerConstB_def]
  positivity

lemma spararealInnerConstLambda_nonneg (C₂ : ℝ) {ΔT : ℝ} (hΔT : 0 < ΔT) (q : ℝ) :
    0 ≤ spararealInnerConstLambda C₂ ΔT q := by
  rw [spararealInnerConstLambda_def]
  have hpow : 0 ≤ ΔT ^ (2 * q + 1) := Real.rpow_nonneg hΔT.le _
  positivity

end Constants

/-! ### 2. Automatic Measurability and Square-Integrability of `spararealIter` -/

section MeasurabilityAndIntegrability

private lemma lipschitzWith_defect {E : Type*} [SeminormedAddCommGroup E] {G F : E → E}
    {C₁ ΔT : ℝ} {p : ℕ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p) :
    LipschitzWith (C₁ * ΔT ^ (p + 1)).toNNReal (fun x ↦ F x - G x) := by
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  have hc₁ : 0 ≤ C₁ * ΔT ^ (p + 1) :=
    mul_nonneg hDefect.c₁_pos.le (pow_nonneg hDefect.step_pos.le _)
  simp only [Real.coe_toNNReal _ hc₁, dist_eq_norm]
  exact hDefect.norm_defect_sub_le u v

private lemma continuous_of_hasPropagatorLipschitz {E : Type*} [SeminormedAddCommGroup E]
    {G : E → E} {L_G : ℝ} (hLipG : HasPropagatorLipschitz G L_G) : Continuous G :=
  ((hasPropagatorLipschitz_iff_lipschitzWith G hLipG.pos).mp hLipG).continuous

private lemma continuous_defect {E : Type*} [SeminormedAddCommGroup E] {G F : E → E}
    {C₁ ΔT : ℝ} {p : ℕ} (hDefect : HasCoarseDefectBound G F C₁ ΔT p) :
    Continuous (fun x ↦ F x - G x) :=
  (lipschitzWith_defect hDefect).continuous

private lemma integrable_sq_add_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable (fun ω ↦ f ω ^ 2) P)
    (hf_meas : AEStronglyMeasurable f P) (a b : ℝ) :
    Integrable (fun ω ↦ (a + b * f ω) ^ 2) P := by
  refine Integrable.mono' ((integrable_const (2 * a ^ 2)).add (hf.const_mul (2 * b ^ 2))) ?_ ?_
  · exact (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hf_meas)).pow 2
  · refine ae_of_all P fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := norm_add_sq_le_two_mul (E := ℝ) a (b * f ω)
    rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs] at h
    calc
      (a + b * f ω) ^ 2 ≤ 2 * (a ^ 2 + (b * f ω) ^ 2) := h
      _ = 2 * a ^ 2 + 2 * b ^ 2 * f ω ^ 2 := by ring

private lemma integrable_norm_sq_comp_lipschitz {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [SeminormedAddCommGroup E] {Φ : E → E} {L : ℝ}
    (hL : 0 ≤ L) (hΦ : ∀ x y, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖)
    {X : Ω → E} (hXm : AEStronglyMeasurable X P) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖Φ (X ω)‖ ^ 2) P := by
  have hΦ_cont : Continuous Φ :=
    (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y ↦ by
      simp only [Real.coe_toNNReal L hL, dist_eq_norm]
      exact hΦ x y).continuous
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖Φ (X ω)‖ ^ 2) P :=
    (hΦ_cont.comp_aestronglyMeasurable hXm).norm.pow 2
  refine Integrable.mono' (integrable_sq_add_const_mul hX hXm.norm ‖Φ 0‖ L) hmeas ?_
  refine ae_of_all P fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖Φ (X ω)‖ ≤ ‖Φ 0‖ + L * ‖X ω‖ := by
    have htri := norm_le_norm_sub_add (Φ (X ω)) (Φ 0)
    have h0 := hΦ (X ω) 0
    rw [sub_zero] at h0
    linarith
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma integrable_norm_sq_add {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {X Y : Ω → E} (hXm : AEStronglyMeasurable X P)
    (hYm : AEStronglyMeasurable Y P) (hX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P)
    (hY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P) :
    Integrable (fun ω ↦ ‖X ω + Y ω‖ ^ 2) P := by
  refine Integrable.mono' ((hX.add hY).const_mul 2) ((hXm.add hYm).norm.pow 2) ?_
  refine ae_of_all P fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_add_sq_le_two_mul (X ω) (Y ω)

/-- Under a coarse defect bound and Lipschitz coarse propagator, every state-independent
SParareal iterate `spararealIter G F u₀ ξ k n` is `P`-a.e. strongly measurable whenever all slice
perturbations `ξ j m` are `P`-a.e. strongly measurable. -/
theorem aestronglyMeasurable_spararealIter {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [SeminormedAddCommGroup E] {G F : E → E} {u₀ : E} {ξ : ℕ → ℕ → Ω → E}
    {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hξ : ∀ j m, AEStronglyMeasurable (ξ j m) P) (k n : ℕ) :
    AEStronglyMeasurable (spararealIter G F u₀ ξ k n) P := by
  have hG_cont : Continuous G := continuous_of_hasPropagatorLipschitz hLipG
  have hD_cont : Continuous (fun x ↦ F x - G x) := continuous_defect hDefect
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    rw [show spararealIter G F u₀ ξ 0 n = fun _ ↦ seqTraj (fun _ ↦ G) u₀ n by
      ext ω; exact spararealIter_zero_iter G F u₀ ξ n ω]
    exact aestronglyMeasurable_const
  | one =>
    rw [show spararealIter G F u₀ ξ 1 n = fun _ ↦ classicParareal G F u₀ 1 n by
      ext ω; exact spararealIter_one_iter G F u₀ ξ n ω]
    exact aestronglyMeasurable_const
  | more k _ ih1 =>
    induction n with
    | zero =>
      rw [show spararealIter G F u₀ ξ (k + 2) 0 = fun _ ↦ u₀ by
        ext ω; exact spararealIter_zero_slice G F u₀ ξ (k + 2) ω]
      exact aestronglyMeasurable_const
    | succ m ihm =>
      rw [show spararealIter G F u₀ ξ (k + 2) (m + 1) =
          fun ω ↦ G (spararealIter G F u₀ ξ (k + 2) m ω) +
            (F (spararealIter G F u₀ ξ (k + 1) m ω) - G (spararealIter G F u₀ ξ (k + 1) m ω)) +
            if k + 1 < m then ξ (k + 1) m ω else 0 by
        ext ω
        exact spararealIter_succ_iter_succ_slice G F u₀ ξ (Nat.le_add_left 1 k) m ω]
      refine ((hG_cont.comp_aestronglyMeasurable ihm).add
        (hD_cont.comp_aestronglyMeasurable (ih1 m))).add ?_
      by_cases hlt : k + 1 < m
      · simpa [hlt] using hξ (k + 1) m
      · simpa [hlt] using aestronglyMeasurable_const

/-- Under a probability measure `P` and `HasBoundedMoments` with `(2 : ℕ∞) ≤ rMax`, the norm
squared `ω ↦ ‖spararealIter G F u₀ ξ k n ω‖ ^ 2` is integrable for every `k, n : ℕ`. -/
theorem integrable_norm_sq_spararealIter {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [SeminormedAddCommGroup E] {G F : E → E} {u₀ : E}
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax) (k n : ℕ) :
    Integrable (fun ω ↦ ‖spararealIter G F u₀ ξ k n ω‖ ^ 2) P := by
  have hcD : 0 ≤ C₁ * ΔT ^ (p + 1) :=
    mul_nonneg hDefect.c₁_pos.le (pow_nonneg hDefect.step_pos.le _)
  induction k using Nat.twoStepInduction generalizing n with
  | zero =>
    have hconst : (fun ω ↦ ‖spararealIter G F u₀ ξ 0 n ω‖ ^ 2) =
        fun _ ↦ ‖seqTraj (fun _ ↦ G) u₀ n‖ ^ 2 := by
      ext ω; rw [spararealIter_zero_iter]
    rw [hconst]
    exact integrable_const _
  | one =>
    have hconst : (fun ω ↦ ‖spararealIter G F u₀ ξ 1 n ω‖ ^ 2) =
        fun _ ↦ ‖classicParareal G F u₀ 1 n‖ ^ 2 := by
      ext ω; rw [spararealIter_one_iter]
    rw [hconst]
    exact integrable_const _
  | more k _ ih1 =>
    induction n with
    | zero =>
      have hconst : (fun ω ↦ ‖spararealIter G F u₀ ξ (k + 2) 0 ω‖ ^ 2) =
          fun _ ↦ ‖u₀‖ ^ 2 := by
        ext ω; rw [spararealIter_zero_slice]
      rw [hconst]
      exact integrable_const _
    | succ m ihm =>
      have hm_curr : AEStronglyMeasurable (spararealIter G F u₀ ξ (k + 2) m) P :=
        aestronglyMeasurable_spararealIter hDefect hLipG hMom.aestronglyMeasurable (k + 2) m
      have hm_prev : AEStronglyMeasurable (spararealIter G F u₀ ξ (k + 1) m) P :=
        aestronglyMeasurable_spararealIter hDefect hLipG hMom.aestronglyMeasurable (k + 1) m
      have hG_cont := continuous_of_hasPropagatorLipschitz hLipG
      have hD_cont := continuous_defect hDefect
      have hG_int : Integrable (fun ω ↦ ‖G (spararealIter G F u₀ ξ (k + 2) m ω)‖ ^ 2) P :=
        integrable_norm_sq_comp_lipschitz hLipG.pos.le hLipG.norm_sub_le hm_curr ihm
      have hD_int : Integrable
          (fun ω ↦ ‖F (spararealIter G F u₀ ξ (k + 1) m ω) -
            G (spararealIter G F u₀ ξ (k + 1) m ω)‖ ^ 2) P :=
        integrable_norm_sq_comp_lipschitz hcD hDefect.norm_defect_sub_le hm_prev (ih1 m)
      have hnoise_meas :
          AEStronglyMeasurable (fun ω ↦ if k + 1 < m then ξ (k + 1) m ω else 0) P := by
        by_cases hlt : k + 1 < m
        · simpa [hlt] using hMom.aestronglyMeasurable (k + 1) m
        · simpa [hlt] using aestronglyMeasurable_const
      have hnoise_int :
          Integrable (fun ω ↦ ‖if k + 1 < m then ξ (k + 1) m ω else 0‖ ^ 2) P := by
        by_cases hlt : k + 1 < m
        · simp only [hlt, ↓reduceIte]
          exact hMom.integrable_norm_sq hr₂ (Nat.le_add_left 1 k) (le_of_lt hlt)
        · simp only [hlt, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow]
          exact integrable_const _
      have hcomb := integrable_norm_sq_add
        ((hG_cont.comp_aestronglyMeasurable hm_curr).add
          (hD_cont.comp_aestronglyMeasurable hm_prev))
        hnoise_meas
        (integrable_norm_sq_add (hG_cont.comp_aestronglyMeasurable hm_curr)
          (hD_cont.comp_aestronglyMeasurable hm_prev) hG_int hD_int)
        hnoise_int
      refine hcomb.congr (ae_of_all P fun ω ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [← spararealIter_succ_iter_succ_slice G F u₀ ξ (Nat.le_add_left 1 k) m ω]

/-- Under a probability measure `P` and `HasBoundedMoments` with `(2 : ℕ∞) ≤ rMax`, the pointwise
squared error `ω ↦ ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2` is integrable for every
`k, n : ℕ`. -/
theorem integrable_norm_sub_sq_spararealIter {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [SeminormedAddCommGroup E] {G F : E → E} {u₀ : E} {u : ℕ → E}
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax) (k n : ℕ) :
    Integrable (fun ω ↦ ‖u n - spararealIter G F u₀ ξ k n ω‖ ^ 2) P := by
  have hm :=
    aestronglyMeasurable_spararealIter (u₀ := u₀) hDefect hLipG hMom.aestronglyMeasurable k n
  have hsq := integrable_norm_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom hr₂ k n
  have hneg := integrable_norm_sq_add aestronglyMeasurable_const hm.neg
    (integrable_const (‖u n‖ ^ 2)) (by simpa [norm_neg] using hsq)
  refine hneg.congr (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.neg_apply]
  rw [← sub_eq_add_neg]

end MeasurabilityAndIntegrability

/-! ### 3. Double Recurrence and First-Sweep Error Bounds -/

section StateIndependentRecurrences

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [SeminormedAddCommGroup E]

omit [IsProbabilityMeasure P] in
/-- Helper step bounding `mse P u U (k + 1) (n + 1)` from a pointwise splitting
`U (k + 1) (n + 1) ω = G (U (k + 1) n ω) + (F (U k n ω) - G (U k n ω)) + noise ω`. -/
private lemma mse_step_three_term_le {G F : E → E} {u : ℕ → E} {U : ℕ → ℕ → Ω → E}
    {C₁ L_G ΔT : ℝ} {p : ℕ} {k n : ℕ}
    (hExact : u (n + 1) = F (u n))
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (noise : Ω → E)
    (hstep : ∀ ω, U (k + 1) (n + 1) ω =
      G (U (k + 1) n ω) + (F (U k n ω) - G (U k n ω)) + noise ω)
    (hInt_curr : Integrable (fun ω ↦ ‖u n - U (k + 1) n ω‖ ^ 2) P)
    (hInt_prev : Integrable (fun ω ↦ ‖u n - U k n ω‖ ^ 2) P)
    (hInt_noise : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) P)
    (hInt_next : Integrable (fun ω ↦ ‖u (n + 1) - U (k + 1) (n + 1) ω‖ ^ 2) P)
    {Λnoise : ℝ} (hnoise_bound : (∫ ω, ‖noise ω‖ ^ 2 ∂P) ≤ Λnoise) :
    mse P u U (k + 1) (n + 1) ≤
      spararealConstA C₁ ΔT p * mse P u U k n +
        spararealConstB L_G ΔT * mse P u U (k + 1) n + Λnoise * (2 + ΔT⁻¹) := by
  have hΔT : 0 < ΔT := hDefect.step_pos
  have hpw : ∀ ω, ‖u (n + 1) - U (k + 1) (n + 1) ω‖ ^ 2 ≤
      (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2) +
        (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2) +
        (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 := by
    intro ω
    let W₁ : E := (F (u n) - G (u n)) - (F (U k n ω) - G (U k n ω))
    let W₂ : E := G (u n) - G (U (k + 1) n ω)
    let W₃ : E := -noise ω
    have hid : u (n + 1) - U (k + 1) (n + 1) ω = W₁ + W₂ + W₃ := by
      dsimp only [W₁, W₂, W₃]
      rw [hExact, hstep ω]
      abel
    have hthree := norm_add_three_sq_le_step W₁ W₂ W₃ hΔT
    have hW1_norm : ‖W₁‖ ^ 2 ≤ C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2 := by
      have h1 := hDefect.norm_defect_sub_le (u n) (U k n ω)
      have hsq : ‖W₁‖ ^ 2 ≤ (C₁ * ΔT ^ (p + 1) * ‖u n - U k n ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      refine hsq.trans_eq ?_
      rw [mul_pow, mul_pow, ← pow_mul]
      congr 2
      ring
    have hW2_norm : ‖W₂‖ ^ 2 ≤ L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2 := by
      have h2 := hLipG.norm_sub_le (u n) (U (k + 1) n ω)
      have hsq : ‖W₂‖ ^ 2 ≤ (L_G * ‖u n - U (k + 1) n ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
      rwa [mul_pow] at hsq
    have hW3_norm : ‖W₃‖ ^ 2 = ‖noise ω‖ ^ 2 := by
      dsimp only [W₃]; rw [norm_neg]
    have h2_pos : 0 ≤ 2 + ΔT⁻¹ := by positivity
    have h1_pos : 0 ≤ 1 + 2 * ΔT := by positivity
    rw [hid]
    calc
      ‖W₁ + W₂ + W₃‖ ^ 2 ≤
          (2 + ΔT⁻¹) * ‖W₁‖ ^ 2 + (1 + 2 * ΔT) * ‖W₂‖ ^ 2 + (2 + ΔT⁻¹) * ‖W₃‖ ^ 2 := hthree
      _ = (2 + ΔT⁻¹) * ‖W₁‖ ^ 2 + (1 + 2 * ΔT) * ‖W₂‖ ^ 2 + (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 := by
          rw [hW3_norm]
      _ ≤ (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2) +
            (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2) +
            (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 := by
          gcongr
  have hint_t1 : Integrable (fun ω ↦ (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) *
      ‖u n - U k n ω‖ ^ 2)) P := (hInt_prev.const_mul _).const_mul _
  have hint_t2 : Integrable (fun ω ↦ (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2)) P :=
    (hInt_curr.const_mul _).const_mul _
  have hint_t3 : Integrable (fun ω ↦ (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2) P :=
    hInt_noise.const_mul _
  have hmono : (∫ ω, ‖u (n + 1) - U (k + 1) (n + 1) ω‖ ^ 2 ∂P) ≤
      (∫ ω, (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2) ∂P) +
        (∫ ω, (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2) ∂P) +
        (∫ ω, (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 ∂P) := by
    calc
      ∫ ω, ‖u (n + 1) - U (k + 1) (n + 1) ω‖ ^ 2 ∂P ≤
          ∫ ω, (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2) +
            (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2) +
            (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 ∂P :=
        integral_mono hInt_next ((hint_t1.add hint_t2).add hint_t3) hpw
      _ = (∫ ω, (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2) +
              (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2) ∂P) +
            ∫ ω, (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 ∂P := integral_add (hint_t1.add hint_t2) hint_t3
      _ = (∫ ω, (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ‖u n - U k n ω‖ ^ 2) ∂P) +
            (∫ ω, (1 + 2 * ΔT) * (L_G ^ 2 * ‖u n - U (k + 1) n ω‖ ^ 2) ∂P) +
            ∫ ω, (2 + ΔT⁻¹) * ‖noise ω‖ ^ 2 ∂P := by rw [integral_add hint_t1 hint_t2]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul] at hmono
  rw [mse_def, mse_def, mse_def, spararealConstA_def, spararealConstB_def]
  have h2_pos : 0 ≤ 2 + ΔT⁻¹ := by positivity
  have hmul : (2 + ΔT⁻¹) * ∫ ω, ‖noise ω‖ ^ 2 ∂P ≤ Λnoise * (2 + ΔT⁻¹) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hnoise_bound h2_pos
  calc
    ∫ ω, ‖u (n + 1) - U (k + 1) (n + 1) ω‖ ^ 2 ∂P ≤
        (2 + ΔT⁻¹) * (C₁ ^ 2 * ΔT ^ (2 * p + 2) * ∫ ω, ‖u n - U k n ω‖ ^ 2 ∂P) +
          (1 + 2 * ΔT) * (L_G ^ 2 * ∫ ω, ‖u n - U (k + 1) n ω‖ ^ 2 ∂P) +
          (2 + ΔT⁻¹) * ∫ ω, ‖noise ω‖ ^ 2 ∂P := hmono
    _ ≤ C₁ ^ 2 * ΔT ^ (2 * p + 2) * (2 + ΔT⁻¹) * ∫ ω, ‖u n - U k n ω‖ ^ 2 ∂P +
          L_G ^ 2 * (1 + 2 * ΔT) * ∫ ω, ‖u n - U (k + 1) n ω‖ ^ 2 ∂P +
          Λnoise * (2 + ΔT⁻¹) := by
        linarith

/-- Coupled double recurrence for state-independent SParareal: for every sweep $k \ge 1$ and
slice $n < N$,
$e^{k+1}_{n+1} \le A e^k_n + B e^{k+1}_n + \Lambda$. -/
theorem mse_spararealIter_succ_succ_le {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hu : IsExactFlowOn F N u)
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n < N) :
    mse P u (spararealIter G F u₀ ξ) (k + 1) (n + 1) ≤
      spararealConstA C₁ ΔT p * mse P u (spararealIter G F u₀ ξ) k n +
        spararealConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) (k + 1) n +
        spararealConstLambda C₂ ΔT q := by
  let noise : Ω → E := fun ω ↦ if k < n then ξ k n ω else 0
  have hnoise_int : Integrable (fun ω ↦ ‖noise ω‖ ^ 2) P := by
    by_cases hlt : k < n
    · simp only [noise, hlt, ↓reduceIte]
      exact hMom.integrable_norm_sq hr₂ hk hlt.le
    · simp only [noise, hlt, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]
      exact integrable_const _
  have hnoise_bound : (∫ ω, ‖noise ω‖ ^ 2 ∂P) ≤ C₂ ^ 2 * ΔT ^ (2 * q + 1) := by
    by_cases hlt : k < n
    · simp only [noise, hlt, ↓reduceIte]
      exact hMom.integral_norm_sq_le hr₂ hk hlt.le
    · simp only [noise, hlt, ↓reduceIte, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, integral_zero]
      have hpow : 0 ≤ ΔT ^ (2 * q + 1) := Real.rpow_nonneg hDefect.step_pos.le _
      positivity
  have hstep := mse_step_three_term_le (hu.succ hn) hDefect hLipG noise
    (fun ω ↦ spararealIter_succ_iter_succ_slice G F u₀ ξ hk n ω)
    (integrable_norm_sub_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom hr₂ (k + 1) n)
    (integrable_norm_sub_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom hr₂ k n)
    hnoise_int
    (integrable_norm_sub_sq_spararealIter (u₀ := u₀) hDefect hLipG hMom hr₂ (k + 1) (n + 1))
    hnoise_bound
  refine hstep.trans_eq ?_
  rw [spararealConstLambda_def]

/-- First-sweep recurrence for state-independent SParareal: for every slice $n < N$,
$e^1_{n+1} \le A \hat{e}^0 + B e^1_n$ (assuming $u(0) = u_0$). -/
theorem mse_spararealIter_one_succ_le {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (ξ : ℕ → ℕ → Ω → E) {n : ℕ} (hn : n < N) :
    mse P u (spararealIter G F u₀ ξ) 1 (n + 1) ≤
      spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0 +
        spararealConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) 1 n := by
  have hzero_int : Integrable (fun _ : Ω ↦ ‖(0 : E)‖ ^ 2) P := integrable_const _
  have hint0 : Integrable (fun ω ↦ ‖u n - spararealIter G F u₀ ξ 0 n ω‖ ^ 2) P := by
    have hconst : (fun ω ↦ ‖u n - spararealIter G F u₀ ξ 0 n ω‖ ^ 2) =
        fun _ ↦ ‖u n - seqTraj (fun _ ↦ G) u₀ n‖ ^ 2 := by
      ext ω; rw [spararealIter_zero_iter]
    rw [hconst]
    exact integrable_const _
  have hint1 : Integrable (fun ω ↦ ‖u n - spararealIter G F u₀ ξ 1 n ω‖ ^ 2) P := by
    have hconst : (fun ω ↦ ‖u n - spararealIter G F u₀ ξ 1 n ω‖ ^ 2) =
        fun _ ↦ ‖u n - classicParareal G F u₀ 1 n‖ ^ 2 := by
      ext ω; rw [spararealIter_one_iter]
    rw [hconst]
    exact integrable_const _
  have hint1' : Integrable (fun ω ↦ ‖u (n + 1) - spararealIter G F u₀ ξ 1 (n + 1) ω‖ ^ 2) P := by
    have hconst : (fun ω ↦ ‖u (n + 1) - spararealIter G F u₀ ξ 1 (n + 1) ω‖ ^ 2) =
        fun _ ↦ ‖u (n + 1) - classicParareal G F u₀ 1 (n + 1)‖ ^ 2 := by
      ext ω; rw [spararealIter_one_iter]
    rw [hconst]
    exact integrable_const _
  have hstep := mse_step_three_term_le (P := P) (u := u) (U := spararealIter G F u₀ ξ)
    (k := 0) (n := n) (hu.succ hn) hDefect hLipG (fun _ ↦ (0 : E))
    (fun ω ↦ by rw [spararealIter_one_succ_slice, add_zero])
    hint1 hint0 hzero_int hint1' (Λnoise := 0) (by simp)
  rw [zero_mul, add_zero] at hstep
  have h0_le : mse P u (spararealIter G F u₀ ξ) 0 n ≤
      maxMse P u (spararealIter G F u₀ ξ) N 0 := by
    cases n with
    | zero =>
      rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ le_rfl (Nat.zero_le N)]
      exact maxMse_nonneg P u _ N 0
    | succ m =>
      exact mse_le_maxMse P u _ (Nat.succ_pos m) hn.le 0
  have hA_nonneg : 0 ≤ spararealConstA C₁ ΔT p := spararealConstA_nonneg C₁ hDefect.step_pos p
  calc
    mse P u (spararealIter G F u₀ ξ) 1 (n + 1) ≤
        spararealConstA C₁ ΔT p * mse P u (spararealIter G F u₀ ξ) 0 n +
          spararealConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) 1 n := hstep
    _ ≤ spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0 +
          spararealConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) 1 n := by
        gcongr

/-- Deterministic first-sweep closed-form bound: for every $1 \le n \le N$,
$e^1_n \le \hat{e}^0 A \sum_{i = 0}^{n - 2} B^i$. Note $e^1_1 = 0$ is handled cleanly by the empty
sum at $n = 1$. -/
theorem mse_spararealIter_one_le {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (ξ : ℕ → ℕ → Ω → E) {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    mse P u (spararealIter G F u₀ ξ) 1 n ≤
      maxMse P u (spararealIter G F u₀ ξ) N 0 * spararealConstA C₁ ΔT p *
        ∑ i ∈ Finset.range (n - 1), spararealConstB L_G ΔT ^ i := by
  have he11 : mse P u (spararealIter G F u₀ ξ) 1 1 ≤ 0 := by
    rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ le_rfl (hn1.trans hnN)]
  have hrec : ∀ m, 1 ≤ m → m < N →
      mse P u (spararealIter G F u₀ ξ) 1 (m + 1) ≤
        spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0 +
          spararealConstB L_G ΔT * mse P u (spararealIter G F u₀ ξ) 1 m :=
    fun m _ hmN ↦ mse_spararealIter_one_succ_le hu₀ hu hDefect hLipG ξ hmN
  have hbound := first_sweep_rec_le (spararealConstB_nonneg L_G hDefect.step_pos.le) he11 hrec
    hn1 hnN
  refine hbound.trans_eq ?_
  ring

end StateIndependentRecurrences

/-! ### 4. Superlinear and Linear Error Bounds for State-Independent Perturbations -/

section MainStateIndependentBounds

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [SeminormedAddCommGroup E]

private lemma div_linear_step {b x a y l : ℝ} (hpos : 0 < 1 - b)
    (hmul : (1 - b) * x ≤ a * y + l) :
    x ≤ (a / (1 - b)) * y + l / (1 - b) := by
  have hdiv : x ≤ (a * y + l) / (1 - b) := (le_div_iff₀' hpos).mpr hmul
  refine hdiv.trans_eq ?_
  ring

/-- General `doubleRecBound` form of the state-independent superlinear error bound, holding for all
$k \ge 1$ and $n \le N$. -/
theorem mse_spararealIter_le_doubleRecBound {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    {k n : ℕ} (hk : 1 ≤ k) (hn : n ≤ N) :
    mse P u (spararealIter G F u₀ ξ) k n ≤
      doubleRecBound
        (spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0)
        (spararealConstA C₁ ΔT p) (spararealConstB L_G ΔT) (spararealConstLambda C₂ ΔT q) k n := by
  have he0 : ∀ j, 1 ≤ j → mse P u (spararealIter G F u₀ ξ) j 0 ≤ 0 := by
    intro j _
    rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le j) (Nat.zero_le N)]
  exact double_rec_le
    (spararealConstA_nonneg C₁ hDefect.step_pos p)
    (spararealConstB_nonneg L_G hDefect.step_pos.le)
    he0
    (fun m hm ↦ mse_spararealIter_one_succ_le hu₀ hu hDefect hLipG ξ hm)
    (fun j hj m hm ↦ mse_spararealIter_succ_succ_le hu hDefect hLipG hMom hr₂ hj hm)
    hk hn

/-- **Superlinear error bound for state-independent perturbations**:
for any $2 \le k \le n \le N$ (and hence in particular for $2 \le k < n \le N$), under exact fine
flow, coarse defect Lipschitz bound, coarse propagator Lipschitz bound, and bounded perturbation
moments up to order `rMax ≥ 2` (`(2 : ℕ∞) ≤ rMax`),
$e^k_n \le D A^{k - 1} \sum_{\ell = 0}^{n - k} \binom{\ell + k - 1}{\ell} B^\ell
+ \Lambda \sum_{j = 0}^{k - 2} \sum_{\ell = 0}^{n - (j + 1)} \binom{\ell + j}{\ell} A^j B^\ell$,
where $A = C_1^2 \Delta T^{2p + 2} (2 + \Delta T^{-1})$, $B = L_G^2 (1 + 2 \Delta T)$,
$\Lambda = C_2^2 \Delta T^{2q + 1} (2 + \Delta T^{-1})$, and $D = A \hat{e}^0$. -/
theorem superlinear_bound {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) (hn : n ≤ N) :
    mse P u (spararealIter G F u₀ ξ) k n ≤
      (spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0) *
          spararealConstA C₁ ΔT p ^ (k - 1) *
          (∑ ℓ ∈ Finset.Iic (n - k),
            (Nat.choose (ℓ + k - 1) ℓ : ℝ) * spararealConstB L_G ΔT ^ ℓ) +
        spararealConstLambda C₂ ΔT q *
          ∑ j ∈ Finset.Iic (k - 2), ∑ ℓ ∈ Finset.Iic (n - (j + 1)),
            (Nat.choose (ℓ + j) ℓ : ℝ) *
              spararealConstA C₁ ΔT p ^ j * spararealConstB L_G ΔT ^ ℓ := by
  have he0 : ∀ j, 1 ≤ j → mse P u (spararealIter G F u₀ ξ) j 0 ≤ 0 := by
    intro j _
    rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le j) (Nat.zero_le N)]
  exact double_rec_le_paper_sum
    (spararealConstA_nonneg C₁ hDefect.step_pos p)
    (spararealConstB_nonneg L_G hDefect.step_pos.le)
    he0
    (fun m hm ↦ mse_spararealIter_one_succ_le hu₀ hu hDefect hLipG ξ hm)
    (fun j hj m hm ↦ mse_spararealIter_succ_succ_le hu hDefect hLipG hMom hr₂ hj hm)
    hk hkn hn

/-- First-sweep maximal mean-square error bound when $B < 1$:
$\hat{e}^1 \le \frac{A}{1 - B} \hat{e}^0$. -/
theorem maxMse_spararealIter_one_le {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {C₁ L_G ΔT : ℝ} {p : ℕ}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hB : spararealConstB L_G ΔT < 1) (ξ : ℕ → ℕ → Ω → E) :
    maxMse P u (spararealIter G F u₀ ξ) N 1 ≤
      (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) *
        maxMse P u (spararealIter G F u₀ ξ) N 0 := by
  by_cases hN : 1 ≤ N
  · have hB_pos : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB
    have hB_nonneg : 0 ≤ spararealConstB L_G ΔT := spararealConstB_nonneg L_G hDefect.step_pos.le
    have hsup : maxMse P u (spararealIter G F u₀ ξ) N 1 ≤
        spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0 +
          spararealConstB L_G ΔT * maxMse P u (spararealIter G F u₀ ξ) N 1 := by
      rw [maxMse_le_iff P u _ hN 1]
      intro n hn1 hnN
      cases n with
      | zero => omega
      | succ m =>
        have hm_lt : m < N := hnN
        have hrec := mse_spararealIter_one_succ_le (P := P) hu₀ hu hDefect hLipG ξ hm_lt
        have hm_bound : mse P u (spararealIter G F u₀ ξ) 1 m ≤
            maxMse P u (spararealIter G F u₀ ξ) N 1 := by
          cases m with
          | zero =>
            rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le 1) (Nat.zero_le N)]
            exact maxMse_nonneg P u _ N 1
          | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm_lt.le 1
        exact hrec.trans (by gcongr)
    have hmul : (1 - spararealConstB L_G ΔT) * maxMse P u (spararealIter G F u₀ ξ) N 1 ≤
        spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N 0 := by
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hB_pos]
    linarith
  · simp only [Nat.not_le, Nat.lt_one_iff] at hN
    subst hN
    simp [maxMse_zero]

/-- Single-step maximal mean-square error recurrence when $B < 1$: for every sweep $k \ge 1$,
$\hat{e}^{k+1} \le \frac{A}{1 - B} \hat{e}^k + \frac{\Lambda}{1 - B}$. -/
theorem maxMse_spararealIter_succ_le {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hB : spararealConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealIter G F u₀ ξ) N (k + 1) ≤
      (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) *
          maxMse P u (spararealIter G F u₀ ξ) N k +
        spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT) := by
  by_cases hN : 1 ≤ N
  · have hB_pos : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB
    have hB_nonneg : 0 ≤ spararealConstB L_G ΔT := spararealConstB_nonneg L_G hDefect.step_pos.le
    have hA_nonneg : 0 ≤ spararealConstA C₁ ΔT p := spararealConstA_nonneg C₁ hDefect.step_pos p
    have hsup : maxMse P u (spararealIter G F u₀ ξ) N (k + 1) ≤
        spararealConstA C₁ ΔT p * maxMse P u (spararealIter G F u₀ ξ) N k +
          spararealConstB L_G ΔT * maxMse P u (spararealIter G F u₀ ξ) N (k + 1) +
          spararealConstLambda C₂ ΔT q := by
      rw [maxMse_le_iff P u _ hN (k + 1)]
      intro n hn1 hnN
      cases n with
      | zero => omega
      | succ m =>
        have hm_lt : m < N := hnN
        have hrec := mse_spararealIter_succ_succ_le (P := P) (u₀ := u₀)
          hu hDefect hLipG hMom hr₂ hk hm_lt
        have hk_bound : mse P u (spararealIter G F u₀ ξ) k m ≤
            maxMse P u (spararealIter G F u₀ ξ) N k := by
          cases m with
          | zero =>
            rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le k) (Nat.zero_le N)]
            exact maxMse_nonneg P u _ N k
          | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm_lt.le k
        have hk1_bound : mse P u (spararealIter G F u₀ ξ) (k + 1) m ≤
            maxMse P u (spararealIter G F u₀ ξ) N (k + 1) := by
          cases m with
          | zero =>
            rw [mse_spararealIter_eq_zero_of_le P hu₀ hu ξ (Nat.zero_le _) (Nat.zero_le N)]
            exact maxMse_nonneg P u _ N (k + 1)
          | succ r => exact mse_le_maxMse P u _ (Nat.succ_pos r) hm_lt.le (k + 1)
        exact hrec.trans (by gcongr)
    exact div_linear_step hB_pos (by linarith)
  · simp only [Nat.not_le, Nat.lt_one_iff] at hN
    subst hN
    have hB_pos : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB
    have hLam_nonneg : 0 ≤ spararealConstLambda C₂ ΔT q :=
      spararealConstLambda_nonneg C₂ hDefect.step_pos q
    rw [maxMse_zero, maxMse_zero, mul_zero, zero_add]
    exact div_nonneg hLam_nonneg hB_pos.le

/-- **Linear error bound for state-independent perturbations**: whenever $B < 1$, for all $1 \le k$
(and hence in particular $2 \le k \le N$),
$\hat{e}^k \le \hat{e}^1 \left(\frac{A}{1 - B}\right)^{k - 1} +
\frac{\Lambda}{1 - B} \sum_{j = 0}^{k - 2} \left(\frac{A}{1 - B}\right)^j$. -/
theorem linear_bound {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hB : spararealConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealIter G F u₀ ξ) N k ≤
      maxMse P u (spararealIter G F u₀ ξ) N 1 *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ (k - 1) +
        (spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT)) *
          ∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j := by
  have hB_pos : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB
  have ha : 0 ≤ spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) :=
    div_nonneg (spararealConstA_nonneg C₁ hDefect.step_pos p) hB_pos.le
  exact affine_rec_le ha
    (fun j hj _ ↦ maxMse_spararealIter_succ_le hu₀ hu hDefect hLipG hMom hr₂ hB hj) hk le_rfl

/-- Combined linear maximal mean-square error bound in terms of the initial sweep $\hat{e}^0$: for
$B < 1$ and $k \ge 1$,
$\hat{e}^k \le \hat{e}^0 \left(\frac{A}{1 - B}\right)^k +
\frac{\Lambda}{1 - B} \sum_{j = 0}^{k - 2} \left(\frac{A}{1 - B}\right)^j$. -/
theorem linear_bound_of_init {G F : E → E} {u₀ : E} {N : ℕ} {u : ℕ → E}
    (hu₀ : u 0 = u₀) (hu : IsExactFlowOn F N u)
    {ξ : ℕ → ℕ → Ω → E} {C₁ L_G C₂ ΔT q : ℝ} {p : ℕ} {rMax : ℕ∞}
    (hDefect : HasCoarseDefectBound G F C₁ ΔT p)
    (hLipG : HasPropagatorLipschitz G L_G)
    (hMom : HasBoundedMoments P ξ C₂ ΔT q rMax) (hr₂ : (2 : ℕ∞) ≤ rMax)
    (hB : spararealConstB L_G ΔT < 1) {k : ℕ} (hk : 1 ≤ k) :
    maxMse P u (spararealIter G F u₀ ξ) N k ≤
      maxMse P u (spararealIter G F u₀ ξ) N 0 *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k +
        (spararealConstLambda C₂ ΔT q / (1 - spararealConstB L_G ΔT)) *
          ∑ j ∈ Finset.range (k - 1),
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ j := by
  have hB_pos : 0 < 1 - spararealConstB L_G ΔT := sub_pos.mpr hB
  have ha : 0 ≤ spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT) :=
    div_nonneg (spararealConstA_nonneg C₁ hDefect.step_pos p) hB_pos.le
  have he1 := maxMse_spararealIter_one_le (P := P) hu₀ hu hDefect hLipG hB ξ
  have hlin := linear_bound hu₀ hu hDefect hLipG hMom hr₂ hB hk
  have hpow : maxMse P u (spararealIter G F u₀ ξ) N 1 *
        (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ (k - 1) ≤
      maxMse P u (spararealIter G F u₀ ξ) N 0 *
        (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k := by
    calc
      maxMse P u (spararealIter G F u₀ ξ) N 1 *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ (k - 1) ≤
        ((spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) *
            maxMse P u (spararealIter G F u₀ ξ) N 0) *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right he1 (pow_nonneg ha _)
      _ = maxMse P u (spararealIter G F u₀ ξ) N 0 *
          ((spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ (k - 1) *
            (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT))) := by ring
      _ = maxMse P u (spararealIter G F u₀ ξ) N 0 *
          (spararealConstA C₁ ΔT p / (1 - spararealConstB L_G ΔT)) ^ k := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
  linarith

end MainStateIndependentBounds

end Papers.arxiv_2211_05496

end
