module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Sébastien Bubeck, Sinho
   Chewi, Yin Tat Lee, Felipe Suarez, Yi Zhang, "Learning threshold neurons via the "edge of
   stability"", arXiv:2212.07469 (v1), https://arxiv.org/abs/2212.07469v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2212_07469.Losses
public import Papers.arxiv_2212_07469.SingleNeuronBasic

/-!
# Single-Neuron Linear Network: Threshold Crossing and Initial Gap

Formalization in Lean with standard Lean axioms of the threshold crossing dichotomy and the
initial crossing-gap lower bound for the single-neuron objective $f(x, y) = \ell(x y)$.

## Main declarations

- `gd_crossing_dichotomy`, `singleNeuron_crossing`, `gd_crossing_time_or_limit`: threshold
  crossing dichotomy and existence of a finite crossing time $t_{\mathrm{cr}} \ge 1$ or
  limiting sharpness $2/\eta$.
- `gdY_sq_succ_ge`, `singleNeuron_initial_gap`: single-step lower bound on $y_{t+1}^2$ and the
  initial crossing gap $y_{t_{\mathrm{cr}}+1}^2 \ge 2/\eta - 2\eta s_{t_{\mathrm{cr}}}^2$.

## Source correspondence

`main_neurips.tex` (`arXiv:2212.07469v1`, Section C.2):
- `\label{lemma:crossing}`: `gd_crossing_dichotomy`, `singleNeuron_crossing`,
  `gd_crossing_time_or_limit`.
- `\label{lem:initial_gap}`: `gdY_sq_succ_ge`, `singleNeuron_initial_gap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InnerProductSpace Module Real Set
open scoped Topology

namespace Papers.arxiv_2212_07469

/-! ### Threshold Crossing Dichotomy and Initial Gap -/

section CrossingAndInitialGap

/-- General crossing dichotomy: under `(A1)`, $\eta \in (0, 1)$, and $|x_0| < y_0$, if $x_t \ne 0$
for all $t$, then $(x_t, y_t) \to (0, y_\infty)$ with $y_\infty > 0$ and $y_\infty^2 \le 2/\eta$. -/
theorem gd_crossing_dichotomy {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) (hne : ∀ t : ℕ, gdX ℓ η x₀ y₀ t ≠ 0) :
    ∃ y_inf > 0,
      Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧
      y_inf ^ 2 ≤ 2 / η := by
  obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend⟩ := gd_converges (ℓ := ℓ) hη₀ hη₁ hxy
  refine ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, ?_⟩
  by_contra hgt
  push Not at hgt
  set ε : ℝ := η * y_inf ^ 2 - 2
  have hε : 0 < ε := by
    have h1 := (div_lt_iff₀ hη₀).mp hgt
    linarith
  set ε' : ℝ := ε / (2 * (2 + ε))
  have hε' : 0 < ε' := by positivity
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 1 - ε' < deriv ℓ s / s :=
    (tendsto_deriv_div_zero (ℓ := ℓ)).eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ', hδ', hball⟩ := Metric.mem_nhdsWithin_iff.mp hev
  have hy₀_pos : 0 < y₀ := lt_of_le_of_lt (abs_nonneg x₀) hxy
  set δ : ℝ := δ' / y₀
  have hδ : 0 < δ := div_pos hδ' hy₀_pos
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hx_tend δ hδ
  have hprop (t : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy t
  have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη₀ hη₁ hxy
  have hstep_gt : ∀ t : ℕ, |gdX ℓ η x₀ y₀ t| < δ →
      |gdX ℓ η x₀ y₀ t| < |gdX ℓ η x₀ y₀ (t + 1)| := by
    intro t hxt
    set x := gdX ℓ η x₀ y₀ t
    set y := gdY ℓ η x₀ y₀ t
    have hx_ne : x ≠ 0 := hne t
    have hy_pos : 0 < y := (hprop t).1
    have hy_le0 : y ≤ y₀ := hy_anti (Nat.zero_le t)
    have hy_ge_inf : y_inf ≤ y :=
      le_of_tendsto hy_tend ((eventually_ge_atTop t).mono fun _ hm ↦ hy_anti hm)
    have hxy_ne : x * y ≠ 0 := mul_ne_zero hx_ne hy_pos.ne'
    have hxy_lt : |x * y| < δ' := by
      rw [abs_mul, abs_of_pos hy_pos]
      calc
        |x| * y ≤ |x| * y₀ := mul_le_mul_of_nonneg_left hy_le0 (abs_nonneg x)
        _ < δ * y₀ := mul_lt_mul_of_pos_right hxt hy₀_pos
        _ = δ' := div_mul_cancel₀ δ' hy₀_pos.ne'
    have hs_mem : x * y ∈ Metric.ball (0 : ℝ) δ' ∩ {0}ᶜ :=
      ⟨by simpa [Real.dist_eq] using hxy_lt, hxy_ne⟩
    have hr_gt : 1 - ε' < deriv ℓ (x * y) / (x * y) := hball hs_mem
    have hy_sq_ge : (2 + ε) / η ≤ y ^ 2 := by
      have heq : (2 + ε) / η = y_inf ^ 2 := by
        dsimp [ε]
        field_simp [hη₀.ne']
        ring
      rw [heq]
      exact pow_le_pow_left₀ hy_inf_pos.le hy_ge_inf 2
    have hηy2 : 2 + ε ≤ η * y ^ 2 := (div_le_iff₀ hη₀).mp hy_sq_ge |>.trans_eq (mul_comm _ _)
    have hprod_gt : 2 + ε / 2 < η * (deriv ℓ (x * y) / (x * y)) * y ^ 2 := by
      have h1 : (2 + ε) * (1 - ε') = 2 + ε / 2 := by
        dsimp [ε']
        have hne2 : 2 + ε ≠ 0 := by linarith
        field_simp [hne2]
        ring
      have h2 : (2 + ε) * (1 - ε') < (η * y ^ 2) * (deriv ℓ (x * y) / (x * y)) := by
        have hpos1 : 0 < 1 - ε' := by
          dsimp [ε']
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        exact mul_lt_mul' hηy2 hr_gt hpos1.le (by positivity)
      linarith
    have hx_succ_eq : gdX ℓ η x₀ y₀ (t + 1) =
        (1 - η * (deriv ℓ (x * y) / (x * y)) * y ^ 2) * x := by
      change gdStepX ℓ η x y = _
      rw [gdStepX_def]
      field_simp [hx_ne, hy_pos.ne']
    have hfac_gt : 1 < |1 - η * (deriv ℓ (x * y) / (x * y)) * y ^ 2| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [hx_succ_eq, abs_mul]
    exact lt_mul_of_one_lt_left (abs_pos.mpr hx_ne) hfac_gt
  have hx_ge_T : ∀ k : ℕ, |gdX ℓ η x₀ y₀ T| ≤ |gdX ℓ η x₀ y₀ (T + k)| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkT : T ≤ T + k := Nat.le_add_right T k
      have hTk : |gdX ℓ η x₀ y₀ (T + k)| < δ := by
        simpa [Real.dist_eq] using hT (T + k) hkT
      exact ih.trans (hstep_gt (T + k) hTk).le
  have hlim_ge : |gdX ℓ η x₀ y₀ T| ≤ 0 := by
    have hshift : Tendsto (fun k : ℕ ↦ |gdX ℓ η x₀ y₀ (T + k)|) atTop (𝓝 |0|) :=
      (hx_tend.abs).comp ((tendsto_add_atTop_nat T).congr fun k ↦ Nat.add_comm k T)
    rw [abs_zero] at hshift
    exact ge_of_tendsto hshift (Eventually.of_forall hx_ge_T)
  have hxT_pos : 0 < |gdX ℓ η x₀ y₀ T| := abs_pos.mpr (hne T)
  linarith

/-- Threshold crossing lemma for the paper's initialization
$(x_0, y_0) = \sqrt{(2+\delta)/\eta}(\tilde x, \tilde y)$: either $x_t = 0$ for some $t$, or
gradient descent converges to $(0, y_\infty)$ with $y_\infty^2 \le 2/\eta$. -/
theorem singleNeuron_crossing {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ]
    {xTil yTil δ η : ℝ} (hx : 0 < xTil) (hyx : xTil < yTil) (hdiff : yTil ^ 2 - xTil ^ 2 = 1)
    (hδ : 0 < δ) (hη₀ : 0 < η) (hη₁ : η < 1) :
    let x₀ := Real.sqrt ((2 + δ) / η) * xTil
    let y₀ := Real.sqrt ((2 + δ) / η) * yTil
    (∃ t : ℕ, gdX ℓ η x₀ y₀ t = 0) ∨
      ∃ y_inf > 0, Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
        Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧ y_inf ^ 2 ≤ 2 / η := by
  dsimp only
  set x₀ := Real.sqrt ((2 + δ) / η) * xTil
  set y₀ := Real.sqrt ((2 + δ) / η) * yTil
  have hrt_pos : 0 < Real.sqrt ((2 + δ) / η) := Real.sqrt_pos.mpr (div_pos (by linarith) hη₀)
  have hD₀ : y₀ ^ 2 - x₀ ^ 2 = (2 + δ) / η := by
    dsimp [x₀, y₀]
    rw [mul_pow, mul_pow, Real.sq_sqrt (div_pos (by linarith) hη₀).le]
    calc
      (2 + δ) / η * yTil ^ 2 - (2 + δ) / η * xTil ^ 2
        = (2 + δ) / η * (yTil ^ 2 - xTil ^ 2) := by ring
      _ = (2 + δ) / η := by rw [hdiff, mul_one]
  have hxy : |x₀| < y₀ := by
    have hx₀_pos : 0 < x₀ := mul_pos hrt_pos hx
    have hy₀_pos : 0 < y₀ := mul_pos hrt_pos (hx.trans hyx)
    rw [abs_of_pos hx₀_pos]
    have hlt_sq : x₀ ^ 2 < y₀ ^ 2 := by linarith [div_pos (by linarith : 0 < 2 + δ) hη₀]
    exact (abs_lt_of_sq_lt_sq' hlt_sq hy₀_pos.le).2
  by_cases hhit : ∃ t : ℕ, gdX ℓ η x₀ y₀ t = 0
  · exact Or.inl hhit
  · push Not at hhit
    exact Or.inr (gd_crossing_dichotomy hη₀ hη₁ hxy hhit)

/-- Crossing-time or exact-limit dichotomy when $2/\eta < y_0^2$ and iterates avoid $x_t = 0$
before crossing $2/\eta$: either $y_\infty^2 = 2/\eta$, or there is a first crossing iteration
$t_{\mathrm{cr}} \ge 1$ with $y_{t_{\mathrm{cr}}}^2 < 2/\eta \le y_{t_{\mathrm{cr}}-1}^2$. -/
theorem gd_crossing_time_or_limit {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {η x₀ y₀ : ℝ}
    (hη₀ : 0 < η) (hη₁ : η < 1) (hxy : |x₀| < y₀) (hx₀_ne : x₀ ≠ 0) (hy₀_gt : 2 / η < y₀ ^ 2)
    (h_nz : ∀ t : ℕ, 1 ≤ t → 2 / η < gdY ℓ η x₀ y₀ t ^ 2 → gdX ℓ η x₀ y₀ t ≠ 0) :
    (∃ y_inf > 0, Tendsto (gdX ℓ η x₀ y₀) atTop (𝓝 0) ∧
      Tendsto (gdY ℓ η x₀ y₀) atTop (𝓝 y_inf) ∧ y_inf ^ 2 = 2 / η) ∨
    (∃ t_cr : ℕ, 1 ≤ t_cr ∧ gdY ℓ η x₀ y₀ t_cr ^ 2 < 2 / η ∧
      2 / η ≤ gdY ℓ η x₀ y₀ (t_cr - 1) ^ 2 ∧
      ∀ u < t_cr, 2 / η ≤ gdY ℓ η x₀ y₀ u ^ 2) := by
  classical
  by_cases hcross : ∃ t : ℕ, gdY ℓ η x₀ y₀ t ^ 2 < 2 / η
  · refine Or.inr ?_
    let t_cr := Nat.find hcross
    have ht_lt : gdY ℓ η x₀ y₀ t_cr ^ 2 < 2 / η := Nat.find_spec hcross
    have ht_ne0 : t_cr ≠ 0 := by
      intro h0
      rw [h0, gdY_zero] at ht_lt
      linarith
    have ht_ge1 : 1 ≤ t_cr := Nat.pos_of_ne_zero ht_ne0
    have hall : ∀ u < t_cr, 2 / η ≤ gdY ℓ η x₀ y₀ u ^ 2 := fun u hu ↦
      not_lt.mp (Nat.find_min hcross hu)
    refine ⟨t_cr, ht_ge1, ht_lt, hall (t_cr - 1) (by omega), hall⟩
  · push Not at hcross
    refine Or.inl ?_
    by_cases hstrict : ∀ t : ℕ, 2 / η < gdY ℓ η x₀ y₀ t ^ 2
    · have hne : ∀ t : ℕ, gdX ℓ η x₀ y₀ t ≠ 0 := fun t ↦ by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · simpa [gdX_zero] using hx₀_ne
        · exact h_nz t ht (hstrict t)
      obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_le⟩ :=
        gd_crossing_dichotomy hη₀ hη₁ hxy hne
      have hy_ge : 2 / η ≤ y_inf ^ 2 :=
        ge_of_tendsto (hy_tend.pow 2) (Eventually.of_forall hcross)
      exact ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, le_antisymm hy_le hy_ge⟩
    · push Not at hstrict
      obtain ⟨t, ht_le⟩ := hstrict
      have ht_eq : gdY ℓ η x₀ y₀ t ^ 2 = 2 / η := le_antisymm ht_le (hcross t)
      obtain ⟨y_inf, hy_inf_pos, hx_tend, hy_tend⟩ := gd_converges (ℓ := ℓ) hη₀ hη₁ hxy
      have hy_anti : Antitone (gdY ℓ η x₀ y₀) := gdY_antitone hη₀ hη₁ hxy
      have hprop (u : ℕ) := gdY_pos_and_abs_gdX_lt (ℓ := ℓ) hη₀ hη₁ hxy u
      have hy_ev : ∀ u ≥ t, gdY ℓ η x₀ y₀ u ^ 2 = 2 / η := fun u hu ↦ by
        have h1 : gdY ℓ η x₀ y₀ u ^ 2 ≤ gdY ℓ η x₀ y₀ t ^ 2 :=
          pow_le_pow_left₀ (hprop u).1.le (hy_anti hu) 2
        exact le_antisymm (h1.trans_eq ht_eq) (hcross u)
      have hy_inf_eq : y_inf ^ 2 = 2 / η :=
        tendsto_nhds_unique (hy_tend.pow 2)
          (tendsto_const_nhds.congr' ((eventually_ge_atTop t).mono fun u hu ↦ (hy_ev u hu).symm))
      exact ⟨y_inf, hy_inf_pos, hx_tend, hy_tend, hy_inf_eq⟩

/-- One-step lower bound on $y_{t+1}^2$ along gradient descent:
$y_t^2 - 2\eta s_t^2 \le y_{t+1}^2$ where $s_t = x_t y_t$. -/
theorem gdY_sq_succ_ge {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x₀ y₀ : ℝ} (hη : 0 ≤ η) (t : ℕ) :
    gdY ℓ η x₀ y₀ t ^ 2 - 2 * η * (gdX ℓ η x₀ y₀ t * gdY ℓ η x₀ y₀ t) ^ 2 ≤
      gdY ℓ η x₀ y₀ (t + 1) ^ 2 := by
  set x := gdX ℓ η x₀ y₀ t
  set y := gdY ℓ η x₀ y₀ t
  set s := x * y
  have hmul_le : deriv ℓ s * s ≤ s ^ 2 := by
    have habs := abs_deriv_le_abs_of_hasOriginRate hβ s
    calc
      deriv ℓ s * s ≤ |deriv ℓ s * s| := le_abs_self _
      _ = |deriv ℓ s| * |s| := abs_mul _ _
      _ ≤ |s| * |s| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
      _ = s ^ 2 := by rw [← sq, sq_abs]
  have hsq : gdY ℓ η x₀ y₀ (t + 1) ^ 2 =
      y ^ 2 - 2 * η * (deriv ℓ s * s) + η ^ 2 * deriv ℓ s ^ 2 * x ^ 2 := by
    change gdStepY ℓ η x y ^ 2 = _
    rw [gdStepY_def]
    dsimp [s]
    ring
  rw [hsq]
  have h1 : 2 * η * (deriv ℓ s * s) ≤ 2 * η * s ^ 2 :=
    mul_le_mul_of_nonneg_left hmul_le (by linarith)
  have h2 : 0 ≤ η ^ 2 * deriv ℓ s ^ 2 * x ^ 2 := by positivity
  linarith

/-- Initial crossing gap: if $2/\eta \le y_{t_{\mathrm{cr}}}^2$, then
$2/\eta - 2\eta s_{t_{\mathrm{cr}}}^2 \le y_{t_{\mathrm{cr}}+1}^2$. -/
theorem singleNeuron_initial_gap {ℓ : ℝ → ℝ} [IsSingleNeuronLoss ℓ] {β : WithTop ℝ}
    (hβ : HasOriginRate ℓ β) {η x₀ y₀ : ℝ} (hη : 0 ≤ η) {t_cr : ℕ}
    (hy_ge : 2 / η ≤ gdY ℓ η x₀ y₀ t_cr ^ 2) :
    2 / η - 2 * η * (gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr) ^ 2 ≤
      gdY ℓ η x₀ y₀ (t_cr + 1) ^ 2 :=
  (by linarith : 2 / η - 2 * η * (gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr) ^ 2 ≤
    gdY ℓ η x₀ y₀ t_cr ^ 2 - 2 * η * (gdX ℓ η x₀ y₀ t_cr * gdY ℓ η x₀ y₀ t_cr) ^ 2).trans
    (gdY_sq_succ_ge hβ hη t_cr)

end CrossingAndInitialGap

end Papers.arxiv_2212_07469

end
end
