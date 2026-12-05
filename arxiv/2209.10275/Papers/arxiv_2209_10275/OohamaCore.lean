module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daisuke Takeuchi, Shun Watanabe, "Tight
   Exponential Strong Converse for Source Coding Problem With Encoded Side Information",
   arXiv:2209.10275, https://arxiv.org/abs/2209.10275, DOI:
   https://doi.org/10.1109/tit.2025.3529612. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10275.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Oohama's Strong Converse Lower Bound: Core Variational Definitions and Inequality

Core definitions and the variational upper bound linking Takeuchi–Watanabe's strong converse
objective to Oohama's parametric cumulant functional (`arXiv:2209.10275`, Section IV).

## Main declarations

- `Papers.arxiv_2209_10275.IsOohamaAdmissible`, `Papers.arxiv_2209_10275.oohamaTau`,
  `Papers.arxiv_2209_10275.oohamaOmega`, `Papers.arxiv_2209_10275.oohamaCapOmega`,
  `Papers.arxiv_2209_10275.oohamaObj`, `Papers.arxiv_2209_10275.oohamaExp`.
- `Papers.arxiv_2209_10275.oohamaLiftPMF`, `Papers.arxiv_2209_10275.oohama_variational_upper`.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section IV, `main.tex:469–479`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory

namespace Papers.arxiv_2209_10275

/-! ### Helper identities for marginal sums and Donsker–Varadhan / DPI bounds -/

section OohamaHelpers

/-- Real-valued probability of a pushed-forward PMF over finite types as a finite sum. -/
lemma toReal_map_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq β]
    (P : PMF α) (f : α → β) (b : β) :
    (P.map f b).toReal = ∑ a : α, if f a = b then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      split_ifs <;> [exact P.apply_ne_top a; exact ENNReal.zero_ne_top])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases h : b = f a
  · simp [h]
  · simp [h, eq_comm]

private lemma donsker_varadhan_logb2 {Ω : Type*} [Fintype Ω]
    (Q R : PMF Ω) (f : Ω → ℝ)
    (hsupp : ∀ z : Ω, Q z ≠ 0 → R z ≠ 0) :
    -Real.logb 2 (∑ z : Ω, if Q z = 0 then 0 else (R z).toReal * (2 : ℝ) ^ (-f z)) ≤
      klDivBase2 Q R + ∑ z : Ω, (Q z).toReal * f z := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Z : ℝ := ∑ z : Ω, if Q z = 0 then 0 else (R z).toReal * (2 : ℝ) ^ (-f z)
  have hZ_pos : 0 < Z := by
    obtain ⟨z₀, hz₀⟩ := Q.support_nonempty
    have hq0 : Q z₀ ≠ 0 := hz₀
    have hr0 : 0 < (R z₀).toReal := ENNReal.toReal_pos (hsupp z₀ hq0) (PMF.apply_ne_top R z₀)
    refine lt_of_lt_of_le (by simp [hq0, mul_pos hr0 (Real.rpow_pos_of_pos zero_lt_two _)])
      (Finset.single_le_sum (f := fun z ↦ if Q z = 0 then 0 else
        (R z).toReal * (2 : ℝ) ^ (-f z))
        (fun z _ ↦ by split_ifs <;> positivity) (Finset.mem_univ z₀))
  have hsum_le : ∑ z : Ω, (Q z).toReal *
      (Real.log ((R z).toReal / (Q z).toReal) - f z * Real.log 2 - Real.log Z) ≤ 0 := by
    calc
      ∑ z : Ω, (Q z).toReal *
          (Real.log ((R z).toReal / (Q z).toReal) - f z * Real.log 2 - Real.log Z)
        ≤ ∑ z : Ω, (Q z).toReal *
            (if Q z = 0 then 0 else
              (R z).toReal * (2 : ℝ) ^ (-f z) / ((Q z).toReal * Z) - 1) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          by_cases hqz : Q z = 0
          · simp [hqz]
          · simp only [hqz, ↓reduceIte]
            have hqp : 0 < (Q z).toReal := ENNReal.toReal_pos hqz (PMF.apply_ne_top Q z)
            have hrp : 0 < (R z).toReal :=
              ENNReal.toReal_pos (hsupp z hqz) (PMF.apply_ne_top R z)
            have hpow : 0 < (2 : ℝ) ^ (-f z) := Real.rpow_pos_of_pos zero_lt_two _
            have hpos : 0 < (R z).toReal * (2 : ℝ) ^ (-f z) / ((Q z).toReal * Z) := by positivity
            have hlog := Real.log_le_sub_one_of_pos hpos
            have hlog_eq : Real.log ((R z).toReal * (2 : ℝ) ^ (-f z) / ((Q z).toReal * Z)) =
                Real.log ((R z).toReal / (Q z).toReal) - f z * Real.log 2 - Real.log Z := by
              rw [Real.log_div (mul_pos hrp hpow).ne' (mul_pos hqp hZ_pos).ne',
                Real.log_mul hrp.ne' hpow.ne', Real.log_mul hqp.ne' hZ_pos.ne',
                Real.log_rpow zero_lt_two, Real.log_div hrp.ne' hqp.ne']
              ring
            rw [← hlog_eq]
            exact mul_le_mul_of_nonneg_left hlog hqp.le
      _ = (∑ z : Ω, if Q z = 0 then 0 else (R z).toReal * (2 : ℝ) ^ (-f z)) / Z -
            ∑ z : Ω, (Q z).toReal := by
          rw [Finset.sum_div, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hqz : Q z = 0
          · simp [hqz]
          · simp only [hqz, ↓reduceIte]
            have hqp : 0 < (Q z).toReal := ENNReal.toReal_pos hqz (PMF.apply_ne_top Q z)
            field_simp [hqp.ne', hZ_pos.ne']
      _ = Z / Z - 1 := by rw [Q.sum_toReal_eq_one]
      _ = 0 := by rw [div_self hZ_pos.ne', sub_self]
  have hid : ∑ z : Ω, (Q z).toReal *
      (Real.log ((R z).toReal / (Q z).toReal) - f z * Real.log 2 - Real.log Z) =
      (-klDivBase2 Q R - ∑ z : Ω, (Q z).toReal * f z - Real.logb 2 Z) * Real.log 2 := by
    rw [klDivBase2_eq_sum]
    have hZ_sum : Real.logb 2 Z * Real.log 2 = ∑ z : Ω, (Q z).toReal * Real.log Z := by
      rw [Real.logb, div_mul_cancel₀ _ hlog2.ne']
      calc Real.log Z = (∑ z : Ω, (Q z).toReal) * Real.log Z := by
            rw [PMF.sum_toReal_eq_one Q, one_mul]
        _ = ∑ z : Ω, (Q z).toReal * Real.log Z := Finset.sum_mul _ _ _
    simp only [sub_mul, neg_mul, hZ_sum, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hqz : Q z = 0
    · simp [hqz]
    · have hqp : 0 < (Q z).toReal := ENNReal.toReal_pos hqz (PMF.apply_ne_top Q z)
      have hrp : 0 < (R z).toReal := ENNReal.toReal_pos (hsupp z hqz) (PMF.apply_ne_top R z)
      rw [Real.logb, Real.log_div hrp.ne' hqp.ne', Real.log_div hqp.ne' hrp.ne']
      field_simp [hlog2.ne']
      ring
  rw [hid] at hsum_le
  have hle0 : -klDivBase2 Q R - (∑ z : Ω, (Q z).toReal * f z) - Real.logb 2 Z ≤ 0 :=
    nonpos_of_mul_nonpos_left hsum_le hlog2
  linarith

private lemma klDivBase2_map_le {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]
    (Q R : PMF Ω) (π : Ω → Γ)
    (hsupp : ∀ z : Ω, Q z ≠ 0 → R z ≠ 0) :
    klDivBase2 (Q.map π) (R.map π) ≤ klDivBase2 Q R := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsupp_map : ∀ g : Γ, (Q.map π) g ≠ 0 → (R.map π) g ≠ 0 := by
    intro g hg
    rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hg ⊢
    push Not at hg ⊢
    obtain ⟨z, hz⟩ := hg
    split_ifs at hz with hpg
    · exact ⟨z, by simp [hpg, hsupp z hz]⟩
    · exact absurd rfl hz
  suffices h : (klDivBase2 (Q.map π) (R.map π) - klDivBase2 Q R) * Real.log 2 ≤ 0 from
    sub_nonpos.mp (nonpos_of_mul_nonpos_left h hlog2)
  have hdiff : (klDivBase2 (Q.map π) (R.map π) - klDivBase2 Q R) * Real.log 2 =
      ∑ g : Γ, ∑ z : Ω, if π z = g then
        (Q z).toReal * (Real.log (((Q.map π) g).toReal / ((R.map π) g).toReal) -
          Real.log ((Q z).toReal / (R z).toReal)) else 0 := by
    have hmap_sum : (∑ g : Γ, ((Q.map π) g).toReal *
        Real.log (((Q.map π) g).toReal / ((R.map π) g).toReal)) =
        ∑ g : Γ, ∑ z : Ω, if π z = g then
          (Q z).toReal * Real.log (((Q.map π) g).toReal / ((R.map π) g).toReal) else 0 := by
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [toReal_map_apply_eq_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    have horig_sum : (∑ z : Ω, (Q z).toReal * Real.log ((Q z).toReal / (R z).toReal)) =
        ∑ g : Γ, ∑ z : Ω, if π z = g then
          (Q z).toReal * Real.log ((Q z).toReal / (R z).toReal) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single (π z)]
      · simp
      · intro g _ hg; simp [hg.symm]
      · intro h; exact absurd (Finset.mem_univ (π z)) h
    rw [klDivBase2_eq_sum, klDivBase2_eq_sum, sub_mul, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ i : Γ, ((Q.map π) i).toReal *
        Real.logb 2 (((Q.map π) i).toReal / ((R.map π) i).toReal) * Real.log 2) =
        ∑ g : Γ, ((Q.map π) g).toReal * Real.log (((Q.map π) g).toReal / ((R.map π) g).toReal) :=
      Finset.sum_congr rfl fun g _ ↦ by simp only [Real.logb]; field_simp [hlog2.ne']
    have h2 : (∑ i : Ω, (Q i).toReal * Real.logb 2 ((Q i).toReal / (R i).toReal) * Real.log 2) =
        ∑ z : Ω, (Q z).toReal * Real.log ((Q z).toReal / (R z).toReal) :=
      Finset.sum_congr rfl fun z _ ↦ by simp only [Real.logb]; field_simp [hlog2.ne']
    rw [h1, h2, hmap_sum, horig_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs with hpg
    · rw [mul_sub]
    · simp
  rw [hdiff]
  refine Finset.sum_nonpos fun g _ ↦ ?_
  by_cases hqg : (Q.map π) g = 0
  · refine Finset.sum_nonpos fun z _ ↦ ?_
    split_ifs with hpg
    · have hqz : Q z = 0 := by
        by_contra hne
        have h0 := hqg
        rw [PMF.map_apply, tsum_eq_zero_iff] at h0
        have h := h0 z
        simp [hpg.symm, hne] at h
      simp [hqz]
    · exact le_rfl
  · have hqgp : 0 < ((Q.map π) g).toReal := ENNReal.toReal_pos hqg (PMF.apply_ne_top _ _)
    have hrgp : 0 < ((R.map π) g).toReal :=
      ENNReal.toReal_pos (hsupp_map g hqg) (PMF.apply_ne_top _ _)
    calc
      ∑ z : Ω, (if π z = g then
          (Q z).toReal * (Real.log (((Q.map π) g).toReal / ((R.map π) g).toReal) -
            Real.log ((Q z).toReal / (R z).toReal)) else 0)
        ≤ ∑ z : Ω, (if π z = g then
            (Q z).toReal * (((R z).toReal * ((Q.map π) g).toReal) /
              ((Q z).toReal * ((R.map π) g).toReal) - 1) else 0) := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          split_ifs with hpg
          · by_cases hqz : Q z = 0
            · simp [hqz]
            · have hqp : 0 < (Q z).toReal := ENNReal.toReal_pos hqz (PMF.apply_ne_top Q z)
              have hrp : 0 < (R z).toReal := ENNReal.toReal_pos (hsupp z hqz) (PMF.apply_ne_top R z)
              have hpos : 0 < ((R z).toReal * ((Q.map π) g).toReal) /
                  ((Q z).toReal * ((R.map π) g).toReal) := by positivity
              have hlog := Real.log_le_sub_one_of_pos hpos
              have hlog_eq : Real.log (((R z).toReal * ((Q.map π) g).toReal) /
                    ((Q z).toReal * ((R.map π) g).toReal)) =
                  Real.log (((Q.map π) g).toReal / ((R.map π) g).toReal) -
                    Real.log ((Q z).toReal / (R z).toReal) := by
                rw [Real.log_div (mul_pos hrp hqgp).ne' (mul_pos hqp hrgp).ne',
                  Real.log_mul hrp.ne' hqgp.ne', Real.log_mul hqp.ne' hrgp.ne',
                  Real.log_div hqgp.ne' hrgp.ne', Real.log_div hqp.ne' hrp.ne']
                ring
              rw [← hlog_eq]
              exact mul_le_mul_of_nonneg_left hlog hqp.le
          · exact le_rfl
      _ ≤ 0 := by
          have hsum_r : (∑ z : Ω, if π z = g ∧ Q z ≠ 0 then (R z).toReal else 0) ≤
              ((R.map π) g).toReal := by
            rw [toReal_map_apply_eq_sum]
            refine Finset.sum_le_sum fun z _ ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd h1.1 h2
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
          have hrewrite : (∑ z : Ω, if π z = g then
              (Q z).toReal * (((R z).toReal * ((Q.map π) g).toReal) /
                ((Q z).toReal * ((R.map π) g).toReal) - 1) else 0) =
              (((Q.map π) g).toReal / ((R.map π) g).toReal) *
                (∑ z : Ω, if π z = g ∧ Q z ≠ 0 then (R z).toReal else 0) -
                ((Q.map π) g).toReal := by
            rw [toReal_map_apply_eq_sum (P := Q), Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            by_cases hpg : π z = g
            · by_cases hqz : Q z = 0
              · simp [hpg, hqz]
              · have hqp : 0 < (Q z).toReal := ENNReal.toReal_pos hqz (PMF.apply_ne_top Q z)
                simp only [hpg, hqz, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
                field_simp [hqp.ne', hrgp.ne']
            · simp [hpg]
          rw [hrewrite]
          have hmul := mul_le_mul_of_nonneg_left hsum_r (div_nonneg hqgp.le hrgp.le)
          rw [div_mul_cancel₀ _ hrgp.ne'] at hmul
          linarith

end OohamaHelpers

/-! ### Comparison to Oohama's Lower Bound (Proposition 4) -/

section OohamaLowerBound

/-- Admissible single-letter distributions $\tilde{\mathcal{P}}(P_{XY})$ for Oohama's strong
converse lower bound (`main.tex:469`): $|\mathcal{U}| = |\mathcal{Y}|$, Markov chain
$\tilde{U} - \tilde{Y} - \tilde{X}$, $P_{\tilde{Y}} \ll P_Y$, and
$P_{\tilde{X}|\tilde{Y}} = P_{X|Y}$. -/
def IsOohamaAdmissible {X Y : Type*} [Fintype Y]
    (P : PMF (X × Y)) (PUXY : PMF (Fin (Fintype.card Y) × X × Y)) : Prop :=
  IsMarkovChainUXY PUXY ∧
  (∀ y : Y, (PUXY.map fun w ↦ w.2.2) y ≠ 0 → (P.map Prod.snd) y ≠ 0) ∧
  ∀ (x : X) (y : Y),
    ((PUXY.map Prod.snd) (x, y)).toReal * ((P.map Prod.snd) y).toReal =
      (P (x, y)).toReal * ((PUXY.map fun w ↦ w.2.2) y).toReal

/-- Definitional unfolding of `IsOohamaAdmissible`. -/
lemma isOohamaAdmissible_def {X Y : Type*} [Fintype Y]
    (P : PMF (X × Y)) (PUXY : PMF (Fin (Fintype.card Y) × X × Y)) :
    IsOohamaAdmissible P PUXY =
      (IsMarkovChainUXY PUXY ∧
      (∀ y : Y, (PUXY.map fun w ↦ w.2.2) y ≠ 0 → (P.map Prod.snd) y ≠ 0) ∧
      ∀ (x : X) (y : Y),
        ((PUXY.map Prod.snd) (x, y)).toReal * ((P.map Prod.snd) y).toReal =
          (P (x, y)).toReal * ((PUXY.map fun w ↦ w.2.2) y).toReal) := rfl

/-- Oohama's tilted kernel (`main.tex:475`):
$$\tau_{\tilde{U}\tilde{X}\tilde{Y}|XY}^{(\mu,\alpha)}(x, y \mid u) =
  (1-\alpha)\log_2\frac{P_{\tilde{Y}}(y)}{P_Y(y)} +
  \alpha\left(\mu\log_2\frac{P_{\tilde{Y}|\tilde{U}}(y \mid u)}{P_Y(y)} +
  (1-\mu)\log_2\frac{1}{P_{\tilde{X}|\tilde{U}}(x \mid u)}\right).$$ -/
def oohamaTau {U X Y : Type*}
    (P : PMF (X × Y)) (PUXY : PMF (U × X × Y)) (μ α : ℝ)
    (u : U) (x : X) (y : Y) : ℝ :=
  let pY := (P.map Prod.snd y).toReal
  let ptY := ((PUXY.map fun w ↦ w.2.2) y).toReal
  let ptU := ((PUXY.map Prod.fst) u).toReal
  let ptUY := ((PUXY.map fun w ↦ (w.1, w.2.2)) (u, y)).toReal
  let ptUX := ((PUXY.map fun w ↦ (w.1, w.2.1)) (u, x)).toReal
  (1 - α) * Real.logb 2 (ptY / pY) +
    α * (μ * Real.logb 2 ((ptUY / ptU) / pY) + (1 - μ) * Real.logb 2 (1 / (ptUX / ptU)))

/-- Definitional unfolding of `oohamaTau`. -/
lemma oohamaTau_def {U X Y : Type*}
    (P : PMF (X × Y)) (PUXY : PMF (U × X × Y)) (μ α : ℝ)
    (u : U) (x : X) (y : Y) :
    oohamaTau P PUXY μ α u x y =
      let pY := (P.map Prod.snd y).toReal
      let ptY := ((PUXY.map fun w ↦ w.2.2) y).toReal
      let ptU := ((PUXY.map Prod.fst) u).toReal
      let ptUY := ((PUXY.map fun w ↦ (w.1, w.2.2)) (u, y)).toReal
      let ptUX := ((PUXY.map fun w ↦ (w.1, w.2.1)) (u, x)).toReal
      (1 - α) * Real.logb 2 (ptY / pY) +
        α * (μ * Real.logb 2 ((ptUY / ptU) / pY) + (1 - μ) * Real.logb 2 (1 / (ptUX / ptU))) :=
  rfl

/-- Oohama's cumulant objective (`main.tex:476`):
$$\omega^{(\mu,\alpha)}(P_{\tilde{U}\tilde{X}\tilde{Y}} \mid P_{XY}) =
  -\log_2 \sum_{(u,x,y) \in \mathrm{supp}(P_{\tilde{U}\tilde{X}\tilde{Y}})}
  P_{\tilde{U}\tilde{X}\tilde{Y}}(u, x, y) \cdot
  2^{-\tau_{\tilde{U}\tilde{X}\tilde{Y}|XY}^{(\mu,\alpha)}(x, y \mid u)}.$$ -/
def oohamaOmega {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (PUXY : PMF (U × X × Y)) (μ α : ℝ) : ℝ :=
  -Real.logb 2 (∑ w : U × X × Y,
    if PUXY w = 0 then 0 else
      (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2))

/-- Definitional unfolding of `oohamaOmega`. -/
lemma oohamaOmega_def {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (PUXY : PMF (U × X × Y)) (μ α : ℝ) :
    oohamaOmega P PUXY μ α = -Real.logb 2 (∑ w : U × X × Y,
      if PUXY w = 0 then 0 else
        (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2)) := rfl

/-- Oohama's minimized cumulant function $\Omega^{(\mu,\alpha)}(P_{XY})$ (`main.tex:477`). -/
def oohamaCapOmega {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (μ α : ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (PUXY : PMF (Fin (Fintype.card Y) × X × Y)),
    IsOohamaAdmissible P PUXY ∧ v = oohamaOmega P PUXY μ α}

/-- Definitional unfolding of `oohamaCapOmega`. -/
lemma oohamaCapOmega_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (μ α : ℝ) :
    oohamaCapOmega P μ α = sInf {v : ℝ | ∃ (PUXY : PMF (Fin (Fintype.card Y) × X × Y)),
      IsOohamaAdmissible P PUXY ∧ v = oohamaOmega P PUXY μ α} := rfl

/-- Oohama's parametric objective $f_{\mathrm{o}}^{(\mu,\alpha)}(R_1, R_2 \mid P_{XY})$
(`main.tex:478`). -/
def oohamaObj {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (R₁ R₂ μ α : ℝ) : ℝ :=
  (oohamaCapOmega P μ α - α * ((1 - μ) * R₁ + μ * R₂)) / (2 + α * (1 - μ))

/-- Definitional unfolding of `oohamaObj`. -/
lemma oohamaObj_def {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (R₁ R₂ μ α : ℝ) :
    oohamaObj P R₁ R₂ μ α =
      (oohamaCapOmega P μ α - α * ((1 - μ) * R₁ + μ * R₂)) / (2 + α * (1 - μ)) := rfl

/-- Oohama's strong converse exponent lower bound $F_{\mathrm{o}}(R_1, R_2 \mid P_{XY})$
(`main.tex:479`). -/
def oohamaExp {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) : ℝ :=
  sSup {v : ℝ | ∃ (μ : ℝ) (α : ℝ), μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
    v = oohamaObj P R₁ R₂ μ α}

/-- Definitional unfolding of `oohamaExp`. -/
lemma oohamaExp_def {X Y : Type*} [Fintype X] [Fintype Y]
    (R₁ R₂ : ℝ) (P : PMF (X × Y)) :
    oohamaExp R₁ R₂ P =
      sSup {v : ℝ | ∃ (μ : ℝ) (α : ℝ), μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        v = oohamaObj P R₁ R₂ μ α} := rfl

/-- Lift of $P_{\tilde{U}\tilde{Y}}$ to a joint distribution $P_{\hat{U}\hat{X}\hat{Y}}$ via the
fixed conditional distribution $P_{X|Y}$, satisfying the Markov chain $\hat{U}-\hat{Y}-\hat{X}$. -/
def oohamaLiftPMF {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUY : PMF (U × Y)) (P : PMF (X × Y))
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0) :
    PMF (U × X × Y) := by
  classical
  refine PMF.ofFintype
    (fun w ↦ ENNReal.ofReal
      (if (P.map Prod.snd w.2.2).toReal = 0 then 0 else
        (PUY (w.1, w.2.2)).toReal * (P w.2).toReal / (P.map Prod.snd w.2.2).toReal)) ?_
  have hnonneg : ∀ w : U × X × Y,
      0 ≤ if (P.map Prod.snd w.2.2).toReal = 0 then 0 else
        (PUY (w.1, w.2.2)).toReal * (P w.2).toReal / (P.map Prod.snd w.2.2).toReal := fun w ↦ by
    split_ifs <;> positivity
  rw [← ENNReal.ofReal_sum_of_nonneg fun w _ ↦ hnonneg w, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hswap : (∑ u : U, ∑ x : X, ∑ y : Y,
      if (P.map Prod.snd y).toReal = 0 then 0 else
        (PUY (u, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal) =
      ∑ y : Y, ∑ u : U, ∑ x : X,
        if (P.map Prod.snd y).toReal = 0 then 0 else
          (PUY (u, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal := by
    trans ∑ u : U, ∑ y : Y, ∑ x : X,
      if (P.map Prod.snd y).toReal = 0 then 0 else
        (PUY (u, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal
    · exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  have hy_term : ∀ y : Y,
      (∑ u : U, ∑ x : X, if (P.map Prod.snd y).toReal = 0 then 0 else
        (PUY (u, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal) =
        ((PUY.map Prod.snd) y).toReal := fun y ↦ by
    by_cases hy0 : (P.map Prod.snd y).toReal = 0
    · simp only [hy0, ↓reduceIte, Finset.sum_const_zero]
      have hy_pmf : (P.map Prod.snd) y = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hy0 |>.resolve_right (PMF.apply_ne_top _ _)
      by_contra hne
      have huy_ne : (PUY.map Prod.snd) y ≠ 0 := fun h ↦ hne (by simp [h])
      exact hsuppY y huy_ne hy_pmf
    · simp only [hy0, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_div]
      have hx_sum : ∑ x : X, (P (x, y)).toReal = (P.map Prod.snd y).toReal := by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ y) h
      have hu_sum : ∑ u : U, (PUY (u, y)).toReal = ((PUY.map Prod.snd) y).toReal := by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hx_sum, ← Finset.sum_mul, mul_div_cancel_right₀ _ hy0, hu_sum]
  simp_rw [hy_term]
  have hsum1 : ∑ y : Y, ((PUY.map Prod.snd) y).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun y _ ↦ PMF.apply_ne_top _ y),
      (tsum_eq_sum (L := SummationFilter.unconditional _)
        (f := fun y ↦ (PUY.map Prod.snd) y)
        (fun y hy ↦ absurd (Finset.mem_univ y) hy)).symm,
      PMF.tsum_coe, ENNReal.toReal_one]
  rw [hsum1, ENNReal.ofReal_one]

/-- Pointwise real-valued probability of `oohamaLiftPMF`. -/
lemma oohamaLiftPMF_apply_toReal {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUY : PMF (U × Y)) (P : PMF (X × Y))
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0)
    (u : U) (x : X) (y : Y) :
    ((oohamaLiftPMF PUY P hsuppY) (u, x, y)).toReal =
      if (P.map Prod.snd y).toReal = 0 then 0 else
        (PUY (u, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal := by
  dsimp only [oohamaLiftPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs <;> positivity

/-- The $(U, Y)$ marginal of `oohamaLiftPMF PUY P hsuppY` recovers `PUY`. -/
lemma oohamaLiftPMF_uy {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUY : PMF (U × Y)) (P : PMF (X × Y))
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0) :
    (oohamaLiftPMF PUY P hsuppY).map (fun w ↦ (w.1, w.2.2)) = PUY := by
  classical
  ext ⟨u, y⟩
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single u]
  · simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single y]
    · simp only [↓reduceIte, oohamaLiftPMF_apply_toReal]
      by_cases hy0 : (P.map Prod.snd y).toReal = 0
      · simp only [hy0, ↓reduceIte, Finset.sum_const_zero]
        have hy_pmf : (P.map Prod.snd) y = 0 :=
          (ENNReal.toReal_eq_zero_iff _).mp hy0 |>.resolve_right (PMF.apply_ne_top _ _)
        by_contra hne
        have huy_ne : PUY (u, y) ≠ 0 := fun h ↦ hne (by simp [h])
        have hy_ne : (PUY.map Prod.snd) y ≠ 0 := by
          rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]
          push Not
          exact ⟨(u, y), by simp [huy_ne]⟩
        exact hsuppY y hy_ne hy_pmf
      · simp only [hy0, ↓reduceIte, ← Finset.mul_sum, ← Finset.sum_div]
        have hx_sum : ∑ x : X, (P (x, y)).toReal = (P.map Prod.snd y).toReal := by
          rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hx_sum, mul_div_cancel_right₀ _ hy0]
    · intro y' _ hy'; simp [hy']
    · intro h; exact absurd (Finset.mem_univ y) h
  · intro u' _ hu'; simp [hu']
  · intro h; exact absurd (Finset.mem_univ u) h

private lemma oohamaLiftPMF_xy {U X Y : Type*} [Fintype U] [Fintype X] [Fintype Y]
    (PUY : PMF (U × Y)) (P : PMF (X × Y))
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0)
    (x : X) (y : Y) :
    (((oohamaLiftPMF PUY P hsuppY).map Prod.snd) (x, y)).toReal =
      if (P.map Prod.snd y).toReal = 0 then 0 else
        ((PUY.map Prod.snd) y).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal := by
  classical
  rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, oohamaLiftPMF_apply_toReal]
  have h_inner : ∀ u : U,
      (∑ x' : X, ∑ y' : Y, if (x', y') = (x, y) then
        if (P.map Prod.snd y').toReal = 0 then 0 else
          (PUY (u, y')).toReal * (P (x', y')).toReal / (P.map Prod.snd y').toReal else 0) =
      if (P.map Prod.snd y).toReal = 0 then 0 else
        (PUY (u, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal := fun u ↦ by
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ y) h
    · intro x' _ hx'; simp [hx']
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [h_inner]
  by_cases hy0 : (P.map Prod.snd y).toReal = 0
  · simp only [hy0, ↓reduceIte, Finset.sum_const_zero]
  · simp only [hy0, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul]
    have hu_sum : (∑ u : U, (PUY (u, y)).toReal) = ((PUY.map Prod.snd) y).toReal := by
      rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hu_sum]

/-- Whenever $|\mathcal{U}| = |\mathcal{Y}|$ and $P_{\tilde{Y}} \ll P_Y$, `oohamaLiftPMF`
belongs to the admissible family $\tilde{\mathcal{P}}(P_{XY})$. -/
lemma oohamaLiftPMF_admissible {X Y : Type*} [Fintype X] [Fintype Y]
    (PUY : PMF (Fin (Fintype.card Y) × Y)) (P : PMF (X × Y))
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0) :
    IsOohamaAdmissible P (oohamaLiftPMF PUY P hsuppY) := by
  let Phat := oohamaLiftPMF PUY P hsuppY
  have hPhat_uy : Phat.map (fun w ↦ (w.1, w.2.2)) = PUY := oohamaLiftPMF_uy PUY P hsuppY
  have hPhat_y : Phat.map (fun w ↦ w.2.2) = PUY.map Prod.snd := by
    have hcomp : Phat.map (fun w ↦ w.2.2) = (Phat.map (fun w ↦ (w.1, w.2.2))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [hcomp, hPhat_uy]
  refine ⟨?_, ?_, ?_⟩
  · intro u x y
    rw [hPhat_uy, hPhat_y, oohamaLiftPMF_apply_toReal, oohamaLiftPMF_xy]
    by_cases hy0 : (P.map Prod.snd y).toReal = 0
    · simp only [hy0, ↓reduceIte, zero_mul]
    · simp only [hy0, ↓reduceIte]
      ring
  · intro y hy
    rw [hPhat_y] at hy
    exact hsuppY y hy
  · intro x y
    rw [hPhat_y, oohamaLiftPMF_xy]
    by_cases hy0 : (P.map Prod.snd y).toReal = 0
    · simp only [hy0, ↓reduceIte, zero_mul]
      have hy_pmf : (P.map Prod.snd) y = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hy0 |>.resolve_right (PMF.apply_ne_top _ _)
      have hp0 : (P (x, y)).toReal = 0 := by
        by_contra hne
        have hp_ne : P (x, y) ≠ 0 := fun h ↦ hne (by simp [h])
        have hpos : (P.map Prod.snd) y ≠ 0 := by
          rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
          exact ⟨(x, y), by simp [hp_ne]⟩
        exact hpos hy_pmf
      simp [hp0]
    · simp only [hy0, ↓reduceIte]
      rw [div_mul_cancel₀ _ hy0]
      ring

/-- Variational upper bound relating `oohamaOmega` at the lifted distribution
`oohamaLiftPMF` to `wakStrongConverseObj` (Section IV, Proposition 4, `main.tex:466–485`). -/
lemma oohama_variational_upper {m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (PUXY : PMF (Fin m × X × Y)) (R₁ R₂ μ α : ℝ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hsupp : ∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0)
    (hHXU : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁) :
    let hsuppY : ∀ y : Y, ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd) y ≠ 0 →
        (P.map Prod.snd) y ≠ 0 := by
      intro y hy
      rw [PMF.map_comp] at hy
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hy ⊢
      push Not at hy ⊢
      obtain ⟨w, hw⟩ := hy
      split_ifs at hw with hyw
      · exact ⟨w.2, by simp [hyw, hsupp w.2.1 w.2.2 (by
          rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨w, by simp [hw]⟩)]⟩
      · exact absurd rfl hw
    oohamaOmega P (oohamaLiftPMF (PUXY.map fun w ↦ (w.1, w.2.2)) P hsuppY) μ α -
      α * ((1 - μ) * R₁ + μ * R₂) ≤
      (2 + α * (1 - μ)) * wakStrongConverseObj PUXY P R₂ := by
  classical
  have hsuppY : ∀ y : Y, ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd) y ≠ 0 →
      (P.map Prod.snd) y ≠ 0 := by
    intro y hy
    rw [PMF.map_comp] at hy
    rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hy ⊢
    push Not at hy ⊢
    obtain ⟨w, hw⟩ := hy
    split_ifs at hw with hyw
    · exact ⟨w.2, by simp [hyw, hsupp w.2.1 w.2.2 (by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨w, by simp [hw]⟩)]⟩
    · exact absurd rfl hw
  let Phat := oohamaLiftPMF (PUXY.map fun w ↦ (w.1, w.2.2)) P hsuppY
  have hsupp_hat : ∀ w : Fin m × X × Y, PUXY w ≠ 0 → Phat w ≠ 0 := by
    rintro ⟨u, x, y⟩ hw
    have huy : (PUXY.map fun z ↦ (z.1, z.2.2)) (u, y) ≠ 0 := by
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨(u, x, y), by simp [hw]⟩
    have hxy : (PUXY.map Prod.snd) (x, y) ≠ 0 := by
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨(u, x, y), by simp [hw]⟩
    have hy : (P.map Prod.snd) y ≠ 0 := by
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
      exact ⟨(x, y), by simp [hsupp x y hxy]⟩
    intro h0
    have htr : (Phat (u, x, y)).toReal = 0 := by simp [h0]
    rw [oohamaLiftPMF_apply_toReal] at htr
    have hy_pos : 0 < (P.map Prod.snd y).toReal := ENNReal.toReal_pos hy (PMF.apply_ne_top _ _)
    have huy_pos : 0 < ((PUXY.map fun z ↦ (z.1, z.2.2)) (u, y)).toReal :=
      ENNReal.toReal_pos huy (PMF.apply_ne_top _ _)
    have hp_pos : 0 < (P (x, y)).toReal :=
      ENNReal.toReal_pos (hsupp x y hxy) (PMF.apply_ne_top _ _)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy_pos.ne'] at htr
    exact (div_pos (mul_pos huy_pos hp_pos) hy_pos).ne' htr
  -- Apply Donsker–Varadhan to Phat vs PUXY with f = oohamaTau P Phat μ α
  have hdv := donsker_varadhan_logb2 PUXY Phat
    (fun w ↦ oohamaTau P Phat μ α w.1 w.2.1 w.2.2) hsupp_hat
  have homega_le : oohamaOmega P Phat μ α ≤
      klDivBase2 PUXY Phat + ∑ w : Fin m × X × Y,
        (PUXY w).toReal * oohamaTau P Phat μ α w.1 w.2.1 w.2.2 := by
    rw [oohamaOmega]
    have hsum_eq : (∑ w : Fin m × X × Y, if Phat w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat μ α w.1 w.2.1 w.2.2)) ≥
        ∑ w : Fin m × X × Y, if PUXY w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat μ α w.1 w.2.1 w.2.2) := by
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hqw : PUXY w = 0
      · simp only [hqw, ↓reduceIte]
        split_ifs <;> positivity
      · simp [hqw, hsupp_hat w hqw]
    have hpos : 0 < ∑ w : Fin m × X × Y,
        if PUXY w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat μ α w.1 w.2.1 w.2.2) := by
      obtain ⟨w₀, hw₀⟩ := PUXY.support_nonempty
      have hq0 : PUXY w₀ ≠ 0 := hw₀
      have hr0 : 0 < (Phat w₀).toReal :=
        ENNReal.toReal_pos (hsupp_hat w₀ hq0) (PMF.apply_ne_top _ _)
      refine lt_of_lt_of_le (by simp [hq0, mul_pos hr0 (Real.rpow_pos_of_pos zero_lt_two _)])
        (Finset.single_le_sum (f := fun w ↦ if PUXY w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat μ α w.1 w.2.1 w.2.2))
          (fun w _ ↦ by split_ifs <;> positivity) (Finset.mem_univ w₀))
    have hlog := (Real.logb_le_logb one_lt_two hpos (lt_of_lt_of_le hpos hsum_eq)).mpr hsum_eq
    linarith
  have hPhat_uy : Phat.map (fun w ↦ (w.1, w.2.2)) = PUXY.map (fun w ↦ (w.1, w.2.2)) :=
    oohamaLiftPMF_uy _ _ _
  have hPhat_u : Phat.map Prod.fst = PUXY.map Prod.fst := by
    have h1 : Phat.map Prod.fst = (Phat.map (fun w ↦ (w.1, w.2.2))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    have h2 : PUXY.map Prod.fst = (PUXY.map (fun w ↦ (w.1, w.2.2))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [h1, h2, hPhat_uy]
  have hPhat_y : Phat.map (fun w ↦ w.2.2) = PUXY.map (fun w ↦ w.2.2) := by
    have h1 : Phat.map (fun w ↦ w.2.2) = (Phat.map (fun w ↦ (w.1, w.2.2))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    have h2 : PUXY.map (fun w ↦ w.2.2) = (PUXY.map (fun w ↦ (w.1, w.2.2))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [h1, h2, hPhat_uy]
  -- Evaluate D(PUXY ‖ Phat) = D(P_{X̃|ŨỸ} ‖ P_{X|Y} | P_{ŨỸ})
  have hkl_qp : klDivBase2 PUXY Phat =
      (∑ z : Fin m × X × Y,
        (PUXY z).toReal *
          Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
            ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (P z.2).toReal))) -
        klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) := by
    rw [klDivBase2_eq_sum, klDivBase2_eq_sum]
    have hsum_y : (∑ y : Y, ((PUXY.map fun w ↦ w.2.2) y).toReal *
        Real.logb 2 (((PUXY.map fun w ↦ w.2.2) y).toReal / (P.map Prod.snd y).toReal)) =
        ∑ z : Fin m × X × Y, (PUXY z).toReal *
          Real.logb 2
            (((PUXY.map fun w ↦ w.2.2) z.2.2).toReal / (P.map Prod.snd z.2.2).toReal) := by
      simp_rw [toReal_map_apply_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z.2.2]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ z.2.2) h
    rw [hsum_y, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := PUXY z)) with hp0 | hp_pos
    · simp [← hp0]
    · have hp_ne : PUXY z ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
      have huy_ne : (PUXY.map fun w ↦ (w.1, w.2.2)) (z.1, z.2.2) ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨z, by simp [hp_ne]⟩
      have huy_pos : 0 < ((PUXY.map fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal :=
        ENNReal.toReal_pos huy_ne (PMF.apply_ne_top _ _)
      have hy_ne : (PUXY.map fun w ↦ w.2.2) z.2.2 ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨z, by simp [hp_ne]⟩
      have hy_pos : 0 < ((PUXY.map fun w ↦ w.2.2) z.2.2).toReal :=
        ENNReal.toReal_pos hy_ne (PMF.apply_ne_top _ _)
      have hxy_ne : (PUXY.map Prod.snd) z.2 ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨z, by simp [hp_ne]⟩
      have hpxy_pos : 0 < (P z.2).toReal :=
        ENNReal.toReal_pos (hsupp z.2.1 z.2.2 hxy_ne) (PMF.apply_ne_top _ _)
      have hpy_ne : (P.map Prod.snd) z.2.2 ≠ 0 := by
        have hpz_ne : P z.2 ≠ 0 := hsupp z.2.1 z.2.2 hxy_ne
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not; exact ⟨z.2, by simp [hpz_ne]⟩
      have hpy_pos : 0 < (P.map Prod.snd z.2.2).toReal :=
        ENNReal.toReal_pos hpy_ne (PMF.apply_ne_top _ _)
      have hphat_eq : (Phat z).toReal =
          ((PUXY.map fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal *
            (P z.2).toReal / (P.map Prod.snd z.2.2).toReal := by
        dsimp only [Phat]
        rw [oohamaLiftPMF_apply_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hpy_pos.ne']
      rw [hphat_eq]
      simp only [Real.logb]
      rw [Real.log_div hp_pos.ne' (div_pos (mul_pos huy_pos hpxy_pos) hpy_pos).ne',
        Real.log_div (mul_pos huy_pos hpxy_pos).ne' hpy_pos.ne',
        Real.log_div (mul_pos hp_pos hy_pos).ne' (mul_pos huy_pos hpxy_pos).ne',
        Real.log_div hy_pos.ne' hpy_pos.ne',
        Real.log_mul hp_pos.ne' hy_pos.ne', Real.log_mul huy_pos.ne' hpxy_pos.ne']
      ring
  -- Evaluate E_{PUXY}[oohamaTau]
  have htau_exp : (∑ w : Fin m × X × Y,
      (PUXY w).toReal * oohamaTau P Phat μ α w.1 w.2.1 w.2.2) =
      (1 - α + α * μ) * klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) +
        α * μ * jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) +
        α * (1 - μ) * (condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) +
          klDivBase2 (PUXY.map fun w ↦ (w.1, w.2.1)) (Phat.map fun w ↦ (w.1, w.2.1))) := by
    have h_y_term : (∑ w : Fin m × X × Y, (PUXY w).toReal *
        Real.logb 2 (((Phat.map fun z ↦ z.2.2) w.2.2).toReal / (P.map Prod.snd w.2.2).toReal)) =
        klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) := by
      rw [hPhat_y, klDivBase2_eq_sum]
      simp_rw [toReal_map_apply_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_eq_single z.2.2]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ z.2.2) h
    have h_uy_term : (∑ w : Fin m × X × Y, (PUXY w).toReal *
        Real.logb 2 ((((Phat.map fun z ↦ (z.1, z.2.2)) (w.1, w.2.2)).toReal /
          ((Phat.map Prod.fst) w.1).toReal) / (P.map Prod.snd w.2.2).toReal)) =
        klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) +
          jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) := by
      rw [hPhat_uy, hPhat_u]
      have h_lhs_sum : (∑ w : Fin m × X × Y, (PUXY w).toReal *
          Real.logb 2 ((((PUXY.map fun z ↦ (z.1, z.2.2)) (w.1, w.2.2)).toReal /
            ((PUXY.map Prod.fst) w.1).toReal) / (P.map Prod.snd w.2.2).toReal)) =
          ∑ p : Fin m × Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) p).toReal *
            Real.logb 2 ((((PUXY.map fun z ↦ (z.1, z.2.2)) p).toReal /
              ((PUXY.map Prod.fst) p.1).toReal) / (P.map Prod.snd p.2).toReal) := by
        simp_rw [toReal_map_apply_eq_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single (z.1, z.2.2)]
        · simp
        · intro p _ hp; simp [hp.symm]
        · intro h; exact absurd (Finset.mem_univ (z.1, z.2.2)) h
      rw [h_lhs_sum, klDivBase2_eq_sum, jointMutualInfoBase2_def, jointEntropyBase2_def,
        jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
        pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
        ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
      have h_fst_eq : ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.fst) = PUXY.map Prod.fst := by
        rw [PMF.map_comp]; rfl
      have h_snd_eq : ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd) = PUXY.map fun w ↦ w.2.2 := by
        rw [PMF.map_comp]; rfl
      rw [h_fst_eq, h_snd_eq]
      have h_u_sum : (∑ u : Fin m, Real.negMulLog ((PUXY.map Prod.fst) u).toReal) =
          ∑ p : Fin m × Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) p).toReal *
            (-Real.log ((PUXY.map Prod.fst) p.1).toReal) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp_rw [← Finset.sum_mul, Real.negMulLog]
        have hu_marg : ∑ y : Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) (u, y)).toReal =
            ((PUXY.map Prod.fst) u).toReal := by
          rw [← h_fst_eq, toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
          · simp
          · intro u' _ hu'; simp [hu']
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hu_marg]; ring
      have h_y_sum : (∑ y : Y, Real.negMulLog ((PUXY.map fun w ↦ w.2.2) y).toReal) =
          ∑ p : Fin m × Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) p).toReal *
            (-Real.log ((PUXY.map fun w ↦ w.2.2) p.2).toReal) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp_rw [← Finset.sum_mul, Real.negMulLog]
        have hy_marg : ∑ u : Fin m, ((PUXY.map fun z ↦ (z.1, z.2.2)) (u, y)).toReal =
            ((PUXY.map fun w ↦ w.2.2) y).toReal := by
          rw [← h_snd_eq, toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_comm,
            Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hy_marg]; ring
      have h_py_sum : (∑ y : Y, ((PUXY.map fun w ↦ w.2.2) y).toReal *
          Real.logb 2 (((PUXY.map fun w ↦ w.2.2) y).toReal / (P.map Prod.snd y).toReal)) =
          ∑ p : Fin m × Y, ((PUXY.map fun z ↦ (z.1, z.2.2)) p).toReal *
            Real.logb 2 (((PUXY.map fun w ↦ w.2.2) p.2).toReal / (P.map Prod.snd p.2).toReal) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        simp_rw [← Finset.sum_mul]
        have hy_marg : ∑ u : Fin m, ((PUXY.map fun z ↦ (z.1, z.2.2)) (u, y)).toReal =
            ((PUXY.map fun w ↦ w.2.2) y).toReal := by
          rw [← h_snd_eq, toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_comm,
            Finset.sum_eq_single y]
          · simp
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hy_marg]
      rw [h_u_sum, h_y_sum, h_py_sum]
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := (PUXY.map fun z ↦ (z.1, z.2.2)) p)) with
        hp0 | hp_pos
      · rw [← hp0]; simp
      · have hp_ne : (PUXY.map fun z ↦ (z.1, z.2.2)) p ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
        have hu_ne : (PUXY.map Prod.fst) p.1 ≠ 0 := by
          rw [← h_fst_eq, ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
          exact ⟨p, by simp only [↓reduceIte]; exact hp_ne⟩
        have hu_pos : 0 < ((PUXY.map Prod.fst) p.1).toReal :=
          ENNReal.toReal_pos hu_ne (PMF.apply_ne_top _ _)
        have hy_ne : (PUXY.map fun w ↦ w.2.2) p.2 ≠ 0 := by
          rw [← h_snd_eq, ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
          exact ⟨p, by simp only [↓reduceIte]; exact hp_ne⟩
        have hy_pos : 0 < ((PUXY.map fun w ↦ w.2.2) p.2).toReal :=
          ENNReal.toReal_pos hy_ne (PMF.apply_ne_top _ _)
        have hpy_ne : (P.map Prod.snd) p.2 ≠ 0 := by
          apply hsuppY p.2; rwa [PMF.map_comp]
        have hpy_pos : 0 < (P.map Prod.snd p.2).toReal :=
          ENNReal.toReal_pos hpy_ne (PMF.apply_ne_top _ _)
        simp only [Real.logb, Real.negMulLog]
        rw [Real.log_mul (mul_pos hp_pos (inv_pos.mpr hu_pos)).ne' (inv_pos.mpr hpy_pos).ne',
          Real.log_mul hp_pos.ne' (inv_pos.mpr hu_pos).ne',
          Real.log_mul hy_pos.ne' (inv_pos.mpr hpy_pos).ne',
          Real.log_inv, Real.log_inv]
        ring
    have h_ux_term : (∑ w : Fin m × X × Y, (PUXY w).toReal *
        Real.logb 2 (1 / (((Phat.map fun z ↦ (z.1, z.2.1)) (w.1, w.2.1)).toReal /
          ((Phat.map Prod.fst) w.1).toReal))) =
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) +
          klDivBase2 (PUXY.map fun w ↦ (w.1, w.2.1)) (Phat.map fun w ↦ (w.1, w.2.1)) := by
      rw [hPhat_u]
      have h_lhs_sum : (∑ w : Fin m × X × Y, (PUXY w).toReal *
          Real.logb 2 (1 / (((Phat.map fun z ↦ (z.1, z.2.1)) (w.1, w.2.1)).toReal /
            ((PUXY.map Prod.fst) w.1).toReal))) =
          ∑ p : Fin m × X, ((PUXY.map fun z ↦ (z.1, z.2.1)) p).toReal *
            Real.logb 2 (1 / (((Phat.map fun z ↦ (z.1, z.2.1)) p).toReal /
              ((PUXY.map Prod.fst) p.1).toReal)) := by
        simp_rw [toReal_map_apply_eq_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.sum_eq_single (z.1, z.2.1)]
        · simp
        · intro p _ hp; simp [hp.symm]
        · intro h; exact absurd (Finset.mem_univ (z.1, z.2.1)) h
      rw [h_lhs_sum, klDivBase2_eq_sum, condEntropyBase2_def, jointEntropyBase2_def,
        jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
        pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
      have h_xu_swap :
          (∑ p : X × Fin m, Real.negMulLog ((PUXY.map fun w ↦ (w.2.1, w.1)) p).toReal) =
          ∑ p : Fin m × X, Real.negMulLog ((PUXY.map fun w ↦ (w.1, w.2.1)) p).toReal := by
        refine ((Equiv.prodComm (Fin m) X).sum_comp fun p ↦
          Real.negMulLog ((PUXY.map fun w ↦ (w.2.1, w.1)) p).toReal).symm.trans ?_
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 2
        rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
        congr 1; ext z
        simp [Prod.ext_iff, and_comm]
      have h_u_eq : ((PUXY.map fun w ↦ (w.2.1, w.1)).map Prod.snd) = PUXY.map Prod.fst := by
        rw [PMF.map_comp]; rfl
      have h_u_sum : (∑ u : Fin m, Real.negMulLog ((PUXY.map Prod.fst) u).toReal) =
          ∑ p : Fin m × X, ((PUXY.map fun z ↦ (z.1, z.2.1)) p).toReal *
            (-Real.log ((PUXY.map Prod.fst) p.1).toReal) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp_rw [← Finset.sum_mul, Real.negMulLog]
        have hu_marg : ∑ x : X, ((PUXY.map fun z ↦ (z.1, z.2.1)) (u, x)).toReal =
            ((PUXY.map Prod.fst) u).toReal := by
          have h1 : ((PUXY.map fun z ↦ (z.1, z.2.1)).map Prod.fst) = PUXY.map Prod.fst := by
            rw [PMF.map_comp]; rfl
          rw [← h1, toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
          · simp
          · intro u' _ hu'; simp [hu']
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hu_marg]; ring
      rw [h_xu_swap, h_u_eq, h_u_sum]
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := (PUXY.map fun z ↦ (z.1, z.2.1)) p)) with
        hp0 | hp_pos
      · rw [← hp0]; simp
      · have hp_ne : (PUXY.map fun z ↦ (z.1, z.2.1)) p ≠ 0 := fun h ↦ hp_pos.ne' (by simp [h])
        have hphat_ne : (Phat.map fun z ↦ (z.1, z.2.1)) p ≠ 0 := by
          rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hp_ne ⊢
          push Not at hp_ne ⊢
          obtain ⟨w, hw⟩ := hp_ne
          split_ifs at hw with hpw
          · exact ⟨w, by simp [hpw, hsupp_hat w hw]⟩
          · exact absurd rfl hw
        have hphat_pos : 0 < ((Phat.map fun z ↦ (z.1, z.2.1)) p).toReal :=
          ENNReal.toReal_pos hphat_ne (PMF.apply_ne_top _ _)
        have hu_ne : (PUXY.map Prod.fst) p.1 ≠ 0 := by
          have h1 : ((PUXY.map fun z ↦ (z.1, z.2.1)).map Prod.fst) = PUXY.map Prod.fst := by
            rw [PMF.map_comp]; rfl
          rw [← h1, ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
          exact ⟨p, by simp only [↓reduceIte]; exact hp_ne⟩
        have hu_pos : 0 < ((PUXY.map Prod.fst) p.1).toReal :=
          ENNReal.toReal_pos hu_ne (PMF.apply_ne_top _ _)
        simp only [Real.logb, Real.negMulLog]
        rw [one_mul, Real.log_inv, Real.log_mul hphat_pos.ne' (inv_ne_zero hu_pos.ne'),
          Real.log_inv, Real.log_mul hp_pos.ne' (inv_ne_zero hphat_pos.ne'), Real.log_inv]
        ring
    have hm1 : ∀ (c : ℝ) (f : Fin m × X × Y → ℝ),
        (∑ w : Fin m × X × Y, (PUXY w).toReal * (c * f w)) =
          c * ∑ w : Fin m × X × Y, (PUXY w).toReal * f w := fun c f ↦ by
      simp_rw [mul_left_comm ((PUXY _).toReal) c, ← Finset.mul_sum]
    simp only [oohamaTau_def, mul_add, Finset.sum_add_distrib, hm1]
    rw [h_y_term, h_uy_term, h_ux_term]
    ring
  -- Combine via DPI on (U, X) and Y marginals
  have hdpi_ux :
      klDivBase2 (PUXY.map fun w ↦ (w.1, w.2.1)) (Phat.map fun w ↦ (w.1, w.2.1)) ≤
      klDivBase2 PUXY Phat :=
    klDivBase2_map_le PUXY Phat (fun w ↦ (w.1, w.2.1)) hsupp_hat
  have hdpi_y : klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) ≤
      klDivBase2 (PUXY.map Prod.snd) P := by
    have h1 : PUXY.map (fun w ↦ w.2.2) = (PUXY.map Prod.snd).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [h1]
    exact klDivBase2_map_le (PUXY.map Prod.snd) P Prod.snd fun w hw ↦ hsupp w.1 w.2 hw
  have hkl_y_nn : 0 ≤ klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) :=
    klDivBase2_nonneg _ _ fun y hy ↦ hsuppY y (by rwa [PMF.map_comp])
  have hkl_qp_nn : 0 ≤ klDivBase2 PUXY Phat := klDivBase2_nonneg PUXY Phat hsupp_hat
  have hobj_eq : wakStrongConverseObj PUXY P R₂ =
      klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY +
        max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 := by
    rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo PUXY P hsupp]
  have hdiv_sum : (∑ z : Fin m × X × Y,
      (PUXY z).toReal *
        Real.logb 2 ((PUXY z).toReal * (PUXY.map (fun w ↦ w.2.2) z.2.2).toReal /
          ((PUXY.map (fun w ↦ (w.1, w.2.2)) (z.1, z.2.2)).toReal * (P z.2).toReal))) =
      klDivBase2 (PUXY.map Prod.snd) P + condMutualInfoBase2 PUXY :=
    klDiv_joint_condMarg_eq_add_condMutualInfo PUXY P hsupp
  have hF_nn : 0 ≤ wakStrongConverseObj PUXY P R₂ :=
    wakStrongConverseObj_nonneg PUXY P R₂ hsupp
  have h_am1 : 0 ≤ α * (1 - μ) := mul_nonneg hα.1 (sub_nonneg.mpr hμ.2)
  have h_am2 : 0 ≤ α * μ := mul_nonneg hα.1 hμ.1
  have h_am1_le : 1 + α * (1 - μ) ≤ 2 + α * (1 - μ) := by linarith
  have h_am2_le : α * μ ≤ 2 + α * (1 - μ) := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
  have h_1am_le : 1 - α + α * μ ≤ 1 + α * (1 - μ) := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
  have h_1am_nn : 0 ≤ 1 - α + α * μ := by nlinarith [hμ.1, hα.1, hα.2]
  have h_HXU_mul : α * (1 - μ) * condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤
      α * (1 - μ) * R₁ := mul_le_mul_of_nonneg_left hHXU h_am1
  have h_mi_max : α * μ * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) ≤
      (2 + α * (1 - μ)) * max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
    calc
      α * μ * (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂)
        ≤ α * μ * max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) h_am2
      _ ≤ (2 + α * (1 - μ)) *
            max (jointMutualInfoBase2 (PUXY.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
          mul_le_mul_of_nonneg_right h_am2_le (le_max_right _ _)
  have h_y_bound : (1 - α + α * μ) * klDivBase2 (PUXY.map fun w ↦ w.2.2) (P.map Prod.snd) ≤
      (1 + α * (1 - μ)) * klDivBase2 (PUXY.map Prod.snd) P :=
    (mul_le_mul_of_nonneg_left hdpi_y h_1am_nn).trans
      (mul_le_mul_of_nonneg_right h_1am_le
        (klDivBase2_nonneg (PUXY.map Prod.snd) P fun w hw ↦ hsupp w.1 w.2 hw))
  rw [hobj_eq]
  nlinarith [homega_le, hdv, hkl_qp, htau_exp, hdpi_ux, hkl_qp_nn, hdiv_sum, hF_nn,
    h_am1, h_am1_le, h_HXU_mul, h_mi_max, h_y_bound]


end OohamaLowerBound

end Papers.arxiv_2209_10275
