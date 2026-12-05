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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-User Strong Converse Exponents and Strict Separation (Lemma 8, Proposition 7)

Formalization of Section IV-B (Proposition 7 and Lemma 8) of
Takeuchi–Watanabe (`arXiv:2209.10275`), establishing the parametric tilted conversion of
$\hat F_{\mathrm{t}}(R_1 \mid P_X)$ and strict improvement over Oohama's bound
$\hat F_{\mathrm{o}}(R_1 \mid P_X) < \hat F_{\mathrm{t}}(R_1 \mid P_X)$ for $R_1 < H(X)$.

## Main declarations

- `Papers.arxiv_2209_10275.singleUserOohamaExp`,
  `Papers.arxiv_2209_10275.singleUserTightExp`, `Papers.arxiv_2209_10275.tiltedCumulant`.
- `Papers.arxiv_2209_10275.singleUserTightExp_eq_sup_tilted`: Lemma 8 (Eq. (20)).
- `Papers.arxiv_2209_10275.singleUserOohamaExp_eq_sup_tilted`,
  `Papers.arxiv_2209_10275.singleUserOohamaExp_lt_singleUserTightExp`: Proposition 7 (Eq. (19)).
- `Papers.arxiv_2209_10275.lemma8_max_not_attained_counterexample`: non-attainment witness for
  `max` over $\theta \le 0$ at $R_1 = 0$ on a non-uniform binary source.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section IV-B):
  - Lemma 8 (Eq. (20), `main.tex:587`): `singleUserTightExp_eq_sup_tilted`.
  - Proposition 7 (Eq. (19), `main.tex:577`): `singleUserOohamaExp_lt_singleUserTightExp`.

## Formalization notes

- Lemma 8 (Eq. (20), `main.tex:587`) writes $\max_{\theta \le 0}$ instead of $\sup_{\theta \le 0}$;
  at $R_1 = 0$ on the non-uniform binary source `biasedBoolPMF`, no finite $\theta \le 0$ attains
  the supremum (`lemma8_max_not_attained_counterexample`). See `Papers/arxiv_2209_10275/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2209_10275

open scoped BigOperators
open Filter Topology InformationTheory

section SingleUserTightness

/-! ### Single-user exponents and tilted cumulant function (Section IV) -/

/-- Auxiliary tilted kernel $\hat\tau_X^{(\mu, \alpha)}(x) =
\alpha (1 - \mu) \log_2 \frac{1}{P_X(x)}$ for the single-user Oohama bound (`main.tex`, Cor. 5). -/
noncomputable def singleUserOohamaTau {X : Type*} (P : PMF X) (μ α : ℝ) (x : X) : ℝ :=
  α * (1 - μ) * Real.logb 2 (1 / (P x).toReal)

/-- Definitional unfolding of `singleUserOohamaTau`. -/
lemma singleUserOohamaTau_def {X : Type*} (P : PMF X) (μ α : ℝ) (x : X) :
    singleUserOohamaTau P μ α x = α * (1 - μ) * Real.logb 2 (1 / (P x).toReal) := rfl

/-- Cumulant exponent $\hat\Omega^{(\mu, \alpha)}(P_X) =
-\log_2 \sum_{x \in \mathrm{supp}(P_X)} P_X(x) 2^{-\hat\tau_X^{(\mu, \alpha)}(x)}$
(`main.tex`, Corollary 5). -/
noncomputable def singleUserOohamaOmega {X : Type*} [Fintype X] (P : PMF X) (μ α : ℝ) : ℝ :=
  -Real.logb 2 (∑ x : X,
    if P x = 0 then 0 else (P x).toReal * (2 : ℝ) ^ (-singleUserOohamaTau P μ α x))

/-- Definitional unfolding of `singleUserOohamaOmega`. -/
lemma singleUserOohamaOmega_def {X : Type*} [Fintype X] (P : PMF X) (μ α : ℝ) :
    singleUserOohamaOmega P μ α = -Real.logb 2 (∑ x : X,
      if P x = 0 then 0 else (P x).toReal * (2 : ℝ) ^ (-singleUserOohamaTau P μ α x)) := rfl

/-- Parametric objective $\hat f_{\mathrm{o}}^{(\mu, \alpha)}(R_1 \mid P_X) =
\frac{\hat\Omega^{(\mu, \alpha)}(P_X) - \alpha(1-\mu) R_1}{2 + \alpha(1-\mu)}$
(`main.tex`, Corollary 5). -/
noncomputable def singleUserOohamaObj {X : Type*} [Fintype X] (P : PMF X) (R₁ μ α : ℝ) : ℝ :=
  (singleUserOohamaOmega P μ α - α * (1 - μ) * R₁) / (2 + α * (1 - μ))

/-- Definitional unfolding of `singleUserOohamaObj`. -/
lemma singleUserOohamaObj_def {X : Type*} [Fintype X] (P : PMF X) (R₁ μ α : ℝ) :
    singleUserOohamaObj P R₁ μ α =
      (singleUserOohamaOmega P μ α - α * (1 - μ) * R₁) / (2 + α * (1 - μ)) := rfl

/-- Single-user Oohama strong converse exponent lower bound $\hat F_{\mathrm{o}}(R_1 \mid P_X)$
(`main.tex`, Corollary 5). -/
noncomputable def singleUserOohamaExp {X : Type*} [Fintype X] (R₁ : ℝ) (P : PMF X) : ℝ :=
  sSup {v : ℝ | ∃ (μ : ℝ) (α : ℝ), μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
    v = singleUserOohamaObj P R₁ μ α}

/-- Definitional unfolding of `singleUserOohamaExp`. -/
lemma singleUserOohamaExp_def {X : Type*} [Fintype X] (R₁ : ℝ) (P : PMF X) :
    singleUserOohamaExp R₁ P =
      sSup {v : ℝ | ∃ (μ : ℝ) (α : ℝ), μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        v = singleUserOohamaObj P R₁ μ α} := rfl

/-- Single-user tight strong converse exponent $\hat F_{\mathrm{t}}(R_1 \mid P_X) =
\inf_{P_{\tilde{X}} \in \mathcal{P}(\mathcal{X})} \{ D(P_{\tilde{X}} \Vert P_X) +
|H(\tilde{X}) - R_1|^+ \}$ (`main.tex`, Corollary 6). -/
noncomputable def singleUserTightExp {X : Type*} [Fintype X] (R₁ : ℝ) (P : PMF X) : ℝ :=
  sInf {v : ℝ | ∃ (PX' : PMF X),
    (∀ x : X, PX' x ≠ 0 → P x ≠ 0) ∧
    v = klDivBase2 PX' P + max (jointEntropyBase2 PX' - R₁) 0}

/-- Definitional unfolding of `singleUserTightExp`. -/
lemma singleUserTightExp_def {X : Type*} [Fintype X] (R₁ : ℝ) (P : PMF X) :
    singleUserTightExp R₁ P = sInf {v : ℝ | ∃ (PX' : PMF X),
      (∀ x : X, PX' x ≠ 0 → P x ≠ 0) ∧
      v = klDivBase2 PX' P + max (jointEntropyBase2 PX' - R₁) 0} := rfl

/-- Tilted partition sum $Z(\theta) = \sum_{x \in \mathrm{supp}(P_X)} P_X(x)^{1 - \theta}$. -/
noncomputable def tiltedSum {X : Type*} [Fintype X] (P : PMF X) (θ : ℝ) : ℝ :=
  ∑ x : X, if P x = 0 then 0 else (P x).toReal ^ (1 - θ)

/-- Tilted cumulant function
$s(\theta) = \log_2 \sum_{x \in \mathrm{supp}(P_X)} P_X(x)^{1 - \theta}$
(`main.tex`, Lemma 8). -/
noncomputable def tiltedCumulant {X : Type*} [Fintype X] (P : PMF X) (θ : ℝ) : ℝ :=
  Real.logb 2 (tiltedSum P θ)

private lemma pmf_sum_toReal_eq_one {X : Type*} [Fintype X] (P : PMF X) :
    ∑ x : X, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ P.apply_ne_top x),
    (tsum_eq_sum (L := SummationFilter.unconditional _) (f := fun x ↦ P x)
      (fun x hx ↦ absurd (Finset.mem_univ x) hx)).symm,
    P.tsum_coe, ENNReal.toReal_one]

private lemma continuous_sum_univ {X : Type*} [Fintype X] (f : X → ℝ → ℝ)
    (hf : ∀ x : X, Continuous (f x)) :
    Continuous (fun θ ↦ ∑ x : X, f x θ) := by
  classical
  induction (Finset.univ : Finset X) using Finset.induction with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma tendsto_sum_univ {X : Type*} [Fintype X] (f : X → ℕ → ℝ) (l : X → ℝ)
    (hf : ∀ x : X, Tendsto (f x) atTop (nhds (l x))) :
    Tendsto (fun n ↦ ∑ x : X, f x n) atTop (nhds (∑ x : X, l x)) := by
  classical
  induction (Finset.univ : Finset X) using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

private lemma tiltedSum_pos {X : Type*} [Fintype X] (P : PMF X) (θ : ℝ) :
    0 < tiltedSum P θ := by
  classical
  obtain ⟨x₀, hx₀⟩ := P.support_nonempty
  have hx₀_ne : P x₀ ≠ 0 := hx₀
  have hp₀_pos : 0 < (P x₀).toReal := ENNReal.toReal_pos hx₀_ne (PMF.apply_ne_top P x₀)
  refine lt_of_lt_of_le (by simp [hx₀_ne, Real.rpow_pos_of_pos hp₀_pos])
    (Finset.single_le_sum (f := fun x ↦ if P x = 0 then 0 else (P x).toReal ^ (1 - θ))
      (fun x _ ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg ENNReal.toReal_nonneg _])
      (Finset.mem_univ x₀))

private lemma tiltedSum_zero {X : Type*} [Fintype X] (P : PMF X) :
    tiltedSum P 0 = 1 := by
  classical
  dsimp only [tiltedSum]
  have hterm : ∀ x : X, (if P x = 0 then (0 : ℝ) else (P x).toReal ^ (1 - (0 : ℝ))) =
      (P x).toReal := fun x ↦ by
    by_cases hx : P x = 0
    · simp [hx]
    · simp [hx]
  simp_rw [hterm]
  exact pmf_sum_toReal_eq_one P

private lemma tiltedCumulant_zero {X : Type*} [Fintype X] (P : PMF X) :
    tiltedCumulant P 0 = 0 := by
  rw [tiltedCumulant, tiltedSum_zero, Real.logb_one]

private lemma continuous_tiltedSum {X : Type*} [Fintype X] (P : PMF X) :
    Continuous (tiltedSum P) := by
  refine continuous_sum_univ _ fun x ↦ ?_
  by_cases hx : P x = 0
  · simp [hx, continuous_const]
  · simp only [hx, ↓reduceIte]
    have hp_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top P x)
    exact Continuous.rpow continuous_const (continuous_const.sub continuous_id)
      (fun _ ↦ Or.inl hp_pos.ne')

private lemma continuous_tiltedCumulant {X : Type*} [Fintype X] (P : PMF X) :
    Continuous (tiltedCumulant P) :=
  ((continuous_tiltedSum P).log fun θ ↦ (tiltedSum_pos P θ).ne').div_const _

private lemma hasDerivAt_tiltedCumulant_zero {X : Type*} [Fintype X] (P : PMF X) :
    HasDerivAt (tiltedCumulant P) (jointEntropyBase2 P) 0 := by
  classical
  have hterm : ∀ x : X,
      HasDerivAt (fun θ : ℝ ↦ if P x = 0 then (0 : ℝ) else (P x).toReal ^ (1 - θ))
        (Real.negMulLog (P x).toReal) 0 := by
    intro x
    by_cases hx : P x = 0
    · simp [hx, hasDerivAt_const]
    · simp only [hx, ↓reduceIte]
      have hp_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top P x)
      have hsub : HasDerivAt (fun θ : ℝ ↦ (1 : ℝ) - θ) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
      have hpow := hsub.const_rpow hp_pos
      convert hpow using 1
      simp only [sub_zero, Real.rpow_one, Real.negMulLog]
      ring
  have hsum : HasDerivAt (tiltedSum P) (pmfShannonEntropyReal P) 0 := by
    rw [pmfShannonEntropyReal_def]
    convert HasDerivAt.sum (u := Finset.univ) fun x _ ↦ hterm x using 1
    ext θ
    simp [tiltedSum]
  have hlog : HasDerivAt (fun θ ↦ Real.log (tiltedSum P θ))
      (pmfShannonEntropyReal P / tiltedSum P 0) 0 :=
    hsum.log (tiltedSum_pos P 0).ne'
  have hdiv : HasDerivAt (tiltedCumulant P)
      ((pmfShannonEntropyReal P / tiltedSum P 0) / Real.log 2) 0 :=
    hlog.div_const (Real.log 2)
  convert hdiv using 1
  rw [tiltedSum_zero, div_one, jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def]

/-- Tilted probability distribution $Q_\theta(x) = P_X(x)^{1 - \theta} / Z(\theta)$. -/
private noncomputable def tiltedPMF {X : Type*} [Fintype X] (P : PMF X) (θ : ℝ) : PMF X :=
  PMF.ofFintype
    (fun x ↦ ENNReal.ofReal ((if P x = 0 then 0 else (P x).toReal ^ (1 - θ)) / tiltedSum P θ))
    (by
      classical
      have hZ := tiltedSum_pos P θ
      have hnonneg : ∀ x : X,
          0 ≤ (if P x = 0 then 0 else (P x).toReal ^ (1 - θ)) / tiltedSum P θ := fun x ↦
        div_nonneg (by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg ENNReal.toReal_nonneg _])
          hZ.le
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hnonneg x, ← Finset.sum_div]
      change ENNReal.ofReal (tiltedSum P θ / tiltedSum P θ) = 1
      rw [div_self hZ.ne', ENNReal.ofReal_one])

private lemma tiltedPMF_apply_toReal {X : Type*} [Fintype X] (P : PMF X) (θ : ℝ) (x : X) :
    (tiltedPMF P θ x).toReal =
      (if P x = 0 then 0 else (P x).toReal ^ (1 - θ)) / tiltedSum P θ := by
  classical
  dsimp only [tiltedPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg ENNReal.toReal_nonneg _])
    (tiltedSum_pos P θ).le

private lemma tiltedPMF_ne_zero_iff {X : Type*} [Fintype X] (P : PMF X) (θ : ℝ) (x : X) :
    tiltedPMF P θ x ≠ 0 ↔ P x ≠ 0 := by
  classical
  dsimp only [tiltedPMF]
  rw [PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  by_cases hx : P x = 0
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    have hp_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top P x)
    exact ⟨fun _ ↦ hx, fun _ ↦ div_pos (Real.rpow_pos_of_pos hp_pos _) (tiltedSum_pos P θ)⟩

private lemma continuous_jointEntropyBase2_tiltedPMF {X : Type*} [Fintype X] (P : PMF X) :
    Continuous (fun θ : ℝ ↦ jointEntropyBase2 (tiltedPMF P θ)) := by
  classical
  have heq : (fun θ : ℝ ↦ jointEntropyBase2 (tiltedPMF P θ)) =
      fun θ ↦ (∑ x : X, Real.negMulLog ((tiltedPMF P θ x).toReal)) / Real.log 2 := by
    funext θ
    rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def]
  rw [heq]
  refine Continuous.div_const (continuous_sum_univ _ fun x ↦ ?_) _
  simp_rw [tiltedPMF_apply_toReal]
  refine Real.continuous_negMulLog.comp (Continuous.div ?_ (continuous_tiltedSum P)
    fun θ ↦ (tiltedSum_pos P θ).ne')
  by_cases hx : P x = 0
  · simp [hx, continuous_const]
  · simp only [hx, ↓reduceIte]
    have hp_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top P x)
    exact Continuous.rpow continuous_const (continuous_const.sub continuous_id)
      (fun _ ↦ Or.inl hp_pos.ne')

/-- Fundamental tilted-divergence identity:
$D(P_{\tilde{X}} \Vert Q_\theta) =
  (1 - \theta) D(P_{\tilde{X}} \Vert P_X) - \theta H(\tilde{X}) + s(\theta)$
for any $P_{\tilde{X}} \ll P_X$ and any $\theta \in \mathbb{R}$. -/
private lemma klDivBase2_tiltedPMF_eq {X : Type*} [Fintype X] (P PX' : PMF X)
    (hsupp : ∀ x : X, PX' x ≠ 0 → P x ≠ 0) (θ : ℝ) :
    klDivBase2 PX' (tiltedPMF P θ) =
      (1 - θ) * klDivBase2 PX' P - θ * jointEntropyBase2 PX' + tiltedCumulant P θ := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hZ_pos : 0 < tiltedSum P θ := tiltedSum_pos P θ
  rw [klDivBase2_eq_sum, klDivBase2_eq_sum, jointEntropyBase2_def, pmfEntropyBase_def,
    Nat.cast_ofNat, ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
  have hterm : ∀ x : X,
      (PX' x).toReal * Real.logb 2 ((PX' x).toReal / (tiltedPMF P θ x).toReal) =
        (1 - θ) * ((PX' x).toReal * Real.logb 2 ((PX' x).toReal / (P x).toReal)) -
        θ * (Real.negMulLog (PX' x).toReal / Real.log 2) +
        (PX' x).toReal * tiltedCumulant P θ := by
    intro x
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := PX' x)) with hq0 | hq_pos
    · simp [← hq0, Real.negMulLog]
    have hq_ne : PX' x ≠ 0 := fun h ↦ hq_pos.ne' (by simp [h])
    have hp_ne : P x ≠ 0 := hsupp x hq_ne
    have hp_pos : 0 < (P x).toReal := ENNReal.toReal_pos hp_ne (PMF.apply_ne_top P x)
    rw [tiltedPMF_apply_toReal, ite_eq_right_iff.mpr (fun h ↦ absurd h hp_ne), tiltedCumulant]
    simp only [Real.logb, Real.negMulLog]
    rw [Real.log_div hq_pos.ne' (div_pos (Real.rpow_pos_of_pos hp_pos _) hZ_pos).ne',
      Real.log_div (Real.rpow_pos_of_pos hp_pos _).ne' hZ_pos.ne',
      Real.log_rpow hp_pos, Real.log_div hq_pos.ne' hp_pos.ne']
    field_simp [hlog2_pos.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul, ← Finset.sum_div, pmf_sum_toReal_eq_one PX', one_mul]

/-- Lemma 8 (Eq. (20), `main.tex:587`):
parametric Legendre–Fenchel representation of the single-user tight strong converse exponent
$$\hat F_{\mathrm{t}}(R_1 \mid P_X) =
  \sup_{\theta \le 0} \frac{-s(\theta) + \theta R_1}{1 - \theta}.$$ -/
theorem singleUserTightExp_eq_sup_tilted {X : Type*} [Fintype X] (R₁ : ℝ) (P : PMF X) :
    singleUserTightExp R₁ P =
      sSup {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} := by
  classical
  have hS_bdd :
      BddAbove {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} := by
    refine ⟨klDivBase2 P P + max (jointEntropyBase2 P - R₁) 0, ?_⟩
    rintro v ⟨θ, hθ, rfl⟩
    have h1θ : 0 < 1 - θ := by linarith
    have hid := klDivBase2_tiltedPMF_eq P P (fun _ h ↦ h) θ
    have hkl_nn := klDivBase2_nonneg P (tiltedPMF P θ) fun x hx ↦
      (tiltedPMF_ne_zero_iff P θ x).mpr hx
    rw [klDivBase2_self, mul_zero, zero_sub] at hid
    rw [div_le_iff₀ h1θ]
    rcases le_total (jointEntropyBase2 P) R₁ with hHR | hRH
    · rw [max_eq_right (sub_nonpos.mpr hHR), add_zero, klDivBase2_self, zero_mul]
      have hθ_prod : θ * R₁ ≤ θ * jointEntropyBase2 P :=
        mul_le_mul_of_nonpos_left hHR hθ
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hRH), klDivBase2_self, zero_add]
      have hθ_prod : (-θ) * (jointEntropyBase2 P - R₁) ≤ (1 - θ) * (jointEntropyBase2 P - R₁) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hRH)
      linarith
  have hT_ne : {v : ℝ | ∃ (PX' : PMF X), (∀ x : X, PX' x ≠ 0 → P x ≠ 0) ∧
      v = klDivBase2 PX' P + max (jointEntropyBase2 PX' - R₁) 0}.Nonempty :=
    ⟨klDivBase2 P P + max (jointEntropyBase2 P - R₁) 0, P, fun _ h ↦ h, rfl⟩
  have hT_bdd : BddBelow {v : ℝ | ∃ (PX' : PMF X), (∀ x : X, PX' x ≠ 0 → P x ≠ 0) ∧
      v = klDivBase2 PX' P + max (jointEntropyBase2 PX' - R₁) 0} := by
    refine ⟨0, ?_⟩
    rintro v ⟨PX', hsupp, rfl⟩
    exact add_nonneg (klDivBase2_nonneg PX' P hsupp) (le_max_right _ _)
  -- Direction 1: sup ≤ inf (weak duality)
  have h_le : sSup {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} ≤
      singleUserTightExp R₁ P := by
    refine le_csInf hT_ne ?_
    rintro u ⟨PX', hsupp, rfl⟩
    refine csSup_le ⟨0, 0, le_rfl, by simp [tiltedCumulant_zero]⟩ ?_
    rintro v ⟨θ, hθ, rfl⟩
    have h1θ : 0 < 1 - θ := by linarith
    have hid := klDivBase2_tiltedPMF_eq P PX' hsupp θ
    have hkl_nn := klDivBase2_nonneg PX' (tiltedPMF P θ) fun x hx ↦
      (tiltedPMF_ne_zero_iff P θ x).mpr (hsupp x hx)
    rw [div_le_iff₀ h1θ]
    rcases le_total (jointEntropyBase2 PX') R₁ with hHR | hRH
    · rw [max_eq_right (sub_nonpos.mpr hHR), add_zero]
      have hθ_prod : θ * R₁ ≤ θ * jointEntropyBase2 PX' :=
        mul_le_mul_of_nonpos_left hHR hθ
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hRH)]
      have hθ_prod : (-θ) * (jointEntropyBase2 PX' - R₁) ≤ (1 - θ) * (jointEntropyBase2 PX' - R₁) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hRH)
      linarith
  -- Direction 2: inf ≤ sup (strong duality via tilted family Q_θ and extreme uniform distribution)
  have h_ge : singleUserTightExp R₁ P ≤
      sSup {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} := by
    -- Case A: R₁ ≥ H(X), achieved at θ = 0 with PX' = P
    rcases le_total (jointEntropyBase2 P) R₁ with hHR | hRH
    · refine (csInf_le hT_bdd ⟨P, fun _ h ↦ h, rfl⟩).trans ?_
      rw [klDivBase2_self, max_eq_right (sub_nonpos.mpr hHR), add_zero]
      exact le_csSup hS_bdd ⟨0, le_rfl, by simp [tiltedCumulant_zero]⟩
    -- Analyze maximum probability p_max and argmax set M
    obtain ⟨x₀, hx₀⟩ := P.support_nonempty
    let p_max : ℝ := Finset.univ.sup' ⟨x₀, Finset.mem_univ x₀⟩ (fun x ↦ (P x).toReal)
    have hp_max_pos : 0 < p_max :=
      lt_of_lt_of_le (ENNReal.toReal_pos hx₀ (PMF.apply_ne_top P x₀))
        (Finset.le_sup' (fun x ↦ (P x).toReal) (Finset.mem_univ x₀))
    let M : Finset X := Finset.univ.filter fun x : X ↦ (P x).toReal = p_max
    have hM_ne : M.Nonempty := by
      obtain ⟨xm, _, hxm⟩ := Finset.exists_mem_eq_sup' ⟨x₀, Finset.mem_univ x₀⟩
        (fun x ↦ (P x).toReal)
      exact ⟨xm, Finset.mem_filter.mpr ⟨Finset.mem_univ xm, hxm.symm⟩⟩
    have hM_card_pos : 0 < M.card := Finset.card_pos.mpr hM_ne
    have hM_rpos : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hM_card_pos
    have hM_supp : ∀ x ∈ M, P x ≠ 0 := fun x hx hpx ↦ by
      have heq : (P x).toReal = p_max := (Finset.mem_filter.mp hx).2
      rw [hpx, ENNReal.toReal_zero] at heq
      linarith
    -- Case B: R₁ ≤ log₂ |M|, achieved by uniform PMF on M via θ → -∞
    rcases le_or_gt R₁ (Real.logb 2 M.card) with hRM | hMR_lt
    · let PunifM : PMF X := PMF.ofFintype
        (fun x ↦ if x ∈ M then ENNReal.ofReal ((M.card : ℝ)⁻¹) else 0)
        (by
          rw [← Finset.sum_subset (Finset.subset_univ M)
            (fun x _ hx ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hx))]
          have ht : ∀ x ∈ M, (if x ∈ M then ENNReal.ofReal ((M.card : ℝ)⁻¹) else 0) =
              ENNReal.ofReal ((M.card : ℝ)⁻¹) :=
            fun x hx ↦ ite_eq_left_iff.mpr (fun h ↦ absurd hx h)
          rw [Finset.sum_congr rfl ht, Finset.sum_const, ← ENNReal.ofReal_nsmul,
            nsmul_eq_mul, mul_inv_cancel₀ hM_rpos.ne', ENNReal.ofReal_one])
      have hPunif_supp : ∀ x : X, PunifM x ≠ 0 → P x ≠ 0 := by
        intro x hx
        dsimp only [PunifM] at hx
        rw [PMF.ofFintype_apply] at hx
        split_ifs at hx with hxM
        · exact hM_supp x hxM
        · exact absurd rfl hx
      have hPunif_apply : ∀ x : X, (PunifM x).toReal = if x ∈ M then (M.card : ℝ)⁻¹ else 0 := by
        intro x
        dsimp only [PunifM]
        rw [PMF.ofFintype_apply]
        split_ifs <;> simp [ENNReal.toReal_ofReal (inv_nonneg.mpr hM_rpos.le)]
      have hPunif_H : jointEntropyBase2 PunifM = Real.logb 2 M.card := by
        rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
          pmfShannonEntropyReal_def, Real.logb]
        simp_rw [hPunif_apply]
        rw [← Finset.sum_subset (Finset.subset_univ M)
          (fun x _ hx ↦ by simp [hx, Real.negMulLog])]
        have hsum_M : (∑ x ∈ M, Real.negMulLog (if x ∈ M then (M.card : ℝ)⁻¹ else 0)) =
            ∑ _x ∈ M, (M.card : ℝ)⁻¹ * Real.log M.card := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [hx, ↓reduceIte, Real.negMulLog, Real.log_inv]
          ring
        rw [hsum_M, Finset.sum_const, nsmul_eq_mul]
        field_simp [hM_rpos.ne', (Real.log_pos one_lt_two).ne']
      have hPunif_kl : klDivBase2 PunifM P = -Real.logb 2 M.card - Real.logb 2 p_max := by
        rw [klDivBase2_eq_sum]
        simp_rw [hPunif_apply]
        rw [← Finset.sum_subset (Finset.subset_univ M) (fun x _ hx ↦ by simp [hx])]
        have hterm : ∀ x ∈ M,
            (if x ∈ M then (M.card : ℝ)⁻¹ else 0) *
              Real.logb 2 ((if x ∈ M then (M.card : ℝ)⁻¹ else 0) / (P x).toReal) =
            (M.card : ℝ)⁻¹ * (-Real.logb 2 M.card - Real.logb 2 p_max) := fun x hx ↦ by
          simp only [hx, ↓reduceIte, (Finset.mem_filter.mp hx).2]
          rw [Real.logb_div (inv_ne_zero hM_rpos.ne') hp_max_pos.ne', Real.logb_inv]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
        field_simp [hM_rpos.ne']
      have h_obj_val : klDivBase2 PunifM P + max (jointEntropyBase2 PunifM - R₁) 0 =
          -Real.logb 2 p_max - R₁ := by
        rw [hPunif_H, max_eq_left (sub_nonneg.mpr hRM), hPunif_kl]
        ring
      -- Lower bound the supremum over θ ≤ 0 by taking θ = -n as n → ∞
      have h_sup_ge : -Real.logb 2 p_max - R₁ ≤
          sSup {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} := by
        have hcardX_pos : (0 : ℝ) < (Fintype.card X : ℝ) :=
          Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩)
        have h_lim : Tendsto
            (fun n : ℕ ↦ (-tiltedCumulant P (-(n : ℝ)) + (-(n : ℝ)) * R₁) / (1 - (-(n : ℝ))))
            atTop (nhds (-Real.logb 2 p_max - R₁)) := by
          have h_bnd : ∀ n : ℕ,
              -Real.logb 2 p_max - R₁ + (R₁ - Real.logb 2 (Fintype.card X)) / ((n : ℝ) + 1) ≤
                (-tiltedCumulant P (-(n : ℝ)) + (-(n : ℝ)) * R₁) / (1 - (-(n : ℝ))) ∧
              (-tiltedCumulant P (-(n : ℝ)) + (-(n : ℝ)) * R₁) / (1 - (-(n : ℝ))) ≤
                -Real.logb 2 p_max - R₁ + (R₁ - Real.logb 2 M.card) / ((n : ℝ) + 1) := by
            intro n
            have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            have h1n : 1 - (-(n : ℝ)) = (n : ℝ) + 1 := by ring
            have hZ_up : tiltedSum P (-(n : ℝ)) ≤ (Fintype.card X : ℝ) * p_max ^ ((n : ℝ) + 1) := by
              rw [tiltedSum, h1n]
              calc
                ∑ x : X, (if P x = 0 then (0 : ℝ) else (P x).toReal ^ ((n : ℝ) + 1))
                  ≤ ∑ _x : X, p_max ^ ((n : ℝ) + 1) := by
                      refine Finset.sum_le_sum fun x _ ↦ ?_
                      split_ifs with hx
                      · exact Real.rpow_nonneg hp_max_pos.le _
                      · exact Real.rpow_le_rpow ENNReal.toReal_nonneg
                          (Finset.le_sup' (fun y ↦ (P y).toReal) (Finset.mem_univ x))
                          hn1_pos.le
                _ = (Fintype.card X : ℝ) * p_max ^ ((n : ℝ) + 1) := by
                      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hZ_low : (M.card : ℝ) * p_max ^ ((n : ℝ) + 1) ≤ tiltedSum P (-(n : ℝ)) := by
              rw [tiltedSum, h1n]
              calc
                (M.card : ℝ) * p_max ^ ((n : ℝ) + 1)
                  = ∑ x ∈ M, (if P x = 0 then (0 : ℝ) else (P x).toReal ^ ((n : ℝ) + 1)) := by
                      have ht : ∀ x ∈ M,
                          (if P x = 0 then (0 : ℝ) else (P x).toReal ^ ((n : ℝ) + 1)) =
                            p_max ^ ((n : ℝ) + 1) := fun x hx ↦ by
                        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hM_supp x hx)),
                          (Finset.mem_filter.mp hx).2]
                      rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
                _ ≤ ∑ x : X, (if P x = 0 then (0 : ℝ) else (P x).toReal ^ ((n : ℝ) + 1)) :=
                      Finset.sum_le_univ_sum_of_nonneg fun x ↦ by
                        split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg ENNReal.toReal_nonneg _]
            have hs_up : tiltedCumulant P (-(n : ℝ)) ≤
                Real.logb 2 (Fintype.card X) + ((n : ℝ) + 1) * Real.logb 2 p_max := by
              have h1 := (Real.logb_le_logb one_lt_two (tiltedSum_pos P (-(n : ℝ)))
                (mul_pos hcardX_pos (Real.rpow_pos_of_pos hp_max_pos _))).mpr hZ_up
              rw [Real.logb_mul hcardX_pos.ne' (Real.rpow_pos_of_pos hp_max_pos _).ne',
                Real.logb_rpow_eq_mul_logb_of_pos hp_max_pos] at h1
              exact h1
            have hs_low : Real.logb 2 M.card + ((n : ℝ) + 1) * Real.logb 2 p_max ≤
                tiltedCumulant P (-(n : ℝ)) := by
              have h1 := (Real.logb_le_logb one_lt_two
                (mul_pos hM_rpos (Real.rpow_pos_of_pos hp_max_pos _))
                (tiltedSum_pos P (-(n : ℝ)))).mpr hZ_low
              rw [Real.logb_mul hM_rpos.ne' (Real.rpow_pos_of_pos hp_max_pos _).ne',
                Real.logb_rpow_eq_mul_logb_of_pos hp_max_pos] at h1
              exact h1
            rw [h1n]
            constructor
            · rw [le_div_iff₀ hn1_pos]
              have hr :
                  (-Real.logb 2 p_max - R₁ +
                      (R₁ - Real.logb 2 (Fintype.card X)) / ((n : ℝ) + 1)) *
                    ((n : ℝ) + 1) =
                  -(Real.logb 2 (Fintype.card X) + ((n : ℝ) + 1) * Real.logb 2 p_max) +
                    (-(n : ℝ)) * R₁ := by
                field_simp [hn1_pos.ne']; ring
              linarith
            · rw [div_le_iff₀ hn1_pos]
              have hr : (-Real.logb 2 p_max - R₁ + (R₁ - Real.logb 2 M.card) / ((n : ℝ) + 1)) *
                  ((n : ℝ) + 1) =
                  -(Real.logb 2 M.card + ((n : ℝ) + 1) * Real.logb 2 p_max) +
                    (-(n : ℝ)) * R₁ := by
                field_simp [hn1_pos.ne']; ring
              linarith
          have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hlow_t : Tendsto
              (fun n : ℕ ↦ -Real.logb 2 p_max - R₁ +
                (R₁ - Real.logb 2 (Fintype.card X)) / ((n : ℝ) + 1))
              atTop (nhds (-Real.logb 2 p_max - R₁)) := by
            have h1 := (tendsto_const_nhds (x := -Real.logb 2 p_max - R₁)).add
              (h0.const_mul (R₁ - Real.logb 2 (Fintype.card X)))
            simpa [div_eq_mul_inv, mul_comm] using h1
          have hup_t : Tendsto
              (fun n : ℕ ↦ -Real.logb 2 p_max - R₁ +
                (R₁ - Real.logb 2 M.card) / ((n : ℝ) + 1))
              atTop (nhds (-Real.logb 2 p_max - R₁)) := by
            have h1 := (tendsto_const_nhds (x := -Real.logb 2 p_max - R₁)).add
              (h0.const_mul (R₁ - Real.logb 2 M.card))
            simpa [div_eq_mul_inv, mul_comm] using h1
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hup_t
            (fun n ↦ (h_bnd n).1) (fun n ↦ (h_bnd n).2)
        exact le_of_tendsto' h_lim fun n ↦ le_csSup hS_bdd
          ⟨-(n : ℝ), by linarith [Nat.cast_nonneg (α := ℝ) n], rfl⟩
      exact (csInf_le hT_bdd ⟨PunifM, hPunif_supp, rfl⟩).trans (h_obj_val.le.trans h_sup_ge)
    -- Case C: log₂ |M| < R₁ < H(X), solve H(Q_{θ*}) = R₁ by IVT
    have h_lim_H : Tendsto (fun n : ℕ ↦ jointEntropyBase2 (tiltedPMF P (-(n : ℝ))))
        atTop (nhds (Real.logb 2 M.card)) := by
      let ratio : ℕ → ℝ := fun n ↦
        ∑ x : X, if P x = 0 then 0 else ((P x).toReal / p_max) ^ ((n : ℝ) + 1)
      have hratio_lim : Tendsto ratio atTop (nhds (M.card : ℝ)) := by
        have hterm : ∀ x : X,
            Tendsto
              (fun n : ℕ ↦ if P x = 0 then (0 : ℝ) else ((P x).toReal / p_max) ^ ((n : ℝ) + 1))
              atTop (nhds (if x ∈ M then 1 else 0)) := by
          intro x
          by_cases hx : P x = 0
          · have hxM : x ∉ M := fun h ↦ hM_supp x h hx
            simp [hx, hxM]
          · simp only [hx, ↓reduceIte]
            by_cases hxM : x ∈ M
            · simp [hxM, (Finset.mem_filter.mp hxM).2, div_self hp_max_pos.ne']
            · simp only [hxM, ↓reduceIte]
              have hlt : (P x).toReal < p_max :=
                lt_of_le_of_ne (Finset.le_sup' (fun y ↦ (P y).toReal) (Finset.mem_univ x))
                  (fun h ↦ hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
              have hdiv_lt : (P x).toReal / p_max < 1 := (div_lt_one hp_max_pos).mpr hlt
              have hdiv_nn : 0 ≤ (P x).toReal / p_max :=
                div_nonneg ENNReal.toReal_nonneg hp_max_pos.le
              have hp_pow :
                  Tendsto (fun n : ℕ ↦ ((P x).toReal / p_max) ^ (n + 1)) atTop (nhds 0) :=
                (tendsto_pow_atTop_nhds_zero_of_lt_one hdiv_nn hdiv_lt).comp
                  (tendsto_add_atTop_nat 1)
              refine hp_pow.congr fun n ↦ ?_
              rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
        have hsum := tendsto_sum_univ _ _ hterm
        convert hsum using 1
        rw [← Finset.sum_subset (Finset.subset_univ M)
          (fun x _ hx ↦ ite_eq_right_iff.mpr (fun h ↦ absurd h hx))]
        simp [Finset.sum_const, nsmul_eq_mul]
      have hQ_lim : ∀ x : X,
          Tendsto (fun n : ℕ ↦ (tiltedPMF P (-(n : ℝ)) x).toReal) atTop
            (nhds (if x ∈ M then (M.card : ℝ)⁻¹ else 0)) := by
        intro x
        have h_eq : ∀ n : ℕ, (tiltedPMF P (-(n : ℝ)) x).toReal =
            (if P x = 0 then 0 else ((P x).toReal / p_max) ^ ((n : ℝ) + 1)) / ratio n := fun n ↦ by
          rw [tiltedPMF_apply_toReal]
          have h1n : 1 - (-(n : ℝ)) = (n : ℝ) + 1 := by ring
          rw [h1n]
          have hZ_eq : tiltedSum P (-(n : ℝ)) = p_max ^ ((n : ℝ) + 1) * ratio n := by
            dsimp only [tiltedSum, ratio]
            rw [h1n, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : P y = 0
            · simp [hy]
            · simp only [hy, ↓reduceIte]
              rw [Real.div_rpow ENNReal.toReal_nonneg hp_max_pos.le]
              field_simp [(Real.rpow_pos_of_pos hp_max_pos _).ne']
          rw [hZ_eq]
          by_cases hx : P x = 0
          · simp [hx]
          · simp only [hx, ↓reduceIte]
            rw [Real.div_rpow ENNReal.toReal_nonneg hp_max_pos.le]
            field_simp [(Real.rpow_pos_of_pos hp_max_pos _).ne']
        simp_rw [h_eq]
        by_cases hx : P x = 0
        · have hxM : x ∉ M := fun h ↦ hM_supp x h hx
          simp [hx, hxM]
        · by_cases hxM : x ∈ M
          · have hnum : Tendsto
                (fun n : ℕ ↦ if P x = 0 then (0 : ℝ) else ((P x).toReal / p_max) ^ ((n : ℝ) + 1))
                atTop (nhds 1) := by
              simp [hx, (Finset.mem_filter.mp hxM).2, div_self hp_max_pos.ne']
            have hdiv : Tendsto
                (fun n : ℕ ↦ (if P x = 0 then (0 : ℝ) else ((P x).toReal / p_max) ^ ((n : ℝ) + 1)) /
                  ratio n) atTop (nhds (1 / (M.card : ℝ))) :=
              hnum.div hratio_lim hM_rpos.ne'
            simp only [hxM, ↓reduceIte]
            simpa only [one_div] using hdiv
          · have hlt : (P x).toReal < p_max :=
              lt_of_le_of_ne (Finset.le_sup' (fun y ↦ (P y).toReal) (Finset.mem_univ x))
                (fun h ↦ hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩))
            have hnum : Tendsto
                (fun n : ℕ ↦ if P x = 0 then (0 : ℝ) else ((P x).toReal / p_max) ^ ((n : ℝ) + 1))
                atTop (nhds 0) := by
              simp only [hx, ↓reduceIte]
              have hp_pow : Tendsto (fun n : ℕ ↦ ((P x).toReal / p_max) ^ (n + 1)) atTop (nhds 0) :=
                (tendsto_pow_atTop_nhds_zero_of_lt_one
                  (div_nonneg ENNReal.toReal_nonneg hp_max_pos.le)
                  ((div_lt_one hp_max_pos).mpr hlt)).comp (tendsto_add_atTop_nat 1)
              refine hp_pow.congr fun n ↦ ?_
              rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
            have hdiv : Tendsto
                (fun n : ℕ ↦ (if P x = 0 then (0 : ℝ) else ((P x).toReal / p_max) ^ ((n : ℝ) + 1)) /
                  ratio n) atTop (nhds (0 / (M.card : ℝ))) :=
              hnum.div hratio_lim hM_rpos.ne'
            simp only [hxM, ↓reduceIte]
            simpa only [zero_div] using hdiv
      have hH_sum := tendsto_sum_univ _ _ fun x ↦
        (Real.continuous_negMulLog.tendsto _).comp (hQ_lim x)
      have hH_div := hH_sum.div_const (Real.log 2)
      convert hH_div using 1
      · funext n
        rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
          pmfShannonEntropyReal_def]
        simp only [Function.comp_apply]
      · rw [← Finset.sum_subset (Finset.subset_univ M)
          (fun x _ hx ↦ by simp [hx, Real.negMulLog])]
        have hsum_M : (∑ x ∈ M, Real.negMulLog (if x ∈ M then (M.card : ℝ)⁻¹ else 0)) =
            ∑ _x ∈ M, (M.card : ℝ)⁻¹ * Real.log M.card := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          simp only [hx, ↓reduceIte, Real.negMulLog, Real.log_inv]
          ring
        rw [hsum_M, Finset.sum_const, nsmul_eq_mul, Real.logb]
        field_simp [hM_rpos.ne', (Real.log_pos one_lt_two).ne']
    -- Pick n₀ large enough that H(Q_{-n₀}) < R₁
    obtain ⟨n₀, hn₀⟩ := ((tendsto_order.mp h_lim_H).2 R₁ hMR_lt).exists
    have hQ0_eq : tiltedPMF P 0 = P := by
      ext x
      rw [tiltedPMF, PMF.ofFintype_apply, tiltedSum_zero, div_one]
      by_cases hx : P x = 0
      · simp [hx]
      · simp [hx, ENNReal.ofReal_toReal (PMF.apply_ne_top P x)]
    have hR₁_mem : R₁ ∈ Set.Icc
        (jointEntropyBase2 (tiltedPMF P (-(n₀ : ℝ))))
        (jointEntropyBase2 (tiltedPMF P 0)) := by
      rw [hQ0_eq]
      exact ⟨hn₀.le, hRH⟩
    obtain ⟨θ_star, hθ_mem, hθ_eq⟩ := intermediate_value_Icc
      (by linarith [Nat.cast_nonneg (α := ℝ) n₀] : -(n₀ : ℝ) ≤ 0)
      (continuous_jointEntropyBase2_tiltedPMF P).continuousOn hR₁_mem
    simp only at hθ_eq
    have hθ_nonpos : θ_star ≤ 0 := hθ_mem.2
    have h1θ_pos : 0 < 1 - θ_star := by linarith
    have hid_star := klDivBase2_tiltedPMF_eq P (tiltedPMF P θ_star)
      (fun x hx ↦ (tiltedPMF_ne_zero_iff P θ_star x).mp hx) θ_star
    rw [klDivBase2_self, hθ_eq] at hid_star
    have hkl_star : klDivBase2 (tiltedPMF P θ_star) P =
        (-tiltedCumulant P θ_star + θ_star * R₁) / (1 - θ_star) := by
      rw [eq_div_iff h1θ_pos.ne']
      linarith
    refine (csInf_le hT_bdd ⟨tiltedPMF P θ_star,
      fun x hx ↦ (tiltedPMF_ne_zero_iff P θ_star x).mp hx, rfl⟩).trans ?_
    rw [hθ_eq, sub_self, max_self, add_zero, hkl_star]
    exact le_csSup hS_bdd ⟨θ_star, hθ_nonpos, rfl⟩
  exact le_antisymm h_ge h_le

/-- Parametric expression for the single-user Oohama exponent (Eq. (23), `main.tex:611`):
$$\hat F_{\mathrm{o}}(R_1 \mid P_X) =
\sup_{\theta \in [-1, 0]} \frac{-s(\theta) + \theta R_1}{2 - \theta}.$$ -/
theorem singleUserOohamaExp_eq_sup_tilted {X : Type*} [Fintype X] (R₁ : ℝ) (P : PMF X) :
    singleUserOohamaExp R₁ P =
      sSup {v : ℝ | ∃ (θ : ℝ), θ ∈ Set.Icc (-1 : ℝ) 0 ∧
        v = (-tiltedCumulant P θ + θ * R₁) / (2 - θ)} := by
  classical
  have homega_eq : ∀ (μ α : ℝ),
      singleUserOohamaOmega P μ α = -tiltedCumulant P (-α * (1 - μ)) := by
    intro μ α
    rw [singleUserOohamaOmega, tiltedCumulant, tiltedSum]
    congr 2
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : P x = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte]
      have hp_pos : 0 < (P x).toReal := ENNReal.toReal_pos hx (PMF.apply_ne_top P x)
      have hexp : 1 - -α * (1 - μ) = 1 + α * (1 - μ) := by ring
      rw [singleUserOohamaTau, one_div, Real.logb_inv, mul_neg, neg_neg,
        mul_comm (α * (1 - μ)), Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two one_lt_two.ne' hp_pos,
        hexp, Real.rpow_add hp_pos, Real.rpow_one]
  have hobj_eq : ∀ (μ α : ℝ),
      singleUserOohamaObj P R₁ μ α =
        (-tiltedCumulant P (-α * (1 - μ)) + (-α * (1 - μ)) * R₁) / (2 - (-α * (1 - μ))) := by
    intro μ α
    rw [singleUserOohamaObj, homega_eq]
    ring_nf
  have hset_eq :
      {v : ℝ | ∃ (μ : ℝ) (α : ℝ), μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        v = singleUserOohamaObj P R₁ μ α} =
      {v : ℝ | ∃ (θ : ℝ), θ ∈ Set.Icc (-1 : ℝ) 0 ∧
        v = (-tiltedCumulant P θ + θ * R₁) / (2 - θ)} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨μ, α, hμ, hα, rfl⟩
      refine ⟨-α * (1 - μ), ⟨?_, ?_⟩, hobj_eq μ α⟩
      · nlinarith [hμ.1, hμ.2, hα.1, hα.2]
      · nlinarith [hμ.1, hμ.2, hα.1, hα.2]
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨0, -θ, ⟨le_rfl, zero_le_one⟩, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
      rw [hobj_eq]
      simp
  rw [singleUserOohamaExp, hset_eq]

/-- Proposition 7 (Eq. (19), `main.tex:577`):
for the single-user network ($|\mathcal{Y}| = 1$) and any rate $R_1 < H(X)$,
the strong converse exponent strictly improves upon Oohama's bound:
$$\hat F_{\mathrm{o}}(R_1 \mid P_X) < \hat F_{\mathrm{t}}(R_1 \mid P_X).$$ -/
theorem singleUserOohamaExp_lt_singleUserTightExp {X : Type*} [Fintype X]
    {R₁ : ℝ} (P : PMF X) (hR₁ : R₁ < jointEntropyBase2 P) :
    singleUserOohamaExp R₁ P < singleUserTightExp R₁ P := by
  classical
  rw [singleUserOohamaExp_eq_sup_tilted, singleUserTightExp_eq_sup_tilted]
  let g : ℝ → ℝ := fun θ ↦ (-tiltedCumulant P θ + θ * R₁) / (2 - θ)
  have hg_cont : ContinuousOn g (Set.Icc (-1 : ℝ) 0) :=
    ((continuous_tiltedCumulant P).neg.add (continuous_id.mul continuous_const)).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun θ hθ ↦ by linarith [hθ.2]
  have hIcc_ne : (Set.Icc (-1 : ℝ) 0).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨θ₁, hθ₁_mem, hθ₁_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hg_cont
  have hsup_fo :
      sSup {v : ℝ | ∃ (θ : ℝ), θ ∈ Set.Icc (-1 : ℝ) 0 ∧
        v = (-tiltedCumulant P θ + θ * R₁) / (2 - θ)} = g θ₁ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨g 0, 0, ⟨by norm_num, le_rfl⟩, rfl⟩ ?_
      rintro v ⟨θ, hθ, rfl⟩
      exact hθ₁_max hθ
    · refine le_csSup ⟨g θ₁, ?_⟩ ⟨θ₁, hθ₁_mem, rfl⟩
      rintro v ⟨θ, hθ, rfl⟩
      exact hθ₁_max hθ
  -- Show 0 < g θ₁ by taking θ₀ < 0 sufficiently close to 0 where s(θ₀)/θ₀ > H(X) - δ/2 > R₁
  let δ : ℝ := jointEntropyBase2 P - R₁
  have hδ_pos : 0 < δ := sub_pos.mpr hR₁
  have hslope : Tendsto (fun θ : ℝ ↦ tiltedCumulant P θ / θ)
      (nhdsWithin 0 {0}ᶜ) (nhds (jointEntropyBase2 P)) := by
    have h1 := (hasDerivAt_tiltedCumulant_zero P).tendsto_slope_zero
    refine h1.congr fun θ ↦ ?_
    simp [tiltedCumulant_zero, smul_eq_mul, div_eq_mul_inv, mul_comm]
  obtain ⟨r, hr_pos, hr_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope (δ / 2) (half_pos hδ_pos)
  let θ₀ : ℝ := -min (1 / 2) (r / 2)
  have hθ₀_neg : θ₀ < 0 := by
    dsimp only [θ₀]
    linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hr_pos)]
  have hθ₀_mem : θ₀ ∈ Set.Icc (-1 : ℝ) 0 := by
    refine ⟨?_, hθ₀_neg.le⟩
    dsimp only [θ₀]
    linarith [min_le_left (1 / 2 : ℝ) (r / 2)]
  have hθ₀_dist : dist θ₀ 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hθ₀_neg]
    dsimp only [θ₀]
    linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
  have hslope₀ : jointEntropyBase2 P - δ / 2 < tiltedCumulant P θ₀ / θ₀ := by
    have hd := hr_bound (Set.mem_compl_singleton_iff.mpr hθ₀_neg.ne) hθ₀_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith [hd.1]
  have hnum₀_pos : 0 < -tiltedCumulant P θ₀ + θ₀ * R₁ := by
    have hR₁_lt : R₁ < tiltedCumulant P θ₀ / θ₀ := by
      dsimp only [δ] at hslope₀
      linarith
    have hmul : θ₀ * (tiltedCumulant P θ₀ / θ₀) < θ₀ * R₁ :=
      mul_lt_mul_of_neg_left hR₁_lt hθ₀_neg
    rw [mul_div_cancel₀ _ hθ₀_neg.ne] at hmul
    linarith
  have hg₀_pos : 0 < g θ₀ := div_pos hnum₀_pos (by linarith [hθ₀_mem.2])
  have hg₁_pos : 0 < g θ₁ := lt_of_lt_of_le hg₀_pos (hθ₁_max hθ₀_mem)
  have hnum₁_pos : 0 < -tiltedCumulant P θ₁ + θ₁ * R₁ := by
    have h2θ₁ : 0 < 2 - θ₁ := by linarith [hθ₁_mem.2]
    exact (div_pos_iff_of_pos_right h2θ₁).mp hg₁_pos
  have hS_bdd :
      BddAbove {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} := by
    refine ⟨klDivBase2 P P + max (jointEntropyBase2 P - R₁) 0, ?_⟩
    rintro v ⟨θ, hθ, rfl⟩
    have h1θ : 0 < 1 - θ := by linarith
    have hid := klDivBase2_tiltedPMF_eq P P (fun _ h ↦ h) θ
    have hkl_nn := klDivBase2_nonneg P (tiltedPMF P θ) fun x hx ↦
      (tiltedPMF_ne_zero_iff P θ x).mpr hx
    rw [klDivBase2_self, mul_zero, zero_sub] at hid
    rw [div_le_iff₀ h1θ]
    rcases le_total (jointEntropyBase2 P) R₁ with hHR | hRH
    · rw [max_eq_right (sub_nonpos.mpr hHR), add_zero, klDivBase2_self, zero_mul]
      have hθ_prod : θ * R₁ ≤ θ * jointEntropyBase2 P :=
        mul_le_mul_of_nonpos_left hHR hθ
      linarith
    · rw [max_eq_left (sub_nonneg.mpr hRH), klDivBase2_self, zero_add]
      have hθ_prod : (-θ) * (jointEntropyBase2 P - R₁) ≤ (1 - θ) * (jointEntropyBase2 P - R₁) :=
        mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hRH)
      linarith
  rw [hsup_fo]
  calc
    g θ₁ = (-tiltedCumulant P θ₁ + θ₁ * R₁) / (2 - θ₁) := rfl
    _ < (-tiltedCumulant P θ₁ + θ₁ * R₁) / (1 - θ₁) :=
          div_lt_div_of_pos_left hnum₁_pos (by linarith [hθ₁_mem.2]) (by linarith)
    _ ≤ sSup {v : ℝ | ∃ (θ : ℝ), θ ≤ 0 ∧ v = (-tiltedCumulant P θ + θ * R₁) / (1 - θ)} :=
          le_csSup hS_bdd ⟨θ₁, hθ₁_mem.2, rfl⟩

/-- Non-uniform binary source $P_{\mathrm{bias}}(\mathrm{true}) = 3/4$,
$P_{\mathrm{bias}}(\mathrm{false}) = 1/4$ used to demonstrate non-attainment of the `max` in
Eq. (20) (`main.tex:587`) at $R_1 = 0$. -/
noncomputable def biasedBoolPMF : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)

/-- Counterexample to `max` attainment in Lemma 8 (Eq. (20), `main.tex:587`):
for the non-uniform full-support binary distribution `biasedBoolPMF` ($P(\mathrm{true}) = 3/4$,
$P(\mathrm{false}) = 1/4$) at rate $R_1 = 0$ (satisfying $0 \le R_1 < H(X)$), the supremum
$\hat F_{\mathrm{t}}(0 \mid P_X) = -\log_2(3/4)$ is approached as $\theta \to -\infty$ and is
strictly larger than $\frac{-s(\theta) + \theta R_1}{1 - \theta}$ for every finite
$\theta \le 0$. -/
theorem lemma8_max_not_attained_counterexample :
    0 ≤ (0 : ℝ) ∧
    (0 : ℝ) < jointEntropyBase2 biasedBoolPMF ∧
    singleUserTightExp 0 biasedBoolPMF = -Real.logb 2 (3 / 4) ∧
    ∀ θ : ℝ, θ ≤ 0 →
      (-tiltedCumulant biasedBoolPMF θ + θ * 0) / (1 - θ) <
        singleUserTightExp 0 biasedBoolPMF := by
  have htrue_toReal : (biasedBoolPMF true).toReal = 3 / 4 := by
    dsimp only [biasedBoolPMF]
    rw [PMF.ofFintype_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ENNReal.toReal_ofReal (by norm_num)]
  have hfalse_toReal : (biasedBoolPMF false).toReal = 1 / 4 := by
    dsimp only [biasedBoolPMF]
    rw [PMF.ofFintype_apply, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true,
      ENNReal.toReal_ofReal (by norm_num)]
  have htrue_ne : biasedBoolPMF true ≠ 0 := fun h ↦ by
    have : (biasedBoolPMF true).toReal = 0 := by simp [h]
    linarith
  have hfalse_ne : biasedBoolPMF false ≠ 0 := fun h ↦ by
    have : (biasedBoolPMF false).toReal = 0 := by simp [h]
    linarith
  have hH_pos : 0 < jointEntropyBase2 biasedBoolPMF := by
    rw [jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
      pmfShannonEntropyReal_def, Fintype.sum_bool, htrue_toReal, hfalse_toReal]
    have hlog34 : Real.log (3 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlog14 : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have h1 : 0 < Real.negMulLog (3 / 4 : ℝ) := by
      rw [Real.negMulLog]; nlinarith
    have h2 : 0 < Real.negMulLog (1 / 4 : ℝ) := by
      rw [Real.negMulLog]; nlinarith
    exact div_pos (add_pos h1 h2) (Real.log_pos one_lt_two)
  have hExp_eq : singleUserTightExp 0 biasedBoolPMF = -Real.logb 2 (3 / 4) := by
    rw [singleUserTightExp_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨PMF.pure true, fun x hx ↦ ?_, ?_⟩
      · rintro v ⟨Q, hQ, rfl⟩
        exact add_nonneg (klDivBase2_nonneg Q biasedBoolPMF hQ) (le_max_right _ _)
      · by_cases hx1 : x = true
        · rwa [hx1]
        · exact absurd (by simp [PMF.pure_apply, hx1]) hx
      · rw [jointEntropyBase2_pure, sub_zero, max_self, add_zero, klDivBase2_eq_sum,
          Fintype.sum_bool, htrue_toReal]
        simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, one_div]
        rw [← Real.logb_inv]
        norm_num
    · refine le_csInf ⟨-Real.logb 2 (3 / 4), PMF.pure true, fun x hx ↦ ?_, ?_⟩ ?_
      · by_cases hx1 : x = true
        · rwa [hx1]
        · exact absurd (by simp [PMF.pure_apply, hx1]) hx
      · rw [jointEntropyBase2_pure, sub_zero, max_self, add_zero, klDivBase2_eq_sum,
          Fintype.sum_bool, htrue_toReal]
        simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, one_mul, one_div]
        rw [← Real.logb_inv]
        norm_num
      · rintro v ⟨Q, _, rfl⟩
        have hsum_eq : klDivBase2 Q biasedBoolPMF + jointEntropyBase2 Q =
            ∑ x : Bool, (Q x).toReal * (-Real.logb 2 (biasedBoolPMF x).toReal) := by
          rw [klDivBase2_eq_sum, jointEntropyBase2_def, pmfEntropyBase_def, Nat.cast_ofNat,
            ← pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Finset.sum_div,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := Q x)) with hq0 | hq_pos
          · simp [← hq0]
          · have hp_pos : 0 < (biasedBoolPMF x).toReal := by
              cases x <;> [rw [hfalse_toReal]; rw [htrue_toReal]] <;> norm_num
            rw [Real.logb_div hq_pos.ne' hp_pos.ne', Real.negMulLog, Real.logb]
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
            field_simp [hlog2]
            ring
        have hle_pt : ∀ x : Bool, -Real.logb 2 (3 / 4) ≤ -Real.logb 2 (biasedBoolPMF x).toReal :=
          fun x ↦ by
            cases x
            · rw [hfalse_toReal, neg_le_neg_iff]
              exact (Real.logb_le_logb one_lt_two (by norm_num) (by norm_num)).mpr (by norm_num)
            · rw [htrue_toReal]
        have hsum_ge : -Real.logb 2 (3 / 4) ≤
            ∑ x : Bool, (Q x).toReal * (-Real.logb 2 (biasedBoolPMF x).toReal) := by
          calc
            -Real.logb 2 (3 / 4) = ∑ x : Bool, (Q x).toReal * (-Real.logb 2 (3 / 4)) := by
                rw [← Finset.sum_mul, pmf_sum_toReal_eq_one, one_mul]
            _ ≤ ∑ x : Bool, (Q x).toReal * (-Real.logb 2 (biasedBoolPMF x).toReal) :=
                Finset.sum_le_sum fun x _ ↦
                  mul_le_mul_of_nonneg_left (hle_pt x) ENNReal.toReal_nonneg
        have hmax_ge : jointEntropyBase2 Q ≤ max (jointEntropyBase2 Q - 0) 0 := by
          rw [sub_zero]; exact le_max_left _ _
        linarith [hsum_eq, hsum_ge, hmax_ge]
  refine ⟨le_rfl, hH_pos, hExp_eq, fun θ hθ ↦ ?_⟩
  rw [hExp_eq]
  have h1θ : 0 < 1 - θ := by linarith
  have hsum_gt : (3 / 4 : ℝ) ^ (1 - θ) < tiltedSum biasedBoolPMF θ := by
    rw [tiltedSum, Fintype.sum_bool, ite_eq_right_iff.mpr fun h ↦ absurd h htrue_ne,
      ite_eq_right_iff.mpr fun h ↦ absurd h hfalse_ne, htrue_toReal, hfalse_toReal]
    have hpos : 0 < (1 / 4 : ℝ) ^ (1 - θ) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hlog_gt : (1 - θ) * Real.logb 2 (3 / 4) < tiltedCumulant biasedBoolPMF θ := by
    rw [tiltedCumulant, ← Real.logb_rpow_eq_mul_logb_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    exact (Real.logb_lt_logb_iff one_lt_two (Real.rpow_pos_of_pos (by norm_num) _)
      (tiltedSum_pos biasedBoolPMF θ)).mpr hsum_gt
  rw [mul_zero, add_zero, div_lt_iff₀ h1θ]
  linarith

end SingleUserTightness

end Papers.arxiv_2209_10275
