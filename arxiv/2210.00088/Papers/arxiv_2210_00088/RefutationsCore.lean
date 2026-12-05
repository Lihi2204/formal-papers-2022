module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mamadou Lamine Diop, William Kengne,
   "Statistical learning for $\psi$-weakly dependent processes", arXiv:2210.00088,
   https://arxiv.org/abs/2210.00088. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00088.BernoulliWeakDependence
public import Papers.arxiv_2210_00088.LearningRiskBounds
public import Papers.arxiv_2210_00088.TwoPointClipRamp

import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.InfinitePi

/-!
# Refutations of Irreparably False Claims in Sections 2--3.1

Public, `sorry`-free disproofs under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the irreparably false compiled claims in Sections 2--3.1 of Diop and Kengne,
"Statistical learning for $\psi$-weakly dependent processes" (`arXiv:2210.00088`, CC BY 4.0),
retaining all Section 1--2 standing assumptions and local hypotheses:

- `L297_covering_not_finite_of_A1`: Section 2 (`L297`) covering-number finiteness under `(A1)`
  alone without pre-compactness of $\mathcal{X}$.
- `exampl_loss_sq_claimed_Kl_false`: Section 2 (`\label{exampl_loss}`, `L301--305`) claimed
  Lipschitz constant $\mathcal{K}_\ell = 2 \sup_{y \in \mathcal{Y}} \|y\|_{\mathcal{Y}}$ for
  squared loss (repaired to $4 B_Y$ in `exampl_loss_sq_satA2_repaired`).
- `rmk1_variance_bound_false`: Remark 1 (`\label{rmk1}`, `L412--418`) variance bound missing
  $\mathcal{K}_{\mathcal{H}}, \mathcal{K}_\ell$.
- `prop1_false`: Proposition 1 (`\label{prop1}`, `L372--387`) exponential inequality.
- `th1_false`: Theorem 1 (`\label{th1}`, `L395--406`) uniform deviation bound.
- `rem_R_hat_R_false`: Remark 1 (`\label{rem_R_hat_R}`, `L420--429`) explicit uniform bound.
- `th2_false`: Theorem 2 (`\label{th2}`, `L468--480`) asymptotic
  polynomial-decay inequality, falsified even on a fixed i.i.d. Bernoulli process for all
  `ν ∈ (0, 1]` and `C₃ > 0`.

## Source correspondence

Corresponds to `Stat_learn_weak_dep_v28_bis.tex`:
- Section 2 (`L297`, `\label{exampl_loss}` `L301--305`).
- Section 3.1 (`\label{prop1}`,
  `\label{th2}` / `\label{prob_R_R_n_asymp}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2210_00088

section SharedTwoPointWitnessHelpers

private def dyadicClipH (m : ℕ) (δ : ℝ) : Set (↥unitIntervalEuc →ᵇ ℝ) :=
  {clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m), constEucBCF (1 / 2)}

private lemma dyadicClip_mem_Icc (m : ℕ) {δ : ℝ} :
    ∀ h ∈ dyadicClipH m δ, ∀ x : ↥unitIntervalEuc, h x ∈ Set.Icc (0 : ℝ) 1 := by
  rintro h (rfl | hh) x
  · rw [clipRampEucBCF_apply]
    exact clipRamp_mem_Icc _ (x.1 0)
  · rw [Set.mem_singleton_iff] at hh; subst hh; simp; norm_num

private lemma dyadicClip_H_nontrivial (m : ℕ) (δ : ℝ) : (dyadicClipH m δ).Nontrivial := by
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m)
  let h₂ := constEucBCF (1 / 2)
  refine ⟨h₁, Or.inl rfl, h₂, Or.inr rfl, fun heq ↦ ?_⟩
  let x₀ : ↥unitIntervalEuc := ⟨0, mem_unitIntervalEuc_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  have h0 := congrArg (fun f : ↥unitIntervalEuc →ᵇ ℝ ↦ f x₀) heq
  simp only [h₁, h₂, x₀, clipRampEucBCF_apply, constEucBCF_apply, PiLp.zero_apply,
    clipRamp_zero] at h0
  norm_num at h0

private lemma dyadicClip_standing (p : ℝ≥0) (hp : p ≤ 1) {m : ℕ} (hm : 1 ≤ m)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2)
    (hX : ∀ t ω, (dyadicWindowProcessEuc m δ 1 t ω).1 ∈ unitIntervalEuc) :
    let P := twoSidedBernoulliMeasure p hp
    let Z := dyadicWindowProcessEuc m δ 1
    let 𝒳 := unitIntervalEuc
    let 𝒴 : Set ℝ := Set.Icc 0 1
    let H := dyadicClipH m δ
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
    let εwd : ℕ → ℝ := fun r ↦ if r < m then 2 * δ ^ 2 * (2 : ℝ)⁻¹ ^ r else 0
    IsProbabilityMeasure P ∧
      IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H (1 / (δ * (2 : ℝ)⁻¹ ^ m)) ∧
      AssumptionA2 𝒳 𝒴 H ℓ 1 1 ∧
      AssumptionA3 Z P PsiChoice.kappa εwd (4 * δ ^ 2) 2 1 ∧
      AssumptionA4 1 𝒳 H (1 / 2) ∧
      (∃ hH, IsTargetHypothesis Z P ℓ H hX hH) ∧
      (∀ n, ∃ hHat, IsEmpiricalTarget Z ℓ n H hX hHat) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧
      lossSupBound 𝒳 𝒴 H ℓ = 1 ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) := by
  intro P Z 𝒳 𝒴 H ℓ εwd
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m)
  let h₂ := constEucBCF (1 / 2)
  have hτ : 0 < δ * (2 : ℝ)⁻¹ ^ m := by positivity
  have hτ1 : δ * (2 : ℝ)⁻¹ ^ m ≤ 1 := by
    have hm1 : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ 1 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm
    nlinarith
  have hHY := dyadicClip_mem_Icc m (δ := δ)
  let hH : ↥𝒳 →ᵇ ℝ :=
    if populationRisk Z P ℓ h₁ hX ≤ populationRisk Z P ℓ h₂ hX then h₁ else h₂
  have hTarget : IsTargetHypothesis Z P ℓ H hX hH := by
    rw [isTargetHypothesis_iff]
    refine ⟨by dsimp [hH]; split_ifs <;> simp [H, dyadicClipH, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hH]; split_ifs with hle
      · exact le_rfl
      · exact le_of_not_ge hle
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hH]; split_ifs with hle
      · exact hle
      · exact le_rfl
  let hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ := fun n ω ↦
    if empiricalRisk Z ℓ n h₁ hX ω ≤ empiricalRisk Z ℓ n h₂ hX ω then h₁ else h₂
  have hEmp : ∀ n, IsEmpiricalTarget Z ℓ n H hX (hHat n) := fun n ↦ by
    rw [isEmpiricalTarget_iff]
    intro ω
    refine ⟨by dsimp [hHat]; split_ifs <;> simp [H, dyadicClipH, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hHat]; split_ifs with hle
      · exact le_rfl
      · exact le_of_not_ge hle
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hHat]; split_ifs with hle
      · exact hle
      · exact le_rfl
  let x₀ : ↥𝒳 := ⟨0, mem_unitIntervalEuc_iff.mpr ⟨le_rfl, zero_le_one⟩⟩
  let x₁ : ↥𝒳 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)),
    mem_unitIntervalEuc_iff.mpr ⟨zero_le_one, le_rfl⟩⟩
  have hx₀ : h₁ x₀ = 0 := by
    simp only [h₁, x₀, clipRampEucBCF_apply, PiLp.zero_apply, clipRamp_zero]
  have hx₁ : h₁ x₁ = 1 := by
    rw [show h₁ = clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m) from rfl, clipRampEucBCF_apply]
    simp only [x₁]
    exact clipRamp_eq_one_of_le hτ hτ1
  have h₂_eq : h₂ = BoundedContinuousFunction.const ↥𝒳 (1 / 2) := by
    ext x
    rw [show h₂ = constEucBCF (1 / 2) from rfl, constEucBCF_apply,
      BoundedContinuousFunction.const_apply]
  have hL : lossSupLip 𝒳 𝒴 H ℓ = 1 := by
    rw [show H = {h₁, BoundedContinuousFunction.const ↥𝒳 (1 / 2)} by
      dsimp only [H, dyadicClipH]
      exact congrArg (fun f ↦ ({h₁, f} : Set (↥𝒳 →ᵇ ℝ))) h₂_eq]
    exact lossSupLip_twoPoint_generic h₁ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
      (fun x ↦ by
        rw [show h₁ = clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ m) from rfl, clipRampEucBCF_apply]
        exact clipRamp_mem_Icc _ (x.1 0))
      ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩
  refine ⟨inferInstance, isCompact_unitIntervalEuc, nontrivial_unitIntervalEuc,
    dyadicClip_H_nontrivial m δ, fun _ _ ↦ by simp [Z, 𝒴],
    assumptionA1_twoPointEuc hτ (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1),
    assumptionA2_abs_twoPoint H hHY,
    assumptionA3_dyadicWindowProcessEuc p hp m hδ.le 1,
    assumptionA4_twoPointEuc hτ (1 / 2), ⟨hH, hTarget⟩, fun n ↦ ⟨hHat n, hEmp n⟩, hL,
    lossSupBound_twoPoint h₁ h₂ hHY ⟨x₀, hx₀⟩,
    fun r _ ↦ ne_top_of_le_ne_top (by norm_num) (coveringNumber_twoPoint_le_two r h₁ h₂)⟩

private lemma dyadicWindowProcessEuc_event_sub (p : ℝ≥0) (hp : p ≤ 1) {n : ℕ} (hn : 1 ≤ n)
    (hnp : (n : ℝ) * (p : ℝ) ≤ 1 / 10) {δ : ℝ} (hδ : 0 < δ)
    (hX : ∀ t ω, (dyadicWindowProcessEuc n δ 1 t ω).1 ∈ unitIntervalEuc) :
    let P := twoSidedBernoulliMeasure p hp
    let Z := dyadicWindowProcessEuc n δ 1
    let H := dyadicClipH n δ
    let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n)
    let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
    (p : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) < populationRisk Z P ℓ h₁ hX - empiricalRisk Z ℓ n h₁ hX ω} ∧
      (p : ℝ) ≤ P.real {ω | ∃ h ∈ H,
        (1 / 2 : ℝ) < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω} := by
  intro P Z H h₁ ℓ
  let E₁ : Set (ℤ → Bool) := {ω | ∀ j ∈ ({1} : Finset ℤ), ω j = true}
  have hP_E : P.real E₁ = (p : ℝ) := by
    rw [show P = twoSidedBernoulliMeasure p hp from rfl, twoSidedBernoulliMeasure_real_forall_true,
      Finset.card_singleton, pow_one]
  have hpop : (9 / 10 : ℝ) ≤ populationRisk Z P ℓ h₁ hX := by
    rw [populationRisk_dyadicWindowProcessEuc_clipRamp p hp hn hδ hX]
    linarith [one_sub_mul_le_one_sub_pow p.coe_nonneg (NNReal.coe_le_one.mpr hp) n]
  have hsub₁ : E₁ ⊆ {ω | (1 / 2 : ℝ) <
      populationRisk Z P ℓ h₁ hX - empiricalRisk Z ℓ n h₁ hX ω} := by
    intro ω hω
    have hω1 : ω 1 = true := hω 1 (Finset.mem_singleton_self 1)
    have hemp : empiricalRisk Z ℓ n h₁ hX ω = 0 := by
      rw [empiricalRisk_apply]
      have hzero : ∀ i : Fin n, ℓ (h₁ ⟨(Z (i.val + 1 : ℤ) ω).1, hX _ ω⟩)
          (Z (i.val + 1 : ℤ) ω).2 = 0 := fun i ↦ by
        simp only [ℓ, h₁, clipRampEucBCF_apply, Z, dyadicWindowProcessEuc_apply_fst_zero,
          dyadicWindowProcessEuc_apply_snd]
        rw [clipRamp_dyadicWindowSum_eq_one_of_one hδ hω1 i.isLt]
        norm_num
      simp [hzero]
    change (1 / 2 : ℝ) < populationRisk Z P ℓ h₁ hX - empiricalRisk Z ℓ n h₁ hX ω
    rw [hemp, sub_zero]
    linarith
  have hsub₂ : {ω | (1 / 2 : ℝ) < populationRisk Z P ℓ h₁ hX - empiricalRisk Z ℓ n h₁ hX ω} ⊆
      {ω | ∃ h ∈ H, (1 / 2 : ℝ) < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω} :=
    fun ω hω ↦ ⟨h₁, Or.inl rfl, hω⟩
  have hm₁ : (p : ℝ) ≤
      P.real {ω | (1 / 2 : ℝ) < populationRisk Z P ℓ h₁ hX - empiricalRisk Z ℓ n h₁ hX ω} := by
    rw [← hP_E]
    exact measureReal_mono hsub₁ (measure_ne_top P _)
  exact ⟨hm₁, hm₁.trans (measureReal_mono hsub₂ (measure_ne_top P _))⟩

private lemma exp_neg_mul_le_of_base {a : ℝ} (ha0 : 0 < a) (k : ℕ) (n : ℕ)
    (hle : a ≤ (2 : ℝ) ^ k) :
    Real.exp (-((k : ℝ) * (n : ℝ))) ≤ (a ^ n)⁻¹ := by
  have hexp2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hak : a ≤ Real.exp (k : ℝ) := by
    calc a ≤ (2 : ℝ) ^ k := hle
      _ ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) hexp2 k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  have han : a ^ n ≤ Real.exp ((k : ℝ) * (n : ℝ)) := by
    calc a ^ n ≤ (Real.exp (k : ℝ)) ^ n := pow_le_pow_left₀ ha0.le hak n
      _ = Real.exp ((n : ℝ) * (k : ℝ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) * (n : ℝ)) := by ring_nf
  rw [Real.exp_neg]
  exact inv_anti₀ (pow_pos ha0 n) han

end SharedTwoPointWitnessHelpers

section L297Refutation

private def bumpFun (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  max 0 (1 - |x 0 - 3 * (k : ℝ)|)

private lemma continuous_bumpFun (k : ℕ) : Continuous (bumpFun k) := by
  unfold bumpFun
  exact continuous_const.max (continuous_const.sub
    (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).sub continuous_const)))

private lemma bumpFun_mem_Icc (k : ℕ) (x : EuclideanSpace ℝ (Fin 1)) :
    bumpFun k x ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
  linarith [abs_nonneg (x 0 - 3 * (k : ℝ))]

private lemma abs_max_sub_max_zero (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
    linarith [le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_sub_comm, abs_of_nonneg hb]
    linarith [le_abs_self (b - a)]
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private def bumpEucBCF (k : ℕ) : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1))) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ bumpFun k x.1)
    ((continuous_bumpFun k).comp continuous_subtype_val) 1
    (fun x ↦ by
      have hm := bumpFun_mem_Icc k x.1
      rw [Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2)

private lemma bumpEucBCF_apply (k : ℕ) (x : ↥(Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) :
    bumpEucBCF k x = bumpFun k x.1 := rfl

private lemma lipschitzWith_bumpEucBCF (k : ℕ) : LipschitzWith 1 (bumpEucBCF k) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, bumpEucBCF_apply, bumpEucBCF_apply, bumpFun, bumpFun]
  have h1 : |max 0 (1 - |x.1 0 - 3 * (k : ℝ)|) - max 0 (1 - |y.1 0 - 3 * (k : ℝ)|)| ≤
      |x.1 0 - y.1 0| := by
    calc |max 0 (1 - |x.1 0 - 3 * (k : ℝ)|) - max 0 (1 - |y.1 0 - 3 * (k : ℝ)|)|
        ≤ |(1 - |x.1 0 - 3 * (k : ℝ)|) - (1 - |y.1 0 - 3 * (k : ℝ)|)| :=
          abs_max_sub_max_zero _ _
      _ = |(|y.1 0 - 3 * (k : ℝ)| - |x.1 0 - 3 * (k : ℝ)|)| := by ring_nf
      _ ≤ |(y.1 0 - 3 * (k : ℝ)) - (x.1 0 - 3 * (k : ℝ))| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x.1 0 - y.1 0| := by rw [abs_sub_comm]; ring_nf
  refine h1.trans_eq ?_
  rw [Subtype.dist_eq, dist_eq_norm, EuclideanSpace.norm_eq]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, PiLp.sub_apply,
    Finset.sum_singleton, Real.norm_eq_abs, sq_abs]
  exact (Real.sqrt_sq_eq_abs (x.1 0 - y.1 0)).symm

private lemma bumpFun_eq_zero_of_abs_ge {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)}
    (h : 1 ≤ |x 0 - 3 * (k : ℝ)|) : bumpFun k x = 0 := by
  rw [bumpFun, max_eq_left]
  linarith

private lemma bumpFun_at_three_mul (k : ℕ) :
    bumpFun k (WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 * (k : ℝ))) = 1 := by
  simp [bumpFun]

/-- Refutation of Section 2 (`L297`): `(A1)` on a separable Banach domain $\mathcal{X}$ does not
imply finiteness of $\mathcal{N}(\mathcal{H}, \epsilon)$ without pre-compactness of
$\mathcal{X}$. Exhibited with `(A1)`, `(A2)`, `(A3)`, `IsTargetHypothesis`,
`∀ n, IsEmpiricalTarget`, `lossSupLip = 1`, `lossSupBound = 1`, and
`Metric.coveringNumber (1 / 3) H = ⊤`. -/
theorem L297_covering_not_finite_of_A1 :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳)
      (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H 1 ∧
      AssumptionA2 𝒳 𝒴 H ℓ 1 1 ∧
      AssumptionA3 Z P PsiChoice.kappa εwd 1 2 1 ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧
      (∀ n, IsEmpiricalTarget Z ℓ n H hX (hHat n)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧
      lossSupBound 𝒳 𝒴 H ℓ = 1 ∧
      Metric.coveringNumber (1 / 3 : ℝ≥0) H = ⊤ ∧
      ¬ (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) := by
  let p : ℝ≥0 := 1 / 2
  have hp : p ≤ 1 := by norm_num [p]
  let P : Measure (ℤ → Bool) := twoSidedBernoulliMeasure p hp
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
  let 𝒴 : Set ℝ := Set.Icc 0 1
  let H : Set (↥𝒳 →ᵇ ℝ) := Set.range fun k : ℕ ↦ bumpEucBCF (k + 1)
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
  let Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ := dyadicWindowProcessEuc 1 (1 / 2) 0
  let εwd : ℕ → ℝ := fun r ↦ if r < 1 then 2 * (1 / 2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ r else 0
  have hX : ∀ t ω, (Z t ω).1 ∈ 𝒳 := fun _ _ ↦ Set.mem_univ _
  have hY : ∀ t ω, (Z t ω).2 ∈ 𝒴 := fun _ _ ↦ by simp [Z, 𝒴]
  have hHY : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴 := by
    rintro _ ⟨k, rfl⟩ x
    exact bumpFun_mem_Icc (k + 1) x.1
  have hA1 : AssumptionA1 𝒳 𝒴 H 1 := by
    rw [assumptionA1_iff]
    refine ⟨one_pos, hHY, ?_, ⟨1, ?_⟩⟩
    · rintro _ ⟨k, rfl⟩; simpa using lipschitzWith_bumpEucBCF (k + 1)
    · rintro _ ⟨k, rfl⟩
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x
      have hm := bumpFun_mem_Icc (k + 1) x.1
      rw [bumpEucBCF_apply, Real.norm_eq_abs, abs_of_nonneg hm.1]
      exact hm.2
  have hA2 : AssumptionA2 𝒳 𝒴 H ℓ 1 1 := assumptionA2_abs_twoPoint H hHY
  have hA3 : AssumptionA3 Z P PsiChoice.kappa εwd 1 2 1 := by
    have h := assumptionA3_dyadicWindowProcessEuc p hp 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) 0
    simpa only [show (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 by norm_num] using h
  have hzero_on_Z : ∀ h ∈ H, ∀ t ω, h ⟨(Z t ω).1, hX t ω⟩ = 0 := by
    rintro _ ⟨k, rfl⟩ t ω
    rw [bumpEucBCF_apply]
    refine bumpFun_eq_zero_of_abs_ge ?_
    have hZ0 : (Z t ω).1 0 = dyadicWindowSum 1 (1 / 2) ω t :=
      dyadicWindowProcessEuc_apply_fst_zero 1 (1 / 2) 0 t ω
    have h0 : 0 ≤ (Z t ω).1 0 := hZ0 ▸ dyadicWindowSum_nonneg 1 (by norm_num) ω t
    have h1 : (Z t ω).1 0 ≤ 1 / 2 := hZ0 ▸ dyadicWindowSum_le 1 (by norm_num) ω t
    have hk : (3 : ℝ) ≤ 3 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hpop0 : ∀ h ∈ H, populationRisk Z P ℓ h hX = 0 := fun h hh ↦ by
    rw [populationRisk_def]
    simp_rw [hzero_on_Z h hh 0]
    simp [ℓ, Z]
  have hemp0 : ∀ n ω, ∀ h ∈ H, empiricalRisk Z ℓ n h hX ω = 0 := fun n ω h hh ↦ by
    rw [empiricalRisk_apply]
    have ht : ∀ i : Fin n,
        ℓ (h ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩) (Z (i.val + 1 : ℤ) ω).2 = 0 :=
      fun i ↦ by
        rw [hzero_on_Z h hh (i.val + 1 : ℤ) ω]
        simp [ℓ, Z]
    simp [ht]
  have hTarget : IsTargetHypothesis Z P ℓ H hX (bumpEucBCF 1) := by
    rw [isTargetHypothesis_iff]
    exact ⟨⟨0, rfl⟩, fun h hh ↦ by rw [hpop0 _ ⟨0, rfl⟩, hpop0 h hh]⟩
  have hEmp : ∀ n, IsEmpiricalTarget Z ℓ n H hX (fun _ ↦ bumpEucBCF 1) := fun n ↦ by
    rw [isEmpiricalTarget_iff]
    intro ω
    exact ⟨⟨0, rfl⟩, fun h hh ↦ by rw [hemp0 n ω _ ⟨0, rfl⟩, hemp0 n ω h hh]⟩
  let xw : ↥𝒳 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 : ℝ)), Set.mem_univ _⟩
  have hxw : bumpEucBCF 1 xw = 1 := by
    rw [bumpEucBCF_apply]
    have hx3 : xw.1 = WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 * ((1 : ℕ) : ℝ)) := by
      ext i; simp [xw]
    rw [hx3]
    exact bumpFun_at_three_mul 1
  have hxb2 : bumpEucBCF 2 xw = 0 := by
    rw [bumpEucBCF_apply]
    refine bumpFun_eq_zero_of_abs_ge ?_
    have hxw0 : xw.1 0 = 3 := by simp [xw]
    rw [hxw0]; norm_num
  have hH_ne : H.Nontrivial := by
    refine ⟨bumpEucBCF 1, ⟨0, rfl⟩, bumpEucBCF 2, ⟨1, rfl⟩, fun heq ↦ ?_⟩
    have hpt := congrArg (fun f : ↥𝒳 →ᵇ ℝ ↦ f xw) heq
    linarith
  have hnm12 : ‖bumpEucBCF 1 - bumpEucBCF 2‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x
      rw [sub_apply, Real.norm_eq_abs]
      exact (abs_sub_le_of_le_of_le (hHY _ ⟨0, rfl⟩ x).1 (hHY _ ⟨0, rfl⟩ x).2
        (hHY _ ⟨1, rfl⟩ x).1 (hHY _ ⟨1, rfl⟩ x).2).trans_eq (by ring)
    · have hle := (bumpEucBCF 1 - bumpEucBCF 2).norm_coe_le_norm xw
      simpa [hxw, hxb2] using hle
  have hne12 : bumpEucBCF 1 ≠ bumpEucBCF 2 := fun heq ↦ by
    have := congrArg (fun f : ↥𝒳 →ᵇ ℝ ↦ f xw) heq
    linarith
  have hLip : lossSupLip 𝒳 𝒴 H ℓ = 1 := by
    rw [lossSupLip_def]
    refine le_antisymm (csSup_le ?_ ?_) (le_csSup ?_ ?_)
    · exact ⟨1, bumpEucBCF 1, ⟨0, rfl⟩, bumpEucBCF 2, ⟨1, rfl⟩, hne12, xw, 0,
        ⟨le_rfl, zero_le_one⟩, by simp [ℓ, hxw, hxb2, hnm12]⟩
    · rintro r ⟨h₁, hh₁, h₂, hh₂, h12, x, y, _, rfl⟩
      have hpos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
      rw [div_le_one hpos]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        simpa [ℓ, Real.norm_eq_abs] using (h₁ - h₂).norm_coe_le_norm x)
    · refine ⟨1, ?_⟩
      rintro r ⟨h₁, hh₁, h₂, hh₂, h12, x, y, _, rfl⟩
      have hpos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
      rw [div_le_one hpos]
      exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
        simpa [ℓ, Real.norm_eq_abs] using (h₁ - h₂).norm_coe_le_norm x)
    · exact ⟨bumpEucBCF 1, ⟨0, rfl⟩, bumpEucBCF 2, ⟨1, rfl⟩, hne12, xw, 0,
        ⟨le_rfl, zero_le_one⟩, by simp [ℓ, hxw, hxb2, hnm12]⟩
  have hBnd : lossSupBound 𝒳 𝒴 H ℓ = 1 := by
    rw [lossSupBound_def]
    refine le_antisymm (csSup_le ?_ ?_) (le_csSup ?_ ?_)
    · exact ⟨1, bumpEucBCF 1, ⟨0, rfl⟩, xw, 0, ⟨le_rfl, zero_le_one⟩, by simp [ℓ, hxw]⟩
    · rintro r ⟨h, hh, x, y, hy, rfl⟩
      rw [abs_abs]
      exact (abs_sub_le_of_le_of_le (hHY h hh x).1 (hHY h hh x).2 hy.1 hy.2).trans_eq (by ring)
    · refine ⟨1, ?_⟩
      rintro r ⟨h, hh, x, y, hy, rfl⟩
      rw [abs_abs]
      exact (abs_sub_le_of_le_of_le (hHY h hh x).1 (hHY h hh x).2 hy.1 hy.2).trans_eq (by ring)
    · exact ⟨bumpEucBCF 1, ⟨0, rfl⟩, xw, 0, ⟨le_rfl, zero_le_one⟩, by simp [ℓ, hxw]⟩
  have hCovTop : Metric.coveringNumber (1 / 3 : ℝ≥0) H = ⊤ := by
    by_contra htop
    obtain ⟨C, _, hC_fin, hC_cov, _⟩ := Metric.exists_set_encard_eq_coveringNumber htop
    have hC_finite : Finite C := hC_fin.to_subtype
    have hpick : ∀ k : ℕ, ∃ c : C, edist (bumpEucBCF (k + 1)) c.1 ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) := by
      intro k
      obtain ⟨c, hc, hdist⟩ := hC_cov ⟨k, rfl⟩
      exact ⟨⟨c, hc⟩, hdist⟩
    let f : ℕ → C := fun k ↦ Classical.choose (hpick k)
    obtain ⟨a, b, hab, hfab⟩ := @Finite.exists_ne_map_eq_of_infinite ℕ C inferInstance hC_finite f
    have ha : edist (bumpEucBCF (a + 1)) (f a).1 ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
      Classical.choose_spec (hpick a)
    have hb : edist (bumpEucBCF (b + 1)) (f b).1 ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
      Classical.choose_spec (hpick b)
    rw [hfab] at ha
    have hed : edist (bumpEucBCF (a + 1)) (bumpEucBCF (b + 1)) ≤
        ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by
      calc edist (bumpEucBCF (a + 1)) (bumpEucBCF (b + 1))
          ≤ edist (bumpEucBCF (a + 1)) (f b).1 + edist (f b).1 (bumpEucBCF (b + 1)) :=
            edist_triangle _ _ _
        _ ≤ ((1 / 3 : ℝ≥0) : ℝ≥0∞) + ((1 / 3 : ℝ≥0) : ℝ≥0∞) :=
            add_le_add ha ((edist_comm (f b).1 (bumpEucBCF (b + 1))).trans_le hb)
        _ = ((2 / 3 : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_add]; congr 1; norm_num
    have hdist : dist (bumpEucBCF (a + 1)) (bumpEucBCF (b + 1)) ≤ 2 / 3 := by
      rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal] at hed
      exact hed.trans_eq (by push_cast; norm_num)
    let xₐ : ↥𝒳 := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 3 * ((a + 1 : ℕ) : ℝ)), Set.mem_univ _⟩
    have hfa : bumpEucBCF (a + 1) xₐ = 1 := by
      rw [bumpEucBCF_apply]
      simpa [xₐ] using bumpFun_at_three_mul (a + 1)
    have hfb : bumpEucBCF (b + 1) xₐ = 0 := by
      rw [bumpEucBCF_apply]
      refine bumpFun_eq_zero_of_abs_ge ?_
      have hge1 : (1 : ℝ) ≤ |((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)| := by
        push_cast
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]
          linarith
        · have : (b : ℝ) + 1 ≤ a := by exact_mod_cast hgt
          rw [abs_of_pos (by linarith)]
          linarith
      calc (1 : ℝ) ≤ 3 * 1 := by norm_num
        _ ≤ 3 * |((a + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)| := by linarith
        _ = |xₐ.1 0 - 3 * ((b + 1 : ℕ) : ℝ)| := by
            simp only [xₐ]; rw [← mul_sub, abs_mul]; norm_num
    have hpt : 1 ≤ dist (bumpEucBCF (a + 1)) (bumpEucBCF (b + 1)) := by
      have hle := (bumpEucBCF (a + 1) - bumpEucBCF (b + 1)).norm_coe_le_norm xₐ
      rw [← dist_eq_norm] at hle
      simpa [hfa, hfb] using hle
    linarith
  exact ⟨P, 𝒳, 𝒴, H, ℓ, Z, εwd, hX, bumpEucBCF 1, fun _ _ ↦ bumpEucBCF 1,
    inferInstance, hH_ne, hY, hA1, hA2, hA3, hTarget, hEmp, hLip, hBnd, hCovTop,
    fun h ↦ h (1 / 3) (by norm_num) hCovTop⟩

end L297Refutation

section ExampleLossSqRefutation

/-- Refutation of Section 2 (`\label{exampl_loss}`, `L301--305`): for the squared loss
`ℓ(y₁, y₂) = ‖y₁ - y₂‖ ^ 2` on a bounded output set $\mathcal{Y}$, the claimed Lipschitz
constant `Kl = 2 * sup_{y ∈ 𝒴} ‖y‖` fails (the sharp constant is `4 * B_Y`). -/
theorem exampl_loss_sq_claimed_Kl_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ))
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳)
      (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      Bornology.IsBounded 𝒴 ∧ BddAbove (norm '' 𝒴) ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H 1 ∧
      AssumptionA3 Z P PsiChoice.kappa εwd 1 2 1 ∧
      AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P (fun y₁ y₂ : ℝ ↦ ‖y₁ - y₂‖ ^ 2) H hX hH ∧
      (∀ n, IsEmpiricalTarget Z (fun y₁ y₂ : ℝ ↦ ‖y₁ - y₂‖ ^ 2) n H hX (hHat n)) ∧
      (∀ M : ℝ,
        ¬ AssumptionA2 𝒳 𝒴 H (fun y₁ y₂ : ℝ ↦ ‖y₁ - y₂‖ ^ 2) (2 * sSup (norm '' 𝒴)) M) := by
  let p : ℝ≥0 := 1 / 2
  have hp : p ≤ 1 := by norm_num [p]
  let P := twoSidedBernoulliMeasure p hp
  let 𝒳 := unitIntervalEuc
  let 𝒴 : Set ℝ := Set.Icc (-1 : ℝ) 1
  let h₁ := clipRampEucBCF 1
  let h₂ := constEucBCF (1 / 2)
  let H : Set (↥𝒳 →ᵇ ℝ) := {h₁, h₂}
  let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2
  let Z := dyadicWindowProcessEuc 1 (1 / 2) 1
  let εwd : ℕ → ℝ := fun r ↦ if r < 1 then 2 * (1 / 2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ r else 0
  have hX : ∀ t ω, (Z t ω).1 ∈ 𝒳 := fun t ω ↦ by
    rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero]
    exact ⟨dyadicWindowSum_nonneg 1 (by norm_num) ω t,
      (dyadicWindowSum_le 1 (by norm_num) ω t).trans (by norm_num)⟩
  have hY : ∀ t ω, (Z t ω).2 ∈ 𝒴 := fun _ _ ↦ by simp [Z, 𝒴]
  have hHY : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴 := by
    rintro h (rfl | hh) x
    · rw [show h₁ = clipRampEucBCF 1 from rfl, clipRampEucBCF_apply]
      have hm := clipRamp_mem_Icc 1 (x.1 0)
      exact ⟨by linarith [hm.1], hm.2⟩
    · rw [Set.mem_singleton_iff] at hh; subst hh
      rw [show h₂ = constEucBCF (1 / 2) from rfl, constEucBCF_apply]
      norm_num [𝒴]
  have hA1 : AssumptionA1 𝒳 𝒴 H 1 := by
    have h := assumptionA1_twoPointEuc one_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1)
    rw [assumptionA1_iff] at h ⊢
    refine ⟨one_pos, hHY, ?_, ?_⟩
    · intro f hf
      rw [show H = {clipRampEucBCF 1, constEucBCF (1 / 2)} from rfl] at hf
      simpa only [div_one] using h.2.2.1 f hf
    · obtain ⟨B, hB⟩ := h.2.2.2
      refine ⟨B, fun f hf ↦ ?_⟩
      rw [show H = {clipRampEucBCF 1, constEucBCF (1 / 2)} from rfl] at hf
      exact hB f hf
  have hA3 : AssumptionA3 Z P PsiChoice.kappa εwd 1 2 1 := by
    have h := assumptionA3_dyadicWindowProcessEuc p hp 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) 1
    simpa only [show (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 by norm_num] using h
  have hA4 : AssumptionA4 1 𝒳 H (1 / 2) := assumptionA4_twoPointEuc one_pos (1 / 2)
  let hH : ↥𝒳 →ᵇ ℝ :=
    if populationRisk Z P ℓ h₁ hX ≤ populationRisk Z P ℓ h₂ hX then h₁ else h₂
  have hTarget : IsTargetHypothesis Z P ℓ H hX hH := by
    rw [isTargetHypothesis_iff]
    refine ⟨by dsimp [hH]; split_ifs <;> simp [H, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hH]; split_ifs with hle <;> [exact le_rfl; exact le_of_not_ge hle]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hH]; split_ifs with hle <;> [exact hle; exact le_rfl]
  let hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ := fun n ω ↦
    if empiricalRisk Z ℓ n h₁ hX ω ≤ empiricalRisk Z ℓ n h₂ hX ω then h₁ else h₂
  have hEmp : ∀ n, IsEmpiricalTarget Z ℓ n H hX (hHat n) := fun n ↦ by
    rw [isEmpiricalTarget_iff]
    intro ω
    refine ⟨by dsimp [hHat]; split_ifs <;> simp [H, h₁, h₂], ?_⟩
    rintro h (rfl | hh)
    · dsimp [hHat]; split_ifs with hle <;> [exact le_rfl; exact le_of_not_ge hle]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      dsimp [hHat]; split_ifs with hle <;> [exact hle; exact le_rfl]
  have hBdd_𝒴 : BddAbove (norm '' 𝒴) := ⟨1, by
    rintro r ⟨y, hy, rfl⟩; rw [Real.norm_eq_abs, abs_le]; exact hy⟩
  have hsSup_eq : sSup (norm '' 𝒴) = 1 := by
    refine le_antisymm (csSup_le ⟨1, 1, ⟨by norm_num, le_rfl⟩, by simp⟩ ?_)
      (le_csSup hBdd_𝒴 ⟨1, ⟨by norm_num, le_rfl⟩, by simp⟩)
    rintro r ⟨y, hy, rfl⟩
    rw [Real.norm_eq_abs, abs_le]; exact hy
  have hnot : ∀ M : ℝ, ¬ AssumptionA2 𝒳 𝒴 H ℓ (2 * sSup (norm '' 𝒴)) M := by
    intro M hA2
    rw [assumptionA2_iff, hsSup_eq, mul_one] at hA2
    have h := hA2.2.2.2.1 1 ⟨by norm_num, le_rfl⟩ (-1) ⟨le_rfl, by norm_num⟩
      0 ⟨by norm_num, by norm_num⟩ (-1) ⟨le_rfl, by norm_num⟩
    norm_num [ℓ] at h
  exact ⟨P, 𝒳, 𝒴, H, Z, εwd, hX, hH, hHat, inferInstance, isCompact_unitIntervalEuc,
    nontrivial_unitIntervalEuc,
    by simpa [H, h₁, h₂, dyadicClipH] using dyadicClip_H_nontrivial 0 1,
    Metric.isBounded_Icc (-1) 1, hBdd_𝒴, hY, hA1, hA3, hA4, hTarget, hEmp, hnot⟩

end ExampleLossSqRefutation

section Rmk1Prop1Th1Refutations

private lemma dyadicPoly_hX (n : ℕ) (t : ℤ) (ω : ℤ → Bool) :
    (dyadicWindowProcessEuc n 1 1 t ω).1 ∈ unitIntervalEuc := by
  rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero]
  exact ⟨dyadicWindowSum_nonneg n zero_le_one ω t, dyadicWindowSum_le n zero_le_one ω t⟩

private lemma dyadicPoly_standing {m : ℕ} (hm : 1 ≤ m) :
    let n : ℕ := m ^ 3
    let p : ℝ≥0 := ⟨(10 * (n : ℝ) ^ 2)⁻¹, by positivity⟩
    ∃ hp : p ≤ 1,
      let P := twoSidedBernoulliMeasure p hp
      let Z := dyadicWindowProcessEuc n 1 1
      let 𝒳 := unitIntervalEuc
      let 𝒴 : Set ℝ := Set.Icc 0 1
      let H := dyadicClipH n 1
      let ℓ : ℝ → ℝ → ℝ := fun y₁ y₂ ↦ |y₁ - y₂|
      let εwd : ℕ → ℝ := fun r ↦ if r < n then 2 * 1 ^ 2 * (2 : ℝ)⁻¹ ^ r else 0
      1 ≤ n ∧ (n : ℝ) * (p : ℝ) ≤ 1 / 10 ∧
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H (1 / (1 * (2 : ℝ)⁻¹ ^ n)) ∧
      AssumptionA2 𝒳 𝒴 H ℓ 1 1 ∧
      AssumptionA3 Z P PsiChoice.kappa εwd (4 * 1 ^ 2) 2 1 ∧
      AssumptionA4 1 𝒳 H (1 / 2) ∧
      (∃ hH, IsTargetHypothesis Z P ℓ H (dyadicPoly_hX n) hH) ∧
      (∀ k, ∃ hHat, IsEmpiricalTarget Z ℓ k H (dyadicPoly_hX n) hHat) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧
      lossSupBound 𝒳 𝒴 H ℓ = 1 ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      ((p : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) <
        populationRisk Z P ℓ (clipRampEucBCF (1 * (2 : ℝ)⁻¹ ^ n)) (dyadicPoly_hX n) -
          empiricalRisk Z ℓ n (clipRampEucBCF (1 * (2 : ℝ)⁻¹ ^ n)) (dyadicPoly_hX n) ω}) ∧
      ((p : ℝ) ≤ P.real {ω | ∃ h ∈ H, (1 / 2 : ℝ) <
        populationRisk Z P ℓ h (dyadicPoly_hX n) -
          empiricalRisk Z ℓ n h (dyadicPoly_hX n) ω}) := by
  intro n p
  have hn1 : 1 ≤ n := one_le_pow₀ hm
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp : p ≤ 1 := by
    change (10 * (n : ℝ) ^ 2)⁻¹ ≤ 1
    exact inv_le_one_of_one_le₀ (by nlinarith)
  have hnp_le : (n : ℝ) * (p : ℝ) ≤ 1 / 10 := by
    change (n : ℝ) * (10 * (n : ℝ) ^ 2)⁻¹ ≤ 1 / 10
    rw [show (n : ℝ) * (10 * (n : ℝ) ^ 2)⁻¹ = (10 * (n : ℝ))⁻¹ by field_simp]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hs := dyadicClip_standing p hp hn1 one_pos one_le_two (dyadicPoly_hX n)
  rcases hs with ⟨hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, hT, hE, hL, hM, hCov⟩
  have hev := dyadicWindowProcessEuc_event_sub p hp hn1 hnp_le one_pos (dyadicPoly_hX n)
  exact ⟨hp, hn1, hnp_le, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, hT, hE, hL, hM, hCov,
    hev.1, hev.2⟩

/-- Refutation of Remark 1 (`\label{rmk1}`, `L412--418`): the variance bound
`2 * n * M^2 * Ψ(1,1) * L₁` omits the Lipschitz constants $\mathcal{K}_{\mathcal{H}}$ and
$\mathcal{K}_\ell$ and fails under all standing assumptions. -/
theorem rmk1_variance_bound_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ : ℝ) (n : ℕ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧ AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      1 ≤ n ∧
      ∃ h ∈ H,
        2 * (n : ℝ) * M ^ 2 * PsiChoice.kappa.Psi 1 1 * L₁ <
          ∫ ω, (∑ i ∈ Finset.range n,
            (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 -
              populationRisk Z P ℓ h hX)) ^ 2 ∂P := by
  let n : ℕ := 10
  let p : ℝ≥0 := 1 / 100
  have hp : p ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num [p]
  let δ : ℝ := 1 / 100
  have hδ : 0 < δ := by norm_num [δ]
  let Z := dyadicWindowProcessEuc n δ 1
  have hX : ∀ t ω, (Z t ω).1 ∈ unitIntervalEuc := fun t ω ↦ by
    rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero]
    exact ⟨dyadicWindowSum_nonneg n hδ.le ω t,
      (dyadicWindowSum_le n hδ.le ω t).trans (by norm_num [δ])⟩
  have hs := dyadicClip_standing p hp (by norm_num : 1 ≤ n) hδ (by norm_num [δ]) hX
  rcases hs with ⟨hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, ⟨hH, hT⟩, hE, hL, hM, hCov⟩
  let h₁ := clipRampEucBCF (δ * (2 : ℝ)⁻¹ ^ n)
  have hpop : populationRisk Z (twoSidedBernoulliMeasure p hp) (fun y₁ y₂ ↦ |y₁ - y₂|) h₁ hX =
      (1 - (p : ℝ)) ^ n :=
    populationRisk_dyadicWindowProcessEuc_clipRamp p hp (by norm_num : 1 ≤ n) hδ hX
  have hvar := variance_dyadicWindowProcess_clipRamp_ge p hp (n := n) hδ
  have hpow_ge : (1 - (2 * n : ℕ) * (p : ℝ)) ≤ (1 - (p : ℝ)) ^ (2 * n) :=
    one_sub_mul_le_one_sub_pow p.coe_nonneg (NNReal.coe_le_one.mpr hp) (2 * n)
  have hlower : (4 / 5 : ℝ) ≤ (p : ℝ) * (n : ℝ) ^ 2 * (1 - (p : ℝ)) ^ (2 * n) := by
    have h1 : (4 / 5 : ℝ) ≤ (1 - (p : ℝ)) ^ (2 * n) := by
      have hnp2 : (1 - ((2 * n : ℕ) : ℝ) * (p : ℝ)) = 4 / 5 := by push_cast [n, p]; norm_num
      rw [← hnp2]
      exact hpow_ge
    have h2 : (p : ℝ) * (n : ℝ) ^ 2 = 1 := by norm_num [n, p]
    rw [h2, one_mul]
    exact h1
  have hrhs : 2 * (n : ℝ) * 1 ^ 2 * PsiChoice.kappa.Psi 1 1 * (4 * δ ^ 2) < (4 / 5 : ℝ) := by
    simp [PsiChoice.Psi_kappa, n, δ]; norm_num
  have hvar' : (4 / 5 : ℝ) ≤ ∫ ω, (∑ i ∈ Finset.range n,
      (|h₁ ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩ - (Z (i + 1 : ℤ) ω).2| -
        populationRisk Z (twoSidedBernoulliMeasure p hp) (fun y₁ y₂ ↦ |y₁ - y₂|) h₁ hX)) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) := by
    refine (hlower.trans hvar).trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    rw [hpop]
    simp only [h₁, clipRampEucBCF_apply, Z, dyadicWindowProcessEuc_apply_fst_zero,
      dyadicWindowProcessEuc_apply_snd]
  exact ⟨_, unitIntervalEuc, Set.Icc 0 1, dyadicClipH n δ, fun y₁ y₂ ↦ |y₁ - y₂|, Z,
    _, 1 / (δ * (2 : ℝ)⁻¹ ^ n), 1, 1, 4 * δ ^ 2, 2, 1, n, hX, hH, fun m ↦ (hE m).choose,
    hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, hT, fun m ↦ (hE m).choose_spec, hL, hM, hCov,
    by norm_num [n], h₁, Or.inl rfl, hrhs.trans_le hvar'⟩

/-- Refutation of Proposition 1 (`\label{prop1}`, `L372--387`): the exponential concentration bound
fails under `(A1)`--`(A3)` and all standing assumptions because $B_n$ omits
$\mathcal{K}_{\mathcal{H}}, \mathcal{K}_\ell$. -/
theorem prop1_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ : ℝ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧ AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      ∃ h ∈ H, ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 1 ≤ n ∧ ∃ Aₙ : ℝ,
        ∫ ω, (∑ i ∈ Finset.range n,
          (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 -
            populationRisk Z P ℓ h hX)) ^ 2 ∂P ≤ Aₙ ∧
        let Bₙ : ℝ := 2 * M * L₂ * max (2 ^ (4 + μ) * (n : ℝ) * M ^ 2 * L₁ / Aₙ) 1
        Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / 2) /
          (Aₙ + Bₙ ^ (1 / (μ + 2)) * ((n : ℝ) * ε) ^ ((2 * μ + 3) / (μ + 2)))) <
          P.real {ω | ε < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω} := by
  let m : ℕ := 2 ^ 15
  let n : ℕ := m ^ 3
  let p : ℝ≥0 := ⟨(10 * (n : ℝ) ^ 2)⁻¹, by positivity⟩
  obtain ⟨hp, hn1, hnp_le, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, ⟨hH, hT⟩, hE, hL, hM, hCov,
    hev, _⟩ := dyadicPoly_standing (m := m) (by norm_num [m])
  let Z := dyadicWindowProcessEuc n 1 1
  let h₁ := clipRampEucBCF (1 * (2 : ℝ)⁻¹ ^ n)
  let Aₙ : ℝ := 3 * (n : ℝ) ^ 3 * (p : ℝ)
  have hvar : ∫ ω, (∑ i ∈ Finset.range n,
      (|h₁ ⟨(Z (i + 1 : ℤ) ω).1, dyadicPoly_hX n (i + 1 : ℤ) ω⟩ - (Z (i + 1 : ℤ) ω).2| -
        populationRisk Z (twoSidedBernoulliMeasure p hp)
          (fun y₁ y₂ ↦ |y₁ - y₂|) h₁ (dyadicPoly_hX n))) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) ≤ Aₙ := by
    have hpop := populationRisk_dyadicWindowProcessEuc_clipRamp p hp hn1 one_pos (dyadicPoly_hX n)
    have hv := variance_dyadicWindowProcess_clipRamp_le p hp (hnp_le.trans (by norm_num)) one_pos
    refine le_of_eq_of_le ?_ hv
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    rw [hpop]
    dsimp only [h₁, Z, n]
    simp only [clipRampEucBCF_apply, dyadicWindowProcessEuc_apply_fst_zero,
      dyadicWindowProcessEuc_apply_snd]
  let Bₙ : ℝ := 2 * 1 * 2 * max ((2 : ℝ) ^ ((4 : ℝ) + 1) * (n : ℝ) * 1 ^ 2 * (4 * 1 ^ 2) / Aₙ) 1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by norm_num [m]
  have hn_eq_m3 : (n : ℝ) = (m : ℝ) ^ 3 := by push_cast [n]; ring
  have hAₙ_eq : Aₙ = 3 / 10 * (n : ℝ) := by
    change 3 * (n : ℝ) ^ 3 * (10 * (n : ℝ) ^ 2)⁻¹ = 3 / 10 * (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    field_simp
  have hBₙ_le : Bₙ ≤ 12 ^ 3 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hratio : (2 : ℝ) ^ ((4 : ℝ) + 1) * (n : ℝ) * 1 ^ 2 * (4 * 1 ^ 2) / Aₙ = 1280 / 3 := by
      rw [hAₙ_eq, show (4 : ℝ) + 1 = (5 : ℕ) by norm_num, Real.rpow_natCast]
      field_simp
      norm_num
    dsimp [Bₙ]
    rw [hratio, max_eq_left (by norm_num)]
    norm_num
  have hB_pow : Bₙ ^ (1 / ((1 : ℝ) + 2)) ≤ 12 := by
    have hB_nn : 0 ≤ Bₙ := by dsimp [Bₙ]; positivity
    have := Real.rpow_le_rpow hB_nn hBₙ_le (by norm_num : (0 : ℝ) ≤ 1 / (1 + 2))
    rwa [← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (1 / (1 + 2)) = 1 by norm_num, Real.rpow_one] at this
  have hne_pow : ((n : ℝ) * (1 / 2 : ℝ)) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤ (m : ℝ) ^ 5 := by
    rw [show (2 * (1 : ℝ) + 3) / (1 + 2) = (5 : ℝ) / 3 by norm_num]
    have h1 : ((n : ℝ) * (1 / 2 : ℝ)) ^ ((5 : ℝ) / 3) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    refine h1.trans_eq ?_
    rw [hn_eq_m3, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden_le : Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ)) ^
      ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤ 13 * (m : ℝ) ^ 5 := by
    have hA_le : Aₙ ≤ (m : ℝ) ^ 5 := by
      rw [hAₙ_eq, hn_eq_m3]
      have hm3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hm_ge1 (by norm_num)
      linarith
    have h2 : Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ)) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤
        12 * (m : ℝ) ^ 5 :=
      mul_le_mul hB_pow hne_pow (by positivity) (by norm_num)
    linarith
  have hratio_ge : (315 : ℝ) ≤ ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2) /
      (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ)) ^
        ((2 * (1 : ℝ) + 3) / (1 + 2))) := by
    have hden_pos : 0 < Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ)) ^
        ((2 * (1 : ℝ) + 3) / (1 + 2)) := by
      rw [hAₙ_eq]; positivity
    have hnum_eq : (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2 = (m : ℝ) ^ 6 / 8 := by
      rw [hn_eq_m3]; ring
    calc (315 : ℝ) ≤ (m : ℝ) / 104 := by norm_num [m]
      _ = ((m : ℝ) ^ 6 / 8) / (13 * (m : ℝ) ^ 5) := by
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          field_simp; ring
      _ ≤ ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2) / (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) *
            ((n : ℝ) * (1 / 2 : ℝ)) ^ ((2 * (1 : ℝ) + 3) / (1 + 2))) := by
          rw [hnum_eq]
          exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hexp_lt : Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2) /
      (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ)) ^
        ((2 * (1 : ℝ) + 3) / (1 + 2)))) < (p : ℝ) := by
    have h1 : Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 2) /
        (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ)) ^
          ((2 * (1 : ℝ) + 3) / (1 + 2)))) ≤ Real.exp (-315) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div]
      linarith
    have hp_ge : Real.exp (-94) ≤ (p : ℝ) := by
      have h2 := exp_neg_mul_le_of_base (a := 10 * (n : ℝ) ^ 2) (by positivity) 94 1 (by
        norm_num [n, m])
      rw [show (p : ℝ) = (10 * (n : ℝ) ^ 2)⁻¹ from rfl]
      simpa [pow_one, mul_one] using h2
    have hlt : Real.exp (-315) < Real.exp (-94) := Real.exp_lt_exp.mpr (by norm_num)
    exact (h1.trans_lt hlt).trans_le hp_ge
  exact ⟨_, unitIntervalEuc, Set.Icc 0 1, dyadicClipH n 1, fun y₁ y₂ ↦ |y₁ - y₂|, Z,
    _, 1 / (1 * (2 : ℝ)⁻¹ ^ n), 1, 1, 4 * 1 ^ 2, 2, 1, dyadicPoly_hX n, hH,
    fun k ↦ (hE k).choose, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, hT,
    fun k ↦ (hE k).choose_spec, hL, hM, hCov,
    h₁, Or.inl rfl, 1 / 2, by norm_num, n, hn1, Aₙ, hvar,
    by dsimp only [Z, h₁]; exact hexp_lt.trans_le hev⟩

/-- Refutation of Theorem 1 (`\label{th1}`, `L395--406`): the uniform generalization inequality
fails under `(A1)`--`(A3)` and all standing assumptions. -/
theorem th1_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ : ℝ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧ AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 1 ≤ n ∧ ∃ Aₙ : ℝ,
        (∀ h ∈ H, ∫ ω, (∑ i ∈ Finset.range n,
          (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 -
            populationRisk Z P ℓ h hX)) ^ 2 ∂P ≤ Aₙ) ∧
        let L := lossSupLip 𝒳 𝒴 H ℓ
        let Bₙ : ℝ := 2 * M * L₂ * max (2 ^ (4 + μ) * (n : ℝ) * M ^ 2 * L₁ / Aₙ) 1
        ((Metric.coveringNumber (ε / (4 * L)).toNNReal H).toNat : ℝ) *
          Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / 8) /
            (Aₙ + Bₙ ^ (1 / (μ + 2)) * ((n : ℝ) * ε / 2) ^ ((2 * μ + 3) / (μ + 2)))) <
          P.real {ω | ∃ h ∈ H, ε < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω} := by
  let m : ℕ := 2 ^ 17
  let n : ℕ := m ^ 3
  let p : ℝ≥0 := ⟨(10 * (n : ℝ) ^ 2)⁻¹, by positivity⟩
  obtain ⟨hp, hn1, hnp_le, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, ⟨hH, hT⟩, hE, hL, hM, hCov,
    _, hev⟩ := dyadicPoly_standing (m := m) (by norm_num [m])
  let Z := dyadicWindowProcessEuc n 1 1
  let h₁ := clipRampEucBCF (1 * (2 : ℝ)⁻¹ ^ n)
  let h₂ := constEucBCF (1 / 2)
  let Aₙ : ℝ := 3 * (n : ℝ) ^ 3 * (p : ℝ)
  have hvar : ∀ h ∈ dyadicClipH n 1, ∫ ω, (∑ i ∈ Finset.range n,
      (|h ⟨(Z (i + 1 : ℤ) ω).1, dyadicPoly_hX n (i + 1 : ℤ) ω⟩ - (Z (i + 1 : ℤ) ω).2| -
        populationRisk Z (twoSidedBernoulliMeasure p hp)
          (fun y₁ y₂ ↦ |y₁ - y₂|) h (dyadicPoly_hX n))) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) ≤ Aₙ := by
    rintro h (rfl | hh)
    · have hpop := populationRisk_dyadicWindowProcessEuc_clipRamp p hp hn1 one_pos (dyadicPoly_hX n)
      have hv := variance_dyadicWindowProcess_clipRamp_le p hp (hnp_le.trans (by norm_num)) one_pos
      refine le_of_eq_of_le ?_ hv
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      rw [hpop]
      dsimp only [Z, n]
      simp only [clipRampEucBCF_apply, dyadicWindowProcessEuc_apply_fst_zero,
        dyadicWindowProcessEuc_apply_snd]
    · rw [Set.mem_singleton_iff] at hh; subst hh
      have hpop₂ : populationRisk Z (twoSidedBernoulliMeasure p hp)
          (fun y₁ y₂ ↦ |y₁ - y₂|) h₂ (dyadicPoly_hX n) = 1 / 2 := by
        rw [populationRisk_def]
        simp [h₂, Z]
        norm_num
      have hzero : ∫ ω, (∑ i ∈ Finset.range n,
          (|h₂ ⟨(Z (i + 1 : ℤ) ω).1, dyadicPoly_hX n (i + 1 : ℤ) ω⟩ - (Z (i + 1 : ℤ) ω).2| -
            populationRisk Z (twoSidedBernoulliMeasure p hp)
              (fun y₁ y₂ ↦ |y₁ - y₂|) h₂ (dyadicPoly_hX n))) ^ 2
            ∂(twoSidedBernoulliMeasure p hp) = 0 := by
        rw [hpop₂]
        have hpt : ∀ ω, (∑ i ∈ Finset.range n,
            (|h₂ ⟨(Z (i + 1 : ℤ) ω).1, dyadicPoly_hX n (i + 1 : ℤ) ω⟩ -
              (Z (i + 1 : ℤ) ω).2| - 1 / 2)) ^ 2 = 0 :=
          fun ω ↦ by simp [h₂, Z]; norm_num
        simp_rw [hpt]
        simp
      rw [hzero]
      dsimp [Aₙ]; positivity
  have hcov_le : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal (dyadicClipH n 1)).toNat :
      ℝ) ≤ 2 := by
    have hle := coveringNumber_twoPoint_le_two ((1 / 2 : ℝ) / (4 * 1)).toNNReal h₁ h₂
    have hnat : (Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal (dyadicClipH n 1)).toNat ≤
        2 := by
      exact ENat.toNat_le_of_le_natCast hle
    exact_mod_cast hnat
  let Bₙ : ℝ := 2 * 1 * 2 * max ((2 : ℝ) ^ ((4 : ℝ) + 1) * (n : ℝ) * 1 ^ 2 * (4 * 1 ^ 2) / Aₙ) 1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by norm_num [m]
  have hn_eq_m3 : (n : ℝ) = (m : ℝ) ^ 3 := by push_cast [n]; ring
  have hAₙ_eq : Aₙ = 3 / 10 * (n : ℝ) := by
    change 3 * (n : ℝ) ^ 3 * (10 * (n : ℝ) ^ 2)⁻¹ = 3 / 10 * (n : ℝ)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    field_simp
  have hBₙ_le : Bₙ ≤ 12 ^ 3 := by
    have : (0 : ℝ) < (n : ℝ) := by positivity
    have hratio : (2 : ℝ) ^ ((4 : ℝ) + 1) * (n : ℝ) * 1 ^ 2 * (4 * 1 ^ 2) / Aₙ = 1280 / 3 := by
      rw [hAₙ_eq, show (4 : ℝ) + 1 = (5 : ℕ) by norm_num, Real.rpow_natCast]; field_simp; norm_num
    dsimp [Bₙ]; rw [hratio, max_eq_left (by norm_num)]; norm_num
  have hB_pow : Bₙ ^ (1 / ((1 : ℝ) + 2)) ≤ 12 := by
    have := Real.rpow_le_rpow (by dsimp [Bₙ]; positivity) hBₙ_le
      (by norm_num : (0 : ℝ) ≤ 1 / (1 + 2))
    rwa [← Real.rpow_natCast (12 : ℝ) 3, ← Real.rpow_mul (by norm_num),
      show ((3 : ℕ) : ℝ) * (1 / (1 + 2)) = 1 by norm_num, Real.rpow_one] at this
  have hne_pow : ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤ (m : ℝ) ^ 5 := by
    rw [show (2 * (1 : ℝ) + 3) / (1 + 2) = (5 : ℝ) / 3 by norm_num]
    have h1 : ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((5 : ℝ) / 3) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    refine h1.trans_eq ?_
    rw [hn_eq_m3, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden_le : Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^
      ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤ 13 * (m : ℝ) ^ 5 := by
    have hA_le : Aₙ ≤ (m : ℝ) ^ 5 := by
      rw [hAₙ_eq, hn_eq_m3]
      linarith [pow_le_pow_right₀ hm_ge1 (show 3 ≤ 5 by norm_num)]
    linarith [mul_le_mul hB_pow hne_pow (by positivity) (by norm_num)]
  have hratio_ge : (315 : ℝ) ≤ ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 8) /
      (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^
        ((2 * (1 : ℝ) + 3) / (1 + 2))) := by
    have hden_pos : 0 < Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^
        ((2 * (1 : ℝ) + 3) / (1 + 2)) := by rw [hAₙ_eq]; positivity
    have hnum_eq : (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 8 = (m : ℝ) ^ 6 / 32 := by rw [hn_eq_m3]; ring
    calc (315 : ℝ) ≤ (m : ℝ) / 416 := by norm_num [m]
      _ = ((m : ℝ) ^ 6 / 32) / (13 * (m : ℝ) ^ 5) := by
          have : (0 : ℝ) < (m : ℝ) := by positivity
          field_simp; ring
      _ ≤ _ := by
          rw [hnum_eq]
          exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hrhs_lt : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
      (dyadicClipH n 1)).toNat : ℝ) *
      Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 8) /
        (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^
          ((2 * (1 : ℝ) + 3) / (1 + 2)))) < (p : ℝ) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 8) /
        (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^
          ((2 * (1 : ℝ) + 3) / (1 + 2)))) ≤ Real.exp (-315) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div]; linarith
    have h2 : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
        (dyadicClipH n 1)).toNat : ℝ) * Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 8) /
          (Aₙ + Bₙ ^ (1 / ((1 : ℝ) + 2)) * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^
            ((2 * (1 : ℝ) + 3) / (1 + 2)))) ≤ Real.exp 1 * Real.exp (-315) :=
      mul_le_mul (hcov_le.trans hexp1) h1 (Real.exp_pos _).le (Real.exp_pos _).le
    have h3 : Real.exp 1 * Real.exp (-315) = Real.exp (-314) := by
      rw [← Real.exp_add]; ring_nf
    have hp_ge : Real.exp (-106) ≤ (p : ℝ) := by
      have h := exp_neg_mul_le_of_base (a := 10 * (n : ℝ) ^ 2) (by positivity) 106 1 (by
        norm_num [n, m])
      rw [show (p : ℝ) = (10 * (n : ℝ) ^ 2)⁻¹ from rfl]
      simpa [pow_one, mul_one] using h
    have hlt : Real.exp (-314) < Real.exp (-106) := Real.exp_lt_exp.mpr (by norm_num)
    exact (h2.trans_eq h3 |>.trans_lt hlt).trans_le hp_ge
  exact ⟨_, unitIntervalEuc, Set.Icc 0 1, dyadicClipH n 1, fun y₁ y₂ ↦ |y₁ - y₂|, Z,
    _, 1 / (1 * (2 : ℝ)⁻¹ ^ n), 1, 1, 4 * 1 ^ 2, 2, 1, dyadicPoly_hX n, hH,
    fun k ↦ (hE k).choose, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, hT,
    fun k ↦ (hE k).choose_spec, hL, hM, hCov,
    1 / 2, by norm_num, n, hn1, Aₙ, hvar,
    by rw [hL]; dsimp only [Z]; exact hrhs_lt.trans_le hev⟩

/-- Refutation of Remark 1 (`\label{rem_R_hat_R}`, `L420--429`): the explicit uniform bound with
`C₁ = 4 * M^2 * Ψ(1,1) * L₁` and `C₂ = 2 * M * L₂ * max(2^(3+μ) / Ψ(1,1), 1)` fails under
`(A1)`--`(A3)` and all standing assumptions. -/
theorem rem_R_hat_R_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ : ℝ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧ AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∃ n : ℕ, 1 ≤ n ∧
        let L := lossSupLip 𝒳 𝒴 H ℓ
        let C₁ : ℝ := 4 * M ^ 2 * PsiChoice.kappa.Psi 1 1 * L₁
        let C₂ : ℝ := 2 * M * L₂ * max (2 ^ (3 + μ) / PsiChoice.kappa.Psi 1 1) 1
        ((Metric.coveringNumber (ε / (4 * L)).toNNReal H).toNat : ℝ) *
          Real.exp (-((n : ℝ) ^ 2 * ε ^ 2 / 4) /
            (C₁ * (n : ℝ) + 2 * C₂ ^ (1 / (μ + 2)) *
              ((n : ℝ) * ε / 2) ^ ((2 * μ + 3) / (μ + 2)))) <
          P.real {ω | ∃ h ∈ H, ε < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω} := by
  let m : ℕ := 2 ^ 17
  let n : ℕ := m ^ 3
  let p : ℝ≥0 := ⟨(10 * (n : ℝ) ^ 2)⁻¹, by positivity⟩
  obtain ⟨hp, hn1, _, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, ⟨hH, hT⟩, hE, hL, hM, hCov,
    _, hev⟩ := dyadicPoly_standing (m := m) (by norm_num [m])
  let Z := dyadicWindowProcessEuc n 1 1
  let h₁ := clipRampEucBCF (1 * (2 : ℝ)⁻¹ ^ n)
  let h₂ := constEucBCF (1 / 2)
  have hcov_le : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal (dyadicClipH n 1)).toNat :
      ℝ) ≤ 2 := by
    have hle := coveringNumber_twoPoint_le_two ((1 / 2 : ℝ) / (4 * 1)).toNNReal h₁ h₂
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  let C₁ : ℝ := 4 * 1 ^ 2 * PsiChoice.kappa.Psi 1 1 * (4 * 1 ^ 2)
  let C₂ : ℝ := 2 * 1 * 2 * max ((2 : ℝ) ^ ((3 : ℝ) + 1) / PsiChoice.kappa.Psi 1 1) 1
  have hC₁_eq : C₁ = 16 := by simp [C₁, PsiChoice.Psi_kappa]; norm_num
  have hC₂_eq : C₂ = 64 := by
    dsimp [C₂]; simp only [PsiChoice.Psi_kappa, Nat.cast_one, mul_one, div_one]
    rw [show (3 : ℝ) + 1 = (4 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hC₂_pow : C₂ ^ (1 / ((1 : ℝ) + 2)) = 4 := by
    rw [hC₂_eq, show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
      ← Real.rpow_mul (by norm_num), show ((3 : ℕ) : ℝ) * (1 / (1 + 2)) = 1 by norm_num,
      Real.rpow_one]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by norm_num [m]
  have hn_eq_m3 : (n : ℝ) = (m : ℝ) ^ 3 := by push_cast [n]; ring
  have hne_pow : ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤ (m : ℝ) ^ 5 := by
    rw [show (2 * (1 : ℝ) + 3) / (1 + 2) = (5 : ℝ) / 3 by norm_num]
    have h1 : ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((5 : ℝ) / 3) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    refine h1.trans_eq ?_
    rw [hn_eq_m3, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_mul (by positivity),
      show ((3 : ℕ) : ℝ) * (5 / 3 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hden_le : C₁ * (n : ℝ) + 2 * C₂ ^ (1 / ((1 : ℝ) + 2)) *
      ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) ≤ 24 * (m : ℝ) ^ 5 := by
    rw [hC₁_eq, hC₂_pow, hn_eq_m3]
    have hm35 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 5 := pow_le_pow_right₀ hm_ge1 (by norm_num)
    linarith
  have hratio_ge : (341 : ℝ) ≤ ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
      (C₁ * (n : ℝ) + 2 * C₂ ^ (1 / ((1 : ℝ) + 2)) *
        ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2))) := by
    have hden_pos : 0 < C₁ * (n : ℝ) + 2 * C₂ ^ (1 / ((1 : ℝ) + 2)) *
        ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)) := by
      rw [hC₁_eq, hC₂_pow]; positivity
    have hnum_eq : (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4 = (m : ℝ) ^ 6 / 16 := by rw [hn_eq_m3]; ring
    calc (341 : ℝ) ≤ (m : ℝ) / 384 := by norm_num [m]
      _ = ((m : ℝ) ^ 6 / 16) / (24 * (m : ℝ) ^ 5) := by
          have : (0 : ℝ) < (m : ℝ) := by positivity
          field_simp; ring
      _ ≤ _ := by
          rw [hnum_eq]
          exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hrhs_lt : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
      (dyadicClipH n 1)).toNat : ℝ) *
      Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
        (C₁ * (n : ℝ) + 2 * C₂ ^ (1 / ((1 : ℝ) + 2)) *
          ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)))) < (p : ℝ) := by
    have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
        (C₁ * (n : ℝ) + 2 * C₂ ^ (1 / ((1 : ℝ) + 2)) *
          ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)))) ≤
        Real.exp (-341) := by
      refine Real.exp_le_exp.mpr ?_; rw [neg_div]; linarith
    have h2 : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
        (dyadicClipH n 1)).toNat : ℝ) * Real.exp (-((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
          (C₁ * (n : ℝ) + 2 * C₂ ^ (1 / ((1 : ℝ) + 2)) *
            ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ((2 * (1 : ℝ) + 3) / (1 + 2)))) ≤
        Real.exp 1 * Real.exp (-341) :=
      mul_le_mul (hcov_le.trans hexp1) h1 (Real.exp_pos _).le (Real.exp_pos _).le
    have h3 : Real.exp 1 * Real.exp (-341) = Real.exp (-340) := by
      rw [← Real.exp_add]; ring_nf
    have hp_ge : Real.exp (-106) ≤ (p : ℝ) := by
      have h := exp_neg_mul_le_of_base (a := 10 * (n : ℝ) ^ 2) (by positivity) 106 1 (by
        norm_num [n, m])
      rw [show (p : ℝ) = (10 * (n : ℝ) ^ 2)⁻¹ from rfl]
      simpa [pow_one, mul_one] using h
    have hlt : Real.exp (-340) < Real.exp (-106) := Real.exp_lt_exp.mpr (by norm_num)
    exact (h2.trans_eq h3 |>.trans_lt hlt).trans_le hp_ge
  exact ⟨_, unitIntervalEuc, Set.Icc 0 1, dyadicClipH n 1, fun y₁ y₂ ↦ |y₁ - y₂|, Z,
    _, 1 / (1 * (2 : ℝ)⁻¹ ^ n), 1, 1, 4 * 1 ^ 2, 2, 1, dyadicPoly_hX n, hH,
    fun k ↦ (hE k).choose, hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, hT,
    fun k ↦ (hE k).choose_spec, hL, hM, hCov,
    1 / 2, by norm_num, n, hn1, by rw [hL]; exact hrhs_lt.trans_le hev⟩

end Rmk1Prop1Th1Refutations

section Th2Refutation

private lemma dyadicOneTwo_sum_eq (ω : ℤ → Bool) (t : ℤ) :
    dyadicWindowSum 1 2 ω t = if ω t then (1 : ℝ) else 0 := by
  rw [dyadicWindowSum_def, Finset.range_one, Finset.sum_singleton]
  simp only [Int.natCast_zero, sub_zero, zero_add, pow_one]
  split_ifs <;> norm_num

private lemma variance_dyadicOneTwo_le (p : ℝ≥0) (hp : p ≤ 1) (n : ℕ)
    (hX : ∀ t ω, (dyadicWindowProcessEuc 1 2 1 t ω).1 ∈ unitIntervalEuc) :
    ∫ ω, (∑ i ∈ Finset.range n,
      (|clipRampEucBCF 1 ⟨(dyadicWindowProcessEuc 1 2 1 (i + 1 : ℤ) ω).1, hX _ ω⟩ -
          (dyadicWindowProcessEuc 1 2 1 (i + 1 : ℤ) ω).2| -
        populationRisk (dyadicWindowProcessEuc 1 2 1) (twoSidedBernoulliMeasure p hp)
          (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF 1) hX)) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) ≤
      (n : ℝ) * (p : ℝ) := by
  let P := twoSidedBernoulliMeasure p hp
  let Z := dyadicWindowProcessEuc 1 2 1
  have hpop : populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF 1) hX = 1 - (p : ℝ) := by
    have h :=
      populationRisk_dyadicWindowProcessEuc_clipRamp p hp le_rfl (by norm_num : (0 : ℝ) < 2) hX
    have h1 : (2 : ℝ) * (2 : ℝ)⁻¹ ^ 1 = 1 := by norm_num
    rwa [h1, pow_one] at h
  let U : ℕ → (ℤ → Bool) → ℝ := fun i ω ↦
    (if ω (i + 1 : ℤ) = false then (1 : ℝ) else 0) - (1 - (p : ℝ))
  have hU_eq : ∀ (i : ℕ) ω,
      |clipRampEucBCF 1 ⟨(Z (i + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i + 1 : ℤ) ω).2| -
        populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF 1) hX = U i ω := by
    intro i ω
    rw [hpop]
    simp only [U, clipRampEucBCF_apply, Z, dyadicWindowProcessEuc_apply_fst_zero,
      dyadicWindowProcessEuc_apply_snd, dyadicOneTwo_sum_eq]
    cases hωb : ω (i + 1 : ℤ)
    · simp
    · simp
  have hU_meas : ∀ i, Measurable (U i) := fun i ↦
    ((measurable_of_countable (fun b : Bool ↦ if b = false then (1 : ℝ) else 0)).comp
      (measurable_pi_apply (i + 1 : ℤ))).sub measurable_const
  have hU_bd : ∀ i ω, |U i ω| ≤ 1 := fun i ω ↦ by
    have hp1 : (p : ℝ) ≤ 1 := NNReal.coe_le_one.mpr hp
    dsimp [U]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [p.coe_nonneg]
  have hU_int : ∀ i, Integrable (U i) P := fun i ↦
    Integrable.of_bound (hU_meas i).aestronglyMeasurable 1 (ae_of_all _ (hU_bd i))
  have hU_mean : ∀ i, ∫ ω, U i ω ∂P = 0 := fun i ↦ by
    let E : Set (ℤ → Bool) := {ω | ∀ j ∈ ({(i + 1 : ℤ)} : Finset ℤ), ω j = false}
    have hE_meas : MeasurableSet E := by
      rw [show E = (fun ω : ℤ → Bool ↦ ω (i + 1 : ℤ)) ⁻¹' {false} by ext ω; simp [E]]
      exact (measurable_pi_apply (i + 1 : ℤ)) (measurableSet_singleton false)
    have hE_eq : ∀ ω, (if ω (i + 1 : ℤ) = false then (1 : ℝ) else 0) =
        E.indicator (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω (i + 1 : ℤ) = false
      · have hmem : ω ∈ E := by simp [E, hω]
        rw [Set.indicator_of_mem hmem]
        simp [hω]
      · have hnmem : ω ∉ E := by simp [E, hω]
        rw [Set.indicator_of_notMem hnmem]
        simp [hω]
    have hP_E : P.real E = 1 - (p : ℝ) := by
      have h := twoSidedBernoulliMeasure_real_forall_false p hp {(i + 1 : ℤ)}
      simpa only [Finset.card_singleton, pow_one] using h
    have hint1 : Integrable (fun ω ↦ if ω (i + 1 : ℤ) = false then (1 : ℝ) else 0) P :=
      Integrable.of_bound
        ((measurable_of_countable (fun b : Bool ↦ if b = false then (1 : ℝ) else 0)).comp
          (measurable_pi_apply (i + 1 : ℤ))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by split_ifs <;> norm_num)
    have hI1 : ∫ ω, (if ω (i + 1 : ℤ) = false then (1 : ℝ) else 0) ∂P = 1 - (p : ℝ) := by
      simp_rw [hE_eq, integral_indicator_const (1 : ℝ) hE_meas, smul_eq_mul, mul_one, hP_E]
    have hU_fn : ∀ ω, U i ω = (if ω (i + 1 : ℤ) = false then (1 : ℝ) else 0) - (1 - (p : ℝ)) :=
      fun _ ↦ rfl
    simp_rw [hU_fn]
    rw [integral_sub hint1 (integrable_const _), hI1, integral_const, probReal_univ,
      one_smul, sub_self]
  have hU_ind : ProbabilityTheory.iIndepFun U P := by
    have hind := TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℤ ↦ bernoulliBoolMeasure p hp)
    let φ : ℕ → ℤ := fun i ↦ (i + 1 : ℤ)
    have hφ : Function.Injective φ := fun a b hab ↦ by dsimp [φ] at hab; omega
    have hind_nat := hind.precomp hφ
    let f : ℕ → Bool → ℝ := fun _ b ↦ (if b = false then (1 : ℝ) else 0) - (1 - (p : ℝ))
    rw [show P = Measure.infinitePi (fun _ : ℤ ↦ bernoulliBoolMeasure p hp) from
      twoSidedBernoulliMeasure_def p hp]
    exact hind_nat.comp f fun i ↦ measurable_of_countable (f i)
  have hU_mem2 : ∀ i, MemLp (U i) 2 P := fun i ↦
    MemLp.of_bound (hU_meas i).aestronglyMeasurable 1 (ae_of_all _ (hU_bd i))
  have hint_sq : ∀ i j, Integrable (fun ω ↦ U i ω * U j ω) P := fun i j ↦
    (hU_mem2 i).integrable_mul (hU_mem2 j)
  have hint_sum : ∀ (S : Finset ℕ) (g : ℕ → (ℤ → Bool) → ℝ),
      (∀ i ∈ S, Integrable (g i) P) →
      Integrable (fun ω ↦ ∑ i ∈ S, g i ω) P ∧
        ∫ ω, ∑ i ∈ S, g i ω ∂P = ∑ i ∈ S, ∫ ω, g i ω ∂P := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨h1, h2⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have ha_int := hg a (Finset.mem_insert_self _ _)
      refine ⟨(ha_int.add h1).congr (ae_of_all _ fun ω ↦ by simp [Finset.sum_insert ha]), ?_⟩
      simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int h1, h2]
  have h_eq_sum : ∫ ω, (∑ i ∈ Finset.range n,
      (|clipRampEucBCF 1 ⟨(Z (i + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i + 1 : ℤ) ω).2| -
        populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF 1) hX)) ^ 2 ∂P =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ ω, U i ω * U j ω ∂P := by
    have hpt : ∀ ω, (∑ i ∈ Finset.range n,
        (|clipRampEucBCF 1 ⟨(Z (i + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i + 1 : ℤ) ω).2| -
          populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF 1) hX)) ^ 2 =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, U i ω * U j ω := fun ω ↦ by
      simp_rw [hU_eq, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hpt]
    rw [(hint_sum (Finset.range n) _ fun i _ ↦ (hint_sum _ _ fun j _ ↦ hint_sq i j).1).2]
    exact Finset.sum_congr rfl fun i _ ↦ (hint_sum (Finset.range n) _ fun j _ ↦ hint_sq i j).2
  rw [h_eq_sum]
  have hoff : ∀ i j, i ≠ j → ∫ ω, U i ω * U j ω ∂P = 0 := fun i j hij ↦ by
    have hij_ind := hU_ind.indepFun hij
    have hm := hij_ind.integral_mul_eq_mul_integral (hU_int i).aestronglyMeasurable
      (hU_int j).aestronglyMeasurable
    rw [hU_mean i, hU_mean j, mul_zero] at hm
    simpa only [Pi.mul_apply] using hm
  have hdiag : ∀ i, ∫ ω, U i ω * U i ω ∂P ≤ (p : ℝ) := fun i ↦ by
    let E : Set (ℤ → Bool) := {ω | ∀ j ∈ ({(i + 1 : ℤ)} : Finset ℤ), ω j = false}
    have hE_meas : MeasurableSet E := by
      rw [show E = (fun ω : ℤ → Bool ↦ ω (i + 1 : ℤ)) ⁻¹' {false} by ext ω; simp [E]]
      exact (measurable_pi_apply (i + 1 : ℤ)) (measurableSet_singleton false)
    have hP_E : P.real E = 1 - (p : ℝ) := by
      have h := twoSidedBernoulliMeasure_real_forall_false p hp {(i + 1 : ℤ)}
      simpa only [Finset.card_singleton, pow_one] using h
    have hP_Ec : P.real Eᶜ = (p : ℝ) := by
      rw [measureReal_compl hE_meas, probReal_univ, hP_E]; ring
    have hpt : ∀ ω, U i ω * U i ω =
        E.indicator (fun _ ↦ (p : ℝ) ^ 2) ω + Eᶜ.indicator (fun _ ↦ (1 - (p : ℝ)) ^ 2) ω := by
      intro ω
      by_cases hω : ω ∈ E
      · have hf : ω (i + 1 : ℤ) = false := hω (i + 1 : ℤ) (Finset.mem_singleton_self _)
        rw [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
          add_zero]
        dsimp [U]; simp only [hf, ↓reduceIte]; ring
      · have hf : ω (i + 1 : ℤ) = true :=
          Bool.eq_true_of_not_eq_false fun h ↦ hω fun j hj ↦ by
            rw [Finset.mem_singleton] at hj; subst hj; exact h
        rw [Set.indicator_of_notMem hω, Set.indicator_of_mem hω, zero_add]
        dsimp [U]; simp only [hf, Bool.true_eq_false, ↓reduceIte]; ring
    simp_rw [hpt]
    rw [integral_add ((integrable_const _).indicator hE_meas)
      ((integrable_const _).indicator hE_meas.compl),
      integral_indicator_const _ hE_meas, integral_indicator_const _ hE_meas.compl,
      smul_eq_mul, smul_eq_mul, hP_E, hP_Ec]
    have hp1 : (p : ℝ) ≤ 1 := NNReal.coe_le_one.mpr hp
    calc (1 - (p : ℝ)) * (p : ℝ) ^ 2 + (p : ℝ) * (1 - (p : ℝ)) ^ 2
        = (p : ℝ) * (1 - (p : ℝ)) := by ring
      _ ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left (by linarith [p.coe_nonneg]) p.coe_nonneg
      _ = (p : ℝ) := mul_one _
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∫ ω, U i ω * U j ω ∂P
      = ∑ i ∈ Finset.range n, ∫ ω, U i ω * U i ω ∂P := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hij ↦ hoff i j hij.symm) (fun hi' ↦ absurd hi hi')]
    _ ≤ ∑ _i ∈ Finset.range n, (p : ℝ) := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (n : ℝ) * (p : ℝ) := by simp

/-- Refutation of Theorem 2 (`\label{th2}`, `L468--480`): even on
a fixed i.i.d. Bernoulli process (where $\epsilon_j = 0$ for all $j \ge 1$) satisfying
`(A1)`--`(A4)` and all standing assumptions, for every $C_3 > 0$ and every $\nu \in (0, 1]$, the
claimed bound fails for all sufficiently large $n$. -/
theorem th2_false :
    ∃ (P : Measure (ℤ → Bool))
      (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (𝒴 : Set ℝ)
      (H : Set (↥𝒳 →ᵇ ℝ)) (ℓ : ℝ → ℝ → ℝ)
      (Z : ℤ → (ℤ → Bool) → EuclideanSpace ℝ (Fin 1) × ℝ)
      (εwd : ℕ → ℝ) (KH Kl M L₁ L₂ μ Cε : ℝ)
      (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hH : ↥𝒳 →ᵇ ℝ) (hHat : ℕ → (ℤ → Bool) → ↥𝒳 →ᵇ ℝ),
      IsProbabilityMeasure P ∧ IsCompact 𝒳 ∧ 𝒳.Nontrivial ∧ H.Nontrivial ∧
      (∀ t ω, (Z t ω).2 ∈ 𝒴) ∧
      AssumptionA1 𝒳 𝒴 H KH ∧ AssumptionA2 𝒳 𝒴 H ℓ Kl M ∧
      AssumptionA3 Z P PsiChoice.kappa εwd L₁ L₂ μ ∧
      (∀ j ≥ 1, εwd j ≤ Cε * (j : ℝ) ^ (-2 : ℝ)) ∧
      AssumptionA4 1 𝒳 H (1 / 2) ∧
      IsTargetHypothesis Z P ℓ H hX hH ∧ (∀ m, IsEmpiricalTarget Z ℓ m H hX (hHat m)) ∧
      lossSupLip 𝒳 𝒴 H ℓ = 1 ∧ lossSupBound 𝒳 𝒴 H ℓ = M ∧
      (∀ r : ℝ≥0, 0 < r → Metric.coveringNumber r H ≠ ⊤) ∧
      ∀ C₃ : ℝ, 0 < C₃ → ∀ ν ∈ Set.Ioc (0 : ℝ) 1, ∃ N : ℕ, ∀ n ≥ N,
        ∃ ε : ℝ, 0 < ε ∧ ∃ Aₙ' : ℝ, 0 < Aₙ' ∧
          (∀ h ∈ H, ∫ ω, (∑ i ∈ Finset.range n,
            (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 -
              populationRisk Z P ℓ h hX)) ^ 2 ∂P ≤ Aₙ') ∧
          let L := lossSupLip 𝒳 𝒴 H ℓ
          let Bₙ' : ℝ := (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ) / Aₙ'
          C₃ * ((Metric.coveringNumber (ε / (4 * L)).toNNReal H).toNat : ℝ) *
            Real.exp (Real.log (Real.log (n : ℝ)) -
              ((n : ℝ) ^ 2 * ε ^ 2 / 4) / (Aₙ' + Bₙ' * ((n : ℝ) * ε / 2) ^ ν)) <
            P.real {ω | ∃ h ∈ H, ε < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω} := by
  let p : ℝ≥0 := 1 / 1000
  have hp : p ≤ 1 := by rw [← NNReal.coe_le_coe]; norm_num [p]
  let Z := dyadicWindowProcessEuc 1 2 1
  have hX : ∀ t ω, (Z t ω).1 ∈ unitIntervalEuc := fun t ω ↦ by
    rw [mem_unitIntervalEuc_iff, dyadicWindowProcessEuc_apply_fst_zero, dyadicOneTwo_sum_eq]
    split_ifs <;> norm_num
  have hs := dyadicClip_standing p hp le_rfl (by norm_num : (0 : ℝ) < 2) le_rfl hX
  rcases hs with ⟨hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hA4, ⟨hH, hT⟩, hE, hL, hM, hCov⟩
  let h₁ := clipRampEucBCF (2 * (2 : ℝ)⁻¹ ^ 1)
  let h₂ := constEucBCF (1 / 2)
  have hh₁_eq : h₁ = clipRampEucBCF 1 := by
    dsimp [h₁]
    norm_num
  have hεwd_le : ∀ j : ℕ, 1 ≤ j →
      (if j < 1 then 2 * (2 : ℝ) ^ 2 * (2 : ℝ)⁻¹ ^ j else 0) ≤ 0 * (j : ℝ) ^ (-2 : ℝ) :=
    fun j hj ↦ by
      have hj_not : ¬ j < 1 := by omega
      simp [hj_not]
  refine ⟨_, unitIntervalEuc, Set.Icc 0 1, dyadicClipH 1 2, fun y₁ y₂ ↦ |y₁ - y₂|, Z,
    _, 1 / (2 * (2 : ℝ)⁻¹ ^ 1), 1, 1, 4 * 2 ^ 2, 2, 1, 0, hX, hH, fun m ↦ (hE m).choose,
    hP, hK, hXn, hHn, hY, hA1, hA2, hA3, hεwd_le, hA4, hT, fun m ↦ (hE m).choose_spec,
    hL, hM, hCov, ?_⟩
  intro C₃ hC₃ ν hν
  refine ⟨max (2 ^ 168) (Nat.ceil (2 * C₃) + 1), fun n hn ↦ ?_⟩
  have hn168 : 2 ^ 168 ≤ n := le_trans (le_max_left _ _) hn
  have hnC3 : Nat.ceil (2 * C₃) + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by
    have : 4 ≤ 2 ^ 168 := by norm_num
    exact_mod_cast this.trans hn168
  let Aₙ' : ℝ := (n : ℝ) / 1000
  have hAₙ'_pos : 0 < Aₙ' := by positivity
  have hvar : ∀ h ∈ dyadicClipH 1 2, ∫ ω, (∑ i ∈ Finset.range n,
      (|h ⟨(Z (i + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i + 1 : ℤ) ω).2| -
        populationRisk Z (twoSidedBernoulliMeasure p hp) (fun y₁ y₂ ↦ |y₁ - y₂|) h hX)) ^ 2
        ∂(twoSidedBernoulliMeasure p hp) ≤ Aₙ' := by
    rintro h (rfl | hh)
    · dsimp only [h₁] at hh₁_eq
      rw [hh₁_eq]
      exact (variance_dyadicOneTwo_le p hp n hX).trans_eq (by dsimp [Aₙ', p]; ring)
    · rw [Set.mem_singleton_iff] at hh; subst hh
      have hpop₂ : populationRisk Z (twoSidedBernoulliMeasure p hp)
          (fun y₁ y₂ ↦ |y₁ - y₂|) h₂ hX = 1 / 2 := by
        rw [populationRisk_def]; simp [h₂, Z]; norm_num
      have hzero : ∫ ω, (∑ i ∈ Finset.range n,
          (|h₂ ⟨(Z (i + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i + 1 : ℤ) ω).2| -
            populationRisk Z (twoSidedBernoulliMeasure p hp)
              (fun y₁ y₂ ↦ |y₁ - y₂|) h₂ hX)) ^ 2
            ∂(twoSidedBernoulliMeasure p hp) = 0 := by
        rw [hpop₂]
        have hpt : ∀ ω, (∑ i ∈ Finset.range n,
            (|h₂ ⟨(Z (i + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i + 1 : ℤ) ω).2| - 1 / 2)) ^ 2 = 0 :=
          fun ω ↦ by simp [h₂, Z]; norm_num
        simp_rw [hpt]
        simp
      rw [hzero]; positivity
  let Bₙ' : ℝ := (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ) / Aₙ'
  have hlog_bd : Real.log (n : ℝ) ≤ 8 * (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hr : 0 < (n : ℝ) ^ (1 / 8 : ℝ) := by positivity
    have h1 := Real.log_le_sub_one_of_pos hr
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hn_eighth : (2000000 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) := by
    have hpow168 : (2 ^ 21 : ℝ) ^ (8 : ℕ) ≤ (n : ℝ) := by
      have : (2 ^ 21 : ℕ) ^ 8 ≤ n := by
        calc (2 ^ 21 : ℕ) ^ 8 = 2 ^ (21 * 8) := (pow_mul 2 21 8).symm
          _ = 2 ^ 168 := by norm_num
          _ ≤ n := hn168
      exact_mod_cast this
    have hroot := Real.rpow_le_rpow (by positivity) hpow168 (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [← Real.rpow_natCast (2 ^ 21 : ℝ) 8, ← Real.rpow_mul (by norm_num),
      show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num, Real.rpow_one] at hroot
    calc (2000000 : ℝ) ≤ (2 ^ 21 : ℝ) := by norm_num
      _ ≤ (n : ℝ) ^ (1 / 8 : ℝ) := hroot
  have hnu_pow : ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν ≤ (n : ℝ) / 4 := by
    have hbase : 1 ≤ (n : ℝ) * (1 / 2 : ℝ) / 2 := by linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hbase hν.2
    rw [Real.rpow_one] at h1
    linarith
  have hB_term : Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν ≤ Aₙ' := by
    have hB_nn : 0 ≤ Bₙ' := by
      dsimp [Bₙ']
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hAₙ'_pos.le
    calc Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν
        ≤ Bₙ' * ((n : ℝ) / 4) := mul_le_mul_of_nonneg_left hnu_pow hB_nn
      _ = (n : ℝ) ^ (3 / 4 : ℝ) * Real.log (n : ℝ) * 250 := by
          dsimp [Bₙ', Aₙ']; field_simp; ring
      _ ≤ (n : ℝ) ^ (3 / 4 : ℝ) * (8 * (n : ℝ) ^ (1 / 8 : ℝ)) * 250 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
            (by norm_num)
      _ = 2000 * (n : ℝ) ^ (7 / 8 : ℝ) := by
          have : (n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) = (n : ℝ) ^ (7 / 8 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
          linarith
      _ ≤ ((n : ℝ) ^ (1 / 8 : ℝ) / 1000) * (n : ℝ) ^ (7 / 8 : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          linarith [hn_eighth]
      _ = Aₙ' := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hn_pos,
            show (1 / 8 : ℝ) + 7 / 8 = 1 by norm_num, Real.rpow_one]
  have hden_le : Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν ≤ (n : ℝ) / 500 := by
    dsimp [Aₙ'] at hB_term ⊢; linarith
  have hratio_ge : (31 : ℝ) * (n : ℝ) ≤ ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
      (Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν) := by
    have hden_pos : 0 < Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν := by
      have hB_nn : 0 ≤ Bₙ' := by
        dsimp [Bₙ']
        exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) hAₙ'_pos.le
      exact add_pos_of_pos_of_nonneg hAₙ'_pos (mul_nonneg hB_nn (by positivity))
    calc (31 : ℝ) * (n : ℝ) ≤ ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) / ((n : ℝ) / 500) := by
          have : ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) / ((n : ℝ) / 500) = 125 / 4 * (n : ℝ) := by
            field_simp; ring
          rw [this]; linarith
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hexp_split : Real.exp (Real.log (Real.log (n : ℝ)) -
      ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) / (Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν)) =
      Real.log (n : ℝ) * Real.exp (-(((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
        (Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν))) := by
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      refine Real.log_pos (by linarith)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hlog_pos]
  let P := twoSidedBernoulliMeasure p hp
  have hLHS : ((p : ℝ) ^ n : ℝ) ≤ P.real {ω | ∃ h ∈ dyadicClipH 1 2,
      (1 / 2 : ℝ) < populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) h hX -
        empiricalRisk Z (fun y₁ y₂ ↦ |y₁ - y₂|) n h hX ω} := by
    let Eall : Set (ℤ → Bool) := {ω | ∀ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), ω j = true}
    have hcard : (Finset.Icc (1 : ℤ) (n : ℤ)).card = n := by rw [Int.card_Icc]; omega
    have hP_E : P.real Eall = (p : ℝ) ^ n := by
      rw [show P = twoSidedBernoulliMeasure p hp from rfl,
        twoSidedBernoulliMeasure_real_forall_true, hcard]
    have hsub : Eall ⊆ {ω | ∃ h ∈ dyadicClipH 1 2,
        (1 / 2 : ℝ) < populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) h hX -
          empiricalRisk Z (fun y₁ y₂ ↦ |y₁ - y₂|) n h hX ω} := by
      intro ω hω
      refine ⟨h₁, Or.inl rfl, ?_⟩
      have hpop : (9 / 10 : ℝ) ≤ populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) h₁ hX := by
        rw [hh₁_eq]
        have h := populationRisk_dyadicWindowProcessEuc_clipRamp p hp le_rfl
          (by norm_num : (0 : ℝ) < 2) hX
        rw [show (2 : ℝ) * (2 : ℝ)⁻¹ ^ 1 = 1 by norm_num, pow_one] at h
        change (9 / 10 : ℝ) ≤ populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) (clipRampEucBCF 1) hX
        rw [h]
        norm_num [p]
      have hemp : empiricalRisk Z (fun y₁ y₂ ↦ |y₁ - y₂|) n h₁ hX ω = 0 := by
        rw [empiricalRisk_apply]
        have hzero : ∀ i : Fin n,
            |h₁ ⟨(Z (i.val + 1 : ℤ) ω).1, hX _ ω⟩ - (Z (i.val + 1 : ℤ) ω).2| = 0 := fun i ↦ by
          have hi : ω (i.val + 1 : ℤ) = true := hω _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp only [h₁, clipRampEucBCF_apply, Z, dyadicWindowProcessEuc_apply_fst_zero,
            dyadicWindowProcessEuc_apply_snd, dyadicOneTwo_sum_eq]
          rw [show (2 : ℝ) * (2 : ℝ)⁻¹ ^ 1 = 1 by norm_num, hi]
          simp only [↓reduceIte]
          rw [clipRamp_eq_one_of_le one_pos le_rfl]
          norm_num
        simp [hzero]
      change (1 / 2 : ℝ) < populationRisk Z P (fun y₁ y₂ ↦ |y₁ - y₂|) h₁ hX -
        empiricalRisk Z (fun y₁ y₂ ↦ |y₁ - y₂|) n h₁ hX ω
      rw [hemp, sub_zero]; linarith
    rw [← hP_E]
    exact measureReal_mono hsub (measure_ne_top P _)
  have hcov_le : ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
      (dyadicClipH 1 2)).toNat : ℝ) ≤ 2 := by
    have hle := coveringNumber_twoPoint_le_two ((1 / 2 : ℝ) / (4 * 1)).toNNReal h₁ h₂
    exact_mod_cast ENat.toNat_le_of_le_natCast hle
  have hRHS_lt : C₃ * ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
      (dyadicClipH 1 2)).toNat : ℝ) *
      Real.exp (Real.log (Real.log (n : ℝ)) -
        ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) / (Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν)) <
      (p : ℝ) ^ n := by
    rw [hexp_split]
    have h2C3 : 2 * C₃ ≤ (n : ℝ) := by
      have : 2 * C₃ ≤ (Nat.ceil (2 * C₃) : ℝ) := Nat.le_ceil _
      have hcast : (Nat.ceil (2 * C₃) + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnC3
      linarith
    have h2C3_exp : 2 * C₃ ≤ Real.exp (n : ℝ) :=
      h2C3.trans (by linarith [Real.add_one_le_exp (n : ℝ)])
    have hlog_exp : Real.log (n : ℝ) ≤ Real.exp (n : ℝ) := by
      have h1 : Real.log (n : ℝ) ≤ (n : ℝ) - 1 := Real.log_le_sub_one_of_pos hn_pos
      linarith [Real.add_one_le_exp (n : ℝ)]
    have hcov_pos : 0 ≤ ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
        (dyadicClipH 1 2)).toNat : ℝ) := Nat.cast_nonneg _
    have hexp_le : Real.exp (-(((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
        (Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν))) ≤ Real.exp (-31 * (n : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      linarith
    have hp_ge : Real.exp (-10 * (n : ℝ)) ≤ (p : ℝ) ^ n := by
      have h := exp_neg_mul_le_of_base (a := (1000 : ℝ)) (by norm_num) 10 n (by norm_num)
      simpa [p, inv_pow, ← neg_mul] using h
    calc C₃ * ((Metric.coveringNumber ((1 / 2 : ℝ) / (4 * 1)).toNNReal
            (dyadicClipH 1 2)).toNat : ℝ) *
            (Real.log (n : ℝ) * Real.exp (-(((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 / 4) /
              (Aₙ' + Bₙ' * ((n : ℝ) * (1 / 2 : ℝ) / 2) ^ ν))))
        ≤ (C₃ * 2) * (Real.exp (n : ℝ) * Real.exp (-31 * (n : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcov_le hC₃.le)
            (mul_le_mul hlog_exp hexp_le (Real.exp_pos _).le (Real.exp_pos _).le)
            (by positivity) (by positivity)
      _ ≤ Real.exp (n : ℝ) * (Real.exp (n : ℝ) * Real.exp (-31 * (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = Real.exp (-29 * (n : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ < Real.exp (-10 * (n : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ (p : ℝ) ^ n := hp_ge
  refine ⟨1 / 2, by norm_num, Aₙ', hAₙ'_pos, hvar, ?_⟩
  rw [hL]
  exact hRHS_lt.trans_le hLHS

end Th2Refutation

end Papers.arxiv_2210_00088
