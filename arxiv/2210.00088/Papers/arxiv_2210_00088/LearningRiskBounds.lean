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

public import PaperLib.Probability.Ergodic.StationaryProcess
public import Papers.arxiv_2210_00088.Defs

import Mathlib.Analysis.PSeries

/-!
# Sound Learning Bounds, ERM Consistency, and Partial-Sum Variance Bounds

Formalizes the mathematically sound results from Sections 2--3.1 of Diop and Kengne,
"Statistical learning for $\psi$-weakly dependent processes" (`arXiv:2210.00088`, CC BY 4.0):

- Equivalence between `Metric.coveringNumber` and the paper's finite-cover infimum, exact
  bounds on `lossSupLip` under `(A1)`--`(A2)`, `AssumptionA2` for absolute loss and the
  repaired Lipschitz constant `4 * B_Y` for squared loss, and composition Lipschitzness.
- Weak-dependence modulus hierarchy ($\eta \le \theta$, $\eta \le \lambda$, $\kappa \le \lambda$).
- Covering-union bound step, deterministic ERM excess-risk decomposition, two-sided to
  one-sided ergodic process bridge, ERM consistency under finite covering numbers, and the
  uniform $\mathcal{O}(n)$ partial-sum variance bound proved via
  McShane--Whitney extension and weak dependence.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `coveringNumber_eq_paperInf`, `lossSupLip_nonneg`, `lossSupLip_le`, `exampl_loss_abs_satA2`,
  `exampl_loss_sq_satA2_repaired`, `lipschitz_loss_comp`: Section 2 covering and loss bounds.
- `isPsiWeaklyDependent_eta_of_theta`, `isPsiWeaklyDependent_lambda_of_eta`,
  `isPsiWeaklyDependent_lambda_of_kappa`: weak-dependence comparisons.
- `covering_union_bound_step`, `erm_excess_risk_le_two_sup`,
  `IsTwoSidedStationary.identDistrib_coord`, `twoSidedErgodic_restrictPos_isErgodicProcess`,
  `erm_consistency_of_finite_covering`, `bound_var_fast`: ERM consistency and variance bound.

## Source correspondence

Corresponds to `Stat_learn_weak_dep_v28_bis.tex`:
- Section 2 (`def_L`, `exampl_loss` repaired constant, L339).
- Section 3.1 (L433--461, `\label{bound_var_fast}` L484--489, L493, L937, L962--1002).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2210_00088

section CoveringAndLossLemmas

variable {EX EY : Type*} [PseudoMetricSpace EX] [NormedAddCommGroup EY]

/-- Equivalence between `Metric.coveringNumber` and the infimum over nonempty finite covers
contained in `H` used in Section 2 of the paper. -/
theorem coveringNumber_eq_paperInf {𝒳 : Set EX} {H : Set (↥𝒳 →ᵇ EY)} (hH : H.Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Metric.coveringNumber ε.toNNReal H =
      ⨅ (m : ℕ) (_ : 1 ≤ m ∧ ∃ c : Fin m → (↥𝒳 →ᵇ EY),
        (∀ i, c i ∈ H) ∧ ∀ h ∈ H, ∃ i, ‖h - c i‖ ≤ ε), (m : ℕ∞) := by
  have hcoe : ((ε.toNNReal : ℝ≥0) : ℝ) = ε := Real.coe_toNNReal ε hε
  refine le_antisymm ?_ ?_
  · refine le_iInf fun m ↦ le_iInf fun ⟨_, c, hc_mem, hc_cov⟩ ↦ ?_
    have hsub : Set.range c ⊆ H := Set.range_subset_iff.mpr hc_mem
    have hcov : Metric.IsCover ε.toNNReal H (Set.range c) := by
      intro h hh
      obtain ⟨i, hi⟩ := hc_cov h hh
      refine ⟨c i, ⟨i, rfl⟩, ?_⟩
      change edist h (c i) ≤ (ε.toNNReal : ℝ≥0∞)
      rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal, hcoe]
      exact ENNReal.ofReal_le_ofReal hi
    calc Metric.coveringNumber ε.toNNReal H
        ≤ (Set.range c).encard := hcov.coveringNumber_le_encard hsub
      _ ≤ (m : ℕ∞) := by
          rw [← Set.image_univ]
          exact (Set.encard_image_le c Set.univ).trans_eq (by simp)
  · by_cases htop : Metric.coveringNumber ε.toNNReal H = ⊤
    · simp [htop]
    obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ :=
      Metric.exists_set_encard_eq_coveringNumber htop
    have hC_ne : C.Nonempty := hC_cov.nonempty hH
    have hm_pos : 0 < C.ncard := (Set.ncard_pos hC_fin).mpr hC_ne
    let F := hC_fin.toFinset
    have hF_card : F.card = C.ncard := by
      simpa [F] using (Set.ncard_eq_toFinset_card C hC_fin).symm
    let e : Fin C.ncard ≃ F :=
      (finCongr hF_card.symm).trans F.equivFin.symm
    let c : Fin C.ncard → (↥𝒳 →ᵇ EY) := fun i ↦ (e i).1
    have hc_mem : ∀ i, c i ∈ H := fun i ↦ hC_sub (hC_fin.mem_toFinset.mp (e i).2)
    have hc_cov : ∀ h ∈ H, ∃ i, ‖h - c i‖ ≤ ε := by
      intro h hh
      obtain ⟨y, hyC, hy⟩ := hC_cov hh
      have hyF : y ∈ F := hC_fin.mem_toFinset.mpr hyC
      refine ⟨e.symm ⟨y, hyF⟩, ?_⟩
      change ‖h - (e (e.symm ⟨y, hyF⟩)).1‖ ≤ ε
      rw [Equiv.apply_symm_apply, ← dist_eq_norm]
      have hed : edist h y ≤ (ε.toNNReal : ℝ≥0∞) := hy
      rw [edist_dist, ENNReal.ofReal_le_iff_le_toReal (by simp), ENNReal.coe_toReal, hcoe] at hed
      exact hed
    refine iInf_le_of_le C.ncard (iInf_le_of_le ⟨hm_pos, c, hc_mem, hc_cov⟩ ?_)
    rw [← hC_card, hC_fin.cast_ncard_eq]

/-- Nonnegativity of `lossSupLip`. -/
lemma lossSupLip_nonneg (𝒳 : Set EX) (𝒴 : Set EY) (H : Set (↥𝒳 →ᵇ EY)) (ℓ : EY → EY → ℝ) :
    0 ≤ lossSupLip 𝒳 𝒴 H ℓ := by
  rw [lossSupLip_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, _, _, _, rfl⟩
  exact div_nonneg (abs_nonneg _) (norm_nonneg _)

/-- Under `(A1)` and `(A2)`, `lossSupLip 𝒳 𝒴 H ℓ ≤ Kl` and `|ℓ(h₁(x), y) - ℓ(h₂(x), y)|` is
bounded by `lossSupLip 𝒳 𝒴 H ℓ * ‖h₁ - h₂‖`. -/
theorem lossSupLip_le {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {ℓ : EY → EY → ℝ}
    {KH Kl M : ℝ} (hA1 : AssumptionA1 𝒳 𝒴 H KH) (hA2 : AssumptionA2 𝒳 𝒴 H ℓ Kl M) :
    lossSupLip 𝒳 𝒴 H ℓ ≤ Kl ∧
      ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴,
        |ℓ (h₁ x) y - ℓ (h₂ x) y| ≤ lossSupLip 𝒳 𝒴 H ℓ * ‖h₁ - h₂‖ := by
  rw [assumptionA1_iff] at hA1
  rw [assumptionA2_iff] at hA2
  rcases hA1 with ⟨_, hHY, _, _⟩
  rcases hA2 with ⟨hKl_pos, _, _, hLip, _⟩
  have hpt : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴,
      |ℓ (h₁ x) y - ℓ (h₂ x) y| ≤ Kl * ‖h₁ - h₂‖ := by
    intro h₁ hh₁ h₂ hh₂ x y hy
    have h1 := hLip (h₁ x) (hHY h₁ hh₁ x) y hy (h₂ x) (hHY h₂ hh₂ x) y hy
    simp only [sub_self, norm_zero, add_zero] at h1
    have hx : ‖h₁ x - h₂ x‖ ≤ ‖h₁ - h₂‖ := by
      simpa [sub_apply] using (h₁ - h₂).norm_coe_le_norm x
    exact h1.trans (mul_le_mul_of_nonneg_left hx hKl_pos.le)
  have hS_le : ∀ r ∈ {r : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ ≠ h₂ ∧ ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
      r = |ℓ (h₁ x) y - ℓ (h₂ x) y| / ‖h₁ - h₂‖}, r ≤ Kl := by
    rintro r ⟨h₁, hh₁, h₂, hh₂, hne, x, y, hy, rfl⟩
    have hpos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact (div_le_iff₀ hpos).mpr (hpt h₁ hh₁ h₂ hh₂ x y hy)
  refine ⟨?_, ?_⟩
  · rw [lossSupLip_def]
    exact Real.sSup_le hS_le hKl_pos.le
  · intro h₁ hh₁ h₂ hh₂ x y hy
    by_cases heq : h₁ = h₂
    · subst heq; simp
    · have hpos : 0 < ‖h₁ - h₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hmem : |ℓ (h₁ x) y - ℓ (h₂ x) y| / ‖h₁ - h₂‖ ∈
          {r : ℝ | ∃ h₁ ∈ H, ∃ h₂ ∈ H, h₁ ≠ h₂ ∧ ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
            r = |ℓ (h₁ x) y - ℓ (h₂ x) y| / ‖h₁ - h₂‖} :=
        ⟨h₁, hh₁, h₂, hh₂, heq, x, y, hy, rfl⟩
      have hle : |ℓ (h₁ x) y - ℓ (h₂ x) y| / ‖h₁ - h₂‖ ≤ lossSupLip 𝒳 𝒴 H ℓ := by
        rw [lossSupLip_def]
        exact le_csSup ⟨Kl, hS_le⟩ hmem
      exact (div_le_iff₀ hpos).mp hle

/-- The absolute-norm loss `ℓ(y₁, y₂) = ‖y₁ - y₂‖` satisfies `(A2)` with `Kl = 1` and
`M = 2 * R` when `𝒴` is bounded by `R`. -/
theorem exampl_loss_abs_satA2 {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {R : ℝ}
    (h𝒴 : ∀ y ∈ 𝒴, ‖y‖ ≤ R) (hHY : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴) :
    AssumptionA2 𝒳 𝒴 H (fun y₁ y₂ ↦ ‖y₁ - y₂‖) 1 (2 * R) := by
  rw [assumptionA2_iff]
  refine ⟨by norm_num, fun _ _ _ _ ↦ norm_nonneg _, ⟨2 * R, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩, ?_, ?_⟩
  · rw [abs_of_nonneg (norm_nonneg _)]
    calc ‖y₁ - y₂‖ ≤ ‖y₁‖ + ‖y₂‖ := norm_sub_le y₁ y₂
      _ ≤ R + R := add_le_add (h𝒴 y₁ hy₁) (h𝒴 y₂ hy₂)
      _ = 2 * R := by ring
  · intro y₁ _ y₂ _ y₁' _ y₂' _
    calc |‖y₁ - y₂‖ - ‖y₁' - y₂'‖|
        ≤ ‖(y₁ - y₂) - (y₁' - y₂')‖ := abs_norm_sub_norm_le _ _
      _ = ‖(y₁ - y₁') - (y₂ - y₂')‖ := by abel_nf
      _ ≤ ‖y₁ - y₁'‖ + ‖y₂ - y₂'‖ := norm_sub_le _ _
      _ = 1 * (‖y₁ - y₁'‖ + ‖y₂ - y₂'‖) := (one_mul _).symm
  · intro h hh x y hy
    rw [abs_of_nonneg (norm_nonneg _)]
    calc ‖h x - y‖ ≤ ‖h x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (h𝒴 (h x) (hHY h hh x)) (h𝒴 y hy)
      _ = 2 * R := by ring

/-- Sharp repair of `exampl_loss`: the squared-norm loss `ℓ(y₁, y₂) = ‖y₁ - y₂‖^2` satisfies
`(A2)` with `Kl = 4 * B_Y` and `M = 4 * B_Y^2` when `‖y‖ ≤ B_Y` on `𝒴` (`0 < B_Y`). -/
theorem exampl_loss_sq_satA2_repaired {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {B_Y : ℝ}
    (hB : 0 < B_Y) (h𝒴 : ∀ y ∈ 𝒴, ‖y‖ ≤ B_Y) (hHY : ∀ h ∈ H, ∀ x : ↥𝒳, h x ∈ 𝒴) :
    AssumptionA2 𝒳 𝒴 H (fun y₁ y₂ ↦ ‖y₁ - y₂‖ ^ 2) (4 * B_Y) (4 * B_Y ^ 2) := by
  have hdiff : ∀ y₁ ∈ 𝒴, ∀ y₂ ∈ 𝒴, ‖y₁ - y₂‖ ≤ 2 * B_Y := fun y₁ hy₁ y₂ hy₂ ↦
    (norm_sub_le y₁ y₂).trans (by linarith [h𝒴 y₁ hy₁, h𝒴 y₂ hy₂])
  rw [assumptionA2_iff]
  refine ⟨by positivity, fun _ _ _ _ ↦ sq_nonneg _, ⟨4 * B_Y ^ 2, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩,
    ?_, ?_⟩
  · rw [abs_of_nonneg (sq_nonneg _)]
    calc ‖y₁ - y₂‖ ^ 2 ≤ (2 * B_Y) ^ 2 := by nlinarith [norm_nonneg (y₁ - y₂), hdiff y₁ hy₁ y₂ hy₂]
      _ = 4 * B_Y ^ 2 := by ring
  · intro y₁ hy₁ y₂ hy₂ y₁' hy₁' y₂' hy₂'
    have hfac : |‖y₁ - y₂‖ ^ 2 - ‖y₁' - y₂'‖ ^ 2| =
        |‖y₁ - y₂‖ - ‖y₁' - y₂'‖| * (‖y₁ - y₂‖ + ‖y₁' - y₂'‖) := by
      rw [sq_sub_sq, mul_comm, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖y₁ - y₂‖ - ‖y₁' - y₂'‖| ≤ ‖y₁ - y₁'‖ + ‖y₂ - y₂'‖ := by
      calc |‖y₁ - y₂‖ - ‖y₁' - y₂'‖|
          ≤ ‖(y₁ - y₂) - (y₁' - y₂')‖ := abs_norm_sub_norm_le _ _
        _ = ‖(y₁ - y₁') - (y₂ - y₂')‖ := by abel_nf
        _ ≤ ‖y₁ - y₁'‖ + ‖y₂ - y₂'‖ := norm_sub_le _ _
    have h2 : ‖y₁ - y₂‖ + ‖y₁' - y₂'‖ ≤ 4 * B_Y := by
      linarith [hdiff y₁ hy₁ y₂ hy₂, hdiff y₁' hy₁' y₂' hy₂']
    rw [hfac, mul_comm]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  · intro h hh x y hy
    rw [abs_of_nonneg (sq_nonneg _)]
    calc ‖h x - y‖ ^ 2 ≤ (2 * B_Y) ^ 2 := by
          nlinarith [norm_nonneg (h x - y), hdiff (h x) (hHY h hh x) y hy]
      _ = 4 * B_Y ^ 2 := by ring

/-- Under `(A1)` and `(A2)`, the composed loss `(x, y) ↦ ℓ(h(x), y)` is
`Kl * (KH + 1)`-Lipschitz on `𝒳 × 𝒴` with respect to the $\ell^1$ metric. -/
theorem lipschitz_loss_comp {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {ℓ : EY → EY → ℝ}
    {KH Kl M : ℝ} (hA1 : AssumptionA1 𝒳 𝒴 H KH) (hA2 : AssumptionA2 𝒳 𝒴 H ℓ Kl M)
    {h : ↥𝒳 →ᵇ EY} (hh : h ∈ H) {x₁ x₂ : ↥𝒳} {y₁ y₂ : EY} (hy₁ : y₁ ∈ 𝒴) (hy₂ : y₂ ∈ 𝒴) :
    |ℓ (h x₁) y₁ - ℓ (h x₂) y₂| ≤ Kl * (KH + 1) * (dist x₁ x₂ + ‖y₁ - y₂‖) := by
  rw [assumptionA1_iff] at hA1
  rw [assumptionA2_iff] at hA2
  rcases hA1 with ⟨hKH_pos, hHY, hLipH, _⟩
  rcases hA2 with ⟨hKl_pos, _, _, hLipL, _⟩
  have h1 := hLipL (h x₁) (hHY h hh x₁) y₁ hy₁ (h x₂) (hHY h hh x₂) y₂ hy₂
  have hx : ‖h x₁ - h x₂‖ ≤ KH * dist x₁ x₂ := by
    rw [← dist_eq_norm]
    simpa [Real.coe_toNNReal KH hKH_pos.le] using (hLipH h hh).dist_le_mul x₁ x₂
  have hinner : ‖h x₁ - h x₂‖ + ‖y₁ - y₂‖ ≤ (KH + 1) * (dist x₁ x₂ + ‖y₁ - y₂‖) := by
    nlinarith [dist_nonneg (x := x₁) (y := x₂), norm_nonneg (y₁ - y₂), hKH_pos]
  exact (h1.trans (mul_le_mul_of_nonneg_left hinner hKl_pos.le)).trans_eq (by ring)

private lemma isPsiWeaklyDependent_mono {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {Z : ℤ → Ω → E} {P : Measure Ω} {ψ₁ ψ₂ : ℝ → ℝ → ℕ → ℕ → ℝ} {ε : ℕ → ℝ}
    (hmono : ∀ l₁ l₂ u v, 0 ≤ l₁ → 0 ≤ l₂ → ψ₁ l₁ l₂ u v ≤ ψ₂ l₁ l₂ u v)
    (h : IsPsiWeaklyDependent Z P ψ₁ ε) : IsPsiWeaklyDependent Z P ψ₂ ε := by
  rw [isPsiWeaklyDependent_def] at h ⊢
  rcases h with ⟨hanti, hnn, htend, hcov⟩
  refine ⟨hanti, hnn, htend, fun u v g₁ g₂ hg₁ hg₂ s t r hs ht hst ↦ ?_⟩
  refine (hcov u v g₁ g₂ hg₁ hg₂ s t r hs ht hst).trans ?_
  exact mul_le_mul_of_nonneg_right
    (hmono _ _ u v (l1TupleLip_nonneg g₁) (l1TupleLip_nonneg g₂)) (hnn r)

/-- $\theta$-weak dependence with modulus $\epsilon$ implies $\eta$-weak dependence with the same
modulus (`η ≤ θ`). -/
theorem isPsiWeaklyDependent_eta_of_theta {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {Z : ℤ → Ω → E} {P : Measure Ω} {ε : ℕ → ℝ}
    (h : IsPsiWeaklyDependent Z P PsiChoice.theta.psi ε) :
    IsPsiWeaklyDependent Z P PsiChoice.eta.psi ε :=
  isPsiWeaklyDependent_mono (fun l₁ _ u _ hl₁ _ ↦ by
    simp only [PsiChoice.psi_theta, PsiChoice.psi_eta]
    linarith [mul_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u) hl₁]) h

/-- $\eta$-weak dependence implies $\lambda$-weak dependence with the same modulus. -/
theorem isPsiWeaklyDependent_lambda_of_eta {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {Z : ℤ → Ω → E} {P : Measure Ω} {ε : ℕ → ℝ}
    (h : IsPsiWeaklyDependent Z P PsiChoice.eta.psi ε) :
    IsPsiWeaklyDependent Z P PsiChoice.lambda.psi ε :=
  isPsiWeaklyDependent_mono (fun l₁ l₂ u v hl₁ hl₂ ↦ by
    simp only [PsiChoice.psi_eta, PsiChoice.psi_lambda]
    linarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u) (Nat.cast_nonneg v))
      (mul_nonneg hl₁ hl₂)]) h

/-- $\kappa$-weak dependence implies $\lambda$-weak dependence with the same modulus. -/
theorem isPsiWeaklyDependent_lambda_of_kappa {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {Z : ℤ → Ω → E} {P : Measure Ω} {ε : ℕ → ℝ}
    (h : IsPsiWeaklyDependent Z P PsiChoice.kappa.psi ε) :
    IsPsiWeaklyDependent Z P PsiChoice.lambda.psi ε :=
  isPsiWeaklyDependent_mono (fun l₁ l₂ u v hl₁ hl₂ ↦ by
    simp only [PsiChoice.psi_kappa, PsiChoice.psi_lambda]
    linarith [mul_nonneg (Nat.cast_nonneg u : (0 : ℝ) ≤ u) hl₁,
      mul_nonneg (Nat.cast_nonneg v : (0 : ℝ) ≤ v) hl₂]) h

end CoveringAndLossLemmas

section CoveringUnionAndConsistency

variable {EX EY : Type*} [PseudoMetricSpace EX] [NormedAddCommGroup EY]

private lemma abs_empiricalRisk_sub_le {Ω : Type*} {𝒳 : Set EX} {𝒴 : Set EY}
    {Z : ℤ → Ω → EX × EY} {ℓ : EY → EY → ℝ} {H : Set (↥𝒳 →ᵇ EY)} {L : ℝ} {n : ℕ}
    (hL : 0 ≤ L) (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hY : ∀ t ω, (Z t ω).2 ∈ 𝒴)
    (hLip : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴,
      |ℓ (h₁ x) y - ℓ (h₂ x) y| ≤ L * ‖h₁ - h₂‖)
    {h₁ h₂ : ↥𝒳 →ᵇ EY} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) (ω : Ω) :
    |empiricalRisk Z ℓ n h₁ hX ω - empiricalRisk Z ℓ n h₂ hX ω| ≤ L * ‖h₁ - h₂‖ := by
  rw [empiricalRisk_apply, empiricalRisk_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [mul_nonneg hL (norm_nonneg _)]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Finset.sum_sub_distrib]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n,
          (ℓ (h₁ ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩) (Z (i.val + 1 : ℤ) ω).2 -
           ℓ (h₂ ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩) (Z (i.val + 1 : ℤ) ω).2)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          |ℓ (h₁ ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩) (Z (i.val + 1 : ℤ) ω).2 -
           ℓ (h₂ ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩) (Z (i.val + 1 : ℤ) ω).2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (L * ‖h₁ - h₂‖) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
            (inv_nonneg.mpr hn_pos.le)
          exact hLip h₁ hh₁ h₂ hh₂ _ _ (hY (i.val + 1 : ℤ) ω)
      _ = L * ‖h₁ - h₂‖ := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

private lemma abs_populationRisk_sub_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {𝒳 : Set EX} {𝒴 : Set EY} {Z : ℤ → Ω → EX × EY}
    {ℓ : EY → EY → ℝ} {H : Set (↥𝒳 →ᵇ EY)} {L : ℝ}
    (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hY : ∀ t ω, (Z t ω).2 ∈ 𝒴)
    (hLip : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴,
      |ℓ (h₁ x) y - ℓ (h₂ x) y| ≤ L * ‖h₁ - h₂‖)
    (hInt : ∀ h ∈ H, Integrable (fun ω ↦ ℓ (h ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2) P)
    {h₁ h₂ : ↥𝒳 →ᵇ EY} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    |populationRisk Z P ℓ h₁ hX - populationRisk Z P ℓ h₂ hX| ≤ L * ‖h₁ - h₂‖ := by
  rw [populationRisk_def, populationRisk_def, ← integral_sub (hInt h₁ hh₁) (hInt h₂ hh₂)]
  have hbound : ∀ ω, |ℓ (h₁ ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 -
      ℓ (h₂ ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2| ≤ L * ‖h₁ - h₂‖ :=
    fun ω ↦ hLip h₁ hh₁ h₂ hh₂ _ _ (hY 0 ω)
  have hnorm : ‖∫ ω, ℓ (h₁ ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 -
      ℓ (h₂ ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 ∂P‖ ≤ (L * ‖h₁ - h₂‖) * P.real Set.univ :=
    norm_integral_le_of_norm_le_const
      (Eventually.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using hbound ω)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hnorm

/-- Pointwise and measure-level covering-union bound (two-sided and one-sided): an empirical-risk
deviation exceeding `ε` on `H` forces a deviation of at least `ε / 2` on some cover center `c j`
when `c` covers `H` at radius `ε / (4 * L)`. -/
theorem covering_union_bound_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {𝒳 : Set EX} {𝒴 : Set EY} {Z : ℤ → Ω → EX × EY}
    {ℓ : EY → EY → ℝ} {H : Set (↥𝒳 →ᵇ EY)} {L ε : ℝ} {m n : ℕ} {c : Fin m → ↥𝒳 →ᵇ EY}
    (hε : 0 < ε) (hL : 0 < L)
    (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hY : ∀ t ω, (Z t ω).2 ∈ 𝒴)
    (hLip : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴,
      |ℓ (h₁ x) y - ℓ (h₂ x) y| ≤ L * ‖h₁ - h₂‖)
    (hInt : ∀ h ∈ H, Integrable (fun ω ↦ ℓ (h ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2) P)
    (hc_mem : ∀ j, c j ∈ H) (hc_cov : ∀ h ∈ H, ∃ j, ‖h - c j‖ ≤ ε / (4 * L)) :
    (∀ ω h, h ∈ H → ε < populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω →
      ∃ j : Fin m, ε / 2 ≤ populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω) ∧
    (∀ ω h, h ∈ H → ε < |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω| →
      ∃ j : Fin m, ε / 2 ≤ |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|) ∧
    P.real {ω | ∃ h ∈ H, ε < |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|} ≤
      ∑ j : Fin m,
        P.real {ω | ε / 2 ≤ |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|} := by
  have hdiff : ∀ ω h, h ∈ H → ∃ j : Fin m,
      |(populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω) -
        (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω)| ≤ ε / 2 := by
    intro ω h hh
    obtain ⟨j, hj⟩ := hc_cov h hh
    refine ⟨j, ?_⟩
    have hp := abs_populationRisk_sub_le P hX hY hLip hInt hh (hc_mem j)
    have he := abs_empiricalRisk_sub_le (n := n) hL.le hX hY hLip hh (hc_mem j) ω
    have hLmul : L * ‖h - c j‖ ≤ ε / 4 := by
      calc L * ‖h - c j‖ ≤ L * (ε / (4 * L)) := mul_le_mul_of_nonneg_left hj hL.le
        _ = ε / 4 := by field_simp [hL.ne']
    calc |(populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω) -
            (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω)|
        = |(populationRisk Z P ℓ h hX - populationRisk Z P ℓ (c j) hX) -
            (empiricalRisk Z ℓ n h hX ω - empiricalRisk Z ℓ n (c j) hX ω)| := by ring_nf
      _ ≤ |populationRisk Z P ℓ h hX - populationRisk Z P ℓ (c j) hX| +
            |empiricalRisk Z ℓ n h hX ω - empiricalRisk Z ℓ n (c j) hX ω| := abs_sub _ _
      _ ≤ L * ‖h - c j‖ + L * ‖h - c j‖ := add_le_add hp he
      _ ≤ ε / 4 + ε / 4 := add_le_add hLmul hLmul
      _ = ε / 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · intro ω h hh hgt
    obtain ⟨j, hj⟩ := hdiff ω h hh
    exact ⟨j, by linarith [(abs_le.mp hj).2]⟩
  · intro ω h hh hgt
    obtain ⟨j, hj⟩ := hdiff ω h hh
    have htr : |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω| ≤
        |(populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω) -
          (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω)| +
        |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω| := by
      simpa [sub_add_cancel] using abs_add_le
        ((populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω) -
          (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω))
        (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω)
    exact ⟨j, by linarith⟩
  · have hsub : {ω | ∃ h ∈ H, ε < |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|} ⊆
        ⋃ j : Fin m,
          {ω | ε / 2 ≤ |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|} := by
      intro ω ⟨h, hh, hgt⟩
      obtain ⟨j, hj⟩ := hdiff ω h hh
      refine Set.mem_iUnion.mpr ⟨j, ?_⟩
      change ε / 2 ≤ |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|
      have htr : |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω| ≤
          |(populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω) -
            (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω)| +
          |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω| := by
        simpa [sub_add_cancel] using abs_add_le
          ((populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω) -
            (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω))
          (populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω)
      linarith
    have hm : P {ω | ∃ h ∈ H, ε < |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|} ≤
        ∑ j : Fin m,
          P {ω | ε / 2 ≤ |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|} :=
      (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))
    simp_rw [measureReal_def]
    rw [← ENNReal.toReal_sum (fun j _ ↦ measure_ne_top P _)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top P _) hm

/-- Deterministic ERM excess-risk decomposition: `0 ≤ R(hHat ω) - R(hH) ≤ 2 * sup_{h ∈ H}
|R(h) - R_hat_n(h)|`. -/
theorem erm_excess_risk_le_two_sup {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {𝒳 : Set EX}
    {Z : ℤ → Ω → EX × EY} {ℓ : EY → EY → ℝ} {H : Set (↥𝒳 →ᵇ EY)} {hX : ∀ t ω, (Z t ω).1 ∈ 𝒳}
    {hH : ↥𝒳 →ᵇ EY} {n : ℕ} {hHat : Ω → ↥𝒳 →ᵇ EY}
    (hTarget : IsTargetHypothesis Z P ℓ H hX hH)
    (hEmp : IsEmpiricalTarget Z ℓ n H hX hHat)
    (hBdd : ∀ ω, BddAbove ((fun h ↦ |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|) '' H))
    (ω : Ω) :
    0 ≤ populationRisk Z P ℓ (hHat ω) hX - populationRisk Z P ℓ hH hX ∧
      populationRisk Z P ℓ (hHat ω) hX - populationRisk Z P ℓ hH hX ≤
        2 * sSup ((fun h ↦ |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|) '' H) := by
  rw [isTargetHypothesis_iff] at hTarget
  rw [isEmpiricalTarget_iff] at hEmp
  rcases hTarget with ⟨hhH, hminR⟩
  rcases hEmp ω with ⟨hhHat, hminEmp⟩
  have h1 : 0 ≤ populationRisk Z P ℓ (hHat ω) hX - populationRisk Z P ℓ hH hX :=
    sub_nonneg.mpr (hminR (hHat ω) hhHat)
  have hle1 : |populationRisk Z P ℓ (hHat ω) hX - empiricalRisk Z ℓ n (hHat ω) hX ω| ≤
      sSup ((fun h ↦ |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|) '' H) :=
    le_csSup (hBdd ω) ⟨hHat ω, hhHat, rfl⟩
  have hle2 : |populationRisk Z P ℓ hH hX - empiricalRisk Z ℓ n hH hX ω| ≤
      sSup ((fun h ↦ |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|) '' H) :=
    le_csSup (hBdd ω) ⟨hH, hhH, rfl⟩
  refine ⟨h1, ?_⟩
  have hdecomp : populationRisk Z P ℓ (hHat ω) hX - populationRisk Z P ℓ hH hX =
      (populationRisk Z P ℓ (hHat ω) hX - empiricalRisk Z ℓ n (hHat ω) hX ω) +
      (empiricalRisk Z ℓ n (hHat ω) hX ω - empiricalRisk Z ℓ n hH hX ω) +
      (empiricalRisk Z ℓ n hH hX ω - populationRisk Z P ℓ hH hX) := by ring
  rw [hdecomp]
  linarith [le_abs_self (populationRisk Z P ℓ (hHat ω) hX - empiricalRisk Z ℓ n (hHat ω) hX ω),
    neg_le_abs (populationRisk Z P ℓ hH hX - empiricalRisk Z ℓ n hH hX ω),
    hminEmp hH hhH]

private lemma isTwoSidedStationary_identDistrib_add {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {Z : ℤ → Ω → E} {P : Measure Ω} (hZ : IsTwoSidedStationary Z P)
    (t₀ : ℤ) (k : ℕ) :
    ProbabilityTheory.IdentDistrib (Z (t₀ + (k : ℤ))) (Z t₀) P P := by
  rw [isTwoSidedStationary_iff] at hZ
  have hpath : Measurable (fun ω t ↦ Z t ω) := Measurable.of_eval hZ.1
  have hmp : MeasurePreserving ((ProbabilityTheory.intShift E)^[k])
      (P.map (fun ω t ↦ Z t ω)) (P.map (fun ω t ↦ Z t ω)) := hZ.2.iterate k
  have hmap : P.map (Z (t₀ + (k : ℤ))) = P.map (Z t₀) := by
    have h1 := congrArg (fun ρ : Measure (ℤ → E) ↦ ρ.map (fun x : ℤ → E ↦ x t₀)) hmp.map_eq
    rw [Measure.map_map (measurable_pi_apply t₀) (ProbabilityTheory.measurable_intShift.iterate k),
      Measure.map_map (measurable_pi_apply t₀) hpath] at h1
    rw [Measure.map_map ((measurable_pi_apply t₀).comp
      (ProbabilityTheory.measurable_intShift.iterate k)) hpath] at h1
    simpa only [Function.comp_def, ProbabilityTheory.intShift_iterate_apply] using h1
  exact ⟨(hZ.1 _).aemeasurable, (hZ.1 _).aemeasurable, hmap⟩

/-- Every coordinate `Z t` of a two-sided strictly stationary process has the same distribution
as `Z 0`. -/
theorem IsTwoSidedStationary.identDistrib_coord {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {Z : ℤ → Ω → E} {P : Measure Ω} (hZ : IsTwoSidedStationary Z P) (t : ℤ) :
    ProbabilityTheory.IdentDistrib (Z t) (Z 0) P P := by
  rcases le_total 0 t with ht | ht
  · obtain ⟨k, hk⟩ := Int.exists_add_of_le ht
    simpa [hk] using isTwoSidedStationary_identDistrib_add hZ 0 k
  · obtain ⟨k, hk⟩ := Int.exists_add_of_le ht
    have hid := isTwoSidedStationary_identDistrib_add hZ t k
    rw [← hk] at hid
    exact hid.symm

/-- Restricting a two-sided ergodic process `Z` to positive times `n ↦ Z (n + 1 : ℤ)` produces a
one-sided ergodic process in the sense of `ProbabilityTheory.IsErgodicProcess`. -/
theorem twoSidedErgodic_restrictPos_isErgodicProcess {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {Z : ℤ → Ω → E} {P : Measure Ω} (hZ : IsTwoSidedErgodic Z P) :
    ProbabilityTheory.IsErgodicProcess (fun n ω ↦ Z (n + 1 : ℤ) ω) P := by
  rw [isTwoSidedErgodic_iff] at hZ
  rw [ProbabilityTheory.isErgodicProcess_iff]
  refine ⟨fun n ↦ (hZ.1 (n + 1 : ℤ)).aemeasurable, ?_⟩
  let restr : (ℤ → E) → (ℕ → E) := fun x n ↦ x (n + 1 : ℤ)
  have hrestr : Measurable restr := Measurable.of_eval fun n ↦ measurable_pi_apply (n + 1 : ℤ)
  have hpath : Measurable (fun ω t ↦ Z t ω) := Measurable.of_eval hZ.1
  have hlaw : TauCeti.Probability.pathLaw P (fun n ω ↦ Z (n + 1 : ℤ) ω) =
      (P.map (fun ω t ↦ Z t ω)).map restr := by
    rw [TauCeti.Probability.pathLaw_def, Measure.map_map hrestr hpath]
    rfl
  rw [hlaw]
  refine MeasurePreserving.ergodic_of_ergodic_semiconj ⟨hrestr, rfl⟩ hZ.2
    TauCeti.Probability.measurable_shift fun x ↦ ?_
  ext n
  simp only [TauCeti.Probability.shift_apply, restr, ProbabilityTheory.intShift_apply]
  congr 1

private lemma measurable_loss_comp_sub [MeasurableSpace EX] [OpensMeasurableSpace EX]
    [MeasurableSpace EY] [SecondCountableTopology EY] [BorelSpace EY]
    {𝒳 : Set EX} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)} {ℓ : EY → EY → ℝ}
    {KH Kl M : ℝ} (hA1 : AssumptionA1 𝒳 𝒴 H KH) (hA2 : AssumptionA2 𝒳 𝒴 H ℓ Kl M)
    {h : ↥𝒳 →ᵇ EY} (hh : h ∈ H) :
    Measurable (fun p : ↥𝒳 × ↥𝒴 ↦ ℓ (h p.1) p.2.1) := by
  rw [assumptionA1_iff] at hA1
  rw [assumptionA2_iff] at hA2
  rcases hA1 with ⟨_, hHY, _, _⟩
  rcases hA2 with ⟨hKl_pos, _, _, hLipL, _⟩
  have h1 : Measurable (fun p : ↥𝒳 × ↥𝒴 ↦ ((⟨h p.1, hHY h hh p.1⟩ : ↥𝒴), p.2)) :=
    ((h.continuous.measurable.comp measurable_fst).subtype_mk).prodMk measurable_snd
  have hℓ : Continuous (fun q : ↥𝒴 × ↥𝒴 ↦ ℓ q.1.1 q.2.1) := by
    rw [Metric.continuous_iff]
    intro q ε hε
    refine ⟨ε / (2 * Kl), div_pos hε (by linarith), fun q' hq' ↦ ?_⟩
    rw [Real.dist_eq]
    have hq1 : ‖q'.1.1 - q.1.1‖ < ε / (2 * Kl) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using (lt_of_le_of_lt (le_max_left _ _) hq')
    have hq2 : ‖q'.2.1 - q.2.1‖ < ε / (2 * Kl) := by
      simpa [Subtype.dist_eq, dist_eq_norm] using (lt_of_le_of_lt (le_max_right _ _) hq')
    calc |ℓ q'.1.1 q'.2.1 - ℓ q.1.1 q.2.1|
        ≤ Kl * (‖q'.1.1 - q.1.1‖ + ‖q'.2.1 - q.2.1‖) :=
          hLipL q'.1.1 q'.1.2 q'.2.1 q'.2.2 q.1.1 q.1.2 q.2.1 q.2.2
      _ < Kl * (ε / (2 * Kl) + ε / (2 * Kl)) :=
          mul_lt_mul_of_pos_left (add_lt_add hq1 hq2) hKl_pos
      _ = ε := by field_simp [hKl_pos.ne']; ring
  exact hℓ.measurable.comp h1

private lemma comap_subtype_prod {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (𝒳 : Set E₁) (𝒴 : Set E₂) :
    (inferInstance : MeasurableSpace (↥𝒳 × ↥𝒴)) =
      MeasurableSpace.comap (fun p : ↥𝒳 × ↥𝒴 ↦ (p.1.1, p.2.1)) inferInstance := by
  change MeasurableSpace.comap Prod.fst (MeasurableSpace.comap Subtype.val inferInstance) ⊔
      MeasurableSpace.comap Prod.snd (MeasurableSpace.comap Subtype.val inferInstance) =
    MeasurableSpace.comap (fun p : ↥𝒳 × ↥𝒴 ↦ (p.1.1, p.2.1))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance)
  rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
  rfl

private lemma ergodic_comap_shift_sub {Ω E₁ E₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace E₁]
    [MeasurableSpace E₂] {𝒳 : Set E₁} {𝒴 : Set E₂} {Z : ℤ → Ω → E₁ × E₂} {P : Measure Ω}
    (hZ : IsTwoSidedErgodic Z P)
    (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hY : ∀ t ω, (Z t ω).2 ∈ 𝒴) :
    ProbabilityTheory.IsErgodicProcess
      (fun (n : ℕ) (ω : Ω) ↦
        ((⟨(Z (n + 1 : ℤ) ω).1, hX (n + 1 : ℤ) ω⟩ : ↥𝒳),
         (⟨(Z (n + 1 : ℤ) ω).2, hY (n + 1 : ℤ) ω⟩ : ↥𝒴))) P := by
  let Wsub : ℕ → Ω → ↥𝒳 × ↥𝒴 := fun n ω ↦
    (⟨(Z (n + 1 : ℤ) ω).1, hX (n + 1 : ℤ) ω⟩, ⟨(Z (n + 1 : ℤ) ω).2, hY (n + 1 : ℤ) ω⟩)
  change ProbabilityTheory.IsErgodicProcess Wsub P
  have hErgW := twoSidedErgodic_restrictPos_isErgodicProcess hZ
  have hZ_meas : ∀ t, Measurable (Z t) := (isTwoSidedErgodic_iff.mp hZ).1
  have hWsub_meas : ∀ n, Measurable (Wsub n) := fun n ↦
    ((measurable_fst.comp (hZ_meas (n + 1 : ℤ))).subtype_mk).prodMk
      ((measurable_snd.comp (hZ_meas (n + 1 : ℤ))).subtype_mk)
  rw [ProbabilityTheory.isErgodicProcess_iff]
  refine ⟨fun n ↦ (hWsub_meas n).aemeasurable, ?_⟩
  let ι : ↥𝒳 × ↥𝒴 → E₁ × E₂ := fun p ↦ (p.1.1, p.2.1)
  let φ : (ℕ → ↥𝒳 × ↥𝒴) → (ℕ → E₁ × E₂) := fun x n ↦ ι (x n)
  have hι_meas : Measurable ι :=
    (measurable_subtype_coe.comp measurable_fst).prodMk
      (measurable_subtype_coe.comp measurable_snd)
  have hφ_meas : Measurable φ :=
    Measurable.of_eval fun n ↦ hι_meas.comp (measurable_pi_apply n)
  have hcomap_ι := comap_subtype_prod 𝒳 𝒴
  have hcomap_φ : (inferInstance : MeasurableSpace (ℕ → ↥𝒳 × ↥𝒴)) =
      MeasurableSpace.comap φ inferInstance := by
    change (⨆ n : ℕ, MeasurableSpace.comap (fun x : ℕ → ↥𝒳 × ↥𝒴 ↦ x n) inferInstance) =
      MeasurableSpace.comap φ
        (⨆ n : ℕ, MeasurableSpace.comap (fun x : ℕ → E₁ × E₂ ↦ x n) inferInstance)
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun n ↦ ?_
    rw [hcomap_ι, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  have hpre_φ : ∀ s : Set (ℕ → ↥𝒳 × ↥𝒴), MeasurableSet s →
      ∃ t : Set (ℕ → E₁ × E₂), MeasurableSet t ∧ φ ⁻¹' t = s := by
    intro s hs
    exact (hcomap_φ ▸ hs : @MeasurableSet _ (MeasurableSpace.comap φ inferInstance) s)
  have hlaw_φ : (TauCeti.Probability.pathLaw P Wsub).map φ =
      TauCeti.Probability.pathLaw P (fun n ω ↦ Z (n + 1 : ℤ) ω) := by
    rw [TauCeti.Probability.pathLaw_def, TauCeti.Probability.pathLaw_def,
      Measure.map_map hφ_meas (Measurable.of_eval hWsub_meas)]
    rfl
  have hmp : MeasurePreserving (TauCeti.Probability.shift (↥𝒳 × ↥𝒴))
      (TauCeti.Probability.pathLaw P Wsub) (TauCeti.Probability.pathLaw P Wsub) := by
    refine ⟨TauCeti.Probability.measurable_shift, Measure.ext fun s hs ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := hpre_φ s hs
    rw [Measure.map_apply TauCeti.Probability.measurable_shift hs,
      show TauCeti.Probability.shift (↥𝒳 × ↥𝒴) ⁻¹' (φ ⁻¹' t) =
        φ ⁻¹' (TauCeti.Probability.shift (E₁ × E₂) ⁻¹' t) from rfl,
      ← Measure.map_apply hφ_meas (TauCeti.Probability.measurable_shift ht), hlaw_φ,
      (ProbabilityTheory.isErgodicProcess_iff.mp hErgW).2.measure_preimage ht.nullMeasurableSet,
      ← hlaw_φ, Measure.map_apply hφ_meas ht]
  refine Ergodic.of_preimage_eq hmp fun s hs hs_inv ↦ ?_
  obtain ⟨t, ht, rfl⟩ := hpre_φ s hs
  have hinv_t : (TauCeti.Probability.shift (E₁ × E₂) ⁻¹' t : Set (ℕ → E₁ × E₂)) =ᵐ[
      TauCeti.Probability.pathLaw P (fun n ω ↦ Z (n + 1 : ℤ) ω)] t := by
    rw [MeasureTheory.ae_eq_set, ← hlaw_φ,
      Measure.map_apply hφ_meas ((TauCeti.Probability.measurable_shift ht).diff ht),
      Measure.map_apply hφ_meas (ht.diff (TauCeti.Probability.measurable_shift ht))]
    rw [Set.preimage_sdiff, show φ ⁻¹' (TauCeti.Probability.shift (E₁ × E₂) ⁻¹' t) =
        TauCeti.Probability.shift (↥𝒳 × ↥𝒴) ⁻¹' (φ ⁻¹' t) from rfl, hs_inv, Set.sdiff_self,
      measure_empty, Set.preimage_sdiff,
      show φ ⁻¹' (TauCeti.Probability.shift (E₁ × E₂) ⁻¹' t) =
        TauCeti.Probability.shift (↥𝒳 × ↥𝒴) ⁻¹' (φ ⁻¹' t) from rfl, hs_inv, Set.sdiff_self,
      measure_empty]
    exact ⟨rfl, rfl⟩
  have h01 := (ProbabilityTheory.isErgodicProcess_iff.mp hErgW).2.ae_empty_or_univ
    ht.nullMeasurableSet hinv_t
  rw [← hlaw_φ] at h01
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases h01 with h_empty | h_univ
  · right
    rw [ae_eq_empty, Measure.map_apply hφ_meas ht] at h_empty
    rw [ae_iff]
    have hset : ({a : ℕ → ↥𝒳 × ↥𝒴 | a ∉ φ ⁻¹' t}ᶜ : Set (ℕ → ↥𝒳 × ↥𝒴)) = φ ⁻¹' t := by
      ext a; simp
    change TauCeti.Probability.pathLaw P Wsub {a | ¬ a ∈ φ ⁻¹' t}ᶜ = 0
    rw [hset]
    exact h_empty
  · left
    rw [ae_eq_univ, Measure.map_apply hφ_meas ht.compl] at h_univ
    rw [ae_iff]
    have hset : ({a : ℕ → ↥𝒳 × ↥𝒴 | a ∉ φ ⁻¹' t} : Set (ℕ → ↥𝒳 × ↥𝒴)) = (φ ⁻¹' t)ᶜ := rfl
    change TauCeti.Probability.pathLaw P Wsub {a | ¬ a ∈ φ ⁻¹' t} = 0
    rw [hset]
    exact h_univ

/-- **ERM consistency under finite covering numbers and two-sided ergodicity.** For any `ε > 0`,
`P(|R(hHat_n) - R(h_H)| > ε) → 0` as `n → ∞`. -/
theorem erm_consistency_of_finite_covering {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace EX] [OpensMeasurableSpace EX]
    [MeasurableSpace EY] [SecondCountableTopology EY] [BorelSpace EY]
    {𝒳 : Set EX} {𝒴 : Set EY} {Z : ℤ → Ω → EX × EY} {ℓ : EY → EY → ℝ}
    {H : Set (↥𝒳 →ᵇ EY)} {KH Kl M : ℝ} {hX : ∀ t ω, (Z t ω).1 ∈ 𝒳}
    {hH : ↥𝒳 →ᵇ EY} {hHat : ℕ → Ω → ↥𝒳 →ᵇ EY}
    (hZ : IsTwoSidedErgodic Z P) (hY : ∀ t ω, (Z t ω).2 ∈ 𝒴)
    (hA1 : AssumptionA1 𝒳 𝒴 H KH) (hA2 : AssumptionA2 𝒳 𝒴 H ℓ Kl M)
    (hTarget : IsTargetHypothesis Z P ℓ H hX hH)
    (hEmp : ∀ n, IsEmpiricalTarget Z ℓ n H hX (hHat n))
    (hCov : ∀ δ : ℝ≥0, 0 < δ → Metric.coveringNumber δ H ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ P.real {ω | ε < |populationRisk Z P ℓ (hHat n ω) hX -
      populationRisk Z P ℓ hH hX|}) atTop (𝓝 0) := by
  have hKl : 0 < Kl := (assumptionA2_iff.mp hA2).1
  have hhH : hH ∈ H := (isTargetHypothesis_iff.mp hTarget).1
  have hLipL : ∀ h₁ ∈ H, ∀ h₂ ∈ H, ∀ x : ↥𝒳, ∀ y ∈ 𝒴,
      |ℓ (h₁ x) y - ℓ (h₂ x) y| ≤ Kl * ‖h₁ - h₂‖ := by
    have hL := lossSupLip_le hA1 hA2
    intro h₁ hh₁ h₂ hh₂ x y hy
    exact (hL.2 h₁ hh₁ h₂ hh₂ x y hy).trans (mul_le_mul_of_nonneg_right hL.1 (norm_nonneg _))
  let Wsub : ℕ → Ω → ↥𝒳 × ↥𝒴 := fun n ω ↦
    (⟨(Z (n + 1 : ℤ) ω).1, hX (n + 1 : ℤ) ω⟩, ⟨(Z (n + 1 : ℤ) ω).2, hY (n + 1 : ℤ) ω⟩)
  have hErgSub := ergodic_comap_shift_sub hZ hX hY
  have hZ_meas : ∀ t, Measurable (Z t) := (isTwoSidedErgodic_iff.mp hZ).1
  have hInt : ∀ h ∈ H, Integrable (fun ω ↦ ℓ (h ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2) P := by
    intro h hh
    have hm := measurable_loss_comp_sub hA1 hA2 hh
    have hW0 : Measurable (fun ω ↦ (⟨(Z 0 ω).1, hX 0 ω⟩, ⟨(Z 0 ω).2, hY 0 ω⟩) :
        Ω → ↥𝒳 × ↥𝒴) :=
      ((measurable_fst.comp (hZ_meas 0)).subtype_mk).prodMk
        ((measurable_snd.comp (hZ_meas 0)).subtype_mk)
    exact Integrable.of_bound (hm.comp hW0).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ (assumptionA2_iff.mp hA2).2.2.2.2 h hh _ (Z 0 ω).2 (hY 0 ω))
  let δ : ℝ := (ε / 2) / (4 * Kl)
  have hδ_pos : 0 < δ := by positivity
  have hδ_nn : 0 < δ.toNNReal := Real.toNNReal_pos.mpr hδ_pos
  have hcov_eq := coveringNumber_eq_paperInf ⟨hH, hhH⟩ hδ_pos.le
  have hne_top : (⨅ (m : ℕ) (_ : 1 ≤ m ∧ ∃ c : Fin m → (↥𝒳 →ᵇ EY),
      (∀ i, c i ∈ H) ∧ ∀ h ∈ H, ∃ i, ‖h - c i‖ ≤ δ), (m : ℕ∞)) ≠ ⊤ := by
    rw [← hcov_eq]; exact hCov δ.toNNReal hδ_nn
  have hm_ex : ∃ m : ℕ, 1 ≤ m ∧ ∃ c : Fin m → (↥𝒳 →ᵇ EY),
      (∀ i, c i ∈ H) ∧ ∀ h ∈ H, ∃ i, ‖h - c i‖ ≤ δ := by
    by_contra hnot
    apply hne_top
    exact iInf_eq_top.mpr fun m ↦ iInf_eq_top.mpr fun hm ↦ False.elim (hnot ⟨m, hm⟩)
  obtain ⟨m, hm1, c, hc_mem, hc_cov⟩ := hm_ex
  have hc_term : ∀ j : Fin m, Tendsto (fun n ↦
      P.real {ω | (ε / 2) / 2 ≤ |populationRisk Z P ℓ (c j) hX -
        empiricalRisk Z ℓ n (c j) hX ω|}) atTop (𝓝 0) := by
    intro j
    let f : ↥𝒳 × ↥𝒴 → ℝ := fun p ↦ ℓ (c j p.1) p.2.1
    have hf_meas : Measurable f := measurable_loss_comp_sub hA1 hA2 (hc_mem j)
    have hf_int0 : Integrable (fun ω ↦ f (Wsub 0 ω)) P := by
      have hW0_meas : Measurable (Wsub 0) :=
        ((measurable_fst.comp (hZ_meas 1)).subtype_mk).prodMk
          ((measurable_snd.comp (hZ_meas 1)).subtype_mk)
      exact Integrable.of_bound (hf_meas.comp hW0_meas).aestronglyMeasurable M
        (Eventually.of_forall fun ω ↦
          (assumptionA2_iff.mp hA2).2.2.2.2 (c j) (hc_mem j) _ (Z 1 ω).2 (hY 1 ω))
    have hstat := hZ.isTwoSidedStationary.identDistrib_coord 1
    have hpop_eq : populationRisk Z P ℓ (c j) hX = ∫ ω, f (Wsub 0 ω) ∂P := by
      rw [populationRisk_def]
      let ι : ↥𝒳 × ↥𝒴 → EX × EY := fun p ↦ (p.1.1, p.2.1)
      let W0 : Ω → ↥𝒳 × ↥𝒴 := fun ω ↦ (⟨(Z 0 ω).1, hX 0 ω⟩, ⟨(Z 0 ω).2, hY 0 ω⟩)
      have hι_meas : Measurable ι :=
        (measurable_subtype_coe.comp measurable_fst).prodMk
          (measurable_subtype_coe.comp measurable_snd)
      have hW0_meas : Measurable W0 :=
        ((measurable_fst.comp (hZ_meas 0)).subtype_mk).prodMk
          ((measurable_snd.comp (hZ_meas 0)).subtype_mk)
      have hW1_meas : Measurable (Wsub 0) :=
        ((measurable_fst.comp (hZ_meas 1)).subtype_mk).prodMk
          ((measurable_snd.comp (hZ_meas 1)).subtype_mk)
      have hmap_W : P.map (Wsub 0) = P.map W0 := by
        refine Measure.ext fun s hs ↦ ?_
        obtain ⟨t, ht, rfl⟩ :=
          ((comap_subtype_prod 𝒳 𝒴) ▸ hs :
            @MeasurableSet _ (MeasurableSpace.comap ι inferInstance) s)
        have h1 : (Wsub 0) ⁻¹' (ι ⁻¹' t) = (Z 1) ⁻¹' t := by
          ext ω; simp [Wsub, ι]
        have h0 : W0 ⁻¹' (ι ⁻¹' t) = (Z 0) ⁻¹' t := rfl
        rw [Measure.map_apply hW1_meas (hι_meas ht), h1,
          Measure.map_apply hW0_meas (hι_meas ht), h0,
          ← Measure.map_apply (hZ_meas 1) ht, hstat.map_eq,
          Measure.map_apply (hZ_meas 0) ht]
      calc ∫ ω, ℓ (c j ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 ∂P
          = ∫ ω, f (W0 ω) ∂P := rfl
        _ = ∫ p, f p ∂(P.map W0) :=
            (integral_map hW0_meas.aemeasurable hf_meas.aestronglyMeasurable).symm
        _ = ∫ p, f p ∂(P.map (Wsub 0)) := by rw [hmap_W]
        _ = ∫ ω, f (Wsub 0 ω) ∂P :=
            integral_map hW1_meas.aemeasurable hf_meas.aestronglyMeasurable
    have hl1 := hErgSub.tendsto_l1_cesaro_integral hf_meas hf_int0
    have hl1' : Tendsto (fun n ↦
        ∫ ω, |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω| ∂P) atTop (𝓝 0) := by
      refine hl1.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [← hpop_eq, abs_sub_comm, empiricalRisk_apply]
      congr 2
      rw [← Fin.sum_univ_eq_sum_range]
    have hε4 : 0 < (ε / 2) / 2 := by positivity
    have hmarkov : ∀ n, P.real {ω | (ε / 2) / 2 ≤
        |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|} ≤
        ((ε / 2) / 2)⁻¹ *
          ∫ ω, |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω| ∂P := by
      intro n
      have hint_n : Integrable (fun ω ↦
          |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|) P := by
        have hm_emp : Measurable (empiricalRisk Z ℓ n (c j) hX) := by
          have hsum : Measurable (fun ω ↦ ∑ i : Fin n, f (Wsub i.val ω)) :=
            Finset.measurable_sum Finset.univ fun i _ ↦
              hf_meas.comp
                (((measurable_fst.comp (hZ_meas _)).subtype_mk).prodMk
                  ((measurable_snd.comp (hZ_meas _)).subtype_mk))
          have h' : empiricalRisk Z ℓ n (c j) hX =
              fun ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f (Wsub i.val ω) := by
            ext ω; rw [empiricalRisk_apply]
          rw [h']
          exact hsum.const_mul _
        have hbm : AEStronglyMeasurable (fun ω ↦
            |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|) P :=
          (continuous_abs.measurable.comp (measurable_const.sub hm_emp)).aestronglyMeasurable
        refine Integrable.of_bound hbm (|populationRisk Z P ℓ (c j) hX| + max M 0)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_abs]
        have hbe : |empiricalRisk Z ℓ n (c j) hX ω| ≤ max M 0 := by
          rw [empiricalRisk_apply]
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · simp
          · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
            calc (n : ℝ)⁻¹ * |∑ i : Fin n,
                    ℓ (c j ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩)
                      (Z (i.val + 1 : ℤ) ω).2|
                ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
                    |ℓ (c j ⟨(Z (i.val + 1 : ℤ) ω).1, hX (i.val + 1 : ℤ) ω⟩)
                      (Z (i.val + 1 : ℤ) ω).2| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
                    (inv_nonneg.mpr hn_pos.le)
              _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, max M 0 := mul_le_mul_of_nonneg_left
                  (Finset.sum_le_sum fun i _ ↦ ((assumptionA2_iff.mp hA2).2.2.2.2 _
                    (hc_mem j) _ _ (hY _ ω)).trans (le_max_left _ _))
                  (inv_nonneg.mpr hn_pos.le)
              _ = max M 0 := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
                    inv_mul_cancel_left₀ hn_pos.ne']
        exact (abs_sub _ _).trans (add_le_add le_rfl hbe)
      have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        hint_n ((ε / 2) / 2)
      calc P.real {ω | (ε / 2) / 2 ≤
              |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|}
          = ((ε / 2) / 2)⁻¹ * (((ε / 2) / 2) * P.real {ω | (ε / 2) / 2 ≤
              |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω|}) := by
            field_simp [hε4.ne']
        _ ≤ ((ε / 2) / 2)⁻¹ *
              ∫ ω, |populationRisk Z P ℓ (c j) hX - empiricalRisk Z ℓ n (c j) hX ω| ∂P :=
            mul_le_mul_of_nonneg_left hmk (inv_nonneg.mpr hε4.le)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hl1'.const_mul ((ε / 2) / 2)⁻¹)
      (fun _ ↦ measureReal_nonneg) hmarkov
  have hsum_tend : Tendsto (fun n ↦ ∑ j : Fin m,
      P.real {ω | (ε / 2) / 2 ≤ |populationRisk Z P ℓ (c j) hX -
        empiricalRisk Z ℓ n (c j) hX ω|}) atTop (𝓝 0) := by
    have hs : ∀ S : Finset (Fin m), Tendsto (fun n ↦ ∑ j ∈ S,
        P.real {ω | (ε / 2) / 2 ≤ |populationRisk Z P ℓ (c j) hX -
          empiricalRisk Z ℓ n (c j) hX ω|}) atTop (𝓝 0) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | insert a S ha ih =>
        simpa [Finset.sum_insert ha, add_zero] using (hc_term a).add ih
    exact hs Finset.univ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
  have hsub_n : {ω | ε < |populationRisk Z P ℓ (hHat n ω) hX - populationRisk Z P ℓ hH hX|} ⊆
      {ω | ∃ h ∈ H, ε / 2 < |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|} := by
    intro ω hω
    change ε < |populationRisk Z P ℓ (hHat n ω) hX - populationRisk Z P ℓ hH hX| at hω
    have hTarget' := isTargetHypothesis_iff.mp hTarget
    have hEmp' := isEmpiricalTarget_iff.mp (hEmp n) ω
    have hnn : 0 ≤ populationRisk Z P ℓ (hHat n ω) hX - populationRisk Z P ℓ hH hX :=
      sub_nonneg.mpr (hTarget'.2 (hHat n ω) hEmp'.1)
    rw [abs_of_nonneg hnn] at hω
    change ∃ h ∈ H, ε / 2 < |populationRisk Z P ℓ h hX - empiricalRisk Z ℓ n h hX ω|
    by_contra! hle
    have h1 := hle (hHat n ω) hEmp'.1
    have h2 := hle hH hTarget'.1
    have hdecomp : populationRisk Z P ℓ (hHat n ω) hX - populationRisk Z P ℓ hH hX =
        (populationRisk Z P ℓ (hHat n ω) hX - empiricalRisk Z ℓ n (hHat n ω) hX ω) +
        (empiricalRisk Z ℓ n (hHat n ω) hX ω - empiricalRisk Z ℓ n hH hX ω) +
        (empiricalRisk Z ℓ n hH hX ω - populationRisk Z P ℓ hH hX) := by ring
    linarith [le_abs_self (populationRisk Z P ℓ (hHat n ω) hX -
      empiricalRisk Z ℓ n (hHat n ω) hX ω),
      neg_le_abs (populationRisk Z P ℓ hH hX - empiricalRisk Z ℓ n hH hX ω),
      hEmp'.2 hH hTarget'.1]
  have hcov_step := (covering_union_bound_step (P := P) (ε := ε / 2) (L := Kl) (n := n)
    (half_pos hε) hKl hX hY hLipL hInt hc_mem hc_cov).2.2
  exact (measureReal_mono hsub_n (measure_ne_top P _)).trans hcov_step

private lemma abs_max_sub_max_le_local (c a b : ℝ) : |max c a - max c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith [le_abs_self (a - b)]
  · rw [max_eq_left ha, max_eq_right hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [neg_le_abs (a - b)]
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _

private lemma abs_min_sub_min_le_local (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb
  · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]
    exact abs_nonneg _
  · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (sub_nonneg.mpr hb)]
    linarith [le_abs_self (a - b)]
  · rw [min_eq_right ha, min_eq_left hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith [neg_le_abs (a - b)]
  · rw [min_eq_right ha, min_eq_right hb]

private lemma mcshane_truncated_extension {EX' : Type*} [NormedAddCommGroup EX']
    {𝒳 : Set EX'} {𝒴 : Set EY} {H : Set (↥𝒳 →ᵇ EY)}
    {ℓ : EY → EY → ℝ} {KH Kl M : ℝ}
    (hA1 : AssumptionA1 𝒳 𝒴 H KH) (hA2 : AssumptionA2 𝒳 𝒴 H ℓ Kl M)
    {h : ↥𝒳 →ᵇ EY} (hh : h ∈ H) (x₀ : ↥𝒳) (y₀ : EY) (hy₀ : y₀ ∈ 𝒴) :
    ∃ g : (Fin 1 → WithLp 1 (EX' × EY)) → ℝ,
      (∀ u, |g u| ≤ max M 0) ∧
      (∀ u v, |g u - g v| ≤ Kl * (KH + 1) * l1TupleDist u v) ∧
      Continuous g ∧
      (∀ (x : ↥𝒳) (y : EY), y ∈ 𝒴 → g (fun _ ↦ WithLp.toLp 1 (x.1, y)) = ℓ (h x) y) := by
  have hKl : 0 < Kl := (assumptionA2_iff.mp hA2).1
  have hKH : 0 < KH := (assumptionA1_iff.mp hA1).1
  let Kf : ℝ := Kl * (KH + 1)
  have hKf : 0 < Kf := mul_pos hKl (by linarith)
  let M' : ℝ := max M 0
  let E := WithLp 1 (EX' × EY)
  let g0 : E → ℝ := fun z ↦ sInf {r : ℝ | ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
    r = ℓ (h x) y + Kf * ‖z - WithLp.toLp 1 (x.1, y)‖}
  have hg0_ne : ∀ z : E, {r : ℝ | ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
      r = ℓ (h x) y + Kf * ‖z - WithLp.toLp 1 (x.1, y)‖}.Nonempty := fun z ↦
    ⟨_, x₀, y₀, hy₀, rfl⟩
  have hg0_bdd : ∀ z : E, BddBelow {r : ℝ | ∃ x : ↥𝒳, ∃ y ∈ 𝒴,
      r = ℓ (h x) y + Kf * ‖z - WithLp.toLp 1 (x.1, y)‖} := fun z ↦ by
    refine ⟨-M', ?_⟩
    rintro r ⟨x, y, hy, rfl⟩
    have hM := (abs_le.mp ((assumptionA2_iff.mp hA2).2.2.2.2 h hh x y hy)).1
    have hM' : -M' ≤ ℓ (h x) y := by linarith [le_max_left M 0]
    linarith [mul_nonneg hKf.le (norm_nonneg (z - WithLp.toLp 1 (x.1, y)))]
  have hg0_lip : ∀ z₁ z₂ : E, |g0 z₁ - g0 z₂| ≤ Kf * ‖z₁ - z₂‖ := by
    have hle : ∀ z₁ z₂ : E, g0 z₁ ≤ g0 z₂ + Kf * ‖z₁ - z₂‖ := fun z₁ z₂ ↦ by
      rw [← sub_le_iff_le_add]
      refine le_csInf (hg0_ne z₂) ?_
      rintro r ⟨x, y, hy, rfl⟩
      rw [sub_le_iff_le_add]
      have htri : ‖z₁ - WithLp.toLp 1 (x.1, y)‖ ≤
          ‖z₂ - WithLp.toLp 1 (x.1, y)‖ + ‖z₁ - z₂‖ := by
        calc ‖z₁ - WithLp.toLp 1 (x.1, y)‖
            = ‖(z₂ - WithLp.toLp 1 (x.1, y)) + (z₁ - z₂)‖ := by abel_nf
          _ ≤ ‖z₂ - WithLp.toLp 1 (x.1, y)‖ + ‖z₁ - z₂‖ := norm_add_le _ _
      calc g0 z₁ ≤ ℓ (h x) y + Kf * ‖z₁ - WithLp.toLp 1 (x.1, y)‖ :=
            csInf_le (hg0_bdd z₁) ⟨x, y, hy, rfl⟩
        _ ≤ ℓ (h x) y + Kf * (‖z₂ - WithLp.toLp 1 (x.1, y)‖ + ‖z₁ - z₂‖) := by gcongr
        _ = (ℓ (h x) y + Kf * ‖z₂ - WithLp.toLp 1 (x.1, y)‖) + Kf * ‖z₁ - z₂‖ := by ring
    intro z₁ z₂
    rw [abs_le]
    have h21 : g0 z₂ ≤ g0 z₁ + Kf * ‖z₁ - z₂‖ := by simpa [norm_sub_rev] using hle z₂ z₁
    exact ⟨by linarith [h21], by linarith [hle z₁ z₂]⟩
  let g : (Fin 1 → E) → ℝ := fun u ↦ max (-M') (min M' (g0 (u 0)))
  have hg_bdd : ∀ u : Fin 1 → E, |g u| ≤ M' := fun u ↦ by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [le_max_right M 0]) (min_le_left _ _)⟩
  have hg_lip : ∀ u v : Fin 1 → E, |g u - g v| ≤ Kf * l1TupleDist u v := fun u v ↦ by
    calc |g u - g v|
        ≤ |min M' (g0 (u 0)) - min M' (g0 (v 0))| := abs_max_sub_max_le_local (-M') _ _
      _ ≤ |g0 (u 0) - g0 (v 0)| := abs_min_sub_min_le_local M' _ _
      _ ≤ Kf * ‖u 0 - v 0‖ := hg0_lip (u 0) (v 0)
      _ = Kf * l1TupleDist u v := by simp [l1TupleDist_def]
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (Kf * 1 + 1), by positivity, fun {v} hv ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    calc |g u - g v| ≤ Kf * l1TupleDist u v := hg_lip u v
      _ = Kf * ‖u 0 - v 0‖ := by simp [l1TupleDist_def]
      _ = Kf * dist (v 0) (u 0) := by rw [dist_comm, dist_eq_norm]
      _ ≤ Kf * dist v u := mul_le_mul_of_nonneg_left (dist_le_pi_dist v u 0) hKf.le
      _ < Kf * (ε / (Kf * 1 + 1)) := mul_lt_mul_of_pos_left hv hKf
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hg_eq : ∀ (x : ↥𝒳) (y : EY), y ∈ 𝒴 → g (fun _ ↦ WithLp.toLp 1 (x.1, y)) = ℓ (h x) y := by
    intro x y hy
    have h_ub : g0 (WithLp.toLp 1 (x.1, y)) ≤ ℓ (h x) y := by
      refine (csInf_le (hg0_bdd _) ⟨x, y, hy, rfl⟩).trans_eq ?_
      simp
    have h_lb : ℓ (h x) y ≤ g0 (WithLp.toLp 1 (x.1, y)) := by
      refine le_csInf (hg0_ne _) ?_
      rintro r ⟨x', y', hy', rfl⟩
      have hcomp := lipschitz_loss_comp hA1 hA2 hh (x₁ := x) (x₂ := x') (y₁ := y) (y₂ := y')
        hy hy'
      have hnorm : ‖WithLp.toLp 1 (x.1, y) - WithLp.toLp 1 (x'.1, y')‖ = dist x x' + ‖y - y'‖ := by
        rw [← WithLp.toLp_sub, WithLp.prod_norm_eq_add (by simp)]
        simp [Subtype.dist_eq, dist_eq_norm]
      have hle := (abs_le.mp hcomp).2
      rw [← hnorm] at hle
      linarith
    have hg0_eq : g0 (WithLp.toLp 1 (x.1, y)) = ℓ (h x) y := le_antisymm h_ub h_lb
    have hM := abs_le.mp ((assumptionA2_iff.mp hA2).2.2.2.2 h hh x y hy)
    have hM1 : -M' ≤ ℓ (h x) y := by linarith [le_max_left M 0]
    have hM2 : ℓ (h x) y ≤ M' := by linarith [le_max_left M 0]
    simp [g, hg0_eq, min_eq_right hM2, max_eq_right hM1]
  exact ⟨g, hg_bdd, hg_lip, hg_cont, hg_eq⟩

private lemma var_row_sum_le {M' K' : ℝ} (hK' : 0 ≤ K')
    {ε : ℕ → ℝ} (hε_nn : ∀ r, 0 ≤ ε r) (hsum_eps : Summable (fun r : ℕ ↦ ε (r + 1)))
    {covar : ℕ → ℕ → ℝ}
    (hsym : ∀ i j, covar i j = covar j i)
    (hdiag : ∀ i, |covar i i| ≤ M' ^ 2)
    (hoff : ∀ i j, i < j → |covar i j| ≤ K' * ε (j - i))
    (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, covar i j ≤
      (n : ℝ) * (M' ^ 2 + 2 * K' * ∑' r : ℕ, ε (r + 1) + 1) := by
  let C : ℝ := M' ^ 2 + 2 * K' * ∑' r : ℕ, ε (r + 1) + 1
  calc ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, covar i j
      ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, |covar i j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ ≤ ∑ i ∈ Finset.range n, (M' ^ 2 + 2 * K' * ∑' r : ℕ, ε (r + 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hsplit : ∑ j ∈ Finset.range n, |covar i j| ≤
            |covar i i| + ∑ j ∈ (Finset.range n).filter (fun j ↦ j ≠ i), |covar i j| := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun j ↦ j = i)]
          have hfi : (Finset.range n).filter (fun j ↦ j = i) = {i} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h ↦ h.2, fun h ↦ h.symm ▸ ⟨hi, rfl⟩⟩
          rw [hfi, Finset.sum_singleton]
        have hoff_le : ∀ j ∈ (Finset.range n).filter (fun j ↦ j ≠ i),
            |covar i j| ≤ K' * (if i < j then ε (j - i) else ε (i - j)) := by
          intro j hj
          have hne : j ≠ i := (Finset.mem_filter.mp hj).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp only [not_lt.mpr hlt.le, ↓reduceIte]
            rw [hsym]
            exact hoff j i hlt
          · simp only [hgt, ↓reduceIte]
            exact hoff i j hgt
        have hsum_gt : ∑ j ∈ (Finset.range n).filter (fun j ↦ i < j), ε (j - i) ≤
            ∑' r : ℕ, ε (r + 1) := by
          let S : Finset ℕ := ((Finset.range n).filter (fun j ↦ i < j)).image (fun j ↦ j - i - 1)
          calc ∑ j ∈ (Finset.range n).filter (fun j ↦ i < j), ε (j - i)
              = ∑ r ∈ S, ε (r + 1) := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hij := (Finset.mem_filter.mp hj).2
                  rw [show j - i - 1 + 1 = j - i by omega]
                · intro a ha b hb hab
                  have ha' := (Finset.mem_filter.mp ha).2
                  have hb' := (Finset.mem_filter.mp hb).2
                  dsimp only at hab
                  omega
            _ ≤ ∑' r : ℕ, ε (r + 1) := hsum_eps.sum_le_tsum S (fun r _ ↦ hε_nn (r + 1))
        have hsum_lt : ∑ j ∈ (Finset.range n).filter (fun j ↦ j < i), ε (i - j) ≤
            ∑' r : ℕ, ε (r + 1) := by
          let S : Finset ℕ := ((Finset.range n).filter (fun j ↦ j < i)).image (fun j ↦ i - j - 1)
          calc ∑ j ∈ (Finset.range n).filter (fun j ↦ j < i), ε (i - j)
              = ∑ r ∈ S, ε (r + 1) := by
                rw [Finset.sum_image]
                · refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hij := (Finset.mem_filter.mp hj).2
                  rw [show i - j - 1 + 1 = i - j by omega]
                · intro a ha b hb hab
                  have ha' := (Finset.mem_filter.mp ha).2
                  have hb' := (Finset.mem_filter.mp hb).2
                  dsimp only at hab
                  omega
            _ ≤ ∑' r : ℕ, ε (r + 1) := hsum_eps.sum_le_tsum S (fun r _ ↦ hε_nn (r + 1))
        have hsum_off : ∑ j ∈ (Finset.range n).filter (fun j ↦ j ≠ i),
            K' * (if i < j then ε (j - i) else ε (i - j)) ≤
            2 * K' * ∑' r : ℕ, ε (r + 1) := by
          rw [← Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not _ (fun j ↦ i < j)]
          have hf1 : ((Finset.range n).filter (fun j ↦ j ≠ i)).filter (fun j ↦ i < j) =
              (Finset.range n).filter (fun j ↦ i < j) := by
            ext j; simp only [Finset.mem_filter]; constructor
            · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
            · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3⟩
          have hf2 : ((Finset.range n).filter (fun j ↦ j ≠ i)).filter (fun j ↦ ¬ i < j) =
              (Finset.range n).filter (fun j ↦ j < i) := by
            ext j; simp only [Finset.mem_filter, not_lt]; constructor
            · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, lt_of_le_of_ne h3 h2⟩
            · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by omega⟩, h3.le⟩
          rw [hf1, hf2]
          have hs1 : ∑ j ∈ (Finset.range n).filter (fun j ↦ i < j),
              (if i < j then ε (j - i) else ε (i - j)) =
              ∑ j ∈ (Finset.range n).filter (fun j ↦ i < j), ε (j - i) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hij := (Finset.mem_filter.mp hj).2; simp [hij]
          have hs2 : ∑ j ∈ (Finset.range n).filter (fun j ↦ j < i),
              (if i < j then ε (j - i) else ε (i - j)) =
              ∑ j ∈ (Finset.range n).filter (fun j ↦ j < i), ε (i - j) :=
            Finset.sum_congr rfl fun j hj ↦ by
              have hij : ¬ i < j := not_lt.mpr (Finset.mem_filter.mp hj).2.le; simp [hij]
          rw [hs1, hs2]
          calc K' * (∑ j ∈ (Finset.range n).filter (fun j ↦ i < j), ε (j - i) +
                ∑ j ∈ (Finset.range n).filter (fun j ↦ j < i), ε (i - j))
              ≤ K' * (∑' r : ℕ, ε (r + 1) + ∑' r : ℕ, ε (r + 1)) :=
                mul_le_mul_of_nonneg_left (add_le_add hsum_gt hsum_lt) hK'
            _ = 2 * K' * ∑' r : ℕ, ε (r + 1) := by ring
        calc ∑ j ∈ Finset.range n, |covar i j|
            ≤ |covar i i| + ∑ j ∈ (Finset.range n).filter (fun j ↦ j ≠ i), |covar i j| := hsplit
          _ ≤ M' ^ 2 + ∑ j ∈ (Finset.range n).filter (fun j ↦ j ≠ i),
                K' * (if i < j then ε (j - i) else ε (i - j)) :=
              add_le_add (hdiag i) (Finset.sum_le_sum hoff_le)
          _ ≤ M' ^ 2 + 2 * K' * ∑' r : ℕ, ε (r + 1) := add_le_add le_rfl hsum_off
    _ ≤ ∑ _i ∈ Finset.range n, C := Finset.sum_le_sum fun _ _ ↦ by dsimp [C]; linarith
    _ = (n : ℝ) * C := by simp

/-- Uniform $\mathcal{O}(n)$ partial-sum variance bound (`\label{bound_var_fast}`, L484--489):
under `(A1)`--`(A2)`, two-sided stationarity, and $(\Lambda_1, \psi, \epsilon)$-weak dependence
with $\epsilon_j = \mathcal{O}(j^{-\gamma})$ for some $\gamma > 3$, there exists a constant
$C > 0$ (uniform over $h \in \mathcal{H}$) such that $\mathrm{Var}(\sum_{i=1}^n \ell(h(X_i), Y_i))
\le n C$ for all $h \in \mathcal{H}$ and $n \in \mathbb{N}$. Proved under standard Lean axioms via
McShane--Whitney Lipschitz extension of `(x, y) ↦ ℓ(h x) y`. -/
theorem bound_var_fast {Ω EX' : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [NormedAddCommGroup EX'] [MeasurableSpace EX']
    [OpensMeasurableSpace EX'] [BorelSpace EX']
    [MeasurableSpace EY] [OpensMeasurableSpace EY] [SecondCountableTopology EY] [BorelSpace EY]
    {𝒳 : Set EX'} {𝒴 : Set EY} {Z : ℤ → Ω → EX' × EY} {ℓ : EY → EY → ℝ}
    {H : Set (↥𝒳 →ᵇ EY)} {KH Kl M : ℝ} {choice : PsiChoice} {ε : ℕ → ℝ} {γ Cε : ℝ}
    (hX : ∀ t ω, (Z t ω).1 ∈ 𝒳) (hY : ∀ t ω, (Z t ω).2 ∈ 𝒴)
    (hStat : IsTwoSidedStationary Z P)
    (hWD : IsPsiWeaklyDependent (fun t ω ↦ WithLp.toLp 1 (Z t ω)) P choice.psi ε)
    (hγ : 3 < γ) (hε_le : ∀ j ≥ 1, ε j ≤ Cε * (j : ℝ) ^ (-γ))
    (hA1 : AssumptionA1 𝒳 𝒴 H KH) (hA2 : AssumptionA2 𝒳 𝒴 H ℓ Kl M) :
    ∃ C > 0, ∀ h ∈ H, ∀ n : ℕ,
      ∫ ω, (∑ i ∈ Finset.range n,
        (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 -
          populationRisk Z P ℓ h hX)) ^ 2 ∂P ≤ (n : ℝ) * C := by
  have hω₀ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := P)
    rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
    exact one_ne_zero h1.symm
  obtain ⟨ω₀⟩ := hω₀
  have hKl : 0 < Kl := (assumptionA2_iff.mp hA2).1
  have hKH : 0 < KH := (assumptionA1_iff.mp hA1).1
  let Kf : ℝ := Kl * (KH + 1)
  have hKf : 0 < Kf := mul_pos hKl (by linarith)
  have hε_nn : ∀ j, 0 ≤ ε j := (isPsiWeaklyDependent_def _ _ _ _).mp hWD |>.2.1
  have hsum_eps : Summable (fun r : ℕ ↦ ε (r + 1)) := by
    have hsum_pow : Summable (fun r : ℕ ↦ max Cε 0 * ((r + 1 : ℕ) : ℝ) ^ (-γ)) := by
      have h := (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < γ)).comp_injective
        (fun a b (hab : a + 1 = b + 1) ↦ Nat.succ.inj hab)
      exact (h.congr fun r ↦ by
        simp only [Function.comp_def, Real.rpow_neg (Nat.cast_nonneg _), inv_eq_one_div]).mul_left
        (max Cε 0)
    refine Summable.of_nonneg_of_le (fun r ↦ hε_nn (r + 1)) (fun r ↦ ?_) hsum_pow
    exact (hε_le (r + 1) (Nat.succ_pos r)).trans
      (mul_le_mul_of_nonneg_right (le_max_left Cε 0) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  let M' : ℝ := max M 0
  let psi1 : ℝ := choice.psi 1 1 1 1
  have hpsi1_nn : 0 ≤ psi1 := by
    cases choice <;> simp [psi1]; norm_num
  let C : ℝ := M' ^ 2 + 2 * (Kf ^ 2 * psi1) * ∑' r : ℕ, ε (r + 1) + 1
  have hC : 0 < C := by
    have hts : 0 ≤ ∑' r : ℕ, ε (r + 1) := tsum_nonneg fun r ↦ hε_nn (r + 1)
    positivity
  refine ⟨C, hC, fun h hh n ↦ ?_⟩
  obtain ⟨g, hg_bdd, hg_lip, hg_cont, hg_eq⟩ :=
    mcshane_truncated_extension hA1 hA2 hh ⟨(Z 0 ω₀).1, hX 0 ω₀⟩ (Z 0 ω₀).2 (hY 0 ω₀)
  let E := WithLp 1 (EX' × EY)
  let g₁ : (Fin 1 → E) → ℝ := fun u ↦ Kf⁻¹ * g u
  have hg₁_lam : InLambdaOne E g₁ := by
    rw [inLambdaOne_iff]
    refine ⟨⟨Kf⁻¹ * M', fun u ↦ ?_⟩, fun u v ↦ ?_⟩
    · rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hKf.le)]
      exact mul_le_mul_of_nonneg_left (hg_bdd u) (inv_nonneg.mpr hKf.le)
    · rw [show g₁ u - g₁ v = Kf⁻¹ * (g u - g v) by ring, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hKf.le), inv_mul_le_iff₀ hKf]
      exact hg_lip u v
  let Z1 : ℤ → Ω → E := fun t ω ↦ WithLp.toLp 1 (Z t ω)
  have hZ1_meas : ∀ t, Measurable (Z1 t) := fun t ↦
    (WithLp.prod_continuous_toLp 1 EX' EY).measurable.comp ((isTwoSidedStationary_iff.mp hStat).1 t)
  let F : ℤ → Ω → ℝ := fun t ω ↦ g (fun _ ↦ Z1 t ω)
  have hF_meas : ∀ t, Measurable (F t) := fun t ↦
    hg_cont.measurable.comp (measurable_pi_iff.mpr fun _ ↦ hZ1_meas t)
  have hF_mem : ∀ t, MemLp (F t) 2 P := fun t ↦
    MemLp.of_bound (hF_meas t).aestronglyMeasurable M' (ae_of_all _ fun ω ↦ hg_bdd _)
  have hF_eq : ∀ t ω, F t ω = ℓ (h ⟨(Z t ω).1, hX t ω⟩) (Z t ω).2 := fun t ω ↦
    hg_eq ⟨(Z t ω).1, hX t ω⟩ (Z t ω).2 (hY t ω)
  have hF_mean : ∀ t : ℤ, ∫ ω, F t ω ∂P = populationRisk Z P ℓ h hX := by
    intro t
    have hstat := hStat.identDistrib_coord t
    rw [populationRisk_def]
    let gZ : EX' × EY → ℝ := fun z ↦ g (fun _ ↦ WithLp.toLp 1 z)
    have hgZ_cont : Continuous gZ :=
      hg_cont.comp (continuous_pi fun _ ↦ WithLp.prod_continuous_toLp 1 EX' EY)
    have hgZ_int0 : AEStronglyMeasurable gZ (P.map (Z 0)) :=
      hgZ_cont.measurable.aestronglyMeasurable
    calc ∫ ω, F t ω ∂P = ∫ ω, gZ (Z t ω) ∂P := rfl
      _ = ∫ z, gZ z ∂(P.map (Z t)) :=
          (integral_map ((isTwoSidedStationary_iff.mp hStat).1 t).aemeasurable
            (hstat.map_eq ▸ hgZ_int0)).symm
      _ = ∫ z, gZ z ∂(P.map (Z 0)) := by rw [hstat.map_eq]
      _ = ∫ ω, gZ (Z 0 ω) ∂P :=
          integral_map ((isTwoSidedStationary_iff.mp hStat).1 0).aemeasurable hgZ_int0
      _ = ∫ ω, ℓ (h ⟨(Z 0 ω).1, hX 0 ω⟩) (Z 0 ω).2 ∂P :=
          integral_congr_ae (ae_of_all _ fun ω ↦ hF_eq 0 ω)
  let R₀ := populationRisk Z P ℓ h hX
  have hsum_eq : ∀ ω, (∑ i ∈ Finset.range n,
      (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 - R₀)) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (F (i + 1 : ℤ) ω - R₀) * (F (j + 1 : ℤ) ω - R₀) := by
    intro ω
    have h_eq : ∑ i ∈ Finset.range n,
        (ℓ (h ⟨(Z (i + 1 : ℤ) ω).1, hX (i + 1 : ℤ) ω⟩) (Z (i + 1 : ℤ) ω).2 - R₀) =
        ∑ i ∈ Finset.range n, (F (i + 1 : ℤ) ω - R₀) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hF_eq]
    rw [h_eq, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  rw [integral_congr_ae (ae_of_all _ hsum_eq)]
  have hint_ij : ∀ i j : ℕ, Integrable
      (fun ω ↦ (F (i + 1 : ℤ) ω - R₀) * (F (j + 1 : ℤ) ω - R₀)) P := fun i j ↦
    ((hF_mem (i + 1 : ℤ)).sub (memLp_const R₀)).integrable_mul
      ((hF_mem (j + 1 : ℤ)).sub (memLp_const R₀))
  have hint_sum : ∀ (S : Finset ℕ) (g : ℕ → Ω → ℝ),
      (∀ i ∈ S, Integrable (g i) P) →
      Integrable (fun ω ↦ ∑ i ∈ S, g i ω) P ∧
        ∫ ω, ∑ i ∈ S, g i ω ∂P = ∑ i ∈ S, ∫ ω, g i ω ∂P := by
    intro S g hg
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, by simp⟩
    | insert a S ha ih =>
      obtain ⟨ih_int, ih_eq⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
      have ha_int := hg a (Finset.mem_insert_self _ _)
      refine ⟨?_, ?_⟩
      · have hadd : Integrable (fun ω ↦ g a ω + ∑ i ∈ S, g i ω) P := ha_int.add ih_int
        simpa only [Finset.sum_insert ha] using hadd
      · simp only [Finset.sum_insert ha]
        rw [integral_add ha_int ih_int, ih_eq]
  have hout : ∫ ω, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (F (i + 1 : ℤ) ω - R₀) * (F (j + 1 : ℤ) ω - R₀) ∂P =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        ∫ ω, (F (i + 1 : ℤ) ω - R₀) * (F (j + 1 : ℤ) ω - R₀) ∂P := by
    rw [(hint_sum (Finset.range n) _ fun i _ ↦ (hint_sum _ _ fun j _ ↦ hint_ij i j).1).2]
    exact Finset.sum_congr rfl fun i _ ↦ (hint_sum (Finset.range n) _ fun j _ ↦ hint_ij i j).2
  rw [hout]
  have hterm_cov : ∀ i j : ℕ,
      ∫ ω, (F (i + 1 : ℤ) ω - R₀) * (F (j + 1 : ℤ) ω - R₀) ∂P =
        cov[F (i + 1 : ℤ), F (j + 1 : ℤ); P] := fun i j ↦ by
    have hXi : Integrable (F (i + 1 : ℤ)) P := (hF_mem (i + 1 : ℤ)).integrable one_le_two
    have hYj : Integrable (F (j + 1 : ℤ)) P := (hF_mem (j + 1 : ℤ)).integrable one_le_two
    have hXY : Integrable (F (i + 1 : ℤ) * F (j + 1 : ℤ)) P :=
      (hF_mem (i + 1 : ℤ)).integrable_mul (hF_mem (j + 1 : ℤ))
    have hrem1 : Integrable (fun ω ↦ R₀ * F (j + 1 : ℤ) ω) P := hYj.const_mul R₀
    have hrem2 : Integrable (fun ω ↦ F (i + 1 : ℤ) ω * R₀ - R₀ * R₀) P :=
      (hXi.mul_const R₀).sub (integrable_const _)
    have hrem : Integrable (fun ω ↦ R₀ * F (j + 1 : ℤ) ω + (F (i + 1 : ℤ) ω * R₀ - R₀ * R₀)) P :=
      hrem1.add hrem2
    have hexp : (fun ω ↦ (F (i + 1 : ℤ) ω - R₀) * (F (j + 1 : ℤ) ω - R₀)) =
        fun ω ↦ (F (i + 1 : ℤ) * F (j + 1 : ℤ)) ω -
          (R₀ * F (j + 1 : ℤ) ω + (F (i + 1 : ℤ) ω * R₀ - R₀ * R₀)) := by
      ext ω; simp [Pi.mul_apply]; ring
    rw [hexp, integral_sub hXY hrem, integral_add hrem1 hrem2,
      integral_sub (hXi.mul_const R₀) (integrable_const _),
      integral_const_mul, integral_mul_const, integral_const, probReal_univ, one_smul,
      ProbabilityTheory.covariance_eq_sub (hF_mem (i + 1 : ℤ)) (hF_mem (j + 1 : ℤ)),
      hF_mean, hF_mean]
    ring
  simp_rw [hterm_cov]
  have hcov_diag : ∀ i : ℕ, |cov[F (i + 1 : ℤ), F (i + 1 : ℤ); P]| ≤ M' ^ 2 := fun i ↦ by
    have hnn : 0 ≤ cov[F (i + 1 : ℤ), F (i + 1 : ℤ); P] := by
      rw [← hterm_cov i i]
      exact integral_nonneg fun ω ↦ mul_self_nonneg _
    rw [abs_of_nonneg hnn,
      ProbabilityTheory.covariance_eq_sub (hF_mem (i + 1 : ℤ)) (hF_mem (i + 1 : ℤ))]
    have hsq_le : ∫ ω, (F (i + 1 : ℤ) * F (i + 1 : ℤ)) ω ∂P ≤ M' ^ 2 := by
      calc ∫ ω, (F (i + 1 : ℤ) * F (i + 1 : ℤ)) ω ∂P
          ≤ ∫ _ω, M' ^ 2 ∂P :=
            integral_mono ((hF_mem (i + 1 : ℤ)).integrable_mul (hF_mem (i + 1 : ℤ)))
              (integrable_const _) fun ω ↦ by
                rw [Pi.mul_apply, ← sq]
                calc (F (i + 1 : ℤ) ω) ^ 2 = |F (i + 1 : ℤ) ω| ^ 2 := (sq_abs _).symm
                  _ ≤ M' ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hg_bdd _) 2
        _ = M' ^ 2 := by simp
    linarith [mul_self_nonneg (∫ ω, F (i + 1 : ℤ) ω ∂P)]
  have hcov_off : ∀ i j : ℕ, i < j →
      |cov[F (i + 1 : ℤ), F (j + 1 : ℤ); P]| ≤ (Kf ^ 2 * psi1) * ε (j - i) := by
    intro i j hij
    have hscale : cov[F (i + 1 : ℤ), F (j + 1 : ℤ); P] =
        Kf ^ 2 * cov[fun ω ↦ g₁ (fun _ ↦ Z1 (i + 1 : ℤ) ω),
          fun ω ↦ g₁ (fun _ ↦ Z1 (j + 1 : ℤ) ω); P] := by
      have hfg : ∀ t, F t = Kf • fun ω ↦ g₁ (fun _ ↦ Z1 t ω) := fun t ↦ by
        ext ω; simp [F, g₁, smul_eq_mul, mul_inv_cancel_left₀ hKf.ne']
      rw [hfg, hfg, ProbabilityTheory.covariance_smul_left, ProbabilityTheory.covariance_smul_right]
      ring
    rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg Kf)]
    have hwd := (isPsiWeaklyDependent_def _ _ _ _).mp hWD |>.2.2.2 1 1 g₁ g₁ hg₁_lam hg₁_lam
      (fun _ ↦ (i + 1 : ℤ)) (fun _ ↦ (j + 1 : ℤ)) (j - i) (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ by omega)
    have hpsi_le : choice.psi (l1TupleLip g₁) (l1TupleLip g₁) 1 1 ≤ psi1 := by
      have hl1_0 := l1TupleLip_nonneg g₁
      have hl1_1 := l1TupleLip_le_one_of_inLambdaOne hg₁_lam
      cases choice with
      | theta =>
        simp only [psi1, PsiChoice.psi_theta, Nat.cast_one, one_mul]
        exact hl1_1
      | eta =>
        simp only [psi1, PsiChoice.psi_eta, Nat.cast_one, one_mul]
        linarith
      | kappa =>
        simp only [psi1, PsiChoice.psi_kappa, Nat.cast_one, one_mul]
        nlinarith
      | lambda =>
        simp only [psi1, PsiChoice.psi_lambda, Nat.cast_one, one_mul]
        nlinarith
    calc Kf ^ 2 * |cov[fun ω ↦ g₁ (fun _ ↦ Z1 (i + 1 : ℤ) ω),
            fun ω ↦ g₁ (fun _ ↦ Z1 (j + 1 : ℤ) ω); P]|
        ≤ Kf ^ 2 * (choice.psi (l1TupleLip g₁) (l1TupleLip g₁) 1 1 * ε (j - i)) :=
          mul_le_mul_of_nonneg_left hwd (sq_nonneg Kf)
      _ ≤ Kf ^ 2 * (psi1 * ε (j - i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpsi_le (hε_nn _)) (sq_nonneg Kf)
      _ = (Kf ^ 2 * psi1) * ε (j - i) := by ring
  exact var_row_sum_le (covar := fun i j ↦ cov[F (i + 1 : ℤ), F (j + 1 : ℤ); P])
    (mul_nonneg (sq_nonneg Kf) hpsi1_nn) hε_nn hsum_eps
    (fun i j ↦ ProbabilityTheory.covariance_comm _ _) hcov_diag hcov_off n

end CoveringUnionAndConsistency

end Papers.arxiv_2210_00088
