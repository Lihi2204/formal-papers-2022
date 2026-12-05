module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geoffrey Pritchard, Mark C. Wilson,
   "Asymptotic welfare performance of Boston assignment algorithms", arXiv:2205.15418 (v1),
   https://arxiv.org/abs/2205.15418. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15418.ConvergenceInProb
public import Papers.arxiv_2205_15418.PreferencesAndSD
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.PNat.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Powerset

/-!
# Exact and Asymptotic Preference-Rank Distributions for Serial Dictatorship

This module formalizes Section 5 of Pritchard and Wilson (`arXiv:2205.15418v1`): exact
finite-market preference-rank matching probabilities under Impartial Culture preferences for Serial
Dictatorship, convergence in probability of the normalized count $S_n(s, \theta) / n$, and
asymptotic individual preference-rank probabilities for the agent $a_n(\theta)$.

## Main declarations

- `Papers.arxiv_2205_15418.sdQ`: Limiting density $q_s(\theta) = \theta^{s-1}(1 - \theta)$ for
  $s \ge 1$, with `integral_sdQ`, `sum_range_integral_sdQ`, `hasSum_sdQ`, and
  `hasSum_integral_sdQ`.
- `Papers.arxiv_2205_15418.prob_sdPrefRank_eq_of_mem`,
  `Papers.arxiv_2205_15418.prob_sdPrefRank_eq_zero_of_not_mem`,
  `Papers.arxiv_2205_15418.prob_sdPrefRank_last_eq`,
  `Papers.arxiv_2205_15418.prob_sdPrefRank_eq_prod`: Exact matching probabilities, uniform law
  for the last agent, and multiplicative representation.
- `Papers.arxiv_2205_15418.integral_sdObtainedCount`,
  `Papers.arxiv_2205_15418.variance_sdObtainedCount`,
  `Papers.arxiv_2205_15418.tendstoInProb_sdObtainedCount`: Mean, variance, and convergence in
  probability of $\frac{1}{n} S_n(s, \theta)$ to $\int_0^\theta q_s(\phi)\,d\phi$.
- `Papers.arxiv_2205_15418.tendsto_prob_sdIndivPrefRank_eq`: Convergence of the preference-rank
  law of agent $a_n(\theta)$ to $q_s(\theta)$.

## Source correspondence

- `arxiv.tex`, Section 5:
  , ,


## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_15418

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

/-! ### Limiting preference-rank density `sdQ` -/

/-- Limiting preference-rank density $q_s(\theta) = \theta^{s-1}(1 - \theta)$ for $s \ge 1$ under
Serial Dictatorship (extended by $0$ at $s = 0$). -/
noncomputable def sdQ (s : ℕ) (θ : ℝ) : ℝ := if s = 0 then 0 else θ ^ (s - 1) * (1 - θ)

/-- Unfolding lemma for `sdQ`. -/
theorem sdQ_def (s : ℕ) (θ : ℝ) : sdQ s θ = if s = 0 then 0 else θ ^ (s - 1) * (1 - θ) := rfl
@[simp] theorem sdQ_zero_left (θ : ℝ) : sdQ 0 θ = 0 := ite_eq_left rfl
@[simp] theorem sdQ_of_pos {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    sdQ s θ = θ ^ (s - 1) * (1 - θ) := ite_eq_right (by omega)

/-- Evaluation of `sdQ` at `s + 1`. -/
theorem sdQ_succ (s : ℕ) (θ : ℝ) : sdQ (s + 1) θ = θ ^ s * (1 - θ) := by
  rw [sdQ_of_pos (by omega), Nat.add_sub_cancel]

@[simp] theorem sdQ_one_right (s : ℕ) : sdQ s 1 = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact sdQ_zero_left 1
  · rw [sdQ_of_pos hs, sub_self, mul_zero]

/-- For `θ ∈ [0, 1]`, `sdQ s θ` is nonnegative. -/
theorem sdQ_nonneg {s : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 ≤ sdQ s θ := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · rw [sdQ_of_pos hs]; exact mul_nonneg (pow_nonneg h0 _) (sub_nonneg.mpr h1)

/-- The function `sdQ s` is continuous on `ℝ` for every `s : ℕ`. -/
theorem continuous_sdQ (s : ℕ) : Continuous (sdQ s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [show sdQ 0 = fun _ ↦ 0 from funext sdQ_zero_left]; exact continuous_const
  · rw [show sdQ s = fun θ : ℝ ↦ θ ^ (s - 1) * (1 - θ) from funext (sdQ_of_pos hs)]
    exact (continuous_pow (s - 1)).mul (continuous_const.sub continuous_id)

/-- For `θ ∈ [0, 1)`, the limiting rank probabilities `sdQ (s + 1) θ` sum to `1`. -/
theorem hasSum_sdQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) : HasSum (fun s : ℕ ↦ sdQ (s + 1) θ) 1 := by
  have h := (hasSum_geometric_of_lt_one h0 h1).mul_right (1 - θ)
  rw [inv_mul_cancel₀ (sub_ne_zero.mpr h1.ne')] at h
  exact h.congr_fun fun s ↦ (sdQ_succ s θ).symm

/-- Closed-form interval integral $\int_0^\theta q_s(\phi)\,d\phi = \frac{\theta^s}{s} -
\frac{\theta^{s+1}}{s+1}$ for $s \ge 1$. -/
theorem integral_sdQ {s : ℕ} (hs : 1 ≤ s) (θ : ℝ) :
    (∫ φ in (0 : ℝ)..θ, sdQ s φ) = θ ^ s / (s : ℝ) - θ ^ (s + 1) / ((s : ℝ) + 1) := by
  have h_eq : sdQ s = fun φ : ℝ ↦ φ ^ (s - 1) - φ ^ s := funext fun φ ↦ by
    rw [sdQ_of_pos hs, mul_sub, mul_one, ← pow_succ, Nat.sub_add_cancel hs]
  rw [h_eq, intervalIntegral.integral_sub ((continuous_pow (s - 1)).intervalIntegrable 0 θ)
    ((continuous_pow s).intervalIntegrable 0 θ), integral_pow, integral_pow]
  have hs_sub : s - 1 + 1 = s := Nat.sub_add_cancel hs
  rw [hs_sub, zero_pow (by omega), zero_pow (Nat.succ_ne_zero s), sub_zero, sub_zero,
    show ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) by exact_mod_cast hs_sub]

/-- Telescoping finite sum of `∫ φ in 0..θ, sdQ (s + 1) φ` over `s ∈ Finset.range k`. -/
theorem sum_range_integral_sdQ (k : ℕ) (θ : ℝ) :
    (∑ s ∈ Finset.range k, ∫ φ in (0 : ℝ)..θ, sdQ (s + 1) φ) = θ - θ ^ (k + 1) / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, integral_sdQ (by omega : 1 ≤ k + 1) θ]; push_cast; ring

/-- For every `θ ∈ [0, 1]`, the integrated rank probabilities `∫ φ in 0..θ, sdQ (s + 1) φ` sum to
`θ`. -/
theorem hasSum_integral_sdQ {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    HasSum (fun s : ℕ ↦ ∫ φ in (0 : ℝ)..θ, sdQ (s + 1) φ) θ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun s ↦
    intervalIntegral.integral_nonneg h0 fun φ hφ ↦ sdQ_nonneg hφ.1 (hφ.2.trans h1)]
  simp_rw [sum_range_integral_sdQ]
  have h_rem : Tendsto (fun k : ℕ ↦ θ ^ (k + 1) / ((k : ℝ) + 1)) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ by positivity) (fun k ↦ by
      simpa [one_div] using div_le_div_of_nonneg_right (pow_le_one₀ h0 h1)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using tendsto_const_nhds.sub h_rem

/-! ### Exact finite-market matching probabilities -/

private lemma bestRankIdx_eq_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (hS : S.Nonempty) (r : Fin n) :
    bestRankIdx σ S hS = r ↔ σ r ∈ S ∧ ∀ j : Fin n, j < r → σ j ∉ S := by
  refine ⟨fun h ↦ h ▸ ⟨by rw [← bestItem_def]; exact bestItem_mem σ S hS,
    fun j hj ↦ not_mem_of_lt_bestRankIdx σ S hS hj⟩, fun ⟨hrS, hlt⟩ ↦ ?_⟩
  rcases lt_or_eq_of_le (by simpa using bestRankIdx_le_symm_of_mem σ S hS hrS) with h | h
  · exact absurd (by rw [← bestItem_def]; exact bestItem_mem σ S hS) (hlt _ h)
  · exact h

private lemma mem_image_symm_iff {n : ℕ} (T : Finset (Fin n)) (σ : Equiv.Perm (Fin n))
    (x : Fin n) : x ∈ T.image σ.symm ↔ σ x ∈ T :=
  Finset.mem_image.trans ⟨fun ⟨_, hy, h⟩ ↦ by rwa [← h, σ.apply_symm_apply],
    fun hx ↦ ⟨σ x, hx, σ.symm_apply_apply x⟩⟩

private lemma card_perm_image_symm_eq {n : ℕ} (T U : Finset (Fin n)) (hcard : U.card = T.card) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ T.image σ.symm = U)).card =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ T.image σ.symm = T)).card := by
  let eSub : {x : Fin n // x ∈ U} ≃ {x : Fin n // x ∈ T} := Finset.equivOfCardEq hcard
  let τ : Equiv.Perm (Fin n) := eSub.extendSubtype
  have hτ : ∀ x : Fin n, τ x ∈ T ↔ x ∈ U := fun x ↦
    ⟨fun hx ↦ by by_contra hnot; exact Equiv.extendSubtype_not_mem eSub x hnot hx,
     fun hx ↦ Equiv.extendSubtype_mem eSub x hx⟩
  refine Finset.card_bij (fun σ _ ↦ τ.symm.trans σ) (fun σ hσ ↦ ?_)
    (fun _ _ _ _ h ↦ Equiv.ext fun x ↦ by simpa [Equiv.trans_apply] using Equiv.congr_fun h (τ x))
    (fun σ hσ ↦ ?_)
  · rw [Finset.mem_filter] at hσ ⊢; refine ⟨Finset.mem_univ _, Finset.ext fun y ↦ ?_⟩
    have hU := Finset.ext_iff.mp hσ.2 (τ.symm y)
    rw [mem_image_symm_iff] at hU ⊢; change σ (τ.symm y) ∈ T ↔ y ∈ T; rw [hU]
    exact ⟨fun hy ↦ by simpa using (hτ (τ.symm y)).mpr hy,
      fun hy ↦ (hτ (τ.symm y)).mp (by simpa using hy)⟩
  · rw [Finset.mem_filter] at hσ
    refine ⟨τ.trans σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun x ↦ ?_⟩,
      Equiv.ext fun x ↦ by simp [Equiv.trans_apply]⟩
    have hT := Finset.ext_iff.mp hσ.2 (τ x); rw [mem_image_symm_iff] at hT ⊢; exact hT.trans (hτ x)

private lemma card_powersetCard_filter_Iio {n m s : ℕ} (hm : m < n) (hs1 : 1 ≤ s)
    (hsm : s ≤ m + 1) :
    (((Finset.univ : Finset (Fin n)).powersetCard m).filter
        (fun U ↦ (⟨s - 1, by omega⟩ : Fin n) ∉ U ∧
          Finset.Iio (⟨s - 1, by omega⟩ : Fin n) ⊆ U)).card =
      Nat.choose (n - s) (m + 1 - s) := by
  let r : Fin n := ⟨s - 1, by omega⟩
  rw [show Nat.choose (n - s) (m + 1 - s) = ((Finset.Ioi r).powersetCard (m + 1 - s)).card by
    rw [Finset.card_powersetCard, Fin.card_Ioi]; dsimp [r]; congr 1; omega]
  refine Finset.card_bij (fun U _ ↦ U \ Finset.Iio r) ?_ ?_ ?_
  · intro U hU; rw [Finset.mem_filter, Finset.mem_powersetCard] at hU; rw [Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · rw [Finset.mem_sdiff, Finset.mem_Iio, not_lt] at hx
      refine Finset.mem_Ioi.mpr (lt_of_le_of_ne hx.2 fun h_eq ↦ ?_)
      rw [← h_eq] at hx; exact hU.2.1 hx.1
    · rw [Finset.card_sdiff_of_subset hU.2.2, hU.1.2, Fin.card_Iio]; dsimp [r]; omega
  · intro U₁ hU₁ U₂ hU₂ h_eq; rw [Finset.mem_filter] at hU₁ hU₂
    rw [← Finset.union_sdiff_of_subset hU₁.2.2, ← Finset.union_sdiff_of_subset hU₂.2.2, h_eq]
  · intro V hV; rw [Finset.mem_powersetCard] at hV
    have hdisj : Disjoint (Finset.Iio r) V := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      lt_asymm (Finset.mem_Iio.mp hx1) (Finset.mem_Ioi.mp (hV.1 hx2))
    refine ⟨Finset.Iio r ∪ V, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, ⟨?_, Finset.subset_union_left⟩⟩,
      Finset.union_sdiff_cancel_left hdisj⟩
    · rw [Finset.card_union_of_disjoint hdisj, Fin.card_Iio, hV.2]; dsimp [r]; omega
    · rw [Finset.mem_union, Finset.mem_Iio]
      rintro (hlt | hrV); exacts [lt_irrefl r hlt, lt_irrefl r (Finset.mem_Ioi.mp (hV.1 hrV))]

private lemma card_filter_perm_image_symm {n : ℕ} (T : Finset (Fin n)) (Q : Finset (Fin n) → Prop)
    [DecidablePred Q] :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Q (T.image σ.symm))).card =
      (((Finset.univ : Finset (Fin n)).powersetCard T.card).filter Q).card *
        (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ T.image σ.symm = T)).card := by
  have h_maps : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Q (T.image σ.symm)),
      T.image σ.symm ∈ ((Finset.univ : Finset (Fin n)).powersetCard T.card).filter Q := fun σ hσ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_image_of_injective _ σ.symm.injective⟩, (Finset.mem_filter.mp hσ).2⟩
  rw [Finset.card_eq_sum_card_fiberwise h_maps, Finset.sum_congr rfl fun U hU ↦ ?_,
    Finset.sum_const, smul_eq_mul]
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
  rw [show (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ Q (T.image σ.symm))).filter
      (fun σ ↦ T.image σ.symm = U) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ T.image σ.symm = U) by
    ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h ↦ ⟨h ▸ hU.2, h⟩⟩]
  exact card_perm_image_symm_eq T U hU.1.2

private lemma perm_prob_bestRankIdx_eq {n m s : ℕ} (hm : m < n) (hs1 : 1 ≤ s) (hsm : s ≤ m + 1)
    (A : Finset (Fin n)) (hA : A.Nonempty) (hcardA : A.card = n - m) :
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ * ((Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) ↦ (bestRankIdx σ A hA : ℕ) + 1 = s)).card : ℝ) =
      (Nat.choose (n - s) (m + 1 - s) : ℝ) / (Nat.choose n m : ℝ) := by
  classical
  let T : Finset (Fin n) := Finset.univ \ A
  have hcardT : T.card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
      hcardA]; omega
  let r : Fin n := ⟨s - 1, by omega⟩
  let P : Finset (Fin n) → Prop := fun U ↦ r ∉ U ∧ Finset.Iio r ⊆ U
  have h_equiv : ∀ σ : Equiv.Perm (Fin n),
      ((bestRankIdx σ A hA : ℕ) + 1 = s) ↔ P (T.image σ.symm) := fun σ ↦ by
    rw [show ((bestRankIdx σ A hA : ℕ) + 1 = s) ↔ bestRankIdx σ A hA = r by
      rw [Fin.ext_iff]; dsimp [r]; omega, bestRankIdx_eq_iff]; dsimp [P, T]
    refine ⟨fun ⟨hrA, hlt⟩ ↦ ⟨fun hr ↦ (Finset.mem_sdiff.mp
      ((mem_image_symm_iff _ _ _).mp hr)).2 hrA, fun j hj ↦ (mem_image_symm_iff _ _ _).mpr
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hlt j (Finset.mem_Iio.mp hj)⟩)⟩,
      fun ⟨hrT, hsub⟩ ↦ ⟨?_, fun j hj hjA ↦ (Finset.mem_sdiff.mp
        ((mem_image_symm_iff _ _ _).mp (hsub (Finset.mem_Iio.mpr hj)))).2 hjA⟩⟩
    by_contra hrA
    exact hrT ((mem_image_symm_iff _ _ _).mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hrA⟩))
  let c : ℕ := (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ T.image σ.symm = T)).card
  have hc_pos : 0 < c := Finset.card_pos.mpr
    ⟨Equiv.refl (Fin n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  have h_total : Fintype.card (Equiv.Perm (Fin n)) = Nat.choose n m * c := by
    simpa [hcardT, Finset.card_powersetCard, c] using card_filter_perm_image_symm T (fun _ ↦ True)
  have h_good : (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) ↦ (bestRankIdx σ A hA : ℕ) + 1 = s)).card =
      Nat.choose (n - s) (m + 1 - s) * c := by
    rw [show Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ (bestRankIdx σ A hA : ℕ) + 1 = s) =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ P (T.image σ.symm)) by
      ext σ; simp [h_equiv σ], card_filter_perm_image_symm T P]
    dsimp [P, r]; rw [hcardT, card_powersetCard_filter_Iio hm hs1 hsm]
  have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
  have hch_ne : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm.le).ne'
  rw [h_total, h_good, Nat.cast_mul, Nat.cast_mul]; field_simp [hc_ne, hch_ne]

private def updateProfile {n : ℕ} (π : Profile n) (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    Profile n := Function.update (π : Fin n → Equiv.Perm (Fin n)) a σ
private lemma updateProfile_self {n : ℕ} (π : Profile n) (a : Fin n) (σ : Equiv.Perm (Fin n)) :
    updateProfile π a σ a = σ := by dsimp [updateProfile]; exact Function.update_self a σ π
private lemma updateProfile_of_ne {n : ℕ} (π : Profile n) {a b : Fin n} (hb : b ≠ a)
    (σ : Equiv.Perm (Fin n)) : updateProfile π a σ b = π b := by
  dsimp [updateProfile]; exact Function.update_of_ne hb σ π

private lemma sdAvailBefore_congr {n : ℕ} {π₁ π₂ : Profile n} {k : ℕ}
    (h : ∀ b : Fin n, (b : ℕ) < k → π₁ b = π₂ b) :
    sdAvailBefore n π₁ k = sdAvailBefore n π₂ k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have ih_j := ih fun b hb ↦ h b (Nat.lt_succ_of_lt hb)
    rw [sdAvailBefore_succ, sdAvailBefore_succ]
    by_cases hj : j < n ∧ (sdAvailBefore n π₁ j).Nonempty
    · rw [dite_eq_left hj, dite_eq_left ⟨hj.1, ih_j ▸ hj.2⟩]
      simp_rw [ih_j, h ⟨j, hj.1⟩ (Nat.lt_succ_self j)]
    · rw [dite_eq_right hj, dite_eq_right (by rwa [← ih_j]), ih_j]

private lemma sdPrefRank_updateProfile_self {n : ℕ} (π : Profile n) (a : Fin n)
    (σ : Equiv.Perm (Fin n)) : sdPrefRank n (updateProfile π a σ) a =
      (bestRankIdx σ (sdAvailBefore n π (a : ℕ)) (sdAvailBefore_nonempty n π a) : ℕ) + 1 := by
  rw [sdPrefRank_def, sdMatch_def, updateProfile_self, symm_bestItem_eq_bestRankIdx]
  congr 2; simp_rw [sdAvailBefore_congr fun b hb ↦ updateProfile_of_ne π (Fin.ne_of_lt hb) σ]
private lemma sdPrefRank_updateProfile_of_lt {n : ℕ} (π : Profile n) {a₁ a₂ : Fin n}
    (hlt : a₁ < a₂) (σ : Equiv.Perm (Fin n)) :
    sdPrefRank n (updateProfile π a₂ σ) a₁ = sdPrefRank n π a₁ := by
  rw [sdPrefRank_def, sdPrefRank_def, sdMatch_def, sdMatch_def,
    updateProfile_of_ne π (Fin.ne_of_lt hlt) σ]
  congr 2; simp_rw [sdAvailBefore_congr fun b hb ↦
    updateProfile_of_ne π (Fin.ne_of_lt (hb.trans hlt)) σ]
private lemma icMeasure_eq_uniformOn (n : ℕ) :
    icMeasure n = ProbabilityTheory.uniformOn Set.univ := rfl

private lemma integral_icMeasure {n : ℕ} (f : Profile n → ℝ) :
    ∫ π, f π ∂(icMeasure n) = (Fintype.card (Profile n) : ℝ)⁻¹ * ∑ π : Profile n, f π := by
  rw [integral_fintype (Integrable.of_finite)]
  have hsing : ∀ π : Profile n, (icMeasure n).real {π} = (Fintype.card (Profile n) : ℝ)⁻¹ :=
    fun _ ↦ by rw [icMeasure_eq_uniformOn, Measure.real_def, ProbabilityTheory.uniformOn_univ,
      Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast,
      one_div]
  simp_rw [smul_eq_mul, hsing, ← Finset.mul_sum]

private lemma integral_icMeasure_eq_avg_update {n : ℕ} (a : Fin n) (f : Profile n → ℝ) :
    ∫ π, f π ∂(icMeasure n) = ∫ π, ((Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), f (updateProfile π a σ)) ∂(icMeasure n) := by
  rw [integral_icMeasure, integral_icMeasure, ← Finset.mul_sum]; congr 1
  have h_inv : ∀ (τ : Equiv.Perm (Fin n)) (π : Profile n),
      updateProfile (updateProfile π a (τ * π a)) a (τ⁻¹ * updateProfile π a (τ * π a) a) = π :=
    fun τ π ↦ funext fun b ↦ by
      by_cases hb : b = a
      · subst hb; simp [updateProfile_self]
      · simp [updateProfile_of_ne _ hb]
  have h_shift : ∀ τ : Equiv.Perm (Fin n),
      (∑ π : Profile n, f π) = ∑ π : Profile n, f (updateProfile π a (τ * π a)) := fun τ ↦
    (Equiv.sum_comp ⟨fun π ↦ updateProfile π a (τ * π a), fun π ↦ updateProfile π a (τ⁻¹ * π a),
      h_inv τ, fun π ↦ by simpa using h_inv τ⁻¹ π⟩ f).symm
  have h_sum : (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ π : Profile n, f π =
      ∑ π : Profile n, ∑ σ : Equiv.Perm (Fin n), f (updateProfile π a σ) := by
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const,
      Finset.sum_congr rfl fun τ _ ↦ h_shift τ, Finset.sum_comm]
    exact Finset.sum_congr rfl fun π _ ↦
      Equiv.sum_comp (Equiv.mulRight (π a)) (fun σ ↦ f (updateProfile π a σ))
  rw [← h_sum, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

private def sdInd (n s : ℕ) (a : Fin n) (π : Profile n) : ℝ :=
  if sdPrefRank n π a = s then 1 else 0

private lemma integral_sdInd (n s : ℕ) (a : Fin n) :
    ∫ π, sdInd n s a π ∂(icMeasure n) =
      (icMeasure n).real {π : Profile n | sdPrefRank n π a = s} := by
  rw [show sdInd n s a = Set.indicator {π : Profile n | sdPrefRank n π a = s} (fun _ ↦ (1 : ℝ)) from
    funext fun _ ↦ by dsimp [sdInd]; split_ifs with h <;> simp [h],
    integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]

private lemma avg_update_sdInd_eq {n s : ℕ} (a : Fin n) (hs1 : 1 ≤ s) (hsa : s ≤ (a : ℕ) + 1)
    (π : Profile n) : (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
      ∑ σ : Equiv.Perm (Fin n), sdInd n s a (updateProfile π a σ) =
      (Nat.choose (n - s) ((a : ℕ) + 1 - s) : ℝ) / (Nat.choose n (a : ℕ) : ℝ) := by
  rw [show ∑ σ : Equiv.Perm (Fin n), sdInd n s a (updateProfile π a σ) =
    ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦
      (bestRankIdx σ (sdAvailBefore n π (a : ℕ))
        (sdAvailBefore_nonempty n π a) : ℕ) + 1 = s)).card : ℝ) by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    dsimp [sdInd]; rw [sdPrefRank_updateProfile_self]; split_ifs <;> simp]
  exact perm_prob_bestRankIdx_eq a.isLt hs1 hsa (sdAvailBefore n π (a : ℕ))
    (sdAvailBefore_nonempty n π a) (card_sdAvailBefore n π a.isLt.le)

/-- Under Impartial Culture preferences, the probability that agent `a : Fin n` obtains his `s`-th
preference in Serial Dictatorship is $\binom{n - s}{a + 1 - s} / \binom{n}{a}$ for
$1 \le s \le a + 1$. -/
theorem prob_sdPrefRank_eq_of_mem {n s : ℕ} (a : Fin n) (hs1 : 1 ≤ s) (hsa : s ≤ (a : ℕ) + 1) :
    (icMeasure n).real {π : Profile n | sdPrefRank n π a = s} =
      (Nat.choose (n - s) ((a : ℕ) + 1 - s) : ℝ) / (Nat.choose n (a : ℕ) : ℝ) := by
  rw [← integral_sdInd, integral_icMeasure_eq_avg_update a]
  simp_rw [avg_update_sdInd_eq a hs1 hsa]; rw [integral_const, probReal_univ, one_smul]

/-- Under Impartial Culture preferences, the probability that agent `a : Fin n` obtains preference
rank `s` outside `[1, a.val + 1]` is `0`. -/
theorem prob_sdPrefRank_eq_zero_of_not_mem {n s : ℕ} (a : Fin n) (hs : s = 0 ∨ (a : ℕ) + 1 < s) :
    (icMeasure n).real {π : Profile n | sdPrefRank n π a = s} = 0 := by
  rw [show {π : Profile n | sdPrefRank n π a = s} = ∅ from Set.ext fun π ↦ by
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    have := sdPrefRank_bounds n π a; omega, measureReal_empty]

/-- The last agent in Serial Dictatorship is equally likely (`1 / n`) to obtain each preference
rank `1 ≤ s ≤ n`. -/
theorem prob_sdPrefRank_last_eq {n s : ℕ} (hn : 0 < n) (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    (icMeasure n).real
        {π : Profile n | sdPrefRank n π ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = s} = 1 / (n : ℝ) := by
  rw [prob_sdPrefRank_eq_of_mem ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ hs1 (by simp; omega)]
  have hsymm := Nat.choose_symm (by omega : 1 ≤ n); rw [Nat.choose_one_right] at hsymm
  simp only [show (n - 1) + 1 - s = n - s by omega, Nat.choose_self, hsymm, Nat.cast_one]

private lemma choose_ratio_eq_prod {n m s : ℕ} (hm : m < n) (hs1 : 1 ≤ s) (hsm : s ≤ m + 1) :
    (Nat.choose (n - s) (m + 1 - s) : ℝ) / (Nat.choose n m : ℝ) = (1 - (m : ℝ) / (n : ℝ)) *
      ∏ j ∈ Finset.Ico 1 s, (((m + 1 - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) := by
  induction s with
  | zero => omega
  | succ k ih =>
    have hch_ne : (Nat.choose n m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm.le).ne'
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Finset.Ico_self, Finset.prod_empty, mul_one, Nat.add_sub_cancel]
      have h_id : n * Nat.choose (n - 1) m = Nat.choose n m * (n - m) := by
        rw [← Nat.choose_symm (by omega : m ≤ n - 1), ← Nat.choose_symm hm.le]
        have h1 := Nat.add_one_mul_choose_eq (n - 1) (n - 1 - m)
        rwa [show n - 1 + 1 = n by omega, show n - 1 - m + 1 = n - m by omega] at h1
      have h_cast := congrArg (Nat.cast (R := ℝ)) h_id
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hm.le] at h_cast
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hn_ne, hch_ne]; linarith
    · rw [Finset.prod_Ico_succ_top hk, ← mul_assoc, ← ih hk (by omega)]
      have h_step : ((n - k : ℕ) : ℝ) * (Nat.choose (n - (k + 1)) (m + 1 - (k + 1)) : ℝ) =
          (Nat.choose (n - k) (m + 1 - k) : ℝ) * ((m + 1 - k : ℕ) : ℝ) := by
        exact_mod_cast (by rw [show n - k = (n - (k + 1)) + 1 by omega,
          show m + 1 - k = (m + 1 - (k + 1)) + 1 by omega]; exact Nat.add_one_mul_choose_eq _ _ :
          (n - k) * Nat.choose (n - (k + 1)) (m + 1 - (k + 1)) =
            Nat.choose (n - k) (m + 1 - k) * (m + 1 - k))
      have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnk_ne, hch_ne]; linarith

/-- Multiplicative representation $(1 - \frac{a}{n}) \prod_{j=1}^{s-1} \frac{a + 1 - j}{n - j}$ of
the Serial Dictatorship preference-rank probability for `1 ≤ s ≤ a.val + 1`. -/
theorem prob_sdPrefRank_eq_prod {n s : ℕ} (a : Fin n) (hs1 : 1 ≤ s) (hsa : s ≤ (a : ℕ) + 1) :
    (icMeasure n).real {π : Profile n | sdPrefRank n π a = s} = (1 - ((a : ℕ) : ℝ) / (n : ℝ)) *
      ∏ j ∈ Finset.Ico 1 s, ((((a : ℕ) + 1 - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ)) := by
  rw [prob_sdPrefRank_eq_of_mem a hs1 hsa]; exact choose_ratio_eq_prod a.isLt hs1 hsa

/-! ### Group preference-rank asymptotics -/

private lemma sdObtainedCount_eq_sum_sdInd (n s : ℕ) (θ : ℝ) (π : Profile n) :
    sdObtainedCount n s θ π = ∑ a ∈ initialAgents n θ, sdInd n s a π := by
  rw [sdObtainedCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [sdInd]; split_ifs <;> simp

private lemma integral_sdInd_mul_of_ne {n s : ℕ} {a₁ a₂ : Fin n} (hne : a₁ ≠ a₂) :
    ∫ π, sdInd n s a₁ π * sdInd n s a₂ π ∂(icMeasure n) =
      (∫ π, sdInd n s a₁ π ∂(icMeasure n)) * (∫ π, sdInd n s a₂ π ∂(icMeasure n)) := by
  have h_lt : ∀ {b₁ b₂ : Fin n}, b₁ < b₂ → ∫ π, sdInd n s b₁ π * sdInd n s b₂ π ∂(icMeasure n) =
      (∫ π, sdInd n s b₁ π ∂(icMeasure n)) * (∫ π, sdInd n s b₂ π ∂(icMeasure n)) := by
    intro b₁ b₂ hlt; rw [integral_sdInd n s b₂]
    by_cases hs : 1 ≤ s ∧ s ≤ (b₂ : ℕ) + 1
    · rw [prob_sdPrefRank_eq_of_mem b₂ hs.1 hs.2, integral_icMeasure_eq_avg_update b₂]
      have h_in : ∀ π : Profile n, (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin n),
            sdInd n s b₁ (updateProfile π b₂ σ) * sdInd n s b₂ (updateProfile π b₂ σ) =
          sdInd n s b₁ π * ((Nat.choose (n - s) ((b₂ : ℕ) + 1 - s) : ℝ) /
            (Nat.choose n (b₂ : ℕ) : ℝ)) := fun π ↦ by
        rw [show ∑ σ : Equiv.Perm (Fin n),
            sdInd n s b₁ (updateProfile π b₂ σ) * sdInd n s b₂ (updateProfile π b₂ σ) =
            sdInd n s b₁ π * ∑ σ : Equiv.Perm (Fin n), sdInd n s b₂ (updateProfile π b₂ σ) by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
          dsimp [sdInd]; rw [sdPrefRank_updateProfile_of_lt π hlt σ],
          ← mul_assoc, mul_comm _ (sdInd n s b₁ π), mul_assoc, avg_update_sdInd_eq b₂ hs.1 hs.2 π]
      simp_rw [h_in]; exact integral_mul_const _ _
    · rw [prob_sdPrefRank_eq_zero_of_not_mem b₂ (by omega), mul_zero]
      simp_rw [show ∀ π : Profile n, sdInd n s b₁ π * sdInd n s b₂ π = 0 from fun π ↦ by
        have hne_s : sdPrefRank n π b₂ ≠ s := by have := sdPrefRank_bounds n π b₂; omega
        change sdInd n s b₁ π * (if sdPrefRank n π b₂ = s then 1 else 0) = 0
        rw [ite_eq_right hne_s, mul_zero], integral_zero]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h_lt hlt
  · simp_rw [mul_comm (sdInd n s a₁ _)]; rw [h_lt hgt, mul_comm]

/-- Expected number of agents in `initialAgents n θ` matched to their `s`-th preference in Serial
Dictatorship. -/
theorem integral_sdObtainedCount (n s : ℕ) (θ : ℝ) :
    ∫ π, sdObtainedCount n s θ π ∂(icMeasure n) =
      ∑ a ∈ initialAgents n θ, (icMeasure n).real {π : Profile n | sdPrefRank n π a = s} := by
  simp_rw [sdObtainedCount_eq_sum_sdInd]
  rw [integral_finsetSum (initialAgents n θ) (fun _ _ ↦ Integrable.of_finite)]
  exact Finset.sum_congr rfl fun a _ ↦ integral_sdInd n s a

/-- Exact variance $\sum_{a \in A_n(\theta)} p_{a,n}(1 - p_{a,n})$ of `sdObtainedCount n s θ`. -/
theorem variance_sdObtainedCount (n s : ℕ) (θ : ℝ) :
    ProbabilityTheory.variance (sdObtainedCount n s θ) (icMeasure n) =
      ∑ a ∈ initialAgents n θ, (icMeasure n).real {π : Profile n | sdPrefRank n π a = s} *
        (1 - (icMeasure n).real {π : Profile n | sdPrefRank n π a = s}) := by
  rw [ProbabilityTheory.variance_eq_sub (MemLp.of_discrete), integral_sdObtainedCount]
  simp_rw [Pi.pow_apply]
  let A := initialAgents n θ
  let p : Fin n → ℝ := fun a ↦ (icMeasure n).real {π : Profile n | sdPrefRank n π a = s}
  have h_int_sq : ∫ π, sdObtainedCount n s θ π ^ 2 ∂(icMeasure n) =
      ∑ a ∈ A, ∑ b ∈ A, ∫ π, sdInd n s a π * sdInd n s b π ∂(icMeasure n) := by
    simp_rw [show ∀ π : Profile n, sdObtainedCount n s θ π ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, sdInd n s a π * sdInd n s b π from
      fun _ ↦ by rw [sdObtainedCount_eq_sum_sdInd, sq, Finset.sum_mul_sum]]
    rw [integral_finsetSum A (fun _ _ ↦ Integrable.of_finite)]
    exact Finset.sum_congr rfl fun _ _ ↦ integral_finsetSum A (fun _ _ ↦ Integrable.of_finite)
  change (∫ π, sdObtainedCount n s θ π ^ 2 ∂(icMeasure n)) - (∑ a ∈ A, p a) ^ 2 =
    ∑ a ∈ A, p a * (1 - p a)
  rw [h_int_sq, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase A _ ha, show
    (∫ π, sdInd n s a π * sdInd n s a π ∂(icMeasure n)) - p a * p a = p a * (1 - p a) by
      simp_rw [show ∀ π : Profile n, sdInd n s a π * sdInd n s a π = sdInd n s a π from fun _ ↦ by
        dsimp [sdInd]; split_ifs <;> ring]
      rw [integral_sdInd]; dsimp [p]; ring, Finset.sum_eq_zero fun b hb ↦ by
      rw [integral_sdInd_mul_of_ne (Finset.ne_of_mem_erase hb).symm, integral_sdInd,
        integral_sdInd]; dsimp [p]; ring, add_zero]

/-- The variance of `sdObtainedCount n s θ` is at most its expectation. -/
theorem variance_sdObtainedCount_le_integral (n s : ℕ) (θ : ℝ) :
    ProbabilityTheory.variance (sdObtainedCount n s θ) (icMeasure n) ≤
      ∫ π, sdObtainedCount n s θ π ∂(icMeasure n) := by
  rw [variance_sdObtainedCount, integral_sdObtainedCount]
  exact Finset.sum_le_sum fun a _ ↦ by
    nlinarith [measureReal_nonneg (μ := icMeasure n) (s := {π : Profile n | sdPrefRank n π a = s})]

private lemma tendsto_floor_div_succ {x : ℝ} (hx : 0 ≤ x) :
    Filter.Tendsto (fun n : ℕ ↦ (⌊((n + 1 : ℕ) : ℝ) * x⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds x) := by
  suffices h : Filter.Tendsto (fun n : ℕ ↦ x - (⌊((n + 1 : ℕ) : ℝ) * x⌋₊ : ℝ) / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) by simpa using (tendsto_const_nhds (x := x)).sub h
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    exact sub_nonneg.mpr ((div_le_iff₀' hn).mpr (Nat.floor_le (mul_nonneg hn.le hx)))
  · have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * x)
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, sub_le_iff_le_add, ← add_div,
      le_div_iff₀' hn]; linarith

private lemma tendsto_prob_sdPrefRank_of_seq {s : ℕ} {x : ℝ} (hs : 1 ≤ s) (hx0 : 0 < x)
    {k : ℕ → ℕ} (hk_le : ∀ᶠ n in Filter.atTop, k n ≤ n + 1)
    (hk_lim : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n : ℕ ↦ if hk : 1 ≤ k n ∧ k n ≤ n + 1 then
      (icMeasure (n + 1)).real {π : Profile (n + 1) | sdPrefRank (n + 1) π ⟨k n - 1, by omega⟩ = s}
      else 0) Filter.atTop (nhds (sdQ s x)) := by
  have h_inv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h_mul_inv : ∀ c : ℝ, Filter.Tendsto (fun n : ℕ ↦ c / ((n + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := fun c ↦ by
    have hc := (tendsto_const_nhds (x := c)).mul h_inv; rw [mul_zero] at hc
    exact hc.congr fun _ ↦ (div_eq_mul_one_div c _).symm
  have h_ev_gt : ∀ᶠ n in Filter.atTop, s < k n := by
    filter_upwards [(h_mul_inv s).eventually_lt hk_lim hx0] with n hn
    exact Nat.cast_lt.mp ((div_lt_div_iff_of_pos_right (by positivity)).mp hn)
  have h1 : Filter.Tendsto (fun n : ℕ ↦ 1 - ((k n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)))
      Filter.atTop (nhds (1 - x)) := by simpa using tendsto_const_nhds.sub (hk_lim.sub h_inv)
  have hfactor : ∀ j : ℕ, Filter.Tendsto
      (fun n : ℕ ↦ ((k n : ℝ) / ((n + 1 : ℕ) : ℝ) - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) /
        (1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ))) Filter.atTop (nhds x) := fun j ↦ by
    have hj := (hk_lim.sub (h_mul_inv j)).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (h_mul_inv j)) (by norm_num)
    rwa [sub_zero, sub_zero, div_one] at hj
  have h2 : ∀ S : Finset ℕ, Filter.Tendsto (fun n : ℕ ↦ ∏ j ∈ S,
      (((k n : ℝ) / ((n + 1 : ℕ) : ℝ) - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) /
        (1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ)))) Filter.atTop (nhds (∏ _j ∈ S, x)) := fun S ↦
    Finset.induction_on S (by simp) fun j T hjT ih ↦ by
      simp_rw [Finset.prod_insert hjT]; exact (hfactor j).mul ih
  have h_lim := h1.mul (h2 (Finset.Ico 1 s))
  rw [Finset.prod_const, Nat.card_Ico, mul_comm (1 - x), ← sdQ_of_pos hs] at h_lim
  refine h_lim.congr' ?_
  filter_upwards [hk_le, h_ev_gt] with n hkn hsk
  have hk_cond : 1 ≤ k n ∧ k n ≤ n + 1 := ⟨by omega, hkn⟩
  rw [dite_eq_left hk_cond, prob_sdPrefRank_eq_prod ⟨k n - 1, by omega⟩ hs (by simp; omega)]
  have hn_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  congr 1
  · dsimp; rw [Nat.cast_sub hk_cond.1, Nat.cast_one, sub_div]
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj; dsimp
    have hnj_ne : ((n + 1 : ℕ) : ℝ) - (j : ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_lt.mpr (by omega : j < n + 1)).ne'
    rw [show k n - 1 + 1 - j = k n - j by omega, Nat.cast_sub (by omega : j ≤ k n),
      Nat.cast_sub (by omega : j ≤ n + 1)]
    field_simp [hn_ne, hnj_ne]

/-- For `1 ≤ s` and `θ ∈ [0, 1]`, `(1 / n) * E[S_n(s, θ)] → ∫ φ in 0..θ, sdQ s φ` as `n → ∞`. -/
theorem tendsto_mean_sdObtainedCount {s : ℕ} {θ : ℝ} (hs : 1 ≤ s) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∫ π, sdObtainedCount n s θ π ∂(icMeasure n))
      Filter.atTop (nhds (∫ φ in (0 : ℝ)..θ, sdQ s φ)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  rcases eq_or_lt_of_le h0 with rfl | hθ_pos
  · have h_empty : ∀ n : ℕ, initialAgents (n + 1) 0 = ∅ := fun n ↦ Finset.card_eq_zero.mp
      (by rw [card_initialAgents (n + 1) le_rfl zero_le_one, mul_zero, Nat.floor_zero])
    simp_rw [integral_sdObtainedCount, h_empty, Finset.sum_empty, mul_zero,
      intervalIntegral.integral_same]; exact tendsto_const_nhds
  · let I : ∀ n : ℕ, Fin (n + 1) → Set ℝ := fun n a ↦
      Set.Ico (((a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ((((a : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))
    let g : ∀ n : ℕ, Fin (n + 1) → ℝ → ℝ := fun n a ↦
      (I n a).indicator (fun _ ↦ (icMeasure (n + 1)).real {π | sdPrefRank (n + 1) π a = s})
    let F : ℕ → ℝ → ℝ := fun n φ ↦ ∑ a ∈ initialAgents (n + 1) θ, g n a φ
    have hmem_I : ∀ (n : ℕ) (a : Fin (n + 1)) {φ : ℝ}, 0 ≤ φ →
        (φ ∈ I n a ↔ ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ = (a : ℕ)) := fun n a {φ} hφ0 ↦ by
      have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      rw [Nat.floor_eq_iff (mul_nonneg hn.le hφ0), Set.mem_Ico, div_le_iff₀' hn, lt_div_iff₀' hn,
        Nat.cast_add (a : ℕ) 1, Nat.cast_one]
    have hF_eval : ∀ (n : ℕ) {φ : ℝ}, 0 ≤ φ →
        F n φ = if hm : ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * θ⌋₊ then
          (icMeasure (n + 1)).real {π | sdPrefRank (n + 1) π ⟨⌊((n + 1 : ℕ) : ℝ) * φ⌋₊,
            hm.trans_le (Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) h1))⟩ = s}
        else 0 := fun n {φ} hφ0 ↦ by
      dsimp [F, g]; split_ifs with hm
      · let a₀ : Fin (n + 1) := ⟨⌊((n + 1 : ℕ) : ℝ) * φ⌋₊,
          hm.trans_le (Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) h1))⟩
        rw [Finset.sum_eq_single a₀]
        · exact Set.indicator_of_mem ((hmem_I n a₀ hφ0).mpr rfl) _
        · exact fun b _ hb ↦ Set.indicator_of_notMem
            (fun hφb ↦ hb (Fin.ext ((hmem_I n b hφ0).mp hφb).symm)) _
        · exact fun hnot ↦ absurd ((mem_initialAgents_iff_lt_floor h0 a₀).mpr hm) hnot
      · exact Finset.sum_eq_zero fun a ha ↦ Set.indicator_of_notMem (fun hφa ↦ hm
          (((hmem_I n a hφ0).mp hφa).trans_lt ((mem_initialAgents_iff_lt_floor h0 a).mp ha))) _
    have h_int_eq : ∀ n : ℕ, (∫ φ in (0 : ℝ)..θ, F n φ) =
        (1 / ((n + 1 : ℕ) : ℝ)) * ∫ π, sdObtainedCount (n + 1) s θ π ∂(icMeasure (n + 1)) := by
      intro n; have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have h_int_g : ∀ a ∈ initialAgents (n + 1) θ, IntervalIntegrable (g n a) volume 0 θ :=
        fun a _ ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le h0).mpr
          ((integrableOn_const (by simp)).indicator measurableSet_Ico)
      rw [intervalIntegral.integral_finsetSum h_int_g, integral_sdObtainedCount, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have h_rel : ((((a : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ θ := (div_le_iff₀' hn).mpr
        ((Nat.le_floor_iff (mul_nonneg hn.le h0)).mp ((mem_initialAgents_iff_lt_floor h0 a).mp ha))
      have h_sub : I n a ⊆ Set.Ico 0 θ := fun φ hφ ↦
        ⟨le_trans (by positivity) hφ.1, hφ.2.trans_le h_rel⟩
      have hle_end : (((a : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          ((((a : ℕ) + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) hn.le
      rw [intervalIntegral.integral_of_le h0, ← setIntegral_congr_set Ico_ae_eq_Ioc,
        setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.mpr h_sub, setIntegral_const,
        smul_eq_mul, Real.volume_real_Ico_of_le hle_end, Nat.cast_add, Nat.cast_one]; ring
    simp_rw [← h_int_eq]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun φ hφ ↦ ?_) intervalIntegrable_const ?_
    · rw [show F n = ∑ a ∈ initialAgents (n + 1) θ, g n a from funext fun φ ↦
        (Finset.sum_apply φ _ _).symm]
      exact Finset.aestronglyMeasurable_sum _ fun _ _ ↦
        aestronglyMeasurable_const.indicator measurableSet_Ico
    · rw [Set.uIoc_of_le h0] at hφ; rw [hF_eval n hφ.1.le]; split_ifs
      · rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      · simp
    · filter_upwards [MeasureTheory.ae_iff.mpr (by simp : volume {φ : ℝ | ¬φ ≠ θ} = 0)] with φ hφ_ne
        hφ_mem
      rw [Set.uIoc_of_le h0] at hφ_mem
      have hφ_lt_θ : φ < θ := lt_of_le_of_ne hφ_mem.2 hφ_ne
      let k : ℕ → ℕ := fun n ↦ ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ + 1
      have hk_lim : Filter.Tendsto (fun n : ℕ ↦ (k n : ℝ) / ((n + 1 : ℕ) : ℝ))
          Filter.atTop (nhds φ) := by
        have h_inv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa [k, add_div] using (tendsto_floor_div_succ hφ_mem.1.le).add h_inv
      have h_ev : ∀ᶠ n in Filter.atTop, ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ < ⌊((n + 1 : ℕ) : ℝ) * θ⌋₊ := by
        filter_upwards [Filter.eventually_atTop.mpr ⟨⌈(1 : ℝ) / (θ - φ)⌉₊, fun _ h ↦ h⟩] with n hn
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hgap : 1 < ((n + 1 : ℕ) : ℝ) * (θ - φ) := (div_lt_iff₀ (sub_pos.mpr hφ_lt_θ)).mp
          ((Nat.le_ceil ((1 : ℝ) / (θ - φ))).trans_lt (Nat.cast_lt.mpr (by omega : _ < n + 1)))
        rw [mul_sub] at hgap
        have hle_fl : ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ + 1 ≤ ⌊((n + 1 : ℕ) : ℝ) * θ⌋₊ :=
          (Nat.le_floor_iff (mul_nonneg hn_pos.le h0)).mpr <| by
            have := Nat.floor_le (mul_nonneg hn_pos.le hφ_mem.1.le)
            rw [Nat.cast_add ⌊((n + 1 : ℕ) : ℝ) * φ⌋₊ 1, Nat.cast_one]; linarith
        omega
      refine (tendsto_prob_sdPrefRank_of_seq hs hφ_mem.1 (h_ev.mono fun n hn ↦ hn.trans_le
        (Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) h1))) hk_lim).congr' ?_
      filter_upwards [h_ev] with n hn
      have hk_cond : 1 ≤ k n ∧ k n ≤ n + 1 := ⟨by dsimp [k]; omega,
        hn.trans_le (Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) h1))⟩
      rw [dite_eq_left hk_cond, hF_eval n hφ_mem.1.le, dite_eq_left hn]; rfl

/-- For `1 ≤ s` and `θ ∈ [0, 1]`, `(1 / n) * S_n(s, θ)` converges in probability under Impartial
Culture to `∫ φ in 0..θ, sdQ s φ`. -/
theorem tendstoInProb_sdObtainedCount {s : ℕ} {θ : ℝ} (hs : 1 ≤ s) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    TendstoInProb (fun n ↦ icMeasure n)
      (fun n π ↦ (1 / (n : ℝ)) * sdObtainedCount n s θ π) (∫ φ in (0 : ℝ)..θ, sdQ s φ) :=
  lem_C (fun n ↦ icMeasure n) (fun n ↦ sdObtainedCount n s θ) (fun _ ↦ MemLp.of_discrete)
    (fun n ↦ variance_sdObtainedCount_le_integral n s θ) (tendsto_mean_sdObtainedCount hs h0 h1)

/-! ### Individual preference-rank asymptotics -/

/-- Sequence version on `n + 1` of `tendsto_prob_sdIndivPrefRank_eq`. -/
theorem tendsto_prob_sdIndivPrefRank_eq_succ {s : ℕ} {θ : ℝ} (hs : 1 ≤ s) (h0 : 0 ≤ θ)
    (h1 : θ ≤ 1) :
    Filter.Tendsto (fun n : ℕ ↦ (icMeasure (n + 1)).real
      {π : Profile (n + 1) | sdPrefRank (n + 1) π (lastAgent (n + 1) θ) = s})
      Filter.atTop (nhds (sdQ s θ)) := by
  rcases eq_or_lt_of_le h0 with rfl | hθ_pos
  · have h_const : ∀ n : ℕ, (icMeasure (n + 1)).real
        {π : Profile (n + 1) | sdPrefRank (n + 1) π (lastAgent (n + 1) 0) = s} = sdQ s 0 := by
      intro n; rw [lastAgent_of_lt_inv (n + 1) (by positivity)]
      simp_rw [sdPrefRank_zero (n + 1) _ (Nat.succ_pos n)]
      rcases eq_or_lt_of_le hs with rfl | hs2
      · simp [probReal_univ]
      · simp [show 1 ≠ s by omega, sdQ_of_pos hs, zero_pow (by omega : s - 1 ≠ 0)]
    simp_rw [h_const]; exact tendsto_const_nhds
  · let k : ℕ → ℕ := fun n ↦ ⌊((n + 1 : ℕ) : ℝ) * θ⌋₊
    have hk_le : ∀ n : ℕ, k n ≤ n + 1 := fun n ↦
      Nat.floor_le_of_le (mul_le_of_le_one_right (by positivity) h1)
    refine (tendsto_prob_sdPrefRank_of_seq hs hθ_pos (Eventually.of_forall hk_le)
      (tendsto_floor_div_succ h0)).congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨⌈(1 : ℝ) / θ⌉₊, fun _ h ↦ h⟩] with n hn
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hge_inv : 1 / ((n + 1 : ℕ) : ℝ) ≤ θ := (div_le_iff₀' hn_pos).mpr ((div_le_iff₀ hθ_pos).mp
      ((Nat.le_ceil ((1 : ℝ) / θ)).trans (Nat.cast_le.mpr (by omega : _ ≤ n + 1))))
    have hcard := congrArg Finset.card (initialAgents_eq_Iic_lastAgent (n + 1) hge_inv h1)
    rw [card_initialAgents (n + 1) h0 h1, Fin.card_Iic] at hcard
    have hk_pos : 1 ≤ k n := by dsimp [k]; omega
    rw [dite_eq_left ⟨hk_pos, hk_le n⟩]
    have hlast : (⟨k n - 1, by have := hk_le n; omega⟩ : Fin (n + 1)) = lastAgent (n + 1) θ :=
      Fin.ext (by change ⌊((n + 1 : ℕ) : ℝ) * θ⌋₊ - 1 = (lastAgent (n + 1) θ : ℕ); omega)
    rw [hlast]

/-- For `1 ≤ s` and `θ ∈ [0, 1]`, the probability under Impartial Culture that `lastAgent n θ` is
matched to his `s`-th preference in Serial Dictatorship converges to `sdQ s θ` over `ℕ+`. -/
theorem tendsto_prob_sdIndivPrefRank_eq {s : ℕ} {θ : ℝ} (hs : 1 ≤ s) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Filter.Tendsto
      (fun n : ℕ+ ↦ (icMeasure n).real {π : Profile n | sdPrefRank n π (lastAgent n θ) = s})
      Filter.atTop (nhds (sdQ s θ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_prob_sdIndivPrefRank_eq_succ hs h0 h1) ε hε
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun n hn ↦ ?_⟩
  rcases n with ⟨_ | m, hm⟩
  · cases hm
  · exact hN m (by have := Subtype.mk_le_mk.mp hn; omega)

end Papers.arxiv_2205_15418
