module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Terry Haut, Beth
   Wingate, "Multilevel Parareal Algorithm with Averaging for Oscillatory Problems",
   arXiv:2211.17239, https://arxiv.org/abs/2211.17239, DOI: https://doi.org/10.1137/23m1547123.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal
public import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Convergence
public import Papers.arxiv_2211_17239.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.Parareal.Recurrence
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Multilevel Parareal Convergence Without Averaging (`arXiv:2211.17239v4`)

Formalization of Section 3.2 and Appendix A.2 of Juliane Rosemeier, Terry Haut, and Beth Wingate,
*"Multilevel Parareal Algorithm with Averaging for Oscillatory Problems"* (`arXiv:2211.17239v4`)
on canonical `Mathlib` and `PaperLib` carriers under standard Lean axioms (see
`MultilevelAveraging.lean` for Section 3.3 / Theorem 3.5 with temporal averaging):

1. **General `(α_l, β_l, γ_l)` multilevel Parareal error theory**: two-level and multilevel
   binomial error estimates (`norm_pararealIter_sub_general_binomial_le`,
   `multilevel_parareal_general_binom_le`) extending `pararealRecurrence_le` and
   `multilevel_induction_le` to arbitrary level parameters on finite-horizon active indices.
2. **Multilevel Parareal without averaging (Theorem 3.4)**: binomial and exponential convergence
   bounds with arbitrary and uniform-coarsening step sizes (`thm_3_4_multilevel_binomial`,
   `thm_3_4_multilevel`, and general-step variants) on finite-horizon active indices.
3. **Appendix A.2 geometric-series estimates and Corollary 3.4.1**: binomial-to-exponential
   level bounds (`lemma_A8_E_A_bounds`), single-level product estimates
   (`lemma_A7_term_product_bound`), level-zero defect propagation
   (`lemma_A5_delta0_product_bound`), summed multilevel error bounds for varying and constant
   iteration counts (`lemma_A6_sum_product_bound`, `lemma_A6_sum_product_bound_uniform`), and the
   uniform-coarsening accuracy recovery corollaries (`cor_3_5_multilevel_uniform`,
   `cor_3_5_multilevel_uniform_simplified`).
-/

public section

open scoped NNReal

namespace Papers.arxiv_2211_17239

open NumericalAnalysis NumericalAnalysis.Parareal

/-! ### 1. General `(α_l, β_l, γ_l)` Multilevel Parareal Theory -/

section GeneralMultilevel

private def generalErrSeq (E A : ℕ → ℝ) (δ₀ : ℝ) : ℕ → ℝ
  | 0 => δ₀
  | l + 1 => E (l + 1) + A (l + 1) * generalErrSeq E A δ₀ l

/-- Two-level binomial Parareal error bound for arbitrary scalar recurrence parameters
`(α, β, γ, c)` with `0 ≤ α`, `1 ≤ β`, `0 ≤ γ`, and `0 ≤ c`. -/
theorem norm_pararealIter_sub_general_binomial_le {E : Type*} [NormedAddCommGroup E]
    (G F exactStep : ℕ → E → E) (u₀ : E) (n k : ℕ) {α β γ c : ℝ}
    (hα : 0 ≤ α) (hβ : 1 ≤ β) (hγ : 0 ≤ γ) (hc : 0 ≤ c)
    (hG_lip : ∀ m < n, ∀ x y : E, ‖G m x - G m y‖ ≤ β * ‖x - y‖)
    (hdiff_lip : ∀ m < n, ∀ x y : E,
      ‖(exactStep m x - G m x) - (exactStep m y - G m y)‖ ≤ α * ‖x - y‖)
    (hloc : ∀ m < n,
      ‖exactStep m (seqTraj exactStep u₀ m) - G m (seqTraj exactStep u₀ m)‖ ≤ γ)
    (hfine : ∀ m < n, ∀ x : E, ‖F m x - exactStep m x‖ ≤ c) :
    ∃ α₀ ∈ Set.Icc 0 α,
      ‖pararealIter G F u₀ (seqTraj G u₀) k n - seqTraj exactStep u₀ n‖ ≤
        binomLevelErrorTerm γ α β n k + (n : ℝ) * c * β ^ (n - 1) * (1 + α₀) ^ (n - 1) := by
  let uEx : ℕ → E := seqTraj exactStep u₀
  let e : ℕ → ℕ → ℝ := fun m j ↦ ‖pararealIter G F u₀ (seqTraj G u₀) j m - uEx m‖
  have he0 : ∀ j, e 0 j ≤ 0 := fun j ↦ by
    cases j <;> simp [e, uEx, pararealIter_zero, pararealIter_succ, pararealStep_zero]
  have hek0 : ∀ m < n, e (m + 1) 0 ≤ γ + β * e m 0 := fun m hm ↦ by
    have hsplit : pararealIter G F u₀ (seqTraj G u₀) 0 (m + 1) - uEx (m + 1) =
        (G m (pararealIter G F u₀ (seqTraj G u₀) 0 m) - G m (uEx m)) -
          (exactStep m (uEx m) - G m (uEx m)) := by
      simp only [pararealIter_zero, seqTraj_succ, uEx]; abel
    have hnorm : e (m + 1) 0 ≤
        ‖G m (pararealIter G F u₀ (seqTraj G u₀) 0 m) - G m (uEx m)‖ +
          ‖exactStep m (uEx m) - G m (uEx m)‖ := by
      dsimp only [e]; rw [hsplit]; exact norm_sub_le _ _
    have hG := hG_lip m hm (pararealIter G F u₀ (seqTraj G u₀) 0 m) (uEx m)
    have hl := hloc m hm
    dsimp only [e, uEx] at hnorm ⊢
    linarith
  have hestep : ∀ m < n, ∀ j, e (m + 1) (j + 1) ≤ α * e m j + β * e m (j + 1) + c := by
    intro m hm j
    have hsplit : pararealIter G F u₀ (seqTraj G u₀) (j + 1) (m + 1) - uEx (m + 1) =
        (G m (pararealIter G F u₀ (seqTraj G u₀) (j + 1) m) - G m (uEx m)) +
          ((exactStep m (pararealIter G F u₀ (seqTraj G u₀) j m) -
              G m (pararealIter G F u₀ (seqTraj G u₀) j m)) -
            (exactStep m (uEx m) - G m (uEx m))) +
          (F m (pararealIter G F u₀ (seqTraj G u₀) j m) -
            exactStep m (pararealIter G F u₀ (seqTraj G u₀) j m)) := by
      simp only [pararealIter_succ, pararealStep_succ, seqTraj_succ, uEx]; abel
    have hnorm : e (m + 1) (j + 1) ≤
        ‖G m (pararealIter G F u₀ (seqTraj G u₀) (j + 1) m) - G m (uEx m)‖ +
          ‖(exactStep m (pararealIter G F u₀ (seqTraj G u₀) j m) -
              G m (pararealIter G F u₀ (seqTraj G u₀) j m)) -
            (exactStep m (uEx m) - G m (uEx m))‖ +
          ‖F m (pararealIter G F u₀ (seqTraj G u₀) j m) -
            exactStep m (pararealIter G F u₀ (seqTraj G u₀) j m)‖ := by
      dsimp only [e]; rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hG := hG_lip m hm (pararealIter G F u₀ (seqTraj G u₀) (j + 1) m) (uEx m)
    have hd := hdiff_lip m hm (pararealIter G F u₀ (seqTraj G u₀) j m) (uEx m)
    have hf := hfine m hm (pararealIter G F u₀ (seqTraj G u₀) j m)
    dsimp only [e, uEx] at hnorm ⊢
    linarith
  have hcomp := le_pararealRecurrence_of_le hα (by linarith) he0 hek0 hestep le_rfl k
  obtain ⟨α₀, hα₀_mem, hrec⟩ := pararealRecurrence_le hα hβ hγ hc n k
  exact ⟨α₀, hα₀_mem, hcomp.trans (by simpa only [binomLevelErrorTerm_apply] using hrec)⟩

/-- General multilevel binomial Parareal convergence theorem for arbitrary levelwise parameters
`(α_j, β_j, γ_j)` (`0 ≤ α_j`, `1 ≤ β_j`, `0 ≤ γ_j`) on active indices inside the time horizon. -/
theorem multilevel_parareal_general_binom_le {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (α β γ : ℕ → ℝ) (δ₀ : ℝ) (hl : 1 ≤ l) (hδ₀ : 0 ≤ δ₀)
    (hα : ∀ j ∈ Finset.Icc 1 l, 0 ≤ α j) (hβ : ∀ j ∈ Finset.Icc 1 l, 1 ≤ β j)
    (hγ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ γ j) (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤ δ₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ β j * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤ α j * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤ γ j) :
    ∃ α₀ : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (α j)) ∧
      ‖multilevelParareal G F₀ N iters l offset u₀ n -
          exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
        ∑ j ∈ Finset.Icc 1 l,
          binomLevelErrorTerm (γ j) (α j) (β j) (if j = l then n else N) (iters j) *
            ∏ m ∈ Finset.Icc (j + 1) l, binomLevelAmpFactor (β m) (α₀ m) N +
          δ₀ * ∏ j ∈ Finset.Icc 1 l, binomLevelAmpFactor (β j) (α₀ j) N := by
  classical
  have hα_mem : ∀ j ∈ Finset.Icc 1 l, α j ∈ Set.Icc 0 (α j) := fun j hj ↦ ⟨hα j hj, le_rfl⟩
  let Eterm : ℕ → ℝ := fun j ↦
    binomLevelErrorTerm (γ j) (α j) (β j) (if j = l then n else N) (iters j)
  let Aterm : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j ≤ l then binomLevelAmpFactor (β j) (α j) N else 0
  have hE_nn : ∀ j ∈ Finset.Icc 1 l, 0 ≤ Eterm j := fun j hj ↦ by
    dsimp only [Eterm]; rw [binomLevelErrorTerm_apply]
    have := hγ j hj; have := hα j hj; have := hβ j hj; positivity
  have hA_nn : ∀ j, 0 ≤ Aterm (j + 1) := fun j ↦ by
    dsimp only [Aterm]; split_ifs with h
    · have hj1 : j + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨h.1, h.2⟩
      rw [binomLevelAmpFactor_apply]; have := hβ _ hj1; have := hα _ hj1; positivity
    · exact le_rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨α, hα_mem, ?_⟩
    obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
    rw [multilevelParareal_apply_zero, exactMultilevelRollout_succ, seqTraj_zero, sub_self,
      norm_zero]
    have hamp_nn : ∀ j ∈ Finset.Icc 1 (l' + 1), 0 ≤ binomLevelAmpFactor (β j) (α j) N :=
      fun j hj ↦ by
        rw [binomLevelAmpFactor_apply]; have := hβ j hj; have := hα j hj; positivity
    refine add_nonneg (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hE_nn j hj) ?_)
      (mul_nonneg hδ₀ (Finset.prod_nonneg hamp_nn))
    exact Finset.prod_nonneg fun m hm ↦ hamp_nn m (Finset.mem_Icc.mpr
      ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)
  · let err := generalErrSeq Eterm Aterm δ₀
    have herr_nn : ∀ j ≤ l, 0 ≤ err j := by
      intro j hj; induction j with
      | zero => exact hδ₀
      | succ j ih =>
        have hj1 : j + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        exact add_nonneg (hE_nn _ hj1) (mul_nonneg (hA_nn j) (ih (by omega)))
    have hind : ∀ j ≤ l, ∀ off u m, m ≤ N → (j = 0 → m = N) →
        (j < l → m = N) → (j = l → m = n) → off + m ≤ (offset + n) * N ^ (l - j) →
        ‖multilevelParareal G F₀ N iters j off u m -
            exactMultilevelRollout E₀ N j off u m‖ ≤ err j := by
      intro j; induction j with
      | zero =>
        intro _ off u m _ hm0 _ _ hbound
        obtain rfl := hm0 rfl; rw [Nat.sub_zero] at hbound; exact hlevel0 off hbound u
      | succ j ih =>
        intro hj off u m hm _ hj_top hj_eq hbound
        have hj1 : j + 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨by omega, hj⟩
        have hsub_idx : ∀ r < m, off + r < (offset + n) * N ^ (l - (j + 1)) := fun r hr ↦ by omega
        have hfine_le : ∀ r < m, ∀ x : E,
            ‖multilevelParareal G F₀ N iters j ((off + r) * N) x N -
                exactMultilevelRollout E₀ N j ((off + r) * N) x N‖ ≤ err j := fun r hr x ↦ by
          have hpow : N ^ (l - j) = N ^ (l - (j + 1)) * N := by
            rw [← pow_succ, show l - (j + 1) + 1 = l - j by omega]
          have hoff_bd : (off + r) * N + N ≤ (offset + n) * N ^ (l - j) := by
            rw [hpow, ← mul_assoc, show (off + r) * N + N = (off + r + 1) * N by ring]
            exact Nat.mul_le_mul_right N (by omega)
          exact ih (by omega) ((off + r) * N) x N le_rfl (fun _ ↦ rfl) (fun _ ↦ rfl)
            (fun h ↦ absurd h (by omega)) hoff_bd
        obtain ⟨α', hα'_mem, hbin⟩ := norm_pararealIter_sub_general_binomial_le
          (fun r ↦ G (j + 1) (off + r))
          (fun r x ↦ multilevelParareal G F₀ N iters j ((off + r) * N) x N)
          (fun r x ↦ exactMultilevelRollout E₀ N j ((off + r) * N) x N)
          u m (iters (j + 1)) (hα _ hj1) (hβ _ hj1) (hγ _ hj1) (herr_nn j (by omega))
          (fun r hr x y ↦ hG_lip _ hj1 (off + r) (hsub_idx r hr) x y)
          (fun r hr x y ↦ by simpa using hdiff_lip _ hj1 (off + r) (hsub_idx r hr) x y)
          (fun r hr ↦ by simpa using hloc _ hj1 (off + r) (hsub_idx r hr) _) hfine_le
        have hE_le : binomLevelErrorTerm (γ (j + 1)) (α (j + 1)) (β (j + 1)) m (iters (j + 1)) ≤
            Eterm (j + 1) := by
          dsimp only [Eterm]
          by_cases hjl : j + 1 = l
          · simp only [hjl, ↓reduceIte, hj_eq hjl, le_rfl]
          · simp only [hjl, ↓reduceIte, hj_top (lt_of_le_of_ne hj hjl), le_rfl]
        have hA_mono :
            (m : ℝ) * err j * β (j + 1) ^ (m - 1) * (1 + α') ^ (m - 1) ≤
              Aterm (j + 1) * err j := by
          dsimp only [Aterm]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, hj⟩).elim), binomLevelAmpFactor_apply]
          have hm_le : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
          have hsub : m - 1 ≤ N - 1 := by omega
          have h1pα' : 0 ≤ 1 + α' := by linarith [hα'_mem.1]
          have h1pα : 1 ≤ 1 + α (j + 1) := le_add_of_nonneg_right (hα _ hj1)
          have herr_j := herr_nn j (by omega)
          have hpowβ : β (j + 1) ^ (m - 1) ≤ β (j + 1) ^ (N - 1) :=
            pow_le_pow_right₀ (hβ _ hj1) hsub
          have hpowα : (1 + α') ^ (m - 1) ≤ (1 + α (j + 1)) ^ (N - 1) :=
            (pow_le_pow_left₀ h1pα' (by linarith [hα'_mem.2]) (m - 1)).trans
              (pow_le_pow_right₀ h1pα hsub)
          have hβ_nn : 0 ≤ β (j + 1) ^ (m - 1) := by have := hβ _ hj1; positivity
          have hα_pow_nn : 0 ≤ (1 + α') ^ (m - 1) := pow_nonneg h1pα' _
          have hme_le : (m : ℝ) * err j ≤ (N : ℝ) * err j :=
            mul_le_mul_of_nonneg_right hm_le herr_j
          have hN_nn : 0 ≤ (N : ℝ) * err j := mul_nonneg (Nat.cast_nonneg N) herr_j
          have hβN_nn : 0 ≤ β (j + 1) ^ (N - 1) := by have := hβ _ hj1; positivity
          have hNβ_nn : 0 ≤ (N : ℝ) * err j * β (j + 1) ^ (N - 1) := mul_nonneg hN_nn hβN_nn
          calc (m : ℝ) * err j * β (j + 1) ^ (m - 1) * (1 + α') ^ (m - 1)
              ≤ ((N : ℝ) * err j * β (j + 1) ^ (N - 1)) * (1 + α') ^ (m - 1) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hme_le hpowβ hβ_nn hN_nn) hα_pow_nn
            _ ≤ ((N : ℝ) * err j * β (j + 1) ^ (N - 1)) * (1 + α (j + 1)) ^ (N - 1) :=
                mul_le_mul_of_nonneg_left hpowα hNβ_nn
            _ = _ := by ring
        exact (hbin.trans (add_le_add hE_le hA_mono)).trans_eq rfl
    have hbound_top := hind l le_rfl offset u₀ n hn (fun h0 ↦ absurd h0 (by omega))
      (fun hlt ↦ absurd hlt (lt_irrefl l)) (fun _ ↦ rfl)
      (by rw [Nat.sub_self, pow_zero, mul_one])
    have hunroll := multilevel_induction_le (e := fun j _ ↦ err j) (E := Eterm) (A := Aterm)
      (δ₀ := δ₀) (N := N) le_rfl hA_nn (fun _ _ _ ↦ le_rfl) l
    refine ⟨α, hα_mem, hbound_top.trans (hunroll.trans_eq ?_)⟩
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hm_mem := Finset.mem_Icc.mp hm
      dsimp only [Aterm]; rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨by omega, hm_mem.2⟩).elim)]
    · congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
      dsimp only [Aterm]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_Icc.mp hj)).elim)]

end GeneralMultilevel

/-! ### 2. Theorem 3.4: Multilevel Parareal Without Averaging -/

section Theorem34

lemma levelStep_nonneg {ΔT₀ : ℝ} (hΔT₀ : 0 ≤ ΔT₀) (N j : ℕ) :
    0 ≤ levelStep ΔT₀ N j := by
  induction j with
  | zero => simpa using hΔT₀
  | succ j ih => rw [levelStep_succ]; positivity

lemma levelStep_eq_pow_mul (ΔT₀ : ℝ) (N j : ℕ) :
    levelStep ΔT₀ N j = (N : ℝ) ^ j * ΔT₀ := by
  induction j with
  | zero => simp
  | succ j ih => rw [levelStep_succ, ih, pow_succ']; ring

lemma levelBinomErrorTerm_eq_binomLevelErrorTerm (C₁ C₂ C₃ ΔT : ℝ) (p N k : ℕ) :
    levelBinomErrorTerm C₁ C₂ C₃ ΔT p N k =
      binomLevelErrorTerm (C₃ * ΔT ^ (p + 1)) (C₁ * ΔT ^ (p + 1)) (1 + C₂ * ΔT) N k := by
  rw [levelBinomErrorTerm_apply, binomLevelErrorTerm_apply]

lemma levelBinomAmpFactor_eq_binomLevelAmpFactor (C₂ ΔT α₀ : ℝ) (N : ℕ) :
    levelBinomAmpFactor C₂ ΔT α₀ N = binomLevelAmpFactor (1 + C₂ * ΔT) α₀ N := by
  rw [levelBinomAmpFactor_apply, binomLevelAmpFactor_apply]

private lemma choose_mul_pow_le_local {n k : ℕ} {h : ℝ} (hh : 0 ≤ h) :
    (n.choose (k + 1) : ℝ) * h ^ (k + 1) ≤
      ((n : ℝ) * h) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h1 : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) ≤ (n : ℝ) ^ (k + 1) := by
    exact_mod_cast (by
      rw [Nat.choose_eq_descFactorial_div_factorial,
        Nat.div_mul_cancel (Nat.factorial_dvd_descFactorial n (k + 1))]
      exact Nat.descFactorial_le_pow n (k + 1))
  rw [mul_pow, le_div_iff₀ (by positivity)]
  calc (n.choose (k + 1) : ℝ) * h ^ (k + 1) * ((k + 1).factorial : ℝ)
      = ((n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ)) * h ^ (k + 1) := by ring
    _ ≤ (n : ℝ) ^ (k + 1) * h ^ (k + 1) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hh _)

private lemma one_add_pow_le_exp_local {x : ℝ} (hx : 0 ≤ 1 + x) (m : ℕ) :
    (1 + x) ^ m ≤ Real.exp ((m : ℝ) * x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  exact (pow_le_pow_left₀ hx h1 m).trans_eq (by rw [← Real.exp_nat_mul])

/-- General step-size binomial error estimate for multilevel Parareal without averaging, with
arbitrary level step sizes `ΔT j` on active indices inside the time horizon. -/
theorem thm_3_4_multilevel_binomial_general {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (C₁ C₂ C₃ ΔT : ℕ → ℝ) (p : ℕ → ℕ) (p₀ : ℕ) {c : ℝ}
    (hl : 1 ≤ l) (hc : 0 ≤ c)
    (hC₁ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j) (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hC₃ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j)
    (hΔT0 : 0 ≤ ΔT 0) (hΔT1 : 0 ≤ ΔT 1) (hΔT : ∀ j ∈ Finset.Icc 1 l, 0 ≤ ΔT j)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤
        c * ΔT 1 * ΔT 0 ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ (1 + C₂ j * ΔT j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ j * ΔT j ^ (p j + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤ C₃ j * ΔT j ^ (p j + 1)) :
    let δ₀ : ℝ := c * ΔT 1 * ΔT 0 ^ p₀
    ∃ α₀ : ℕ → ℝ, (∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (C₁ j * ΔT j ^ (p j + 1))) ∧
      ‖multilevelParareal G F₀ N iters l offset u₀ n -
          exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
        ∑ j ∈ Finset.Icc 1 l,
          levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j)
              (if j = l then n else N) (iters j) *
            ∏ m ∈ Finset.Icc (j + 1) l, levelBinomAmpFactor (C₂ m) (ΔT m) (α₀ m) N +
          δ₀ * ∏ j ∈ Finset.Icc 1 l, levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N := by
  have hα : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j * ΔT j ^ (p j + 1) := fun j hj ↦
    mul_nonneg (hC₁ j hj) (pow_nonneg (hΔT j hj) _)
  have hβ : ∀ j ∈ Finset.Icc 1 l, 1 ≤ 1 + C₂ j * ΔT j := fun j hj ↦
    le_add_of_nonneg_right (mul_nonneg (hC₂ j hj) (hΔT j hj))
  have hγ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j * ΔT j ^ (p j + 1) := fun j hj ↦
    mul_nonneg (hC₃ j hj) (pow_nonneg (hΔT j hj) _)
  simpa only [← levelBinomErrorTerm_eq_binomLevelErrorTerm,
    ← levelBinomAmpFactor_eq_binomLevelAmpFactor] using
    multilevel_parareal_general_binom_le G F₀ E₀ N l iters
      (fun j ↦ C₁ j * ΔT j ^ (p j + 1)) (fun j ↦ 1 + C₂ j * ΔT j)
      (fun j ↦ C₃ j * ΔT j ^ (p j + 1)) (c * ΔT 1 * ΔT 0 ^ p₀)
      hl (by positivity) hα hβ hγ offset u₀ hn hlevel0 hG_lip hdiff_lip hloc

/-- General step-size exponential error estimate for multilevel Parareal without averaging, with
arbitrary level step sizes `ΔT j` on active indices inside the time horizon. -/
theorem thm_3_4_multilevel_general {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (C₁ C₂ C₃ ΔT : ℕ → ℝ) (p : ℕ → ℕ) (p₀ : ℕ) {c : ℝ}
    (hl : 1 ≤ l) (hc : 0 ≤ c)
    (hC₁ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j) (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hC₃ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j)
    (hΔT0 : 0 ≤ ΔT 0) (hΔT1 : 0 ≤ ΔT 1) (hΔT : ∀ j ∈ Finset.Icc 1 l, 0 ≤ ΔT j)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤
        c * ΔT 1 * ΔT 0 ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ (1 + C₂ j * ΔT j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ j * ΔT j ^ (p j + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤ C₃ j * ΔT j ^ (p j + 1)) :
    let δ₀ : ℝ := c * ΔT 1 * ΔT 0 ^ p₀
    ‖multilevelParareal G F₀ N iters l offset u₀ n -
        exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
      ∑ j ∈ Finset.Icc 1 l,
        levelErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) N (iters j) *
          ∏ m ∈ Finset.Icc (j + 1) l, levelAmpFactor (C₁ m) (C₂ m) (ΔT m) (p m) N +
        δ₀ * ∏ j ∈ Finset.Icc 1 l, levelAmpFactor (C₁ j) (C₂ j) (ΔT j) (p j) N := by
  intro δ₀
  obtain ⟨α₀, hα₀_mem, hbin⟩ := thm_3_4_multilevel_binomial_general G F₀ E₀ N l iters
    C₁ C₂ C₃ ΔT p p₀ hl hc hC₁ hC₂ hC₃ hΔT0 hΔT1 hΔT offset u₀ hn hlevel0 hG_lip hdiff_lip hloc
  have hδ₀ : 0 ≤ δ₀ := by dsimp only [δ₀]; positivity
  have hE_le : ∀ j ∈ Finset.Icc 1 l,
      levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) (if j = l then n else N) (iters j) ≤
        levelErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) N (iters j) := by
    intro j hj
    have hc1 := hC₁ _ hj; have hc2 := hC₂ _ hj; have hc3 := hC₃ _ hj; have hd := hΔT _ hj
    have h1 : levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) (if j = l then n else N)
        (iters j) ≤ levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j) N (iters j) := by
      split_ifs
      · exact levelBinomErrorTerm_le_of_le hc1 hc2 hc3 hd hn
      · exact le_rfl
    refine h1.trans ?_
    dsimp only [levelBinomErrorTerm, levelErrorTerm]
    have hpow_re : (C₃ j * ΔT j ^ (p j + 1)) * (C₁ j * ΔT j ^ (p j + 1)) ^ iters j =
        C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1) * ΔT j ^ (iters j + 1) := by
      rw [mul_pow, ← pow_mul]
      calc C₃ j * ΔT j ^ (p j + 1) * (C₁ j ^ iters j * ΔT j ^ ((p j + 1) * iters j))
          = C₃ j * C₁ j ^ iters j * (ΔT j ^ (p j + 1) * ΔT j ^ ((p j + 1) * iters j)) := by ring
        _ = C₃ j * C₁ j ^ iters j * ΔT j ^ (p j * (iters j + 1) + (iters j + 1)) := by
            rw [← pow_add, show (p j + 1) + (p j + 1) * iters j =
              p j * (iters j + 1) + (iters j + 1) by ring]
        _ = C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1) * ΔT j ^ (iters j + 1) := by
            rw [pow_add, pow_mul]; ring
    have hch_le : (N.choose (iters j + 1) : ℝ) * (C₃ j * ΔT j ^ (p j + 1)) *
          (C₁ j * ΔT j ^ (p j + 1)) ^ iters j ≤
        C₃ j * C₁ j ^ iters j * (ΔT j ^ p j * ((N : ℝ) * ΔT j)) ^ (iters j + 1) /
          ((iters j + 1).factorial : ℝ) := by
      calc (N.choose (iters j + 1) : ℝ) * (C₃ j * ΔT j ^ (p j + 1)) *
              (C₁ j * ΔT j ^ (p j + 1)) ^ iters j
          = (C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1)) *
              ((N.choose (iters j + 1) : ℝ) * ΔT j ^ (iters j + 1)) := by
            rw [mul_assoc, hpow_re]; ring
        _ ≤ (C₃ j * C₁ j ^ iters j * (ΔT j ^ p j) ^ (iters j + 1)) *
              (((N : ℝ) * ΔT j) ^ (iters j + 1) / ((iters j + 1).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (choose_mul_pow_le_local hd) (by positivity)
        _ = _ := by rw [mul_pow, mul_div_assoc']; ring
    have hexp_le : (1 + C₂ j * ΔT j) ^ (N - iters j - 1) ≤
        Real.exp (C₂ j * ((N - iters j - 1 : ℕ) : ℝ) * ΔT j) :=
      (one_add_pow_le_exp_local (by positivity) _).trans_eq (by ring_nf)
    exact mul_le_mul hch_le hexp_le (by positivity) (by positivity)
  have hA_le : ∀ j ∈ Finset.Icc 1 l,
      0 ≤ levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N ∧
        levelBinomAmpFactor (C₂ j) (ΔT j) (α₀ j) N ≤
          levelAmpFactor (C₁ j) (C₂ j) (ΔT j) (p j) N := by
    intro j hj
    have hc1 := hC₁ _ hj; have hc2 := hC₂ _ hj; have hd := hΔT _ hj
    have hmem := hα₀_mem _ hj
    refine ⟨by dsimp only [levelBinomAmpFactor]; have := hmem.1; positivity, ?_⟩
    dsimp only [levelBinomAmpFactor, levelAmpFactor]
    have hexp1 : (1 + C₂ j * ΔT j) ^ (N - 1) ≤ Real.exp (C₂ j * ((N - 1 : ℕ) : ℝ) * ΔT j) :=
      (one_add_pow_le_exp_local (by positivity) (N - 1)).trans_eq (by ring_nf)
    have hexp2 : (1 + α₀ j) ^ (N - 1) ≤
        Real.exp (((N - 1 : ℕ) : ℝ) * (C₁ j * ΔT j ^ (p j + 1))) :=
      (pow_le_pow_left₀ (by linarith [hmem.1]) (by linarith [hmem.2]) (N - 1)).trans
        (one_add_pow_le_exp_local (by positivity) (N - 1))
    have hpow_nn : 0 ≤ (1 + α₀ j) ^ (N - 1) := pow_nonneg (by linarith [hmem.1]) (N - 1)
    gcongr
  refine hbin.trans (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun j hj ↦ ?_
    have hE_nn : 0 ≤ levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (ΔT j) (p j)
        (if j = l then n else N) (iters j) := by
      dsimp only [levelBinomErrorTerm]
      have := hC₁ _ hj; have := hC₂ _ hj; have := hC₃ _ hj; have := hΔT _ hj; positivity
    have hprod_le : ∏ m ∈ Finset.Icc (j + 1) l, levelBinomAmpFactor (C₂ m) (ΔT m) (α₀ m) N ≤
        ∏ m ∈ Finset.Icc (j + 1) l, levelAmpFactor (C₁ m) (C₂ m) (ΔT m) (p m) N :=
      Finset.prod_le_prod₀ (fun m hm ↦ (hA_le m (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)).1)
        fun m hm ↦ (hA_le m (Finset.mem_Icc.mpr
          ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)).2
    have hprod_nn : 0 ≤ ∏ m ∈ Finset.Icc (j + 1) l,
        levelBinomAmpFactor (C₂ m) (ΔT m) (α₀ m) N :=
      Finset.prod_nonneg fun m hm ↦ (hA_le m (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)).1
    exact mul_le_mul (hE_le j hj) hprod_le hprod_nn (by
      dsimp only [levelErrorTerm]; have := hC₁ _ hj; have := hC₃ _ hj; have := hΔT _ hj; positivity)
  · refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j hj ↦ (hA_le j hj).1)
      (fun j hj ↦ (hA_le j hj).2)) hδ₀

/-- Binomial multilevel Parareal error estimate on uniform-coarsening grids `levelStep ΔT₀ N j`
for active indices inside the time horizon. -/
theorem thm_3_4_multilevel_binomial {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (C₁ C₂ C₃ : ℕ → ℝ) (p : ℕ → ℕ) (p₀ : ℕ) {ΔT₀ c : ℝ}
    (hl : 1 ≤ l) (hΔT₀ : 0 ≤ ΔT₀) (hc : 0 ≤ c)
    (hC₁ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j) (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hC₃ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤
        c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ (1 + C₂ j * levelStep ΔT₀ N j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ j * levelStep ΔT₀ N j ^ (p j + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤
        C₃ j * levelStep ΔT₀ N j ^ (p j + 1)) :
    let δ₀ : ℝ := c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀
    ∃ α₀ : ℕ → ℝ,
      (∀ j ∈ Finset.Icc 1 l, α₀ j ∈ Set.Icc 0 (C₁ j * levelStep ΔT₀ N j ^ (p j + 1))) ∧
      ‖multilevelParareal G F₀ N iters l offset u₀ n -
          exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
        ∑ j ∈ Finset.Icc 1 l,
          levelBinomErrorTerm (C₁ j) (C₂ j) (C₃ j) (levelStep ΔT₀ N j) (p j)
              (if j = l then n else N) (iters j) *
            ∏ m ∈ Finset.Icc (j + 1) l,
              levelBinomAmpFactor (C₂ m) (levelStep ΔT₀ N m) (α₀ m) N +
          δ₀ * ∏ j ∈ Finset.Icc 1 l,
            levelBinomAmpFactor (C₂ j) (levelStep ΔT₀ N j) (α₀ j) N := by
  simpa only [levelStep_zero] using
    thm_3_4_multilevel_binomial_general G F₀ E₀ N l iters C₁ C₂ C₃ (levelStep ΔT₀ N) p p₀
      hl hc hC₁ hC₂ hC₃ (levelStep_nonneg hΔT₀ N 0) (levelStep_nonneg hΔT₀ N 1)
      (fun j _ ↦ levelStep_nonneg hΔT₀ N j) offset u₀ hn
      (by simpa only [levelStep_zero] using hlevel0) hG_lip hdiff_lip hloc

/-- Exponential multilevel Parareal error estimate on uniform-coarsening grids
`levelStep ΔT₀ N j` for active indices inside the time horizon. -/
theorem thm_3_4_multilevel {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N l : ℕ) (iters : ℕ → ℕ)
    (C₁ C₂ C₃ : ℕ → ℝ) (p : ℕ → ℕ) (p₀ : ℕ) {ΔT₀ c : ℝ}
    (hl : 1 ≤ l) (hΔT₀ : 0 ≤ ΔT₀) (hc : 0 ≤ c)
    (hC₁ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₁ j) (hC₂ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₂ j)
    (hC₃ : ∀ j ∈ Finset.Icc 1 l, 0 ≤ C₃ j)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ l → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤
        c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ (1 + C₂ j * levelStep ΔT₀ N j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ j * levelStep ΔT₀ N j ^ (p j + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 l, ∀ m < (offset + n) * N ^ (l - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤
        C₃ j * levelStep ΔT₀ N j ^ (p j + 1)) :
    let δ₀ : ℝ := c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀
    ‖multilevelParareal G F₀ N iters l offset u₀ n -
        exactMultilevelRollout E₀ N l offset u₀ n‖ ≤
      ∑ j ∈ Finset.Icc 1 l,
        levelErrorTerm (C₁ j) (C₂ j) (C₃ j) (levelStep ΔT₀ N j) (p j) N (iters j) *
          ∏ m ∈ Finset.Icc (j + 1) l, levelAmpFactor (C₁ m) (C₂ m) (levelStep ΔT₀ N m) (p m) N +
        δ₀ * ∏ j ∈ Finset.Icc 1 l, levelAmpFactor (C₁ j) (C₂ j) (levelStep ΔT₀ N j) (p j) N := by
  simpa only [levelStep_zero] using
    thm_3_4_multilevel_general G F₀ E₀ N l iters C₁ C₂ C₃ (levelStep ΔT₀ N) p p₀
      hl hc hC₁ hC₂ hC₃ (levelStep_nonneg hΔT₀ N 0) (levelStep_nonneg hΔT₀ N 1)
      (fun j _ ↦ levelStep_nonneg hΔT₀ N j) offset u₀ hn
      (by simpa only [levelStep_zero] using hlevel0) hG_lip hdiff_lip hloc

end Theorem34

/-! ### 3. Appendix A.2 Geometric-Series Estimates and Corollary 3.4.1 -/

section AppendixA2

private lemma one_div_pow_lt_one {N s : ℕ} (hN : 2 ≤ N) (hs : 1 ≤ s) :
    1 / (N : ℝ) ^ s < 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hpow : (1 : ℝ) < (N : ℝ) ^ s := by
    exact_mod_cast (Nat.one_lt_pow (by omega : s ≠ 0) (by omega) : 1 < N ^ s)
  exact (div_lt_one (pow_pos hN_pos s)).mpr hpow

private lemma sum_Icc_pow_rev_eq {q : ℝ} (hq : q ≠ 1) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ j ∈ Finset.Icc a b, q ^ (b - j) = (1 - q ^ (b + 1 - a)) / (1 - q) := by
  have hsum_eq : ∑ j ∈ Finset.Icc a b, q ^ (b - j) = ∑ r ∈ Finset.range (b + 1 - a), q ^ r := by
    rcases le_or_gt a b with hle | hlt
    · refine Finset.sum_nbij' (fun j ↦ b - j) (fun r ↦ b - r) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
      · intro j hj; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega)
      · intro r hr; exact Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega)
      · intro j hj; have := Finset.mem_Icc.mp hj; omega
      · intro r hr; have := Finset.mem_range.mp hr; omega
    · rw [Finset.Icc_eq_empty (by omega), show b + 1 - a = 0 by omega,
        Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
  rw [hsum_eq, geom_sum_eq hq, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Exponential upper bounds on `E_l` and `A_l` from `binomLevelErrorTerm` and
`binomLevelAmpFactor` under uniform coarsening `ΔT_l = ΔT_{L-1} / N ^ (L - 1 - l)` and
`N * ΔT_{L-1} = T` (with levelwise iteration count `k l`). -/
theorem lemma_A8_E_A_bounds {N L l p_c : ℕ} (k : ℕ → ℕ) {C₁ C₂ C₃ ΔT_top T α₀ : ℝ}
    (hN : 0 < N) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT_top : 0 ≤ ΔT_top)
    (hT : (N : ℝ) * ΔT_top = T)
    (hα₀ : α₀ ∈ Set.Icc 0 (C₁ * (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ (p_c + 1))) :
    let ΔT_l : ℝ := ΔT_top / (N : ℝ) ^ (L - 1 - l)
    binomLevelErrorTerm (C₃ * ΔT_l ^ (p_c + 1)) (C₁ * ΔT_l ^ (p_c + 1))
        (1 + C₂ * ΔT_l) N (k l) ≤
      (N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ * ΔT_l ^ ((k l + 1) * (p_c + 1)) *
        Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)) ∧
    binomLevelAmpFactor (1 + C₂ * ΔT_l) α₀ N ≤
      (N : ℝ) *
        Real.exp
          (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
            C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1))) := by
  intro ΔT_l
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hΔT_nn : 0 ≤ ΔT_l := by dsimp only [ΔT_l]; positivity
  have hNΔT : (N : ℝ) * ΔT_l = T / (N : ℝ) ^ (L - 1 - l) := by
    dsimp only [ΔT_l]; rw [← hT, mul_div_assoc']
  refine ⟨?_, ?_⟩
  · rw [binomLevelErrorTerm_apply]
    have hpow_ΔT : (C₃ * ΔT_l ^ (p_c + 1)) * (C₁ * ΔT_l ^ (p_c + 1)) ^ (k l) =
        C₁ ^ (k l) * C₃ * ΔT_l ^ ((k l + 1) * (p_c + 1)) := by
      rw [mul_pow, ← pow_mul]
      calc C₃ * ΔT_l ^ (p_c + 1) * (C₁ ^ k l * ΔT_l ^ ((p_c + 1) * k l))
          = C₁ ^ k l * C₃ * (ΔT_l ^ (p_c + 1) * ΔT_l ^ ((p_c + 1) * k l)) := by ring
        _ = C₁ ^ k l * C₃ * ΔT_l ^ ((k l + 1) * (p_c + 1)) := by
            rw [← pow_add, show (p_c + 1) + (p_c + 1) * k l = (k l + 1) * (p_c + 1) by ring]
    have hexp : (1 + C₂ * ΔT_l) ^ (N - k l - 1) ≤ Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)) := by
      refine (one_add_pow_le_exp_local (by positivity) _).trans (Real.exp_le_exp.mpr ?_)
      have hNk : ((N - k l - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (by omega)
      calc ((N - k l - 1 : ℕ) : ℝ) * (C₂ * ΔT_l)
          ≤ (N : ℝ) * (C₂ * ΔT_l) := mul_le_mul_of_nonneg_right hNk (by positivity)
        _ = C₂ * ((N : ℝ) * ΔT_l) := by ring
        _ = C₂ * T / (N : ℝ) ^ (L - 1 - l) := by rw [hNΔT]; ring
    calc (N.choose (k l + 1) : ℝ) * (C₃ * ΔT_l ^ (p_c + 1)) *
            (C₁ * ΔT_l ^ (p_c + 1)) ^ k l * (1 + C₂ * ΔT_l) ^ (N - k l - 1)
        = ((N.choose (k l + 1) : ℝ) * C₁ ^ k l * C₃ * ΔT_l ^ ((k l + 1) * (p_c + 1))) *
            (1 + C₂ * ΔT_l) ^ (N - k l - 1) := by
          rw [mul_assoc (N.choose (k l + 1) : ℝ), mul_assoc (N.choose (k l + 1) : ℝ),
            hpow_ΔT]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)
  · rw [binomLevelAmpFactor_apply]
    have hexp1 : (1 + C₂ * ΔT_l) ^ (N - 1) ≤ Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)) := by
      refine (one_add_pow_le_exp_local (by positivity) (N - 1)).trans (Real.exp_le_exp.mpr ?_)
      have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
      calc ((N - 1 : ℕ) : ℝ) * (C₂ * ΔT_l)
          ≤ (N : ℝ) * (C₂ * ΔT_l) := mul_le_mul_of_nonneg_right hN1 (by positivity)
        _ = C₂ * ((N : ℝ) * ΔT_l) := by ring
        _ = C₂ * T / (N : ℝ) ^ (L - 1 - l) := by rw [hNΔT]; ring
    have hexp2 : (1 + α₀) ^ (N - 1) ≤
        Real.exp (C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1))) := by
      have hpow : (1 + α₀) ^ (N - 1) ≤ (1 + C₁ * ΔT_l ^ (p_c + 1)) ^ (N - 1) :=
        pow_le_pow_left₀ (by linarith [hα₀.1]) (by linarith [hα₀.2]) (N - 1)
      refine hpow.trans ((one_add_pow_le_exp_local (by positivity) (N - 1)).trans
        (Real.exp_le_exp.mpr ?_))
      have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
      have hpow_den :
          (N : ℝ) ^ (L - 1 - l) * ((N : ℝ) ^ (L - 1 - l)) ^ p_c =
            (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)) := by
        rw [← pow_mul, ← pow_add,
          show (L - 1 - l) + (L - 1 - l) * p_c = (L - 1 - l) * (p_c + 1) by ring]
      calc ((N - 1 : ℕ) : ℝ) * (C₁ * ΔT_l ^ (p_c + 1))
          ≤ (N : ℝ) * (C₁ * ΔT_l ^ (p_c + 1)) := mul_le_mul_of_nonneg_right hN1 (by positivity)
        _ = C₁ * ((N : ℝ) * ΔT_l) * ΔT_l ^ p_c := by rw [pow_succ]; ring
        _ = C₁ * (T / (N : ℝ) ^ (L - 1 - l)) *
              (ΔT_top ^ p_c / ((N : ℝ) ^ (L - 1 - l)) ^ p_c) := by
            rw [hNΔT]; dsimp only [ΔT_l]; rw [div_pow]
        _ = C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)) := by
            rw [mul_assoc, div_mul_div_comm, hpow_den]; ring
    calc (N : ℝ) * (1 + C₂ * ΔT_l) ^ (N - 1) * (1 + α₀) ^ (N - 1)
        ≤ (N : ℝ) * Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)) *
            Real.exp (C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1))) := by
          have h1 : 0 ≤ (1 + α₀) ^ (N - 1) := pow_nonneg (by linarith [hα₀.1]) (N - 1)
          gcongr
      _ = _ := by rw [mul_assoc, ← Real.exp_add]

/-- Single-level product bound from levelwise exponential bounds on `E_l` and `A_j`, using the
finite geometric sum `1 - 1 / N ^ (L - l)` on the `C₂ * T` term. -/
theorem lemma_A7_term_product_bound {N L l p_c : ℕ} (k : ℕ → ℕ) {E A : ℕ → ℝ}
    {C₁ C₂ C₃ ΔT_top T : ℝ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hl : l ≤ L - 1)
    (hC₁ : 0 ≤ C₁) (hC₃ : 0 ≤ C₃) (hΔT_top : 0 ≤ ΔT_top)
    (hE : E l ≤ (N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ *
      (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ ((k l + 1) * (p_c + 1)) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)))
    (hA : ∀ j ∈ Finset.Icc (l + 1) (L - 1), 0 ≤ A j ∧ A j ≤ (N : ℝ) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - j) +
        C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - j) * (p_c + 1)))) :
    let ΔT_l : ℝ := ΔT_top / (N : ℝ) ^ (L - 1 - l)
    E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j ≤
      (N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ * ΔT_l ^ (k l * p_c + k l + p_c) * ΔT_top *
        Real.exp
          (C₂ * T * (1 - 1 / (N : ℝ) ^ (L - l)) / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ ((p_c + 1) * (L - 1 - l))) /
              (1 - 1 / (N : ℝ) ^ (p_c + 1))) := by
  intro ΔT_l
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let q₁ : ℝ := 1 / (N : ℝ)
  let q₂ : ℝ := 1 / (N : ℝ) ^ (p_c + 1)
  have hq₁_lt : q₁ < 1 := by simpa only [q₁, pow_one] using one_div_pow_lt_one hN (le_refl 1)
  have hq₂_lt : q₂ < 1 := one_div_pow_lt_one hN (by omega)
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j :=
    Finset.prod_nonneg fun j hj ↦ (hA j hj).1
  have hprod_le : ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j ≤
      (N : ℝ) ^ (L - 1 - l) *
        Real.exp (C₂ * T * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₁ ^ (L - 1 - j) +
          C₁ * T * ΔT_top ^ p_c * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₂ ^ (L - 1 - j)) := by
    calc ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j
        ≤ ∏ j ∈ Finset.Icc (l + 1) (L - 1), ((N : ℝ) *
            Real.exp (C₂ * T * q₁ ^ (L - 1 - j) + C₁ * T * ΔT_top ^ p_c * q₂ ^ (L - 1 - j))) := by
          refine Finset.prod_le_prod₀ (fun j hj ↦ (hA j hj).1) fun j hj ↦ (hA j hj).2.trans_eq ?_
          congr 2; dsimp only [q₁, q₂]
          rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm (p_c + 1),
            mul_one_div, mul_one_div]
      _ = (N : ℝ) ^ (L - 1 - l) *
            Real.exp (∑ j ∈ Finset.Icc (l + 1) (L - 1),
              (C₂ * T * q₁ ^ (L - 1 - j) + C₁ * T * ΔT_top ^ p_c * q₂ ^ (L - 1 - j))) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
            show L - 1 + 1 - (l + 1) = L - 1 - l by omega, Real.exp_sum]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hgeom₁ :
      q₁ ^ (L - 1 - l) + ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₁ ^ (L - 1 - j) =
        (1 - 1 / (N : ℝ) ^ (L - l)) / (1 - 1 / (N : ℝ)) := by
    rw [sum_Icc_pow_rev_eq hq₁_lt.ne (by omega), show L - 1 + 1 - (l + 1) = L - 1 - l by omega]
    have h1q : 1 - q₁ ≠ 0 := sub_ne_zero.mpr hq₁_lt.ne'
    have hL_eq : L - 1 - l + 1 = L - l := by omega
    calc q₁ ^ (L - 1 - l) + (1 - q₁ ^ (L - 1 - l)) / (1 - q₁)
        = (q₁ ^ (L - 1 - l) * (1 - q₁) + (1 - q₁ ^ (L - 1 - l))) / (1 - q₁) := by
          field_simp [h1q]
      _ = (1 - q₁ ^ (L - 1 - l + 1)) / (1 - q₁) := by rw [pow_succ]; ring
      _ = (1 - 1 / (N : ℝ) ^ (L - l)) / (1 - 1 / (N : ℝ)) := by
          rw [hL_eq]; dsimp only [q₁]; rw [div_pow, one_pow]
  have hgeom₂ :
      ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₂ ^ (L - 1 - j) =
        (1 - 1 / (N : ℝ) ^ ((p_c + 1) * (L - 1 - l))) / (1 - 1 / (N : ℝ) ^ (p_c + 1)) := by
    rw [sum_Icc_pow_rev_eq hq₂_lt.ne (by omega), show L - 1 + 1 - (l + 1) = L - 1 - l by omega]
    dsimp only [q₂]; rw [div_pow, one_pow, ← pow_mul]
  have hΔT_cancel :
      ΔT_l ^ ((k l + 1) * (p_c + 1)) * (N : ℝ) ^ (L - 1 - l) =
        ΔT_l ^ (k l * p_c + k l + p_c) * ΔT_top := by
    rw [show (k l + 1) * (p_c + 1) = (k l * p_c + k l + p_c) + 1 by ring, pow_succ, mul_assoc]
    congr 1; exact div_mul_cancel₀ _ (pow_ne_zero _ hN_pos.ne')
  have hE' : E l ≤ ((N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ * ΔT_l ^ ((k l + 1) * (p_c + 1))) *
      Real.exp (C₂ * T * q₁ ^ (L - 1 - l)) := by
    refine hE.trans_eq ?_; congr 2; dsimp only [q₁]; rw [div_pow, one_pow, mul_one_div]
  calc E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j
      ≤ (((N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ * ΔT_l ^ ((k l + 1) * (p_c + 1))) *
            Real.exp (C₂ * T * q₁ ^ (L - 1 - l))) *
          ((N : ℝ) ^ (L - 1 - l) *
            Real.exp (C₂ * T * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₁ ^ (L - 1 - j) +
              C₁ * T * ΔT_top ^ p_c * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₂ ^ (L - 1 - j))) :=
        mul_le_mul hE' hprod_le hprod_nn (by positivity)
    _ = ((N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ *
            (ΔT_l ^ ((k l + 1) * (p_c + 1)) * (N : ℝ) ^ (L - 1 - l))) *
          (Real.exp (C₂ * T * q₁ ^ (L - 1 - l)) *
            Real.exp (C₂ * T * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₁ ^ (L - 1 - j) +
              C₁ * T * ΔT_top ^ p_c * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₂ ^ (L - 1 - j))) := by
        ring
    _ = _ := by
        rw [← Real.exp_add, hΔT_cancel,
          show C₂ * T * q₁ ^ (L - 1 - l) +
              (C₂ * T * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₁ ^ (L - 1 - j) +
                C₁ * T * ΔT_top ^ p_c * ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₂ ^ (L - 1 - j)) =
            C₂ * T * (q₁ ^ (L - 1 - l) +
                ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₁ ^ (L - 1 - j)) +
              C₁ * T * ΔT_top ^ p_c *
                ∑ j ∈ Finset.Icc (l + 1) (L - 1), q₂ ^ (L - 1 - j) by ring,
          hgeom₁, hgeom₂]
        simp only [mul_div_assoc']; ring

/-- Level-zero error amplification bound with fine accuracy order `p₀` in `δ₀`. -/
theorem lemma_A5_delta0_product_bound {N L p₀ p_c : ℕ} {A : ℕ → ℝ}
    {δ₀ c C₁ C₂ ΔT_top ΔT₀ T : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L)
    (hc : 0 ≤ c) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hΔT_top : 0 ≤ ΔT_top) (hT : 0 ≤ T)
    (hΔT₀ : ΔT₀ = ΔT_top / (N : ℝ) ^ (L - 1)) (hNT : (N : ℝ) * ΔT_top = T)
    (hδ₀ : δ₀ = c * ΔT_top ^ (p₀ + 1) / (N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1))
    (hA : ∀ l ∈ Finset.Icc 1 (L - 1), 0 ≤ A l ∧ A l ≤ (N : ℝ) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
        C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)))) :
    δ₀ * ∏ l ∈ Finset.Icc 1 (L - 1), A l ≤
      c * T * ΔT₀ ^ p₀ *
        Real.exp
          (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
              (1 - 1 / (N : ℝ) ^ (p_c + 1))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let q₁ : ℝ := 1 / (N : ℝ)
  let q₂ : ℝ := 1 / (N : ℝ) ^ (p_c + 1)
  have hq₁_lt : q₁ < 1 := by simpa only [q₁, pow_one] using one_div_pow_lt_one hN (le_refl 1)
  have hq₂_lt : q₂ < 1 := one_div_pow_lt_one hN (by omega)
  have hδ₀_nn : 0 ≤ δ₀ := by rw [hδ₀]; positivity
  have hprod_le : ∏ l ∈ Finset.Icc 1 (L - 1), A l ≤
      (N : ℝ) ^ (L - 1) *
        Real.exp (C₂ * T * ((1 - q₁ ^ (L - 1)) / (1 - q₁)) +
          C₁ * T * ΔT_top ^ p_c * ((1 - q₂ ^ (L - 1)) / (1 - q₂))) := by
    calc ∏ l ∈ Finset.Icc 1 (L - 1), A l
        ≤ ∏ l ∈ Finset.Icc 1 (L - 1), ((N : ℝ) *
            Real.exp (C₂ * T * q₁ ^ (L - 1 - l) + C₁ * T * ΔT_top ^ p_c * q₂ ^ (L - 1 - l))) := by
          refine Finset.prod_le_prod₀ (fun l hl ↦ (hA l hl).1) fun l hl ↦ (hA l hl).2.trans_eq ?_
          congr 2; dsimp only [q₁, q₂]
          rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm (p_c + 1),
            mul_one_div, mul_one_div]
      _ = (N : ℝ) ^ (L - 1) *
            Real.exp (C₂ * T * ∑ l ∈ Finset.Icc 1 (L - 1), q₁ ^ (L - 1 - l) +
              C₁ * T * ΔT_top ^ p_c * ∑ l ∈ Finset.Icc 1 (L - 1), q₂ ^ (L - 1 - l)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
            show L - 1 + 1 - 1 = L - 1 by omega, ← Real.exp_sum, Finset.sum_add_distrib,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by
          rw [sum_Icc_pow_rev_eq hq₁_lt.ne (by omega), sum_Icc_pow_rev_eq hq₂_lt.ne (by omega),
            show L - 1 + 1 - 1 = L - 1 by omega]
  have hcoeff : δ₀ * (N : ℝ) ^ (L - 1) = c * T * ΔT₀ ^ p₀ := by
    rw [hδ₀, hΔT₀, div_pow, ← pow_mul]
    have hpow_ge : 1 ≤ (L - 1) * (p₀ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos p₀)
    have hN_pow : (N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1) * (N : ℝ) =
        (N : ℝ) ^ (L - 1) * (N : ℝ) ^ ((L - 1) * p₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hpow_ge,
        show (L - 1) * (p₀ + 1) = (L - 1) + (L - 1) * p₀ by ring, pow_add]
    calc (c * ΔT_top ^ (p₀ + 1) / (N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1)) * (N : ℝ) ^ (L - 1)
        = (c * ((N : ℝ) * ΔT_top) * (ΔT_top ^ p₀ * (N : ℝ) ^ (L - 1))) /
            ((N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1) * (N : ℝ)) := by
          rw [pow_succ]; field_simp [hN_pos.ne']
      _ = (c * T * (ΔT_top ^ p₀ * (N : ℝ) ^ (L - 1))) /
            ((N : ℝ) ^ (L - 1) * (N : ℝ) ^ ((L - 1) * p₀)) := by rw [hNT, hN_pow]
      _ = c * T * (ΔT_top ^ p₀ / (N : ℝ) ^ ((L - 1) * p₀)) := by field_simp [hN_pos.ne']
  have hq₁_pow : q₁ ^ L ≤ q₁ ^ (L - 1) :=
    pow_le_pow_of_le_one (by positivity) hq₁_lt.le (by omega)
  have hq₂_pow : q₂ ^ L ≤ q₂ ^ (L - 1) :=
    pow_le_pow_of_le_one (by positivity) hq₂_lt.le (by omega)
  have h1 : (1 - q₁ ^ (L - 1)) / (1 - q₁) ≤ (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) := by
    have hnum : 1 - q₁ ^ (L - 1) ≤ 1 - 1 / (N : ℝ) ^ L := by
      have hq1L : q₁ ^ L = 1 / (N : ℝ) ^ L := by dsimp only [q₁]; rw [div_pow, one_pow]
      linarith
    exact div_le_div_of_nonneg_right hnum (sub_pos.mpr hq₁_lt).le
  have h2 : (1 - q₂ ^ (L - 1)) / (1 - q₂) ≤
      (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) / (1 - 1 / (N : ℝ) ^ (p_c + 1)) := by
    have hnum : 1 - q₂ ^ (L - 1) ≤ 1 - 1 / (N : ℝ) ^ (L * (p_c + 1)) := by
      have hq2L : q₂ ^ L = 1 / (N : ℝ) ^ (L * (p_c + 1)) := by
        dsimp only [q₂]; rw [div_pow, one_pow, ← pow_mul, mul_comm]
      linarith
    exact div_le_div_of_nonneg_right hnum (sub_pos.mpr hq₂_lt).le
  have hΔT₀_nn : 0 ≤ ΔT₀ := by rw [hΔT₀]; positivity
  calc δ₀ * ∏ l ∈ Finset.Icc 1 (L - 1), A l
      ≤ (δ₀ * (N : ℝ) ^ (L - 1)) * Real.exp
          (C₂ * T * ((1 - q₁ ^ (L - 1)) / (1 - q₁)) +
            C₁ * T * ΔT_top ^ p_c * ((1 - q₂ ^ (L - 1)) / (1 - q₂))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod_le hδ₀_nn
    _ ≤ c * T * ΔT₀ ^ p₀ * Real.exp
          (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
              (1 - 1 / (N : ℝ) ^ (p_c + 1))) := by
        rw [hcoeff]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ ?_)) (by positivity)
        · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        · rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma sum_product_bound_core {N L k_eff p_c : ℕ} (k : ℕ → ℕ) {E A : ℕ → ℝ}
    {C₁ C₂ C₃ ΔT_top T Mcoeff : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L) (hpk : 1 ≤ p_c ∨ 1 ≤ k_eff)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT_top0 : 0 ≤ ΔT_top) (hT : 0 ≤ T)
    (hM_nn : 0 ≤ Mcoeff)
    (hM_le : ∀ l ∈ Finset.Icc 1 (L - 1), (N.choose (k l + 1) : ℝ) * C₃ * C₁ ^ (k l) ≤ Mcoeff)
    (hpow_le : ∀ l ∈ Finset.Icc 1 (L - 1),
      (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ (k l * p_c + k l + p_c) ≤
        (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ (k_eff * p_c + k_eff + p_c))
    (hE : ∀ l ∈ Finset.Icc 1 (L - 1),
      E l ≤ (N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ *
        (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ ((k l + 1) * (p_c + 1)) *
        Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)))
    (hA : ∀ l ∈ Finset.Icc 1 (L - 1), 0 ≤ A l ∧ A l ≤ (N : ℝ) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
        C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)))) :
    ∑ l ∈ Finset.Icc 1 (L - 1), E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j ≤
      Real.exp
          (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
        Mcoeff *
        (ΔT_top ^ (k_eff * p_c + k_eff + p_c + 1) /
          (1 - (1 / (N : ℝ)) ^ (k_eff * p_c + k_eff + p_c))) := by
  let s : ℕ := k_eff * p_c + k_eff + p_c
  have hs_pos : 1 ≤ s := by
    rcases hpk with hp | hk0 <;> [dsimp only [s]; dsimp only [s]] <;> nlinarith
  let q : ℝ := (1 / (N : ℝ)) ^ s
  have hq_nn : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    dsimp only [q]; rw [div_pow, one_pow]; exact one_div_pow_lt_one hN hs_pos
  let expTop : ℝ := Real.exp
    (C₂ * T / (1 - 1 / (N : ℝ)) + C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1)))
  have h1q1_pos : 0 < 1 - 1 / (N : ℝ) :=
    sub_pos.mpr (by simpa only [pow_one] using one_div_pow_lt_one hN (le_refl 1))
  have h1q2_pos : 0 < 1 - 1 / (N : ℝ) ^ (p_c + 1) :=
    sub_pos.mpr (one_div_pow_lt_one hN (by omega))
  have hterm : ∀ l ∈ Finset.Icc 1 (L - 1),
      E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j ≤
        expTop * Mcoeff * ΔT_top ^ (s + 1) * q ^ (L - 1 - l) := fun l hl ↦ by
    have hl_le : l ≤ L - 1 := (Finset.mem_Icc.mp hl).2
    have h7 := lemma_A7_term_product_bound (L := L) k hN (by omega) hl_le hC₁ hC₃ hΔT_top0
      (hE l hl) fun j hj ↦ hA j (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hj).1; omega, (Finset.mem_Icc.mp hj).2⟩)
    dsimp only at h7
    have hexp_le : Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ (L - l)) / (1 - 1 / (N : ℝ)) +
          C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ ((p_c + 1) * (L - 1 - l))) /
            (1 - 1 / (N : ℝ) ^ (p_c + 1))) ≤ expTop :=
      Real.exp_le_exp.mpr (add_le_add
        (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))) h1q1_pos.le)
        (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity))) h1q2_pos.le))
    have hcoeff_le : (N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ ≤ Mcoeff :=
      (hM_le l hl).trans_eq' (by ring)
    have hpow_eq : (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ s * ΔT_top =
        ΔT_top ^ (s + 1) * q ^ (L - 1 - l) := by
      have hq_pow : q ^ (L - 1 - l) = 1 / (N : ℝ) ^ ((L - 1 - l) * s) := by
        dsimp only [q]; rw [← pow_mul, mul_comm s (L - 1 - l), div_pow, one_pow]
      rw [div_pow, pow_succ ΔT_top s, hq_pow]; ring
    have hpow_l := hpow_le l hl
    have hpos_l : 0 ≤ (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ (k l * p_c + k l + p_c) * ΔT_top := by
      positivity
    calc E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j
        ≤ ((N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃) *
            ((ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ (k l * p_c + k l + p_c) * ΔT_top) *
            Real.exp (C₂ * T * (1 - 1 / (N : ℝ) ^ (L - l)) / (1 - 1 / (N : ℝ)) +
              C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ ((p_c + 1) * (L - 1 - l))) /
                (1 - 1 / (N : ℝ) ^ (p_c + 1))) := h7.trans_eq (by ring)
      _ ≤ Mcoeff * ((ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ s * ΔT_top) * expTop := by
          gcongr
      _ = expTop * Mcoeff * ΔT_top ^ (s + 1) * q ^ (L - 1 - l) := by rw [hpow_eq]; ring
  calc ∑ l ∈ Finset.Icc 1 (L - 1), E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j
      ≤ ∑ l ∈ Finset.Icc 1 (L - 1), expTop * Mcoeff * ΔT_top ^ (s + 1) * q ^ (L - 1 - l) :=
        Finset.sum_le_sum hterm
    _ = expTop * Mcoeff * ΔT_top ^ (s + 1) * ∑ l ∈ Finset.Icc 1 (L - 1), q ^ (L - 1 - l) := by
        rw [← Finset.mul_sum]
    _ ≤ expTop * Mcoeff * ΔT_top ^ (s + 1) * (1 / (1 - q)) := by
        have hexpTop_nn : 0 ≤ expTop := Real.exp_nonneg _
        gcongr
        rw [sum_Icc_pow_rev_eq hq_lt.ne (by omega)]
        exact div_le_div_of_nonneg_right
          (sub_le_self 1 (pow_nonneg hq_nn _)) (sub_pos.mpr hq_lt).le
    _ = expTop * Mcoeff * (ΔT_top ^ (s + 1) / (1 - q)) := by ring

/-- Summed multilevel error bound for varying iteration counts `k_min ≤ k l` when `ΔT_{L-1} ≤ 1`,
using `ΔT_{L-1} ^ p_c` inside the exponential and `ΔT_{L-1} ^ (k_min * p_c + k_min + p_c + 1)`.
-/
theorem lemma_A6_sum_product_bound {N L k_min p_c : ℕ} (k : ℕ → ℕ) {E A : ℕ → ℝ}
    {C₁ C₂ C₃ ΔT_top T : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L)
    (hk : ∀ l ∈ Finset.Icc 1 (L - 1), k_min ≤ k l) (hpk : 1 ≤ p_c ∨ 1 ≤ k_min)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hΔT_top0 : 0 ≤ ΔT_top) (hΔT_top1 : ΔT_top ≤ 1) (hT : 0 ≤ T)
    (hE : ∀ l ∈ Finset.Icc 1 (L - 1),
      E l ≤ (N.choose (k l + 1) : ℝ) * C₁ ^ (k l) * C₃ *
        (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ ((k l + 1) * (p_c + 1)) *
        Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)))
    (hA : ∀ l ∈ Finset.Icc 1 (L - 1), 0 ≤ A l ∧ A l ≤ (N : ℝ) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
        C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)))) :
    let hne : (Finset.Icc 1 (L - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    let Mcoeff : ℝ :=
      (Finset.Icc 1 (L - 1)).sup' hne fun l ↦ (N.choose (k l + 1) : ℝ) * C₃ * C₁ ^ (k l)
    ∑ l ∈ Finset.Icc 1 (L - 1), E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j ≤
      Real.exp
          (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
        Mcoeff *
        (ΔT_top ^ (k_min * p_c + k_min + p_c + 1) /
          (1 - (1 / (N : ℝ)) ^ (k_min * p_c + k_min + p_c))) := by
  intro hne Mcoeff
  refine sum_product_bound_core k hN hL hpk hC₁ hC₂ hC₃ hΔT_top0 hT
    (le_trans (by positivity) (Finset.le_sup' (f := fun l ↦
      (N.choose (k l + 1) : ℝ) * C₃ * C₁ ^ (k l)) hne.choose_spec))
    (fun l hl ↦ Finset.le_sup' (f := fun j ↦ (N.choose (k j + 1) : ℝ) * C₃ * C₁ ^ (k j)) hl)
    (fun l hl ↦ ?_) hE hA
  have hΔT_l_le : ΔT_top / (N : ℝ) ^ (L - 1 - l) ≤ 1 :=
    div_le_one_of_le₀ (hΔT_top1.trans
      (by exact_mod_cast (Nat.one_le_pow (L - 1 - l) N (by omega) : 1 ≤ N ^ (L - 1 - l))))
      (by positivity)
  have hk_le := hk l hl
  exact pow_le_pow_of_le_one (by positivity) hΔT_l_le (by nlinarith)

/-- Summed multilevel error bound for constant iteration count `k` and arbitrary coarsest step
size `ΔT_{L-1} ≥ 0`. -/
theorem lemma_A6_sum_product_bound_uniform {N L k p_c : ℕ} {E A : ℕ → ℝ}
    {C₁ C₂ C₃ ΔT_top T : ℝ} (hN : 2 ≤ N) (hL : 1 ≤ L) (hpk : 1 ≤ p_c ∨ 1 ≤ k)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT_top0 : 0 ≤ ΔT_top) (hT : 0 ≤ T)
    (hE : ∀ l ∈ Finset.Icc 1 (L - 1),
      E l ≤ (N.choose (k + 1) : ℝ) * C₁ ^ k * C₃ *
        (ΔT_top / (N : ℝ) ^ (L - 1 - l)) ^ ((k + 1) * (p_c + 1)) *
        Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l)))
    (hA : ∀ l ∈ Finset.Icc 1 (L - 1), 0 ≤ A l ∧ A l ≤ (N : ℝ) *
      Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - l) +
        C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - l) * (p_c + 1)))) :
    ∑ l ∈ Finset.Icc 1 (L - 1), E l * ∏ j ∈ Finset.Icc (l + 1) (L - 1), A j ≤
      Real.exp
          (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
        ((N.choose (k + 1) : ℝ) * C₃ * C₁ ^ k) *
        (ΔT_top ^ (k * p_c + k + p_c + 1) / (1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c))) := by
  rcases Nat.eq_or_lt_of_le hL with rfl | hL2
  · simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty]
    have h1q1 : 0 < 1 - 1 / (N : ℝ) :=
      sub_pos.mpr (by simpa only [pow_one] using one_div_pow_lt_one hN (le_refl 1))
    have h1q2 : 0 < 1 - 1 / (N : ℝ) ^ (p_c + 1) :=
      sub_pos.mpr (one_div_pow_lt_one hN (by omega))
    have hs_pos : 1 ≤ k * p_c + k + p_c := by rcases hpk with hp | hk0 <;> nlinarith
    have h1q : 0 < 1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c) := by
      rw [div_pow, one_pow]; exact sub_pos.mpr (one_div_pow_lt_one hN hs_pos)
    positivity
  · exact sum_product_bound_core (fun _ ↦ k) hN hL2 hpk hC₁ hC₂ hC₃ hΔT_top0 hT
      (by positivity) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hE hA

/-- Uniform-coarsening geometric-series multilevel Parareal error estimate for constant
coarsening factor `N ≥ 2`, `L ≥ 2` levels, constant iteration count `k`, and coarsest step
size `ΔT_{L-1}` on active indices inside the time horizon. -/
theorem cor_3_5_multilevel_uniform {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N L k p_c p₀ : ℕ)
    {C₁ C₂ C₃ ΔT₀ c : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L) (hpk : 1 ≤ p_c ∨ 1 ≤ k)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT₀ : 0 ≤ ΔT₀) (hc : 0 ≤ c)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ (L - 1) → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤
        c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 (L - 1), ∀ m < (offset + n) * N ^ (L - 1 - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ (1 + C₂ * levelStep ΔT₀ N j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 (L - 1), ∀ m < (offset + n) * N ^ (L - 1 - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ * levelStep ΔT₀ N j ^ (p_c + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 (L - 1), ∀ m < (offset + n) * N ^ (L - 1 - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤
        C₃ * levelStep ΔT₀ N j ^ (p_c + 1)) :
    let ΔT_top : ℝ := levelStep ΔT₀ N (L - 1)
    let T : ℝ := (N : ℝ) * ΔT_top
    ‖multilevelParareal G F₀ N (fun _ ↦ k) (L - 1) offset u₀ n -
        exactMultilevelRollout E₀ N (L - 1) offset u₀ n‖ ≤
      c * T * ΔT₀ ^ p₀ *
        Real.exp
          (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
              (1 - 1 / (N : ℝ) ^ (p_c + 1))) +
      Real.exp
          (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
        ((N.choose (k + 1) : ℝ) * C₃ * C₁ ^ k) *
        (ΔT_top ^ (k * p_c + k + p_c + 1) / (1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c))) := by
  intro ΔT_top T
  have hN_pos : 0 < N := by omega
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hΔT_top_nn : 0 ≤ ΔT_top := levelStep_nonneg hΔT₀ N (L - 1)
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  obtain ⟨α₀, hα₀_mem, h34⟩ := thm_3_4_multilevel_binomial G F₀ E₀ N (L - 1) (fun _ ↦ k)
    (fun _ ↦ C₁) (fun _ ↦ C₂) (fun _ ↦ C₃) (fun _ ↦ p_c) p₀ (by omega) hΔT₀ hc
    (fun _ _ ↦ hC₁) (fun _ _ ↦ hC₂) (fun _ _ ↦ hC₃) offset u₀ hn hlevel0 hG_lip hdiff_lip hloc
  let E_term : ℕ → ℝ := fun j ↦ levelBinomErrorTerm C₁ C₂ C₃ (levelStep ΔT₀ N j) p_c N k
  let A_term : ℕ → ℝ := fun j ↦ levelBinomAmpFactor C₂ (levelStep ΔT₀ N j) (α₀ j) N
  have hA_nn : ∀ j ∈ Finset.Icc 1 (L - 1), 0 ≤ A_term j := fun j hj ↦ by
    dsimp only [A_term]
    rw [levelBinomAmpFactor_eq_binomLevelAmpFactor, binomLevelAmpFactor_apply]
    have hΔj := levelStep_nonneg hΔT₀ N j; have hαj := (hα₀_mem j hj).1; positivity
  have hstep_div : ∀ j ∈ Finset.Icc 1 (L - 1),
      levelStep ΔT₀ N j = ΔT_top / (N : ℝ) ^ (L - 1 - j) :=
    fun j hj ↦ levelStep_eq_coarsest_div ΔT₀ hN_pos (Finset.mem_Icc.mp hj).2
  have hA8 : ∀ j ∈ Finset.Icc 1 (L - 1),
      E_term j ≤ (N.choose (k + 1) : ℝ) * C₁ ^ k * C₃ *
        (ΔT_top / (N : ℝ) ^ (L - 1 - j)) ^ ((k + 1) * (p_c + 1)) *
        Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - j)) ∧
      (0 ≤ A_term j ∧ A_term j ≤ (N : ℝ) * Real.exp (C₂ * T / (N : ℝ) ^ (L - 1 - j) +
        C₁ * T * ΔT_top ^ p_c / (N : ℝ) ^ ((L - 1 - j) * (p_c + 1)))) := by
    intro j hj
    have hj_eq := hstep_div j hj; have hαj := hα₀_mem j hj; rw [hj_eq] at hαj
    have h8 := lemma_A8_E_A_bounds (L := L) (l := j) (fun _ ↦ k) hN_pos
      hC₁ hC₂ hC₃ hΔT_top_nn rfl hαj
    dsimp only at h8
    refine ⟨?_, hA_nn j hj, ?_⟩
    · dsimp only [E_term]; rw [levelBinomErrorTerm_eq_binomLevelErrorTerm, hj_eq]; exact h8.1
    · dsimp only [A_term]; rw [levelBinomAmpFactor_eq_binomLevelAmpFactor, hj_eq]; exact h8.2
  have hbin_le :
      ∑ j ∈ Finset.Icc 1 (L - 1),
          levelBinomErrorTerm C₁ C₂ C₃ (levelStep ΔT₀ N j) p_c (if j = L - 1 then n else N) k *
            ∏ m ∈ Finset.Icc (j + 1) (L - 1),
              levelBinomAmpFactor C₂ (levelStep ΔT₀ N m) (α₀ m) N ≤
        ∑ j ∈ Finset.Icc 1 (L - 1),
          E_term j * ∏ m ∈ Finset.Icc (j + 1) (L - 1), A_term m := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hE_le : levelBinomErrorTerm C₁ C₂ C₃ (levelStep ΔT₀ N j) p_c
        (if j = L - 1 then n else N) k ≤ E_term j := by
      dsimp only [E_term]; split_ifs
      · exact levelBinomErrorTerm_le_of_le hC₁ hC₂ hC₃ (levelStep_nonneg hΔT₀ N j) hn
      · exact le_rfl
    have hprod_nn : 0 ≤ ∏ m ∈ Finset.Icc (j + 1) (L - 1), A_term m :=
      Finset.prod_nonneg fun m hm ↦ hA_nn m (Finset.mem_Icc.mpr
        ⟨by have := (Finset.mem_Icc.mp hm).1; omega, (Finset.mem_Icc.mp hm).2⟩)
    exact mul_le_mul_of_nonneg_right hE_le hprod_nn
  have hΔT₀_div : ΔT₀ = ΔT_top / (N : ℝ) ^ (L - 1) := by
    simpa only [levelStep_zero, Nat.sub_zero] using
      levelStep_eq_coarsest_div ΔT₀ hN_pos (by omega : 0 ≤ L - 1)
  have hδ₀_eq : c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀ =
      c * ΔT_top ^ (p₀ + 1) / (N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1) := by
    rw [levelStep_eq_pow_mul, pow_one, hΔT₀_div, div_pow, ← pow_mul]
    have hpow_ge : 1 ≤ (L - 1) * (p₀ + 1) := Nat.mul_pos (by omega) (Nat.succ_pos p₀)
    have hN_pow : (N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1) * (N : ℝ) =
        (N : ℝ) ^ (L - 1) * (N : ℝ) ^ ((L - 1) * p₀) := by
      rw [← pow_succ, Nat.sub_add_cancel hpow_ge,
        show (L - 1) * (p₀ + 1) = (L - 1) + (L - 1) * p₀ by ring, pow_add]
    calc c * ((N : ℝ) * (ΔT_top / (N : ℝ) ^ (L - 1))) *
          (ΔT_top ^ p₀ / (N : ℝ) ^ ((L - 1) * p₀))
        = c * (ΔT_top ^ p₀ * ΔT_top) * (N : ℝ) /
            ((N : ℝ) ^ (L - 1) * (N : ℝ) ^ ((L - 1) * p₀)) := by field_simp [hN_real_pos.ne']
      _ = c * ΔT_top ^ (p₀ + 1) * (N : ℝ) / ((N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1) * (N : ℝ)) := by
          rw [← pow_succ, hN_pow]
      _ = c * ΔT_top ^ (p₀ + 1) / (N : ℝ) ^ ((L - 1) * (p₀ + 1) - 1) := by
          field_simp [hN_real_pos.ne']
  have hA5 := lemma_A5_delta0_product_bound hN hL hc hC₁ hC₂ hΔT_top_nn hT_nn
    hΔT₀_div rfl hδ₀_eq fun j hj ↦ (hA8 j hj).2
  have hA6 := lemma_A6_sum_product_bound_uniform hN (by omega : 1 ≤ L) hpk
    hC₁ hC₂ hC₃ hΔT_top_nn hT_nn (fun j hj ↦ (hA8 j hj).1) fun j hj ↦ (hA8 j hj).2
  exact (h34.trans (add_le_add (hbin_le.trans hA6) hA5)).trans_eq (add_comm _ _)

private lemma div_one_sub_inv_pow_le_two {N s : ℕ} {a : ℝ} (hN : 2 ≤ N) (hs : 1 ≤ s)
    (ha : 0 ≤ a) :
    a / (1 - 1 / (N : ℝ) ^ s) ≤ 2 * a := by
  have hNs : (2 : ℝ) ≤ (N : ℝ) ^ s := by
    have h2 : 2 ≤ N ^ s := le_trans hN (Nat.le_self_pow (by omega : s ≠ 0) N)
    exact_mod_cast h2
  have hden : (1 / 2 : ℝ) ≤ 1 - 1 / (N : ℝ) ^ s := by
    have hinv : 1 / (N : ℝ) ^ s ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hNs
    linarith
  have hden_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) ^ s := by linarith
  rw [div_le_iff₀ hden_pos]
  nlinarith

/-- Simplified `2`-bounded uniform-coarsening multilevel Parareal error estimate derived from
`cor_3_5_multilevel_uniform` on active indices inside the time horizon. -/
theorem cor_3_5_multilevel_uniform_simplified {E : Type*} [NormedAddCommGroup E]
    (G : ℕ → ℕ → E → E) (F₀ E₀ : ℕ → E → E) (N L k p_c p₀ : ℕ)
    {C₁ C₂ C₃ ΔT₀ c : ℝ} (hN : 2 ≤ N) (hL : 2 ≤ L) (hpk : 1 ≤ p_c ∨ 1 ≤ k)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hΔT₀ : 0 ≤ ΔT₀) (hc : 0 ≤ c)
    (offset : ℕ) (u₀ : E) {n : ℕ} (hn : n ≤ N)
    (hlevel0 : ∀ off, off + N ≤ (offset + n) * N ^ (L - 1) → ∀ x : E,
      ‖seqTraj (fun m ↦ F₀ (off + m)) x N - seqTraj (fun m ↦ E₀ (off + m)) x N‖ ≤
        c * levelStep ΔT₀ N 1 * ΔT₀ ^ p₀)
    (hG_lip : ∀ j ∈ Finset.Icc 1 (L - 1), ∀ m < (offset + n) * N ^ (L - 1 - j), ∀ x y : E,
      ‖G j m x - G j m y‖ ≤ (1 + C₂ * levelStep ΔT₀ N j) * ‖x - y‖)
    (hdiff_lip : ∀ j ∈ Finset.Icc 1 (L - 1), ∀ m < (offset + n) * N ^ (L - 1 - j), ∀ x y : E,
      ‖(exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x) -
          (exactMultilevelRollout E₀ N (j - 1) (m * N) y N - G j m y)‖ ≤
        C₁ * levelStep ΔT₀ N j ^ (p_c + 1) * ‖x - y‖)
    (hloc : ∀ j ∈ Finset.Icc 1 (L - 1), ∀ m < (offset + n) * N ^ (L - 1 - j), ∀ x : E,
      ‖exactMultilevelRollout E₀ N (j - 1) (m * N) x N - G j m x‖ ≤
        C₃ * levelStep ΔT₀ N j ^ (p_c + 1)) :
    let ΔT_top : ℝ := levelStep ΔT₀ N (L - 1)
    let T : ℝ := (N : ℝ) * ΔT_top
    ‖multilevelParareal G F₀ N (fun _ ↦ k) (L - 1) offset u₀ n -
        exactMultilevelRollout E₀ N (L - 1) offset u₀ n‖ ≤
      2 * (C₃ * C₁ ^ k * (N : ℝ) ^ (k + 1) * ΔT_top ^ (k * p_c + k + p_c + 1) /
          ((k + 1).factorial : ℝ)) *
          Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) +
        c * T * ΔT₀ ^ p₀ * Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) := by
  intro ΔT_top T
  have hΔT_top_nn : 0 ≤ ΔT_top := levelStep_nonneg hΔT₀ N (L - 1)
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have hbase := cor_3_5_multilevel_uniform G F₀ E₀ N L k p_c p₀ hN hL hpk hC₁ hC₂ hC₃ hΔT₀ hc
    offset u₀ hn hlevel0 hG_lip hdiff_lip hloc
  dsimp only at hbase
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp_a : C₂ * T / (1 - 1 / (N : ℝ)) ≤ 2 * (C₂ * T) := by
    simpa only [pow_one] using div_one_sub_inv_pow_le_two hN (le_refl 1) (mul_nonneg hC₂ hT_nn)
  have hexp_b : C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1)) ≤
      2 * (C₁ * T * ΔT_top ^ p_c) :=
    div_one_sub_inv_pow_le_two hN (by omega) (by positivity)
  have hden1_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) :=
    sub_pos.mpr (by simpa only [pow_one] using one_div_pow_lt_one hN (le_refl 1))
  have hden2_pos : (0 : ℝ) < 1 - 1 / (N : ℝ) ^ (p_c + 1) :=
    sub_pos.mpr (one_div_pow_lt_one hN (by omega))
  have hexp1 :
      Real.exp
          (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
              (1 - 1 / (N : ℝ) ^ (p_c + 1))) ≤
        Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) := by
    apply Real.exp_le_exp.mpr
    have h1 : C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) ≤
        C₂ * T / (1 - 1 / (N : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ hden1_pos.le
      have hfac : 1 - 1 / (N : ℝ) ^ L ≤ 1 := sub_le_self 1 (by positivity)
      exact (mul_le_mul_of_nonneg_left hfac (mul_nonneg hC₂ hT_nn)).trans_eq (mul_one _)
    have h2 : C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
          (1 - 1 / (N : ℝ) ^ (p_c + 1)) ≤
        C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1)) := by
      refine div_le_div_of_nonneg_right ?_ hden2_pos.le
      have hfac : 1 - 1 / (N : ℝ) ^ (L * (p_c + 1)) ≤ 1 := sub_le_self 1 (by positivity)
      exact (mul_le_mul_of_nonneg_left hfac (by positivity)).trans_eq (mul_one _)
    linarith
  have hexp2 :
      Real.exp
          (C₂ * T / (1 - 1 / (N : ℝ)) +
            C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) ≤
        Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hchoose : (N.choose (k + 1) : ℝ) ≤ (N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    simpa only [one_pow, mul_one] using choose_mul_pow_le_local (n := N) (k := k) (h := 1)
      zero_le_one
  have hs_pos : 1 ≤ k * p_c + k + p_c := by rcases hpk with hp | hk0 <;> nlinarith
  have hgeom :
      ΔT_top ^ (k * p_c + k + p_c + 1) / (1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c)) ≤
        2 * ΔT_top ^ (k * p_c + k + p_c + 1) := by
    rw [div_pow, one_pow]
    exact div_one_sub_inv_pow_le_two hN hs_pos (by positivity)
  have hterm1 :
      c * T * ΔT₀ ^ p₀ *
          Real.exp
            (C₂ * T * (1 - 1 / (N : ℝ) ^ L) / (1 - 1 / (N : ℝ)) +
              C₁ * T * ΔT_top ^ p_c * (1 - 1 / (N : ℝ) ^ (L * (p_c + 1))) /
                (1 - 1 / (N : ℝ) ^ (p_c + 1))) ≤
        c * T * ΔT₀ ^ p₀ * Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) :=
    mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hterm2 :
      Real.exp
            (C₂ * T / (1 - 1 / (N : ℝ)) +
              C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
          ((N.choose (k + 1) : ℝ) * C₃ * C₁ ^ k) *
          (ΔT_top ^ (k * p_c + k + p_c + 1) / (1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c))) ≤
        2 * (C₃ * C₁ ^ k * (N : ℝ) ^ (k + 1) * ΔT_top ^ (k * p_c + k + p_c + 1) /
            ((k + 1).factorial : ℝ)) *
          Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) := by
    have hden_g : 0 < 1 - (1 / (N : ℝ)) ^ (k * p_c + k + p_c) := by
      rw [div_pow, one_pow]; exact sub_pos.mpr (one_div_pow_lt_one hN hs_pos)
    have hcoeff : (N.choose (k + 1) : ℝ) * C₃ * C₁ ^ k ≤
        ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * C₃ * C₁ ^ k := by
      have : 0 ≤ C₃ * C₁ ^ k := by positivity
      calc (N.choose (k + 1) : ℝ) * C₃ * C₁ ^ k
          = (N.choose (k + 1) : ℝ) * (C₃ * C₁ ^ k) := by ring
        _ ≤ ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * (C₃ * C₁ ^ k) :=
            mul_le_mul_of_nonneg_right hchoose this
        _ = ((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * C₃ * C₁ ^ k := by ring
    have hprod1 :
        Real.exp
              (C₂ * T / (1 - 1 / (N : ℝ)) +
                C₁ * T * ΔT_top ^ p_c / (1 - 1 / (N : ℝ) ^ (p_c + 1))) *
            ((N.choose (k + 1) : ℝ) * C₃ * C₁ ^ k) ≤
          Real.exp (2 * (C₂ * T + C₁ * T * ΔT_top ^ p_c)) *
            (((N : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) * C₃ * C₁ ^ k) :=
      mul_le_mul hexp2 hcoeff (by positivity) (by positivity)
    have hprod2 := mul_le_mul hprod1 hgeom (by positivity) (by positivity)
    exact hprod2.trans_eq (by ring)
  exact (hbase.trans (add_le_add hterm1 hterm2)).trans_eq (add_comm _ _)

end AppendixA2

end Papers.arxiv_2211_17239
