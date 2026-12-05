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

public import PaperLib.InformationTheory.Coding.MethodOfTypes
public import PaperLib.InformationTheory.Coding.SupportLemma
public import Papers.arxiv_2209_10275.Converse
public import Papers.arxiv_2209_10275.DirectCore
public import Papers.arxiv_2209_10275.OohamaCore

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# WAK Achievable Rate Region: Converse (Theorem 1) and Typicality Concentration Helpers

Converse direction $\mathcal{R}_{\mathrm{WAK}} \subseteq \mathcal{R}$ of Theorem 1
(`arXiv:2209.10275`, Section II-B), together with product-distribution Chebyshev concentration and
uniform continuity bounds for Shannon entropy used in the achievability proof of Theorem 1.

## Main declarations

- `Papers.arxiv_2209_10275.klDivBase2_eq_zero_iff_eq`: strict positivity of base-$2$ KL
  divergence (`D(P ‖ Q) = 0 ↔ P = Q` when `P.support ⊆ Q.support`).
- `Papers.arxiv_2209_10275.jointMutualInfoBase2_swap`: symmetry
  $I(Y \land U) = I(U \land Y)$.
- `Papers.arxiv_2209_10275.mem_wakSingleLetterRegion_of_fin`: Support Lemma cardinality
  reduction $|\mathcal{U}| \le |\mathcal{Y}| + 1$ for finite-alphabet witnesses.
- `Papers.arxiv_2209_10275.wakAchievableRegion_subset_wakSingleLetterRegion`: Theorem 1 converse
  $\mathcal{R}_{\mathrm{WAK}} \subseteq \mathcal{R}$.
- `Papers.arxiv_2209_10275.pmf_pi_empirical_tail_le`: product-measure Chebyshev tail bound for
  empirical frequencies of independent finite-alphabet coordinates.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Theorem 1, Eqs. (1)–(2),
  `main.tex:266–282`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

section AchievableCore

/-- A distribution with zero base-$2$ KL divergence relative to `Q` (and support inside `Q`)
equals `Q`. -/
lemma klDivBase2_eq_zero_iff_eq {α : Type*} [Fintype α] {P Q : PMF α}
    (hsupp : ∀ a : α, P a ≠ 0 → Q a ≠ 0) :
    klDivBase2 P Q = 0 ↔ P = Q := by
  refine ⟨fun hkl ↦ ?_, fun h ↦ h ▸ klDivBase2_self P⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let Δ : α → ℝ := fun a ↦
    (Q a).toReal - (P a).toReal + (P a).toReal * Real.log ((P a).toReal / (Q a).toReal)
  have hΔ_nonneg : ∀ a : α, 0 ≤ Δ a := fun a ↦ by
    dsimp only [Δ]
    by_cases hpa : P a = 0
    · simp [hpa, ENNReal.toReal_nonneg]
    · have hp : 0 < (P a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top P a)
      have hq : 0 < (Q a).toReal := ENNReal.toReal_pos (hsupp a hpa) (PMF.apply_ne_top Q a)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
      have hrew : Real.log ((Q a).toReal / (P a).toReal) =
          -Real.log ((P a).toReal / (Q a).toReal) := by
        rw [← Real.log_inv, inv_div]
      rw [hrew] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at hmul
      linarith
  have hΔ_sum : ∑ a : α, Δ a = 0 := by
    have hkl_nat : ∑ a : α, (P a).toReal * Real.log ((P a).toReal / (Q a).toReal) = 0 := by
      rw [klDivBase2_eq_sum] at hkl
      have h1 : (∑ a : α, (P a).toReal * Real.logb 2 ((P a).toReal / (Q a).toReal)) *
          Real.log 2 = 0 := by rw [hkl, zero_mul]
      rw [Finset.sum_mul] at h1
      refine h1.symm.trans (Finset.sum_congr rfl fun a _ ↦ ?_) |>.symm
      simp only [Real.logb]; field_simp [hlog2.ne']
    dsimp only [Δ]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Q.sum_toReal_eq_one, P.sum_toReal_eq_one,
      sub_self, zero_add, hkl_nat]
  have hΔ_zero : ∀ a : α, Δ a = 0 := fun a ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hΔ_nonneg b).mp hΔ_sum a (Finset.mem_univ a)
  ext a
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top P a) (PMF.apply_ne_top Q a)).mp ?_
  have hΔa := hΔ_zero a
  dsimp only [Δ] at hΔa
  by_cases hpa : P a = 0
  · simp only [hpa, ENNReal.toReal_zero] at hΔa ⊢
    simp only [sub_zero, zero_mul, add_zero] at hΔa
    exact hΔa.symm
  · have hp : 0 < (P a).toReal := ENNReal.toReal_pos hpa (PMF.apply_ne_top P a)
    have hq : 0 < (Q a).toReal := ENNReal.toReal_pos (hsupp a hpa) (PMF.apply_ne_top Q a)
    by_contra hne
    have hratio_ne : (Q a).toReal / (P a).toReal ≠ 1 := fun hr ↦
      hne ((eq_of_div_eq_one hr).symm)
    have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp) hratio_ne
    have hrew : Real.log ((Q a).toReal / (P a).toReal) =
        -Real.log ((P a).toReal / (Q a).toReal) := by
      rw [← Real.log_inv, inv_div]
    rw [hrew] at hlog
    have hmul := mul_lt_mul_of_pos_left hlog hp
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne'] at hmul
    linarith

/-- Mutual information is symmetric in its two components: $I(Y \land U) = I(U \land Y)$. -/
lemma jointMutualInfoBase2_swap {U Y : Type*} [Fintype U] [Fintype Y] (PUY : PMF (U × Y)) :
    jointMutualInfoBase2 (PUY.map Prod.swap) = jointMutualInfoBase2 PUY := by
  have h1 : (PUY.map Prod.swap).map Prod.fst = PUY.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have h2 : (PUY.map Prod.swap).map Prod.snd = PUY.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hH : jointEntropyBase2 (PUY.map Prod.swap) = jointEntropyBase2 PUY := by
    rw [jointEntropyBase2_def, jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def,
      Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def]
    congr 1
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    refine ((Equiv.prodComm U Y).sum_comp fun p ↦
      Real.negMulLog ((PUY.map Prod.swap) p).toReal).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    rw [PMF.map_apply, tsum_eq_single p]
    · simp
    · intro q hq; simp [show p.swap ≠ q.swap by intro h; exact hq (Prod.swap_injective h).symm]
  rw [jointMutualInfoBase2_def, jointMutualInfoBase2_def, h1, h2, hH]
  ring

private lemma continuous_fintype_sum' {α β : Type*} [TopologicalSpace α] [Fintype β]
    {f : β → α → ℝ} (hf : ∀ b, Continuous (f b)) :
    Continuous (fun x ↦ ∑ b : β, f b x) := by
  classical
  have h : ∀ s : Finset β, Continuous (fun x ↦ ∑ b ∈ s, f b x) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [continuous_const]
    | insert b s hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hf b).add ih
  exact h Finset.univ

private lemma condEntropyBase2_map_xu_eq_sum_g {m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (PUY : PMF (Fin m × Y))
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0) :
    let PUXY := oohamaLiftPMF PUY P hsuppY
    let pY : Y → ℝ := fun y ↦ (P.map Prod.snd y).toReal
    condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) =
      ∑ u : Fin m, ((PUY.map Prod.fst) u).toReal *
        ((∑ x : X, Real.negMulLog (∑ y : Y,
          (if (PUY.map Prod.fst u).toReal = 0 then 0 else
            (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
          (if pY y = 0 then 0 else (P (x, y)).toReal / pY y))) / Real.log 2) := by
  classical
  intro PUXY pY
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hPUXY_uy : PUXY.map (fun w ↦ (w.1, w.2.2)) = PUY := oohamaLiftPMF_uy PUY P hsuppY
  have hPUXY_u : PUXY.map Prod.fst = PUY.map Prod.fst := by
    have h1 : PUXY.map Prod.fst = (PUXY.map (fun w ↦ (w.1, w.2.2))).map Prod.fst := by
      rw [PMF.map_comp]; rfl
    rw [h1, hPUXY_uy]
  have hm_snd : (PUXY.map fun w ↦ (w.2.1, w.1)).map Prod.snd = PUY.map Prod.fst := by
    rw [PMF.map_comp]; exact hPUXY_u
  have h_xu_apply : ∀ (x : X) (u : Fin m),
      ((PUXY.map fun w ↦ (w.2.1, w.1)) (x, u)).toReal =
        (PUY.map Prod.fst u).toReal * ∑ y : Y,
          (if (PUY.map Prod.fst u).toReal = 0 then 0 else
            (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
          (if pY y = 0 then 0 else (P (x, y)).toReal / pY y) := fun x u ↦ by
    rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        dsimp only [PUXY]
        simp_rw [oohamaLiftPMF_apply_toReal]
        by_cases hu0 : (PUY.map Prod.fst u).toReal = 0
        · simp only [hu0, ↓reduceIte, zero_mul, Finset.sum_const_zero]
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          have huy0 : (PUY (u, y)).toReal = 0 := by
            have hle : (PUY (u, y)).toReal ≤ (PUY.map Prod.fst u).toReal := by
              rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
              refine le_trans (by simp) (Finset.single_le_sum
                (f := fun p : Fin m × Y ↦ if p.1 = u then (PUY p).toReal else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (u, y)))
                |>.trans_eq (by rw [Fintype.sum_prod_type])
            linarith [ENNReal.toReal_nonneg (a := PUY (u, y))]
          split_ifs <;> simp [huy0]
        · simp only [hu0, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy0 : pY y = 0
          · have hy0' : (P.map Prod.snd y).toReal = 0 := hy0
            have huy0 : (PUY (u, y)).toReal = 0 := by
              by_contra hne
              have huy_ne : PUY (u, y) ≠ 0 := fun h ↦ hne (by simp [h])
              have hy_ne : (PUY.map Prod.snd) y ≠ 0 := by
                rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
                exact ⟨(u, y), by simp [huy_ne]⟩
              exact hsuppY y hy_ne ((ENNReal.toReal_eq_zero_iff _).mp hy0' |>.resolve_right
                (PMF.apply_ne_top _ _))
            simp [hy0, huy0]
          · have hy0' : (P.map Prod.snd y).toReal ≠ 0 := hy0
            simp only [hy0, hy0', ↓reduceIte]
            dsimp only [pY]
            field_simp [hu0, hy0']
      · intro x' _ hx'; simp [hx']
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro u' _ hu'; simp [hu']
    · intro h; exact absurd (Finset.mem_univ u) h
  have hnegMul : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      Real.negMulLog (a * b) = a * Real.negMulLog b + Real.negMulLog a * b := fun a b ha hb ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · simp only [Real.negMulLog]
        rw [Real.log_mul ha_pos.ne' hb_pos.ne']
        ring
  have h_sum_xu : pmfShannonEntropyReal (PUXY.map fun w ↦ (w.2.1, w.1)) =
      pmfShannonEntropyReal (PUY.map Prod.fst) +
        ∑ u : Fin m, (PUY.map Prod.fst u).toReal *
          ∑ x : X, Real.negMulLog (∑ y : Y,
            (if (PUY.map Prod.fst u).toReal = 0 then 0 else
              (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
            (if pY y = 0 then 0 else (P (x, y)).toReal / pY y)) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [h_xu_apply]
    have h_inner : ∀ u : Fin m,
        (∑ x : X, Real.negMulLog ((PUY.map Prod.fst u).toReal * ∑ y : Y,
          (if (PUY.map Prod.fst u).toReal = 0 then 0 else
            (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
          (if pY y = 0 then 0 else (P (x, y)).toReal / pY y))) =
        Real.negMulLog ((PUY.map Prod.fst u).toReal) +
          (PUY.map Prod.fst u).toReal * ∑ x : X, Real.negMulLog (∑ y : Y,
            (if (PUY.map Prod.fst u).toReal = 0 then 0 else
              (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
            (if pY y = 0 then 0 else (P (x, y)).toReal / pY y)) := fun u ↦ by
      by_cases hu0 : (PUY.map Prod.fst u).toReal = 0
      · rw [hu0]
        simp
      · have hq_sum1 : ∑ x : X, ∑ y : Y,
            ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
            (if pY y = 0 then 0 else (P (x, y)).toReal / pY y) = 1 := by
          rw [Finset.sum_comm]
          have hterm_y : ∀ y : Y, ∑ x : X,
              ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
              (if pY y = 0 then 0 else (P (x, y)).toReal / pY y) =
              (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal := fun y ↦ by
            rw [← Finset.mul_sum]
            by_cases hy0 : pY y = 0
            · have huy0 : (PUY (u, y)).toReal = 0 := by
                by_contra hne
                have huy_ne : PUY (u, y) ≠ 0 := fun h ↦ hne (by simp [h])
                have hy_ne : (PUY.map Prod.snd) y ≠ 0 := by
                  rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
                  exact ⟨(u, y), by simp [huy_ne]⟩
                have hpy_ne := hsuppY y hy_ne
                exact hpy_ne ((ENNReal.toReal_eq_zero_iff _).mp hy0 |>.resolve_right
                  (PMF.apply_ne_top _ _))
              simp [huy0]
            · simp only [hy0, ↓reduceIte, ← Finset.sum_div]
              have hx_sum : ∑ x : X, (P (x, y)).toReal = pY y := by
                dsimp only [pY]
                rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [Finset.sum_eq_single y]
                · simp
                · intro y' _ hy'; simp [hy']
                · intro h; exact absurd (Finset.mem_univ y) h
              rw [hx_sum, div_self hy0, mul_one]
          simp_rw [hterm_y, ← Finset.sum_div]
          have hu_sum : ∑ y : Y, (PUY (u, y)).toReal = (PUY.map Prod.fst u).toReal := by
            rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
            · simp
            · intro u' _ hu'; simp [hu']
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [hu_sum, div_self hu0]
        simp only [hu0, ↓reduceIte]
        have hstep : ∑ x : X, Real.negMulLog ((PUY.map Prod.fst u).toReal * ∑ y : Y,
            ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
            (if pY y = 0 then 0 else (P (x, y)).toReal / pY y)) =
            ∑ x : X, ((PUY.map Prod.fst u).toReal * Real.negMulLog (∑ y : Y,
              ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
              (if pY y = 0 then 0 else (P (x, y)).toReal / pY y)) +
              Real.negMulLog (PUY.map Prod.fst u).toReal * ∑ y : Y,
              ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) *
              (if pY y = 0 then 0 else (P (x, y)).toReal / pY y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ hnegMul _ _ ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun y _ ↦ mul_nonneg (by positivity) (by split_ifs <;> positivity))
        rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq_sum1, mul_one,
          add_comm]
    simp_rw [h_inner, Finset.sum_add_distrib, pmfShannonEntropyReal_def]
  rw [condEntropyBase2_def, hm_snd, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, h_sum_xu,
    add_div, add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma condEntropyBase2_map_yu_eq_sum_g {m : ℕ} {Y : Type*} [Fintype Y]
    (PUY : PMF (Fin m × Y)) :
    condEntropyBase2 (PUY.map Prod.swap) =
      ∑ u : Fin m, (PUY.map Prod.fst u).toReal *
        ((∑ y : Y, Real.negMulLog (if (PUY.map Prod.fst u).toReal = 0 then 0 else
          (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal)) / Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_snd : (PUY.map Prod.swap).map Prod.snd = PUY.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  have hswap_ent : pmfShannonEntropyReal (PUY.map Prod.swap) = pmfShannonEntropyReal PUY := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    refine ((Equiv.prodComm (Fin m) Y).sum_comp fun p ↦
      Real.negMulLog ((PUY.map Prod.swap) p).toReal).symm.trans ?_
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 2
    rw [PMF.map_apply, tsum_eq_single p]
    · simp
    · intro q hq; simp [show p.swap ≠ q.swap by intro h; exact hq (Prod.swap_injective h).symm]
  have hnegMul : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      Real.negMulLog (a * b) = a * Real.negMulLog b + Real.negMulLog a * b := fun a b ha hb ↦ by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp
      · simp only [Real.negMulLog]
        rw [Real.log_mul ha_pos.ne' hb_pos.ne']
        ring
  have h_sum_uy : pmfShannonEntropyReal PUY =
      pmfShannonEntropyReal (PUY.map Prod.fst) +
        ∑ u : Fin m, (PUY.map Prod.fst u).toReal *
          ∑ y : Y, Real.negMulLog (if (PUY.map Prod.fst u).toReal = 0 then 0 else
            (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
    have h_inner : ∀ u : Fin m,
        (∑ y : Y, Real.negMulLog (PUY (u, y)).toReal) =
        Real.negMulLog (PUY.map Prod.fst u).toReal +
          (PUY.map Prod.fst u).toReal * ∑ y : Y, Real.negMulLog
            (if (PUY.map Prod.fst u).toReal = 0 then 0 else
              (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) := fun u ↦ by
      by_cases hu0 : (PUY.map Prod.fst u).toReal = 0
      · have huy0 : ∀ y : Y, (PUY (u, y)).toReal = 0 := fun y ↦ by
          have hle : (PUY (u, y)).toReal ≤ (PUY.map Prod.fst u).toReal := by
            rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
            refine le_trans (by simp) (Finset.single_le_sum
              (f := fun p : Fin m × Y ↦ if p.1 = u then (PUY p).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (u, y)))
              |>.trans_eq (by rw [Fintype.sum_prod_type])
          linarith [ENNReal.toReal_nonneg (a := PUY (u, y))]
        rw [hu0]
        simp [huy0]
      · have hu_sum : ∑ y : Y, (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal = 1 := by
          rw [← Finset.sum_div]
          have h1 : ∑ y : Y, (PUY (u, y)).toReal = (PUY.map Prod.fst u).toReal := by
            rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
            · simp
            · intro u' _ hu'; simp [hu']
            · intro h; exact absurd (Finset.mem_univ u) h
          rw [h1, div_self hu0]
        simp only [hu0, ↓reduceIte]
        have hstep : ∑ y : Y, Real.negMulLog (PUY (u, y)).toReal =
            ∑ y : Y, ((PUY.map Prod.fst u).toReal *
                Real.negMulLog ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) +
              Real.negMulLog (PUY.map Prod.fst u).toReal *
                ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal)) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have heq : (PUY (u, y)).toReal =
              (PUY.map Prod.fst u).toReal * ((PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) :=
            (mul_div_cancel₀ _ hu0).symm
          conv_lhs => rw [heq]
          exact hnegMul _ _ ENNReal.toReal_nonneg (by positivity)
        rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu_sum, mul_one,
          add_comm]
    simp_rw [h_inner, Finset.sum_add_distrib, pmfShannonEntropyReal_def]
  rw [condEntropyBase2_def, hm_snd, jointEntropyBase2_def, jointEntropyBase2_def,
    pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, hswap_ent, h_sum_uy,
    add_div, add_sub_cancel_left, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma exists_singleLetter_limit_of_isWAKAchievable {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {P : PMF (X × Y)} {R₁ R₂ : ℝ} (hach : IsWAKAchievable P R₁ R₂) :
    ∃ (Q₀ : PMF (Fin (Fintype.card X * Fintype.card Y + 2) × X × Y)),
      Q₀.map Prod.snd = P ∧
      IsMarkovChainUXY Q₀ ∧
      condEntropyBase2 (Q₀.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
      jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) ≤ R₂ := by
  classical
  obtain ⟨M₁, M₂, C, hM_pos, hbdd₁, hbdd₂, hlim₁, hlim₂, herr⟩ := hach
  have hnonneg₁ : ∀ n : ℕ, 0 ≤ Real.logb 2 (M₁ n) / (n + 1 : ℝ) := fun n ↦
    div_nonneg (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (hM_pos n).1)) (by positivity)
  have hnonneg₂ : ∀ n : ℕ, 0 ≤ Real.logb 2 (M₂ n) / (n + 1 : ℝ) := fun n ↦
    div_nonneg (Real.logb_nonneg one_lt_two (Nat.one_le_cast.mpr (hM_pos n).2)) (by positivity)
  have hR₁ : 0 ≤ R₁ := (Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Eventually.of_forall hnonneg₁)) hbdd₁).trans hlim₁
  have hR₂ : 0 ≤ R₂ := (Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently (Eventually.of_forall hnonneg₂)) hbdd₂).trans hlim₂
  let m := Fintype.card X * Fintype.card Y + 2
  have hm_pos : 0 < m := by omega
  obtain ⟨xy₀, hxy₀⟩ := P.support_nonempty
  have : Nonempty X := ⟨xy₀.1⟩
  have : Nonempty Y := ⟨xy₀.2⟩
  have hε_seq : ∀ k : ℕ, ∃ n_k : ℕ, k ≤ n_k ∧
      Real.logb 2 (M₁ n_k) / ((n_k + 1 : ℕ) : ℝ) < R₁ + 1 / ((k + 1 : ℕ) : ℝ) ∧
      Real.logb 2 (M₂ n_k) / ((n_k + 1 : ℕ) : ℝ) < R₂ + 1 / ((k + 1 : ℕ) : ℝ) ∧
      1 / 2 < wakCorrectProb P (C n_k) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
    have h1 := Filter.eventually_lt_add_pos_of_limsup_le hbdd₁ hlim₁ hε
    have h2 := Filter.eventually_lt_add_pos_of_limsup_le hbdd₂ hlim₂ hε
    have h3 : ∀ᶠ n in atTop, (1 / 2 : ℝ) < wakCorrectProb P (C n) := by
      filter_upwards [herr (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
      change wakErrorProb P (C n) < 1 / 2 at hn
      rw [wakErrorProb_def] at hn
      linarith
    obtain ⟨n, hn_ge, h1n, h2n, h3n⟩ :=
      ((eventually_ge_atTop k).and (h1.and (h2.and h3))).exists
    have h1n' : Real.logb 2 (M₁ n) / ((n + 1 : ℕ) : ℝ) < R₁ + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact h1n
    have h2n' : Real.logb 2 (M₂ n) / ((n + 1 : ℕ) : ℝ) < R₂ + 1 / ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]; exact h2n
    exact ⟨n, hn_ge, h1n', h2n', h3n⟩
  have hQ_seq : ∀ k : ℕ, ∃ Qk : PMF (Fin m × X × Y),
      (∀ (x : X) (y : Y), (Qk.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (Qk.map fun w ↦ (w.2.1, w.1)) ≤ R₁ + 1 / ((k + 1 : ℕ) : ℝ) ∧
      wakStrongConverseObj Qk P (R₂ + 1 / ((k + 1 : ℕ) : ℝ)) < 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k
    obtain ⟨n_k, hk_le, hrate1, hrate2, hpc_gt⟩ := hε_seq k
    let ε := (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
    have hn_pos : (0 : ℝ) < ((n_k + 1 : ℕ) : ℝ) := by positivity
    have hM₁_rate : (M₁ n_k : ℝ) ≤ (2 : ℝ) ^ (((n_k + 1 : ℕ) : ℝ) * (R₁ + ε)) := by
      have hlog : Real.logb 2 (M₁ n_k) ≤ ((n_k + 1 : ℕ) : ℝ) * (R₁ + ε) := by
        rw [div_lt_iff₀ hn_pos] at hrate1
        linarith
      calc (M₁ n_k : ℝ) = (2 : ℝ) ^ Real.logb 2 (M₁ n_k) :=
          (Real.rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr (hM_pos n_k).1)).symm
        _ ≤ (2 : ℝ) ^ (((n_k + 1 : ℕ) : ℝ) * (R₁ + ε)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hlog
    have hM₂_rate : (M₂ n_k : ℝ) ≤ (2 : ℝ) ^ (((n_k + 1 : ℕ) : ℝ) * (R₂ + ε)) := by
      have hlog : Real.logb 2 (M₂ n_k) ≤ ((n_k + 1 : ℕ) : ℝ) * (R₂ + ε) := by
        rw [div_lt_iff₀ hn_pos] at hrate2
        linarith
      calc (M₂ n_k : ℝ) = (2 : ℝ) ^ Real.logb 2 (M₂ n_k) :=
          (Real.rpow_logb zero_lt_two one_lt_two.ne' (Nat.cast_pos.mpr (hM_pos n_k).2)).symm
        _ ≤ (2 : ℝ) ^ (((n_k + 1 : ℕ) : ℝ) * (R₂ + ε)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two hlog
    have hbound := wakCorrectProb_le_exp_neg_mul_wakStrongConverseExp
      (Nat.succ_pos n_k) (hM_pos n_k).1 (hM_pos n_k).2 (by positivity) (by positivity)
      hM₁_rate hM₂_rate P (C n_k)
    have hlt_exp : (1 / 2 : ℝ) < (2 : ℝ) ^ (-((n_k + 1 : ℕ) : ℝ) *
        wakStrongConverseExp (R₁ + ε) (R₂ + ε) P) := by
      linarith [hpc_gt, hbound]
    have hlog_lt : (-1 : ℝ) < -((n_k + 1 : ℕ) : ℝ) * wakStrongConverseExp (R₁ + ε) (R₂ + ε) P := by
      have h1 : Real.logb 2 (1 / 2 : ℝ) < Real.logb 2
          ((2 : ℝ) ^ (-((n_k + 1 : ℕ) : ℝ) * wakStrongConverseExp (R₁ + ε) (R₂ + ε) P)) :=
        (Real.logb_lt_logb_iff one_lt_two (by positivity) (Real.rpow_pos_of_pos zero_lt_two _)).mpr
          hlt_exp
      rwa [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two,
        Real.logb_rpow zero_lt_two one_lt_two.ne'] at h1
    have hF_lt : wakStrongConverseExp (R₁ + ε) (R₂ + ε) P < ε := by
      have h1 : ((n_k + 1 : ℕ) : ℝ) * wakStrongConverseExp (R₁ + ε) (R₂ + ε) P < 1 := by linarith
      have h2 : wakStrongConverseExp (R₁ + ε) (R₂ + ε) P < 1 / ((n_k + 1 : ℕ) : ℝ) := by
        rwa [lt_div_iff₀ hn_pos, mul_comm]
      have hle : (1 : ℝ) / ((n_k + 1 : ℕ) : ℝ) ≤ ε :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk_le)
      exact h2.trans_le hle
    rw [wakStrongConverseExp_def] at hF_lt
    have hne : {v : ℝ | ∃ (PUXY : PMF (Fin m × X × Y)),
        (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ + ε ∧
        v = wakStrongConverseObj PUXY P (R₂ + ε)}.Nonempty := by
      let P_det : PMF (Fin m × X × Y) := PMF.pure (⟨0, hm_pos⟩, xy₀)
      have hPsnd : P_det.map Prod.snd = PMF.pure xy₀ := by dsimp only [P_det]; rw [PMF.pure_map]
      refine ⟨_, P_det, ?_, ?_, rfl⟩
      · intro x y hxy
        rw [hPsnd, PMF.pure_apply] at hxy
        split_ifs at hxy with hp
        · rw [hp]; exact hxy₀
        · exact absurd rfl hxy
      · have h0 : condEntropyBase2 (P_det.map fun w ↦ (w.2.1, w.1)) ≤ 0 := by
          have hle := condEntropyBase2_le_fst (P_det.map fun w ↦ (w.2.1, w.1))
          have hfst0 : jointEntropyBase2 ((P_det.map fun w ↦ (w.2.1, w.1)).map Prod.fst) = 0 := by
            have hpure : ((P_det.map fun w ↦ (w.2.1, w.1)).map Prod.fst) = PMF.pure xy₀.1 := by
              dsimp only [P_det]; rw [PMF.map_comp, PMF.pure_map]; rfl
            rw [hpure]; exact jointEntropyBase2_pure xy₀.1
          linarith
        exact h0.trans (by positivity)
    obtain ⟨v, ⟨Qk, hQk_supp, hQk_H, rfl⟩, hv_lt⟩ := exists_lt_of_csInf_lt hne hF_lt
    exact ⟨Qk, hQk_supp, hQk_H, hv_lt⟩
  let Q : ℕ → PMF (Fin m × X × Y) := fun k ↦ Classical.choose (hQ_seq k)
  have hQ_supp : ∀ k (x : X) (y : Y), ((Q k).map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 :=
    fun k ↦ (Classical.choose_spec (hQ_seq k)).1
  have hQ_H : ∀ k, condEntropyBase2 ((Q k).map fun w ↦ (w.2.1, w.1)) ≤
      R₁ + 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ (Classical.choose_spec (hQ_seq k)).2.1
  have hQ_obj : ∀ k, wakStrongConverseObj (Q k) P (R₂ + 1 / ((k + 1 : ℕ) : ℝ)) <
      1 / ((k + 1 : ℕ) : ℝ) := fun k ↦ (Classical.choose_spec (hQ_seq k)).2.2
  let K : Set ((Fin m × X × Y) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hK_cpct : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let v : ℕ → ((Fin m × X × Y) → ℝ) := fun k z ↦ (Q k z).toReal
  have hv_mem : ∀ k, v k ∈ K := fun k z _ ↦
    ⟨ENNReal.toReal_nonneg, (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ z)).trans_eq (Q k).sum_toReal_eq_one⟩
  obtain ⟨q₀, hq₀_mem, φ, hφ_mono, hφ_lim⟩ := hK_cpct.tendsto_subseq hv_mem
  have hq₀_sum : ∑ z : Fin m × X × Y, q₀ z = 1 := by
    have hpt : ∀ z : Fin m × X × Y, Tendsto (fun k ↦ v (φ k) z) atTop (nhds (q₀ z)) := fun z ↦
      (continuous_apply z).continuousAt.tendsto.comp hφ_lim
    have hsum_lim : Tendsto (fun k ↦ ∑ z : Fin m × X × Y, v (φ k) z) atTop
        (nhds (∑ z : Fin m × X × Y, q₀ z)) := by
      classical
      have h : ∀ s : Finset (Fin m × X × Y), Tendsto (fun k ↦ ∑ z ∈ s, v (φ k) z) atTop
          (nhds (∑ z ∈ s, q₀ z)) := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          exact (hpt a).add ih
      exact h Finset.univ
    have hconst : (fun k ↦ ∑ z : Fin m × X × Y, v (φ k) z) = fun _ ↦ 1 :=
      funext fun k ↦ (Q (φ k)).sum_toReal_eq_one
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds
  let Q₀ : PMF (Fin m × X × Y) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (q₀ z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ (hq₀_mem z (Set.mem_univ z)).1, hq₀_sum,
      ENNReal.ofReal_one])
  have hQ₀_toReal : ∀ z, (Q₀ z).toReal = q₀ z := fun z ↦ by
    dsimp only [Q₀]
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hq₀_mem z (Set.mem_univ z)).1]
  have hpt : ∀ z : Fin m × X × Y,
      Tendsto (fun k ↦ (Q (φ k) z).toReal) atTop (nhds (Q₀ z).toReal) := fun z ↦ by
    rw [hQ₀_toReal]
    exact (continuous_apply z).continuousAt.tendsto.comp hφ_lim
  have hQ₀_supp : ∀ (x : X) (y : Y), (Q₀.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0 := by
    intro x y hne
    by_contra hp0
    have hqk0 : ∀ k u, (Q (φ k) (u, x, y)).toReal = 0 := fun k u ↦ by
      by_contra hnz
      have hne_u : Q (φ k) (u, x, y) ≠ 0 := fun h ↦ hnz (by simp [h])
      have hsnd : ((Q (φ k)).map Prod.snd) (x, y) ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨(u, x, y), by simp [hne_u]⟩
      exact (hQ_supp (φ k) x y hsnd) hp0
    have hq₀0 : ∀ u, (Q₀ (u, x, y)).toReal = 0 := fun u ↦ by
      have ht := hpt (u, x, y)
      simp_rw [hqk0 _ u] at ht
      exact tendsto_nhds_unique ht tendsto_const_nhds
    apply hne
    rw [PMF.map_apply, tsum_eq_zero_iff]
    rintro ⟨u, x', y'⟩
    by_cases hxy : (x', y') = (x, y)
    · have h0 : Q₀ (u, x', y') = 0 := by
        have ht0 := hq₀0 u
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
        exact (ENNReal.toReal_eq_zero_iff _).mp ht0 |>.resolve_right (PMF.apply_ne_top _ _)
      simp [h0]
    · simp [Ne.symm hxy]
  have hobj_lim := tendsto_wakStrongConverseObj_of_pointwise (fun k ↦ Q (φ k)) Q₀ P R₂
    (fun k ↦ hQ_supp (φ k)) hQ₀_supp hpt
  have hobj_bound : ∀ k, wakStrongConverseObj (Q (φ k)) P R₂ ≤ 2 / ((φ k + 1 : ℕ) : ℝ) := by
    intro k
    have hk := hQ_obj (φ k)
    have hdiff : max (jointMutualInfoBase2 ((Q (φ k)).map fun w ↦ (w.1, w.2.2)) - R₂) 0 ≤
        max (jointMutualInfoBase2 ((Q (φ k)).map fun w ↦ (w.1, w.2.2)) -
          (R₂ + 1 / ((φ k + 1 : ℕ) : ℝ))) 0 + 1 / ((φ k + 1 : ℕ) : ℝ) := by
      refine max_le ?_ ?_
      · have hml := le_max_left
          (jointMutualInfoBase2 ((Q (φ k)).map fun w ↦ (w.1, w.2.2)) -
            (R₂ + 1 / ((φ k + 1 : ℕ) : ℝ))) 0
        linarith
      · have hmr := le_max_right
          (jointMutualInfoBase2 ((Q (φ k)).map fun w ↦ (w.1, w.2.2)) -
            (R₂ + 1 / ((φ k + 1 : ℕ) : ℝ))) 0
        have hpos : (0 : ℝ) ≤ 1 / ((φ k + 1 : ℕ) : ℝ) := by positivity
        linarith
    rw [wakStrongConverseObj_def] at hk ⊢
    have htwo : (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ) + 1 / ((φ k + 1 : ℕ) : ℝ) =
        2 / ((φ k + 1 : ℕ) : ℝ) := by ring
    linarith
  have hzero_rhs : Tendsto (fun k ↦ (2 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).comp
      hφ_mono.tendsto_atTop
  have hobj_le0 : wakStrongConverseObj Q₀ P R₂ ≤ 0 :=
    le_of_tendsto_of_tendsto hobj_lim hzero_rhs (Eventually.of_forall hobj_bound)
  have hobj_eq0 : wakStrongConverseObj Q₀ P R₂ = 0 :=
    le_antisymm hobj_le0 (wakStrongConverseObj_nonneg Q₀ P R₂ hQ₀_supp)
  rw [wakStrongConverseObj_def, klDiv_joint_condMarg_eq_add_condMutualInfo Q₀ P hQ₀_supp]
    at hobj_eq0
  have hkl_nn := klDivBase2_nonneg (Q₀.map Prod.snd) P fun z hz ↦ hQ₀_supp z.1 z.2 hz
  have hcmi_nn := condMutualInfoBase2_nonneg Q₀
  have hmax_nn : 0 ≤ max (jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) - R₂) 0 :=
    le_max_right _ _
  have hkl0 : klDivBase2 (Q₀.map Prod.snd) P = 0 := by linarith
  have hcmi0 : condMutualInfoBase2 Q₀ = 0 := by linarith
  have hmax0 : max (jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) - R₂) 0 = 0 := by linarith
  have hQ₀_xy : Q₀.map Prod.snd = P :=
    (klDivBase2_eq_zero_iff_eq fun z hz ↦ hQ₀_supp z.1 z.2 hz).mp hkl0
  have hQ₀_mc : IsMarkovChainUXY Q₀ := (condMutualInfoBase2_eq_zero_iff Q₀).mp hcmi0
  have hQ₀_mi : jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) ≤ R₂ := by
    have := le_max_left (jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) - R₂) 0
    linarith
  have hQ₀_H : condEntropyBase2 (Q₀.map fun w ↦ (w.2.1, w.1)) ≤ R₁ := by
    let πxu : Fin m × X × Y → X × Fin m := fun w ↦ (w.2.1, w.1)
    have heq : ∀ M : PMF (Fin m × X × Y),
        condEntropyBase2 (M.map fun w ↦ (w.2.1, w.1)) =
          (pmfShannonEntropyReal (M.map πxu) -
            pmfShannonEntropyReal (M.map Prod.fst)) / Real.log 2 := fun M ↦ by
      have hm : (M.map fun w ↦ (w.2.1, w.1)).map Prod.snd = M.map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
        pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, hm, sub_div]
    have hH_lim : Tendsto (fun k ↦ condEntropyBase2 ((Q (φ k)).map fun w ↦ (w.2.1, w.1)))
        atTop (nhds (condEntropyBase2 (Q₀.map fun w ↦ (w.2.1, w.1)))) := by
      simp_rw [heq]
      have h1 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q (φ k)).map πxu)
        (Q₀.map πxu) (tendsto_map_pointwise (fun k ↦ Q (φ k)) Q₀ πxu hpt)
      have h2 := tendsto_pmfShannonEntropyReal_of_pointwise (fun k ↦ (Q (φ k)).map Prod.fst)
        (Q₀.map Prod.fst) (tendsto_map_pointwise (fun k ↦ Q (φ k)) Q₀ Prod.fst hpt)
      exact (h1.sub h2).div_const (Real.log 2)
    have hR₁_lim : Tendsto (fun k ↦ R₁ + 1 / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds R₁) := by
      have hinv : Tendsto (fun k ↦ (1 : ℝ) / ((φ k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).comp
          hφ_mono.tendsto_atTop
      simpa only [add_zero] using (tendsto_const_nhds (x := R₁)).add hinv
    exact le_of_tendsto_of_tendsto hH_lim hR₁_lim (Eventually.of_forall fun k ↦ hQ_H (φ k))
  exact ⟨Q₀, hQ₀_xy, hQ₀_mc, hQ₀_H, hQ₀_mi⟩

/-- Any rate pair `(R₁, R₂)` witnessed by a finite auxiliary alphabet `Fin m` satisfying the
WAK Markov-chain and rate inequalities lies in the cardinality-bounded single-letter region
`wakSingleLetterRegion P`. -/
lemma mem_wakSingleLetterRegion_of_fin {X Y : Type*} [Fintype X] [Fintype Y]
    {P : PMF (X × Y)} {R₁ R₂ : ℝ} {m : ℕ} (Q₀ : PMF (Fin m × X × Y))
    (hQ₀_xy : Q₀.map Prod.snd = P) (hQ₀_mc : IsMarkovChainUXY Q₀)
    (hQ₀_H : condEntropyBase2 (Q₀.map fun w ↦ (w.2.1, w.1)) ≤ R₁)
    (hQ₀_mi : jointMutualInfoBase2 (Q₀.map fun w ↦ (w.1, w.2.2)) ≤ R₂) :
    (R₁, R₂) ∈ wakSingleLetterRegion P := by
  classical
  obtain ⟨xy₀, _⟩ := P.support_nonempty
  have : Nonempty Y := ⟨xy₀.2⟩
  have hcardY : 1 ≤ Fintype.card Y := Fintype.card_pos
  have hd : 1 ≤ (Fintype.card Y - 1) + 2 := by omega
  let QUY := Q₀.map fun w ↦ (w.1, w.2.2)
  have hQUY_y : QUY.map Prod.snd = P.map Prod.snd := by
    dsimp only [QUY]; rw [PMF.map_comp, ← hQ₀_xy, PMF.map_comp]; rfl
  have hsuppY : ∀ y : Y, (QUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0 := by
    intro y hy; rwa [hQUY_y] at hy
  have hQ₀_lift : oohamaLiftPMF QUY P hsuppY = Q₀ := by
    ext ⟨u, x, y⟩
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    rw [oohamaLiftPMF_apply_toReal]
    have hmc := hQ₀_mc u x y
    have hxy : Q₀.map Prod.snd = P := hQ₀_xy
    have hy : Q₀.map (fun z ↦ z.2.2) = P.map Prod.snd := by
      rw [← hxy, PMF.map_comp]; rfl
    have huy : Q₀.map (fun z ↦ (z.1, z.2.2)) = QUY := rfl
    rw [hxy, hy, huy] at hmc
    by_cases hy0 : (P.map Prod.snd y).toReal = 0
    · simp only [hy0, ↓reduceIte]
      have hq0 : (Q₀ (u, x, y)).toReal = 0 := by
        have hle : (Q₀ (u, x, y)).toReal ≤ ((Q₀.map fun z ↦ z.2.2) y).toReal := by
          rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
          refine le_trans (by simp) (Finset.single_le_sum
            (f := fun z ↦ if z.2.2 = y then (Q₀ z).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (u, x, y)))
            |>.trans_eq (by rw [Fintype.sum_prod_type])
        rw [hy] at hle
        linarith [ENNReal.toReal_nonneg (a := Q₀ (u, x, y))]
      exact hq0.symm
    · simp only [hy0, ↓reduceIte]
      exact (div_eq_iff hy0).mpr (by linarith [hmc])
  let pY : Y → ℝ := fun y ↦ (P.map Prod.snd y).toReal
  let g : Fin 2 → (Y → ℝ) → ℝ := fun j q ↦
    if j = 0 then
      (∑ x : X, Real.negMulLog (∑ y : Y,
        q y * (if pY y = 0 then 0 else (P (x, y)).toReal / pY y))) / Real.log 2
    else
      (∑ y : Y, Real.negMulLog (q y)) / Real.log 2
  have hg_cont : ∀ j : Fin 2, Continuous (g j) := fun j ↦ by
    dsimp only [g]
    split_ifs
    · refine Continuous.div_const (continuous_fintype_sum' fun x ↦ ?_) _
      exact Real.continuous_negMulLog.comp
        (continuous_fintype_sum' fun y ↦ (continuous_apply y).mul continuous_const)
    · refine Continuous.div_const (continuous_fintype_sum' fun y ↦ ?_) _
      exact Real.continuous_negMulLog.comp (continuous_apply y)
  obtain ⟨PUY_raw, hPUY_snd, hg_eq⟩ :=
    PaperLib.InformationTheory.exists_joint_pmf_support_representation QUY 2 hd g hg_cont
  have hcard_eq : (Fintype.card Y - 1) + 2 = Fintype.card Y + 1 := by omega
  let eCard : Fin ((Fintype.card Y - 1) + 2) ≃ Fin (Fintype.card Y + 1) := finCongr hcard_eq
  let PUY : PMF (Fin (Fintype.card Y + 1) × Y) := PUY_raw.map fun p ↦ (eCard p.1, p.2)
  have hPUY_y : PUY.map Prod.snd = P.map Prod.snd := by
    have hcomp : PUY.map Prod.snd = PUY_raw.map Prod.snd := by
      dsimp only [PUY]; rw [PMF.map_comp]; rfl
    rw [hcomp, hPUY_snd, hQUY_y]
  have hsuppY' : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0 := by
    intro y hy; rwa [hPUY_y] at hy
  let PUXY := oohamaLiftPMF PUY P hsuppY'
  have hPUXY_uy : PUXY.map (fun w ↦ (w.1, w.2.2)) = PUY := oohamaLiftPMF_uy PUY P hsuppY'
  have hPUXY_y : PUXY.map (fun w ↦ w.2.2) = P.map Prod.snd := by
    have h1 : PUXY.map (fun w ↦ w.2.2) = (PUXY.map (fun w ↦ (w.1, w.2.2))).map Prod.snd := by
      rw [PMF.map_comp]; rfl
    rw [h1, hPUXY_uy, hPUY_y]
  have hPUXY_xy : PUXY.map Prod.snd = P := by
    ext ⟨x, y⟩
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    dsimp only [PUXY]
    simp_rw [oohamaLiftPMF_apply_toReal]
    have h_inner : ∀ u : Fin (Fintype.card Y + 1),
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
      have hy_pmf : (P.map Prod.snd) y = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp hy0 |>.resolve_right (PMF.apply_ne_top _ _)
      have hp0 : (P (x, y)).toReal = 0 := by
        by_contra hne
        have hp_ne : P (x, y) ≠ 0 := fun h ↦ hne (by simp [h])
        have hpos : (P.map Prod.snd) y ≠ 0 := by
          rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
          exact ⟨(x, y), by simp [hp_ne]⟩
        exact hpos hy_pmf
      exact hp0.symm
    · simp only [hy0, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul]
      have hu_sum : (∑ u : Fin (Fintype.card Y + 1), (PUY (u, y)).toReal) =
          ((PUY.map Prod.snd) y).toReal := by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ y) h
      rw [hu_sum, hPUY_y, mul_div_cancel_left₀ _ hy0]
  have hPUXY_mc : IsMarkovChainUXY PUXY := fun u x y ↦ by
    rw [hPUXY_uy, hPUXY_y, hPUXY_xy]
    dsimp only [PUXY]
    rw [oohamaLiftPMF_apply_toReal]
    by_cases hy0 : (P.map Prod.snd y).toReal = 0
    · simp only [hy0, ↓reduceIte, mul_zero]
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
      field_simp [hy0]
  have hPUY_fst : ∀ j : Fin ((Fintype.card Y - 1) + 2),
      (PUY.map Prod.fst (eCard j)).toReal = (PUY_raw.map Prod.fst j).toReal := fun j ↦ by
    have hcomp : PUY.map Prod.fst = (PUY_raw.map Prod.fst).map eCard := by
      dsimp only [PUY]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hcomp, PMF.map_apply, tsum_eq_single j]
    · simp
    · intro j' hj'; simp [eCard.injective.ne hj'.symm]
  have hPUY_apply : ∀ (j : Fin ((Fintype.card Y - 1) + 2)) (y : Y),
      (PUY (eCard j, y)).toReal = (PUY_raw (j, y)).toReal := fun j y ↦ by
    dsimp only [PUY]; rw [PMF.map_apply, tsum_eq_single (j, y)]
    · simp
    · intro ⟨j', y'⟩ hne
      simp only [Prod.mk.injEq, ite_eq_right_iff, and_imp]
      intro hj hy
      exact absurd (Prod.ext (eCard.injective hj).symm hy.symm) hne
  have hPUXY_H : condEntropyBase2 (PUXY.map fun z ↦ (z.2.1, z.1)) ≤ R₁ := by
    have h1 := condEntropyBase2_map_xu_eq_sum_g P PUY hsuppY'
    have h2 := condEntropyBase2_map_xu_eq_sum_g P QUY hsuppY
    dsimp only at h1 h2
    rw [hQ₀_lift] at h2
    have hsum_eq :
        condEntropyBase2 (PUXY.map fun z ↦ (z.2.1, z.1)) =
          condEntropyBase2 (Q₀.map fun z ↦ (z.2.1, z.1)) := by
      rw [h1, h2]
      conv_lhs => rw [← Equiv.sum_comp eCard]
      have h0 := hg_eq 0
      dsimp only [g] at h0
      simp only [↓reduceIte] at h0
      dsimp only [pY] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [hPUY_fst j, hPUY_apply j]
    exact hsum_eq.trans_le hQ₀_H
  have hPUXY_mi : jointMutualInfoBase2 (PUXY.map fun z ↦ (z.2.2, z.1)) ≤ R₂ := by
    have hmap1 : (PUXY.map fun z ↦ (z.2.2, z.1)) = PUY.map Prod.swap := by
      rw [← hPUXY_uy, PMF.map_comp]; rfl
    have hmap2 : (Q₀.map fun z ↦ (z.1, z.2.2)) = QUY := rfl
    have hHY_eq : jointEntropyBase2 (PUY.map Prod.snd) = jointEntropyBase2 (QUY.map Prod.snd) := by
      rw [hPUY_y, hQUY_y]
    have hcond_eq :
        condEntropyBase2 (PUY.map Prod.swap) = condEntropyBase2 (QUY.map Prod.swap) := by
      rw [condEntropyBase2_map_yu_eq_sum_g PUY, condEntropyBase2_map_yu_eq_sum_g QUY]
      conv_lhs => rw [← Equiv.sum_comp eCard]
      have h1 := hg_eq 1
      dsimp only [g] at h1
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [hPUY_fst j, hPUY_apply j]
    have hmi_eq : jointMutualInfoBase2 (PUXY.map fun z ↦ (z.2.2, z.1)) =
        jointMutualInfoBase2 (Q₀.map fun z ↦ (z.1, z.2.2)) := by
      rw [hmap1, hmap2, ← jointMutualInfoBase2_swap QUY,
        jointMutualInfoBase2_eq_fst_sub_cond, jointMutualInfoBase2_eq_fst_sub_cond]
      have hfst1 : (PUY.map Prod.swap).map Prod.fst = PUY.map Prod.snd := by
        rw [PMF.map_comp]; rfl
      have hfst2 : (QUY.map Prod.swap).map Prod.fst = QUY.map Prod.snd := by
        rw [PMF.map_comp]; rfl
      rw [hfst1, hfst2, hHY_eq, hcond_eq]
    exact hmi_eq.trans_le hQ₀_mi
  rw [mem_wakSingleLetterRegion_iff]
  exact ⟨PUXY, hPUXY_xy, hPUXY_mc, hPUXY_H, hPUXY_mi⟩

/-- Theorem 1 converse (Eq. (2), `main.tex:280`):
$\mathcal{R}_{\mathrm{WAK}} \subseteq \mathcal{R}$. -/
theorem wakAchievableRegion_subset_wakSingleLetterRegion {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (P : PMF (X × Y)) :
    wakAchievableRegion P ⊆ wakSingleLetterRegion P := by
  rintro ⟨R₁, R₂⟩ hr
  obtain ⟨Q₀, hQ₀_xy, hQ₀_mc, hQ₀_H, hQ₀_mi⟩ :=
    exists_singleLetter_limit_of_isWAKAchievable hr
  exact mem_wakSingleLetterRegion_of_fin Q₀ hQ₀_xy hQ₀_mc hQ₀_H hQ₀_mi

/-! ### Product Chebyshev concentration and uniform continuity of Shannon entropy -/

private lemma pmf_pi_sum_centered_sq : ∀ (n : ℕ) {α : Type*} [Fintype α]
    (W : Fin n → PMF α) (f : Fin n → α → ℝ),
    (∀ i : Fin n, ∑ a : α, (W i a).toReal * f i a = 0) →
    ∑ x : Fin n → α, (PMF.pi W x).toReal * (∑ i : Fin n, f i (x i)) ^ 2 =
      ∑ i : Fin n, ∑ a : α, (W i a).toReal * (f i a) ^ 2
  | 0, _, _, _, _, _ => by simp
  | n + 1, α, _, W, f, hf => by
    let e : (Fin (n + 1) → α) ≃ α × (Fin n → α) :=
      { toFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun x ↦ by
          ext i
          refine Fin.cases rfl (fun j ↦ rfl) i
        right_inv := fun ⟨a, y⟩ ↦ rfl }
    have hpi : ∀ p : α × (Fin n → α),
        (PMF.pi W (e.symm p)).toReal =
          (W 0 p.1).toReal * (PMF.pi (fun i : Fin n ↦ W i.succ) p.2).toReal := fun ⟨a, y⟩ ↦ by
      rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
        Fin.prod_univ_succ]
      simp [e]
    have hsum_split : ∀ p : α × (Fin n → α),
        ∑ i : Fin (n + 1), f i (e.symm p i) = f 0 p.1 + ∑ i : Fin n, f i.succ (p.2 i) :=
      fun ⟨a, y⟩ ↦ by rw [Fin.sum_univ_succ]; simp [e]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hstep : ∑ a : α, ∑ y : Fin n → α,
        (PMF.pi W (e.symm (a, y))).toReal * (∑ i : Fin (n + 1), f i (e.symm (a, y) i)) ^ 2 =
        ∑ a : α, ∑ y : Fin n → α,
          ((W 0 a).toReal * (f 0 a) ^ 2 * (PMF.pi (fun i ↦ W i.succ) y).toReal +
           2 * ((W 0 a).toReal * f 0 a) *
             ((PMF.pi (fun i ↦ W i.succ) y).toReal * ∑ i : Fin n, f i.succ (y i)) +
           (W 0 a).toReal *
             ((PMF.pi (fun i ↦ W i.succ) y).toReal * (∑ i : Fin n, f i.succ (y i)) ^ 2)) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hpi (a, y), hsum_split (a, y)]
      ring
    have ht1 : (∑ a : α, ∑ y : Fin n → α,
        (W 0 a).toReal * (f 0 a) ^ 2 * (PMF.pi (fun i ↦ W i.succ) y).toReal) =
        ∑ a : α, (W 0 a).toReal * (f 0 a) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.mul_sum, (PMF.pi (fun i : Fin n ↦ W i.succ)).sum_toReal_eq_one, mul_one]
    have ht2 : (∑ a : α, ∑ y : Fin n → α, 2 * ((W 0 a).toReal * f 0 a) *
        ((PMF.pi (fun i ↦ W i.succ) y).toReal * ∑ i : Fin n, f i.succ (y i))) = 0 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hf 0, mul_zero, zero_mul]
    have ht3 : (∑ a : α, ∑ y : Fin n → α, (W 0 a).toReal *
        ((PMF.pi (fun i ↦ W i.succ) y).toReal * (∑ i : Fin n, f i.succ (y i)) ^ 2)) =
        ∑ i : Fin n, ∑ a : α, (W i.succ a).toReal * (f i.succ a) ^ 2 := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, (W 0).sum_toReal_eq_one, one_mul]
      exact pmf_pi_sum_centered_sq n (fun i ↦ W i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)
    rw [hstep]
    simp_rw [Finset.sum_add_distrib]
    rw [ht1, ht2, ht3, add_zero, Fin.sum_univ_succ]

/-- Chebyshev concentration for empirical frequencies under product distributions `PMF.pi W`:
for any `n ≥ 1`, any `δ > 0`, and any symbol `a : α`,
$$\Pr_{X^n \sim \prod_{i=1}^n W_i}\!\left(\left|\frac{N(a \mid X^n)}{n} -
  \frac{1}{n}\sum_{i=1}^n W_i(a)\right| > \delta\right) \le \frac{1}{4 n \delta^2}.$$ -/
lemma pmf_pi_empirical_tail_le {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 1 ≤ n) (W : Fin n → PMF α) (a₀ : α) {δ : ℝ} (hδ : 0 < δ) :
    (∑ x : Fin n → α,
      if δ < |((Finset.univ.filter fun i : Fin n ↦ x i = a₀).card : ℝ) / (n : ℝ) -
          (∑ i : Fin n, (W i a₀).toReal) / (n : ℝ)| then
        (PMF.pi W x).toReal else 0) ≤
      1 / (4 * (n : ℝ) * δ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let f : Fin n → α → ℝ := fun i a ↦ (if a = a₀ then (1 : ℝ) else 0) - (W i a₀).toReal
  have hf_mean : ∀ i : Fin n, ∑ a : α, (W i a).toReal * f i a = 0 := fun i ↦ by
    simp only [f, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    have h1 : (∑ a : α, if a = a₀ then (W i a).toReal else 0) = (W i a₀).toReal := by
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [h1, ← Finset.sum_mul, (W i).sum_toReal_eq_one, one_mul, sub_self]
  have hvar_le : ∀ i : Fin n, ∑ a : α, (W i a).toReal * (f i a) ^ 2 ≤ 1 / 4 := fun i ↦ by
    let p := (W i a₀).toReal
    have h_eq : ∑ a : α, (W i a).toReal * (f i a) ^ 2 = p * (1 - p) := by
      have hterm : ∀ a : α, (W i a).toReal * (f i a) ^ 2 =
          (W i a).toReal * p ^ 2 +
            if a = a₀ then (W i a).toReal * ((1 - p) ^ 2 - p ^ 2) else 0 := fun a ↦ by
        dsimp only [f, p]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (W i).sum_toReal_eq_one, one_mul]
      have hsingle : (∑ a : α, if a = a₀ then (W i a).toReal * ((1 - p) ^ 2 - p ^ 2) else 0) =
          p * ((1 - p) ^ 2 - p ^ 2) := by
        rw [Finset.sum_eq_single a₀]
        · simp [p]
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ a₀) h
      rw [hsingle]
      ring
    rw [h_eq]
    nlinarith [sq_nonneg (p - 1 / 2)]
  have hsq_sum := pmf_pi_sum_centered_sq n W f hf_mean
  have hmarkov : ((n : ℝ) * δ) ^ 2 * (∑ x : Fin n → α,
      if δ < |((Finset.univ.filter fun i : Fin n ↦ x i = a₀).card : ℝ) / (n : ℝ) -
          (∑ i : Fin n, (W i a₀).toReal) / (n : ℝ)| then
        (PMF.pi W x).toReal else 0) ≤ (n : ℝ) / 4 := by
    rw [Finset.mul_sum]
    calc
      ∑ x : Fin n → α, ((n : ℝ) * δ) ^ 2 *
          (if δ < |((Finset.univ.filter fun i : Fin n ↦ x i = a₀).card : ℝ) / (n : ℝ) -
              (∑ i : Fin n, (W i a₀).toReal) / (n : ℝ)| then
            (PMF.pi W x).toReal else 0)
        ≤ ∑ x : Fin n → α, (PMF.pi W x).toReal * (∑ i : Fin n, f i (x i)) ^ 2 := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with hx
          · have heq : ∑ i : Fin n, f i (x i) = (n : ℝ) *
                (((Finset.univ.filter fun i : Fin n ↦ x i = a₀).card : ℝ) / (n : ℝ) -
                  (∑ i : Fin n, (W i a₀).toReal) / (n : ℝ)) := by
              simp only [f, Finset.sum_sub_distrib, Finset.card_filter, Nat.cast_sum,
                mul_sub, mul_div_cancel₀ _ hn_pos.ne']
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp
            have hlt : (n : ℝ) * δ < |∑ i : Fin n, f i (x i)| := by
              rw [heq, abs_mul, abs_of_pos hn_pos]
              exact mul_lt_mul_of_pos_left hx hn_pos
            have hle : |(n : ℝ) * δ| ≤ |∑ i : Fin n, f i (x i)| := by
              rw [abs_of_pos (mul_pos hn_pos hδ)]
              exact hlt.le
            have hsq : ((n : ℝ) * δ) ^ 2 ≤ (∑ i : Fin n, f i (x i)) ^ 2 := sq_le_sq.mpr hle
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
          · rw [mul_zero]; positivity
      _ = ∑ i : Fin n, ∑ a : α, (W i a).toReal * (f i a) ^ 2 := hsq_sum
      _ ≤ ∑ _ : Fin n, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ ↦ hvar_le i
      _ = (n : ℝ) / 4 := by simp [div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity)]
  calc
    (∑ x : Fin n → α,
      if δ < |((Finset.univ.filter fun i : Fin n ↦ x i = a₀).card : ℝ) / (n : ℝ) -
          (∑ i : Fin n, (W i a₀).toReal) / (n : ℝ)| then
        (PMF.pi W x).toReal else 0) * (4 * (n : ℝ) * δ ^ 2)
      = ((4 / (n : ℝ)) * (((n : ℝ) * δ) ^ 2 * (∑ x : Fin n → α,
          if δ < |((Finset.univ.filter fun i : Fin n ↦ x i = a₀).card : ℝ) / (n : ℝ) -
              (∑ i : Fin n, (W i a₀).toReal) / (n : ℝ)| then
            (PMF.pi W x).toReal else 0))) := by
        field_simp [hn_pos.ne']
    _ ≤ (4 / (n : ℝ)) * ((n : ℝ) / 4) := mul_le_mul_of_nonneg_left hmarkov (by positivity)
    _ = 1 := by field_simp [hn_pos.ne']

/-- Uniform continuity of `pmfShannonEntropyReal` on any finite alphabet with respect to
pointwise $\ell^\infty$ distance between PMFs. -/
lemma exists_delta_pmfShannonEntropyReal_uniform (α : Type*) [Fintype α]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ P Q : PMF α,
      (∀ a : α, |(P a).toReal - (Q a).toReal| ≤ δ) →
      |pmfShannonEntropyReal P - pmfShannonEntropyReal Q| < ε := by
  let fH : (α → ℝ) → ℝ := fun p ↦ ∑ a : α, Real.negMulLog (p a)
  have hfH_cont : Continuous fH := continuous_fintype_sum' fun a ↦
    Real.continuous_negMulLog.comp (continuous_apply a)
  have hK_cpct : IsCompact (Set.pi Set.univ fun (_ : α) ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have huc := Metric.uniformContinuousOn_iff.mp
    (hK_cpct.uniformContinuousOn_of_continuous hfH_cont.continuousOn)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := huc ε hε
  refine ⟨δ₀ / 2, half_pos hδ₀_pos, fun P Q hPQ ↦ ?_⟩
  let p : α → ℝ := fun a ↦ (P a).toReal
  let q : α → ℝ := fun a ↦ (Q a).toReal
  have hp_mem : p ∈ Set.pi Set.univ fun (_ : α) ↦ Set.Icc (0 : ℝ) 1 := fun a _ ↦
    ⟨ENNReal.toReal_nonneg, (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ a)).trans_eq P.sum_toReal_eq_one⟩
  have hq_mem : q ∈ Set.pi Set.univ fun (_ : α) ↦ Set.Icc (0 : ℝ) 1 := fun a _ ↦
    ⟨ENNReal.toReal_nonneg, (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ a)).trans_eq Q.sum_toReal_eq_one⟩
  have hdist : dist p q < δ₀ := by
    rw [dist_pi_lt_iff hδ₀_pos]
    intro a
    rw [Real.dist_eq]
    exact (hPQ a).trans_lt (half_lt_self hδ₀_pos)
  simpa only [Real.dist_eq, fH, pmfShannonEntropyReal_def] using hδ₀ p hp_mem q hq_mem hdist

end AchievableCore

end Papers.arxiv_2209_10275
