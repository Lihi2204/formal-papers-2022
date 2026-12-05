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

public import Papers.arxiv_2209_10275.Converse
public import Papers.arxiv_2209_10275.Direct
public import Papers.arxiv_2209_10275.NonEncodedConverse
public import Papers.arxiv_2209_10275.OohamaCore
public import Papers.arxiv_2209_10275.SingleUserTightness

import PaperLib.InformationTheory.Coding.SupportLemma
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Comparison to Oohama's Strong Converse Lower Bound and Single-User Tightness

Formalization of Section IV of Takeuchi and Watanabe (`arXiv:2209.10275`):

1. **Proposition 4**: Oohama's parametric strong converse lower bound
   $F_{\mathrm{o}}(R_1, R_2 \mid P_{XY}) \le F(R_1, R_2 \mid P_{XY})$, yielding
   $P_{\mathrm{c}}(\Phi_n \mid P_{X^n Y^n}) \le
   5 \cdot 2^{-n F_{\mathrm{o}}(R_1, R_2 \mid P_{XY})}$.
2. **Corollaries 5 & 6**: When
   $|\mathcal{Y}| = 1$ (`Subsingleton Y`) and $R_1, R_2 \ge 0$, Oohama's bound and the tight
   strong converse exponent specialize to $\hat F_{\mathrm{o}}(R_1 \mid P_X)$ and
   $\hat F_{\mathrm{t}}(R_1 \mid P_X)$, respectively, and strictly separate when $R_1 < H(X)$.

## Main declarations

- `Papers.arxiv_2209_10275.oohamaExp_le_wakStrongConverseExp`,
  `Papers.arxiv_2209_10275.wakCorrectProb_le_five_mul_oohamaBound`: Proposition 4 (Eq. (15)).
- `Papers.arxiv_2209_10275.oohamaExp_eq_singleUserOohamaExp`: Corollary 5 (Eq. (16)).
- `Papers.arxiv_2209_10275.wakStrongConverseExp_eq_singleUserTightExp`: Corollary 6 (Eq. (18)).
- `Papers.arxiv_2209_10275.oohamaExp_lt_wakStrongConverseExp`: strict improvement
  $F_{\mathrm{o}}(R_1, R_2 \mid P_{XY}) < F(R_1, R_2 \mid P_{XY})$ for $|\mathcal{Y}| = 1$.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Section IV):
  - Proposition 4 (Eq. (15), `main.tex:466–485`): `oohamaExp_le_wakStrongConverseExp`,
    `wakCorrectProb_le_five_mul_oohamaBound`.
  - Corollary 5 (Eq. (16), `main.tex:502–514`): `oohamaExp_eq_singleUserOohamaExp` (with the
    standing rate nonnegativity `0 ≤ R₂` made explicit).
  - Corollary 6 (Eq. (18), `main.tex:517–528`): `wakStrongConverseExp_eq_singleUserTightExp`
    (with standing rate nonnegativity `0 ≤ R₁, 0 ≤ R₂` made explicit).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory

namespace Papers.arxiv_2209_10275

section OohamaLowerBound

private lemma continuous_fintype_sum {α β : Type*} [TopologicalSpace α] [Fintype β]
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

private lemma pmf_toReal_le_one {α : Type*} [Finite α] (P : PMF α) (a : α) :
    (P a).toReal ≤ 1 := by
  let _ := Fintype.ofFinite α
  exact (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)).trans_eq
    P.sum_toReal_eq_one

private lemma oohama_card_reduce {m : ℕ} {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (PUY : PMF (Fin m × Y)) (μ α : ℝ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hsuppY : ∀ y : Y, (PUY.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0) :
    ∃ (PUXY' : PMF (Fin (Fintype.card Y) × X × Y)),
      IsOohamaAdmissible P PUXY' ∧
      oohamaOmega P PUXY' μ α ≤ oohamaOmega P (oohamaLiftPMF PUY P hsuppY) μ α := by
  classical
  obtain ⟨w₀, _⟩ := P.support_nonempty
  have : Nonempty Y := ⟨w₀.2⟩
  have hcardY : 1 ≤ Fintype.card Y := Fintype.card_pos
  have h_am_nn : 0 ≤ 1 - α * μ := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
  rcases eq_or_lt_of_le h_am_nn with h_am_eq | h_am_pos
  · have h_am0 : 1 - α * μ = 0 := h_am_eq.symm
    have hα1 : α = 1 := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
    have hμ1 : μ = 1 := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
    subst hα1; subst hμ1
    let i₀ : Fin (Fintype.card Y) := ⟨0, hcardY⟩
    let PUY' : PMF (Fin (Fintype.card Y) × Y) := (PUY.map Prod.snd).map fun y ↦ (i₀, y)
    have hPUY'_snd : PUY'.map Prod.snd = PUY.map Prod.snd := by
      dsimp only [PUY']; rw [PMF.map_comp]; exact PMF.map_id _
    have hsuppY' : ∀ y : Y, (PUY'.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0 := by
      intro y hy; rw [hPUY'_snd] at hy; exact hsuppY y hy
    let Phat := oohamaLiftPMF PUY P hsuppY
    let P' := oohamaLiftPMF PUY' P hsuppY'
    refine ⟨P', oohamaLiftPMF_admissible PUY' P hsuppY', ?_⟩
    have h_term_11 : ∀ {k : ℕ} (Q : PMF (Fin k × Y))
        (hQ_supp : ∀ y : Y, (Q.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0)
        (i : Fin k) (x : X) (y : Y),
        oohamaLiftPMF Q P hQ_supp (i, x, y) ≠ 0 →
        (oohamaLiftPMF Q P hQ_supp (i, x, y)).toReal *
          (2 : ℝ) ^ (-oohamaTau P (oohamaLiftPMF Q P hQ_supp) 1 1 i x y) =
          (Q.map Prod.fst i).toReal * (P (x, y)).toReal := by
      intro k Q hQ_supp i x y hLne
      let L := oohamaLiftPMF Q P hQ_supp
      change (L (i, x, y)).toReal * (2 : ℝ) ^ (-oohamaTau P L 1 1 i x y) =
        (Q.map Prod.fst i).toReal * (P (x, y)).toReal
      have hL_uy : L.map (fun w ↦ (w.1, w.2.2)) = Q := oohamaLiftPMF_uy Q P hQ_supp
      have hL_u : L.map Prod.fst = Q.map Prod.fst := by
        have h1 : L.map Prod.fst = (L.map (fun w ↦ (w.1, w.2.2))).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        rw [h1, hL_uy]
      have hL_pos : 0 < (L (i, x, y)).toReal := ENNReal.toReal_pos hLne (PMF.apply_ne_top _ _)
      have hqy_ne : Q (i, y) ≠ 0 := by
        intro hq0
        have htr : (L (i, x, y)).toReal = 0 := by
          dsimp only [L]; rw [oohamaLiftPMF_apply_toReal]
          split_ifs <;> simp [hq0]
        exact hL_pos.ne' htr
      have hqi_ne : (Q.map Prod.fst) i ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨(i, y), by simp [hqy_ne]⟩
      have hqi_pos : 0 < (Q.map Prod.fst i).toReal :=
        ENNReal.toReal_pos hqi_ne (PMF.apply_ne_top _ _)
      have hqy_pos : 0 < (Q (i, y)).toReal := ENNReal.toReal_pos hqy_ne (PMF.apply_ne_top _ _)
      have hpy_ne : (P.map Prod.snd) y ≠ 0 := by
        apply hQ_supp y
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨(i, y), by simp [hqy_ne]⟩
      have hpy_pos : 0 < (P.map Prod.snd y).toReal :=
        ENNReal.toReal_pos hpy_ne (PMF.apply_ne_top _ _)
      have hL_eq : (L (i, x, y)).toReal =
          (Q (i, y)).toReal * (P (x, y)).toReal / (P.map Prod.snd y).toReal := by
        dsimp only [L]
        rw [oohamaLiftPMF_apply_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hpy_pos.ne']
      have htau_eq : oohamaTau P L 1 1 i x y =
          Real.logb 2 (((Q (i, y)).toReal / (Q.map Prod.fst i).toReal) /
            (P.map Prod.snd y).toReal) := by
        rw [oohamaTau_def, hL_uy, hL_u]
        ring_nf
      rw [htau_eq, Real.rpow_neg zero_le_two,
        Real.rpow_logb zero_lt_two one_lt_two.ne'
          (div_pos (div_pos hqy_pos hqi_pos) hpy_pos), hL_eq]
      field_simp [hqi_pos.ne', hqy_pos.ne', hpy_pos.ne']
    let S_y : ℝ := ∑ x : X, ∑ y : Y,
      if (PUY.map Prod.snd) y = 0 then 0 else (P (x, y)).toReal
    have hS_hat_le : (∑ w : Fin m × X × Y,
        if Phat w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat 1 1 w.1 w.2.1 w.2.2)) ≤ S_y := by
      rw [Fintype.sum_prod_type]
      have hterm_le : ∀ i : Fin m,
          (∑ xy : X × Y, if Phat (i, xy) = 0 then 0 else
            (Phat (i, xy)).toReal * (2 : ℝ) ^ (-oohamaTau P Phat 1 1 i xy.1 xy.2)) ≤
          (PUY.map Prod.fst i).toReal * S_y := fun i ↦ by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ ↦ ?_
        by_cases hL0 : Phat (i, x, y) = 0
        · simp only [hL0, ↓reduceIte]
          split_ifs <;> positivity
        · simp only [hL0, ↓reduceIte]
          rw [h_term_11 PUY hsuppY i x y hL0]
          have hy_ne : (PUY.map Prod.snd) y ≠ 0 := by
            intro h0
            apply hL0
            have hL_y : Phat.map (fun w ↦ w.2.2) = PUY.map Prod.snd := by
              have h1 : Phat.map (fun w ↦ w.2.2) =
                  (Phat.map (fun w ↦ (w.1, w.2.2))).map Prod.snd := by
                rw [PMF.map_comp]; rfl
              rw [h1, oohamaLiftPMF_uy]
            by_contra _
            have hy_ne' : (Phat.map fun w ↦ w.2.2) y ≠ 0 := by
              rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
              exact ⟨(i, x, y), by simp [hL0]⟩
            rw [hL_y] at hy_ne'
            exact hy_ne' h0
          simp only [hy_ne, ↓reduceIte, le_rfl]
      calc
        ∑ i : Fin m, ∑ xy : X × Y, (if Phat (i, xy) = 0 then 0 else
            (Phat (i, xy)).toReal * (2 : ℝ) ^ (-oohamaTau P Phat 1 1 i xy.1 xy.2))
          ≤ ∑ i : Fin m, (PUY.map Prod.fst i).toReal * S_y :=
              Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (∑ i : Fin m, (PUY.map Prod.fst i).toReal) * S_y := (Finset.sum_mul _ _ _).symm
        _ = S_y := by rw [(PUY.map Prod.fst).sum_toReal_eq_one, one_mul]
    have hS'_eq : (∑ w : Fin (Fintype.card Y) × X × Y,
        if P' w = 0 then 0 else (P' w).toReal * (2 : ℝ) ^ (-oohamaTau P P' 1 1 w.1 w.2.1 w.2.2)) =
        S_y := by
      have hPUY'_fst : ∀ i : Fin (Fintype.card Y),
          (PUY'.map Prod.fst i).toReal = if i = i₀ then 1 else 0 := fun i ↦ by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
        by_cases hi : i = i₀
        · subst hi
          simp only [↓reduceIte]
          have heq : ∀ y : Y, (∑ i' : Fin (Fintype.card Y),
              if i' = i₀ then (PUY' (i', y)).toReal else 0) = ((PUY.map Prod.snd) y).toReal :=
            fun y ↦ by
              rw [Finset.sum_eq_single i₀]
              · simp only [↓reduceIte]
                dsimp only [PUY']
                rw [toReal_map_apply_eq_sum, Finset.sum_eq_single y]
                · simp
                · intro y' _ hy'; simp [hy']
                · intro h; exact absurd (Finset.mem_univ y) h
              · intro i' _ hi'; simp [hi']
              · intro h; exact absurd (Finset.mem_univ i₀) h
          simp_rw [heq]
          exact (PUY.map Prod.snd).sum_toReal_eq_one
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun i' _ ↦ ?_
          by_cases hii : i' = i
          · subst hii
            simp only [↓reduceIte, ENNReal.toReal_eq_zero_iff]
            left
            dsimp only [PUY']
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro y'
            simp [Prod.ext_iff, hi]
          · simp [hii]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i₀]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hL0 : P' (i₀, x, y) = 0
        · simp only [hL0, ↓reduceIte]
          by_cases hy0 : (PUY.map Prod.snd) y = 0
          · simp only [hy0, ↓reduceIte]
          · simp only [hy0, ↓reduceIte]
            have hp0 : (P (x, y)).toReal = 0 := by
              have hpy_ne : (P.map Prod.snd) y ≠ 0 := hsuppY y hy0
              have hpy_pos : 0 < (P.map Prod.snd y).toReal :=
                ENNReal.toReal_pos hpy_ne (PMF.apply_ne_top _ _)
              have hPUY'_pos : 0 < (PUY' (i₀, y)).toReal := by
                have hy_pos : 0 < ((PUY.map Prod.snd) y).toReal :=
                  ENNReal.toReal_pos hy0 (PMF.apply_ne_top _ _)
                have heq : (PUY' (i₀, y)).toReal = ((PUY.map Prod.snd) y).toReal := by
                  dsimp only [PUY']; rw [PMF.map_apply, tsum_eq_single y]
                  · simp
                  · intro y' hy'; simp [Prod.ext_iff, hy'.symm]
                rwa [heq]
              have htr : (P' (i₀, x, y)).toReal = 0 := by simp [hL0]
              dsimp only [P'] at htr
              rw [oohamaLiftPMF_apply_toReal,
                ite_eq_right_iff.mpr fun h ↦ absurd h hpy_pos.ne',
                div_eq_zero_iff, mul_eq_zero] at htr
              rcases htr with (h1 | h2) | h3
              · exact absurd h1 hPUY'_pos.ne'
              · exact h2
              · exact absurd h3 hpy_pos.ne'
            exact hp0.symm
        · simp only [hL0, ↓reduceIte]
          rw [h_term_11 PUY' hsuppY' i₀ x y hL0, hPUY'_fst i₀]
          simp only [↓reduceIte, one_mul]
          have hy_ne : (PUY.map Prod.snd) y ≠ 0 := by
            intro hy0
            apply hL0
            have htr : (P' (i₀, x, y)).toReal = 0 := by
              dsimp only [P']; rw [oohamaLiftPMF_apply_toReal]
              have heq0 : (PUY' (i₀, y)).toReal = 0 := by
                dsimp only [PUY']; rw [PMF.map_apply, tsum_eq_single y]
                · simp [hy0]
                · intro y' hy'; simp [Prod.ext_iff, hy'.symm]
              split_ifs <;> simp [heq0]
            exact (ENNReal.toReal_eq_zero_iff _).mp htr |>.resolve_right (PMF.apply_ne_top _ _)
          simp only [hy_ne, ↓reduceIte]
      · intro i _ hi
        refine Finset.sum_eq_zero fun xy _ ↦ ?_
        by_cases hL0 : P' (i, xy) = 0
        · simp [hL0]
        · simp only [hL0, ↓reduceIte]
          rw [h_term_11 PUY' hsuppY' i xy.1 xy.2 hL0, hPUY'_fst i,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hS_hat_pos : 0 < ∑ w : Fin m × X × Y,
        if Phat w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat 1 1 w.1 w.2.1 w.2.2) := by
      obtain ⟨w1, hw1⟩ := Phat.support_nonempty
      have hne1 : Phat w1 ≠ 0 := hw1
      have hp1 : 0 < (Phat w1).toReal := ENNReal.toReal_pos hw1 (PMF.apply_ne_top _ _)
      refine lt_of_lt_of_le
        (by simp only [hne1, ↓reduceIte]; exact mul_pos hp1 (Real.rpow_pos_of_pos zero_lt_two _))
        (Finset.single_le_sum (f := fun w ↦ if Phat w = 0 then 0 else
          (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat 1 1 w.1 w.2.1 w.2.2))
          (fun w _ ↦ by split_ifs <;> positivity) (Finset.mem_univ w1))
    rw [oohamaOmega_def, oohamaOmega_def, hS'_eq, neg_le_neg_iff]
    exact (Real.logb_le_logb one_lt_two hS_hat_pos (lt_of_lt_of_le hS_hat_pos hS_hat_le)).mpr
      hS_hat_le
  · have hd : 1 ≤ (Fintype.card Y - 1) + 1 := by omega
    let pY : Y → ℝ := fun y ↦ (P.map Prod.snd y).toReal
    let ptY : Y → ℝ := fun y ↦ ((PUY.map Prod.snd) y).toReal
    let g : Fin 1 → (Y → ℝ) → ℝ := fun _ q ↦
      ∑ x : X, ∑ y : Y,
        if pY y = 0 ∨ ptY y = 0 then 0 else
          (P (x, y)).toReal / pY y *
            (pY y / ptY y) ^ (1 - α) * (pY y) ^ (α * μ) *
            (|q y|) ^ (1 - α * μ) *
            (|∑ y' : Y, q y' * (if pY y' = 0 then 0 else (P (x, y')).toReal / pY y')|) ^
              (α * (1 - μ))
    have hg_cont : ∀ j : Fin 1, Continuous (g j) := fun _ ↦ by
      refine continuous_fintype_sum fun x ↦ continuous_fintype_sum fun y ↦ ?_
      by_cases hy : pY y = 0 ∨ ptY y = 0
      · simp [hy, continuous_const]
      · simp only [hy, ↓reduceIte]
        have h1 : Continuous (fun q : Y → ℝ ↦ (|q y|) ^ (1 - α * μ)) :=
          ((continuous_apply y).abs).rpow_const fun _ ↦
            Or.inr h_am_pos.le
        have h2 : Continuous (fun q : Y → ℝ ↦
            (|∑ y' : Y, q y' * (if pY y' = 0 then 0 else (P (x, y')).toReal / pY y')|) ^
              (α * (1 - μ))) :=
          ((continuous_fintype_sum fun y' ↦
            (continuous_apply y').mul continuous_const).abs).rpow_const fun _ ↦
            Or.inr (mul_nonneg hα.1 (sub_nonneg.mpr hμ.2))
        exact (continuous_const.mul h1).mul h2
    obtain ⟨PUY_raw, hPUY_snd, hg_eq⟩ :=
      PaperLib.InformationTheory.exists_joint_pmf_support_representation PUY 1 hd g hg_cont
    have hcard_eq : (Fintype.card Y - 1) + 1 = Fintype.card Y := Nat.sub_add_cancel hcardY
    let eCard : Fin ((Fintype.card Y - 1) + 1) ≃ Fin (Fintype.card Y) := finCongr hcard_eq
    let PUY' : PMF (Fin (Fintype.card Y) × Y) := PUY_raw.map fun p ↦ (eCard p.1, p.2)
    have hPUY'_snd : PUY'.map Prod.snd = PUY.map Prod.snd := by
      have hcomp : PUY'.map Prod.snd = PUY_raw.map Prod.snd := by
        dsimp only [PUY']; rw [PMF.map_comp]; rfl
      rw [hcomp, hPUY_snd]
    have hsuppY' : ∀ y : Y, (PUY'.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0 := by
      intro y hy; rw [hPUY'_snd] at hy; exact hsuppY y hy
    let Phat := oohamaLiftPMF PUY P hsuppY
    let P' := oohamaLiftPMF PUY' P hsuppY'
    have h_sum_eval : ∀ {k : ℕ} (Q : PMF (Fin k × Y))
        (hQ_y : Q.map Prod.snd = PUY.map Prod.snd)
        (hQ_supp : ∀ y : Y, (Q.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0),
        (∑ w : Fin k × X × Y,
          if oohamaLiftPMF Q P hQ_supp w = 0 then 0 else
            (oohamaLiftPMF Q P hQ_supp w).toReal *
              (2 : ℝ) ^ (-oohamaTau P (oohamaLiftPMF Q P hQ_supp) μ α w.1 w.2.1 w.2.2)) =
        ∑ i : Fin k, (Q.map Prod.fst i).toReal *
          g 0 (fun y ↦ if (Q.map Prod.fst i).toReal = 0 then 0 else
            (Q (i, y)).toReal / (Q.map Prod.fst i).toReal) := by
      intro k Q hQ_y hQ_supp
      let L := oohamaLiftPMF Q P hQ_supp
      change (∑ w : Fin k × X × Y, if L w = 0 then 0 else
        (L w).toReal * (2 : ℝ) ^ (-oohamaTau P L μ α w.1 w.2.1 w.2.2)) = _
      have hL_uy : L.map (fun w ↦ (w.1, w.2.2)) = Q := oohamaLiftPMF_uy Q P hQ_supp
      have hL_u : L.map Prod.fst = Q.map Prod.fst := by
        have h1 : L.map Prod.fst = (L.map (fun w ↦ (w.1, w.2.2))).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        rw [h1, hL_uy]
      have hL_y : L.map (fun w ↦ w.2.2) = PUY.map Prod.snd := by
        have h1 : L.map (fun w ↦ w.2.2) = (L.map (fun w ↦ (w.1, w.2.2))).map Prod.snd := by
          rw [PMF.map_comp]; rfl
        rw [h1, hL_uy, hQ_y]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      by_cases hi0 : (Q.map Prod.fst i).toReal = 0
      · simp only [hi0, zero_mul]
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
        have hl0 : L (i, x, y) = 0 := by
          by_contra hne
          have hi_ne : (Q.map Prod.fst) i ≠ 0 := by
            rw [← hL_u, ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
            exact ⟨(i, x, y), by simp [hne]⟩
          exact hi_ne
            ((ENNReal.toReal_eq_zero_iff _).mp hi0 |>.resolve_right (PMF.apply_ne_top _ _))
        simp [hl0]
      · simp only [hi0, ↓reduceIte, g, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hly : pY y = 0 ∨ ptY y = 0
        · simp only [hly, ↓reduceIte, mul_zero]
          have hl0 : L (i, x, y) = 0 := by
            by_contra hne
            have hly_ne : (L.map fun w ↦ w.2.2) y ≠ 0 := by
              rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
              exact ⟨(i, x, y), by simp [hne]⟩
            rw [hL_y] at hly_ne
            have hpy_ne : (P.map Prod.snd) y ≠ 0 := hsuppY y hly_ne
            rcases hly with h1 | h2
            · exact hpy_ne
                ((ENNReal.toReal_eq_zero_iff _).mp h1 |>.resolve_right (PMF.apply_ne_top _ _))
            · exact hly_ne
                ((ENNReal.toReal_eq_zero_iff _).mp h2 |>.resolve_right (PMF.apply_ne_top _ _))
          simp [hl0]
        · push Not at hly
          simp only [hly.1, hly.2, or_self, ↓reduceIte]
          have hpY_pos : 0 < pY y := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hly.1)
          have hptY_pos : 0 < ptY y := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hly.2)
          have hqi_pos : 0 < (Q.map Prod.fst i).toReal :=
            lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hi0)
          by_cases hL0 : L (i, x, y) = 0
          · simp only [hL0, ↓reduceIte]
            have hq0_or_p0 : (Q (i, y)).toReal = 0 ∨ (P (x, y)).toReal = 0 := by
              have htr : (L (i, x, y)).toReal = 0 := by simp [hL0]
              dsimp only [L] at htr
              rw [oohamaLiftPMF_apply_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hly.1,
                div_eq_zero_iff, mul_eq_zero] at htr
              rcases htr with (h1 | h2) | h3
              · exact Or.inl h1
              · exact Or.inr h2
              · exact absurd h3 hly.1
            rcases hq0_or_p0 with hq0 | hp0
            · simp only [hq0, zero_div, abs_zero, Real.zero_rpow h_am_pos.ne']
              ring
            · simp [hp0]
          · simp only [hL0, ↓reduceIte]
            have hL_pos : 0 < (L (i, x, y)).toReal :=
              ENNReal.toReal_pos hL0 (PMF.apply_ne_top _ _)
            have hqy_ne : Q (i, y) ≠ 0 := by
              intro h0
              have htr : (L (i, x, y)).toReal = 0 := by
                dsimp only [L]; rw [oohamaLiftPMF_apply_toReal]
                split_ifs <;> simp [h0]
              exact hL_pos.ne' htr
            have hqy_pos : 0 < (Q (i, y)).toReal :=
              ENNReal.toReal_pos hqy_ne (PMF.apply_ne_top _ _)
            have hpxy_pos : 0 < (P (x, y)).toReal := by
              have htr : (L (i, x, y)).toReal =
                  (Q (i, y)).toReal * (P (x, y)).toReal / pY y := by
                dsimp only [L]
                rw [oohamaLiftPMF_apply_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hly.1]
              by_contra hp0
              have hpe : (P (x, y)).toReal = 0 :=
                le_antisymm (not_lt.mp hp0) ENNReal.toReal_nonneg
              rw [hpe, mul_zero, zero_div] at htr
              exact hL_pos.ne' htr
            have hL_eq : (L (i, x, y)).toReal =
                (Q (i, y)).toReal * (P (x, y)).toReal / pY y := by
              dsimp only [L]
              rw [oohamaLiftPMF_apply_toReal, ite_eq_right_iff.mpr fun h ↦ absurd h hly.1]
            let qy : ℝ := (Q (i, y)).toReal / (Q.map Prod.fst i).toReal
            have hqy_div_pos : 0 < qy := div_pos hqy_pos hqi_pos
            let ptUX : ℝ := ((L.map fun w ↦ (w.1, w.2.1)) (i, x)).toReal
            have hux_ne : (L.map fun w ↦ (w.1, w.2.1)) (i, x) ≠ 0 := by
              rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
              exact ⟨(i, x, y), by simp [hL0]⟩
            have hux_pos : 0 < ptUX := ENNReal.toReal_pos hux_ne (PMF.apply_ne_top _ _)
            have hux_sum : (∑ y' : Y, ((Q (i, y')).toReal / (Q.map Prod.fst i).toReal) *
                (if pY y' = 0 then 0 else (P (x, y')).toReal / pY y')) =
                ptUX / (Q.map Prod.fst i).toReal := by
              have hptux_eq : ptUX = ∑ y' : Y, (L (i, x, y')).toReal := by
                dsimp only [ptUX]
                rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single i]
                · simp only [Fintype.sum_prod_type]
                  rw [Finset.sum_eq_single x]
                  · simp
                  · intro x' _ hx'; simp [hx']
                  · intro h; exact absurd (Finset.mem_univ x) h
                · intro i' _ hi'; simp [hi']
                · intro h; exact absurd (Finset.mem_univ i) h
              rw [hptux_eq, Finset.sum_div]
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              dsimp only [L]
              rw [oohamaLiftPMF_apply_toReal]
              by_cases hy' : pY y' = 0
              · have hy'' : (P.map Prod.snd y').toReal = 0 := hy'
                simp only [hy', hy'', ↓reduceIte, mul_zero, zero_div]
              · have hy'' : (P.map Prod.snd y').toReal ≠ 0 := hy'
                simp only [hy', hy'', ↓reduceIte]
                dsimp only [pY]
                ring
            have hux_div_pos : 0 < ptUX / (Q.map Prod.fst i).toReal := div_pos hux_pos hqi_pos
            have htau_rewrite : -oohamaTau P L μ α i x y =
                (1 - α) * Real.logb 2 (pY y / ptY y) +
                (-(α * μ)) * Real.logb 2 (qy / pY y) +
                (α * (1 - μ)) * Real.logb 2 (ptUX / (Q.map Prod.fst i).toReal) := by
              rw [oohamaTau_def, hL_uy, hL_u, hL_y]
              change -((1 - α) * Real.logb 2 (ptY y / pY y) +
                  α * (μ * Real.logb 2 (qy / pY y) +
                    (1 - μ) * Real.logb 2 (1 / (ptUX / (Q.map Prod.fst i).toReal)))) = _
              rw [one_div, Real.logb_inv, Real.logb_div hptY_pos.ne' hpY_pos.ne',
                Real.logb_div hpY_pos.ne' hptY_pos.ne']
              ring
            have hpow1 : (2 : ℝ) ^ ((1 - α) * Real.logb 2 (pY y / ptY y)) =
                (pY y / ptY y) ^ (1 - α) := by
              rw [mul_comm, Real.rpow_mul zero_le_two,
                Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hpY_pos hptY_pos)]
            have hpow2 : (2 : ℝ) ^ ((-(α * μ)) * Real.logb 2 (qy / pY y)) =
                (pY y) ^ (α * μ) * qy ^ (-(α * μ)) := by
              rw [mul_comm, Real.rpow_mul zero_le_two,
                Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hqy_div_pos hpY_pos),
                Real.div_rpow hqy_div_pos.le hpY_pos.le, div_eq_mul_inv,
                ← Real.rpow_neg hpY_pos.le, neg_neg, Real.rpow_neg hqy_div_pos.le, mul_comm]
            have hpow3 :
                (2 : ℝ) ^ ((α * (1 - μ)) * Real.logb 2 (ptUX / (Q.map Prod.fst i).toReal)) =
                (ptUX / (Q.map Prod.fst i).toReal) ^ (α * (1 - μ)) := by
              rw [mul_comm, Real.rpow_mul zero_le_two,
                Real.rpow_logb zero_lt_two one_lt_two.ne' hux_div_pos]
            rw [htau_rewrite, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two,
              hpow1, hpow2, hpow3, hL_eq, abs_of_pos hqy_div_pos, hux_sum,
              abs_of_pos hux_div_pos]
            have hqy_comb : qy ^ (1 - α * μ) = qy * qy ^ (-(α * μ)) := by
              rw [sub_eq_add_neg, Real.rpow_add hqy_div_pos, Real.rpow_one]
            rw [hqy_comb]
            have hqy_def : (Q (i, y)).toReal = (Q.map Prod.fst i).toReal * qy := by
              dsimp only [qy]; field_simp [hqi_pos.ne']
            rw [hqy_def]
            ring
    have hPUY'_fst : ∀ j : Fin ((Fintype.card Y - 1) + 1),
        (PUY'.map Prod.fst (eCard j)).toReal = (PUY_raw.map Prod.fst j).toReal := fun j ↦ by
      have hcomp : PUY'.map Prod.fst = (PUY_raw.map Prod.fst).map eCard := by
        dsimp only [PUY']; rw [PMF.map_comp, PMF.map_comp]; rfl
      rw [hcomp, PMF.map_apply, tsum_eq_single j]
      · simp
      · intro j' hj'; simp [eCard.injective.ne hj'.symm]
    have hPUY'_apply : ∀ (j : Fin ((Fintype.card Y - 1) + 1)) (y : Y),
        (PUY' (eCard j, y)).toReal = (PUY_raw (j, y)).toReal := fun j y ↦ by
      dsimp only [PUY']; rw [PMF.map_apply, tsum_eq_single (j, y)]
      · simp
      · intro ⟨j', y'⟩ hne
        simp only [Prod.mk.injEq, ite_eq_right_iff, and_imp]
        intro hj hy
        exact absurd (Prod.ext (eCard.injective hj).symm hy.symm) hne
    have hsum_eq :
        (∑ w : Fin (Fintype.card Y) × X × Y,
          if P' w = 0 then 0 else
            (P' w).toReal * (2 : ℝ) ^ (-oohamaTau P P' μ α w.1 w.2.1 w.2.2)) =
        ∑ w : Fin m × X × Y,
          if Phat w = 0 then 0 else
            (Phat w).toReal * (2 : ℝ) ^ (-oohamaTau P Phat μ α w.1 w.2.1 w.2.2) := by
      rw [h_sum_eval PUY' hPUY'_snd hsuppY', h_sum_eval PUY rfl hsuppY, ← eCard.sum_comp]
      calc
        ∑ j : Fin ((Fintype.card Y - 1) + 1),
            (PUY'.map Prod.fst (eCard j)).toReal *
              g 0 (fun y ↦ if (PUY'.map Prod.fst (eCard j)).toReal = 0 then 0 else
                (PUY' (eCard j, y)).toReal / (PUY'.map Prod.fst (eCard j)).toReal)
          = ∑ j : Fin ((Fintype.card Y - 1) + 1),
              (PUY_raw.map Prod.fst j).toReal *
                g 0 (fun y ↦ if (PUY_raw.map Prod.fst j).toReal = 0 then 0 else
                  (PUY_raw (j, y)).toReal / (PUY_raw.map Prod.fst j).toReal) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp_rw [hPUY'_fst j, hPUY'_apply j]
        _ = ∑ u : Fin m, (PUY.map Prod.fst u).toReal *
              g 0 (fun y ↦ if (PUY.map Prod.fst u).toReal = 0 then 0 else
                (PUY (u, y)).toReal / (PUY.map Prod.fst u).toReal) := hg_eq 0
    refine ⟨P', oohamaLiftPMF_admissible PUY' P hsuppY', ?_⟩
    rw [oohamaOmega_def, oohamaOmega_def, hsum_eq]

private lemma exists_oohamaAdmissible {X Y : Type*} [Finite X] [Fintype Y]
    (P : PMF (X × Y)) :
    ∃ PUXY : PMF (Fin (Fintype.card Y) × X × Y), IsOohamaAdmissible P PUXY := by
  let _ := Fintype.ofFinite X
  obtain ⟨w₀, _⟩ := P.support_nonempty
  have : Nonempty Y := ⟨w₀.2⟩
  let i₀ : Fin (Fintype.card Y) := ⟨0, Fintype.card_pos⟩
  let PUY₀ : PMF (Fin (Fintype.card Y) × Y) := (P.map Prod.snd).map fun y ↦ (i₀, y)
  have hPUY₀_snd : PUY₀.map Prod.snd = P.map Prod.snd := by
    dsimp only [PUY₀]; rw [PMF.map_comp]; exact PMF.map_id (P.map Prod.snd)
  have hsuppY₀ : ∀ y : Y, (PUY₀.map Prod.snd) y ≠ 0 → (P.map Prod.snd) y ≠ 0 := by
    intro y hy; rwa [hPUY₀_snd] at hy
  exact ⟨oohamaLiftPMF PUY₀ P hsuppY₀, oohamaLiftPMF_admissible PUY₀ P hsuppY₀⟩

private lemma oohamaOmega_bddBelow {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PMF (X × Y)) (μ α : ℝ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    BddBelow {v : ℝ | ∃ (PUXY : PMF (Fin (Fintype.card Y) × X × Y)),
      IsOohamaAdmissible P PUXY ∧ v = oohamaOmega P PUXY μ α} := by
  classical
  refine ⟨-Real.logb 2 (Fintype.card (Fin (Fintype.card Y) × X × Y) : ℝ), ?_⟩
  rintro v ⟨PUXY, hadm, rfl⟩
  have hterm_le : ∀ w : Fin (Fintype.card Y) × X × Y,
      (if PUXY w = 0 then 0 else
        (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2)) ≤ 1 := by
    intro w
    by_cases hw0 : PUXY w = 0
    · simp only [hw0, ↓reduceIte, zero_le_one]
    · simp only [hw0, ↓reduceIte]
      have hq_pos : 0 < (PUXY w).toReal := ENNReal.toReal_pos hw0 (PMF.apply_ne_top _ _)
      have hq_le1 : (PUXY w).toReal ≤ 1 := pmf_toReal_le_one PUXY w
      have hptY_ne : (PUXY.map fun z ↦ z.2.2) w.2.2 ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨w, by simp only [↓reduceIte]; exact hw0⟩
      have hptY_pos : 0 < ((PUXY.map fun z ↦ z.2.2) w.2.2).toReal :=
        ENNReal.toReal_pos hptY_ne (PMF.apply_ne_top _ _)
      have hq_le_ptY : (PUXY w).toReal ≤ ((PUXY.map fun z ↦ z.2.2) w.2.2).toReal := by
        rw [toReal_map_apply_eq_sum]
        refine le_trans (by simp only [↓reduceIte, le_rfl]) (Finset.single_le_sum
          (f := fun z ↦ if z.2.2 = w.2.2 then (PUXY z).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ w))
      have hpy_ne : (P.map Prod.snd) w.2.2 ≠ 0 := hadm.2.1 w.2.2 hptY_ne
      have hpY_pos : 0 < (P.map Prod.snd w.2.2).toReal :=
        ENNReal.toReal_pos hpy_ne (PMF.apply_ne_top _ _)
      have hpY_le1 : (P.map Prod.snd w.2.2).toReal ≤ 1 :=
        pmf_toReal_le_one (P.map Prod.snd) w.2.2
      have hptU_ne : (PUXY.map Prod.fst) w.1 ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨w, by simp only [↓reduceIte]; exact hw0⟩
      have hptU_pos : 0 < ((PUXY.map Prod.fst) w.1).toReal :=
        ENNReal.toReal_pos hptU_ne (PMF.apply_ne_top _ _)
      have hptU_le1 : ((PUXY.map Prod.fst) w.1).toReal ≤ 1 :=
        pmf_toReal_le_one (PUXY.map Prod.fst) w.1
      have hptUY_ne : (PUXY.map fun z ↦ (z.1, z.2.2)) (w.1, w.2.2) ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨w, by simp only [↓reduceIte]; exact hw0⟩
      have hptUY_pos : 0 < ((PUXY.map fun z ↦ (z.1, z.2.2)) (w.1, w.2.2)).toReal :=
        ENNReal.toReal_pos hptUY_ne (PMF.apply_ne_top _ _)
      have hq_le_ptUY : (PUXY w).toReal ≤
          ((PUXY.map fun z ↦ (z.1, z.2.2)) (w.1, w.2.2)).toReal := by
        rw [toReal_map_apply_eq_sum]
        refine le_trans (by simp only [↓reduceIte, le_rfl]) (Finset.single_le_sum (f := fun z ↦
            if (z.1, z.2.2) = (w.1, w.2.2) then (PUXY z).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ w))
      have hptUX_ne : (PUXY.map fun z ↦ (z.1, z.2.1)) (w.1, w.2.1) ≠ 0 := by
        rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff]; push Not
        exact ⟨w, by simp only [↓reduceIte]; exact hw0⟩
      have hptUX_pos : 0 < ((PUXY.map fun z ↦ (z.1, z.2.1)) (w.1, w.2.1)).toReal :=
        ENNReal.toReal_pos hptUX_ne (PMF.apply_ne_top _ _)
      have hptUX_le_ptU : ((PUXY.map fun z ↦ (z.1, z.2.1)) (w.1, w.2.1)).toReal ≤
          ((PUXY.map Prod.fst) w.1).toReal := by
        have hcomp : PUXY.map Prod.fst = (PUXY.map fun z ↦ (z.1, z.2.1)).map Prod.fst := by
          rw [PMF.map_comp]; rfl
        rw [hcomp]
        have h_rhs : ((PUXY.map fun z ↦ (z.1, z.2.1)).map Prod.fst w.1).toReal =
            ∑ z : Fin (Fintype.card Y) × X,
              if z.1 = w.1 then ((PUXY.map fun z ↦ (z.1, z.2.1)) z).toReal else 0 :=
          toReal_map_apply_eq_sum (PUXY.map fun z ↦ (z.1, z.2.1)) Prod.fst w.1
        rw [h_rhs]
        exact le_trans (by simp only [↓reduceIte, le_rfl]) (Finset.single_le_sum (f := fun z ↦
            if z.1 = w.1 then ((PUXY.map fun z ↦ (z.1, z.2.1)) z).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ (w.1, w.2.1)))
      let q := (PUXY w).toReal
      let ptY := ((PUXY.map fun z ↦ z.2.2) w.2.2).toReal
      let ptU := ((PUXY.map Prod.fst) w.1).toReal
      let ptUY := ((PUXY.map fun z ↦ (z.1, z.2.2)) (w.1, w.2.2)).toReal
      let ptUX := ((PUXY.map fun z ↦ (z.1, z.2.1)) (w.1, w.2.1)).toReal
      let pY := (P.map Prod.snd w.2.2).toReal
      have htau_rew : -oohamaTau P PUXY μ α w.1 w.2.1 w.2.2 =
          (1 - α) * Real.logb 2 (pY / ptY) +
          (-(α * μ)) * Real.logb 2 ((ptUY / ptU) / pY) +
          (α * (1 - μ)) * Real.logb 2 (ptUX / ptU) := by
        rw [oohamaTau_def]
        change -((1 - α) * Real.logb 2 (ptY / pY) +
            α * (μ * Real.logb 2 ((ptUY / ptU) / pY) +
              (1 - μ) * Real.logb 2 (1 / (ptUX / ptU)))) = _
        rw [one_div, Real.logb_inv, Real.logb_div hptY_pos.ne' hpY_pos.ne',
          Real.logb_div hpY_pos.ne' hptY_pos.ne']
        ring
      have hpow1 : (2 : ℝ) ^ ((1 - α) * Real.logb 2 (pY / ptY)) = (pY / ptY) ^ (1 - α) := by
        rw [mul_comm, Real.rpow_mul zero_le_two,
          Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hpY_pos hptY_pos)]
      have hpow2 : (2 : ℝ) ^ ((-(α * μ)) * Real.logb 2 ((ptUY / ptU) / pY)) =
          ((pY * ptU) / ptUY) ^ (α * μ) := by
        rw [mul_comm, Real.rpow_mul zero_le_two,
          Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos (div_pos hptUY_pos hptU_pos) hpY_pos),
          Real.rpow_neg (div_pos (div_pos hptUY_pos hptU_pos) hpY_pos).le,
          ← Real.inv_rpow (div_pos (div_pos hptUY_pos hptU_pos) hpY_pos).le,
          inv_div, div_div_eq_mul_div]
      have hpow3 : (2 : ℝ) ^ ((α * (1 - μ)) * Real.logb 2 (ptUX / ptU)) =
          (ptUX / ptU) ^ (α * (1 - μ)) := by
        rw [mul_comm, Real.rpow_mul zero_le_two,
          Real.rpow_logb zero_lt_two one_lt_two.ne' (div_pos hptUX_pos hptU_pos)]
      have hq_split : q = q ^ (1 - α) * q ^ (α * μ) * q ^ (α * (1 - μ)) := by
        rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
        have hexp : (1 - α) + α * μ + α * (1 - μ) = 1 := by ring
        rw [hexp, Real.rpow_one]
      have hf1_nn : 0 ≤ q ^ (1 - α) * (pY / ptY) ^ (1 - α) :=
        mul_nonneg (Real.rpow_nonneg hq_pos.le _) (Real.rpow_nonneg (div_pos hpY_pos hptY_pos).le _)
      have hf1 : q ^ (1 - α) * (pY / ptY) ^ (1 - α) ≤ 1 := by
        rw [← Real.mul_rpow hq_pos.le (div_pos hpY_pos hptY_pos).le]
        refine Real.rpow_le_one (mul_nonneg hq_pos.le (div_pos hpY_pos hptY_pos).le) ?_
          (sub_nonneg.mpr hα.2)
        rw [mul_div_assoc']
        exact div_le_one_of_le₀
          ((mul_le_of_le_one_right hq_pos.le hpY_le1).trans hq_le_ptY) hptY_pos.le
      have hf2_nn : 0 ≤ q ^ (α * μ) * ((pY * ptU) / ptUY) ^ (α * μ) :=
        mul_nonneg (Real.rpow_nonneg hq_pos.le _)
          (Real.rpow_nonneg (div_pos (mul_pos hpY_pos hptU_pos) hptUY_pos).le _)
      have hf2 : q ^ (α * μ) * ((pY * ptU) / ptUY) ^ (α * μ) ≤ 1 := by
        rw [← Real.mul_rpow hq_pos.le (div_pos (mul_pos hpY_pos hptU_pos) hptUY_pos).le]
        refine Real.rpow_le_one
          (mul_nonneg hq_pos.le (div_pos (mul_pos hpY_pos hptU_pos) hptUY_pos).le) ?_
          (mul_nonneg hα.1 hμ.1)
        rw [mul_div_assoc']
        have hpy_ptu_le1 : pY * ptU ≤ 1 :=
          (mul_le_mul hpY_le1 hptU_le1 ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul 1)
        exact div_le_one_of_le₀
          ((mul_le_of_le_one_right hq_pos.le hpy_ptu_le1).trans hq_le_ptUY) hptUY_pos.le
      have hf3_nn : 0 ≤ q ^ (α * (1 - μ)) * (ptUX / ptU) ^ (α * (1 - μ)) :=
        mul_nonneg (Real.rpow_nonneg hq_pos.le _)
          (Real.rpow_nonneg (div_pos hptUX_pos hptU_pos).le _)
      have hf3 : q ^ (α * (1 - μ)) * (ptUX / ptU) ^ (α * (1 - μ)) ≤ 1 := by
        rw [← Real.mul_rpow hq_pos.le (div_pos hptUX_pos hptU_pos).le]
        have hprod3_le1 : q * (ptUX / ptU) ≤ 1 :=
          (mul_le_mul hq_le1 ((div_le_one hptU_pos).mpr hptUX_le_ptU)
            (div_pos hptUX_pos hptU_pos).le zero_le_one).trans_eq (one_mul 1)
        exact Real.rpow_le_one (mul_nonneg hq_pos.le (div_pos hptUX_pos hptU_pos).le)
          hprod3_le1 (mul_nonneg hα.1 (sub_nonneg.mpr hμ.2))
      have hprod_eq : q * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2) =
          (q ^ (1 - α) * (pY / ptY) ^ (1 - α)) *
          (q ^ (α * μ) * ((pY * ptU) / ptUY) ^ (α * μ)) *
          (q ^ (α * (1 - μ)) * (ptUX / ptU) ^ (α * (1 - μ))) := by
        rw [htau_rew, Real.rpow_add zero_lt_two, Real.rpow_add zero_lt_two, hpow1, hpow2, hpow3]
        conv_lhs => rw [hq_split]
        ring
      rw [show (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2) =
          q * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2) from rfl, hprod_eq]
      have hf12 : (q ^ (1 - α) * (pY / ptY) ^ (1 - α)) *
          (q ^ (α * μ) * ((pY * ptU) / ptUY) ^ (α * μ)) ≤ 1 :=
        (mul_le_mul hf1 hf2 hf2_nn zero_le_one).trans_eq (one_mul 1)
      exact (mul_le_mul hf12 hf3 hf3_nn zero_le_one).trans_eq (one_mul 1)
  have hsum_le : (∑ w : Fin (Fintype.card Y) × X × Y, if PUXY w = 0 then 0 else
      (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2)) ≤
      (Fintype.card (Fin (Fintype.card Y) × X × Y) : ℝ) := by
    calc
      ∑ w : Fin (Fintype.card Y) × X × Y, (if PUXY w = 0 then 0 else
          (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2))
        ≤ ∑ _ : Fin (Fintype.card Y) × X × Y, (1 : ℝ) :=
            Finset.sum_le_sum fun w _ ↦ hterm_le w
      _ = (Fintype.card (Fin (Fintype.card Y) × X × Y) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hsum_pos : 0 < ∑ w : Fin (Fintype.card Y) × X × Y, if PUXY w = 0 then 0 else
      (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2) := by
    obtain ⟨w₁, hw₁⟩ := PUXY.support_nonempty
    have hne₁ : PUXY w₁ ≠ 0 := hw₁
    have hp₁ : 0 < (PUXY w₁).toReal := ENNReal.toReal_pos hw₁ (PMF.apply_ne_top _ _)
    refine lt_of_lt_of_le
      (by simp only [hne₁, ↓reduceIte]; exact mul_pos hp₁ (Real.rpow_pos_of_pos zero_lt_two _))
      (Finset.single_le_sum (f := fun w ↦ if PUXY w = 0 then 0 else
        (PUXY w).toReal * (2 : ℝ) ^ (-oohamaTau P PUXY μ α w.1 w.2.1 w.2.2))
        (fun w _ ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg zero_le_two _))
        (Finset.mem_univ w₁))
  rw [oohamaOmega_def, neg_le_neg_iff]
  exact (Real.logb_le_logb one_lt_two hsum_pos (lt_of_lt_of_le hsum_pos hsum_le)).mpr hsum_le

/-- **Proposition 4**, Part 1 (Section IV, `main.tex:466–485`):
for any source `P : PMF (X × Y)` and rates `0 ≤ R₁` and `R₂ : ℝ`, Oohama's strong converse
lower bound is at most Takeuchi–Watanabe's single-letter strong converse exponent:
$$F_{\mathrm{o}}(R_1, R_2 \mid P_{XY}) \le F(R_1, R_2 \mid P_{XY}).$$ -/
theorem oohamaExp_le_wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    {R₁ : ℝ} (hR₁ : 0 ≤ R₁) (R₂ : ℝ) (P : PMF (X × Y)) :
    oohamaExp R₁ R₂ P ≤ wakStrongConverseExp R₁ R₂ P := by
  classical
  rw [oohamaExp_def]
  refine csSup_le
    ⟨oohamaObj P R₁ R₂ 0 0, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨μ, α, hμ, hα, rfl⟩
  let m := Fintype.card X * Fintype.card Y + 2
  have hm_pos : 0 < m := by omega
  obtain ⟨xy₀, hxy₀⟩ := P.support_nonempty
  have : Nonempty X := ⟨xy₀.1⟩
  have : Nonempty Y := ⟨xy₀.2⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let P_det : PMF (Fin m × X × Y) := PMF.pure (⟨0, hm_pos⟩, xy₀)
  have hne : {v : ℝ | ∃ (PUXY : PMF (Fin m × X × Y)),
      (∀ (x : X) (y : Y), (PUXY.map Prod.snd) (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
      condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ ∧
      v = wakStrongConverseObj PUXY P R₂}.Nonempty := by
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
      exact h0.trans hR₁
  rw [wakStrongConverseExp_def]
  refine le_csInf hne ?_
  rintro _ ⟨PUXY, hsupp, hHXU, rfl⟩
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
  have hvar := oohama_variational_upper P PUXY R₁ R₂ μ α hμ hα hsupp hHXU
  have hsuppY' : ∀ y : Y, ((PUXY.map fun w ↦ (w.1, w.2.2)).map Prod.snd) y ≠ 0 →
      (P.map Prod.snd) y ≠ 0 := hsuppY
  obtain ⟨PUXY', hadm', homega_le⟩ :=
    oohama_card_reduce P (PUXY.map fun w ↦ (w.1, w.2.2)) μ α hμ hα hsuppY'
  have hcap_le : oohamaCapOmega P μ α ≤ oohamaOmega P PUXY' μ α :=
    csInf_le (oohamaOmega_bddBelow P μ α hμ hα) ⟨PUXY', hadm', rfl⟩
  have hden_pos : 0 < 2 + α * (1 - μ) := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
  rw [oohamaObj_def, div_le_iff₀ hden_pos]
  linarith [hcap_le, homega_le, hvar]

/-- **Proposition 4**, Part 2 (Eq. (15), `main.tex:483`):
for any block length `n ≥ 1` and any WAK code `C : WAKCode X Y n M₁ M₂` of positive sizes
satisfying `M₁ ≤ 2^(n * R₁)` and `M₂ ≤ 2^(n * R₂)`,
$$P_{\mathrm{c}}(C \mid P_{X^n Y^n}) \le 5 \cdot 2^{-n F_{\mathrm{o}}(R_1, R_2 \mid P_{XY})}.$$ -/
theorem wakCorrectProb_le_five_mul_oohamaBound {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {n M₁ M₂ : ℕ} (hn : 1 ≤ n) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    {R₁ R₂ : ℝ} (hM₁_rate : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁))
    (hM₂_rate : (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂))
    (P : PMF (X × Y)) (C : WAKCode X Y n M₁ M₂) :
    wakCorrectProb P C ≤ 5 * (2 : ℝ) ^ (-(n : ℝ) * oohamaExp R₁ R₂ P) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hR₁ : 0 ≤ R₁ := by
    by_contra hlt
    push Not at hlt
    have hlt2 : (2 : ℝ) ^ ((n : ℝ) * R₁) < 1 :=
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_neg_of_pos_of_neg hn_pos hlt)).trans_eq
        (Real.rpow_zero 2)
    have h1 : (1 : ℝ) ≤ (M₁ : ℝ) := Nat.one_le_cast.mpr hM₁
    linarith
  have hR₂ : 0 ≤ R₂ := by
    by_contra hlt
    push Not at hlt
    have hlt2 : (2 : ℝ) ^ ((n : ℝ) * R₂) < 1 :=
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_neg_of_pos_of_neg hn_pos hlt)).trans_eq
        (Real.rpow_zero 2)
    have h1 : (1 : ℝ) ≤ (M₂ : ℝ) := Nat.one_le_cast.mpr hM₂
    linarith
  have h1 := wakCorrectProb_le_exp_neg_mul_wakStrongConverseExp
    hn hM₁ hM₂ hR₁ hR₂ hM₁_rate hM₂_rate P C
  have h2 : -(n : ℝ) * wakStrongConverseExp R₁ R₂ P ≤ -(n : ℝ) * oohamaExp R₁ R₂ P :=
    mul_le_mul_of_nonpos_left (oohamaExp_le_wakStrongConverseExp hR₁ R₂ P)
      (neg_nonpos.mpr hn_pos.le)
  have h3 : (2 : ℝ) ^ (-(n : ℝ) * wakStrongConverseExp R₁ R₂ P) ≤
      (2 : ℝ) ^ (-(n : ℝ) * oohamaExp R₁ R₂ P) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two h2
  have h4 : (2 : ℝ) ^ (-(n : ℝ) * oohamaExp R₁ R₂ P) ≤
      5 * (2 : ℝ) ^ (-(n : ℝ) * oohamaExp R₁ R₂ P) :=
    le_mul_of_one_le_left (Real.rpow_pos_of_pos zero_lt_two _).le (by norm_num)
  exact h1.trans (h3.trans h4)

/-! ### Single-User Specializations (Corollaries 5 & 6) -/

private lemma oohamaCapOmega_singleUser {X Y : Type*} [Fintype X] [Fintype Y] [Subsingleton Y]
    (P : PMF (X × Y)) (μ α : ℝ) :
    oohamaCapOmega P μ α = singleUserOohamaOmega (P.map Prod.fst) μ α := by
  classical
  obtain ⟨w₀, _⟩ := P.support_nonempty
  have hcardY : Fintype.card Y = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨w₀.2, fun y ↦ Subsingleton.elim y w₀.2⟩
  have : Subsingleton (Fin (Fintype.card Y)) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  let u₀ : Fin (Fintype.card Y) := ⟨0, by omega⟩
  have h_eq : ∀ PUXY : PMF (Fin (Fintype.card Y) × X × Y), IsOohamaAdmissible P PUXY →
      oohamaOmega P PUXY μ α = singleUserOohamaOmega (P.map Prod.fst) μ α := by
    intro PUXY hadm
    have hpY : ∀ y : Y, (P.map Prod.snd y).toReal = 1 := fun y ↦ by
      have h1 : (P.map Prod.snd y).toReal = ∑ y' : Y, (P.map Prod.snd y').toReal :=
        (Fintype.sum_subsingleton (fun y' ↦ (P.map Prod.snd y').toReal) y).symm
      rw [h1, (P.map Prod.snd).sum_toReal_eq_one]
    have hptY : ∀ y : Y, ((PUXY.map fun w ↦ w.2.2) y).toReal = 1 := fun y ↦ by
      have h1 : ((PUXY.map fun w ↦ w.2.2) y).toReal =
          ∑ y' : Y, ((PUXY.map fun w ↦ w.2.2) y').toReal :=
        (Fintype.sum_subsingleton (fun y' ↦ ((PUXY.map fun w ↦ w.2.2) y').toReal) y).symm
      rw [h1, (PUXY.map fun w ↦ w.2.2).sum_toReal_eq_one]
    have hptU : ∀ u : Fin (Fintype.card Y), ((PUXY.map Prod.fst) u).toReal = 1 := fun u ↦ by
      have h1 : ((PUXY.map Prod.fst) u).toReal = ∑ u', ((PUXY.map Prod.fst) u').toReal :=
        (Fintype.sum_subsingleton (fun u' ↦ ((PUXY.map Prod.fst) u').toReal) u).symm
      rw [h1, (PUXY.map Prod.fst).sum_toReal_eq_one]
    have hptUY : ∀ u y, ((PUXY.map fun w ↦ (w.1, w.2.2)) (u, y)).toReal = 1 := fun u y ↦ by
      have h1 : ((PUXY.map fun w ↦ (w.1, w.2.2)) (u, y)).toReal =
          ∑ p : Fin (Fintype.card Y) × Y, ((PUXY.map fun w ↦ (w.1, w.2.2)) p).toReal :=
        (Fintype.sum_subsingleton (fun p ↦ ((PUXY.map fun w ↦ (w.1, w.2.2)) p).toReal) (u, y)).symm
      rw [h1, (PUXY.map fun w ↦ (w.1, w.2.2)).sum_toReal_eq_one]
    have hPX_eq : ∀ x : X, (P.map Prod.fst x).toReal = (P (x, w₀.2)).toReal := fun x ↦ by
      rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_subsingleton _ w₀.2]; simp
      · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx']
      · intro h; exact absurd (Finset.mem_univ x) h
    have hPUXY_eq : ∀ u x y, (PUXY (u, x, y)).toReal = (P.map Prod.fst x).toReal := fun u x y ↦ by
      have hmarg : ((PUXY.map Prod.snd) (x, y)).toReal = (PUXY (u, x, y)).toReal := by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Fintype.sum_subsingleton _ u]
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single x]
        · rw [Fintype.sum_subsingleton _ y]; simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun y' _ ↦ ?_; simp [hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      have hadm_xy := hadm.2.2 x y
      rw [hpY y, hptY y, mul_one, mul_one, hmarg] at hadm_xy
      rw [hadm_xy, hPX_eq, Subsingleton.elim y w₀.2]
    have hptUX_eq : ∀ u x,
        ((PUXY.map fun w ↦ (w.1, w.2.1)) (u, x)).toReal = (P.map Prod.fst x).toReal := fun u x ↦ by
      rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Fintype.sum_subsingleton _ u]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_subsingleton _ w₀.2]
        simp [hPUXY_eq u x w₀.2]
      · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx']
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [oohamaOmega_def, singleUserOohamaOmega_def]
    congr 2
    rw [Fintype.sum_prod_type, Fintype.sum_subsingleton _ u₀]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_subsingleton _ w₀.2]
    have h_nz : PUXY (u₀, x, w₀.2) ≠ 0 ↔ P.map Prod.fst x ≠ 0 := by
      have h_tr : (PUXY (u₀, x, w₀.2)).toReal = (P.map Prod.fst x).toReal := hPUXY_eq u₀ x w₀.2
      have h1 : (PUXY (u₀, x, w₀.2)).toReal = 0 ↔ PUXY (u₀, x, w₀.2) = 0 := by
        rw [ENNReal.toReal_eq_zero_iff]
        exact ⟨fun h ↦ h.resolve_right (PMF.apply_ne_top _ _), fun h ↦ Or.inl h⟩
      have h2 : (P.map Prod.fst x).toReal = 0 ↔ P.map Prod.fst x = 0 := by
        rw [ENNReal.toReal_eq_zero_iff]
        exact ⟨fun h ↦ h.resolve_right (PMF.apply_ne_top _ _), fun h ↦ Or.inl h⟩
      rw [ne_eq, ne_eq, ← h1, ← h2, h_tr]
    by_cases hx0 : P.map Prod.fst x = 0
    · have hu0 : PUXY (u₀, x, w₀.2) = 0 := by
        by_contra hne
        exact (h_nz.mp hne) hx0
      simp [hx0, hu0]
    · have hu_ne : PUXY (u₀, x, w₀.2) ≠ 0 := h_nz.mpr hx0
      simp only [hx0, hu_ne, ↓reduceIte]
      have htau : oohamaTau P PUXY μ α u₀ x w₀.2 =
          singleUserOohamaTau (P.map Prod.fst) μ α x := by
        rw [oohamaTau_def, singleUserOohamaTau_def, hpY w₀.2, hptY w₀.2, hptU u₀, hptUY u₀ w₀.2,
          hptUX_eq u₀ x]
        simp only [Real.logb_one, mul_zero, zero_add, div_one, one_div]
        ring
      rw [htau, hPUXY_eq u₀ x w₀.2]
  obtain ⟨PUXY₀, hadm₀⟩ := exists_oohamaAdmissible P
  rw [oohamaCapOmega_def]
  refine le_antisymm ?_ ?_
  · have hbdd : BddBelow {v : ℝ | ∃ (PUXY : PMF (Fin (Fintype.card Y) × X × Y)),
        IsOohamaAdmissible P PUXY ∧ v = oohamaOmega P PUXY μ α} := by
      refine ⟨singleUserOohamaOmega (P.map Prod.fst) μ α, ?_⟩
      rintro v ⟨Q, hQ, rfl⟩; exact (h_eq Q hQ).ge
    exact (csInf_le hbdd ⟨PUXY₀, hadm₀, rfl⟩).trans_eq (h_eq PUXY₀ hadm₀)
  · refine le_csInf ⟨oohamaOmega P PUXY₀ μ α, PUXY₀, hadm₀, rfl⟩ ?_
    rintro v ⟨Q, hQ, rfl⟩
    exact (h_eq Q hQ).ge

/-- **Corollary 5** (Eq. (16), `main.tex:512`):
when $|\mathcal{Y}| = 1$ (`Subsingleton Y`) and $R_2 \ge 0$, Oohama's lower bound reduces to the
single-user Oohama bound:
$$F_{\mathrm{o}}(R_1, R_2 \mid P_{XY}) = \hat F_{\mathrm{o}}(R_1 \mid P_X).$$ -/
theorem oohamaExp_eq_singleUserOohamaExp {X Y : Type*} [Fintype X] [Fintype Y] [Subsingleton Y]
    (R₁ : ℝ) {R₂ : ℝ} (hR₂ : 0 ≤ R₂) (P : PMF (X × Y)) :
    oohamaExp R₁ R₂ P = singleUserOohamaExp R₁ (P.map Prod.fst) := by
  classical
  have hobj_eq : ∀ μ α : ℝ,
      oohamaObj P R₁ R₂ μ α =
        singleUserOohamaObj (P.map Prod.fst) R₁ μ α -
          α * μ * R₂ / (2 + α * (1 - μ)) := fun μ α ↦ by
    rw [oohamaObj_def, singleUserOohamaObj_def, oohamaCapOmega_singleUser P μ α]
    ring
  have hzero_eq : ∀ μ α : ℝ,
      oohamaObj P R₁ R₂ 0 (α * (1 - μ)) = singleUserOohamaObj (P.map Prod.fst) R₁ μ α :=
    fun μ α ↦ by
      rw [hobj_eq]; simp only [mul_zero, zero_mul, zero_div, sub_zero, singleUserOohamaObj_def,
        singleUserOohamaOmega_def]
      have htau : ∀ x : X,
          singleUserOohamaTau (P.map Prod.fst) 0 (α * (1 - μ)) x =
            singleUserOohamaTau (P.map Prod.fst) μ α x := fun x ↦ by
        simp [singleUserOohamaTau_def]
      simp_rw [htau]
      ring_nf
  obtain ⟨x₀, hx₀⟩ := (P.map Prod.fst).support_nonempty
  have hp₀ : 0 < ((P.map Prod.fst) x₀).toReal := ENNReal.toReal_pos hx₀ (PMF.apply_ne_top _ _)
  have hp₀_le : ((P.map Prod.fst) x₀).toReal ≤ 1 :=
    (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg)
      (Finset.mem_univ x₀)).trans_eq (P.map Prod.fst).sum_toReal_eq_one
  let B : ℝ := (-Real.logb 2 (((P.map Prod.fst) x₀).toReal ^ 2) + max 0 (-R₁)) / 2
  have hobj_le_B : ∀ μ α : ℝ, μ ∈ Set.Icc (0 : ℝ) 1 → α ∈ Set.Icc (0 : ℝ) 1 →
      singleUserOohamaObj (P.map Prod.fst) R₁ μ α ≤ B := fun μ α hμ hα ↦ by
    have hsum_ge : ((P.map Prod.fst) x₀).toReal ^ 2 ≤
        ∑ x : X, if (P.map Prod.fst) x = 0 then 0 else
          ((P.map Prod.fst) x).toReal *
            (2 : ℝ) ^ (-singleUserOohamaTau (P.map Prod.fst) μ α x) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun x ↦ if (P.map Prod.fst) x = 0 then 0 else
          ((P.map Prod.fst) x).toReal *
            (2 : ℝ) ^ (-singleUserOohamaTau (P.map Prod.fst) μ α x))
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ x₀))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx₀]
      rw [singleUserOohamaTau_def, one_div, Real.logb_inv, mul_neg, neg_neg,
        mul_comm (α * (1 - μ)), Real.rpow_mul zero_le_two,
        Real.rpow_logb zero_lt_two one_lt_two.ne' hp₀, sq]
      have hrpow_le : ((P.map Prod.fst) x₀).toReal ^ (1 : ℝ) ≤
          ((P.map Prod.fst) x₀).toReal ^ (α * (1 - μ)) :=
        Real.rpow_le_rpow_of_exponent_ge hp₀ hp₀_le (by nlinarith [hμ.1, hμ.2, hα.1, hα.2])
      rw [Real.rpow_one] at hrpow_le
      exact mul_le_mul_of_nonneg_left hrpow_le hp₀.le
    have homega_le : singleUserOohamaOmega (P.map Prod.fst) μ α ≤
        -Real.logb 2 (((P.map Prod.fst) x₀).toReal ^ 2) := by
      rw [singleUserOohamaOmega_def, neg_le_neg_iff]
      exact (Real.logb_le_logb one_lt_two (pow_pos hp₀ 2)
        (lt_of_lt_of_le (pow_pos hp₀ 2) hsum_ge)).mpr hsum_ge
    have hrate_le : -α * (1 - μ) * R₁ ≤ max 0 (-R₁) := by
      have h01 : 0 ≤ α * (1 - μ) := mul_nonneg hα.1 (sub_nonneg.mpr hμ.2)
      have h10 : α * (1 - μ) ≤ 1 := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
      calc
        -α * (1 - μ) * R₁ = α * (1 - μ) * (-R₁) := by ring
        _ ≤ α * (1 - μ) * max 0 (-R₁) := mul_le_mul_of_nonneg_left (le_max_right 0 (-R₁)) h01
        _ ≤ 1 * max 0 (-R₁) := mul_le_mul_of_nonneg_right h10 (le_max_left 0 (-R₁))
        _ = max 0 (-R₁) := one_mul _
    have hnum_nn : 0 ≤ -Real.logb 2 (((P.map Prod.fst) x₀).toReal ^ 2) + max 0 (-R₁) := by
      have hpow_le1 : ((P.map Prod.fst) x₀).toReal ^ 2 ≤ 1 :=
        pow_le_one₀ hp₀.le hp₀_le
      have hlog_nonpos : Real.logb 2 (((P.map Prod.fst) x₀).toReal ^ 2) ≤ 0 :=
        Real.logb_nonpos one_lt_two (pow_pos hp₀ 2).le hpow_le1
      linarith [le_max_left (0 : ℝ) (-R₁)]
    have hden_ge2 : (2 : ℝ) ≤ 2 + α * (1 - μ) := by nlinarith [hμ.1, hμ.2, hα.1, hα.2]
    rw [singleUserOohamaObj_def]
    calc
      (singleUserOohamaOmega (P.map Prod.fst) μ α - α * (1 - μ) * R₁) / (2 + α * (1 - μ))
        ≤ (-Real.logb 2 (((P.map Prod.fst) x₀).toReal ^ 2) + max 0 (-R₁)) /
            (2 + α * (1 - μ)) :=
          div_le_div_of_nonneg_right (by linarith [homega_le, hrate_le]) (by linarith)
      _ ≤ (-Real.logb 2 (((P.map Prod.fst) x₀).toReal ^ 2) + max 0 (-R₁)) / 2 :=
          div_le_div_of_nonneg_left hnum_nn zero_lt_two hden_ge2
  have hbdd_single : BddAbove {v : ℝ | ∃ (μ : ℝ) (α : ℝ),
      μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        v = singleUserOohamaObj (P.map Prod.fst) R₁ μ α} := by
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, α, hμ, hα, rfl⟩
    exact hobj_le_B μ α hμ hα
  have hbdd_oohama : BddAbove {v : ℝ | ∃ (μ : ℝ) (α : ℝ),
      μ ∈ Set.Icc (0 : ℝ) 1 ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        v = oohamaObj P R₁ R₂ μ α} := by
    refine ⟨B, ?_⟩
    rintro _ ⟨μ, α, hμ, hα, rfl⟩
    rw [hobj_eq]
    have hsub_nn : 0 ≤ α * μ * R₂ / (2 + α * (1 - μ)) :=
      div_nonneg (mul_nonneg (mul_nonneg hα.1 hμ.1) hR₂) (by nlinarith [hμ.1, hμ.2, hα.1, hα.2])
    linarith [hobj_le_B μ α hμ hα]
  rw [oohamaExp_def, singleUserOohamaExp_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨oohamaObj P R₁ R₂ 0 0, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, rfl⟩
      ?_
    rintro _ ⟨μ, α, hμ, hα, rfl⟩
    rw [hobj_eq]
    have hsub_nn : 0 ≤ α * μ * R₂ / (2 + α * (1 - μ)) :=
      div_nonneg (mul_nonneg (mul_nonneg hα.1 hμ.1) hR₂) (by nlinarith [hμ.1, hμ.2, hα.1, hα.2])
    exact (sub_le_self _ hsub_nn).trans (le_csSup hbdd_single ⟨μ, α, hμ, hα, rfl⟩)
  · refine csSup_le ⟨singleUserOohamaObj (P.map Prod.fst) R₁ 0 0, 0, 0,
        ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
    rintro _ ⟨μ, α, hμ, hα, rfl⟩
    rw [← hzero_eq μ α]
    exact le_csSup hbdd_oohama ⟨0, α * (1 - μ), ⟨le_rfl, zero_le_one⟩,
      ⟨mul_nonneg hα.1 (sub_nonneg.mpr hμ.2), by nlinarith [hμ.1, hμ.2, hα.1, hα.2]⟩, rfl⟩

/-- **Corollary 6**, Part 1 (Eq. (18), `main.tex:526`):
when $|\mathcal{Y}| = 1$ (`Subsingleton Y`) and $R_1, R_2 \ge 0$, Takeuchi–Watanabe's strong
converse exponent specializes to the single-user tight exponent
$\hat F_{\mathrm{t}}(R_1 \mid P_X)$. -/
theorem wakStrongConverseExp_eq_singleUserTightExp {X Y : Type*} [Fintype X] [Fintype Y]
    [Subsingleton Y] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) (P : PMF (X × Y)) :
    wakStrongConverseExp R₁ R₂ P = singleUserTightExp R₁ (P.map Prod.fst) := by
  classical
  let _ : DecidableEq X := Classical.decEq X
  obtain ⟨w₀, _⟩ := P.support_nonempty
  have hcardY : Fintype.card Y = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨w₀.2, fun y ↦ Subsingleton.elim y w₀.2⟩
  have hR₂_log : Real.logb 2 (Fintype.card Y : ℝ) ≤ R₂ := by
    rw [hcardY, Nat.cast_one, Real.logb_one]; exact hR₂
  rw [← wakExponent_eq_wakStrongConverseExp hR₁ hR₂ P,
    wakExponent_eq_wakNonEncodedExp hR₁ hR₂_log P, wakNonEncodedExp_def, singleUserTightExp_def]
  have hPX_eq : ∀ x : X, (P.map Prod.fst x).toReal = (P (x, w₀.2)).toReal := fun x ↦ by
    rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single x]
    · rw [Fintype.sum_subsingleton _ w₀.2]; simp
    · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx']
    · intro h; exact absurd (Finset.mem_univ x) h
  have h_kl : ∀ PXY' : PMF (X × Y),
      klDivBase2 PXY' P = klDivBase2 (PXY'.map Prod.fst) (P.map Prod.fst) := fun PXY' ↦ by
    have hPXY'_eq : ∀ x : X, (PXY'.map Prod.fst x).toReal = (PXY' (x, w₀.2)).toReal := fun x ↦ by
      rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · rw [Fintype.sum_subsingleton _ w₀.2]; simp
      · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx']
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [klDivBase2_eq_sum, klDivBase2_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.sum_subsingleton _ w₀.2, hPXY'_eq x, hPX_eq x]
  have h_cond : ∀ PXY' : PMF (X × Y),
      condEntropyBase2 PXY' = jointEntropyBase2 (PXY'.map Prod.fst) := fun PXY' ↦ by
    have hH_Y : pmfShannonEntropyReal (PXY'.map Prod.snd) = 0 := by
      rw [pmfShannonEntropyReal_def, Fintype.sum_subsingleton _ w₀.2]
      have h1 : ((PXY'.map Prod.snd) w₀.2).toReal = 1 := by
        have hs := (Fintype.sum_subsingleton (fun y : Y ↦ ((PXY'.map Prod.snd) y).toReal) w₀.2).symm
        rw [hs, (PXY'.map Prod.snd).sum_toReal_eq_one]
      rw [h1, Real.negMulLog_one]
    have hH_XY : pmfShannonEntropyReal PXY' = pmfShannonEntropyReal (PXY'.map Prod.fst) := by
      have hPXY'_eq : ∀ x : X, (PXY'.map Prod.fst x).toReal = (PXY' (x, w₀.2)).toReal := fun x ↦ by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Fintype.sum_subsingleton _ w₀.2]; simp
        · intro x' _ hx'; refine Finset.sum_eq_zero fun y _ ↦ ?_; simp [hx']
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_subsingleton _ w₀.2, hPXY'_eq x]
    rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
      jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
      Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
      ← pmfShannonEntropyReal_def, hH_Y, hH_XY, zero_div, sub_zero]
  have hset_eq :
      {v : ℝ | ∃ (PXY' : PMF (X × Y)),
        (∀ (x : X) (y : Y), PXY' (x, y) ≠ 0 → P (x, y) ≠ 0) ∧
        v = klDivBase2 PXY' P + max (condEntropyBase2 PXY' - R₁) 0} =
      {v : ℝ | ∃ (PX' : PMF X),
        (∀ x : X, PX' x ≠ 0 → (P.map Prod.fst) x ≠ 0) ∧
        v = klDivBase2 PX' (P.map Prod.fst) + max (jointEntropyBase2 PX' - R₁) 0} := by
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨PXY', hsupp, rfl⟩
      refine ⟨PXY'.map Prod.fst, ?_, by rw [h_kl PXY', h_cond PXY']⟩
      intro x hx
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hx ⊢
      push Not at hx ⊢
      obtain ⟨w, hw⟩ := hx
      split_ifs at hw with hwx
      · exact ⟨w, by simp [hwx, hsupp w.1 w.2 hw]⟩
      · exact absurd rfl hw
    · rintro ⟨PX', hsupp, rfl⟩
      let PXY' : PMF (X × Y) := PX'.map fun x ↦ (x, w₀.2)
      have hfst : PXY'.map Prod.fst = PX' := by
        dsimp only [PXY']; rw [PMF.map_comp]; exact PMF.map_id PX'
      refine ⟨PXY', ?_, by rw [h_kl PXY', h_cond PXY', hfst]⟩
      intro x y hxy
      rw [Subsingleton.elim y w₀.2] at hxy ⊢
      have hx_ne : PX' x ≠ 0 := by
        intro hx0
        apply hxy
        dsimp only [PXY']; rw [PMF.map_apply, tsum_eq_zero_iff]
        intro x'; by_cases hxx : x' = x
        · subst hxx; simp [hx0]
        · simp [Ne.symm hxx]
      have hpx_ne : (P.map Prod.fst) x ≠ 0 := hsupp x hx_ne
      rw [ne_eq, PMF.map_apply, tsum_eq_zero_iff] at hpx_ne
      push Not at hpx_ne
      obtain ⟨w, hw⟩ := hpx_ne
      split_ifs at hw with hwx
      · have hw_eq : (x, w₀.2) = w := Prod.ext hwx (Subsingleton.elim w₀.2 w.2)
        rwa [hw_eq]
      · exact absurd rfl hw
  rw [hset_eq]

/-- **Corollary 6**, Part 2 (`main.tex:517` & Proposition 7):
when $|\mathcal{Y}| = 1$ (`Subsingleton Y`), $0 \le R_1 < H(X)$, and $0 \le R_2$, the tight
strong converse exponent strictly improves upon Oohama's lower bound:
$$F_{\mathrm{o}}(R_1, R_2 \mid P_{XY}) < F(R_1, R_2 \mid P_{XY}).$$ -/
theorem oohamaExp_lt_wakStrongConverseExp {X Y : Type*} [Fintype X] [Fintype Y]
    [Subsingleton Y] {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (P : PMF (X × Y)) (hlt : R₁ < jointEntropyBase2 (P.map Prod.fst)) :
    oohamaExp R₁ R₂ P < wakStrongConverseExp R₁ R₂ P := by
  rw [oohamaExp_eq_singleUserOohamaExp R₁ hR₂ P,
    wakStrongConverseExp_eq_singleUserTightExp hR₁ hR₂ P]
  exact singleUserOohamaExp_lt_singleUserTightExp (P.map Prod.fst) hlt

end OohamaLowerBound

end Papers.arxiv_2209_10275
