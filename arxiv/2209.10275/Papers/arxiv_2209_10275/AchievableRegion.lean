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

public import Papers.arxiv_2209_10275.AchievableCore
public import Papers.arxiv_2209_10275.AchievableHelpers

import PaperLib.InformationTheory.Coding.MethodOfTypes
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# WAK Achievable Rate Region: Direct Part and Equality (Theorem 1)

Direct part $\mathcal{R} \subseteq \mathcal{R}_{\mathrm{WAK}}$ and full characterization
$\mathcal{R}_{\mathrm{WAK}} = \mathcal{R}$ of Theorem 1 (`arXiv:2209.10275`, Section II-B).

## Main declarations

- `Papers.arxiv_2209_10275.wakSingleLetterRegion_subset_wakAchievableRegion`: Theorem 1 direct
  part $\mathcal{R} \subseteq \mathcal{R}_{\mathrm{WAK}}$.
- `Papers.arxiv_2209_10275.wakAchievableRegion_eq_wakSingleLetterRegion`: Theorem 1
  (Eq. (2), `main.tex:280`): $\mathcal{R}_{\mathrm{WAK}} = \mathcal{R}$.

## Source correspondence

- `main.tex` (`arXiv:2209.10275`, Theorem 1, Eqs. (1)–(2),
  `main.tex:266–282`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2209_10275

/-! ### Theorem 1 Direct Part and Equality ($\mathcal{R}_{\mathrm{WAK}} = \mathcal{R}$) -/

section AchievableRegionDirect

private lemma exists_empiricalJointUY_of_counts {U Y : Type*} [Fintype U] [Nonempty U]
    [Fintype Y] [DecidableEq U] [DecidableEq Y] {N : ℕ} (hN : 1 ≤ N)
    (PUY : PMF (U × Y)) {δ : ℝ} (hδ : 0 ≤ δ)
    (c : Y → Fin (N + 1)) (hc : ∑ y : Y, (c y).val = N)
    (hsupp : ∀ y : Y, PUY.map Prod.snd y = 0 → (c y).val = 0)
    (hclose : ∀ y : Y, |((c y).val : ℝ) / (N : ℝ) - (PUY.map Prod.snd y).toReal| ≤ δ) :
    ∃ Q_UY : PMF (U × Y),
      IsEmpiricalType N Q_UY ∧
      Q_UY.map Prod.snd = pmfOfCounts hN c hc ∧
      ∀ (u : U) (y : Y),
        |(Q_UY (u, y)).toReal - (PUY (u, y)).toReal| ≤ δ + (Fintype.card U : ℝ) / (N : ℝ) := by
  classical
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_emp : ∀ y : Y, ∃ Q_u : PMF U,
      (0 < (c y).val → IsEmpiricalType (c y).val Q_u ∧
        pmfL1Dist Q_u (condPMFLeft PUY y) ≤ (Fintype.card U : ℝ) / ((c y).val : ℝ)) := by
    intro y
    by_cases hy : 0 < (c y).val
    · obtain ⟨Q_u, hQ_emp, _, hQ_l1⟩ := exists_empiricalType_l1_le (condPMFLeft PUY y) hy
      exact ⟨Q_u, fun _ ↦ ⟨hQ_emp, hQ_l1⟩⟩
    · exact ⟨PMF.pure (Classical.arbitrary U), fun h ↦ absurd h hy⟩
  let Q_u : Y → PMF U := fun y ↦ Classical.choose (h_emp y)
  have h_seq : ∀ y : Y, ∃ f : Fin (c y).val → U,
      0 < (c y).val → ∀ u : U,
        (Q_u y u).toReal = ((Finset.univ.filter fun i : Fin (c y).val ↦ f i = u).card : ℝ) /
          ((c y).val : ℝ) := fun y ↦ by
    by_cases hy : 0 < (c y).val
    · obtain ⟨f, hf⟩ := ((Classical.choose_spec (h_emp y)) hy).1
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun i ↦ absurd i.isLt (by omega), fun h ↦ absurd h hy⟩
  let f_u : ∀ y : Y, Fin (c y).val → U := fun y ↦ Classical.choose (h_seq y)
  let k_uy : U × Y → ℕ := fun p ↦
    if 0 < (c p.2).val then (Finset.univ.filter fun i : Fin (c p.2).val ↦ f_u p.2 i = p.1).card
    else 0
  have hk_sum_y : ∀ y : Y, ∑ u : U, k_uy (u, y) = (c y).val := fun y ↦ by
    by_cases hy : 0 < (c y).val
    · simp only [k_uy, hy, ↓reduceIte]
      have hpart : (Finset.univ : Finset (Fin (c y).val)) =
          Finset.univ.biUnion fun u : U ↦ Finset.univ.filter fun i : Fin (c y).val ↦ f_u y i = u :=
        by ext i; simp [eq_comm]
      have hcard : (Finset.univ : Finset (Fin (c y).val)).card =
          ∑ u : U, (Finset.univ.filter fun i : Fin (c y).val ↦ f_u y i = u).card := by
        conv_lhs => rw [hpart]
        rw [Finset.card_biUnion]
        intro u₁ _ u₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      simpa using hcard.symm
    · have hy0 : (c y).val = 0 := by omega
      simp [k_uy, hy0]
  have hk_sum : ∑ p : U × Y, k_uy p = N := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hk_sum_y]
    exact hc
  let Q_UY : PMF (U × Y) := PMF.ofFintype
    (fun p ↦ ENNReal.ofReal ((k_uy p : ℝ) / (N : ℝ))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.sum_div,
        show (∑ p : U × Y, (k_uy p : ℝ)) = (N : ℝ) by exact_mod_cast hk_sum,
        div_self hN_pos.ne', ENNReal.ofReal_one])
  have hQ_toReal : ∀ u y, (Q_UY (u, y)).toReal = (k_uy (u, y) : ℝ) / (N : ℝ) := fun u y ↦ by
    dsimp only [Q_UY]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨Q_UY, ?_, ?_, ?_⟩
  · obtain ⟨w, hw⟩ := exists_seq_of_counts k_uy hk_sum
    exact ⟨w, fun p ↦ by rw [hQ_toReal p.1 p.2, hw p]⟩
  · ext y
    refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
    rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, pmfOfCounts_toReal]
    have hsum : (∑ u : U, ∑ y' : Y, if y' = y then (Q_UY (u, y')).toReal else 0) =
        ∑ u : U, (k_uy (u, y) : ℝ) / (N : ℝ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single y]
      · simp [hQ_toReal]
      · intro y' _ hy'; simp [hy']
      · intro h; exact absurd (Finset.mem_univ y) h
    rw [hsum, ← Finset.sum_div]
    exact_mod_cast congrArg (fun m : ℕ ↦ (m : ℝ) / (N : ℝ)) (hk_sum_y y)
  · intro u y
    rw [hQ_toReal]
    by_cases hy : 0 < (c y).val
    · have hcy_pos : (0 : ℝ) < ((c y).val : ℝ) := Nat.cast_pos.mpr hy
      have hPY_ne : PUY.map Prod.snd y ≠ 0 := fun h0 ↦ hy.ne' (hsupp y h0)
      have h_qu_eq : (k_uy (u, y) : ℝ) / (N : ℝ) =
          (((c y).val : ℝ) / (N : ℝ)) * (Q_u y u).toReal := by
        dsimp only [k_uy, f_u]
        simp only [hy, ↓reduceIte, (Classical.choose_spec (h_seq y)) hy u]
        field_simp [hcy_pos.ne', hN_pos.ne']
      have h_puy_eq : (PUY (u, y)).toReal =
          (PUY.map Prod.snd y).toReal * (condPMFLeft PUY y u).toReal := by
        have hpy_pos : 0 < (PUY.map Prod.snd y).toReal :=
          ENNReal.toReal_pos hPY_ne (PMF.apply_ne_top _ _)
        rw [condPMFLeft_toReal PUY hPY_ne u, mul_div_cancel₀ _ hpy_pos.ne']
      have hl1 := ((Classical.choose_spec (h_emp y)) hy).2
      have hpt_diff : |(Q_u y u).toReal - (condPMFLeft PUY y u).toReal| ≤
          (Fintype.card U : ℝ) / ((c y).val : ℝ) := by
        rw [pmfL1Dist_def] at hl1
        exact (Finset.single_le_sum (f := fun u' : U ↦
          |(Q_u y u').toReal - (condPMFLeft PUY y u').toReal|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ u)).trans hl1
      have hcond_le : (condPMFLeft PUY y u).toReal ≤ 1 :=
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u)).trans_eq
          (PMF.sum_toReal_eq_one (condPMFLeft PUY y))
      have hterm1 : |(((c y).val : ℝ) / (N : ℝ)) * (Q_u y u).toReal -
          (((c y).val : ℝ) / (N : ℝ)) * (condPMFLeft PUY y u).toReal| ≤
          (Fintype.card U : ℝ) / (N : ℝ) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
        calc
          (((c y).val : ℝ) / (N : ℝ)) * |(Q_u y u).toReal - (condPMFLeft PUY y u).toReal|
            ≤ (((c y).val : ℝ) / (N : ℝ)) * ((Fintype.card U : ℝ) / ((c y).val : ℝ)) :=
                mul_le_mul_of_nonneg_left hpt_diff (by positivity)
          _ = (Fintype.card U : ℝ) / (N : ℝ) := by field_simp [hcy_pos.ne', hN_pos.ne']
      have hterm2 : |(((c y).val : ℝ) / (N : ℝ)) * (condPMFLeft PUY y u).toReal -
          (PUY.map Prod.snd y).toReal * (condPMFLeft PUY y u).toReal| ≤ δ := by
        rw [← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        calc
          |((c y).val : ℝ) / (N : ℝ) - (PUY.map Prod.snd y).toReal| * (condPMFLeft PUY y u).toReal
            ≤ δ * 1 := mul_le_mul (hclose y) hcond_le ENNReal.toReal_nonneg hδ
          _ = δ := mul_one δ
      rw [h_qu_eq, h_puy_eq]
      exact (abs_sub_le _ _ _).trans (by linarith only [hterm1, hterm2])
    · have hy0 : (c y).val = 0 := by omega
      simp only [k_uy, hy, ↓reduceIte, Nat.cast_zero, zero_div, zero_sub, abs_neg]
      have hc0 : |((c y).val : ℝ) / (N : ℝ) - (PUY.map Prod.snd y).toReal| =
          (PUY.map Prod.snd y).toReal := by
        simp [hy0, abs_of_nonneg ENNReal.toReal_nonneg]
      have hpy_le : (PUY.map Prod.snd y).toReal ≤ δ := hc0 ▸ hclose y
      have hpuy_le : (PUY (u, y)).toReal ≤ (PUY.map Prod.snd y).toReal := by
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
        have h1 : (PUY (u, y)).toReal ≤
            ∑ y' : Y, if y' = y then (PUY (u, y')).toReal else 0 := by
          have hs := Finset.single_le_sum
            (f := fun y' : Y ↦ if y' = y then (PUY (u, y')).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
            (Finset.mem_univ y)
          simpa only [↓reduceIte] using hs
        exact h1.trans (Finset.single_le_sum (f := fun u' : U ↦
          ∑ y' : Y, if y' = y then (PUY (u', y')).toReal else 0)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
            split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
          (Finset.mem_univ u))
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact hpuy_le.trans (hpy_le.trans (le_add_of_nonneg_right (by positivity)))

private lemma exists_wakCode_small_error {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] {P : PMF (X × Y)} {R₁ R₂ : ℝ}
    (hsingle : (R₁, R₂) ∈ wakSingleLetterRegion P) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y (n + 1) M₁ M₂),
      0 < M₁ ∧ 0 < M₂ ∧
      Real.logb 2 M₁ / ((n + 1 : ℕ) : ℝ) ≤ R₁ + ε ∧
      Real.logb 2 M₂ / ((n + 1 : ℕ) : ℝ) ≤ R₂ + ε ∧
      wakErrorProb P C < ε := by
  classical
  obtain ⟨PUXY, hPUXY_xy, hPUXY_mc, hPUXY_H, hPUXY_mi⟩ := hsingle
  let U := Fin (Fintype.card Y + 1)
  let PUY : PMF (U × Y) := PUXY.map fun w ↦ (w.1, w.2.2)
  let PXU : PMF (X × U) := PUXY.map fun w ↦ (w.2.1, w.1)
  let PY : PMF Y := P.map Prod.snd
  have hPUY_y : PUY.map Prod.snd = PY := by
    dsimp only [PUY, PY]; rw [PMF.map_comp, ← hPUXY_xy, PMF.map_comp]; rfl
  have hPUY_mi_le : jointMutualInfoBase2 PUY ≤ R₂ := by
    rw [← jointMutualInfoBase2_swap]
    have hsw : PUY.map Prod.swap = PUXY.map fun z ↦ (z.2.2, z.1) := by
      dsimp only [PUY]; rw [PMF.map_comp]; rfl
    rwa [hsw]
  obtain ⟨xy₀, _⟩ := P.support_nonempty
  have : Nonempty X := ⟨xy₀.1⟩
  have : Nonempty Y := ⟨xy₀.2⟩
  have : Nonempty U := ⟨⟨0, Nat.succ_pos _⟩⟩
  let x₀_seq : ∀ m : ℕ, (Fin m → X) := fun _ _ ↦ xy₀.1
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hY_pos : (0 : ℝ) < (Fintype.card Y : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let η : ℝ := min (ε / 4) (1 / 4)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 4 := min_le_right _ _
  have hη_eps : 3 * η < ε := by
    have : η ≤ ε / 4 := min_le_left _ _
    linarith
  obtain ⟨δ_UH, hδ_UH, hd_UH⟩ := exists_delta_pmfShannonEntropyReal_uniform U
    (show (0 : ℝ) < ε / 12 * Real.log 2 by positivity)
  obtain ⟨δ_YH, hδ_YH, hd_YH⟩ := exists_delta_pmfShannonEntropyReal_uniform Y
    (show (0 : ℝ) < ε / 12 * Real.log 2 by positivity)
  obtain ⟨δ_UYH, hδ_UYH, hd_UYH⟩ := exists_delta_pmfShannonEntropyReal_uniform (U × Y)
    (show (0 : ℝ) < ε / 12 * Real.log 2 by positivity)
  obtain ⟨δ_XUH, hδ_XUH, hd_XUH⟩ := exists_delta_pmfShannonEntropyReal_uniform (X × U)
    (show (0 : ℝ) < ε / 4 * Real.log 2 by positivity)
  obtain ⟨δ_UH2, hδ_UH2, hd_UH2⟩ := exists_delta_pmfShannonEntropyReal_uniform U
    (show (0 : ℝ) < ε / 4 * Real.log 2 by positivity)
  let δ_A : ℝ := min δ_UYH (min (δ_UH / (Fintype.card Y : ℝ)) δ_YH)
  have hδ_A : 0 < δ_A := lt_min hδ_UYH (lt_min (div_pos hδ_UH hY_pos) hδ_YH)
  let δ_B : ℝ := min (δ_XUH / (Fintype.card Y : ℝ))
    (δ_UH2 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)))
  have hδ_B : 0 < δ_B := lt_min (div_pos hδ_XUH hY_pos) (div_pos hδ_UH2 (mul_pos hX_pos hY_pos))
  let δ_tail : ℝ := δ_B / 2
  have hδ_tail : 0 < δ_tail := half_pos hδ_B
  let δ_Y : ℝ := min (δ_A / 2) (δ_B / 4)
  have hδ_Y : 0 < δ_Y := lt_min (half_pos hδ_A) (by positivity)
  let δ_U_bd : ℝ := min (δ_A / 2) (δ_B / 4)
  have hδ_U_bd : 0 < δ_U_bd := lt_min (half_pos hδ_A) (by positivity)
  obtain ⟨N_u, hN_u⟩ := exists_nat_ge ((Fintype.card U : ℝ) / δ_U_bd)
  obtain ⟨N_ty, hN_ty⟩ := exists_nat_ge ((Fintype.card Y : ℝ) / (4 * η * δ_Y ^ 2))
  obtain ⟨N_tx, hN_tx⟩ := exists_nat_ge
    ((Fintype.card (U × X × Y) : ℝ) / (4 * η * δ_tail ^ 2))
  let C₁ : ℝ := (Fintype.card X * Fintype.card U + Fintype.card U : ℕ)
  obtain ⟨N_r1a, _, hN_r1a⟩ := exists_nat_mul_logb_add_one_le
    (show 0 ≤ C₁ by positivity) (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨N_r1b, hN_r1b⟩ := exists_nat_ge (Real.logb 2 (1 / η + 1) / (ε / 4))
  let C₂ : ℝ := (Fintype.card Y + (Fintype.card U * Fintype.card Y + 4) : ℕ)
  obtain ⟨N_r2a, _, hN_r2a⟩ := exists_nat_mul_logb_add_one_le
    (show 0 ≤ C₂ by positivity) (show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨N_r2b, hN_r2b⟩ := exists_nat_ge ((4 : ℝ) / ε)
  let N₀ : ℕ := max N_u (max N_ty (max N_tx (max N_r1a (max N_r1b (max N_r2a N_r2b)))))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  let N := n + 1
  have hN_pos_nat : 1 ≤ N := Nat.succ_pos n
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN_ge_u : (Fintype.card U : ℝ) / (N : ℝ) ≤ δ_U_bd := by
    rw [div_le_iff₀ hN_pos]
    have h1 : (Fintype.card U : ℝ) / δ_U_bd ≤ (N : ℝ) :=
      hN_u.trans (by exact_mod_cast (le_max_left _ _ |>.trans hn).trans (Nat.le_succ n))
    rw [div_le_iff₀ hδ_U_bd] at h1
    linarith
  have hN_ge_ty : (Fintype.card Y : ℝ) / (4 * (N : ℝ) * δ_Y ^ 2) ≤ η := by
    have h1 : (Fintype.card Y : ℝ) / (4 * η * δ_Y ^ 2) ≤ (N : ℝ) :=
      hN_ty.trans (by exact_mod_cast ((le_max_left _ _ |>.trans
        (le_max_right _ _)).trans hn).trans (Nat.le_succ n))
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hN_ge_tx : (Fintype.card (U × X × Y) : ℝ) / (4 * (N : ℝ) * δ_tail ^ 2) ≤ η := by
    have h1 : (Fintype.card (U × X × Y) : ℝ) / (4 * η * δ_tail ^ 2) ≤ (N : ℝ) :=
      hN_tx.trans (by exact_mod_cast ((le_max_left _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _))).trans hn).trans (Nat.le_succ n))
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hN_r1a_le : C₁ * Real.logb 2 ((N : ℝ) + 1) ≤ (ε / 4) * (N : ℝ) :=
    hN_r1a N ((le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
      (le_max_right _ _)))).trans hn |>.trans (Nat.le_succ n))
  have hN_r1b_le : Real.logb 2 (1 / η + 1) ≤ (ε / 4) * (N : ℝ) := by
    have h1 : Real.logb 2 (1 / η + 1) / (ε / 4) ≤ (N : ℝ) :=
      hN_r1b.trans (by exact_mod_cast ((le_max_left _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _))))).trans hn).trans (Nat.le_succ n))
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hN_r2a_le : C₂ * Real.logb 2 ((N : ℝ) + 1) ≤ (ε / 4) * (N : ℝ) :=
    hN_r2a N ((le_max_left _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
      (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _)))))).trans hn |>.trans (Nat.le_succ n))
  have hN_r2b_le : (1 : ℝ) ≤ (ε / 4) * (N : ℝ) := by
    have h1 : (4 : ℝ) / ε ≤ (N : ℝ) :=
      hN_r2b.trans (by exact_mod_cast ((le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
        (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
          (le_max_right _ _)))))).trans hn).trans (Nat.le_succ n))
    rw [div_le_iff₀ hε] at h1
    linarith
  let typCondY : (Y → Fin (N + 1)) → Prop := fun c ↦
    (∀ y : Y, PY y = 0 → (c y).val = 0) ∧
    (∀ y : Y, |((c y).val : ℝ) / (N : ℝ) - (PY y).toReal| ≤ δ_Y)
  let typCountsY : Finset (Y → Fin (N + 1)) := (validCounts Y N).filter typCondY
  let typY : Finset (Fin N → Y) := Finset.univ.filter fun y ↦ countsOfSeq y ∈ typCountsY
  have h_typY_tail : (1 - η) ≤ ∑ y ∈ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal := by
    have hbad_sum : ∑ y ∈ Finset.univ \ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal ≤ η := by
      have hbad_le : ∀ y ∈ Finset.univ \ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal ≤
          ∑ y₀ : Y,
            if δ_Y < |((Finset.univ.filter fun i : Fin N ↦ y i = y₀).card : ℝ) / (N : ℝ) -
                (∑ _ : Fin N, (PY y₀).toReal) / (N : ℝ)| then
              (PMF.pi (fun _ : Fin N ↦ PY) y).toReal else 0 := by
        intro y hy
        have hnot : ¬ countsOfSeq y ∈ typCountsY := by
          have hy2 := (Finset.mem_sdiff.mp hy).2
          simpa only [typY, Finset.mem_filter, Finset.mem_univ, true_and] using hy2
        have hval : countsOfSeq y ∈ validCounts Y N :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, countsOfSeq_sum y⟩
        simp only [typCountsY, Finset.mem_filter, hval, true_and, typCondY, not_and, not_forall,
          not_le] at hnot
        by_cases h0 : ∃ y₀ : Y, PY y₀ = 0 ∧ (countsOfSeq y y₀).val ≠ 0
        · obtain ⟨y₀, hy₀_pmf, hy₀_cnt⟩ := h0
          have hex : ∃ i : Fin N, y i = y₀ := by
            by_contra hnone
            push Not at hnone
            apply hy₀_cnt
            rw [countsOfSeq_apply]
            exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ hnone i)
          obtain ⟨i₀, hi₀⟩ := hex
          have hpi0 : PMF.pi (fun _ : Fin N ↦ PY) y = 0 := by
            rw [PMF.pi_apply]
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [hi₀, hy₀_pmf])
          rw [hpi0, ENNReal.toReal_zero]
          exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        · push Not at h0
          obtain ⟨y₀, hy₀⟩ := hnot h0
          have hmean : (∑ _ : Fin N, (PY y₀).toReal) / (N : ℝ) = (PY y₀).toReal := by
            simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            field_simp [hN_pos.ne']
          have hlt : δ_Y < |((Finset.univ.filter fun i : Fin N ↦ y i = y₀).card : ℝ) / (N : ℝ) -
              (∑ _ : Fin N, (PY y₀).toReal) / (N : ℝ)| := by
            rw [countsOfSeq_apply, ← hmean] at hy₀
            exact hy₀
          have hs := Finset.single_le_sum (f := fun y₁ : Y ↦
            if δ_Y < |((Finset.univ.filter fun i : Fin N ↦ y i = y₁).card : ℝ) / (N : ℝ) -
                (∑ _ : Fin N, (PY y₁).toReal) / (N : ℝ)| then
              (PMF.pi (fun _ : Fin N ↦ PY) y).toReal else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y₀)
          simpa only [hlt, ite_true] using hs
      calc
        ∑ y ∈ Finset.univ \ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal
          ≤ ∑ y ∈ Finset.univ \ typY, ∑ y₀ : Y,
              if δ_Y < |((Finset.univ.filter fun i : Fin N ↦ y i = y₀).card : ℝ) / (N : ℝ) -
                  (∑ _ : Fin N, (PY y₀).toReal) / (N : ℝ)| then
                (PMF.pi (fun _ : Fin N ↦ PY) y).toReal else 0 := Finset.sum_le_sum hbad_le
        _ ≤ ∑ y : Fin N → Y, ∑ y₀ : Y,
              if δ_Y < |((Finset.univ.filter fun i : Fin N ↦ y i = y₀).card : ℝ) / (N : ℝ) -
                  (∑ _ : Fin N, (PY y₀).toReal) / (N : ℝ)| then
                (PMF.pi (fun _ : Fin N ↦ PY) y).toReal else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ = ∑ y₀ : Y, ∑ y : Fin N → Y,
              if δ_Y < |((Finset.univ.filter fun i : Fin N ↦ y i = y₀).card : ℝ) / (N : ℝ) -
                  (∑ _ : Fin N, (PY y₀).toReal) / (N : ℝ)| then
                (PMF.pi (fun _ : Fin N ↦ PY) y).toReal else 0 := Finset.sum_comm
        _ ≤ ∑ _y₀ : Y, 1 / (4 * (N : ℝ) * δ_Y ^ 2) := Finset.sum_le_sum fun y₀ _ ↦
            pmf_pi_empirical_tail_le hN_pos_nat (fun _ ↦ PY) y₀ hδ_Y
        _ = (Fintype.card Y : ℝ) / (4 * (N : ℝ) * δ_Y ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
        _ ≤ η := hN_ge_ty
    have hsplit : (∑ y ∈ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal) +
        (∑ y ∈ Finset.univ \ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal) = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ typY)]
      exact (PMF.pi (fun _ : Fin N ↦ PY)).sum_toReal_eq_one
    linarith
  have htypY_ne : typY.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at h_typY_tail
    linarith
  have hc_data : ∀ (c : Y → Fin (N + 1)) (hc : c ∈ typCountsY),
      ∃ (Q_UY : PMF (U × Y)) (L : ℕ) (cb : Fin L → (Fin N → U)),
      IsEmpiricalType N Q_UY ∧
      Q_UY.map Prod.snd =
        pmfOfCounts hN_pos_nat c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2 ∧
      (∀ u y, |(Q_UY (u, y)).toReal - (PUY (u, y)).toReal| ≤ δ_Y + (Fintype.card U : ℝ) / (N : ℝ)) ∧
      1 ≤ L ∧
      (L : ℝ) ≤ Real.exp ((N : ℝ) * (R₂ + ε / 4) * Real.log 2 +
        ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) ∧
      (∀ y ∈ typeClassFinset N
        (pmfOfCounts hN_pos_nat c (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2),
        ∃ j : Fin L, (fun i ↦ (cb j i, y i)) ∈ typeClassFinset N Q_UY) := by
    intro c hc
    have hval := Finset.mem_filter.mp (Finset.mem_filter.mp hc).1
    have hcond := (Finset.mem_filter.mp hc).2
    have hsupp_uy : ∀ y : Y, PUY.map Prod.snd y = 0 → (c y).val = 0 := fun y hy ↦ by
      rw [hPUY_y] at hy; exact hcond.1 y hy
    have hclose_uy : ∀ y : Y,
        |((c y).val : ℝ) / (N : ℝ) - (PUY.map Prod.snd y).toReal| ≤ δ_Y := fun y ↦ by
      rw [hPUY_y]; exact hcond.2 y
    obtain ⟨Q_UY, hQ_emp, hQ_snd, hQ_close⟩ :=
      exists_empiricalJointUY_of_counts hN_pos_nat PUY hδ_Y.le c hval.2 hsupp_uy hclose_uy
    obtain ⟨L, cb, hL_pos, hL_up, _, hL_cov⟩ := exists_typeCoveringCodebook hN_pos_nat Q_UY hQ_emp
    have hclose_all : ∀ u y, |(Q_UY (u, y)).toReal - (PUY (u, y)).toReal| ≤ δ_A := fun u y ↦ by
      have h1 := hQ_close u y
      have h2 : δ_Y + (Fintype.card U : ℝ) / (N : ℝ) ≤ δ_A := by
        have ha : δ_Y ≤ δ_A / 2 := min_le_left _ _
        have hb : δ_U_bd ≤ δ_A / 2 := min_le_left _ _
        linarith
      exact h1.trans h2
    have h_u_close : ∀ u : U,
        |((Q_UY.map Prod.fst u).toReal) - (PUY.map Prod.fst u).toReal| ≤ δ_UH := fun u ↦ by
      have hdiff : ((Q_UY.map Prod.fst u).toReal) - (PUY.map Prod.fst u).toReal =
          ∑ y : Y, ((Q_UY (u, y)).toReal - (PUY (u, y)).toReal) := by
        have hmarg : ∀ M : PMF (U × Y), (M.map Prod.fst u).toReal = ∑ y : Y, (M (u, y)).toReal :=
          fun M ↦ by
            rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
            · simp
            · intro u' _ hu'; simp [hu']
            · intro h; exact absurd (Finset.mem_univ u) h
        rw [hmarg Q_UY, hmarg PUY, Finset.sum_sub_distrib]
      calc
        |((Q_UY.map Prod.fst u).toReal) - (PUY.map Prod.fst u).toReal|
          ≤ ∑ y : Y, |(Q_UY (u, y)).toReal - (PUY (u, y)).toReal| := by
              rw [hdiff]; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y : Y, δ_A := Finset.sum_le_sum fun y _ ↦ hclose_all u y
        _ = (Fintype.card Y : ℝ) * δ_A := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ (Fintype.card Y : ℝ) * (δ_UH / (Fintype.card Y : ℝ)) :=
            mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _)) hY_pos.le
        _ = δ_UH := mul_div_cancel₀ _ hY_pos.ne'
    have h_y_close : ∀ y : Y,
        |((Q_UY.map Prod.snd y).toReal) - (PUY.map Prod.snd y).toReal| ≤ δ_YH := fun y ↦ by
      rw [hQ_snd, pmfOfCounts_toReal, hPUY_y]
      exact (hcond.2 y).trans ((min_le_left _ _).trans (half_le_self hδ_A.le |>.trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    have h_uy_close : ∀ p : U × Y, |(Q_UY p).toReal - (PUY p).toReal| ≤ δ_UYH := fun ⟨u, y⟩ ↦
      (hclose_all u y).trans (min_le_left _ _)
    have hH1 := hd_UH (Q_UY.map Prod.fst) (PUY.map Prod.fst) h_u_close
    have hH2 := hd_YH (Q_UY.map Prod.snd) (PUY.map Prod.snd) h_y_close
    have hH3 := hd_UYH Q_UY PUY h_uy_close
    have hI_le : pmfShannonEntropyReal (Q_UY.map Prod.fst) +
        pmfShannonEntropyReal (Q_UY.map Prod.snd) - pmfShannonEntropyReal Q_UY ≤
        (R₂ + ε / 4) * Real.log 2 := by
      have hPUY_ent : pmfShannonEntropyReal (PUY.map Prod.fst) +
          pmfShannonEntropyReal (PUY.map Prod.snd) - pmfShannonEntropyReal PUY =
          jointMutualInfoBase2 PUY * Real.log 2 := by
        rw [jointMutualInfoBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
          jointEntropyBase2_def, pmfEntropyBase_def, pmfEntropyBase_def, pmfEntropyBase_def,
          Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def,
          ← pmfShannonEntropyReal_def]
        field_simp [hlog2.ne']
      have h1 : |pmfShannonEntropyReal (Q_UY.map Prod.fst) -
          pmfShannonEntropyReal (PUY.map Prod.fst)| < ε / 12 * Real.log 2 := hH1
      have h2 : |pmfShannonEntropyReal (Q_UY.map Prod.snd) -
          pmfShannonEntropyReal (PUY.map Prod.snd)| < ε / 12 * Real.log 2 := hH2
      have h3 : |pmfShannonEntropyReal Q_UY - pmfShannonEntropyReal PUY| <
          ε / 12 * Real.log 2 := hH3
      rw [abs_lt] at h1 h2 h3
      have hmi_mul : jointMutualInfoBase2 PUY * Real.log 2 ≤ R₂ * Real.log 2 :=
        mul_le_mul_of_nonneg_right hPUY_mi_le hlog2.le
      linarith
    have hL_up' : (L : ℝ) ≤ Real.exp ((N : ℝ) * (R₂ + ε / 4) * Real.log 2 +
        ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) := by
      refine hL_up.trans (Real.exp_le_exp.mpr ?_)
      have hmul := mul_le_mul_of_nonneg_left hI_le hN_pos.le
      linarith
    refine ⟨Q_UY, L, cb, hQ_emp, hQ_snd, hQ_close, hL_pos, hL_up', fun y hy ↦ ?_⟩
    rw [← hQ_snd] at hy
    exact hL_cov y hy
  let Q_UY_c : ∀ c : {c // c ∈ typCountsY}, PMF (U × Y) := fun c ↦
    Classical.choose (hc_data c.1 c.2)
  let L_c : {c // c ∈ typCountsY} → ℕ := fun c ↦
    Classical.choose (Classical.choose_spec (hc_data c.1 c.2))
  let cb_c : ∀ c : {c // c ∈ typCountsY}, Fin (L_c c) → (Fin N → U) := fun c ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hc_data c.1 c.2)))
  have hcb_spec : ∀ c : {c // c ∈ typCountsY},
      IsEmpiricalType N (Q_UY_c c) ∧
      (Q_UY_c c).map Prod.snd = pmfOfCounts hN_pos_nat c.1 (Finset.mem_filter.mp
        (Finset.mem_filter.mp c.2).1).2 ∧
      (∀ u y, |((Q_UY_c c) (u, y)).toReal - (PUY (u, y)).toReal| ≤
        δ_Y + (Fintype.card U : ℝ) / (N : ℝ)) ∧
      1 ≤ L_c c ∧
      (L_c c : ℝ) ≤ Real.exp ((N : ℝ) * (R₂ + ε / 4) * Real.log 2 +
        ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) ∧
      (∀ y ∈ typeClassFinset N (pmfOfCounts hN_pos_nat c.1 (Finset.mem_filter.mp
        (Finset.mem_filter.mp c.2).1).2),
        ∃ j : Fin (L_c c), (fun i ↦ (cb_c c j i, y i)) ∈ typeClassFinset N (Q_UY_c c)) :=
    fun c ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hc_data c.1 c.2)))
  let Idx := Σ c : {c // c ∈ typCountsY}, Fin (L_c c)
  let M₂ : ℕ := Fintype.card Idx
  obtain ⟨y_wit, hy_wit⟩ := htypY_ne
  let c_wit : {c // c ∈ typCountsY} := ⟨countsOfSeq y_wit, (Finset.mem_filter.mp hy_wit).2⟩
  have hM₂_pos : 0 < M₂ := Fintype.card_pos_iff.mpr ⟨⟨c_wit, ⟨0, (hcb_spec c_wit).2.2.2.1⟩⟩⟩
  let e₂ : Idx ≃ Fin M₂ := Fintype.equivFin Idx
  let u_hat : Fin M₂ → (Fin N → U) := fun m₂ ↦ let ⟨c, j⟩ := e₂.symm m₂; cb_c c j
  let enc₂ : (Fin N → Y) → Fin M₂ := fun y ↦
    if hy : y ∈ typY then
      let c : {c // c ∈ typCountsY} := ⟨countsOfSeq y, (Finset.mem_filter.mp hy).2⟩
      let hy_mem := mem_typeClassFinset_pmfOfCounts hN_pos_nat y
      let j := Classical.choose ((hcb_spec c).2.2.2.2.2 y hy_mem)
      e₂ ⟨c, j⟩
    else ⟨0, hM₂_pos⟩
  have hM₂_rate : Real.logb 2 M₂ / (N : ℝ) ≤ R₂ + ε := by
    have hM₂_card : (M₂ : ℝ) = ∑ c : {c // c ∈ typCountsY}, (L_c c : ℝ) := by
      dsimp only [M₂, Idx]
      rw [Fintype.card_sigma, Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [Fintype.card_fin]
    let B₂ : ℝ := Real.exp ((N : ℝ) * (R₂ + ε / 4) * Real.log 2 +
      ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1))
    have hM₂_le : (M₂ : ℝ) ≤ ((N + 1 : ℝ) ^ Fintype.card Y) * B₂ := by
      calc
        (M₂ : ℝ) = ∑ c : {c // c ∈ typCountsY}, (L_c c : ℝ) := hM₂_card
        _ ≤ ∑ _c : {c // c ∈ typCountsY}, B₂ :=
            Finset.sum_le_sum fun c _ ↦ (hcb_spec c).2.2.2.2.1
        _ = (typCountsY.card : ℝ) * B₂ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ((N + 1 : ℝ) ^ Fintype.card Y) * B₂ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast (Finset.card_filter_le _ _).trans (validCounts_card_le Y N)
    have hM₂_rpos : (0 : ℝ) < (M₂ : ℝ) := Nat.cast_pos.mpr hM₂_pos
    have hlog_raw : Real.log (M₂ : ℝ) ≤ (Fintype.card Y : ℝ) * Real.log ((N : ℝ) + 1) +
        ((N : ℝ) * (R₂ + ε / 4) * Real.log 2 +
        ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ) * Real.log ((N : ℝ) + 1)) := by
      have h1 := Real.log_le_log hM₂_rpos hM₂_le
      rwa [Real.log_mul (pow_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp] at h1
    have hlogb_le : Real.logb 2 (M₂ : ℝ) ≤
        (N : ℝ) * (R₂ + ε / 4) + C₂ * Real.logb 2 ((N : ℝ) + 1) := by
      rw [Real.logb, div_le_iff₀ hlog2]
      have hC₂ : C₂ * Real.logb 2 ((N : ℝ) + 1) * Real.log 2 =
          ((Fintype.card Y : ℝ) + ((Fintype.card U * Fintype.card Y + 4 : ℕ) : ℝ)) *
            Real.log ((N : ℝ) + 1) := by
        dsimp only [C₂]; rw [Real.logb]; push_cast; field_simp [hlog2.ne']
      linarith
    rw [div_le_iff₀ hN_pos]
    linarith [hN_r2a_le]
  -- Construct decoder candidate set Cand(u^N) and choose M₁
  let goodCountsXU : Finset (X × U → Fin (N + 1)) :=
    (validCounts (X × U) N).filter fun d ↦
      if hd : d ∈ validCounts (X × U) N then
        condEntropyBase2 (pmfOfCounts hN_pos_nat d (Finset.mem_filter.mp hd).2) ≤
          R₁ + ε / 2
      else False
  let candSet : (Fin N → U) → Finset (Fin N → X) := fun u ↦
    goodCountsXU.biUnion fun d ↦
      if hd : d ∈ validCounts (X × U) N then
        condTypeClassFinset N (pmfOfCounts hN_pos_nat d (Finset.mem_filter.mp hd).2) u
      else ∅
  let B₁ : ℝ := ((N + 1 : ℝ) ^ (Fintype.card X * Fintype.card U + Fintype.card U)) *
    (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2))
  have hB₁_pos : 0 < B₁ := by positivity
  have hcand_card : ∀ u : Fin N → U, ((candSet u).card : ℝ) ≤ B₁ := fun u ↦ by
    have hterm_le : ∀ d ∈ goodCountsXU,
        ((if hd : d ∈ validCounts (X × U) N then
          condTypeClassFinset N (pmfOfCounts hN_pos_nat d (Finset.mem_filter.mp hd).2) u
        else ∅).card : ℝ) ≤ ((N + 1 : ℝ) ^ Fintype.card U) *
          (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2)) := fun d hd_mem ↦ by
      have hd_val : d ∈ validCounts (X × U) N := (Finset.mem_filter.mp hd_mem).1
      rw [dite_eq_left_of_eq_true (eq_true hd_val)]
      let Qd := pmfOfCounts hN_pos_nat d (Finset.mem_filter.mp hd_val).2
      have hQd_emp : IsEmpiricalType N Qd :=
        pmfOfCounts_isEmpiricalType hN_pos_nat d (Finset.mem_filter.mp hd_val).2
      by_cases hu_mem : u ∈ typeClassFinset N (Qd.map Prod.snd)
      · have hup := (card_condTypeClassFinset_bounds hN_pos_nat Qd hQd_emp hu_mem).2
        have hH_le : condEntropyBase2 Qd ≤ R₁ + ε / 2 := by
          have hmem := (Finset.mem_filter.mp hd_mem).2
          rwa [dite_eq_left_of_eq_true (eq_true hd_val)] at hmem
        have hexp_eq : Real.exp ((N : ℝ) * (pmfShannonEntropyReal Qd -
            pmfShannonEntropyReal (Qd.map Prod.snd))) =
            (2 : ℝ) ^ ((N : ℝ) * condEntropyBase2 Qd) := by
          have hcond : condEntropyBase2 Qd =
              (pmfShannonEntropyReal Qd - pmfShannonEntropyReal (Qd.map Prod.snd)) /
                Real.log 2 := by
            rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
              pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
              ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, sub_div]
          rw [hcond, Real.rpow_def_of_pos zero_lt_two]
          congr 1; field_simp [hlog2.ne']
        have hrpow_le : (2 : ℝ) ^ ((N : ℝ) * condEntropyBase2 Qd) ≤
            (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2)) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left hH_le hN_pos.le)
        rw [hexp_eq] at hup
        exact hup.trans (mul_le_mul_of_nonneg_left hrpow_le (by positivity))
      · have hemp : condTypeClassFinset N Qd u = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [mem_condTypeClassFinset_iff] at hx
          apply hu_mem
          rw [mem_typeClassFinset_iff] at hx ⊢
          intro u₀
          have hpart : (Finset.univ.filter fun i : Fin N ↦ u i = u₀) =
              Finset.univ.biUnion fun x₀ : X ↦
                Finset.univ.filter fun i : Fin N ↦ (x i, u i) = (x₀, u₀) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
              Prod.mk.injEq]
            exact ⟨fun h ↦ ⟨x i, rfl, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
          have hdisj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint fun x₀ : X ↦
              Finset.univ.filter fun i : Fin N ↦ (x i, u i) = (x₀, u₀) := by
            intro x₁ _ x₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro i h₁ h₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
            exact hne (h₁.1.symm.trans h₂.1)
          rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum]
          simp_rw [hx]
          rw [← Finset.mul_sum]
          congr 1
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum (fun _ _ ↦ by
              split_ifs <;> [exact Qd.apply_ne_top _; exact ENNReal.zero_ne_top]),
            Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
          rw [Finset.sum_eq_single u₀]
          · simp
          · intro u₁ _ hu₁; simp [hu₁.symm]
          · intro h; exact absurd (Finset.mem_univ u₀) h
        change ((condTypeClassFinset N Qd u).card : ℝ) ≤ _
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
    have hsum_card : ((candSet u).card : ℝ) ≤ ∑ d ∈ goodCountsXU,
        ((if hd : d ∈ validCounts (X × U) N then
          condTypeClassFinset N (pmfOfCounts hN_pos_nat d (Finset.mem_filter.mp hd).2) u
        else ∅).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc
      ((candSet u).card : ℝ)
        ≤ ∑ _d ∈ goodCountsXU, ((N + 1 : ℝ) ^ Fintype.card U) *
            (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2)) := hsum_card.trans (Finset.sum_le_sum hterm_le)
      _ = (goodCountsXU.card : ℝ) * (((N + 1 : ℝ) ^ Fintype.card U) *
            (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((N + 1 : ℝ) ^ (Fintype.card X * Fintype.card U)) *
            (((N + 1 : ℝ) ^ Fintype.card U) * (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hsub : goodCountsXU.card ≤ (validCounts (X × U) N).card :=
            Finset.card_filter_le _ _
          have hcard := validCounts_card_le (X × U) N
          rw [Fintype.card_prod] at hcard
          exact_mod_cast hsub.trans hcard
      _ = B₁ := by dsimp only [B₁]; rw [← mul_assoc, ← pow_add]
  let M₁ : ℕ := Nat.ceil ((1 / η) * B₁) + 1
  have hM₁_pos : 0 < M₁ := Nat.succ_pos _
  have hM₁_rate : Real.logb 2 M₁ / (N : ℝ) ≤ R₁ + ε := by
    have hM₁_le : (M₁ : ℝ) ≤ (1 / η + 1) * B₁ := by
      have hceil : (Nat.ceil ((1 / η) * B₁) : ℝ) < (1 / η) * B₁ + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hB₁_ge2 : (2 : ℝ) ≤ B₁ := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos_nat
        have hk : 1 ≤ Fintype.card X * Fintype.card U + Fintype.card U :=
          (Nat.succ_le_of_lt (Fintype.card_pos (α := U))).trans (Nat.le_add_left _ _)
        have hpow : (2 : ℝ) ≤ (N + 1 : ℝ) ^ (Fintype.card X * Fintype.card U + Fintype.card U) := by
          calc
            (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
            _ ≤ ((N : ℝ) + 1) ^ 1 := pow_le_pow_left₀ (by norm_num) (by linarith only [hN1]) 1
            _ ≤ ((N : ℝ) + 1) ^ (Fintype.card X * Fintype.card U + Fintype.card U) :=
              pow_le_pow_right₀ (by linarith only [hN1]) hk
        have hH_nn : 0 ≤ R₁ + ε / 2 := by
          have h0 := condEntropyBase2_nonneg (PUXY.map fun w ↦ (w.2.1, w.1))
          have h1 : condEntropyBase2 (PUXY.map fun w ↦ (w.2.1, w.1)) ≤ R₁ := hPUXY_H
          linarith only [h0, h1, hε]
        have hrp : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * (R₁ + ε / 2)) :=
          Real.one_le_rpow one_le_two (mul_nonneg hN_pos.le hH_nn)
        dsimp only [B₁]
        exact (by norm_num : (2 : ℝ) ≤ 2 * 1).trans
          (mul_le_mul hpow hrp zero_le_one (by positivity))
      have h_eq : (M₁ : ℝ) = (Nat.ceil ((1 / η) * B₁) : ℝ) + 1 := by
        dsimp only [M₁]; push_cast; rfl
      linarith only [hceil, hB₁_ge2, h_eq]
    have hlogM₁ : Real.logb 2 (M₁ : ℝ) ≤ Real.logb 2 ((1 / η + 1) * B₁) :=
      (Real.logb_le_logb one_lt_two (Nat.cast_pos.mpr hM₁_pos) (by positivity)).mpr hM₁_le
    rw [Real.logb_mul (by positivity) hB₁_pos.ne'] at hlogM₁
    have hlogB₁ : Real.logb 2 B₁ =
        C₁ * Real.logb 2 ((N : ℝ) + 1) + (N : ℝ) * (R₁ + ε / 2) := by
      dsimp only [B₁, C₁]
      rw [Real.logb_mul (pow_pos (by positivity) _).ne' (Real.rpow_pos_of_pos zero_lt_two _).ne',
        Real.logb_pow, Real.logb_rpow zero_lt_two one_lt_two.ne']
    rw [hlogB₁] at hlogM₁
    rw [div_le_iff₀ hN_pos]
    linarith only [hlogM₁, hN_r1a_le, hN_r1b_le]
  have hM₁_inv_le : B₁ / (M₁ : ℝ) ≤ η := by
    have hle : (1 / η) * B₁ ≤ (M₁ : ℝ) := by
      have h1 : (1 / η) * B₁ ≤ (Nat.ceil ((1 / η) * B₁) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((1 / η) * B₁) : ℝ) ≤ (M₁ : ℝ) := by
        dsimp only [M₁]; push_cast; linarith only []
      exact h1.trans h2
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM₁_pos)]
    have hmul := mul_le_mul_of_nonneg_left hle hη_pos.le
    rw [← mul_assoc, mul_one_div_cancel hη_pos.ne', one_mul] at hmul
    exact hmul
  -- Conditional probability of good x^N given y^N in typY
  let goodX : (Fin N → U) → (Fin N → Y) → Finset (Fin N → X) := fun u y ↦
    Finset.univ.filter fun x : Fin N → X ↦ ∀ w : U × X × Y,
      |((Finset.univ.filter fun i : Fin N ↦ (u i, x i, y i) = w).card : ℝ) / (N : ℝ) -
          (PUXY w).toReal| ≤ δ_B
  have hgoodX_sub : ∀ y ∈ typY,
      let u := u_hat (enc₂ y)
      goodX u y ⊆ candSet u := by
    intro y _ u x hx
    have hx_bd := (Finset.mem_filter.mp hx).2
    let d := countsOfSeq (fun i : Fin N ↦ (x i, u i))
    have hd_val : d ∈ validCounts (X × U) N :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, countsOfSeq_sum _⟩
    let Qd := pmfOfCounts hN_pos_nat d (Finset.mem_filter.mp hd_val).2
    have hx_cond : x ∈ condTypeClassFinset N Qd u := by
      rw [mem_condTypeClassFinset_iff]
      exact mem_typeClassFinset_pmfOfCounts hN_pos_nat (fun i : Fin N ↦ (x i, u i))
    have h_xu_bound : ∀ (x₀ : X) (u₀ : U),
        |(Qd (x₀, u₀)).toReal - (PXU (x₀, u₀)).toReal| ≤ (Fintype.card Y : ℝ) * δ_B := by
      intro x₀ u₀
      rw [pmfOfCounts_toReal]
      have hcnt_eq : (d (x₀, u₀)).val =
          ∑ y₀ : Y, (Finset.univ.filter fun i : Fin N ↦ (u i, x i, y i) = (u₀, x₀, y₀)).card := by
        have hpart : (Finset.univ.filter fun i : Fin N ↦ (x i, u i) = (x₀, u₀)) =
            Finset.univ.biUnion fun y₀ : Y ↦
              Finset.univ.filter fun i : Fin N ↦ (u i, x i, y i) = (u₀, x₀, y₀) := by
          ext i; simp [Prod.ext_iff, and_comm]
        dsimp only [d]
        rw [countsOfSeq_apply, hpart, Finset.card_biUnion]
        intro y₁ _ y₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 ↦
          hne (congrArg (fun z : U × X × Y ↦ z.2.2)
            ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hpxu_eq : (PXU (x₀, u₀)).toReal = ∑ y₀ : Y, (PUXY (u₀, x₀, y₀)).toReal := by
        dsimp only [PXU]
        rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type, Finset.sum_eq_single u₀]
        · simp only [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single x₀]
          · refine Finset.sum_congr rfl fun y₀ _ ↦ by simp
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (Finset.mem_univ x₀) h
        · intro u' _ hu'; simp [hu']
        · intro h; exact absurd (Finset.mem_univ u₀) h
      rw [hcnt_eq, Nat.cast_sum, Finset.sum_div, hpxu_eq, ← Finset.sum_sub_distrib]
      calc
        |∑ y₀ : Y, (((Finset.univ.filter fun i : Fin N ↦
            (u i, x i, y i) = (u₀, x₀, y₀)).card : ℝ) / (N : ℝ) - (PUXY (u₀, x₀, y₀)).toReal)|
          ≤ ∑ y₀ : Y, |((Finset.univ.filter fun i : Fin N ↦
              (u i, x i, y i) = (u₀, x₀, y₀)).card : ℝ) / (N : ℝ) -
                (PUXY (u₀, x₀, y₀)).toReal| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y₀ : Y, δ_B := Finset.sum_le_sum fun y₀ _ ↦ hx_bd (u₀, x₀, y₀)
        _ = (Fintype.card Y : ℝ) * δ_B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_xu_close : ∀ p : X × U, |(Qd p).toReal - (PXU p).toReal| ≤ δ_XUH := fun ⟨x₀, u₀⟩ ↦
      (h_xu_bound x₀ u₀).trans (by
        calc
          (Fintype.card Y : ℝ) * δ_B
            ≤ (Fintype.card Y : ℝ) * (δ_XUH / (Fintype.card Y : ℝ)) :=
              mul_le_mul_of_nonneg_left (min_le_left _ _) hY_pos.le
          _ = δ_XUH := mul_div_cancel₀ _ hY_pos.ne')
    have h_u_close : ∀ u₀ : U,
        |((Qd.map Prod.snd u₀).toReal) - (PXU.map Prod.snd u₀).toReal| ≤ δ_UH2 := by
      intro u₀
      have hmarg : ∀ M : PMF (X × U), (M.map Prod.snd u₀).toReal = ∑ x₀ : X, (M (x₀, u₀)).toReal :=
        fun M ↦ by
          rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
          rw [Finset.sum_eq_single u₀]
          · simp
          · intro u' _ hu'; simp [hu']
          · intro h; exact absurd (Finset.mem_univ u₀) h
      rw [hmarg Qd, hmarg PXU, ← Finset.sum_sub_distrib]
      calc
        |∑ x₀ : X, ((Qd (x₀, u₀)).toReal - (PXU (x₀, u₀)).toReal)|
          ≤ ∑ x₀ : X, |(Qd (x₀, u₀)).toReal - (PXU (x₀, u₀)).toReal| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x₀ : X, (Fintype.card Y : ℝ) * δ_B :=
              Finset.sum_le_sum fun x₀ _ ↦ h_xu_bound x₀ u₀
        _ = ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) * δ_B := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) *
              (δ_UH2 / ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_pos hX_pos hY_pos).le
        _ = δ_UH2 := mul_div_cancel₀ _ (mul_pos hX_pos hY_pos).ne'
    have hH1 := hd_XUH Qd PXU h_xu_close
    have hH2 := hd_UH2 (Qd.map Prod.snd) (PXU.map Prod.snd) h_u_close
    have hcond_le : condEntropyBase2 Qd ≤ R₁ + ε / 2 := by
      have heq : ∀ M : PMF (X × U), condEntropyBase2 M =
          (pmfShannonEntropyReal M - pmfShannonEntropyReal (M.map Prod.snd)) / Real.log 2 :=
        fun M ↦ by
          rw [condEntropyBase2_def, jointEntropyBase2_def, jointEntropyBase2_def,
            pmfEntropyBase_def, pmfEntropyBase_def, Nat.cast_ofNat,
            ← pmfShannonEntropyReal_def, ← pmfShannonEntropyReal_def, sub_div]
      rw [abs_lt] at hH1 hH2
      have hdiff_lt : condEntropyBase2 Qd - condEntropyBase2 PXU < ε / 2 := by
        rw [heq Qd, heq PXU, ← sub_div, div_lt_iff₀ hlog2]
        linarith
      have hPXU_le : condEntropyBase2 PXU ≤ R₁ := by
        dsimp only [PXU]
        exact hPUXY_H
      linarith [hPXU_le]
    have hd_good : d ∈ goodCountsXU := by
      refine Finset.mem_filter.mpr ⟨hd_val, ?_⟩
      rw [dite_eq_left_of_eq_true (eq_true hd_val)]
      exact hcond_le
    refine Finset.mem_biUnion.mpr ⟨d, hd_good, ?_⟩
    rw [dite_eq_left_of_eq_true (eq_true hd_val)]
    exact hx_cond
  have h_typY_supp : ∀ y ∈ typY, ∀ i : Fin N, PY (y i) ≠ 0 := by
    intro y hy i h0
    have hcond := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).2).2.1 (y i) h0
    have hpos : 0 < (countsOfSeq y (y i)).val := by
      rw [countsOfSeq_apply]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    exact hpos.ne' hcond
  have h_goodX_prob : ∀ y ∈ typY,
      (1 - η) ≤ ∑ x ∈ goodX (u_hat (enc₂ y)) y,
        (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal := by
    intro y hy
    let c : {c // c ∈ typCountsY} := ⟨countsOfSeq y, (Finset.mem_filter.mp hy).2⟩
    let hy_mem := mem_typeClassFinset_pmfOfCounts hN_pos_nat y
    let j := Classical.choose ((hcb_spec c).2.2.2.2.2 y hy_mem)
    have h_enc : enc₂ y = e₂ ⟨c, j⟩ := by
      dsimp only [enc₂]
      rw [dite_eq_left_of_eq_true (eq_true hy)]
    have hu_eq : u_hat (enc₂ y) = cb_c c j := by
      dsimp only [u_hat]; rw [h_enc, Equiv.symm_apply_apply]
    let u := u_hat (enc₂ y)
    have huy_mem : (fun i ↦ (u i, y i)) ∈ typeClassFinset N (Q_UY_c c) := by
      change (fun i ↦ (u_hat (enc₂ y) i, y i)) ∈ typeClassFinset N (Q_UY_c c)
      rw [hu_eq]
      exact Classical.choose_spec ((hcb_spec c).2.2.2.2.2 y hy_mem)
    let W : Fin N → PMF (U × X × Y) := fun i ↦ (condPMFLeft P (y i)).map fun x₀ ↦ (u i, x₀, y i)
    let embed : (Fin N → X) → (Fin N → U × X × Y) := fun x i ↦ (u i, x i, y i)
    have hembed_inj : Function.Injective embed := fun x₁ x₂ h ↦ funext fun i ↦
      (Prod.mk.inj (Prod.mk.inj (congrFun h i)).2).1
    have hpi_embed : ∀ x : Fin N → X,
        (PMF.pi W (embed x)).toReal =
          (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal := fun x ↦ by
      simp only [PMF.pi_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      congr 1
      dsimp only [W, embed]
      rw [PMF.map_apply, tsum_eq_single (x i)]
      · simp
      · intro x' hx'; simp [show x i ≠ x' by exact hx'.symm]
    have hpi_other : ∀ z : Fin N → U × X × Y, z ∉ Finset.univ.image embed →
        (PMF.pi W z).toReal = 0 := by
      intro z hz
      have hneq : ∃ i : Fin N, (z i).1 ≠ u i ∨ (z i).2.2 ≠ y i := by
        by_contra hall
        push Not at hall
        apply hz
        refine Finset.mem_image.mpr ⟨fun i ↦ (z i).2.1, Finset.mem_univ _, funext fun i ↦ ?_⟩
        exact Prod.ext (hall i).1.symm (Prod.ext rfl (hall i).2.symm)
      obtain ⟨i₀, hi₀⟩ := hneq
      have hW0 : W i₀ (z i₀) = 0 := by
        dsimp only [W]
        rw [PMF.map_apply, tsum_eq_zero_iff]
        intro x₀
        have hne : z i₀ ≠ (u i₀, x₀, y i₀) := by
          intro h
          rcases hi₀ with h1 | h2
          · exact h1 (congrArg Prod.fst h)
          · exact h2 (congrArg (fun q ↦ q.2.2) h)
        simp [hne]
      have hpi0 : PMF.pi W z = 0 := by
        rw [PMF.pi_apply]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) hW0
      simp [hpi0]
    have hmean_close : ∀ w : U × X × Y,
        |(∑ i : Fin N, (W i w).toReal) / (N : ℝ) - (PUXY w).toReal| ≤ δ_tail := by
      rintro ⟨u₀, x₀, y₀⟩
      have hWi : ∀ i : Fin N, (W i (u₀, x₀, y₀)).toReal =
          if (u i, y i) = (u₀, y₀) then (condPMFLeft P y₀ x₀).toReal else 0 := fun i ↦ by
        dsimp only [W]
        by_cases huy : (u i, y i) = (u₀, y₀)
        · have hu_i : u i = u₀ := (Prod.mk.inj huy).1
          have hy_i : y i = y₀ := (Prod.mk.inj huy).2
          simp only [huy, ↓reduceIte]
          congr 1
          rw [PMF.map_apply, tsum_eq_single x₀]
          · simp [hu_i, hy_i]
          · intro x' hx'; simp [show x₀ ≠ x' by exact hx'.symm]
        · simp only [huy, ↓reduceIte]
          have h0 : (condPMFLeft P (y i)).map (fun x' ↦ (u i, x', y i)) (u₀, x₀, y₀) = 0 := by
            rw [PMF.map_apply, tsum_eq_zero_iff]
            intro x'
            have hne : (u₀, x₀, y₀) ≠ (u i, x', y i) := fun h ↦
              huy (Prod.ext (Prod.mk.inj h).1.symm (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
            simp [hne]
          simp [h0]
      have hsum_W : (∑ i : Fin N, (W i (u₀, x₀, y₀)).toReal) / (N : ℝ) =
          ((Q_UY_c c) (u₀, y₀)).toReal * (condPMFLeft P y₀ x₀).toReal := by
        simp_rw [hWi, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hcnt := mem_typeClassFinset_iff.mp huy_mem (u₀, y₀)
        rw [mul_div_right_comm, hcnt, mul_comm (N : ℝ), mul_div_cancel_right₀ _ hN_pos.ne']
      rw [hsum_W]
      by_cases hy0 : PY y₀ = 0
      · have hqy0 : ((Q_UY_c c) (u₀, y₀)).toReal = 0 := by
          have hsnd := (hcb_spec c).2.1
          have hmarg : (((Q_UY_c c).map Prod.snd) y₀).toReal =
              ((pmfOfCounts hN_pos_nat c.1 (Finset.mem_filter.mp
                (Finset.mem_filter.mp c.2).1).2) y₀).toReal := by rw [hsnd]
          rw [pmfOfCounts_toReal] at hmarg
          have hcy0 : (c.1 y₀).val = 0 := (Finset.mem_filter.mp c.2).2.1 y₀ hy0
          rw [hcy0, Nat.cast_zero, zero_div] at hmarg
          have hle : ((Q_UY_c c) (u₀, y₀)).toReal ≤ (((Q_UY_c c).map Prod.snd) y₀).toReal := by
            rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
            have hs := Finset.single_le_sum
              (f := fun y' : Y ↦ if y' = y₀ then ((Q_UY_c c) (u₀, y')).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ y₀)
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hs
            exact hs.trans (Finset.single_le_sum (f := fun u' : U ↦
              ∑ y' : Y, if y' = y₀ then ((Q_UY_c c) (u', y')).toReal else 0)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.mem_univ u₀))
          linarith [ENNReal.toReal_nonneg (a := (Q_UY_c c) (u₀, y₀))]
        have hpuxy0 : (PUXY (u₀, x₀, y₀)).toReal = 0 := by
          have hy_puxy : (PUXY.map fun z ↦ z.2.2) y₀ = 0 := by
            have hc1 : PUXY.map (fun z ↦ z.2.2) = PY := by
              dsimp only [PY]; rw [← hPUXY_xy, PMF.map_comp]; rfl
            rwa [hc1]
          have hle : (PUXY (u₀, x₀, y₀)).toReal ≤ ((PUXY.map fun z ↦ z.2.2) y₀).toReal := by
            rw [toReal_map_apply_eq_sum, Fintype.sum_prod_type]
            have hs := Finset.single_le_sum
              (f := fun xy : X × Y ↦ if xy.2 = y₀ then (PUXY (u₀, xy)).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (x₀, y₀))
            rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hs
            exact hs.trans (Finset.single_le_sum (f := fun u' : U ↦
              ∑ xy : X × Y, if xy.2 = y₀ then (PUXY (u', xy)).toReal else 0)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
              (Finset.mem_univ u₀))
          rw [hy_puxy, ENNReal.toReal_zero] at hle
          linarith [ENNReal.toReal_nonneg (a := PUXY (u₀, x₀, y₀))]
        simp [hqy0, hpuxy0, hδ_tail.le]
      · have hmc := hPUXY_mc u₀ x₀ y₀
        have hy_puxy : PUXY.map (fun z ↦ z.2.2) = PY := by
          dsimp only [PY]; rw [← hPUXY_xy, PMF.map_comp]; rfl
        have huy_puxy : PUXY.map (fun z ↦ (z.1, z.2.2)) = PUY := rfl
        rw [hy_puxy, hPUXY_xy, huy_puxy] at hmc
        have hpy_pos : 0 < (PY y₀).toReal := ENNReal.toReal_pos hy0 (PMF.apply_ne_top _ _)
        have hpuxy_eq : (PUXY (u₀, x₀, y₀)).toReal =
            (PUY (u₀, y₀)).toReal * (condPMFLeft P y₀ x₀).toReal := by
          rw [condPMFLeft_toReal P hy0 x₀]
          have h1 : (PUXY (u₀, x₀, y₀)).toReal =
              (PUY (u₀, y₀)).toReal * (P (x₀, y₀)).toReal / (PY y₀).toReal :=
            (eq_div_iff hpy_pos.ne').mpr (by linarith)
          linarith [show (PUY (u₀, y₀)).toReal * (P (x₀, y₀)).toReal / (PY y₀).toReal =
            (PUY (u₀, y₀)).toReal * ((P (x₀, y₀)).toReal / (PY y₀).toReal) by ring]
        have hcond_le : (condPMFLeft P y₀ x₀).toReal ≤ 1 :=
          (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ x₀)).trans_eq
            (PMF.sum_toReal_eq_one (condPMFLeft P y₀))
        have hclose := (hcb_spec c).2.2.1 u₀ y₀
        have h_delta_bd : δ_Y + (Fintype.card U : ℝ) / (N : ℝ) ≤ δ_tail := by
          have ha : δ_Y ≤ δ_B / 4 := min_le_right _ _
          have hb : δ_U_bd ≤ δ_B / 4 := min_le_right _ _
          dsimp only [δ_tail]; linarith
        rw [hpuxy_eq, ← sub_mul, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        calc
          |((Q_UY_c c) (u₀, y₀)).toReal - (PUY (u₀, y₀)).toReal| * (condPMFLeft P y₀ x₀).toReal
            ≤ δ_tail * 1 := mul_le_mul (hclose.trans h_delta_bd) hcond_le
                ENNReal.toReal_nonneg hδ_tail.le
          _ = δ_tail := mul_one δ_tail
    have hbad_sum : ∑ x ∈ Finset.univ \ goodX u y,
        (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal ≤ η := by
      have hbad_le : ∀ x ∈ Finset.univ \ goodX u y,
          (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal ≤
            ∑ w : U × X × Y,
              if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ embed x i = w).card : ℝ) / (N : ℝ) -
                  (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| then
                (PMF.pi W (embed x)).toReal else 0 := by
        intro x hx
        have hnot : ¬ ∀ w : U × X × Y,
            |((Finset.univ.filter fun i : Fin N ↦ (u i, x i, y i) = w).card : ℝ) / (N : ℝ) -
              (PUXY w).toReal| ≤ δ_B := by
          intro hgood
          exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
        push Not at hnot
        obtain ⟨w, hw⟩ := hnot
        have hm := hmean_close w
        have hlt : δ_tail < |((Finset.univ.filter fun i : Fin N ↦ embed x i = w).card : ℝ) /
            (N : ℝ) - (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| := by
          have htri := abs_sub_le
            (((Finset.univ.filter fun i : Fin N ↦ (u i, x i, y i) = w).card : ℝ) / (N : ℝ))
            ((∑ i : Fin N, (W i w).toReal) / (N : ℝ)) (PUXY w).toReal
          dsimp only [embed, δ_tail] at htri hm ⊢
          linarith only [hw, hm, htri]
        rw [← hpi_embed x]
        have hs := Finset.single_le_sum (f := fun w' : U × X × Y ↦
          if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ embed x i = w').card : ℝ) / (N : ℝ) -
              (∑ i : Fin N, (W i w').toReal) / (N : ℝ)| then
            (PMF.pi W (embed x)).toReal else 0)
          (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ w)
        simpa only [hlt, ite_true] using hs
      calc
        ∑ x ∈ Finset.univ \ goodX u y, (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal
          ≤ ∑ x ∈ Finset.univ \ goodX u y, ∑ w : U × X × Y,
              if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ embed x i = w).card : ℝ) / (N : ℝ) -
                  (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| then
                (PMF.pi W (embed x)).toReal else 0 := Finset.sum_le_sum hbad_le
        _ ≤ ∑ x : Fin N → X, ∑ w : U × X × Y,
              if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ embed x i = w).card : ℝ) / (N : ℝ) -
                  (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| then
                (PMF.pi W (embed x)).toReal else 0 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦
              Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        _ = ∑ w : U × X × Y, ∑ x : Fin N → X,
              if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ embed x i = w).card : ℝ) / (N : ℝ) -
                  (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| then
                (PMF.pi W (embed x)).toReal else 0 := Finset.sum_comm
        _ = ∑ w : U × X × Y, ∑ z ∈ Finset.univ.image embed,
              if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ z i = w).card : ℝ) / (N : ℝ) -
                  (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| then
                (PMF.pi W z).toReal else 0 := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            symm
            exact Finset.sum_image fun _ _ _ _ h ↦ hembed_inj h
        _ ≤ ∑ w : U × X × Y, ∑ z : Fin N → U × X × Y,
              if δ_tail < |((Finset.univ.filter fun i : Fin N ↦ z i = w).card : ℝ) / (N : ℝ) -
                  (∑ i : Fin N, (W i w).toReal) / (N : ℝ)| then
                (PMF.pi W z).toReal else 0 := by
            refine Finset.sum_le_sum fun w _ ↦
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
        _ ≤ ∑ _w : U × X × Y, 1 / (4 * (N : ℝ) * δ_tail ^ 2) := Finset.sum_le_sum fun w _ ↦
            pmf_pi_empirical_tail_le hN_pos_nat W w hδ_tail
        _ = (Fintype.card (U × X × Y) : ℝ) / (4 * (N : ℝ) * δ_tail ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
        _ ≤ η := hN_ge_tx
    have hsplit : (∑ x ∈ goodX u y, (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal) +
        (∑ x ∈ Finset.univ \ goodX u y,
          (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal) = 1 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (goodX u y))]
      exact (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i))).sum_toReal_eq_one
    linarith
  -- Average random binning over F : (Fin N → X) → Fin M₁
  let codeOf : ((Fin N → X) → Fin M₁) → WAKCode X Y N M₁ M₂ := fun F ↦
    { enc₁ := F
      enc₂ := enc₂
      dec := fun m ↦
        let S := (candSet (u_hat m.2)).filter fun x ↦ F x = m.1
        if hS : S.Nonempty then Classical.choose hS else x₀_seq N }
  have hcorrect_mem : ∀ (F : (Fin N → X) → Fin M₁) (y : Fin N → Y), y ∈ typY →
      ∀ x ∈ goodX (u_hat (enc₂ y)) y,
      (∀ x' ∈ candSet (u_hat (enc₂ y)), x' ≠ x → F x' ≠ F x) →
      (x, y) ∈ wakCorrectSet (codeOf F) := by
    intro F y hy x hx hnocoll
    rw [wakCorrectSet_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    dsimp only [codeOf]
    let S := (candSet (u_hat (enc₂ y))).filter fun x' ↦ F x' = F x
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hgoodX_sub y hy hx, rfl⟩
    have hS_ne : S.Nonempty := ⟨x, hxS⟩
    split_ifs with hS_ne'
    · obtain ⟨hmin_cand, hmin_F⟩ := Finset.mem_filter.mp (Classical.choose_spec hS_ne')
      by_contra hne
      exact hnocoll (Classical.choose hS_ne') hmin_cand hne hmin_F
    · exact absurd hS_ne hS_ne'
  let eXY : ((Fin N → X) × (Fin N → Y)) ≃ (Fin N → X × Y) :=
    { toFun := fun z i ↦ (z.1 i, z.2 i)
      invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hF_lower : ∀ F : (Fin N → X) → Fin M₁,
      (∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
        if ∀ x' ∈ candSet (u_hat (enc₂ y)), x' ≠ x → F x' ≠ F x then
          (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal
        else 0) ≤ wakCorrectProb P (codeOf F) := fun F ↦ by
    rw [wakCorrectProb_def]
    calc
      (∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
          if ∀ x' ∈ candSet (u_hat (enc₂ y)), x' ≠ x → F x' ≠ F x then
            (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal
          else 0)
        ≤ ∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
            if (x, y) ∈ wakCorrectSet (codeOf F) then
              (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal
            else 0 := by
            refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦ ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact absurd (hcorrect_mem F y hy x hx h1) h2
            · exact ENNReal.toReal_nonneg
            · exact le_rfl
      _ = ∑ z ∈ typY.biUnion fun y ↦ (goodX (u_hat (enc₂ y)) y).image fun x ↦ (x, y),
            if z ∈ wakCorrectSet (codeOf F) then
              (PMF.pi (fun _ : Fin N ↦ P) (eXY z)).toReal else 0 := by
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ (Prod.mk.inj h).1)]
              rfl
            · intro y₁ _ y₂ _ hne
              refine Finset.disjoint_left.mpr fun z h1 h2 ↦ hne ?_
              rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
              exact (Prod.mk.inj h2').2.symm
      _ ≤ ∑ z : (Fin N → X) × (Fin N → Y),
            if z ∈ wakCorrectSet (codeOf F) then
              (PMF.pi (fun _ : Fin N ↦ P) (eXY z)).toReal else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by split_ifs <;> positivity
      _ = ∑ z ∈ wakCorrectSet (codeOf F),
            (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (z.1 i, z.2 i))).toReal := by
          rw [← Finset.sum_filter]
          congr 1; ext z; simp
  have havg_prob : (1 - η) ^ 3 ≤
      (∑ F : (Fin N → X) → Fin M₁, wakCorrectProb P (codeOf F)) /
        (Fintype.card ((Fin N → X) → Fin M₁) : ℝ) := by
    have hcardF_pos : (0 : ℝ) < (Fintype.card ((Fin N → X) → Fin M₁) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [le_div_iff₀ hcardF_pos]
    have hbin_y : ∀ y ∈ typY, ∀ x ∈ goodX (u_hat (enc₂ y)) y,
        (1 - η) * (Fintype.card ((Fin N → X) → Fin M₁) : ℝ) ≤
          ((Finset.univ.filter fun F : (Fin N → X) → Fin M₁ ↦
            ∀ x' ∈ candSet (u_hat (enc₂ y)), x' ≠ x → F x' ≠ F x).card : ℝ) := by
      intro y _ x _
      have h1 := random_binning_collision_avg hM₁_pos (candSet (u_hat (enc₂ y))) x
      have herase : (((candSet (u_hat (enc₂ y))).erase x).card : ℝ) / (M₁ : ℝ) ≤ η := by
        have hle1 : (((candSet (u_hat (enc₂ y))).erase x).card : ℝ) ≤
            ((candSet (u_hat (enc₂ y))).card : ℝ) := by
          exact_mod_cast Finset.card_erase_le
        have hle2 := (hle1.trans (hcand_card _))
        exact (div_le_div_of_nonneg_right hle2 (Nat.cast_pos.mpr hM₁_pos).le).trans hM₁_inv_le
      exact (mul_le_mul_of_nonneg_right (by linarith) hcardF_pos.le).trans h1
    have hgood_sum : (1 - η) ^ 2 ≤
        ∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
          (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal := by
      have h1 : ∀ y ∈ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal * (1 - η) ≤
          ∑ x ∈ goodX (u_hat (enc₂ y)) y,
            (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal := fun y hy ↦ by
        have hrew : ∑ x ∈ goodX (u_hat (enc₂ y)) y,
            (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal =
            (PMF.pi (fun _ : Fin N ↦ PY) y).toReal *
              ∑ x ∈ goodX (u_hat (enc₂ y)) y,
                (PMF.pi (fun i : Fin N ↦ condPMFLeft P (y i)) x).toReal := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          exact pi_prod_eq_pi_snd_mul_pi_condLeft P x y (h_typY_supp y hy)
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (h_goodX_prob y hy) ENNReal.toReal_nonneg
      calc
        (1 - η) ^ 2 = (1 - η) * (1 - η) := by ring
        _ ≤ (∑ y ∈ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal) * (1 - η) :=
            mul_le_mul_of_nonneg_right h_typY_tail (by linarith)
        _ = ∑ y ∈ typY, (PMF.pi (fun _ : Fin N ↦ PY) y).toReal * (1 - η) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
              (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal :=
            Finset.sum_le_sum h1
    calc
      (1 - η) ^ 3 * (Fintype.card ((Fin N → X) → Fin M₁) : ℝ)
        = (1 - η) ^ 2 * ((1 - η) * (Fintype.card ((Fin N → X) → Fin M₁) : ℝ)) := by ring
      _ ≤ (∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
              (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal) *
            ((1 - η) * (Fintype.card ((Fin N → X) → Fin M₁) : ℝ)) :=
          mul_le_mul_of_nonneg_right hgood_sum (mul_nonneg (by linarith) hcardF_pos.le)
      _ = ∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
            (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal *
              ((1 - η) * (Fintype.card ((Fin N → X) → Fin M₁) : ℝ)) := by
          simp_rw [Finset.sum_mul]
      _ ≤ ∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
            (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal *
              ((Finset.univ.filter fun F : (Fin N → X) → Fin M₁ ↦
                ∀ x' ∈ candSet (u_hat (enc₂ y)), x' ≠ x → F x' ≠ F x).card : ℝ) := by
          refine Finset.sum_le_sum fun y hy ↦ Finset.sum_le_sum fun x hx ↦
            mul_le_mul_of_nonneg_left (hbin_y y hy x hx) ENNReal.toReal_nonneg
      _ = ∑ F : (Fin N → X) → Fin M₁, ∑ y ∈ typY, ∑ x ∈ goodX (u_hat (enc₂ y)) y,
            if ∀ x' ∈ candSet (u_hat (enc₂ y)), x' ≠ x → F x' ≠ F x then
              (PMF.pi (fun _ : Fin N ↦ P) (fun i ↦ (x i, y i))).toReal
            else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ F : (Fin N → X) → Fin M₁, wakCorrectProb P (codeOf F) :=
          Finset.sum_le_sum fun F _ ↦ hF_lower F
  have hfun_ne : (Finset.univ : Finset ((Fin N → X) → Fin M₁)).Nonempty :=
    ⟨fun _ ↦ ⟨0, hM₁_pos⟩, Finset.mem_univ _⟩
  have hsum_ge : ∑ _F : (Fin N → X) → Fin M₁, (1 - η) ^ 3 ≤
      ∑ F : (Fin N → X) → Fin M₁, wakCorrectProb P (codeOf F) := by
    have hcardF_pos : (0 : ℝ) < (Fintype.card ((Fin N → X) → Fin M₁) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (le_div_iff₀ hcardF_pos).mp havg_prob
  obtain ⟨F_best, _, hPc_best⟩ := Finset.exists_le_of_sum_le hfun_ne hsum_ge
  have herr_lt : wakErrorProb P (codeOf F_best) < ε := by
    have hpow : 1 - 3 * η ≤ (1 - η) ^ 3 := by
      have hdiff : (1 - η) ^ 3 - (1 - 3 * η) = η ^ 2 * (3 - η) := by ring
      have hnonneg : 0 ≤ η ^ 2 * (3 - η) :=
        mul_nonneg (sq_nonneg η) (by linarith only [hη_le])
      linarith only [hdiff, hnonneg]
    rw [wakErrorProb_def]
    linarith only [hpow, hPc_best, hη_eps]
  exact ⟨M₁, M₂, codeOf F_best, hM₁_pos, hM₂_pos, hM₁_rate, hM₂_rate, herr_lt⟩

/-- Theorem 1 direct part (Eq. (2), `main.tex:280`):
$\mathcal{R} \subseteq \mathcal{R}_{\mathrm{WAK}}$. -/
theorem wakSingleLetterRegion_subset_wakAchievableRegion {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (P : PMF (X × Y)) :
    wakSingleLetterRegion P ⊆ wakAchievableRegion P := by
  classical
  rintro ⟨R₁, R₂⟩ hr
  have hr' : (R₁, R₂) ∈ wakSingleLetterRegion P := hr
  obtain ⟨PUXY₀, _, _, hPUXY₀_H, hPUXY₀_mi⟩ := hr
  have hR₁_nn : 0 ≤ R₁ := (condEntropyBase2_nonneg _).trans hPUXY₀_H
  have hR₂_nn : 0 ≤ R₂ := (jointMutualInfoBase2_nonneg _).trans hPUXY₀_mi
  have hN_seq : ∀ k : ℕ, ∃ N_k : ℕ, ∀ n : ℕ, N_k ≤ n →
      ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y (n + 1) M₁ M₂),
        0 < M₁ ∧ 0 < M₂ ∧
        Real.logb 2 M₁ / ((n + 1 : ℕ) : ℝ) ≤ R₁ + 1 / ((k + 1 : ℕ) : ℝ) ∧
        Real.logb 2 M₂ / ((n + 1 : ℕ) : ℝ) ≤ R₂ + 1 / ((k + 1 : ℕ) : ℝ) ∧
        wakErrorProb P C < 1 / ((k + 1 : ℕ) : ℝ) := fun k ↦
    exists_wakCode_small_error hr' (by positivity : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ))
  let N_raw : ℕ → ℕ := fun k ↦ Classical.choose (hN_seq k)
  let N_inc : ℕ → ℕ := Nat.rec (N_raw 0) (fun k prev ↦ max (prev + 1) (N_raw (k + 1)))
  have hN_inc_step : ∀ k : ℕ, N_inc k < N_inc (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N_inc k)) (le_max_left _ _)
  have hN_inc_ge_id : ∀ k : ℕ, k ≤ N_inc k := fun k ↦ by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (ih.trans_lt (hN_inc_step k))
  have hN_inc_ge_raw : ∀ k : ℕ, N_raw k ≤ N_inc k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let filt : ℕ → Finset ℕ := fun n ↦
    @Finset.filter ℕ (fun j ↦ N_inc j ≤ n) (fun j ↦ Nat.decLe (N_inc j) n)
      (Finset.range (n + 1))
  let kOf : ℕ → ℕ := fun n ↦
    @dite ℕ (N_inc 0 ≤ n) (Nat.decLe (N_inc 0) n)
      (fun hn ↦ (filt n).max'
        ⟨0, (@Finset.mem_filter ℕ _ (fun j ↦ Nat.decLe (N_inc j) n) _ _).mpr
          ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩⟩)
      (fun _ ↦ 0)
  have hkOf_spec : ∀ n : ℕ, N_inc 0 ≤ n → N_raw (kOf n) ≤ n := fun n hn ↦ by
    dsimp only [kOf]
    split_ifs
    have hmem := Finset.max'_mem (filt n)
      ⟨0, (@Finset.mem_filter ℕ _ (fun j ↦ Nat.decLe (N_inc j) n) _ _).mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos n), hn⟩⟩
    exact (hN_inc_ge_raw _).trans
      ((@Finset.mem_filter ℕ _ (fun j ↦ Nat.decLe (N_inc j) n) _ _).mp hmem).2
  have hkOf_ge : ∀ K n : ℕ, N_inc K ≤ n → K ≤ kOf n := by
    intro K n hn
    have hn0 : N_inc 0 ≤ n := by
      have hmono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → N_inc j₁ ≤ N_inc j₂ := fun j₁ j₂ h ↦ by
        induction h with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hN_inc_step _).le
      exact (hmono 0 K (Nat.zero_le K)).trans hn
    dsimp only [kOf]
    split_ifs
    exact Finset.le_max' (filt n) K
      ((@Finset.mem_filter ℕ _ (fun j ↦ Nat.decLe (N_inc j) n) _ _).mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_inc_ge_id K).trans hn)), hn⟩)
  obtain ⟨xy₀, _⟩ := P.support_nonempty
  have hcode : ∀ n : ℕ, ∃ (M₁ M₂ : ℕ) (C : WAKCode X Y (n + 1) M₁ M₂),
      0 < M₁ ∧ 0 < M₂ ∧
      (N_inc 0 ≤ n → Real.logb 2 M₁ / ((n + 1 : ℕ) : ℝ) ≤ R₁ + 1 / ((kOf n + 1 : ℕ) : ℝ)) ∧
      (N_inc 0 ≤ n → Real.logb 2 M₂ / ((n + 1 : ℕ) : ℝ) ≤ R₂ + 1 / ((kOf n + 1 : ℕ) : ℝ)) ∧
      (N_inc 0 ≤ n → wakErrorProb P C < 1 / ((kOf n + 1 : ℕ) : ℝ)) ∧
      (¬ N_inc 0 ≤ n → M₁ = 1 ∧ M₂ = 1) := by
    intro n
    rcases Nat.lt_or_ge n (N_inc 0) with hlt | hn
    · have hnot : ¬ N_inc 0 ≤ n := not_le.mpr hlt
      refine ⟨1, 1, ⟨fun _ ↦ ⟨0, Nat.one_pos⟩, fun _ ↦ ⟨0, Nat.one_pos⟩, fun _ _ ↦ xy₀.1⟩,
        Nat.one_pos, Nat.one_pos, fun h ↦ absurd h hnot, fun h ↦ absurd h hnot,
        fun h ↦ absurd h hnot, fun _ ↦ ⟨rfl, rfl⟩⟩
    · obtain ⟨M₁, M₂, C, hM₁, hM₂, hr1, hr2, herr⟩ :=
        Classical.choose_spec (hN_seq (kOf n)) n (hkOf_spec n hn)
      exact ⟨M₁, M₂, C, hM₁, hM₂, fun _ ↦ hr1, fun _ ↦ hr2, fun _ ↦ herr, fun h ↦ absurd hn h⟩
  let M₁ : ℕ → ℕ := fun n ↦ Classical.choose (hcode n)
  let M₂ : ℕ → ℕ := fun n ↦ Classical.choose (Classical.choose_spec (hcode n))
  let C : ∀ n, WAKCode X Y (n + 1) (M₁ n) (M₂ n) := fun n ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hcode n)))
  have hspec : ∀ n : ℕ, 0 < M₁ n ∧ 0 < M₂ n ∧
      (N_inc 0 ≤ n → Real.logb 2 (M₁ n) / ((n + 1 : ℕ) : ℝ) ≤ R₁ + 1 / ((kOf n + 1 : ℕ) : ℝ)) ∧
      (N_inc 0 ≤ n → Real.logb 2 (M₂ n) / ((n + 1 : ℕ) : ℝ) ≤ R₂ + 1 / ((kOf n + 1 : ℕ) : ℝ)) ∧
      (N_inc 0 ≤ n → wakErrorProb P (C n) < 1 / ((kOf n + 1 : ℕ) : ℝ)) ∧
      (¬ N_inc 0 ≤ n → M₁ n = 1 ∧ M₂ n = 1) := fun n ↦
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcode n)))
  have hbdd₁ : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) := by
    refine ⟨R₁ + 1, eventually_atTop.mpr ⟨N_inc 0, fun n hn ↦ ?_⟩⟩
    have hle := (hspec n).2.2.1 hn
    have hinv : (1 : ℝ) / ((kOf n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos (kOf n)
    push_cast at hle hinv ⊢
    exact hle.trans (add_le_add (le_refl R₁) hinv)
  have hbdd₂ : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) := by
    refine ⟨R₂ + 1, eventually_atTop.mpr ⟨N_inc 0, fun n hn ↦ ?_⟩⟩
    have hle := (hspec n).2.2.2.1 hn
    have hinv : (1 : ℝ) / ((kOf n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.succ_pos (kOf n)
    push_cast at hle hinv ⊢
    exact hle.trans (add_le_add (le_refl R₂) hinv)
  have hlim₁ : limsup (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) atTop ≤ R₁ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    have hK_inv : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) < δ := by
      have h1 : (1 : ℝ) / δ < ((K + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_succ_self K)
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hcb₁ : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ Real.logb 2 (M₁ n) / (n + 1 : ℝ)) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun n ↦
        div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (hspec n).1)) (by positivity)
    refine Filter.limsup_le_of_le hcb₁ (eventually_atTop.mpr ⟨N_inc K, fun n hn ↦ ?_⟩)
    have hn0 : N_inc 0 ≤ n := by
      have hmono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → N_inc j₁ ≤ N_inc j₂ := fun j₁ j₂ h ↦ by
        induction h with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hN_inc_step _).le
      exact (hmono 0 K (Nat.zero_le K)).trans hn
    have hle := (hspec n).2.2.1 hn0
    have hinv : (1 : ℝ) / ((kOf n + 1 : ℕ) : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hkOf_ge K n hn))
    push_cast at hle hinv hK_inv ⊢
    linarith
  have hlim₂ : limsup (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) atTop ≤ R₂ := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    have hK_inv : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) < δ := by
      have h1 : (1 : ℝ) / δ < ((K + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_succ_self K)
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hcb₂ : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ Real.logb 2 (M₂ n) / (n + 1 : ℝ)) :=
      Filter.isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun n ↦
        div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast (hspec n).2.1)) (by positivity)
    refine Filter.limsup_le_of_le hcb₂ (eventually_atTop.mpr ⟨N_inc K, fun n hn ↦ ?_⟩)
    have hn0 : N_inc 0 ≤ n := by
      have hmono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → N_inc j₁ ≤ N_inc j₂ := fun j₁ j₂ h ↦ by
        induction h with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hN_inc_step _).le
      exact (hmono 0 K (Nat.zero_le K)).trans hn
    have hle := (hspec n).2.2.2.1 hn0
    have hinv : (1 : ℝ) / ((kOf n + 1 : ℕ) : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hkOf_ge K n hn))
    push_cast at hle hinv hK_inv ⊢
    linarith
  have herr_tendsto : Tendsto (fun n ↦ wakErrorProb P (C n)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    have hK_inv : (1 : ℝ) / ((K + 1 : ℕ) : ℝ) < δ := by
      have h1 : (1 : ℝ) / δ < ((K + 1 : ℕ) : ℝ) := hK.trans (by exact_mod_cast Nat.lt_succ_self K)
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_iff₀ (by positivity)]
      linarith
    refine ⟨N_inc K, fun n hn ↦ ?_⟩
    have hn0 : N_inc 0 ≤ n := by
      have hmono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → N_inc j₁ ≤ N_inc j₂ := fun j₁ j₂ h ↦ by
        induction h with
        | refl => exact le_rfl
        | step _ ih => exact ih.trans (hN_inc_step _).le
      exact (hmono 0 K (Nat.zero_le K)).trans hn
    have hlt := (hspec n).2.2.2.2.1 hn0
    have hinv : (1 : ℝ) / ((kOf n + 1 : ℕ) : ℝ) ≤ 1 / ((K + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (hkOf_ge K n hn))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (wakErrorProb_nonneg P (C n))]
    push_cast at hlt hinv hK_inv ⊢
    linarith
  exact ⟨M₁, M₂, C, fun n ↦ ⟨(hspec n).1, (hspec n).2.1⟩, hbdd₁, hbdd₂, hlim₁, hlim₂, herr_tendsto⟩

/-- **Theorem 1** (Eq. (2), `main.tex:280`): the operational achievable rate region of the
Wyner–Ahlswede–Körner network equals the single-letter region:
$$\mathcal{R}_{\mathrm{WAK}} = \mathcal{R}.$$ -/
theorem wakAchievableRegion_eq_wakSingleLetterRegion {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] (P : PMF (X × Y)) :
    wakAchievableRegion P = wakSingleLetterRegion P :=
  Set.Subset.antisymm (wakAchievableRegion_subset_wakSingleLetterRegion P)
    (wakSingleLetterRegion_subset_wakAchievableRegion P)

end AchievableRegionDirect

end Papers.arxiv_2209_10275
