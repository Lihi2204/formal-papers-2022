module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldon Chung, Kasper Green Larsen, "Stronger
   3SUM-Indexing Lower Bounds", arXiv:2203.09334, https://arxiv.org/abs/2203.09334, DOI:
   https://doi.org/10.1137/1.9781611977554.ch19. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09334.SumsetIndependence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cell-Sampling Lower Bounds for Non-Adaptive $3\mathrm{SUM}$-Indexing

This module formalizes Section 4 (`nonadaptive.tex:1-18`) of Eldon Chung and Kasper Green Larsen,
*Stronger 3SUM-Indexing Lower Bounds* (`arXiv:2203.09334`), proving Theorem 4
(, `intro.tex:68-71`) and deriving Golovnev et al.'s non-adaptive bound
Theorem 1 (, `intro.tex:39-42`) strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. **Cell-sampling double-counting bound**: averaging over all `Δ`-cell subsets `C ⊆ Fin S` for
   `Δ = ⌊n / (2 * w)⌋` exhibits a fixed cell subset `C*` of size `Δ` answering a query subset
   `Q_all ⊆ G` with `|G| * (S - T).choose (Δ - T) ≤ S.choose Δ * |Q_all|`.
2. **Entropy / profile-counting contradiction via Lemma 3**: if `n ≤ |Q_all|`, restricting to an
   `n`-element subset `Q ⊆ Q_all` realizes all `2 ^ n` Boolean answer profiles by
   `card_restrictedProfiles_threeSumIndexing_eq`, whereas `C*` stores at most `Δ * w ≤ n / 2 < n`
   bits (`NonAdaptiveScheme.card_restrictedProfiles_le`). Thus `|Q_all| < n`, forcing
   `(1 / 8) * min (log₂ |G| / log₂(S * w / n)) (n / w) ≤ T`.
3. **Theorem 1**: under `n ≤ S` and `4 * n ^ 2 ≤ |G|`, splitting on
   `((S * w) / n) ^ 2 ≥ n` vs. `< n` yields `(1 / 32) * (log₂ n / log₂(S * w / n)) ≤ T`.

## Main results

* `Papers.arxiv_2203_09334.nonAdaptive_threeSum_lower_bound`: Theorem 4
  (, `intro.tex:68-71`, `nonadaptive.tex:4-18`).
* `Papers.arxiv_2203_09334.nonAdaptive_threeSum_previous_lower_bound`: Theorem 1
  (, `intro.tex:39-42`).
* `Papers.arxiv_2203_09334.exists_nonAdaptive_threeSum_witness`: non-degenerate intended-domain
  joint-hypothesis witness at `n = 2`, `G = ZMod 16`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2203_09334

open PaperLib PaperLib.CellProbe

/-! ### 1. Combinatorial Cell-Sampling Helpers -/

section CellSamplingHelpers

private lemma card_powersetCard_filter_subset {S : ℕ} (P : Finset (Fin S)) {Δ : ℕ}
    (hPΔ : P.card ≤ Δ) :
    (((Finset.univ : Finset (Fin S)).powersetCard Δ).filter fun C ↦ P ⊆ C).card =
      (S - P.card).choose (Δ - P.card) := by
  have hsdiff : ((Finset.univ : Finset (Fin S)) \ P).card = S - P.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ P), Finset.card_univ,
      Fintype.card_fin]
  rw [← hsdiff, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun C _ ↦ C \ P) ?_ ?_ ?_
  · intro C hC
    rcases Finset.mem_filter.mp hC with ⟨hCΔ, hPC⟩
    rcases Finset.mem_powersetCard.mp hCΔ with ⟨hCU, hcard⟩
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.sdiff_subset_sdiff hCU Finset.Subset.rfl,
       by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPC, hcard]⟩
  · intro C₁ hC₁ C₂ hC₂ heq
    rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hC₁).2, heq,
      Finset.union_sdiff_of_subset (Finset.mem_filter.mp hC₂).2]
  · intro E hE
    rcases Finset.mem_powersetCard.mp hE with ⟨hEU, hEcard⟩
    have hdisj : Disjoint P E := Disjoint.mono_right hEU disjoint_sdiff_self_right
    refine ⟨P ∪ E, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_left⟩,
      Finset.union_sdiff_cancel_left hdisj⟩
    rw [Finset.card_union_of_disjoint hdisj, hEcard]
    omega

private lemma exists_superset_card_eq_fin {S T : ℕ} (P₀ : Finset (Fin S))
    (hP₀ : P₀.card ≤ T) (hTS : T ≤ S) :
    ∃ P : Finset (Fin S), P₀ ⊆ P ∧ P.card = T := by
  have hsdiff : T - P₀.card ≤ ((Finset.univ : Finset (Fin S)) \ P₀).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ P₀), Finset.card_univ,
      Fintype.card_fin]
    omega
  obtain ⟨E, hEsub, hEcard⟩ := Finset.exists_subset_card_eq hsdiff
  have hdisj : Disjoint P₀ E := Disjoint.mono_right hEsub disjoint_sdiff_self_right
  refine ⟨P₀ ∪ E, Finset.subset_union_left, ?_⟩
  rw [Finset.card_union_of_disjoint hdisj, hEcard]
  omega

private lemma pow_mul_choose_le_pow_mul_choose_sub {S Δ T : ℕ} (hTΔ : T ≤ Δ) (hΔS : Δ ≤ S) :
    ∀ k : ℕ, k ≤ T →
      (Δ + 1 - T) ^ k * Nat.choose S Δ ≤ S ^ k * Nat.choose (S - k) (Δ - k)
  | 0, _ => by simp
  | k + 1, hk => by
    have ih := pow_mul_choose_le_pow_mul_choose_sub hTΔ hΔS k (Nat.le_of_succ_le hk)
    let m : ℕ := Δ + 1 - T
    have hm_le : m ≤ Δ - k := by dsimp [m]; omega
    have hid : (S - k) * Nat.choose (S - (k + 1)) (Δ - (k + 1)) =
        Nat.choose (S - k) (Δ - k) * (Δ - k) := by
      have h := Nat.add_one_mul_choose_eq (S - (k + 1)) (Δ - (k + 1))
      rwa [show S - (k + 1) + 1 = S - k by omega, show Δ - (k + 1) + 1 = Δ - k by omega] at h
    have hstep : m * Nat.choose (S - k) (Δ - k) ≤
        S * Nat.choose (S - (k + 1)) (Δ - (k + 1)) := by
      calc
        m * Nat.choose (S - k) (Δ - k)
          ≤ (Δ - k) * Nat.choose (S - k) (Δ - k) := Nat.mul_le_mul_right _ hm_le
        _ = Nat.choose (S - k) (Δ - k) * (Δ - k) := Nat.mul_comm _ _
        _ = (S - k) * Nat.choose (S - (k + 1)) (Δ - (k + 1)) := hid.symm
        _ ≤ S * Nat.choose (S - (k + 1)) (Δ - (k + 1)) := Nat.mul_le_mul_right _ (Nat.sub_le S k)
    calc
      m ^ (k + 1) * Nat.choose S Δ
        = m * (m ^ k * Nat.choose S Δ) := by ring
      _ ≤ m * (S ^ k * Nat.choose (S - k) (Δ - k)) := Nat.mul_le_mul_left m ih
      _ = S ^ k * (m * Nat.choose (S - k) (Δ - k)) := by ring
      _ ≤ S ^ k * (S * Nat.choose (S - (k + 1)) (Δ - (k + 1))) := Nat.mul_le_mul_left _ hstep
      _ = S ^ (k + 1) * Nat.choose (S - (k + 1)) (Δ - (k + 1)) := by ring

private lemma logb_two_le_four_mul_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 4 * Real.sqrt x := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_le : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at hhalf
      have hexp_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ 2 * Real.exp (1 / 2 : ℝ))
      have hcancel : (Real.exp (1 / 2 : ℝ))⁻¹ * (2 * Real.exp (1 / 2 : ℝ)) = 2 := by field_simp
      linarith
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp_le
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hlog_sqrt : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
    refine (Real.log_le_iff_le_exp hsqrt_pos).mpr ?_
    linarith [Real.add_one_le_exp (Real.sqrt x)]
  have hlog_x : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
  nlinarith

end CellSamplingHelpers

/-! ### 2. Theorem 4 and Theorem 1 -/

section NonAdaptiveTheorems

/-- **Theorem 4 (, `intro.tex:68-71`, `nonadaptive.tex:4-18`)**: any
non-adaptive `(S, w, T)`-cell-probe scheme solving `threeSumIndexing G n` over a finite abelian
group `G` with `1 ≤ n`, `1 ≤ w`, and `4 * n ^ 2 ≤ |G|` satisfies
`(1 / 8) * min (log₂ |G| / log₂(S * w / n)) (n / w) ≤ T`. -/
theorem nonAdaptive_threeSum_lower_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n S w T : ℕ}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (hG : 4 * n ^ 2 ≤ Fintype.card G)
    {D : NonAdaptiveScheme (ThreeSumInput G n) G Bool S w T}
    (hSolves : D.Solves (threeSumIndexing G n)) :
    (1 / 8 : ℝ) *
        min (Real.logb 2 (Fintype.card G : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ)))
          ((n : ℝ) / (w : ℝ)) ≤ (T : ℝ) := by
  have hStaticSolves : D.toStaticScheme.Solves (threeSumIndexing G n) :=
    D.solves_toStaticScheme_iff.mpr hSolves
  have hStaticProbes : D.toStaticScheme.WithinProbes T := D.withinProbes_toStaticScheme
  have h2n_le_G : 2 * n ≤ Fintype.card G := by nlinarith
  have hT1 : 1 ≤ T :=
    one_le_probes_of_solves_threeSumIndexing hn h2n_le_G hStaticSolves hStaticProbes
  have h2n_le_Sw : 2 * n ≤ S * w :=
    two_mul_le_space_mul_word_of_four_mul_sq_le_card hn hG hStaticSolves
  have hratio_ge2 : (2 : ℝ) ≤ ((S : ℝ) * (w : ℝ)) / (n : ℝ) :=
    two_le_space_mul_word_div_of_four_mul_sq_le_card hn hG hStaticSolves
  have hlog_denom_ge1 : (1 : ℝ) ≤ Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ)) :=
    one_le_logb_space_mul_word_div_of_four_mul_sq_le_card hn hG hStaticSolves
  -- Step 1: Handle small `n / w < 4` directly via `1 ≤ T`.
  by_cases hnw4 : n < 4 * w
  · have hnw_le : (n : ℝ) / (w : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hw)]
      have : (n : ℝ) ≤ 4 * (w : ℝ) := by exact_mod_cast hnw4.le
      linarith
    have hmin_le : min (Real.logb 2 (Fintype.card G : ℝ) /
        Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ((n : ℝ) / (w : ℝ)) ≤ 4 :=
      (min_le_right _ _).trans hnw_le
    have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    linarith
  · push Not at hnw4
    -- Step 2: Set `Δ = n / (2 * w) ≥ 2`; handle `Δ < 2 * T` (`T > Δ / 2`).
    let Δ : ℕ := n / (2 * w)
    have hΔ_ge2 : 2 ≤ Δ := by
      dsimp [Δ]
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * w)).mpr (by omega)
    have hΔw_lt_n : Δ * w < n := by
      have hmul : Δ * (2 * w) ≤ n := Nat.div_mul_le_self n (2 * w)
      have : 1 ≤ Δ * w := Nat.mul_pos (by omega : 0 < Δ) hw
      nlinarith
    have hΔ_lt_S : Δ < S := by
      by_contra hge
      push Not at hge
      have hSw_le : S * w ≤ Δ * w := Nat.mul_le_mul_right w hge
      omega
    have h4wΔ_gt : n < 4 * w * Δ := by
      have hdiv_lt : n < 2 * w * (Δ + 1) := Nat.lt_mul_div_succ n (by omega : 0 < 2 * w)
      have hΔ1 : Δ + 1 ≤ 2 * Δ := by omega
      calc
        n < 2 * w * (Δ + 1) := hdiv_lt
        _ ≤ 2 * w * (2 * Δ) := Nat.mul_le_mul_left _ hΔ1
        _ = 4 * w * Δ := by ring
    by_cases h2T : Δ < 2 * T
    · have hn_le_8wT : n ≤ 8 * w * T := by
        have hΔ_le : Δ ≤ 2 * T := h2T.le
        calc
          n ≤ 4 * w * Δ := h4wΔ_gt.le
          _ ≤ 4 * w * (2 * T) := Nat.mul_le_mul_left _ hΔ_le
          _ = 8 * w * T := by ring
      have hnw_le : (1 / 8 : ℝ) * ((n : ℝ) / (w : ℝ)) ≤ (T : ℝ) := by
        have hw_pos : (0 : ℝ) < w := Nat.cast_pos.mpr hw
        rw [mul_div_assoc', div_le_iff₀ hw_pos]
        have hnR : (n : ℝ) ≤ 8 * (w : ℝ) * (T : ℝ) := by exact_mod_cast hn_le_8wT
        linarith
      exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans hnw_le
    · push Not at h2T
      -- Step 3: Cell-sampling double-counting for `2 * T ≤ Δ < S`.
      have hTΔ : T ≤ Δ := by omega
      have hΔS : Δ ≤ S := hΔ_lt_S.le
      let Fams : Finset (Finset (Fin S)) := (Finset.univ : Finset (Fin S)).powersetCard Δ
      have hFams_card : Fams.card = S.choose Δ := by
        simp [Fams]
      let ansSet : Finset (Fin S) → Finset G :=
        fun C ↦ (Finset.univ : Finset G).filter fun z ↦ D.probeCells z ⊆ C
      have hdouble :
          ∑ C ∈ Fams, (ansSet C).card =
            ∑ z : G, (Fams.filter fun C ↦ D.probeCells z ⊆ C).card := by
        simp_rw [ansSet, Finset.card_filter]
        exact Finset.sum_comm
      have hz_ge : ∀ z : G,
          (S - T).choose (Δ - T) ≤ (Fams.filter fun C ↦ D.probeCells z ⊆ C).card := by
        intro z
        obtain ⟨Pz, hPz_sub, hPz_card⟩ :=
          exists_superset_card_eq_fin (D.probeCells z) (D.card_probeCells_le z) (hTΔ.trans hΔS)
        have hsub_filt : Fams.filter (fun C ↦ Pz ⊆ C) ⊆
            Fams.filter (fun C ↦ D.probeCells z ⊆ C) := fun C hC ↦
          Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hC).1, hPz_sub.trans (Finset.mem_filter.mp hC).2⟩
        have hcard_Pz : (Fams.filter fun C ↦ Pz ⊆ C).card = (S - T).choose (Δ - T) := by
          simpa [Fams, hPz_card] using card_powersetCard_filter_subset Pz (by omega)
        rw [← hcard_Pz]
        exact Finset.card_le_card hsub_filt
      have hsum_ge : Fintype.card G * (S - T).choose (Δ - T) ≤ ∑ C ∈ Fams, (ansSet C).card := by
        rw [hdouble]
        calc
          Fintype.card G * (S - T).choose (Δ - T)
            = ∑ _z : G, (S - T).choose (Δ - T) := by simp
          _ ≤ ∑ z : G, (Fams.filter fun C ↦ D.probeCells z ⊆ C).card :=
              Finset.sum_le_sum fun z _ ↦ hz_ge z
      have hchoose_pos : 0 < S.choose Δ := Nat.choose_pos hΔS
      have hFams_ne : Fams.Nonempty := Finset.card_pos.mp (by omega)
      -- Average to find `C* ∈ Fams` with `|G| * (S - T).choose (Δ - T) ≤ S.choose Δ * |ansSet C*|`.
      obtain ⟨Cstar, hCstar_mem, hCstar_max⟩ :=
        Finset.exists_max_image Fams (fun C ↦ (ansSet C).card) hFams_ne
      have hCstar_card : Cstar.card = Δ := (Finset.mem_powersetCard.mp hCstar_mem).2
      have hprod_le : Fintype.card G * (S - T).choose (Δ - T) ≤
          S.choose Δ * (ansSet Cstar).card := by
        calc
          Fintype.card G * (S - T).choose (Δ - T)
            ≤ ∑ C ∈ Fams, (ansSet C).card := hsum_ge
          _ ≤ ∑ _C ∈ Fams, (ansSet Cstar).card :=
              Finset.sum_le_sum fun C hC ↦ hCstar_max C hC
          _ = S.choose Δ * (ansSet Cstar).card := by rw [Finset.sum_const, hFams_card, smul_eq_mul]
      -- Step 4: Lemma 3 (`card_restrictedProfiles_threeSumIndexing_eq`) forces `|ansSet C*| < n`.
      have hans_lt_n : (ansSet Cstar).card < n := by
        by_contra hge_n
        push Not at hge_n
        obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq hge_n
        have hQ_cells : ∀ q ∈ Q, D.probeCells q ⊆ Cstar := fun q hq ↦
          (Finset.mem_filter.mp (hQ_sub hq)).2
        have hprof_eq :=
          card_restrictedProfiles_threeSumIndexing_eq (G := G) (n := n) (by omega) hQ_card.le
        have hprof_le := D.card_restrictedProfiles_le hSolves Finset.univ Q Cstar hQ_cells
        rw [hprof_eq, hQ_card, hCstar_card] at hprof_le
        have hn_le_Δw : n ≤ Δ * w := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hprof_le
        omega
      -- Step 5: Deduce `|G| * (Δ + 1 - T) ^ T < n * S ^ T` and take base-`2` logarithms.
      have hbinom_pow := pow_mul_choose_le_pow_mul_choose_sub hTΔ hΔS T le_rfl
      have hmaster_mul :
          (Fintype.card G * (Δ + 1 - T) ^ T) * S.choose Δ < (n * S ^ T) * S.choose Δ := by
        calc
          (Fintype.card G * (Δ + 1 - T) ^ T) * S.choose Δ
            = Fintype.card G * ((Δ + 1 - T) ^ T * S.choose Δ) := by ring
          _ ≤ Fintype.card G * (S ^ T * (S - T).choose (Δ - T)) :=
              Nat.mul_le_mul_left _ hbinom_pow
          _ = S ^ T * (Fintype.card G * (S - T).choose (Δ - T)) := by ring
          _ ≤ S ^ T * (S.choose Δ * (ansSet Cstar).card) := Nat.mul_le_mul_left _ hprod_le
          _ < S ^ T * (S.choose Δ * n) := by
              refine Nat.mul_lt_mul_of_pos_left ?_ (Nat.pow_pos (by omega : 0 < S))
              exact Nat.mul_lt_mul_of_pos_left hans_lt_n hchoose_pos
          _ = (n * S ^ T) * S.choose Δ := by ring
      have hmaster_nat : Fintype.card G * (Δ + 1 - T) ^ T < n * S ^ T :=
        Nat.lt_of_mul_lt_mul_right hmaster_mul
      have hn_lt_8wm : n < 8 * w * (Δ + 1 - T) := by
        have hΔ_le_2m : Δ ≤ 2 * (Δ + 1 - T) := by omega
        calc
          n < 4 * w * Δ := h4wΔ_gt
          _ ≤ 4 * w * (2 * (Δ + 1 - T)) := Nat.mul_le_mul_left _ hΔ_le_2m
          _ = 8 * w * (Δ + 1 - T) := by ring
      let ratio : ℝ := ((S : ℝ) * (w : ℝ)) / (n : ℝ)
      have hm_pos : 0 < Δ + 1 - T := by omega
      have hm_pos_R : (0 : ℝ) < ((Δ + 1 - T : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
      have hn_pos_R : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hSm_le : (S : ℝ) / ((Δ + 1 - T : ℕ) : ℝ) ≤ ratio ^ 4 := by
        have h1 : (S : ℝ) / ((Δ + 1 - T : ℕ) : ℝ) ≤ 8 * ratio := by
          dsimp [ratio]
          rw [div_le_iff₀ hm_pos_R]
          have hltR : (n : ℝ) ≤ 8 * (w : ℝ) * ((Δ + 1 - T : ℕ) : ℝ) := by
            exact_mod_cast hn_lt_8wm.le
          have hmulS := mul_le_mul_of_nonneg_left hltR (Nat.cast_nonneg (α := ℝ) S)
          rw [show 8 * ((S : ℝ) * (w : ℝ) / (n : ℝ)) * ((Δ + 1 - T : ℕ) : ℝ) =
            ((S : ℝ) * (8 * (w : ℝ) * ((Δ + 1 - T : ℕ) : ℝ))) / (n : ℝ) by ring]
          exact (le_div_iff₀ hn_pos_R).mpr (by linarith)
        have h8_le : (8 : ℝ) ≤ ratio ^ 3 := by
          calc
            (8 : ℝ) = 2 ^ 3 := by norm_num
            _ ≤ ratio ^ 3 := pow_le_pow_left₀ (by norm_num) hratio_ge2 3
        calc
          (S : ℝ) / ((Δ + 1 - T : ℕ) : ℝ) ≤ 8 * ratio := h1
          _ ≤ ratio ^ 3 * ratio := mul_le_mul_of_nonneg_right h8_le (by linarith)
          _ = ratio ^ 4 := by ring
      have hG_div_le : (Fintype.card G : ℝ) / (n : ℝ) ≤ ratio ^ (4 * T) := by
        have hmaster_R : (Fintype.card G : ℝ) * (((Δ + 1 - T : ℕ) : ℝ)) ^ T ≤
            (n : ℝ) * (S : ℝ) ^ T := by exact_mod_cast hmaster_nat.le
        have hdiv1 : (Fintype.card G : ℝ) / (n : ℝ) ≤ ((S : ℝ) / ((Δ + 1 - T : ℕ) : ℝ)) ^ T := by
          rw [div_pow, div_le_div_iff₀ hn_pos_R (pow_pos hm_pos_R T)]
          linarith
        calc
          (Fintype.card G : ℝ) / (n : ℝ)
            ≤ ((S : ℝ) / ((Δ + 1 - T : ℕ) : ℝ)) ^ T := hdiv1
          _ ≤ (ratio ^ 4) ^ T := pow_le_pow_left₀ (by positivity) hSm_le T
          _ = ratio ^ (4 * T) := (pow_mul ratio 4 T).symm
      have hsqrtG_le : Real.sqrt (Fintype.card G : ℝ) ≤ (Fintype.card G : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos_R]
        have hG_real : 4 * (n : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) := by exact_mod_cast hG
        have hG_nn : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
        have hsq : (Real.sqrt (Fintype.card G : ℝ) * (n : ℝ)) ^ 2 ≤
            (Fintype.card G : ℝ) ^ 2 := by
          calc
            (Real.sqrt (Fintype.card G : ℝ) * (n : ℝ)) ^ 2
              = (Fintype.card G : ℝ) * (n : ℝ) ^ 2 := by
                  rw [mul_pow, Real.sq_sqrt hG_nn]
            _ ≤ (Fintype.card G : ℝ) * ((Fintype.card G : ℝ) / 4) := by nlinarith
            _ ≤ (Fintype.card G : ℝ) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (Real.sqrt (Fintype.card G : ℝ) * (n : ℝ) - (Fintype.card G : ℝ)),
          mul_nonneg (Real.sqrt_nonneg (Fintype.card G : ℝ)) hn_pos_R.le]
      have hG_le_pow : (Fintype.card G : ℝ) ≤ ratio ^ (8 * T) := by
        have h1 : Real.sqrt (Fintype.card G : ℝ) ≤ ratio ^ (4 * T) := hsqrtG_le.trans hG_div_le
        calc
          (Fintype.card G : ℝ)
            = (Real.sqrt (Fintype.card G : ℝ)) ^ 2 :=
                (Real.sq_sqrt (Nat.cast_nonneg _)).symm
          _ ≤ (ratio ^ (4 * T)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
          _ = ratio ^ (8 * T) := by rw [← pow_mul]; ring_nf
      have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
        have : 4 ≤ Fintype.card G := by nlinarith
        exact_mod_cast (by omega : 0 < Fintype.card G)
      have hlog_ineq := Real.logb_le_logb_of_le (b := 2) (by norm_num) hG_pos hG_le_pow
      rw [Real.logb_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog_ineq
      have hdiv_bound : (1 / 8 : ℝ) *
          (Real.logb 2 (Fintype.card G : ℝ) / Real.logb 2 ratio) ≤ (T : ℝ) := by
        have hden_pos : 0 < Real.logb 2 ratio := by linarith
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        linarith
      exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans hdiv_bound

/-- **Theorem 1 (, Golovnev et al. 2020, `intro.tex:39-42`)**: any
non-adaptive `(S, w, T)`-cell-probe scheme solving `threeSumIndexing G n` over a finite abelian
group `G` with `2 ≤ n`, `1 ≤ w`, `n ≤ S`, and `4 * n ^ 2 ≤ |G|` satisfies
`(1 / 32) * (log₂ n / log₂(S * w / n)) ≤ T`. -/
theorem nonAdaptive_threeSum_previous_lower_bound
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {n S w T : ℕ}
    (hn : 2 ≤ n) (hw : 1 ≤ w) (hS : n ≤ S) (hG : 4 * n ^ 2 ≤ Fintype.card G)
    {D : NonAdaptiveScheme (ThreeSumInput G n) G Bool S w T}
    (hSolves : D.Solves (threeSumIndexing G n)) :
    (1 / 32 : ℝ) *
        (Real.logb 2 (n : ℝ) / Real.logb 2 (((S : ℝ) * (w : ℝ)) / (n : ℝ))) ≤ (T : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have hStaticSolves : D.toStaticScheme.Solves (threeSumIndexing G n) :=
    D.solves_toStaticScheme_iff.mpr hSolves
  have hStaticProbes : D.toStaticScheme.WithinProbes T := D.withinProbes_toStaticScheme
  have hT1 : 1 ≤ T :=
    one_le_probes_of_solves_threeSumIndexing hn1 (by nlinarith) hStaticSolves hStaticProbes
  let ratio : ℝ := ((S : ℝ) * (w : ℝ)) / (n : ℝ)
  have hlog_denom_ge1 : (1 : ℝ) ≤ Real.logb 2 ratio :=
    one_le_logb_space_mul_word_div_of_four_mul_sq_le_card hn1 hG hStaticSolves
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hbig : (n : ℝ) ≤ ratio ^ 2
  · have hlog_n_le : Real.logb 2 (n : ℝ) ≤ 2 * Real.logb 2 ratio := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) hn_pos hbig
      rwa [Real.logb_pow, Nat.cast_ofNat] at hle
    have hdiv_le2 : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤ 2 :=
      (div_le_iff₀ (by linarith)).mpr hlog_n_le
    have hT1_R : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    linarith
  · push Not at hbig
    have hw_le_ratio : (w : ℝ) ≤ ratio := by
      dsimp [ratio]
      rw [le_div_iff₀ hn_pos]
      have hSR : (n : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
      nlinarith
    have hw_lt_sqrt : (w : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have hw_sq : (w : ℝ) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
        rw [Real.sq_sqrt hn_pos.le]
        exact (pow_le_pow_left₀ (Nat.cast_nonneg w) hw_le_ratio 2).trans hbig.le
      nlinarith [sq_nonneg ((w : ℝ) - Real.sqrt (n : ℝ)), Real.sqrt_nonneg (n : ℝ)]
    have hsqrt_le_nw : Real.sqrt (n : ℝ) ≤ (n : ℝ) / (w : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hw)]
      calc
        Real.sqrt (n : ℝ) * (w : ℝ)
          ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
            mul_le_mul_of_nonneg_left hw_lt_sqrt (Real.sqrt_nonneg _)
        _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hlog_n_le_nw : (1 / 4 : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio) ≤
        (n : ℝ) / (w : ℝ) := by
      have hlog_le_4sqrt : Real.logb 2 (n : ℝ) ≤ 4 * Real.sqrt (n : ℝ) :=
        logb_two_le_four_mul_sqrt (by exact_mod_cast hn1)
      have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)
      have hdiv_le_self : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤ Real.logb 2 (n : ℝ) :=
        div_le_self hlog_nonneg hlog_denom_ge1
      linarith
    have hlog_n_le_G : (1 / 4 : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio) ≤
        Real.logb 2 (Fintype.card G : ℝ) / Real.logb 2 ratio := by
      have hn_le_G : (n : ℝ) ≤ (Fintype.card G : ℝ) := by
        have : n ≤ Fintype.card G := by nlinarith
        exact_mod_cast this
      have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (Fintype.card G : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) hn_pos hn_le_G
      have hdiv_le : Real.logb 2 (n : ℝ) / Real.logb 2 ratio ≤
          Real.logb 2 (Fintype.card G : ℝ) / Real.logb 2 ratio :=
        div_le_div_of_nonneg_right hlog_le (by linarith)
      have hdiv_nn : 0 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 ratio :=
        div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1)) (by linarith)
      linarith
    have hthm4 := nonAdaptive_threeSum_lower_bound hn1 hw hG hSolves
    have hmin_ge : (1 / 4 : ℝ) * (Real.logb 2 (n : ℝ) / Real.logb 2 ratio) ≤
        min (Real.logb 2 (Fintype.card G : ℝ) / Real.logb 2 ratio) ((n : ℝ) / (w : ℝ)) :=
      le_min hlog_n_le_G hlog_n_le_nw
    linarith [mul_le_mul_of_nonneg_left hmin_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)]

/-- **Joint Non-Vacuity Witness for Theorems 1 and 4**: on the non-degenerate intended-domain
group `G = ZMod 16` at set size `n = 2` (`4 * 2 ^ 2 = 16 = |G|`, `S = 16 ≥ 2`, `w = 1`, `T = 1`),
all hypotheses of `nonAdaptive_threeSum_lower_bound` and `nonAdaptive_threeSum_previous_lower_bound`
are simultaneously satisfied. -/
theorem exists_nonAdaptive_threeSum_witness :
    ∃ (n S w T : ℕ) (D : NonAdaptiveScheme (ThreeSumInput (ZMod 16) n) (ZMod 16) Bool S w T),
      2 ≤ n ∧ 1 ≤ w ∧ n ≤ S ∧ 4 * n ^ 2 ≤ Fintype.card (ZMod 16) ∧
        D.Solves (threeSumIndexing (ZMod 16) n) := by
  let e : ZMod 16 ≃ Fin 16 := (ZMod.finEquiv 16).toEquiv.symm
  let D : NonAdaptiveScheme (ThreeSumInput (ZMod 16) 2) (ZMod 16) Bool 16 1 1 :=
    NonAdaptiveScheme.ofTuple
      (fun x i _ ↦ threeSumIndexing (ZMod 16) 2 x (e.symm i))
      (fun z _ ↦ e z)
      (fun _ ρ ↦ ρ 0 0)
  refine ⟨2, 16, 1, 1, D, by omega, by omega, by omega, ?_, ?_⟩
  · rw [ZMod.card]; norm_num
  · rw [NonAdaptiveScheme.solves_iff]
    intro x z
    simp [D]

end NonAdaptiveTheorems

end Papers.arxiv_2203_09334
