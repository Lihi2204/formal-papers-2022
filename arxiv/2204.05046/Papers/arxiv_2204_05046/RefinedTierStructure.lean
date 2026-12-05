module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2204_05046.HeightProcedure
public import Papers.arxiv_2204_05046.SingleTierClustering
public import Papers.arxiv_2204_05046.TierStratification
public import Papers.arxiv_2204_05046.SparsePolyDefs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Order.Interval.Finset.Nat

/-!
# Refined Tier Classification, Refined Root Structure, and Single-Root Balls

Formalizes Proposition `prop:tierRefined` (`main.tex` L664--739), Theorem `thm:tierStrucFine`
(`main.tex` L123--136, proof L684--694) for both complex and real sparse polynomials, the small-tier
root count bound (`main.tex` L1012), the separated-ratio single-root ball remark (`main.tex`
L742--745), and unconditional non-degenerate joint-hypothesis witnesses for `tierStrucFine` and
`tierStrucFineReal`.

Note: `main.tex` L677 prints `|w_1| ≪ |w_2| ≪ ... ≪ |w_s|` in the statement of
`prop:tierRefined`, inverting the descending order `|w_1| ≫ |w_2| ≫ ... ≫ |w_s|` used
throughout the paper (`main.tex` L128, L293, L299); we formalize the descending separation.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section RefinedTierClassification

private lemma k_idx_pos {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k) {j : Fin (L + 1)}
    (hj : 1 ≤ j.1) : 0 < k j := by
  have := hk (Fin.lt_def.mpr (by simp only [Fin.val_zero]; omega) : (0 : Fin (L + 1)) < j); omega

private lemma norm_coeff_rpow_le_one_iff {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    (c : Fin (L + 1) → ℂ) (j : Fin (L + 1)) (hj : 1 ≤ j.1) :
    ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1 ↔ ‖c j‖ ≤ 1 := by
  simpa [Real.one_rpow] using Real.rpow_le_rpow_iff (norm_nonneg (c j)) zero_le_one
    (one_div_pos.mpr (Nat.cast_pos.mpr (k_idx_pos hk hj)))

private lemma norm_coeff_ge_pow_of_rpow_ge {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {m : Fin (L + 1)}
    (hm1 : 1 ≤ m.1) (hm : γ ≤ ‖c m‖ ^ (1 / (k m : ℝ))) : γ ^ k (Fin.last L) ≤ ‖c m‖ :=
  (pow_le_pow_of_le_one hγ0 hγ1 (hk.monotone (Fin.le_last m))).trans
    ((pow_le_pow_left₀ hγ0 hm _).trans_eq
      (by rw [one_div]; exact Real.rpow_inv_natCast_pow (norm_nonneg _) (k_idx_pos hk hm1).ne'))

private lemma norm_coeff_le_pow_of_rpow_le {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {n : Fin (L + 1)}
    (hn1 : 1 ≤ n.1) (hn : ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ) : ‖c n‖ ≤ δ ^ k n ∧ ‖c n‖ ≤ δ := by
  have hk_pos := k_idx_pos hk hn1
  have h1 : ‖c n‖ ≤ δ ^ k n := ((by rw [one_div]; exact (Real.rpow_inv_natCast_pow (norm_nonneg _)
    hk_pos.ne').symm : ‖c n‖ = (‖c n‖ ^ (1 / (k n : ℝ))) ^ k n).trans_le
      (pow_le_pow_left₀ (by positivity) hn _))
  exact ⟨h1, h1.trans ((pow_le_pow_of_le_one hδ0 hδ1 hk_pos).trans_eq (pow_one δ))⟩

private noncomputable def refinedTHi (K : ℕ) (M_in γ η_err : ℝ) : ℝ :=
  let C₀ := heightEstUpperConst K M_in
  max (max (C₀ * M_in) (C₀ * (2 / γ ^ K))) (C₀ * ((2 : ℝ) ^ K * C₀ ^ K / (γ ^ K * η_err)))

private lemma refinedTHi_ge_one {K : ℕ} {M_in γ η_err : ℝ} (hMin : 1 ≤ M_in) :
    1 ≤ refinedTHi K M_in γ η_err :=
  (one_le_mul_of_one_le_of_one_le (one_le_heightEstUpperConst K hMin) hMin).trans
    ((le_max_left _ _).trans (le_max_left _ _))

private lemma inv_pow_le_refinedTHi {K : ℕ} {M_in γ η_err : ℝ} (hMin : 1 ≤ M_in) (hγ0 : 0 < γ) :
    1 / γ ^ K ≤ refinedTHi K M_in γ η_err :=
  ((by gcongr; norm_num : 1 / γ ^ K ≤ 2 / γ ^ K).trans (le_mul_of_one_le_left (by positivity)
    (one_le_heightEstUpperConst K hMin))).trans ((le_max_right _ _).trans (le_max_left _ _))

private lemma refHeight_ge_one_and_eta {K : ℕ} {M_in γ η_err h : ℝ} (hMin : 1 ≤ M_in)
    (h_bd : refinedTHi K M_in γ η_err ≤ heightEstUpperConst K M_in * h) :
    1 ≤ h ∧ (2 : ℝ) ^ K * heightEstUpperConst K M_in ^ K / (γ ^ K * η_err) ≤ h := by
  have hC₀ := zero_lt_one.trans_le (one_le_heightEstUpperConst K hMin)
  exact ⟨le_of_mul_le_mul_left (((mul_le_mul_of_nonneg_left hMin hC₀.le).trans
    (le_max_left _ _)).trans ((le_max_left _ _).trans h_bd)) hC₀,
    le_of_mul_le_mul_left ((le_max_right _ _).trans h_bd) hC₀⟩

private lemma root_lo_of_refHeight_lo {L s : ℕ} {k : Fin (L + 1) → ℕ}
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in S C₀ T : ℝ}
    (hMin : 1 ≤ M_in) (hC₀ : 0 < C₀) (hreg : IsTierRegime k z l M_in S)
    {r : Fin s} (hr : T ≤ C₀ * tierRefHeight k z l r)
    {i : Fin (k (Fin.last L))} (hi : i ∈ tierRootIdxSet k l r) :
    (1 / (M_in * C₀)) * T ≤ ‖z i‖ := by
  have hh_lo : (1 / C₀) * T ≤ tierRefHeight k z l r := by
    rwa [one_div_mul_eq_div, div_le_iff₀ hC₀, mul_comm]
  have hzi_lo : (1 / M_in) * tierRefHeight k z l r ≤ ‖z i‖ := by
    rw [one_div_mul_eq_div, div_le_iff₀ (zero_lt_one.trans_le hMin), mul_comm]
    exact (hreg.within_tier r i hi).1
  exact ((mul_le_mul_of_nonneg_left hh_lo (by positivity)).trans hzi_lo).trans_eq' (by ring)

private lemma root_hi_of_est_le {L s : ℕ} {k : Fin (L + 1) → ℕ}
    {c : Fin (L + 1) → ℂ} {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ}
    {M_loc M_in G_val T_hi : ℝ} {b : Fin (heightIdxLen k c)}
    (hM_le : M_loc ≤ M_in) (hM1 : 1 ≤ M_loc) (hreg : IsTierRegime k z l M_loc G_val)
    {r₀ r : Fin s} (hr : r₀ ≤ r)
    (hcomp : 1 / heightEstLowerConst (k (Fin.last L)) M_loc * tierRefHeight k z l r₀ ≤
      heightEst k c b)
    (h_small : heightEst k c b ≤ T_hi) {i : Fin (k (Fin.last L))} (hi : i ∈ tierRootIdxSet k l r) :
    ‖z i‖ ≤ heightEstLowerConst (k (Fin.last L)) M_in * T_hi := by
  let K := k (Fin.last L)
  have hhr : tierRefHeight k z l r ≤ tierRefHeight k z l r₀ := by
    rcases eq_or_lt_of_le hr with rfl | hrlt
    · exact le_rfl
    · exact (mul_tierRefHeight_le_of_lt hreg hrlt).trans'
        (le_mul_of_one_le_left (tierRefHeight_nonneg k z l r) hreg.one_le_sep)
  have h1 : tierRefHeight k z l r₀ ≤ heightEstLowerConst K M_loc * heightEst k c b := by
    rwa [one_div_mul_eq_div, div_le_iff₀ (zero_lt_one.trans_le
      (one_le_heightEstLowerConst K hM1)), mul_comm] at hcomp
  exact (hreg.within_tier r i hi).2.trans (hhr.trans (h1.trans (mul_le_mul
    (heightEstLowerConst_mono K (by linarith) hM_le) h_small (heightEst_nonneg k c b)
    (zero_le_one.trans (one_le_heightEstLowerConst K (hM1.trans hM_le))))))

private lemma tier_sep_of_growth_S {L s : ℕ} {k : Fin (L + 1) → ℕ}
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_loc S : ℝ} {G : ℝ → ℝ}
    (hM1 : 1 ≤ M_loc) (hG_S : ∀ x ≥ 1, S * x ≤ G x) (hreg : IsTierRegime k z l M_loc (G M_loc)) :
    ∀ r₁ r₂ : Fin s, r₁ < r₂ →
      ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂, S * ‖z i₂‖ ≤ ‖z i₁‖ :=
  fun _ _ hr _ hi₁ _ hi₂ ↦ (tier_root_norm_sep hreg hr hi₁ hi₂).trans' (mul_le_mul_of_nonneg_right
    ((le_div_iff₀ (by positivity)).mpr (hG_S M_loc hM1)) (norm_nonneg _))

private lemma heightStepRatio_le_inv_pow {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {c : Fin (L + 1) → ℂ} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1)
    {u j : ℕ} (huj : u < j) (hjL : j < L) (hcu : γ ^ k (Fin.last L) ≤ ‖c ⟨L - u, by omega⟩‖) :
    heightStepRatio k c u j ≤ 1 / γ ^ k (Fin.last L) := by
  have hγK : 0 < γ ^ k (Fin.last L) := pow_pos hγ0 _
  have hc_le1 : ‖c ⟨L - j, by omega⟩‖ ≤ 1 := (norm_coeff_rpow_le_one_iff hk c
    ⟨L - j, by omega⟩ (by simp; omega)).mp (hmax _ (by simp; omega))
  have hd1 := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (by omega : u ≤ L) hjL.le huj)
  refine (heightStepRatio_le_iff_pow_le hk c huj hjL.le (by positivity)).mpr ?_; rw [norm_div]
  exact (div_le_div₀ zero_le_one hc_le1 hγK hcu).trans
    (le_self_pow₀ ((one_le_div hγK).mpr (pow_le_one₀ hγ0.le hγ1)) hd1.ne')

private noncomputable def RefinedGrowthClaim {L : ℕ} (k : Fin (L + 1) → ℕ) (S : ℝ)
    (G : ℝ → ℝ) (γ η_err : ℝ) (m : ℕ) (z : Fin (k (Fin.last L)) → ℂ) : Prop :=
  let K := k (Fin.last L); let M_in := tierScaleSeq L K G (Fin.last L)
  let T_hi := refinedTHi K M_in γ η_err
  ∃ (s s₁ s₂ : ℕ) (l : Fin s → ℕ) (m_idx : Fin L),
    let M_loc := tierScaleSeq L K G m_idx.castSucc ^ L * tierScaleSeq L K G 0
    IsTierRegime k z l M_loc (G M_loc) ∧ IsTierRegime k z l M_in S ∧
    s = s₁ + s₂ ∧ 1 ≤ s ∧ s ≤ L ∧ s₁ ≤ L - m + 1 ∧ (1 ≤ s₂ → s₁ ≤ L - m) ∧
    (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
      (1 / (M_in * heightEstUpperConst K M_in)) * T_hi ≤ ‖z i‖) ∧
    (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r,
      ‖z i‖ ≤ heightEstLowerConst K M_in * T_hi) ∧
    (∀ r₁ r₂ : Fin s, r₁ < r₂ → ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
      S * ‖z i₂‖ ≤ ‖z i₁‖) ∧ (1 ≤ s₂ → ∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = L - m) ∧
    (s₂ = 0 → s₁ = s ∧ ∀ r_last : Fin s, r_last.1 + 1 = s → m ≤ l r_last ∧
      ∀ j : ℕ, L - m < tierPrefix l r_last.castSucc + j → tierPrefix l r_last.castSucc + j < L →
        ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r_last.castSucc + j))‖ ≤
          η_err * tierHeightProd k z l r_last.castSucc * tierRefHeight k z l r_last ^
            (cumGapDeg k (tierPrefix l r_last.castSucc + j) -
              cumGapDeg k (tierPrefix l r_last.castSucc)))

private lemma tierRefined_m_eq_last {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {G : ℝ → ℝ}
    (hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ (k (Fin.last L)) ^ 2) ≤ G x)
    (hG_align : ∀ x ≥ 1, heightEstUpperConst (k (Fin.last L)) x *
      heightEstLowerConst (k (Fin.last L)) x ^ k (Fin.last L) < G x)
    {S : ℝ} (hS : 1 ≤ S) (hG_S : ∀ x ≥ 1, S * x ≤ G x) {γ η_err : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 < η_err) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1)
    (hcm : γ ≤ ‖c (Fin.last L)‖ ^ (1 / (k (Fin.last L) : ℝ)))
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) : RefinedGrowthClaim k S G γ η_err L z := by
  let K := k (Fin.last L); let M_in := tierScaleSeq L K G (Fin.last L)
  let C₀ := heightEstUpperConst K M_in; let T_hi := refinedTHi K M_in γ η_err
  obtain ⟨s, l, m_idx, hM1, hM_le, hreg, _, _, β, hβ0, hβL, hβs, _, hcomp⟩ :=
    heightEstProcedure_of_growth hL hk hk0 hG_ge hG_align hc0 hcL hz hanti
  have hreg_Min := hreg.mono_bounds hM_le hS ((le_mul_of_one_le_right (zero_le_one.trans hS)
    hM1).trans (hG_S _ hM1))
  have ha_pos := one_le_heightIdxLen k c hL; let b0 : Fin (heightIdxLen k c) := ⟨0, ha_pos⟩
  have hMin := one_le_tierScaleSeq L K hG_ge (Fin.last L)
  have hC₀ := one_le_heightEstUpperConst K hMin; have hγK : 0 < γ ^ K := pow_pos hγ0 _
  have hC₀_loc := heightEstUpperConst_mono K (by linarith) hM_le
  have hcL_ge := norm_coeff_ge_pow_of_rpow_ge hk hγ0.le hγ1 hL hcm
  have hT_ge := inv_pow_le_refinedTHi (K := K) (η_err := η_err) hMin hγ0
  by_cases hle : heightEst k c b0 ≤ T_hi
  · refine ⟨s, 0, s, l, m_idx, hreg, hreg_Min, (zero_add s).symm, hreg.s_pos, hreg.s_le,
      by omega, fun _ ↦ Nat.zero_le _, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), ?_,
      tier_sep_of_growth_S hM1 hG_S hreg, fun _ ↦ ⟨0, rfl, (tierPrefix_zero l).trans (Nat.sub_self
      L).symm⟩, fun _ ↦ absurd hreg.s_pos (by omega)⟩
    intro r _ i hi; let r0 : Fin s := ⟨0, hreg.s_pos⟩
    have hb0_lt : b0.1 < (β r0.succ).1 := by
      have h0 := Fin.lt_def.mp (hβs (Fin.castSucc_lt_succ (i := r0)))
      rwa [show r0.castSucc = 0 from Fin.ext rfl, hβ0] at h0
    exact root_hi_of_est_le hM_le hM1 hreg (Fin.le_def.mpr (Nat.zero_le r.1))
      (hcomp r0 b0 (by rw [show r0.castSucc = 0 from Fin.ext rfl, hβ0]; rfl) hb0_lt).1 hle hi
  · push Not at hle
    have hα1 : heightIdx k c b0.succ = L := by
      by_contra hne; have hgt0 : 0 < heightIdx k c b0.succ := by
        simpa [b0] using heightIdx_strictMono k c (Fin.castSucc_lt_succ (i := b0))
      have hrat : heightEst k c b0 ≤ 1 / γ ^ K := by
        rw [heightEst_def, show b0.castSucc = 0 from Fin.ext rfl, heightIdx_zero]
        exact heightStepRatio_le_inv_pow hk hγ0 hγ1 hmax hgt0 (lt_of_le_of_ne (heightIdx_le k c
          b0.succ) hne) ((Fin.ext (by simp) : (⟨L - 0, by omega⟩ : Fin (L + 1)) =
          Fin.last L).symm ▸ hcL_ge)
      linarith
    have ha1 : heightIdxLen k c = 1 := by
      by_contra hne1
      have hlt := heightIdx_strictMono k c (Fin.lt_def.mpr
        (by simpa [b0] using lt_of_le_of_ne ha_pos (Ne.symm hne1)) :
          b0.succ < Fin.last (heightIdxLen k c))
      rw [hα1, heightIdx_last] at hlt; omega
    have hs1 : s = 1 := by have := hreg.s_pos; omega
    subst hs1; let z0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have hT_le : T_hi ≤ C₀ * tierRefHeight k z l z0 := hle.le.trans ((hcomp z0 b0
      (by rw [show z0.castSucc = 0 from Fin.ext rfl, hβ0]; rfl)
      (by rw [show z0.succ = Fin.last 1 from Fin.ext rfl, hβL]
          change b0.1 < heightIdxLen k c; dsimp [b0]; omega)).2.trans
      (mul_le_mul_of_nonneg_right hC₀_loc (tierRefHeight_nonneg k z l _)))
    refine ⟨1, 1, 0, l, m_idx, hreg, hreg_Min, rfl, le_rfl, hL, by omega, fun h ↦ by omega,
      fun r _ i hi ↦ root_lo_of_refHeight_lo hMin (by positivity) hreg_Min hT_le
        ((show r = z0 from Fin.ext (by omega)) ▸ hi), fun r hr ↦ absurd hr (by omega),
      fun _ _ _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ ⟨rfl, fun r_last _ ↦ ?_⟩⟩
    rw [show r_last = z0 from Fin.ext (by omega)]
    refine ⟨le_of_eq (by simpa [z0] using hreg.sum_l : l z0 = L).symm, fun j hj0 hjL ↦ ?_⟩
    rw [show z0.castSucc = 0 from Fin.ext rfl, tierPrefix_zero, zero_add] at hj0 hjL ⊢
    rw [tierHeightProd_zero, mul_one, cumGapDeg_zero, Nat.sub_zero]
    have hc_le1 : ‖c ⟨L - j, by omega⟩‖ ≤ 1 := (norm_coeff_rpow_le_one_iff hk c
      ⟨L - j, by omega⟩ (by simp; omega)).mp (hmax _ (by simp; omega))
    have hS_bd : ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k j)‖ ≤ 1 / γ ^ K := by
      rw [esymmNeg_cumGapDeg_eq_div hk hcL hz hjL.le, norm_div]
      exact div_le_div₀ zero_le_one hc_le1 hγK hcL_ge
    obtain ⟨hh1, hh_eta⟩ := refHeight_ge_one_and_eta hMin hT_le
    have hd1 : 0 < cumGapDeg k j := by
      simpa [cumGapDeg_zero] using cumGapDeg_strictMono hk (Nat.zero_le L) hjL.le (by omega : 0 < j)
    have h2C : (1 : ℝ) ≤ (2 : ℝ) ^ K * C₀ ^ K :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hC₀)
    exact hS_bd.trans (((by rw [show η_err * ((2 : ℝ) ^ K * C₀ ^ K / (γ ^ K * η_err)) =
        (2 : ℝ) ^ K * C₀ ^ K / γ ^ K by field_simp [hη.ne', hγK.ne']]; gcongr :
        1 / γ ^ K ≤ η_err * ((2 : ℝ) ^ K * C₀ ^ K / (γ ^ K * η_err))).trans
      (mul_le_mul_of_nonneg_left hh_eta hη.le)).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hh1 hd1.ne') hη.le))

private lemma heightStepRatio_lt_of_gt_sub {L : ℕ} {k : Fin (L + 1) → ℕ} (hk : StrictMono k)
    {γ δ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hδ_kk : δ < γ ^ (k (Fin.last L) * k (Fin.last L))) {m u j : ℕ} (hm1 : 1 ≤ m) (hmL : m < L)
    (hu : u < L - m) (hj_lo : L - m < j) (hj_hi : j < L) {c : Fin (L + 1) → ℂ}
    (hcu : c ⟨L - u, by omega⟩ ≠ 0) (hmax : ∀ i : Fin (L + 1), 1 ≤ i.1 →
      ‖c i‖ ^ (1 / (k i : ℝ)) ≤ 1) (hcm : γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)))
    (hcn : ∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ) :
    heightStepRatio k c u j < heightStepRatio k c u (L - m) := by
  let K := k (Fin.last L); have hγK : 0 < γ ^ K := pow_pos hγ0 _
  have hγK1 : γ ^ K ≤ 1 := pow_le_one₀ hγ0.le hγ1
  have hδ1 : δ ≤ 1 := hδ_kk.le.trans (pow_le_one₀ hγ0.le hγ1)
  have hc_j1 : ‖c ⟨L - j, by omega⟩‖ ≤ 1 := (norm_coeff_rpow_le_one_iff hk c ⟨L - j, by omega⟩
    (by simp; omega)).mp (hmax _ (by simp; omega))
  have hc_m := norm_coeff_ge_pow_of_rpow_ge hk hγ0.le hγ1 hm1 hcm
  have hc_u := (norm_coeff_le_pow_of_rpow_le hk hδ0.le hδ1 (n := ⟨L - u, by omega⟩)
    (by dsimp; omega) (hcn ⟨L - u, by omega⟩ (by dsimp; omega))).2
  have hcu_pos : 0 < ‖c ⟨L - u, by omega⟩‖ := norm_pos_iff.mpr hcu
  let d₁ := cumGapDeg k (L - m) - cumGapDeg k u; let d₂ := cumGapDeg k j - cumGapDeg k (L - m)
  have hd₁ := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (by omega : u ≤ L) (Nat.sub_le L m) hu)
  have hd₂ := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (Nat.sub_le L m) hj_hi.le hj_lo)
  have hd_sum : d₁ + d₂ = cumGapDeg k j - cumGapDeg k u := by
    have := cumGapDeg_monotone hk.monotone hu.le; have := cumGapDeg_monotone hk.monotone hj_lo.le
    dsimp [d₁, d₂]; omega
  have h1 : heightStepRatio k c u j ^ (d₁ * (d₁ + d₂)) <
      heightStepRatio k c u (L - m) ^ (d₁ * (d₁ + d₂)) := by
    rw [show heightStepRatio k c u j ^ (d₁ * (d₁ + d₂)) =
        ‖c ⟨L - j, by omega⟩ / c ⟨L - u, by omega⟩‖ ^ d₁ by
      rw [mul_comm, pow_mul, hd_sum, heightStepRatio_pow_eq hk c (hu.trans hj_lo) hj_hi.le],
      show heightStepRatio k c u (L - m) ^ (d₁ * (d₁ + d₂)) =
        ‖c ⟨m, by omega⟩ / c ⟨L - u, by omega⟩‖ ^ (d₁ + d₂) by
      rw [pow_mul]; congr 1; simpa [d₁, show (⟨L - (L - m), by omega⟩ : Fin (L + 1)) =
        ⟨m, by omega⟩ from Fin.ext (by dsimp; omega)] using heightStepRatio_pow_eq hk c hu
          (Nat.sub_le L m), norm_div, norm_div, div_pow, div_pow]
    have hud2 : ‖c ⟨L - u, by omega⟩‖ ^ d₂ < (γ ^ K) ^ (d₁ + d₂) :=
      ((pow_le_of_le_one (norm_nonneg _) (hc_u.trans hδ1) hd₂.ne').trans hc_u).trans_lt
        (hδ_kk.trans_le ((pow_mul γ K K) ▸ pow_le_pow_of_le_one hγK.le hγK1
          (by rw [hd_sum]; exact (Nat.sub_le _ _).trans (cumGapDeg_le_last k j))))
    have hL_lt : ‖c ⟨L - j, by omega⟩‖ ^ d₁ / ‖c ⟨L - u, by omega⟩‖ ^ d₁ < (γ ^ K) ^ (d₁ + d₂) /
        ‖c ⟨L - u, by omega⟩‖ ^ (d₁ + d₂) := by
      rw [div_lt_div_iff₀ (pow_pos hcu_pos _) (pow_pos hcu_pos _)]
      exact ((mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hc_j1)).trans_eq
        (by rw [pow_add]; ring)).trans_lt (mul_lt_mul_of_pos_right hud2 (pow_pos hcu_pos _))
    exact hL_lt.trans_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ hγK.le hc_m _)
      (by positivity))
  exact (pow_lt_pow_iff_left₀ (heightStepRatio_nonneg _ _ _ _) (heightStepRatio_nonneg _ _ _ _)
    (Nat.mul_pos hd₁ (by omega)).ne').mp h1

private lemma norm_esymmNeg_cumGapDeg_intermediate_of_last {L s : ℕ} (hL : 1 ≤ L)
    {k : Fin (L + 1) → ℕ} (hk : StrictMono k) (hk0 : k 0 = 0) {G : ℝ → ℝ}
    (hG_align : ∀ x ≥ 1, heightEstUpperConst (k (Fin.last L)) x *
      heightEstLowerConst (k (Fin.last L)) x ^ k (Fin.last L) < G x)
    {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) {l : Fin s → ℕ} {M_loc M_in : ℝ} (hM1 : 1 ≤ M_loc)
    (hM_le : M_loc ≤ M_in) (hreg : IsTierRegime k z l M_loc (G M_loc)) {γ η_err : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η_err) {m : ℕ} (hm1 : 1 ≤ m) (hmL : m < L)
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1)
    (hcm : γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)))
    (r_last : Fin s) (hpref_le : tierPrefix l r_last.castSucc ≤ L - m)
    (hh_eta : (2 : ℝ) ^ k (Fin.last L) * heightEstUpperConst (k (Fin.last L)) M_in ^
      k (Fin.last L) / (γ ^ k (Fin.last L) * η_err) ≤ tierRefHeight k z l r_last)
    (hh1 : (1 : ℝ) ≤ tierRefHeight k z l r_last)
    (hcm_blk : ‖c ⟨m, by omega⟩ / c ⟨L - tierPrefix l r_last.castSucc, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r_last.castSucc; omega⟩‖ ≤
      (heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r_last) ^
        (cumGapDeg k (L - m) - cumGapDeg k (tierPrefix l r_last.castSucc))) :
    ∀ j : ℕ, L - m < tierPrefix l r_last.castSucc + j → tierPrefix l r_last.castSucc + j < L →
      ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r_last.castSucc + j))‖ ≤
        η_err * tierHeightProd k z l r_last.castSucc * tierRefHeight k z l r_last ^
          (cumGapDeg k (tierPrefix l r_last.castSucc + j) -
            cumGapDeg k (tierPrefix l r_last.castSucc)) := by
  intro j hj_lo hj_hi; let K := k (Fin.last L); let C₀ := heightEstUpperConst K M_in
  let u := tierPrefix l r_last.castSucc; let v := u + j; let h := tierRefHeight k z l r_last
  have hC₀ := one_le_heightEstUpperConst K (hM1.trans hM_le); have hγK : 0 < γ ^ K := pow_pos hγ0 _
  have hsep : 2 * (2 : ℝ) ^ K * M_loc ≤ G M_loc := by
    have hK1 : 1 ≤ K := k_idx_pos hk (j := Fin.last L) (by simpa using hL)
    have h1 : 2 * (2 : ℝ) ^ K * M_loc ≤ heightEstUpperConst K M_loc := by
      rw [heightEstUpperConst_def, pow_succ']; exact mul_le_mul_of_nonneg_left (le_self_pow₀ hM1
        (by omega)) (by positivity)
    linarith [hG_align M_loc hM1, le_mul_of_one_le_right (zero_le_one.trans
      (one_le_heightEstUpperConst K hM1)) (one_le_pow₀ (n := K) (one_le_heightEstLowerConst K hM1))]
  have huL : u ≤ L := hreg.sum_l ▸ tierPrefix_le_last l r_last.castSucc
  have hcu_ne : c ⟨L - u, by omega⟩ ≠ 0 :=
    coeff_tierPrefix_ne_zero hk hk0 hc0 hcL hz hanti hreg hsep r_last.castSucc
  have hcm_ge := norm_coeff_ge_pow_of_rpow_ge hk hγ0.le hγ1 hm1 hcm
  have hcm_ne : c ⟨m, by omega⟩ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hγK hcm_ge)
  have hcv_le1 : ‖c ⟨L - v, by omega⟩‖ ≤ 1 := (norm_coeff_rpow_le_one_iff hk c ⟨L - v, by omega⟩
    (by simp; omega)).mp (hmax _ (by simp; omega))
  have hd₂ := Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (Nat.sub_le L m) hj_hi.le hj_lo)
  have hd_sum : (cumGapDeg k (L - m) - cumGapDeg k u) +
      (cumGapDeg k v - cumGapDeg k (L - m)) = cumGapDeg k v - cumGapDeg k u := by
    have h1 := cumGapDeg_monotone hk.monotone hpref_le
    have h2 := cumGapDeg_monotone hk.monotone hj_lo.le
    dsimp only [u, v] at h1 h2 ⊢
    omega
  have hfac_eq : esymmNeg (Finset.univ.val.map z) (cumGapDeg k v) = c ⟨L - v, by omega⟩ *
      (1 / c ⟨m, by omega⟩) * (c ⟨m, by omega⟩ / c ⟨L - u, by omega⟩) *
      esymmNeg (Finset.univ.val.map z) (cumGapDeg k u) := by
    rw [esymmNeg_cumGapDeg_eq_div hk hcL hz hj_hi.le, esymmNeg_cumGapDeg_eq_div hk hcL hz huL]
    change c ⟨L - v, _⟩ / c (Fin.last L) = _; field_simp [hcm_ne, hcu_ne, hcL]
  have hcm_blk' : ‖c ⟨m, by omega⟩ / c ⟨L - u, by omega⟩‖ ≤ C₀ ^ K * h ^ (cumGapDeg k (L - m) -
      cumGapDeg k u) := by
    refine hcm_blk.trans ?_; rw [mul_pow]; exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hC₀ ((Nat.sub_le _ _).trans (cumGapDeg_le_last k _))) (by positivity)
  have hprod_le : ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k v)‖ ≤ ((2 : ℝ) ^ K * C₀ ^ K /
      γ ^ K) * tierHeightProd k z l r_last.castSucc * h ^ (cumGapDeg k (L - m) -
        cumGapDeg k u) := by
    rw [hfac_eq, norm_mul, norm_mul, norm_mul, norm_div, norm_one]
    have hm2 := (mul_le_mul ((mul_le_mul hcv_le1 (div_le_div_of_nonneg_left zero_le_one hγK hcm_ge)
      (by positivity) zero_le_one).trans_eq (one_mul _)) hcm_blk' (norm_nonneg _)
      (by positivity)).trans_eq (by ring : (1 / γ ^ K) * (C₀ ^ K * h ^ (cumGapDeg k (L - m) -
      cumGapDeg k u)) = (C₀ ^ K / γ ^ K) * h ^ (cumGapDeg k (L - m) - cumGapDeg k u))
    exact (mul_le_mul hm2 (norm_esymmNeg_tierPrefix_le hk hanti hreg r_last.castSucc)
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h_eta_h : (2 : ℝ) ^ K * C₀ ^ K / γ ^ K ≤ η_err * h :=
    (by field_simp [hη.ne', hγK.ne'] : (2 : ℝ) ^ K * C₀ ^ K / γ ^ K = η_err * ((2 : ℝ) ^ K *
      C₀ ^ K / (γ ^ K * η_err))).trans_le (mul_le_mul_of_nonneg_left hh_eta hη.le)
  have hP := tierHeightProd_nonneg k z l r_last.castSucc
  calc ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k v)‖
      ≤ η_err * tierHeightProd k z l r_last.castSucc * (h * h ^ (cumGapDeg k (L - m) -
          cumGapDeg k u)) := (hprod_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          h_eta_h hP) (pow_nonneg (zero_le_one.trans hh1) _))).trans_eq (by ring)
    _ ≤ η_err * tierHeightProd k z l r_last.castSucc * (h ^ (cumGapDeg k v - cumGapDeg k (L - m)) *
          h ^ (cumGapDeg k (L - m) - cumGapDeg k u)) := by gcongr; exact le_self_pow₀ hh1 hd₂.ne'
    _ = η_err * tierHeightProd k z l r_last.castSucc * h ^ (cumGapDeg k v - cumGapDeg k u) := by
        rw [← pow_add, add_comm, hd_sum]

private lemma tierRefined_m_lt_last_case_s2_zero {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0) (hcL : c (Fin.last L) ≠ 0)
    {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_loc M_in G_val γ δ T_hi : ℝ}
    (hM1 : 1 ≤ M_loc) (hM_le : M_loc ≤ M_in) (hreg : IsTierRegime k z l M_loc G_val)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hδ0 : 0 < δ)
    (hδ_kk : δ < γ ^ (k (Fin.last L) * k (Fin.last L))) {m : ℕ} (hm1 : 1 ≤ m) (hmL : m < L)
    (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1)
    (hcm : γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)))
    (hcn : ∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ)
    {β : Fin (s + 1) → Fin (heightIdxLen k c + 1)} (hβL : β (Fin.last s) = Fin.last _)
    (hβs : StrictMono β) (hβeq : ∀ r, heightIdx k c (β r) = tierPrefix l r)
    (hcomp : ∀ (r : Fin s) (b : Fin (heightIdxLen k c)), (β r.castSucc).1 ≤ b.1 →
      b.1 < (β r.succ).1 →
      1 / heightEstLowerConst (k (Fin.last L)) M_loc * tierRefHeight k z l r ≤ heightEst k c b ∧
      heightEst k c b ≤ heightEstUpperConst (k (Fin.last L)) M_loc * tierRefHeight k z l r)
    (hT_big : ∀ q : Fin (heightIdxLen k c + 1), heightIdx k c q < L - m →
      heightEstUpperConst (k (Fin.last L)) M_in * heightEstLowerConst (k (Fin.last L)) M_in *
        T_hi < heightStepRatio k c (heightIdx k c q) (L - m))
    (hT_hi : ∀ q : Fin (heightIdxLen k c + 1), heightIdx k c q < L - m →
      ∃ hq_lt : q.1 < heightIdxLen k c, T_hi < heightEst k c ⟨q.1, hq_lt⟩)
    (hT_ge : 1 / γ ^ k (Fin.last L) ≤ T_hi) (r₁ : Fin s) (b_r₁ : Fin (heightIdxLen k c))
    (hb_cast : b_r₁.castSucc = β r₁.castSucc) (hb_lt : b_r₁.1 < (β r₁.succ).1)
    (hq₁_le : tierPrefix l r₁.castSucc ≤ L - m) (hr₁_gt : L - m < tierPrefix l r₁.succ)
    (h_notA : ¬ (tierPrefix l r₁.castSucc = L - m ∧ heightEst k c b_r₁ ≤ T_hi)) :
    r₁.1 + 1 = s ∧ T_hi ≤ heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r₁ ∧
      ‖c ⟨m, by omega⟩ / c ⟨L - tierPrefix l r₁.castSucc, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r₁.castSucc; omega⟩‖ ≤
      (heightEstUpperConst (k (Fin.last L)) M_in * tierRefHeight k z l r₁) ^
        (cumGapDeg k (L - m) - cumGapDeg k (tierPrefix l r₁.castSucc)) := by
  let K := k (Fin.last L); let C₀ := heightEstUpperConst K M_in
  let C₁ := heightEstLowerConst K M_in; let T_big := C₀ * C₁ * T_hi
  have hC₀ := one_le_heightEstUpperConst K (hM1.trans hM_le)
  have hC₁ := one_le_heightEstLowerConst K (hM1.trans hM_le)
  have hC₀_loc := heightEstUpperConst_mono K (by linarith) hM_le
  have hC₁_loc := heightEstLowerConst_mono K (by linarith) hM_le
  have hC₁_loc_ge := one_le_heightEstLowerConst K hM1; have hγK : 0 < γ ^ K := pow_pos hγ0 _
  have hcm_ge := norm_coeff_ge_pow_of_rpow_ge hk hγ0.le hγ1 hm1 hcm
  have hb_lo : (β r₁.castSucc).1 ≤ b_r₁.1 := by rw [← hb_cast]; exact le_rfl
  have h_last : ∀ b : Fin (heightIdxLen k c), b.1 + 1 ≤ (β r₁.succ).1 →
      heightIdx k c b.succ = L → r₁.1 + 1 = s := fun b hb hLeq ↦ by
    have hβ_last : β r₁.succ = Fin.last (heightIdxLen k c) := le_antisymm (Fin.le_last _)
      (((heightIdx_strictMono k c).injective (hLeq.trans (heightIdx_last k c).symm)) ▸
        Fin.le_def.mpr (by simpa [Fin.val_succ] using hb))
    simpa [Fin.ext_iff] using hβs.injective (hβ_last.trans hβL.symm)
  have h_succ_L : ∀ b : Fin (heightIdxLen k c), heightIdx k c b.castSucc = L - m →
      T_hi < heightEst k c b → heightIdx k c b.succ = L := fun b hbeq hT ↦ by
    by_contra hne; have hrat : heightEst k c b ≤ 1 / γ ^ K := by
      rw [heightEst_def, hbeq]; exact heightStepRatio_le_inv_pow hk hγ0 hγ1 hmax (hbeq ▸
        heightIdx_strictMono k c Fin.castSucc_lt_succ) (lt_of_le_of_ne (heightIdx_le k c b.succ)
        hne) ((Fin.ext (by dsimp; omega) : (⟨L - (L - m), by omega⟩ : Fin (L + 1)) =
        ⟨m, by omega⟩).symm ▸ hcm_ge)
    linarith
  rcases eq_or_lt_of_le hq₁_le with hpref_eq | hq₁_strict
  · have hsm := lt_of_not_ge fun h ↦ h_notA ⟨hpref_eq, h⟩
    refine ⟨h_last b_r₁ (Nat.succ_le_of_lt hb_lt) (h_succ_L b_r₁ (by rw [hb_cast, hβeq, hpref_eq])
      hsm), hsm.le.trans ((hcomp r₁ b_r₁ hb_lo hb_lt).2.trans (mul_le_mul_of_nonneg_right hC₀_loc
      (tierRefHeight_nonneg k z l r₁))), ?_⟩
    rw [show (⟨L - tierPrefix l r₁.castSucc, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r₁.castSucc; omega⟩ : Fin (L + 1)) =
        ⟨m, by omega⟩ from Fin.ext (by dsimp; rw [hpref_eq]; omega), hpref_eq, Nat.sub_self,
      pow_zero, div_self (norm_pos_iff.mp (lt_of_lt_of_le hγK hcm_ge)), norm_one]
  · have hβ_lt : heightIdx k c (β r₁.castSucc) < L - m := by rw [hβeq]; exact hq₁_strict
    have hb_fin : (⟨(β r₁.castSucc).1, (hT_hi (β r₁.castSucc) hβ_lt).1⟩ :
        Fin (heightIdxLen k c)) = b_r₁ := Fin.ext (by simp [← hb_cast])
    have h_large : T_hi ≤ C₀ * tierRefHeight k z l r₁ := (hb_fin ▸ (hT_hi (β r₁.castSucc)
      hβ_lt).2).le.trans ((hcomp r₁ b_r₁ hb_lo hb_lt).2.trans (mul_le_mul_of_nonneg_right hC₀_loc
        (tierRefHeight_nonneg k z l r₁)))
    let S_b := (Finset.univ : Finset (Fin (heightIdxLen k c))).filter fun b ↦
      (β r₁.castSucc).1 ≤ b.1 ∧ b.1 < (β r₁.succ).1 ∧ heightIdx k c b.castSucc < L - m
    have hS_ne : S_b.Nonempty := ⟨b_r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_lo, hb_lt,
      by simpa [← hb_cast] using hβ_lt⟩⟩; let b_max := S_b.max' hS_ne
    obtain ⟨hbmax_lo, hbmax_hi, hbmax_lt⟩ := (Finset.mem_filter.mp (S_b.max'_mem hS_ne)).2
    have h_next : L - m ≤ heightIdx k c b_max.succ := by
      by_contra hnot; push Not at hnot; have hblt : b_max.1 + 1 < (β r₁.succ).1 := by
        by_contra hge; rw [show b_max.succ = β r₁.succ from Fin.ext (by simp [Fin.val_succ]; omega),
          hβeq] at hnot; exact hr₁_gt.not_gt hnot
      let b' : Fin (heightIdxLen k c) := ⟨b_max.1 + 1, by have := (β r₁.succ).isLt; omega⟩
      have hle' := S_b.le_max' b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Nat.le_succ_of_le hbmax_lo, hblt, by simpa [b', Fin.val_succ] using hnot⟩)
      change b'.1 ≤ b_max.1 at hle'; dsimp [b'] at hle'; omega
    have hr₁_last : r₁.1 + 1 = s := by
      rcases eq_or_lt_of_le h_next with h_eq | h_gt
      · have hb_in : b_max.1 + 1 < (β r₁.succ).1 := by
          by_contra hge
          rw [show b_max.succ = β r₁.succ from Fin.ext (by simp [Fin.val_succ]; omega),
            hβeq] at h_eq; omega
        let b' : Fin (heightIdxLen k c) := ⟨b_max.1 + 1, by have := (β r₁.succ).isLt; omega⟩
        have hb_est : T_big < heightEst k c b_max := by
          have hrat := hT_big b_max.castSucc hbmax_lt
          rwa [show heightStepRatio k c (heightIdx k c b_max.castSucc) (L - m) =
            heightEst k c b_max by rw [heightEst_def, h_eq]] at hrat
        have h_h : C₁ * T_hi < tierRefHeight k z l r₁ := lt_of_mul_lt_mul_left (lt_of_lt_of_le
          (by simpa [T_big, mul_assoc] using hb_est) ((hcomp r₁ b_max hbmax_lo hbmax_hi).2.trans
          (mul_le_mul_of_nonneg_right hC₀_loc (tierRefHeight_nonneg k z l r₁))))
          (zero_le_one.trans hC₀)
        have hb'_est : T_hi < heightEst k c b' := lt_of_lt_of_le (by rwa [← lt_div_iff₀'
          (zero_lt_one.trans_le hC₁), ← one_div_mul_eq_div] at h_h) ((mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le (zero_lt_one.trans_le hC₁_loc_ge) hC₁_loc)
          (tierRefHeight_nonneg k z l r₁)).trans (hcomp r₁ b' (by dsimp [b']; omega) hb_in).1)
        exact h_last b' hb_in (h_succ_L b' (by simpa [b', Fin.val_succ] using h_eq.symm) hb'_est)
      · refine h_last b_max hbmax_hi (by
          by_contra hne; have h1 := heightStepRatio_lt_of_gt_sub hk hγ0 hγ1 hδ0 hδ_kk hm1 hmL
            hbmax_lt h_gt (lt_of_le_of_ne (heightIdx_le k c b_max.succ) hne)
            (coeff_heightIdx_ne_zero hk hc0 hcL b_max.castSucc) hmax hcm hcn
          have h2 := le_heightEst k c b_max hbmax_lt (by omega); rw [heightEst_def] at h2; linarith)
    have hcm_blk : ‖c ⟨m, by omega⟩ / c ⟨L - tierPrefix l r₁.castSucc, by
        have := hreg.sum_l ▸ tierPrefix_le_last l r₁.castSucc; omega⟩‖ ≤
        (C₀ * tierRefHeight k z l r₁) ^
          (cumGapDeg k (L - m) - cumGapDeg k (tierPrefix l r₁.castSucc)) := by
      have hle_b0 : heightStepRatio k c (tierPrefix l r₁.castSucc) (L - m) ≤ heightEst k c b_r₁ :=
        by rw [← hβeq, ← hb_cast]; exact le_heightEst k c b_r₁ (by rwa [hb_cast, hβeq]) (by omega)
      rw [show (⟨m, by omega⟩ : Fin (L + 1)) = ⟨L - (L - m), by omega⟩ from Fin.ext (by
        dsimp; omega)]
      exact (heightStepRatio_le_iff_pow_le hk c hq₁_strict (by omega) (mul_nonneg
        (zero_le_one.trans hC₀) (tierRefHeight_nonneg k z l r₁))).mp (hle_b0.trans ((hcomp r₁ b_r₁
        hb_lo hb_lt).2.trans (mul_le_mul_of_nonneg_right hC₀_loc (tierRefHeight_nonneg k z l r₁))))
    exact ⟨hr₁_last, h_large, hcm_blk⟩

private lemma tierRefined_m_lt_last {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {G : ℝ → ℝ}
    (hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ (k (Fin.last L)) ^ 2) ≤ G x)
    (hG_align : ∀ x ≥ 1, heightEstUpperConst (k (Fin.last L)) x *
      heightEstLowerConst (k (Fin.last L)) x ^ k (Fin.last L) < G x)
    {S : ℝ} (hS : 1 ≤ S) (hG_S : ∀ x ≥ 1, S * x ≤ G x) {γ η_err δ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hη : 0 < η_err) (hδ0 : 0 < δ)
    (hδ_kk : δ < γ ^ (k (Fin.last L) * k (Fin.last L)))
    (hδ_big : δ < γ ^ k (Fin.last L) /
      (heightEstUpperConst (k (Fin.last L)) (tierScaleSeq L (k (Fin.last L)) G (Fin.last L)) *
        heightEstLowerConst (k (Fin.last L)) (tierScaleSeq L (k (Fin.last L)) G (Fin.last L)) *
        refinedTHi (k (Fin.last L)) (tierScaleSeq L (k (Fin.last L)) G (Fin.last L)) γ η_err) ^
          k (Fin.last L)) {m : ℕ} (hm1 : 1 ≤ m) (hmL : m < L) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) ≠ 0) (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1)
    (hcm : γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)))
    (hcn : ∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) : RefinedGrowthClaim k S G γ η_err m z := by
  let K := k (Fin.last L); let M_in := tierScaleSeq L K G (Fin.last L)
  let C₀ := heightEstUpperConst K M_in; let C₁ := heightEstLowerConst K M_in
  let T_hi := refinedTHi K M_in γ η_err; let T_big := C₀ * C₁ * T_hi
  obtain ⟨s, l, m_idx, hM1, hM_le, hreg, _, _, β, _, hβL, hβs, hβeq, hcomp⟩ :=
    heightEstProcedure_of_growth hL hk hk0 hG_ge hG_align hc0 hcL hz hanti
  have hreg_Min := hreg.mono_bounds hM_le hS ((le_mul_of_one_le_right (zero_le_one.trans hS)
    hM1).trans (hG_S _ hM1)); have hMin := one_le_tierScaleSeq L K hG_ge (Fin.last L)
  have hC₀ := one_le_heightEstUpperConst K hMin; have hC₁ := one_le_heightEstLowerConst K hMin
  have hC₀_loc := heightEstUpperConst_mono K (by linarith) hM_le
  have hT_big1 : 1 ≤ T_big := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₀ hC₁) (refinedTHi_ge_one hMin)
  have hδ1 : δ ≤ 1 := (hδ_big.trans_le (div_le_one_of_le₀ ((pow_le_one₀ hγ0.le hγ1).trans
    (one_le_pow₀ hT_big1)) (by positivity))).le
  have hcm_ge := norm_coeff_ge_pow_of_rpow_ge hk hγ0.le hγ1 hm1 hcm
  have hT_big_rat : ∀ q : Fin (heightIdxLen k c + 1), heightIdx k c q < L - m →
      T_big < heightStepRatio k c (heightIdx k c q) (L - m) := fun q hq ↦ by
    have hq_le := heightIdx_le k c q
    have hcu_pos : 0 < ‖c ⟨L - heightIdx k c q, by omega⟩‖ := norm_pos_iff.mpr
      (coeff_heightIdx_ne_zero hk hc0 hcL q)
    have hcu_le := (norm_coeff_le_pow_of_rpow_le hk hδ0.le hδ1
      (n := ⟨L - heightIdx k c q, by omega⟩) (by dsimp; omega)
      (hcn ⟨L - heightIdx k c q, by omega⟩ (by dsimp; omega))).2
    have hTK : T_big ^ K < γ ^ K / δ := by
      rw [lt_div_iff₀ hδ0, mul_comm, ← lt_div_iff₀ (by positivity)]; exact hδ_big
    have hpow : T_big ^ (cumGapDeg k (L - m) - cumGapDeg k (heightIdx k c q)) <
        ‖c ⟨L - (L - m), by omega⟩ / c ⟨L - heightIdx k c q, by omega⟩‖ := by
      rw [show (⟨L - (L - m), by omega⟩ : Fin (L + 1)) = ⟨m, by omega⟩ from
        Fin.ext (by dsimp; omega), norm_div]
      exact ((pow_le_pow_right₀ hT_big1 (Nat.sub_le_of_le_add ((cumGapDeg_le_last k _).trans
        (Nat.le_add_right _ _)))).trans_lt hTK).trans_le (div_le_div₀ (norm_nonneg _) hcm_ge
        hcu_pos hcu_le)
    by_contra hnot; push Not at hnot; exact not_lt.mpr ((heightStepRatio_le_iff_pow_le hk c hq
      (by omega) (zero_le_one.trans hT_big1)).mp hnot) hpow
  have hT_hi_rat : ∀ q : Fin (heightIdxLen k c + 1), heightIdx k c q < L - m →
      ∃ hq_lt : q.1 < heightIdxLen k c, T_hi < heightEst k c ⟨q.1, hq_lt⟩ := fun q hq ↦ by
    have hlt : heightIdx k c q < heightIdx k c (Fin.last (heightIdxLen k c)) := by
      rw [heightIdx_last]; exact hq.trans_le (Nat.sub_le L m)
    have hq_lt := Fin.lt_def.mp ((heightIdx_strictMono k c).lt_iff_lt.mp hlt)
    exact ⟨hq_lt, lt_of_le_of_lt (le_mul_of_one_le_left (zero_le_one.trans
      (refinedTHi_ge_one hMin)) (one_le_mul_of_one_le_of_one_le hC₀ hC₁))
      ((hT_big_rat q hq).trans_le (le_heightEst k c ⟨q.1, hq_lt⟩ (by simpa using hq) (by omega)))⟩
  let S_q := (Finset.univ : Finset (Fin (s + 1))).filter fun q ↦ tierPrefix l q ≤ L - m
  have hS_ne : S_q.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let q₁ := S_q.max' hS_ne
  have hq₁_le : tierPrefix l q₁ ≤ L - m := (Finset.mem_filter.mp (S_q.max'_mem hS_ne)).2
  have hq₁_lt : q₁.1 < s := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp q₁.isLt) fun h ↦ by
    have := (Fin.ext h : q₁ = Fin.last s) ▸ hq₁_le; rw [tierPrefix_last, hreg.sum_l] at this
    omega
  have hq₁_succ : L - m < tierPrefix l ⟨q₁.1 + 1, Nat.succ_lt_succ hq₁_lt⟩ := by
    by_contra hnot; push Not at hnot; have hle' := S_q.le_max'
      ⟨q₁.1 + 1, Nat.succ_lt_succ hq₁_lt⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)
    change q₁.1 + 1 ≤ q₁.1 at hle'; omega
  have h_below : ∀ r : Fin s, r.1 < q₁.1 → T_hi ≤ C₀ * tierRefHeight k z l r := fun r hr ↦ by
    have hβ_lt : heightIdx k c (β r.castSucc) < L - m := by
      rw [hβeq]; exact (tierPrefix_strictMono hreg.l_pos hr).trans_le hq₁_le
    let bf : Fin (heightIdxLen k c) := ⟨(β r.castSucc).1, by
      have := hβs (Fin.castSucc_lt_succ (i := r)); have := (β r.succ).isLt; omega⟩
    exact (hT_hi_rat (β r.castSucc) hβ_lt).2.le.trans ((hcomp r bf le_rfl (Fin.lt_def.mp (hβs
      (Fin.castSucc_lt_succ (i := r))))).2.trans (mul_le_mul_of_nonneg_right hC₀_loc
      (tierRefHeight_nonneg k z l r)))
  let r₁ : Fin s := ⟨q₁.1, hq₁_lt⟩; have hr₁_cast : r₁.castSucc = q₁ := Fin.ext rfl
  have hr₁_le : tierPrefix l r₁.castSucc ≤ L - m := hr₁_cast ▸ hq₁_le
  have hr₁_gt : L - m < tierPrefix l r₁.succ := by simpa [r₁, Fin.val_succ] using hq₁_succ
  have hq₁_m : q₁.1 ≤ L - m := (by induction q₁ using Fin.induction with
    | zero => simp
    | succ q ih => have := hreg.l_pos q; rw [tierPrefix_succ]; exact Nat.add_le_add ih this :
      q₁.1 ≤ tierPrefix l q₁).trans hq₁_le
  let b_r₁ : Fin (heightIdxLen k c) := ⟨(β r₁.castSucc).1, by
    have := hβs (Fin.castSucc_lt_succ (i := r₁)); have := (β r₁.succ).isLt; omega⟩
  have hb_lt := Fin.lt_def.mp (hβs (Fin.castSucc_lt_succ (i := r₁)))
  by_cases h_caseA : tierPrefix l q₁ = L - m ∧ heightEst k c b_r₁ ≤ T_hi
  · exact ⟨s, q₁.1, s - q₁.1, l, m_idx, hreg, hreg_Min, by omega, hreg.s_pos, hreg.s_le,
      Nat.le_succ_of_le hq₁_m, fun _ ↦ hq₁_m, fun r hr i hi ↦ root_lo_of_refHeight_lo hMin
      (by positivity) hreg_Min (h_below r hr) hi, fun r hr i hi ↦ root_hi_of_est_le hM_le hM1
      hreg (Fin.le_def.mpr (by dsimp [r₁]; omega)) (hcomp r₁ b_r₁ le_rfl hb_lt).1 h_caseA.2 hi,
      tier_sep_of_growth_S hM1 hG_S hreg, fun _ ↦ ⟨q₁, rfl, h_caseA.1⟩, fun h0 ↦ by omega⟩
  · obtain ⟨hr₁_last, h_large, hcm_blk⟩ := tierRefined_m_lt_last_case_s2_zero hk hc0 hcL hM1 hM_le
      hreg hγ0 hγ1 hδ0 hδ_kk hm1 hmL hmax hcm hcn hβL hβs hβeq hcomp hT_big_rat hT_hi_rat
      (inv_pow_le_refinedTHi (K := K) (η_err := η_err) hMin hγ0) r₁ b_r₁ rfl hb_lt hr₁_le
      hr₁_gt (hr₁_cast ▸ h_caseA)
    have hl_r₁ : m ≤ l r₁ := by have hp := tierPrefix_succ l r₁; rw [show r₁.succ = Fin.last s
      from Fin.ext (by simp [hr₁_last]), tierPrefix_last, hreg.sum_l] at hp; omega
    refine ⟨s, s, 0, l, m_idx, hreg, hreg_Min, (add_zero s).symm, hreg.s_pos, hreg.s_le,
      by dsimp [r₁] at hr₁_last; omega, fun h ↦ by omega, fun r _ i hi ↦ root_lo_of_refHeight_lo
      hMin (by positivity) hreg_Min (if hrlt : r.1 < r₁.1 then h_below r hrlt else
        (show r = r₁ from Fin.ext (by omega)) ▸ h_large) hi,
      fun r hr ↦ absurd hr (by omega), tier_sep_of_growth_S hM1 hG_S hreg, fun h ↦ by omega,
      fun _ ↦ ⟨rfl, fun r_last _ ↦ ?_⟩⟩
    have hr_eq : r_last = r₁ := Fin.ext (by omega); subst hr_eq
    obtain ⟨hh1, hh_eta⟩ := refHeight_ge_one_and_eta hMin h_large
    exact ⟨hl_r₁, norm_esymmNeg_cumGapDeg_intermediate_of_last hL hk hk0 hG_align hc0 hcL hz
      hanti hM1 hM_le hreg hγ0 hγ1 hη hm1 hmL hmax hcm r₁ hr₁_le hh_eta hh1 hcm_blk⟩

private lemma tierRefined_of_growth {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {G : ℝ → ℝ}
    (hG_ge : ∀ x ≥ 1, max x ((2 : ℝ) ^ (k (Fin.last L)) ^ 2) ≤ G x)
    (hG_align : ∀ x ≥ 1, heightEstUpperConst (k (Fin.last L)) x *
      heightEstLowerConst (k (Fin.last L)) x ^ k (Fin.last L) < G x)
    {S : ℝ} (hS : 1 ≤ S) (hG_S : ∀ x ≥ 1, S * x ≤ G x) {γ η_err δ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ ≤ 1) (hη : 0 < η_err) (hδ0 : 0 < δ)
    (hδ_kk : δ < γ ^ (k (Fin.last L) * k (Fin.last L)))
    (hδ_big : δ < γ ^ k (Fin.last L) /
      (heightEstUpperConst (k (Fin.last L)) (tierScaleSeq L (k (Fin.last L)) G (Fin.last L)) *
        heightEstLowerConst (k (Fin.last L)) (tierScaleSeq L (k (Fin.last L)) G (Fin.last L)) *
        refinedTHi (k (Fin.last L)) (tierScaleSeq L (k (Fin.last L)) G (Fin.last L)) γ η_err) ^
          k (Fin.last L)) {m : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) ≠ 0) (hmax : ∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1)
    (hcm : γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)))
    (hcn : ∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ)
    {z : Fin (k (Fin.last L)) → ℂ} (hz : IsRootEnumeration (sparsePoly k c) z)
    (hanti : Antitone fun i ↦ ‖z i‖) : RefinedGrowthClaim k S G γ η_err m z := by
  rcases eq_or_lt_of_le hmL with rfl | hm_lt
  · exact tierRefined_m_eq_last hL hk hk0 hG_ge hG_align hS hG_S hγ0 hγ1 hη hc0 hcL hmax
      (by simpa [Fin.last] using hcm) hz hanti
  · exact tierRefined_m_lt_last hL hk hk0 hG_ge hG_align hS hG_S hγ0 hγ1 hη hδ0 hδ_kk hδ_big
      hm1 hm_lt hc0 hcL hmax hcm hcn hz hanti

private lemma growth_core_props (K : ℕ) (S : ℝ) (f : ℝ → ℝ) :
    let G : ℝ → ℝ := fun x ↦ max (max x ((2 : ℝ) ^ K ^ 2))
      (max (max (S * x) (max (2 * x) (f x)))
        (heightEstUpperConst K x * heightEstLowerConst K x ^ K + 1))
    (∀ x ≥ 1, max x ((2 : ℝ) ^ K ^ 2) ≤ G x) ∧ (∀ x ≥ 1, S * x ≤ G x) ∧
      (∀ x ≥ 1, heightEstUpperConst K x * heightEstLowerConst K x ^ K < G x) ∧
      (∀ x ≥ 1, 2 * x ≤ G x) ∧ (∀ x ≥ 1, f x ≤ G x) :=
  ⟨fun _ _ ↦ le_max_left _ _, fun _ _ ↦ (le_max_left _ _).trans ((le_max_left _ _).trans
    (le_max_right _ _)), fun _ _ ↦ lt_of_lt_of_le (lt_add_one _) ((le_max_right _ _).trans
    (le_max_right _ _)), fun _ _ ↦ (le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_left _ _).trans (le_max_right _ _))), fun _ _ ↦ (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))⟩

/-- Proposition `prop:tierRefined` (`main.tex:664--739`): refined tier classification under
lower/upper normalized coefficient bounds with descending separation `S * ‖z i₂‖ ≤ ‖z i₁‖` and
arbitrary symmetric-function tolerance `η_err > 0`. -/
theorem tierRefined {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S)
    {γ η_err : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 < η_err) :
    ∃ M_in ≥ 1, ∃ c_lo > 0, ∃ C_hi > 0, ∃ δ > 0, ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L),
        ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
          (∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1) →
          γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)) →
          (∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ) →
          ∀ {z : Fin (k (Fin.last L)) → ℂ},
            IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
            ∃ (s s₁ s₂ : ℕ) (l : Fin s → ℕ), IsTierRegime k z l M_in S ∧
              s = s₁ + s₂ ∧ 1 ≤ s ∧ s ≤ L ∧ s₁ ≤ L - m + 1 ∧ (1 ≤ s₂ → s₁ ≤ L - m) ∧
              (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r, c_lo ≤ ‖z i‖) ∧
              (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r, ‖z i‖ ≤ C_hi) ∧
              (∀ r₁ r₂ : Fin s, r₁ < r₂ →
                ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
                  S * ‖z i₂‖ ≤ ‖z i₁‖) ∧
              (1 ≤ s₂ → ∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = L - m) ∧
              (s₂ = 0 → s₁ = s ∧ ∀ r_last : Fin s, r_last.1 + 1 = s → m ≤ l r_last ∧
                ∀ j : ℕ, L - m < tierPrefix l r_last.castSucc + j →
                  tierPrefix l r_last.castSucc + j < L →
                  ‖esymmNeg (Finset.univ.val.map z)
                    (cumGapDeg k (tierPrefix l r_last.castSucc + j))‖ ≤
                    η_err * tierHeightProd k z l r_last.castSucc * tierRefHeight k z l r_last ^
                      (cumGapDeg k (tierPrefix l r_last.castSucc + j) -
                        cumGapDeg k (tierPrefix l r_last.castSucc))) := by
  let K := k (Fin.last L)
  let G : ℝ → ℝ := fun x ↦ max (max x ((2 : ℝ) ^ K ^ 2)) (max (max (S * x) (max (2 * x) 1))
    (heightEstUpperConst K x * heightEstLowerConst K x ^ K + 1))
  obtain ⟨hG_ge, hG_S, hG_align, _, _⟩ := growth_core_props K S (fun _ ↦ 1)
  let M_in := tierScaleSeq L K G (Fin.last L); let C₀ := heightEstUpperConst K M_in
  let C₁ := heightEstLowerConst K M_in; let T_hi := refinedTHi K M_in γ η_err
  have hMin := one_le_tierScaleSeq L K hG_ge (Fin.last L)
  have hC₀ := one_le_heightEstUpperConst K hMin; have hC₁ := one_le_heightEstLowerConst K hMin
  have hThi := refinedTHi_ge_one (K := K) (γ := γ) (η_err := η_err) hMin
  let δ := (1 / 2 : ℝ) * min (γ ^ (K * K)) (γ ^ K / (C₀ * C₁ * T_hi) ^ K)
  refine ⟨M_in, hMin, (1 / (M_in * C₀)) * T_hi, by positivity, C₁ * T_hi, by positivity, δ,
    by positivity, fun {m} hm1 hmL {c} hc0 hcL hmax hcm hcn {z} hz hanti ↦ ?_⟩
  obtain ⟨s, s₁, s₂, l, _, _, hregM, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    tierRefined_of_growth hL hk hk0 hG_ge hG_align hS hG_S hγ0 hγ1 hη (by positivity)
      ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_lt
        (by have : 0 < γ ^ (K * K) := pow_pos hγ0 _; linarith))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_lt
        (by have : 0 < γ ^ K / (C₀ * C₁ * T_hi) ^ K := div_pos (pow_pos hγ0 _) (by positivity)
            linarith)) hm1 hmL hc0 hcL hmax hcm hcn hz hanti
  exact ⟨s, s₁, s₂, l, hregM, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

end RefinedTierClassification

section RefinedStructureTheorem

private lemma tierStrucFine_small_tail_ball_le {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_loc M_in G_val δ_loc ε_loc ε δ_cl_min η_err : ℝ}
    (hM1 : 1 ≤ M_loc) (hM_le : M_loc ≤ M_in) (hreg : IsTierRegime k z l M_loc G_val)
    (hsep2 : 2 * M_loc ≤ G_val) (hδ_loc : δ_cl_min ≤ δ_loc)
    (hε_loc : ε ≤ ε_loc) (hη_pos : 0 < η_err)
    (hη_eq : η_err = δ_cl_min / (2 * M_in ^ k (Fin.last L)))
    (hsep_delta : (2 : ℝ) ^ k (Fin.last L) * M_loc / G_val ≤ (1 / 2 : ℝ) * δ_loc)
    (hclust : ∀ (r : Fin s) (Dtilde : Finset ℕ), 0 ∈ Dtilde → tierDegree k l r ∈ Dtilde →
      (∀ d ∈ Dtilde, d ≤ tierDegree k l r) → (∀ j ≤ tierDegree k l r, j ∉ Dtilde →
        ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ_loc * tierRefHeight k z l r ^ j) →
      ∀ i ∈ tierRootIdxSet k l r,
        (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε_loc * ‖z i‖).card ≤ Dtilde.card - 1)
    {m : ℕ} (r : Fin s) (hr_last : r.1 + 1 = s) (hm_last : m ≤ l r) (hbound : ∀ j : ℕ,
      L - m < tierPrefix l r.castSucc + j → tierPrefix l r.castSucc + j < L →
      ‖esymmNeg (Finset.univ.val.map z) (cumGapDeg k (tierPrefix l r.castSucc + j))‖ ≤
        η_err * tierHeightProd k z l r.castSucc * tierRefHeight k z l r ^
          (cumGapDeg k (tierPrefix l r.castSucc + j) - cumGapDeg k (tierPrefix l r.castSucc)))
    {i : Fin (k (Fin.last L))} (hi : i ∈ tierRootIdxSet k l r) :
    (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ L - m + 1 := by
  let K := k (Fin.last L); have hMin := hM1.trans hM_le; have hG_pos : 0 < G_val := by linarith
  have hr_sum := tierPrefix_succ l r; have hsum_last : tierPrefix l r.succ = L := by
    rw [show r.succ = Fin.last s from Fin.ext (by simp [hr_last]), tierPrefix_last, hreg.sum_l]
  let Dtilde := (tierCriticalIndexSet k l r).filter fun d ↦ d = tierDegree k l r ∨
    ∃ j ≤ l r, tierPrefix l r.castSucc + j ≤ L - m ∧ tierCumGapDeg k l r j = d
  have h0_mem : 0 ∈ Dtilde := Finset.mem_filter.mpr ⟨zero_mem_tierCriticalIndexSet k l r,
    Or.inr ⟨0, Nat.zero_le _, by simpa using (by omega : tierPrefix l r.castSucc ≤ L - m),
      tierCumGapDeg_zero k l r⟩⟩
  have hD_mem : tierDegree k l r ∈ Dtilde := Finset.mem_filter.mpr ⟨tierCumGapDeg_last k l r ▸
    (mem_tierCriticalIndexSet_iff k l r _).mpr ⟨l r, le_rfl, rfl⟩, Or.inl rfl⟩
  have hle_D : ∀ d ∈ Dtilde, d ≤ tierDegree k l r := fun d hd ↦ by
    obtain ⟨m', _, rfl⟩ := (mem_tierCriticalIndexSet_iff k l r d).mp (Finset.mem_filter.mp hd).1
    rw [← tierCumGapDeg_last k l r, tierCumGapDeg_def, tierCumGapDeg_def, ← hr_sum]
    have := cumGapDeg_monotone hk.monotone (by omega : tierPrefix l r.castSucc + m' ≤
      tierPrefix l r.succ); omega
  have hcard_le : Dtilde.card ≤ L - m + 2 := by
    have hsub : Dtilde ⊆ insert (tierDegree k l r) ((Finset.range (L - m + 1)).image fun u ↦
        cumGapDeg k u - cumGapDeg k (tierPrefix l r.castSucc)) := fun d hd ↦ by
      rw [Finset.mem_insert]; rcases (Finset.mem_filter.mp hd).2 with rfl | ⟨j, _, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Finset.mem_image.mpr ⟨tierPrefix l r.castSucc + j,
          Finset.mem_range.mpr (by omega), (tierCumGapDeg_def k l r j).symm⟩)
    have himg := Finset.card_image_le (s := Finset.range (L - m + 1))
      (f := fun u ↦ cumGapDeg k u - cumGapDeg k (tierPrefix l r.castSucc))
    rw [Finset.card_range] at himg
    exact ((Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)).trans (by omega)
  have hsmall_tail : ∀ j ≤ tierDegree k l r, j ∉ Dtilde →
      ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ_loc * tierRefHeight k z l r ^ j := fun j hj hnot ↦ by
    have hch : (K.choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.choose_le_two_pow K _
    have h_nc : (K.choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) * (M_loc / G_val) *
        tierRefHeight k z l r ^ j ≤ (1 / 2 : ℝ) * δ_loc * tierRefHeight k z l r ^ j :=
      mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_right hch (div_nonneg
        (zero_le_one.trans hM1) hG_pos.le)).trans_eq (by ring)).trans hsep_delta)
        (pow_nonneg (tierRefHeight_nonneg k z l r) _)
    have hδ0 : 0 ≤ δ_loc := by
      have : (0 : ℝ) ≤ (2 : ℝ) ^ K * M_loc / G_val := by positivity
      linarith
    by_cases hj_crit : j ∈ tierCriticalIndexSet k l r
    · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero fun h0 ↦ hnot (h0 ▸ h0_mem)
      obtain ⟨j', hj'_le, hj'_eq⟩ := (mem_tierCriticalIndexSet_iff k l r j).mp hj_crit
      have hj'_lt : j' < l r := lt_of_le_of_ne hj'_le fun heq ↦ hnot (Finset.mem_filter.mpr
        ⟨hj_crit, Or.inl (by rw [← hj'_eq, heq, tierCumGapDeg_last])⟩)
      have hj_gt : L - m < tierPrefix l r.castSucc + j' := by
        by_contra hle; push Not at hle
        exact hnot (Finset.mem_filter.mpr ⟨hj_crit, Or.inr ⟨j', hj'_le, hle, hj'_eq⟩⟩)
      have h1 := norm_esymmNeg_tierRoots_sub_tierSymmTarget_le hk hk0 hc0 hz hanti hreg r hj1 hj
      have hbd' := hbound j' hj_gt (by omega); rw [← tierCumGapDeg_def k l r j', hj'_eq] at hbd'
      have hj_exp : cumGapDeg k (tierPrefix l r.castSucc) + j =
          cumGapDeg k (tierPrefix l r.castSucc + j') := by
        rw [← hj'_eq, tierCumGapDeg_def]
        exact Nat.add_sub_cancel' (cumGapDeg_monotone hk.monotone (Nat.le_add_right _ _))
      have htarget : ‖tierSymmTarget k z l r j‖ ≤ (1 / 2 : ℝ) * δ_loc *
          tierRefHeight k z l r ^ j := by
        rw [tierSymmTarget_def, hj_exp, norm_div]
        have hP := tierHeightProd_pos hk hk0 hc0 hz hreg r.castSucc
        have hden' : (1 / M_in) ^ K * tierHeightProd k z l r.castSucc ≤
            ‖esymmNeg (higherTierRoots k z l r) (cumGapDeg k (tierPrefix l r.castSucc))‖ :=
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
            (one_div_le_one_div_of_le (zero_lt_one.trans_le hM1) hM_le) K) hP.le).trans
            (le_norm_esymmNeg_higherTierRoots hk hreg r)
        have hdiv : η_err * tierHeightProd k z l r.castSucc * tierRefHeight k z l r ^ j /
              ((1 / M_in) ^ K * tierHeightProd k z l r.castSucc) =
            (η_err * M_in ^ K) * tierRefHeight k z l r ^ j := by
          rw [one_div_pow]; field_simp [hP.ne']
        have hη_le : η_err * M_in ^ K ≤ (1 / 2 : ℝ) * δ_loc :=
          (by dsimp [K]; rw [hη_eq]; field_simp [(zero_lt_one.trans_le hMin).ne'] :
            η_err * M_in ^ K = (1 / 2 : ℝ) * δ_cl_min).trans_le (by linarith)
        exact ((div_le_div₀ (mul_nonneg (mul_nonneg hη_pos.le hP.le) (pow_nonneg
          (tierRefHeight_nonneg _ _ _ _) _)) hbd' (mul_pos (pow_pos (one_div_pos.mpr
          (zero_lt_one.trans_le hMin)) _) hP) hden').trans_eq hdiv).trans
          (mul_le_mul_of_nonneg_right hη_le (pow_nonneg (tierRefHeight_nonneg k z l r) _))
      linarith [norm_sub_norm_le (esymmNeg (tierRoots k z l r) j) (tierSymmTarget k z l r j)]
    · exact ((norm_esymmNeg_tierRoots_le_of_notMem hk hk0 hc0 hcL hz hanti hreg r hj_crit).trans
        h_nc).trans (mul_le_mul_of_nonneg_right (by linarith)
          (pow_nonneg (tierRefHeight_nonneg k z l r) _))
  refine (Finset.card_le_card fun _ hj ↦ ?_).trans ((hclust r Dtilde h0_mem hD_mem hle_D
    hsmall_tail i hi).trans (Nat.sub_le_of_le_add hcard_le))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.trans_le (mul_le_mul_of_nonneg_right hε_loc (norm_nonneg _))

private lemma tierStrucFine_crit_ball_le {L s : ℕ} {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {c : Fin (L + 1) → ℂ} (hc0 : c 0 ≠ 0)
    (hcL : c (Fin.last L) ≠ 0) {z : Fin (k (Fin.last L)) → ℂ}
    (hz : IsRootEnumeration (sparsePoly k c) z) (hanti : Antitone fun i ↦ ‖z i‖)
    {l : Fin s → ℕ} {M_loc G_val δ_loc ε_loc ε : ℝ}
    (hM1 : 1 ≤ M_loc) (hreg : IsTierRegime k z l M_loc G_val)
    (hsep2 : 2 * M_loc ≤ G_val) (hε_loc : ε ≤ ε_loc)
    (hsep_delta : (2 : ℝ) ^ k (Fin.last L) * M_loc / G_val ≤ (1 / 2 : ℝ) * δ_loc)
    (hδ_pos : 0 < δ_loc) (hclust : ∀ (r : Fin s) (Dtilde : Finset ℕ), 0 ∈ Dtilde →
      tierDegree k l r ∈ Dtilde → (∀ d ∈ Dtilde, d ≤ tierDegree k l r) → (∀ j ≤ tierDegree k l r,
        j ∉ Dtilde → ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ_loc * tierRefHeight k z l r ^ j) →
      ∀ i ∈ tierRootIdxSet k l r,
        (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε_loc * ‖z i‖).card ≤ Dtilde.card - 1)
    (r : Fin s) {B : ℕ} (hlB : l r ≤ B) {i : Fin (k (Fin.last L))} (hi : i ∈ tierRootIdxSet k l r) :
    (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ B := by
  let K := k (Fin.last L); have hsum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸ tierPrefix_le_last l
    r.succ; have hr_succ := tierPrefix_succ l r; have hG_pos : 0 < G_val := by linarith
  have hD_mem : tierDegree k l r ∈ tierCriticalIndexSet k l r :=
    tierCumGapDeg_last k l r ▸ (mem_tierCriticalIndexSet_iff k l r _).mpr ⟨l r, le_rfl, rfl⟩
  have hle : ∀ d ∈ tierCriticalIndexSet k l r, d ≤ tierDegree k l r := fun d hd ↦ by
    obtain ⟨m', _, rfl⟩ := (mem_tierCriticalIndexSet_iff k l r d).mp hd
    rw [← tierCumGapDeg_last k l r, tierCumGapDeg_def, tierCumGapDeg_def, ← hr_succ]
    have := cumGapDeg_monotone hk.monotone (by omega : tierPrefix l r.castSucc + m' ≤
      tierPrefix l r.succ); omega
  have hsmall : ∀ j ≤ tierDegree k l r, j ∉ tierCriticalIndexSet k l r →
      ‖esymmNeg (tierRoots k z l r) j‖ ≤ δ_loc * tierRefHeight k z l r ^ j := fun j _ hnot ↦ by
    have hch : (K.choose (cumGapDeg k (tierPrefix l r.castSucc) + j) : ℝ) ≤ (2 : ℝ) ^ K := by
      exact_mod_cast Nat.choose_le_two_pow K _
    exact ((norm_esymmNeg_tierRoots_le_of_notMem hk hk0 hc0 hcL hz hanti hreg r hnot).trans
      (mul_le_mul_of_nonneg_right (((mul_le_mul_of_nonneg_right hch (div_nonneg (zero_le_one.trans
        hM1) hG_pos.le)).trans_eq (by ring)).trans hsep_delta)
        (pow_nonneg (tierRefHeight_nonneg k z l r) _))).trans
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (tierRefHeight_nonneg k z l r) _))
  have hcard : (tierCriticalIndexSet k l r).card = l r + 1 := by
    rw [tierCriticalIndexSet_def, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab; rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have := cumGapDeg_monotone hk.monotone (Nat.le_add_right (tierPrefix l r.castSucc) a)
    have := cumGapDeg_monotone hk.monotone (Nat.le_add_right (tierPrefix l r.castSucc) b)
    rw [tierCumGapDeg_def, tierCumGapDeg_def] at hab
    have := (cumGapDeg_strictMono hk).injOn (by omega : tierPrefix l r.castSucc + a ≤ L)
      (by omega : tierPrefix l r.castSucc + b ≤ L) (by omega); omega
  have hbd : (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤
      (tierCriticalIndexSet k l r).card - 1 := (Finset.card_le_card fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (mul_le_mul_of_nonneg_right hε_loc (norm_nonneg _))).trans (hclust r
      (tierCriticalIndexSet k l r) (zero_mem_tierCriticalIndexSet k l r) hD_mem hle hsmall i hi)
  rw [hcard, Nat.add_sub_cancel] at hbd; exact hbd.trans hlB

/-- Theorem `thm:tierStrucFine` (`main.tex:123--136, 684--694`, complex version):
refined root stratification into large and small tiers with sharp cluster-size bounds (`≤ L - m + 1`
always; `≤ L - m` in large tiers and `≤ m` in small tiers whenever `s₂ ≥ 1`) and total small-tier
root count bound `∑_{r ≥ s₁} D(T_r) ≤ k m` (`main.tex:1012`). -/
theorem tierStrucFine {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ M_in ≥ 1, ∃ ε > 0, ε ≤ 1 / 2 ∧ ∃ c_lo > 0, ∃ C_hi > 0, ∃ δ > 0,
      ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L),
        ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
          (∀ j : Fin (L + 1), 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1) →
          γ ≤ ‖c ⟨m, by omega⟩‖ ^ (1 / (k ⟨m, by omega⟩ : ℝ)) →
          (∀ n : Fin (L + 1), m < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ) →
          ∀ {z : Fin (k (Fin.last L)) → ℂ},
            IsRootEnumeration (sparsePoly k c) z → Antitone (fun i ↦ ‖z i‖) →
            ∃ (s s₁ s₂ : ℕ) (l : Fin s → ℕ) (M_loc : ℝ),
              1 ≤ M_loc ∧ M_loc ≤ M_in ∧ IsTierRegime k z l M_loc (S * M_loc) ∧
              IsTierRegime k z l M_in S ∧
              s = s₁ + s₂ ∧ 1 ≤ s ∧ s ≤ L ∧ s₁ ≤ L - m + 1 ∧ (1 ≤ s₂ → s₁ ≤ L - m) ∧
              (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r, c_lo ≤ ‖z i‖) ∧
              (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r, ‖z i‖ ≤ C_hi) ∧
              (∀ r₁ r₂ : Fin s, r₁ < r₂ →
                ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂,
                  S * ‖z i₂‖ ≤ ‖z i₁‖) ∧
              (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
                (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ L - m + 1) ∧
              (1 ≤ s₂ → (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
                  (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ L - m) ∧
                (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r,
                  (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ m) ∧
                (∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = L - m)) ∧
              (∑ r : Fin s, if s₁ ≤ r.1 then tierDegree k l r else 0) ≤ k ⟨m, by omega⟩ := by
  classical
  let K := k (Fin.last L)
  let clustDeltaFn : ℝ → ℝ := fun x ↦
    if hx : 1 ≤ x then Classical.choose (singleTierStruc_tierRoots_univ hL hk hk0 hx) else 1
  let epsFn : ℝ → ℝ := fun x ↦ if hx : 1 ≤ x then
    Classical.choose (Classical.choose_spec (singleTierStruc_tierRoots_univ hL hk hk0 hx)).2 else 1
  let G : ℝ → ℝ := fun x ↦ max (max x ((2 : ℝ) ^ K ^ 2)) (max (max (S * x)
    (max (2 * x) (2 * (2 : ℝ) ^ K * x / clustDeltaFn x)))
    (heightEstUpperConst K x * heightEstLowerConst K x ^ K + 1))
  obtain ⟨hG_ge, hG_S, hG_align, hG_2, hG_sep⟩ :=
    growth_core_props K S (fun x ↦ 2 * (2 : ℝ) ^ K * x / clustDeltaFn x)
  let M_in := tierScaleSeq L K G (Fin.last L)
  let bScale : Fin L → ℝ := fun q ↦ tierScaleSeq L K G q.castSucc ^ L * tierScaleSeq L K G 0
  have hb_ge1 : ∀ q : Fin L, 1 ≤ bScale q := fun q ↦ one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_tierScaleSeq L K hG_ge q.castSucc)) (one_le_tierScaleSeq L K hG_ge 0)
  let ε_raw := (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun q ↦
    epsFn (bScale q)
  have hε_raw : 0 < ε_raw := (Finset.lt_inf'_iff ⟨⟨0, hL⟩, Finset.mem_univ _⟩).mpr fun q _ ↦ by
    have hq := hb_ge1 q; dsimp [epsFn]; rw [dite_eq_left hq]; exact (Classical.choose_spec
      (Classical.choose_spec (singleTierStruc_tierRoots_univ hL hk hk0 hq)).2).1
  let ε := min ε_raw (1 / 2)
  let δ_cl_min := (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun q ↦
    clustDeltaFn (bScale q)
  have hδ_cl : 0 < δ_cl_min := (Finset.lt_inf'_iff ⟨⟨0, hL⟩, Finset.mem_univ _⟩).mpr fun q _ ↦ by
    have hq := hb_ge1 q; dsimp [clustDeltaFn]; rw [dite_eq_left hq]
    exact (Classical.choose_spec (singleTierStruc_tierRoots_univ hL hk hk0 hq)).1
  have hMin := one_le_tierScaleSeq L K hG_ge (Fin.last L); let C₀ := heightEstUpperConst K M_in
  let C₁ := heightEstLowerConst K M_in; let η_err := δ_cl_min / (2 * M_in ^ K)
  have hη_pos : 0 < η_err := by positivity
  let T_hi := refinedTHi K M_in γ η_err
  have hC₀ := one_le_heightEstUpperConst K hMin; have hC₁ := one_le_heightEstLowerConst K hMin
  have hThi := refinedTHi_ge_one (K := K) (γ := γ) (η_err := η_err) hMin
  let δ := (1 / 2 : ℝ) * min (γ ^ (K * K)) (γ ^ K / (C₀ * C₁ * T_hi) ^ K)
  refine ⟨M_in, hMin, ε, lt_min hε_raw (by norm_num), min_le_right _ _,
    (1 / (M_in * C₀)) * T_hi, by positivity, C₁ * T_hi, by positivity, δ, by positivity,
    fun {m} hm1 hmL {c} hc0 hcL hmax hcm hcn {z} hz hanti ↦ ?_⟩
  obtain ⟨s, s₁, s₂, l, m_idx, hreg, hregM, hs_eq, hs1, hsL, hs₁_le, hs₂_impl, hlo, hhi,
      hsep, hpref, hs₂0⟩ := tierRefined_of_growth hL hk hk0 hG_ge hG_align hS hG_S hγ0 hγ1 hη_pos
      (by positivity) ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans_lt
        (by have : 0 < γ ^ (K * K) := pow_pos hγ0 _; linarith))
      ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_lt
        (by have : 0 < γ ^ K / (C₀ * C₁ * T_hi) ^ K := div_pos (pow_pos hγ0 _) (by positivity)
            linarith)) hm1 hmL hc0 hcL hmax hcm hcn hz hanti
  let M_loc := bScale m_idx; have hM1 := hb_ge1 m_idx
  have hM_le := tierScaleSeq_in_le_last hL K hG_ge m_idx
  have hreg_S := hreg.mono_bounds le_rfl (one_le_mul_of_one_le_of_one_le hS hM1) (hG_S M_loc hM1)
  let δ_loc := Classical.choose (singleTierStruc_tierRoots_univ hL hk hk0 hM1)
  have hδ_loc : δ_cl_min ≤ δ_loc := (Finset.inf'_le (fun q ↦ clustDeltaFn (bScale q))
    (Finset.mem_univ m_idx)).trans_eq (by dsimp only [clustDeltaFn]; exact dite_eq_left hM1)
  have hε_loc : ε ≤ Classical.choose (Classical.choose_spec
      (singleTierStruc_tierRoots_univ hL hk hk0 hM1)).2 := (min_le_left _ _).trans
    ((Finset.inf'_le (fun q ↦ epsFn (bScale q)) (Finset.mem_univ m_idx)).trans_eq
      (by dsimp only [epsFn]; exact dite_eq_left hM1))
  have hδ_loc_pos := (Classical.choose_spec (singleTierStruc_tierRoots_univ hL hk hk0 hM1)).1
  have hsep2 : 2 * M_loc ≤ G M_loc := hG_2 M_loc hM1
  have hsep_dh : (2 : ℝ) ^ K * M_loc / G M_loc ≤ (1 / 2 : ℝ) * δ_loc := by
    have h1 : 2 * (2 : ℝ) ^ K * M_loc / δ_loc ≤ G M_loc :=
      (show 2 * (2 : ℝ) ^ K * M_loc / δ_loc = (fun x ↦ 2 * (2 : ℝ) ^ K * x / clustDeltaFn x)
        M_loc by dsimp only [clustDeltaFn]; rw [dite_eq_left hM1]).trans_le (hG_sep M_loc hM1)
    have hG_pos : 0 < G M_loc := lt_of_lt_of_le (by positivity) hsep2
    rw [div_le_iff₀ hδ_loc_pos] at h1; rw [div_le_iff₀ hG_pos]; linarith
  have hclust' := (Classical.choose_spec (Classical.choose_spec
    (singleTierStruc_tierRoots_univ hL hk hk0 hM1)).2).2 hc0 hcL hz hreg hsep2
  have h_crit : ∀ (r : Fin s) {B : ℕ}, l r ≤ B → ∀ i ∈ tierRootIdxSet k l r,
      (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ B := fun r B hlB i hi ↦
    tierStrucFine_crit_ball_le hk hk0 hc0 hcL hz hanti hM1 hreg hsep2 hε_loc hsep_dh hδ_loc_pos
      hclust' r hlB hi
  have h_pos : 1 ≤ s₂ → (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
        (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ L - m) ∧
      (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r,
        (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ m) ∧
      (∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = L - m) := fun hs₂_pos ↦ by
    obtain ⟨q, hq1, hq2⟩ := hpref hs₂_pos
    refine ⟨fun r hr i hi ↦ ?_, fun r hr i hi ↦ ?_, q, hq1, hq2⟩
    · have := tierPrefix_monotone l (Fin.le_def.mpr (by rw [Fin.val_succ]; omega) : r.succ ≤ q)
      have := tierPrefix_succ l r; exact h_crit r (by omega) i hi
    · have := tierPrefix_monotone l (Fin.le_def.mpr (by rw [Fin.val_castSucc]; omega) :
        q ≤ r.castSucc); have := hreg.sum_l ▸ tierPrefix_le_last l r.succ
      have := tierPrefix_succ l r; exact h_crit r (by omega) i hi
  refine ⟨s, s₁, s₂, l, M_loc, hM1, hM_le, hreg_S, hregM, hs_eq, hs1, hsL, hs₁_le,
    hs₂_impl, hlo, hhi, hsep, ?_, h_pos, ?_⟩
  · by_cases hs₂_pos : 1 ≤ s₂
    · exact fun r hr i hi ↦ ((h_pos hs₂_pos).1 r hr i hi).trans (Nat.le_succ _)
    · obtain ⟨_, hlast⟩ := hs₂0 (Nat.eq_zero_of_not_pos hs₂_pos); intro r _ i hi
      by_cases hl_le : l r ≤ L - m + 1
      · exact h_crit r hl_le i hi
      · have hr_last : r.1 + 1 = s := by
          by_contra hne; let rl : Fin s := ⟨s - 1, by omega⟩
          have h1 : tierPrefix l r.succ ≤ tierPrefix l rl.castSucc := tierPrefix_monotone l
            (Fin.le_def.mpr (by simpa [Fin.val_succ, rl] using (by omega : r.1 + 1 ≤ s - 1)))
          obtain ⟨hm_last, _⟩ := hlast rl (by dsimp [rl]; omega)
          have h3 : tierPrefix l rl.succ = L := by rw [show rl.succ = Fin.last s from Fin.ext
            (by simp [rl]; omega), tierPrefix_last, hreg.sum_l]
          have h_pref : tierPrefix l r.succ + m ≤ L :=
            (Nat.add_le_add h1 hm_last).trans_eq ((tierPrefix_succ l rl).symm.trans h3)
          exact absurd ((Nat.le_sub_of_add_le ((Nat.add_le_add_right ((Nat.le_add_left (l r)
            _).trans (tierPrefix_succ l r).ge) m).trans h_pref)).trans (Nat.le_succ _)) hl_le
        obtain ⟨hm_last, hbd⟩ := hlast r hr_last
        exact tierStrucFine_small_tail_ball_le hk hk0 hc0 hcL hz hanti hM1 hM_le hreg hsep2
          hδ_loc hε_loc hη_pos rfl hsep_dh hclust' r hr_last hm_last hbd hi
  · by_cases hs₂_pos : 1 ≤ s₂
    · obtain ⟨q, hq1, hq2⟩ := hpref hs₂_pos; have hs₁_s : s₁ ≤ s := hs_eq ▸ Nat.le_add_right _ _
      rw [sum_tierDegree_from_eq hk.monotone hk0 hreg.sum_l hs₁_s,
        (Fin.ext hq1.symm : (⟨s₁, Nat.lt_succ_of_le hs₁_s⟩ : Fin (s + 1)) = q), hq2,
        cumGapDeg_of_le k (Nat.sub_le L m), show (⟨L - (L - m), Nat.lt_succ_of_le
          (Nat.sub_le _ _)⟩ : Fin (L + 1)) = ⟨m, Nat.lt_succ_of_le hmL⟩ from
          Fin.ext (Nat.sub_sub_self hmL)]
      exact Nat.sub_le_of_le_add (Nat.add_sub_cancel' (hk.monotone (Fin.le_last _))).ge
    · obtain ⟨hs₁_eq, _⟩ := hs₂0 (Nat.eq_zero_of_not_pos hs₂_pos)
      rw [Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h (not_le_of_gt (hs₁_eq ▸ r.isLt))]; exact Nat.zero_le _

/-- Theorem `thm:tierStrucFine` (`main.tex:123--136, 684--694`, real polynomial version). -/
theorem tierStrucFineReal {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ M_in ≥ 1, ∃ ε > 0, ε ≤ 1 / 2 ∧ ∃ c_lo > 0, ∃ C_hi > 0, ∃ δ > 0,
      ∀ {m : ℕ}, 1 ≤ m → ∀ (hmL : m ≤ L), ∀ {c : Fin (L + 1) → ℝ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
          (∀ j : Fin (L + 1), 1 ≤ j.1 → |c j| ^ (1 / (k j : ℝ)) ≤ 1) →
          γ ≤ |c ⟨m, by omega⟩| ^ (1 / (k ⟨m, by omega⟩ : ℝ)) →
          (∀ n : Fin (L + 1), m < n.1 → |c n| ^ (1 / (k n : ℝ)) ≤ δ) →
          ∀ {z : Fin (k (Fin.last L)) → ℂ},
            IsRootEnumeration (sparsePolyReal k c) z → Antitone (fun i ↦ ‖z i‖) →
            ∃ (s s₁ s₂ : ℕ) (l : Fin s → ℕ) (M_loc : ℝ), 1 ≤ M_loc ∧ M_loc ≤ M_in ∧
              IsTierRegime k z l M_loc (S * M_loc) ∧ IsTierRegime k z l M_in S ∧
              s = s₁ + s₂ ∧ 1 ≤ s ∧ s ≤ L ∧ s₁ ≤ L - m + 1 ∧ (1 ≤ s₂ → s₁ ≤ L - m) ∧
              (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r, c_lo ≤ ‖z i‖) ∧
              (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r, ‖z i‖ ≤ C_hi) ∧
              (∀ r₁ r₂ : Fin s, r₁ < r₂ → ∀ i₁ ∈ tierRootIdxSet k l r₁,
                ∀ i₂ ∈ tierRootIdxSet k l r₂, S * ‖z i₂‖ ≤ ‖z i₁‖) ∧
              (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
                (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ L - m + 1) ∧
              (1 ≤ s₂ → (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
                  (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ L - m) ∧
                (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r,
                  (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ m) ∧
                (∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = L - m)) ∧
              (∑ r : Fin s, if s₁ ≤ r.1 then tierDegree k l r else 0) ≤ k ⟨m, by omega⟩ := by
  obtain ⟨M_in, hMin, ε, hε, hε_half, c_lo, hc_lo, C_hi, hC_hi, δ, hδ, hspec⟩ :=
    tierStrucFine hL hk hk0 hS hγ0 hγ1
  exact ⟨M_in, hMin, ε, hε, hε_half, c_lo, hc_lo, C_hi, hC_hi, δ, hδ,
    fun {m} hm1 hmL {c} hc0 hcL hmax hcm hcn {z} hz hanti ↦ hspec hm1 hmL
      (Complex.ofReal_ne_zero.mpr hc0) (Complex.ofReal_ne_zero.mpr hcL)
      (fun j hj ↦ by simpa [Complex.norm_real] using hmax j hj)
      (by simpa [Complex.norm_real] using hcm)
      (fun n hn ↦ by simpa [Complex.norm_real] using hcn n hn)
      ((isRootEnumeration_sparsePolyReal_iff k c z).mp hz) hanti⟩

/-- Remark (`main.tex:742--745`): when consecutive normalized coefficient ratios
`‖c_{L-j} / c_{L-j+1}‖ ^ (1 / gapDeg k j)` are strictly decreasing by a sufficiently large factor
`M_ratio` depending only on `k`, the height estimation procedure produces `L` singleton tiers
(`s = L`, `l r = 1`) and every ball `Metric.ball (z i) (ε * ‖z i‖)` contains only `z i`. -/
theorem separated_coeff_ratios_single_root_balls {L : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk : StrictMono k) (hk0 : k 0 = 0) {S : ℝ} (hS : 1 ≤ S) :
    ∃ M_ratio ≥ 1, ∃ M_in ≥ 1, ∃ ε > 0, ∀ {c : Fin (L + 1) → ℂ}, c 0 ≠ 0 → c (Fin.last L) ≠ 0 →
      (∀ j : Fin L, c ⟨L - j.1, by omega⟩ ≠ 0) → (∀ (j : ℕ), 1 ≤ j → j + 1 ≤ L →
        M_ratio * heightStepRatio k c j (j + 1) ≤ heightStepRatio k c (j - 1) j) →
      ∀ {z : Fin (k (Fin.last L)) → ℂ}, IsRootEnumeration (sparsePoly k c) z →
        Antitone (fun i ↦ ‖z i‖) → ∃ (l : Fin L → ℕ), IsTierRegime k z l M_in S ∧
          (∀ r : Fin L, l r = 1) ∧ (∀ r₁ r₂ : Fin L, r₁ < r₂ →
            ∀ i₁ ∈ tierRootIdxSet k l r₁, ∀ i₂ ∈ tierRootIdxSet k l r₂, S * ‖z i₂‖ ≤ ‖z i₁‖) ∧
          (∀ i : Fin (k (Fin.last L)),
            (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 1) := by
  classical
  let K := k (Fin.last L)
  let sepFn : ℝ → ℝ := fun x ↦
    if hx : 1 ≤ x then Classical.choose (tierStrucGivenRegime hL hk hk0 hx) else 1
  let epsFn : ℝ → ℝ := fun x ↦ if hx : 1 ≤ x then
    Classical.choose (Classical.choose_spec (tierStrucGivenRegime hL hk hk0 hx)).2 else 1
  let G : ℝ → ℝ := fun x ↦ max (max x ((2 : ℝ) ^ K ^ 2)) (max (max (S * x)
    (max (2 * x) (sepFn x))) (heightEstUpperConst K x * heightEstLowerConst K x ^ K + 1))
  obtain ⟨hG_ge, hG_S, hG_align, _, hG_sep⟩ := growth_core_props K S sepFn
  let M_in := tierScaleSeq L K G (Fin.last L)
  let bScale : Fin L → ℝ := fun q ↦ tierScaleSeq L K G q.castSucc ^ L * tierScaleSeq L K G 0
  have hb_ge1 : ∀ q : Fin L, 1 ≤ bScale q := fun q ↦ one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_tierScaleSeq L K hG_ge q.castSucc)) (one_le_tierScaleSeq L K hG_ge 0)
  let ε := (Finset.univ : Finset (Fin L)).inf' ⟨⟨0, hL⟩, Finset.mem_univ _⟩ fun q ↦
    epsFn (bScale q)
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff ⟨⟨0, hL⟩, Finset.mem_univ _⟩).mpr fun q _ ↦ by
    have hq := hb_ge1 q; dsimp [epsFn]; rw [dite_eq_left hq]
    exact (Classical.choose_spec (Classical.choose_spec (tierStrucGivenRegime hL hk hk0 hq)).2).1
  have hMin := one_le_tierScaleSeq L K hG_ge (Fin.last L); let C₀ := heightEstUpperConst K M_in
  let C₁ := heightEstLowerConst K M_in; let M_ratio := max 2 (2 * C₀ * C₁)
  have hC₀ := one_le_heightEstUpperConst K hMin; have hC₁ := one_le_heightEstLowerConst K hMin
  refine ⟨M_ratio, le_trans (by norm_num) (le_max_left _ _), M_in, hMin, ε, hε_pos,
    fun {c} hc0 hcL hc_nz hsep_rat {z} hz hanti ↦ ?_⟩
  have hc_sub : ∀ u < L, c ⟨L - u, by omega⟩ ≠ 0 := fun u hu ↦ by
    rcases eq_or_lt_of_le (Nat.zero_le u) with rfl | _
    · simpa [Fin.last] using hcL
    · exact hc_nz ⟨u, hu⟩
  have hrat_pos : ∀ u < L, 0 < heightStepRatio k c u (u + 1) := fun u hu ↦ by
    rw [heightStepRatio_apply k c (Nat.lt_succ_self u) hu]
    have hc1 : c ⟨L - (u + 1), by omega⟩ ≠ 0 := if h : u + 1 = L then
      (Fin.ext (by dsimp; omega) : (⟨L - (u + 1), by omega⟩ : Fin (L + 1)) = 0) ▸ hc0
      else hc_nz ⟨u + 1, by omega⟩
    exact Real.rpow_pos_of_pos (norm_pos_iff.mpr (div_ne_zero hc1 (hc_sub u hu))) _
  have hrat_anti : ∀ u v : ℕ, u < v → v < L →
      2 * heightStepRatio k c v (v + 1) ≤ heightStepRatio k c u (u + 1) := by
    intro u v
    induction v with
    | zero => intro huv; omega
    | succ v' ih =>
      intro huv hvL
      have h2 := (mul_le_mul_of_nonneg_right (le_max_left 2 (2 * C₀ * C₁))
        (hrat_pos (v' + 1) hvL).le).trans (hsep_rat (v' + 1) (Nat.succ_pos _) hvL)
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp huv) with rfl | huv'
      · exact h2
      · exact (h2.trans (le_mul_of_one_le_left (hrat_pos v' (by omega)).le
          (by norm_num))).trans (ih huv' (by omega))
  have hnext : ∀ u < L, heightNextIdx k c u = u + 1 := fun u huL ↦ by
    have hgt : ∀ v : ℕ, u + 1 < v → v ≤ L →
        heightStepRatio k c u v < heightStepRatio k c u (u + 1) := fun v huv hvL ↦ by
      have hmul : ∀ q₀ : ℕ, u ≤ q₀ → q₀ ≤ v → ‖c ⟨L - q₀, by omega⟩ / c ⟨L - u, by omega⟩‖ =
          ∏ q ∈ Finset.Ico u q₀, heightStepRatio k c q (q + 1) ^
            (cumGapDeg k (q + 1) - cumGapDeg k q) := fun q₀ huq₀ ↦ by
        induction q₀, huq₀ using Nat.le_induction with
        | base => intro _; simp [hc_sub u huL]
        | succ q' hq' ih => intro hqv; rw [Finset.prod_Ico_succ_top hq',
            ← ih (Nat.le_of_succ_le hqv), heightStepRatio_pow_eq hk c (Nat.lt_succ_self q')
              (by omega), ← norm_mul]; congr 1; field_simp [hc_sub q' (by omega)]
      have hexp : ∀ q₀ : ℕ, u ≤ q₀ → (∑ q ∈ Finset.Ico u q₀,
          (cumGapDeg k (q + 1) - cumGapDeg k q)) = cumGapDeg k q₀ - cumGapDeg k u :=
        fun q₀ huq₀ ↦ by induction q₀, huq₀ using Nat.le_induction with
          | base => simp
          | succ q' hq' ih =>
            rw [Finset.sum_Ico_succ_top hq', ih]
            have := cumGapDeg_monotone hk.monotone hq'
            have := cumGapDeg_monotone hk.monotone (Nat.le_add_right q' 1); omega
      have hpow : heightStepRatio k c u v ^ (cumGapDeg k v - cumGapDeg k u) <
          heightStepRatio k c u (u + 1) ^ (cumGapDeg k v - cumGapDeg k u) := by
        have hIco : Finset.Ico u v = insert (v - 1) (Finset.Ico u (v - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [(heightStepRatio_pow_eq hk c (by omega) hvL).trans (hmul v (by omega) le_rfl), hIco,
          Finset.prod_insert (by simp), show v - 1 + 1 = v by omega]
        have hsplit : cumGapDeg k v - cumGapDeg k u =
            (cumGapDeg k v - cumGapDeg k (v - 1)) + (cumGapDeg k (v - 1) - cumGapDeg k u) := by
          have := cumGapDeg_monotone hk.monotone (by omega : u ≤ v - 1)
          have := cumGapDeg_monotone hk.monotone (by omega : v - 1 ≤ v); omega
        have hprod_le : (∏ q ∈ Finset.Ico u (v - 1), heightStepRatio k c q (q + 1) ^
              (cumGapDeg k (q + 1) - cumGapDeg k q)) ≤
            heightStepRatio k c u (u + 1) ^ (cumGapDeg k (v - 1) - cumGapDeg k u) :=
          (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (heightStepRatio_nonneg _ _ _ _) _)
            fun q hq ↦ pow_le_pow_left₀ (heightStepRatio_nonneg _ _ _ _) (by
              obtain ⟨huq, hqv⟩ := Finset.mem_Ico.mp hq
              have hqL : q < L := lt_of_lt_of_le hqv ((Nat.sub_le v 1).trans hvL)
              rcases eq_or_lt_of_le huq with rfl | hlt
              · exact le_rfl
              · linarith [hrat_anti u q hlt hqL, hrat_pos q hqL]) _).trans_eq
            (by rw [Finset.prod_pow_eq_pow_sum, hexp (v - 1) (by omega)])
        have h2 := hrat_anti u (v - 1) (by omega) (by omega); have hpos := hrat_pos (v - 1)
          (by omega); rw [show v - 1 + 1 = v by omega] at h2 hpos; rw [hsplit, pow_add]
        exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (pow_lt_pow_left₀ (by linarith)
          (heightStepRatio_nonneg _ _ _ _) (Nat.sub_pos_of_lt (cumGapDeg_strictMono hk
            (by omega : v - 1 ≤ L) hvL (by omega))).ne') hprod_le
          (pow_nonneg (heightStepRatio_nonneg _ _ _ _) _) (pow_pos (hrat_pos u huL) _)
      exact (pow_lt_pow_iff_left₀ (heightStepRatio_nonneg _ _ _ _) (heightStepRatio_nonneg _ _ _ _)
        (Nat.sub_pos_of_lt (cumGapDeg_strictMono hk (by omega : u ≤ L) hvL (by omega))).ne').mp hpow
    have h_gt : ¬ u + 1 < heightNextIdx k c u := fun hlt ↦ (lt_irrefl _ ((hgt _ hlt
      (heightNextIdx_le k c u)).trans_eq ((heightStepRatio_nextIdx_eq_sup k c huL).trans
      (le_antisymm (Finset.sup'_le _ _ fun v hv ↦ by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.mem_Ioc.mp hv).1) with rfl | h2
        · exact le_rfl
        · exact (hgt v h2 (Finset.mem_Ioc.mp hv).2).le) (Finset.le_sup' (heightStepRatio k c u)
        (Finset.mem_Ioc.mpr ⟨Nat.lt_succ_self u, huL⟩)))).symm))
    have := lt_heightNextIdx k c huL; omega
  have hraw : ∀ b ≤ L, heightIdxRaw k c b = b := fun b hb ↦ by
    induction b with | zero => exact heightIdxRaw_zero k c | succ b' ih =>
      rw [heightIdxRaw_succ, ih (Nat.le_of_succ_le hb), hnext b' (by omega)]
  obtain ⟨s, l, m_idx, hM1, hM_le, hreg, _, _, β, _, _, hβs, hβeq, hcomp⟩ :=
    heightEstProcedure_of_growth hL hk hk0 hG_ge hG_align hc0 hcL hz hanti
  let M_loc := bScale m_idx; have hreg_Min := hreg.mono_bounds hM_le hS
    ((le_mul_of_one_le_right (zero_le_one.trans hS) hM1).trans (hG_S M_loc hM1))
  have hC₀_loc := heightEstUpperConst_mono K (by linarith) hM_le
  have hC₁_loc := heightEstLowerConst_mono K (by linarith) hM_le
  have hβ_inj : s = L := by
    by_contra hne; have hs_lt : s < L := lt_of_le_of_ne hreg.s_le hne
    obtain ⟨r, hlr⟩ : ∃ r : Fin s, 2 ≤ l r := by
      by_contra hall; push Not at hall
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun (r : Fin s) _ ↦
        (by have := hall r; omega : l r ≤ 1)
      rw [hreg.sum_l, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum; omega
    have hβ_raw : ∀ t : Fin (s + 1), heightIdx k c (β t) = (β t).1 := fun t ↦ by
      rw [heightIdx_apply, hraw _ ((Nat.le_of_lt_succ (β t).isLt).trans (heightIdxLen_le k c))]
    have hdiff := tierPrefix_succ l r
    rw [← hβeq, ← hβeq, hβ_raw r.castSucc, hβ_raw r.succ] at hdiff
    let b1 : Fin (heightIdxLen k c) := ⟨(β r.castSucc).1, by
      have := hβs (Fin.castSucc_lt_succ (i := r)); have := (β r.succ).isLt; omega⟩
    let b2 : Fin (heightIdxLen k c) := ⟨(β r.castSucc).1 + 1, by have := (β r.succ).isLt; omega⟩
    have hb1 := Fin.lt_def.mp (hβs (Fin.castSucc_lt_succ (i := r)))
    have hb2 : b2.1 < (β r.succ).1 := by dsimp [b2]; omega
    have hh_upp : heightEst k c b1 ≤ C₀ * tierRefHeight k z l r := (hcomp r b1 le_rfl hb1).2.trans
      (mul_le_mul_of_nonneg_right hC₀_loc (tierRefHeight_nonneg k z l r))
    have hh_lo : (1 / C₁) * tierRefHeight k z l r ≤ heightEst k c b2 :=
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
        (zero_lt_one.trans_le (one_le_heightEstLowerConst K hM1)) hC₁_loc)
        (tierRefHeight_nonneg k z l r)).trans (hcomp r b2 (by dsimp [b2]; omega) hb2).1
    have hlen_L : ∀ b : Fin (heightIdxLen k c), b.1 + 1 ≤ L := fun b ↦ by
      have := b.isLt; have := heightIdxLen_le k c; omega
    have hb_eq : ∀ b : Fin (heightIdxLen k c), heightEst k c b = heightStepRatio k c b.1
        (b.1 + 1) := fun b ↦ by rw [heightEst_def, heightIdx_apply, heightIdx_apply,
      Fin.val_castSucc, Fin.val_succ, hraw _ (by omega), hraw _ (hlen_L b)]
    have hsep_b12 : M_ratio * heightEst k c b2 ≤ heightEst k c b1 := by
      rw [hb_eq b1, hb_eq b2]; exact hsep_rat (b1.1 + 1) (Nat.succ_pos _) (hlen_L b2)
    have h_href : 0 < tierRefHeight k z l r := by
      rw [tierRefHeight_def]; have hsum : tierPrefix l r.succ ≤ L := hreg.sum_l ▸
        tierPrefix_le_last l r.succ; rw [tierPrefix_succ] at hsum
      exact refHeight_pos hk hk0 hc0 hz (Nat.succ_pos _) (by omega)
    have h_chain : 2 * C₀ * C₁ * ((1 / C₁) * tierRefHeight k z l r) ≤ C₀ * tierRefHeight k z l r :=
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans
        ((mul_le_mul_of_nonneg_left hh_lo (by positivity)).trans (hsep_b12.trans hh_upp))
    rw [show 2 * C₀ * C₁ * ((1 / C₁) * tierRefHeight k z l r) = 2 * (C₀ * tierRefHeight k z l r) by
      have hC₁0 : C₁ ≠ 0 := (zero_lt_one.trans_le hC₁).ne'; field_simp [hC₁0]] at h_chain
    linarith [mul_pos (zero_lt_one.trans_le hC₀) h_href]
  subst s; have hl_eq : ∀ r : Fin L, l r = 1 := fun r ↦ by
    by_contra hne; have hge2 : 2 ≤ l r := by have := hreg.l_pos r; omega
    have hsum_gt : L < ∑ t : Fin L, l t := by
      rw [← Finset.add_sum_erase Finset.univ l (Finset.mem_univ r)]
      have htail : ∑ _t ∈ Finset.univ.erase r, 1 ≤ ∑ t ∈ Finset.univ.erase r, l t :=
        Finset.sum_le_sum fun t _ ↦ hreg.l_pos t
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin,
        smul_eq_mul, mul_one] at htail; omega
    rw [hreg.sum_l] at hsum_gt; omega
  have hsep_eq : sepFn (bScale m_idx) = Classical.choose (tierStrucGivenRegime hL hk hk0 hM1) :=
    by dsimp only [sepFn]; exact dite_eq_left hM1
  obtain ⟨_, _, hclust⟩ := (Classical.choose_spec (Classical.choose_spec
    (tierStrucGivenRegime hL hk hk0 hM1)).2).2 hc0 hcL hz hanti hreg (hsep_eq ▸ hG_sep M_loc hM1)
  have hε_le : ε ≤ Classical.choose (Classical.choose_spec
      (tierStrucGivenRegime hL hk hk0 hM1)).2 :=
    (Finset.inf'_le (fun q ↦ epsFn (bScale q)) (Finset.mem_univ m_idx)).trans_eq
      (by dsimp only [epsFn]; exact dite_eq_left hM1)
  refine ⟨l, hreg_Min, hl_eq, tier_sep_of_growth_S hM1 hG_S hreg, fun i ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_tierRootIdxSet hk0 hreg i; exact (Finset.card_le_card fun _ hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.trans_le (mul_le_mul_of_nonneg_right hε_le (norm_nonneg _))).trans
    ((hclust r i hr).trans (le_of_eq (hl_eq r)))

end RefinedStructureTheorem

section NonVacuityWitness

/-- Unconditional non-degenerate joint-hypothesis witness for `tierStrucFineReal` (and hence
`tierStrucFine`) with `L = 2`, `k = ![0, 2, 4]`, `m = 1`, `γ = 1 / 2`, `S = 1`, and an explicit
polynomial `sparsePolyReal k c` having all hypotheses satisfied simultaneously with `c 2 ≠ 0`. -/
theorem tierStrucFineReal_witness : let k : Fin 3 → ℕ := ![0, 2, 4]
    ∃ M_in ≥ 1, ∃ ε > 0, ε ≤ 1 / 2 ∧ ∃ c_lo > 0, ∃ C_hi > 0, ∃ δ > 0,
      ∃ (c : Fin 3 → ℝ) (z : Fin (k (Fin.last 2)) → ℂ), c 0 ≠ 0 ∧ c (Fin.last 2) ≠ 0 ∧
        (∀ j : Fin 3, 1 ≤ j.1 → |c j| ^ (1 / (k j : ℝ)) ≤ 1) ∧
        (1 / 2 : ℝ) ≤ |c ⟨1, by omega⟩| ^ (1 / (k ⟨1, by omega⟩ : ℝ)) ∧
        (∀ n : Fin 3, 1 < n.1 → |c n| ^ (1 / (k n : ℝ)) ≤ δ) ∧
        IsRootEnumeration (sparsePolyReal k c) z ∧ Antitone (fun i ↦ ‖z i‖) ∧
        ∃ (s s₁ s₂ : ℕ) (l : Fin s → ℕ) (M_loc : ℝ),
          1 ≤ M_loc ∧ M_loc ≤ M_in ∧ IsTierRegime k z l M_loc (1 * M_loc) ∧
          IsTierRegime k z l M_in 1 ∧
          s = s₁ + s₂ ∧ 1 ≤ s ∧ s ≤ 2 ∧ s₁ ≤ 2 - 1 + 1 ∧ (1 ≤ s₂ → s₁ ≤ 2 - 1) ∧
          (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r, c_lo ≤ ‖z i‖) ∧
          (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r, ‖z i‖ ≤ C_hi) ∧
          (∀ r₁ r₂ : Fin s, r₁ < r₂ → ∀ i₁ ∈ tierRootIdxSet k l r₁,
            ∀ i₂ ∈ tierRootIdxSet k l r₂, 1 * ‖z i₂‖ ≤ ‖z i₁‖) ∧
          (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
            (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 2 - 1 + 1) ∧
          (1 ≤ s₂ → (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 2 - 1) ∧
            (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 1) ∧
            (∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = 2 - 1)) ∧
          (∑ r : Fin s, if s₁ ≤ r.1 then tierDegree k l r else 0) ≤ k ⟨1, by omega⟩ := by
  intro k; have hk : StrictMono k := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [k]
  obtain ⟨M_in, hMin, ε, hε, hε_half, c_lo, hc_lo, C_hi, hC_hi, δ, hδ, hspec⟩ :=
    tierStrucFineReal (L := 2) (by decide) hk rfl (S := 1) le_rfl (γ := 1 / 2)
      (by norm_num) (by norm_num)
  let δ₀ : ℝ := min δ 1; have hδ₀_pos : 0 < δ₀ := lt_min hδ zero_lt_one
  let c : Fin 3 → ℝ := ![1, 1, δ₀ ^ 4]; have hc0 : c 0 ≠ 0 := by simp [c]
  have hc2 : c (Fin.last 2) ≠ 0 := pow_ne_zero 4 hδ₀_pos.ne'
  have hc2_rpow : |c ⟨2, by omega⟩| ^ (1 / (k ⟨2, by omega⟩ : ℝ)) = δ₀ := by
    rw [show c ⟨2, by omega⟩ = δ₀ ^ 4 from rfl, show k ⟨2, by omega⟩ = 4 from rfl,
      abs_of_nonneg (pow_nonneg hδ₀_pos.le 4), ← Real.rpow_natCast,
      ← Real.rpow_mul hδ₀_pos.le]; norm_num
  have hmax : ∀ j : Fin 3, 1 ≤ j.1 → |c j| ^ (1 / (k j : ℝ)) ≤ 1 := fun j hj ↦ by
    fin_cases j <;> [simp at hj; norm_num [c, k]; exact hc2_rpow.trans_le (min_le_right _ _)]
  have hcm : (1 / 2 : ℝ) ≤ |c ⟨1, by omega⟩| ^ (1 / (k ⟨1, by omega⟩ : ℝ)) := by norm_num [c, k]
  have hcn : ∀ n : Fin 3, 1 < n.1 → |c n| ^ (1 / (k n : ℝ)) ≤ δ := fun n hn ↦ by
    fin_cases n <;> [simp at hn; simp at hn; exact hc2_rpow.trans_le (min_le_left _ _)]
  obtain ⟨z, hz, hanti⟩ := exists_sorted_isRootEnumeration_sparsePoly (c := fun j ↦ (c j : ℂ))
    hk (Complex.ofReal_ne_zero.mpr hc2)
  have hz_real := (isRootEnumeration_sparsePolyReal_iff k c z).mpr hz
  exact ⟨M_in, hMin, ε, hε, hε_half, c_lo, hc_lo, C_hi, hC_hi, δ, hδ, c, z, hc0, hc2, hmax,
    hcm, hcn, hz_real, hanti, hspec le_rfl (by decide) hc0 hc2 hmax hcm hcn hz_real hanti⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `tierStrucFine` (complex version). -/
theorem tierStrucFine_witness : let k : Fin 3 → ℕ := ![0, 2, 4]
    ∃ M_in ≥ 1, ∃ ε > 0, ε ≤ 1 / 2 ∧ ∃ c_lo > 0, ∃ C_hi > 0, ∃ δ > 0,
      ∃ (c : Fin 3 → ℂ) (z : Fin (k (Fin.last 2)) → ℂ), c 0 ≠ 0 ∧ c (Fin.last 2) ≠ 0 ∧
        (∀ j : Fin 3, 1 ≤ j.1 → ‖c j‖ ^ (1 / (k j : ℝ)) ≤ 1) ∧
        (1 / 2 : ℝ) ≤ ‖c ⟨1, by omega⟩‖ ^ (1 / (k ⟨1, by omega⟩ : ℝ)) ∧
        (∀ n : Fin 3, 1 < n.1 → ‖c n‖ ^ (1 / (k n : ℝ)) ≤ δ) ∧
        IsRootEnumeration (sparsePoly k c) z ∧ Antitone (fun i ↦ ‖z i‖) ∧
        ∃ (s s₁ s₂ : ℕ) (l : Fin s → ℕ) (M_loc : ℝ),
          1 ≤ M_loc ∧ M_loc ≤ M_in ∧ IsTierRegime k z l M_loc (1 * M_loc) ∧
          IsTierRegime k z l M_in 1 ∧
          s = s₁ + s₂ ∧ 1 ≤ s ∧ s ≤ 2 ∧ s₁ ≤ 2 - 1 + 1 ∧ (1 ≤ s₂ → s₁ ≤ 2 - 1) ∧
          (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r, c_lo ≤ ‖z i‖) ∧
          (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r, ‖z i‖ ≤ C_hi) ∧
          (∀ r₁ r₂ : Fin s, r₁ < r₂ → ∀ i₁ ∈ tierRootIdxSet k l r₁,
            ∀ i₂ ∈ tierRootIdxSet k l r₂, 1 * ‖z i₂‖ ≤ ‖z i₁‖) ∧
          (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
            (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 2 - 1 + 1) ∧
          (1 ≤ s₂ → (∀ r : Fin s, r.1 < s₁ → ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 2 - 1) ∧
            (∀ r : Fin s, s₁ ≤ r.1 → ∀ i ∈ tierRootIdxSet k l r,
              (Finset.univ.filter fun j ↦ dist (z j) (z i) < ε * ‖z i‖).card ≤ 1) ∧
            (∃ q : Fin (s + 1), q.1 = s₁ ∧ tierPrefix l q = 2 - 1)) ∧
          (∑ r : Fin s, if s₁ ≤ r.1 then tierDegree k l r else 0) ≤ k ⟨1, by omega⟩ := by
  intro k; obtain ⟨M_in, hMin, ε, hε, hε_half, c_lo, hc_lo, C_hi, hC_hi, δ, hδ, c, z, hc0, hc2,
    hmax, hcm, hcn, hz, hanti, rest⟩ := tierStrucFineReal_witness
  exact ⟨M_in, hMin, ε, hε, hε_half, c_lo, hc_lo, C_hi, hC_hi, δ, hδ, fun j ↦ (c j : ℂ), z,
    Complex.ofReal_ne_zero.mpr hc0, Complex.ofReal_ne_zero.mpr hc2,
    fun j hj ↦ by simpa [Complex.norm_real] using hmax j hj, by rw [Complex.norm_real]; exact hcm,
    fun n hn ↦ by simpa [Complex.norm_real] using hcn n hn,
    (isRootEnumeration_sparsePolyReal_iff k c z).mp hz, hanti, rest⟩

end NonVacuityWitness

end Papers.arxiv_2204_05046
