module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_07425.ExtremeHallBlocker
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extreme Hall Blockers by Sinkhorn Iteration and Marginal Sorting

Formalizes Subsection 4.2 (, `matrixscaling_rev.tex:1265-1346`,
`arXiv:2204.07425v2`) under standard Lean axioms: Lemma 4.4 (`1/(2n^2)` prefix recovery),
Lemma 4.5 (`D(N* ‖ M_0) ≤ 2 n log(n A_max / A_min)`), Theorem 4.3 (`16 n^6 log(n A_max / A_min)`
recovery of all extreme Hall blockers and maximum matching size), `biadjMatrix G` specializations,
and concrete `Fin 3 ⊕ Fin 3` non-vacuity witnesses.
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

private lemma nat_div_sub_ge_inv_sq {a b c d n : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hbn : b ≤ n) (hdn : d ≤ n) (hlt : (c : ℝ) / d < (a : ℝ) / b) :
    1 / (n : ℝ) ^ 2 ≤ (a : ℝ) / b - (c : ℝ) / d := by
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hnat : c * b < a * d := by exact_mod_cast (div_lt_div_iff₀ hdR hbR).mp hlt
  have hnum : (1 : ℝ) ≤ (a : ℝ) * d - (b : ℝ) * c := by
    have : (c : ℝ) * b + 1 ≤ (a : ℝ) * d := by exact_mod_cast (by omega : c * b + 1 ≤ a * d)
    linarith
  have hden : (b : ℝ) * d ≤ (n : ℝ) ^ 2 := by
    have : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
    have : (d : ℝ) ≤ n := Nat.cast_le.mpr hdn
    nlinarith
  rw [div_sub_div _ _ hbR.ne' hdR.ne']
  exact (one_div_le_one_div_of_le (mul_pos hbR hdR) hden).trans
    (div_le_div_of_nonneg_right hnum (mul_pos hbR hdR).le)

private lemma pos1 {α : Type*} : ∀ _ : α, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one

section MainSection
variable {U V : Type*} [Fintype U] [Fintype V] [Nonempty U]
  {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
  (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y)

include hbip hiso

/-- Lemma 4.4 (, `matrixscaling_rev.tex:1304-1314`): any `p` within
`1 / (2 n^2)` (`n = |U|`) in `L∞` of `p*` recovers every extreme row set `X_k` as a prefix of
every monotone sorting of `p`. -/
theorem extremeRowSets_eq_monotoneOrderingPrefix_of_dist_lt_graphMatrix {A : Matrix U V ℝ}
    (hA : ∀ u v, 0 ≤ A u v) (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v))
    {p : U → ℝ} (hdist : ∀ u : U, |optRowMarginal A (fun _ ↦ 1) (fun _ ↦ 1) u - p u| <
      1 / (2 * (Fintype.card U : ℝ) ^ 2))
    (k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (p ∘ σ)) : extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k =
      monotoneOrderingPrefix σ (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k).card := by
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  refine eq_monotoneOrderingPrefix_of_strict_sep (fun u hu v hv ↦ ?_) hσ
  let ku := extremeRowBlockOf hrow hcol pos1 pos1 u; let kv :=
    extremeRowBlockOf hrow hcol pos1 pos1 v
  have hku := extremeRowBlockOf_mem hrow hcol pos1 pos1 u
  have hkv := extremeRowBlockOf_mem hrow hcol pos1 pos1 v
  have hanti := strictAnti_extremeRowSet hrow hcol pos1 pos1
  have hlt_k : kv < ku := by
    have h1 : k ≤ ku.castSucc := by
      by_contra! hlt
      exact (mem_extremeRowBlock_iff.mp hku).2 (hanti.antitone (Fin.le_def.mpr (by
        have := Fin.lt_def.mp hlt; simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)) hu)
    have h2 : kv.castSucc < k := by
      by_contra! hle; exact hv (hanti.antitone hle (mem_extremeRowBlock_iff.mp hkv).1)
    exact Fin.lt_def.mpr (by
      have := Fin.le_def.mp h1; have := Fin.lt_def.mp h2; simp only [Fin.val_castSucc] at *; omega)
  have hgap := nat_div_sub_ge_inv_sq (extremeRowBlock_nonempty hrow hcol pos1 pos1 kv).card_pos
    (extremeRowBlock_nonempty hrow hcol pos1 pos1 ku).card_pos (Finset.card_le_univ _)
    (Finset.card_le_univ _) (strictAnti_card_ratio_graphMatrix hbip hiso hA hsupp hlt_k)
  rw [← optRowMarginal_graphMatrix_eq hbip hiso hA hsupp kv hkv,
    ← optRowMarginal_graphMatrix_eq hbip hiso hA hsupp ku hku] at hgap
  have hdu := abs_lt.mp (hdist u); have hdv := abs_lt.mp (hdist v)
  have : 1 / (2 * (Fintype.card U : ℝ) ^ 2) + 1 / (2 * (Fintype.card U : ℝ) ^ 2) =
      1 / (Fintype.card U : ℝ) ^ 2 := by ring
  linarith
/-- Specialization of Lemma 4.4 to `biadjMatrix G`. -/
theorem extremeRowSets_eq_monotoneOrderingPrefix_of_dist_lt {p : U → ℝ}
    (hdist : ∀ u : U, |optRowMarginal (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) u - p u| <
      1 / (2 * (Fintype.card U : ℝ) ^ 2))
    (k : Fin (extremeCount (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) + 1))
    {σ : Fin (Fintype.card U) ≃ U} (hσ : Monotone (p ∘ σ)) :
    extremeRowSet (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k = monotoneOrderingPrefix σ
      (extremeRowSet (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k).card :=
  extremeRowSets_eq_monotoneOrderingPrefix_of_dist_lt_graphMatrix hbip hiso
    (biadjMatrix_nonneg G) (fun _ _ ↦ biadjMatrix_pos_iff_adj) hdist k hσ

private lemma one_le_card_mul_max_div_min {A : Matrix U V ℝ}
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) : 0 < matrixPosMin A ∧
    matrixPosMin A ≤ matrixMax A ∧ 1 ≤ (Fintype.card U : ℝ) * matrixMax A / matrixPosMin A := by
  obtain ⟨u₀, v₀, h0⟩ := exists_pos_entry_of_supportGraph hbip hiso hsupp
  have hmin_pos := matrixPosMin_pos ⟨u₀, v₀, h0⟩
  have hmin_le : matrixPosMin A ≤ matrixMax A := by
    obtain ⟨u, v, _, heq⟩ := exists_eq_matrixPosMin ⟨u₀, v₀, h0⟩; exact heq ▸ le_matrixMax A u v
  have hn1 : (1 : ℝ) ≤ (Fintype.card U : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card U)
  refine ⟨hmin_pos, hmin_le, ?_⟩
  rw [mul_div_assoc]; exact one_le_mul_of_one_le_of_one_le hn1 ((one_le_div hmin_pos).mpr hmin_le)

/-- Lemma 4.5 (, `matrixscaling_rev.tex:1316-1327`): initial reversed
relative entropy bound `D(N* ‖ M_0) ≤ 2 n log(n A_max / A_min)` where `M_0 = R(C(A))`. -/
theorem relEntropy_sinkhornLimit_rev_zero_le (hcard : Fintype.card U = Fintype.card V)
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) :
    relEntropy (sinkhornLimit A (fun _ ↦ 1) (fun _ ↦ 1)).2
        (sinkhornPair A (fun _ ↦ 1) (fun _ ↦ 1) 0).1 ≤
      2 * (Fintype.card U : ℝ) *
        Real.log ((Fintype.card U : ℝ) * matrixMax A / matrixPosMin A) := by
  let r : U → ℝ := fun _ ↦ 1; let c : V → ℝ := fun _ ↦ 1
  let nR : ℝ := (Fintype.card U : ℝ); let M := nR * matrixMax A / matrixPosMin A
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  let N_star := (sinkhornLimit A r c).2; let M₀ := (sinkhornPair A r c 0).1
  let N₀ := (sinkhornPair A r c 0).2; let q : V → ℝ := fun v ↦ ∑ u : U, A u v
  let p₀ : U → ℝ := fun u ↦ ∑ v : V, N₀ u v
  have hN_mem := mem_colMarginSlice_iff.mp
    (sinkhornLimit_snd_mem_colMarginSlice hA hrow hcol pos1 pos1)
  have hN_cone := mem_supportCone_iff.mp hN_mem.1
  have hp₀_pos : ∀ u : U, 0 < p₀ u := sum_sinkhornPair_snd_row_pos hA hrow hcol pos1 pos1 0
  have hN₀ : ∀ u v, N₀ u v = A u v / q v := fun u v ↦ by
    rw [show N₀ = colMargScale c A from sinkhornPair_zero_snd A r c,
      colMargScale_apply_of_sum_ne_zero (hcol v).ne' u, show c v = 1 from rfl]
    change (1 / q v) * A u v = A u v / q v; ring
  have hp₀_le : ∀ u : U, p₀ u ≤ nR := fun u ↦ (Finset.sum_le_sum fun v _ ↦ by
    rw [hN₀ u v, div_le_one (hcol v)]
    exact Finset.single_le_sum (fun u' _ ↦ hA u' v) (Finset.mem_univ u)).trans_eq
    (by simp [nR, hcard])
  have hM₀ : ∀ u v, M₀ u v = A u v / (p₀ u * q v) := fun u v ↦ by
    change (sinkhornPair A r c 0).1 u v = _
    rw [sinkhornPair_fst, rowMargScale_apply_of_sum_ne_zero (hp₀_pos u).ne' v]
    change (r u / p₀ u) * N₀ u v = _; rw [show r u = 1 from rfl, hN₀ u v]; ring
  obtain ⟨hmin_pos, hmin_le, _⟩ := one_le_card_mul_max_div_min hbip hiso hsupp
  have hn_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  have hterm : ∀ u v, N_star u v * Real.log (N_star u v) - N_star u v * Real.log (M₀ u v) ≤
      N_star u v * Real.log nR + N_star u v * Real.log M := fun u v ↦ by
    rcases (hN_cone.1 u v).eq_or_lt with hzero | hpos
    · have hz : N_star u v = 0 := hzero.symm; rw [hz]; simp
    · have hN_le1 : N_star u v ≤ 1 :=
        (Finset.single_le_sum (fun u' _ ↦ hN_cone.1 u' v) (Finset.mem_univ u)).trans_eq (hN_mem.2 v)
      have hAuv : 0 < A u v := (hA u v).lt_of_ne' fun h0 ↦ hpos.ne' (hN_cone.2 u v h0)
      have hq_le : q v ≤ nR * matrixMax A :=
        (Finset.sum_le_sum fun u' _ ↦ le_matrixMax A u' v).trans_eq (by simp [nR])
      have hsplit : N_star u v * Real.log (N_star u v) - N_star u v * Real.log (M₀ u v) =
          N_star u v * Real.log (N_star u v * p₀ u) + N_star u v * Real.log (q v / A u v) := by
        rw [hM₀ u v, Real.log_div hAuv.ne' (mul_pos (hp₀_pos u) (hcol v)).ne',
          Real.log_mul (hp₀_pos u).ne' (hcol v).ne', Real.log_mul hpos.ne' (hp₀_pos u).ne',
          Real.log_div (hcol v).ne' hAuv.ne']; ring
      have h1 : N_star u v * Real.log (N_star u v * p₀ u) ≤ N_star u v * Real.log nR :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos hpos (hp₀_pos u))
          (((mul_le_mul_of_nonneg_right hN_le1 (hp₀_pos u).le).trans_eq (one_mul _)).trans
            (hp₀_le u))) hpos.le
      have h2 : N_star u v * Real.log (q v / A u v) ≤ N_star u v * Real.log M :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos (hcol v) hAuv)
          ((div_le_div_of_nonneg_right hq_le hAuv.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg hn_pos.le (hmin_pos.le.trans hmin_le))
              hmin_pos (matrixPosMin_le hAuv)))) hpos.le
      linarith
  have hsumN : ∑ u : U, ∑ v : V, N_star u v = nR := by
    rw [Finset.sum_comm (f := fun u v ↦ N_star u v)]
    simp_rw [show ∀ v, ∑ u, N_star u v = 1 from hN_mem.2]; simp [nR, hcard]
  have hlog_le : Real.log nR ≤ Real.log M := Real.log_le_log hn_pos <| by
    dsimp only [M]; rw [mul_div_assoc]
    exact le_mul_of_one_le_right hn_pos.le ((one_le_div hmin_pos).mpr hmin_le)
  rw [relEntropy_def]
  calc ∑ u : U, ∑ v : V, (N_star u v * Real.log (N_star u v) - N_star u v * Real.log (M₀ u v))
      ≤ ∑ u : U, ∑ v : V, (N_star u v * Real.log nR + N_star u v * Real.log M) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ hterm u v
    _ = nR * Real.log nR + nR * Real.log M := by
        simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsumN]
    _ ≤ _ := by dsimp only [nR, M]; linarith [mul_le_mul_of_nonneg_left hlog_le hn_pos.le]

private lemma thresh_biadjMatrix {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 *
    Real.log (Fintype.card U : ℝ) < (ℓ : ℝ)) : 16 * (Fintype.card U : ℝ) ^ 6 *
      Real.log ((Fintype.card U : ℝ) * matrixMax (biadjMatrix G) /
        matrixPosMin (biadjMatrix G)) < (ℓ : ℝ) := by
  rwa [matrixMax_biadjMatrix_eq_one hbip hiso, matrixPosMin_biadjMatrix_eq_one hbip hiso,
    mul_one, div_one]

/-- Specialization of Lemma 4.5 to `biadjMatrix G`:
`D(N* ‖ M_0) ≤ 2 n log n`. -/
theorem relEntropy_sinkhornLimit_rev_zero_le_biadjMatrix (hcard : Fintype.card U = Fintype.card V) :
    relEntropy (sinkhornLimit (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1)).2
        (sinkhornPair (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) 0).1 ≤
      2 * (Fintype.card U : ℝ) * Real.log (Fintype.card U : ℝ) := by
  have h := relEntropy_sinkhornLimit_rev_zero_le hbip hiso hcard (biadjMatrix_nonneg G)
    (fun _ _ ↦ biadjMatrix_pos_iff_adj)
  rwa [matrixMax_biadjMatrix_eq_one hbip hiso, matrixPosMin_biadjMatrix_eq_one hbip hiso,
    mul_one, div_one] at h

/-- Pointwise `L∞` proximity `|p*_u - (N_ℓ 1)_u| < 1 / (2 n^2)` once
`16 n^6 log(n A_max / A_min) < ℓ`. -/
theorem abs_optRowMarginal_sub_sinkhornRowMarginalMat_lt
    (hcard : Fintype.card U = Fintype.card V) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) (u : U) :
    |optRowMarginal A (fun _ ↦ 1) (fun _ ↦ 1) u - sinkhornRowMarginalMat A ℓ u| <
      1 / (2 * (Fintype.card U : ℝ) ^ 2) := by
  let r : U → ℝ := fun _ ↦ 1; let c : V → ℝ := fun _ ↦ 1
  let nR : ℝ := (Fintype.card U : ℝ); let M := nR * matrixMax A / matrixPosMin A
  let p_ := optRowMarginal A r c; let pℓ := sinkhornRowMarginalMat A ℓ
  have hrow := row_pos_of_supportGraph hbip hiso hA hsupp
  have hcol := col_pos_of_supportGraph hbip hiso hA hsupp
  have hn_pos : 0 < nR := Nat.cast_pos.mpr Fintype.card_pos
  have hlog_nn : 0 ≤ Real.log M :=
    Real.log_nonneg (one_le_card_mul_max_div_min hbip hiso hsupp).2.2
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := lt_of_le_of_lt (by positivity) hℓ
  have hl1 := l1_sq_marginal_le_rev hA hrow hcol pos1 pos1 (Nat.cast_pos.mp hℓR_pos)
  rw [show ∑ j : V, c j = nR from by simp [nR, c, hcard],
    show ∑ i : U, r i = nR from by simp [nR, r], div_self hn_pos.ne', one_smul] at hl1
  have hD0 := relEntropy_sinkhornLimit_rev_zero_le hbip hiso hcard hA hsupp
  have hopt_eq := sinkhornLimit_snd_rowSum_eq_optRowMarginal hA hrow hcol pos1 pos1
  have hl1_sq : (∑ i : U, |p_ i - pℓ i|) ^ 2 ≤ (4 * nR ^ 2 * Real.log M) / (ℓ : ℝ) := by
    have hsum_eq : ∑ i : U, |p_ i - pℓ i| =
        ∑ i : U, |∑ j, (sinkhornPair A (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 i j -
          ∑ j, (sinkhornLimit A (fun _ ↦ 1) (fun _ ↦ 1)).2 i j| :=
      Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [p_, pℓ]; rw [← congrFun hopt_eq i, sinkhornRowMarginalMat_apply, abs_sub_comm]
    rw [hsum_eq]
    exact hl1.trans <| (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hD0 (by positivity)) hℓR_pos.le).trans_eq
      (by dsimp only [nR, M]; ring)
  have hpt_sq : |p_ u - pℓ u| ^ 2 ≤ (∑ i : U, |p_ i - pℓ i|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
    (Finset.single_le_sum (f := fun i ↦ |p_ i - pℓ i|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ u)) 2
  have hstrict : (4 * nR ^ 2 * Real.log M) / (ℓ : ℝ) < (1 / (2 * nR ^ 2)) ^ 2 := by
    rw [div_pow, one_pow, show (2 * nR ^ 2) ^ 2 = 4 * nR ^ 4 by ring,
      div_lt_div_iff₀ hℓR_pos (by positivity)]
    linarith [show (4 * nR ^ 2 * Real.log M) * (4 * nR ^ 4) = 16 * nR ^ 6 * Real.log M by ring]
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) ((hpt_sq.trans hl1_sq).trans_lt hstrict)
/-- Specialization of `abs_optRowMarginal_sub_sinkhornRowMarginalMat_lt` to `biadjMatrix G`. -/
theorem abs_optRowMarginal_sub_sinkhornRowMarginal_lt (hcard : Fintype.card U = Fintype.card V)
    {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log (Fintype.card U : ℝ) < (ℓ : ℝ)) (u : U) :
    |optRowMarginal (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) u - sinkhornRowMarginal G ℓ u| <
      1 / (2 * (Fintype.card U : ℝ) ^ 2) :=
  by
    rw [sinkhornRowMarginal_eq_sinkhornRowMarginalMat]
    exact abs_optRowMarginal_sub_sinkhornRowMarginalMat_lt hbip hiso hcard (biadjMatrix_nonneg G)
      (fun _ _ ↦ biadjMatrix_pos_iff_adj) (thresh_biadjMatrix hbip hiso hℓ) u

/-- After `ℓ > 16 n^6 log(n A_max / A_min)` steps, monotone sorting recovers all `X_k`. -/
theorem sinkhorn_sorting_finds_all_extremeRowSets (hcard : Fintype.card U = Fintype.card V)
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginalMat A ℓ ∘ σ))
    (k : Fin (extremeCount A (fun _ ↦ 1) (fun _ ↦ 1) + 1)) :
    extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k =
      monotoneOrderingPrefix σ (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) k).card :=
  extremeRowSets_eq_monotoneOrderingPrefix_of_dist_lt_graphMatrix hbip hiso hA hsupp
    (abs_optRowMarginal_sub_sinkhornRowMarginalMat_lt hbip hiso hcard hA hsupp hℓ) k hσ
/-- Specialization of `sinkhorn_sorting_finds_all_extremeRowSets` to `biadjMatrix G`. -/
theorem sinkhorn_sorting_finds_all_extremeRowSets_biadjMatrix
    (hcard : Fintype.card U = Fintype.card V) {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 *
      Real.log (Fintype.card U : ℝ) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginal G ℓ ∘ σ))
    (k : Fin (extremeCount (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) + 1)) :
    extremeRowSet (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k = monotoneOrderingPrefix σ
      (extremeRowSet (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) k).card :=
  extremeRowSets_eq_monotoneOrderingPrefix_of_dist_lt hbip hiso
    (abs_optRowMarginal_sub_sinkhornRowMarginal_lt hbip hiso hcard hℓ) k hσ

omit [Nonempty U] in
/-- Theorem 4.3 (, `matrixscaling_rev.tex:1284-1287, 1335-1346`): for balanced
`G` without a perfect matching and `ℓ > 16 n^6 log(n A_max / A_min)`, every monotone sorting of
`sinkhornRowMarginalMat A ℓ` recovers every extreme Hall blocker as a prefix. -/
theorem sinkhorn_sorting_finds_all_extremeHallBlockers (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginalMat A ℓ ∘ σ)) : ∀ X : Finset U, IsExtremeHallBlocker G X →
      ∃ k : ℕ, k ≤ Fintype.card U ∧ monotoneOrderingPrefix σ k = X := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno; intro X hX
  obtain ⟨m, rfl⟩ := (isExtremeSubset_iff_exists_extremeRowSet hbip hiso hA hsupp X).mp
    (isExtremeHallBlocker_iff.mp hX).1
  exact ⟨(extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m).card, Finset.card_le_univ _,
    (sinkhorn_sorting_finds_all_extremeRowSets hbip hiso hcard hA hsupp hℓ hσ m).symm⟩
omit [Nonempty U] in
/-- Specialization of Theorem 4.3 to `biadjMatrix G`. -/
theorem sinkhorn_sorting_finds_all_extremeHallBlockers_biadjMatrix
    (hcard : Fintype.card U = Fintype.card V) (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching)
    {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log (Fintype.card U : ℝ) < (ℓ : ℝ))
    {σ : Fin (Fintype.card U) ≃ U} (hσ : Monotone (sinkhornRowMarginal G ℓ ∘ σ)) :
    ∀ X : Finset U, IsExtremeHallBlocker G X →
      ∃ k : ℕ, k ≤ Fintype.card U ∧ monotoneOrderingPrefix σ k = X :=
  by
    have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
    rw [sinkhornRowMarginal_eq_sinkhornRowMarginalMat] at hσ
    exact sinkhorn_sorting_finds_all_extremeHallBlockers hbip hiso hcard hno
      (biadjMatrix_nonneg G) (fun _ _ ↦ biadjMatrix_pos_iff_adj)
      (thresh_biadjMatrix hbip hiso hℓ) hσ

/-- After `ℓ > 16 n^6 log(n A_max / A_min)` steps, monotone sorting finds a max-deficiency set. -/
theorem sinkhorn_sorting_finds_maxDeficiency (hcard : Fintype.card U = Fintype.card V)
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginalMat A ℓ ∘ σ)) :
    ∃ k : ℕ, k ≤ Fintype.card U ∧ IsMaxDeficiencySet G (monotoneOrderingPrefix σ k) := by
  obtain ⟨m, hm⟩ := exists_extremeRowSet_isMaxDeficiencySet_graphMatrix hbip hiso hA hsupp
  exact ⟨(extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m).card, Finset.card_le_univ _,
    (sinkhorn_sorting_finds_all_extremeRowSets hbip hiso hcard hA hsupp hℓ hσ m) ▸ hm⟩
/-- Specialization of `sinkhorn_sorting_finds_maxDeficiency` to `biadjMatrix G`. -/
theorem sinkhorn_sorting_finds_maxDeficiency_biadjMatrix
    (hcard : Fintype.card U = Fintype.card V) {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 *
      Real.log (Fintype.card U : ℝ) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginal G ℓ ∘ σ)) :
    ∃ k : ℕ, k ≤ Fintype.card U ∧ IsMaxDeficiencySet G (monotoneOrderingPrefix σ k) :=
  by
    rw [sinkhornRowMarginal_eq_sinkhornRowMarginalMat] at hσ
    exact sinkhorn_sorting_finds_maxDeficiency hbip hiso hcard (biadjMatrix_nonneg G)
      (fun _ _ ↦ biadjMatrix_pos_iff_adj) (thresh_biadjMatrix hbip hiso hℓ) hσ

omit [Nonempty U] in
/-- For balanced `G` without a perfect matching and `ℓ > 16 n^6 log(n A_max / A_min)`, Sinkhorn &
Sorting finds a maximum-deficiency Hall blocker among its prefixes. -/
theorem sinkhorn_sorting_finds_hallBlocker (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginalMat A ℓ ∘ σ)) :
    ∃ k : ℕ, k ≤ Fintype.card U ∧ IsMaxDeficiencySet G (monotoneOrderingPrefix σ k) ∧
      IsHallBlocker G (monotoneOrderingPrefix σ k) := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  obtain ⟨k, hk, hmax⟩ := sinkhorn_sorting_finds_maxDeficiency hbip hiso hcard hA hsupp hℓ hσ
  have hnotHall := mt (hall_perfectMatching_iff hbip hcard).mpr hno
  push Not at hnotHall; obtain ⟨X', hX'⟩ := hnotHall
  exact ⟨k, hk, hmax, by
    rw [isHallBlocker_iff]; have h := isMaxDeficiencySet_iff.mp hmax X'; omega⟩
omit [Nonempty U] in
/-- Specialization of `sinkhorn_sorting_finds_hallBlocker` to `biadjMatrix G`. -/
theorem sinkhorn_sorting_finds_hallBlocker_biadjMatrix
    (hcard : Fintype.card U = Fintype.card V) (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching)
    {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log (Fintype.card U : ℝ) < (ℓ : ℝ))
    {σ : Fin (Fintype.card U) ≃ U} (hσ : Monotone (sinkhornRowMarginal G ℓ ∘ σ)) :
    ∃ k : ℕ, k ≤ Fintype.card U ∧ IsMaxDeficiencySet G (monotoneOrderingPrefix σ k) ∧
      IsHallBlocker G (monotoneOrderingPrefix σ k) :=
  by
    have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
    rw [sinkhornRowMarginal_eq_sinkhornRowMarginalMat] at hσ
    exact sinkhorn_sorting_finds_hallBlocker hbip hiso hcard hno (biadjMatrix_nonneg G)
      (fun _ _ ↦ biadjMatrix_pos_iff_adj) (thresh_biadjMatrix hbip hiso hℓ) hσ

omit [Nonempty U] in
/-- Sorted prefixes after `ℓ > 16 n^6 log(n A_max / A_min)` iterations also include the min- and
max-cardinality maximum-deficiency extreme Hall blockers. -/
theorem sinkhorn_sorting_finds_min_max_hallBlocker (hcard : Fintype.card U = Fintype.card V)
    (hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching) {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginalMat A ℓ ∘ σ)) :
    ∃ k₁ k₂ : ℕ, k₁ ≤ Fintype.card U ∧ k₂ ≤ Fintype.card U ∧
      IsExtremeHallBlocker G (monotoneOrderingPrefix σ k₁) ∧
      IsExtremeHallBlocker G (monotoneOrderingPrefix σ k₂) ∧
      IsMaxDeficiencySet G (monotoneOrderingPrefix σ k₁) ∧
      IsMaxDeficiencySet G (monotoneOrderingPrefix σ k₂) ∧
      ∀ X' : Finset U, IsMaxDeficiencySet G X' →
        (monotoneOrderingPrefix σ k₁).card ≤ X'.card ∧
          X'.card ≤ (monotoneOrderingPrefix σ k₂).card := by
  have : Nonempty U := nonempty_of_no_perfectMatching hbip hcard hno
  obtain ⟨m₁, m₂, hm₁, hm₂, hbound⟩ :=
    exists_extremeRowSet_isMaxDeficiencySet_min_max_card hbip hiso hA hsupp
  have heq₁ := sinkhorn_sorting_finds_all_extremeRowSets hbip hiso hcard hA hsupp hℓ hσ m₁
  have heq₂ := sinkhorn_sorting_finds_all_extremeRowSets hbip hiso hcard hA hsupp hℓ hσ m₂
  have hnotHall := mt (hall_perfectMatching_iff hbip hcard).mpr hno
  push Not at hnotHall; obtain ⟨X₀, hX₀⟩ := hnotHall
  have mkExt : ∀ m, IsMaxDeficiencySet G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m) →
      IsExtremeHallBlocker G (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m) := fun m hm ↦
    isExtremeHallBlocker_iff.mpr
      ⟨(isExtremeSubset_iff_exists_extremeRowSet hbip hiso hA hsupp _).mpr ⟨m, rfl⟩,
        by rw [isHallBlocker_iff]; have h := isMaxDeficiencySet_iff.mp hm X₀; omega⟩
  refine ⟨(extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m₁).card,
    (extremeRowSet A (fun _ ↦ 1) (fun _ ↦ 1) m₂).card, Finset.card_le_univ _,
    Finset.card_le_univ _, heq₁ ▸ mkExt m₁ hm₁, heq₂ ▸ mkExt m₂ hm₂, heq₁ ▸ hm₁, heq₂ ▸ hm₂,
    fun X' hX' ↦ ?_⟩
  rw [← heq₁, ← heq₂]; exact hbound X' hX'

/-- The maximum-deficiency prefix found by Sinkhorn & Sorting yields the maximum matching size. -/
theorem sinkhorn_sorting_computes_maxMatching (hcard : Fintype.card U = Fintype.card V)
    {A : Matrix U V ℝ} (hA : ∀ u v, 0 ≤ A u v)
    (hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) {ℓ : ℕ}
    (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 * Real.log ((Fintype.card U : ℝ) * matrixMax A /
      matrixPosMin A) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginalMat A ℓ ∘ σ)) :
    ∃ k : ℕ, k ≤ Fintype.card U ∧ IsMaxDeficiencySet G (monotoneOrderingPrefix σ k) ∧
      IsGreatest {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}
        (Fintype.card U - (monotoneOrderingPrefix σ k).card +
          (bipartiteBiUnion G (monotoneOrderingPrefix σ k)).card) := by
  classical
  obtain ⟨k, hk, hmax⟩ := sinkhorn_sorting_finds_maxDeficiency hbip hiso hcard hA hsupp hℓ hσ
  refine ⟨k, hk, hmax, ?_⟩
  rw [← card_sub_hallDeficiency_eq_of_isMaxDeficiencySet hmax]
  exact konig_egervary_maxMatching hbip
/-- Specialization of `sinkhorn_sorting_computes_maxMatching` to `biadjMatrix G`. -/
theorem sinkhorn_sorting_computes_maxMatching_biadjMatrix
    (hcard : Fintype.card U = Fintype.card V) {ℓ : ℕ} (hℓ : 16 * (Fintype.card U : ℝ) ^ 6 *
      Real.log (Fintype.card U : ℝ) < (ℓ : ℝ)) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (sinkhornRowMarginal G ℓ ∘ σ)) :
    ∃ k : ℕ, k ≤ Fintype.card U ∧ IsMaxDeficiencySet G (monotoneOrderingPrefix σ k) ∧
      IsGreatest {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}
        (Fintype.card U - (monotoneOrderingPrefix σ k).card +
          (bipartiteBiUnion G (monotoneOrderingPrefix σ k)).card) :=
  by
    rw [sinkhornRowMarginal_eq_sinkhornRowMarginalMat] at hσ
    exact sinkhorn_sorting_computes_maxMatching hbip hiso hcard (biadjMatrix_nonneg G)
      (fun _ _ ↦ biadjMatrix_pos_iff_adj) (thresh_biadjMatrix hbip hiso hℓ) hσ
end MainSection

/-! ### Non-vacuity witnesses on `Fin 3 ⊕ Fin 3` -/

private lemma sample_hallBlocker_witness : ∃ G : SimpleGraph (Fin 3 ⊕ Fin 3),
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (∀ x : Fin 3 ⊕ Fin 3, ∃ y, G.Adj x y) ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
    IsHallBlocker G ({0, 1} : Finset (Fin 3)) ∧ IsMaxDeficiencySet G ({0, 1} : Finset (Fin 3)) ∧
    IsExtremeHallBlocker G ({0, 1} : Finset (Fin 3)) ∧
    G.Adj (Sum.inl 0) (Sum.inr 0) ∧ G.Adj (Sum.inl 2) (Sum.inr 1) := by
  classical
  let G : SimpleGraph (Fin 3 ⊕ Fin 3) :=
    { Adj := fun x y ↦ match x, y with
        | Sum.inl u, Sum.inr v => u = 2 ∨ v = 0 | Sum.inr v, Sum.inl u => u = 2 ∨ v = 0
        | _, _ => False
      symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
      loopless := ⟨by intro x h; cases x <;> exact h⟩ }
  have hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
    { disjoint := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ ↦ Sum.inl_ne_inr (h1.trans h2.symm)
      mem_of_adj := by intro x y h; cases x <;> cases y <;> simp_all [G] }
  have hiso : ∀ x : Fin 3 ⊕ Fin 3, ∃ y, G.Adj x y := fun x ↦ by
    cases x with | inl _ => exact ⟨Sum.inr 0, Or.inr rfl⟩ | inr _ => exact ⟨Sum.inl 2, Or.inl rfl⟩
  have hbi : bipartiteBiUnion G ({0, 1} : Finset (Fin 3)) = {0} := by
    ext v; simp only [mem_bipartiteBiUnion_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨u, hu, hadj⟩ ↦ ?_, fun hv ↦ ⟨0, Or.inl rfl, Or.inr hv⟩⟩
    dsimp [G] at hadj
    rcases hu with rfl | rfl <;> rcases hadj with h | h
    · exact absurd h (by decide)
    · exact h
    · exact absurd h (by decide)
    · exact h
  have hblk : IsHallBlocker G ({0, 1} : Finset (Fin 3)) := by rw [isHallBlocker_iff, hbi]; decide
  have hno : ¬ ∃ M : G.Subgraph, M.IsPerfectMatching := by
    rw [hall_perfectMatching_iff hbip rfl]; push Not; exact ⟨{0, 1}, isHallBlocker_iff.mp hblk⟩
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have hc12 : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  have hmax : IsMaxDeficiencySet G ({0, 1} : Finset (Fin 3)) :=
      isMaxDeficiencySet_iff.mpr fun X' ↦ by
    rw [hbi, hc01, show ({0} : Finset (Fin 3)).card = 1 by decide]
    by_cases h2 : (2 : Fin 3) ∈ X'
    · have huniv : bipartiteBiUnion G X' = Finset.univ := by
        ext v; simp only [mem_bipartiteBiUnion_iff, Finset.mem_univ, iff_true]
        exact ⟨2, h2, Or.inl rfl⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      have : X'.card ≤ 3 := (Finset.card_le_univ X').trans_eq (Fintype.card_fin 3); omega
    · by_cases he : X' = ∅
      · rw [he, bipartiteBiUnion_empty]; simp
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have : 1 ≤ (bipartiteBiUnion G X').card :=
          Finset.one_le_card.mpr ⟨0, mem_bipartiteBiUnion_iff.mpr ⟨u, hu, Or.inr rfl⟩⟩
        have : X'.card ≤ 2 := (Finset.card_le_card (s := X') (t := {0, 1}) fun x hx ↦ by
          fin_cases x <;> simp_all).trans hc01.le
        omega
  have hext : IsExtremeHallBlocker G ({0, 1} : Finset (Fin 3)) := by
    rw [isExtremeHallBlocker_iff]
    refine ⟨?_, hblk⟩
    have hnon : nonadjColFinset (biadjMatrix G) ({0, 1} : Finset (Fin 3)) = {1, 2} := by
      ext v; fin_cases v <;>
        (simp only [mem_nonadjColFinset_iff, Finset.mem_insert, Finset.mem_singleton,
          biadjMatrix_eq_zero_iff, G]; decide)
    rw [isExtremeSubset_iff, hnon]
    refine (isExtremeStable_iff_exists_unique_max_parametricObj (biadjMatrix_row_pos hbip hiso)
      (biadjMatrix_col_pos hbip hiso) pos1 pos1).mpr ⟨isSupportStable_iff.mpr fun u _ v _ ↦ by
        fin_cases u <;> fin_cases v <;> simp_all [biadjMatrix_eq_zero_iff, G], 1 / 2,
        ⟨by norm_num, by norm_num⟩, fun X' Y' hXY' hne ↦ ?_⟩
    have hval : ∀ X Y : Finset (Fin 3), parametricObj (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) X Y =
        (1 / 2 : ℝ) * ((X.card : ℝ) + (Y.card : ℝ)) := fun X Y ↦ by
      simp only [parametricObj_apply, Finset.sum_const, nsmul_eq_mul, mul_one]; ring
    rw [hval, hval, hc01, hc12]
    suffices hlt : X'.card + Y'.card < 4 by
      have : (X'.card : ℝ) + (Y'.card : ℝ) < 4 := by exact_mod_cast hlt
      push_cast; linarith
    rw [isSupportStable_iff] at hXY'
    by_cases h2 : (2 : Fin 3) ∈ X'
    · have hY0 : Y' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦
        (biadjMatrix_eq_zero_iff.mp (hXY' 2 h2 v hv)) (Or.inl rfl)
      have : X'.card ≤ 3 := (Finset.card_le_univ X').trans_eq (Fintype.card_fin 3)
      rw [hY0, Finset.card_empty]; omega
    · by_cases h0 : (0 : Fin 3) ∈ Y'
      · have hX0 : X' = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦
          (biadjMatrix_eq_zero_iff.mp (hXY' u hu 0 h0)) (Or.inr rfl)
        have : Y'.card ≤ 3 := (Finset.card_le_univ Y').trans_eq (Fintype.card_fin 3)
        rw [hX0, Finset.card_empty]; omega
      · have hXsub : X' ⊆ {0, 1} := fun x hx ↦ by fin_cases x <;> simp_all
        have hYsub : Y' ⊆ {1, 2} := fun v hv ↦ by fin_cases v <;> simp_all
        have : X'.card ≤ 2 := (Finset.card_le_card hXsub).trans hc01.le
        have : Y'.card ≤ 2 := (Finset.card_le_card hYsub).trans hc12.le
        rcases hne with hneX | hneY
        · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hXsub, hneX⟩); omega
        · have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYsub, hneY⟩); omega
  exact ⟨G, hbip, hiso, hno, hblk, hmax, hext, Or.inr rfl, Or.inl rfl⟩

/-- Explicit isolated-free balanced bipartite graph on `Fin 3 ⊕ Fin 3` with no perfect matching,
witnessing joint satisfiability of all standing hypotheses and maximum deficiency on `{0, 1}`. -/
theorem nonvacuous_hallBlocker_graph : ∃ G : SimpleGraph (Fin 3 ⊕ Fin 3),
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
    (∀ x : Fin 3 ⊕ Fin 3, ∃ y, G.Adj x y) ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
    IsHallBlocker G ({0, 1} : Finset (Fin 3)) ∧ IsMaxDeficiencySet G ({0, 1} : Finset (Fin 3)) :=
  let ⟨G, hbip, hiso, hno, hblk, hmax, _⟩ := sample_hallBlocker_witness
  ⟨G, hbip, hiso, hno, hblk, hmax⟩

/-- Explicit balanced bipartite graph on `Fin 3 ⊕ Fin 3` paired with a non-constant nonnegative
weight matrix `A` (`matrixPosMin A = 1 < 3 = matrixMax A`) having support graph `G`. -/
theorem nonvacuous_hallBlocker_weightedMatrix :
    ∃ (G : SimpleGraph (Fin 3 ⊕ Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) ∧
      (∀ x : Fin 3 ⊕ Fin 3, ∃ y, G.Adj x y) ∧ (¬ ∃ M : G.Subgraph, M.IsPerfectMatching) ∧
      (∀ u v, 0 ≤ A u v) ∧ (∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v)) ∧
      matrixPosMin A = 1 ∧ matrixMax A = 3 ∧ matrixPosMin A < matrixMax A ∧
      IsExtremeHallBlocker G ({0, 1} : Finset (Fin 3)) ∧
      IsMaxDeficiencySet G ({0, 1} : Finset (Fin 3)) ∧
      ∃ ℓ : ℕ, 16 * (Fintype.card (Fin 3) : ℝ) ^ 6 *
        Real.log ((Fintype.card (Fin 3) : ℝ) * matrixMax A / matrixPosMin A) < (ℓ : ℝ) := by
  classical
  obtain ⟨G, hbip, hiso, hno, _, hmax, hext, h00, h21⟩ := sample_hallBlocker_witness
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun u v ↦
    if G.Adj (Sum.inl u) (Sum.inr v) then if u = 2 then if v = 0 then 2 else 3 else 1 else 0
  have hA : ∀ u v, 0 ≤ A u v := fun u v ↦ by dsimp only [A, of_apply]; split_ifs <;> norm_num
  have hsupp : ∀ u v, 0 < A u v ↔ G.Adj (Sum.inl u) (Sum.inr v) := fun u v ↦ by
    dsimp only [A, of_apply]; split_ifs with h1 <;> simp [h1]
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have hA00 : A 0 0 = 1 := by simp [A, h00, h02]
  have hA21 : A 2 1 = 3 := by simp [A, h21, h10]
  have hmin1 : matrixPosMin A = 1 := by
    obtain ⟨u, v, huv, heq⟩ := exists_eq_matrixPosMin ⟨0, 0, hA00 ▸ zero_lt_one⟩
    have hge : 1 ≤ A u v := by
      dsimp only [A, of_apply] at huv ⊢; split_ifs at huv ⊢ <;> linarith
    exact le_antisymm ((matrixPosMin_le (hA00 ▸ zero_lt_one)).trans_eq hA00) (heq ▸ hge)
  have hmax3 : matrixMax A = 3 := by
    obtain ⟨u, v, heq⟩ := exists_eq_matrixMax A
    have hle : A u v ≤ 3 := by dsimp only [A, of_apply]; split_ifs <;> norm_num
    exact le_antisymm (heq ▸ hle) (hA21.symm ▸ le_matrixMax A 2 1)
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt (16 * (Fintype.card (Fin 3) : ℝ) ^ 6 *
    Real.log ((Fintype.card (Fin 3) : ℝ) * matrixMax A / matrixPosMin A))
  exact ⟨G, A, hbip, hiso, hno, hA, hsupp, hmin1, hmax3, by linarith, hext, hmax, ℓ, hℓ⟩

end Papers.arxiv_2204_07425
