module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorian Florescu, Ayush Bhandari, "Time
   Encoding via Unlimited Sampling: Theory, Algorithms and Hardware Validation",
   arXiv:2208.10234 (v1), https://arxiv.org/abs/2208.10234, DOI:
   https://doi.org/10.1109/TSP.2022.3210748. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10234.ModuloHysteresis
import Mathlib.Topology.Order.Monotone

/-!
# Modulo-Hysteresis Fold List, Output Range, and Backwards Compatibility (`arXiv:2208.10234v1`)

This module formalizes the finiteness of the modulo-hysteresis fold chain on Paley–Wiener inputs,
the extracted fold list `moduloFoldList`, the analog residual `moduloResidual` and output
`moduloHysteresisOut`, range containment `|moduloHysteresisOut| ≤ lam`, backwards compatibility
when `|g t| < lam`, and zero-net-sign balance (`(folds.map Prod.snd).sum = 0`) from Dorian
Florescu and Ayush Bhandari, *Time Encoding via Unlimited Sampling: Theory, Algorithms and
Hardware Validation* (`arXiv:2208.10234v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Finiteness, fold list, and modulo-hysteresis output**:
  `Papers.arxiv_2208_10234.exists_moduloFoldChain_eq_none`,
  `Papers.arxiv_2208_10234.moduloFoldCount`, `Papers.arxiv_2208_10234.moduloFoldList`,
  `Papers.arxiv_2208_10234.moduloFoldList_spec`,
  `Papers.arxiv_2208_10234.moduloResidual`, `Papers.arxiv_2208_10234.moduloHysteresisOut`.
- **Ordering, jumps, range bounds, and backwards compatibility**:
  `Papers.arxiv_2208_10234.moduloFoldList_gt_tauZero`,
  `Papers.arxiv_2208_10234.moduloFoldList_sign_mem`,
  `Papers.arxiv_2208_10234.moduloFoldList_pairwise_lt`,
  `Papers.arxiv_2208_10234.moduloFoldList_separation`,
  `Papers.arxiv_2208_10234.moduloFoldList_jump_cases`,
  `Papers.arxiv_2208_10234.moduloFoldList_deriv_sign_nonneg`,
  `Papers.arxiv_2208_10234.supNorm_ge_lam_of_moduloFoldList_ne_nil`,
  `Papers.arxiv_2208_10234.abs_moduloHysteresisOut_le_of_ge`,
  `Papers.arxiv_2208_10234.abs_moduloHysteresisOut_le`,
  `Papers.arxiv_2208_10234.exists_tauZero_forall_le_abs_lt`,
  `Papers.arxiv_2208_10234.moduloFoldList_eq_nil_of_abs_lt`,
  `Papers.arxiv_2208_10234.moduloHysteresisOut_eq_self_of_abs_lt`,
  `Papers.arxiv_2208_10234.moduloFoldList_sum_snd_eq_zero`.

## Source correspondence

In `main_new_AB_Arxiv.tex`:
- Section III-B–C (`subsect:hystmodulo`, `subsect:new_encoder`, `def:cont_modulo`, `eq:zt`,
  `lem:separation`, `eq:deltatau`, `eq:expanded_z`): finiteness of folds for `g ∈ PW_Ω`,
  amplitude containment `|M_H g(t)| ≤ λ`, and backwards compatibility for `|g(t)| < λ`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_10234

open MeasureTheory Set Filter Topology

/-! ### Section 1: Finiteness of Folds, Fold List, and Modulo-Hysteresis Output -/

private lemma exists_compact_abs_lt_of_isRealBandLimited {Ω ε : ℝ} {g : ℝ → ℝ}
    (hε : 0 < ε) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    ∃ K : Set ℝ, IsCompact K ∧ ∀ t ∉ K, |g t| < ε := by
  have hmem : g ⁻¹' Set.Ioo (-ε) ε ∈ cocompact ℝ :=
    (hg.tendsto_cocompact_of_continuous hg_cont) (Ioo_mem_nhds (neg_lt_zero.mpr hε) hε)
  obtain ⟨K, hK, hsub⟩ := Filter.mem_cocompact.mp hmem
  exact ⟨K, hK, fun t ht ↦ abs_lt.mpr (hsub ht)⟩

/-- Any continuous `Ω`-band-limited real signal `g` with `0 < Ω`, `0 < lam`, `0 < h < lam`, and
`|g τ₀| < lam` triggers at most finitely many modulo-hysteresis folds after `τ₀`. -/
theorem exists_moduloFoldChain_eq_none {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none := by
  by_contra hall
  push Not at hall
  choose p hp using fun r : ℕ ↦ Option.ne_none_iff_exists'.mp (hall r)
  have h0_eq := hp 0
  classical
  rw [moduloFoldChain_zero] at h0_eq
  split_ifs at h0_eq with hne0
  simp only [Option.some.injEq] at h0_eq
  have hg1_cases := (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0).1
  have hsup_pos : 0 < supNorm g := supNorm_pos_of_ne_zero hg_cont hg
    ⟨sInf (firstFoldSet lam g τ₀), by rcases hg1_cases with h1 | h1 <;> linarith⟩
  let d : ℝ := hStar lam h / (Ω * supNorm g)
  have hd_pos : 0 < d := div_pos (hStar_pos hh hh_lt) (mul_pos hΩ hsup_pos)
  have hstep : ∀ r : ℕ, d ≤ (p (r + 1)).1 - (p r).1 := fun r ↦
    moduloFoldChain_separation hΩ hlam hh.le hh_lt hg_cont hg hτ₀
      (by rw [hp r]) (by rw [hp (r + 1)])
  have hlin : ∀ r : ℕ, (p 0).1 + (r : ℝ) * d ≤ (p r).1 := fun r ↦ by
    induction r with
    | zero => simp
    | succ m ih => have hs := hstep m; push_cast; linarith
  have hhstar_pos : 0 < hStar lam h := hStar_pos hh hh_lt
  obtain ⟨K, hK, hK_lt⟩ :=
    exists_compact_abs_lt_of_isRealBandLimited (div_pos hhstar_pos (by norm_num : (0 : ℝ) < 3))
      hg_cont hg
  obtain ⟨M, hM⟩ := hK.bddAbove
  obtain ⟨r, hr⟩ := exists_nat_gt ((M + 1 - (p 0).1) / d)
  have hpr_gt : M < (p r).1 := by
    have hmul : M + 1 - (p 0).1 < (r : ℝ) * d := (div_lt_iff₀ hd_pos).mp hr
    linarith [hlin r]
  have habs_r : |g (p r).1| < hStar lam h / 3 := hK_lt _ fun hm ↦ absurd (hM hm) (not_le.mpr hpr_gt)
  have habs_r1 : |g (p (r + 1)).1| < hStar lam h / 3 :=
    hK_lt _ fun hm ↦ absurd (hM hm) (not_le.mpr (by linarith [hstep r]))
  have hr1_eq := hp (r + 1)
  rw [moduloFoldChain_succ, hp r] at hr1_eq
  dsimp only at hr1_eq
  split_ifs at hr1_eq with hne_r
  simp only [Option.some.injEq] at hr1_eq
  obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ (by rw [hp r])
  have hjump := (sub_sInf_nextFoldSet_cases hlam hh hh_lt hg_cont hs_r hne_r).2.2
  have hp_fst : (p (r + 1)).1 = sInf (nextFoldSet lam h g (p r).1 (p r).2) := by rw [← hr1_eq]
  rw [← hp_fst] at hjump
  have htri : |g (p (r + 1)).1 - g (p r).1| ≤ |g (p (r + 1)).1| + |g (p r).1| := abs_sub _ _
  linarith

/-- Total number of modulo-hysteresis folds after `τ₀`, defined as the first index `R` where
`moduloFoldChain lam h g τ₀ R = none` when finite (and `0` otherwise). -/
def moduloFoldCount (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) : ℕ := by
  classical
  exact if hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none then Nat.find hex else 0

/-- Definitional unfolding of `moduloFoldCount`. -/
theorem moduloFoldCount_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldCount lam h g τ₀ =
      by
        classical
        exact if hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none then Nat.find hex else 0 := by
  rfl

/-- Evaluation formula for `moduloFoldCount`. -/
@[grind =]
theorem moduloFoldCount_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldCount lam h g τ₀ =
      by
        classical
        exact if hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none then Nat.find hex else 0 := by
  rfl

/-- Finite ordered list of `(τ_r, s_r)` fold-time and sign pairs extracted from
`moduloFoldChain lam h g τ₀` up to `moduloFoldCount lam h g τ₀`. -/
def moduloFoldList (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) : List (ℝ × ℝ) :=
  (List.range (moduloFoldCount lam h g τ₀)).filterMap (moduloFoldChain lam h g τ₀)

/-- Definitional unfolding of `moduloFoldList`. -/
theorem moduloFoldList_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldList lam h g τ₀ =
      (List.range (moduloFoldCount lam h g τ₀)).filterMap (moduloFoldChain lam h g τ₀) := by
  rfl

/-- Evaluation formula for `moduloFoldList`. -/
@[grind =]
theorem moduloFoldList_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ : ℝ) :
    moduloFoldList lam h g τ₀ =
      (List.range (moduloFoldCount lam h g τ₀)).filterMap (moduloFoldChain lam h g τ₀) := by
  rfl

/-- Modulo-hysteresis piecewise-constant fold residual `ε_g(t)` associated with `g` and `τ₀`. -/
def moduloResidual (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) : ℝ :=
  foldResidual lam h (moduloFoldList lam h g τ₀) t

/-- Definitional unfolding of `moduloResidual`. -/
theorem moduloResidual_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloResidual lam h g τ₀ t = foldResidual lam h (moduloFoldList lam h g τ₀) t := by rfl

/-- Evaluation formula for `moduloResidual`. -/
@[grind =]
theorem moduloResidual_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloResidual lam h g τ₀ t = foldResidual lam h (moduloFoldList lam h g τ₀) t := by rfl

/-- Analog modulo-hysteresis output `x(t) = g(t) - ε_g(t)` (`eq:zt`, `eq:expanded_z`). -/
def moduloHysteresisOut (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) : ℝ :=
  g t - moduloResidual lam h g τ₀ t

/-- Definitional unfolding of `moduloHysteresisOut`. -/
theorem moduloHysteresisOut_def (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloHysteresisOut lam h g τ₀ t = g t - moduloResidual lam h g τ₀ t := by rfl

/-- Evaluation formula for `moduloHysteresisOut`. -/
@[grind =]
theorem moduloHysteresisOut_apply (lam h : ℝ) (g : ℝ → ℝ) (τ₀ t : ℝ) :
    moduloHysteresisOut lam h g τ₀ t = g t - moduloResidual lam h g τ₀ t := by rfl

private lemma filterMap_range_eq_of_forall_some {α : Type*} {c : ℕ → Option α} {K : ℕ}
    (hc : ∀ r < K, ∃ x : α, c r = some x) :
    ((List.range K).filterMap c).length = K ∧
      ∀ (r : ℕ) (hr : r < ((List.range K).filterMap c).length),
        c r = some (((List.range K).filterMap c)[r]) := by
  induction K with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih fun r hr ↦ hc r (Nat.lt_succ_of_lt hr)
    obtain ⟨xm, hxm⟩ := hc m (Nat.lt_succ_self m)
    have hfm : (List.range (m + 1)).filterMap c = (List.range m).filterMap c ++ [xm] := by
      rw [List.range_succ, List.filterMap_append]; simp [hxm]
    refine ⟨by rw [hfm, List.length_append, hlen]; simp, ?_⟩
    intro r hr
    have hr_lt : r < m + 1 := by rw [hfm, List.length_append, hlen] at hr; simpa using hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr_lt with hlt | rfl
    · have hlt' : r < ((List.range m).filterMap c).length := hlen.symm ▸ hlt
      simp only [hfm, List.getElem_append_left hlt']
      exact hget r hlt'
    · have hlen1 : r < (((List.range r).filterMap c) ++ [xm]).length := by
        rw [List.length_append, hlen]; simp
      have hfm_elem :
          ((List.range (r + 1)).filterMap c)[r] =
            (((List.range r).filterMap c) ++ [xm])[r]'hlen1 := by
        simp only [hfm]
      rw [hfm_elem]; simp [hlen, hxm]

/-- Extraction specification for `moduloFoldList lam h g τ₀` when `moduloFoldChain` terminates:
its length equals `moduloFoldCount`, the chain vanishes at that length, and every index matches.
-/
theorem moduloFoldList_spec {lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hex : ∃ R : ℕ, moduloFoldChain lam h g τ₀ R = none) :
    (moduloFoldList lam h g τ₀).length = moduloFoldCount lam h g τ₀ ∧
      moduloFoldChain lam h g τ₀ (moduloFoldCount lam h g τ₀) = none ∧
      ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
        moduloFoldChain lam h g τ₀ r = some ((moduloFoldList lam h g τ₀)[r]) := by
  classical
  have hcnt : moduloFoldCount lam h g τ₀ = Nat.find hex := by
    rw [moduloFoldCount_def]; split_ifs; rfl
  have hsome : ∀ r < moduloFoldCount lam h g τ₀,
      ∃ p : ℝ × ℝ, moduloFoldChain lam h g τ₀ r = some p := fun r hr ↦
    Option.ne_none_iff_exists'.mp (Nat.find_min hex (hcnt ▸ hr))
  obtain ⟨hlen, hget⟩ := filterMap_range_eq_of_forall_some hsome
  exact ⟨hlen, hcnt ▸ Nat.find_spec hex, hget⟩

/-! ### Section 2: Ordering, Jump Structure, Range Bounds, and Zero-Sum Sign Balance -/

/-- Every fold time in `moduloFoldList lam h g τ₀` strictly exceeds `τ₀`. -/
theorem moduloFoldList_gt_tauZero {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ p ∈ moduloFoldList lam h g τ₀, τ₀ < p.1 := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  exact (moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ (hget r hr)).1

/-- Every fold sign in `moduloFoldList lam h g τ₀` belongs to `{1, -1}`. -/
theorem moduloFoldList_sign_mem {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ p ∈ moduloFoldList lam h g τ₀, p.2 ∈ ({1, -1} : Set ℝ) := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  exact (moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ (hget r hr)).2

/-- Fold times in `moduloFoldList lam h g τ₀` are strictly increasing. -/
theorem moduloFoldList_pairwise_lt {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    (moduloFoldList lam h g τ₀).Pairwise fun p q ↦ p.1 < q.1 := by
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  have hstep : ∀ (r : ℕ) (hr : r + 1 < folds.length), (folds[r]).1 < (folds[r + 1]).1 := by
    intro r hr
    have hc_r := hget r (Nat.lt_of_succ_lt hr)
    have hc_r1 := hget (r + 1) hr
    classical
    rw [moduloFoldChain_succ, hc_r] at hc_r1; dsimp only at hc_r1
    split_ifs at hc_r1 with hne
    simp only [Option.some.injEq] at hc_r1
    obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_r
    have hnext_eq : (folds[r + 1]).1 = sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) := by
      rw [← hc_r1]
    rw [hnext_eq]
    exact (mem_nextFoldSet_iff.mp (sInf_nextFoldSet_mem hlam hh hh_lt hg_cont hs_r hne).1).1
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  clear hij
  induction k generalizing i with
  | zero => exact hstep i hj
  | succ m ih =>
    have hm : i + m + 1 < folds.length := by omega
    exact (ih i (by omega) hm).trans (by simpa [Nat.add_assoc] using hstep (i + m + 1) hj)

/-- **Minimum Separation between Folds on `moduloFoldList`** (`lem:separation`, `eq:deltatau`):
consecutive fold times in `moduloFoldList lam h g τ₀` are separated by at least
`hStar lam h / (Ω * supNorm g)`. -/
theorem moduloFoldList_separation {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    hStar lam h / (Ω * supNorm g) ≤
      ((moduloFoldList lam h g τ₀)[r + 1]).1 - ((moduloFoldList lam h g τ₀)[r]).1 := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  exact moduloFoldChain_separation hΩ hlam hh.le hh_lt hg_cont hg hτ₀
    (hget r (Nat.lt_of_succ_lt hr)) (hget (r + 1) hr)

/-- Exact amplitude-excursion and sign-transition dichotomy between consecutive folds in
`moduloFoldList lam h g τ₀`. -/
theorem moduloFoldList_jump_cases {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {r : ℕ} (hr : r + 1 < (moduloFoldList lam h g τ₀).length) :
    let folds := moduloFoldList lam h g τ₀
    (g (folds[r + 1]).1 - g (folds[r]).1 = -(folds[r]).2 * h ∧
        (folds[r + 1]).2 = -(folds[r]).2) ∨
      (g (folds[r + 1]).1 - g (folds[r]).1 = (folds[r]).2 * (2 * lam - h) ∧
        (folds[r + 1]).2 = (folds[r]).2) := by
  intro folds
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  have hc_r := hget r (Nat.lt_of_succ_lt hr)
  have hc_r1 := hget (r + 1) hr
  obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_r
  classical
  rw [moduloFoldChain_succ, hc_r] at hc_r1; dsimp only at hc_r1
  split_ifs at hc_r1 with hne
  simp only [Option.some.injEq] at hc_r1
  have h1 : (folds[r + 1]).1 = sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) := by
    rw [← hc_r1]
  have h2 : (folds[r + 1]).2 = realSign (g (folds[r + 1]).1 - g (folds[r]).1) := by
    conv_lhs => rw [← hc_r1]
    rw [h1]
  rw [h2, h1]
  exact (sub_sInf_nextFoldSet_cases hlam hh hh_lt hg_cont hs_r hne).1

/-- At every fold `(τ, s) ∈ moduloFoldList lam h g τ₀`, the signed derivative `s * deriv g τ` is
nonnegative (`g` crosses the active threshold in direction `s`). -/
theorem moduloFoldList_deriv_sign_nonneg {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ p ∈ moduloFoldList lam h g τ₀, 0 ≤ p.2 * deriv g p.1 := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  intro p hp
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
  set folds := moduloFoldList lam h g τ₀
  have hleft : ∃ a < (folds[r]).1,
      ∀ t ∈ Set.Ioo a (folds[r]).1, (folds[r]).2 * (g t - g (folds[r]).1) ≤ 0 := by
    rcases r with _ | m
    · have hc0 := hget 0 hr
      classical
      rw [moduloFoldChain_zero] at hc0
      split_ifs at hc0 with hne0
      simp only [Option.some.injEq] at hc0
      have hmem0 := (sInf_firstFoldSet_mem hlam hg_cont hτ₀ hne0).1
      obtain ⟨_, hs0, hg0⟩ := apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0
      have h1 : (folds[0]).1 = sInf (firstFoldSet lam g τ₀) := by rw [← hc0]
      have h2 : (folds[0]).2 = realSign (g (sInf (firstFoldSet lam g τ₀)) - g τ₀) := by rw [← hc0]
      refine ⟨τ₀, h1 ▸ (mem_firstFoldSet_iff.mp hmem0).1, fun t ht ↦ ?_⟩
      rw [h1] at ht ⊢; rw [h2]
      have hbd := abs_lt.mp
        (abs_lt_of_mem_Ico_sInf_firstFoldSet hlam hg_cont hτ₀ hne0 ⟨ht.1.le, ht.2⟩)
      rcases hs0 with hs_pos | hs_neg
      · rw [hs_pos] at hg0 ⊢; linarith
      · rw [Set.mem_singleton_iff] at hs_neg; rw [hs_neg] at hg0 ⊢; linarith
    · have hc_m := hget m (Nat.lt_of_succ_lt hr)
      have hc_m1 := hget (m + 1) hr
      obtain ⟨_, hs_m⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_m
      classical
      rw [moduloFoldChain_succ, hc_m] at hc_m1; dsimp only at hc_m1
      split_ifs at hc_m1 with hne
      simp only [Option.some.injEq] at hc_m1
      have h1 : (folds[m + 1]).1 = sInf (nextFoldSet lam h g (folds[m]).1 (folds[m]).2) := by
        rw [← hc_m1]
      have hgt := (mem_nextFoldSet_iff.mp (sInf_nextFoldSet_mem hlam hh hh_lt hg_cont hs_m hne).1).1
      have hj := moduloFoldList_jump_cases hΩ hlam hh hh_lt hg_cont hg hτ₀ hr
      refine ⟨(folds[m]).1, h1 ▸ hgt, fun t ht ↦ ?_⟩
      have hbd := abs_lt.mp
        (abs_shifted_lt_of_mem_Ico_sInf_nextFoldSet hlam hh hh_lt hg_cont hs_m hne
          ⟨ht.1.le, h1 ▸ ht.2⟩)
      have hdiff_s : (folds[m]).2 = 1 ∨ (folds[m]).2 = -1 := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hs_m
      rcases hj with ⟨hdiff, hs_next⟩ | ⟨hdiff, hs_next⟩
      · change (folds[m + 1]).2 = -(folds[m]).2 at hs_next
        change g (folds[m + 1]).1 - g (folds[m]).1 = -(folds[m]).2 * h at hdiff
        rw [hs_next]
        rcases hdiff_s with hs1 | hs1 <;>
          [simp only [List.get_eq_getElem, hs1] at hdiff hbd;
           simp only [List.get_eq_getElem, hs1] at hdiff hbd] <;>
          (rw [hs1]; linarith [hbd.1, hbd.2, hdiff])
      · change (folds[m + 1]).2 = (folds[m]).2 at hs_next
        change g (folds[m + 1]).1 - g (folds[m]).1 = (folds[m]).2 * (2 * lam - h) at hdiff
        rw [hs_next]
        rcases hdiff_s with hs1 | hs1 <;>
          [simp only [List.get_eq_getElem, hs1] at hdiff hbd;
           simp only [List.get_eq_getElem, hs1] at hdiff hbd] <;>
          (rw [hs1]; linarith [hbd.1, hbd.2, hdiff])
  obtain ⟨a, ha_lt, ha_le⟩ := hleft
  set τ := (folds[r]).1; set s := (folds[r]).2
  have hdiff_g := (hg.contDiff_of_continuous hg_cont 1).differentiable one_ne_zero
  have hhas : HasDerivAt (fun u ↦ s * g u) (s * deriv g τ) τ :=
    hdiff_g.differentiableAt.hasDerivAt.const_mul s
  let u : ℕ → ℝ := fun n ↦ τ - (τ - a) / ((n : ℝ) + 2)
  have hu_mem : ∀ n : ℕ, u n ∈ Set.Ioo a τ := fun n ↦ by
    have hpos : 0 < τ - a := sub_pos.mpr ha_lt
    have hdiv_pos : 0 < (τ - a) / ((n : ℝ) + 2) := div_pos hpos (by positivity)
    have hdiv_lt : (τ - a) / ((n : ℝ) + 2) < τ - a :=
      div_lt_self hpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp only [u]; linarith, by dsimp only [u]; linarith⟩
  have hu_tendsto : Tendsto u atTop (𝓝[{x : ℝ | x ≠ τ}] τ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun n ↦ (hu_mem n).2.ne⟩
    have hzero : Tendsto (fun n : ℕ ↦ (τ - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    simpa [u] using tendsto_const_nhds.sub hzero
  refine ge_of_tendsto' ((hasDerivAt_iff_tendsto_slope.mp hhas).comp hu_tendsto) fun n ↦ ?_
  dsimp only [Function.comp_def]; rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [ha_le (u n) (hu_mem n)]) (sub_neg.mpr (hu_mem n).2).le

/-- Whenever at least one fold occurs (`moduloFoldList lam h g τ₀ ≠ []`), `lam ≤ supNorm g`. -/
theorem supNorm_ge_lam_of_moduloFoldList_ne_nil {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hne_nil : moduloFoldList lam h g τ₀ ≠ []) :
    lam ≤ supNorm g := by
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  have hc0 := hget 0 (List.length_pos_iff.mpr hne_nil)
  classical
  rw [moduloFoldChain_zero] at hc0
  split_ifs at hc0 with hne0
  have hg1 := (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0).1
  have habs : |g (sInf (firstFoldSet lam g τ₀))| = lam := by
    rcases hg1 with h1 | h1 <;> rw [h1]
    · exact abs_of_pos hlam
    · rw [abs_neg, abs_of_pos hlam]
  exact habs ▸ abs_le_supNorm hg_cont hg _

private lemma foldResidual_eq_sum_filter {lam h : ℝ} (folds : List (ℝ × ℝ)) (t : ℝ) :
    foldResidual lam h folds t =
      2 * lambdaH lam h * ((folds.filter fun p ↦ decide (p.1 ≤ t)).map Prod.snd).sum := by
  rw [foldResidual_def]; congr 1
  induction folds with
  | nil => simp
  | cons p fs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases hp : p.1 ≤ t <;> simp [hp, ih]

private lemma foldResidual_take_eq {lam h : ℝ} {folds : List (ℝ × ℝ)} (k : ℕ) {t : ℝ}
    (hlt : ∀ (j : ℕ) (hj : j < folds.length), k ≤ j → t < (folds[j]).1)
    (hge : ∀ (j : ℕ) (hj : j < folds.length), j < k → (folds[j]).1 ≤ t) :
    foldResidual lam h folds t =
      2 * lambdaH lam h * ((folds.take k).map Prod.snd).sum := by
  rw [foldResidual_eq_sum_filter]; congr 2
  induction folds generalizing k with
  | nil => simp
  | cons p fs ih =>
    rcases k with _ | k'
    · have hp_lt : t < p.1 := hlt 0 (by simp) (Nat.zero_le 0)
      have hfs := ih 0
        (fun j hj _ ↦ hlt (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.zero_le _))
        (fun j _ hlt0 ↦ absurd hlt0 (Nat.not_lt_zero j))
      simp [not_le.mpr hp_lt]; simpa using hfs
    · have hp_le : p.1 ≤ t := hge 0 (by simp) (Nat.zero_lt_succ k')
      have htail_lt : ∀ (j : ℕ) (hj : j < fs.length), k' ≤ j → t < (fs[j]).1 := fun j hj hkj ↦
        hlt (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_le_succ hkj)
      have htail_ge : ∀ (j : ℕ) (hj : j < fs.length), j < k' → (fs[j]).1 ≤ t := fun j hj hjk ↦
        hge (j + 1) (by simpa using Nat.succ_lt_succ hj) (Nat.succ_lt_succ hjk)
      simp [hp_le, ih k' htail_lt htail_ge]

private lemma moduloFoldList_state_at_step {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ∀ (r : ℕ) (hr : r < (moduloFoldList lam h g τ₀).length),
      let folds := moduloFoldList lam h g τ₀
      let S := ((folds.take (r + 1)).map Prod.snd).sum
      g (folds[r]).1 - 2 * lambdaH lam h * S = -(folds[r]).2 * (lam - h) := by
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  intro r
  induction r with
  | zero =>
    intro hr
    have hc0 := hget 0 hr
    classical
    rw [moduloFoldChain_zero] at hc0
    split_ifs at hc0 with hne0
    simp only [Option.some.injEq] at hc0
    obtain ⟨_, _, hg0⟩ := apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0
    have hfst : (folds[0]).1 = sInf (firstFoldSet lam g τ₀) := by rw [← hc0]
    have hsnd : (folds[0]).2 = realSign (g (sInf (firstFoldSet lam g τ₀)) - g τ₀) := by rw [← hc0]
    have htake1 : folds.take 1 = [folds[0]] := by simpa using List.take_succ_eq_append_getElem hr
    dsimp only; rw [htake1, List.map_singleton, List.sum_singleton, two_mul_lambdaH, hfst, hsnd]
    conv_lhs => arg 1; rw [hg0]
    ring
  | succ m ih =>
    intro hr
    have ihm := ih (Nat.lt_of_succ_lt hr); dsimp only at ihm
    have hj := moduloFoldList_jump_cases hΩ hlam hh hh_lt hg_cont hg hτ₀ hr
    dsimp only at hj
    have htake : folds.take (m + 2) = folds.take (m + 1) ++ [folds[m + 1]] :=
      List.take_succ_eq_append_getElem hr
    dsimp only; rw [htake, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hsub := two_mul_lambdaH lam h
    rcases hj with ⟨hdiff, hs_next⟩ | ⟨hdiff, hs_next⟩
    · change (folds[m + 1]).2 = -(folds[m]).2 at hs_next
      change g (folds[m + 1]).1 - g (folds[m]).1 = -(folds[m]).2 * h at hdiff
      rw [hs_next, mul_add]
      have hlhs : 2 * lambdaH lam h * -(folds[m]).2 = -(2 * lam - h) * (folds[m]).2 := by
        rw [hsub]; ring
      linarith
    · change (folds[m + 1]).2 = (folds[m]).2 at hs_next
      change g (folds[m + 1]).1 - g (folds[m]).1 = (folds[m]).2 * (2 * lam - h) at hdiff
      rw [hs_next, mul_add]
      have hlhs : 2 * lambdaH lam h * (folds[m]).2 = (2 * lam - h) * (folds[m]).2 := by
        rw [hsub]
      linarith

/-- For every `t ≥ τ₀`, the modulo-hysteresis output satisfies
`|moduloHysteresisOut lam h g τ₀ t| ≤ lam`. -/
theorem abs_moduloHysteresisOut_le_of_ge {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    {t : ℝ} (ht : τ₀ ≤ t) :
    |moduloHysteresisOut lam h g τ₀ t| ≤ lam := by
  classical
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨hlen, hnone, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  have hpw := moduloFoldList_pairwise_lt hΩ hlam hh hh_lt hg_cont hg hτ₀
  let idxSet : Set ℕ := {j : ℕ | ∃ hj : j < folds.length, (folds[j]).1 ≤ t}
  by_cases hne_idx : idxSet.Nonempty
  · have hbdd : BddAbove idxSet := ⟨folds.length, fun _ hj ↦ hj.1.le⟩
    let r : ℕ := sSup idxSet
    obtain ⟨hr, hr_le⟩ := Nat.sSup_mem hne_idx hbdd
    have hlt_tail : ∀ (j : ℕ) (hj : j < folds.length), r + 1 ≤ j → t < (folds[j]).1 := by
      intro j hj hge; by_contra hnot; push Not at hnot
      have hle_r : j ≤ r := le_csSup hbdd ⟨hj, hnot⟩; omega
    have hge_head : ∀ (j : ℕ) (hj : j < folds.length), j < r + 1 → (folds[j]).1 ≤ t := by
      intro j hj hjk
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hjk) with rfl | hlt_r
      · exact hr_le
      · exact ((List.pairwise_iff_getElem.mp hpw) j r hj hr hlt_r).le.trans hr_le
    have hres : moduloResidual lam h g τ₀ t =
        2 * lambdaH lam h * ((folds.take (r + 1)).map Prod.snd).sum := by
      rw [moduloResidual_def]; exact foldResidual_take_eq (r + 1) hlt_tail hge_head
    have hstate := moduloFoldList_state_at_step hΩ hlam hh hh_lt hg_cont hg hτ₀ r hr
    dsimp only at hstate
    have hc_r := hget r hr
    obtain ⟨_, hs_r⟩ := moduloFoldChain_sign_mem hlam hh hh_lt hg_cont hτ₀ hc_r
    have hno_next : ∀ u ∈ Set.Ioc (folds[r]).1 t,
        u ∉ nextFoldSet lam h g (folds[r]).1 (folds[r]).2 := by
      intro u hu hfold
      have hsInf_le : sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) ≤ t :=
        ((sInf_nextFoldSet_mem hlam hh hh_lt hg_cont hs_r ⟨u, hfold⟩).2 u hfold).trans hu.2
      by_cases hlast : r + 1 < folds.length
      · have hc_r1 := hget (r + 1) hlast
        rw [moduloFoldChain_succ, hc_r] at hc_r1; dsimp only at hc_r1
        split_ifs at hc_r1 with hne_next'
        simp only [Option.some.injEq] at hc_r1
        have hr1_le : (folds[r + 1]).1 ≤ t :=
          (show (folds[r + 1]).1 = sInf (nextFoldSet lam h g (folds[r]).1 (folds[r]).2) by
            rw [← hc_r1]) ▸ hsInf_le
        exact not_lt.mpr hr1_le (hlt_tail (r + 1) hlast le_rfl)
      · have hr1_eq : r + 1 = moduloFoldCount lam h g τ₀ := by
          have h1 : folds.length = moduloFoldCount lam h g τ₀ := hlen
          omega
        have hc_end := hnone; rw [← hr1_eq] at hc_end
        rw [moduloFoldChain_succ, hc_r] at hc_end; dsimp only at hc_end
        split_ifs at hc_end with hne_next'
        exact absurd ⟨u, hfold⟩ hne_next'
    have hshift := abs_shifted_lt_of_not_mem_nextFoldSet hlam hh hh_lt hg_cont hs_r hr_le hno_next
    have hout : moduloHysteresisOut lam h g τ₀ t =
        (g t - g (folds[r]).1 + h * (folds[r]).2 - (folds[r]).2 * lam) +
          (g (folds[r]).1 - 2 * lambdaH lam h * ((folds.take (r + 1)).map Prod.snd).sum +
            (folds[r]).2 * (lam - h)) := by
      rw [moduloHysteresisOut_def, hres, two_mul_lambdaH]; ring
    have hzero :
        g (folds[r]).1 - 2 * lambdaH lam h * ((folds.take (r + 1)).map Prod.snd).sum +
            (folds[r]).2 * (lam - h) = 0 := by
      change g (moduloFoldList lam h g τ₀)[r].1 - 2 * lambdaH lam h *
          ((List.map Prod.snd ((moduloFoldList lam h g τ₀).take (r + 1))).sum) +
          (moduloFoldList lam h g τ₀)[r].2 * (lam - h) = 0
      linarith [hstate]
    rw [hout, hzero, add_zero]; exact hshift.le
  · have hlt_all : ∀ (j : ℕ) (hj : j < folds.length), 0 ≤ j → t < (folds[j]).1 := fun j hj _ ↦ by
      by_contra hnot; push Not at hnot; exact hne_idx ⟨j, hj, hnot⟩
    have hres0 : moduloResidual lam h g τ₀ t = 0 := by
      rw [moduloResidual_def, foldResidual_take_eq 0 hlt_all
        (fun j _ hlt0 ↦ absurd hlt0 (Nat.not_lt_zero j))]; simp
    have hno_first : ∀ u ∈ Set.Ioc τ₀ t, u ∉ firstFoldSet lam g τ₀ := fun u hu hfold ↦ by
      have hsInf_le : sInf (firstFoldSet lam g τ₀) ≤ t :=
        ((sInf_firstFoldSet_mem hlam hg_cont hτ₀ ⟨u, hfold⟩).2 u hfold).trans hu.2
      by_cases hpos : 0 < folds.length
      · have hc0 := hget 0 hpos
        rw [moduloFoldChain_zero] at hc0; split_ifs at hc0
        simp only [Option.some.injEq] at hc0
        have h0_le : (folds[0]).1 ≤ t :=
          (show (folds[0]).1 = sInf (firstFoldSet lam g τ₀) by rw [← hc0]) ▸ hsInf_le
        exact not_lt.mpr h0_le (hlt_all 0 hpos (Nat.zero_le 0))
      · have hcnt0 : moduloFoldCount lam h g τ₀ = 0 := by
          have h1 : folds.length = moduloFoldCount lam h g τ₀ := hlen
          omega
        have hc0 := hnone; rw [hcnt0] at hc0
        rw [moduloFoldChain_zero] at hc0; split_ifs at hc0 with hne_first
        exact absurd ⟨u, hfold⟩ hne_first
    rw [moduloHysteresisOut_def, hres0, sub_zero]
    exact (abs_lt_of_not_mem_firstFoldSet hlam hg_cont hτ₀ ht hno_first).le

/-- Global uniform bound `|moduloHysteresisOut lam h g τ₀ t| ≤ lam` for all `t : ℝ`, provided
`|g t| ≤ lam` for all `t ≤ τ₀`. -/
theorem abs_moduloHysteresisOut_le {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam)
    (hpre : ∀ t ≤ τ₀, |g t| ≤ lam) (t : ℝ) :
    |moduloHysteresisOut lam h g τ₀ t| ≤ lam := by
  by_cases ht : τ₀ ≤ t
  · exact abs_moduloHysteresisOut_le_of_ge hΩ hlam hh hh_lt hg_cont hg hτ₀ ht
  · push Not at ht
    have hgt := moduloFoldList_gt_tauZero hΩ hlam hh hh_lt hg_cont hg hτ₀
    have hres0 : moduloResidual lam h g τ₀ t = 0 := by
      rw [moduloResidual_def, foldResidual_def]
      have hsum0 : ((moduloFoldList lam h g τ₀).map fun p ↦
          p.2 * (Set.Ici p.1).indicator (fun _ ↦ (1 : ℝ)) t).sum = 0 := by
        apply List.sum_eq_zero
        rintro x hx; rw [List.mem_map] at hx; obtain ⟨p, hp, rfl⟩ := hx
        have hnot : t ∉ Set.Ici p.1 := not_le.mpr (ht.trans (hgt p hp))
        simp [Set.indicator_of_notMem hnot]
      rw [hsum0, mul_zero]
    rw [moduloHysteresisOut_def, hres0, sub_zero]; exact hpre t ht.le

/-- Any continuous `Ω`-band-limited real signal `g` satisfies `|g t| < lam` for all sufficiently
negative `t ≤ τ₀` (`τ₀ ≤ 0`). -/
theorem exists_tauZero_forall_le_abs_lt {Ω lam : ℝ} {g : ℝ → ℝ}
    (hlam : 0 < lam) (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) :
    ∃ τ₀ : ℝ, τ₀ ≤ 0 ∧ ∀ t ≤ τ₀, |g t| < lam := by
  obtain ⟨K, hK, hK_lt⟩ := exists_compact_abs_lt_of_isRealBandLimited hlam hg_cont hg
  obtain ⟨m, hm⟩ := hK.bddBelow
  refine ⟨min 0 (m - 1), min_le_left 0 (m - 1), fun t ht ↦ hK_lt t fun htK ↦ ?_⟩
  have h1 : m ≤ t := hm htK
  have h2 : t ≤ m - 1 := ht.trans (min_le_right 0 (m - 1))
  linarith

/-- Backwards compatibility: if `|g t| < lam` for all `t ≥ τ₀`, then no folds occur
(`moduloFoldList lam h g τ₀ = []`). -/
theorem moduloFoldList_eq_nil_of_abs_lt {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hsub : ∀ t ≥ τ₀, |g t| < lam) :
    moduloFoldList lam h g τ₀ = [] := by
  classical
  have hτ₀ : |g τ₀| < lam := hsub τ₀ le_rfl
  obtain ⟨_, _, hget⟩ :=
    moduloFoldList_spec (exists_moduloFoldChain_eq_none hΩ hlam hh hh_lt hg_cont hg hτ₀)
  by_contra hne
  have hc0 := hget 0 (List.length_pos_iff.mpr hne)
  rw [moduloFoldChain_zero] at hc0; split_ifs at hc0 with hne0
  have hlt := hsub (sInf (firstFoldSet lam g τ₀))
    (mem_firstFoldSet_iff.mp (sInf_firstFoldSet_mem hlam hg_cont hτ₀ hne0).1).1.le
  rcases (apply_sInf_firstFoldSet_cases hlam hg_cont hτ₀ hne0).1 with h1 | h1 <;> rw [h1] at hlt
  · rw [abs_of_pos hlam] at hlt; linarith
  · rw [abs_neg, abs_of_pos hlam] at hlt; linarith

/-- Backwards compatibility: if `|g t| < lam` for all `t ≥ τ₀`, then
`moduloHysteresisOut lam h g τ₀ = g`. -/
theorem moduloHysteresisOut_eq_self_of_abs_lt {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g)
    (hsub : ∀ t ≥ τ₀, |g t| < lam) :
    moduloHysteresisOut lam h g τ₀ = g := by
  ext t; rw [moduloHysteresisOut_def, moduloResidual_def,
    moduloFoldList_eq_nil_of_abs_lt hΩ hlam hh hh_lt hg_cont hg hsub, foldResidual_nil, sub_zero]

private lemma sum_snd_int_of_sign_mem (L : List (ℝ × ℝ))
    (hL : ∀ p ∈ L, p.2 ∈ ({1, -1} : Set ℝ)) :
    ∃ k : ℤ, (L.map Prod.snd).sum = (k : ℝ) := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons p fs ih =>
    obtain ⟨k, hk⟩ := ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq)
    have hp : p.2 = 1 ∨ p.2 = -1 := by
      simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hL p List.mem_cons_self
    rcases hp with h1 | h1
    · exact ⟨1 + k, by simp [h1, hk]⟩
    · exact ⟨-1 + k, by simp [h1, hk]⟩

private lemma le_foldr_max_of_mem {a τ₀ : ℝ} {L : List ℝ} (ha : a ∈ L) :
    a ≤ L.foldr max τ₀ := by
  induction L with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

/-- On any continuous `Ω`-band-limited signal `g` with `|g τ₀| < lam` and `0 < h < lam`, the fold
signs in `moduloFoldList lam h g τ₀` sum to `0` (`(folds.map Prod.snd).sum = 0`), because
`g t → 0` as `t → +∞` while `lam < 2 * lambdaH lam h`. -/
theorem moduloFoldList_sum_snd_eq_zero {Ω lam h : ℝ} {g : ℝ → ℝ} {τ₀ : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (hh : 0 < h) (hh_lt : h < lam)
    (hg_cont : Continuous g) (hg : IsRealBandLimited Ω g) (hτ₀ : |g τ₀| < lam) :
    ((moduloFoldList lam h g τ₀).map Prod.snd).sum = 0 := by
  set folds := moduloFoldList lam h g τ₀
  obtain ⟨k, hk⟩ := sum_snd_int_of_sign_mem folds
    (moduloFoldList_sign_mem hΩ hlam hh hh_lt hg_cont hg hτ₀)
  let M : ℝ := max τ₀ ((folds.map Prod.fst).foldr max τ₀)
  have hM : ∀ p ∈ folds, p.1 ≤ M := fun p hp ↦
    (le_foldr_max_of_mem (List.mem_map_of_mem hp)).trans (le_max_right _ _)
  let eps : ℝ := 2 * lambdaH lam h - lam
  have heps_pos : 0 < eps := by dsimp only [eps]; linarith [lam_lt_two_mul_lambdaH hh_lt]
  obtain ⟨K, hK, hK_lt⟩ :=
    exists_compact_abs_lt_of_isRealBandLimited (half_pos heps_pos) hg_cont hg
  obtain ⟨B, hB⟩ := hK.bddAbove
  let T : ℝ := max M (B + 1)
  have hTM : M ≤ T := le_max_left _ _
  have hTB : B + 1 ≤ T := le_max_right _ _
  have hgT : |g T| < eps / 2 := hK_lt T fun hm ↦ absurd (hB hm) (not_le.mpr (by linarith))
  have hout := abs_moduloHysteresisOut_le_of_ge hΩ hlam hh hh_lt hg_cont hg hτ₀
    ((le_max_left τ₀ _).trans hTM)
  have hresT : moduloResidual lam h g τ₀ T = 2 * lambdaH lam h * (folds.map Prod.snd).sum := by
    rw [moduloResidual_def, foldResidual_eq_sum_filter]
    have hfilt : (folds.filter fun p ↦ decide (p.1 ≤ T)) = folds :=
      List.filter_eq_self.mpr fun p hp ↦ decide_eq_true ((hM p hp).trans hTM)
    rw [hfilt]
  rw [moduloHysteresisOut_def, hresT, hk] at hout
  have h2lam_pos : 0 < 2 * lambdaH lam h := by linarith [lam_lt_two_mul_lambdaH hh_lt]
  have hk_abs : |(k : ℝ)| * (2 * lambdaH lam h) < 2 * lambdaH lam h := by
    have htri : |(k : ℝ) * (2 * lambdaH lam h)| ≤ |g T| + |g T - 2 * lambdaH lam h * (k : ℝ)| := by
      have heq : (k : ℝ) * (2 * lambdaH lam h) = g T - (g T - 2 * lambdaH lam h * (k : ℝ)) := by
        ring
      rw [heq]; exact abs_sub _ _
    rw [abs_mul, abs_of_pos h2lam_pos] at htri; linarith [hout, hgT]
  have hk_lt1 : |(k : ℝ)| < 1 := lt_of_mul_lt_mul_right (by linarith) h2lam_pos.le
  have hk_z : |(k : ℤ)| < (1 : ℤ) := by exact_mod_cast hk_lt1
  rw [hk, Int.abs_lt_one_iff.mp hk_z, Int.cast_zero]

end Papers.arxiv_2208_10234
