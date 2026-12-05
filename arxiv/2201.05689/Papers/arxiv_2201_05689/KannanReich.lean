module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Rossafi, Abdelkarim Kari, "New
   fixed point theorems for (\phi, F)-contraction on rectangular b-metric spaces",
   arXiv:2201.05689 (v1), https://arxiv.org/abs/2201.05689. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05689.TypeImContraction

import Mathlib.Tactic

/-!
# Fixed-Point Theorems for Constant-Shift, Kannan, Reich, and Linear $(\phi, F)$-Contractions

This module formalizes Corollary 3.6, Theorem 3.7, Theorem 3.8, and Corollary 3.9 of Mohamed
Rossafi and Abdelkarim Kari, *New fixed point theorems for $(\phi, F)$-contraction on rectangular
$b$-metric spaces* (`arXiv:2201.05689v1`), under standard Lean axioms:

1. **Corollary 3.6 (constant-shift type-$(\Im)$ contractions for all $s \ge 1$)**:
   `existsUnique_fixedPt_of_im_const_contraction` establishes existence and uniqueness of fixed
   points for $F(s^2 d(Tx, Ty)) + \tau \le F(M(x, y))$ ($\tau > 0$, $F \in \Im$) for all $s \ge 1$.
2. **Theorem 3.7 (Kannan-type $(\Im)$ contractions for all $s \ge 1$)**:
   `IsBRecKannanContractionWith.existsUnique_fixedPt` and
   `IsBRecKannanContraction.existsUnique_fixedPt` reduce to Theorem 3.5 for $s > 1$ and use direct
   two-point mean contraction $(b_{m-1} + b_{n-1}) / 2 \to 0$ at $s = 1$.
3. **Theorem 3.8 (Reich-type contractions for all $s \ge 1$)**:
   `IsBRecReichContractionWith.existsUnique_fixedPt` and
   `IsBRecReichContraction.existsUnique_fixedPt` hold uniformly for both $(F, \phi) \in
   \mathcal{F} \times \Phi$ and $(F, \phi) \in \Im \times \Phi$ across all $s \ge 1$.
4. **Corollary 3.9 (four-term linear $(\phi, F)$-contractions for $s > 1$)**:
   `existsUnique_fixedPt_of_linear_contraction` and the unguarded $\beta_1 > 0$ specialization
   `existsUnique_fixedPt_of_linear_contraction_of_pos`.

## Main declarations

- `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_im_const_contraction`.
- `Papers.arxiv_2201_05689.IsBRecKannanContractionWith.existsUnique_fixedPt`,
  `Papers.arxiv_2201_05689.IsBRecKannanContraction.existsUnique_fixedPt`.
- `Papers.arxiv_2201_05689.IsBRecReichContractionWith.existsUnique_fixedPt`,
  `Papers.arxiv_2201_05689.IsBRecReichContraction.existsUnique_fixedPt`.
- `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_linear_contraction`,
  `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_linear_contraction_of_pos`.

## Source correspondence

- `main.tex` (`arXiv:2201.05689v1`), Section 3:
  - Corollary 3.6 (`lines 867–873`):
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_im_const_contraction`.
  - Theorem 3.7 (`lines 875–887`):
    `Papers.arxiv_2201_05689.IsBRecKannanContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecKannanContraction.existsUnique_fixedPt`.
  - Theorem 3.8 (`lines 888–898`):
    `Papers.arxiv_2201_05689.IsBRecReichContractionWith.existsUnique_fixedPt`,
    `Papers.arxiv_2201_05689.IsBRecReichContraction.existsUnique_fixedPt`.
  - Corollary 3.9 (`lines 900–916`):
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_linear_contraction`,
    `Papers.arxiv_2201_05689.existsUnique_fixedPt_of_linear_contraction_of_pos`.

## Formalization Notes

See `README.md#formalization-notes` (Corollary 3.6, Theorem 3.7, and Theorem 3.8 hold for all
$s \ge 1$; Definition 3.1(3) and Corollary 3.9 include positivity guards on the inner argument of
$F$).
-/

@[expose] public section

namespace Papers.arxiv_2201_05689

open BMetric Filter FixedPoint Function RectangularBMetric Set
open scoped Topology

section KannanReichAndLinear

variable {X : Type*} {s : ℝ} {d : X → X → ℝ} {F φ : ℝ → ℝ} {T : X → X}

private lemma exists_fixedPt_of_isCauchySeq_one (hd : IsRectangularBMetric 1 d)
    (hc : BMetric.IsComplete d) {x₀ : X}
    (hinj : Function.Injective (fun n ↦ T^[n] x₀))
    (hb_tend : Tendsto (fun n ↦ d (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0))
    (hcauchy : BMetric.IsCauchySeq d (fun n ↦ T^[n] x₀))
    (hcontra : ∀ z : X, BMetric.ConvergesTo d (fun n ↦ T^[n] x₀) z → 0 < d z (T z) →
      Tendsto (fun n ↦ d (T^[n + 1] x₀) (T z)) atTop (nhds (d z (T z))) →
      (∀ᶠ n in atTop, 0 < d (T (T^[n] x₀)) (T z)) → False) :
    ∃ z : X, IsFixedPt T z := by
  obtain ⟨z, hz⟩ := hc _ hcauchy
  refine ⟨z, ?_⟩
  by_contra hne
  have hδ : 0 < d z (T z) := hd.pos_of_ne (Ne.symm hne)
  have hTz_tend : Tendsto (fun n ↦ d (T^[n + 1] x₀) (T z)) atTop (nhds (d z (T z))) :=
    (tendsto_dist_of_convergesTo_one hd hinj hb_tend hz (Ne.symm hne)).comp
      (tendsto_add_atTop_nat 1)
  have hpos_ev : ∀ᶠ n in atTop, 0 < d (T (T^[n] x₀)) (T z) :=
    (hTz_tend.eventually (Ioi_mem_nhds hδ)).mono fun n hn ↦ by
      simpa only [iterate_succ_apply'] using hn
  exact hcontra z hz hδ hTz_tend hpos_ev

private lemma existsUnique_fixedPt_im_const_one [Nonempty X]
    (hd : IsRectangularBMetric 1 d) (hc : BMetric.IsComplete d)
    {τ : ℝ} (hF : IsImFunction F) (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < d (T x) (T y) → F (1 ^ 2 * d (T x) (T y)) + τ ≤ F (brecImMax d T x y)) :
    ∃! z : X, IsFixedPt T z := by
  refine existsUnique_fixedPt_one_of_pos_orbit hd
    (sq_mul_dist_apply_lt_brecImMax_of_mono hd hF.strictMonoOn (isPhiControl_const hτ) hT)
    fun x₀ hb_pos hinj hb_dec ↦ ?_
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hb_step : ∀ n : ℕ, τ + F (d (x (n + 1)) (x (n + 2))) ≤ F (d (x n) (x (n + 1))) :=
    fun n ↦ by
      have hpos : 0 < d (T (x n)) (T (x (n + 1))) := by
        simpa only [x, iterate_succ_apply'] using hb_pos (n + 1)
      have hle := hT (x n) (x (n + 1)) hpos
      have hmax : brecImMax d T (x n) (x (n + 1)) = d (x n) (x (n + 1)) := by
        rw [brecImMax_succ hd T x₀ n]
        exact max_eq_left (hb_dec n).le
      have heq1 : 1 ^ 2 * d (T (x n)) (T (x (n + 1))) = d (x (n + 1)) (x (n + 2)) := by
        simp only [one_pow, one_mul, x, iterate_succ_apply']
      rw [hmax, heq1] at hle
      linarith
  have hb_tend : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
    hF.tendsto_zero_of_phi_add_le (isPhiControl_const hτ) hb_pos hb_step
  let a : ℕ → ℝ := fun n ↦ d (x n) (x (n + 2))
  let b : ℕ → ℝ := fun n ↦ d (x n) (x (n + 1))
  let μ : ℕ → ℝ := fun n ↦ max (a n) (b n)
  have ha_pos : ∀ n : ℕ, 0 < a n := fun n ↦ hd.pos_of_ne (hinj.ne (by omega))
  have ha_step : ∀ n : ℕ, F (a (n + 1)) + τ ≤ F (μ n) := fun n ↦ by
    have hpos : 0 < d (T (x n)) (T (x (n + 2))) := by
      dsimp only [x]
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 2) x₀]
      exact ha_pos (n + 1)
    have hle := hT (x n) (x (n + 2)) hpos
    have heq1 : 1 ^ 2 * d (T (x n)) (T (x (n + 2))) = a (n + 1) := by
      dsimp only [a, x]
      rw [one_pow, one_mul, ← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 2) x₀]
    have hmax : brecImMax d T (x n) (x (n + 2)) = μ n := by
      dsimp only [μ, a, b]
      rw [brecImMax_apply]
      have htx : T (x n) = x (n + 1) := (iterate_succ_apply' T n x₀).symm
      have htx2 : T (x (n + 2)) = x (n + 3) := (iterate_succ_apply' T (n + 2) x₀).symm
      rw [htx, htx2, hd.symm (x (n + 2)) (x (n + 1))]
      have h1 : d (x (n + 2)) (x (n + 3)) ≤ d (x (n + 1)) (x (n + 2)) := (hb_dec (n + 1)).le
      have h2 : d (x (n + 1)) (x (n + 2)) ≤ d (x n) (x (n + 1)) := (hb_dec n).le
      rw [max_eq_right h1, max_eq_left h2]
    rwa [heq1, hmax] at hle
  have hμ_anti : Antitone μ := antitone_nat_of_succ_le fun n ↦ by
    have hμ_pos : 0 < μ n := (ha_pos n).trans_le (le_max_left _ _)
    have ha_lt : a (n + 1) < μ n :=
      hF.lt_of_add_le hτ (by linarith [ha_step n]) (ha_pos (n + 1)) hμ_pos
    have hb_lt : b (n + 1) < μ n := (hb_dec n).trans_le (le_max_right _ _)
    exact max_le ha_lt.le hb_lt.le
  have hμ_lim : Tendsto μ atTop (nhds (⨅ n, μ n)) :=
    tendsto_atTop_ciInf hμ_anti
      ⟨0, forall_mem_range.mpr fun n ↦ (ha_pos n).le.trans (le_max_left _ _)⟩
  have ha_tend : Tendsto a atTop (nhds 0) := by
    have hμ_zero : ⨅ n, μ n = 0 := by
      rcases eq_or_lt_of_le (le_ciInf fun n ↦ (ha_pos n).le.trans (le_max_left _ _)) with h0 | hL
      · exact h0.symm
      · exfalso
        have hb_lt : ∀ᶠ n in atTop, b n < ⨅ k, μ k := hb_tend.eventually (gt_mem_nhds hL)
        have hμ_eq_a : ∀ᶠ n in atTop, μ n = a n := by
          filter_upwards [hb_lt] with n hbn
          have hle : ⨅ k, μ k ≤ μ n := ciInf_le ⟨0, forall_mem_range.mpr
            fun k ↦ (ha_pos k).le.trans (le_max_left _ _)⟩ n
          rcases max_choice (a n) (b n) with hmax | hmax
          · exact hmax
          · linarith
        have ha_lim : Tendsto a atTop (nhds (⨅ k, μ k)) := hμ_lim.congr' hμ_eq_a
        have ha1_lim : Tendsto (fun n ↦ a (n + 1)) atTop (nhds (⨅ k, μ k)) :=
          ha_lim.comp (tendsto_add_atTop_nat 1)
        have hcont := hF.continuousAt hL
        have hlhs : Tendsto (fun n ↦ F (a (n + 1)) + τ) atTop (nhds (F (⨅ k, μ k) + τ)) :=
          (hcont.tendsto.comp ha1_lim).add_const τ
        have hrhs : Tendsto (fun n ↦ F (μ n)) atTop (nhds (F (⨅ k, μ k))) :=
          hcont.tendsto.comp hμ_lim
        linarith [le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall ha_step)]
    rw [hμ_zero] at hμ_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hμ_lim
      (fun n ↦ (ha_pos n).le) (fun n ↦ le_max_left _ _)
  have hcauchy : BMetric.IsCauchySeq d x := by
    by_contra hnc
    rcases hd.exists_tendsto_nonCauchy_subseq hinj hb_tend ha_tend hnc with
      ⟨ε, hε, A, B, _, D, m, n, hidx, hA, hB, _, hD,
        ⟨hA1, hA2⟩, ⟨hB1, hB2⟩, _, ⟨hD1, hD2⟩⟩
    have hA_eq : A = ε := by linarith
    have hB_eq : B = ε := by linarith
    have hD_eq : D = ε := by linarith
    rw [hA_eq] at hA; rw [hB_eq] at hB; rw [hD_eq] at hD
    have hm_top : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hidx k).1) tendsto_id
    have hn_top : Tendsto n atTop atTop :=
      tendsto_atTop_mono
        (fun k ↦ (Nat.le_succ k).trans ((hidx k).1.trans (by have := (hidx k).2; omega)))
        tendsto_id
    have hbm : Tendsto (fun k ↦ d (x (m k)) (T (x (m k)))) atTop (nhds 0) :=
      (hb_tend.comp hm_top).congr fun k ↦ by
        simp only [Function.comp_apply, x, iterate_succ_apply']
    have hbn : Tendsto (fun k ↦ d (x (n k)) (T (x (n k)))) atTop (nhds 0) :=
      (hb_tend.comp hn_top).congr fun k ↦ by
        simp only [Function.comp_apply, x, iterate_succ_apply']
    have hB' : Tendsto (fun k ↦ d (x (n k)) (T (x (m k)))) atTop (nhds ε) :=
      hB.congr fun k ↦ by simp only [x, iterate_succ_apply']
    have hM_tend : Tendsto (fun k ↦ brecImMax d T (x (m k)) (x (n k))) atTop (nhds ε) := by
      have h1 : Tendsto (fun k ↦ max (d (x (n k)) (T (x (n k)))) (d (x (n k)) (T (x (m k)))))
          atTop (nhds (max 0 ε)) := hbn.max hB'
      rw [max_eq_right hε.le] at h1
      have h2 : Tendsto (fun k ↦ max (d (x (m k)) (T (x (m k))))
          (max (d (x (n k)) (T (x (n k)))) (d (x (n k)) (T (x (m k))))))
          atTop (nhds (max 0 ε)) := hbm.max h1
      rw [max_eq_right hε.le] at h2
      simpa only [brecImMax_apply, max_self] using hA.max h2
    have hD_pos : ∀ᶠ k in atTop, 0 < d (x (m k + 1)) (x (n k + 1)) :=
      hD.eventually (Ioi_mem_nhds hε)
    have hineq : ∀ᶠ k in atTop, F (d (x (m k + 1)) (x (n k + 1))) + τ ≤
        F (brecImMax d T (x (m k)) (x (n k))) := by
      filter_upwards [hD_pos] with k hk
      have hk' : 0 < d (T (x (m k))) (T (x (n k))) := by
        simpa only [x, iterate_succ_apply'] using hk
      simpa only [one_pow, one_mul, x, iterate_succ_apply'] using hT (x (m k)) (x (n k)) hk'
    have hcont := hF.continuousAt hε
    linarith [le_of_tendsto_of_tendsto ((hcont.tendsto.comp hD).add_const τ)
      (hcont.tendsto.comp hM_tend) hineq]
  refine exists_fixedPt_of_isCauchySeq_one hd hc hinj hb_tend hcauchy
    fun z hz hδ hTz_tend hpos_ev ↦ ?_
  have hM_tend : Tendsto (fun n ↦ brecImMax d T (x n) z) atTop (nhds (d z (T z))) := by
    have hcross : Tendsto (fun n ↦ d z (T (x n))) atTop (nhds 0) :=
      (hz.shift 1).congr fun n ↦ by simp only [x, iterate_succ_apply', hd.symm]
    have hstep' : Tendsto (fun n ↦ d (x n) (T (x n))) atTop (nhds 0) :=
      hb_tend.congr fun n ↦ by simp only [x, iterate_succ_apply']
    have h1 : Tendsto (fun n ↦ max (d z (T z)) (d z (T (x n))))
        atTop (nhds (max (d z (T z)) 0)) := tendsto_const_nhds.max hcross
    rw [max_eq_left hδ.le] at h1
    have h2 : Tendsto (fun n ↦ max (d (x n) (T (x n))) (max (d z (T z)) (d z (T (x n)))))
        atTop (nhds (max 0 (d z (T z)))) := hstep'.max h1
    rw [max_eq_right hδ.le] at h2
    have h3 : Tendsto (fun n ↦ max (d (x n) z)
        (max (d (x n) (T (x n))) (max (d z (T z)) (d z (T (x n))))))
        atTop (nhds (max 0 (d z (T z)))) := hz.max h2
    rwa [max_eq_right hδ.le] at h3
  have hineq : ∀ᶠ n in atTop, F (d (x (n + 1)) (T z)) + τ ≤ F (brecImMax d T (x n) z) :=
    hpos_ev.mono fun n hn ↦ by simpa only [one_pow, one_mul, x, iterate_succ_apply'] using hT _ _ hn
  have hcont := hF.continuousAt hδ
  linarith [le_of_tendsto_of_tendsto ((hcont.tendsto.comp hTz_tend).add_const τ)
    (hcont.tendsto.comp hM_tend) hineq]

/-- Constant-shift type-$(\Im)$ contraction fixed-point theorem: on a nonempty complete
$b$-rectangular metric space $(X, d)$ with parameter $s \ge 1$, if there exist $F \in \Im$ and
$\tau > 0$ such that $d(Tx, Ty) > 0 \implies F(s^2 d(Tx, Ty)) + \tau \le F(M(x, y))$ where
$M(x, y) = \max\{d(x, y), d(x, Tx), d(y, Ty), d(Tx, y)\}$, then $T$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_im_const_contraction [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    {τ : ℝ} (hF : IsImFunction F) (hτ : 0 < τ)
    (hT : ∀ x y : X, 0 < d (T x) (T y) →
      F (s ^ 2 * d (T x) (T y)) + τ ≤
        F (max (d x y) (max (d x (T x)) (max (d y (T y)) (d (T x) y))))) :
    ∃! z : X, IsFixedPt T z := by
  have hT' : ∀ x y : X, 0 < d (T x) (T y) →
      F (s ^ 2 * d (T x) (T y)) + τ ≤ F (brecImMax d T x y) := by
    intro x y hpos
    have hle := hT x y hpos
    rwa [hd.symm (T x) y] at hle
  rcases eq_or_lt_of_le hd.one_le with hs_one | hs_gt
  · subst hs_one
    exact existsUnique_fixedPt_im_const_one hd hc hF hτ hT'
  · exact IsBRecImContractionWith.existsUnique_fixedPt (F := F) (φ := fun _ ↦ τ) hd hs_gt hc
      ⟨⟨hF, isPhiControl_const hτ⟩, hT'⟩

private lemma tendsto_zero_of_succ_le_third_add {a e : ℕ → ℝ}
    (ha_nn : ∀ n, 0 ≤ a n) (he : Tendsto e atTop (nhds 0))
    (hstep : ∀ n, a (n + 1) ≤ a n / 3 + e n) : Tendsto a atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he (ε / 3) (by positivity)
  have he_lt : ∀ k : ℕ, e (N + k) ≤ ε / 3 := fun k ↦ by
    have h := hN (N + k) (Nat.le_add_right N k)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans h.le
  have hiter : ∀ k : ℕ, a (N + k) ≤ (1 / 3 : ℝ) ^ k * a N + ε / 2 := fun k ↦ by
    induction k with
    | zero => simp; linarith
    | succ m ih =>
      have hm := hstep (N + m)
      have hem := he_lt m
      rw [show N + (m + 1) = N + m + 1 by omega]
      calc
        a (N + m + 1) ≤ a (N + m) / 3 + e (N + m) := hm
        _ ≤ ((1 / 3 : ℝ) ^ m * a N + ε / 2) / 3 + ε / 3 := by linarith
        _ = (1 / 3 : ℝ) ^ (m + 1) * a N + ε / 2 := by rw [pow_succ']; ring
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 3 : ℝ) ^ k * a N) atTop (nhds 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (a N)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hgeom (ε / 2) (half_pos hε)
  refine ⟨N + K, fun n hn ↦ ?_⟩
  have hk_ge : K ≤ n - N := by omega
  have hpow_lt : (1 / 3 : ℝ) ^ (n - N) * a N < ε / 2 := by
    have h := hK (n - N) hk_ge
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (ha_nn N))] at h
  have han : a n ≤ (1 / 3 : ℝ) ^ (n - N) * a N + ε / 2 := by
    simpa [Nat.add_sub_of_le (le_trans (Nat.le_add_right N K) hn)] using hiter (n - N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nn n)]
  linarith

private lemma existsUnique_fixedPt_kannan_one [Nonempty X]
    (hd : IsRectangularBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsBRecKannanContractionWith 1 d F φ T) : ∃! z : X, IsFixedPt T z := by
  have hIm := IsBRecImContractionWith.of_isBRecKannanContractionWith hd hT
  have hmean_lt : ∀ x y : X, 0 < d (T x) (T y) →
      d (T x) (T y) < (d x (T x) + d y (T y)) / 2 := fun x y hpos ↦ by
    have hxy : x ≠ y := by rintro rfl; rw [hd.self] at hpos; exact lt_irrefl _ hpos
    have hle := hT.apply_add_phi_le hpos
    rw [one_pow, one_mul] at hle
    exact hT.isPiriKumamFunction.lt_of_add_le (hT.isPhiControl.pos (hd.pos_of_ne hxy))
      (by linarith) hpos (hT.mean_pos_of_apply_pos hpos)
  refine existsUnique_fixedPt_one_of_pos_orbit hd
    (sq_mul_dist_apply_lt_brecImMax_of_mono hd hIm.isPiriKumamFunction.strictMonoOn
      hIm.isPhiControl hIm.2) fun x₀ hb_pos hinj hb_dec ↦ ?_
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hb_step : ∀ n : ℕ, φ (d (x n) (x (n + 1))) + F (d (x (n + 1)) (x (n + 2))) ≤
      F (d (x n) (x (n + 1))) := fun n ↦ by
    have hpos : 0 < d (T (x n)) (T (x (n + 1))) := by
      simpa only [x, iterate_succ_apply'] using hb_pos (n + 1)
    have hle := hIm.apply_add_phi_le hpos
    rw [one_pow, one_mul, brecImMax_succ hd T x₀ n, max_eq_left (hb_dec n).le] at hle
    simpa only [x, iterate_succ_apply', add_comm] using hle
  have hb_tend : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
    hT.isPiriKumamFunction.tendsto_zero_of_phi_add_le hT.isPhiControl hb_pos hb_step
  have hcauchy : BMetric.IsCauchySeq d x := by
    rw [BMetric.isCauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hb_tend ε hε
    have hb_lt : ∀ k ≥ M, d (x k) (x (k + 1)) < ε := fun k hk ↦ by
      have h := hM k hk
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hb_pos k)] at h
    refine ⟨M + 1, fun m hm n hn ↦ ?_⟩
    rcases eq_or_lt_of_le (hd.nonneg (x m) (x n)) with h0 | hpos
    · linarith
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
      have hm_eq : x (m' + 1) = T (x m') := iterate_succ_apply' T m' x₀
      have hn_eq : x (n' + 1) = T (x n') := iterate_succ_apply' T n' x₀
      have hpos' : 0 < d (T (x m')) (T (x n')) := by rwa [← hm_eq, ← hn_eq]
      have hlt := hmean_lt (x m') (x n') hpos'
      rw [← hm_eq, ← hn_eq] at hlt
      have hm_b : d (x m') (x (m' + 1)) < ε := hb_lt m' (by omega)
      have hn_b : d (x n') (x (n' + 1)) < ε := hb_lt n' (by omega)
      linarith
  refine exists_fixedPt_of_isCauchySeq_one hd hc hinj hb_tend hcauchy
    fun z _ _ hTz_tend hpos_ev ↦ ?_
  have hineq : ∀ᶠ n in atTop, d (x (n + 1)) (T z) ≤ (d (x n) (x (n + 1)) + d z (T z)) / 2 :=
    hpos_ev.mono fun n hn ↦ by simpa only [x, iterate_succ_apply'] using (hmean_lt _ _ hn).le
  have hrhs : Tendsto (fun n ↦ (d (x n) (x (n + 1)) + d z (T z)) / 2)
      atTop (nhds ((0 + d z (T z)) / 2)) :=
    (hb_tend.add tendsto_const_nhds).div_const 2
  linarith [le_of_tendsto_of_tendsto hTz_tend hrhs hineq]

/-- Every $(\phi, F)$-Kannan-type $(\Im)$ contraction (witnessed explicitly by $(F, \phi)$) on a
nonempty complete $b$-rectangular metric space $(X, d)$ with parameter $s \ge 1$ admits a unique
fixed point. -/
theorem IsBRecKannanContractionWith.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecKannanContractionWith s d F φ T) : ∃! z : X, IsFixedPt T z := by
  rcases eq_or_lt_of_le hd.one_le with hs_one | hs_gt
  · subst hs_one
    exact existsUnique_fixedPt_kannan_one hd hc hT
  · exact (IsBRecImContractionWith.of_isBRecKannanContractionWith hd hT).existsUnique_fixedPt
      hd hs_gt hc

/-- Existential form: every $(\phi, F)$-Kannan-type $(\Im)$ contraction on a nonempty complete
$b$-rectangular metric space $(X, d)$ with parameter $s \ge 1$ admits a unique fixed point. -/
theorem IsBRecKannanContraction.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecKannanContraction s d T) : ∃! z : X, IsFixedPt T z :=
  let ⟨_, _, h⟩ := hT
  h.existsUnique_fixedPt hd hc

private lemma reich_apply_add_phi_le_brecImMax (hd : IsRectangularBMetric s d)
    (hT : IsBRecReichContractionWith s d F φ T) {x y : X} (hpos : 0 < d (T x) (T y)) :
    F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤ F (brecImMax d T x y) := by
  have hxy : x ≠ y := by rintro rfl; rw [hd.self] at hpos; exact lt_irrefl _ hpos
  have hmean_pos : 0 < (d x y + d x (T x) + d y (T y)) / 3 := by
    linarith [hd.pos_of_ne hxy, hd.nonneg x (T x), hd.nonneg y (T y)]
  have hmax_pos : 0 < brecImMax d T x y := brecImMax_pos_of_apply_pos hd hpos
  have hmean_le : (d x y + d x (T x) + d y (T y)) / 3 ≤ brecImMax d T x y := by
    have h1 : d x y ≤ brecImMax d T x y := le_brecImMax_self d T x y
    have h2 : d x (T x) ≤ brecImMax d T x y := le_brecImMax_left_apply d T x y
    have h3 : d y (T y) ≤ brecImMax d T x y := le_brecImMax_right_apply d T x y
    linarith
  exact (hT.apply_add_phi_le hpos).trans
    ((hT.strictMonoOn.le_iff_le hmean_pos hmax_pos).mpr hmean_le)

private lemma existsUnique_fixedPt_reich_one [Nonempty X]
    (hd : IsRectangularBMetric 1 d) (hc : BMetric.IsComplete d)
    (hT : IsBRecReichContractionWith 1 d F φ T) : ∃! z : X, IsFixedPt T z := by
  have hmean_lt : ∀ x y : X, 0 < d (T x) (T y) →
      d (T x) (T y) < (d x y + d x (T x) + d y (T y)) / 3 := fun x y hpos ↦ by
    have hxy : x ≠ y := by rintro rfl; rw [hd.self] at hpos; exact lt_irrefl _ hpos
    have hmean_pos : 0 < (d x y + d x (T x) + d y (T y)) / 3 := by
      linarith [hd.pos_of_ne hxy, hd.nonneg x (T x), hd.nonneg y (T y)]
    have hF_lt : F (d (T x) (T y)) < F ((d x y + d x (T x) + d y (T y)) / 3) := by
      have hle := hT.apply_add_phi_le hpos
      rw [one_pow, one_mul] at hle
      linarith [hT.isPhiControl.pos (hd.pos_of_ne hxy)]
    exact (hT.strictMonoOn.lt_iff_lt hpos hmean_pos).mp hF_lt
  refine existsUnique_fixedPt_one_of_pos_orbit hd
    (sq_mul_dist_apply_lt_brecImMax_of_mono hd hT.strictMonoOn hT.isPhiControl
      fun x y hpos ↦ reich_apply_add_phi_le_brecImMax hd hT hpos)
    fun x₀ hb_pos hinj hb_dec ↦ ?_
  let x : ℕ → X := fun n ↦ T^[n] x₀
  have hb_step : ∀ n : ℕ, φ (d (x n) (x (n + 1))) + F (d (x (n + 1)) (x (n + 2))) ≤
      F (d (x n) (x (n + 1))) := fun n ↦ by
    have hpos : 0 < d (T (x n)) (T (x (n + 1))) := by
      simpa only [x, iterate_succ_apply'] using hb_pos (n + 1)
    have hle := reich_apply_add_phi_le_brecImMax hd hT hpos
    rw [one_pow, one_mul, brecImMax_succ hd T x₀ n, max_eq_left (hb_dec n).le] at hle
    simpa only [x, iterate_succ_apply', add_comm] using hle
  have hb_tend : Tendsto (fun n ↦ d (x n) (x (n + 1))) atTop (nhds 0) :=
    hT.tendsto_zero_of_phi_add_le hb_pos hb_step
  have ha_tend : Tendsto (fun n ↦ d (x n) (x (n + 2))) atTop (nhds 0) := by
    refine tendsto_zero_of_succ_le_third_add (fun n ↦ hd.nonneg _ _)
      (e := fun n ↦ (d (x n) (x (n + 1)) + d (x (n + 2)) (x (n + 3))) / 3) ?_ fun n ↦ ?_
    · simpa using (hb_tend.add (hb_tend.comp (tendsto_add_atTop_nat 2))).div_const 3
    · have hpos : 0 < d (T (x n)) (T (x (n + 2))) := by
        dsimp only [x]
        rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 2) x₀]
        exact hd.pos_of_ne (hinj.ne (by omega))
      have hlt := hmean_lt (x n) (x (n + 2)) hpos
      dsimp only [x] at hlt ⊢
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 2) x₀] at hlt
      linarith
  have hcauchy : BMetric.IsCauchySeq d x := by
    by_contra hnc
    rcases hd.exists_tendsto_nonCauchy_subseq hinj hb_tend ha_tend hnc with
      ⟨ε, hε, A, _, _, D, m, n, hidx, hA, _, _, hD, ⟨hA1, hA2⟩, _, _, ⟨hD1, hD2⟩⟩
    have hA_eq : A = ε := by linarith
    have hD_eq : D = ε := by linarith
    rw [hA_eq] at hA; rw [hD_eq] at hD
    have hm_top : Tendsto m atTop atTop :=
      tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hidx k).1) tendsto_id
    have hn_top : Tendsto n atTop atTop :=
      tendsto_atTop_mono
        (fun k ↦ (Nat.le_succ k).trans ((hidx k).1.trans (by have := (hidx k).2; omega)))
        tendsto_id
    have hbm : Tendsto (fun k ↦ d (x (m k)) (x (m k + 1))) atTop (nhds 0) :=
      hb_tend.comp hm_top
    have hbn : Tendsto (fun k ↦ d (x (n k)) (x (n k + 1))) atTop (nhds 0) :=
      hb_tend.comp hn_top
    have hD_pos : ∀ᶠ k in atTop, 0 < d (x (m k + 1)) (x (n k + 1)) :=
      hD.eventually (Ioi_mem_nhds hε)
    have hineq : ∀ᶠ k in atTop, d (x (m k + 1)) (x (n k + 1)) ≤
        (d (x (m k)) (x (n k)) + d (x (m k)) (x (m k + 1)) +
          d (x (n k)) (x (n k + 1))) / 3 := by
      filter_upwards [hD_pos] with k hk
      have hk' : 0 < d (T (x (m k))) (T (x (n k))) := by
        simpa only [x, iterate_succ_apply'] using hk
      simpa only [x, iterate_succ_apply'] using (hmean_lt (x (m k)) (x (n k)) hk').le
    have hrhs : Tendsto (fun k ↦ (d (x (m k)) (x (n k)) + d (x (m k)) (x (m k + 1)) +
        d (x (n k)) (x (n k + 1))) / 3) atTop (nhds ((ε + 0 + 0) / 3)) :=
      ((hA.add hbm).add hbn).div_const 3
    linarith [le_of_tendsto_of_tendsto hD hrhs hineq]
  refine exists_fixedPt_of_isCauchySeq_one hd hc hinj hb_tend hcauchy
    fun z hz _ hTz_tend hpos_ev ↦ ?_
  have hineq : ∀ᶠ n in atTop, d (x (n + 1)) (T z) ≤
      (d (x n) z + d (x n) (x (n + 1)) + d z (T z)) / 3 :=
    hpos_ev.mono fun n hn ↦ by simpa only [x, iterate_succ_apply'] using (hmean_lt _ _ hn).le
  have hrhs : Tendsto (fun n ↦ (d (x n) z + d (x n) (x (n + 1)) + d z (T z)) / 3)
      atTop (nhds ((0 + 0 + d z (T z)) / 3)) :=
    ((hz.add hb_tend).add tendsto_const_nhds).div_const 3
  linarith [le_of_tendsto_of_tendsto hTz_tend hrhs hineq]

/-- Every $(\phi, F)$-Reich-type contraction (witnessed explicitly by $(F, \phi)$) on a nonempty
complete $b$-rectangular metric space $(X, d)$ with parameter $s \ge 1$ admits a unique fixed
point. -/
theorem IsBRecReichContractionWith.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecReichContractionWith s d F φ T) : ∃! z : X, IsFixedPt T z := by
  rcases eq_or_lt_of_le hd.one_le with hs_one | hs_gt
  · subst hs_one
    exact existsUnique_fixedPt_reich_one hd hc hT
  · exact existsUnique_fixedPt_of_sq_mul_lt_brecImMax hd hs_gt hc
      (sq_mul_dist_apply_lt_brecImMax_of_mono hd hT.strictMonoOn hT.isPhiControl
        fun x y hpos ↦ reich_apply_add_phi_le_brecImMax hd hT hpos)

/-- Existential form: every $(\phi, F)$-Reich-type contraction on a nonempty complete
$b$-rectangular metric space $(X, d)$ with parameter $s \ge 1$ admits a unique fixed point. -/
theorem IsBRecReichContraction.existsUnique_fixedPt [Nonempty X]
    (hd : IsRectangularBMetric s d) (hc : BMetric.IsComplete d)
    (hT : IsBRecReichContraction s d T) : ∃! z : X, IsFixedPt T z :=
  let ⟨_, _, h⟩ := hT
  h.existsUnique_fixedPt hd hc

/-- Four-term linear $(\phi, F)$-contraction fixed-point theorem: on a nonempty complete
$b$-rectangular metric space $(X, d)$ with parameter $s > 1$, if $F \in \mathcal{F}$,
$\phi \in \Phi$, $\beta_1, \beta_2, \beta_3, \beta_4 \ge 0$ with
$\beta_1 + \beta_2 + \beta_3 + \beta_4 \le 1$, and for all $x, y \in X$ with $d(Tx, Ty) > 0$ the
linear combination $L(x, y) = \beta_1 d(x, y) + \beta_2 d(Tx, x) + \beta_3 d(Ty, y) +
\beta_4 d(y, Tx)$ satisfies $0 < L(x, y)$ and $F(s^2 d(Tx, Ty)) + \phi(d(x, y)) \le F(L(x, y))$,
then $T$ has a unique fixed point. -/
theorem existsUnique_fixedPt_of_linear_contraction [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hF : IsWardowskiFunction F) (hφ : IsPhiControl φ)
    {β₁ β₂ β₃ β₄ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hβ₄ : 0 ≤ β₄)
    (hβ_sum : β₁ + β₂ + β₃ + β₄ ≤ 1)
    (hT : ∀ x y : X, 0 < d (T x) (T y) →
      0 < β₁ * d x y + β₂ * d (T x) x + β₃ * d (T y) y + β₄ * d y (T x) ∧
        F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤
          F (β₁ * d x y + β₂ * d (T x) x + β₃ * d (T y) y + β₄ * d y (T x))) :
    ∃! z : X, IsFixedPt T z := by
  refine existsUnique_fixedPt_of_sq_mul_lt_brecImMax hd hs hc
    (sq_mul_dist_apply_lt_brecImMax_of_mono hd hF.strictMonoOn hφ fun x y hpos ↦ ?_)
  obtain ⟨hlin_pos, hlin_le⟩ := hT x y hpos
  have hmax_pos : 0 < brecImMax d T x y := brecImMax_pos_of_apply_pos hd hpos
  have hlin_le_max :
      β₁ * d x y + β₂ * d (T x) x + β₃ * d (T y) y + β₄ * d y (T x) ≤ brecImMax d T x y := by
    have h1 : d x y ≤ brecImMax d T x y := le_brecImMax_self d T x y
    have h2 : d (T x) x ≤ brecImMax d T x y := by
      rw [hd.symm]; exact le_brecImMax_left_apply d T x y
    have h3 : d (T y) y ≤ brecImMax d T x y := by
      rw [hd.symm]; exact le_brecImMax_right_apply d T x y
    have h4 : d y (T x) ≤ brecImMax d T x y := le_brecImMax_cross d T x y
    have hmul :
        β₁ * d x y + β₂ * d (T x) x + β₃ * d (T y) y + β₄ * d y (T x) ≤
          (β₁ + β₂ + β₃ + β₄) * brecImMax d T x y := by
      have := mul_le_mul_of_nonneg_left h1 hβ₁
      have := mul_le_mul_of_nonneg_left h2 hβ₂
      have := mul_le_mul_of_nonneg_left h3 hβ₃
      have := mul_le_mul_of_nonneg_left h4 hβ₄
      linarith
    exact hmul.trans (mul_le_of_le_one_left hmax_pos.le hβ_sum)
  exact hlin_le.trans ((hF.le_iff_le hlin_pos hmax_pos).mpr hlin_le_max)

/-- Unguarded specialization of the four-term linear $(\phi, F)$-contraction theorem when
$\beta_1 > 0$ (positivity of the linear combination is automatic whenever $d(Tx, Ty) > 0$). -/
theorem existsUnique_fixedPt_of_linear_contraction_of_pos [Nonempty X]
    (hd : IsRectangularBMetric s d) (hs : 1 < s) (hc : BMetric.IsComplete d)
    (hF : IsWardowskiFunction F) (hφ : IsPhiControl φ)
    {β₁ β₂ β₃ β₄ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hβ₄ : 0 ≤ β₄)
    (hβ_sum : β₁ + β₂ + β₃ + β₄ ≤ 1)
    (hT : ∀ x y : X, 0 < d (T x) (T y) →
      F (s ^ 2 * d (T x) (T y)) + φ (d x y) ≤
        F (β₁ * d x y + β₂ * d (T x) x + β₃ * d (T y) y + β₄ * d y (T x))) :
    ∃! z : X, IsFixedPt T z := by
  refine existsUnique_fixedPt_of_linear_contraction hd hs hc hF hφ hβ₁.le hβ₂ hβ₃ hβ₄ hβ_sum
    fun x y hpos ↦ ⟨?_, hT x y hpos⟩
  have hxy : x ≠ y := by
    rintro rfl
    rw [hd.self] at hpos
    exact lt_irrefl _ hpos
  have h1 : 0 < β₁ * d x y := mul_pos hβ₁ (hd.pos_of_ne hxy)
  have h2 : 0 ≤ β₂ * d (T x) x := mul_nonneg hβ₂ (hd.nonneg _ _)
  have h3 : 0 ≤ β₃ * d (T y) y := mul_nonneg hβ₃ (hd.nonneg _ _)
  have h4 : 0 ≤ β₄ * d y (T x) := mul_nonneg hβ₄ (hd.nonneg _ _)
  linarith

end KannanReichAndLinear

end Papers.arxiv_2201_05689
