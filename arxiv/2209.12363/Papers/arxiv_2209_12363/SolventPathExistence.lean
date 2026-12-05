module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Equilibria in
   Electrochemistry and Maximal Rates of Reaction", arXiv:2209.12363,
   https://arxiv.org/abs/2209.12363. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12363.Defs
public import Papers.arxiv_2209_12363.Paths

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fixed-Solvent Feasible Path Existence (`Remark \label{reference}`, `Remark \label{zero}`)

Formalization of `Remark \label{reference}` (`main.tex` lines 2371–2385) and `Remark \label{zero}`
(`main.tex` lines 2887–2895) of Tristram de Piro, *Equilibria in Electrochemistry and Maximal
Rates of Reaction* (`arXiv:2209.12363`) under standard Lean axioms: existence of a fixed-solvent
(`d₀ > 0` / `n₀ > 0`) feasible path over any positive smooth planar curve for both $Q = x_0 W$
(under `∃ q, ν q < 0`) and $W$ (under `∃ p q, 0 < ν p ∧ ν q < 0`), along with sharpness when
`ν` has fixed sign.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2209_12363

open Real (exp log)

section FixedSolventPathExistence

private lemma strictMonoOn_of_hasDerivAt_pos_local {S : Set ℝ} (hS : Convex ℝ S) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ S, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ S, 0 < f' x) : StrictMonoOn f S :=
  fun _ ha _ hb hab ↦ by
    have hIcc := hS.ordConnected.out ha hb
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hab
      (fun x hx ↦ (hf x (hIcc hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (hIcc (Ioo_subset_Icc_self hx)))
    have := hpos c (hIcc (Ioo_subset_Icc_self hc))
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hab)] at this; linarith

private lemma exists_right_inverse_of_hasDerivAt_pos {S : Set ℝ} (hS_open : IsOpen S)
    (hS_conv : Convex ℝ S) {f f' : ℝ → ℝ} (hf : ∀ x ∈ S, HasDerivAt f (f' x) x)
    (hpos : ∀ x ∈ S, 0 < f' x) (hlo : ∀ y : ℝ, ∃ x₁ ∈ S, f x₁ ≤ y)
    (hhi : ∀ y : ℝ, ∃ x₂ ∈ S, y ≤ f x₂) :
    ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ (∀ y : ℝ, g y ∈ S) ∧ (∀ y : ℝ, f (g y) = y) := by
  have hf_mono := strictMonoOn_of_hasDerivAt_pos_local hS_conv hf hpos
  have hf_surj (y : ℝ) : ∃ ξ ∈ S, f ξ = y := by
    obtain ⟨ξ₁, hξ₁, h1⟩ := hlo y; obtain ⟨ξ₂, hξ₂, h2⟩ := hhi y
    have hle : ξ₁ ≤ ξ₂ := le_of_not_gt fun hgt ↦ by linarith [hf_mono hξ₂ hξ₁ hgt]
    have hIcc := hS_conv.ordConnected.out hξ₁ hξ₂
    obtain ⟨ξ, hξm, hξe⟩ := intermediate_value_Icc hle
      (fun x hx ↦ (hf x (hIcc hx)).continuousAt.continuousWithinAt) ⟨h1, h2⟩
    exact ⟨ξ, hIcc hξm, hξe⟩
  let g : ℝ → ℝ := fun y ↦ Classical.choose (hf_surj y)
  have hg_mem (y) : g y ∈ S := (Classical.choose_spec (hf_surj y)).1
  have hg_inv (y) : f (g y) = y := (Classical.choose_spec (hf_surj y)).2
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun y₀ ↦
    Metric.continuousAt_iff.mpr fun ε hε ↦ by
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hS_open (g y₀) (hg_mem y₀)
      let η := min (ε / 2) (r / 2); have hη : 0 < η := lt_min (by linarith) (by linarith)
      have hmem (s) (hs : |s| ≤ η) : g y₀ + s ∈ S := hr_sub <| by
        simpa [Real.dist_eq] using hs.trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hl := hmem (-η) (by simp [abs_of_pos hη]); have hr := hmem η (by simp [abs_of_pos hη])
      refine ⟨min (y₀ - f (g y₀ + -η)) (f (g y₀ + η) - y₀),
        lt_min (sub_pos.mpr <| (hf_mono hl (hg_mem y₀) (by linarith)).trans_eq (hg_inv y₀))
          (sub_pos.mpr <| (hg_inv y₀).symm.trans_lt (hf_mono (hg_mem y₀) hr (by linarith))),
        fun {y} hy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hy ⊢
      have h1 := (hf_mono.lt_iff_lt hl (hg_mem y)).mp (by
        rw [hg_inv]; linarith [hy.1, min_le_left (y₀ - f (g y₀ + -η)) (f (g y₀ + η) - y₀)])
      have h2 := (hf_mono.lt_iff_lt (hg_mem y) hr).mp (by
        rw [hg_inv]; linarith [hy.2, min_le_right (y₀ - f (g y₀ + -η)) (f (g y₀ + η) - y₀)])
      exact ⟨by linarith [min_le_left (ε / 2) (r / 2)], by linarith [min_le_left (ε / 2) (r / 2)]⟩
  exact ⟨g, fun y ↦ ((hf (g y) (hg_mem y)).of_local_left_inverse hg_cont.continuousAt
    (hpos (g y) (hg_mem y)).ne' (Eventually.of_forall hg_inv)).differentiableAt, hg_mem, hg_inv⟩

private lemma isOpen_linear_pos_solvent {ι : Type*} [Finite ι] (ν : ι → ℝ) :
    IsOpen {x : ℝ | ∀ i, 0 < 1 + x * ν i} := by
  rw [show {x : ℝ | ∀ i, 0 < 1 + x * ν i} = ⋂ i : ι, {x : ℝ | 0 < 1 + x * ν i} by ext; simp]
  exact isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)

private lemma convex_linear_pos_solvent {ι : Type*} (ν : ι → ℝ) :
    Convex ℝ {x : ℝ | ∀ i, 0 < 1 + x * ν i} := fun x hx y hy u v hu hv huv i ↦ by
  rw [show 1 + (u • x + v • y) * ν i = u * (1 + x * ν i) + v * (1 + y * ν i) by
    simp only [smul_eq_mul]; linear_combination -huv]
  exact (eq_or_lt_of_le hu).elim (fun h ↦ by subst h; simp_all [hy i])
    fun hu0 ↦ add_pos_of_pos_of_nonneg (mul_pos hu0 (hx i)) (mul_nonneg hv (hy i).le)

private noncomputable def solventLogQ {ι : Type*} [Fintype ι] (n₀ : ℝ) (ν : ι → ℝ) (x : ℝ) : ℝ :=
  log (solventSelfFraction n₀ (fun i ↦ 1 + x * ν i) *
    activityQuotient (solventMoleFraction n₀ (fun i ↦ 1 + x * ν i)) ν)

private lemma solventLogQ_deriv_pos_exists_pos_neg {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    {p q : ι} (hp : 0 < ν p) (hq : ν q < 0) :
    ∃ n₀ > 0, ∀ ξ : ℝ, (∀ i, 0 < 1 + ξ * ν i) →
      0 < (∑ i : ι, ν i ^ 2 / (1 + ξ * ν i)) -
        (1 + ∑ i : ι, ν i) * (∑ i : ι, ν i) / (n₀ + ∑ i : ι, (1 + ξ * ν i)) := by
  have : Nonempty ι := ⟨p⟩
  let B := max (1 / ν p) (-1 / ν q); let c₀ := ν p ^ 2 / (1 + B * ν p)
  have hc₀ : 0 < c₀ := div_pos (sq_pos_of_ne_zero hp.ne') (by positivity)
  let w := 1 + ∑ i : ι, ν i; let lam := ∑ i : ι, ν i; let n₀ := 1 + 2 * |w * lam| / c₀
  have hn₀ : 0 < n₀ := by positivity
  refine ⟨n₀, hn₀, fun ξ hx ↦ ?_⟩
  have hξ_le : ξ ≤ B :=
    ((lt_div_iff_of_neg hq).mpr (by linarith [hx q])).le.trans (le_max_right _ _)
  have hsum_ge : c₀ ≤ ∑ i : ι, ν i ^ 2 / (1 + ξ * ν i) :=
    (div_le_div_of_nonneg_left (sq_nonneg _) (hx p) (by nlinarith)).trans
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (sq_nonneg _) (hx j).le) (Finset.mem_univ p))
  have hM : 0 < ∑ i : ι, (1 + ξ * ν i) := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  have hsub_le : w * lam / (n₀ + ∑ i : ι, (1 + ξ * ν i)) ≤ c₀ / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self _) (by linarith)).trans <|
      (div_le_div_of_nonneg_left (abs_nonneg _) hn₀ (by linarith)).trans <|
        (div_le_iff₀ hn₀).mpr <| by
          have : (c₀ / 2) * n₀ = c₀ / 2 + |w * lam| := by simp only [n₀]; field_simp [hc₀.ne']
          linarith [show 0 ≤ c₀ / 2 by positivity]
  linarith

private lemma solventLogQ_deriv_pos_of_nonpos {ι : Type*} [Fintype ι] {ν : ι → ℝ} {q : ι}
    (hq : ν q < 0) (hnonpos : ∀ i, ν i ≤ 0) : ∀ ξ : ℝ, (∀ i, 0 < 1 + ξ * ν i) →
    0 < (∑ i : ι, ν i ^ 2 / (1 + ξ * ν i)) -
      (1 + ∑ i : ι, ν i) * (∑ i : ι, ν i) / (1 + ∑ i : ι, (1 + ξ * ν i)) := fun ξ hx ↦ by
  have : Nonempty ι := ⟨q⟩; set lam := ∑ i : ι, ν i; set M := ∑ i : ι, (1 + ξ * ν i)
  have hM : 0 < M := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
  have hlam_neg : lam < 0 := by
    have := Finset.single_le_sum (f := fun i ↦ -ν i) (fun i _ ↦ neg_nonneg.mpr (hnonpos i))
      (Finset.mem_univ q)
    simp only [Finset.sum_neg_distrib] at this; linarith
  have hsum_pos : 0 < ∑ i : ι, ν i ^ 2 / (1 + ξ * ν i) :=
    lt_of_lt_of_le (div_pos (sq_pos_of_ne_zero hq.ne) (hx q))
      (Finset.single_le_sum (fun j _ ↦ div_nonneg (sq_nonneg _) (hx j).le) (Finset.mem_univ q))
  rcases le_or_gt 0 (1 + lam) with hw | hw
  · linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw hlam_neg.le)
      (by linarith : 0 ≤ 1 + M)]
  · have hcs := sum_sq_div_sub_sq_sum_div_nonneg hx ν
    have h2 : (1 + lam) * lam / (1 + M) < (1 + lam) * lam / M :=
      div_lt_div_of_pos_left (mul_pos_of_neg_of_neg hw hlam_neg) hM (by linarith)
    have h3 : (1 + lam) * lam / M < lam ^ 2 / M := div_lt_div_of_pos_right (by nlinarith) hM
    linarith

private lemma exists_solvent_lower_bound {ι : Type*} [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀)
    {μ : ι → ℝ} {k₀ : ι} (hk₀ : μ k₀ < 0) (T : ℝ) :
    ∃ t > 0, (∀ i, 0 < 1 + t * μ i) ∧ T ≤ log (solventSelfFraction n₀ (fun i ↦ 1 + t * μ i)) +
      ∑ i : ι, μ i * log (solventMoleFraction n₀ (fun i ↦ 1 + t * μ i) i) := by
  classical
  let Qneg := Finset.univ.filter fun j : ι ↦ μ j < 0
  have hne : Qneg.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀⟩⟩
  let b := Qneg.inf' hne fun j ↦ -1 / μ j
  obtain ⟨j₀, hj₀_mem, hb_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ -1 / μ j)
  have hj₀_neg : μ j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hb_pos : 0 < b := by dsimp [b]; rw [hb_eq]; exact div_pos_of_neg_of_neg (by norm_num) hj₀_neg
  let M_tot : ℝ := n₀ + ∑ j : ι, (1 + b * |μ j|)
  have hM_tot : n₀ < M_tot := by
    have : 0 < ∑ j : ι, (1 + b * |μ j|) :=
      Finset.sum_pos (fun j _ ↦ by positivity) ⟨k₀, Finset.mem_univ k₀⟩
    linarith
  let C_low : ℝ := log (n₀ / M_tot) +
    ∑ j ∈ Finset.univ.erase j₀, (if 0 ≤ μ j then μ j * log (1 / M_tot) else 0)
  let δ := min (b / 2) ((n₀ / (-μ j₀)) * exp ((T - C_low) / μ j₀))
  have hδ_pos : 0 < δ :=
    lt_min (by linarith) (mul_pos (div_pos hn₀ (neg_pos.mpr hj₀_neg)) (Real.exp_pos _))
  have hδ_le : δ ≤ b / 2 := min_le_left _ _
  have ht_pos : 0 < b - δ := by linarith
  have hpos (j : ι) : 0 < 1 + (b - δ) * μ j := by
    rcases le_or_gt 0 (μ j) with hj | hj
    · linarith [mul_nonneg ht_pos.le hj]
    · have hle := Finset.inf'_le (s := Qneg) (fun k ↦ -1 / μ k)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
      have := mul_lt_mul_of_neg_right ((sub_lt_self b hδ_pos).trans_le hle) hj
      rw [neg_div, neg_mul, one_div, inv_mul_cancel₀ hj.ne] at this; linarith
  refine ⟨b - δ, ht_pos, hpos, ?_⟩
  let m : ι → ℝ := fun j ↦ 1 + (b - δ) * μ j
  have hN_ge : n₀ < n₀ + moleCount m := by
    rw [moleCount_def]; linarith [Finset.sum_pos (fun j _ ↦ hpos j) ⟨k₀, Finset.mem_univ k₀⟩]
  have hN_le : n₀ + moleCount m ≤ M_tot := by
    rw [moleCount_def]; refine add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) n₀
    have habs : |(b - δ) * μ j| ≤ b * |μ j| := by
      rw [abs_mul, abs_of_pos ht_pos]; exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [le_abs_self ((b - δ) * μ j)]
  have hself : log (n₀ / M_tot) ≤ log (solventSelfFraction n₀ m) := by
    rw [solventSelfFraction_def]
    exact Real.log_le_log (div_pos hn₀ (by linarith))
      (div_le_div_of_nonneg_left hn₀.le (by linarith) hN_le)
  have hother : ∀ j ∈ Finset.univ.erase j₀, (if 0 ≤ μ j then μ j * log (1 / M_tot) else 0) ≤
      μ j * log (solventMoleFraction n₀ m j) := fun j _ ↦ by
    split_ifs with hj
    · have hm1 : 1 ≤ m j := by simp only [m]; linarith [mul_nonneg ht_pos.le hj]
      have hx_ge : 1 / M_tot ≤ solventMoleFraction n₀ m j := by
        rw [solventMoleFraction_def]
        exact (div_le_div_of_nonneg_left zero_le_one (by linarith) hN_le).trans
          (div_le_div_of_nonneg_right hm1 (by linarith))
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (one_div_pos.mpr (by linarith)) hx_ge) hj
    · have hx_le : solventMoleFraction n₀ m j ≤ 1 := by
        rw [solventMoleFraction_def, div_le_one (by linarith), moleCount_def]
        linarith [Finset.single_le_sum (fun k _ ↦ (hpos k).le) (Finset.mem_univ j)]
      exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hj)
        (Real.log_nonpos (solventMoleFraction_pos hn₀ hpos j).le hx_le)
  have hj₀_bound : T - C_low ≤ μ j₀ * log (solventMoleFraction n₀ m j₀) := by
    have hm_j₀ : m j₀ = (-μ j₀) * δ := by dsimp [m, b]; rw [hb_eq]; field_simp [hj₀_neg.ne]; ring
    have hx_le : solventMoleFraction n₀ m j₀ ≤ exp ((T - C_low) / μ j₀) := by
      rw [solventMoleFraction_def, hm_j₀]
      have h1 : (-μ j₀) * δ / (n₀ + moleCount m) ≤ (-μ j₀) * δ / n₀ :=
        div_le_div_of_nonneg_left (mul_nonneg (neg_nonneg.mpr hj₀_neg.le) hδ_pos.le) hn₀ hN_ge.le
      have hδ' : δ ≤ (n₀ / (-μ j₀)) * exp ((T - C_low) / μ j₀) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left hδ' (neg_nonneg.mpr hj₀_neg.le)
      rw [← mul_assoc, mul_div_cancel₀ _ (neg_ne_zero.mpr hj₀_neg.ne)] at h3
      exact h1.trans ((div_le_iff₀ hn₀).mpr (by linarith))
    exact (mul_le_mul_of_nonpos_left ((Real.log_le_log (solventMoleFraction_pos hn₀ hpos j₀)
      hx_le).trans_eq (Real.log_exp _)) hj₀_neg.le).trans_eq' (by rw [mul_div_cancel₀ _ hj₀_neg.ne])
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
  linarith [Finset.sum_le_sum hother]

private lemma log_solventQ_split {ι : Type*} [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀) {ν m : ι → ℝ}
    (hm : ∀ i, 0 < m i) : log (solventSelfFraction n₀ m *
      activityQuotient (solventMoleFraction n₀ m) ν) =
      log (solventSelfFraction n₀ m) + ∑ i : ι, ν i * log (solventMoleFraction n₀ m i) := by
  rw [Real.log_mul (solventSelfFraction_pos hn₀ hm).ne'
    (activityQuotient_pos (solventMoleFraction_pos hn₀ hm) ν).ne',
    log_activityQuotient (solventMoleFraction_pos hn₀ hm)]

private lemma solventLogQ_upper {ι : Type*} [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀) {ν : ι → ℝ}
    {q : ι} (hq : ν q < 0) (y : ℝ) : ∃ ξ : ℝ, (∀ i, 0 < 1 + ξ * ν i) ∧ y ≤ solventLogQ n₀ ν ξ :=
  let ⟨t, _, hpos, hle⟩ := exists_solvent_lower_bound hn₀ hq y
  ⟨t, hpos, by rw [solventLogQ, log_solventQ_split hn₀ hpos]; exact hle⟩

private lemma solventLogQ_lower_of_exists_pos {ι : Type*} [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀)
    {ν : ι → ℝ} {p : ι} (hp : 0 < ν p) (y : ℝ) :
    ∃ ξ : ℝ, (∀ i, 0 < 1 + ξ * ν i) ∧ solventLogQ n₀ ν ξ ≤ y := by
  obtain ⟨t, _, hpos, hle⟩ := exists_solvent_lower_bound hn₀ (μ := -ν) (neg_lt_zero.mpr hp) (-y)
  have hpos' (i) : 0 < 1 + (-t) * ν i := by simpa [neg_mul, mul_neg] using hpos i
  let m : ι → ℝ := fun i ↦ 1 + (-t) * ν i
  have hsum_nn : 0 ≤ ∑ i : ι, m i := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hpos' i).le
  have hself_nonpos : log (solventSelfFraction n₀ m) ≤ 0 := by
    rw [solventSelfFraction_def, moleCount_def]
    exact Real.log_nonpos (div_pos hn₀ (by linarith)).le
      ((div_le_one (by linarith)).mpr (by linarith))
  have hm_eq : (fun i ↦ 1 + t * (-ν) i) = m := funext fun i ↦ by simp only [m, Pi.neg_apply]; ring
  simp_rw [hm_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hle
  refine ⟨-t, hpos', ?_⟩; rw [solventLogQ, log_solventQ_split hn₀ hpos']
  change log (solventSelfFraction n₀ m) + ∑ i : ι, ν i * log (solventMoleFraction n₀ m i) ≤ y
  linarith

private lemma solventLogQ_lower_of_nonpos {ι : Type*} [Fintype ι] {ν : ι → ℝ} {q : ι}
    (hq : ν q < 0) (hnonpos : ∀ i, ν i ≤ 0) (y : ℝ) :
    ∃ ξ : ℝ, (∀ i, 0 < 1 + ξ * ν i) ∧ solventLogQ 1 ν ξ ≤ y := by
  classical
  let Qneg := Finset.univ.filter fun i : ι ↦ ν i < 0; let σ : ℝ := -∑ i : ι, ν i
  have hσ_pos : 0 < σ := by
    have := Finset.single_le_sum (f := fun i ↦ -ν i) (fun i _ ↦ neg_nonneg.mpr (hnonpos i))
      (Finset.mem_univ q)
    simp only [Finset.sum_neg_distrib] at this; linarith
  let M_const : ℝ := 1 + (Fintype.card ι : ℝ) + σ; have hM_pos : 0 < M_const := by positivity
  let C_neg : ℝ := ∑ i ∈ Qneg, ν i * log ((-ν i) / M_const)
  let t : ℝ := max 1 ((1 / σ) * exp (-(y - C_neg)))
  have ht_ge1 : 1 ≤ t := le_max_left _ _; have ht_pos : 0 < t := by linarith
  have hpos (i : ι) : 0 < 1 + (-t) * ν i := by
    linarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : -t ≤ 0) (hnonpos i)]
  let m : ι → ℝ := fun i ↦ 1 + (-t) * ν i
  have hN_eq : 1 + moleCount m = 1 + (Fintype.card ι : ℝ) + t * σ := by
    simp only [moleCount_def, m, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, neg_mul, Finset.sum_neg_distrib, ← Finset.mul_sum, σ]; ring
  have hN_pos : 0 < 1 + moleCount m := by rw [hN_eq]; positivity
  have hN_ge : t * σ ≤ 1 + moleCount m := by
    rw [hN_eq]; linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hN_le : 1 + moleCount m ≤ t * M_const := by
    rw [hN_eq]
    have := le_mul_of_one_le_left (by positivity : 0 ≤ 1 + (Fintype.card ι : ℝ)) ht_ge1
    linarith [show t * M_const = t * (1 + (Fintype.card ι : ℝ)) + t * σ by ring]
  have hself : log (solventSelfFraction 1 m) ≤ y - C_neg := by
    rw [solventSelfFraction_def]
    have ht2 : (1 / σ) * exp (-(y - C_neg)) ≤ t := le_max_right _ _
    have h3 : exp (-(y - C_neg)) ≤ t * σ :=
      (div_le_iff₀ hσ_pos).mp (by simpa [one_div, inv_mul_eq_div] using ht2)
    have h2 : 1 / (t * σ) ≤ exp (y - C_neg) := (div_le_iff₀ (mul_pos ht_pos hσ_pos)).mpr <|
      (by rw [← Real.exp_add]; simp : (1 : ℝ) = exp (y - C_neg) * exp (-(y - C_neg))).trans_le
        (mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le)
    exact (Real.log_le_log (div_pos one_pos hN_pos)
      ((div_le_div_of_nonneg_left zero_le_one (mul_pos ht_pos hσ_pos) hN_ge).trans h2)).trans_eq
      (Real.log_exp _)
  have hsol : ∑ i : ι, ν i * log (solventMoleFraction 1 m i) ≤ C_neg := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ ν i < 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ ν i < 0),
        ν i * log (solventMoleFraction 1 m i) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      simp [le_antisymm (hnonpos i) (not_lt.mp (Finset.mem_filter.mp hi).2)]
    rw [hzero, add_zero]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_neg : ν i < 0 := (Finset.mem_filter.mp hi).2
    have hx_ge : (-ν i) / M_const ≤ solventMoleFraction 1 m i := by
      rw [solventMoleFraction_def]
      have h1 : (t * (-ν i)) / (t * M_const) ≤ m i / (1 + moleCount m) :=
        (div_le_div_of_nonneg_left (mul_nonneg ht_pos.le (neg_nonneg.mpr hi_neg.le)) hN_pos
          hN_le).trans (div_le_div_of_nonneg_right (by simp only [m]; linarith) hN_pos.le)
      rwa [mul_div_mul_left _ _ ht_pos.ne'] at h1
    exact mul_le_mul_of_nonpos_left
      (Real.log_le_log (div_pos (neg_pos.mpr hi_neg) hM_pos) hx_ge) hi_neg.le
  refine ⟨-t, hpos, ?_⟩; rw [solventLogQ, log_solventQ_split one_pos hpos]; linarith

private lemma solventSelfFraction_smul {ι : Type*} [Fintype ι] {k n₀ : ℝ} (hk : 0 < k)
    (m : ι → ℝ) : solventSelfFraction (k * n₀) (fun i ↦ k * m i) = solventSelfFraction n₀ m := by
  simp only [solventSelfFraction_def, moleCount_def, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ hk.ne'

private lemma solventMoleFraction_smul {ι : Type*} [Fintype ι] {k n₀ : ℝ} (hk : 0 < k)
    (m : ι → ℝ) (i : ι) :
    solventMoleFraction (k * n₀) (fun j ↦ k * m j) i = solventMoleFraction n₀ m i := by
  simp only [solventMoleFraction_def, moleCount_def, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ hk.ne'

/-- `Remark \label{reference}`: fixed-solvent feasible path existence over a positive smooth
planar curve `δ` for any prescribed fixed solvent amount `d₀ > 0` when at least one coefficient
is negative (`∃ q, ν q < 0`). -/
theorem exists_solventFeasiblePath_over_curve {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    (hneg : ∃ q : ι, ν q < 0) (d₀ : ℝ) (hd₀ : 0 < d₀) {δ : ℝ → ℝ × ℝ}
    (hδ_diff : DifferentiableOn ℝ δ (Icc 0 1))
    (hδ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (δ t).1 ∧ 0 < (δ t).2) {Q : ℝ → ℝ → ℝ}
    (hQ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Q (δ t).1 (δ t).2)
    (hQ_diff : DifferentiableOn ℝ (fun t ↦ Q (δ t).1 (δ t).2) (Icc 0 1)) :
    ∃ γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ), IsSolventFeasiblePath true ν Q γ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) = δ t ∧ (γ t).2.2.1 = d₀ := by
  obtain ⟨q, hq⟩ := hneg
  have hex_inv : ∃ n₀ > 0, ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
      (∀ y : ℝ, ∀ i : ι, 0 < 1 + g y * ν i) ∧ (∀ y : ℝ, solventLogQ n₀ ν (g y) = y) := by
    by_cases hpos_ex : ∃ p : ι, 0 < ν p
    · obtain ⟨p, hp⟩ := hpos_ex
      obtain ⟨n₀, hn₀, hderiv_pos⟩ := solventLogQ_deriv_pos_exists_pos_neg hp hq
      obtain ⟨g, hg_diff, hg_mem, hg_inv⟩ := exists_right_inverse_of_hasDerivAt_pos
        (isOpen_linear_pos_solvent ν) (convex_linear_pos_solvent ν)
        (fun ξ hξ ↦ hasDerivAt_log_solvent_Q hn₀ (fun _ ↦ 1) ν hξ) hderiv_pos
        (solventLogQ_lower_of_exists_pos hn₀ hp) (solventLogQ_upper hn₀ hq)
      exact ⟨n₀, hn₀, g, hg_diff, hg_mem, hg_inv⟩
    · have hnonpos : ∀ i, ν i ≤ 0 := fun i ↦ not_lt.mp fun hi ↦ hpos_ex ⟨i, hi⟩
      obtain ⟨g, hg_diff, hg_mem, hg_inv⟩ := exists_right_inverse_of_hasDerivAt_pos
        (isOpen_linear_pos_solvent ν) (convex_linear_pos_solvent ν)
        (fun ξ hξ ↦ hasDerivAt_log_solvent_Q one_pos (fun _ ↦ 1) ν hξ)
        (solventLogQ_deriv_pos_of_nonpos hq hnonpos)
        (solventLogQ_lower_of_nonpos hq hnonpos) (solventLogQ_upper one_pos hq)
      exact ⟨1, one_pos, g, hg_diff, hg_mem, hg_inv⟩
  obtain ⟨n₀, hn₀, g, hg_diff, hg_mem, hg_inv⟩ := hex_inv
  let k : ℝ := d₀ / n₀
  have hk : 0 < k := div_pos hd₀ hn₀
  have hkd : k * n₀ = d₀ := div_mul_cancel₀ d₀ hn₀.ne'
  let ξ : ℝ → ℝ := fun t ↦ g (log (Q (δ t).1 (δ t).2))
  have hξ_diff : DifferentiableOn ℝ ξ (Icc 0 1) := fun t ht ↦
    (hg_diff _).comp_differentiableWithinAt t ((hQ_diff t ht).log (hQ_pos t ht).ne')
  refine ⟨fun t ↦ ((δ t).1, (δ t).2, d₀, fun i ↦ k * (1 + ξ t * ν i)),
    (isSolventFeasiblePath_def true ν Q _).mpr
      ⟨fun t ht ↦ (hδ_diff t ht).fst.prodMk ((hδ_diff t ht).snd.prodMk
        ((differentiableWithinAt_const d₀).prodMk
          (differentiableWithinAt_pi.mpr fun i ↦ (differentiableWithinAt_const k).mul
            ((differentiableWithinAt_const 1).add ((hξ_diff t ht).mul_const (ν i)))))),
       fun t ht ↦ ⟨(hδ_pos t ht).1, (hδ_pos t ht).2, hd₀, fun i ↦ mul_pos hk (hg_mem _ i)⟩,
       fun _ _ ↦ rfl,
       fun t ht ↦ ⟨k * derivWithin ξ (Icc 0 1) t, fun i ↦ (((hasDerivWithinAt_const t (Icc 0 1)
        (1 : ℝ)).add ((hξ_diff t ht).hasDerivWithinAt.mul_const (ν i))).const_mul k).congr_deriv
        (by ring) |>.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩,
       fun t ht ↦ ?_⟩, fun _ _ ↦ ⟨Prod.eta _, rfl⟩⟩
  simp only [ite_true]
  have hself_eq : solventSelfFraction d₀ (fun i ↦ k * (1 + ξ t * ν i)) =
      solventSelfFraction n₀ (fun i ↦ 1 + ξ t * ν i) := by
    rw [← hkd]; exact solventSelfFraction_smul hk _
  have hmol_eq : solventMoleFraction d₀ (fun i ↦ k * (1 + ξ t * ν i)) =
      solventMoleFraction n₀ (fun i ↦ 1 + ξ t * ν i) := funext fun i ↦ by
    rw [← hkd]; exact solventMoleFraction_smul hk _ i
  have hpos_val : 0 < solventSelfFraction n₀ (fun i ↦ 1 + ξ t * ν i) *
      activityQuotient (solventMoleFraction n₀ (fun i ↦ 1 + ξ t * ν i)) ν :=
    mul_pos (solventSelfFraction_pos hn₀ (hg_mem _))
      (activityQuotient_pos (solventMoleFraction_pos hn₀ (hg_mem _)) ν)
  have hexp := congrArg exp (by simpa only [solventLogQ] using hg_inv (log (Q (δ t).1 (δ t).2)))
  rw [Real.exp_log hpos_val, Real.exp_log (hQ_pos t ht)] at hexp
  rw [hself_eq, hmol_eq, hexp]

/-- `Remark \label{zero}`: for `W = ∏ x_i^{ν_i}` (`includeSolvent = false`), a fixed-solvent
feasible path exists over any positive smooth planar curve `δ` for any prescribed `n₀ > 0` whenever
`ν` has both a positive and a negative coefficient (`∃ p q, 0 < ν p ∧ ν q < 0`). -/
theorem exists_noInteraction_solventFeasiblePath_over_curve {ι : Type*} [Fintype ι] {ν : ι → ℝ}
    (hpq : ∃ p q : ι, 0 < ν p ∧ ν q < 0) (n₀ : ℝ) (hn₀ : 0 < n₀) {δ : ℝ → ℝ × ℝ}
    (hδ_diff : DifferentiableOn ℝ δ (Icc 0 1))
    (hδ_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < (δ t).1 ∧ 0 < (δ t).2) {W : ℝ → ℝ → ℝ}
    (hW_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < W (δ t).1 (δ t).2)
    (hW_diff : DifferentiableOn ℝ (fun t ↦ W (δ t).1 (δ t).2) (Icc 0 1)) :
    ∃ γ : ℝ → ℝ × ℝ × ℝ × (ι → ℝ), IsSolventFeasiblePath false ν W γ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ((γ t).1, (γ t).2.1) = δ t ∧ (γ t).2.2.1 = n₀ := by
  obtain ⟨p, q, hp, hq⟩ := hpq
  have : Nonempty ι := ⟨p⟩
  let S : Set ℝ := {x : ℝ | ∀ i, 0 < 1 + x * ν i}
  let F : ℝ → ℝ := fun x ↦ log (activityQuotient (solventMoleFraction n₀ (fun i ↦ 1 + x * ν i)) ν)
  let F' : ℝ → ℝ := fun x ↦ (∑ i : ι, ν i ^ 2 / (1 + x * ν i)) -
    (∑ i : ι, ν i) ^ 2 / (n₀ + ∑ i : ι, (1 + x * ν i))
  have hF_deriv : ∀ x ∈ S, HasDerivAt F (F' x) x := fun x hx ↦ by
    have hN : n₀ + ∑ i : ι, (1 + x * ν i) ≠ 0 :=
      (add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (hx i).le)).ne'
    have hsum : HasDerivAt (fun t ↦ n₀ + ∑ i : ι, (1 + t * ν i)) (∑ i : ι, ν i) x :=
      (HasDerivAt.fun_sum fun i _ ↦ by
        simpa using ((hasDerivAt_id x).mul_const (ν i)).const_add 1).const_add n₀
    have hself := (hasDerivAt_const x (log n₀)).fun_sub (hsum.log hN)
    have hsub := (hasDerivAt_log_solvent_Q hn₀ (fun _ ↦ 1) ν hx).fun_sub hself
    refine (hsub.congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp only [F']; ring
    · filter_upwards [(isOpen_linear_pos_solvent ν).mem_nhds hx] with t ht
      have hNt : 0 < n₀ + ∑ i : ι, (1 + t * ν i) :=
        add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (ht i).le)
      have hs_eq : log (solventSelfFraction n₀ (fun i ↦ 1 + t * ν i)) =
          log n₀ - log (n₀ + ∑ i : ι, (1 + t * ν i)) := by
        rw [solventSelfFraction_def, moleCount_def, Real.log_div hn₀.ne' hNt.ne']
      rw [← hs_eq, Real.log_mul (solventSelfFraction_pos hn₀ ht).ne'
        (activityQuotient_pos (solventMoleFraction_pos hn₀ ht) ν).ne', add_sub_cancel_left]
  have hF_pos : ∀ x ∈ S, 0 < F' x := fun x hx ↦ by
    have hcs := sum_sq_div_sub_sq_sum_div_nonneg hx ν
    have hMp : 0 < ∑ i : ι, (1 + x * ν i) := Finset.sum_pos (fun i _ ↦ hx i) Finset.univ_nonempty
    by_cases hlam : ∑ i : ι, ν i = 0
    · have hp_term : 0 < ν p ^ 2 / (1 + x * ν p) := div_pos (sq_pos_of_ne_zero hp.ne') (hx p)
      have hsum_pos : 0 < ∑ i : ι, ν i ^ 2 / (1 + x * ν i) := lt_of_lt_of_le hp_term
        (Finset.single_le_sum (fun j _ ↦ div_nonneg (sq_nonneg _) (hx j).le) (Finset.mem_univ p))
      simpa [F', hlam] using hsum_pos
    · have hdiv_lt : (∑ i : ι, ν i) ^ 2 / (n₀ + ∑ i : ι, (1 + x * ν i)) <
          (∑ i : ι, ν i) ^ 2 / (∑ i : ι, (1 + x * ν i)) :=
        div_lt_div_of_pos_left (sq_pos_of_ne_zero hlam) hMp (by linarith)
      dsimp only [F']; linarith
  have hlo : ∀ y : ℝ, ∃ x₁ ∈ S, F x₁ ≤ y := fun y ↦ by
    obtain ⟨t, _, hpos, hle⟩ := exists_solvent_lower_bound hn₀ (μ := -ν) (neg_lt_zero.mpr hp) (-y)
    let m : ι → ℝ := fun i ↦ 1 + (-t) * ν i
    have hpos' (i) : 0 < m i := by simpa [m, neg_mul, mul_neg] using hpos i
    have hsum_nn : 0 ≤ ∑ i : ι, m i := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hpos' i).le
    have hself_nonpos : log (solventSelfFraction n₀ m) ≤ 0 := by
      rw [solventSelfFraction_def, moleCount_def]
      exact Real.log_nonpos (div_pos hn₀ (by linarith)).le
        ((div_le_one (by linarith)).mpr (by linarith))
    have hm_eq : (fun i ↦ 1 + t * (-ν) i) = m := funext fun i ↦ by simp only [m, Pi.neg_apply]; ring
    simp_rw [hm_eq, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hle
    refine ⟨-t, hpos', ?_⟩
    rw [show F (-t) = ∑ i : ι, ν i * log (solventMoleFraction n₀ m i) from
      log_activityQuotient (solventMoleFraction_pos hn₀ hpos') ν]
    linarith
  have hhi : ∀ y : ℝ, ∃ x₂ ∈ S, y ≤ F x₂ := fun y ↦ by
    obtain ⟨ξ, hpos, hle⟩ := solventLogQ_upper hn₀ hq y
    have hsum_nn : 0 ≤ ∑ i : ι, (1 + ξ * ν i) :=
      Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ (hpos i).le
    have hself_nonpos : log (solventSelfFraction n₀ (fun i ↦ 1 + ξ * ν i)) ≤ 0 := by
      rw [solventSelfFraction_def, moleCount_def]
      exact Real.log_nonpos (div_pos hn₀ (by linarith)).le
        ((div_le_one (by linarith)).mpr (by linarith))
    rw [solventLogQ, Real.log_mul (solventSelfFraction_pos hn₀ hpos).ne'
      (activityQuotient_pos (solventMoleFraction_pos hn₀ hpos) ν).ne'] at hle
    exact ⟨ξ, hpos, by dsimp only [F]; linarith⟩
  obtain ⟨g, hg_diff, hg_mem, hg_inv⟩ := exists_right_inverse_of_hasDerivAt_pos
    (isOpen_linear_pos_solvent ν) (convex_linear_pos_solvent ν) hF_deriv hF_pos hlo hhi
  let ξ : ℝ → ℝ := fun t ↦ g (log (W (δ t).1 (δ t).2))
  have hξ_diff : DifferentiableOn ℝ ξ (Icc 0 1) := fun t ht ↦
    (hg_diff _).comp_differentiableWithinAt t ((hW_diff t ht).log (hW_pos t ht).ne')
  refine ⟨fun t ↦ ((δ t).1, (δ t).2, n₀, fun i ↦ 1 + ξ t * ν i),
    (isSolventFeasiblePath_def false ν W _).mpr
      ⟨fun t ht ↦ (hδ_diff t ht).fst.prodMk ((hδ_diff t ht).snd.prodMk
        ((differentiableWithinAt_const n₀).prodMk
          (differentiableWithinAt_pi.mpr fun i ↦ (differentiableWithinAt_const 1).add
            ((hξ_diff t ht).mul_const (ν i))))),
       fun t ht ↦ ⟨(hδ_pos t ht).1, (hδ_pos t ht).2, hn₀, hg_mem _⟩, fun _ _ ↦ rfl,
       fun t ht ↦ ⟨derivWithin ξ (Icc 0 1) t, fun i ↦ ((hasDerivWithinAt_const t (Icc 0 1) 1).add
        ((hξ_diff t ht).hasDerivWithinAt.mul_const (ν i))).congr_deriv (by ring)
        |>.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩,
       fun t ht ↦ ?_⟩, fun _ _ ↦ ⟨Prod.eta _, rfl⟩⟩
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
  have hpos_val : 0 < activityQuotient (solventMoleFraction n₀ (fun i ↦ 1 + ξ t * ν i)) ν :=
    activityQuotient_pos (solventMoleFraction_pos hn₀ (hg_mem _)) ν
  have hexp := congrArg exp (by simpa only [F] using hg_inv (log (W (δ t).1 (δ t).2)))
  rwa [Real.exp_log hpos_val, Real.exp_log (hW_pos t ht), eq_comm] at hexp

/-- Sharpness of `exists_solventFeasiblePath_over_curve`: when all `ν i ≥ 0`, the fixed-solvent
activity quotient never exceeds `1`. -/
theorem solventActivityQuotient_le_one_of_nonneg {ι : Type*} [Fintype ι] {n₀ : ℝ} (hn₀ : 0 < n₀)
    {m ν : ι → ℝ} (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 ≤ ν i) :
    solventSelfFraction n₀ m * activityQuotient (solventMoleFraction n₀ m) ν ≤ 1 := by
  have hN : 0 < n₀ + moleCount m := by
    rw [moleCount_def]; exact add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (hm i).le)
  have hself : solventSelfFraction n₀ m ≤ 1 := by
    rw [solventSelfFraction_def, div_le_one hN, moleCount_def]
    linarith [Finset.sum_nonneg (f := m) (s := Finset.univ) fun i _ ↦ (hm i).le]
  have hact : activityQuotient (solventMoleFraction n₀ m) ν ≤ 1 := by
    rw [activityQuotient_def]
    refine (Finset.prod_induction (fun i ↦ solventMoleFraction n₀ m i ^ ν i)
      (fun x ↦ 0 ≤ x ∧ x ≤ 1) (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
        ⟨mul_nonneg ha0 hb0, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ?_).2
    refine ⟨(Real.rpow_pos_of_pos (solventMoleFraction_pos hn₀ hm i) _).le,
      Real.rpow_le_one (solventMoleFraction_pos hn₀ hm i).le ?_ (hν i)⟩
    rw [solventMoleFraction_def, div_le_one hN, moleCount_def]
    linarith [Finset.single_le_sum (fun j _ ↦ (hm j).le) (Finset.mem_univ i)]
  nlinarith [activityQuotient_pos (solventMoleFraction_pos hn₀ hm) ν]

/-- Sharpness of `exists_noInteraction_solventFeasiblePath_over_curve`: when all `ν i ≥ 0`,
`W ≤ 1` (`< 1` if some `ν p > 0`). -/
theorem noInteraction_activityQuotient_le_one_of_nonneg {ι : Type*} [Fintype ι] {n₀ : ℝ}
    (hn₀ : 0 < n₀) {m ν : ι → ℝ} (hm : ∀ i, 0 < m i) (hν : ∀ i, 0 ≤ ν i) :
    activityQuotient (solventMoleFraction n₀ m) ν ≤ 1 := by
  have hN : 0 < n₀ + moleCount m := by
    rw [moleCount_def]; exact add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (hm i).le)
  rw [activityQuotient_def]
  refine (Finset.prod_induction (fun i ↦ solventMoleFraction n₀ m i ^ ν i)
    (fun x ↦ 0 ≤ x ∧ x ≤ 1) (fun _ _ ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ ↦
      ⟨mul_nonneg ha0 hb0, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩ fun i _ ↦ ?_).2
  refine ⟨(Real.rpow_pos_of_pos (solventMoleFraction_pos hn₀ hm i) _).le,
    Real.rpow_le_one (solventMoleFraction_pos hn₀ hm i).le ?_ (hν i)⟩
  rw [solventMoleFraction_def, div_le_one hN, moleCount_def]
  linarith [Finset.single_le_sum (fun j _ ↦ (hm j).le) (Finset.mem_univ i)]

/-- Sharpness of `exists_noInteraction_solventFeasiblePath_over_curve`: when `∀ i, ν i ≤ 0` and
`∃ q, ν q < 0`, `1 < W` everywhere (so `W ≤ 1` is unreachable for any `n₀ > 0`). -/
theorem noInteraction_activityQuotient_gt_one_of_nonpos {ι : Type*} [Fintype ι] {n₀ : ℝ}
    (hn₀ : 0 < n₀) {m ν : ι → ℝ} (hm : ∀ i, 0 < m i) (hν : ∀ i, ν i ≤ 0)
    (hq : ∃ q : ι, ν q < 0) : 1 < activityQuotient (solventMoleFraction n₀ m) ν := by
  obtain ⟨q, hq_neg⟩ := hq
  have : Nonempty ι := ⟨q⟩
  have hN : 0 < n₀ + moleCount m := by
    rw [moleCount_def]; exact add_pos_of_pos_of_nonneg hn₀ (Finset.sum_nonneg fun i _ ↦ (hm i).le)
  have hx_lt (i : ι) : solventMoleFraction n₀ m i < 1 := by
    rw [solventMoleFraction_def, div_lt_one hN, moleCount_def]
    linarith [Finset.single_le_sum (fun j _ ↦ (hm j).le) (Finset.mem_univ i)]
  have hlog_pos : 0 < log (activityQuotient (solventMoleFraction n₀ m) ν) := by
    rw [log_activityQuotient (solventMoleFraction_pos hn₀ hm) ν]
    have hnonneg : ∀ i : ι, 0 ≤ ν i * log (solventMoleFraction n₀ m i) := fun i ↦
      mul_nonneg_of_nonpos_of_nonpos (hν i)
        (Real.log_neg (solventMoleFraction_pos hn₀ hm i) (hx_lt i)).le
    have hq_pos : 0 < ν q * log (solventMoleFraction n₀ m q) :=
      mul_pos_of_neg_of_neg hq_neg (Real.log_neg (solventMoleFraction_pos hn₀ hm q) (hx_lt q))
    exact lt_of_lt_of_le hq_pos (Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ q))
  rwa [← Real.exp_log (activityQuotient_pos (solventMoleFraction_pos hn₀ hm) ν),
    Real.one_lt_exp_iff]

end FixedSolventPathExistence

end Papers.arxiv_2209_12363
