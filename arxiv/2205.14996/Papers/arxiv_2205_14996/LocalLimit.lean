module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaki Bhattacharya, Stanislav Volkov,
   "Recurrence and transience of Rademacher series", arXiv:2205.14996,
   https://arxiv.org/abs/2205.14996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Papers.arxiv_2205_14996.Basic

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Rosenthal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Local Limit Estimates and Two-Scale Diophantine Density for Rademacher Sums

This module establishes the local central limit, modular residue, and two-scale Diophantine
density estimates used in Sections 3 and 4 of Bhattacharya and Volkov (`arXiv:2205.14996`):

1. **Local central limit lower bound** (Section 3, Lemma `lemLD`;
   `localLimitConst`, `exists_const_prob_srw_eq_ge`): there exists a universal constant $c_1 > 0$
   such that for all sufficiently large $m \in \mathbb{N}$ and all $z \in \mathbb{Z}$ with
   $|z| \le 2\sqrt{m}$ and $m + z$ even, $\mathbb{P}(T_m = z) \ge c_1 / \sqrt{m}$ for a simple
   symmetric random walk $T_m$.
2. **Modular residue lower bound** (Section 3, Corollary `cordiv`; `prob_srw_sub_modEq_ge`):
   when $k^2 \le m$, $u \in \mathbb{Z}$, and either $k$ is odd or both $k$ and $m - u$ are even,
   $\mathbb{P}(k \mid (T_m - u)) \ge c_1 / (2k)$ for all sufficiently large $k$.
3. **Two-scale Rademacher lattice coverage** (Section 4, Lemma `lem:dense`;
   `prob_twoScaleRademacher_eq_ge`): for large even $k$ and $n = k^2$, the two-scale sum
   $T = (k - 1)\sum_{i=1}^n X_i + k\sum_{i=1}^n Y_i$ satisfies
   $\mathbb{P}(T = j) \ge c_1^2 / (4n)$ for every even $j \in [-n, n]$.
4. **Logarithmic boundary-block interval concentration** (Section 4, Corollary `cor:dense`;
   `prob_logBoundaryBlock_mem_Icc_ge`): for $a_i = c \ln i$ ($\gamma = e^{1/c} > 1$) and
   $\varepsilon = 2 c k^4 / \gamma^{k-1}$, the boundary block sum $\Sigma_3$ satisfies
   $\mathbb{P}(\Sigma_3 \in [j - \varepsilon, j + \varepsilon]) \ge c_1^2 / (4k^2)$ for every
   even $j \in [-k^2, k^2]$ and all sufficiently large even $k$.

## Main declarations

- `Papers.arxiv_2205_14996.localLimitConst`: explicit positive universal constant $c_1 > 0$ for
  Lemma `lemLD`.
- `Papers.arxiv_2205_14996.prob_srw_eq_choose_div_pow`: exact binomial distribution of a simple
  symmetric random walk at step $m$.
- `Papers.arxiv_2205_14996.exists_const_prob_srw_eq_ge`: local lower bound
  $\mathbb{P}(T_m = z) \ge c_1 / \sqrt{m}$ (Lemma `lemLD`).
- `Papers.arxiv_2205_14996.prob_srw_sub_modEq_ge`: modular lower bound
  $\mathbb{P}(k \mid (T_m - u)) \ge c_1 / (2k)$ (Corollary `cordiv`).
- `Papers.arxiv_2205_14996.prob_twoScaleRademacher_eq_ge`: two-scale Rademacher lower bound
  $\mathbb{P}(T = j) \ge c_1^2 / (4k^2)$ (Lemma `lem:dense`).
- `Papers.arxiv_2205_14996.prob_logBoundaryBlock_mem_Icc_ge`: boundary-block interval
  concentration for logarithmic step sizes (Corollary `cor:dense`).
- `Papers.arxiv_2205_14996.exists_log_div_three_bounds_of_div_log_sub_two`: exponential block-sum
  growth reduction from `(k : ℝ) / Real.log k - 2 ≤ k - k'` to `Real.log k / 3 ≤ k - k'` for
  Theorem 5 (`th:logint`).

## Source correspondence

- `main.tex` (`arXiv:2205.14996`, Sections 3–4):
  - Lemma `lemLD` (Section 3): `localLimitConst`, `exists_const_prob_srw_eq_ge`.
  - Corollary `cordiv` (Section 3): `prob_srw_sub_modEq_ge`.
  - Lemma `lem:dense` (Section 4): `prob_twoScaleRademacher_eq_ge`.
  - Corollary `cor:dense` (Section 4): `prob_logBoundaryBlock_mem_Icc_ge`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_14996

section LocalLimit

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Explicit universal constant $c_1 = e^{-144} / 4 > 0$ for the local central limit lower bound
in Lemma `lemLD`. -/
noncomputable def localLimitConst : ℝ := Real.exp (-144) / 4

/-- Positivity of `localLimitConst`. -/
theorem localLimitConst_pos : 0 < localLimitConst := by
  unfold localLimitConst
  positivity

private lemma measureReal_mono_ae_of_finite {μ : Measure Ω} [IsFiniteMeasure μ] {s t : Set Ω}
    (hst : ∀ᵐ ω ∂μ, ω ∈ s → ω ∈ t) : μ.real s ≤ μ.real t :=
  ENNReal.toReal_mono (measure_ne_top μ t) (measure_mono_ae hst)

private def stepOfBool : Bool → ℤ
  | true => 1
  | false => -1

private def boolWordSum {m : ℕ} (y : Fin m → Bool) : ℤ :=
  ∑ j : Fin m, stepOfBool (y j)

private lemma boolWordSum_eq_two_mul_card_sub {m : ℕ} (y : Fin m → Bool) :
    boolWordSum y = 2 * ((Finset.univ.filter fun j : Fin m ↦ y j = true).card : ℤ) - (m : ℤ) := by
  classical
  have hterm : ∀ j : Fin m, stepOfBool (y j) = (if y j = true then 2 else 0) - 1 := by
    intro j; cases y j <;> decide
  simp_rw [boolWordSum, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter]
  simp [Finset.sum_const, mul_comm]

private lemma card_boolWordSum_eq {m w : ℕ} (hw : w ≤ m) :
    #{y : Fin m → Bool | boolWordSum y = 2 * (w : ℤ) - (m : ℤ)} = m.choose w := by
  have _ := hw
  classical
  let lhs : Finset (Fin m → Bool) :=
    Finset.univ.filter fun y ↦ boolWordSum y = 2 * (w : ℤ) - (m : ℤ)
  let rhs : Finset (Finset (Fin m)) := (Finset.univ : Finset (Fin m)).powersetCard w
  have hbij : lhs.card = rhs.card := by
    refine Finset.card_bij (fun y _ ↦ Finset.univ.filter fun j : Fin m ↦ y j = true) ?_ ?_ ?_
    · intro y hy
      simp only [lhs, Finset.mem_filter, Finset.mem_univ, true_and, boolWordSum_eq_two_mul_card_sub]
        at hy
      have hcard : (Finset.univ.filter fun j : Fin m ↦ y j = true).card = w := by omega
      simp [rhs, Finset.mem_powersetCard, hcard]
    · intro y₁ _ y₂ _ heq
      ext j
      have hmem : j ∈ Finset.univ.filter (fun i : Fin m ↦ y₁ i = true) ↔
          j ∈ Finset.univ.filter (fun i : Fin m ↦ y₂ i = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      cases hy1 : y₁ j <;> cases hy2 : y₂ j <;> simp_all
    · intro s hs
      simp only [rhs, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
      let y : Fin m → Bool := fun j ↦ decide (j ∈ s)
      have hfilt : (Finset.univ.filter fun j : Fin m ↦ y j = true) = s := by
        ext j; simp [y]
      refine ⟨y, ?_, hfilt⟩
      simp only [lhs, Finset.mem_filter, Finset.mem_univ, true_and,
        boolWordSum_eq_two_mul_card_sub, hfilt, hs]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma rademacherSeq_prefix_eq_real {m : ℕ} (y : Fin m → Bool) :
    (rademacherSeqMeasure ℕ).real
        {ξ : RademacherSeq ℕ | ∀ j : Fin m, ξ j.1 = (stepOfBool (y j) : ℝ)} =
      (1 / 2 : ℝ) ^ m := by
  let e : Fin m → ℕ := Fin.val
  let S_pref : Set (Fin m → ℝ) := {w | ∀ j : Fin m, w j = (stepOfBool (y j) : ℝ)}
  have hS_pref : MeasurableSet S_pref := by
    have heq : S_pref = ⋂ j : Fin m, {w : Fin m → ℝ | w j = (stepOfBool (y j) : ℝ)} := by
      ext w; simp [S_pref]
    rw [heq]; exact MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_pi_apply j) measurable_const
  have hpre : {ξ : RademacherSeq ℕ | ∀ j : Fin m, ξ j.1 = (stepOfBool (y j) : ℝ)} =
      (fun ξ : RademacherSeq ℕ ↦ fun j : Fin m ↦ ξ (e j)) ⁻¹' S_pref := by
    ext ξ; simp [S_pref, e]
  rw [hpre, Measure.real, ← Measure.map_apply
    (Measurable.of_eval fun j ↦ measurable_pi_apply (e j)) hS_pref]
  have hmap_pref :
      (rademacherSeqMeasure ℕ).map (fun ξ : RademacherSeq ℕ ↦ fun j : Fin m ↦ ξ (e j)) =
      Measure.pi fun _ : Fin m ↦ TauCeti.Probability.rademacherMeasure := by
    have hind : iIndepFun (fun j : Fin m ↦ fun ξ : RademacherSeq ℕ ↦ ξ (e j))
        (rademacherSeqMeasure ℕ) :=
      (isRademacherSeq_eval.2.1 : iIndepFun _ _).precomp Fin.val_injective
    rw [ProbabilityTheory.iIndepFun.map_fun_eq_infinitePi_map
        (fun j ↦ measurable_pi_apply (e j)) hind,
      Measure.infinitePi_eq_pi]
    simp_rw [isRademacherSeq_eval.2.2]
  have hsingleton : S_pref = {fun j : Fin m ↦ (stepOfBool (y j) : ℝ)} := by
    ext w; simp [S_pref, funext_iff]
  rw [hmap_pref, hsingleton, Measure.pi_singleton, ENNReal.toReal_prod]
  have hterm : ∀ j : Fin m,
      (TauCeti.Probability.rademacherMeasure {(stepOfBool (y j) : ℝ)}).toReal = 1 / 2 := fun j ↦ by
    cases y j <;> simp [stepOfBool, TauCeti.Probability.rademacherMeasure_singleton]
  simp_rw [hterm]
  simp

/-- Exact binomial formula for a simple symmetric random walk at step `m`:
if `w ≤ m`, then
`P.real {ω | aWalk (fun _ ↦ 1) X m ω = 2 * (w : ℤ) - m} = m.choose w * (1 / 2) ^ m`. -/
theorem prob_srw_eq_choose_div_pow {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {m w : ℕ} (hw : w ≤ m) :
    P.real {ω | aWalk (fun _ ↦ 1) X m ω = ((2 * (w : ℤ) - (m : ℤ) : ℤ) : ℝ)} =
      (m.choose w : ℝ) * (1 / 2 : ℝ) ^ m := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let X₀ : ℕ → RademacherSeq ℕ → ℝ := fun k ξ ↦ ξ k
  let E₀ : Set (RademacherSeq ℕ) :=
    {ξ | aWalk (fun _ ↦ 1) X₀ m ξ = ((2 * (w : ℤ) - (m : ℤ) : ℤ) : ℝ)}
  have hE₀_meas : MeasurableSet E₀ :=
    measurableSet_eq_fun (measurable_aWalk _ (fun k ↦ measurable_pi_apply k) m) measurable_const
  have hpre : {ω | aWalk (fun _ ↦ 1) X m ω = ((2 * (w : ℤ) - (m : ℤ) : ℤ) : ℝ)} =
      (fun ω k ↦ X k ω) ⁻¹' E₀ := rfl
  have hlaw_eq : P.real ((fun ω k ↦ X k ω) ⁻¹' E₀) = (rademacherSeqMeasure ℕ).real E₀ :=
    hX.hasLaw_rademacherSeq.measureReal_eq hE₀_meas
  rw [hpre, hlaw_eq]
  let cyl : (Fin m → Bool) → Set (RademacherSeq ℕ) :=
    fun y ↦ {ξ | ∀ j : Fin m, ξ j.1 = (stepOfBool (y j) : ℝ)}
  have hcyl_meas : ∀ y, MeasurableSet (cyl y) := fun y ↦ by
    have heq : cyl y = ⋂ j : Fin m, {ξ : RademacherSeq ℕ | ξ j.1 = (stepOfBool (y j) : ℝ)} := by
      ext ξ; simp [cyl]
    rw [heq]; exact MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun (measurable_pi_apply j.1) measurable_const
  let F_fin : Finset (Fin m → Bool) :=
    Finset.univ.filter fun y ↦ boolWordSum y = 2 * (w : ℤ) - (m : ℤ)
  have h_ae_pm : ∀ᵐ ξ ∂(rademacherSeqMeasure ℕ), ∀ j : Fin m, ξ j.1 = 1 ∨ ξ j.1 = -1 :=
    ae_all_iff.mpr fun j ↦ isRademacherSeq_eval.ae_eq_one_or_neg_one j.1
  have h_ae_eq : (rademacherSeqMeasure ℕ).real E₀ =
      (rademacherSeqMeasure ℕ).real (⋃ y ∈ F_fin, cyl y) := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_)
    filter_upwards [h_ae_pm] with ξ hξ
    simp only [E₀, F_fin, cyl, aWalk_def, one_mul, Set.mem_ofPred_eq, X₀, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
    let y₀ : Fin m → Bool := fun j ↦ decide (ξ j.1 = 1)
    have hy₀ : ∀ j : Fin m, ξ j.1 = (stepOfBool (y₀ j) : ℝ) := fun j ↦ by
      rcases hξ j with h1 | hm1
      · norm_num [y₀, stepOfBool, h1]
      · norm_num [y₀, stepOfBool, hm1]
    have hsum_y₀ : ∑ k ∈ Finset.range m, ξ k = (boolWordSum y₀ : ℝ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      simp only [boolWordSum, Int.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hy₀ j
    constructor
    · intro hsum
      rw [hsum_y₀] at hsum
      exact ⟨y₀, Int.cast_injective hsum, hy₀⟩
    · rintro ⟨y, hy_sum, hy_coord⟩
      have hy_eq : y = y₀ := by
        ext j
        have hc : (stepOfBool (y j) : ℝ) = (stepOfBool (y₀ j) : ℝ) :=
          (hy_coord j).symm.trans (hy₀ j)
        cases h1 : y j <;> cases h2 : y₀ j
        · rfl
        · rw [h1, h2] at hc; norm_num [stepOfBool] at hc
        · rw [h1, h2] at hc; norm_num [stepOfBool] at hc
        · rfl
      rw [hsum_y₀, ← hy_eq, hy_sum]
  rw [h_ae_eq, measureReal_biUnion_finset]
  · rw [Finset.sum_congr rfl fun y _ ↦ rademacherSeq_prefix_eq_real y,
      Finset.sum_const, nsmul_eq_mul, card_boolWordSum_eq hw]
  · intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ξ h1 h2
    apply hne; ext j
    have hc : (stepOfBool (y₁ j) : ℝ) = (stepOfBool (y₂ j) : ℝ) := (h1 j).symm.trans (h2 j)
    cases c1 : y₁ j <;> cases c2 : y₂ j
    · rfl
    · rw [c1, c2] at hc; norm_num [stepOfBool] at hc
    · rw [c1, c2] at hc; norm_num [stepOfBool] at hc
    · rfl
  · intro y _; exact hcyl_meas y

private lemma choose_shift_ratio_ge {m k d : ℕ} (hk : 2 * k ≤ m) (hd : 2 * d ≤ k) :
    (1 - 2 * (d : ℝ) / (k : ℝ)) ^ d * (m.choose k : ℝ) ≤ (m.choose (k + d) : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hd0 : d = 0 := by omega
    subst hd0
    simp
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hprod_id : ∀ r ≤ d,
      (∏ j ∈ Finset.range r, (k + 1 + j)) * m.choose (k + r) =
        (∏ j ∈ Finset.range r, (m - k - j)) * m.choose k := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ihr =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        have hstep : m.choose (k + r + 1) * (k + r + 1) = m.choose (k + r) * (m - (k + r)) :=
          Nat.choose_succ_right_eq m (k + r)
        have hsub : m - (k + r) = m - k - r := by omega
        rw [hsub] at hstep
        calc ((∏ j ∈ Finset.range r, (k + 1 + j)) * (k + 1 + r)) * m.choose (k + (r + 1))
            = (∏ j ∈ Finset.range r, (k + 1 + j)) * (m.choose (k + r + 1) * (k + r + 1)) := by
                ring_nf
          _ = (∏ j ∈ Finset.range r, (k + 1 + j)) * (m.choose (k + r) * (m - k - r)) := by
                rw [hstep]
          _ = (m - k - r) * ((∏ j ∈ Finset.range r, (k + 1 + j)) * m.choose (k + r)) := by
                ring
          _ = (m - k - r) * ((∏ j ∈ Finset.range r, (m - k - j)) * m.choose k) := by
                rw [ihr (Nat.le_of_succ_le hr)]
          _ = (∏ j ∈ Finset.range r, (m - k - j)) * (m - k - r) * m.choose k := by
                ring
  have hprod_real :
      (∏ j ∈ Finset.range d, ((k : ℝ) + 1 + j)) * (m.choose (k + d) : ℝ) =
        (∏ j ∈ Finset.range d, ((m - k - j : ℕ) : ℝ)) * (m.choose k : ℝ) := by
    exact_mod_cast hprod_id d le_rfl
  have hden_pos : 0 < ∏ j ∈ Finset.range d, ((k : ℝ) + 1 + j) :=
    Finset.prod_pos fun j _ ↦ by positivity
  have hratio_term : ∀ j ∈ Finset.range d,
      1 - 2 * (d : ℝ) / (k : ℝ) ≤ ((m - k - j : ℕ) : ℝ) / ((k : ℝ) + 1 + j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hj_le : j + 1 ≤ d := hj
    have hmk_ge : k - j ≤ m - k - j := by omega
    have hkj_le : j ≤ k := by omega
    have hnum_ge : (k : ℝ) - (j : ℝ) ≤ ((m - k - j : ℕ) : ℝ) := by
      have : ((k - j : ℕ) : ℝ) ≤ ((m - k - j : ℕ) : ℝ) := Nat.cast_le.mpr hmk_ge
      rwa [Nat.cast_sub hkj_le] at this
    have hden_j : 0 < (k : ℝ) + 1 + j := by positivity
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    rw [le_div_iff₀ hden_j]
    have hmul : 2 * (j : ℝ) + 1 ≤ (2 * (d : ℝ) / (k : ℝ)) * ((k : ℝ) + 1 + j) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_r]
      exact_mod_cast
        Nat.mul_le_mul (show 2 * j + 1 ≤ 2 * d by omega) (show k ≤ k + 1 + j by omega)
    have hexp : (1 - 2 * (d : ℝ) / (k : ℝ)) * ((k : ℝ) + 1 + j) =
        (k : ℝ) + 1 + j - (2 * (d : ℝ) / (k : ℝ)) * ((k : ℝ) + 1 + j) := by ring
    linarith
  have hnonneg : ∀ j ∈ Finset.range d, 0 ≤ 1 - 2 * (d : ℝ) / (k : ℝ) := by
    intro j _
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hd_r : 2 * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hd
    rw [sub_nonneg, div_le_one hk_r]
    exact hd_r
  have hprod_le := Finset.prod_le_prod₀ hnonneg hratio_term
  rw [Finset.prod_const, Finset.card_range, Finset.prod_div_distrib] at hprod_le
  have hmul_le := mul_le_mul_of_nonneg_right hprod_le (Nat.cast_nonneg (m.choose k))
  rw [div_mul_eq_mul_div, ← hprod_real, mul_div_cancel_left₀ _ hden_pos.ne'] at hmul_le
  exact hmul_le

private lemma one_sub_pow_ge_exp_neg_twelve_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 11 / 12) (d : ℕ) :
    Real.exp (-12 * (d : ℝ) * x) ≤ (1 - x) ^ d := by
  have h1x_pos : 0 < 1 - x := by linarith
  have hexp1 : Real.exp (-12 * x) ≤ 1 - x := by
    have h_lin := Real.add_one_le_exp (x / (1 - x))
    have h_eq : x / (1 - x) + 1 = (1 - x)⁻¹ := by field_simp; ring
    rw [h_eq] at h_lin
    have h_le12x : x / (1 - x) ≤ 12 * x := by
      rw [div_le_iff₀ h1x_pos]
      nlinarith
    have h_exp_le : (1 - x)⁻¹ ≤ Real.exp (12 * x) :=
      h_lin.trans (Real.exp_le_exp.mpr h_le12x)
    have h_inv := inv_anti₀ (inv_pos.mpr h1x_pos) h_exp_le
    have h_neg : -(12 * x) = -12 * x := by ring
    rwa [inv_inv, ← Real.exp_neg, h_neg] at h_inv
  calc Real.exp (-12 * (d : ℝ) * x)
      = Real.exp ((d : ℝ) * (-12 * x)) := by ring_nf
    _ = (Real.exp (-12 * x)) ^ d := by rw [Real.exp_nat_mul]
    _ ≤ (1 - x) ^ d := pow_le_pow_left₀ (Real.exp_nonneg _) hexp1 d

/-- **Lemma 3 (`lemLD`)** (Section 3): for all `m ≥ 25` and all integers `z` with `|z| ≤ 2 * √m`
and `Even (m + z)`, a simple symmetric random walk `T_m = aWalk (fun _ ↦ 1) X m` satisfies
`P.real {ω | T_m ω = z} ≥ localLimitConst / √m`. -/
theorem exists_const_prob_srw_eq_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {m : ℕ} (hm : 25 ≤ m) {z : ℤ}
    (hz_bound : |(z : ℝ)| ≤ 2 * Real.sqrt m) (hz_par : Even ((m : ℤ) + z)) :
    localLimitConst / Real.sqrt m ≤ P.real {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)} := by
  suffices h_nonneg : ∀ (Y : ℕ → Ω → ℝ), IsRademacherSeq Y P → ∀ z' : ℤ, 0 ≤ z' →
      |(z' : ℝ)| ≤ 2 * Real.sqrt m → Even ((m : ℤ) + z') →
      localLimitConst / Real.sqrt m ≤ P.real {ω | aWalk (fun _ ↦ 1) Y m ω = (z' : ℝ)} by
    rcases le_total 0 z with hz0 | hz0
    · exact h_nonneg X hX z hz0 hz_bound hz_par
    · have hneg_par : Even ((m : ℤ) + -z) := by
        obtain ⟨t, ht⟩ := hz_par
        exact ⟨t - z, by omega⟩
      have hneg_bound : |((-z : ℤ) : ℝ)| ≤ 2 * Real.sqrt m := by
        rw [Int.cast_neg, abs_neg]; exact hz_bound
      have hres := h_nonneg (fun k ω ↦ -X k ω) hX.neg (-z) (by omega) hneg_bound hneg_par
      have heq_set : {ω | aWalk (fun _ ↦ 1) (fun k ω ↦ -X k ω) m ω = ((-z : ℤ) : ℝ)} =
          {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, aWalk_def, one_mul, mul_neg, Finset.sum_neg_distrib,
          Int.cast_neg, neg_inj]
      rwa [heq_set] at hres
  intro Y hY z' hz'_nonneg hz'_bound hz'_par
  obtain ⟨t, ht⟩ := hz'_par
  have hm_pos : (0 : ℝ) < m := by positivity
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm_pos
  have hz'_nonneg_r : (0 : ℝ) ≤ (z' : ℝ) := by exact_mod_cast hz'_nonneg
  have hz'_le_m : z' ≤ (m : ℤ) := by
    have h1 : (z' : ℝ) ≤ 2 * Real.sqrt m := le_trans (le_abs_self _) hz'_bound
    have hsq : (z' : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
      have hsq1 : (z' : ℝ) ^ 2 ≤ (2 * Real.sqrt m) ^ 2 :=
        pow_le_pow_left₀ hz'_nonneg_r h1 2
      rw [mul_pow, Real.sq_sqrt hm_pos.le] at hsq1
      have hm25 : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    have hle_r : (z' : ℝ) ≤ (m : ℝ) := by nlinarith
    exact Int.cast_le.mp hle_r
  let w : ℕ := ((m : ℤ) + z').toNat / 2
  have hw_eq : 2 * (w : ℤ) = (m : ℤ) + z' := by
    dsimp [w]; omega
  have hw_le_m : w ≤ m := by omega
  rw [show (z' : ℝ) = ((2 * (w : ℤ) - (m : ℤ) : ℤ) : ℝ) by congr 1; omega]
  rw [prob_srw_eq_choose_div_pow hY hw_le_m]
  let k : ℕ := m / 2
  have hk_pos : 0 < k := by omega
  have h2k_le : 2 * k ≤ m := by omega
  have hm_le_2k1 : m ≤ 2 * k + 1 := by omega
  let d : ℕ := w - k
  have hw_eq_kd : w = k + d := by omega
  have hd_real : (d : ℝ) ≤ Real.sqrt m + 1 / 2 := by
    have h1_z : 2 * (d : ℤ) - 1 ≤ z' := by dsimp [d, w, k] at *; omega
    have h1 : (2 * (d : ℤ) - 1 : ℝ) ≤ (z' : ℝ) := by exact_mod_cast h1_z
    push_cast at h1
    have h2 : (z' : ℝ) ≤ 2 * Real.sqrt m := le_trans (le_abs_self _) hz'_bound
    linarith
  have hm_real : (25 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsqrt_ge5 : 5 ≤ Real.sqrt m := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsqrt_sq : Real.sqrt m ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
  have h2d_le_k : 2 * d ≤ k := by
    have hk_r : (m : ℝ) - 1 ≤ 2 * (k : ℝ) :=
      by exact_mod_cast (by omega : (m : ℤ) - 1 ≤ 2 * (k : ℤ))
    have h_quad : 2 * (d : ℝ) ≤ (k : ℝ) := by nlinarith [hsqrt_sq, sq_nonneg (Real.sqrt m - 5)]
    exact_mod_cast h_quad
  have hchoose_ratio := choose_shift_ratio_ge h2k_le h2d_le_k
  rw [← hw_eq_kd] at hchoose_ratio
  have hexp_bound : Real.exp (-144) ≤ (1 - 2 * (d : ℝ) / (k : ℝ)) ^ d := by
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hx0 : 0 ≤ 2 * (d : ℝ) / (k : ℝ) := by positivity
    have hx1 : 2 * (d : ℝ) / (k : ℝ) ≤ 11 / 12 := by
      rw [div_le_div_iff₀ hk_r (by norm_num : (0 : ℝ) < 12)]
      have hk_r2 : (m : ℝ) - 1 ≤ 2 * (k : ℝ) :=
        by exact_mod_cast (by omega : (m : ℤ) - 1 ≤ 2 * (k : ℤ))
      nlinarith [hsqrt_sq, sq_nonneg (Real.sqrt m - 5)]
    have h1 := one_sub_pow_ge_exp_neg_twelve_mul hx0 hx1 d
    have h_exp_arg : -144 ≤ -12 * (d : ℝ) * (2 * (d : ℝ) / (k : ℝ)) := by
      have h_mul : -12 * (d : ℝ) * (2 * (d : ℝ) / (k : ℝ)) = -(24 * (d : ℝ) ^ 2 / (k : ℝ)) := by
        ring
      rw [h_mul, neg_le_neg_iff, div_le_iff₀ hk_r]
      have hk_m : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show m ≤ 3 * k by omega)
      have hd_sq : (d : ℝ) ^ 2 ≤ 2 * (m : ℝ) := by nlinarith [hsqrt_sq]
      nlinarith
    exact (Real.exp_le_exp.mpr h_exp_arg).trans h1
  have hcb_ge : 1 / (4 * Real.sqrt m) ≤ (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m := by
    have hchoose_ge : (Nat.centralBinom k : ℝ) ≤ (m.choose k : ℝ) :=
      Nat.cast_le.mpr (Nat.choose_le_choose k h2k_le)
    have hpow_le : (2 : ℝ) ^ m ≤ 2 * (4 : ℝ) ^ k := by
      calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (2 * k + 1) :=
            pow_le_pow_right₀ (by norm_num) hm_le_2k1
        _ = 2 * ((2 : ℝ) ^ 2) ^ k := by rw [pow_succ', pow_mul]
        _ = 2 * (4 : ℝ) ^ k := by norm_num
    have hwallis := Real.inv_two_mul_sqrt_le_centralBinomHalf hk_pos
    rw [Real.centralBinomHalf_def] at hwallis
    have hsqrt_k_le : Real.sqrt k ≤ Real.sqrt m :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega : k ≤ m))
    have hsqrt_k_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos)
    calc 1 / (4 * Real.sqrt m)
        ≤ 1 / (4 * Real.sqrt k) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
      _ = (1 / 2) * (1 / (2 * Real.sqrt k)) := by ring
      _ ≤ (1 / 2) * ((Nat.centralBinom k : ℝ) / 4 ^ k) :=
          mul_le_mul_of_nonneg_left hwallis (by norm_num)
      _ = (Nat.centralBinom k : ℝ) / (2 * 4 ^ k) := by ring
      _ ≤ (m.choose k : ℝ) / (2 ^ m) :=
          div_le_div₀ (Nat.cast_nonneg _) hchoose_ge (by positivity) hpow_le
      _ = (m.choose k : ℝ) * (1 / 2 : ℝ) ^ m := by
          rw [one_div, inv_pow, div_eq_mul_inv]
  have h1m_nonneg : 0 ≤ (1 - 2 * (d : ℝ) / (k : ℝ)) ^ d := by
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
    have hd_r : 2 * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2d_le_k
    exact pow_nonneg (sub_nonneg.mpr ((div_le_one hk_r).mpr hd_r)) d
  calc localLimitConst / Real.sqrt m
      = Real.exp (-144) * (1 / (4 * Real.sqrt m)) := by
          unfold localLimitConst; ring
    _ ≤ (1 - 2 * (d : ℝ) / (k : ℝ)) ^ d * ((m.choose k : ℝ) * (1 / 2 : ℝ) ^ m) :=
          mul_le_mul hexp_bound hcb_ge (by positivity) h1m_nonneg
    _ = ((1 - 2 * (d : ℝ) / (k : ℝ)) ^ d * (m.choose k : ℝ)) * (1 / 2 : ℝ) ^ m := by ring
    _ ≤ (m.choose w : ℝ) * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hchoose_ratio (by positivity)

private lemma exists_residue_in_Ico_of_odd {k : ℕ} (hk_odd : Odd k) (a u : ℤ) :
    ∃ j ∈ Finset.range k, (k : ℤ) ∣ (a + 2 * (j : ℤ) - u) := by
  have hk_pos : 0 < k := hk_odd.pos
  have : NeZero k := ⟨hk_pos.ne'⟩
  have hcop : Nat.Coprime 2 k := Nat.coprime_two_left.mpr hk_odd
  let f : Fin k → ZMod k := fun j ↦ (2 : ZMod k) * (j.1 : ZMod k)
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ h
    have hunit : IsUnit (2 : ZMod k) := (ZMod.isUnit_iff_coprime 2 k).mpr hcop
    have heq := hunit.mul_left_cancel h
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt j₁.2, ZMod.val_natCast_of_lt j₂.2] at hv
    exact Fin.ext hv
  have hf_surj : Function.Surjective f :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [ZMod.card]))).mp
      hf_inj
  obtain ⟨j, hj⟩ := hf_surj ((u - a : ℤ) : ZMod k)
  refine ⟨j.1, Finset.mem_range.mpr j.2, ?_⟩
  have hzero : ((a + 2 * (j.1 : ℤ) - u : ℤ) : ZMod k) = 0 := by
    push_cast
    change (a : ZMod k) + f j - (u : ZMod k) = 0
    rw [hj]
    push_cast
    ring
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ k).mp hzero

private lemma card_valid_residues_ge {m k : ℕ} (hk : 5 ≤ k) (hkm : k ^ 2 ≤ m) (u : ℤ)
    (hpar : Odd k ∨ (Even k ∧ Even ((m : ℤ) - u))) :
    ∃ S : Finset ℤ,
      (∀ z ∈ S, |(z : ℝ)| ≤ 2 * Real.sqrt m ∧ Even ((m : ℤ) + z) ∧ (k : ℤ) ∣ (z - u)) ∧
      Real.sqrt m / (2 * (k : ℝ)) ≤ (S.card : ℝ) := by
  classical
  let M : ℕ := Nat.floor (2 * Real.sqrt m)
  have hm_ge25 : 25 ≤ m := by nlinarith
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_gt : 2 * Real.sqrt m - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
  have hM_le : (M : ℝ) ≤ 2 * Real.sqrt m := Nat.floor_le (by positivity)
  have hM_ge_2k : 2 * k ≤ M := by
    have h1 : ((2 * k : ℕ) : ℝ) ≤ 2 * Real.sqrt m := by
      have : (k : ℝ) ≤ Real.sqrt m := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hkm)
      push_cast; linarith
    exact Nat.le_floor h1
  let q : ℕ := M / k
  have hq_ge : Real.sqrt m / (2 * (k : ℝ)) ≤ (q : ℝ) := by
    have hk_r : (0 : ℝ) < k := by positivity
    have hq_gt : (M : ℝ) / (k : ℝ) - 1 < (q : ℝ) := by
      have hmod := Nat.div_add_mod M k
      have hmod_lt : ((M % k : ℕ) : ℝ) < (k : ℝ) :=
        Nat.cast_lt.mpr (Nat.mod_lt M (by omega : 0 < k))
      have hM_eq : (M : ℝ) = (k : ℝ) * (q : ℝ) + ((M % k : ℕ) : ℝ) := by exact_mod_cast hmod.symm
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hk_r]
      nlinarith
    have h1 : 2 * Real.sqrt m - 1 - (k : ℝ) ≤ (q : ℝ) * (k : ℝ) := by
      have hM_gt : 2 * Real.sqrt m - 1 < (M : ℝ) := (Nat.sub_one_lt_floor _).trans_le le_rfl
      have hdiv_lt : (2 * Real.sqrt m - 1) / (k : ℝ) - 1 < (q : ℝ) := by
        have : (2 * Real.sqrt m - 1) / (k : ℝ) < (M : ℝ) / (k : ℝ) :=
          div_lt_div_of_pos_right hM_gt hk_r
        linarith
      have := (div_lt_iff₀ hk_r).mp (by linarith : (2 * Real.sqrt m - 1) / (k : ℝ) < (q : ℝ) + 1)
      linarith
    have h2 : (k : ℝ) ≤ Real.sqrt m := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg k)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hkm)
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rcases hpar with hk_odd | ⟨hk_even, hmu_even⟩
  · let r₀ : ℤ := (m % 2 : ℕ)
    let base : ℤ := -2 * ((M / 2 : ℕ) : ℤ) + r₀
    have hchoose_j : ∀ b : ℕ, ∃ j ∈ Finset.range k,
        (k : ℤ) ∣ (base + 2 * ((b * k : ℕ) : ℤ) + 2 * (j : ℤ) - u) :=
      fun b ↦ exists_residue_in_Ico_of_odd hk_odd _ u
    let z_fn : ℕ → ℤ := fun b ↦
      base + 2 * ((b * k : ℕ) : ℤ) + 2 * ((Classical.choose (hchoose_j b) : ℕ) : ℤ)
    have hz_inj : Function.Injective z_fn := by
      intro b₁ b₂ h
      have hj₁ : Classical.choose (hchoose_j b₁) < k :=
        Finset.mem_range.mp (Classical.choose_spec (hchoose_j b₁)).1
      have hj₂ : Classical.choose (hchoose_j b₂) < k :=
        Finset.mem_range.mp (Classical.choose_spec (hchoose_j b₂)).1
      dsimp [z_fn] at h
      have : b₁ * k + Classical.choose (hchoose_j b₁) =
          b₂ * k + Classical.choose (hchoose_j b₂) := by omega
      nlinarith
    refine ⟨(Finset.range q).image z_fn, ?_, ?_⟩
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_range] at hb
      have hj_spec := Classical.choose_spec (hchoose_j b)
      have hj_lt : Classical.choose (hchoose_j b) < k := Finset.mem_range.mp hj_spec.1
      have hbk_le : (b + 1) * k ≤ M := by
        calc (b + 1) * k ≤ q * k := Nat.mul_le_mul_right k hb
          _ ≤ M := Nat.div_mul_le_self M k
      have hbk_expand : b * k + k ≤ M := by
        have : (b + 1) * k = b * k + k := by ring
        omega
      have hM_div : 2 * (M / 2) ≤ M ∧ M ≤ 2 * (M / 2) + 1 := by omega
      have hz_range : -(M : ℤ) ≤ z_fn b ∧ z_fn b ≤ (M : ℤ) := by
        dsimp [z_fn, base, r₀]
        omega
      refine ⟨?_, ?_, hj_spec.2⟩
      · have habs : |(z_fn b : ℝ)| ≤ (M : ℝ) := by
          rw [abs_le]
          constructor
          · exact_mod_cast hz_range.1
          · exact_mod_cast hz_range.2
        exact habs.trans hM_le
      · dsimp [z_fn, base, r₀]
        refine ⟨((m + 1) / 2 : ℤ) - (M / 2 : ℕ) + (b * k : ℕ) +
          (Classical.choose (hchoose_j b) : ℕ), ?_⟩
        omega
    · rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range]
      exact hq_ge
  · let u₀ : ℤ := u % (k : ℤ)
    have hk_pos_z : (0 : ℤ) < (k : ℤ) := by omega
    have hu₀_nonneg : 0 ≤ u₀ := Int.emod_nonneg u hk_pos_z.ne'
    have hu₀_lt : u₀ < (k : ℤ) := Int.emod_lt_of_pos u hk_pos_z
    let N : ℕ := ((M : ℤ) + u₀).toNat
    have hN_eq : (N : ℤ) = (M : ℤ) + u₀ := Int.toNat_of_nonneg (by omega)
    let q₁ : ℕ := N / k
    let z_fn : ℕ → ℤ := fun b ↦ u₀ + ((b : ℤ) - (q₁ : ℤ)) * (k : ℤ)
    have hz_inj : Function.Injective z_fn := by
      intro b₁ b₂ h
      dsimp [z_fn] at h
      have : ((b₁ : ℤ) - (q₁ : ℤ)) * (k : ℤ) = ((b₂ : ℤ) - (q₁ : ℤ)) * (k : ℤ) := by omega
      have := mul_right_cancel₀ hk_pos_z.ne' this
      omega
    refine ⟨(Finset.range q).image z_fn, ?_, ?_⟩
    · intro z hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      rw [Finset.mem_range] at hb
      have hqk_le : q * k ≤ M := Nat.div_mul_le_self M k
      have hq₁_nat : q₁ * k ≤ N ∧ N < (q₁ + 1) * k := by
        have h1 : q₁ * k ≤ N := Nat.div_mul_le_self N k
        have h2 := Nat.div_add_mod N k
        have h3 := Nat.mod_lt N (by omega : 0 < k)
        have hmul : (N / k + 1) * k = k * (N / k) + k := by ring
        dsimp [q₁] at h1 ⊢
        omega
      have hq₁_spec : (q₁ : ℤ) * (k : ℤ) ≤ (M : ℤ) + u₀ ∧
          (M : ℤ) + u₀ < ((q₁ : ℤ) + 1) * (k : ℤ) := by
        rw [← hN_eq]
        exact ⟨by exact_mod_cast hq₁_nat.1, by exact_mod_cast hq₁_nat.2⟩
      have hz_range : -(M : ℤ) ≤ z_fn b ∧ z_fn b ≤ (M : ℤ) := by
        dsimp [z_fn]
        constructor
        · have : 0 ≤ (b : ℤ) * (k : ℤ) := by positivity
          nlinarith [hq₁_spec.1]
        · have hb_le : (b : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast hb
          have hqk_z : (q : ℤ) * (k : ℤ) ≤ (M : ℤ) := by exact_mod_cast hqk_le
          nlinarith [hq₁_spec.2]
      have hudiv : (k : ℤ) ∣ (u₀ - u) := ⟨-(u / (k : ℤ)), by
        have hmod := Int.mul_ediv_add_emod u (k : ℤ)
        dsimp [u₀]; linarith⟩
      obtain ⟨t₃, ht₃⟩ := hudiv
      refine ⟨?_, ?_, ?_⟩
      · have habs : |(z_fn b : ℝ)| ≤ (M : ℝ) := by
          rw [abs_le]
          constructor
          · exact_mod_cast hz_range.1
          · exact_mod_cast hz_range.2
        exact habs.trans hM_le
      · obtain ⟨t₁, ht₁⟩ := hk_even
        obtain ⟨t₂, ht₂⟩ := hmu_even
        dsimp [z_fn]
        refine ⟨t₂ + u + (t₁ : ℤ) * t₃ + ((b : ℤ) - (q₁ : ℤ)) * (t₁ : ℤ), ?_⟩
        have ht₁_z : (k : ℤ) = (t₁ : ℤ) + (t₁ : ℤ) := by exact_mod_cast ht₁
        rw [ht₁_z] at ht₃ ⊢
        linarith
      · dsimp [z_fn]
        exact ⟨t₃ + ((b : ℤ) - (q₁ : ℤ)), by ring_nf; linarith⟩
    · rw [Finset.card_image_of_injective _ hz_inj, Finset.card_range]
      exact hq_ge

/-- **Corollary 2 (`cordiv`)** (Section 3): if `5 ≤ k`, `k ^ 2 ≤ m`, `u : ℤ`, and either `Odd k`
or both `Even k` and `Even (m - u)`, then `P.real {ω | ∃ q : ℤ, T_m ω - u = k * q} ≥ c₁ / (2k)`. -/
theorem prob_srw_sub_modEq_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {m k : ℕ} (hk : 5 ≤ k) (hkm : k ^ 2 ≤ m) (u : ℤ)
    (hpar : Odd k ∨ (Even k ∧ Even ((m : ℤ) - u))) :
    localLimitConst / (2 * (k : ℝ)) ≤
      P.real {ω | ∃ q : ℤ, aWalk (fun _ ↦ 1) X m ω - (u : ℝ) = (k : ℝ) * (q : ℝ)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hm_ge25 : 25 ≤ m := by nlinarith
  obtain ⟨S, hS_prop, hS_card⟩ := card_valid_residues_ge hk hkm u hpar
  have hsub : (⋃ z ∈ S, {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)}) ⊆
      {ω | ∃ q : ℤ, aWalk (fun _ ↦ 1) X m ω - (u : ℝ) = (k : ℝ) * (q : ℝ)} := by
    intro ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω ⊢
    obtain ⟨z, hzS, hwalk⟩ := hω
    obtain ⟨_, _, q, hq⟩ := hS_prop z hzS
    refine ⟨q, ?_⟩
    rw [hwalk]
    have : (z : ℝ) - (u : ℝ) = (k : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  have hdisj : (S : Set ℤ).PairwiseDisjoint
      fun z : ℤ ↦ {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)} := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact hne (Int.cast_injective (h1.symm.trans h2))
  have hmeas : ∀ z ∈ S, MeasurableSet {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)} :=
    fun z _ ↦ measurableSet_eq_fun (measurable_aWalk _ hX.1 m) measurable_const
  have hsum_eq : P.real (⋃ z ∈ S, {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)}) =
      ∑ z ∈ S, P.real {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)} :=
    measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top P _)
  have hsum_ge : ∑ z ∈ S, localLimitConst / Real.sqrt m ≤
      ∑ z ∈ S, P.real {ω | aWalk (fun _ ↦ 1) X m ω = (z : ℝ)} := by
    refine Finset.sum_le_sum fun z hzS ↦ ?_
    obtain ⟨hb, hp, _⟩ := hS_prop z hzS
    exact exists_const_prob_srw_eq_ge hX hm_ge25 hb hp
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_ge
  have hmono := measureReal_mono hsub (measure_ne_top P _)
  have hsqrt_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (by positivity)
  have hk_pos : (0 : ℝ) < k := by positivity
  calc localLimitConst / (2 * (k : ℝ))
      = (Real.sqrt m / (2 * (k : ℝ))) * (localLimitConst / Real.sqrt m) := by
          field_simp
    _ ≤ (S.card : ℝ) * (localLimitConst / Real.sqrt m) :=
          mul_le_mul_of_nonneg_right hS_card (div_nonneg localLimitConst_pos.le hsqrt_pos.le)
    _ ≤ P.real {ω | ∃ q : ℤ, aWalk (fun _ ↦ 1) X m ω - (u : ℝ) = (k : ℝ) * (q : ℝ)} := by
          linarith

/-- **Lemma 4 (`lem:dense`)** (Section 4): for any even `k ≥ 6`, `n = k ^ 2`, and two disjoint
blocks of `n` i.i.d. Rademacher variables `X_block` and `Y_block`, the two-scale sum
`T = (k - 1) * ∑ X_block + k * ∑ Y_block` satisfies `P.real {ω | T ω = j} ≥ c₁ ^ 2 / (4 * n)`
for every even integer `j` with `|j| ≤ n`. -/
theorem prob_twoScaleRademacher_eq_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {k : ℕ} (hk : 6 ≤ k) (hk_even : Even k)
    {s₁ s₂ : Finset ℕ} (hs₁ : s₁.card = k ^ 2) (hs₂ : s₂.card = k ^ 2)
    (hdisj : Disjoint s₁ s₂) {j : ℤ} (hj_even : Even j) (hj_bound : |j| ≤ (k ^ 2 : ℤ)) :
    localLimitConst ^ 2 / (4 * ((k ^ 2 : ℕ) : ℝ)) ≤
      P.real {ω | ((k : ℝ) - 1) * (∑ i ∈ s₁, X i ω) + (k : ℝ) * (∑ i ∈ s₂, X i ω) = (j : ℝ)} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  suffices h_nonneg : ∀ (Y : ℕ → Ω → ℝ), IsRademacherSeq Y P → ∀ j' : ℤ,
      0 ≤ j' → Even j' → j' ≤ (k ^ 2 : ℤ) →
      localLimitConst ^ 2 / (4 * ((k ^ 2 : ℕ) : ℝ)) ≤
        P.real {ω | ((k : ℝ) - 1) * (∑ i ∈ s₁, Y i ω) + (k : ℝ) * (∑ i ∈ s₂, Y i ω) = (j' : ℝ)} by
    rcases le_total 0 j with hj0 | hj0
    · exact h_nonneg X hX j hj0 hj_even ((le_abs_self j).trans hj_bound)
    · obtain ⟨t, ht⟩ := hj_even
      have hres := h_nonneg (fun i ω ↦ -X i ω) hX.neg (-j) (by omega) ⟨-t, by omega⟩
        (by rw [abs_of_nonpos hj0] at hj_bound; linarith)
      have heq_set :
          {ω | ((k : ℝ) - 1) * (∑ i ∈ s₁, -X i ω) + (k : ℝ) * (∑ i ∈ s₂, -X i ω) =
            ((-j : ℤ) : ℝ)} =
          {ω | ((k : ℝ) - 1) * (∑ i ∈ s₁, X i ω) + (k : ℝ) * (∑ i ∈ s₂, X i ω) = (j : ℝ)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Finset.sum_neg_distrib, mul_neg, Int.cast_neg]
        constructor <;> intro h <;> linarith
      rwa [heq_set] at hres
  intro Y hY j' hj'_nonneg hj'_even hj'_bound
  obtain ⟨jtilde, rfl⟩ := hj'_even
  have hjtilde_nonneg : 0 ≤ jtilde := by omega
  have hjtilde_le : 2 * jtilde ≤ (k : ℤ) ^ 2 := by
    have : jtilde + jtilde ≤ (k ^ 2 : ℕ) := by exact_mod_cast hj'_bound
    linarith
  have hk1_pos : 0 < k - 1 := by omega
  have : NeZero (k - 1) := ⟨hk1_pos.ne'⟩
  let f : Fin (k - 1) → ZMod (k - 1) := fun m ↦ ((k : ℤ) : ZMod (k - 1)) * (m.1 : ZMod (k - 1))
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ h
    have hk_mod : ((k : ℤ) : ZMod (k - 1)) = 1 := by
      have : (k : ℤ) = ((k - 1 : ℕ) : ℤ) + 1 := by omega
      rw [this]; push_cast; simp
    dsimp [f] at h
    rw [hk_mod, one_mul, one_mul] at h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt m₁.2, ZMod.val_natCast_of_lt m₂.2] at hv
    exact Fin.ext hv
  obtain ⟨m_fin, hm_eq⟩ :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq (by simp [ZMod.card]))).mp
      hf_inj (jtilde : ZMod (k - 1))
  let m : ℕ := m_fin.1
  have hm_lt : m ≤ k - 2 := by have := m_fin.2; omega
  have hdvd : ((k - 1 : ℕ) : ℤ) ∣ (jtilde - (m : ℤ) * (k : ℤ)) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ (k - 1)).mp ?_
    push_cast
    have hfm : (m : ZMod (k - 1)) * (k : ZMod (k - 1)) = (jtilde : ZMod (k - 1)) := by
      rw [mul_comm]
      simpa [f, m] using hm_eq
    rw [hfm, sub_self]
  obtain ⟨b, hb_eq⟩ := hdvd
  have h2j_eq : jtilde + jtilde = (2 * b) * ((k : ℤ) - 1) + (2 * (m : ℤ)) * (k : ℤ) := by
    have hk1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk1_z] at hb_eq
    linarith
  have hb_abs : |((2 * b : ℤ) : ℝ)| ≤ 2 * Real.sqrt (k ^ 2 : ℕ) := by
    have hsqrt_k : Real.sqrt (k ^ 2 : ℕ) = (k : ℝ) := by
      push_cast; exact Real.sqrt_sq (Nat.cast_nonneg k)
    rw [hsqrt_k]
    have hk1_z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hk1_z] at hb_eq
    have hm_z : 0 ≤ (m : ℤ) ∧ (m : ℤ) ≤ (k : ℤ) - 2 := ⟨Int.natCast_nonneg m, by omega⟩
    have hk_z : (6 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
    have hb_bounds : -(k : ℤ) ≤ b ∧ b ≤ (k : ℤ) := by
      constructor
      · nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 1 by omega)
            (show (0 : ℤ) ≤ (k : ℤ) - 2 - (m : ℤ) by omega)]
      · nlinarith
    push_cast
    rw [abs_le]
    have hbl : -(k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_bounds.1
    have hbu : (b : ℝ) ≤ (k : ℝ) := by exact_mod_cast hb_bounds.2
    constructor <;> linarith
  have hm_abs : |((2 * (m : ℤ) : ℤ) : ℝ)| ≤ 2 * Real.sqrt (k ^ 2 : ℕ) := by
    have hsqrt_k : Real.sqrt (k ^ 2 : ℕ) = (k : ℝ) := by
      push_cast; exact Real.sqrt_sq (Nat.cast_nonneg k)
    rw [hsqrt_k]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m ≤ k by omega)
    linarith
  let e₁ : Fin (k ^ 2) ↪ ℕ :=
    (s₁.equivFinOfCardEq hs₁).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let e₂ : Fin (k ^ 2) ↪ ℕ :=
    (s₂.equivFinOfCardEq hs₂).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let Y₁ : ℕ → Ω → ℝ := fun i ω ↦
    if hi : i < k ^ 2 then Y (e₁ ⟨i, hi⟩) ω else Y (k ^ 2 + s₁.sup id + s₂.sup id + i) ω
  let Y₂ : ℕ → Ω → ℝ := fun i ω ↦
    if hi : i < k ^ 2 then Y (e₂ ⟨i, hi⟩) ω else Y (2 * k ^ 2 + s₁.sup id + s₂.sup id + i) ω
  have hY₁ : IsRademacherSeq Y₁ P := by
    have hY₁_eq : Y₁ = fun i ω ↦
        Y (if hi : i < k ^ 2 then e₁ ⟨i, hi⟩ else k ^ 2 + s₁.sup id + s₂.sup id + i) ω := by
      ext i ω; dsimp [Y₁]; split_ifs <;> rfl
    rw [hY₁_eq]
    refine hY.comp_injective fun i₁ i₂ h ↦ ?_
    split_ifs at h with h1 h2 h2
    · exact congrArg Fin.val (e₁.injective h)
    · have hm1 : e₁ ⟨i₁, h1⟩ ∈ s₁ := ((s₁.equivFinOfCardEq hs₁).symm ⟨i₁, h1⟩).2
      have hle1 : e₁ ⟨i₁, h1⟩ ≤ s₁.sup id := Finset.le_sup (f := id) hm1
      omega
    · have hm2 : e₁ ⟨i₂, h2⟩ ∈ s₁ := ((s₁.equivFinOfCardEq hs₁).symm ⟨i₂, h2⟩).2
      have hle2 : e₁ ⟨i₂, h2⟩ ≤ s₁.sup id := Finset.le_sup (f := id) hm2
      omega
    · omega
  have hY₂ : IsRademacherSeq Y₂ P := by
    have hY₂_eq : Y₂ = fun i ω ↦
        Y (if hi : i < k ^ 2 then e₂ ⟨i, hi⟩ else 2 * k ^ 2 + s₁.sup id + s₂.sup id + i) ω := by
      ext i ω; dsimp [Y₂]; split_ifs <;> rfl
    rw [hY₂_eq]
    refine hY.comp_injective fun i₁ i₂ h ↦ ?_
    split_ifs at h with h1 h2 h2
    · exact congrArg Fin.val (e₂.injective h)
    · have hm1 : e₂ ⟨i₁, h1⟩ ∈ s₂ := ((s₂.equivFinOfCardEq hs₂).symm ⟨i₁, h1⟩).2
      have hle1 : e₂ ⟨i₁, h1⟩ ≤ s₂.sup id := Finset.le_sup (f := id) hm1
      omega
    · have hm2 : e₂ ⟨i₂, h2⟩ ∈ s₂ := ((s₂.equivFinOfCardEq hs₂).symm ⟨i₂, h2⟩).2
      have hle2 : e₂ ⟨i₂, h2⟩ ≤ s₂.sup id := Finset.le_sup (f := id) hm2
      omega
    · omega
  have hwalk₁ : ∀ ω, aWalk (fun _ ↦ 1) Y₁ (k ^ 2) ω = ∑ i ∈ s₁, Y i ω := by
    intro ω
    simp only [aWalk_def, one_mul, Y₁]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun idx _ ↦ e₁ idx)
      (fun idx _ ↦ ((s₁.equivFinOfCardEq hs₁).symm idx).2)
      (fun idx₁ _ idx₂ _ h ↦ e₁.injective h)
      (fun x hx ↦ ⟨s₁.equivFinOfCardEq hs₁ ⟨x, hx⟩, Finset.mem_univ _,
        by simp [e₁]⟩)
      (fun idx _ ↦ by simp)
  have hwalk₂ : ∀ ω, aWalk (fun _ ↦ 1) Y₂ (k ^ 2) ω = ∑ i ∈ s₂, Y i ω := by
    intro ω
    simp only [aWalk_def, one_mul, Y₂]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_bij (fun idx _ ↦ e₂ idx)
      (fun idx _ ↦ ((s₂.equivFinOfCardEq hs₂).symm idx).2)
      (fun idx₁ _ idx₂ _ h ↦ e₂.injective h)
      (fun x hx ↦ ⟨s₂.equivFinOfCardEq hs₂ ⟨x, hx⟩, Finset.mem_univ _,
        by simp [e₂]⟩)
      (fun idx _ ↦ by simp)
  have hk2_ge25 : 25 ≤ k ^ 2 := by nlinarith
  obtain ⟨tk, htk⟩ := hk_even
  have hp₁ : Even (((k ^ 2 : ℕ) : ℤ) + 2 * b) := ⟨2 * tk ^ 2 + b, by rw [htk]; push_cast; ring⟩
  have hp₂ : Even (((k ^ 2 : ℕ) : ℤ) + 2 * (m : ℤ)) :=
    ⟨2 * tk ^ 2 + (m : ℤ), by rw [htk]; push_cast; ring⟩
  have hb_bound1 := exists_const_prob_srw_eq_ge hY₁ hk2_ge25 hb_abs hp₁
  have hb_bound2 := exists_const_prob_srw_eq_ge hY₂ hk2_ge25 hm_abs hp₂
  have h_indep : IndepFun (fun ω ↦ ∑ i ∈ s₁, Y i ω) (fun ω ↦ ∑ i ∈ s₂, Y i ω) P :=
    PaperLib.ProbabilityTheory.indepFun_finset_sum hY.2.1 (fun i ↦ (hY.1 i).aemeasurable) hdisj
  have h_inter_eq :
      P.real ({ω | ∑ i ∈ s₁, Y i ω = ((2 * b : ℤ) : ℝ)} ∩
        {ω | ∑ i ∈ s₂, Y i ω = ((2 * (m : ℤ) : ℤ) : ℝ)}) =
      P.real {ω | ∑ i ∈ s₁, Y i ω = ((2 * b : ℤ) : ℝ)} *
        P.real {ω | ∑ i ∈ s₂, Y i ω = ((2 * (m : ℤ) : ℤ) : ℝ)} := by
    have h1 := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp h_indep)
      {((2 * b : ℤ) : ℝ)} {((2 * (m : ℤ) : ℤ) : ℝ)}
      (measurableSet_singleton _) (measurableSet_singleton _)
    have h1_real :
        P.real ((fun ω ↦ ∑ i ∈ s₁, Y i ω) ⁻¹' {((2 * b : ℤ) : ℝ)} ∩
          (fun ω ↦ ∑ i ∈ s₂, Y i ω) ⁻¹' {((2 * (m : ℤ) : ℤ) : ℝ)}) =
        P.real ((fun ω ↦ ∑ i ∈ s₁, Y i ω) ⁻¹' {((2 * b : ℤ) : ℝ)}) *
          P.real ((fun ω ↦ ∑ i ∈ s₂, Y i ω) ⁻¹' {((2 * (m : ℤ) : ℤ) : ℝ)}) := by
      simpa [Measure.real, ENNReal.toReal_mul] using congrArg ENNReal.toReal h1
    exact h1_real
  have h_sub :
      {ω | ∑ i ∈ s₁, Y i ω = ((2 * b : ℤ) : ℝ)} ∩
        {ω | ∑ i ∈ s₂, Y i ω = ((2 * (m : ℤ) : ℤ) : ℝ)} ⊆
      {ω | ((k : ℝ) - 1) * (∑ i ∈ s₁, Y i ω) + (k : ℝ) * (∑ i ∈ s₂, Y i ω) =
        ((jtilde + jtilde : ℤ) : ℝ)} := by
    intro ω ⟨h1, h2⟩
    simp only [Set.mem_ofPred_eq] at h1 h2 ⊢
    rw [h1, h2]
    have h2j_r : ((jtilde + jtilde : ℤ) : ℝ) =
        ((k : ℝ) - 1) * ((2 * b : ℤ) : ℝ) + (k : ℝ) * ((2 * (m : ℤ) : ℤ) : ℝ) := by
      have : jtilde + jtilde = ((k : ℤ) - 1) * (2 * b) + (k : ℤ) * (2 * (m : ℤ)) := by linarith
      exact_mod_cast this
    exact h2j_r.symm
  simp_rw [hwalk₁] at hb_bound1
  simp_rw [hwalk₂] at hb_bound2
  have hsqrt_k : Real.sqrt (k ^ 2 : ℕ) = (k : ℝ) := by
    push_cast; exact Real.sqrt_sq (Nat.cast_nonneg k)
  rw [hsqrt_k] at hb_bound1 hb_bound2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hprod_ge : localLimitConst ^ 2 / (4 * ((k ^ 2 : ℕ) : ℝ)) ≤
      P.real {ω | ∑ i ∈ s₁, Y i ω = ((2 * b : ℤ) : ℝ)} *
        P.real {ω | ∑ i ∈ s₂, Y i ω = ((2 * (m : ℤ) : ℤ) : ℝ)} := by
    calc localLimitConst ^ 2 / (4 * ((k ^ 2 : ℕ) : ℝ))
        ≤ (localLimitConst / (k : ℝ)) * (localLimitConst / (k : ℝ)) := by
            push_cast
            rw [div_mul_div_comm, ← sq, ← sq, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [sq_nonneg localLimitConst]
      _ ≤ P.real {ω | ∑ i ∈ s₁, Y i ω = ((2 * b : ℤ) : ℝ)} *
            P.real {ω | ∑ i ∈ s₂, Y i ω = ((2 * (m : ℤ) : ℤ) : ℝ)} :=
          mul_le_mul hb_bound1 hb_bound2 (div_nonneg localLimitConst_pos.le hk_pos.le)
            measureReal_nonneg
  rw [← h_inter_eq] at hprod_ge
  exact hprod_ge.trans (measureReal_mono h_sub (measure_ne_top P _))

/-- **Corollary 3 (`cor:dense`)** (Section 4): for $c > 0$, $\gamma = e^{1/c}$, even $k \ge 6$ with
$2 k^2 \le \gamma^{k-1} / 2$ and $i_{k-1} + k^2 \le i_k - k^2$
(where $i_r = \lceil \gamma^r \rceil$),
and $\varepsilon = 2 c k^4 / \gamma^{k-1}$, the boundary block sum
$$\Sigma_3 = \sum_{\ell=0}^{k^2-1} c \ln(i_{k-1} + \ell) X_{i_{k-1} + \ell} +
\sum_{\ell=0}^{k^2-1} c \ln(i_k - 1 - \ell) X_{i_k - 1 - \ell}$$
satisfies $\mathbb{P}(\Sigma_3 \in [j - \varepsilon, j + \varepsilon]) \ge c_1^2 / (4k^2)$ for
every even integer $j$ with $|j| \le k^2$. -/
theorem prob_logBoundaryBlock_mem_Icc_ge {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : IsRademacherSeq X P) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 6 ≤ k) (hk_even : Even k)
    (hsep : Nat.ceil (Real.exp ((k - 1 : ℝ) / c)) + k ^ 2 ≤
      Nat.ceil (Real.exp ((k : ℝ) / c)) - k ^ 2)
    (hdom : 2 * (k : ℝ) ^ 2 ≤ Real.exp ((k - 1 : ℝ) / c))
    {j : ℤ} (hj_even : Even j) (hj_bound : |j| ≤ (k ^ 2 : ℤ)) :
    localLimitConst ^ 2 / (4 * ((k ^ 2 : ℕ) : ℝ)) ≤
      P.real {ω |
        (∑ l ∈ Finset.range (k ^ 2),
          c * Real.log ((Nat.ceil (Real.exp ((k - 1 : ℝ) / c)) + l : ℕ) : ℝ) *
            X (Nat.ceil (Real.exp ((k - 1 : ℝ) / c)) + l) ω) +
        (∑ l ∈ Finset.range (k ^ 2),
          c * Real.log ((Nat.ceil (Real.exp ((k : ℝ) / c)) - 1 - l : ℕ) : ℝ) *
            X (Nat.ceil (Real.exp ((k : ℝ) / c)) - 1 - l) ω) ∈
        Set.Icc ((j : ℝ) - 2 * c * (k : ℝ) ^ 4 / Real.exp ((k - 1 : ℝ) / c))
          ((j : ℝ) + 2 * c * (k : ℝ) ^ 4 / Real.exp ((k - 1 : ℝ) / c))} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let ik1 : ℕ := Nat.ceil (Real.exp ((k - 1 : ℝ) / c))
  let ik : ℕ := Nat.ceil (Real.exp ((k : ℝ) / c))
  let s₁ : Finset ℕ := Finset.Ico ik1 (ik1 + k ^ 2)
  let s₂ : Finset ℕ := Finset.Ico (ik - k ^ 2) ik
  have hs₁ : s₁.card = k ^ 2 := by simp [s₁]
  have hs₂ : s₂.card = k ^ 2 := by
    simp only [s₂, Nat.card_Ico]
    omega
  have hdisj : Disjoint s₁ s₂ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [s₁, s₂, Finset.mem_Ico] at hx1 hx2
    omega
  have h_ae_abs : ∀ᵐ ω ∂P, ∀ i ∈ s₁ ∪ s₂, |X i ω| = 1 :=
    (ae_ball_iff (s₁ ∪ s₂).countable_toSet).mpr fun i _ ↦ hX.ae_abs_eq_one i
  have h_pert : ∀ᵐ ω ∂P,
      |((∑ l ∈ Finset.range (k ^ 2),
          c * Real.log ((ik1 + l : ℕ) : ℝ) * X (ik1 + l) ω) +
        (∑ l ∈ Finset.range (k ^ 2),
          c * Real.log ((ik - 1 - l : ℕ) : ℝ) * X (ik - 1 - l) ω)) -
       (((k : ℝ) - 1) * (∑ i ∈ s₁, X i ω) + (k : ℝ) * (∑ i ∈ s₂, X i ω))| ≤
      2 * c * (k : ℝ) ^ 4 / Real.exp ((k - 1 : ℝ) / c) := by
    filter_upwards [h_ae_abs] with ω hω
    have hsum₁ : ∑ i ∈ s₁, X i ω = ∑ l ∈ Finset.range (k ^ 2), X (ik1 + l) ω := by
      refine Finset.sum_bij (fun i _ ↦ i - ik1)
        (fun i hi ↦ by simp only [s₁, Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [s₁, Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun l hl ↦ ⟨ik1 + l, by simp only [s₁, Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega,
          by omega⟩)
        (fun i hi ↦ by simp only [s₁, Finset.mem_Ico] at hi; congr 1; omega)
    have hsum₂ : ∑ i ∈ s₂, X i ω = ∑ l ∈ Finset.range (k ^ 2), X (ik - 1 - l) ω := by
      refine Finset.sum_bij (fun i _ ↦ ik - 1 - i)
        (fun i hi ↦ by simp only [s₂, Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [s₂, Finset.mem_Ico] at hi₁ hi₂; omega)
        (fun l hl ↦ ⟨ik - 1 - l, by simp only [s₂, Finset.mem_Ico, Finset.mem_range] at hl ⊢; omega,
          by simp only [Finset.mem_range] at hl; omega⟩)
        (fun i hi ↦ by simp only [s₂, Finset.mem_Ico] at hi; congr 1; omega)
    rw [hsum₁, hsum₂, Finset.mul_sum, Finset.mul_sum]
    have hdiff_eq :
        ((∑ l ∈ Finset.range (k ^ 2), c * Real.log ((ik1 + l : ℕ) : ℝ) * X (ik1 + l) ω) +
          (∑ l ∈ Finset.range (k ^ 2), c * Real.log ((ik - 1 - l : ℕ) : ℝ) * X (ik - 1 - l) ω)) -
        ((∑ l ∈ Finset.range (k ^ 2), ((k : ℝ) - 1) * X (ik1 + l) ω) +
          (∑ l ∈ Finset.range (k ^ 2), (k : ℝ) * X (ik - 1 - l) ω)) =
        (∑ l ∈ Finset.range (k ^ 2),
          (c * Real.log ((ik1 + l : ℕ) : ℝ) - ((k : ℝ) - 1)) * X (ik1 + l) ω) +
        (∑ l ∈ Finset.range (k ^ 2),
          (c * Real.log ((ik - 1 - l : ℕ) : ℝ) - (k : ℝ)) * X (ik - 1 - l) ω) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdiff_eq]
    let γk1 : ℝ := Real.exp ((k - 1 : ℝ) / c)
    let γk : ℝ := Real.exp ((k : ℝ) / c)
    have hγk1_pos : 0 < γk1 := Real.exp_pos _
    have hγk_pos : 0 < γk := Real.exp_pos _
    have hk_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hγk1_le_γk : γk1 ≤ γk :=
      Real.exp_le_exp.mpr (by rw [div_le_div_iff_of_pos_right hc]; linarith)
    have hterm₁ : ∀ l ∈ Finset.range (k ^ 2),
        |(c * Real.log ((ik1 + l : ℕ) : ℝ) - ((k : ℝ) - 1)) * X (ik1 + l) ω| ≤
          c * (((l + 1 : ℕ) : ℝ) / γk1) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hx1 : |X (ik1 + l) ω| = 1 :=
        hω (ik1 + l) (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      rw [abs_mul, hx1, mul_one]
      have hlo : γk1 ≤ ((ik1 + l : ℕ) : ℝ) := by
        have := Nat.le_ceil γk1
        have : (ik1 : ℝ) ≤ ((ik1 + l : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have hhi : ((ik1 + l : ℕ) : ℝ) ≤ γk1 + ((l + 1 : ℕ) : ℝ) := by
        have hceil := (Nat.ceil_lt_add_one hγk1_pos.le).le
        push_cast at hceil ⊢
        linarith
      have hlog_lo : (k : ℝ) - 1 ≤ c * Real.log ((ik1 + l : ℕ) : ℝ) := by
        have h1 := Real.log_le_log hγk1_pos hlo
        rw [Real.log_exp] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hc.le
        rw [mul_div_cancel₀ _ hc.ne'] at hmul
        exact hmul
      have hlog_hi : c * Real.log ((ik1 + l : ℕ) : ℝ) ≤
          (k : ℝ) - 1 + c * (((l + 1 : ℕ) : ℝ) / γk1) := by
        have hpos_arg : 0 < ((ik1 + l : ℕ) : ℝ) := by linarith
        have hratio : ((ik1 + l : ℕ) : ℝ) ≤ γk1 * (1 + ((l + 1 : ℕ) : ℝ) / γk1) := by
          have : γk1 * (1 + ((l + 1 : ℕ) : ℝ) / γk1) = γk1 + ((l + 1 : ℕ) : ℝ) := by field_simp
          linarith
        have hlog1 := Real.log_le_log hpos_arg hratio
        rw [Real.log_mul hγk1_pos.ne' (by positivity), Real.log_exp] at hlog1
        have hlog2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + ((l + 1 : ℕ) : ℝ) / γk1)
        have hlog_bound : Real.log ((ik1 + l : ℕ) : ℝ) ≤
            (k - 1 : ℝ) / c + ((l + 1 : ℕ) : ℝ) / γk1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hlog_bound hc.le
        have hc_eq : c * ((k - 1 : ℝ) / c + ((l + 1 : ℕ) : ℝ) / γk1) =
            (k : ℝ) - 1 + c * (((l + 1 : ℕ) : ℝ) / γk1) := by field_simp
        linarith
      rw [abs_le]
      constructor <;> linarith
    have hterm₂ : ∀ l ∈ Finset.range (k ^ 2),
        |(c * Real.log ((ik - 1 - l : ℕ) : ℝ) - (k : ℝ)) * X (ik - 1 - l) ω| ≤
          2 * c * (((l + 1 : ℕ) : ℝ) / γk1) := by
      intro l hl
      rw [Finset.mem_range] at hl
      have hx2 : |X (ik - 1 - l) ω| = 1 :=
        hω (ik - 1 - l) (Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
      rw [abs_mul, hx2, mul_one]
      have hγk_ge : 2 * (k : ℝ) ^ 2 ≤ γk := hdom.trans hγk1_le_γk
      have hk2_le_ik : k ^ 2 ≤ ik := by omega
      have hsub_eq : ((ik - 1 - l : ℕ) : ℝ) = (ik : ℝ) - ((l + 1 : ℕ) : ℝ) := by
        have h1 : ik - 1 - l = ik - (l + 1) := by omega
        rw [h1, Nat.cast_sub (by omega : l + 1 ≤ ik)]
      have hl1_le : ((l + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
        have : l + 1 ≤ k ^ 2 := hl
        exact_mod_cast this
      have hlo : γk - ((l + 1 : ℕ) : ℝ) ≤ ((ik - 1 - l : ℕ) : ℝ) := by
        have hceil : γk ≤ (ik : ℝ) := Nat.le_ceil γk
        linarith
      have hhi : ((ik - 1 - l : ℕ) : ℝ) ≤ γk := by
        have hceil := (Nat.ceil_lt_add_one hγk_pos.le).le
        have hl_nonneg : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        push_cast at hsub_eq ⊢
        linarith
      have hpos_arg : 0 < ((ik - 1 - l : ℕ) : ℝ) := by linarith
      have hlog_hi : c * Real.log ((ik - 1 - l : ℕ) : ℝ) ≤ (k : ℝ) := by
        have h1 := Real.log_le_log hpos_arg hhi
        rw [Real.log_exp] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 hc.le
        rw [mul_div_cancel₀ _ hc.ne'] at hmul
        exact hmul
      have hlog_lo : (k : ℝ) - 2 * c * (((l + 1 : ℕ) : ℝ) / γk1) ≤
          c * Real.log ((ik - 1 - l : ℕ) : ℝ) := by
        have hx_le_half : ((l + 1 : ℕ) : ℝ) / γk ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hγk_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have h1_sub_pos : 0 < 1 - ((l + 1 : ℕ) : ℝ) / γk := by linarith
        have hratio : γk * (1 - ((l + 1 : ℕ) : ℝ) / γk) ≤ ((ik - 1 - l : ℕ) : ℝ) := by
          have : γk * (1 - ((l + 1 : ℕ) : ℝ) / γk) = γk - ((l + 1 : ℕ) : ℝ) := by field_simp
          linarith
        have hlog1 := Real.log_le_log (by positivity) hratio
        rw [Real.log_mul hγk_pos.ne' h1_sub_pos.ne', Real.log_exp] at hlog1
        have hinv_le : (1 - ((l + 1 : ℕ) : ℝ) / γk)⁻¹ ≤ 1 + 2 * (((l + 1 : ℕ) : ℝ) / γk) := by
          rw [← one_div, div_le_iff₀ h1_sub_pos]
          have : 0 ≤ (((l + 1 : ℕ) : ℝ) / γk) ^ 2 := sq_nonneg _
          nlinarith
        have hlog_inv : -Real.log (1 - ((l + 1 : ℕ) : ℝ) / γk) ≤
            2 * (((l + 1 : ℕ) : ℝ) / γk) := by
          rw [← Real.log_inv]
          exact (Real.log_le_sub_one_of_pos (inv_pos.mpr h1_sub_pos)).trans (by linarith)
        have h_div_le : ((l + 1 : ℕ) : ℝ) / γk ≤ ((l + 1 : ℕ) : ℝ) / γk1 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hγk1_pos hγk1_le_γk
        have hmul := mul_le_mul_of_nonneg_left
          (show (k : ℝ) / c - 2 * (((l + 1 : ℕ) : ℝ) / γk1) ≤
            Real.log ((ik - 1 - l : ℕ) : ℝ) by linarith) hc.le
        have hc_eq : c * ((k : ℝ) / c - 2 * (((l + 1 : ℕ) : ℝ) / γk1)) =
            (k : ℝ) - 2 * c * (((l + 1 : ℕ) : ℝ) / γk1) := by field_simp
        linarith
      rw [abs_le]
      constructor <;> linarith
    have hsum_id : 2 * (∑ l ∈ Finset.range (k ^ 2), ((l + 1 : ℕ) : ℝ)) =
        (k : ℝ) ^ 2 * ((k : ℝ) ^ 2 + 1) := by
      have hnat : 2 * (∑ l ∈ Finset.range (k ^ 2), (l + 1)) = k ^ 2 * (k ^ 2 + 1) := by
        induction (k ^ 2) with
        | zero => simp
        | succ n ihn =>
            rw [Finset.sum_range_succ]
            linarith
      exact_mod_cast hnat
    calc |((∑ l ∈ Finset.range (k ^ 2),
            (c * Real.log ((ik1 + l : ℕ) : ℝ) - ((k : ℝ) - 1)) * X (ik1 + l) ω) +
          (∑ l ∈ Finset.range (k ^ 2),
            (c * Real.log ((ik - 1 - l : ℕ) : ℝ) - (k : ℝ)) * X (ik - 1 - l) ω))|
        ≤ |∑ l ∈ Finset.range (k ^ 2),
            (c * Real.log ((ik1 + l : ℕ) : ℝ) - ((k : ℝ) - 1)) * X (ik1 + l) ω| +
          |∑ l ∈ Finset.range (k ^ 2),
            (c * Real.log ((ik - 1 - l : ℕ) : ℝ) - (k : ℝ)) * X (ik - 1 - l) ω| :=
          abs_add_le _ _
      _ ≤ (∑ l ∈ Finset.range (k ^ 2),
            |(c * Real.log ((ik1 + l : ℕ) : ℝ) - ((k : ℝ) - 1)) * X (ik1 + l) ω|) +
          (∑ l ∈ Finset.range (k ^ 2),
            |(c * Real.log ((ik - 1 - l : ℕ) : ℝ) - (k : ℝ)) * X (ik - 1 - l) ω|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (∑ l ∈ Finset.range (k ^ 2), c * (((l + 1 : ℕ) : ℝ) / γk1)) +
          (∑ l ∈ Finset.range (k ^ 2), 2 * c * (((l + 1 : ℕ) : ℝ) / γk1)) :=
          add_le_add (Finset.sum_le_sum hterm₁) (Finset.sum_le_sum hterm₂)
      _ = (3 * c * (∑ l ∈ Finset.range (k ^ 2), ((l + 1 : ℕ) : ℝ))) / γk1 := by
          have hs1 : ∑ l ∈ Finset.range (k ^ 2), c * (((l + 1 : ℕ) : ℝ) / γk1) =
              (c / γk1) * ∑ l ∈ Finset.range (k ^ 2), ((l + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          have hs2 : ∑ l ∈ Finset.range (k ^ 2), 2 * c * (((l + 1 : ℕ) : ℝ) / γk1) =
              (2 * c / γk1) * ∑ l ∈ Finset.range (k ^ 2), ((l + 1 : ℕ) : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
          rw [hs1, hs2]
          ring
      _ ≤ 2 * c * (k : ℝ) ^ 4 / γk1 := by
          refine (div_le_div_iff_of_pos_right hγk1_pos).mpr ?_
          have hk2 : (3 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
          have hk4 : (k : ℝ) ^ 4 = (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
          have hS_le : 3 * (∑ l ∈ Finset.range (k ^ 2), ((l + 1 : ℕ) : ℝ)) ≤ 2 * (k : ℝ) ^ 4 := by
            nlinarith
          nlinarith [hc.le]
  have h_ae_sub : ∀ᵐ ω ∂P,
      ω ∈ {ω | ((k : ℝ) - 1) * (∑ i ∈ s₁, X i ω) + (k : ℝ) * (∑ i ∈ s₂, X i ω) = (j : ℝ)} →
        ω ∈ {ω |
          (∑ l ∈ Finset.range (k ^ 2),
            c * Real.log ((ik1 + l : ℕ) : ℝ) * X (ik1 + l) ω) +
          (∑ l ∈ Finset.range (k ^ 2),
            c * Real.log ((ik - 1 - l : ℕ) : ℝ) * X (ik - 1 - l) ω) ∈
          Set.Icc ((j : ℝ) - 2 * c * (k : ℝ) ^ 4 / Real.exp ((k - 1 : ℝ) / c))
            ((j : ℝ) + 2 * c * (k : ℝ) ^ 4 / Real.exp ((k - 1 : ℝ) / c))} := by
    filter_upwards [h_pert] with ω hω hT
    simp only [Set.mem_Icc] at hT ⊢
    rcases abs_le.mp hω with ⟨hlo, hhi⟩
    constructor <;> linarith
  exact (prob_twoScaleRademacher_eq_ge hX hk hk_even hs₁ hs₂ hdisj hj_even hj_bound).trans
    (measureReal_mono_ae_of_finite h_ae_sub)

private lemma exp_two_le_twenty_seven : Real.exp 2 ≤ 27 := by
  have h1 : (1 / 3 : ℝ) ≤ Real.exp (-(2 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(2 / 3 : ℝ))]
  have hprod : Real.exp (2 / 3 : ℝ) * Real.exp (-(2 / 3 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h2 : Real.exp (2 / 3 : ℝ) ≤ 3 := by nlinarith [Real.exp_pos (2 / 3 : ℝ)]
  have h3 : Real.exp 2 = (Real.exp (2 / 3 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg _) h2 3) (by norm_num)

private lemma six_le_log_of_ge_20000 {k : ℕ} (hk : 20000 ≤ k) : (6 : ℝ) ≤ Real.log k := by
  have h6 : Real.exp 6 ≤ (20000 : ℝ) := by
    have hcube : Real.exp 6 = (Real.exp 2) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hcube]
    exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg _) exp_two_le_twenty_seven 3) (by norm_num)
  have hk_r : (20000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact le_trans (by simpa using Real.log_le_log (Real.exp_pos 6) h6)
    (Real.log_le_log (by norm_num) hk_r)

/-- Reduction of the literal block-length growth condition ( of Theorem 5,
`th:logint`, assuming the ratio bounds whenever `(k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ)`) to
the smaller logarithmic gap condition `Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ)`. -/
theorem exists_log_div_three_bounds_of_div_log_sub_two
    {L : ℕ → ℕ} (hL_pos : ∀ k ≥ 1, 1 ≤ L k)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) (k₀ : ℕ)
    (hL_past : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      (2 + ε) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ)))
    (hL_mid : ∀ k k' : ℕ, k₀ ≤ k' → k' ≤ k → (k : ℝ) / Real.log k - 2 ≤ (k : ℝ) - (k' : ℝ) →
      2 * r ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ))) :
    ∃ k₁ : ℕ, k₀ ≤ k₁ ∧
      (∀ k k' : ℕ, k₁ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
        (2 + ε) * Real.log k ≤ (L k : ℝ) / (∑ j ∈ Finset.Icc 1 k', (L j : ℝ))) ∧
      (∀ k k' : ℕ, k₁ ≤ k' → k' ≤ k → Real.log k / 3 ≤ (k : ℝ) - (k' : ℝ) →
        2 * (r / 2) ≤ (L k : ℝ) / (∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ))) := by
  let k'₀ : ℕ := max k₀ 1
  have hk'₀_ge0 : k₀ ≤ k'₀ := le_max_left _ _
  have hk'₀_ge1 : 1 ≤ k'₀ := le_max_right _ _
  let K₂ : ℕ := max (k'₀ + 2)
    (max (2 * k'₀) (max 27 (Nat.ceil (Real.exp (2 * r / (2 + ε))) + 1)))
  let T : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.Ico 1 m, (L j : ℝ)
  have hT_eq_Icc : ∀ n : ℕ, T (n + 1) = ∑ j ∈ Finset.Icc 1 n, (L j : ℝ) := fun _ ↦ rfl
  have hT_succ : ∀ m ≥ 1, T (m + 1) = T m + (L m : ℝ) := fun m hm ↦ by
    dsimp [T]
    rw [← Finset.sum_Ico_consecutive _ hm (Nat.le_succ m)]
    simp
  have hT_pos : ∀ m ≥ 2, 0 < T m := fun m hm ↦ by
    have h1 : (1 : ℝ) ≤ (L 1 : ℝ) := by exact_mod_cast hL_pos 1 le_rfl
    have hle : (L 1 : ℝ) ≤ T m :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩)
    linarith
  have hLm_ge : ∀ m ≥ K₂, r * T m ≤ (L m : ℝ) := fun m hm ↦ by
    have hm_k'0 : k'₀ + 2 ≤ m := le_trans (le_max_left _ _) hm
    have hm_2k'0 : 2 * k'₀ ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm_27 : 27 ≤ m :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
    have hm_thr : Nat.ceil (Real.exp (2 * r / (2 + ε))) + 1 ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm
    have hlog_ge2 : (2 : ℝ) ≤ Real.log m := by
      have hm_r27 : (27 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_27
      exact le_trans (by simpa using Real.log_le_log (Real.exp_pos 2) exp_two_le_twenty_seven)
        (Real.log_le_log (by norm_num) hm_r27)
    have hgap_m : (m : ℝ) / Real.log m - 2 ≤ (m : ℝ) - (k'₀ : ℝ) := by
      have hdiv_le : (m : ℝ) / Real.log m ≤ (m : ℝ) / 2 :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by norm_num) hlog_ge2
      have h2k : 2 * (k'₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_2k'0
      linarith
    have hlog_thr : 2 * r ≤ (2 + ε) * Real.log m := by
      have hexp_le : Real.exp (2 * r / (2 + ε)) ≤ (m : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil _ ≤ m by omega))
      have hdiv_le : 2 * r / (2 + ε) ≤ Real.log m := by
        simpa using Real.log_le_log (Real.exp_pos _) hexp_le
      exact (div_le_iff₀' (by linarith)).mp hdiv_le
    have hpast := hL_past m k'₀ hk'₀_ge0 (by omega) hgap_m
    rw [← hT_eq_Icc] at hpast
    have hT_k'0_pos : 0 < T (k'₀ + 1) := hT_pos (k'₀ + 1) (by omega)
    have h1 : 2 * r * T (k'₀ + 1) ≤ (L m : ℝ) :=
      (le_div_iff₀ hT_k'0_pos).mp (le_trans hlog_thr hpast)
    let M_sum : ℝ := ∑ j ∈ Finset.Ico (k'₀ + 1) m, (L j : ℝ)
    have hM_pos : 0 < M_sum := by
      have hl1 : (1 : ℝ) ≤ (L (k'₀ + 1) : ℝ) := by exact_mod_cast hL_pos (k'₀ + 1) (by omega)
      have hle : (L (k'₀ + 1) : ℝ) ≤ M_sum :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      linarith
    have h2 : 2 * r * M_sum ≤ (L m : ℝ) :=
      (le_div_iff₀ hM_pos).mp (hL_mid m k'₀ hk'₀_ge0 (by omega) hgap_m)
    have hT_split : T m = T (k'₀ + 1) + M_sum :=
      (Finset.sum_Ico_consecutive (fun j ↦ (L j : ℝ)) (by omega) (by omega)).symm
    nlinarith
  have hT_geom : ∀ n₀ n : ℕ, K₂ ≤ n₀ → n₀ ≤ n → (1 + r) ^ (n - n₀) * T n₀ ≤ T n := by
    intro n₀ n hn₀ hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        have hm_ge1 : 1 ≤ m := by dsimp [K₂] at hn₀; omega
        have hsub : m + 1 - n₀ = (m - n₀) + 1 := by omega
        rw [hsub, pow_succ,
          show (1 + r) ^ (m - n₀) * (1 + r) * T n₀ = (1 + r) * ((1 + r) ^ (m - n₀) * T n₀) by ring]
        have hstep : (1 + r) * T m ≤ T (m + 1) := by
          rw [hT_succ m hm_ge1]
          linarith [hLm_ge m (by omega)]
        exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) hstep
  let η : ℝ := Real.log (1 + r)
  have hη_pos : 0 < η := Real.log_pos (by linarith)
  let C_past : ℝ := r * Real.exp (-η) * (η / 6) ^ 2
  have hC_past_pos : 0 < C_past := by dsimp [C_past]; positivity
  let k₁ : ℕ := max K₂ (max 20000 (Nat.ceil (Real.exp ((2 + ε) / C_past)) + 1))
  have hk₀_le_k₁ : k₀ ≤ k₁ :=
    le_trans hk'₀_ge0 (le_trans (by dsimp [K₂]; omega : k'₀ ≤ K₂) (le_max_left _ _))
  refine ⟨k₁, hk₀_le_k₁, ?_, ?_⟩
  · intro k k' hk'1 hk'k hgap
    have hk_20000 : 20000 ≤ k :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hk'1 hk'k)
    have hlog_ge6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_20000 hk_20000
    have hk_diff2 : k' + 2 ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) - (k' : ℝ) := by linarith
      exact_mod_cast (show ((k' + 2 : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
    have hK2_le_k' : K₂ ≤ k' := le_trans (le_max_left _ _) hk'1
    rw [← hT_eq_Icc]
    have hT_k'1_pos : 0 < T (k' + 1) := hT_pos (k' + 1) (by omega)
    have hgeom := hT_geom (k' + 1) k (by omega) (by omega)
    have hLk_ge : r * (1 + r) ^ (k - (k' + 1)) ≤ (L k : ℝ) / T (k' + 1) := by
      refine (le_div_iff₀ hT_k'1_pos).mpr ?_
      calc r * (1 + r) ^ (k - (k' + 1)) * T (k' + 1)
          = r * ((1 + r) ^ (k - (k' + 1)) * T (k' + 1)) := by ring
        _ ≤ r * T k := mul_le_mul_of_nonneg_left hgeom hr.le
        _ ≤ (L k : ℝ) := hLm_ge k (by omega)
    have hexp_le_pow : Real.exp (η * (Real.log k / 3 - 1)) ≤ (1 + r) ^ (k - (k' + 1)) := by
      have hpow_exp : (1 + r) ^ (k - (k' + 1)) = Real.exp (η * ((k - (k' + 1) : ℕ) : ℝ)) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
      rw [hpow_exp]
      refine Real.exp_le_exp.mpr ?_
      have hcast : ((k - (k' + 1) : ℕ) : ℝ) = (k : ℝ) - (k' : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast]
      nlinarith
    have hexp_quad : C_past * (Real.log k) ^ 2 ≤ r * Real.exp (η * (Real.log k / 3 - 1)) := by
      have hsplit : Real.exp (η * (Real.log k / 3 - 1)) =
          Real.exp (-η) * (Real.exp ((η / 6) * Real.log k)) ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring
      rw [hsplit]
      have hlin : (η / 6) * Real.log k ≤ Real.exp ((η / 6) * Real.log k) := by
        linarith [Real.add_one_le_exp ((η / 6) * Real.log k)]
      have hsq : ((η / 6) * Real.log k) ^ 2 ≤ (Real.exp ((η / 6) * Real.log k)) ^ 2 :=
        pow_le_pow_left₀ (by nlinarith) hlin 2
      dsimp [C_past]
      have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.le (Real.exp_pos (-η)).le)
      linarith [show r * Real.exp (-η) * ((η / 6) * Real.log k) ^ 2 =
        r * Real.exp (-η) * (η / 6) ^ 2 * (Real.log k) ^ 2 by ring]
    have hlog_thr : (2 + ε) / C_past ≤ Real.log k := by
      have hk_thr : Nat.ceil (Real.exp ((2 + ε) / C_past)) + 1 ≤ k :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hk'1 hk'k)
      have hexp_le : Real.exp ((2 + ε) / C_past) ≤ (k : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil _ ≤ k by omega))
      simpa using Real.log_le_log (Real.exp_pos _) hexp_le
    calc (2 + ε) * Real.log k
        ≤ C_past * (Real.log k) ^ 2 := by
          have : 2 + ε ≤ C_past * Real.log k := (div_le_iff₀' hC_past_pos).mp hlog_thr
          nlinarith
      _ ≤ r * Real.exp (η * (Real.log k / 3 - 1)) := hexp_quad
      _ ≤ r * (1 + r) ^ (k - (k' + 1)) := mul_le_mul_of_nonneg_left hexp_le_pow hr.le
      _ ≤ (L k : ℝ) / T (k' + 1) := hLk_ge
  · intro k k' hk'1 hk'k hgap
    have hk_20000 : 20000 ≤ k :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hk'1 hk'k)
    have hlog_ge6 : (6 : ℝ) ≤ Real.log k := six_le_log_of_ge_20000 hk_20000
    have hk_diff2 : k' + 2 ≤ k := by
      have : (2 : ℝ) ≤ (k : ℝ) - (k' : ℝ) := by linarith
      exact_mod_cast (show ((k' + 2 : ℕ) : ℝ) ≤ (k : ℝ) by push_cast; linarith)
    have hK2_le_k' : K₂ ≤ k' := le_trans (le_max_left _ _) hk'1
    let M_sub : ℝ := ∑ j ∈ Finset.Ico (k' + 1) k, (L j : ℝ)
    have hM_sub_pos : 0 < M_sub := by
      have hl1 : (1 : ℝ) ≤ (L (k' + 1) : ℝ) := by exact_mod_cast hL_pos (k' + 1) (by omega)
      have hle : (L (k' + 1) : ℝ) ≤ M_sub :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      linarith
    have hM_le_T : M_sub ≤ T k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (by omega) le_rfl)
        fun _ _ _ ↦ Nat.cast_nonneg _
    refine (le_div_iff₀ hM_sub_pos).mpr ?_
    calc 2 * (r / 2) * M_sub = r * M_sub := by ring
      _ ≤ r * T k := mul_le_mul_of_nonneg_left hM_le_T hr.le
      _ ≤ (L k : ℝ) := hLm_ge k (by omega)

end LocalLimit

end Papers.arxiv_2205_14996
