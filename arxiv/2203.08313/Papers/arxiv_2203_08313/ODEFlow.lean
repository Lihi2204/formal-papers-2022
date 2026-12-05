module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis, "A
   note on the multivariate generalization of a basic simple inequality", arXiv:2203.08313v2,
   https://arxiv.org/abs/2203.08313. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.LocalFlow
import TauCeti.Analysis.ODE.Regularity

/-!
# Maximal Flow, Smooth Data Dependence, and Phase-Line Analysis of the Multivariate Logistic ODE

This module formalizes the polynomial autonomous vector field, maximal two-sided existence
interval, maximal smooth solution, flow cocycle law, joint $C^\infty$ dependence on parameters and
initial data, and phase-line invariance / global continuation regimes for the multivariate logistic
Cauchy problem
$$
  y'(t) = (-1)^{n + 1} y(t) \prod_{i=1}^n \left(1 - \frac{y(t)}{k_i}\right), \qquad y(0) = y_0,
$$
associated with ascending positive carrying-capacity parameters $0 < k_1 < \dots < k_n$, under
standard Lean axioms. The blow-up separation-of-variables formulas and strict time upper bounds are
formalized in `Papers.arxiv-2203.08313.ODEBlowup`.

## Main declarations

* `Papers.arxiv_2203_08313.odeField`, `Papers.arxiv_2203_08313.contDiff_odeField`,
  `Papers.arxiv_2203_08313.locallyLipschitz_odeField`,
  `Papers.arxiv_2203_08313.odeField_eq_zero_iff`: the polynomial autonomous vector field, its
  smoothness and local Lipschitz regularity, standard logistic ($n = 1$) and strong-Allee ($n = 2$)
  specializations, equilibrium zeros, and sign/nonvanishing laws on phase-line intervals.
* `Papers.arxiv_2203_08313.negMaxTime`, `Papers.arxiv_2203_08313.posMaxTime`,
  `Papers.arxiv_2203_08313.maximalInterval`, `Papers.arxiv_2203_08313.maximalSol`:
  maximal backward and forward existence horizons in `ENNReal`, the open preconnected maximal
  existence interval, and the unique smooth maximal trajectory, together with maximality,
  uniqueness on arbitrary preconnected intervals, and the two-sided flow cocycle law.
* `Papers.arxiv_2203_08313.maximalDataDomain`,
  `Papers.arxiv_2203_08313.isOpen_maximalDataDomain`,
  `Papers.arxiv_2203_08313.contDiffOn_maximalSol_data`: openness of the joint parameter-state-time
  domain and joint $C^\infty$ dependence of the maximal solution on `(k, y₀, t)`.
* `Papers.arxiv_2203_08313.maximalSol_mem_Iio_zero`,
  `Papers.arxiv_2203_08313.maximalSol_mem_singleton_zero`,
  `Papers.arxiv_2203_08313.maximalSol_mem_Ioo_zero_first`,
  `Papers.arxiv_2203_08313.maximalSol_mem_singleton_param`,
  `Papers.arxiv_2203_08313.maximalSol_mem_Ioo_adj`,
  `Papers.arxiv_2203_08313.maximalSol_mem_Ioi_last`: time-invariance of all equilibria and open
  phase-line intervals, monotonicity in the escape regimes, and the four global/half-global
  existence regimes `negMaxTime_eq_top_of_neg_odd`, `posMaxTime_eq_top_of_neg_even`,
  `posMaxTime_eq_top_of_gt_last`, and `maximalInterval_eq_univ_of_mem_Icc`.

## Source correspondence

* Source file: `BG2022_arXiv_v2.tex` (`arXiv:2203.08313v2`),
  Section 2, Subsection 2.1.
* Cauchy problem : `odeField`, `odeField_fin_one`, `odeField_fin_two`,
  `maximalInterval`, `maximalSol`, `hasDerivAt_maximalSol`, `contDiffOn_maximalSol`,
  `contDiffOn_maximalSol_data`.
* Phase line : phase-line invariance lemmas and the four global/half-global
  continuation theorems.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2203_08313

/-! ### 1. Autonomous Vector Field and Phase-Line Sign Structure -/

/-- The autonomous polynomial vector field
$f(y) = (-1)^{n + 1} y \prod_{i=0}^{n-1} (1 - y / k_i)$ governing the multivariate logistic ODE. -/
noncomputable def odeField {n : ℕ} (k : Fin n → ℝ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) * y * ∏ i : Fin n, (1 - y / k i)

/-- Unapplied defining equality for `odeField`. -/
theorem odeField_def {n : ℕ} (k : Fin n → ℝ) :
    odeField k = fun y ↦ (-1 : ℝ) ^ (n + 1) * y * ∏ i : Fin n, (1 - y / k i) := rfl

/-- Pointwise evaluation formula for `odeField`. -/
@[simp, grind =]
theorem odeField_apply {n : ℕ} (k : Fin n → ℝ) (y : ℝ) :
    odeField k y = (-1 : ℝ) ^ (n + 1) * y * ∏ i : Fin n, (1 - y / k i) := rfl

/-- For a single carrying capacity ($n = 1$), `odeField` reduces to the standard Verhulst logistic
growth rate $y (1 - y / k_0)$. -/
theorem odeField_fin_one (k : Fin 1 → ℝ) (y : ℝ) :
    odeField k y = y * (1 - y / k 0) := by
  simp [odeField]

/-- For two carrying capacities ($n = 2$), `odeField` reduces to the logistic growth rate with
strong Allee effect $-y (1 - y / k_0) (1 - y / k_1)$. -/
theorem odeField_fin_two (k : Fin 2 → ℝ) (y : ℝ) :
    odeField k y = -y * (1 - y / k 0) * (1 - y / k 1) := by
  simp [odeField, Fin.prod_univ_two]
  ring

/-- For fixed parameters `k`, `odeField k` is smooth ($C^\infty$) on `ℝ`. -/
theorem contDiff_odeField {n : ℕ} (k : Fin n → ℝ) : ContDiff ℝ ∞ (odeField k) := by
  rw [odeField_def]
  refine (contDiff_const.mul contDiff_id).mul ?_
  exact contDiff_prod fun i _ ↦ contDiff_const.sub (contDiff_id.div_const (k i))

/-- For fixed parameters `k`, `odeField k` is locally Lipschitz on `ℝ`. -/
theorem locallyLipschitz_odeField {n : ℕ} (k : Fin n → ℝ) : LocallyLipschitz (odeField k) :=
  ((contDiff_odeField k).of_le (by simp)).locallyLipschitz

/-- The origin `0` is always an equilibrium of `odeField k`. -/
theorem odeField_zero {n : ℕ} (k : Fin n → ℝ) : odeField k 0 = 0 := by
  simp [odeField]

/-- Every positive parameter `k i` is an equilibrium of `odeField k`. -/
theorem odeField_apply_param {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i) (i : Fin n) :
    odeField k (k i) = 0 := by
  rw [odeField_apply]
  have hprod : ∏ j : Fin n, (1 - k i / k j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by rw [div_self (hk_pos i).ne', sub_self])
  rw [hprod, mul_zero]

/-- When all parameters `k i` are strictly positive, the zeros of `odeField k` are precisely `0`
and the parameters `k i`. -/
theorem odeField_eq_zero_iff {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i) {y : ℝ} :
    odeField k y = 0 ↔ y = 0 ∨ ∃ i : Fin n, y = k i := by
  rw [odeField_apply, mul_eq_zero, mul_eq_zero, Finset.prod_eq_zero_iff]
  have hsign : ((-1 : ℝ) ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  simp only [hsign, false_or, Finset.mem_univ, true_and]
  refine or_congr_right ⟨fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hi⟩ ↦ ⟨i, ?_⟩⟩
  · have hki : (k i : ℝ) ≠ 0 := (hk_pos i).ne'
    have : y / k i = 1 := (sub_eq_zero.mp hi).symm
    exact (div_eq_one_iff_eq hki).mp this
  · rw [hi, div_self (hk_pos i).ne', sub_self]

/-- On `(-∞, 0)` with odd `n` and positive parameters `k`, `odeField k y` is strictly negative. -/
theorem odeField_neg_of_neg_odd {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hn_odd : Odd n) {y : ℝ} (hy : y < 0) : odeField k y < 0 := by
  rw [odeField_apply, hn_odd.add_one.neg_one_pow, one_mul]
  have hprod : 0 < ∏ i : Fin n, (1 - y / k i) := Finset.prod_pos fun i _ ↦ by
    have hdiv : y / k i < 0 := div_neg_of_neg_of_pos hy (hk_pos i)
    linarith
  exact mul_neg_of_neg_of_pos hy hprod

/-- On `(-∞, 0)` with even `n` and positive parameters `k`, `odeField k y` is strictly positive. -/
theorem odeField_pos_of_neg_even {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hn_even : Even n) {y : ℝ} (hy : y < 0) : 0 < odeField k y := by
  rw [odeField_apply, hn_even.add_one.neg_one_pow]
  have hprod : 0 < ∏ i : Fin n, (1 - y / k i) := Finset.prod_pos fun i _ ↦ by
    have hdiv : y / k i < 0 := div_neg_of_neg_of_pos hy (hk_pos i)
    linarith
  have hy' : 0 < -1 * y := by linarith
  exact mul_pos hy' hprod

/-- Above the largest carrying capacity `k ⟨n - 1, _⟩`, `odeField k y` is strictly negative for
both odd and even `n`. -/
theorem odeField_neg_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hk_mono : StrictMono k) {y : ℝ} (hy : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y) :
    odeField k y < 0 := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hy_pos : 0 < y := (hk_pos ilast).trans hy
  have hfac : ∀ i : Fin n, 1 - y / k i = (-1 : ℝ) * (y / k i - 1) := fun _ ↦ by ring
  have hprod_eq : ∏ i : Fin n, (1 - y / k i) = (-1 : ℝ) ^ n * ∏ i : Fin n, (y / k i - 1) := by
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsign : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n = -1 := by
    rw [← pow_add, show n + 1 + n = 2 * n + 1 by omega, pow_add, pow_mul]
    norm_num
  have hprod_pos : 0 < ∏ i : Fin n, (y / k i - 1) := Finset.prod_pos fun i _ ↦ by
    have hki_le : k i ≤ k ilast := hk_mono.monotone (Nat.le_sub_one_of_lt i.2)
    have hki_lt : k i < y := hki_le.trans_lt hy
    exact sub_pos.mpr ((one_lt_div (hk_pos i)).mpr hki_lt)
  calc odeField k y = (-1 : ℝ) ^ (n + 1) * y * ((-1 : ℝ) ^ n * ∏ i : Fin n, (y / k i - 1)) := by
        rw [odeField_apply, hprod_eq]
    _ = -1 * (y * ∏ i : Fin n, (y / k i - 1)) := by
        calc (-1 : ℝ) ^ (n + 1) * y * ((-1 : ℝ) ^ n * ∏ i : Fin n, (y / k i - 1))
            = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ n) * (y * ∏ i : Fin n, (y / k i - 1)) := by ring
          _ = -1 * (y * ∏ i : Fin n, (y / k i - 1)) := by rw [hsign]
    _ < 0 := by
        have := mul_pos hy_pos hprod_pos
        linarith

/-- On `(0, k ⟨0, hn⟩)`, `odeField k y` is nonvanishing. -/
theorem odeField_ne_zero_of_mem_Ioo_zero_first {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y : ℝ}
    (hy : y ∈ Ioo 0 (k ⟨0, hn⟩)) : odeField k y ≠ 0 := by
  intro h0
  rw [odeField_eq_zero_iff hk_pos] at h0
  rcases h0 with rfl | ⟨i, rfl⟩
  · exact lt_irrefl 0 hy.1
  · exact not_lt_of_ge (hk_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hy.2

/-- On each open subinterval `(k i.castSucc, k i.succ)` between consecutive carrying capacities,
`odeField k y` is nonvanishing. -/
theorem odeField_ne_zero_of_mem_Ioo_castSucc_succ {n : ℕ} {k : Fin (n + 1) → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) (i : Fin n) {y : ℝ}
    (hy : y ∈ Ioo (k i.castSucc) (k i.succ)) : odeField k y ≠ 0 := by
  intro h0
  rw [odeField_eq_zero_iff hk_pos] at h0
  rcases h0 with rfl | ⟨j, rfl⟩
  · exact absurd (hy.1.trans' (hk_pos i.castSucc)) (lt_irrefl 0)
  · rcases le_or_gt j i.castSucc with hj | hj
    · exact not_lt_of_ge (hk_mono.monotone hj) hy.1
    · have hsucc : i.succ ≤ j := hj
      exact not_lt_of_ge (hk_mono.monotone hsucc) hy.2

/-- On each open subinterval `(k ⟨j, _⟩, k ⟨j + 1, _⟩)` (`j + 1 < n`), `odeField k y` is
nonvanishing. -/
theorem odeField_ne_zero_of_mem_Ioo_adj {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hk_mono : StrictMono k) {j : ℕ} (hj : j + 1 < n) {y : ℝ}
    (hy : y ∈ Ioo (k ⟨j, Nat.lt_of_succ_lt hj⟩) (k ⟨j + 1, hj⟩)) : odeField k y ≠ 0 := by
  intro h0
  rw [odeField_eq_zero_iff hk_pos] at h0
  rcases h0 with rfl | ⟨i, rfl⟩
  · exact absurd (hy.1.trans' (hk_pos ⟨j, Nat.lt_of_succ_lt hj⟩)) (lt_irrefl 0)
  · rcases Nat.le_or_ge i.1 j with hij | hij
    · have hle : i ≤ ⟨j, Nat.lt_of_succ_lt hj⟩ := hij
      exact not_lt_of_ge (hk_mono.monotone hle) hy.1
    · rcases hij.eq_or_lt with heq | hlt
      · have hi_eq : i = ⟨j, Nat.lt_of_succ_lt hj⟩ := Fin.ext heq.symm
        have hy1 := hy.1
        rw [← hi_eq] at hy1
        exact lt_irrefl _ hy1
      · have hle : (⟨j + 1, hj⟩ : Fin n) ≤ i := hlt
        exact not_lt_of_ge (hk_mono.monotone hle) hy.2

/-! ### 2. Maximal Existence Interval, Maximal Smooth Solution & Smooth Data Dependence -/

section ForwardMaximalHelpers

private lemma locallyLipschitzOn_univ_of {v : ℝ → ℝ} (hv : LocallyLipschitz v) :
    LocallyLipschitzOn univ v :=
  locallyLipschitzOn_univ.mpr hv

private lemma forwardMaxHorizon_pos {v : ℝ → ℝ} (hv : LocallyLipschitz v) (y₀ : ℝ) :
    0 < sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) := by
  obtain ⟨δ, hδ, hδ_mem⟩ := ODE.exists_gt_mem_forwardExistenceSet isOpen_univ
    (locallyLipschitzOn_univ_of hv) (ODE.zero_mem_forwardExistenceSet (mem_univ y₀))
  exact (ENNReal.ofReal_pos.mpr hδ).trans_le (le_sSup ⟨δ, hδ_mem, rfl⟩)

private lemma ofReal_lt_forwardMaxHorizon_iff {v : ℝ → ℝ} (hv : LocallyLipschitz v)
    {y₀ t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal t < sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) ↔
      t ∈ ODE.forwardExistenceSet v univ y₀ := by
  constructor
  · intro hlt
    obtain ⟨_, ⟨s, hs, rfl⟩, hts⟩ := lt_sSup_iff.mp hlt
    have hlt_real : t < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hts
    exact ODE.icc_subset_forwardExistenceSet hs ⟨ht, hlt_real.le⟩
  · intro ht_mem
    obtain ⟨t', htt', ht'_mem⟩ := ODE.exists_gt_mem_forwardExistenceSet isOpen_univ
      (locallyLipschitzOn_univ_of hv) ht_mem
    exact ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htt')).mpr htt').trans_le
      (le_sSup ⟨t', ht'_mem, rfl⟩)

private noncomputable def forwardMaxSol (v : ℝ → ℝ) (y₀ : ℝ) (t : ℝ) : ℝ :=
  by classical
     exact if ht : t ∈ ODE.forwardExistenceSet v univ y₀ then ht.choose t else y₀

private lemma forwardMaxSol_eq_of_isLocalForwardODESol {v : ℝ → ℝ} (hv : LocallyLipschitz v)
    {y₀ T : ℝ} {x : ℝ → ℝ} (hx : ODE.IsLocalForwardODESol v univ y₀ T x)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    forwardMaxSol v y₀ t = x t := by
  classical
  have ht_mem : t ∈ ODE.forwardExistenceSet v univ y₀ := ⟨x, hx.restrict_Icc ht.1 ht.2⟩
  dsimp only [forwardMaxSol]
  rw [dite_eq_left ht_mem]
  exact ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_univ_of hv)
    ht_mem.choose_spec (hx.restrict_Icc ht.1 ht.2) ⟨ht.1, le_rfl⟩

private lemma forwardMaxSol_zero (v : ℝ → ℝ) (y₀ : ℝ) : forwardMaxSol v y₀ 0 = y₀ := by
  classical
  have h0 : (0 : ℝ) ∈ ODE.forwardExistenceSet v univ y₀ :=
    ODE.zero_mem_forwardExistenceSet (mem_univ y₀)
  dsimp only [forwardMaxSol]
  rw [dite_eq_left h0]
  exact h0.choose_spec.apply_zero

private lemma hasDerivWithinAt_forwardMaxSol {v : ℝ → ℝ} (hv : LocallyLipschitz v) (y₀ : ℝ)
    {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ENNReal.ofReal t < sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀)) :
    HasDerivWithinAt (forwardMaxSol v y₀) (v (forwardMaxSol v y₀ t)) (Ici 0) t := by
  have ht_mem : t ∈ ODE.forwardExistenceSet v univ y₀ :=
    (ofReal_lt_forwardMaxHorizon_iff hv ht0).mp ht
  obtain ⟨t', htt', x, hx⟩ := ODE.exists_gt_mem_forwardExistenceSet isOpen_univ
    (locallyLipschitzOn_univ_of hv) ht_mem
  have hmem_nhds : Icc 0 t' ∈ 𝓝[Ici 0] t :=
    mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds htt'))
      fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  have hcongr : EqOn (forwardMaxSol v y₀) x (Icc 0 t') := fun s hs ↦
    forwardMaxSol_eq_of_isLocalForwardODESol hv hx hs
  have hxt : forwardMaxSol v y₀ t = x t := hcongr ⟨ht0, htt'.le⟩
  rw [hxt]
  exact ((hx.hasDerivWithinAt ⟨ht0, htt'.le⟩).congr hcongr hxt).mono_of_mem_nhdsWithin hmem_nhds

private lemma hasDerivAt_forwardMaxSol {v : ℝ → ℝ} (hv : LocallyLipschitz v) (y₀ : ℝ)
    {t : ℝ} (ht0 : 0 < t)
    (ht : ENNReal.ofReal t < sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀)) :
    HasDerivAt (forwardMaxSol v y₀) (v (forwardMaxSol v y₀ t)) t :=
  (hasDerivWithinAt_forwardMaxSol hv y₀ ht0.le ht).hasDerivAt (Ici_mem_nhds ht0)

private lemma exists_localForwardODESol_of_backward {v : ℝ → ℝ} {y₀ T : ℝ} {z : ℝ → ℝ}
    (hT : 0 ≤ T) (hz0 : z 0 = y₀)
    (hz : ∀ s ∈ Icc (-T) 0, HasDerivWithinAt z (v (z s)) (Icc (-T) 0) s) :
    ODE.IsLocalForwardODESol (-v) univ y₀ T (fun s ↦ z (-s)) := by
  refine ⟨hT, by simpa using hz0, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
  have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc 0 T) (Icc (-T) 0) :=
    fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hcomp := (hz (-s) (hmaps hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps
  simpa only [Function.comp_def, Pi.neg_apply, smul_eq_mul, mul_neg_one, neg_mul, one_mul]
    using hcomp

private lemma mem_forwardExistenceSet_of_isPreconnected {v : ℝ → ℝ} (hv : LocallyLipschitz v)
    {J : Set ℝ} (hJ : IsPreconnected J) (h0 : 0 ∈ J) {z : ℝ → ℝ} {y₀ : ℝ}
    (hz0 : z 0 = y₀) (hz : ∀ t ∈ J, HasDerivWithinAt z (v (z t)) J t)
    {t : ℝ} (ht : t ∈ J) (ht0 : 0 ≤ t) :
    t ∈ ODE.forwardExistenceSet v univ y₀ ∧
      ∀ s ∈ Icc 0 t, z s = forwardMaxSol v y₀ s := by
  have hsub : Icc 0 t ⊆ J := hJ.ordConnected.out h0 ht
  have hsol : ODE.IsLocalForwardODESol v univ y₀ t z :=
    ⟨ht0, hz0, fun _ _ ↦ mem_univ _, fun s hs ↦ (hz s (hsub hs)).mono hsub⟩
  exact ⟨⟨z, hsol⟩, fun s hs ↦ (forwardMaxSol_eq_of_isLocalForwardODESol hv hsol hs).symm⟩

end ForwardMaximalHelpers

/-- The maximal backward existence horizon $\varepsilon_1 \in (0, \infty]$ of the Cauchy problem
for `odeField k` starting at `y₀`, defined as the supremum of `ENNReal.ofReal T` over all local
forward existence horizons `T` of the time-reversed field `-odeField k`. -/
noncomputable def negMaxTime {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (-odeField k) Set.univ y₀)

/-- Unapplied defining equality for `negMaxTime`. -/
theorem negMaxTime_def {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    negMaxTime k y₀ =
      sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (-odeField k) Set.univ y₀) := rfl

/-- The maximal forward existence horizon $\varepsilon_2 \in (0, \infty]$ of the Cauchy problem
for `odeField k` starting at `y₀`, defined as the supremum of `ENNReal.ofReal T` over all local
forward existence horizons `T` of `odeField k`. -/
noncomputable def posMaxTime {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) : ENNReal :=
  sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (odeField k) Set.univ y₀)

/-- Unapplied defining equality for `posMaxTime`. -/
theorem posMaxTime_def {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    posMaxTime k y₀ =
      sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (odeField k) Set.univ y₀) := rfl

/-- The maximal open existence interval $(-\varepsilon_1, \varepsilon_2) \subseteq \mathbb{R}$
of the Cauchy problem for `odeField k` with initial value `y₀`. -/
def maximalInterval {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) : Set ℝ :=
  {t : ℝ | ENNReal.ofReal (-t) < negMaxTime k y₀ ∧ ENNReal.ofReal t < posMaxTime k y₀}

/-- Unapplied defining equality for `maximalInterval`. -/
theorem maximalInterval_def {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    maximalInterval k y₀ =
      {t : ℝ | ENNReal.ofReal (-t) < negMaxTime k y₀ ∧ ENNReal.ofReal t < posMaxTime k y₀} := rfl

/-- Membership characterization for `maximalInterval`. -/
@[simp, grind =]
theorem mem_maximalInterval_iff {n : ℕ} {k : Fin n → ℝ} {y₀ t : ℝ} :
    t ∈ maximalInterval k y₀ ↔
      ENNReal.ofReal (-t) < negMaxTime k y₀ ∧ ENNReal.ofReal t < posMaxTime k y₀ := Iff.rfl

/-- The unique maximal solution $y : (-\varepsilon_1, \varepsilon_2) \to \mathbb{R}$ of the
Cauchy problem for `odeField k` starting at `y₀`, glued at `t = 0` from the forward maximal
trajectory on `[0, \varepsilon_2)` and the time-reversed forward trajectory of `-odeField k` on
`(-\varepsilon_1, 0]`. -/
noncomputable def maximalSol {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) (t : ℝ) : ℝ :=
  by classical
     exact if 0 ≤ t then
       if ht : t ∈ ODE.forwardExistenceSet (odeField k) Set.univ y₀ then ht.choose t else y₀
     else
       if ht : (-t) ∈ ODE.forwardExistenceSet (-odeField k) Set.univ y₀ then ht.choose (-t)
       else y₀

/-- Unapplied defining equality for `maximalSol`. -/
theorem maximalSol_def {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    maximalSol k y₀ = fun t ↦ by
      classical
      exact if 0 ≤ t then
        if ht : t ∈ ODE.forwardExistenceSet (odeField k) Set.univ y₀ then ht.choose t else y₀
      else
        if ht : (-t) ∈ ODE.forwardExistenceSet (-odeField k) Set.univ y₀ then ht.choose (-t)
        else y₀ := rfl

private lemma maximalSol_eq_pos_branch {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    maximalSol k y₀ t = forwardMaxSol (odeField k) y₀ t := by
  classical
  simp only [maximalSol, forwardMaxSol, ite_eq_left ht]

private lemma maximalSol_eq_neg_branch {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    maximalSol k y₀ t = forwardMaxSol (-odeField k) y₀ (-t) := by
  classical
  rcases ht.eq_or_lt with rfl | hlt
  · simp only [maximalSol, le_refl, ↓reduceIte, neg_zero]
    have h0f : (0 : ℝ) ∈ ODE.forwardExistenceSet (odeField k) Set.univ y₀ :=
      ODE.zero_mem_forwardExistenceSet (mem_univ y₀)
    have h0b : (0 : ℝ) ∈ ODE.forwardExistenceSet (-odeField k) Set.univ y₀ :=
      ODE.zero_mem_forwardExistenceSet (mem_univ y₀)
    dsimp only [forwardMaxSol]
    rw [dite_eq_left h0f, dite_eq_left h0b, h0f.choose_spec.apply_zero, h0b.choose_spec.apply_zero]
  · simp only [maximalSol, forwardMaxSol, ite_eq_right (not_le.mpr hlt)]

/-- At `t = 0`, `maximalSol k y₀ 0 = y₀`. -/
@[simp]
theorem maximalSol_zero {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) : maximalSol k y₀ 0 = y₀ := by
  rw [maximalSol_eq_pos_branch k y₀ le_rfl, forwardMaxSol_zero]

/-- The maximal backward existence time is strictly positive. -/
theorem negMaxTime_pos {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) : 0 < negMaxTime k y₀ :=
  forwardMaxHorizon_pos (locallyLipschitz_odeField k).neg y₀

/-- The maximal forward existence time is strictly positive. -/
theorem posMaxTime_pos {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) : 0 < posMaxTime k y₀ :=
  forwardMaxHorizon_pos (locallyLipschitz_odeField k) y₀

/-- Zero always lies in `maximalInterval k y₀`. -/
theorem zero_mem_maximalInterval {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    (0 : ℝ) ∈ maximalInterval k y₀ := by
  rw [mem_maximalInterval_iff, neg_zero, ENNReal.ofReal_zero]
  exact ⟨negMaxTime_pos k y₀, posMaxTime_pos k y₀⟩

/-- Nonnegative points of `maximalInterval k y₀` are characterized by
`ENNReal.ofReal t < posMaxTime k y₀`. -/
theorem mem_maximalInterval_of_nonneg {n : ℕ} {k : Fin n → ℝ} {y₀ t : ℝ} (ht : 0 ≤ t) :
    t ∈ maximalInterval k y₀ ↔ ENNReal.ofReal t < posMaxTime k y₀ := by
  rw [mem_maximalInterval_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [ENNReal.ofReal_of_nonpos (neg_nonpos.mpr ht)]
  exact negMaxTime_pos k y₀

/-- Nonpositive points of `maximalInterval k y₀` are characterized by
`ENNReal.ofReal (-t) < negMaxTime k y₀`. -/
theorem mem_maximalInterval_of_nonpos {n : ℕ} {k : Fin n → ℝ} {y₀ t : ℝ} (ht : t ≤ 0) :
    t ∈ maximalInterval k y₀ ↔ ENNReal.ofReal (-t) < negMaxTime k y₀ := by
  rw [mem_maximalInterval_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rw [ENNReal.ofReal_of_nonpos ht]
  exact posMaxTime_pos k y₀

/-- Characterization of nonnegative membership in `maximalInterval` via
`ODE.forwardExistenceSet`. -/
theorem mem_maximalInterval_iff_forwardExistenceSet {n : ℕ} {k : Fin n → ℝ} {y₀ t : ℝ}
    (ht : 0 ≤ t) :
    t ∈ maximalInterval k y₀ ↔ t ∈ ODE.forwardExistenceSet (odeField k) univ y₀ := by
  rw [mem_maximalInterval_of_nonneg ht]
  exact ofReal_lt_forwardMaxHorizon_iff (locallyLipschitz_odeField k) ht

/-- Characterization of nonpositive membership in `maximalInterval` via
`ODE.forwardExistenceSet (-odeField k)`. -/
theorem mem_maximalInterval_iff_backwardExistenceSet {n : ℕ} {k : Fin n → ℝ} {y₀ t : ℝ}
    (ht : t ≤ 0) :
    t ∈ maximalInterval k y₀ ↔ (-t) ∈ ODE.forwardExistenceSet (-odeField k) univ y₀ := by
  rw [mem_maximalInterval_of_nonpos ht]
  exact ofReal_lt_forwardMaxHorizon_iff (locallyLipschitz_odeField k).neg (neg_nonneg.mpr ht)

/-- `maximalInterval k y₀` is open in `ℝ`. -/
theorem isOpen_maximalInterval {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    IsOpen (maximalInterval k y₀) := by
  have h1 : IsOpen {t : ℝ | ENNReal.ofReal (-t) < negMaxTime k y₀} :=
    isOpen_Iio.preimage (ENNReal.continuous_ofReal.comp continuous_neg)
  have h2 : IsOpen {t : ℝ | ENNReal.ofReal t < posMaxTime k y₀} :=
    isOpen_Iio.preimage ENNReal.continuous_ofReal
  exact h1.inter h2

/-- `maximalInterval k y₀` is order-connected (an interval). -/
theorem ordConnected_maximalInterval {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    (maximalInterval k y₀).OrdConnected := by
  refine ⟨fun a ha b hb t ht ↦ ?_⟩
  rw [mem_maximalInterval_iff] at ha hb ⊢
  refine ⟨?_, ?_⟩
  · have hneg : -t ≤ -a := neg_le_neg ht.1
    exact (ENNReal.ofReal_le_ofReal hneg).trans_lt ha.1
  · exact (ENNReal.ofReal_le_ofReal ht.2).trans_lt hb.2

/-- `maximalInterval k y₀` is preconnected. -/
theorem isPreconnected_maximalInterval {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    IsPreconnected (maximalInterval k y₀) :=
  (ordConnected_maximalInterval k y₀).isPreconnected

/-- `maximalInterval k y₀` is convex. -/
theorem convex_maximalInterval {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    Convex ℝ (maximalInterval k y₀) :=
  (ordConnected_maximalInterval k y₀).convex

/-- At every point `t ∈ maximalInterval k y₀`, `maximalSol k y₀` satisfies the ODE
`(maximalSol k y₀)'(t) = odeField k (maximalSol k y₀ t)`. -/
theorem hasDerivAt_maximalSol {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) {t : ℝ}
    (ht : t ∈ maximalInterval k y₀) :
    HasDerivAt (maximalSol k y₀) (odeField k (maximalSol k y₀ t)) t := by
  have hv := locallyLipschitz_odeField k
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hmem_back :
        ENNReal.ofReal (-t) <
          sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (-odeField k) univ y₀) := ht.1
    have hd_back : HasDerivAt (forwardMaxSol (-odeField k) y₀)
        ((-odeField k) (forwardMaxSol (-odeField k) y₀ (-t))) (-t) :=
      hasDerivAt_forwardMaxSol hv.neg y₀ (neg_pos.mpr hlt) hmem_back
    have hcomp := hd_back.comp t (hasDerivAt_neg t)
    have heq : (fun u ↦ forwardMaxSol (-odeField k) y₀ (-u)) =ᶠ[𝓝 t] maximalSol k y₀ := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      exact (maximalSol_eq_neg_branch k y₀ hu.le).symm
    have hval : maximalSol k y₀ t = forwardMaxSol (-odeField k) y₀ (-t) :=
      maximalSol_eq_neg_branch k y₀ hlt.le
    rw [hval]
    refine (hcomp.congr_of_eventuallyEq heq.symm).congr_deriv ?_
    simp [Pi.neg_apply]
  · have hpos0 : ENNReal.ofReal 0 <
        sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (odeField k) univ y₀) := by
      simpa [posMaxTime_def] using posMaxTime_pos k y₀
    have hneg0 : ENNReal.ofReal 0 <
        sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (-odeField k) univ y₀) := by
      simpa [negMaxTime_def] using negMaxTime_pos k y₀
    have hd_pos : HasDerivWithinAt (forwardMaxSol (odeField k) y₀)
        (odeField k y₀) (Ici 0) 0 := by
      simpa [forwardMaxSol_zero] using hasDerivWithinAt_forwardMaxSol hv y₀ le_rfl hpos0
    have hd_back : HasDerivWithinAt (forwardMaxSol (-odeField k) y₀)
        ((-odeField k) y₀) (Ici 0) 0 := by
      simpa [forwardMaxSol_zero] using hasDerivWithinAt_forwardMaxSol hv.neg y₀ le_rfl hneg0
    have hright : HasDerivWithinAt (maximalSol k y₀)
        (odeField k (maximalSol k y₀ 0)) (Ici 0) 0 := by
      rw [maximalSol_zero]
      exact hd_pos.congr (fun u hu ↦ maximalSol_eq_pos_branch k y₀ hu)
        (by rw [maximalSol_zero, forwardMaxSol_zero])
    have hleft : HasDerivWithinAt (maximalSol k y₀)
        (odeField k (maximalSol k y₀ 0)) (Iic 0) 0 := by
      have hmaps : MapsTo (fun u : ℝ ↦ -u) (Iic 0) (Ici 0) := fun u hu ↦ neg_nonneg.mpr hu
      have hd_back' : HasDerivWithinAt (forwardMaxSol (-odeField k) y₀)
          ((-odeField k) y₀) (Ici 0) (-0) := by
        simpa using hd_back
      have hcomp := hd_back'.scomp 0 (hasDerivAt_neg 0).hasDerivWithinAt hmaps
      have hcomp' : HasDerivWithinAt (fun u ↦ forwardMaxSol (-odeField k) y₀ (-u))
          (odeField k y₀) (Iic 0) 0 := by
        change HasDerivWithinAt (forwardMaxSol (-odeField k) y₀ ∘ Neg.neg) _ (Iic 0) 0
        simpa [Pi.neg_apply] using hcomp
      rw [maximalSol_zero]
      refine hcomp'.congr (fun u hu ↦ maximalSol_eq_neg_branch k y₀ hu) ?_
      rw [neg_zero, forwardMaxSol_zero, maximalSol_zero]
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · have hmem_fwd : ENNReal.ofReal t <
        sSup (ENNReal.ofReal '' ODE.forwardExistenceSet (odeField k) univ y₀) := ht.2
    have hd_fwd : HasDerivAt (forwardMaxSol (odeField k) y₀)
        (odeField k (forwardMaxSol (odeField k) y₀ t)) t :=
      hasDerivAt_forwardMaxSol hv y₀ hgt hmem_fwd
    have heq : forwardMaxSol (odeField k) y₀ =ᶠ[𝓝 t] maximalSol k y₀ := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      exact (maximalSol_eq_pos_branch k y₀ hu.le).symm
    rw [maximalSol_eq_pos_branch k y₀ hgt.le]
    exact hd_fwd.congr_of_eventuallyEq heq.symm

/-- `maximalSol k y₀` is continuous on `maximalInterval k y₀`. -/
theorem continuousOn_maximalSol {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    ContinuousOn (maximalSol k y₀) (maximalInterval k y₀) := fun _ ht ↦
  (hasDerivAt_maximalSol k y₀ ht).continuousAt.continuousWithinAt

/-- `maximalSol k y₀` is smooth ($C^\infty$) on `maximalInterval k y₀`. -/
theorem contDiffOn_maximalSol {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) :
    ContDiffOn ℝ ∞ (maximalSol k y₀) (maximalInterval k y₀) := by
  have huniq : UniqueDiffOn ℝ (maximalInterval k y₀) :=
    (isOpen_maximalInterval k y₀).uniqueDiffOn
  have hderiv : ∀ t ∈ maximalInterval k y₀,
      HasDerivWithinAt (maximalSol k y₀) (odeField k (maximalSol k y₀ t))
        (maximalInterval k y₀) t := fun t ht ↦
    (hasDerivAt_maximalSol k y₀ ht).hasDerivWithinAt
  have hs := TauCeti.contDiffOn_succ_of_hasDerivWithinAt_comp (n := (⊤ : ℕ∞)) huniq
    (contDiff_odeField k).contDiffOn (mapsTo_univ _ _) hderiv
  simpa using hs

/-- **Maximality and Uniqueness**: any solution `z` on a preconnected set `J` containing `0` with
`z 0 = y₀` has domain `J ⊆ maximalInterval k y₀` and agrees with `maximalSol k y₀` on `J`. -/
theorem subset_maximalInterval_and_eqOn {n : ℕ} {k : Fin n → ℝ} {y₀ : ℝ} {J : Set ℝ}
    (hJ : IsPreconnected J) (h0 : 0 ∈ J) {z : ℝ → ℝ} (hz0 : z 0 = y₀)
    (hz : ∀ t ∈ J, HasDerivWithinAt z (odeField k (z t)) J t) :
    J ⊆ maximalInterval k y₀ ∧ EqOn z (maximalSol k y₀) J := by
  have hv := locallyLipschitz_odeField k
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rcases le_total 0 t with ht0 | ht0
    · rw [mem_maximalInterval_iff_forwardExistenceSet ht0]
      exact (mem_forwardExistenceSet_of_isPreconnected hv hJ h0 hz0 hz ht ht0).1
    · rw [mem_maximalInterval_iff_backwardExistenceSet ht0]
      have hsub : Icc (-(-t)) 0 ⊆ J := by simpa using hJ.ordConnected.out ht h0
      have hsol : ODE.IsLocalForwardODESol (-odeField k) univ y₀ (-t) (fun s ↦ z (-s)) :=
        exists_localForwardODESol_of_backward (neg_nonneg.mpr ht0) hz0
          (fun s hs ↦ (hz s (hsub hs)).mono hsub)
      exact ⟨fun s ↦ z (-s), hsol⟩
  · rcases le_total 0 t with ht0 | ht0
    · rw [maximalSol_eq_pos_branch k y₀ ht0]
      exact (mem_forwardExistenceSet_of_isPreconnected hv hJ h0 hz0 hz ht ht0).2 t ⟨ht0, le_rfl⟩
    · rw [maximalSol_eq_neg_branch k y₀ ht0]
      have hsub : Icc (-(-t)) 0 ⊆ J := by simpa using hJ.ordConnected.out ht h0
      have hsol : ODE.IsLocalForwardODESol (-odeField k) univ y₀ (-t) (fun s ↦ z (-s)) :=
        exists_localForwardODESol_of_backward (neg_nonneg.mpr ht0) hz0
          (fun s hs ↦ (hz s (hsub hs)).mono hsub)
      have heq := forwardMaxSol_eq_of_isLocalForwardODESol hv.neg hsol ⟨neg_nonneg.mpr ht0, le_rfl⟩
      simpa using heq.symm

/-- **Uniqueness on `maximalInterval`**: any solution `z` on `maximalInterval k y₀` with `z 0 = y₀`
coincides with `maximalSol k y₀` on `maximalInterval k y₀`. -/
theorem eqOn_maximalInterval_of_hasDerivWithinAt {n : ℕ} {k : Fin n → ℝ} {y₀ : ℝ} {z : ℝ → ℝ}
    (hz0 : z 0 = y₀)
    (hz : ∀ t ∈ maximalInterval k y₀, HasDerivWithinAt z (odeField k (z t))
      (maximalInterval k y₀) t) :
    EqOn z (maximalSol k y₀) (maximalInterval k y₀) :=
  (subset_maximalInterval_and_eqOn (isPreconnected_maximalInterval k y₀)
    (zero_mem_maximalInterval k y₀) hz0 hz).2

/-- **Flow cocycle law**: shifting `maximalSol k y₀` by `t ∈ maximalInterval k y₀` maps
`maximalInterval k (maximalSol k y₀ t)` to `maximalInterval k y₀` and satisfies
`maximalSol k y₀ (t + s) = maximalSol k (maximalSol k y₀ t) s`. -/
theorem maximalSol_add {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) {t s : ℝ}
    (ht : t ∈ maximalInterval k y₀) (hs : s ∈ maximalInterval k (maximalSol k y₀ t)) :
    t + s ∈ maximalInterval k y₀ ∧
      maximalSol k y₀ (t + s) = maximalSol k (maximalSol k y₀ t) s := by
  let y₁ := maximalSol k y₀ t
  have hshift_deriv : ∀ u ∈ (fun u ↦ u + t) ⁻¹' maximalInterval k y₀,
      HasDerivWithinAt (fun r ↦ maximalSol k y₀ (r + t)) (odeField k (maximalSol k y₀ (u + t)))
        ((fun u ↦ u + t) ⁻¹' maximalInterval k y₀) u := by
    intro u hu
    have hmaps : MapsTo (fun r ↦ r + t) ((fun r ↦ r + t) ⁻¹' maximalInterval k y₀)
        (maximalInterval k y₀) := fun _ hr ↦ hr
    simpa [Function.comp_def] using
      ((hasDerivAt_maximalSol k y₀ hu).hasDerivWithinAt).scomp u
        ((hasDerivAt_id u).add_const t).hasDerivWithinAt hmaps
  let S : Set ℝ := (fun u ↦ u + t) ⁻¹' maximalInterval k y₀ ∩ maximalInterval k y₁
  have hS_conn : IsPreconnected S := by
    have hconv : Convex ℝ S :=
      ((convex_maximalInterval k y₀).affine_preimage
        (AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ t)).inter (convex_maximalInterval k y₁)
    exact hconv.isPreconnected
  have hS_0 : (0 : ℝ) ∈ S := ⟨by simpa using ht, zero_mem_maximalInterval k y₁⟩
  have hS_agree : EqOn (fun r ↦ maximalSol k y₀ (r + t)) (maximalSol k y₁) S := by
    have hres := subset_maximalInterval_and_eqOn hS_conn hS_0 (y₀ := y₁) (by simp [y₁])
      (fun u hu ↦ (hshift_deriv u hu.1).mono inter_subset_left)
    intro u hu
    exact hres.2 hu
  let K : Set ℝ := (fun r ↦ r - t) ⁻¹' maximalInterval k y₁
  have hK_open : IsOpen K :=
    (isOpen_maximalInterval k y₁).preimage (continuous_id.sub continuous_const)
  have hK_conn : IsPreconnected K := by
    have hpre : K = (· + t) '' maximalInterval k y₁ := by
      ext r; simp only [K, mem_preimage, mem_image]
      exact ⟨fun h ↦ ⟨r - t, h, sub_add_cancel r t⟩,
        fun ⟨u, hu, heq⟩ ↦ by rwa [← heq, add_sub_cancel_right]⟩
    rw [hpre]
    exact (isPreconnected_maximalInterval k y₁).image _
      (continuous_id.add continuous_const).continuousOn
  let M : Set ℝ := maximalInterval k y₀ ∪ K
  have hM_conn : IsPreconnected M := by
    refine (isPreconnected_maximalInterval k y₀).union t ht ?_ hK_conn
    change t - t ∈ maximalInterval k y₁
    rw [sub_self]
    exact zero_mem_maximalInterval k y₁
  have hM_0 : (0 : ℝ) ∈ M := Or.inl (zero_mem_maximalInterval k y₀)
  let w : ℝ → ℝ := by
    classical
    exact fun r ↦ if r ∈ maximalInterval k y₀ then maximalSol k y₀ r else maximalSol k y₁ (r - t)
  have hw_eq_left : EqOn w (maximalSol k y₀) (maximalInterval k y₀) := by
    classical
    intro r hr
    dsimp [w]
    rw [ite_eq_left hr]
  have hw_eq_right : EqOn w (fun r ↦ maximalSol k y₁ (r - t)) K := by
    classical
    intro r hr
    by_cases hr0 : r ∈ maximalInterval k y₀
    · rw [hw_eq_left hr0]
      have hmemS : r - t ∈ S := ⟨by simpa using hr0, by simpa [K] using hr⟩
      simpa using hS_agree hmemS
    · dsimp [w]
      rw [ite_eq_right hr0]
  have hw0 : w 0 = y₀ := by rw [hw_eq_left (zero_mem_maximalInterval k y₀), maximalSol_zero]
  have hw_deriv : ∀ r ∈ M, HasDerivWithinAt w (odeField k (w r)) M r := by
    intro r hr
    rcases hr with hr0 | hrK
    · have hd : HasDerivWithinAt (maximalSol k y₀) (odeField k (maximalSol k y₀ r))
          (maximalInterval k y₀) r := (hasDerivAt_maximalSol k y₀ hr0).hasDerivWithinAt
      have hwr : w r = maximalSol k y₀ r := hw_eq_left hr0
      have hd' : HasDerivWithinAt w (odeField k (w r)) (maximalInterval k y₀) r := by
        rw [hwr]
        exact hd.congr hw_eq_left hwr
      exact hd'.mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_maximalInterval k y₀).mem_nhds hr0))
    · have hmaps : MapsTo (fun u ↦ u - t) K (maximalInterval k y₁) := fun _ hu ↦ hu
      have hd : HasDerivWithinAt (fun u ↦ maximalSol k y₁ (u - t))
          (odeField k (maximalSol k y₁ (r - t))) K r := by
        simpa [Function.comp_def] using
          ((hasDerivAt_maximalSol k y₁ hrK).hasDerivWithinAt).scomp r
            ((hasDerivAt_id r).sub_const t).hasDerivWithinAt hmaps
      have hwr : w r = maximalSol k y₁ (r - t) := hw_eq_right hrK
      have hd' : HasDerivWithinAt w (odeField k (w r)) K r := by
        rw [hwr]
        exact hd.congr hw_eq_right hwr
      exact hd'.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hK_open.mem_nhds hrK))
  obtain ⟨hM_sub, hw_eq_max⟩ := subset_maximalInterval_and_eqOn hM_conn hM_0 hw0 hw_deriv
  have hts_K : t + s ∈ K := by simpa [K] using hs
  have hts_M : t + s ∈ M := Or.inr hts_K
  refine ⟨hM_sub hts_M, ?_⟩
  have h1 := hw_eq_max hts_M
  have h2 := hw_eq_right hts_K
  simpa [sub_add_cancel_left] using h1.symm.trans h2

/-- Converse direction of the flow cocycle law: if `t ∈ maximalInterval k y₀` and
`t + s ∈ maximalInterval k y₀`, then `s ∈ maximalInterval k (maximalSol k y₀ t)` and
`maximalSol k y₀ (t + s) = maximalSol k (maximalSol k y₀ t) s`. -/
theorem mem_maximalInterval_shift_of_add {n : ℕ} (k : Fin n → ℝ) (y₀ : ℝ) {t s : ℝ}
    (ht : t ∈ maximalInterval k y₀) (hts : t + s ∈ maximalInterval k y₀) :
    s ∈ maximalInterval k (maximalSol k y₀ t) ∧
      maximalSol k y₀ (t + s) = maximalSol k (maximalSol k y₀ t) s := by
  let y₁ := maximalSol k y₀ t
  let J : Set ℝ := (fun u ↦ u + t) ⁻¹' maximalInterval k y₀
  have hJ_conn : IsPreconnected J := by
    have hpre : J = (· - t) '' maximalInterval k y₀ := by
      ext u; simp [J, sub_eq_iff_eq_add]
    rw [hpre]
    exact (isPreconnected_maximalInterval k y₀).image _
      (continuous_id.sub continuous_const).continuousOn
  have hJ0 : (0 : ℝ) ∈ J := by simpa [J] using ht
  have hz0 : maximalSol k y₀ (0 + t) = y₁ := by simp [y₁]
  have hderiv : ∀ u ∈ J, HasDerivWithinAt (fun r ↦ maximalSol k y₀ (r + t))
      (odeField k (maximalSol k y₀ (u + t))) J u := by
    intro u hu
    have hmaps : MapsTo (fun r ↦ r + t) J (maximalInterval k y₀) := fun _ hr ↦ hr
    simpa [Function.comp_def] using
      ((hasDerivAt_maximalSol k y₀ hu).hasDerivWithinAt).scomp u
        ((hasDerivAt_id u).add_const t).hasDerivWithinAt hmaps
  obtain ⟨hJ_sub, hJ_eq⟩ := subset_maximalInterval_and_eqOn hJ_conn hJ0 hz0 hderiv
  have hs_J : s ∈ J := by simpa [J, add_comm] using hts
  refine ⟨hJ_sub hs_J, ?_⟩
  have := hJ_eq hs_J
  simpa [add_comm] using this

/-- The joint parameter-state-time domain on which `maximalSol` is defined and parameters are
positive: `{(k, y₀, t) | (∀ i, 0 < k i) ∧ t ∈ maximalInterval k y₀}`. -/
def maximalDataDomain (n : ℕ) : Set ((Fin n → ℝ) × ℝ × ℝ) :=
  {p | (∀ i, 0 < p.1 i) ∧ p.2.2 ∈ maximalInterval p.1 p.2.1}

/-- Unapplied defining equality for `maximalDataDomain`. -/
theorem maximalDataDomain_def (n : ℕ) :
    maximalDataDomain n = {p : (Fin n → ℝ) × ℝ × ℝ |
      (∀ i, 0 < p.1 i) ∧ p.2.2 ∈ maximalInterval p.1 p.2.1} := rfl

/-- Membership characterization for `maximalDataDomain`. -/
@[simp, grind =]
theorem mem_maximalDataDomain_iff {n : ℕ} {p : (Fin n → ℝ) × ℝ × ℝ} :
    p ∈ maximalDataDomain n ↔ (∀ i, 0 < p.1 i) ∧ p.2.2 ∈ maximalInterval p.1 p.2.1 :=
  Iff.rfl

private lemma isOpen_posParams (n : ℕ) : IsOpen {k : Fin n → ℝ | ∀ i, 0 < k i} := by
  have heq : {k : Fin n → ℝ | ∀ i, 0 < k i} =
      ⋂ i : Fin n, (fun k : Fin n → ℝ ↦ k i) ⁻¹' Ioi 0 := by
    ext k; simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- Near `t = 0`, `(k, y₀, τ)` stays in `maximalDataDomain n` and `maximalSol` is jointly
`C^∞`. -/
private lemma eventually_mem_and_contDiffAt_zero (n : ℕ) (k₀ : Fin n → ℝ)
    (hk₀ : ∀ i, 0 < k₀ i) (y₀ : ℝ) :
    (∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, (0 : ℝ)), p ∈ maximalDataDomain n) ∧
      ContDiffAt ℝ ∞ (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ maximalSol p.1 p.2.1 p.2.2)
        (k₀, y₀, (0 : ℝ)) := by
  let V : ((Fin n → ℝ) × ℝ) → ((Fin n → ℝ) × ℝ) := fun q ↦ (0, odeField q.1 q.2)
  let Ω : Set ((Fin n → ℝ) × ℝ) := {q | ∀ i, 0 < q.1 i}
  have hΩ : IsOpen Ω := (isOpen_posParams n).preimage continuous_fst
  have hV_smooth : ContDiffOn ℝ ((⊤ : ℕ∞) + 1) V Ω := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by simp
    rw [htop]
    refine contDiffOn_const.prodMk ?_
    refine (contDiffOn_const.mul contDiffOn_snd).mul ?_
    refine contDiffOn_prod fun i _ ↦ contDiffOn_const.sub ?_
    have hki : ContDiff ℝ ∞ (fun q : (Fin n → ℝ) × ℝ ↦ q.1 i) :=
      (contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin n ↦ ℝ) (n := ∞) i).comp contDiff_fst
    exact contDiffOn_snd.div hki.contDiffOn fun q hq ↦ (hq i).ne'
  obtain ⟨Φ, hΦ_smooth, hΦ_zero, _, hΦ_deriv⟩ :=
    ODE.exists_contDiffAt_localFlow (n := (⊤ : ℕ∞)) V hV_smooth
      (hΩ.mem_nhds (show (k₀, y₀) ∈ Ω from hk₀))
  have hΦ_smooth' : ContDiffAt ℝ ∞ (fun p : ((Fin n → ℝ) × ℝ) × ℝ ↦ Φ p.1 p.2)
      ((k₀, y₀), (0 : ℝ)) := by
    simpa using hΦ_smooth
  rw [_root_.eventually_nhds_iff] at hΦ_deriv
  obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := hΦ_deriv
  have hW_nhds : W ∈ 𝓝 ((k₀, y₀), (0 : ℝ)) := hW_open.mem_nhds hW_mem
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_nhds
  obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_nhds
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hB_nhds
  let U : Set ((Fin n → ℝ) × ℝ × ℝ) :=
    {p | (p.1, p.2.1) ∈ A ∩ Ω ∧ p.2.2 ∈ ball (0 : ℝ) r}
  have hU_nhds : U ∈ 𝓝 (k₀, y₀, (0 : ℝ)) := by
    have hAΩ : A ∩ Ω ∈ 𝓝 (k₀, y₀) :=
      inter_mem hA_nhds (hΩ.mem_nhds (show (k₀, y₀) ∈ Ω from hk₀))
    have hB' : ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := ball_mem_nhds 0 hr
    have hprod : ((A ∩ Ω) ×ˢ ball (0 : ℝ) r) ∈ 𝓝 ((k₀, y₀), (0 : ℝ)) := by
      rw [nhds_prod_eq]; exact prod_mem_prod hAΩ hB'
    have hcont : ContinuousAt (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ ((p.1, p.2.1), p.2.2))
        (k₀, y₀, (0 : ℝ)) := by fun_prop
    exact hcont.tendsto.eventually hprod
  have hU_eq : ∀ p ∈ U,
      p ∈ maximalDataDomain n ∧ maximalSol p.1 p.2.1 p.2.2 = (Φ (p.1, p.2.1) p.2.2).2 := by
    intro ⟨k, y, t⟩ hp
    rcases hp with ⟨⟨hk_A, hk_Ω⟩, ht_ball⟩
    have hball_conn : IsPreconnected (ball (0 : ℝ) r) := (convex_ball (0 : ℝ) r).isPreconnected
    have h0_ball : (0 : ℝ) ∈ ball (0 : ℝ) r := mem_ball_self hr
    have hderiv_pair : ∀ s ∈ ball (0 : ℝ) r, HasDerivAt (Φ (k, y)) (V (Φ (k, y) s)) s :=
      fun s hs ↦ hW_sub ((k, y), s) (hAB (mk_mem_prod hk_A (hrB hs)))
    have hfst_const : ∀ s ∈ ball (0 : ℝ) r, (Φ (k, y) s).1 = k := by
      have hd_fst : ∀ s ∈ ball (0 : ℝ) r,
          HasFDerivWithinAt (fun τ ↦ (Φ (k, y) τ).1) (0 : ℝ →L[ℝ] (Fin n → ℝ))
            (ball (0 : ℝ) r) s := fun s hs ↦ by
        have hcomp := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s
          (hderiv_pair s hs)
        have h0' : (ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ) (V (Φ (k, y) s)) = 0 := by simp [V]
        rw [h0'] at hcomp
        have hf := hcomp.hasFDerivAt.hasFDerivWithinAt (s := ball (0 : ℝ) r)
        simpa using hf
      have hdiff_fst : DifferentiableOn ℝ (fun τ ↦ (Φ (k, y) τ).1) (ball (0 : ℝ) r) :=
        fun s hs ↦ (hd_fst s hs).differentiableWithinAt
      have hderiv_zero : ∀ s ∈ ball (0 : ℝ) r,
          fderivWithin ℝ (fun τ ↦ (Φ (k, y) τ).1) (ball (0 : ℝ) r) s = 0 := fun s hs ↦ by
        have huniq := IsOpen.uniqueDiffWithinAt (𝕜 := ℝ) (isOpen_ball (x := (0 : ℝ)) (ε := r)) hs
        exact (hd_fst s hs).fderivWithin huniq
      intro s hs
      have heq := (convex_ball (0 : ℝ) r).is_const_of_fderivWithin_eq_zero hdiff_fst hderiv_zero
        hs h0_ball
      simpa [hΦ_zero] using heq
    have hsnd_deriv : ∀ s ∈ ball (0 : ℝ) r,
        HasDerivWithinAt (fun τ ↦ (Φ (k, y) τ).2) (odeField k (Φ (k, y) s).2)
          (ball (0 : ℝ) r) s := fun s hs ↦ by
      have hcomp := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).hasFDerivAt.comp_hasDerivAt s
        (hderiv_pair s hs)
      have hcomp' : HasDerivAt (fun τ ↦ (Φ (k, y) τ).2) (odeField (Φ (k, y) s).1 (Φ (k, y) s).2)
          s := by
        change HasDerivAt (Prod.snd ∘ Φ (k, y)) _ s
        simpa [V] using hcomp
      rw [hfst_const s hs] at hcomp'
      exact hcomp'.hasDerivWithinAt
    have hsnd0 : (Φ (k, y) 0).2 = y := by simp [hΦ_zero]
    obtain ⟨hsub, heq⟩ := subset_maximalInterval_and_eqOn hball_conn h0_ball hsnd0 hsnd_deriv
    exact ⟨⟨hk_Ω, hsub ht_ball⟩, (heq ht_ball).symm⟩
  refine ⟨Filter.mem_of_superset hU_nhds fun p hp ↦ (hU_eq p hp).1, ?_⟩
  have hcomp_smooth : ContDiffAt ℝ ∞
      (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (Φ (p.1, p.2.1) p.2.2).2) (k₀, y₀, (0 : ℝ)) := by
    have hreassoc : ContDiff ℝ ∞ (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ ((p.1, p.2.1), p.2.2)) :=
      (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
    have hΦ_assoc : ContDiffAt ℝ ∞
        (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ Φ (p.1, p.2.1) p.2.2) (k₀, y₀, (0 : ℝ)) := by
      change ContDiffAt ℝ ∞ ((fun q : ((Fin n → ℝ) × ℝ) × ℝ ↦ Φ q.1 q.2) ∘
        fun p : (Fin n → ℝ) × ℝ × ℝ ↦ ((p.1, p.2.1), p.2.2)) (k₀, y₀, (0 : ℝ))
      exact hΦ_smooth'.comp (k₀, y₀, (0 : ℝ)) hreassoc.contDiffAt
    exact contDiff_snd.contDiffAt.comp _ hΦ_assoc
  exact hcomp_smooth.congr_of_eventuallyEq
    (Filter.mem_of_superset hU_nhds fun p hp ↦ (hU_eq p hp).2)

/-- Openness and joint smoothness at finite order `m` propagated along `maximalInterval k₀ y₀`
from `t = 0`. -/
private lemma eventually_mem_and_contDiffAt_of_mem (n m : ℕ) (k₀ : Fin n → ℝ)
    (hk₀ : ∀ i, 0 < k₀ i) (y₀ : ℝ) :
    ∀ t ∈ maximalInterval k₀ y₀,
      (∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, t), p ∈ maximalDataDomain n) ∧
        ContDiffAt ℝ m (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ maximalSol p.1 p.2.1 p.2.2)
          (k₀, y₀, t) := by
  let F : ((Fin n → ℝ) × ℝ × ℝ) → ℝ := fun p ↦ maximalSol p.1 p.2.1 p.2.2
  let S : Set ℝ := {t ∈ maximalInterval k₀ y₀ |
    (∀ᶠ p in 𝓝 (k₀, y₀, t), p ∈ maximalDataDomain n) ∧ ContDiffAt ℝ m F (k₀, y₀, t)}
  have hm_ne : (m : ℕ∞ω) ≠ ∞ := by simp
  have hstep : ∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ S := by
    intro s hs
    rcases hs with ⟨hsI, hs_mem, hs_smooth⟩
    let y₁ := maximalSol k₀ y₀ s
    have hzero := eventually_mem_and_contDiffAt_zero n k₀ hk₀ y₁
    have hzero_m : ContDiffAt ℝ m F (k₀, y₁, (0 : ℝ)) := hzero.2.of_le (by simp)
    have hzero_ev : ∀ᶠ q in 𝓝 (k₀, y₁, (0 : ℝ)),
        q ∈ maximalDataDomain n ∧ ContDiffAt ℝ m F q :=
      hzero.1.and (hzero_m.eventually hm_ne)
    have h_inner_ev : ∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, s),
        p ∈ maximalDataDomain n ∧ (p.1, p.2.1, s) ∈ maximalDataDomain n ∧
          ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ F (q.1, q.2.1, s)) p := by
      have h_ev_s : ∀ᶠ q : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, s),
          q ∈ maximalDataDomain n ∧ ContDiffAt ℝ m F q :=
        hs_mem.and (hs_smooth.eventually hm_ne)
      rw [_root_.eventually_nhds_iff] at h_ev_s
      obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := h_ev_s
      have hW_nhds : W ∈ 𝓝 (k₀, y₀, s) := hW_open.mem_nhds hW_mem
      have hW_prod : (fun q : ((Fin n → ℝ) × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) ⁻¹' W ∈
          𝓝 ((k₀, y₀), s) := by
        have hcont_re : ContinuousAt
            (fun q : ((Fin n → ℝ) × ℝ) × ℝ ↦ (q.1.1, q.1.2, q.2)) ((k₀, y₀), s) := by fun_prop
        exact hcont_re.tendsto.eventually hW_nhds
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hW_prod
      obtain ⟨A, hA_nhds, B, hB_nhds, hAB⟩ := hW_prod
      have h_prod : A ×ˢ B ∈ 𝓝 ((k₀, y₀), s) := by
        rw [nhds_prod_eq]; exact prod_mem_prod hA_nhds hB_nhds
      have hcont : ContinuousAt (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ ((p.1, p.2.1), p.2.2))
          (k₀, y₀, s) := by fun_prop
      filter_upwards [hcont.tendsto.eventually h_prod] with ⟨k, y, u⟩ ⟨hkA, huB⟩
      have hks : ((k, y), s) ∈ A ×ˢ B := mk_mem_prod hkA (mem_of_mem_nhds hB_nhds)
      have hku : ((k, y), u) ∈ A ×ˢ B := mk_mem_prod hkA huB
      have h1 := hW_sub (k, y, u) (hAB hku)
      have h2 := hW_sub (k, y, s) (hAB hks)
      have hmap_smooth : ContDiffAt ℝ m
          (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (p.1, p.2.1, s)) (k, y, u) := by
        have : ContDiff ℝ m (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (p.1, p.2.1, s)) :=
          contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)
        exact this.contDiffAt
      have h2_comp : ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ F (q.1, q.2.1, s))
          (k, y, u) := by
        change ContDiffAt ℝ m (F ∘ fun q : (Fin n → ℝ) × ℝ × ℝ ↦ (q.1, q.2.1, s)) (k, y, u)
        exact h2.2.comp (k, y, u) hmap_smooth
      exact ⟨h1.1, h2.1, h2_comp⟩
    let G : ((Fin n → ℝ) × ℝ × ℝ) → ((Fin n → ℝ) × ℝ × ℝ) :=
      fun p ↦ (p.1, maximalSol p.1 p.2.1 s, p.2.2 - s)
    have htendG : Tendsto G (𝓝 (k₀, y₀, s)) (𝓝 (k₀, y₁, (0 : ℝ))) := by
      have hmap : ContDiffAt ℝ m
          (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (p.1, p.2.1, s)) (k₀, y₀, s) :=
        (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)).contDiffAt
      have hcomp_s : ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ F (q.1, q.2.1, s))
          (k₀, y₀, s) := by
        change ContDiffAt ℝ m (F ∘ fun q : (Fin n → ℝ) × ℝ × ℝ ↦ (q.1, q.2.1, s)) (k₀, y₀, s)
        exact hs_smooth.comp (k₀, y₀, s) hmap
      have hc2 : ContinuousAt (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ maximalSol p.1 p.2.1 s)
          (k₀, y₀, s) := hcomp_s.continuousAt
      have hc3 : Tendsto (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ p.2.2 - s) (𝓝 (k₀, y₀, s)) (𝓝 0) := by
        have hsub : ContinuousAt (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ p.2.2 - s) (k₀, y₀, s) :=
          continuousAt_snd.snd.sub continuousAt_const
        simpa using hsub.tendsto
      have hc12 : Tendsto (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (maximalSol p.1 p.2.1 s, p.2.2 - s))
          (𝓝 (k₀, y₀, s)) (𝓝 (y₁, 0)) := hc2.tendsto.prodMk_nhds hc3
      exact continuousAt_fst.tendsto.prodMk_nhds hc12
    have h_ev_full : ∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, s),
        (p.1, p.2.1, s) ∈ maximalDataDomain n ∧ G p ∈ maximalDataDomain n ∧
          ContDiffAt ℝ m (fun q ↦ maximalSol q.1 (maximalSol q.1 q.2.1 s) (q.2.2 - s)) p := by
      filter_upwards [h_inner_ev, htendG.eventually hzero_ev] with
        p ⟨_, hps, hp_slice⟩ ⟨hGp, hGp_sm⟩
      have hG_sm : ContDiffAt ℝ m G p :=
        contDiffAt_fst.prodMk (hp_slice.prodMk (contDiffAt_snd.snd.sub contDiffAt_const))
      exact ⟨hps, hGp, hGp_sm.comp p hG_sm⟩
    have h_ev_u : ∀ᶠ u : ℝ in 𝓝 s,
        u ∈ maximalInterval k₀ y₀ ∧
        (∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, u), p ∈ maximalDataDomain n) ∧
        ContDiffAt ℝ m F (k₀, y₀, u) := by
      rw [_root_.eventually_nhds_iff] at h_ev_full
      obtain ⟨W, hW_sub, hW_open, hW_mem⟩ := h_ev_full
      have hcont_u : ContinuousAt (fun u : ℝ ↦ (k₀, y₀, u)) s :=
        continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
      filter_upwards [(isOpen_maximalInterval k₀ y₀).mem_nhds hsI,
        hcont_u.tendsto.eventually (hW_open.mem_nhds hW_mem)] with u huI huW
      refine ⟨huI, ?_, ?_⟩
      · filter_upwards [hW_open.mem_nhds huW] with p hpW
        obtain ⟨hps, hGp, _⟩ := hW_sub p hpW
        have hcoc := maximalSol_add p.1 p.2.1 hps.2 hGp.2
        refine ⟨hps.1, ?_⟩
        simpa [G, add_sub_cancel] using hcoc.1
      · obtain ⟨_, _, hcomp_sm⟩ := hW_sub (k₀, y₀, u) huW
        refine hcomp_sm.congr_of_eventuallyEq ?_
        filter_upwards [hW_open.mem_nhds huW] with p hpW
        obtain ⟨hps, hGp, _⟩ := hW_sub p hpW
        have hcoc := maximalSol_add p.1 p.2.1 hps.2 hGp.2
        simpa [F, G, add_sub_cancel] using hcoc.2
    exact h_ev_u.mono fun u ⟨huI, hu1, hu2⟩ ↦ ⟨huI, hu1, hu2⟩
  have h0S : (0 : ℝ) ∈ S := by
    have hz := eventually_mem_and_contDiffAt_zero n k₀ hk₀ y₀
    exact ⟨zero_mem_maximalInterval k₀ y₀, hz.1, hz.2.of_le (by simp)⟩
  have hS_open : IsOpen S := isOpen_iff_mem_nhds.mpr hstep
  have hS_closed_rel : ∀ t ∈ maximalInterval k₀ y₀, t ∈ closure S → t ∈ S := by
    intro t ht htcl
    let y₁ := maximalSol k₀ y₀ t
    have hzero := eventually_mem_and_contDiffAt_zero n k₀ hk₀ y₁
    have hzero_m : ContDiffAt ℝ m F (k₀, y₁, (0 : ℝ)) := hzero.2.of_le (by simp)
    have hzero_ev : ∀ᶠ q in 𝓝 (k₀, y₁, (0 : ℝ)),
        q ∈ maximalDataDomain n ∧ ContDiffAt ℝ m F q :=
      hzero.1.and (hzero_m.eventually hm_ne)
    rw [_root_.eventually_nhds_iff] at hzero_ev
    obtain ⟨W₀, hW₀_sub, hW₀_open, hW₀_mem⟩ := hzero_ev
    have hcont_zero : ContinuousAt (fun u : ℝ ↦ (k₀, maximalSol k₀ y₀ u, t - u)) t := by
      have hc2 := (continuousOn_maximalSol k₀ y₀).continuousAt
        ((isOpen_maximalInterval k₀ y₀).mem_nhds ht)
      exact continuousAt_const.prodMk (hc2.prodMk (continuousAt_const.sub continuousAt_id))
    have htend0 : Tendsto (fun u : ℝ ↦ (k₀, maximalSol k₀ y₀ u, t - u)) (𝓝 t)
        (𝓝 (k₀, y₁, (0 : ℝ))) := by
      simpa [y₁] using hcont_zero.tendsto
    obtain ⟨s, hsW, hsS⟩ := mem_closure_iff_nhds.mp htcl _
      (htend0.eventually (hW₀_open.mem_nhds hW₀_mem))
    rcases hsS with ⟨_, hs_mem, hs_smooth⟩
    have h_ev_s : ∀ᶠ q : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, s),
        q ∈ maximalDataDomain n ∧ ContDiffAt ℝ m F q :=
      hs_mem.and (hs_smooth.eventually hm_ne)
    rw [_root_.eventually_nhds_iff] at h_ev_s
    obtain ⟨Ws, hWs_sub, hWs_open, hWs_mem⟩ := h_ev_s
    have hcont_s : ContinuousAt (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (p.1, p.2.1, s)) (k₀, y₀, t) :=
      continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk continuousAt_const)
    have h_ev_slice : ∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, t),
        (p.1, p.2.1, s) ∈ maximalDataDomain n ∧
          ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ F (q.1, q.2.1, s)) p := by
      filter_upwards [hcont_s.tendsto.eventually (hWs_open.mem_nhds hWs_mem)] with p hpWs
      have hmap_p : ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ (q.1, q.2.1, s)) p :=
        (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)).contDiffAt
      have hcomp_p : ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ F (q.1, q.2.1, s)) p := by
        change ContDiffAt ℝ m (F ∘ fun q : (Fin n → ℝ) × ℝ × ℝ ↦ (q.1, q.2.1, s)) p
        exact (hWs_sub (p.1, p.2.1, s) hpWs).2.comp p hmap_p
      exact ⟨(hWs_sub (p.1, p.2.1, s) hpWs).1, hcomp_p⟩
    let G : ((Fin n → ℝ) × ℝ × ℝ) → ((Fin n → ℝ) × ℝ × ℝ) :=
      fun p ↦ (p.1, maximalSol p.1 p.2.1 s, p.2.2 - s)
    have htendG : Tendsto G (𝓝 (k₀, y₀, t)) (𝓝 (k₀, maximalSol k₀ y₀ s, t - s)) := by
      have hmap : ContDiffAt ℝ m
          (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (p.1, p.2.1, s)) (k₀, y₀, t) :=
        (contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_const)).contDiffAt
      have hcomp_s : ContDiffAt ℝ m (fun q : (Fin n → ℝ) × ℝ × ℝ ↦ F (q.1, q.2.1, s))
          (k₀, y₀, t) := by
        change ContDiffAt ℝ m (F ∘ fun q : (Fin n → ℝ) × ℝ × ℝ ↦ (q.1, q.2.1, s)) (k₀, y₀, t)
        exact hs_smooth.comp (k₀, y₀, t) hmap
      have hc2 : ContinuousAt (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ maximalSol p.1 p.2.1 s)
          (k₀, y₀, t) := hcomp_s.continuousAt
      have hc3 : Tendsto (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ p.2.2 - s) (𝓝 (k₀, y₀, t))
          (𝓝 (t - s)) := (continuousAt_snd.snd.sub continuousAt_const).tendsto
      have hc12 : Tendsto (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ (maximalSol p.1 p.2.1 s, p.2.2 - s))
          (𝓝 (k₀, y₀, t)) (𝓝 (maximalSol k₀ y₀ s, t - s)) := hc2.tendsto.prodMk_nhds hc3
      exact continuousAt_fst.tendsto.prodMk_nhds hc12
    have hG_ev : ∀ᶠ p : (Fin n → ℝ) × ℝ × ℝ in 𝓝 (k₀, y₀, t),
        (p.1, p.2.1, s) ∈ maximalDataDomain n ∧ G p ∈ maximalDataDomain n ∧
          ContDiffAt ℝ m (fun q ↦ maximalSol q.1 (maximalSol q.1 q.2.1 s) (q.2.2 - s)) p := by
      filter_upwards [h_ev_slice, htendG.eventually (hW₀_open.mem_nhds hsW)] with
        p ⟨hps, hp_slice⟩ hpW₀
      have hGp := hW₀_sub (G p) hpW₀
      have hG_sm : ContDiffAt ℝ m G p :=
        contDiffAt_fst.prodMk (hp_slice.prodMk (contDiffAt_snd.snd.sub contDiffAt_const))
      exact ⟨hps, hGp.1, hGp.2.comp p hG_sm⟩
    refine ⟨ht, ?_, ?_⟩
    · filter_upwards [hG_ev] with p ⟨hps, hGp, _⟩
      have hcoc := maximalSol_add p.1 p.2.1 hps.2 hGp.2
      refine ⟨hps.1, ?_⟩
      simpa [G, add_sub_cancel] using hcoc.1
    · have h0_eq : ContDiffAt ℝ m
          (fun q ↦ maximalSol q.1 (maximalSol q.1 q.2.1 s) (q.2.2 - s)) (k₀, y₀, t) :=
        (hG_ev.self_of_nhds).2.2
      refine h0_eq.congr_of_eventuallyEq ?_
      filter_upwards [hG_ev] with p ⟨hps, hGp, _⟩
      have hcoc := maximalSol_add p.1 p.2.1 hps.2 hGp.2
      simpa [F, G, add_sub_cancel] using hcoc.2
  have hS_eq : maximalInterval k₀ y₀ ⊆ S := by
    intro t ht
    by_contra htS
    let V : Set ℝ := maximalInterval k₀ y₀ \ closure S
    have hV_open : IsOpen V := (isOpen_maximalInterval k₀ y₀).sdiff isClosed_closure
    have hsub_union : maximalInterval k₀ y₀ ⊆ S ∪ V := fun x hx ↦ by
      by_cases hxcl : x ∈ closure S
      · exact Or.inl (hS_closed_rel x hx hxcl)
      · exact Or.inr ⟨hx, hxcl⟩
    have hdisj : Disjoint S V := by
      rw [Set.disjoint_iff]
      intro x ⟨hxS, _, hxcl⟩
      exact hxcl (subset_closure hxS)
    have hsub_left := (isPreconnected_maximalInterval k₀ y₀).subset_left_of_subset_union
      hS_open hV_open hdisj hsub_union ⟨0, zero_mem_maximalInterval k₀ y₀, h0S⟩
    exact htS (hsub_left ht)
  exact fun t ht ↦ (hS_eq ht).2

/-- `maximalDataDomain n` is open in `(Fin n → ℝ) × ℝ × ℝ`. -/
theorem isOpen_maximalDataDomain (n : ℕ) : IsOpen (maximalDataDomain n) := by
  rw [isOpen_iff_mem_nhds]
  intro ⟨k₀, y₀, t⟩ hp
  exact (eventually_mem_and_contDiffAt_of_mem n 0 k₀ hp.1 y₀ t hp.2).1

/-- `maximalSol p.1 p.2.1 p.2.2` is jointly $C^\infty$ in `(k, y₀, t)` on `maximalDataDomain n`. -/
theorem contDiffOn_maximalSol_data (n : ℕ) :
    ContDiffOn ℝ ∞ (fun p : (Fin n → ℝ) × ℝ × ℝ ↦ maximalSol p.1 p.2.1 p.2.2)
      (maximalDataDomain n) := by
  rw [(isOpen_maximalDataDomain n).contDiffOn_iff]
  intro ⟨k₀, y₀, t⟩ hp
  rw [contDiffAt_infty]
  intro m
  exact (eventually_mem_and_contDiffAt_of_mem n m k₀ hp.1 y₀ t hp.2).2

/-! ### 3. Phase-Line Invariance and Global Continuation Regimes -/

/-- If `odeField k yₑ = 0`, the constant trajectory `t ↦ yₑ` exists globally on `ℝ` and equals
`maximalSol k yₑ`. -/
private theorem maximalInterval_eq_univ_and_sol_eq_const_of_field_zero {n : ℕ} {k : Fin n → ℝ}
    {yₑ : ℝ} (hyₑ : odeField k yₑ = 0) :
    maximalInterval k yₑ = univ ∧ ∀ t : ℝ, maximalSol k yₑ t = yₑ := by
  have hderiv : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun _ : ℝ ↦ yₑ)
      (odeField k ((fun _ : ℝ ↦ yₑ) t)) univ t := fun t _ ↦ by
    rw [hyₑ]
    exact (hasDerivAt_const t yₑ).hasDerivWithinAt
  obtain ⟨hsub, heq⟩ := subset_maximalInterval_and_eqOn isPreconnected_univ (mem_univ 0) rfl hderiv
  refine ⟨eq_univ_iff_forall.mpr fun t ↦ hsub (mem_univ t), fun t ↦ (heq (mem_univ t)).symm⟩

/-- An equilibrium `0` yields a global constant trajectory `maximalSol k 0 t = 0` on `ℝ`. -/
theorem maximalInterval_zero {n : ℕ} (k : Fin n → ℝ) : maximalInterval k 0 = univ :=
  (maximalInterval_eq_univ_and_sol_eq_const_of_field_zero (odeField_zero k)).1

/-- An equilibrium `0` remains at `0` for all `t : ℝ`. -/
@[simp]
theorem maximalSol_mem_singleton_zero {n : ℕ} (k : Fin n → ℝ) (t : ℝ) :
    maximalSol k 0 t = 0 :=
  (maximalInterval_eq_univ_and_sol_eq_const_of_field_zero (odeField_zero k)).2 t

/-- A carrying-capacity equilibrium `k i` (`k i > 0`) yields a global constant trajectory on `ℝ`. -/
theorem maximalInterval_param {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ j, 0 < k j) (i : Fin n) :
    maximalInterval k (k i) = univ :=
  (maximalInterval_eq_univ_and_sol_eq_const_of_field_zero (odeField_apply_param hk_pos i)).1

/-- A carrying-capacity equilibrium `k i` remains at `k i` for all `t : ℝ`. -/
theorem maximalSol_mem_singleton_param {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ j, 0 < k j)
    (i : Fin n) (t : ℝ) :
    maximalSol k (k i) t = k i :=
  (maximalInterval_eq_univ_and_sol_eq_const_of_field_zero (odeField_apply_param hk_pos i)).2 t

/-- Uniqueness barrier: if two initial states `y₀` and `yₑ` satisfy `odeField k yₑ = 0` and
`y₀ ≠ yₑ`, then `maximalSol k y₀ t ≠ yₑ` for every `t ∈ maximalInterval k y₀`. -/
private theorem maximalSol_ne_equilibrium {n : ℕ} {k : Fin n → ℝ} {y₀ yₑ : ℝ}
    (hyₑ : odeField k yₑ = 0) (hne : y₀ ≠ yₑ) {t : ℝ} (ht : t ∈ maximalInterval k y₀) :
    maximalSol k y₀ t ≠ yₑ := by
  intro hhit
  have hcoc := mem_maximalInterval_shift_of_add k y₀ ht (t := t) (s := -t)
    (by simpa [add_neg_cancel] using zero_mem_maximalInterval k y₀)
  have h0_eq : maximalSol k (maximalSol k y₀ t) (-t) = y₀ := by
    rw [← hcoc.2]
    simp [add_neg_cancel]
  rw [hhit, (maximalInterval_eq_univ_and_sol_eq_const_of_field_zero hyₑ).2 (-t)] at h0_eq
  exact hne h0_eq.symm

/-- Order-preservation helper: a continuous function on an interval `J` containing `0` that starts
strictly below `b` and never hits `b` stays strictly below `b`. -/
private theorem lt_of_continuousOn_of_ne {J : Set ℝ} (hJ : IsPreconnected J) (h0 : 0 ∈ J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) {b : ℝ} (hf0 : f 0 < b) (hne : ∀ t ∈ J, f t ≠ b)
    {t : ℝ} (ht : t ∈ J) : f t < b := by
  by_contra hge
  have hb_le : b ≤ f t := not_lt.mp hge
  rcases le_total 0 t with ht0 | ht0
  · have hiv := hJ.ordConnected.out h0 ht
    have hmem : b ∈ f '' Icc 0 t :=
      intermediate_value_Icc ht0 (hf.mono hiv) ⟨hf0.le, hb_le⟩
    obtain ⟨s, hs, hfs⟩ := hmem
    exact hne s (hiv hs) hfs
  · have hiv := hJ.ordConnected.out ht h0
    have hmem : b ∈ f '' Icc t 0 :=
      intermediate_value_Icc' ht0 (hf.mono hiv) ⟨hf0.le, hb_le⟩
    obtain ⟨s, hs, hfs⟩ := hmem
    exact hne s (hiv hs) hfs

private theorem gt_of_continuousOn_of_ne {J : Set ℝ} (hJ : IsPreconnected J) (h0 : 0 ∈ J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) {a : ℝ} (hf0 : a < f 0) (hne : ∀ t ∈ J, f t ≠ a)
    {t : ℝ} (ht : t ∈ J) : a < f t := by
  by_contra hle
  have hfa_le : f t ≤ a := not_lt.mp hle
  rcases le_total 0 t with ht0 | ht0
  · have hiv := hJ.ordConnected.out h0 ht
    have hmem : a ∈ f '' Icc 0 t :=
      intermediate_value_Icc' ht0 (hf.mono hiv) ⟨hfa_le, hf0.le⟩
    obtain ⟨s, hs, hfs⟩ := hmem
    exact hne s (hiv hs) hfs
  · have hiv := hJ.ordConnected.out ht h0
    have hmem : a ∈ f '' Icc t 0 :=
      intermediate_value_Icc ht0 (hf.mono hiv) ⟨hfa_le, hf0.le⟩
    obtain ⟨s, hs, hfs⟩ := hmem
    exact hne s (hiv hs) hfs

/-- Phase-line invariance of `(-∞, 0)`. -/
theorem maximalSol_mem_Iio_zero {n : ℕ} (k : Fin n → ℝ) {y₀ : ℝ} (hy₀ : y₀ < 0) {t : ℝ}
    (ht : t ∈ maximalInterval k y₀) : maximalSol k y₀ t < 0 :=
  lt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀) (zero_mem_maximalInterval k y₀)
    (continuousOn_maximalSol k y₀) (by simpa using hy₀)
    (fun s hs ↦ maximalSol_ne_equilibrium (odeField_zero k) hy₀.ne hs) ht

/-- Phase-line invariance of `(0, k ⟨0, hn⟩)`. -/
theorem maximalSol_mem_Ioo_zero_first {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo 0 (k ⟨0, hn⟩)) {t : ℝ}
    (ht : t ∈ maximalInterval k y₀) :
    maximalSol k y₀ t ∈ Ioo 0 (k ⟨0, hn⟩) := by
  refine ⟨?_, ?_⟩
  · exact gt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀)
      (zero_mem_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (by simpa using hy₀.1)
      (fun s hs ↦ maximalSol_ne_equilibrium (odeField_zero k) hy₀.1.ne' hs) ht
  · exact lt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀)
      (zero_mem_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (by simpa using hy₀.2)
      (fun s hs ↦ maximalSol_ne_equilibrium (odeField_apply_param hk_pos ⟨0, hn⟩) hy₀.2.ne hs) ht

/-- Phase-line invariance of each bounded open interval `(k ⟨j, _⟩, k ⟨j + 1, _⟩)` (`j + 1 < n`). -/
theorem maximalSol_mem_Ioo_adj {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    {j : ℕ} (hj : j + 1 < n) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Ioo (k ⟨j, Nat.lt_of_succ_lt hj⟩) (k ⟨j + 1, hj⟩)) {t : ℝ}
    (ht : t ∈ maximalInterval k y₀) :
    maximalSol k y₀ t ∈ Ioo (k ⟨j, Nat.lt_of_succ_lt hj⟩) (k ⟨j + 1, hj⟩) := by
  refine ⟨?_, ?_⟩
  · exact gt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀)
      (zero_mem_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (by simpa using hy₀.1)
      (fun s hs ↦ maximalSol_ne_equilibrium
        (odeField_apply_param hk_pos ⟨j, Nat.lt_of_succ_lt hj⟩) hy₀.1.ne' hs) ht
  · exact lt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀)
      (zero_mem_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (by simpa using hy₀.2)
      (fun s hs ↦ maximalSol_ne_equilibrium (odeField_apply_param hk_pos ⟨j + 1, hj⟩) hy₀.2.ne hs)
      ht

/-- Phase-line invariance of `(k ⟨n - 1, _⟩, +∞)` (`0 < n`). -/
theorem maximalSol_mem_Ioi_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    {y₀ : ℝ} (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) {t : ℝ}
    (ht : t ∈ maximalInterval k y₀) :
    k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < maximalSol k y₀ t :=
  gt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀) (zero_mem_maximalInterval k y₀)
    (continuousOn_maximalSol k y₀) (by simpa using hy₀)
    (fun s hs ↦ maximalSol_ne_equilibrium
      (odeField_apply_param hk_pos ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) hy₀.ne' hs) ht

/-- Strict antitone monotonicity of `maximalSol k y₀` when `y₀ < 0` and `Odd n`. -/
theorem antitoneOn_maximalSol_of_neg_odd {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    StrictAntiOn (maximalSol k y₀) (maximalInterval k y₀) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ odeField k (maximalSol k y₀ t))
    (convex_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have htI : t ∈ maximalInterval k y₀ := interior_subset ht
    exact (hasDerivAt_maximalSol k y₀ htI).hasDerivWithinAt
  · have htI : t ∈ maximalInterval k y₀ := interior_subset ht
    exact odeField_neg_of_neg_odd hk_pos hn_odd (maximalSol_mem_Iio_zero k hy₀ htI)

/-- Strict monotone growth of `maximalSol k y₀` when `y₀ < 0` and `Even n`. -/
theorem strictMonoOn_maximalSol_of_neg_even {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) :
    StrictMonoOn (maximalSol k y₀) (maximalInterval k y₀) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t ↦ odeField k (maximalSol k y₀ t))
    (convex_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have htI : t ∈ maximalInterval k y₀ := interior_subset ht
    exact (hasDerivAt_maximalSol k y₀ htI).hasDerivWithinAt
  · have htI : t ∈ maximalInterval k y₀ := interior_subset ht
    exact odeField_pos_of_neg_even hk_pos hn_even (maximalSol_mem_Iio_zero k hy₀ htI)

/-- Strict antitone monotonicity of `maximalSol k y₀` when `y₀ > k ⟨n - 1, _⟩`. -/
theorem antitoneOn_maximalSol_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) :
    StrictAntiOn (maximalSol k y₀) (maximalInterval k y₀) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun t ↦ odeField k (maximalSol k y₀ t))
    (convex_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · have htI : t ∈ maximalInterval k y₀ := interior_subset ht
    exact (hasDerivAt_maximalSol k y₀ htI).hasDerivWithinAt
  · have htI : t ∈ maximalInterval k y₀ := interior_subset ht
    exact odeField_neg_of_gt_last hn hk_pos hk_mono (maximalSol_mem_Ioi_last hn hk_pos hy₀ htI)

/-- Compact trapping helper: if any local forward solution `x` on `[0, T]` of `v` starting at `y₀`
stays inside a compact set `K`, then
`sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) = ⊤`. -/
private theorem forwardMaxHorizon_eq_top_of_trapped {v : ℝ → ℝ} (hv : LocallyLipschitz v)
    {y₀ : ℝ} {K : Set ℝ} (hK : IsCompact K) (hy₀K : y₀ ∈ K)
    (htrap : ∀ T : ℝ, 0 ≤ T → ∀ x : ℝ → ℝ, ODE.IsLocalForwardODESol v univ y₀ T x →
      ∀ t ∈ Icc 0 T, x t ∈ K) :
    sSup (ENNReal.ofReal '' ODE.forwardExistenceSet v univ y₀) = ⊤ := by
  obtain ⟨x, hx, _⟩ := ODE.exists_globalForwardODESol_of_compact_trap isOpen_univ
    (locallyLipschitzOn_univ_of hv) hK (subset_univ K) hy₀K htrap
  have hall : ∀ t : ℝ, 0 ≤ t → t ∈ ODE.forwardExistenceSet v univ y₀ := fun t ht ↦
    ⟨x, hx.restrict_Icc ht⟩
  refine eq_top_iff.mpr (le_sSup_iff.mpr fun b hb ↦ ?_)
  by_contra hlt_top
  have hb_ne_top : b ≠ ⊤ := fun htop ↦ hlt_top (by rw [htop])
  let r : ℝ := b.toReal + 1
  have hr0 : 0 ≤ r := by positivity
  have hlt : b < ENNReal.ofReal r := by
    have hr_gt : b.toReal < r := by linarith
    have hb_eq : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hb_ne_top
    rw [← hb_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hr_gt
  have hle_b : ENNReal.ofReal r ≤ b := hb ⟨r, hall r hr0, rfl⟩
  exact (hlt.trans_le hle_b).false

/-- Backward global continuation for `y₀ < 0` with `Odd n`: `negMaxTime k y₀ = ⊤` because
backward trajectories stay in the compact interval `[y₀, 0]`. -/
theorem negMaxTime_eq_top_of_neg_odd {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hn_odd : Odd n) {y₀ : ℝ} (hy₀ : y₀ < 0) : negMaxTime k y₀ = ⊤ := by
  rw [negMaxTime_def]
  refine forwardMaxHorizon_eq_top_of_trapped (locallyLipschitz_odeField k).neg isCompact_Icc
    ⟨le_rfl, hy₀.le⟩ ?_
  intro T hT x hx t ht
  have hback : ∀ s ∈ Icc (-T) 0,
      HasDerivWithinAt (fun u ↦ x (-u)) (odeField k (x (-s))) (Icc (-T) 0) s := by
    intro s hs
    have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc (-T) 0) (Icc 0 T) :=
      fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hd := (hx.hasDerivWithinAt (hmaps hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps
    simpa [Function.comp_def, Pi.neg_apply, smul_eq_mul] using hd
  have hconn : IsPreconnected (Icc (-T) 0) := isPreconnected_Icc
  have h0_mem : (0 : ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr hT, le_rfl⟩
  have hsub := subset_maximalInterval_and_eqOn hconn h0_mem (by simpa using hx.apply_zero) hback
  have h_anti := antitoneOn_maximalSol_of_neg_odd hk_pos hn_odd hy₀
  have h_neg_t : -t ∈ Icc (-T) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h_le : maximalSol k y₀ 0 ≤ maximalSol k y₀ (-t) := by
    rcases eq_or_lt_of_le (by linarith [ht.1] : -t ≤ 0) with ht0 | ht_neg
    · rw [ht0]
    · exact (h_anti (hsub.1 h_neg_t) (hsub.1 h0_mem) ht_neg).le
  have h_eq_t : x t = maximalSol k y₀ (-t) := by
    have h2 : x (-(-t)) = maximalSol k y₀ (-t) := hsub.2 h_neg_t
    simpa using h2
  rw [maximalSol_zero, ← h_eq_t] at h_le
  have h_lt0 : x t < 0 := by
    rw [h_eq_t]
    exact maximalSol_mem_Iio_zero k hy₀ (hsub.1 h_neg_t)
  exact ⟨h_le, h_lt0.le⟩

/-- Forward global continuation for `y₀ < 0` with `Even n`: `posMaxTime k y₀ = ⊤` because
forward trajectories stay in the compact interval `[y₀, 0]`. -/
theorem posMaxTime_eq_top_of_neg_even {n : ℕ} {k : Fin n → ℝ} (hk_pos : ∀ i, 0 < k i)
    (hn_even : Even n) {y₀ : ℝ} (hy₀ : y₀ < 0) : posMaxTime k y₀ = ⊤ := by
  rw [posMaxTime_def]
  refine forwardMaxHorizon_eq_top_of_trapped (locallyLipschitz_odeField k) isCompact_Icc
    ⟨le_rfl, hy₀.le⟩ ?_
  intro T hT x hx t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc h0_mem hx.apply_zero
    (fun s hs ↦ hx.hasDerivWithinAt hs)
  have h_mono := strictMonoOn_maximalSol_of_neg_even hk_pos hn_even hy₀
  have h_le : maximalSol k y₀ 0 ≤ maximalSol k y₀ t := by
    rcases ht.1.eq_or_lt with ht0 | ht_pos
    · rw [← ht0]
    · exact (h_mono (hsub.1 h0_mem) (hsub.1 ht) ht_pos).le
  rw [maximalSol_zero, ← hsub.2 ht] at h_le
  have h_lt0 : x t < 0 := by
    rw [hsub.2 ht]
    exact maximalSol_mem_Iio_zero k hy₀ (hsub.1 ht)
  exact ⟨h_le, h_lt0.le⟩

/-- Forward global continuation above the largest equilibrium (`y₀ > k ⟨n - 1, _⟩`):
`posMaxTime k y₀ = ⊤` because forward trajectories stay in `[k ⟨n - 1, _⟩, y₀]`. -/
theorem posMaxTime_eq_top_of_gt_last {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) (hk_mono : StrictMono k) {y₀ : ℝ}
    (hy₀ : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < y₀) : posMaxTime k y₀ = ⊤ := by
  rw [posMaxTime_def]
  refine forwardMaxHorizon_eq_top_of_trapped (locallyLipschitz_odeField k) isCompact_Icc
    ⟨hy₀.le, le_rfl⟩ ?_
  intro T hT x hx t ht
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc h0_mem hx.apply_zero
    (fun s hs ↦ hx.hasDerivWithinAt hs)
  have h_anti := antitoneOn_maximalSol_of_gt_last hn hk_pos hk_mono hy₀
  have h_le : maximalSol k y₀ t ≤ maximalSol k y₀ 0 := by
    rcases ht.1.eq_or_lt with ht0 | ht_pos
    · rw [← ht0]
    · exact (h_anti (hsub.1 h0_mem) (hsub.1 ht) ht_pos).le
  rw [maximalSol_zero, ← hsub.2 ht] at h_le
  have h_gt : k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ < x t := by
    rw [hsub.2 ht]
    exact maximalSol_mem_Ioi_last hn hk_pos hy₀ (hsub.1 ht)
  exact ⟨h_gt.le, h_le⟩

/-- Two-sided global continuation for any initial state in `[0, k ⟨n - 1, _⟩]` (`0 < n`):
`maximalInterval k y₀ = univ` because trajectories cannot cross `0` or `k ⟨n - 1, _⟩`. -/
theorem maximalInterval_eq_univ_of_mem_Icc {n : ℕ} (hn : 0 < n) {k : Fin n → ℝ}
    (hk_pos : ∀ i, 0 < k i) {y₀ : ℝ}
    (hy₀ : y₀ ∈ Icc 0 (k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) :
    maximalInterval k y₀ = univ := by
  let ilast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have hbound : ∀ t ∈ maximalInterval k y₀, maximalSol k y₀ t ∈ Icc 0 (k ilast) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rcases hy₀.1.eq_or_lt with hy0 | hy₀_pos
      · rw [← hy0, maximalSol_mem_singleton_zero]
      · exact (gt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀)
          (zero_mem_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (by simpa using hy₀_pos)
          (fun s hs ↦ maximalSol_ne_equilibrium (odeField_zero k) hy₀_pos.ne' hs) ht).le
    · rcases hy₀.2.eq_or_lt with hyl | hy₀_lt
      · rw [hyl, maximalSol_mem_singleton_param hk_pos ilast]
      · exact (lt_of_continuousOn_of_ne (isPreconnected_maximalInterval k y₀)
          (zero_mem_maximalInterval k y₀) (continuousOn_maximalSol k y₀) (by simpa using hy₀_lt)
          (fun s hs ↦ maximalSol_ne_equilibrium (odeField_apply_param hk_pos ilast) hy₀_lt.ne hs)
          ht).le
  have hpos_top : posMaxTime k y₀ = ⊤ := by
    rw [posMaxTime_def]
    refine forwardMaxHorizon_eq_top_of_trapped (locallyLipschitz_odeField k) isCompact_Icc hy₀ ?_
    intro T hT x hx t ht
    have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
    have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc h0_mem hx.apply_zero
      (fun s hs ↦ hx.hasDerivWithinAt hs)
    rw [hsub.2 ht]
    exact hbound t (hsub.1 ht)
  have hneg_top : negMaxTime k y₀ = ⊤ := by
    rw [negMaxTime_def]
    refine forwardMaxHorizon_eq_top_of_trapped (locallyLipschitz_odeField k).neg isCompact_Icc
      hy₀ ?_
    intro T hT x hx t ht
    have hback : ∀ s ∈ Icc (-T) 0,
        HasDerivWithinAt (fun u ↦ x (-u)) (odeField k (x (-s))) (Icc (-T) 0) s := by
      intro s hs
      have hmaps : MapsTo (fun u : ℝ ↦ -u) (Icc (-T) 0) (Icc 0 T) :=
        fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hd := (hx.hasDerivWithinAt (hmaps hs)).scomp s (hasDerivAt_neg s).hasDerivWithinAt hmaps
      simpa [Function.comp_def, Pi.neg_apply, smul_eq_mul] using hd
    have h0_mem : (0 : ℝ) ∈ Icc (-T) 0 := ⟨neg_nonpos.mpr hT, le_rfl⟩
    have hsub := subset_maximalInterval_and_eqOn isPreconnected_Icc h0_mem
      (by simpa using hx.apply_zero) hback
    have h_neg_t : -t ∈ Icc (-T) 0 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hx_eq : x t = maximalSol k y₀ (-t) := by simpa using hsub.2 h_neg_t
    rw [hx_eq]
    exact hbound (-t) (hsub.1 h_neg_t)
  rw [eq_univ_iff_forall]
  intro t
  rw [mem_maximalInterval_iff, hneg_top, hpos_top]
  exact ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end Papers.arxiv_2203_08313
