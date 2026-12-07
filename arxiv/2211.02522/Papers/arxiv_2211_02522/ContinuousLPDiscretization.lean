module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Dimou, "Duality theory and
   characterizations of optimal solutions for a class of conic linear problems",
   arXiv:2211.02522 (v1), https://arxiv.org/abs/2211.02522. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StrongDuality
public import Papers.arxiv_2211_02522.ContinuousLPOps

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-Grid Discretization and Discrete Gronwall Bounds for Continuous Linear Programming

This module constructs the finite-horizon Riemann-type discretization and discrete Gronwall a priori
bounds used to establish strong duality for continuous linear programs in Section 5 of
`arXiv:2211.02522v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_02522.gridStep`, `Papers.arxiv_2211_02522.gridLo`,
  `Papers.arxiv_2211_02522.gridHi`, `Papers.arxiv_2211_02522.gridIdx`,
  `Papers.arxiv_2211_02522.cellInf`, `Papers.arxiv_2211_02522.cellSup`,
  `Papers.arxiv_2211_02522.gridSup2`,
  `Papers.arxiv_2211_02522.tendsto_integral_cellSup_sub`,
  `Papers.arxiv_2211_02522.tendsto_integral_gridSup2_sub`: uniform time-grid partition and
  Darboux convergence for bounded measurable almost-everywhere continuous functions on $[0, T]$ and
  $[0, T]^2$.
- `Papers.arxiv_2211_02522.exists_colSum_pos_bound_of_five_one`,
  `Papers.arxiv_2211_02522.exists_grid_modulus_of_continuousOn`: uniform positive column-sum
  lower bound and uniform continuity modulus for continuous nonnegative $B$ on $[0, T]$.
- `Papers.arxiv_2211_02522.discreteLPMat`, `Papers.arxiv_2211_02522.continuousOfGridVec`,
  `Papers.arxiv_2211_02522.continuous_primal_of_discrete`,
  `Papers.arxiv_2211_02522.discreteGronwall_dual_bound`,
  `Papers.arxiv_2211_02522.exists_discrete_dual_seq`: finite-dimensional linear programming
  discretization, primal step-function embedding into `LInfVec m T`, and uniform $N$-independent
  pointwise Gronwall bound on discrete dual optimal solutions.

## Source correspondence

- `Theorem 5.1` discretization and Grinold–Levinson reduction (`arXiv:2211.02522v2`, `main.tex`
  lines 475–486): `gridStep`, `gridIdx`, `discreteLPMat`, `continuousOfGridVec`,
  `exists_colSum_pos_bound_of_five_one`, `discreteGronwall_dual_bound`, `exists_discrete_dual_seq`.

## Formalization Notes

None (everywhere continuity `ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T)` is required for the
uniform positive column-sum lower bound `exists_colSum_pos_bound_of_five_one`; see
`ContinuousLPDuality.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix Topology ENNReal

namespace Papers.arxiv_2211_02522

section GridAndDarboux

/-- Step size `T / N` for an `N`-cell partition of `[0, T]`. -/
noncomputable def gridStep (N : ℕ) (T : ℝ) : ℝ :=
  T / (N : ℝ)

lemma gridStep_def (N : ℕ) (T : ℝ) : gridStep N T = T / (N : ℝ) := rfl

/-- Left endpoint of cell `k` in an `N`-cell partition of `[0, T]`. -/
noncomputable def gridLo (N : ℕ) (T : ℝ) (k : Fin N) : ℝ :=
  (k : ℝ) * gridStep N T

/-- Right endpoint of cell `k` in an `N`-cell partition of `[0, T]`. -/
noncomputable def gridHi (N : ℕ) (T : ℝ) (k : Fin N) : ℝ :=
  ((k : ℝ) + 1) * gridStep N T

/-- Cell index `k : Fin N` containing `t ∈ [0, T]`, clamping `t = T` to `N - 1`. -/
noncomputable def gridIdx (N : ℕ) (hN : 0 < N) (T t : ℝ) : Fin N :=
  ⟨min (Nat.floor (t / gridStep N T)) (N - 1),
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN Nat.zero_lt_one)⟩

lemma gridStep_pos {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) : 0 < gridStep N T :=
  div_pos hT (Nat.cast_pos.mpr hN)

lemma gridLo_le_gridHi {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : Fin N) :
    gridLo N T k ≤ gridHi N T k := by
  have hstep : 0 ≤ gridStep N T := div_nonneg hT (Nat.cast_nonneg N)
  dsimp [gridLo, gridHi]
  nlinarith

lemma gridHi_sub_gridLo (N : ℕ) (T : ℝ) (k : Fin N) :
    gridHi N T k - gridLo N T k = gridStep N T := by
  dsimp [gridLo, gridHi]
  ring

lemma gridIcc_subset_Icc {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T) (k : Fin N) :
    Set.Icc (gridLo N T k) (gridHi N T k) ⊆ Set.Icc 0 T := by
  intro t ht
  have hstep : 0 ≤ gridStep N T := div_nonneg hT (Nat.cast_nonneg N)
  have hlo : 0 ≤ gridLo N T k := mul_nonneg (Nat.cast_nonneg k.1) hstep
  have hhi : gridHi N T k ≤ T := by
    dsimp [gridHi, gridStep]
    have hk1 : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    calc ((k : ℝ) + 1) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hk1 hstep
      _ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

lemma mem_gridIcc_of_mem_Icc {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    t ∈ Set.Icc (gridLo N T (gridIdx N hN T t)) (gridHi N T (gridIdx N hN T t)) := by
  set h := gridStep N T
  have hh : 0 < h := gridStep_pos hN hT
  have hdiv_nn : 0 ≤ t / h := div_nonneg ht.1 hh.le
  by_cases hlt : Nat.floor (t / h) < N
  · have hmin : (gridIdx N hN T t : ℕ) = Nat.floor (t / h) :=
      Nat.min_eq_left (Nat.le_pred_of_lt hlt)
    dsimp [gridLo, gridHi]
    rw [hmin]
    have hfl1 : (Nat.floor (t / h) : ℝ) ≤ t / h := Nat.floor_le hdiv_nn
    have hfl2 : t / h < (Nat.floor (t / h) : ℝ) + 1 := Nat.lt_floor_add_one (t / h)
    exact ⟨(le_div_iff₀ hh).mp hfl1, ((div_lt_iff₀ hh).mp hfl2).le⟩
  · have hge : N ≤ Nat.floor (t / h) := not_lt.mp hlt
    have hmin : (gridIdx N hN T t : ℕ) = N - 1 :=
      Nat.min_eq_right (le_trans (Nat.sub_le N 1) hge)
    have hdiv_le : t / h ≤ (N : ℝ) := by
      rw [div_le_iff₀ hh]
      calc t ≤ T := ht.2
        _ = (N : ℝ) * h := by
          dsimp [h, gridStep]
          rw [mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')]
    have hN_le : (N : ℝ) ≤ t / h := (Nat.cast_le.mpr hge).trans (Nat.floor_le hdiv_nn)
    have ht_eq : t = (N : ℝ) * h := by
      have : t / h = (N : ℝ) := le_antisymm hdiv_le hN_le
      exact (div_eq_iff hh.ne').mp this
    have hN1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
      rw [Nat.cast_sub hN, Nat.cast_one]
      ring
    dsimp [gridLo, gridHi]
    rw [hmin, hN1, ← ht_eq]
    have hk_le : ((N - 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) hh.le
    exact ⟨ht_eq ▸ hk_le, le_rfl⟩

lemma gridIdx_le_of_le {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) {s t : ℝ} (hle : s ≤ t) :
    gridIdx N hN T s ≤ gridIdx N hN T t := by
  have hh : 0 < gridStep N T := gridStep_pos hN hT
  exact min_le_min (Nat.floor_mono (div_le_div_of_nonneg_right hle hh.le)) le_rfl

lemma gridIdx_lt_implies_lt {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) {s t : ℝ}
    (hlt : gridIdx N hN T s < gridIdx N hN T t) : s < t := by
  by_contra hle
  push Not at hle
  exact hlt.not_ge (gridIdx_le_of_le hN hT hle)

lemma gridIdx_lt_implies_strict {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) {s t : ℝ}
    (_hs : s ∈ Set.Icc 0 T) (_ht : t ∈ Set.Icc 0 T)
    (hlt : gridIdx N hN T s < gridIdx N hN T t) : s < t :=
  gridIdx_lt_implies_lt hN hT hlt

lemma measurable_gridIdx (N : ℕ) (hN : 0 < N) (T : ℝ) : Measurable (gridIdx N hN T) := by
  intro s _
  have hm : Measurable (fun t : ℝ ↦ min (Nat.floor (t / gridStep N T)) (N - 1)) :=
    (Nat.floor_mono.measurable.comp (measurable_id.div_const _)).min measurable_const
  have heq : (gridIdx N hN T) ⁻¹' s =
      (fun t : ℝ ↦ min (Nat.floor (t / gridStep N T)) (N - 1)) ⁻¹' (Fin.val '' s) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_image]
    constructor
    · intro ht; exact ⟨gridIdx N hN T t, ht, rfl⟩
    · rintro ⟨k, hk, hval⟩
      rwa [show gridIdx N hN T t = k from Fin.ext hval.symm]
  rw [heq]
  exact hm (Set.toFinite (Fin.val '' s)).measurableSet

lemma intervalMeasure_gridIdx_eq {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (k : Fin N) :
    intervalMeasure T {t : ℝ | gridIdx N hN T t = k} = ENNReal.ofReal (gridStep N T) := by
  set h := gridStep N T
  have hh : 0 < h := gridStep_pos hN hT
  have hm : MeasurableSet {t : ℝ | gridIdx N hN T t = k} :=
    (measurableSet_singleton k).preimage (measurable_gridIdx N hN T)
  rw [intervalMeasure_def, Measure.restrict_apply' measurableSet_Icc]
  have hinter : {t : ℝ | gridIdx N hN T t = k} ∩ Set.Icc 0 T =
      if k.1 < N - 1 then Set.Ico (gridLo N T k) (gridHi N T k)
      else Set.Icc (gridLo N T k) (gridHi N T k) := by
    ext t
    split_ifs with hlt
    · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ico]
      constructor
      · rintro ⟨hk, ht0, _⟩
        have hfl : Nat.floor (t / h) = k.1 := by
          have hval : min (Nat.floor (t / h)) (N - 1) = k.1 := congrArg Fin.val hk
          omega
        have hdiv : 0 ≤ t / h := div_nonneg ht0 hh.le
        have h1 : (k.1 : ℝ) ≤ t / h := by exact_mod_cast (Nat.floor_eq_iff hdiv).mp hfl |>.1
        have h2 : t / h < (k.1 : ℝ) + 1 := by exact_mod_cast (Nat.floor_eq_iff hdiv).mp hfl |>.2
        exact ⟨(le_div_iff₀ hh).mp h1, (div_lt_iff₀ hh).mp h2⟩
      · rintro ⟨hlo, hhi⟩
        have ht_mem := gridIcc_subset_Icc hN hT.le k ⟨hlo, hhi.le⟩
        have h1 : (k.1 : ℝ) ≤ t / h := (le_div_iff₀ hh).mpr hlo
        have h2 : t / h < (k.1 : ℝ) + 1 := (div_lt_iff₀ hh).mpr hhi
        have hfl : Nat.floor (t / h) = k.1 :=
          (Nat.floor_eq_iff (div_nonneg ht_mem.1 hh.le)).mpr ⟨h1, h2⟩
        refine ⟨Fin.ext ?_, ht_mem⟩
        dsimp [gridIdx]
        rw [show t / gridStep N T = t / h from rfl, hfl, Nat.min_eq_left hlt.le]
    · have hk_eq : k.1 = N - 1 := by omega
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨hk, ht0, htT⟩
        exact hk ▸ mem_gridIcc_of_mem_Icc hN hT ⟨ht0, htT⟩
      · rintro ⟨hlo, hhi⟩
        have ht_mem := gridIcc_subset_Icc hN hT.le k ⟨hlo, hhi⟩
        have h1 : (k.1 : ℝ) ≤ t / h := (le_div_iff₀ hh).mpr hlo
        have hfl : N - 1 ≤ Nat.floor (t / h) := by
          rw [← hk_eq]
          exact Nat.le_floor h1
        refine ⟨Fin.ext ?_, ht_mem⟩
        dsimp [gridIdx]
        rw [show t / gridStep N T = t / h from rfl, Nat.min_eq_right hfl, hk_eq]
  rw [hinter]
  split_ifs
  · rw [Real.volume_Ico, gridHi_sub_gridLo]
  · rw [Real.volume_Icc, gridHi_sub_gridLo]

lemma integrable_stepFun {N : ℕ} (hN : 0 < N) (T : ℝ) (v : Fin N → ℝ) :
    Integrable (fun t ↦ v (gridIdx N hN T t)) (intervalMeasure T) := by
  have hm : AEStronglyMeasurable (fun t ↦ v (gridIdx N hN T t)) (intervalMeasure T) :=
    ((measurable_of_countable v).comp (measurable_gridIdx N hN T)).aestronglyMeasurable
  let M : ℝ := ∑ k : Fin N, |v k|
  refine Integrable.of_bound hm M (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ (gridIdx N hN T t))

lemma integral_stepFun {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T) (v : Fin N → ℝ) :
    (∫ t, v (gridIdx N hN T t) ∂(intervalMeasure T)) = gridStep N T * ∑ k : Fin N, v k := by
  have hdecomp : (fun t ↦ v (gridIdx N hN T t)) =
      fun t ↦ ∑ k : Fin N, ({s : ℝ | gridIdx N hN T s = k}.indicator (fun _ ↦ v k) t) := by
    ext t
    rw [Finset.sum_eq_single (gridIdx N hN T t)]
    · simp [Set.indicator_of_mem]
    · intro k _ hk
      have hnot : t ∉ {s : ℝ | gridIdx N hN T s = k} := fun h ↦ hk h.symm
      exact Set.indicator_of_notMem hnot (fun _ ↦ v k)
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hdecomp, integral_finset_sum_fun Finset.univ _ (intervalMeasure T)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hm : MeasurableSet {s : ℝ | gridIdx N hN T s = k} :=
      (measurableSet_singleton k).preimage (measurable_gridIdx N hN T)
    rw [integral_indicator_const (v k) hm, smul_eq_mul, Measure.real_def,
      intervalMeasure_gridIdx_eq hN hT k, ENNReal.toReal_ofReal (gridStep_pos hN hT).le,
      mul_comm]
  · intro k _
    have hm : MeasurableSet {s : ℝ | gridIdx N hN T s = k} :=
      (measurableSet_singleton k).preimage (measurable_gridIdx N hN T)
    exact (integrable_const (v k)).indicator hm

/-- Infimum of `f` over cell `k` in an `N`-cell partition of `[0, T]`. -/
noncomputable def cellInf (f : ℝ → ℝ) (N : ℕ) (T : ℝ) (k : Fin N) : ℝ :=
  sInf (f '' Set.Icc (gridLo N T k) (gridHi N T k))

/-- Supremum of `f` over cell `k` in an `N`-cell partition of `[0, T]`. -/
noncomputable def cellSup (f : ℝ → ℝ) (N : ℕ) (T : ℝ) (k : Fin N) : ℝ :=
  sSup (f '' Set.Icc (gridLo N T k) (gridHi N T k))

/-- Supremum of `g` over cell `(k, l)` in an `N × N` grid on `[0, T] × [0, T]`. -/
noncomputable def gridSup2 (g : ℝ → ℝ → ℝ) (N : ℕ) (T : ℝ) (k l : Fin N) : ℝ :=
  sSup ((fun p : ℝ × ℝ ↦ g p.1 p.2) ''
    (Set.Icc (gridLo N T k) (gridHi N T k) ×ˢ Set.Icc (gridLo N T l) (gridHi N T l)))

private lemma cellImage_nonempty {f : ℝ → ℝ} {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : Fin N) :
    (f '' Set.Icc (gridLo N T k) (gridHi N T k)).Nonempty :=
  ⟨f (gridLo N T k), gridLo N T k, ⟨le_rfl, gridLo_le_gridHi hT k⟩, rfl⟩

lemma cellInf_le_of_mem {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hf : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M) (k : Fin N)
    {t : ℝ} (ht : t ∈ Set.Icc (gridLo N T k) (gridHi N T k)) :
    cellInf f N T k ≤ f t := by
  refine csInf_le ⟨-M, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (abs_le.mp (hf s (gridIcc_subset_Icc hN hT k hs))).1

lemma le_cellInf_of_forall {f : ℝ → ℝ} {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : Fin N) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc (gridLo N T k) (gridHi N T k), c ≤ f t) :
    c ≤ cellInf f N T k :=
  le_csInf (cellImage_nonempty hT k) (by rintro _ ⟨t, ht, rfl⟩; exact hc t ht)

lemma le_cellSup_of_mem {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hf : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M) (k : Fin N)
    {t : ℝ} (ht : t ∈ Set.Icc (gridLo N T k) (gridHi N T k)) :
    f t ≤ cellSup f N T k := by
  refine le_csSup ⟨M, ?_⟩ ⟨t, ht, rfl⟩
  rintro _ ⟨s, hs, rfl⟩
  exact (abs_le.mp (hf s (gridIcc_subset_Icc hN hT k hs))).2

lemma cellSup_le_of_forall {f : ℝ → ℝ} {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (k : Fin N) {c : ℝ}
    (hc : ∀ t ∈ Set.Icc (gridLo N T k) (gridHi N T k), f t ≤ c) :
    cellSup f N T k ≤ c :=
  csSup_le (cellImage_nonempty hT k) (by rintro _ ⟨t, ht, rfl⟩; exact hc t ht)

lemma abs_cellSup_le {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hf : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M) (k : Fin N) :
    |cellSup f N T k| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf 0 ⟨le_rfl, hT⟩)
  rw [abs_le]
  refine ⟨?_, cellSup_le_of_forall hT k fun t ht ↦
    (abs_le.mp (hf t (gridIcc_subset_Icc hN hT k ht))).2⟩
  have ht0 : gridLo N T k ∈ Set.Icc (gridLo N T k) (gridHi N T k) := ⟨le_rfl, gridLo_le_gridHi hT k⟩
  exact ((abs_le.mp (hf (gridLo N T k) (gridIcc_subset_Icc hN hT k ht0))).1).trans
    (le_cellSup_of_mem hN hT hf k ht0)

lemma nonneg_cellSup {f : ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hf : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M)
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) (k : Fin N) :
    0 ≤ cellSup f N T k := by
  have ht0 : gridLo N T k ∈ Set.Icc (gridLo N T k) (gridHi N T k) := ⟨le_rfl, gridLo_le_gridHi hT k⟩
  exact (hf_nn _ (gridIcc_subset_Icc hN hT k ht0)).trans (le_cellSup_of_mem hN hT hf k ht0)

lemma le_gridSup2_of_mem {g : ℝ → ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hg : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |g s t| ≤ M) (k l : Fin N)
    {s t : ℝ} (hs : s ∈ Set.Icc (gridLo N T k) (gridHi N T k))
    (ht : t ∈ Set.Icc (gridLo N T l) (gridHi N T l)) :
    g s t ≤ gridSup2 g N T k l := by
  refine le_csSup ⟨M, ?_⟩ ⟨(s, t), ⟨hs, ht⟩, rfl⟩
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  exact (abs_le.mp (hg p.1 (gridIcc_subset_Icc hN hT k hp1) p.2
    (gridIcc_subset_Icc hN hT l hp2))).2

lemma gridSup2_le_of_forall {g : ℝ → ℝ → ℝ} {N : ℕ} {T : ℝ} (hT : 0 ≤ T) (k l : Fin N) {c : ℝ}
    (hc : ∀ s ∈ Set.Icc (gridLo N T k) (gridHi N T k),
      ∀ t ∈ Set.Icc (gridLo N T l) (gridHi N T l), g s t ≤ c) :
    gridSup2 g N T k l ≤ c :=
  csSup_le ⟨g (gridLo N T k) (gridLo N T l), (gridLo N T k, gridLo N T l),
    ⟨⟨le_rfl, gridLo_le_gridHi hT k⟩, ⟨le_rfl, gridLo_le_gridHi hT l⟩⟩, rfl⟩
    (by rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩; exact hc p.1 hp1 p.2 hp2)

lemma abs_gridSup2_le {g : ℝ → ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hg : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |g s t| ≤ M) (k l : Fin N) :
    |gridSup2 g N T k l| ≤ M := by
  rw [abs_le]
  refine ⟨?_, gridSup2_le_of_forall hT k l fun s hs t ht ↦
    (abs_le.mp (hg s (gridIcc_subset_Icc hN hT k hs) t (gridIcc_subset_Icc hN hT l ht))).2⟩
  have hs0 : gridLo N T k ∈ Set.Icc (gridLo N T k) (gridHi N T k) := ⟨le_rfl, gridLo_le_gridHi hT k⟩
  have ht0 : gridLo N T l ∈ Set.Icc (gridLo N T l) (gridHi N T l) := ⟨le_rfl, gridLo_le_gridHi hT l⟩
  exact ((abs_le.mp (hg _ (gridIcc_subset_Icc hN hT k hs0) _
    (gridIcc_subset_Icc hN hT l ht0))).1).trans (le_gridSup2_of_mem hN hT hg k l hs0 ht0)

lemma nonneg_gridSup2 {g : ℝ → ℝ → ℝ} {N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 ≤ T)
    {M : ℝ} (hg : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |g s t| ≤ M)
    (hg_nn : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, 0 ≤ g s t) (k l : Fin N) :
    0 ≤ gridSup2 g N T k l := by
  have hs0 : gridLo N T k ∈ Set.Icc (gridLo N T k) (gridHi N T k) := ⟨le_rfl, gridLo_le_gridHi hT k⟩
  have ht0 : gridLo N T l ∈ Set.Icc (gridLo N T l) (gridHi N T l) := ⟨le_rfl, gridLo_le_gridHi hT l⟩
  exact (hg_nn _ (gridIcc_subset_Icc hN hT k hs0) _ (gridIcc_subset_Icc hN hT l ht0)).trans
    (le_gridSup2_of_mem hN hT hg k l hs0 ht0)

lemma tendsto_integral_cellSup_sub {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure T))
    {M : ℝ} (hf_bdd : ∀ t ∈ Set.Icc 0 T, |f t| ≤ M)
    (hf_cont : ∀ᵐ t ∂(intervalMeasure T), ContinuousWithinAt f (Set.Icc 0 T) t) :
    Tendsto (fun N : ℕ ↦ ∫ t, (cellSup f (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T t) - f t)
      ∂(intervalMeasure T)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hf_bdd 0 ⟨le_rfl, hT.le⟩)
  let F : ℕ → ℝ → ℝ := fun N t ↦ cellSup f (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T t) - f t
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) (intervalMeasure T) := fun N ↦
    ((measurable_of_countable (cellSup f (N + 1) T)).comp
      (measurable_gridIdx (N + 1) (Nat.succ_pos N) T)).aestronglyMeasurable.sub hf_meas
  have hF_bound : ∀ N, ∀ᵐ t ∂(intervalMeasure T), ‖F N t‖ ≤ 2 * M := fun N ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans
      (add_le_add (abs_cellSup_le (Nat.succ_pos N) hT.le hf_bdd _) (hf_bdd t ht)) |>.trans_eq
      (two_mul M).symm
  have hF_lim : ∀ᵐ t ∂(intervalMeasure T), Tendsto (fun N ↦ F N t) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_cont] with t ht hcont
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ hT)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hstep_lt : gridStep (N + 1) T < δ := by
      have hcast : (N₀ : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
      have h1 : 1 / ((N : ℝ) + 1) < δ / T :=
        (one_div_le_one_div_of_le (by positivity) hcast).trans_lt hN₀
      dsimp [gridStep]
      rw [Nat.cast_add, Nat.cast_one]
      calc T / ((N : ℝ) + 1) = T * (1 / ((N : ℝ) + 1)) := by ring
        _ < T * (δ / T) := mul_lt_mul_of_pos_left h1 hT
        _ = δ := mul_div_cancel₀ δ hT.ne'
    set k := gridIdx (N + 1) (Nat.succ_pos N) T t
    have htk : t ∈ Set.Icc (gridLo (N + 1) T k) (gridHi (N + 1) T k) :=
      mem_gridIcc_of_mem_Icc (Nat.succ_pos N) hT ht
    have hle1 : f t ≤ cellSup f (N + 1) T k := le_cellSup_of_mem (Nat.succ_pos N) hT.le hf_bdd k htk
    have hle2 : cellSup f (N + 1) T k ≤ f t + ε / 2 := by
      refine cellSup_le_of_forall hT.le k fun s hs ↦ ?_
      have hdist_st : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hdiff := gridHi_sub_gridLo (N + 1) T k
        constructor <;> linarith [hs.1, hs.2, htk.1, htk.2]
      have hfs := hdist (gridIcc_subset_Icc (Nat.succ_pos N) hT.le k hs) hdist_st
      rw [Real.dist_eq, abs_lt] at hfs
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M)
    hF_meas (integrable_const _) hF_bound hF_lim

private lemma gridSup2_pointwise_tendsto {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → ℝ}
    {M : ℝ} (hg_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |g s t| ≤ M)
    {p : ℝ × ℝ} (hp : p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T)
    (hcont : ContinuousWithinAt (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc 0 T ×ˢ Set.Icc 0 T) p) :
    Tendsto (fun N : ℕ ↦
      gridSup2 g (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T p.1)
        (gridIdx (N + 1) (Nat.succ_pos N) T p.2) - g p.1 p.2) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hδ hT)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hstep_lt : gridStep (N + 1) T < δ := by
    have hcast : (N₀ : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hN 1
    have h1 : 1 / ((N : ℝ) + 1) < δ / T :=
      (one_div_le_one_div_of_le (by positivity) hcast).trans_lt hN₀
    dsimp [gridStep]
    rw [Nat.cast_add, Nat.cast_one]
    calc T / ((N : ℝ) + 1) = T * (1 / ((N : ℝ) + 1)) := by ring
      _ < T * (δ / T) := mul_lt_mul_of_pos_left h1 hT
      _ = δ := mul_div_cancel₀ δ hT.ne'
  set k := gridIdx (N + 1) (Nat.succ_pos N) T p.1
  set l := gridIdx (N + 1) (Nat.succ_pos N) T p.2
  have hp1 : p.1 ∈ Set.Icc (gridLo (N + 1) T k) (gridHi (N + 1) T k) :=
    mem_gridIcc_of_mem_Icc (Nat.succ_pos N) hT hp.1
  have hp2 : p.2 ∈ Set.Icc (gridLo (N + 1) T l) (gridHi (N + 1) T l) :=
    mem_gridIcc_of_mem_Icc (Nat.succ_pos N) hT hp.2
  have hle1 : g p.1 p.2 ≤ gridSup2 g (N + 1) T k l :=
    le_gridSup2_of_mem (Nat.succ_pos N) hT.le hg_bdd k l hp1 hp2
  have hle2 : gridSup2 g (N + 1) T k l ≤ g p.1 p.2 + ε / 2 := by
    refine gridSup2_le_of_forall hT.le k l fun s hs t ht ↦ ?_
    have hs_dist : dist s p.1 < δ := by
      rw [Real.dist_eq, abs_lt]
      have hdiff := gridHi_sub_gridLo (N + 1) T k
      constructor <;> linarith [hs.1, hs.2, hp1.1, hp1.2]
    have ht_dist : dist t p.2 < δ := by
      rw [Real.dist_eq, abs_lt]
      have hdiff := gridHi_sub_gridLo (N + 1) T l
      constructor <;> linarith [ht.1, ht.2, hp2.1, hp2.2]
    have hdist_p : dist (s, t) p < δ := max_lt hs_dist ht_dist
    have hgs := hdist ⟨gridIcc_subset_Icc (Nat.succ_pos N) hT.le k hs,
      gridIcc_subset_Icc (Nat.succ_pos N) hT.le l ht⟩ hdist_p
    rw [Real.dist_eq, abs_lt] at hgs
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

lemma tendsto_integral_gridSup2_sub {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((intervalMeasure T).prod (intervalMeasure T)))
    {M : ℝ} (hg_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |g s t| ≤ M)
    (hg_cont : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      ContinuousWithinAt (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc 0 T ×ˢ Set.Icc 0 T) p) :
    Tendsto (fun N : ℕ ↦ ∫ s, (∫ t, (gridSup2 g (N + 1) T
      (gridIdx (N + 1) (Nat.succ_pos N) T s) (gridIdx (N + 1) (Nat.succ_pos N) T t) - g s t)
      ∂(intervalMeasure T)) ∂(intervalMeasure T)) atTop (𝓝 0) := by
  have hF_meas : ∀ N : ℕ, AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      gridSup2 g (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T p.1)
        (gridIdx (N + 1) (Nat.succ_pos N) T p.2) - g p.1 p.2)
      ((intervalMeasure T).prod (intervalMeasure T)) := fun N ↦ by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ gridIdx (N + 1) (Nat.succ_pos N) T p.1) :=
      (measurable_gridIdx (N + 1) (Nat.succ_pos N) T).comp measurable_fst
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ gridIdx (N + 1) (Nat.succ_pos N) T p.2) :=
      (measurable_gridIdx (N + 1) (Nat.succ_pos N) T).comp measurable_snd
    have hsum_eq : (fun p : ℝ × ℝ ↦
        gridSup2 g (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T p.1)
          (gridIdx (N + 1) (Nat.succ_pos N) T p.2)) =
        fun p : ℝ × ℝ ↦ ∑ k : Fin (N + 1), ∑ l : Fin (N + 1),
          if gridIdx (N + 1) (Nat.succ_pos N) T p.1 = k ∧
              gridIdx (N + 1) (Nat.succ_pos N) T p.2 = l then
            gridSup2 g (N + 1) T k l else 0 := by
      ext p
      symm
      rw [Finset.sum_eq_single (gridIdx (N + 1) (Nat.succ_pos N) T p.1)]
      · rw [Finset.sum_eq_single (gridIdx (N + 1) (Nat.succ_pos N) T p.2)]
        · simp
        · intro l _ hl; simp [hl.symm]
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · intro k _ hk
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [hk.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hm_pair : Measurable (fun p : ℝ × ℝ ↦
        gridSup2 g (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T p.1)
          (gridIdx (N + 1) (Nat.succ_pos N) T p.2)) := by
      rw [hsum_eq]
      refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦ ?_
      refine Measurable.ite ?_ measurable_const measurable_const
      exact ((measurableSet_singleton k).preimage hm1).inter
        ((measurableSet_singleton l).preimage hm2)
    exact hm_pair.aestronglyMeasurable.sub hg_meas
  have hp_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hF_bound : ∀ N : ℕ,
      ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
        ‖gridSup2 g (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T p.1)
          (gridIdx (N + 1) (Nat.succ_pos N) T p.2) - g p.1 p.2‖ ≤ 2 * M := fun N ↦ by
    filter_upwards [hp_mem] with p hp
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add
      (abs_gridSup2_le (Nat.succ_pos N) hT.le hg_bdd _ _) (hg_bdd p.1 hp.1 p.2 hp.2))
      |>.trans_eq (two_mul M).symm
  have hF_lim : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      Tendsto (fun N : ℕ ↦
        gridSup2 g (N + 1) T (gridIdx (N + 1) (Nat.succ_pos N) T p.1)
          (gridIdx (N + 1) (Nat.succ_pos N) T p.2) - g p.1 p.2) atTop (𝓝 0) := by
    filter_upwards [hp_mem, hg_cont] with p hp hcont
    exact gridSup2_pointwise_tendsto hT hg_bdd hp hcont
  have htend := tendsto_integral_of_dominated_convergence (fun _ : ℝ × ℝ ↦ 2 * M) hF_meas
    (integrable_const _) hF_bound hF_lim
  rw [integral_zero] at htend
  refine htend.congr fun N ↦ ?_
  exact integral_prod _ (Integrable.of_bound (hF_meas N) (2 * M) (hF_bound N))

end GridAndDarboux

section CoercivityAndModulus

/-- If `0 < T`, `0 < n`, `B` is entrywise nonnegative and continuous on `Set.Icc 0 T`, and for
every `t ∈ Set.Icc 0 T` no nonzero nonnegative vector `z` satisfies `B t *ᵥ z ≤ 0`, then `0 < m`
and there exists `δ > 0` bounding every column sum `∑ i, B t i j` from below across `Set.Icc 0 T`.
-/
lemma exists_colSum_pos_bound_of_five_one {m n : ℕ} {T : ℝ} (hT : 0 < T) (hn : 0 < n)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T))
    (h51 : ∀ t ∈ Set.Icc 0 T, ∀ z : Fin n → ℝ,
      (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0)
    (hB_nn : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j) :
    0 < m ∧ ∃ δ > 0, ∀ t ∈ Set.Icc 0 T, ∀ j : Fin n, δ ≤ ∑ i : Fin m, B t i j := by
  have hm : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    have hz0 : (fun _ : Fin n ↦ (1 : ℝ)) = 0 :=
      h51 0 ⟨le_rfl, hT.le⟩ (fun _ ↦ 1) (fun i ↦ Fin.elim0 i) (fun _ ↦ zero_le_one)
    have h1 := congrFun hz0 ⟨0, hn⟩
    norm_num at h1
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcol_pos : ∀ j : Fin n, ∃ δj > 0, ∀ t ∈ Set.Icc 0 T, δj ≤ ∑ i : Fin m, B t i j := by
    intro j
    have hcont_j : ContinuousOn (fun t ↦ ∑ i : Fin m, B t i j) (Set.Icc 0 T) :=
      continuousOn_finsetSum Finset.univ fun i _ ↦ hB_cont i j
    obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hT.le⟩ hcont_j
    have hpos : 0 < ∑ i : Fin m, B t₀ i j := by
      by_contra hle
      push Not at hle
      have hzero : ∀ i : Fin m, B t₀ i j = 0 := fun i ↦ by
        have hle_sum : B t₀ i j ≤ ∑ i' : Fin m, B t₀ i' j :=
          Finset.single_le_sum (fun i' _ ↦ hB_nn t₀ ht₀_mem i' j) (Finset.mem_univ i)
        exact le_antisymm (hle_sum.trans hle) (hB_nn t₀ ht₀_mem i j)
      let e : Fin n → ℝ := Pi.single j 1
      have hBe : ∀ i : Fin m, (B t₀ *ᵥ e) i ≤ 0 := fun i ↦ by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp [e, hzero i]
        · intro j' _ hj'
          simp [e, hj']
        · intro hj
          exact False.elim (hj (Finset.mem_univ j))
      have he_nn : ∀ j', 0 ≤ e j' := fun j' ↦ by
        by_cases hj : j' = j <;> simp [e, hj]
      have he0 := h51 t₀ ht₀_mem e hBe he_nn
      have hj1 := congrFun he0 j
      simp [e] at hj1
    exact ⟨∑ i : Fin m, B t₀ i j, hpos, fun t ht ↦ ht₀_min ht⟩
  choose δj hδj_pos hδj_le using hcol_pos
  let δ := Finset.univ.inf' Finset.univ_nonempty δj
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hδj_pos j
  exact ⟨hm, δ, hδ_pos, fun t ht j ↦
    (Finset.inf'_le δj (Finset.mem_univ j)).trans (hδj_le j t ht)⟩

lemma exists_B_bdd_of_continuousOn {m n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T)) :
    (∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T)) ∧
      ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B := by
  refine ⟨fun i j ↦ (hB_cont i j).aestronglyMeasurable measurableSet_Icc, ?_⟩
  by_cases hmn : m = 0 ∨ n = 0
  · refine ⟨0, fun _ _ i j ↦ ?_⟩
    rcases hmn with rfl | rfl
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  · have hm : 0 < m := Nat.pos_of_ne_zero (fun h ↦ hmn (Or.inl h))
    have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ hmn (Or.inr h))
    have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
    have hbdd_pair : ∀ p : Fin m × Fin n, ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, |B t p.1 p.2| ≤ M := by
      intro p
      obtain ⟨t₀, _, ht₀⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ (hB_cont p.1 p.2).norm
      exact ⟨|B t₀ p.1 p.2|, fun t ht ↦ ht₀ ht⟩
    choose Mp hMp using hbdd_pair
    refine ⟨Finset.univ.sup' Finset.univ_nonempty Mp, fun t ht i j ↦ ?_⟩
    exact (hMp (i, j) t ht).trans (Finset.le_sup' Mp (Finset.mem_univ (i, j)))

lemma exists_grid_modulus_of_continuousOn {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {T : ℝ}
    (hT : 0 < T) {B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀, ∀ (k : Fin N) (t : ℝ),
      t ∈ Set.Icc (gridLo N T k) (gridHi N T k) → ∀ i j,
        B t i j - cellInf (fun s ↦ B s i j) N T k ≤ ε := by
  have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
  have hunif : ∀ p : Fin m × Fin n, ∃ η > 0, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T,
      |t - s| < η → |B t p.1 p.2 - B s p.1 p.2| < ε := fun p ↦ by
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous (hB_cont p.1 p.2)
    obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    exact ⟨η, hη_pos, fun s hs t ht hts ↦ by
      simpa only [Real.dist_eq] using hη t ht s hs (by simpa only [Real.dist_eq] using hts)⟩
  choose ηp hηp_pos hηp using hunif
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty ηp
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun p _ ↦ hηp_pos p
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (div_pos hη_pos hT)
  refine ⟨N₀ + 1, Nat.succ_pos N₀, fun N hN k t ht i j ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos N₀) hN
  have hstep_lt : gridStep N T < η := by
    have hcast : (N₀ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN
    have h1 : 1 / (N : ℝ) < η / T := (one_div_le_one_div_of_le (by positivity) hcast).trans_lt hN₀
    dsimp [gridStep]
    calc T / (N : ℝ) = T * (1 / (N : ℝ)) := by ring
      _ < T * (η / T) := mul_lt_mul_of_pos_left h1 hT
      _ = η := mul_div_cancel₀ η hT.ne'
  have ht_Icc : t ∈ Set.Icc 0 T := gridIcc_subset_Icc hN_pos hT.le k ht
  have hdiff_le : ∀ s ∈ Set.Icc (gridLo N T k) (gridHi N T k), B t i j - ε ≤ B s i j := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc 0 T := gridIcc_subset_Icc hN_pos hT.le k hs
    have hts : |t - s| < ηp (i, j) := by
      have hdiff := gridHi_sub_gridLo N T k
      have habs : |t - s| ≤ gridStep N T := abs_le.mpr ⟨by linarith [hs.2, ht.1],
        by linarith [hs.1, ht.2]⟩
      exact habs.trans_lt (hstep_lt.trans_le (Finset.inf'_le ηp (Finset.mem_univ (i, j))))
    have hB := hηp (i, j) s hs_Icc t ht_Icc hts
    linarith [(abs_lt.mp hB).2]
  have hle_inf : B t i j - ε ≤ cellInf (fun s ↦ B s i j) N T k :=
    le_cellInf_of_forall hT.le k hdiff_le
  linarith

end CoercivityAndModulus

section DiscreteLPAndGronwall

/-- Discretized constraint matrix `D_lp` of size `(N * n) × (N * m)`. -/
noncomputable def discreteLPMat {m n N : ℕ} (T : ℝ)
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin N × Fin n) (Fin N × Fin m) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      cellInf (fun t ↦ B t q.2 p.2) N T p.1 -
        gridStep N T * gridSup2 (fun s t ↦ K s t q.2 p.2) N T p.1 p.1
    else if p.1 < q.1 then
      -(gridStep N T * gridSup2 (fun s t ↦ K s t q.2 p.2) N T q.1 p.1)
    else 0

@[simp]
lemma discreteLPMat_apply {m n N : ℕ} (T : ℝ)
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (p : Fin N × Fin n) (q : Fin N × Fin m) :
    discreteLPMat T B K p q =
      if p.1 = q.1 then
        cellInf (fun t ↦ B t q.2 p.2) N T p.1 -
          gridStep N T * gridSup2 (fun s t ↦ K s t q.2 p.2) N T p.1 p.1
      else if p.1 < q.1 then
        -(gridStep N T * gridSup2 (fun s t ↦ K s t q.2 p.2) N T q.1 p.1)
      else 0 := rfl

private noncomputable def discreteRevPair (b_max coeff δ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (b_max / (δ / 2), b_max / (δ / 2))
  | r + 1 =>
    let prev := (discreteRevPair b_max coeff δ r).2
    let v := (b_max + coeff * prev) / (δ / 2)
    (v, prev + v)

private lemma discreteRevPair_nonneg {b_max coeff δ : ℝ} (hb : 0 ≤ b_max) (hc : 0 ≤ coeff)
    (hδ : 0 < δ) (r : ℕ) :
    0 ≤ (discreteRevPair b_max coeff δ r).1 ∧ 0 ≤ (discreteRevPair b_max coeff δ r).2 := by
  induction r with
  | zero =>
    dsimp [discreteRevPair]
    exact ⟨div_nonneg hb (by positivity), div_nonneg hb (by positivity)⟩
  | succ r ih =>
    dsimp [discreteRevPair]
    have hv : 0 ≤ (b_max + coeff * (discreteRevPair b_max coeff δ r).2) / (δ / 2) :=
      div_nonneg (add_nonneg hb (mul_nonneg hc ih.2)) (by positivity)
    exact ⟨hv, add_nonneg ih.2 hv⟩

private lemma discreteRevPair_sum {b_max coeff δ : ℝ} (r : ℕ) :
    (discreteRevPair b_max coeff δ r).2 =
      ∑ u ∈ Finset.range (r + 1), (discreteRevPair b_max coeff δ u).1 := by
  induction r with
  | zero => simp [discreteRevPair]
  | succ r ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma discreteLP_primal_feasible {m n N : ℕ} (hN : 0 < N) {T δ M_b M_K : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hMK : 0 ≤ M_K)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    {bFn : ℝ → Fin n → ℝ}
    (hb_bdd : ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b)
    (hK_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (hdiag : ∀ k : Fin N, ∀ j : Fin n,
      δ / 2 ≤ (∑ i : Fin m, cellInf (fun t ↦ B t i j) N T k) -
        gridStep N T * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k k) :
    ∃ X : Fin N × Fin m → ℝ,
      LinearProgramming.IsIneqPrimalFeasible (discreteLPMat T B K)
        (fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1) X := by
  let b_max : ℝ := max M_b 0
  have hb_nonneg : 0 ≤ b_max := le_max_right _ _
  let h : ℝ := gridStep N T
  have hh : 0 ≤ h := (gridStep_pos hN hT).le
  let coeff : ℝ := h * (m : ℝ) * M_K
  have hcoeff : 0 ≤ coeff := by positivity
  let X : Fin N × Fin m → ℝ := fun q ↦ (discreteRevPair b_max coeff δ (N - 1 - q.1.1)).1
  refine ⟨X, fun p ↦ ?_, fun q ↦ (discreteRevPair_nonneg hb_nonneg hcoeff hδ _).1⟩
  rcases p with ⟨l, j⟩
  let r : ℕ := N - 1 - l.1
  have hmulVec : (discreteLPMat T B K *ᵥ X) (l, j) =
      ((∑ i : Fin m, cellInf (fun t ↦ B t i j) N T l) -
        h * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T l l) *
          (discreteRevPair b_max coeff δ r).1 -
      h * ∑ k ∈ Finset.univ.filter (l < ·),
        (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k l) *
          (discreteRevPair b_max coeff δ (N - 1 - k.1)).1 := by
    simp only [Matrix.mulVec, dotProduct, discreteLPMat, Matrix.of_apply, Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), Finset.erase_eq]
    have hdiag_eq : (∑ i : Fin m,
        (if l = l then cellInf (fun t ↦ B t i j) N T l -
            h * gridSup2 (fun s t ↦ K s t i j) N T l l
          else if l < l then -(h * gridSup2 (fun s t ↦ K s t i j) N T l l) else 0) *
          X (l, i)) =
        ((∑ i : Fin m, cellInf (fun t ↦ B t i j) N T l) -
          h * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T l l) *
            (discreteRevPair b_max coeff δ r).1 := by
      simp only [↓reduceIte, X, r, Finset.sum_sub_distrib, sub_mul, Finset.sum_mul,
        Finset.mul_sum]
    have hoff_eq : (∑ k ∈ Finset.univ \ {l}, ∑ i : Fin m,
        (if l = k then cellInf (fun t ↦ B t i j) N T l -
            h * gridSup2 (fun s t ↦ K s t i j) N T l l
          else if l < k then -(h * gridSup2 (fun s t ↦ K s t i j) N T k l) else 0) *
          X (k, i)) =
        -(h * ∑ k ∈ Finset.univ.filter (l < ·),
          (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k l) *
            (discreteRevPair b_max coeff δ (N - 1 - k.1)).1) := by
      have hfilt : (Finset.univ \ {l} : Finset (Fin N)) =
          Finset.univ.filter (l < ·) ∪ Finset.univ.filter (· < l) := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
          Finset.mem_union, Finset.mem_filter]
        exact ne_iff_lt_or_gt.trans or_comm
      have hdisj : Disjoint (Finset.univ.filter (l < ·)) (Finset.univ.filter (· < l)) :=
        Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ h1.not_gt h2
      rw [hfilt, Finset.sum_union hdisj]
      have h2_zero : (∑ k ∈ Finset.univ.filter (· < l), ∑ i : Fin m,
          (if l = k then cellInf (fun t ↦ B t i j) N T l -
              h * gridSup2 (fun s t ↦ K s t i j) N T l l
            else if l < k then -(h * gridSup2 (fun s t ↦ K s t i j) N T k l) else 0) *
            X (k, i)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i _ ↦ ?_
        have hkl : k < l := (Finset.mem_filter.mp hk).2
        simp [hkl.ne', hkl.not_gt]
      rw [h2_zero, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlk : l < k := (Finset.mem_filter.mp hk).2
      have h1 : ∀ i : Fin m,
          (if l = k then cellInf (fun t ↦ B t i j) N T l -
              h * gridSup2 (fun s t ↦ K s t i j) N T l l
            else if l < k then -(h * gridSup2 (fun s t ↦ K s t i j) N T k l) else 0) *
            X (k, i) =
          -(h * (gridSup2 (fun s t ↦ K s t i j) N T k l *
            (discreteRevPair b_max coeff δ (N - 1 - k.1)).1)) := fun i ↦ by
        simp only [hlk.ne, ↓reduceIte, hlk, X]
        ring
      simp_rw [h1, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hdiag_eq, hoff_eq]
    ring
  have hrec : (δ / 2) * (discreteRevPair b_max coeff δ r).1 =
      b_max + coeff * ∑ u ∈ Finset.range r, (discreteRevPair b_max coeff δ u).1 := by
    cases hr : r with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, discreteRevPair]
      rw [mul_div_cancel₀ _ (by positivity)]
    | succ r' =>
      rw [← discreteRevPair_sum r']
      dsimp [discreteRevPair]
      rw [mul_div_cancel₀ _ (by positivity)]
  have hdiag_le : (δ / 2) * (discreteRevPair b_max coeff δ r).1 ≤
      ((∑ i : Fin m, cellInf (fun t ↦ B t i j) N T l) -
        h * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T l l) *
          (discreteRevPair b_max coeff δ r).1 :=
    mul_le_mul_of_nonneg_right (hdiag l j)
      (discreteRevPair_nonneg hb_nonneg hcoeff hδ r).1
  have hsum_tail : ∑ k ∈ Finset.univ.filter (l < ·),
      (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k l) *
        (discreteRevPair b_max coeff δ (N - 1 - k.1)).1 ≤
      ((m : ℝ) * M_K) * ∑ u ∈ Finset.range r, (discreteRevPair b_max coeff δ u).1 := by
    have hK_le : ∀ k : Fin N,
        ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k l ≤ (m : ℝ) * M_K := fun k ↦ by
      calc ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k l
          ≤ ∑ _i : Fin m, M_K := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans
              (abs_gridSup2_le hN hT.le (fun s hs t ht ↦ hK_bdd s hs t ht i j) k l)
        _ = (m : ℝ) * M_K := by simp
    have hterm_le : ∑ k ∈ Finset.univ.filter (l < ·),
        (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k l) *
          (discreteRevPair b_max coeff δ (N - 1 - k.1)).1 ≤
        ((m : ℝ) * M_K) * ∑ k ∈ Finset.univ.filter (l < ·),
          (discreteRevPair b_max coeff δ (N - 1 - k.1)).1 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hK_le k)
        (discreteRevPair_nonneg hb_nonneg hcoeff hδ _).1
    have hsum_eq : ∑ k ∈ Finset.univ.filter (l < ·),
        (discreteRevPair b_max coeff δ (N - 1 - k.1)).1 =
        ∑ u ∈ (Finset.univ.filter (l < ·)).image (fun k : Fin N ↦ N - 1 - k.1),
          (discreteRevPair b_max coeff δ u).1 := by
      symm
      exact Finset.sum_image fun k₁ _ k₂ _ heq ↦ Fin.ext (by omega)
    rw [hsum_eq] at hterm_le
    refine hterm_le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦
      (discreteRevPair_nonneg hb_nonneg hcoeff hδ u).1)
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨k, hk, rfl⟩ := hu
    have hlk : l.1 < k.1 := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_range]
    change N - 1 - k.1 < N - 1 - l.1
    omega
  have hb_le : cellSup (fun t ↦ bFn t j) N T l ≤ b_max :=
    (le_abs_self _).trans ((abs_cellSup_le hN hT.le (fun t ht ↦ hb_bdd t ht j) l).trans
      (le_max_left _ _))
  have hmul_tail := mul_le_mul_of_nonneg_left hsum_tail hh
  have hcoeff_eq : h * (((m : ℝ) * M_K) *
      ∑ u ∈ Finset.range r, (discreteRevPair b_max coeff δ u).1) =
      coeff * ∑ u ∈ Finset.range r, (discreteRevPair b_max coeff δ u).1 := by
    dsimp [coeff]; ring
  rw [hmulVec]
  linarith

private lemma discreteLP_dual_zero_feasible {m n N : ℕ} (hN : 0 < N) {T M_c : ℝ} (hT : 0 ≤ T)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    {cFn : ℝ → Fin m → ℝ}
    (hc_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    (hc_nn : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ cFn t i) :
    LinearProgramming.IsIneqDualFeasible (discreteLPMat T B K)
      (fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) (0 : Fin N × Fin n → ℝ) := by
  refine ⟨fun q ↦ ?_, fun _ ↦ le_rfl⟩
  rw [Matrix.mulVec_zero, Pi.zero_apply]
  exact nonneg_cellSup hN hT (fun t ht ↦ hc_bdd t ht q.2) (fun t ht ↦ hc_nn t ht q.2) q.1

/-- Piecewise-constant `LInfVec d T` built from grid coefficients `v : Fin N → Fin d → ℝ`. -/
noncomputable def continuousOfGridVec {d N : ℕ} (hN : 0 < N) (T : ℝ) (v : Fin N → Fin d → ℝ) :
    LInfVec d T :=
  lpVecOfBound (fun i t ↦ v (gridIdx N hN T t) i)
    (fun i ↦ ((measurable_of_countable fun k ↦ v k i).comp
      (measurable_gridIdx N hN T)).aestronglyMeasurable)
    ⟨∑ k : Fin N, ∑ i : Fin d, |v k i|, fun _ _ i ↦
      (Finset.single_le_sum (fun i' _ ↦ abs_nonneg (v (gridIdx N hN T _) i'))
        (Finset.mem_univ i)).trans (Finset.single_le_sum
        (fun k _ ↦ Finset.sum_nonneg fun i' _ ↦ abs_nonneg (v k i')) (Finset.mem_univ _))⟩

lemma continuousOfGridVec_ae {d N : ℕ} (hN : 0 < N) (T : ℝ) (v : Fin N → Fin d → ℝ) (i : Fin d) :
    (continuousOfGridVec hN T v i : ℝ → ℝ) =ᵐ[intervalMeasure T]
      fun t ↦ v (gridIdx N hN T t) i :=
  lpVecOfBound_ae _ _ _ i

lemma continuousOfGridVec_mem_cone {d N : ℕ} (hN : 0 < N) (T : ℝ) {v : Fin N → Fin d → ℝ}
    (hv : ∀ k i, 0 ≤ v k i) : continuousOfGridVec hN T v ∈ nonnegLInfCone d T := fun i ↦ by
  filter_upwards [continuousOfGridVec_ae hN T v i] with t ht
  simp only [Pi.zero_apply]
  rw [ht]
  exact hv _ _

/-- Embeds a discrete primal feasible grid vector into `LInfVec m T` as a primal feasible
piecewise-constant function whose continuous cost is bounded by the discrete primal cost. -/
lemma continuous_primal_of_discrete {m n N : ℕ} (hN : 0 < N) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (bFn : ℝ → Fin n → ℝ)
    (hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure T))
    (hb_bdd : ∃ M_b : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b)
    (cFn : ℝ → Fin m → ℝ)
    (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure T))
    (hc_bdd : ∃ M_c : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    (hK_nn : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    {X : Fin N × Fin m → ℝ}
    (hX : LinearProgramming.IsIneqPrimalFeasible (discreteLPMat T B K)
      (fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1) X) :
    let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_meas hb_bdd
    let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_meas hc_bdd
    let xVec := continuousOfGridVec hN T (fun k i ↦ X (k, i))
    xVec ∈ primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin n T)
      (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec ∧
    continuousBilin m T cVec xVec ≤
      gridStep N T * ((fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) ⬝ᵥ X) := by
  intro bVec cVec xVec
  have ⟨M_B, hMB⟩ := hB_bdd
  have ⟨M_K, hMK⟩ := hK_bdd
  have ⟨M_b, hMb⟩ := hb_bdd
  have hx_cone : xVec ∈ nonnegLInfCone m T :=
    continuousOfGridVec_mem_cone hN T fun k i ↦ hX.nonneg (k, i)
  have hx_ae : ∀ᵐ t ∂(intervalMeasure T),
      ∀ i, (xVec i : ℝ → ℝ) t = X (gridIdx N hN T t, i) :=
    ae_all_iff.mpr fun i ↦ continuousOfGridVec_ae hN T (fun k i ↦ X (k, i)) i
  choose Cx hCx_nn hCx using fun i ↦ lpTop_ae_bound (xVec i)
  have hAx_feas : continuousLPPrimalOp B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ xVec - bVec ∈
      posDualCone (continuousBilin n T) (nonnegLInfCone n T : Set (LInfVec n T)) := by
    rw [mem_posDualCone_nonnegLInfCone_iff]
    intro j
    have hF_prod : Integrable (fun p : ℝ × ℝ ↦
        if p.1 ≤ p.2 then ∑ i : Fin m, (xVec i : ℝ → ℝ) p.2 * K p.2 p.1 i j else 0)
        ((intervalMeasure T).prod (intervalMeasure T)) := by
      have hm_sum : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ ∑ i : Fin m, (xVec i : ℝ → ℝ) p.2 * K p.2 p.1 i j)
          ((intervalMeasure T).prod (intervalMeasure T)) := by
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ ?_
        exact ((Lp.aestronglyMeasurable (xVec i)).comp_snd).mul
          ((hK_meas i j).comp_quasiMeasurePreserving
            Measure.measurePreserving_swap.quasiMeasurePreserving)
      have hm_ind : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          if p.1 ≤ p.2 then ∑ i : Fin m, (xVec i : ℝ → ℝ) p.2 * K p.2 p.1 i j else 0)
          ((intervalMeasure T).prod (intervalMeasure T)) := by
        have heq : (fun p : ℝ × ℝ ↦
            if p.1 ≤ p.2 then ∑ i : Fin m, (xVec i : ℝ → ℝ) p.2 * K p.2 p.1 i j else 0) =
            Set.indicator {p : ℝ × ℝ | p.1 ≤ p.2}
              (fun p : ℝ × ℝ ↦ ∑ i : Fin m, (xVec i : ℝ → ℝ) p.2 * K p.2 p.1 i j) := by
          ext p; simp [Set.indicator]
        rw [heq]
        exact hm_sum.indicator (measurableSet_le measurable_fst measurable_snd)
      refine Integrable.of_bound hm_ind (∑ i : Fin m, Cx i * max M_K 0) ?_
      have hs_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
          p.2 ∈ Set.Icc 0 T :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
      have ht_mem : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
          p.1 ∈ Set.Icc 0 T :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
      have hxp : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
          ∀ i, |(xVec i : ℝ → ℝ) p.2| ≤ Cx i :=
        ae_all_iff.mpr fun i ↦ Measure.quasiMeasurePreserving_snd.ae (hCx i)
      filter_upwards [hs_mem, ht_mem, hxp] with p hs ht hxpi
      rw [Real.norm_eq_abs]
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul (hxpi i) ((hMK p.2 hs p.1 ht i j).trans (le_max_left _ _))
          (abs_nonneg _) (hCx_nn i)
      · rw [abs_zero]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hCx_nn i) (le_max_right _ _)
    have hint_t := hF_prod.prod_right_ae
    have hb_ae := lpVecOfBound_ae (fun j t ↦ bFn t j) hb_meas hb_bdd j
    filter_upwards [Lp.coeFn_sub
      (continuousLPPrimalOp B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ xVec j) (bVec j),
      continuousLPPrimalOp_ae B K hB_meas ⟨M_B, hMB⟩ hK_meas ⟨M_K, hMK⟩ xVec j,
      hb_ae, ae_restrict_mem measurableSet_Icc, hx_ae, hint_t] with
        t hsub hop hbt ht hxt hts_int
    simp only [Pi.zero_apply, Pi.sub_apply] at hsub ⊢
    rw [hsub, hop, hbt]
    set l := gridIdx N hN T t
    have htl : t ∈ Set.Icc (gridLo N T l) (gridHi N T l) := mem_gridIcc_of_mem_Icc hN hT ht
    have hB_ge : ∑ i : Fin m, cellInf (fun s ↦ B s i j) N T l * X (l, i) ≤
        ∑ i : Fin m, (xVec i : ℝ → ℝ) t * B t i j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [hxt i, mul_comm (X (l, i)) (B t i j)]
      exact mul_le_mul_of_nonneg_right
        (cellInf_le_of_mem hN hT.le (fun s hs ↦ hMB s hs i j) l htl) (hX.nonneg (l, i))
    have hK_le : (∫ s, (if t ≤ s then ∑ i : Fin m, (xVec i : ℝ → ℝ) s * K s t i j else 0)
        ∂(intervalMeasure T)) ≤
        gridStep N T * ∑ k ∈ Finset.univ.filter (l ≤ ·),
          ∑ i : Fin m, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * X (k, i) := by
      let v_step : Fin N → ℝ := fun k ↦
        if l ≤ k then ∑ i : Fin m, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * X (k, i) else 0
      have h_le_step : (fun s ↦
          if t ≤ s then ∑ i : Fin m, (xVec i : ℝ → ℝ) s * K s t i j else 0) ≤ᵐ[
          intervalMeasure T] fun s ↦ v_step (gridIdx N hN T s) := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hx_ae] with s hs hxs
        set k := gridIdx N hN T s
        have hsl : s ∈ Set.Icc (gridLo N T k) (gridHi N T k) := mem_gridIcc_of_mem_Icc hN hT hs
        by_cases hts : t ≤ s
        · have hlk : l ≤ k := gridIdx_le_of_le hN hT hts
          simp only [hts, ↓reduceIte, v_step, hlk]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [hxs i, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_gridSup2_of_mem hN hT.le
            (fun s' hs' t' ht' ↦ hMK s' hs' t' ht' i j) k l hsl htl) (hX.nonneg (k, i))
        · simp only [hts, ↓reduceIte, v_step]
          split_ifs
          · refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (nonneg_gridSup2 hN hT.le
              (fun s' hs' t' ht' ↦ hMK s' hs' t' ht' i j)
              (fun s' hs' t' ht' ↦ hK_nn s' hs' t' ht' i j) k l) (hX.nonneg (k, i))
          · exact le_rfl
      calc (∫ s, (if t ≤ s then ∑ i : Fin m, (xVec i : ℝ → ℝ) s * K s t i j else 0)
              ∂(intervalMeasure T))
          ≤ ∫ s, v_step (gridIdx N hN T s) ∂(intervalMeasure T) :=
            integral_mono_ae hts_int (integrable_stepFun hN T v_step) h_le_step
        _ = gridStep N T * ∑ k : Fin N, v_step k := integral_stepFun hN hT v_step
        _ = gridStep N T * ∑ k ∈ Finset.univ.filter (l ≤ ·),
              ∑ i : Fin m, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * X (k, i) := by
            congr 1; simp [v_step, Finset.sum_filter]
    have hmul_eq : (discreteLPMat T B K *ᵥ X) (l, j) =
        (∑ i : Fin m, cellInf (fun s ↦ B s i j) N T l * X (l, i)) -
        gridStep N T * ∑ k ∈ Finset.univ.filter (l ≤ ·),
          ∑ i : Fin m, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * X (k, i) := by
      simp only [Matrix.mulVec, dotProduct, discreteLPMat, Matrix.of_apply, Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), Finset.erase_eq]
      have hfilt_le : Finset.univ.filter (l ≤ ·) = insert l (Finset.univ.filter (l < ·)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt.trans (or_congr (by rw [eq_comm]) Iff.rfl)
      have hl_not : l ∉ Finset.univ.filter (l < ·) := by simp
      rw [hfilt_le, Finset.sum_insert hl_not]
      have hdiag_eq : (∑ i : Fin m,
          (if l = l then cellInf (fun s ↦ B s i j) N T l -
              gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T l l
            else if l < l then -(gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T l l)
            else 0) * X (l, i)) =
          (∑ i : Fin m, cellInf (fun s ↦ B s i j) N T l * X (l, i)) -
            gridStep N T * ∑ i : Fin m, gridSup2 (fun s' t' ↦ K s' t' i j) N T l l * X (l, i) := by
        simp only [↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hoff_eq : (∑ k ∈ Finset.univ \ {l}, ∑ i : Fin m,
          (if l = k then cellInf (fun s ↦ B s i j) N T l -
              gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T l l
            else if l < k then -(gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T k l)
            else 0) * X (k, i)) =
          -(gridStep N T * ∑ k ∈ Finset.univ.filter (l < ·),
            ∑ i : Fin m, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * X (k, i)) := by
        have hfilt : (Finset.univ \ {l} : Finset (Fin N)) =
            Finset.univ.filter (l < ·) ∪ Finset.univ.filter (· < l) := by
          ext k
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
            Finset.mem_union, Finset.mem_filter]
          exact ne_iff_lt_or_gt.trans or_comm
        have hdisj : Disjoint (Finset.univ.filter (l < ·)) (Finset.univ.filter (· < l)) :=
          Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ h1.not_gt h2
        rw [hfilt, Finset.sum_union hdisj]
        have h2_zero : (∑ k ∈ Finset.univ.filter (· < l), ∑ i : Fin m,
            (if l = k then cellInf (fun s ↦ B s i j) N T l -
                gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T l l
              else if l < k then -(gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T k l)
              else 0) * X (k, i)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun i _ ↦ ?_
          have hkl : k < l := (Finset.mem_filter.mp hk).2
          simp [hkl.ne', hkl.not_gt]
        rw [h2_zero, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlk : l < k := (Finset.mem_filter.mp hk).2
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [hlk.ne, ↓reduceIte, hlk]
        ring
      rw [hdiag_eq, hoff_eq]
      ring
    have hb_le : bFn t j ≤ cellSup (fun s ↦ bFn s j) N T l :=
      le_cellSup_of_mem hN hT.le (fun s hs ↦ hMb s hs j) l htl
    have hX_lj := hX.le_mulVec (l, j)
    dsimp only at hX_lj
    linarith
  refine ⟨⟨hx_cone, hAx_feas⟩, ?_⟩
  rw [continuousBilin_apply]
  have hterm : ∀ i : Fin m,
      (∫ t, (cVec i : ℝ → ℝ) t * (xVec i : ℝ → ℝ) t ∂(intervalMeasure T)) ≤
      gridStep N T * ∑ k : Fin N, cellSup (fun t ↦ cFn t i) N T k * X (k, i) := fun i ↦ by
    let w_step : Fin N → ℝ := fun k ↦ cellSup (fun t ↦ cFn t i) N T k * X (k, i)
    have hc_ae := lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas hc_bdd i
    have hle_ae : (fun t ↦ (cVec i : ℝ → ℝ) t * (xVec i : ℝ → ℝ) t) ≤ᵐ[intervalMeasure T]
        fun t ↦ w_step (gridIdx N hN T t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hc_ae, hx_ae] with t ht hct hxt
      rw [hct, hxt i]
      have htk : t ∈ Set.Icc (gridLo N T (gridIdx N hN T t)) (gridHi N T (gridIdx N hN T t)) :=
        mem_gridIcc_of_mem_Icc hN hT ht
      exact mul_le_mul_of_nonneg_right
        (le_cellSup_of_mem hN hT.le (fun s hs ↦ hc_bdd.choose_spec s hs i) _ htk)
        (hX.nonneg (gridIdx N hN T t, i))
    calc (∫ t, (cVec i : ℝ → ℝ) t * (xVec i : ℝ → ℝ) t ∂(intervalMeasure T))
        ≤ ∫ t, w_step (gridIdx N hN T t) ∂(intervalMeasure T) :=
          integral_mono_ae (lpTop_mul_integrable (cVec i) (xVec i))
            (integrable_stepFun hN T w_step) hle_ae
      _ = gridStep N T * ∑ k : Fin N, w_step k := integral_stepFun hN hT w_step
  calc ∑ i : Fin m, ∫ t, (cVec i : ℝ → ℝ) t * (xVec i : ℝ → ℝ) t ∂(intervalMeasure T)
      ≤ ∑ i : Fin m, gridStep N T * ∑ k : Fin N, cellSup (fun t ↦ cFn t i) N T k * X (k, i) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = gridStep N T * ((fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) ⬝ᵥ X) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp [dotProduct, Fintype.sum_prod_type]

private lemma one_add_mul_sum_range_pow (r : ℝ) (k : ℕ) :
    1 + r * ∑ l ∈ Finset.range k, (1 + r) ^ l = (1 + r) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ']
    ring

/-- Uniform `N`-independent discrete Gronwall bound for any dual feasible vector `Y` of
`discreteLPMat T B K` under uniform column-sum coercivity `δ / 2`. -/
lemma discreteGronwall_dual_bound {m n N : ℕ} (hN : 0 < N)
    {T δ M_K M_c : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hMK : 0 ≤ M_K) (hMc : 0 ≤ M_c)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    {cFn : ℝ → Fin m → ℝ}
    (hK_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (hc_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    (hdiag : ∀ k : Fin N, ∀ j : Fin n,
      δ / 2 ≤ (∑ i : Fin m, cellInf (fun t ↦ B t i j) N T k) -
        gridStep N T * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k k)
    {Y : Fin N × Fin n → ℝ}
    (hY : LinearProgramming.IsIneqDualFeasible (discreteLPMat T B K)
      (fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) Y)
    (k : Fin N) (j : Fin n) :
    0 ≤ Y (k, j) ∧ Y (k, j) ≤ (2 * (m : ℝ) * M_c / δ) * Real.exp ((2 * (m : ℝ) * M_K / δ) * T) := by
  let h : ℝ := gridStep N T
  have hh : 0 ≤ h := (gridStep_pos hN hT).le
  let S : Fin N → ℝ := fun l ↦ ∑ j' : Fin n, Y (l, j')
  have hS_step : ∀ k' : Fin N,
      (δ / 2) * S k' ≤ (m : ℝ) * M_c + (h * (m : ℝ) * M_K) *
        ∑ l ∈ Finset.univ.filter (· < k'), S l := by
    intro k'
    have hsum_dual : ∑ i : Fin m, ((discreteLPMat T B K)ᵀ *ᵥ Y) (k', i) ≤ (m : ℝ) * M_c := by
      calc ∑ i : Fin m, ((discreteLPMat T B K)ᵀ *ᵥ Y) (k', i)
          ≤ ∑ i : Fin m, cellSup (fun t ↦ cFn t i) N T k' :=
            Finset.sum_le_sum fun i _ ↦ hY.le (k', i)
        _ ≤ ∑ _i : Fin m, M_c := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans (abs_cellSup_le hN hT.le (fun t ht ↦ hc_bdd t ht i) k')
        _ = (m : ℝ) * M_c := by simp
    have hmul_row : ∀ i : Fin m, ((discreteLPMat T B K)ᵀ *ᵥ Y) (k', i) =
        (∑ j' : Fin n, (cellInf (fun t ↦ B t i j') N T k' -
          h * gridSup2 (fun s t ↦ K s t i j') N T k' k') * Y (k', j')) -
        h * ∑ l ∈ Finset.univ.filter (· < k'), ∑ j' : Fin n,
          gridSup2 (fun s t ↦ K s t i j') N T k' l * Y (l, j') := fun i ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, discreteLPMat, Matrix.of_apply,
        Fintype.sum_prod_type]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k'), Finset.erase_eq]
      have hfilt : (Finset.univ \ {k'} : Finset (Fin N)) =
          Finset.univ.filter (· < k') ∪ Finset.univ.filter (k' < ·) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
          Finset.mem_union, Finset.mem_filter]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.univ.filter (· < k')) (Finset.univ.filter (k' < ·)) :=
        Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ h1.not_gt h2
      rw [hfilt, Finset.sum_union hdisj]
      have hgt0 : (∑ l ∈ Finset.univ.filter (k' < ·), ∑ j' : Fin n,
          (if l = k' then cellInf (fun t ↦ B t i j') N T l -
              h * gridSup2 (fun s t ↦ K s t i j') N T l l
            else if l < k' then -(h * gridSup2 (fun s t ↦ K s t i j') N T k' l) else 0) *
            Y (l, j')) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun j' _ ↦ ?_
        have hkl : k' < l := (Finset.mem_filter.mp hl).2
        simp [hkl.ne', hkl.not_gt]
      have hlt_eq : (∑ l ∈ Finset.univ.filter (· < k'), ∑ j' : Fin n,
          (if l = k' then cellInf (fun t ↦ B t i j') N T l -
              h * gridSup2 (fun s t ↦ K s t i j') N T l l
            else if l < k' then -(h * gridSup2 (fun s t ↦ K s t i j') N T k' l) else 0) *
            Y (l, j')) =
          -(h * ∑ l ∈ Finset.univ.filter (· < k'), ∑ j' : Fin n,
            gridSup2 (fun s t ↦ K s t i j') N T k' l * Y (l, j')) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlk : l < k' := (Finset.mem_filter.mp hl).2
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp only [hlk.ne, ↓reduceIte, hlk]
        ring
      rw [hgt0, add_zero, hlt_eq]
      simp only [↓reduceIte, sub_eq_add_neg, h]
    have hsum_eq : ∑ i : Fin m, ((discreteLPMat T B K)ᵀ *ᵥ Y) (k', i) =
        (∑ j' : Fin n, ((∑ i : Fin m, cellInf (fun t ↦ B t i j') N T k') -
          h * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j') N T k' k') * Y (k', j')) -
        h * ∑ l ∈ Finset.univ.filter (· < k'), ∑ j' : Fin n,
          (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j') N T k' l) * Y (l, j') := by
      simp_rw [hmul_row, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
      · congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul]
    have hdiag_ge : (δ / 2) * S k' ≤ ∑ j' : Fin n,
        ((∑ i : Fin m, cellInf (fun t ↦ B t i j') N T k') -
          h * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j') N T k' k') * Y (k', j') := by
      dsimp [S]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j' _ ↦
        mul_le_mul_of_nonneg_right (hdiag k' j') (hY.nonneg (k', j'))
    have htail_le : h * ∑ l ∈ Finset.univ.filter (· < k'), ∑ j' : Fin n,
        (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j') N T k' l) * Y (l, j') ≤
        (h * (m : ℝ) * M_K) * ∑ l ∈ Finset.univ.filter (· < k'), S l := by
      calc h * ∑ l ∈ Finset.univ.filter (· < k'), ∑ j' : Fin n,
            (∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j') N T k' l) * Y (l, j')
          ≤ h * ((m : ℝ) * M_K * ∑ l ∈ Finset.univ.filter (· < k'), S l) := by
            refine mul_le_mul_of_nonneg_left ?_ hh
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun l _ ↦ ?_
            dsimp [S]
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j' _ ↦ mul_le_mul_of_nonneg_right ?_ (hY.nonneg (l, j'))
            calc ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j') N T k' l
                ≤ ∑ _i : Fin m, M_K := Finset.sum_le_sum fun i _ ↦
                  (le_abs_self _).trans
                    (abs_gridSup2_le hN hT.le (fun s hs t ht ↦ hK_bdd s hs t ht i j') k' l)
              _ = (m : ℝ) * M_K := by simp
        _ = (h * (m : ℝ) * M_K) * ∑ l ∈ Finset.univ.filter (· < k'), S l := by ring
    linarith
  let A : ℝ := 2 * (m : ℝ) * M_c / δ
  let r : ℝ := h * (2 * (m : ℝ) * M_K / δ)
  have hA : 0 ≤ A := by positivity
  have hr : 0 ≤ r := by positivity
  have hS_rec : ∀ k' : Fin N, S k' ≤ A + r * ∑ l ∈ Finset.univ.filter (· < k'), S l := by
    intro k'
    have hmul := mul_le_mul_of_nonneg_left (hS_step k') (show 0 ≤ 2 / δ by positivity)
    have h1 : (2 / δ) * ((δ / 2) * S k') = S k' := by field_simp [hδ.ne']
    have h2 : (2 / δ) * ((m : ℝ) * M_c + (h * (m : ℝ) * M_K) *
        ∑ l ∈ Finset.univ.filter (· < k'), S l) =
        A + r * ∑ l ∈ Finset.univ.filter (· < k'), S l := by
      dsimp [A, r]; field_simp [hδ.ne']
    linarith
  have hS_pow : ∀ u : ℕ, ∀ hu : u < N, S ⟨u, hu⟩ ≤ A * (1 + r) ^ u := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      have hsum_bound : ∑ l ∈ Finset.univ.filter (· < (⟨u, hu⟩ : Fin N)), S l ≤
          ∑ l ∈ Finset.range u, A * (1 + r) ^ l := by
        have hbij : ∑ l ∈ Finset.univ.filter (· < (⟨u, hu⟩ : Fin N)), S l =
            ∑ l ∈ Finset.range u with l < u, if hl : l < N then S ⟨l, hl⟩ else 0 := by
          refine Finset.sum_bij (fun l _ ↦ l.1)
            (fun l hl ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_filter.mp hl).2,
              (Finset.mem_filter.mp hl).2⟩)
            (fun l₁ _ l₂ _ heq ↦ Fin.ext heq)
            (fun l hl ↦ ⟨⟨l, (Finset.mem_range.mp (Finset.mem_filter.mp hl).1).trans hu⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hl).2⟩, rfl⟩)
            (fun l _ ↦ ?_)
          have hlN : l.1 < N := l.isLt
          simp [hlN]
        rw [hbij]
        calc ∑ l ∈ Finset.range u with l < u, (if hl : l < N then S ⟨l, hl⟩ else 0)
            = ∑ l ∈ Finset.range u, (if hl : l < N then S ⟨l, hl⟩ else 0) := by
              congr 1; ext l; simp [Finset.mem_range]
          _ ≤ ∑ l ∈ Finset.range u, A * (1 + r) ^ l := by
              refine Finset.sum_le_sum fun l hl ↦ ?_
              have hlu : l < u := Finset.mem_range.mp hl
              have hlN : l < N := hlu.trans hu
              simp only [hlN, ↓reduceDIte]
              exact ih l hlu hlN
      have hle := hS_rec ⟨u, hu⟩
      have hmul_r := mul_le_mul_of_nonneg_left hsum_bound hr
      calc S ⟨u, hu⟩ ≤ A + r * ∑ l ∈ Finset.range u, A * (1 + r) ^ l := by linarith
        _ = A * (1 + r * ∑ l ∈ Finset.range u, (1 + r) ^ l) := by
            rw [← Finset.mul_sum]; ring
        _ = A * (1 + r) ^ u := by rw [one_add_mul_sum_range_pow]
  have h1r_exp : (1 + r) ^ k.1 ≤ Real.exp ((2 * (m : ℝ) * M_K / δ) * T) := by
    have hstep1 : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hpow : (1 + r) ^ k.1 ≤ (Real.exp r) ^ k.1 := pow_le_pow_left₀ (by linarith) hstep1 k.1
    rw [← Real.exp_nat_mul] at hpow
    have hkN : (k.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt.le
    have hmul_le : (k.1 : ℝ) * r ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_right hkN hr
    have hNr : (N : ℝ) * r = (2 * (m : ℝ) * M_K / δ) * T := by
      dsimp [r, h, gridStep]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
      field_simp [hN0, hδ.ne']
    exact hpow.trans (Real.exp_le_exp.mpr (hmul_le.trans_eq hNr))
  have hSk_le : S k ≤ A * Real.exp ((2 * (m : ℝ) * M_K / δ) * T) :=
    (hS_pow k.1 k.isLt).trans (mul_le_mul_of_nonneg_left h1r_exp hA)
  have hYj_le : Y (k, j) ≤ S k :=
    Finset.single_le_sum (fun j' _ ↦ hY.nonneg (k, j')) (Finset.mem_univ j)
  exact ⟨hY.nonneg (k, j), hYj_le.trans hSk_le⟩

/-- Constructs a family of optimal discrete primal-dual pairs `(X_N, Y_N)` for all `N ≥ N₀`,
with `Y_N` uniformly bounded by an `N`-independent Gronwall constant `R` and `X_N` embedding into
continuous primal feasible solutions. -/
lemma exists_discrete_dual_seq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T))
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (bFn : ℝ → Fin n → ℝ)
    (hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure T))
    (hb_bdd : ∃ M_b : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b)
    (cFn : ℝ → Fin m → ℝ)
    (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure T))
    (hc_bdd : ∃ M_c : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    (hK_nn : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hc_nn : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ cFn t i)
    {δ : ℝ} (hδ : 0 < δ) (hcol : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin n, δ ≤ ∑ i : Fin m, B t i j) :
    let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_meas hb_bdd
    let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_meas hc_bdd
    ∃ (R : ℝ) (N₀ : ℕ), 0 ≤ R ∧ 0 < N₀ ∧
      ∀ N, N₀ ≤ N → ∃ (hN : 0 < N) (X : Fin N × Fin m → ℝ) (Y : Fin N × Fin n → ℝ),
        LinearProgramming.IsIneqPrimalOptimal (discreteLPMat T B K)
          (fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1)
          (fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) X ∧
        LinearProgramming.IsIneqDualOptimal (discreteLPMat T B K)
          (fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1)
          (fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) Y ∧
        ((fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) ⬝ᵥ X =
          (fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1) ⬝ᵥ Y) ∧
        (∀ k j, 0 ≤ Y (k, j) ∧ Y (k, j) ≤ R) ∧
        continuousOfGridVec hN T (fun k i ↦ X (k, i)) ∈
          primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T) (continuousBilin n T)
            (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec ∧
        continuousBilin m T cVec (continuousOfGridVec hN T (fun k i ↦ X (k, i))) ≤
          gridStep N T * ((fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1) ⬝ᵥ Y) := by
  intro bVec cVec
  let M_K : ℝ := max hK_bdd.choose 0
  let M_c : ℝ := max hc_bdd.choose 0
  have hMK : 0 ≤ M_K := le_max_right _ _
  have hMc : 0 ≤ M_c := le_max_right _ _
  have hK_le : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K :=
    fun s hs t ht i j ↦ (hK_bdd.choose_spec s hs t ht i j).trans (le_max_left _ _)
  have hc_le : ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c :=
    fun t ht i ↦ (hc_bdd.choose_spec t ht i).trans (le_max_left _ _)
  obtain ⟨N₁, hN₁, hmod⟩ :=
    exists_grid_modulus_of_continuousOn hm hn hT hB_cont (ε := δ / (4 * (m : ℝ))) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt
    (div_pos (show 0 < δ / 4 by positivity) (show 0 < T * ((m : ℝ) * M_K + 1) by positivity))
  let R : ℝ := (2 * (m : ℝ) * M_c / δ) * Real.exp ((2 * (m : ℝ) * M_K / δ) * T)
  refine ⟨R, max N₁ (N₂ + 1), by positivity, lt_of_lt_of_le hN₁ (le_max_left _ _), fun N hN_ge ↦ ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN_ge
  have hN2 : N₂ + 1 ≤ N := (le_max_right _ _).trans hN_ge
  have hN : 0 < N := lt_of_lt_of_le hN₁ hN1
  have hdiag : ∀ k : Fin N, ∀ j : Fin n,
      δ / 2 ≤ (∑ i : Fin m, cellInf (fun t ↦ B t i j) N T k) -
        gridStep N T * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k k := fun k j ↦ by
    have hk_mem : gridLo N T k ∈ Set.Icc (gridLo N T k) (gridHi N T k) :=
      ⟨le_rfl, gridLo_le_gridHi hT.le k⟩
    have hB_diff : ∑ i : Fin m, (B (gridLo N T k) i j - cellInf (fun t ↦ B t i j) N T k) ≤
        δ / 4 := by
      calc ∑ i : Fin m, (B (gridLo N T k) i j - cellInf (fun t ↦ B t i j) N T k)
          ≤ ∑ _i : Fin m, δ / (4 * (m : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hmod N hN1 k (gridLo N T k) hk_mem i j
        _ = (m : ℝ) * (δ / (4 * (m : ℝ))) := by simp
        _ = δ / 4 := by field_simp [show (m : ℝ) ≠ 0 by positivity]
    have hcol_k := hcol (gridLo N T k) (gridIcc_subset_Icc hN hT.le k hk_mem) j
    have hcell_ge : 3 * δ / 4 ≤ ∑ i : Fin m, cellInf (fun t ↦ B t i j) N T k := by
      rw [Finset.sum_sub_distrib] at hB_diff
      linarith
    have hstep_le : gridStep N T * ((m : ℝ) * M_K) ≤ δ / 4 := by
      have hcast : (N₂ : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN2
      have h1 : 1 / (N : ℝ) < (δ / 4) / (T * ((m : ℝ) * M_K + 1)) :=
        (one_div_le_one_div_of_le (by positivity) hcast).trans_lt hN₂
      have h2 : gridStep N T * ((m : ℝ) * M_K + 1) < δ / 4 := by
        dsimp [gridStep]
        have heq : T / (N : ℝ) * ((m : ℝ) * M_K + 1) =
            (1 / (N : ℝ)) * (T * ((m : ℝ) * M_K + 1)) := by ring
        rw [heq]
        calc (1 / (N : ℝ)) * (T * ((m : ℝ) * M_K + 1))
            < ((δ / 4) / (T * ((m : ℝ) * M_K + 1))) * (T * ((m : ℝ) * M_K + 1)) :=
              mul_lt_mul_of_pos_right h1 (by positivity)
          _ = δ / 4 := div_mul_cancel₀ _ (by positivity)
      have h3 : (m : ℝ) * M_K ≤ (m : ℝ) * M_K + 1 := by linarith
      exact (mul_le_mul_of_nonneg_left h3 (gridStep_pos hN hT).le).trans h2.le
    have hK_term : gridStep N T * ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k k ≤
        δ / 4 := by
      refine (mul_le_mul_of_nonneg_left ?_ (gridStep_pos hN hT).le).trans hstep_le
      calc ∑ i : Fin m, gridSup2 (fun s t ↦ K s t i j) N T k k
          ≤ ∑ _i : Fin m, M_K := Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans
              (abs_gridSup2_le hN hT.le (fun s hs t ht ↦ hK_le s hs t ht i j) k k)
        _ = (m : ℝ) * M_K := by simp
    linarith
  have hP := discreteLP_primal_feasible hN hT hδ hMK hb_bdd.choose_spec hK_le hdiag
  have hD := discreteLP_dual_zero_feasible (B := B) (K := K) hN hT.le hc_le hc_nn
  obtain ⟨X, Y, hX_opt, hY_opt, hval⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible hP
      ⟨0, hD⟩
  have hY_bdd : ∀ k j, 0 ≤ Y (k, j) ∧ Y (k, j) ≤ R := fun k j ↦
    discreteGronwall_dual_bound hN hT hδ hMK hMc hK_le hc_le hdiag hY_opt.1 k j
  obtain ⟨hcont_feas, hcont_cost⟩ :=
    continuous_primal_of_discrete hN hT hB_meas hB_bdd hK_meas hK_bdd bFn hb_meas hb_bdd
      cFn hc_meas hc_bdd hK_nn hX_opt.1
  refine ⟨hN, X, Y, hX_opt, hY_opt, hval, hY_bdd, hcont_feas, ?_⟩
  simpa only [hval] using hcont_cost

end DiscreteLPAndGronwall

end Papers.arxiv_2211_02522
