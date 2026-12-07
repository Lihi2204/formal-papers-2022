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

public import Papers.arxiv_2211_02522.ContinuousLPDiscretization

import PaperLib.Optimization.Conic.ReflexiveCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous Linear Programming Strong Duality

This module proves strong duality `primalVal = dualVal` for continuous linear programs in Section 5
of `arXiv:2211.02522v2` under standard Lean axioms, via weak $L^2([0, T])$ compactness
(`PaperLib.Optimization.Conic.ReflexiveCone`) and finite-horizon linear programming
discretization.

## Main declarations

- `Papers.arxiv_2211_02522.continuousLP_strong_duality_ae_continuous`: zero duality gap
  `primalVal = dualVal` in `EReal` when $B$ is continuous and entrywise nonnegative on $[0, T]$ with
  $\{z \ge 0 \mid B(t) z \le 0\} = \{0\}$, $b, c$ are bounded measurable and almost-everywhere
  continuous on $[0, T]$ ($c \ge 0$), and $K \ge 0$ is bounded measurable and almost-everywhere
  continuous on $[0, T]^2$.
- `Papers.arxiv_2211_02522.exists_K_bdd_of_continuousOn`,
  `Papers.arxiv_2211_02522.exists_vec_bdd_of_continuousOn`,
  `Papers.arxiv_2211_02522.continuousLP_strong_duality_of_continuous`: specialization when $B, b,
  c, K$ are continuous everywhere on $[0, T]$ and $[0, T]^2$.

## Source correspondence

- `Theorem 5.1` (Grinold 1970 Theorem 3.4, Levinson 1966 Theorem 3; `arXiv:2211.02522v2`,
  `main.tex` lines 476–485): `continuousLP_strong_duality_ae_continuous`,
  `continuousLP_strong_duality_of_continuous`.

## Formalization Notes

- Both cited literature theorems (Levinson 1966 Theorem 3, p. 79; Grinold 1970 Theorem 3.4, p. 91)
  assume $B(t)$ is continuous *everywhere* on $[0, T]$, whereas `Theorem 5.1` (`main.tex` lines
  484–485) groups $B(t)$ with $b(t), c(t), K(s, t)$ as merely almost-everywhere continuous. If
  $B(t)$ is allowed a single discontinuity at $t = 0$ ($B(0) = 1$, $B(t) = t$ for $t \in (0, 1]$,
  $K = 0$, $b(t) = \sqrt{t}$, $c(t) = 1$), then `(5.1)`, `(5.2)`, and a.e. continuity all hold yet
  `primalVal = ⊤` while `dualVal ≤ 3 < ⊤` (`continuousLP_errata_ae_continuous_B_duality_gap` in
  `ContinuousLPExamples.lean`; see `README.md#formalization-notes`).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2211_02522

section L2WeakCompactness

private noncomputable def lInfToL2Fun {T : ℝ} (f : LInfSpace T) :
    MeasureTheory.Lp ℝ 2 (intervalMeasure T) :=
  ((Lp.memLp f).mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ by exact le_top)).toLp (f : ℝ → ℝ)

private lemma lInfToL2Fun_ae {T : ℝ} (f : LInfSpace T) :
    (lInfToL2Fun f : ℝ → ℝ) =ᵐ[intervalMeasure T] (f : ℝ → ℝ) :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent (show (2 : ℝ≥0∞) ≤ ⊤ by exact le_top))

private lemma lInfToL2Fun_eq_of_bdd {T R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (intervalMeasure T))
    (hf_bdd : ∀ᵐ t ∂(intervalMeasure T), 0 ≤ f t ∧ f t ≤ R) :
    ∃ g : LInfSpace T, lInfToL2Fun g =
      (MemLp.mono_exponent (memLp_top_of_bound hf_meas R (by
        filter_upwards [hf_bdd] with t ht
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1], ht.2⟩)) (show (2 : ℝ≥0∞) ≤ ⊤ by exact le_top)).toLp f ∧
      (g : ℝ → ℝ) =ᵐ[intervalMeasure T] f ∧
      ∀ᵐ t ∂(intervalMeasure T), 0 ≤ (g : ℝ → ℝ) t ∧ (g : ℝ → ℝ) t ≤ R := by
  have hmemTop : MemLp f ⊤ (intervalMeasure T) :=
    memLp_top_of_bound hf_meas R (by
      filter_upwards [hf_bdd] with t ht
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [ht.1], ht.2⟩)
  let g : LInfSpace T := hmemTop.toLp f
  have hg_ae : (g : ℝ → ℝ) =ᵐ[intervalMeasure T] f := MemLp.coeFn_toLp hmemTop
  have hl2_eq : lInfToL2Fun g = (hmemTop.mono_exponent le_top).toLp f := by
    refine Lp.ext ?_
    exact (lInfToL2Fun_ae g).trans (hg_ae.trans (MemLp.coeFn_toLp _).symm)
  refine ⟨g, hl2_eq, hg_ae, ?_⟩
  filter_upwards [hg_ae, hf_bdd] with t ht1 ht2
  rw [ht1]
  exact ht2

private noncomputable def lInfToL2Vec {n : ℕ} {T : ℝ} (y : LInfVec n T) :
    PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T)) :=
  WithLp.toLp 2 (fun j ↦ lInfToL2Fun (y j))

private lemma inner_lInfToL2Vec_eq_continuousBilin {n : ℕ} {T : ℝ} (u y : LInfVec n T) :
    ⟪lInfToL2Vec u, lInfToL2Vec y⟫ = continuousBilin n T u y := by
  rw [PiLp.inner_apply, continuousBilin_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lInfToL2Fun_ae (u j), lInfToL2Fun_ae (y j)] with t ht1 ht2
  simp only [lInfToL2Vec, RCLike.inner_apply, conj_trivial]
  change ((lInfToL2Fun (y j) : ℝ → ℝ) t) * ((lInfToL2Fun (u j) : ℝ → ℝ) t) = _
  rw [ht1, ht2, mul_comm]

private noncomputable def boxL2Set (n : ℕ) (T R : ℝ) :
    Set (PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T))) :=
  {y | ∀ j : Fin n, ∀ᵐ t ∂(intervalMeasure T), 0 ≤ (y j : ℝ → ℝ) t ∧ (y j : ℝ → ℝ) t ≤ R}

private lemma mem_boxL2Set_iff_setIntegral {n : ℕ} {T R : ℝ}
    (y : PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T))) :
    y ∈ boxL2Set n T R ↔ ∀ j : Fin n, ∀ s : Set ℝ, MeasurableSet s →
      0 ≤ ∫ t in s, (y j : ℝ → ℝ) t ∂(intervalMeasure T) ∧
      ∫ t in s, (y j : ℝ → ℝ) t ∂(intervalMeasure T) ≤
        R * (intervalMeasure T).real s := by
  constructor
  · intro hy j s hs
    have hyj_int : Integrable (y j : ℝ → ℝ) (intervalMeasure T) :=
      memLp_one_iff_integrable.mp ((Lp.memLp (y j)).mono_exponent one_le_two)
    refine ⟨setIntegral_nonneg_ae hs ?_, ?_⟩
    · filter_upwards [hy j] with t ht _
      exact ht.1
    · calc ∫ t in s, (y j : ℝ → ℝ) t ∂(intervalMeasure T)
          ≤ ∫ _ in s, R ∂(intervalMeasure T) := by
            refine setIntegral_mono_ae_restrict hyj_int.integrableOn
              (integrableOn_const (measure_ne_top (intervalMeasure T) s)) ?_
            filter_upwards [ae_restrict_of_ae (hy j)] with t ht
            exact ht.2
        _ = (intervalMeasure T).real s * R := by rw [setIntegral_const, smul_eq_mul]
        _ = R * (intervalMeasure T).real s := mul_comm _ _
  · intro hy j
    have hyj_int : Integrable (y j : ℝ → ℝ) (intervalMeasure T) :=
      memLp_one_iff_integrable.mp ((Lp.memLp (y j)).mono_exponent one_le_two)
    have hnn : 0 ≤ᵐ[intervalMeasure T] (y j : ℝ → ℝ) :=
      ae_nonneg_of_forall_setIntegral_nonneg hyj_int fun s hs _ ↦ (hy j s hs).1
    have hle : (y j : ℝ → ℝ) ≤ᵐ[intervalMeasure T] fun _ ↦ R := by
      refine ae_le_of_forall_setIntegral_le hyj_int (integrable_const R) fun s hs _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      exact (hy j s hs).2
    filter_upwards [hnn, hle] with t ht1 ht2
    exact ⟨ht1, ht2⟩

private lemma isClosed_boxL2Set (n : ℕ) (T R : ℝ) : IsClosed (boxL2Set n T R) := by
  let H := PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T))
  let singleInd : Fin n → ∀ s : Set ℝ, MeasurableSet s → H := fun j s hs ↦
    WithLp.toLp 2 fun j' ↦ if j' = j then
      indicatorConstLp 2 hs (measure_ne_top (intervalMeasure T) s) (1 : ℝ) else 0
  have hinner : ∀ (y : H) (j : Fin n) (s : Set ℝ) (hs : MeasurableSet s),
      ⟪singleInd j s hs, y⟫ = ∫ t in s, (y j : ℝ → ℝ) t ∂(intervalMeasure T) := fun y j s hs ↦ by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp only [singleInd, ↓reduceIte]
      exact MeasureTheory.L2.inner_indicatorConstLp_one hs (measure_ne_top _ s) (y j)
    · intro j' _ hj'
      simp [singleInd, hj']
    · intro h; exact False.elim (h (Finset.mem_univ j))
  have heq : boxL2Set n T R = ⋂ j : Fin n, ⋂ s : {s : Set ℝ // MeasurableSet s},
      {y : H | 0 ≤ ⟪singleInd j s.1 s.2, y⟫ ∧
        ⟪singleInd j s.1 s.2, y⟫ ≤ R * (intervalMeasure T).real s.1} := by
    ext y
    rw [mem_boxL2Set_iff_setIntegral]
    simp only [Set.mem_iInter, Subtype.forall, hinner]
    rfl
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_iInter fun s ↦ ?_
  have hcont : Continuous fun y : H ↦ ⟪singleInd j s.1 s.2, y⟫ :=
    continuous_const.inner continuous_id
  exact (isClosed_Ici.preimage hcont).inter (isClosed_Iic.preimage hcont)

private lemma convex_boxL2Set (n : ℕ) (T R : ℝ) : Convex ℝ (boxL2Set n T R) := by
  intro x hx y hy a b ha hb hab j
  filter_upwards [hx j, hy j, Lp.coeFn_add (a • x j) (b • y j),
    Lp.coeFn_smul a (x j), Lp.coeFn_smul b (y j)] with t hxt hyt hadd hax hby
  change 0 ≤ ((a • x + b • y) j : ℝ → ℝ) t ∧ ((a • x + b • y) j : ℝ → ℝ) t ≤ R
  have heq : ((a • x + b • y) j : ℝ → ℝ) t = a * (x j : ℝ → ℝ) t + b * (y j : ℝ → ℝ) t := by
    change ((a • x j + b • y j : MeasureTheory.Lp ℝ 2 (intervalMeasure T)) : ℝ → ℝ) t = _
    rw [hadd, Pi.add_apply, hax, hby, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [heq]
  exact ⟨add_nonneg (mul_nonneg ha hxt.1) (mul_nonneg hb hyt.1), by nlinarith [hxt.2, hyt.2]⟩

private lemma isBounded_boxL2Set (n : ℕ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    Bornology.IsBounded (boxL2Set n T R) := by
  let B : ℝ := Real.sqrt (n : ℝ) * (R * Real.sqrt T)
  refine Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨B, fun y hy ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 ≤ B ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hcomp : ∀ j : Fin n, ‖y j‖ ^ 2 ≤ R ^ 2 * T := fun j ↦ by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      calc ∫ t, ⟪(y j : ℝ → ℝ) t, (y j : ℝ → ℝ) t⟫ ∂(intervalMeasure T)
          ≤ ∫ _ : ℝ, R ^ 2 ∂(intervalMeasure T) := by
            refine integral_mono_ae (MeasureTheory.L2.integrable_inner (y j) (y j))
              (integrable_const (R ^ 2)) ?_
            filter_upwards [hy j] with t ht
            simp only [RCLike.inner_apply, conj_trivial]
            nlinarith [ht.1, ht.2]
        _ = (intervalMeasure T).real Set.univ * R ^ 2 := by
            rw [integral_const, smul_eq_mul, Measure.real_def]
        _ = R ^ 2 * T := by
            rw [Measure.real_def, intervalMeasure_def, Measure.restrict_apply_univ,
              Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT]
            ring
    calc ∑ j : Fin n, ‖y j‖ ^ 2
        ≤ ∑ _j : Fin n, R ^ 2 * T := Finset.sum_le_sum fun j _ ↦ hcomp j
      _ = (n : ℝ) * (R ^ 2 * T) := by simp
      _ = B ^ 2 := by
          dsimp [B]
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow, Real.sq_sqrt hT]
  have hB : 0 ≤ B := by positivity
  rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt hsq

private lemma isCompact_toWeakSpace_boxL2Set (n : ℕ) {T R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) :
    IsCompact (toWeakSpace ℝ
      (PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T))) '' boxL2Set n T R) :=
  NormedSpace.isCompact_toWeakSpace_of_isClosed_convex_isBounded
    NormedSpace.bijective_inclusionInDoubleDual_of_innerProductSpace
    (isClosed_boxL2Set n T R) (convex_boxL2Set n T R) (isBounded_boxL2Set n hT hR)

private lemma boxL2Set_to_lInfVec {n : ℕ} {T R : ℝ} (hR : 0 ≤ R)
    {y : PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T))}
    (hy : y ∈ boxL2Set n T R) :
    ∃ yInf : LInfVec n T, yInf ∈ nonnegLInfCone n T ∧ lInfToL2Vec yInf = y ∧
      ∀ j, ∀ᵐ t ∂(intervalMeasure T), 0 ≤ (yInf j : ℝ → ℝ) t ∧ (yInf j : ℝ → ℝ) t ≤ R := by
  have hex : ∀ j : Fin n, ∃ g : LInfSpace T, lInfToL2Fun g = y j ∧
      ∀ᵐ t ∂(intervalMeasure T), 0 ≤ (g : ℝ → ℝ) t ∧ (g : ℝ → ℝ) t ≤ R := fun j ↦ by
    obtain ⟨g, hl2, _, hbdd⟩ := lInfToL2Fun_eq_of_bdd hR (Lp.aestronglyMeasurable (y j)) (hy j)
    have htoLp : (MemLp.mono_exponent (memLp_top_of_bound (Lp.aestronglyMeasurable (y j)) R (by
        filter_upwards [hy j] with t ht
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1], ht.2⟩)) le_top).toLp (y j : ℝ → ℝ) = y j :=
      Lp.ext (MemLp.coeFn_toLp _)
    exact ⟨g, hl2.trans htoLp, hbdd⟩
  choose g hg_eq hg_bdd using hex
  refine ⟨g, fun j ↦ ?_, ?_, hg_bdd⟩
  · filter_upwards [hg_bdd j] with t ht
    exact ht.1
  · exact PiLp.ext fun j ↦ hg_eq j

end L2WeakCompactness

section ContinuousLPStrongDuality

private lemma integrable_gridDiff2 {N : ℕ} (hN : 0 < N) {T M : ℝ} (hT : 0 < T)
    (hM : 0 ≤ M) {g : ℝ → ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.1 p.2)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hg_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |g s t| ≤ M) :
    Integrable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then gridSup2 g N T (gridIdx N hN T p.1) (gridIdx N hN T p.2) - g p.1 p.2
      else 0) ((intervalMeasure T).prod (intervalMeasure T)) := by
  let μ2 := (intervalMeasure T).prod (intervalMeasure T)
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ gridIdx N hN T p.1) :=
    (measurable_gridIdx N hN T).comp measurable_fst
  have hm2 : Measurable (fun p : ℝ × ℝ ↦ gridIdx N hN T p.2) :=
    (measurable_gridIdx N hN T).comp measurable_snd
  have hsum_eq : (fun p : ℝ × ℝ ↦
      gridSup2 g N T (gridIdx N hN T p.1) (gridIdx N hN T p.2)) =
      fun p : ℝ × ℝ ↦ ∑ k : Fin N, ∑ l : Fin N,
        if gridIdx N hN T p.1 = k ∧ gridIdx N hN T p.2 = l then
          gridSup2 g N T k l else 0 := by
    ext p; symm
    rw [Finset.sum_eq_single (gridIdx N hN T p.1)]
    · rw [Finset.sum_eq_single (gridIdx N hN T p.2)]
      · simp
      · intro l _ hl; simp [hl.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hk; refine Finset.sum_eq_zero fun l _ ↦ ?_; simp [hk.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hm_pair : Measurable (fun p : ℝ × ℝ ↦
      gridSup2 g N T (gridIdx N hN T p.1) (gridIdx N hN T p.2)) := by
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun l _ ↦ ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    exact ((measurableSet_singleton k).preimage hm1).inter
      ((measurableSet_singleton l).preimage hm2)
  have hmeas_ind : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      if p.2 ≤ p.1 then gridSup2 g N T (gridIdx N hN T p.1) (gridIdx N hN T p.2) - g p.1 p.2
      else 0) μ2 := by
    have heq : (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then gridSup2 g N T (gridIdx N hN T p.1) (gridIdx N hN T p.2) - g p.1 p.2
        else 0) = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
          (fun p : ℝ × ℝ ↦
            gridSup2 g N T (gridIdx N hN T p.1) (gridIdx N hN T p.2) - g p.1 p.2) := by
      ext p; simp [Set.indicator]
    rw [heq]
    exact (hm_pair.aestronglyMeasurable.sub hg_meas).indicator
      (measurableSet_le measurable_snd measurable_fst)
  refine Integrable.of_bound hmeas_ind (2 * M) ?_
  have hp_mem : ∀ᵐ p : ℝ × ℝ ∂μ2, p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  filter_upwards [hp_mem] with p hp
  rw [Real.norm_eq_abs]
  split_ifs
  · exact (abs_sub _ _).trans (add_le_add
      (abs_gridSup2_le hN hT.le hg_bdd _ _) (hg_bdd p.1 hp.1 p.2 hp.2)) |>.trans_eq
      (two_mul M).symm
  · rw [abs_zero]; linarith

private lemma dual_step_error_pointwise {m n N : ℕ} (hN : 0 < N) {T R M_B M_K M_c : ℝ}
    (hT : 0 < T) (hMK : 0 ≤ M_K)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    {cFn : ℝ → Fin m → ℝ}
    (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure T))
    (hc_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    {Y : Fin N × Fin n → ℝ}
    (hY : LinearProgramming.IsIneqDualFeasible (discreteLPMat T B K)
      (fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) Y)
    (hY_bdd : ∀ k j, 0 ≤ Y (k, j) ∧ Y (k, j) ≤ R)
    {εB : ℝ}
    (hB_mod : ∀ (k : Fin N) (t : ℝ), t ∈ Set.Icc (gridLo N T k) (gridHi N T k) →
      ∀ i j, B t i j - cellInf (fun s ↦ B s i j) N T k ≤ εB) :
    let yN : LInfVec n T := continuousOfGridVec hN T fun k j ↦ Y (k, j)
    let cVec : LInfVec m T :=
      lpVecOfBound (fun i t ↦ cFn t i) hc_meas ⟨M_c, fun t ht i ↦ hc_bdd t ht i⟩
    ∀ i : Fin m, ∀ᵐ t ∂(intervalMeasure T),
      ((continuousLPDualOp B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN - cVec) i :
        ℝ → ℝ) t ≤
      (R * (n : ℝ) * εB + gridStep N T * ((n : ℝ) * M_K * R)) +
      (R * ∑ j : Fin n, ∫ s, (if s ≤ t then
        gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t) (gridIdx N hN T s) - K t s i j
        else 0) ∂(intervalMeasure T)) +
      (cellSup (fun s ↦ cFn s i) N T (gridIdx N hN T t) - cFn t i) := by
  intro yN cVec i
  have hy_ae : ∀ᵐ s ∂(intervalMeasure T),
      ∀ j, (yN j : ℝ → ℝ) s = Y (gridIdx N hN T s, j) :=
    ae_all_iff.mpr fun j ↦ continuousOfGridVec_ae hN T (fun k j ↦ Y (k, j)) j
  have hK_int : ∀ j : Fin n, ∀ᵐ t ∂(intervalMeasure T), Integrable (fun s ↦
      if s ≤ t then gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t)
        (gridIdx N hN T s) - K t s i j else 0) (intervalMeasure T) := fun j ↦
    (integrable_gridDiff2 hN hT hMK (hK_meas i j)
      (fun s hs t ht ↦ hK_bdd s hs t ht i j)).prod_right_ae
  have hK_int_all : ∀ᵐ t ∂(intervalMeasure T), ∀ j : Fin n, Integrable (fun s ↦
      if s ≤ t then gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t)
        (gridIdx N hN T s) - K t s i j else 0) (intervalMeasure T) :=
    ae_all_iff.mpr hK_int
  have hKy_int : ∀ j : Fin n, ∀ᵐ t ∂(intervalMeasure T),
      Integrable (fun s ↦ if s ≤ t then K t s i j * (yN j : ℝ → ℝ) s else 0)
        (intervalMeasure T) := fun j ↦ by
    have hm_prod : Integrable (fun p : ℝ × ℝ ↦
        if p.2 ≤ p.1 then K p.1 p.2 i j * (yN j : ℝ → ℝ) p.2 else 0)
        ((intervalMeasure T).prod (intervalMeasure T)) := by
      have hm1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ K p.1 p.2 i j * (yN j : ℝ → ℝ) p.2)
          ((intervalMeasure T).prod (intervalMeasure T)) :=
        (hK_meas i j).mul ((Lp.aestronglyMeasurable (yN j)).comp_snd)
      have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
          if p.2 ≤ p.1 then K p.1 p.2 i j * (yN j : ℝ → ℝ) p.2 else 0)
          ((intervalMeasure T).prod (intervalMeasure T)) := by
        have heq : (fun p : ℝ × ℝ ↦
            if p.2 ≤ p.1 then K p.1 p.2 i j * (yN j : ℝ → ℝ) p.2 else 0) =
            Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1}
              (fun p : ℝ × ℝ ↦ K p.1 p.2 i j * (yN j : ℝ → ℝ) p.2) := by
          ext p; simp [Set.indicator]
        rw [heq]
        exact hm1.indicator (measurableSet_le measurable_snd measurable_fst)
      choose C _ hC using lpTop_ae_bound (yN j)
      refine Integrable.of_bound hm2 (max M_K 0 * max C 0) ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc),
        Measure.quasiMeasurePreserving_snd.ae hC] with p ht hs hys
      rw [Real.norm_eq_abs]
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul ((hK_bdd p.1 ht p.2 hs i j).trans (le_max_left _ _))
          (hys.trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
      · rw [abs_zero]; positivity
    exact hm_prod.prod_right_ae
  have hKy_int_all : ∀ᵐ t ∂(intervalMeasure T), ∀ j : Fin n,
      Integrable (fun s ↦ if s ≤ t then K t s i j * (yN j : ℝ → ℝ) s else 0)
        (intervalMeasure T) := ae_all_iff.mpr hKy_int
  have hc_ae := lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas
    ⟨M_c, fun t ht i ↦ hc_bdd t ht i⟩ i
  filter_upwards [Lp.coeFn_sub
    (continuousLPDualOp B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN i) (cVec i),
    continuousLPDualOp_ae B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN i,
    hc_ae, ae_restrict_mem measurableSet_Icc, hy_ae, hK_int_all, hKy_int_all] with
      t hsub hop hct ht hyt hKt hKyt
  simp only [Pi.sub_apply] at hsub ⊢
  rw [hsub, hop, hct]
  set k := gridIdx N hN T t
  have htk : t ∈ Set.Icc (gridLo N T k) (gridHi N T k) := mem_gridIcc_of_mem_Icc hN hT ht
  have hB_le : ∑ j : Fin n, B t i j * (yN j : ℝ → ℝ) t ≤
      (∑ j : Fin n, cellInf (fun s ↦ B s i j) N T k * Y (k, j)) + R * (n : ℝ) * εB := by
    have hterm : ∀ j : Fin n, B t i j * (yN j : ℝ → ℝ) t ≤
        cellInf (fun s ↦ B s i j) N T k * Y (k, j) + R * εB := fun j ↦ by
      rw [hyt j]
      have hy_nn : 0 ≤ Y (k, j) := (hY_bdd k j).1
      have hy_le : Y (k, j) ≤ R := (hY_bdd k j).2
      have hdiff : B t i j - cellInf (fun s ↦ B s i j) N T k ≤ εB := hB_mod k t htk i j
      have hε_nn : 0 ≤ εB := by
        have hinf := cellInf_le_of_mem hN hT.le (fun s hs ↦ hB_bdd s hs i j) k htk
        linarith
      nlinarith
    calc ∑ j : Fin n, B t i j * (yN j : ℝ → ℝ) t
        ≤ ∑ j : Fin n, (cellInf (fun s ↦ B s i j) N T k * Y (k, j) + R * εB) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (∑ j : Fin n, cellInf (fun s ↦ B s i j) N T k * Y (k, j)) + R * (n : ℝ) * εB := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          ring
  have hK_ge : (gridStep N T * ∑ l ∈ Finset.univ.filter (· ≤ k),
        ∑ j : Fin n, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j)) -
      (gridStep N T * ((n : ℝ) * M_K * R) +
        R * ∑ j : Fin n, ∫ s, (if s ≤ t then
          gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) - K t s i j else 0)
          ∂(intervalMeasure T)) ≤
      ∫ s, (if s ≤ t then ∑ j : Fin n, K t s i j * (yN j : ℝ → ℝ) s else 0)
        ∂(intervalMeasure T) := by
    have hsplit_st : (∫ s, (if s ≤ t then ∑ j : Fin n, K t s i j * (yN j : ℝ → ℝ) s else 0)
        ∂(intervalMeasure T)) =
        ∑ j : Fin n, ∫ s, (if s ≤ t then K t s i j * (yN j : ℝ → ℝ) s else 0)
          ∂(intervalMeasure T) := by
      rw [← integral_finset_sum_fun Finset.univ _ (intervalMeasure T) fun j _ ↦ hKyt j]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      split_ifs <;> simp
    have hstep_eq : gridStep N T * ∑ l ∈ Finset.univ.filter (· ≤ k),
        ∑ j : Fin n, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j) =
        ∑ j : Fin n, ∫ s, gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) *
          (if gridIdx N hN T s ≤ k then Y (gridIdx N hN T s, j) else 0)
          ∂(intervalMeasure T) := by
      have hterm_j : ∀ j : Fin n, (∫ s, gridSup2 (fun s' t' ↦ K s' t' i j) N T k
          (gridIdx N hN T s) * (if gridIdx N hN T s ≤ k then Y (gridIdx N hN T s, j) else 0)
          ∂(intervalMeasure T)) =
          gridStep N T * ∑ l ∈ Finset.univ.filter (· ≤ k),
            gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j) := fun j ↦ by
        let v : Fin N → ℝ := fun l ↦
          if l ≤ k then gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j) else 0
        have heq_fn : (fun s ↦ gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) *
            (if gridIdx N hN T s ≤ k then Y (gridIdx N hN T s, j) else 0)) =
            fun s ↦ v (gridIdx N hN T s) := by
          ext s; dsimp [v]; split_ifs <;> simp
        rw [heq_fn, integral_stepFun hN hT v]
        congr 1; simp [v, Finset.sum_filter]
      simp_rw [hterm_j]
      rw [← Finset.mul_sum, Finset.sum_comm]
    have hgap_j : ∀ j : Fin n,
        (∫ s, gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) *
          (if gridIdx N hN T s ≤ k then Y (gridIdx N hN T s, j) else 0) ∂(intervalMeasure T)) -
        (∫ s, (if s ≤ t then K t s i j * (yN j : ℝ → ℝ) s else 0) ∂(intervalMeasure T)) ≤
        gridStep N T * (M_K * R) +
        R * ∫ s, (if s ≤ t then
          gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) - K t s i j else 0)
          ∂(intervalMeasure T) := fun j ↦ by
      let f1 : ℝ → ℝ := fun s ↦ gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) *
        (if gridIdx N hN T s ≤ k then Y (gridIdx N hN T s, j) else 0)
      let f2 : ℝ → ℝ := fun s ↦ if s ≤ t then K t s i j * (yN j : ℝ → ℝ) s else 0
      let f_diag : ℝ → ℝ := fun s ↦
        if t < s ∧ gridIdx N hN T s = k then M_K * R else 0
      let f_err : ℝ → ℝ := fun s ↦ R * (if s ≤ t then
        gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) - K t s i j else 0)
      have hf1_int : Integrable f1 (intervalMeasure T) := by
        let v : Fin N → ℝ := fun l ↦
          if l ≤ k then gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j) else 0
        have heq_fn : f1 = fun s ↦ v (gridIdx N hN T s) := by
          ext s; dsimp [f1, v]; split_ifs <;> simp
        rw [heq_fn]
        exact integrable_stepFun hN T v
      have hf_diag_int : Integrable f_diag (intervalMeasure T) := by
        let v : Fin N → ℝ := fun l ↦ if l = k then M_K * R else 0
        have hle_v : Integrable (fun s ↦ v (gridIdx N hN T s)) (intervalMeasure T) :=
          integrable_stepFun hN T v
        have hm_ind : Measurable f_diag := by
          refine Measurable.ite ?_ measurable_const measurable_const
          exact measurableSet_Ioi.inter ((measurableSet_singleton k).preimage
            (measurable_gridIdx N hN T))
        refine hle_v.mono' hm_ind.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
        rw [Real.norm_eq_abs]
        dsimp [f_diag, v]
        split_ifs with h1 h2
        · rw [abs_of_nonneg (mul_nonneg hMK (le_trans (hY_bdd k j).1 (hY_bdd k j).2))]
        · exact False.elim (h2 h1.2)
        · rw [abs_zero]; exact mul_nonneg hMK (le_trans (hY_bdd k j).1 (hY_bdd k j).2)
        · simp
      have hf_err_int : Integrable f_err (intervalMeasure T) := (hKt j).const_mul R
      have hpw : ∀ᵐ s ∂(intervalMeasure T), f1 s - f2 s ≤ f_diag s + f_err s := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hy_ae] with s hs hys
        dsimp [f1, f2, f_diag, f_err]
        rw [hys j]
        set l := gridIdx N hN T s
        have hsl : s ∈ Set.Icc (gridLo N T l) (gridHi N T l) := mem_gridIcc_of_mem_Icc hN hT hs
        have hY_nn : 0 ≤ Y (l, j) := (hY_bdd l j).1
        have hY_le : Y (l, j) ≤ R := (hY_bdd l j).2
        have hsup_le : K t s i j ≤ gridSup2 (fun s' t' ↦ K s' t' i j) N T k l :=
          le_gridSup2_of_mem hN hT.le (fun s' hs' t' ht' ↦ hK_bdd s' hs' t' ht' i j) k l htk hsl
        have hsup_bnd : gridSup2 (fun s' t' ↦ K s' t' i j) N T k l ≤ M_K :=
          (le_abs_self _).trans (abs_gridSup2_le hN hT.le
            (fun s' hs' t' ht' ↦ hK_bdd s' hs' t' ht' i j) k l)
        by_cases hst : s ≤ t
        · have hlk : l ≤ k := gridIdx_le_of_le hN hT hst
          have hnot_lt : ¬ (t < s ∧ l = k) := fun h ↦ hst.not_gt h.1
          simp only [hst, hlk, ↓reduceIte, hnot_lt]
          have hdiff_nn : 0 ≤ gridSup2 (fun s' t' ↦ K s' t' i j) N T k l - K t s i j :=
            sub_nonneg.mpr hsup_le
          nlinarith
        · have hts : t < s := not_le.mp hst
          have hlk_le : k ≤ l := gridIdx_le_of_le hN hT hts.le
          by_cases hlk : l ≤ k
          · have hlk_eq : l = k := le_antisymm hlk hlk_le
            simp only [hst, hts, hlk_eq, le_rfl, and_self, ↓reduceIte, sub_zero, mul_zero,
              add_zero]
            exact mul_le_mul (hlk_eq ▸ hsup_bnd) (hlk_eq ▸ hY_le) (hlk_eq ▸ hY_nn) hMK
          · simp only [hst, hlk, ↓reduceIte, mul_zero, sub_zero]
            split_ifs
            · exact add_nonneg (mul_nonneg hMK (le_trans hY_nn hY_le)) le_rfl
            · norm_num
      have hdiag_int : ∫ s, f_diag s ∂(intervalMeasure T) ≤ gridStep N T * (M_K * R) := by
        let v : Fin N → ℝ := fun l ↦ if l = k then M_K * R else 0
        have hle_v : f_diag ≤ᵐ[intervalMeasure T] fun s ↦ v (gridIdx N hN T s) :=
          Eventually.of_forall fun s ↦ by
            dsimp [f_diag, v]
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 h1.2)
            · exact mul_nonneg hMK (le_trans (hY_bdd k j).1 (hY_bdd k j).2)
            · exact le_rfl
        calc ∫ s, f_diag s ∂(intervalMeasure T)
            ≤ ∫ s, v (gridIdx N hN T s) ∂(intervalMeasure T) :=
              integral_mono_ae hf_diag_int (integrable_stepFun hN T v) hle_v
          _ = gridStep N T * ∑ l : Fin N, v l := integral_stepFun hN hT v
          _ = gridStep N T * (M_K * R) := by
              congr 1; simp [v]
      have hmono := integral_mono_ae (hf1_int.sub (hKyt j)) (hf_diag_int.add hf_err_int) hpw
      change (∫ s, f1 s - f2 s ∂(intervalMeasure T)) ≤
        ∫ s, f_diag s + f_err s ∂(intervalMeasure T) at hmono
      rw [integral_sub hf1_int (hKyt j), integral_add hf_diag_int hf_err_int] at hmono
      have herr_eq : ∫ s, f_err s ∂(intervalMeasure T) = R * ∫ s, (if s ≤ t then
          gridSup2 (fun s' t' ↦ K s' t' i j) N T k (gridIdx N hN T s) - K t s i j else 0)
          ∂(intervalMeasure T) := by
        dsimp [f_err]
        exact integral_const_mul R _
      dsimp only [f1, f2] at hmono
      linarith
    have hsum_gaps := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun j _ ↦ hgap_j j
    rw [Finset.sum_sub_distrib, ← hstep_eq, ← hsplit_st, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hsum_gaps
    linarith
  have hmul_eq : ((discreteLPMat T B K)ᵀ *ᵥ Y) (k, i) =
      (∑ j : Fin n, cellInf (fun s ↦ B s i j) N T k * Y (k, j)) -
      gridStep N T * ∑ l ∈ Finset.univ.filter (· ≤ k),
        ∑ j : Fin n, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, discreteLPMat_apply,
      Fintype.sum_prod_type]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Finset.erase_eq]
    have hfilt_le : Finset.univ.filter (· ≤ k) = insert k (Finset.univ.filter (· < k)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hk_not : k ∉ Finset.univ.filter (· < k) := by simp
    rw [hfilt_le, Finset.sum_insert hk_not]
    have hdiag_eq : (∑ j : Fin n,
        (if k = k then cellInf (fun s ↦ B s i j) N T k -
            gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T k k
          else if k < k then -(gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T k k) else 0) *
          Y (k, j)) =
        (∑ j : Fin n, cellInf (fun s ↦ B s i j) N T k * Y (k, j)) -
          gridStep N T * ∑ j : Fin n, gridSup2 (fun s' t' ↦ K s' t' i j) N T k k * Y (k, j) := by
      simp only [↓reduceIte, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hoff_eq : (∑ l ∈ Finset.univ \ {k}, ∑ j : Fin n,
        (if l = k then cellInf (fun s ↦ B s i j) N T l -
            gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T l l
          else if l < k then -(gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T k l)
          else 0) * Y (l, j)) =
        -(gridStep N T * ∑ l ∈ Finset.univ.filter (· < k),
          ∑ j : Fin n, gridSup2 (fun s' t' ↦ K s' t' i j) N T k l * Y (l, j)) := by
      have hfilt : (Finset.univ \ {k} : Finset (Fin N)) =
          Finset.univ.filter (· < k) ∪ Finset.univ.filter (k < ·) := by
        ext l
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and,
          Finset.mem_union, Finset.mem_filter]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (Finset.univ.filter (· < k)) (Finset.univ.filter (k < ·)) :=
        Finset.disjoint_filter.mpr fun l _ h1 h2 ↦ h1.not_gt h2
      rw [hfilt, Finset.sum_union hdisj]
      have h2_zero : (∑ l ∈ Finset.univ.filter (k < ·), ∑ j : Fin n,
          (if l = k then cellInf (fun s ↦ B s i j) N T l -
              gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T l l
            else if l < k then -(gridStep N T * gridSup2 (fun s' t' ↦ K s' t' i j) N T k l)
            else 0) * Y (l, j)) = 0 := by
        refine Finset.sum_eq_zero fun l hl ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        have hkl : k < l := (Finset.mem_filter.mp hl).2
        simp [hkl.ne', hkl.not_gt]
      rw [h2_zero, add_zero, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l < k := (Finset.mem_filter.mp hl).2
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hlk.ne, ↓reduceIte, hlk]
      ring
    rw [hdiag_eq, hoff_eq]
    ring
  have hY_ki := hY.le (k, i)
  dsimp only at hY_ki
  linarith

private lemma discretization_dual_error_bound {m n N : ℕ} (hN : 0 < N) {T R M_B M_K M_c : ℝ}
    (hT : 0 < T) (hR : 0 ≤ R) (hMK : 0 ≤ M_K)
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    {cFn : ℝ → Fin m → ℝ}
    (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure T))
    (hc_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    {Y : Fin N × Fin n → ℝ}
    (hY : LinearProgramming.IsIneqDualFeasible (discreteLPMat T B K)
      (fun q : Fin N × Fin m ↦ cellSup (fun t ↦ cFn t q.2) N T q.1) Y)
    (hY_bdd : ∀ k j, 0 ≤ Y (k, j) ∧ Y (k, j) ≤ R)
    {εB : ℝ} (hεB : 0 ≤ εB)
    (hB_mod : ∀ (k : Fin N) (t : ℝ), t ∈ Set.Icc (gridLo N T k) (gridHi N T k) →
      ∀ i j, B t i j - cellInf (fun s ↦ B s i j) N T k ≤ εB) :
    let yN : LInfVec n T := continuousOfGridVec hN T fun k j ↦ Y (k, j)
    let cVec : LInfVec m T :=
      lpVecOfBound (fun i t ↦ cFn t i) hc_meas ⟨M_c, fun t ht i ↦ hc_bdd t ht i⟩
    ∀ u ∈ nonnegLInfCone m T, ∀ M_u : ℝ, 0 ≤ M_u →
      (∀ i, ∀ᵐ t ∂(intervalMeasure T), |(u i : ℝ → ℝ) t| ≤ M_u) →
      continuousBilin m T
        (continuousLPDualOp B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN - cVec) u ≤
        M_u * (∑ i : Fin m, (T * (R * (n : ℝ) * εB + gridStep N T * ((n : ℝ) * M_K * R)) +
          R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
            gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t) (gridIdx N hN T s) - K t s i j
            else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) +
          ∫ t, (cellSup (fun s ↦ cFn s i) N T (gridIdx N hN T t) - cFn t i)
            ∂(intervalMeasure T))) := by
  intro yN cVec u hu M_u hMu hu_bdd
  rw [continuousBilin_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpw := dual_step_error_pointwise hN hT hMK hB_meas hB_bdd hK_meas hK_bdd hc_meas hc_bdd
    hY hY_bdd hB_mod i
  let f1 : ℝ → ℝ := fun _ ↦ R * (n : ℝ) * εB + gridStep N T * ((n : ℝ) * M_K * R)
  let fK : ℝ → ℝ := fun t ↦ R * ∑ j : Fin n, ∫ s, (if s ≤ t then
    gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t) (gridIdx N hN T s) - K t s i j
    else 0) ∂(intervalMeasure T)
  let fc : ℝ → ℝ := fun t ↦ cellSup (fun s ↦ cFn s i) N T (gridIdx N hN T t) - cFn t i
  have hf1_int : Integrable f1 (intervalMeasure T) := integrable_const _
  have hfK_inner_int : ∀ j : Fin n, Integrable (fun t ↦ ∫ s, (if s ≤ t then
      gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t) (gridIdx N hN T s) - K t s i j
      else 0) ∂(intervalMeasure T)) (intervalMeasure T) := fun j ↦
    (integrable_gridDiff2 hN hT hMK (hK_meas i j)
      (fun s hs t ht ↦ hK_bdd s hs t ht i j)).integral_prod_left
  have hfK_int : Integrable fK (intervalMeasure T) :=
    (integrable_finset_sum_fun Finset.univ _ (intervalMeasure T)
      fun j _ ↦ hfK_inner_int j).const_mul R
  have hfc_int : Integrable fc (intervalMeasure T) :=
    (integrable_stepFun hN T fun k ↦ cellSup (fun s ↦ cFn s i) N T k).sub
      (Integrable.of_bound (hc_meas i) M_c (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]; exact hc_bdd t ht i))
  have hRHS_int : Integrable (fun t ↦ M_u * (f1 t + fK t + fc t)) (intervalMeasure T) :=
    ((hf1_int.add hfK_int).add hfc_int).const_mul M_u
  have hLHS_int : Integrable (fun t ↦
      ((continuousLPDualOp B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN - cVec) i : ℝ → ℝ) t *
        (u i : ℝ → ℝ) t) (intervalMeasure T) :=
    lpTop_mul_integrable _ _
  have hae_le : (fun t ↦
      ((continuousLPDualOp B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN - cVec) i : ℝ → ℝ) t *
        (u i : ℝ → ℝ) t) ≤ᵐ[intervalMeasure T] fun t ↦ M_u * (f1 t + fK t + fc t) := by
    filter_upwards [hpw, hu i, hu_bdd i, ae_restrict_mem measurableSet_Icc] with t hpt hut1 hut2 ht
    simp only [Pi.zero_apply] at hut1
    have hu_le : (u i : ℝ → ℝ) t ≤ M_u := (le_abs_self _).trans hut2
    have hK_nn : 0 ≤ ∑ j : Fin n, ∫ s, (if s ≤ t then
        gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t) (gridIdx N hN T s) - K t s i j
        else 0) ∂(intervalMeasure T) := by
      refine Finset.sum_nonneg fun j _ ↦ integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [Pi.zero_apply]
      split_ifs
      · exact sub_nonneg.mpr (le_gridSup2_of_mem hN hT.le
          (fun s' hs' t' ht' ↦ hK_bdd s' hs' t' ht' i j) (gridIdx N hN T t) (gridIdx N hN T s)
          (mem_gridIcc_of_mem_Icc hN hT ht) (mem_gridIcc_of_mem_Icc hN hT hs))
      · exact le_rfl
    have hc_nn : 0 ≤ fc t :=
      sub_nonneg.mpr (le_cellSup_of_mem hN hT.le (fun s hs ↦ hc_bdd s hs i) _
        (mem_gridIcc_of_mem_Icc hN hT ht))
    have hconst_nn : 0 ≤ f1 t := by
      dsimp [f1]
      have hh := (gridStep_pos hN hT).le
      positivity
    have hterm_nn : 0 ≤ f1 t + fK t + fc t := by
      dsimp [fK]
      nlinarith
    calc ((continuousLPDualOp B K hB_meas ⟨M_B, hB_bdd⟩ hK_meas ⟨M_K, hK_bdd⟩ yN - cVec) i :
          ℝ → ℝ) t * (u i : ℝ → ℝ) t
        ≤ (f1 t + fK t + fc t) * (u i : ℝ → ℝ) t := mul_le_mul_of_nonneg_right hpt hut1
      _ ≤ (f1 t + fK t + fc t) * M_u := mul_le_mul_of_nonneg_left hu_le hterm_nn
      _ = M_u * (f1 t + fK t + fc t) := mul_comm _ _
  have hmono := integral_mono_ae hLHS_int hRHS_int hae_le
  rw [integral_const_mul] at hmono
  refine hmono.trans_eq (congrArg (M_u * ·) ?_)
  have h12 : (∫ t, f1 t + fK t + fc t ∂(intervalMeasure T)) =
      (∫ t, f1 t ∂(intervalMeasure T)) + (∫ t, fK t ∂(intervalMeasure T)) +
        ∫ t, fc t ∂(intervalMeasure T) := by
    have ha : (∫ t, (f1 t + fK t) + fc t ∂(intervalMeasure T)) =
        (∫ t, f1 t + fK t ∂(intervalMeasure T)) + ∫ t, fc t ∂(intervalMeasure T) :=
      integral_add (hf1_int.add hfK_int) hfc_int
    have hb : (∫ t, f1 t + fK t ∂(intervalMeasure T)) =
        (∫ t, f1 t ∂(intervalMeasure T)) + ∫ t, fK t ∂(intervalMeasure T) :=
      integral_add hf1_int hfK_int
    exact ha.trans (by rw [hb])
  have hf1_val : (∫ t, f1 t ∂(intervalMeasure T)) =
      T * (R * (n : ℝ) * εB + gridStep N T * ((n : ℝ) * M_K * R)) := by
    dsimp [f1]
    rw [integral_const, smul_eq_mul, Measure.real_def, intervalMeasure_def,
      Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le]
  have hfK_val : (∫ t, fK t ∂(intervalMeasure T)) =
      R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
        gridSup2 (fun s' t' ↦ K s' t' i j) N T (gridIdx N hN T t) (gridIdx N hN T s) - K t s i j
        else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) := by
    dsimp [fK]
    rw [integral_const_mul, integral_finset_sum_fun Finset.univ _ (intervalMeasure T)
      fun j _ ↦ hfK_inner_int j]
  rw [h12, hf1_val, hfK_val]

private lemma discretization_b_error_bound {n N : ℕ} (hN : 0 < N) {T R M_b : ℝ}
    (hT : 0 < T) {bFn : ℝ → Fin n → ℝ}
    (hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure T))
    (hb_bdd : ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b)
    {Y : Fin N × Fin n → ℝ} (hY_bdd : ∀ k j, 0 ≤ Y (k, j) ∧ Y (k, j) ≤ R) :
    let yN : LInfVec n T := continuousOfGridVec hN T fun k j ↦ Y (k, j)
    let bVec : LInfVec n T :=
      lpVecOfBound (fun j t ↦ bFn t j) hb_meas ⟨M_b, fun t ht j ↦ hb_bdd t ht j⟩
    gridStep N T * ((fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1) ⬝ᵥ Y) -
      continuousBilin n T yN bVec ≤
      R * ∑ j : Fin n, ∫ t,
        (cellSup (fun s ↦ bFn s j) N T (gridIdx N hN T t) - bFn t j) ∂(intervalMeasure T) := by
  intro yN bVec
  have hstep_sum : gridStep N T *
      ((fun p : Fin N × Fin n ↦ cellSup (fun t ↦ bFn t p.2) N T p.1) ⬝ᵥ Y) =
      ∑ j : Fin n, ∫ t,
        cellSup (fun s ↦ bFn s j) N T (gridIdx N hN T t) * Y (gridIdx N hN T t, j)
        ∂(intervalMeasure T) := by
    have hj : ∀ j : Fin n, (∫ t,
        cellSup (fun s ↦ bFn s j) N T (gridIdx N hN T t) * Y (gridIdx N hN T t, j)
        ∂(intervalMeasure T)) =
        gridStep N T * ∑ k : Fin N, cellSup (fun s ↦ bFn s j) N T k * Y (k, j) := fun j ↦
      integral_stepFun hN hT (fun k ↦ cellSup (fun s ↦ bFn s j) N T k * Y (k, j))
    simp_rw [hj]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    simp [dotProduct, Fintype.sum_prod_type]
  rw [hstep_sum, continuousBilin_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hf1 : Integrable (fun t ↦
      cellSup (fun s ↦ bFn s j) N T (gridIdx N hN T t) * Y (gridIdx N hN T t, j))
      (intervalMeasure T) :=
    integrable_stepFun hN T (fun k ↦ cellSup (fun s ↦ bFn s j) N T k * Y (k, j))
  have hf2 : Integrable (fun t ↦ (yN j : ℝ → ℝ) t * (bVec j : ℝ → ℝ) t) (intervalMeasure T) :=
    lpTop_mul_integrable (yN j) (bVec j)
  have hdiff_int : Integrable (fun t ↦
      cellSup (fun s ↦ bFn s j) N T (gridIdx N hN T t) - bFn t j) (intervalMeasure T) :=
    (integrable_stepFun hN T fun k ↦ cellSup (fun s ↦ bFn s j) N T k).sub
      (Integrable.of_bound (hb_meas j) M_b (by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        rw [Real.norm_eq_abs]; exact hb_bdd t ht j))
  rw [← integral_sub hf1 hf2, ← integral_const_mul]
  refine integral_mono_ae (hf1.sub hf2) (hdiff_int.const_mul R) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    continuousOfGridVec_ae hN T (fun k j' ↦ Y (k, j')) j,
    lpVecOfBound_ae (fun j' t ↦ bFn t j') hb_meas ⟨M_b, fun t ht j' ↦ hb_bdd t ht j'⟩ j] with
      t ht hyt hbt
  rw [hyt, hbt]
  set k := gridIdx N hN T t
  have htk : t ∈ Set.Icc (gridLo N T k) (gridHi N T k) := mem_gridIcc_of_mem_Icc hN hT ht
  have hsup_nn : 0 ≤ cellSup (fun s ↦ bFn s j) N T k - bFn t j :=
    sub_nonneg.mpr (le_cellSup_of_mem hN hT.le (fun s hs ↦ hb_bdd s hs j) k htk)
  have hY_nn : 0 ≤ Y (k, j) := (hY_bdd k j).1
  have hY_le : Y (k, j) ≤ R := (hY_bdd k j).2
  nlinarith

private lemma le_of_mapClusterPt_real {u : ℕ → ℝ} {c a : ℝ}
    (hcl : MapClusterPt c atTop u)
    (hlim : ∀ ε > 0, ∀ᶠ N in atTop, u N ≤ a + ε) : c ≤ a := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (c - a) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hfreq := (mapClusterPt_iff_frequently.mp hcl) (Set.Ioi (a + ε))
    (isOpen_Ioi.mem_nhds (show a + ε < c by dsimp [ε]; linarith))
  have hev := hlim ε hε
  obtain ⟨N, hN1, hN2⟩ := (hfreq.and_eventually hev).exists
  simp only [Set.mem_Ioi] at hN1
  linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ s, f i k) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s')
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    rw [add_zero] at hadd
    exact hadd.congr fun k ↦ (Finset.sum_insert ha).symm

private lemma continuousLP_strong_duality_pos_horizon {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {T : ℝ} (hT : 0 < T)
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T))
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (hK_cont : ∀ i j, ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      ContinuousWithinAt (fun q : ℝ × ℝ ↦ K q.1 q.2 i j) (Set.Icc 0 T ×ˢ Set.Icc 0 T) p)
    (bFn : ℝ → Fin n → ℝ)
    (hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure T))
    (hb_bdd : ∃ M_b : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b)
    (hb_cont : ∀ j, ∀ᵐ t ∂(intervalMeasure T),
      ContinuousWithinAt (fun s ↦ bFn s j) (Set.Icc 0 T) t)
    (cFn : ℝ → Fin m → ℝ)
    (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure T))
    (hc_bdd : ∃ M_c : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    (hc_cont : ∀ i, ∀ᵐ t ∂(intervalMeasure T),
      ContinuousWithinAt (fun s ↦ cFn s i) (Set.Icc 0 T) t)
    (h51 : ∀ t ∈ Set.Icc 0 T, ∀ z : Fin n → ℝ,
      (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0)
    (hB_nn : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_nn : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hc_nn : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ cFn t i) :
    let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_meas hb_bdd
    let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_meas hc_bdd
    primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
  intro bVec cVec
  let A := continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd
  let A_adj := continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd
  have hwd : dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A_adj bVec cVec ≤
      primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A bVec cVec :=
    weak_duality (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin_isSymm m T) (continuousBilin_isSymm n T)
      (continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec
  refine le_antisymm ?_ hwd
  obtain ⟨_, δ, hδ, hcol⟩ := exists_colSum_pos_bound_of_five_one hT hn hB_cont h51 hB_nn
  obtain ⟨R, N₀, hR, hN₀, hseq⟩ := exists_discrete_dual_seq hm hn hT hB_cont hB_meas hB_bdd
    hK_meas hK_bdd bFn hb_meas hb_bdd cFn hc_meas hc_bdd hK_nn hc_nn hδ hcol
  let M_B : ℝ := max hB_bdd.choose 0
  let M_K : ℝ := max hK_bdd.choose 0
  let M_b : ℝ := max hb_bdd.choose 0
  let M_c : ℝ := max hc_bdd.choose 0
  have hMK : 0 ≤ M_K := le_max_right _ _
  have hB_le : ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B :=
    fun t ht i j ↦ (hB_bdd.choose_spec t ht i j).trans (le_max_left _ _)
  have hK_le : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K :=
    fun s hs t ht i j ↦ (hK_bdd.choose_spec s hs t ht i j).trans (le_max_left _ _)
  have hb_le : ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b :=
    fun t ht j ↦ (hb_bdd.choose_spec t ht j).trans (le_max_left _ _)
  have hc_le : ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c :=
    fun t ht i ↦ (hc_bdd.choose_spec t ht i).trans (le_max_left _ _)
  have hseq_idx : ∀ k : ℕ, N₀ ≤ k + N₀ + 1 := fun k ↦ by omega
  choose hNk Xk Yk hXk_opt hYk_opt hval_k hYk_bdd hxk_feas hxk_cost using
    fun k : ℕ ↦ hseq (k + N₀ + 1) (hseq_idx k)
  let H := PiLp 2 (fun _ : Fin n ↦ MeasureTheory.Lp ℝ 2 (intervalMeasure T))
  let yInfSeq : ℕ → LInfVec n T := fun k ↦
    continuousOfGridVec (hNk k) T (fun l j ↦ Yk k (l, j))
  let yL2Seq : ℕ → H := fun k ↦ lInfToL2Vec (yInfSeq k)
  have hyL2_mem : ∀ k : ℕ, yL2Seq k ∈ boxL2Set n T R := fun k j ↦ by
    filter_upwards [lInfToL2Fun_ae (yInfSeq k j),
      continuousOfGridVec_ae (hNk k) T (fun l j' ↦ Yk k (l, j')) j] with t ht1 ht2
    change 0 ≤ ((lInfToL2Fun (yInfSeq k j) : MeasureTheory.Lp ℝ 2 (intervalMeasure T)) : ℝ → ℝ) t ∧
      ((lInfToL2Fun (yInfSeq k j) : MeasureTheory.Lp ℝ 2 (intervalMeasure T)) : ℝ → ℝ) t ≤ R
    rw [ht1, ht2]
    exact hYk_bdd k (gridIdx (k + N₀ + 1) (hNk k) T t) j
  have hcpct := isCompact_toWeakSpace_boxL2Set n hT.le hR
  obtain ⟨w_star, hw_mem, hcl_w⟩ := hcpct.exists_clusterPt (f := map
    (fun k : ℕ ↦ toWeakSpace ℝ H (yL2Seq k)) atTop)
    (Filter.tendsto_principal.mpr (Eventually.of_forall fun k ↦ ⟨yL2Seq k, hyL2_mem k, rfl⟩))
  obtain ⟨y_star_L2, hy_star_box, rfl⟩ := hw_mem
  obtain ⟨y_star, hy_star_cone, hy_star_L2_eq, _⟩ := boxL2Set_to_lInfVec hR hy_star_box
  have hcl_w_map : MapClusterPt (toWeakSpace ℝ H y_star_L2) atTop
      (fun k : ℕ ↦ toWeakSpace ℝ H (yL2Seq k)) := hcl_w
  have hweak_pair : ∀ v : LInfVec n T,
      MapClusterPt (continuousBilin n T y_star v) atTop
        (fun k ↦ continuousBilin n T (yInfSeq k) v) := fun v ↦ by
    let φ : WeakSpace ℝ H → ℝ := fun w ↦
      (topDualPairing ℝ H).flip w (InnerProductSpace.toDual ℝ H (lInfToL2Vec v))
    have hφ_cont : Continuous φ :=
      WeakBilin.eval_continuous (topDualPairing ℝ H).flip
        (InnerProductSpace.toDual ℝ H (lInfToL2Vec v))
    have hφ_eq : ∀ y : LInfVec n T,
        φ (toWeakSpace ℝ H (lInfToL2Vec y)) = continuousBilin n T y v := fun y ↦ by
      change (InnerProductSpace.toDual ℝ H (lInfToL2Vec v)) (lInfToL2Vec y) = _
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
        inner_lInfToL2Vec_eq_continuousBilin]
    have hcl_φ : MapClusterPt (φ (toWeakSpace ℝ H y_star_L2)) atTop
        (fun k ↦ φ (toWeakSpace ℝ H (yL2Seq k))) :=
      hcl_w_map.continuousAt_comp hφ_cont.continuousAt
    rw [← hy_star_L2_eq, hφ_eq y_star] at hcl_φ
    simpa only [yL2Seq, hφ_eq] using hcl_φ
  have h_iccc : ∀ᵐ t ∂(intervalMeasure T), t ∈ Set.Icc 0 T := by
    rw [intervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
  have hprod_iccc : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc 0 T := by
    rw [intervalMeasure_def]
    exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have hK_err_lim : ∀ i j, Tendsto (fun k : ℕ ↦
      ∫ t, (∫ s, (if s ≤ t then
        gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
          (gridIdx (k + N₀ + 1) (hNk k) T t) (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
        else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T)) atTop (𝓝 0) := fun i j ↦ by
    have hfull := (tendsto_integral_gridSup2_sub hT (hK_meas i j)
      (fun s hs t ht ↦ hK_le s hs t ht i j) (hK_cont i j)).comp
      (tendsto_add_atTop_nat N₀)
    refine squeeze_zero (fun k ↦ integral_nonneg_of_ae ?_) (fun k ↦ ?_) hfull
    · filter_upwards [h_iccc] with t ht
      refine integral_nonneg_of_ae ?_
      filter_upwards [h_iccc] with s hs
      simp only [Pi.zero_apply]
      split_ifs
      · exact sub_nonneg.mpr (le_gridSup2_of_mem (hNk k) hT.le
          (fun s' hs' t' ht' ↦ hK_le s' hs' t' ht' i j) _ _
          (mem_gridIcc_of_mem_Icc (hNk k) hT ht) (mem_gridIcc_of_mem_Icc (hNk k) hT hs))
      · exact le_rfl
    · dsimp only [Function.comp_def]
      have hprod_full : Integrable (fun p : ℝ × ℝ ↦
          gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
            (gridIdx (k + N₀ + 1) (hNk k) T p.1)
            (gridIdx (k + N₀ + 1) (hNk k) T p.2) - K p.1 p.2 i j)
          ((intervalMeasure T).prod (intervalMeasure T)) := by
        have hm1 : Measurable (fun p : ℝ × ℝ ↦ gridIdx (k + N₀ + 1) (hNk k) T p.1) :=
          (measurable_gridIdx _ (hNk k) T).comp measurable_fst
        have hm2 : Measurable (fun p : ℝ × ℝ ↦ gridIdx (k + N₀ + 1) (hNk k) T p.2) :=
          (measurable_gridIdx _ (hNk k) T).comp measurable_snd
        have hsum_eq : (fun p : ℝ × ℝ ↦
            gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
              (gridIdx (k + N₀ + 1) (hNk k) T p.1)
              (gridIdx (k + N₀ + 1) (hNk k) T p.2)) =
            fun p : ℝ × ℝ ↦ ∑ l1 : Fin (k + N₀ + 1), ∑ l2 : Fin (k + N₀ + 1),
              if gridIdx (k + N₀ + 1) (hNk k) T p.1 = l1 ∧
                  gridIdx (k + N₀ + 1) (hNk k) T p.2 = l2 then
                gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T l1 l2 else 0 := by
          ext p; symm
          rw [Finset.sum_eq_single (gridIdx (k + N₀ + 1) (hNk k) T p.1)]
          · rw [Finset.sum_eq_single (gridIdx (k + N₀ + 1) (hNk k) T p.2)]
            · simp
            · intro l2 _ hl2; simp [hl2.symm]
            · intro h; exact False.elim (h (Finset.mem_univ _))
          · intro l1 _ hl1; refine Finset.sum_eq_zero fun l2 _ ↦ ?_; simp [hl1.symm]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        have hm_p : Measurable (fun p : ℝ × ℝ ↦
            gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
              (gridIdx (k + N₀ + 1) (hNk k) T p.1)
              (gridIdx (k + N₀ + 1) (hNk k) T p.2)) := by
          rw [hsum_eq]
          refine Finset.measurable_sum _ fun l1 _ ↦ Finset.measurable_sum _ fun l2 _ ↦ ?_
          exact Measurable.ite (((measurableSet_singleton l1).preimage hm1).inter
            ((measurableSet_singleton l2).preimage hm2)) measurable_const measurable_const
        refine Integrable.of_bound (hm_p.aestronglyMeasurable.sub (hK_meas i j)) (2 * M_K) ?_
        filter_upwards [hprod_iccc] with p hp
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (add_le_add
          (abs_gridSup2_le (hNk k) hT.le (fun s' hs' t' ht' ↦ hK_le s' hs' t' ht' i j) _ _)
          (hK_le p.1 hp.1 p.2 hp.2 i j)) |>.trans_eq (two_mul M_K).symm
      have hint1 := (integrable_gridDiff2 (hNk k) hT hMK (hK_meas i j)
        (fun s hs t ht ↦ hK_le s hs t ht i j)).integral_prod_left
      have hint2 := hprod_full.integral_prod_left
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [h_iccc,
        (integrable_gridDiff2 (hNk k) hT hMK (hK_meas i j)
          (fun s hs t ht ↦ hK_le s hs t ht i j)).prod_right_ae,
        hprod_full.prod_right_ae] with t ht hs1 hs2
      refine integral_mono_ae hs1 hs2 ?_
      filter_upwards [h_iccc] with s hs
      split_ifs
      · exact le_rfl
      · exact sub_nonneg.mpr (le_gridSup2_of_mem (hNk k) hT.le
          (fun s' hs' t' ht' ↦ hK_le s' hs' t' ht' i j) _ _
          (mem_gridIcc_of_mem_Icc (hNk k) hT ht) (mem_gridIcc_of_mem_Icc (hNk k) hT hs))
  have hc_err_lim : ∀ i, Tendsto (fun k : ℕ ↦
      ∫ t, (cellSup (fun s ↦ cFn s i) (k + N₀ + 1) T
        (gridIdx (k + N₀ + 1) (hNk k) T t) - cFn t i) ∂(intervalMeasure T)) atTop (𝓝 0) :=
    fun i ↦ (tendsto_integral_cellSup_sub hT (hc_meas i) (fun t ht ↦ hc_le t ht i)
      (hc_cont i)).comp (tendsto_add_atTop_nat N₀)
  have hb_err_lim : ∀ j, Tendsto (fun k : ℕ ↦
      ∫ t, (cellSup (fun s ↦ bFn s j) (k + N₀ + 1) T
        (gridIdx (k + N₀ + 1) (hNk k) T t) - bFn t j) ∂(intervalMeasure T)) atTop (𝓝 0) :=
    fun j ↦ (tendsto_integral_cellSup_sub hT (hb_meas j) (fun t ht ↦ hb_le t ht j)
      (hb_cont j)).comp (tendsto_add_atTop_nat N₀)
  have hstep_lim : Tendsto (fun k : ℕ ↦ gridStep (k + N₀ + 1) T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ T * (1 / (((k + N₀ : ℕ) : ℝ) + 1))) atTop (𝓝 (T * 0)) :=
      tendsto_const_nhds.mul
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N₀))
    rw [mul_zero] at h1
    refine h1.congr fun k ↦ ?_
    rw [gridStep_def]
    push_cast
    ring
  have hy_star_feas : y_star ∈ dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) A_adj cVec := by
    refine ⟨hy_star_cone, fun u hu ↦ ?_⟩
    have hsub_le : continuousBilin m T (A_adj y_star - cVec) u ≤ 0 := by
      choose Cu hCu_nn hCu using fun i ↦ lpTop_ae_bound (u i)
      let M_u : ℝ := (∑ i : Fin m, Cu i) + 1
      have hMu_pos : 0 < M_u := by
        have hsum_nn : 0 ≤ ∑ i : Fin m, Cu i := Finset.sum_nonneg fun i _ ↦ hCu_nn i
        dsimp [M_u]; linarith
      have hu_bdd : ∀ i, ∀ᵐ t ∂(intervalMeasure T), |(u i : ℝ → ℝ) t| ≤ M_u := fun i ↦ by
        filter_upwards [hCu i] with t ht
        have hle_sum : Cu i ≤ ∑ i' : Fin m, Cu i' :=
          Finset.single_le_sum (fun i' _ ↦ hCu_nn i') (Finset.mem_univ i)
        dsimp [M_u]; linarith
      have hcl_u : MapClusterPt (continuousBilin m T (A_adj y_star - cVec) u) atTop
          (fun k ↦ continuousBilin m T (A_adj (yInfSeq k) - cVec) u) := by
        have heq : ∀ y : LInfVec n T, continuousBilin m T (A_adj y - cVec) u =
            continuousBilin n T y (A u) - continuousBilin m T cVec u := fun y ↦ by
          rw [LinearMap.BilinForm.sub_left, (continuousBilin_isSymm m T).eq (A_adj y) u,
            ← continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd u y,
            (continuousBilin_isSymm n T).eq (A u) y]
        simp_rw [heq]
        exact (hweak_pair (A u)).continuousAt_comp (continuous_id.sub continuous_const).continuousAt
      refine le_of_mapClusterPt_real hcl_u fun ε hε ↦ ?_
      rw [zero_add]
      set εB : ℝ := ε / (2 * M_u * (m : ℝ) * T * (R * (n : ℝ) + 1))
      have hεB_pos : 0 < εB := by positivity
      obtain ⟨N_mod, _, hmod_B⟩ := exists_grid_modulus_of_continuousOn hm hn hT hB_cont hεB_pos
      have hlim_zero : Tendsto (fun k : ℕ ↦
          M_u * ∑ i : Fin m, (T * (gridStep (k + N₀ + 1) T * ((n : ℝ) * M_K * R)) +
            R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
              gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
                (gridIdx (k + N₀ + 1) (hNk k) T t)
                (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
              else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) +
            ∫ t, (cellSup (fun s ↦ cFn s i) (k + N₀ + 1) T
              (gridIdx (k + N₀ + 1) (hNk k) T t) - cFn t i) ∂(intervalMeasure T)))
          atTop (𝓝 0) := by
        have hsum0 : Tendsto (fun k : ℕ ↦
            ∑ i : Fin m, (T * (gridStep (k + N₀ + 1) T * ((n : ℝ) * M_K * R)) +
              R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
                gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
                  (gridIdx (k + N₀ + 1) (hNk k) T t)
                  (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
                else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) +
              ∫ t, (cellSup (fun s ↦ cFn s i) (k + N₀ + 1) T
                (gridIdx (k + N₀ + 1) (hNk k) T t) - cFn t i) ∂(intervalMeasure T)))
            atTop (𝓝 0) := by
          refine tendsto_finset_sum_zero (Finset.univ : Finset (Fin m)) fun i _ ↦ ?_
          have h1 : Tendsto (fun k : ℕ ↦
              T * (gridStep (k + N₀ + 1) T * ((n : ℝ) * M_K * R))) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul (hstep_lim.mul tendsto_const_nhds)
          have h2 : Tendsto (fun k : ℕ ↦ R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
              gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
                (gridIdx (k + N₀ + 1) (hNk k) T t)
                (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
              else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T)) atTop (𝓝 0) := by
            simpa using tendsto_const_nhds.mul
              (tendsto_finset_sum_zero Finset.univ fun j _ ↦ hK_err_lim i j)
          simpa using (h1.add h2).add (hc_err_lim i)
        simpa using tendsto_const_nhds.mul hsum0
      have hev_tail : ∀ᶠ k : ℕ in atTop,
          M_u * ∑ i : Fin m, (T * (gridStep (k + N₀ + 1) T * ((n : ℝ) * M_K * R)) +
            R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
              gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
                (gridIdx (k + N₀ + 1) (hNk k) T t)
                (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
              else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) +
            ∫ t, (cellSup (fun s ↦ cFn s i) (k + N₀ + 1) T
              (gridIdx (k + N₀ + 1) (hNk k) T t) - cFn t i) ∂(intervalMeasure T)) < ε / 2 :=
        hlim_zero.eventually (gt_mem_nhds (half_pos hε))
      have hev_N : ∀ᶠ k : ℕ in atTop, N_mod ≤ k + N₀ + 1 :=
        Filter.eventually_atTop.mpr ⟨N_mod, fun k hk ↦ by omega⟩
      filter_upwards [hev_N, hev_tail] with k hk_mod hk_tail
      have herr := discretization_dual_error_bound (hNk k) hT hR hMK hB_meas hB_le hK_meas hK_le
        hc_meas hc_le (hYk_opt k).1 (hYk_bdd k) hεB_pos.le (hmod_B (k + N₀ + 1) hk_mod) u hu
        M_u hMu_pos.le hu_bdd
      have hAe_eq : continuousLPDualOp B K hB_meas ⟨M_B, hB_le⟩ hK_meas ⟨M_K, hK_le⟩ (yInfSeq k) =
          A_adj (yInfSeq k) := by
        funext i; refine Lp.ext ?_
        exact Filter.EventuallyEq.trans
          (continuousLPDualOp_ae B K hB_meas ⟨M_B, hB_le⟩ hK_meas ⟨M_K, hK_le⟩ (yInfSeq k) i)
          (Filter.EventuallyEq.symm
            (continuousLPDualOp_ae B K hB_meas hB_bdd hK_meas hK_bdd (yInfSeq k) i))
      have hc_eq : lpVecOfBound (fun i t ↦ cFn t i) hc_meas ⟨M_c, fun t ht i ↦ hc_le t ht i⟩ =
          cVec := by
        funext i; refine Lp.ext ?_
        exact Filter.EventuallyEq.trans
          (lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas ⟨M_c, fun t ht i ↦ hc_le t ht i⟩ i)
          (Filter.EventuallyEq.symm (lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas hc_bdd i))
      rw [hAe_eq, hc_eq] at herr
      set g_tail : Fin m → ℝ := fun i ↦
        T * (gridStep (k + N₀ + 1) T * ((n : ℝ) * M_K * R)) +
          R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
            gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
              (gridIdx (k + N₀ + 1) (hNk k) T t)
              (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
            else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) +
          ∫ t, (cellSup (fun s ↦ cFn s i) (k + N₀ + 1) T
            (gridIdx (k + N₀ + 1) (hNk k) T t) - cFn t i) ∂(intervalMeasure T)
      have hsplit_sum : M_u * ∑ i : Fin m,
          (T * (R * (n : ℝ) * εB + gridStep (k + N₀ + 1) T * ((n : ℝ) * M_K * R)) +
            R * ∑ j : Fin n, ∫ t, (∫ s, (if s ≤ t then
              gridSup2 (fun s' t' ↦ K s' t' i j) (k + N₀ + 1) T
                (gridIdx (k + N₀ + 1) (hNk k) T t)
                (gridIdx (k + N₀ + 1) (hNk k) T s) - K t s i j
              else 0) ∂(intervalMeasure T)) ∂(intervalMeasure T) +
            ∫ t, (cellSup (fun s ↦ cFn s i) (k + N₀ + 1) T
              (gridIdx (k + N₀ + 1) (hNk k) T t) - cFn t i) ∂(intervalMeasure T)) =
          M_u * ((m : ℝ) * (T * (R * (n : ℝ) * εB))) + M_u * ∑ i : Fin m, g_tail i := by
        rw [← mul_add]
        congr 1
        have hconst_sum : (∑ _i : Fin m, T * (R * (n : ℝ) * εB)) =
            (m : ℝ) * (T * (R * (n : ℝ) * εB)) := by simp
        rw [← hconst_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [g_tail]; ring
      have hε1 : M_u * ((m : ℝ) * (T * (R * (n : ℝ) * εB))) ≤ ε / 2 := by
        have hpos_den : 0 < 2 * M_u * (m : ℝ) * T * (R * (n : ℝ) + 1) := by positivity
        have hle_num : M_u * (m : ℝ) * T * (R * (n : ℝ)) ≤
            M_u * (m : ℝ) * T * (R * (n : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        calc M_u * ((m : ℝ) * (T * (R * (n : ℝ) * εB)))
            = (M_u * (m : ℝ) * T * (R * (n : ℝ))) *
                (ε / (2 * M_u * (m : ℝ) * T * (R * (n : ℝ) + 1))) := by
              dsimp [εB]; ring
          _ ≤ (M_u * (m : ℝ) * T * (R * (n : ℝ) + 1)) *
                (ε / (2 * M_u * (m : ℝ) * T * (R * (n : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hle_num (by positivity)
          _ = ε / 2 := by
              have hne1 : M_u * (m : ℝ) * T * (R * (n : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne1]
      linarith
    have hneg : -A_adj y_star + cVec = -(A_adj y_star - cVec) := by abel
    rw [hneg, LinearMap.BilinForm.neg_left]
    linarith
  have hP_le_ystar : primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
      (continuousBilin m T) (continuousBilin n T) A bVec cVec ≤
      (continuousBilin n T y_star bVec : EReal) := by
    have hP_lt_top : primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T) A bVec cVec < ⊤ := by
      have hle0 : primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
          (continuousBilin m T) (continuousBilin n T) A bVec cVec ≤
          (continuousBilin m T cVec
            (continuousOfGridVec (hNk 0) T (fun l i ↦ Xk 0 (l, i))) : EReal) :=
        sInf_le ⟨_, hxk_feas 0, rfl⟩
      exact hle0.trans_lt (EReal.coe_lt_top _)
    have hP_gt_bot : (⊥ : EReal) < primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T) A bVec cVec := by
      have hge : (continuousBilin n T y_star bVec : EReal) ≤
          primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
            (continuousBilin m T) (continuousBilin n T) A bVec cVec := by
        refine le_sInf ?_
        rintro _ ⟨x, hx, rfl⟩
        exact EReal.coe_le_coe_iff.mpr
          (weak_duality_of_mem (continuousBilin_isSymm m T) (continuousBilin_isSymm n T)
            (continuousLP_adjoint B K hB_meas hB_bdd hK_meas hK_bdd) hx hy_star_feas)
      exact (EReal.bot_lt_coe _).trans_le hge
    lift primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T) A bVec cVec to ℝ using
      ⟨hP_lt_top.ne, hP_gt_bot.ne'⟩ with vP hvP
    rw [EReal.coe_le_coe_iff]
    have hcl_neg : MapClusterPt (-continuousBilin n T y_star bVec) atTop
        (fun k ↦ -continuousBilin n T (yInfSeq k) bVec) :=
      (hweak_pair bVec).continuousAt_comp continuous_neg.continuousAt
    have hle_neg : -continuousBilin n T y_star bVec ≤ -vP := by
      refine le_of_mapClusterPt_real hcl_neg fun ε hε ↦ ?_
      have hlim_b : Tendsto (fun k : ℕ ↦ R * ∑ j : Fin n, ∫ t,
          (cellSup (fun s ↦ bFn s j) (k + N₀ + 1) T
            (gridIdx (k + N₀ + 1) (hNk k) T t) - bFn t j) ∂(intervalMeasure T))
          atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_finset_sum_zero Finset.univ fun j _ ↦ hb_err_lim j)
      filter_upwards [hlim_b.eventually (gt_mem_nhds hε)] with k hk_b
      have hP_le_xk : vP ≤ continuousBilin m T cVec
          (continuousOfGridVec (hNk k) T (fun l i ↦ Xk k (l, i))) := by
        rw [← EReal.coe_le_coe_iff, hvP]
        exact sInf_le ⟨_, hxk_feas k, rfl⟩
      have hxk_le_Y := hxk_cost k
      have hb_err := discretization_b_error_bound (hNk k) hT hb_meas hb_le (hYk_bdd k)
      have hb_eq : lpVecOfBound (fun j t ↦ bFn t j) hb_meas ⟨M_b, fun t ht j ↦ hb_le t ht j⟩ =
          bVec := by
        funext j; refine Lp.ext ?_
        exact (lpVecOfBound_ae (fun j t ↦ bFn t j) hb_meas
          ⟨M_b, fun t ht j ↦ hb_le t ht j⟩ j).trans
          (lpVecOfBound_ae (fun j t ↦ bFn t j) hb_meas hb_bdd j).symm
      rw [hb_eq] at hb_err
      linarith
    linarith
  exact hP_le_ystar.trans (le_sSup ⟨y_star, hy_star_feas, rfl⟩)

/-- Strong duality for continuous linear programs on `[0, T]`: if `B` is continuous and entrywise
nonnegative on `Set.Icc 0 T` with `{z ≥ 0 | B t *ᵥ z ≤ 0} = {0}` for every `t ∈ Set.Icc 0 T`, `bFn`
and `cFn` are bounded measurable and almost-everywhere continuous on `Set.Icc 0 T` with `cFn ≥ 0`,
and `K` is bounded measurable, entrywise nonnegative, and almost-everywhere continuous on
`Set.Icc 0 T ×ˢ Set.Icc 0 T`, then `primalVal = dualVal` in `EReal`. -/
theorem continuousLP_strong_duality_ae_continuous {m n : ℕ} {T : ℝ}
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T))
    (hB_meas : ∀ i j, AEStronglyMeasurable (fun t ↦ B t i j) (intervalMeasure T))
    (hB_bdd : ∃ M_B : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i j, |B t i j| ≤ M_B)
    (hK_meas : ∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T)))
    (hK_bdd : ∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K)
    (hK_cont : ∀ i j, ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
      ContinuousWithinAt (fun q : ℝ × ℝ ↦ K q.1 q.2 i j) (Set.Icc 0 T ×ˢ Set.Icc 0 T) p)
    (bFn : ℝ → Fin n → ℝ)
    (hb_meas : ∀ j, AEStronglyMeasurable (fun t ↦ bFn t j) (intervalMeasure T))
    (hb_bdd : ∃ M_b : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ j, |bFn t j| ≤ M_b)
    (hb_cont : ∀ j, ∀ᵐ t ∂(intervalMeasure T),
      ContinuousWithinAt (fun s ↦ bFn s j) (Set.Icc 0 T) t)
    (cFn : ℝ → Fin m → ℝ)
    (hc_meas : ∀ i, AEStronglyMeasurable (fun t ↦ cFn t i) (intervalMeasure T))
    (hc_bdd : ∃ M_c : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ i, |cFn t i| ≤ M_c)
    (hc_cont : ∀ i, ∀ᵐ t ∂(intervalMeasure T),
      ContinuousWithinAt (fun s ↦ cFn s i) (Set.Icc 0 T) t)
    (h51 : ∀ t ∈ Set.Icc 0 T, ∀ z : Fin n → ℝ,
      (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0)
    (hB_nn : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_nn : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hc_nn : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ cFn t i) :
    let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_meas hb_bdd
    let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_meas hc_bdd
    primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
  intro bVec cVec
  by_cases hT : 0 < T
  · by_cases hn : 0 < n
    · obtain ⟨hm, _⟩ := exists_colSum_pos_bound_of_five_one hT hn hB_cont h51 hB_nn
      exact continuousLP_strong_duality_pos_horizon hm hn hT B K hB_cont hB_meas hB_bdd
        hK_meas hK_bdd hK_cont bFn hb_meas hb_bdd hb_cont cFn hc_meas hc_bdd hc_cont
        h51 hB_nn hK_nn hc_nn
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      have h0P : (0 : LInfVec m T) ∈ primalFeasible (nonnegLInfCone m T) (nonnegLInfCone 0 T)
          (continuousBilin 0 T) (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec :=
        ⟨(nonnegLInfCone m T).zero_mem, mem_posDualCone_nonnegLInfCone_iff.mpr fun j ↦ Fin.elim0 j⟩
      have h0D : (0 : LInfVec 0 T) ∈ dualFeasible (nonnegLInfCone m T) (nonnegLInfCone 0 T)
          (continuousBilin m T) (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) cVec := by
        refine ⟨(nonnegLInfCone 0 T).zero_mem, ?_⟩
        rw [map_zero, neg_zero, zero_add]
        refine mem_posDualCone_nonnegLInfCone_iff.mpr fun i ↦ ?_
        filter_upwards [lpVecOfBound_ae (fun i t ↦ cFn t i) hc_meas hc_bdd i,
          ae_restrict_mem measurableSet_Icc] with t hct ht
        simp only [Pi.zero_apply]; rw [hct]; exact hc_nn t ht i
      have hxOpt : (0 : LInfVec m T) ∈ primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone 0 T)
          (continuousBilin m T) (continuousBilin 0 T)
          (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
        refine ⟨h0P, fun x' hx' ↦ ?_⟩
        rw [LinearMap.BilinForm.zero_right]
        exact (mem_posDualCone_iff.mp h0D.2) x' hx'.1 |>.trans_eq
          (by rw [map_zero, neg_zero, zero_add])
      have hyOpt : (0 : LInfVec 0 T) ∈ dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone 0 T)
          (continuousBilin m T) (continuousBilin 0 T)
          (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
        refine ⟨h0D, fun y' _ ↦ ?_⟩
        simp [continuousBilin_apply]
      rw [primalVal_eq_of_mem_primalOptimalSet (continuousBilin_isSymm m T)
          (continuousBilin_isSymm 0 T) hxOpt,
        dualVal_eq_of_mem_dualOptimalSet (continuousBilin_isSymm m T)
          (continuousBilin_isSymm 0 T) hyOpt,
        LinearMap.BilinForm.zero_right, LinearMap.BilinForm.zero_left]
  · have hT_le : T ≤ 0 := not_lt.mp hT
    have hμ0 : intervalMeasure T = 0 := by
      rw [intervalMeasure_def, Measure.restrict_eq_zero]
      rcases hT_le.lt_or_eq with hlt | rfl
      · rw [Set.Icc_eq_empty_of_lt hlt, measure_empty]
      · simp
    have h0P : (0 : LInfVec m T) ∈ primalFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin n T) (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec := by
      refine ⟨(nonnegLInfCone m T).zero_mem, mem_posDualCone_nonnegLInfCone_iff.mpr fun j ↦ ?_⟩
      simp [hμ0, Filter.EventuallyLE]
    have h0D : (0 : LInfVec n T) ∈ dualFeasible (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) cVec := by
      refine ⟨(nonnegLInfCone n T).zero_mem, mem_posDualCone_nonnegLInfCone_iff.mpr fun i ↦ ?_⟩
      simp [hμ0, Filter.EventuallyLE]
    have hxOpt : (0 : LInfVec m T) ∈ primalOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
      refine ⟨h0P, fun x' _ ↦ ?_⟩
      simp [continuousBilin_apply, hμ0]
    have hyOpt : (0 : LInfVec n T) ∈ dualOptimalSet (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_meas hB_bdd hK_meas hK_bdd) bVec cVec := by
      refine ⟨h0D, fun y' _ ↦ ?_⟩
      simp [continuousBilin_apply, hμ0]
    rw [primalVal_eq_of_mem_primalOptimalSet (continuousBilin_isSymm m T)
        (continuousBilin_isSymm n T) hxOpt,
      dualVal_eq_of_mem_dualOptimalSet (continuousBilin_isSymm m T)
        (continuousBilin_isSymm n T) hyOpt,
      LinearMap.BilinForm.zero_right, LinearMap.BilinForm.zero_left]

/-- A continuous matrix kernel on `[0, T] × [0, T]` (`0 ≤ T`) is a.e. strongly measurable and
uniformly bounded with respect to `(intervalMeasure T).prod (intervalMeasure T)`. -/
lemma exists_K_bdd_of_continuousOn {m n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ}
    (hK_cont : ∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T)) :
    (∀ i j, AEStronglyMeasurable (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      ((intervalMeasure T).prod (intervalMeasure T))) ∧
      (∃ M_K : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, |K s t i j| ≤ M_K) := by
  refine ⟨fun i j ↦ ?_, ?_⟩
  · have heq : (intervalMeasure T).prod (intervalMeasure T) =
        (volume.prod volume).restrict (Set.Icc 0 T ×ˢ Set.Icc 0 T) := by
      rw [intervalMeasure_def]
      exact Measure.prod_restrict (Set.Icc 0 T) (Set.Icc 0 T)
    rw [heq]
    exact ContinuousOn.aestronglyMeasurable (hK_cont i j) (measurableSet_Icc.prod measurableSet_Icc)
  · by_cases hmn : m = 0 ∨ n = 0
    · refine ⟨0, fun _ _ _ _ i j ↦ ?_⟩
      rcases hmn with rfl | rfl
      · exact Fin.elim0 i
      · exact Fin.elim0 j
    · have hm : 0 < m := Nat.pos_of_ne_zero fun h ↦ hmn (Or.inl h)
      have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hmn (Or.inr h)
      have : Nonempty (Fin m × Fin n) := ⟨(⟨0, hm⟩, ⟨0, hn⟩)⟩
      have hpair : ∀ q : Fin m × Fin n,
          ∃ M : ℝ, ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, |K s t q.1 q.2| ≤ M := fun q ↦ by
        obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
          ⟨(0, 0), ⟨le_rfl, hT⟩, ⟨le_rfl, hT⟩⟩ (hK_cont q.1 q.2).norm
        exact ⟨|K p₀.1 p₀.2 q.1 q.2|, fun s hs t ht ↦ by
          simpa only [Real.norm_eq_abs] using isMaxOn_iff.mp hp₀ (s, t) ⟨hs, ht⟩⟩
      choose Mq hMq using hpair
      exact ⟨Finset.univ.sup' Finset.univ_nonempty Mq, fun s hs t ht i j ↦
        (hMq (i, j) s hs t ht).trans (Finset.le_sup' Mq (Finset.mem_univ (i, j)))⟩

/-- A continuous vector function on `[0, T]` (`0 ≤ T`) is componentwise a.e. strongly measurable
and uniformly bounded with respect to `intervalMeasure T`. -/
lemma exists_vec_bdd_of_continuousOn {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {vFn : ℝ → Fin d → ℝ}
    (hv_cont : ∀ j, ContinuousOn (fun t ↦ vFn t j) (Set.Icc 0 T)) :
    (∀ j, AEStronglyMeasurable (fun t ↦ vFn t j) (intervalMeasure T)) ∧
      (∃ M_v : ℝ, ∀ t ∈ Set.Icc 0 T, ∀ j, |vFn t j| ≤ M_v) := by
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [intervalMeasure_def]
    exact ContinuousOn.aestronglyMeasurable (hv_cont j) measurableSet_Icc
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, fun _ _ j ↦ Fin.elim0 j⟩
    · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      have hj : ∀ j : Fin d, ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, |vFn t j| ≤ M := fun j ↦ by
        obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ (hv_cont j).norm
        exact ⟨|vFn t₀ j|, fun t ht ↦ by
          simpa only [Real.norm_eq_abs] using isMaxOn_iff.mp ht₀ t ht⟩
      choose Mj hMj using hj
      exact ⟨Finset.univ.sup' Finset.univ_nonempty Mj, fun t ht j ↦
        (hMj j t ht).trans (Finset.le_sup' Mj (Finset.mem_univ j))⟩

/-- Strong duality `primalVal = dualVal` for continuous linear programs when `0 ≤ T` and `B`, `bFn`,
`cFn`, and `K` are continuous everywhere on `Set.Icc 0 T` and `Set.Icc 0 T ×ˢ Set.Icc 0 T` with
`{z ≥ 0 | B t *ᵥ z ≤ 0} = {0}`, `B ≥ 0`, `K ≥ 0`, and `cFn ≥ 0`. -/
theorem continuousLP_strong_duality_of_continuous {m n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (B : ℝ → Matrix (Fin m) (Fin n) ℝ) (K : ℝ → ℝ → Matrix (Fin m) (Fin n) ℝ)
    (hB_cont : ∀ i j, ContinuousOn (fun t ↦ B t i j) (Set.Icc 0 T))
    (hK_cont : ∀ i j, ContinuousOn (fun p : ℝ × ℝ ↦ K p.1 p.2 i j)
      (Set.Icc 0 T ×ˢ Set.Icc 0 T))
    (bFn : ℝ → Fin n → ℝ) (hb_cont : ∀ j, ContinuousOn (fun t ↦ bFn t j) (Set.Icc 0 T))
    (cFn : ℝ → Fin m → ℝ) (hc_cont : ∀ i, ContinuousOn (fun t ↦ cFn t i) (Set.Icc 0 T))
    (h51 : ∀ t ∈ Set.Icc 0 T, ∀ z : Fin n → ℝ,
      (∀ i, (B t *ᵥ z) i ≤ 0) → (∀ j, 0 ≤ z j) → z = 0)
    (hB_nn : ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ B t i j)
    (hK_nn : ∀ s ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc 0 T, ∀ i j, 0 ≤ K s t i j)
    (hc_nn : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 ≤ cFn t i) :
    let hB_mb := exists_B_bdd_of_continuousOn hT hB_cont
    let hK_mb := exists_K_bdd_of_continuousOn hT hK_cont
    let hb_mb := exists_vec_bdd_of_continuousOn hT hb_cont
    let hc_mb := exists_vec_bdd_of_continuousOn hT hc_cont
    let bVec := lpVecOfBound (fun j t ↦ bFn t j) hb_mb.1 hb_mb.2
    let cVec := lpVecOfBound (fun i t ↦ cFn t i) hc_mb.1 hc_mb.2
    primalVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPPrimalOp B K hB_mb.1 hB_mb.2 hK_mb.1 hK_mb.2) bVec cVec =
      dualVal (nonnegLInfCone m T) (nonnegLInfCone n T)
        (continuousBilin m T) (continuousBilin n T)
        (continuousLPDualOp B K hB_mb.1 hB_mb.2 hK_mb.1 hK_mb.2) bVec cVec := by
  intro hB_mb hK_mb hb_mb hc_mb bVec cVec
  refine continuousLP_strong_duality_ae_continuous B K hB_cont hB_mb.1 hB_mb.2 hK_mb.1 hK_mb.2 ?_
    bFn hb_mb.1 hb_mb.2 ?_ cFn hc_mb.1 hc_mb.2 ?_ h51 hB_nn hK_nn hc_nn
  · intro i j
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂((intervalMeasure T).prod (intervalMeasure T)),
        p ∈ Set.Icc 0 T ×ˢ Set.Icc 0 T := by
      rw [intervalMeasure_def]
      exact (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
        (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
    filter_upwards [hprod_ae] with p hp
    exact hK_cont i j p hp
  · intro j
    have h_ae : ∀ᵐ t ∂(intervalMeasure T), t ∈ Set.Icc 0 T := by
      rw [intervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [h_ae] with t ht
    exact hb_cont j t ht
  · intro i
    have h_ae : ∀ᵐ t ∂(intervalMeasure T), t ∈ Set.Icc 0 T := by
      rw [intervalMeasure_def]; exact ae_restrict_mem measurableSet_Icc
    filter_upwards [h_ae] with t ht
    exact hc_cont i t ht

end ContinuousLPStrongDuality

end Papers.arxiv_2211_02522
