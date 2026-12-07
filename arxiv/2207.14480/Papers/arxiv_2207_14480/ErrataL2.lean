/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2207_14480.RelativeSubdiff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Infinite-Dimensional `ℓ²` Errata Disproofs (`arxiv-2207.14480`)

Formal standard-Lean-axioms disproofs of the infinite-dimensional `ℓ²` mathematical errata in
`main.tex`, faithfully matching the unrepaired source hypotheses
and exhibiting explicit counterexamples.

## Main declarations

* Normality under weak vs. norm cluster points:
  `Papers.arxiv_2207_14480.thmNormality_weakCluster_counterexample`.
* Normal-cone conclusion under weak sequential continuity of derivatives:
  `Papers.arxiv_2207_14480.propConvergence_weakSeqCont_normalCone_counterexample`.

## Source correspondence

* Theorem 3.6 (`main.tex:619-622`): `thmNormality_weakCluster_counterexample`.
* Proposition 3.8 (`main.tex:662-674`):
  `propConvergence_weakSeqCont_normalCone_counterexample`.

## Formalization Notes

Both infinite-dimensional `ℓ²` errata are documented and disproved under standard Lean axioms
without repairs.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set VariationalAnalysis
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Shared `ℓ²` coordinate and similarity helpers -/

section L2Helpers

private abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable def coordDual (j : ℕ) : StrongDual ℝ L2 :=
  InnerProductSpace.toDual ℝ L2 (lp.single 2 j 1)
private lemma coordDual_apply (j : ℕ) (x : L2) : coordDual j x = x j := by
  simp [coordDual, lp.inner_single_left]
private lemma norm_coordDual_le (j : ℕ) : ‖coordDual j‖ ≤ 1 := by
  rw [coordDual, (InnerProductSpace.toDual ℝ L2).norm_map,
    lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
private lemma coordDual_tendsto_of_tendsto_toWeakSpace {u₀ : L2} {u : ℕ → L2}
    (hu : Tendsto (fun n ↦ toWeakSpace ℝ L2 (u n)) atTop (𝓝 (toWeakSpace ℝ L2 u₀))) (j : ℕ) :
    Tendsto (fun n ↦ u n j) atTop (𝓝 (u₀ j)) := by
  simpa only [coordDual_apply] using
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu (coordDual j)
private lemma coordDual_tendsto_weak_zero :
    Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ L2) (coordDual k)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ L2) 0)) ∧
    Tendsto (fun k ↦ StrongDual.toWeakDual (coordDual k)) atTop
      (𝓝 (StrongDual.toWeakDual (0 : StrongDual ℝ L2))) := by
  constructor
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro Φ
    obtain ⟨v, rfl⟩ := TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace Φ
    simpa [coordDual, real_inner_comm] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      TauCeti.tendsto_toWeakSpace_lp_single_two (InnerProductSpace.toDual ℝ L2 v)
  · rw [tendsto_iff_forall_eval_tendsto_topDualPairing]; intro v
    change Tendsto (fun k ↦ coordDual k v) atTop (𝓝 ((0 : StrongDual ℝ L2) v))
    simpa [coordDual, real_inner_comm] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
      TauCeti.tendsto_toWeakSpace_lp_single_two (InnerProductSpace.toDual ℝ L2 v)
private lemma abs_coord_le_norm (x : L2) (i : ℕ) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (p := (2 : ℝ≥0∞)) (by norm_num) x i
private lemma summable_sq_coord (x : L2) : Summable (fun i : ℕ ↦ x i ^ 2) := by
  simpa [Real.norm_eq_abs, Real.rpow_two, sq_abs] using
    (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)
private lemma norm_sq_eq_tsum_sq (x : L2) : ‖x‖ ^ 2 = ∑' i : ℕ, x i ^ 2 := by
  simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using
    lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x
private lemma sum_sq_finset_le_norm_sq (s : Finset ℕ) (v : L2) : ∑ j ∈ s, v j ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [norm_sq_eq_tsum_sq]; exact (summable_sq_coord v).sum_le_tsum s (fun _ _ ↦ sq_nonneg _)
private lemma abs_coord_tendsto_zero (x : L2) : Tendsto (fun i : ℕ ↦ |x i|) atTop (𝓝 0) := by
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using
    (Real.continuous_sqrt.tendsto 0).comp (summable_sq_coord x).tendsto_atTop_zero
private lemma norm_tsum_of_atMostOne {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {B : ℝ}
    (hB : 0 ≤ B) (h1 : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) (hb : ∀ i, ‖f i‖ ≤ B) :
    ‖∑' i : ℕ, f i‖ ≤ B := by
  by_cases hne : ∃ i : ℕ, f i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hne
    rw [tsum_eq_single i₀ fun i hi ↦ by_contra fun hne' ↦ hi (h1 i i₀ hne' hi₀)]; exact hb i₀
  · push Not at hne; simp [hne, hB]
private lemma summable_inv_add_pow (m p : ℕ) (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + m) ^ p) := by
  simpa [Nat.cast_add] using (summable_nat_add_iff m).mpr (Real.summable_one_div_nat_pow.mpr hp)
private lemma isLittleO_norm_sq_nhds_zero {E : Type*} [SeminormedAddCommGroup E] :
    (fun h : E ↦ ‖h‖ ^ 2) =o[𝓝 (0 : E)] (fun h : E ↦ h) := by
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Metric.ball_mem_nhds 0 hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh; rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
private noncomputable def simTerm (m : ℕ) (a b c : ℝ) (k : ℕ) (x : L2) : ℝ :=
  (1 / (2 * ((k : ℝ) + m) ^ 4)) * (max 0 (a * x (k + m) - b * x 0 - c)) ^ 2
private noncomputable def simFn (m : ℕ) (a b c : ℝ) (x : L2) (y : ℝ) : ℝ :=
  (∑' k : ℕ, simTerm m a b c k x) + y ^ 2
private lemma simTerm_nonneg (m : ℕ) (a b c : ℝ) (k : ℕ) (x : L2) :
    0 ≤ simTerm m a b c k x := by dsimp [simTerm]; positivity
private lemma simTerm_le_bound (m : ℕ) (a b c : ℝ) {B : ℝ} (x : L2) (hx : ‖x‖ ≤ B) (k : ℕ) :
    ‖simTerm m a b c k x‖ ≤ (((|a| + |b|) * B + |c|) ^ 2 / 2) * (1 / ((k : ℝ) + m) ^ 4) := by
  have hB : 0 ≤ B := (norm_nonneg x).trans hx
  have hlin : |a * x (k + m) - b * x 0 - c| ≤ (|a| + |b|) * B + |c| := by
    calc |a * x (k + m) - b * x 0 - c| ≤ |a * x (k + m)| + |b * x 0| + |c| := by
          linarith [abs_sub (a * x (k + m) - b * x 0) c, abs_sub (a * x (k + m)) (b * x 0)]
      _ ≤ |a| * B + |b| * B + |c| := by
          rw [abs_mul, abs_mul]; gcongr <;> exact (abs_coord_le_norm x _).trans hx
      _ = (|a| + |b|) * B + |c| := by ring
  have hsq : (max 0 (a * x (k + m) - b * x 0 - c)) ^ 2 ≤ ((|a| + |b|) * B + |c|) ^ 2 :=
    pow_le_pow_left₀ (le_max_left _ _) (max_le (by positivity) ((le_abs_self _).trans hlin)) 2
  rw [Real.norm_eq_abs, abs_of_nonneg (simTerm_nonneg m a b c k x)]; dsimp [simTerm]
  have hden : 0 ≤ 1 / (2 * ((k : ℝ) + m) ^ 4) := by positivity
  calc (1 / (2 * ((k : ℝ) + m) ^ 4)) * (max 0 (a * x (k + m) - b * x 0 - c)) ^ 2
      ≤ (1 / (2 * ((k : ℝ) + m) ^ 4)) * ((|a| + |b|) * B + |c|) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hden
    _ = (((|a| + |b|) * B + |c|) ^ 2 / 2) * (1 / ((k : ℝ) + m) ^ 4) := by field_simp
private lemma summable_simTerm (m : ℕ) (a b c : ℝ) (x : L2) :
    Summable (fun k ↦ simTerm m a b c k x) :=
  Summable.of_nonneg_of_le (simTerm_nonneg m a b c · x) (fun k ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (simTerm_nonneg m a b c k x)] using
      simTerm_le_bound m a b c x le_rfl k)
    ((summable_inv_add_pow m 4 (by norm_num)).mul_left (((|a| + |b|) * ‖x‖ + |c|) ^ 2 / 2))
private lemma simFn_eq_zero_of_nonpos {m : ℕ} {a b c : ℝ} {x : L2}
    (h : ∀ k : ℕ, a * x (k + m) - b * x 0 - c ≤ 0) : simFn m a b c x 0 = 0 := by
  have ht (k : ℕ) : simTerm m a b c k x = 0 := by
    simp only [simTerm, max_eq_left (h k), ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero]
  simp [simFn, ht]
private lemma criticalPointRegCond_simFn (m : ℕ) (a b c : ℝ) {R φ : L2 → ℝ}
    (hRn : ∀ x, 0 ≤ R x) (hφn : ∀ x, 0 ≤ φ x)
    (hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (R x : EReal)))
    (hR_sub : IsRelSubdiff R φ) (hcoerc : ∀ α : ℝ, 0 < α → ∀ yδ : ℝ,
      TauCeti.IsNormCoercive (fun x ↦ ((simFn m a b c x yδ + α * R x : ℝ) : EReal))) :
    CriticalPointRegCond L2 ℝ (simFn m a b c) R φ 2 := by
  refine CriticalPointRegCond.intro TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
    hRn hφn (fun x y ↦ add_nonneg (tsum_nonneg fun k ↦ simTerm_nonneg m a b c k x) (sq_nonneg y))
    hR_wlsc hR_sub ?_ ?_ (fun _ ↦ continuous_const.add (continuous_pow 2)) (by norm_num)
    ⟨2, by norm_num, fun z y yδ ↦ by
      rw [Real.dist_eq, Real.rpow_two, sq_abs]; dsimp [simFn]
      have hts : 0 ≤ ∑' k : ℕ, simTerm m a b c k z := tsum_nonneg fun k ↦ simTerm_nonneg m a b c k z
      nlinarith [sq_nonneg (y - 2 * yδ)]⟩ hcoerc
  · intro x y xs ys hxs hys
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hxs.isBounded_range_of_toWeakSpace
    have htsum : Tendsto (fun n ↦ ∑' k : ℕ, simTerm m a b c k (xs n)) atTop
        (𝓝 (∑' k : ℕ, simTerm m a b c k x)) := by
      refine tendsto_tsum_of_dominated_convergence
        ((summable_inv_add_pow m 4 (by norm_num)).mul_left (((|a| + |b|) * max M 0 + |c|) ^ 2 / 2))
        (fun k ↦ ?_) (Eventually.of_forall fun n k ↦ simTerm_le_bound m a b c (xs n)
          ((hM (xs n) (mem_range_self n)).trans (le_max_left M 0)) k)
      exact tendsto_const_nhds.mul ((tendsto_const_nhds.max
        ((((coordDual_tendsto_of_tendsto_toWeakSpace hxs (k + m)).const_mul a).sub
          ((coordDual_tendsto_of_tendsto_toWeakSpace hxs 0).const_mul b)).sub_const c)).pow 2)
    exact ((continuous_coe_real_ereal.tendsto _).comp (htsum.add (hys.pow 2))).liminf_eq.ge
  · intro y; refine ⟨convex_univ, fun x _ z _ u v hu hv huv ↦ ?_⟩
    have hterm (k : ℕ) : simTerm m a b c k (u • x + v • z) ≤
        u * simTerm m a b c k x + v * simTerm m a b c k z := by
      let lx : ℝ := a * x (k + m) - b * x 0 - c; let lz : ℝ := a * z (k + m) - b * z 0 - c
      have hmax : max 0 (u * lx + v * lz) ≤ u * max 0 lx + v * max 0 lz := max_le
        (add_nonneg (mul_nonneg hu (le_max_left _ _)) (mul_nonneg hv (le_max_left _ _)))
        (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hu)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hv))
      have hsq2 : (u * max 0 lx + v * max 0 lz) ^ 2 ≤ u * (max 0 lx) ^ 2 + v * (max 0 lz) ^ 2 := by
        have hdiff : u * (max 0 lx) ^ 2 + v * (max 0 lz) ^ 2 - (u * max 0 lx + v * max 0 lz) ^ 2 =
            u * v * (max 0 lx - max 0 lz) ^ 2 := by
          linear_combination -(u * max 0 lx ^ 2 + v * max 0 lz ^ 2) * huv
        linarith [hdiff, show 0 ≤ u * v * (max 0 lx - max 0 lz) ^ 2 by positivity]
      simp only [simTerm, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hl : a * (u * x (k + m) + v * z (k + m)) - b * (u * x 0 + v * z 0) - c =
          u * lx + v * lz := by dsimp [lx, lz]; linear_combination c * huv
      have hden : 0 ≤ 1 / (2 * ((k : ℝ) + m) ^ 4) := by positivity
      rw [hl]; calc (1 / (2 * ((k : ℝ) + m) ^ 4)) * (max 0 (u * lx + v * lz)) ^ 2
          ≤ (1 / (2 * ((k : ℝ) + m) ^ 4)) * (u * (max 0 lx) ^ 2 + v * (max 0 lz) ^ 2) :=
            mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (le_max_left _ _) hmax 2).trans hsq2) hden
        _ = u * ((1 / (2 * ((k : ℝ) + m) ^ 4)) * (max 0 lx) ^ 2) +
              v * ((1 / (2 * ((k : ℝ) + m) ^ 4)) * (max 0 lz) ^ 2) := by ring
    have hle := (summable_simTerm m a b c (u • x + v • z)).tsum_le_tsum hterm
      (((summable_simTerm m a b c x).mul_left u).add ((summable_simTerm m a b c z).mul_left v))
    rw [Summable.tsum_add ((summable_simTerm m a b c x).mul_left u)
      ((summable_simTerm m a b c z).mul_left v), tsum_mul_left, tsum_mul_left] at hle
    have hy : y ^ 2 = u * y ^ 2 + v * y ^ 2 := by linear_combination -y ^ 2 * huv
    dsimp [simFn]; linarith

end L2Helpers

/-! ### 2. Normality property under weak vs. norm cluster points (Theorem 3.6) -/

section NormalityErratum

private lemma normality_hcond :
    CriticalPointRegCond L2 ℝ (simFn 1 10 1 9) (fun x : L2 ↦ ‖x‖ ^ 2) (fun _ ↦ 100) 2 := by
  have hR_wlsc : TauCeti.IsWeakSeqLowerSemicontinuous (fun x : L2 ↦ ((‖x‖ ^ 2 : ℝ) : EReal)) := by
    simpa [Real.rpow_two] using
      TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := L2) (by norm_num : (1 : ℝ) ≤ 2)
  exact criticalPointRegCond_simFn 1 10 1 9 (fun _ ↦ sq_nonneg _) (fun _ ↦ by norm_num) hR_wlsc
    (isRelSubdiff_iff.mpr fun x ↦ ⟨2 • InnerProductSpace.toDual ℝ L2 x,
      mem_relSubdiff_iff.mpr fun u ↦ by
        have hnorm : ‖u‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, u - x⟫_ℝ + ‖u - x‖ ^ 2 := by
          have heq : u = x + (u - x) := by abel
          conv_lhs => rw [heq, norm_add_sq_real]
        simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply]
        linarith [sq_nonneg ‖u - x‖]⟩)
    (fun a ha yδ ↦ TauCeti.isNormCoercive_of_rpow_norm_le (α := a) (β := 0) (p := 2) ha
      (by norm_num) fun x ↦ by
        rw [EReal.coe_le_coe_iff, Real.rpow_two, sub_zero]
        have hts : 0 ≤ ∑' k : ℕ, simTerm 1 10 1 9 k x :=
          tsum_nonneg fun k ↦ simTerm_nonneg 1 10 1 9 k x
        dsimp [simFn]; linarith [sq_nonneg yδ])

private lemma normality_hs_sub (k : ℕ) :
    ((1 / ((k : ℝ) + 1) ^ 4) • ((10 : ℝ) • coordDual (k + 1) - coordDual 0)) ∈
      relSubdiff (fun x ↦ simFn 1 10 1 9 x 0) 0 (lp.single 2 (k + 1) 1 : L2) := by
  rw [mem_relSubdiff_iff]; intro u
  have hx_0 : (lp.single 2 (k + 1) (1 : ℝ) : L2) 0 = 0 :=
    lp.single_apply_ne 2 (k + 1) 1 (Nat.succ_ne_zero k).symm
  have hx_k1 : (lp.single 2 (k + 1) (1 : ℝ) : L2) (k + 1) = 1 := lp.single_apply_self 2 (k + 1) 1
  have hS_xk : simFn 1 10 1 9 (lp.single 2 (k + 1) 1 : L2) 0 =
      simTerm 1 10 1 9 k (lp.single 2 (k + 1) 1 : L2) := by
    dsimp [simFn]; rw [tsum_eq_single k fun j hjk ↦ by
      have hj1 : (lp.single 2 (k + 1) (1 : ℝ) : L2) (j + 1) = 0 :=
        lp.single_apply_ne 2 (k + 1) 1 (by omega)
      simp only [simTerm]; rw [hx_0, hj1]; norm_num]; ring
  have hS_u : simTerm 1 10 1 9 k u ≤ simFn 1 10 1 9 u 0 := by
    dsimp [simFn]
    linarith [(summable_simTerm 1 10 1 9 u).le_tsum k (fun j _ ↦ simTerm_nonneg 1 10 1 9 j u)]
  set b : ℝ := 10 * u (k + 1) - u 0 - 9
  have hs_eval : ((1 / ((k : ℝ) + 1) ^ 4) • ((10 : ℝ) • coordDual (k + 1) - coordDual 0))
      (u - (lp.single 2 (k + 1) 1 : L2)) = (1 / ((k : ℝ) + 1) ^ 4) * (b - 1) := by
    simp only [smul_apply, sub_apply, coordDual_apply, smul_eq_mul, lp.coeFn_sub, Pi.sub_apply,
      hx_0, hx_k1]; dsimp [b]; ring
  have hquad : 2 * b - 1 ≤ (max 0 b) ^ 2 := by
    rcases le_or_gt b 0 with hb | hb
    · rw [max_eq_left hb]; linarith
    · rw [max_eq_right hb.le]; nlinarith [sq_nonneg (b - 1)]
  have hval_xk : simTerm 1 10 1 9 k (lp.single 2 (k + 1) 1 : L2) =
      1 / (2 * ((k : ℝ) + 1) ^ 4) := by simp only [simTerm]; rw [hx_0, hx_k1]; norm_num
  have hcomp : simTerm 1 10 1 9 k (lp.single 2 (k + 1) 1 : L2) +
      ((1 / ((k : ℝ) + 1) ^ 4) • ((10 : ℝ) • coordDual (k + 1) - coordDual 0))
        (u - (lp.single 2 (k + 1) 1 : L2)) ≤ simTerm 1 10 1 9 k u := by
    rw [hval_xk, hs_eval]; simp only [simTerm, one_mul, Nat.cast_one]
    have hlhs : 1 / (2 * ((k : ℝ) + 1) ^ 4) + (1 / ((k : ℝ) + 1) ^ 4) * (b - 1) =
        (1 / (2 * ((k : ℝ) + 1) ^ 4)) * (2 * b - 1) := by field_simp; ring
    rw [hlhs]; exact mul_le_mul_of_nonneg_left hquad (by positivity)
  change simFn 1 10 1 9 (lp.single 2 (k + 1) 1 : L2) 0 + _ ≤ simFn 1 10 1 9 u 0 + 0; linarith

private lemma normality_hr_sub (k : ℕ) :
    ((-10 : ℝ) • coordDual (k + 1) + coordDual 0) ∈
      relSubdiff (fun x : L2 ↦ ‖x‖ ^ 2) (fun _ ↦ 100) (lp.single 2 (k + 1) 1 : L2) := by
  rw [mem_relSubdiff_iff]; intro u
  have hRx : ‖(lp.single 2 (k + 1) (1 : ℝ) : L2)‖ ^ 2 = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, one_pow]
  have heval : ((-10 : ℝ) • coordDual (k + 1) + coordDual 0)
      (u - (lp.single 2 (k + 1) 1 : L2)) = -10 * (u (k + 1) - 1) + u 0 := by simp [coordDual_apply]
  have hu_sq : u 0 ^ 2 + u (k + 1) ^ 2 ≤ ‖u‖ ^ 2 := by
    simpa [Finset.sum_pair (Nat.zero_ne_add_one k)] using
      sum_sq_finset_le_norm_sq ({0, k + 1} : Finset ℕ) u
  change ‖(lp.single 2 (k + 1) 1 : L2)‖ ^ 2 + _ ≤ ‖u‖ ^ 2 + 100; rw [hRx, heval]
  nlinarith [sq_nonneg (u 0 - 1 / 2), sq_nonneg (u (k + 1) + 5)]

/-- Explicit counterexample showing that the normality conclusion fails if `r` is only a weak
cluster point of `(r_k)` rather than a norm cluster point: over `X = lp (fun _ : ℕ ↦ ℝ) 2`,
`Y = ℝ`, `R x = ‖x‖ ^ 2`, `φ _ = 100`,
`S x y = (∑' k : ℕ, (1 / (2 * (k + 1) ^ 4)) * (max 0 (10 * x (k + 1) - x 0 - 9)) ^ 2) + y ^ 2`,
`α_k = 1 / (k + 1) ^ 4`, `x_k = lp.single 2 (k + 1) 1 ⇀ 0`, `s_k ∈ relSubdiff (S · 0) 0 (x_k)`,
`r_k = toDual (-10 • e_{k+1} + e_0) ∈ relSubdiff R φ (x_k)`, `s_k + α_k • r_k = 0`, and
`r_k ⇀ r = toDual e_0`, yet `-e_0 ∈ solSet S 0` with `(-r) (-e_0 - 0) = 1 > 0`, refuting
`(-r) ∈ convexNormalCone (solSet S 0) 0`. -/
theorem thmNormality_weakCluster_counterexample :
    let S : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ → ℝ := fun x y ↦
      (∑' k : ℕ, (1 / (2 * ((k : ℝ) + 1) ^ 4)) * (max 0 (10 * x (k + 1) - x 0 - 9)) ^ 2) + y ^ 2
    let R : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun x ↦ ‖x‖ ^ 2
    let φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun _ ↦ 100
    let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 4
    let xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 (k + 1) 1
    let sSeq : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun k ↦
      α k • InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        (10 • lp.single 2 (k + 1) 1 - lp.single 2 0 1)
    let rSeq : ℕ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := fun k ↦
      InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)
        (-10 • lp.single 2 (k + 1) 1 + lp.single 2 0 1)
    let r : StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
      InnerProductSpace.toDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (lp.single 2 0 1)
    CriticalPointRegCond (lp (fun _ : ℕ ↦ ℝ) 2) ℝ S R φ 2 ∧
      ((0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ solSet S 0) ∧ ((-lp.single 2 0 (1 : ℝ)) ∈ solSet S 0) ∧
      (∀ k : ℕ, 0 < α k) ∧ Tendsto α atTop (𝓝 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (xSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
      (∀ k : ℕ, sSeq k ∈ relSubdiff (fun x ↦ S x 0) 0 (xSeq k)) ∧
      (∀ k : ℕ, rSeq k ∈ relSubdiff R φ (xSeq k)) ∧
      (∀ k : ℕ, sSeq k + α k • rSeq k = 0) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (rSeq k)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) r)) ∧
      Tendsto (fun k ↦ StrongDual.toWeakDual (rSeq k)) atTop (𝓝 (StrongDual.toWeakDual r)) ∧
      (-r) ∉ convexNormalCone (solSet S 0) 0 := by
  intro S R φ α xSeq sSeq rSeq r
  have hS_eq : S = simFn 1 10 1 9 := funext fun x ↦ funext fun y ↦ by
    dsimp [S, simFn, simTerm]; simp only [Nat.cast_one, one_mul]
  have hs_eq (k : ℕ) : sSeq k = α k • ((10 : ℝ) • coordDual (k + 1) - coordDual 0) :=
    ContinuousLinearMap.ext fun v ↦ by simp [sSeq, coordDual, InnerProductSpace.toDual_apply_apply]
  have hr_eq (k : ℕ) : rSeq k = (-10 : ℝ) • coordDual (k + 1) + coordDual 0 :=
    ContinuousLinearMap.ext fun v ↦ by simp [rSeq, coordDual, InnerProductSpace.toDual_apply_apply]
  have hcond : CriticalPointRegCond L2 ℝ S R φ 2 := by rw [hS_eq]; exact normality_hcond
  have h0_sol : (0 : L2) ∈ solSet S 0 := by
    rw [hS_eq, mem_solSet_iff]; exact simFn_eq_zero_of_nonpos fun _ ↦ by simp
  have hneg_sol : (-lp.single 2 0 (1 : ℝ)) ∈ solSet S 0 := by
    rw [hS_eq, mem_solSet_iff]; exact simFn_eq_zero_of_nonpos fun _ ↦ by simp
  have hw := coordDual_tendsto_weak_zero
  have hr_w1 : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ L2) (rSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ L2) r)) := by
    simp_rw [hr_eq]; simpa [r, coordDual, map_add, map_smul, smul_zero, zero_add] using
      ((hw.1.comp (tendsto_add_atTop_nat 1)).const_smul (-10 : ℝ)).add
        (tendsto_const_nhds (x := toWeakSpace ℝ (StrongDual ℝ L2) (coordDual 0)))
  have hr_w2 : Tendsto (fun k ↦ StrongDual.toWeakDual (rSeq k)) atTop
      (𝓝 (StrongDual.toWeakDual r)) := by
    simp_rw [hr_eq]; simpa [r, coordDual, map_add, map_smul, smul_zero, zero_add] using
      ((hw.2.comp (tendsto_add_atTop_nat 1)).const_smul (-10 : ℝ)).add
        (tendsto_const_nhds (x := StrongDual.toWeakDual (coordDual 0)))
  have hval1 : (-r) (-lp.single 2 0 (1 : ℝ) - 0) = 1 := by
    simp [r, InnerProductSpace.toDual_apply_apply, inner_neg_right]
  refine ⟨hcond, h0_sol, hneg_sol, fun k ↦ by dsimp [α]; positivity,
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
    TauCeti.tendsto_toWeakSpace_lp_single_two.comp (tendsto_add_atTop_nat 1),
    fun k ↦ by rw [hS_eq, hs_eq k]; exact normality_hs_sub k,
    fun k ↦ by rw [hr_eq k]; exact normality_hr_sub k,
    fun k ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [hs_eq k, hr_eq k]; simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul]
      ring,
    hr_w1, hr_w2, by
      rw [mem_convexNormalCone_iff]; rintro ⟨_, hle⟩
      have hpos := hle (-lp.single 2 0 (1 : ℝ)) (by
        rw [hS_eq, mem_solSet_iff]; exact simFn_eq_zero_of_nonpos fun _ ↦ by simp)
      rw [hval1] at hpos; norm_num at hpos⟩

end NormalityErratum

/-! ### 3. Differentiable convergence (3)(b) discrepancy (Proposition 3.8) -/

section PropConvergenceWeakSeqContErratum

private noncomputable def posSq (u : ℝ) : ℝ := (max 0 u) ^ 2 / 2
private lemma half_max_sq_taylor (a d : ℝ) :
    |posSq (a + d) - posSq a - max 0 a * d| ≤ d ^ 2 / 2 := by
  dsimp [posSq]; rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt (a + d) 0 with had | had
  · rw [max_eq_left ha, max_eq_left had]; simpa using div_nonneg (sq_nonneg d) zero_le_two
  · rw [max_eq_left ha, max_eq_right had.le, abs_of_nonneg (by nlinarith)]
    nlinarith [show (a + d) ^ 2 ≤ d ^ 2 by nlinarith]
  · rw [max_eq_right ha.le, max_eq_left had, abs_le]; constructor <;> nlinarith [sq_nonneg (a + d)]
  · rw [max_eq_right ha.le, max_eq_right had.le]
    have heq : (a + d) ^ 2 / 2 - a ^ 2 / 2 - a * d = d ^ 2 / 2 := by ring
    rw [heq, abs_of_nonneg (by positivity)]
private lemma hasDerivAt_posSq (u : ℝ) : HasDerivAt posSq (max 0 u) u := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℝ ↦ posSq (u + h) - posSq u - h • max 0 u) =O[𝓝 0] (fun h : ℝ ↦ ‖h‖ ^ 2) :=
    Asymptotics.isBigO_of_le _ fun h ↦ by
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm, abs_of_nonneg (sq_nonneg h)] using
        (half_max_sq_taylor u h).trans (by nlinarith [sq_nonneg h])
  exact hO.trans_isLittleO isLittleO_norm_sq_nhds_zero
private noncomputable def bumpEta (t : ℝ) : ℝ :=
  1 - 16 * posSq t + 32 * posSq (t - 1 / 4) - 16 * posSq (t - 1 / 2)
private noncomputable def bumpEtaDeriv (t : ℝ) : ℝ :=
  -16 * max 0 t + 32 * max 0 (t - 1 / 4) - 16 * max 0 (t - 1 / 2)
private lemma bumpEta_bounds (t : ℝ) : 0 ≤ bumpEta t ∧ bumpEta t ≤ 1 ∧ |bumpEtaDeriv t| ≤ 4 := by
  dsimp [bumpEta, bumpEtaDeriv, posSq]; rcases le_or_gt t 0 with h0 | h0
  · rw [max_eq_left h0, max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  · rcases le_or_gt t (1 / 4) with h1 | h1
    · rw [max_eq_right h0.le, max_eq_left (by linarith), max_eq_left (by linarith)]
      exact ⟨by nlinarith, by nlinarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_or_gt t (1 / 2) with h2 | h2
      · rw [max_eq_right h0.le, max_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨by nlinarith [sq_nonneg (2 * t - 1)], by nlinarith,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [max_eq_right h0.le, max_eq_right (by linarith), max_eq_right (by linarith)]
        refine ⟨by nlinarith, by nlinarith, ?_⟩
        rw [show -16 * t + 32 * (t - 1 / 4) - 16 * (t - 1 / 2) = 0 by ring]; norm_num
private lemma hasDerivAt_bumpEta (t : ℝ) : HasDerivAt bumpEta (bumpEtaDeriv t) t := by
  have h1 := (hasDerivAt_posSq t).const_mul 16
  have h2 : HasDerivAt (fun s : ℝ ↦ 32 * posSq (s - 1 / 4)) (32 * (max 0 (t - 1 / 4) * 1)) t := by
    convert ((hasDerivAt_posSq (t - 1 / 4)).comp t
      ((hasDerivAt_id' t).sub_const (1 / 4))).const_mul 32 using 1; rfl
  have h3 : HasDerivAt (fun s : ℝ ↦ 16 * posSq (s - 1 / 2)) (16 * (max 0 (t - 1 / 2) * 1)) t := by
    convert ((hasDerivAt_posSq (t - 1 / 2)).comp t
      ((hasDerivAt_id' t).sub_const (1 / 2))).const_mul 16 using 1; rfl
  convert (((hasDerivAt_const t 1).fun_sub h1).fun_add h2).fun_sub h3 using 1
  · ext i; dsimp [bumpEta]
  · dsimp [bumpEtaDeriv]; ring
private noncomputable def bumpRho (s : ℝ) : ℝ :=
  -10 * posSq (s + 1) + 20 * posSq s - 10 * posSq (s - 1)
private noncomputable def bumpRhoDeriv (s : ℝ) : ℝ :=
  -10 * max 0 (s + 1) + 20 * max 0 s - 10 * max 0 (s - 1)
private lemma bumpRho_bounds (s : ℝ) : |bumpRho s| ≤ 10 ∧ |bumpRhoDeriv s| ≤ 10 := by
  dsimp [bumpRho, bumpRhoDeriv, posSq]; rcases le_or_gt s (-1) with h1 | h1
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; norm_num
  · rcases le_or_gt s 0 with h2 | h2
    · rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    · rcases le_or_gt s 1 with h3 | h3
      · rw [max_eq_right (by linarith), max_eq_right h2.le, max_eq_left (by linarith)]
        exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (s - 1)], by nlinarith⟩,
          abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [max_eq_right (by linarith), max_eq_right h2.le, max_eq_right (by linarith)]
        rw [show -10 * ((s + 1) ^ 2 / 2) + 20 * (s ^ 2 / 2) - 10 * ((s - 1) ^ 2 / 2) = -10 by ring,
          show -10 * (s + 1) + 20 * s - 10 * (s - 1) = 0 by ring]; norm_num
private lemma hasDerivAt_bumpRho (s : ℝ) : HasDerivAt bumpRho (bumpRhoDeriv s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -10 * posSq (u + 1)) (-10 * (max 0 (s + 1) * 1)) s := by
    convert ((hasDerivAt_posSq (s + 1)).comp s ((hasDerivAt_id' s).add_const 1)).const_mul (-10)
      using 1; rfl
  have h2 := (hasDerivAt_posSq s).const_mul 20
  have h3 : HasDerivAt (fun u : ℝ ↦ 10 * posSq (u - 1)) (10 * (max 0 (s - 1) * 1)) s := by
    convert ((hasDerivAt_posSq (s - 1)).comp s ((hasDerivAt_id' s).sub_const 1)).const_mul 10
      using 1; rfl
  convert (h1.fun_add h2).fun_sub h3 using 1
  · ext i; dsimp [bumpRho]
  · dsimp [bumpRhoDeriv]; ring
private lemma continuous_bumpEta : Continuous bumpEta :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_bumpEta t).continuousAt
private lemma continuous_bumpRho : Continuous bumpRho :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_bumpRho s).continuousAt
private noncomputable def bumpG (m : ℕ) (t : ℝ) : ℝ :=
  (1 / (m : ℝ) ^ 2) * bumpRho ((m : ℝ) ^ 2 * (t - 1))
private noncomputable def bumpGDeriv (m : ℕ) (t : ℝ) : ℝ := bumpRhoDeriv ((m : ℝ) ^ 2 * (t - 1))
private noncomputable def bumpA (k : ℕ) (x : L2) : ℝ := ∑ j ∈ Finset.range (k + 4), x j ^ 2
private noncomputable def bumpADeriv (k : ℕ) (x : L2) : StrongDual ℝ L2 :=
  ∑ j ∈ Finset.range (k + 4), (2 * x j) • coordDual j
private noncomputable def bumpTerm (k : ℕ) (x : L2) : ℝ :=
  bumpEta (bumpA k x) * bumpG (k + 4) (x (k + 4))
private noncomputable def bumpP1 (k : ℕ) (x : L2) : StrongDual ℝ L2 :=
  (bumpEtaDeriv (bumpA k x) * bumpG (k + 4) (x (k + 4))) • bumpADeriv k x
private noncomputable def bumpP2 (k : ℕ) (x : L2) : StrongDual ℝ L2 :=
  (bumpEta (bumpA k x) * bumpGDeriv (k + 4) (x (k + 4))) • coordDual (k + 4)
private lemma bumpG_bound (k : ℕ) (t : ℝ) :
    |bumpG (k + 4) t| ≤ 10 / ((k + 4 : ℕ) : ℝ) ^ 2 ∧ |bumpG (k + 4) t| ≤ 5 / 8 := by
  have hk4 : (16 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) ^ 2 := by
    have : (4 : ℝ) ≤ (k + 4 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
    nlinarith
  have h1 : |bumpG (k + 4) t| ≤ 10 / ((k + 4 : ℕ) : ℝ) ^ 2 := by
    rw [bumpG, abs_mul, abs_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (bumpRho_bounds _).1 (by positivity)
  exact ⟨h1, h1.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity) hk4).trans
    (by norm_num))⟩
private lemma hasFDerivAt_coordDual (j : ℕ) (x : L2) :
    HasFDerivAt (fun z : L2 ↦ z j) (coordDual j) x := by
  convert (coordDual j).hasFDerivAt; exact (coordDual_apply j _).symm
private lemma hasFDerivAt_bumpTerm (k : ℕ) (x : L2) :
    HasFDerivAt (bumpTerm k) (bumpP1 k x + bumpP2 k x) x := by
  have hA : HasFDerivAt (bumpA k) (bumpADeriv k x) x := HasFDerivAt.fun_sum fun j _ ↦
    HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ ↦ t ^ 2) x
      (by simpa using (hasDerivAt_id' (x j)).fun_pow 2) (hasFDerivAt_coordDual j x)
  have hm_ne : (((k + 4 : ℕ) : ℝ) ^ 2) ≠ 0 := by positivity
  have harg : HasDerivAt (fun s : ℝ ↦ ((k + 4 : ℕ) : ℝ) ^ 2 * (s - 1))
      (((k + 4 : ℕ) : ℝ) ^ 2) (x (k + 4)) := by
    simpa using ((hasDerivAt_id' (x (k + 4))).sub_const 1).const_mul (((k + 4 : ℕ) : ℝ) ^ 2)
  have hG : HasDerivAt (bumpG (k + 4)) (bumpGDeriv (k + 4) (x (k + 4))) (x (k + 4)) := by
    convert ((hasDerivAt_bumpRho _).comp (x (k + 4)) harg).const_mul
      (1 / ((k + 4 : ℕ) : ℝ) ^ 2) using 1
    · ext s; simp [bumpG]
    · simp only [bumpGDeriv, Nat.cast_add, Nat.cast_ofNat]; field_simp [hm_ne]
  have h1 := (hasDerivAt_bumpEta (bumpA k x)).comp_hasFDerivAt x hA
  have h2 :=
    HasDerivAt.comp_hasFDerivAt (h₂ := bumpG (k + 4)) x hG (hasFDerivAt_coordDual (k + 4) x)
  convert h1.fun_mul h2 using 1
  · rfl
  · exact ContinuousLinearMap.ext fun v ↦ by
      simp only [bumpP1, bumpP2, add_apply, smul_apply, smul_eq_mul, Function.comp_def]; ring
private lemma bump_vanish_of_lt_or_ge {k : ℕ} {x : L2}
    (h : x (k + 4) < 3 / 4 ∨ 1 / 2 ≤ bumpA k x) :
    bumpTerm k x = 0 ∧ bumpP1 k x = 0 ∧ bumpP2 k x = 0 := by
  rcases h with hx | hA
  · have hm : (16 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ (k + 4 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
      nlinarith
    have harg : ((k + 4 : ℕ) : ℝ) ^ 2 * (x (k + 4) - 1) ≤ 0 := by nlinarith
    have harg0 : ((k + 4 : ℕ) : ℝ) ^ 2 * (x (k + 4) - 1) + 1 ≤ 0 := by nlinarith
    have harg1 : ((k + 4 : ℕ) : ℝ) ^ 2 * (x (k + 4) - 1) - 1 ≤ 0 := by linarith
    have hg : bumpG (k + 4) (x (k + 4)) = 0 := by
      dsimp [bumpG, bumpRho, posSq]
      rw [max_eq_left harg0, max_eq_left harg, max_eq_left harg1]; norm_num
    have hgd : bumpGDeriv (k + 4) (x (k + 4)) = 0 := by
      dsimp [bumpGDeriv, bumpRhoDeriv]
      rw [max_eq_left harg0, max_eq_left harg, max_eq_left harg1]; norm_num
    simp only [bumpTerm, bumpP1, bumpP2, hg, hgd, mul_zero, zero_smul, and_self]
  · have he : bumpEta (bumpA k x) = 0 := by
      simp only [bumpEta, posSq, max_eq_right (by linarith : 0 ≤ bumpA k x),
        max_eq_right (by linarith : 0 ≤ bumpA k x - 1 / 4),
        max_eq_right (by linarith : 0 ≤ bumpA k x - 1 / 2)]; ring
    have hed : bumpEtaDeriv (bumpA k x) = 0 := by
      simp only [bumpEtaDeriv, max_eq_right (by linarith : 0 ≤ bumpA k x),
        max_eq_right (by linarith : 0 ≤ bumpA k x - 1 / 4),
        max_eq_right (by linarith : 0 ≤ bumpA k x - 1 / 2)]; ring
    simp only [bumpTerm, bumpP1, bumpP2, he, hed, zero_mul, zero_smul, and_self]
private lemma bump_atMostOne_of_support {x : L2} {P : ℕ → Prop}
    (hP : ∀ k, P k → 3 / 4 ≤ x (k + 4) ∧ bumpA k x < 1 / 2) :
    ∀ k₁ k₂, P k₁ → P k₂ → k₁ = k₂ := by
  intro k₁ k₂ h1 h2; rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have hA : 9 / 16 ≤ bumpA k₂ x := (show (9 / 16 : ℝ) ≤ x (k₁ + 4) ^ 2 by
      nlinarith [(hP k₁ h1).1]).trans (Finset.single_le_sum (f := fun j ↦ x j ^ 2)
      (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_range.mpr (by omega)))
    linarith [(hP k₂ h2).2]
  · rfl
  · have hA : 9 / 16 ≤ bumpA k₁ x := (show (9 / 16 : ℝ) ≤ x (k₂ + 4) ^ 2 by
      nlinarith [(hP k₂ h2).1]).trans (Finset.single_le_sum (f := fun j ↦ x j ^ 2)
      (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_range.mpr (by omega)))
    linarith [(hP k₁ h1).2]
private lemma exists_nat_tail_bump_zero (x : L2) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ y ∈ Metric.ball x (1 / 4),
      bumpTerm k y = 0 ∧ bumpP1 k y = 0 ∧ bumpP2 k y = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((abs_coord_tendsto_zero x).eventually (Iio_mem_nhds
    (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨N, fun k hk y hy ↦ ?_⟩
  have hx : |x (k + 4)| < 1 / 2 := mem_Iio.mp (hN (k + 4) (by omega))
  have hyx : |y (k + 4) - x (k + 4)| < 1 / 4 := by
    simpa using (abs_coord_le_norm (y - x) (k + 4)).trans_lt
      (by simpa [dist_eq_norm] using Metric.mem_ball.mp hy)
  exact bump_vanish_of_lt_or_ge (Or.inl (by
    linarith [le_abs_self (x (k + 4)), le_abs_self (y (k + 4) - x (k + 4)),
      show y (k + 4) = x (k + 4) + (y (k + 4) - x (k + 4)) by ring]))
private noncomputable def errReg (x : L2) : ℝ :=
  1 + (x 0 + 1) ^ 2 + (∑' i : ℕ, if i = 0 then 0 else x i ^ 2) + ∑' k : ℕ, bumpTerm k x
private noncomputable def errRegDeriv (x : L2) : StrongDual ℝ L2 :=
  2 • coordDual 0 + 2 • InnerProductSpace.toDual ℝ L2 x +
    ((∑' k : ℕ, bumpP1 k x) + ∑' k : ℕ, bumpP2 k x)
private lemma errReg_eq_quad_add_bump (x : L2) :
    errReg x = (2 + 2 * x 0 + ‖x‖ ^ 2) + ∑' k : ℕ, bumpTerm k x := by
  have hsplit : x 0 ^ 2 + (∑' i : ℕ, if i = 0 then 0 else x i ^ 2) = ‖x‖ ^ 2 := by
    rw [norm_sq_eq_tsum_sq]
    simpa [eq_comm] using ((summable_sq_coord x).tsum_eq_add_tsum_ite 0).symm
  dsimp [errReg]; linear_combination hsplit
private lemma hasFDerivAt_errReg (x : L2) : HasFDerivAt errReg (errRegDeriv x) x := by
  have h0 : HasFDerivAt (fun z : L2 ↦ 2 + 2 * z 0) (2 • coordDual 0) x :=
    ((hasFDerivAt_const (2 : ℝ) x).fun_add ((hasFDerivAt_coordDual 0 x).const_mul 2)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have hn : HasFDerivAt (fun z : L2 ↦ ‖z‖ ^ 2) (2 • InnerProductSpace.toDual ℝ L2 x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ rfl)
  obtain ⟨K, hK⟩ := exists_nat_tail_bump_zero x
  have hfin := HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.range K) ↦ hasFDerivAt_bumpTerm k x
  have hev : (fun z : L2 ↦ ∑' k : ℕ, bumpTerm k z) =ᶠ[𝓝 x]
      (fun z : L2 ↦ ∑ k ∈ Finset.range K, bumpTerm k z) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with z hz
    exact tsum_eq_sum fun k hk ↦ (hK k (not_lt.mp (Finset.mem_range.not.mp hk)) z hz).1
  have hsum_d : (∑' k : ℕ, bumpP1 k x) + ∑' k : ℕ, bumpP2 k x =
      ∑ k ∈ Finset.range K, (bumpP1 k x + bumpP2 k x) := by
    rw [Finset.sum_add_distrib, tsum_eq_sum fun k hk ↦ (hK k (not_lt.mp
      (Finset.mem_range.not.mp hk)) x (Metric.mem_ball_self (by norm_num))).2.1,
      tsum_eq_sum fun k hk ↦ (hK k (not_lt.mp (Finset.mem_range.not.mp hk)) x
        (Metric.mem_ball_self (by norm_num))).2.2]
  have heq : (fun z : L2 ↦ (2 + 2 * z 0 + ‖z‖ ^ 2) + ∑' k : ℕ, bumpTerm k z) = errReg :=
    funext fun z ↦ (errReg_eq_quad_add_bump z).symm
  rw [← heq]; exact (h0.fun_add hn).fun_add (hsum_d ▸ hfin.congr_of_eventuallyEq hev)
private lemma norm_bumpP1_le (k : ℕ) (x : L2) : ‖bumpP1 k x‖ ≤ 80 / ((k + 4 : ℕ) : ℝ) ^ 2 := by
  by_cases hA : bumpA k x ≤ 1 / 2
  · have hAnorm : ‖bumpADeriv k x‖ ≤ 2 :=
      ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ by
        have hev : bumpADeriv k x v = ∑ j ∈ Finset.range (k + 4), 2 * (x j * v j) := by
          simp only [bumpADeriv, sum_apply, smul_apply, coordDual_apply, smul_eq_mul, mul_assoc]
        rw [hev, Real.norm_eq_abs, ← Finset.mul_sum, abs_mul, abs_of_pos two_pos]
        have hprod : (∑ j ∈ Finset.range (k + 4), x j * v j) ^ 2 ≤ ‖v‖ ^ 2 :=
          (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul (hA.trans (by norm_num))
            (sum_sq_finset_le_norm_sq _ v) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            zero_le_one) |>.trans (by rw [one_mul])
        have habs : |∑ j ∈ Finset.range (k + 4), x j * v j| ≤ ‖v‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg v)]; exact Real.sqrt_le_sqrt hprod
        linarith
    rw [bumpP1, norm_smul, Real.norm_eq_abs, abs_mul]
    calc |bumpEtaDeriv _| * |bumpG _ _| * ‖bumpADeriv k x‖
        ≤ 4 * (10 / ((k + 4 : ℕ) : ℝ) ^ 2) * 2 := by
          gcongr
          · exact (bumpEta_bounds _).2.2
          · exact (bumpG_bound k _).1
      _ = 80 / ((k + 4 : ℕ) : ℝ) ^ 2 := by ring
  · rw [(bump_vanish_of_lt_or_ge (Or.inr (le_of_not_ge hA))).2.1, norm_zero]; positivity
private lemma summable_bumpP2 (y : L2) : Summable (fun k : ℕ ↦ bumpP2 k y) := by
  by_cases hne : ∃ k, bumpP2 k y ≠ 0
  · obtain ⟨k₀, hk₀⟩ := hne
    have h1 := bump_atMostOne_of_support (x := y) (P := fun k ↦ bumpP2 k y ≠ 0) fun k hk ↦
      by_contra fun hc ↦ hk (by
        rw [not_and_or, not_le, not_lt] at hc; exact (bump_vanish_of_lt_or_ge hc).2.2)
    exact summable_of_ne_finset_zero (s := {k₀}) fun k hk ↦
      by_contra fun hne' ↦ hk (by simp [h1 k k₀ hne' hk₀])
  · push Not at hne; simp [hne, summable_zero]
private lemma abs_tsum_bumpTerm_le (x : L2) : |∑' k : ℕ, bumpTerm k x| ≤ 5 / 8 := by
  rw [← Real.norm_eq_abs]; exact norm_tsum_of_atMostOne (B := 5 / 8) (by norm_num)
    (bump_atMostOne_of_support fun k hk ↦ by_contra fun hc ↦ hk (by
      rw [not_and_or, not_le, not_lt] at hc; exact (bump_vanish_of_lt_or_ge hc).1)) fun k ↦ by
    have he := bumpEta_bounds (bumpA k x); rw [Real.norm_eq_abs, bumpTerm, abs_mul]
    calc |bumpEta _| * |bumpG _ _| ≤ 1 * (5 / 8) := mul_le_mul
          (abs_le.mpr ⟨by linarith, he.2.1⟩) (bumpG_bound k _).2 (abs_nonneg _) zero_le_one
      _ = 5 / 8 := one_mul _
private lemma errReg_nonneg (x : L2) : 0 ≤ errReg x := by
  rw [errReg_eq_quad_add_bump]
  have hsq : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_norm x 0) 2
  linarith [neg_abs_le (∑' k : ℕ, bumpTerm k x), abs_tsum_bumpTerm_le x, sq_nonneg (x 0 + 1)]
private lemma errReg_relSubdiff (x : L2) : errRegDeriv x ∈ relSubdiff errReg (fun _ ↦ 200) x := by
  have hp1_norm : ‖∑' k : ℕ, bumpP1 k x‖ ≤ 5 :=
    norm_tsum_of_atMostOne (by norm_num) (bump_atMostOne_of_support fun k hk ↦ by_contra fun hc ↦
      hk (by rw [not_and_or, not_le, not_lt] at hc; exact (bump_vanish_of_lt_or_ge hc).2.1))
      fun k ↦ (norm_bumpP1_le k x).trans <| by
        have hk4 : (16 : ℝ) ≤ ((k + 4 : ℕ) : ℝ) ^ 2 := by
          have : (4 : ℝ) ≤ (k + 4 : ℕ) := by exact_mod_cast (by omega : 4 ≤ k + 4)
          nlinarith
        exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hk4).trans (by norm_num)
  have hp2_norm : ‖∑' k : ℕ, bumpP2 k x‖ ≤ 10 :=
    norm_tsum_of_atMostOne (by norm_num) (bump_atMostOne_of_support fun k hk ↦ by_contra fun hc ↦
      hk (by rw [not_and_or, not_le, not_lt] at hc; exact (bump_vanish_of_lt_or_ge hc).2.2))
      fun k ↦ by
        rw [bumpP2, norm_smul, Real.norm_eq_abs, abs_mul]
        calc |bumpEta _| * |bumpGDeriv _ _| * ‖coordDual (k + 4)‖ ≤ 1 * 10 * 1 := by
              gcongr
              · exact abs_le.mpr ⟨by linarith [(bumpEta_bounds (bumpA k x)).1],
                  (bumpEta_bounds _).2.1⟩
              · exact (bumpRho_bounds _).2
              · exact norm_coordDual_le _
          _ = 10 := by norm_num
  rw [mem_relSubdiff_iff]; intro u
  have hQ : (2 + 2 * x 0 + ‖x‖ ^ 2) +
      (2 • coordDual 0 + 2 • InnerProductSpace.toDual ℝ L2 x) (u - x) =
      (2 + 2 * u 0 + ‖u‖ ^ 2) - ‖u - x‖ ^ 2 := by
    have hnorm : ‖u‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, u - x⟫_ℝ + ‖u - x‖ ^ 2 := by
      have heq : u = x + (u - x) := by abel
      conv_lhs => rw [heq, norm_add_sq_real]
    simp only [add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, coordDual_apply,
      InnerProductSpace.toDual_apply_apply, lp.coeFn_sub, Pi.sub_apply]; linarith
  have hB_eval : ((∑' k : ℕ, bumpP1 k x) + ∑' k : ℕ, bumpP2 k x) (u - x) ≤ 15 * ‖u - x‖ :=
    (le_abs_self _).trans ((((∑' k : ℕ, bumpP1 k x) + ∑' k : ℕ, bumpP2 k x).le_opNorm
      (u - x)).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith))
        (norm_nonneg _)))
  have hquad : 15 * ‖u - x‖ - ‖u - x‖ ^ 2 ≤ 57 := by nlinarith [sq_nonneg (‖u - x‖ - 15 / 2)]
  rw [errReg_eq_quad_add_bump x, errReg_eq_quad_add_bump u]
  have hD : errRegDeriv x (u - x) =
      (2 • coordDual 0 + 2 • InnerProductSpace.toDual ℝ L2 x) (u - x) +
      ((∑' k : ℕ, bumpP1 k x) + ∑' k : ℕ, bumpP2 k x) (u - x) := rfl
  linarith [le_abs_self (∑' k : ℕ, bumpTerm k x), neg_abs_le (∑' k : ℕ, bumpTerm k u),
    abs_tsum_bumpTerm_le x, abs_tsum_bumpTerm_le u]
private lemma errReg_weakSeqLsc :
    TauCeti.IsWeakSeqLowerSemicontinuous (fun x ↦ (errReg x : EReal)) := by
  rw [TauCeti.isWeakSeqLowerSemicontinuous_iff]; intro x u hu
  have hquad_lsc : ((2 + 2 * x 0 + ‖x‖ ^ 2 : ℝ) : EReal) ≤
      liminf (fun n ↦ ((2 + 2 * u n 0 + ‖u n‖ ^ 2 : ℝ) : EReal)) atTop := by
    have h0 : Tendsto (fun n ↦ ((2 + 2 * u n 0 : ℝ) : EReal)) atTop
        (𝓝 ((2 + 2 * x 0 : ℝ) : EReal)) := (continuous_coe_real_ereal.tendsto _).comp
      (tendsto_const_nhds.add ((coordDual_tendsto_of_tendsto_toWeakSpace hu 0).const_mul 2))
    have hn : (‖x‖ ^ 2 : EReal) ≤ liminf (fun n ↦ ((‖u n‖ ^ 2 : ℝ) : EReal)) atTop := by
      simpa [Real.rpow_two] using TauCeti.isWeakSeqLowerSemicontinuous_iff.mp
        (TauCeti.isWeakSeqLowerSemicontinuous_rpow_norm (E := L2) (by norm_num : (1 : ℝ) ≤ 2)) hu
    have heq : (fun n ↦ ((2 + 2 * u n 0 : ℝ) : EReal)) + (fun n ↦ ((‖u n‖ ^ 2 : ℝ) : EReal)) =
        fun n ↦ ((2 + 2 * u n 0 + ‖u n‖ ^ 2 : ℝ) : EReal) :=
      funext fun n ↦ by simp [EReal.coe_add]
    have hsum := (add_le_add h0.liminf_eq.ge hn).trans EReal.le_liminf_add
    rw [heq] at hsum; simpa [EReal.coe_add] using hsum
  have hbump_lim :
      Tendsto (fun n ↦ ∑' k : ℕ, bumpTerm k (u n)) atTop (𝓝 (∑' k : ℕ, bumpTerm k x)) := by
    refine tendsto_tsum_of_dominated_convergence
      (by simpa [one_div_mul_eq_div] using (summable_inv_add_pow 4 2 (by norm_num)).mul_left 10)
      (fun k ↦ ?_) (Eventually.of_forall fun n k ↦ by
        have he := bumpEta_bounds (bumpA k (u n)); rw [Real.norm_eq_abs, bumpTerm, abs_mul]
        calc |bumpEta _| * |bumpG _ _| ≤ 1 * (10 / ((k + 4 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul (abs_le.mpr ⟨by linarith, he.2.1⟩) (bumpG_bound k _).1
                (abs_nonneg _) zero_le_one
          _ = 10 * (((k : ℝ) + 4) ^ 2)⁻¹ := by
            simp only [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv, one_mul])
    have hA := tendsto_finsetSum (Finset.range (k + 4))
      fun j _ ↦ (coordDual_tendsto_of_tendsto_toWeakSpace hu j).pow 2
    have hg : Continuous (bumpG (k + 4)) := continuous_const.mul
      (continuous_bumpRho.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    exact (continuous_bumpEta.continuousAt.tendsto.comp hA).mul
      (hg.continuousAt.tendsto.comp (coordDual_tendsto_of_tendsto_toWeakSpace hu (k + 4)))
  have hbump_ereal : Tendsto (fun n ↦ ((∑' k : ℕ, bumpTerm k (u n) : ℝ) : EReal)) atTop
      (𝓝 ((∑' k : ℕ, bumpTerm k x : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hbump_lim
  have heq : (fun n ↦ ((2 + 2 * u n 0 + ‖u n‖ ^ 2 : ℝ) : EReal)) +
      (fun n ↦ ((∑' k : ℕ, bumpTerm k (u n) : ℝ) : EReal)) =
      fun n ↦ (errReg (u n) : EReal) :=
    funext fun n ↦ by simp [errReg_eq_quad_add_bump, EReal.coe_add]
  have htot := (add_le_add hquad_lsc hbump_ereal.liminf_eq.ge).trans EReal.le_liminf_add
  rw [heq] at htot; simpa [errReg_eq_quad_add_bump, EReal.coe_add] using htot
private lemma errRegDeriv_weakSeqCont :
    ∀ ⦃x₀ : L2⦄ ⦃xs : ℕ → L2⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ L2 (xs n)) atTop (𝓝 (toWeakSpace ℝ L2 x₀)) →
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ L2) (errRegDeriv (xs n))) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ L2) (errRegDeriv x₀))) ∧
      Tendsto (fun n ↦ StrongDual.toWeakDual (errRegDeriv (xs n))) atTop
        (𝓝 (StrongDual.toWeakDual (errRegDeriv x₀))) := by
  intro x₀ xs hxs
  have hed : Continuous bumpEtaDeriv := by unfold bumpEtaDeriv; fun_prop
  have hp1_lim : Tendsto (fun n ↦ ∑' k : ℕ, bumpP1 k (xs n)) atTop (𝓝 (∑' k : ℕ, bumpP1 k x₀)) := by
    refine tendsto_tsum_of_dominated_convergence
      (by simpa [one_div_mul_eq_div] using (summable_inv_add_pow 4 2 (by norm_num)).mul_left 80)
      (fun k ↦ ?_) (Eventually.of_forall fun n k ↦ by
        simpa [Nat.cast_add, Nat.cast_ofNat, div_eq_mul_inv] using norm_bumpP1_le k (xs n))
    have hA := tendsto_finsetSum (Finset.range (k + 4))
      fun j _ ↦ (coordDual_tendsto_of_tendsto_toWeakSpace hxs j).pow 2
    have hg : Continuous (bumpG (k + 4)) := continuous_const.mul
      (continuous_bumpRho.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    have hAd : Tendsto (fun n ↦ bumpADeriv k (xs n)) atTop (𝓝 (bumpADeriv k x₀)) :=
      tendsto_finsetSum _ fun j _ ↦
        ((coordDual_tendsto_of_tendsto_toWeakSpace hxs j).const_mul 2).smul tendsto_const_nhds
    exact ((hed.continuousAt.tendsto.comp hA).mul (hg.continuousAt.tendsto.comp
      (coordDual_tendsto_of_tendsto_toWeakSpace hxs (k + 4)))).smul hAd
  have heval (v : L2) : Tendsto (fun n ↦ errRegDeriv (xs n) v) atTop (𝓝 (errRegDeriv x₀ v)) := by
    have hquad : Tendsto (fun n ↦ (2 • coordDual 0 + 2 • InnerProductSpace.toDual ℝ L2 (xs n)) v)
        atTop (𝓝 ((2 • coordDual 0 + 2 • InnerProductSpace.toDual ℝ L2 x₀) v)) := by
      have hi : Tendsto (fun n ↦ ⟪xs n, v⟫_ℝ) atTop (𝓝 ⟪x₀, v⟫_ℝ) := by
        simpa [real_inner_comm] using TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxs
          (InnerProductSpace.toDual ℝ L2 v)
      simpa [coordDual_apply] using tendsto_const_nhds.add (hi.const_mul 2)
    have hp1_v := ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hp1_lim
    have hp2_v : Tendsto (fun n ↦ (∑' k : ℕ, bumpP2 k (xs n)) v) atTop
        (𝓝 ((∑' k : ℕ, bumpP2 k x₀) v)) := by
      have happ (y : L2) : (∑' k : ℕ, bumpP2 k y) v = ∑' k : ℕ, bumpP2 k y v :=
        (ContinuousLinearMap.apply ℝ ℝ v).map_tsum (summable_bumpP2 y)
      simp_rw [happ]; obtain ⟨K₀, hK₀⟩ := exists_nat_tail_bump_zero x₀
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (((abs_coord_tendsto_zero v).comp
        (tendsto_add_atTop_nat 4)).eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / 30)))
      let K : ℕ := max K₀ K₁
      have hcont (k : ℕ) : Tendsto (fun n ↦ bumpP2 k (xs n) v) atTop (𝓝 (bumpP2 k x₀ v)) := by
        have hA := tendsto_finsetSum (Finset.range (k + 4))
          fun j _ ↦ (coordDual_tendsto_of_tendsto_toWeakSpace hxs j).pow 2
        have hgd : Continuous (bumpGDeriv (k + 4)) := by
          change Continuous (fun t ↦ bumpRhoDeriv (((k + 4 : ℕ) : ℝ) ^ 2 * (t - 1)))
          unfold bumpRhoDeriv; fun_prop
        simpa [bumpP2, bumpA, coordDual_apply] using ((continuous_bumpEta.continuousAt.tendsto.comp
          hA).mul (hgd.continuousAt.tendsto.comp
            (coordDual_tendsto_of_tendsto_toWeakSpace hxs (k + 4)))).mul_const (v (k + 4))
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        (tendsto_finsetSum _ fun k (_ : k ∈ Finset.range K) ↦ hcont k) (ε / 3) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      have htail : |∑' k : ℕ, bumpP2 (k + K) (xs n) v| ≤ ε / 3 := by
        rw [← Real.norm_eq_abs]; exact norm_tsum_of_atMostOne (B := ε / 3) (by positivity)
          (fun i j hi hj ↦ by
            have h1 := bump_atMostOne_of_support (x := xs n) (P := fun k ↦ bumpP2 k (xs n) v ≠ 0)
              fun k hk ↦ by_contra fun hc ↦ hk (by
                rw [not_and_or, not_le, not_lt] at hc; rw [(bump_vanish_of_lt_or_ge hc).2.2]; simp)
            exact Nat.add_right_cancel (h1 (i + K) (j + K) hi hj)) fun i ↦ by
          have he2 : bumpP2 (i + K) (xs n) v = (bumpEta (bumpA (i + K) (xs n)) *
              bumpGDeriv (i + K + 4) (xs n (i + K + 4))) * v (i + K + 4) := by
            simp [bumpP2, coordDual_apply]
          have hb : |bumpP2 (i + K) (xs n) v| ≤ 10 * |v (i + K + 4)| := by
            rw [he2, abs_mul, abs_mul]
            calc |bumpEta _| * |bumpGDeriv _ _| * |v (i + K + 4)| ≤ 1 * 10 * |v (i + K + 4)| := by
                  gcongr
                  · exact abs_le.mpr ⟨by linarith [(bumpEta_bounds (bumpA (i + K) (xs n))).1],
                      (bumpEta_bounds _).2.1⟩
                  · exact (bumpRho_bounds _).2
              _ = 10 * |v (i + K + 4)| := by ring
          have hv := mem_Iio.mp (hK₁ (i + K) (le_add_of_nonneg_of_le (Nat.zero_le _)
            (le_max_right K₀ K₁)))
          dsimp only [Function.comp_def] at hv; rw [Real.norm_eq_abs]; linarith
      have hsplit_n :=
        ((ContinuousLinearMap.apply ℝ ℝ v).summable (summable_bumpP2 (xs n))).sum_add_tsum_nat_add K
      simp only [ContinuousLinearMap.apply_apply] at hsplit_n
      have hx_sum : ∑' k : ℕ, bumpP2 k x₀ v = ∑ k ∈ Finset.range K, bumpP2 k x₀ v :=
        tsum_eq_sum fun k hk ↦ by
          rw [(hK₀ k ((le_max_left K₀ K₁).trans (not_lt.mp (Finset.mem_range.not.mp hk))) x₀
            (Metric.mem_ball_self (by norm_num))).2.2]; simp
      rw [Real.dist_eq, ← hsplit_n, hx_sum]
      have hfin := hN n hn; rw [Real.dist_eq] at hfin
      have htri := abs_add_le
        (∑ k ∈ Finset.range K, bumpP2 k (xs n) v - ∑ k ∈ Finset.range K, bumpP2 k x₀ v)
        (∑' k : ℕ, bumpP2 (k + K) (xs n) v)
      have heq : (∑ k ∈ Finset.range K, bumpP2 k (xs n) v) +
          (∑' k : ℕ, bumpP2 (k + K) (xs n) v) - ∑ k ∈ Finset.range K, bumpP2 k x₀ v =
          (∑ k ∈ Finset.range K, bumpP2 k (xs n) v - ∑ k ∈ Finset.range K, bumpP2 k x₀ v) +
          ∑' k : ℕ, bumpP2 (k + K) (xs n) v := by ring
      rw [heq]; linarith
    simpa [errRegDeriv] using hquad.add (hp1_v.add hp2_v)
  constructor
  · rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]; intro Φ
    obtain ⟨v, rfl⟩ := TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace Φ
    exact heval v
  · rw [tendsto_iff_forall_eval_tendsto_topDualPairing]; exact heval
private noncomputable def errSimDeriv (x : L2) : StrongDual ℝ L2 :=
  ∑' k : ℕ, ((1 / ((k : ℝ) + 4) ^ 4) * max 0 (8 * x (k + 4) - 2 * x 0 - 7)) •
    ((8 : ℝ) • coordDual (k + 4) - (2 : ℝ) • coordDual 0)
private lemma errSimTerm_norm_le (x : L2) {B : ℝ} (hx : ‖x‖ ≤ B) (k : ℕ) :
    ‖((1 / ((k : ℝ) + 4) ^ 4) * max 0 (8 * x (k + 4) - 2 * x 0 - 7)) •
      ((8 : ℝ) • coordDual (k + 4) - (2 : ℝ) • coordDual 0)‖ ≤
      (10 * (10 * B + 7)) * (1 / ((k : ℝ) + 4) ^ 4) := by
  have h10 : 0 ≤ 10 * B + 7 := by linarith [norm_nonneg x, hx]
  have h1 : |8 * x (k + 4) - 2 * x 0 - 7| ≤ 10 * B + 7 := by
    calc |8 * x (k + 4) - 2 * x 0 - 7| ≤ 8 * |x (k + 4)| + 2 * |x 0| + 7 := by
          linarith [abs_sub (8 * x (k + 4) - 2 * x 0) 7, abs_sub (8 * x (k + 4)) (2 * x 0),
            abs_of_pos (by norm_num : (0 : ℝ) < 7),
            show |8 * x (k + 4)| = 8 * |x (k + 4)| by rw [abs_mul, abs_of_pos (by norm_num)],
            show |2 * x 0| = 2 * |x 0| by rw [abs_mul, abs_of_pos two_pos]]
      _ ≤ 8 * B + 2 * B + 7 := by gcongr <;> exact (abs_coord_le_norm x _).trans hx
      _ = 10 * B + 7 := by ring
  have hmax : max 0 (8 * x (k + 4) - 2 * x 0 - 7) ≤ 10 * B + 7 :=
    max_le h10 ((le_abs_self _).trans h1)
  have hclm : ‖(8 : ℝ) • coordDual (k + 4) - (2 : ℝ) • coordDual 0‖ ≤ 10 :=
    (norm_sub_le _ _).trans <| by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8),
        Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      linarith [norm_coordDual_le (k + 4), norm_coordDual_le 0]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (le_max_left _ _))]
  calc (1 / ((k : ℝ) + 4) ^ 4) * max 0 (8 * x (k + 4) - 2 * x 0 - 7) *
        ‖(8 : ℝ) • coordDual (k + 4) - (2 : ℝ) • coordDual 0‖
      ≤ (1 / ((k : ℝ) + 4) ^ 4) * (10 * B + 7) * 10 := by gcongr
    _ = (10 * (10 * B + 7)) * (1 / ((k : ℝ) + 4) ^ 4) := by ring
private lemma summable_errSimDeriv (x : L2) :
    Summable (fun k : ℕ ↦ ((1 / ((k : ℝ) + 4) ^ 4) * max 0 (8 * x (k + 4) - 2 * x 0 - 7)) •
      ((8 : ℝ) • coordDual (k + 4) - (2 : ℝ) • coordDual 0)) :=
  Summable.of_norm_bounded ((summable_inv_add_pow 4 4 (by norm_num)).mul_left
    (10 * (10 * ‖x‖ + 7))) fun k ↦ errSimTerm_norm_le x le_rfl k
private lemma errSim_hasFDerivAt (x : L2) (y : ℝ) :
    HasFDerivAt (fun z ↦ simFn 4 8 2 7 z y) (errSimDeriv x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := 50 * ∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 4) ^ 4
  have hbound (h : L2) :
      ‖simFn 4 8 2 7 (x + h) y - simFn 4 8 2 7 x y - errSimDeriv x h‖ ≤ C * ‖h‖ ^ 2 := by
    let dT (k : ℕ) := (1 / ((k : ℝ) + 4) ^ 4 * max 0 (8 * x (k + 4) - 2 * x 0 - 7)) *
      (8 * h (k + 4) - 2 * h 0)
    have h_apply : errSimDeriv x h = ∑' k : ℕ, dT k := by
      simpa [errSimDeriv, dT, coordDual_apply, smul_eq_mul] using
        (ContinuousLinearMap.apply ℝ ℝ h).map_tsum (summable_errSimDeriv x)
    have hs1 := summable_simTerm 4 8 2 7 (x + h); have hs2 := summable_simTerm 4 8 2 7 x
    have hs3 : Summable dT := by
      simpa [dT, coordDual_apply, smul_eq_mul] using
        (ContinuousLinearMap.apply ℝ ℝ h).summable (summable_errSimDeriv x)
    have hdiff : simFn 4 8 2 7 (x + h) y - simFn 4 8 2 7 x y - errSimDeriv x h =
        ∑' k : ℕ, (simTerm 4 8 2 7 k (x + h) - simTerm 4 8 2 7 k x - dT k) := by
      dsimp [simFn]; rw [h_apply]
      have heq : (∑' k : ℕ, simTerm 4 8 2 7 k (x + h)) + y ^ 2 -
          ((∑' k : ℕ, simTerm 4 8 2 7 k x) + y ^ 2) - ∑' k : ℕ, dT k =
          (∑' k : ℕ, simTerm 4 8 2 7 k (x + h)) - (∑' k : ℕ, simTerm 4 8 2 7 k x) -
          ∑' k : ℕ, dT k := by ring
      rw [heq, ← hs1.tsum_sub hs2, ← (hs1.sub hs2).tsum_sub hs3]
    have hterm_le (k : ℕ) : |simTerm 4 8 2 7 k (x + h) - simTerm 4 8 2 7 k x - dT k| ≤
        (50 * ‖h‖ ^ 2) * (1 / ((k : ℝ) + 4) ^ 4) := by
      set a : ℝ := 8 * x (k + 4) - 2 * x 0 - 7; set d : ℝ := 8 * h (k + 4) - 2 * h 0
      have had : 8 * (x (k + 4) + h (k + 4)) - 2 * (x 0 + h 0) - 7 = a + d := by
        dsimp [a, d]; ring
      have heq : simTerm 4 8 2 7 k (x + h) - simTerm 4 8 2 7 k x - dT k =
          (1 / ((k : ℝ) + 4) ^ 4) * (posSq (a + d) - posSq a - max 0 a * d) := by
        simp only [simTerm, dT, lp.coeFn_add, Pi.add_apply, Nat.cast_ofNat]
        rw [had]; dsimp [posSq, a, d]; field_simp
      have hd_abs : |d| ≤ 10 * ‖h‖ := by
        calc |8 * h (k + 4) - 2 * h 0| ≤ 8 * |h (k + 4)| + 2 * |h 0| := by
              simpa [abs_mul] using abs_sub (8 * h (k + 4)) (2 * h 0)
          _ ≤ 8 * ‖h‖ + 2 * ‖h‖ := by gcongr <;> exact abs_coord_le_norm h _
          _ = 10 * ‖h‖ := by ring
      have hd_sq : d ^ 2 / 2 ≤ 50 * ‖h‖ ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hd_abs 2; rw [sq_abs] at this; linarith
      rw [heq, abs_mul, abs_of_nonneg (by positivity)]
      calc (1 / ((k : ℝ) + 4) ^ 4) * |posSq (a + d) - posSq a - max 0 a * d|
          ≤ (1 / ((k : ℝ) + 4) ^ 4) * (d ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (half_max_sq_taylor a d) (by positivity)
        _ ≤ (1 / ((k : ℝ) + 4) ^ 4) * (50 * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hd_sq (by positivity)
        _ = (50 * ‖h‖ ^ 2) * (1 / ((k : ℝ) + 4) ^ 4) := by ring
    have hsum_err := (summable_inv_add_pow 4 4 (by norm_num)).mul_left (50 * ‖h‖ ^ 2)
    have hs_norm : Summable (fun k ↦ ‖simTerm 4 8 2 7 k (x + h) - simTerm 4 8 2 7 k x - dT k‖) :=
      hsum_err.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le k)
    have htsum_norm := (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum
      (fun k ↦ by simpa [Real.norm_eq_abs] using hterm_le k) hsum_err)
    rw [hdiff, Real.norm_eq_abs]; refine htsum_norm.trans_eq ?_; rw [tsum_mul_left]; dsimp [C]; ring
  exact (Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun h ↦ by
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖h‖)] using hbound h)).trans_isLittleO
    isLittleO_norm_sq_nhds_zero
private lemma errSimDeriv_weakSeqCont :
    ∀ ⦃x : L2⦄ ⦃xs : ℕ → L2⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ L2 (xs n)) atTop (𝓝 (toWeakSpace ℝ L2 x)) →
      Tendsto (fun n ↦ errSimDeriv (xs n)) atTop (𝓝 (errSimDeriv x)) := by
  intro x xs hxs
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hxs.isBounded_range_of_toWeakSpace
  refine tendsto_tsum_of_dominated_convergence
    ((summable_inv_add_pow 4 4 (by norm_num)).mul_left (10 * (10 * max M 0 + 7))) (fun k ↦ ?_)
    (Eventually.of_forall fun n k ↦ errSimTerm_norm_le (xs n)
      ((hM (xs n) (mem_range_self n)).trans (le_max_left M 0)) k)
  have hk := coordDual_tendsto_of_tendsto_toWeakSpace hxs (k + 4)
  have h0 := coordDual_tendsto_of_tendsto_toWeakSpace hxs 0
  exact ((tendsto_const_nhds.max (((hk.const_mul 8).sub (h0.const_mul 2)).sub_const 7)).const_mul
    (1 / ((k : ℝ) + 4) ^ 4)).smul tendsto_const_nhds
private lemma err_hcond : CriticalPointRegCond L2 ℝ (simFn 4 8 2 7) errReg (fun _ ↦ 200) 2 :=
  criticalPointRegCond_simFn 4 8 2 7 errReg_nonneg (fun _ ↦ by norm_num) errReg_weakSeqLsc
    (isRelSubdiff_iff.mpr fun x ↦ ⟨errRegDeriv x, errReg_relSubdiff x⟩) fun a ha yδ ↦
    TauCeti.isNormCoercive_of_rpow_norm_le (α := a / 2) (β := 2 * a) (p := 2) (half_pos ha)
      (by norm_num) fun x ↦ by
      rw [EReal.coe_le_coe_iff, Real.rpow_two]
      have hR_lb : ‖x‖ ^ 2 / 2 - 2 ≤ errReg x := by
        rw [errReg_eq_quad_add_bump]
        have h1 : -2 * ‖x‖ ≤ 2 * x 0 := by
          have := neg_abs_le (x 0); linarith [abs_coord_le_norm x 0]
        nlinarith [neg_abs_le (∑' k : ℕ, bumpTerm k x), abs_tsum_bumpTerm_le x,
          sq_nonneg (‖x‖ - 2)]
      have hsim_nn : 0 ≤ simFn 4 8 2 7 x yδ :=
        add_nonneg (tsum_nonneg fun k ↦ simTerm_nonneg 4 8 2 7 k x) (sq_nonneg yδ)
      nlinarith
private lemma err_hcrit (k : ℕ) :
    errSimDeriv (lp.single 2 (k + 4) 1) +
      (1 / ((k : ℝ) + 4) ^ 4) • errRegDeriv (lp.single 2 (k + 4) 1) = 0 := by
  let xk : L2 := lp.single 2 (k + 4) 1
  have hx_0 : xk 0 = 0 := lp.single_apply_ne 2 (k + 4) 1 (by omega)
  have hx_k4 : xk (k + 4) = 1 := lp.single_apply_self 2 (k + 4) 1
  have hS_eq : errSimDeriv xk =
      (1 / ((k : ℝ) + 4) ^ 4) • ((8 : ℝ) • coordDual (k + 4) - (2 : ℝ) • coordDual 0) := by
    dsimp [errSimDeriv]; rw [tsum_eq_single k fun j hj ↦ by
      have hj4 : xk (j + 4) = 0 := lp.single_apply_ne 2 (k + 4) 1 (by omega)
      rw [hx_0, hj4]; norm_num]; rw [hx_0, hx_k4]; norm_num
  have hA : bumpA k xk = 0 := Finset.sum_eq_zero fun j hj ↦ by
    simp [xk, Pi.single_eq_of_ne (Finset.mem_range.mp hj).ne]
  have hp1_eq : ∑' j : ℕ, bumpP1 j xk = 0 := by
    rw [tsum_eq_single k fun j hjk ↦ (bump_vanish_of_lt_or_ge (Or.inl (by
      have hj4 : xk (j + 4) = 0 := lp.single_apply_ne 2 (k + 4) 1 (by omega); linarith))).2.1]
    have hed : bumpEtaDeriv 0 = 0 := by simp [bumpEtaDeriv]
    simp [bumpP1, hA, hed]
  have hp2_eq : ∑' j : ℕ, bumpP2 j xk = (-10 : ℝ) • coordDual (k + 4) := by
    rw [tsum_eq_single k fun j hjk ↦ (bump_vanish_of_lt_or_ge (Or.inl (by
      have hj4 : xk (j + 4) = 0 := lp.single_apply_ne 2 (k + 4) 1 (by omega); linarith))).2.2]
    have heta : bumpEta 0 = 1 := by simp [bumpEta, posSq]
    have hgd : bumpGDeriv (k + 4) 1 = -10 := by
      simp only [bumpGDeriv, bumpRhoDeriv, sub_self, mul_zero]; norm_num
    simp [bumpP2, hA, heta, hx_k4, hgd]
  have hR_val : errRegDeriv xk = 2 • coordDual 0 - 8 • coordDual (k + 4) := by
    dsimp [errRegDeriv]; rw [hp1_eq, hp2_eq, zero_add]
    have hto : InnerProductSpace.toDual ℝ L2 xk = coordDual (k + 4) := rfl
    rw [hto]; exact ContinuousLinearMap.ext fun v ↦ by
      simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]; ring
  change errSimDeriv xk + (1 / ((k : ℝ) + 4) ^ 4) • errRegDeriv xk = 0
  rw [hS_eq, hR_val]; exact ContinuousLinearMap.ext fun v ↦ by
    simp only [add_apply, smul_apply, sub_apply, zero_apply, smul_eq_mul]; ring
private lemma errRegDeriv_zero : errRegDeriv 0 = 2 • coordDual 0 := by
  have hp1 (k : ℕ) : bumpP1 k 0 = 0 :=
    (bump_vanish_of_lt_or_ge (x := (0 : L2)) (k := k) (Or.inl (by simp))).2.1
  have hp2 (k : ℕ) : bumpP2 k 0 = 0 :=
    (bump_vanish_of_lt_or_ge (x := (0 : L2)) (k := k) (Or.inl (by simp))).2.2
  dsimp [errRegDeriv]; simp_rw [hp1, hp2, tsum_zero]; simp
private lemma err_not_in_convexNormalCone {S : L2 → ℝ → ℝ}
    (hmem : (-lp.single 2 0 (1 : ℝ) : L2) ∈ solSet S 0) :
    (-errRegDeriv 0) ∉ convexNormalCone (solSet S 0) 0 := by
  rw [mem_convexNormalCone_iff]; rintro ⟨_, hle⟩
  have hpos := hle (-lp.single 2 0 (1 : ℝ) : L2) hmem; rw [errRegDeriv_zero] at hpos
  simp only [neg_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat, coordDual_apply, lp.coeFn_neg,
    Pi.neg_apply, sub_zero, lp.single_apply_self] at hpos; norm_num at hpos

/-- Counterexample showing that the normal-cone conclusion in differentiable convergence is false
under only weak sequential continuity of `S'` and `R'` (even when `∀ x, R' x ∈ relSubdiff R φ x`):
on `X = lp (fun _ : ℕ ↦ ℝ) 2`, `Y = ℝ`, the constructed `C^1` locally finite bump regularizer `R`
and similarity `S` satisfy `CriticalPointRegCond X Y S R φ 2`, everywhere Fréchet
differentiability, weak sequential continuity of `S'` and `R'`, `∀ x, R' x ∈ relSubdiff R φ x`,
`y = 0`, `y_k = 0`, `δ_k = 1 / (k + 4) ^ 3` (with continuous parameter-choice rule
`α(δ) = δ ^ (4 / 3)`, so `α_k = α(δ_k) = 1 / (k + 4) ^ 4`, `dist 0 0 ≤ δ_k`, `δ_k → 0`, and
`δ_k ^ 2 / α_k → 0`), `x_k = lp.single 2 (k + 4) 1 ⇀ 0`, and `S'(x_k, 0) + α_k • R'(x_k) = 0`, yet
`-lp.single 2 0 1 ∈ solSet S 0` and `(-R' 0) (-lp.single 2 0 1 - 0) = 2 > 0`, refuting
`(-R' 0) ∈ convexNormalCone (solSet S 0) 0`. -/
theorem propConvergence_weakSeqCont_normalCone_counterexample :
    ∃ (S : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ → ℝ) (R φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ)
      (S' : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2))
      (R' : lp (fun _ : ℕ ↦ ℝ) 2 → StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)),
      let α : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 4) ^ 4
      let xSeq : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun k ↦ lp.single 2 (k + 4) 1
      CriticalPointRegCond (lp (fun _ : ℕ ↦ ℝ) 2) ℝ S R φ 2 ∧
        (∀ x y, HasFDerivAt (fun z ↦ S z y) (S' x y) x) ∧ (∀ x, HasFDerivAt R (R' x) x) ∧
        (∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃y : ℝ⦄ ⦃xs : ℕ → lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃ys : ℕ → ℝ⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (xs n)) atTop
            (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x)) →
          Tendsto ys atTop (𝓝 y) → Tendsto (fun n ↦ S' (xs n) (ys n)) atTop (𝓝 (S' x y))) ∧
        (∀ ⦃x : lp (fun _ : ℕ ↦ ℝ) 2⦄ ⦃xs : ℕ → lp (fun _ : ℕ ↦ ℝ) 2⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (xs n)) atTop
            (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) x)) →
          Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (R' (xs n))) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) (R' x))) ∧
          Tendsto (fun n ↦ StrongDual.toWeakDual (R' (xs n))) atTop
            (𝓝 (StrongDual.toWeakDual (R' x)))) ∧
        (∀ x : lp (fun _ : ℕ ↦ ℝ) 2, R' x ∈ relSubdiff R φ x) ∧
        ((0 : lp (fun _ : ℕ ↦ ℝ) 2) ∈ solSet S 0) ∧
        ((-lp.single 2 0 (1 : ℝ)) ∈ solSet S 0) ∧
        (∀ k : ℕ, 0 < α k) ∧ Tendsto α atTop (𝓝 0) ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (xSeq k)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) 0)) ∧
        (∀ k : ℕ, S' (xSeq k) 0 + α k • R' (xSeq k) = 0) ∧
        (-R' 0) (-lp.single 2 0 (1 : ℝ) - 0) = 2 ∧
        (-R' 0) ∉ convexNormalCone (solSet S 0) 0 := by
  have h0_sol : (0 : L2) ∈ solSet (simFn 4 8 2 7) 0 := mem_solSet_iff.mpr <|
    simFn_eq_zero_of_nonpos fun _ ↦ by simp
  have hneg_sol : (-lp.single 2 0 (1 : ℝ)) ∈ solSet (simFn 4 8 2 7) 0 := mem_solSet_iff.mpr <|
    simFn_eq_zero_of_nonpos fun _ ↦ by simp; norm_num
  have hval2 : (-errRegDeriv 0) (-lp.single 2 0 (1 : ℝ) - 0) = 2 := by
    rw [errRegDeriv_zero]; simp only [neg_apply, smul_apply, coordDual_apply, lp.coeFn_neg,
      Pi.neg_apply, sub_zero, lp.single_apply_self]; norm_num
  exact ⟨simFn 4 8 2 7, errReg, (fun _ ↦ 200), (fun x _ ↦ errSimDeriv x), errRegDeriv,
    err_hcond, fun x y ↦ errSim_hasFDerivAt x y, hasFDerivAt_errReg,
    fun _ _ _ _ hxs _ ↦ errSimDeriv_weakSeqCont hxs, errRegDeriv_weakSeqCont, errReg_relSubdiff,
    h0_sol, hneg_sol, fun k ↦ by positivity,
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
    TauCeti.tendsto_toWeakSpace_lp_single_two.comp (tendsto_add_atTop_nat 4), err_hcrit, hval2,
    err_not_in_convexNormalCone hneg_sol⟩

end PropConvergenceWeakSeqContErratum

end Papers.arxiv_2207_14480

end
