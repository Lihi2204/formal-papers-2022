module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ConstantSpeed
public import Papers.arxiv_2201_10100.Defs

import Papers.arxiv_2201_10100.BoundaryRegularity
import TauCeti.Analysis.ConstantSpeed

/-!
# Non-Completeness of Admissible Sets and Counterexamples to Unrepaired Curve Compactness

Metric non-completeness of `planarAdmissibleSet` under `symmDiffDist` (concentric closed disks of
radius `1 - 1 / (n + 2)` converging to the open unit disk `ball 0 1 ∉ planarAdmissibleSet`),
together with counterexamples refuting Lemma 3.1 of
`ratio.tex` (`arXiv:2201.10100`) without subsequence extraction or
without a uniform velocity bounded-variation bound.

## Main declarations

- `tendsto_symmDiffDist_closedBall_sub_inv_ball`
- `exists_constantSpeed_zero_deriv_variation_not_tendsto`
- `exists_constantSpeed_bounded_variation_no_subseq_deriv_Lp`

## Source correspondence

- Section 3 (, non-completeness of `\mathcal{A}` under `d`, lines 642–646;
  counterexamples to unrepaired Lemma , lines 709–724)

## Formalization Notes

- Lemma 3.1 (, lines 709–724) omits subsequence extraction and
  bounds curve bounded variation rather than derivative bounded variation; refuted here and repaired
  in `CurveCompactness` (see `README.md#formalization-notes`, Item 1).
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2201_10100

open Convex

/-! ### 1. Non-Completeness of `planarAdmissibleSet` under `symmDiffDist` -/

/-- The concentric closed disks `closedBall 0 (1 - (n + 2)⁻¹)` belong to `planarAdmissibleSet` and
converge in `symmDiffDist` to the open unit disk `ball 0 1 ∉ planarAdmissibleSet`. -/
theorem tendsto_symmDiffDist_closedBall_sub_inv_ball :
    (∀ n : ℕ, Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 - ((n : ℝ) + 2)⁻¹) ∈
      planarAdmissibleSet) ∧
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∉ planarAdmissibleSet ∧
    Filter.Tendsto (fun n : ℕ ↦
      symmDiffDist (Metric.closedBall 0 (1 - ((n : ℝ) + 2)⁻¹)) (Metric.ball 0 1))
      Filter.atTop (𝓝 0) := by
  have hr_pos : ∀ n : ℕ, 0 < 1 - ((n : ℝ) + 2)⁻¹ := fun n ↦
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hr_lt : ∀ n : ℕ, 1 - ((n : ℝ) + 2)⁻¹ < 1 := fun n ↦ sub_lt_self 1 (by positivity)
  refine ⟨fun n ↦ closedBall_mem_planarAdmissibleSet 0 (hr_pos n),
    ball_zero_one_notMem_planarAdmissibleSet, ?_⟩
  have hle : ∀ n : ℕ, symmDiffDist (Metric.closedBall 0 (1 - ((n : ℝ) + 2)⁻¹)) (Metric.ball 0 1) ≤
      Real.pi * 1 ^ 2 - Real.pi * (1 - ((n : ℝ) + 2)⁻¹) ^ 2 := fun n ↦ by
    set r : ℝ := 1 - ((n : ℝ) + 2)⁻¹
    have hsub_ball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ Metric.ball 0 1 :=
      Metric.closedBall_subset_ball (hr_lt n)
    have hsymm_sub : symmDiff (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
        (Metric.ball 0 1) ⊆ Metric.closedBall 0 1 \ Metric.closedBall 0 r := by
      rintro x (⟨hx_r, hx_b⟩ | ⟨hx_b, hx_r⟩)
      · exact (hx_b (hsub_ball hx_r)).elim
      · exact ⟨Metric.ball_subset_closedBall hx_b, hx_r⟩
    have hfin1 : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≠ ⊤ :=
      (isCompact_closedBall _ _).measure_lt_top.ne
    have hadd := measureReal_sdiff_add_inter (μ := volume)
      (s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (t := Metric.closedBall 0 r) measurableSet_closedBall hfin1
    rw [inter_eq_self_of_subset_right (hsub_ball.trans Metric.ball_subset_closedBall)] at hadd
    have hv1 : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
        Real.pi * 1 ^ 2 := by
      rw [Measure.real, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        area_closedBall_eq 0 zero_le_one]
    have hvr : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) =
        Real.pi * r ^ 2 := by
      rw [Measure.real, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        area_closedBall_eq 0 (hr_pos n).le]
    rw [symmDiffDist_eq_volume_real]
    exact (measureReal_mono hsymm_sub (measure_ne_top_of_subset sdiff_subset hfin1)).trans
      (by linarith)
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hr_tend : Tendsto (fun n : ℕ ↦ 1 - ((n : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  have hlim : Tendsto (fun n : ℕ ↦ Real.pi * 1 ^ 2 - Real.pi * (1 - ((n : ℝ) + 2)⁻¹) ^ 2)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ) = Real.pi * 1 ^ 2 - Real.pi * 1 ^ 2 from (sub_self _).symm]
    exact (tendsto_const_nhds (x := Real.pi * 1 ^ 2)).sub
      ((tendsto_const_nhds (x := Real.pi)).mul (hr_tend.pow 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ symmDiffDist_nonneg _ _) hle

/-! ### 2. Counterexamples to Unrepaired Curve Convergence -/

/-- Without extracting a subsequence, constant-speed curves in a compact subset of any nontrivial
real normed space can have zero curve variation and zero derivative variation on `[0, 1]` while
failing to converge pointwise at any `t ∈ [0, 1]` or uniformly on `[0, 1]`. -/
theorem exists_constantSpeed_zero_deriv_variation_not_tendsto (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (K : Set E) (γ : ℕ → ℝ → E), IsCompact K ∧ (∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K) ∧
      (∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) 0) ∧
      (∀ n, eVariationOn (γ n) (Set.Icc 0 1) = 0) ∧
      (∀ n, eVariationOn (derivWithin (γ n) (Set.Icc 0 1)) (Set.Icc 0 1) = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ ∃ y : E, Filter.Tendsto (fun n ↦ γ n t) Filter.atTop (𝓝 y)) ∧
      (¬ ∃ γ₀ : ℝ → E, TendstoUniformlyOn γ γ₀ Filter.atTop (Set.Icc 0 1)) ∧
      ¬ ∃ γ₀ : ℝ → E, (∀ n, BddAbove ((fun t ↦ ‖γ n t - γ₀ t‖) '' Set.Icc 0 1)) ∧
          Filter.Tendsto (fun n ↦ sSup ((fun t ↦ ‖γ n t - γ₀ t‖) '' Set.Icc 0 1))
            Filter.atTop (𝓝 0) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let K : Set E := {v₀, -v₀}
  let γ : ℕ → ℝ → E := fun n _ ↦ (-1 : ℝ) ^ n • v₀
  have hK : IsCompact K := (Set.finite_singleton (-v₀) |>.insert v₀).isCompact
  have hmaps : ∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K := fun n _ _ ↦ by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩ <;> simp [γ, K, pow_add, pow_mul]
  have hspeed : ∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) 0 := fun n ↦
    hasConstantSpeedOnWith_zero_iff.mpr fun _ _ _ _ ↦ by simp [γ]
  have hvar : ∀ n, eVariationOn (γ n) (Set.Icc 0 1) = 0 := fun n ↦
    (eVariationOn.eq_zero_iff (γ n)).mpr fun _ _ _ _ ↦ by simp [γ]
  have hdvar : ∀ n, eVariationOn (derivWithin (γ n) (Set.Icc 0 1)) (Set.Icc 0 1) = 0 := fun n ↦
    (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp [γ]
  have hnot_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ ∃ y : E, Tendsto (fun n ↦ γ n t) atTop (𝓝 y) := by
    rintro t - ⟨y, hy⟩
    have h2k : StrictMono (fun k : ℕ ↦ 2 * k) :=
      fun _ _ hab ↦ Nat.mul_lt_mul_of_pos_left hab zero_lt_two
    have h2k1 : StrictMono (fun k : ℕ ↦ 2 * k + 1) := fun _ _ hab ↦ Nat.succ_lt_succ (h2k hab)
    have heven : Tendsto (fun _ : ℕ ↦ v₀) atTop (𝓝 y) :=
      (hy.comp h2k.tendsto_atTop).congr fun k ↦ by simp [γ, pow_mul]
    have hodd : Tendsto (fun _ : ℕ ↦ -v₀) atTop (𝓝 y) :=
      (hy.comp h2k1.tendsto_atTop).congr fun k ↦ by simp [γ, pow_add, pow_mul]
    have hv_eq : v₀ = -v₀ := (tendsto_nhds_unique heven tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique hodd tendsto_const_nhds)
    have h2 : (2 : ℝ) • v₀ = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv_eq
    exact hv₀ ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  refine ⟨K, γ, hK, hmaps, hspeed, hvar, hdvar, hnot_pt, ?_, ?_⟩
  · rintro ⟨γ₀, hunif⟩
    exact hnot_pt 0 (left_mem_Icc.mpr zero_le_one)
      ⟨γ₀ 0, hunif.tendsto_at (left_mem_Icc.mpr zero_le_one)⟩
  · rintro ⟨γ₀, hbdd, hsup⟩
    refine hnot_pt 0 (left_mem_Icc.mpr zero_le_one)
      ⟨γ₀ 0, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsup
      (fun _ ↦ norm_nonneg _) fun n ↦ le_csSup (hbdd n) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩

section SawtoothCounterexample

private noncomputable def sawtoothTent (u : ℝ) : ℝ := min (Int.fract u) (1 - Int.fract u)

private lemma sawtoothTent_bounds (u : ℝ) : 0 ≤ sawtoothTent u ∧ sawtoothTent u ≤ 1 / 2 :=
  ⟨le_min (Int.fract_nonneg u) (sub_nonneg.mpr (Int.fract_lt_one u).le), by
    dsimp only [sawtoothTent]
    linarith [min_le_left (Int.fract u) (1 - Int.fract u),
      min_le_right (Int.fract u) (1 - Int.fract u)]⟩

private lemma sawtoothTent_eq_on_even (m : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1 / 2)) : sawtoothTent u = u - m := by
  have hfr : Int.fract u = u - m := by
    rw [Int.fract, Int.floor_eq_iff.mpr ⟨hu.1, by linarith [hu.2]⟩]
  dsimp [sawtoothTent]; rw [hfr, min_eq_left (by linarith [hu.2])]

private lemma sawtoothTent_eq_on_odd (m : ℤ) {u : ℝ}
    (hu : u ∈ Set.Icc ((m : ℝ) + 1 / 2) ((m : ℝ) + 1)) : sawtoothTent u = (m : ℝ) + 1 - u := by
  rcases eq_or_lt_of_le hu.2 with rfl | hlt
  · rw [show (m : ℝ) + 1 = ((m + 1 : ℤ) : ℝ) by push_cast; ring, sawtoothTent, Int.fract_intCast,
      sub_zero, min_eq_left zero_le_one]; ring
  · have hfr : Int.fract u = u - m := by
      rw [Int.fract, Int.floor_eq_iff.mpr ⟨by linarith [hu.1], hlt⟩]
    dsimp [sawtoothTent]; rw [hfr, min_eq_right (by linarith [hu.1])]; ring

private lemma hasUnitSpeedOn_Icc_of_edist_eq {E : Type*} [PseudoEMetricSpace E] {f : ℝ → E}
    {a b : ℝ} (h : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, edist (f x) (f y) = edist x y) :
    HasConstantSpeedOnWith f (Set.Icc a b) 1 := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy _
  rw [inter_eq_right.mpr (Icc_subset_Icc hx.1 hy.2)]
  simpa only [Function.comp_id, eVariationOn_id_Icc, NNReal.coe_one, one_mul] using
    eVariationOn.comp_eq_of_edist_eq (g := f) (f := id) (s := Set.Icc x y) fun u hu v hv ↦
      h u ⟨hx.1.trans hu.1, hu.2.trans hy.2⟩ v ⟨hx.1.trans hv.1, hv.2.trans hy.2⟩

/-- Bounding the curve total variation `eVariationOn (γ n) (Icc 0 1)` without bounding the variation
of `deriv (γ n)` fails to give `L^p(0, 1)` derivative convergence even along subsequences: for every
`1 ≤ d`, there exist unit-speed curves `γ n` in `closedBall 0 1` in `EuclideanSpace ℝ (Fin d)`
with `eVariationOn (γ n) (Icc 0 1) = 1` converging uniformly to `0`, while along every subsequence
`φ` and for every `1 ≤ p` the `L^p(0, 1)` derivative integral equals `1`. -/
theorem exists_constantSpeed_bounded_variation_no_subseq_deriv_Lp {d : ℕ} (hd : 1 ≤ d) :
    ∃ (K : Set (EuclideanSpace ℝ (Fin d))) (γ : ℕ → ℝ → EuclideanSpace ℝ (Fin d)),
      IsCompact K ∧ (∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K) ∧
      (∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) 1) ∧
      (∀ n, eVariationOn (γ n) (Set.Icc 0 1) = 1) ∧
      (∀ n, BddAbove ((fun t ↦ ‖γ n t‖) '' Set.Icc 0 1)) ∧
      Filter.Tendsto (fun n ↦ sSup ((fun t ↦ ‖γ n t‖) '' Set.Icc 0 1)) Filter.atTop (𝓝 0) ∧
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (γ₀ : ℝ → EuclideanSpace ℝ (Fin d)),
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun k ↦ γ (φ k) t) Filter.atTop (𝓝 (γ₀ t))) →
        ∀ p : ℝ, 1 ≤ p →
          (∀ k, IntegrableOn (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
            (Set.Ioo 0 1) MeasureTheory.volume) ∧
          (∀ k, ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p = 1) ∧
          ¬ Filter.Tendsto
              (fun k ↦ ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
              Filter.atTop (𝓝 0) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall 0 1
  let γ : ℕ → ℝ → EuclideanSpace ℝ (Fin d) := fun n t ↦
    (((n : ℝ) + 1)⁻¹ * sawtoothTent (((n : ℝ) + 1) * t)) • e₀
  have hnorm_le : ∀ (n : ℕ) (t : ℝ), ‖γ n t‖ ≤ (2 * ((n : ℝ) + 1))⁻¹ := fun n t ↦ by
    obtain ⟨h0, hhalf⟩ := sawtoothTent_bounds (((n : ℝ) + 1) * t)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by positivity) h0), he₀_norm, mul_one]
    exact (mul_le_mul_of_nonneg_left hhalf (by positivity)).trans_eq (by field_simp)
  have hmaps : ∀ n, Set.MapsTo (γ n) (Set.Icc 0 1) K := fun n t _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hnorm_le n t).trans (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hpiece : ∀ (n j : ℕ), ∃ sgn : ℝ, |sgn| = 1 ∧ ∃ c : ℝ,
      Set.EqOn (γ n) (fun t ↦ (sgn * t + c) • e₀)
        (Set.Icc ((j : ℝ) / (2 * ((n : ℝ) + 1))) (((j : ℝ) + 1) / (2 * ((n : ℝ) + 1)))) := by
    intro n j
    set N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by positivity
    rcases Nat.even_or_odd' j with ⟨m, rfl | rfl⟩
    · refine ⟨1, by norm_num, -((m : ℝ) / N), fun t ht ↦ ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ht.1 hN.le
      rw [show N * (((2 * m : ℕ) : ℝ) / (2 * N)) = ((m : ℤ) : ℝ) by
        push_cast; field_simp [hN.ne']] at h1
      have h2 := mul_le_mul_of_nonneg_left ht.2 hN.le
      rw [show N * ((((2 * m : ℕ) : ℝ) + 1) / (2 * N)) = ((m : ℤ) : ℝ) + 1 / 2 by
        push_cast; field_simp [hN.ne']] at h2
      have htent := sawtoothTent_eq_on_even (m : ℤ) ⟨h1, h2⟩
      rw [show N = (n : ℝ) + 1 from rfl] at htent
      dsimp [γ]; rw [htent]; congr 1; push_cast; field_simp [hN.ne']; ring
    · refine ⟨-1, by norm_num, ((m : ℝ) + 1) / N, fun t ht ↦ ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ht.1 hN.le
      rw [show N * (((2 * m + 1 : ℕ) : ℝ) / (2 * N)) = ((m : ℤ) : ℝ) + 1 / 2 by
        push_cast; field_simp [hN.ne']] at h1
      have h2 := mul_le_mul_of_nonneg_left ht.2 hN.le
      rw [show N * ((((2 * m + 1 : ℕ) : ℝ) + 1) / (2 * N)) = ((m : ℤ) : ℝ) + 1 by
        push_cast; field_simp [hN.ne']; ring] at h2
      have htent := sawtoothTent_eq_on_odd (m : ℤ) ⟨h1, h2⟩
      rw [show N = (n : ℝ) + 1 from rfl] at htent
      dsimp [γ]; rw [htent]; congr 1; push_cast; field_simp [hN.ne']; ring
  have hspeed_k : ∀ (n k : ℕ),
      HasConstantSpeedOnWith (γ n) (Set.Icc 0 ((k : ℝ) / (2 * ((n : ℝ) + 1)))) 1 := by
    intro n k
    induction k with
    | zero =>
      have hsub : (Set.Icc (0 : ℝ) 0).Subsingleton := fun _ hx _ hy ↦ by
        linarith [hx.1, hx.2, hy.1, hy.2]
      simpa using hasConstantSpeedOnWith_of_subsingleton (γ n) hsub 1
    | succ k ih =>
      obtain ⟨sgn, hsgn, c, heq⟩ := hpiece n k
      have hp : HasConstantSpeedOnWith (γ n)
          (Set.Icc ((k : ℝ) / (2 * ((n : ℝ) + 1))) (((k : ℝ) + 1) / (2 * ((n : ℝ) + 1)))) 1 := by
        refine hasUnitSpeedOn_Icc_of_edist_eq fun x hx y hy ↦ ?_
        rw [edist_dist, edist_dist, heq hx, heq hy, dist_eq_norm, ← sub_smul, norm_smul, he₀_norm,
          mul_one, Real.norm_eq_abs, show sgn * x + c - (sgn * y + c) = sgn * (x - y) by ring,
          abs_mul, hsgn, one_mul, Real.dist_eq]
      simpa [Nat.cast_add, Nat.cast_one] using ih.Icc_Icc hp
  have hspeed : ∀ n, HasConstantSpeedOnWith (γ n) (Set.Icc 0 1) 1 := fun n ↦ by
    have h := hspeed_k n (2 * (n + 1))
    have h2N : ((2 * (n + 1) : ℕ) : ℝ) / (2 * ((n : ℝ) + 1)) = 1 := by
      push_cast; exact div_self (by positivity)
    rwa [h2N] at h
  have hvar : ∀ n, eVariationOn (γ n) (Set.Icc 0 1) = 1 := fun n ↦ by
    simpa [inter_self] using hspeed n (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hbdd : ∀ n, BddAbove ((fun t ↦ ‖γ n t‖) '' Set.Icc 0 1) := fun n ↦
    ⟨(2 * ((n : ℝ) + 1))⁻¹, by rintro _ ⟨t, -, rfl⟩; exact hnorm_le n t⟩
  have hsup_tend : Tendsto (fun n ↦ sSup ((fun t ↦ ‖γ n t‖) '' Set.Icc 0 1)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp <|
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop zero_lt_two
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv
      (fun n ↦ (norm_nonneg (γ n 0)).trans
        (le_csSup (hbdd n) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩))
      fun n ↦ csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
        (by rintro _ ⟨t, -, rfl⟩; exact hnorm_le n t)
  have hae_deriv_norm : ∀ n : ℕ,
      ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1), ‖deriv (γ n) t‖ = 1 := fun n ↦ by
    set N : ℝ := (n : ℝ) + 1
    have hN_pos : 0 < 2 * N := by positivity
    let grid : Set ℝ := (Finset.range (2 * (n + 1))).image (fun j : ℕ ↦ (j : ℝ) / (2 * N))
    have hgrid_null : volume grid = 0 := (Finset.finite_toSet _).measure_zero volume
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (by simpa [ae_iff] using hgrid_null : ∀ᵐ t ∂volume, t ∉ grid)] with t ht hng
    let j : ℕ := ⌊2 * N * t⌋₊
    have hj_le : (j : ℝ) ≤ 2 * N * t := Nat.floor_le (mul_pos hN_pos ht.1).le
    have hj_lt : 2 * N * t < (j : ℝ) + 1 := Nat.lt_floor_add_one (2 * N * t)
    have hj_range : j < 2 * (n + 1) := Nat.cast_lt.mp <|
      hj_le.trans_lt ((mul_lt_mul_of_pos_left ht.2 hN_pos).trans_eq (by dsimp [N]; push_cast; ring))
    have h_a_lt : (j : ℝ) / (2 * N) < t :=
      lt_of_le_of_ne ((div_le_iff₀ hN_pos).mpr (by linarith)) fun heq ↦
        hng (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_range, heq⟩))
    obtain ⟨sgn, hsgn, c, heq_on⟩ := hpiece n j
    have hd_aff : HasDerivAt (fun s : ℝ ↦ (sgn * s + c) • e₀) (sgn • e₀) t := by
      simpa using (((hasDerivAt_id t).const_mul sgn).add_const c).smul_const e₀
    rw [(heq_on.mono Ioo_subset_Icc_self).deriv isOpen_Ioo
      ⟨h_a_lt, (lt_div_iff₀ hN_pos).mpr (by linarith)⟩, hd_aff.deriv,
      norm_smul, Real.norm_eq_abs, hsgn, he₀_norm, one_mul]
  refine ⟨K, γ, isCompact_closedBall 0 1, hmaps, hspeed, hvar, hbdd, hsup_tend, ?_⟩
  intro φ hφ γ₀ hpt p hp
  have hγ₀_zero : Set.EqOn γ₀ 0 (Set.Icc 0 1) := fun t ht ↦
    tendsto_nhds_unique (hpt t ht) <| tendsto_iff_norm_sub_tendsto_zero.mpr <|
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hsup_tend.comp hφ.tendsto_atTop) (fun _ ↦ by simp)
        fun k ↦ by simpa using le_csSup (hbdd (φ k)) ⟨t, ht, rfl⟩
  have hae_one : ∀ k : ℕ,
      (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun _ ↦ (1 : ℝ) := fun k ↦ by
    filter_upwards [hae_deriv_norm (φ k), ae_restrict_mem measurableSet_Ioo] with t ht_norm ht_mem
    rw [(hγ₀_zero.mono Ioo_subset_Icc_self).deriv isOpen_Ioo ht_mem]
    simp [ht_norm, Real.one_rpow]
  have hint_k : ∀ k, IntegrableOn (fun t ↦ ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p)
      (Set.Ioo 0 1) volume := fun k ↦
    Integrable.congr (integrableOn_const (hs := measure_Ioo_lt_top.ne)) (hae_one k).symm
  have hval_k : ∀ k, ∫ t in Set.Ioo (0 : ℝ) 1, ‖deriv (γ (φ k)) t - deriv γ₀ t‖ ^ p = 1 :=
    fun k ↦ by
      rw [integral_congr_ae (hae_one k), setIntegral_const, Measure.real, Real.volume_Ioo]; norm_num
  refine ⟨hint_k, hval_k, fun htend ↦ ?_⟩
  simp_rw [hval_k] at htend
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) htend)

end SawtoothCounterexample

end Papers.arxiv_2201_10100
