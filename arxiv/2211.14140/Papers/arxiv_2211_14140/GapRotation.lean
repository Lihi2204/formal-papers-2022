module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: José Pedro Gaivão, "Hausdorff dimension of the exceptional
set of interval piecewise affine contractions", arXiv:2211.14140 (v1,
2022-11-25), https://arxiv.org/abs/2211.14140. Original paper copyright (c) 2022
the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2211_14140.PeriodicAndRot
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite-Range Maps and Gap-Rotation Conjugacy for Piecewise $\lambda$-Affine Maps

This module formalizes the finite-range asymptotic periodicity criterion and the gap-rotation
conjugacy machinery used in Section 4 of José Pedro Gaivão, *Hausdorff dimension of the
exceptional set of interval piecewise affine contractions* (`arXiv:2211.14140v1`), proved under
standard Lean axioms strictly inside `namespace Papers.arxiv_2211_14140`:
1. **Finite-range self-maps**: every self-map $T : X \to X$ on a Hausdorff space with finite
   range is asymptotically periodic (`isAsymptoticallyPeriodic_of_finite_range`).
2. **Gap-ball existence**: for any slope $-1 < \lambda < 1$, any piecewise $\lambda$-affine map
   $f : [0, 1) \to [0, 1)$, and any $\delta_0 \in \mathbb{R}$, the range of $R_{\delta_0} \circ f$
   has outer Lebesgue measure at most $|\lambda| < 1$, leaving an open gap ball
   $\overline{B}(c, \ell) \subset (0, 1)$ disjoint from $\mathrm{range}(R_{\delta_0} \circ f)$
   (`exists_gap_ball_rotPerturb`).
3. **Gap-rotation conjugacy**: conjugating $h = R_{\delta_0} \circ f$ by $R_c$ produces a
   piecewise $\lambda$-affine map $g = R_{-c} \circ h \circ R_c$ whose image stays bounded away
   from the endpoints $\{0, 1\}$ inside $[\ell, 1 - \ell]$
   (`isPiecewiseLambdaAffine_conj_intervalRot_of_gap`).
4. **Countability of boundary periodic parameters and asymptotic periodicity transfer**: for
   $\delta \in (-\ell, \ell)$, the parameter set where $1 - c$ is periodic for $g_\delta$ is
   countable (`countable_setOf_mem_periodicPts_rotPerturb`), and off this countable set
   asymptotic periodicity of $g_\delta$ transfers back to $h_\delta = R_{\delta_0 + \delta} \circ f$
   (`isAsymptoticallyPeriodic_rotPerturb_of_conj_gap`).

## Main declarations

- `Papers.arxiv_2211_14140.isAsymptoticallyPeriodic_of_finite_range`
- `Papers.arxiv_2211_14140.exists_partition_index_of_strictMono`
- `Papers.arxiv_2211_14140.exists_gap_ball_rotPerturb`
- `Papers.arxiv_2211_14140.isPiecewiseLambdaAffine_conj_intervalRot_of_gap`
- `Papers.arxiv_2211_14140.isEmbedding_Ico_val`
- `Papers.arxiv_2211_14140.countable_setOf_mem_periodicPts_rotPerturb`
- `Papers.arxiv_2211_14140.isAsymptoticallyPeriodic_rotPerturb_of_conj_gap`

## Source correspondence

- Section 4 (`proof thmA`): `isAsymptoticallyPeriodic_of_finite_range`,
  `exists_partition_index_of_strictMono`, `exists_gap_ball_rotPerturb`,
  `isPiecewiseLambdaAffine_conj_intervalRot_of_gap`, `isEmbedding_Ico_val`,
  `countable_setOf_mem_periodicPts_rotPerturb`, `isAsymptoticallyPeriodic_rotPerturb_of_conj_gap`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_14140

open Set Filter MeasureTheory
open scoped Topology

/-! ### 1. Finite-Range Self-Maps and Partition Index Selection -/

section GapRotation

/-- Every self-map $T : X \to X$ on a Hausdorff space with finite range is asymptotically
periodic. -/
theorem isAsymptoticallyPeriodic_of_finite_range {X : Type*} [TopologicalSpace X] [T2Space X]
    {T : X → X} (hfin : (Set.range T).Finite) : IsAsymptoticallyPeriodic T := by
  classical
  rw [isAsymptoticallyPeriodic_iff]
  refine ⟨finite_setOf_isPeriodicOrbit_iff.mpr (hfin.subset fun y ⟨p, hp, hyp⟩ ↦ ?_), fun x ↦ ?_⟩
  · have hsplit : p = (p - 1).succ := by omega
    refine ⟨T^[p - 1] y, ?_⟩
    rw [← Function.iterate_succ_apply' T (p - 1) y, ← hsplit]
    exact hyp.eq
  · have : Finite ↥(Set.range T) := hfin.to_subtype
    have hmem : ∀ n : ℕ, T^[n + 1] x ∈ Set.range T := fun n ↦
      ⟨T^[n] x, (Function.iterate_succ_apply' T n x).symm⟩
    obtain ⟨n₁, n₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun n : ℕ ↦ (⟨T^[n + 1] x, hmem n⟩ : ↥(Set.range T)))
    wlog hlt : n₁ < n₂ generalizing n₁ n₂
    · exact this n₂ n₁ hne.symm heq.symm (by omega)
    let q := n₁ + 1
    let p := n₂ - n₁
    have hp : 1 ≤ p := by omega
    let z := T^[q] x
    have hz_per : Function.IsPeriodicPt T p z := by
      change T^[p] (T^[q] x) = T^[q] x
      rw [← Function.iterate_add_apply]
      have hidx : p + q = n₂ + 1 := by omega
      rw [hidx]
      exact (Subtype.ext_iff.mp heq).symm
    refine isPeriodicOrbit_iff.mpr ⟨z, Function.mk_mem_periodicPts hp hz_per, ?_⟩
    let O := Set.range fun j : ℕ ↦ T^[j] z
    have hO_fin : O.Finite := by
      dsimp [O]
      rw [range_iterate_eq_image_range_of_isPeriodicPt hp hz_per]
      exact Finset.finite_toSet _
    have hiter_mem : ∀ m ≥ q, T^[m] x ∈ O := by
      intro m hm
      have hsplit : m = (m - q) + q := by omega
      rw [hsplit, Function.iterate_add_apply]; exact ⟨m - q, rfl⟩
    apply Set.Subset.antisymm
    · exact omegaLimitPt_subset_of_isClosed_of_eventually hO_fin.isClosed
        (Filter.eventually_atTop.mpr ⟨q, hiter_mem⟩)
    · rintro _ ⟨j, rfl⟩
      simp only [mem_omegaLimitPt_iff_mapClusterPt, mapClusterPt_iff_frequently,
        Filter.frequently_atTop]
      intro s hs N
      refine ⟨N * p + j + q, by nlinarith, ?_⟩
      rw [Function.iterate_add_apply]
      change T^[N * p + j] z ∈ s
      rw [Nat.add_comm (N * p) j, Function.iterate_add_apply, (hz_per.const_mul N).eq]
      exact mem_of_mem_nhds hs

/-- Given a partition $0 = a_0, a_1, \dots, a_k = 1$ with $k \ge 2$, every point $x \in [0, 1)$
lies in at least one half-open subinterval $[a_i, a_{i+1})$. -/
theorem exists_partition_index_of_strictMono {k : ℕ} (hk : 2 ≤ k) {a : Fin (k + 1) → ℝ}
    (ha0 : a 0 = 0) (hak : a (Fin.last k) = 1)
    {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ i : Fin k, x ∈ Set.Ico (a i.castSucc) (a i.succ) := by
  classical
  have hex : ∃ j : ℕ, ∃ hj : j < k, x < a ⟨j + 1, by omega⟩ :=
    ⟨k - 1, by omega, by
      have hlast : (⟨k - 1 + 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
      rw [hlast, hak]; exact hx.2⟩
  let j := Nat.find hex
  obtain ⟨hj_lt, hj_x⟩ := Nat.find_spec hex
  refine ⟨⟨j, hj_lt⟩, ?_, hj_x⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
  · change a (⟨j, hj_lt⟩ : Fin k).castSucc ≤ x
    have hfin : (⟨j, hj_lt⟩ : Fin k).castSucc = 0 := Fin.ext hj0
    rw [hfin, ha0]; exact hx.1
  · by_contra! hlt
    exact Nat.find_min hex (by omega : j - 1 < j)
      ⟨by omega, by
        have hfin : (⟨j - 1 + 1, by omega⟩ : Fin (k + 1)) = (⟨j, hj_lt⟩ : Fin k).castSucc :=
          Fin.ext (by dsimp; omega)
        rwa [hfin]⟩

/-! ### 2. Gap-Ball Existence and Gap-Rotation Conjugacy -/

private lemma exists_two_Icc_cover_fract_Icc {u v : ℝ} (hlen : v - u < 1) :
    ∃ I₁ I₂ : Set ℝ, IsClosed I₁ ∧ IsClosed I₂ ∧
      Int.fract '' Set.Icc u v ⊆ I₁ ∪ I₂ ∧
      volume (I₁ ∪ I₂) ≤ ENNReal.ofReal (v - u) := by
  let m : ℤ := ⌊u⌋
  have hm_le : (m : ℝ) ≤ u := Int.floor_le u
  have hu_lt : u < (m : ℝ) + 1 := Int.lt_floor_add_one u
  by_cases hv : v < (m : ℝ) + 1
  · refine ⟨Set.Icc (u - m) (v - m), ∅, isClosed_Icc, isClosed_empty, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      left
      have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨hm_le.trans ht.1, ht.2.trans_lt hv⟩
      rw [Int.fract, hfl]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [Set.union_empty, Real.volume_Icc]
      have hdiff : (v - m) - (u - m) = v - u := by ring
      rw [hdiff]
  · push Not at hv
    refine ⟨Set.Icc (u - m) 1, Set.Icc 0 (v - (m + 1)), isClosed_Icc, isClosed_Icc, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      by_cases htm : t < (m : ℝ) + 1
      · left
        have hfl : ⌊t⌋ = m := Int.floor_eq_iff.mpr ⟨hm_le.trans ht.1, htm⟩
        rw [Int.fract, hfl]; exact ⟨by linarith [ht.1], by linarith⟩
      · push Not at htm
        right
        have hfl : ⌊t⌋ = m + 1 := by
          rw [Int.floor_eq_iff, Int.cast_add, Int.cast_one]; exact ⟨htm, by linarith [ht.2]⟩
        rw [Int.fract, hfl, Int.cast_add, Int.cast_one]; exact ⟨by linarith, by linarith [ht.2]⟩
    · calc volume (Set.Icc (u - m) 1 ∪ Set.Icc 0 (v - (m + 1)))
          ≤ volume (Set.Icc (u - m) 1) + volume (Set.Icc 0 (v - (m + 1))) := measure_union_le _ _
        _ = ENNReal.ofReal (1 - (u - m)) + ENNReal.ofReal (v - (m + 1) - 0) := by
            rw [Real.volume_Icc, Real.volume_Icc]
        _ = ENNReal.ofReal ((1 - (u - m)) + (v - (m + 1) - 0)) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        _ = ENNReal.ofReal (v - u) := by congr 1; ring

/-- For any piecewise $\lambda$-affine map $f : [0, 1) \to [0, 1)$ with $-1 < \lambda < 1$ and any
$\delta_0 \in \mathbb{R}$, there exists a closed ball $\overline{B}(c, \ell) \subset (0, 1)$
with $0 < \ell < \frac{1}{4}$ disjoint from the image of $R_{\delta_0} \circ f$. -/
theorem exists_gap_ball_rotPerturb {slope : ℝ} (hsl1 : -1 < slope) (hsl2 : slope < 1)
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : IsPiecewiseLambdaAffine slope f)
    (δ₀ : ℝ) :
    ∃ (c ℓ : ℝ), c ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < ℓ ∧ ℓ < 1 / 4 ∧ ℓ < c ∧ ℓ < 1 - c ∧
      Disjoint (Metric.closedBall c ℓ) (Subtype.val '' Set.range (rotPerturb f δ₀)) := by
  classical
  obtain ⟨k, hk, a, b, ha0, hak, ha_mono, hf_eq⟩ := isPiecewiseLambdaAffine_iff.mp hf
  have habs_sl : |slope| < 1 := abs_lt.mpr ⟨hsl1, hsl2⟩
  let u : Fin k → ℝ := fun i ↦ min (slope * a i.castSucc + b i) (slope * a i.succ + b i)
  let v : Fin k → ℝ := fun i ↦ max (slope * a i.castSucc + b i) (slope * a i.succ + b i)
  have huv_sub : ∀ i : Fin k, v i - u i = |slope| * (a i.succ - a i.castSucc) := by
    intro i; dsimp [u, v]; rw [max_sub_min_eq_abs]
    have hdiff : (slope * a i.succ + b i) - (slope * a i.castSucc + b i) =
        slope * (a i.succ - a i.castSucc) := by ring
    rw [hdiff, abs_mul,
      abs_of_pos (sub_pos.mpr (ha_mono (Fin.castSucc_lt_succ : i.castSucc < i.succ)))]
  have hlen_lt : ∀ i : Fin k, (v i + δ₀) - (u i + δ₀) < 1 := by
    intro i
    have hsub : (v i + δ₀) - (u i + δ₀) = |slope| * (a i.succ - a i.castSucc) := by
      linarith [huv_sub i]
    rw [hsub]
    have h0 : 0 ≤ a i.castSucc := by rw [← ha0]; exact ha_mono.monotone (Fin.zero_le _)
    have h1 : a i.succ ≤ 1 := by rw [← hak]; exact ha_mono.monotone (Fin.le_last _)
    have hpos : 0 < a i.succ - a i.castSucc :=
      sub_pos.mpr (ha_mono (Fin.castSucc_lt_succ : i.castSucc < i.succ))
    nlinarith [abs_nonneg slope]
  have hcov_i : ∀ i : Fin k, ∃ I₁ I₂ : Set ℝ, IsClosed I₁ ∧ IsClosed I₂ ∧
      Int.fract '' Set.Icc (u i + δ₀) (v i + δ₀) ⊆ I₁ ∪ I₂ ∧
      volume (I₁ ∪ I₂) ≤ ENNReal.ofReal (|slope| * (a i.succ - a i.castSucc)) := by
    intro i
    obtain ⟨I₁, I₂, hI₁, hI₂, hsub, hvol⟩ := exists_two_Icc_cover_fract_Icc (hlen_lt i)
    refine ⟨I₁, I₂, hI₁, hI₂, hsub, ?_⟩
    have hdiff : (v i + δ₀) - (u i + δ₀) = |slope| * (a i.succ - a i.castSucc) := by
      linarith [huv_sub i]
    rwa [hdiff] at hvol
  choose I₁ I₂ hI₁ hI₂ hsub_i hvol_i using hcov_i
  let U : Set ℝ := ⋃ i : Fin k, (I₁ i ∪ I₂ i)
  have hU_closed : IsClosed U := isClosed_iUnion_of_finite fun i ↦ (hI₁ i).union (hI₂ i)
  have hrange_sub : Subtype.val '' Set.range (rotPerturb f δ₀) ⊆ U := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨i, hxi⟩ := exists_partition_index_of_strictMono hk ha0 hak x.2
    have hfx : (f x : ℝ) = slope * (x : ℝ) + b i := hf_eq i x hxi
    have hfx_mem : (f x : ℝ) + δ₀ ∈ Set.Icc (u i + δ₀) (v i + δ₀) := by
      rcases le_or_gt 0 slope with hsl0 | hsl0
      · have h1 : slope * a i.castSucc + b i ≤ slope * (x : ℝ) + b i := by nlinarith [hxi.1]
        have h2 : slope * (x : ℝ) + b i ≤ slope * a i.succ + b i := by nlinarith [hxi.2]
        exact ⟨by linarith [min_le_left (slope * a i.castSucc + b i) (slope * a i.succ + b i)],
          by linarith [le_max_right (slope * a i.castSucc + b i) (slope * a i.succ + b i)]⟩
      · have h1 : slope * a i.succ + b i ≤ slope * (x : ℝ) + b i := by nlinarith [hxi.2]
        have h2 : slope * (x : ℝ) + b i ≤ slope * a i.castSucc + b i := by nlinarith [hxi.1]
        exact ⟨by linarith [min_le_right (slope * a i.castSucc + b i) (slope * a i.succ + b i)],
          by linarith [le_max_left (slope * a i.castSucc + b i) (slope * a i.succ + b i)]⟩
    refine Set.mem_iUnion.mpr ⟨i, hsub_i i ⟨(f x : ℝ) + δ₀, hfx_mem, ?_⟩⟩
    rw [rotPerturb_apply, coe_intervalRot]
  have hvol_U : volume U ≤ ENNReal.ofReal |slope| := by
    let a_nat : ℕ → ℝ := fun x ↦ if hx : x < k + 1 then a ⟨x, hx⟩ else 1
    have hsum_nat : ∑ i : Fin k, (a i.succ - a i.castSucc) = a (Fin.last k) - a 0 := by
      have h0 : ∑ i : Fin k, (a i.succ - a i.castSucc) =
          ∑ i : Fin k, (a_nat (i.1 + 1) - a_nat i.1) :=
        Finset.sum_congr rfl fun i _ ↦ by simp [a_nat, i.2]; rfl
      rw [h0, Fin.sum_univ_eq_sum_range (fun x ↦ a_nat (x + 1) - a_nat x),
        Finset.sum_range_sub a_nat k]
      simp [a_nat]
      rfl
    calc volume U
        ≤ ∑ i : Fin k, volume (I₁ i ∪ I₂ i) :=
          measure_iUnion_fintype_le (μ := volume) fun i ↦ I₁ i ∪ I₂ i
      _ ≤ ∑ i : Fin k, ENNReal.ofReal (|slope| * (a i.succ - a i.castSucc)) :=
          Finset.sum_le_sum fun i _ ↦ hvol_i i
      _ = ENNReal.ofReal (∑ i : Fin k, |slope| * (a i.succ - a i.castSucc)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (abs_nonneg slope)
            (sub_nonneg.mpr (ha_mono.monotone (Fin.castSucc_le_succ i)))]
      _ = ENNReal.ofReal (|slope| * (a (Fin.last k) - a 0)) := by
          rw [← Finset.mul_sum, hsum_nat]
      _ = ENNReal.ofReal |slope| := by rw [hak, ha0, sub_zero, mul_one]
  have hvol_lt : volume U < volume (Set.Ioo (0 : ℝ) 1) := by
    rw [Real.volume_Ioo, sub_zero]
    exact hvol_U.trans_lt ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr habs_sl)
  have hne_diff : (Set.Ioo (0 : ℝ) 1 \ U).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hvol_lt.not_ge (measure_mono hempty)
  obtain ⟨c, hc_mem⟩ := hne_diff
  obtain ⟨ℓ₀, hℓ₀_pos, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_Ioo.sdiff hU_closed) c hc_mem
  let ℓ := min (ℓ₀ / 2) (1 / 8)
  have hℓ_pos : 0 < ℓ := lt_min (half_pos hℓ₀_pos) (by norm_num)
  have hℓ_lt_quarter : ℓ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hclosed_sub : Metric.closedBall c ℓ ⊆ Set.Ioo (0 : ℝ) 1 \ U :=
    (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hℓ₀_pos))).trans hball
  have hc0 : ℓ < c := by
    have hmem : c - ℓ ∈ Set.Ioo (0 : ℝ) 1 := (hclosed_sub (by
      rw [Metric.mem_closedBall, Real.dist_eq]; simp [abs_of_pos hℓ_pos])).1
    linarith [hmem.1]
  have hc1 : ℓ < 1 - c := by
    have hmem : c + ℓ ∈ Set.Ioo (0 : ℝ) 1 := (hclosed_sub (by
      rw [Metric.mem_closedBall, Real.dist_eq]; simp [abs_of_pos hℓ_pos])).1
    linarith [hmem.2]
  refine ⟨c, ℓ, hc_mem.1, hℓ_pos, hℓ_lt_quarter, hc0, hc1, ?_⟩
  exact Set.disjoint_left.mpr fun x hx_ball hx_img ↦
    (hclosed_sub hx_ball).2 (hrange_sub hx_img)

/-- Conjugating $h = R_{\delta_0} \circ f$ by the interval rotation $R_c$ around a gap ball
$\overline{B}(c, \ell)$ yields a piecewise $\lambda$-affine map
$g = R_{-c} \circ h \circ R_c$ whose range lies inside $[\ell, 1 - \ell]$. -/
theorem isPiecewiseLambdaAffine_conj_intervalRot_of_gap {slope δ₀ c ℓ : ℝ}
    {f : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hf : IsPiecewiseLambdaAffine slope f)
    (hℓ_pos : 0 < ℓ) (hc0 : ℓ < c) (hc1 : ℓ < 1 - c)
    (hdisj : Disjoint (Metric.closedBall c ℓ) (Subtype.val '' Set.range (rotPerturb f δ₀))) :
    let g := rotPerturb (rotPerturb f δ₀ ∘ intervalRot c) (-c)
    IsPiecewiseLambdaAffine slope g ∧ ∀ y : Set.Ico (0 : ℝ) 1, (g y : ℝ) ∈ Set.Icc ℓ (1 - ℓ) := by
  classical
  intro g
  have hc : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hℓ_pos.trans hc0, by linarith⟩
  let h := rotPerturb f δ₀
  have hrange_gap : ∀ y : Set.Ico (0 : ℝ) 1, (g y : ℝ) ∈ Set.Icc ℓ (1 - ℓ) := by
    intro y
    let w := (h (intervalRot c y) : ℝ)
    have hw_Ico : w ∈ Set.Ico (0 : ℝ) 1 := (h (intervalRot c y)).2
    have hw_not_ball : w ∉ Metric.closedBall c ℓ :=
      Set.disjoint_right.mp hdisj ⟨h (intervalRot c y), ⟨intervalRot c y, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at hw_not_ball
    dsimp [g, h]
    rw [rotPerturb_apply, coe_intervalRot]
    change Int.fract (w + -c) ∈ Set.Icc ℓ (1 - ℓ)
    rw [← sub_eq_add_neg]
    rcases lt_or_ge c w with hcw | hwc
    · rw [abs_of_pos (sub_pos.mpr hcw)] at hw_not_ball
      rw [Int.fract_eq_self.mpr ⟨by linarith [hw_not_ball], by linarith [hw_Ico.2, hc.1]⟩]
      exact ⟨hw_not_ball.le, by linarith [hw_Ico.2, hc0]⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr hwc)] at hw_not_ball
      have hfract : Int.fract (w - c) = w - c + 1 := by
        have h1 : Int.fract (w - c) = Int.fract ((w - c) + (1 : ℤ)) :=
          (Int.fract_add_intCast (w - c) 1).symm
        rw [h1, Int.cast_one,
          Int.fract_eq_self.mpr ⟨by linarith [hw_Ico.1, hc.2], by linarith [hw_not_ball]⟩]
      rw [hfract]
      exact ⟨by linarith [hw_Ico.1, hc1], by linarith [hw_not_ball]⟩
  refine ⟨?_, hrange_gap⟩
  obtain ⟨k, hk, a, b, ha0, hak, ha_mono, hf_eq⟩ := isPiecewiseLambdaAffine_iff.mp hf
  let shiftPt : ℝ → ℝ := fun t ↦ if t < c then t + 1 - c else t - c
  let P : Finset ℝ := ({0, 1, 1 - c} : Finset ℝ) ∪ (Finset.univ.image a).image shiftPt
  have hP_bounds : ∀ t ∈ P, 0 ≤ t ∧ t ≤ 1 := by
    intro t ht
    simp only [P, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at ht
    rcases ht with (rfl | rfl | rfl) | ⟨_, ⟨j, rfl⟩, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · dsimp [shiftPt]
      split_ifs with hjc
      · have hj0 : 0 ≤ a j := by rw [← ha0]; exact ha_mono.monotone (Fin.zero_le _)
        exact ⟨by linarith [hc.2], by linarith⟩
      · have hj1 : a j ≤ 1 := by rw [← hak]; exact ha_mono.monotone (Fin.le_last _)
        exact ⟨by linarith, by linarith [hc.1]⟩
  have h0_mem : (0 : ℝ) ∈ P := by simp [P]
  have h1_mem : (1 : ℝ) ∈ P := by simp [P]
  have h1c_mem : (1 - c : ℝ) ∈ P := by simp [P]
  have hcard3 : 3 ≤ P.card := by
    have hsub3 : ({0, 1, 1 - c} : Finset ℝ) ⊆ P := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hcard_eq : ({0, 1, 1 - c} : Finset ℝ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]; linarith [hc.1]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨zero_ne_one, by linarith [hc.2]⟩
    linarith [Finset.card_le_card hsub3]
  let k' := P.card - 1
  have hk'2 : 2 ≤ k' := by omega
  have hcard_eq : P.card = k' + 1 := by omega
  let a' : Fin (k' + 1) → ℝ := P.orderEmbOfFin hcard_eq
  have ha'_mono : StrictMono a' := (P.orderEmbOfFin hcard_eq).strictMono
  have ha'0 : a' 0 = 0 := by
    change P.orderEmbOfFin hcard_eq ⟨0, by omega⟩ = 0
    rw [Finset.orderEmbOfFin_zero]
    exact le_antisymm (Finset.min'_le P 0 h0_mem)
      (Finset.le_min' P _ _ fun t ht ↦ (hP_bounds t ht).1)
  have ha'k : a' (Fin.last k') = 1 :=
    (Finset.orderEmbOfFin_last hcard_eq (by omega)).trans
      (le_antisymm (Finset.max'_le P _ _ fun t ht ↦ (hP_bounds t ht).2)
        (Finset.le_max' P 1 h1_mem))
  have hno_between : ∀ (j : Fin k') (t : ℝ), t ∈ P → ¬ (a' j.castSucc < t ∧ t < a' j.succ) := by
    intro j t ht ⟨h1, h2⟩
    have ht_range : t ∈ Set.range a' := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr ht
    obtain ⟨m, rfl⟩ := ht_range
    have hm1 : j.castSucc < m := ha'_mono.lt_iff_lt.mp h1
    have hm2 : m < j.succ := ha'_mono.lt_iff_lt.mp h2
    change j.1 < m.1 at hm1
    change m.1 < j.1 + 1 at hm2
    omega
  have hpiece : ∀ j : Fin k', ∃ b' : ℝ, ∀ y : Set.Ico (0 : ℝ) 1,
      (y : ℝ) ∈ Set.Ico (a' j.castSucc) (a' j.succ) → (g y : ℝ) = slope * (y : ℝ) + b' := by
    intro j
    have hlt_j : a' j.castSucc < a' j.succ := ha'_mono (Fin.castSucc_lt_succ : j.castSucc < j.succ)
    let mid := (a' j.castSucc + a' j.succ) / 2
    have hmid_mem : mid ∈ Set.Ioo (a' j.castSucc) (a' j.succ) := by
      dsimp [mid]; exact ⟨by linarith, by linarith⟩
    have h0_j : 0 ≤ a' j.castSucc := by rw [← ha'0]; exact ha'_mono.monotone (Fin.zero_le _)
    have h1_j : a' j.succ ≤ 1 := by rw [← ha'k]; exact ha'_mono.monotone (Fin.le_last _)
    have hmid_Ico : mid ∈ Set.Ico (0 : ℝ) 1 := by
      dsimp [mid]; exact ⟨by linarith, by linarith⟩
    let mid_sub : Set.Ico (0 : ℝ) 1 := ⟨mid, hmid_Ico⟩
    obtain ⟨i, hmid_i⟩ :=
      exists_partition_index_of_strictMono hk ha0 hak (intervalRot c mid_sub).2
    have hnot_1c : ¬ (a' j.castSucc < 1 - c ∧ 1 - c < a' j.succ) :=
      hno_between j (1 - c) h1c_mem
    have hbranch_side : a' j.succ ≤ 1 - c ∨ 1 - c ≤ a' j.castSucc := by
      by_contra! hboth
      exact hnot_1c ⟨hboth.2, hboth.1⟩
    have hrot_Ico : ∀ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∈ Set.Ico (a' j.castSucc) (a' j.succ) →
        (intervalRot c y : ℝ) ∈ Set.Ico (a i.castSucc) (a i.succ) := by
      intro y hy
      rcases hbranch_side with hle1c | hge1c
      · have hy_rot : (intervalRot c y : ℝ) = (y : ℝ) + c := by
          rw [coe_intervalRot,
            Int.fract_eq_self.mpr ⟨by linarith [y.2.1, hc.1], by linarith [hy.2]⟩]
        have hmid_rot : (intervalRot c mid_sub : ℝ) = mid + c := by
          rw [coe_intervalRot]
          exact Int.fract_eq_self.mpr ⟨by linarith [hmid_mem.1, h0_j, hc.1],
            by linarith [hmid_mem.2, hle1c]⟩
        rw [hy_rot]
        refine ⟨?_, ?_⟩
        · by_contra! hlt_lo
          have hai_ge_c : c ≤ a i.castSucc := by linarith [hy.1, h0_j, hlt_lo]
          have hmemP : a i.castSucc - c ∈ P := by
            simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; refine ⟨a i.castSucc, ⟨i.castSucc, rfl⟩, ?_⟩
            dsimp [shiftPt]; rw [ite_eq_right (not_lt.mpr hai_ge_c)]
          exact hno_between j _ hmemP
            ⟨by linarith [hy.1, hlt_lo], by linarith [hmid_i.1, hmid_rot, hmid_mem.2]⟩
        · by_contra! hge_hi
          have hai_ge_c : c ≤ a i.succ := by linarith [hmid_i.2, hmid_rot, hmid_mem.1, h0_j]
          have hmemP : a i.succ - c ∈ P := by
            simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; refine ⟨a i.succ, ⟨i.succ, rfl⟩, ?_⟩
            dsimp [shiftPt]; rw [ite_eq_right (not_lt.mpr hai_ge_c)]
          exact hno_between j _ hmemP
            ⟨by linarith [hmid_i.2, hmid_rot, hmid_mem.1], by linarith [hy.2, hge_hi]⟩
      · have hy_rot : (intervalRot c y : ℝ) = (y : ℝ) + c - 1 := by
          rw [coe_intervalRot]
          have h1 : Int.fract ((y : ℝ) + c) = Int.fract ((y : ℝ) + c + (-1 : ℤ)) :=
            (Int.fract_add_intCast ((y : ℝ) + c) (-1)).symm
          rw [h1, Int.cast_neg, Int.cast_one,
            Int.fract_eq_self.mpr ⟨by linarith [hy.1, hge1c], by linarith [y.2.2, hc.2]⟩]
          ring
        have hmid_rot : (intervalRot c mid_sub : ℝ) = mid + c - 1 := by
          rw [coe_intervalRot]
          have h1 : Int.fract (mid + c) = Int.fract (mid + c + (-1 : ℤ)) :=
            (Int.fract_add_intCast (mid + c) (-1)).symm
          rw [h1, Int.cast_neg, Int.cast_one,
            Int.fract_eq_self.mpr ⟨by linarith [hmid_mem.1, hge1c], by linarith [hmid_Ico.2, hc.2]⟩]
          ring
        rw [hy_rot]
        refine ⟨?_, ?_⟩
        · by_contra! hlt_lo
          have hai_lt_c : a i.castSucc < c := by linarith [hmid_i.1, hmid_rot, hmid_mem.2, h1_j]
          have hmemP : a i.castSucc + 1 - c ∈ P := by
            simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; refine ⟨a i.castSucc, ⟨i.castSucc, rfl⟩, ?_⟩
            dsimp [shiftPt]; rw [ite_eq_left hai_lt_c]
          exact hno_between j _ hmemP
            ⟨by linarith [hy.1, hlt_lo], by linarith [hmid_i.1, hmid_rot, hmid_mem.2]⟩
        · by_contra! hge_hi
          have hai_lt_c : a i.succ < c := by linarith [hy.2, hge_hi, h1_j]
          have hmemP : a i.succ + 1 - c ∈ P := by
            simp only [P, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
            right; refine ⟨a i.succ, ⟨i.succ, rfl⟩, ?_⟩
            dsimp [shiftPt]; rw [ite_eq_left hai_lt_c]
          exact hno_between j _ hmemP
            ⟨by linarith [hmid_i.2, hmid_rot, hmid_mem.1], by linarith [hy.2, hge_hi]⟩
    let d_shift : ℝ := if a' j.succ ≤ 1 - c then c else c - 1
    have hrot_eq : ∀ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∈ Set.Ico (a' j.castSucc) (a' j.succ) →
        (intervalRot c y : ℝ) = (y : ℝ) + d_shift := by
      intro y hy
      dsimp [d_shift]
      rw [coe_intervalRot]
      rcases hbranch_side with hle1c | hge1c
      · rw [ite_eq_left hle1c,
          Int.fract_eq_self.mpr ⟨by linarith [y.2.1, hc.1], by linarith [hy.2]⟩]
      · have hnot : ¬ a' j.succ ≤ 1 - c := not_le.mpr (lt_of_le_of_lt hge1c hlt_j)
        rw [ite_eq_right hnot]
        have h1 : Int.fract ((y : ℝ) + c) = Int.fract ((y : ℝ) + c + (-1 : ℤ)) :=
          (Int.fract_add_intCast ((y : ℝ) + c) (-1)).symm
        rw [h1, Int.cast_neg, Int.cast_one,
          Int.fract_eq_self.mpr ⟨by linarith [hy.1, hge1c], by linarith [y.2.2, hc.2]⟩]
        ring
    let L : ℝ → ℝ := fun t ↦ slope * (t + d_shift) + b i + δ₀ - c
    have hg_fract : ∀ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∈ Set.Ico (a' j.castSucc) (a' j.succ) →
        (g y : ℝ) = Int.fract (L (y : ℝ)) := by
      intro y hy
      dsimp [g]
      rw [rotPerturb_apply, coe_intervalRot, Function.comp_apply, rotPerturb_apply,
        coe_intervalRot, hf_eq i _ (hrot_Ico y hy), hrot_eq y hy]
      have harg : Int.fract (slope * ((y : ℝ) + d_shift) + b i + δ₀) + -c =
          L (y : ℝ) + ((-⌊slope * ((y : ℝ) + d_shift) + b i + δ₀⌋ : ℤ) : ℝ) := by
        dsimp [L]
        rw [← Int.self_sub_floor, Int.cast_neg]
        ring
      rw [harg, Int.fract_add_intCast]
    have hL_not_int : ∀ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∈ Set.Ico (a' j.castSucc) (a' j.succ) →
        ∀ m : ℤ, L (y : ℝ) ≠ (m : ℝ) := by
      intro y hy m hm
      have hgy := hg_fract y hy
      rw [hm, Int.fract_intCast] at hgy
      linarith [(hrange_gap y).1, hℓ_pos]
    let m₀ : ℤ := ⌊L mid⌋
    have hm₀_eq : ∀ y : Set.Ico (0 : ℝ) 1, (y : ℝ) ∈ Set.Ico (a' j.castSucc) (a' j.succ) →
        ⌊L (y : ℝ)⌋ = m₀ := by
      intro y hy
      have hm₀_lo : (m₀ : ℝ) < L mid :=
        lt_of_le_of_ne (Int.floor_le _) (hL_not_int mid_sub ⟨hmid_mem.1.le, hmid_mem.2⟩ m₀).symm
      have hm₀_hi : L mid < (m₀ : ℝ) + 1 := Int.lt_floor_add_one _
      have hy_lo : (m₀ : ℝ) < L (y : ℝ) := by
        by_contra! hle
        obtain ⟨s, hs, hLs⟩ := intermediate_value_uIcc (a := (y : ℝ)) (b := mid)
          (by fun_prop : Continuous L).continuousOn
          ⟨(min_le_left _ _).trans hle, hm₀_lo.le.trans (le_max_right _ _)⟩
        have hs_Ico : s ∈ Set.Ico (a' j.castSucc) (a' j.succ) := by
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hy.1.trans h1, h2.trans_lt hmid_mem.2⟩
          · exact ⟨hmid_mem.1.le.trans h1, h2.trans_lt hy.2⟩
        have hs_01 : s ∈ Set.Ico (0 : ℝ) 1 := by
          have h0 : 0 ≤ a' j.castSucc := by rw [← ha'0]; exact ha'_mono.monotone (Fin.zero_le _)
          have h1 : a' j.succ ≤ 1 := by rw [← ha'k]; exact ha'_mono.monotone (Fin.le_last _)
          exact ⟨h0.trans hs_Ico.1, hs_Ico.2.trans_le h1⟩
        exact hL_not_int ⟨s, hs_01⟩ hs_Ico m₀ hLs
      have hy_hi : L (y : ℝ) < (m₀ : ℝ) + 1 := by
        by_contra! hge
        obtain ⟨s, hs, hLs⟩ := intermediate_value_uIcc (a := mid) (b := (y : ℝ))
          (by fun_prop : Continuous L).continuousOn
          ⟨(min_le_left _ _).trans hm₀_hi.le, hge.trans (le_max_right _ _)⟩
        have hs_Ico : s ∈ Set.Ico (a' j.castSucc) (a' j.succ) := by
          rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨hmid_mem.1.le.trans h1, h2.trans_lt hy.2⟩
          · exact ⟨hy.1.trans h1, h2.trans_lt hmid_mem.2⟩
        have hs_01 : s ∈ Set.Ico (0 : ℝ) 1 := by
          have h0 : 0 ≤ a' j.castSucc := by rw [← ha'0]; exact ha'_mono.monotone (Fin.zero_le _)
          have h1 : a' j.succ ≤ 1 := by rw [← ha'k]; exact ha'_mono.monotone (Fin.le_last _)
          exact ⟨h0.trans hs_Ico.1, hs_Ico.2.trans_le h1⟩
        have hLs' : L s = ((m₀ + 1 : ℤ) : ℝ) := by push_cast; exact hLs
        exact hL_not_int ⟨s, hs_01⟩ hs_Ico (m₀ + 1) hLs'
      exact Int.floor_eq_iff.mpr ⟨hy_lo.le, hy_hi⟩
    refine ⟨slope * d_shift + b i + δ₀ - c - (m₀ : ℝ), fun y hy ↦ ?_⟩
    rw [hg_fract y hy, Int.fract, hm₀_eq y hy]
    dsimp [L]; ring
  choose b' hb' using hpiece
  exact isPiecewiseLambdaAffine_iff.mpr ⟨k', hk'2, a', b', ha'0, ha'k, ha'_mono, hb'⟩

end GapRotation

/-! ### 3. Boundary Periodic Points and Asymptotic Periodicity Transfer -/

section DynamicalEquivalence

/-- The subtype inclusion $[0, 1) \hookrightarrow \mathbb{R}$ is a topological embedding. -/
theorem isEmbedding_Ico_val : Topology.IsEmbedding (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) :=
  ⟨⟨rfl⟩, Subtype.val_injective⟩

private def gWord {k : ℕ} (Φ : Fin k → ℝ → ℝ) : ∀ {p : ℕ}, (Fin p → Fin k) → ℝ → ℝ → ℝ
  | 0, _, _, x => x
  | p + 1, ω, δ, x => Φ (ω (Fin.last p)) (gWord Φ (ω ∘ Fin.castSucc) δ x) + δ

private lemma gWord_sub_of_affine {k : ℕ} {slope : ℝ} (hsl1 : slope ≠ 1) {b : Fin k → ℝ}
    {p : ℕ} (ω : Fin p → Fin k) (δ₁ δ₂ x : ℝ) :
    gWord (fun i x ↦ slope * x + b i) ω δ₁ x - gWord (fun i x ↦ slope * x + b i) ω δ₂ x =
      ((1 - slope ^ p) / (1 - slope)) * (δ₁ - δ₂) := by
  have h1s : 1 - slope ≠ 0 := sub_ne_zero.mpr hsl1.symm
  induction p with
  | zero => simp [gWord]
  | succ p ih =>
    simp only [gWord]
    have hstep : (slope * gWord (fun i x ↦ slope * x + b i) (ω ∘ Fin.castSucc) δ₁ x +
        b (ω (Fin.last p)) + δ₁) -
        (slope * gWord (fun i x ↦ slope * x + b i) (ω ∘ Fin.castSucc) δ₂ x +
          b (ω (Fin.last p)) + δ₂) =
        (δ₁ - δ₂) + slope * (gWord (fun i x ↦ slope * x + b i) (ω ∘ Fin.castSucc) δ₁ x -
          gWord (fun i x ↦ slope * x + b i) (ω ∘ Fin.castSucc) δ₂ x) := by ring
    rw [hstep, ih (ω ∘ Fin.castSucc)]
    have hpow : (1 : ℝ) + slope * ((1 - slope ^ p) / (1 - slope)) =
        (1 - slope ^ (p + 1)) / (1 - slope) := by
      field_simp [h1s]; ring
    calc (δ₁ - δ₂) + slope * (((1 - slope ^ p) / (1 - slope)) * (δ₁ - δ₂))
        = (1 + slope * ((1 - slope ^ p) / (1 - slope))) * (δ₁ - δ₂) := by ring
      _ = ((1 - slope ^ (p + 1)) / (1 - slope)) * (δ₁ - δ₂) := by rw [hpow]

/-- If $g : [0, 1) \to [0, 1)$ is piecewise $\lambda$-affine with $-1 < \lambda < 1$ and maps into
$[\ell, 1 - \ell]$, then for any point $w_0 \in [0, 1)$, the set of parameters
$\delta \in (-\ell, \ell)$ for which $w_0$ is periodic under $R_\delta \circ g$ is countable. -/
theorem countable_setOf_mem_periodicPts_rotPerturb {slope ℓ : ℝ}
    (hsl1 : -1 < slope) (hsl2 : slope < 1)
    {g : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1} (hg : IsPiecewiseLambdaAffine slope g)
    (hg_gap : ∀ y : Set.Ico (0 : ℝ) 1, (g y : ℝ) ∈ Set.Icc ℓ (1 - ℓ))
    (w₀ : Set.Ico (0 : ℝ) 1) :
    {δ ∈ Set.Ioo (-ℓ) ℓ | w₀ ∈ Function.periodicPts (rotPerturb g δ)}.Countable := by
  classical
  obtain ⟨k, hk, a, b, ha0, hak, ha_mono, hg_eq⟩ := isPiecewiseLambdaAffine_iff.mp hg
  let Φ : Fin k → ℝ → ℝ := fun i x ↦ slope * x + b i
  have hsub_union :
      {δ ∈ Set.Ioo (-ℓ) ℓ | w₀ ∈ Function.periodicPts (rotPerturb g δ)} ⊆
        ⋃ (p : ℕ) (_ : 1 ≤ p) (ω : Fin p → Fin k),
          {δ : ℝ | gWord Φ ω δ (w₀ : ℝ) = (w₀ : ℝ)} := by
    intro δ ⟨hδ_Ioo, hw₀⟩
    obtain ⟨p, hp, hper⟩ := hw₀
    have hex_ω : ∀ r : ℕ, ∃ ω : Fin r → Fin k,
        ((rotPerturb g δ)^[r] w₀ : ℝ) = gWord Φ ω δ (w₀ : ℝ) := by
      intro r
      induction r with
      | zero => exact ⟨Fin.elim0, rfl⟩
      | succ r ih =>
        obtain ⟨ω, hω⟩ := ih
        let y := (rotPerturb g δ)^[r] w₀
        obtain ⟨i, hyi⟩ := exists_partition_index_of_strictMono hk ha0 hak y.2
        refine ⟨Fin.snoc ω i, ?_⟩
        rw [Function.iterate_succ_apply', rotPerturb_apply, coe_intervalRot]
        have hgy_bounds := hg_gap y
        have hsum_Ico : (g y : ℝ) + δ ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by linarith [hgy_bounds.1, hδ_Ioo.1], by linarith [hgy_bounds.2, hδ_Ioo.2]⟩
        rw [Int.fract_eq_self.mpr hsum_Ico, hg_eq i y hyi]
        simp only [gWord, Fin.snoc_last, Fin.snoc_comp_castSucc]
        change slope * ((rotPerturb g δ)^[r] w₀ : ℝ) + b i + δ =
          Φ i (gWord Φ ω δ (w₀ : ℝ)) + δ
        rw [hω]
    obtain ⟨ω, hω⟩ := hex_ω p
    refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, Set.mem_iUnion.mpr ⟨ω, ?_⟩⟩⟩
    rw [Set.mem_ofPred_eq, ← hω, hper.eq]
  refine (Set.countable_iUnion fun p ↦ Set.countable_iUnion fun hp ↦
    Set.countable_iUnion fun ω ↦ ?_).mono hsub_union
  rcases p with _ | p'
  · omega
  refine Set.Subsingleton.countable fun δ₁ hδ₁ δ₂ hδ₂ ↦ ?_
  rw [Set.mem_ofPred_eq] at hδ₁ hδ₂
  have hsub0 : gWord Φ ω δ₁ (w₀ : ℝ) - gWord Φ ω δ₂ (w₀ : ℝ) = 0 := by linarith
  have haff : gWord Φ ω δ₁ (w₀ : ℝ) - gWord Φ ω δ₂ (w₀ : ℝ) =
      ((1 - slope ^ (p' + 1)) / (1 - slope)) * (δ₁ - δ₂) :=
    gWord_sub_of_affine hsl2.ne ω δ₁ δ₂ (w₀ : ℝ)
  have hpow_lt : |slope ^ (p' + 1)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg slope) (abs_lt.mpr ⟨hsl1, hsl2⟩) (Nat.succ_ne_zero p')
  have hcoeff_ne : (1 - slope ^ (p' + 1)) / (1 - slope) ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr fun h ↦ by linarith [(abs_lt.mp hpow_lt).2])
      (sub_ne_zero.mpr hsl2.ne')
  have hdiff0 : δ₁ - δ₂ = 0 := (mul_eq_zero.mp (haff.symm.trans hsub0)).resolve_left hcoeff_ne
  exact sub_eq_zero.mp hdiff0

private lemma continuousAt_intervalRot_of_ne {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1)
    {w : Set.Ico (0 : ℝ) 1} (hw : (w : ℝ) ≠ 1 - c) :
    ContinuousAt (intervalRot c) w := by
  rcases lt_or_gt_of_ne hw with hlt | hgt
  · have hev : ∀ᶠ u : Set.Ico (0 : ℝ) 1 in nhds w, (intervalRot c u : ℝ) = (u : ℝ) + c := by
      filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds hlt] with u hu
      have hu' : (u : ℝ) < 1 - c := hu
      rw [coe_intervalRot, Int.fract_eq_self.mpr ⟨by linarith [u.2.1, hc.1], by linarith⟩]
    rw [isEmbedding_Ico_val.continuousAt_iff]
    exact ContinuousAt.congr (continuous_subtype_val.continuousAt.add continuousAt_const)
      (hev.mono fun _ h ↦ h.symm)
  · have hev : ∀ᶠ u : Set.Ico (0 : ℝ) 1 in nhds w,
        (intervalRot c u : ℝ) = (u : ℝ) + c - 1 := by
      filter_upwards [(isOpen_Ioi.preimage continuous_subtype_val).mem_nhds hgt] with u hu
      have hu' : 1 - c < (u : ℝ) := hu
      rw [coe_intervalRot]
      have h1 : Int.fract ((u : ℝ) + c) = Int.fract ((u : ℝ) + c + (-1 : ℤ)) :=
        (Int.fract_add_intCast ((u : ℝ) + c) (-1)).symm
      rw [h1, Int.cast_neg, Int.cast_one,
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [u.2.2, hc.2]⟩]
      ring
    rw [isEmbedding_Ico_val.continuousAt_iff]
    exact ContinuousAt.congr
      ((continuous_subtype_val.continuousAt.add continuousAt_const).sub continuousAt_const)
      (hev.mono fun _ h ↦ h.symm)

/-- Let $g = R_{-c} \circ h \circ R_c$ map $[0, 1)$ into $[\ell, 1 - \ell]$ with $c \in (0, 1)$,
and let $\delta \in (-\ell, \ell)$. If $1 - c$ is not periodic for $g_\delta = R_\delta \circ g$ and
$g_\delta$ is asymptotically periodic, then $h_\delta = R_\delta \circ h$ is also asymptotically
periodic. -/
theorem isAsymptoticallyPeriodic_rotPerturb_of_conj_gap {c ℓ δ : ℝ}
    {h : Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1}
    (hc : c ∈ Set.Ioo (0 : ℝ) 1) (hδ : δ ∈ Set.Ioo (-ℓ) ℓ)
    (hg_gap : ∀ y : Set.Ico (0 : ℝ) 1,
      (rotPerturb (h ∘ intervalRot c) (-c) y : ℝ) ∈ Set.Icc ℓ (1 - ℓ))
    (hnot_per : (⟨1 - c, by linarith [hc.2], by linarith [hc.1]⟩ : Set.Ico (0 : ℝ) 1) ∉
      Function.periodicPts (rotPerturb (rotPerturb (h ∘ intervalRot c) (-c)) δ))
    (hg_ap : IsAsymptoticallyPeriodic (rotPerturb (rotPerturb (h ∘ intervalRot c) (-c)) δ)) :
    IsAsymptoticallyPeriodic (rotPerturb h δ) := by
  let g := rotPerturb (h ∘ intervalRot c) (-c)
  let Th := rotPerturb h δ
  let Tg := rotPerturb g δ
  let e := intervalRotEquiv c
  have hconj : ∀ y : Set.Ico (0 : ℝ) 1, e (Tg y) = Th (e y) := by
    intro y
    simp only [e, Tg, Th, g, intervalRotEquiv_apply, rotPerturb_apply, Function.comp_apply]
    rw [intervalRot_apply_intervalRot, intervalRot_apply_intervalRot]
    have hsum : c + δ + -c = δ := by ring
    rw [hsum]
  have hconj_iter : ∀ (n : ℕ) (y : Set.Ico (0 : ℝ) 1), e (Tg^[n] y) = Th^[n] (e y) := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply' Tg, Function.iterate_succ_apply' Th, hconj, ih y]
  have habs_δ : |δ| < ℓ := abs_lt.mpr hδ
  have hTg_range : ∀ y : Set.Ico (0 : ℝ) 1, (Tg y : ℝ) ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
    intro y
    dsimp [Tg]
    have hgy := hg_gap y
    have hlo : 0 < (g y : ℝ) + δ := by linarith [hgy.1, neg_abs_le δ]
    have hhi : (g y : ℝ) + δ < 1 := by linarith [hgy.2, le_abs_self δ]
    rw [rotPerturb_apply, coe_intervalRot, Int.fract_eq_self.mpr ⟨hlo.le, hhi⟩]
    exact ⟨by linarith [hgy.1, neg_abs_le δ], by linarith [hgy.2, le_abs_self δ]⟩
  rw [isAsymptoticallyPeriodic_iff] at hg_ap ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [finite_setOf_isPeriodicOrbit_iff] at hg_ap ⊢
    refine (hg_ap.1.image e).subset fun w ⟨p, hp, hwp⟩ ↦
      ⟨e.symm w, ⟨p, hp, ?_⟩, e.apply_symm_apply w⟩
    apply e.injective
    rw [hconj_iter, e.apply_symm_apply]
    exact hwp.eq
  · let y₀ := e.symm (Th x)
    obtain ⟨z, hz_per, hz_orb⟩ := isPeriodicOrbit_iff.mp (hg_ap.2 y₀)
    obtain ⟨p, hp, hzp⟩ := hz_per
    refine isPeriodicOrbit_iff.mpr ⟨e z, ⟨p, hp, ?_⟩, ?_⟩
    · change Th^[p] (e z) = e z
      rw [← hconj_iter, hzp.eq]
    · let O_g := Set.range fun n : ℕ ↦ Tg^[n] z
      have hw₁c_not_O : ∀ w ∈ O_g, (w : ℝ) ≠ 1 - c := by
        rintro w ⟨n, rfl⟩ hval
        apply hnot_per
        have hw_eq : Tg^[n] z = ⟨1 - c, by linarith [hc.2], by linarith [hc.1]⟩ := Subtype.ext hval
        rw [← hw_eq]
        exact ⟨p, hp, by
          change Tg^[p] (Tg^[n] z) = Tg^[n] z
          rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hzp.eq]⟩
      let K₀ : Set (Set.Ico (0 : ℝ) 1) := {w | (w : ℝ) ∈ Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|)}
      have hK₀_comp : IsCompact K₀ := by
        have hsub : Subtype.val '' K₀ = Set.Icc (ℓ - |δ|) (1 - ℓ + |δ|) := by
          ext u
          simp only [Set.mem_image, K₀, Set.mem_ofPred_eq]
          refine ⟨fun ⟨w, hw, hwu⟩ ↦ hwu ▸ hw, fun hu ↦ ?_⟩
          have hu01 : u ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
          exact ⟨⟨u, hu01⟩, hu, rfl⟩
        exact isEmbedding_Ico_val.isCompact_iff.mpr (hsub ▸ isCompact_Icc)
      rw [← omegaLimitPt_iterate Th 1 x, Function.iterate_one]
      have hTh_eq : (fun n : ℕ ↦ Th^[n] (Th x)) = fun n : ℕ ↦ e (Tg^[n] y₀) := by
        ext n; dsimp [y₀]; rw [hconj_iter, e.apply_symm_apply]
      have he_eq : ∀ w : Set.Ico (0 : ℝ) 1, (w : ℝ) ≠ 1 - c → ContinuousAt e w := fun w hw ↦
        (continuousAt_intervalRot_of_ne hc hw).congr
          (Filter.Eventually.of_forall fun u ↦ (intervalRotEquiv_apply c u).symm)
      have hlim_eq : omegaLimitPt Th (Th x) = e '' O_g := by
        apply Set.Subset.antisymm
        · intro u hu
          rw [mem_omegaLimitPt_iff_mapClusterPt, hTh_eq] at hu
          obtain ⟨φ, hφ_mono, hφ_tend⟩ := subseq_tendsto_of_neBot hu
          obtain ⟨w_lim, _, ψ, hψ_mono, hψ_tend⟩ :=
            hK₀_comp.isSeqCompact (x := fun n ↦ Tg^[φ (n + 1)] y₀) fun n ↦ by
              have hpos : 1 ≤ φ (n + 1) := (Nat.le_add_left 1 n).trans (hφ_mono.id_le (n + 1))
              have hsplit : φ (n + 1) = (φ (n + 1) - 1) + 1 := by omega
              rw [hsplit, Function.iterate_succ_apply']; exact hTg_range _
          have hw_O : w_lim ∈ O_g := by
            have hcl : MapClusterPt w_lim atTop (fun n ↦ Tg^[n] y₀) :=
              MapClusterPt.of_comp
                (StrictMono.tendsto_atTop
                  (fun a b hab ↦ hφ_mono (Nat.add_lt_add_right (hψ_mono hab) 1)))
                hψ_tend.mapClusterPt
            have hmem : w_lim ∈ omegaLimitPt Tg y₀ := mem_omegaLimitPt_iff_mapClusterPt.mpr hcl
            rwa [hz_orb] at hmem
          have he_cont_w : ContinuousAt e w_lim := he_eq w_lim (hw₁c_not_O w_lim hw_O)
          have he_tend : Tendsto (fun n ↦ e (Tg^[φ (ψ n + 1)] y₀)) atTop (nhds (e w_lim)) :=
            he_cont_w.tendsto.comp hψ_tend
          have hu_tend : Tendsto (fun n ↦ e (Tg^[φ (ψ n + 1)] y₀)) atTop (nhds u) :=
            hφ_tend.comp
              (StrictMono.tendsto_atTop fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1)
          exact ⟨w_lim, hw_O, tendsto_nhds_unique he_tend hu_tend⟩
        · rintro _ ⟨w, hwO, rfl⟩
          have hw_lim : w ∈ omegaLimitPt Tg y₀ := by rw [hz_orb]; exact hwO
          obtain ⟨φ, hφ_mono, hφ_tend⟩ :=
            subseq_tendsto_of_neBot (mem_omegaLimitPt_iff_mapClusterPt.mp hw_lim)
          have he_cont_w : ContinuousAt e w := he_eq w (hw₁c_not_O w hwO)
          have he_tend : Tendsto ((fun n ↦ Th^[n] (Th x)) ∘ φ) atTop (nhds (e w)) := by
            rw [hTh_eq]
            exact he_cont_w.tendsto.comp hφ_tend
          rw [mem_omegaLimitPt_iff_mapClusterPt]
          exact MapClusterPt.of_comp hφ_mono.tendsto_atTop he_tend.mapClusterPt
      rw [hlim_eq]
      ext u
      simp only [Set.mem_image, O_g, Set.mem_range]
      refine ⟨fun ⟨_, ⟨n, rfl⟩, hu⟩ ↦ ⟨n, (hconj_iter n z).symm.trans hu⟩, fun ⟨n, hn⟩ ↦ ?_⟩
      have hmemO : Tg^[n] z ∈ Set.range fun m : ℕ ↦ Tg^[m] z := ⟨n, rfl⟩
      exact ⟨Tg^[n] z, hmemO, (hconj_iter n z).trans hn⟩

end DynamicalEquivalence

end Papers.arxiv_2211_14140
