module

/- Source paper attribution (adapted work):
   Adapted from: Mumtaz Hussain, Bixuan Li, and Nikita Shulga, "A Hausdorff dimension analysis
   of sets with the product of consecutive vs single partial quotients in continued fractions",
   arXiv:2208.09091 (v1), https://arxiv.org/abs/2208.09091. Copyright (c) 2022 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization; no endorsement by the authors is implied.
-/

public import Papers.arxiv_2208_09091.CriticalExponents.Defs
public import Papers.arxiv_2208_09091.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2208_09091.CriticalExponents.Limits

/-!
# Hausdorff Dimension Upper Bounds via Cylinder Tail-Union Coverings

Covering-based Hausdorff dimension upper bounds for `arXiv:2208.09091v1` (Sections 1, 3.1, 4.1,
4.2, and 5), built uniformly on cylinder tail unions and geometric decay of continuant stage
partition sums above critical pressure roots:

1. **Cylinder tail-union diameter and membership estimates**: exact extended and metric diameters
   of `cylinderTailUnion`, together with 1-step and 2-step real-threshold membership and extended
   diameter bounds for `gaussWordSeq w` and `gaussWordSeq (Fin.snoc w d)`.
2. **Wang–Wu single-quotient upper bounds**: exponential upper bounds
   `dimH_singleQuotientSet_mul_pow_le` and `dimH_singleQuotientSet_pow_le`, and the asymptotic
   lower-growth-rate upper bound `dimH_singleQuotientSet_le_of_le_liminf_expLogRate`.
3. **Consecutive-band upper bounds**: upper bounds `dimH_consecBandSet_le_singleCritExp`,
   `dimH_consecBandSet_le_mixedCritExp`, `dimH_consecBandSet_le`, and `dimH_unitConsecBandSet_le`
   establishing $\dim_H E_{c_1, c_2}(A_1, A_2) \le \min \{s_{A_1}, g_{A_1 A_2, A_1}\}$.
4. **Bounded consecutive-product sets ($U_1$, $U_2$) and mixed upper bounds**: definition and API
   of `boundedConsecProductSet`, inclusions from `consecVsSingleSet` and `expConsecVsSingleSet`,
   and upper bounds `dimH_boundedConsecProductSet_le`, `dimH_expConsecVsSingleSet_le_mixedCritExp`,
   and `dimH_consecVsSingleSet_le_mixedCritExp`.
5. **Huang–Wu–Xu consecutive-product upper bounds**: decomposition of `consecProductSet` into
   `singleQuotientSet` and `boundedConsecProductSet` at threshold $B^s$, establishing
   `dimH_consecProductSet_pow_le`, `dimH_consecProductSet_mul_pow_le`,
   `dimH_expConsecVsSingleSet_le_prodCritExp`, `dimH_consecProductSet_le_of_le_liminf_expLogRate`,
   and `dimH_consecVsSingleSet_le_prodCritExp`.

## Main declarations

- Tail-union bounds: `ediam_cylinderTailUnion`, `diam_cylinderTailUnion`,
  `mem_cylinderTailUnion_gaussWordSeq_ceil`,
  `ediam_cylinderTailUnion_gaussWordSeq_ceil_le`,
  `mem_cylinderTailUnion_snoc_ceil`,
  `ediam_cylinderTailUnion_snoc_ceil_le`.
- Single-quotient upper bounds: `singleQuotientSet_anti_eventually`,
  `dimH_singleQuotientSet_mul_pow_le`, `dimH_singleQuotientSet_pow_le`,
  `dimH_singleQuotientSet_le_of_le_liminf_expLogRate`.
- Consecutive-band upper bounds: `consecBandSet_subset_singleQuotientSet`,
  `dimH_consecBandSet_le_singleCritExp`,
  `dimH_consecBandSet_le_mixedCritExp`, `dimH_consecBandSet_le`,
  `dimH_unitConsecBandSet_le_of_mul_gt_one`,
  `dimH_unitConsecBandSet_le`.
- Bounded consecutive-product upper bounds: `boundedConsecProductSet`,
  `consecVsSingleSet_subset_boundedConsecProductSet`,
  `expConsecVsSingleSet_subset_boundedConsecProductSet`,
  `dimH_boundedConsecProductSet_le`,
  `dimH_expConsecVsSingleSet_le_mixedCritExp`,
  `dimH_consecVsSingleSet_le_mixedCritExp`.
- Consecutive-product upper bounds: `consecProductSet_anti_eventually`,
  `consecVsSingleSet_subset_consecProductSet`,
  `expConsecVsSingleSet_subset_consecProductSet`,
  `dimH_consecProductSet_pow_le`, `dimH_consecProductSet_mul_pow_le`,
  `dimH_expConsecVsSingleSet_le_prodCritExp`,
  `dimH_consecProductSet_le_of_le_liminf_expLogRate`,
  `dimH_consecVsSingleSet_le_prodCritExp`.

## Source correspondence

- `arXiv:2208.09091v1`, `\label{WaWu}` (part (iii), upper bound):
  `dimH_singleQuotientSet_mul_pow_le`, `dimH_singleQuotientSet_pow_le`,
  `dimH_singleQuotientSet_le_of_le_liminf_expLogRate`.
- `\label{HWXthm}` (part (iii), upper bound): `dimH_consecProductSet_pow_le`,
  `dimH_consecProductSet_mul_pow_le`, `dimH_consecProductSet_le_of_le_liminf_expLogRate`.
- `\label{dim E(A_1,A_2)}` (Section 3.1, lines 1039–1100): `dimH_consecBandSet_le_singleCritExp`,
  `dimH_consecBandSet_le_mixedCritExp`, `dimH_consecBandSet_le`, `dimH_unitConsecBandSet_le`.
- `\label{specific}` and `\label{subsection42}` (Sections 4.1–4.2, lines 1436–1503):
  `boundedConsecProductSet`, `expConsecVsSingleSet_subset_boundedConsecProductSet`,
  `dimH_boundedConsecProductSet_le`, `dimH_expConsecVsSingleSet_le_mixedCritExp`,
  `dimH_expConsecVsSingleSet_le_prodCritExp`.
- `\label{general}` and `\label{FPhi1Phi2}` (Section 5, Cases 1–2 upper bounds, lines 1580–1591 and
  1641–1649): `consecVsSingleSet_subset_boundedConsecProductSet`,
  `dimH_consecVsSingleSet_le_prodCritExp`, `dimH_consecVsSingleSet_le_mixedCritExp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2208_09091

open GenContFract

/-! ### Section 1: Cylinder Tail-Union Diameter Bounds and Covering Skeleton -/

section TailUnionBounds

/-- Exact extended diameter of `cylinderTailUnion a n M` for positive prefixes and `1 ≤ M`. -/
theorem ediam_cylinderTailUnion {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    Metric.ediam (cylinderTailUnion a n M) = ENNReal.ofReal
      (1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ)))) := by
  rw [← volume_cylinderTailUnion ha hM]
  rcases Nat.even_or_odd n with he | ho
  · rw [cylinderTailUnion_of_even ha he hM, Real.ediam_Ioc, Real.volume_Ioc]
  · rw [cylinderTailUnion_of_odd ha ho hM, Real.ediam_Ico, Real.volume_Ico]

/-- Exact metric diameter of `cylinderTailUnion a n M` for positive prefixes and `1 ≤ M`. -/
theorem diam_cylinderTailUnion {a : ℕ → ℕ} {n M : ℕ}
    (ha : ∀ j, 1 ≤ j → j ≤ n → 1 ≤ a j) (hM : 1 ≤ M) :
    Metric.diam (cylinderTailUnion a n M) =
      1 / ((cfDenSeq a n : ℝ) * ((M : ℝ) * (cfDenSeq a n : ℝ) + (cfDenPrev a n : ℝ))) := by
  have hq : (0 : ℝ) < cfDenSeq a n := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev a n := Nat.cast_nonneg _
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Metric.diam, ediam_cylinderTailUnion ha hM, ENNReal.toReal_ofReal (by positivity)]

/-- Every `x ∈ [0, 1)` whose first `m` partial quotients match `w` and whose `(m + 1)`-st partial
quotient satisfies `L ≤ cfDigit x (m + 1)` (`0 < L`) belongs to
`cylinderTailUnion (gaussWordSeq w) m ⌈L⌉₊`. -/
theorem mem_cylinderTailUnion_gaussWordSeq_ceil {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i)
    {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hd : ∀ i : Fin m, cfDigit x (i.1 + 1) = w i) (hge : L ≤ (cfDigit x (m + 1) : ℝ)) :
    x ∈ cylinderTailUnion (gaussWordSeq w) m ⌈L⌉₊ := by
  let d : ℕ := cfDigit x (m + 1)
  have hceil_le : ⌈L⌉₊ ≤ d := Nat.ceil_le.mpr hge
  have hd_pos : 1 ≤ d := (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hL).ne').trans hceil_le
  rw [cylinderTailUnion_def]
  refine mem_iUnion₂.mpr ⟨d, hceil_le, mem_cylinder_of_cfDigit_eq hx ?_ ?_⟩
  · intro j _ hjm
    rcases eq_or_lt_of_le hjm with rfl | hlt
    · simpa using hd_pos
    · rw [Function.update_of_ne (by omega)]
      exact one_le_gaussWordSeq hw j
  · intro k hk1 hkm
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · simp [d]
    · rw [Function.update_of_ne (by omega), gaussWordSeq_of_mem w hk1 (by omega)]
      simpa [Nat.sub_add_cancel hk1] using hd ⟨k - 1, by omega⟩

/-- Extended diameter upper bound for the real-threshold cylinder tail union (`0 < L`):
`Metric.ediam (cylinderTailUnion (gaussWordSeq w) m ⌈L⌉₊) ≤
  ENNReal.ofReal (1 / (L * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2))`. -/
theorem ediam_cylinderTailUnion_gaussWordSeq_ceil_le {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i)
    {L : ℝ} (hL : 0 < L) :
    Metric.ediam (cylinderTailUnion (gaussWordSeq w) m ⌈L⌉₊) ≤
      ENNReal.ofReal (1 / (L * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2)) := by
  have ha : ∀ j, 1 ≤ j → j ≤ m → 1 ≤ gaussWordSeq w j := fun j _ _ ↦ one_le_gaussWordSeq hw j
  have hM : 1 ≤ ⌈L⌉₊ := Nat.ceil_pos.mpr hL
  rw [ediam_cylinderTailUnion ha hM]
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w) m := Nat.cast_pos.mpr (cfDenSeq_pos ha)
  have hqp : (0 : ℝ) ≤ cfDenPrev (gaussWordSeq w) m := Nat.cast_nonneg _
  have hL_le : L ≤ (⌈L⌉₊ : ℝ) := Nat.le_ceil L
  refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
  calc L * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2
      ≤ (⌈L⌉₊ : ℝ) * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)
    _ ≤ (cfDenSeq (gaussWordSeq w) m : ℝ) *
          ((⌈L⌉₊ : ℝ) * (cfDenSeq (gaussWordSeq w) m : ℝ) +
            (cfDenPrev (gaussWordSeq w) m : ℝ)) := by
        nlinarith [mul_nonneg hq.le hqp]

private lemma one_le_snoc {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i) {d : ℕ} (hd : 1 ≤ d) :
    ∀ i : Fin (m + 1), 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) w d i := by
  refine Fin.lastCases (motive := fun i ↦ 1 ≤ Fin.snoc (α := fun _ ↦ ℕ) w d i) ?_ ?_
  · simpa using hd
  · intro i
    simpa using hw i

private lemma mul_cfDenSeq_le_cfDenSeq_snoc {m : ℕ} (w : Fin m → ℕ) (d : ℕ) :
    d * cfDenSeq (gaussWordSeq w) m ≤ cfDenSeq (gaussWordSeq (Fin.snoc w d)) (m + 1) := by
  have hlast : gaussWordSeq (Fin.snoc w d) (m + 1) = d := by
    simpa using gaussWordSeq_succ (Fin.snoc (α := fun _ ↦ ℕ) w d) (Fin.last m)
  have hpre : cfDenSeq (gaussWordSeq (Fin.snoc w d)) m = cfDenSeq (gaussWordSeq w) m :=
    cfDenSeq_congr fun j hj1 hjm ↦ by
      rw [gaussWordSeq_of_mem _ hj1 (by omega), gaussWordSeq_of_mem w hj1 hjm]
      let idx : Fin m := ⟨j - 1, by omega⟩
      change Fin.snoc (α := fun _ ↦ ℕ) w d idx.castSucc = w idx
      rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
  rw [cfDenSeq_succ_eq_mul_add_prev, hlast, hpre]
  exact Nat.le_add_right _ _

/-- Two-step tail-union membership for prefix `w : Fin m → ℕ`, next digit `d ≥ 1`, and real
threshold `0 < L` on the `(m + 2)`-nd partial quotient. -/
theorem mem_cylinderTailUnion_snoc_ceil {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i)
    {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1)
    (hd_pre : ∀ i : Fin m, cfDigit x (i.1 + 1) = w i) (hd_last : cfDigit x (m + 1) = d)
    (hge : L ≤ (cfDigit x (m + 2) : ℝ)) :
    x ∈ cylinderTailUnion (gaussWordSeq (Fin.snoc w d)) (m + 1) ⌈L⌉₊ := by
  refine mem_cylinderTailUnion_gaussWordSeq_ceil (one_le_snoc hw hd) hL hx ?_ hge
  refine Fin.lastCases (motive := fun i ↦ cfDigit x (i.1 + 1) = Fin.snoc (α := fun _ ↦ ℕ) w d i)
    (by simpa using hd_last) fun i ↦ ?_
  rw [Fin.val_castSucc, Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
  exact hd_pre i

/-- Two-step tail-union extended diameter bound for prefix `w : Fin m → ℕ`, next digit `d ≥ 1`, and
real threshold `0 < L`:
`Metric.ediam (cylinderTailUnion (gaussWordSeq (Fin.snoc w d)) (m + 1) ⌈L⌉₊) ≤
  ENNReal.ofReal (1 / (L * (d : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2))`. -/
theorem ediam_cylinderTailUnion_snoc_ceil_le {m : ℕ} {w : Fin m → ℕ} (hw : ∀ i, 1 ≤ w i)
    {d : ℕ} (hd : 1 ≤ d) {L : ℝ} (hL : 0 < L) :
    Metric.ediam (cylinderTailUnion (gaussWordSeq (Fin.snoc w d)) (m + 1) ⌈L⌉₊) ≤
      ENNReal.ofReal (1 / (L * (d : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2)) := by
  refine (ediam_cylinderTailUnion_gaussWordSeq_ceil_le (one_le_snoc hw hd) hL).trans ?_
  have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq hw j)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmul : (d : ℝ) * (cfDenSeq (gaussWordSeq w) m : ℝ) ≤
      (cfDenSeq (gaussWordSeq (Fin.snoc w d)) (m + 1) : ℝ) := by
    exact_mod_cast mul_cfDenSeq_le_cfDenSeq_snoc w d
  have hsq : (d : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2 ≤
      (cfDenSeq (gaussWordSeq (Fin.snoc w d)) (m + 1) : ℝ) ^ 2 := by
    calc (d : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2
        = ((d : ℝ) * (cfDenSeq (gaussWordSeq w) m : ℝ)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (mul_pos hd_pos hq).le hmul 2
  refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
  calc L * (d : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2
      = L * ((d : ℝ) ^ 2 * (cfDenSeq (gaussWordSeq w) m : ℝ) ^ 2) := by ring
    _ ≤ L * (cfDenSeq (gaussWordSeq (Fin.snoc w d)) (m + 1) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hL.le

private lemma frequently_add_one {P : ℕ → Prop} (h : ∃ᶠ n in atTop, P n) :
    ∃ᶠ m in atTop, P (m + 1) := by
  rw [frequently_atTop] at h ⊢
  intro N
  obtain ⟨n, hn, hPn⟩ := h (N + 1)
  exact ⟨n - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)]⟩

private lemma one_div_rpow_eq_rpow_neg {x : ℝ} (hx : 0 < x) (s : ℝ) :
    (1 / x) ^ s = x ^ (-s) := by
  rw [one_div, Real.inv_rpow hx.le, Real.rpow_neg hx.le]

private lemma ediam_rpow_le_ofReal {E : Set ℝ} {x s : ℝ} (hx : 0 < x) (hs : 0 ≤ s)
    (hle : Metric.ediam E ≤ ENNReal.ofReal (1 / x)) :
    Metric.ediam E ^ s ≤ ENNReal.ofReal (x ^ (-s)) := by
  calc Metric.ediam E ^ s
      ≤ ENNReal.ofReal (1 / x) ^ s := ENNReal.rpow_le_rpow hle hs
    _ = ENNReal.ofReal ((1 / x) ^ s) := ENNReal.ofReal_rpow_of_nonneg (by positivity) hs
    _ = ENNReal.ofReal (x ^ (-s)) := by rw [one_div_rpow_eq_rpow_neg hx s]

private lemma dimH_le_of_frequently_mem_iUnion_geometric
    {ι : ℕ → Type*} [∀ m, Countable (ι m)] {S : Set ℝ} {s : ℝ} (hs : 0 < s)
    (C : ∀ m, ι m → Set ℝ) (hcov : ∀ x ∈ S, ∃ᶠ m in atTop, ∃ j : ι m, x ∈ C m j)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) {r : ℝ} (hr1 : r < 1)
    (hsum : ∀ᶠ m in atTop, (∑' j : ι m, Metric.ediam (C m j) ^ s) ≤ K * ENNReal.ofReal r ^ m) :
    dimH S ≤ ENNReal.ofReal s := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hsum
  let q : ℝ≥0∞ := ENNReal.ofReal r
  have hq1 : q < 1 := ENNReal.ofReal_lt_one.mpr hr1
  have hgeom_ne_top : (∑' k : ℕ, q ^ k) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt hq1).ne'
  let M₀ : ℝ≥0∞ := K * ∑' k : ℕ, q ^ k
  have hM₀_ne_top : M₀ ≠ ⊤ := ENNReal.mul_ne_top hK hgeom_ne_top
  have h1_le_geom : (1 : ℝ≥0∞) ≤ ∑' k : ℕ, q ^ k :=
    (pow_zero q).symm.trans_le (le_tsum (fun k : ℕ ↦ q ^ k) 0)
  have htend_bound : Tendsto (fun N : ℕ ↦ M₀ * q ^ N) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1)
        (Or.inr hM₀_ne_top)
  let ρ : ℕ → ℝ≥0∞ := fun N ↦ (M₀ * q ^ N) ^ s⁻¹
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h0 := ((ENNReal.continuous_rpow_const (y := s⁻¹)).tendsto 0).comp htend_bound
    simpa [ρ, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr hs)] using h0
  let fam : ∀ N : ℕ, (Σ k : ℕ, ι (N + k)) → Set ℝ := fun N p ↦ C (N + p.1) p.2
  have hdiam_le : ∀ᶠ N : ℕ in atTop, ∀ p : Σ k : ℕ, ι (N + k),
      Metric.ediam (fam N p) ≤ ρ N := by
    filter_upwards [eventually_ge_atTop N₀] with N hN p
    have hp_rpow : Metric.ediam (C (N + p.1) p.2) ^ s ≤ M₀ * q ^ N := by
      calc Metric.ediam (C (N + p.1) p.2) ^ s
          ≤ ∑' j : ι (N + p.1), Metric.ediam (C (N + p.1) j) ^ s :=
            le_tsum (f := fun j ↦ Metric.ediam (C (N + p.1) j) ^ s) p.2
        _ ≤ K * q ^ (N + p.1) := hN₀ (N + p.1) (by omega)
        _ = K * (q ^ p.1 * q ^ N) := by rw [pow_add]; ring
        _ ≤ K * (1 * q ^ N) := mul_le_mul_right (mul_le_mul_left (pow_le_one' hq1.le p.1) _) K
        _ ≤ K * ((∑' k : ℕ, q ^ k) * q ^ N) :=
            mul_le_mul_right (mul_le_mul_left h1_le_geom _) K
        _ = M₀ * q ^ N := by dsimp [M₀]; ring
    have h2 := ENNReal.rpow_le_rpow hp_rpow (inv_nonneg.mpr hs.le)
    rwa [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one] at h2
  have hcov_ev : ∀ᶠ N : ℕ in atTop, S ⊆ ⋃ p : Σ k : ℕ, ι (N + k), fam N p :=
    Eventually.of_forall fun N x hx ↦ by
      obtain ⟨m, hmN, j, hxj⟩ := (frequently_atTop.mp (hcov x hx)) N
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmN
      exact mem_iUnion.mpr ⟨⟨k, j⟩, hxj⟩
  have hH_le : μH[s] S ≤ Filter.liminf (fun N : ℕ ↦ M₀ * q ^ N) atTop := by
    refine (Measure.hausdorffMeasure_le_liminf_tsum s S ρ hρ fam hdiam_le hcov_ev).trans ?_
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault)
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hsig : (∑' p : Σ k : ℕ, ι (N + k), Metric.ediam (fam N p) ^ s) =
        ∑' k : ℕ, ∑' j : ι (N + k), Metric.ediam (C (N + k) j) ^ s :=
      tsum_sigma fun k j ↦ Metric.ediam (C (N + k) j) ^ s
    rw [hsig]
    calc ∑' k : ℕ, ∑' j : ι (N + k), Metric.ediam (C (N + k) j) ^ s
        ≤ ∑' k : ℕ, K * q ^ (N + k) :=
          tsum_le_tsum (fun k ↦ hN₀ (N + k) (by omega))
      _ = ∑' k : ℕ, (K * q ^ N) * q ^ k := by
          refine tsum_congr fun k ↦ ?_; rw [pow_add]; ring
      _ = (K * q ^ N) * ∑' k : ℕ, q ^ k := ENNReal.tsum_mul_left
      _ = M₀ * q ^ N := by dsimp [M₀]; ring
  have hH0 : μH[s] S = 0 := nonpos_iff_eq_zero.mp (hH_le.trans_eq htend_bound.liminf_eq)
  let d₀ : ℝ≥0 := ⟨s, hs.le⟩
  have hne : μH[d₀] S ≠ ⊤ := by change μH[s] S ≠ ⊤; rw [hH0]; exact ENNReal.zero_ne_top
  exact (dimH_le_of_hausdorffMeasure_ne_top hne).trans_eq
    (ENNReal.ofReal_eq_coe_nnreal hs.le).symm

private lemma dimH_le_ofReal_of_forall_Ioo {S : Set ℝ} {s₀ s₁ : ℝ} (hs : s₀ < s₁)
    (h : ∀ s, s₀ < s → s < s₁ → dimH S ≤ ENNReal.ofReal s) :
    dimH S ≤ ENNReal.ofReal s₀ := by
  have htend : Tendsto ENNReal.ofReal (𝓝[>] s₀) (𝓝 (ENNReal.ofReal s₀)) :=
    (ENNReal.continuous_ofReal.tendsto s₀).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with s ⟨hs_gt, hs_lt⟩
  exact h s hs_gt hs_lt

private abbrev PosWord (m : ℕ) : Type := {u : Fin m → ℕ // ∀ i, 1 ≤ u i}

end TailUnionBounds

/-! ### Section 2: Wang–Wu Exponential and Asymptotic Upper Bounds -/

section SingleQuotientUpperBound

/-- Eventual pointwise comparison `Ψ n ≤ Φ n` reverses inclusion on `singleQuotientSet`. -/
theorem singleQuotientSet_anti_eventually {Φ Ψ : ℕ → ℝ} (h : ∀ᶠ n in atTop, Ψ n ≤ Φ n) :
    singleQuotientSet Φ ⊆ singleQuotientSet Ψ :=
  fun _ ⟨hx01, hf⟩ ↦ ⟨hx01, (hf.and_eventually h).mono fun _ ⟨h1, h2⟩ ↦ h2.trans h1⟩

/-- **Wang–Wu exponential Hausdorff dimension upper bound** (scaled form): for any `0 < c` and
`1 < B`, `dimH (singleQuotientSet (fun n ↦ c * B ^ n)) ≤ ENNReal.ofReal (singleCritExp B)`. -/
theorem dimH_singleQuotientSet_mul_pow_le {c B : ℝ} (hc : 0 < c) (hB : 1 < B) :
    dimH (singleQuotientSet (fun n ↦ c * B ^ n)) ≤ ENNReal.ofReal (singleCritExp B) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  refine dimH_le_ofReal_of_forall_Ioo (singleCritExp_lt_one hB) fun s hs_gt _ ↦ ?_
  have hs_pos : 0 < s := (singleCritExp_nonneg B).trans_lt hs_gt
  let C : ∀ m : ℕ, PosWord m → Set ℝ :=
    fun m w ↦ cylinderTailUnion (gaussWordSeq w.1) m ⌈c * B ^ (m + 1)⌉₊
  obtain ⟨r, _, hr1, hev⟩ := exists_lt_one_singleStageSum_le_pow_of_gt hB hs_gt
  refine dimH_le_of_frequently_mem_iUnion_geometric hs_pos C ?_
    (K := ENNReal.ofReal ((c * B) ^ (-s))) ENNReal.ofReal_ne_top hr1 ?_
  · intro x hx
    have hirr := irrational_of_mem_singleQuotientSet
      (Eventually.of_forall fun n ↦ mul_pos hc (pow_pos hB0 n)) hx
    have hall := (irrational_iff_forall_one_le_cfDigit hx.1).mp hirr
    refine (frequently_add_one hx.2).mono fun m hm ↦ ?_
    let w : PosWord m := ⟨fun i ↦ cfDigit x (i.1 + 1), fun i ↦ hall (i.1 + 1) (by omega)⟩
    exact ⟨w, mem_cylinderTailUnion_gaussWordSeq_ceil w.2 (by positivity) hx.1 (fun _ ↦ rfl) hm⟩
  · refine hev.mono fun m hm ↦ ?_
    have hstage : (∑' w : PosWord m, Metric.ediam (C m w) ^ s) ≤
        ENNReal.ofReal ((c * B) ^ (-s)) * singleStageSum {k : ℕ | 1 ≤ k} B m s := by
      rw [singleStageSum_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) m :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq w.2 j)
      have hle := ediam_rpow_le_ofReal (by positivity) hs_pos.le
        (ediam_cylinderTailUnion_gaussWordSeq_ceil_le w.2 (by positivity : 0 < c * B ^ (m + 1)))
      refine hle.trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfac : c * B ^ (m + 1) * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2 =
          (c * B) * (B ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2) := by
        rw [pow_succ]; ring
      rw [hfac, Real.mul_rpow (by positivity) (by positivity)]
    exact hstage.trans (mul_le_mul_right hm _)

/-- **Wang–Wu exponential Hausdorff dimension upper bound**: for `1 < B`,
`dimH (singleQuotientSet (fun n ↦ B ^ n)) ≤ ENNReal.ofReal (singleCritExp B)`. -/
theorem dimH_singleQuotientSet_pow_le {B : ℝ} (hB : 1 < B) :
    dimH (singleQuotientSet (fun n ↦ B ^ n)) ≤ ENNReal.ofReal (singleCritExp B) := by
  simpa only [one_mul] using dimH_singleQuotientSet_mul_pow_le zero_lt_one hB

/-- **Wang–Wu asymptotic Hausdorff dimension upper bound**: if `Φ` is eventually positive,
`1 < B`, and `Real.log B ≤ liminf (expLogRate Φ)`, then
`dimH (singleQuotientSet Φ) ≤ ENNReal.ofReal (singleCritExp B)`. -/
theorem dimH_singleQuotientSet_le_of_le_liminf_expLogRate {Φ : ℕ → ℝ} {B : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hB : 1 < B)
    (hlim : (Real.log B : EReal) ≤ Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop) :
    dimH (singleQuotientSet Φ) ≤ ENNReal.ofReal (singleCritExp B) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (singleCritExp t)) B :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_singleCritExp B hB).continuousAt (Ioi_mem_nhds hB))
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio B))) ?_
  filter_upwards [Ioo_mem_nhdsLT hB] with B' ⟨hB'1, hB'B⟩
  have hB'0 : 0 < B' := zero_lt_one.trans hB'1
  have hlog : (Real.log B' : EReal) < Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hB'0 hB'B)).trans_le hlim
  have hev : ∀ᶠ n : ℕ in atTop, B' ^ n ≤ Φ n :=
    (eventually_rpow_le_of_lt_liminf_expLogRate hΦ hB'0 hlog).mono fun n hn ↦ by
      rwa [Real.rpow_natCast] at hn
  exact (dimH_mono (singleQuotientSet_anti_eventually hev)).trans
    (dimH_singleQuotientSet_pow_le hB'1)

end SingleQuotientUpperBound

/-! ### Section 3: Consecutive-Band Upper Bounds (`E_{c_1, c_2}(A_1, A_2)` and `E(A_1, A_2)`) -/

section ConsecBandUpperBound

/-- Inclusion `consecBandSet c₁ c₂ A₁ A₂ ⊆ singleQuotientSet (fun n ↦ c₁ * A₁ ^ n)`. -/
theorem consecBandSet_subset_singleQuotientSet (c₁ c₂ A₁ A₂ : ℝ) :
    consecBandSet c₁ c₂ A₁ A₂ ⊆ singleQuotientSet (fun n ↦ c₁ * A₁ ^ n) :=
  fun _ hx ↦ ⟨hx.1, hx.2.mono fun _ h ↦ h.1⟩

/-- Single-quotient covering upper bound for `consecBandSet c₁ c₂ A₁ A₂` (`0 < c₁`, `1 < A₁`):
`dimH (consecBandSet c₁ c₂ A₁ A₂) ≤ ENNReal.ofReal (singleCritExp A₁)`. -/
theorem dimH_consecBandSet_le_singleCritExp {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : 0 < c₁) (hA₁ : 1 < A₁) :
    dimH (consecBandSet c₁ c₂ A₁ A₂) ≤ ENNReal.ofReal (singleCritExp A₁) :=
  (dimH_mono (consecBandSet_subset_singleQuotientSet c₁ c₂ A₁ A₂)).trans
    (dimH_singleQuotientSet_mul_pow_le hc₁ hA₁)

/-- Mixed two-step covering upper bound for `consecBandSet c₁ c₂ A₁ A₂` (`0 < c₁`, `0 < c₂`,
`1 < A₁`, `0 < A₂`, `1 < A₁ * A₂`):
`dimH (consecBandSet c₁ c₂ A₁ A₂) ≤ ENNReal.ofReal (mixedCritExp (A₁ * A₂) A₁)`. -/
theorem dimH_consecBandSet_le_mixedCritExp {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA₁ : 1 < A₁) (hA₂ : 0 < A₂) (hA₁₂ : 1 < A₁ * A₂) :
    dimH (consecBandSet c₁ c₂ A₁ A₂) ≤ ENNReal.ofReal (mixedCritExp (A₁ * A₂) A₁) := by
  have hA₁0 : 0 < A₁ := zero_lt_one.trans hA₁
  have hlt1 := (half_lt_mixedCritExp_and_lt_one hA₁₂ hA₁0
    (one_le_mul_of_one_le_of_one_le hA₁₂.le hA₁.le)).2
  refine dimH_le_ofReal_of_forall_Ioo hlt1 fun s hs_gt _ ↦ ?_
  have hs_pos : 0 < s := (mixedCritExp_nonneg (A₁ * A₂) A₁).trans_lt hs_gt
  let BandIdx : ℕ → Finset ℕ :=
    fun m ↦ Finset.Icc ⌈c₁ * A₁ ^ (m + 1)⌉₊ ⌊2 * c₁ * A₁ ^ (m + 1)⌋₊
  let C : ∀ m : ℕ, PosWord m × BandIdx m → Set ℝ :=
    fun m p ↦ cylinderTailUnion (gaussWordSeq (Fin.snoc p.1.1 p.2.1)) (m + 1)
      ⌈c₂ * A₂ ^ (m + 1)⌉₊
  let κ : ℝ := 2 * c₁ * A₁ * ((c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂)) ^ (-s))
  obtain ⟨r, _, hr1, hev⟩ := exists_lt_one_mixedStageSum_le_pow_of_gt hA₁₂ hA₁0
    (one_lt_mul_of_lt_of_le hA₁₂ hA₁.le) hs_gt
  refine dimH_le_of_frequently_mem_iUnion_geometric hs_pos C ?_
    (K := ENNReal.ofReal κ) ENNReal.ofReal_ne_top hr1 ?_
  · intro x hx
    have hirr := irrational_of_mem_consecBandSet
      (Eventually.of_forall fun n ↦ mul_pos hc₁ (pow_pos hA₁0 n)) hx
    have hall := (irrational_iff_forall_one_le_cfDigit hx.1).mp hirr
    refine (frequently_add_one hx.2).mono fun m ⟨hlo₁, hhi₁, hlo₂, _⟩ ↦ ?_
    let w : PosWord m := ⟨fun i ↦ cfDigit x (i.1 + 1), fun i ↦ hall (i.1 + 1) (by omega)⟩
    have hd_mem : cfDigit x (m + 1) ∈ BandIdx m :=
      Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr hlo₁, Nat.le_floor hhi₁.le⟩
    exact ⟨(w, ⟨cfDigit x (m + 1), hd_mem⟩),
      mem_cylinderTailUnion_snoc_ceil w.2 (hall (m + 1) (by omega)) (by positivity) hx.1
        (fun _ ↦ rfl) rfl hlo₂⟩
  · refine hev.mono fun m hm ↦ ?_
    have hcard : ((BandIdx m).card : ℝ) ≤ 2 * c₁ * A₁ ^ (m + 1) := by
      have hceil1 : 1 ≤ ⌈c₁ * A₁ ^ (m + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
      have hsub : BandIdx m ⊆ Finset.Icc 1 ⌊2 * c₁ * A₁ ^ (m + 1)⌋₊ :=
        Finset.Icc_subset_Icc_left hceil1
      have hnat : (BandIdx m).card ≤ ⌊2 * c₁ * A₁ ^ (m + 1)⌋₊ := by
        simpa [Nat.card_Icc] using Finset.card_le_card hsub
      exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le (by positivity))
    have hstage : (∑' p : PosWord m × BandIdx m, Metric.ediam (C m p) ^ s) ≤
        ENNReal.ofReal κ * mixedStageSum {k : ℕ | 1 ≤ k} (A₁ * A₂) A₁ m s := by
      have hprod_eq : (∑' p : PosWord m × BandIdx m, Metric.ediam (C m p) ^ s) =
          ∑' w : PosWord m, ∑' d : BandIdx m, Metric.ediam (C m (w, d)) ^ s :=
        tsum_prod (f := fun w d ↦ Metric.ediam (C m (w, d)) ^ s)
      rw [hprod_eq, mixedStageSum_mul_self_eq _ hA₁0 hA₂ m s, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) m :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq w.2 j)
      let term : ℝ := ((c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂)) ^ (-s)) /
        (((A₁ ^ 2 * A₂) ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2) ^ s)
      have hpt : ∀ d : BandIdx m, Metric.ediam (C m (w, d)) ^ s ≤ ENNReal.ofReal term := by
        intro d
        have hd_ceil : ⌈c₁ * A₁ ^ (m + 1)⌉₊ ≤ d.1 := (Finset.mem_Icc.mp d.2).1
        have hceil_pos : 0 < ⌈c₁ * A₁ ^ (m + 1)⌉₊ := Nat.ceil_pos.mpr (by positivity)
        have hd1 : 1 ≤ d.1 := hceil_pos.trans_le hd_ceil
        have hd_ge : c₁ * A₁ ^ (m + 1) ≤ (d.1 : ℝ) := Nat.ceil_le.mp hd_ceil
        have hbase_le : (c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂)) *
            ((A₁ ^ 2 * A₂) ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2) ≤
            (c₂ * A₂ ^ (m + 1)) * (d.1 : ℝ) ^ 2 *
              (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2 := by
          have hd_sq : (c₁ * A₁ ^ (m + 1)) ^ 2 ≤ (d.1 : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hd_ge 2
          calc (c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂)) *
                  ((A₁ ^ 2 * A₂) ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2)
              = (c₂ * A₂ ^ (m + 1)) * (c₁ * A₁ ^ (m + 1)) ^ 2 *
                  (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2 := by
                simp only [pow_succ]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hd_sq (by positivity)) (sq_nonneg _)
        have hediam : Metric.ediam (C m (w, d)) ≤
            ENNReal.ofReal (1 / ((c₁ ^ 2 * c₂ * (A₁ ^ 2 * A₂)) *
              ((A₁ ^ 2 * A₂) ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2))) :=
          (ediam_cylinderTailUnion_snoc_ceil_le w.2 hd1 (by positivity)).trans
            (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) hbase_le))
        refine (ediam_rpow_le_ofReal (by positivity) hs_pos.le hediam).trans_eq ?_
        congr 1
        dsimp [term]
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.rpow_neg (mul_nonneg (pow_nonneg (by positivity) m) (sq_nonneg _)),
          div_eq_mul_inv]
      calc (∑' d : BandIdx m, Metric.ediam (C m (w, d)) ^ s)
          = ∑ d : BandIdx m, Metric.ediam (C m (w, d)) ^ s := tsum_fintype _
        _ ≤ ∑ _d : BandIdx m, ENNReal.ofReal term := Finset.sum_le_sum fun d _ ↦ hpt d
        _ = ((BandIdx m).card : ℝ≥0∞) * ENNReal.ofReal term := by simp
        _ = ENNReal.ofReal ((BandIdx m).card : ℝ) * ENNReal.ofReal term := by
            rw [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (2 * c₁ * A₁ ^ (m + 1)) * ENNReal.ofReal term :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _
        _ = ENNReal.ofReal κ * ENNReal.ofReal
              (A₁ ^ m / (((A₁ ^ 2 * A₂) ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2) ^ s)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [κ, term]
            rw [pow_succ]
            ring
    exact hstage.trans (mul_le_mul_right hm _)

/-- **Combined Hausdorff dimension upper bound for `consecBandSet c₁ c₂ A₁ A₂`**
(`0 < c₁`, `0 < c₂`, `1 < A₁`, `0 < A₂`, `1 < A₁ * A₂`):
`dimH (consecBandSet c₁ c₂ A₁ A₂) ≤
  ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁))`. -/
theorem dimH_consecBandSet_le {c₁ c₂ A₁ A₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA₁ : 1 < A₁) (hA₂ : 0 < A₂) (hA₁₂ : 1 < A₁ * A₂) :
    dimH (consecBandSet c₁ c₂ A₁ A₂) ≤
      ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) := by
  rcases le_total (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁) with hle | hle
  · rw [min_eq_left hle]
    exact dimH_consecBandSet_le_singleCritExp hc₁ hA₁
  · rw [min_eq_right hle]
    exact dimH_consecBandSet_le_mixedCritExp hc₁ hc₂ hA₁ hA₂ hA₁₂

/-- Unit-coefficient consecutive-band upper bound under `1 < A₁`, `0 < A₂`, and `1 < A₁ * A₂`. -/
theorem dimH_unitConsecBandSet_le_of_mul_gt_one {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 0 < A₂)
    (hA₁₂ : 1 < A₁ * A₂) :
    dimH (unitConsecBandSet A₁ A₂) ≤
      ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) := by
  rw [unitConsecBandSet_def]
  exact dimH_consecBandSet_le zero_lt_one zero_lt_one hA₁ hA₂ hA₁₂

/-- **Unit-coefficient consecutive-band upper bound** for $E(A_1, A_2)$ (`1 < A₁`, `1 ≤ A₂`):
`dimH (unitConsecBandSet A₁ A₂) ≤
  ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁))`. -/
theorem dimH_unitConsecBandSet_le {A₁ A₂ : ℝ} (hA₁ : 1 < A₁) (hA₂ : 1 ≤ A₂) :
    dimH (unitConsecBandSet A₁ A₂) ≤
      ENNReal.ofReal (min (singleCritExp A₁) (mixedCritExp (A₁ * A₂) A₁)) :=
  dimH_unitConsecBandSet_le_of_mul_gt_one hA₁ (zero_lt_one.trans_le hA₂)
    (one_lt_mul_of_lt_of_le hA₁ hA₂)

end ConsecBandUpperBound

/-! ### Section 4: Bounded Consecutive-Product Set (`U_1`, `U_2`) and Mixed Upper Bound -/

section BoundedConsecProductUpperBound

/-- Bounded consecutive-product limsup set
$U_1(B_1, B_2) = \{x \in [0, 1) : \exists^\infty n,\; 1 \le a_n(x) \le B_2^n \text{ and }
B_1^n \le a_n(x) a_{n+1}(x)\}$. -/
def boundedConsecProductSet (B₁ B₂ : ℝ) : Set ℝ :=
  {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop,
    1 ≤ cfDigit x n ∧ (cfDigit x n : ℝ) ≤ B₂ ^ n ∧
      B₁ ^ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)}

theorem boundedConsecProductSet_def (B₁ B₂ : ℝ) :
    boundedConsecProductSet B₁ B₂ = {x ∈ Set.Ico (0 : ℝ) 1 | ∃ᶠ n in atTop,
      1 ≤ cfDigit x n ∧ (cfDigit x n : ℝ) ≤ B₂ ^ n ∧
        B₁ ^ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)} := rfl

@[simp, grind =] theorem mem_boundedConsecProductSet_iff {B₁ B₂ x : ℝ} :
    x ∈ boundedConsecProductSet B₁ B₂ ↔ x ∈ Set.Ico (0 : ℝ) 1 ∧ ∃ᶠ n in atTop,
      1 ≤ cfDigit x n ∧ (cfDigit x n : ℝ) ≤ B₂ ^ n ∧
        B₁ ^ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ) := Iff.rfl

/-- Borel measurability of `boundedConsecProductSet B₁ B₂`. -/
theorem measurableSet_boundedConsecProductSet (B₁ B₂ : ℝ) :
    MeasurableSet (boundedConsecProductSet B₁ B₂) := by
  let P : ℕ → ℝ → Prop := fun n x ↦
    1 ≤ cfDigit x n ∧ (cfDigit x n : ℝ) ≤ B₂ ^ n ∧
      B₁ ^ n ≤ (cfDigit x n : ℝ) * (cfDigit x (n + 1) : ℝ)
  have hfreq : {x : ℝ | ∃ᶠ n in atTop, P n x} = ⋂ N : ℕ, ⋃ n ≥ N, {x : ℝ | P n x} := by
    ext x; simp [frequently_atTop]
  have hreal : ∀ k : ℕ, Measurable fun x : ℝ ↦ (cfDigit x k : ℝ) := fun k ↦
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_cfDigit k)
  have heq : boundedConsecProductSet B₁ B₂ = Set.Ico (0 : ℝ) 1 ∩ {x : ℝ | ∃ᶠ n in atTop, P n x} :=
    by ext x; simp [boundedConsecProductSet_def, P]
  rw [heq, hfreq]
  refine measurableSet_Ico.inter (MeasurableSet.iInter fun _ ↦
    MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ ?_)
  exact (measurableSet_Ici.preimage (measurable_cfDigit n)).inter
    ((measurableSet_Iic.preimage (hreal n)).inter
      (measurableSet_Ici.preimage ((hreal n).mul (hreal (n + 1)))))

/-- Every element of `boundedConsecProductSet B₁ B₂` is irrational. -/
theorem irrational_of_mem_boundedConsecProductSet {B₁ B₂ x : ℝ}
    (hx : x ∈ boundedConsecProductSet B₁ B₂) : Irrational x :=
  (irrational_iff_frequently_one_le_cfDigit hx.1).mpr (hx.2.mono fun _ h ↦ h.1)

/-- Inclusion of `consecVsSingleSet Φ₁ Φ₂` into `boundedConsecProductSet B₁ B₂` whenever `0 < B₁`,
`1 ≤ B₂`, `B₁ ^ n ≤ Φ₁ n` eventually, and `Φ₂ n ≤ B₂ ^ n` eventually. -/
theorem consecVsSingleSet_subset_boundedConsecProductSet {Φ₁ Φ₂ : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hB₁ : 0 < B₁) (hB₂ : 1 ≤ B₂) (hΦ₁ : ∀ᶠ n in atTop, B₁ ^ n ≤ Φ₁ n)
    (hΦ₂ : ∀ᶠ n in atTop, Φ₂ n ≤ B₂ ^ n) :
    consecVsSingleSet Φ₁ Φ₂ ⊆ boundedConsecProductSet B₁ B₂ := by
  intro x hx
  rw [mem_consecVsSingleSet_iff] at hx
  have hpos₁ : ∀ᶠ n in atTop, 0 < Φ₁ n :=
    hΦ₁.mono fun n hn ↦ (pow_pos hB₁ n).trans_le hn
  have hirr := irrational_of_mem_consecVsSingleSet hpos₁ ⟨hx.1, hx.2.1, hx.2.2⟩
  have hall := (irrational_iff_forall_one_le_cfDigit hx.1).mp hirr
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hx.2.2.and hΦ₂)
  have hev_upper : ∀ᶠ n in atTop, 1 ≤ cfDigit x n ∧ (cfDigit x n : ℝ) ≤ B₂ ^ n := by
    rw [eventually_atTop]
    refine ⟨N + 1, fun n hn ↦ ⟨hall n (by omega), ?_⟩⟩
    obtain ⟨hlt, hle_pow⟩ := hN (n - 1) (by omega)
    have hcurr : (cfDigit x n : ℝ) < Φ₂ (n - 1) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ n)] using hlt
    exact (hcurr.le.trans hle_pow).trans (pow_le_pow_right₀ hB₂ (Nat.sub_le n 1))
  refine ⟨hx.1, (hx.2.1.and_eventually (hΦ₁.and hev_upper)).mono fun n ⟨hprod, hle₁, h1, hub⟩ ↦ ?_⟩
  exact ⟨h1, hub, hle₁.trans hprod⟩

/-- Inclusion `expConsecVsSingleSet B₁ B₂ ⊆ boundedConsecProductSet B₁ B₂` (`1 < B₁`, `1 ≤ B₂`). -/
theorem expConsecVsSingleSet_subset_boundedConsecProductSet {B₁ B₂ : ℝ} (hB₁ : 1 < B₁)
    (hB₂ : 1 ≤ B₂) :
    expConsecVsSingleSet B₁ B₂ ⊆ boundedConsecProductSet B₁ B₂ := by
  rw [expConsecVsSingleSet_def]
  exact consecVsSingleSet_subset_boundedConsecProductSet (zero_lt_one.trans hB₁) hB₂
    (Eventually.of_forall fun _ ↦ le_rfl) (Eventually.of_forall fun _ ↦ le_rfl)

private lemma sum_Icc_rpow_neg_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (K : ℕ) :
    ∑ a ∈ Finset.Icc 1 K, (a : ℝ) ^ (-s) ≤ (1 / (1 - s)) * (K : ℝ) ^ (1 - s) := by
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  induction K with
  | zero =>
    simp [Real.zero_rpow h1s.ne']
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
        mul_one]
      exact (one_le_div h1s).mpr (by linarith)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      let f : ℝ → ℝ := fun t ↦ t ^ (1 - s)
      let f' : ℝ → ℝ := fun t ↦ (1 - s) * t ^ (-s)
      have hderiv : ∀ t ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), HasDerivAt f (f' t) t := by
        intro t ht
        have ht_pos : 0 < t := hk_pos.trans_le ht.1
        have hd := Real.hasDerivAt_rpow_const (x := t) (p := 1 - s) (Or.inl ht_pos.ne')
        simpa [f, f', show 1 - s - 1 = -s by ring] using hd
      have hcont : ContinuousOn f (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
        fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
      obtain ⟨c, ⟨hc_gt, hc_lt⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope f f' (by linarith)
        hcont (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
      have hc_pos : 0 < c := hk_pos.trans hc_gt
      have hslope : f ((k : ℝ) + 1) - f (k : ℝ) = (1 - s) * c ^ (-s) := by
        have hsub : ((k : ℝ) + 1) - (k : ℝ) = 1 := by ring
        rw [hsub, div_one] at hc_eq
        exact hc_eq.symm
      have hrpow_anti : ((k : ℝ) + 1) ^ (-s) ≤ c ^ (-s) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg hc_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos s)
          (Real.rpow_le_rpow hc_pos.le hc_lt.le hs0)
      have hstep : ((k + 1 : ℕ) : ℝ) ^ (-s) ≤
          (1 / (1 - s)) * (((k + 1 : ℕ) : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s)) := by
        have hmul := mul_le_mul_of_nonneg_left hrpow_anti h1s.le
        rw [← hslope] at hmul
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        dsimp [f] at hmul
        rw [one_div, le_inv_mul_iff₀ h1s]
        exact hmul
      rw [Finset.sum_Icc_succ_top (by omega)]
      linarith

/-- **Hausdorff dimension upper bound for `boundedConsecProductSet B₁ B₂`** (`1 < B₁`, `1 ≤ B₂`):
`dimH (boundedConsecProductSet B₁ B₂) ≤ ENNReal.ofReal (mixedCritExp B₁ B₂)`. -/
theorem dimH_boundedConsecProductSet_le {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 ≤ B₂) :
    dimH (boundedConsecProductSet B₁ B₂) ≤ ENNReal.ofReal (mixedCritExp B₁ B₂) := by
  have hB₁0 : 0 < B₁ := zero_lt_one.trans hB₁
  have hB₂0 : 0 < B₂ := zero_lt_one.trans_le hB₂
  have hB₁₂ : 1 < B₁ * B₂ := one_lt_mul_of_lt_of_le hB₁ hB₂
  have hlt1 := (half_lt_mixedCritExp_and_lt_one hB₁ hB₂0 hB₁₂.le).2
  refine dimH_le_ofReal_of_forall_Ioo hlt1 fun s hs_gt hs_lt1 ↦ ?_
  have hs_pos : 0 < s := (mixedCritExp_nonneg B₁ B₂).trans_lt hs_gt
  have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
  let RangeIdx : ℕ → Finset ℕ := fun m ↦ Finset.Icc 1 ⌊B₂ ^ (m + 1)⌋₊
  let C : ∀ m : ℕ, PosWord m × RangeIdx m → Set ℝ :=
    fun m p ↦ cylinderTailUnion (gaussWordSeq (Fin.snoc p.1.1 p.2.1)) (m + 1)
      ⌈B₁ ^ (m + 1) / (p.2.1 : ℝ)⌉₊
  let κ : ℝ := B₁ ^ (-s) * (B₂ ^ (1 - s) / (1 - s))
  obtain ⟨r, _, hr1, hev⟩ := exists_lt_one_mixedStageSum_le_pow_of_gt hB₁ hB₂0 hB₁₂ hs_gt
  refine dimH_le_of_frequently_mem_iUnion_geometric hs_pos C ?_
    (K := ENNReal.ofReal κ) ENNReal.ofReal_ne_top hr1 ?_
  · intro x hx
    have hirr := irrational_of_mem_boundedConsecProductSet hx
    have hall := (irrational_iff_forall_one_le_cfDigit hx.1).mp hirr
    refine (frequently_add_one hx.2).mono fun m ⟨hd1, hd_ub, hprod⟩ ↦ ?_
    let w : PosWord m := ⟨fun i ↦ cfDigit x (i.1 + 1), fun i ↦ hall (i.1 + 1) (by omega)⟩
    have hd_mem : cfDigit x (m + 1) ∈ RangeIdx m :=
      Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hd_ub⟩
    have hd_pos : (0 : ℝ) < cfDigit x (m + 1) := Nat.cast_pos.mpr hd1
    have hdiv_le : B₁ ^ (m + 1) / (cfDigit x (m + 1) : ℝ) ≤ (cfDigit x (m + 2) : ℝ) :=
      (div_le_iff₀ hd_pos).mpr (by linarith)
    exact ⟨(w, ⟨cfDigit x (m + 1), hd_mem⟩),
      mem_cylinderTailUnion_snoc_ceil w.2 hd1 (by positivity) hx.1 (fun _ ↦ rfl) rfl hdiv_le⟩
  · refine hev.mono fun m hm ↦ ?_
    have hsum_d : ∑ d ∈ RangeIdx m, (d : ℝ) ^ (-s) ≤
        (B₂ ^ (1 - s) / (1 - s)) * B₂ ^ ((1 - s) * (m : ℝ)) := by
      have hfloor_le : (⌊B₂ ^ (m + 1)⌋₊ : ℝ) ≤ B₂ ^ (m + 1) := Nat.floor_le (by positivity)
      calc ∑ d ∈ RangeIdx m, (d : ℝ) ^ (-s)
          ≤ (1 / (1 - s)) * (⌊B₂ ^ (m + 1)⌋₊ : ℝ) ^ (1 - s) :=
            sum_Icc_rpow_neg_le hs_pos.le hs_lt1 _
        _ ≤ (1 / (1 - s)) * (B₂ ^ (m + 1)) ^ (1 - s) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor_le h1s_pos.le)
              (by positivity)
        _ = (B₂ ^ (1 - s) / (1 - s)) * B₂ ^ ((1 - s) * (m : ℝ)) := by
            rw [← Real.rpow_natCast B₂ (m + 1), ← Real.rpow_mul hB₂0.le, Nat.cast_add, Nat.cast_one,
              show ((m : ℝ) + 1) * (1 - s) = (1 - s) + (1 - s) * (m : ℝ) by ring,
              Real.rpow_add hB₂0]
            ring
    have hstage : (∑' p : PosWord m × RangeIdx m, Metric.ediam (C m p) ^ s) ≤
        ENNReal.ofReal κ * mixedStageSum {k : ℕ | 1 ≤ k} B₁ B₂ m s := by
      have hprod_eq : (∑' p : PosWord m × RangeIdx m, Metric.ediam (C m p) ^ s) =
          ∑' w : PosWord m, ∑' d : RangeIdx m, Metric.ediam (C m (w, d)) ^ s :=
        tsum_prod (f := fun w d ↦ Metric.ediam (C m (w, d)) ^ s)
      rw [hprod_eq, mixedStageSum_def, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun w ↦ ?_
      have hq : (0 : ℝ) < cfDenSeq (gaussWordSeq w.1) m :=
        Nat.cast_pos.mpr (cfDenSeq_pos fun j _ _ ↦ one_le_gaussWordSeq w.2 j)
      let baseW : ℝ := (B₁ ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2) ^ (-s)
      have hpt : ∀ d : RangeIdx m, Metric.ediam (C m (w, d)) ^ s ≤
          ENNReal.ofReal (B₁ ^ (-s) * baseW * (d.1 : ℝ) ^ (-s)) := by
        intro d
        have hd1 : 1 ≤ d.1 := (Finset.mem_Icc.mp d.2).1
        have hd_pos : (0 : ℝ) < d.1 := Nat.cast_pos.mpr hd1
        have hediam := ediam_cylinderTailUnion_snoc_ceil_le w.2 hd1
          (by positivity : 0 < B₁ ^ (m + 1) / (d.1 : ℝ))
        have hsimp : B₁ ^ (m + 1) / (d.1 : ℝ) * (d.1 : ℝ) ^ 2 *
            (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2 =
            (B₁ * (B₁ ^ m * (cfDenSeq (gaussWordSeq w.1) m : ℝ) ^ 2)) * (d.1 : ℝ) := by
          rw [pow_succ]; field_simp [hd_pos.ne']
        rw [hsimp] at hediam
        refine (ediam_rpow_le_ofReal (by positivity) hs_pos.le hediam).trans_eq ?_
        congr 1
        rw [Real.mul_rpow (by positivity) hd_pos.le, Real.mul_rpow hB₁0.le (by positivity)]
      have hfin_eq : (∑ d : RangeIdx m, ENNReal.ofReal (B₁ ^ (-s) * baseW * (d.1 : ℝ) ^ (-s))) =
          ENNReal.ofReal (B₁ ^ (-s) * baseW * ∑ d ∈ RangeIdx m, (d : ℝ) ^ (-s)) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
        exact (Finset.sum_attach (RangeIdx m) fun d ↦
          ENNReal.ofReal (B₁ ^ (-s) * baseW * (d : ℝ) ^ (-s)))
      calc (∑' d : RangeIdx m, Metric.ediam (C m (w, d)) ^ s)
          = ∑ d : RangeIdx m, Metric.ediam (C m (w, d)) ^ s := tsum_fintype _
        _ ≤ ∑ d : RangeIdx m, ENNReal.ofReal (B₁ ^ (-s) * baseW * (d.1 : ℝ) ^ (-s)) :=
            Finset.sum_le_sum fun d _ ↦ hpt d
        _ = ENNReal.ofReal (B₁ ^ (-s) * baseW * ∑ d ∈ RangeIdx m, (d : ℝ) ^ (-s)) := hfin_eq
        _ ≤ ENNReal.ofReal
              (B₁ ^ (-s) * baseW * ((B₂ ^ (1 - s) / (1 - s)) * B₂ ^ ((1 - s) * (m : ℝ)))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_d (by positivity))
        _ = ENNReal.ofReal κ *
              ENNReal.ofReal (baseW * B₂ ^ ((1 - s) * (m : ℝ))) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            dsimp [κ]
            ring
    exact hstage.trans (mul_le_mul_right hm _)

/-- **Mixed critical-exponent upper bound for `expConsecVsSingleSet B₁ B₂`** (`1 < B₁`, `1 ≤ B₂`):
`dimH (expConsecVsSingleSet B₁ B₂) ≤ ENNReal.ofReal (mixedCritExp B₁ B₂)`. -/
theorem dimH_expConsecVsSingleSet_le_mixedCritExp {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) (hB₂ : 1 ≤ B₂) :
    dimH (expConsecVsSingleSet B₁ B₂) ≤ ENNReal.ofReal (mixedCritExp B₁ B₂) :=
  (dimH_mono (expConsecVsSingleSet_subset_boundedConsecProductSet hB₁ hB₂)).trans
    (dimH_boundedConsecProductSet_le hB₁ hB₂)

/-- **Asymptotic mixed critical-exponent upper bound for `consecVsSingleSet Φ₁ Φ₂`** (via $U_2$):
if `Φ₁` is eventually positive, `1 < B₁`, `1 < B₂`, `Real.log B₁ ≤ liminf (expLogRate Φ₁)`, and
`expLogRate Φ₂ → Real.log B₂`, then
`dimH (consecVsSingleSet Φ₁ Φ₂) ≤ ENNReal.ofReal (mixedCritExp B₁ B₂)`. -/
theorem dimH_consecVsSingleSet_le_mixedCritExp {Φ₁ Φ₂ : ℕ → ℝ} {B₁ B₂ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hB₁ : 1 < B₁) (hB₂ : 1 < B₂)
    (hlim₁ : (Real.log B₁ : EReal) ≤ Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop)
    (htend₂ : Tendsto (expLogRate Φ₂) atTop (𝓝 (Real.log B₂))) :
    dimH (consecVsSingleSet Φ₁ Φ₂) ≤ ENNReal.ofReal (mixedCritExp B₁ B₂) := by
  let l : Filter (ℝ × ℝ) := (𝓝[<] B₁) ×ˢ (𝓝[>] B₂)
  have hl_neBot : l.NeBot := Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩
  have hl_le : l ≤ 𝓝 (B₁, B₂) :=
    (Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans_eq nhds_prod_eq.symm
  have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ ENNReal.ofReal (mixedCritExp p.1 p.2)) (B₁, B₂) :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_mixedCritExp (B₁, B₂) ⟨hB₁, hB₂⟩).continuousAt
        ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨hB₁, hB₂⟩))
  refine ge_of_tendsto (hcont.tendsto.mono_left hl_le) ?_
  filter_upwards [Filter.prod_mem_prod (Ioo_mem_nhdsLT hB₁) self_mem_nhdsWithin] with
    ⟨B₁', B₂'⟩ ⟨⟨hB₁'1, hB₁'lt⟩, hB₂'gt⟩
  have hB₁'0 : 0 < B₁' := zero_lt_one.trans hB₁'1
  have hB₂'1 : 1 < B₂' := hB₂.trans hB₂'gt
  have hlog₁ : (Real.log B₁' : EReal) < Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hB₁'0 hB₁'lt)).trans_le hlim₁
  have hev₁ : ∀ᶠ n : ℕ in atTop, B₁' ^ n ≤ Φ₁ n :=
    (eventually_rpow_le_of_lt_liminf_expLogRate hΦ₁ hB₁'0 hlog₁).mono fun n hn ↦ by
      rwa [Real.rpow_natCast] at hn
  have hlog₂ : Real.log B₂ < Real.log B₂' := Real.log_lt_log (zero_lt_one.trans hB₂) hB₂'gt
  have hev₂ : ∀ᶠ n : ℕ in atTop, Φ₂ n ≤ B₂' ^ n :=
    (eventually_le_rpow_of_tendsto_expLogRate htend₂ (zero_lt_one.trans hB₂'1) hlog₂).mono
      fun n hn ↦ by rwa [Real.rpow_natCast] at hn
  exact (dimH_mono
    (consecVsSingleSet_subset_boundedConsecProductSet hB₁'0 hB₂'1.le hev₁ hev₂)).trans
      (dimH_boundedConsecProductSet_le hB₁'1 hB₂'1.le)

end BoundedConsecProductUpperBound

/-! ### Section 5: Huang–Wu–Xu Consecutive-Product Upper Bounds -/

section ConsecProductUpperBound

/-- Eventual pointwise comparison `Ψ n ≤ Φ n` reverses inclusion on `consecProductSet`. -/
theorem consecProductSet_anti_eventually {Φ Ψ : ℕ → ℝ} (h : ∀ᶠ n in atTop, Ψ n ≤ Φ n) :
    consecProductSet Φ ⊆ consecProductSet Ψ :=
  fun _ ⟨hx01, hf⟩ ↦ ⟨hx01, (hf.and_eventually h).mono fun _ ⟨h1, h2⟩ ↦ h2.trans h1⟩

/-- Inclusion `consecVsSingleSet Φ₁ Φ₂ ⊆ consecProductSet Φ₁`. -/
theorem consecVsSingleSet_subset_consecProductSet (Φ₁ Φ₂ : ℕ → ℝ) :
    consecVsSingleSet Φ₁ Φ₂ ⊆ consecProductSet Φ₁ :=
  fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- Inclusion `expConsecVsSingleSet B₁ B₂ ⊆ consecProductSet (fun n ↦ B₁ ^ n)`. -/
theorem expConsecVsSingleSet_subset_consecProductSet (B₁ B₂ : ℝ) :
    expConsecVsSingleSet B₁ B₂ ⊆ consecProductSet (fun n ↦ B₁ ^ n) :=
  consecVsSingleSet_subset_consecProductSet _ _

/-- **Huang–Wu–Xu exponential Hausdorff dimension upper bound**: for `1 < B`,
`dimH (consecProductSet (fun n ↦ B ^ n)) ≤ ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_consecProductSet_pow_le {B : ℝ} (hB : 1 < B) :
    dimH (consecProductSet (fun n ↦ B ^ n)) ≤ ENNReal.ofReal (prodCritExp B) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  refine dimH_le_ofReal_of_forall_Ioo (prodCritExp_lt_one hB) fun s hs_gt hs_lt1 ↦ ?_
  have hs_pos : 0 < s := (prodCritExp_nonneg B).trans_lt hs_gt
  have hBs : 1 < B ^ s := Real.one_lt_rpow hB hs_pos
  have hsub : consecProductSet (fun n ↦ B ^ n) ⊆
      singleQuotientSet (fun n ↦ (B ^ s) ^ n) ∪ boundedConsecProductSet B (B ^ s) := by
    intro x hx
    have hirr := irrational_of_mem_consecProductSet
      (Eventually.of_forall fun n ↦ pow_pos hB0 n) hx
    have hall := (irrational_iff_forall_one_le_cfDigit hx.1).mp hirr
    by_cases hf : ∃ᶠ n in atTop, (B ^ s) ^ n ≤ (cfDigit x n : ℝ)
    · exact Or.inl ⟨hx.1, hf⟩
    · rw [Filter.not_frequently] at hf
      refine Or.inr ⟨hx.1, (hx.2.and_eventually (hf.and (eventually_ge_atTop 1))).mono
        fun n ⟨hprod, hnot_le, hn1⟩ ↦ ⟨hall n hn1, le_of_not_ge hnot_le, hprod⟩⟩
  have hP_le : gaussPressure (prodPotential B s) ≤ 0 :=
    (gaussPressure_prodPotential_lt_zero_of_gt hB hs_gt).le
  have hsingle_le : singleCritExp (B ^ s) ≤ s := by
    rw [singleCritExp_def]
    refine csInf_le (bddBelow_singleCritExpSet (B ^ s)) ⟨hs_pos.le, ?_⟩
    rwa [← prodPotential_eq_singlePotential_rpow hB0 s]
  have hmixed_eq : mixedPotential B (B ^ s) s = prodPotential B s := by
    ext x
    rw [mixedPotential_def, prodPotential_def, Real.log_rpow hB0]
    ring
  have hmixed_le : mixedCritExp B (B ^ s) ≤ s := by
    rw [mixedCritExp_def]
    refine csInf_le (bddBelow_mixedCritExpSet B (B ^ s)) ⟨hs_pos.le, ?_⟩
    rwa [hmixed_eq]
  calc dimH (consecProductSet (fun n ↦ B ^ n))
      ≤ dimH (singleQuotientSet (fun n ↦ (B ^ s) ^ n) ∪ boundedConsecProductSet B (B ^ s)) :=
        dimH_mono hsub
    _ = max (dimH (singleQuotientSet (fun n ↦ (B ^ s) ^ n)))
          (dimH (boundedConsecProductSet B (B ^ s))) := dimH_union _ _
    _ ≤ ENNReal.ofReal s :=
        max_le
          ((dimH_singleQuotientSet_pow_le hBs).trans (ENNReal.ofReal_le_ofReal hsingle_le))
          ((dimH_boundedConsecProductSet_le hB hBs.le).trans (ENNReal.ofReal_le_ofReal hmixed_le))

/-- **Huang–Wu–Xu asymptotic Hausdorff dimension upper bound**: if `Φ` is eventually positive,
`1 < B`, and `Real.log B ≤ liminf (expLogRate Φ)`, then
`dimH (consecProductSet Φ) ≤ ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_consecProductSet_le_of_le_liminf_expLogRate {Φ : ℕ → ℝ} {B : ℝ}
    (hΦ : ∀ᶠ n in atTop, 0 < Φ n) (hB : 1 < B)
    (hlim : (Real.log B : EReal) ≤ Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop) :
    dimH (consecProductSet Φ) ≤ ENNReal.ofReal (prodCritExp B) := by
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (prodCritExp t)) B :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_prodCritExp B hB).continuousAt (Ioi_mem_nhds hB))
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio B))) ?_
  filter_upwards [Ioo_mem_nhdsLT hB] with B' ⟨hB'1, hB'B⟩
  have hB'0 : 0 < B' := zero_lt_one.trans hB'1
  have hlog : (Real.log B' : EReal) < Filter.liminf (fun n ↦ (expLogRate Φ n : EReal)) atTop :=
    (EReal.coe_lt_coe_iff.mpr (Real.log_lt_log hB'0 hB'B)).trans_le hlim
  have hev : ∀ᶠ n : ℕ in atTop, B' ^ n ≤ Φ n :=
    (eventually_rpow_le_of_lt_liminf_expLogRate hΦ hB'0 hlog).mono fun n hn ↦ by
      rwa [Real.rpow_natCast] at hn
  exact (dimH_mono (consecProductSet_anti_eventually hev)).trans
    (dimH_consecProductSet_pow_le hB'1)

/-- **Huang–Wu–Xu exponential Hausdorff dimension upper bound** (scaled form): for any `0 < c` and
`1 < B`, `dimH (consecProductSet (fun n ↦ c * B ^ n)) ≤ ENNReal.ofReal (prodCritExp B)`. -/
theorem dimH_consecProductSet_mul_pow_le {c B : ℝ} (hc : 0 < c) (hB : 1 < B) :
    dimH (consecProductSet (fun n ↦ c * B ^ n)) ≤ ENNReal.ofReal (prodCritExp B) := by
  have hB0 : 0 < B := zero_lt_one.trans hB
  have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (prodCritExp t)) B :=
    ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousOn_prodCritExp B hB).continuousAt (Ioi_mem_nhds hB))
  refine ge_of_tendsto (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio B))) ?_
  filter_upwards [Ioo_mem_nhdsLT hB] with B' ⟨hB'1, hB'B⟩
  have hB'0 : 0 < B' := zero_lt_one.trans hB'1
  have hrat : 1 < B / B' := (one_lt_div hB'0).mpr hB'B
  have hev : ∀ᶠ n : ℕ in atTop, B' ^ n ≤ c * B ^ n := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hrat).eventually_ge_atTop c⁻¹] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn (mul_nonneg hc.le (pow_nonneg hB'0.le n))
    have h1 : c * B' ^ n * c⁻¹ = B' ^ n := by field_simp [hc.ne']
    have h2 : c * B' ^ n * (B / B') ^ n = c * B ^ n := by
      rw [div_pow]; field_simp [(pow_ne_zero n hB'0.ne')]
    linarith
  exact (dimH_mono (consecProductSet_anti_eventually hev)).trans
    (dimH_consecProductSet_pow_le hB'1)

/-- **Product critical-exponent upper bound for `expConsecVsSingleSet B₁ B₂`** (`1 < B₁`):
`dimH (expConsecVsSingleSet B₁ B₂) ≤ ENNReal.ofReal (prodCritExp B₁)`. -/
theorem dimH_expConsecVsSingleSet_le_prodCritExp {B₁ B₂ : ℝ} (hB₁ : 1 < B₁) :
    dimH (expConsecVsSingleSet B₁ B₂) ≤ ENNReal.ofReal (prodCritExp B₁) :=
  (dimH_mono (expConsecVsSingleSet_subset_consecProductSet B₁ B₂)).trans
    (dimH_consecProductSet_pow_le hB₁)

/-- **Asymptotic product critical-exponent upper bound for `consecVsSingleSet Φ₁ Φ₂`**: if `Φ₁` is
eventually positive, `1 < B₁`, and `Real.log B₁ ≤ liminf (expLogRate Φ₁)`, then
`dimH (consecVsSingleSet Φ₁ Φ₂) ≤ ENNReal.ofReal (prodCritExp B₁)`. -/
theorem dimH_consecVsSingleSet_le_prodCritExp {Φ₁ Φ₂ : ℕ → ℝ} {B₁ : ℝ}
    (hΦ₁ : ∀ᶠ n in atTop, 0 < Φ₁ n) (hB₁ : 1 < B₁)
    (hlim₁ : (Real.log B₁ : EReal) ≤ Filter.liminf (fun n ↦ (expLogRate Φ₁ n : EReal)) atTop) :
    dimH (consecVsSingleSet Φ₁ Φ₂) ≤ ENNReal.ofReal (prodCritExp B₁) :=
  (dimH_mono (consecVsSingleSet_subset_consecProductSet Φ₁ Φ₂)).trans
    (dimH_consecProductSet_le_of_le_liminf_expLogRate hΦ₁ hB₁ hlim₁)

end ConsecProductUpperBound

end Papers.arxiv_2208_09091
