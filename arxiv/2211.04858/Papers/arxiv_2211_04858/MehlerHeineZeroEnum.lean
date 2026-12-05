module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2211_04858.MehlerHeineLimits

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Separation.Hausdorff
import Papers.arxiv_2211_04858.MehlerHeineZeros
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Analytic.ZeroCount

/-!
# Multiplicity-Counted Zero Enumeration of `{}_0F_2(-; a, b; -c z)`

Defines and characterizes the multiplicity-counted positive zero enumeration `posZeroWithMult₀F₂`
used in the Mehler–Heine smallest-zero convergence theorems of Section 3.4.1 ("Smallest zeros",
lines 621, 630–634) of Walter Van Assche and Thomas Wolfs, *"Multiple orthogonal polynomials
associated with the exponential integral"* (`arXiv:2211.04858`) under standard Lean axioms.

## Main declarations

* `posZeroWithMult₀F₂`, `posZeroWithMult₀F₂_def`.
* `sInf_0F2_set_nonempty`, `exists_separating_radii_0F2`.
* `posZeroWithMult₀F₂_pos`, `hgSeries_posZeroWithMult₀F₂`, `monotone_posZeroWithMult₀F₂`,
  `posZeroWithMult₀F₂_eq_inv_mul`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4.1, lines 621, 630–634: `posZeroWithMult₀F₂`, `hgSeries_posZeroWithMult₀F₂`,
    `posZeroWithMult₀F₂_eq_inv_mul`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Complex Filter Finset Metric Set

/-! ### 1. Definition and Local Zero-Counting Helpers -/

section PosZeroWithMult

/-- The `k`-th positive zero (`0`-indexed) of `w ↦ {}_0F_2(-; a, b; -c w)`, counted with
analytic multiplicity, when `0 < a, 0 < b, 0 < c` (and `0` outside this regime). -/
def posZeroWithMult₀F₂ (a b c : ℝ) (k : ℕ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c then
    sInf {x : ℝ | 0 < x ∧
      k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z}
  else 0

/-- Definitional expansion of `posZeroWithMult₀F₂`. -/
theorem posZeroWithMult₀F₂_def (a b c : ℝ) (k : ℕ) :
    posZeroWithMult₀F₂ a b c k =
      if 0 < a ∧ 0 < b ∧ 0 < c then
        sInf {x : ℝ | 0 < x ∧
          k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x,
            analyticOrderNatAt
              (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z}
      else 0 := by
  rw [posZeroWithMult₀F₂]

private lemma norm_eq_re_of_hgSeriesC_0F2_eq_zero {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) {z : ℂ} (hz : hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) = 0) :
    z = (z.re : ℂ) ∧ ‖z‖ = z.re ∧ 0 < z.re := by
  obtain ⟨him, hre⟩ := mem_Ioi_of_hgSeriesC_0F2_eq_zero ha hb hc hz
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl him
  refine ⟨hzeq, ?_, hre⟩
  conv_lhs => rw [hzeq]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre]

private lemma finite_zeros_0F2_closedBall {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (R : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) R ∧
      hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) = 0}.Finite := by
  by_cases hR : 0 ≤ R
  · exact (analyticOnNhd_hgSeriesC_0F2_scaled ha hb).finite_setOf_mem_and_eq_zero_of_isCompact
      isPreconnected_univ (mem_univ 0) (by simp)
      (isCompact_closedBall 0 R) (subset_univ _)
  · have hempty : {z : ℂ | z ∈ closedBall (0 : ℂ) R ∧
        hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) = 0} = ∅ := by
      ext z; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hz; exact absurd ((mem_closedBall.mp hz).trans' dist_nonneg) (not_le.mpr (not_le.mp hR))
    rw [hempty]; exact Set.finite_empty

private lemma finsum_0F2_eq_sum_filter {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {R : ℝ}
    {s : Set ℂ} [DecidablePred (· ∈ s)] (hs : s ⊆ closedBall (0 : ℂ) R) :
    let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
    let S := (finite_zeros_0F2_closedBall (c := c) ha hb R).toFinset
    (∑ᶠ z ∈ s, analyticOrderNatAt g z) = ∑ z ∈ S with z ∈ s, analyticOrderNatAt g z := by
  intro g S
  refine finsum_mem_eq_sum_of_subset _ (fun z ⟨hzs, hzsupp⟩ ↦ ?_) (fun z hz ↦ ?_)
  · rw [Function.mem_support] at hzsupp
    exact Finset.mem_filter.mpr ⟨(finite_zeros_0F2_closedBall ha hb R).mem_toFinset.mpr
      ⟨hs hzs, apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := g) hzsupp⟩, hzs⟩
  · exact (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2

private lemma finsum_0F2_eq_of_zero_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) {R : ℝ}
    {s₁ s₂ : Set ℂ} (hs₁ : s₁ ⊆ closedBall (0 : ℂ) R) (hs₂ : s₂ ⊆ closedBall (0 : ℂ) R)
    (hiff : ∀ z ∈ closedBall (0 : ℂ) R,
      hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) = 0 → (z ∈ s₁ ↔ z ∈ s₂)) :
    let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
    (∑ᶠ z ∈ s₁, analyticOrderNatAt g z) = ∑ᶠ z ∈ s₂, analyticOrderNatAt g z := by
  classical
  intro g
  rw [finsum_0F2_eq_sum_filter ha hb hs₁, finsum_0F2_eq_sum_filter ha hb hs₂]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext z; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hzS, h⟩ ↦ let hz := (finite_zeros_0F2_closedBall ha hb R).mem_toFinset.mp hzS;
    ⟨hzS, (hiff z hz.1 hz.2).mp h⟩,
    fun ⟨hzS, h⟩ ↦ let hz := (finite_zeros_0F2_closedBall ha hb R).mem_toFinset.mp hzS;
    ⟨hzS, (hiff z hz.1 hz.2).mpr h⟩⟩

private lemma finsum_0F2_closedBall_eq_ball_add {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x : ℝ} (hx : 0 < x) :
    let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
    (∑ᶠ z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt g z) =
      (∑ᶠ z ∈ ball (0 : ℂ) x, analyticOrderNatAt g z) + analyticOrderNatAt g (x : ℂ) := by
  classical
  intro g
  let S := (finite_zeros_0F2_closedBall (c := c) ha hb x).toFinset
  let S₀ := insert (x : ℂ) S
  have hx_cb : (x : ℂ) ∈ closedBall (0 : ℂ) x := by
    simp [mem_closedBall, dist_zero_right, abs_of_pos hx]
  have hx_nb : (x : ℂ) ∉ ball (0 : ℂ) x := by
    simp [mem_ball, dist_zero_right, abs_of_pos hx]
  have heq_cb : S₀.filter (· ∈ closedBall (0 : ℂ) x) =
      insert (x : ℂ) (S₀.filter (· ∈ ball (0 : ℂ) x)) := by
    ext z; simp only [S₀, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hzS, hzcb⟩
      · exact Or.inl rfl
      · obtain ⟨hz_eq, hnorm, -⟩ := norm_eq_re_of_hgSeriesC_0F2_eq_zero ha hb hc
          ((finite_zeros_0F2_closedBall ha hb x).mem_toFinset.mp hzS).2
        rw [mem_closedBall, dist_zero_right, hnorm] at hzcb
        rcases eq_or_lt_of_le hzcb with hzx | hzx
        · exact Or.inl (hz_eq.trans (by rw [hzx]))
        · exact Or.inr ⟨Or.inr hzS, by simp [mem_ball, dist_zero_right, hnorm, hzx]⟩
    · rintro (rfl | ⟨hzS₀, hzb⟩)
      · exact ⟨Or.inl rfl, hx_cb⟩
      · exact ⟨hzS₀, ball_subset_closedBall hzb⟩
  have hsum_cb : ∑ z ∈ S with z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt g z =
      ∑ z ∈ S₀ with z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt g z := by
    by_cases hxS : (x : ℂ) ∈ S
    · simp [S₀, Finset.insert_eq_of_mem hxS]
    · have h0 : analyticOrderNatAt g (x : ℂ) = 0 := by
        by_contra hne
        exact hxS ((finite_zeros_0F2_closedBall ha hb x).mem_toFinset.mpr
          ⟨hx_cb, apply_eq_zero_of_analyticOrderNatAt_ne_zero (f := g) hne⟩)
      have hfilt : S₀.filter (· ∈ closedBall (0 : ℂ) x) =
          insert (x : ℂ) (S.filter (· ∈ closedBall (0 : ℂ) x)) := by
        ext z; simp only [S₀, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hzS, hzcb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzS, hzcb⟩
        · rintro (rfl | ⟨hzS, hzcb⟩)
          · exact ⟨Or.inl rfl, hx_cb⟩
          · exact ⟨Or.inr hzS, hzcb⟩
      rw [hfilt, Finset.sum_insert (fun h ↦ hxS (Finset.mem_filter.mp h).1), h0, zero_add]
  have hsum_b : ∑ z ∈ S with z ∈ ball (0 : ℂ) x, analyticOrderNatAt g z =
      ∑ z ∈ S₀ with z ∈ ball (0 : ℂ) x, analyticOrderNatAt g z := by
    congr 1; ext z; simp only [S₀, Finset.mem_filter, Finset.mem_insert]
    constructor
    · exact fun ⟨hzS, hzb⟩ ↦ ⟨Or.inr hzS, hzb⟩
    · rintro ⟨rfl | hzS, hzb⟩
      · exact absurd hzb hx_nb
      · exact ⟨hzS, hzb⟩
  rw [finsum_0F2_eq_sum_filter ha hb subset_rfl,
    finsum_0F2_eq_sum_filter ha hb ball_subset_closedBall, hsum_cb, hsum_b, heq_cb,
    Finset.sum_insert (fun h ↦ hx_nb (Finset.mem_filter.mp h).2), add_comm]

/-! ### 2. Nonemptiness, Separating Radii, and Properties of `posZeroWithMult₀F₂` -/

/-- For `a, b, c > 0` and any `k : ℕ`, the set of radii `x > 0` whose closed disc contains at
least `k + 1` zeros (counted with multiplicity) of `{}_0F_2(-; a, b; -c w)` is nonempty. -/
theorem sInf_0F2_set_nonempty {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    {x : ℝ | 0 < x ∧ k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x,
      analyticOrderNatAt
        (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z}.Nonempty := by
  classical
  let Z : Set ℝ := {x : ℝ | 0 < x ∧ hgSeries ![] ![a, b] (-(c * x)) = 0}
  have hunb : ¬ BddAbove Z := not_bddAbove_posZeros_0F2 ha hb hc
  have hchain : ∀ m : ℕ, ∃ f : Fin m → ℝ, StrictMono f ∧ ∀ i, f i ∈ Z := by
    intro m; induction m with
    | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨f, hf_mono, hf_mem⟩ := ih
      let M : ℝ := if h : 0 < m then f ⟨m - 1, by omega⟩ else 0
      have hM_not : ¬ ∀ x ∈ Z, x ≤ M := fun h ↦ hunb ⟨M, h⟩
      push Not at hM_not
      obtain ⟨y, hyZ, hyM⟩ := hM_not
      let f' : Fin (m + 1) → ℝ := fun i ↦ if hi : i.val < m then f ⟨i.val, hi⟩ else y
      refine ⟨f', Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, fun i ↦ ?_⟩
      · dsimp only [f']
        by_cases hi1 : i.succ.val < m
        · have hi0 : i.val < m := by omega
          simp only [Fin.val_castSucc, hi0, ↓reduceDIte, hi1]
          exact hf_mono (Fin.mk_lt_mk.mpr (by simp))
        · have hi0 : i.val < m := by omega
          simp only [Fin.val_castSucc, hi0, ↓reduceDIte, hi1]
          have hM_eq : M = f ⟨m - 1, by omega⟩ := dite_eq_left (by omega)
          have hle : f ⟨i.val, hi0⟩ ≤ f ⟨m - 1, by omega⟩ :=
            hf_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          linarith
      · dsimp only [f']; split_ifs with hi
        · exact hf_mem _
        · exact hyZ
  obtain ⟨f, hf_mono, hf_mem⟩ := hchain (k + 1)
  let R : ℝ := f ⟨k, Nat.lt_succ_self k⟩ + 1
  refine ⟨R, by linarith [(hf_mem ⟨k, Nat.lt_succ_self k⟩).1], ?_⟩
  let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
  let S := (finite_zeros_0F2_closedBall (c := c) ha hb R).toFinset
  rw [finsum_0F2_eq_sum_filter ha hb subset_rfl]
  let img : Finset ℂ := Finset.univ.image fun i : Fin (k + 1) ↦ (f i : ℂ)
  have hsub : img ⊆ S.filter (· ∈ closedBall (0 : ℂ) R) := by
    intro w hw
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hw
    have hgi : g (f i : ℂ) = 0 := by
      have hof := hgSeries_0F2_ofReal a b (-(c * f i))
      rw [(hf_mem i).2, Complex.ofReal_zero] at hof
      simpa [g] using hof.symm
    have hwcb : (f i : ℂ) ∈ closedBall (0 : ℂ) R := by
      have hfi : f i ≤ f ⟨k, Nat.lt_succ_self k⟩ :=
        hf_mono.monotone (show i ≤ ⟨k, Nat.lt_succ_self k⟩ from Fin.mk_le_mk.mpr (by omega))
      have hle : f i ≤ R := by dsimp only [R]; linarith
      simpa [mem_closedBall, dist_zero_right, abs_of_pos (hf_mem i).1] using hle
    exact Finset.mem_filter.mpr
      ⟨(finite_zeros_0F2_closedBall ha hb R).mem_toFinset.mpr ⟨hwcb, hgi⟩, hwcb⟩
  have hcard : img.card = k + 1 := by
    dsimp only [img]
    have hinj : Function.Injective (fun i : Fin (k + 1) ↦ (f i : ℂ)) :=
      Complex.ofReal_injective.comp hf_mono.injective
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have htop : ∀ w : ℂ, analyticOrderAt g w ≠ ⊤ := fun w ↦ by
    have hg := analyticOnNhd_hgSeriesC_0F2_scaled (c := c) ha hb
    have h0 : analyticOrderAt g 0 = 0 :=
      (hg 0 (mem_univ 0)).analyticOrderAt_eq_zero.mpr (by simp)
    dsimp only [g] at h0
    exact hg.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 0)
      (mem_univ w) (by rw [h0]; exact ENat.zero_ne_top)
  have hsum_le : k + 1 ≤ ∑ w ∈ img, analyticOrderNatAt g w := by
    calc k + 1 = ∑ _w ∈ img, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard]
      _ ≤ ∑ w ∈ img, analyticOrderNatAt g w := Finset.sum_le_sum fun w hw ↦ by
        have hgw : g w = 0 :=
          ((finite_zeros_0F2_closedBall ha hb R).mem_toFinset.mp
            (Finset.mem_filter.mp (hsub hw)).1).2
        have hnz := (analyticOnNhd_hgSeriesC_0F2_scaled (c := c) ha hb w
          (mem_univ w)).analyticOrderAt_ne_zero.mpr hgw
        exact Nat.pos_of_ne_zero fun h0 ↦ hnz (by
          have : (analyticOrderNatAt g w : ℕ∞) = 0 := by exact_mod_cast h0
          rwa [Nat.cast_analyticOrderNatAt (htop w)] at this)
  exact hsum_le.trans (Finset.sum_le_sum_of_subset hsub)

/-- Given `0 < x₀` and `0 < ε`, constructs separating radii `0 < r₁ < x₀ < r₂` inside
`(x₀ - ε, x₀ + ε)` with no zeros of `{}_0F_2(-; a, b; -c w)` on the bounding circles and the
same interior zero counts as `ball 0 x₀` and `closedBall 0 x₀`. -/
theorem exists_separating_radii_0F2 {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    {x₀ ε : ℝ} (hx₀ : 0 < x₀) (hε : 0 < ε) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ x₀ - ε < r₁ ∧ r₁ < x₀ ∧ x₀ < r₂ ∧ r₂ < x₀ + ε ∧ r₂ ≤ x₀ + 1 ∧
      (∀ z ∈ sphere (0 : ℂ) r₁, hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) ≠ 0) ∧
      (∀ z ∈ sphere (0 : ℂ) r₂, hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * z)) ≠ 0) ∧
      (∑ᶠ z ∈ closedBall (0 : ℂ) r₁,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z =
      ∑ᶠ z ∈ ball (0 : ℂ) x₀,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z) ∧
      (∑ᶠ z ∈ ball (0 : ℂ) r₁,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z =
      ∑ᶠ z ∈ ball (0 : ℂ) x₀,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z) ∧
      (∀ r ∈ Set.Icc x₀ r₂,
        ∑ᶠ z ∈ closedBall (0 : ℂ) r,
          analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z =
        ∑ᶠ z ∈ closedBall (0 : ℂ) x₀,
          analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z) ∧
      (∑ᶠ z ∈ ball (0 : ℂ) r₂,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z =
      ∑ᶠ z ∈ closedBall (0 : ℂ) x₀,
        analyticOrderNatAt (fun w : ℂ ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))) z) := by
  classical
  let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
  let S := (finite_zeros_0F2_closedBall (c := c) ha hb (x₀ + 1)).toFinset
  let below : Finset ℝ := (S.filter (fun z ↦ ‖z‖ < x₀)).image Complex.re
  let above : Finset ℝ := (S.filter (fun z ↦ x₀ < ‖z‖)).image Complex.re
  let m₁ : ℝ := if h : below.Nonempty then (below.max' h + x₀) / 2 else x₀ / 2
  let m₂ : ℝ := if h : above.Nonempty then (x₀ + above.min' h) / 2 else x₀ + 1 / 2
  let r₁ : ℝ := max (x₀ - ε / 2) m₁
  let r₂ : ℝ := min (x₀ + ε / 2) m₂
  have hS_info : ∀ z ∈ S, z.im = 0 ∧ 0 < z.re ∧ ‖z‖ = z.re ∧ ‖z‖ ≤ x₀ + 1 := fun z hzS ↦ by
    have hz := (finite_zeros_0F2_closedBall ha hb (x₀ + 1)).mem_toFinset.mp hzS
    obtain ⟨_, hnorm, hre⟩ := norm_eq_re_of_hgSeriesC_0F2_eq_zero ha hb hc hz.2
    exact ⟨(mem_Ioi_of_hgSeriesC_0F2_eq_zero ha hb hc hz.2).1, hre, hnorm,
      by simpa [mem_closedBall, dist_zero_right] using hz.1⟩
  have hm₁_bounds : 0 < m₁ ∧ m₁ < x₀ := by
    dsimp only [m₁]; split_ifs with h
    · obtain ⟨w, hwS, hwlt⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (Finset.max'_mem below h))
      obtain ⟨-, hre, hnorm, -⟩ := hS_info w (Finset.mem_filter.mp hwS).1
      exact ⟨by linarith, by linarith [(Finset.mem_filter.mp hwS).2, hnorm, hwlt]⟩
    · exact ⟨by linarith, by linarith⟩
  have hm₂_bounds : x₀ < m₂ ∧ m₂ ≤ x₀ + 1 := by
    dsimp only [m₂]; split_ifs with h
    · obtain ⟨w, hwS, hwlt⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (Finset.min'_mem above h))
      obtain ⟨-, -, hnorm, hle⟩ := hS_info w (Finset.mem_filter.mp hwS).1
      exact ⟨by linarith [(Finset.mem_filter.mp hwS).2, hnorm, hwlt], by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hr₁_lt : r₁ < x₀ := max_lt (by linarith) hm₁_bounds.2
  have hr₂_gt : x₀ < r₂ := lt_min (by linarith) hm₂_bounds.1
  have hr₂_le_top : r₂ ≤ x₀ + 1 := (min_le_right _ _).trans hm₂_bounds.2
  have hno_below : ∀ z ∈ closedBall (0 : ℂ) (x₀ + 1), g z = 0 → ‖z‖ < x₀ → ‖z‖ < r₁ := by
    intro z hzcb hgz hz_lt
    obtain ⟨_, hnorm, _⟩ := norm_eq_re_of_hgSeriesC_0F2_eq_zero ha hb hc hgz
    have hzS : z ∈ S := (finite_zeros_0F2_closedBall ha hb (x₀ + 1)).mem_toFinset.mpr ⟨hzcb, hgz⟩
    have hz_mem : z.re ∈ below := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzS, hz_lt⟩)
    have hnon : below.Nonempty := ⟨z.re, hz_mem⟩
    have hm_eq : m₁ = (below.max' hnon + x₀) / 2 := dite_eq_left hnon
    have hle : z.re ≤ below.max' hnon := Finset.le_max' below _ hz_mem
    exact lt_of_lt_of_le (by linarith [hnorm, hm₁_bounds.2]) (le_max_right _ _)
  have hno_above : ∀ z ∈ closedBall (0 : ℂ) (x₀ + 1), g z = 0 → x₀ < ‖z‖ → r₂ < ‖z‖ := by
    intro z hzcb hgz hz_gt
    obtain ⟨_, hnorm, _⟩ := norm_eq_re_of_hgSeriesC_0F2_eq_zero ha hb hc hgz
    have hzS : z ∈ S := (finite_zeros_0F2_closedBall ha hb (x₀ + 1)).mem_toFinset.mpr ⟨hzcb, hgz⟩
    have hz_mem : z.re ∈ above := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hzS, hz_gt⟩)
    have hnon : above.Nonempty := ⟨z.re, hz_mem⟩
    have hm_eq : m₂ = (x₀ + above.min' hnon) / 2 := dite_eq_left hnon
    have hle : above.min' hnon ≤ z.re := Finset.min'_le above _ hz_mem
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hnorm, hm₂_bounds.1])
  have hsph₁ : ∀ z ∈ sphere (0 : ℂ) r₁, g z ≠ 0 := fun z hz hgz ↦ by
    have hzn := mem_sphere_zero_iff_norm.mp hz
    have hzcb : z ∈ closedBall (0 : ℂ) (x₀ + 1) := by
      rw [mem_closedBall, dist_zero_right, hzn]; linarith
    exact lt_irrefl r₁ (hzn ▸ hno_below z hzcb hgz (hzn ▸ hr₁_lt))
  have hsph₂ : ∀ z ∈ sphere (0 : ℂ) r₂, g z ≠ 0 := fun z hz hgz ↦ by
    have hzn := mem_sphere_zero_iff_norm.mp hz
    have hzcb : z ∈ closedBall (0 : ℂ) (x₀ + 1) := by
      rw [mem_closedBall, dist_zero_right, hzn]; exact hr₂_le_top
    exact lt_irrefl r₂ (hzn ▸ hno_above z hzcb hgz (hzn ▸ hr₂_gt))
  refine ⟨r₁, r₂, lt_of_lt_of_le hm₁_bounds.1 (le_max_right _ _),
    lt_of_lt_of_le (by linarith) (le_max_left _ _), hr₁_lt, hr₂_gt,
    lt_of_le_of_lt (min_le_left _ _) (by linarith), hr₂_le_top, hsph₁, hsph₂, ?_, ?_, ?_, ?_⟩
  · exact finsum_0F2_eq_of_zero_iff ha hb (R := x₀ + 1)
      (closedBall_subset_closedBall (by linarith))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      fun z hzcb hgz ↦ by
        simp only [mem_closedBall, mem_ball, dist_zero_right]
        exact ⟨fun h ↦ h.trans_lt hr₁_lt, fun h ↦ (hno_below z hzcb hgz h).le⟩
  · exact finsum_0F2_eq_of_zero_iff ha hb (R := x₀ + 1)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      fun z hzcb hgz ↦ by
        simp only [mem_ball, dist_zero_right]
        exact ⟨fun h ↦ h.trans hr₁_lt, fun h ↦ hno_below z hzcb hgz h⟩
  · intro r hr
    exact finsum_0F2_eq_of_zero_iff ha hb (R := x₀ + 1)
      (closedBall_subset_closedBall (hr.2.trans hr₂_le_top))
      (closedBall_subset_closedBall (by linarith)) fun z hzcb hgz ↦ by
        simp only [mem_closedBall, dist_zero_right]
        exact ⟨fun h ↦ by
          by_contra! hgt; exact absurd (h.trans hr.2) (not_le.mpr (hno_above z hzcb hgz hgt)),
          fun h ↦ h.trans hr.1⟩
  · exact finsum_0F2_eq_of_zero_iff ha hb (R := x₀ + 1)
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr₂_le_top))
      (closedBall_subset_closedBall (by linarith)) fun z hzcb hgz ↦ by
        simp only [mem_ball, mem_closedBall, dist_zero_right]
        exact ⟨fun h ↦ by
          by_contra! hgt; exact absurd h (not_lt.mpr (hno_above z hzcb hgz hgt).le),
          fun h ↦ h.trans_lt hr₂_gt⟩

/-- Every `posZeroWithMult₀F₂ a b c k` is strictly positive when `0 < a`, `0 < b`, `0 < c`. -/
theorem posZeroWithMult₀F₂_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    0 < posZeroWithMult₀F₂ a b c k := by
  rw [posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, hc⟩]
  let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
  have hcont : ContinuousAt g 0 :=
    (analyticOnNhd_hgSeriesC_0F2_scaled (c := c) ha hb 0 (mem_univ 0)).continuousAt
  have hg0 : g 0 = 1 := by simp [g]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (1 / 2 : ℝ) (by norm_num)
  have hne : ∀ z ∈ closedBall (0 : ℂ) (δ / 2), g z ≠ 0 := fun z hz hgz ↦ by
    rw [mem_closedBall, dist_zero_right] at hz
    have hdist := hδ (by rw [dist_zero_right]; linarith)
    rw [hgz, hg0, dist_zero_left, norm_one] at hdist
    norm_num at hdist
  have hlow : ∀ x ∈ {x : ℝ | 0 < x ∧ k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x,
      analyticOrderNatAt g z}, δ / 2 ≤ x := fun x ⟨_, hkx⟩ ↦ by
    by_contra! hlt
    have hzero : (∑ᶠ z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt g z) = 0 :=
      TauCeti.finsum_mem_analyticOrderNatAt_eq_zero_of_forall_ne_zero fun z hz ↦
        hne z (closedBall_subset_closedBall hlt.le hz)
    omega
  exact lt_of_lt_of_le (half_pos hδ_pos) (le_csInf (sInf_0F2_set_nonempty ha hb hc k) hlow)

/-- For `0 < a`, `0 < b`, `0 < c`, `posZeroWithMult₀F₂ a b c k` is a zero of
`{}_0F_2(-; a, b; -c x)`. -/
theorem hgSeries_posZeroWithMult₀F₂ {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (k : ℕ) :
    hgSeries ![] ![a, b] (-(c * posZeroWithMult₀F₂ a b c k)) = 0 := by
  let g : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
  let x₀ := posZeroWithMult₀F₂ a b c k
  let S := {x : ℝ | 0 < x ∧ k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt g z}
  have hx₀_eq : x₀ = sInf S := by
    dsimp only [x₀, S, g]
    rw [posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, hc⟩]
  have hx₀_pos : 0 < x₀ := posZeroWithMult₀F₂_pos ha hb hc k
  have hS_ne : S.Nonempty := sInf_0F2_set_nonempty ha hb hc k
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.le⟩
  obtain ⟨r₁, r₂, hr₁_pos, _, hr₁_lt, hr₂_gt, _, _, _, _, hr₁_eq, _, hr₂_eq, _⟩ :=
    exists_separating_radii_0F2 ha hb hc hx₀_pos one_pos
  have hball_le : (∑ᶠ z ∈ ball (0 : ℂ) x₀, analyticOrderNatAt g z) ≤ k := by
    have hr₁_not : r₁ ∉ S := fun h ↦ not_lt.mpr (hx₀_eq ▸ csInf_le hS_bdd h) hr₁_lt
    have hk_le : ¬ k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) r₁, analyticOrderNatAt g z :=
      fun h ↦ hr₁_not ⟨hr₁_pos, h⟩
    have h1 : (∑ᶠ z ∈ closedBall (0 : ℂ) r₁, analyticOrderNatAt g z) ≤ k := by omega
    rwa [hr₁_eq] at h1
  have hcb_ge : k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x₀, analyticOrderNatAt g z := by
    obtain ⟨x, hxS, hxr₂⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (hx₀_eq ▸ hr₂_gt)
    exact (hr₂_eq x ⟨hx₀_eq ▸ csInf_le hS_bdd hxS, hxr₂.le⟩) ▸ hxS.2
  have hsplit := finsum_0F2_closedBall_eq_ball_add ha hb hc hx₀_pos
  change (∑ᶠ z ∈ closedBall (0 : ℂ) x₀, analyticOrderNatAt g z) =
      (∑ᶠ z ∈ ball (0 : ℂ) x₀, analyticOrderNatAt g z) + analyticOrderNatAt g (x₀ : ℂ) at hsplit
  have hgx₀ : g (x₀ : ℂ) = 0 :=
    apply_eq_zero_of_analyticOrderNatAt_ne_zero (by omega : analyticOrderNatAt g (x₀ : ℂ) ≠ 0)
  have hof := hgSeries_0F2_ofReal a b (-(c * x₀))
  have hgx₀' : g (x₀ : ℂ) = ((hgSeries ![] ![a, b] (-(c * x₀)) : ℝ) : ℂ) := by
    simpa [g] using hof.symm
  rw [hgx₀'] at hgx₀
  exact Complex.ofReal_injective hgx₀

/-- The multiplicity-counted zero enumeration `posZeroWithMult₀F₂ a b c` is nondecreasing. -/
theorem monotone_posZeroWithMult₀F₂ {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    Monotone (posZeroWithMult₀F₂ a b c) := fun _ _ hk ↦ by
  rw [posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, hc⟩,
    posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, hc⟩]
  exact csInf_le_csInf ⟨0, fun _ hx ↦ hx.1.le⟩ (sInf_0F2_set_nonempty ha hb hc _)
    fun _ ⟨hx0, hx⟩ ↦ ⟨hx0, (Nat.add_le_add_right hk 1).trans hx⟩

/-- Scaling identity `posZeroWithMult₀F₂ a b c k = c⁻¹ * posZeroWithMult₀F₂ a b 1 k`. -/
theorem posZeroWithMult₀F₂_eq_inv_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (k : ℕ) : posZeroWithMult₀F₂ a b c k = c⁻¹ * posZeroWithMult₀F₂ a b 1 k := by
  classical
  let gc : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-((c : ℂ) * w))
  let g1 : ℂ → ℂ := fun w ↦ hgSeriesC ![] ![(a : ℂ), (b : ℂ)] (-(((1 : ℝ) : ℂ) * w))
  have hord_eq : ∀ z : ℂ, analyticOrderNatAt gc z = analyticOrderNatAt g1 ((c : ℂ) * z) := by
    intro z
    have hcomp : gc = g1 ∘ fun w : ℂ ↦ (c : ℂ) * w := by
      funext w; dsimp only [gc, g1, Function.comp_apply]; simp
    have hd : deriv (fun w : ℂ ↦ (c : ℂ) * w) z ≠ 0 := by
      have h : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w) (c : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (c : ℂ)
      rw [h.deriv]; exact Complex.ofReal_ne_zero.mpr hc.ne'
    rw [analyticOrderNatAt, analyticOrderNatAt, hcomp,
      analyticOrderAt_comp_of_deriv_ne_zero (analyticAt_const.mul analyticAt_id) hd]
  have hsum_eq : ∀ x : ℝ, 0 ≤ x →
      (∑ᶠ z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt gc z) =
        ∑ᶠ u ∈ closedBall (0 : ℂ) (c * x), analyticOrderNatAt g1 u := fun x hx ↦ by
    let Sc := (finite_zeros_0F2_closedBall (c := c) ha hb x).toFinset
    let S1 := (finite_zeros_0F2_closedBall (c := 1) ha hb (c * x)).toFinset
    rw [finsum_0F2_eq_sum_filter ha hb subset_rfl, finsum_0F2_eq_sum_filter ha hb subset_rfl]
    change ∑ z ∈ Sc with z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt gc z =
        ∑ u ∈ S1 with u ∈ closedBall (0 : ℂ) (c * x), analyticOrderNatAt g1 u
    have himg : (Sc.filter (· ∈ closedBall (0 : ℂ) x)).image (fun z : ℂ ↦ (c : ℂ) * z) =
        S1.filter (· ∈ closedBall (0 : ℂ) (c * x)) := by
      ext u; simp only [Finset.mem_image, Finset.mem_filter, mem_closedBall, dist_zero_right]
      constructor
      · rintro ⟨z, ⟨hzSc, hzx⟩, rfl⟩
        have hucb : ‖(c : ℂ) * z‖ ≤ c * x := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
          exact mul_le_mul_of_nonneg_left hzx hc.le
        have hzu := ((finite_zeros_0F2_closedBall ha hb x).mem_toFinset.mp hzSc).2
        exact ⟨(finite_zeros_0F2_closedBall ha hb (c * x)).mem_toFinset.mpr
          ⟨mem_closedBall_zero_iff.mpr hucb, by simpa [gc, g1] using hzu⟩, hucb⟩
      · rintro ⟨huS1, hucb⟩
        have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
        have hzu : gc ((c⁻¹ : ℝ) * u) = 0 := by
          have h1 : -((c : ℂ) * ((c⁻¹ : ℂ) * u)) = -(((1 : ℝ) : ℂ) * u) := by
            push_cast; field_simp [hcC]
          simpa [gc, g1, Complex.ofReal_inv, h1] using
            ((finite_zeros_0F2_closedBall ha hb (c * x)).mem_toFinset.mp huS1).2
        have hzcb : ‖((c⁻¹ : ℝ) : ℂ) * u‖ ≤ x := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
          rwa [inv_mul_le_iff₀ hc]
        exact ⟨((c⁻¹ : ℝ) : ℂ) * u,
          ⟨(finite_zeros_0F2_closedBall ha hb x).mem_toFinset.mpr
            ⟨mem_closedBall_zero_iff.mpr hzcb, hzu⟩, hzcb⟩,
          by rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hcC, one_mul]⟩
    have hinj : ∀ z₁ ∈ Sc.filter (· ∈ closedBall (0 : ℂ) x),
        ∀ z₂ ∈ Sc.filter (· ∈ closedBall (0 : ℂ) x),
        (c : ℂ) * z₁ = (c : ℂ) * z₂ → z₁ = z₂ :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') h
    rw [← himg, Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun z _ ↦ hord_eq z
  let Sc := {x : ℝ | 0 < x ∧ k + 1 ≤ ∑ᶠ z ∈ closedBall (0 : ℂ) x, analyticOrderNatAt gc z}
  let S1 := {y : ℝ | 0 < y ∧ k + 1 ≤ ∑ᶠ u ∈ closedBall (0 : ℂ) y, analyticOrderNatAt g1 u}
  have heq_set : ∀ x : ℝ, x ∈ Sc ↔ c * x ∈ S1 := fun x ↦ by
    simp only [Sc, S1, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hx0, hkx⟩ ↦ ⟨mul_pos hc hx0, (hsum_eq x hx0.le) ▸ hkx⟩,
      fun ⟨hcx0, hky⟩ ↦ ⟨pos_of_mul_pos_right hcx0 hc.le,
        (hsum_eq x (pos_of_mul_pos_right hcx0 hc.le).le).symm ▸ hky⟩⟩
  rw [posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, hc⟩,
    posZeroWithMult₀F₂_def, ite_eq_left ⟨ha, hb, one_pos⟩]
  change sInf Sc = c⁻¹ * sInf S1
  have hSc_ne := sInf_0F2_set_nonempty ha hb hc k
  have hS1_ne := sInf_0F2_set_nonempty ha hb one_pos k
  have hSc_bdd : BddBelow Sc := ⟨0, fun _ hx ↦ hx.1.le⟩
  have hS1_bdd : BddBelow S1 := ⟨0, fun _ hy ↦ hy.1.le⟩
  refine le_antisymm ?_ ?_
  · rw [le_inv_mul_iff₀ hc]
    refine le_csInf hS1_ne fun y hy ↦ ?_
    have hle := csInf_le hSc_bdd ((heq_set (c⁻¹ * y)).mpr (by
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]))
    rwa [le_inv_mul_iff₀ hc] at hle
  · refine le_csInf hSc_ne fun x hx ↦ ?_
    rw [inv_mul_le_iff₀ hc]
    exact csInf_le hS1_bdd ((heq_set x).mp hx)

end PosZeroWithMult

end Papers.arxiv_2211_04858

end
