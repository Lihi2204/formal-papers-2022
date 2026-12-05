module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02118.RadialExample3
public import Papers.arxiv_2209_02118.RadialExamples12
public import Papers.arxiv_2209_02118.Regularity

/-!
# Piecewise Regularity Examples (`arXiv:2209.02118v1`, Section 4)

Formalization of the two piecewise-defined worked examples in Section 4 of
Gulcin Dinc Yalcin and Refail Kasimbeyli, *On radially epidifferentiable functions and regularity
conditions in nonconvex optimization* (`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`):

1. **Discontinuous jump-down example `f₁` (`ex1Fun`) at `x₀ = 1`**:
   `ex1Fun_hasDirDerivAt_one_pos`, `ex1Fun_dirDeriv_one_pos`, `ex1Fun_not_hasDirDerivAt_one_neg`,
   `ex1Fun_rockafellarSubderiv_one`, `ex1Fun_clarkeDirDeriv_one`,
   `ex1Fun_regularity_one_comparison`.
2. **Piecewise-linear example `f₃` (`ex3Fun`, Example )**:
   - `x₀ < -1` (`\eqref{radekclarkedirderrock}`): `ex3Fun_hasStrictDerivAt_lt_neg_one`,
     `ex3Fun_regularity_lt_neg_one`.
   - `x₀ = -1` (`\eqref{clarkedirderrock}`): `ex3Fun_hasDirDerivAt_neg_one`,
     `ex3Fun_dirDeriv_neg_one`, `ex3Fun_rockafellarSubderiv_neg_one`,
     `ex3Fun_clarkeDirDeriv_neg_one`, `ex3Fun_regularity_neg_one`.
   - `x₀ = 0` (`\eqref{raddirderrock}`): `ex3Fun_dirDeriv_rockafellarSubderiv_zero`,
     `ex3Fun_clarkeDirDeriv_zero`, `ex3Fun_condradepidereqdirder_zero`,
     `ex3Fun_regularity_zero_discrepancies`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 4, , lines 844–867 and 1026–1070).

## Formalization Notes

1. **Line 857**: prints `f_3^\circ(1; h)` as a typographical subscript
   slip for `f_1^\circ(1; h)` (`ex1Fun_clarkeDirDeriv_one`).
2. **Example  (`f_3` at `x₀ = 0`, lines 1050–1066)**: displays `-4h` (`h ≤ 0`)
   and `h` (`h > 0`) for `f_3^r(0; h) = \mathrm{d}f_3(0; h) = f_3'(0; h)`, and `h` (`h ≤ 0`), `4h`
   (`h > 0`) for `f_3^\circ(0; h)`, plus `≠` for all `h ∈ ℝ`. Relative to `f_3`, the signs on lines
   1052–1053 and 1062 are negated (`ex3Fun_dirDeriv_rockafellarSubderiv_zero`,
   `ex3Fun_clarkeDirDeriv_zero`), and all four derivatives equal `0` at `h = 0`
   (`ex3Fun_regularity_zero_discrepancies`).
-/

public section

open Filter Set Real
open scoped Topology NNReal
open VariationalAnalysis

namespace Papers.arxiv_2209_02118

/-! ### Private Helpers -/

private lemma ereal_eq_top_of_forall_coe_le {x : EReal} (h : ∀ r : ℝ, (r : EReal) ≤ x) :
    x = ⊤ := by
  by_contra hx
  obtain ⟨r, hxr⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr hx)
  exact absurd (h r) hxr.1.not_ge

private lemma coe_le_ereal_of_forall_lt {a : ℝ} {y : EReal}
    (h : ∀ r : ℝ, r < a → (r : EReal) ≤ y) : (a : EReal) ≤ y := by
  by_contra hnot
  push Not at hnot
  obtain ⟨r, hyr, hra⟩ := EReal.exists_between_coe_real hnot
  exact absurd (h r (EReal.coe_lt_coe_iff.mp hra)) hyr.not_ge

private lemma ereal_le_liminf_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.liminf u l := by
  refine le_of_eq_of_le (Filter.liminf_const (f := l) a).symm ?_
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ (h.and ha).mono fun _ ⟨h₁, h₂⟩ ↦ h₂.trans h₁

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma liminf_le_liminf_comp_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.liminf g l' ≤ Filter.liminf (fun x ↦ g (Φ x)) l := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun _ ha ↦ hΦ.eventually ha

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ex3Fun_le_neg_one {x : ℝ} (hx : x ≤ -1) : ex3Fun x = -4 * x - 4 := by
  rw [ex3Fun_le_zero (by linarith), abs_of_nonpos (by linarith)]; ring

private lemma ex3Fun_Icc_neg_one_zero {x : ℝ} (hx1 : -1 ≤ x) (hx2 : x ≤ 0) :
    ex3Fun x = 4 * x + 4 := by
  rw [ex3Fun_le_zero hx2, abs_of_nonneg (by linarith)]; ring

private lemma ex3Fun_Icc_zero_one {x : ℝ} (hx1 : 0 ≤ x) (hx2 : x ≤ 1) :
    ex3Fun x = -x + 4 := by
  rcases eq_or_lt_of_le hx1 with rfl | hx0
  · rw [ex3Fun_le_zero le_rfl]; norm_num
  · rw [ex3Fun_gt_zero hx0, abs_of_nonpos (by linarith)]; ring

private lemma ex3Fun_ge_one {x : ℝ} (hx : 1 ≤ x) : ex3Fun x = x + 2 := by
  rw [ex3Fun_gt_zero (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma ex3Fun_isLocallyLipschitzAt (x₀ : ℝ) : IsLocallyLipschitzAt ex3Fun x₀ :=
  ⟨4, by norm_num, Set.univ, Filter.univ_mem, fun x _ y _ ↦ by
    simpa [Real.dist_eq, NNReal.coe_ofNat] using lipschitzWith_ex3Fun.dist_le_mul x y⟩

/-! ### Example `f₁` at `x₀ = 1` -/

section Ex1FunAtOne

/-- For `0 < h`, `ex1Fun` has one-sided directional derivative `h` at `x₀ = 1`. -/
theorem ex1Fun_hasDirDerivAt_one_pos {h : ℝ} (hh : 0 < h) :
    HasDirDerivAt ex1Fun h 1 h := by
  rw [hasDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_eq_mul, ex1Fun_ge_one (by nlinarith), ex1Fun_ge_one le_rfl]
  have hdiv : h = (1 + t * h - 1) / t := by field_simp [ht.ne']; ring
  exact hdiv

/-- For `0 < h`, `dirDeriv ex1Fun 1 h = h`. -/
theorem ex1Fun_dirDeriv_one_pos {h : ℝ} (hh : 0 < h) :
    dirDeriv ex1Fun 1 h = h :=
  (ex1Fun_hasDirDerivAt_one_pos hh).dirDeriv_eq

/-- For `h < 0`, `ex1Fun` has no finite directional derivative at `x₀ = 1`. -/
theorem ex1Fun_not_hasDirDerivAt_one_neg {h : ℝ} (hh : h < 0) :
    ¬ ∃ d : ℝ, HasDirDerivAt ex1Fun d 1 h := by
  rintro ⟨d, hd⟩
  have ht_pos : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
        Eventually.of_forall fun n ↦ div_pos zero_lt_one (by positivity)⟩
  have hlim := hd.comp ht_pos
  have hval : ((fun t : ℝ ↦ (ex1Fun (1 + t • h) - ex1Fun 1) / t) ∘
      fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) = fun n : ℕ ↦ (n : ℝ) + 1 - h := by
    ext n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hx_lt : 1 + (1 / ((n : ℝ) + 1)) * h < 1 := by
      have : (1 / ((n : ℝ) + 1)) * h < 0 :=
        mul_neg_of_pos_of_neg (div_pos zero_lt_one hn) hh
      linarith
    dsimp only [Function.comp_def]
    rw [smul_eq_mul, ex1Fun_lt_one hx_lt, ex1Fun_ge_one le_rfl]
    field_simp [hn.ne']; ring
  rw [hval] at hlim
  have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 - h) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
      (tendsto_const_nhds (x := -h))
  have hex := (htop.eventually (eventually_gt_atTop (d + 1))).and
    (hlim.eventually (Iio_mem_nhds (lt_add_one d)))
  obtain ⟨n, h1, h2⟩ := hex.exists
  linarith

/-- Complete formula for Rockafellar's subderivative of `ex1Fun` at `x₀ = 1`:
`⊤` for `h < 0`, `0` for `h = 0`, and `h` for `0 < h`. -/
theorem ex1Fun_rockafellarSubderiv_one (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex1Fun z : EReal)) 1 h =
      if h < 0 then ⊤ else (h : EReal) := by
  split_ifs with hh
  · refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
    rw [rockafellarSubderiv_coe]
    let M : ℝ := max 1 (r + 1)
    have hM : 0 < M := lt_max_of_lt_left zero_lt_one
    refine ereal_le_liminf_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Ioo_mem_nhds (by linarith : 2 * h < h) (by linarith : h < h / 2))
      (Ioo_mem_nhdsGT (inv_pos.mpr hM))] with p ⟨⟨_, hu_lt⟩, ht_pos, ht_lt⟩
    have hu_neg : p.1 < 0 := by linarith
    have hx_lt : 1 + p.2 * p.1 < 1 := by nlinarith
    rw [EReal.coe_le_coe_iff, smul_eq_mul, ex1Fun_lt_one hx_lt, ex1Fun_ge_one le_rfl]
    have hinv : M < 1 / p.2 := (lt_div_iff₀ ht_pos).mpr (by
      have h1 : p.2 * M < M⁻¹ * M := mul_lt_mul_of_pos_right ht_lt hM
      rw [inv_mul_cancel₀ hM.ne'] at h1
      linarith)
    have hrM : r < M := lt_of_lt_of_le (lt_add_one r) (le_max_right _ _)
    have hquot : (-(1 + p.2 * p.1) + 3 - 1) / p.2 = 1 / p.2 - p.1 := by
      field_simp [ht_pos.ne']; ring
    rw [hquot]
    linarith
  · rcases eq_or_lt_of_le (not_lt.mp hh) with rfl | hh_pos
    · refine le_antisymm ?_ ?_
      · have hseq : Tendsto (fun n : ℕ ↦ ((0 : ℝ), 1 / ((n : ℝ) + 1))) atTop
            (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
          Tendsto.prodMk tendsto_const_nhds (tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
              Eventually.of_forall fun _ ↦ div_pos zero_lt_one (by positivity)⟩)
        rw [rockafellarSubderiv_coe]
        have hcomp := liminf_le_liminf_comp_of_tendsto hseq
          (fun p : ℝ × ℝ ↦ (((ex1Fun (1 + p.2 • p.1) - ex1Fun 1) / p.2 : ℝ) : EReal))
        have hconst : (fun n : ℕ ↦
            (((ex1Fun (1 + (1 / ((n : ℝ) + 1)) • (0 : ℝ)) - ex1Fun 1) /
              (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) = fun _ ↦ (0 : EReal) := by
          ext n; simp
        rwa [hconst, Filter.liminf_const] at hcomp
      · refine coe_le_ereal_of_forall_lt fun r hr ↦ ?_
        rw [rockafellarSubderiv_coe]
        refine ereal_le_liminf_of_eventually_le ?_
        filter_upwards [prod_mem_prod (Ioo_mem_nhds hr (neg_pos.mpr hr))
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p ⟨⟨hu_gt, hu_lt⟩, ht_pos⟩
        rw [EReal.coe_le_coe_iff, smul_eq_mul]
        rcases lt_or_ge (1 + p.2 * p.1) 1 with hlt | hge
        · rw [ex1Fun_lt_one hlt, ex1Fun_ge_one le_rfl]
          have hdiv : (-(1 + p.2 * p.1) + 3 - 1) / p.2 = 1 / p.2 - p.1 := by
            field_simp [ht_pos.ne']; ring
          have hinv : 0 < 1 / p.2 := one_div_pos.mpr ht_pos
          linarith
        · rw [ex1Fun_ge_one hge, ex1Fun_ge_one le_rfl]
          have hdiv : (1 + p.2 * p.1 - 1) / p.2 = p.1 := by field_simp [ht_pos.ne']; ring
          linarith
    · rw [rockafellarSubderiv_coe]
      refine le_antisymm ?_ ?_
      · have hseq : Tendsto (fun n : ℕ ↦ (h, 1 / ((n : ℝ) + 1))) atTop
            (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) :=
          Tendsto.prodMk tendsto_const_nhds (tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
              Eventually.of_forall fun _ ↦ div_pos zero_lt_one (by positivity)⟩)
        have hcomp := liminf_le_liminf_comp_of_tendsto hseq
          (fun p : ℝ × ℝ ↦ (((ex1Fun (1 + p.2 • p.1) - ex1Fun 1) / p.2 : ℝ) : EReal))
        have hconst : (fun n : ℕ ↦
            (((ex1Fun (1 + (1 / ((n : ℝ) + 1)) • h) - ex1Fun 1) /
              (1 / ((n : ℝ) + 1)) : ℝ) : EReal)) = fun _ ↦ (h : EReal) := by
          ext n
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hx_ge : 1 ≤ 1 + (1 / ((n : ℝ) + 1)) * h := by nlinarith [one_div_pos.mpr hn]
          rw [smul_eq_mul, ex1Fun_ge_one hx_ge, ex1Fun_ge_one le_rfl]
          congr 1; field_simp [hn.ne']; ring
        rwa [hconst, Filter.liminf_const] at hcomp
      · refine coe_le_ereal_of_forall_lt fun r hr ↦ ?_
        refine ereal_le_liminf_of_eventually_le ?_
        let δ : ℝ := min (h / 2) (h - r)
        have hδ : 0 < δ := lt_min (half_pos hh_pos) (sub_pos.mpr hr)
        filter_upwards [prod_mem_prod (Ioo_mem_nhds (sub_lt_self h hδ) (lt_add_of_pos_right h hδ))
          (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p ⟨⟨hu_gt, _⟩, ht_pos⟩
        have hu_pos : 0 < p.1 := by linarith [min_le_left (h / 2) (h - r)]
        have hx_ge : 1 ≤ 1 + p.2 * p.1 := by linarith [mul_nonneg ht_pos.le hu_pos.le]
        rw [EReal.coe_le_coe_iff, smul_eq_mul, ex1Fun_ge_one hx_ge, ex1Fun_ge_one le_rfl]
        have hdiv : (1 + p.2 * p.1 - 1) / p.2 = p.1 := by field_simp [ht_pos.ne']; ring
        linarith [min_le_right (h / 2) (h - r)]

/-- Complete formula for Clarke's directional derivative of `ex1Fun` at `x₀ = 1`:
`⊤` for `h < 0`, `0` for `h = 0`, and `h` for `0 < h`. -/
theorem ex1Fun_clarkeDirDeriv_one (h : ℝ) :
    clarkeDirDeriv ex1Fun 1 h = if h < 0 then ⊤ else (h : EReal) := by
  split_ifs with hh
  · refine ereal_eq_top_of_forall_coe_le fun r ↦ ?_
    have hseq : Tendsto (fun n : ℕ ↦ ((1 : ℝ), 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (1 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
      Tendsto.prodMk tendsto_const_nhds (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
          Eventually.of_forall fun _ ↦ div_pos zero_lt_one (by positivity)⟩)
    rw [clarkeDirDeriv_def]
    have hcomp := limsup_comp_le_of_tendsto hseq
      (fun p : ℝ × ℝ ↦ (((ex1Fun (p.1 + p.2 • h) - ex1Fun p.1) / p.2 : ℝ) : EReal))
    have htop : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1 - h) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
        (tendsto_const_nhds (x := -h))
    have hev : ∀ᶠ n : ℕ in atTop, (r : EReal) ≤
        (((ex1Fun (1 + (1 / ((n : ℝ) + 1)) • h) - ex1Fun 1) /
          (1 / ((n : ℝ) + 1)) : ℝ) : EReal) := by
      filter_upwards [htop.eventually (eventually_ge_atTop r)] with n hn
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hx_lt : 1 + (1 / ((n : ℝ) + 1)) * h < 1 := by nlinarith [one_div_pos.mpr hnpos]
      rw [EReal.coe_le_coe_iff, smul_eq_mul, ex1Fun_lt_one hx_lt, ex1Fun_ge_one le_rfl]
      have hdiv : (-(1 + 1 / ((n : ℝ) + 1) * h) + 3 - 1) / (1 / ((n : ℝ) + 1)) =
          (n : ℝ) + 1 - h := by field_simp [hnpos.ne']; ring
      rwa [hdiv]
    exact ((Filter.limsup_const (f := atTop) (r : EReal)).symm.trans_le
      (Filter.limsup_le_limsup hev)).trans (by simpa using hcomp)
  · rcases eq_or_lt_of_le (not_lt.mp hh) with rfl | hh_pos
    · simp [clarkeDirDeriv_zero_right]
    · refine le_antisymm ?_ (ex1Fun_hasDirDerivAt_one_pos hh_pos).le_clarkeDirDeriv
      rw [clarkeDirDeriv_def]
      refine ereal_limsup_le_of_eventually_le ?_
      filter_upwards [prod_mem_prod (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 3 / 2))
        (Ioo_mem_nhdsGT (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hh_pos))] with
        p ⟨⟨_, hy_lt⟩, ht_pos, ht_lt⟩
      rw [EReal.coe_le_coe_iff, smul_eq_mul]
      rcases lt_or_ge p.1 1 with hy1 | hy1
      · rcases lt_or_ge (p.1 + p.2 * h) 1 with hyt1 | hyt1
        · rw [ex1Fun_lt_one hyt1, ex1Fun_lt_one hy1]
          have hdiv : (-(p.1 + p.2 * h) + 3 - (-p.1 + 3)) / p.2 = -h := by
            field_simp [ht_pos.ne']; ring
          linarith
        · rw [ex1Fun_ge_one hyt1, ex1Fun_lt_one hy1]
          have hth : p.2 * h < 1 / 2 := (lt_div_iff₀ hh_pos).mp ht_lt
          have hnum : p.1 + p.2 * h - (-p.1 + 3) < 0 := by linarith
          exact (div_nonpos_of_nonpos_of_nonneg hnum.le ht_pos.le).trans hh_pos.le
      · rw [ex1Fun_ge_one (by nlinarith), ex1Fun_ge_one hy1]
        have hdiv : (p.1 + p.2 * h - p.1) / p.2 = h := by field_simp [ht_pos.ne']; ring
        rw [hdiv]

/-- Comparison for `ex1Fun` at `x₀ = 1`: for `0 < h`, all four
derivatives equal `h`, while for `h < 0`, `f₁ʳ(1; h) = -h < +∞ = df₁(1; h) = f₁°(1; h)` and
`f₁'(1; h)` does not exist finitely. -/
theorem ex1Fun_regularity_one_comparison (h : ℝ) :
    (0 < h →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) 1 h = (h : EReal) ∧
        rockafellarSubderiv (fun z ↦ (ex1Fun z : EReal)) 1 h = (h : EReal) ∧
        HasDirDerivAt ex1Fun h 1 h ∧
        clarkeDirDeriv ex1Fun 1 h = (h : EReal)) ∧
    (h < 0 →
      radialEpideriv (fun z ↦ (ex1Fun z : EReal)) 1 h = ((-h : ℝ) : EReal) ∧
        rockafellarSubderiv (fun z ↦ (ex1Fun z : EReal)) 1 h = ⊤ ∧
        (¬ ∃ d : ℝ, HasDirDerivAt ex1Fun d 1 h) ∧
        clarkeDirDeriv ex1Fun 1 h = ⊤) := by
  refine ⟨fun hh ↦ ?_, fun hh ↦ ?_⟩
  · have hnot : ¬ h < 0 := not_lt.mpr hh.le
    refine ⟨(radialEpideriv_ex1Fun 1 h).2.2.1 ⟨rfl, hh⟩, ?_,
      ex1Fun_hasDirDerivAt_one_pos hh, ?_⟩
    · simp [ex1Fun_rockafellarSubderiv_one h, hnot]
    · simp [ex1Fun_clarkeDirDeriv_one h, hnot]
  · refine ⟨(radialEpideriv_ex1Fun 1 h).1 ⟨le_rfl, hh⟩, ?_,
      ex1Fun_not_hasDirDerivAt_one_neg hh, ?_⟩
    · simp [ex1Fun_rockafellarSubderiv_one h, hh]
    · simp [ex1Fun_clarkeDirDeriv_one h, hh]

end Ex1FunAtOne

/-! ### Example  (`ex3Fun` at `x₀ < -1`, `x₀ = -1`, `x₀ = 0`) -/

section Ex3FunRegularity

/-- On the open ray `x₀ < -1`, `ex3Fun` agrees locally with `-4 * x - 4` and has strict
derivative `-4`. -/
theorem ex3Fun_hasStrictDerivAt_lt_neg_one {x₀ : ℝ} (hx₀ : x₀ < -1) :
    HasStrictDerivAt ex3Fun (-4) x₀ := by
  have hlin : HasStrictDerivAt (fun x : ℝ ↦ -4 * x - 4) (-4) x₀ := by
    have hfn : (fun x : ℝ ↦ (-4 : ℝ) * id x - (4 : ℝ)) = fun x : ℝ ↦ -4 * x - 4 := by
      funext x; simp
    have hval : (-4 : ℝ) * 1 = -4 := by ring
    have h1 := ((hasStrictDerivAt_id x₀).const_mul (-4 : ℝ)).sub_const (4 : ℝ)
    rwa [hfn, hval] at h1
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx₀] with x hx
  exact (ex3Fun_le_neg_one hx.le).symm

/-- Regularity of `ex3Fun` for `x₀ < -1` (`\eqref{radekclarkedirderrock}`): all four derivatives
equal `-4 * h` and the global Clarke domination hypothesis `\eqref{maindircondeqthm}` holds. -/
theorem ex3Fun_regularity_lt_neg_one {x₀ : ℝ} (hx₀ : x₀ < -1) (h : ℝ) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-4 * h : ℝ) : EReal) ∧
      rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-4 * h : ℝ) : EReal) ∧
      HasDirDerivAt ex3Fun (-4 * h) x₀ h ∧
      dirDeriv ex3Fun x₀ h = -4 * h ∧
      clarkeDirDeriv ex3Fun x₀ h = ((-4 * h : ℝ) : EReal) ∧
      ∀ x : ℝ, clarkeDirDeriv ex3Fun x₀ (x - x₀) ≤ ((ex3Fun x - ex3Fun x₀ : ℝ) : EReal) := by
  have hsd := (ex3Fun_hasStrictDerivAt_lt_neg_one hx₀).hasStrictFDerivAt
  have hdir : HasDirDerivAt ex3Fun (-4 * h) x₀ h := by
    simpa [ContinuousLinearMap.toSpanSingleton_apply, mul_comm] using
      hasDirDerivAt_of_hasFDerivAt hsd.hasFDerivAt h
  have hlip : IsLocallyLipschitzAt ex3Fun x₀ := ex3Fun_isLocallyLipschitzAt x₀
  have hrock : rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) x₀ h = ((-4 * h : ℝ) : EReal) := by
    rw [rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip hdir,
      hdir.dirDeriv_eq]
  have hcl : ∀ w : ℝ, clarkeDirDeriv ex3Fun x₀ w = ((-4 * w : ℝ) : EReal) := fun w ↦ by
    simpa [ContinuousLinearMap.toSpanSingleton_apply, mul_comm] using hsd.clarkeDirDeriv_eq w
  refine ⟨(radialEpideriv_ex3Fun x₀ h).1 hx₀, hrock, hdir, hdir.dirDeriv_eq, hcl h, fun x ↦ ?_⟩
  rw [hcl (x - x₀), EReal.coe_le_coe_iff, ex3Fun_le_neg_one hx₀.le]
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [ex3Fun_le_zero hx0]
    have hneg : -(x + 1) ≤ |x + 1| := neg_le_abs (x + 1)
    linarith
  · rw [ex3Fun_gt_zero hx0]
    have habs : 0 ≤ |x - 1| := abs_nonneg (x - 1)
    linarith

/-- At `x₀ = -1`, `ex3Fun` has directional derivative `4 * |h|` in every direction `h`. -/
theorem ex3Fun_hasDirDerivAt_neg_one (h : ℝ) :
    HasDirDerivAt ex3Fun (4 * |h|) (-1) h := by
  rw [hasDirDerivAt_iff]
  refine tendsto_const_nhds.congr' ?_
  have hmem : Ioo (0 : ℝ) (1 / (|h| + 1)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos zero_lt_one (by positivity))
  filter_upwards [hmem] with t ⟨ht_pos, ht_lt⟩
  have hth_lt : |t * h| < 1 := by
    rw [abs_mul, abs_of_pos ht_pos]
    have hdiv : t * (|h| + 1) < 1 := (lt_div_iff₀ (by positivity)).mp ht_lt
    nlinarith [abs_nonneg h]
  have hle0 : -1 + t * h ≤ 0 := by linarith [(abs_lt.mp hth_lt).2]
  rw [smul_eq_mul, ex3Fun_le_zero hle0, ex3Fun_le_neg_one le_rfl]
  have hnorm : -1 + t * h + 1 = t * h := by ring
  rw [hnorm, abs_mul, abs_of_pos ht_pos]
  have hdiv : 4 * |h| = (4 * (t * |h|) - (-4 * -1 - 4)) / t := by
    field_simp [ht_pos.ne']; ring
  exact hdiv

/-- Explicit directional derivative of `ex3Fun` at `x₀ = -1`: `dirDeriv ex3Fun (-1) h = 4 * |h|`. -/
theorem ex3Fun_dirDeriv_neg_one (h : ℝ) :
    dirDeriv ex3Fun (-1) h = 4 * |h| :=
  (ex3Fun_hasDirDerivAt_neg_one h).dirDeriv_eq

/-- At `x₀ = -1`, Rockafellar's subderivative of `ex3Fun` equals `4 * |h|`. -/
theorem ex3Fun_rockafellarSubderiv_neg_one (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) (-1) h = ((4 * |h| : ℝ) : EReal) := by
  rw [rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt
    (ex3Fun_isLocallyLipschitzAt (-1)) (ex3Fun_hasDirDerivAt_neg_one h),
    ex3Fun_dirDeriv_neg_one h]

/-- At `x₀ = -1`, Clarke's directional derivative of `ex3Fun` equals `4 * |h|`. -/
theorem ex3Fun_clarkeDirDeriv_neg_one (h : ℝ) :
    clarkeDirDeriv ex3Fun (-1) h = ((4 * |h| : ℝ) : EReal) := by
  refine le_antisymm ?_ (ex3Fun_hasDirDerivAt_neg_one h).le_clarkeDirDeriv
  rw [clarkeDirDeriv_def]
  refine ereal_limsup_le_of_eventually_le ?_
  let δ : ℝ := min (1 / 2) (1 / (2 * (|h| + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
  filter_upwards [prod_mem_prod (Ioo_mem_nhds (by linarith : (-1 : ℝ) - 1 / 2 < -1)
    (by norm_num : (-1 : ℝ) < -1 / 2)) (Ioo_mem_nhdsGT hδ)] with p ⟨⟨_, hy_lt⟩, ht_pos, ht_lt⟩
  have hyt_le0 : p.1 + p.2 * h ≤ 0 := by
    have ht_bd : p.2 < 1 / (2 * (|h| + 1)) := ht_lt.trans_le (min_le_right _ _)
    have hmul : p.2 * (|h| + 1) < 1 / 2 := by
      have : p.2 * (2 * (|h| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp ht_bd
      linarith
    have hle : p.2 * h ≤ p.2 * |h| := mul_le_mul_of_nonneg_left (le_abs_self h) ht_pos.le
    nlinarith [abs_nonneg h]
  rw [EReal.coe_le_coe_iff, smul_eq_mul, ex3Fun_le_zero hyt_le0, ex3Fun_le_zero (by linarith)]
  have htri : |p.1 + p.2 * h + 1| - |p.1 + 1| ≤ |p.2 * h| := by
    calc |p.1 + p.2 * h + 1| - |p.1 + 1|
        ≤ |(p.1 + p.2 * h + 1) - (p.1 + 1)| := abs_sub_abs_le_abs_sub _ _
      _ = |p.2 * h| := by ring_nf
  rw [abs_mul, abs_of_pos ht_pos] at htri
  exact (div_le_iff₀ ht_pos).mpr (by nlinarith)

/-- Strict separation at `x₀ = -1` for `0 < h` (`\eqref{clarkedirderrock}`):
`f₃ʳ(-1; h) = h ≠ 4h = df₃(-1; h) = f₃'(-1; h) = f₃°(-1; h)`, while `\eqref{maindircondeqthm}`
fails at `x = 1`. -/
theorem ex3Fun_regularity_neg_one {h : ℝ} (hh : 0 < h) :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) h = (h : EReal) ∧
      rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) (-1) h = ((4 * h : ℝ) : EReal) ∧
      dirDeriv ex3Fun (-1) h = 4 * h ∧
      clarkeDirDeriv ex3Fun (-1) h = ((4 * h : ℝ) : EReal) ∧
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) (-1) h ≠
        rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) (-1) h ∧
      ¬ ∀ x : ℝ, clarkeDirDeriv ex3Fun (-1) (x - (-1)) ≤
        ((ex3Fun x - ex3Fun (-1) : ℝ) : EReal) := by
  have hrad := (radialEpideriv_ex3Fun (-1) h).2.2.1 ⟨rfl, hh⟩
  have hrock : rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) (-1) h = ((4 * h : ℝ) : EReal) := by
    rw [ex3Fun_rockafellarSubderiv_neg_one h, abs_of_pos hh]
  have hdir : dirDeriv ex3Fun (-1) h = 4 * h := by
    rw [ex3Fun_dirDeriv_neg_one h, abs_of_pos hh]
  have hcl : clarkeDirDeriv ex3Fun (-1) h = ((4 * h : ℝ) : EReal) := by
    rw [ex3Fun_clarkeDirDeriv_neg_one h, abs_of_pos hh]
  refine ⟨hrad, hrock, hdir, hcl, ?_, ?_⟩
  · rw [hrad, hrock]
    intro heq
    rw [EReal.coe_eq_coe_iff] at heq
    linarith
  · intro hall
    have h1 := hall 1
    rw [ex3Fun_clarkeDirDeriv_neg_one (1 - (-1)), ex3Fun_ge_one le_rfl,
      ex3Fun_le_neg_one le_rfl, EReal.coe_le_coe_iff] at h1
    norm_num at h1

/-- Exact directional derivative, Rockafellar subderivative, and radial epiderivative of `ex3Fun`
at `x₀ = 0`: `4h` for `h ≤ 0` and `-h` for `h > 0`. -/
theorem ex3Fun_dirDeriv_rockafellarSubderiv_zero (h : ℝ) :
    HasDirDerivAt ex3Fun (if h ≤ 0 then 4 * h else -h) 0 h ∧
      dirDeriv ex3Fun 0 h = (if h ≤ 0 then 4 * h else -h) ∧
      rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) 0 h =
        ((if h ≤ 0 then 4 * h else -h : ℝ) : EReal) ∧
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 0 h =
        ((if h ≤ 0 then 4 * h else -h : ℝ) : EReal) := by
  have hdir : HasDirDerivAt ex3Fun (if h ≤ 0 then 4 * h else -h) 0 h := by
    rw [hasDirDerivAt_iff]
    refine tendsto_const_nhds.congr' ?_
    have hmem : Ioo (0 : ℝ) (1 / (|h| + 1)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (div_pos zero_lt_one (by positivity))
    filter_upwards [hmem] with t ⟨ht_pos, ht_lt⟩
    have hth_lt : |t * h| < 1 := by
      rw [abs_mul, abs_of_pos ht_pos]
      have hdiv : t * (|h| + 1) < 1 := (lt_div_iff₀ (by positivity)).mp ht_lt
      nlinarith [abs_nonneg h]
    have hth_bd := abs_lt.mp hth_lt
    rw [zero_add, smul_eq_mul, ex3Fun_le_zero le_rfl]
    have h0 : 4 * |(0 : ℝ) + 1| = 4 := by norm_num
    rw [h0]
    split_ifs with hh
    · have hle0 : t * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hh
      rw [ex3Fun_Icc_neg_one_zero (by linarith) hle0]
      field_simp [ht_pos.ne']; ring
    · have hgt0 : 0 < t * h := mul_pos ht_pos (not_le.mp hh)
      rw [ex3Fun_Icc_zero_one hgt0.le hth_bd.2.le]
      field_simp [ht_pos.ne']; ring
  have hrock : rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) 0 h =
      ((if h ≤ 0 then 4 * h else -h : ℝ) : EReal) := by
    rw [rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt
      (ex3Fun_isLocallyLipschitzAt 0) hdir, hdir.dirDeriv_eq]
  have hrad : radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 0 h =
      ((if h ≤ 0 then 4 * h else -h : ℝ) : EReal) := by
    split_ifs with hh
    · rcases eq_or_lt_of_le hh with rfl | hh_neg
      · simpa using (radialEpideriv_ex3Fun 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl
      · exact (radialEpideriv_ex3Fun 0 h).2.2.2.2.2.2.2.1 ⟨rfl, hh_neg⟩
    · exact (radialEpideriv_ex3Fun 0 h).2.2.2.2.2.2.1 ⟨rfl, not_le.mp hh⟩
  exact ⟨hdir, hdir.dirDeriv_eq, hrock, hrad⟩

/-- Exact Clarke directional derivative of `ex3Fun` at `x₀ = 0`:
`-h` for `h ≤ 0` and `4h` for `h > 0`. -/
theorem ex3Fun_clarkeDirDeriv_zero (h : ℝ) :
    clarkeDirDeriv ex3Fun 0 h = ((if h ≤ 0 then -h else 4 * h : ℝ) : EReal) := by
  split_ifs with hh
  · rcases eq_or_lt_of_le hh with rfl | hh_neg
    · simp [clarkeDirDeriv_zero_right]
    · refine le_antisymm ?_ ?_
      · rw [clarkeDirDeriv_def]
        refine ereal_limsup_le_of_eventually_le ?_
        let δ : ℝ := min (1 / 2) (1 / (2 * (|h| + 1)))
        have hδ : 0 < δ := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
        filter_upwards [prod_mem_prod (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1 / 2)) (Ioo_mem_nhdsGT hδ)] with
          p ⟨⟨hy_gt, hy_lt⟩, ht_pos, ht_lt⟩
        have hyt_gt : -1 < p.1 + p.2 * h := by
          have ht_bd : p.2 < 1 / (2 * (|h| + 1)) := ht_lt.trans_le (min_le_right _ _)
          have hmul : p.2 * (|h| + 1) < 1 / 2 := by
            have : p.2 * (2 * (|h| + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp ht_bd
            linarith
          have hle : -(p.2 * |h|) ≤ p.2 * h := by
            have h1 : p.2 * (-|h|) ≤ p.2 * h :=
              mul_le_mul_of_nonneg_left (by rw [abs_of_neg hh_neg, neg_neg]) ht_pos.le
            linarith
          nlinarith [abs_nonneg h]
        have hyt_lt : p.1 + p.2 * h < 1 := by nlinarith
        rw [EReal.coe_le_coe_iff, smul_eq_mul]
        rcases le_or_gt p.1 0 with hy0 | hy0
        · rw [ex3Fun_Icc_neg_one_zero (by linarith) hy0,
            ex3Fun_Icc_neg_one_zero (by linarith) (by nlinarith)]
          have hdiv : (4 * (p.1 + p.2 * h) + 4 - (4 * p.1 + 4)) / p.2 = 4 * h := by
            field_simp [ht_pos.ne']; ring
          linarith
        · rcases le_or_gt (p.1 + p.2 * h) 0 with hyt0 | hyt0
          · rw [ex3Fun_Icc_zero_one hy0.le (by linarith),
              ex3Fun_Icc_neg_one_zero hyt_gt.le hyt0]
            have hnum : 4 * (p.1 + p.2 * h) + 4 - (-p.1 + 4) ≤ p.2 * (-h) := by linarith
            exact (div_le_iff₀ ht_pos).mpr (by linarith)
          · rw [ex3Fun_Icc_zero_one hy0.le (by linarith),
              ex3Fun_Icc_zero_one hyt0.le hyt_lt.le]
            have hdiv : (-(p.1 + p.2 * h) + 4 - (-p.1 + 4)) / p.2 = -h := by
              field_simp [ht_pos.ne']; ring
            rw [hdiv]
      · have hseq : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1), 1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1))))
            atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
          Tendsto.prodMk (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            (tendsto_nhdsWithin_iff.mpr
              ⟨tendsto_const_nhds.div_atTop
                  ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
                    (by positivity : 0 < 2 * (|h| + 1))),
                Eventually.of_forall fun _ ↦ div_pos zero_lt_one (by positivity)⟩)
        rw [clarkeDirDeriv_def]
        have hcomp := limsup_comp_le_of_tendsto hseq
          (fun p : ℝ × ℝ ↦ (((ex3Fun (p.1 + p.2 • h) - ex3Fun p.1) / p.2 : ℝ) : EReal))
        have hconst : (fun n : ℕ ↦
            (((ex3Fun (1 / ((n : ℝ) + 1) +
                  (1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1))) • h) -
                ex3Fun (1 / ((n : ℝ) + 1))) /
              (1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1))) : ℝ) : EReal)) =
            fun _ ↦ ((-h : ℝ) : EReal) := by
          ext n
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hy_pos : 0 < 1 / ((n : ℝ) + 1) := div_pos zero_lt_one hn
          have hy_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn.le
          have ht_pos : 0 < 1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1)) :=
            div_pos zero_lt_one (by positivity)
          have hsum_pos : 0 < 1 / ((n : ℝ) + 1) +
              1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1)) * h := by
            have habs : |h| = -h := abs_of_neg hh_neg
            have heq : 1 / ((n : ℝ) + 1) + 1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1)) * h =
                (2 * (|h| + 1) + h) / ((2 * (|h| + 1)) * ((n : ℝ) + 1)) := by
              field_simp [hn.ne']
            rw [heq]
            exact div_pos (by linarith) (by positivity)
          have hsum_le : 1 / ((n : ℝ) + 1) +
              1 / ((2 * (|h| + 1)) * ((n : ℝ) + 1)) * h ≤ 1 := by nlinarith
          rw [smul_eq_mul, ex3Fun_Icc_zero_one hsum_pos.le hsum_le,
            ex3Fun_Icc_zero_one hy_pos.le hy_le]
          congr 1; field_simp [ht_pos.ne']; ring
        exact (Filter.limsup_const (f := atTop) ((-h : ℝ) : EReal)).symm.trans_le
          (hconst ▸ hcomp)
  · have hh_pos : 0 < h := not_le.mp hh
    refine le_antisymm ?_ ?_
    · rw [clarkeDirDeriv_def]
      refine ereal_limsup_le_of_eventually_le ?_
      let δ : ℝ := min (1 / 2) (1 / (2 * (h + 1)))
      have hδ : 0 < δ := lt_min (by norm_num) (div_pos zero_lt_one (by positivity))
      filter_upwards [prod_mem_prod (Ioo_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1 / 2)) (Ioo_mem_nhdsGT hδ)] with
        p ⟨⟨hy_gt, hy_lt⟩, ht_pos, ht_lt⟩
      have hyt_gt : -1 < p.1 + p.2 * h := by nlinarith
      have hyt_lt : p.1 + p.2 * h < 1 := by
        have ht_bd : p.2 < 1 / (2 * (h + 1)) := ht_lt.trans_le (min_le_right _ _)
        have hmul : p.2 * (h + 1) < 1 / 2 := by
          have : p.2 * (2 * (h + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp ht_bd
          linarith
        nlinarith
      rw [EReal.coe_le_coe_iff, smul_eq_mul]
      rcases le_or_gt p.1 0 with hy0 | hy0
      · rcases le_or_gt (p.1 + p.2 * h) 0 with hyt0 | hyt0
        · rw [ex3Fun_Icc_neg_one_zero (by linarith) hy0,
            ex3Fun_Icc_neg_one_zero hyt_gt.le hyt0]
          have hdiv : (4 * (p.1 + p.2 * h) + 4 - (4 * p.1 + 4)) / p.2 = 4 * h := by
            field_simp [ht_pos.ne']; ring
          rw [hdiv]
        · rw [ex3Fun_Icc_neg_one_zero (by linarith) hy0,
            ex3Fun_Icc_zero_one hyt0.le hyt_lt.le]
          have hnum : -(p.1 + p.2 * h) + 4 - (4 * p.1 + 4) ≤ p.2 * (4 * h) := by linarith
          exact (div_le_iff₀ ht_pos).mpr (by linarith)
      · rw [ex3Fun_Icc_zero_one hy0.le (by linarith),
          ex3Fun_Icc_zero_one (by nlinarith) hyt_lt.le]
        have hdiv : (-(p.1 + p.2 * h) + 4 - (-p.1 + 4)) / p.2 = -h := by
          field_simp [ht_pos.ne']; ring
        linarith
    · have hseq : Tendsto (fun n : ℕ ↦ (-1 / ((n : ℝ) + 1), 1 / ((2 * (h + 1)) * ((n : ℝ) + 1))))
          atTop (𝓝 (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ)) :=
        Tendsto.prodMk
          (by simpa [neg_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
          (tendsto_nhdsWithin_iff.mpr
            ⟨tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
                  (by positivity : 0 < 2 * (h + 1))),
              Eventually.of_forall fun _ ↦ div_pos zero_lt_one (by positivity)⟩)
      rw [clarkeDirDeriv_def]
      have hcomp := limsup_comp_le_of_tendsto hseq
        (fun p : ℝ × ℝ ↦ (((ex3Fun (p.1 + p.2 • h) - ex3Fun p.1) / p.2 : ℝ) : EReal))
      have hconst : (fun n : ℕ ↦
          (((ex3Fun (-1 / ((n : ℝ) + 1) +
                (1 / ((2 * (h + 1)) * ((n : ℝ) + 1))) • h) -
              ex3Fun (-1 / ((n : ℝ) + 1))) /
            (1 / ((2 * (h + 1)) * ((n : ℝ) + 1))) : ℝ) : EReal)) =
          fun _ ↦ ((4 * h : ℝ) : EReal) := by
        ext n
        have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hy_ge : -1 ≤ -1 / ((n : ℝ) + 1) := by
          rw [neg_div, neg_le_neg_iff]; exact div_le_one_of_le₀ hn1 hn.le
        have hy_le : -1 / ((n : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le
        have ht_pos : 0 < 1 / ((2 * (h + 1)) * ((n : ℝ) + 1)) :=
          div_pos zero_lt_one (by positivity)
        have hsum_le : -1 / ((n : ℝ) + 1) +
            1 / ((2 * (h + 1)) * ((n : ℝ) + 1)) * h ≤ 0 := by
          have heq : -1 / ((n : ℝ) + 1) + 1 / ((2 * (h + 1)) * ((n : ℝ) + 1)) * h =
              (-(2 * (h + 1)) + h) / ((2 * (h + 1)) * ((n : ℝ) + 1)) := by
            field_simp [hn.ne']
          rw [heq]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
        have hsum_ge : -1 ≤ -1 / ((n : ℝ) + 1) +
            1 / ((2 * (h + 1)) * ((n : ℝ) + 1)) * h := by nlinarith
        rw [smul_eq_mul, ex3Fun_Icc_neg_one_zero hsum_ge hsum_le,
          ex3Fun_Icc_neg_one_zero hy_ge hy_le]
        congr 1; field_simp [ht_pos.ne']; ring
      exact (Filter.limsup_const (f := atTop) ((4 * h : ℝ) : EReal)).symm.trans_le (hconst ▸ hcomp)

/-- At `x₀ = 0`, `ex3Fun` satisfies the domination hypothesis `\eqref{condradepidereqdirder}`
of Corollary  globally. -/
theorem ex3Fun_condradepidereqdirder_zero (x : ℝ) :
    dirDeriv ex3Fun 0 (x - 0) ≤ ex3Fun x - ex3Fun 0 := by
  rw [sub_zero, (ex3Fun_dirDeriv_rockafellarSubderiv_zero x).2.1, ex3Fun_le_zero le_rfl]
  have h0 : 4 * |(0 : ℝ) + 1| = 4 := by norm_num
  rw [h0]
  split_ifs with hx
  · rw [ex3Fun_le_zero hx]
    linarith [neg_le_abs (x + 1), le_abs_self (x + 1)]
  · rw [ex3Fun_gt_zero (not_le.mp hx)]
    linarith [neg_le_abs (x - 1)]

/-- Disproof of the sign-flipped formulas and universal strict-inequality claim in Example
 at `x₀ = 0` (`arXiv:2209.02118v1`, lines 1050–1066): at `h = 1`,
`f₃ʳ(0; 1) = df₃(0; 1) = f₃'(0; 1) = -1 ≠ 1`; at `h = -1`, all three equal `-4 ≠ 4` while
`f₃°(0; -1) = 1 ≠ -1`; and at `h = 0`, all four derivatives vanish and coincide. -/
theorem ex3Fun_regularity_zero_discrepancies :
    radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 0 1 = (-1 : EReal) ∧
      rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) 0 1 = (-1 : EReal) ∧
      dirDeriv ex3Fun 0 1 = -1 ∧
      (-1 : ℝ) ≠ 1 ∧
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 0 (-1) = (-4 : EReal) ∧
      rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) 0 (-1) = (-4 : EReal) ∧
      dirDeriv ex3Fun 0 (-1) = -4 ∧
      (-4 : ℝ) ≠ 4 ∧
      clarkeDirDeriv ex3Fun 0 (-1) = (1 : EReal) ∧
      (1 : EReal) ≠ (-1 : EReal) ∧
      radialEpideriv (fun z ↦ (ex3Fun z : EReal)) 0 0 = 0 ∧
      rockafellarSubderiv (fun z ↦ (ex3Fun z : EReal)) 0 0 = 0 ∧
      (dirDeriv ex3Fun 0 0 : EReal) = 0 ∧
      clarkeDirDeriv ex3Fun 0 0 = 0 := by
  have h1 := ex3Fun_dirDeriv_rockafellarSubderiv_zero 1
  have hm1 := ex3Fun_dirDeriv_rockafellarSubderiv_zero (-1)
  have h0 := ex3Fun_dirDeriv_rockafellarSubderiv_zero 0
  have hclm1 := ex3Fun_clarkeDirDeriv_zero (-1)
  have hcl0 := ex3Fun_clarkeDirDeriv_zero 0
  simp only [show ¬ ((1 : ℝ) ≤ 0) by norm_num, ↓reduceIte] at h1
  simp only [show ((-1 : ℝ) ≤ 0) by norm_num, ↓reduceIte] at hm1 hclm1
  simp only [show ((0 : ℝ) ≤ 0) by norm_num, ↓reduceIte] at h0 hcl0
  have h1m : ((-1 : ℝ) : EReal) = (-1 : EReal) := by norm_num
  have h4eq : (4 * (-1 : ℝ) : ℝ) = (-4 : ℝ) := by norm_num
  have h4m : ((-4 : ℝ) : EReal) = (-4 : EReal) := by
    rw [EReal.coe_neg]; rfl
  have hp1 : ((-(-1 : ℝ) : ℝ) : EReal) = (1 : EReal) := by norm_num
  have hz : ((4 * (0 : ℝ) : ℝ) : EReal) = 0 := by norm_num
  have hnz : ((-0 : ℝ) : EReal) = 0 := by norm_num
  rw [h1m] at h1
  rw [h4eq] at hm1
  rw [h4m] at hm1
  rw [hp1] at hclm1
  rw [hz] at h0
  rw [hnz] at hcl0
  refine ⟨h1.2.2.2, h1.2.2.1, h1.2.1, by norm_num, hm1.2.2.2, hm1.2.2.1, hm1.2.1,
    by norm_num, hclm1, EReal.coe_ne_coe_iff.mpr (by norm_num),
    h0.2.2.2, h0.2.2.1, by simp [h0.2.1], hcl0⟩

end Ex3FunRegularity

end Papers.arxiv_2209_02118
