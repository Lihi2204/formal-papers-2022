module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.WaveOperators

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Huygens-Weighted Norms, Exterior-Cone Support, and Characteristic Strip Bounds

Defines the Section 5 weighted supremum norms `normThree` (`‖·‖₃`), `normFour` (`‖·‖₄`), and
`normSupOn` (`‖·‖_∞`), the Huygens-exterior support condition `InExteriorConeOn`
(`(t - R)_+ ≤ |x| ≤ t + R`), and the characteristic strip indicator `exteriorConeInd`, together with
their boundedness, `clampTime`, `tsupport`, and integral bounds on `ℝ × [0, T]`.

## Main declarations

- `Papers.arxiv_2205_07198.normThree`: weighted supremum norm
  `\sup_{(x,t) \in \mathbb{R} \times [0,T]} (t + |x| + R)^{-1} |U(x,t)|`.
- `Papers.arxiv_2205_07198.huygensWeight`, `Papers.arxiv_2205_07198.normFour`: Huygens-cone
  piecewise weighted supremum norm on `D = {t - |x| ≥ R}`.
- `Papers.arxiv_2205_07198.normSupOn`, `Papers.arxiv_2205_07198.InExteriorConeOn`: unweighted
  supremum norm on `ℝ × [0, T]` and support in `{(x, t) : (t - R)_+ ≤ |x| ≤ t + R}`.
- `Papers.arxiv_2205_07198.inExteriorConeOn_iff_tsupport`,
  `Papers.arxiv_2205_07198.eq_zero_of_inExteriorConeOn_of_lt`: topological support
  characterization and boundary vanishing on `s - |y| = R` for `s < T`.
- `Papers.arxiv_2205_07198.exteriorConeInd`, `integral_exteriorConeInd_y_le`,
  `integral_exteriorConeInd_char_sum_le`: indicator of `{|y| ≤ s + R ∧ s - |y| < R}` and
  characteristic-strip integral bounds.

## Source correspondence

- Section 5 (lines 1175–1183, 1215–1289) and Sections 6–7 in
  `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

- In `MST_arXiv3.tex:1247`, the printed support condition
  `\mathrm{supp}\,U^0 \subset \{(x,t) \in \mathbb{R} \times [0,T] : (t - |x|)_+ \le |x| \le t + R\}`
  is a typographical slip for `(t - R)_+ \le |x| \le t + R`; see `InExteriorConeOn` and
  `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

/-! ### Weighted Norms and Exterior-Cone Support -/

/-- Weighted supremum norm
`\|U\|_3 := \sup_{(x,t) \in \mathbb{R} \times [0,T]} (t + |x| + R)^{-1} |U(x,t)|`. -/
noncomputable def normThree (R T : ℝ) (U : ℝ × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t + |x| + R)⁻¹ * |U (x, t)|}

theorem normThree_def (R T : ℝ) (U : ℝ × ℝ → ℝ) :
    normThree R T U =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t + |x| + R)⁻¹ * |U (x, t)|} := by
  unfold normThree; rfl

@[simp]
theorem normThree_apply (R T : ℝ) (U : ℝ × ℝ → ℝ) :
    normThree R T U =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t + |x| + R)⁻¹ * |U (x, t)|} := by
  unfold normThree; rfl

/-- Piecewise weight `\chi_D(x,t) + (1 - \chi_D(x,t))(t + |x| + R)^{-1}` on the strong Huygens
region `D = {t - |x| ≥ R}`. -/
noncomputable def huygensWeight (R x t : ℝ) : ℝ :=
  if R ≤ t - |x| then 1 else (t + |x| + R)⁻¹

theorem huygensWeight_def (R x t : ℝ) :
    huygensWeight R x t = if R ≤ t - |x| then 1 else (t + |x| + R)⁻¹ := by
  unfold huygensWeight; rfl

@[simp]
theorem huygensWeight_apply (R x t : ℝ) :
    huygensWeight R x t = if R ≤ t - |x| then 1 else (t + |x| + R)⁻¹ := by
  unfold huygensWeight; rfl

/-- Huygens-weighted supremum norm `\|W\|_4` on `\mathbb{R} \times [0,T]`. -/
noncomputable def normFour (R T : ℝ) (W : ℝ × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = huygensWeight R x t * |W (x, t)|}

theorem normFour_def (R T : ℝ) (W : ℝ × ℝ → ℝ) :
    normFour R T W =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = huygensWeight R x t * |W (x, t)|} := by
  unfold normFour; rfl

@[simp]
theorem normFour_apply (R T : ℝ) (W : ℝ × ℝ → ℝ) :
    normFour R T W =
      sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = huygensWeight R x t * |W (x, t)|} := by
  unfold normFour; rfl

/-- Unweighted supremum norm `\|U^0\|_\infty` on `\mathbb{R} \times [0, T]`. -/
noncomputable def normSupOn (T : ℝ) (U0 : ℝ × ℝ → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |U0 (x, t)|}

theorem normSupOn_def (T : ℝ) (U0 : ℝ × ℝ → ℝ) :
    normSupOn T U0 = sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |U0 (x, t)|} := by
  unfold normSupOn; rfl

@[simp]
theorem normSupOn_apply (T : ℝ) (U0 : ℝ × ℝ → ℝ) :
    normSupOn T U0 = sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |U0 (x, t)|} := by
  unfold normSupOn; rfl

/-- Function `U0` has support on `ℝ × [0, T]` inside `{(x, t) : (t - R)_+ ≤ |x| ≤ t + R}`, i.e.
vanishes whenever `t + R < |x|` or `R < t - |x|`. -/
def InExteriorConeOn (R T : ℝ) (U0 : ℝ × ℝ → ℝ) : Prop :=
  ∀ x t, t ∈ Icc (0 : ℝ) T → (t + R < |x| ∨ R < t - |x|) → U0 (x, t) = 0

theorem inExteriorConeOn_def (R T : ℝ) (U0 : ℝ × ℝ → ℝ) :
    InExteriorConeOn R T U0 ↔
      ∀ x t, t ∈ Icc (0 : ℝ) T → (t + R < |x| ∨ R < t - |x|) → U0 (x, t) = 0 := Iff.rfl

@[simp]
theorem inExteriorConeOn_iff {R T : ℝ} {U0 : ℝ × ℝ → ℝ} :
    InExteriorConeOn R T U0 ↔
      ∀ x t, t ∈ Icc (0 : ℝ) T → (t + R < |x| ∨ R < t - |x|) → U0 (x, t) = 0 := Iff.rfl

/-- Equivalence between `InExteriorConeOn R T U0` and the topological support inclusion
`\mathrm{supp}|_{\mathbb{R} \times [0, T]} U^0 \subset \{(x, t) : (t - R)_+ \le |x| \le t + R\}`. -/
theorem inExteriorConeOn_iff_tsupport {R T : ℝ} {U0 : ℝ × ℝ → ℝ} :
    InExteriorConeOn R T U0 ↔
      tsupport (fun q : ℝ × Icc (0 : ℝ) T ↦ U0 (q.1, q.2)) ⊆
        {q | max ((q.2 : ℝ) - R) 0 ≤ |q.1| ∧ |q.1| ≤ (q.2 : ℝ) + R} := by
  set K : Set (ℝ × Icc (0 : ℝ) T) :=
    {q | max ((q.2 : ℝ) - R) 0 ≤ |q.1| ∧ |q.1| ≤ (q.2 : ℝ) + R}
  have hK : IsClosed K :=
    (isClosed_le
      (((continuous_subtype_val.comp continuous_snd).sub continuous_const).max continuous_const)
      (continuous_abs.comp continuous_fst)).inter
      (isClosed_le (continuous_abs.comp continuous_fst)
        ((continuous_subtype_val.comp continuous_snd).add continuous_const))
  rw [inExteriorConeOn_iff]
  constructor
  · intro h
    refine closure_minimal ?_ hK
    rintro ⟨x, t, ht⟩ hne
    rw [Function.mem_support] at hne
    by_contra hnot
    apply hne
    apply h x t ht
    simp only [K, mem_ofPred_eq, max_le_iff, not_and_or, not_le] at hnot
    rcases hnot with (h1 | h0) | h2
    · exact Or.inr (by linarith)
    · exfalso; linarith [abs_nonneg x]
    · exact Or.inl h2
  · intro hsub x t ht hcond
    by_contra hne
    have hmem : ((x, ⟨t, ht⟩) : ℝ × Icc (0 : ℝ) T) ∈ K :=
      hsub (subset_tsupport _ (Function.mem_support.mpr hne))
    simp only [K, mem_ofPred_eq, max_le_iff] at hmem
    rcases hcond with hgt | hD <;> linarith [hmem.1.1, hmem.2]

theorem inExteriorConeOn_to_inLightConeOn {R T : ℝ} {U0 : ℝ × ℝ → ℝ}
    (h : InExteriorConeOn R T U0) : InLightConeOn R T U0 := by
  rw [inExteriorConeOn_iff] at h
  rw [inLightConeOn_iff]
  exact fun x t ht hgt ↦ h x t ht (Or.inl hgt)

theorem inExteriorConeOn_of_inLightCone_inHuygensRegion {R T : ℝ} {U0 : ℝ × ℝ → ℝ}
    (hcone : InLightCone R U0) (hhuyg : ∀ x t, InHuygensRegion R x t → U0 (x, t) = 0) :
    InExteriorConeOn R T U0 := by
  rw [inLightCone_iff] at hcone
  rw [inExteriorConeOn_iff]
  intro x t ht hcond
  rcases hcond with hgt | hD
  · exact hcone x t ht.1 hgt
  · exact hhuyg x t (inHuygensRegion_iff.mpr (le_of_lt hD))

/-- Continuity on `ℝ × [0, T]` forces `U0 (y, s) = 0` on the boundary `s - |y| = R` whenever
`s < T`. -/
theorem eq_zero_of_inExteriorConeOn_of_lt {R T : ℝ} {U0 : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InExteriorConeOn R T U0)
    {y s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (hs_lt : s < T) (hD : R ≤ s - |y|) :
    U0 (y, s) = 0 := by
  rcases eq_or_lt_of_le hD with heq | hlt
  · by_cases hy : y = 0
    · subst hy
      simp only [abs_zero, sub_zero] at heq
      subst heq
      set seq : ℕ → ℝ × ℝ := fun n ↦ (0, min T (R + 1 / ((n : ℝ) + 1)))
      have hmem : ∀ n, seq n ∈ univ ×ˢ Icc (0 : ℝ) T := fun n ↦
        ⟨trivial, le_min (le_trans hs.1 hs.2)
          (by linarith [hs.1, show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]),
          min_le_left _ _⟩
      have hlim : Filter.Tendsto seq Filter.atTop (nhds (0, R)) := by
        refine Filter.Tendsto.prodMk_nhds tendsto_const_nhds ?_
        have h1 := tendsto_const_nhds (x := R).add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at h1
        have h2 := tendsto_const_nhds (x := T).min h1
        rwa [min_eq_right (le_of_lt hs_lt)] at h2
      have hvan : ∀ n, U0 (seq n) = 0 := by
        intro n
        refine inExteriorConeOn_iff.mp hsupp 0 (min T (R + 1 / ((n : ℝ) + 1))) (hmem n).2
          (Or.inr ?_)
        rw [abs_zero, sub_zero]
        exact lt_min hs_lt (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      have htend := (hU0 (0, R) ⟨trivial, hs⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hlim
          (Filter.Eventually.of_forall hmem))
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ (hvan n).symm)
    · set seq : ℕ → ℝ × ℝ := fun n ↦ ((1 - 1 / ((n : ℝ) + 2)) * y, s)
      have hmem : ∀ n, seq n ∈ univ ×ˢ Icc (0 : ℝ) T := fun _ ↦ ⟨trivial, hs⟩
      have hlim : Filter.Tendsto seq Filter.atTop (nhds (y, s)) := by
        refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have hshift :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (Filter.tendsto_add_atTop_nat 1)
          exact hshift.congr fun n ↦ by dsimp; push_cast; ring_nf
        have h1 := (tendsto_const_nhds (x := (1 : ℝ)).sub h0).mul (tendsto_const_nhds (x := y))
        simpa using h1
      have hvan : ∀ n, U0 (seq n) = 0 := by
        intro n
        refine inExteriorConeOn_iff.mp hsupp _ s hs (Or.inr ?_)
        have hfac_pos : 0 < 1 - 1 / ((n : ℝ) + 2) := by
          have : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
          linarith
        have habs_pos : 0 < |y| := abs_pos.mpr hy
        rw [abs_mul, abs_of_pos hfac_pos]
        have hlt_abs : (1 - 1 / ((n : ℝ) + 2)) * |y| < |y| := by
          have hpos_div : 0 < (1 / ((n : ℝ) + 2)) * |y| := mul_pos (by positivity) habs_pos
          linarith
        linarith
      have htend := (hU0 (y, s) ⟨trivial, hs⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hlim
          (Filter.Eventually.of_forall hmem))
      exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n ↦ (hvan n).symm)
  · exact inExteriorConeOn_iff.mp hsupp y s hs (Or.inr hlt)

theorem huygensWeight_pos {R x t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) :
    0 < huygensWeight R x t := by
  rw [huygensWeight_apply]
  split_ifs
  · exact zero_lt_one
  · exact inv_pos.mpr (add_pos_of_nonneg_of_pos (add_nonneg ht (abs_nonneg x)) hR)

theorem huygensWeight_le_one {R x t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    huygensWeight R x t ≤ 1 := by
  rw [huygensWeight_apply]
  split_ifs
  · exact le_rfl
  · exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])

theorem inv_le_huygensWeight {R x t : ℝ} (hR : 1 ≤ R) :
    (t + |x| + R)⁻¹ ≤ huygensWeight R x t := by
  rw [huygensWeight_apply]
  split_ifs
  · exact inv_le_one_of_one_le₀ (by linarith [abs_nonneg x])
  · exact le_rfl

private lemma exists_bound_on_lightCone {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t, t ∈ Icc (0 : ℝ) T → |U (x, t)| ≤ M := by
  let K : Set (ℝ × ℝ) := Icc (-(T + R)) (T + R) ×ˢ Icc (0 : ℝ) T
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by dsimp; linarith, by dsimp; linarith⟩, ⟨le_rfl, hT⟩⟩
  have hK_sub : K ⊆ univ ×ˢ Icc (0 : ℝ) T := prod_mono (subset_univ _) Subset.rfl
  obtain ⟨p₀, _, hmax⟩ := hK_compact.exists_isMaxOn hK_ne (hU.norm.mono hK_sub)
  refine ⟨max 0 (|U p₀|), le_max_left _ _, fun x t ht ↦ ?_⟩
  by_cases hgt : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp x t ht hgt, abs_zero]
    exact le_max_left _ _
  · push Not at hgt
    exact le_trans (by simpa [Real.norm_eq_abs] using hmax ⟨abs_le.mp (by linarith [ht.2]), ht⟩)
      (le_max_right _ _)

theorem bddAbove_normThree {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T U) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = (t + |x| + R)⁻¹ * |U (x, t)|} := by
  obtain ⟨M, _, hbound⟩ := exists_bound_on_lightCone hR hT hU hsupp
  refine ⟨R⁻¹ * M, ?_⟩
  rintro r ⟨x, t, ht, rfl⟩
  have hinv : (t + |x| + R)⁻¹ ≤ R⁻¹ := inv_anti₀ hR (by linarith [ht.1, abs_nonneg x])
  exact mul_le_mul hinv (hbound x t ht) (abs_nonneg _) (inv_nonneg.mpr (le_of_lt hR))

private lemma sSup_Icc_nonneg (T : ℝ) (f : ℝ × ℝ → ℝ) (hf : ∃ x₀, 0 ≤ T → 0 ≤ f (x₀, 0)) :
    0 ≤ sSup {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = f (x, t)} := by
  let S := {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = f (x, t)}
  change 0 ≤ sSup S
  by_cases hT : T < 0
  · have hemp : S = ∅ := by
      ext r; simp only [S, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro x t ht; linarith [ht.1, ht.2]
    rw [hemp, Real.sSup_empty]
  · push Not at hT
    by_cases hbdd : BddAbove S
    · obtain ⟨x₀, hx₀⟩ := hf
      exact le_trans (hx₀ hT) (le_csSup hbdd ⟨x₀, 0, ⟨le_rfl, hT⟩, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]

theorem normThree_nonneg (R T : ℝ) (U : ℝ × ℝ → ℝ) : 0 ≤ normThree R T U := by
  rw [normThree_def]
  refine sSup_Icc_nonneg T (fun r ↦ (r.2 + |r.1| + R)⁻¹ * |U r|)
    ⟨|R| + 1, fun _ ↦ mul_nonneg (inv_nonneg.mpr ?_) (abs_nonneg _)⟩
  have hx₀ : |R| + 1 ≤ |(|R| + 1)| := by rw [abs_of_nonneg (by positivity : 0 ≤ |R| + 1)]
  linarith [neg_abs_le R]

theorem abs_le_normThree {R T : ℝ} (hR : 0 < R) {U : ℝ × ℝ → ℝ}
    (hU : ContinuousOn U (univ ×ˢ Icc (0 : ℝ) T))
    (hsupp : InLightConeOn R T U) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |U (x, t)| ≤ normThree R T U * (t + |x| + R) := by
  have hbdd := bddAbove_normThree hR (le_trans ht.1 ht.2) hU hsupp
  have hle : (t + |x| + R)⁻¹ * |U (x, t)| ≤ normThree R T U := by
    rw [normThree_def]; exact le_csSup hbdd ⟨x, t, ht, rfl⟩
  have hpos : 0 < t + |x| + R := by linarith [ht.1, abs_nonneg x]
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
  rwa [mul_comm ((t + |x| + R)⁻¹) (|U (x, t)|), mul_assoc,
    inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul

theorem normThree_le_of_forall {R T C : ℝ} (hT : 0 ≤ T) {U : ℝ × ℝ → ℝ}
    (h : ∀ x t, t ∈ Icc (0 : ℝ) T → (t + |x| + R)⁻¹ * |U (x, t)| ≤ C) :
    normThree R T U ≤ C := by
  rw [normThree_def]
  refine csSup_le ⟨(0 + |0| + R)⁻¹ * |U (0, 0)|, 0, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro r ⟨x, t, ht, rfl⟩; exact h x t ht

theorem normThree_le_of_abs_le {R T C : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {U : ℝ × ℝ → ℝ} (hsupp : InLightConeOn R T U)
    (h : ∀ x t, t ∈ Icc (0 : ℝ) T → |x| ≤ t + R → |U (x, t)| ≤ C * (t + |x| + R)) :
    normThree R T U ≤ C := by
  refine normThree_le_of_forall hT fun x t ht ↦ ?_
  have hpos : 0 < t + |x| + R := by linarith [ht.1, abs_nonneg x]
  by_cases hgt : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp x t ht hgt, abs_zero, mul_zero]; exact hC
  · push Not at hgt
    have hmul := mul_le_mul_of_nonneg_left (h x t ht hgt) (inv_nonneg.mpr (le_of_lt hpos))
    rwa [← mul_assoc, mul_comm _ C, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul

theorem bddAbove_normFour {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T W) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = huygensWeight R x t * |W (x, t)|} := by
  obtain ⟨M, _, hbound⟩ := exists_bound_on_lightCone hR hT hW hsupp
  refine ⟨max 1 R⁻¹ * M, ?_⟩
  rintro r ⟨x, t, ht, rfl⟩
  have hw : huygensWeight R x t ≤ max 1 R⁻¹ := by
    rw [huygensWeight_apply]
    split_ifs
    · exact le_max_left 1 R⁻¹
    · exact le_trans (inv_anti₀ hR (by linarith [ht.1, abs_nonneg x])) (le_max_right 1 R⁻¹)
  exact mul_le_mul hw (hbound x t ht) (abs_nonneg _) (le_trans zero_le_one (le_max_left 1 R⁻¹))

theorem normFour_nonneg (R T : ℝ) (W : ℝ × ℝ → ℝ) : 0 ≤ normFour R T W := by
  rw [normFour_def]
  refine sSup_Icc_nonneg T (fun r ↦ huygensWeight R r.1 r.2 * |W r|)
    ⟨|R| + 1, fun _ ↦ mul_nonneg ?_ (abs_nonneg _)⟩
  rw [huygensWeight_apply]; split_ifs
  · exact zero_le_one
  · have hx₀ : |R| + 1 ≤ |(|R| + 1)| := by rw [abs_of_nonneg (by positivity : 0 ≤ |R| + 1)]
    exact inv_nonneg.mpr (by linarith [neg_abs_le R])

theorem abs_le_normFour {R T : ℝ} (hR : 0 < R) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T))
    (hsupp : InLightConeOn R T W) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |W (x, t)| ≤ normFour R T W * (if R ≤ t - |x| then 1 else t + |x| + R) := by
  have hbdd := bddAbove_normFour hR (le_trans ht.1 ht.2) hW hsupp
  have hle : huygensWeight R x t * |W (x, t)| ≤ normFour R T W := by
    rw [normFour_def]; exact le_csSup hbdd ⟨x, t, ht, rfl⟩
  rw [huygensWeight_apply] at hle
  split_ifs at hle ⊢
  · simpa using hle
  · have hpos : 0 < t + |x| + R := by linarith [ht.1, abs_nonneg x]
    have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hpos)
    rwa [mul_comm ((t + |x| + R)⁻¹) (|W (x, t)|), mul_assoc,
      inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul

theorem normThree_le_normFour {R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) {W : ℝ × ℝ → ℝ}
    (hW : ContinuousOn W (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T W) :
    normThree R T W ≤ normFour R T W := by
  refine normThree_le_of_forall hT fun x t ht ↦ ?_
  have hbdd := bddAbove_normFour (by linarith : 0 < R) hT hW hsupp
  have h1 : (t + |x| + R)⁻¹ * |W (x, t)| ≤ huygensWeight R x t * |W (x, t)| :=
    mul_le_mul_of_nonneg_right (inv_le_huygensWeight hR) (abs_nonneg _)
  have h2 : huygensWeight R x t * |W (x, t)| ≤ normFour R T W := by
    rw [normFour_def]; exact le_csSup hbdd ⟨x, t, ht, rfl⟩
  exact le_trans h1 h2

theorem normFour_le_of_forall {R T C : ℝ} (hT : 0 ≤ T) {W : ℝ × ℝ → ℝ}
    (h : ∀ x t, t ∈ Icc (0 : ℝ) T → huygensWeight R x t * |W (x, t)| ≤ C) :
    normFour R T W ≤ C := by
  rw [normFour_def]
  refine csSup_le ⟨huygensWeight R 0 0 * |W (0, 0)|, 0, 0, ⟨le_rfl, hT⟩, rfl⟩ ?_
  rintro r ⟨x, t, ht, rfl⟩; exact h x t ht

theorem normFour_le_of_abs_le {R T C : ℝ} (hR : 0 < R) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {W : ℝ × ℝ → ℝ} (hsupp : InLightConeOn R T W)
    (h : ∀ x t, t ∈ Icc (0 : ℝ) T → |x| ≤ t + R →
      |W (x, t)| ≤ C * (if R ≤ t - |x| then 1 else t + |x| + R)) :
    normFour R T W ≤ C := by
  refine normFour_le_of_forall hT fun x t ht ↦ ?_
  by_cases hgt : t + R < |x|
  · rw [inLightConeOn_iff.mp hsupp x t ht hgt, abs_zero, mul_zero]; exact hC
  · push Not at hgt
    have hb := h x t ht hgt
    rw [huygensWeight_apply]
    split_ifs at hb ⊢
    · simpa using hb
    · have hpos : 0 < t + |x| + R := add_pos_of_nonneg_of_pos (add_nonneg ht.1 (abs_nonneg x)) hR
      have hmul := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (le_of_lt hpos))
      rwa [← mul_assoc, mul_comm _ C, mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), mul_one] at hmul

theorem bddAbove_normSupOn {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {U0 : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T)) (hsupp : InLightConeOn R T U0) :
    BddAbove {r : ℝ | ∃ x t, t ∈ Icc (0 : ℝ) T ∧ r = |U0 (x, t)|} := by
  obtain ⟨M, _, hbound⟩ := exists_bound_on_lightCone hR hT hU0 hsupp
  refine ⟨M, ?_⟩
  rintro r ⟨x, t, ht, rfl⟩; exact hbound x t ht

theorem normSupOn_nonneg (T : ℝ) (U0 : ℝ × ℝ → ℝ) : 0 ≤ normSupOn T U0 := by
  rw [normSupOn_def]
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, rfl⟩; exact abs_nonneg _

theorem abs_le_normSupOn {R T : ℝ} (hR : 0 < R) {U0 : ℝ × ℝ → ℝ}
    (hU0 : ContinuousOn U0 (univ ×ˢ Icc (0 : ℝ) T))
    (hsupp : InLightConeOn R T U0) {x t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    |U0 (x, t)| ≤ normSupOn T U0 := by
  have hbdd := bddAbove_normSupOn hR (le_trans ht.1 ht.2) hU0 hsupp
  rw [normSupOn_def]; exact le_csSup hbdd ⟨x, t, ht, rfl⟩

theorem normThree_congr_Icc {R T : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ}
    (heq : ∀ x t, t ∈ Icc (0 : ℝ) T → U₁ (x, t) = U₂ (x, t)) :
    normThree R T U₁ = normThree R T U₂ := by
  simp only [normThree_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [heq x t ht]⟩
  · exact ⟨x, t, ht, by rw [← heq x t ht]⟩

theorem normFour_congr_Icc {R T : ℝ} {W₁ W₂ : ℝ × ℝ → ℝ}
    (heq : ∀ x t, t ∈ Icc (0 : ℝ) T → W₁ (x, t) = W₂ (x, t)) :
    normFour R T W₁ = normFour R T W₂ := by
  simp only [normFour_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [heq x t ht]⟩
  · exact ⟨x, t, ht, by rw [← heq x t ht]⟩

theorem normSupOn_congr_Icc {T : ℝ} {U₁ U₂ : ℝ × ℝ → ℝ}
    (heq : ∀ x t, t ∈ Icc (0 : ℝ) T → U₁ (x, t) = U₂ (x, t)) :
    normSupOn T U₁ = normSupOn T U₂ := by
  simp only [normSupOn_apply]
  congr 1; ext r; constructor <;> rintro ⟨x, t, ht, rfl⟩
  · exact ⟨x, t, ht, by rw [heq x t ht]⟩
  · exact ⟨x, t, ht, by rw [← heq x t ht]⟩

/-! ### `clampTime` Transfers and Continuity Helpers -/

theorem normThree_clampTime {R T : ℝ} (v : ℝ × ℝ → ℝ) :
    normThree R T (fun r ↦ v (r.1, clampTime T r.2)) = normThree R T v :=
  normThree_congr_Icc fun x t ht ↦ by rw [clampTime_of_mem_Icc ht]

theorem normFour_clampTime {R T : ℝ} (v : ℝ × ℝ → ℝ) :
    normFour R T (fun r ↦ v (r.1, clampTime T r.2)) = normFour R T v :=
  normFour_congr_Icc fun x t ht ↦ by rw [clampTime_of_mem_Icc ht]

theorem normSupOn_clampTime {T : ℝ} (v : ℝ × ℝ → ℝ) :
    normSupOn T (fun r ↦ v (r.1, clampTime T r.2)) = normSupOn T v :=
  normSupOn_congr_Icc fun x t ht ↦ by rw [clampTime_of_mem_Icc ht]

theorem continuous_clampTime_comp {T : ℝ} (hT : 0 ≤ T) {v : ℝ × ℝ → ℝ}
    (hv : ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T)) :
    Continuous (fun r : ℝ × ℝ ↦ v (r.1, clampTime T r.2)) :=
  hv.comp_continuous (continuous_fst.prodMk ((continuous_clampTime T).comp continuous_snd))
    fun r ↦ ⟨trivial, clampTime_mem_Icc hT r.2⟩

theorem inLightConeOn_clampTime {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InLightConeOn R T v) :
    InLightConeOn R T (fun r ↦ v (r.1, clampTime T r.2)) := by
  rw [inLightConeOn_iff] at hv ⊢
  intro x t ht hgt
  rw [clampTime_of_mem_Icc ht]
  exact hv x t ht hgt

theorem inExteriorConeOn_clampTime {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv : InExteriorConeOn R T v) :
    InExteriorConeOn R T (fun r ↦ v (r.1, clampTime T r.2)) := by
  rw [inExteriorConeOn_iff] at hv ⊢
  intro x t ht hcond
  rw [clampTime_of_mem_Icc ht]
  exact hv x t ht hcond

theorem abs_inLightConeOn {R T : ℝ} {v : ℝ × ℝ → ℝ} (hv_supp : InLightConeOn R T v) :
    InLightConeOn R T (fun r ↦ |v r|) := by
  rw [inLightConeOn_iff] at hv_supp ⊢
  intro y s hs hgt
  simp [hv_supp y s hs hgt]

theorem continuous_duhamelOp_inner {v : ℝ × ℝ → ℝ} (hv : Continuous v) (x t : ℝ) :
    Continuous (fun s ↦ ∫ y in (x - t + s)..(x + t - s), v (y, s)) := by
  have hchange : ∀ s, (∫ y in (x - t + s)..(x + t - s), v (y, s)) =
      (2 * (t - s)) * ∫ τ in (0 : ℝ)..1, v (x - t + s + τ * (2 * (t - s)), s) := by
    intro s
    by_cases hdiff : 2 * (t - s) = 0
    · have hs : x - t + s = x + t - s := by linarith
      simp [hs, hdiff]
    · have h2 := intervalIntegral.integral_comp_mul_right (fun y ↦ v (x - t + s + y, s))
        (c := 2 * (t - s)) hdiff (a := (0 : ℝ)) (b := (1 : ℝ))
      simp only [zero_mul, one_mul, smul_eq_mul] at h2
      have h3 := intervalIntegral.integral_comp_add_left (fun y ↦ v (y, s)) (x - t + s)
        (a := (0 : ℝ)) (b := 2 * (t - s))
      have heq : x - t + s + 2 * (t - s) = x + t - s := by ring
      simp only [add_zero, heq] at h3
      rw [← h3, h2, ← mul_assoc, mul_inv_cancel₀ hdiff, one_mul]
  simp_rw [hchange]
  refine (continuous_const.mul (continuous_const.sub continuous_id)).mul ?_
  have hcomp : Continuous fun p : ℝ × ℝ ↦ v (x - t + p.1 + p.2 * (2 * (t - p.1)), p.1) := by
    refine hv.comp (Continuous.prodMk ?_ continuous_fst)
    fun_prop
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun s τ ↦ v (x - t + s + τ * (2 * (t - s)), s)) hcomp 0 1

/-! ### Exterior-Cone Indicator and Characteristic-Strip Integral Bounds -/

/-- Indicator function of the exterior lightcone strip `{|y| ≤ s + R ∧ s - |y| < R}`. -/
noncomputable def exteriorConeInd (R y s : ℝ) : ℝ :=
  if |y| ≤ s + R ∧ s - |y| < R then 1 else 0

theorem exteriorConeInd_nonneg (R y s : ℝ) : 0 ≤ exteriorConeInd R y s := by
  unfold exteriorConeInd; split_ifs <;> norm_num

theorem exteriorConeInd_le_one (R y s : ℝ) : exteriorConeInd R y s ≤ 1 := by
  unfold exteriorConeInd; split_ifs <;> norm_num

theorem exteriorConeInd_eq_one_of_mem {R y s : ℝ} (h1 : |y| ≤ s + R) (h2 : s - |y| < R) :
    exteriorConeInd R y s = 1 := by
  unfold exteriorConeInd; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨h1, h2⟩ h

theorem exteriorConeInd_char_symm (R x t s : ℝ) :
    exteriorConeInd R (x - t + s) s = exteriorConeInd R (t - s + (-x)) s := by
  unfold exteriorConeInd
  have habs : |x - t + s| = |t - s + (-x)| := by
    have : x - t + s = -(t - s + (-x)) := by ring
    rw [this, abs_neg]
  simp [habs]

private lemma measurable_exteriorConeInd_y (R s : ℝ) :
    Measurable (fun y ↦ exteriorConeInd R y s) := by
  have hset : MeasurableSet {y : ℝ | |y| ≤ s + R ∧ s - |y| < R} :=
    (isClosed_le continuous_abs continuous_const).measurableSet.inter
      (isOpen_lt (continuous_const.sub continuous_abs) continuous_const).measurableSet
  have heq : (fun y ↦ exteriorConeInd R y s) =
      Set.indicator {y : ℝ | |y| ≤ s + R ∧ s - |y| < R} (fun _ ↦ (1 : ℝ)) := by
    ext y; simp [exteriorConeInd, Set.indicator_apply]
  rw [heq]; exact measurable_const.indicator hset

theorem intervalIntegrable_exteriorConeInd_y (R s a b : ℝ) :
    IntervalIntegrable (fun y ↦ exteriorConeInd R y s) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ))
    intervalIntegrable_const (measurable_exteriorConeInd_y R s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (exteriorConeInd_nonneg R y s)]
  exact exteriorConeInd_le_one R y s

private lemma measurable_exteriorConeInd_char (R z t : ℝ) :
    Measurable (fun s ↦ exteriorConeInd R (t - s + z) s) := by
  have hcont : Continuous (fun s : ℝ ↦ |t - s + z|) :=
    continuous_abs.comp ((continuous_const.sub continuous_id).add continuous_const)
  have hset : MeasurableSet {s : ℝ | |t - s + z| ≤ s + R ∧ s - |t - s + z| < R} :=
    (isClosed_le hcont (continuous_id.add continuous_const)).measurableSet.inter
      (isOpen_lt (continuous_id.sub hcont) continuous_const).measurableSet
  have heq : (fun s ↦ exteriorConeInd R (t - s + z) s) =
      Set.indicator {s : ℝ | |t - s + z| ≤ s + R ∧ s - |t - s + z| < R} (fun _ ↦ (1 : ℝ)) := by
    ext s; simp [exteriorConeInd, Set.indicator_apply]
  rw [heq]; exact measurable_const.indicator hset

theorem intervalIntegrable_exteriorConeInd_char (R z t a b : ℝ) :
    IntervalIntegrable (fun s ↦ exteriorConeInd R (t - s + z) s) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ))
    intervalIntegrable_const (measurable_exteriorConeInd_char R z t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (exteriorConeInd_nonneg R _ s)]
  exact exteriorConeInd_le_one R _ s

private lemma integral_indicator_Icc_one {a b : ℝ} (hab : a ≤ b) :
    ∫ y, (Icc a b).indicator (fun _ ↦ (1 : ℝ)) y = b - a := by
  rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul, mul_one]

theorem integral_exteriorConeInd_y_le {R x t s : ℝ} (hR : 0 < R) (hst : s ≤ t) :
    ∫ y in (x - t + s)..(x + t - s), exteriorConeInd R y s ≤ 4 * R := by
  let S₁ := Icc (s - R) (s + R)
  let S₂ := Icc (-s - R) (-s + R)
  let g : ℝ → ℝ := fun y ↦ S₁.indicator (fun _ ↦ (1 : ℝ)) y + S₂.indicator (fun _ ↦ (1 : ℝ)) y
  have hg_int : Integrable g volume :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc).add
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
  have hpoint : ∀ y, exteriorConeInd R y s ≤ g y := by
    intro y; unfold exteriorConeInd; split_ifs with hcond
    · rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy] at hcond
        have hpos₂ : 0 ≤ S₂.indicator (fun _ ↦ (1 : ℝ)) y :=
          indicator_nonneg (fun _ _ ↦ zero_le_one) y
        have hmem₁ : y ∈ S₁ := ⟨by linarith [hcond.2], hcond.1⟩
        dsimp [g]; rw [indicator_of_mem hmem₁]; linarith
      · rw [abs_of_neg hy] at hcond
        have hpos₁ : 0 ≤ S₁.indicator (fun _ ↦ (1 : ℝ)) y :=
          indicator_nonneg (fun _ _ ↦ zero_le_one) y
        have hmem₂ : y ∈ S₂ := ⟨by linarith [hcond.1], by linarith [hcond.2]⟩
        dsimp [g]; rw [indicator_of_mem hmem₂]; linarith
    · exact add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
        (indicator_nonneg (fun _ _ ↦ zero_le_one) y)
  have hab : x - t + s ≤ x + t - s := by linarith
  have h1 : ∫ y in (x - t + s)..(x + t - s), exteriorConeInd R y s ≤
      ∫ y in (x - t + s)..(x + t - s), g y :=
    intervalIntegral.integral_mono_on hab (intervalIntegrable_exteriorConeInd_y R s _ _)
      hg_int.intervalIntegrable fun y _ ↦ hpoint y
  have h2 : ∫ y in (x - t + s)..(x + t - s), g y ≤ ∫ y, g y := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun y ↦
      le_trans (exteriorConeInd_nonneg R y s) (hpoint y))
  have h3 : ∫ y, g y = 4 * R := by
    dsimp [g]
    rw [integral_add
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc)
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc),
      integral_indicator_Icc_one (by linarith), integral_indicator_Icc_one (by linarith)]
    ring
  linarith

private lemma integral_exteriorConeInd_char_le_of_le {R z t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    (hz : R ≤ t + z) :
    ∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + z) s ≤ R := by
  let I := Icc ((t + z - R) / 2) ((t + z + R) / 2)
  let g : ℝ → ℝ := I.indicator (fun _ ↦ (1 : ℝ))
  have hg_int : Integrable g volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  have hpoint : ∀ s, exteriorConeInd R (t - s + z) s ≤ g s := by
    intro s; unfold exteriorConeInd; split_ifs with hcond
    · have hy_nonneg : 0 ≤ t - s + z := by
        by_contra hneg; push Not at hneg
        rw [abs_of_neg hneg] at hcond; linarith [hcond.2]
      rw [abs_of_nonneg hy_nonneg] at hcond
      have hmem : s ∈ I := ⟨by linarith [hcond.1], by linarith [hcond.2]⟩
      dsimp [g]; rw [indicator_of_mem hmem]
    · exact indicator_nonneg (fun _ _ ↦ zero_le_one) s
  have h1 : ∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + z) s ≤ ∫ s in (0 : ℝ)..t, g s :=
    intervalIntegral.integral_mono_on ht (intervalIntegrable_exteriorConeInd_char R z t 0 t)
      hg_int.intervalIntegrable fun s _ ↦ hpoint s
  have h2 : ∫ s in (0 : ℝ)..t, g s ≤ ∫ s, g s := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall fun s ↦
      le_trans (exteriorConeInd_nonneg R _ s) (hpoint s))
  have h3 : ∫ s, g s = R := by
    dsimp [g]; rw [integral_indicator_Icc_one (by linarith)]; ring
  linarith

private lemma integral_exteriorConeInd_char_le_t {R z t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + z) s ≤ t := by
  have h1 : ∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + z) s ≤ ∫ s in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ht (intervalIntegrable_exteriorConeInd_char R z t 0 t)
      intervalIntegrable_const fun s _ ↦ exteriorConeInd_le_one R _ s
  simpa using h1

theorem integral_exteriorConeInd_char_sum_le {R x t : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + x) s) +
      (∫ s in (0 : ℝ)..t, exteriorConeInd R (t - s + (-x)) s) ≤
        2 * R * (if R ≤ t - |x| then 1 else t + |x| + R) := by
  have hRpos : 0 < R := by linarith
  split_ifs with hD
  · have hplus : R ≤ t + x := by linarith [neg_abs_le x]
    have hminus : R ≤ t + (-x) := by linarith [le_abs_self x]
    have h1 := integral_exteriorConeInd_char_le_of_le (z := x) hRpos ht hplus
    have h2 := integral_exteriorConeInd_char_le_of_le (z := -x) hRpos ht hminus
    linarith
  · have h1 := integral_exteriorConeInd_char_le_t (R := R) (z := x) ht
    have h2 := integral_exteriorConeInd_char_le_t (R := R) (z := -x) ht
    have hmul : 1 * (t + |x| + R) ≤ R * (t + |x| + R) :=
      mul_le_mul_of_nonneg_right hR (by linarith [abs_nonneg x])
    linarith [abs_nonneg x]

/-- Monotonicity of interval integrals on `[0, t]` from pointwise inequalities on `(0, t)`. -/
theorem intervalIntegral_mono_Ioo {f g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) (hg : IntervalIntegrable g volume 0 t)
    (hfg : ∀ s ∈ Ioo (0 : ℝ) t, f s ≤ g s) :
    ∫ s in (0 : ℝ)..t, f s ≤ ∫ s in (0 : ℝ)..t, g s := by
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
  rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_mono_on
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf).mono_set Ioo_subset_Ioc_self)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg).mono_set Ioo_subset_Ioc_self)
    measurableSet_Ioo hfg

end

end Papers.arxiv_2205_07198
