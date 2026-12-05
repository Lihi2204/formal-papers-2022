module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. V. Dovbush, "Schottky's theorem in
   $\mathbb{C}^n$", arXiv:2212.14579 (v1), https://arxiv.org/abs/2212.14579v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnitBallSpace.RadialDerivative
public import Papers.arxiv_2212_14579.Defs
public import Papers.arxiv_2212_14579.NormalFamilies
public import Papers.arxiv_2212_14579.UnitDiscSchottky

/-!
# Radial Slicing on the Complex Unit Ball and Quantitative Schottky Bounds in $\mathbb{C}^n$

Formalization under standard Lean axioms of Remarks 0.5 and 0.8 of P. V. Dovbush,
*"Schottky's theorem in $\mathbb{C}^n$"* (`arXiv:2212.14579v1`), built on canonical
`Complex.unitBall`, `Complex.radialDeriv`, `Complex.unitDisc`, and the shared definitions in
`Papers.arxiv_2212_14579.Defs`:

* Holomorphicity and two-value omission of radial slice functions
  `sliceDisc f z w = f ((w / ‖z‖) • z)` on `Complex.unitBall n` (`sliceDisc_norm`,
  `differentiableOn_sliceDisc`, `mem_omittingTwoFamily_sliceDisc`).
* Radial Marty–Poincaré estimate on `Complex.unitBall n` (`marty_poincare_unitBall_radial`,
  Remark 0.5).
* Transfer of qualitative and quantitative unit-disc Schottky bounds to `Complex.unitBall n` with
  the same one-dimensional constant `martySchottkyConst` (`schottky_unitBall_of_unitDisc_bound`,
  `schottky_unitBall_uniform`, `schottky_unitBall_arctan`, `schottky_unitBall_tan`,
  `schottky_unitBall_arctan_norm`, `schottky_unitBall_tan_norm`, Remark 0.8), together with a
  joint non-vacuity witness on `Complex.unitBall 2` (`exists_schottky_unitBall_tan_witness_finTwo`).
-/

public section

open Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2212_14579

/-! ### Radial slice maps on `Complex.unitBall n` -/

section RadialSlicing

private noncomputable def sliceRay {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    EuclideanSpace ℂ (Fin n) :=
  (w / (‖z‖ : ℂ)) • z

private lemma norm_sliceRay_le {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    ‖sliceRay z w‖ ≤ ‖w‖ := by
  by_cases hz : z = 0
  · subst hz
    simp [sliceRay]
  · have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    dsimp [sliceRay]
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z),
      div_mul_cancel₀ ‖w‖ hnz]

private lemma mapsTo_sliceRay {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    Set.MapsTo (sliceRay z) Complex.unitDisc (Complex.unitBall n) := by
  intro w hw
  rw [Complex.mem_unitBall_iff]
  exact (norm_sliceRay_le z w).trans_lt (Complex.mem_unitDisc_iff.mp hw)

private lemma differentiable_sliceRay {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) :
    Differentiable ℂ (sliceRay z) := by
  have heq : sliceRay z = fun w : ℂ ↦ w • ((‖z‖ : ℂ)⁻¹ • z) := by
    ext w i
    simp [sliceRay, div_eq_mul_inv, mul_smul]
  rw [heq]
  exact differentiable_id.smul_const _

private lemma hasDerivAt_sliceRay {n : ℕ} (z : EuclideanSpace ℂ (Fin n)) (w : ℂ) :
    HasDerivAt (sliceRay z) ((‖z‖ : ℂ)⁻¹ • z) w := by
  have heq : sliceRay z = fun u : ℂ ↦ u • ((‖z‖ : ℂ)⁻¹ • z) := by
    ext u i
    simp [sliceRay, div_eq_mul_inv, mul_smul]
  rw [heq]
  simpa using (hasDerivAt_id w).smul_const ((‖z‖ : ℂ)⁻¹ • z)

private lemma sliceRay_norm_eq {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    sliceRay z (‖z‖ : ℂ) = z := by
  have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  dsimp [sliceRay]
  rw [div_self hnz, one_smul]

private lemma sliceDisc_eq_comp_sliceRay {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    sliceDisc f z = f ∘ sliceRay z := by
  ext w
  exact sliceDisc_def f z w

/-- For any nonzero vector `z ≠ 0`, evaluating `sliceDisc f z` at `w = (‖z‖ : ℂ)` recovers
`f z`. -/
theorem sliceDisc_norm {n : ℕ} (f : EuclideanSpace ℂ (Fin n) → ℂ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    sliceDisc f z (‖z‖ : ℂ) = f z := by
  rw [sliceDisc_def]
  exact congrArg f (sliceRay_norm_eq hz)

/-- If `f` is holomorphic on `Complex.unitBall n`, then `sliceDisc f z` is holomorphic on
`Complex.unitDisc` for every `z : EuclideanSpace ℂ (Fin n)`. -/
theorem differentiableOn_sliceDisc {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n)) (z : EuclideanSpace ℂ (Fin n)) :
    DifferentiableOn ℂ (sliceDisc f z) Complex.unitDisc := by
  rw [sliceDisc_eq_comp_sliceRay]
  exact hf.comp (differentiable_sliceRay z).differentiableOn (mapsTo_sliceRay z)

/-- Radial slicing sends `omittingTwoFamily (Complex.unitBall n)` into
`omittingTwoFamily Complex.unitDisc`. -/
theorem mem_omittingTwoFamily_sliceDisc {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : f ∈ omittingTwoFamily (Complex.unitBall n)) (z : EuclideanSpace ℂ (Fin n)) :
    sliceDisc f z ∈ omittingTwoFamily Complex.unitDisc := by
  obtain ⟨hf_diff, hf_omit⟩ := mem_omittingTwoFamily_iff.mp hf
  refine mem_omittingTwoFamily_iff.mpr ⟨differentiableOn_sliceDisc hf_diff z, fun w hw ↦ ?_⟩
  rw [sliceDisc_def]
  exact hf_omit (sliceRay z w) (mapsTo_sliceRay z hw)

end RadialSlicing

/-! ### Radial Marty–Poincaré estimate on `Complex.unitBall n` (Remark 0.5) -/

section RadialMartyPoincare

private lemma deriv_sliceDisc_norm {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) (hz0 : z ≠ 0) :
    deriv (sliceDisc f z) (‖z‖ : ℂ) = (‖z‖ : ℂ)⁻¹ * Complex.radialDeriv f z := by
  have hf_at : HasFDerivAt f (fderiv ℂ f z) z :=
    ((hf z hz).differentiableAt ((Complex.isOpen_unitBall n).mem_nhds hz)).hasFDerivAt
  have hray_at : HasDerivAt (sliceRay z) ((‖z‖ : ℂ)⁻¹ • z) (‖z‖ : ℂ) :=
    hasDerivAt_sliceRay z (‖z‖ : ℂ)
  have hf_at' : HasFDerivAt f (fderiv ℂ f z) (sliceRay z (‖z‖ : ℂ)) := by
    rwa [sliceRay_norm_eq hz0]
  have hcomp : HasDerivAt (f ∘ sliceRay z) (fderiv ℂ f z ((‖z‖ : ℂ)⁻¹ • z)) (‖z‖ : ℂ) :=
    hf_at'.comp_hasDerivAt (‖z‖ : ℂ) hray_at
  rw [sliceDisc_eq_comp_sliceRay, hcomp.deriv, map_smul, smul_eq_mul, Complex.radialDeriv_apply]

/-- **Radial Marty–Poincaré Inequality on `Complex.unitBall n`** (Remark 0.5): for every
holomorphic function `f` on `Complex.unitBall n` omitting `0` and `1` and every
`z ∈ Complex.unitBall n`,
`‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2) ≤ ‖z‖ * martySchottkyConst`. -/
theorem marty_poincare_unitBall_radial {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n))
    (homit : ∀ w ∈ Complex.unitBall n, f w ≠ 0 ∧ f w ≠ 1)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    ‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2) ≤
      ‖z‖ * martySchottkyConst := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · have hnz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hz_lt : ‖z‖ < 1 := Complex.mem_unitBall_iff.mp hz
    have hw_disc : (‖z‖ : ℂ) ∈ Complex.unitDisc := by
      rw [Complex.mem_unitDisc_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnz_pos]
      exact hz_lt
    obtain ⟨hg_diff, hg_omit⟩ := mem_omittingTwoFamily_iff.mp
      (mem_omittingTwoFamily_sliceDisc (mem_omittingTwoFamily_iff.mpr ⟨hf, homit⟩) z)
    have hmp := marty_poincare_unitDisc hg_diff hg_omit hw_disc
    rw [deriv_sliceDisc_norm hf hz hz0, sliceDisc_norm f hz0] at hmp
    have hnorm_w : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnz_pos]
    have hnorm_inv : ‖(‖z‖ : ℂ)⁻¹‖ = ‖z‖⁻¹ := by
      rw [norm_inv, hnorm_w]
    rw [norm_mul, hnorm_inv, hnorm_w] at hmp
    have hmul := mul_le_mul_of_nonneg_left hmp hnz_pos.le
    have hcancel :
        ‖z‖ * (‖z‖⁻¹ * ‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2)) =
          ‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2) := by
      have hne : ‖z‖ ≠ 0 := hnz_pos.ne'
      calc ‖z‖ * (‖z‖⁻¹ * ‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2))
          = (‖z‖ * ‖z‖⁻¹) * (‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2)) := by
            ring
        _ = ‖Complex.radialDeriv f z‖ * (1 - ‖z‖ ^ 2) / (1 + ‖f z‖ ^ 2) := by
            rw [mul_inv_cancel₀ hne, one_mul]
    rwa [hcancel] at hmul

end RadialMartyPoincare

/-! ### Transfer of Schottky bounds to `Complex.unitBall n` (Remark 0.8) -/

section UnitBallSchottky

/-- **Transfer of Unit-Disc Schottky Bounds to `Complex.unitBall n`** (Remark 0.8): for `0 ≤ r`,
any upper bound `C` valid on `{w ∈ ℂ : ‖w‖ ≤ r}` for all functions in
`omittingTwoFamily Complex.unitDisc` bounded by `M` at `0` transfers unchanged to
`{z ∈ EuclideanSpace ℂ (Fin n) : ‖z‖ ≤ r}` for all functions in
`omittingTwoFamily (Complex.unitBall n)` bounded by `M` at `0`, in every dimension `n : ℕ`. -/
theorem schottky_unitBall_of_unitDisc_bound {M r C : ℝ} (hr0 : 0 ≤ r)
    (hdisc : ∀ g ∈ omittingTwoFamily Complex.unitDisc,
      ‖g 0‖ < M → ∀ w : ℂ, ‖w‖ ≤ r → ‖g w‖ < C)
    (n : ℕ) {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : f ∈ omittingTwoFamily (Complex.unitBall n))
    (hf0 : ‖f 0‖ < M) {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ ≤ r) :
    ‖f z‖ < C := by
  have hslice_mem : sliceDisc f z ∈ omittingTwoFamily Complex.unitDisc :=
    mem_omittingTwoFamily_sliceDisc hf z
  have hslice0 : ‖sliceDisc f z 0‖ < M := by simpa using hf0
  by_cases hz0 : z = 0
  · subst hz0
    have hw : ‖(0 : ℂ)‖ ≤ r := by simpa using hr0
    simpa using hdisc (sliceDisc f 0) hslice_mem hslice0 0 hw
  · have hw : ‖(‖z‖ : ℂ)‖ ≤ r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      exact hz
    have hbound := hdisc (sliceDisc f z) hslice_mem hslice0 (‖z‖ : ℂ) hw
    rwa [sliceDisc_norm f hz0] at hbound

/-- **Dimension-Independent All-Radii Unit-Ball Schottky Theorem** (Remark 0.8): for every `M : ℝ`
and every `r ∈ (0, 1)`, there exists a single constant `C > 0` (independent of the complex
dimension `n`) such that every holomorphic function `f` on `Complex.unitBall n` omitting `0` and
`1` with `‖f 0‖ < M` satisfies `‖f z‖ < C` for all `z : EuclideanSpace ℂ (Fin n)` with
`‖z‖ ≤ r`. -/
theorem schottky_unitBall_uniform (M : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ∃ C > 0, ∀ (n : ℕ) (f : EuclideanSpace ℂ (Fin n) → ℂ),
      DifferentiableOn ℂ f (Complex.unitBall n) →
        (∀ w ∈ Complex.unitBall n, f w ≠ 0 ∧ f w ≠ 1) →
        ‖f 0‖ < M → ∀ z : EuclideanSpace ℂ (Fin n), ‖z‖ ≤ r → ‖f z‖ < C := by
  obtain ⟨hr0, hr1⟩ := hr
  let ε : ℝ := 1 - r
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hB1_bdd : Bornology.IsBounded (Complex.unitBall 1) := by
    rw [Complex.unitBall_def 1]
    exact Metric.isBounded_ball
  obtain ⟨C, hC_pos, hC⟩ := schottky_bounded_domain
    (Complex.isOpen_unitBall 1) (Complex.isConnected_unitBall 1) hB1_bdd
    (Complex.zero_mem_unitBall 1) M hε_pos
  have hdisc : ∀ g ∈ omittingTwoFamily Complex.unitDisc,
      ‖g 0‖ < M → ∀ w : ℂ, ‖w‖ ≤ r → ‖g w‖ < C := by
    intro g hg hg0 w hw
    obtain ⟨hg_diff, hg_omit⟩ := mem_omittingTwoFamily_iff.mp hg
    let proj0 : EuclideanSpace ℂ (Fin 1) →L[ℂ] ℂ := EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)
    have hmaps_proj : Set.MapsTo proj0 (Complex.unitBall 1) Complex.unitDisc := by
      intro y hy
      rw [Complex.mem_unitDisc_iff]
      exact (PiLp.norm_apply_le y 0).trans_lt (Complex.mem_unitBall_iff.mp hy)
    let F : EuclideanSpace ℂ (Fin 1) → ℂ := g ∘ proj0
    have hF_diff : DifferentiableOn ℂ F (Complex.unitBall 1) :=
      hg_diff.comp proj0.differentiable.differentiableOn hmaps_proj
    have hF_omit : ∀ y ∈ Complex.unitBall 1, F y ≠ 0 ∧ F y ≠ 1 :=
      fun y hy ↦ hg_omit (proj0 y) (hmaps_proj hy)
    have hF0 : ‖F 0‖ < M := by simpa [F, proj0] using hg0
    let y : EuclideanSpace ℂ (Fin 1) := EuclideanSpace.single 0 w
    have hy_norm : ‖y‖ = ‖w‖ := by simp [y]
    have hy_lt : ‖y‖ < 1 := hy_norm.symm ▸ hw.trans_lt hr1
    have hy_B1 : y ∈ Complex.unitBall 1 := Complex.mem_unitBall_iff.mpr hy_lt
    have hy_bd : ε ≤ Metric.boundaryDist (Complex.unitBall 1) y := by
      rw [Complex.unitBall_def 1, Metric.boundaryDist_unitBall hy_lt]
      dsimp [ε]
      linarith
    have hFy : F y = g w := by simp [F, proj0, y]
    rw [← hFy]
    exact hC F hF_diff hF_omit hF0 y hy_B1 hy_bd
  refine ⟨C, hC_pos, fun n f hf_diff hf_omit hf0 z hz_le ↦ ?_⟩
  exact schottky_unitBall_of_unitDisc_bound hr0.le hdisc n
    (mem_omittingTwoFamily_iff.mpr ⟨hf_diff, hf_omit⟩) hf0 hz_le

/-- **Unconditional Unit-Ball Schottky Arctangent Bound in $\mathbb{C}^n$** (Remark 0.8): for
every `n : ℕ`, every holomorphic function `f` on `Complex.unitBall n` omitting `0` and `1` with
`‖f 0‖ < M`, every `r ∈ (0, 1)`, and every `z : EuclideanSpace ℂ (Fin n)` with `‖z‖ ≤ r`,
`Real.arctan ‖f z‖ < Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2)` with the same
one-dimensional constant `martySchottkyConst`. -/
theorem schottky_unitBall_arctan {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n))
    (homit : ∀ w ∈ Complex.unitBall n, f w ≠ 0 ∧ f w ≠ 1) {M : ℝ} (hf0 : ‖f 0‖ < M)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ ≤ r) :
    Real.arctan ‖f z‖ < Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) := by
  obtain ⟨hg_diff, hg_omit⟩ := mem_omittingTwoFamily_iff.mp
    (mem_omittingTwoFamily_sliceDisc (mem_omittingTwoFamily_iff.mpr ⟨hf, homit⟩) z)
  have hg0 : ‖sliceDisc f z 0‖ < M := by simpa using hf0
  by_cases hz0 : z = 0
  · subst hz0
    have hw : ‖(0 : ℂ)‖ ≤ r := by simpa using hr.1.le
    simpa using schottky_unitDisc_arctan hg_diff hg_omit hg0 hr hw
  · have hw : ‖(‖z‖ : ℂ)‖ ≤ r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      exact hz
    have h := schottky_unitDisc_arctan hg_diff hg_omit hg0 hr hw
    rwa [sliceDisc_norm f hz0] at h

/-- **Quantitative Unit-Ball Schottky Tangent Bound in $\mathbb{C}^n$** (Remark 0.8): for every
`n : ℕ`, every holomorphic function `f` on `Complex.unitBall n` omitting `0` and `1` with
`‖f 0‖ < M`, every `r ∈ (0, 1)`, and every `z : EuclideanSpace ℂ (Fin n)` with `‖z‖ ≤ r`, under
`Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2`, one has
`‖f z‖ < Real.tan (Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2))`. -/
theorem schottky_unitBall_tan {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n))
    (homit : ∀ w ∈ Complex.unitBall n, f w ≠ 0 ∧ f w ≠ 1) {M : ℝ} (hf0 : ‖f 0‖ < M)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1) {z : EuclideanSpace ℂ (Fin n)} (hz : ‖z‖ ≤ r)
    (hangle : Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2) :
    ‖f z‖ < Real.tan (Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2)) := by
  have harc := schottky_unitBall_arctan hf homit hf0 hr hz
  have hmem₁ : Real.arctan ‖f z‖ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Real.arctan_mem_Ioo ‖f z‖
  have hmem₂ : Real.arctan M + 2 * r * martySchottkyConst / (1 - r ^ 2) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hmem₁.1.trans harc, hangle⟩
  have htan := Real.strictMonoOn_tan hmem₁ hmem₂ harc
  rwa [Real.tan_arctan] at htan

/-- **Pointwise Unit-Ball Schottky Arctangent Bound at `r = ‖z‖` in $\mathbb{C}^n$** (Remark 0.8):
for every `n : ℕ`, every holomorphic function `f` on `Complex.unitBall n` omitting `0` and `1` with
`‖f 0‖ < M`, and every `z ∈ Complex.unitBall n`, evaluating the radial slice at `λ = ‖z‖` yields
`Real.arctan ‖f z‖ < Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2)`. -/
theorem schottky_unitBall_arctan_norm {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n))
    (homit : ∀ w ∈ Complex.unitBall n, f w ≠ 0 ∧ f w ≠ 1) {M : ℝ} (hf0 : ‖f 0‖ < M)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    Real.arctan ‖f z‖ < Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2) := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa using Real.arctan_strictMono hf0
  · exact schottky_unitBall_arctan hf homit hf0
      ⟨norm_pos_iff.mpr hz0, Complex.mem_unitBall_iff.mp hz⟩ le_rfl

/-- **Pointwise Unit-Ball Schottky Tangent Bound at `r = ‖z‖` in $\mathbb{C}^n$** (Remark 0.8):
for every `n : ℕ`, every holomorphic function `f` on `Complex.unitBall n` omitting `0` and `1` with
`‖f 0‖ < M`, and every `z ∈ Complex.unitBall n` satisfying
`Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2) < Real.pi / 2`, evaluating the radial
slice at `λ = ‖z‖` yields
`‖f z‖ < Real.tan (Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2))`. -/
theorem schottky_unitBall_tan_norm {n : ℕ} {f : EuclideanSpace ℂ (Fin n) → ℂ}
    (hf : DifferentiableOn ℂ f (Complex.unitBall n))
    (homit : ∀ w ∈ Complex.unitBall n, f w ≠ 0 ∧ f w ≠ 1) {M : ℝ} (hf0 : ‖f 0‖ < M)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n)
    (hangle : Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2) < Real.pi / 2) :
    ‖f z‖ < Real.tan (Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2)) := by
  have harc := schottky_unitBall_arctan_norm hf homit hf0 hz
  have hmem₁ : Real.arctan ‖f z‖ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    Real.arctan_mem_Ioo ‖f z‖
  have hmem₂ : Real.arctan M + 2 * ‖z‖ * martySchottkyConst / (1 - ‖z‖ ^ 2) ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨hmem₁.1.trans harc, hangle⟩
  have htan := Real.strictMonoOn_tan hmem₁ hmem₂ harc
  rwa [Real.tan_arctan] at htan

end UnitBallSchottky

/-! ### Joint non-vacuity witness on `Complex.unitBall 2` -/

section UnitBallWitness

private lemma exp_one_lt_three_unitBall : Real.exp 1 < 3 := by
  have hlt : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have hpow : (5 / 6 : ℝ) ^ 6 < Real.exp (-1) := by
    calc (5 / 6 : ℝ) ^ 6 < Real.exp (-1 / 6) ^ 6 :=
          pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      _ = Real.exp (6 * (-1 / 6)) := (Real.exp_nat_mul (-1 / 6) 6).symm
      _ = Real.exp (-1) := by norm_num
  rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos 1)] at hpow
  exact hpow.trans (by norm_num)

/-- **Joint Non-Vacuity Witness for `schottky_unitBall_tan` on `Complex.unitBall 2`**: the
non-constant holomorphic map `f z = Complex.exp (1 + (z 0 + z 1) / 2)` on `Complex.unitBall 2`
omits `0` and `1` and satisfies `‖f 0‖ < 3`, and there exist `r ∈ (0, 1)` and a nonzero point
`z ∈ Complex.unitBall 2` with `‖z‖ < r` and `f z ≠ f 0` satisfying both the principal-branch
angle condition and the quantitative tangent bound `schottky_unitBall_tan`. -/
theorem exists_schottky_unitBall_tan_witness_finTwo :
    let f : EuclideanSpace ℂ (Fin 2) → ℂ :=
      fun z ↦ Complex.exp (1 + (z 0 + z 1) / 2)
    DifferentiableOn ℂ f (Complex.unitBall 2) ∧
      (∀ w ∈ Complex.unitBall 2, f w ≠ 0 ∧ f w ≠ 1) ∧
      ‖f 0‖ < 3 ∧
      ∃ r ∈ Set.Ioo 0 1, ∃ z ∈ Complex.unitBall 2,
        z ≠ 0 ∧ ‖z‖ < r ∧ f z ≠ f 0 ∧
        Real.arctan 3 + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2 ∧
        ‖f z‖ < Real.tan (Real.arctan 3 + 2 * r * martySchottkyConst / (1 - r ^ 2)) := by
  let f : EuclideanSpace ℂ (Fin 2) → ℂ :=
    fun z ↦ Complex.exp (1 + (z 0 + z 1) / 2)
  let Llin : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ :=
    (1 / 2 : ℂ) • (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2) +
      EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))
  have hlin : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ 1 + (z 0 + z 1) / 2) := by
    have heq : (fun z : EuclideanSpace ℂ (Fin 2) ↦ 1 + (z 0 + z 1) / 2) =
        fun z ↦ (1 : ℂ) + Llin z := by
      ext z
      simp [Llin]
      ring
    rw [heq]
    exact Llin.differentiable.const_add (1 : ℂ)
  have hf_diff : DifferentiableOn ℂ f (Complex.unitBall 2) :=
    (Complex.differentiable_exp.comp hlin).differentiableOn
  have hf_omit : ∀ w ∈ Complex.unitBall 2, f w ≠ 0 ∧ f w ≠ 1 := by
    intro w hw
    have hw_norm : ‖w‖ < 1 := Complex.mem_unitBall_iff.mp hw
    have hw0 : -1 < (w 0).re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm (w 0))).1, PiLp.norm_apply_le w 0]
    have hw1 : -1 < (w 1).re := by
      linarith [(abs_le.mp (Complex.abs_re_le_norm (w 1))).1, PiLp.norm_apply_le w 1]
    have hre_pos : 0 < (1 + (w 0 + w 1) / 2).re := by
      have hre_eq : (1 + (w 0 + w 1) / 2).re = 1 + ((w 0).re + (w 1).re) / 2 := by simp
      linarith
    have hgt1 : 1 < ‖f w‖ := by
      dsimp only [f]
      rw [Complex.norm_exp, Real.one_lt_exp_iff]
      exact hre_pos
    exact ⟨fun h0 ↦ by rw [h0, norm_zero] at hgt1; linarith,
      fun h1 ↦ by rw [h1, norm_one] at hgt1; linarith⟩
  have hf0 : ‖f 0‖ < 3 := by
    have hf0_eq : ‖f 0‖ = Real.exp 1 := by dsimp [f]; simp [Complex.norm_exp]
    rw [hf0_eq]
    exact exp_one_lt_three_unitBall
  obtain ⟨r_max, ⟨hrm0, hrm1⟩, hrm_angle⟩ :=
    exists_radius_arctan_lt_pi_div_two (by norm_num : (0 : ℝ) < 3)
  let r : ℝ := r_max / 2
  have hr_mem : r ∈ Set.Ioo 0 1 := ⟨half_pos hrm0, (half_lt_self hrm0).trans hrm1⟩
  have hangle : Real.arctan 3 + 2 * r * martySchottkyConst / (1 - r ^ 2) < Real.pi / 2 :=
    hrm_angle r ⟨half_pos hrm0, half_lt_self hrm0⟩
  let z : EuclideanSpace ℂ (Fin 2) := ((r / 2 : ℝ) : ℂ) • EuclideanSpace.single 0 1
  have hz_norm : ‖z‖ = r / 2 := by
    simp only [z, Complex.coe_smul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr_mem.1)]
    simp
  have hz_lt_r : ‖z‖ < r := by rw [hz_norm]; exact half_lt_self hr_mem.1
  have hz_ball : z ∈ Complex.unitBall 2 := Complex.mem_unitBall_iff.mpr (hz_lt_r.trans hr_mem.2)
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz_norm
    linarith [hr_mem.1]
  have hfz_ne : f z ≠ f 0 := by
    intro heq
    have hn_eq : ‖f z‖ = ‖f 0‖ := congrArg norm heq
    have hz0_val : z 0 = ((r / 2 : ℝ) : ℂ) := by simp [z]
    have hz1_val : z 1 = 0 := by simp [z]
    have hnorm_z : ‖f z‖ = Real.exp (1 + r / 4) := by
      dsimp [f]
      rw [hz0_val, hz1_val, Complex.norm_exp]
      have hre : (1 + (((r / 2 : ℝ) : ℂ) + 0) / 2).re = 1 + r / 4 := by
        simp
        ring
      rw [hre]
    have hnorm_0 : ‖f 0‖ = Real.exp 1 := by dsimp [f]; simp [Complex.norm_exp]
    rw [hnorm_z, hnorm_0] at hn_eq
    linarith [Real.exp_injective hn_eq, hr_mem.1]
  refine ⟨hf_diff, hf_omit, hf0, r, hr_mem, z, hz_ball, hz_ne, hz_lt_r, hfz_ne, hangle,
    schottky_unitBall_tan hf_diff hf_omit hf0 hr_mem hz_lt_r.le hangle⟩

end UnitBallWitness

end Papers.arxiv_2212_14579
