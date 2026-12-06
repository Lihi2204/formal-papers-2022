module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Alakhrass, "Numerical Radius of
   Products of Special Matrices", arXiv:2207.08721 (v1), https://arxiv.org/abs/2207.08721.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Analysis.Matrix.HadamardNumericalRadius
public import PaperLib.Analysis.Matrix.Sectorial

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Numerical Radius Bounds for Ordinary Products of Sectorial Matrices

Formalization of Section 1 preliminaries and Section 2 ordinary-product numerical-radius
inequalities from Mohammad Alakhrass, *Numerical Radius of Products of Special Matrices*
(`arXiv:2207.08721v1`, https://arxiv.org/abs/2207.08721).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2207_08721`:

- `spectrum_subset_numericalRange`: spectral inclusion `\sigma(X) \subseteq W(X)`.
- `sectorialIndex`, `sectorialIndex_def`, `sectorialIndex_nonneg`,
  `IsRotSectorial.isLeast_sectorialIndex`: the index of sectoriality as a minimum attained angle
  in `[0, \pi / 2)`.
- `isSectorialIn_diagonal_one_two_and_not_isAccretiveDissipative`:
  non-scalar invertible `2 \times 2` boundary counterexample separating
  `W(e^{-\pi i / 4} X) \subseteq S_{\pi / 4}` from accretive-dissipativity.
- `IsRotSectorial.numericalRadius_mul_le_sec_mul`,
  `IsRotSectorial.numericalRadius_mul_le_sec_sq_mul`, and
  `IsRotSectorial.numericalRadius_mul_le_sec_sq_and_le_four_of_le_pi_div_three`:
  two-factor secant product bounds and the `[0, \pi / 3]` refinement of `4 w(X) w(Y)`.
- `IsAccretiveDissipative.numericalRadius_mul_le_two_mul`,
  `PosDef.numericalRadius_mul_le_one_add_max_sq`, and
  `IsStrictlyDissipativeIm.numericalRadius_mul_le_one_add_max_sq`:
  two-factor accretive-dissipative, accretive, and dissipative product corollaries.
- `numericalRadius_ofFn_prod_le_prod_sec_mul`,
  `numericalRadius_ofFn_prod_le_two_rpow_of_isAccretiveDissipative`,
  `numericalRadius_ofFn_prod_le_one_add_sup'_sq_rpow_of_posDef_cartesianRe`, and
  `numericalRadius_ofFn_prod_le_one_add_sup'_sq_rpow_of_isStrictlyDissipativeIm`:
  `m`-fold product bounds for sectorial, accretive-dissipative, accretive, and dissipative
  families.
- `exists_noncommuting_isAccretiveDissipative_fin_two`: non-commuting `2 \times 2`
  accretive-dissipative witness with positive product numerical radius.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.08721v1`), lines 49–379:

- Section 1, Eq. `(1)` (line 54): `cartesianRe_add_I_smul_cartesianIm`.
- Section 1, line 58 (accretive predicate): `posDef_cartesianRe_iff_isStrictlyAccretive`.
- Section 1, line 61 (compactness and convexity of `W(X)`): `isCompact_numericalRange`,
  `convex_numericalRange`.
- Section 1, line 68 (`\sigma(X) \subset W(X)`): `spectrum_subset_numericalRange`.
- Section 1, line 77 (index of sectoriality): `sectorialIndex`, `sectorialIndex_def`,
  `sectorialIndex_nonneg`, `IsRotSectorial.isLeast_sectorialIndex`.
- Section 1, lines 83–84 (forward inclusion, open-cone iff, and boundary counterexample):
  `isAccretiveDissipative_iff_forall_mem_numericalRange_exp_neg_pi_div_four`,
  `IsAccretiveDissipative.isSectorialIn_exp_neg_pi_div_four`,
  `IsAccretiveDissipative.isRotSectorial_pi_div_four`,
  `isSectorialIn_diagonal_one_two_and_not_isAccretiveDissipative`,
  `not_forall_isAccretiveDissipative_iff_isSectorialIn_exp_neg_pi_div_four`.
- Section 1, Eqs. `(2)`–`(8)` and Examples 1.1–1.2 (lines 96–194):
  `half_mul_l2_opNorm_le_numericalRadius`, `numericalRadius_le_l2_opNorm`,
  `numericalRadius_eq_l2_opNorm_of_isStarNormal`,
  `numericalRadius_conjTranspose_mul_mul_unitary`, `example_mul_nonmultiplicative`,
  `numericalRadius_mul_le_four_mul`, `numericalRadius_hadamard_le_two_mul`,
  `example_hadamard_nonmultiplicative`, `Commute.numericalRadius_mul_le_two_mul`,
  `Commute.numericalRadius_mul_le_of_isStarNormal_left`,
  `Commute.numericalRadius_mul_le_of_isStarNormal_right`,
  `numericalRadius_hadamard_le_of_isStarNormal_left`,
  `numericalRadius_hadamard_le_of_isStarNormal_right`,
  `PosSemidef.numericalRadius_hadamard_le_sup'_re_diag_mul`.
- Section 2, Lemma 2.1 and Remark 2.1 (lines 205–250):
  `IsSectorialIn.l2_opNorm_le_sec_mul_cartesianRe`, `numericalRadius_cartesianRe_le`,
  `IsSectorialIn.numericalRadius_cartesianIm_le_tan_mul_cartesianRe`.
- Section 2, Theorem 2.1 (lines 255–260):
  `IsRotSectorial.numericalRadius_mul_le_sec_mul`.
- Section 2, Eq. `(9)` (lines 281–286):
  `IsRotSectorial.numericalRadius_mul_le_sec_sq_mul` and
  `IsRotSectorial.numericalRadius_mul_le_sec_sq_and_le_four_of_le_pi_div_three`.
- Section 2, Corollary 2.1 (lines 289–294):
  `IsAccretiveDissipative.numericalRadius_mul_le_two_mul`.
- Section 2, Remark 2.2 and Eq. `(10)` (lines 300–315):
  `PosDef.matSpectralRadius_cartesianRe_inv_mul_cartesianIm`,
  `PosDef.isSectorialIn_accretiveSectorialAngle`, `PosDef.isRotSectorial_accretiveSectorialAngle`,
  `IsStrictlyDissipativeIm.isSectorialIn_neg_I_smul`,
  `IsStrictlyDissipativeIm.isRotSectorial_dissipativeSectorialAngle`,
  `PosDef.accretiveSectorialAngle_eq_arctan_sandwich_norm`,
  `PosDef.isLeast_unrotated_sectorialAngle`, `PosDef.sectorialIndex_le_accretiveSectorialAngle`,
  `exists_posDef_cartesianRe_sectorialIndex_lt_accretiveSectorialAngle`.
- Section 2, Corollary 2.2 (lines 317–326):
  `PosDef.numericalRadius_mul_le_one_add_max_sq` and
  `IsStrictlyDissipativeIm.numericalRadius_mul_le_one_add_max_sq`.
- Section 2, Theorem 2.2 (lines 351–356):
  `numericalRadius_ofFn_prod_le_prod_sec_mul`.
- Section 2, Corollary 2.3 (lines 361–367):
  `numericalRadius_ofFn_prod_le_two_rpow_of_isAccretiveDissipative`.
- Section 2, Corollary 2.4 (lines 369–378):
  `numericalRadius_ofFn_prod_le_one_add_sup'_sq_rpow_of_posDef_cartesianRe` and
  `numericalRadius_ofFn_prod_le_one_add_sup'_sq_rpow_of_isStrictlyDissipativeIm`.

## Formalization notes

In `arXiv:2207.08721v1`:
- Section 1 (lines 83–84) states `X` is accretive-dissipative iff `W(e^{-\pi i/4} X) \subset
  S_{\pi/4}`, which fails in the converse direction on boundary rays (`diag(1, 2)`).
- Remark 2.2(1) (Eq. `(10)`, lines 302–308) calls the Arlinskii-Popov angle
  `accretiveSectorialAngle` the sectorial index, whereas it is the least unrotated sectorial angle
  and can strictly exceed `sectorialIndex X` (`diag(1+i, 2+2i)` has `0 < \pi / 4`).
- Corollary 2.2 (lines 317–326) and Corollary 2.4 (lines 369–378) write `a` using
  `\mathrm{Re}(X)^{-1}\mathrm{Im}(X)` for both accretive and dissipative matrices. For a strictly
  dissipative matrix `X` (`\mathrm{Im}(X) > 0`), `\mathrm{Re}(X)` need not be invertible, and
  rotating by `-i` yields the Arlinskii-Popov angle in terms of
  `\mathrm{Im}(X)^{-1}\mathrm{Re}(X)`. Both corollaries are formalized with separate accretive and
  dissipative statements, and the `m`-fold supremum in Corollary 2.4 includes the nonemptiness guard
  `[NeZero m]`.
-/

public section

noncomputable section

open Filter Set Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder MatrixOrder ENNReal Topology

namespace Papers.arxiv_2207_08721

/-! ### Section 1: Spectral Inclusion, Sectorial Index, and Boundary Witness -/

section SectionOne

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral inclusion in the numerical range: every element of `spectrum ℂ X` lies in
`X.numericalRange`. -/
theorem spectrum_subset_numericalRange (X : Matrix n n ℂ) :
    spectrum ℂ X ⊆ X.numericalRange := by
  intro μ hμ
  rcases isEmpty_or_nonempty n with h_empty | _
  · exfalso
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det] at hμ
    have hdet : (μ • (1 : Matrix n n ℂ) - X).det = 1 := by simp [det_isEmpty]
    exact hμ (hdet ▸ isUnit_one)
  · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] at hμ
    obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
    have hXv : X *ᵥ v = μ • v := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, one_mulVec] at hmv
      exact (sub_eq_zero.mp hmv).symm
    exact mem_numericalRange_of_mulVec_eq_smul hXv hv

/-- The index of sectoriality `sInf {α ∈ Set.Ico 0 (Real.pi / 2) | X.IsRotSectorial α}` of a
complex square matrix `X`. -/
@[nolint defsWithUnderscore]
def sectorialIndex (X : Matrix n n ℂ) : ℝ :=
  sInf {α ∈ Set.Ico (0 : ℝ) (Real.pi / 2) | X.IsRotSectorial α}

/-- Definitional expansion of `sectorialIndex`. -/
theorem sectorialIndex_def (X : Matrix n n ℂ) :
    sectorialIndex X = sInf {α ∈ Set.Ico (0 : ℝ) (Real.pi / 2) | X.IsRotSectorial α} := by rfl

/-- The sectorial index `sectorialIndex X` is always nonnegative. -/
theorem sectorialIndex_nonneg (X : Matrix n n ℂ) : 0 ≤ sectorialIndex X := by
  rw [sectorialIndex_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1.1

private lemma cos_mul_norm_le_re_of_mem_rightClosedSector {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ : β < Real.pi / 2) {ζ : ℂ} (hζ : ζ ∈ Complex.rightClosedSector β) :
    Real.cos β * ‖ζ‖ ≤ ζ.re := by
  rw [Complex.mem_rightClosedSector_iff] at hζ
  have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hβ⟩
  have hsq : (Real.cos β * ‖ζ‖) ^ 2 ≤ ζ.re ^ 2 := by
    have hnorm : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him : ζ.im ^ 2 ≤ (Real.tan β * ζ.re) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hζ.2 2
    have htrig : Real.cos β ^ 2 * (1 + Real.tan β ^ 2) = 1 := by
      rw [Real.tan_eq_sin_div_cos, div_pow]
      have hsc := Real.sin_sq_add_cos_sq β
      field_simp [hcos.ne']; linarith
    calc (Real.cos β * ‖ζ‖) ^ 2
        = Real.cos β ^ 2 * (ζ.re ^ 2 + ζ.im ^ 2) := by rw [mul_pow, hnorm]
      _ ≤ Real.cos β ^ 2 * (ζ.re ^ 2 + (Real.tan β * ζ.re) ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add_right him _) (sq_nonneg _)
      _ = Real.cos β ^ 2 * (1 + Real.tan β ^ 2) * ζ.re ^ 2 := by ring
      _ = ζ.re ^ 2 := by rw [htrig, one_mul]
  nlinarith [mul_nonneg hcos.le (norm_nonneg ζ), hζ.1]

/-- Attainment of the sectorial index: if `0 ≤ α₀ < Real.pi / 2` and `X` is rotationally sectorial
of half-angle `α₀`, then `sectorialIndex X ∈ Set.Ico 0 (Real.pi / 2)` and `sectorialIndex X` is
the least element of `{α ∈ Set.Ico 0 (Real.pi / 2) | X.IsRotSectorial α}`. -/
theorem IsRotSectorial.isLeast_sectorialIndex {α₀ : ℝ} (hα₀₀ : 0 ≤ α₀)
    (hα₀ : α₀ < Real.pi / 2) {X : Matrix n n ℂ} (hX : X.IsRotSectorial α₀) :
    sectorialIndex X ∈ Set.Ico (0 : ℝ) (Real.pi / 2) ∧
      IsLeast {α ∈ Set.Ico (0 : ℝ) (Real.pi / 2) | X.IsRotSectorial α} (sectorialIndex X) := by
  let S : Set ℝ := {α ∈ Set.Ico (0 : ℝ) (Real.pi / 2) | X.IsRotSectorial α}
  have hα₀_mem : α₀ ∈ S := ⟨⟨hα₀₀, hα₀⟩, hX⟩
  have hS_ne : S.Nonempty := ⟨α₀, hα₀_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  have hglb : IsGLB S (sectorialIndex X) := by
    rw [sectorialIndex_def]; exact isGLB_csInf hS_ne hS_bdd
  have hle_α₀ : sectorialIndex X ≤ α₀ := hglb.1 hα₀_mem
  have hidx_mem_Ico : sectorialIndex X ∈ Set.Ico (0 : ℝ) (Real.pi / 2) :=
    ⟨sectorialIndex_nonneg X, hle_α₀.trans_lt hα₀⟩
  refine ⟨hidx_mem_Ico, hglb.isLeast ?_⟩
  refine ⟨hidx_mem_Ico, ?_⟩
  obtain ⟨β₀, _, _, hβ₀_lim, hβ₀_mem⟩ := hglb.exists_seq_antitone_tendsto hS_ne
  let β : ℕ → ℝ := fun k ↦ min (β₀ k) α₀
  have hβ_mem : ∀ k, β k ∈ S := fun k ↦ by
    dsimp only [β]
    rcases le_total (β₀ k) α₀ with hle | hle
    · simpa [min_eq_left hle] using hβ₀_mem k
    · simpa [min_eq_right hle] using hα₀_mem
  have hβ_le : ∀ k, β k ≤ α₀ := fun k ↦ min_le_right _ _
  have hβ_lim : Tendsto β atTop (𝓝 (sectorialIndex X)) := by
    have hmin : min (sectorialIndex X) α₀ = sectorialIndex X := min_eq_left hle_α₀
    exact hmin ▸ hβ₀_lim.min tendsto_const_nhds
  choose z hz_norm hz_sec using fun k ↦ isRotSectorial_iff.mp (hβ_mem k).2
  have hz_sphere : ∀ k, z k ∈ Metric.sphere (0 : ℂ) 1 := fun k ↦ by
    simpa [Metric.mem_sphere, dist_zero_right] using hz_norm k
  obtain ⟨zStar, hzStar_sphere, φ, _, hφ_lim⟩ :=
    (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hz_sphere
  have hzStar_norm : ‖zStar‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hzStar_sphere
  refine isRotSectorial_iff.mpr ⟨zStar, hzStar_norm, ?_⟩
  rw [isSectorialIn_iff]
  intro u hu
  rw [numericalRange_smul] at hu
  obtain ⟨w, hw, rfl⟩ := hu
  have hzw_sec : ∀ k, z (φ k) * w ∈ Complex.rightClosedSector (β (φ k)) := fun k ↦
    (isSectorialIn_iff.mp (hz_sec (φ k))) (by rw [numericalRange_smul]; exact ⟨w, hw, rfl⟩)
  have hw_pos : 0 < ‖w‖ := by
    have h0 := (Complex.mem_rightClosedSector_iff.mp (hzw_sec 0)).1
    refine norm_pos_iff.mpr fun hw0 ↦ ?_
    simp [hw0] at h0
  have hcos_α₀ : 0 < Real.cos α₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₀⟩
  have hre_lb : ∀ k, Real.cos α₀ * ‖w‖ ≤ (z (φ k) * w).re := fun k ↦ by
    have hβk := hβ_mem (φ k)
    have hcos_le : Real.cos α₀ ≤ Real.cos (β (φ k)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hβk.1.1 (by linarith [hα₀, Real.pi_pos]) (hβ_le (φ k))
    have hbound := cos_mul_norm_le_re_of_mem_rightClosedSector hβk.1.1 hβk.1.2 (hzw_sec k)
    have hnorm_eq : ‖z (φ k) * w‖ = ‖w‖ := by rw [norm_mul, hz_norm (φ k), one_mul]
    rw [hnorm_eq] at hbound
    exact (mul_le_mul_of_nonneg_right hcos_le (norm_nonneg w)).trans hbound
  have hre_lim : Tendsto (fun k ↦ (z (φ k) * w).re) atTop (𝓝 (zStar * w).re) :=
    (Complex.continuous_re.comp (continuous_id.mul continuous_const)).continuousAt.tendsto.comp
      hφ_lim
  have him_lim : Tendsto (fun k ↦ |(z (φ k) * w).im|) atTop (𝓝 |(zStar * w).im|) :=
    (continuous_abs.comp
      (Complex.continuous_im.comp (continuous_id.mul continuous_const))).continuousAt.tendsto.comp
      hφ_lim
  have hcos_idx : Real.cos (sectorialIndex X) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hidx_mem_Ico.1, Real.pi_pos], hidx_mem_Ico.2⟩).ne'
  have htan_lim : Tendsto (fun k ↦ Real.tan (β (φ k)) * (z (φ k) * w).re) atTop
      (𝓝 (Real.tan (sectorialIndex X) * (zStar * w).re)) := by
    have htan_β : Tendsto (fun k ↦ Real.tan (β (φ k))) atTop (𝓝 (Real.tan (sectorialIndex X))) :=
      (Real.continuousAt_tan.mpr hcos_idx).tendsto.comp (hβ_lim.comp (StrictMono.tendsto_atTop ‹_›))
    exact htan_β.mul hre_lim
  rw [Complex.mem_rightClosedSector_iff]
  refine ⟨lt_of_lt_of_le (mul_pos hcos_α₀ hw_pos) (ge_of_tendsto' hre_lim hre_lb), ?_⟩
  exact le_of_tendsto_of_tendsto him_lim htan_lim
    (.of_forall fun k ↦ (Complex.mem_rightClosedSector_iff.mp (hzw_sec k)).2)

end SectionOne

section Counterexample

private lemma exp_neg_pi_div_four_value :
    Complex.exp (-Real.pi * Complex.I / 4) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [show -Real.pi * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, show -Real.pi / 4 = -(Real.pi / 4) by ring, Real.cos_neg,
    Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast; ring

/-- Non-scalar invertible `2 × 2` boundary counterexample for the converse of accretive-dissipative
characterization: `Matrix.diagonal ![1, 2]` is non-scalar and invertible, its rotation by
`Complex.exp (-Real.pi * Complex.I / 4)` is sectorial of half-angle `Real.pi / 4`, yet it is not
accretive-dissipative because its Hermitian imaginary part vanishes. -/
theorem isSectorialIn_diagonal_one_two_and_not_isAccretiveDissipative :
    (∀ c : ℂ, (Matrix.diagonal (![1, 2] : Fin 2 → ℂ)) ≠ c • 1) ∧
      IsUnit (Matrix.diagonal (![1, 2] : Fin 2 → ℂ)) ∧
      (Complex.exp (-Real.pi * Complex.I / 4) •
        (Matrix.diagonal (![1, 2] : Fin 2 → ℂ))).IsSectorialIn (Real.pi / 4) ∧
      ¬ (Matrix.diagonal (![1, 2] : Fin 2 → ℂ)).IsAccretiveDissipative := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  refine ⟨fun c hc ↦ ?_, ?_, ?_, fun hAD ↦ ?_⟩
  · have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp only [diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
    have h12 : (1 : ℂ) = 2 := h00.trans h11.symm
    norm_num at h12
  · rw [isUnit_diagonal]
    refine Pi.isUnit_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp
  · rw [isSectorialIn_iff]
    intro z hz
    rw [numericalRange_smul] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
    have hquad : ⟪x, X.toEuclideanLin x⟫_ℂ = ((‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [X, PiLp.inner_apply, toLpLin_apply, mulVec_diagonal, RCLike.inner_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      have h0 : x.ofLp 0 * (starRingEnd ℂ) (x.ofLp 0) = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h1 : 2 * x.ofLp 1 * (starRingEnd ℂ) (x.ofLp 1) = ((2 * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]; norm_num
      rw [h0, h1, ← Complex.ofReal_add]
    have hpos_val : 0 < ‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 := by
      have hnorm : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
        have hsq := EuclideanSpace.norm_sq_eq x
        rw [hx, one_pow, Fin.sum_univ_two] at hsq
        exact hsq.symm
      nlinarith [sq_nonneg ‖x 1‖]
    have hs : 0 < Real.sqrt 2 / 2 := by positivity
    rw [hquad, exp_neg_pi_div_four_value, Complex.mem_rightClosedSector_iff,
      Real.tan_pi_div_four, one_mul]
    simp only [sub_mul, mul_assoc, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, mul_zero, sub_zero,
      zero_mul, add_zero, zero_sub, one_mul]
    rw [abs_neg, zero_add, abs_of_pos (mul_pos hs hpos_val)]
    exact ⟨mul_pos hs hpos_val, le_rfl⟩
  · have hIm0 : X.cartesianIm = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X]
    rw [isAccretiveDissipative_iff] at hAD
    have hK : (0 : Matrix (Fin 2) (Fin 2) ℂ).PosDef := hIm0 ▸ hAD.2
    have hdiag := hK.diag_pos (i := (0 : Fin 2))
    simp at hdiag

/-- Refutation of the universal biconditional claiming `X.IsAccretiveDissipative ↔
(Complex.exp (-Real.pi * Complex.I / 4) • X).IsSectorialIn (Real.pi / 4)`. -/
theorem not_forall_isAccretiveDissipative_iff_isSectorialIn_exp_neg_pi_div_four :
    ¬ ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsAccretiveDissipative ↔
        (Complex.exp (-Real.pi * Complex.I / 4) • X).IsSectorialIn (Real.pi / 4) := by
  intro h
  have ⟨_, _, hsec, hnot⟩ := isSectorialIn_diagonal_one_two_and_not_isAccretiveDissipative
  exact hnot ((h (Matrix.diagonal ![1, 2])).mpr hsec)

end Counterexample

/-! ### Section 2: Ordinary-Product Numerical Radius Bounds -/

section OrdinaryProducts

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_le_sec_mul_numericalRadius {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {X : Matrix n n ℂ} (hX : X.IsRotSectorial α) :
    ‖X‖ ≤ (Real.cos α)⁻¹ * X.numericalRadius := by
  obtain ⟨z, hz, hXz⟩ := isRotSectorial_iff.mp hX
  have hcos_nn : 0 ≤ (Real.cos α)⁻¹ :=
    (inv_pos.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩)).le
  calc ‖X‖
      = ‖z • X‖ := by rw [norm_smul, hz, one_mul]
    _ ≤ (Real.cos α)⁻¹ * ‖(z • X).cartesianRe‖ :=
        hXz.l2_opNorm_le_sec_mul_cartesianRe hα₀ hα
    _ = (Real.cos α)⁻¹ * (z • X).cartesianRe.numericalRadius := by
        rw [(z • X).isHermitian_cartesianRe.numericalRadius_eq_l2_opNorm]
    _ ≤ (Real.cos α)⁻¹ * (z • X).numericalRadius :=
        mul_le_mul_of_nonneg_left (z • X).numericalRadius_cartesianRe_le hcos_nn
    _ = (Real.cos α)⁻¹ * X.numericalRadius := by rw [numericalRadius_smul, hz, one_mul]

/-- Two-factor secant product bound for rotationally sectorial matrices: if `0 ≤ α₁, α₂ < π / 2`,
`X` is rotationally sectorial of half-angle `α₁`, and `Y` is rotationally sectorial of half-angle
`α₂`, then `(X * Y).numericalRadius ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * X.numericalRadius *
Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_mul_le_sec_mul {α₁ α₂ : ℝ} (hα₁₀ : 0 ≤ α₁)
    (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X * Y).numericalRadius ≤
      (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * X.numericalRadius * Y.numericalRadius := by
  have hXnorm := l2_opNorm_le_sec_mul_numericalRadius hα₁₀ hα₁ hX
  have hYnorm := l2_opNorm_le_sec_mul_numericalRadius hα₂₀ hα₂ hY
  calc (X * Y).numericalRadius
      ≤ ‖X * Y‖ := (X * Y).numericalRadius_le_l2_opNorm
    _ ≤ ‖X‖ * ‖Y‖ := norm_mul_le X Y
    _ ≤ ((Real.cos α₁)⁻¹ * X.numericalRadius) * ((Real.cos α₂)⁻¹ * Y.numericalRadius) :=
        mul_le_mul hXnorm hYnorm (norm_nonneg Y)
          (mul_nonneg (inv_nonneg.mpr (Real.cos_pos_of_mem_Ioo
            ⟨by linarith [Real.pi_pos], hα₁⟩).le) X.numericalRadius_nonneg)
    _ = (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ * X.numericalRadius * Y.numericalRadius := by ring

/-- Equal-angle secant-squared product bound for rotationally sectorial matrices: if
`0 ≤ α < Real.pi / 2` and both `X` and `Y` are rotationally sectorial of half-angle `α`, then
`(X * Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_mul_le_sec_sq_mul {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α)
    (hY : Y.IsRotSectorial α) :
    (X * Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius := by
  simpa only [← sq] using IsRotSectorial.numericalRadius_mul_le_sec_mul hα₀ hα hα₀ hα hX hY

/-- Refinement of `4 * X.numericalRadius * Y.numericalRadius` on `[0, Real.pi / 3]`: if
`0 ≤ α ≤ Real.pi / 3` and both `X` and `Y` are rotationally sectorial of half-angle `α`, then
`(X * Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius` with
`(Real.cos α)⁻¹ ^ 2 ≤ 4`. -/
theorem IsRotSectorial.numericalRadius_mul_le_sec_sq_and_le_four_of_le_pi_div_three {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α ≤ Real.pi / 3) {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α)
    (hY : Y.IsRotSectorial α) :
    (X * Y).numericalRadius ≤ (Real.cos α)⁻¹ ^ 2 * X.numericalRadius * Y.numericalRadius ∧
      (Real.cos α)⁻¹ ^ 2 ≤ 4 := by
  have hα_lt : α < Real.pi / 2 := lt_of_le_of_lt hα (by linarith [Real.pi_pos])
  refine ⟨IsRotSectorial.numericalRadius_mul_le_sec_sq_mul hα₀ hα_lt hX hY, ?_⟩
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hα₀ (by linarith [Real.pi_pos]) hα
  have hinv_le : (Real.cos α)⁻¹ ≤ 2 := by
    have h1 : (Real.cos α)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hcos_ge
    simpa using h1
  nlinarith [inv_nonneg.mpr hcos_pos.le]

/-- Product numerical-radius bound for accretive-dissipative matrices: if `X` and `Y` are
accretive-dissipative, then `(X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius`.
-/
theorem IsAccretiveDissipative.numericalRadius_mul_le_two_mul {X Y : Matrix n n ℂ}
    (hX : X.IsAccretiveDissipative) (hY : Y.IsAccretiveDissipative) :
    (X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius := by
  have hbound := IsRotSectorial.numericalRadius_mul_le_sec_sq_mul
    (by positivity) (by linarith [Real.pi_pos])
    hX.isRotSectorial_pi_div_four hY.isRotSectorial_pi_div_four
  have hsec : (Real.cos (Real.pi / 4))⁻¹ ^ 2 = 2 := by
    rw [Real.cos_pi_div_four, inv_div, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rwa [hsec] at hbound

private lemma sqrt_one_add_sq_mul_le_one_add_max_sq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Real.sqrt (1 + r₁ ^ 2) * Real.sqrt (1 + r₂ ^ 2) ≤ 1 + (max r₁ r₂) ^ 2 := by
  have h1 : Real.sqrt (1 + r₁ ^ 2) ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact le_max_left r₁ r₂)
  have h2 : Real.sqrt (1 + r₂ ^ 2) ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact le_max_right r₁ r₂)
  calc Real.sqrt (1 + r₁ ^ 2) * Real.sqrt (1 + r₂ ^ 2)
      ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) * Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 + (max r₁ r₂) ^ 2 := Real.mul_self_sqrt (by positivity)

/-- Two-factor accretive product bound: if `X.cartesianRe` and `Y.cartesianRe` are positive
definite, then `(X * Y).numericalRadius` is bounded by
`(1 + (max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius (Y.cartesianRe⁻¹ *
Y.cartesianIm).matSpectralRadius) ^ 2) * X.numericalRadius * Y.numericalRadius`. -/
theorem PosDef.numericalRadius_mul_le_one_add_max_sq {X Y : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) (hY : Y.cartesianRe.PosDef) :
    (X * Y).numericalRadius ≤
      (1 + (max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
        (Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius) ^ 2) *
        X.numericalRadius * Y.numericalRadius := by
  have hbound := IsRotSectorial.numericalRadius_mul_le_sec_mul
    X.accretiveSectorialAngle_mem_Ico.1 X.accretiveSectorialAngle_mem_Ico.2
    Y.accretiveSectorialAngle_mem_Ico.1 Y.accretiveSectorialAngle_mem_Ico.2
    hX.isRotSectorial_accretiveSectorialAngle hY.isRotSectorial_accretiveSectorialAngle
  rw [cos_inv_accretiveSectorialAngle, cos_inv_accretiveSectorialAngle] at hbound
  have hcoef := sqrt_one_add_sq_mul_le_one_add_max_sq
    (matSpectralRadius_nonneg (X.cartesianRe⁻¹ * X.cartesianIm))
    (matSpectralRadius_nonneg (Y.cartesianRe⁻¹ * Y.cartesianIm))
  have hprod_nn : 0 ≤ X.numericalRadius * Y.numericalRadius :=
    mul_nonneg X.numericalRadius_nonneg Y.numericalRadius_nonneg
  calc (X * Y).numericalRadius
      ≤ Real.sqrt (1 + (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius ^ 2) *
          Real.sqrt (1 + (Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius ^ 2) *
          (X.numericalRadius * Y.numericalRadius) := by linarith
    _ ≤ (1 + (max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
          (Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius) ^ 2) *
          (X.numericalRadius * Y.numericalRadius) := mul_le_mul_of_nonneg_right hcoef hprod_nn
    _ = (1 + (max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
          (Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius) ^ 2) *
          X.numericalRadius * Y.numericalRadius := by ring

/-- Two-factor dissipative product bound: if `X.IsStrictlyDissipativeIm` and
`Y.IsStrictlyDissipativeIm`, then `(X * Y).numericalRadius` is bounded by
`(1 + (max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius (Y.cartesianIm⁻¹ *
Y.cartesianRe).matSpectralRadius) ^ 2) * X.numericalRadius * Y.numericalRadius`. -/
theorem IsStrictlyDissipativeIm.numericalRadius_mul_le_one_add_max_sq {X Y : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) (hY : Y.IsStrictlyDissipativeIm) :
    (X * Y).numericalRadius ≤
      (1 + (max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
        (Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius) ^ 2) *
        X.numericalRadius * Y.numericalRadius := by
  have hbound := IsRotSectorial.numericalRadius_mul_le_sec_mul
    X.dissipativeSectorialAngle_mem_Ico.1 X.dissipativeSectorialAngle_mem_Ico.2
    Y.dissipativeSectorialAngle_mem_Ico.1 Y.dissipativeSectorialAngle_mem_Ico.2
    hX.isRotSectorial_dissipativeSectorialAngle hY.isRotSectorial_dissipativeSectorialAngle
  rw [cos_inv_dissipativeSectorialAngle, cos_inv_dissipativeSectorialAngle] at hbound
  have hcoef := sqrt_one_add_sq_mul_le_one_add_max_sq
    (matSpectralRadius_nonneg (X.cartesianIm⁻¹ * X.cartesianRe))
    (matSpectralRadius_nonneg (Y.cartesianIm⁻¹ * Y.cartesianRe))
  have hprod_nn : 0 ≤ X.numericalRadius * Y.numericalRadius :=
    mul_nonneg X.numericalRadius_nonneg Y.numericalRadius_nonneg
  calc (X * Y).numericalRadius
      ≤ Real.sqrt (1 + (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius ^ 2) *
          Real.sqrt (1 + (Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius ^ 2) *
          (X.numericalRadius * Y.numericalRadius) := by linarith
    _ ≤ (1 + (max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
          (Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius) ^ 2) *
          (X.numericalRadius * Y.numericalRadius) := mul_le_mul_of_nonneg_right hcoef hprod_nn
    _ = (1 + (max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
          (Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius) ^ 2) *
          X.numericalRadius * Y.numericalRadius := by ring

private lemma l2_opNorm_ofFn_prod_le_prod_sec_mul {m : ℕ} {α : Fin m → ℝ}
    (hα₀ : ∀ j, 0 ≤ α j) (hα : ∀ j, α j < Real.pi / 2) {X : Fin m → Matrix n n ℂ}
    (hX : ∀ j, (X j).IsRotSectorial (α j)) :
    ‖(List.ofFn X).prod‖ ≤ ∏ j : Fin m, (Real.cos (α j))⁻¹ * (X j).numericalRadius := by
  induction m with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    exact l2_opNorm_one_le
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    have h0 := l2_opNorm_le_sec_mul_numericalRadius (hα₀ 0) (hα 0) (hX 0)
    have htail := ih (fun j ↦ hα₀ j.succ) (fun j ↦ hα j.succ) (fun j ↦ hX j.succ)
    have hcos₀ : 0 ≤ (Real.cos (α 0))⁻¹ :=
      inv_nonneg.mpr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hα₀ 0], hα 0⟩).le
    exact (norm_mul_le _ _).trans (mul_le_mul h0 htail (norm_nonneg _)
      (mul_nonneg hcos₀ (X 0).numericalRadius_nonneg))

/-- Multi-factor secant product bound for rotationally sectorial matrices: for any finite family
`X : Fin m → Matrix n n ℂ` with `0 ≤ α j < Real.pi / 2` and `(X j).IsRotSectorial (α j)`,
`((List.ofFn X).prod).numericalRadius ≤ ∏ j : Fin m, (Real.cos (α j))⁻¹ * (X j).numericalRadius`.
-/
theorem numericalRadius_ofFn_prod_le_prod_sec_mul {m : ℕ} {α : Fin m → ℝ}
    (hα₀ : ∀ j, 0 ≤ α j) (hα : ∀ j, α j < Real.pi / 2) {X : Fin m → Matrix n n ℂ}
    (hX : ∀ j, (X j).IsRotSectorial (α j)) :
    ((List.ofFn X).prod).numericalRadius ≤
      ∏ j : Fin m, (Real.cos (α j))⁻¹ * (X j).numericalRadius :=
  ((List.ofFn X).prod).numericalRadius_le_l2_opNorm.trans
    (l2_opNorm_ofFn_prod_le_prod_sec_mul hα₀ hα hX)

/-- Multi-factor accretive-dissipative product bound: for every `m`-tuple of accretive-dissipative
matrices `X : Fin m → Matrix n n ℂ`, `((List.ofFn X).prod).numericalRadius ≤
(2 : ℝ) ^ ((m : ℝ) / 2) * ∏ j : Fin m, (X j).numericalRadius`. -/
theorem numericalRadius_ofFn_prod_le_two_rpow_of_isAccretiveDissipative {m : ℕ}
    {X : Fin m → Matrix n n ℂ} (hX : ∀ j, (X j).IsAccretiveDissipative) :
    ((List.ofFn X).prod).numericalRadius ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * ∏ j : Fin m, (X j).numericalRadius := by
  have hbound := numericalRadius_ofFn_prod_le_prod_sec_mul (α := fun _ ↦ Real.pi / 4)
    (fun _ ↦ by positivity) (fun _ ↦ by linarith [Real.pi_pos])
    (fun j ↦ (hX j).isRotSectorial_pi_div_four)
  have hcos : (Real.cos (Real.pi / 4))⁻¹ = Real.sqrt 2 := by
    rw [Real.cos_pi_div_four, inv_div, div_eq_mul_inv]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * (Real.sqrt 2)⁻¹
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [h2]
      _ = Real.sqrt 2 := by
          rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', mul_one]
  have hrpow : Real.sqrt 2 ^ m = (2 : ℝ) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt (m : ℝ) (by norm_num)]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hcos, hrpow] using
    hbound

private lemma prod_sqrt_one_add_sq_le_rpow {m : ℕ} [NeZero m] (r : Fin m → ℝ)
    (hr : ∀ j, 0 ≤ r j) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j) :
    ∏ j : Fin m, Real.sqrt (1 + r j ^ 2) * w j ≤
      (1 + (Finset.univ.sup' Finset.univ_nonempty r) ^ 2) ^ ((m : ℝ) / 2) * ∏ j : Fin m, w j := by
  let a : ℝ := Finset.univ.sup' Finset.univ_nonempty r
  have hle : ∀ j : Fin m, Real.sqrt (1 + r j ^ 2) * w j ≤ Real.sqrt (1 + a ^ 2) * w j := by
    intro j
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (hw j)
    exact add_le_add_right
      (pow_le_pow_left₀ (hr j) (Finset.le_sup' r (Finset.mem_univ j)) 2) 1
  have hprod_le : ∏ j : Fin m, Real.sqrt (1 + r j ^ 2) * w j ≤
      ∏ j : Fin m, Real.sqrt (1 + a ^ 2) * w j :=
    Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hw j)) fun j _ ↦ hle j
  have hrpow : Real.sqrt (1 + a ^ 2) ^ m = (1 + a ^ 2) ^ ((m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_div_two_eq_sqrt (m : ℝ) (by positivity)]
  simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, hrpow] using hprod_le

/-- Multi-factor accretive product bound: for every nonempty finite family
`X : Fin m → Matrix n n ℂ` with `(X j).cartesianRe.PosDef` for all `j`,
`((List.ofFn X).prod).numericalRadius` is bounded by
`(1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((X j).cartesianRe⁻¹ *
(X j).cartesianIm).matSpectralRadius) ^ 2) ^ ((m : ℝ) / 2) * ∏ j : Fin m, (X j).numericalRadius`.
-/
theorem numericalRadius_ofFn_prod_le_one_add_sup'_sq_rpow_of_posDef_cartesianRe
    {m : ℕ} [NeZero m] {X : Fin m → Matrix n n ℂ} (hX : ∀ j, (X j).cartesianRe.PosDef) :
    ((List.ofFn X).prod).numericalRadius ≤
      (1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius) ^ 2) ^ ((m : ℝ) / 2) *
        ∏ j : Fin m, (X j).numericalRadius := by
  have hbound := numericalRadius_ofFn_prod_le_prod_sec_mul
    (fun j ↦ (X j).accretiveSectorialAngle_mem_Ico.1)
    (fun j ↦ (X j).accretiveSectorialAngle_mem_Ico.2)
    (fun j ↦ (hX j).isRotSectorial_accretiveSectorialAngle)
  simp_rw [cos_inv_accretiveSectorialAngle] at hbound
  exact hbound.trans (prod_sqrt_one_add_sq_le_rpow
    (fun j ↦ ((X j).cartesianRe⁻¹ * (X j).cartesianIm).matSpectralRadius)
    (fun j ↦ matSpectralRadius_nonneg _)
    (fun j ↦ (X j).numericalRadius)
    (fun j ↦ (X j).numericalRadius_nonneg))

/-- Multi-factor dissipative product bound: for every nonempty finite family
`X : Fin m → Matrix n n ℂ` with `(X j).IsStrictlyDissipativeIm` for all `j`,
`((List.ofFn X).prod).numericalRadius` is bounded by
`(1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((X j).cartesianIm⁻¹ *
(X j).cartesianRe).matSpectralRadius) ^ 2) ^ ((m : ℝ) / 2) * ∏ j : Fin m, (X j).numericalRadius`.
-/
theorem numericalRadius_ofFn_prod_le_one_add_sup'_sq_rpow_of_isStrictlyDissipativeIm
    {m : ℕ} [NeZero m] {X : Fin m → Matrix n n ℂ} (hX : ∀ j, (X j).IsStrictlyDissipativeIm) :
    ((List.ofFn X).prod).numericalRadius ≤
      (1 + (Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((X j).cartesianIm⁻¹ * (X j).cartesianRe).matSpectralRadius) ^ 2) ^ ((m : ℝ) / 2) *
        ∏ j : Fin m, (X j).numericalRadius := by
  have hbound := numericalRadius_ofFn_prod_le_prod_sec_mul
    (fun j ↦ (X j).dissipativeSectorialAngle_mem_Ico.1)
    (fun j ↦ (X j).dissipativeSectorialAngle_mem_Ico.2)
    (fun j ↦ (hX j).isRotSectorial_dissipativeSectorialAngle)
  simp_rw [cos_inv_dissipativeSectorialAngle] at hbound
  exact hbound.trans (prod_sqrt_one_add_sq_le_rpow
    (fun j ↦ ((X j).cartesianIm⁻¹ * (X j).cartesianRe).matSpectralRadius)
    (fun j ↦ matSpectralRadius_nonneg _)
    (fun j ↦ (X j).numericalRadius)
    (fun j ↦ (X j).numericalRadius_nonneg))

/-- Joint intended-domain witness on `Fin 2`: there exist non-commuting accretive-dissipative
`2 × 2` matrices `X` and `Y` satisfying `0 < (X * Y).numericalRadius` and
`(X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius`. -/
theorem exists_noncommuting_isAccretiveDissipative_fin_two :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      X.IsAccretiveDissipative ∧ Y.IsAccretiveDissipative ∧ X * Y ≠ Y * X ∧
        0 < (X * Y).numericalRadius ∧
        (X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1 + Complex.I, 0], ![0, 2 + Complex.I]]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2 + 2 * Complex.I, 1], ![1, 2 + 2 * Complex.I]]
  have hXRe_eq : X.cartesianRe = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  have hXIm_eq : X.cartesianIm = Matrix.diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  have hX_ad : X.IsAccretiveDissipative := by
    rw [isAccretiveDissipative_iff]
    refine ⟨?_, ?_⟩
    · rw [hXRe_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
    · rw [hXIm_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hYRe_eq : Y.cartesianRe = Matrix.of ![![2, 1], ![1, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Y] <;> norm_num
  have hYIm_eq : Y.cartesianIm = Matrix.diagonal ![2, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Y] <;> norm_num
  have hYRe_pd : Y.cartesianRe.PosDef := by
    rw [hYRe_eq, posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun v hv ↦ ?_⟩
    have hsum : (star v ⬝ᵥ Matrix.of ![![2, 1], ![1, (2 : ℂ)]] *ᵥ v) =
        ((‖v 0 + v 1‖ ^ 2 + ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def]
      apply Complex.ext <;> simp <;> ring
    rw [hsum, Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im]
    refine ⟨?_, rfl⟩
    rcases Function.ne_iff.mp hv with ⟨i, hi⟩
    fin_cases i
    · have h0 : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      nlinarith [sq_nonneg ‖v 0 + v 1‖, sq_nonneg ‖v 1‖]
    · have h1 : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hi)
      nlinarith [sq_nonneg ‖v 0 + v 1‖, sq_nonneg ‖v 0‖]
  have hY_ad : Y.IsAccretiveDissipative := by
    rw [isAccretiveDissipative_iff]
    refine ⟨hYRe_pd, ?_⟩
    rw [hYIm_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hnc : X * Y ≠ Y * X := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp only [X, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01
    have hre := congrArg Complex.re h01
    norm_num at hre
  have hpos : 0 < (X * Y).numericalRadius := by
    have h00 : (X * Y) 0 0 = 4 * Complex.I := by
      simp only [X, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring_nf
      simp [Complex.I_sq]
    have hdiag := (X * Y).norm_diag_le_numericalRadius 0
    rw [h00, norm_mul, Complex.norm_I, mul_one, show ‖(4 : ℂ)‖ = 4 by norm_num] at hdiag
    linarith
  exact ⟨X, Y, hX_ad, hY_ad, hnc, hpos,
    IsAccretiveDissipative.numericalRadius_mul_le_two_mul hX_ad hY_ad⟩

end OrdinaryProducts

/-! ### Section 1 & Section 2 Upstream Recalls -/

section UpstreamRecalls

/-- Example 1.1: `nilpotentShiftTwo` and its transpose have `w = 1`, while their product has
`w = 4`. -/
theorem example_mul_nonmultiplicative :
    Matrix.nilpotentShiftTwo.numericalRadius = 1 ∧ (Matrix.nilpotentShiftTwoᵀ).numericalRadius = 1 ∧
      (Matrix.nilpotentShiftTwo * Matrix.nilpotentShiftTwoᵀ).numericalRadius = 4 :=
  ⟨Matrix.numericalRadius_nilpotentShiftTwo, Matrix.numericalRadius_transpose_nilpotentShiftTwo,
    Matrix.numericalRadius_mul_nilpotentShiftTwo_transpose⟩
/-- Example 1.2: `nilpotentShiftTwo` has `w = 1`, while its Hadamard square has `w = 2`. -/
theorem example_hadamard_nonmultiplicative : Matrix.nilpotentShiftTwo.numericalRadius = 1 ∧
    (Matrix.nilpotentShiftTwo ⊙ Matrix.nilpotentShiftTwo).numericalRadius = 2 :=
  ⟨Matrix.numericalRadius_nilpotentShiftTwo, Matrix.numericalRadius_hadamard_nilpotentShiftTwo_self⟩
/-- Cartesian decomposition `X = Re(X) + i Im(X)`. -/
theorem cartesianRe_add_I_smul_cartesianIm {n : Type*} (X : Matrix n n ℂ) :
    X.cartesianRe + Complex.I • X.cartesianIm = X := Matrix.cartesianRe_add_I_smul_cartesianIm X

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Compactness of the numerical range `W(X)` (Section 1). -/
theorem isCompact_numericalRange (X : Matrix n n ℂ) : IsCompact X.numericalRange :=
  Matrix.isCompact_numericalRange X
/-- Convexity of the numerical range `W(X)` (Section 1). -/
theorem convex_numericalRange (X : Matrix n n ℂ) : Convex ℝ X.numericalRange :=
  Matrix.convex_numericalRange X
/-- Equivalence between `X.cartesianRe.PosDef` and strict accretivity. -/
theorem posDef_cartesianRe_iff_isStrictlyAccretive {X : Matrix n n ℂ} :
    X.cartesianRe.PosDef ↔ X.IsStrictlyAccretive :=
      Matrix.posDef_cartesianRe_iff_isStrictlyAccretive
/-- Open-cone characterization of accretive-dissipative matrices under `e^{-i π / 4}`. -/
theorem isAccretiveDissipative_iff_forall_mem_numericalRange_exp_neg_pi_div_four
    {X : Matrix n n ℂ} : X.IsAccretiveDissipative ↔
      ∀ z ∈ (Complex.exp (-Real.pi * Complex.I / 4) • X).numericalRange,
        0 < z.re ∧ |z.im| < z.re :=
  Matrix.isAccretiveDissipative_iff_forall_mem_numericalRange_exp_neg_pi_div_four
/-- Forward inclusion: every accretive-dissipative matrix satisfies `W(e^{-π i / 4} X) ⊆ S_{π / 4}`.
-/
theorem IsAccretiveDissipative.isSectorialIn_exp_neg_pi_div_four {X : Matrix n n ℂ}
    (hX : X.IsAccretiveDissipative) :
    (Complex.exp (-Real.pi * Complex.I / 4) • X).IsSectorialIn (Real.pi / 4) :=
  Matrix.IsAccretiveDissipative.isSectorialIn_exp_neg_pi_div_four hX
/-- Every accretive-dissipative matrix is rotationally sectorial of half-angle `π / 4`. -/
theorem IsAccretiveDissipative.isRotSectorial_pi_div_four {X : Matrix n n ℂ}
    (hX : X.IsAccretiveDissipative) : X.IsRotSectorial (Real.pi / 4) :=
  Matrix.IsAccretiveDissipative.isRotSectorial_pi_div_four hX
/-- Lower Halmos equivalence `‖X‖ / 2 ≤ w(X)` (Eq. `(2)`). -/
theorem half_mul_l2_opNorm_le_numericalRadius (X : Matrix n n ℂ) :
    (1 / 2 : ℝ) * ‖X‖ ≤ X.numericalRadius := Matrix.half_mul_l2_opNorm_le_numericalRadius X
/-- Upper Halmos equivalence `w(X) ≤ ‖X‖` (Eq. `(2)`). -/
theorem numericalRadius_le_l2_opNorm (X : Matrix n n ℂ) : X.numericalRadius ≤ ‖X‖ :=
  Matrix.numericalRadius_le_l2_opNorm X
/-- Normal matrices satisfy `w(X) = ‖X‖`. -/
theorem numericalRadius_eq_l2_opNorm_of_isStarNormal (X : Matrix n n ℂ) [IsStarNormal X] :
    X.numericalRadius = ‖X‖ := Matrix.numericalRadius_eq_l2_opNorm_of_isStarNormal X
/-- Weak unitary invariance `w(Uᴴ X U) = w(X)` for unitary `U`. -/
theorem numericalRadius_conjTranspose_mul_mul_unitary {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (X : Matrix n n ℂ) :
    (Uᴴ * X * U).numericalRadius = X.numericalRadius :=
  Matrix.numericalRadius_conjTranspose_mul_mul_unitary hU X
/-- General product inequality `w(X * Y) ≤ 4 w(X) w(Y)` (Eq. `(3)`). -/
theorem numericalRadius_mul_le_four_mul (X Y : Matrix n n ℂ) :
    (X * Y).numericalRadius ≤ 4 * X.numericalRadius * Y.numericalRadius :=
  Matrix.numericalRadius_mul_le_four_mul X Y
/-- General Hadamard inequality `w(X ⊙ Y) ≤ 2 w(X) w(Y)` (Eq. `(4)`). -/
theorem numericalRadius_hadamard_le_two_mul (X Y : Matrix n n ℂ) :
    (X ⊙ Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius :=
  Matrix.numericalRadius_hadamard_le_two_mul X Y
/-- Commuting product inequality `w(X * Y) ≤ 2 w(X) w(Y)` (Eq. `(5)`). -/
theorem Commute.numericalRadius_mul_le_two_mul {X Y : Matrix n n ℂ} (hXY : Commute X Y) :
    (X * Y).numericalRadius ≤ 2 * X.numericalRadius * Y.numericalRadius :=
  Matrix.Commute.numericalRadius_mul_le_two_mul hXY
/-- Commuting normal product inequality `w(X * Y) ≤ w(X) w(Y)` with `X` normal (Eq. `(6)`). -/
theorem Commute.numericalRadius_mul_le_of_isStarNormal_left {X Y : Matrix n n ℂ}
    (hXY : Commute X Y) [IsStarNormal X] :
    (X * Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius :=
  Matrix.Commute.numericalRadius_mul_le_of_isStarNormal_left hXY
/-- Commuting normal product inequality `w(X * Y) ≤ w(X) w(Y)` with `Y` normal (Eq. `(6)`). -/
theorem Commute.numericalRadius_mul_le_of_isStarNormal_right {X Y : Matrix n n ℂ}
    (hXY : Commute X Y) [IsStarNormal Y] :
    (X * Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius :=
  Matrix.Commute.numericalRadius_mul_le_of_isStarNormal_right hXY
/-- Normal Hadamard inequality `w(X ⊙ Y) ≤ w(X) w(Y)` with `X` normal (Eq. `(7)`). -/
theorem numericalRadius_hadamard_le_of_isStarNormal_left (X Y : Matrix n n ℂ) [IsStarNormal X] :
    (X ⊙ Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius :=
  Matrix.numericalRadius_hadamard_le_of_isStarNormal_left X Y
/-- Normal Hadamard inequality `w(X ⊙ Y) ≤ w(X) w(Y)` with `Y` normal (Eq. `(7)`). -/
theorem numericalRadius_hadamard_le_of_isStarNormal_right (X Y : Matrix n n ℂ) [IsStarNormal Y] :
    (X ⊙ Y).numericalRadius ≤ X.numericalRadius * Y.numericalRadius :=
  Matrix.numericalRadius_hadamard_le_of_isStarNormal_right X Y
/-- Positive-semidefinite Hadamard multiplier bound (Eq. `(8)`). -/
theorem PosSemidef.numericalRadius_hadamard_le_sup'_re_diag_mul [Nonempty n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (B : Matrix n n ℂ) : (A ⊙ B).numericalRadius ≤
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (A j j).re) * B.numericalRadius :=
  Matrix.PosSemidef.numericalRadius_hadamard_le_sup'_re_diag_mul hA B
/-- Lemma 2.1: secant operator-norm bound `‖X‖ ≤ sec(α) ‖Re(X)‖` for sectorial `X`. -/
theorem IsSectorialIn.l2_opNorm_le_sec_mul_cartesianRe {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) :
    ‖X‖ ≤ (Real.cos α)⁻¹ * ‖X.cartesianRe‖ :=
  Matrix.IsSectorialIn.l2_opNorm_le_sec_mul_cartesianRe hα₀ hα hX
/-- Remark 2.1(1): `w(Re(X)) ≤ w(X)`. -/
theorem numericalRadius_cartesianRe_le (X : Matrix n n ℂ) :
    X.cartesianRe.numericalRadius ≤ X.numericalRadius := Matrix.numericalRadius_cartesianRe_le X
/-- Remark 2.1(2): `w(Im(X)) ≤ tan(α) w(Re(X))` for sectorial `X`. -/
theorem IsSectorialIn.numericalRadius_cartesianIm_le_tan_mul_cartesianRe {α : ℝ} (hα₀ : 0 ≤ α)
    (hα : α < Real.pi / 2) {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) :
    X.cartesianIm.numericalRadius ≤ Real.tan α * X.cartesianRe.numericalRadius :=
  Matrix.IsSectorialIn.numericalRadius_cartesianIm_le_tan_mul_cartesianRe hα₀ hα hX
/-- Spectral-radius / Hermitian-sandwich norm identity for accretive matrices (Eq. `(10)`). -/
theorem PosDef.matSpectralRadius_cartesianRe_inv_mul_cartesianIm {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius =
      ‖(CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹‖ :=
  Matrix.PosDef.matSpectralRadius_cartesianRe_inv_mul_cartesianIm hX
/-- Remark 2.2(1): every strictly accretive matrix is unrotated sectorial of angle
`X.accretiveSectorialAngle`. -/
theorem PosDef.isSectorialIn_accretiveSectorialAngle {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : X.IsSectorialIn X.accretiveSectorialAngle :=
  Matrix.PosDef.isSectorialIn_accretiveSectorialAngle hX
/-- Remark 2.2(1): every strictly accretive matrix is rotationally sectorial of angle
`X.accretiveSectorialAngle`. -/
theorem PosDef.isRotSectorial_accretiveSectorialAngle {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : X.IsRotSectorial X.accretiveSectorialAngle :=
  Matrix.PosDef.isRotSectorial_accretiveSectorialAngle hX
/-- Repaired Remark 2.2(2): rotating a strictly dissipative matrix by `-i` gives an unrotated
sectorial matrix of angle `X.dissipativeSectorialAngle`. -/
theorem IsStrictlyDissipativeIm.isSectorialIn_neg_I_smul {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) :
    (-Complex.I • X).IsSectorialIn X.dissipativeSectorialAngle :=
  Matrix.IsStrictlyDissipativeIm.isSectorialIn_neg_I_smul hX
/-- Repaired Remark 2.2(2): every strictly dissipative matrix is rotationally sectorial of angle
`X.dissipativeSectorialAngle`. -/
theorem IsStrictlyDissipativeIm.isRotSectorial_dissipativeSectorialAngle {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) : X.IsRotSectorial X.dissipativeSectorialAngle :=
  Matrix.IsStrictlyDissipativeIm.isRotSectorial_dissipativeSectorialAngle hX

end UpstreamRecalls

/-! ### Remark 2.2(1) and Unrotated vs. Rotational Sectorial Index Separation -/

section RemarkTwoTwoAndSeparation

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_toEuclideanLin_conjTranspose_mul (A M : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    ⟪A.toEuclideanLin x, M.toEuclideanLin (A.toEuclideanLin x)⟫_ℂ =
      ⟪x, (Aᴴ * M * A).toEuclideanLin x⟫_ℂ := by
  have hdot (B : Matrix n n ℂ) (u v : EuclideanSpace ℂ n) :
      ⟪u, B.toEuclideanLin v⟫_ℂ = star u.ofLp ⬝ᵥ B *ᵥ v.ofLp := by
    simp only [PiLp.inner_apply, toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def, dotProduct,
      Pi.star_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hdot, hdot]; simp only [toEuclideanLin, toLpLin_apply, Matrix.star_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.vecMul_vecMul, Matrix.mul_assoc]
/-- Remark 2.2(1) (Eq. `(10)`): `accretiveSectorialAngle` via the Hermitian sandwich. -/
theorem PosDef.accretiveSectorialAngle_eq_arctan_sandwich_norm {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : X.accretiveSectorialAngle = Real.arctan
      ‖(CFC.sqrt X.cartesianRe)⁻¹ * X.cartesianIm * (CFC.sqrt X.cartesianRe)⁻¹‖ := by
  rw [X.accretiveSectorialAngle_def, hX.matSpectralRadius_cartesianRe_inv_mul_cartesianIm]
/-- Unrotated angle optimality: `X.IsSectorialIn α` implies `X.accretiveSectorialAngle ≤ α`. -/
theorem IsSectorialIn.accretiveSectorialAngle_le {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2)
    {X : Matrix n n ℂ} (hX : X.IsSectorialIn α) : X.accretiveSectorialAngle ≤ α := by
  have hRe : X.cartesianRe.PosDef := hX.posDef_cartesianRe
  set S : Matrix n n ℂ := CFC.sqrt X.cartesianRe
  set B : Matrix n n ℂ := S⁻¹ * X.cartesianIm * S⁻¹
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hS_sq : S * S = X.cartesianRe := CFC.sqrt_mul_sqrt_self X.cartesianRe hRe.posSemidef.nonneg
  let _ : Invertible S := (hRe.isStrictlyPositive.isUnit_cfcSqrt X.cartesianRe).invertible
  have hB_herm : B.IsHermitian := by
    have hSi : S⁻¹.IsHermitian := by rw [IsHermitian, conjTranspose_nonsing_inv, hS_herm.eq]
    simpa only [hSi.eq] using isHermitian_conjTranspose_mul_mul S⁻¹ X.isHermitian_cartesianIm
  have hSBS : Sᴴ * B * S = X.cartesianIm := by
    rw [hS_herm.eq]; calc S * (S⁻¹ * X.cartesianIm * S⁻¹) * S
        = (S * S⁻¹) * X.cartesianIm * (S⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = X.cartesianIm := by
          rw [Matrix.mul_inv_of_invertible, Matrix.inv_mul_of_invertible, Matrix.one_mul,
            Matrix.mul_one]
  have hB_le : ‖B‖ ≤ Real.tan α := by
    rw [← hB_herm.numericalRadius_eq_l2_opNorm]
    refine (numericalRadius_le_iff (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le)).mpr ?_
    rintro w hw; obtain ⟨y, hy, rfl⟩ := mem_numericalRange_iff.mp hw
    set x : EuclideanSpace ℂ n := S⁻¹.toEuclideanLin y
    have hSx : S.toEuclideanLin x = y := by
      ext i; simp only [x, toEuclideanLin, toLpLin_apply, mulVec_mulVec,
        Matrix.mul_inv_of_invertible, one_mulVec]
    have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hSx; simp [← hSx] at hy
    have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    set u : EuclideanSpace ℂ n := (‖x‖ : ℂ)⁻¹ • x
    have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnorm, inv_mul_cancel₀ hnorm.ne']
    have hzu := (Complex.mem_rightClosedSector_iff.mp
      (isSectorialIn_iff.mp hX (mem_numericalRange_iff.mpr ⟨u, hu, rfl⟩))).2
    have hscale : ⟪x, X.toEuclideanLin x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪u, X.toEuclideanLin u⟫_ℂ := by
      dsimp only [u]; conv_lhs =>
        rw [(smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hnorm.ne') x).symm]
      rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
        ← Complex.ofReal_mul, ← sq]
    have him_le : |(⟪x, X.toEuclideanLin x⟫_ℂ).im| ≤
        Real.tan α * (⟪x, X.toEuclideanLin x⟫_ℂ).re := by
      rw [hscale, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul,
        abs_of_pos (sq_pos_of_pos hnorm)]; nlinarith
    have hre_eq : (⟪x, X.toEuclideanLin x⟫_ℂ).re = 1 := by
      have h1 : ⟪y, y⟫_ℂ = ((⟪x, X.toEuclideanLin x⟫_ℂ).re : ℂ) := by
        have h2 := inner_toEuclideanLin_conjTranspose_mul S (1 : Matrix n n ℂ) x
        rwa [hSx, toEuclideanLin, toLpLin_one, LinearMap.id_apply, hS_herm.eq, Matrix.mul_one,
          hS_sq, X.inner_toEuclideanLin_cartesianRe x] at h2
      rw [inner_self_eq_norm_sq_to_K, hy] at h1; norm_num at h1
      exact (Complex.ofReal_injective h1).symm
    have him_eq : ((⟪x, X.toEuclideanLin x⟫_ℂ).im : ℂ) = ⟪y, B.toEuclideanLin y⟫_ℂ := by
      rw [← X.inner_toEuclideanLin_cartesianIm x, ← hSBS, ← inner_toEuclideanLin_conjTranspose_mul,
        hSx]
    rw [← him_eq, Complex.norm_real, Real.norm_eq_abs]; rwa [hre_eq, mul_one] at him_le
  rw [PosDef.accretiveSectorialAngle_eq_arctan_sandwich_norm hRe]
  exact (Real.arctan_mono hB_le).trans_eq (Real.arctan_tan (by linarith [Real.pi_pos]) hα)
/-- `X.accretiveSectorialAngle` is the least unrotated sectorial angle in `[0, π / 2)`. -/
theorem PosDef.isLeast_unrotated_sectorialAngle {X : Matrix n n ℂ} (hX : X.cartesianRe.PosDef) :
    IsLeast {α ∈ Set.Ico (0 : ℝ) (Real.pi / 2) | X.IsSectorialIn α} X.accretiveSectorialAngle :=
  ⟨⟨X.accretiveSectorialAngle_mem_Ico, hX.isSectorialIn_accretiveSectorialAngle⟩,
    fun _ hα ↦ IsSectorialIn.accretiveSectorialAngle_le hα.1.1 hα.1.2 hα.2⟩
/-- `sectorialIndex X ≤ X.accretiveSectorialAngle` when `X.cartesianRe.PosDef`. -/
theorem PosDef.sectorialIndex_le_accretiveSectorialAngle {X : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) : sectorialIndex X ≤ X.accretiveSectorialAngle :=
  (IsRotSectorial.isLeast_sectorialIndex X.accretiveSectorialAngle_mem_Ico.1
    X.accretiveSectorialAngle_mem_Ico.2 hX.isRotSectorial_accretiveSectorialAngle).2.2
    ⟨X.accretiveSectorialAngle_mem_Ico, hX.isRotSectorial_accretiveSectorialAngle⟩
/-- Dissipative angle optimality under `-i` rotation. -/
theorem IsStrictlyDissipativeIm.dissipativeSectorialAngle_le_of_isSectorialIn_neg_I_smul
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) {X : Matrix n n ℂ}
    (_hX : X.IsStrictlyDissipativeIm) (hrot : (-Complex.I • X).IsSectorialIn α) :
    X.dissipativeSectorialAngle ≤ α := by
  rw [← X.accretiveSectorialAngle_neg_I_smul]
  exact IsSectorialIn.accretiveSectorialAngle_le hα₀ hα hrot
/-- `X.dissipativeSectorialAngle` is the least sectorial angle of `-Complex.I • X` in `[0, π / 2)`.
-/
theorem IsStrictlyDissipativeIm.isLeast_neg_I_smul_sectorialAngle {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) :
    IsLeast {α ∈ Set.Ico (0 : ℝ) (Real.pi / 2) | ((-Complex.I • X).IsSectorialIn α)}
      X.dissipativeSectorialAngle := by
  rw [← X.accretiveSectorialAngle_neg_I_smul]; exact PosDef.isLeast_unrotated_sectorialAngle
    (by rw [cartesianRe_neg_I_smul]; exact isStrictlyDissipativeIm_iff.mp hX)
/-- `sectorialIndex X ≤ X.dissipativeSectorialAngle` when `X.IsStrictlyDissipativeIm`. -/
theorem IsStrictlyDissipativeIm.sectorialIndex_le_dissipativeSectorialAngle {X : Matrix n n ℂ}
    (hX : X.IsStrictlyDissipativeIm) : sectorialIndex X ≤ X.dissipativeSectorialAngle :=
  (IsRotSectorial.isLeast_sectorialIndex X.dissipativeSectorialAngle_mem_Ico.1
    X.dissipativeSectorialAngle_mem_Ico.2 hX.isRotSectorial_dissipativeSectorialAngle).2.2
    ⟨X.dissipativeSectorialAngle_mem_Ico, hX.isRotSectorial_dissipativeSectorialAngle⟩
/-- Spectral-radius attainment in `spectrum ℂ M` for nonempty `n`. -/
theorem exists_mem_spectrum_norm_eq_matSpectralRadius [Nonempty n] (M : Matrix n n ℂ) :
    ∃ μ ∈ spectrum ℂ M, ‖μ‖ = M.matSpectralRadius ∧ ∀ ν ∈ spectrum ℂ M, ‖ν‖ ≤ ‖μ‖ := by
  obtain ⟨μ, hμ, hmax⟩ := (spectrum.isCompact M).exists_isMaxOn (spectrum.nonempty M)
    continuous_norm.continuousOn
  refine ⟨μ, hμ, le_antisymm (norm_le_matSpectralRadius_of_mem_spectrum hμ) ?_, hmax⟩
  have hle : spectralRadius ℂ M ≤ (‖μ‖₊ : ℝ≥0∞) := by
    rw [spectralRadius_eq_of_unital]; exact iSup₂_le fun ν hν ↦ ENNReal.coe_le_coe.mpr (hmax hν)
  simpa only [matSpectralRadius_def, ENNReal.coe_toReal, coe_nnNorm] using
    ENNReal.toReal_mono ENNReal.coe_ne_top hle

/-- Strict separation between `sectorialIndex X` and `X.accretiveSectorialAngle` on `Fin 2`. -/
theorem exists_posDef_cartesianRe_sectorialIndex_lt_accretiveSectorialAngle :
    ∃ X : Matrix (Fin 2) (Fin 2) ℂ, (∀ c : ℂ, X ≠ c • 1) ∧ IsUnit X ∧ X.cartesianRe.PosDef ∧
      sectorialIndex X = 0 ∧ X.accretiveSectorialAngle = Real.pi / 4 ∧
      sectorialIndex X < X.accretiveSectorialAngle := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1 + Complex.I, 2 + 2 * Complex.I]
  have hRe : X.cartesianRe = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  have hIm : X.cartesianIm = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X] <;> norm_num
  have hRe_pd : X.cartesianRe.PosDef := by
    rw [hRe]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> simp
  have hrot0 : X.IsRotSectorial 0 := by
    refine isRotSectorial_iff.mpr ⟨Complex.exp (-Real.pi * Complex.I / 4), ?_, ?_⟩
    · rw [show -Real.pi * Complex.I / 4 = ((-Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · rw [isSectorialIn_iff]; intro z hz; rw [numericalRange_smul] at hz
      obtain ⟨_, hw, rfl⟩ := hz; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
      have hquad : ⟪x, X.toEuclideanLin x⟫_ℂ =
          ((1 + Complex.I) * ((‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 : ℝ) : ℂ)) := by
        simp [X, PiLp.inner_apply, toLpLin_apply, mulVec_diagonal, RCLike.inner_apply,
          Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq, mul_assoc]; ring
      have hpos : 0 < ‖x 0‖ ^ 2 + 2 * ‖x 1‖ ^ 2 := by
        have hsq := EuclideanSpace.norm_sq_eq x
        rw [hx, one_pow, Fin.sum_univ_two] at hsq; nlinarith [sq_nonneg ‖x 1‖]
      have hprod : Complex.exp (-Real.pi * Complex.I / 4) * (1 + Complex.I) =
          ((Real.sqrt 2 : ℝ) : ℂ) := by
        rw [exp_neg_pi_div_four_value]; apply Complex.ext <;> simp
      dsimp only; rw [hquad, ← mul_assoc, hprod, ← Complex.ofReal_mul,
        Complex.mem_rightClosedSector_iff, Real.tan_zero, zero_mul]
      simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero, le_rfl, and_true]
      exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) hpos
  have hidx0 : sectorialIndex X = 0 := le_antisymm
    ((IsRotSectorial.isLeast_sectorialIndex le_rfl (by positivity) hrot0).2.2
      ⟨⟨le_rfl, by positivity⟩, hrot0⟩) (sectorialIndex_nonneg X)
  have hang : X.accretiveSectorialAngle = Real.pi / 4 := by
    let _ : Invertible X.cartesianRe := hRe_pd.isUnit.invertible
    have hinv : X.cartesianRe⁻¹ * X.cartesianIm = 1 := by
      have hEq : X.cartesianIm = X.cartesianRe := hIm.trans hRe.symm
      rw [hEq]; exact Matrix.inv_mul_of_invertible X.cartesianRe
    have hnorm1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := le_antisymm l2_opNorm_one_le (by
      have h1 := ((1 : Matrix (Fin 2) (Fin 2) ℂ).norm_diag_le_numericalRadius 0).trans
        (1 : Matrix (Fin 2) (Fin 2) ℂ).numericalRadius_le_l2_opNorm
      rw [Matrix.one_apply_eq, norm_one] at h1; exact h1)
    rw [X.accretiveSectorialAngle_def, hinv,
      isHermitian_matSpectralRadius_eq_l2_opNorm isHermitian_one, hnorm1, Real.arctan_one]
  refine ⟨X, fun c hc ↦ ?_, ?_, hRe_pd, hidx0, hang, by linarith [Real.pi_pos]⟩
  · have h00 := congrFun (congrFun hc 0) 0; have h11 := congrFun (congrFun hc 1) 1
    simp only [X, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
    have hre := congrArg Complex.re (h00.trans h11.symm); norm_num at hre
  · rw [isUnit_diagonal]; refine Pi.isUnit_iff.mpr fun i ↦ ?_
    fin_cases i <;> simp [isUnit_iff_ne_zero, Complex.ext_iff]
/-- Non-normal, non-scalar `2 × 2` witness separating `IsRotSectorial` from `IsSectorialIn`. -/
theorem exists_isRotSectorial_not_isSectorialIn_mul_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, (∀ c : ℂ, X ≠ c • 1) ∧ ¬ IsStarNormal X ∧
      (∀ c : ℂ, Y ≠ c • 1) ∧ ¬ IsStarNormal Y ∧ X.IsRotSectorial (Real.pi / 6) ∧
      ¬ X.IsSectorialIn (Real.pi / 6) ∧ Y.IsRotSectorial (Real.pi / 6) ∧
      0 < (X * Y).numericalRadius := by
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![0, 2]]
  let X : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • Y
  have hY_sec : Y.IsSectorialIn (Real.pi / 6) := by
    rw [isSectorialIn_iff]; intro z hz; obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hz
    have hnorm : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq x; rw [hx, one_pow,
        Fin.sum_univ_two] at hsq; exact hsq.symm
    set w : ℂ := star (x 0) * x 1
    have hw_norm : ‖w‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_star]; nlinarith [sq_nonneg (‖x 0‖ - ‖x 1‖)]
    have hquad : ⟪x, Y.toEuclideanLin x⟫_ℂ = 2 + w := by
      simp only [Y, w, PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, RCLike.inner_apply,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.star_def, zero_mul, one_mul, zero_add]
      calc (2 * x.ofLp 0 + x.ofLp 1) * (starRingEnd ℂ) (x.ofLp 0) +
            2 * x.ofLp 1 * (starRingEnd ℂ) (x.ofLp 1)
          = 2 * (x.ofLp 0 * (starRingEnd ℂ) (x.ofLp 0) +
              x.ofLp 1 * (starRingEnd ℂ) (x.ofLp 1)) + (starRingEnd ℂ) (x.ofLp 0) * x.ofLp 1 := by
              ring
        _ = 2 * ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) + (starRingEnd ℂ) (x.ofLp 0) * x.ofLp 1 := by
              simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_add]
        _ = 2 + (starRingEnd ℂ) (x.ofLp 0) * x.ofLp 1 := by rw [hnorm]; push_cast; ring
    have hw_re : -1 / 2 ≤ w.re := by
      linarith [(neg_abs_le w.re).trans' (neg_le_neg ((Complex.abs_re_le_norm w).trans hw_norm))]
    have hw_im : |w.im| ≤ 1 / 2 := (Complex.abs_im_le_norm w).trans hw_norm
    have htan : (1 / 2 : ℝ) ≤ Real.tan (Real.pi / 6) * (3 / 2) := by
      rw [Real.tan_pi_div_six, div_mul_div_comm, one_mul, le_div_iff₀ (by positivity)]
      nlinarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num),
        Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
    rw [hquad, Complex.mem_rightClosedSector_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, zero_add]
    exact ⟨by linarith, hw_im.trans (htan.trans (mul_le_mul_of_nonneg_left (by linarith)
      (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos]))))⟩
  have hY_nn : ¬ IsStarNormal Y := fun h ↦ by
    have h00 := congrFun (congrFun h.star_comm_self.eq 0) 0
    simp only [Y, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00; norm_num at h00
  have hX_nn : ¬ IsStarNormal X := fun h ↦ by
    have h00 := congrFun (congrFun h.star_comm_self.eq 0) 0
    simp only [X, Y, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
      Complex.star_def, map_mul, Complex.conj_I] at h00
    have hre := congrArg Complex.re h00; simp at hre
  refine ⟨X, Y, fun c hc ↦ ?_, hX_nn, fun c hc ↦ ?_, hY_nn, isRotSectorial_iff.mpr
    ⟨-Complex.I, by simp, ?_⟩, fun hX_in ↦ ?_, hY_sec.isRotSectorial, ?_⟩
  · have h01 := congrFun (congrFun hc 0) 1
    simp only [X, Y, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), smul_eq_mul, mul_one, mul_zero] at h01
    exact Complex.I_ne_zero h01
  · have h01 := congrFun (congrFun hc 0) 1
    simp only [Y, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one] at h01; norm_num at h01
  · simpa only [X, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using hY_sec
  · have hsec00 := (Complex.mem_rightClosedSector_iff.mp
      (isSectorialIn_iff.mp hX_in (X.diag_mem_numericalRange 0))).1
    simp [X, Y] at hsec00
  · have h00 : (X * Y) 0 0 = 4 * Complex.I := by
      simp only [X, Y, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
    have hdiag := (X * Y).norm_diag_le_numericalRadius 0
    rw [h00, norm_mul, Complex.norm_I, mul_one, show ‖(4 : ℂ)‖ = 4 by norm_num] at hdiag
    linarith

end RemarkTwoTwoAndSeparation

end Papers.arxiv_2207_08721

end

end
