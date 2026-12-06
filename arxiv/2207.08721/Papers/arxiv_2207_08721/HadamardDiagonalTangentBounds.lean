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

public import Papers.arxiv_2207_08721.HadamardBounds

/-!
# Diagonal-Entry and Tangent-Angle Hadamard Bounds for Sectorial Matrices

For complex square matrices $X, Y \in M_{n \times n}(\mathbb{C})$, this companion module to
`Papers.arxiv_2207_08721.HadamardBounds` formalizes the diagonal-entry and tangent-angle
Hadamard-product numerical-radius inequalities of Mohammad Alakhrass,
*Numerical Radius of Products of Special Matrices* (`arXiv:2207.08721v1`, Section 2):

1. **Diagonal-entry bounds**: $w(X \odot Y) \le \sec\alpha_1 \sec\alpha_2 \, \min((\max_j |X_{jj}|)
   w(Y), (\max_j |Y_{jj}|) w(X))$ on nonempty finite index types, with accretive-dissipative and
   Arlinskii–Popov corollaries.
2. **Tangent-angle bounds and scope-repair witness**: unrotated and rotated-witness bounds
   involving $(1 + \tan\alpha_i)$ and $w(\mathrm{Re}(\cdot))$, the unconditional rotational
   bounds $w(X \odot Y) \le (1 + \tan(\min(\alpha_1, \alpha_2))) \, w(X) w(Y)$ and
   $w(X \odot Y) \le (1 + \tan(\max(\alpha_1, \alpha_2))) \, w(X) w(Y)$, equal-angle corollaries
   (unrotated, rotated-witness, and rotational), and an explicit $2 \times 2$ diagonal
   counterexample showing that the unrotated $\mathrm{Re}(X)$ formulation fails under rotational
   sectoriality.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2207_08721`:

- `IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_left`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_right`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_mul_min_sup'_diag`,
  `IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul_min_sup'_diag`,
  `PosDef.numericalRadius_hadamard_le_one_add_max_sq_min_sup'_diag`, and
  `IsStrictlyDissipativeIm.numericalRadius_hadamard_le_one_add_max_sq_min_sup'_diag`
  (diagonal-entry Hadamard bounds on `[Nonempty n]`).
- `IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_cartesianRe`,
  `IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_smul_cartesianRe`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_min_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_max_mul`,
  `IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_min_cartesianRe`,
  `IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_smul_min_cartesianRe`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_and_lt_two_of_lt_pi_div_four`, and
  `exists_isRotSectorial_fin_two_unrotated_cartesianRe_hadamard_gt`
  (tangent-angle Hadamard inequalities and $2 \times 2$ separation witness).

## Source correspondence

- Diagonal-entry bounds (Eqs. `(13)` and `(14)`, `main.tex:542–550`) and corollaries:
  `IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_left`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_right`,
  `IsRotSectorial.numericalRadius_hadamard_le_sec_mul_min_sup'_diag`,
  `IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul_min_sup'_diag`,
  `PosDef.numericalRadius_hadamard_le_one_add_max_sq_min_sup'_diag`, and
  `IsStrictlyDissipativeIm.numericalRadius_hadamard_le_one_add_max_sq_min_sup'_diag`.
- Tangent-angle bounds (Eqs. `(15)`–`(17)`, `main.tex:608–630`):
  `IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_cartesianRe`,
  `IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_smul_cartesianRe`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_min_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_max_mul`,
  `IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_min_cartesianRe`,
  `IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_smul_min_cartesianRe`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_mul`,
  `IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_and_lt_two_of_lt_pi_div_four`, and
  `exists_isRotSectorial_fin_two_unrotated_cartesianRe_hadamard_gt`.

## Formalization notes

- In the dissipative cases of the Arlinskii–Popov diagonal corollary, the source reuses the
  accretive formula `|\lambda_1(\mathrm{Re}(X)^{-1}\mathrm{Im}(X))|`; for strictly dissipative
  matrices ($\mathrm{Im}(X) > 0$), rotating by $-i$ requires
  `|\lambda_1(\mathrm{Im}(X)^{-1}\mathrm{Re}(X))|` (which is formalized here).
- In the tangent-angle theorem and corollary, the source states the unrotated $\mathrm{Re}(X)$
  min-bound for $X \in \mathbb{M}^s_{n,\alpha_1}$, whereas the proof requires unrotated
  sectoriality ($W(X) \subseteq S_{\alpha_1}$, or rotated witnesses $zX, wY$); the second
  inequality $w(X \odot Y) \le (1 + \tan\alpha) w(X) w(Y)$ holds unconditionally for
  rotationally sectorial matrices (even with $\min\{\alpha_1, \alpha_2\}$), while the unrotated
  $\mathrm{Re}(X)$ min-bound fails for $X = \mathrm{diag}(2i, i)$, $Y = \mathrm{diag}(2, 1)$
  (`Papers.arxiv_2207_08721.exists_isRotSectorial_fin_two_unrotated_cartesianRe_hadamard_gt`). The
  source also prints `\alpha = \max\{\alpha_1, \alpha_1\}` instead of `\max\{\alpha_1, \alpha_2\}`.
-/

public section

noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

namespace Papers.arxiv_2207_08721

private lemma sqrt_one_add_sq_mul_le_one_add_max_sq {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Real.sqrt (1 + r₁ ^ 2) * Real.sqrt (1 + r₂ ^ 2) ≤ 1 + (max r₁ r₂) ^ 2 := by
  have hle₁ : Real.sqrt (1 + r₁ ^ 2) ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact le_max_left r₁ r₂)
  have hle₂ : Real.sqrt (1 + r₂ ^ 2) ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
    Real.sqrt_le_sqrt (by gcongr; exact le_max_right r₁ r₂)
  calc Real.sqrt (1 + r₁ ^ 2) * Real.sqrt (1 + r₂ ^ 2)
      ≤ Real.sqrt (1 + (max r₁ r₂) ^ 2) * Real.sqrt (1 + (max r₁ r₂) ^ 2) :=
        mul_le_mul hle₁ hle₂ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 1 + (max r₁ r₂) ^ 2 := Real.mul_self_sqrt (by positivity)

/-! ### Diagonal-Entry Hadamard Bounds -/

section DiagonalBounds

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Left diagonal-entry Hadamard bound for rotationally sectorial matrices: on a nonempty finite
index type `n`, `(X ⊙ Y).numericalRadius ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
(Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_left {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X ⊙ Y).numericalRadius ≤
      (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius := by
  obtain ⟨z, hz, hXz⟩ := (isRotSectorial_iff).mp hX
  obtain ⟨w, hw, hYw⟩ := (isRotSectorial_iff).mp hY
  have hcos₁ : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcos₂ : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂⟩
  have hsec_nn : 0 ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ := by positivity
  have hpsd : (z • X).cartesianRe.PosSemidef := hXz.posDef_cartesianRe.posSemidef
  have hsup_le :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((z • X).cartesianRe j j).re) ≤
        Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖ := by
    rw [Finset.sup'_le_iff]
    intro j hj
    exact (re_smul_diag_cartesianRe_le_norm hz X j).trans
      (Finset.le_sup' (fun k : n ↦ ‖X k k‖) hj)
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖ :=
    (norm_nonneg (X j₀ j₀)).trans (Finset.le_sup' (fun k : n ↦ ‖X k k‖) (Finset.mem_univ j₀))
  have hReY : (w • Y).cartesianRe.numericalRadius ≤ Y.numericalRadius :=
    (numericalRadius_cartesianRe_le (w • Y)).trans_eq (by rw [numericalRadius_smul, hw, one_mul])
  calc (X ⊙ Y).numericalRadius
      ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          ((z • X).cartesianRe ⊙ (w • Y).cartesianRe).numericalRadius :=
        IsSectorialIn.numericalRadius_hadamard_le_sec_mul_cartesianRe
          hα₁₀ hα₁ hα₂₀ hα₂ hz hw hXz hYw
    _ ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ((z • X).cartesianRe j j).re) *
            (w • Y).cartesianRe.numericalRadius) :=
        mul_le_mul_of_nonneg_left
          (hpsd.numericalRadius_hadamard_le_sup'_re_diag_mul (w • Y).cartesianRe) hsec_nn
    _ ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsup_le hReY (numericalRadius_nonneg _) hsup_nn) hsec_nn
    _ = (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
          (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius := by ring

/-- Right diagonal-entry Hadamard bound for rotationally sectorial matrices: on a nonempty finite
index type `n`, `(X ⊙ Y).numericalRadius ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
(Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_right {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X ⊙ Y).numericalRadius ≤
      (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius := by
  rw [hadamard_comm, mul_comm (Real.cos α₁)⁻¹ (Real.cos α₂)⁻¹]
  exact IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_left
    hα₂₀ hα₂ hα₁₀ hα₁ hY hX

/-- Symmetric diagonal-entry Hadamard bound for rotationally sectorial matrices: on a nonempty
finite index type `n`, `(X ⊙ Y).numericalRadius ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius)`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_sec_mul_min_sup'_diag {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X ⊙ Y).numericalRadius ≤
      (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹ *
        min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
          ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius) := by
  have hcos₁ : 0 < Real.cos α₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩
  have hcos₂ : 0 < Real.cos α₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₂⟩
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ (Real.cos α₁)⁻¹ * (Real.cos α₂)⁻¹)]
  refine le_min ?_ ?_
  · simpa only [mul_assoc] using
      IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_left
        hα₁₀ hα₁ hα₂₀ hα₂ hX hY
  · simpa only [mul_assoc] using
      IsRotSectorial.numericalRadius_hadamard_le_sec_mul_sup'_diag_right
        hα₁₀ hα₁ hα₂₀ hα₂ hX hY

/-- Accretive-dissipative diagonal-entry Hadamard bound: on a nonempty finite index type `n`,
if `X` and `Y` are accretive-dissipative, then `(X ⊙ Y).numericalRadius ≤
2 * min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius)`. -/
theorem IsAccretiveDissipative.numericalRadius_hadamard_le_two_mul_min_sup'_diag
    {X Y : Matrix n n ℂ} (hX : X.IsAccretiveDissipative) (hY : Y.IsAccretiveDissipative) :
    (X ⊙ Y).numericalRadius ≤
      2 * min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
        ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius) := by
  have hle := IsRotSectorial.numericalRadius_hadamard_le_sec_mul_min_sup'_diag
    (by positivity) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos])
    hX.isRotSectorial_pi_div_four hY.isRotSectorial_pi_div_four
  have hpi4 : (Real.cos (Real.pi / 4))⁻¹ * (Real.cos (Real.pi / 4))⁻¹ = 2 := by
    rw [Real.cos_pi_div_four, inv_div, ← sq, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  rwa [hpi4] at hle

/-- Arlinskii–Popov diagonal-entry Hadamard bound for strictly accretive matrices on `[Nonempty n]`:
if `X.cartesianRe.PosDef` and `Y.cartesianRe.PosDef`, then `(X ⊙ Y).numericalRadius ≤
(1 + a ^ 2) * min ((max_j ‖X j j‖) * Y.numericalRadius) ((max_j ‖Y j j‖) * X.numericalRadius)`
where `a = max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
(Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius`. -/
theorem PosDef.numericalRadius_hadamard_le_one_add_max_sq_min_sup'_diag {X Y : Matrix n n ℂ}
    (hX : X.cartesianRe.PosDef) (hY : Y.cartesianRe.PosDef) :
    (X ⊙ Y).numericalRadius ≤
      (1 + (max (X.cartesianRe⁻¹ * X.cartesianIm).matSpectralRadius
        (Y.cartesianRe⁻¹ * Y.cartesianIm).matSpectralRadius) ^ 2) *
        min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
          ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius) := by
  have hIcoX := X.accretiveSectorialAngle_mem_Ico
  have hIcoY := Y.accretiveSectorialAngle_mem_Ico
  have hle :=
    IsRotSectorial.numericalRadius_hadamard_le_sec_mul_min_sup'_diag
      hIcoX.1 hIcoX.2 hIcoY.1 hIcoY.2
      hX.isRotSectorial_accretiveSectorialAngle hY.isRotSectorial_accretiveSectorialAngle
  rw [cos_inv_accretiveSectorialAngle, cos_inv_accretiveSectorialAngle] at hle
  have ha := sqrt_one_add_sq_mul_le_one_add_max_sq
    (matSpectralRadius_nonneg (X.cartesianRe⁻¹ * X.cartesianIm))
    (matSpectralRadius_nonneg (Y.cartesianRe⁻¹ * Y.cartesianIm))
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hmin_nn : 0 ≤
      min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
        ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius) := by
    refine le_min (mul_nonneg ?_ Y.numericalRadius_nonneg) (mul_nonneg ?_ X.numericalRadius_nonneg)
    · exact (norm_nonneg (X j₀ j₀)).trans
        (Finset.le_sup' (fun k : n ↦ ‖X k k‖) (Finset.mem_univ j₀))
    · exact (norm_nonneg (Y j₀ j₀)).trans
        (Finset.le_sup' (fun k : n ↦ ‖Y k k‖) (Finset.mem_univ j₀))
  exact hle.trans (mul_le_mul_of_nonneg_right ha hmin_nn)

/-- Arlinskii–Popov diagonal-entry Hadamard bound for strictly dissipative matrices on
`[Nonempty n]`: if `X.IsStrictlyDissipativeIm` and `Y.IsStrictlyDissipativeIm`, then
`(X ⊙ Y).numericalRadius ≤ (1 + a ^ 2) * min ((max_j ‖X j j‖) * Y.numericalRadius)
((max_j ‖Y j j‖) * X.numericalRadius)` where `a = max
(X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
(Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius`. -/
theorem IsStrictlyDissipativeIm.numericalRadius_hadamard_le_one_add_max_sq_min_sup'_diag
    {X Y : Matrix n n ℂ} (hX : X.IsStrictlyDissipativeIm) (hY : Y.IsStrictlyDissipativeIm) :
    (X ⊙ Y).numericalRadius ≤
      (1 + (max (X.cartesianIm⁻¹ * X.cartesianRe).matSpectralRadius
        (Y.cartesianIm⁻¹ * Y.cartesianRe).matSpectralRadius) ^ 2) *
        min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
          ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius) := by
  have hIcoX := X.dissipativeSectorialAngle_mem_Ico
  have hIcoY := Y.dissipativeSectorialAngle_mem_Ico
  have hle :=
    IsRotSectorial.numericalRadius_hadamard_le_sec_mul_min_sup'_diag
      hIcoX.1 hIcoX.2 hIcoY.1 hIcoY.2
      hX.isRotSectorial_dissipativeSectorialAngle hY.isRotSectorial_dissipativeSectorialAngle
  rw [cos_inv_dissipativeSectorialAngle, cos_inv_dissipativeSectorialAngle] at hle
  have ha := sqrt_one_add_sq_mul_le_one_add_max_sq
    (matSpectralRadius_nonneg (X.cartesianIm⁻¹ * X.cartesianRe))
    (matSpectralRadius_nonneg (Y.cartesianIm⁻¹ * Y.cartesianRe))
  obtain ⟨j₀⟩ := ‹Nonempty n›
  have hmin_nn : 0 ≤
      min ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖X j j‖) * Y.numericalRadius)
        ((Finset.univ.sup' Finset.univ_nonempty fun j ↦ ‖Y j j‖) * X.numericalRadius) := by
    refine le_min (mul_nonneg ?_ Y.numericalRadius_nonneg) (mul_nonneg ?_ X.numericalRadius_nonneg)
    · exact (norm_nonneg (X j₀ j₀)).trans
        (Finset.le_sup' (fun k : n ↦ ‖X k k‖) (Finset.mem_univ j₀))
    · exact (norm_nonneg (Y j₀ j₀)).trans
        (Finset.le_sup' (fun k : n ↦ ‖Y k k‖) (Finset.mem_univ j₀))
  exact hle.trans (mul_le_mul_of_nonneg_right ha hmin_nn)

end DiagonalBounds

/-! ### Tangent-Angle Hadamard Bounds and Separation Witness -/

section TangentBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_cartesianRe_left {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) {X : Matrix n n ℂ} (hX : X.IsSectorialIn α)
    (Y : Matrix n n ℂ) :
    (X ⊙ Y).numericalRadius ≤
      (1 + Real.tan α) * X.cartesianRe.numericalRadius * Y.numericalRadius := by
  have hhermRe : X.cartesianRe.IsHermitian := isHermitian_cartesianRe X
  have hhermIm : X.cartesianIm.IsHermitian := isHermitian_cartesianIm X
  have : IsStarNormal X.cartesianRe := ⟨by rw [commute_iff_eq, star_eq_conjTranspose, hhermRe.eq]⟩
  have : IsStarNormal X.cartesianIm := ⟨by rw [commute_iff_eq, star_eq_conjTranspose, hhermIm.eq]⟩
  have hdecomp : X ⊙ Y = X.cartesianRe ⊙ Y + Complex.I • (X.cartesianIm ⊙ Y) := by
    conv_lhs => rw [← cartesianRe_add_I_smul_cartesianIm X]
    rw [add_hadamard, smul_hadamard]
  have hadd : (X ⊙ Y).numericalRadius ≤
      (X.cartesianRe ⊙ Y).numericalRadius + (X.cartesianIm ⊙ Y).numericalRadius := by
    rw [hdecomp]
    refine (numericalRadius_add_le _ _).trans_eq ?_
    rw [numericalRadius_smul, Complex.norm_I, one_mul]
  have hRe := numericalRadius_hadamard_le_of_isStarNormal_left X.cartesianRe Y
  have hIm := numericalRadius_hadamard_le_of_isStarNormal_left X.cartesianIm Y
  have htan := hX.numericalRadius_cartesianIm_le_tan_mul_cartesianRe hα₀ hα
  calc (X ⊙ Y).numericalRadius
      ≤ (X.cartesianRe ⊙ Y).numericalRadius + (X.cartesianIm ⊙ Y).numericalRadius := hadd
    _ ≤ X.cartesianRe.numericalRadius * Y.numericalRadius +
          X.cartesianIm.numericalRadius * Y.numericalRadius := add_le_add hRe hIm
    _ ≤ X.cartesianRe.numericalRadius * Y.numericalRadius +
          (Real.tan α * X.cartesianRe.numericalRadius) * Y.numericalRadius :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right htan Y.numericalRadius_nonneg)
    _ = (1 + Real.tan α) * X.cartesianRe.numericalRadius * Y.numericalRadius := by ring

/-- Unrotated tangent-angle Hadamard bound: if `0 ≤ α₁, α₂ < Real.pi / 2`, `X.IsSectorialIn α₁`,
and `Y.IsSectorialIn α₂`, then `(X ⊙ Y).numericalRadius ≤
min ((1 + Real.tan α₁) * X.cartesianRe.numericalRadius * Y.numericalRadius)
((1 + Real.tan α₂) * X.numericalRadius * Y.cartesianRe.numericalRadius)`. -/
theorem IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_cartesianRe {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsSectorialIn α₁) (hY : Y.IsSectorialIn α₂) :
    (X ⊙ Y).numericalRadius ≤
      min ((1 + Real.tan α₁) * X.cartesianRe.numericalRadius * Y.numericalRadius)
        ((1 + Real.tan α₂) * X.numericalRadius * Y.cartesianRe.numericalRadius) := by
  refine le_min
    (IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_cartesianRe_left hα₁₀ hα₁ hX Y) ?_
  have hright :=
    IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_cartesianRe_left hα₂₀ hα₂ hY X
  rw [hadamard_comm] at hright
  exact hright.trans_eq (by ring)

/-- Rotated-witness tangent-angle Hadamard bound: if `0 ≤ α₁, α₂ < Real.pi / 2`, `‖z‖ = ‖w‖ = 1`,
`(z • X).IsSectorialIn α₁`, and `(w • Y).IsSectorialIn α₂`, then
`(X ⊙ Y).numericalRadius ≤
min ((1 + Real.tan α₁) * (z • X).cartesianRe.numericalRadius * Y.numericalRadius)
((1 + Real.tan α₂) * X.numericalRadius * (w • Y).cartesianRe.numericalRadius)`. -/
theorem IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_smul_cartesianRe {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) {X Y : Matrix n n ℂ}
    (hX : (z • X).IsSectorialIn α₁) (hY : (w • Y).IsSectorialIn α₂) :
    (X ⊙ Y).numericalRadius ≤
      min ((1 + Real.tan α₁) * (z • X).cartesianRe.numericalRadius * Y.numericalRadius)
        ((1 + Real.tan α₂) * X.numericalRadius * (w • Y).cartesianRe.numericalRadius) := by
  refine le_min ?_ ?_
  · have hleft :=
      IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_cartesianRe_left hα₁₀ hα₁ hX Y
    rwa [smul_hadamard, numericalRadius_smul, hz, one_mul] at hleft
  · have hright :=
      IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_cartesianRe_left hα₂₀ hα₂ hY X
    rw [smul_hadamard, numericalRadius_smul, hw, one_mul, hadamard_comm] at hright
    exact hright.trans_eq (by ring)

/-- Unconditional tangent-angle Hadamard bound (minimum angle): for `0 ≤ α₁, α₂ < Real.pi / 2`,
`X.IsRotSectorial α₁`, and `Y.IsRotSectorial α₂`,
`(X ⊙ Y).numericalRadius ≤ (1 + Real.tan (min α₁ α₂)) * X.numericalRadius * Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_min_mul {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X ⊙ Y).numericalRadius ≤
      (1 + Real.tan (min α₁ α₂)) * X.numericalRadius * Y.numericalRadius := by
  obtain ⟨z, hz, hXz⟩ := (isRotSectorial_iff).mp hX
  obtain ⟨w, hw, hYw⟩ := (isRotSectorial_iff).mp hY
  have hmin := IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_smul_cartesianRe
    hα₁₀ hα₁ hα₂₀ hα₂ hz hw hXz hYw
  have htan₁ : 0 ≤ 1 + Real.tan α₁ :=
    add_nonneg zero_le_one (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₁₀ hα₁.le)
  have htan₂ : 0 ≤ 1 + Real.tan α₂ :=
    add_nonneg zero_le_one (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₂₀ hα₂.le)
  have hReX : (z • X).cartesianRe.numericalRadius ≤ X.numericalRadius :=
    (numericalRadius_cartesianRe_le (z • X)).trans_eq (by rw [numericalRadius_smul, hz, one_mul])
  have hReY : (w • Y).cartesianRe.numericalRadius ≤ Y.numericalRadius :=
    (numericalRadius_cartesianRe_le (w • Y)).trans_eq (by rw [numericalRadius_smul, hw, one_mul])
  have h1 : (X ⊙ Y).numericalRadius ≤ (1 + Real.tan α₁) * X.numericalRadius * Y.numericalRadius :=
    (hmin.trans (min_le_left _ _)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hReX htan₁) Y.numericalRadius_nonneg)
  have h2 :
      (X ⊙ Y).numericalRadius ≤ (1 + Real.tan α₂) * X.numericalRadius * Y.numericalRadius := by
    refine (hmin.trans (min_le_right _ _)).trans ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hReY X.numericalRadius_nonneg) htan₂
  rcases le_total α₁ α₂ with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- Unconditional tangent-angle Hadamard bound (maximum angle): for `0 ≤ α₁, α₂ < Real.pi / 2`,
`X.IsRotSectorial α₁`, and `Y.IsRotSectorial α₂`,
`(X ⊙ Y).numericalRadius ≤ (1 + Real.tan (max α₁ α₂)) * X.numericalRadius * Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_max_mul {α₁ α₂ : ℝ}
    (hα₁₀ : 0 ≤ α₁) (hα₁ : α₁ < Real.pi / 2) (hα₂₀ : 0 ≤ α₂) (hα₂ : α₂ < Real.pi / 2)
    {X Y : Matrix n n ℂ} (hX : X.IsRotSectorial α₁) (hY : Y.IsRotSectorial α₂) :
    (X ⊙ Y).numericalRadius ≤
      (1 + Real.tan (max α₁ α₂)) * X.numericalRadius * Y.numericalRadius := by
  have htan_le : Real.tan (min α₁ α₂) ≤ Real.tan (max α₁ α₂) :=
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [Real.pi_pos, le_min hα₁₀ hα₂₀], min_lt_iff.mpr (Or.inl hα₁)⟩
      ⟨by linarith [Real.pi_pos, hα₁₀, le_max_left α₁ α₂], max_lt hα₁ hα₂⟩ min_le_max
  exact (IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_min_mul
    hα₁₀ hα₁ hα₂₀ hα₂ hX hY).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) X.numericalRadius_nonneg) Y.numericalRadius_nonneg)

/-- Unrotated equal-angle tangent Hadamard bound: for `0 ≤ α < Real.pi / 2`,
`X.IsSectorialIn α`, and `Y.IsSectorialIn α`,
`(X ⊙ Y).numericalRadius ≤ (1 + Real.tan α) * min (X.cartesianRe.numericalRadius *
Y.numericalRadius) (X.numericalRadius * Y.cartesianRe.numericalRadius)`. -/
theorem IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_min_cartesianRe {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) {X Y : Matrix n n ℂ}
    (hX : X.IsSectorialIn α) (hY : Y.IsSectorialIn α) :
    (X ⊙ Y).numericalRadius ≤
      (1 + Real.tan α) *
        min (X.cartesianRe.numericalRadius * Y.numericalRadius)
          (X.numericalRadius * Y.cartesianRe.numericalRadius) := by
  have htan : 0 ≤ 1 + Real.tan α :=
    add_nonneg zero_le_one (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le)
  have hle := IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_cartesianRe
    hα₀ hα hα₀ hα hX hY
  simpa only [mul_min_of_nonneg _ _ htan, mul_assoc] using hle

/-- Rotated equal-angle tangent Hadamard bound: for `0 ≤ α < Real.pi / 2`, `‖z‖ = ‖w‖ = 1`,
`(z • X).IsSectorialIn α`, and `(w • Y).IsSectorialIn α`,
`(X ⊙ Y).numericalRadius ≤ (1 + Real.tan α) * min ((z • X).cartesianRe.numericalRadius *
Y.numericalRadius) (X.numericalRadius * (w • Y).cartesianRe.numericalRadius)`. -/
theorem IsSectorialIn.numericalRadius_hadamard_le_one_add_tan_smul_min_cartesianRe {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {X Y : Matrix n n ℂ} (hX : (z • X).IsSectorialIn α) (hY : (w • Y).IsSectorialIn α) :
    (X ⊙ Y).numericalRadius ≤
      (1 + Real.tan α) *
        min ((z • X).cartesianRe.numericalRadius * Y.numericalRadius)
          (X.numericalRadius * (w • Y).cartesianRe.numericalRadius) := by
  have htan : 0 ≤ 1 + Real.tan α :=
    add_nonneg zero_le_one (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le)
  have hle := IsSectorialIn.numericalRadius_hadamard_le_min_one_add_tan_smul_cartesianRe
    hα₀ hα hα₀ hα hz hw hX hY
  simpa only [mul_min_of_nonneg _ _ htan, mul_assoc] using hle

/-- Equal-angle tangent Hadamard bound for rotationally sectorial matrices: for
`0 ≤ α < Real.pi / 2`, `X.IsRotSectorial α`, and `Y.IsRotSectorial α`,
`(X ⊙ Y).numericalRadius ≤ (1 + Real.tan α) * X.numericalRadius * Y.numericalRadius`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_mul {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) {X Y : Matrix n n ℂ}
    (hX : X.IsRotSectorial α) (hY : Y.IsRotSectorial α) :
    (X ⊙ Y).numericalRadius ≤ (1 + Real.tan α) * X.numericalRadius * Y.numericalRadius := by
  simpa only [min_self] using
    IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_min_mul hα₀ hα hα₀ hα hX hY

/-- Strict refinement of Ando–Okubo's factor `2` via the tangent bound for `0 ≤ α < Real.pi / 4`:
for rotationally sectorial matrices of half-angle `α`,
`(X ⊙ Y).numericalRadius ≤ (1 + Real.tan α) * X.numericalRadius * Y.numericalRadius` and
`1 + Real.tan α < 2`. -/
theorem IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_and_lt_two_of_lt_pi_div_four
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 4) {X Y : Matrix n n ℂ}
    (hX : X.IsRotSectorial α) (hY : Y.IsRotSectorial α) :
    (X ⊙ Y).numericalRadius ≤ (1 + Real.tan α) * X.numericalRadius * Y.numericalRadius ∧
      1 + Real.tan α < 2 := by
  refine ⟨IsRotSectorial.numericalRadius_hadamard_le_one_add_tan_mul
    hα₀ (by linarith [Real.pi_pos]) hX hY, ?_⟩
  have htan_lt : Real.tan α < Real.tan (Real.pi / 4) :=
    Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα
  rw [Real.tan_pi_div_four] at htan_lt
  linarith

/-- Non-scalar invertible $2 \times 2$ separation witness showing that the unrotated
`X.cartesianRe` / `Y.cartesianRe` tangent min-bound fails for rotationally sectorial matrices:
`X = Matrix.diagonal ![2 * Complex.I, Complex.I]` and `Y = Matrix.diagonal ![2, 1]` are invertible,
with `X` non-scalar, rotationally sectorial in every angle `α ∈ [0, Real.pi / 2)`, and
`min ((1 + Real.tan α₁) * X.cartesianRe.numericalRadius * Y.numericalRadius)
((1 + Real.tan α₂) * X.numericalRadius * Y.cartesianRe.numericalRadius) = 0 < 4 ≤
(X ⊙ Y).numericalRadius`. -/
theorem exists_isRotSectorial_fin_two_unrotated_cartesianRe_hadamard_gt :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      (∀ c : ℂ, X ≠ c • 1) ∧ IsUnit X ∧ IsUnit Y ∧
      ∀ {α₁ α₂ : ℝ}, 0 ≤ α₁ → α₁ < Real.pi / 2 → 0 ≤ α₂ → α₂ < Real.pi / 2 →
        X.IsRotSectorial α₁ ∧ Y.IsRotSectorial α₂ ∧
        min ((1 + Real.tan α₁) * X.cartesianRe.numericalRadius * Y.numericalRadius)
          ((1 + Real.tan α₂) * X.numericalRadius * Y.cartesianRe.numericalRadius) <
          (X ⊙ Y).numericalRadius := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2 * Complex.I, Complex.I]
  let Y : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![2, 1]
  have hX_nonscalar : ∀ c : ℂ, X ≠ c • 1 := fun c hc ↦ by
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp only [X, diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00 h11
    have him := congrArg Complex.im (h00.trans h11.symm)
    norm_num at him
  have hX_unit : IsUnit X := by
    rw [isUnit_diagonal, Pi.isUnit_iff]
    intro i; fin_cases i <;> simp [Complex.I_ne_zero]
  have hY_unit : IsUnit Y := by
    rw [isUnit_diagonal, Pi.isUnit_iff]
    intro i; fin_cases i <;> simp
  have hY_sec {α : ℝ} (hα₀ : 0 ≤ α) (hα : α < Real.pi / 2) : Y.IsSectorialIn α := by
    rw [isSectorialIn_iff]
    intro w hw
    obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
    have hx_sq := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_two] at hx_sq
    have hquad :
        ⟪x, Y.toEuclideanLin x⟫_ℂ = ((2 * ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Y, PiLp.inner_apply, toLpLin_apply, mulVec_diagonal, RCLike.inner_apply,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [mul_assoc, RCLike.mul_conj, one_mul, RCLike.mul_conj, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_ofNat]
      norm_cast
    have hpos : 0 < 2 * ‖x.ofLp 0‖ ^ 2 + ‖x.ofLp 1‖ ^ 2 := by
      nlinarith [sq_nonneg ‖x.ofLp 0‖, sq_nonneg ‖x.ofLp 1‖]
    have htan : 0 ≤ Real.tan α := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₀ hα.le
    rw [Complex.mem_rightClosedSector_iff, hquad, Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨hpos, mul_nonneg htan hpos.le⟩
  have hnegIX : -Complex.I • X = Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [X, Y]
  have hX_re : X.cartesianRe = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hXY_rad : 4 ≤ (X ⊙ Y).numericalRadius := by
    have h00 : (X ⊙ Y) 0 0 = 4 * Complex.I := by simp [X, Y]; ring
    have hle := (X ⊙ Y).norm_diag_le_numericalRadius 0
    rw [h00, norm_mul, Complex.norm_I, mul_one] at hle
    norm_num at hle
    exact hle
  refine ⟨X, Y, hX_nonscalar, hX_unit, hY_unit, ?_⟩
  intro α₁ α₂ hα₁₀ hα₁ hα₂₀ hα₂
  refine ⟨isRotSectorial_iff.mpr ⟨-Complex.I, by simp, ?_⟩,
    (hY_sec hα₂₀ hα₂).isRotSectorial, ?_⟩
  · rw [hnegIX]
    exact hY_sec hα₁₀ hα₁
  · rw [hX_re, numericalRadius_zero, mul_zero, zero_mul]
    have hright_nn : 0 ≤ (1 + Real.tan α₂) * X.numericalRadius * Y.cartesianRe.numericalRadius :=
      mul_nonneg (mul_nonneg
        (add_nonneg zero_le_one (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hα₂₀ hα₂.le))
        X.numericalRadius_nonneg) Y.cartesianRe.numericalRadius_nonneg
    rw [min_eq_left hright_nn]
    linarith

end TangentBounds

end Papers.arxiv_2207_08721

end
