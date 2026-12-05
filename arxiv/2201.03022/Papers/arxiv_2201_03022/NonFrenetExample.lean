module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subaru Nomoto, Hiraku Nozawa, "Generalized
   Bishop frames on curves on E^4", arXiv:2201.03022 (v1), https://arxiv.org/abs/2201.03022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_03022.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A 2-Regular Curve in Euclidean 4-Space Without a Type F Frame

Construction and proof of Example 2.6 and Theorem 1.5 from Section 2 of
Nomoto–Nozawa (`arXiv:2201.03022v1`): an explicit unit-speed $2$-regular curve
$\gamma : \mathbb{R} \to \mathbb{R}^4$ whose unit tangent vector field
$\mathbb{T} : \mathbb{R} \to \mathbb{S}^3$ is obtained by inverse stereographic projection of
$(s, e^{-1/s}, 0)$ for $s > 0$, $(0, 0, 0, -1)$ at $s = 0$, and $(s, 0, e^{1/s})$ for $s < 0$,
and proof that $\gamma$ admits no generalized Bishop frame of Type F.

## Main declarations

- `Papers.arxiv_2201_03022.nonTypeFExampleTangent`: the smooth unit tangent vector field
  $\mathbb{T} : \mathbb{R} \to \mathbb{R}^4$.
- `Papers.arxiv_2201_03022.nonTypeFExampleCurve`: the unit-speed integral curve
  $\gamma(s) = \int_0^s \mathbb{T}(u)\,du$.
- `Papers.arxiv_2201_03022.isArcLengthCurve_nonTypeFExampleCurve`,
  `Papers.arxiv_2201_03022.isTwoRegularCurve_nonTypeFExampleCurve`.
- `Papers.arxiv_2201_03022.exists_pos_linearDependent_nonTypeFExampleTangent`: witnesses
  $s \in (1/4, 1)$ where $\mathbb{T}(s), \mathbb{T}'(s), \mathbb{T}''(s)$ are linearly dependent.
- `Papers.arxiv_2201_03022.not_admitsTypeFFrame_nonTypeFExampleCurve`: proof that
  `nonTypeFExampleCurve` admits no generalized Bishop frame of Type F.
- `Papers.arxiv_2201_03022.exists_twoRegularCurve_not_admitsTypeF`: existence of a $2$-regular
  curve in $\mathbb{R}^4$ admitting no Type F frame (Theorem 1.5, ).

## Source correspondence

- Example 2.6 & Theorem 1.5 (, lines 283–285 and 578–594):
  `nonTypeFExampleTangent`, `nonTypeFExampleCurve`, `isArcLengthCurve_nonTypeFExampleCurve`,
  `isTwoRegularCurve_nonTypeFExampleCurve`, `not_admitsTypeFFrame_nonTypeFExampleCurve`,
  `exists_twoRegularCurve_not_admitsTypeF`, `exists_pos_linearDependent_nonTypeFExampleTangent`.

## Formalization Notes

In the proof of Example 2.6 (`arXiv:2201.03022v1`, `main.tex` line 590), the remark that the
curvature and torsion of the Frenet frame of $\gamma$ do not vanish on $\mathbb{R}_{>0}$ does not
hold on all of $(0, \infty)$: the determinant of $(\mathbb{T}, \mathbb{T}', \mathbb{T}'')$ in
coordinates $(0, 1, 3)$ is strictly negative on $(0, 1/4]$ and strictly positive at $s = 1$, so
$\mathbb{T}(s), \mathbb{T}'(s), \mathbb{T}''(s)$ become linearly dependent at some
$s \in (1/4, 1)$ (`exists_pos_linearDependent_nonTypeFExampleTangent`). Restricting the
nonvanishing step to $(0, 1/4)$ suffices by continuity at $s = 0$ to complete the proof of
Example 2.6 and Theorem 1.5.
-/

public section

open InnerProductGeometry Matrix Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2201_03022

section ExampleNoF

private lemma hasDerivAt_euclidean_coord4 {f : ℝ → EuclideanSpace ℝ (Fin 4)}
    {v : EuclideanSpace ℝ (Fin 4)} {s : ℝ} :
    HasDerivAt f v s ↔ ∀ j : Fin 4, HasDerivAt (fun t ↦ (f t).ofLp j) (v.ofLp j) s := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  refine forall_congr' fun j ↦ ?_
  have hclm : PiLp.proj 2 (fun _ : Fin 4 ↦ ℝ) j ∘L
      ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.toSpanSingleton ℝ (v.ofLp j) := by ext; simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]

private lemma hasDerivAt_expNegInvGlue_pos4 {t : ℝ} (ht : 0 < t) :
    HasDerivAt expNegInvGlue (t⁻¹ ^ 2 * expNegInvGlue t) t := by
  have hev : expNegInvGlue =ᶠ[𝓝 t] fun r ↦ Real.exp (-r⁻¹) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun r hr ↦ by
      simp [expNegInvGlue, not_le.mpr hr]
  have hd : HasDerivAt (fun r : ℝ ↦ Real.exp (-r⁻¹)) (t⁻¹ ^ 2 * expNegInvGlue t) t := by
    refine ((hasDerivAt_inv ht.ne').fun_neg.exp).congr_deriv ?_
    simp only [expNegInvGlue, not_le.mpr ht, ↓reduceIte]
    field_simp [ht.ne']
  exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_expNegInvGlue_deriv_pos4 {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r ↦ r⁻¹ ^ 2 * expNegInvGlue r)
      (t⁻¹ ^ 4 * (1 - 2 * t) * expNegInvGlue t) t := by
  have hd1 : HasDerivAt (fun r : ℝ ↦ r⁻¹ ^ 2) (-2 * t⁻¹ ^ 3) t := by
    refine ((hasDerivAt_inv ht.ne').fun_pow 2).congr_deriv ?_
    push_cast; field_simp [ht.ne']
  refine (hd1.fun_mul (hasDerivAt_expNegInvGlue_pos4 ht)).congr_deriv ?_
  field_simp [ht.ne']; ring

/-- Smooth unit tangent vector field $\mathbb{T}(s) \in \mathbb{S}^3 \subset \mathbb{R}^4$ given by
inverse stereographic projection of $(s, e^{-1/s}, 0)$ for $s > 0$, $(0, 0, 0, -1)$ for $s = 0$,
and $(s, 0, e^{1/s})$ for $s < 0$. -/
noncomputable def nonTypeFExampleTangent (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let y := expNegInvGlue s
  let z := expNegInvGlue (-s)
  let d := s ^ 2 + y ^ 2 + z ^ 2 + 1
  toLp 2 ![2 * s / d, 2 * y / d, 2 * z / d, (s ^ 2 + y ^ 2 + z ^ 2 - 1) / d]

/-- Definitional expansion of `nonTypeFExampleTangent`. -/
lemma nonTypeFExampleTangent_def (s : ℝ) :
    nonTypeFExampleTangent s =
      let y := expNegInvGlue s
      let z := expNegInvGlue (-s)
      let d := s ^ 2 + y ^ 2 + z ^ 2 + 1
      toLp 2 ![2 * s / d, 2 * y / d, 2 * z / d, (s ^ 2 + y ^ 2 + z ^ 2 - 1) / d] := by
  rfl

private lemma nonTypeFExampleTangent_denom_pos (s : ℝ) :
    0 < s ^ 2 + expNegInvGlue s ^ 2 + expNegInvGlue (-s) ^ 2 + 1 := by positivity

private lemma norm_nonTypeFExampleTangent (s : ℝ) : ‖nonTypeFExampleTangent s‖ = 1 := by
  have hd : (s ^ 2 + expNegInvGlue s ^ 2 + expNegInvGlue (-s) ^ 2 + 1) ≠ 0 :=
    (nonTypeFExampleTangent_denom_pos s).ne'
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [nonTypeFExampleTangent_def, star_trivial, dotProduct, Fin.sum_univ_four, ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  field_simp [hd]; ring

private lemma contDiff_nonTypeFExampleTangent : ContDiff ℝ ∞ nonTypeFExampleTangent := by
  have hy : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hz : ContDiff ℝ ∞ (fun s ↦ expNegInvGlue (-s)) := hy.comp contDiff_neg
  have hd : ContDiff ℝ ∞ (fun s ↦ s ^ 2 + expNegInvGlue s ^ 2 +
      expNegInvGlue (-s) ^ 2 + 1) :=
    (((contDiff_id.pow 2).add (hy.pow 2)).add (hz.pow 2)).add contDiff_const
  have hd_ne : ∀ s, (s ^ 2 + expNegInvGlue s ^ 2 + expNegInvGlue (-s) ^ 2 + 1) ≠ 0 :=
    fun s ↦ (nonTypeFExampleTangent_denom_pos s).ne'
  refine contDiff_euclidean.mpr fun j ↦ ?_
  fin_cases j
  · simpa [nonTypeFExampleTangent_def, Pi.div_def] using
      (contDiff_const.mul contDiff_id).div hd hd_ne
  · simpa [nonTypeFExampleTangent_def, Pi.div_def] using (contDiff_const.mul hy).div hd hd_ne
  · simpa [nonTypeFExampleTangent_def, Pi.div_def] using (contDiff_const.mul hz).div hd hd_ne
  · simpa [nonTypeFExampleTangent_def, Pi.div_def] using
      ((((contDiff_id.pow 2).add (hy.pow 2)).add (hz.pow 2)).sub contDiff_const).div hd hd_ne

/-- Unit-speed curve $\gamma(s) = \int_0^s \mathbb{T}(u)\,du$ in $\mathbb{R}^4$ with tangent vector
field `nonTypeFExampleTangent`. -/
noncomputable def nonTypeFExampleCurve (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  ∫ u in (0 : ℝ)..s, nonTypeFExampleTangent u

/-- Definitional expansion of `nonTypeFExampleCurve`. -/
lemma nonTypeFExampleCurve_def (s : ℝ) :
    nonTypeFExampleCurve s = ∫ u in (0 : ℝ)..s, nonTypeFExampleTangent u := by
  rfl

private lemma hasDerivAt_nonTypeFExampleCurve (s : ℝ) :
    HasDerivAt nonTypeFExampleCurve (nonTypeFExampleTangent s) s :=
  (contDiff_nonTypeFExampleTangent.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

/-- The curve `nonTypeFExampleCurve` is unit-speed on `ℝ`. -/
theorem isArcLengthCurve_nonTypeFExampleCurve : IsArcLengthCurve nonTypeFExampleCurve := by
  refine isArcLengthCurve_iff.mpr ⟨contDiff_infty_iff_deriv.mpr
    ⟨fun s ↦ (hasDerivAt_nonTypeFExampleCurve s).differentiableAt, ?_⟩, fun s ↦ ?_⟩
  · rw [show deriv nonTypeFExampleCurve = nonTypeFExampleTangent from
      funext fun s ↦ (hasDerivAt_nonTypeFExampleCurve s).deriv]
    exact contDiff_nonTypeFExampleTangent
  · rw [(hasDerivAt_nonTypeFExampleCurve s).deriv, norm_nonTypeFExampleTangent]

/-- The curve `nonTypeFExampleCurve` is $2$-regular on `ℝ`. -/
theorem isTwoRegularCurve_nonTypeFExampleCurve : IsTwoRegularCurve nonTypeFExampleCurve := by
  rw [isTwoRegularCurve_def, isTwoRegularCurveOn_of_isArcLengthCurveOn_iff isOpen_univ
    isArcLengthCurve_nonTypeFExampleCurve]
  intro s _ h0
  have hderiv_eq : deriv nonTypeFExampleCurve = nonTypeFExampleTangent :=
    funext fun u ↦ (hasDerivAt_nonTypeFExampleCurve u).deriv
  rw [hderiv_eq] at h0
  have hd : HasDerivAt nonTypeFExampleTangent 0 s :=
    h0 ▸ (contDiff_nonTypeFExampleTangent.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd0 : HasDerivAt (fun u ↦ (nonTypeFExampleTangent u).ofLp 0) 0 s :=
    hasDerivAt_euclidean_coord4.mp hd 0
  have hd3 : HasDerivAt (fun u ↦ (nonTypeFExampleTangent u).ofLp 3) 0 s :=
    hasDerivAt_euclidean_coord4.mp hd 3
  have hrel : ∀ u, (nonTypeFExampleTangent u).ofLp 0 =
      u * (1 - (nonTypeFExampleTangent u).ofLp 3) := fun u ↦ by
    have hden : (u ^ 2 + expNegInvGlue u ^ 2 + expNegInvGlue (-u) ^ 2 + 1) ≠ 0 :=
      (nonTypeFExampleTangent_denom_pos u).ne'
    simp only [nonTypeFExampleTangent_def, ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden]; ring
  have hd_prod : HasDerivAt (fun u ↦ u * (1 - (nonTypeFExampleTangent u).ofLp 3))
      (1 * (1 - (nonTypeFExampleTangent s).ofLp 3) + s * (0 - 0)) s :=
    (hasDerivAt_id' s).fun_mul ((hasDerivAt_const s (1 : ℝ)).fun_sub hd3)
  have heq_deriv := hd0.unique (hd_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall hrel))
  have hden : (s ^ 2 + expNegInvGlue s ^ 2 + expNegInvGlue (-s) ^ 2 + 1) ≠ 0 :=
    (nonTypeFExampleTangent_denom_pos s).ne'
  have hval : 1 - (nonTypeFExampleTangent s).ofLp 3 =
      2 / (s ^ 2 + expNegInvGlue s ^ 2 + expNegInvGlue (-s) ^ 2 + 1) := by
    simp only [nonTypeFExampleTangent_def, ofLp_toLp, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden]; ring
  rw [one_mul, sub_self, mul_zero, add_zero, hval] at heq_deriv
  have hpos := nonTypeFExampleTangent_denom_pos s
  have : (0 : ℝ) < 2 / (s ^ 2 + expNegInvGlue s ^ 2 + expNegInvGlue (-s) ^ 2 + 1) := by
    positivity
  linarith

private noncomputable def nonTypeF_u (s : ℝ) : ℝ :=
  2 / (s ^ 2 + expNegInvGlue s ^ 2 + 1)

private noncomputable def nonTypeF_u' (s : ℝ) : ℝ :=
  -nonTypeF_u s ^ 2 * (s + expNegInvGlue s * (s⁻¹ ^ 2 * expNegInvGlue s))

private noncomputable def nonTypeF_u'' (s : ℝ) : ℝ :=
  2 * nonTypeF_u s ^ 3 * (s + expNegInvGlue s * (s⁻¹ ^ 2 * expNegInvGlue s)) ^ 2 -
    nonTypeF_u s ^ 2 * (1 + (s⁻¹ ^ 2 * expNegInvGlue s) ^ 2 +
      expNegInvGlue s * (s⁻¹ ^ 4 * (1 - 2 * s) * expNegInvGlue s))

private noncomputable def nonTypeFMatrix3 (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let T := nonTypeFExampleTangent s
  let T' := deriv nonTypeFExampleTangent s
  let T'' := deriv (deriv nonTypeFExampleTangent) s
  Matrix.of ![![T.ofLp 0, T.ofLp 1, T.ofLp 3],
    ![T'.ofLp 0, T'.ofLp 1, T'.ofLp 3],
    ![T''.ofLp 0, T''.ofLp 1, T''.ofLp 3]]

private lemma hasDerivAt_nonTypeF_u {s : ℝ} (hs : 0 < s) :
    HasDerivAt nonTypeF_u (nonTypeF_u' s) s := by
  have hden_pos : 0 < s ^ 2 + expNegInvGlue s ^ 2 + 1 := by positivity
  have hd_den : HasDerivAt (fun t ↦ t ^ 2 + expNegInvGlue t ^ 2 + 1)
      (2 * s + 2 * expNegInvGlue s * (s⁻¹ ^ 2 * expNegInvGlue s)) s := by
    have h1 := ((hasDerivAt_id' s).fun_pow 2).fun_add
      ((hasDerivAt_expNegInvGlue_pos4 hs).fun_pow 2) |>.add_const 1
    refine h1.congr_deriv ?_; push_cast; ring
  refine ((hasDerivAt_const s (2 : ℝ)).fun_div hd_den hden_pos.ne').congr_deriv ?_
  dsimp only [nonTypeF_u', nonTypeF_u]; field_simp [hden_pos.ne']; ring

private lemma hasDerivAt_nonTypeF_u' {s : ℝ} (hs : 0 < s) :
    HasDerivAt nonTypeF_u' (nonTypeF_u'' s) s := by
  have hd_a : HasDerivAt (fun t ↦ -nonTypeF_u t ^ 2)
      (-(2 * nonTypeF_u s * nonTypeF_u' s)) s := by
    refine ((hasDerivAt_nonTypeF_u hs).fun_pow 2).fun_neg.congr_deriv ?_
    push_cast; ring
  have hd_b : HasDerivAt (fun t ↦ t + expNegInvGlue t * (t⁻¹ ^ 2 * expNegInvGlue t))
      (1 + (s⁻¹ ^ 2 * expNegInvGlue s) * (s⁻¹ ^ 2 * expNegInvGlue s) +
        expNegInvGlue s * (s⁻¹ ^ 4 * (1 - 2 * s) * expNegInvGlue s)) s := by
    refine ((hasDerivAt_id' s).fun_add ((hasDerivAt_expNegInvGlue_pos4 hs).fun_mul
      (hasDerivAt_expNegInvGlue_deriv_pos4 hs))).congr_deriv ?_
    ring
  refine (hd_a.fun_mul hd_b).congr_deriv ?_
  dsimp only [nonTypeF_u'', nonTypeF_u']; ring

private lemma nonTypeFExampleTangent_coord_pos {s : ℝ} (hs : 0 < s) :
    (nonTypeFExampleTangent s).ofLp 0 = s * nonTypeF_u s ∧
    (nonTypeFExampleTangent s).ofLp 1 = expNegInvGlue s * nonTypeF_u s ∧
    (nonTypeFExampleTangent s).ofLp 2 = 0 ∧
    (nonTypeFExampleTangent s).ofLp 3 = 1 - nonTypeF_u s := by
  have hden : s ^ 2 + expNegInvGlue s ^ 2 + 1 ≠ 0 := by positivity
  have hz0 : expNegInvGlue (-s) = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
  simp only [nonTypeFExampleTangent_def, nonTypeF_u, hz0, ofLp_toLp, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hden]; ring
  · field_simp [hden]; ring
  · simp
  · field_simp [hden]; ring

private lemma deriv_nonTypeFExampleTangent_coord_pos {s : ℝ} (hs : 0 < s) :
    (deriv nonTypeFExampleTangent s).ofLp 0 = nonTypeF_u s + s * nonTypeF_u' s ∧
    (deriv nonTypeFExampleTangent s).ofLp 1 =
      (s⁻¹ ^ 2 * expNegInvGlue s) * nonTypeF_u s + expNegInvGlue s * nonTypeF_u' s ∧
    (deriv nonTypeFExampleTangent s).ofLp 2 = 0 ∧
    (deriv nonTypeFExampleTangent s).ofLp 3 = -nonTypeF_u' s := by
  have hTd := (contDiff_nonTypeFExampleTangent.differentiable (by simp)).differentiableAt.hasDerivAt
    (x := s)
  have hev0 : (fun t ↦ (nonTypeFExampleTangent t).ofLp 0) =ᶠ[𝓝 s] fun t ↦ t * nonTypeF_u t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦ (nonTypeFExampleTangent_coord_pos ht).1
  have hev1 : (fun t ↦ (nonTypeFExampleTangent t).ofLp 1) =ᶠ[𝓝 s]
      fun t ↦ expNegInvGlue t * nonTypeF_u t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦ (nonTypeFExampleTangent_coord_pos ht).2.1
  have hev2 : (fun t ↦ (nonTypeFExampleTangent t).ofLp 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦
      (nonTypeFExampleTangent_coord_pos ht).2.2.1
  have hev3 : (fun t ↦ (nonTypeFExampleTangent t).ofLp 3) =ᶠ[𝓝 s] fun t ↦ 1 - nonTypeF_u t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦
      (nonTypeFExampleTangent_coord_pos ht).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_euclidean_coord4.mp hTd 0).unique
      ((((hasDerivAt_id' s).fun_mul (hasDerivAt_nonTypeF_u hs)).congr_deriv
        (by ring)).congr_of_eventuallyEq hev0)
  · exact (hasDerivAt_euclidean_coord4.mp hTd 1).unique
      ((((hasDerivAt_expNegInvGlue_pos4 hs).fun_mul (hasDerivAt_nonTypeF_u hs)).congr_deriv
        (by ring)).congr_of_eventuallyEq hev1)
  · exact (hasDerivAt_euclidean_coord4.mp hTd 2).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev2)
  · exact (hasDerivAt_euclidean_coord4.mp hTd 3).unique
      ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_nonTypeF_u hs)).congr_deriv
        (by ring)).congr_of_eventuallyEq hev3)

private lemma deriv_deriv_nonTypeFExampleTangent_coord_pos {s : ℝ} (hs : 0 < s) :
    (deriv (deriv nonTypeFExampleTangent) s).ofLp 0 = 2 * nonTypeF_u' s + s * nonTypeF_u'' s ∧
    (deriv (deriv nonTypeFExampleTangent) s).ofLp 1 =
      (s⁻¹ ^ 4 * (1 - 2 * s) * expNegInvGlue s) * nonTypeF_u s +
        2 * (s⁻¹ ^ 2 * expNegInvGlue s) * nonTypeF_u' s + expNegInvGlue s * nonTypeF_u'' s ∧
    (deriv (deriv nonTypeFExampleTangent) s).ofLp 2 = 0 ∧
    (deriv (deriv nonTypeFExampleTangent) s).ofLp 3 = -nonTypeF_u'' s := by
  have hT''_d := ((contDiff_infty_iff_deriv.mp contDiff_nonTypeFExampleTangent).2.differentiable
    (by simp)).differentiableAt.hasDerivAt (x := s)
  have hev0 : (fun t ↦ (deriv nonTypeFExampleTangent t).ofLp 0) =ᶠ[𝓝 s]
      fun t ↦ nonTypeF_u t + t * nonTypeF_u' t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦
      (deriv_nonTypeFExampleTangent_coord_pos ht).1
  have hev1 : (fun t ↦ (deriv nonTypeFExampleTangent t).ofLp 1) =ᶠ[𝓝 s]
      fun t ↦ (t⁻¹ ^ 2 * expNegInvGlue t) * nonTypeF_u t + expNegInvGlue t * nonTypeF_u' t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦
      (deriv_nonTypeFExampleTangent_coord_pos ht).2.1
  have hev2 : (fun t ↦ (deriv nonTypeFExampleTangent t).ofLp 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦
      (deriv_nonTypeFExampleTangent_coord_pos ht).2.2.1
  have hev3 : (fun t ↦ (deriv nonTypeFExampleTangent t).ofLp 3) =ᶠ[𝓝 s] fun t ↦ -nonTypeF_u' t :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun t ht ↦
      (deriv_nonTypeFExampleTangent_coord_pos ht).2.2.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hasDerivAt_euclidean_coord4.mp hT''_d 0).unique
      ((((hasDerivAt_nonTypeF_u hs).fun_add
        ((hasDerivAt_id' s).fun_mul (hasDerivAt_nonTypeF_u' hs))).congr_deriv
        (by ring)).congr_of_eventuallyEq hev0)
  · exact (hasDerivAt_euclidean_coord4.mp hT''_d 1).unique
      (((((hasDerivAt_expNegInvGlue_deriv_pos4 hs).fun_mul (hasDerivAt_nonTypeF_u hs)).fun_add
        ((hasDerivAt_expNegInvGlue_pos4 hs).fun_mul (hasDerivAt_nonTypeF_u' hs))).congr_deriv
        (by ring)).congr_of_eventuallyEq hev1)
  · exact (hasDerivAt_euclidean_coord4.mp hT''_d 2).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev2)
  · exact (hasDerivAt_euclidean_coord4.mp hT''_d 3).unique
      ((hasDerivAt_nonTypeF_u' hs).fun_neg.congr_of_eventuallyEq hev3)

private lemma det_stereo3 {s y y' y'' : ℝ} :
    let u := 2 / (s ^ 2 + y ^ 2 + 1)
    let u' := -u ^ 2 * (s + y * y')
    let u'' := 2 * u ^ 3 * (s + y * y') ^ 2 - u ^ 2 * (1 + y' ^ 2 + y * y'')
    (Matrix.of ![![s * u, y * u, 1 - u],
      ![u + s * u', y' * u + y * u', -u'],
      ![2 * u' + s * u'', y'' * u + 2 * y' * u' + y * u'', -u'']]).det =
      u ^ 2 * (-y'' + u * (1 + y' ^ 2) * (s * y' - y)) := by
  intro u u' u''
  have hden : s ^ 2 + y ^ 2 + 1 ≠ 0 := by positivity
  have hu_rel : u * (s ^ 2 + y ^ 2 + 1) = 2 := by
    dsimp only [u]; field_simp [hden]
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  dsimp only [u'', u']
  linear_combination -(u ^ 2 * y'') * hu_rel

private lemma nonTypeFMatrix3_det_pos {s : ℝ} (hs : 0 < s) :
    (nonTypeFMatrix3 s).det =
      nonTypeF_u s ^ 2 * (-(s⁻¹ ^ 4 * (1 - 2 * s) * expNegInvGlue s) +
        nonTypeF_u s * (1 + (s⁻¹ ^ 2 * expNegInvGlue s) ^ 2) *
          (s * (s⁻¹ ^ 2 * expNegInvGlue s) - expNegInvGlue s)) := by
  obtain ⟨h0, h1, _, h3⟩ := nonTypeFExampleTangent_coord_pos hs
  obtain ⟨h'0, h'1, _, h'3⟩ := deriv_nonTypeFExampleTangent_coord_pos hs
  obtain ⟨h''0, h''1, _, h''3⟩ := deriv_deriv_nonTypeFExampleTangent_coord_pos hs
  have hmat : nonTypeFMatrix3 s =
      Matrix.of ![![s * nonTypeF_u s, expNegInvGlue s * nonTypeF_u s, 1 - nonTypeF_u s],
        ![nonTypeF_u s + s * nonTypeF_u' s,
          (s⁻¹ ^ 2 * expNegInvGlue s) * nonTypeF_u s + expNegInvGlue s * nonTypeF_u' s,
          -nonTypeF_u' s],
        ![2 * nonTypeF_u' s + s * nonTypeF_u'' s,
          (s⁻¹ ^ 4 * (1 - 2 * s) * expNegInvGlue s) * nonTypeF_u s +
            2 * (s⁻¹ ^ 2 * expNegInvGlue s) * nonTypeF_u' s + expNegInvGlue s * nonTypeF_u'' s,
          -nonTypeF_u'' s]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [nonTypeFMatrix3, h0, h1, h3, h'0, h'1, h'3, h''0, h''1, h''3]
  rw [hmat]
  exact det_stereo3 (s := s) (y := expNegInvGlue s) (y' := s⁻¹ ^ 2 * expNegInvGlue s)
    (y'' := s⁻¹ ^ 4 * (1 - 2 * s) * expNegInvGlue s)

private lemma nonTypeFMatrix3_det_neg_of_mem_Ioc {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1 / 4)) :
    (nonTypeFMatrix3 s).det < 0 := by
  have hs_pos : 0 < s := hs.1
  have hs_le : s ≤ 1 / 4 := hs.2
  rw [nonTypeFMatrix3_det_pos hs_pos]
  set y := expNegInvGlue s
  set u := nonTypeF_u s
  have hy_pos : 0 < y := expNegInvGlue.pos_of_pos hs_pos
  have hu_pos : 0 < u := by dsimp only [u, nonTypeF_u]; positivity
  have hu_le2 : u ≤ 2 := by
    dsimp only [u, nonTypeF_u]
    have hden : 1 ≤ s ^ 2 + y ^ 2 + 1 := by nlinarith [sq_nonneg s, sq_nonneg y]
    exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hinv_ge4 : 4 ≤ s⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hs_pos]; linarith
  have hexp_ge : s⁻¹ ^ 2 / 2 ≤ Real.exp s⁻¹ := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ s⁻¹) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at h
    linarith
  have hy'_le2 : s⁻¹ ^ 2 * y ≤ 2 := by
    have hy_eq : y = (Real.exp s⁻¹)⁻¹ := by
      simp [y, expNegInvGlue, not_le.mpr hs_pos, Real.exp_neg]
    rw [hy_eq, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hy'_nonneg : 0 ≤ s⁻¹ ^ 2 * y := by positivity
  have hsq_le5 : 1 + (s⁻¹ ^ 2 * y) ^ 2 ≤ 5 := by nlinarith
  have hdiff_eq : s * (s⁻¹ ^ 2 * y) - y = (s⁻¹ - 1) * y := by
    field_simp [hs_pos.ne']
  have hdiff_nonneg : 0 ≤ s * (s⁻¹ ^ 2 * y) - y := by rw [hdiff_eq]; nlinarith
  have hdiff_le : s * (s⁻¹ ^ 2 * y) - y ≤ s⁻¹ * y := by rw [hdiff_eq]; linarith
  have hterm_le : u * (1 + (s⁻¹ ^ 2 * y) ^ 2) * (s * (s⁻¹ ^ 2 * y) - y) ≤ 10 * (s⁻¹ * y) := by
    have h1 : u * (1 + (s⁻¹ ^ 2 * y) ^ 2) ≤ 10 := by nlinarith
    nlinarith
  have hy''_ge : 32 * (s⁻¹ * y) ≤ s⁻¹ ^ 4 * (1 - 2 * s) * y := by
    have hpow : 64 * s⁻¹ ≤ s⁻¹ ^ 4 := by
      have h3 : 64 ≤ s⁻¹ ^ 3 := by nlinarith [sq_nonneg s⁻¹]
      have h4 : s⁻¹ ^ 4 = s⁻¹ ^ 3 * s⁻¹ := by ring
      rw [h4]; nlinarith
    have h12 : (1 / 2 : ℝ) ≤ 1 - 2 * s := by linarith
    have hmul : 32 * s⁻¹ ≤ s⁻¹ ^ 4 * (1 - 2 * s) := by nlinarith
    nlinarith
  have hinner_neg : -(s⁻¹ ^ 4 * (1 - 2 * s) * y) +
      u * (1 + (s⁻¹ ^ 2 * y) ^ 2) * (s * (s⁻¹ ^ 2 * y) - y) < 0 := by
    have hsy_pos : 0 < s⁻¹ * y := by positivity
    linarith
  exact mul_neg_of_pos_of_neg (pow_pos hu_pos 2) hinner_neg

private lemma nonTypeFMatrix3_det_one_pos : 0 < (nonTypeFMatrix3 1).det := by
  rw [nonTypeFMatrix3_det_pos zero_lt_one]
  have hy_pos : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos zero_lt_one
  have hu_pos : 0 < nonTypeF_u 1 := by dsimp only [nonTypeF_u]; positivity
  have hsimp : -((1 : ℝ)⁻¹ ^ 4 * (1 - 2 * 1) * expNegInvGlue 1) +
      nonTypeF_u 1 * (1 + ((1 : ℝ)⁻¹ ^ 2 * expNegInvGlue 1) ^ 2) *
        (1 * ((1 : ℝ)⁻¹ ^ 2 * expNegInvGlue 1) - expNegInvGlue 1) = expNegInvGlue 1 := by
    norm_num
  rw [hsimp]
  exact mul_pos (pow_pos hu_pos 2) hy_pos

/-- There exists $s \in (1/4, 1)$ at which $\mathbb{T}(s)$, $\mathbb{T}'(s)$, and
$\mathbb{T}''(s)$ are linearly dependent in $\mathbb{R}^4$, so the Frenet torsion of
`nonTypeFExampleCurve` cannot remain nonvanishing on all of $(0, \infty)$. -/
theorem exists_pos_linearDependent_nonTypeFExampleTangent :
    ∃ s ∈ Ioo (1 / 4 : ℝ) 1, ¬ LinearIndependent ℝ
      ![nonTypeFExampleTangent s, deriv nonTypeFExampleTangent s,
        deriv (deriv nonTypeFExampleTangent) s] := by
  have hT_cont : Continuous nonTypeFExampleTangent := contDiff_nonTypeFExampleTangent.continuous
  have hT'_cont : Continuous (deriv nonTypeFExampleTangent) :=
    (contDiff_infty_iff_deriv.mp contDiff_nonTypeFExampleTangent).2.continuous
  have hT''_cont : Continuous (deriv (deriv nonTypeFExampleTangent)) :=
    (contDiff_infty_iff_deriv.mp
      (contDiff_infty_iff_deriv.mp contDiff_nonTypeFExampleTangent).2).2.continuous
  have hc : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 4)}, Continuous f →
      ∀ j : Fin 4, Continuous (fun s ↦ (f s).ofLp j) := fun hf j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp hf
  have hdet_cont : Continuous (fun s ↦ (nonTypeFMatrix3 s).det) := by
    have hfun : (fun s ↦ (nonTypeFMatrix3 s).det) = fun s ↦
        (nonTypeFExampleTangent s).ofLp 0 * (deriv nonTypeFExampleTangent s).ofLp 1 *
          (deriv (deriv nonTypeFExampleTangent) s).ofLp 3 -
        (nonTypeFExampleTangent s).ofLp 0 * (deriv nonTypeFExampleTangent s).ofLp 3 *
          (deriv (deriv nonTypeFExampleTangent) s).ofLp 1 -
        (nonTypeFExampleTangent s).ofLp 1 * (deriv nonTypeFExampleTangent s).ofLp 0 *
          (deriv (deriv nonTypeFExampleTangent) s).ofLp 3 +
        (nonTypeFExampleTangent s).ofLp 1 * (deriv nonTypeFExampleTangent s).ofLp 3 *
          (deriv (deriv nonTypeFExampleTangent) s).ofLp 0 +
        (nonTypeFExampleTangent s).ofLp 3 * (deriv nonTypeFExampleTangent s).ofLp 0 *
          (deriv (deriv nonTypeFExampleTangent) s).ofLp 1 -
        (nonTypeFExampleTangent s).ofLp 3 * (deriv nonTypeFExampleTangent s).ofLp 1 *
          (deriv (deriv nonTypeFExampleTangent) s).ofLp 0 := by
      ext s; rw [nonTypeFMatrix3, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    rw [hfun]
    have h0 := hc hT_cont 0; have h1 := hc hT_cont 1; have h3 := hc hT_cont 3
    have h'0 := hc hT'_cont 0; have h'1 := hc hT'_cont 1; have h'3 := hc hT'_cont 3
    have h''0 := hc hT''_cont 0; have h''1 := hc hT''_cont 1; have h''3 := hc hT''_cont 3
    fun_prop
  have hneg : (nonTypeFMatrix3 (1 / 4)).det < 0 :=
    nonTypeFMatrix3_det_neg_of_mem_Ioc ⟨by norm_num, le_rfl⟩
  have hpos : 0 < (nonTypeFMatrix3 1).det := nonTypeFMatrix3_det_one_pos
  obtain ⟨s, hs_mem, hs_det⟩ :=
    intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 1) hdet_cont.continuousOn
      ⟨hneg.le, hpos.le⟩
  have hs_ioo : s ∈ Ioo (1 / 4 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hs_mem.1 fun h ↦ hneg.ne (h ▸ hs_det),
      lt_of_le_of_ne hs_mem.2 fun h ↦ hpos.ne' (h ▸ hs_det)⟩
  have hs_pos : 0 < s := by linarith [hs_ioo.1]
  have hdetT : (nonTypeFMatrix3 s)ᵀ.det = 0 := by rw [Matrix.det_transpose]; exact hs_det
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT
  refine ⟨s, hs_ioo, fun hli ↦ hc_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c ?_ i)⟩
  have h2_0 := (nonTypeFExampleTangent_coord_pos hs_pos).2.2.1
  have h2_1 := (deriv_nonTypeFExampleTangent_coord_pos hs_pos).2.2.1
  have h2_2 := (deriv_deriv_nonTypeFExampleTangent_coord_pos hs_pos).2.2.1
  ext j
  fin_cases j
  · have h := congrFun hc_mul 0
    simpa [nonTypeFMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h
  · have h := congrFun hc_mul 1
    simpa [nonTypeFMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h
  · simp [Fin.sum_univ_three, h2_0, h2_1, h2_2]
  · have h := congrFun hc_mul 2
    simpa [nonTypeFMatrix3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using h

private lemma nonTypeF_pos_frame_coord2_zero
    {Z : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {f₁ f₂ f₃ : ℝ → ℝ}
    (hStd : IsStdTypeFFrame nonTypeFExampleCurve Z f₁ f₂ f₃) :
    (frameRow (Z 0) 0).ofLp 2 = 0 ∧ (frameRow (Z 0) 1).ofLp 2 = 0 ∧
      (frameRow (Z 0) 2).ofLp 2 = 0 := by
  have harc := isArcLengthCurve_nonTypeFExampleCurve
  have h2reg := isTwoRegularCurve_nonTypeFExampleCurve
  have hrow0 : ∀ s, frameRow (Z s) 0 = nonTypeFExampleTangent s := fun s ↦ by
    rw [hStd.1.2.2 s (mem_univ s), curveTangent_eq_deriv_of_isArcLengthCurveOn harc (mem_univ s),
      (hasDerivAt_nonTypeFExampleCurve s).deriv]
  have hT'_eq : ∀ s, deriv nonTypeFExampleTangent s = f₁ s • frameRow (Z s) 1 := fun s ↦ by
    have h1 := deriv_curveTangent_eq_frameRow_mul isOpen_univ hStd.1 hStd.2.2.2.2 (mem_univ s)
    have hct : curveTangent nonTypeFExampleCurve = nonTypeFExampleTangent := funext fun r ↦ by
      rw [curveTangent_eq_deriv_of_isArcLengthCurveOn harc (mem_univ r),
        (hasDerivAt_nonTypeFExampleCurve r).deriv]
    rw [hct] at h1; rw [h1]; ext j; simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hf₁_ne : ∀ s, f₁ s ≠ 0 := fun s hf0 ↦ by
    have h0 : deriv nonTypeFExampleTangent s = 0 := by rw [hT'_eq s, hf0, zero_smul]
    have hreg := (isTwoRegularCurve_iff.mp h2reg).2.2 s
    have hct : curveTangent nonTypeFExampleCurve = nonTypeFExampleTangent := funext fun r ↦ by
      rw [curveTangent_eq_deriv_of_isArcLengthCurveOn harc (mem_univ r),
        (hasDerivAt_nonTypeFExampleCurve r).deriv]
    rw [hct] at hreg; exact hreg h0
  have hF₁'_eq : ∀ s, deriv (fun r ↦ frameRow (Z r) 1) s =
      -f₁ s • nonTypeFExampleTangent s + f₂ s • frameRow (Z s) 2 := fun s ↦ by
    have hd1 : HasDerivAt (fun r ↦ frameRow (Z r) 1)
        (frameRow (typeFMatrix (f₁ s) (f₂ s) (f₃ s) * Z s) 1) s :=
      hasDerivAt_frameRow_iff.mpr fun j ↦
        hasDerivAt_matrix_iff_entrywise.mp (hStd.2.2.2.2.2 s (mem_univ s)) 1 j
    rw [hd1.deriv, ← hrow0 s]; ext j; simp [Matrix.mul_apply, Fin.sum_univ_four]
  have hF₁_c2_pos : ∀ s > 0, (frameRow (Z s) 1).ofLp 2 = 0 := fun s hs ↦ by
    have h := congrFun (congrArg ofLp (hT'_eq s)) 2
    rw [(deriv_nonTypeFExampleTangent_coord_pos hs).2.2.1, PiLp.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hf₁_ne s)
  have hF₁'_c2_pos : ∀ s > 0, (deriv (fun r ↦ frameRow (Z r) 1) s).ofLp 2 = 0 := fun s hs ↦ by
    have hF₁_smooth : ContDiff ℝ ∞ (fun r ↦ frameRow (Z r) 1) :=
      contDiffOn_univ.mp (contDiffOn_frameRow hStd.1.1 1)
    have hd := (hF₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt (x := s)
    have hev : (fun r ↦ (frameRow (Z r) 1).ofLp 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) hF₁_c2_pos
    exact (hasDerivAt_euclidean_coord4.mp hd 2).unique
      ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
  have hf₂_F₂_zero : ∀ s > 0, f₂ s * (frameRow (Z s) 2).ofLp 2 = 0 := fun s hs ↦ by
    have h := congrFun (congrArg ofLp (hF₁'_eq s)) 2
    rw [hF₁'_c2_pos s hs, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      (nonTypeFExampleTangent_coord_pos hs).2.2.1, smul_eq_mul, mul_zero, zero_add,
      smul_eq_mul] at h
    exact h.symm
  have hf₂_ne_on : ∀ s ∈ Ioo (0 : ℝ) (1 / 4), f₂ s ≠ 0 := by
    intro s hs hf₂0
    have hT''_eq : deriv (deriv nonTypeFExampleTangent) s =
        (deriv f₁ s) • frameRow (Z s) 1 - (f₁ s ^ 2) • nonTypeFExampleTangent s := by
      have hf₁_smooth : ContDiff ℝ ∞ f₁ := contDiffOn_univ.mp hStd.2.1
      have hF₁_smooth : ContDiff ℝ ∞ (fun r ↦ frameRow (Z r) 1) :=
        contDiffOn_univ.mp (contDiffOn_frameRow hStd.1.1 1)
      have hd1 : HasDerivAt f₁ (deriv f₁ s) s :=
        (hf₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd2 : HasDerivAt (fun r ↦ frameRow (Z r) 1)
          (deriv (fun r ↦ frameRow (Z r) 1) s) s :=
        (hF₁_smooth.differentiable (by simp)).differentiableAt.hasDerivAt
      have hd_prod : HasDerivAt (fun r ↦ f₁ r • frameRow (Z r) 1)
          (f₁ s • deriv (fun r ↦ frameRow (Z r) 1) s + deriv f₁ s • frameRow (Z s) 1) s :=
        hd1.fun_smul hd2
      have hT'_d : HasDerivAt (deriv nonTypeFExampleTangent)
          (deriv (deriv nonTypeFExampleTangent) s) s :=
        ((contDiff_infty_iff_deriv.mp contDiff_nonTypeFExampleTangent).2.differentiable
          (by simp)).differentiableAt.hasDerivAt
      rw [hT'_d.unique (hd_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall hT'_eq)),
        hF₁'_eq s, hf₂0, zero_smul, add_zero, smul_smul, mul_neg, ← sq, neg_smul]
      abel
    have hF1_eq : frameRow (Z s) 1 = (f₁ s)⁻¹ • deriv nonTypeFExampleTangent s := by
      rw [hT'_eq s, smul_smul, inv_mul_cancel₀ (hf₁_ne s), one_smul]
    let α : ℝ := -f₁ s ^ 2
    let β : ℝ := deriv f₁ s * (f₁ s)⁻¹
    have hlin_comb : ∀ j : Fin 4, (deriv (deriv nonTypeFExampleTangent) s).ofLp j =
        α * (nonTypeFExampleTangent s).ofLp j + β * (deriv nonTypeFExampleTangent s).ofLp j :=
      fun j ↦ by
        have h := congrFun (congrArg ofLp hT''_eq) j
        rw [hF1_eq, smul_smul] at h
        simp only [α, β, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h ⊢
        linarith
    have hdet_zero : (nonTypeFMatrix3 s).det = 0 := by
      rw [nonTypeFMatrix3, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hc0 := hlin_comb 0; have hc1 := hlin_comb 1; have hc3 := hlin_comb 3
      set a₀ := (nonTypeFExampleTangent s).ofLp 0
      set a₁ := (nonTypeFExampleTangent s).ofLp 1
      set a₂ := (nonTypeFExampleTangent s).ofLp 3
      set b₀ := (deriv nonTypeFExampleTangent s).ofLp 0
      set b₁ := (deriv nonTypeFExampleTangent s).ofLp 1
      set b₂ := (deriv nonTypeFExampleTangent s).ofLp 3
      linear_combination (a₁ * b₂ - a₂ * b₁) * hc0 + (a₂ * b₀ - a₀ * b₂) * hc1 +
        (a₀ * b₁ - a₁ * b₀) * hc3
    exact (nonTypeFMatrix3_det_neg_of_mem_Ioc ⟨hs.1, hs.2.le⟩).ne hdet_zero
  have hF₂_c2_pos : ∀ s ∈ Ioo (0 : ℝ) (1 / 4), (frameRow (Z s) 2).ofLp 2 = 0 := fun s hs ↦
    (mul_eq_zero.mp (hf₂_F₂_zero s hs.1)).resolve_left (hf₂_ne_on s hs)
  have hF₂_cont : Continuous (fun r ↦ (frameRow (Z r) 2).ofLp 2) :=
    ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)).comp
      (contDiffOn_univ.mp (contDiffOn_frameRow hStd.1.1 2)).continuous
  have hF₂_0 : (frameRow (Z 0) 2).ofLp 2 = 0 := tendsto_nhds_unique
    ((hF₂_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) hF₂_c2_pos))
    tendsto_const_nhds
  refine ⟨?_, ?_, hF₂_0⟩
  · simp [hrow0 0, nonTypeFExampleTangent_def]
  · have h := congrFun (congrArg ofLp (hT'_eq 0)) 2
    have hT'0 : (deriv nonTypeFExampleTangent 0).ofLp 2 = 0 := by
      have hy0 : HasDerivAt expNegInvGlue 0 0 := by
        simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 0
      have hz0 : HasDerivAt (fun r : ℝ ↦ expNegInvGlue (-r)) 0 0 := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) 0 := (hasDerivAt_id' (0 : ℝ)).fun_neg
        have h2 : HasDerivAt expNegInvGlue 0 (-(0 : ℝ)) := by simpa using hy0
        exact (h2.comp (0 : ℝ) h1).congr_deriv (by ring)
      have hd_den0 : HasDerivAt (fun r : ℝ ↦ r ^ 2 + expNegInvGlue r ^ 2 +
          expNegInvGlue (-r) ^ 2 + 1) 0 0 := by
        simpa using (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).fun_add (hy0.fun_pow 2)).fun_add
          (hz0.fun_pow 2) |>.add_const 1
      have hd2 : HasDerivAt (fun r ↦ (nonTypeFExampleTangent r).ofLp 2) 0 0 := by
        simpa [nonTypeFExampleTangent_def] using
          ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).fun_mul hz0).fun_div hd_den0 (by norm_num)
      exact (hasDerivAt_euclidean_coord4.mp
        ((contDiff_nonTypeFExampleTangent.differentiable (by simp)).differentiableAt.hasDerivAt)
        2).unique hd2
    rw [hT'0, PiLp.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (hf₁_ne 0)

/-- The unit-speed $2$-regular curve `nonTypeFExampleCurve` in $\mathbb{R}^4$ does not admit a
generalized Bishop frame of Type F. -/
theorem not_admitsTypeFFrame_nonTypeFExampleCurve : ¬ AdmitsTypeFFrame nonTypeFExampleCurve := by
  intro hF
  obtain ⟨Z, f₁, f₂, f₃, hStd⟩ := admitsTypeFFrameOn_iff_exists_isStdTypeFFrameOn.mp hF
  have hpos := nonTypeF_pos_frame_coord2_zero hStd
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![-1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]]
  have hP_orth : P ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four]
  let Zneg : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun s ↦ Z (-s) * P
  have hT_refl : ∀ s, (nonTypeFExampleTangent (-s)).ofLp ᵥ* P =
      (nonTypeFExampleTangent s).ofLp := fun s ↦ by
    ext j; fin_cases j <;>
      simp [nonTypeFExampleTangent_def, P, Matrix.vecMul, dotProduct, Fin.sum_univ_four] <;> ring
  have hZneg_frame : IsCurveFrameOn nonTypeFExampleCurve Zneg univ := by
    refine ⟨(contDiffOn_univ.mp hStd.1.1).comp contDiff_neg |>.mul contDiff_const |>.contDiffOn,
      fun s _ ↦ Submonoid.mul_mem _ (hStd.1.2.1 (-s) (mem_univ _)) hP_orth, fun s _ ↦ ?_⟩
    rw [curveTangent_eq_deriv_of_isArcLengthCurveOn isArcLengthCurve_nonTypeFExampleCurve
      (mem_univ s), (hasDerivAt_nonTypeFExampleCurve s).deriv]
    have hrow0 := congrArg ofLp (hStd.1.2.2 (-s) (mem_univ _))
    rw [curveTangent_eq_deriv_of_isArcLengthCurveOn isArcLengthCurve_nonTypeFExampleCurve
      (mem_univ (-s)), (hasDerivAt_nonTypeFExampleCurve (-s)).deriv] at hrow0
    ext j
    rw [← hT_refl s]
    change (Z (-s) * P) 0 j = ((nonTypeFExampleTangent (-s)).ofLp ᵥ* P) j
    simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, ← hrow0]
    rfl
  have hZneg_coeff : HasFrameCoeffMatrixOn Zneg
      (fun s ↦ typeFMatrix (-f₁ (-s)) (-f₂ (-s)) (-f₃ (-s))) univ := by
    refine ⟨?_, fun s _ ↦ ?_⟩
    · have hf1 := (contDiffOn_univ.mp hStd.2.1).comp contDiff_neg |>.neg
      have hf2 := (contDiffOn_univ.mp hStd.2.2.1).comp contDiff_neg |>.neg
      have hf3 := (contDiffOn_univ.mp hStd.2.2.2.1).comp contDiff_neg |>.neg
      refine ofMatrix4CLM.contDiff.comp
        (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_) |>.contDiffOn
      fin_cases i <;> fin_cases j <;> dsimp [typeFMatrix_apply] <;>
        first | exact contDiff_const | exact hf1 | exact hf2 | exact hf3 |
          exact hf1.neg | exact hf2.neg | exact hf3.neg
    · have hdZ : HasDerivAt (fun r ↦ Z (-r))
          (-(typeFMatrix (f₁ (-s)) (f₂ (-s)) (f₃ (-s)) * Z (-s))) s := by
        have h1 : HasDerivAt (fun r : ℝ ↦ -r) (-1 : ℝ) s := (hasDerivAt_id' s).fun_neg
        exact ((hStd.2.2.2.2.2 (-s) (mem_univ (-s))).scomp s h1).congr_deriv (by simp)
      refine (hdZ.mul_const P).congr_deriv ?_
      have hneg_mat : -typeFMatrix (f₁ (-s)) (f₂ (-s)) (f₃ (-s)) =
          typeFMatrix (-f₁ (-s)) (-f₂ (-s)) (-f₃ (-s)) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [← Matrix.neg_mul, hneg_mat, Matrix.mul_assoc]
  have hStd_neg : IsStdTypeFFrame nonTypeFExampleCurve Zneg
      (fun s ↦ -f₁ (-s)) (fun s ↦ -f₂ (-s)) (fun s ↦ -f₃ (-s)) :=
    ⟨hZneg_frame,
      ((contDiffOn_univ.mp hStd.2.1).comp contDiff_neg).neg.contDiffOn,
      ((contDiffOn_univ.mp hStd.2.2.1).comp contDiff_neg).neg.contDiffOn,
      ((contDiffOn_univ.mp hStd.2.2.2.1).comp contDiff_neg).neg.contDiffOn,
      hZneg_coeff⟩
  have hneg := nonTypeF_pos_frame_coord2_zero hStd_neg
  have hcoord1 : ∀ k : Fin 3, (frameRow (Z 0) k.castSucc).ofLp 1 = 0 := fun k ↦ by
    have hk : (frameRow (Zneg 0) k.castSucc).ofLp 2 = 0 := by
      fin_cases k
      · exact hneg.1
      · exact hneg.2.1
      · exact hneg.2.2
    have hmul : (frameRow (Zneg 0) k.castSucc).ofLp 2 = (frameRow (Z 0) k.castSucc).ofLp 1 := by
      change (Z (-0) * P) k.castSucc 2 = Z 0 k.castSucc 1
      simp [P, Matrix.mul_apply, Fin.sum_univ_four]
    rw [← hmul, hk]
  have hcoord2 : ∀ k : Fin 3, (frameRow (Z 0) k.castSucc).ofLp 2 = 0 := fun k ↦ by
    fin_cases k
    · exact hpos.1
    · exact hpos.2.1
    · exact hpos.2.2
  have hZ0_orth := hStd.1.2.1 0 (mem_univ 0)
  have hcol_sum : ∑ i : Fin 4, (Z 0 i 0 ^ 2 + Z 0 i 3 ^ 2) = 2 := by
    have hZtZ := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).mp hZ0_orth
    have h00 := congrFun (congrFun hZtZ 0) 0
    have h33 := congrFun (congrFun hZtZ 3) 3
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, ← sq] at h00 h33
    rw [Finset.sum_add_distrib, h00, h33]; norm_num
  have hrow_sum : ∑ k : Fin 3, (Z 0 k.castSucc 0 ^ 2 + Z 0 k.castSucc 3 ^ 2) = 3 := by
    have hrow_sq : ∀ k : Fin 3, Z 0 k.castSucc 0 ^ 2 + Z 0 k.castSucc 3 ^ 2 = 1 := fun k ↦ by
      have hc1 : Z 0 k.castSucc 1 = 0 := by simpa [frameRow_apply] using hcoord1 k
      have hc2 : Z 0 k.castSucc 2 = 0 := by simpa [frameRow_apply] using hcoord2 k
      have hn := congrArg (fun x : ℝ ↦ x ^ 2) (norm_frameRow_eq_one hZ0_orth k.castSucc)
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hn
      simp only [star_trivial, dotProduct, Fin.sum_univ_four, frameRow_apply, ← sq, hc1, hc2] at hn
      linarith
    simp [hrow_sq]
  rw [Fin.sum_univ_four] at hcol_sum
  rw [Fin.sum_univ_three] at hrow_sum
  change Z 0 0 0 ^ 2 + Z 0 0 3 ^ 2 + (Z 0 1 0 ^ 2 + Z 0 1 3 ^ 2) +
    (Z 0 2 0 ^ 2 + Z 0 2 3 ^ 2) = 3 at hrow_sum
  nlinarith [sq_nonneg (Z 0 3 0), sq_nonneg (Z 0 3 3)]

/-- There exists a $2$-regular curve in $\mathbb{R}^4$ that does not admit a generalized Bishop
frame of Type F. -/
theorem exists_twoRegularCurve_not_admitsTypeF :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4), IsTwoRegularCurve γ ∧ ¬ AdmitsTypeFFrame γ :=
  ⟨nonTypeFExampleCurve, isTwoRegularCurve_nonTypeFExampleCurve,
    not_admitsTypeFFrame_nonTypeFExampleCurve⟩

end ExampleNoF

end Papers.arxiv_2201_03022
