module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Chaffey, Alberto Padoan, "Circuit
   Model Reduction with Scaled Relative Graphs", arXiv:2204.01434 (v1),
   https://arxiv.org/abs/2204.01434. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01434.IncrementalPositivity
public import Papers.arxiv_2204_01434.ScaledRelativeGraphs

/-!
# SRG Operations and Graphical Truncation Error Bounds

Formalization of Section IV-B (Propositions 3–5: , ,
and ) and Section IV-C (graphical truncation error bounds and Figure 4
) of Thomas Chaffey and Alberto Padoan, *"Circuit Model Reduction
with Scaled Relative Graphs"* (`arXiv:2204.01434v1`):

- Operator negation `opNeg` and SRG negation (`srg_opNeg`, `finiteSRG_opNeg`).
- Operator inversion SRG laws (`srg_opInv_eq_invSet`, `srg_opInv_eq_polarInvSet`).
- Operator summation SRG inclusions (`finiteSRG_opAdd_subset_add_chordClosure`,
  `finiteSRG_opAdd_subset`, `srg_opAdd_subset_image_add`, `srg_opAdd_subset_of_chordOverapprox`,
  `srg_opAdd_subset_of_bounded`, `srg_opAdd_subset_image_add_union_infty`,
  `srg_opAdd_eq_singleton_infty_of_singleton_domain`,
  `srg_opAdd_subset_singleton_infty_of_srg_eq_empty`, `exists_srg_empty_opAdd_eq_empty`).
- Truncation error relation $C - \hat{C}$ (`errorRelation`), incremental and zero-input error gain
  suprema (`incrementalErrorGain`, `zeroInputErrorGain`), graphical norm, Lipschitz, continuity,
  and boundedness bounds from SRG disk inclusions
  (`isBounded_iUnion_errorRelation_of_srg_subset_gainDiskRegion`), and secant-gain intercept
  geometry (`secantDiskIntercept`, `secantDiskIntercept_mem_secantDiskRegion`,
  `dist_secantDiskIntercept`, `dist_secantDiskIntercept_of_le`).

## Main declarations
- `Papers.arxiv_2204_01434.opNeg`, `Papers.arxiv_2204_01434.srg_opNeg`,
  `Papers.arxiv_2204_01434.finiteSRG_opNeg`, `Papers.arxiv_2204_01434.srg_opInv_eq_invSet`,
  `Papers.arxiv_2204_01434.srg_opInv_eq_polarInvSet`,
  `Papers.arxiv_2204_01434.finiteSRG_opAdd_subset_add_chordClosure`,
  `Papers.arxiv_2204_01434.finiteSRG_opAdd_subset`,
  `Papers.arxiv_2204_01434.srg_opAdd_subset_image_add`,
  `Papers.arxiv_2204_01434.srg_opAdd_subset_of_chordOverapprox`,
  `Papers.arxiv_2204_01434.srg_opAdd_subset_of_bounded`,
  `Papers.arxiv_2204_01434.srg_opAdd_subset_singleton_infty_of_srg_eq_empty`,
  `Papers.arxiv_2204_01434.exists_srg_empty_opAdd_eq_empty`
- `Papers.arxiv_2204_01434.errorRelation`, `Papers.arxiv_2204_01434.incrementalErrorGain`,
  `Papers.arxiv_2204_01434.zeroInputErrorGain`,
  `Papers.arxiv_2204_01434.incrementalErrorGain_le_of_srg_subset_gainDiskRegion`,
  `Papers.arxiv_2204_01434.zeroInputErrorGain_le_of_srg_subset_gainDiskRegion`,
  `Papers.arxiv_2204_01434.lipschitzWith_errorFun_of_srg_subset_gainDiskRegion`,
  `Papers.arxiv_2204_01434.continuous_errorFun_of_srg_subset_gainDiskRegion`,
  `Papers.arxiv_2204_01434.isBounded_image_errorFun_of_srg_subset_gainDiskRegion`,
  `Papers.arxiv_2204_01434.isBounded_iUnion_errorRelation_of_srg_subset_gainDiskRegion`,
  `Papers.arxiv_2204_01434.srg_errorRelation_subset_gainDiskRegion_two_mul`,
  `Papers.arxiv_2204_01434.srg_errorRelation_subset_gainDiskRegion_of_secantDiskRegion`,
  `Papers.arxiv_2204_01434.secantDiskIntercept`,
  `Papers.arxiv_2204_01434.secantDiskIntercept_mem_secantDiskRegion`,
  `Papers.arxiv_2204_01434.dist_secantDiskIntercept`,
  `Papers.arxiv_2204_01434.dist_secantDiskIntercept_of_le`

## Source correspondence
- Section IV-B, Propositions 3, 4, and 5: `opNeg`, `srg_opNeg`, `finiteSRG_opNeg`,
  `srg_opInv_eq_invSet`,
  `srg_opInv_eq_polarInvSet`, `finiteSRG_opAdd_subset_add_chordClosure`, `finiteSRG_opAdd_subset`,
  `srg_opAdd_subset_image_add`, `srg_opAdd_subset_of_chordOverapprox`,
  `srg_opAdd_subset_of_bounded`, `srg_opAdd_subset_image_add_union_infty`,
  `srg_opAdd_eq_singleton_infty_of_singleton_domain`,
  `srg_opAdd_subset_singleton_infty_of_srg_eq_empty`, `exists_srg_empty_opAdd_eq_empty`.
- Section IV-C and Figure 4: `errorRelation`,
  `incrementalErrorGain`, `zeroInputErrorGain`, `norm_error_sub_le_of_srg_subset_gainDiskRegion`,
  `incrementalErrorGain_le_of_srg_subset_gainDiskRegion`,
  `norm_output_sub_le_of_srg_subset_gainDiskRegion`, `zeroInputErrorGain_le_incrementalErrorGain`,
  `zeroInputErrorGain_le_of_srg_subset_gainDiskRegion`,
  `lipschitzWith_errorFun_of_srg_subset_gainDiskRegion`,
  `continuous_errorFun_of_srg_subset_gainDiskRegion`,
  `isBounded_image_errorFun_of_srg_subset_gainDiskRegion`,
  `isBounded_iUnion_errorRelation_of_srg_subset_gainDiskRegion`,
  `srg_errorRelation_subset_gainDiskRegion_two_mul`, `secantDiskIntercept`,
  `secantDiskIntercept_mem_closedBall`, `secantDiskIntercept_mem_secantDiskRegion`,
  `re_le_of_mem_secantDisk`, `dist_secantDiskIntercept`, `dist_secantDiskIntercept_of_le`.

## Formalization notes
`srg_opAdd_subset_singleton_infty_of_srg_eq_empty` gives `srg (opAdd A B) ⊆ {∞}` whenever
`srg A = ∅`, while exact equality `= {∞}` (`srg_opAdd_eq_singleton_infty_of_singleton_domain`)
additionally requires `effectiveDomain A = {u₀}` and multi-valuedness of `B` at `u₀`
(`paper.tex:474–475`; see `exists_srg_empty_opAdd_eq_empty`).
-/

@[expose] public section

namespace Papers.arxiv_2204_01434

open ComplexConjugate Set
open scoped InnerProductSpace NNReal Pointwise Real

/-! ### Graphical Operations on Operator SRGs: Negation, Inversion, and Summation -/

section OperatorNegation

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Relational negation `-A` of a set-valued operator `A : H → Set H`, defined as scalar
multiplication by `-1`. -/
def opNeg (A : H → Set H) : H → Set H := MonotoneOperator.opSmul (-1 : ℝ) A
/-- Definitional expansion of `opNeg`. -/
theorem opNeg_def (A : H → Set H) : opNeg A = MonotoneOperator.opSmul (-1 : ℝ) A := rfl
/-- Membership characterization for `opNeg A x`: `u ∈ opNeg A x ↔ -u ∈ A x`. -/
@[simp, grind =] theorem mem_opNeg_iff {A : H → Set H} {x u : H} :
    u ∈ opNeg A x ↔ -u ∈ A x := by
  rw [opNeg_def, MonotoneOperator.mem_opSmul_iff]
  exact ⟨fun ⟨w, hw, h⟩ ↦ by simpa [← h] using hw, fun h ↦ ⟨-u, h, by simp⟩⟩
/-- Double negation of a set-valued operator: `opNeg (opNeg A) = A`. -/
@[simp] theorem opNeg_opNeg (A : H → Set H) : opNeg (opNeg A) = A := by funext x; ext u; simp
/-- `opNeg A` is at most single-valued iff `A` is at most single-valued. -/
theorem isAtMostSingleValued_opNeg_iff {A : H → Set H} :
    MonotoneOperator.IsAtMostSingleValued (opNeg A) ↔
      MonotoneOperator.IsAtMostSingleValued A :=
  MonotoneOperator.isAtMostSingleValued_opSmul_iff (by norm_num : (-1 : ℝ) ≠ 0)

end OperatorNegation

section SRGOperations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operator negation reflects the Scaled Relative Graph through the origin in `OnePoint ℂ`:
$\mathrm{SRG}(-A) = -\mathrm{SRG}(A)$. -/
theorem srg_opNeg (A : H → Set H) :
    MonotoneOperator.srg (opNeg A) = OnePoint.smulRealSet (-1) (MonotoneOperator.srg A) :=
  MonotoneOperator.srg_opSmul (by norm_num : (-1 : ℝ) ≠ 0) A
/-- Operator negation reflects the finite Scaled Relative Graph through the origin in `ℂ`:
$\mathrm{SRG}_{\mathrm{fin}}(-A) = -\mathrm{SRG}_{\mathrm{fin}}(A)$. -/
theorem finiteSRG_opNeg (A : H → Set H) :
    MonotoneOperator.finiteSRG (opNeg A) = -MonotoneOperator.finiteSRG A := by
  rw [MonotoneOperator.finiteSRG_def, srg_opNeg,
    OnePoint.finitePart_smulRealSet (by norm_num : (-1 : ℝ) ≠ 0),
    ← MonotoneOperator.finiteSRG_def]
  ext z; simp only [Set.mem_image, Set.mem_neg, neg_one_smul]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ by rwa [← heq, neg_neg], fun h ↦ ⟨-z, h, neg_neg z⟩⟩
/-- Relational inversion inverts the Scaled Relative Graph under standard extended complex
inversion: $\mathrm{SRG}(A^{-1}) = (\mathrm{SRG}(A))^{-1}$. -/
theorem srg_opInv_eq_invSet (A : H → Set H) :
    MonotoneOperator.srg (MonotoneOperator.opInv A) = OnePoint.invSet (MonotoneOperator.srg A) :=
  MonotoneOperator.srg_opInv A
/-- Relational inversion inverts the Scaled Relative Graph under conjugate-free polar extended
complex inversion: $\mathrm{SRG}(A^{-1}) = \mathrm{polarInvSet}(\mathrm{SRG}(A))$. -/
theorem srg_opInv_eq_polarInvSet (A : H → Set H) :
    MonotoneOperator.srg (MonotoneOperator.opInv A) = polarInvSet (MonotoneOperator.srg A) := by
  rw [srg_opInv_eq_invSet, polarInvSet_srg_eq_invSet_srg]

private def scaledOrthoReject (d dx : H) : H := (‖dx‖ ^ 2) • d - ⟪d, dx⟫_ℝ • dx

private lemma scaledOrthoReject_add (d₁ d₂ dx : H) :
    scaledOrthoReject (d₁ + d₂) dx = scaledOrthoReject d₁ dx + scaledOrthoReject d₂ dx := by
  dsimp only [scaledOrthoReject]; rw [smul_add, inner_add_left, add_smul]; abel

private lemma norm_scaledOrthoReject (d dx : H) :
    ‖scaledOrthoReject d dx‖ =
      ‖dx‖ ^ 2 * ‖d‖ * Real.sin (MonotoneOperator.zeroedAngle d dx) := by
  have hnonneg : 0 ≤ ‖dx‖ ^ 2 * ‖d‖ * Real.sin (MonotoneOperator.zeroedAngle d dx) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      (MonotoneOperator.sin_zeroedAngle_nonneg d dx)
  refine (sq_eq_sq₀ (norm_nonneg _) hnonneg).mp ?_
  calc ‖scaledOrthoReject d dx‖ ^ 2
      = ⟪(‖dx‖ ^ 2) • d - ⟪d, dx⟫_ℝ • dx, (‖dx‖ ^ 2) • d - ⟪d, dx⟫_ℝ • dx⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
    _ = ‖dx‖ ^ 2 * (‖d‖ ^ 2 * ‖dx‖ ^ 2 - ⟪d, dx⟫_ℝ ^ 2) := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          real_inner_comm dx d]
        ring
    _ = ‖dx‖ ^ 2 * (‖d‖ ^ 2 * ‖dx‖ ^ 2 * Real.sin (MonotoneOperator.zeroedAngle d dx) ^ 2) := by
        rw [MonotoneOperator.sq_sin_zeroedAngle]
    _ = (‖dx‖ ^ 2 * ‖d‖ * Real.sin (MonotoneOperator.zeroedAngle d dx)) ^ 2 := by ring

private lemma srgPoint_im_true_nonneg (u v x y : H) :
    0 ≤ (MonotoneOperator.srgPoint u v x y true).im := by
  rw [MonotoneOperator.srgPoint_im_true]
  exact mul_nonneg (by positivity) (MonotoneOperator.sin_zeroedAngle_nonneg _ _)

private lemma norm_scaledOrthoReject_eq_srgPoint_im_true (u v x y : H) :
    ‖scaledOrthoReject (u - v) (x - y)‖ =
      ‖x - y‖ ^ 3 * (MonotoneOperator.srgPoint u v x y true).im := by
  rcases eq_or_ne x y with rfl | hxy
  · simp [scaledOrthoReject]
  · have hdx : ‖x - y‖ ≠ 0 := (norm_sub_pos_iff.mpr hxy).ne'
    rw [norm_scaledOrthoReject, MonotoneOperator.srgPoint_im_true]; field_simp [hdx]

private lemma abs_srgPoint_im_true_add_sub_le (u_A v_A u_B v_B : H) {x y : H} (hxy : x ≠ y) :
    |(MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y true).im -
        (MonotoneOperator.srgPoint u_A v_A x y true).im| ≤
      (MonotoneOperator.srgPoint u_B v_B x y true).im := by
  let dx := x - y
  have hdx_pos : 0 < ‖dx‖ ^ 3 := pow_pos (norm_sub_pos_iff.mpr hxy) 3
  let p_A := scaledOrthoReject (u_A - v_A) dx
  let p_B := scaledOrthoReject (u_B - v_B) dx
  have hsum_rej : scaledOrthoReject ((u_A + u_B) - (v_A + v_B)) dx = p_A + p_B := by
    rw [show (u_A + u_B) - (v_A + v_B) = (u_A - v_A) + (u_B - v_B) by abel, scaledOrthoReject_add]
  have htri_upper : ‖p_A + p_B‖ ≤ ‖p_A‖ + ‖p_B‖ := norm_add_le p_A p_B
  have htri_lower : ‖p_A‖ - ‖p_B‖ ≤ ‖p_A + p_B‖ := by simpa using norm_add_le (p_A + p_B) (-p_B)
  have h_im_A := norm_scaledOrthoReject_eq_srgPoint_im_true u_A v_A x y
  have h_im_B := norm_scaledOrthoReject_eq_srgPoint_im_true u_B v_B x y
  have h_im_sum := norm_scaledOrthoReject_eq_srgPoint_im_true (u_A + u_B) (v_A + v_B) x y
  rw [hsum_rej] at h_im_sum
  change ‖p_A‖ = ‖dx‖ ^ 3 * (MonotoneOperator.srgPoint u_A v_A x y true).im at h_im_A
  change ‖p_B‖ = ‖dx‖ ^ 3 * (MonotoneOperator.srgPoint u_B v_B x y true).im at h_im_B
  rw [h_im_A, h_im_B, h_im_sum] at htri_upper htri_lower
  rw [abs_sub_le_iff]
  exact ⟨le_of_mul_le_mul_left (by linarith) hdx_pos, le_of_mul_le_mul_left (by linarith) hdx_pos⟩

/-- Finite SRG summation inclusion: for any operators `A, B : H → Set H`,
$\mathrm{SRG}_{\mathrm{fin}}(A + B) \subseteq \mathrm{SRG}_{\mathrm{fin}}(A) +
\mathrm{chordClosure}(\mathrm{SRG}_{\mathrm{fin}}(B))$. -/
theorem finiteSRG_opAdd_subset_add_chordClosure (A B : H → Set H) :
    MonotoneOperator.finiteSRG (MonotoneOperator.opAdd A B) ⊆
      MonotoneOperator.finiteSRG A + chordClosure (MonotoneOperator.finiteSRG B) := by
  intro w hw
  obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := MonotoneOperator.mem_finiteSRG_iff.mp hw
  obtain ⟨u_A, hu_A, u_B, hu_B, rfl⟩ := MonotoneOperator.mem_opAdd_iff.mp hu
  obtain ⟨v_A, hv_A, v_B, hv_B, rfl⟩ := MonotoneOperator.mem_opAdd_iff.mp hv
  let z_A := MonotoneOperator.srgPoint u_A v_A x y sgn
  let z_B_pos := MonotoneOperator.srgPoint u_B v_B x y true
  have hz_A : z_A ∈ MonotoneOperator.finiteSRG A :=
    MonotoneOperator.mem_finiteSRG_iff.mpr ⟨x, y, u_A, v_A, sgn, hu_A, hv_A, hxy, rfl⟩
  have hz_B_pos : z_B_pos ∈ MonotoneOperator.finiteSRG B :=
    MonotoneOperator.mem_finiteSRG_iff.mpr ⟨x, y, u_B, v_B, true, hu_B, hv_B, hxy, rfl⟩
  refine ⟨z_A, hz_A, MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y sgn - z_A, ?_,
    add_sub_cancel _ _⟩
  refine mem_chordClosure_iff.mpr ⟨z_B_pos, hz_B_pos, ?_⟩
  rw [mem_verticalChord_iff, Set.mem_Icc, ← abs_le]
  have hre : (MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y sgn - z_A).re = z_B_pos.re := by
    dsimp only [z_A, z_B_pos]
    rw [Complex.sub_re, MonotoneOperator.srgPoint_re (u_A + u_B) (v_A + v_B) hxy sgn,
      MonotoneOperator.srgPoint_re u_A v_A hxy sgn, MonotoneOperator.srgPoint_re u_B v_B hxy true,
      show (u_A + u_B) - (v_A + v_B) = (u_A - v_A) + (u_B - v_B) by abel,
      inner_add_left, add_div, add_sub_cancel_left]
  refine ⟨hre, ?_⟩
  rw [abs_of_nonneg (srgPoint_im_true_nonneg u_B v_B x y)]
  have him_bound := abs_srgPoint_im_true_add_sub_le u_A v_A u_B v_B hxy
  cases sgn with
  | true => simpa [z_A, z_B_pos, Complex.sub_im] using him_bound
  | false =>
    have hconj_sum : MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y false =
        conj (MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y true) :=
      (MonotoneOperator.conj_srgPoint (u_A + u_B) (v_A + v_B) x y true).symm
    have hconj_A : MonotoneOperator.srgPoint u_A v_A x y false =
        conj (MonotoneOperator.srgPoint u_A v_A x y true) :=
      (MonotoneOperator.conj_srgPoint u_A v_A x y true).symm
    dsimp only [z_A, z_B_pos]
    rw [hconj_sum, hconj_A, Complex.sub_im, Complex.conj_im, Complex.conj_im,
      show -((MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y true).im) -
          -((MonotoneOperator.srgPoint u_A v_A x y true).im) =
        -(((MonotoneOperator.srgPoint (u_A + u_B) (v_A + v_B) x y true).im) -
          (MonotoneOperator.srgPoint u_A v_A x y true).im) by ring, abs_neg]
    exact him_bound

/-- Operator SRG summation rule on finite SRGs: if $\mathrm{SRG}_{\mathrm{fin}}(B) \subseteq G$
and $G \subseteq \mathbb{C}$ satisfies the chord property, then
$\mathrm{SRG}_{\mathrm{fin}}(A + B) \subseteq \mathrm{SRG}_{\mathrm{fin}}(A) + G$. -/
theorem finiteSRG_opAdd_subset (A B : H → Set H) {G : Set ℂ}
    (hBG : MonotoneOperator.finiteSRG B ⊆ G) (hG : HasChordProperty G) :
    MonotoneOperator.finiteSRG (MonotoneOperator.opAdd A B) ⊆ MonotoneOperator.finiteSRG A + G :=
  (finiteSRG_opAdd_subset_add_chordClosure A B).trans
    (Set.add_subset_add_left (chordClosure_minimal hBG hG))
/-- Operator SRG summation rule in `OnePoint ℂ` for at-most-single-valued operators (`∞ ∉ srg A` and
`∞ ∉ srg B`): if `finiteSRG B ⊆ G` and `HasChordProperty G`, then
$\mathrm{SRG}(A + B) \subseteq \mathrm{SRG}_{\mathrm{fin}}(A) + G$. -/
theorem srg_opAdd_subset_image_add {A B : H → Set H} {G : Set ℂ}
    (hA : OnePoint.infty ∉ MonotoneOperator.srg A) (hB : OnePoint.infty ∉ MonotoneOperator.srg B)
    (hBG : MonotoneOperator.finiteSRG B ⊆ G) (hG : HasChordProperty G) :
    MonotoneOperator.srg (MonotoneOperator.opAdd A B) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' (MonotoneOperator.finiteSRG A + G) := by
  have hsvA := not_not.mp (MonotoneOperator.infty_mem_srg_iff.not.mp hA)
  have hsvB := not_not.mp (MonotoneOperator.infty_mem_srg_iff.not.mp hB)
  intro z hz; induction z using OnePoint.rec with
  | infty => exact False.elim ((MonotoneOperator.infty_mem_srg_iff.mp hz) (hsvA.opAdd hsvB))
  | coe w => exact ⟨w, finiteSRG_opAdd_subset A B hBG hG hz, rfl⟩
/-- Operator SRG summation rule in `OnePoint ℂ` using a chord-closed over-approximation
$G \subseteq \mathbb{C}$ of $\mathrm{SRG}(B)$: if $\infty \notin \mathrm{SRG}(A)$,
$\mathrm{SRG}(B) \subseteq G$, and $G$ satisfies the chord property, then
$\mathrm{SRG}(A + B) \subseteq \mathrm{SRG}_{\mathrm{fin}}(A) + G$. -/
theorem srg_opAdd_subset_of_chordOverapprox {A B : H → Set H} {G : Set ℂ}
    (hA : OnePoint.infty ∉ MonotoneOperator.srg A)
    (hB : MonotoneOperator.srg B ⊆ ((↑) : ℂ → OnePoint ℂ) '' G)
    (hG : HasChordProperty G) :
    MonotoneOperator.srg (MonotoneOperator.opAdd A B) ⊆
      ((↑) : ℂ → OnePoint ℂ) '' (MonotoneOperator.finiteSRG A + G) := by
  have hB_inf : OnePoint.infty ∉ MonotoneOperator.srg B :=
    fun h ↦ OnePoint.infty_notMem_image_coe (hB h)
  have hBG : MonotoneOperator.finiteSRG B ⊆ G := fun _ hw ↦ by
    obtain ⟨z, hz, hzw⟩ :=
      hB (OnePoint.mem_finitePart_iff.mp (MonotoneOperator.finiteSRG_def B ▸ hw))
    exact OnePoint.coe_injective hzw ▸ hz
  exact srg_opAdd_subset_image_add hA hB_inf hBG hG
/-- Operator SRG summation rule for relations with bounded SRGs (`srg A ⊆ gainDiskRegion M_A` and
`srg B ⊆ gainDiskRegion M_B`): $\mathrm{SRG}(A + B) \subseteq \mathrm{SRG}_{\mathrm{fin}}(A) +
\mathrm{chordClosure}(\mathrm{SRG}_{\mathrm{fin}}(B))$. -/
theorem srg_opAdd_subset_of_bounded {A B : H → Set H} {M_A M_B : ℝ}
    (hA : MonotoneOperator.srg A ⊆ gainDiskRegion M_A)
    (hB : MonotoneOperator.srg B ⊆ gainDiskRegion M_B) :
    MonotoneOperator.srg (MonotoneOperator.opAdd A B) ⊆
      ((↑) : ℂ → OnePoint ℂ) ''
        (MonotoneOperator.finiteSRG A + chordClosure (MonotoneOperator.finiteSRG B)) :=
  srg_opAdd_subset_image_add
    (fun h ↦ infty_notMem_gainDiskRegion M_A (hA h))
    (fun h ↦ infty_notMem_gainDiskRegion M_B (hB h))
    (self_subset_chordClosure _) (hasChordProperty_chordClosure _)
/-- General operator SRG summation rule in `OnePoint ℂ` allowing unbounded/multi-valued relations:
if `finiteSRG B ⊆ G` and `HasChordProperty G`, then
$\mathrm{SRG}(A + B) \subseteq (\mathrm{SRG}_{\mathrm{fin}}(A) + G) \cup \{\infty\}$. -/
theorem srg_opAdd_subset_image_add_union_infty (A B : H → Set H) {G : Set ℂ}
    (hBG : MonotoneOperator.finiteSRG B ⊆ G) (hG : HasChordProperty G) :
    MonotoneOperator.srg (MonotoneOperator.opAdd A B) ⊆
      (((↑) : ℂ → OnePoint ℂ) '' (MonotoneOperator.finiteSRG A + G)) ∪ {OnePoint.infty} := by
  intro z hz; induction z using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe w => exact Or.inl ⟨w, finiteSRG_opAdd_subset A B hBG hG hz, rfl⟩
/-- Unbounded SRG corner case of summation: if `A` has a singleton effective domain `{u₀}` and
takes a value `a₀ ∈ A u₀` while `B` has two distinct outputs at `u₀` (`∞ ∈ srg B`), then
`srg (opAdd A B) = {∞}`. -/
theorem srg_opAdd_eq_singleton_infty_of_singleton_domain {A B : H → Set H} {u₀ a₀ : H}
    (hA_dom : MonotoneOperator.effectiveDomain A ⊆ {u₀}) (hA_val : a₀ ∈ A u₀)
    (hb₁ hb₂ : H) (hb₁_mem : hb₁ ∈ B u₀) (hb₂_mem : hb₂ ∈ B u₀) (hb_ne : hb₁ ≠ hb₂) :
    MonotoneOperator.srg (MonotoneOperator.opAdd A B) = {OnePoint.infty} := by
  have hsub : (MonotoneOperator.effectiveDomain (MonotoneOperator.opAdd A B)).Subsingleton := by
    intro x hx y hy
    obtain ⟨u, hu⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp hx
    obtain ⟨a, ha, _, _, _⟩ := MonotoneOperator.mem_opAdd_iff.mp hu
    obtain ⟨v, hv⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp hy
    obtain ⟨a', ha', _, _, _⟩ := MonotoneOperator.mem_opAdd_iff.mp hv
    have hx0 : x = u₀ := hA_dom (MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨a, ha⟩)
    have hy0 : y = u₀ := hA_dom (MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨a', ha'⟩)
    exact hx0.trans hy0.symm
  have hinf : OnePoint.infty ∈ MonotoneOperator.srg (MonotoneOperator.opAdd A B) := by
    rw [MonotoneOperator.infty_mem_srg_iff, MonotoneOperator.isAtMostSingleValued_iff]
    intro h
    have heq := h u₀ (MonotoneOperator.mem_opAdd_iff.mpr ⟨a₀, hA_val, hb₁, hb₁_mem, rfl⟩)
      (MonotoneOperator.mem_opAdd_iff.mpr ⟨a₀, hA_val, hb₂, hb₂_mem, rfl⟩)
    exact hb_ne (add_left_cancel heq)
  ext z; induction z using OnePoint.rec with
  | infty => simpa using hinf
  | coe w =>
    simp only [MonotoneOperator.coe_mem_srg_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty,
      iff_false]
    rintro ⟨x, y, u, v, _, hu, hv, hxy, _⟩
    exact hxy (hsub (MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨u, hu⟩)
      (MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨v, hv⟩))
/-- Unbounded SRG corner case of summation (Proposition 5): if `srg A = ∅` (so the effective
domain of `A` is subsingleton), then `srg (opAdd A B) ⊆ {∞}` for every relation `B`. -/
theorem srg_opAdd_subset_singleton_infty_of_srg_eq_empty (A B : H → Set H)
    (hA : MonotoneOperator.srg A = ∅) :
    MonotoneOperator.srg (MonotoneOperator.opAdd A B) ⊆ {OnePoint.infty} := by
  have hsub : (MonotoneOperator.effectiveDomain A).Subsingleton :=
    (MonotoneOperator.srg_eq_empty_iff.mp hA).2
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact Set.mem_singleton OnePoint.infty
  | coe w =>
    obtain ⟨x, y, u, v, _, hu, hv, hxy, _⟩ := MonotoneOperator.coe_mem_srg_iff.mp hz
    obtain ⟨a₁, ha₁, _, _, _⟩ := MonotoneOperator.mem_opAdd_iff.mp hu
    obtain ⟨a₂, ha₂, _, _, _⟩ := MonotoneOperator.mem_opAdd_iff.mp hv
    exact False.elim (hxy (hsub (MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨a₁, ha₁⟩)
      (MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨a₂, ha₂⟩)))

/-- Sharpness witness for unbounded SRG summation: there exist `A, B : L2Signal → Set L2Signal`
such that `effectiveDomain A` is nonempty, `srg A = ∅`, `∞ ∈ srg B`, and `srg (opAdd A B) = ∅`. -/
theorem exists_srg_empty_opAdd_eq_empty :
    ∃ A B : L2Signal → Set L2Signal,
      (MonotoneOperator.effectiveDomain A).Nonempty ∧
        MonotoneOperator.srg A = ∅ ∧
        OnePoint.infty ∈ MonotoneOperator.srg B ∧
        MonotoneOperator.srg (MonotoneOperator.opAdd A B) = ∅ := by
  classical
  let A : L2Signal → Set L2Signal := fun u ↦ if u = 0 then {0} else ∅
  let B : L2Signal → Set L2Signal := fun u ↦ if u = unitPulseL2Signal then Set.univ else ∅
  refine ⟨A, B, ⟨0, MonotoneOperator.mem_effectiveDomain_iff.mpr ⟨0, by simp [A]⟩⟩, ?_, ?_, ?_⟩
  · rw [MonotoneOperator.srg_eq_empty_iff]
    refine ⟨MonotoneOperator.isAtMostSingleValued_iff.mpr fun u y₁ hy₁ y₂ hy₂ ↦ ?_,
      fun x hx y hy ↦ ?_⟩
    · by_cases hu : u = 0
      · simp only [A, hu, ↓reduceIte, Set.mem_singleton_iff] at hy₁ hy₂; exact hy₁.trans hy₂.symm
      · simp [A, hu] at hy₁
    · obtain ⟨u, hu⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp hx
      obtain ⟨v, hv⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp hy
      have hx0 : x = 0 := by by_contra hx0; simp [A, hx0] at hu
      have hy0 : y = 0 := by by_contra hy0; simp [A, hy0] at hv
      exact hx0.trans hy0.symm
  · rw [MonotoneOperator.infty_mem_srg_iff, MonotoneOperator.isAtMostSingleValued_iff]
    intro hsv
    have h0 : (0 : L2Signal) ∈ B unitPulseL2Signal := by simp [B]
    have h1 : unitPulseL2Signal ∈ B unitPulseL2Signal := by simp [B]
    exact unitPulseL2Signal_ne_zero (hsv unitPulseL2Signal h1 h0)
  · have hadd : MonotoneOperator.opAdd A B = fun _ : L2Signal ↦ (∅ : Set L2Signal) := by
      funext u; ext w
      simp only [MonotoneOperator.mem_opAdd_iff, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro a ha b hb _
      by_cases hu : u = 0
      · subst hu
        simp [B, unitPulseL2Signal_ne_zero.symm] at hb
      · simp [A, hu] at ha
    rw [hadd, MonotoneOperator.srg_empty]

end SRGOperations

/-! ### Graphical Truncation Error Bounds for Series/Parallel One-Ports -/

section ErrorRelation

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- The truncation error relation $C - \hat{C}$, mapping an input $u$ to the set of approximation
errors $e = y - \hat{y}$ with $y \in C(u)$ and $\hat{y} \in \hat{C}(u)$. -/
def errorRelation (C C_hat : H → Set H) : H → Set H := MonotoneOperator.opAdd C (opNeg C_hat)
/-- Definitional expansion of `errorRelation`. -/
theorem errorRelation_def (C C_hat : H → Set H) :
    errorRelation C C_hat = MonotoneOperator.opAdd C (opNeg C_hat) := rfl
/-- Membership characterization for `errorRelation C C_hat u`. -/
@[simp, grind =] theorem mem_errorRelation_iff {C C_hat : H → Set H} {u e : H} :
    e ∈ errorRelation C C_hat u ↔ ∃ y ∈ C u, ∃ y_hat ∈ C_hat u, y - y_hat = e := by
  rw [errorRelation_def, MonotoneOperator.mem_opAdd_iff]; simp only [mem_opNeg_iff]
  exact ⟨fun ⟨y, hy, v, hv, h⟩ ↦ ⟨y, hy, -v, hv, by rw [← h]; abel⟩,
    fun ⟨y, hy, y_hat, hy_hat, h⟩ ↦ ⟨y, hy, -y_hat, by simpa using hy_hat, by rw [← h]; abel⟩⟩
/-- Error relation of two single-valued functions `C, C_hat : H → H` agrees with `ofFun` of their
pointwise difference. -/
@[simp] theorem errorRelation_ofFun (C C_hat : H → H) :
    errorRelation (MonotoneOperator.ofFun C) (MonotoneOperator.ofFun C_hat) =
      MonotoneOperator.ofFun (fun u ↦ C u - C_hat u) := by
  funext u; ext e
  rw [mem_errorRelation_iff, MonotoneOperator.mem_ofFun_iff]
  exact ⟨fun ⟨_, hy, _, hy_hat, he⟩ ↦ by rw [← he, hy, hy_hat],
    fun he ↦ ⟨C u, rfl, C_hat u, rfl, he.symm⟩⟩
/-- If $0 \in C(0)$ and $0 \in \hat{C}(0)$, then $0 \in (C - \hat{C})(0)$. -/
theorem zero_mem_errorRelation_zero {C C_hat : H → Set H}
    (hC0 : (0 : H) ∈ C 0) (hC_hat0 : (0 : H) ∈ C_hat 0) : (0 : H) ∈ errorRelation C C_hat 0 :=
  mem_errorRelation_iff.mpr ⟨0, hC0, 0, hC_hat0, sub_self 0⟩

end ErrorRelation

section ZeroInputErrorGains

variable {H : Type*} [NormedAddCommGroup H]

/-- Set of zero-input error gain quotients $\|y - \hat{y}\| / \|u\|$ over $u \ne 0$, $y \in C(u)$,
and $\hat{y} \in \hat{C}(u)$. -/
def zeroInputErrorQuotientSet (C C_hat : H → Set H) : Set ℝ :=
  {q : ℝ | ∃ u y y_hat : H, u ≠ 0 ∧ y ∈ C u ∧ y_hat ∈ C_hat u ∧ q = ‖y - y_hat‖ / ‖u‖}
/-- Definitional expansion of `zeroInputErrorQuotientSet`. -/
theorem zeroInputErrorQuotientSet_def (C C_hat : H → Set H) :
    zeroInputErrorQuotientSet C C_hat =
      {q : ℝ | ∃ u y y_hat : H, u ≠ 0 ∧ y ∈ C u ∧ y_hat ∈ C_hat u ∧ q = ‖y - y_hat‖ / ‖u‖} := rfl
/-- The zero-input error gain $\sup_{\|u\| \ne 0} \|y - \hat{y}\| / \|u\|$ between $C$ and
$\hat{C}$. -/
noncomputable def zeroInputErrorGain (C C_hat : H → Set H) : ℝ :=
  sSup {q : ℝ | ∃ u y y_hat : H, u ≠ 0 ∧ y ∈ C u ∧ y_hat ∈ C_hat u ∧ q = ‖y - y_hat‖ / ‖u‖}
/-- Definitional expansion of `zeroInputErrorGain`. -/
theorem zeroInputErrorGain_def (C C_hat : H → Set H) :
    zeroInputErrorGain C C_hat = sSup (zeroInputErrorQuotientSet C C_hat) := rfl
/-- Every quotient in `zeroInputErrorQuotientSet C C_hat` is nonnegative. -/
theorem nonneg_of_mem_zeroInputErrorQuotientSet {C C_hat : H → Set H} {q : ℝ}
    (hq : q ∈ zeroInputErrorQuotientSet C C_hat) : 0 ≤ q := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hq; positivity
/-- The zero-input error gain `zeroInputErrorGain C C_hat` is always nonnegative. -/
theorem zeroInputErrorGain_nonneg (C C_hat : H → Set H) : 0 ≤ zeroInputErrorGain C C_hat :=
  Real.sSup_nonneg fun _ hq ↦ nonneg_of_mem_zeroInputErrorQuotientSet hq

end ZeroInputErrorGains

section IncrementalErrorGains

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Set of incremental error gain quotients $\|e_1 - e_2\| / \|u_1 - u_2\|$ over distinct inputs
$u_1 \ne u_2$ and outputs $e_1 \in (C - \hat{C})(u_1)$, $e_2 \in (C - \hat{C})(u_2)$. -/
def incrementalErrorQuotientSet (C C_hat : H → Set H) : Set ℝ :=
  {q : ℝ | ∃ u₁ u₂ e₁ e₂ : H, u₁ ≠ u₂ ∧
    e₁ ∈ errorRelation C C_hat u₁ ∧ e₂ ∈ errorRelation C C_hat u₂ ∧ q = ‖e₁ - e₂‖ / ‖u₁ - u₂‖}
/-- Definitional expansion of `incrementalErrorQuotientSet`. -/
theorem incrementalErrorQuotientSet_def (C C_hat : H → Set H) :
    incrementalErrorQuotientSet C C_hat =
      {q : ℝ | ∃ u₁ u₂ e₁ e₂ : H, u₁ ≠ u₂ ∧
        e₁ ∈ errorRelation C C_hat u₁ ∧ e₂ ∈ errorRelation C C_hat u₂ ∧
        q = ‖e₁ - e₂‖ / ‖u₁ - u₂‖} := rfl
/-- The incremental error gain $\sup_{u_1 \ne u_2} \|e_1 - e_2\| / \|u_1 - u_2\|$ of
$C - \hat{C}$. -/
noncomputable def incrementalErrorGain (C C_hat : H → Set H) : ℝ :=
  sSup {q : ℝ | ∃ u₁ u₂ e₁ e₂ : H, u₁ ≠ u₂ ∧
    e₁ ∈ errorRelation C C_hat u₁ ∧ e₂ ∈ errorRelation C C_hat u₂ ∧ q = ‖e₁ - e₂‖ / ‖u₁ - u₂‖}
/-- Definitional expansion of `incrementalErrorGain`. -/
theorem incrementalErrorGain_def (C C_hat : H → Set H) :
    incrementalErrorGain C C_hat = sSup (incrementalErrorQuotientSet C C_hat) := rfl
/-- Every quotient in `incrementalErrorQuotientSet C C_hat` is nonnegative. -/
theorem nonneg_of_mem_incrementalErrorQuotientSet {C C_hat : H → Set H} {q : ℝ}
    (hq : q ∈ incrementalErrorQuotientSet C C_hat) : 0 ≤ q := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := hq; positivity
/-- The incremental error gain `incrementalErrorGain C C_hat` is always nonnegative. -/
theorem incrementalErrorGain_nonneg (C C_hat : H → Set H) : 0 ≤ incrementalErrorGain C C_hat :=
  Real.sSup_nonneg fun _ hq ↦ nonneg_of_mem_incrementalErrorQuotientSet hq
/-- Under $0 \in C(0)$ and $0 \in \hat{C}(0)$, every zero-input error quotient
$\|y - \hat{y}\| / \|u\|$ ($u \ne 0$) is an incremental error quotient with $u_2 = 0$ and
$e_2 = 0$. -/
theorem zeroInputErrorQuotientSet_subset_incrementalErrorQuotientSet {C C_hat : H → Set H}
    (hC0 : (0 : H) ∈ C 0) (hC_hat0 : (0 : H) ∈ C_hat 0) :
    zeroInputErrorQuotientSet C C_hat ⊆ incrementalErrorQuotientSet C C_hat :=
  fun _ ⟨u, y, y_hat, hu, hy, hy_hat, hq⟩ ↦ ⟨u, 0, y - y_hat, 0, hu,
    mem_errorRelation_iff.mpr ⟨y, hy, y_hat, hy_hat, rfl⟩,
    zero_mem_errorRelation_zero hC0 hC_hat0, by simpa using hq⟩
/-- Under $0 \in C(0)$ and $0 \in \hat{C}(0)$, if `incrementalErrorQuotientSet C C_hat` is bounded
above, `zeroInputErrorGain C C_hat ≤ incrementalErrorGain C C_hat`. -/
theorem zeroInputErrorGain_le_incrementalErrorGain {C C_hat : H → Set H}
    (hC0 : (0 : H) ∈ C 0) (hC_hat0 : (0 : H) ∈ C_hat 0)
    (hbdd : BddAbove (incrementalErrorQuotientSet C C_hat)) :
    zeroInputErrorGain C C_hat ≤ incrementalErrorGain C C_hat := by
  rcases Set.eq_empty_or_nonempty (zeroInputErrorQuotientSet C C_hat) with hemp | hne
  · rw [zeroInputErrorGain_def, hemp, Real.sSup_empty]; exact incrementalErrorGain_nonneg C C_hat
  · exact csSup_le_csSup hbdd hne
      (zeroInputErrorQuotientSet_subset_incrementalErrorQuotientSet hC0 hC_hat0)

end IncrementalErrorGains

section ErrorSRGBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If $\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then the
error relation $C - \hat{C}$ is set-valued $M$-Lipschitz. -/
theorem isSetLipschitz_errorRelation_of_srg_subset_gainDiskRegion {C C_hat : H → Set H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M) :
    MonotoneOperator.IsSetLipschitz M (errorRelation C C_hat) :=
  (srg_subset_gainDiskRegion_iff_isSetLipschitz hM).mp hsub
/-- Pointwise incremental error bound from an SRG disk bound on $C - \hat{C}$: if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then
$\|e_1 - e_2\| \le M \|u_1 - u_2\|$ for all $e_1 \in (C - \hat{C})(u_1)$ and
$e_2 \in (C - \hat{C})(u_2)$. -/
theorem norm_error_sub_le_of_srg_subset_gainDiskRegion {C C_hat : H → Set H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M)
    {u₁ u₂ e₁ e₂ : H} (he₁ : e₁ ∈ errorRelation C C_hat u₁) (he₂ : e₂ ∈ errorRelation C C_hat u₂) :
    ‖e₁ - e₂‖ ≤ M * ‖u₁ - u₂‖ :=
  (srg_subset_gainDiskRegion_iff hM).mp hsub he₁ he₂
/-- Under an SRG gain-disk bound $\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$
with $0 \le M$, `incrementalErrorQuotientSet C C_hat` is bounded above by `M`. -/
theorem bddAbove_incrementalErrorQuotientSet_of_srg_subset_gainDiskRegion
    {C C_hat : H → Set H} {M : ℝ} (hM : 0 ≤ M)
    (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M) :
    BddAbove (incrementalErrorQuotientSet C C_hat) :=
  ⟨M, fun _ ⟨_, _, _, _, hne, he₁, he₂, hq⟩ ↦ hq ▸ (div_le_iff₀ (norm_sub_pos_iff.mpr hne)).mpr
    (norm_error_sub_le_of_srg_subset_gainDiskRegion hM hsub he₁ he₂)⟩
/-- Graphical bound on the incremental error gain: if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then
`incrementalErrorGain C C_hat ≤ M`. -/
theorem incrementalErrorGain_le_of_srg_subset_gainDiskRegion {C C_hat : H → Set H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M) :
    incrementalErrorGain C C_hat ≤ M := by
  rw [incrementalErrorGain_def]
  rcases Set.eq_empty_or_nonempty (incrementalErrorQuotientSet C C_hat) with hemp | hne
  · simp [hemp, hM]
  · refine csSup_le hne fun _ ⟨_, _, _, _, hne_u, he₁, he₂, hq⟩ ↦ hq ▸ ?_
    exact (div_le_iff₀ (norm_sub_pos_iff.mpr hne_u)).mpr
      (norm_error_sub_le_of_srg_subset_gainDiskRegion hM hsub he₁ he₂)
/-- Pointwise output error bound under $0 \in C(0)$ and $0 \in \hat{C}(0)$: if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then
$\|y - \hat{y}\| \le M \|u\|$ for all $y \in C(u)$ and $\hat{y} \in \hat{C}(u)$. -/
theorem norm_output_sub_le_of_srg_subset_gainDiskRegion {C C_hat : H → Set H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M)
    (hC0 : (0 : H) ∈ C 0) (hC_hat0 : (0 : H) ∈ C_hat 0)
    {u y y_hat : H} (hy : y ∈ C u) (hy_hat : y_hat ∈ C_hat u) : ‖y - y_hat‖ ≤ M * ‖u‖ := by
  simpa using norm_error_sub_le_of_srg_subset_gainDiskRegion hM hsub
    (mem_errorRelation_iff.mpr ⟨y, hy, y_hat, hy_hat, rfl⟩)
    (zero_mem_errorRelation_zero hC0 hC_hat0)
/-- Graphical bound on the zero-input error gain under $0 \in C(0)$ and $0 \in \hat{C}(0)$: if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then
`zeroInputErrorGain C C_hat ≤ M`. -/
theorem zeroInputErrorGain_le_of_srg_subset_gainDiskRegion {C C_hat : H → Set H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M)
    (hC0 : (0 : H) ∈ C 0) (hC_hat0 : (0 : H) ∈ C_hat 0) : zeroInputErrorGain C C_hat ≤ M :=
  (zeroInputErrorGain_le_incrementalErrorGain hC0 hC_hat0
    (bddAbove_incrementalErrorQuotientSet_of_srg_subset_gainDiskRegion hM hsub)).trans
    (incrementalErrorGain_le_of_srg_subset_gainDiskRegion hM hsub)

/-- Finite SRG bound for the error relation $C - \hat{C}$ when $\mathrm{SRG}_{\mathrm{fin}}(C)$ and
$\mathrm{SRG}_{\mathrm{fin}}(\hat{C})$ lie in real-centered closed disks
$\mathrm{closedBall}(c_1, R_1)$ and $\mathrm{closedBall}(c_2, R_2)$:
$\mathrm{SRG}_{\mathrm{fin}}(C - \hat{C}) \subseteq \mathrm{closedBall}(c_1 - c_2, R_1 + R_2)$. -/
theorem finiteSRG_errorRelation_subset_closedBall {C C_hat : H → Set H} {c₁ c₂ R₁ R₂ : ℝ}
    (hC : MonotoneOperator.finiteSRG C ⊆ Metric.closedBall (c₁ : ℂ) R₁)
    (hC_hat : MonotoneOperator.finiteSRG C_hat ⊆ Metric.closedBall (c₂ : ℂ) R₂) :
    MonotoneOperator.finiteSRG (errorRelation C C_hat) ⊆
      Metric.closedBall ((c₁ - c₂ : ℝ) : ℂ) (R₁ + R₂) := by
  have hneg : MonotoneOperator.finiteSRG (opNeg C_hat) ⊆
      Metric.closedBall ((-c₂ : ℝ) : ℂ) R₂ := by
    rw [finiteSRG_opNeg]; intro z hz
    have hmem : -z ∈ Metric.closedBall (c₂ : ℂ) R₂ := hC_hat (Set.mem_neg.mp hz)
    rw [Metric.mem_closedBall, dist_eq_norm] at hmem ⊢
    rwa [Complex.ofReal_neg, show z - -(c₂ : ℂ) = -(-z - (c₂ : ℂ)) by ring, norm_neg]
  have hsub := finiteSRG_opAdd_subset C (opNeg C_hat) hneg
    (hasChordProperty_closedBall_ofReal (-c₂) R₂)
  rintro w hw; obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := hsub hw
  have hd₁ : ‖z₁ - (c₁ : ℂ)‖ ≤ R₁ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hz₁
  have hd₂ : ‖z₂ - ((-c₂ : ℝ) : ℂ)‖ ≤ R₂ := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hz₂
  rw [Metric.mem_closedBall, dist_eq_norm, Complex.ofReal_sub]
  calc ‖(z₁ + z₂) - ((c₁ : ℂ) - (c₂ : ℂ))‖
      = ‖(z₁ - (c₁ : ℂ)) + (z₂ - ((-c₂ : ℝ) : ℂ))‖ := by rw [Complex.ofReal_neg]; ring_nf
    _ ≤ ‖z₁ - (c₁ : ℂ)‖ + ‖z₂ - ((-c₂ : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ R₁ + R₂ := add_le_add hd₁ hd₂
/-- When both `C` and `C_hat` are at most single-valued (`∞ ∉ srg C` and `∞ ∉ srg C_hat`) and their
finite SRGs lie in a common real-centered closed disk `Metric.closedBall (c : ℂ) R`, the SRG of
`errorRelation C C_hat` is contained in `gainDiskRegion (2 * R)`. -/
theorem srg_errorRelation_subset_gainDiskRegion_two_mul {C C_hat : H → Set H} {c R : ℝ}
    (hC_inf : OnePoint.infty ∉ MonotoneOperator.srg C)
    (hC_hat_inf : OnePoint.infty ∉ MonotoneOperator.srg C_hat)
    (hC : MonotoneOperator.finiteSRG C ⊆ Metric.closedBall (c : ℂ) R)
    (hC_hat : MonotoneOperator.finiteSRG C_hat ⊆ Metric.closedBall (c : ℂ) R) :
    MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion (2 * R) := by
  have hneg_inf : OnePoint.infty ∉ MonotoneOperator.srg (opNeg C_hat) := by
    rwa [srg_opNeg, OnePoint.infty_mem_smulRealSet_iff]
  have hfin := finiteSRG_errorRelation_subset_closedBall hC hC_hat
  intro z hz; induction z using OnePoint.rec with
  | infty =>
    have hsvC := not_not.mp (MonotoneOperator.infty_mem_srg_iff.not.mp hC_inf)
    have hsvN := not_not.mp (MonotoneOperator.infty_mem_srg_iff.not.mp hneg_inf)
    exact False.elim ((MonotoneOperator.infty_mem_srg_iff.mp hz) (hsvC.opAdd hsvN))
  | coe w =>
    have hw := hfin hz
    simpa [sub_self, two_mul, gainDiskRegion_def] using
      (⟨w, hw, rfl⟩ : (w : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall ((c - c : ℝ) : ℂ) (R + R))
/-- If the SRGs of both `C` and `C_hat` lie in `secantDiskRegion γ`, then the SRG of
`errorRelation C C_hat` lies in `gainDiskRegion γ` (radius `γ = 2 * (γ / 2)`). -/
theorem srg_errorRelation_subset_gainDiskRegion_of_secantDiskRegion {C C_hat : H → Set H} {γ : ℝ}
    (hC : MonotoneOperator.srg C ⊆ secantDiskRegion γ)
    (hC_hat : MonotoneOperator.srg C_hat ⊆ secantDiskRegion γ) :
    MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion γ := by
  have hC_inf : OnePoint.infty ∉ MonotoneOperator.srg C :=
    fun h ↦ infty_notMem_secantDiskRegion γ (hC h)
  have hC_hat_inf : OnePoint.infty ∉ MonotoneOperator.srg C_hat :=
    fun h ↦ infty_notMem_secantDiskRegion γ (hC_hat h)
  have hC_fin : MonotoneOperator.finiteSRG C ⊆ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) :=
    fun z hz ↦ coe_mem_secantDiskRegion_iff.mp (hC hz)
  have hC_hat_fin :
      MonotoneOperator.finiteSRG C_hat ⊆ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) :=
    fun z hz ↦ coe_mem_secantDiskRegion_iff.mp (hC_hat hz)
  simpa [mul_div_cancel₀ γ (by norm_num : (2 : ℝ) ≠ 0)] using
    srg_errorRelation_subset_gainDiskRegion_two_mul hC_inf hC_hat_inf hC_fin hC_hat_fin
/-- Pointwise Lipschitz norm bound for single-valued maps `C, C_hat : H → H` under an SRG
gain-disk inclusion $\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with
$0 \le M$: $\|(C(u_1) - \hat{C}(u_1)) - (C(u_2) - \hat{C}(u_2))\| \le M \|u_1 - u_2\|$. -/
theorem norm_errorFun_sub_le_of_srg_subset_gainDiskRegion {C C_hat : H → H} {M : ℝ}
    (hM : 0 ≤ M)
    (hsub : MonotoneOperator.srg
      (errorRelation (MonotoneOperator.ofFun C) (MonotoneOperator.ofFun C_hat)) ⊆
        gainDiskRegion M) (u₁ u₂ : H) :
    ‖(C u₁ - C_hat u₁) - (C u₂ - C_hat u₂)‖ ≤ M * ‖u₁ - u₂‖ :=
  norm_error_sub_le_of_srg_subset_gainDiskRegion hM hsub
    (mem_errorRelation_iff.mpr ⟨C u₁, rfl, C_hat u₁, rfl, rfl⟩)
    (mem_errorRelation_iff.mpr ⟨C u₂, rfl, C_hat u₂, rfl, rfl⟩)
/-- For single-valued maps `C, C_hat : H → H`, if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then the error map
$u \mapsto C(u) - \hat{C}(u)$ is $M$-Lipschitz. -/
theorem lipschitzWith_errorFun_of_srg_subset_gainDiskRegion {C C_hat : H → H} {M : ℝ}
    (hM : 0 ≤ M)
    (hsub : MonotoneOperator.srg
      (errorRelation (MonotoneOperator.ofFun C) (MonotoneOperator.ofFun C_hat)) ⊆
        gainDiskRegion M) :
    LipschitzWith (Real.toNNReal M) (fun u ↦ C u - C_hat u) :=
  LipschitzWith.of_dist_le' fun u₁ u₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_errorFun_sub_le_of_srg_subset_gainDiskRegion hM hsub u₁ u₂
/-- For single-valued maps `C, C_hat : H → H`, if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then the error map
$u \mapsto C(u) - \hat{C}(u)$ is continuous on `H`. -/
theorem continuous_errorFun_of_srg_subset_gainDiskRegion {C C_hat : H → H} {M : ℝ}
    (hM : 0 ≤ M)
    (hsub : MonotoneOperator.srg
      (errorRelation (MonotoneOperator.ofFun C) (MonotoneOperator.ofFun C_hat)) ⊆
        gainDiskRegion M) :
    Continuous (fun u ↦ C u - C_hat u) :=
  (lipschitzWith_errorFun_of_srg_subset_gainDiskRegion hM hsub).continuous
/-- For single-valued maps `C, C_hat : H → H`, if
$\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with $0 \le M$, then the error map
$u \mapsto C(u) - \hat{C}(u)$ maps any bounded set `S : Set H` to a bounded set. -/
theorem isBounded_image_errorFun_of_srg_subset_gainDiskRegion {C C_hat : H → H} {M : ℝ}
    (hM : 0 ≤ M)
    (hsub : MonotoneOperator.srg
      (errorRelation (MonotoneOperator.ofFun C) (MonotoneOperator.ofFun C_hat)) ⊆
        gainDiskRegion M) {S : Set H} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded ((fun u ↦ C u - C_hat u) '' S) :=
  (lipschitzWith_errorFun_of_srg_subset_gainDiskRegion hM hsub).isBounded_image hS
/-- For general set-valued relations `C, C_hat : H → Set H` with $0 \in C(0)$ and
$0 \in \hat{C}(0)$, if $\mathrm{SRG}(C - \hat{C}) \subseteq \mathrm{gainDiskRegion}(M)$ with
$0 \le M$, then the relational image $\bigcup_{u \in S} (C - \hat{C})(u)$ of any bounded set
`S : Set H` is bounded. -/
theorem isBounded_iUnion_errorRelation_of_srg_subset_gainDiskRegion {C C_hat : H → Set H} {M : ℝ}
    (hM : 0 ≤ M) (hsub : MonotoneOperator.srg (errorRelation C C_hat) ⊆ gainDiskRegion M)
    (hC0 : (0 : H) ∈ C 0) (hC_hat0 : (0 : H) ∈ C_hat 0)
    {S : Set H} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (⋃ u ∈ S, errorRelation C C_hat u) := by
  obtain ⟨R, hR⟩ := hS.subset_closedBall 0
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨M * R, fun e he ↦ ?_⟩
  simp only [Set.mem_iUnion, exists_prop] at he
  obtain ⟨u, hu, he_mem⟩ := he
  obtain ⟨y, hy, y_hat, hy_hat, rfl⟩ := mem_errorRelation_iff.mp he_mem
  have huR : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_output_sub_le_of_srg_subset_gainDiskRegion hM hsub hC0 hC_hat0 hy hy_hat).trans
    (mul_le_mul_of_nonneg_left huR hM)

end ErrorSRGBounds

/-! ### Secant-Gain Real-Axis Intercepts and Graphical Secant Error Geometry -/

/-- Monotonicity of `secantDiskRegion` with respect to increasing secant gain
$0 \le \hat{\gamma} \le \gamma$. -/
theorem secantDiskRegion_mono {γ_hat γ : ℝ} (hγ_hat : 0 ≤ γ_hat) (hle : γ_hat ≤ γ) :
    secantDiskRegion γ_hat ⊆ secantDiskRegion γ := by
  rintro _ ⟨z, hz, rfl⟩
  rw [coe_mem_secantDiskRegion_iff, mem_closedBall_half_iff (hγ_hat.trans hle)]
  have hmem := (mem_closedBall_half_iff hγ_hat).mp hz
  rcases eq_or_lt_of_le hγ_hat with rfl | hpos
  · have hz0 : z = 0 := by simpa using hmem
    simp [hz0]
  · have hre : 0 ≤ z.re := nonneg_of_mul_nonneg_right ((sq_nonneg ‖z‖).trans hmem) hpos
    exact hmem.trans (mul_le_mul_of_nonneg_right hle hre)
/-- The rightmost real-axis intercept $(\gamma : \mathbb{C})$ of the secant disk
$\mathrm{closedBall}(\gamma / 2, \gamma / 2)$ corresponding to incremental secant gain $\gamma$. -/
def secantDiskIntercept (γ : ℝ) : ℂ := (γ : ℂ)
/-- Definitional expansion of `secantDiskIntercept`. -/
theorem secantDiskIntercept_def (γ : ℝ) : secantDiskIntercept γ = (γ : ℂ) := rfl
/-- Real part of `secantDiskIntercept γ`. -/
@[simp, grind =] theorem secantDiskIntercept_re (γ : ℝ) : (secantDiskIntercept γ).re = γ :=
  Complex.ofReal_re γ
/-- Imaginary part of `secantDiskIntercept γ`. -/
@[simp, grind =] theorem secantDiskIntercept_im (γ : ℝ) : (secantDiskIntercept γ).im = 0 :=
  Complex.ofReal_im γ
/-- For `0 ≤ γ`, `secantDiskIntercept γ` lies in `Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)`. -/
theorem secantDiskIntercept_mem_closedBall {γ : ℝ} (hγ : 0 ≤ γ) :
    secantDiskIntercept γ ∈ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2) := by
  rw [secantDiskIntercept_def, Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub,
    sub_half, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
/-- For `0 ≤ γ`, `(secantDiskIntercept γ : OnePoint ℂ)` belongs to `secantDiskRegion γ`. -/
theorem secantDiskIntercept_mem_secantDiskRegion {γ : ℝ} (hγ : 0 ≤ γ) :
    (secantDiskIntercept γ : OnePoint ℂ) ∈ secantDiskRegion γ :=
  coe_mem_secantDiskRegion_iff.mpr (secantDiskIntercept_mem_closedBall hγ)
/-- For `0 ≤ γ`, every point `z` in `Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)` satisfies
`‖z‖ ≤ γ`. -/
theorem norm_le_of_mem_secantDisk {γ : ℝ} (hγ : 0 ≤ γ) {z : ℂ}
    (hz : z ∈ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)) : ‖z‖ ≤ γ :=
  coe_mem_gainDiskRegion_iff.mp
    (secantDiskRegion_subset_gainDiskRegion hγ (coe_mem_secantDiskRegion_iff.mpr hz))
/-- For `0 ≤ γ`, every point `z` in `Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)` satisfies
`z.re ≤ γ`, so `secantDiskIntercept γ` is its rightmost point. -/
theorem re_le_of_mem_secantDisk {γ : ℝ} (hγ : 0 ≤ γ) {z : ℂ}
    (hz : z ∈ Metric.closedBall ((γ / 2 : ℝ) : ℂ) (γ / 2)) : z.re ≤ γ :=
  (Complex.re_le_norm z).trans (norm_le_of_mem_secantDisk hγ hz)
/-- The Euclidean distance in `ℂ` between the rightmost real-axis intercepts of two secant disks
of diameters `γ` and `γ_hat` equals the absolute error `|γ - γ_hat|` in the incremental secant
gain. -/
theorem dist_secantDiskIntercept (γ γ_hat : ℝ) :
    dist (secantDiskIntercept γ) (secantDiskIntercept γ_hat) = |γ - γ_hat| := by
  rw [secantDiskIntercept_def, secantDiskIntercept_def, Complex.dist_eq, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
/-- When `γ_hat ≤ γ`, the distance between `secantDiskIntercept γ` and `secantDiskIntercept γ_hat`
equals `γ - γ_hat`. -/
theorem dist_secantDiskIntercept_of_le {γ_hat γ : ℝ} (hle : γ_hat ≤ γ) :
    dist (secantDiskIntercept γ) (secantDiskIntercept γ_hat) = γ - γ_hat := by
  rw [dist_secantDiskIntercept, abs_of_nonneg (sub_nonneg.mpr hle)]

end Papers.arxiv_2204_01434
