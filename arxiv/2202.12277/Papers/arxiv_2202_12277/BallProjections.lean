module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Conic.PolarDistance
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import Papers.arxiv_2202_12277.FolkTheorem

/-!
# Efficient Conic Projections for $\ell_p$ Balls, Confidence Regions, and Bisection Reduction

Formalization of Sections 4.2–4.4 and Appendices E.2–E.3 of Julien Grand-Clément and Christian
Kroer, *Solving optimization problems with Blackwell approachability* (`arXiv:2202.12277`):

1. **$\ell_p$ norms, balls, $\ell_2$-radii, and lifted-cone polarity**: `lpNorm`, `lpBall`, exact
   $\ell_2$-radii (`sSup_norm_lpBall_one`, `sSup_norm_lpBall_two`, `sSup_norm_lpBall_top`),
   `lpBallLiftedCone`, and Hölder-conjugate lifted-cone polarity (`mem_lpBallLiftedCone_iff`,
   `mem_polar_lpBallLiftedCone_iff`) for all `1 ≤ p` and `p⁻¹ + q⁻¹ = 1`.
2. **Closed-form $O(n)$ projection for the $\ell_2$ ball**: identification of the lifted unit
   $\ell_2$-ball cone with `ProperCone.secondOrderCone`
   (`liftedCone_closedBall_one_eq_secondOrderCone`, `lpBallLiftedCone_two_eq_secondOrderCone`) and
   the 3-branch formula (`l2BallCone_proj_eq`).
3. **Exact $O(n \log n)$ projection for $\ell_1$ and $\ell_\infty$ balls (repaired for Erratum 4)**:
   `linfCone`, sorting-and-prefix-sum projection `linfConeProjFast` (`linfConeProjFast_eq_proj`),
   `linfBallConeProjFast` (any `κ > 0`, including `κ = √n`), and `l1BallConeProjFast` via Moreau
   decomposition.
4. **Helmert basis and ellipsoidal confidence regions (repaired for Erratum 5)**: orthonormal
   `helmertVec`, linear isometry `helmertMap` spanning `{v | ∑ j, v j = 0}`, reparameterization
   `confidenceRegion_eq_image_helmertMap` (under `∑ j, x₀ j = 1`), and regret reduction
   `confidenceRegion_weightedRegretMin_eq`.
5. **General bisection reduction**: perspective minimization (`liftedCone_dist_sq_eq_sInf`) and
   fixed-`α > 0` projection reduction (`fixed_alpha_min_eq_proj`) in complete Hilbert spaces.
6. **Concrete `[Nontrivial]` witnesses**: explicit evaluations on `EuclideanSpace ℝ (Fin 2)` and
   `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

- `lpNorm`, `lpNorm_def`, `lpNorm_apply`, `lpNorm_one_eq_sum_abs`, `lpNorm_two_eq_norm`,
  `lpNorm_top_eq_sup`, `lpNorm_nonneg`, `lpNorm_smul`, `lpNorm_add_le`, `lpBall`, `lpBall_def`,
  `mem_lpBall_iff`, `convex_lpBall`, `isClosed_lpBall`, `isCompact_lpBall`, `lpBall_one_eq_l1Ball`,
  `lpBall_two_eq_closedBall`, `sSup_norm_lpBall_one`, `sSup_norm_lpBall_two`,
  `sSup_norm_lpBall_top`.
- `lpBallLiftedCone`, `mem_lpBallLiftedCone_iff`, `mem_polar_lpBallLiftedCone_iff`,
  `liftedCone_closedBall_one_eq_secondOrderCone`, `lpBallLiftedCone_two_eq_secondOrderCone`,
  `l2BallCone_proj_eq`.
- `linfCone`, `linfCone_def`, `mem_linfCone_iff`, `lpBallLiftedCone_top_eq_linfCone`,
  `mem_polar_lpBallLiftedCone_one_iff`, `linfBreakFn`, `linfConeProjFast`,
  `linfConeProjFast_eq_proj`, `linfBallConeProjFast`, `linfBallConeProjFast_eq_proj`,
  `l1BallConeProjFast`, `l1BallConeProjFast_eq_proj`.
- `helmertVec`, `helmertVec_def`, `helmertVec_apply`, `sum_helmertVec_eq_zero`,
  `orthonormal_helmertVec`, `helmertMap`, `range_helmertMap_eq_sum_zero`,
  `confidenceRegion_eq_image_helmertMap`, `confidenceRegion_weightedRegretMin_eq`,
  `liftedCone_dist_sq_eq_sInf`, `fixed_alpha_min_eq_proj`.

## Source correspondence

Anchored to `arXiv:2202.12277`:
- `\label{lem:ball-p-C-polar}` (`efficient-implementation.tex:34-40`, `appendices.tex:243-259`):
  `lpBallLiftedCone`, `mem_lpBallLiftedCone_iff`, `mem_polar_lpBallLiftedCone_iff`.
- `\label{prop:proj-ball-1-C-polar}` (`efficient-implementation.tex:42-44`,
  `appendices.tex:260-286`): `linfCone`, `linfConeProjFast`, `linfConeProjFast_eq_proj`,
  `linfBallConeProjFast`, `linfBallConeProjFast_eq_proj`, `l1BallConeProjFast`,
  `l1BallConeProjFast_eq_proj`.
- `\label{prop:proj-ball-2-C-polar}` (`efficient-implementation.tex:48-50`,
  `appendices.tex:287-298`): `liftedCone_closedBall_one_eq_secondOrderCone`,
  `lpBallLiftedCone_two_eq_secondOrderCone`, `l2BallCone_proj_eq`.
- `\label{prop:proj-confidence-regions}`, `\label{eq:first-reformulation-regret}`,
  `\label{eq:second-reformulation-regret}` (`efficient-implementation.tex:51-58`,
  `appendices.tex:299-325`): `helmertVec`, `helmertMap`, `range_helmertMap_eq_sum_zero`,
  `confidenceRegion_eq_image_helmertMap`, `confidenceRegion_weightedRegretMin_eq`.
- `\label{eq:pi-C-optimization-program}`, `\label{eq:pi-C-optimization-program-fixed-alpha}`
  (`efficient-implementation.tex:60-71`): `liftedCone_dist_sq_eq_sInf`, `fixed_alpha_min_eq_proj`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12277

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-! ### 1. $\ell_p$ norms, balls, $\ell_2$-radii, and lifted-cone polarity -/

section LpNormDefs

/-- The $\ell_p$ norm of a vector `x : EuclideanSpace ℝ ι`, computed via `PiLp p`. -/
noncomputable def lpNorm {ι : Type*} [Fintype ι] (p : ENNReal) (x : EuclideanSpace ℝ ι) : ℝ :=
  ‖WithLp.toLp p (WithLp.ofLp x)‖
theorem lpNorm_def {ι : Type*} [Fintype ι] (p : ENNReal) :
    lpNorm (ι := ι) p = fun x ↦ ‖WithLp.toLp p (WithLp.ofLp x)‖ := rfl
@[simp, grind =] theorem lpNorm_apply {ι : Type*} [Fintype ι] (p : ENNReal)
    (x : EuclideanSpace ℝ ι) : lpNorm p x = ‖WithLp.toLp p (WithLp.ofLp x)‖ := rfl

/-- Closed unit $\ell_p$-ball `{x : EuclideanSpace ℝ ι | lpNorm p x ≤ 1}`. -/
def lpBall (p : ENNReal) (ι : Type*) [Fintype ι] : Set (EuclideanSpace ℝ ι) :=
  {x | lpNorm p x ≤ 1}
theorem lpBall_def (p : ENNReal) (ι : Type*) [Fintype ι] :
    lpBall p ι = {x : EuclideanSpace ℝ ι | lpNorm p x ≤ 1} := rfl
@[simp, grind =] theorem mem_lpBall_iff {ι : Type*} [Fintype ι] {p : ENNReal}
    {x : EuclideanSpace ℝ ι} : x ∈ lpBall p ι ↔ lpNorm p x ≤ 1 := Iff.rfl

end LpNormDefs

section LpNormAndBall
variable {ι : Type*} [Fintype ι]

/-- The $\ell_1$ norm equals the sum of coordinate absolute values. -/
theorem lpNorm_one_eq_sum_abs (x : EuclideanSpace ℝ ι) : lpNorm 1 x = ∑ i, |x i| := by
  rw [lpNorm_apply, PiLp.norm_eq_of_L1]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs]

/-- The $\ell_2$ norm coincides with the ambient Euclidean norm on `EuclideanSpace ℝ ι`. -/
theorem lpNorm_two_eq_norm (x : EuclideanSpace ℝ ι) : lpNorm 2 x = ‖x‖ := rfl

/-- The $\ell_\infty$ norm equals `⨆ i, |x i|`. -/
theorem lpNorm_top_eq_sup (x : EuclideanSpace ℝ ι) : lpNorm ⊤ x = ⨆ i, |x i| := by
  simp [lpNorm_apply, PiLp.norm_eq_ciSup, Real.norm_eq_abs]

/-- Every $\ell_p$ norm is nonnegative for all `p : ENNReal`. -/
theorem lpNorm_nonneg (p : ENNReal) (x : EuclideanSpace ℝ ι) : 0 ≤ lpNorm p x := by
  rw [lpNorm_apply]
  by_cases hp0 : p = 0
  · subst hp0; rw [PiLp.norm_eq_card]; positivity
  · by_cases hptop : p = ⊤
    · subst hptop; rw [PiLp.norm_eq_ciSup]
      by_cases hne : Nonempty ι
      · exact Real.iSup_nonneg fun _ ↦ norm_nonneg _
      · rw [not_nonempty_iff] at hne; simp
    · rw [PiLp.norm_eq_sum (ENNReal.toReal_pos hp0 hptop)]
      exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- Zero vector has zero $\ell_p$ norm for all `p : ENNReal`. -/
theorem lpNorm_zero (p : ENNReal) : lpNorm p (0 : EuclideanSpace ℝ ι) = 0 := by
  rw [lpNorm_apply]
  by_cases hp0 : p = 0
  · subst hp0; rw [PiLp.norm_eq_card]; simp
  · by_cases hptop : p = ⊤
    · subst hptop; rw [PiLp.norm_eq_ciSup]; simp
    · have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
      rw [PiLp.norm_eq_sum hp]; simp [Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Positive homogeneity of `lpNorm p` for `1 ≤ p`. -/
theorem lpNorm_smul {p : ENNReal} (hp : 1 ≤ p) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    lpNorm p (c • x) = |c| * lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [lpNorm_apply, lpNorm_apply]; change ‖c • WithLp.toLp p (WithLp.ofLp x)‖ = _
  rw [norm_smul, Real.norm_eq_abs]

/-- Subadditivity (Minkowski inequality) of `lpNorm p` for `1 ≤ p`. -/
theorem lpNorm_add_le {p : ENNReal} (hp : 1 ≤ p) (x y : EuclideanSpace ℝ ι) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact norm_add_le (WithLp.toLp p (WithLp.ofLp x)) (WithLp.toLp p (WithLp.ofLp y))

/-- Definiteness of `lpNorm p` for `1 ≤ p`: `lpNorm p x = 0 ↔ x = 0`. -/
theorem lpNorm_eq_zero_iff {p : ENNReal} (hp : 1 ≤ p) {x : EuclideanSpace ℝ ι} :
    lpNorm p x = 0 ↔ x = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩; rw [lpNorm_apply, norm_eq_zero]
  exact ⟨fun h ↦ by ext i; exact congrFun (congrArg WithLp.ofLp h) i, fun h ↦ by subst h; rfl⟩

/-- Continuity of `lpNorm p` on `EuclideanSpace ℝ ι` for `1 ≤ p`. -/
@[fun_prop] theorem continuous_lpNorm {p : ENNReal} (hp : 1 ≤ p) :
    Continuous (lpNorm (ι := ι) p) := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  let e : EuclideanSpace ℝ ι →ₗ[ℝ] PiLp p (fun _ : ι ↦ ℝ) :=
    { toFun := fun x ↦ WithLp.toLp p (WithLp.ofLp x), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  exact continuous_norm.comp e.continuous_of_finiteDimensional

/-- Coordinatewise bound `|x i| ≤ lpNorm p x` for `1 ≤ p`. -/
theorem abs_le_lpNorm {p : ENNReal} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) (i : ι) :
    |x i| ≤ lpNorm p x := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  simpa [lpNorm_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp p (WithLp.ofLp x)) i

/-- Zero belongs to `lpBall p ι`. -/
theorem zero_mem_lpBall (p : ENNReal) : (0 : EuclideanSpace ℝ ι) ∈ lpBall p ι := by
  rw [mem_lpBall_iff, lpNorm_zero]; exact zero_le_one

/-- `lpBall p ι` is nonempty. -/
theorem lpBall_nonempty (p : ENNReal) : (lpBall p ι).Nonempty := ⟨0, zero_mem_lpBall p⟩

/-- Convexity of `lpBall p ι` for `1 ≤ p`. -/
theorem convex_lpBall {p : ENNReal} (hp : 1 ≤ p) : Convex ℝ (lpBall p ι) := by
  intro x hx y hy a b ha hb hab
  rw [mem_lpBall_iff] at hx hy ⊢
  calc lpNorm p (a • x + b • y) ≤ lpNorm p (a • x) + lpNorm p (b • y) := lpNorm_add_le hp _ _
    _ = a * lpNorm p x + b * lpNorm p y := by
        rw [lpNorm_smul hp, lpNorm_smul hp, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)
    _ = 1 := by linarith

/-- Closedness of `lpBall p ι` for `1 ≤ p`. -/
theorem isClosed_lpBall {p : ENNReal} (hp : 1 ≤ p) : IsClosed (lpBall p ι) :=
  isClosed_le (continuous_lpNorm hp) continuous_const

private lemma norm_le_sqrt_card_of_mem_lpBall {p : ENNReal} (hp : 1 ≤ p)
    {x : EuclideanSpace ℝ ι} (hx : x ∈ lpBall p ι) : ‖x‖ ≤ Real.sqrt (Fintype.card ι) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : ι, ‖x i‖ ^ 2 ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
        have hi : |x i| ≤ 1 := (abs_le_lpNorm hp x i).trans hx
        rw [Real.norm_eq_abs, sq_abs]; nlinarith [sq_abs (x i), abs_nonneg (x i)]
    _ = Fintype.card ι := by simp

/-- Compactness of `lpBall p ι` for `1 ≤ p`. -/
theorem isCompact_lpBall {p : ENNReal} (hp : 1 ≤ p) : IsCompact (lpBall p ι) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_lpBall hp)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (Fintype.card ι), fun _ hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_sqrt_card_of_mem_lpBall hp hx⟩)

/-- Identification of `lpBall 1 ι` with `Optimization.l1Ball 1`. -/
theorem lpBall_one_eq_l1Ball : lpBall 1 ι = Optimization.l1Ball (d := ι) 1 := by
  ext x; rw [mem_lpBall_iff, lpNorm_one_eq_sum_abs, Optimization.mem_l1Ball_iff]

/-- Identification of `lpBall 2 ι` with `Metric.closedBall 0 1`. -/
theorem lpBall_two_eq_closedBall :
    lpBall 2 ι = Metric.closedBall (0 : EuclideanSpace ℝ ι) 1 := by
  ext x; rw [mem_lpBall_iff, lpNorm_two_eq_norm, Metric.mem_closedBall, dist_zero_right]

/-- Exact $\ell_2$-radius of the unit $\ell_1$-ball on a nonempty finite index type. -/
theorem sSup_norm_lpBall_one [Nonempty ι] : sSup (norm '' lpBall 1 ι) = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  have he_mem : e ∈ lpBall 1 ι := by rw [mem_lpBall_iff, lpNorm_one_eq_sum_abs]; simp [e, apply_ite]
  have he_norm : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e, apply_ite]
  refine IsGreatest.csSup_eq ⟨⟨e, he_mem, he_norm⟩, fun _ ⟨x, hx, h⟩ ↦ ?_⟩
  rw [← h]; rw [mem_lpBall_iff, lpNorm_one_eq_sum_abs] at hx
  refine (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp ?_
  rw [one_pow, EuclideanSpace.norm_sq_eq]
  have hsum_sq : ∑ i : ι, ‖x i‖ ^ 2 ≤ (∑ i : ι, |x i|) ^ 2 := by
    calc ∑ i : ι, ‖x i‖ ^ 2
        = ∑ i : ι, |x i| * |x i| := Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq]
      _ ≤ ∑ i : ι, |x i| * (∑ j : ι, |x j|) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i))
            (abs_nonneg (x i))
      _ = (∑ i : ι, |x i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact hsum_sq.trans
    (by nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (x i)])

/-- Exact $\ell_2$-radius of the unit $\ell_2$-ball on a nonempty finite index type. -/
theorem sSup_norm_lpBall_two [Nonempty ι] : sSup (norm '' lpBall 2 ι) = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i = i₀ then (1 : ℝ) else 0)
  have he_norm : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e, apply_ite]
  exact IsGreatest.csSup_eq ⟨⟨e, by rw [mem_lpBall_iff, lpNorm_two_eq_norm, he_norm], he_norm⟩,
    fun _ ⟨_, hx, h⟩ ↦ h ▸ mem_lpBall_iff.mp hx⟩

/-- Exact $\ell_2$-radius of the unit $\ell_\infty$-ball on a nonempty finite index type:
`sSup (norm '' lpBall ⊤ ι) = Real.sqrt (Fintype.card ι)` (repaired $\kappa = \sqrt{n}$ for
Erratum 4). -/
theorem sSup_norm_lpBall_top [Nonempty ι] :
    sSup (norm '' lpBall ⊤ ι) = Real.sqrt (Fintype.card ι) := by
  let ones : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ 1)
  have hones_mem : ones ∈ lpBall ⊤ ι := by
    rw [mem_lpBall_iff, lpNorm_top_eq_sup]; exact ciSup_le fun _ ↦ by simp [ones]
  exact IsGreatest.csSup_eq ⟨⟨ones, hones_mem, by rw [EuclideanSpace.norm_eq]; simp [ones]⟩,
    fun _ ⟨_, hx, h⟩ ↦ h ▸ norm_le_sqrt_card_of_mem_lpBall le_top hx⟩

end LpNormAndBall

section LpBallCone

/-- The lifted cone `ProperCone.liftedCone` of `lpBall p ι` at height `κ > 0`. -/
noncomputable def lpBallLiftedCone (p : ENNReal) (hp : 1 ≤ p) (κ : ℝ) (hκ : 0 < κ)
    (ι : Type*) [Fintype ι] : ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :=
  ProperCone.liftedCone κ hκ (convex_lpBall hp) (isClosed_lpBall hp) (isCompact_lpBall hp).isBounded

theorem lpBallLiftedCone_def (p : ENNReal) (hp : 1 ≤ p) (κ : ℝ) (hκ : 0 < κ)
    (ι : Type*) [Fintype ι] :
    lpBallLiftedCone p hp κ hκ ι =
      ProperCone.liftedCone (E := EuclideanSpace ℝ ι) κ hκ (convex_lpBall hp) (isClosed_lpBall hp)
        (isCompact_lpBall hp).isBounded := rfl

variable {ι : Type*} [Fintype ι]

/-- Primal characterization of the lifted $\ell_p$-ball cone:
`z ∈ lpBallLiftedCone p hp κ hκ ι ↔ lpNorm p z.snd ≤ z.fst / κ`. -/
theorem mem_lpBallLiftedCone_iff {p : ENNReal} {hp : 1 ≤ p} {κ : ℝ} {hκ : 0 < κ}
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    z ∈ lpBallLiftedCone p hp κ hκ ι ↔ lpNorm p z.snd ≤ z.fst / κ := by
  rw [lpBallLiftedCone_def, ProperCone.mem_liftedCone_iff]
  constructor
  · rintro (⟨h₀, h₁⟩ | ⟨hpos, hmem⟩)
    · rw [h₀, h₁, lpNorm_zero, zero_div]
    · rw [mem_lpBall_iff, lpNorm_smul hp, abs_of_pos (div_pos hκ hpos)] at hmem
      have hmul := mul_le_mul_of_nonneg_left hmem (div_nonneg hpos.le hκ.le)
      rwa [show (z.fst / κ) * ((κ / z.fst) * lpNorm p z.snd) = lpNorm p z.snd by
        field_simp [hκ.ne', hpos.ne'], mul_one] at hmul
  · intro hle
    have hfst_nn : 0 ≤ z.fst := (div_nonneg_iff.mp ((lpNorm_nonneg p z.snd).trans hle)).elim
      (·.1) (fun h ↦ absurd h.2 (not_le.mpr hκ))
    rcases eq_or_lt_of_le hfst_nn with h0 | hpos
    · exact Or.inl ⟨h0.symm, (lpNorm_eq_zero_iff hp).mp
        (le_antisymm (hle.trans_eq (by rw [← h0, zero_div])) (lpNorm_nonneg p z.snd))⟩
    · refine Or.inr ⟨hpos, ?_⟩
      rw [mem_lpBall_iff, lpNorm_smul hp, abs_of_pos (div_pos hκ hpos)]
      have hmul := mul_le_mul_of_nonneg_left hle (div_pos hκ hpos).le
      rwa [show (κ / z.fst) * (z.fst / κ) = 1 by field_simp [hκ.ne', hpos.ne']] at hmul

private lemma toReal_holderConjugate {p q : ENNReal} (hp : 1 ≤ p) (hp1 : p ≠ 1) (hptop : p ≠ ⊤)
    (hpq : p⁻¹ + q⁻¹ = 1) :
    0 < p.toReal ∧ 0 < q.toReal ∧ p.toReal.HolderConjugate q.toReal := by
  have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
  have hq_ne0 : q ≠ 0 := by
    rintro rfl; simp only [ENNReal.inv_zero, add_top] at hpq; exact ENNReal.top_ne_one hpq
  have hq_ne_top : q ≠ ⊤ := by
    rintro rfl; simp only [ENNReal.inv_top, add_zero] at hpq
    exact hp1 (by simpa using congrArg Inv.inv hpq)
  have hconj_eq : p.toReal⁻¹ + q.toReal⁻¹ = 1 := by
    have h1 := congrArg ENNReal.toReal hpq
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (lt_trans zero_lt_one hp_gt).ne')
      (ENNReal.inv_ne_top.mpr hq_ne0), ENNReal.toReal_inv, ENNReal.toReal_inv,
      ENNReal.toReal_one] at h1
  exact ⟨ENNReal.toReal_pos (lt_trans zero_lt_one hp_gt).ne' hptop,
    ENNReal.toReal_pos hq_ne0 hq_ne_top,
    Real.holderConjugate_iff.mpr ⟨by simpa using ENNReal.toReal_strict_mono hptop hp_gt, hconj_eq⟩⟩

private lemma dual_lpNorm_inner_le {p q : ENNReal} (hp : 1 ≤ p) (hpq : p⁻¹ + q⁻¹ = 1)
    (x y : EuclideanSpace ℝ ι) : inner ℝ x y ≤ lpNorm p x * lpNorm q y := by
  rw [PiLp.inner_apply]
  have hsum_abs : ∑ i : ι, inner ℝ (x i) (y i) ≤ ∑ i : ι, |x i| * |y i| :=
    Finset.sum_le_sum fun _ _ ↦ by
      rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
      exact (le_abs_self _).trans_eq (abs_mul _ _)
  refine hsum_abs.trans ?_
  by_cases hp1 : p = 1
  · subst hp1
    have hq : q = ⊤ := ENNReal.inv_eq_zero.mp (by simpa [inv_one] using hpq)
    subst hq; rw [lpNorm_one_eq_sum_abs, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (abs_le_lpNorm le_top y i) (abs_nonneg _)
  · by_cases hptop : p = ⊤
    · subst hptop
      have hq : q = 1 := by simpa using congrArg Inv.inv (show q⁻¹ = 1 by simpa using hpq)
      subst hq; rw [lpNorm_one_eq_sum_abs, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (abs_le_lpNorm le_top x i) (abs_nonneg _)
    · obtain ⟨hp_pos, hq_pos, hhc⟩ := toReal_holderConjugate hp hp1 hptop hpq
      let f : ι → NNReal := fun i ↦ ⟨|x i|, abs_nonneg _⟩
      let g : ι → NNReal := fun i ↦ ⟨|y i|, abs_nonneg _⟩
      have hcast : ((∑ i : ι, f i * g i : NNReal) : ℝ) ≤
          (((∑ i : ι, f i ^ p.toReal) ^ (1 / p.toReal) *
            (∑ i : ι, g i ^ q.toReal) ^ (1 / q.toReal) : NNReal) : ℝ) := by
        exact_mod_cast NNReal.inner_le_Lp_mul_Lq Finset.univ f g hhc
      rw [lpNorm_apply, lpNorm_apply, PiLp.norm_eq_sum hp_pos, PiLp.norm_eq_sum hq_pos]
      have hlhs : ((∑ i : ι, f i * g i : NNReal) : ℝ) = ∑ i : ι, |x i| * |y i| := by
        rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [NNReal.coe_mul]; rfl
      have hrhs : (((∑ i : ι, f i ^ p.toReal) ^ (1 / p.toReal) *
          (∑ i : ι, g i ^ q.toReal) ^ (1 / q.toReal) : NNReal) : ℝ) =
          (∑ i : ι, ‖WithLp.toLp p (WithLp.ofLp x) i‖ ^ p.toReal) ^ (1 / p.toReal) *
          (∑ i : ι, ‖WithLp.toLp q (WithLp.ofLp y) i‖ ^ q.toReal) ^ (1 / q.toReal) := by
        rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_sum, NNReal.coe_sum]
        simp_rw [NNReal.coe_rpow]; rfl
      linarith

private lemma exists_mem_lpBall_inner_eq_lpNorm {p q : ENNReal} (hp : 1 ≤ p) (hpq : p⁻¹ + q⁻¹ = 1)
    (y : EuclideanSpace ℝ ι) : ∃ x ∈ lpBall p ι, inner ℝ x y = lpNorm q y := by
  classical
  by_cases hq_zero : lpNorm q y = 0
  · exact ⟨0, zero_mem_lpBall p, by rw [inner_zero_left, hq_zero]⟩
  have hne_i : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h
    exact hq_zero (by rw [Subsingleton.elim y 0, lpNorm_zero])
  by_cases hp1 : p = 1
  · subst hp1
    have hq : q = ⊤ := ENNReal.inv_eq_zero.mp (by simpa [inv_one] using hpq)
    subst hq
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : ι ↦ |y i|)
      Finset.univ_nonempty
    have hsup : lpNorm ⊤ y = |y i₀| := by
      rw [lpNorm_top_eq_sup]
      exact le_antisymm (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i))
        (le_ciSup (Set.finite_range (fun i : ι ↦ |y i|)).bddAbove i₀)
    let s : ℝ := if 0 ≤ y i₀ then 1 else -1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_mul : y i₀ * s = |y i₀| := by
      dsimp [s]; split_ifs with h
      · rw [mul_one, abs_of_nonneg h]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    refine ⟨WithLp.toLp 2 (fun i ↦ if i = i₀ then s else 0),
      by rw [mem_lpBall_iff, lpNorm_one_eq_sum_abs]; simp [apply_ite, hs_abs],
      by rw [hsup, PiLp.inner_apply]; simp [RCLike.inner_apply, hs_mul]⟩
  · by_cases hptop : p = ⊤
    · subst hptop
      have hq : q = 1 := by simpa using congrArg Inv.inv (show q⁻¹ = 1 by simpa using hpq)
      subst hq
      refine ⟨WithLp.toLp 2 (fun i ↦ if 0 ≤ y i then (1 : ℝ) else -1), ?_, ?_⟩
      · rw [mem_lpBall_iff, lpNorm_top_eq_sup]
        exact ciSup_le fun _ ↦ by dsimp; split_ifs <;> norm_num
      · rw [lpNorm_one_eq_sum_abs, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, RCLike.conj_to_real]; dsimp; split_ifs with h
        · rw [mul_one, abs_of_nonneg h]
        · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
    · obtain ⟨hp_pos, hq_pos, hhc⟩ := toReal_holderConjugate hp hp1 hptop hpq
      let f : ι → NNReal := fun i ↦ ⟨|y i|, abs_nonneg _⟩
      obtain ⟨⟨g, hg, hsum_eq⟩, _⟩ := NNReal.isGreatest_Lp Finset.univ f hhc.symm
      let x : EuclideanSpace ℝ ι := WithLp.toLp 2
        (fun i ↦ (if 0 ≤ y i then (1 : ℝ) else -1) * (g i : ℝ))
      have hx_abs : ∀ i, |x i| = (g i : ℝ) := fun i ↦ by
        dsimp [x]; rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg (g i))]; split_ifs <;> norm_num
      refine ⟨x, ?_, ?_⟩
      · rw [mem_lpBall_iff, lpNorm_apply, PiLp.norm_eq_sum hp_pos]
        have hsum_le : ∑ i : ι, ‖WithLp.toLp p (WithLp.ofLp x) i‖ ^ p.toReal ≤ 1 := by
          have h1 : ∑ i : ι, ((g i : ℝ) ^ p.toReal) ≤ 1 := by exact_mod_cast hg
          simpa [Real.norm_eq_abs, hx_abs] using h1
        exact Real.rpow_le_one (Finset.sum_nonneg fun _ _ ↦ by positivity) hsum_le (by positivity)
      · rw [PiLp.inner_apply, lpNorm_apply, PiLp.norm_eq_sum hq_pos]
        have hinner_eq : ∑ i : ι, inner ℝ (x i) (y i) = ∑ i : ι, |y i| * (g i : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [RCLike.inner_apply, RCLike.conj_to_real]; dsimp [x]; split_ifs with h
            · rw [one_mul, abs_of_nonneg h]
            · rw [abs_of_neg (lt_of_not_ge h)]; ring
        have hcast : ((∑ i : ι, f i * g i : NNReal) : ℝ) =
            (((∑ i : ι, f i ^ q.toReal) ^ (1 / q.toReal) : NNReal) : ℝ) := by
          exact_mod_cast hsum_eq
        have hlhs : ((∑ i : ι, f i * g i : NNReal) : ℝ) = ∑ i : ι, |y i| * (g i : ℝ) := by
          rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [NNReal.coe_mul]; rfl
        have hrhs : (((∑ i : ι, f i ^ q.toReal) ^ (1 / q.toReal) : NNReal) : ℝ) =
            (∑ i : ι, ‖WithLp.toLp q (WithLp.ofLp y) i‖ ^ q.toReal) ^ (1 / q.toReal) := by
          rw [NNReal.coe_rpow, NNReal.coe_sum]; simp_rw [NNReal.coe_rpow]; rfl
        linarith

/-- **Polar cone of the lifted $\ell_p$-ball cone**: for all `p, q : ENNReal` with `1 ≤ p` and
`p⁻¹ + q⁻¹ = 1`, `y ∈ (lpBallLiftedCone p hp κ hκ ι).polar` if and only if
`lpNorm q y.snd ≤ -(κ * y.fst)`. -/
theorem mem_polar_lpBallLiftedCone_iff {p q : ENNReal} {hp : 1 ≤ p} (hpq : p⁻¹ + q⁻¹ = 1)
    {κ : ℝ} {hκ : 0 < κ} {y : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    y ∈ (lpBallLiftedCone p hp κ hκ ι).polar ↔ lpNorm q y.snd ≤ -(κ * y.fst) := by
  rw [lpBallLiftedCone_def, ProperCone.mem_polar_liftedCone_iff]
  constructor
  · intro h; obtain ⟨x, hx, hinner⟩ := exists_mem_lpBall_inner_eq_lpNorm hp hpq y.snd
    linarith [h x hx]
  · intro hle x hx
    have hcs := dual_lpNorm_inner_le hp hpq x y.snd
    have hprod := mul_le_of_le_one_left (lpNorm_nonneg q y.snd) (mem_lpBall_iff.mp hx)
    linarith

end LpBallCone

/-! ### 2. Closed-form $O(n)$ projection for the $\ell_2$ ball -/

section L2BallCone

/-- In any real normed space `E`, lifting `Metric.closedBall 0 1` at height `1` produces
`ProperCone.secondOrderCone E`. -/
theorem liftedCone_closedBall_one_eq_secondOrderCone {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ProperCone.liftedCone (E := E) 1 zero_lt_one (convex_closedBall (0 : E) 1)
      Metric.isClosed_closedBall Metric.isBounded_closedBall = ProperCone.secondOrderCone E := by
  ext z; rw [ProperCone.mem_liftedCone_iff, ProperCone.mem_secondOrderCone_iff]
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · rcases h with ⟨h₀, h₁⟩ | ⟨hpos, hmem⟩
    · simp [h₀, h₁]
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le), one_div] at hmem
      exact (inv_mul_le_one₀ hpos).mp hmem
  · rcases eq_or_lt_of_le ((norm_nonneg z.snd).trans hle) with h0 | hpos
    · exact Or.inl ⟨h0.symm, norm_le_zero_iff.mp (hle.trans_eq h0.symm)⟩
    · exact Or.inr ⟨hpos, by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (div_nonneg zero_le_one hpos.le), one_div, inv_mul_le_one₀ hpos]
        exact hle⟩

/-- On `EuclideanSpace ℝ ι`, `lpBallLiftedCone 2 _ 1 _ ι` equals
`ProperCone.secondOrderCone (EuclideanSpace ℝ ι)`. -/
theorem lpBallLiftedCone_two_eq_secondOrderCone (ι : Type*) [Fintype ι] :
    lpBallLiftedCone 2 (by norm_num) 1 zero_lt_one ι =
      ProperCone.secondOrderCone (EuclideanSpace ℝ ι) := by
  ext z
  rw [mem_lpBallLiftedCone_iff, ProperCone.mem_secondOrderCone_iff, lpNorm_two_eq_norm, div_one]

/-- **Closed-form $O(n)$ projection for the lifted $\ell_2$-ball cone**: exact three-branch
spectral projection formula on `EuclideanSpace ℝ ι`. -/
theorem l2BallCone_proj_eq {ι : Type*} [Fintype ι] (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :
    (lpBallLiftedCone 2 (by norm_num) 1 zero_lt_one ι).proj u =
      if ‖u.snd‖ ≤ u.fst then u
      else if u.fst ≤ -‖u.snd‖ then 0
      else ((u.fst + ‖u.snd‖) / 2) • WithLp.toLp 2 (1, ‖u.snd‖⁻¹ • u.snd) := by
  rw [lpBallLiftedCone_two_eq_secondOrderCone]; exact ProperCone.secondOrderCone_proj_eq u

end L2BallCone

/-! ### 3. Exact $O(n \log n)$ projection for $\ell_\infty$ and $\ell_1$ balls -/

section LinfAndL1Projection

/-- Parameterized $\ell_\infty$-epigraph cone `{z | lpNorm ⊤ z.snd / c ≤ z.fst}` for slope
`c > 0`, equivalently `{z | lpNorm ⊤ z.snd ≤ c * z.fst}`. -/
noncomputable def linfCone (c : ℝ) (hc : 0 < c) (ι : Type*) [Fintype ι] :
    ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) where
  carrier := {z | lpNorm ⊤ z.snd / c ≤ z.fst}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.add_fst, WithLp.add_snd] at ha hb ⊢
    calc lpNorm ⊤ (a.snd + b.snd) / c
        ≤ (lpNorm ⊤ a.snd + lpNorm ⊤ b.snd) / c :=
          div_le_div_of_nonneg_right (lpNorm_add_le le_top _ _) hc.le
      _ = lpNorm ⊤ a.snd / c + lpNorm ⊤ b.snd / c := add_div _ _ _
      _ ≤ a.fst + b.fst := add_le_add ha hb
  zero_mem' := by simp
  smul_mem' s {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change lpNorm ⊤ (s.1 • a.snd) / c ≤ s.1 * a.fst
    rw [lpNorm_smul le_top, abs_of_nonneg s.2, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ha s.2
  isClosed' :=
    isClosed_le (((continuous_lpNorm le_top).comp (WithLp.sndL 2 ℝ ℝ _).continuous).div_const c)
      (WithLp.fstL 2 ℝ ℝ _).continuous

theorem linfCone_def (c : ℝ) (hc : 0 < c) (ι : Type*) [Fintype ι] :
    (linfCone c hc ι : Set (WithLp 2 (ℝ × EuclideanSpace ℝ ι))) =
      {z | lpNorm ⊤ z.snd / c ≤ z.fst} := rfl
@[simp, grind =] theorem mem_linfCone_iff {c : ℝ} {hc : 0 < c} {ι : Type*} [Fintype ι]
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    z ∈ linfCone c hc ι ↔ lpNorm ⊤ z.snd ≤ c * z.fst := by
  change lpNorm ⊤ z.snd / c ≤ z.fst ↔ _; rw [div_le_iff₀ hc, mul_comm]

/-- The lifted $\ell_\infty$-ball cone at height `κ > 0` equals `linfCone κ⁻¹`. -/
theorem lpBallLiftedCone_top_eq_linfCone {κ : ℝ} (hκ : 0 < κ) (ι : Type*) [Fintype ι] :
    lpBallLiftedCone ⊤ le_top κ hκ ι = linfCone κ⁻¹ (inv_pos.mpr hκ) ι := by
  ext z; rw [mem_lpBallLiftedCone_iff, mem_linfCone_iff, div_eq_inv_mul]

/-- Polar cone characterization of `linfCone c hc ι`:
`y ∈ (linfCone c hc ι).polar ↔ c * ∑ i, |y.snd i| ≤ -y.fst`. -/
theorem mem_polar_linfCone_iff {c : ℝ} {hc : 0 < c} {ι : Type*} [Fintype ι]
    {y : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    y ∈ (linfCone c hc ι).polar ↔ c * ∑ i, |y.snd i| ≤ -y.fst := by
  have heq : linfCone c hc ι = lpBallLiftedCone ⊤ le_top c⁻¹ (inv_pos.mpr hc) ι := by
    rw [lpBallLiftedCone_top_eq_linfCone]; simp
  rw [heq, mem_polar_lpBallLiftedCone_iff (by simp : (⊤ : ENNReal)⁻¹ + (1 : ENNReal)⁻¹ = 1),
    lpNorm_one_eq_sum_abs]
  exact ⟨fun h ↦ by
    have hmul := mul_le_mul_of_nonneg_left h hc.le
    rwa [show c * -(c⁻¹ * y.fst) = -y.fst by field_simp [hc.ne']] at hmul, fun h ↦ by
    have hmul := mul_le_mul_of_nonneg_left h (inv_pos.mpr hc).le
    rwa [show c⁻¹ * (c * ∑ i, |y.snd i|) = ∑ i, |y.snd i| by field_simp [hc.ne'], mul_neg] at hmul⟩

/-- Sign-flip equivalence identifying `(lpBallLiftedCone 1 _ 1 _ ι).polar` with `linfCone 1`. -/
theorem mem_polar_lpBallLiftedCone_one_iff {ι : Type*} [Fintype ι]
    {y : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    y ∈ (lpBallLiftedCone 1 le_rfl 1 zero_lt_one ι).polar ↔
      WithLp.toLp 2 (-y.fst, y.snd) ∈ linfCone 1 zero_lt_one ι := by
  rw [mem_polar_lpBallLiftedCone_iff (by simp : (1 : ENNReal)⁻¹ + (⊤ : ENNReal)⁻¹ = 1),
    mem_linfCone_iff]; simp

/-- Strictly increasing piecewise-linear dual-equation function
`t ↦ t - c * ∑ i, max (|u.snd i| - c * t) 0` used by `linfConeProjFast`. -/
def linfBreakFn {n : ℕ} (c : ℝ) (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (t : ℝ) : ℝ :=
  t - c * ∑ i : Fin n, max (|u.snd i| - c * t) 0
theorem linfBreakFn_def {n : ℕ} (c : ℝ) (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    linfBreakFn c u = fun t ↦ t - c * ∑ i : Fin n, max (|u.snd i| - c * t) 0 := rfl
@[simp, grind =] theorem linfBreakFn_apply {n : ℕ} (c : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (t : ℝ) :
    linfBreakFn c u t = t - c * ∑ i : Fin n, max (|u.snd i| - c * t) 0 := rfl

private lemma linfBreakFn_strictMono {n : ℕ} {c : ℝ} (hc : 0 < c)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : StrictMono (linfBreakFn c u) := by
  intro t₁ t₂ ht; simp only [linfBreakFn_apply]
  have hsum : ∑ i : Fin n, max (|u.snd i| - c * t₂) 0 ≤
      ∑ i : Fin n, max (|u.snd i| - c * t₁) 0 :=
    Finset.sum_le_sum fun _ _ ↦ max_le_max_right 0 (by nlinarith)
  nlinarith

private lemma boxClip_abs_le {r a : ℝ} (hr : 0 ≤ r) : |min r (max (-r) a)| ≤ r :=
  abs_le.mpr ⟨le_min (by linarith) (le_max_left (-r) a), min_le_left _ _⟩

private lemma boxClip_sub_abs_eq {r a : ℝ} (hr : 0 ≤ r) :
    |a - min r (max (-r) a)| = max (|a| - r) 0 := by
  rcases le_total a (-r) with h1 | h1
  · rw [max_eq_left h1, min_eq_right (by linarith : -r ≤ r),
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_total a r with h2 | h2
    · rw [max_eq_right h1, min_eq_right h2, sub_self, abs_zero]
      exact (max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩))).symm
    · rw [max_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith), max_eq_left (by linarith)]

private lemma boxClip_sub_mul_eq {r a : ℝ} (hr : 0 ≤ r) :
    (a - min r (max (-r) a)) * min r (max (-r) a) = r * max (|a| - r) 0 := by
  rcases le_total a (-r) with h1 | h1
  · rw [max_eq_left h1, min_eq_right (by linarith : -r ≤ r),
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  · rcases le_total a r with h2 | h2
    · rw [max_eq_right h1, min_eq_right h2, sub_self, zero_mul,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩)), mul_zero]
    · rw [max_eq_right h1, min_eq_left h2, abs_of_nonneg (by linarith),
        max_eq_left (by linarith)]; ring

/-- Active-set scalar threshold `tStar` computed by sorting `|u.snd i|` decreasingly via
`Tuple.sortDesc` and averaging the active prefix
`S = {j | u.fst ≤ linfBreakFn c u (|u.snd (σ j)| / c)}`. -/
noncomputable def linfConeScalar {n : ℕ} (c : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : ℝ :=
  let σ := Tuple.sortDesc (fun i : Fin n ↦ |u.snd i|)
  let S := Finset.univ.filter (fun j : Fin n ↦ u.fst ≤ linfBreakFn c u (|u.snd (σ j)| / c))
  (u.fst + c * ∑ j ∈ S, |u.snd (σ j)|) / (1 + (S.card : ℝ) * c ^ 2)
theorem linfConeScalar_def {n : ℕ} (c : ℝ) :
    linfConeScalar (n := n) c = fun u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ↦
      let σ := Tuple.sortDesc (fun i : Fin n ↦ |u.snd i|)
      let S := Finset.univ.filter (fun j : Fin n ↦ u.fst ≤ linfBreakFn c u (|u.snd (σ j)| / c))
      (u.fst + c * ∑ j ∈ S, |u.snd (σ j)|) / (1 + (S.card : ℝ) * c ^ 2) := rfl
@[simp, grind =] theorem linfConeScalar_apply {n : ℕ} (c : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    linfConeScalar c u =
      let σ := Tuple.sortDesc (fun i : Fin n ↦ |u.snd i|)
      let S := Finset.univ.filter (fun j : Fin n ↦ u.fst ≤ linfBreakFn c u (|u.snd (σ j)| / c))
      (u.fst + c * ∑ j ∈ S, |u.snd (σ j)|) / (1 + (S.card : ℝ) * c ^ 2) := rfl

/-- Exact $O(n \log n)$ sorting-and-prefix-sum projection onto `linfCone c hc (Fin n)`:
checks polar and primal membership first, otherwise computes `t = linfConeScalar c u` and
box-clips `u.snd` to `[-c * t, c * t]`. -/
noncomputable def linfConeProjFast {n : ℕ} (c : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  if u.fst + c * ∑ i, |u.snd i| ≤ 0 then 0
  else if lpNorm ⊤ u.snd ≤ c * u.fst then u
  else
    let t := linfConeScalar c u
    WithLp.toLp 2 (t, WithLp.toLp 2 (fun i ↦ min (c * t) (max (-(c * t)) (u.snd i))))
theorem linfConeProjFast_def {n : ℕ} (c : ℝ) :
    linfConeProjFast (n := n) c = fun u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) ↦
      if u.fst + c * ∑ i, |u.snd i| ≤ 0 then 0
      else if lpNorm ⊤ u.snd ≤ c * u.fst then u
      else
        let t := linfConeScalar c u
        WithLp.toLp 2 (t, WithLp.toLp 2 (fun i ↦ min (c * t) (max (-(c * t)) (u.snd i)))) := rfl
@[simp, grind =] theorem linfConeProjFast_apply {n : ℕ} (c : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    linfConeProjFast c u =
      if u.fst + c * ∑ i, |u.snd i| ≤ 0 then 0
      else if lpNorm ⊤ u.snd ≤ c * u.fst then u
      else
        let t := linfConeScalar c u
        WithLp.toLp 2 (t, WithLp.toLp 2 (fun i ↦ min (c * t) (max (-(c * t)) (u.snd i)))) := rfl

/-- Exact correctness of `linfConeProjFast`: for all `c > 0` and all `u`,
`linfConeProjFast c u = (linfCone c hc (Fin n)).proj u`. -/
theorem linfConeProjFast_eq_proj {n : ℕ} {c : ℝ} (hc : 0 < c)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    linfConeProjFast c u = (linfCone c hc (Fin n)).proj u := by
  rw [linfConeProjFast_apply]
  split_ifs with hpol hprim
  · symm; rw [ProperCone.proj_eq_zero_iff, mem_polar_linfCone_iff]; linarith
  · exact (ProperCone.proj_of_mem (mem_linfCone_iff.mpr hprim)).symm
  · push Not at hpol hprim
    rw [linfConeScalar_apply]
    set σ : Equiv.Perm (Fin n) := Tuple.sortDesc (fun i : Fin n ↦ |u.snd i|)
    set a : Fin n → ℝ := fun j ↦ |u.snd (σ j)|
    have ha_anti : Antitone a := Tuple.antitone_sortDesc (fun i : Fin n ↦ |u.snd i|)
    set S : Finset (Fin n) :=
      Finset.univ.filter (fun j : Fin n ↦ u.fst ≤ linfBreakFn c u (a j / c))
    set denom : ℝ := 1 + (S.card : ℝ) * c ^ 2
    have hdenom_pos : 0 < denom := by positivity
    set tStar : ℝ := (u.fst + c * ∑ j ∈ S, a j) / denom
    have hsum_perm : ∀ f : ℝ → ℝ, ∑ i : Fin n, f |u.snd i| = ∑ j : Fin n, f (a j) := fun f ↦
      (Equiv.sum_comp σ (fun i : Fin n ↦ f |u.snd i|)).symm
    have hlinf_eq_sum : ∀ t : ℝ,
        linfBreakFn c u t = t - c * ∑ j : Fin n, max (a j - c * t) 0 := fun t ↦ by
      rw [linfBreakFn_apply, hsum_perm (fun r ↦ max (r - c * t) 0)]
    have hdm : ∀ r : ℝ, denom * (r / c) = r / c + (S.card : ℝ) * c * r := fun r ↦ by
      dsimp only [denom]; field_simp [hc.ne']
    have hS_down : ∀ {j₁ j₂ : Fin n}, j₁ ≤ j₂ → j₂ ∈ S → j₁ ∈ S := fun hle hj₂ ↦ by
      rw [Finset.mem_filter] at hj₂ ⊢
      exact ⟨Finset.mem_univ _, hj₂.2.trans ((linfBreakFn_strictMono hc u).monotone
        (div_le_div_of_nonneg_right (ha_anti hle) hc.le))⟩
    have ht_le_of_mem : ∀ j ∈ S, c * tStar ≤ a j := fun j hj ↦ by
      have hj_ineq : u.fst ≤ linfBreakFn c u (a j / c) := (Finset.mem_filter.mp hj).2
      rw [hlinf_eq_sum, mul_div_cancel₀ _ hc.ne'] at hj_ineq
      have hterm_ge : ∑ l ∈ S, (a l - a j) ≤ ∑ l : Fin n, max (a l - a j) 0 :=
        (Finset.sum_le_sum fun _ _ ↦ le_max_left _ _).trans
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hterm_ge
      exact (le_div_iff₀' hc).mp
        ((div_le_iff₀ hdenom_pos).mpr (by nlinarith [hterm_ge, hdm (a j)]))
    have hlt_of_not_mem : ∀ j : Fin n, j ∉ S → a j < c * tStar := fun j hj ↦ by
      have hSc_ne : Sᶜ.Nonempty := ⟨j, Finset.mem_compl.mpr hj⟩
      let j₀ : Fin n := Sᶜ.min' hSc_ne
      have hj₀_not_S : j₀ ∉ S := Finset.mem_compl.mp (Finset.min'_mem Sᶜ hSc_ne)
      have hj₀_le : ∀ l : Fin n, l ∉ S → j₀ ≤ l := fun l hl ↦
        Finset.min'_le Sᶜ l (Finset.mem_compl.mpr hl)
      have hj₀_lt : linfBreakFn c u (a j₀ / c) < u.fst :=
        lt_of_not_ge fun h ↦ hj₀_not_S (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, h⟩)
      rw [hlinf_eq_sum, mul_div_cancel₀ _ hc.ne'] at hj₀_lt
      have hsum_eq : ∑ l : Fin n, max (a l - a j₀) 0 = ∑ l ∈ S, (a l - a j₀) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · refine Finset.sum_congr rfl fun l hl ↦ max_eq_left (sub_nonneg.mpr (ha_anti ?_))
          by_contra hgt; exact hj₀_not_S (hS_down (le_of_lt (not_le.mp hgt)) hl)
        · intro l _ hl; exact max_eq_right (sub_nonpos.mpr (ha_anti (hj₀_le l hl)))
      rw [hsum_eq, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hj₀_lt
      exact (ha_anti (hj₀_le j hj)).trans_lt
        ((div_lt_iff₀' hc).mp ((lt_div_iff₀ hdenom_pos).mpr (by nlinarith [hdm (a j₀)])))
    have ht_pos : 0 < tStar := by
      by_cases hall : S = Finset.univ
      · exact div_pos (by rw [hall, ← hsum_perm (fun r ↦ r)]; exact hpol) hdenom_pos
      · obtain ⟨j, hj⟩ : (Sᶜ : Finset (Fin n)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun h ↦ hall (by simpa using congrArg Compl.compl h)
        exact pos_of_mul_pos_right
          ((abs_nonneg (u.snd (σ j))).trans_lt (hlt_of_not_mem j (Finset.mem_compl.mp hj))) hc.le
    have hr_nn : 0 ≤ c * tStar := (mul_pos hc ht_pos).le
    have hbreak_eq : c * ∑ i : Fin n, max (|u.snd i| - c * tStar) 0 = tStar - u.fst := by
      rw [hsum_perm (fun r ↦ max (r - c * tStar) 0)]
      have hsum_act : ∑ j : Fin n, max (a j - c * tStar) 0 = ∑ j ∈ S, (a j - c * tStar) := by
        rw [← Finset.sum_subset (Finset.subset_univ S)]
        · exact Finset.sum_congr rfl fun j hj ↦ max_eq_left (sub_nonneg.mpr (ht_le_of_mem j hj))
        · intro j _ hj; exact max_eq_right (sub_nonpos.mpr (hlt_of_not_mem j hj).le)
      rw [hsum_act, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have ht_mul : denom * tStar = u.fst + c * ∑ j ∈ S, a j := mul_div_cancel₀ _ hdenom_pos.ne'
      dsimp only [denom] at ht_mul; nlinarith
    set p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
      WithLp.toLp 2 (tStar, WithLp.toLp 2 (fun i ↦ min (c * tStar) (max (-(c * tStar)) (u.snd i))))
    rw [ProperCone.eq_proj_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_linfCone_iff, lpNorm_top_eq_sup]
      by_cases hne_fin : Nonempty (Fin n)
      · exact ciSup_le fun _ ↦ boxClip_abs_le hr_nn
      · rw [not_nonempty_iff] at hne_fin; simpa [p] using hr_nn
    · rw [WithLp.prod_inner_apply]
      change inner ℝ (u.fst - tStar) tStar + inner ℝ (u.snd - p.snd) p.snd = 0
      rw [RCLike.inner_apply, RCLike.conj_to_real, PiLp.inner_apply]
      have hsnd_sum : ∑ i : Fin n, inner ℝ ((u.snd - p.snd) i) (p.snd i) =
          tStar * (c * ∑ i : Fin n, max (|u.snd i| - c * tStar) 0) := by
        simp only [show ∀ i : Fin n, inner ℝ ((u.snd - p.snd) i) (p.snd i) =
          (c * tStar) * max (|u.snd i| - c * tStar) 0 from fun i ↦ by
            rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm, PiLp.sub_apply]
            exact boxClip_sub_mul_eq hr_nn, ← Finset.mul_sum]; ring
      rw [hsnd_sum, hbreak_eq]; ring
    · rw [mem_polar_linfCone_iff]
      have hcoord : ∑ i : Fin n, |(u - p).snd i| = ∑ i : Fin n, max (|u.snd i| - c * tStar) 0 :=
        Finset.sum_congr rfl fun _ _ ↦ boxClip_sub_abs_eq hr_nn
      change c * ∑ i, |(u - p).snd i| ≤ -(u.fst - tStar)
      rw [hcoord, hbreak_eq]; linarith

/-- Exact $O(n \log n)$ projection onto `lpBallLiftedCone ⊤ le_top κ hκ (Fin n)` for any height
`κ > 0` (including the repaired `κ = √n` for `0 < n`). -/
noncomputable def linfBallConeProjFast {n : ℕ} (κ : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  linfConeProjFast κ⁻¹ u
theorem linfBallConeProjFast_def {n : ℕ} (κ : ℝ) :
    linfBallConeProjFast (n := n) κ = linfConeProjFast κ⁻¹ := rfl
@[simp, grind =] theorem linfBallConeProjFast_apply {n : ℕ} (κ : ℝ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    linfBallConeProjFast κ u = linfConeProjFast κ⁻¹ u := rfl

/-- Exact correctness of `linfBallConeProjFast` for all `κ > 0`. -/
theorem linfBallConeProjFast_eq_proj {n : ℕ} {κ : ℝ} (hκ : 0 < κ)
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    linfBallConeProjFast κ u = (lpBallLiftedCone ⊤ le_top κ hκ (Fin n)).proj u := by
  rw [linfBallConeProjFast_apply, lpBallLiftedCone_top_eq_linfCone]
  exact linfConeProjFast_eq_proj (inv_pos.mpr hκ) u

/-- Exact $O(n \log n)$ projection onto `lpBallLiftedCone 1 _ 1 _ (Fin n)` via Moreau's
decomposition and `linfConeProjFast 1`. -/
noncomputable def l1BallConeProjFast {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  let p := linfConeProjFast 1 (WithLp.toLp 2 (-u.fst, u.snd))
  u - WithLp.toLp 2 (-p.fst, p.snd)
theorem l1BallConeProjFast_def {n : ℕ} :
    l1BallConeProjFast (n := n) = fun u ↦
      let p := linfConeProjFast 1 (WithLp.toLp 2 (-u.fst, u.snd))
      u - WithLp.toLp 2 (-p.fst, p.snd) := rfl
@[simp, grind =] theorem l1BallConeProjFast_apply {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    l1BallConeProjFast u =
      let p := linfConeProjFast 1 (WithLp.toLp 2 (-u.fst, u.snd))
      u - WithLp.toLp 2 (-p.fst, p.snd) := rfl

/-- Exact correctness of `l1BallConeProjFast` for all `u`. -/
theorem l1BallConeProjFast_eq_proj {n : ℕ} (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    l1BallConeProjFast u = (lpBallLiftedCone 1 le_rfl 1 zero_lt_one (Fin n)).proj u := by
  set K := lpBallLiftedCone 1 le_rfl 1 zero_lt_one (Fin n)
  set u' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (-u.fst, u.snd)
  set p := linfConeProjFast 1 u'
  have hp_proj : p = (linfCone 1 zero_lt_one (Fin n)).proj u' :=
    linfConeProjFast_eq_proj zero_lt_one u'
  set q : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (-p.fst, p.snd)
  have hq_polar : q = K.polar.proj u := by
    rw [ProperCone.eq_proj_iff_inner_le_zero]
    refine ⟨?_, fun y hy ↦ ?_⟩
    · rw [mem_polar_lpBallLiftedCone_one_iff,
        show WithLp.toLp 2 (-q.fst, q.snd) = p from prodLp_ext (by simp [q]) rfl, hp_proj]
      exact (linfCone 1 zero_lt_one (Fin n)).proj_mem u'
    · let y' : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) := WithLp.toLp 2 (-y.fst, y.snd)
      have hvi : inner ℝ (u' - p) (y' - p) ≤ 0 := by
        rw [hp_proj]
        exact ProperCone.inner_sub_proj_le_zero (mem_polar_lpBallLiftedCone_one_iff.mp hy)
      have hinner_eq : inner ℝ (u - q) (y - q) = inner ℝ (u' - p) (y' - p) := by
        rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        change inner ℝ (u.fst - q.fst) (y.fst - q.fst) + inner ℝ (u.snd - q.snd) (y.snd - q.snd) =
          inner ℝ (u'.fst - p.fst) (y'.fst - p.fst) + inner ℝ (u'.snd - p.snd) (y'.snd - p.snd)
        simp only [u', y', q, WithLp.toLp_fst, WithLp.toLp_snd, RCLike.inner_apply,
          RCLike.conj_to_real]; ring
      linarith
  have hmoreau := K.add_polar_proj_eq_self u
  rw [← hq_polar] at hmoreau; exact (eq_sub_of_add_eq hmoreau).symm

end LinfAndL1Projection

/-! ### 4. Helmert orthonormal basis and ellipsoidal confidence regions in the simplex -/

section ConfidenceRegions

/-- The `k`-th Helmert basis vector `v_k ∈ EuclideanSpace ℝ (Fin (m + 1))`:
`√((k + 1) / (k + 2)) * (1/(k + 1), ..., 1/(k + 1), -1, 0, ..., 0)`. -/
noncomputable def helmertVec (m : ℕ) (k : Fin m) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun j : Fin (m + 1) ↦
    if j.1 ≤ k.1 then Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2)) / ((k.1 : ℝ) + 1)
    else if j.1 = k.1 + 1 then -Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2))
    else 0
theorem helmertVec_def (m : ℕ) :
    helmertVec m = fun k ↦ WithLp.toLp 2 fun j : Fin (m + 1) ↦
      if j.1 ≤ k.1 then Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2)) / ((k.1 : ℝ) + 1)
      else if j.1 = k.1 + 1 then -Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2))
      else 0 := rfl
@[simp, grind =] theorem helmertVec_apply (m : ℕ) (k : Fin m) (j : Fin (m + 1)) :
    helmertVec m k j =
      if j.1 ≤ k.1 then Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2)) / ((k.1 : ℝ) + 1)
      else if j.1 = k.1 + 1 then -Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2))
      else 0 := rfl

private lemma card_filter_le_fin_succ (m : ℕ) (k : Fin m) :
    (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ k.1)).card = k.1 + 1 := by
  have heq : (Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ k.1)).image Fin.val =
      Finset.range (k.1 + 1) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨fun ⟨j, hj, hja⟩ ↦ by omega, fun ha ↦ ⟨⟨a, by omega⟩, ?_, rfl⟩⟩
    dsimp only; omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

private lemma sum_fn_helmertVec {m : ℕ} (k : Fin m) (F : ℝ → ℝ) (hF0 : F 0 = 0) :
    ∑ j : Fin (m + 1), F (helmertVec m k j) =
      F (-Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2))) +
        ((k.1 : ℝ) + 1) * F (Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2)) / ((k.1 : ℝ) + 1)) := by
  let A : Finset (Fin (m + 1)) := Finset.univ.filter (fun j : Fin (m + 1) ↦ j.1 ≤ k.1)
  let kNext : Fin (m + 1) := ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩
  have hcard_A : (A.card : ℝ) = (k.1 : ℝ) + 1 := by exact_mod_cast card_filter_le_fin_succ m k
  rw [← Finset.sum_subset (Finset.subset_univ (insert kNext A))]
  · rw [Finset.sum_insert (by simp [A, kNext]),
      show helmertVec m k kNext = -Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2)) by
        simp [helmertVec_apply, kNext]]
    have hA : ∑ j ∈ A, F (helmertVec m k j) =
        ∑ _j ∈ A, F (Real.sqrt (((k.1 : ℝ) + 1) / ((k.1 : ℝ) + 2)) / ((k.1 : ℝ) + 1)) :=
      Finset.sum_congr rfl fun j hj ↦ by simp [helmertVec_apply, (Finset.mem_filter.mp hj).2]
    rw [hA, Finset.sum_const, nsmul_eq_mul, hcard_A]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, A, kNext,
      not_or] at hj
    have hne : j.1 ≠ k.1 + 1 := fun h ↦ hj.1 (Fin.ext h)
    simp [helmertVec_apply, hj.2, hne, hF0]

/-- Every Helmert basis vector lies in the zero-sum hyperplane `{v | ∑ j, v j = 0}`. -/
theorem sum_helmertVec_eq_zero (m : ℕ) (k : Fin m) :
    ∑ j : Fin (m + 1), helmertVec m k j = 0 := by
  have h := sum_fn_helmertVec k id rfl
  have hne : ((k.1 : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [id] at h; rw [h]; field_simp [hne]; ring

/-- The Helmert vectors `helmertVec m` form an orthonormal family in
`EuclideanSpace ℝ (Fin (m + 1))`. -/
theorem orthonormal_helmertVec (m : ℕ) : Orthonormal ℝ (helmertVec m) := by
  rw [orthonormal_iff_ite]; intro k₁ k₂
  by_cases hEq : k₁ = k₂
  · subst hEq; simp only [↓reduceIte]
    have hsum : inner ℝ (helmertVec m k₁) (helmertVec m k₁) =
        ∑ j : Fin (m + 1), (helmertVec m k₁ j) ^ 2 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [RCLike.inner_apply, RCLike.conj_to_real, sq]
    rw [hsum, sum_fn_helmertVec k₁ (· ^ 2) (by norm_num)]
    have hr : 0 < (k₁.1 : ℝ) + 1 := by positivity
    have hr2 : 0 < (k₁.1 : ℝ) + 2 := by positivity
    rw [neg_sq, div_pow, Real.sq_sqrt (div_nonneg hr.le hr2.le)]
    field_simp [hr.ne', hr2.ne']; ring
  · simp only [hEq, ↓reduceIte]
    have horth_lt : ∀ a b : Fin m, a.1 < b.1 → inner ℝ (helmertVec m a) (helmertVec m b) = 0 := by
      intro a b hab
      let c : ℝ := Real.sqrt (((b.1 : ℝ) + 1) / ((b.1 : ℝ) + 2)) / ((b.1 : ℝ) + 1)
      have hsum : inner ℝ (helmertVec m a) (helmertVec m b) =
          c * ∑ j : Fin (m + 1), helmertVec m a j := by
        rw [PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, RCLike.conj_to_real]
        by_cases hj : j.1 ≤ a.1 + 1
        · simp [helmertVec_apply, show j.1 ≤ b.1 by omega, c]
        · simp [helmertVec_apply, show ¬ j.1 ≤ a.1 by omega, show j.1 ≠ a.1 + 1 by omega]
      rw [hsum, sum_helmertVec_eq_zero, mul_zero]
    rcases Nat.lt_or_gt.mp (Fin.val_ne_of_ne hEq) with h | h
    · exact horth_lt k₁ k₂ h
    · rw [real_inner_comm]; exact horth_lt k₂ k₁ h

/-- Linear isometry `helmertMap m : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))`
mapping `s ↦ ∑ k : Fin m, s k • helmertVec m k`. -/
noncomputable def helmertMap (m : ℕ) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun s := ∑ k : Fin m, s k • helmertVec m k
  map_add' s₁ s₂ := by simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r s := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
    mul_smul]
  norm_map' s := by
    change ‖∑ k : Fin m, s k • helmertVec m k‖ = ‖s‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.norm_sq_eq, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sum]
    have hsingle : ∀ l : Fin m, inner ℝ (s k • helmertVec m k) (s l • helmertVec m l) =
        if k = l then s k * s k else 0 := fun l ↦ by
      rw [real_inner_smul_left, real_inner_smul_right,
        (orthonormal_iff_ite.mp (orthonormal_helmertVec m)) k l]
      split_ifs with h
      · subst h; ring
      · ring
    simp [hsingle, Real.norm_eq_abs, sq]

theorem helmertMap_def (m : ℕ) :
    (helmertMap m : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) =
      fun s ↦ ∑ k : Fin m, s k • helmertVec m k := rfl
@[simp, grind =] theorem helmertMap_apply (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    helmertMap m s = ∑ k : Fin m, s k • helmertVec m k := rfl

/-- Every vector in the range of `helmertMap m` has coordinate sum `0`. -/
theorem sum_helmertMap_eq_zero (m : ℕ) (s : EuclideanSpace ℝ (Fin m)) :
    ∑ j : Fin (m + 1), helmertMap m s j = 0 := by
  rw [helmertMap_apply]
  have hcoord : ∀ j : Fin (m + 1),
      (∑ k : Fin m, s k • helmertVec m k) j = ∑ k : Fin m, s k * helmertVec m k j := fun j ↦
    (map_sum (EuclideanSpace.proj j) (fun k : Fin m ↦ s k • helmertVec m k) Finset.univ).trans
      (Finset.sum_congr rfl fun _ _ ↦ rfl)
  simp only [hcoord]; rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [← Finset.mul_sum, sum_helmertVec_eq_zero, mul_zero]

/-- The range of `helmertMap m` equals the zero-sum hyperplane `{v | ∑ j, v j = 0}`. -/
theorem range_helmertMap_eq_sum_zero (m : ℕ) :
    Set.range (helmertMap m) = {v : EuclideanSpace ℝ (Fin (m + 1)) | ∑ j, v j = 0} := by
  let sumLin : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ∑ j : Fin (m + 1), v j,
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib],
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hle : LinearMap.range (helmertMap m).toLinearMap ≤ LinearMap.ker sumLin := fun _ ⟨s, h⟩ ↦
    h ▸ sum_helmertMap_eq_zero m s
  have hsurj : Function.Surjective sumLin := fun r ↦
    ⟨WithLp.toLp 2 (fun j : Fin (m + 1) ↦ if j = 0 then r else 0), by simp [sumLin]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sumLin
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_euclideanSpace_fin] at hrn
  have hmap_dim : Module.finrank ℝ (LinearMap.range (helmertMap m).toLinearMap) = m := by
    rw [LinearMap.finrank_range_of_inj (helmertMap m).injective, finrank_euclideanSpace_fin]
  have heq_sub : LinearMap.range (helmertMap m).toLinearMap = LinearMap.ker sumLin :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  ext v; change v ∈ (LinearMap.range (helmertMap m).toLinearMap : Set _) ↔ sumLin v = 0
  rw [heq_sub]; rfl

/-- **Ellipsoidal confidence-region reparameterization** (repaired for Erratum 5): assuming
`0 ≤ ε`, `∑ j, x₀ j = 1`, and that `{x | ∑ j, x j = 1} ∩ Metric.closedBall x₀ ε` lies in
`Optimization.stdSimplex (Fin (m + 1))`, the confidence region equals the affine image of the
closed unit $\ell_2$-ball in `EuclideanSpace ℝ (Fin m)` under `s ↦ x₀ + ε • helmertMap m s`. -/
theorem confidenceRegion_eq_image_helmertMap {m : ℕ} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {ε : ℝ} (hε : 0 ≤ ε) (hx₀ : ∑ j, x₀ j = 1)
    (hsub : {x : EuclideanSpace ℝ (Fin (m + 1)) | ∑ j, x j = 1} ∩ Metric.closedBall x₀ ε ⊆
      Optimization.stdSimplex (Fin (m + 1))) :
    {x ∈ Optimization.stdSimplex (Fin (m + 1)) | ‖x - x₀‖ ≤ ε} =
      (fun s ↦ x₀ + ε • helmertMap m s) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  ext x; constructor
  · rintro ⟨hx_simp, hx_norm⟩
    rcases eq_or_lt_of_le hε with rfl | hε_pos
    · have hxeq : x = x₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hx_norm)
      exact ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [hxeq]⟩
    · obtain ⟨s, hs⟩ : ε⁻¹ • (x - x₀) ∈ Set.range (helmertMap m) := by
        rw [range_helmertMap_eq_sum_zero]
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
          ← Finset.mul_sum, Finset.sum_sub_distrib, hx_simp.2, hx₀, sub_self, mul_zero]
      refine ⟨s, ?_, by dsimp only; rw [hs, smul_inv_smul₀ hε_pos.ne', add_sub_cancel]⟩
      rw [Metric.mem_closedBall, dist_zero_right, ← (helmertMap m).norm_map s, hs, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hε), inv_mul_le_one₀ hε_pos]; exact hx_norm
  · rintro ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hs
    have hsum : ∑ j : Fin (m + 1), (x₀ + ε • helmertMap m s) j = 1 := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, sum_helmertMap_eq_zero, mul_zero, add_zero, hx₀]
    have hball : ‖(x₀ + ε • helmertMap m s) - x₀‖ ≤ ε := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε, (helmertMap m).norm_map s]
      exact mul_le_of_le_one_right hε hs
    exact ⟨hsub ⟨hsum, by rwa [Metric.mem_closedBall, dist_eq_norm]⟩, hball⟩

private lemma sInf_affine_image {S : Set ℝ} (hSne : S.Nonempty) (hSbdd : BddBelow S)
    {c₀ ε : ℝ} (hε : 0 ≤ ε) : sInf ((fun r ↦ c₀ + ε * r) '' S) = c₀ + ε * sInf S := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · have himg : (fun r : ℝ ↦ c₀ + 0 * r) '' S = {c₀} := by
      ext y; simp only [zero_mul, add_zero, Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ let ⟨r, hr⟩ := hSne; ⟨r, hr, hy.symm⟩⟩
    rw [himg, csInf_singleton, zero_mul, add_zero]
  · have hbdd' : BddBelow ((fun r ↦ c₀ + ε * r) '' S) := by
      obtain ⟨M, hM⟩ := hSbdd
      exact ⟨c₀ + ε * M, fun _ ⟨_, hr, h⟩ ↦ h ▸ by linarith [mul_le_mul_of_nonneg_left (hM hr) hε]⟩
    refine le_antisymm ?_ (le_csInf (hSne.image _) fun _ ⟨_, hr, h⟩ ↦
      h ▸ by linarith [mul_le_mul_of_nonneg_left (csInf_le hSbdd hr) hε])
    have hle : ∀ r ∈ S, (sInf ((fun r ↦ c₀ + ε * r) '' S) - c₀) / ε ≤ r := fun r hr ↦
      (div_le_iff₀' hε_pos).mpr (by linarith [csInf_le hbdd' ⟨r, hr, rfl⟩])
    linarith [(div_le_iff₀' hε_pos).mp (le_csInf hSne hle)]

/-- **Confidence-region regret reformulation**: for `X = (fun u ↦ x₀ + ε • helmertMap m u) '' B`
with `B = Metric.closedBall 0 1` and `0 ≤ ε`, the weighted regret on `X` along lifted iterates
equals `ε` times the weighted regret on `B` against `(helmertMap m).toLinearMap.adjoint (f t)`. -/
theorem confidenceRegion_weightedRegretMin_eq {m : ℕ} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {ε : ℝ} (hε : 0 ≤ ε) (T : ℕ) (ω : ℕ → ℝ) (f : ℕ → EuclideanSpace ℝ (Fin (m + 1)))
    (s : ℕ → EuclideanSpace ℝ (Fin m)) :
    let X : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
      (fun u ↦ x₀ + ε • helmertMap m u) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1
    weightedRegretMin T ω X f (fun t ↦ x₀ + ε • helmertMap m (s t)) =
      ε * weightedRegretMin T ω (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1)
        (fun t ↦ (helmertMap m).toLinearMap.adjoint (f t)) s := by
  intro X
  let c₀ : ℝ := ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) x₀
  let φ : EuclideanSpace ℝ (Fin m) → ℝ :=
    fun u ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ ((helmertMap m).toLinearMap.adjoint (f t)) u
  have hinner_adj : ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin m)),
      inner ℝ (f t) (helmertMap m u) =
        inner ℝ ((helmertMap m).toLinearMap.adjoint (f t)) u := fun t u ↦
    (LinearMap.adjoint_inner_left (helmertMap m).toLinearMap u (f t)).symm
  have hstep : ∀ (t : ℕ) (u : EuclideanSpace ℝ (Fin m)),
      ω t * inner ℝ (f t) (x₀ + ε • helmertMap m u) =
        ω t * inner ℝ (f t) x₀ +
          ε * (ω t * inner ℝ ((helmertMap m).toLinearMap.adjoint (f t)) u) := fun t u ↦ by
    rw [inner_add_right, real_inner_smul_right, hinner_adj]; ring
  have hlin : ∀ u : EuclideanSpace ℝ (Fin m),
      ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) (x₀ + ε • helmertMap m u) = c₀ + ε * φ u :=
    fun u ↦ by simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, c₀, φ]
  have himg : (fun z ↦ ∑ t ∈ Finset.range T, ω t * inner ℝ (f t) z) '' X =
      (fun r ↦ c₀ + ε * r) '' (φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) := by
    ext r; simp only [X, Set.mem_image]
    exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hr⟩ ↦ ⟨φ u, ⟨u, hu, rfl⟩, (hlin u).symm.trans hr⟩,
      fun ⟨_, ⟨u, hu, rfl⟩, hr⟩ ↦ ⟨x₀ + ε • helmertMap m u, ⟨u, hu, rfl⟩, (hlin u).trans hr⟩⟩
  have hBne : (φ '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty :=
    ⟨φ 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  have hBbdd := bddBelow_weightedInner_of_isCompact T ω (isCompact_closedBall 0 1)
    (fun t ↦ (helmertMap m).toLinearMap.adjoint (f t))
  rw [weightedRegretMin_apply, weightedRegretMin_apply, himg, sInf_affine_image hBne hBbdd hε]
  simp only [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, c₀, φ]; ring

end ConfidenceRegions

/-! ### 5. Section 4.4 Bisection reduction in complete real inner product spaces -/

section BisectionReduction

/-- **Conic projection as a perspective minimization**: in any complete real inner product space
`E`, for nonempty closed convex bounded `X ⊆ E`, `κ > 0`, and `u : WithLp 2 (ℝ × E)`, the squared
distance from `u` to `ProperCone.liftedCone` equals the infimum of
`(α * κ - u.fst) ^ 2 + ‖α • x - u.snd‖ ^ 2` over `α ≥ 0` and `x ∈ X`. -/
theorem liftedCone_dist_sq_eq_sInf {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {κ : ℝ} (hκ : 0 < κ) {X : Set E} (hX_ne : X.Nonempty)
    (hX_conv : Convex ℝ X) (hX_closed : IsClosed X) (hX_bdd : Bornology.IsBounded X)
    (u : WithLp 2 (ℝ × E)) :
    ‖(ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd).proj u - u‖ ^ 2 =
      sInf {r : ℝ | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X,
        r = (α * κ - u.fst) ^ 2 + ‖α • x - u.snd‖ ^ 2} := by
  set K := ProperCone.liftedCone κ hκ hX_conv hX_closed hX_bdd
  have hnorm_sq : ∀ z : WithLp 2 (ℝ × E),
      ‖z - u‖ ^ 2 = (z.fst - u.fst) ^ 2 + ‖z.snd - u.snd‖ ^ 2 := fun z ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hmem_iff : ∀ r : ℝ,
      r ∈ {r : ℝ | ∃ α : ℝ, 0 ≤ α ∧ ∃ x ∈ X,
          r = (α * κ - u.fst) ^ 2 + ‖α • x - u.snd‖ ^ 2} ↔
        ∃ z ∈ K, r = ‖z - u‖ ^ 2 := fun r ↦
    ⟨fun ⟨α, hα, x, hx, hr⟩ ↦ ⟨α • WithLp.toLp 2 (κ, x), ProperCone.mem_liftedCone_kappa_smul hα hx,
        by rw [hr, hnorm_sq]; simp [WithLp.smul_fst, WithLp.smul_snd]⟩,
     fun ⟨z, hz, hr⟩ ↦ by
        obtain ⟨α, hα, x, hx, rfl⟩ := (ProperCone.mem_liftedCone_iff_exists_smul hX_ne).mp hz
        exact ⟨α, hα, x, hx, by rw [hr, hnorm_sq]; simp [WithLp.smul_fst, WithLp.smul_snd]⟩⟩
  refine (IsLeast.csInf_eq ⟨(hmem_iff _).mpr ⟨K.proj u, K.proj_mem u, rfl⟩, fun r hr ↦ ?_⟩).symm
  obtain ⟨z, hz, rfl⟩ := (hmem_iff r).mp hr
  have hinf_le : ‖u - K.proj u‖ ≤ ‖u - z‖ := by
    rw [← K.infDist_eq_norm_sub_proj u, ← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem hz
  rw [norm_sub_rev (K.proj u) u, norm_sub_rev z u]
  exact pow_le_pow_left₀ (norm_nonneg _) hinf_le 2

/-- **Fixed-`α` subproblem reduction**: in any real normed space `E`, for fixed `α > 0`, a point `x`
minimizes `y ↦ (α * κ - u.fst) ^ 2 + ‖α • y - u.snd‖ ^ 2` over `X` if and only if `x` minimizes
`y ↦ ‖y - α⁻¹ • u.snd‖ ^ 2` over `X`. -/
theorem fixed_alpha_min_eq_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {κ α : ℝ} (hα : 0 < α) {X : Set E} (u : WithLp 2 (ℝ × E)) (x : E) :
    IsMinOn (fun y : E ↦ (α * κ - u.fst) ^ 2 + ‖α • y - u.snd‖ ^ 2) X x ↔
      IsMinOn (fun y : E ↦ ‖y - α⁻¹ • u.snd‖ ^ 2) X x := by
  have hscale : ∀ y : E, ‖α • y - u.snd‖ ^ 2 = α ^ 2 * ‖y - α⁻¹ • u.snd‖ ^ 2 := fun y ↦ by
    rw [show α • y - u.snd = α • (y - α⁻¹ • u.snd) by rw [smul_sub, smul_inv_smul₀ hα.ne'],
      norm_smul, Real.norm_of_nonneg hα.le, mul_pow]
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
  simp only [isMinOn_iff, hscale]
  exact ⟨fun h y hy ↦ by nlinarith [h y hy], fun h y hy ↦ by nlinarith [h y hy]⟩

end BisectionReduction

/-! ### 6. Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` and `Fin 3` -/

section Witnesses

private lemma norm_fin2_3_4 : ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ = 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Concrete witness for `l2BallCone_proj_eq` on `EuclideanSpace ℝ (Fin 2)` at `(1, !₂[3, 4])`. -/
theorem l2BallCone_proj_fin2_witness :
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[3, 4])
    (lpBallLiftedCone 2 (by norm_num) 1 zero_lt_one (Fin 2)).proj u =
      WithLp.toLp 2 (3, !₂[9 / 5, 12 / 5]) := by
  intro u
  rw [l2BallCone_proj_eq, show ‖u.snd‖ = 5 from norm_fin2_3_4,
    ite_eq_right (fun h ↦ by simp [u] at h),
    ite_eq_right (fun h ↦ by simp [u] at h; norm_num at h)]
  refine prodLp_ext (by simp [u]; norm_num) (by ext i; fin_cases i <;> simp [u] <;> norm_num)

/-- Concrete witness for `linfConeProjFast` on `EuclideanSpace ℝ (Fin 2)` with `c = 1`. -/
theorem linfConeProjFast_fin2_witness :
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (0, !₂[3, -1])
    linfConeProjFast 1 u = WithLp.toLp 2 (3 / 2, !₂[3 / 2, -1]) ∧
      (linfCone 1 zero_lt_one (Fin 2)).proj u = WithLp.toLp 2 (3 / 2, !₂[3 / 2, -1]) := by
  intro u
  set p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (3 / 2, !₂[3 / 2, -1])
  have hp : p = (linfCone 1 zero_lt_one (Fin 2)).proj u := by
    rw [ProperCone.eq_proj_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_linfCone_iff, lpNorm_top_eq_sup]
      refine ciSup_le fun i ↦ ?_; fin_cases i <;> simp [p] <;> norm_num
    · rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u, p, RCLike.inner_apply]; norm_num
    · rw [mem_polar_linfCone_iff, Fin.sum_univ_two]; simp [u, p]; norm_num
  exact ⟨(linfConeProjFast_eq_proj zero_lt_one u).trans hp.symm, hp.symm⟩

/-- Concrete witness for `l1BallConeProjFast` on `EuclideanSpace ℝ (Fin 2)` via Moreau duality. -/
theorem l1BallConeProjFast_fin2_witness :
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (0, !₂[3, -1])
    l1BallConeProjFast u = WithLp.toLp 2 (3 / 2, !₂[3 / 2, 0]) ∧
      (lpBallLiftedCone 1 le_rfl 1 zero_lt_one (Fin 2)).proj u =
        WithLp.toLp 2 (3 / 2, !₂[3 / 2, 0]) := by
  intro u
  have hfast : l1BallConeProjFast u = WithLp.toLp 2 (3 / 2, !₂[3 / 2, 0]) := by
    rw [l1BallConeProjFast_apply,
      show WithLp.toLp 2 (-u.fst, u.snd) = u from prodLp_ext (by simp [u]) rfl,
      linfConeProjFast_fin2_witness.1]
    refine prodLp_ext (by simp [u]) ?_
    ext i; fin_cases i; · simp [u]; norm_num
    · simp [u]
  exact ⟨hfast, (l1BallConeProjFast_eq_proj u).symm.trans hfast⟩

/-- Concrete witness for `linfBallConeProjFast` on `EuclideanSpace ℝ (Fin 2)` with `κ = √2`. -/
theorem linfBallConeProjFast_fin2_witness :
    let hκ : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (0, !₂[3, 0])
    sSup (norm '' lpBall ⊤ (Fin 2)) = Real.sqrt 2 ∧
      linfBallConeProjFast (Real.sqrt 2) u = WithLp.toLp 2 (Real.sqrt 2, !₂[1, 0]) ∧
      (lpBallLiftedCone ⊤ le_top (Real.sqrt 2) hκ (Fin 2)).proj u =
        WithLp.toLp 2 (Real.sqrt 2, !₂[1, 0]) := by
  intro hκ u
  set p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (Real.sqrt 2, !₂[1, 0])
  have hp : p = (lpBallLiftedCone ⊤ le_top (Real.sqrt 2) hκ (Fin 2)).proj u := by
    rw [lpBallLiftedCone_top_eq_linfCone, ProperCone.eq_proj_iff]
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsub : (u - p).fst = -Real.sqrt 2 ∧ (u - p).snd 0 = 2 ∧ (u - p).snd 1 = 0 :=
      ⟨by simp [u, p], by simp [u, p]; norm_num, by simp [u, p]⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [mem_linfCone_iff, lpNorm_top_eq_sup]
      exact ciSup_le fun i ↦ by fin_cases i <;> simp [p]
    · rw [WithLp.prod_inner_apply, PiLp.inner_apply, Fin.sum_univ_two]
      change inner ℝ (u - p).fst p.fst +
        (inner ℝ ((u - p).snd 0) (p.snd 0) + inner ℝ ((u - p).snd 1) (p.snd 1)) = 0
      rw [hsub.1, hsub.2.1, hsub.2.2]
      simp only [p, WithLp.toLp_fst, WithLp.toLp_snd, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, RCLike.inner_apply, RCLike.conj_to_real]; nlinarith [hsq2]
    · rw [mem_polar_linfCone_iff, Fin.sum_univ_two, hsub.1, hsub.2.1, hsub.2.2]
      have hmul : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
        rw [inv_mul_eq_iff_eq_mul₀ hκ.ne']; nlinarith [hsq2]
      norm_num; linarith
  exact ⟨by simpa using sSup_norm_lpBall_top (ι := Fin 2),
    (linfBallConeProjFast_eq_proj hκ u).trans hp.symm, hp.symm⟩

/-- Concrete witness for the Helmert orthonormal basis `helmertVec 2` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem helmertVec_fin3_witness :
    Orthonormal ℝ (helmertVec 2) ∧ (∀ k : Fin 2, ∑ j : Fin 3, helmertVec 2 k j = 0) ∧
      helmertVec 2 0 0 = Real.sqrt (1 / 2) ∧ helmertVec 2 0 1 = -Real.sqrt (1 / 2) ∧
      helmertVec 2 0 2 = 0 ∧ helmertVec 2 1 2 = -Real.sqrt (2 / 3) :=
  ⟨orthonormal_helmertVec 2, sum_helmertVec_eq_zero 2, by simp [helmertVec_apply],
    by simp [helmertVec_apply], by simp [helmertVec_apply],
    by simp [helmertVec_apply]; norm_num⟩

end Witnesses

end Papers.arxiv_2202_12277
