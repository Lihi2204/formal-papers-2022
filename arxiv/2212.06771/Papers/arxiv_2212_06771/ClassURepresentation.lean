module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradović, Nikola Tuneski, "Two
   types of the second Hankel determinant for the class $\mathcal{U}$ and the general class
   $\mathcal{S}$", arXiv:2212.06771, https://arxiv.org/abs/2212.06771. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Papers.arxiv_2212_06771.Defs

import PaperLib.Analysis.Complex.BohrPhenomenon.CarlsonCoefficient
import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Representation, Coefficient Bounds, and Univalence for the Class $\mathcal{U}$

This module develops the foundational analytic theory of the class $\mathcal{U}$ from Section 2
of `arXiv:2212.06771v1`: constructing the Schwarz map $\omega$ in the representation
$z / f(z) = 1 - a_2 z - z \omega(z)$, proving the derivative Schur property $\|\omega'(z)\| \le 1$
on the open unit disc, deriving the Carlson/Schur coefficient bounds on $\omega$ through order $4$,
proving the inclusion $\mathcal{U} \subset \mathcal{S}$ and hence $\|a_2\| \le 2$, and expanding
the Taylor coefficients $a_3, a_4, a_5, a_6$ of $f$ in terms of $a_2$ and $c_1, c_2, c_3, c_4$.

## Main declarations

* `Papers.arxiv_2212_06771.dslope_ne_zero_of_isClassU`: nonvanishing of `dslope f 0` on
  `Metric.ball (0 : ℂ) 1` for $f \in \mathcal{U}$.
* `Papers.arxiv_2212_06771.classUSchwarz`: the canonical Schwarz function $\omega$ attached to
  $f \in \mathcal{U}$, satisfying $z / f(z) = 1 - a_2 z - z \omega(z)$, `IsSchwarzMap ω`, and
  `IsDiskSchur (deriv ω)`.
* `Papers.arxiv_2212_06771.exists_classU_repr`: existence of $\omega \in \Omega$ with
  `IsDiskSchur (deriv ω)` representing $z / f(z) = 1 - a_2 z - z \omega(z)$.
* `Papers.arxiv_2212_06771.norm_taylorCoeffZero_one_le_of_isDiskSchur_deriv` through
  `Papers.arxiv_2212_06771.norm_taylorCoeffZero_four_le_of_isDiskSchur_deriv`: sharp bounds on
  $|c_1|, |c_2|, |c_3|, |c_4|$ for any Schwarz map with Schur derivative.
* `Papers.arxiv_2212_06771.isSchlicht_of_isClassU`: proof that $\mathcal{U} \subset \mathcal{S}$
  under standard Lean axioms, yielding `IsClassU.norm_taylorCoeffZero_two_le_two`.
* `Papers.arxiv_2212_06771.taylorCoeffZero_three_eq_of_isClassU` through
  `Papers.arxiv_2212_06771.taylorCoeffZero_six_eq_of_isClassU`: exact polynomial expressions
  for $a_3, a_4, a_5, a_6$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2212.06771v1`):

* Section 1 & Section 2: `dslope_ne_zero_of_isClassU`, `classUSchwarz`,
  `exists_classU_repr`, `isSchlicht_of_isClassU`, `IsClassU.norm_taylorCoeffZero_two_le_two`.
* Section 2 (`\label{eq1.2}` and following display for $|c_4|$):
  `norm_taylorCoeffZero_one_le_of_isDiskSchur_deriv`,
  `norm_taylorCoeffZero_two_le_of_isDiskSchur_deriv`,
  `norm_taylorCoeffZero_three_le_of_isDiskSchur_deriv`,
  `norm_taylorCoeffZero_four_le_of_isDiskSchur_deriv`, and their `classUSchwarz` specializations.
* Section 2: `taylorCoeffZero_three_eq_of_isClassU`,
  `taylorCoeffZero_four_eq_of_isClassU`, `taylorCoeffZero_five_eq_of_isClassU`,
  `taylorCoeffZero_six_eq_of_isClassU`.
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2212_06771

/-! ### Representation $z / f(z) = 1 - a_2 z - z \omega(z)$ and derivative Schur bound -/

/-- For every $f \in \mathcal{U}$, `dslope f 0 z ≠ 0` throughout `Metric.ball (0 : ℂ) 1`. -/
theorem dslope_ne_zero_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 :=
  hf.dslope_ne_zero hz

/-- The canonical Schwarz function $\omega$ associated to $f \in \mathcal{U}$ in the representation
$z / f(z) = 1 - a_2 z - z \omega(z)$. -/
noncomputable def classUSchwarz (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -dslope (fun w : ℂ ↦ (dslope f 0 w)⁻¹ - 1 + Complex.taylorCoeffZero f 2 * w) 0 z

/-- Definitional formula for `classUSchwarz`. -/
theorem classUSchwarz_def (f : ℂ → ℂ) :
    classUSchwarz f = fun z : ℂ ↦
      -dslope (fun w : ℂ ↦ (dslope f 0 w)⁻¹ - 1 + Complex.taylorCoeffZero f 2 * w) 0 z := by
  ext z; rw [classUSchwarz]

/-- Pointwise evaluation of `classUSchwarz`. -/
@[simp, grind =]
theorem classUSchwarz_apply (f : ℂ → ℂ) (z : ℂ) :
    classUSchwarz f z =
      -dslope (fun w : ℂ ↦ (dslope f 0 w)⁻¹ - 1 + Complex.taylorCoeffZero f 2 * w) 0 z := by
  rw [classUSchwarz]

private lemma taylorCoeffZero_dslope_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : f 0 = 0) (j : ℕ) :
    Complex.taylorCoeffZero (dslope f 0) j = Complex.taylorCoeffZero f (j + 1) := by
  have hd : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hf
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else Complex.taylorCoeffZero (dslope f 0) (n - 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) := fun z hz ↦ by
    have hmul : z * dslope f 0 z = f z := by simpa [hf0] using sub_smul_dslope f 0 z
    rw [← hmul]
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [c, Finset.sum_range_one, ↓reduceIte, pow_zero, mul_one, sub_zero]
    refine ((Complex.hasSum_taylorCoeffZero_mul_pow hd hz).mul_left z).congr_fun fun k ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)),
      Nat.add_sub_cancel, pow_succ]
    ring
  exact (Complex.taylorCoeffZero_eq_of_hasSum_on_ball hsum (j + 1)).symm

private lemma deriv_dslope_zero_of_isNormalizedAnalytic {f : ℂ → ℂ}
    (hf : Complex.IsNormalizedAnalytic f) :
    deriv (dslope f 0) 0 = Complex.taylorCoeffZero f 2 := by
  rw [← Complex.taylorCoeffZero_one (dslope f 0),
    taylorCoeffZero_dslope_zero hf.differentiableOn hf.map_zero 1]

private lemma differentiableOn_dslope_inv {f : ℂ → ℂ} (hf : IsClassU f) :
    DifferentiableOn ℂ (fun w : ℂ ↦ (dslope f 0 w)⁻¹) (Metric.ball 0 1) :=
  hf.isNormalizedAnalytic.differentiableOn_dslope.inv fun _w hw ↦ hf.dslope_ne_zero hw

private lemma hasDerivAt_dslope_inv_zero {f : ℂ → ℂ} (hf : IsClassU f) :
    HasDerivAt (fun w : ℂ ↦ (dslope f 0 w)⁻¹) (-Complex.taylorCoeffZero f 2) 0 := by
  have hd_ds : HasDerivAt (dslope f 0) (Complex.taylorCoeffZero f 2) 0 := by
    have hd := (hf.isNormalizedAnalytic.differentiableOn_dslope.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
    rwa [deriv_dslope_zero_of_isNormalizedAnalytic hf.isNormalizedAnalytic] at hd
  have hinv := hd_ds.fun_inv (by rw [hf.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero)
  simpa [hf.isNormalizedAnalytic.dslope_zero, hf.isNormalizedAnalytic.deriv_zero] using hinv

/-- The canonical Schwarz function `classUSchwarz f` vanishes at the origin. -/
theorem classUSchwarz_zero {f : ℂ → ℂ} (hf : IsClassU f) : classUSchwarz f 0 = 0 := by
  let h : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹ - 1 + Complex.taylorCoeffZero f 2 * w
  have hd_mul : HasDerivAt (fun w : ℂ ↦ Complex.taylorCoeffZero f 2 * w)
      (Complex.taylorCoeffZero f 2) 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul (Complex.taylorCoeffZero f 2)
  have hd_h : HasDerivAt h (-Complex.taylorCoeffZero f 2 + Complex.taylorCoeffZero f 2) 0 :=
    ((hasDerivAt_dslope_inv_zero hf).sub_const 1).add hd_mul
  rw [classUSchwarz_apply]
  change -dslope h 0 0 = 0
  rw [dslope_same, hd_h.deriv]
  ring

/-- `classUSchwarz f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_classUSchwarz {f : ℂ → ℂ} (hf : IsClassU f) :
    DifferentiableOn ℂ (classUSchwarz f) (Metric.ball 0 1) := by
  let h : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹ - 1 + Complex.taylorCoeffZero f 2 * w
  have hh : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    ((differentiableOn_dslope_inv hf).sub (differentiableOn_const 1)).add
      ((differentiableOn_const _).mul differentiableOn_id)
  have hd : DifferentiableOn ℂ (dslope h 0) (Metric.ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hh
  rw [classUSchwarz_def]
  exact hd.neg

/-- Difference-quotient representation `(dslope f 0 z)⁻¹ = 1 - a₂ z - z ω(z)` throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem dslope_inv_eq_repr_classUSchwarz {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ} :
    (dslope f 0 z)⁻¹ = 1 - Complex.taylorCoeffZero f 2 * z - z * classUSchwarz f z := by
  let h : ℂ → ℂ := fun w ↦ (dslope f 0 w)⁻¹ - 1 + Complex.taylorCoeffZero f 2 * w
  have hh0 : h 0 = 0 := by simp [h, dslope_same, hf.isNormalizedAnalytic.deriv_zero]
  have hmul : z * dslope h 0 z = h z := by
    simpa [hh0, smul_eq_mul] using sub_smul_dslope h 0 z
  have hω : classUSchwarz f z = -dslope h 0 z := classUSchwarz_apply f z
  rw [hω]
  linear_combination -hmul

/-- Representation formula `\eqref{repr}`: for $f \in \mathcal{U}$,
$z / f(z) = 1 - a_2 z - z \omega(z)$ for all $z \in B(0, 1) \setminus \{0\}$. -/
theorem div_eq_repr_classUSchwarz {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ} (hz0 : z ≠ 0) :
    z / f z = 1 - Complex.taylorCoeffZero f 2 * z - z * classUSchwarz f z := by
  calc z / f z = (f z / z)⁻¹ := by rw [inv_div]
    _ = (dslope f 0 z)⁻¹ := by rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
    _ = 1 - Complex.taylorCoeffZero f 2 * z - z * classUSchwarz f z :=
        dslope_inv_eq_repr_classUSchwarz hf

/-- Product form `dslope f 0 z * (1 - a₂ z - z ω(z)) = 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem dslope_mul_repr_classUSchwarz {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 z * (1 - Complex.taylorCoeffZero f 2 * z - z * classUSchwarz f z) = 1 := by
  rw [← dslope_inv_eq_repr_classUSchwarz hf]
  exact mul_inv_cancel₀ (hf.dslope_ne_zero hz)

private lemma sq_mul_deriv_classUSchwarz_eq {f : ℂ → ℂ} (hf : IsClassU f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hz0 : z ≠ 0) :
    (z / f z) ^ 2 * deriv f z - 1 = z ^ 2 * deriv (classUSchwarz f) z := by
  let ω := classUSchwarz f
  let r : ℂ → ℂ := fun w ↦ 1 - Complex.taylorCoeffZero f 2 * w - w * ω w
  have hω_at : DifferentiableAt ℂ ω z :=
    (differentiableOn_classUSchwarz hf).differentiableAt (isOpen_ball.mem_nhds hz)
  have hr_deriv : HasDerivAt r (-Complex.taylorCoeffZero f 2 - (1 * ω z + z * deriv ω z)) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - Complex.taylorCoeffZero f 2 * w)
        (-Complex.taylorCoeffZero f 2) z := by
      simpa using ((hasDerivAt_id' z).const_mul (Complex.taylorCoeffZero f 2)).const_sub 1
    exact h1.sub ((hasDerivAt_id' z).mul hω_at.hasDerivAt)
  have hr_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, w ≠ 0 → r w ≠ 0 := fun w hw hw0 ↦ by
    have hdiv : w / f w = r w := div_eq_repr_classUSchwarz hf hw0
    rw [← hdiv]
    exact div_ne_zero hw0 (hf.apply_ne_zero hw hw0)
  have hf_eq_ev : f =ᶠ[𝓝 z] fun w ↦ w / r w := by
    filter_upwards [isOpen_ball.mem_nhds hz, isOpen_ne.mem_nhds hz0] with w hw hw0
    have hdiv : w / f w = r w := div_eq_repr_classUSchwarz hf hw0
    have hfw : f w ≠ 0 := hf.apply_ne_zero hw hw0
    have hrw : r w ≠ 0 := hr_ne w hw hw0
    have hmul : w = r w * f w := (div_eq_iff hfw).mp hdiv
    exact (eq_div_iff hrw).mpr (by rw [mul_comm, ← hmul])
  have hrz_ne : r z ≠ 0 := hr_ne z hz hz0
  have hd_f_div : HasDerivAt (fun w ↦ w / r w)
      ((1 * r z - z * (-Complex.taylorCoeffZero f 2 - (1 * ω z + z * deriv ω z))) /
        r z ^ 2) z :=
    (hasDerivAt_id' z).fun_div hr_deriv hrz_ne
  have hf_deriv : deriv f z =
      (r z - z * (-Complex.taylorCoeffZero f 2 - (ω z + z * deriv ω z))) / r z ^ 2 := by
    rw [hf_eq_ev.deriv_eq, hd_f_div.deriv]
    ring
  rw [div_eq_repr_classUSchwarz hf hz0, hf_deriv]
  change r z ^ 2 * ((r z - z * (-Complex.taylorCoeffZero f 2 - (ω z + z * deriv ω z))) /
      r z ^ 2) - 1 = z ^ 2 * deriv ω z
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 hrz_ne)]
  dsimp [r]
  ring

/-- The derivative `deriv (classUSchwarz f)` belongs to the Schur class `Complex.IsDiskSchur`. -/
theorem isDiskSchur_deriv_classUSchwarz {f : ℂ → ℂ} (hf : IsClassU f) :
    Complex.IsDiskSchur (deriv (classUSchwarz f)) := by
  have hω_hol : AnalyticOnNhd ℂ (classUSchwarz f) (Metric.ball 0 1) :=
    (differentiableOn_classUSchwarz hf).analyticOnNhd isOpen_ball
  have hderiv_hol : DifferentiableOn ℂ (deriv (classUSchwarz f)) (Metric.ball 0 1) :=
    fun z hz ↦ (hω_hol z hz).deriv.differentiableAt.differentiableWithinAt
  refine (Complex.isDiskSchur_def _).mpr ⟨hderiv_hol, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hbd_r : ∀ r : ℝ, ‖z‖ < r → r < 1 → ‖deriv (classUSchwarz f) z‖ ≤ 1 / r ^ 2 := by
    intro r hzr hr1
    have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 :=
      Metric.closedBall_subset_ball hr1
    have hdiff : DiffContOnCl ℂ (deriv (classUSchwarz f)) (Metric.ball 0 r) :=
      ⟨hderiv_hol.mono (Metric.ball_subset_ball hr1.le),
        (hderiv_hol.continuousOn.mono hsub).mono closure_ball_subset_closedBall⟩
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r),
        ‖deriv (classUSchwarz f) w‖ ≤ 1 / r ^ 2 := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hr_pos.ne'] at hw
      have hwn : ‖w‖ = r := by simpa [mem_sphere_iff_norm, sub_zero] using hw
      have hw0 : w ≠ 0 := norm_pos_iff.mp (hwn ▸ hr_pos)
      have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hwn ▸ hr1)
      have hlt := (isClassU_iff.mp hf).2 w hw1 hw0
      rw [sq_mul_deriv_classUSchwarz_eq hf hw1 hw0, norm_mul, norm_pow, hwn] at hlt
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr_pos
      exact (le_div_iff₀ hr2).mpr (by linarith)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfront
      (subset_closure (mem_ball_zero_iff.mpr hzr))
  have hlim_in : Tendsto (fun r : ℝ ↦ (1 : ℝ) / r ^ 2) (𝓝[<] 1) (𝓝 1) := by
    have hc : ContinuousAt (fun r : ℝ ↦ (1 : ℝ) / r ^ 2) 1 :=
      continuousAt_const.div ((continuous_pow 2).continuousAt) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim_in ?_
  filter_upwards [Ioo_mem_nhdsLT hz_norm] with r hr
  exact hbd_r r hr.1 hr.2

/-- `classUSchwarz f` belongs to the Schwarz class `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_classUSchwarz {f : ℂ → ℂ} (hf : IsClassU f) :
    Complex.IsSchwarzMap (classUSchwarz f) := by
  have hdiff := differentiableOn_classUSchwarz hf
  have hschur := isDiskSchur_deriv_classUSchwarz hf
  refine Complex.isSchwarzMap_iff.mpr ⟨hdiff, fun z hz ↦ ?_, classUSchwarz_zero hf⟩
  have hle : ‖classUSchwarz f z - classUSchwarz f 0‖ ≤ 1 * ‖z - 0‖ :=
    (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hdiff.differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ hschur.norm_le_one hw) (mem_ball_self one_pos) hz
  rw [classUSchwarz_zero hf, sub_zero, sub_zero, one_mul] at hle
  exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp hz))

/-- Representation theorem `\eqref{repr}`: every $f \in \mathcal{U}$ admits a Schwarz map
$\omega$ with `Complex.IsDiskSchur (deriv ω)` satisfying $z / f(z) = 1 - a_2 z - z \omega(z)$ on
$B(0, 1) \setminus \{0\}$. -/
theorem exists_classU_repr {f : ℂ → ℂ} (hf : IsClassU f) :
    ∃ ω : ℂ → ℂ, Complex.IsSchwarzMap ω ∧ Complex.IsDiskSchur (deriv ω) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 →
        z / f z = 1 - Complex.taylorCoeffZero f 2 * z - z * ω z :=
  ⟨classUSchwarz f, isSchwarzMap_classUSchwarz hf, isDiskSchur_deriv_classUSchwarz hf,
    fun _ _ hz0 ↦ div_eq_repr_classUSchwarz hf hz0⟩

/-! ### Inclusion $\mathcal{U} \subset \mathcal{S}$ and $|a_2| \le 2$ -/

/-- Every function in $\mathcal{U}$ is univalent on the open unit disc: $\mathcal{U} \subset
\mathcal{S}$ (`Complex.IsSchlicht`). -/
theorem isSchlicht_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) : Complex.IsSchlicht f := by
  refine Complex.isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr
    ⟨hf.isNormalizedAnalytic, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  by_contra hne
  rcases eq_or_ne z₁ 0 with rfl | hz₁0
  · exact hf.apply_ne_zero hz₂ (Ne.symm hne) (heq.symm.trans hf.isNormalizedAnalytic.map_zero)
  rcases eq_or_ne z₂ 0 with rfl | hz₂0
  · exact hf.apply_ne_zero hz₁ hne (heq.trans hf.isNormalizedAnalytic.map_zero)
  have hfz₁ : f z₁ ≠ 0 := hf.apply_ne_zero hz₁ hz₁0
  have hfz₂ : f z₂ ≠ 0 := hf.apply_ne_zero hz₂ hz₂0
  have hω_diff := differentiableOn_classUSchwarz hf
  have hω_schur := isDiskSchur_deriv_classUSchwarz hf
  have hle : ‖classUSchwarz f z₁ - classUSchwarz f z₂‖ ≤ 1 * ‖z₁ - z₂‖ :=
    (convex_ball (0 : ℂ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun w hw ↦ hω_diff.differentiableAt (isOpen_ball.mem_nhds hw))
      (fun w hw ↦ hω_schur.norm_le_one hw) hz₂ hz₁
  have hdiv₁ := div_eq_repr_classUSchwarz hf hz₁0
  have hdiv₂ := div_eq_repr_classUSchwarz hf hz₂0
  have hdiff_id : (z₂ - z₁) / (z₁ * z₂) = classUSchwarz f z₁ - classUSchwarz f z₂ := by
    have hi₁ : (f z₁)⁻¹ = z₁⁻¹ - Complex.taylorCoeffZero f 2 - classUSchwarz f z₁ := by
      field_simp [hz₁0, hfz₁] at hdiv₁ ⊢
      linear_combination hdiv₁
    have hi₂ : (f z₂)⁻¹ = z₂⁻¹ - Complex.taylorCoeffZero f 2 - classUSchwarz f z₂ := by
      field_simp [hz₂0, hfz₂] at hdiv₂ ⊢
      linear_combination hdiv₂
    have hi_eq : (f z₁)⁻¹ = (f z₂)⁻¹ := congrArg Inv.inv heq
    rw [hi₁, hi₂] at hi_eq
    have hsub : classUSchwarz f z₁ - classUSchwarz f z₂ = z₁⁻¹ - z₂⁻¹ := by
      linear_combination -hi_eq
    rw [hsub]
    field_simp [hz₁0, hz₂0]
  have hnorm_eq : ‖z₁ - z₂‖ / (‖z₁‖ * ‖z₂‖) = ‖classUSchwarz f z₁ - classUSchwarz f z₂‖ := by
    rw [← hdiff_id, norm_div, norm_mul, norm_sub_rev z₂ z₁]
  have hpos_diff : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.mpr hne
  have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁0
  have hz₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂0
  have hprod_lt : ‖z₁‖ * ‖z₂‖ < 1 := by
    nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂]
  have hgt : ‖z₁ - z₂‖ < ‖z₁ - z₂‖ / (‖z₁‖ * ‖z₂‖) := by
    rw [lt_div_iff₀ (mul_pos hz₁_pos hz₂_pos)]
    nlinarith
  linarith

/-- For every $f \in \mathcal{U}$, Bieberbach's bound gives $\|a_2\| \le 2$. -/
theorem IsClassU.norm_taylorCoeffZero_two_le_two {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖Complex.taylorCoeffZero f 2‖ ≤ 2 := by
  simpa [Complex.taylorCoeffZero_def, Nat.factorial_two] using
    Complex.norm_iteratedDeriv_two_zero_div_two_le_two (isSchlicht_of_isClassU hf)

/-! ### Carlson/Schur coefficient bounds for $\omega$ (`\eqref{eq1.2}` and $|c_4|$) -/

private lemma taylorCoeffZero_deriv_eq {ω : ℂ → ℂ} (n : ℕ) :
    Complex.taylorCoeffZero (deriv ω) n =
      ((n + 1 : ℕ) : ℂ) * Complex.taylorCoeffZero ω (n + 1) := by
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, ← iteratedDeriv_succ',
    Nat.factorial_succ, Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  field_simp [hn1]

/-- First-coefficient bound $|c_1| \le 1$ when `deriv ω` is a Schur function on $B(0, 1)$. -/
theorem norm_taylorCoeffZero_one_le_of_isDiskSchur_deriv {ω : ℂ → ℂ}
    (hω : Complex.IsDiskSchur (deriv ω)) : ‖Complex.taylorCoeffZero ω 1‖ ≤ 1 := by
  have h := hω.norm_taylorCoeffZero_le_one 0
  simpa [taylorCoeffZero_deriv_eq] using h

/-- Second-coefficient bound $|c_2| \le \frac{1}{2}(1 - |c_1|^2)$ from `\eqref{eq1.2}`. -/
theorem norm_taylorCoeffZero_two_le_of_isDiskSchur_deriv {ω : ℂ → ℂ}
    (hω : Complex.IsDiskSchur (deriv ω)) :
    ‖Complex.taylorCoeffZero ω 2‖ ≤ (1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2) / 2 := by
  have h := hω.norm_taylorCoeffZero_le (n := 1) le_rfl
  simp only [taylorCoeffZero_deriv_eq, norm_mul, Complex.norm_natCast] at h
  norm_num at h
  rw [← Complex.taylorCoeffZero_one ω] at h
  linarith

/-- Third-coefficient bound $|c_3| \le \frac{1}{3}(1 - |c_1|^2 - 4|c_2|^2 / (1 + |c_1|))$ from
`\eqref{eq1.2}`. -/
theorem norm_taylorCoeffZero_three_le_of_isDiskSchur_deriv {ω : ℂ → ℂ}
    (hω : Complex.IsDiskSchur (deriv ω)) :
    ‖Complex.taylorCoeffZero ω 3‖ ≤
      (1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 -
        4 * ‖Complex.taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖Complex.taylorCoeffZero ω 1‖)) / 3 := by
  have h := hω.norm_taylorCoeffZero_two_mul_le (k := 1) le_rfl
  simp only [mul_one, taylorCoeffZero_deriv_eq, norm_mul, Complex.norm_natCast, Nat.sub_self,
    Finset.Icc_eq_empty_of_lt zero_lt_one, Finset.sum_empty, sub_zero] at h
  norm_num at h
  rw [← Complex.taylorCoeffZero_one ω] at h
  linarith [show (2 * ‖Complex.taylorCoeffZero ω 2‖) ^ 2 / (1 + ‖Complex.taylorCoeffZero ω 1‖) =
      4 * ‖Complex.taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖Complex.taylorCoeffZero ω 1‖) by ring]

/-- Fourth-coefficient bound $|c_4| \le \frac{1}{4}(1 - |c_1|^2 - 4|c_2|^2)$ (Section 2). -/
theorem norm_taylorCoeffZero_four_le_of_isDiskSchur_deriv {ω : ℂ → ℂ}
    (hω : Complex.IsDiskSchur (deriv ω)) :
    ‖Complex.taylorCoeffZero ω 4‖ ≤
      (1 - ‖Complex.taylorCoeffZero ω 1‖ ^ 2 - 4 * ‖Complex.taylorCoeffZero ω 2‖ ^ 2) / 4 := by
  have h := hω.norm_taylorCoeffZero_two_mul_add_one_le 1
  simp only [mul_one, Finset.Icc_self, Finset.sum_singleton, taylorCoeffZero_deriv_eq,
    norm_mul, Complex.norm_natCast] at h
  norm_num at h
  rw [← Complex.taylorCoeffZero_one ω] at h
  linarith [show (2 * ‖Complex.taylorCoeffZero ω 2‖) ^ 2 =
      4 * ‖Complex.taylorCoeffZero ω 2‖ ^ 2 by ring]

/-- Specialization of `norm_taylorCoeffZero_one_le_of_isDiskSchur_deriv` to `classUSchwarz f`. -/
theorem norm_classUSchwarz_coeff_one_le {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖ ≤ 1 :=
  norm_taylorCoeffZero_one_le_of_isDiskSchur_deriv (isDiskSchur_deriv_classUSchwarz hf)

/-- Specialization of `norm_taylorCoeffZero_two_le_of_isDiskSchur_deriv` to `classUSchwarz f`. -/
theorem norm_classUSchwarz_coeff_two_le {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖ ≤
      (1 - ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖ ^ 2) / 2 :=
  norm_taylorCoeffZero_two_le_of_isDiskSchur_deriv (isDiskSchur_deriv_classUSchwarz hf)

/-- Specialization of `norm_taylorCoeffZero_three_le_of_isDiskSchur_deriv` to `classUSchwarz f`. -/
theorem norm_classUSchwarz_coeff_three_le {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖Complex.taylorCoeffZero (classUSchwarz f) 3‖ ≤
      (1 - ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖ ^ 2 -
        4 * ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖ ^ 2 /
          (1 + ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖)) / 3 :=
  norm_taylorCoeffZero_three_le_of_isDiskSchur_deriv (isDiskSchur_deriv_classUSchwarz hf)

/-- Specialization of `norm_taylorCoeffZero_four_le_of_isDiskSchur_deriv` to `classUSchwarz f`. -/
theorem norm_classUSchwarz_coeff_four_le {f : ℂ → ℂ} (hf : IsClassU f) :
    ‖Complex.taylorCoeffZero (classUSchwarz f) 4‖ ≤
      (1 - ‖Complex.taylorCoeffZero (classUSchwarz f) 1‖ ^ 2 -
        4 * ‖Complex.taylorCoeffZero (classUSchwarz f) 2‖ ^ 2) / 4 :=
  norm_taylorCoeffZero_four_le_of_isDiskSchur_deriv (isDiskSchur_deriv_classUSchwarz hf)

/-! ### Coefficient relations `\eqref{coef}` for $a_3, a_4, a_5, a_6$ -/

private lemma taylorCoeffZero_mul_eq_sum {u v : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (Metric.ball 0 1)) (hv : DifferentiableOn ℂ v (Metric.ball 0 1))
    (n : ℕ) :
    Complex.taylorCoeffZero (fun z ↦ u z * v z) n =
      ∑ k ∈ Finset.range (n + 1),
        Complex.taylorCoeffZero u k * Complex.taylorCoeffZero v (n - k) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hu_an : ContDiffAt ℂ n u 0 := ((hu.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
  have hv_an : ContDiffAt ℂ n v 0 := ((hv.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
  have hmul := iteratedDeriv_mul hu_an hv_an
  change Complex.taylorCoeffZero (u * v) n = _
  rw [Complex.taylorCoeffZero_def, hmul, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
  have hchoose : (n.choose k : ℂ) * (k.factorial : ℂ) * ((n - k).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  field_simp [hn_ne, hk_ne, hnk_ne]
  linear_combination hchoose * (iteratedDeriv k u 0 * iteratedDeriv (n - k) v 0)

private lemma taylorCoeffZero_repr_factor {f : ℂ → ℂ} (hf : IsClassU f) :
    let r : ℂ → ℂ := fun z ↦ 1 - Complex.taylorCoeffZero f 2 * z - z * classUSchwarz f z
    Complex.taylorCoeffZero r 0 = 1 ∧
      Complex.taylorCoeffZero r 1 = -Complex.taylorCoeffZero f 2 ∧
      ∀ k : ℕ, Complex.taylorCoeffZero r (k + 2) =
        -Complex.taylorCoeffZero (classUSchwarz f) (k + 1) := by
  intro r
  have hω_diff := differentiableOn_classUSchwarz hf
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_id : DifferentiableOn ℂ (fun z : ℂ ↦ z) (Metric.ball 0 1) := differentiableOn_id
  have hid_coeff : ∀ k : ℕ, Complex.taylorCoeffZero (fun z : ℂ ↦ z) k =
      if k = 1 then 1 else 0 := fun k ↦ by
    rcases k with _ | _ | k
    · simp [Complex.taylorCoeffZero_zero]
    · simp [Complex.taylorCoeffZero_one]
    · rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ',
        show deriv (fun z : ℂ ↦ z) = fun _ ↦ 1 from deriv_id',
        iteratedDeriv_succ', show deriv (fun _ : ℂ ↦ (1 : ℂ)) = (0 : ℂ → ℂ) from by
          ext _; exact deriv_const _ _]
      simp
  have hlin0 : Complex.taylorCoeffZero (fun z ↦ 1 - Complex.taylorCoeffZero f 2 * z) 0 = 1 := by
    rw [Complex.taylorCoeffZero_zero]; simp
  have hlin1 : Complex.taylorCoeffZero (fun z ↦ 1 - Complex.taylorCoeffZero f 2 * z) 1 =
      -Complex.taylorCoeffZero f 2 := by
    rw [Complex.taylorCoeffZero_one]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - Complex.taylorCoeffZero f 2 * z)
        (-Complex.taylorCoeffZero f 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (Complex.taylorCoeffZero f 2)).const_sub 1
    exact hd.deriv
  have hlin_ge2 : ∀ k : ℕ,
      Complex.taylorCoeffZero (fun z ↦ 1 - Complex.taylorCoeffZero f 2 * z) (k + 2) = 0 := by
    intro k
    have hconst : deriv (fun w : ℂ ↦ 1 - Complex.taylorCoeffZero f 2 * w) =
        fun _ ↦ -Complex.taylorCoeffZero f 2 := by
      ext z
      have hd : HasDerivAt (fun w : ℂ ↦ 1 - Complex.taylorCoeffZero f 2 * w)
          (-Complex.taylorCoeffZero f 2) z := by
        simpa using ((hasDerivAt_id' z).const_mul (Complex.taylorCoeffZero f 2)).const_sub 1
      exact hd.deriv
    have hderiv2 : deriv (deriv (fun w : ℂ ↦ 1 - Complex.taylorCoeffZero f 2 * w)) =
        (0 : ℂ → ℂ) := by
      ext z; rw [hconst]; exact deriv_const z _
    rw [Complex.taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_succ', hderiv2,
      iteratedDeriv_const_zero, zero_div]
  have hsub_coeff : ∀ u v : ℂ → ℂ, DifferentiableOn ℂ u (Metric.ball 0 1) →
      DifferentiableOn ℂ v (Metric.ball 0 1) → ∀ n : ℕ,
      Complex.taylorCoeffZero (fun z ↦ u z - v z) n =
        Complex.taylorCoeffZero u n - Complex.taylorCoeffZero v n := fun u v hu hv n ↦ by
    have hu_an : ContDiffAt ℂ n u 0 := ((hu.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
    have hv_an : ContDiffAt ℂ n v 0 := ((hv.analyticOnNhd isOpen_ball) 0 h0).contDiffAt
    rw [Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def, Complex.taylorCoeffZero_def]
    change iteratedDeriv n (u - v) 0 / _ = _
    rw [iteratedDeriv_sub hu_an hv_an, sub_div]
  have hlin_diff : DifferentiableOn ℂ (fun z : ℂ ↦ 1 - Complex.taylorCoeffZero f 2 * z)
      (Metric.ball 0 1) :=
    (differentiableOn_const 1).sub ((differentiableOn_const _).mul h_id)
  have hmul_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * classUSchwarz f z) (Metric.ball 0 1) :=
    h_id.mul hω_diff
  have hprod_0 : Complex.taylorCoeffZero (fun z : ℂ ↦ z * classUSchwarz f z) 0 = 0 := by
    rw [Complex.taylorCoeffZero_zero]; simp
  have hprod_1 : Complex.taylorCoeffZero (fun z : ℂ ↦ z * classUSchwarz f z) 1 = 0 := by
    rw [taylorCoeffZero_mul_eq_sum h_id hω_diff 1, Finset.sum_range_succ, Finset.sum_range_one,
      Nat.sub_zero, Nat.sub_self, hid_coeff 0, hid_coeff 1, Complex.taylorCoeffZero_zero,
      classUSchwarz_zero hf]
    norm_num
  have hprod_ge2 : ∀ k : ℕ,
      Complex.taylorCoeffZero (fun z : ℂ ↦ z * classUSchwarz f z) (k + 2) =
        Complex.taylorCoeffZero (classUSchwarz f) (k + 1) := fun k ↦ by
    rw [taylorCoeffZero_mul_eq_sum h_id hω_diff (k + 2)]
    rw [Finset.sum_eq_single 1]
    · simp [hid_coeff]
    · intro j _ hj1; simp [hid_coeff, hj1]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [hsub_coeff _ _ hlin_diff hmul_diff 0, hlin0, hprod_0, sub_zero]
  · rw [hsub_coeff _ _ hlin_diff hmul_diff 1, hlin1, hprod_1, sub_zero]
  · rw [hsub_coeff _ _ hlin_diff hmul_diff (k + 2), hlin_ge2 k, hprod_ge2 k, zero_sub]

private lemma classU_coeff_recurrence {f : ℂ → ℂ} (hf : IsClassU f) {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
      Complex.taylorCoeffZero f (k + 1) *
        Complex.taylorCoeffZero (fun z ↦ 1 - Complex.taylorCoeffZero f 2 * z -
          z * classUSchwarz f z) (n - k) = 0 := by
  let r : ℂ → ℂ := fun z ↦ 1 - Complex.taylorCoeffZero f 2 * z - z * classUSchwarz f z
  have hr_diff : DifferentiableOn ℂ r (Metric.ball 0 1) :=
    ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id)).sub
      (differentiableOn_id.mul (differentiableOn_classUSchwarz hf))
  have hprod_eq : Set.EqOn (fun z ↦ dslope f 0 z * r z) (fun _ ↦ (1 : ℂ)) (Metric.ball 0 1) :=
    fun z hz ↦ dslope_mul_repr_classUSchwarz hf hz
  have hev : (fun z ↦ dslope f 0 z * r z) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) :=
    hprod_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have htc_one : Complex.taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n = 0 := by
    rw [Complex.taylorCoeffZero_def]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [iteratedDeriv_succ',
      show deriv (fun _ : ℂ ↦ (1 : ℂ)) = (0 : ℂ → ℂ) from by ext _; exact deriv_const _ _,
      iteratedDeriv_const_zero, zero_div]
  have htc_prod : Complex.taylorCoeffZero (fun z ↦ dslope f 0 z * r z) n = 0 := by
    rw [Complex.taylorCoeffZero_def, hev.iteratedDeriv_eq n]
    simpa [Complex.taylorCoeffZero_def] using htc_one
  rw [taylorCoeffZero_mul_eq_sum hf.isNormalizedAnalytic.differentiableOn_dslope hr_diff n]
    at htc_prod
  rw [← htc_prod]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [taylorCoeffZero_dslope_zero hf.isNormalizedAnalytic.differentiableOn
    hf.isNormalizedAnalytic.map_zero k]

/-- Formula `\eqref{coef}` for $a_3$: $a_3 = c_1 + a_2^2$. -/
theorem taylorCoeffZero_three_eq_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) :
    Complex.taylorCoeffZero f 3 =
      Complex.taylorCoeffZero (classUSchwarz f) 1 + Complex.taylorCoeffZero f 2 ^ 2 := by
  have hr := taylorCoeffZero_repr_factor hf
  have h1f : Complex.taylorCoeffZero f 1 = 1 := by
    rw [Complex.taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have h2 := classU_coeff_recurrence hf (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Nat.reduceAdd, hr.1, hr.2.1, hr.2.2, h1f] at h2
  linear_combination h2

/-- Formula `\eqref{coef}` for $a_4$: $a_4 = c_2 + 2 a_2 c_1 + a_2^3$. -/
theorem taylorCoeffZero_four_eq_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) :
    Complex.taylorCoeffZero f 4 =
      Complex.taylorCoeffZero (classUSchwarz f) 2 +
        2 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero (classUSchwarz f) 1 +
        Complex.taylorCoeffZero f 2 ^ 3 := by
  have hr := taylorCoeffZero_repr_factor hf
  have h1f : Complex.taylorCoeffZero f 1 = 1 := by
    rw [Complex.taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have h3 := classU_coeff_recurrence hf (n := 3) (by omega)
  have ha3 := taylorCoeffZero_three_eq_of_isClassU hf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Nat.reduceAdd, hr.1, hr.2.1, hr.2.2, h1f] at h3
  linear_combination h3 + Complex.taylorCoeffZero f 2 * ha3

/-- Formula `\eqref{coef}` for $a_5$: $a_5 = c_3 + 2 a_2 c_2 + c_1^2 + 3 a_2^2 c_1 + a_2^4$. -/
theorem taylorCoeffZero_five_eq_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) :
    Complex.taylorCoeffZero f 5 =
      Complex.taylorCoeffZero (classUSchwarz f) 3 +
        2 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero (classUSchwarz f) 2 +
        Complex.taylorCoeffZero (classUSchwarz f) 1 ^ 2 +
        3 * Complex.taylorCoeffZero f 2 ^ 2 * Complex.taylorCoeffZero (classUSchwarz f) 1 +
        Complex.taylorCoeffZero f 2 ^ 4 := by
  have hr := taylorCoeffZero_repr_factor hf
  have h1f : Complex.taylorCoeffZero f 1 = 1 := by
    rw [Complex.taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have h4 := classU_coeff_recurrence hf (n := 4) (by omega)
  have ha3 := taylorCoeffZero_three_eq_of_isClassU hf
  have ha4 := taylorCoeffZero_four_eq_of_isClassU hf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Nat.reduceAdd, hr.1, hr.2.1, hr.2.2, h1f] at h4
  linear_combination h4 + Complex.taylorCoeffZero f 2 * ha4 +
    Complex.taylorCoeffZero (classUSchwarz f) 1 * ha3

/-- Formula `\eqref{coef}` for $a_6$:
$a_6 = c_4 + 2 a_2 c_3 + 2 c_1 c_2 + 3 a_2^2 c_2 + 3 a_2 c_1^2 + 4 a_2^3 c_1 + a_2^5$. -/
theorem taylorCoeffZero_six_eq_of_isClassU {f : ℂ → ℂ} (hf : IsClassU f) :
    Complex.taylorCoeffZero f 6 =
      Complex.taylorCoeffZero (classUSchwarz f) 4 +
        2 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero (classUSchwarz f) 3 +
        2 * Complex.taylorCoeffZero (classUSchwarz f) 1 *
          Complex.taylorCoeffZero (classUSchwarz f) 2 +
        3 * Complex.taylorCoeffZero f 2 ^ 2 * Complex.taylorCoeffZero (classUSchwarz f) 2 +
        3 * Complex.taylorCoeffZero f 2 * Complex.taylorCoeffZero (classUSchwarz f) 1 ^ 2 +
        4 * Complex.taylorCoeffZero f 2 ^ 3 * Complex.taylorCoeffZero (classUSchwarz f) 1 +
        Complex.taylorCoeffZero f 2 ^ 5 := by
  have hr := taylorCoeffZero_repr_factor hf
  have h1f : Complex.taylorCoeffZero f 1 = 1 := by
    rw [Complex.taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_zero]
  have h5 := classU_coeff_recurrence hf (n := 5) (by omega)
  have ha3 := taylorCoeffZero_three_eq_of_isClassU hf
  have ha4 := taylorCoeffZero_four_eq_of_isClassU hf
  have ha5 := taylorCoeffZero_five_eq_of_isClassU hf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
    Nat.sub_self, Nat.reduceSub, Nat.reduceAdd, hr.1, hr.2.1, hr.2.2, h1f] at h5
  linear_combination h5 + Complex.taylorCoeffZero f 2 * ha5 +
    Complex.taylorCoeffZero (classUSchwarz f) 1 * ha4 +
    Complex.taylorCoeffZero (classUSchwarz f) 2 * ha3

end Papers.arxiv_2212_06771
