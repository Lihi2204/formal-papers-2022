module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarath Pattathil, Kaiqing Zhang, Asuman
   Ozdaglar, "Symmetric (Optimistic) Natural Policy Gradient for Multi-agent Learning with
   Parameter Convergence", arXiv:2210.12812v1, https://arxiv.org/abs/2210.12812. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.Basic
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2210_12812.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Multi-player Smooth Monotone Games and Optimistic NPG Convergence

Formalization of Section 5 and Appendices D.1–D.3 of Pattathil, Zhang, and Ozdaglar, *Symmetric
(Optimistic) Natural Policy Gradient for Multi-agent Learning with Parameter Convergence*
(`arXiv:2210.12812v1`):

* $N$-player smooth monotone games on the product simplex $\Delta^N$ with pseudo-gradient operator
  $F(z) = [\nabla_{g_i} f_i(g_i, g_{-i})]_{i=1}^N$, bridged directly to
  `GameTheory.IsMonotoneOperatorOn`, `GameTheory.IsVariationalInequalitySol`,
  `GameTheory.IsNashEquilibriumOn`, and `GameTheory.IsEpsNashEquilibriumOn`.
* Existence of unregularized Nash equilibria (Rosen's theorem) and existence, uniqueness, and
  softmax characterization of the entropy-regularized Nash equilibrium (Lemma 5.2).
* Optimistic NPG (Algorithm 3), the three-point mirror-descent lemma (Lemma D.4),
  the shared KL descent identities (Lemma D.5, eqs. (D.17) and (D.19)), and last-iterate policy
  and parameter convergence (Theorem 5.3).

## Main declarations

* `IsProfileProbDist`, `profileInner`, `profileL2NormSq`, `toProfileEuclid`, `ofProfileEuclid`,
  `profileSimplexEuclid`: product simplex and Euclidean inner-product bridge.
* `monoVecInnerCLM`, `IsPseudoGradientOn`, `IsMonotonePseudoGrad`,
  `isMonotonePseudoGrad_iff_isMonotoneOperatorOn`, `IsSmoothPseudoGrad`: Assumption 5.1
  and unilateral convexity from monotonicity.
* `entrRegCost`, `IsMonotoneGameNE`, `IsMonotoneGameEpsNE`, `IsInClassNE`, `IsInClassEpsNE`:
  policy-space and parameterized in-class Nash equilibria.
* `exists_fixedPoint_profileSimplex`, `exists_isMonotoneGameNE_of_monotone_smooth`,
  `existsUnique_softmaxFixedPoint_regMonotone`, `isInClassNE_entrRegCost_iff_softmax`,
  `isMonotoneGameNE_entrRegCost_iff_softmax`, `lemma_optimal_solution_N_player`: equilibrium
  existence, uniqueness, and characterization.
* `ogdaMonotonePair`, `ogdaMonotoneTheta`, `ogdaMonotoneThetaBar`, `ogdaMonotonePolicy`,
  `ogdaMonotonePolicyBar`, `lemma_1_monotone_mirror_step`, `monotone_common_1`,
  `monotone_common_2`, `ogdaMonotone_kl_decay`, `thm_eg_og_conv_mono`: Optimistic NPG and
  last-iterate convergence.
* `monotoneGradBound`, `monotoneGradBound_pos`, `unilateral_gap_le_of_regNE_of_smooth`:
  Assumption 5.1 unilateral regret bound around a regularized NE.

## Source correspondence

`General_Monotone.tex` (Section 5: Assumption 5.1, Lemma 5.2, Theorem 5.3) and
`Appendix.tex` (Appendices D.1–D.3: Definition D.2, Algorithm 3, Lemma D.4, Lemma D.5).

## Formalization Notes

In Theorem 5.3 (`General_Monotone.tex` line 133), `V_0` prints
`‖θ^t - θ⋆‖²` in place of the initial distance `‖θ^0 - θ⋆‖²`; `thm_eg_og_conv_mono` states and
proves the mathematically valid bound with `θ^0`.
-/

public section

open Filter Set Topology ProbabilityTheory InformationTheory GameTheory
open scoped BigOperators

namespace Papers.arxiv_2210_12812

/-! ### 1. Product simplex, Euclidean bridge, and smooth monotone game setup -/

section Setup
variable {ι A : Type*}

/-- A multi-player strategy profile `z : ι → A → ℝ` lies in the product simplex `Δ^N` when every
player plays a probability distribution. -/
@[expose] def IsProfileProbDist [Fintype A] (z : ι → A → ℝ) : Prop :=
  ∀ i : ι, IsProbDist (z i)

/-- Logical equivalence unfolding `IsProfileProbDist`. -/
@[simp] theorem isProfileProbDist_iff [Fintype A] {z : ι → A → ℝ} :
    IsProfileProbDist z ↔ ∀ i : ι, IsProbDist (z i) := Iff.rfl

/-- Product inner product `∑ i, vecInner (u i) (v i)` on `ι → A → ℝ`. -/
@[expose] def profileInner [Fintype ι] [Fintype A] (u v : ι → A → ℝ) : ℝ :=
  ∑ i : ι, vecInner (u i) (v i)

/-- Definitional sum formula for `profileInner`. -/
theorem profileInner_def [Fintype ι] [Fintype A] (u v : ι → A → ℝ) :
    profileInner u v = ∑ i : ι, vecInner (u i) (v i) := rfl

/-- Squared Euclidean product norm `∑ i, l2NormSq (u i)` on `ι → A → ℝ`. -/
@[expose] def profileL2NormSq [Fintype ι] [Fintype A] (u : ι → A → ℝ) : ℝ :=
  ∑ i : ι, l2NormSq (u i)

/-- Definitional sum formula for `profileL2NormSq`. -/
theorem profileL2NormSq_def [Fintype ι] [Fintype A] (u : ι → A → ℝ) :
    profileL2NormSq u = ∑ i : ι, l2NormSq (u i) := rfl

/-- `profileL2NormSq u` is nonnegative. -/
theorem profileL2NormSq_nonneg [Fintype ι] [Fintype A] (u : ι → A → ℝ) :
    0 ≤ profileL2NormSq u :=
  Finset.sum_nonneg fun _ _ ↦ l2NormSq_nonneg _

/-- `profileL2NormSq (u - v)` equals `∑ i, l2Dist (u i) (v i) ^ 2`. -/
theorem profileL2NormSq_sub_eq_sum_l2Dist_sq [Fintype ι] [Fintype A] (u v : ι → A → ℝ) :
    profileL2NormSq (u - v) = ∑ i : ι, l2Dist (u i) (v i) ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ l2NormSq_sub_eq_l2Dist_sq (u i) (v i)

/-- Symmetry `profileL2NormSq (u - v) = profileL2NormSq (v - u)`. -/
theorem profileL2NormSq_sub_comm [Fintype ι] [Fintype A] (u v : ι → A → ℝ) :
    profileL2NormSq (u - v) = profileL2NormSq (v - u) := by
  simp only [profileL2NormSq_sub_eq_sum_l2Dist_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [l2Dist_comm]

/-- Product Cauchy–Schwarz: `(profileInner u v)^2 ≤ profileL2NormSq u * profileL2NormSq v`. -/
theorem profileInner_sq_le_profileL2NormSq_mul [Fintype ι] [Fintype A] (u v : ι → A → ℝ) :
    profileInner u v ^ 2 ≤ profileL2NormSq u * profileL2NormSq v := by
  have h1 : profileInner u v = ∑ p : ι × A, u p.1 p.2 * v p.1 p.2 := by
    rw [profileInner, Fintype.sum_prod_type]; rfl
  have h2 : profileL2NormSq u = ∑ p : ι × A, u p.1 p.2 ^ 2 := by
    rw [profileL2NormSq, Fintype.sum_prod_type]; rfl
  have h3 : profileL2NormSq v = ∑ p : ι × A, v p.1 p.2 ^ 2 := by
    rw [profileL2NormSq, Fintype.sum_prod_type]; rfl
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : ι × A ↦ u p.1 p.2)
    (fun p : ι × A ↦ v p.1 p.2)

/-- Product Cauchy–Schwarz: `|profileInner u v| ≤ √(profileL2NormSq u) * √(profileL2NormSq v)`. -/
theorem abs_profileInner_le_sqrt [Fintype ι] [Fintype A] (u v : ι → A → ℝ) :
    |profileInner u v| ≤ Real.sqrt (profileL2NormSq u) * Real.sqrt (profileL2NormSq v) := by
  rw [← Real.sqrt_mul (profileL2NormSq_nonneg u), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (profileInner_sq_le_profileL2NormSq_mul u v)

/-- Product Euclidean triangle inequality for `√(profileL2NormSq (· - ·))`. -/
theorem sqrt_profileL2NormSq_sub_triangle [Fintype ι] [Fintype A] (u w v : ι → A → ℝ) :
    Real.sqrt (profileL2NormSq (u - v)) ≤
      Real.sqrt (profileL2NormSq (u - w)) + Real.sqrt (profileL2NormSq (w - v)) := by
  have hsub : u - v = (u - w) + (w - v) := by ext i a; simp
  have hexp : profileL2NormSq ((u - w) + (w - v)) =
      profileL2NormSq (u - w) + 2 * profileInner (u - w) (w - v) + profileL2NormSq (w - v) := by
    simp only [profileL2NormSq, profileInner, Pi.add_apply, l2NormSq_add,
      Finset.sum_add_distrib, Finset.mul_sum]
  have hcs := (le_abs_self _).trans (abs_profileInner_le_sqrt (u - w) (w - v))
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [hsub, hexp, add_sq, Real.sq_sqrt (profileL2NormSq_nonneg _),
    Real.sq_sqrt (profileL2NormSq_nonneg _)]
  linarith

/-- Embedding of a strategy profile `z : ι → A → ℝ` into `EuclideanSpace ℝ (ι × A)`. -/
@[expose] def toProfileEuclid (z : ι → A → ℝ) : EuclideanSpace ℝ (ι × A) :=
  WithLp.toLp 2 (Function.uncurry z)

/-- Projection of a point in `EuclideanSpace ℝ (ι × A)` back to a strategy profile `ι → A → ℝ`. -/
@[expose] def ofProfileEuclid (x : EuclideanSpace ℝ (ι × A)) : ι → A → ℝ :=
  Function.curry (WithLp.ofLp x)

/-- Left inverse `ofProfileEuclid (toProfileEuclid z) = z`. -/
@[simp] theorem ofProfileEuclid_toProfileEuclid (z : ι → A → ℝ) :
    ofProfileEuclid (toProfileEuclid z) = z := rfl

/-- Right inverse `toProfileEuclid (ofProfileEuclid x) = x`. -/
@[simp] theorem toProfileEuclid_ofProfileEuclid (x : EuclideanSpace ℝ (ι × A)) :
    toProfileEuclid (ofProfileEuclid x) = x := rfl

/-- Subtraction compatibility of `toProfileEuclid`. -/
theorem toProfileEuclid_sub (u v : ι → A → ℝ) :
    toProfileEuclid (u - v) = toProfileEuclid u - toProfileEuclid v := rfl

/-- Inner product bridge: `inner ℝ (toProfileEuclid u) (toProfileEuclid v) = profileInner u v`. -/
theorem inner_toProfileEuclid [Fintype ι] [Fintype A] (u v : ι → A → ℝ) :
    inner ℝ (toProfileEuclid u) (toProfileEuclid v) = profileInner u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, profileInner]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    simp [toProfileEuclid, mul_comm]

/-- Squared norm bridge: `‖toProfileEuclid u‖ ^ 2 = profileL2NormSq u`. -/
theorem norm_sq_toProfileEuclid [Fintype ι] [Fintype A] (u : ι → A → ℝ) :
    ‖toProfileEuclid u‖ ^ 2 = profileL2NormSq u := by
  rw [← real_inner_self_eq_norm_sq, inner_toProfileEuclid, profileInner, profileL2NormSq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by simp [sq]

/-- Norm bridge: `‖toProfileEuclid u‖ = √(profileL2NormSq u)`. -/
theorem norm_toProfileEuclid [Fintype ι] [Fintype A] (u : ι → A → ℝ) :
    ‖toProfileEuclid u‖ = Real.sqrt (profileL2NormSq u) := by
  rw [← norm_sq_toProfileEuclid, Real.sqrt_sq (norm_nonneg _)]

/-- Continuity of `toProfileEuclid`. -/
theorem continuous_toProfileEuclid : Continuous (toProfileEuclid (ι := ι) (A := A)) :=
  (PiLp.continuous_toLp 2 (fun _ : ι × A ↦ ℝ)).comp
    (continuous_pi fun p ↦ (continuous_apply p.2).comp (continuous_apply p.1))

/-- Continuity of `ofProfileEuclid`. -/
theorem continuous_ofProfileEuclid : Continuous (ofProfileEuclid (ι := ι) (A := A)) :=
  continuous_pi fun i ↦ continuous_pi fun a ↦
    (continuous_apply (i, a)).comp (PiLp.continuous_ofLp 2 (fun _ : ι × A ↦ ℝ))

/-- The product probability simplex embedded in `EuclideanSpace ℝ (ι × A)`. -/
@[expose] def profileSimplexEuclid [Fintype A] : Set (EuclideanSpace ℝ (ι × A)) :=
  {x | IsProfileProbDist (ofProfileEuclid x)}

/-- Membership characterization for `profileSimplexEuclid`. -/
@[simp] theorem mem_profileSimplexEuclid_iff [Fintype A] {x : EuclideanSpace ℝ (ι × A)} :
    x ∈ profileSimplexEuclid ↔ IsProfileProbDist (ofProfileEuclid x) := Iff.rfl

/-- `profileSimplexEuclid` is nonempty when `A` is nonempty. -/
theorem nonempty_profileSimplexEuclid [Fintype A] [Nonempty A] :
    (profileSimplexEuclid (ι := ι) (A := A)).Nonempty :=
  ⟨toProfileEuclid (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹), fun _ ↦ GameTheory.isProbDist_uniform⟩

/-- `profileSimplexEuclid` is convex. -/
theorem convex_profileSimplexEuclid [Fintype A] :
    Convex ℝ (profileSimplexEuclid (ι := ι) (A := A)) := fun _ hx _ hy _ _ ha hb hab i ↦
  GameTheory.convex_isProbDist (hx i) (hy i) ha hb hab

/-- `profileSimplexEuclid` is compact. -/
theorem isCompact_profileSimplexEuclid [Fintype A] :
    IsCompact (profileSimplexEuclid (ι := ι) (A := A)) := by
  have hpi : IsCompact (Set.univ.pi fun _ : ι ↦ {p : A → ℝ | IsProbDist p}) :=
    isCompact_univ_pi fun _ ↦ GameTheory.isCompact_isProbDist
  have himg : toProfileEuclid '' (Set.univ.pi fun _ : ι ↦ {p : A → ℝ | IsProbDist p}) =
      profileSimplexEuclid := by
    ext x
    exact ⟨fun ⟨_, hz, hx⟩ i ↦ hx ▸ hz i (Set.mem_univ i),
      fun hx ↦ ⟨ofProfileEuclid x, fun i _ ↦ hx i, rfl⟩⟩
  exact himg ▸ hpi.image continuous_toProfileEuclid

/-- Continuous linear functional `w ↦ vecInner v w` on `A → ℝ`. -/
@[expose] noncomputable def monoVecInnerCLM [Fintype A] (v : A → ℝ) : (A → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ vecInner v w
      map_add' := fun w₁ w₂ ↦ vecInner_add_right v w₁ w₂
      map_smul' := fun c w ↦ by simp [vecInner_smul_right] }

/-- Evaluation formula for `monoVecInnerCLM`. -/
@[simp] theorem monoVecInnerCLM_apply [Fintype A] (v w : A → ℝ) :
    monoVecInnerCLM v w = vecInner v w := rfl

/-- `F` is the pseudo-gradient operator `F(z)_i = ∇_{g_i} f_i(g_i, g_{-i})` of the `N`-player game
`f` on the product simplex `Δ^N`. -/
@[expose] def IsPseudoGradientOn [Fintype A] [DecidableEq ι] (f : ι → (ι → A → ℝ) → ℝ)
    (F : (ι → A → ℝ) → (ι → A → ℝ)) : Prop :=
  ∀ z, IsProfileProbDist z → ∀ i : ι,
    HasFDerivAt (fun g ↦ f i (Function.update z i g)) (monoVecInnerCLM (F z i)) (z i)

/-- Monotonicity of `F` on `Δ^N` (`General_Monotone.tex`, Assumption 5.1). -/
@[expose] def IsMonotonePseudoGrad [Fintype ι] [Fintype A] (F : (ι → A → ℝ) → (ι → A → ℝ)) : Prop :=
  ∀ z z', IsProfileProbDist z → IsProfileProbDist z' →
    0 ≤ profileInner (F z - F z') (z - z')

/-- Exact bridge between `IsMonotonePseudoGrad` and `GameTheory.IsMonotoneOperatorOn` on
`profileSimplexEuclid`. -/
theorem isMonotonePseudoGrad_iff_isMonotoneOperatorOn [Fintype ι] [Fintype A]
    (F : (ι → A → ℝ) → (ι → A → ℝ)) :
    IsMonotonePseudoGrad F ↔
      GameTheory.IsMonotoneOperatorOn profileSimplexEuclid
        (fun x ↦ toProfileEuclid (F (ofProfileEuclid x))) := by
  constructor
  · intro h x hx y hy
    rw [← toProfileEuclid_sub, show x - y = toProfileEuclid (ofProfileEuclid x - ofProfileEuclid y)
      from rfl, inner_toProfileEuclid]
    exact h (ofProfileEuclid x) (ofProfileEuclid y) hx hy
  · intro h z z' hz hz'
    have hxy := h (toProfileEuclid z) hz (toProfileEuclid z') hz'
    dsimp only at hxy
    rwa [ofProfileEuclid_toProfileEuclid, ofProfileEuclid_toProfileEuclid, ← toProfileEuclid_sub,
      ← toProfileEuclid_sub, inner_toProfileEuclid] at hxy

/-- `L`-Lipschitz smoothness of `F` on `Δ^N` (`General_Monotone.tex`, Assumption 5.1). -/
@[expose]
def IsSmoothPseudoGrad [Fintype ι] [Fintype A] (L : ℝ) (F : (ι → A → ℝ) → (ι → A → ℝ)) : Prop :=
  ∀ z z', IsProfileProbDist z → IsProfileProbDist z' →
    profileL2NormSq (F z - F z') ≤ L ^ 2 * profileL2NormSq (z - z')

/-- Euclidean norm-bound characterization of `IsSmoothPseudoGrad` for `0 ≤ L`. -/
theorem isSmoothPseudoGrad_iff_norm_le [Fintype ι] [Fintype A] {L : ℝ} (hL : 0 ≤ L)
    (F : (ι → A → ℝ) → (ι → A → ℝ)) :
    IsSmoothPseudoGrad L F ↔
      ∀ z z', IsProfileProbDist z → IsProfileProbDist z' →
        ‖toProfileEuclid (F z) - toProfileEuclid (F z')‖ ≤
          L * ‖toProfileEuclid z - toProfileEuclid z'‖ := by
  constructor
  · intro h z z' hz hz'
    rw [← toProfileEuclid_sub, ← toProfileEuclid_sub, norm_toProfileEuclid, norm_toProfileEuclid]
    calc Real.sqrt (profileL2NormSq (F z - F z'))
        ≤ Real.sqrt (L ^ 2 * profileL2NormSq (z - z')) := Real.sqrt_le_sqrt (h z z' hz hz')
      _ = L * Real.sqrt (profileL2NormSq (z - z')) := by
          rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
  · intro h z z' hz hz'
    have hnorm := h z z' hz hz'
    rw [← toProfileEuclid_sub, ← toProfileEuclid_sub] at hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rwa [mul_pow, norm_sq_toProfileEuclid, norm_sq_toProfileEuclid] at hsq

/-- An `L`-smooth pseudo-gradient operator induces a continuous operator on
`profileSimplexEuclid`. -/
theorem continuousOn_toProfileEuclid_of_isSmoothPseudoGrad [Fintype ι] [Fintype A] {L : ℝ}
    (hL : 0 ≤ L) {F : (ι → A → ℝ) → (ι → A → ℝ)} (hsmooth : IsSmoothPseudoGrad L F) :
    ContinuousOn (fun x : EuclideanSpace ℝ (ι × A) ↦ toProfileEuclid (F (ofProfileEuclid x)))
      profileSimplexEuclid := by
  have hlip : LipschitzOnWith (Real.toNNReal L)
      (fun x : EuclideanSpace ℝ (ι × A) ↦ toProfileEuclid (F (ofProfileEuclid x)))
      profileSimplexEuclid := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [dist_eq_norm, Real.coe_toNNReal L hL] using (isSmoothPseudoGrad_iff_norm_le hL F).mp
      hsmooth (ofProfileEuclid x) (ofProfileEuclid y) hx hy
  exact hlip.continuousOn

/-- Unilateral convexity inequality derived from `IsPseudoGradientOn` and `IsMonotonePseudoGrad`:
for `z ∈ Δ^N` and `g ∈ Δ`, `⟨F(z)_i, g - z_i⟩ ≤ f_i(g, z_{-i}) - f_i(z)`. -/
theorem sub_ge_vecInner_of_isPseudoGradientOn_isMonotone [Fintype ι] [Fintype A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)}
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    {z : ι → A → ℝ} (hz : IsProfileProbDist z) (i : ι) {g : A → ℝ} (hg : IsProbDist g) :
    vecInner (F z i) (g - z i) ≤ f i (Function.update z i g) - f i z := by
  let γ : ℝ → A → ℝ := fun t ↦ z i + t • (g - z i)
  let φ : ℝ → ℝ := fun t ↦ f i (Function.update z i (γ t))
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, IsProbDist (γ t) := fun t ht ↦ by
    have heq : γ t = (1 - t) • z i + t • g := by
      ext a; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    exact heq ▸ GameTheory.convex_isProbDist (hz i) hg (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t)
  have hupd_mem : ∀ t ∈ Icc (0 : ℝ) 1, IsProfileProbDist (Function.update z i (γ t)) :=
    fun t ht j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hγ_mem t ht
      · simpa [Function.update_of_ne hji] using hz j
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ (vecInner (F (Function.update z i (γ t)) i) (g - z i)) t := fun t ht ↦ by
    have hγ' : HasDerivAt γ (g - z i) t := by
      simpa only [zero_add, one_smul] using
        (hasDerivAt_const t (z i)).fun_add ((hasDerivAt_id' t).smul_const (g - z i))
    have hf' : HasFDerivAt (fun p ↦ f i (Function.update z i p))
        (monoVecInnerCLM (F (Function.update z i (γ t)) i)) (γ t) := by
      simpa [Function.update_idem, Function.update_self] using
        hgrad (Function.update z i (γ t)) (hupd_mem t ht) i
    exact hf'.comp_hasDerivAt t hγ'
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ vecInner (F (Function.update z i (γ t)) i) (g - z i)) zero_lt_one
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
  have hφ0 : φ 0 = f i z := by simp [φ, γ]
  have hφ1 : φ 1 = f i (Function.update z i g) := by
    have : γ 1 = g := by ext a; simp [γ]
    simp [φ, this]
  rw [hφ0, hφ1, sub_zero, div_one] at hslope
  have hmon_c := hmono _ z (hupd_mem c (Ioo_subset_Icc_self hc)) hz
  have hinner_c : profileInner (F (Function.update z i (γ c)) - F z)
      (Function.update z i (γ c) - z) =
      c * (vecInner (F (Function.update z i (γ c)) i) (g - z i) - vecInner (F z i) (g - z i)) := by
    rw [profileInner, Finset.sum_eq_single i]
    · simp only [Pi.sub_apply, Function.update_self, vecInner_sub_left]
      have hsub : γ c - z i = c • (g - z i) := by ext a; simp [γ]
      rw [hsub, vecInner_smul_right, vecInner_smul_right]; ring
    · intro j _ hji; simp [Function.update_of_ne hji, vecInner_apply]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hinner_c] at hmon_c
  linarith [(mul_nonneg_iff_of_pos_left hc.1).mp hmon_c]

/-- Entropy-regularized player cost `f_i^τ(z) = f_i(z) - τ H(z_i)`. -/
@[expose] noncomputable def entrRegCost [Fintype A] (f : ι → (ι → A → ℝ) → ℝ) (τ : ℝ) (i : ι)
    (z : ι → A → ℝ) : ℝ :=
  f i z - τ * shannonEntropy (z i)

/-- Evaluation formula for `entrRegCost`. -/
theorem entrRegCost_apply [Fintype A] (f : ι → (ι → A → ℝ) → ℝ) (τ : ℝ) (i : ι)
    (z : ι → A → ℝ) : entrRegCost f τ i z = f i z - τ * shannonEntropy (z i) := rfl

/-- Policy-space Nash equilibrium of an `N`-player cost game on `Δ^N`, defined directly via
`GameTheory.IsNashEquilibriumOn` on utility `-f`. -/
@[expose] def IsMonotoneGameNE [Fintype A] [DecidableEq ι] (f : ι → (ι → A → ℝ) → ℝ)
    (z : ι → A → ℝ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ ↦ {p : A → ℝ | IsProbDist p}) (fun i w ↦ -f i w) z

/-- Unfolded characterization of `IsMonotoneGameNE`. -/
theorem isMonotoneGameNE_iff [Fintype A] [DecidableEq ι] {f : ι → (ι → A → ℝ) → ℝ}
    {z : ι → A → ℝ} :
    IsMonotoneGameNE f z ↔
      IsProfileProbDist z ∧ ∀ i g, IsProbDist g → f i z ≤ f i (Function.update z i g) := by
  simp only [IsMonotoneGameNE, GameTheory.isNashEquilibriumOn_iff, Set.mem_ofPred_eq,
    neg_le_neg_iff, isProfileProbDist_iff]

/-- Policy-space `ε`-Nash equilibrium of an `N`-player cost game on `Δ^N`, defined directly via
`GameTheory.IsEpsNashEquilibriumOn` on utility `-f`. -/
@[expose] def IsMonotoneGameEpsNE [Fintype A] [DecidableEq ι] (f : ι → (ι → A → ℝ) → ℝ) (ε : ℝ)
    (z : ι → A → ℝ) : Prop :=
  GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ {p : A → ℝ | IsProbDist p}) (fun i w ↦ -f i w) ε z

/-- Unfolded characterization of `IsMonotoneGameEpsNE`. -/
theorem isMonotoneGameEpsNE_iff [Fintype A] [DecidableEq ι] {f : ι → (ι → A → ℝ) → ℝ}
    {ε : ℝ} {z : ι → A → ℝ} :
    IsMonotoneGameEpsNE f ε z ↔
      IsProfileProbDist z ∧ ∀ i g, IsProbDist g → f i z - ε ≤ f i (Function.update z i g) := by
  simp only [IsMonotoneGameEpsNE, GameTheory.isEpsNashEquilibriumOn_iff, Set.mem_ofPred_eq,
    isProfileProbDist_iff]
  exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Parameterized in-class Nash equilibrium (`Appendix.tex`, Definition
D.2), defined via `GameTheory.IsNashEquilibriumOn`. -/
@[expose] def IsInClassNE [DecidableEq ι] {Θ : Type*} (f : ι → (ι → A → ℝ) → ℝ)
    (pol : ι → Θ → A → ℝ) (θ : ι → Θ) : Prop :=
  GameTheory.IsNashEquilibriumOn (fun _ ↦ (Set.univ : Set Θ))
    (fun i ψ ↦ -f i (fun j ↦ pol j (ψ j))) θ

/-- Unfolded characterization of `IsInClassNE`. -/
theorem isInClassNE_iff [DecidableEq ι] {Θ : Type*} {f : ι → (ι → A → ℝ) → ℝ}
    {pol : ι → Θ → A → ℝ} {θ : ι → Θ} :
    IsInClassNE f pol θ ↔
      ∀ i (θ_i : Θ),
        f i (fun j ↦ pol j (θ j)) ≤
          f i (Function.update (fun j ↦ pol j (θ j)) i (pol i θ_i)) := by
  simp only [IsInClassNE, GameTheory.isNashEquilibriumOn_iff, Set.mem_univ, implies_true,
    forall_const, true_and, neg_le_neg_iff]
  refine forall₂_congr fun i θ_i ↦ ?_
  have hupd : (fun j ↦ pol j (Function.update θ i θ_i j)) =
      Function.update (fun j ↦ pol j (θ j)) i (pol i θ_i) := by
    ext j a; by_cases hji : j = i <;> [subst hji; skip] <;> simp [Function.update_of_ne, *]
  rw [hupd]

/-- Parameterized `ε`-in-class Nash equilibrium (`Appendix.tex`, Definition
D.3), defined via `GameTheory.IsEpsNashEquilibriumOn`. -/
@[expose] def IsInClassEpsNE [DecidableEq ι] {Θ : Type*} (f : ι → (ι → A → ℝ) → ℝ)
    (pol : ι → Θ → A → ℝ) (ε : ℝ) (θ : ι → Θ) : Prop :=
  GameTheory.IsEpsNashEquilibriumOn (fun _ ↦ (Set.univ : Set Θ))
    (fun i ψ ↦ -f i (fun j ↦ pol j (ψ j))) ε θ

/-- Unfolded characterization of `IsInClassEpsNE`. -/
theorem isInClassEpsNE_iff [DecidableEq ι] {Θ : Type*} {f : ι → (ι → A → ℝ) → ℝ}
    {pol : ι → Θ → A → ℝ} {ε : ℝ} {θ : ι → Θ} :
    IsInClassEpsNE f pol ε θ ↔
      ∀ i (θ_i : Θ),
        f i (fun j ↦ pol j (θ j)) - ε ≤
          f i (Function.update (fun j ↦ pol j (θ j)) i (pol i θ_i)) := by
  simp only [IsInClassEpsNE, GameTheory.isEpsNashEquilibriumOn_iff, Set.mem_univ, implies_true,
    forall_const, true_and]
  refine forall₂_congr fun i θ_i ↦ ?_
  have hupd : (fun j ↦ pol j (Function.update θ i θ_i j)) =
      Function.update (fun j ↦ pol j (θ j)) i (pol i θ_i) := by
    ext j a; by_cases hji : j = i <;> [subst hji; skip] <;> simp [Function.update_of_ne, *]
  rw [hupd]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Setting `ε = 0` in `IsInClassEpsNE` recovers `IsInClassNE`. -/
@[simp] theorem isInClassEpsNE_zero_iff [DecidableEq ι] {Θ : Type*} {f : ι → (ι → A → ℝ) → ℝ}
    {pol : ι → Θ → A → ℝ} {θ : ι → Θ} :
    IsInClassEpsNE f pol 0 θ ↔ IsInClassNE f pol θ := by
  simp [IsInClassEpsNE, IsInClassNE]

end Setup

/-! ### 2. Fixed-point lemma, Rosen existence, and Lemma `lemma:optimal_solution_N_player` -/

section EquilibriumExistence
variable {ι A : Type*} [Fintype A]

/-- Fixed-point theorem on the product probability simplex `Δ^N`, deduced directly from
`GameTheory.exists_isVariationalInequalitySol_of_compact_convex`. -/
theorem exists_fixedPoint_profileSimplex [Finite ι] [Nonempty A]
    {T : (ι → A → ℝ) → (ι → A → ℝ)}
    (hmaps : ∀ z, IsProfileProbDist z → IsProfileProbDist (T z))
    (hcont : ContinuousOn
      (fun x : EuclideanSpace ℝ (ι × A) ↦ toProfileEuclid (T (ofProfileEuclid x)))
      profileSimplexEuclid) :
    ∃ z, IsProfileProbDist z ∧ T z = z := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let G : EuclideanSpace ℝ (ι × A) → EuclideanSpace ℝ (ι × A) :=
    fun x ↦ x - toProfileEuclid (T (ofProfileEuclid x))
  have hG_cont : ContinuousOn G profileSimplexEuclid := continuousOn_id.sub hcont
  obtain ⟨x, hx_mem, hvi⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    nonempty_profileSimplexEuclid isCompact_profileSimplexEuclid convex_profileSimplexEuclid hG_cont
  have hle := hvi (toProfileEuclid (T (ofProfileEuclid x))) (hmaps _ hx_mem)
  have hneg : toProfileEuclid (T (ofProfileEuclid x)) - x = -(G x) := by dsimp only [G]; abel
  rw [hneg, inner_neg_right, real_inner_self_eq_norm_sq] at hle
  have hG0 : G x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (G x)])
  have hxeq : toProfileEuclid (T (ofProfileEuclid x)) = x := (sub_eq_zero.mp hG0).symm
  exact ⟨ofProfileEuclid x, hx_mem, by simpa using congrArg ofProfileEuclid hxeq⟩

/-- **Existence of an unregularized Nash equilibrium** for any smooth monotone `N`-player game on
the product simplex `Δ^N` (Rosen 1965, cited in `General_Monotone.tex` line 31). -/
theorem exists_isMonotoneGameNE_of_monotone_smooth [Fintype ι] [Nonempty A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    (hsmooth : IsSmoothPseudoGrad L F) :
    ∃ z, IsMonotoneGameNE f z := by
  obtain ⟨x, hx_mem, hvi⟩ := GameTheory.exists_isVariationalInequalitySol_of_compact_convex
    nonempty_profileSimplexEuclid isCompact_profileSimplexEuclid convex_profileSimplexEuclid
    (continuousOn_toProfileEuclid_of_isSmoothPseudoGrad hL hsmooth)
  refine ⟨ofProfileEuclid x, isMonotoneGameNE_iff.mpr ⟨hx_mem, fun i g hg ↦ ?_⟩⟩
  set z := ofProfileEuclid x
  have hz' : IsProfileProbDist (Function.update z i g) := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hg
    · simpa [Function.update_of_ne hji] using hx_mem j
  have hvi_i := hvi (toProfileEuclid (Function.update z i g)) hz'
  rw [show toProfileEuclid (Function.update z i g) - x =
      toProfileEuclid (Function.update z i g - z) from rfl, inner_toProfileEuclid,
    profileInner, Finset.sum_eq_single i] at hvi_i
  · simp only [Pi.sub_apply, Function.update_self] at hvi_i
    linarith [sub_ge_vecInner_of_isPseudoGradientOn_isMonotone hgrad hmono hx_mem i hg]
  · intro j _ hji; simp [Function.update_of_ne hji, vecInner_apply]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Continuity of `softmax : (A → ℝ) → (A → ℝ)`. -/
theorem continuous_softmax [Nonempty A] : Continuous (softmax (A := A)) := by
  refine continuous_pi fun a ↦ ?_
  have hne : ∀ θ : A → ℝ, ∑ b : A, Real.exp (θ b) ≠ 0 := fun θ ↦
    (Finset.sum_pos (fun b _ ↦ Real.exp_pos (θ b)) Finset.univ_nonempty).ne'
  have hfun : (fun θ : A → ℝ ↦ softmax θ a) =
      fun θ ↦ Real.exp (θ a) / ∑ b : A, Real.exp (θ b) :=
    funext fun θ ↦ softmax_apply θ a
  rw [hfun]
  exact Continuous.div (by fun_prop) (by fun_prop) hne

/-- Two strictly positive distributions `p, q` satisfy
`vecInner (log p - log q) (p - q) = KL(p ‖ q) + KL(q ‖ p)`. -/
theorem vecInner_log_sub_eq_kl_add_kl {p q : A → ℝ} (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    vecInner (fun a ↦ Real.log (p a) - Real.log (q a)) (p - q) =
      discreteKLDiv p q + discreteKLDiv q p := by
  rw [discreteKLDiv_eq_sum_log_sub hq, discreteKLDiv_eq_sum_log_sub hp, vecInner_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply]; ring

/-- Existence and uniqueness of the softmax fixed point `z⋆ i = softmax (-F(z⋆)_i / τ)` for any
smooth monotone pseudo-gradient `F` and `τ > 0`. -/
theorem existsUnique_softmaxFixedPoint_regMonotone [Fintype ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ)
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F) :
    ∃! zStar : ι → A → ℝ,
      IsProfileProbDist zStar ∧ ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ) := by
  let T : (ι → A → ℝ) → (ι → A → ℝ) := fun z i ↦ softmax (fun a ↦ -F z i a / τ)
  have hT_cont : ContinuousOn (fun x : EuclideanSpace ℝ (ι × A) ↦
      toProfileEuclid (T (ofProfileEuclid x))) profileSimplexEuclid := by
    have hF_cont : ContinuousOn (fun x : EuclideanSpace ℝ (ι × A) ↦ F (ofProfileEuclid x))
        profileSimplexEuclid :=
      continuous_ofProfileEuclid.comp_continuousOn
        (continuousOn_toProfileEuclid_of_isSmoothPseudoGrad hL hsmooth)
    have hsm_cont : Continuous (fun w : ι → A → ℝ ↦
        fun i : ι ↦ softmax (fun a ↦ -w i a / τ)) :=
      continuous_pi fun i ↦ continuous_softmax.comp (continuous_pi fun a ↦ by fun_prop)
    exact continuous_toProfileEuclid.comp_continuousOn (hsm_cont.comp_continuousOn hF_cont)
  obtain ⟨zStar, hzStar, hfix⟩ :=
    exists_fixedPoint_profileSimplex (T := T) (fun _ _ _ ↦ isProbDist_softmax _) hT_cont
  refine ⟨zStar, ⟨hzStar, fun i ↦ (congrFun hfix i).symm⟩, ?_⟩
  rintro z ⟨hz, hz_sm⟩
  have hzStar_sm : ∀ i, zStar i = softmax (fun a ↦ -F zStar i a / τ) :=
    fun i ↦ (congrFun hfix i).symm
  have hpos_z : ∀ i a, 0 < z i a := fun i a ↦ by rw [hz_sm i]; exact softmax_pos _ a
  have hpos_s : ∀ i a, 0 < zStar i a := fun i a ↦ by rw [hzStar_sm i]; exact softmax_pos _ a
  have hinner_i : ∀ i : ι,
      τ * (discreteKLDiv (z i) (zStar i) + discreteKLDiv (zStar i) (z i)) =
        -vecInner (F z i - F zStar i) (z i - zStar i) := fun i ↦ by
    rw [← vecInner_log_sub_eq_kl_add_kl (hpos_z i) (hpos_s i), ← vecInner_smul_left]
    set c : ℝ := -τ * Real.log (∑ b : A, Real.exp (-F z i b / τ)) +
        τ * Real.log (∑ b : A, Real.exp (-F zStar i b / τ))
    have hvec : τ • (fun a ↦ Real.log (z i a) - Real.log (zStar i a)) =
        -(F z i - F zStar i) + fun _ ↦ c := by
      ext a
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
      rw [hz_sm i, hzStar_sm i, log_softmax, log_softmax]
      dsimp only [c]; field_simp [hτ.ne']; ring
    rw [hvec, vecInner_add_left, vecInner_const_sub_eq_zero c (hz i) (hzStar i), add_zero,
      vecInner_apply, vecInner_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.neg_apply, Pi.sub_apply]; ring
  have hsum : τ * (profileKL z zStar + profileKL zStar z) =
      -profileInner (F z - F zStar) (z - zStar) := by
    rw [profileKL_def, profileKL_def, ← Finset.sum_add_distrib, Finset.mul_sum, profileInner,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hinner_i i
  have hkl_nn1 := profileKL_nonneg hz hzStar fun i a ha ↦ absurd ha (hpos_s i a).ne'
  have hkl_nn2 := profileKL_nonneg hzStar hz fun i a ha ↦ absurd ha (hpos_z i a).ne'
  have hkl0 : profileKL z zStar = 0 := by
    have hle0 : τ * (profileKL z zStar + profileKL zStar z) ≤ 0 := by
      rw [hsum]; linarith [hmono z zStar hz hzStar]
    linarith [nonpos_of_mul_nonpos_right hle0 hτ]
  ext i a
  have hi0 : discreteKLDiv (z i) (zStar i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      discreteKLDiv_nonneg (hz j).nonneg (hzStar j).nonneg (hz j).sum_eq_one (hzStar j).sum_eq_one
        fun b hb ↦ absurd hb (hpos_s j b).ne').mp hkl0 i (Finset.mem_univ i)
  exact congrFun ((discreteKLDiv_eq_zero_iff (hz i) (hzStar i) (hpos_s i)).mp hi0) a

/-- If `z⋆` satisfies `z⋆ i = softmax (-F(z⋆)_i / τ)`, then `z⋆` is a policy-space Nash
equilibrium of `entrRegCost f τ` on `Δ^N`. -/
theorem isMonotoneGameNE_entrRegCost_of_softmax [Fintype ι] [Nonempty A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {τ : ℝ} (hτ : 0 < τ)
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    {zStar : ι → A → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ)) :
    IsMonotoneGameNE (entrRegCost f τ) zStar := by
  rw [isMonotoneGameNE_iff]
  refine ⟨hzStar, fun i g hg ↦ ?_⟩
  have hconv := sub_ge_vecInner_of_isPseudoGradientOn_isMonotone hgrad hmono hzStar i hg
  have hgap := linear_sub_tau_entropy_sub_softmax hτ (F zStar i) hg
  rw [← hsm i] at hgap
  have hkl_nn : 0 ≤ discreteKLDiv g (zStar i) :=
    discreteKLDiv_nonneg hg.nonneg (hzStar i).nonneg hg.sum_eq_one (hzStar i).sum_eq_one
      fun a ha ↦ absurd ha (by rw [hsm i]; exact (softmax_pos _ a).ne')
  have hlin := vecInner_sub_right (F zStar i) g (zStar i)
  simp only [entrRegCost, Function.update_self]
  nlinarith

/-- **Softmax characterization of parameterized regularized NE**
(Lemma 5.2): a parameter profile `θ⋆` is an in-class NE of the
regularized game Eq. (5.2) iff
`softmax (θ⋆ i) = softmax (-F(softmax ∘ θ⋆)_i / τ)` for all `i`. -/
theorem isInClassNE_entrRegCost_iff_softmax [Fintype ι] [Nonempty A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {τ : ℝ} (hτ : 0 < τ)
    (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    {θStar : ι → A → ℝ} :
    IsInClassNE (entrRegCost f τ) (fun _ ↦ softmax) θStar ↔
      ∀ i : ι, softmax (θStar i) = softmax (fun a ↦ -F (fun j ↦ softmax (θStar j)) i a / τ) := by
  classical
  set zStar : ι → A → ℝ := fun j ↦ softmax (θStar j)
  have hzStar : IsProfileProbDist zStar := fun j ↦ isProbDist_softmax (θStar j)
  constructor
  · intro hne i
    have hne' := isInClassNE_iff.mp hne i
    have hpos : ∀ a : A, 0 < zStar i a := fun a ↦ softmax_pos (θStar i) a
    have hconst : ∀ a b : A,
        F zStar i a + τ * Real.log (zStar i a) = F zStar i b + τ * Real.log (zStar i b) := by
      intro a b
      let v : A → ℝ := fun c ↦ (if c = a then 1 else 0) - (if c = b then 1 else 0)
      let γ : ℝ → A → ℝ := fun t ↦ zStar i + t • v
      let φ : ℝ → ℝ := fun t ↦ entrRegCost f τ i (Function.update zStar i (γ t))
      let r : ℝ := min (zStar i a) (zStar i b) / 2
      have hr : 0 < r := half_pos (lt_min (hpos a) (hpos b))
      have hloc : IsLocalMin φ 0 := by
        refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) fun t ht ↦ ?_
        have hγ_pos : ∀ c : A, 0 < γ t c := fun c ↦ by
          simp only [γ, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hca : c = a <;> by_cases hcb : c = b
          · subst hca; subst hcb; simp [hpos c]
          · subst hca
            have h1 : r ≤ zStar i c / 2 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
            simp only [↓reduceIte, hcb, sub_zero, mul_one]; linarith [ht.1, hpos c]
          · subst hcb
            have h1 : r ≤ zStar i c / 2 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
            simp only [hca, ↓reduceIte, zero_sub, mul_neg, mul_one]; linarith [ht.2, hpos c]
          · simp [hca, hcb, hpos c]
        have hγ_dist : IsProbDist (γ t) := isProbDist_iff.mpr ⟨fun c ↦ (hγ_pos c).le, by
          simp only [γ, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, (hzStar i).sum_eq_one, Finset.sum_sub_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte, sub_self, mul_zero, add_zero]⟩
        have hmin_t := hne' (fun c ↦ Real.log (γ t c))
        rw [softmax_log_eq hγ_dist hγ_pos] at hmin_t
        have hφ0 : φ 0 = entrRegCost f τ i zStar := by simp [φ, γ]
        simpa [φ, hφ0] using hmin_t
      have hderiv_f : HasDerivAt (fun t ↦ f i (Function.update zStar i (γ t)))
          (vecInner (F zStar i) v) 0 := by
        have hγ' : HasDerivAt γ v 0 := by
          simpa only [zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) (zStar i)).fun_add
            ((hasDerivAt_id' (0 : ℝ)).smul_const v)
        have hf' := hgrad zStar hzStar i
        rw [show zStar i = γ 0 by ext c; simp [γ]] at hf'
        exact hf'.comp_hasDerivAt 0 hγ'
      have hderiv_H : HasDerivAt (fun t ↦ shannonEntropy (γ t))
          (-vecInner (fun c ↦ Real.log (zStar i c) + 1) v) 0 := by
        have hfun : (fun t ↦ shannonEntropy (γ t)) =
            fun t ↦ -∑ c : A, γ t c * Real.log (γ t c) :=
          funext fun t ↦ shannonEntropy_eq_neg_sum_mul_log (γ t)
        rw [hfun]
        have hsum : HasDerivAt (fun t ↦ ∑ c : A, γ t c * Real.log (γ t c))
            (∑ c : A, (Real.log (zStar i c) + 1) * v c) 0 := by
          refine HasDerivAt.fun_sum fun c _ ↦ ?_
          have hc : HasDerivAt (fun t ↦ γ t c) (v c) 0 := by
            have h1 := (hasDerivAt_const (0 : ℝ) (zStar i c)).fun_add
              ((hasDerivAt_id (0 : ℝ)).mul_const (v c))
            simpa [γ] using h1
          have hmul := hc.mul (hc.log (by simpa [γ] using (hpos c).ne'))
          simp only [γ, Pi.add_apply, Pi.smul_apply, zero_smul, add_zero] at hmul
          convert hmul using 1
          field_simp [(hpos c).ne']
        simpa [vecInner_apply] using hsum.fun_neg
      have hderiv_φ : HasDerivAt φ
          (vecInner (F zStar i) v + τ * vecInner (fun c ↦ Real.log (zStar i c) + 1) v) 0 := by
        have hfun : φ = fun t ↦ f i (Function.update zStar i (γ t)) - τ * shannonEntropy (γ t) := by
          ext t; simp [φ, entrRegCost]
        rw [hfun]
        simpa [sub_neg_eq_add] using hderiv_f.fun_sub (hderiv_H.const_mul τ)
      have h0 := hloc.hasDerivAt_eq_zero hderiv_φ
      have hv_eval : ∀ w : A → ℝ, vecInner w v = w a - w b := fun w ↦ by
        simp only [vecInner_apply, v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hv_eval, hv_eval] at h0; linarith
    obtain ⟨a₀⟩ := ‹Nonempty A›
    rw [eq_softmax_iff_proportional (hzStar i)]
    refine ⟨Real.exp (Real.log (zStar i a₀) + F zStar i a₀ / τ), Real.exp_pos _, fun a ↦ ?_⟩
    rw [← Real.exp_add]
    have hdiv : F zStar i a / τ + Real.log (zStar i a) =
        F zStar i a₀ / τ + Real.log (zStar i a₀) := by
      have := congrArg (· / τ) (hconst a a₀)
      field_simp [hτ.ne'] at this ⊢; linarith
    have hexp : Real.log (zStar i a₀) + F zStar i a₀ / τ + -F zStar i a / τ =
        Real.log (zStar i a) := by rw [neg_div]; linarith
    rw [hexp, Real.exp_log (hpos a)]
  · intro hsm
    have hne := isMonotoneGameNE_entrRegCost_of_softmax hτ hgrad hmono hzStar hsm
    exact isInClassNE_iff.mpr fun i θ_i ↦
      (isMonotoneGameNE_iff.mp hne).2 i (softmax θ_i) (isProbDist_softmax θ_i)

/-- **Policy-space equivalence for regularized NE**: every policy-space NE of `entrRegCost f τ` on
`Δ^N` coincides with the unique softmax fixed point. -/
theorem isMonotoneGameNE_entrRegCost_iff_softmax [Fintype ι] [Nonempty A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {L τ : ℝ} (hL : 0 ≤ L)
    (hτ : 0 < τ) (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    (hsmooth : IsSmoothPseudoGrad L F) {z : ι → A → ℝ} (hz : IsProfileProbDist z) :
    IsMonotoneGameNE (entrRegCost f τ) z ↔ ∀ i : ι, z i = softmax (fun a ↦ -F z i a / τ) := by
  constructor
  · intro hne
    obtain ⟨zStar, ⟨hzStar, hsm⟩, _⟩ :=
      existsUnique_softmaxFixedPoint_regMonotone hL hτ hmono hsmooth
    have hpos_s : ∀ i a, 0 < zStar i a := fun i a ↦ by rw [hsm i]; exact softmax_pos _ a
    have hterm : ∀ i : ι,
        τ * discreteKLDiv (z i) (zStar i) ≤ -vecInner (F z i - F zStar i) (z i - zStar i) := by
      intro i
      have hgap := linear_sub_tau_entropy_sub_softmax hτ (F zStar i) (hz i)
      rw [← hsm i] at hgap
      have hdir : 0 ≤ vecInner (F z i) (zStar i - z i) +
          τ * (shannonEntropy (z i) - shannonEntropy (zStar i)) := by
        let γ : ℝ → A → ℝ := fun t ↦ z i + t • (zStar i - z i)
        let φ : ℝ → ℝ := fun t ↦ f i (Function.update z i (γ t))
        have hderiv : HasDerivAt φ (vecInner (F z i) (zStar i - z i)) 0 := by
          have hγ' : HasDerivAt γ (zStar i - z i) 0 := by
            simpa only [zero_add, one_smul] using (hasDerivAt_const (0 : ℝ) (z i)).fun_add
              ((hasDerivAt_id' (0 : ℝ)).smul_const (zStar i - z i))
          have hf' := hgrad z hz i
          rw [show z i = γ 0 by ext a; simp [γ]] at hf'
          exact hf'.comp_hasDerivAt 0 hγ'
        have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0)
            (𝓝 (vecInner (F z i) (zStar i - z i))) := by
          simpa [slope_def_field] using hderiv.tendsto_slope_zero
        let tn : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
        have htn_pos : ∀ n, 0 < tn n := fun n ↦ by dsimp only [tn]; positivity
        have htn_lt1 : ∀ n, tn n < 1 := fun n ↦
          (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have htn_lim : Tendsto tn atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨by
            have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
            simpa [tn, Function.comp_def, Nat.cast_add, add_assoc, one_add_one_eq_two] using h1,
            Eventually.of_forall fun n ↦ (htn_pos n).ne'⟩
        refine ge_of_tendsto' ((hslope.comp htn_lim).add tendsto_const_nhds) fun n ↦ ?_
        have hγ_eq : γ (tn n) = (1 - tn n) • z i + tn n • zStar i := by
          ext a; simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
        have hγ_dist : IsProbDist (γ (tn n)) := hγ_eq ▸ GameTheory.convex_isProbDist (hz i)
          (hzStar i) (sub_nonneg.mpr (htn_lt1 n).le) (htn_pos n).le (sub_add_cancel 1 (tn n))
        have hopt := (isMonotoneGameNE_iff.mp hne).2 i (γ (tn n)) hγ_dist
        simp only [entrRegCost, Function.update_self] at hopt
        have hconvH := (isStronglyConvexWrt_l1NormVec_negShannonEntropy.convexOn zero_le_one).2
          (hz i) (hzStar i) (sub_nonneg.mpr (htn_lt1 n).le) (htn_pos n).le
          (sub_add_cancel 1 (tn n))
        rw [← hγ_eq] at hconvH
        simp only [negShannonEntropy_def, smul_eq_mul] at hconvH
        have hφ0 : φ 0 = f i z := by simp [φ, γ]
        have hnum : 0 ≤ (φ (tn n) - φ 0) +
            tn n * (τ * (shannonEntropy (z i) - shannonEntropy (zStar i))) := by
          dsimp only [φ]; nlinarith
        have hmul := mul_nonneg (inv_nonneg.mpr (htn_pos n).le) hnum
        rw [mul_add, inv_mul_cancel_left₀ (htn_pos n).ne'] at hmul
        exact hmul
      have hlin1 := (vecInner_sub_right (F zStar i) (z i) (zStar i)).symm
      have hlin2 : vecInner (F z i) (zStar i - z i) = -vecInner (F z i) (z i - zStar i) := by
        rw [vecInner_apply, vecInner_apply, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply]; ring
      have hsub := vecInner_sub_left (F z i) (F zStar i) (z i - zStar i)
      linarith
    have hsum : τ * profileKL z zStar ≤ -profileInner (F z - F zStar) (z - zStar) := by
      rw [profileKL_def, Finset.mul_sum, profileInner, ← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    have hkl_nn := profileKL_nonneg hz hzStar fun i a ha ↦ absurd ha (hpos_s i a).ne'
    have hkl0 : profileKL z zStar = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hmono z zStar hz hzStar]) hτ) hkl_nn
    have hzeq : z = zStar := by
      ext i a
      have hi0 : discreteKLDiv (z i) (zStar i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          discreteKLDiv_nonneg (hz j).nonneg (hzStar j).nonneg (hz j).sum_eq_one
            (hzStar j).sum_eq_one fun b hb ↦ absurd hb (hpos_s j b).ne').mp
          hkl0 i (Finset.mem_univ i)
      exact congrFun ((discreteKLDiv_eq_zero_iff (hz i) (hzStar i) (hpos_s i)).mp hi0) a
    exact hzeq ▸ hsm
  · exact isMonotoneGameNE_entrRegCost_of_softmax hτ hgrad hmono hz

/-- **Lemma `lemma:optimal_solution_N_player`** (`General_Monotone.tex`, Lemma 5.2):
for any smooth monotone `N`-player game and `τ > 0`, the regularized game
Eq. (5.2) admits a finite-parameter Nash equilibrium `θ⋆` with unique
equilibrium policy profile `z⋆`, characterized by `z⋆ i = softmax (-F(z⋆)_i / τ)` and realized
canonically by `θ⋆ i = -(1 / τ) • F(z⋆)_i`. -/
theorem lemma_optimal_solution_N_player [Fintype ι] [Nonempty A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {L τ : ℝ} (hL : 0 ≤ L)
    (hτ : 0 < τ) (hgrad : IsPseudoGradientOn f F) (hmono : IsMonotonePseudoGrad F)
    (hsmooth : IsSmoothPseudoGrad L F) :
    ∃ zStar : ι → A → ℝ,
      IsMonotoneGameNE (entrRegCost f τ) zStar ∧
      (∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ)) ∧
      IsInClassNE (entrRegCost f τ) (fun _ ↦ softmax) (fun i a ↦ -F zStar i a / τ) ∧
      (∀ θ : ι → A → ℝ,
        IsInClassNE (entrRegCost f τ) (fun _ ↦ softmax) θ ↔ ∀ i : ι, softmax (θ i) = zStar i) := by
  obtain ⟨zStar, ⟨hzStar, hsm⟩, huniq⟩ :=
    existsUnique_softmaxFixedPoint_regMonotone hL hτ hmono hsmooth
  refine ⟨zStar, isMonotoneGameNE_entrRegCost_of_softmax hτ hgrad hmono hzStar hsm, hsm, ?_, ?_⟩
  · rw [isInClassNE_entrRegCost_iff_softmax hτ hgrad hmono]
    intro i
    rw [show (fun j ↦ softmax (fun a ↦ -F zStar j a / τ)) = zStar from funext fun j ↦ (hsm j).symm]
  · intro θ
    rw [isInClassNE_entrRegCost_iff_softmax hτ hgrad hmono]
    exact ⟨fun hθ i ↦ congrFun (huniq _ ⟨fun j ↦ isProbDist_softmax (θ j), hθ⟩) i,
      fun hθ i ↦ by rw [show (fun j ↦ softmax (θ j)) = zStar from funext hθ, hθ i]; exact hsm i⟩

end EquilibriumExistence

/-! ### 3. Optimistic NPG (`alg:ogda_monotone`), `Lemma_1`, and `Theorem 5.3` -/

section OptimisticNPG
variable {ι A : Type*} [Fintype A]

/-- Coupled parameter iterates `(θ_t, θ̄_t)` of Optimistic NPG for multi-player monotone games
(`Appendix.tex`, Algorithm 3):
`θ̄_{t+1,i} = (1 - η τ) θ_{t,i} - η F(z̄_t)_i`,
`θ_{t+1,i} = (1 - η τ) θ_{t,i} - η F(z̄_{t+1})_i`. -/
@[expose] noncomputable def ogdaMonotonePair (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) : ℕ → (ι → A → ℝ) × (ι → A → ℝ)
  | 0 => (θ₀, θBar₀)
  | t + 1 =>
    let prev := ogdaMonotonePair F η τ θ₀ θBar₀ t
    let θBarNext := fun i ↦ (1 - η * τ) • prev.1 i - η • F (fun j ↦ softmax (prev.2 j)) i
    let θNext := fun i ↦ (1 - η * τ) • prev.1 i - η • F (fun j ↦ softmax (θBarNext j)) i
    (θNext, θBarNext)

/-- Main parameter sequence `θ_t` of Optimistic NPG (`alg:ogda_monotone`). -/
@[expose] noncomputable def ogdaMonotoneTheta (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) : ι → A → ℝ :=
  (ogdaMonotonePair F η τ θ₀ θBar₀ t).1

/-- Extrapolated parameter sequence `θ̄_t` of Optimistic NPG (`alg:ogda_monotone`). -/
@[expose] noncomputable def ogdaMonotoneThetaBar (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) : ι → A → ℝ :=
  (ogdaMonotonePair F η τ θ₀ θBar₀ t).2

/-- Main softmax policy profile `z_t = (softmax (θ_{t,i}))_i` of Optimistic NPG. -/
@[expose] noncomputable def ogdaMonotonePolicy (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) (i : ι) : A → ℝ :=
  softmax (ogdaMonotoneTheta F η τ θ₀ θBar₀ t i)

/-- Extrapolated softmax policy profile `z̄_t = (softmax (θ̄_{t,i}))_i` of Optimistic NPG. -/
@[expose] noncomputable def ogdaMonotonePolicyBar (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) (i : ι) : A → ℝ :=
  softmax (ogdaMonotoneThetaBar F η τ θ₀ θBar₀ t i)

/-- Evaluation formula for `ogdaMonotonePolicy`. -/
theorem ogdaMonotonePolicy_apply (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) (i : ι) :
    ogdaMonotonePolicy F η τ θ₀ θBar₀ t i =
      softmax (ogdaMonotoneTheta F η τ θ₀ θBar₀ t i) := rfl

/-- Evaluation formula for `ogdaMonotonePolicyBar`. -/
theorem ogdaMonotonePolicyBar_apply (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) (i : ι) :
    ogdaMonotonePolicyBar F η τ θ₀ θBar₀ t i =
      softmax (ogdaMonotoneThetaBar F η τ θ₀ θBar₀ t i) := rfl

/-- Initial value of `ogdaMonotoneTheta`. -/
@[simp] theorem ogdaMonotoneTheta_zero (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) : ogdaMonotoneTheta F η τ θ₀ θBar₀ 0 = θ₀ := rfl

/-- Initial value of `ogdaMonotoneThetaBar`. -/
@[simp] theorem ogdaMonotoneThetaBar_zero (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) : ogdaMonotoneThetaBar F η τ θ₀ θBar₀ 0 = θBar₀ := rfl

/-- One-step recursion for `ogdaMonotoneThetaBar`. -/
theorem ogdaMonotoneThetaBar_succ (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) (i : ι) :
    ogdaMonotoneThetaBar F η τ θ₀ θBar₀ (t + 1) i =
      (1 - η * τ) • ogdaMonotoneTheta F η τ θ₀ θBar₀ t i -
        η • F (ogdaMonotonePolicyBar F η τ θ₀ θBar₀ t) i := rfl

/-- One-step recursion for `ogdaMonotoneTheta`. -/
theorem ogdaMonotoneTheta_succ (F : (ι → A → ℝ) → (ι → A → ℝ)) (η τ : ℝ)
    (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ) (i : ι) :
    ogdaMonotoneTheta F η τ θ₀ θBar₀ (t + 1) i =
      (1 - η * τ) • ogdaMonotoneTheta F η τ θ₀ θBar₀ t i -
        η • F (ogdaMonotonePolicyBar F η τ θ₀ θBar₀ (t + 1)) i := rfl

/-- Policy-space equivalence to regularized multiplicative weights: for any parameter update
`θ_next = (1 - η τ) • θ_curr - η • g`, the induced softmax policies satisfy
`log z_next = (1 - η τ) log z_curr - η g + c · 1`. -/
theorem softmax_step_log_eq [Nonempty A] {η τ : ℝ} (θ_curr θ_next g : A → ℝ)
    (hstep : θ_next = (1 - η * τ) • θ_curr - η • g) :
    ∃ c : ℝ, ∀ a : A,
      Real.log (softmax θ_next a) = (1 - η * τ) * Real.log (softmax θ_curr a) - η * g a + c := by
  refine ⟨(1 - η * τ) * Real.log (∑ b : A, Real.exp (θ_curr b)) -
      Real.log (∑ b : A, Real.exp (θ_next b)), fun a ↦ ?_⟩
  rw [log_softmax θ_next a, log_softmax θ_curr a, hstep]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Nonnegativity helper for `profileKL` when the second argument is a softmax profile. -/
theorem profileKL_nonneg_softmax [Fintype ι] [Nonempty A] {z : ι → A → ℝ}
    (hz : IsProfileProbDist z) (θ : ι → A → ℝ) :
    0 ≤ profileKL z (fun i ↦ softmax (θ i)) :=
  profileKL_nonneg hz (fun i ↦ isProbDist_softmax (θ i))
    fun i a ha ↦ absurd ha (softmax_pos (θ i) a).ne'

/-- **Lemma `Lemma_1`** (`Appendix.tex`, lines 770–817): for any regularized mirror-descent update
`θ_next i = (1 - η τ) • θ_curr i - η • F(z)_i`,
`∑ i, ⟨log z_next_i - (1 - η τ) log z_curr_i - η τ log z⋆_i, z_i - z⋆_i⟩ ≤ 0`. -/
theorem lemma_1_monotone_mirror_step [Fintype ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {η τ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (hmono : IsMonotonePseudoGrad F) {θ_curr θ_next z zStar : ι → A → ℝ}
    (hz : IsProfileProbDist z) (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    (hstep : ∀ i : ι, θ_next i = (1 - η * τ) • θ_curr i - η • F z i) :
    ∑ i : ι, vecInner
      (fun a ↦ Real.log (softmax (θ_next i) a) - (1 - η * τ) * Real.log (softmax (θ_curr i) a) -
        η * τ * Real.log (zStar i a))
      (z i - zStar i) ≤ 0 := by
  have hi_eq : ∀ i : ι,
      vecInner
        (fun a ↦ Real.log (softmax (θ_next i) a) - (1 - η * τ) * Real.log (softmax (θ_curr i) a) -
          η * τ * Real.log (zStar i a))
        (z i - zStar i) =
      -η * vecInner (F z i - F zStar i) (z i - zStar i) := fun i ↦ by
    obtain ⟨c₁, hc₁⟩ := softmax_step_log_eq (θ_curr i) (θ_next i) (F z i) (hstep i)
    set c₂ : ℝ := η * τ * Real.log (∑ b : A, Real.exp (-F zStar i b / τ))
    have hlogS : ∀ a, Real.log (zStar i a) =
        -F zStar i a / τ - Real.log (∑ b : A, Real.exp (-F zStar i b / τ)) := fun a ↦ by
      rw [hsm i]; exact log_softmax (fun b ↦ -F zStar i b / τ) a
    have hvec : (fun a ↦ Real.log (softmax (θ_next i) a) -
          (1 - η * τ) * Real.log (softmax (θ_curr i) a) - η * τ * Real.log (zStar i a)) =
        (-η) • (F z i - F zStar i) + fun _ ↦ (c₁ + c₂) := by
      ext a
      rw [hc₁ a, hlogS a]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      dsimp only [c₂]; field_simp [hτ.ne']; ring
    rw [hvec, vecInner_add_left, vecInner_smul_left,
      vecInner_const_sub_eq_zero (c₁ + c₂) (hz i) (hzStar i), add_zero]
  have hsum : ∑ i : ι, vecInner
      (fun a ↦ Real.log (softmax (θ_next i) a) - (1 - η * τ) * Real.log (softmax (θ_curr i) a) -
        η * τ * Real.log (zStar i a))
      (z i - zStar i) = -η * profileInner (F z - F zStar) (z - zStar) := by
    rw [profileInner, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hi_eq i
  rw [hsum]; nlinarith [hmono z zStar hz hzStar]

/-- **Shared KL descent inequality Eq. (D.18)** (`Appendix.tex`, lines 826–830):
for any update `θ_next i = (1 - η τ) • θ_curr i - η • F(z̄)_i` with strictly positive `z̄ ∈ Δ^N`,
`(1 - η τ) KL(z̄ ‖ z_curr) + η τ KL(z̄ ‖ z⋆) + KL(z_next ‖ z̄) - ⟨log z̄ - log z_next, z̄ - z_next⟩
+ KL(z⋆ ‖ z_next) ≤ (1 - η τ) KL(z⋆ ‖ z_curr)`. -/
theorem monotone_common_1 [Fintype ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {η τ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (hmono : IsMonotonePseudoGrad F) {θ_curr θ_next zBar zStar : ι → A → ℝ}
    (hzBar : IsProfileProbDist zBar) (hzBar_pos : ∀ i a, 0 < zBar i a)
    (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    (hstep : ∀ i : ι, θ_next i = (1 - η * τ) • θ_curr i - η • F zBar i) :
    (1 - η * τ) * profileKL zBar (fun i ↦ softmax (θ_curr i)) +
      η * τ * profileKL zBar zStar +
      profileKL (fun i ↦ softmax (θ_next i)) zBar -
      ∑ i : ι, vecInner (fun a ↦ Real.log (zBar i a) - Real.log (softmax (θ_next i) a))
        (zBar i - softmax (θ_next i)) +
      profileKL zStar (fun i ↦ softmax (θ_next i)) ≤
      (1 - η * τ) * profileKL zStar (fun i ↦ softmax (θ_curr i)) := by
  have hL1 := lemma_1_monotone_mirror_step hη hτ hmono hzBar hzStar hsm hstep
  have hpos_s : ∀ i a, 0 < zStar i a := fun i a ↦ by rw [hsm i]; exact softmax_pos _ a
  have hterm : ∀ i : ι,
      vecInner
        (fun a ↦ Real.log (softmax (θ_next i) a) - (1 - η * τ) * Real.log (softmax (θ_curr i) a) -
          η * τ * Real.log (zStar i a))
        (zBar i - zStar i) =
      (1 - η * τ) * discreteKLDiv (zBar i) (softmax (θ_curr i)) +
        η * τ * discreteKLDiv (zBar i) (zStar i) +
        discreteKLDiv (softmax (θ_next i)) (zBar i) -
        vecInner (fun a ↦ Real.log (zBar i a) - Real.log (softmax (θ_next i) a))
          (zBar i - softmax (θ_next i)) +
        discreteKLDiv (zStar i) (softmax (θ_next i)) -
        (1 - η * τ) * discreteKLDiv (zStar i) (softmax (θ_curr i)) := fun i ↦ by
    rw [discreteKLDiv_eq_sum_log_sub (softmax_pos (θ_curr i)),
      discreteKLDiv_eq_sum_log_sub (hpos_s i),
      discreteKLDiv_eq_sum_log_sub (hzBar_pos i),
      discreteKLDiv_eq_sum_log_sub (softmax_pos (θ_next i)),
      discreteKLDiv_eq_sum_log_sub (softmax_pos (θ_curr i))]
    simp only [vecInner_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hsum : ∑ i : ι, vecInner
      (fun a ↦ Real.log (softmax (θ_next i) a) - (1 - η * τ) * Real.log (softmax (θ_curr i) a) -
        η * τ * Real.log (zStar i a))
      (zBar i - zStar i) =
      (1 - η * τ) * profileKL zBar (fun i ↦ softmax (θ_curr i)) +
        η * τ * profileKL zBar zStar +
        profileKL (fun i ↦ softmax (θ_next i)) zBar -
        ∑ i : ι, vecInner (fun a ↦ Real.log (zBar i a) - Real.log (softmax (θ_next i) a))
          (zBar i - softmax (θ_next i)) +
        profileKL zStar (fun i ↦ softmax (θ_next i)) -
        (1 - η * τ) * profileKL zStar (fun i ↦ softmax (θ_curr i)) := by
    simp only [profileKL_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  linarith

/-- **Three-point KL identity Eq. (D.19)** (`Appendix.tex`, line 834):
`KL(z⋆ ‖ z̄) = KL(z⋆ ‖ z_next) - KL(z̄ ‖ z_next) - ⟨z⋆ - z̄, log z̄ - log z_next⟩`. -/
theorem monotone_common_2 [Fintype ι] {zStar zBar zNext : ι → A → ℝ}
    (hzBar_pos : ∀ i a, 0 < zBar i a) (hzNext_pos : ∀ i a, 0 < zNext i a) :
    profileKL zStar zBar = profileKL zStar zNext - profileKL zBar zNext -
      ∑ i : ι, vecInner (zStar i - zBar i)
        (fun a ↦ Real.log (zBar i a) - Real.log (zNext i a)) := by
  simp only [profileKL_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [discreteKLDiv_eq_sum_log_sub (hzBar_pos i), discreteKLDiv_eq_sum_log_sub (hzNext_pos i),
    discreteKLDiv_eq_sum_log_sub (hzNext_pos i), vecInner_apply, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply]; ring

/-- Inner-product error bound for Optimistic NPG (`Appendix.tex`, Eq. (D.25)
and line 914). -/
private lemma ogdaMonotone_inner_log_diff_le [Fintype ι] [Nonempty ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η : ℝ} (τ : ℝ) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (hsmooth : IsSmoothPseudoGrad L F) (θ₀ θBar₀ : ι → A → ℝ) (t : ℕ)
    {w : ι → A → ℝ} (hw : IsProfileProbDist w) :
    let z := ogdaMonotonePolicy F η τ θ₀ θBar₀
    let zBar := ogdaMonotonePolicyBar F η τ θ₀ θBar₀
    ∑ i : ι, vecInner (fun a ↦ Real.log (zBar (t + 1) i a) - Real.log (z (t + 1) i a))
        (zBar (t + 1) i - w i) ≤
      η * L * ((Fintype.card ι : ℝ) * profileKL (z t) (zBar t) +
        (Fintype.card ι : ℝ) * profileKL (zBar (t + 1)) (z t) +
        4 * profileKL w (zBar (t + 1))) := by
  intro z zBar
  have hz_dist : IsProfileProbDist (z t) := fun i ↦ isProbDist_softmax _
  have hzBar_t : IsProfileProbDist (zBar t) := fun i ↦ isProbDist_softmax _
  have hzBar_s : IsProfileProbDist (zBar (t + 1)) := fun i ↦ isProbDist_softmax _
  have hinner_eq : ∑ i : ι,
      vecInner (fun a ↦ Real.log (zBar (t + 1) i a) - Real.log (z (t + 1) i a))
        (zBar (t + 1) i - w i) =
      -η * profileInner (F (zBar t) - F (zBar (t + 1))) (zBar (t + 1) - w) := by
    rw [profileInner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set θN := ogdaMonotoneTheta F η τ θ₀ θBar₀ (t + 1) i
    set θBN := ogdaMonotoneThetaBar F η τ θ₀ θBar₀ (t + 1) i
    set c : ℝ := Real.log (∑ b : A, Real.exp (θN b)) - Real.log (∑ b : A, Real.exp (θBN b))
    have hlog : (fun a ↦ Real.log (zBar (t + 1) i a) - Real.log (z (t + 1) i a)) =
        (-η) • (F (zBar t) i - F (zBar (t + 1)) i) + fun _ ↦ c := by
      ext a
      have h1 : Real.log (zBar (t + 1) i a) = θBN a - Real.log (∑ b, Real.exp (θBN b)) :=
        log_softmax θBN a
      have h2 : Real.log (z (t + 1) i a) = θN a - Real.log (∑ b, Real.exp (θN b)) :=
        log_softmax θN a
      have hdiff : θBN a - θN a = -η * (F (zBar t) i a - F (zBar (t + 1)) i a) := by
        dsimp only [θBN, θN]
        rw [ogdaMonotoneThetaBar_succ, ogdaMonotoneTheta_succ]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [h1, h2]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      dsimp only [c]; linarith
    rw [hlog, vecInner_add_left, vecInner_smul_left,
      vecInner_const_sub_eq_zero c (hzBar_s i) (hw i), add_zero]
    rfl
  rw [hinner_eq]
  set d1 := Real.sqrt (profileL2NormSq (zBar t - z t))
  set d2 := Real.sqrt (profileL2NormSq (z t - zBar (t + 1)))
  set d3 := Real.sqrt (profileL2NormSq (zBar (t + 1) - w))
  have hcs : -η * profileInner (F (zBar t) - F (zBar (t + 1))) (zBar (t + 1) - w) ≤
      η * L * (d1 + d2) * d3 := by
    have h1 := (neg_le_abs _).trans (abs_profileInner_le_sqrt (F (zBar t) - F (zBar (t + 1)))
      (zBar (t + 1) - w))
    have h2 : Real.sqrt (profileL2NormSq (F (zBar t) - F (zBar (t + 1)))) ≤
        L * (d1 + d2) :=
      calc Real.sqrt (profileL2NormSq (F (zBar t) - F (zBar (t + 1))))
          ≤ Real.sqrt (L ^ 2 * profileL2NormSq (zBar t - zBar (t + 1))) :=
            Real.sqrt_le_sqrt (hsmooth _ _ hzBar_t hzBar_s)
        _ = L * Real.sqrt (profileL2NormSq (zBar t - zBar (t + 1))) := by
            rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
        _ ≤ L * (d1 + d2) :=
            mul_le_mul_of_nonneg_left (sqrt_profileL2NormSq_sub_triangle _ _ _) hL
    have hprod := h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
    nlinarith
  have hd1_sq : d1 ^ 2 ≤ 2 * profileKL (z t) (zBar t) := by
    rw [Real.sq_sqrt (profileL2NormSq_nonneg _), profileL2NormSq_sub_comm,
      profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact sum_l2Dist_sq_le_two_mul_profileKL hz_dist hzBar_t
      fun i a ha ↦ absurd ha (softmax_pos _ a).ne'
  have hd2_sq : d2 ^ 2 ≤ 2 * profileKL (zBar (t + 1)) (z t) := by
    rw [Real.sq_sqrt (profileL2NormSq_nonneg _), profileL2NormSq_sub_comm,
      profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact sum_l2Dist_sq_le_two_mul_profileKL hzBar_s hz_dist
      fun i a ha ↦ absurd ha (softmax_pos _ a).ne'
  have hd3_sq : d3 ^ 2 ≤ 2 * profileKL w (zBar (t + 1)) := by
    rw [Real.sq_sqrt (profileL2NormSq_nonneg _), profileL2NormSq_sub_comm,
      profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact sum_l2Dist_sq_le_two_mul_profileKL hw hzBar_s
      fun i a ha ↦ absurd ha (softmax_pos _ a).ne'
  have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hkl1_nn := profileKL_nonneg_softmax hz_dist (ogdaMonotoneThetaBar F η τ θ₀ θBar₀ t)
  have hkl2_nn := profileKL_nonneg_softmax hzBar_s (ogdaMonotoneTheta F η τ θ₀ θBar₀ t)
  have hkl3_nn := profileKL_nonneg_softmax hw (ogdaMonotoneThetaBar F η τ θ₀ θBar₀ (t + 1))
  have hyoung : (d1 + d2) * d3 ≤ (1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2 + 2 * d3 ^ 2) := by
    nlinarith [sq_nonneg (d1 - d3), sq_nonneg (d2 - d3)]
  have hηL : 0 ≤ η * L := mul_nonneg hη hL
  calc -η * profileInner (F (zBar t) - F (zBar (t + 1))) (zBar (t + 1) - w)
      ≤ η * L * ((d1 + d2) * d3) := by linarith
    _ ≤ η * L * ((1 / 2 : ℝ) * (d1 ^ 2 + d2 ^ 2 + 2 * d3 ^ 2)) :=
        mul_le_mul_of_nonneg_left hyoung hηL
    _ ≤ η * L * ((Fintype.card ι : ℝ) * profileKL (z t) (zBar t) +
          (Fintype.card ι : ℝ) * profileKL (zBar (t + 1)) (z t) +
          4 * profileKL w (zBar (t + 1))) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hηL

/-- Linear policy KL convergence of Optimistic NPG (`alg:ogda_monotone`):
`KL(z⋆ ‖ z_t) ≤ (1 - η τ)^t KL(z⋆ ‖ z_0)` and `KL(z⋆ ‖ z̄_{t+1}) ≤ 2 (1 - η τ)^t KL(z⋆ ‖ z_0)`. -/
theorem ogdaMonotone_kl_decay [Fintype ι] [Nonempty ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * ((Fintype.card ι : ℝ) + 4) * L + 2 * τ))
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar : ι → A → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    (θ₀ : ι → A → ℝ) (t : ℕ) :
    profileKL zStar (ogdaMonotonePolicy F η τ θ₀ θ₀ t) ≤
        (1 - η * τ) ^ t * profileKL zStar (ogdaMonotonePolicy F η τ θ₀ θ₀ 0) ∧
      profileKL zStar (ogdaMonotonePolicyBar F η τ θ₀ θ₀ (t + 1)) ≤
        2 * (1 - η * τ) ^ t * profileKL zStar (ogdaMonotonePolicy F η τ θ₀ θ₀ 0) := by
  set z := ogdaMonotonePolicy F η τ θ₀ θ₀
  set zBar := ogdaMonotonePolicyBar F η τ θ₀ θ₀
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_ge : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr Fintype.card_pos
  have hη_bound : 2 * N * η * L + 8 * η * L + 2 * η * τ < 1 := by
    have h1 := (lt_div_iff₀ (show 0 < 2 * (N + 4) * L + 2 * τ by nlinarith)).mp hstep_sz
    linarith
  have hηL_nn : 0 ≤ η * L := mul_nonneg hη.le hL
  have hητ_lt_half : η * τ < 1 / 2 := by nlinarith
  have h4ηL_lt_half : 4 * η * L < 1 / 2 := by nlinarith
  let V : ℕ → ℝ := fun k ↦
    profileKL zStar (z k) + (1 - 4 * η * L) * profileKL (z k) (zBar k)
  have hV_step : ∀ k : ℕ, V (k + 1) ≤ (1 - η * τ) * V k ∧
      (1 - 4 * η * L) * profileKL zStar (zBar (k + 1)) ≤ V k := fun k ↦ by
    have hc1 : (1 - η * τ) * profileKL (zBar (k + 1)) (z k) +
        η * τ * profileKL (zBar (k + 1)) zStar + profileKL (z (k + 1)) (zBar (k + 1)) -
        ∑ i : ι, vecInner (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
          (zBar (k + 1) i - z (k + 1) i) + profileKL zStar (z (k + 1)) ≤
        (1 - η * τ) * profileKL zStar (z k) :=
      monotone_common_1 hη.le hτ hmono (zBar := zBar (k + 1))
        (fun i ↦ isProbDist_softmax _) (fun i a ↦ softmax_pos _ a) hzStar hsm
        (ogdaMonotoneTheta_succ F η τ θ₀ θ₀ k)
    have herr1 : ∑ i : ι, vecInner
        (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
        (zBar (k + 1) i - z (k + 1) i) ≤
        η * L * (N * profileKL (z k) (zBar k) + N * profileKL (zBar (k + 1)) (z k) +
          4 * profileKL (z (k + 1)) (zBar (k + 1))) :=
      ogdaMonotone_inner_log_diff_le τ hL hη.le hsmooth θ₀ θ₀ k
        (w := z (k + 1)) (fun i ↦ isProbDist_softmax _)
    have hkl_bar_z : 0 ≤ profileKL (zBar (k + 1)) (z k) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _) (ogdaMonotoneTheta F η τ θ₀ θ₀ k)
    have hkl_bar_s : 0 ≤ profileKL (zBar (k + 1)) zStar :=
      profileKL_nonneg (fun i ↦ isProbDist_softmax _) hzStar
        fun i a ha ↦ absurd ha (by rw [hsm i]; exact (softmax_pos _ a).ne')
    have hkl_z_bar : 0 ≤ profileKL (z k) (zBar k) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _) (ogdaMonotoneThetaBar F η τ θ₀ θ₀ k)
    have hkl_zs_bar : 0 ≤ profileKL (z (k + 1)) (zBar (k + 1)) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _)
        (ogdaMonotoneThetaBar F η τ θ₀ θ₀ (k + 1))
    have hkl_s_zk : 0 ≤ profileKL zStar (z k) :=
      profileKL_nonneg_softmax hzStar (ogdaMonotoneTheta F η τ θ₀ θ₀ k)
    have hcall : profileKL zStar (z (k + 1)) ≤
        (1 - η * τ) * profileKL zStar (z k) -
          (1 - η * τ - N * η * L) * profileKL (zBar (k + 1)) (z k) -
          η * τ * profileKL (zBar (k + 1)) zStar -
          (1 - 4 * η * L) * profileKL (z (k + 1)) (zBar (k + 1)) +
          N * η * L * profileKL (z k) (zBar k) := by linarith
    have hc2 := monotone_common_2 (zStar := zStar) (zBar := zBar (k + 1)) (zNext := z (k + 1))
      (fun i a ↦ softmax_pos _ a) (fun i a ↦ softmax_pos _ a)
    have herr2 : ∑ i : ι, vecInner
        (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
        (zBar (k + 1) i - zStar i) ≤
        η * L * (N * profileKL (z k) (zBar k) + N * profileKL (zBar (k + 1)) (z k) +
          4 * profileKL zStar (zBar (k + 1))) :=
      ogdaMonotone_inner_log_diff_le τ hL hη.le hsmooth θ₀ θ₀ k hzStar
    have hflip : -∑ i : ι, vecInner (zStar i - zBar (k + 1) i)
          (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a)) =
        ∑ i : ι, vecInner (fun a ↦ Real.log (zBar (k + 1) i a) - Real.log (z (k + 1) i a))
          (zBar (k + 1) i - zStar i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [vecInner_comm, vecInner_apply, vecInner_apply, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp only [Pi.sub_apply]; ring
    have hkl_bar_zn : 0 ≤ profileKL (zBar (k + 1)) (z (k + 1)) :=
      profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _)
        (ogdaMonotoneTheta F η τ θ₀ θ₀ (k + 1))
    refine ⟨?_, ?_⟩
    · dsimp only [V]
      have : 0 ≤ (1 - η * τ - N * η * L) * profileKL (zBar (k + 1)) (z k) :=
        mul_nonneg (by nlinarith) hkl_bar_z
      have : 0 ≤ η * τ * profileKL (zBar (k + 1)) zStar :=
        mul_nonneg (mul_nonneg hη.le hτ.le) hkl_bar_s
      have : N * η * L ≤ (1 - η * τ) * (1 - 4 * η * L) := by nlinarith
      nlinarith
    · dsimp only [V]
      have : 0 ≤ (1 - η * τ - 2 * N * η * L) * profileKL (zBar (k + 1)) (z k) :=
        mul_nonneg (by nlinarith) hkl_bar_z
      have : 0 ≤ η * τ * profileKL (zBar (k + 1)) zStar :=
        mul_nonneg (mul_nonneg hη.le hτ.le) hkl_bar_s
      have : 0 ≤ (1 - 4 * η * L) * profileKL (z (k + 1)) (zBar (k + 1)) :=
        mul_nonneg (by linarith) hkl_zs_bar
      have : 2 * N * η * L ≤ 1 - 4 * η * L := by nlinarith
      nlinarith [mul_nonneg hη.le hτ.le]
  have hV_ind : ∀ k : ℕ, V k ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) := fun k ↦ by
    induction k with
    | zero => simp [V, show zBar 0 = z 0 from rfl]
    | succ k ih =>
      calc V (k + 1) ≤ (1 - η * τ) * V k := (hV_step k).1
        _ ≤ (1 - η * τ) * ((1 - η * τ) ^ k * profileKL zStar (z 0)) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
        _ = (1 - η * τ) ^ (k + 1) * profileKL zStar (z 0) := by rw [pow_succ]; ring
  have hkl_zt_bar : 0 ≤ profileKL (z t) (zBar t) :=
    profileKL_nonneg_softmax (fun i ↦ isProbDist_softmax _) (ogdaMonotoneThetaBar F η τ θ₀ θ₀ t)
  have hkl_bar_nn : 0 ≤ profileKL zStar (zBar (t + 1)) :=
    profileKL_nonneg_softmax hzStar (ogdaMonotoneThetaBar F η τ θ₀ θ₀ (t + 1))
  refine ⟨?_, ?_⟩
  · have := hV_ind t; dsimp only [V] at this
    nlinarith [mul_nonneg (show 0 ≤ 1 - 4 * η * L by linarith) hkl_zt_bar]
  · have := (hV_step t).2.trans (hV_ind t)
    nlinarith

/-- **Theorem 5.3** (`General_Monotone.tex`): for Optimistic NPG (Algorithm 3) with stepsize
`0 < η < 1 / (2 (N + 4) L + 2 τ)` and initial point `θ̄₀ = θ₀`, both the policy KL divergence and
the squared parameter distance to `θ⋆_i = -(1 / τ) F(z⋆)_i` converge linearly:
1. `max { KL(z⋆ ‖ z_t), KL(z⋆ ‖ z̄_{t+1}) } ≤ (1 - η τ)^t · 2 KL(z⋆ ‖ z_0)`,
2. `‖θ_{t+1} - θ⋆‖² ≤ (1 - η τ / 2)^t · V_0`,
with `V_0 = ‖θ_0 - θ⋆‖² + 2 N C / (η τ)` (repairing the source typo `θ^t` in `V_0`) and
`C = 4 η² L² (1 + (1 - η τ)² / (η τ)) KL(z⋆ ‖ z_0)`. -/
theorem thm_eg_og_conv_mono [Fintype ι] [Nonempty ι] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L η τ : ℝ} (hL : 0 ≤ L) (hτ : 0 < τ) (hη : 0 < η)
    (hstep_sz : η < 1 / (2 * ((Fintype.card ι : ℝ) + 4) * L + 2 * τ))
    (hmono : IsMonotonePseudoGrad F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar : ι → A → ℝ} (hzStar : IsProfileProbDist zStar)
    (hsm : ∀ i : ι, zStar i = softmax (fun a ↦ -F zStar i a / τ))
    (θ₀ : ι → A → ℝ) (t : ℕ) :
    let z := ogdaMonotonePolicy F η τ θ₀ θ₀
    let zBar := ogdaMonotonePolicyBar F η τ θ₀ θ₀
    let θ := ogdaMonotoneTheta F η τ θ₀ θ₀
    let θStar : ι → A → ℝ := fun i a ↦ -F zStar i a / τ
    let C : ℝ := 4 * η ^ 2 * L ^ 2 * (1 + (1 - η * τ) ^ 2 / (η * τ)) * profileKL zStar (z 0)
    let V₀ : ℝ := profileL2NormSq (θ 0 - θStar) + 2 * (Fintype.card ι : ℝ) * C / (η * τ)
    max (profileKL zStar (z t)) (profileKL zStar (zBar (t + 1))) ≤
        (1 - η * τ) ^ t * (2 * profileKL zStar (z 0)) ∧
      profileL2NormSq (θ (t + 1) - θStar) ≤ (1 - η * τ / 2) ^ t * V₀ := by
  intro z zBar θ θStar C V₀
  have hkl_all : ∀ k, profileKL zStar (z k) ≤ (1 - η * τ) ^ k * profileKL zStar (z 0) ∧
      profileKL zStar (zBar (k + 1)) ≤ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) :=
    fun k ↦ ogdaMonotone_kl_decay hL hτ hη hstep_sz hmono hsmooth hzStar hsm θ₀ k
  have hητ_pos : 0 < η * τ := mul_pos hη hτ
  have hητ_lt_half : η * τ < 1 / 2 := by
    have hN_ge : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
    have h1 := (lt_div_iff₀ (show 0 < 2 * ((Fintype.card ι : ℝ) + 4) * L + 2 * τ by nlinarith)).mp
      hstep_sz
    nlinarith [mul_nonneg hη.le hL]
  have hkl0_nn : 0 ≤ profileKL zStar (z 0) :=
    profileKL_nonneg_softmax hzStar (ogdaMonotoneTheta F η τ θ₀ θ₀ 0)
  constructor
  · have h0 := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1 - η * τ) t) hkl0_nn
    exact max_le (by linarith [(hkl_all t).1]) (by linarith [(hkl_all t).2])
  · have hfac_nn : 0 ≤ 1 + (1 - η * τ) ^ 2 / (η * τ) := by positivity
    have hC_nn : 0 ≤ C := by dsimp only [C]; exact mul_nonneg (by positivity) hkl0_nn
    have hplayer : ∀ i : ι, l2NormSq (θ (t + 1) i - θStar i) ≤
        (1 - η * τ / 2) ^ t * (l2NormSq (θ 0 i - θStar i) + 2 * C / (η * τ)) := fun i ↦ by
      have hrec : ∀ k : ℕ, l2NormSq (θ (k + 1) i - θStar i) ≤
          (1 - η * τ / 2) * l2NormSq (θ k i - θStar i) + C * (1 - η * τ) ^ k := fun k ↦ by
        have hdiff : θ (k + 1) i - θStar i =
            (1 - η * τ) • (θ k i - θStar i) + η • (F zStar i - F (zBar (k + 1)) i) := by
          ext a
          simp only [θ, ogdaMonotoneTheta_succ, θStar, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          field_simp [hτ.ne']; ring
        rw [hdiff]
        have hstep := lyapunov_param_step_half hητ_pos (θ k i - θStar i)
          (η • (F zStar i - F (zBar (k + 1)) i))
        have herr : l2NormSq (η • (F zStar i - F (zBar (k + 1)) i)) ≤
            4 * η ^ 2 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by
          rw [l2NormSq_smul]
          have hsingle : l2NormSq (F zStar i - F (zBar (k + 1)) i) ≤
              profileL2NormSq (F zStar - F (zBar (k + 1))) :=
            Finset.single_le_sum (f := fun j ↦ l2NormSq (F zStar j - F (zBar (k + 1)) j))
              (fun j _ ↦ l2NormSq_nonneg _) (Finset.mem_univ i)
          have hpin : profileL2NormSq (zStar - zBar (k + 1)) ≤
              2 * profileKL zStar (zBar (k + 1)) := by
            rw [profileL2NormSq_sub_eq_sum_l2Dist_sq]
            exact sum_l2Dist_sq_le_two_mul_profileKL hzStar (fun j ↦ isProbDist_softmax _)
              fun j a ha ↦ absurd ha (softmax_pos _ a).ne'
          have hdist_k : profileL2NormSq (zStar - zBar (k + 1)) ≤
              4 * (1 - η * τ) ^ k * profileKL zStar (z 0) := by linarith [hpin, (hkl_all k).2]
          have hbound : l2NormSq (F zStar i - F (zBar (k + 1)) i) ≤
              4 * L ^ 2 * (1 - η * τ) ^ k * profileKL zStar (z 0) :=
            ((hsingle.trans (hsmooth _ _ hzStar (fun j ↦ isProbDist_softmax _))).trans
              (mul_le_mul_of_nonneg_left hdist_k (sq_nonneg L))).trans_eq (by ring)
          exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg η)).trans_eq (by ring)
        have hquad : 1 - η * τ + (η * τ) ^ 2 ≤ 1 - η * τ / 2 := by nlinarith
        exact (hstep.trans (add_le_add (mul_le_mul_of_nonneg_right hquad (l2NormSq_nonneg _))
          (mul_le_mul_of_nonneg_left herr hfac_nn))).trans_eq (by dsimp only [C]; ring)
      have hdec := (lyapunov_seq_decay (a := fun k ↦ l2NormSq (θ k i - θStar i))
        (α := η * τ / 2) (C := C) (half_pos hητ_pos) (by linarith) hC_nn
        (fun k ↦ l2NormSq_nonneg _) (by simpa [two_mul, add_halves] using hrec) t).2
      simpa [div_div_eq_mul_div, mul_comm C 2] using hdec
    refine (Finset.sum_le_sum fun i _ ↦ hplayer i).trans_eq ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp only [V₀, profileL2NormSq, Pi.sub_apply]; ring

end OptimisticNPG

/-! ### 5. Unilateral gap bound from Assumption 5.1 (`IsPseudoGradientOn`, `IsSmoothPseudoGrad`) -/

section UnilateralGap

private lemma l2NormSq_sub_le_two_of_isProbDist {A : Type*} [Fintype A] {p q : A → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : l2NormSq (p - q) ≤ 2 := by
  have hle : ∀ {r : A → ℝ}, IsProbDist r → ∀ a, r a ≤ 1 := fun hr a ↦
    (Finset.single_le_sum (fun b _ ↦ hr.nonneg b) (Finset.mem_univ a)).trans_eq hr.sum_eq_one
  calc l2NormSq (p - q) = ∑ a : A, (p a - q a) ^ 2 := by simp [l2NormSq_apply]
    _ ≤ ∑ a : A, (p a + q a) := Finset.sum_le_sum fun a _ ↦ by
        nlinarith [hp.nonneg a, hle hp a, hq.nonneg a, hle hq a,
          mul_nonneg (hp.nonneg a) (hq.nonneg a)]
    _ = 2 := by rw [Finset.sum_add_distrib, hp.sum_eq_one, hq.sum_eq_one]; norm_num

private lemma isProfileProbDist_update {ι A : Type*} [Fintype A] [DecidableEq ι]
    {w : ι → A → ℝ} (hw : IsProfileProbDist w) (i : ι) {p : A → ℝ} (hp : IsProbDist p) :
    IsProfileProbDist (Function.update w i p) := fun j ↦ by
  by_cases hji : j = i
  · subst hji; simpa using hp
  · simpa [Function.update_of_ne hji] using hw j

private lemma sqrt_l2NormSq_pseudoGrad_le {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    {F : (ι → A → ℝ) → (ι → A → ℝ)} {L : ℝ} (hL : 0 ≤ L) (hsmooth : IsSmoothPseudoGrad L F)
    {w : ι → A → ℝ} (hw : IsProfileProbDist w) (i : ι) :
    Real.sqrt (l2NormSq (F w i)) ≤
      Real.sqrt (profileL2NormSq (F (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹))) +
        L * Real.sqrt (2 * (Fintype.card ι : ℝ)) := by
  let zU : ι → A → ℝ := fun _ _ ↦ (Fintype.card A : ℝ)⁻¹
  have hzU : IsProfileProbDist zU := fun _ ↦ GameTheory.isProbDist_uniform
  have hi : Real.sqrt (l2NormSq (F w i)) ≤ Real.sqrt (profileL2NormSq (F w)) := Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ ↦ l2NormSq_nonneg (F w j)) (Finset.mem_univ i))
  have htri : Real.sqrt (profileL2NormSq (F w)) ≤
      Real.sqrt (profileL2NormSq (F w - F zU)) + Real.sqrt (profileL2NormSq (F zU)) := by
    rw [← norm_toProfileEuclid, ← norm_toProfileEuclid, ← norm_toProfileEuclid]
    simpa [toProfileEuclid_sub] using norm_le_norm_sub_add (toProfileEuclid (F w)) _
  have hsm : Real.sqrt (profileL2NormSq (F w - F zU)) ≤ L * Real.sqrt (profileL2NormSq (w - zU)) :=
    (Real.sqrt_le_sqrt (hsmooth w zU hw hzU)).trans_eq <| by rw [Real.sqrt_mul (sq_nonneg L),
      Real.sqrt_sq hL]
  have hwd : Real.sqrt (profileL2NormSq (w - zU)) ≤ Real.sqrt (2 * (Fintype.card ι : ℝ)) :=
    Real.sqrt_le_sqrt <| (Finset.sum_le_sum fun j _ ↦ l2NormSq_sub_le_two_of_isProbDist (hw j)
      (hzU j)).trans_eq <| by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  linarith [hi, htri, hsm, mul_le_mul_of_nonneg_left hwd hL]

private lemma hasDerivAt_cost_update_segment {ι A : Type*} [Fintype A] [DecidableEq ι]
    {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)}
    (hgrad : IsPseudoGradientOn f F) {w : ι → A → ℝ} (hw : IsProfileProbDist w)
    (i : ι) {p₀ p₁ : A → ℝ} (hp₀ : IsProbDist p₀) (hp₁ : IsProbDist p₁)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ f i (Function.update w i ((1 - s) • p₀ + s • p₁)))
      (vecInner (F (Function.update w i ((1 - t) • p₀ + t • p₁)) i) (p₁ - p₀)) t := by
  let u : ℝ → A → ℝ := fun s ↦ (1 - s) • p₀ + s • p₁
  have hu_t : IsProbDist (u t) :=
    GameTheory.convex_isProbDist hp₀ hp₁ (by linarith [ht.1, ht.2]) ht.1 (by ring)
  have hp : u t = p₀ + id t • (p₁ - p₀) := by
    ext a; simp only [u, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, id_eq, smul_eq_mul]; ring
  have hf : HasFDerivAt (fun x ↦ f i (Function.update w i x))
      (monoVecInnerCLM (F (Function.update w i (u t)) i)) (p₀ + id t • (p₁ - p₀)) := by
    rw [← hp]; simpa [Function.update_self, Function.update_idem] using
      hgrad _ (isProfileProbDist_update hw i hu_t) i
  have hcomp := hf.comp_hasDerivAt t (((hasDerivAt_id t).smul_const (p₁ - p₀)).const_add p₀)
  simp only [Function.comp_def, monoVecInnerCLM_apply, one_smul] at hcomp
  have hfun : (fun s : ℝ ↦ f i (Function.update w i ((1 - s) • p₀ + s • p₁))) =
      (fun s : ℝ ↦ f i (Function.update w i (p₀ + id s • (p₁ - p₀)))) := funext fun s ↦
    congrArg (fun x ↦ f i (Function.update w i x))
      (by ext a; simp [Pi.add_apply, Pi.smul_apply]; ring)
  rwa [hfun]

private lemma exists_cost_diff_update_sub {ι A : Type*} [Fintype A] [DecidableEq ι]
    {f₁ f₂ : ι → (ι → A → ℝ) → ℝ} {F₁ F₂ : (ι → A → ℝ) → (ι → A → ℝ)}
    (hg₁ : IsPseudoGradientOn f₁ F₁) (hg₂ : IsPseudoGradientOn f₂ F₂)
    {w₁ w₂ : ι → A → ℝ} (hw₁ : IsProfileProbDist w₁) (hw₂ : IsProfileProbDist w₂)
    (i : ι) {p₀ p₁ : A → ℝ} (hp₀ : IsProbDist p₀) (hp₁ : IsProbDist p₁) :
    ∃ u : A → ℝ, IsProbDist u ∧
      (f₁ i (Function.update w₁ i p₁) - f₁ i (Function.update w₁ i p₀)) -
        (f₂ i (Function.update w₂ i p₁) - f₂ i (Function.update w₂ i p₀)) =
        vecInner (F₁ (Function.update w₁ i u) i - F₂ (Function.update w₂ i u) i) (p₁ - p₀) := by
  let u : ℝ → A → ℝ := fun s ↦ (1 - s) • p₀ + s • p₁
  let φ : ℝ → ℝ := fun s ↦ f₁ i (Function.update w₁ i (u s)) - f₂ i (Function.update w₂ i (u s))
  let φ' : ℝ → ℝ := fun s ↦
    vecInner (F₁ (Function.update w₁ i (u s)) i - F₂ (Function.update w₂ i (u s)) i) (p₁ - p₀)
  have hφ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    convert (hasDerivAt_cost_update_segment hg₁ hw₁ i hp₀ hp₁ ht).sub
      (hasDerivAt_cost_update_segment hg₂ hw₂ i hp₀ hp₁ ht) using 1
    simp only [φ', u, vecInner_sub_left]
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hφ t (Set.Ioo_subset_Icc_self ht))
  refine ⟨u c, GameTheory.convex_isProbDist hp₀ hp₁ (by linarith [hc.1, hc.2]) hc.1.le (by ring),
    ?_⟩
  have h10 : φ 1 - φ 0 = φ' c := by have h := hceq.symm; rwa [sub_zero, div_one] at h
  refine (show _ = φ 1 - φ 0 by
    simp only [φ, show u 1 = p₁ by ext a; simp [u], show u 0 = p₀ by ext a; simp [u]]; ring).trans
    h10

/-- Uniform positive bound on the pseudo-gradient norm across `Δ^N` from `F(z_unif)` and `L`. -/
@[expose] noncomputable def monotoneGradBound {ι A : Type*} [Fintype ι] [Fintype A]
    (F : (ι → A → ℝ) → (ι → A → ℝ)) (L : ℝ) : ℝ :=
  1 + Real.sqrt (profileL2NormSq (F (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹))) +
    L * (Real.sqrt (2 * (Fintype.card ι : ℝ)) + Real.sqrt 2)

/-- Positivity of `monotoneGradBound F L` whenever `0 ≤ L`. -/
theorem monotoneGradBound_pos {ι A : Type*} [Fintype ι] [Fintype A]
    (F : (ι → A → ℝ) → (ι → A → ℝ)) {L : ℝ} (hL : 0 ≤ L) : 0 < monotoneGradBound F L := by
  unfold monotoneGradBound
  linarith [Real.sqrt_nonneg (profileL2NormSq (F (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹))),
    mul_nonneg hL (add_nonneg (Real.sqrt_nonneg (2 * (Fintype.card ι : ℝ))) (Real.sqrt_nonneg 2))]

/-- Monotonicity of `monotoneGradBound` in `profileL2NormSq (F z_unif)`. -/
theorem monotoneGradBound_le_of_uniform {ι A : Type*} [Fintype ι] [Fintype A]
    {F₁ F₂ : (ι → A → ℝ) → (ι → A → ℝ)} {L : ℝ}
    (h : profileL2NormSq (F₁ (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹)) ≤
      profileL2NormSq (F₂ (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹))) :
    monotoneGradBound F₁ L ≤ monotoneGradBound F₂ L := by
  unfold monotoneGradBound; linarith [Real.sqrt_le_sqrt h]

/-- **Direct unilateral deviation bound around a regularized NE from Assumption 5.1**:
bounded by `monotoneGradBound F L * √(2 KL(z⋆ ‖ z)) + τ log |A|` using only `IsPseudoGradientOn`
and `IsSmoothPseudoGrad` (no `IsLipschitzCosts` or entropy Lipschitzness). -/
theorem unilateral_gap_le_of_regNE_of_smooth {ι A : Type*} [Fintype ι] [Fintype A] [Nonempty A]
    [DecidableEq ι] {f : ι → (ι → A → ℝ) → ℝ} {F : (ι → A → ℝ) → (ι → A → ℝ)} {L τ : ℝ}
    (hL : 0 ≤ L) (hτ : 0 ≤ τ) (hgrad : IsPseudoGradientOn f F) (hsmooth : IsSmoothPseudoGrad L F)
    {zStar z : ι → A → ℝ} (hne : IsMonotoneGameNE (entrRegCost f τ) zStar)
    (hz : IsProfileProbDist z) (hsupp : ∀ i a, z i a = 0 → zStar i a = 0)
    (i : ι) {g : A → ℝ} (hg : IsProbDist g) :
    f i z - f i (Function.update z i g) ≤
      monotoneGradBound F L * Real.sqrt (2 * profileKL zStar z) +
        τ * Real.log (Fintype.card A) := by
  have hzStar : IsProfileProbDist zStar := (isMonotoneGameNE_iff.mp hne).1
  have hdist : Real.sqrt (profileL2NormSq (z - zStar)) ≤ Real.sqrt (2 * profileKL zStar z) := by
    rw [profileL2NormSq_sub_comm, profileL2NormSq_sub_eq_sum_l2Dist_sq]
    exact Real.sqrt_le_sqrt (sum_l2Dist_sq_le_two_mul_profileKL hzStar hz hsupp)
  obtain ⟨u₁, hu₁, hdiff1⟩ := exists_cost_diff_update_sub hgrad hgrad hz hzStar i hg (hz i)
  simp only [Function.update_eq_self] at hdiff1
  have hF_bd : Real.sqrt (l2NormSq (F (Function.update z i u₁) i -
      F (Function.update zStar i u₁) i)) ≤ L * Real.sqrt (profileL2NormSq (z - zStar)) := by
    have hupd : profileL2NormSq (Function.update z i u₁ - Function.update zStar i u₁) ≤
        profileL2NormSq (z - zStar) := Finset.sum_le_sum fun j _ ↦ by
      by_cases hji : j = i
      · subst hji; simp [l2NormSq_nonneg]
      · simp [Function.update_of_ne hji]
    refine (Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun j ↦ l2NormSq
      ((F (Function.update z i u₁) - F (Function.update zStar i u₁)) j))
      (fun j _ ↦ l2NormSq_nonneg _) (Finset.mem_univ i)).trans (hsmooth _ _
      (isProfileProbDist_update hz i hu₁) (isProfileProbDist_update hzStar i hu₁)))).trans ?_
    rw [Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hupd) hL
  have hterm1 : (f i z - f i (Function.update z i g)) -
      (f i (Function.update zStar i (z i)) - f i (Function.update zStar i g)) ≤
      L * Real.sqrt 2 * Real.sqrt (2 * profileKL zStar z) := by
    have hbd := ((le_abs_self _).trans (abs_vecInner_le_sqrt_l2NormSq _ _)).trans
      (mul_le_mul hF_bd (Real.sqrt_le_sqrt (l2NormSq_sub_le_two_of_isProbDist (hz i) hg))
        (Real.sqrt_nonneg _) (by positivity))
    rw [← hdiff1, mul_assoc, mul_comm (Real.sqrt (profileL2NormSq _)), ← mul_assoc] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hzero : IsPseudoGradientOn (ι := ι) (A := A) (fun _ _ ↦ (0 : ℝ)) 0 := fun w _ j ↦ by
    have hzclm : monoVecInnerCLM (0 : A → ℝ) = 0 := by ext v; simp [monoVecInnerCLM, vecInner_apply]
    change HasFDerivAt (fun _ ↦ (0 : ℝ)) (monoVecInnerCLM (0 : A → ℝ)) (w j)
    rw [hzclm]; exact hasFDerivAt_const (0 : ℝ) (w j)
  obtain ⟨u₂, hu₂, hdiff2⟩ := exists_cost_diff_update_sub hgrad hzero hzStar hzStar i (hzStar i)
    (hz i)
  simp only [Function.update_eq_self, Pi.zero_apply, sub_zero] at hdiff2
  have hterm2 : f i (Function.update zStar i (z i)) - f i zStar ≤
      (Real.sqrt (profileL2NormSq (F (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹))) +
        L * Real.sqrt (2 * (Fintype.card ι : ℝ))) * Real.sqrt (2 * profileKL zStar z) :=
    hdiff2 ▸ ((le_abs_self _).trans (abs_vecInner_le_sqrt_l2NormSq _ _)).trans (mul_le_mul
      (sqrt_l2NormSq_pseudoGrad_le hL hsmooth (isProfileProbDist_update hzStar i hu₂) i)
      ((Real.sqrt_le_sqrt <| Finset.single_le_sum (fun j _ ↦ l2NormSq_nonneg (z j - zStar j))
        (Finset.mem_univ i)).trans hdist) (Real.sqrt_nonneg _) (by positivity))
  have hterm3 : f i zStar - f i (Function.update zStar i g) ≤ τ * Real.log (Fintype.card A) := by
    have hopt := (isMonotoneGameNE_iff.mp hne).2 i g hg
    simp only [entrRegCost_apply, Function.update_self] at hopt
    nlinarith [shannonEntropy_le_log_card (hzStar i), shannonEntropy_nonneg hg]
  have hmono_b : (Real.sqrt (profileL2NormSq (F (fun _ _ ↦ (Fintype.card A : ℝ)⁻¹))) +
      L * (Real.sqrt (2 * (Fintype.card ι : ℝ)) + Real.sqrt 2)) *
        Real.sqrt (2 * profileKL zStar z) ≤
      monotoneGradBound F L * Real.sqrt (2 * profileKL zStar z) :=
    mul_le_mul_of_nonneg_right (by unfold monotoneGradBound; linarith) (Real.sqrt_nonneg _)
  linarith

end UnilateralGap
end Papers.arxiv_2210_12812
