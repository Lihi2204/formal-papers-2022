module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HilbertInclusion
public import PaperLib.Dynamics.HybridSystem.BasicCondition
public import Papers.arxiv_2207_12707.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Zorn

/-!
# Local and Global Existence of Solutions to `(DI)`

This module formalizes Section 3.1 of Sonntag and Peitz (`arXiv:2207.12707v1`) together with
the shared parameterized first-order differential inclusion infrastructure used to prove both
Section 3.1 existence for `(DI)` and Section 3.2 Carathéodory existence for `(CP)`.

## Main definitions and results

* `Papers.arxiv_2207_12707.exists_argMinInner_dist_lt_of_continuous`: parametric stability of
  linear minimization over moving simplices.
* `Papers.arxiv_2207_12707.nonempty_imogSecondComp`, `convex_imogSecondComp`,
  `isCompact_imogSecondComp`, `isClosed_imogSecondComp`, `nonempty_imogSetValuedMap`,
  `convex_imogSetValuedMap`, `isCompact_imogSetValuedMap`, `isClosed_imogSetValuedMap`: convexity
  and compactness of the set-valued map `F(u, v)` in arbitrary real Hilbert spaces.
* `Papers.arxiv_2207_12707.isUpperSemicontinuousSetValuedAt_imogSetValuedMap`,
  `isUpperSemicontinuousSetValuedAt_imogSetValuedMap_of_hasBoundedSetLipschitzGrad`,
  `metricProj_imogSetValuedMap_zero`,
  `isLocallyCompact_metricProj_imogSetValuedMap_of_finiteDimensional`,
  `isLocallyCompactMinNormSelectionOn_imogSetValuedMap`,
  `finiteDimensional_of_isLocallyCompact_metricProj_imogSetValuedMap`: upper semicontinuity,
  minimal-norm projection formula, and finite-dimensionality equivalence for local compactness.
* `Papers.arxiv_2207_12707.exists_local_sol_hilbert_inclusion`,
  `exists_local_isDISolutionOn_of_continuous_gradient`, `exists_local_isDISolutionOn`,
  `exists_global_isDISolution`: Aubin–Cellina local existence bridge and local/global existence of
  Carathéodory solutions to `(DI)` on `[0, +∞)`.
* `Papers.arxiv_2207_12707.genSecondComp`, `isGenDISolutionOn`,
  `exists_global_isGenDISolution_of_apriori`: parameterized inclusion bridge for `Existence`
  and `GlobalExistenceCP` (via public lemmas `isCompact_genSetValuedMap`, etc.).

## Source correspondence

* Section 3.1 in
  `paper_arXiv.tex` (`arXiv:2207.12707v1`).
-/

public section

namespace Papers.arxiv_2207_12707

open MeasureTheory Filter Set
open scoped Pointwise InnerProductSpace Topology NNReal ENNReal

/-! ### Parametric linear minimization stability (Lemma 3.2) -/

section LinearOptPerturbation

private lemma tendsto_sum_finset {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} (s : Finset ι) {f : ι → α → β} {g : ι → β}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Parametric stability of linear minimization over moving simplices: if `c i : H → H` is
continuous for every `i : ι` (`[Finite ι]`), then for every `ε > 0` and `(u₀, v₀)`
there exists `δ > 0` such that every minimizer `z ∈ argMinInner (convexHull ℝ (range (c · u))) v`
for `‖u - u₀‖ < δ` and `‖v - v₀‖ < δ` lies within distance `ε` of some minimizer
`z₀ ∈ argMinInner (convexHull ℝ (range (c · u₀))) v₀`. -/
theorem exists_argMinInner_dist_lt_of_continuous {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite ι] {c : ι → H → H}
    (hc : ∀ i, Continuous (c i)) (u₀ v₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ u v : H, ‖u - u₀‖ < δ → ‖v - v₀‖ < δ →
      ∀ z ∈ argMinInner (convexHull ℝ (Set.range fun i ↦ c i u)) v,
        ∃ z₀ ∈ argMinInner (convexHull ℝ (Set.range fun i ↦ c i u₀)) v₀, ‖z - z₀‖ < ε := by
  cases nonempty_fintype ι
  let C : H → Set H := fun u ↦ convexHull ℝ (Set.range fun i ↦ c i u)
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ u v : H, ‖u - u₀‖ < 1 / (n + 1 : ℝ) ∧ ‖v - v₀‖ < 1 / (n + 1 : ℝ) ∧
      ∃ z ∈ argMinInner (C u) v, ∀ z₀ ∈ argMinInner (C u₀) v₀, ε ≤ ‖z - z₀‖ :=
    fun n ↦ hnot (1 / (n + 1 : ℝ)) (by positivity)
  choose u_seq v_seq hu_lt hv_lt z_seq hz_mem hz_far using hex
  have h0_nat : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_lim : Tendsto u_seq atTop (𝓝 u₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hu_lt n).le) h0_nat
  have hv_lim : Tendsto v_seq atTop (𝓝 v₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hv_lt n).le) h0_nat
  have hθ_ex : ∀ n : ℕ, ∃ θ ∈ unitSimplex ι, z_seq n = ∑ i, θ i • c i (u_seq n) := fun n ↦ by
    obtain ⟨θ, h0, h1, hsum⟩ :=
      Multiobjective.mem_convexHull_range_iff_simplex.mp (mem_argMinInner_iff.mp (hz_mem n)).1
    exact ⟨θ, mem_unitSimplex_iff.mpr ⟨h0, h1⟩, hsum⟩
  choose θ_seq hθ_mem hz_eq using hθ_ex
  obtain ⟨θ_star, hθ_star, φ, hφ_mono, hθ_conv⟩ :=
    (isCompact_unitSimplex ι).isSeqCompact hθ_mem
  have hu_sub : Tendsto (fun k ↦ u_seq (φ k)) atTop (𝓝 u₀) :=
    hu_lim.comp hφ_mono.tendsto_atTop
  have hv_sub : Tendsto (fun k ↦ v_seq (φ k)) atTop (𝓝 v₀) :=
    hv_lim.comp hφ_mono.tendsto_atTop
  set z₀ : H := ∑ i, θ_star i • c i u₀
  have hz₀_C : z₀ ∈ C u₀ := by
    rcases mem_unitSimplex_iff.mp hθ_star with ⟨h0, h1⟩
    exact Multiobjective.mem_convexHull_range_iff_simplex.mpr ⟨θ_star, h0, h1, rfl⟩
  have hz_sub : Tendsto (fun k ↦ z_seq (φ k)) atTop (𝓝 z₀) := by
    have hsum_lim : Tendsto (fun k ↦ ∑ i, θ_seq (φ k) i • c i (u_seq (φ k))) atTop (𝓝 z₀) :=
      tendsto_sum_finset Finset.univ fun i _ ↦
        ((tendsto_pi_nhds.mp hθ_conv i).smul (((hc i).tendsto u₀).comp hu_sub))
    exact hsum_lim.congr fun k ↦ (hz_eq (φ k)).symm
  have hz₀_min : z₀ ∈ argMinInner (C u₀) v₀ := by
    rw [mem_argMinInner_iff]
    refine ⟨hz₀_C, fun w₀ hw₀ ↦ ?_⟩
    obtain ⟨η, hη0, hη1, rfl⟩ := Multiobjective.mem_convexHull_range_iff_simplex.mp hw₀
    let w_sub : ℕ → H := fun k ↦ ∑ i, η i • c i (u_seq (φ k))
    have hw_lim : Tendsto w_sub atTop (𝓝 (∑ i, η i • c i u₀)) :=
      tendsto_sum_finset Finset.univ fun i _ ↦
        (tendsto_const_nhds (x := η i)).smul (((hc i).tendsto u₀).comp hu_sub)
    have hle_k : ∀ k : ℕ, ⟪z_seq (φ k), v_seq (φ k)⟫_ℝ ≤ ⟪w_sub k, v_seq (φ k)⟫_ℝ := fun k ↦ by
      have hw_mem : w_sub k ∈ C (u_seq (φ k)) :=
        Multiobjective.mem_convexHull_range_iff_simplex.mpr ⟨η, hη0, hη1, rfl⟩
      exact (mem_argMinInner_iff.mp (hz_mem (φ k))).2 (w_sub k) hw_mem
    exact le_of_tendsto_of_tendsto (hz_sub.inner hv_sub) (hw_lim.inner hv_sub)
      (Filter.Eventually.of_forall hle_k)
  have hnorm_zero : Tendsto (fun k ↦ ‖z_seq (φ k) - z₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hz_sub
  have hε_le_zero : ε ≤ 0 := ge_of_tendsto hnorm_zero
    (Filter.Eventually.of_forall fun k ↦ hz_far (φ k) z₀ hz₀_min)
  linarith

end LinearOptPerturbation

/-! ### Parameterized first-order differential inclusion infrastructure -/

section ParameterizedInclusionInfra

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma prodL2_norm_le_add_norm (q : WithLp 2 (H × H)) :
    ‖q‖ ≤ ‖q.ofLp.1‖ + ‖q.ofLp.2‖ := by
  have hsq : ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hle : ‖q‖ ^ 2 ≤ (‖q.ofLp.1‖ + ‖q.ofLp.2‖) ^ 2 := by
    nlinarith [norm_nonneg q.ofLp.1, norm_nonneg q.ofLp.2]
  exact (abs_le_of_sq_le_sq' hle (by positivity)).2

omit [CompleteSpace H] in
private lemma prodL2_add_norm_le_sqrt_two_mul_norm (q : WithLp 2 (H × H)) :
    ‖q.ofLp.1‖ + ‖q.ofLp.2‖ ≤ Real.sqrt 2 * ‖q‖ := by
  have hsq : ‖q‖ ^ 2 = ‖q.ofLp.1‖ ^ 2 + ‖q.ofLp.2‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h2 : (Real.sqrt 2 * ‖q‖) ^ 2 = 2 * ‖q‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hdiff : 0 ≤ (‖q.ofLp.1‖ - ‖q.ofLp.2‖) ^ 2 := sq_nonneg _
  have hsum_sq : (‖q.ofLp.1‖ + ‖q.ofLp.2‖) ^ 2 ≤ (Real.sqrt 2 * ‖q‖) ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' hsum_sq (by positivity)).2

/-- Parameterized second velocity-derivative component
`(-argMinInner (gradHull J u) (L_dir v)) - {α • v}` supporting both `L_dir = id` (for `(DI)`) and
`L_dir = -α • id` (for `(CP)`). -/
noncomputable def genSecondComp (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H) (u v : H) : Set H :=
  (fun z : H ↦ -z - α • v) '' argMinInner (gradHull J u) (L_dir v)

/-- Definitional equality for `genSecondComp`. -/
theorem genSecondComp_def (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H) (u v : H) :
    genSecondComp J α L_dir u v =
      (fun z : H ↦ -z - α • v) '' argMinInner (gradHull J u) (L_dir v) := by rfl

/-- Membership characterization for `genSecondComp`. -/
@[simp, grind =] theorem mem_genSecondComp_iff {J : H → ι → ℝ} {α : ℝ} {L_dir : H →L[ℝ] H}
    {u v w : H} :
    w ∈ genSecondComp J α L_dir u v ↔
      ∃ z ∈ argMinInner (gradHull J u) (L_dir v), -z - α • v = w := by rfl

/-- Parameterized first-order set-valued map `(u, v) ↦ {v} × genSecondComp J α L_dir u v` on
`WithLp 2 (H × H)`. -/
noncomputable def genSetValuedMap (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) : Set (WithLp 2 (H × H)) :=
  {q | q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ genSecondComp J α L_dir p.ofLp.1 p.ofLp.2}

/-- Definitional equality for `genSetValuedMap`. -/
theorem genSetValuedMap_def (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) :
    genSetValuedMap J α L_dir p =
      {q | q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ genSecondComp J α L_dir p.ofLp.1 p.ofLp.2} := by rfl

/-- Membership characterization for `genSetValuedMap`. -/
@[simp, grind =] theorem mem_genSetValuedMap_iff {J : H → ι → ℝ} {α : ℝ} {L_dir : H →L[ℝ] H}
    {p q : WithLp 2 (H × H)} :
    q ∈ genSetValuedMap J α L_dir p ↔
      q.ofLp.1 = p.ofLp.2 ∧ q.ofLp.2 ∈ genSecondComp J α L_dir p.ofLp.1 p.ofLp.2 := by rfl

private lemma imogSecondComp_eq_genSecondComp (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    imogSecondComp J α u v = genSecondComp J α (ContinuousLinearMap.id ℝ H) u v := by
  ext w; simp [genSecondComp_def, eq_comm]

private lemma imogSetValuedMap_eq_genSetValuedMap (J : H → ι → ℝ) (α : ℝ)
    (p : WithLp 2 (H × H)) :
    imogSetValuedMap J α p = genSetValuedMap J α (ContinuousLinearMap.id ℝ H) p := by
  ext q; rw [mem_imogSetValuedMap_iff, mem_genSetValuedMap_iff, imogSecondComp_eq_genSecondComp]

private lemma genSetValuedMap_eq_image (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) :
    genSetValuedMap J α L_dir p =
      (fun w : H ↦ WithLp.toLp 2 (p.ofLp.2, w)) '' genSecondComp J α L_dir p.ofLp.1 p.ofLp.2 := by
  ext q
  rw [mem_genSetValuedMap_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨q.ofLp.2, h2, (WithLp.equiv 2 (H × H)).injective (Prod.ext h1.symm rfl)⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨rfl, hw⟩

omit [CompleteSpace H] in
private lemma continuous_toLp_snd (v : H) :
    Continuous (fun w : H ↦ WithLp.toLp 2 (v, w)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.continuous.comp
    (continuous_const.prodMk continuous_id)

private lemma nonempty_genSecondComp [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (α : ℝ)
    (L_dir : H →L[ℝ] H) (u v : H) : (genSecondComp J α L_dir u v).Nonempty := by
  rw [genSecondComp_def]
  exact (nonempty_argMinInner_of_isCompact (nonempty_gradHull J u) (isCompact_gradHull J u)
    (L_dir v)).image _

private lemma convex_genSecondComp (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H) (u v : H) :
    Convex ℝ (genSecondComp J α L_dir u v) := by
  rw [genSecondComp_def]
  rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ a b ha hb hab
  refine ⟨a • z₁ + b • z₂, (convex_argMinInner (convex_gradHull J u) (L_dir v)) hz₁ hz₂ ha hb hab,
    ?_⟩
  have hv : α • v = a • (α • v) + b • (α • v) := by rw [← add_smul, hab, one_smul]
  conv_lhs => rw [hv]
  simp only [neg_add_rev, smul_sub, smul_neg]
  abel

private lemma isCompact_genSecondComp [Finite ι] (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (u v : H) : IsCompact (genSecondComp J α L_dir u v) := by
  rw [genSecondComp_def]
  exact (isCompact_argMinInner (isCompact_gradHull J u) (L_dir v)).image
    (continuous_id.neg.sub continuous_const)

private lemma isClosed_genSecondComp [Finite ι] (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (u v : H) : IsClosed (genSecondComp J α L_dir u v) :=
  (isCompact_genSecondComp J α L_dir u v).isClosed

private lemma nonempty_genSetValuedMap [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (α : ℝ)
    (L_dir : H →L[ℝ] H) (p : WithLp 2 (H × H)) : (genSetValuedMap J α L_dir p).Nonempty := by
  rw [genSetValuedMap_eq_image]
  exact (nonempty_genSecondComp J α L_dir p.ofLp.1 p.ofLp.2).image _

private lemma convex_genSetValuedMap (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) : Convex ℝ (genSetValuedMap J α L_dir p) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  rw [mem_genSetValuedMap_iff] at hq₁ hq₂ ⊢
  refine ⟨?_, ?_⟩
  · change a • q₁.ofLp.1 + b • q₂.ofLp.1 = p.ofLp.2
    rw [hq₁.1, hq₂.1, ← add_smul, hab, one_smul]
  · change a • q₁.ofLp.2 + b • q₂.ofLp.2 ∈ genSecondComp J α L_dir p.ofLp.1 p.ofLp.2
    exact (convex_genSecondComp J α L_dir p.ofLp.1 p.ofLp.2) hq₁.2 hq₂.2 ha hb hab

private lemma isCompact_genSetValuedMap [Finite ι] (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) : IsCompact (genSetValuedMap J α L_dir p) := by
  rw [genSetValuedMap_eq_image]
  exact (isCompact_genSecondComp J α L_dir p.ofLp.1 p.ofLp.2).image
    (continuous_toLp_snd p.ofLp.2)

private lemma isClosed_genSetValuedMap [Finite ι] (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) : IsClosed (genSetValuedMap J α L_dir p) :=
  (isCompact_genSetValuedMap J α L_dir p).isClosed

private lemma isUpperSemicontinuousSetValuedAt_genSetValuedMap [Finite ι]
    {J : H → ι → ℝ} (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ)
    (L_dir : H →L[ℝ] H) (p : WithLp 2 (H × H)) :
    Dynamics.IsUpperSemicontinuousSetValuedAt (genSetValuedMap J α L_dir) p := by
  cases nonempty_fintype ι
  rw [Dynamics.isUpperSemicontinuousSetValuedAt_iff]
  intro ν hν
  obtain ⟨δ₁, hδ₁, hpert⟩ := exists_argMinInner_dist_lt_of_continuous hcont p.ofLp.1
    (L_dir p.ofLp.2) (half_pos hν)
  set K_dir : ℝ := max ‖L_dir‖ 1
  have hK_pos : 0 < K_dir := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set δ₂ : ℝ := δ₁ / K_dir
  set δ₃ : ℝ := (ν / 2) / (1 + |α|)
  have h1α_pos : 0 < 1 + |α| := by positivity
  set δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (div_pos hδ₁ hK_pos) (div_pos (half_pos hν) h1α_pos))
  refine ⟨δ, hδ_pos, fun q hq y hy ↦ ?_⟩
  rw [mem_genSetValuedMap_iff, mem_genSecondComp_iff] at hy
  have hq_norm : ‖q - p‖ < δ := by rwa [dist_eq_norm] at hq
  have hu_lt : ‖q.ofLp.1 - p.ofLp.1‖ < δ₁ :=
    (WithLp.norm_fst_le (x := q - p)).trans_lt (hq_norm.trans_le (min_le_left _ _))
  have hv_lt_δ₂ : ‖q.ofLp.2 - p.ofLp.2‖ < δ₂ :=
    (WithLp.norm_snd_le (x := q - p)).trans_lt
      (hq_norm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hv_lt_δ₃ : ‖q.ofLp.2 - p.ofLp.2‖ < δ₃ :=
    (WithLp.norm_snd_le (x := q - p)).trans_lt
      (hq_norm.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hLv_lt : ‖L_dir q.ofLp.2 - L_dir p.ofLp.2‖ < δ₁ := by
    calc ‖L_dir q.ofLp.2 - L_dir p.ofLp.2‖
        = ‖L_dir (q.ofLp.2 - p.ofLp.2)‖ := by rw [map_sub]
      _ ≤ ‖L_dir‖ * ‖q.ofLp.2 - p.ofLp.2‖ := L_dir.le_opNorm _
      _ ≤ K_dir * ‖q.ofLp.2 - p.ofLp.2‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < K_dir * δ₂ := mul_lt_mul_of_pos_left hv_lt_δ₂ hK_pos
      _ = δ₁ := mul_div_cancel₀ δ₁ hK_pos.ne'
  rcases hy with ⟨hy1, z, hz, hy2⟩
  rw [gradHull_apply] at hz
  obtain ⟨z₀, hz₀, hzz₀⟩ := hpert q.ofLp.1 (L_dir q.ofLp.2) hu_lt hLv_lt z hz
  rw [← gradHull_apply] at hz₀
  let y₀ : WithLp 2 (H × H) := WithLp.toLp 2 (p.ofLp.2, -z₀ - α • p.ofLp.2)
  have hy₀_mem : y₀ ∈ genSetValuedMap J α L_dir p :=
    mem_genSetValuedMap_iff.mpr ⟨rfl, mem_genSecondComp_iff.mpr ⟨z₀, hz₀, rfl⟩⟩
  refine Metric.mem_thickening_iff.mpr ⟨y₀, hy₀_mem, ?_⟩
  rw [dist_eq_norm]
  have hfst : (y - y₀).ofLp.1 = q.ofLp.2 - p.ofLp.2 := by
    change y.ofLp.1 - p.ofLp.2 = q.ofLp.2 - p.ofLp.2; rw [hy1]
  have hsnd : (y - y₀).ofLp.2 = -(z - z₀) - α • (q.ofLp.2 - p.ofLp.2) := by
    change y.ofLp.2 - (-z₀ - α • p.ofLp.2) = _
    rw [← hy2]; module
  have hsnd_norm : ‖(y - y₀).ofLp.2‖ ≤ ‖z - z₀‖ + |α| * ‖q.ofLp.2 - p.ofLp.2‖ := by
    rw [hsnd, ← neg_add']
    calc ‖-((z - z₀) + α • (q.ofLp.2 - p.ofLp.2))‖
        = ‖(z - z₀) + α • (q.ofLp.2 - p.ofLp.2)‖ := norm_neg _
      _ ≤ ‖z - z₀‖ + ‖α • (q.ofLp.2 - p.ofLp.2)‖ := norm_add_le _ _
      _ = ‖z - z₀‖ + |α| * ‖q.ofLp.2 - p.ofLp.2‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hv_prod : (1 + |α|) * ‖q.ofLp.2 - p.ofLp.2‖ < ν / 2 := by
    calc (1 + |α|) * ‖q.ofLp.2 - p.ofLp.2‖ < (1 + |α|) * δ₃ :=
          mul_lt_mul_of_pos_left hv_lt_δ₃ h1α_pos
      _ = ν / 2 := mul_div_cancel₀ (ν / 2) h1α_pos.ne'
  calc ‖y - y₀‖ ≤ ‖(y - y₀).ofLp.1‖ + ‖(y - y₀).ofLp.2‖ := prodL2_norm_le_add_norm _
    _ ≤ ‖q.ofLp.2 - p.ofLp.2‖ + (‖z - z₀‖ + |α| * ‖q.ofLp.2 - p.ofLp.2‖) := by
        rw [hfst]; gcongr
    _ = (1 + |α|) * ‖q.ofLp.2 - p.ofLp.2‖ + ‖z - z₀‖ := by ring
    _ < ν / 2 + ν / 2 := add_lt_add hv_prod hzz₀
    _ = ν := add_halves ν

private lemma metricProj_genSetValuedMap_zero [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (α : ℝ)
    (L_dir : H →L[ℝ] H) (p : WithLp 2 (H × H)) :
    Optimization.metricProj (genSetValuedMap J α L_dir p) 0 =
      WithLp.toLp 2 (p.ofLp.2,
        Optimization.metricProj (genSecondComp J α L_dir p.ofLp.1 p.ofLp.2) 0) := by
  symm
  set S := genSecondComp J α L_dir p.ofLp.1 p.ofLp.2
  have hS_ne := nonempty_genSecondComp J α L_dir p.ofLp.1 p.ofLp.2
  have hS_cl := isClosed_genSecondComp J α L_dir p.ofLp.1 p.ofLp.2
  have hS_conv := convex_genSecondComp J α L_dir p.ofLp.1 p.ofLp.2
  rw [Optimization.eq_metricProj_iff (nonempty_genSetValuedMap J α L_dir p)
    (isClosed_genSetValuedMap J α L_dir p) (convex_genSetValuedMap J α L_dir p)]
  refine ⟨mem_genSetValuedMap_iff.mpr
    ⟨rfl, Optimization.metricProj_mem hS_ne hS_cl hS_conv 0⟩, fun q hq ↦ ?_⟩
  rw [mem_genSetValuedMap_iff] at hq
  rw [WithLp.prod_inner_apply]
  change ⟪(0 : H) - p.ofLp.2, q.ofLp.1 - p.ofLp.2⟫_ℝ +
    ⟪(0 : H) - Optimization.metricProj S 0, q.ofLp.2 - Optimization.metricProj S 0⟫_ℝ ≤ 0
  rw [hq.1, sub_self, inner_zero_right, zero_add]
  exact Optimization.inner_sub_metricProj_le_zero hS_ne hS_cl hS_conv 0 hq.2

private lemma isLocallyCompactMinNormSelectionOn_genSetValuedMap [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι] {J : H → ι → ℝ}
    (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ) (L_dir : H →L[ℝ] H) :
    ODE.IsLocallyCompactMinNormSelectionOn
      (fun q : ℝ × WithLp 2 (H × H) ↦ genSetValuedMap J α L_dir q.2) Set.univ := by
  refine ODE.isLocallyCompactMinNormSelectionOn_of_usc_isBounded ?_
    (fun q _ ↦ nonempty_genSetValuedMap J α L_dir q.2)
    (fun q _ ↦ isClosed_genSetValuedMap J α L_dir q.2)
    (fun q _ ↦ convex_genSetValuedMap J α L_dir q.2)
    (fun q _ ↦ (isCompact_genSetValuedMap J α L_dir q.2).isBounded)
  rw [Dynamics.isUpperSemicontinuousSetValuedOn_iff]
  intro q _
  rw [Dynamics.isUpperSemicontinuousSetValuedWithinAt_iff]
  intro ν hν
  obtain ⟨δ, hδ, hsub⟩ := (Dynamics.isUpperSemicontinuousSetValuedAt_iff.mp
    (isUpperSemicontinuousSetValuedAt_genSetValuedMap hcont α L_dir q.2)) ν hν
  exact ⟨δ, hδ, fun ζ _ hdist ↦ hsub ζ.2 ((le_max_right (dist ζ.1 q.1) _).trans_lt hdist)⟩

private lemma exists_nhds_isCompact_closure_metricProj_genSetValuedMap [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι] {J : H → ι → ℝ}
    (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ) (L_dir : H →L[ℝ] H)
    (p : WithLp 2 (H × H)) :
    ∃ U ∈ 𝓝 p,
      IsCompact (closure ((fun q ↦ Optimization.metricProj (genSetValuedMap J α L_dir q) 0) '' U))
      := by
  obtain ⟨W, hW, hKW⟩ := (ODE.isLocallyCompactMinNormSelectionOn_iff.mp
    (isLocallyCompactMinNormSelectionOn_genSetValuedMap hcont α L_dir)) ((0 : ℝ), p)
    (Set.mem_univ _)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hW
  refine ⟨Metric.ball p ρ, Metric.ball_mem_nhds p hρ,
    hKW.of_isClosed_subset isClosed_closure (closure_mono ?_)⟩
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨((0 : ℝ), q), ⟨hball ?_, Set.mem_univ _⟩, rfl⟩
  rw [Metric.mem_ball, Prod.dist_eq, dist_self]
  exact max_lt hρ hq

/-- Finite-horizon Carathéodory solution on `[0, T]` (`T > 0`) of the parameterized first-order
inclusion `(u', v') ∈ genSetValuedMap J α L_dir (u, v)`. -/
def IsGenDISolutionOn (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H) (u₀ v₀ : H) (T : ℝ)
    (u v : ℝ → H) : Prop :=
  0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
    IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
    (∀ t ∈ Set.Icc 0 T, u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      HasDerivAt v (a t) t ∧ a t ∈ genSecondComp J α L_dir (u t) (v t)

/-- Definitional equality for `IsGenDISolutionOn`. -/
theorem isGenDISolutionOn_def (J : H → ι → ℝ) (α : ℝ) (L_dir : H →L[ℝ] H) (u₀ v₀ : H) (T : ℝ)
    (u v : ℝ → H) :
    IsGenDISolutionOn J α L_dir u₀ v₀ T u v = (0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
      IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        HasDerivAt v (a t) t ∧ a t ∈ genSecondComp J α L_dir (u t) (v t)) := by rfl

/-- Equivalence characterization for `IsGenDISolutionOn`. -/
@[simp, grind =] theorem isGenDISolutionOn_iff {J : H → ι → ℝ} {α : ℝ} {L_dir : H →L[ℝ] H}
    {u₀ v₀ : H} {T : ℝ} {u v : ℝ → H} :
    IsGenDISolutionOn J α L_dir u₀ v₀ T u v ↔ 0 < T ∧ u 0 = u₀ ∧ v 0 = v₀ ∧ ∃ a : ℝ → H,
      IntervalIntegrable v volume 0 T ∧ IntervalIntegrable a volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        u t = u₀ + ∫ s in (0 : ℝ)..t, v s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, a s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
        HasDerivAt v (a t) t ∧ a t ∈ genSecondComp J α L_dir (u t) (v t) := by rfl

private lemma isDISolutionOn_iff_isGenDISolutionOn {J : H → ι → ℝ} {α : ℝ} {u₀ v₀ : H} {T : ℝ}
    {u v : ℝ → H} :
    IsDISolutionOn J α u₀ v₀ T u v ↔
      IsGenDISolutionOn J α (ContinuousLinearMap.id ℝ H) u₀ v₀ T u v := by
  rw [isDISolutionOn_iff, isGenDISolutionOn_iff]
  simp only [imogSecondComp_eq_genSecondComp]

private lemma exists_local_isGenDISolutionOn [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ)
    (L_dir : H →L[ℝ] H) (u₀ v₀ : H) :
    ∃ T > 0, ∃ u v : ℝ → H, IsGenDISolutionOn J α L_dir u₀ v₀ T u v := by
  obtain ⟨T, p, w, hT, hp0, hw_int, hrep, hae⟩ :=
    ODE.exists_local_sol_autonomous_hilbert_inclusion
      (isUpperSemicontinuousSetValuedAt_genSetValuedMap hcont α L_dir)
      (nonempty_genSetValuedMap J α L_dir) (isClosed_genSetValuedMap J α L_dir)
      (convex_genSetValuedMap J α L_dir)
      (exists_nhds_isCompact_closure_metricProj_genSetValuedMap hcont α L_dir)
      (WithLp.toLp 2 (u₀, v₀))
  let π₁ : WithLp 2 (H × H) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
  let π₂ : WithLp 2 (H × H) →L[ℝ] H :=
    (ContinuousLinearMap.snd ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
  let u : ℝ → H := fun t ↦ (p t).ofLp.1
  let v : ℝ → H := fun t ↦ (p t).ofLp.2
  let du : ℝ → H := fun t ↦ (w t).ofLp.1
  let dv : ℝ → H := fun t ↦ (w t).ofLp.2
  have hu0 : u 0 = u₀ := congrArg π₁ hp0
  have hv0 : v 0 = v₀ := congrArg π₂ hp0
  have hdu_int : IntervalIntegrable du volume 0 T := ⟨π₁.integrable_comp hw_int.1,
    π₁.integrable_comp hw_int.2⟩
  have hdv_int : IntervalIntegrable dv volume 0 T := ⟨π₂.integrable_comp hw_int.1,
    π₂.integrable_comp hw_int.2⟩
  have hrep_uv : ∀ t ∈ Set.Icc 0 T,
      u t = u₀ + ∫ s in (0 : ℝ)..t, du s ∧ v t = v₀ + ∫ s in (0 : ℝ)..t, dv s := by
    intro t ht
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hT.le])
    have hw_sub := hw_int.mono_set hsub
    have h1 := congrArg π₁ (hrep t ht)
    rw [map_add, ← π₁.intervalIntegral_comp_comm hw_sub] at h1
    have h2 := congrArg π₂ (hrep t ht)
    rw [map_add, ← π₂.intervalIntegral_comp_comm hw_sub] at h2
    exact ⟨h1, h2⟩
  have hdu_eq_v : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), du t = v t :=
    hae.mono fun t ht ↦ (mem_genSetValuedMap_iff.mp ht.2).1
  have hv_int : IntervalIntegrable v volume 0 T := by
    refine hdu_int.congr_ae ?_
    rw [Set.uIoc_of_le hT.le]
    exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hdu_eq_v
  have hv_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt v (dv t) t :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hdv_int fun t ht ↦ hv0.symm ▸ (hrep_uv t ht).2
  refine ⟨T, hT, u, v, isGenDISolutionOn_iff.mpr
    ⟨hT, hu0, hv0, dv, hv_int, hdv_int, fun t ht ↦ ⟨?_, (hrep_uv t ht).2⟩, ?_⟩⟩
  · have hae_sub : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t), du s = v s := by
      rw [Set.uIoc_of_le ht.1]
      exact ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right ht.2)) hdu_eq_v
    rw [(hrep_uv t ht).1, intervalIntegral.integral_congr_ae_restrict hae_sub]
  · filter_upwards [hv_deriv, hae] with t hdt htmem using
      ⟨hdt, (mem_genSetValuedMap_iff.mp htmem.2).2⟩

private lemma IsGenDISolutionOn.mono {J : H → ι → ℝ} {α : ℝ} {L_dir : H →L[ℝ] H} {u₀ v₀ : H}
    {T₁ T₂ : ℝ} {u v : ℝ → H} (h : IsGenDISolutionOn J α L_dir u₀ v₀ T₂ u v) (hT₁ : 0 < T₁)
    (hle : T₁ ≤ T₂) : IsGenDISolutionOn J α L_dir u₀ v₀ T₁ u v := by
  rcases isGenDISolutionOn_iff.mp h with ⟨hT₂, hu0, hv0, a, hv, ha, hrep, hae⟩
  have hsub : Set.uIcc 0 T₁ ⊆ Set.uIcc 0 T₂ :=
    Set.uIcc_subset_uIcc left_mem_uIcc (by rw [Set.uIcc_of_le hT₂.le]; exact ⟨hT₁.le, hle⟩)
  exact isGenDISolutionOn_iff.mpr ⟨hT₁, hu0, hv0, a, hv.mono_set hsub, ha.mono_set hsub,
    fun t ht ↦ hrep t ⟨ht.1, ht.2.trans hle⟩,
    ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right hle) hae⟩

private lemma IsGenDISolutionOn.congr_on_Icc {J : H → ι → ℝ} {α : ℝ} {L_dir : H →L[ℝ] H}
    {u₀ v₀ : H} {T : ℝ} {u₁ v₁ u₂ v₂ : ℝ → H} (h : IsGenDISolutionOn J α L_dir u₀ v₀ T u₁ v₁)
    (hu : ∀ t ∈ Set.Icc 0 T, u₁ t = u₂ t) (hv : ∀ t ∈ Set.Icc 0 T, v₁ t = v₂ t) :
    IsGenDISolutionOn J α L_dir u₀ v₀ T u₂ v₂ := by
  rcases isGenDISolutionOn_iff.mp h with ⟨hT, hu0, hv0, a, hv_int, ha_int, hrep, hae⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  have hv_ae : v₁ =ᵐ[volume.restrict (Set.uIoc 0 T)] v₂ := by
    rw [Set.uIoc_of_le hT.le]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ hv t (Set.Ioc_subset_Icc_self ht))
  have hae_Ioo : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), t ∈ Set.Ioo 0 T := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have h0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hT_ne : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [h0, hT_ne] with t ht0 htT htmem
    exact ⟨htmem.1.lt_of_ne' ht0, htmem.2.lt_of_ne htT⟩
  refine isGenDISolutionOn_iff.mpr
    ⟨hT, (hu 0 h0_mem).symm.trans hu0, (hv 0 h0_mem).symm.trans hv0, a,
      hv_int.congr_ae hv_ae, ha_int, fun t ht ↦ ?_, ?_⟩
  · refine ⟨?_, (hv t ht).symm.trans (hrep t ht).2⟩
    have hv_sub : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → v₁ s = v₂ s := by
      filter_upwards with s hs
      rw [Set.uIoc_of_le ht.1] at hs
      exact hv s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [← hu t ht, (hrep t ht).1, intervalIntegral.integral_congr_ae hv_sub]
  · filter_upwards [hae, hae_Ioo] with t ⟨hdt, hamem⟩ ht_Ioo
    have ht_Icc := Set.Ioo_subset_Icc_self ht_Ioo
    have hdt₂ : HasDerivAt v₂ (a t) t := hdt.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2) fun s hs ↦
        (hv s (Set.Ioo_subset_Icc_self hs)).symm)
    rw [hu t ht_Icc, hv t ht_Icc] at hamem
    exact ⟨hdt₂, hamem⟩

private lemma IsGenDISolutionOn.concat {J : H → ι → ℝ} {α : ℝ} {L_dir : H →L[ℝ] H}
    {u₀ v₀ : H} {T δ : ℝ} {u₁ v₁ u₂ v₂ : ℝ → H}
    (h₁ : IsGenDISolutionOn J α L_dir u₀ v₀ T u₁ v₁)
    (h₂ : IsGenDISolutionOn J α L_dir (u₁ T) (v₁ T) δ u₂ v₂) :
    IsGenDISolutionOn J α L_dir u₀ v₀ (T + δ)
      (fun t ↦ if t ≤ T then u₁ t else u₂ (t - T))
      (fun t ↦ if t ≤ T then v₁ t else v₂ (t - T)) := by
  rcases isGenDISolutionOn_iff.mp h₁ with ⟨hT, hu0₁, hv0₁, a₁, hv₁_int, ha₁_int, hrep₁, hae₁⟩
  rcases isGenDISolutionOn_iff.mp h₂ with ⟨hδ, _, _, a₂, hv₂_int, ha₂_int, hrep₂, hae₂⟩
  let u_cat : ℝ → H := fun t ↦ if t ≤ T then u₁ t else u₂ (t - T)
  let v_cat : ℝ → H := fun t ↦ if t ≤ T then v₁ t else v₂ (t - T)
  let a_cat : ℝ → H := fun t ↦ if t ≤ T then a₁ t else a₂ (t - T)
  have hTδ : 0 < T + δ := add_pos hT hδ
  have h_stitch_int : ∀ {f₁ f₂ : ℝ → H},
      IntervalIntegrable f₁ volume 0 T → IntervalIntegrable f₂ volume 0 δ →
      IntervalIntegrable (fun t ↦ if t ≤ T then f₁ t else f₂ (t - T)) volume 0 (T + δ) := by
    intro f₁ f₂ hf₁ hf₂
    have hp₁ : IntervalIntegrable (fun t ↦ if t ≤ T then f₁ t else f₂ (t - T)) volume 0 T :=
      hf₁.congr_ae ((Set.uIoc_of_le hT.le).symm ▸ (ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ (ite_eq_left ht.2).symm))
    have hp₂ :
        IntervalIntegrable (fun t ↦ if t ≤ T then f₁ t else f₂ (t - T)) volume T (T + δ) := by
      have hsub := hf₂.comp_sub_right T
      rw [zero_add, add_comm δ T] at hsub
      exact hsub.congr_ae ((Set.uIoc_of_le (le_add_of_nonneg_right hδ.le)).symm ▸
        (ae_restrict_iff' measurableSet_Ioc).mpr
          (Filter.Eventually.of_forall fun t ht ↦ (ite_eq_right (not_le.mpr ht.1)).symm))
    exact hp₁.trans hp₂
  have hv_cat_int := h_stitch_int hv₁_int hv₂_int
  have ha_cat_int := h_stitch_int ha₁_int ha₂_int
  have hrep_cat : ∀ t ∈ Set.Icc 0 (T + δ),
      u_cat t = u₀ + ∫ s in (0 : ℝ)..t, v_cat s ∧
      v_cat t = v₀ + ∫ s in (0 : ℝ)..t, a_cat s := by
    intro t ht
    by_cases htT : t ≤ T
    · have hsub_eq : ∀ {f₁ f₂ : ℝ → H},
          ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → (if s ≤ T then f₁ s else f₂ (s - T)) = f₁ s :=
        fun {f₁ f₂} ↦ Filter.Eventually.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le ht.1] at hs; exact ite_eq_left (hs.2.trans htT)
      simp only [u_cat, v_cat, htT, ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae hsub_eq, intervalIntegral.integral_congr_ae hsub_eq]
      exact hrep₁ t ⟨ht.1, htT⟩
    · have ht_gt : T < t := not_le.mp htT
      simp only [u_cat, v_cat, htT, ↓reduceIte]
      have hsplit_int : ∀ (f_cat f₁ f₂ : ℝ → H),
          (∀ s, f_cat s = if s ≤ T then f₁ s else f₂ (s - T)) →
          IntervalIntegrable f_cat volume 0 (T + δ) →
          ∫ s in (0 : ℝ)..t, f_cat s =
            (∫ s in (0 : ℝ)..T, f₁ s) + ∫ s in (0 : ℝ)..(t - T), f₂ s := by
        intro f_cat f₁ f₂ hf_def hf_int
        have hi1 : IntervalIntegrable f_cat volume 0 T := hf_int.mono_set
          (Set.uIcc_subset_uIcc left_mem_uIcc
            (by rw [Set.uIcc_of_le hTδ.le]; exact ⟨hT.le, by linarith⟩))
        have hi2 : IntervalIntegrable f_cat volume T t := hf_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le hTδ.le]; exact ⟨hT.le, by linarith⟩)
          (by rw [Set.uIcc_of_le hTδ.le]; exact ht))
        rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
        congr 1
        · refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
          rw [Set.uIoc_of_le hT.le] at hs; rw [hf_def s, ite_eq_left hs.2]
        · have heq2 : ∫ s in T..t, f_cat s = ∫ s in T..t, f₂ (s - T) :=
            intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ by
              rw [Set.uIoc_of_le ht_gt.le] at hs; rw [hf_def s, ite_eq_right (not_le.mpr hs.1)])
          rw [heq2, intervalIntegral.integral_comp_sub_right (fun r ↦ f₂ r) T, sub_self]
      rw [hsplit_int v_cat v₁ v₂ (fun _ ↦ rfl) hv_cat_int,
        hsplit_int a_cat a₁ a₂ (fun _ ↦ rfl) ha_cat_int,
        ← add_assoc, ← (hrep₁ T ⟨hT.le, le_rfl⟩).1, ← add_assoc, ← (hrep₁ T ⟨hT.le, le_rfl⟩).2]
      exact hrep₂ (t - T) ⟨by linarith, by linarith [ht.2]⟩
  refine isGenDISolutionOn_iff.mpr
    ⟨hTδ, by simp [hT.le, hu0₁], by simp [hT.le, hv0₁], a_cat,
      hv_cat_int, ha_cat_int, hrep_cat, ?_⟩
  have hae₁' : ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 T →
      HasDerivAt v₁ (a₁ t) t ∧ a₁ t ∈ genSecondComp J α L_dir (u₁ t) (v₁ t) := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae₁] with t ht ht_Ioo using
      ht (Set.Ioo_subset_Icc_self ht_Ioo)
  have hae₂_shift : ∀ᵐ t : ℝ, t ∈ Set.Ioo T (T + δ) →
      HasDerivAt v₂ (a₂ (t - T)) (t - T) ∧
      a₂ (t - T) ∈ genSecondComp J α L_dir (u₂ (t - T)) (v₂ (t - T)) := by
    have hq := (measurePreserving_sub_right (volume : Measure ℝ) T).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Icc).mp hae₂)
    filter_upwards [hq] with t ht ht_Ioo using ht ⟨by linarith [ht_Ioo.1], by linarith [ht_Ioo.2]⟩
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  have hneTδ : ∀ᵐ t : ℝ, t ≠ T + δ := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hae₁', hae₂_shift, hne0, hneT, hneTδ] with t h1 h2 ht0 htT htTδ ht_mem
  rcases lt_trichotomy t T with hlt | rfl | hgt
  · obtain ⟨hd₁, hm₁⟩ := h1 ⟨ht_mem.1.lt_of_ne' ht0, hlt⟩
    have hd_cat : HasDerivAt v_cat (a₁ t) t := hd₁.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hlt) fun s hs ↦ ite_eq_left (le_of_lt hs))
    simpa [u_cat, v_cat, a_cat, hlt.le] using And.intro hd_cat hm₁
  · exact absurd rfl htT
  · obtain ⟨hd₂, hm₂⟩ := h2 ⟨hgt, ht_mem.2.lt_of_ne htTδ⟩
    have hd_sub : HasDerivAt (fun s ↦ v₂ (s - T)) (a₂ (t - T)) t := by
      simpa [Function.comp_def] using hd₂.scomp t ((hasDerivAt_id t).sub_const T)
    have hd_cat : HasDerivAt v_cat (a₂ (t - T)) t := hd_sub.congr_of_eventuallyEq
      (Filter.mem_of_superset (Ioi_mem_nhds hgt) fun s (hs : T < s) ↦ ite_eq_right (not_le.mpr hs))
    simpa [u_cat, v_cat, a_cat, not_le.mpr hgt] using And.intro hd_cat hm₂

private lemma norm_genSecondComp_le_of_norm_le [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ)
    (L_dir : H →L[ℝ] H) (R : ℝ) :
    ∃ M : ℝ≥0, (R ≤ M) ∧ ∀ u v : H, ‖u‖ ≤ R → ‖v‖ ≤ R →
      ∀ w ∈ genSecondComp J α L_dir u v, ‖w‖ ≤ M := by
  cases nonempty_fintype ι
  have hK_ball : IsCompact (Metric.closedBall (0 : H) R) := ProperSpace.isCompact_closedBall 0 R
  have h_ex_i : ∀ i : ι, ∃ B_i : ℝ, ∀ y ∈ Metric.closedBall (0 : H) R,
      ‖gradient (fun z ↦ J z i) y‖ ≤ B_i := fun i ↦
    let ⟨B_i, hB_i⟩ := (hK_ball.image (hcont i)).isBounded.exists_norm_le
    ⟨B_i, fun y hy ↦ by simpa using hB_i _ ⟨y, hy, rfl⟩⟩
  choose B_i hB_i using h_ex_i
  set G_max : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty B_i)
  set R' : ℝ := max 0 R
  let M : ℝ≥0 := ⟨max R' (G_max + |α| * R'), le_max_of_le_left (le_max_left _ _)⟩
  refine ⟨M, (le_max_right 0 R).trans (le_max_left R' _), fun u v hu hv w hw ↦ ?_⟩
  rcases mem_genSecondComp_iff.mp hw with ⟨z, hz, rfl⟩
  obtain ⟨θ, hθ_mem, rfl⟩ := mem_gradHull_iff_simplex.mp (mem_argMinInner_iff.mp hz).1
  rcases mem_unitSimplex_iff.mp hθ_mem with ⟨hθ0, hθ1⟩
  have hz_le : ‖∑ i, θ i • gradient (fun y ↦ J y i) u‖ ≤ G_max := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖θ i • gradient (fun y ↦ J y i) u‖
        ≤ ∑ i, θ i * G_max := Finset.sum_le_sum fun i _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (hθ0 i)]
          exact mul_le_mul_of_nonneg_left
            ((hB_i i u (by simpa [Metric.mem_closedBall] using hu)).trans
              ((Finset.le_sup' B_i (Finset.mem_univ i)).trans (le_max_right _ _))) (hθ0 i)
      _ = G_max := by rw [← Finset.sum_mul, hθ1, one_mul]
  have hw_le : ‖-(∑ i, θ i • gradient (fun y ↦ J y i) u) - α • v‖ ≤ G_max + |α| * R' := by
    rw [← neg_add', norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add hz_le (mul_le_mul_of_nonneg_left (hv.trans (le_max_right 0 R)) (abs_nonneg α))
  exact hw_le.trans (le_max_right R' _)

/-- Global extension of Carathéodory solutions of `IsGenDISolutionOn` from any finite-horizon
*a priori* bound via Zorn's lemma on `[0, b)`. -/
theorem exists_global_isGenDISolution_of_apriori [FiniteDimensional ℝ H] [Finite ι]
    [Nonempty ι] {J : H → ι → ℝ} (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ)
    (L_dir : H →L[ℝ] H) (u₀ v₀ : H)
    (hapriori : ∀ T > 0, ∃ R : ℝ, ∀ τ ∈ Set.Ioc 0 T, ∀ u v : ℝ → H,
      IsGenDISolutionOn J α L_dir u₀ v₀ τ u v → ∀ t ∈ Set.Icc 0 τ, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R) :
    ∃ u v : ℝ → H, ∀ T > 0, IsGenDISolutionOn J α L_dir u₀ v₀ T u v := by
  let Sol := {p : ℝ≥0∞ × (ℝ → H) × (ℝ → H) // 0 < p.1 ∧
    ∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < p.1 → IsGenDISolutionOn J α L_dir u₀ v₀ τ p.2.1 p.2.2}
  let rel : Sol → Sol → Prop := fun p₁ p₂ ↦ p₁.val.1 ≤ p₂.val.1 ∧
    ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < p₁.val.1 →
      p₁.val.2.1 t = p₂.val.2.1 t ∧ p₁.val.2.2 t = p₂.val.2.2 t
  obtain ⟨T_init, hT_init, u_init, v_init, hsol_init⟩ :=
    exists_local_isGenDISolutionOn hcont α L_dir u₀ v₀
  let s₀ : Sol := ⟨(ENNReal.ofReal T_init, u_init, v_init), ENNReal.ofReal_pos.mpr hT_init,
    fun τ hτ hlt ↦ hsol_init.mono hτ ((ENNReal.ofReal_lt_ofReal_iff hT_init).mp hlt).le⟩
  have htrans : ∀ {p₁ p₂ p₃ : Sol}, rel p₁ p₂ → rel p₂ p₃ → rel p₁ p₃ := fun h12 h23 ↦
    ⟨h12.1.trans h23.1, fun t ht0 hlt ↦
      ⟨(h12.2 t ht0 hlt).1.trans (h23.2 t ht0 (hlt.trans_le h12.1)).1,
        (h12.2 t ht0 hlt).2.trans (h23.2 t ht0 (hlt.trans_le h12.1)).2⟩⟩
  have hchains : ∀ c : Set Sol, IsChain rel c → ∃ ub : Sol, ∀ a ∈ c, rel a ub := by
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨p_witness, hp_wit⟩ := hne
      let b_sup : ℝ≥0∞ := ⨆ p ∈ c, p.val.1
      have hb_pos : 0 < b_sup :=
        p_witness.prop.1.trans_le (le_biSup (fun p : Sol ↦ p.val.1) hp_wit)
      classical
      let pick_uv : ℝ → H × H := fun t ↦
        if h : 0 ≤ t ∧ ENNReal.ofReal t < b_sup then
          let p := Classical.choose (lt_biSup_iff.mp h.2)
          (p.val.2.1 t, p.val.2.2 t)
        else (u₀, v₀)
      let u_sup : ℝ → H := fun t ↦ (pick_uv t).1
      let v_sup : ℝ → H := fun t ↦ (pick_uv t).2
      have hagree : ∀ p ∈ c, ∀ t : ℝ, 0 ≤ t → ENNReal.ofReal t < p.val.1 →
          p.val.2.1 t = u_sup t ∧ p.val.2.2 t = v_sup t := by
        intro p hp t ht0 hlt
        have hlt_sup : ENNReal.ofReal t < b_sup :=
          hlt.trans_le (le_biSup (fun q : Sol ↦ q.val.1) hp)
        have hpick : pick_uv t =
            ((Classical.choose (lt_biSup_iff.mp hlt_sup)).val.2.1 t,
              (Classical.choose (lt_biSup_iff.mp hlt_sup)).val.2.2 t) :=
          dite_eq_left_of_eq_true (eq_true ⟨ht0, hlt_sup⟩)
        dsimp [u_sup, v_sup]; rw [hpick]
        set q := Classical.choose (lt_biSup_iff.mp hlt_sup)
        obtain ⟨hq_c, hlt_q⟩ := Classical.choose_spec (lt_biSup_iff.mp hlt_sup)
        rcases eq_or_ne p q with rfl | hne_pq
        · exact ⟨rfl, rfl⟩
        · rcases hc hp hq_c hne_pq with hpq | hqp
          · exact hpq.2 t ht0 hlt
          · exact ⟨(hqp.2 t ht0 hlt_q).1.symm, (hqp.2 t ht0 hlt_q).2.symm⟩
      let ub : Sol := ⟨(b_sup, u_sup, v_sup), hb_pos, fun τ hτ hlt_τ ↦ by
        obtain ⟨p, hp_c, hlt_p⟩ := lt_biSup_iff.mp hlt_τ
        exact (p.prop.2 τ hτ hlt_p).congr_on_Icc
          (fun t ht ↦ (hagree p hp_c t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt_p)).1)
          (fun t ht ↦ (hagree p hp_c t ht.1 ((ENNReal.ofReal_le_ofReal ht.2).trans_lt hlt_p)).2)⟩
      exact ⟨ub, fun p hp ↦ ⟨le_biSup (fun q : Sol ↦ q.val.1) hp, hagree p hp⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne; exact ⟨s₀, by simp [hne]⟩
  obtain ⟨m, hm_max⟩ := exists_maximal_of_chains_bounded hchains @htrans
  by_cases hm_top : m.val.1 = ⊤
  · exact ⟨m.val.2.1, m.val.2.2, fun T hT ↦ m.prop.2 T hT (hm_top ▸ ENNReal.ofReal_lt_top)⟩
  · exfalso
    set T_max : ℝ := m.val.1.toReal
    have hT_max_pos : 0 < T_max := ENNReal.toReal_pos m.prop.1.ne' hm_top
    have hm_eq : m.val.1 = ENNReal.ofReal T_max := (ENNReal.ofReal_toReal hm_top).symm
    have h_ofReal_lt : ∀ {τ : ℝ}, τ < T_max → ENNReal.ofReal τ < m.val.1 := fun hlt ↦
      hm_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hT_max_pos).mpr hlt
    obtain ⟨R, hR_ap⟩ := hapriori T_max hT_max_pos
    obtain ⟨M_lip, hR_le_M, hM_comp⟩ := norm_genSecondComp_le_of_norm_le hcont α L_dir R
    let u_m := m.val.2.1; let v_m := m.val.2.2
    have huv_bdd : ∀ t ∈ Set.Ico 0 T_max, ‖u_m t‖ ≤ R ∧ ‖v_m t‖ ≤ R := fun t ht ↦ by
      set τ := max t (T_max / 2)
      have hτ_pos : 0 < τ := lt_of_lt_of_le (half_pos hT_max_pos) (le_max_right _ _)
      have hτ_lt : τ < T_max := max_lt ht.2 (half_lt_self hT_max_pos)
      exact hR_ap τ ⟨hτ_pos, hτ_lt.le⟩ u_m v_m (m.prop.2 τ hτ_pos (h_ofReal_lt hτ_lt)) t
        ⟨ht.1, le_max_left _ _⟩
    have huv_lip_Icc : ∀ τ ∈ Set.Ioo 0 T_max,
        LipschitzOnWith M_lip u_m (Set.Icc 0 τ) ∧ LipschitzOnWith M_lip v_m (Set.Icc 0 τ) := by
      intro τ hτ
      rcases isGenDISolutionOn_iff.mp (m.prop.2 τ hτ.1 (h_ofReal_lt hτ.2)) with
        ⟨_, hu0, hv0, a_τ, hv_int, ha_int, hrep, hae⟩
      have hv_norm : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖v_m s‖ ≤ M_lip :=
        (ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall fun s hs ↦
          (huv_bdd s ⟨hs.1, hs.2.trans_lt hτ.2⟩).2.trans hR_le_M)
      have ha_norm : ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖a_τ s‖ ≤ M_lip := by
        filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
        have hs_Ico : s ∈ Set.Ico 0 T_max := ⟨hs_mem.1, hs_mem.2.trans_lt hτ.2⟩
        exact hM_comp (u_m s) (v_m s) (huv_bdd s hs_Ico).1 (huv_bdd s hs_Ico).2 (a_τ s) hs.2
      exact ⟨ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv_int
          (fun t ht ↦ by dsimp [u_m]; rw [hu0]; exact (hrep t ht).1) hv_norm,
        ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le ha_int
          (fun t ht ↦ by dsimp [v_m]; rw [hv0]; exact (hrep t ht).2) ha_norm⟩
    have huv_lip_Ico : LipschitzOnWith M_lip u_m (Set.Ico 0 T_max) ∧
        LipschitzOnWith M_lip v_m (Set.Ico 0 T_max) := by
      constructor <;> refine lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_
      · set τ := max (max s t) (T_max / 2)
        have hτ : τ ∈ Set.Ioo 0 T_max := ⟨lt_of_lt_of_le (half_pos hT_max_pos) (le_max_right _ _),
          max_lt (max_lt hs.2 ht.2) (half_lt_self hT_max_pos)⟩
        exact lipschitzOnWith_iff_dist_le_mul.mp (huv_lip_Icc τ hτ).1 s
          ⟨hs.1, (le_max_left s t).trans (le_max_left _ _)⟩ t
          ⟨ht.1, (le_max_right s t).trans (le_max_left _ _)⟩
      · set τ := max (max s t) (T_max / 2)
        have hτ : τ ∈ Set.Ioo 0 T_max := ⟨lt_of_lt_of_le (half_pos hT_max_pos) (le_max_right _ _),
          max_lt (max_lt hs.2 ht.2) (half_lt_self hT_max_pos)⟩
        exact lipschitzOnWith_iff_dist_le_mul.mp (huv_lip_Icc τ hτ).2 s
          ⟨hs.1, (le_max_left s t).trans (le_max_left _ _)⟩ t
          ⟨ht.1, (le_max_right s t).trans (le_max_left _ _)⟩
    let t_seq : ℕ → ℝ := fun k ↦ T_max - T_max / (k + 2 : ℝ)
    have ht_seq_mem : ∀ k : ℕ, t_seq k ∈ Set.Ioo 0 T_max := fun k ↦ by
      have hk2 : (1 : ℝ) < (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_lt : T_max / (k + 2 : ℝ) < T_max := div_lt_self hT_max_pos hk2
      have hdiv_pos : 0 < T_max / (k + 2 : ℝ) := by positivity
      exact ⟨by linarith, by linarith⟩
    have ht_seq_lim : Tendsto t_seq atTop (𝓝 T_max) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      have hdiv0 : Tendsto (fun k : ℕ ↦ T_max / (k + 2 : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv, add_assoc, one_add_one_eq_two] using h0.const_mul T_max
      simpa using tendsto_const_nhds.sub hdiv0
    have h_ext_lip : ∀ g : ℝ → H, LipschitzOnWith M_lip g (Set.Ico 0 T_max) →
        ∃ g_T : H, LipschitzOnWith M_lip (fun t ↦ if t = T_max then g_T else g t)
          (Set.Icc 0 T_max) := by
      intro g hg_lip
      have hg_cauchy : CauchySeq (fun k ↦ g (t_seq k)) := by
        rw [Metric.cauchySeq_iff]; intro ε hε
        set M1 : ℝ := (M_lip : ℝ) + 1; have hM1_pos : 0 < M1 := by positivity
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ht_seq_lim.cauchySeq (ε / M1) (div_pos hε hM1_pos)
        refine ⟨N, fun j hj l hl ↦ ?_⟩
        calc dist (g (t_seq j)) (g (t_seq l))
            ≤ (M_lip : ℝ) * dist (t_seq j) (t_seq l) :=
              lipschitzOnWith_iff_dist_le_mul.mp hg_lip (t_seq j)
                ⟨(ht_seq_mem j).1.le, (ht_seq_mem j).2⟩ (t_seq l)
                ⟨(ht_seq_mem l).1.le, (ht_seq_mem l).2⟩
          _ ≤ M1 * dist (t_seq j) (t_seq l) := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
          _ < M1 * (ε / M1) := mul_lt_mul_of_pos_left (hN j hj l hl) hM1_pos
          _ = ε := mul_div_cancel₀ ε hM1_pos.ne'
      obtain ⟨g_T, hg_lim⟩ := cauchySeq_tendsto_of_complete hg_cauchy
      refine ⟨g_T, lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_⟩
      have hdist_T : ∀ r ∈ Set.Ico 0 T_max, dist (g r) g_T ≤ (M_lip : ℝ) * dist r T_max :=
        fun r hr ↦ le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hg_lim)
          (tendsto_const_nhds.mul (tendsto_const_nhds.dist ht_seq_lim))
          (Filter.Eventually.of_forall fun k ↦ lipschitzOnWith_iff_dist_le_mul.mp hg_lip r hr
            (t_seq k) ⟨(ht_seq_mem k).1.le, (ht_seq_mem k).2⟩)
      by_cases hsT : s = T_max <;> by_cases htT : t = T_max
      · simp [hsT, htT]
      · subst hsT; simp only [↓reduceIte, htT]; rw [dist_comm g_T, dist_comm T_max t]
        exact hdist_T t ⟨ht.1, ht.2.lt_of_ne htT⟩
      · subst htT; simp only [hsT, ↓reduceIte]; exact hdist_T s ⟨hs.1, hs.2.lt_of_ne hsT⟩
      · simp only [hsT, htT, ↓reduceIte]
        exact lipschitzOnWith_iff_dist_le_mul.mp hg_lip s ⟨hs.1, hs.2.lt_of_ne hsT⟩
          t ⟨ht.1, ht.2.lt_of_ne htT⟩
    obtain ⟨u_T, hu_ext_lip⟩ := h_ext_lip u_m huv_lip_Ico.1
    obtain ⟨v_T, hv_ext_lip⟩ := h_ext_lip v_m huv_lip_Ico.2
    let u_ext : ℝ → H := fun t ↦ if t = T_max then u_T else u_m t
    let v_ext : ℝ → H := fun t ↦ if t = T_max then v_T else v_m t
    have hsol_half := isGenDISolutionOn_iff.mp
      (m.prop.2 (T_max / 2) (half_pos hT_max_pos) (h_ofReal_lt (half_lt_self hT_max_pos)))
    have hu_ext0 : u_ext 0 = u₀ := (ite_eq_right hT_max_pos.ne).trans hsol_half.2.1
    have hv_ext0 : v_ext 0 = v₀ := (ite_eq_right hT_max_pos.ne).trans hsol_half.2.2.1
    have hv_ext_int : IntervalIntegrable v_ext volume 0 T_max :=
      hv_ext_lip.continuousOn.intervalIntegrable_of_Icc hT_max_pos.le
    obtain ⟨a_ext, ha_ext_int, hv_ext_rep, ha_ext_deriv⟩ :=
      ODE.lipschitzOnWith_isAbsolutelyContinuousOn hT_max_pos.le hv_ext_lip
    have hu_ext_Ico : ∀ t ∈ Set.Ico 0 T_max, u_ext t = u₀ + ∫ s in (0 : ℝ)..t, v_ext s := by
      intro t ht
      set τ := max t (T_max / 2)
      have hτ : τ ∈ Set.Ioo 0 T_max := ⟨lt_of_lt_of_le (half_pos hT_max_pos) (le_max_right _ _),
        max_lt ht.2 (half_lt_self hT_max_pos)⟩
      rcases isGenDISolutionOn_iff.mp (m.prop.2 τ hτ.1 (h_ofReal_lt hτ.2)) with
        ⟨_, _, _, _, _, _, hrep_τ, _⟩
      have hv_eq : ∀ᵐ s ∂volume, s ∈ Set.uIoc 0 t → v_m s = v_ext s :=
        Filter.Eventually.of_forall fun s hs ↦ by
          rw [Set.uIoc_of_le ht.1] at hs; exact (ite_eq_right (hs.2.trans_lt ht.2).ne).symm
      change (if t = T_max then u_T else u_m t) = u₀ + ∫ s in (0 : ℝ)..t, v_ext s
      rw [ite_eq_right ht.2.ne]
      exact (hrep_τ t ⟨ht.1, le_max_left _ _⟩).1.trans
        (congrArg (u₀ + ·) (intervalIntegral.integral_congr_ae hv_eq))
    have hu_ext_rep : ∀ t ∈ Set.Icc 0 T_max, u_ext t = u₀ + ∫ s in (0 : ℝ)..t, v_ext s := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | hlt
      · have hprim := intervalIntegral.continuousOn_primitive_interval' hv_ext_int
          Set.left_mem_uIcc
        rw [Set.uIcc_of_le hT_max_pos.le] at hprim
        have hlim1 : Tendsto (fun k ↦ u_ext (t_seq k)) atTop (𝓝 (u_ext T_max)) :=
          (hu_ext_lip.continuousOn T_max ⟨hT_max_pos.le, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_seq_lim
              (Filter.Eventually.of_forall fun k ↦ ⟨(ht_seq_mem k).1.le, (ht_seq_mem k).2.le⟩))
        have hlim2 : Tendsto (fun k ↦ u₀ + ∫ s in (0 : ℝ)..(t_seq k), v_ext s) atTop
            (𝓝 (u₀ + ∫ s in (0 : ℝ)..T_max, v_ext s)) :=
          ((continuousOn_const.add hprim) T_max ⟨hT_max_pos.le, le_rfl⟩).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_seq_lim
              (Filter.Eventually.of_forall fun k ↦ ⟨(ht_seq_mem k).1.le, (ht_seq_mem k).2.le⟩))
        exact tendsto_nhds_unique hlim1 (hlim2.congr fun k ↦
          (hu_ext_Ico (t_seq k) ⟨(ht_seq_mem k).1.le, (ht_seq_mem k).2⟩).symm)
      · exact hu_ext_Ico t ⟨ht.1, hlt⟩
    have hae_k : ∀ k : ℕ, ∀ᵐ t : ℝ, t ∈ Set.Ioo 0 (t_seq k) →
        HasDerivAt v_m (a_ext t) t → a_ext t ∈ genSecondComp J α L_dir (u_ext t) (v_ext t) := by
      intro k
      rcases isGenDISolutionOn_iff.mp
          (m.prop.2 (t_seq k) (ht_seq_mem k).1 (h_ofReal_lt (ht_seq_mem k).2)) with
        ⟨_, _, _, a_k, _, _, _, hae_tk⟩
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae_tk] with t ht ht_Ioo hderiv_ext
      obtain ⟨hderiv_k, hmem_k⟩ := ht (Set.Ioo_subset_Icc_self ht_Ioo)
      have ha_eq : a_ext t = a_k t := hderiv_ext.unique hderiv_k
      simpa [u_ext, v_ext, (ht_Ioo.2.trans (ht_seq_mem k).2).ne, ha_eq] using hmem_k
    have hae_ext : ∀ᵐ t ∂volume.restrict (Set.Icc 0 T_max),
        HasDerivAt v_ext (a_ext t) t ∧
        a_ext t ∈ genSecondComp J α L_dir (u_ext t) (v_ext t) := by
      have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
      have hneT : ∀ᵐ t : ℝ, t ≠ T_max := by simp [ae_iff, measure_singleton]
      rw [ae_restrict_iff' measurableSet_Icc] at ha_ext_deriv ⊢
      filter_upwards [ha_ext_deriv, ae_all_iff.mpr hae_k, hne0, hneT]
        with t hdt hall ht0 htT ht_mem
      have hdt_ext : HasDerivAt v_ext (a_ext t) t := (hdt ht_mem).1
      have ht_Ioo : t ∈ Set.Ioo 0 T_max := ⟨ht_mem.1.lt_of_ne' ht0, ht_mem.2.lt_of_ne htT⟩
      obtain ⟨k, hk⟩ := (ht_seq_lim.eventually (Ioi_mem_nhds ht_Ioo.2)).exists
      have hdt_m : HasDerivAt v_m (a_ext t) t := hdt_ext.congr_of_eventuallyEq
        (Filter.mem_of_superset (Iio_mem_nhds ht_Ioo.2) fun s (hs : s < T_max) ↦
          (ite_eq_right hs.ne).symm)
      exact ⟨hdt_ext, hall k ⟨ht_Ioo.1, hk⟩ hdt_m⟩
    have hsol_Tmax : IsGenDISolutionOn J α L_dir u₀ v₀ T_max u_ext v_ext :=
      isGenDISolutionOn_iff.mpr ⟨hT_max_pos, hu_ext0, hv_ext0, a_ext, hv_ext_int, ha_ext_int,
        fun t ht ↦ ⟨hu_ext_rep t ht, hv_ext0 ▸ hv_ext_rep t ht⟩, hae_ext⟩
    obtain ⟨δ, hδ, u_loc, v_loc, hsol_loc⟩ :=
      exists_local_isGenDISolutionOn hcont α L_dir (u_ext T_max) (v_ext T_max)
    let s_cat : Sol := ⟨(ENNReal.ofReal (T_max + δ),
      fun t ↦ if t ≤ T_max then u_ext t else u_loc (t - T_max),
      fun t ↦ if t ≤ T_max then v_ext t else v_loc (t - T_max)),
      ENNReal.ofReal_pos.mpr (add_pos hT_max_pos hδ), fun τ hτ hlt ↦
        (hsol_Tmax.concat hsol_loc).mono hτ
          ((ENNReal.ofReal_lt_ofReal_iff (add_pos hT_max_pos hδ)).mp hlt).le⟩
    have hrel_m_cat : rel m s_cat := by
      refine ⟨hm_eq ▸ ENNReal.ofReal_le_ofReal (by linarith), fun t ht0 hlt ↦ ?_⟩
      have ht_lt : t < T_max := (ENNReal.ofReal_lt_ofReal_iff hT_max_pos).mp (hm_eq ▸ hlt)
      simp [u_ext, v_ext, ht_lt.le, ht_lt.ne, s_cat, u_m, v_m]
    have hle_real : T_max + δ ≤ T_max :=
      (ENNReal.ofReal_le_ofReal_iff hT_max_pos.le).mp (hm_eq ▸ (hm_max s_cat hrel_m_cat).1)
    linarith

/-- Linear growth and *a priori* Gronwall bound on any finite horizon `[0, T]` under global
Lipschitz continuity of the coordinate gradients. -/
theorem apriori_of_hasLipschitzGrad [Finite ι] [Nonempty ι] {L : ℝ} {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (α : ℝ) (L_dir : H →L[ℝ] H) (u₀ v₀ : H) :
    ∀ T > 0, ∃ R : ℝ, ∀ τ ∈ Set.Ioc 0 T, ∀ u v : ℝ → H,
      IsGenDISolutionOn J α L_dir u₀ v₀ τ u v → ∀ t ∈ Set.Icc 0 τ, ‖u t‖ ≤ R ∧ ‖v t‖ ≤ R := by
  have hlin : ∃ c > 0, ∀ p : WithLp 2 (H × H), ∀ q ∈ genSetValuedMap J α L_dir p,
      ‖q‖ ≤ c * (1 + ‖p‖) := by
    cases nonempty_fintype ι
    set g₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖gradient (fun y ↦ J y i) 0‖
    set M₀ : ℝ := max (1 + |α|) (max L g₀)
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set c : ℝ := Real.sqrt 2 * M₀
    have h1_le_sqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt one_le_two
    refine ⟨c, mul_pos (Real.sqrt_pos.mpr zero_lt_two) hM₀_pos, fun p q hq ↦ ?_⟩
    rw [mem_genSetValuedMap_iff, mem_genSecondComp_iff] at hq
    rcases hq with ⟨hq1, z, hz, hq2⟩
    obtain ⟨θ, hθ_mem, rfl⟩ := mem_gradHull_iff_simplex.mp (mem_argMinInner_iff.mp hz).1
    rcases mem_unitSimplex_iff.mp hθ_mem with ⟨hθ0, hθ1⟩
    set u := p.ofLp.1; set v := p.ofLp.2
    have hz_norm : ‖∑ i, θ i • gradient (fun y ↦ J y i) u‖ ≤ L * ‖u‖ + g₀ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖θ i • gradient (fun y ↦ J y i) u‖
          ≤ ∑ i, θ i * (L * ‖u‖ + g₀) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hθ0 i)]
            refine mul_le_mul_of_nonneg_left ?_ (hθ0 i)
            have hsub := (hLip i).lipschitz u 0; rw [sub_zero] at hsub
            have hg0_le : ‖gradient (fun y ↦ J y i) 0‖ ≤ g₀ :=
              Finset.le_sup' (fun j ↦ ‖gradient (fun y ↦ J y j) 0‖) (Finset.mem_univ i)
            linarith [norm_le_insert' (gradient (fun y ↦ J y i) u) (gradient (fun y ↦ J y i) 0)]
        _ = L * ‖u‖ + g₀ := by rw [← Finset.sum_mul, hθ1, one_mul]
    have hq2_norm : ‖q.ofLp.2‖ ≤ |α| * ‖v‖ + L * ‖u‖ + g₀ := by
      rw [← hq2, ← neg_add', norm_neg]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]; linarith
    have h1α_le : 1 + |α| ≤ M₀ := le_max_left _ _
    have hL_le : L ≤ M₀ := (le_max_left L g₀).trans (le_max_right _ _)
    have hg₀_le : g₀ ≤ M₀ := (le_max_right L g₀).trans (le_max_right _ _)
    calc ‖q‖ ≤ ‖q.ofLp.1‖ + ‖q.ofLp.2‖ := prodL2_norm_le_add_norm q
      _ ≤ ‖v‖ + (|α| * ‖v‖ + L * ‖u‖ + g₀) := by rw [hq1]; linarith
      _ = (1 + |α|) * ‖v‖ + L * ‖u‖ + g₀ * 1 := by ring
      _ ≤ M₀ * ‖v‖ + M₀ * ‖u‖ + M₀ * 1 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1α_le (norm_nonneg v))
            (mul_le_mul_of_nonneg_right hL_le (norm_nonneg u))) (by linarith)
      _ = M₀ * (1 + (‖u‖ + ‖v‖)) := by ring
      _ ≤ M₀ * (Real.sqrt 2 + Real.sqrt 2 * ‖p‖) := mul_le_mul_of_nonneg_left
          (add_le_add h1_le_sqrt2 (prodL2_add_norm_le_sqrt_two_mul_norm p)) hM₀_pos.le
      _ = c * (1 + ‖p‖) := by simp only [c]; ring
  obtain ⟨c, hc_pos, hlin⟩ := hlin
  let p₀ : WithLp 2 (H × H) := WithLp.toLp 2 (u₀, v₀)
  set A : ℝ := c * (1 + ‖p₀‖)
  have hA_pos : 0 < A := mul_pos hc_pos (by positivity)
  intro T _
  refine ⟨‖p₀‖ + (A / c) * Real.exp (c * T), fun τ hτ u v hsol t ht ↦ ?_⟩
  rcases isGenDISolutionOn_iff.mp hsol with ⟨hτ0, hu0, hv0, a, hv_int, ha_int, hrep, hae⟩
  let e : (H × H) ≃L[ℝ] WithLp 2 (H × H) := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm
  let i₁ : H →L[ℝ] WithLp 2 (H × H) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ H H)
  let i₂ : H →L[ℝ] WithLp 2 (H × H) :=
    e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ H H)
  let p : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (u s, v s)
  let w : ℝ → WithLp 2 (H × H) := fun s ↦ WithLp.toLp 2 (v s, a s)
  have hw_eq : w = fun s ↦ i₁ (v s) + i₂ (a s) := by
    ext s : 1; apply (WithLp.equiv 2 (H × H)).injective
    exact Prod.ext (add_zero (v s)).symm (zero_add (a s)).symm
  have hw_int : IntervalIntegrable w volume 0 τ := by
    rw [hw_eq]
    exact ⟨(i₁.integrable_comp hv_int.1).add (i₂.integrable_comp ha_int.1),
      (i₁.integrable_comp hv_int.2).add (i₂.integrable_comp ha_int.2)⟩
  have hp_rep : ∀ r ∈ Set.Icc 0 τ, p r = p₀ + ∫ s in (0 : ℝ)..r, w s := by
    intro r hr
    have hsub : Set.uIcc 0 r ⊆ Set.uIcc 0 τ :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hτ0.le])
    have hi₁ : IntervalIntegrable (fun s ↦ i₁ (v s)) volume 0 r :=
      ⟨i₁.integrable_comp (hv_int.mono_set hsub).1, i₁.integrable_comp (hv_int.mono_set hsub).2⟩
    have hi₂ : IntervalIntegrable (fun s ↦ i₂ (a s)) volume 0 r :=
      ⟨i₂.integrable_comp (ha_int.mono_set hsub).1, i₂.integrable_comp (ha_int.mono_set hsub).2⟩
    rw [hw_eq, intervalIntegral.integral_add hi₁ hi₂,
      i₁.intervalIntegral_comp_comm (hv_int.mono_set hsub),
      i₂.intervalIntegral_comp_comm (ha_int.mono_set hsub)]
    apply (WithLp.equiv 2 (H × H)).injective
    exact Prod.ext ((hrep r hr).1.trans (by simp [p₀, i₁, i₂, e]))
      ((hrep r hr).2.trans (by simp [p₀, i₁, i₂, e]))
  have hu_cont : ContinuousOn u (Set.Icc 0 τ) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hτ0.le
      ⟨v, hv_int, fun r hr ↦ hu0.symm ▸ (hrep r hr).1⟩
  have hv_cont : ContinuousOn v (Set.Icc 0 τ) :=
    ODE.IsAbsolutelyContinuousOn.continuousOn hτ0.le
      ⟨a, ha_int, fun r hr ↦ hv0.symm ▸ (hrep r hr).2⟩
  have hp_cont : ContinuousOn p (Set.Icc 0 τ) :=
    e.continuous.comp_continuousOn (hu_cont.prodMk hv_cont)
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min s τ)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc 0 τ := fun s ↦
    ⟨le_max_left _ _, max_le hτ.1.le (min_le_right _ _)⟩
  have hclamp_id : ∀ s ∈ Set.Icc 0 τ, clamp s = s := fun s hs ↦ by
    simp [clamp, min_eq_left hs.2, max_eq_right hs.1]
  let φ : ℝ → ℝ := fun s ↦ A + c * ‖p (clamp s) - p₀‖
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_const.mul
      ((hp_cont.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
        hclamp_mem).sub continuous_const).norm)
  let Ψ : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, φ s
  have hΨ_deriv : ∀ r : ℝ, HasDerivAt Ψ (φ r) r := fun r ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 r)
      (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hφ_cont.continuousAt
  have hp_sub_le_Ψ : ∀ r ∈ Set.Icc 0 τ, ‖p r - p₀‖ ≤ Ψ r := by
    intro r hr
    have hsub_r : Set.Ioc 0 r ⊆ Set.Icc 0 τ :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hr.2)
    have hw_int_r : IntegrableOn w (Set.Ioc 0 r) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mp
        (hw_int.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [Set.uIcc_of_le hτ.1.le])))
    have hae_w_le : ∀ᵐ s ∂volume, s ∈ Set.Ioc 0 r → ‖w s‖ ≤ φ s := by
      refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_r hae,
        ae_restrict_mem measurableSet_Ioc] with s hs hs_mem
      have h1 := hlin (p s) (w s) (mem_genSetValuedMap_iff.mpr ⟨rfl, hs.2⟩)
      dsimp [φ]; rw [hclamp_id s (hsub_r hs_mem)]
      nlinarith [hc_pos, norm_le_insert' (p s) p₀]
    have hpr_eq : p r - p₀ = ∫ s in Set.Ioc 0 r, w s := by
      rw [← intervalIntegral.integral_of_le hr.1, hp_rep r hr, add_sub_cancel_left]
    rw [hpr_eq]
    exact (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_ae_restrict hw_int_r.norm
        (hφ_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((ae_restrict_iff' measurableSet_Ioc).mpr hae_w_le)).trans_eq
        (intervalIntegral.integral_of_le hr.1).symm)
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (-c * r) * (Ψ r + A / c)
  have hΦ_deriv : ∀ r : ℝ, HasDerivAt Φ
      (Real.exp (-c * r) * (-c * (Ψ r + A / c) + φ r)) r := fun r ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * r) * (-c)) r := by
      simpa using ((hasDerivAt_id r).const_mul (-c)).exp
    convert hexp.mul ((hΨ_deriv r).add_const (A / c)) using 1; ring
  have hΦ_anti : AntitoneOn Φ (Set.Icc 0 τ) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
      (fun r _ ↦ (hΦ_deriv r).continuousAt.continuousWithinAt)
      (fun r _ ↦ (hΦ_deriv r).differentiableAt.differentiableWithinAt) fun r hr ↦ ?_
    rw [interior_Icc] at hr; rw [(hΦ_deriv r).deriv]
    have hr_Icc : r ∈ Set.Icc 0 τ := Set.Ioo_subset_Icc_self hr
    have hφ_le : φ r ≤ A + c * Ψ r := by
      dsimp [φ]; rw [hclamp_id r hr_Icc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (hp_sub_le_Ψ r hr_Icc) hc_pos.le) A
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (by linarith [mul_div_cancel₀ A hc_pos.ne'])
  have hΦ_le : Φ t ≤ A / c := (hΦ_anti ⟨le_rfl, hτ.1.le⟩ ht ht.1).trans_eq (by simp [Φ, Ψ])
  have hΨ_bound : Ψ t ≤ (A / c) * Real.exp (c * T) := by
    have hmul := mul_le_mul_of_nonneg_left hΦ_le (Real.exp_pos (c * t)).le
    have hexp_cancel : Real.exp (c * t) * (Real.exp (-c * t) * (Ψ t + A / c)) = Ψ t + A / c := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    rw [hexp_cancel, mul_comm (Real.exp (c * t))] at hmul
    have hexp_mono : Real.exp (c * t) ≤ Real.exp (c * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht.2.trans hτ.2) hc_pos.le)
    have hdiv_nn : 0 ≤ A / c := div_nonneg hA_pos.le hc_pos.le
    linarith [hdiv_nn, mul_le_mul_of_nonneg_left hexp_mono hdiv_nn]
  have hpt_le : ‖p t‖ ≤ ‖p₀‖ + (A / c) * Real.exp (c * T) := by
    linarith [norm_le_insert' (p t) p₀, hp_sub_le_Ψ t ht]
  exact ⟨(WithLp.norm_fst_le (x := p t)).trans hpt_le,
    (WithLp.norm_snd_le (x := p t)).trans hpt_le⟩

end ParameterizedInclusionInfra

/-! ### Section 3.1: Properties of `F(u, v)` and existence of solutions to `(DI)` -/

section SetValuedAndDI

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `imogSecondComp J α u v` is nonempty whenever `ι` is finite and nonempty. -/
theorem nonempty_imogSecondComp [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    (imogSecondComp J α u v).Nonempty :=
  imogSecondComp_eq_genSecondComp J α u v ▸
    nonempty_genSecondComp J α (ContinuousLinearMap.id ℝ H) u v

/-- `imogSecondComp J α u v` is convex. -/
theorem convex_imogSecondComp (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    Convex ℝ (imogSecondComp J α u v) :=
  imogSecondComp_eq_genSecondComp J α u v ▸
    convex_genSecondComp J α (ContinuousLinearMap.id ℝ H) u v

/-- `imogSecondComp J α u v` is compact when `ι` is finite. -/
theorem isCompact_imogSecondComp [Finite ι] (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    IsCompact (imogSecondComp J α u v) :=
  imogSecondComp_eq_genSecondComp J α u v ▸
    isCompact_genSecondComp J α (ContinuousLinearMap.id ℝ H) u v

/-- `imogSecondComp J α u v` is closed when `ι` is finite. -/
theorem isClosed_imogSecondComp [Finite ι] (J : H → ι → ℝ) (α : ℝ) (u v : H) :
    IsClosed (imogSecondComp J α u v) :=
  imogSecondComp_eq_genSecondComp J α u v ▸
    isClosed_genSecondComp J α (ContinuousLinearMap.id ℝ H) u v

/-- `imogSetValuedMap J α p` is nonempty whenever `ι` is finite and nonempty. -/
theorem nonempty_imogSetValuedMap [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (α : ℝ)
    (p : WithLp 2 (H × H)) : (imogSetValuedMap J α p).Nonempty :=
  imogSetValuedMap_eq_genSetValuedMap J α p ▸
    nonempty_genSetValuedMap J α (ContinuousLinearMap.id ℝ H) p

/-- `imogSetValuedMap J α p` is convex for every `p : WithLp 2 (H × H)`. -/
theorem convex_imogSetValuedMap (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    Convex ℝ (imogSetValuedMap J α p) :=
  imogSetValuedMap_eq_genSetValuedMap J α p ▸
    convex_genSetValuedMap J α (ContinuousLinearMap.id ℝ H) p

/-- `imogSetValuedMap J α p` is compact when `ι` is finite. -/
theorem isCompact_imogSetValuedMap [Finite ι] (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    IsCompact (imogSetValuedMap J α p) :=
  imogSetValuedMap_eq_genSetValuedMap J α p ▸
    isCompact_genSetValuedMap J α (ContinuousLinearMap.id ℝ H) p

/-- `imogSetValuedMap J α p` is closed when `ι` is finite. -/
theorem isClosed_imogSetValuedMap [Finite ι] (J : H → ι → ℝ) (α : ℝ) (p : WithLp 2 (H × H)) :
    IsClosed (imogSetValuedMap J α p) :=
  imogSetValuedMap_eq_genSetValuedMap J α p ▸
    isClosed_genSetValuedMap J α (ContinuousLinearMap.id ℝ H) p

/-- Upper semicontinuity of `imogSetValuedMap J α` at every state `p : WithLp 2 (H × H)` when
every coordinate gradient `∇J_i` is continuous. -/
theorem isUpperSemicontinuousSetValuedAt_imogSetValuedMap [Finite ι]
    {J : H → ι → ℝ} (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ)
    (p : WithLp 2 (H × H)) :
    Dynamics.IsUpperSemicontinuousSetValuedAt (imogSetValuedMap J α) p := by
  have heq : imogSetValuedMap J α = genSetValuedMap J α (ContinuousLinearMap.id ℝ H) := by
    ext q y; rw [imogSetValuedMap_eq_genSetValuedMap]
  exact heq ▸ isUpperSemicontinuousSetValuedAt_genSetValuedMap hcont α
    (ContinuousLinearMap.id ℝ H) p

/-- Upper semicontinuity of `imogSetValuedMap J α` under `HasBoundedSetLipschitzGrad J`. -/
theorem isUpperSemicontinuousSetValuedAt_imogSetValuedMap_of_hasBoundedSetLipschitzGrad
    [Finite ι] {J : H → ι → ℝ} (hJ : HasBoundedSetLipschitzGrad J) (α : ℝ)
    (p : WithLp 2 (H × H)) :
    Dynamics.IsUpperSemicontinuousSetValuedAt (imogSetValuedMap J α) p :=
  isUpperSemicontinuousSetValuedAt_imogSetValuedMap hJ.continuous_gradient α p

/-- Minimal-norm element formula for `imogSetValuedMap J α p`: projecting `0` onto `F(u, v)` yields
`(v, metricProj (imogSecondComp J α u v) 0)`. -/
theorem metricProj_imogSetValuedMap_zero [Finite ι] [Nonempty ι] (J : H → ι → ℝ) (α : ℝ)
    (p : WithLp 2 (H × H)) :
    Optimization.metricProj (imogSetValuedMap J α p) 0 =
      WithLp.toLp 2 (p.ofLp.2, Optimization.metricProj (imogSecondComp J α p.ofLp.1 p.ofLp.2) 0)
      := by
  rw [imogSetValuedMap_eq_genSetValuedMap, imogSecondComp_eq_genSecondComp]
  exact metricProj_genSetValuedMap_zero J α (ContinuousLinearMap.id ℝ H) p

/-- Local relative compactness of the minimal-norm selection
`q ↦ metricProj (imogSetValuedMap J α q) 0` on finite-dimensional real Hilbert spaces. -/
theorem isLocallyCompact_metricProj_imogSetValuedMap_of_finiteDimensional [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι] {J : H → ι → ℝ}
    (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ) (p : WithLp 2 (H × H)) :
    ∃ U ∈ 𝓝 p,
      IsCompact (closure ((fun q ↦ Optimization.metricProj (imogSetValuedMap J α q) 0) '' U)) := by
  have heq : imogSetValuedMap J α = genSetValuedMap J α (ContinuousLinearMap.id ℝ H) := by
    ext q y; rw [imogSetValuedMap_eq_genSetValuedMap]
  exact heq ▸ exists_nhds_isCompact_closure_metricProj_genSetValuedMap hcont α
    (ContinuousLinearMap.id ℝ H) p

/-- Nonautonomous `ODE.IsLocallyCompactMinNormSelectionOn` form of Proposition 3.4 on `Set.univ`. -/
theorem isLocallyCompactMinNormSelectionOn_imogSetValuedMap [FiniteDimensional ℝ H]
    [Finite ι] [Nonempty ι] {J : H → ι → ℝ}
    (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i))) (α : ℝ) :
    ODE.IsLocallyCompactMinNormSelectionOn
      (fun q : ℝ × WithLp 2 (H × H) ↦ imogSetValuedMap J α q.2) Set.univ := by
  have heq : (fun q : ℝ × WithLp 2 (H × H) ↦ imogSetValuedMap J α q.2) =
      fun q ↦ genSetValuedMap J α (ContinuousLinearMap.id ℝ H) q.2 := by
    ext q y; rw [imogSetValuedMap_eq_genSetValuedMap]
  exact heq ▸ isLocallyCompactMinNormSelectionOn_genSetValuedMap hcont α
    (ContinuousLinearMap.id ℝ H)

/-- Converse to Proposition 3.4: if the minimal-norm selection `q ↦ metricProj (F q) 0` maps some
neighborhood of a state `p` into a precompact set, then `H` must be finite-dimensional. -/
theorem finiteDimensional_of_isLocallyCompact_metricProj_imogSetValuedMap [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {p : WithLp 2 (H × H)}
    (hcomp : ∃ U ∈ 𝓝 p,
      IsCompact (closure ((fun q ↦ Optimization.metricProj (imogSetValuedMap J α q) 0) '' U))) :
    FiniteDimensional ℝ H := by
  obtain ⟨U, hU, hK⟩ := hcomp
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hU
  let π₁ : WithLp 2 (H × H) →L[ℝ] H :=
    (ContinuousLinearMap.fst ℝ H H).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ H H).toContinuousLinearMap
  let K₂ : Set H := (fun z : H ↦ z - p.ofLp.2) '' (π₁ ''
    closure ((fun q ↦ Optimization.metricProj (imogSetValuedMap J α q) 0) '' U))
  have hK₂ : IsCompact K₂ := (hK.image π₁.continuous).image (continuous_id.sub continuous_const)
  refine FiniteDimensional.of_isCompact_closedBall₀ (𝕜 := ℝ) (half_pos hρ)
    (hK₂.of_isClosed_subset Metric.isClosed_closedBall fun y hy ↦ ?_)
  have hy_le : ‖y‖ ≤ ρ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hy_lt : ‖y‖ < ρ := hy_le.trans_lt (half_lt_self hρ)
  let q : WithLp 2 (H × H) := WithLp.toLp 2 (p.ofLp.1, p.ofLp.2 + y)
  have hqp_norm : ‖q - p‖ = ‖y‖ := by
    have hsq : ‖q - p‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
      change ⟪p.ofLp.1 - p.ofLp.1, p.ofLp.1 - p.ofLp.1⟫_ℝ +
        ⟪p.ofLp.2 + y - p.ofLp.2, p.ofLp.2 + y - p.ofLp.2⟫_ℝ = ‖y‖ ^ 2
      rw [sub_self, inner_zero_left, zero_add, add_sub_cancel_left, real_inner_self_eq_norm_sq]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  have hqU : q ∈ U := hball (by rwa [Metric.mem_ball, dist_eq_norm, hqp_norm])
  refine ⟨p.ofLp.2 + y, ⟨Optimization.metricProj (imogSetValuedMap J α q) 0,
    subset_closure ⟨q, hqU, rfl⟩, ?_⟩, add_sub_cancel_left p.ofLp.2 y⟩
  rw [metricProj_imogSetValuedMap_zero]; rfl

/-- Aubin–Cellina local existence bridge on arbitrary real Hilbert spaces `X`: under open domain,
upper semicontinuity, nonempty closed convex values, and locally compact minimal-norm selections,
there exists an absolutely continuous local trajectory solving `x'(t) ∈ F(t, x(t))` a.e. -/
theorem exists_local_sol_hilbert_inclusion {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {Ω : Set (ℝ × X)} {x₀ : X} {F : ℝ × X → Set X}
    (hΩ : IsOpen Ω) (hx₀ : ((0 : ℝ), x₀) ∈ Ω)
    (husc : Dynamics.IsUpperSemicontinuousSetValuedOn F Ω)
    (hne : ∀ p ∈ Ω, (F p).Nonempty) (hcl : ∀ p ∈ Ω, IsClosed (F p))
    (hconv : ∀ p ∈ Ω, Convex ℝ (F p))
    (hcomp : ODE.IsLocallyCompactMinNormSelectionOn F Ω) :
    ∃ (T : ℝ) (x v : ℝ → X), 0 < T ∧ x 0 = x₀ ∧ ODE.IsAbsolutelyContinuousOn x 0 T ∧
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, (t, x t) ∈ Ω ∧ x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), HasDerivAt x (v t) t ∧ v t ∈ F (t, x t) := by
  obtain ⟨T, x, v, hT, hx0, hv_int, hrep, hae⟩ :=
    ODE.exists_local_sol_hilbert_inclusion hΩ hx₀ husc hne hcl hconv hcomp
  exact ⟨T, x, v, hT, hx0, ⟨v, hv_int, fun t ht ↦ hx0.symm ▸ (hrep t ht).2⟩, hv_int, hrep, hae⟩

/-- Local existence of Carathéodory solutions to `(DI)` on `[0, T]` (`T > 0`) in finite dimensions
whenever every coordinate gradient `∇J_i` is continuous. -/
theorem exists_local_isDISolutionOn_of_continuous_gradient [FiniteDimensional ℝ H] [Finite ι]
    [Nonempty ι] {J : H → ι → ℝ} (hcont : ∀ i, Continuous (gradient (fun y ↦ J y i)))
    (α : ℝ) (u₀ v₀ : H) :
    ∃ T > 0, ∃ u v : ℝ → H, IsDISolutionOn J α u₀ v₀ T u v := by
  obtain ⟨T, hT, u, v, hsol⟩ :=
    exists_local_isGenDISolutionOn hcont α (ContinuousLinearMap.id ℝ H) u₀ v₀
  exact ⟨T, hT, u, v, isDISolutionOn_iff_isGenDISolutionOn.mpr hsol⟩

/-- Local existence of solutions to `(DI)` in finite dimensions under global Lipschitz continuity
of the coordinate gradients. -/
theorem exists_local_isDISolutionOn [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι] {L : ℝ}
    {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (α : ℝ) (u₀ v₀ : H) :
    ∃ T > 0, ∃ u v : ℝ → H, IsDISolutionOn J α u₀ v₀ T u v :=
  exists_local_isDISolutionOn_of_continuous_gradient
    (hasBoundedSetLipschitzGrad_of_hasLipschitzGrad hLip).continuous_gradient α u₀ v₀

/-- Global existence of solutions to `(DI)` on `[0, +∞)` in finite dimensions under global
Lipschitz continuity of the coordinate gradients. -/
theorem exists_global_isDISolution [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι] {L : ℝ}
    {J : H → ι → ℝ}
    (hLip : ∀ i, TauCeti.HasLipschitzGrad L (fun y ↦ J y i) (gradient (fun y ↦ J y i)))
    (α : ℝ) (u₀ v₀ : H) :
    ∃ u v : ℝ → H, IsDISolution J α u₀ v₀ u v := by
  obtain ⟨u, v, hglob⟩ := exists_global_isGenDISolution_of_apriori
    (hasBoundedSetLipschitzGrad_of_hasLipschitzGrad hLip).continuous_gradient α
    (ContinuousLinearMap.id ℝ H) u₀ v₀
    (apriori_of_hasLipschitzGrad hLip α (ContinuousLinearMap.id ℝ H) u₀ v₀)
  exact ⟨u, v, isDISolution_iff.mpr
    fun T hT ↦ isDISolutionOn_iff_isGenDISolutionOn.mpr (hglob T hT)⟩

end SetValuedAndDI

end Papers.arxiv_2207_12707
