module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "On
   property-$\bm{(R_1)}$ and relative Chebyshev centers in Banach spaces-II", arXiv:2207.09623,
   https://arxiv.org/abs/2207.09623, DOI: https://doi.org/10.2989/16073606.2023.2229557.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.L1Predual.Lindenstrauss
public import Papers.arxiv_2207_09623.Defs

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.Compactness.Compact

/-!
# Compact Families, Lindenstrauss Spaces, and Subspace Unit Balls

Formalization of Section 2 of Syamantak Das and Tanmoy Paul, *On property-$(R_1)$ and relative
Chebyshev centers in Banach spaces-II* (`arXiv:2207.09623v1`), under standard Lean axioms using
Lindenstrauss's $L_1$-predual characterization
(`PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae`):

* `hasPropertyR1_compactSets_of_finiteSets` (Theorem 2.1, `\label{T16}`): lifting property-$(R_1)$
  from `ℱ(X)` to `𝒦(X)`.
* `hasStrongPropertyR1_compactSets_of_weakTopology` (Theorem 2.2, `\label{T11}`): lifting strong
  property-$(R_1)$ from `ℱ(X)` to `𝒦(X)` under a weaker topology with compact balls and lower
  semicontinuous norm.
* `hasStrongPropertyR1_compactSets_dual`, `hasStrongPropertyR1_compactSets_reflexive`
  (Corollary 2.3, `\label{C13}`): specializations to weak$^*$-closed convex sets in dual spaces
  and norm-closed convex sets in reflexive Banach spaces.
* `IsL1Predual.hasBallIntersectionProperty`, `IsL1Predual.compactCenterBalls_nonempty`: $n$-ball
  intersection and compact-center ball intersection for $L_1$-predual spaces (`main.tex:223`).
* `HasPropertyR1.hasPropertyP1`: property-$(R_1)$ implies property-$(P_1)$ (`main.tex:223`).
* `IsL1Predual.hasRestrictedCenterProperty_closedBall` (Theorem 2.5, `\label{T1}`),
  `IsL1Predual.hasPropertyP1_closedBall` (Theorem 2.6, `\label{T2}`),
  `IsL1Predual.hasPropertyR1_closedBall` (Remark 2.7(a)),
  `IsL1Predual.hausdorffDist_relChebyshevCenter_closedBall_le` (Remark 2.7(b)),
  `IsL1Predual.hasStrongPropertyR1_closedBall` (Theorem 2.8, `\label{T12}`), and their
  extensions to compact sets `𝒦(X)` from the abstract (`main.tex:84`):
  `IsL1Predual.hasRestrictedCenterProperty_closedBall_compactSets`,
  `IsL1Predual.hasPropertyP1_closedBall_compactSets`,
  `IsL1Predual.hasPropertyR1_closedBall_compactSets`,
  `IsL1Predual.hausdorffDist_relChebyshevCenter_closedBall_compactSets_le`,
  `IsL1Predual.hasStrongPropertyR1_closedBall_compactSets`.
* `HasStrongPropertyR1.hasPropertyP1_closedBall_of_subspace` (Theorem 2.9, `\label{T1}` L269):
  property-$(P_1)$ on the closed unit ball of a closed subspace admitting strong property-$(R_1)$.

## Formalization notes

None.
-/

public section

open Metric Set Bornology Filter Topology NormedSpace PaperLib.Analysis.Normed.L1Predual
open scoped BigOperators

namespace Papers.arxiv_2207_09623

section CompactExtensions

private lemma finiteSets_subset_closedBoundedSets {X : Type*} [NormedAddCommGroup X] :
    finiteSets X ⊆ closedBoundedSets X := fun _ hF ↦ ⟨hF.1, hF.2.isClosed, hF.2.isBounded⟩

private lemma compactSets_subset_closedBoundedSets {X : Type*} [NormedAddCommGroup X] :
    compactSets X ⊆ closedBoundedSets X := fun _ hK ↦ ⟨hK.1, hK.2.isClosed, hK.2.isBounded⟩

private lemma exists_finite_subset_hausdorffDist_lt {X : Type*} [NormedAddCommGroup X]
    {K : Set X} (hK : K ∈ compactSets X) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F ∈ finiteSets X, F ⊆ K ∧ hausdorffDist K F < δ := by
  obtain ⟨T, hTfin, hTcov⟩ :=
    Metric.totallyBounded_iff.mp hK.2.totallyBounded (δ / 3) (by positivity)
  let T₀ : Set X := {y ∈ T | (K ∩ ball y (δ / 3)).Nonempty}
  have _ : Finite T₀ := (hTfin.subset fun _ hy ↦ (mem_sep_iff.mp hy).1).to_subtype
  choose f hf using fun y : T₀ ↦ (mem_sep_iff.mp y.2).2
  have hFK : range f ⊆ K := by rintro _ ⟨y, rfl⟩; exact (hf y).1
  obtain ⟨x₀, hx₀⟩ := hK.1
  obtain ⟨y₀, hy₀T, hx₀y₀⟩ := mem_iUnion₂.mp (hTcov hx₀)
  refine ⟨range f, ⟨⟨f ⟨y₀, hy₀T, x₀, hx₀, hx₀y₀⟩, mem_range_self _⟩, finite_range f⟩, hFK, ?_⟩
  have hdist : hausdorffDist K (range f) ≤ 2 * (δ / 3) := by
    refine hausdorffDist_le_of_mem_dist (by positivity) (fun x hx ↦ ?_)
      fun z hz ↦ ⟨z, hFK hz, by rw [dist_self]; positivity⟩
    obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.mp (hTcov hx)
    have hfy : dist y (f ⟨y, hyT, x, hx, hxy⟩) < δ / 3 := by
      simpa only [dist_comm] using mem_ball.mp (hf ⟨y, hyT, x, hx, hxy⟩).2
    exact ⟨f ⟨y, hyT, x, hx, hxy⟩, mem_range_self _,
      ((dist_triangle x y _).trans_lt (add_lt_add (mem_ball.mp hxy) hfy)).le.trans (by linarith)⟩
  linarith

private lemma chebyshevRadius_mono_right {X : Type*} [SeminormedAddCommGroup X] (x : X)
    {F K : Set X} (hFne : F.Nonempty) (hKb : IsBounded K) (hFK : F ⊆ K) :
    chebyshevRadius x F ≤ chebyshevRadius x K :=
  (chebyshevRadius_le_iff hFne (hKb.subset hFK)).mpr fun _ hb ↦
    norm_sub_le_chebyshevRadius hKb (hFK hb)

/-- Theorem 2.1 (`\label{T16}`, `main.tex:181-183`): for `V ∈ 𝒞(X)` in a Banach space `X`, if
`(X, V, ℱ(X))` exhibits property-$(R_1)$, then `(X, V, 𝒦(X))` exhibits property-$(R_1)$. -/
theorem hasPropertyR1_compactSets_of_finiteSets {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {V : Set X} (_hV : V ∈ closedConvexSets X)
    (hR1 : HasPropertyR1 X V (finiteSets X)) : HasPropertyR1 X V (compactSets X) := by
  intro v hv K hK r₁ r₂ hr₁ hr₂ hle hinter ε hε
  obtain ⟨F, hF, hFK, hdist⟩ :=
    exists_finite_subset_hausdorffDist_lt hK (by linarith : 0 < ε / 3)
  have hvF : chebyshevRadius v F ≤ (r₁ + ε / 6) + r₂ := by
    linarith [chebyshevRadius_mono_right v hF.1 hK.2.isBounded hFK]
  obtain ⟨y, hyS, hyV⟩ := hinter
  obtain ⟨w, ⟨hwV, hwball⟩, hwS⟩ := hR1 v hv F hF (r₁ + ε / 6) r₂ (by linarith) hr₂ hvF
    ⟨y, (chebyshevRadius_mono_right y hF.1 hK.2.isBounded hFK).trans hyS, hyV⟩ (ε / 3) (by linarith)
  rw [mem_closedBall, dist_eq_norm] at hwball
  refine ⟨w, ⟨hwV, ?_⟩, ?_⟩
  · rw [mem_closedBall, dist_eq_norm]; linarith
  · rw [ballIntersectionSet_def] at hwS
    have hwS' : chebyshevRadius w F ≤ r₂ + ε / 3 := hwS
    change chebyshevRadius w K ≤ r₂ + ε
    linarith [chebyshevRadius_le_add_hausdorffDist w hK.1 hK.2.isBounded hF.1 hF.2.isBounded]

/-- Theorem 2.2 (`\label{T11}`, `main.tex:187-189`): for a Banach space `X` equipped with a
coarser topology `τ` in which every norm-closed ball `closedBall x r` is `τ`-closed and every
closed ball `closedBall (0 : X) R` is `τ`-compact, if `V ∈ 𝒞(X)` is `τ`-closed and `(X, V, ℱ(X))`
exhibits strong property-$(R_1)$, then `(X, V, 𝒦(X))` exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_compactSets_of_weakTopology {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] {τ : TopologicalSpace X}
    (_hτ_le : (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ τ)
    (hτ_compact : ∀ R : ℝ, @IsCompact X τ (closedBall (0 : X) R))
    (hτ_ball_closed : ∀ (x : X) (r : ℝ), @IsClosed X τ (closedBall x r))
    {V : Set X} (hV : V ∈ closedConvexSets X) (hV_τ : @IsClosed X τ V)
    (hSR1 : HasStrongPropertyR1 X V (finiteSets X)) :
    HasStrongPropertyR1 X V (compactSets X) := by
  refine (hasStrongPropertyR1_iff_exists_center hV compactSets_subset_closedBoundedSets).mpr ?_
  intro v hv K hK
  choose F hF hFK hFdist using fun n : ℕ ↦
    exists_finite_subset_hausdorffDist_lt hK (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  choose z hzC hznorm using fun n : ℕ ↦
    (hasStrongPropertyR1_iff_exists_center hV finiteSets_subset_closedBoundedSets).mp hSR1 v hv
      (F n) (hF n)
  let R : ℝ := ‖v‖ + chebyshevRadius v K
  have hzR : ∀ n : ℕ, z n ∈ closedBall (0 : X) R := fun n ↦ by
    rw [mem_closedBall, dist_zero_right]
    have _ := relChebyshevRadius_nonneg hV.1 (hF n).1 (hF n).2.isBounded
    have _ := chebyshevRadius_mono_right v (hF n).1 hK.2.isBounded (hFK n)
    have h1 := hznorm n
    have htri : ‖z n‖ ≤ ‖v‖ + ‖v - z n‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le v (v - z n)
    dsimp only [R]; linarith
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨z₀, -, hz₀_tend⟩ := @IsCompact.ultrafilter_le_nhds X τ _ (hτ_compact R) (𝒰.map z)
    (Filter.le_principal_iff.mpr (Filter.mem_map.mpr (Filter.Eventually.of_forall hzR)))
  have htend2 : Tendsto (fun n : ℕ ↦ 2 * hausdorffDist K (F n)) (𝒰 : Filter ℕ) (𝓝 0) := by
    have h1 := Tendsto.mono_left (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ hausdorffDist_nonneg)
      (fun n ↦ (hFdist n).le)) (Ultrafilter.of_le atTop)
    simpa only [mul_zero] using h1.const_mul 2
  have hz₀V : z₀ ∈ V :=
    hV_τ.mem_of_tendsto hz₀_tend (Filter.Eventually.of_forall fun n ↦ (hzC n).1)
  have hz₀_rad : chebyshevRadius z₀ K ≤ relChebyshevRadius V K := by
    refine (chebyshevRadius_le_iff hK.1 hK.2.isBounded).mpr fun b hb ↦
      le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), z n ∈ closedBall b (relChebyshevRadius V K + ε) := by
      filter_upwards [htend2.eventually (ge_mem_nhds hε)] with n _
      rw [mem_closedBall, dist_eq_norm]
      have h1 := norm_sub_le_chebyshevRadius (x := z n) hK.2.isBounded hb
      have h3 := chebyshevRadius_le_add_hausdorffDist (z n) hK.1 hK.2.isBounded
        (hF n).1 (hF n).2.isBounded
      have h4 := (hzC n).2
      have h5 := (abs_sub_le_iff.mp (abs_relChebyshevRadius_sub_le_hausdorffDist hV.1
        (hF n).1 (hF n).2.isBounded hK.1 hK.2.isBounded)).1
      rw [hausdorffDist_comm] at h5; linarith
    have hz₀_b := (hτ_ball_closed b (relChebyshevRadius V K + ε)).mem_of_tendsto hz₀_tend hev
    rwa [mem_closedBall, dist_eq_norm] at hz₀_b
  have hz₀C : z₀ ∈ relChebyshevCenter V K :=
    ⟨hz₀V, le_antisymm hz₀_rad (relChebyshevRadius_le_chebyshevRadius hK.1 hK.2.isBounded hz₀V)⟩
  have hvz₀_le : ‖v - z₀‖ ≤ chebyshevRadius v K - relChebyshevRadius V K := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let r := chebyshevRadius v K - relChebyshevRadius V K
    have hev : ∀ᶠ n in (𝒰 : Filter ℕ), z n ∈ closedBall v (r + ε) := by
      filter_upwards [htend2.eventually (ge_mem_nhds hε)] with n _
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      have h1 := hznorm n
      have h3 := (abs_sub_le_iff.mp (abs_chebyshevRadius_sub_le_hausdorffDist v
        (hF n).1 (hF n).2.isBounded hK.1 hK.2.isBounded)).1
      have h4 := (abs_sub_le_iff.mp (abs_relChebyshevRadius_sub_le_hausdorffDist hV.1
        hK.1 hK.2.isBounded (hF n).1 (hF n).2.isBounded)).1
      rw [hausdorffDist_comm] at h3; dsimp only [r]; linarith
    have hz₀_mem := (hτ_ball_closed v (r + ε)).mem_of_tendsto hz₀_tend hev
    rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at hz₀_mem
  refine ⟨z₀, hz₀C, le_antisymm ?_ (by linarith)⟩
  have hdiff := (abs_sub_le_iff.mp (abs_chebyshevRadius_sub_le v z₀ hK.1 hK.2.isBounded)).1
  rw [hz₀C.2] at hdiff; linarith

/-- Corollary 2.3(a) (`\label{C13}`, `main.tex:214-216`): if `V ∈ 𝒞(E*)` is weak$^*$-closed in the
strong dual `StrongDual ℝ E` of a normed space `E` and `(E*, V, ℱ(E*))` exhibits strong
property-$(R_1)$, then `(E*, V, 𝒦(E*))` exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_compactSets_dual {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {V : Set (StrongDual ℝ E)} (hV : V ∈ closedConvexSets (StrongDual ℝ E))
    (hV_wstar : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' V))
    (hSR1 : HasStrongPropertyR1 (StrongDual ℝ E) V (finiteSets (StrongDual ℝ E))) :
    HasStrongPropertyR1 (StrongDual ℝ E) V (compactSets (StrongDual ℝ E)) := by
  let _instN : NormedAddCommGroup (StrongDual ℝ E) :=
    { ContinuousLinearMap.toSeminormedAddCommGroup with
      eq_of_dist_eq_zero := fun {f g} h ↦ sub_eq_zero.mp <| ContinuousLinearMap.ext fun x ↦
        norm_le_zero_iff.mp <| (f - g).le_opNorm x |>.trans_eq <| by
          rw [← dist_eq_norm f g, h, zero_mul] }
  let τ : TopologicalSpace (StrongDual ℝ E) := instTopologicalSpaceWeakDual ℝ E
  exact @hasStrongPropertyR1_compactSets_of_weakTopology (StrongDual ℝ E) _instN inferInstance
    inferInstance τ NormedSpace.Dual.dual_norm_topology_le_weak_dual_topology
    (fun R ↦ WeakDual.isCompact_closedBall 0 R) WeakDual.isClosed_closedBall V hV hV_wstar hSR1

/-- Corollary 2.3(b) (`\label{C13}`, `main.tex:214-216`): if `X` is a reflexive Banach space
(`Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X)`), `V ∈ 𝒞(X)`, and `(X, V, ℱ(X))`
exhibits strong property-$(R_1)$, then `(X, V, 𝒦(X))` exhibits strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_compactSets_reflexive {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {V : Set X} (hV : V ∈ closedConvexSets X) (hSR1 : HasStrongPropertyR1 X V (finiteSets X)) :
    HasStrongPropertyR1 X V (compactSets X) := by
  let e : X ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) :=
    LinearIsometryEquiv.ofSurjective (inclusionInDoubleDualLi ℝ) hX
  have hV' : e '' V ∈ closedConvexSets (StrongDual ℝ (StrongDual ℝ X)) :=
    ⟨hV.1.image e, e.toHomeomorph.isClosed_image.mpr hV.2.1,
      hV.2.2.linear_image e.toLinearEquiv.toLinearMap⟩
  have hV_wstar :
      IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := StrongDual ℝ X)) ⁻¹' (e '' V)) := by
    have hsurjW : Function.Surjective (inclusionInDoubleDualWeak ℝ X) := fun ψ ↦ by
      obtain ⟨x, hx⟩ := hX (WeakDual.toStrongDual ψ)
      exact ⟨toWeakSpace ℝ X x, DFunLike.ext _ _ fun f ↦ DFunLike.congr_fun hx f⟩
    have hcl_emb : IsClosedEmbedding (inclusionInDoubleDualWeak ℝ X) :=
      ⟨isEmbedding_inclusionInDoubleDualWeak ℝ X, by rw [hsurjW.range_eq]; exact isClosed_univ⟩
    have hweakV : IsClosed (toWeakSpace ℝ X '' V) := by
      rw [← closure_eq_iff_isClosed]
      exact (hV.2.2.toWeakSpace_closure ℝ).symm.trans (congrArg _ hV.2.1.closure_eq)
    have himg : WeakDual.toStrongDual ⁻¹' (e '' V) =
        inclusionInDoubleDualWeak ℝ X '' (toWeakSpace ℝ X '' V) := by
      ext ψ; simp only [mem_preimage, mem_image]; constructor
      · rintro ⟨x, hxV, hxe⟩
        exact ⟨toWeakSpace ℝ X x, ⟨x, hxV, rfl⟩,
          DFunLike.ext _ _ fun f ↦ DFunLike.congr_fun hxe f⟩
      · rintro ⟨_, ⟨x, hxV, rfl⟩, hxψ⟩
        exact ⟨x, hxV, ContinuousLinearMap.ext fun f ↦ DFunLike.congr_fun hxψ f⟩
    rw [himg]; exact hcl_emb.isClosedMap _ hweakV
  have hfin_img : (fun F ↦ e '' F) '' finiteSets X =
      finiteSets (StrongDual ℝ (StrongDual ℝ X)) :=
    Subset.antisymm (by rintro _ ⟨F, ⟨h1, h2⟩, rfl⟩; exact ⟨h1.image e, h2.image e⟩)
      fun F' ⟨h1, h2⟩ ↦ ⟨e.symm '' F', ⟨h1.image e.symm, h2.image e.symm⟩, by
        ext x; simp⟩
  have hcomp_img : (fun K ↦ e '' K) '' compactSets X =
      compactSets (StrongDual ℝ (StrongDual ℝ X)) :=
    Subset.antisymm (by
        rintro _ ⟨K, ⟨h1, h2⟩, rfl⟩; exact ⟨h1.image e, e.toHomeomorph.isCompact_image.mpr h2⟩)
      fun K' ⟨h1, h2⟩ ↦ ⟨e.symm '' K',
        ⟨h1.image e.symm, e.symm.toHomeomorph.isCompact_image.mpr h2⟩, by
          ext x; simp⟩
  have hSR1' := (hasStrongPropertyR1_iff_linearIsometryEquiv
    (Y := StrongDual ℝ (StrongDual ℝ X)) e V (finiteSets X)).mp hSR1
  rw [hfin_img] at hSR1'
  have hSR1K' := hasStrongPropertyR1_compactSets_dual hV' hV_wstar hSR1'
  rw [← hcomp_img] at hSR1K'
  exact (hasStrongPropertyR1_iff_linearIsometryEquiv
    (Y := StrongDual ℝ (StrongDual ℝ X)) e V (compactSets X)).mpr hSR1K'

/-- Property-$(R_1)$ implies property-$(P_1)$ (`main.tex:223`). -/
theorem HasPropertyR1.hasPropertyP1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {V : Set X} (hV : V ∈ closedConvexSets X) {ℱ : Set (Set X)}
    (hℱ : ℱ ⊆ closedBoundedSets X) (hR1 : HasPropertyR1 X V ℱ) :
    HasPropertyP1 X V ℱ := by
  intro F hF ε hε
  refine ⟨ε / 2, half_pos hε, fun v hv ↦ ?_⟩
  have hCne : (relChebyshevCenter V F).Nonempty := hR1.hasRestrictedCenterProperty hV hℱ F hF
  have hinf_eq := (hasPropertyR1_iff_infDist hV hℱ).mp hR1 v hv.1 F hF
  have hinf_lt : infDist v (relChebyshevCenter V F) < ε := by
    have hv_le : chebyshevRadius v F ≤ relChebyshevRadius V F + ε / 2 := hv.2
    linarith
  obtain ⟨z, hzC, hvz⟩ := (infDist_lt_iff hCne).mp hinf_lt
  refine ⟨z, hzC, v - z, mem_closedBall_zero_iff.mpr ?_, by abel_nf⟩
  simpa only [dist_eq_norm] using hvz.le

end CompactExtensions

section LindenstraussBallIntersection

private lemma closedBall_pair_of_dist_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y : X} {rx ry : ℝ} (hrx : 0 ≤ rx) (hry : 0 ≤ ry) (hdist : ‖x - y‖ ≤ rx + ry) :
    (closedBall x rx ∩ closedBall y ry).Nonempty := by
  by_cases hsum : rx + ry = 0
  · have hxy : x = y := sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
    subst hxy; exact ⟨x, mem_closedBall_self hrx, mem_closedBall_self hry⟩
  · have hpos : 0 < rx + ry := lt_of_le_of_ne (by linarith) (Ne.symm hsum)
    let t : ℝ := rx / (rx + ry)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1t : 1 - t = ry / (rx + ry) := by dsimp only [t]; field_simp [hpos.ne']; ring
    refine ⟨(1 - t) • x + t • y, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, show (1 - t) • x + t • y - x = t • (y - x) by module,
        norm_smul, Real.norm_of_nonneg ht0, norm_sub_rev]
      exact (mul_le_mul_of_nonneg_left hdist ht0).trans_eq (div_mul_cancel₀ _ hpos.ne')
    · rw [mem_closedBall, dist_eq_norm, show (1 - t) • x + t • y - y = (1 - t) • (x - y) by module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
      exact (mul_le_mul_of_nonneg_left hdist (sub_nonneg.mpr ht1)).trans_eq
        (by rw [h1t, div_mul_cancel₀ _ hpos.ne'])

private lemma closedBall_snoc_pairwise {X : Type*} [NormedAddCommGroup X]
    {n : ℕ} {x : Fin n → X} {r : Fin n → ℝ}
    (hpair : ∀ i j, i ≠ j → (closedBall (x i) (r i) ∩ closedBall (x j) (r j)).Nonempty)
    {x₀ : X} {r₀ : ℝ} (hx₀ : ∀ i, (closedBall x₀ r₀ ∩ closedBall (x i) (r i)).Nonempty) :
    ∀ i j : Fin (n + 1), i ≠ j →
      (closedBall (Fin.snoc (α := fun _ ↦ X) x x₀ i) (Fin.snoc (α := fun _ ↦ ℝ) r r₀ i) ∩
        closedBall (Fin.snoc (α := fun _ ↦ X) x x₀ j)
          (Fin.snoc (α := fun _ ↦ ℝ) r r₀ j)).Nonempty :=
  Fin.lastCases (Fin.lastCases (fun h ↦ absurd rfl h) fun j _ ↦ by
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hx₀ j)
    fun i ↦ Fin.lastCases (fun _ ↦ by
      rw [inter_comm]; simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hx₀ i)
      fun j hij ↦ by
        simpa only [Fin.snoc_castSucc] using hpair i j (fun h ↦ hij (congrArg Fin.castSucc h))

private lemma extend_leftInverse_from_finiteSpan {X L : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L]
    (hX : IsL1Predual X) (ι : X →ₗᵢ[ℝ] L) {S : Set X} (hS : S.Finite)
    (Φ : L) {M δ : ℝ} (hM : 0 < M) (hδ : 0 < δ) :
    ∃ u : X, ∀ b ∈ S, ‖Φ - ι b‖ ≤ M → ‖u - b‖ ≤ ‖Φ - ι b‖ + δ := by
  let Y₀ : Submodule ℝ L := Submodule.span ℝ (ι '' S)
  let Z₀ : Submodule ℝ L := Submodule.span ℝ (insert Φ (ι '' S))
  have hY₀_le_Z₀ : Y₀ ≤ Z₀ := Submodule.span_mono (subset_insert Φ _)
  have _ : FiniteDimensional ℝ Z₀ := FiniteDimensional.span_of_finite ℝ ((hS.image ι).insert Φ)
  have _ : FiniteDimensional ℝ Y₀ := Submodule.finiteDimensional_of_le hY₀_le_Z₀
  have _ : CompleteSpace Y₀ := FiniteDimensional.completeSpace ℝ Y₀
  have _ : CompleteSpace Z₀ := FiniteDimensional.completeSpace ℝ Z₀
  let e : X ≃ₗ[ℝ] LinearMap.range ι.toLinearMap := LinearEquiv.ofInjective ι.toLinearMap ι.injective
  have hsub : Y₀ ≤ LinearMap.range ι.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩)
  let T_lin : Y₀ →ₗ[ℝ] X := e.symm.toLinearMap ∘ₗ Submodule.inclusion hsub
  have hT_eq : ∀ w : Y₀, ι (T_lin w) = (w : L) := fun w ↦
    congrArg Subtype.val (e.apply_symm_apply ⟨(w : L), hsub w.2⟩)
  have hT_norm : ∀ w : Y₀, ‖T_lin w‖ ≤ 1 * ‖w‖ := fun w ↦ by
    rw [one_mul, ← ι.norm_map (T_lin w), hT_eq w]; rfl
  let T₀ : Y₀ →L[ℝ] X := T_lin.mkContinuous 1 hT_norm
  have hT₀_norm : ‖T₀‖ ≤ 1 := LinearMap.mkContinuous_norm_le T_lin zero_le_one hT_norm
  let incl : Y₀ →ₗᵢ[ℝ] Z₀ := ⟨Submodule.inclusion hY₀_le_Z₀, fun _ ↦ rfl⟩
  obtain ⟨T_hat, -, hT_ext, hT_norm⟩ := hX.hasCompactOperatorExtension Y₀ Z₀ incl T₀
    (isCompactOperator_of_finiteDimensional T₀) (δ / M) (div_pos hδ hM)
  let Φ' : Z₀ := ⟨Φ, Submodule.subset_span (mem_insert Φ _)⟩
  refine ⟨T_hat Φ', fun b hbS hΦb ↦ ?_⟩
  let b' : Y₀ := ⟨ι b, Submodule.subset_span ⟨b, hbS, rfl⟩⟩
  have hTb : T_hat (incl b') = b :=
    (DFunLike.congr_fun hT_ext b').trans (ι.injective (hT_eq b'))
  calc ‖T_hat Φ' - b‖ = ‖T_hat (Φ' - incl b')‖ := by rw [← hTb, ← map_sub]
    _ ≤ ‖T_hat‖ * ‖Φ - ι b‖ := T_hat.le_opNorm _
    _ ≤ ((1 + δ / M) * 1) * ‖Φ - ι b‖ :=
        mul_le_mul (hT_norm.trans (mul_le_mul_of_nonneg_left hT₀_norm (by positivity)))
          le_rfl (norm_nonneg _) (by positivity)
    _ = ‖Φ - ι b‖ + (δ / M) * ‖Φ - ι b‖ := by ring
    _ ≤ ‖Φ - ι b‖ + (δ / M) * M := by gcongr
    _ = ‖Φ - ι b‖ + δ := by rw [div_mul_cancel₀ _ hM.ne']

private lemma exists_limit_of_approx_step {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {ι : Type*} (c : ι → E) (R : ι → ℝ)
    (h₀ : ∃ u₀ : E, ∀ i, ‖u₀ - c i‖ ≤ R i + (1 / 2 : ℝ) ^ 0)
    (hstep : ∀ (k : ℕ) (u : E), (∀ i, ‖u - c i‖ ≤ R i + (1 / 2 : ℝ) ^ k) →
      ∃ u' : E, (∀ i, ‖u' - c i‖ ≤ R i + (1 / 2 : ℝ) ^ (k + 1)) ∧ ‖u' - u‖ ≤ 2 * (1 / 2 : ℝ) ^ k) :
    ∃ z : E, ∀ i, z ∈ closedBall (c i) (R i) := by
  let P (k : ℕ) := {u : E // ∀ i, ‖u - c i‖ ≤ R i + (1 / 2 : ℝ) ^ k}
  choose next hnext_mem hnext_dist using fun k (p : P k) ↦ hstep k p.1 p.2
  let seq : ∀ k : ℕ, P k := Nat.rec ⟨h₀.choose, h₀.choose_spec⟩ fun k p ↦ ⟨next k p, hnext_mem k p⟩
  have hcauchy : CauchySeq (fun k ↦ (seq k).1) := by
    refine cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) fun k ↦ ?_
    rw [dist_eq_norm, norm_sub_rev]; exact hnext_dist k (seq k)
  obtain ⟨z, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨z, fun i ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm]
  have hrhs : Tendsto (fun k : ℕ ↦ R i + (1 / 2 : ℝ) ^ k) atTop (𝓝 (R i)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := R i)).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  exact le_of_tendsto_of_tendsto' (hz_lim.sub_const (c i)).norm hrhs fun k ↦ (seq k).2 i

/-- For an $L_1$-predual Banach space `X` (`IsL1Predual X`), every finite family of pairwise
intersecting closed balls in `X` has nonempty intersection (`main.tex:223`, Lindenstrauss
Theorem 6.1). -/
theorem IsL1Predual.hasBallIntersectionProperty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) (n : ℕ) :
    HasBallIntersectionProperty X n := by
  have happrox : ∀ (k : ℕ) (y : Fin k → X) (s : Fin k → ℝ), (∀ i : Fin k, 0 ≤ s i) →
      (∀ i j : Fin k, i ≠ j → (closedBall (y i) (s i) ∩ closedBall (y j) (s j)).Nonempty) →
      ∀ δ : ℝ, 0 < δ → ∃ u : X, ∀ i : Fin k, ‖u - y i‖ ≤ s i + δ := by
    intro k y s hs hpair δ hδ
    let ι := evalLpInftyLi X
    have hpairL : ∀ i j : Fin k, i ≠ j →
        (closedBall (ι (y i)) (s i) ∩ closedBall (ι (y j)) (s j)).Nonempty := by
      intro i j hij; obtain ⟨w, hwi, hwj⟩ := hpair i j hij
      refine ⟨ι w, ?_, ?_⟩ <;>
        · rw [mem_closedBall, dist_eq_norm, ← map_sub, ι.norm_map, ← dist_eq_norm]
          exact mem_closedBall.mp (by assumption)
    obtain ⟨z₀, hz₀⟩ := lp_hasBallIntersectionProperty_top _ k (fun i ↦ ι (y i)) s hs hpairL
    let M : ℝ := (∑ i : Fin k, s i) + 1
    have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ ↦ hs i) zero_lt_one
    obtain ⟨u, hu⟩ := extend_leftInverse_from_finiteSpan hX ι (finite_range y) z₀ hM_pos hδ
    refine ⟨u, fun i ↦ ?_⟩
    have hzi : ‖z₀ - ι (y i)‖ ≤ s i := by
      simpa only [mem_closedBall, dist_eq_norm] using mem_iInter.mp hz₀ i
    have hsM : s i ≤ M := by
      have h1 := Finset.single_le_sum (fun j _ ↦ hs j) (Finset.mem_univ i)
      dsimp only [M]; linarith
    exact (hu (y i) (mem_range_self i) (hzi.trans hsM)).trans (add_le_add_left hzi _)
  intro x r hr hpair
  obtain ⟨z, hz⟩ := exists_limit_of_approx_step x r
    (by simpa only [pow_zero] using happrox n x r hr hpair 1 zero_lt_one)
    fun k u hu ↦ by
      have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hk1_pos : 0 < (1 / 2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
      let y : Fin (n + 1) → X := Fin.snoc (α := fun _ ↦ X) x u
      let s : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) r ((1 / 2 : ℝ) ^ k)
      have hs : ∀ i : Fin (n + 1), 0 ≤ s i :=
        Fin.lastCases (by simpa only [s, Fin.snoc_last] using hk_nn)
          fun j ↦ by simpa only [s, Fin.snoc_castSucc] using hr j
      have hpair' := closedBall_snoc_pairwise hpair fun j ↦
        closedBall_pair_of_dist_le hk_nn (hr j) (by linarith [hu j])
      obtain ⟨u', hu'⟩ := happrox (n + 1) y s hs hpair' ((1 / 2 : ℝ) ^ (k + 1)) hk1_pos
      have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      exact ⟨u', fun i ↦ by simpa only [y, s, Fin.snoc_castSucc] using hu' i.castSucc,
        by have hlast := hu' (Fin.last n); simp only [y, s, Fin.snoc_last] at hlast; linarith⟩
  exact ⟨z, mem_iInter.mpr hz⟩

/-- For an $L_1$-predual Banach space `E` (`IsL1Predual E`), any family of pairwise intersecting
closed balls consisting of balls of equal radius `r ≥ 0` centered at a compact set `C` together
with finitely many closed balls `closedBall (a i) (ρ i)` (`i : Fin m`, `ρ i ≥ 0`) has nonempty
intersection. -/
theorem IsL1Predual.compactCenterBalls_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (hE : IsL1Predual E)
    {C : Set E} (hC : IsCompact C) {r : ℝ} (hr : 0 ≤ r)
    {m : ℕ} (a : Fin m → E) (ρ : Fin m → ℝ) (hρ : ∀ i : Fin m, 0 ≤ ρ i)
    (hCC : ∀ c₁ ∈ C, ∀ c₂ ∈ C, (closedBall c₁ r ∩ closedBall c₂ r).Nonempty)
    (hCa : ∀ c ∈ C, ∀ i : Fin m, (closedBall c r ∩ closedBall (a i) (ρ i)).Nonempty)
    (haa : ∀ i j : Fin m, i ≠ j → (closedBall (a i) (ρ i) ∩ closedBall (a j) (ρ j)).Nonempty) :
    ((⋂ c ∈ C, closedBall c r) ∩ ⋂ i : Fin m, closedBall (a i) (ρ i)).Nonempty := by
  have hballE := IsL1Predual.hasBallIntersectionProperty hE
  rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · simpa using hballE m a ρ hρ haa
  let J : E →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) := inclusionInDoubleDualLi ℝ
  have happrox : ∀ (m' : ℕ) (a' : Fin m' → E) (ρ' : Fin m' → ℝ), (∀ i, 0 ≤ ρ' i) →
      (∀ c ∈ C, ∀ i, (closedBall c r ∩ closedBall (a' i) (ρ' i)).Nonempty) →
      (∀ i j, i ≠ j → (closedBall (a' i) (ρ' i) ∩ closedBall (a' j) (ρ' j)).Nonempty) →
      ∀ δ : ℝ, 0 < δ →
        ∃ u : E, (∀ c ∈ C, ‖u - c‖ ≤ r + δ) ∧ (∀ i, ‖u - a' i‖ ≤ ρ' i + δ) := by
    intro m' a' ρ' hρ' hCa' haa' δ hδ
    classical
    let W_C : E → Set (WeakDual ℝ (StrongDual ℝ E)) :=
      fun c ↦ WeakDual.toStrongDual ⁻¹' closedBall (J c) r
    let F_idx : C ⊕ Fin m' → Set (WeakDual ℝ (StrongDual ℝ E)) :=
      Sum.elim (fun c : C ↦ W_C c.1) fun i ↦ WeakDual.toStrongDual ⁻¹' closedBall (J (a' i)) (ρ' i)
    have hF_closed : ∀ idx : C ⊕ Fin m', IsClosed (F_idx idx) := Sum.rec
      (fun c ↦ WeakDual.isClosed_closedBall (J c.1) r)
      (fun i ↦ WeakDual.isClosed_closedBall (J (a' i)) (ρ' i))
    have hfip : ∀ t : Finset (C ⊕ Fin m'), (W_C c₀ ∩ ⋂ idx ∈ t, F_idx idx).Nonempty := by
      intro t
      let s : Finset (C ⊕ Fin m') := insert (Sum.inl ⟨c₀, hc₀⟩) t
      let e : Fin s.card ≃ s := s.equivFin.symm
      let x : Fin s.card → E := fun j ↦ Sum.elim Subtype.val a' (e j).1
      let rad : Fin s.card → ℝ := fun j ↦ Sum.elim (fun _ ↦ r) ρ' (e j).1
      have hrad : ∀ j, 0 ≤ rad j := fun j ↦ by
        dsimp only [rad]; rcases (e j).1 with c | i <;> simp [hr, hρ']
      have hpair_p : ∀ j₁ j₂ : Fin s.card, j₁ ≠ j₂ →
          (closedBall (x j₁) (rad j₁) ∩ closedBall (x j₂) (rad j₂)).Nonempty := by
        intro j₁ j₂ _; dsimp only [x, rad]
        rcases (e j₁).1 with c₁ | i₁ <;> rcases (e j₂).1 with c₂ | i₂
        · exact hCC c₁.1 c₁.2 c₂.1 c₂.2
        · exact hCa' c₁.1 c₁.2 i₂
        · rw [inter_comm]; exact hCa' c₂.1 c₂.2 i₁
        · by_cases hi : i₁ = i₂
          · subst hi; exact ⟨a' i₁, mem_closedBall_self (hρ' i₁), mem_closedBall_self (hρ' i₁)⟩
          · exact haa' i₁ i₂ hi
      obtain ⟨w, hw⟩ := hballE s.card x rad hrad hpair_p
      have hmem_J : ∀ (idx : C ⊕ Fin m') (hidx : idx ∈ s),
          StrongDual.toWeakDual (J w) ∈ F_idx idx := by
        intro idx hidx
        have hwj := mem_iInter.mp hw (s.equivFin ⟨idx, hidx⟩)
        simp only [x, rad, e, Equiv.symm_apply_apply] at hwj
        rcases idx with c | i
        · change dist (J w) (J c.1) ≤ r
          rw [dist_eq_norm, ← map_sub, J.norm_map, ← dist_eq_norm]
          exact mem_closedBall.mp hwj
        · change dist (J w) (J (a' i)) ≤ ρ' i
          rw [dist_eq_norm, ← map_sub, J.norm_map, ← dist_eq_norm]
          exact mem_closedBall.mp hwj
      exact ⟨StrongDual.toWeakDual (J w),
        hmem_J (Sum.inl ⟨c₀, hc₀⟩) (Finset.mem_insert_self _ _),
        mem_iInter₂.mpr fun idx hidx ↦ hmem_J idx (Finset.mem_insert_of_mem hidx)⟩
    obtain ⟨ψ, -, hψ_all⟩ :=
      (WeakDual.isCompact_closedBall (J c₀) r).inter_iInter_nonempty F_idx hF_closed hfip
    let Φ : StrongDual ℝ (StrongDual ℝ E) := WeakDual.toStrongDual ψ
    have hΦ_C : ∀ c ∈ C, ‖Φ - J c‖ ≤ r := fun c hc ↦ by
      have h1 := mem_iInter.mp hψ_all (Sum.inl ⟨c, hc⟩)
      simpa only [Φ, F_idx, W_C, Sum.elim_inl, mem_preimage, mem_closedBall, dist_eq_norm] using h1
    have hΦ_a' : ∀ i : Fin m', ‖Φ - J (a' i)‖ ≤ ρ' i := fun i ↦ by
      have h1 := mem_iInter.mp hψ_all (Sum.inr i)
      simpa only [Φ, F_idx, Sum.elim_inr, mem_preimage, mem_closedBall, dist_eq_norm] using h1
    let δ₁ := (min δ 3) / 3
    obtain ⟨T, hTfin, hTcov⟩ := Metric.totallyBounded_iff.mp hC.totallyBounded δ₁ (by positivity)
    let M : ℝ := r + (∑ i : Fin m', ρ' i) + 1
    have hsum_nn : 0 ≤ ∑ i : Fin m', ρ' i := Finset.sum_nonneg fun i _ ↦ hρ' i
    have hM_pos : 0 < M := show 0 < r + (∑ i : Fin m', ρ' i) + 1 by linarith
    obtain ⟨u, hu⟩ := extend_leftInverse_from_finiteSpan hE J (hTfin.union (finite_range a')) Φ
      hM_pos (by positivity : 0 < δ₁)
    have hδ'_le : δ₁ * 3 ≤ δ := by
      have : min δ 3 ≤ δ := min_le_left δ 3
      exact show (min δ 3 / 3) * 3 ≤ δ by linarith
    refine ⟨u, fun c hc ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨y, hyT, hcy⟩ := mem_iUnion₂.mp (hTcov hc)
      rw [mem_ball, dist_eq_norm] at hcy
      have hΦy : ‖Φ - J y‖ ≤ r + δ₁ := by
        calc ‖Φ - J y‖ ≤ ‖Φ - J c‖ + ‖J c - J y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖Φ - J c‖ + ‖c - y‖ := by rw [← map_sub, J.norm_map]
          _ ≤ r + δ₁ := add_le_add (hΦ_C c hc) hcy.le
      have hδ₁_le : δ₁ ≤ 1 := by
        have : min δ 3 ≤ 3 := min_le_right _ _
        exact show min δ 3 / 3 ≤ 1 by linarith
      have hΦyM : ‖Φ - J y‖ ≤ M := show ‖Φ - J y‖ ≤ r + (∑ i : Fin m', ρ' i) + 1 by linarith
      have huy := hu y (Or.inl hyT) hΦyM
      calc ‖u - c‖ ≤ ‖u - y‖ + ‖y - c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖u - y‖ + ‖c - y‖ := by rw [norm_sub_rev y c]
        _ ≤ (r + δ₁ + δ₁) + δ₁ := add_le_add (huy.trans (add_le_add_left hΦy _)) hcy.le
        _ ≤ r + δ := by linarith
    · have hρM : ρ' i ≤ M := by
        have h1 := Finset.single_le_sum (fun j _ ↦ hρ' j) (Finset.mem_univ i)
        exact show ρ' i ≤ r + (∑ j : Fin m', ρ' j) + 1 by linarith
      have hua := hu (a' i) (Or.inr (mem_range_self i)) ((hΦ_a' i).trans hρM)
      linarith [hΦ_a' i]
  let cent : C ⊕ Fin m → E := Sum.elim Subtype.val a
  let rad : C ⊕ Fin m → ℝ := Sum.elim (fun _ ↦ r) ρ
  obtain ⟨u₀, hu₀C, hu₀a⟩ := happrox m a ρ hρ hCa haa 1 zero_lt_one
  obtain ⟨z, hz⟩ := exists_limit_of_approx_step cent rad
    ⟨u₀, Sum.rec (fun c ↦ by simpa only [cent, rad, Sum.elim_inl, pow_zero] using hu₀C c.1 c.2)
      fun i ↦ by simpa only [cent, rad, Sum.elim_inr, pow_zero] using hu₀a i⟩
    fun k u hu ↦ by
      have hk_nn : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      have hk1_pos : 0 < (1 / 2 : ℝ) ^ (k + 1) := pow_pos (by norm_num) (k + 1)
      let a' : Fin (m + 1) → E := Fin.snoc (α := fun _ ↦ E) a u
      let ρ' : Fin (m + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) ρ ((1 / 2 : ℝ) ^ k)
      have hρ' : ∀ i : Fin (m + 1), 0 ≤ ρ' i :=
        Fin.lastCases (by simpa only [ρ', Fin.snoc_last] using hk_nn)
          fun j ↦ by simpa only [ρ', Fin.snoc_castSucc] using hρ j
      have hCa' : ∀ c ∈ C, ∀ i : Fin (m + 1),
          (closedBall c r ∩ closedBall (a' i) (ρ' i)).Nonempty := fun c hc ↦
        Fin.lastCases (by
          simpa only [a', ρ', Fin.snoc_last] using closedBall_pair_of_dist_le hr hk_nn
            (by simpa only [cent, rad, Sum.elim_inl, norm_sub_rev] using hu (Sum.inl ⟨c, hc⟩)))
          fun j ↦ by simpa only [a', ρ', Fin.snoc_castSucc] using hCa c hc j
      have haa' := closedBall_snoc_pairwise haa fun j ↦
        closedBall_pair_of_dist_le hk_nn (hρ j) (by
          have h := hu (Sum.inr j); simp only [cent, rad, Sum.elim_inr] at h; linarith)
      obtain ⟨u', hu'C, hu'a'⟩ :=
        happrox (m + 1) a' ρ' hρ' hCa' haa' ((1 / 2 : ℝ) ^ (k + 1)) hk1_pos
      have hp : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      refine ⟨u', Sum.rec (fun c ↦ by simpa only [cent, rad, Sum.elim_inl] using hu'C c.1 c.2)
        (fun i : Fin m ↦ by
          simpa only [cent, rad, Sum.elim_inr, a', ρ', Fin.snoc_castSucc] using
            hu'a' (Fin.castSucc i)), by
        have hlast := hu'a' (Fin.last m); simp only [a', ρ', Fin.snoc_last] at hlast; linarith⟩
  exact ⟨z, mem_iInter₂.mpr fun c hc ↦ hz (Sum.inl ⟨c, hc⟩), mem_iInter.mpr fun i ↦ hz (Sum.inr i)⟩

end LindenstraussBallIntersection

section LindenstraussUnitBall

private lemma ball_inter_closedBall_of_bounds {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X)
    {F : Set X} (hF : F ∈ finiteSets X) {x : X} (hx : x ∈ closedBall (0 : X) 1)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hxF : chebyshevRadius x F ≤ r₁ + r₂)
    (hFF : ∀ b₁ ∈ F, ∀ b₂ ∈ F, ‖b₁ - b₂‖ ≤ 2 * r₂) (hF0 : ∀ b ∈ F, ‖b‖ ≤ 1 + r₂) :
    (closedBall (0 : X) 1 ∩ closedBall x r₁ ∩ ballIntersectionSet F r₂).Nonempty := by
  let FinF := hF.2.toFinset; let e : Fin FinF.card ≃ FinF := FinF.equivFin.symm
  let c₀ : Fin FinF.card → X := fun i ↦ (e i : X)
  let r₀ : Fin FinF.card → ℝ := fun _ ↦ r₂
  let c₁ : Fin (FinF.card + 1) → X := Fin.snoc (α := fun _ ↦ X) c₀ 0
  let r₁' : Fin (FinF.card + 1) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) r₀ 1
  let centers : Fin (FinF.card + 2) → X := Fin.snoc (α := fun _ ↦ X) c₁ x
  let radii : Fin (FinF.card + 2) → ℝ := Fin.snoc (α := fun _ ↦ ℝ) r₁' r₁
  have hmemF : ∀ i : Fin FinF.card, (e i : X) ∈ F := fun i ↦ hF.2.mem_toFinset.mp (e i).2
  have hr₁' : ∀ i, 0 ≤ r₁' i := Fin.lastCases (by simp [r₁']) fun j ↦ by simp [r₁', r₀, hr₂]
  have hrad : ∀ i, 0 ≤ radii i :=
    Fin.lastCases (by simp [radii, hr₁]) fun j ↦ by
      simpa only [radii, Fin.snoc_castSucc] using hr₁' j
  have hp₀ : ∀ i j, i ≠ j → (closedBall (c₀ i) (r₀ i) ∩ closedBall (c₀ j) (r₀ j)).Nonempty :=
    fun i j _ ↦ closedBall_pair_of_dist_le hr₂ hr₂ (by linarith [hFF _ (hmemF i) _ (hmemF j)])
  have hp₁ := closedBall_snoc_pairwise hp₀ fun i ↦ by
    rw [inter_comm]; exact closedBall_pair_of_dist_le hr₂ zero_le_one (by
      rw [sub_zero]; linarith [hF0 _ (hmemF i)])
  have hpair := closedBall_snoc_pairwise hp₁ (Fin.lastCases
    (by simp only [Fin.snoc_last]; exact ⟨x, mem_closedBall_self hr₁, hx⟩)
    fun i ↦ by
      simpa only [c₁, r₁', c₀, r₀, Fin.snoc_castSucc] using closedBall_pair_of_dist_le hr₁ hr₂
        ((norm_sub_le_chebyshevRadius hF.2.isBounded (hmemF i)).trans hxF))
  obtain ⟨z, hz⟩ :=
    IsL1Predual.hasBallIntersectionProperty hX (FinF.card + 2) centers radii hrad hpair
  refine ⟨z,
    ⟨by simpa [centers, radii, c₁, r₁'] using mem_iInter.mp hz (Fin.last FinF.card).castSucc,
      by simpa [centers, radii] using mem_iInter.mp hz (Fin.last (FinF.card + 1))⟩,
    (chebyshevRadius_le_iff hF.1 hF.2.isBounded).mpr fun b hb ↦ ?_⟩
  have h1 := mem_iInter.mp hz (FinF.equivFin ⟨b, hF.2.mem_toFinset.mpr hb⟩).castSucc.castSucc
  simpa [centers, radii, c₁, r₁', c₀, r₀, e, mem_closedBall, dist_eq_norm] using h1

private lemma exists_center_near_of_isL1Predual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X)
    {F : Set X} (hF : F ∈ finiteSets X) {x : X} (hx : x ∈ closedBall (0 : X) 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hxF : chebyshevRadius x F ≤ relChebyshevRadius (closedBall (0 : X) 1) F + δ) :
    ∃ z ∈ relChebyshevCenter (closedBall (0 : X) 1) F, ‖x - z‖ ≤ δ := by
  let B := closedBall (0 : X) 1
  have hBne : B.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  let d := relChebyshevRadius B F
  have hFF : ∀ b₁ ∈ F, ∀ b₂ ∈ F, ‖b₁ - b₂‖ ≤ 2 * d := fun b₁ hb₁ b₂ hb₂ ↦ by
    have hdiv : ‖b₁ - b₂‖ / 2 ≤ d :=
      (le_relChebyshevRadius_iff hBne hF.1 hF.2.isBounded).mpr fun s _ ↦ by
        have h1 := norm_sub_le_chebyshevRadius (x := s) hF.2.isBounded hb₁
        have h2 := norm_sub_le_chebyshevRadius (x := s) hF.2.isBounded hb₂
        have htri : ‖b₁ - b₂‖ ≤ ‖s - b₁‖ + ‖s - b₂‖ := by
          rw [norm_sub_rev s b₁]; exact norm_sub_le_norm_sub_add_norm_sub b₁ s b₂
        linarith
    linarith
  have hF0 : ∀ b ∈ F, ‖b‖ ≤ 1 + d := fun b hb ↦ by
    have hle : ‖b‖ - 1 ≤ d :=
      (le_relChebyshevRadius_iff hBne hF.1 hF.2.isBounded).mpr fun s hsB ↦ by
        have hs1 : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.mp hsB
        have h1 := norm_sub_le_chebyshevRadius (x := s) hF.2.isBounded hb
        rw [norm_sub_rev] at h1
        have htri : ‖b‖ ≤ ‖b - s‖ + ‖s‖ := by
          simpa only [sub_add_cancel] using norm_add_le (b - s) s
        linarith
    linarith
  obtain ⟨z, ⟨hzB, hzball⟩, hzS⟩ := ball_inter_closedBall_of_bounds hX hF hx hδ
    (relChebyshevRadius_nonneg hBne hF.1 hF.2.isBounded) (by dsimp only [d, B] at hxF ⊢; linarith)
    hFF hF0
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hzball
  exact ⟨z, ⟨hzB, le_antisymm hzS (relChebyshevRadius_le_chebyshevRadius hF.1 hF.2.isBounded hzB)⟩,
    hzball⟩

/-- Theorem 2.5 (`\label{T1}`, `main.tex:226-228`): for an $L_1$-predual Banach space `X`,
`(X, B_X, ℱ(X))` has the restricted center property (`rcp`). -/
theorem IsL1Predual.hasRestrictedCenterProperty_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasRestrictedCenterProperty X (closedBall (0 : X) 1) (finiteSets X) := by
  intro F hF
  have h0B : (0 : X) ∈ closedBall (0 : X) 1 := mem_closedBall_self zero_le_one
  obtain ⟨z, hzC, -⟩ := exists_center_near_of_isL1Predual hX hF h0B
    (sub_nonneg.mpr (relChebyshevRadius_le_chebyshevRadius hF.1 hF.2.isBounded h0B)) (by linarith)
  exact ⟨z, hzC⟩

/-- Theorem 2.6 (`\label{T2}`, `main.tex:239-241`): for an $L_1$-predual Banach space `X`,
`(X, B_X, ℱ(X))` exhibits property-$(P_1)$. -/
theorem IsL1Predual.hasPropertyP1_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasPropertyP1 X (closedBall (0 : X) 1) (finiteSets X) := by
  intro F hF ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  obtain ⟨z, hzC, hxz⟩ := exists_center_near_of_isL1Predual hX hF hx.1 hε.le hx.2
  exact ⟨z, hzC, x - z, mem_closedBall_zero_iff.mpr hxz, by abel_nf⟩

/-- Remark 2.7(a) (`main.tex:252`): for an $L_1$-predual Banach space `X`, `(X, B_X, ℱ(X))`
exhibits property-$(R_1)$. -/
theorem IsL1Predual.hasPropertyR1_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasPropertyR1 X (closedBall (0 : X) 1) (finiteSets X) := by
  let B := closedBall (0 : X) 1
  have hB : B ∈ closedConvexSets X :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, isClosed_closedBall, convex_closedBall 0 1⟩
  refine (hasPropertyR1_iff_infDist hB finiteSets_subset_closedBoundedSets).mpr fun v hv F hF ↦ ?_
  let r₁ := chebyshevRadius v F - relChebyshevRadius B F
  obtain ⟨z, hzC, hvz⟩ := exists_center_near_of_isL1Predual hX hF hv
    (sub_nonneg.mpr (relChebyshevRadius_le_chebyshevRadius hF.1 hF.2.isBounded hv))
    (by dsimp only [r₁, B]; linarith)
  have hinf_le : infDist v (relChebyshevCenter B F) ≤ r₁ :=
    (infDist_le_dist_of_mem hzC).trans ((dist_eq_norm v z).le.trans hvz)
  have hrad_le := chebyshevRadius_le_relChebyshevRadius_add_infDist hF.1 hF.2.isBounded ⟨z, hzC⟩ v
  dsimp only [r₁] at hinf_le; linarith

/-- Remark 2.7(b) (`main.tex:253`): for an $L_1$-predual Banach space `X`, the relative Chebyshev
center map `F ↦ Cent_{B_X}(F)` is 2-Lipschitz with respect to the Hausdorff metric on `ℱ(X)`. -/
theorem IsL1Predual.hausdorffDist_relChebyshevCenter_closedBall_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X)
    {F₁ F₂ : Set X} (hF₁ : F₁ ∈ finiteSets X) (hF₂ : F₂ ∈ finiteSets X) :
    hausdorffDist (relChebyshevCenter (closedBall (0 : X) 1) F₁)
      (relChebyshevCenter (closedBall (0 : X) 1) F₂) ≤
      2 * hausdorffDist F₁ F₂ := by
  let B := closedBall (0 : X) 1
  have hBne : B.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hstep : ∀ {G₁ G₂ : Set X}, G₁ ∈ finiteSets X → G₂ ∈ finiteSets X →
      ∀ z₁ ∈ relChebyshevCenter B G₁,
        ∃ z₂ ∈ relChebyshevCenter B G₂, dist z₁ z₂ ≤ 2 * hausdorffDist G₁ G₂ := by
    intro G₁ G₂ hG₁ hG₂ z₁ hz₁
    have hrad1 := chebyshevRadius_le_add_hausdorffDist z₁ hG₂.1 hG₂.2.isBounded
      hG₁.1 hG₁.2.isBounded
    have hrad2 := (abs_sub_le_iff.mp (abs_relChebyshevRadius_sub_le_hausdorffDist hBne
      hG₁.1 hG₁.2.isBounded hG₂.1 hG₂.2.isBounded)).1
    rw [hausdorffDist_comm] at hrad1
    have h1 : chebyshevRadius z₁ G₁ = relChebyshevRadius B G₁ := hz₁.2
    obtain ⟨z₂, hz₂, hz₁₂⟩ := exists_center_near_of_isL1Predual hX hG₂ hz₁.1
      (mul_nonneg zero_le_two hausdorffDist_nonneg) (by linarith)
    exact ⟨z₂, hz₂, (dist_eq_norm z₁ z₂).le.trans hz₁₂⟩
  refine hausdorffDist_le_of_mem_dist (mul_nonneg zero_le_two hausdorffDist_nonneg)
    (hstep hF₁ hF₂) fun z₂ hz₂ ↦ ?_
  obtain ⟨z₁, hz₁, hz₂₁⟩ := hstep hF₂ hF₁ z₂ hz₂
  rw [hausdorffDist_comm] at hz₂₁; exact ⟨z₁, hz₁, hz₂₁⟩

/-- Theorem 2.8 (`\label{T12}`, `main.tex:257-259`): for an $L_1$-predual Banach space `X`,
`(X, B_X, ℱ(X))` exhibits strong property-$(R_1)$. -/
theorem IsL1Predual.hasStrongPropertyR1_closedBall {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasStrongPropertyR1 X (closedBall (0 : X) 1) (finiteSets X) := by
  intro x hx F hF r₁ r₂ hr₁ hr₂ hle hinter
  obtain ⟨y₀, hy₀S, hy₀B⟩ := hinter
  have hy₀1 : ‖y₀‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using hy₀B
  refine ball_inter_closedBall_of_bounds hX hF hx hr₁.le hr₂.le hle (fun b₁ hb₁ b₂ hb₂ ↦ ?_)
    fun b hb ↦ ?_
  · have h1 := (norm_sub_le_chebyshevRadius (x := y₀) hF.2.isBounded hb₁).trans hy₀S
    have h2 := (norm_sub_le_chebyshevRadius (x := y₀) hF.2.isBounded hb₂).trans hy₀S
    have htri : ‖b₁ - b₂‖ ≤ ‖y₀ - b₁‖ + ‖y₀ - b₂‖ := by
      rw [norm_sub_rev y₀ b₁]; exact norm_sub_le_norm_sub_add_norm_sub b₁ y₀ b₂
    linarith
  · have h1 := (norm_sub_le_chebyshevRadius (x := y₀) hF.2.isBounded hb).trans hy₀S
    rw [norm_sub_rev] at h1
    have htri : ‖b‖ ≤ ‖b - y₀‖ + ‖y₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (b - y₀) y₀
    linarith

private lemma exists_center_near_compactSets_of_isL1Predual {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X)
    {K : Set X} (hK : K ∈ compactSets X) {x : X} (hx : x ∈ closedBall (0 : X) 1)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hxK : chebyshevRadius x K ≤ relChebyshevRadius (closedBall (0 : X) 1) K + δ) :
    ∃ z ∈ relChebyshevCenter (closedBall (0 : X) 1) K, ‖x - z‖ ≤ δ := by
  let B := closedBall (0 : X) 1
  have hBne : B.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  let d := relChebyshevRadius B K
  have hd_nn : 0 ≤ d := relChebyshevRadius_nonneg hBne hK.1 hK.2.isBounded
  have hKK : ∀ k₁ ∈ K, ∀ k₂ ∈ K, (closedBall k₁ d ∩ closedBall k₂ d).Nonempty :=
    fun k₁ hk₁ k₂ hk₂ ↦ by
      refine closedBall_pair_of_dist_le hd_nn hd_nn ?_
      have hdiv : ‖k₁ - k₂‖ / 2 ≤ d :=
        (le_relChebyshevRadius_iff hBne hK.1 hK.2.isBounded).mpr fun s _ ↦ by
          have h1 := norm_sub_le_chebyshevRadius (x := s) hK.2.isBounded hk₁
          have h2 := norm_sub_le_chebyshevRadius (x := s) hK.2.isBounded hk₂
          have htri : ‖k₁ - k₂‖ ≤ ‖s - k₁‖ + ‖s - k₂‖ := by
            rw [norm_sub_rev s k₁]; exact norm_sub_le_norm_sub_add_norm_sub k₁ s k₂
          linarith
      linarith
  have hK0 : ∀ k ∈ K, ‖k‖ ≤ 1 + d := fun k hk ↦ by
    have hle : ‖k‖ - 1 ≤ d :=
      (le_relChebyshevRadius_iff hBne hK.1 hK.2.isBounded).mpr fun s hsB ↦ by
        have hs1 : ‖s‖ ≤ 1 := mem_closedBall_zero_iff.mp hsB
        have h1 := norm_sub_le_chebyshevRadius (x := s) hK.2.isBounded hk
        rw [norm_sub_rev] at h1
        have htri : ‖k‖ ≤ ‖k - s‖ + ‖s‖ := by
          simpa only [sub_add_cancel] using norm_add_le (k - s) s
        linarith
    linarith
  let pts : Fin 2 → X := ![0, x]
  let rads : Fin 2 → ℝ := ![1, δ]
  have hrads : ∀ i : Fin 2, 0 ≤ rads i :=
    Fin.cases zero_le_one (Fin.cases hδ fun i ↦ Fin.elim0 i)
  have hKa : ∀ k ∈ K, ∀ i : Fin 2, (closedBall k d ∩ closedBall (pts i) (rads i)).Nonempty := by
    intro k hk i
    fin_cases i
    · refine closedBall_pair_of_dist_le hd_nn zero_le_one ?_
      change ‖k - 0‖ ≤ d + 1
      rw [sub_zero]; linarith [hK0 k hk]
    · refine closedBall_pair_of_dist_le hd_nn hδ ?_
      change ‖k - x‖ ≤ d + δ
      have h1 := (norm_sub_le_chebyshevRadius (x := x) hK.2.isBounded hk).trans hxK
      rw [norm_sub_rev] at h1; exact h1
  have haa : ∀ i j : Fin 2, i ≠ j →
      (closedBall (pts i) (rads i) ∩ closedBall (pts j) (rads j)).Nonempty := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨x, hx, mem_closedBall_self hδ⟩
    · exact ⟨x, mem_closedBall_self hδ, hx⟩
    · exact absurd rfl hij
  obtain ⟨z, hzK, hzpts⟩ :=
    IsL1Predual.compactCenterBalls_nonempty hX hK.2 hd_nn pts rads hrads hKK hKa haa
  have hzB : z ∈ B := mem_iInter.mp hzpts 0
  have hzx : ‖x - z‖ ≤ δ := by
    have h1 : z ∈ closedBall x δ := mem_iInter.mp hzpts 1
    rwa [mem_closedBall, dist_eq_norm, norm_sub_rev] at h1
  have hzS : chebyshevRadius z K ≤ d := (chebyshevRadius_le_iff hK.1 hK.2.isBounded).mpr fun k hk ↦
    by simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using mem_iInter₂.mp hzK k hk
  exact ⟨z, ⟨hzB, le_antisymm hzS (relChebyshevRadius_le_chebyshevRadius hK.1 hK.2.isBounded hzB)⟩,
    hzx⟩

/-- Abstract claim (`main.tex:84`): for an $L_1$-predual Banach space `X`, `(X, B_X, 𝒦(X))` has
the restricted center property (`rcp`). -/
theorem IsL1Predual.hasRestrictedCenterProperty_closedBall_compactSets {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsL1Predual X) :
    HasRestrictedCenterProperty X (closedBall (0 : X) 1) (compactSets X) := by
  intro K hK
  have h0B : (0 : X) ∈ closedBall (0 : X) 1 := mem_closedBall_self zero_le_one
  obtain ⟨z, hzC, -⟩ := exists_center_near_compactSets_of_isL1Predual hX hK h0B
    (sub_nonneg.mpr (relChebyshevRadius_le_chebyshevRadius hK.1 hK.2.isBounded h0B)) (by linarith)
  exact ⟨z, hzC⟩

/-- Compact-sets extension of Theorem 2.6 (`main.tex:84`): for an $L_1$-predual Banach space `X`,
`(X, B_X, 𝒦(X))` exhibits property-$(P_1)$. -/
theorem IsL1Predual.hasPropertyP1_closedBall_compactSets {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasPropertyP1 X (closedBall (0 : X) 1) (compactSets X) := by
  intro K hK ε hε
  refine ⟨ε, hε, fun x hx ↦ ?_⟩
  obtain ⟨z, hzC, hxz⟩ := exists_center_near_compactSets_of_isL1Predual hX hK hx.1 hε.le hx.2
  exact ⟨z, hzC, x - z, mem_closedBall_zero_iff.mpr hxz, by abel_nf⟩

/-- Compact-sets extension of Remark 2.7(a) (`main.tex:84`): for an $L_1$-predual Banach space `X`,
`(X, B_X, 𝒦(X))` exhibits property-$(R_1)$. -/
theorem IsL1Predual.hasPropertyR1_closedBall_compactSets {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasPropertyR1 X (closedBall (0 : X) 1) (compactSets X) :=
  hasPropertyR1_compactSets_of_finiteSets
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, isClosed_closedBall, convex_closedBall 0 1⟩
    (IsL1Predual.hasPropertyR1_closedBall hX)

/-- Abstract claim (`main.tex:84`): for an $L_1$-predual Banach space `X`, `Cent_{B_X}` is
2-Lipschitz continuous with respect to the Hausdorff metric on `𝒦(X)`. -/
theorem IsL1Predual.hausdorffDist_relChebyshevCenter_closedBall_compactSets_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (hX : IsL1Predual X) {K₁ K₂ : Set X}
    (hK₁ : K₁ ∈ compactSets X) (hK₂ : K₂ ∈ compactSets X) :
    hausdorffDist (relChebyshevCenter (closedBall (0 : X) 1) K₁)
      (relChebyshevCenter (closedBall (0 : X) 1) K₂) ≤
      2 * hausdorffDist K₁ K₂ := by
  let B := closedBall (0 : X) 1
  have hBne : B.Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  have hstep : ∀ {G₁ G₂ : Set X}, G₁ ∈ compactSets X → G₂ ∈ compactSets X →
      ∀ z₁ ∈ relChebyshevCenter B G₁,
        ∃ z₂ ∈ relChebyshevCenter B G₂, dist z₁ z₂ ≤ 2 * hausdorffDist G₁ G₂ := by
    intro G₁ G₂ hG₁ hG₂ z₁ hz₁
    have hrad1 := chebyshevRadius_le_add_hausdorffDist z₁ hG₂.1 hG₂.2.isBounded
      hG₁.1 hG₁.2.isBounded
    have hrad2 := (abs_sub_le_iff.mp (abs_relChebyshevRadius_sub_le_hausdorffDist hBne
      hG₁.1 hG₁.2.isBounded hG₂.1 hG₂.2.isBounded)).1
    rw [hausdorffDist_comm] at hrad1
    have h1 : chebyshevRadius z₁ G₁ = relChebyshevRadius B G₁ := hz₁.2
    obtain ⟨z₂, hz₂, hz₁₂⟩ := exists_center_near_compactSets_of_isL1Predual hX hG₂ hz₁.1
      (mul_nonneg zero_le_two hausdorffDist_nonneg) (by linarith)
    exact ⟨z₂, hz₂, (dist_eq_norm z₁ z₂).le.trans hz₁₂⟩
  refine hausdorffDist_le_of_mem_dist (mul_nonneg zero_le_two hausdorffDist_nonneg)
    (hstep hK₁ hK₂) fun z₂ hz₂ ↦ ?_
  obtain ⟨z₁, hz₁, hz₂₁⟩ := hstep hK₂ hK₁ z₂ hz₂
  rw [hausdorffDist_comm] at hz₂₁; exact ⟨z₁, hz₁, hz₂₁⟩

/-- Abstract claim (`main.tex:84`): for an $L_1$-predual Banach space `X`, `(X, B_X, 𝒦(X))`
exhibits strong property-$(R_1)$. -/
theorem IsL1Predual.hasStrongPropertyR1_closedBall_compactSets {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (hX : IsL1Predual X) :
    HasStrongPropertyR1 X (closedBall (0 : X) 1) (compactSets X) := by
  intro x hx K hK r₁ r₂ hr₁ hr₂ hle hinter
  obtain ⟨y₀, hy₀S, hy₀B⟩ := hinter
  have hy₀1 : ‖y₀‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using hy₀B
  have hKK : ∀ k₁ ∈ K, ∀ k₂ ∈ K, (closedBall k₁ r₂ ∩ closedBall k₂ r₂).Nonempty :=
    fun k₁ hk₁ k₂ hk₂ ↦ closedBall_pair_of_dist_le hr₂.le hr₂.le <| by
      have h1 := (norm_sub_le_chebyshevRadius (x := y₀) hK.2.isBounded hk₁).trans hy₀S
      have h2 := (norm_sub_le_chebyshevRadius (x := y₀) hK.2.isBounded hk₂).trans hy₀S
      have htri : ‖k₁ - k₂‖ ≤ ‖y₀ - k₁‖ + ‖y₀ - k₂‖ := by
        rw [norm_sub_rev y₀ k₁]; exact norm_sub_le_norm_sub_add_norm_sub k₁ y₀ k₂
      linarith
  let pts : Fin 2 → X := ![0, x]
  let rads : Fin 2 → ℝ := ![1, r₁]
  have hrads : ∀ i : Fin 2, 0 ≤ rads i :=
    Fin.cases zero_le_one (Fin.cases hr₁.le fun i ↦ Fin.elim0 i)
  have hKa : ∀ k ∈ K, ∀ i : Fin 2, (closedBall k r₂ ∩ closedBall (pts i) (rads i)).Nonempty := by
    intro k hk i
    fin_cases i
    · refine closedBall_pair_of_dist_le hr₂.le zero_le_one ?_
      change ‖k - 0‖ ≤ r₂ + 1
      have h1 := (norm_sub_le_chebyshevRadius (x := y₀) hK.2.isBounded hk).trans hy₀S
      rw [norm_sub_rev] at h1
      have htri : ‖k‖ ≤ ‖k - y₀‖ + ‖y₀‖ := by
        simpa only [sub_add_cancel] using norm_add_le (k - y₀) y₀
      rw [sub_zero]; linarith
    · refine closedBall_pair_of_dist_le hr₂.le hr₁.le ?_
      change ‖k - x‖ ≤ r₂ + r₁
      have h1 := (norm_sub_le_chebyshevRadius (x := x) hK.2.isBounded hk).trans hle
      rw [norm_sub_rev] at h1; linarith
  have haa : ∀ i j : Fin 2, i ≠ j →
      (closedBall (pts i) (rads i) ∩ closedBall (pts j) (rads j)).Nonempty := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact ⟨x, hx, mem_closedBall_self hr₁.le⟩
    · exact ⟨x, mem_closedBall_self hr₁.le, hx⟩
    · exact absurd rfl hij
  obtain ⟨z, hzK, hzpts⟩ :=
    IsL1Predual.compactCenterBalls_nonempty hX hK.2 hr₂.le pts rads hrads hKK hKa haa
  refine ⟨z, ⟨mem_iInter.mp hzpts 0, ?_⟩, ?_⟩
  · have h1 : z ∈ closedBall x r₁ := mem_iInter.mp hzpts 1
    simpa only [mem_closedBall, dist_eq_norm] using h1
  · exact (chebyshevRadius_le_iff hK.1 hK.2.isBounded).mpr fun k hk ↦ by
      simpa only [mem_closedBall, dist_eq_norm, norm_sub_rev] using mem_iInter₂.mp hzK k hk

end LindenstraussUnitBall

section SubspaceUnitBall

/-- Theorem 2.9 (`\label{T1}` L269, `main.tex:269-271`): if a closed linear subspace `Y ≤ X` of a
Banach space `X` satisfies that `(X, Y, ℱ(X))` exhibits strong property-$(R_1)$, then
`(X, B_Y, ℱ(B_X))` exhibits property-$(P_1)$, where `B_Y = Y ∩ closedBall (0 : X) 1` and
`ℱ(B_X) = {F ∈ finiteSets X | F ⊆ closedBall (0 : X) 1}`. -/
theorem HasStrongPropertyR1.hasPropertyP1_closedBall_of_subspace {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {Y : Submodule ℝ X}
    (hYclosed : IsClosed (Y : Set X))
    (hSR1 : HasStrongPropertyR1 X (Y : Set X) (finiteSets X)) :
    HasPropertyP1 X ((Y : Set X) ∩ closedBall (0 : X) 1)
      {F ∈ finiteSets X | F ⊆ closedBall (0 : X) 1} := by
  let BY : Set X := (Y : Set X) ∩ closedBall (0 : X) 1
  have hBYne : BY.Nonempty := ⟨0, Y.zero_mem, mem_closedBall_self zero_le_one⟩
  have hYset : (Y : Set X) ∈ closedConvexSets X := ⟨⟨0, Y.zero_mem⟩, hYclosed, Y.convex⟩
  intro F ⟨hF, hFB⟩ ε hε
  let d : ℝ := relChebyshevRadius (Y : Set X) F
  have hd_nn : 0 ≤ d := relChebyshevRadius_nonneg ⟨0, Y.zero_mem⟩ hF.1 hF.2.isBounded
  have hr0_le : chebyshevRadius (0 : X) F ≤ 1 := (chebyshevRadius_le_iff hF.1 hF.2.isBounded).mpr
    fun b hb ↦ by simpa only [zero_sub, norm_neg, mem_closedBall_zero_iff] using hFB hb
  obtain ⟨z₁, hz₁C, hr0_eq⟩ :=
    (hasStrongPropertyR1_iff_exists_center hYset finiteSets_subset_closedBoundedSets).mp
      hSR1 0 Y.zero_mem F hF
  rw [zero_sub, norm_neg] at hr0_eq
  have hz₁_norm : ‖z₁‖ = chebyshevRadius (0 : X) F - d := by dsimp only [d]; linarith
  have hz₁BY : z₁ ∈ BY := ⟨hz₁C.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
  have hdBY_eq : relChebyshevRadius BY F = d := le_antisymm
    ((relChebyshevRadius_le_chebyshevRadius hF.1 hF.2.isBounded hz₁BY).trans_eq hz₁C.2)
    (relChebyshevRadius_anti_left hBYne inter_subset_left hF.1 hF.2.isBounded)
  have hz₁C_BY : z₁ ∈ relChebyshevCenter BY F := ⟨hz₁BY, hz₁C.2.trans hdBY_eq.symm⟩
  rcases eq_or_lt_of_le hd_nn with hd_zero | hd_pos
  · refine ⟨ε / 2, by positivity, fun y hy ↦ ?_⟩
    obtain ⟨b, hb⟩ := hF.1
    have hzb : ‖z₁ - b‖ ≤ 0 := by
      rw [← hz₁C.2.trans hd_zero.symm]; exact norm_sub_le_chebyshevRadius hF.2.isBounded hb
    have hzb_eq : z₁ = b := sub_eq_zero.mp (norm_le_zero_iff.mp hzb)
    have h1 := norm_sub_le_chebyshevRadius (x := y) hF.2.isBounded hb
    have h2 : chebyshevRadius y F ≤ relChebyshevRadius BY F + ε / 2 := hy.2
    rw [hdBY_eq, ← hd_zero, zero_add] at h2
    exact ⟨z₁, hz₁C_BY, y - z₁, mem_closedBall_zero_iff.mpr (by rw [hzb_eq]; linarith), by abel_nf⟩
  · let η : ℝ := 1 - (chebyshevRadius (0 : X) F - d)
    have hη_pos : 0 < η := by dsimp only [η]; linarith
    have hz₁_η : ‖z₁‖ = 1 - η := by dsimp only [η]; linarith
    let δ : ℝ := min 1 (min (ε / 2) (ε * η / 6))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_half : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_eta : δ ≤ ε * η / 6 := (min_le_right _ _).trans (min_le_right _ _)
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa only [mem_closedBall_zero_iff] using hy.1.2
    obtain ⟨y₀, hy₀C, hy_rad⟩ :=
      (hasStrongPropertyR1_iff_exists_center hYset finiteSets_subset_closedBoundedSets).mp
        hSR1 y hy.1.1 F hF
    have hyy₀ : ‖y - y₀‖ ≤ δ := by
      have h1 : chebyshevRadius y F ≤ d + δ := hdBY_eq ▸ hy.2
      dsimp only [d] at h1 hy_rad; linarith
    have hy₀1 : ‖y₀‖ ≤ 1 + δ := by
      have htri : ‖y₀‖ ≤ ‖y‖ + ‖y - y₀‖ := by
        rw [norm_sub_rev y y₀]; simpa only [add_sub_cancel] using norm_add_le y (y₀ - y)
      linarith
    let lam : ℝ := η / (δ + η)
    have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have h1lam : 1 - lam = δ / (δ + η) := by
      dsimp only [lam]; field_simp [(by linarith : δ + η ≠ 0)]; ring
    let z : X := lam • y₀ + (1 - lam) • z₁
    have hzC_Y : z ∈ relChebyshevCenter (Y : Set X) F :=
      (convex_relChebyshevCenter Y.convex hF.1 hF.2.isBounded) hy₀C hz₁C
        hlam0 (sub_nonneg.mpr hlam1) (by ring)
    have hz_norm : ‖z‖ ≤ 1 := by
      have h1 := norm_add_le (lam • y₀) ((1 - lam) • z₁)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hlam0,
        Real.norm_of_nonneg (sub_nonneg.mpr hlam1)] at h1
      have h2 : lam * ‖y₀‖ ≤ lam * (1 + δ) := mul_le_mul_of_nonneg_left hy₀1 hlam0
      have h3 : (1 - lam) * ‖z₁‖ ≤ (1 - lam) * (1 - η) :=
        mul_le_mul_of_nonneg_left hz₁_η.le (sub_nonneg.mpr hlam1)
      have h4 : (η / (δ + η)) * (1 + δ) + (δ / (δ + η)) * (1 - η) = 1 := by
        field_simp [(by linarith : δ + η ≠ 0)]; ring
      dsimp only [z] at h1 ⊢
      rw [h1lam] at h1 h3 ⊢
      dsimp only [lam] at h1 h2 h3 ⊢
      linarith
    have hy₀z₁ : ‖y₀ - z₁‖ ≤ 3 := by have := norm_sub_le y₀ z₁; linarith
    have hy₀z : ‖y₀ - z‖ ≤ ε / 2 := by
      have hdiff : y₀ - z = (1 - lam) • (y₀ - z₁) := by dsimp only [z]; module
      have h1 : ‖y₀ - z‖ = (δ / (δ + η)) * ‖y₀ - z₁‖ := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hlam1), h1lam]
      have h2 : (δ / (δ + η)) * ‖y₀ - z₁‖ ≤ (δ / η) * 3 :=
        mul_le_mul (by gcongr; linarith) hy₀z₁ (norm_nonneg _) (by positivity)
      have h3 : (δ / η) * 3 ≤ ε / 2 := by
        calc (δ / η) * 3 = 3 * δ / η := by ring
          _ ≤ 3 * (ε * η / 6) / η := by gcongr
          _ = ε / 2 := by field_simp [hη_pos.ne']; ring
      linarith
    have hyz : ‖y - z‖ ≤ ε := (norm_sub_le_norm_sub_add_norm_sub y y₀ z).trans (by linarith)
    exact ⟨z, ⟨⟨hzC_Y.1, mem_closedBall_zero_iff.mpr hz_norm⟩, hzC_Y.2.trans hdBY_eq.symm⟩,
      y - z, mem_closedBall_zero_iff.mpr hyz, by abel_nf⟩

end SubspaceUnitBall

end Papers.arxiv_2207_09623
