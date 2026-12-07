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

public import Papers.arxiv_2207_09623.Defs
public import PaperLib.Analysis.C0DirectSum.Defs
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# $c_0$ and $\ell_\infty$ Direct Sums for Property-$(R_1)$

This module formalizes Section 2.2 (Theorem 2.10, Theorem 2.11, and Remark 2.12) of
Syamantak Das and Tanmoy Paul, *On property-$(R_1)$ and relative Chebyshev centers in Banach
spaces-II* (`arXiv:2207.09623v2`), under standard Lean axioms:

* Theorem 2.10: stability of property-$(R_1)$ and strong property-$(R_1)$ for finite subsets
  under countable $c_0$-direct sums (`hasPropertyR1_c0DirectSum_iff`,
  `hasStrongPropertyR1_c0DirectSum_iff`).
* Theorem 2.11 (`\label{T5}`) and Remark 2.12: stability of property-$(R_1)$ and strong
  property-$(R_1)$ under $\ell_\infty$-direct sums and finite $\ell_\infty$-sums
  (`hasPropertyR1_lpTop_iff`, `hasStrongPropertyR1_lpTop_iff`,
  `hasPropertyR1_lpTop_finiteSets_iff`, `hasStrongPropertyR1_lpTop_finiteSets_iff`,
  `hasPropertyR1_piLpTop_finiteSets`, `hasPropertyR1_piLpTop_finiteSets_iff`,
  `hasStrongPropertyR1_piLpTop_finiteSets`, `hasStrongPropertyR1_piLpTop_finiteSets_iff`).

## Source correspondence

* Theorem 2.10 (`main.tex:316-318`) — `c0Subspace`, `hasPropertyR1_c0DirectSum_iff`,
  `hasStrongPropertyR1_c0DirectSum_iff`.
* Theorem 2.11 (`\label{T5}`, `main.tex:345-347`) and Remark 2.12 (`main.tex:349-354`) —
  `lpTopSubspace`, `piLpTopSubspace`, `hasPropertyR1_lpTop_iff`, `hasStrongPropertyR1_lpTop_iff`,
  `hasPropertyR1_lpTop_finiteSets_iff`, `hasStrongPropertyR1_lpTop_finiteSets_iff`,
  `hasPropertyR1_piLpTop_finiteSets`, `hasPropertyR1_piLpTop_finiteSets_iff`,
  `hasStrongPropertyR1_piLpTop_finiteSets`, `hasStrongPropertyR1_piLpTop_finiteSets_iff`.

## Formalization notes

None.
-/

public section

open Metric Set Bornology Filter Topology ENNReal
open scoped BigOperators

namespace Papers.arxiv_2207_09623

section Helpers

private lemma finiteSets_subset_closedBoundedSets (X : Type*) [NormedAddCommGroup X] :
    finiteSets X ⊆ closedBoundedSets X :=
  fun _ hF ↦ ⟨hF.1, hF.2.isClosed, hF.2.isBounded⟩

private lemma finiteSets_trans {X : Type*} [NormedAddCommGroup X]
    {F : Set X} (hF : F ∈ finiteSets X) (v : X) :
    (fun x ↦ x - v) '' F ∈ finiteSets X :=
  ⟨hF.1.image _, hF.2.image _⟩

private lemma finiteSets_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Set X} (hF : F ∈ finiteSets X) (c : ℝ) :
    (fun x ↦ c • x) '' F ∈ finiteSets X :=
  ⟨hF.1.image _, hF.2.image _⟩

private lemma closedBoundedSets_trans {X : Type*} [NormedAddCommGroup X]
    {B : Set X} (hB : B ∈ closedBoundedSets X) (v : X) :
    (fun x ↦ x - v) '' B ∈ closedBoundedSets X := by
  refine ⟨hB.1.image _, (Homeomorph.subRight v).isClosed_image.mpr hB.2.1, ?_⟩
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦
    by simp [dist_eq_norm]).isBounded_image hB.2.2

private lemma closedBoundedSets_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : Set X} (hB : B ∈ closedBoundedSets X) {c : ℝ} (hc : 0 < c) :
    (fun x ↦ c • x) '' B ∈ closedBoundedSets X := by
  refine ⟨hB.1.image _, (Homeomorph.smulOfNeZero c hc.ne').isClosed_image.mpr hB.2.1, ?_⟩
  refine (LipschitzWith.of_dist_le_mul (K := ‖c‖₊) fun x y ↦ ?_).isBounded_image hB.2.2
  simp [dist_eq_norm, ← smul_sub, norm_smul]

private lemma chebyshevRadius_closure {X : Type*} [SeminormedAddCommGroup X]
    (x : X) {S : Set X} (hSne : S.Nonempty) (hSb : IsBounded S) :
    chebyshevRadius x (closure S) = chebyshevRadius x S := by
  refine le_antisymm ?_ ((chebyshevRadius_le_iff hSne hSb).mpr fun b hb ↦
    norm_sub_le_chebyshevRadius hSb.closure (subset_closure hb))
  refine (chebyshevRadius_le_iff hSne.closure hSb.closure).mpr fun b hb ↦ ?_
  have hsub : S ⊆ closedBall x (chebyshevRadius x S) := fun s hs ↦ by
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    exact norm_sub_le_chebyshevRadius hSb hs
  have hcl := isClosed_closedBall.closure_subset_iff.mpr hsub hb
  simpa only [mem_closedBall, dist_comm, dist_eq_norm] using hcl

private lemma chebyshevRadius_image_le {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ ≤ ‖x₁ - x₂‖)
    (x : X) {B : Set X} (hBne : B.Nonempty) (hBb : IsBounded B) :
    chebyshevRadius (f x) (f '' B) ≤ chebyshevRadius x B := by
  have hlip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hf a b
  refine (chebyshevRadius_le_iff (hBne.image f) (hlip.isBounded_image hBb)).mpr ?_
  rintro _ ⟨b, hb, rfl⟩
  exact (hf x b).trans (norm_sub_le_chebyshevRadius hBb hb)

private lemma chebyshevRadius_image_eq_of_isometry {X Y : Type*}
    [SeminormedAddCommGroup X] [SeminormedAddCommGroup Y]
    (f : X → Y) (hf : ∀ x₁ x₂, ‖f x₁ - f x₂‖ = ‖x₁ - x₂‖) (x : X) (B : Set X) :
    chebyshevRadius (f x) (f '' B) = chebyshevRadius x B := by
  simp only [chebyshevRadius_def, image_image]
  congr 1; ext r; simp only [mem_image]
  exact ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ (hf x b).symm⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hb, h ▸ hf x b⟩⟩

private lemma piLpTop_norm_le_iff {m : ℕ} {X : Type*} [NormedAddCommGroup X]
    {x : PiLp ∞ (fun _ : Fin m ↦ X)} {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i : Fin m, ‖x i‖ ≤ r := by
  rw [← PiLp.norm_ofLp, pi_norm_le_iff_of_nonneg hr]

end Helpers

section C0DirectSumResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The closed subspace `⨁_{c_0} Y` of `C0DirectSum ℝ (fun _ : ℕ ↦ X)` consisting of sequences
taking values in `Y`. -/
def c0Subspace (Y : Submodule ℝ X) : Submodule ℝ (C0DirectSum ℝ (fun _ : ℕ ↦ X)) where
  carrier := {x | ∀ n, x n ∈ Y}
  zero_mem' _ := Y.zero_mem
  add_mem' hx hy n := Y.add_mem (hx n) (hy n)
  smul_mem' c _ hx n := Y.smul_mem c (hx n)

/-- Membership characterization for `c0Subspace Y`. -/
@[simp]
theorem mem_c0Subspace_iff {Y : Submodule ℝ X} {x : C0DirectSum ℝ (fun _ : ℕ ↦ X)} :
    x ∈ c0Subspace Y ↔ ∀ n, x n ∈ Y :=
  Iff.rfl

/-- Definitional unfolding of `c0Subspace`. -/
theorem c0Subspace_def (Y : Submodule ℝ X) :
    (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X))) = {x | ∀ n, x n ∈ Y} := by
  ext x; exact mem_c0Subspace_iff

/-- `c0Subspace Y` is closed whenever `Y` is closed. -/
theorem isClosed_c0Subspace {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    IsClosed (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X))) := by
  have heq : (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X))) =
      ⋂ n : ℕ, (C0DirectSum.proj ℝ (fun _ : ℕ ↦ X) n) ⁻¹' (Y : Set X) := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun n ↦
    hYclosed.preimage (C0DirectSum.proj ℝ (fun _ : ℕ ↦ X) n).continuous

private lemma c0_backward {Y : Submodule ℝ X} {v : X} (hv : v ∈ Y) {F : Set X}
    (hF : F ∈ finiteSets X) {r₁ r₂ δ₁ δ₂ : ℝ} (hle : chebyshevRadius v F ≤ r₁ + r₂)
    (hinter : (ballIntersectionSet F r₂ ∩ (Y : Set X)).Nonempty)
    (hstep : ∀ v₀ ∈ c0Subspace Y, ∀ F₀ ∈ finiteSets (C0DirectSum ℝ (fun _ : ℕ ↦ X)),
      chebyshevRadius v₀ F₀ ≤ r₁ + r₂ →
      (ballIntersectionSet F₀ r₂ ∩ (c0Subspace Y : Set _)).Nonempty →
      ((c0Subspace Y : Set _) ∩ closedBall v₀ δ₁ ∩ ballIntersectionSet F₀ δ₂).Nonempty) :
    ((Y : Set X) ∩ closedBall v δ₁ ∩ ballIntersectionSet F δ₂).Nonempty := by
  obtain ⟨hFne, hFfin⟩ := hF
  let ι₀ : X →ₗᵢ[ℝ] C0DirectSum ℝ (fun _ : ℕ ↦ X) :=
    C0DirectSum.singleLI (𝕜 := ℝ) (X := fun _ : ℕ ↦ X) 0
  have hsingle0 : ∀ u : X, (ι₀ u) 0 = u := fun u ↦
    C0DirectSum.single_eq_same (𝕜 := ℝ) (X := fun _ : ℕ ↦ X) 0 u
  have hmemY : ∀ u ∈ Y, ι₀ u ∈ c0Subspace Y := fun u hu n ↦ by
    change (C0DirectSum.single (𝕜 := ℝ) (X := fun _ : ℕ ↦ X) 0 u) n ∈ Y
    by_cases hn : n = 0
    · subst hn; simpa using hu
    · simp [hn, Y.zero_mem]
  have hiso : ∀ a b : X, ‖ι₀ a - ι₀ b‖ = ‖a - b‖ := fun a b ↦ by rw [← map_sub, ι₀.norm_map]
  have hF₀ : ι₀ '' F ∈ finiteSets (C0DirectSum ℝ (fun _ : ℕ ↦ X)) := ⟨hFne.image _, hFfin.image _⟩
  obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
  obtain ⟨z, ⟨hzY, hzball⟩, hzS⟩ := hstep (ι₀ v) (hmemY v hv) (ι₀ '' F) hF₀
    ((chebyshevRadius_image_eq_of_isometry ι₀ hiso v F).trans_le hle)
    ⟨ι₀ y₀, (chebyshevRadius_image_eq_of_isometry ι₀ hiso y₀ F).trans_le hy₀S, hmemY y₀ hy₀Y⟩
  rw [mem_closedBall, dist_eq_norm] at hzball
  refine ⟨z 0, ⟨hzY 0, ?_⟩, (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm]
    calc ‖z 0 - v‖
      _ = ‖(z - ι₀ v) 0‖ := by rw [C0DirectSum.sub_apply, hsingle0]
      _ ≤ ‖z - ι₀ v‖ := C0DirectSum.norm_apply_le_norm (z - ι₀ v) 0
      _ ≤ δ₁ := hzball
  · calc ‖z 0 - b‖
      _ = ‖(z - ι₀ b) 0‖ := by rw [C0DirectSum.sub_apply, hsingle0]
      _ ≤ ‖z - ι₀ b‖ := C0DirectSum.norm_apply_le_norm (z - ι₀ b) 0
      _ ≤ δ₂ := (chebyshevRadius_le_iff hF₀.1 hF₀.2.isBounded).mp hzS (ι₀ b) ⟨b, hb, rfl⟩

/-- Theorem 2.10 (`main.tex:316-318`), property-$(R_1)$ part: `(X, Y, ℱ(X))` exhibits
property-$(R_1)$ if and only if `(⨁_{c_0} X, ⨁_{c_0} Y, ℱ(⨁_{c_0} X))` exhibits
property-$(R_1)$. -/
theorem hasPropertyR1_c0DirectSum_iff [CompleteSpace X] {Y : Submodule ℝ X}
    (hYclosed : IsClosed (Y : Set X)) :
    HasPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ X))
        (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X)))
        (finiteSets (C0DirectSum ℝ (fun _ : ℕ ↦ X))) := by
  have hY_set : (Y : Set X) ∈ closedConvexSets X := ⟨⟨0, Y.zero_mem⟩, hYclosed, Y.convex⟩
  have hY₀_set : (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X))) ∈
      closedConvexSets (C0DirectSum ℝ (fun _ : ℕ ↦ X)) :=
    ⟨⟨0, (c0Subspace Y).zero_mem⟩, isClosed_c0Subspace hYclosed, (c0Subspace Y).convex⟩
  constructor
  · intro hR1
    refine (hasPropertyR1_iff_strict hY₀_set
      (finiteSets_subset_closedBoundedSets (C0DirectSum ℝ (fun _ : ℕ ↦ X)))).mpr ?_
    intro y₀ hy₀ F hF r₁ r₂ hr₁ hr₂ hlt hinter
    obtain ⟨hFne, hFfin⟩ := hF
    obtain ⟨z₀, hz₀S, hz₀Y⟩ := hinter
    let slice : ℕ → Set X := fun n ↦ (fun x : C0DirectSum ℝ (fun _ : ℕ ↦ X) ↦ x n) '' F
    have hslice_mem : ∀ n, slice n ∈ finiteSets X := fun n ↦ ⟨hFne.image _, hFfin.image _⟩
    have hex_coord : ∀ n : ℕ,
        ∃ w ∈ (Y : Set X) ∩ closedBall (y₀ n) r₁ ∩ ballIntersectionSet (slice n) r₂, True := by
      intro n
      have hlip : ∀ a b : C0DirectSum ℝ (fun _ : ℕ ↦ X), ‖a n - b n‖ ≤ ‖a - b‖ := fun a b ↦ by
        rw [← C0DirectSum.sub_apply]; exact C0DirectSum.norm_apply_le_norm (a - b) n
      obtain ⟨w, hw⟩ :=
        (hasPropertyR1_iff_strict hY_set (finiteSets_subset_closedBoundedSets X)).mp
          hR1 (y₀ n) (hy₀ n) (slice n) (hslice_mem n) r₁ r₂ hr₁ hr₂
          ((chebyshevRadius_image_le _ hlip y₀ hFne hFfin.isBounded).trans_lt hlt)
          ⟨z₀ n, (chebyshevRadius_image_le _ hlip z₀ hFne hFfin.isBounded).trans hz₀S, hz₀Y n⟩
      exact ⟨w, hw, trivial⟩
    choose w hw _ using hex_coord
    have hev_y₀ : ∀ᶠ n : ℕ in atTop, ‖y₀ n‖ < r₁ :=
      (tendsto_order.mp (Nat.cofinite_eq_atTop ▸ y₀.tendsto_norm_cofinite)).2 r₁ hr₁
    have hev_F : ∀ᶠ n : ℕ in atTop, ∀ b ∈ F, ‖b n‖ < r₂ := by
      have hfin := (Filter.eventually_all_finset hFfin.toFinset).mpr fun b _ ↦
        (tendsto_order.mp (Nat.cofinite_eq_atTop ▸ b.tendsto_norm_cofinite)).2 r₂ hr₂
      exact hfin.mono fun n hn b hb ↦ hn b (hFfin.mem_toFinset.mpr hb)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_y₀.and hev_F)
    have hy_c0 : Tendsto (fun n : ℕ ↦ ‖if n < N then w n else 0‖) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp [not_lt.mpr hn]
    let y : C0DirectSum ℝ (fun _ : ℕ ↦ X) :=
      C0DirectSum.mk (fun n ↦ if n < N then w n else 0) hy_c0
    refine ⟨y, ⟨fun n ↦ ?_, ?_⟩, ?_⟩
    · change (if n < N then w n else 0) ∈ Y
      split_ifs
      · exact (hw n).1.1
      · exact Y.zero_mem
    · rw [mem_closedBall, dist_eq_norm, C0DirectSum.norm_le_iff hr₁.le]
      intro n; rw [C0DirectSum.sub_apply]
      change ‖(if n < N then w n else 0) - y₀ n‖ ≤ r₁
      split_ifs with hn
      · simpa only [mem_closedBall, dist_eq_norm] using (hw n).1.2
      · rw [zero_sub, norm_neg]; exact (hN n (not_lt.mp hn)).1.le
    · refine (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_
      rw [C0DirectSum.norm_le_iff hr₂.le]; intro n; rw [C0DirectSum.sub_apply]
      change ‖(if n < N then w n else 0) - b n‖ ≤ r₂
      split_ifs with hn
      · exact (chebyshevRadius_le_iff (hslice_mem n).1 (hslice_mem n).2.isBounded).mp
          (hw n).2 (b n) ⟨b, hb, rfl⟩
      · rw [zero_sub, norm_neg]; exact ((hN n (not_lt.mp hn)).2 b hb).le
  · intro hR1₀ v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε
    exact c0_backward hv hF hle hinter fun v₀ hv₀ F₀ hF₀ hle₀ hinter₀ ↦
      hR1₀ v₀ hv₀ F₀ hF₀ r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε

/-- Theorem 2.10 (`main.tex:316-318`), strong property-$(R_1)$ part: `(X, Y, ℱ(X))` exhibits
strong property-$(R_1)$ if and only if `(⨁_{c_0} X, ⨁_{c_0} Y, ℱ(⨁_{c_0} X))` exhibits
strong property-$(R_1)$. -/
theorem hasStrongPropertyR1_c0DirectSum_iff [CompleteSpace X] {Y : Submodule ℝ X}
    (hYclosed : IsClosed (Y : Set X)) :
    HasStrongPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasStrongPropertyR1 (C0DirectSum ℝ (fun _ : ℕ ↦ X))
        (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X)))
        (finiteSets (C0DirectSum ℝ (fun _ : ℕ ↦ X))) := by
  have hY₀closed : IsClosed (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X))) :=
    isClosed_c0Subspace hYclosed
  constructor
  · intro hSR1
    have hR1₀ := (hasPropertyR1_c0DirectSum_iff hYclosed).mp hSR1.hasPropertyR1
    have htfae := (hasStrongPropertyR1_tfae hY₀closed
      (finiteSets_subset_closedBoundedSets (C0DirectSum ℝ (fun _ : ℕ ↦ X)))
      (fun F hF v _ ↦ finiteSets_trans hF v)
      (fun F hF c _ ↦ finiteSets_smul hF c)).out 2 1
    refine htfae.mp ⟨hR1₀, ?_⟩
    intro F hF
    obtain ⟨hFne, hFfin⟩ := hF
    let slice : ℕ → Set X := fun n ↦ (fun x : C0DirectSum ℝ (fun _ : ℕ ↦ X) ↦ x n) '' F
    have hslice_mem : ∀ n, slice n ∈ finiteSets X := fun n ↦ ⟨hFne.image _, hFfin.image _⟩
    have hex_c : ∀ n : ℕ,
        ∃ y ∈ relChebyshevCenter ((Y : Set X) ∩ closedBall (0 : X) 1) (slice n), True := by
      intro n
      obtain ⟨y, hy⟩ := hSR1.hasRestrictedCenterProperty_closedBall hYclosed
        (finiteSets_subset_closedBoundedSets X) (slice n) (hslice_mem n)
      exact ⟨y, hy, trivial⟩
    choose y hy _ using hex_c
    let BY : Set X := (Y : Set X) ∩ closedBall (0 : X) 1
    have hy_bound : ∀ n : ℕ, ‖y n‖ ≤ 2 * chebyshevRadius (0 : X) (slice n) := by
      intro n
      obtain ⟨b₀, hb₀⟩ := (hslice_mem n).1
      have hrad_le : chebyshevRadius (y n) (slice n) ≤ chebyshevRadius (0 : X) (slice n) :=
        (hy n).2 ▸ relChebyshevRadius_le_chebyshevRadius
          (hslice_mem n).1 (hslice_mem n).2.isBounded
          ⟨Y.zero_mem, mem_closedBall_self zero_le_one⟩
      calc ‖y n‖
        _ = ‖(y n - b₀) + (b₀ - 0)‖ := by rw [sub_zero, sub_add_cancel]
        _ ≤ ‖y n - b₀‖ + ‖0 - b₀‖ := (norm_add_le _ _).trans_eq (by rw [norm_sub_rev b₀ 0])
        _ ≤ chebyshevRadius (y n) (slice n) + chebyshevRadius (0 : X) (slice n) :=
            add_le_add (norm_sub_le_chebyshevRadius (hslice_mem n).2.isBounded hb₀)
              (norm_sub_le_chebyshevRadius (hslice_mem n).2.isBounded hb₀)
        _ ≤ 2 * chebyshevRadius (0 : X) (slice n) := by linarith
    have hy_c0 : Tendsto (fun n : ℕ ↦ ‖y n‖) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hy_bound ?_
      have hrad_tendsto :
          Tendsto (fun n : ℕ ↦ chebyshevRadius (0 : X) (slice n)) atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have hfin := (Filter.eventually_all_finset hFfin.toFinset).mpr fun b _ ↦
          (tendsto_order.mp (Nat.cofinite_eq_atTop ▸ b.tendsto_norm_cofinite)).2
            (ε / 2) (half_pos hε)
        refine hfin.mono fun n hn ↦ ?_
        rw [Real.dist_eq, sub_zero, abs_of_nonneg
          (chebyshevRadius_nonneg (hslice_mem n).1 (hslice_mem n).2.isBounded)]
        refine ((chebyshevRadius_le_iff
          (hslice_mem n).1 (hslice_mem n).2.isBounded).mpr ?_).trans_lt (half_lt_self hε)
        rintro _ ⟨b, hb, rfl⟩
        rw [zero_sub, norm_neg]
        exact (hn b (hFfin.mem_toFinset.mpr hb)).le
      simpa only [mul_zero] using hrad_tendsto.const_mul 2
    let y₀ : C0DirectSum ℝ (fun _ : ℕ ↦ X) := C0DirectSum.mk y hy_c0
    let BY₀ : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X)) :=
      (c0Subspace Y : Set (C0DirectSum ℝ (fun _ : ℕ ↦ X))) ∩ closedBall 0 1
    have hBY₀ne : BY₀.Nonempty := ⟨0, (c0Subspace Y).zero_mem, mem_closedBall_self zero_le_one⟩
    have hy₀BY₀ : y₀ ∈ BY₀ := ⟨fun n ↦ (hy n).1.1, mem_closedBall_zero_iff.mpr
      ((C0DirectSum.norm_le_iff zero_le_one).mpr fun n ↦ mem_closedBall_zero_iff.mp (hy n).1.2)⟩
    refine ⟨y₀, hy₀BY₀, le_antisymm ?_
      (relChebyshevRadius_le_chebyshevRadius hFne hFfin.isBounded hy₀BY₀)⟩
    refine (le_relChebyshevRadius_iff hBY₀ne hFne hFfin.isBounded).mpr
      fun z hz ↦ (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_
    refine (C0DirectSum.norm_le_iff (chebyshevRadius_nonneg hFne hFfin.isBounded)).mpr fun n ↦ ?_
    rw [C0DirectSum.sub_apply]
    have hz_n : z n ∈ BY := ⟨hz.1 n, mem_closedBall_zero_iff.mpr
      ((C0DirectSum.norm_apply_le_norm z n).trans (mem_closedBall_zero_iff.mp hz.2))⟩
    calc ‖y n - b n‖
      _ ≤ chebyshevRadius (y n) (slice n) :=
          norm_sub_le_chebyshevRadius (hslice_mem n).2.isBounded ⟨b, hb, rfl⟩
      _ = relChebyshevRadius BY (slice n) := (hy n).2
      _ ≤ chebyshevRadius (z n) (slice n) :=
          relChebyshevRadius_le_chebyshevRadius (hslice_mem n).1 (hslice_mem n).2.isBounded hz_n
      _ ≤ chebyshevRadius z F :=
          chebyshevRadius_image_le (fun x : C0DirectSum ℝ (fun _ : ℕ ↦ X) ↦ x n) (fun a c ↦ by
            rw [← C0DirectSum.sub_apply]; exact C0DirectSum.norm_apply_le_norm (a - c) n)
            z hFne hFfin.isBounded
  · intro hSR1₀ v hv F hF r₁ r₂ hr₁ hr₂ hle hinter
    exact c0_backward hv hF hle hinter fun v₀ hv₀ F₀ hF₀ hle₀ hinter₀ ↦
      hSR1₀ v₀ hv₀ F₀ hF₀ r₁ r₂ hr₁ hr₂ hle₀ hinter₀

end C0DirectSumResults

section LpTopResults

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The closed subspace `⨁_{\ell_\infty} Y` of `lp (fun _ : ι ↦ X) ⊤` consisting of bounded
families taking values in `Y`. -/
def lpTopSubspace (ι : Type*) (Y : Submodule ℝ X) :
    Submodule ℝ (lp (fun _ : ι ↦ X) ⊤) where
  carrier := {x | ∀ i, x i ∈ Y}
  zero_mem' _ := Y.zero_mem
  add_mem' hx hy i := Y.add_mem (hx i) (hy i)
  smul_mem' c _ hx i := Y.smul_mem c (hx i)

/-- Membership characterization for `lpTopSubspace ι Y`. -/
@[simp]
theorem mem_lpTopSubspace_iff {ι : Type*} {Y : Submodule ℝ X}
    {x : lp (fun _ : ι ↦ X) ⊤} :
    x ∈ lpTopSubspace ι Y ↔ ∀ i, x i ∈ Y :=
  Iff.rfl

/-- Definitional unfolding of `lpTopSubspace`. -/
theorem lpTopSubspace_def (ι : Type*) (Y : Submodule ℝ X) :
    (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤)) = {x | ∀ i, x i ∈ Y} := by
  ext x; exact mem_lpTopSubspace_iff

/-- `lpTopSubspace ι Y` is closed whenever `Y` is closed. -/
theorem isClosed_lpTopSubspace (ι : Type*) {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    IsClosed (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤)) := by
  have heq : (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤)) =
      ⋂ i : ι, (fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) ⁻¹' (Y : Set X) := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ hYclosed.preimage (lp.lipschitzWith_one_eval ⊤ i).continuous

/-- The closed subspace `⨁_{\ell_\infty(m)} Y` of `PiLp ∞ (fun _ : Fin m ↦ X)` consisting of
`m`-tuples taking values in `Y`. -/
def piLpTopSubspace (m : ℕ) (Y : Submodule ℝ X) :
    Submodule ℝ (PiLp ∞ (fun _ : Fin m ↦ X)) where
  carrier := {x | ∀ i, x i ∈ Y}
  zero_mem' _ := Y.zero_mem
  add_mem' hx hy i := Y.add_mem (hx i) (hy i)
  smul_mem' c _ hx i := Y.smul_mem c (hx i)

/-- Membership characterization for `piLpTopSubspace m Y`. -/
@[simp]
theorem mem_piLpTopSubspace_iff {m : ℕ} {Y : Submodule ℝ X}
    {x : PiLp ∞ (fun _ : Fin m ↦ X)} :
    x ∈ piLpTopSubspace m Y ↔ ∀ i, x i ∈ Y :=
  Iff.rfl

/-- Definitional unfolding of `piLpTopSubspace`. -/
theorem piLpTopSubspace_def (m : ℕ) (Y : Submodule ℝ X) :
    (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X))) = {x | ∀ i, x i ∈ Y} := by
  ext x; exact mem_piLpTopSubspace_iff

/-- `piLpTopSubspace m Y` is closed whenever `Y` is closed. -/
theorem isClosed_piLpTopSubspace (m : ℕ) {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    IsClosed (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X))) := by
  have heq : (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X))) =
      ⋂ i : Fin m, (fun x : PiLp ∞ (fun _ : Fin m ↦ X) ↦ x i) ⁻¹' (Y : Set X) := by ext x; simp
  rw [heq]
  exact isClosed_iInter fun i ↦ hYclosed.preimage (PiLp.continuous_apply ∞ _ i)

private noncomputable def lpSingle {ι : Type*} (i₀ : ι) (x : X) : lp (fun _ : ι ↦ X) ⊤ := by
  classical
  exact lp.single (E := fun _ : ι ↦ X) ⊤ i₀ x

omit [NormedSpace ℝ X] in
private lemma lpSingle_isometry {ι : Type*} (i₀ : ι) :
    Isometry (lpSingle (X := X) i₀) := by
  classical
  exact lp.isometry_single (E := fun _ : ι ↦ X) (p := ⊤) i₀

omit [NormedSpace ℝ X] in
private lemma lpSingle_apply_self {ι : Type*} (i₀ : ι) (x : X) :
    lpSingle (X := X) i₀ x i₀ = x := by
  classical
  exact lp.single_apply_self (E := fun _ : ι ↦ X) ⊤ i₀ x

omit [NormedSpace ℝ X] in
private lemma lpSingle_apply_ne {ι : Type*} {i₀ i : ι} (hi : i ≠ i₀) (x : X) :
    lpSingle (X := X) i₀ x i = 0 := by
  classical
  exact lp.single_apply_ne (E := fun _ : ι ↦ X) ⊤ i₀ x hi

private lemma lpTop_forward [CompleteSpace X] (ι : Type*) {Y : Submodule ℝ X}
    (hYclosed : IsClosed (Y : Set X))
    {ℱX : Set (Set X)} (hℱX : ℱX ⊆ closedBoundedSets X)
    {ℱinf : Set (Set (lp (fun _ : ι ↦ X) ⊤))} (hℱinf : ℱinf ⊆ closedBoundedSets _)
    (hslice : ∀ B ∈ ℱinf, ∀ i : ι, closure ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B) ∈ ℱX)
    (hR1 : HasPropertyR1 X (Y : Set X) ℱX) :
    HasPropertyR1 (lp (fun _ : ι ↦ X) ⊤) (lpTopSubspace ι Y : Set _) ℱinf := by
  have hY_set : (Y : Set X) ∈ closedConvexSets X := ⟨⟨0, Y.zero_mem⟩, hYclosed, Y.convex⟩
  have hYinf_set : (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤)) ∈
      closedConvexSets (lp (fun _ : ι ↦ X) ⊤) :=
    ⟨⟨0, (lpTopSubspace ι Y).zero_mem⟩,
      isClosed_lpTopSubspace ι hYclosed, (lpTopSubspace ι Y).convex⟩
  refine (hasPropertyR1_iff_strict hYinf_set hℱinf).mpr fun
      y₀ hy₀ B hB r₁ r₂ hr₁ hr₂ hlt hinter ↦ ?_
  obtain ⟨hBne, _, hBb⟩ := hℱinf hB
  obtain ⟨z₀, hz₀S, hz₀Y⟩ := hinter
  let sl : ι → Set X := fun i ↦ closure ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B)
  have hsl_b : ∀ i, IsBounded ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B) := fun i ↦
    (lp.lipschitzWith_one_eval ⊤ i).isBounded_image hBb
  have hex : ∀ i : ι,
      ∃ w ∈ (Y : Set X) ∩ closedBall (y₀ i) r₁ ∩ ballIntersectionSet (sl i) r₂, True := by
    intro i
    have hrad : chebyshevRadius (y₀ i) (sl i) < r₁ + r₂ := by
      rw [chebyshevRadius_closure (y₀ i) (hBne.image _) (hsl_b i)]
      exact (chebyshevRadius_image_le _ (fun a b ↦ lp.norm_apply_le_norm top_ne_zero (a - b) i)
        y₀ hBne hBb).trans_lt hlt
    have hint : (ballIntersectionSet (sl i) r₂ ∩ (Y : Set X)).Nonempty := by
      refine ⟨z₀ i, ?_, hz₀Y i⟩
      change chebyshevRadius (z₀ i) (sl i) ≤ r₂
      rw [chebyshevRadius_closure (z₀ i) (hBne.image _) (hsl_b i)]
      exact (chebyshevRadius_image_le _ (fun a b ↦ lp.norm_apply_le_norm top_ne_zero (a - b) i)
        z₀ hBne hBb).trans hz₀S
    obtain ⟨w, hw⟩ := (hasPropertyR1_iff_strict hY_set hℱX).mp
      hR1 (y₀ i) (hy₀ i) (sl i) (hslice B hB i) r₁ r₂ hr₁ hr₂ hrad hint
    exact ⟨w, hw, trivial⟩
  choose w hw _ using hex
  have hw_mem : Memℓp w ⊤ := by
    refine memℓp_infty ⟨‖y₀‖ + r₁, ?_⟩
    rintro _ ⟨i, rfl⟩
    calc ‖w i‖ ≤ ‖y₀ i‖ + ‖w i - y₀ i‖ := norm_le_insert' (w i) (y₀ i)
      _ ≤ ‖y₀‖ + r₁ := add_le_add (lp.norm_apply_le_norm top_ne_zero y₀ i)
          (mem_closedBall_iff_norm.mp (hw i).1.2)
  refine ⟨⟨w, hw_mem⟩, ⟨fun i ↦ (hw i).1.1, mem_closedBall_iff_norm.mpr
    (lp.norm_le_of_forall_le hr₁.le fun i ↦ mem_closedBall_iff_norm.mp (hw i).1.2)⟩, ?_⟩
  refine (chebyshevRadius_le_iff hBne hBb).mpr fun b hb ↦
    lp.norm_le_of_forall_le hr₂.le fun i ↦ ?_
  exact (chebyshevRadius_le_iff (hBne.image _).closure (hsl_b i).closure).mp
    (hw i).2 (b i) (subset_closure ⟨b, hb, rfl⟩)

private lemma lpTop_rcp_closedBall [CompleteSpace X] (ι : Type*) {Y : Submodule ℝ X}
    (hYclosed : IsClosed (Y : Set X))
    {ℱX : Set (Set X)} (hℱX : ℱX ⊆ closedBoundedSets X)
    {ℱinf : Set (Set (lp (fun _ : ι ↦ X) ⊤))} (hℱinf : ℱinf ⊆ closedBoundedSets _)
    (hslice : ∀ B ∈ ℱinf, ∀ i : ι, closure ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B) ∈ ℱX)
    (hSR1 : HasStrongPropertyR1 X (Y : Set X) ℱX) :
    HasRestrictedCenterProperty (lp (fun _ : ι ↦ X) ⊤)
      ((lpTopSubspace ι Y : Set _) ∩ closedBall 0 1) ℱinf := by
  intro B hB
  obtain ⟨hBne, _, hBb⟩ := hℱinf hB
  let sl : ι → Set X := fun i ↦ closure ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B)
  have hsl_b : ∀ i, IsBounded ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B) := fun i ↦
    (lp.lipschitzWith_one_eval ⊤ i).isBounded_image hBb
  have hex : ∀ i : ι,
      ∃ y ∈ relChebyshevCenter ((Y : Set X) ∩ closedBall (0 : X) 1) (sl i), True := fun i ↦
    let ⟨y, hy⟩ := hSR1.hasRestrictedCenterProperty_closedBall hYclosed hℱX (sl i) (hslice B hB i)
    ⟨y, hy, trivial⟩
  choose y hy _ using hex
  have hy_mem : Memℓp y ⊤ := memℓp_infty ⟨1, by
    rintro _ ⟨i, rfl⟩; exact mem_closedBall_zero_iff.mp (hy i).1.2⟩
  let y₀ : lp (fun _ : ι ↦ X) ⊤ := ⟨y, hy_mem⟩
  let BYinf : Set (lp (fun _ : ι ↦ X) ⊤) :=
    (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤)) ∩ closedBall 0 1
  have hBYne : BYinf.Nonempty :=
    ⟨0, (lpTopSubspace ι Y).zero_mem, mem_closedBall_self zero_le_one⟩
  have hy₀BY : y₀ ∈ BYinf := ⟨fun i ↦ (hy i).1.1, mem_closedBall_zero_iff.mpr
    (lp.norm_le_of_forall_le zero_le_one fun i ↦ mem_closedBall_zero_iff.mp (hy i).1.2)⟩
  refine ⟨y₀, hy₀BY, le_antisymm ?_ (relChebyshevRadius_le_chebyshevRadius hBne hBb hy₀BY)⟩
  refine (le_relChebyshevRadius_iff hBYne hBne hBb).mpr fun z hz ↦ ?_
  refine (chebyshevRadius_le_iff hBne hBb).mpr fun b hb ↦
    lp.norm_le_of_forall_le (chebyshevRadius_nonneg hBne hBb) fun i ↦ ?_
  have hz_i : z i ∈ (Y : Set X) ∩ closedBall (0 : X) 1 := ⟨hz.1 i, mem_closedBall_zero_iff.mpr
    ((lp.norm_apply_le_norm top_ne_zero z i).trans (mem_closedBall_zero_iff.mp hz.2))⟩
  calc ‖y i - b i‖
    _ ≤ chebyshevRadius (y i) (sl i) :=
        norm_sub_le_chebyshevRadius (hsl_b i).closure (subset_closure ⟨b, hb, rfl⟩)
    _ = relChebyshevRadius ((Y : Set X) ∩ closedBall (0 : X) 1) (sl i) := (hy i).2
    _ ≤ chebyshevRadius (z i) (sl i) :=
        relChebyshevRadius_le_chebyshevRadius (hBne.image _).closure (hsl_b i).closure hz_i
    _ = chebyshevRadius (z i) ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' B) :=
        chebyshevRadius_closure (z i) (hBne.image _) (hsl_b i)
    _ ≤ chebyshevRadius z B :=
        chebyshevRadius_image_le _ (fun a c ↦ lp.norm_apply_le_norm top_ne_zero (a - c) i)
          z hBne hBb

private lemma lpTop_backward {ι : Type*} (i₀ : ι) {Y : Submodule ℝ X}
    {v : X} (hv : v ∈ Y) {B : Set X} (hBne : B.Nonempty) (hBb : IsBounded B)
    {r₁ r₂ δ₁ δ₂ : ℝ} (hle : chebyshevRadius v B ≤ r₁ + r₂)
    (hinter : (ballIntersectionSet B r₂ ∩ (Y : Set X)).Nonempty)
    (hstep : ∀ v₀ ∈ lpTopSubspace ι Y,
      chebyshevRadius v₀ (lpSingle (X := X) i₀ '' B) ≤ r₁ + r₂ →
      (ballIntersectionSet (lpSingle (X := X) i₀ '' B) r₂ ∩
        (lpTopSubspace ι Y : Set _)).Nonempty →
      ((lpTopSubspace ι Y : Set _) ∩ closedBall v₀ δ₁ ∩
        ballIntersectionSet (lpSingle (X := X) i₀ '' B) δ₂).Nonempty) :
    ((Y : Set X) ∩ closedBall v δ₁ ∩ ballIntersectionSet B δ₂).Nonempty := by
  let emb : X → lp (fun _ : ι ↦ X) ⊤ := lpSingle (X := X) i₀
  have hemb_norm : ∀ a b : X, ‖emb a - emb b‖ = ‖a - b‖ := fun a b ↦ by
    rw [← dist_eq_norm, (lpSingle_isometry (X := X) i₀).dist_eq, dist_eq_norm]
  have hmemY : ∀ u ∈ Y, emb u ∈ lpTopSubspace ι Y := fun u hu i ↦ by
    by_cases hi : i = i₀
    · subst hi; rw [lpSingle_apply_self]; exact hu
    · rw [lpSingle_apply_ne (X := X) hi]; exact Y.zero_mem
  have hB_b : IsBounded (emb '' B) :=
    (lpSingle_isometry (X := X) i₀).lipschitzWith.isBounded_image hBb
  obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
  obtain ⟨z, ⟨hzY, hzball⟩, hzS⟩ := hstep (emb v) (hmemY v hv)
    ((chebyshevRadius_image_eq_of_isometry emb hemb_norm v B).trans_le hle)
    ⟨emb y₀,
      (chebyshevRadius_image_eq_of_isometry emb hemb_norm y₀ B).trans_le hy₀S, hmemY y₀ hy₀Y⟩
  rw [mem_closedBall, dist_eq_norm] at hzball
  refine ⟨z i₀, ⟨hzY i₀, ?_⟩, (chebyshevRadius_le_iff hBne hBb).mpr fun b hb ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, ← lpSingle_apply_self (X := X) i₀ v]
    exact (lp.norm_apply_le_norm top_ne_zero (z - emb v) i₀).trans hzball
  · rw [← lpSingle_apply_self (X := X) i₀ b]
    exact (lp.norm_apply_le_norm top_ne_zero (z - emb b) i₀).trans
      ((chebyshevRadius_le_iff (hBne.image emb) hB_b).mp hzS (emb b) ⟨b, hb, rfl⟩)

/-- Theorem 2.11 (`\label{T5}`, `main.tex:345-347`), property-$(R_1)$ part: `(X, Y, ℬ(X))`
exhibits property-$(R_1)$ if and only if
`(⨁_{\ell_\infty} X, ⨁_{\ell_\infty} Y, ℬ(⨁_{\ell_\infty} X))` exhibits property-$(R_1)$. -/
theorem hasPropertyR1_lpTop_iff [CompleteSpace X] {ι : Type*} [Nonempty ι]
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasPropertyR1 X (Y : Set X) (closedBoundedSets X) ↔
      HasPropertyR1 (lp (fun _ : ι ↦ X) ⊤)
        (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤))
        (closedBoundedSets (lp (fun _ : ι ↦ X) ⊤)) := by
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨lpTop_forward ι hYclosed Subset.rfl Subset.rfl fun B hB i ↦
    ⟨(hB.1.image _).closure, isClosed_closure,
      ((lp.lipschitzWith_one_eval ⊤ i).isBounded_image hB.2.2).closure⟩,
    fun hR1inf v hv B hB r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_⟩
  have hB_cb : lpSingle (X := X) i₀ '' B ∈ closedBoundedSets _ :=
    ⟨hB.1.image _, (lpSingle_isometry (X := X) i₀).isClosedEmbedding.isClosedMap _ hB.2.1,
      (lpSingle_isometry (X := X) i₀).lipschitzWith.isBounded_image hB.2.2⟩
  exact lpTop_backward i₀ hv hB.1 hB.2.2 hle hinter fun v₀ hv₀ hle₀ hinter₀ ↦
    hR1inf v₀ hv₀ _ hB_cb r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε

/-- Theorem 2.11 (`\label{T5}`, `main.tex:345-347`), strong property-$(R_1)$ part: `(X, Y, ℬ(X))`
exhibits strong property-$(R_1)$ if and only if
`(⨁_{\ell_\infty} X, ⨁_{\ell_\infty} Y, ℬ(⨁_{\ell_\infty} X))` exhibits strong
property-$(R_1)$. -/
theorem hasStrongPropertyR1_lpTop_iff [CompleteSpace X] {ι : Type*} [Nonempty ι]
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasStrongPropertyR1 X (Y : Set X) (closedBoundedSets X) ↔
      HasStrongPropertyR1 (lp (fun _ : ι ↦ X) ⊤)
        (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤))
        (closedBoundedSets (lp (fun _ : ι ↦ X) ⊤)) := by
  let i₀ : ι := Classical.arbitrary ι
  constructor
  · intro hSR1
    have htfae := (hasStrongPropertyR1_tfae (isClosed_lpTopSubspace ι hYclosed) Subset.rfl
      (fun B hB v _ ↦ closedBoundedSets_trans hB v)
      (fun B hB _ hc ↦ closedBoundedSets_smul hB hc)).out 2 1
    refine htfae.mp
      ⟨(hasPropertyR1_lpTop_iff hYclosed).mp hSR1.hasPropertyR1,
        lpTop_rcp_closedBall ι hYclosed Subset.rfl Subset.rfl (fun B hB i ↦
          ⟨(hB.1.image _).closure, isClosed_closure,
            ((lp.lipschitzWith_one_eval ⊤ i).isBounded_image hB.2.2).closure⟩) hSR1⟩
  · intro hSR1inf v hv B hB r₁ r₂ hr₁ hr₂ hle hinter
    have hB_cb : lpSingle (X := X) i₀ '' B ∈ closedBoundedSets _ :=
      ⟨hB.1.image _, (lpSingle_isometry (X := X) i₀).isClosedEmbedding.isClosedMap _ hB.2.1,
        (lpSingle_isometry (X := X) i₀).lipschitzWith.isBounded_image hB.2.2⟩
    exact lpTop_backward i₀ hv hB.1 hB.2.2 hle hinter fun v₀ hv₀ hle₀ hinter₀ ↦
      hSR1inf v₀ hv₀ _ hB_cb r₁ r₂ hr₁ hr₂ hle₀ hinter₀

/-- Finite-set version of Theorem 2.11 (`\label{T5}`) for property-$(R_1)$ on
`lp (fun _ : ι ↦ X) ⊤`. -/
theorem hasPropertyR1_lpTop_finiteSets_iff [CompleteSpace X] {ι : Type*} [Nonempty ι]
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasPropertyR1 (lp (fun _ : ι ↦ X) ⊤)
        (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤))
        (finiteSets (lp (fun _ : ι ↦ X) ⊤)) := by
  let i₀ : ι := Classical.arbitrary ι
  have hslice : ∀ F ∈ finiteSets (lp (fun _ : ι ↦ X) ⊤), ∀ i : ι,
      closure ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' F) ∈ finiteSets X := fun F hF i ↦ by
    rw [(hF.2.image _).isClosed.closure_eq]
    exact ⟨hF.1.image _, hF.2.image _⟩
  refine ⟨lpTop_forward ι hYclosed (finiteSets_subset_closedBoundedSets X)
    (finiteSets_subset_closedBoundedSets _) hslice,
    fun hR1inf v hv F hF r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦ ?_⟩
  have hF_fin : lpSingle (X := X) i₀ '' F ∈ finiteSets _ :=
    ⟨hF.1.image _, hF.2.image _⟩
  exact lpTop_backward i₀ hv hF.1 hF.2.isBounded hle hinter fun v₀ hv₀ hle₀ hinter₀ ↦
    hR1inf v₀ hv₀ _ hF_fin r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε

/-- Finite-set version of Theorem 2.11 (`\label{T5}`) for strong property-$(R_1)$ on
`lp (fun _ : ι ↦ X) ⊤`. -/
theorem hasStrongPropertyR1_lpTop_finiteSets_iff [CompleteSpace X] {ι : Type*} [Nonempty ι]
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasStrongPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasStrongPropertyR1 (lp (fun _ : ι ↦ X) ⊤)
        (lpTopSubspace ι Y : Set (lp (fun _ : ι ↦ X) ⊤))
        (finiteSets (lp (fun _ : ι ↦ X) ⊤)) := by
  let i₀ : ι := Classical.arbitrary ι
  have hslice : ∀ F ∈ finiteSets (lp (fun _ : ι ↦ X) ⊤), ∀ i : ι,
      closure ((fun x : lp (fun _ : ι ↦ X) ⊤ ↦ x i) '' F) ∈ finiteSets X := fun F hF i ↦ by
    rw [(hF.2.image _).isClosed.closure_eq]
    exact ⟨hF.1.image _, hF.2.image _⟩
  constructor
  · intro hSR1
    have htfae := (hasStrongPropertyR1_tfae (isClosed_lpTopSubspace ι hYclosed)
      (finiteSets_subset_closedBoundedSets _)
      (fun F hF v _ ↦ finiteSets_trans hF v)
      (fun F hF c _ ↦ finiteSets_smul hF c)).out 2 1
    refine htfae.mp
      ⟨(hasPropertyR1_lpTop_finiteSets_iff hYclosed).mp hSR1.hasPropertyR1,
        lpTop_rcp_closedBall ι hYclosed (finiteSets_subset_closedBoundedSets X)
          (finiteSets_subset_closedBoundedSets _) hslice hSR1⟩
  · intro hSR1inf v hv F hF r₁ r₂ hr₁ hr₂ hle hinter
    have hF_fin : lpSingle (X := X) i₀ '' F ∈ finiteSets _ :=
      ⟨hF.1.image _, hF.2.image _⟩
    exact lpTop_backward i₀ hv hF.1 hF.2.isBounded hle hinter fun v₀ hv₀ hle₀ hinter₀ ↦
      hSR1inf v₀ hv₀ _ hF_fin r₁ r₂ hr₁ hr₂ hle₀ hinter₀

private lemma piLpTop_backward {m : ℕ} (hm : 0 < m) {Y : Submodule ℝ X}
    {v : X} (hv : v ∈ Y) {F : Set X} (hF : F ∈ finiteSets X)
    {r₁ r₂ δ₁ δ₂ : ℝ} (hle : chebyshevRadius v F ≤ r₁ + r₂)
    (hinter : (ballIntersectionSet F r₂ ∩ (Y : Set X)).Nonempty)
    (hstep : ∀ v₀ ∈ piLpTopSubspace m Y, ∀ F₀ ∈ finiteSets (PiLp ∞ (fun _ : Fin m ↦ X)),
      chebyshevRadius v₀ F₀ ≤ r₁ + r₂ →
      (ballIntersectionSet F₀ r₂ ∩ (piLpTopSubspace m Y : Set _)).Nonempty →
      ((piLpTopSubspace m Y : Set _) ∩ closedBall v₀ δ₁ ∩ ballIntersectionSet F₀ δ₂).Nonempty) :
    ((Y : Set X) ∩ closedBall v δ₁ ∩ ballIntersectionSet F δ₂).Nonempty := by
  obtain ⟨hFne, hFfin⟩ := hF
  let i₀ : Fin m := ⟨0, hm⟩
  let emb : X → PiLp ∞ (fun _ : Fin m ↦ X) := PiLp.single (β := fun _ : Fin m ↦ X) ∞ i₀
  have hemb_norm : ∀ a b : X, ‖emb a - emb b‖ = ‖a - b‖ := fun a b ↦ by
    rw [← PiLp.single_sub, PiLp.norm_single]
  have hmemY : ∀ u ∈ Y, emb u ∈ piLpTopSubspace m Y := fun u hu i ↦ by
    change PiLp.single (β := fun _ : Fin m ↦ X) ∞ i₀ u i ∈ Y
    by_cases hi : i = i₀
    · subst hi; simp [hu]
    · simp [hi, Y.zero_mem]
  have hF_m : emb '' F ∈ finiteSets (PiLp ∞ (fun _ : Fin m ↦ X)) := ⟨hFne.image _, hFfin.image _⟩
  obtain ⟨y₀, hy₀S, hy₀Y⟩ := hinter
  obtain ⟨z, ⟨hzY, hzball⟩, hzS⟩ := hstep (emb v) (hmemY v hv) (emb '' F) hF_m
    ((chebyshevRadius_image_eq_of_isometry emb hemb_norm v F).trans_le hle)
    ⟨emb y₀,
      (chebyshevRadius_image_eq_of_isometry emb hemb_norm y₀ F).trans_le hy₀S, hmemY y₀ hy₀Y⟩
  rw [mem_closedBall, dist_eq_norm] at hzball
  refine ⟨z i₀, ⟨hzY i₀, ?_⟩, (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, ← PiLp.single_eq_same (β := fun _ : Fin m ↦ X) ∞ i₀ v]
    exact (PiLp.norm_apply_le (z - emb v) i₀).trans hzball
  · rw [← PiLp.single_eq_same (β := fun _ : Fin m ↦ X) ∞ i₀ b]
    exact (PiLp.norm_apply_le (z - emb b) i₀).trans
      ((chebyshevRadius_le_iff hF_m.1 hF_m.2.isBounded).mp hzS (emb b) ⟨b, hb, rfl⟩)

/-- Forward implication of Remark 2.12 (`main.tex:349-354`) for property-$(R_1)$ on finite
$\ell_\infty$-sums `PiLp ∞ (fun _ : Fin m ↦ X)` (holds for all `m : ℕ`). -/
theorem hasPropertyR1_piLpTop_finiteSets [CompleteSpace X] (m : ℕ)
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X))
    (hR1 : HasPropertyR1 X (Y : Set X) (finiteSets X)) :
    HasPropertyR1 (PiLp ∞ (fun _ : Fin m ↦ X))
      (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X)))
      (finiteSets (PiLp ∞ (fun _ : Fin m ↦ X))) := by
  have hY_set : (Y : Set X) ∈ closedConvexSets X := ⟨⟨0, Y.zero_mem⟩, hYclosed, Y.convex⟩
  have hYm_set : (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X))) ∈
      closedConvexSets (PiLp ∞ (fun _ : Fin m ↦ X)) :=
    ⟨⟨0, (piLpTopSubspace m Y).zero_mem⟩, isClosed_piLpTopSubspace m hYclosed,
      (piLpTopSubspace m Y).convex⟩
  refine (hasPropertyR1_iff_strict hYm_set
    (finiteSets_subset_closedBoundedSets (PiLp ∞ (fun _ : Fin m ↦ X)))).mpr ?_
  intro y₀ hy₀ F hF r₁ r₂ hr₁ hr₂ hlt hinter
  obtain ⟨hFne, hFfin⟩ := hF
  obtain ⟨z₀, hz₀S, hz₀Y⟩ := hinter
  let sl : Fin m → Set X := fun i ↦ (fun x : PiLp ∞ (fun _ : Fin m ↦ X) ↦ x i) '' F
  have hsl : ∀ i, sl i ∈ finiteSets X := fun i ↦ ⟨hFne.image _, hFfin.image _⟩
  have hcoord_lip : ∀ (i : Fin m) (a b : PiLp ∞ (fun _ : Fin m ↦ X)), ‖a i - b i‖ ≤ ‖a - b‖ :=
    fun i a b ↦ by rw [← PiLp.sub_apply]; exact PiLp.norm_apply_le (a - b) i
  have hex : ∀ i : Fin m,
      ∃ w ∈ (Y : Set X) ∩ closedBall (y₀ i) r₁ ∩ ballIntersectionSet (sl i) r₂, True := fun i ↦
    let ⟨w, hw⟩ := (hasPropertyR1_iff_strict hY_set (finiteSets_subset_closedBoundedSets X)).mp
      hR1 (y₀ i) (hy₀ i) (sl i) (hsl i) r₁ r₂ hr₁ hr₂
      ((chebyshevRadius_image_le _ (hcoord_lip i) y₀ hFne hFfin.isBounded).trans_lt hlt)
      ⟨z₀ i, (chebyshevRadius_image_le _ (hcoord_lip i) z₀ hFne hFfin.isBounded).trans hz₀S,
        hz₀Y i⟩
    ⟨w, hw, trivial⟩
  choose w hw _ using hex
  refine ⟨WithLp.toLp ∞ w, ⟨fun i ↦ (hw i).1.1, mem_closedBall_iff_norm.mpr
    ((piLpTop_norm_le_iff hr₁.le).mpr fun i ↦ ?_)⟩, ?_⟩
  · rw [PiLp.sub_apply, PiLp.toLp_apply]
    exact mem_closedBall_iff_norm.mp (hw i).1.2
  · refine (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦
      (piLpTop_norm_le_iff hr₂.le).mpr fun i ↦ ?_
    rw [PiLp.sub_apply, PiLp.toLp_apply]
    exact (chebyshevRadius_le_iff (hsl i).1 (hsl i).2.isBounded).mp (hw i).2 (b i) ⟨b, hb, rfl⟩

/-- Remark 2.12 (`main.tex:349-354`), property-$(R_1)$ equivalence on finite $\ell_\infty$-sums
`PiLp ∞ (fun _ : Fin m ↦ X)` for `0 < m`. -/
theorem hasPropertyR1_piLpTop_finiteSets_iff [CompleteSpace X] {m : ℕ} (hm : 0 < m)
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasPropertyR1 (PiLp ∞ (fun _ : Fin m ↦ X))
        (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X)))
        (finiteSets (PiLp ∞ (fun _ : Fin m ↦ X))) :=
  ⟨hasPropertyR1_piLpTop_finiteSets m hYclosed, fun hR1m _ hv _ hF r₁ r₂ hr₁ hr₂ hle hinter ε hε ↦
    piLpTop_backward hm hv hF hle hinter fun v₀ hv₀ F₀ hF₀ hle₀ hinter₀ ↦
      hR1m v₀ hv₀ F₀ hF₀ r₁ r₂ hr₁ hr₂ hle₀ hinter₀ ε hε⟩

/-- Forward implication of Remark 2.12 (`main.tex:349-354`) for strong property-$(R_1)$ on
finite $\ell_\infty$-sums `PiLp ∞ (fun _ : Fin m ↦ X)` (holds for all `m : ℕ`). -/
theorem hasStrongPropertyR1_piLpTop_finiteSets [CompleteSpace X] (m : ℕ)
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X))
    (hSR1 : HasStrongPropertyR1 X (Y : Set X) (finiteSets X)) :
    HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin m ↦ X))
      (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X)))
      (finiteSets (PiLp ∞ (fun _ : Fin m ↦ X))) := by
  have htfae := (hasStrongPropertyR1_tfae (isClosed_piLpTopSubspace m hYclosed)
    (finiteSets_subset_closedBoundedSets (PiLp ∞ (fun _ : Fin m ↦ X)))
    (fun F hF v _ ↦ finiteSets_trans hF v)
    (fun F hF c _ ↦ finiteSets_smul hF c)).out 2 1
  refine htfae.mp ⟨hasPropertyR1_piLpTop_finiteSets m hYclosed hSR1.hasPropertyR1, fun F hF ↦ ?_⟩
  obtain ⟨hFne, hFfin⟩ := hF
  let sl : Fin m → Set X := fun i ↦ (fun x : PiLp ∞ (fun _ : Fin m ↦ X) ↦ x i) '' F
  have hsl : ∀ i, sl i ∈ finiteSets X := fun i ↦ ⟨hFne.image _, hFfin.image _⟩
  have hcoord_lip : ∀ (i : Fin m) (a b : PiLp ∞ (fun _ : Fin m ↦ X)), ‖a i - b i‖ ≤ ‖a - b‖ :=
    fun i a b ↦ by rw [← PiLp.sub_apply]; exact PiLp.norm_apply_le (a - b) i
  have hex : ∀ i : Fin m,
      ∃ y ∈ relChebyshevCenter ((Y : Set X) ∩ closedBall (0 : X) 1) (sl i), True := fun i ↦
    let ⟨y, hy⟩ := hSR1.hasRestrictedCenterProperty_closedBall hYclosed
      (finiteSets_subset_closedBoundedSets X) (sl i) (hsl i)
    ⟨y, hy, trivial⟩
  choose y hy _ using hex
  let BYm : Set (PiLp ∞ (fun _ : Fin m ↦ X)) :=
    (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X))) ∩ closedBall 0 1
  have hBYmne : BYm.Nonempty :=
    ⟨0, (piLpTopSubspace m Y).zero_mem, mem_closedBall_self zero_le_one⟩
  have hy₀BY : WithLp.toLp ∞ y ∈ BYm := ⟨fun i ↦ (hy i).1.1, mem_closedBall_zero_iff.mpr
    ((piLpTop_norm_le_iff zero_le_one).mpr fun i ↦ by
      rw [PiLp.toLp_apply]; exact mem_closedBall_zero_iff.mp (hy i).1.2)⟩
  refine ⟨WithLp.toLp ∞ y, hy₀BY, le_antisymm ?_
    (relChebyshevRadius_le_chebyshevRadius hFne hFfin.isBounded hy₀BY)⟩
  refine (le_relChebyshevRadius_iff hBYmne hFne hFfin.isBounded).mpr
    fun z hz ↦ (chebyshevRadius_le_iff hFne hFfin.isBounded).mpr fun b hb ↦ ?_
  refine (piLpTop_norm_le_iff (chebyshevRadius_nonneg hFne hFfin.isBounded)).mpr fun i ↦ ?_
  rw [PiLp.sub_apply, PiLp.toLp_apply]
  have hz_i : z i ∈ (Y : Set X) ∩ closedBall (0 : X) 1 := ⟨hz.1 i, mem_closedBall_zero_iff.mpr
    ((PiLp.norm_apply_le z i).trans (mem_closedBall_zero_iff.mp hz.2))⟩
  calc ‖y i - b i‖
    _ ≤ chebyshevRadius (y i) (sl i) :=
        norm_sub_le_chebyshevRadius (hsl i).2.isBounded ⟨b, hb, rfl⟩
    _ = relChebyshevRadius ((Y : Set X) ∩ closedBall (0 : X) 1) (sl i) := (hy i).2
    _ ≤ chebyshevRadius (z i) (sl i) :=
        relChebyshevRadius_le_chebyshevRadius (hsl i).1 (hsl i).2.isBounded hz_i
    _ ≤ chebyshevRadius z F :=
        chebyshevRadius_image_le _ (hcoord_lip i) z hFne hFfin.isBounded

/-- Remark 2.12 (`main.tex:349-354`), strong property-$(R_1)$ equivalence on finite
$\ell_\infty$-sums `PiLp ∞ (fun _ : Fin m ↦ X)` for `0 < m`. -/
theorem hasStrongPropertyR1_piLpTop_finiteSets_iff [CompleteSpace X] {m : ℕ} (hm : 0 < m)
    {Y : Submodule ℝ X} (hYclosed : IsClosed (Y : Set X)) :
    HasStrongPropertyR1 X (Y : Set X) (finiteSets X) ↔
      HasStrongPropertyR1 (PiLp ∞ (fun _ : Fin m ↦ X))
        (piLpTopSubspace m Y : Set (PiLp ∞ (fun _ : Fin m ↦ X)))
        (finiteSets (PiLp ∞ (fun _ : Fin m ↦ X))) :=
  ⟨hasStrongPropertyR1_piLpTop_finiteSets m hYclosed,
    fun hSR1m _ hv _ hF r₁ r₂ hr₁ hr₂ hle hinter ↦
      piLpTop_backward hm hv hF hle hinter fun v₀ hv₀ F₀ hF₀ hle₀ hinter₀ ↦
        hSR1m v₀ hv₀ F₀ hF₀ r₁ r₂ hr₁ hr₂ hle₀ hinter₀⟩

end LpTopResults

end Papers.arxiv_2207_09623
