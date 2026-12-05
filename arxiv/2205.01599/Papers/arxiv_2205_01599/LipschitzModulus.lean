module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Fabian, A. Ioffe, and J. P. Revalski,
"A general scheme for separably reducible properties", arXiv:2205.01599 (v1),
https://arxiv.org/abs/2205.01599. Original paper copyright (c) 2022 M. Fabian, A. Ioffe, and
J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Topology.EMetricSpace.LipschitzDerivative
public import Papers.arxiv_2205_01599.SubspaceScheme

/-!
# Separable Reducibility of Continuity and the Lipschitz Modulus

This module applies the general separable determinacy scheme to real-valued functions on metric
spaces and real normed spaces, establishing separable reducibility by rich families for pointwise
lower and upper limits (`Filter.liminf`, `Filter.limsup`), pointwise continuity and punctured
limits, open-ball difference-quotient suprema (`ballLipschitzSup`), and the local Lipschitz
modulus (`TauCeti.localLipschitzDeriv`), together with a concrete infinite-dimensional
non-separable witness on `lp (fun _ : ℝ ↦ ℝ) 2`. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_01599.isRichFamily_ball_sInf_sSup_eq`: richness of the family of closed
  separable subsets `Y ⊆ X` preserving both `sInf` and `sSup` of `(f · : EReal)` on all open
  balls centered in `Y`.
- `Papers.arxiv_2205_01599.exists_richFamily_liminf_limsup_continuousAt`,
  `Papers.arxiv_2205_01599.exists_richFamily_continuousAt_iff`,
  `Papers.arxiv_2205_01599.exists_richFamily_tendsto_punctured_iff`: separable reducibility by a
  rich family of pointwise `liminf`, `limsup`, limit at `x` (both unpunctured and punctured), and
  `ContinuousAt` for `f : X → ℝ`.
- `Papers.arxiv_2205_01599.ballLipschitzSup`, `Papers.arxiv_2205_01599.ballLipschitzSup_def`,
  `Papers.arxiv_2205_01599.ballLipschitzSup_mono`,
  `Papers.arxiv_2205_01599.ballLipschitzSup_const`,
  `Papers.arxiv_2205_01599.ballLipschitzSup_subsingleton`,
  `Papers.arxiv_2205_01599.ballLipschitzSup_le_coe_iff_lipschitzOnWith`,
  `Papers.arxiv_2205_01599.ballLipschitzSup_domRestrict_eq_inter`: open-ball
  difference-quotient supremum in `ℝ≥0∞`, its equivalence with `LipschitzOnWith`, and its
  restriction identity on `Y ∩ Metric.ball x.1 r`.
- `Papers.arxiv_2205_01599.isRichFamily_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.exists_richFamily_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.exists_richFamily_ballLipschitzSup_inter`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.exists_richSubspaceFamily_ballLipschitzSup`: separable reducibility
  of open-ball difference-quotient suprema by rich subset and subspace families.
- `Papers.arxiv_2205_01599.localLipschitzDeriv_eq_iInf_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_eq_sInf_ball`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_mul_left`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_norm_zero`: infimum characterizations, local
  Lipschitz equivalence, and positive and negative evaluations of `TauCeti.localLipschitzDeriv`.
- `Papers.arxiv_2205_01599.exists_richFamily_localLipschitzDeriv`,
  `Papers.arxiv_2205_01599.exists_richSubspaceFamily_localLipschitzDeriv`: separable reducibility
  of `TauCeti.localLipschitzDeriv` by rich families of closed separable subsets and linear
  subspaces.
- `Papers.arxiv_2205_01599.localLipschitzDeriv_norm_zero_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_proper_subspace_localLipschitzDeriv_norm_lp_real_two`:
  evaluation of `TauCeti.localLipschitzDeriv` for the norm on `lp (fun _ : ℝ ↦ ℝ) 2` and
  existence of a nontrivial proper closed separable linear subspace preserving it everywhere.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 3, Theorem 3.1 (lines 285–298, separable reducibility of `liminf`, `limsup`, and
  continuity): `Papers.arxiv_2205_01599.isRichFamily_ball_sInf_sSup_eq`,
  `Papers.arxiv_2205_01599.exists_richFamily_liminf_limsup_continuousAt`,
  `Papers.arxiv_2205_01599.exists_richFamily_continuousAt_iff`,
  `Papers.arxiv_2205_01599.exists_richFamily_tendsto_punctured_iff`.
- Section 3, Proposition 3.2 (lines 302–320, open-ball difference-quotient suprema):
  `Papers.arxiv_2205_01599.ballLipschitzSup`,
  `Papers.arxiv_2205_01599.ballLipschitzSup_domRestrict_eq_inter`,
  `Papers.arxiv_2205_01599.isRichFamily_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.exists_richFamily_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.exists_richFamily_ballLipschitzSup_inter`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.exists_richSubspaceFamily_ballLipschitzSup`.
- Section 3, equation (line 324) & Theorem 3.3 (lines 322–359, local Lipschitz modulus and its
  separable reducibility): `TauCeti.localLipschitzDeriv`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_eq_iInf_ballLipschitzSup`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_eq_sInf_ball`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith`,
  `Papers.arxiv_2205_01599.exists_richFamily_localLipschitzDeriv`.
- Section 3, Remark 3.4 (lines 361–365, reduction to closed separable linear subspaces):
  `Papers.arxiv_2205_01599.exists_richSubspaceFamily_localLipschitzDeriv`,
  `Papers.arxiv_2205_01599.localLipschitzDeriv_norm_zero_lp_real_two`,
  `Papers.arxiv_2205_01599.exists_proper_subspace_localLipschitzDeriv_norm_lp_real_two`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01599

open Filter Set TopologicalSpace
open scoped Topology NNReal ENNReal

section PrivateHelpers

private lemma countable_pos_rat_subtype :
    ({r : {r : ℝ // 0 < r} | ∃ q : ℚ, (q : ℝ) = r.1}).Countable := by
  have heq : {r : {r : ℝ // 0 < r} | ∃ q : ℚ, (q : ℝ) = r.1} =
      Subtype.val ⁻¹' Set.range ((↑) : ℚ → ℝ) := by
    ext r
    simp
  rw [heq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).preimage Subtype.val_injective

private lemma gc_toENNReal_coe :
    GaloisConnection EReal.toENNReal ((↑) : ℝ≥0∞ → EReal) := by
  intro x y
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc
      x ≤ max 0 x := le_max_right 0 x
      _ = (x.toENNReal : EReal) := EReal.coe_toENNReal_eq_max.symm
      _ ≤ (y : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr h
  · simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal h

private lemma toENNReal_sSup_image_coe {α : Type*} (g : α → ℝ) (S : Set α) :
    (sSup ((fun a ↦ (g a : EReal)) '' S)).toENNReal =
      sSup ((fun a ↦ ENNReal.ofReal (g a)) '' S) := by
  rw [gc_toENNReal_coe.l_sSup, iSup_image, sSup_image]
  rfl

private lemma liminf_nhds_eq_iSup_sInf_ball {Z : Type*} [PseudoMetricSpace Z]
    (g : Z → EReal) (z : Z) :
    Filter.liminf g (𝓝 z) = ⨆ (r : ℝ) (_ : 0 < r), sInf (g '' Metric.ball z r) := by
  rw [Metric.nhds_basis_ball.liminf_eq_iSup_iInf]
  simp only [sInf_image]

private lemma limsup_nhds_eq_iInf_sSup_ball {Z : Type*} [PseudoMetricSpace Z]
    (g : Z → EReal) (z : Z) :
    Filter.limsup g (𝓝 z) = ⨅ (r : ℝ) (_ : 0 < r), sSup (g '' Metric.ball z r) := by
  rw [Metric.nhds_basis_ball.limsup_eq_iInf_iSup]
  simp only [sSup_image]

private lemma tendsto_nhds_iff_liminf_limsup_ereal {Z : Type*} [TopologicalSpace Z]
    (g : Z → ℝ) (z : Z) (a : ℝ) :
    Tendsto g (𝓝 z) (𝓝 a) ↔
      Filter.liminf (fun y ↦ (g y : EReal)) (𝓝 z) = (a : EReal) ∧
        Filter.limsup (fun y ↦ (g y : EReal)) (𝓝 z) = (a : EReal) := by
  rw [← EReal.tendsto_coe]
  exact ⟨fun h ↦ ⟨h.liminf_eq, h.limsup_eq⟩,
    fun ⟨hinf, hsup⟩ ↦ tendsto_of_liminf_eq_limsup hinf hsup⟩

private lemma image_subtype_ball_eq_inter {X β : Type*} [PseudoMetricSpace X]
    (g : X → β) (Y : Set X) (x : Y) (r : ℝ) :
    (fun y : Y ↦ g y.1) '' Metric.ball x r = g '' (Y ∩ Metric.ball x.1 r) := by
  ext b
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.1, ⟨y.2, by simpa only [Metric.mem_ball, Subtype.dist_eq] using hy⟩, rfl⟩
  · rintro ⟨u, ⟨huY, huB⟩, rfl⟩
    exact ⟨⟨u, huY⟩, by simpa only [Metric.mem_ball, Subtype.dist_eq] using huB, rfl⟩

end PrivateHelpers

section ContinuityReduction

/-- For any real-valued function `f` on a metric space `X`, the family of closed separable subsets
`Y ⊆ X` that preserve both the extended-real infimum and the extended-real supremum of `f` on every
open ball `Metric.ball x r` (`r > 0`) centered at `x ∈ Y` upon intersecting with `Y` is a rich
family. -/
public theorem isRichFamily_ball_sInf_sSup_eq {X : Type*} [MetricSpace X] (f : X → ℝ) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ x ∈ Y, ∀ r : ℝ, 0 < r →
        sInf ((fun u ↦ (f u : EReal)) '' Metric.ball x r) =
          sInf ((fun u ↦ (f u : EReal)) '' (Y ∩ Metric.ball x r)) ∧
        sSup ((fun u ↦ (f u : EReal)) '' Metric.ball x r) =
          sSup ((fun u ↦ (f u : EReal)) '' (Y ∩ Metric.ball x r))} := by
  have hinf := isRichFamily_inf_eq_one
    (P := {r : ℝ // 0 < r})
    (G := fun z ↦ Metric.ball z.1 z.2.1)
    (Φ := fun q ↦ (f q.2 : EReal))
    countable_pos_rat_subtype
    (fun z ↦ ⟨z.1, Metric.mem_ball_self z.2.2⟩)
    (fun _ p _ hu _ hx ↦ exists_pos_rat_ball_seq p.2 hu hx)
    (fun _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ ↦ le_of_eq tendsto_const_nhds.liminf_eq.symm)
  have hsup := isRichFamily_sup_eq_one
    (P := {r : ℝ // 0 < r})
    (G := fun z ↦ Metric.ball z.1 z.2.1)
    (Φ := fun q ↦ (f q.2 : EReal))
    countable_pos_rat_subtype
    (fun z ↦ ⟨z.1, Metric.mem_ball_self z.2.2⟩)
    (fun _ p _ hu _ hx ↦ exists_pos_rat_ball_seq p.2 hu hx)
    (fun _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ ↦ Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl))
  convert hinf.inter hsup using 1
  ext Y
  refine ⟨fun ⟨hY_cl, hY_sep, hY_eq⟩ ↦ ⟨⟨hY_cl, hY_sep, fun x hx p ↦ ?_⟩,
      ⟨hY_cl, hY_sep, fun x hx p ↦ ?_⟩⟩,
    fun ⟨⟨hY_cl, hY_sep, hY_inf⟩, ⟨_, _, hY_sup⟩⟩ ↦ ⟨hY_cl, hY_sep, fun x hx r hr ↦
      ⟨(hY_inf x hx ⟨r, hr⟩).2, (hY_sup x hx ⟨r, hr⟩).2⟩⟩⟩
  · exact ⟨⟨x, hx, Metric.mem_ball_self p.2⟩, (hY_eq x hx p.1 p.2).1⟩
  · exact ⟨⟨x, hx, Metric.mem_ball_self p.2⟩, (hY_eq x hx p.1 p.2).2⟩

/-- Every real-valued function `f` on a metric space `X` admits a rich family `ℛ` of closed
separable subsets such that for every `Y ∈ ℛ` and every `x : Y`, the extended-real `liminf` and
`limsup` of `f` at `x.1` in `X` agree with those of `f` restricted to `Y` at `x`, and `f` tends to
`f x.1` along `𝓝 x.1` if and only if `Y.domRestrict f` tends to `f x.1` along `𝓝 x`. -/
public theorem exists_richFamily_liminf_limsup_continuousAt
    {X : Type*} [MetricSpace X] (f : X → ℝ) :
    ∃ ℛ : Set (Set X), IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ x : Y,
        Filter.liminf (fun y ↦ (f y : EReal)) (𝓝 x.1) =
          Filter.liminf (fun y : Y ↦ (f y.1 : EReal)) (𝓝 x) ∧
        Filter.limsup (fun y ↦ (f y : EReal)) (𝓝 x.1) =
          Filter.limsup (fun y : Y ↦ (f y.1 : EReal)) (𝓝 x) ∧
        (Tendsto f (𝓝 x.1) (𝓝 (f x.1)) ↔
          Tendsto (Y.domRestrict f) (𝓝 x) (𝓝 (f x.1))) := by
  refine ⟨_, isRichFamily_ball_sInf_sSup_eq f, fun Y hY x ↦ ?_⟩
  have hinf : Filter.liminf (fun y ↦ (f y : EReal)) (𝓝 x.1) =
      Filter.liminf (fun y : Y ↦ (f y.1 : EReal)) (𝓝 x) := by
    rw [liminf_nhds_eq_iSup_sInf_ball, liminf_nhds_eq_iSup_sInf_ball]
    refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
    rw [image_subtype_ball_eq_inter (fun u ↦ (f u : EReal)) Y x r]
    exact (hY.2.2 x.1 x.2 r hr).1
  have hsup : Filter.limsup (fun y ↦ (f y : EReal)) (𝓝 x.1) =
      Filter.limsup (fun y : Y ↦ (f y.1 : EReal)) (𝓝 x) := by
    rw [limsup_nhds_eq_iInf_sSup_ball, limsup_nhds_eq_iInf_sSup_ball]
    refine iInf_congr fun r ↦ iInf_congr fun hr ↦ ?_
    rw [image_subtype_ball_eq_inter (fun u ↦ (f u : EReal)) Y x r]
    exact (hY.2.2 x.1 x.2 r hr).2
  refine ⟨hinf, hsup, ?_⟩
  rw [tendsto_nhds_iff_liminf_limsup_ereal, tendsto_nhds_iff_liminf_limsup_ereal]
  simp only [Set.domRestrict_apply, hinf, hsup]

/-- Every real-valued function `f` on a metric space `X` admits a rich family `ℛ` of closed
separable subsets such that for every `Y ∈ ℛ` and every `x : Y`, `f` is continuous at `x.1` in `X`
if and only if `Y.domRestrict f` is continuous at `x` in `Y`. -/
public theorem exists_richFamily_continuousAt_iff
    {X : Type*} [MetricSpace X] (f : X → ℝ) :
    ∃ ℛ : Set (Set X), IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ x : Y, ContinuousAt f x.1 ↔ ContinuousAt (Y.domRestrict f) x := by
  obtain ⟨ℛ, hℛ, h⟩ := exists_richFamily_liminf_limsup_continuousAt f
  exact ⟨ℛ, hℛ, fun Y hY x ↦ (h Y hY x).2.2⟩

/-- Every real-valued function `f` on a metric space `X` admits a rich family `ℛ` of closed
separable subsets such that for every `Y ∈ ℛ` and every `x : Y`, `f` tends to `f x.1` along the
punctured neighbourhood filter `𝓝[≠] x.1` if and only if `Y.domRestrict f` tends to `f x.1` along
`𝓝[≠] x`. -/
public theorem exists_richFamily_tendsto_punctured_iff
    {X : Type*} [MetricSpace X] (f : X → ℝ) :
    ∃ ℛ : Set (Set X), IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ x : Y,
        Tendsto f (𝓝[≠] x.1) (𝓝 (f x.1)) ↔
          Tendsto (Y.domRestrict f) (𝓝[≠] x) (𝓝 (f x.1)) := by
  obtain ⟨ℛ, hℛ, h⟩ := exists_richFamily_continuousAt_iff f
  refine ⟨ℛ, hℛ, fun Y hY x ↦ ?_⟩
  simpa only [← continuousWithinAt_compl_self, ContinuousWithinAt,
    Set.domRestrict_apply] using h Y hY x

end ContinuityReduction

section BallLipschitzSup

/-- The supremum in `ℝ≥0∞` of all difference quotients `|f u₁ - f u₂| / dist u₁ u₂` over distinct
pairs of points `u₁ ≠ u₂` in the open ball `Metric.ball x r`. -/
@[expose] public noncomputable def ballLipschitzSup {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  sSup {q : ℝ≥0∞ | ∃ u₁ ∈ Metric.ball x r, ∃ u₂ ∈ Metric.ball x r,
    u₁ ≠ u₂ ∧ q = ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂)}

/-- Definitional expansion of `ballLipschitzSup`. -/
public theorem ballLipschitzSup_def {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (x : X) (r : ℝ) :
    ballLipschitzSup f x r =
      sSup {q : ℝ≥0∞ | ∃ u₁ ∈ Metric.ball x r, ∃ u₂ ∈ Metric.ball x r,
        u₁ ≠ u₂ ∧ q = ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂)} :=
  rfl

/-- `ballLipschitzSup f x r` is monotone with respect to the radius `r`. -/
public theorem ballLipschitzSup_mono {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) (x : X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ballLipschitzSup f x r₁ ≤ ballLipschitzSup f x r₂ := by
  refine sSup_le_sSup ?_
  rintro _ ⟨u₁, hu₁, u₂, hu₂, hne, rfl⟩
  exact ⟨u₁, Metric.ball_subset_ball hr hu₁, u₂, Metric.ball_subset_ball hr hu₂, hne, rfl⟩

/-- On any pseudometric space, `ballLipschitzSup` of a constant function vanishes. -/
@[simp]
public theorem ballLipschitzSup_const {X : Type*} [PseudoMetricSpace X]
    (c : ℝ) (x : X) (r : ℝ) :
    ballLipschitzSup (fun _ ↦ c) x r = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨_, _, _, _, _, rfl⟩
  simp

/-- On a subsingleton pseudometric space, `ballLipschitzSup` vanishes identically. -/
public theorem ballLipschitzSup_subsingleton {X : Type*} [PseudoMetricSpace X] (hX : Subsingleton X)
    (f : X → ℝ) (x : X) (r : ℝ) :
    ballLipschitzSup f x r = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨u₁, _, u₂, _, hne, _⟩
  exact (hne (hX.elim u₁ u₂)).elim

/-- On a metric space `X`, `ballLipschitzSup f x r ≤ K` for `K : ℝ≥0` if and only if `f` is
`K`-Lipschitz on `Metric.ball x r`. -/
public theorem ballLipschitzSup_le_coe_iff_lipschitzOnWith {X : Type*} [MetricSpace X]
    (f : X → ℝ) (x : X) (r : ℝ) (K : ℝ≥0) :
    ballLipschitzSup f x r ≤ (K : ℝ≥0∞) ↔ LipschitzOnWith K f (Metric.ball x r) := by
  rw [ballLipschitzSup_def, lipschitzOnWith_iff_dist_le_mul, sSup_le_iff]
  refine ⟨fun h u₁ hu₁ u₂ hu₂ ↦ ?_, fun h _ ⟨u₁, hu₁, u₂, hu₂, hne, hq⟩ ↦ ?_⟩
  · rcases eq_or_ne u₁ u₂ with rfl | hne
    · simp
    · have hq := h _ ⟨u₁, hu₁, u₂, hu₂, hne, rfl⟩
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff K.coe_nonneg,
        div_le_iff₀ (dist_pos.mpr hne)] at hq
      rwa [Real.dist_eq]
  · subst hq
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ (dist_pos.mpr hne), ← Real.dist_eq]
    exact h u₁ hu₁ u₂ hu₂

/-- For any subset `Y : Set X` and point `x : Y`, `ballLipschitzSup (Y.domRestrict f) x r` equals
the supremum of `ENNReal.ofReal (|f u₁ -
  f u₂| / dist u₁ u₂)` over distinct `u₁, u₂ ∈ Y ∩ ball x.1 r`. -/
public theorem ballLipschitzSup_domRestrict_eq_inter {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (Y : Set X) (x : Y) (r : ℝ) :
    ballLipschitzSup (Y.domRestrict f) x r =
      sSup {q : ℝ≥0∞ | ∃ u₁ ∈ Y ∩ Metric.ball x.1 r, ∃ u₂ ∈ Y ∩ Metric.ball x.1 r,
        u₁ ≠ u₂ ∧ q = ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂)} := by
  rw [ballLipschitzSup_def]
  congr 1
  ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨y₁, hy₁, y₂, hy₂, hne, rfl⟩
    refine ⟨y₁.1, ⟨y₁.2, by simpa only [Metric.mem_ball, Subtype.dist_eq] using hy₁⟩,
      y₂.1, ⟨y₂.2, by simpa only [Metric.mem_ball, Subtype.dist_eq] using hy₂⟩,
      Subtype.ext_iff.not.mp hne, ?_⟩
    simp only [Set.domRestrict_apply, Subtype.dist_eq]
  · rintro ⟨u₁, ⟨hu₁Y, hu₁B⟩, u₂, ⟨hu₂Y, hu₂B⟩, hne, rfl⟩
    refine ⟨⟨u₁, hu₁Y⟩, by simpa only [Metric.mem_ball, Subtype.dist_eq] using hu₁B,
      ⟨u₂, hu₂Y⟩, by simpa only [Metric.mem_ball, Subtype.dist_eq] using hu₂B,
      fun h ↦ hne (congrArg Subtype.val h), ?_⟩
    simp only [Set.domRestrict_apply, Subtype.dist_eq]

private lemma ballLipschitzSup_domRestrict_le {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (Y : Set X) (x : Y) (r : ℝ) :
    ballLipschitzSup (Y.domRestrict f) x r ≤ ballLipschitzSup f x.1 r := by
  rw [ballLipschitzSup_domRestrict_eq_inter]
  refine sSup_le_sSup ?_
  rintro _ ⟨u₁, ⟨_, hu₁⟩, u₂, ⟨_, hu₂⟩, hne, rfl⟩
  exact ⟨u₁, hu₁, u₂, hu₂, hne, rfl⟩

private lemma ballLipschitzSup_domRestrict_le_domRestrict {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) {Y₁ Y₂ : Set X} {x₁ : Y₁} {x₂ : Y₂} {r₁ r₂ : ℝ}
    (hY : Y₁ ⊆ Y₂) (hB : Metric.ball x₁.1 r₁ ⊆ Metric.ball x₂.1 r₂) :
    ballLipschitzSup (Y₁.domRestrict f) x₁ r₁ ≤ ballLipschitzSup (Y₂.domRestrict f) x₂ r₂ := by
  rw [ballLipschitzSup_domRestrict_eq_inter, ballLipschitzSup_domRestrict_eq_inter]
  refine sSup_le_sSup ?_
  rintro _ ⟨u₁, ⟨hu₁Y, hu₁B⟩, u₂, ⟨hu₂Y, hu₂B⟩, hne, rfl⟩
  exact ⟨u₁, ⟨hY hu₁Y, hB hu₁B⟩, u₂, ⟨hY hu₂Y, hB hu₂B⟩, hne, rfl⟩

private lemma ballLipschitzSup_eq_toENNReal_sSup {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (x : X) (r : ℝ) :
    ballLipschitzSup f x r =
      (sSup ((fun u : Fin 2 → X ↦
        (((|f (u 0) - f (u 1)| / dist (u 0) (u 1)) : ℝ) : EReal)) ''
        {u : Fin 2 → X |
          u 0 ≠ u 1 ∧ u 0 ∈ Metric.ball x r ∧ u 1 ∈ Metric.ball x r})).toENNReal := by
  rw [toENNReal_sSup_image_coe, ballLipschitzSup_def]
  congr 1
  ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, hu₁, u₂, hu₂, hne, rfl⟩
    exact ⟨fun i ↦ if i = 0 then u₁ else u₂, ⟨hne, hu₁, hu₂⟩, rfl⟩
  · rintro ⟨u, ⟨hne, hu₀, hu₁⟩, rfl⟩
    exact ⟨u 0, hu₀, u 1, hu₁, hne, rfl⟩

private lemma ballLipschitzSup_domRestrict_eq_toENNReal_sSup {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) (Y : Set X) (x : Y) (r : ℝ) :
    ballLipschitzSup (Y.domRestrict f) x r =
      (sSup ((fun u : Fin 2 → X ↦
        (((|f (u 0) - f (u 1)| / dist (u 0) (u 1)) : ℝ) : EReal)) ''
        ((Set.pi Set.univ fun _ : Fin 2 ↦ Y) ∩
          {u : Fin 2 → X |
            u 0 ≠ u 1 ∧ u 0 ∈ Metric.ball x.1 r ∧ u 1 ∈ Metric.ball x.1 r}))).toENNReal := by
  rw [toENNReal_sSup_image_coe, ballLipschitzSup_domRestrict_eq_inter]
  congr 1
  ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨u₁, ⟨hu₁Y, hu₁B⟩, u₂, ⟨hu₂Y, hu₂B⟩, hne, rfl⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨fun i ↦ if i = 0 then u₁ else u₂,
      ⟨fun k _ ↦ by dsimp only; split_ifs <;> [exact hu₁Y; exact hu₂Y], hne, hu₁B, hu₂B⟩, ?_⟩
    simp only [↓reduceIte, h10]
  · rintro ⟨u, ⟨huY, hne, hu₀, hu₁⟩, rfl⟩
    exact ⟨u 0, ⟨huY 0 trivial, hu₀⟩, u 1, ⟨huY 1 trivial, hu₁⟩, hne, rfl⟩

private lemma ballLipschitzSup_closure_iUnion_eq {X : Type*} [PseudoMetricSpace X]
    (f : X → ℝ) {Yseq : ℕ → Set X}
    (hYseq : ∀ n, ∀ (x : Yseq n) (r : ℝ), 0 < r →
      ballLipschitzSup f x.1 r = ballLipschitzSup ((Yseq n).domRestrict f) x r)
    (x : closure (⋃ n, Yseq n)) {r : ℝ} (hr : 0 < r) :
    ballLipschitzSup f x.1 r =
      ballLipschitzSup ((closure (⋃ n, Yseq n)).domRestrict f) x r := by
  refine le_antisymm (sSup_le ?_)
    (ballLipschitzSup_domRestrict_le f (closure (⋃ n, Yseq n)) x r)
  rintro _ ⟨u₁, hu₁, u₂, hu₂, hne, rfl⟩
  obtain ⟨xSeq, hxSeq_mem, hxSeq_lim⟩ := mem_closure_iff_seq_limit.mp x.2
  obtain ⟨rSeq, _, _, hsub, hmem⟩ := exists_pos_rat_ball_sub_seq hr hxSeq_lim
  obtain ⟨k, hu₁_k, hu₂_k, hsub_k⟩ := ((hmem u₁ hu₁).and ((hmem u₂ hu₂).and hsub)).exists
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hxSeq_mem k)
  let xk : Yseq n := ⟨xSeq k, hn⟩
  have hle₁ : ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂) ≤
      ballLipschitzSup f xk.1 (rSeq k).1 :=
    le_sSup ⟨u₁, hu₁_k, u₂, hu₂_k, hne, rfl⟩
  have hY_sub : Yseq n ⊆ closure (⋃ m, Yseq m) :=
    (Set.subset_iUnion Yseq n).trans subset_closure
  calc
    ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂)
      ≤ ballLipschitzSup f xk.1 (rSeq k).1 := hle₁
    _ = ballLipschitzSup ((Yseq n).domRestrict f) xk (rSeq k).1 :=
      hYseq n xk (rSeq k).1 (rSeq k).2
    _ ≤ ballLipschitzSup ((closure (⋃ m, Yseq m)).domRestrict f) x r :=
      ballLipschitzSup_domRestrict_le_domRestrict f hY_sub hsub_k

/-- For any real-valued function `f` on a metric space `X`, the family of closed separable subsets
`Y ⊆ X` preserving `ballLipschitzSup` on every open ball centered at a point of `Y` is a rich
family. -/
public theorem isRichFamily_ballLipschitzSup {X : Type*} [MetricSpace X] (f : X → ℝ) :
    IsRichFamily {Y : Set X | IsClosed Y ∧ IsSeparable Y ∧
      ∀ (x : Y) (r : ℝ), 0 < r →
        ballLipschitzSup f x.1 r = ballLipschitzSup (Y.domRestrict f) x r} := by
  have hgen := isRichFamily_sup_eq_of_general
    (P := {r : ℝ // 0 < r})
    (l := 2)
    (G := fun z ↦
      {u : Fin 2 → X | u 0 ≠ u 1 ∧ u 0 ∈ Metric.ball z.1 z.2.1 ∧ u 1 ∈ Metric.ball z.1 z.2.1})
    (Φ := fun q ↦ (((|f (q.2 0) - f (q.2 1)| / dist (q.2 0) (q.2 1)) : ℝ) : EReal))
    countable_pos_rat_subtype
    (fun x p u ⟨hne, hu₀, hu₁⟩ xSeq hx ↦ by
      obtain ⟨rSeq, hrat, htend, hsub, hmem⟩ := exists_pos_rat_ball_sub_seq p.2 hx
      refine ⟨rSeq, hrat, htend, ((hmem (u 0) hu₀).and ((hmem (u 1) hu₁).and hsub)).mono ?_⟩
      rintro n ⟨hu₀_n, hu₁_n, hsub_n⟩
      exact ⟨⟨hne, hu₀_n, hu₁_n⟩, fun v ⟨hv_ne, hv₀, hv₁⟩ ↦ ⟨hv_ne, hsub_n hv₀, hsub_n hv₁⟩⟩)
    (fun _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ ↦ Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl))
  refine isRichFamily_iff.mpr ⟨fun _ hY ↦ ⟨hY.1, hY.2.1⟩, fun Y₀ hY₀ ↦ ?_, fun Yseq _ hYseq ↦ ?_⟩
  · obtain ⟨Y, ⟨hY_cl, hY_sep, hY_eq⟩, hsub⟩ := hgen.exists_superset hY₀
    refine ⟨Y, ⟨hY_cl, hY_sep, fun x r hr ↦ ?_⟩, hsub⟩
    rw [ballLipschitzSup_eq_toENNReal_sSup, ballLipschitzSup_domRestrict_eq_toENNReal_sSup,
      (hY_eq x.1 x.2 ⟨r, hr⟩).2]
  · refine ⟨isClosed_closure,
      (IsSeparable.iUnion fun n ↦ (hYseq n).2.1).closure,
      fun x r hr ↦ ballLipschitzSup_closure_iUnion_eq f (fun n ↦ (hYseq n).2.2) x hr⟩

/-- Every real-valued function `f` on a metric space `X` admits a rich family `ℛ` of closed
separable subsets preserving `ballLipschitzSup` on every open ball centered in `Y ∈ ℛ`. -/
public theorem exists_richFamily_ballLipschitzSup {X : Type*} [MetricSpace X] (f : X → ℝ) :
    ∃ ℛ : Set (Set X), IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ (x : Y) (r : ℝ), 0 < r →
        ballLipschitzSup f x.1 r = ballLipschitzSup (Y.domRestrict f) x r :=
  ⟨_, isRichFamily_ballLipschitzSup f, fun _ hY ↦ hY.2.2⟩

/-- Explicit intersection-supremum form of `exists_richFamily_ballLipschitzSup`: every `f : X → ℝ`
admits a rich family `ℛ` such that for every `Y ∈ ℛ`, `x : Y`, and `r > 0`, the supremum of
difference quotients on `Metric.ball x.1 r` equals that on `Y ∩ Metric.ball x.1 r`. -/
public theorem exists_richFamily_ballLipschitzSup_inter
    {X : Type*} [MetricSpace X] (f : X → ℝ) :
    ∃ ℛ : Set (Set X), IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ (x : Y) (r : ℝ), 0 < r →
        sSup {q : ℝ≥0∞ | ∃ u₁ ∈ Metric.ball x.1 r, ∃ u₂ ∈ Metric.ball x.1 r,
          u₁ ≠ u₂ ∧ q = ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂)} =
        sSup {q : ℝ≥0∞ | ∃ u₁ ∈ Y ∩ Metric.ball x.1 r, ∃ u₂ ∈ Y ∩ Metric.ball x.1 r,
          u₁ ≠ u₂ ∧ q = ENNReal.ofReal (|f u₁ - f u₂| / dist u₁ u₂)} := by
  obtain ⟨ℛ, hℛ, hball⟩ := exists_richFamily_ballLipschitzSup f
  refine ⟨ℛ, hℛ, fun Y hY x r hr ↦ ?_⟩
  rw [← ballLipschitzSup_def, ← ballLipschitzSup_domRestrict_eq_inter]
  exact hball Y hY x r hr

private lemma ballLipschitzSup_submodule_eq_domRestrict
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (W : Submodule ℝ E) (x : W) (r : ℝ) :
    ballLipschitzSup (fun w : W ↦ f w.1) x r =
      ballLipschitzSup ((W : Set E).domRestrict f) ⟨x.1, x.2⟩ r :=
  rfl

/-- For any real-valued function `f` on a real normed space `E`, the family of closed separable
linear subspaces `W : Submodule ℝ E` preserving `ballLipschitzSup` on every open ball centered at
a vector in `W` is a rich subspace family. -/
public theorem isRichSubspaceFamily_ballLipschitzSup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) :
    IsRichSubspaceFamily {W : Submodule ℝ E |
      IsClosed (W : Set E) ∧ IsSeparable (W : Set E) ∧
      ∀ (x : W) (r : ℝ), 0 < r →
        ballLipschitzSup f x.1 r = ballLipschitzSup (fun w : W ↦ f w.1) x r} := by
  have hgen := isRichSubspaceFamily_sup_eq_of_general
    (P := {r : ℝ // 0 < r})
    (l := 2)
    (G := fun z ↦
      {u : Fin 2 → E | u 0 ≠ u 1 ∧ u 0 ∈ Metric.ball z.1 z.2.1 ∧ u 1 ∈ Metric.ball z.1 z.2.1})
    (Φ := fun q ↦ (((|f (q.2 0) - f (q.2 1)| / dist (q.2 0) (q.2 1)) : ℝ) : EReal))
    countable_pos_rat_subtype
    (fun x p u ⟨hne, hu₀, hu₁⟩ xSeq hx ↦ by
      obtain ⟨rSeq, hrat, htend, hsub, hmem⟩ := exists_pos_rat_ball_sub_seq p.2 hx
      refine ⟨rSeq, hrat, htend, ((hmem (u 0) hu₀).and ((hmem (u 1) hu₁).and hsub)).mono ?_⟩
      rintro n ⟨hu₀_n, hu₁_n, hsub_n⟩
      exact ⟨⟨hne, hu₀_n, hu₁_n⟩, fun v ⟨hv_ne, hv₀, hv₁⟩ ↦ ⟨hv_ne, hsub_n hv₀, hsub_n hv₁⟩⟩)
    (fun _ _ _ _ _ ↦ tendsto_const_nhds)
    (fun _ _ _ _ _ ↦ Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ le_rfl))
  refine isRichSubspaceFamily_iff.mpr ⟨fun _ hW ↦ ⟨hW.1, hW.2.1⟩, fun W₀ hW₀ ↦ ?_,
    fun Wseq hmono hWseq ↦ ?_⟩
  · obtain ⟨W, ⟨hW_cl, hW_sep, hW_eq⟩, hle⟩ := hgen.exists_le hW₀
    refine ⟨W, ⟨hW_cl, hW_sep, fun x r hr ↦ ?_⟩, hle⟩
    rw [ballLipschitzSup_submodule_eq_domRestrict, ballLipschitzSup_eq_toENNReal_sSup,
      ballLipschitzSup_domRestrict_eq_toENNReal_sSup, (hW_eq x.1 x.2 ⟨r, hr⟩).2]
  · refine ⟨(⨆ n, Wseq n).isClosed_topologicalClosure, ?_, fun x r hr ↦ ?_⟩
    · rw [Submodule.coe_topologicalClosure_iSup_of_monotone hmono]
      exact (IsSeparable.iUnion fun n ↦ (hWseq n).2.1).closure
    · rw [ballLipschitzSup_submodule_eq_domRestrict]
      have hcoe := Submodule.coe_topologicalClosure_iSup_of_monotone hmono
      let xSet : closure (⋃ n, (Wseq n : Set E)) := ⟨x.1, hcoe ▸ x.2⟩
      have heq := ballLipschitzSup_closure_iUnion_eq f
        (Yseq := fun n ↦ (Wseq n : Set E))
        (fun n y s hs ↦ by
          rw [← ballLipschitzSup_submodule_eq_domRestrict]
          exact (hWseq n).2.2 ⟨y.1, y.2⟩ s hs)
        xSet hr
      refine heq.trans ?_
      exact le_antisymm
        (ballLipschitzSup_domRestrict_le_domRestrict f
          (x₁ := xSet) (x₂ := (⟨x.1, x.2⟩ : ((⨆ n, Wseq n).topologicalClosure : Set E)))
          hcoe.symm.subset Subset.rfl)
        (ballLipschitzSup_domRestrict_le_domRestrict f
          (x₁ := (⟨x.1, x.2⟩ : ((⨆ n, Wseq n).topologicalClosure : Set E))) (x₂ := xSet)
          hcoe.subset Subset.rfl)

/-- Every real-valued function `f` on a real normed space `E` admits a rich subspace family `ℛ` of
closed separable linear subspaces preserving `ballLipschitzSup` on every open ball centered
in `W ∈ ℛ`. -/
public theorem exists_richSubspaceFamily_ballLipschitzSup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) :
    ∃ ℛ : Set (Submodule ℝ E), IsRichSubspaceFamily ℛ ∧
      ∀ W ∈ ℛ, ∀ (x : W) (r : ℝ), 0 < r →
        ballLipschitzSup f x.1 r = ballLipschitzSup (fun w : W ↦ f w.1) x r :=
  ⟨_, isRichSubspaceFamily_ballLipschitzSup f, fun _ hW ↦ hW.2.2⟩

end BallLipschitzSup

section LocalLipschitzDerivReduction

/-- On a metric space `X`, the local Lipschitz derivative `TauCeti.localLipschitzDeriv f x` equals
the infimum of `ballLipschitzSup f x r` over all positive radii `r > 0`. -/
public theorem localLipschitzDeriv_eq_iInf_ballLipschitzSup {X : Type*} [MetricSpace X]
    (f : X → ℝ) (x : X) :
    TauCeti.localLipschitzDeriv f x = ⨅ r > (0 : ℝ), ballLipschitzSup f x r := by
  rw [TauCeti.localLipschitzDeriv_eq_iInf_ball]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ iSup₂_le fun v hv ↦ iSup_le fun hne ↦ ?_
    rw [edist_dist, edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos (dist_pos.mpr hne)]
    exact le_sSup ⟨u, hu, v, hv, hne, rfl⟩
  · refine sSup_le ?_
    rintro _ ⟨u, hu, v, hv, hne, rfl⟩
    rw [ENNReal.ofReal_div_of_pos (dist_pos.mpr hne), ← Real.dist_eq, ← edist_dist, ← edist_dist]
    exact le_iSup₂_of_le u hu (le_iSup₂_of_le v hv (le_iSup_of_le hne le_rfl))

/-- On a metric space `X`, `TauCeti.localLipschitzDeriv f x` equals the infimum in `ℝ≥0∞` of all
constants `ENNReal.ofReal c` (`c > 0`) for which `ballLipschitzSup f x r ≤ ENNReal.ofReal c` on
some open ball `Metric.ball x r` (`r > 0`). -/
public theorem localLipschitzDeriv_eq_sInf_ball {X : Type*} [MetricSpace X]
    (f : X → ℝ) (x : X) :
    TauCeti.localLipschitzDeriv f x =
      sInf {C : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ C = ENNReal.ofReal c ∧
        ∃ r : ℝ, 0 < r ∧ ballLipschitzSup f x r ≤ ENNReal.ofReal c} := by
  rw [localLipschitzDeriv_eq_iInf_ballLipschitzSup]
  set S : Set ℝ≥0∞ :=
    {C : ℝ≥0∞ | ∃ c : ℝ, 0 < c ∧ C = ENNReal.ofReal c ∧
      ∃ r : ℝ, 0 < r ∧ ballLipschitzSup f x r ≤ ENNReal.ofReal c}
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨c, _, rfl, r, hr, hle⟩
    exact iInf₂_le_of_le r hr hle
  · set I : ℝ≥0∞ := ⨅ r > (0 : ℝ), ballLipschitzSup f x r
    rcases eq_or_ne I ⊤ with hI_top | hI_ne
    · rw [hI_top]
      exact le_top
    · have hbound : ∀ ε : ℝ, 0 < ε → sInf S ≤ ENNReal.ofReal (I.toReal + ε) := by
        intro ε hε
        have hc_pos : 0 < I.toReal + ε := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε
        have hI_lt : I < ENNReal.ofReal (I.toReal + ε) := by
          rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hε.le, ENNReal.ofReal_toReal hI_ne]
          exact ENNReal.lt_add_right hI_ne (ENNReal.ofReal_pos.mpr hε).ne'
        obtain ⟨r, hr_lt⟩ := iInf_lt_iff.mp hI_lt
        obtain ⟨hr_pos, hr_sup⟩ := iInf_lt_iff.mp hr_lt
        exact sInf_le ⟨I.toReal + ε, hc_pos, rfl, r, hr_pos, hr_sup.le⟩
      have hS_ne : sInf S ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 1 zero_lt_one)
      by_contra! hlt
      have htoReal_lt : I.toReal < (sInf S).toReal := ENNReal.toReal_strict_mono hS_ne hlt
      let ε : ℝ := ((sInf S).toReal - I.toReal) / 2
      have hε : 0 < ε := half_pos (sub_pos.mpr htoReal_lt)
      have hle := ENNReal.toReal_le_of_le_ofReal
        (add_nonneg ENNReal.toReal_nonneg hε.le) (hbound ε hε)
      dsimp only [ε] at hle
      linarith

/-- On a metric space `X`, `TauCeti.localLipschitzDeriv f x < ⊤` if and only if `f` is Lipschitz
on some open ball `Metric.ball x r` of positive radius `r > 0`. -/
public theorem localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith {X : Type*} [MetricSpace X]
    (f : X → ℝ) (x : X) :
    TauCeti.localLipschitzDeriv f x < ⊤ ↔
      ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K f (Metric.ball x r) := by
  rw [TauCeti.localLipschitzDeriv_lt_top_iff_exists_lipschitzOnWith]
  refine ⟨?_, ?_⟩
  · rintro ⟨K, s, hs, hlip⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp hs
    exact ⟨K, r, hr, hlip.mono hsub⟩
  · rintro ⟨K, r, hr, hlip⟩
    exact ⟨K, Metric.ball x r, Metric.ball_mem_nhds x hr, hlip⟩

/-- Every real-valued function `f` on a metric space `X` admits a rich family `ℛ` of closed
separable subsets such that for every `Y ∈ ℛ` and every `x : Y`, `TauCeti.localLipschitzDeriv f x.1`
coincides with `TauCeti.localLipschitzDeriv (Y.domRestrict f) x`. -/
public theorem exists_richFamily_localLipschitzDeriv {X : Type*} [MetricSpace X] (f : X → ℝ) :
    ∃ ℛ : Set (Set X), IsRichFamily ℛ ∧
      ∀ Y ∈ ℛ, ∀ x : Y,
        TauCeti.localLipschitzDeriv f x.1 = TauCeti.localLipschitzDeriv (Y.domRestrict f) x := by
  obtain ⟨ℛ, hℛ, hball⟩ := exists_richFamily_ballLipschitzSup f
  refine ⟨ℛ, hℛ, fun Y hY x ↦ ?_⟩
  rw [localLipschitzDeriv_eq_iInf_ballLipschitzSup, localLipschitzDeriv_eq_iInf_ballLipschitzSup]
  exact iInf_congr fun r ↦ iInf_congr fun hr ↦ hball Y hY x r hr

/-- Every real-valued function `f` on a real normed space `E` admits a rich subspace family `ℛ` of
closed separable linear subspaces such that for every `W ∈ ℛ` and every `x : W`,
`TauCeti.localLipschitzDeriv f x.1` coincides with
`TauCeti.localLipschitzDeriv (fun w : W ↦ f w.1) x`. -/
public theorem exists_richSubspaceFamily_localLipschitzDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) :
    ∃ ℛ : Set (Submodule ℝ E), IsRichSubspaceFamily ℛ ∧
      ∀ W ∈ ℛ, ∀ x : W,
        TauCeti.localLipschitzDeriv f x.1 =
          TauCeti.localLipschitzDeriv (fun w : W ↦ f w.1) x := by
  obtain ⟨ℛ, hℛ, hball⟩ := exists_richSubspaceFamily_ballLipschitzSup f
  refine ⟨ℛ, hℛ, fun W hW x ↦ ?_⟩
  rw [localLipschitzDeriv_eq_iInf_ballLipschitzSup, localLipschitzDeriv_eq_iInf_ballLipschitzSup]
  exact iInf_congr fun r ↦ iInf_congr fun hr ↦ hball W hW x r hr

/-- Positive benchmark: for any `a, x : ℝ`, the local Lipschitz derivative of `t ↦ a * t` at `x`
equals `ENNReal.ofReal |a|`. -/
public theorem localLipschitzDeriv_mul_left (a x : ℝ) :
    TauCeti.localLipschitzDeriv (fun t : ℝ ↦ a * t) x = ENNReal.ofReal |a| := by
  have hfun : (fun t : ℝ ↦ a * t) = a • (id : ℝ → ℝ) := by
    ext t
    simp
  rw [hfun, TauCeti.localLipschitzDeriv_const_smul, TauCeti.localLipschitzDeriv_id_real, mul_one,
    eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal]
  rfl

/-- Negative benchmark: the non-Lipschitz cusp `t ↦ √|t|` has infinite local Lipschitz derivative
`⊤` at `0 : ℝ`. -/
public theorem localLipschitzDeriv_sqrt_abs_zero :
    TauCeti.localLipschitzDeriv (fun t : ℝ ↦ Real.sqrt |t|) (0 : ℝ) = ⊤ :=
  TauCeti.localLipschitzDeriv_sqrt_abs_zero

/-- On any nontrivial real normed space `E`, the local Lipschitz derivative of the norm `x ↦ ‖x‖`
at `0 : E` equals `1`. -/
public theorem localLipschitzDeriv_norm_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    TauCeti.localLipschitzDeriv (fun x : E ↦ ‖x‖) (0 : E) = 1 := by
  refine le_antisymm ?_ ?_
  · have hlip : LipschitzWith 1 (fun x : E ↦ ‖x‖) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa only [NNReal.coe_one, one_mul, Real.dist_eq, Real.norm_eq_abs, dist_eq_norm] using
          abs_norm_sub_norm_le a b
    simpa only [ENNReal.coe_one] using hlip.localLipschitzDeriv_le (0 : E)
  · obtain ⟨v, hv_ne⟩ := exists_ne (0 : E)
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    rw [localLipschitzDeriv_eq_iInf_ballLipschitzSup]
    refine le_iInf₂ fun r hr ↦ ?_
    let u : E := (r / (2 * ‖v‖)) • v
    have hu_norm : ‖u‖ = r / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (by positivity)),
        div_mul_eq_div_div, div_mul_cancel₀ _ hv_pos.ne']
    have hu_ball : u ∈ Metric.ball (0 : E) r := by
      rw [Metric.mem_ball, dist_zero_right, hu_norm]
      linarith
    have hu_ne : u ≠ 0 := by
      intro h0
      have : ‖u‖ = 0 := by simp [h0]
      linarith
    have hquot : |‖u‖ - ‖(0 : E)‖| / dist u 0 = 1 := by
      rw [norm_zero, sub_zero, dist_zero_right, abs_of_nonneg (norm_nonneg u), hu_norm,
        div_self (half_pos hr).ne']
    rw [ballLipschitzSup_def]
    simpa only [hquot, ENNReal.ofReal_one] using
      (le_sSup ⟨u, hu_ball, 0, Metric.mem_ball_self hr, hu_ne, rfl⟩ :
        ENNReal.ofReal (|‖u‖ - ‖(0 : E)‖| / dist u 0) ≤
          sSup {q : ℝ≥0∞ | ∃ u₁ ∈ Metric.ball (0 : E) r, ∃ u₂ ∈ Metric.ball (0 : E) r,
            u₁ ≠ u₂ ∧ q = ENNReal.ofReal (|‖u₁‖ - ‖u₂‖| / dist u₁ u₂)})

/-- On the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2`, the local Lipschitz derivative of
the norm `x ↦ ‖x‖` at `0` equals `1`. -/
public theorem localLipschitzDeriv_norm_zero_lp_real_two :
    TauCeti.localLipschitzDeriv (fun x : lp (fun _ : ℝ ↦ ℝ) 2 ↦ ‖x‖) 0 = 1 := by
  let e₀ : lp (fun _ : ℝ ↦ ℝ) 2 := lp.single 2 (0 : ℝ) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hval : e₀ 0 = 0 := by simp [h0]
    simp [e₀, lp.single_apply] at hval
  have : Nontrivial (lp (fun _ : ℝ ↦ ℝ) 2) := ⟨⟨e₀, 0, he₀_ne⟩⟩
  exact localLipschitzDeriv_norm_zero

/-- On the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℝ) 2`, there exists a nontrivial proper
closed separable linear subspace `W` (`W ≠ ⊥` and `W ≠ ⊤`) on which the local Lipschitz derivative
of the restricted norm `w ↦ ‖w.1‖` equals that of the ambient norm `z ↦ ‖z‖` at every `x : W`, and
evaluates to `1` at `0 : W`. -/
public theorem exists_proper_subspace_localLipschitzDeriv_norm_lp_real_two :
    ∃ W : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧
      IsClosed (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      IsSeparable (W : Set (lp (fun _ : ℝ ↦ ℝ) 2)) ∧
      (∀ x : W, TauCeti.localLipschitzDeriv (fun w : W ↦ ‖w.1‖) x =
        TauCeti.localLipschitzDeriv (fun z : lp (fun _ : ℝ ↦ ℝ) 2 ↦ ‖z‖) x.1) ∧
      TauCeti.localLipschitzDeriv (fun w : W ↦ ‖w.1‖) 0 = 1 := by
  obtain ⟨ℛ, hℛ, hmod⟩ :=
    exists_richSubspaceFamily_localLipschitzDeriv
      (fun z : lp (fun _ : ℝ ↦ ℝ) 2 ↦ ‖z‖)
  let e₀ : lp (fun _ : ℝ ↦ ℝ) 2 := lp.single 2 (0 : ℝ) (1 : ℝ)
  have hsep :
      IsSeparable
        ((Submodule.span ℝ ({e₀} : Set (lp (fun _ : ℝ ↦ ℝ) 2))) :
          Set (lp (fun _ : ℝ ↦ ℝ) 2)) :=
    (Set.finite_singleton e₀).isSeparable.span
  obtain ⟨W, hW_mem, he₀_le⟩ := hℛ.exists_le hsep
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have hval : e₀ 0 = 0 := by simp [h0]
    simp [e₀, lp.single_apply] at hval
  have hW_ne_bot : W ≠ ⊥ := fun hbot ↦ he₀_ne <| by
    have he₀_W : e₀ ∈ W := he₀_le (Submodule.subset_span (Set.mem_singleton e₀))
    rwa [hbot, Submodule.mem_bot] at he₀_W
  refine ⟨W, hW_ne_bot, ne_top_of_mem_isRichSubspaceFamily_lp_real_two hℛ hW_mem,
    hℛ.isClosed hW_mem, hℛ.isSeparable hW_mem, fun x ↦ (hmod W hW_mem x).symm, ?_⟩
  rw [← hmod W hW_mem 0]
  exact localLipschitzDeriv_norm_zero_lp_real_two

end LocalLipschitzDerivReduction

end Papers.arxiv_2205_01599
