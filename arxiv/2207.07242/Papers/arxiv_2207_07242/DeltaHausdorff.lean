module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Brazas, "Constructing arcs from
   paths using Zorn's Lemma", arXiv:2207.07242v1, https://arxiv.org/abs/2207.07242, DOI:
   https://doi.org/10.1216/rmj.2024.54.965. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Convenient.WeakHausdorff
public import Papers.arxiv_2207_07242.Defs
public import Papers.arxiv_2207_07242.LoopReduction
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# Weakly Hausdorff and $\Delta$-Hausdorff Spaces (Section 2)

Formalization of Section 2 ("What other spaces permit loop deletion?") of Jeremy Brazas,
*Constructing arcs from paths using Zorn's Lemma* (`arXiv:2207.07242v1`):

- Definition 5 (Section 2, L164-170): weakly Hausdorff spaces (reusing canonical
  `_root_.WeakHausdorffSpace` / `UWeakHausdorffSpace` from
  `PaperLib.Topology.Convenient.WeakHausdorff`) and $\Delta$-Hausdorff spaces
  (`DeltaHausdorffSpace`), together with the chain of implications Hausdorff $\Rightarrow$ weakly
  Hausdorff $\Rightarrow$ $\Delta$-Hausdorff $\Rightarrow$ $T_1$ (Section 2, L172).
- Example 2 (Section 2, L174-176): the one-point compactification `OnePoint X` of a non-locally
  compact, compactly generated Hausdorff space $X$ (such as $\mathbb{Q}$, $\mathbb{R}^\omega$
  with the product topology `ℕ → ℝ`, and $[0, 1]^\omega$ with the uniform topology `ℕ →ᵤ I`) is
  weakly Hausdorff and $\Delta$-Hausdorff, but not Hausdorff (`weakHausdorffSpace_onePoint`,
  `onePoint_rat_weakHausdorff_not_t2`, `onePoint_pi_nat_real_weakHausdorff_not_t2`,
  `onePoint_uniformFun_nat_unitInterval_weakHausdorff_not_t2`), with `OnePoint (ℕ → ℝ)` and
  `OnePoint (ℕ →ᵤ I)` also path-connected (`pathConnectedSpace_onePoint_pi_nat_real`,
  `pathConnectedSpace_onePoint_uniformFun_nat_unitInterval`), together with the ultrafilter
  counterexample (`UltrafilterSpace`) showing that `[CompactlyGeneratedSpace X]` cannot be
  omitted in general.
- Lemma 4 (Section 2, L180-188): every $\Delta$-Hausdorff space
  permits loop deletion (`PermitsLoopDeletion.of_deltaHausdorffSpace`).
- Lemma 5 (Section 2, L193-199): in a $\Delta$-Hausdorff space,
  every injective path is a closed embedding
  (`DeltaHausdorffSpace.isClosedEmbedding_of_injective_path`).
- Theorem 6 (Section 2, L203-205): every path-connected, $\Delta$-Hausdorff
  topological space is arcwise connected
  (`arcwiseConnectedSpace_of_isPathConnectedSpace_of_deltaHausdorffSpace`,
  `DeltaHausdorffSpace.arcwiseConnectedSpace`, and
  `DeltaHausdorffSpace.exists_injective_isReduction`).

## Main declarations

- `Papers.arxiv_2207_07242.DeltaHausdorffSpace`
- `Papers.arxiv_2207_07242.DeltaHausdorffSpace.of_weakHausdorffSpace`,
  `Papers.arxiv_2207_07242.DeltaHausdorffSpace.to_t1Space`
- `Papers.arxiv_2207_07242.weakHausdorffSpace_onePoint`,
  `Papers.arxiv_2207_07242.onePoint_weakHausdorff_not_t2_of_not_weaklyLocallyCompact`,
  `Papers.arxiv_2207_07242.onePoint_rat_weakHausdorff_not_t2`,
  `Papers.arxiv_2207_07242.not_weaklyLocallyCompactSpace_pi_nat_real`,
  `Papers.arxiv_2207_07242.onePoint_pi_nat_real_weakHausdorff_not_t2`,
  `Papers.arxiv_2207_07242.pathConnectedSpace_onePoint_pi_nat_real`,
  `Papers.arxiv_2207_07242.not_weaklyLocallyCompactSpace_uniformFun_nat_unitInterval`,
  `Papers.arxiv_2207_07242.onePoint_uniformFun_nat_unitInterval_weakHausdorff_not_t2`,
  `Papers.arxiv_2207_07242.pathConnectedSpace_onePoint_uniformFun_nat_unitInterval`,
  `Papers.arxiv_2207_07242.UltrafilterSpace`,
  `Papers.arxiv_2207_07242.not_weakHausdorffSpace_onePoint_ultrafilterSpace`
- `Papers.arxiv_2207_07242.PermitsLoopDeletion.of_deltaHausdorffSpace`
- `Papers.arxiv_2207_07242.DeltaHausdorffSpace.isClosedEmbedding_of_injective_path`
- `Papers.arxiv_2207_07242.arcwiseConnectedSpace_of_isPathConnectedSpace_of_deltaHausdorffSpace`,
  `Papers.arxiv_2207_07242.DeltaHausdorffSpace.arcwiseConnectedSpace`,
  `Papers.arxiv_2207_07242.DeltaHausdorffSpace.exists_injective_isReduction`
-/

public section

open Filter Function Order Set Topology
open scoped unitInterval OnePoint UniformConvergence

namespace Papers.arxiv_2207_07242

universe u v

variable {X : Type u} [TopologicalSpace X]

/-! ### Definition 5 and basic implications (Section 2, L164-173) -/

variable (X) in
/-- Definition 5(2) (Section 2, L164-170): A topological space $X$ is *$\Delta$-Hausdorff* if for
every path $\alpha : [0, 1] \to X$, the image $\alpha([0, 1])$ is closed in $X$. -/
class DeltaHausdorffSpace : Prop where
  isClosed_range_path : ∀ ⦃x y : X⦄ (α : Path x y), IsClosed (range α)

theorem deltaHausdorffSpace_iff :
    DeltaHausdorffSpace X ↔ ∀ ⦃x y : X⦄ (α : Path x y), IsClosed (range α) :=
  ⟨fun h ↦ h.isClosed_range_path, fun h ↦ ⟨h⟩⟩

/-- In a $\Delta$-Hausdorff space, every continuous map $f : [0, 1] \to X$ has closed range. -/
theorem DeltaHausdorffSpace.isClosed_range_of_continuous [DeltaHausdorffSpace X]
    (f : I → X) (hf : Continuous f) : IsClosed (range f) := by
  let α : Path (f 0) (f 1) :=
    { toFun := f
      continuous_toFun := hf
      source' := rfl
      target' := rfl }
  exact DeltaHausdorffSpace.isClosed_range_path α

/-- Section 2, L172: weakly Hausdorff $\Rightarrow$ $\Delta$-Hausdorff (reusing canonical
`_root_.WeakHausdorffSpace` from `PaperLib.Topology.Convenient.WeakHausdorff`). -/
instance DeltaHausdorffSpace.of_weakHausdorffSpace [WeakHausdorffSpace X] :
    DeltaHausdorffSpace X where
  isClosed_range_path {_ _} α := by
    have hrange : range α = range (α ∘ ULift.down : ULift.{u, 0} I → X) := by
      ext z
      simp [ULift.exists]
    rw [hrange]
    exact UWeakHausdorffSpace.isClosed_range_of_continuous (α.continuous.comp continuous_uliftDown)

/-- Section 2, L172: every space that is weak Hausdorff relative to `CompHaus.{0}` is
$\Delta$-Hausdorff. -/
theorem DeltaHausdorffSpace.of_uWeakHausdorffSpace {Y : Type v} [TopologicalSpace Y]
    [UWeakHausdorffSpace.{0} Y] : DeltaHausdorffSpace Y where
  isClosed_range_path {_ _} α := UWeakHausdorffSpace.isClosed_range_of_continuous α.continuous

/-- Section 2, L172: $\Delta$-Hausdorff $\Rightarrow$ $T_1$ (proved as a theorem to avoid
hijacking Mathlib's `T1Space` synthesis). -/
theorem DeltaHausdorffSpace.to_t1Space [DeltaHausdorffSpace X] : T1Space X where
  t1 x := by
    have hrange : range (Path.refl x) = ({x} : Set X) := by
      ext y
      simp [eq_comm]
    rw [← hrange]
    exact DeltaHausdorffSpace.isClosed_range_path (Path.refl x)

/-- In a $\Delta$-Hausdorff space, the image $\alpha([c, d])$ of any closed subinterval
$[c, d] \subseteq [0, 1]$ under a path $\alpha : [0, 1] \to X$ is closed in $X$ (used in Lemma 4
and Lemma 5). -/
theorem DeltaHausdorffSpace.isClosed_image_Icc [DeltaHausdorffSpace X] {x y : X}
    (α : Path x y) (c d : I) : IsClosed (α '' Icc c d) := by
  by_cases hcd : c ≤ d
  · let φ : I → I := fun s ↦
      ⟨(1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * (d : ℝ),
        by nlinarith [s.2.1, s.2.2, c.2.1, d.2.1],
        by nlinarith [s.2.1, s.2.2, c.2.2, d.2.2]⟩
    have hφ_cont : Continuous φ := by
      unfold φ
      fun_prop
    have hrange : α '' Icc c d = range (α ∘ φ) := by
      ext z
      constructor
      · rintro ⟨t, ⟨hct, htd⟩, rfl⟩
        have hctR : (c : ℝ) ≤ (t : ℝ) := hct
        have htdR : (t : ℝ) ≤ (d : ℝ) := htd
        by_cases hceqd : (c : ℝ) = (d : ℝ)
        · refine ⟨0, ?_⟩
          have htc : t = c := Subtype.ext (le_antisymm (htdR.trans_eq hceqd.symm) hctR)
          subst htc
          change α (φ 0) = α t
          congr 1
          ext
          simp [φ]
        · have hlt : (0 : ℝ) < (d : ℝ) - (c : ℝ) :=
            sub_pos.mpr (lt_of_le_of_ne (show (c : ℝ) ≤ (d : ℝ) from hcd) hceqd)
          let s : I :=
            ⟨((t : ℝ) - (c : ℝ)) / ((d : ℝ) - (c : ℝ)),
              div_nonneg (sub_nonneg.mpr hctR) hlt.le,
              (div_le_one hlt).mpr (sub_le_sub_right htdR _)⟩
          refine ⟨s, ?_⟩
          change α (φ s) = α t
          congr 1
          ext
          dsimp [φ, s]
          have hne : (d : ℝ) - (c : ℝ) ≠ 0 := hlt.ne'
          field_simp
          ring
      · rintro ⟨s, rfl⟩
        refine ⟨φ s, ⟨?_, ?_⟩, rfl⟩
        · change (c : ℝ) ≤ (1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * (d : ℝ)
          nlinarith [s.2.1, s.2.2, show (c : ℝ) ≤ (d : ℝ) from hcd]
        · change (1 - (s : ℝ)) * (c : ℝ) + (s : ℝ) * (d : ℝ) ≤ (d : ℝ)
          nlinarith [s.2.1, s.2.2, show (c : ℝ) ≤ (d : ℝ) from hcd]
    rw [hrange]
    exact DeltaHausdorffSpace.isClosed_range_of_continuous (α ∘ φ) (α.continuous.comp hφ_cont)
  · rw [Set.Icc_eq_empty hcd, image_empty]
    exact isClosed_empty

/-! ### Example 2: One-point compactifications (Section 2, L174-176) -/

/-- Example 2 (Section 2, L174-176): The one-point compactification `OnePoint X` of any compactly
generated Hausdorff space $X$ is `v`-weak Hausdorff for every probe universe `v`. -/
theorem uWeakHausdorffSpace_onePoint [T2Space X] [CompactlyGeneratedSpace X] :
    UWeakHausdorffSpace.{v} (OnePoint X) := by
  rw [uWeakHausdorffSpace_iff]
  intro K f
  let fFn : K → OnePoint X := f
  have hf : Continuous fFn := f.continuous
  by_cases hinf : (∞ : OnePoint X) ∈ range fFn
  · rw [OnePoint.isClosed_iff_of_mem hinf]
    refine CompactlyGeneratedSpace.isClosed fun S hS ↦ ?_
    suffices hcomp : IsCompact (((↑) ⁻¹' range fFn : Set X) ∩ S) from hcomp.isClosed
    rw [OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff]
    have himg : ((↑) '' (((↑) ⁻¹' range fFn : Set X) ∩ S) : Set (OnePoint X)) =
        fFn '' (fFn ⁻¹' ((↑) '' S : Set (OnePoint X))) := by
      ext z
      constructor
      · rintro ⟨x, ⟨⟨k, hfk⟩, hxS⟩, rfl⟩
        exact ⟨k, ⟨x, hxS, hfk.symm⟩, hfk⟩
      · rintro ⟨k, ⟨x, hxS, hfk⟩, rfl⟩
        exact ⟨x, ⟨⟨k, hfk.symm⟩, hxS⟩, hfk⟩
    rw [himg]
    have hS_closed : IsClosed ((↑) '' S : Set (OnePoint X)) :=
      OnePoint.isClosed_image_coe.mpr ⟨hS.isClosed, hS⟩
    exact (hS_closed.preimage hf).isCompact.image hf
  · rw [OnePoint.isClosed_iff_of_notMem hinf]
    suffices hcomp : IsCompact ((↑) ⁻¹' range fFn : Set X) from ⟨hcomp.isClosed, hcomp⟩
    rw [OnePoint.isOpenEmbedding_coe.isInducing.isCompact_iff]
    have himg : ((↑) '' ((↑) ⁻¹' range fFn : Set X) : Set (OnePoint X)) = range fFn := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        induction z using OnePoint.rec with
        | infty => exact False.elim (hinf hz)
        | coe x => exact ⟨x, hz, rfl⟩
    rw [himg]
    exact isCompact_range hf

/-- Example 2 (Section 2, L174-176): The one-point compactification `OnePoint X` of any compactly
generated Hausdorff space $X$ is weakly Hausdorff (and hence $\Delta$-Hausdorff). -/
theorem weakHausdorffSpace_onePoint [T2Space X] [CompactlyGeneratedSpace X] :
    WeakHausdorffSpace (OnePoint X) :=
  uWeakHausdorffSpace_onePoint

/-- For a Hausdorff space $X$, its one-point compactification `OnePoint X` is Hausdorff if and only
if $X$ is weakly locally compact. -/
theorem onePoint_t2Space_iff [T2Space X] :
    T2Space (OnePoint X) ↔ WeaklyLocallyCompactSpace X := by
  refine ⟨fun _ ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨U, V, hU, hV, hxU, hinfV, hUV⟩ := t2_separation (OnePoint.coe_ne_infty x)
  have hV_comp : IsCompact ((↑) ⁻¹' V : Set X)ᶜ :=
    ((OnePoint.isOpen_iff_of_mem hinfV).mp hV).2
  refine ⟨((↑) ⁻¹' V : Set X)ᶜ, hV_comp, ?_⟩
  have hU_nhds : ((↑) ⁻¹' U : Set X) ∈ 𝓝 x :=
    (hU.preimage OnePoint.continuous_coe).mem_nhds hxU
  exact mem_of_superset hU_nhds fun y hyU hyV ↦ Set.disjoint_left.mp hUV hyU hyV

/-- Example 2 (Section 2, L174-176): If $X$ is a non-locally compact, compactly generated Hausdorff
space, then `OnePoint X` is weakly Hausdorff and $\Delta$-Hausdorff, but not Hausdorff. -/
theorem onePoint_weakHausdorff_not_t2_of_not_weaklyLocallyCompact
    [T2Space X] [CompactlyGeneratedSpace X] (h : ¬ WeaklyLocallyCompactSpace X) :
    WeakHausdorffSpace (OnePoint X) ∧ DeltaHausdorffSpace (OnePoint X) ∧
      ¬ T2Space (OnePoint X) := by
  have : WeakHausdorffSpace (OnePoint X) := weakHausdorffSpace_onePoint
  exact ⟨this, inferInstance, fun hT2 ↦ h (onePoint_t2Space_iff.mp hT2)⟩

/-- Example 2 (Section 2, L174-176) instantiated on $X = \mathbb{Q}$: the one-point
compactification `OnePoint ℚ` is weakly Hausdorff and $\Delta$-Hausdorff, but not Hausdorff
(reusing `OnePoint.instUCGWHSpaceRat` and `OnePoint.not_t2Space_rat` from
`PaperLib.Topology.Convenient.WeakHausdorff`). -/
theorem onePoint_rat_weakHausdorff_not_t2 :
    WeakHausdorffSpace (OnePoint ℚ) ∧ DeltaHausdorffSpace (OnePoint ℚ) ∧
      ¬ T2Space (OnePoint ℚ) :=
  ⟨inferInstance, inferInstance, OnePoint.not_t2Space_rat⟩

/-- The countable product $\mathbb{R}^\omega$ (`ℕ → ℝ`) is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace_pi_nat_real :
    ¬ WeaklyLocallyCompactSpace (ℕ → ℝ) := by
  intro _
  obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds (0 : ℕ → ℝ)
  rw [nhds_pi, Filter.mem_pi'] at hK_nhds
  obtain ⟨s, U, hU, hsub⟩ := hK_nhds
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have hmem : ∀ r : ℝ, (fun k : ℕ ↦ if k = n then r else 0) ∈ K := fun r ↦ by
    refine hsub fun i hi ↦ ?_
    have hne : i ≠ n := fun heq ↦ hn (heq ▸ hi)
    simp only [hne, ↓reduceIte]
    exact mem_of_mem_nhds (hU i)
  have himg : (fun f : ℕ → ℝ ↦ f n) '' K = univ := by
    ext r
    simp only [mem_image, mem_univ, iff_true]
    exact ⟨fun k ↦ if k = n then r else 0, hmem r, ite_eq_left_iff.mpr fun h ↦ absurd rfl h⟩
  have huniv_comp : IsCompact (univ : Set ℝ) := himg ▸ hK.image (continuous_apply n)
  obtain ⟨M, hM⟩ := huniv_comp.bddAbove
  linarith [hM (mem_univ (M + 1))]

/-- Example 2 (Section 2, L174-176) instantiated on $X = \mathbb{R}^\omega$ (`ℕ → ℝ`): the
one-point compactification `OnePoint (ℕ → ℝ)` is weakly Hausdorff and $\Delta$-Hausdorff, but not
Hausdorff. -/
theorem onePoint_pi_nat_real_weakHausdorff_not_t2 :
    WeakHausdorffSpace (OnePoint (ℕ → ℝ)) ∧ DeltaHausdorffSpace (OnePoint (ℕ → ℝ)) ∧
      ¬ T2Space (OnePoint (ℕ → ℝ)) :=
  onePoint_weakHausdorff_not_t2_of_not_weaklyLocallyCompact
    not_weaklyLocallyCompactSpace_pi_nat_real

private theorem joined_onePoint_pi_nat_real_infty (x : ℕ → ℝ) :
    Joined (x : OnePoint (ℕ → ℝ)) ∞ := by
  classical
  let p : I → OnePoint (ℕ → ℝ) := fun t ↦
    if (t : ℝ) < 1 then ↑(fun k : ℕ ↦ x k + (t : ℝ) / (1 - (t : ℝ))) else ∞
  have hp_cont : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht₀ : (t₀ : ℝ) < 1
    · have h_open : IsOpen {t : I | (t : ℝ) < 1} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hf_cont : ContinuousAt
          (fun t : I ↦ (↑(fun k : ℕ ↦ x k + (t : ℝ) / (1 - (t : ℝ))) :
            OnePoint (ℕ → ℝ))) t₀ := by
        refine OnePoint.continuous_coe.continuousAt.comp ?_
        rw [continuousAt_pi]
        intro k
        refine continuousAt_const.add (continuous_subtype_val.continuousAt.div
          (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_ne_zero.mpr ht₀.ne'))
      refine hf_cont.congr ?_
      filter_upwards [h_open.mem_nhds ht₀] with t ht
      dsimp only [p]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
    · have ht₀_eq : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (not_lt.mp ht₀)
      have hp_t₀ : p t₀ = ∞ := ite_eq_right_iff.mpr fun h ↦ absurd h ht₀
      rw [ContinuousAt, hp_t₀, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨_, hK_comp⟩
      obtain ⟨M, hM⟩ := (hK_comp.image (continuous_apply 0)).bddAbove
      let B : ℝ := max 0 (M - x 0 + 1)
      have hB_pos : 0 < B + 1 := by
        have : 0 ≤ B := le_max_left _ _
        linarith
      have h_open : IsOpen {t : I | 1 - 1 / (B + 1) < (t : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have h_mem : t₀ ∈ {t : I | 1 - 1 / (B + 1) < (t : ℝ)} := by
        change 1 - 1 / (B + 1) < (t₀ : ℝ)
        rw [ht₀_eq]
        linarith [one_div_pos.mpr hB_pos]
      filter_upwards [h_open.mem_nhds h_mem] with t ht
      change 1 - 1 / (B + 1) < (t : ℝ) at ht
      by_cases hlt : (t : ℝ) < 1
      · left
        have hp_t : p t = ↑(fun k : ℕ ↦ x k + (t : ℝ) / (1 - (t : ℝ))) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [hp_t]
        refine ⟨fun k : ℕ ↦ x k + (t : ℝ) / (1 - (t : ℝ)), fun hK_mem ↦ ?_, rfl⟩
        have hle : x 0 + (t : ℝ) / (1 - (t : ℝ)) ≤ M := hM ⟨_, hK_mem, rfl⟩
        have h_pos_sub : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt
        have h_sub_lt : 1 - (t : ℝ) < 1 / (B + 1) := by linarith
        have h_inv_gt : B + 1 < 1 / (1 - (t : ℝ)) := by
          rw [lt_div_iff₀ h_pos_sub]
          have := (lt_div_iff₀ hB_pos).mp h_sub_lt
          linarith
        have h_div_eq : (t : ℝ) / (1 - (t : ℝ)) = 1 / (1 - (t : ℝ)) - 1 := by
          have hne : 1 - (t : ℝ) ≠ 0 := h_pos_sub.ne'
          field_simp
          ring
        have hB_ge : M - x 0 + 1 ≤ B := le_max_right _ _
        linarith
      · right
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt
  refine ⟨⟨⟨p, hp_cont⟩, ?_, ?_⟩⟩
  · dsimp only [p]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) < 1) h]
    simp
  · dsimp only [p]
    exact ite_eq_right_iff.mpr fun h ↦ by norm_num at h

/-- Example 2 (Section 2, L174-176): `OnePoint (ℕ → ℝ)` is path-connected. -/
theorem pathConnectedSpace_onePoint_pi_nat_real : PathConnectedSpace (OnePoint (ℕ → ℝ)) where
  nonempty := inferInstance
  joined a b := by
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => exact Joined.refl ∞
      | coe y => exact (joined_onePoint_pi_nat_real_infty y).symm
    | coe x =>
      induction b using OnePoint.rec with
      | infty => exact joined_onePoint_pi_nat_real_infty x
      | coe y =>
        exact (joined_onePoint_pi_nat_real_infty x).trans
          (joined_onePoint_pi_nat_real_infty y).symm

/-- The countable product $[0, 1]^\omega$ in the uniform topology (`ℕ →ᵤ I`) is not weakly
locally compact. -/
theorem not_weaklyLocallyCompactSpace_uniformFun_nat_unitInterval :
    ¬ WeaklyLocallyCompactSpace (ℕ →ᵤ I) := by
  intro _
  let z : ℕ →ᵤ I := UniformFun.ofFun (fun _ ↦ 0)
  obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds z
  obtain ⟨n₀, -, hsub⟩ :=
    (UniformFun.hasBasis_nhds_of_basis ℕ I z
      Metric.uniformity_basis_dist_inv_nat_succ).mem_iff.mp hK_nhds
  let rR : ℝ := 1 / (2 * ((n₀ : ℝ) + 1))
  have hrR_pos : 0 < rR := by positivity
  have hrR_le : rR ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n₀])
  have hrR_lt : rR < 1 / ((n₀ : ℝ) + 1) := by
    dsimp [rR]
    have hpos : (0 : ℝ) < (n₀ : ℝ) + 1 := by positivity
    exact one_div_lt_one_div_of_lt hpos (by linarith)
  let r : I := ⟨rR, hrR_pos.le, hrR_le⟩
  let e : ℕ → (ℕ →ᵤ I) := fun n ↦ UniformFun.ofFun (fun k ↦ if k = n then r else 0)
  have he_mem : ∀ n : ℕ, e n ∈ K := fun n ↦ by
    apply hsub
    intro k
    change dist (0 : I) (if k = n then r else 0) < 1 / ((n₀ : ℝ) + 1)
    by_cases hkn : k = n
    · subst hkn
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_pos hrR_pos, r] using hrR_lt
    · simp only [hkn, ↓reduceIte, dist_self]
      positivity
  let U : (ℕ →ᵤ I) → Set (ℕ →ᵤ I) := fun g ↦
    {h | ∀ k, dist (UniformFun.toFun g k) (UniformFun.toFun h k) < rR / 2}
  have hU_nhds : ∀ g : ℕ →ᵤ I, U g ∈ 𝓝 g := fun g ↦
    (UniformFun.hasBasis_nhds_of_basis ℕ I g Metric.uniformity_basis_dist).mem_iff.mpr
      ⟨rR / 2, half_pos hrR_pos, Subset.rfl⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun g : ℕ →ᵤ I ↦ interior (U g))
    (fun _ ↦ isOpen_interior)
    fun g _ ↦ mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr (hU_nhds g)⟩
  have hsub_fin : ∀ g : ℕ →ᵤ I, {n : ℕ | e n ∈ interior (U g)}.Finite := fun g ↦ by
    refine Set.Subsingleton.finite fun n hn m hm ↦ ?_
    by_contra hnm
    have hnU : e n ∈ U g := interior_subset hn
    have hmU : e m ∈ U g := interior_subset hm
    have h1 : dist (UniformFun.toFun g n) r < rR / 2 := by
      simpa [e] using hnU n
    have h2 : dist (UniformFun.toFun g n) (0 : I) < rR / 2 := by
      simpa [e, hnm] using hmU n
    have htri : dist r (0 : I) ≤ dist r (UniformFun.toFun g n) + dist (UniformFun.toFun g n) 0 :=
      dist_triangle r (UniformFun.toFun g n) 0
    have hdist : dist r (0 : I) = rR := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp [r, abs_of_pos hrR_pos]
    rw [hdist, dist_comm r] at htri
    linarith
  have huniv_sub : (univ : Set ℕ) ⊆ ⋃ g ∈ F, {n : ℕ | e n ∈ interior (U g)} := by
    intro n _
    rcases mem_iUnion₂.mp (hF (he_mem n)) with ⟨g, hgF, hg⟩
    exact mem_iUnion₂.mpr ⟨g, hgF, hg⟩
  have huniv_fin : (univ : Set ℕ).Finite :=
    (F.finite_toSet.biUnion fun g _ ↦ hsub_fin g).subset huniv_sub
  exact Set.infinite_univ huniv_fin

/-- Example 2 (Section 2, L174-176) instantiated on $X = [0, 1]^\omega$ in the uniform topology
(`ℕ →ᵤ I`): the one-point compactification `OnePoint (ℕ →ᵤ I)` is weakly Hausdorff and
$\Delta$-Hausdorff, but not Hausdorff. -/
theorem onePoint_uniformFun_nat_unitInterval_weakHausdorff_not_t2 :
    WeakHausdorffSpace (OnePoint (ℕ →ᵤ I)) ∧ DeltaHausdorffSpace (OnePoint (ℕ →ᵤ I)) ∧
      ¬ T2Space (OnePoint (ℕ →ᵤ I)) := by
  have : FirstCountableTopology (ℕ →ᵤ I) :=
    ⟨fun f ↦
      (UniformFun.hasBasis_nhds_of_basis ℕ I f
        Metric.uniformity_basis_dist_inv_nat_succ).isCountablyGenerated⟩
  exact onePoint_weakHausdorff_not_t2_of_not_weaklyLocallyCompact
    not_weaklyLocallyCompactSpace_uniformFun_nat_unitInterval

private noncomputable def unitIntervalTent (x : ℝ) : ℕ →ᵤ I :=
  UniformFun.ofFun fun k : ℕ ↦
    ⟨max 0 (1 - |x - (k : ℝ)|), le_max_left _ _,
      max_le zero_le_one (sub_le_self 1 (abs_nonneg _))⟩

private theorem continuous_unitIntervalTent : Continuous unitIntervalTent := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, (UniformFun.hasBasis_nhds_of_basis ℕ I (unitIntervalTent x₀)
    Metric.uniformity_basis_dist).tendsto_right_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x₀ hε] with x hx
  intro k
  change dist (UniformFun.toFun (unitIntervalTent x₀) k)
    (UniformFun.toFun (unitIntervalTent x) k) < ε
  rw [Subtype.dist_eq, Real.dist_eq]
  have h1 : |max (0 : ℝ) (1 - |x₀ - (k : ℝ)|) - max (0 : ℝ) (1 - |x - (k : ℝ)|)| ≤
      |(1 - |x₀ - (k : ℝ)|) - (1 - |x - (k : ℝ)|)| := by
    rw [max_comm 0 (1 - |x₀ - (k : ℝ)|), max_comm 0 (1 - |x - (k : ℝ)|)]
    exact abs_max_sub_max_le_abs _ _ 0
  have h2 : |(1 - |x₀ - (k : ℝ)|) - (1 - |x - (k : ℝ)|)| ≤ |x - x₀| := by
    have heq : (1 - |x₀ - (k : ℝ)|) - (1 - |x - (k : ℝ)|) =
        |x - (k : ℝ)| - |x₀ - (k : ℝ)| := by
      ring
    rw [heq]
    calc |(|x - (k : ℝ)| - |x₀ - (k : ℝ)|)|
        ≤ |(x - (k : ℝ)) - (x₀ - (k : ℝ))| := abs_abs_sub_abs_le _ _
      _ = |x - x₀| := by ring_nf
  have h3 : |x - x₀| < ε := by
    simpa [Real.dist_eq] using Metric.mem_ball.mp hx
  exact (h1.trans h2).trans_lt h3

private theorem unitIntervalTent_dist_lt_two {g : ℕ →ᵤ I} {x y : ℝ} (hx : 0 ≤ x)
    (hxU : ∀ k, dist (UniformFun.toFun g k) (UniformFun.toFun (unitIntervalTent x) k) < 1 / 4)
    (hyU : ∀ k, dist (UniformFun.toFun g k) (UniformFun.toFun (unitIntervalTent y) k) < 1 / 4) :
    |x - y| < 2 := by
  by_contra hge
  push Not at hge
  let k : ℕ := ⌊x + 1 / 2⌋₊
  have hk_le : (k : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  have hk_lt : x + 1 / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxk : |x - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hx_ge : (1 / 2 : ℝ) ≤ (UniformFun.toFun (unitIntervalTent x) k).1 := by
    simp only [unitIntervalTent, UniformFun.toFun_ofFun]
    exact le_trans (by linarith) (le_max_right _ _)
  have hyk_ge : 1 ≤ |y - (k : ℝ)| := by
    have htri : |x - y| ≤ |x - (k : ℝ)| + |y - (k : ℝ)| := by
      calc |x - y| = |(x - (k : ℝ)) - (y - (k : ℝ))| := by ring_nf
        _ ≤ |x - (k : ℝ)| + |y - (k : ℝ)| := abs_sub _ _
    linarith
  have hy_zero : (UniformFun.toFun (unitIntervalTent y) k).1 = 0 := by
    simp only [unitIntervalTent, UniformFun.toFun_ofFun]
    exact max_eq_left (by linarith)
  have hdist : (1 / 2 : ℝ) ≤ dist (UniformFun.toFun (unitIntervalTent x) k)
      (UniformFun.toFun (unitIntervalTent y) k) := by
    rw [Subtype.dist_eq, Real.dist_eq, hy_zero, sub_zero, abs_of_nonneg (by linarith)]
    exact hx_ge
  have htri : dist (UniformFun.toFun (unitIntervalTent x) k)
      (UniformFun.toFun (unitIntervalTent y) k) ≤
      dist (UniformFun.toFun g k) (UniformFun.toFun (unitIntervalTent x) k) +
      dist (UniformFun.toFun g k) (UniformFun.toFun (unitIntervalTent y) k) :=
    dist_triangle_left _ _ _
  linarith [hxU k, hyU k]

private theorem joined_uniformFun_nat_unitInterval (f g : ℕ →ᵤ I) : Joined f g := by
  let f' : ℕ → I := UniformFun.toFun f
  let g' : ℕ → I := UniformFun.toFun g
  let γ : I → ℕ →ᵤ I := fun t ↦ UniformFun.ofFun fun k ↦
    ⟨(1 - (t : ℝ)) * (f' k : ℝ) + (t : ℝ) * (g' k : ℝ),
      by nlinarith [t.2.1, t.2.2, (f' k).2.1, (g' k).2.1],
      by nlinarith [t.2.1, t.2.2, (f' k).2.2, (g' k).2.2]⟩
  have hγ_cont : Continuous γ := by
    rw [continuous_iff_continuousAt]
    intro t₀
    rw [ContinuousAt, (UniformFun.hasBasis_nhds_of_basis ℕ I (γ t₀)
      Metric.uniformity_basis_dist).tendsto_right_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
    intro k
    change dist (UniformFun.toFun (γ t₀) k) (UniformFun.toFun (γ t) k) < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    have heq :
        ((1 - (t₀ : ℝ)) * (f' k : ℝ) + (t₀ : ℝ) * (g' k : ℝ)) -
        ((1 - (t : ℝ)) * (f' k : ℝ) + (t : ℝ) * (g' k : ℝ)) =
        ((t : ℝ) - (t₀ : ℝ)) * ((f' k : ℝ) - (g' k : ℝ)) := by
      ring
    change |((1 - (t₀ : ℝ)) * (f' k : ℝ) + (t₀ : ℝ) * (g' k : ℝ)) -
        ((1 - (t : ℝ)) * (f' k : ℝ) + (t : ℝ) * (g' k : ℝ))| < ε
    rw [heq, abs_mul]
    have hfg : |(f' k : ℝ) - (g' k : ℝ)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(f' k).2.1, (g' k).2.2],
        by linarith [(f' k).2.2, (g' k).2.1]⟩
    have hdt : |(t : ℝ) - (t₀ : ℝ)| < ε := by
      simpa [Subtype.dist_eq, Real.dist_eq] using Metric.mem_ball.mp ht
    exact (mul_le_of_le_one_right (abs_nonneg _) hfg).trans_lt hdt
  refine ⟨⟨⟨γ, hγ_cont⟩, ?_, ?_⟩⟩
  · apply UniformFun.toFun.injective
    ext k
    simp [γ, f']
  · apply UniformFun.toFun.injective
    ext k
    simp [γ, g']

private theorem joined_onePoint_uniformFun_nat_unitInterval_infty :
    Joined (unitIntervalTent 0 : OnePoint (ℕ →ᵤ I)) ∞ := by
  classical
  let p : I → OnePoint (ℕ →ᵤ I) := fun t ↦
    if (t : ℝ) < 1 then ↑(unitIntervalTent ((t : ℝ) / (1 - (t : ℝ)))) else ∞
  have hp_cont : Continuous p := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht₀ : (t₀ : ℝ) < 1
    · have h_open : IsOpen {t : I | (t : ℝ) < 1} :=
        isOpen_lt continuous_subtype_val continuous_const
      have hf_cont : ContinuousAt
          (fun t : I ↦ (unitIntervalTent ((t : ℝ) / (1 - (t : ℝ))) : OnePoint (ℕ →ᵤ I))) t₀ := by
        refine OnePoint.continuous_coe.continuousAt.comp
          (continuous_unitIntervalTent.continuousAt.comp ?_)
        exact continuous_subtype_val.continuousAt.div
          (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_ne_zero.mpr ht₀.ne')
      refine hf_cont.congr ?_
      filter_upwards [h_open.mem_nhds ht₀] with t ht
      dsimp only [p]
      exact (ite_eq_left_iff.mpr fun h ↦ absurd ht h).symm
    · have ht₀_eq : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (not_lt.mp ht₀)
      have hp_t₀ : p t₀ = ∞ := ite_eq_right_iff.mpr fun h ↦ absurd h ht₀
      rw [ContinuousAt, hp_t₀, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
      rintro K ⟨_, hK_comp⟩
      let U : (ℕ →ᵤ I) → Set (ℕ →ᵤ I) := fun g ↦
        {h | ∀ k, dist (UniformFun.toFun g k) (UniformFun.toFun h k) < 1 / 4}
      have hU_nhds : ∀ g : ℕ →ᵤ I, U g ∈ 𝓝 g := fun g ↦
        (UniformFun.hasBasis_nhds_of_basis ℕ I g Metric.uniformity_basis_dist).mem_iff.mpr
          ⟨1 / 4, by norm_num, Subset.rfl⟩
      obtain ⟨F, hF⟩ := hK_comp.elim_finite_subcover (fun g : ℕ →ᵤ I ↦ interior (U g))
        (fun _ ↦ isOpen_interior)
        fun g _ ↦ mem_iUnion.mpr ⟨g, mem_interior_iff_mem_nhds.mpr (hU_nhds g)⟩
      let bound : (ℕ →ᵤ I) → ℝ := fun g ↦
        if h : ∃ x : ℝ, 0 ≤ x ∧ unitIntervalTent x ∈ U g then h.choose + 2 else 0
      let N : ℕ := F.sup fun g ↦ ⌈bound g⌉₊
      have hN_avoid : ∀ x : ℝ, (N : ℝ) ≤ x → unitIntervalTent x ∉ K := by
        intro x hxN hxK
        rcases mem_iUnion₂.mp (hF hxK) with ⟨g, hgF, hg⟩
        have hx_nonneg : 0 ≤ x := (Nat.cast_nonneg N).trans hxN
        have hxU : unitIntervalTent x ∈ U g := interior_subset hg
        have hex : ∃ y : ℝ, 0 ≤ y ∧ unitIntervalTent y ∈ U g := ⟨x, hx_nonneg, hxU⟩
        have hdiff : |x - hex.choose| < 2 :=
          unitIntervalTent_dist_lt_two hx_nonneg hxU hex.choose_spec.2
        have hx_lt_bound : x < bound g := by
          have : x - hex.choose < 2 := (abs_lt.mp hdiff).2
          simpa [bound, hex] using by linarith
        have hle_ceil : bound g ≤ (⌈bound g⌉₊ : ℝ) := Nat.le_ceil _
        have hle_sup : ⌈bound g⌉₊ ≤ N := by
          dsimp only [N]
          exact Finset.le_sup (f := fun g ↦ ⌈bound g⌉₊) hgF
        have hle_N : (⌈bound g⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hle_sup
        linarith
      have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      have h_open : IsOpen {t : I | 1 - 1 / ((N : ℝ) + 2) < (t : ℝ)} :=
        isOpen_lt continuous_const continuous_subtype_val
      have h_mem : t₀ ∈ {t : I | 1 - 1 / ((N : ℝ) + 2) < (t : ℝ)} := by
        change 1 - 1 / ((N : ℝ) + 2) < (t₀ : ℝ)
        rw [ht₀_eq]
        linarith [one_div_pos.mpr hN_pos]
      filter_upwards [h_open.mem_nhds h_mem] with t ht
      change 1 - 1 / ((N : ℝ) + 2) < (t : ℝ) at ht
      by_cases hlt : (t : ℝ) < 1
      · left
        have hp_t : p t = ↑(unitIntervalTent ((t : ℝ) / (1 - (t : ℝ)))) :=
          ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        rw [hp_t]
        refine ⟨unitIntervalTent ((t : ℝ) / (1 - (t : ℝ))), hN_avoid _ ?_, rfl⟩
        have h_pos_sub : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt
        have h_sub_lt : 1 - (t : ℝ) < 1 / ((N : ℝ) + 2) := by linarith
        have h_inv_gt : (N : ℝ) + 2 < 1 / (1 - (t : ℝ)) := by
          rw [lt_div_iff₀ h_pos_sub]
          have := (lt_div_iff₀ hN_pos).mp h_sub_lt
          linarith
        have h_div_eq : (t : ℝ) / (1 - (t : ℝ)) = 1 / (1 - (t : ℝ)) - 1 := by
          have hne : 1 - (t : ℝ) ≠ 0 := h_pos_sub.ne'
          field_simp
          ring
        linarith
      · right
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hlt
  refine ⟨⟨⟨p, hp_cont⟩, ?_, ?_⟩⟩
  · dsimp only [p]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) < 1) h]
    simp
  · dsimp only [p]
    exact ite_eq_right_iff.mpr fun h ↦ by norm_num at h

/-- Example 2 (Section 2, L174-176): `OnePoint (ℕ →ᵤ I)` is path-connected. -/
theorem pathConnectedSpace_onePoint_uniformFun_nat_unitInterval :
    PathConnectedSpace (OnePoint (ℕ →ᵤ I)) where
  nonempty := inferInstance
  joined a b := by
    have hj : ∀ f : ℕ →ᵤ I, Joined (f : OnePoint (ℕ →ᵤ I)) ∞ := fun f ↦
      ((joined_uniformFun_nat_unitInterval f (unitIntervalTent 0)).map
        OnePoint.continuous_coe).trans joined_onePoint_uniformFun_nat_unitInterval_infty
    induction a using OnePoint.rec with
    | infty =>
      induction b using OnePoint.rec with
      | infty => exact Joined.refl ∞
      | coe g => exact (hj g).symm
    | coe f =>
      induction b using OnePoint.rec with
      | infty => exact hj f
      | coe g => exact (hj f).trans (hj g).symm

/-! #### Ultrafilter counterexample when `[CompactlyGeneratedSpace X]` is omitted -/

/-- A fixed free (non-principal) ultrafilter on $\mathbb{N}$
($\mathscr{F} \leq \mathrm{cofinite}$). -/
noncomputable def freeUltrafilterNat : Ultrafilter ℕ :=
  Classical.choose (Ultrafilter.exists_le (cofinite : Filter ℕ))

private theorem freeUltrafilterNat_le_cofinite :
    (freeUltrafilterNat : Filter ℕ) ≤ cofinite :=
  Classical.choose_spec (Ultrafilter.exists_le (cofinite : Filter ℕ))

/-- The ultrafilter space on $\mathbb{N} \cup \{\infty\}$ associated to a free ultrafilter on
$\mathbb{N}$: a non-locally compact Hausdorff space (not compactly generated) whose one-point
compactification `OnePoint UltrafilterSpace` is *not* weakly Hausdorff, demonstrating that
`[CompactlyGeneratedSpace X]` is essential in Example 2. -/
inductive UltrafilterSpace : Type
  | infty : UltrafilterSpace
  | nat (n : ℕ) : UltrafilterSpace

private theorem UltrafilterSpace.nat_injective : Injective UltrafilterSpace.nat :=
  fun _ _ h ↦ UltrafilterSpace.nat.inj h

instance : TopologicalSpace UltrafilterSpace where
  IsOpen U :=
    UltrafilterSpace.infty ∈ U →
      {n : ℕ | UltrafilterSpace.nat n ∈ U} ∈ (freeUltrafilterNat : Filter ℕ)
  isOpen_univ _ := univ_mem
  isOpen_inter _ _ hs ht hnone := inter_mem (hs hnone.1) (ht hnone.2)
  isOpen_sUnion _ hS := by
    rintro ⟨U, hUS, hnoneU⟩
    exact mem_of_superset (hS U hUS hnoneU) fun _ hn ↦ ⟨U, hUS, hn⟩

private theorem UltrafilterSpace.isOpen_iff (U : Set UltrafilterSpace) :
    IsOpen U ↔
      (UltrafilterSpace.infty ∈ U →
        {n : ℕ | UltrafilterSpace.nat n ∈ U} ∈ (freeUltrafilterNat : Filter ℕ)) :=
  Iff.rfl

private theorem UltrafilterSpace.isOpen_singleton_nat (n : ℕ) :
    IsOpen ({UltrafilterSpace.nat n} : Set UltrafilterSpace) := by
  rw [UltrafilterSpace.isOpen_iff]
  intro h
  exact False.elim (UltrafilterSpace.noConfusion (mem_singleton_iff.mp h))

private theorem UltrafilterSpace.isOpen_compl_singleton_nat (n : ℕ) :
    IsOpen ({UltrafilterSpace.nat n}ᶜ : Set UltrafilterSpace) := by
  rw [UltrafilterSpace.isOpen_iff]
  intro _
  apply freeUltrafilterNat_le_cofinite
  rw [mem_cofinite]
  have heq : {k : ℕ | UltrafilterSpace.nat k ∈ ({UltrafilterSpace.nat n}ᶜ : Set _)}ᶜ = {n} := by
    ext k
    simp
  rw [heq]
  exact finite_singleton n

instance : T2Space UltrafilterSpace where
  t2 x y hxy := by
    cases x with
    | infty =>
      cases y with
      | infty => exact False.elim (hxy rfl)
      | nat n =>
        refine ⟨{UltrafilterSpace.nat n}ᶜ, {UltrafilterSpace.nat n},
          UltrafilterSpace.isOpen_compl_singleton_nat n,
          UltrafilterSpace.isOpen_singleton_nat n, ?_, mem_singleton _, disjoint_compl_left⟩
        simp
    | nat n =>
      cases y with
      | infty =>
        refine ⟨{UltrafilterSpace.nat n}, {UltrafilterSpace.nat n}ᶜ,
          UltrafilterSpace.isOpen_singleton_nat n,
          UltrafilterSpace.isOpen_compl_singleton_nat n, mem_singleton _, ?_,
          disjoint_compl_right⟩
        simp
      | nat m =>
        have hnm : n ≠ m := fun h ↦ hxy (congrArg UltrafilterSpace.nat h)
        refine ⟨{UltrafilterSpace.nat n}, {UltrafilterSpace.nat m},
          UltrafilterSpace.isOpen_singleton_nat n,
          UltrafilterSpace.isOpen_singleton_nat m, mem_singleton _, mem_singleton _, ?_⟩
        rw [disjoint_singleton]
        exact fun h ↦ hnm (UltrafilterSpace.nat.inj h)

private theorem UltrafilterSpace.finite_of_notMem_freeUltrafilter
    {K : Set UltrafilterSpace} (hK : IsCompact K) {S : Set ℕ}
    (hSK : ∀ n ∈ S, UltrafilterSpace.nat n ∈ K)
    (hS : S ∉ (freeUltrafilterNat : Filter ℕ)) : S.Finite := by
  let C : Set UltrafilterSpace := UltrafilterSpace.nat '' S
  have hC_sub : C ⊆ K := by
    rintro _ ⟨n, hn, rfl⟩
    exact hSK n hn
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff, UltrafilterSpace.isOpen_iff]
    intro _
    have hpre : {n : ℕ | UltrafilterSpace.nat n ∈ Cᶜ} = Sᶜ := by
      ext n
      simp [C]
    rw [hpre]
    exact Ultrafilter.compl_mem_iff_notMem.mpr hS
  have hC_comp : IsCompact C := hK.of_isClosed_subset hC_closed hC_sub
  have hcov : C ⊆ ⋃ n : ℕ, ({UltrafilterSpace.nat n} : Set UltrafilterSpace) := by
    rintro _ ⟨n, _, rfl⟩
    exact mem_iUnion.mpr ⟨n, mem_singleton _⟩
  obtain ⟨t, ht⟩ :=
    hC_comp.elim_finite_subcover (fun n : ℕ ↦ ({UltrafilterSpace.nat n} : Set _))
      UltrafilterSpace.isOpen_singleton_nat hcov
  refine t.finite_toSet.subset fun n hn ↦ ?_
  have hmem := ht (mem_image_of_mem UltrafilterSpace.nat hn)
  rcases mem_iUnion₂.mp hmem with ⟨m, hmt, hnm⟩
  have h_eq : n = m := UltrafilterSpace.nat.inj (mem_singleton_iff.mp hnm)
  exact h_eq ▸ hmt

/-- Every compact subset of `UltrafilterSpace` is finite. -/
theorem UltrafilterSpace.finite_of_isCompact {K : Set UltrafilterSpace} (hK : IsCompact K) :
    K.Finite := by
  let A : Set ℕ := {n : ℕ | UltrafilterSpace.nat n ∈ K}
  suffices hA : A.Finite by
    have hsub : K ⊆ insert UltrafilterSpace.infty (UltrafilterSpace.nat '' A) := by
      intro x hx
      cases x with
      | infty => exact mem_insert _ _
      | nat n => exact mem_insert_of_mem _ ⟨n, hx, rfl⟩
    exact ((hA.image _).insert _).subset hsub
  by_contra hA_inf
  change A.Infinite at hA_inf
  let emb : ℕ ↪ A := Set.Infinite.natEmbedding A hA_inf
  let e : ℕ → ℕ := fun k ↦ (emb k : ℕ)
  have he_inj : Injective e := fun k m h ↦
    emb.injective (Subtype.ext h)
  have he_mem : ∀ k : ℕ, e k ∈ A := fun k ↦ (emb k).2
  let S₁ : Set ℕ := range (fun k : ℕ ↦ e (2 * k))
  let S₂ : Set ℕ := range (fun k : ℕ ↦ e (2 * k + 1))
  have hS₁_inf : S₁.Infinite :=
    infinite_range_of_injective fun k m h ↦ by
      have := he_inj h
      omega
  have hS₂_inf : S₂.Infinite :=
    infinite_range_of_injective fun k m h ↦ by
      have := he_inj h
      omega
  have hS₁_mem : S₁ ∈ (freeUltrafilterNat : Filter ℕ) := by
    by_contra hnot
    refine hS₁_inf (UltrafilterSpace.finite_of_notMem_freeUltrafilter hK ?_ hnot)
    rintro _ ⟨k, rfl⟩
    exact he_mem (2 * k)
  have hS₂_mem : S₂ ∈ (freeUltrafilterNat : Filter ℕ) := by
    by_contra hnot
    refine hS₂_inf (UltrafilterSpace.finite_of_notMem_freeUltrafilter hK ?_ hnot)
    rintro _ ⟨k, rfl⟩
    exact he_mem (2 * k + 1)
  have hdisj : S₁ ∩ S₂ = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨k, rfl⟩, ⟨m, hm⟩⟩
    have := he_inj hm
    omega
  have hempty : (∅ : Set ℕ) ∈ (freeUltrafilterNat : Filter ℕ) :=
    hdisj ▸ inter_mem hS₁_mem hS₂_mem
  exact empty_notMem _ hempty

/-- `UltrafilterSpace` is a Hausdorff space that is not weakly locally compact. -/
theorem not_weaklyLocallyCompactSpace_ultrafilterSpace :
    ¬ WeaklyLocallyCompactSpace UltrafilterSpace := by
  intro _
  obtain ⟨K, hK, hK_nhds⟩ := exists_compact_mem_nhds UltrafilterSpace.infty
  obtain ⟨U, hUK, hU_open, hnoneU⟩ := mem_nhds_iff.mp hK_nhds
  have hU_mem : {n : ℕ | UltrafilterSpace.nat n ∈ U} ∈ (freeUltrafilterNat : Filter ℕ) :=
    (UltrafilterSpace.isOpen_iff U).mp hU_open hnoneU
  have hU_fin : {n : ℕ | UltrafilterSpace.nat n ∈ U}.Finite := by
    refine ((UltrafilterSpace.finite_of_isCompact hK).preimage
      UltrafilterSpace.nat_injective.injOn).subset fun n hn ↦ hUK hn
  have hcompl_cof : {n : ℕ | UltrafilterSpace.nat n ∈ U}ᶜ ∈ cofinite := by
    rwa [mem_cofinite, compl_compl]
  have hcompl_mem : {n : ℕ | UltrafilterSpace.nat n ∈ U}ᶜ ∈ (freeUltrafilterNat : Filter ℕ) :=
    freeUltrafilterNat_le_cofinite hcompl_cof
  exact empty_notMem (freeUltrafilterNat : Filter ℕ)
    (inter_compl_self _ ▸ inter_mem hU_mem hcompl_mem)

/-- The one-point compactification `OnePoint UltrafilterSpace` is *not* weakly Hausdorff, providing
a counterexample to Example 2 when `[CompactlyGeneratedSpace X]` is omitted. -/
theorem not_weakHausdorffSpace_onePoint_ultrafilterSpace :
    ¬ WeakHausdorffSpace (OnePoint UltrafilterSpace) := by
  intro hwh
  let f : OnePoint ℕ → OnePoint UltrafilterSpace :=
    OnePoint.map UltrafilterSpace.nat
  have hf_cont : Continuous f := by
    refine OnePoint.continuous_map continuous_of_discreteTopology ?_
    rw [coclosedCompact_eq_cocompact, cocompact_eq_cofinite,
      hasBasis_coclosedCompact.tendsto_right_iff]
    rintro K ⟨_, hK_comp⟩
    rw [Filter.Eventually, mem_cofinite]
    have hpre : {n : ℕ | UltrafilterSpace.nat n ∈ Kᶜ}ᶜ =
        UltrafilterSpace.nat ⁻¹' K := by
      ext n
      simp
    rw [hpre]
    exact (UltrafilterSpace.finite_of_isCompact hK_comp).preimage
      UltrafilterSpace.nat_injective.injOn
  have hclosed : IsClosed (range f) :=
    (weakHausdorffSpace_iff.mp hwh) (OnePoint ℕ) f hf_cont
  have hcompl : (range f)ᶜ =
      ((↑) : UltrafilterSpace → OnePoint UltrafilterSpace) '' {UltrafilterSpace.infty} := by
    ext z
    constructor
    · intro hz
      induction z using OnePoint.rec with
      | infty =>
        exact False.elim (hz ⟨∞, rfl⟩)
      | coe x =>
        cases x with
        | infty =>
          exact ⟨UltrafilterSpace.infty, mem_singleton _, rfl⟩
        | nat n =>
          exact False.elim (hz ⟨(n : OnePoint ℕ), rfl⟩)
    · rintro ⟨_, hmem, rfl⟩ ⟨y, hy⟩
      rw [mem_singleton_iff.mp hmem] at hy
      induction y using OnePoint.rec with
      | infty =>
        exact OnePoint.infty_ne_coe _ hy
      | coe n =>
        exact UltrafilterSpace.noConfusion (OnePoint.coe_injective hy)
  have hopen_img :
      IsOpen (((↑) : UltrafilterSpace → OnePoint UltrafilterSpace) ''
        {UltrafilterSpace.infty}) :=
    hcompl ▸ hclosed.isOpen_compl
  have hopen_none : IsOpen ({UltrafilterSpace.infty} : Set UltrafilterSpace) :=
    OnePoint.isOpen_image_coe.mp hopen_img
  have hempty : (∅ : Set ℕ) ∈ (freeUltrafilterNat : Filter ℕ) := by
    have hmem := (UltrafilterSpace.isOpen_iff _).mp hopen_none (mem_singleton _)
    have heq : {n : ℕ | UltrafilterSpace.nat n ∈ ({UltrafilterSpace.infty} : Set _)} = ∅ := by
      ext n
      simp
    rwa [heq] at hmem
  exact empty_notMem _ hempty

/-- Consequently, `UltrafilterSpace` is not compactly generated. -/
theorem not_compactlyGeneratedSpace_ultrafilterSpace :
    ¬ CompactlyGeneratedSpace UltrafilterSpace :=
  fun _ ↦ not_weakHausdorffSpace_onePoint_ultrafilterSpace weakHausdorffSpace_onePoint

/-! ### Lemma 4: $\Delta$-Hausdorff spaces permit loop deletion (Section 2, L180-188) -/

/-- Lemma 4 (Section 2, L180-188): If $X$ is $\Delta$-Hausdorff, then
$X$ permits loop deletion. -/
instance PermitsLoopDeletion.of_deltaHausdorffSpace [DeltaHausdorffSpace X] :
    PermitsLoopDeletion X where
  eq_of_antitone_monotone_tendsto {x y} α {a b} ha_anti _ _ ha0 hb1 heq := by
    have hlim_y : Tendsto (fun m : ℕ ↦ α (b m)) atTop (𝓝 y) := by
      have h := (α.continuous.tendsto 1).comp hb1
      rwa [α.target] at h
    have hy_mem : ∀ n : ℕ, ∃ t ∈ Icc (0 : I) (a n), α t = y := fun n ↦ by
      have hclosed : IsClosed (α '' Icc (0 : I) (a n)) :=
        DeltaHausdorffSpace.isClosed_image_Icc α 0 (a n)
      have hev : ∀ᶠ m : ℕ in atTop, α (b m) ∈ α '' Icc (0 : I) (a n) := by
        rw [eventually_atTop]
        refine ⟨n, fun m hmn ↦ ⟨a m, ⟨(a m).2.1, ha_anti hmn⟩, heq m⟩⟩
      exact hclosed.mem_of_tendsto hlim_y hev
    choose t ht_mem ht_eq using hy_mem
    have ht_lim : Tendsto t atTop (𝓝 0) := by
      rw [tendsto_subtype_rng]
      have ha_real : Tendsto (fun n : ℕ ↦ (a n : ℝ)) atTop (𝓝 0) :=
        (continuous_subtype_val.tendsto (0 : I)).comp ha0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha_real
        (fun n ↦ (ht_mem n).1) (fun n ↦ (ht_mem n).2)
    have hlim_x : Tendsto (fun n : ℕ ↦ α (t n)) atTop (𝓝 x) := by
      have h := (α.continuous.tendsto 0).comp ht_lim
      rwa [α.source] at h
    have hconst : (fun n : ℕ ↦ α (t n)) = fun _ : ℕ ↦ y := funext ht_eq
    rw [hconst] at hlim_x
    have : T1Space X := DeltaHausdorffSpace.to_t1Space
    have hx_mem : x ∈ ({y} : Set X) :=
      isClosed_singleton.mem_of_tendsto hlim_x (Eventually.of_forall fun _ ↦ mem_singleton y)
    exact mem_singleton_iff.mp hx_mem

/-! ### Lemma 5: Injective paths in $\Delta$-Hausdorff spaces (Section 2, L193-199) -/

/-- Left endpoint $k / (n + 1) \in [0, 1]$ of the $k$-th uniform subinterval of $[0, 1]$ at stage
$n \in \mathbb{N}$ (for $k < n + 1$). -/
private noncomputable def uniformSubintervalLeft (n : ℕ) (k : Fin (n + 1)) : I :=
  ⟨(k : ℝ) / ((n : ℝ) + 1),
    div_nonneg (Nat.cast_nonneg k) (by positivity),
    (div_le_one (by positivity)).mpr
      (by exact_mod_cast (Nat.le_of_lt k.isLt : (k : ℕ) ≤ n + 1))⟩

/-- Right endpoint $(k + 1) / (n + 1) \in [0, 1]$ of the $k$-th uniform subinterval of $[0, 1]$ at
stage $n \in \mathbb{N}$ (for $k < n + 1$). -/
private noncomputable def uniformSubintervalRight (n : ℕ) (k : Fin (n + 1)) : I :=
  ⟨((k : ℝ) + 1) / ((n : ℝ) + 1),
    div_nonneg (by positivity) (by positivity),
    (div_le_one (by positivity)).mpr
      (by exact_mod_cast (Nat.succ_le_of_lt k.isLt : (k : ℕ) + 1 ≤ n + 1))⟩

/-- The $k$-th closed subinterval $[k/(n+1), (k+1)/(n+1)] \subseteq [0, 1]$. -/
private noncomputable def uniformSubinterval (n : ℕ) (k : Fin (n + 1)) : Set I :=
  Icc (uniformSubintervalLeft n k) (uniformSubintervalRight n k)

private theorem exists_mem_uniformSubinterval (n : ℕ) (t : I) :
    ∃ k : Fin (n + 1), t ∈ uniformSubinterval n k := by
  let m : ℕ := min n ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊
  let k : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le (min_le_left n _)⟩
  refine ⟨k, ?_, ?_⟩
  · change (m : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ)
    rw [div_le_iff₀ (by positivity)]
    have hm_le : m ≤ ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ := min_le_right n _
    have hcast : (m : ℝ) ≤ (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) := by exact_mod_cast hm_le
    exact hcast.trans (Nat.floor_le (mul_nonneg t.2.1 (by positivity)))
  · change (t : ℝ) ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1)
    rw [le_div_iff₀ (by positivity)]
    by_cases hle : ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ ≤ n
    · have hm_eq : m = ⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ := min_eq_right hle
      rw [hm_eq]
      exact (Nat.lt_floor_add_one ((t : ℝ) * ((n : ℝ) + 1))).le
    · have hm_eq : m = n := min_eq_left (le_of_not_ge hle)
      rw [hm_eq]
      nlinarith [t.2.2]

private theorem dist_le_of_mem_uniformSubinterval {n : ℕ} {k : Fin (n + 1)} {s t : I}
    (hs : s ∈ uniformSubinterval n k) (ht : t ∈ uniformSubinterval n k) :
    dist s t ≤ 1 / ((n : ℝ) + 1) := by
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  have hs1 : (k : ℝ) / ((n : ℝ) + 1) ≤ (s : ℝ) := hs.1
  have hs2 : (s : ℝ) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := hs.2
  have ht1 : (k : ℝ) / ((n : ℝ) + 1) ≤ (t : ℝ) := ht.1
  have ht2 : (t : ℝ) ≤ ((k : ℝ) + 1) / ((n : ℝ) + 1) := ht.2
  have hdiff :
      ((k : ℝ) + 1) / ((n : ℝ) + 1) - (k : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
    ring
  constructor <;> linarith

/-- Lemma 5 (Section 2, L193-199): If $X$ is $\Delta$-Hausdorff,
then every injective path in $X$ is a closed embedding. -/
theorem DeltaHausdorffSpace.isClosedEmbedding_of_injective_path [DeltaHausdorffSpace X]
    {x y : X} (α : Path x y) (hα : Injective α) : IsClosedEmbedding α := by
  refine .of_continuous_injective_isClosedMap α.continuous hα fun C hC ↦ ?_
  let F : ℕ → Set I := fun n ↦
    ⋃ (k : Fin (n + 1)) (_ : (uniformSubinterval n k ∩ C).Nonempty), uniformSubinterval n k
  have hC_eq : C = ⋂ n : ℕ, F n := by
    refine Subset.antisymm (subset_iInter fun n t htC ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨k, htk⟩ := exists_mem_uniformSubinterval n t
      exact mem_iUnion₂.mpr ⟨k, ⟨t, htk, htC⟩, htk⟩
    · rw [← hC.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have htn : t ∈ F n := mem_iInter.mp ht n
      rcases mem_iUnion₂.mp htn with ⟨k, ⟨s, hs_sub, hsC⟩, ht_sub⟩
      exact ⟨s, hsC, (dist_le_of_mem_uniformSubinterval ht_sub hs_sub).trans_lt hn⟩
  have hαC_eq : α '' C = ⋂ n : ℕ, α '' F n := by
    ext z
    simp only [mem_image, mem_iInter]
    constructor
    · rintro ⟨t, htC, rfl⟩ n
      exact ⟨t, (hC_eq ▸ htC |> mem_iInter.mp) n, rfl⟩
    · intro hz
      obtain ⟨t₀, _, rfl⟩ := hz 0
      refine ⟨t₀, ?_, rfl⟩
      rw [hC_eq, mem_iInter]
      intro n
      obtain ⟨t, htF, hαt⟩ := hz n
      rwa [hα hαt] at htF
  rw [hαC_eq]
  refine isClosed_iInter fun n ↦ ?_
  have himg : α '' F n =
      ⋃ (k : Fin (n + 1)) (_ : (uniformSubinterval n k ∩ C).Nonempty),
        α '' uniformSubinterval n k := by
    simp_rw [F, image_iUnion]
  rw [himg]
  refine isClosed_iUnion_of_finite fun k ↦ isClosed_iUnion_of_finite fun _ ↦ ?_
  exact DeltaHausdorffSpace.isClosed_image_Icc α
    (uniformSubintervalLeft n k) (uniformSubintervalRight n k)

/-! ### Theorem 6: Path-connected $\Delta$-Hausdorff spaces are arcwise connected (L201-214) -/

/-- Theorem 6 (Section 2, L203-205): Every path-connected, $\Delta$-Hausdorff
topological space is arcwise connected. -/
theorem arcwiseConnectedSpace_of_isPathConnectedSpace_of_deltaHausdorffSpace
    [DeltaHausdorffSpace X] (hpath : IsPathConnectedSpace X) :
    ArcwiseConnectedSpace X :=
  arcwiseConnectedSpace_of_permitsLoopDeletion hpath fun _ _ β hinj ↦
    (DeltaHausdorffSpace.isClosedEmbedding_of_injective_path β hinj).isEmbedding

/-- Typeclass instance form of Theorem 6: every `PathConnectedSpace` that is a
`DeltaHausdorffSpace` is an `ArcwiseConnectedSpace`. -/
instance DeltaHausdorffSpace.arcwiseConnectedSpace [PathConnectedSpace X] [DeltaHausdorffSpace X] :
    ArcwiseConnectedSpace X :=
  arcwiseConnectedSpace_of_isPathConnectedSpace_of_deltaHausdorffSpace
    isPathConnectedSpace_of_pathConnectedSpace

/-- Section 2, L213 ("hard" direction of the closing characterization): in any $\Delta$-Hausdorff
space $X$, every non-loop path $\alpha : [0, 1] \to X$ admits a collapsible maximal
loop-cancellation $\mathscr{U} \in \mathscr{L}(\alpha)$ and an injective $\mathscr{U}$-reduction
$\beta$ (which is a closed embedding). -/
theorem DeltaHausdorffSpace.exists_injective_isReduction [DeltaHausdorffSpace X]
    {x y : X} (α : Path x y) (hnot_loop : ¬ IsLoop α) :
    ∃ (𝒰 : LoopCancellation α) (_ : 𝒰.IsMaximal) (_ : 𝒰.IsCollapsible) (β : Path x y),
      𝒰.IsReduction β ∧ Injective β ∧ IsClosedEmbedding β := by
  obtain ⟨𝒰, hmax⟩ := exists_isMaximal_loopCancellation α
  have hcoll : 𝒰.IsCollapsible := 𝒰.isCollapsible_of_isMaximal hnot_loop hmax
  obtain ⟨β, hβ⟩ := hcoll.exists_isReduction
  have hinj : Injective β := 𝒰.injective_of_isReduction_of_isMaximal hmax hβ
  exact ⟨𝒰, hmax, hcoll, β, hβ, hinj,
    DeltaHausdorffSpace.isClosedEmbedding_of_injective_path β hinj⟩

end Papers.arxiv_2207_07242
