module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Di Donato, Enrico Le Donne,
   "Intrinsically Lipschitz sections and applications to metric groups", arXiv:2205.02086v2,
   https://arxiv.org/abs/2205.02086v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02086.AhlforsRegularity
public import Papers.arxiv_2205_02086.MetricGroups
public import PaperLib.Geometry.SubRiemannian.CarnotGroup
public import PaperLib.MeasureTheory.Group.AutomorphismModulus
import Mathlib.Topology.UrysohnsLemma

/-!
# Conjugation Haar Modulus, Group Ahlfors Regularity, and Homogeneous Carnot Splittings

This module formalizes Remark `remHaar` and Theorem `theoremAhlfors` (Section 6.7), together with
Proposition `ideaCarnot` part `(i)` (Section 1 / Section 6.6) and the global and local Ahlfors
regularity of nontrivial closed homogeneous subgroups of Carnot groups (Section 6.7), from
Daniela Di Donato and Enrico Le Donne, *Intrinsically Lipschitz sections and applications to
metric groups* (`arXiv:2205.02086`, `2023_10_02-DD_LD.tex`), under standard Lean axioms.

## Main declarations

- `conjAut`, `conjAut_apply`, `coe_conjAut_apply`, `conjAut_symm`, `conjAut_mul`, `conjAut_one`,
  `measure_image_conjAut`, `continuous_mulEquivHaarChar_conjAut`,
  `exists_bound_mulEquivHaarChar_conjAut_on_compact`: conjugation automorphisms `N ≃ₜ* N` of a
  closed normal subgroup, continuity of their Haar modulus `g ↦ mulEquivHaarChar (conjAut N g)`,
  and uniform bounds on compact subsets (`remHaar`).
- `continuous_splitProjRight_of_lipschitz`, `continuous_splitProjLeftSub_of_lipschitz`,
  `splitQuotientHomeomorph`, `isOpenQuotientMap_splitProjLeftSub`, `image_splitProjLeftSub_ball_eq`,
  `measure_image_splitProjLeftSub_ball_eq`, `hasFiberBallMeasureComparison_splitProjLeftSub`,
  `isLocallyAhlforsRegularOn_coe_iff`, `isLocallyAhlforsRegularOn_of_semidirect_lipschitz`:
  topological quotient identification `G ⧸ H ≃ₜ N`, exact ball-projection conjugation formula,
  fiber-ball measure comparison, and local `Q`-Ahlfors regularity of intrinsically Lipschitz
  graphs in semidirect metric groups (`theoremAhlfors`).
- `IsHomogeneousSubgroup`, `isHomogeneousSubgroup_def`, `isHomogeneousSubgroup_iff`,
  `dilationAut`, `splitProjLeft_dilation`, `splitProjRight_dilation`,
  `exists_bound_splitProjRight_on_sphere`, `ideaCarnot_i`,
  `exists_homDim_isAhlforsRegular_homogeneousSubgroup`: homogeneous subgroups, Lipschitz projections
  of homogeneous Carnot splittings (`ideaCarnot.i`), and Ahlfors regularity of nontrivial closed
  homogeneous subgroups of Carnot groups.

## Source correspondence

In `2023_10_02-DD_LD.tex` (`arXiv:2205.02086`):
- Proposition `\label{ideaCarnot}` part `(i)` (lines 365–372, 1985–1988): `IsHomogeneousSubgroup`,
  `splitProjLeft_dilation`, `splitProjRight_dilation`, `exists_bound_splitProjRight_on_sphere`,
  `ideaCarnot_i`.
- Remark `\label{remHaar}` (lines 2099–2117): `conjAut`, `measure_image_conjAut`,
  `continuous_mulEquivHaarChar_conjAut`, `exists_bound_mulEquivHaarChar_conjAut_on_compact`.
- Equation `\eqref{equation9.03}` (lines 2173–2185): `image_splitProjLeftSub_ball_eq`.
- Equation `\eqref{Ahlfors27ott.112finale}` (lines 2156–2190):
  `measure_image_splitProjLeftSub_ball_eq`, `hasFiberBallMeasureComparison_splitProjLeftSub`.
- Theorem `\label{theoremAhlfors}` (lines 2121–2206):
  `isLocallyAhlforsRegularOn_of_semidirect_lipschitz`.
- Homogeneous subgroup Ahlfors regularity in Section 6.7 (line 2216):
  `exists_homDim_isAhlforsRegular_homogeneousSubgroup`.
-/

public section

namespace Papers.arxiv_2205_02086

open Filter Function Metric MeasureTheory Set Topology TopologicalGroup
open scoped ENNReal NNReal Pointwise

/-! ### Part 1: Conjugation Haar Modulus and Remark `remHaar` -/

section ConjHaarModulus

/-- Conjugation by `g : G` restricted to a normal subgroup `N : Subgroup G` as a topological group
automorphism `N ≃ₜ* N`. -/
def conjAut {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [hN : N.Normal] (g : G) : N ≃ₜ* N where
  toFun n := ⟨g * (n : G) * g⁻¹, hN.conj_mem (n : G) n.2 g⟩
  invFun n := ⟨g⁻¹ * (n : G) * g, by simpa only [inv_inv] using hN.conj_mem (n : G) n.2 g⁻¹⟩
  left_inv n := Subtype.ext (by group)
  right_inv n := Subtype.ext (by group)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- Evaluation of `conjAut N g` on `n : N`. -/
@[grind =]
theorem conjAut_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [hN : N.Normal] (g : G) (n : N) :
    conjAut N g n = ⟨g * (n : G) * g⁻¹, hN.conj_mem (n : G) n.2 g⟩ := by
  rw [conjAut]
  rfl

/-- Coercion of `conjAut N g n` to `G`. -/
@[simp, grind =]
theorem coe_conjAut_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g : G) (n : N) :
    (conjAut N g n : G) = g * (n : G) * g⁻¹ := by
  rw [conjAut]
  rfl

/-- Symmetry of `conjAut`: `(conjAut N g).symm = conjAut N g⁻¹`. -/
@[simp]
theorem conjAut_symm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g : G) :
    (conjAut N g).symm = conjAut N g⁻¹ := by
  apply ContinuousMulEquiv.ext
  intro n
  apply (conjAut N g).injective
  rw [(conjAut N g).apply_symm_apply]
  apply Subtype.ext
  simp [mul_assoc]

/-- Composition of `conjAut`: `conjAut N (g₁ * g₂) = (conjAut N g₂).trans (conjAut N g₁)`. -/
theorem conjAut_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] (g₁ g₂ : G) :
    conjAut N (g₁ * g₂) = (conjAut N g₂).trans (conjAut N g₁) := by
  ext n
  simp [mul_assoc]

/-- Identity conjugation: `conjAut N 1 = ContinuousMulEquiv.refl N`. -/
@[simp]
theorem conjAut_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N : Subgroup G) [N.Normal] :
    conjAut N (1 : G) = ContinuousMulEquiv.refl N := by
  ext n
  simp

/-- Conjugation by `g : G` scales any regular left Haar measure `μ_N` on a closed normal subgroup
`N` of a locally compact group `G` by `mulEquivHaarChar (conjAut N g)`. -/
theorem measure_image_conjAut {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {N : Subgroup G} [N.Normal] (hN_closed : IsClosed (N : Set G))
    [MeasurableSpace N] [BorelSpace N] (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular]
    (g : G) (E : Set N) :
    μ_N (conjAut N g '' E) =
      @MeasureTheory.mulEquivHaarChar N _ _ _ _ _ hN_closed.locallyCompactSpace (conjAut N g) •
        μ_N E := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  exact MeasureTheory.measure_image_mulEquiv μ_N (conjAut N g) E

private theorem continuous_mulEquivHaarChar_conjAut_aux {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]
    (hN_closed : IsClosed (N : Set G)) [MeasurableSpace N] [BorelSpace N] :
    let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
    Continuous (fun g : G ↦ (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ)) := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  let μ : Measure N := Measure.haar
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : N)
  have hI_pos : 0 < ∫ n, f n ∂μ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1
  have hcont_int : Continuous (fun g : G ↦ ∫ n, f (conjAut N g n) ∂μ) := by
    rw [continuous_iff_continuousAt]
    intro g₀
    obtain ⟨V, hV_comp, hV_nhds⟩ := exists_compact_mem_nhds g₀
    have hK_G : IsCompact ((fun p : G × N ↦ p.1⁻¹ * (p.2 : G) * p.1) '' (V ×ˢ tsupport f)) :=
      (hV_comp.prod hfc).image
        ((continuous_fst.inv.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_fst)
    let K : Set N := (Subtype.val : N → G) ⁻¹'
      ((fun p : G × N ↦ p.1⁻¹ * (p.2 : G) * p.1) '' (V ×ˢ tsupport f))
    have hK_comp : IsCompact K := hN_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK_G
    have hA : ContinuousOn (fun g : G ↦ ∫ n, f (conjAut N g n) ∂μ) V := by
      refine continuousOn_integral_of_compact_support hK_comp ?_ ?_
      · exact (f.continuous.comp
          (((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
            continuous_fst.inv).subtype_mk _)).continuousOn
      · intro g n hg hn
        contrapose! hn
        refine ⟨(g, conjAut N g n), ⟨hg, subset_tsupport _ hn⟩, ?_⟩
        simp [mul_assoc]
    exact hA.continuousAt hV_nhds
  have hformula : ∀ g : G,
      (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ) =
        (∫ n, f n ∂μ) / ∫ n, f (conjAut N g n) ∂μ := fun g ↦ by
    have hint := MeasureTheory.integral_comp_mulEquiv μ (conjAut N g) f
    rw [smul_eq_mul] at hint
    have hpos : (0 : ℝ) < MeasureTheory.mulEquivHaarChar (conjAut N g) :=
      NNReal.coe_pos.mpr (MeasureTheory.mulEquivHaarChar_pos (conjAut N g))
    rw [hint, eq_div_iff (mul_pos (inv_pos.mpr hpos) hI_pos).ne']
    calc
      (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ) *
          ((MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ)⁻¹ * ∫ n, f n ∂μ)
        = ((MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ) *
            (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ)⁻¹) * ∫ n, f n ∂μ :=
          (mul_assoc _ _ _).symm
      _ = ∫ n, f n ∂μ := by rw [mul_inv_cancel₀ hpos.ne', one_mul]
  have hint_ne : ∀ g : G, ∫ n, f (conjAut N g n) ∂μ ≠ 0 := fun g ↦ by
    rw [MeasureTheory.integral_comp_mulEquiv μ (conjAut N g) f, smul_eq_mul]
    exact (mul_pos (inv_pos.mpr (NNReal.coe_pos.mpr
      (MeasureTheory.mulEquivHaarChar_pos (conjAut N g)))) hI_pos).ne'
  exact (continuous_const.div hcont_int hint_ne).congr fun g ↦ (hformula g).symm

/-- Continuity of the conjugation Haar modulus `g ↦ (mulEquivHaarChar (conjAut N g) : ℝ)` on a
locally compact topological group `G` for any closed normal subgroup `N`. -/
theorem continuous_mulEquivHaarChar_conjAut {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {N : Subgroup G} [N.Normal]
    (hN_closed : IsClosed (N : Set G)) :
    let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
    let _ : MeasurableSpace N := borel N
    let _ : BorelSpace N := ⟨rfl⟩
    Continuous (fun g : G ↦ (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ)) := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  let _ : MeasurableSpace N := borel N
  let _ : BorelSpace N := ⟨rfl⟩
  exact continuous_mulEquivHaarChar_conjAut_aux hN_closed

/-- Remark `remHaar`: on any compact subset `K` of a locally compact topological group `G`, the
Haar modulus of conjugation on a closed normal subgroup `N` is uniformly bounded above by some
`C > 0`, and `μ_N (conjAut N g '' E) ≤ ENNReal.ofReal C * μ_N E` for all `g ∈ K` and
`E : Set N`. -/
theorem exists_bound_mulEquivHaarChar_conjAut_on_compact {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    {N : Subgroup G} [N.Normal] (hN_closed : IsClosed (N : Set G)) [MeasurableSpace N]
    [BorelSpace N] (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular] {K : Set G}
    (hK : IsCompact K) :
    let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
    ∃ C > (0 : ℝ), ∀ g ∈ K,
      (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ) ≤ C ∧
        ∀ E : Set N, μ_N (conjAut N g '' E) ≤ ENNReal.ofReal C * μ_N E := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  have hcont : Continuous (fun g : G ↦ (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ)) :=
    continuous_mulEquivHaarChar_conjAut_aux hN_closed
  obtain ⟨M, hM⟩ := hK.bddAbove_image hcont.continuousOn
  let C : ℝ := max 1 M
  have hC_pos : 0 < C := zero_lt_one.trans_le (le_max_left 1 M)
  refine ⟨C, hC_pos, fun g hg ↦ ?_⟩
  have hgC : (MeasureTheory.mulEquivHaarChar (conjAut N g) : ℝ) ≤ C :=
    (hM ⟨g, hg, rfl⟩).trans (le_max_right 1 M)
  refine ⟨hgC, fun E ↦ ?_⟩
  rw [measure_image_conjAut hN_closed μ_N g E, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hgC) (μ_N E)

end ConjHaarModulus

/-! ### Part 2: Semidirect Metric Groups and Theorem `theoremAhlfors` -/

section SemidirectAhlfors

section SplittingTopology

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsTopologicalGroup G]
  {H₁ H₂ : Subgroup G}

omit [IsTopologicalGroup G] in
/-- If `splitProjRight hsplit` satisfies a global Lipschitz bound, it is continuous. -/
theorem continuous_splitProjRight_of_lipschitz (hsplit : IsGroupSplitting H₁ H₂)
    (hπ_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) :
    Continuous (splitProjRight hsplit) := by
  obtain ⟨C, hC, hlip⟩ := hπ_lip
  exact (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) fun g p ↦ by
    simpa [Real.coe_toNNReal C hC.le] using hlip g p).continuous

/-- If `splitProjRight hsplit` is Lipschitz, then `splitProjLeftSub hsplit : G → H₁` is
continuous. -/
theorem continuous_splitProjLeftSub_of_lipschitz (hsplit : IsGroupSplitting H₁ H₂)
    (hπ_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) :
    Continuous (splitProjLeftSub hsplit) := by
  have hcont_left : Continuous (splitProjLeft hsplit) := by
    have heq : splitProjLeft hsplit = fun g : G ↦ g * (splitProjRight hsplit g)⁻¹ := by
      funext g
      rw [eq_mul_inv_iff_mul_eq, splitProjLeft_mul_splitProjRight]
    rw [heq]
    exact continuous_id.mul (continuous_splitProjRight_of_lipschitz hsplit hπ_lip).inv
  exact (hcont_left.subtype_mk (splitProjLeft_mem hsplit)).congr fun g ↦
    Subtype.ext (coe_splitProjLeftSub hsplit g).symm

/-- Homeomorphism `(G ⧸ H₂) ≃ₜ H₁` induced by `splitQuotientEquiv hsplit` when `splitProjRight` is
Lipschitz. -/
noncomputable def splitQuotientHomeomorph (hsplit : IsGroupSplitting H₁ H₂)
    (hπ_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) :
    (G ⧸ H₂) ≃ₜ H₁ where
  toEquiv := splitQuotientEquiv hsplit
  continuous_toFun := by
    refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
    have heq : (splitQuotientEquiv hsplit).toFun ∘ QuotientGroup.mk = splitProjLeftSub hsplit := by
      funext g
      exact splitQuotientEquiv_mk hsplit g
    rw [heq]
    exact continuous_splitProjLeftSub_of_lipschitz hsplit hπ_lip
  continuous_invFun := by
    have heq : (splitQuotientEquiv hsplit).invFun =
        (QuotientGroup.mk : G → G ⧸ H₂) ∘ Subtype.val := by
      funext h₁
      exact splitQuotientEquiv_symm_apply hsplit h₁
    rw [heq]
    exact QuotientGroup.continuous_mk.comp continuous_subtype_val

@[simp]
theorem splitQuotientHomeomorph_mk (hsplit : IsGroupSplitting H₁ H₂)
    (hπ_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) (g : G) :
    splitQuotientHomeomorph hsplit hπ_lip (QuotientGroup.mk g) = splitProjLeftSub hsplit g := by
  rw [splitQuotientHomeomorph]
  exact splitQuotientEquiv_mk hsplit g

@[simp]
theorem splitQuotientHomeomorph_symm_apply (hsplit : IsGroupSplitting H₁ H₂)
    (hπ_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) (h₁ : H₁) :
    (splitQuotientHomeomorph hsplit hπ_lip).symm h₁ = QuotientGroup.mk (h₁ : G) := by
  rw [splitQuotientHomeomorph]
  exact splitQuotientEquiv_symm_apply hsplit h₁

/-- When `splitProjRight hsplit` is Lipschitz, `splitProjLeftSub hsplit : G → H₁` is an open
quotient map. -/
theorem isOpenQuotientMap_splitProjLeftSub (hsplit : IsGroupSplitting H₁ H₂)
    (hπ_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) :
    IsOpenQuotientMap (splitProjLeftSub hsplit) := by
  have heq : splitProjLeftSub hsplit =
      (splitQuotientHomeomorph hsplit hπ_lip) ∘ (QuotientGroup.mk : G → G ⧸ H₂) := by
    funext g
    exact (splitQuotientHomeomorph_mk hsplit hπ_lip g).symm
  rw [heq]
  exact (splitQuotientHomeomorph hsplit hπ_lip).isOpenQuotientMap.comp
    QuotientGroup.isOpenQuotientMap_mk

end SplittingTopology

section BallProjectionIdentity

variable {G : Type*} [Group G] [PseudoMetricSpace G] [IsTopologicalGroup G]

/-- Helper identity for projections of metric balls centered at `n * h`:
`π_N(B(n * h, r)) = L_n(C_h(π_N(B(1, r))))`. -/
theorem image_splitProjLeftSub_ball_mul_eq (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {N H : Subgroup G} [N.Normal] (hsplit : IsGroupSplitting N H) (n : N) {h : G}
    (hh : h ∈ H) (r : ℝ) :
    splitProjLeftSub hsplit '' Metric.ball ((n : G) * h) r =
      (n * ·) '' (conjAut N h '' (splitProjLeftSub hsplit '' Metric.ball (1 : G) r)) := by
  have hball : Metric.ball ((n : G) * h) r = (((n : G) * h) * ·) '' Metric.ball (1 : G) r := by
    ext z
    simp only [Metric.mem_ball, Set.mem_image]
    constructor
    · intro hz
      refine ⟨((n : G) * h)⁻¹ * z, ?_, mul_inv_cancel_left _ z⟩
      rw [dist_comm _ 1, ← dist_eq_one_inv_mul hd ((n : G) * h) z, dist_comm]
      exact hz
    · rintro ⟨w, hw, rfl⟩
      rw [← dist_mul_left_eq hd ((n : G) * h) w 1, mul_one] at hw
      exact hw
  have hproj : ∀ w : G,
      splitProjLeftSub hsplit (((n : G) * h) * w) =
        n * conjAut N h (splitProjLeftSub hsplit w) := fun w ↦ by
    apply Subtype.ext
    have hw : ((n : G) * h) * w =
        ((n : G) * h * splitProjLeft hsplit w) * splitProjRight hsplit w := by
      rw [mul_assoc ((n : G) * h), splitProjLeft_mul_splitProjRight]
    rw [coe_splitProjLeftSub, hw,
      splitProjLeft_mul_mem_right hsplit _ (splitProjRight_mem hsplit w),
      splitProjLeft_mul_normal hsplit n.2 hh (splitProjLeft_mem hsplit w)]
    rw [Subgroup.coe_mul, coe_conjAut_apply, coe_splitProjLeftSub]
  rw [hball, ← Set.image_comp, ← Set.image_comp, ← Set.image_comp]
  congr 1
  funext w
  exact hproj w

/-- Equation `(9.03)`: for `x, x' : G` in the same `H`-coset (`π_N x = π_N x'`), with
`n = splitProjLeftSub hsplit x`, `h = splitProjRight hsplit x`, and
`h' = splitProjRight hsplit x'`,
`π_N(B(x', r)) = L_n(C_{h' * h⁻¹}(L_{n⁻¹}(π_N(B(x, r)))))` for every `r : ℝ`. -/
theorem image_splitProjLeftSub_ball_eq (hd : IsLeftInvariantDist (dist : G → G → ℝ))
    {N H : Subgroup G} [N.Normal] (hsplit : IsGroupSplitting N H) {x x' : G}
    (hxx' : splitProjLeftSub hsplit x = splitProjLeftSub hsplit x') (r : ℝ) :
    let n : N := splitProjLeftSub hsplit x
    let h : G := splitProjRight hsplit x
    let h' : G := splitProjRight hsplit x'
    splitProjLeftSub hsplit '' Metric.ball x' r =
      (n * ·) '' (conjAut N (h' * h⁻¹) ''
        ((n⁻¹ * ·) '' (splitProjLeftSub hsplit '' Metric.ball x r))) := by
  intro n h h'
  have hx : x = (n : G) * h := by
    dsimp [n, h]
    rw [coe_splitProjLeftSub, splitProjLeft_mul_splitProjRight]
  have hx' : x' = (n : G) * h' := by
    have hn' : splitProjLeft hsplit x' = (n : G) := by
      dsimp [n]
      rw [hxx', coe_splitProjLeftSub]
    dsimp [h']
    rw [← hn', splitProjLeft_mul_splitProjRight]
  rw [hx, hx', image_splitProjLeftSub_ball_mul_eq hd hsplit n (splitProjRight_mem hsplit x') r,
    image_splitProjLeftSub_ball_mul_eq hd hsplit n (splitProjRight_mem hsplit x) r]
  congr 1
  rw [← Set.image_comp (n⁻¹ * ·) (n * ·),
    show (n⁻¹ * ·) ∘ (n * ·) = (id : N → N) from funext fun m ↦ inv_mul_cancel_left n m,
    Set.image_id, ← Set.image_comp (conjAut N (h' * h⁻¹)) (conjAut N h)]
  congr 1
  funext m
  dsimp only [h']
  rw [Function.comp_apply, ← ContinuousMulEquiv.trans_apply, ← conjAut_mul, inv_mul_cancel_right]

end BallProjectionIdentity

section SemidirectMeasureAndAhlfors

/-- Exact Haar scaling identity for projected balls on the same fiber: if `π_N x = π_N x'`, then
`μ_N (π_N '' ball x r) = mulEquivHaarChar (conjAut N (h * h'⁻¹)) • μ_N (π_N '' ball x' r)` for
all `r : ℝ`. -/
theorem measure_image_splitProjLeftSub_ball_eq {G : Type*} [Group G] [PseudoMetricSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {N H : Subgroup G} [N.Normal]
    (hN_closed : IsClosed (N : Set G)) (hsplit : IsGroupSplitting N H)
    [MeasurableSpace N] [BorelSpace N] (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular]
    {x x' : G} (hxx' : splitProjLeftSub hsplit x = splitProjLeftSub hsplit x') (r : ℝ) :
    let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
    μ_N (splitProjLeftSub hsplit '' Metric.ball x r) =
      MeasureTheory.mulEquivHaarChar
          (conjAut N (splitProjRight hsplit x * (splitProjRight hsplit x')⁻¹)) •
        μ_N (splitProjLeftSub hsplit '' Metric.ball x' r) := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  rw [image_splitProjLeftSub_ball_eq hd hsplit hxx'.symm r]
  set n : N := splitProjLeftSub hsplit x'
  rw [image_mul_left, measure_preimage_mul μ_N n⁻¹,
    measure_image_conjAut hN_closed μ_N _ _, image_mul_left, inv_inv, measure_preimage_mul μ_N n]

/-- Equation `(Ahlfors27ott.112finale)`: any regular left Haar measure `μ_N` on a closed normal
subgroup `N` of a locally compact semidirect metric group `G = N · H` satisfies
`HasFiberBallMeasureComparison (splitProjLeftSub hsplit) μ_N`. -/
theorem hasFiberBallMeasureComparison_splitProjLeftSub {G : Type*} [Group G]
    [PseudoMetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {N H : Subgroup G} [N.Normal]
    (hN_closed : IsClosed (N : Set G)) (hsplit : IsGroupSplitting N H)
    [MeasurableSpace N] [BorelSpace N] (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular] :
    HasFiberBallMeasureComparison (splitProjLeftSub hsplit) μ_N := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  rw [hasFiberBallMeasureComparison_iff]
  intro r₀ _ x x' hxx'
  let c : ℝ≥0 := MeasureTheory.mulEquivHaarChar
    (conjAut N (splitProjRight hsplit x * (splitProjRight hsplit x')⁻¹))
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (MeasureTheory.mulEquivHaarChar_pos _)
  refine ⟨(c : ℝ), hc_pos, fun r _ ↦ ?_⟩
  rw [measure_image_splitProjLeftSub_ball_eq hd hN_closed hsplit μ_N hxx' r,
    ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_coe_nnreal]

/-- Equivalence between `IsLocallyAhlforsRegularOn Q Set.univ μ_N` on a closed subgroup `N` and
`IsLocallyAhlforsRegularOn Q (N : Set G) (Measure.map Subtype.val μ_N)` in `G`. -/
theorem isLocallyAhlforsRegularOn_coe_iff {G : Type*} [Group G] [MetricSpace G]
    [MeasurableSpace G] [BorelSpace G] {N : Subgroup G} (hN_closed : IsClosed (N : Set G))
    (Q : ℝ) (μ_N : Measure N) :
    IsLocallyAhlforsRegularOn Q (Set.univ : Set N) μ_N ↔
      IsLocallyAhlforsRegularOn Q (N : Set G) (Measure.map (Subtype.val : N → G) μ_N) := by
  rw [isLocallyAhlforsRegularOn_iff, isLocallyAhlforsRegularOn_iff]
  have hmeas_ball : ∀ (x : G) (r : ℝ),
      (Measure.map (Subtype.val : N → G) μ_N) (Metric.ball x r ∩ (N : Set G)) =
        μ_N ((Subtype.val : N → G) ⁻¹' Metric.ball x r) := fun x r ↦ by
    have hm : MeasurableSet (Metric.ball x r ∩ (N : Set G)) :=
      Metric.isOpen_ball.measurableSet.inter hN_closed.measurableSet
    rw [Measure.map_apply measurable_subtype_coe hm]
    congr 1
    ext n
    simp
  have hpre : ∀ (n : N) (r : ℝ),
      (Subtype.val : N → G) ⁻¹' Metric.ball (n : G) r = Metric.ball n r := fun n r ↦ by
    ext m
    simp [Subtype.dist_eq]
  constructor
  · intro h x hx
    obtain ⟨r₀, hr₀, C, hC, hb⟩ := h ⟨x, hx⟩ trivial
    refine ⟨r₀, hr₀, C, hC, fun r hr ↦ ?_⟩
    rw [hmeas_ball x r, show x = ((⟨x, hx⟩ : N) : G) from rfl, hpre ⟨x, hx⟩ r]
    simpa only [Set.inter_univ] using hb r hr
  · intro h n _
    obtain ⟨r₀, hr₀, C, hC, hb⟩ := h (n : G) n.2
    refine ⟨r₀, hr₀, C, hC, fun r hr ↦ ?_⟩
    rw [Set.inter_univ, ← hpre n r, ← hmeas_ball (n : G) r]
    exact hb r hr

/-- Theorem `theoremAhlfors`: in a locally compact (in particular, boundedly compact / proper)
semidirect metric group `G = N · H` (`N` closed normal) with left-invariant distance, Lipschitz
projection `π_H`, and locally `Q`-Ahlfors regular normal factor `(N, μ_N)` (`0 < Q`), the graph
`Set.range φ` of every intrinsically `L`-Lipschitz section `φ : G ⧸ H → G` is locally `Q`-Ahlfors
regular with respect to `Measure.map φ μ_Q`, where
`μ_Q = Measure.map (splitQuotientHomeomorph hsplit hπ_H_lip).symm μ_N`. -/
theorem isLocallyAhlforsRegularOn_of_semidirect_lipschitz {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [ProperSpace G] [MeasurableSpace G] [BorelSpace G]
    (hd : IsLeftInvariantDist (dist : G → G → ℝ)) {N H : Subgroup G} [N.Normal]
    (hN_closed : IsClosed (N : Set G)) (hsplit : IsGroupSplitting N H)
    (hπ_H_lip : ∃ C > 0, ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p)
    (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular] {Q : ℝ} (hQ : 0 < Q)
    (hN_reg : IsLocallyAhlforsRegularOn Q (Set.univ : Set N) μ_N)
    {φ : G ⧸ H → G} {L : ℝ} (hφ : IsIntrinsicallyLipschitz (QuotientGroup.mk : G → G ⧸ H) φ L) :
    let μ_Q : Measure (G ⧸ H) :=
      Measure.map (splitQuotientHomeomorph hsplit hπ_H_lip).symm μ_N
    IsLocallyAhlforsRegularOn Q (Set.range φ) (Measure.map φ μ_Q) := by
  intro μ_Q
  let e : (G ⧸ H) ≃ₜ N := splitQuotientHomeomorph hsplit hπ_H_lip
  have hπ_open : IsOpenQuotientMap (splitProjLeftSub hsplit) :=
    isOpenQuotientMap_splitProjLeftSub hsplit hπ_H_lip
  have hcomp : HasFiberBallMeasureComparison (splitProjLeftSub hsplit) μ_N :=
    hasFiberBallMeasureComparison_splitProjLeftSub hd hN_closed hsplit μ_N
  obtain ⟨C₃, _, hC₃_lip⟩ := ((semidirect_lipschitzAtOne_tfae hd hsplit).out 1 3).mp hπ_H_lip
  let K : ℝ := max 1 C₃
  have hK_ge : 1 ≤ K := le_max_left 1 C₃
  have hK_lip1 : IsLipschitzAtOne (splitProjLeft hsplit) K :=
    isLipschitzAtOne_iff.mpr fun g ↦
      (isLipschitzAtOne_iff.mp hC₃_lip g).trans
        (mul_le_mul_of_nonneg_right (le_max_right 1 C₃) dist_nonneg)
  have hval_ilip : IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) (Subtype.val : N → G) K :=
    ((splitProjLeft_isLipschitzAtOne_tfae hd hsplit hK_ge).out 2 1).mp hK_lip1
  have hrange_val : Set.range (Subtype.val : N → G) = (N : Set G) := Subtype.range_coe
  have hval_reg : IsLocallyAhlforsRegularOn Q (Set.range (Subtype.val : N → G))
      (Measure.map (Subtype.val : N → G) μ_N) := by
    rw [hrange_val]
    exact (isLocallyAhlforsRegularOn_coe_iff hN_closed Q μ_N).mp hN_reg
  let φ_N : N → G := φ ∘ e.symm
  have hφ_N_ilip : IsIntrinsicallyLipschitz (splitProjLeftSub hsplit) φ_N L := by
    refine isIntrinsicallyLipschitz_iff.mpr ⟨fun n ↦ ?_, hφ.one_le, fun n₁ n₂ ↦ ?_⟩
    · dsimp [φ_N]
      rw [show e.symm n = QuotientGroup.mk (n : G) from
        splitQuotientHomeomorph_symm_apply hsplit hπ_H_lip n]
      have hmk := hφ.leftInverse (QuotientGroup.mk (n : G))
      have heq := congrArg e hmk
      rw [show e = splitQuotientHomeomorph hsplit hπ_H_lip from rfl,
        splitQuotientHomeomorph_mk, splitQuotientHomeomorph_mk] at heq
      exact heq.trans
        (Subtype.ext (by rw [coe_splitProjLeftSub, splitProjLeft_of_mem_left hsplit n.2]))
    · have hpre_eq : (splitProjLeftSub hsplit) ⁻¹' {n₂} =
          (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {e.symm n₂} := by
        rw [preimage_splitProjLeftSub_singleton, splitQuotientHomeomorph_symm_apply,
          preimage_quotientGroup_mk_singleton]
      rw [hpre_eq]
      exact hφ.dist_le_mul_infDist (e.symm n₁) (e.symm n₂)
  have hreg_φ_N : IsLocallyAhlforsRegularOn Q (Set.range φ_N) (Measure.map φ_N μ_N) :=
    isLocallyAhlforsRegularOn_of_isIntrinsicallyLipschitz hπ_open hcomp hQ hval_ilip hval_reg
      hφ_N_ilip
  have hrange_eq : Set.range φ_N = Set.range φ := e.symm.surjective.range_comp φ
  have hφ_meas : Measurable φ := by
    have hcont : Continuous φ := hφ.continuous QuotientGroup.isOpenQuotientMap_mk
    rw [QuotientGroup.measurable_from_quotient]
    exact (hcont.comp QuotientGroup.continuous_mk).measurable
  have he_symm_eq :
      (e.symm : N → G ⧸ H) = (QuotientGroup.mk : G → G ⧸ H) ∘ Subtype.val := by
    funext n
    exact splitQuotientHomeomorph_symm_apply hsplit hπ_H_lip n
  have he_symm_meas : Measurable e.symm := by
    rw [he_symm_eq]
    exact QuotientGroup.measurable_coe.comp measurable_subtype_coe
  have hmap_eq : Measure.map φ μ_Q = Measure.map φ_N μ_N :=
    Measure.map_map hφ_meas he_symm_meas
  rwa [← hrange_eq, hmap_eq]

end SemidirectMeasureAndAhlfors

end SemidirectAhlfors

/-! ### Part 3: Homogeneous Subgroups of Carnot Groups, `ideaCarnot.(i)`, and Ahlfors Regularity -/

section CarnotHomogeneous

/-- A subgroup `S : Subgroup G` of a `HomogeneousGroup G` is *homogeneous* if it is invariant
under positive group dilations `HomogeneousGroup.dilation r` (`0 < r`). -/
def IsHomogeneousSubgroup {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (S : Subgroup G) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 < r → ∀ x ∈ S, HomogeneousGroup.dilation r x ∈ S

/-- Definitional unfolding of `IsHomogeneousSubgroup`. -/
theorem isHomogeneousSubgroup_def {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    (S : Subgroup G) :
    IsHomogeneousSubgroup S = (∀ ⦃r : ℝ⦄, 0 < r → ∀ x ∈ S, HomogeneousGroup.dilation r x ∈ S) := by
  rw [IsHomogeneousSubgroup]

/-- Logical characterization of `IsHomogeneousSubgroup`. -/
@[simp, grind =]
theorem isHomogeneousSubgroup_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G]
    {S : Subgroup G} :
    IsHomogeneousSubgroup S ↔ ∀ ⦃r : ℝ⦄, 0 < r → ∀ x ∈ S, HomogeneousGroup.dilation r x ∈ S :=
  Iff.rfl

/-- Positive dilation `δ_r` restricted to a homogeneous subgroup `S : Subgroup G` as a topological
group automorphism `S ≃ₜ* S`. -/
noncomputable def dilationAut {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (S : Subgroup G)
    (hS : IsHomogeneousSubgroup S) {r : ℝ} (hr : 0 < r) : S ≃ₜ* S where
  toFun x := ⟨HomogeneousGroup.dilation r (x : G), hS hr (x : G) x.2⟩
  invFun x := ⟨HomogeneousGroup.dilation r⁻¹ (x : G), hS (inv_pos.mpr hr) (x : G) x.2⟩
  left_inv x := Subtype.ext (HomogeneousGroup.dilation_inv_dilation hr (x : G))
  right_inv x := Subtype.ext (HomogeneousGroup.dilation_dilation_inv hr (x : G))
  map_mul' x y := Subtype.ext (HomogeneousGroup.dilation_mul hr (x : G) (y : G))
  continuous_toFun :=
    ((HomogeneousGroup.continuous_dilation r).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((HomogeneousGroup.continuous_dilation r⁻¹).comp continuous_subtype_val).subtype_mk _

@[simp, grind =]
theorem coe_dilationAut_apply {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (S : Subgroup G)
    (hS : IsHomogeneousSubgroup S) {r : ℝ} (hr : 0 < r) (x : S) :
    (dilationAut S hS hr x : G) = HomogeneousGroup.dilation r (x : G) := by
  rw [dilationAut]
  rfl

@[simp]
theorem dilationAut_one {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (S : Subgroup G)
    (hS : IsHomogeneousSubgroup S) :
    dilationAut S hS one_pos = ContinuousMulEquiv.refl S := by
  ext x
  simp

theorem dilationAut_mul {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] (S : Subgroup G)
    (hS : IsHomogeneousSubgroup S) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    dilationAut S hS (mul_pos hr₁ hr₂) =
      (dilationAut S hS hr₂).trans (dilationAut S hS hr₁) := by
  ext x
  simp [HomogeneousGroup.dilation_dilation hr₁ hr₂]

/-- In a splitting `G = H₁ · H₂` into homogeneous subgroups, `splitProjLeft` commutes with positive
dilations. -/
theorem splitProjLeft_dilation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] {H₁ H₂ : Subgroup G}
    (hH₁ : IsHomogeneousSubgroup H₁) (hH₂ : IsHomogeneousSubgroup H₂)
    (hsplit : IsGroupSplitting H₁ H₂) {r : ℝ} (hr : 0 < r) (g : G) :
    splitProjLeft hsplit (HomogeneousGroup.dilation r g) =
      HomogeneousGroup.dilation r (splitProjLeft hsplit g) := by
  have hfac : HomogeneousGroup.dilation r g =
      HomogeneousGroup.dilation r (splitProjLeft hsplit g) *
        HomogeneousGroup.dilation r (splitProjRight hsplit g) := by
    rw [← HomogeneousGroup.dilation_mul hr, splitProjLeft_mul_splitProjRight]
  exact (splitProj_unique hsplit (hH₁ hr _ (splitProjLeft_mem hsplit g))
    (hH₂ hr _ (splitProjRight_mem hsplit g)) hfac).1

/-- In a splitting `G = H₁ · H₂` into homogeneous subgroups, `splitProjRight` commutes with
positive dilations. -/
theorem splitProjRight_dilation {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] {H₁ H₂ : Subgroup G}
    (hH₁ : IsHomogeneousSubgroup H₁) (hH₂ : IsHomogeneousSubgroup H₂)
    (hsplit : IsGroupSplitting H₁ H₂) {r : ℝ} (hr : 0 < r) (g : G) :
    splitProjRight hsplit (HomogeneousGroup.dilation r g) =
      HomogeneousGroup.dilation r (splitProjRight hsplit g) := by
  have hfac : HomogeneousGroup.dilation r g =
      HomogeneousGroup.dilation r (splitProjLeft hsplit g) *
        HomogeneousGroup.dilation r (splitProjRight hsplit g) := by
    rw [← HomogeneousGroup.dilation_mul hr, splitProjLeft_mul_splitProjRight]
  exact (splitProj_unique hsplit (hH₁ hr _ (splitProjLeft_mem hsplit g))
    (hH₂ hr _ (splitProjRight_mem hsplit g)) hfac).2

/-- In a Carnot group `G` splitting into closed homogeneous subgroups `N · H`, `splitProjRight` is
uniformly bounded on the unit sphere `Metric.sphere (1 : G) 1`. -/
theorem exists_bound_splitProjRight_on_sphere {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {N H : Subgroup G} (hN_closed : IsClosed (N : Set G)) (hH_closed : IsClosed (H : Set G))
    (hN_hom : IsHomogeneousSubgroup N) (hH_hom : IsHomogeneousSubgroup H)
    (hsplit : IsGroupSplitting N H) :
    ∃ C > (0 : ℝ), ∀ g : G, dist (1 : G) g = 1 → dist (1 : G) (splitProjRight hsplit g) ≤ C := by
  by_contra! h_unbdd
  have hseq : ∀ k : ℕ, ∃ g : G, dist (1 : G) g = 1 ∧
      (k + 1 : ℝ) < dist (1 : G) (splitProjRight hsplit g) := fun k ↦ by
    obtain ⟨g, hg1, hgk⟩ := h_unbdd (k + 1 : ℝ) (by positivity)
    exact ⟨g, hg1, hgk⟩
  choose g hg_sphere hg_gt using hseq
  let r : ℕ → ℝ := fun k ↦ dist (1 : G) (splitProjRight hsplit (g k))
  have hr_pos : ∀ k : ℕ, 0 < r k := fun k ↦ by linarith [hg_gt k]
  have hr_inv_pos : ∀ k : ℕ, 0 < (r k)⁻¹ := fun k ↦ inv_pos.mpr (hr_pos k)
  let hSeq : ℕ → G := fun k ↦ HomogeneousGroup.dilation (r k)⁻¹ (splitProjRight hsplit (g k))
  let S : Set G := Metric.sphere (1 : G) 1 ∩ (H : Set G)
  have hS_comp : IsCompact S := (isCompact_sphere (1 : G) 1).inter_right hH_closed
  have hhSeq_mem : ∀ k : ℕ, hSeq k ∈ S := fun k ↦ by
    refine ⟨?_, hH_hom (hr_inv_pos k) _ (splitProjRight_mem hsplit (g k))⟩
    rw [Metric.mem_sphere, dist_comm, ← HomogeneousGroup.dilation_apply_one (G := G) (r k)⁻¹,
      CarnotGroup.dist_dilation (hr_inv_pos k).le, inv_mul_cancel₀ (hr_pos k).ne']
  obtain ⟨h_star, ⟨hh_sphere, hh_H⟩, φ, hφ_mono, hh_tendsto⟩ :=
    hS_comp.tendsto_subseq hhSeq_mem
  have hr_tendsto_zero : Tendsto (fun k : ℕ ↦ (r (φ k))⁻¹) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ (hr_inv_pos (φ k)).le)
      (fun k ↦ inv_anti₀ (by positivity) (le_of_lt (hg_gt (φ k)))) ?_
    have hnat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    exact hnat.comp hφ_mono.tendsto_atTop
  let gSeq : ℕ → G := fun k ↦ HomogeneousGroup.dilation (r (φ k))⁻¹ (g (φ k))
  have hgSeq_tendsto : Tendsto gSeq atTop (𝓝 (1 : G)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hr_tendsto_zero.eventually (gt_mem_nhds hε)] with k hk
    rw [dist_comm, ← HomogeneousGroup.dilation_apply_one (G := G) (r (φ k))⁻¹,
      CarnotGroup.dist_dilation (hr_inv_pos (φ k)).le, hg_sphere (φ k), mul_one]
    exact hk
  let nSeq : ℕ → G := fun k ↦
    HomogeneousGroup.dilation (r (φ k))⁻¹ (splitProjLeft hsplit (g (φ k)))
  have hnSeq_eq : ∀ k : ℕ, nSeq k = gSeq k * (hSeq (φ k))⁻¹ := fun k ↦ by
    have hfac : gSeq k = nSeq k * hSeq (φ k) := by
      dsimp [gSeq, nSeq, hSeq]
      rw [← HomogeneousGroup.dilation_mul (hr_inv_pos (φ k)), splitProjLeft_mul_splitProjRight]
    rw [hfac, mul_inv_cancel_right]
  have hnSeq_tendsto : Tendsto nSeq atTop (𝓝 h_star⁻¹) := by
    have := hgSeq_tendsto.mul hh_tendsto.inv
    rw [one_mul] at this
    exact this.congr fun k ↦ (hnSeq_eq k).symm
  have hnSeq_mem : ∀ k : ℕ, nSeq k ∈ (N : Set G) := fun k ↦
    hN_hom (hr_inv_pos (φ k)) _ (splitProjLeft_mem hsplit (g (φ k)))
  have hh_inv_N : h_star⁻¹ ∈ N :=
    hN_closed.mem_of_tendsto hnSeq_tendsto (Filter.Eventually.of_forall hnSeq_mem)
  have hh_N : h_star ∈ N := by simpa only [inv_inv] using N.inv_mem hh_inv_N
  have hh_bot : h_star ∈ N ⊓ H := ⟨hh_N, hh_H⟩
  rw [(isGroupSplitting_iff.mp hsplit).2, Subgroup.mem_bot] at hh_bot
  rw [hh_bot, Metric.mem_sphere, dist_self] at hh_sphere
  exact zero_ne_one hh_sphere

/-- Proposition `ideaCarnot` part `(i)`: in a Carnot group `G = N · H` splitting as the semidirect
product of two closed homogeneous subgroups (`N` normal), `(i.a)` `splitProjRight hsplit` is a
Lipschitz homomorphism and `(i.b)` `splitProjLeft hsplit` is Lipschitz at `1`. -/
theorem ideaCarnot_i {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CarnotGroup G] {N H : Subgroup G} [N.Normal]
    (hN_closed : IsClosed (N : Set G)) (hH_closed : IsClosed (H : Set G))
    (hN_hom : IsHomogeneousSubgroup N) (hH_hom : IsHomogeneousSubgroup H)
    (hsplit : IsGroupSplitting N H) :
    (∃ C > (0 : ℝ), ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C * dist g p) ∧
      (∃ K ≥ (1 : ℝ), IsLipschitzAtOne (splitProjLeft hsplit) K) := by
  have hd : IsLeftInvariantDist (dist : G → G → ℝ) :=
    isLeftInvariantDist_iff.mpr fun x y g ↦ CarnotGroup.dist_mul_left g x y
  obtain ⟨C, hC_pos, hC_sphere⟩ :=
    exists_bound_splitProjRight_on_sphere hN_closed hH_closed hN_hom hH_hom hsplit
  have hπ_H_lip1 : IsLipschitzAtOne (splitProjRight hsplit) C :=
    isLipschitzAtOne_iff.mpr fun g ↦ by
      by_cases hg : g = 1
      · subst hg
        rw [splitProjRight_one, dist_self, mul_zero]
      · have hr_pos : 0 < dist (1 : G) g := dist_pos.mpr (Ne.symm hg)
        let u : G := HomogeneousGroup.dilation (dist (1 : G) g)⁻¹ g
        have hu_sphere : dist (1 : G) u = 1 := by
          dsimp only [u]
          nth_rw 1 [← HomogeneousGroup.dilation_apply_one (G := G) (dist (1 : G) g)⁻¹]
          rw [CarnotGroup.dist_dilation (inv_pos.mpr hr_pos).le, inv_mul_cancel₀ hr_pos.ne']
        have hbound := hC_sphere u hu_sphere
        dsimp only [u] at hbound
        rw [splitProjRight_dilation hN_hom hH_hom hsplit (inv_pos.mpr hr_pos) g] at hbound
        nth_rw 1 [← HomogeneousGroup.dilation_apply_one (G := G) (dist (1 : G) g)⁻¹] at hbound
        rw [CarnotGroup.dist_dilation (inv_pos.mpr hr_pos).le, inv_mul_le_iff₀ hr_pos,
          mul_comm] at hbound
        exact hbound
  have h4 : ∃ C₄ > (0 : ℝ), IsLipschitzAtOne (splitProjRight hsplit) C₄ := ⟨C, hC_pos, hπ_H_lip1⟩
  have hia : ∃ C₁ > (0 : ℝ), ∀ g p : G,
      dist (splitProjRight hsplit g) (splitProjRight hsplit p) ≤ C₁ * dist g p :=
    ((semidirect_lipschitzAtOne_tfae hd hsplit).out 4 1).mp h4
  obtain ⟨C₃, _, hC₃⟩ := ((semidirect_lipschitzAtOne_tfae hd hsplit).out 1 3).mp hia
  refine ⟨hia, max 1 C₃, le_max_left 1 C₃, isLipschitzAtOne_iff.mpr fun g ↦ ?_⟩
  exact (isLipschitzAtOne_iff.mp hC₃ g).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 C₃) dist_nonneg)

private lemma rpow_of_mul_and_mono {χ : {r : ℝ // 0 < r} → ℝ}
    (hpos : ∀ r, 0 < χ r)
    (hmul : ∀ r₁ r₂ : {r : ℝ // 0 < r}, χ ⟨r₁.1 * r₂.1, mul_pos r₁.2 r₂.2⟩ = χ r₁ * χ r₂)
    (hmono : Monotone χ) :
    let Q : ℝ := Real.log (χ ⟨Real.exp 1, Real.exp_pos 1⟩)
    0 ≤ Q ∧ ∀ r : {r : ℝ // 0 < r}, χ r = r.1 ^ Q := by
  let a : ℝ → ℝ := fun t ↦ Real.log (χ ⟨Real.exp t, Real.exp_pos t⟩)
  have ha_add : ∀ t₁ t₂ : ℝ, a (t₁ + t₂) = a t₁ + a t₂ := fun t₁ t₂ ↦ by
    dsimp [a]
    have hexp : (⟨Real.exp (t₁ + t₂), Real.exp_pos (t₁ + t₂)⟩ : {r : ℝ // 0 < r}) =
        ⟨Real.exp t₁ * Real.exp t₂, mul_pos (Real.exp_pos t₁) (Real.exp_pos t₂)⟩ :=
      Subtype.ext (Real.exp_add t₁ t₂)
    rw [hexp, hmul ⟨Real.exp t₁, Real.exp_pos t₁⟩ ⟨Real.exp t₂, Real.exp_pos t₂⟩,
      Real.log_mul (hpos _).ne' (hpos _).ne']
  let A : ℝ →+ ℝ :=
    { toFun := a
      map_zero' := by
        have h0 := ha_add 0 0
        rw [zero_add] at h0
        linarith
      map_add' := ha_add }
  have ha_mono : Monotone a := fun t₁ t₂ ht ↦
    Real.log_le_log (hpos _) (hmono (Subtype.mk_le_mk.mpr (Real.exp_le_exp.mpr ht)))
  have ha_rat : ∀ q : ℚ, a q = (q : ℝ) * a 1 := fun q ↦ by
    have hd : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hmul_q : q.den • (q : ℝ) = q.num • (1 : ℝ) := by
      rw [nsmul_eq_mul, zsmul_eq_mul, mul_one, Rat.cast_def, mul_div_cancel₀ _ hd]
    have hA := congrArg A hmul_q
    rw [A.map_nsmul, A.map_zsmul, nsmul_eq_mul, zsmul_eq_mul] at hA
    have hmul_rhs : (q.den : ℝ) * ((q : ℝ) * a 1) = (q.num : ℝ) * a 1 := by
      rw [← mul_assoc, Rat.cast_def, mul_div_cancel₀ _ hd]
    exact mul_left_cancel₀ hd (hA.trans hmul_rhs.symm)
  have ha_nonneg : 0 ≤ a 1 := by
    have h01 := ha_mono zero_le_one
    have ha0 : a 0 = 0 := A.map_zero
    linarith
  have ha_eq : ∀ t : ℝ, a t = t * a 1 := fun t ↦ by
    apply le_antisymm
    · by_contra! hlt
      by_cases ha1 : a 1 = 0
      · rw [ha1, mul_zero] at hlt
        obtain ⟨q, hqt, _⟩ := exists_rat_btwn (lt_add_one t)
        have hle := ha_mono hqt.le
        rw [ha_rat q, ha1, mul_zero] at hle
        linarith
      · have ha1_pos : 0 < a 1 := lt_of_le_of_ne ha_nonneg (Ne.symm ha1)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((lt_div_iff₀ ha1_pos).mpr hlt)
        have htq : t < (q : ℝ) := hq1
        have hle := ha_mono htq.le
        rw [ha_rat q] at hle
        have hqa1 : (q : ℝ) * a 1 < a t := (lt_div_iff₀ ha1_pos).mp hq2
        linarith
    · by_contra! hlt
      by_cases ha1 : a 1 = 0
      · rw [ha1, mul_zero] at hlt
        obtain ⟨q, _, hqt⟩ := exists_rat_btwn (sub_one_lt t)
        have hle := ha_mono hqt.le
        rw [ha_rat q, ha1, mul_zero] at hle
        linarith
      · have ha1_pos : 0 < a 1 := lt_of_le_of_ne ha_nonneg (Ne.symm ha1)
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ((div_lt_iff₀ ha1_pos).mpr hlt)
        have hqt : (q : ℝ) < t := hq2
        have hle := ha_mono hqt.le
        rw [ha_rat q] at hle
        have hqa1 : a t < (q : ℝ) * a 1 := (div_lt_iff₀ ha1_pos).mp hq1
        linarith
  refine ⟨ha_nonneg, fun r ↦ ?_⟩
  have hr_exp : r = ⟨Real.exp (Real.log r.1), Real.exp_pos (Real.log r.1)⟩ :=
    Subtype.ext (Real.exp_log r.2).symm
  have hlog := ha_eq (Real.log r.1)
  dsimp [a] at hlog
  rw [← hr_exp] at hlog
  have hexp := congrArg Real.exp hlog
  rw [Real.exp_log (hpos r), ← Real.rpow_def_of_pos r.2] at hexp
  exact hexp

/-- Every nontrivial closed homogeneous subgroup `N` of a Carnot group `G`, equipped with any
regular left Haar measure `μ_N`, admits a positive homogeneous dimension `Q > 0` such that
`μ_N (Metric.ball p r) = μ_N (Metric.ball 1 1) * ENNReal.ofReal (r ^ Q)` for all `p : N` and
`r > 0`, and hence is globally and locally `Q`-Ahlfors regular. -/
theorem exists_homDim_isAhlforsRegular_homogeneousSubgroup {G : Type*} [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CarnotGroup G]
    {N : Subgroup G} [Nontrivial N] (hN_closed : IsClosed (N : Set G))
    (hN_hom : IsHomogeneousSubgroup N) (μ_N : Measure N) [μ_N.IsHaarMeasure] [μ_N.Regular] :
    ∃ Q > (0 : ℝ),
      (∀ (p : N) {r : ℝ}, 0 < r →
        μ_N (Metric.ball p r) = μ_N (Metric.ball (1 : N) 1) * ENNReal.ofReal (r ^ Q)) ∧
      MeasureTheory.IsAhlforsRegular Q μ_N ∧
      IsLocallyAhlforsRegularOn Q (Set.univ : Set N) μ_N := by
  let _ : LocallyCompactSpace N := hN_closed.locallyCompactSpace
  let χ : {r : ℝ // 0 < r} → ℝ :=
    fun r ↦ (MeasureTheory.mulEquivHaarChar (dilationAut N hN_hom r.2) : ℝ)
  have hball_img : ∀ {r : ℝ} (hr : 0 < r),
      dilationAut N hN_hom hr '' Metric.ball (1 : N) 1 = Metric.ball (1 : N) r := fun {r} hr ↦ by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, Subtype.dist_eq, Subgroup.coe_one]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [coe_dilationAut_apply, ← HomogeneousGroup.dilation_apply_one (G := G) r,
        CarnotGroup.dist_dilation hr.le, mul_lt_iff_lt_one_right hr]
      exact hx
    · intro hy
      refine ⟨(dilationAut N hN_hom hr).symm y, ?_, (dilationAut N hN_hom hr).apply_symm_apply y⟩
      change dist ((dilationAut N hN_hom (inv_pos.mpr hr) y : N) : G) 1 < 1
      rw [coe_dilationAut_apply, ← HomogeneousGroup.dilation_apply_one (G := G) r⁻¹,
        CarnotGroup.dist_dilation (inv_pos.mpr hr).le]
      exact (inv_mul_lt_iff₀ hr).mpr (by simpa using hy)
  have hu_pos : 0 < μ_N (Metric.ball (1 : N) 1) :=
    Metric.isOpen_ball.measure_pos μ_N ⟨1, Metric.mem_ball_self one_pos⟩
  have hu_lt_top : μ_N (Metric.ball (1 : N) 1) < ⊤ := by
    have hK_G : IsCompact (Metric.closedBall (1 : G) 1) := isCompact_closedBall (1 : G) 1
    have hK_N : IsCompact ((Subtype.val : N → G) ⁻¹' Metric.closedBall (1 : G) 1) :=
      hN_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK_G
    have hsub : Metric.ball (1 : N) 1 ⊆ (Subtype.val : N → G) ⁻¹' Metric.closedBall (1 : G) 1 :=
      fun x hx ↦ Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le
    exact (measure_mono hsub).trans_lt hK_N.measure_lt_top
  have hball_scale : ∀ (p : N) {r : ℝ} (hr : 0 < r),
      μ_N (Metric.ball p r) =
        ENNReal.ofReal (χ ⟨r, hr⟩) * μ_N (Metric.ball (1 : N) 1) := fun p {r} hr ↦ by
    have hp_ball : Metric.ball p r = (p * ·) '' Metric.ball (1 : N) r := by
      ext y
      simp only [Metric.mem_ball, Set.mem_image, Subtype.dist_eq, Subgroup.coe_one]
      constructor
      · intro hy
        refine ⟨p⁻¹ * y, ?_, mul_inv_cancel_left p y⟩
        rw [Subgroup.coe_mul, Subgroup.coe_inv,
          ← CarnotGroup.dist_mul_left (p : G) _ 1, mul_inv_cancel_left, mul_one]
        exact hy
      · rintro ⟨z, hz, rfl⟩
        simpa only [Subgroup.coe_mul, ← CarnotGroup.dist_mul_left (p : G) (z : G) 1,
          mul_one] using hz
    rw [hp_ball, image_mul_left, measure_preimage_mul μ_N p⁻¹, ← hball_img hr,
      MeasureTheory.measure_image_mulEquiv μ_N (dilationAut N hN_hom hr),
      ENNReal.smul_def, smul_eq_mul, ENNReal.ofReal_coe_nnreal]
  have hχ_pos : ∀ r : {r : ℝ // 0 < r}, 0 < χ r := fun r ↦
    NNReal.coe_pos.mpr (MeasureTheory.mulEquivHaarChar_pos _)
  have hχ_mul : ∀ r₁ r₂ : {r : ℝ // 0 < r},
      χ ⟨r₁.1 * r₂.1, mul_pos r₁.2 r₂.2⟩ = χ r₁ * χ r₂ := fun r₁ r₂ ↦ by
    dsimp [χ]
    rw [dilationAut_mul N hN_hom r₁.2 r₂.2, MeasureTheory.mulEquivHaarChar_trans,
      NNReal.coe_mul, mul_comm]
  have hχ_mono : Monotone χ := fun r₁ r₂ hr ↦ by
    have hsub : Metric.ball (1 : N) r₁.1 ⊆ Metric.ball (1 : N) r₂.1 := Metric.ball_subset_ball hr
    have hm := measure_mono (μ := μ_N) hsub
    rw [hball_scale 1 r₁.2, hball_scale 1 r₂.2, mul_comm _ (μ_N _), mul_comm _ (μ_N _),
      ENNReal.mul_le_mul_iff_right hu_pos.ne' hu_lt_top.ne] at hm
    exact (ENNReal.ofReal_le_ofReal_iff (hχ_pos r₂).le).mp hm
  let Q : ℝ := Real.log (χ ⟨Real.exp 1, Real.exp_pos 1⟩)
  obtain ⟨hQ_nonneg, hχ_eq⟩ := rpow_of_mul_and_mono hχ_pos hχ_mul hχ_mono
  have hball_Q : ∀ (p : N) {r : ℝ} (hr : 0 < r),
      μ_N (Metric.ball p r) = μ_N (Metric.ball (1 : N) 1) * ENNReal.ofReal (r ^ Q) :=
    fun p {r} hr ↦ by rw [hball_scale p hr, hχ_eq ⟨r, hr⟩, mul_comm]
  obtain ⟨x₁, hx₁_ne⟩ := exists_ne (1 : N)
  have hx₁_coe_ne : (x₁ : G) ≠ 1 := fun h ↦ hx₁_ne (Subtype.ext h)
  have hx₁_dist_pos : 0 < dist (1 : G) (x₁ : G) := dist_pos.mpr hx₁_coe_ne.symm
  let x₀ : N := dilationAut N hN_hom (inv_pos.mpr hx₁_dist_pos) x₁
  have hx₀_dist : dist (1 : N) x₀ = 1 := by
    rw [Subtype.dist_eq, Subgroup.coe_one, coe_dilationAut_apply]
    nth_rw 1 [← HomogeneousGroup.dilation_apply_one (G := G) (dist (1 : G) (x₁ : G))⁻¹]
    rw [CarnotGroup.dist_dilation (inv_pos.mpr hx₁_dist_pos).le, inv_mul_cancel₀ hx₁_dist_pos.ne']
  have hQ_pos : 0 < Q := by
    by_contra! hQ_le
    have hQ_zero : Q = 0 := le_antisymm hQ_le hQ_nonneg
    have hdisj : Disjoint (Metric.ball (1 : N) (1 / 3)) (Metric.ball x₀ (1 / 3)) := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rw [Metric.mem_ball] at hz1 hz2
      have htri := dist_triangle (1 : N) z x₀
      rw [dist_comm z 1] at hz1
      linarith [hx₀_dist]
    have hsub : Metric.ball (1 : N) (1 / 3) ∪ Metric.ball x₀ (1 / 3) ⊆ Metric.ball (1 : N) 2 := by
      rintro z (hz | hz)
      · exact Metric.ball_subset_ball (by norm_num) hz
      · rw [Metric.mem_ball] at hz ⊢
        have htri := dist_triangle z x₀ 1
        rw [dist_comm 1 x₀] at hx₀_dist
        linarith
    have hmeas_union :
        μ_N (Metric.ball (1 : N) (1 / 3)) + μ_N (Metric.ball x₀ (1 / 3)) ≤
          μ_N (Metric.ball (1 : N) 2) := by
      rw [← measure_union hdisj Metric.isOpen_ball.measurableSet]
      exact measure_mono hsub
    rw [hball_Q 1 (by norm_num : (0 : ℝ) < 1 / 3), hball_Q x₀ (by norm_num : (0 : ℝ) < 1 / 3),
      hball_Q 1 two_pos, hQ_zero, Real.rpow_zero, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one] at hmeas_union
    have htwo : 2 * μ_N (Metric.ball (1 : N) 1) ≤ 1 * μ_N (Metric.ball (1 : N) 1) := by
      simpa [two_mul] using hmeas_union
    rw [ENNReal.mul_le_mul_iff_left hu_pos.ne' hu_lt_top.ne] at htwo
    norm_num at htwo
  let c₀ : ℝ≥0 := (μ_N (Metric.ball (1 : N) 1)).toNNReal
  have hc₀_pos : 0 < c₀ := ENNReal.toNNReal_pos hu_pos.ne' hu_lt_top.ne
  have hc₀_coe : (c₀ : ℝ≥0∞) = μ_N (Metric.ball (1 : N) 1) :=
    ENNReal.coe_toNNReal hu_lt_top.ne
  have hlow : MeasureTheory.IsLowerAhlforsRegularWith Q c₀ μ_N := by
    rw [MeasureTheory.isLowerAhlforsRegularWith_iff]
    refine ⟨hc₀_pos, fun p {r} hr _ ↦ ?_⟩
    calc
      (c₀ : ℝ≥0∞) * ENNReal.ofReal r ^ Q
        = μ_N (Metric.ball (1 : N) 1) * ENNReal.ofReal (r ^ Q) := by
          rw [hc₀_coe, ENNReal.ofReal_rpow_of_pos hr]
      _ = μ_N (Metric.ball p r) := (hball_Q p hr).symm
      _ ≤ μ_N (Metric.closedBall p r) := measure_mono Metric.ball_subset_closedBall
  have h2Q_pos : 0 < (2 : ℝ≥0) ^ Q := NNReal.rpow_pos two_pos
  have hupp : MeasureTheory.IsUpperAhlforsRegularWith Q (c₀ * (2 : ℝ≥0) ^ Q) μ_N := by
    rw [MeasureTheory.isUpperAhlforsRegularWith_iff]
    refine ⟨mul_pos hc₀_pos h2Q_pos, fun p {r} hr ↦ ?_⟩
    have hsub : Metric.closedBall p r ⊆ Metric.ball p (2 * r) := fun y hy ↦
      (Metric.mem_closedBall.mp hy).trans_lt (by linarith)
    calc
      μ_N (Metric.closedBall p r) ≤ μ_N (Metric.ball p (2 * r)) := measure_mono hsub
      _ = μ_N (Metric.ball (1 : N) 1) * ENNReal.ofReal ((2 * r) ^ Q) :=
          hball_Q p (mul_pos two_pos hr)
      _ = ((c₀ * (2 : ℝ≥0) ^ Q : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal r ^ Q := by
          rw [Real.mul_rpow zero_le_two hr.le, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_pos hr, ← hc₀_coe, ENNReal.coe_mul, mul_assoc]
          congr 2
          have h2Q_eq : (2 : ℝ) ^ Q = (((2 : ℝ≥0) ^ Q : ℝ≥0) : ℝ) := by
            rw [NNReal.coe_rpow]
            norm_num
          rw [h2Q_eq, ENNReal.ofReal_coe_nnreal]
  let hAhl : MeasureTheory.IsAhlforsRegular Q μ_N :=
    (MeasureTheory.IsAhlforsRegularWith.isAhlforsRegular ⟨hlow, hupp⟩)
  have hdiam : 0 < Metric.ediam (Set.univ : Set N) := by
    have hle : edist (1 : N) x₀ ≤ Metric.ediam (Set.univ : Set N) :=
      Metric.edist_le_ediam_of_mem trivial trivial
    have hed : edist (1 : N) x₀ = 1 := by
      rw [edist_dist, hx₀_dist, ENNReal.ofReal_one]
    exact zero_lt_one.trans_le (hed ▸ hle)
  exact ⟨Q, hQ_pos, fun p {r} hr ↦ hball_Q p hr, hAhl,
    @IsLocallyAhlforsRegularOn.of_isAhlforsRegular N _ _ Q hQ_pos μ_N hAhl hdiam⟩

end CarnotHomogeneous

end Papers.arxiv_2205_02086
