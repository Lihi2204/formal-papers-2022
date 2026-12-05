module

public import Papers.arxiv_2212_14123.Distances

import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Zero

/-!
# Lawvere Metric Properties, Completeness Rigidity, and Counterexamples

Formalizes Lawvere and pseudometric properties of `gwEDist` and `gmEDist`, zero-distance rigidity
on complete Polish metric measure spaces (`Theorem 1`), the non-complete `(0, 1)` vs. `[0, 1]`
counterexample, infinite-GM witnesses (`Proposition 2.15`), and the finite 3-point positive-GM
weak-isomorphism example (`Example 2.16`).

## Main declarations

- `Papers.«arxiv-2212.14123».IsLawvereMetric`, `Papers.«arxiv-2212.14123».isLawvereMetric_gmEDist`,
  `Papers.«arxiv-2212.14123».gwEDist_eq_zero_iff`.
- `Papers.«arxiv-2212.14123».PolishMetricMeasureSpace
    .areWeaklyIsomorphic_iff_areStronglyIsomorphic`,
  `Papers.«arxiv-2212.14123».PolishMetricMeasureSpace.gwEDist_eq_zero_iff_areStronglyIsomorphic`,
  `Papers.«arxiv-2212.14123».PolishMetricMeasureSpace
    .gmEDist_eq_zero_iff_areStronglyIsomorphic`.
- `Papers.«arxiv-2212.14123».openUnitIntervalMM`, `Papers.«arxiv-2212.14123».closedUnitIntervalMM`,
  `Papers.«arxiv-2212.14123».not_areStronglyIsomorphic_openUnitIntervalMM_closedUnitIntervalMM`,
  `Papers.«arxiv-2212.14123».exampleNetX`, `Papers.«arxiv-2212.14123».exampleNetY`,
  `Papers.«arxiv-2212.14123».gmEDist_exampleNetX_exampleNetY_pos`.

## Source correspondence

- Section (`\label{sec:gromov_monge_distances}`): `\label{thm:summary}`,
  `\label{prop:dgm_networks}`, `\label{ex:nonzero_weak_iso}`.

## Formalization notes

In `\label{def:measure_network}`, metric measure spaces do not assume Cauchy completeness.
Zero-distance rigidity in `\label{thm:summary}` requires `[CompleteSpace M] [CompleteSpace N]`, as
witnessed by `openUnitIntervalMM` on `(0, 1)` versus `closedUnitIntervalMM` on `[0, 1]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### Lawvere Metrics, Pseudometric Structures, and Zero-Distance Characterizations -/

/-- An extended-real function `d : α → α → ℝ≥0∞` is a **Lawvere metric** if it vanishes on the
diagonal and satisfies the triangle inequality. -/
structure IsLawvereMetric {α : Type*} (d : α → α → ℝ≥0∞) : Prop where
  /-- Vanishing on the diagonal `d x x = 0`. -/
  d_self : ∀ x, d x x = 0
  /-- Triangle inequality `d x z ≤ d x y + d y z`. -/
  d_triangle : ∀ x y z, d x z ≤ d x y + d y z
/-- For `1 ≤ p`, `gmEDist p` defines a Lawvere metric on `MeasureNetwork.{u}`. -/
theorem isLawvereMetric_gmEDist {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsLawvereMetric (gmEDist p : MeasureNetwork.{u} → MeasureNetwork.{u} → ℝ≥0∞) :=
  ⟨gmEDist_self p, gmEDist_triangle hp⟩
/-- For `1 ≤ p`, `gmEDist p` defines a Lawvere metric on `PolishMetricMeasureSpace.{u}`. -/
theorem isLawvereMetric_gmEDist_mmSpace {p : ℝ≥0∞} (hp : 1 ≤ p) :
    IsLawvereMetric (fun M N : PolishMetricMeasureSpace.{u} ↦ gmEDist p M N) :=
  ⟨fun M ↦ gmEDist_self p M, fun M N P ↦ gmEDist_triangle hp M N P⟩
/-- At every nonzero exponent `p ≠ 0` (in particular `1 ≤ p`), `GW_p(X, Y) = 0` iff `X` and `Y`
are weakly isomorphic. -/
theorem gwEDist_eq_zero_iff {p : ℝ≥0∞} (hp : p ≠ 0) (X : MeasureNetwork.{u})
    (Y : MeasureNetwork.{v}) : gwEDist p X Y = 0 ↔ X.AreWeaklyIsomorphic Y := by
  rw [gwEDist_def, MeasureNetwork.areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels]
  exact TauCeti.gromovWassersteinEDist_eq_zero_iff X.aestronglyMeasurable_omega
    Y.aestronglyMeasurable_omega hp
/-- If `GM_p(X, Y) = 0` at `p ≠ 0` (in particular `1 ≤ p`), then `X` and `Y` are weakly
isomorphic. -/
theorem areWeaklyIsomorphic_of_gmEDist_eq_zero {p : ℝ≥0∞} (hp : p ≠ 0) {X : MeasureNetwork.{u}}
    {Y : MeasureNetwork.{v}} (h : gmEDist p X Y = 0) : X.AreWeaklyIsomorphic Y :=
  (gwEDist_eq_zero_iff hp X Y).mp (nonpos_iff_eq_zero.mp ((gwEDist_le_gmEDist p X Y).trans_eq h))
/-- For `1 ≤ p`, `GW_p` equips `{X : MeasureNetwork.{u} // HasFiniteSize p X}` (`N_p`) with a
pseudometric space structure. -/
instance instPseudoMetricSpaceHasFiniteSize {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    PseudoMetricSpace {X : MeasureNetwork.{u} // HasFiniteSize p X} :=
  let e : PseudoEMetricSpace {X : MeasureNetwork.{u} // HasFiniteSize p X} :=
    PseudoEMetricSpace.ofEDist (fun X Y ↦ gwEDist p X.1 Y.1) (fun X ↦ gwEDist_self p X.1)
      (fun X Y ↦ gwEDist_comm p X.1 Y.1) (fun X Y Z ↦ gwEDist_triangle Fact.out X.1 Y.1 Z.1)
  @PseudoEMetricSpace.toPseudoMetricSpace _ e fun X Y ↦
    gwEDist_ne_top_of_hasFiniteSize Fact.out X.2 Y.2
@[simp] theorem edist_hasFiniteSize_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X Y : {X : MeasureNetwork.{u} // HasFiniteSize p X}) : edist X Y = gwEDist p X.1 Y.1 := rfl
@[simp] theorem dist_hasFiniteSize_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (X Y : {X : MeasureNetwork.{u} // HasFiniteSize p X}) :
    dist X Y = (gwEDist p X.1 Y.1).toReal := rfl

namespace PolishMetricMeasureSpace
/-- For `1 ≤ p`, `GW_p` equips `{M : PolishMetricMeasureSpace.{u} // HasFiniteSize p M}` (`M_p`)
with a pseudometric space structure. -/
instance instPseudoMetricSpaceHasFiniteSize {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    PseudoMetricSpace {M : PolishMetricMeasureSpace.{u} // HasFiniteSize p M} :=
  let e : PseudoEMetricSpace {M : PolishMetricMeasureSpace.{u} // HasFiniteSize p M} :=
    PseudoEMetricSpace.ofEDist (fun M N ↦ gwEDist p M.1 N.1) (fun M ↦ gwEDist_self p M.1)
      (fun M N ↦ gwEDist_comm p M.1 N.1) (fun M N P ↦ gwEDist_triangle Fact.out M.1 N.1 P.1)
  @PseudoEMetricSpace.toPseudoMetricSpace _ e fun M N ↦
    gwEDist_ne_top_of_hasFiniteSize Fact.out M.2 N.2
@[simp] theorem edist_hasFiniteSize_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M N : {M : PolishMetricMeasureSpace.{u} // HasFiniteSize p M}) :
    edist M N = gwEDist p M.1 N.1 := rfl
@[simp] theorem dist_hasFiniteSize_eq {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M N : {M : PolishMetricMeasureSpace.{u} // HasFiniteSize p M}) :
    dist M N = (gwEDist p M.1 N.1).toReal := rfl

/-- Between complete Polish metric measure spaces `M` and `N`, any weak isomorphism upgrades to a
strong isomorphism (realized by a measure-preserving surjective isometry `M ≃ᵢ N`). -/
theorem areStronglyIsomorphic_of_areWeaklyIsomorphic (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) [CompleteSpace M] [CompleteSpace N]
    (h : M.toMeasureNetwork.AreWeaklyIsomorphic N.toMeasureNetwork) :
    M.toMeasureNetwork.AreStronglyIsomorphic N.toMeasureNetwork := by
  classical
  rw [MeasureNetwork.areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels] at h
  obtain ⟨π, hπ, hae⟩ := h.exists_isCoupling
  have _ : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hF : IsClosed {q : (M × N) × (M × N) | dist q.1.1 q.2.1 = dist q.1.2 q.2.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have hsupp_sub :
      π.support ×ˢ π.support ⊆ {q : (M × N) × (M × N) | dist q.1.1 q.2.1 = dist q.1.2 q.2.2} := by
    rw [← support_prod]; exact Measure.support_subset_of_isClosed hF hae
  have hdist : ∀ {x₁ x₂ : M} {y₁ y₂ : N},
      (x₁, y₁) ∈ π.support → (x₂, y₂) ∈ π.support → dist x₁ x₂ = dist y₁ y₂ := by
    intro x₁ x₂ y₁ y₂ h₁ h₂
    have hmem : ((x₁, y₁), (x₂, y₂)) ∈ π.support ×ˢ π.support := ⟨h₁, h₂⟩
    exact hsupp_sub hmem
  have huniq_right : ∀ {x : M} {y₁ y₂ : N},
      (x, y₁) ∈ π.support → (x, y₂) ∈ π.support → y₁ = y₂ :=
    fun h₁ h₂ ↦ dist_eq_zero.mp ((hdist h₁ h₂).symm.trans (dist_self _))
  have huniq_left : ∀ {x₁ x₂ : M} {y : N},
      (x₁, y) ∈ π.support → (x₂, y) ∈ π.support → x₁ = x₂ :=
    fun h₁ h₂ ↦ dist_eq_zero.mp ((hdist h₁ h₂).trans (dist_self _))
  let A : Set M := Prod.fst '' π.support
  let B : Set N := Prod.snd '' π.support
  have hA : Dense A := by
    rw [dense_iff_closure_eq]; change closure (Prod.fst '' π.support) = Set.univ
    rw [← Measure.support_map_eq_closure_image π Measure.support_mem_ae continuous_fst]
    change π.fst.support = Set.univ; rw [hπ.fst_eq]; exact M.support_mu_eq_univ
  have hB : Dense B := by
    rw [dense_iff_closure_eq]; change closure (Prod.snd '' π.support) = Set.univ
    rw [← Measure.support_map_eq_closure_image π Measure.support_mem_ae continuous_snd]
    change π.snd.support = Set.univ; rw [hπ.snd_eq]; exact N.support_mu_eq_univ
  have hexA (a : A) : ∃ y : N, ((a : M), y) ∈ π.support := by
    obtain ⟨⟨x, y⟩, hp, hxeq⟩ := a.2; exact ⟨y, hxeq ▸ hp⟩
  have hexB (b : B) : ∃ x : M, (x, (b : N)) ∈ π.support := by
    obtain ⟨⟨x, y⟩, hp, hyeq⟩ := b.2; exact ⟨x, hyeq ▸ hp⟩
  let f₀ : A → N := fun a ↦ (hexA a).choose
  let g₀ : B → M := fun b ↦ (hexB b).choose
  have hf₀_mem (a : A) : ((a : M), f₀ a) ∈ π.support := (hexA a).choose_spec
  have hg₀_mem (b : B) : (g₀ b, (b : N)) ∈ π.support := (hexB b).choose_spec
  have hf₀_isom : Isometry f₀ :=
    Isometry.of_dist_eq fun a₁ a₂ ↦ (hdist (hf₀_mem a₁) (hf₀_mem a₂)).symm
  have hg₀_isom : Isometry g₀ :=
    Isometry.of_dist_eq fun b₁ b₂ ↦ hdist (hg₀_mem b₁) (hg₀_mem b₂)
  let f : M → N := hA.extend f₀
  let g : N → M := hB.extend g₀
  have hf_cont : Continuous f := (hA.uniformContinuous_extend hf₀_isom.uniformContinuous).continuous
  have hg_cont : Continuous g := (hB.uniformContinuous_extend hg₀_isom.uniformContinuous).continuous
  have hf_on_S : ∀ {x : M} {y : N}, (x, y) ∈ π.support → f x = y := fun {x y} hxy ↦
    have hxA : x ∈ A := ⟨(x, y), hxy, rfl⟩
    (hA.extend_of_ind hf₀_isom.uniformContinuous ⟨x, hxA⟩).trans
      (huniq_right (hf₀_mem ⟨x, hxA⟩) hxy)
  have hg_on_S : ∀ {x : M} {y : N}, (x, y) ∈ π.support → g y = x := fun {x y} hxy ↦
    have hyB : y ∈ B := ⟨(x, y), hxy, rfl⟩
    (hB.extend_of_ind hg₀_isom.uniformContinuous ⟨y, hyB⟩).trans
      (huniq_left (hg₀_mem ⟨y, hyB⟩) hxy)
  have hgf : g ∘ f = id := by
    refine Continuous.ext_on hA (hg_cont.comp hf_cont) continuous_id fun x hx ↦ ?_
    obtain ⟨⟨_, y⟩, hp, rfl⟩ := hx; simp [Function.comp_apply, hf_on_S hp, hg_on_S hp]
  have hfg : f ∘ g = id := by
    refine Continuous.ext_on hB (hf_cont.comp hg_cont) continuous_id fun y hy ↦ ?_
    obtain ⟨⟨x, _⟩, hp, rfl⟩ := hy; simp [Function.comp_apply, hg_on_S hp, hf_on_S hp]
  have hf_dist : ∀ x₁ x₂ : M, dist (f x₁) (f x₂) = dist x₁ x₂ := by
    have heq := Continuous.ext_on (hA.prod hA)
      (continuous_dist.comp (hf_cont.prodMap hf_cont)) continuous_dist
      (by rintro ⟨x₁, x₂⟩ ⟨⟨⟨_, y₁⟩, hp₁, rfl⟩, ⟨⟨_, y₂⟩, hp₂, rfl⟩⟩
          simp [hf_on_S hp₁, hf_on_S hp₂, hdist hp₁ hp₂])
    exact fun x₁ x₂ ↦ congrFun heq (x₁, x₂)
  have hfst : π.map Prod.fst = M.mu := hπ.fst_eq
  have hsnd : π.map Prod.snd = N.mu := hπ.snd_eq
  have hmap_f : MeasurePreserving f M.mu N.mu := ⟨hf_cont.measurable, by
    rw [← hfst, Measure.map_map hf_cont.measurable measurable_fst, ← hsnd]
    exact Measure.map_congr
      ((Filter.eventually_mem_set.mpr Measure.support_mem_ae).mono fun p hp ↦ hf_on_S hp)⟩
  have hmap_g : MeasurePreserving g N.mu M.mu := ⟨hg_cont.measurable, by
    rw [← hsnd, Measure.map_map hg_cont.measurable measurable_snd, ← hfst]
    exact Measure.map_congr
      ((Filter.eventually_mem_set.mpr Measure.support_mem_ae).mono fun p hp ↦ hg_on_S hp)⟩
  exact ⟨⟨⟨f, g, congrFun hgf, congrFun hfg⟩, hmap_f, hmap_g, hf_dist⟩⟩

/-- Between complete Polish metric measure spaces, weak and strong isomorphism coincide. -/
theorem areWeaklyIsomorphic_iff_areStronglyIsomorphic (M : PolishMetricMeasureSpace.{u})
    (N : PolishMetricMeasureSpace.{v}) [CompleteSpace M] [CompleteSpace N] :
    M.toMeasureNetwork.AreWeaklyIsomorphic N.toMeasureNetwork ↔
      M.toMeasureNetwork.AreStronglyIsomorphic N.toMeasureNetwork :=
  ⟨areStronglyIsomorphic_of_areWeaklyIsomorphic M N,
    MeasureNetwork.AreStronglyIsomorphic.areWeaklyIsomorphic⟩

/-- Between complete Polish metric measure spaces `M` and `N`, at `p ≠ 0` (in particular `1 ≤ p`),
`GW_p(M, N) = 0` iff `M` and `N` are strongly isomorphic. -/
theorem gwEDist_eq_zero_iff_areStronglyIsomorphic {p : ℝ≥0∞} (hp : p ≠ 0)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) [CompleteSpace M]
    [CompleteSpace N] :
    gwEDist p M N = 0 ↔ M.toMeasureNetwork.AreStronglyIsomorphic N.toMeasureNetwork :=
  (gwEDist_eq_zero_iff hp M N).trans (areWeaklyIsomorphic_iff_areStronglyIsomorphic M N)

/-- Between complete Polish metric measure spaces `M` and `N`, at `p ≠ 0` (in particular `1 ≤ p`),
`GM_p(M, N) = 0` iff `M` and `N` are strongly isomorphic. -/
theorem gmEDist_eq_zero_iff_areStronglyIsomorphic {p : ℝ≥0∞} (hp : p ≠ 0)
    (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v}) [CompleteSpace M]
    [CompleteSpace N] :
    gmEDist p M N = 0 ↔ M.toMeasureNetwork.AreStronglyIsomorphic N.toMeasureNetwork :=
  ⟨fun h ↦ areStronglyIsomorphic_of_areWeaklyIsomorphic M N
      (areWeaklyIsomorphic_of_gmEDist_eq_zero hp h), fun h ↦ h.gmEDist_eq_zero p⟩

end PolishMetricMeasureSpace

/-! ### Non-Complete Polish Interval Counterexample (`(0, 1)` vs `[0, 1]`) -/

/-- The open unit interval `(0, 1) ⊂ ℝ` with restricted Lebesgue measure as a non-complete
`PolishMetricMeasureSpace`. -/
@[reducible] def openUnitIntervalMM : PolishMetricMeasureSpace.{0} :=
  have _ : PolishSpace (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo.polishSpace
  let μ : Measure (Set.Ioo (0 : ℝ) 1) := volume.comap Subtype.val
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [comap_subtype_coe_apply measurableSet_Ioo, Set.image_univ, Subtype.range_coe,
      Real.volume_Ioo]; norm_num⟩
  have _ : μ.IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
  { Carrier := Set.Ioo (0 : ℝ) 1, mu := μ }

/-- The closed unit interval `[0, 1] ⊂ ℝ` with restricted Lebesgue measure as a compact complete
`PolishMetricMeasureSpace`. -/
@[reducible] def closedUnitIntervalMM : PolishMetricMeasureSpace.{0} :=
  have _ : PolishSpace (Set.Icc (0 : ℝ) 1) := isClosed_Icc.polishSpace
  let μ : Measure (Set.Icc (0 : ℝ) 1) := volume.comap Subtype.val
  have _ : IsProbabilityMeasure μ := ⟨by
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc]; norm_num⟩
  have _ : μ.IsOpenPosMeasure := ⟨fun U hU ⟨⟨x, hx0, hx1⟩, hxU⟩ ↦ by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxU
    let a := max 0 (x - r / 2); let b := min 1 (x + r / 2)
    have hab : a < b := max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨zero_lt_one, by linarith⟩,
      lt_min_iff.mpr ⟨by linarith, by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 1)) := by
      intro t ⟨hta, htb⟩
      have htx : dist t x < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (x - r / 2)], by linarith [min_le_right 1 (x + r / 2)]⟩
      exact ⟨⟨t, (le_max_left 0 _).trans hta.le, htb.le.trans (min_le_left 1 _)⟩, hball htx, rfl⟩
    rw [comap_subtype_coe_apply measurableSet_Icc]
    have hpos : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (hpos.trans_le (measure_mono hsub)).ne'⟩
  { Carrier := Set.Icc (0 : ℝ) 1, mu := μ }

/-- `openUnitIntervalMM` belongs to `M_p` for every exponent `p`. -/
theorem hasFiniteSize_openUnitIntervalMM (p : ℝ≥0∞) : HasFiniteSize p openUnitIntervalMM :=
  hasFiniteSize_of_edist_le_one openUnitIntervalMM (fun ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ ↦ by
    rw [PolishMetricMeasureSpace.toMeasureNetwork_omega, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_one.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)) p

/-- `closedUnitIntervalMM` belongs to `M_p` for every exponent `p`. -/
theorem hasFiniteSize_closedUnitIntervalMM (p : ℝ≥0∞) : HasFiniteSize p closedUnitIntervalMM :=
  hasFiniteSize_of_edist_le_one closedUnitIntervalMM (fun ⟨⟨x, hx0, hx1⟩, ⟨y, hy0, hy1⟩⟩ ↦ by
    rw [PolishMetricMeasureSpace.toMeasureNetwork_omega, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq]
    exact ENNReal.ofReal_le_one.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)) p

/-- Inclusion `(0, 1) ↪ [0, 1]` yields `GM_p(openUnitIntervalMM, closedUnitIntervalMM) = 0`. -/
theorem gmEDist_openUnitIntervalMM_closedUnitIntervalMM (p : ℝ≥0∞) :
    gmEDist p openUnitIntervalMM closedUnitIntervalMM = 0 := by
  let ι : Set.Ioo (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := Set.inclusion Set.Ioo_subset_Icc_self
  have hι_meas : Measurable ι := (continuous_inclusion Set.Ioo_subset_Icc_self).measurable
  have hmp : MeasurePreserving ι openUnitIntervalMM.mu closedUnitIntervalMM.mu := by
    refine ⟨hι_meas, (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective ?_⟩
    rw [Measure.map_map measurable_subtype_coe hι_meas]
    change (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)).map Subtype.val =
      (volume.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)).map Subtype.val
    rw [map_comap_subtype_coe measurableSet_Ioo, map_comap_subtype_coe measurableSet_Icc]
    exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  refine nonpos_iff_eq_zero.mp ((gmEDist_le (X := openUnitIntervalMM)
    (Y := closedUnitIntervalMM) hmp).trans_eq ?_)
  rw [mapDistortion_eq_eLpNorm (X := openUnitIntervalMM) (Y := closedUnitIntervalMM) hι_meas p]
  have hzero : (fun q : openUnitIntervalMM × openUnitIntervalMM ↦
      edist (openUnitIntervalMM.toMeasureNetwork.omega q)
        (closedUnitIntervalMM.toMeasureNetwork.omega (ι q.1, ι q.2))) = 0 :=
    funext fun ⟨_, _⟩ ↦ by simp [ι, Set.inclusion, Subtype.dist_eq]
  rw [hzero, eLpNorm_zero]

/-- `GW_p(openUnitIntervalMM, closedUnitIntervalMM) = 0` for all `p`. -/
theorem gwEDist_openUnitIntervalMM_closedUnitIntervalMM (p : ℝ≥0∞) :
    gwEDist p openUnitIntervalMM closedUnitIntervalMM = 0 :=
  nonpos_iff_eq_zero.mp ((gwEDist_le_gmEDist p _ _).trans_eq
    (gmEDist_openUnitIntervalMM_closedUnitIntervalMM p))

/-- `openUnitIntervalMM` and `closedUnitIntervalMM` are not strongly isomorphic despite having
`GW_p = GM_p = 0`, because `[0, 1]` is compact while `(0, 1)` is not. -/
theorem not_areStronglyIsomorphic_openUnitIntervalMM_closedUnitIntervalMM :
    ¬ openUnitIntervalMM.toMeasureNetwork.AreStronglyIsomorphic
        closedUnitIntervalMM.toMeasureNetwork := by
  rintro ⟨f⟩
  have hisom : Isometry f.symm := Isometry.of_dist_eq f.symm.omega_eq
  have hcomp_univ : IsCompact (Set.univ : Set (Set.Ioo (0 : ℝ) 1)) := by
    rw [← Set.range_eq_univ.mpr f.toEquiv.symm.surjective]
    exact isCompact_range hisom.continuous
  have himg := hcomp_univ.image (continuous_subtype_val :
    Continuous (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ))
  rw [Set.image_univ, Subtype.range_coe] at himg
  have hcl : Set.Icc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 :=
    (closure_Ioo (zero_ne_one' ℝ)).symm.trans himg.isClosed.closure_eq
  have h0 : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hcl ▸ Set.left_mem_Icc.mpr zero_le_one
  exact lt_irrefl (0 : ℝ) h0.1

/-! ### Infinite GM Values and Weak-vs-Strong Counterexamples on Measure Networks -/

/-- Uniform two-point metric measure space on `ULift ({0, 1} : Set ℝ)` with weights `1/2`. -/
@[reducible] def twoPointUniformMM : PolishMetricMeasureSpace.{u} :=
  let S : Set ℝ := {(0 : ℝ), 1}
  have _ : PolishSpace S := (isClosed_singleton.union isClosed_singleton).polishSpace
  have _ : PolishSpace (ULift.{u} S) := Homeomorph.ulift.isClosedEmbedding.polishSpace
  let p₀ : ULift.{u} S := ULift.up ⟨0, Or.inl rfl⟩
  let p₁ : ULift.{u} S := ULift.up ⟨1, Or.inr (Set.mem_singleton 1)⟩
  let μ : Measure (ULift.{u} S) := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac p₀ + Measure.dirac p₁)
  have _ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, FunLike.coe_add, Pi.add_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_add, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have _ : μ.IsOpenPosMeasure := ⟨fun U _ ⟨⟨⟨x, hx⟩⟩, hxU⟩ ↦ by
    rcases hx with rfl | h1
    · refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hxU)))
      simp [μ, p₀]
    · rw [Set.mem_singleton_iff] at h1; subst h1
      refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hxU)))
      simp [μ, p₁]⟩
  { Carrier := ULift.{u} S, mu := μ }

/-- `twoPointUniformMM` belongs to `M_p` for every exponent `p`. -/
theorem hasFiniteSize_twoPointUniformMM (p : ℝ≥0∞) : HasFiniteSize p twoPointUniformMM.{u} :=
  hasFiniteSize_of_edist_le_one twoPointUniformMM.{u} (fun ⟨⟨⟨x, hx⟩⟩, ⟨⟨y, hy⟩⟩⟩ ↦ by
    rw [PolishMetricMeasureSpace.toMeasureNetwork_omega, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg dist_nonneg, ULift.dist_eq, Subtype.dist_eq, Real.dist_eq]
    have hx' : x = 0 ∨ x = 1 := by simpa using hx
    have hy' : y = 0 ∨ y = 1 := by simpa using hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> norm_num) p

/-- On `M_p`, `gmEDist p` may take the value `⊤`. -/
theorem exists_hasFiniteSize_gmEDist_eq_top (p : ℝ≥0∞) :
    ∃ M N : PolishMetricMeasureSpace.{u},
      HasFiniteSize p M ∧ HasFiniteSize p N ∧ gmEDist p M N = ⊤ := by
  refine ⟨PolishMetricMeasureSpace.point.{u}, twoPointUniformMM.{u}, ?_,
    hasFiniteSize_twoPointUniformMM p, gmEDist_eq_top_of_not_exists_measurePreserving ?_ p⟩
  · simp [hasFiniteSize_iff]
  · rintro ⟨φ, hφ⟩
    have hne : (ULift.up ⟨0, Or.inl rfl⟩ : twoPointUniformMM.{u}) ≠
        ULift.up ⟨1, Or.inr (Set.mem_singleton 1)⟩ := by
      intro h; have h' := congrArg (fun z ↦ z.down.1) h; norm_num at h'
    exact not_measurePreserving_dirac_twoPoint (ULift.up ()) hne φ hφ

/-- Weakly isomorphic measure networks can have `GM_p(X, Y) = ⊤`. -/
theorem exists_areWeaklyIsomorphic_gmEDist_eq_top (p : ℝ≥0∞) :
    ∃ X Y : MeasureNetwork.{0}, X.AreWeaklyIsomorphic Y ∧ gmEDist p X Y = ⊤ := by
  let X := MeasureNetwork.point.{0}
  let Y := MeasureNetwork.ofFiniteUniform (Fin 2) (fun _ ↦ (0 : ℝ))
  have _ : IsProbabilityMeasure Y.mu := Y.isProbabilityMeasure
  refine ⟨X, Y, ?_, gmEDist_eq_top_of_not_exists_measurePreserving ?_ p⟩
  · rw [← gwEDist_eq_zero_iff one_ne_zero X Y]
    refine nonpos_iff_eq_zero.mp ((gwEDist_le (TauCeti.isCoupling_prod X.mu Y.mu)).trans_eq ?_)
    rw [couplingDistortion_def, TauCeti.gromovWassersteinDistortion_def]
    have hzero : (fun q : (X × Y) × (X × Y) ↦
        edist (X.omega (q.1.1, q.2.1)) (Y.omega (q.1.2, q.2.2))) = 0 :=
      funext fun _ ↦ by simp [X, Y]
    simp [hzero]
  · rintro ⟨φ, hφ⟩
    have hYmu : Y.mu = (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (0 : Fin 2) + Measure.dirac 1) := by
      change Measure.uniformOfFinset (Finset.univ : Finset (Fin 2)) = _
      rw [Measure.uniformOfFinset, Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
      exact (smul_add (2 : ℝ≥0∞)⁻¹ (Measure.dirac 0) (Measure.dirac 1)).symm
    rw [hYmu] at hφ
    exact not_measurePreserving_dirac_twoPoint (ULift.up ()) (by decide : (0 : Fin 2) ≠ 1) φ hφ

/-- Weakly isomorphic measure networks can have `0 < GM_p(X, Y)`. -/
theorem exists_areWeaklyIsomorphic_gmEDist_pos (p : ℝ≥0∞) :
    ∃ X Y : MeasureNetwork.{0}, X.AreWeaklyIsomorphic Y ∧ 0 < gmEDist p X Y :=
  let ⟨X, Y, hweak, htop⟩ := exists_areWeaklyIsomorphic_gmEDist_eq_top p
  ⟨X, Y, hweak, htop ▸ ENNReal.zero_lt_top⟩

/-! ### Explicit 3-Point Weakly Isomorphic Example with Finite Nonzero GM Distance -/

/-- Probability mass function `(1/2, 1/4, 1/4)` on `Fin 3` for `exampleNetX`. -/
def examplePMFX : PMF (Fin 3) :=
  PMF.ofFintype ![((2⁻¹ : ℝ≥0) : ℝ≥0∞), ((4⁻¹ : ℝ≥0) : ℝ≥0∞), ((4⁻¹ : ℝ≥0) : ℝ≥0∞)] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num)

/-- Probability mass function `(1/4, 1/4, 1/2)` on `Fin 3` for `exampleNetY`. -/
def examplePMFY : PMF (Fin 3) :=
  PMF.ofFintype ![((4⁻¹ : ℝ≥0) : ℝ≥0∞), ((4⁻¹ : ℝ≥0) : ℝ≥0∞), ((2⁻¹ : ℝ≥0) : ℝ≥0∞)] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      ← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num)

/-- First 3-point measure network `(X, ω_X, μ_X)` on `Fin 3` with weights `(1/2, 1/4, 1/4)` and
`ω_X(0, 0) = 1`, `ω_X = 0` elsewhere. -/
@[reducible] def exampleNetX : MeasureNetwork.{0} :=
  have _ : examplePMFX.toMeasure.IsOpenPosMeasure := ⟨fun U _ ⟨i, hi⟩ ↦ by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hi)))
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    fin_cases i <;> simp [examplePMFX]⟩
  { Carrier := Fin 3, omega := fun q ↦ if q.1 = 0 ∧ q.2 = 0 then 1 else 0,
    measurable_omega := measurable_of_countable _, mu := examplePMFX.toMeasure }

/-- Second 3-point measure network `(Y, ω_Y, μ_Y)` on `Fin 3` with weights `(1/4, 1/4, 1/2)` and
`ω_Y(i, j) = 1` for `i, j ∈ {0, 1}`, `ω_Y = 0` otherwise. -/
@[reducible] def exampleNetY : MeasureNetwork.{0} :=
  have _ : examplePMFY.toMeasure.IsOpenPosMeasure := ⟨fun U _ ⟨i, hi⟩ ↦ by
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr hi)))
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    fin_cases i <;> simp [examplePMFY]⟩
  { Carrier := Fin 3, omega := fun q ↦ if q.1 ≠ 2 ∧ q.2 ≠ 2 then 1 else 0,
    measurable_omega := measurable_of_countable _, mu := examplePMFY.toMeasure }

/-- `exampleNetX` and `exampleNetY` are weakly isomorphic. -/
theorem areWeaklyIsomorphic_exampleNetX_exampleNetY :
    exampleNetX.AreWeaklyIsomorphic exampleNetY := by
  rw [MeasureNetwork.areWeaklyIsomorphic_iff_areWeaklyIsomorphicKernels]
  let pZ : PMF (Fin 4) := PMF.ofFintype (fun _ ↦ ((4⁻¹ : ℝ≥0) : ℝ≥0∞)) (by
    simp only [Fin.sum_univ_four, ← ENNReal.coe_add, ENNReal.coe_eq_one]; norm_num)
  have h44 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  let φX : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let φY : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  have hX : MeasurePreserving φX pZ.toMeasure exampleNetX.mu := by
    refine ⟨measurable_of_countable φX, ?_⟩
    change pZ.toMeasure.map φX = examplePMFX.toMeasure
    rw [PMF.toMeasure_map φX pZ (measurable_of_countable φX)]
    congr 1; ext i; simp only [pZ, examplePMFX, PMF.map_ofFintype, PMF.ofFintype_apply]
    rw [Finset.sum_filter, Fin.sum_univ_four]; fin_cases i
    · simp [φX, h44]
    · simp [φX]
    · simp [φX]
  have hY : MeasurePreserving φY pZ.toMeasure exampleNetY.mu := by
    refine ⟨measurable_of_countable φY, ?_⟩
    change pZ.toMeasure.map φY = examplePMFY.toMeasure
    rw [PMF.toMeasure_map φY pZ (measurable_of_countable φY)]
    congr 1; ext i; simp only [pZ, examplePMFY, PMF.map_ofFintype, PMF.ofFintype_apply]
    rw [Finset.sum_filter, Fin.sum_univ_four]; fin_cases i
    · simp [φY]
    · simp [φY]
    · simp [φY, h44]
  refine TauCeti.areWeaklyIsomorphicKernels_of_common_parametrization hX hY
    exampleNetX.aestronglyMeasurable_omega exampleNetY.aestronglyMeasurable_omega
    (.of_forall fun ⟨i, j⟩ ↦ ?_)
  fin_cases i <;> fin_cases j <;> rfl

/-- `GM_p(exampleNetX, exampleNetY) < ⊤` for all `p`. -/
theorem gmEDist_exampleNetX_exampleNetY_lt_top (p : ℝ≥0∞) :
    gmEDist p exampleNetX exampleNetY < ⊤ := by
  let φ₀ : Fin 3 → Fin 3 := ![2, 0, 1]
  have hφ₀ : MeasurePreserving φ₀ exampleNetX.mu exampleNetY.mu := by
    refine ⟨measurable_of_countable φ₀, ?_⟩
    change examplePMFX.toMeasure.map φ₀ = examplePMFY.toMeasure
    rw [PMF.toMeasure_map φ₀ examplePMFX (measurable_of_countable φ₀)]
    congr 1; ext i; fin_cases i <;>
    · simp only [examplePMFX, examplePMFY, PMF.map_ofFintype, PMF.ofFintype_apply]
      rw [Finset.sum_filter, Fin.sum_univ_three]; simp [φ₀]
  have hbound : ∀ q : Fin 3 × Fin 3,
      edist (exampleNetX.omega q) (exampleNetY.omega (φ₀ q.1, φ₀ q.2)) ≤ 1 := by
    rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp [φ₀]
  refine ((gmEDist_le hφ₀).trans ?_).trans_lt ENNReal.one_lt_top
  rw [mapDistortion_eq_eLpNorm (measurable_of_countable φ₀) p]
  refine (eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_
  rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_eNorm_bound
    (.of_forall fun q ↦ by simpa only [eNorm_eq_self] using hbound q)

/-- For every nonzero exponent `p ≠ 0` (`1 ≤ p`), `0 < GM_p(exampleNetX, exampleNetY)`. -/
theorem gmEDist_exampleNetX_exampleNetY_pos {p : ℝ≥0∞} (hp : p ≠ 0) :
    0 < gmEDist p exampleNetX exampleNetY := by
  have hm00 : (exampleNetX.mu.prod exampleNetX.mu) {(0, 0)} = ((4⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    change examplePMFX.toMeasure {0} * examplePMFX.toMeasure {0} = _
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    simp only [examplePMFX, PMF.ofFintype_apply, Matrix.cons_val_zero, ← ENNReal.coe_mul]
    congr 1; norm_num
  have hpos : (0 : ℝ≥0∞) < (((4⁻¹ : ℝ≥0) : ℝ≥0∞)) ^ (1 / p.toReal) :=
    ENNReal.rpow_pos (by simp) ENNReal.coe_ne_top
  refine hpos.trans_le (le_gmEDist fun φ hφ ↦ ?_)
  have hφ0 : φ 0 = 2 := by
    have hle : exampleNetX.mu {0} ≤ exampleNetY.mu {φ 0} := by
      rw [← hφ.map_eq, Measure.map_apply hφ.measurable (measurableSet_singleton _)]
      exact measure_mono (Set.singleton_subset_iff.mpr rfl)
    change examplePMFX.toMeasure {0} ≤ examplePMFY.toMeasure {φ 0} at hle
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hle
    generalize hk : φ 0 = k at hle ⊢
    fin_cases k
    · simp only [examplePMFX, examplePMFY, PMF.ofFintype_apply, Matrix.cons_val_zero] at hle
      exact absurd (ENNReal.coe_le_coe.mp hle) (by norm_num)
    · simp only [examplePMFX, examplePMFY, PMF.ofFintype_apply, Matrix.cons_val_zero] at hle
      exact absurd (ENNReal.coe_le_coe.mp hle) (by norm_num)
    · rfl
  rw [mapDistortion_eq_eLpNorm hφ.measurable p]
  have hind : ({(0, 0)} : Set (Fin 3 × Fin 3)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ≤
      fun q : Fin 3 × Fin 3 ↦ edist (exampleNetX.omega q) (exampleNetY.omega (φ q.1, φ q.2)) := by
    intro q
    by_cases hq : q = (0, 0)
    · subst hq; simp [hφ0]
    · simp [hq]
  calc (((4⁻¹ : ℝ≥0) : ℝ≥0∞)) ^ (1 / p.toReal)
      = eLpNorm (({(0, 0)} : Set (Fin 3 × Fin 3)).indicator (fun _ ↦ (1 : ℝ≥0∞))) p
          (exampleNetX.mu.prod exampleNetX.mu) := by
        rw [eLpNorm_indicator_const' (measurableSet_singleton _).nullMeasurableSet
          (by rw [hm00]; simp) hp, hm00]; simp
    _ ≤ eLpNorm (fun q : Fin 3 × Fin 3 ↦
          edist (exampleNetX.omega q) (exampleNetY.omega (φ q.1, φ q.2))) p
          (exampleNetX.mu.prod exampleNetX.mu) :=
        eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable fun q ↦ by
          simpa only [eNorm_eq_self] using hind q

end Papers.arxiv_2212_14123
